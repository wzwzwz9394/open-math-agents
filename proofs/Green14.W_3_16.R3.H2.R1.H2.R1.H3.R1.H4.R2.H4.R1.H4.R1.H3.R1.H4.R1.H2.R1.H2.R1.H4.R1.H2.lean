import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14: W(3,16) upper bound, innermost unequal pair (112, 127).
The search uses zero-based cells and only reflects the interval [112,125].
A zero bit marks a leaf; a one and eight pivot bits precede the red and blue
subtrees, least significant bit first. The kernel checks both branches and
three automatic splits at the leaves. The red rule combines the differences
before masking; the lanes are 480 bits apart.

New trees; checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on Michael Siebert's
lane-parallel propagation for Green14.W_3_15.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def laneWidth : Nat := 480
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ laneWidth) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ laneWidth) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_lane {N : Nat} (hN : N ≤ 239) : low N < 2 ^ laneWidth := by
  change (1 <<< N) - 1 < 2 ^ laneWidth
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 239 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 239 < 2 ^ laneWidth := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 239) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_lane hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 239) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 241)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 239) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 239) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 241) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ laneWidth := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 480 * j + x - k = 480 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ laneWidth :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_lane (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 239) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 239)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 239)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 239) + tiles n (Nat.shiftLeft 1 239) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 239)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 239) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 239) := by
      have : 1 ≤ Nat.shiftLeft 1 239 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 239)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 239 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles, shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 239, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢
        omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 239 →
    (Bit (Nat.sub (Nat.shiftLeft h 239) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 239) 1 = low 239 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 239 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 239 ≤ tiles n 1 * 2 ^ 239 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 239) h =
        Nat.sub (Nat.shiftLeft h1 239) h1 + Nat.sub (Nat.shiftLeft h2 239) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 239 = Nat.shiftLeft h1 239 + Nat.shiftLeft h2 239 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
            ← shl_eq h1 239, ← shl_eq h2 239]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 239) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 239) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 239) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 239) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 239) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx256, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx256 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_lane hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 112 238 (0x80008020000000000000000000000000, 0x200229402b6200000000000000000000000000) :=
  (br 134
(br 161
(br 108
(br 103
(br 130
(k 8 12 0x508878698ed4556a923a94b0440d5620c6d22d5e68443cca2888550d44d1548ab1570f0476a3730663595556155426760a342ad522a225aa2d46c26512349eb33d2725468b19508c90a2c650ea1272af60a54165562bc4f54534a3aab38832aa426ce2af0858e8855492a164429a502aba8828a137392a97d1aab09b41abc26e722ae1ec350847632c928aa111936827a6d02ab60a7406e93cb8b9957274781b43a58ec2a89c449a867a11d9c9c41c652c127294d844de7211dcba4e1f513b8b1ca45dd53a38bbb13518ec9c4188d53c3da251ca8c748ec0cb78a1c4ce632b5)
(br 158
(k 7 10 0x48c2149d5596a2b421e8cf2d3aab2ec7430e4e8ea5a4764606eaab0c35c761e99136b0895509152d434aca4fea69598b242d63a21e93a47592472907722e3b513886b14635aa491a1e41a2c9c91941a55422522bfcb8ea6b1948c9a85d8ec3da28d)
(k 8 12 0x22c50a32a8cfcb091950971585932d312a9a6a8ece4af9560e2c9284c3458c923a64c6447632b51929888d50ab552187190c38cad4418af285928d40923262990a1618a1b88570ea41b0d32585191d50f40887dcd1915b8cce51b3507d9194528b3748e324b5199c8690453fd9662c94add4938b541abe54c9fa365a54c94d7c43a4f2d04e2b54f3751843d3656cdc8aa1e96cd45964e54e5a626722df5398b252b670c94d96314f3f56868c9c49ec24db242b53faba4f23438c90ad3f8b58195c4555a07798b25295a9a421ea99c6c249d234d5a28d3c81169942c3c59646c922e14ec943e46770c993a6c48d32247613883ca64baa7ec998ab52b59)))
(br 100
(br 96
(k 8 12 0x4b439a075f0319ac29c773592743d54aa25243d944a6caad024d950e8d32818e3a875ad2caa855d968a1e48708b43a851a4a45d13fb3a1c2529f8a9045590f45569310a73ba1d6b2f08ea051e4d93210c8ea6d8523b291022ca8b194ec14187194786321d3649c1868d47891a4f614399446c65420c727177a486384838a1c49c87c8eca63b09dc43818cb7490c6994fa6c4f87749d0f1953831a7c13b4b2495fb381dd3a4bea72345a1d5a95)
(br 138
(k 7 9 0x8cce4578ab2bc5b771466292a9b1362349f1c58a29cab4ae442888d424a9cbc9512ba136a843894210f4dceea74c85f67aab4a8956744ace4be8ee254b79dd36995a96b26c26eeb0f083b4ca49484fe55294dd955b31)
(br 145
(k 8 12 0x27f7532649c2bd5d844e92b090ad1c4913b97753d2c4fd311313bcb6ee297314b6af6f142142554c497955a5c661222c9f0ce1f5b24e02dc0ac3270a7b0cfeb225b2798cf442632284ca1dc4c53ea910e5349948a9d8a5c5315a822d0ea124e96cc55a5114e29651a9f1e08d54902a79f8adaaca38b82d94b31a9c21cae49cfe4fc18eff2753a8cee065416961951aa9193aa835a6432a1e8aad4597c146694a897ab51615e77312bac64352af3ba337140856a7c8b0be991062b51934a345261e256ca1468341652812b20d8af418b52560a4f4d271b089f2ca9b89f938b2d5cd7ab06292b279ea9c8b9164fd6e6243)
(br 152
(k 8 12 0x156549d422854d94eaad053dbcee27e96a8c33a2e539ad52c50a751d46106a9d183bcbedeb52324bd655684185f47cf445d3e6b14e569e44e95a8762855ab483104990ae8f296875a829d5b5bcef6113e3f8e25bc62ad2ea13f2797c64558871a55a43e5e2737531a0a7d1e56733f2a72dbecf52a6d051dd63210f2f0774dd955a1227709f4d821f75a6a763206a126a6993ba9c10c264ef4b35853cfd2d51aa413ea34184cd2d0ead628969fc368993b9e4368a73ba1d6a51)
(k 7 11 0x14b8ccdc109b0e5c9be061f2f21216584d8484c64aa14bb0d6cc0ac33dacc9c8ba5e4a91912761a844f49c98b8d1691d5cd3d4669691c08b2cb4b28ab52eb727b088caac1b65ea90a743ad4468a5a9d8a053dd6968d14b53b1722910a7938c59497310e9d97853c9c3a98a3169729c8887053a3552a3d0a845a487ad85965293d2cab5382a8eaad252c535d84bf3f)))))
(br 85
(br 96
(k 8 11 0x2fb1d1a34440c648eab44f8d589e4e08e9115a5f63a34d615a2b53f2923429e062cb2749c750f4b09f2393520a8a4756a4755a1ac11e6e27d8e51d0e5b5151b2f08cc75020da165029b05d09624f512c85538a063b194e92323a05921a6d3f2709b4f847551a3a6e07290beaa3278ec650a4648ea1ed123a11718e4f1d28a34a3a9fa8dcc0ce9f4d8145ca886329f5090f328a2a845564f2928a26e3b51689551b05)
(br 138
(k 8 13 0x11912341ab431d5a9115941919d0a84586920b1c9ec21e6630f0c9ab6c323aca6451e5e254cd15a1595e36cbf420d166a7c5684f36cbca219d1715b0934865d5b0fac897ab419a6d5092f15a9f38d8487cc466b45321322d0866910f4c863ab7029127e3689c94487d670221ca325742a146cd4336329b82aa84cd0a3c9850cb4eaad6380c08d6ea912859b19066a0f261fc991312893121a0ceaad4f85acbc13ead244ea26b374cb35a329)
(br 145
(k 8 13 0x4fa0c0c78eb34ce43a4c939278ea1e7f11a2350e4f58609166a9cc65b093a7cfea3009e9f35f1c8e11c87bf86b24c2b5221327f6698d4f4b09b99c87499370cdaba5a5c51d93a1f973f821e8d31a9c4f49fc653e45d866b2d86b11749cd63fa0c105ada7e4f7f08c96d3e4990f4f4c6a7a59b493a2e49e3a24e7f1865b127c79279f81ac93b2c3e2f4b3680c67f24d9a6517f10e8ba0e971940887965569a451a1e8d24e53c758e5f11a274638d1b2a352f3a863ca417d332f21229cc74ca52692355a4d5050c7aca34829053491b6514e63cbe1e11c4ea0c950ad989a2a88a7879a43451ab910514e9930823a4e63a0da234502cd4f8814c44e8ad275060e284b352646b44346b298cf465ca793835c9ca79f8cd63d463a43)
(k 8 13 0x28f194248ea5e046a87330f26f09a586850550c649ec264e55197a3a7a4d62e8e9055541a3551a28d2c268c1732c0d6caab02b4cf64f590a15566a25b614c834c643348d5ab463a0aad65a31db28aac9cb0cd6b60b1d364e2cac706bbbce4cd8a7bb8b593d8e52040ca4cb65356498ad5389b40e044d8b59ed463b4b0751639ae8456a736194cb455446ac35b9a808f7552e6a5ad8e520d294b22912aea2aaa2056b518ec64bf3f11d43d199a87912f54c64ea0d63ca9ca5875b2a3ac75680dd46a95a88c856da61fab27f5b21f4701a67b75056cf4d29d8c817d0f3d5ac744bd5a688979e495a392d25e8ec3e7a993684feeb29147949198ea144bc4fe3b3d8c89f476965948ecf61f3513fb293f27f759490315b4f9d429e7e25c750a13a14f3d51eeb0f177a595b8c857e333d8ecfe6aad0ad9493228c878ead4a331))))
(br 97
(k 8 14 0x8d16b311465089322ca988b9b9fcbf850ca4cbd464e1513594b2a50650c9e329f10623aa9468a8c756a77918a9132a107751ad6625108326d6a4e55212d9f9decea3841a2c9d2d48791d9f93943d1652d0541aa452e72465318ea8e2e5f1424682451a50e041d5421949546d8450cc5521ac1852a8d132132654f66aa14155e4fc50867296af2b73fb0d65315a9b449c2a9dd1a03ba7ca135a34b59790f13e8d1321fc8ca7d1b354a8a296d8788ca34854fa842544a9de7223c9b87ad60ac1)
(br 70
(k 8 12 0x1735987e048790f93d84303835351d8ccfc0a19ed6519c090fb0868b269d544a8cb45363225f5946418b838cd463b3f056e0497ab6d1ac877a8c3ca2314a92e4879845c9514fe328108ecfd5a26a1de966b159c59e572d121c8c578af24648e9a94ab4862475938857b1435835c8ae52226448d0e5150c549488bc6529a588cabe0a5bc476466b24e7e13959e6a9528a4a5192dcbc4761e2b4d191951286334b1194a89ca8b1926d43052a99545d1d11f4d29a2be0b5114b8b92f21e3a3469a127aaa8aa182c66e6c1)
(k 8 15 0x8b0951a88ab455a29b830daaf13148ee3755c9d413f9b9d45d5c8430ae515683aa46514eca445d824c44c4da32b3122a4348eeab93a8c1025f35989446d3194d3448aa9a9acc486ad4cc3cb096d15e9560c144ca522e4b5a6494c645783cca55a0eb292640ee7556a0a4cd84c20a69d53ab914b18323b34ea4cab466a0a9faa5a208e2749556ceeaf29a8ba52b940c8c86334232a362cc48a80b5ca535a59d53b318c9190bad114b23b375fc35b44ea9d2322a4eec591ae4464357274e852ceb199fc8da24b44ca3b0f02d375949579ad2ceb1998ab4a22b4569445ca04b890f0859ec66631d414da8323256a6a4c8998a82a9098cb144cab64622ec515a5c9d4568ad81a6448d5f05369032da4652a42c1582a1))))))
(br 104
(br 103
(br 130
(k 7 12 0xa916a8ecc42cb63a0aa325057c25e6eb3635a856d8c56b044956713c87b1ad6d22a6a3290ab02aeef5146c74c92d2ad54846aac4a51b1d0a18ca52ad609474f42b71aa3a7b1902ad3731d9ca1baca446973a3847ddc478fe590b29496354e263b515ac9c5d6b69ea3a2a426ed2c1b282636560da682053dd4d2c116b5908b0d22ba141bc8592a371622c22cde8d8eaa6a30f)
(k 8 12 0xdeb5131a991a40ebea0b2406d3ac645ca344668a3fa84c94e8abacf3f253032c242c9d6a08cc9d1a9d1275a8579c846a4e87da487aaa5ace53b5b1194c4ea32421487ab4eb6954d9487885b2d44f3592325552323b0fa889fb24a8c3d524c5198a828a5508b5c9d51aa92462a28d87a14d626ab50e6476077323216b29466075f48d0e2330f454879938bc8caa9598789922abd8cc9c215354e856d04c92830f8a8bd3256b3110f5e92764ce4f33d))
(br 138
(br 102
(k 8 12 0x48cc68ce54464f2167411442b4d228e0d0650414fab56f2b194ccd42b4d227456a66321fc9950ca49ba4697853d8c38da458e32750d6a39172a1ac718b88c89d419446915f4118958d575a6322d2abe549bd8e82999a83f92363232a0d1c4e89135891272b5a388cdd43488628a0d5a750fe2b7124665e2d6b195f194f8470ea632d206a43239fe829994aac849234e66a4e414f3d55a6404e946d2ab4ca7271a0855957919545a97f556466394a941064ccbeaa48ea2466724e44ca8a1064ca7cb1cbed3199aaca0aa40d653fcdcaac8ca3ac627ea2aac6652bd)
(br 151
(k 8 12 0x26443d295c963598b34ca0c2d3958785a6c6a1949290869d07fb4a1e794cab41318ca129d0f210f6341ab4a396a0b531c868356ca4ea0aa7f244539e412319091a0dcc553aa7532ab0cc831d8ed299a0a122ae5243c60c86083388c7372b9d4aaa4c9e1574148d0ea506ae6b6956c3cd961e848b49422cb6327cde522cab788314fabb4d1c1a4ae2e47741965534836310f2c67f5c89948d5632bd03589b3790ead458a52d55e22c848874dc0c4590d4e109569b4830792d536433f9292525a6124703b9b50621c642e4b284906219fc1fcea0ee3f95e752acba43a6d3ac9)
(k 7 12 0x15b262691069f24a2ac388fe6f94855a4e2f4102ce9f3cc3e62918918fe48c1747921a7d534ee259246417a9f8caac27e3323a682f6ea2af89313694fc3c2f6ee2635756d3f199a855d1c276af170a5265164ec3cab85594a58d33ab87cd4634d25dd56654b4c5ce231d778cc8e833d)))
(br 148
(br 73
(k 7 11 0x5549bacc27d3b230ab4dd6620a5aaf583752328297566846af5821528b11a20d3e9d13ec1ab89b9fcbfac6a9156c1b2da41564fb35662acb56085596acd2e305528ab48c305034b8bd442acd206f574f8a90cd55e3255d6560dd49b937184b3d2f564decb69b18b54dc5ac663b3f0ab6688733582504558c6cd52ce4a587f33523508cd1223fd2c2ccfe97cdd5709)
(k 8 14 0xc95a464c2456d3fb48c917255a7e122bd574f413e8363b3487230ab359694265e28449e329f083638c749c426d20ea4f93cdcfeab66acc21d22245425a9234f831a4487082b4a132f135489092ab273fb3556c12124fc64c265e56c9795d0e106ab66a9448c2c77555a9691ddc23556c79f8a503356660dd6322d4c182aac0feab2d58254482b354a304874b2972393852d2ca5c8d39059a4556295933f246ba855d2c66c8d4a3342ad827f82c9f3a0abbab044387f82d444f94221c7f55b3452cb1d7d1d559933f052c9d235589d13143a959309b29053348718221c5a8b58e9052d98d4b4b0c9414ba66cdc3366e2ccc10599d65e468aeea1226b335321092e90e66a942d8cd3f8cd48acc24481bf8c2c18eaae06a7))
(br 83
(k 8 13 0x8eb344e63a335059bc0c2d4574eb2f336322d2c12d60b272ca93a4a1756497a631415aaae6214aadd74b29594eda65e0634f2c1b4cc42a56960d460a1e447922ab272bd0794f849461d5aca7f55b049ca959b0f0c98c82d6ce2d67f1d16a3690952c9e96048e5c1d38a62b313f979b453446672a8cc4bf963a3ace062634b1661d44cb34db199fc7442452d05b3cc41d6324769663eab3f3695523b4b4154a023b0a7102c650559c9d560e64b15a5e96a630f2ab0b53186b1e5566d064957092e90966a945770223385c781c68f19d581df2f2f04d55c9eb6156a19892f1633181b9ac7f55c9f16b38789913f6f57db72a39716b8e85ad5b7727d552d71d8ccfc22d664fcbfd2ca2b24da22ccd21977105a2dfe6263d5b2aa8edad77a8c9e473d)
(k 8 12 0x5750912f64dd485213350319e592b524e5aa1e4742e7558b98f191695462f0f192639518795ba2c9c87232820d7451d53259d0f106144992a4d6758e8af1562ac41abcb921941a58596d34d849d45590eb5649b443d3221e21f099a9d424a4687a650626ab946887d1c6b084c764e7f0d6474fec711d2793f7f5589391c2ad2335a7d7f1478c8ba15cf28f0cd176323c8919ad1a5a9dd7ab3127879565a859a12145730f0b9a8a3484aac9892f2d34d23a56e4f8984b24ba48c19d06ab6684dd6c9195c5aa4d0ea5)))))
(br 102
(br 148
(br 140
(k 8 13 0x142c30b54c849a0d424bd2363061dd6a31d0d5a2d862ab511221548b50863eee61dd555a89453e24449a867f230939a46295a7561807f41a74ba9f5c84fc9c6193e692c2bd50acc5550a2441ad8a9f4c832943555e91d2ae9f02ad54fe13f57a8842a9757b4c9e0ac10914f83aa7d5a245822ccc315a1fd669f047b08b091582bd5092f14e0a0d468e569858eab083458833bb0c54561308be97d55984bed046a1854113fbed443fa84a2137a3ac67f60a7d3315)
(k 8 12 0x2924dea2a50e0a7c82c1172b50834e43faaa9c9954230d394b41dd6a55acc558ca62a9523548a713ec519428f893389114e62a7ccaa103f922a732aad836124e2a6ae4dcfe438a091d8e2ae1bcfec1828b32ae126693fb05422849697f918a1126b559aa41a542c1618a1093ab942c152831ec2612042ccfea1122b905398d2223b270ba51c4734cdc29d1534a7c813fb0556ad05aa4693548b914a91aa6822acb51561873f5ad84b9488990c3a5a465f16a9197ab312662a95433d))
(br 140
(k 8 14 0x2ad351571d23a1d4556e2bd1ab55c764f231062455607154aae3a1c4832444d4bea15eacc2f5420a2135331d2f7052069ba1e26a99415578d11da88559fd0f4eaf58206d5588e91d9faae4699142bd9ea9c22ea99188ea0aa9598638a2509351039aa8582991822a2992cc5141c74142599835193c153ec50ad24438922ab5c86d30d2f21e1b53e452aeaa89f17d288da69187959386d2ea51ec79597d84a3a4751053e56c629cc7ac84fec5572eb6360853e8c87e0c40c489353e61e56c3350b1c0c23a7e6e26f63538636381072fb0dbcbb935a397d9bd8f2b414c834a44a104f961979fd4283186151d69fd3e1514fd56465865e99161618adb05614fa7a3072228f6197cd4585421444f923611734fa47514cd657b15)
(k 8 13 0xb3056d05325ec549289f0379dd2612fad9dc549953f0f629172ac998a8bd25b052b41dcaf266822c30f9ac5672c10a952824d4a7114152a6556508528a0a94e2ab13e2961ea15391d2b44c859d04c14f80d29338d940e33d4983ba4eb74127a993054b0f13e4f41870f9e95b56d0445e1e24c9f32d954aa162856a6403a9fc639c682ad4c982ab0ba4f42eab6822b66a0b4a4d5b350ad4998b415293d5ea862b09)))
(br 100
(br 132
(br 98
(br 138
(k 5 8 0x1855642f46d24f1913221d5b23aca845a6a65a653312460ef2f9482f937b3d762f41)
(k 8 13 0x4c8e2a914654a842a561ae835d96e69115a4f7024f565b09b4136ad29ca33b89d29c3594ea35e8a0cf45ed9466e972954823ee31910faf8bd9795b8bcf4a58badc5365d6c257e7b2907f2be7714e2590f3fa6ece43e7a5a4b4dcd0f97d94a225f6125f1932a63595b0823e1f5f2b717c4cf44bee228c79afd94db3112a4387f93945504ca05150a7e32624b5a977710e5e8a7b8c9c4f961ac8cbdd4b0e0d462c287a7e97573b8584ad1853b89d47713527f949694bc4bf56430ee8c88cc9eb25b06b115294f88f8bd2eb7230a3b89715a441d865e4a4a0dcc2b991439293cd844beee254861c438ac34b2ef2f2b8950e2b0a454e770612194e9bb2887127b0d2c43c872fad893a0c3b8bca095b9890c27e4e2b7418b95c8ea9687a9e7aa5))
(br 138
(k 8 14 0x4bd3d156950633ba32bd15928ce298982ad27a4c8b9488439471950827ece2e516411165f041a69b45a6a6a096994cc45e8daa10a197b055a2625d018f135360e0c466caacaf45b52708bd4d4d82465434d4a9fc21ccba8cee28d365367a12f24cc4184ee104610e249459551166306a7032fa6b2a7f36d055a0873fa8451aea20a457a4c436a441c62e2deb1cbe9b414a9d426e7f50834a1c332d2a0a0ca686b282a71fd4737b39251368ca8406356b375791d06b2137c2ae67f26f191595a55a14eaed66324de6c14d4891e3210ca74d8832ac60a52a0a9b373fea65e2853150445f5626c9898c7f4197f58c8f7312250aae7a9d)
(k 7 10 0x1310da0c26d3aab415c8798c38ab4ab36a5443cab3991d2eea6c9cc6a53022cb2fa091d116515522acc6aa454e84daa19f8b9127c8a454a2aead989b2d140feadca94d4beca29b6528a544384dd6d7221cfa48a96629d0bac94ee2eac13283f9465f0fec15685b0772aa454a4c452ca1609943b8a15698355157ac923518306d33797c9461860a6cb49233d98a953b29)))
(br 103
(k 7 11 0x12548c609393098a4c498a6d3b5b4f4928bacc64e51c9ba753d9c89b88b41c9cb7a53032bddc4c68a0f331969454a42055a4a8814ecc58210c49cbad1662a928a9492798b04063abe8e632d2b9234649384ec3c4e95b696084eb068b3134d945be5a49c60d142895a5ad69b2a7a5dc37ab523b7cb6622b69b127adadf8d1369d4f673532724a4c213a9ece66206d254073917b93a63654a5831d)
(k 8 14 0x13907d15f59ca2a58b8ab29f4748739d595f04de26cb572cb472df232caa3c9e5b3125a52969988a1082a52731d17593cc58329232142b0ce54a49c93a943898db089d56c744e63b196098d14a9f12a2956a51026ed30f60a5a4e52d3a843f1a51dad3aad18db0c666208eaae4f390b3a4f39d58a991431b23bbaa65710f48ca29f96cc67a0b560ad32716a2951d60ce4b293e60897ad54b2d94a9c15e49eeb315484a6c323097ca55712f3cc3cd195b4a4a327bacc56a4a45c4a194a9413f7791aa62a48192c1e64a81da436886636d67fb28ad051a993e9ba3cc65ac5)))
(k 8 12 0x28f6926e265b1c2d4498947b4985a8c9ca394b2d2a2167512d53213f6908f29e3a5f5b14f99f515488e8b34fd44b52a2a1020c679e55b699894717d91a9b1d08f91a7ea2a993c64466e624e96cc55a8e81a526a909b3c8bda6d53318794754443ed2670f2ad01e71a478b4d1d3663015cee79c68549dcde9387d04b495b2952824d4a2ca92da4d30f052c3c990ada8e9b47aa4df312e62a847cc60719091d44a8c0c1bd4b2dab852a066fb4ca53ec1)))))
(br 145
(br 108
(br 100
(br 140
(k 8 13 0x5367f7317714f6bae8418eea3abcdc2caad549024f4c120a814e84fec2a34687729c3fb0d2a15d4a890d1503890da4a95d5c642ad11a28a874ab0752490a34894b2449ea97314e8908c535a9c54a8d1a2b4a32444893f90a37522452141427e83548489a4eea3c997c2529d256eab8894cfd45b09454a44252ac8ac34d4894d514a6cbc49d5b3fd2e627507f9389ec9e2e4f4b7d3440ca67e234c38182aa1c8d0da8487b57b1423582954fa8452cca484aa21d379f97f2ff4b51882a7ea927ec14e853b0421d4ebb1212192fb093f4869aa94a8a945c4fc55359465f197c398714bc3b06cb95c4f70ea7bf88dada1d5a8b)
(br 147
(k 8 13 0x20a9f0519b861cdcaea32426097f5de92129ace4e6e2930fada9c5192f3f99ead82fd244a909b2ab7213289f28c4245951b567f56cef7309553696534bfd2e6229a52e8b7fac86d1d5054b4a90cfac86590a345153fb994952f1695b294b292a5dfe5210fc3c84b1cbc5fd0f4fd2c2058b4909f50b1b45add849b9451b41fd4661b09421e42553f95596620ee27cfe430fe53ae6a39789f13e17ca4c3f564307f4f94e13c8793252586caa3908776acb2a9ab0a9c4fa537f13f5ba5ab45649909250e252a27d2f5695b13fb5c8413ec5256622349590e8c862840b5438115997dc427eb731bb8a756c146146a931a9f1e2853f7fa59630ce969fcb1b3cafa5a10c95549050c7db6353f3ea9ccb99e65c5f50a1f7313e1dc9f5389f52d777f0792be2e0f21f4870f4fd6ec33d)
(br 98
(k 8 12 0x28a989619e93151490cf752492ae4f69625f494f6e629eb655c14e63bfd2f260f25de534b2ae26303a5dfc5ddcf525f05fe96631dd4e45ca7122774fc3c849455650950850d144fca2ae7bd27a9f9b65b590a1a2c26c230ea72e6add5c3c8c1dce7ed727a50cde43891522a43a9dc3f8349df523a90d46234b7e4c489d4a1578a5a7f611219edfc4c53dbf93f5fec3930438f73f9ea8427b8b0ffa331c3d4f5f1324de122b42f8b284e45421454f6ee21d642752d50a1f490779bc26e24fd2d1024a9915253227a17e92a7d190c4b68a59426424b445d3e43cfc96cf430f21a2834a9c027b1633173f538a910e489dd465f07b1e461eb234a341c4d2955383139338a55461599f88d14793a29250f4f90ec397)
(k 8 11 0x27aa10218bea35a8a14ad8409fe06ef3d5080caa346d1495b0d2456d3d0ca2ba414ae348629a9ba8b5b2c83288d1f4991326556d14468d74cad4cb84ccfc924594295b0c849e92d14ec14a92d43d6a15c90a631d13a695693103bb0d32b52629088b0ff97b08ca524a4a453116b32b61cbc84ee951293aa3a1dc9d1469534ab552022d5a9ea9e42430ad4f6b3772fead8c3c867b4b0acd2cb2d165a16fc5d5455717a99f8a306db2861d4f21a2994b510f38942959ed851b5f))))
(br 85
(br 154
(br 173
(k 7 10 0x5c4286b36329652e2e4bc97e5497da58e19ad11323aab53f0927aa58b8d2d5a084e155b710b6a5d54cbd8d8e1ab53ddd872aa10c5bb88b088e7f14e871054f4b0d648e6bb1e5c9e835d654b3a8566c6a59ad42129238aa6b1a24366dfd3f27)
(k 8 13 0x52440d8487ab0b651e0c4fc6693da8a7cd65d436d87776320633d8640e3a0cd53a2f93dd8939874d27a96b0749d58a4a35bb293ab596ae29284eac11e4e52706293095385e4d72729309d5a7c27abc9ac35f2c58437358c63346698ccfbb53c0ec615b3124f7924f3d31e931af832ee477465dd1d1ee06284cd4fa9e977f033ab60660f2625e2454f03b181511bd5e7ea307fabc0cbf91dabe4c596ae0c611f2e7f0674bd22a78185682b59aba91f2e7f0fe5d4cea74fd8f765fd1d2ae55e2a81a7f8315984866d255181a7f63d5cdc6b8d15463a3345f2a30530d2f2a31d2c982146d727f1d13767d8d1a26f931af6309f945464dc61e6e6b81e0c4695561b3f765a54d5655125a476a35f195358a8c9d090ce93638bbb1c3fcde07632126b4d18ad5c4bca6cf6324f51da8cff5773))
(br 140
(k 8 11 0x1751423aa7c21561145a8ea67ed727e488675cd542a2699e91597a7f631610ab5b2ee4fdfe962d42ff812aa367a19b378184f99b378a8690508dcbab353d9bd8cb0a2a29d6ad79fca456d579b81fec68317358e6e4dd7f54a7e0629663ac6830a6aa5065fc33cdcd64dcfe53a7e4f051659788288491f2e0ea66cdcfe19b7f53a7e4e4f6062445f093aa849d54eb2f145604d22d5a33d1550d740dd71617534cf435eeacdb9d467f1d)
(br 147
(k 8 13 0x142855144fd5443e7a4108d9e8554eacd2368ad118e5171231c3fddd1a979150f2418a13fb353ead17f4a85a90f4a9067a688adc849f0c7adcbd5a56c27d0aa585c89d50a143b3d2c6aab4458e7a5fe425fd5bacab51b4d13db18bb90b3db5853d7c27e7b630a74facb4bb08692044f54b2fc3c5deb22b4a5c3d6327b552ab1c4f72e2939753a7eb614f630859e820c7fb5b355a9f9b9ab24c2f8674994e6327b171426686b3a8ad29d0a9fbfca417d8e0c68302fd6d06c7aa831ec631eb73d8797f145ad86b29ec2530e22146d50cf420d321324190d1ad14fc1421247cb83367b373f866dfc66cdd4e2a33d638b596b3d0b1de65f5519724e5f7316519aa7b5cde7f1d)
(k 8 12 0x29a990e21c64243d422848ec84833d09ec863a43cd79499419a69265061ac5d46b4431eb22c28131e5220663cf63a30c1af3d61d6443e7a66851b5d6b291a24867b1d54843e7b2121e2eb3d43e431d18e688d128b619ed64214d258d555093f3a856d24909a33d87ca51b5f0b59490f1ecc313d4e9829f82824c679fdce3a4a421495a6a0a10ad78ecf4b0a0a4f63a650b587a3ad154894994a6863d54b55ce3a82cf4fe2142449f94d840a348d86528e9949bb441af6b82855716b9cfc9fdae3a41429cd7c5d2cc71225c94285a6cf51b51))))
(br 103
(k 8 13 0x2a2b543c2d6b24fc243855d56b3d94ab45e52a2ed7522884eac4add45c87ed5d64ea083569a6522bc548811152abb82d9454a4e545271a6b22c37f4dca8a542ed026edab0fcea19d653d9a84e96a8317f9693793aee0b530ee9384ae4d27050dd66a4fe4f6341a1ec326a15e77ab93f9b93f9382be0b515642bcb93b8634fe4e215359ba0eaa62c4ae4d0312aa3049ec2b2cf65254d3facd8c2be4207790a0729af9298c93d14296d666b7f56843d5c54eb254e0b2724f5b27eb58ad428b99acdc4863221c25572a13052d9adfd7615994d249388bd4527ad8b096134a9ebf3d2c62e6ae0aa93b9cd61e8d090cf453cfd274df1657ca70afc867f37ba93120b5108590890eaef337ab851cd457d1b371219b898a8e6b7921e0dddd51b5f90cf6ff1d)
(br 79
(br 70
(br 96
(k 7 11 0x94d845fec25c9dc8eab4a58516e70527f4d9094b4fe532720a1728785156cbd4ba4cd4536422860a32ea1b0890a0b732e6b93b9210d30568d4419d0e296510a59450f8345e6a05326a6bd88ce8be1c42b469a145274fe520aac9f02a147493d160b19)
(br 40
(k 8 13 0x105242c513da689e94391042cf69b810859eb46b24f4bfcdc9e9fc9e97facd6e52176569e494a9b3f90c9c0eb595682eab948841cf543590ee534a19e95b49c0850a1e9f86914d5ca76d35968cd4244414b2a92e4ee474475179add462ab62e66a07762e44a142d367b510a13450e8b8d122a55e7f81c18911237503cddd57a4a4e9fd2c939639fcf652284908c5a89a44e98a316a29125e4fe96b9a6854b5269828a695182c9c2eb51a685d28d3d2eb51c1cfe3b19)
(k 7 12 0x252a68e3212321dd3d04aae66a3b882a867b5903ae0d179aa0b19c08084a6a127a9aa44a693f9ac644a8938bc53508af62d66c2314414a62bc713bc9c82c66426d15a1a4348b4b0a669a2e469948579dd1982849e9a94ab5190bfb2f596287d0bc53252ad9394528a698cd84c22e487aa213ac51e6528b8af829dc2e5164a54d29b79a8c65022b48295a09993c15527d0ac9e4ea52d3d9aae5a243)))
(br 80
(k 7 11 0x8b9b45115e568109b52a750af628a22b424e5556d2c439eceb290fe0f620a54ad15b4d4a64e0ab3d2b58a3441b6b26299b3d0daad9aa642a5765785364e56e6b6125a4b4b9ab66eec727accf466c64da27a8b0fa550aac518a54b34a21336108b1924e49e8a853158305)
(k 8 12 0x55c8b84356d1755c8f97091629355692d549dc3052a033269dcbb26457a558a1513ea14204ee90b15530502b6b643176568ab4d0ad5571729938a68435cd8c5c8ad238ef579a8c115e609c460a5a87cd40413ea65761b4bb5789560c9e0a15a2b5755c8b2750489d5721d55a214569d53b29183058c9e44143bab63583ba04869d57890b0c1d6329e828d460a9d2ea1d6c2104d14cb3427b290a234a8cee08ed36a29094482a0632c5548d11c4a5ab37f1a34d0a238dd41e5194a97566a042e849ca2d126a5fd5ba5c653a232752058b2900a2a33f89fd4706754e89ea7e5162c75720a59e66219a4368ddc0f3274648614633552551e4a20c26890c9b937238a591e324dc93356b1d6e4e513aca43a88626b7926f6524c9fa438328c7449c4eb14565a298cd4a219ac51a335090cdcf23f867e52471deb72721a655a83)))
(k 7 10 0x2d44a895b1a0c46a445089352e1f170ee11c8e9df5628c7fcb9170d628cb1ad52677bf8912c683adc9c579420d651a341dd3f49ab683b18cd4142d54616aa3cb9dc41cf6aa24f532a6aaa7e930775a8a945e5e3b3712a2649512a7f5a82c22b2fcfca98ee7f56d520d64aa0c194d64aa35262c610c81cdcfeb51033fa3546d7)))))
(br 104
(br 103
(k 8 12 0x2b4a0a15550eaa883a95e133527ead90f4d6a2b509ad153a2af3526b458491914f3f151adc9d6a87021716795a9151425151aa922a0d3515056a791418a9972a29ae1c8ec9d6a87b0915163549418ada46490eb5093aecaad6d0f45b591930e8ba6a10a69afc3ca9969b1a3315bfcf4a8a7aa293d08b54cc44c45151b5b53aaf51878214d2468216a34505745cdeae58d1da6aa433ac69e93d9494d3362eea68511d26e8334810d8487a151b89a8ad4bcaca94845c3ea2c193c140a9cbcfc4689ea35175f5395154c53cf48eaa6b5cfe4e042cf54f5f28a4668357bf88cb2411a8b6489ea2c117619e8469ae839787a9c596622d454a94a8a1683572ca10b45468b2d5422f120bf4546c3d6615942d16a727ad8a957c648a1568c92ef56284c1a2ecb6b0a9528a52b4de252a8a9612234572b44695ebb42d5e6f21)
(br 93
(k 8 14 0x15c9915206f21d45327d09290abc579024ca74485294164e438b9929546b3272a32128a8788530643a12b882d463a5150f20b2128a90cf4306432906b598751ac7d21882d5e6e1223eacc2a4fa43b9d45328d10e8c83ca3d5225e9ee241d67a4c4f22b68b43c9c1168721235a694545533194e91924e90d6c10eba90ca51ac908da884fa1e3221ca12423050e9f11a52c60d153f7f11a43a434d9395b26f1903ca13350b097ea29b85fadc9c675308ca4492a755b43cbc59a35061158ccbc11d664d5273e90e9f28a27b45908871f6a28d4c8485059385f43d463abd)
(br 138
(k 8 12 0x8497a29682cd1715ecf41d4939b855ad9574a42654b41bf89fca4a8e0ec256cb1d845a6c7519e8a5137b1a64b998c56c12683abcdec70997cd4323579a8bd2c735a880572aa7eaf374fe5226ac49a4a6a7e7a5365e26456f8e676145557f31a4e432704896b8d5dd92086c92b656d3ebdbf85bd3ab928291a6856b24bd17a93909410a20eb579a89bd5ca0dfe529f0994faf59a2ae56a7c5389d2889355a642469a26f574f4105274db18b1a0ca6a66aabd16a2d4ea29a514eb265f19)
(br 148
(k 8 13 0x4d53f1652a89aaab7f084cd6af5b35d2c43c2ae1e6b54822eb727043cab5b93dfebb3d02a6b6a52322a455cab27ada7d060b1a9735bf9ac54a4e2a61f5b55b3419b37b185aab415acd52841b34af771065e81ad226955d94ae891358b1ad60a8d1424151a2a455d9a9d41a7e4e091c5d2ccd8484dd837f09bd964e544c146d56429326e54527c5860dacb788b93d6c43ecb634f8b508badaa59213f9399c93b255e16d3f2b6bfd2cb1a9643c2349f93d2efe43eb78f08da88918cc0d3227ea5ddc27b0fc4e3c879272428d5289124c3599a67559092c32164d96bea7)
(k 8 12 0x56c52a8b892ff3512610fb48a564aa6b72726b4115517aaead4a6dcc49cde7e32451485cb9ac475562d5455ea4c5154d4c8995357a515935b93c645aaaa10ee6556b618e93d8c6396b1da6d4460493ddcc2a16d603393a436b119210c9b59772a397b8aaab1c9ca8863916b2e1ebe61e4e49e5f0fad90f4742d592a916523b4d5ae432716a82aaa58c5ac769a416c351c580cd8ed2d571926a2c735a0c3c668da19b4b2188e8434fd2f8e58c8ed2cbe2d74513e2a5175b13f4b98c9c61e965494b216322cb5b2ca42d7d4b93c86fea7)))))
(br 102
(br 148
(br 140
(k 7 11 0xbd2827517f18381abcd450983051422854663dd430483182a14fb14558bbd6d3715d48dfd3ea715bba8c3b884cdd45d53fa15085d1514cd544fb1692414246e221577b1acc3a842d5e0a20c60a858a9f9bc9c605419b8c524c606ea316af37b184c9523ca7c9a96aab6bcfc1d4914f95a608c32c256a7cb089f60af5425bc2835b2a2d8cdd3e5124c157b8a44a1a4d653315)
(k 8 12 0x6293f2493f1fc4fb1612a124e3e9271fd4206950a7d8ac10fe18227d432718c285827f0aa20d4aa94990f1e427f274fa858a41049954ad9fc4253ec550887d253f24e7f1054fb158227ca509fc95ae9317aa75499424e4e628995c848506a5292294c520a642bad79f94375027eb77f939ae2c687c9cd76289f53d85533d1824f53734986284b921e10f55dfcc64dcfec19a858506205215585513e7f50c24b926e3c849a7d420829a5268112d3fa7d56c19392d0a550c24117879bc1a4fe42a853ec1628a12ff2715f498a4c9d3f40ec6bfcdc90811f133749d0626e6b29cd718e93a426253d87d6ca252c194fe690ca8160a7d52ad))
(br 138
(k 8 12 0xc52645069249d7a24e546833d2b5332117a609354c8bd05666b4156a6506282aad84b0a7c2966aad50c242ad725dd2f30c508a29f0abb0a5114e63a4d564dc60dcc4dd822a33731eee539453f41155639862ef0305511d4e93eac4d4b211f2731eef7314e93941b1941abdfd3f594c8a135c3f932911060fe53a649ab04aa584c12ee9935a7c5c4d71328327b9f2a8b8d544fec283266e72f0ea26506264c19bb0d7b19)
(k 8 15 0x5249917aa90ad2a4ab8e8ad12761a0c489515050608a91569351d4e2ab4c88515141a657a17a5082a9a4a110a27f625117f31a4c819379fd65569953c649b854a64b1a3b511335b8c8a12661215b8495ba0e5c8f1193a93d4657242454541054a3c9bcfc87593089ed65413073f28c6532830419fc7b30532a1149509322b55252460aeb518cc153e15b0f1424c93d18257d0682995532110f50838a0cc111e4fa84ca2854156c254ac5)))
(br 100
(br 132
(k 8 11 0x93a54a0895c494d93994b2a8a5e85ca84439728b4ac642b4ea464bb28abd2b50e21c9fc9c93a329d295460a75694a610bd2971b5b0a1a294b6590b3c4e8c326e7faf9612aaad93ca49b8baa8c10ead256835905ddc4c1a695b4dcaca74ada6e95a0cbe331526290a2a0ad4fca6ae25f2525eaca8462eb3612525cecb219f82e7251c6e3152c22af612c331bf850a1c54b5ee765125ac95366d7f43e435ba28569462caa3c997c64ede7510ea112956d320875b56c849f85beca3b27ee32fa09610afb5d1749ec3292d2af95a35d5f49ec37f141c29752ea8f8c88b9342697fea9d430a4ea111e1553f0fb0d6e96c5)
(k 8 12 0x12102b38d45d1445d8331b0c9c0a2e5d4e8b17e4f19152968a4e8ca4d854b908a90d1dd662b509a23d0f3cc86b6c52ae5ce8a4c6a62c34d243370c2b0d142c327988c590d4eb616b8cd14abe8c96927a2d86cacf0cf96152b165a342a18c8a595b52d53272be2bc57aa4ada969d93d146254b62a4e03cd854f8b15353dfebf2d98cf462a4e30b690146755ac660668c60a7e4f75988bb95a316c32d1522ca7962c869258454abb270c5286fe49cb5b0cb67a5744f6bb272eac6c866f29))
(k 8 11 0x8e937616b24764f512a298ad4027eaeafdcdaf31a8c84a88af252a4c3c3c86d578969954abb0a54a55e294f2ad90a8415a24f7f9eda66232e0a5a4e5e1e77a89692b28ed4418fa5da66229b592eca6c76a3278c95b4dc638c7a4a6f7323a4c4626932d879dc5dc64969862055ead90aa45452629aa9cc55a4c63a1fca91524c9433123a2df032866319131a8850cc697294f8a5d6cb4854c0c6b9e4ee17699b0d44ad84c83ba66e7314dea321161a884b73761a5ca54ac1)))))
(br 165
(br 108
(br 96
(br 97
(k 7 11 0x15d3ea1045c15421fd1713e3f91d569d0864984324c4a242328af3bdcc4d65e27e0b192e88ca7c4795b09d3f2735c7735a3456e4e6b9111371d1ae59d5b9393e422c221f2735d366d1364c9de0ab511a1927720a4c9fc6b92164ea56a26e93a2e9f1945796a7710f132d75aa6ee62d48d28a2730f35c725b5454cc140ee9b5ab26c224c49c5e3295)
(br 100
(k 7 10 0x16d14e29cbbb2a8f272be4de320b54392a7d2123ecb64e28e02753a6e6f6d57c0ccfa0667d4b6ca29e8f27a998caf93e0f69b8562da9c1d8b512f43a9cfb6d0871de535f4d9291a95a92b3f30a204ad28cde3303)
(k 8 11 0x29aa11214d4c0d466e177732864f05049d32952b4f2244b920a12e144fe3287dbc579295ccb51a4d40ee2ed36953c83b95c4daed1b05a998c11b2987a0a20a55d5b94c3c6ba1e0fb792f09b94cdc11a9b94d445ce1f352524a450cd67e1234d1b1c18853cca5059bc64a30320a102953c834ab51a23542932323c82b54f5515b353590f49c9f8a79b9351354ea9e4e6bc289f2b65a03c9656a56a9c5685697e5e45c27a2e5f2e626b63b3cfe3a870b221d3a46b1d260874da14a8a3212253c65379a89bd1c2b4f259d0ea7cd9449b811b7f63a6e6bc188d1a418e8d5090f291468e26a56c749913b0553e1606ab)))
(br 152
(br 100
(k 8 13 0x2a4b78a29b252b791128cff190a34665ead25e2f95b450c3445528c827d4793d4c24e8354b0f2a4b52f1877515f3b853aa5368c8a930e1e176a3d4cc393e54f695232465273b89fa8d5249c4ac642546249c4ac646fa310e15f2672b3f103bac3d2b6f0954c89918c84f6082a9207191a351ea64849561c9cda11f3f03cc0eea9fa6ca998654a1f5f28e5189d61c9ca2b5152318bdabf3f13f273d8479d4a9a1cda1039fc449fab42bf3f88888b0d0394dd4a230c63087a99866d12d88987a692f18c54b0eea510c3939ecfe1032b986a9146619dc1c5524f8a32125d01fbe88a29e129116fa99e4ee5117b1875f9f83bdcc4a952c3939ed32c5)
(br 85
(k 8 12 0x35e3329232a30874da331108cca4b4a331d28827e524663a51c2a144b47588d14689b1b49421425d186508698cab66b548bb92fd197d2628c1d5268e94dbbdccabab30328cd4af828ca6322337508cdd4a31d42a8a4bd1d0634fd266d09d25f3f49897cfd465fcbaa7f69819466aad0ba9d73a0f29b4c91927c51e072f30e6a4642e8a3c0ceb110824b4794da64f6950539a254ca40da878194621d271d348931266b9e4a30da873a8518710e25f20aa44d95a3c9b43da5532b5)
(k 7 10 0x7528c0c5c92b112e60755694607351511359f9d6e6475354a466d11135cdca4a33781a0c848ad418f25447907b5c89d8e89aab53283b984d4a2ad07b94ae408b28dd55a6f129ba856dce6a7981c3c3d9711447b9a856c0d32a11520a2b90ea28aa44e93e22c9d54c3d060db3518a995085463a990d749d3256e5e4f0a91dca2a30d707f26dae6d4ca556ac3)))
(br 159
(br 54
(k 8 12 0x1114d44e5819aa8424d421d44aa34bc9835d6e7819aa3a2b7955345c89b9d553030b93a8b966dce231924249e2245c938dd42474b0d6449d071123a6bc856ac312a569a22c7270afa4f47908c1ae7478ca369a5648ccf416b3d8cab22d672d129a2d77db2aaa2ab475ac863a25ab29678ed7c4756a2e763b29931a3635ceab2708f3a96a0a6efe6f39476ea32ac5ae747aac66222b719564adce49c97349937c197559d4f81352137b1d6e32167c0c767a58c2aab4e578eb3d1ee7119aaac8e9378c89555565938a711f7313d53cdea618c554c5c1843dcd3731c643baceadd7c2222acbf73a3911adc9d0626f198186518c195ae2a4ef7b041aa4ef5f0c62c277adc9d86c9)
(br 61
(k 8 12 0x13529a4d451d0729ad888cd60645d1d1113aa2f3511db4a6b4db9c6412a835495e1d54222e9351c41877499171af4da3dcc94d6e322726bd6c8b8933bb34117ad92677419ae955ab0c35c3453d9ad8d03b396313db2c76e659d03538ba919d3abf630688c735b18baabf2981d9c9094d5466a345512cf218e92f23c1578e5ef7e5f2a29ad9e2373a39351478ca4f6311e8b84e97c956bb0eb6ab24eb9ace29c51e4f73a99192b72754c6554d8c8a3e564f7341894d7c4a6b719818ada3c5ab5c5bd5b548955a9dd86c9)
(k 8 14 0x20d392a31d8b8549468d6bc645188328dae28c9b3bad43b98a23448b14b5548d72e6ad9dd862c32d04ce358a4bd5b5ac86da40c4de0ca3aee51e3a630d71af06a3b0c8e8c524383a6dcc4bcc394d6e322d6a31198eaaa5ceca6393b244c8812653a1a26b1e4994699a4440874ec468f1d14e4768e0a8a4e9d2362347b9841c9eb76532896a34939332f28f1d0b9c9d06253678ed942c32954959b68b3ab729a88d78cdd4ea5dcbb9ac545af832a271e234716388a7266cd723a874994e474cd975c997dd1ca68f671a22053a549862c7292333911b1141d6e6a21c8ea9ca888ec466b471264d441c44439199ec768f73127102874982659a51a0c1bb4421a068e4754f8b1279788161d6d6aab)))
(br 166
(k 8 15 0x27b270fe37893af33731d4c54e4e8326e97c0c9793d31d7f59e4e18f2745c31e4e9bd94c186b1fe7a45e8f1d418d14d48d087a354758e4e9bd943468e3467b1d18e29cc7b1921b9cbd2659cb2cdc2a6da9acbe06ab137306486e6b0cbeda21f3918308dc1d6d7349cbc24ee25c6e62a607378c9732e7171269785cddca117281b890388c666a4242c33dbf91927b092a95bacd8d5393a7c18a3bcbc8bcd6e62e25cf032f48536254aacbec22435f4d5279eb0ca8884d7d51909672ce9095b8cc0e722e3739a89acf481d6c30ebea8a6b67949094a443ee635c17c5ca3ee70f61cd44f51959d87398b884c64bcd4c3b9196bb0c61d6c4d61e8496d908938cdce5e2a43182fc6429efe2a33db398d562a37f27b6724c54ab24d4aa834fd8d530c63b858d0f9eeaece59d172f64f6ce77adb0e4e7b)
(k 7 12 0x5858e4d511105d3959dfd853f2717751c9ab1cc9135d3854a3c3a91966dfe8e28f11b291104caac6e414ef7fbba7e4f73049e0ac554976932422d49f94c0c6ba2e2ff6728f1720a111b1a0d6a649de4ec3)))))
(br 104
(br 93
(k 6 9 0x10512123582b198c0ce8d4d9053ea4c49e624c4c660d3f22f5b22e0be9b9fc640879fa74be262630634ea1cdb2741b2484a4e4bc93d4c49d6a2e71d8ccfcbe0f282899a998c21e3282a4d82bd)
(br 83
(k 8 12 0xad24ea51219bd4c8c92118355c7460d779bc667e41498a443491aad27c8c94d3694b6393a4c87a3a8cc0c49d37b284d6cf0f15619a676154b27c793726f3f0ba974cd93a7f9316a052a45565ac9f1e2844fd22abb2d8d2619b43e6f2f21c1acf6a908d52898d9d3f0ba66cdd575127ebf8cd9bc6607290c116b4d93ace1e66e27eb0c8497a4f9d24f1126e9398ea62c690d6c232676695190cdc27f264c406e63c9b1d5627efe27c4fd8eb7270cd94935b19a7222bae4c9aa325d64f63ad84d87946aaf173f498152a8ca5825042acff1d989519fd9cc18b6a32c93dd6c18329484ba3c8909ed52b6921a881a48d559b44c9927b8ccde0747)
(br 78
(k 8 12 0x29443e137324e6b170eebf893b3a6a4fcb543ea31d109b98326137301ba7c9340e6f5b3d9352f4a0c0e6226a7b0a3a6ee64453549ddc28f63c58912d6e71d9fc64232ab1566d294b594a98dcd06157092628e85ee4e9b1949c9c43cb519a5fd6735aad825bcb3a2347528a3927adaac5596aae8b3abf3f4468e7b2ce49eb64fd2f56d11a3a945e632175a3a352fad95b5453552e0d06273371565a94b2709115abe18eab2d64e63d118ccfc8489faad9b93043ad4a3a96724f4a3d6d379fe0d260fe35aac1fe6e43a6cada7f5f0a394760d54bf9314fece6b55d441ae6260a7e9bc660729)
(k 7 11 0x17b5595190cdc2ac3b91d244cd33af58231a20d9aab2d420d3e8ec154b271215d63a2cea52425d15b2f76754b368f3f26e16abd2ce63aac2ad22234ab638c123a675aa964e019d56a5d5aca9131c15d52aa59ab59fd8c8cab6234b50fe46a8450a0a9f1373398eab608775457f09997a7f5b0ee3391d54a6aa8cdd4b83))))
(br 102
(br 98
(k 8 12 0x252a9090dcc41a071954c145786729d264a488c6606a11724452131d5244428f113aaa4da1324a6d25a521a39ed433f0b48ef298184a4ee69498154eea9102ad0c6819960a0b6428a3ca5053dc0c466221a60a9350b0412957a840cea994ad68e22290aa49103b97d3219ca30be10cee58451e531133a4d52b5129b1840a2e5fa3a867ec3079091d2d865240c8f1413ba4c499e582282712b7611461dd061413ba4cf29907749b061216351e22c2911614eea914731856a7cada3e061b5264b5293c8632429491f0332b060a08ba7e931120a4cc84908c331c58cc324aa224e4e9fb0a7b2913eb188387c2542a5)
(k 8 12 0x2ae8ccd51109ac45564d45557355c76321571d26a28eab63c44f73f15288a942730515303608143692a64f112a29c95321b088283cd053955b055a04cde62281cfc28431aad262233781b06321422d4a15e911244b28630da998ea4c8cc0d573f13f4d62217f31aaca184a967aa7156142c31021fcc6ab6092740cc313550cfc54a967a21e9f40cc30913a9119acfc2ae060feab28586c18c893acf3f07f55b04a32a22b66a2fe2febaa7e6ec18cc0d4e08ba8552c305a86750aa5861572705ad6d3250c642aeca9a93d585671075b5aaa4bf3f0558895a2c256a844c98e4e1dcc8af2832229399425eb53b89fd7d27418b543ccb6154a94549052ac27e0aa193852cd5051274f90554a84ab569052b413e459aa0aa18cb052729))
(br 100
(br 132
(k 8 11 0x1ec8bc652724ea99312b495518b19652548ea9547275d90f45c5069a9fa6319030f034d50a63274ecf43a94a2946185f295469d4d8536ca9daf96910f538fe6314aa330e4f2909eb0e4e9795f2ed371219edcc66cd730eb72f07b2076794851ca55bcd8a325369b1d867e5048192f61d6c2882a5ae93ead8625f7b81ca662186b9d840ee7125e99c295a1067928d7f2e367b0ca40ef7f87a2e55d675febe146bb93cf449ec6c1a0612b275fd2f61d6d4ac5)
(k 8 12 0xad40c51c7f81a6c3f95b4dd7c3055b271823064f1913187a324a44f94656d873193cf490ada93890cdd6d2632729a7a68d3d127a98b594a7b315184bd33850ba9ee6e97a6c60c6418d5a1313dd9c94a43374dada8cd1e06a71460c73728e52a8d36262ada6eda58ca348632107730b53053d9494d306336326226230f31d197ee75393aec9395d8c92f908a3a332748416b6313a3392954b0e4e486075b3d8a9157bbcb424f61a3ab721528a925e79484a3cb49798656e424de5a7f24e14661c9d5215327578772a50f4eda662c5))
(k 8 12 0x48430ad420e4e5aa433114a2952d4e84f5ac445aa5a1e54d13e079c6d4533310f2a4a52a590a84338a8a0d033498615f21232909ec90911474f6c3a68a991d879759797c466a22d28357833a4ca3c0ca1252834da7c9384a64f7f56a3a5461ec39889918b3b8bb32e14aea633d0b9c9ed23536d96c44a6ab65370a4750f10fa8dccee222a6d45372152aa4b490f13790d4cc628f794a418f29d192928c9c5a65ea08671549d94c3c5492f9486d23479b48771766b9e53321498abca52115b2f11d478a398d370f8184bf1a4de424dc586530fb198c295520a554cde4215277879294654206f52925192526946a4c9492151ee655ca8c866e4846166f2987c0d3ec1)))))
(br 155
(br 108
(k 8 11 0x2b441942c516ac315a3fa8e0cf4729ef6ab13628c3fa6d8a48632c919258c9f9a9735ec4153d559054fc669a14755c4462a32c91369aa66626d1424c8ad142c32e25d6324be62ab1428d109b8a625c53128a666a23446ae433632ad1475ed46c30ce19d632191928aae5218519c51bda6c1454690c644cb0a253213392127e3c92984a8ca2c564c54454324cf19ba9511360a55da8e045470aaedb43069fa8827ea267b6c660a29c62a6a3142e7634fcd736510a74d9f65e20a9b0b699d1aab2522890516dadca4ce9f1978c94715555d5b3b90ca74db2642c1)
(br 98
(k 8 11 0xacc945c6a6acc842e32d4c546079b8d4cb8d165f1509fabca44456a1ed4218329094aa4288f6998ca0c1fe221ec9ab05323044f557b19ee52a14f89e98329252a152b34598a393b5198890d4452a632d888b51b44f9ec2be42a55082627f87b0c157b1d6cf611e9b28f2d2324d8f75198a7c1dc9ba895158e222530f2a34790a95522535d0a9b6ab321534ad87f56cbad1e4229d4796cc451e5a56e42a5648d7313310d7a8c8451cce6b95b292628c81dea32987854c642b73554ca6ae28e6f2ca4668e2a6a78d14e54553ad9954c68e9b90a7d8305)
(br 83
(k 8 12 0x5ed5b15a4b49490f90ded362cb7b2235b8cd1c4bd36b6897ded198ac245e93d55855c84e22844a67b1115ac19a82b52960a7d520a13d83da6443c66252c13ddd6b60c194dd7069f1662a37f4faf60c194dd41fd3e27d2251e6b11b1aae32cd0a8c8455c668e2148cb04a9198ae85768f7b948512f6c98acbc5470a5458260d0fad9858a85296452a145ed569ba3c84468b1c65573d2e81ed373145415cd2bd28ecd8b1d1eb2ab3c919294454fe444990f7758caad9ad1)
(k 7 12 0xb930c99ad89ac44bd59c6419cbd8cb4414dbdcbd3628e1ecfe9b14a60d7c989831982884aba27cbda24f434485173351a37713e61d6d667f1423f8bbd8d2d87aa43f8ba156b33a8b33060a142b33066b1966ca412a7fbda3225e9d2424c89d6152164921243515e9fda217a0cf29559fc94815b633fa86133528220c55ca255d413fa64489d66a5dcabcd4ab9d4a8aae7f94c659b15))))
(br 151
(br 185
(k 7 11 0xd101936d3a81dc87bdb24fed14d896c266b151119a85b53f213060a254182aab2f472389ad5cee9f8787521c4a87f438ee51c51d0e3b9fef69b09f91e8e3034d4fceea964b642654214711a774fb661e27e7715759cee0ee9f87b659232e9f1211b3494f6ce2df4d4f6ae77242a4a7ac70192a55197cae0af98b245a72e9f23d1e0ac5)
(k 8 12 0x3453d21e64a9c9fb64878ab0a187a9e52275316c88790f8ab24828c31de1ed921e4a4acd1d560bf0f6c8879ec1e6d2ab64a9d377b19268877346526c843d92d921e43c4fca98ea9e52565b2d14684fe8e28ec120aa50a760a2ac9cde0c43d922829d5586caac2d8f655b254f7b4ddb43b86f6c8cd9686f15e838289b1dcc714aa787b144e4aca9da28a89f43c5aa0a5261f61345b229255a9c294c968c5466d6fc1b64454d93f88282b87aad4f7b4d8149bbaaf0f3b96b14960c3d4f2916a3460a87b65520ded919b2d14e5256f3796f41c1430c3b84f94ecbca55b6ba4c3d8b8b))
(br 159
(k 8 12 0x2858115219e53a8d8b670cf4565a454b0b16535911998894a9c46a32cf01ee83251692d6832946864929a3a7455a9d37674385ce8e9488d9c85595767dce3b199eb445663a59d31051ad451b16da11a8728ebf296486b14e5f33c0d731daf1635d31b98a6a233909fadcd52b7515633cab19e0bea8a75565d8e814e9d8eaac19d2a2a58a9f30e222ac67d346bca4cc955c0cd433f16085a89ac515a2666234733ee71d46cf632d91154a68228ec528d45222b5968a3956628559a5b3730b9d1e232d14e55c584eb152c2c1986c5306618586234755b66e61d43787b41a64c313a53af6b73506bdbc559af1655cacb2a08e9f41abf47adca632cd)
(k 8 12 0x3648cb4423b4d6cc848a88a8474f8b4b0ec2cd8ccd466cb43153e26a267769f6c882b3da21aca32f8c122ad123a6185ab0d32d947cc4264c527b199894d60c2e5b3390a953d0433c4db64d19cd6468aeb4507bbd88aacabd3663227d8b319086b14eacc844f8f22ea8d2e4bdd6642d9136584831a23253775b68bae6d41af86c9828d1524e86f234baa05829f62c1437952232695e86095a9e88f37b1430515b1ad6abc653ecd94d6c306521831d90862a6c57d163153667136b281ed377b8ea9d921532966857e7b1d0c9af68d1528b6797b5454f210cd4e81551a58d16676787b19e8d2a2992631d53ca5a223b212a22bf7530643392b24859205dbdc863b3115a5ec674d84d9ed4e2a44d91a5f2a2a70a8eaed6546c6414cd13646a86f6675585095220a9d235566711a54a9d9e61ca5b367)))))))
(br 140
(br 108
(br 129
(br 130
(br 145
(k 8 13 0x27d9aaad6c35c555153a2fe6713ea966d24234559d6aa0b29d15b0d59a58d1aa10a166b1430caa0429451aa166d553e65d2930c609628ba7daf35117559875342862f7f4f8a6d3d7f8e8c3142b16bcf4615174698509b174e8cab0223b83bbd2c588cba2d8667d7f1615260a346b942b52fa30d3d515429dbf8a693b7913dc0846aa68aa114f55adce4589562d427cc69d22e548b14e9aef2628214ab50894aa58a9f668c50fe18a7f0a9b1b166b4fe5c2eaa94fd6d8628c58a9c60962538546e7838ba7daf37)
(br 155
(k 7 11 0xc6c909f84aac618c9028a8ca9c1ab6c310950879a8aae9a891921421d866dd50928a8d86055b1a138513e2359b3f9634248e2354f4319a4a91a67558848d7b69b433a8a8d0a14f86db08e2cd58c545971aae8ab27c5471abea74aa29c0edbf2ae146c6fe3249f4a830d1eab1551a67b68536fe9f32612c1)
(k 8 12 0x15b35cadd1ca885cd8b47d5d9e18fa8b174ba6cf456efe0f75ba59ae2f2b113f4d302c10add04becfa3cd455b0613a8eb3f162bec129a4a8ab28ed6c1dfe8e2245e583831561dd1620d8755d1ecfa5ce46694faa9ae3368e09fbf9574708da3b0464b3e5209f6bdbcb699f7f05bedac1162cfbfd1c0ceb10ce54a7f0661d6e6a2cb3d2d49e860e370229ea1142a9a2a34147559540a255c2b07020cecfa2a76731b1560e29d67884b043c8a38cee660ac45083499b478a84ec2582ab11aa2b3e6a2c45895551d56cd1564f8d18eb0451cbb97755f363195755c751a51438c753acf94850955d0ac22a6a29ea34156cf589a48a88d1629d67d14ae89dc28b130460ad4307129d67c767343)))
(br 102
(br 88
(k 8 12 0x28f2921f3d042a853e23e8f350b58e8c1a2cab0a150d16c19574b13e45833a15790d7435591e6a23cd70a2a86b72902148e9f5091123b75bc823dcd4b6bcd4f73f11dba8bedd54506ae0cd41b66aad508b0961b1a8b290c727d0b3d6bc8c9b821e7f494f6462e3370a1ce868aacca5d0ea2455643ab68211aab21c2367ed70ab1e53dcad0c5b4ea55a3e6a13e351a232957ce8d71429fba97421c50a2eea12235a4ab65315)
(k 8 14 0x28a520aa8931a34063a69b4949110533496e9a5146b141b66a2843683dc44d248c88924ea8362aa4b087594a222a31d0b89af359fc4411128a7462aa4f68aca506508c191131cd48905d143755866b2310e5866a94c551ab92462e6ea1451594828a0e3aad11d28444a7d524fca128e8ba3546c327a9b89f0b250a366a29c2ab7b9ad3c51ee7173d8bcaaa11b5514788de66b730d2344a94694394848a9d1714f4328ea99a97c3451a9b8174889d6f2b79ac12b798891aa7161b48a0a36ab479a9b67e1759bde54318b48856dd45a95a833aca408737a084dcce0d68749948672c629f0fd7a844a89587a7b439aa362a26f4d4a51d1292ef4bb1a841aeae29c5387f29f625125220e836f29e29eee6746d5646ab))
(br 98
(k 8 13 0x234a112ab50b93c92a9b1474883aca51127e8d6b828f739fa363aa31210da44cf55203aa8e62690aa4741e95b3d3488e9d42a9a546a90a28ba521b49d9a8891ac4485d4ecf63ab9419422e413b174a5733d23a07536922c19aa421a4ad14288ae67a6b03a8609b62f355ca542a2d70d71761a8d1a9f13e2854e15154a7c94a9e3a0f7754552a4c44e91aa5b072330689147263292f8b5c8caecc6a2029ca35191cff071d455464c41769a9bd1642c9)
(br 138
(k 8 14 0x11a36ac4235832110f58cf41b6ea19c5d742a11569ed0c1554233a874d067b049e98ea15cd051a15da08a10ba23542c1a6dd4a38c6d06462ae6f21648cf05d9acf450d9e33e928d2822e5420ceab9884d5573da19b5629505fba81a5560a2a30a3294fdd4ea28c26aa0a8555a7a865549ed0cc64aaac486aaa18675169238e271d6ea9f468c109ba4659256eaa328e50545918ab9bc85922848b2727525229e671424fc6b6f14f3389f5a2344590f5713ed73a815652a111650eb450d8e26f2921d17932829a86721d1611729689d42b751ae4254226aa1a2d242ea6a21c50dbc4599c508a13389f5a22ccf07945a1ca1942abc989f8ab3cdd426cf2b93a9b562ad)
(br 142
(k 8 14 0x19eb905150d1aab1721753aae51a0c1c1b5d866494329d11129c2917c5929a1a35566b09f5c8cf0d6c34689fd0d31017e86aacfd1a4d4a9349ac9fb162166255d93535310cf8b94f3fa1975573d0755c91703fc8dae8d618c706b2fc5d56a30a8c8cca48c6790ec5a3c21e4660b5c6099f434688728e5122e26347339c463a2e6b55ac433e8619f43b2917a38a2d0c8b8cfa1d94d608b48d9547246538ab2f8872a59f7512383518a928c4c50f1750648d1a9f145359171939acc436931b2a8a9ad0cd25141233fa199398cd4baab9e89b28a1b50ac909faeb3522e6bbc836a149fcd6624f44283fdd4db3116542b04cfa1aac3a9ae4e4cfa1a3562ad067ca68614336aac1a3934798650ca38cf8be4ca6a630f559767a2625f262224cfa1a745399f3f5189eb073f0cf3051f9711e45eda0873f329d42759e60c3d62b5)
(k 7 11 0x1ed234c42355a27a90d1d065f2422aa8d9e8306868d56e4c26347088cfd31a3ea696750d23d9216085054f4b98c3c52d3a28cae15ba59ec90b06be08f9b82ba3e2f0f24251b5eeac30508a18ba86832422752b0f4082fce443edf5527a1065f43e9743469175d423e2e287175190f4b3ab3c6b84ed7c6d19e608db8304d4ff463046d6bdd4ea304ba8134f375ae8a5a87759ecc61eb1))))))
(br 161
(br 139
(br 130
(k 8 12 0x1424aaac13f5156e6e8915b9b8d79ab04ab98314757bf8a2aa29d13f8315fa5a4dae312545874d64c8c5dcbbab79744856ea3979182b883549568913a2ae1323306fe4f44f54d91d44a8b2a2568acf13e43ad66348947d6d9229a6929acda38a08aba8a2429655a4eca2ae8ec108d3191e68b3e3b270c1dac5aea22c4a895f3f97918952ba24d834ed14c2c758227a8d2a269182c68b2e853a9ed14113655772e2cb4b13b5747c759f39)
(br 142
(k 8 13 0x1873f28a43d1ab108d3a8cf4a70a328cf30667cfd4775135b289a57c46a6b65c28cb4b02965fbaaa50a55d5f33e8a5d4346aecf2e61b6bf3f9acf40af679aeca4c4558cf4fd1a649ac4fe6aa29767a12249cfc24e7f3133d4621468a3433ce649aad62ad024c5fa8cfcc1a58192a9a8cfc64aa29fcc67ac50126ab368abaa2d1679767a1273f0939fa241d4711bb3d46204d133a4f5a224ccf329dc05d1d59e8f1b8c1429c562b51275588d44858852cbeb13582fac5268d3560e25f49aae7ecd)
(k 7 12 0x33c4eabab119e6b9459c9312561f7519d2bb0fb2ab74b0cf87cf452e6a2367a4d44d69b4b4f44f65205151dd53d27e204db4b9aa0c9a9239ea353e48d5b0a39fe0c2975b9395b15135cfe460c423c89ad92e633d64b145c98657c9356caddd5565144d4ab4f84317cd33f9489ccfd2313f2f912c31239a830a69a8a828921e6da6a7d1a273954a5452ea0a12b5277136cd446a8a4f452d5b5b9ac8d62cd)))
(br 154
(br 79
(br 96
(k 6 10 0x568752848aa352b750b91a255c755a43c3aa858b4b08d8a9791724dcae57a5a8e9d55a2858b2f0ce92a8da2a1305)
(br 54
(k 7 9 0x9d12258b3428210d62b93aab43a8cd8282ba2c6b198cd07554b14ad49a841ae9612275414c65cc8ecc42390a1e5553fac48121aac829720cc93668cd18a2859b3f1396694315c0905b093932a82c56828d02e4eaa122a14542cdba93f2828d9e93d2b45090221ceac50ab50b36962822464735d42ab22a91abe0a83)
(k 8 15 0x27eab156ad02b4ea2ed2c34cf506c513a629570aac6dbd9a414bb8afab8af04d20e26decd9c8a5ab4b8b14ab8b7e0d3dd5977a5b367e2fed71558299b778d9052ae2b75735e134b0b15698a2c59b3f0752346bc14adb36ef1b21c8c3459a2b5623341415ccdd2a34491669d450a828d15a2acad66ac6ea2ac5352a35c572bd5a759786950455ac67a15ea12c60a4c42bc5d59ab915f054a82e6ea979d55ad107f2bcea428ad3cac4862828d11abc8b10f24c5292e547750792b95f2f3aab461411d4141ab4ea13935a8462d051acd15e58c14a315)))
(br 103
(k 7 12 0x2c49cc1428d1aad25a5dd478d83761972b50ab4fe7a2728b0e78348cab58843ac4236eaa593f9ec755a1cc4e4e7751713baae9bd2c23c715893f46cf56a82b4458858742a4ac431a5cab6822e51a2ac8d58dd53d8a84de1f4b14130e1f7521e3b9939fa3451cce4c61eb15a9395160a95)
(k 8 14 0xa153450c143a90f5aa0ac10c0ce6461275735e7ea90d75ec9e11b5acc523318368beb51719b8936bb367e2ae06b15306f64f021a9e460933aab62a14f2f415826311d5693d4bcc15a8932968310d1566cfda215aa70693893d6889babca399c6b150b93a898904913491a6d4a92f4f464e46654544fd222631d3489186b60c749e8a11a4c984e91bac551aad24634491c74d20d2b09c40736b97941e8541c293f25417caaca6ee1b45fc4e0cc4a833d33a8441b451acd63aac46d6a5d51b4a6460cb5f27aab08f1c556cd0933691d2fad67e13966a3a2349322c872316a0d53d668a15244d9421fd577556c55a221eb508d60c149e93d9d846a3cd14ff0682c552a2ac23557150da23509608a4e0d7527e157759499e2a2469faae3aad0a152d262f81fcbe871ae10cceab9186d2345688eab8ab358eb1)))
(br 159
(br 142
(k 8 13 0x1712e2cd2c4668b558dd448d75aecbc29c9394f632e22aeeb572f99f29031777a5996ea5159a2eb7105f22696655a8830a2a5a5ec962d442c4288b1324bf754ea8a1514c4d2c962834d44348bb3110a23ce2b15acf4af8da1266d5a8ad1620cc7556a3443962b5678bea446793daa8b1a2a742189ed54dacd0baa7a6d498a7218b167ad556d110e335266149e8ca05f51af6a5a3707551469ed14183aaa8b7d3588553ab43446546a8a42b3556c727a4f4c18ab60f0a75ba844e0cb14f68a5d45c6eb512973d0c951af6a5e0eaa2a458a5275097b0675bcd544498345569553442148636aacaa922515a28d6697d306a594d91d4415da6946a229b51449828d08144848ea38328a0d8a9f)
(k 8 12 0x15f2fb23093368b55d53dafcb4568c9942ad8a927244b09a35514254b5d9a6798628ac510634c5454877489424f4c8ac315b181ac67509a3a1aab353f4d11a5356a2e2a6cf52f30d8a10e091b8cf6462469165545a6b142869b154fb24123b8a7c61992a99e89f35c53cb1b8cf54508346962534286eabb9860d71add563455497d9a2c4c5145649865899ea918a9f9694915a46962d729ac28cda4a7c1638d56b462b29))
(br 104
(k 8 12 0x48cb28559752966c542b562678cf24655aa8ab304cfa2c744756213ecd476e65551d454ab0509883cab6cb155887533458ad63a2c5474748a9829f8282c4ea6697b2c4cf5ac742ac9f60c14424151d07352e4e23b05bdb3c2471d4164e8aa7c24f1d6790547527918b5075a0ab62ab1b989ed04a6b34195626696b1d2124266e0bfd353f230b13ac548eb3e4f05c6d742c6463343a944cf0ea5543193e754e99aab17b246b136893a1c47ac59eb58e893e343191d58858b342bd2a434fc8c5ab3e0b71)
(k 7 11 0x32497992c510fa0a8a58b341959e5c46698b5191c7458a8e23acf04ec74cdcb8cfddd37b5c8e7305041b1502172c5142cd2a430653454684554112a555434d66a34a2aaa61555448ca5155a66c755615a91c7455aaa94c556226291c74439413047965e9a8d060c54cd5051a11285183a89944c52348982ad15591b363aab22a21c476468aaaeaa3cac6bac7)))))
(br 145
(br 130
(br 139
(k 7 10 0x1791775b1765169a66ceca291a66cdc5fcbbad8bb326765144fd6c336eaa6d466f0914d29b7f5d95b08d0a34fa76ff79a294d067c39814edfe7b272be4f56f459611349ee06964f46d0d258a34207029d0da2c51a081c6e053a59bc845d7c4f7034b1761465de1ebeabdfcaf96bc3cdd42146c19775f276206bf8709dc0d2daf39)
(br 144
(k 7 11 0x314c916ad71ae348c12aab131464a56126d12a6b855b041353ea12aa95848c9134d7a2d349c9354e6aa4e555c082a71a545391769cd7753793484197520cb38d27261d37162c72ec9fc6a84aed568a8d08db1c165628b9c828ea2b16b8c52142df552c8aa9458a8d0b7d551a2358a8916fbf96f288855893965d55b8a853ecd)
(k 8 12 0x3348ed448e8cd2553f4d0cd50cdc4a90b3d1375151a3046917ca29455794d34a558b358c0d16aa2a26905166d549eb14d711d97a722528d206aa275aeab0bb9c88e97c38b36aa4e44994e65272716bac58f5d0b1aa88b11a66a7d4205946849d3daea7040d44d146824ce29d6b89f0ce49a3542ab0be6684fb354229c17c6d66a844559a716bac58e314c716b16b58d8e6e3029d2e2cd50ce5534915fbc8a7b788729efe30e516ee9f19b55ad82c77f28a7dae2ec33562d70c14a8b16b98a32a5512946d14534da5346a4a51acd50a7e2a58cb1a7c0753bde52a2aea12ab6f2c6a5de53f7f176179a6d1427c9acd508c1162cdaad6e7229a951ae35d62c70c54a8c136860aaa50a569a0a2a1668812ac794ea7e1335)))
(br 142
(k 8 13 0x13953c9c898aad3a053a7d5727aa955263395a979554c6a5e4e56251498d955a669d49895593ad6bad115a2a327aa8b12ad8e594d7315534914baa98a25e9d156adbc85d6c7799ccd46292fc58b589f2a6ead73169e032dd552d713e66b16e619949e0c5df172f0934e8b13358f75aa85c6eab997734458b1f1755056aac55a7ca958b5c4fae20a29f29aa9a8b167a0b3850caa929a1641947158aa6eb450a7ae6c0dd51a55cd497b12a681ab1eeb55058b449eaa68a0933aa7c97b46aa2bc9e9739791e6aad12f2c8d754ad4325525453d11b2f4fb16f33f)
(br 138
(br 99
(k 7 10 0x9a35c6ba1f0656cbad3e762aaada9f3ba095b1836f0a24d2f253eaa67a68aab36522842b74150ce44fd9b5519a49b5d568d15a5f59a4eca0a5235468ad13f66a35ae094d268aad1269c93b4a5163f85715a5f43b3542b1)
(k 8 12 0x284c1584978b1b155566d04a498a5c54966ca4568ad3355615aab6b849b3542b11424ec55a852a10e6b2f25114e6714ea7dbd5ac915a4686797919b419fa345dac54262826f2f3aab4615722355ad7079668ea2542b65b28b351aa10608c6931820b787a09451ac54fcd41a55a28aad2c942087c1a769f6284fd576f0d2931868b18aaaa7e9a1dc9a955c6cfc2e59e8b1555585559b8da68c55e6769fa08c3a845910e28aa19dab4a282acdaa166a7c4e53d508b9aaa5562284695145be8ac52aa5568a8b062a1e8a34a5593211566687527e520953695a24c5c55a8b66d542934556836ce4ad66a8562d1))
(br 102
(br 88
(k 7 11 0xbea84d70c589fbedc67f752d42158e94921bed54689ae345215093f15a508d653452b610a1adfc5dcdab94f84f9177f28d5a0f231cdaade08bacfc9fca5ae55c1393a95a87ab88b53b4455846d42852d8ab3aa7c1e55a1af1b4289ca84559c4268cead1ab1eab35)
(k 8 13 0x84d5eaa9f56c20d5235d563153e282d7141aab44c306b55862a8b3f4d5069f3aca48b819d268ba85520d71745863a7e831ae5558e8bcf4688d7142c73468b290959c862d073f12b39508c76b8833442a8674ab1eab4d27e0cf5b9c8489acc76b8d11a33f14f2375b33b1eab355588ba24ba8c5156a142cf442a8b2924e9ca7e32eaacfec222ec524e8ba7ea1a08c52ff855564222e9531449ccf552195518a212aa62984a14485914285041a1643550a8e167e90b14a34d2aa18a9122ea0a84da504688156b7395cd548ba42c51392b71b2d952a128cd53e8d))
(k 8 13 0x9ca9d554c4d72aa286721527f6bb0cc0aaa9894b20542cf0a108d54b5e8a0be9ec8662b112145e829488d9e8950ee1dc17d26d79faa44fdaf179a89eca44097528298d2ceb350ad9a86d51502a1122349499482eae682175289172c6a7dbe7e90ae4584c1358d721e36919a860a4c90921a08bb2192160c5e8a8d4f80eca951cfc3138351a971705497c636829fe5e9a15f6f14da895f17468a901af1b3b44a7d5b2128a29b512a36f0a6a46e2a99f8a92df8914d4fcc6424a56b2a34d26257c84a2842dd442d35233f8bcf592c5)))))
(br 141
(br 97
(k 6 11 0x33c4499a8a8adcf4a3b35533f0c524c9f2a6b627e4f99c304cf4a91545af64fdfe8e51d976bcd429a8962889668b5165a6b15af21)
(br 73
(k 8 14 0x4153f28e87a96416b7351355a8bb82c849392114f35318179cacd68e8d34e2aacda3d04aad3e7e1070501b4ce8d50b358eab15b8aa421574752c19d8f5b9a8bb0a136b34ad957159fac4a589f454839f94b1633f27e8e15f3bac58e2ee3058f4b0b16393520c60d2d3f47bf80a746a5f479f814e6746b344be8f0563aac2f850a9c61e8e5f66890c15822ae2ab10ee52d8e14c6b43d4e9fade0c2ae2a11ac7054a359a9f2c69213f4b4542aaa71828a9bc834f9575b9ad8c43d4e26ab541552455056885eda32717b6894e6319a568a094ed1aacfc19a8daa836b3522c75592714e49c9f7b242689dc8ab1c2b59a344c78acfd6225f3f056d3466a1f83bc8c53372b3518a2983066b6f0cd15d6cd64d44326f0e29697b0f3587a9c8aa924ec8adc67f27048a358a2241ad1aa72c59a083adc54c182b1d3f73)
(k 8 11 0x21cab0ee9db3c2ad4e25ac120a55d35032127a8292755853dec199dd62d11566888a8a6a2b412aa6ba36925ccc14566aab14d3248ac169252d151856092f8adce6a9f31d8c31a7e18ca68879fe0e421128ad25351494869e4d56f9f89ad2c2a5aeb7cfcc7730a296a5231446c566a0ea514b55a18e3b8cd6bd348954e0d3e26a9f1ae44b1cbf823c67468cd20aa94fd1c9aa0a13f46cd6f2028b351b85aab1eb7831494fe4e4fc4fa9e13554b367e6b6b9150d79f84327e8a9ad1acd22b0563dcd5683)))
(br 157
(br 81
(k 7 11 0x28ac758dd4b531431d621632d5a98a0eab1314a3310cd31537468c557d376489fa2eb522e45d49a6c15568928e9b8ab4a9552feb99bc2b4556e6d709b4fba945a4aad8e55cc7149c1aac3264215ac99f8791bc2559a5255aab2c849e7f412f262c851b7302889c6bd5c48963639acdd3f15121469522631712d5492b355a89aa562acf)
(br 73
(br 88
(k 7 11 0x13522f311173f22246836aec4ff0739b6887cc67a1473385f5dcfe5ab52aa4868a2866a35d631ae389a25493f730d738833a35426d9fb34af86731cde2349d60c149b97fa48d719a33672a1208d119a9f47835ca19aa7cbf9562866ed1b18aaa8a3689f107420c137d144fa3e937f12a3459a27c46a551f75b98ad263350db2118b0ad45cdd0f2b86be2468ab4db571354a89bab5a253d5563dd72715)
(k 8 14 0x2348b88bd948d9aad427e8d4ac548a866b16429f90f3048113f27f4b2ed8a60890ab4bb8aa366a4565224244d3423536c1176508c11771546cdc549766f828479bc9a882cd70e18335a5dfc2b6bf95bbac566b37b1826b3762c450519a41576791020aac53360aa1096cd5212ed8a0244a61f26a6953b167e414cd4490560897a9b3f141bcc845d57fca8c10d22b46916dd6f3358aa36e69f1170d21b55523d1b355a8c705acfcc746a562a06b99ce20e25099d2a8d2221d4a101a9545094cce9546d34346524d43f99333b1d1b15668348ea45c243938b99d1b4718e4d6c73935e0aab))
(k 8 11 0x13f5494749da22b55527ed76387b41460acb35bfa6eab2921ec82b04bac566a49c31697479f9153250510560a2b35bf9492968293d4b62b359ba7c22a8b58882d6c55450905aacd6feab638c718e0ad50a2e2ab16889898ccf13727ac413d625ec9898d92315032127a2aa9898d5614ead30a262cf9ba4e4f58b44324cf9b887ac458a551e3350515a6b0d6a14c55717082a54f61ed4e5fd0e334911498a93145562ad55b1ee673)))
(br 97
(k 8 13 0x49c62a0aada24cf146baaaa4759a4a5730759688ea23711422359b4d28a258a4dc2eaa6b251162cf435d6a4a464c458b2d0d7ba93735d6a14d41a4c6be0d4762c75533f28e9fa6e1dd26969054f8535af3f27eaba8e7b13f5ab3d533512635d521af3f9686326a5159246d358a28e93d349fac59a35cadc9c6b93f3782c84bc84fcfc4fe52c59e8275953351e33f0339828b5524a699e57e7f3d8e8669475a96162cfcc19698b6cc10d93a6d1cb4e0c23c935a98382b04165bbce60a0ee8f5ab3e6e474319264d4478c72da389f4f52d24c314cd96d1d134d0cd3169a23bbf49975c188f16a4d5525fa3cfc51d2d4756a24e0ac108f5ab3ee633482a7c23c9bb060ac909ade59a1525f62d1eb717)
(br 81
(k 7 12 0x8b16a45c476e66362aa44598e5a8a931c54dcd8b668a98eac46b8d79a88f35d6a3351d0cdb9cd58eab02ad6a62cfd522c58e2e73f31c1d56228f3f8eab45cca8b253ec528cc49f98327f738b93f45c64ab409ea34bf3f5485f0d69d63c74908b4dce2f055582e6228ecfc1071d56a2c4741e95ec92358a5360b5120a46b353e89242243359b9212a49aad51d9f85aa3c1ae0a095829a51e366af50cde2ecf)
(br 73
(br 103
(k 6 8 0x1551a08d35aa435b463aad2423488ecfd0eb50ee4864e274bb1ac2a5568f1524e837272a15a97e2f05)
(br 79
(k 7 13 0x29acdbfc9d8f5d24e44983491428795b43cf64dc9160cd446a3a1d4a1628c5c9c1ae3a8c735476e2a69b48966cfc56c50903719a95b9094d048a858a1528d2c59b354767e3344191b1d41512414a118a4120aa89429b245838303aa6c4191b1d5693511260c7407b349ad528314d40a845d91260a358a58d210b1508a96295b3f0c5549627b23a89669515344db0460869112cdadc9e0b73)
(k 8 12 0x9fa2e11a8f327319aad40dd524fc43305a215535cbf3f0c7aab0463cc53a1829fd553156c745564e22e63c3eeab1a120611ad1f4d44446cd44888f419ae5ce8f1d06e5497e7ecd12768a2e18f2745d066b84f31c51f27172c8a8a1254509c9c5d124748b9d5830519a2ee0a26a5dad42855a5543891a50cd5aecd0d7669352f86bdd46bcd555468344be8f5ac767e4745693f43d1d5ae4e621644a96b2d18f1d1176b92a2549d2cc1582b1)))
(br 65
(br 185
(k 8 12 0x4849691d54cfc4fd522255f17082b1e4e096e34be1728ecb68f4d17982d6e2e0b94451a28e7b11735c865f9aad44d435843a3d351a58c96a6b4788b341aea9c18479c723b446baa68f1d9faac9f95a4d4635ad8a45c3166b0f031c3e6b3123a4d4752858a2349adbc62888d366aa966cfcda23aadd242aeb7211aeb4aee416b71723a4759a06c6328f6b62cfd1235d4724f0525a9a96993888a74af2a67ec526a9391d1724d41d6e2a6b1553119fb34f69f2de969050878ea0b8527f6f6885f0be470eeaf0b95aa3e2ecf)
(k 8 13 0x35cfc19a5f105ad8a49aeff2763856e6ab54744393728e87689474dcd75494f26a5f63b367eab0cd2b6a4c9cf623aadd2512334b58c6c51114d58a4459a0755cb14628889d423aac639ab35525bd47969b415e752858a51d4f56d9a7b9fa7c4d58e4f8bba866e4d45353566a34152cd35a8f1d23ac90cd4b537a6850b1490b366a8ea7c96a3a063b34d68d06baa4c7c5c75565f9f806b63c767eab1219b9051059bd6e2e3154d2a31d9fa7d122af354dc4b56a1463b3f26a172a19b91dc5c5d9f83))
(k 6 9 0x3146b8ecfc688d193947d193706b9386b9baa67e24f7f2aa4b459505d5c9cd78b63aac2e2a98e868d74b9cd69a52422e6e87cd58228e750bca9eeea3b346fe8f8b23a62cde7e9f))))))))))
(br 130
(br 104
(br 103
(br 129
(k 7 10 0x4f51a5f13d1099edce3a8f27b4b095106ad9572d6e68f98d1c1574f53846ab729a3c6ca28a92d67a4745a90f8745c45d5e632308da88ad2341551a248ad50ad65223b5123ac12b25763ab59291d2f44a8af50ab43a8ad50ad66343)
(k 8 13 0x4dc3188f8b8ad84dcc3488eab5218b82c83b5097c8f06728e5f8bd6d372f61a4a38ad548675a97e2f7393a4c598c92b6f612a548635ab240eb7b55d1c2c4932a28d549255ac743f87fa895a5d5515adc44a88f4691d608af0952391e735ac5e4f430a6d456a08e9a51b4d30450da3318bb59ad6ba2b44795ea8ad4c18b85da54a4ab4a185152b5dc693737d9456ac62a2842c54249ab6121822548da6aec5352ac9109348b2b050e1436557ab6432308d2869b5685dcc645b2448cee26b43bdab54e296adaec91a86c90b5ad8afdce8215ab5a1dc64e22c2b6f74160c458a0aaef74306d5382d6868d23ace8f1b))
(br 88
(br 145
(k 8 12 0x132bd2b46388b9397ca2a4284a1c5a4ca5691a5496a0c78da7cad66ca4b496a2a42eec4d763681a168b3d093c759a5e91a13ebd23449c556869791d3ecd0cdaba8a2f450c8ecd4f82aaf48d5d993c54288bb3410d9ab1a7c54a42bb0abc0d531d4c9715250305ed0eae63c264b510a2aed7a0f23a8aa9f66945192327626d0694faf4a289f5e9550a1455ea7cc93884f6e2a49b42f8c73489322d9a710d2292aaa2d9a554abd261258c5a69309a291d5b15)
(k 8 13 0x485273b179a3c0c2b64215b212429b8ad93856c2456c86e74b4985167a6d426864252123a7b15a51521a39b6073126a29c9393c569dcc7b98cd0da1e4855eaecc9ab526277730cd2ff4737956938d83f87f1aa7ca4ab45e99a56856cdc93d74da730516c6cd9b85e99a9f0c6dd5693fab66a0753b9166d2f6ba43a1826c7f15756f37319b8b2cdca28433fca686ad1319b866aacbfb2a66cdc4c95b31a1d1e071507fa3866a7cad9b88ea9d17149568cda8cde120e76b24c8eae3372125488f13e5689f5748e7f66aae4e5ccab0bb28aada4c541fd3e2f576293152933d56c243c81ce4f7357c234e73726f9b5d845ab525a3c8676234cd0cda1c740ff373988b66ab60619a5246dadaac0ef5f1989f2d8a9558af8cc5b0daab16ecc336222ec2aa7d0a0fe69334499025f56e6636b3))
(br 93
(k 8 12 0x22ea14f45093d549b423673b9836d3515b1836a84a721e469504ac8e6247ad426ca91424d9e95524c4567a8ec8d2a24cb304354a4243c8d1a9f12624d82050e162a0875694e63b99cc0fea12b91a2f8ad43a4c2b8a8c851a0df4749d2f2f81e55b652c7894bc84c94d2b39d849ec611a4749c1ae76a7599a6362151d14f2f06723c4ca7e4e23d7f8b8459bc59a3c9f9b89913e85539a455d3e27b2fc79272ae9795460a36b60793055b6513b265829fbfa1e46bd)
(br 138
(k 8 12 0x2649505d49ad44ad5481906137819d5322f65988f819d56a29a67206754ad1c3a89919b1b3044213379049c6ee2759785a9d418cda19d1b5aa4c8d893b1849ced1b26a4c60743b4971939fcd2ad14eb291b07313269b184c9a68f4302d6c64197a4d061499dd94848bf2f059a7aa13f9a55abd15e4bd2340d5a4c481d0c8f5a81232b9b55a8b11e1c52ab5538730d297c6c2866f0332a4beba1a607433fb24b780a166dccfe4dec63b598568f20ae7f50cdc18542349366f49828a0cb18ad1a4cdb9a4c5cc7649ace360adbfd1450d5c2aaaf4ad742b6af7111616685348304aaa12659aa715a66a4e4633442ab456927570adab83b845d5ed2ad3a9245396c4deb65a6aea3937256c67f12a10a0d261d6d155a0fe695e8a12659b4903aaccc12f50a2ae3fc245fefb454ad76869f)
(k 7 11 0xb504366acca8c8c1837f91d745a945ae98e1a463b356631c4fd75831b05aaad665a433687519189bc8eba27c4facc648bb98ecd4fc8e3648d5b1823254b2aeef43193378189f15a28b2364aa4b8a3a57592b50b34f84fa5440cdaad55993099e8326ca07960dccb34fcecb99665fd73a58b30b5a889b60aae872728650d820ae9b56a4faad671b0679b888cc59219b5146c4741238a82c155c0e8ea7)))))
(br 100
(br 129
(br 155
(k 7 11 0x1b5312625aa424d65c4e4b560836a8c22c46638115a263ad5449ab1084cc4546479726890d945e89dd6d44c62b29d151a3acb31c0b145e8afa3856d0eca51ca1d94c283fdec3fc84ce54531a1eb49a2b49d386512a255ecaa3e14a395135b31b2d0cc627d711ae54543772b60f77bbfd1c2b5aec2d9703150c15a8b8cc55a30460aca735e87f18a2657591a2a6095457451aaf51919835922aa8cc53b29)
(k 8 13 0x51d9f390add458a17c5eefea32b68b678b5951b9c74b1a3cc40bbb3e8b4b33656d3e515634794856d4f53b3ca7c54a286bc54cfc0d1e731b0a35653a19f5b16210a56a745693b8150dfe8a2fe2ab5729eb6cf177ad8bbb1a2f61251abc56722df77053ddc53b5e537f0a333ea24a415d46cfbfd5c908c5a884854663063c3a9c2b88b43d5d9f4f0a7628a2ddcbfd5e522f49d29d9f5b98c8c544b56295708ed5d835d09d518bbc76af516788e95158b042557a5968a13a1be5c15fcbd9582a898e3acf182a8a8f159c9512f633eaec12a30909db2c546784257b658a855e3a55d3f5114755cd62f7154fd975a630b2dbcbe8b828ea2c50bdb2c54c591750b3eee4e46ad9bbdd468f6b9894b20d6522a60a7c5662a636a331131ced14aba2a2c68aad14e5194514657b293ebd2a29895160c765343))
(br 139
(k 8 12 0x242b10484b2894f8b9a7cb9b3ab198a8c2ef390b534cdd9e31411eb593b3ee65cc17d47938477069b11db99472ef51c19a66ecf5195b305874b15ba88adc24a3ce66228e51f3b3128a60e3a2c2c2c753115727a3b056214751262a92b6b52b7096294b28a5aa0ca8b126928a2d74532ac455d55a8c749894b9e8c4cc4d251562575618ece59f4313952d6255ca194d98ad41a5774509d33eae33e8b0916a2b56227c50a62695d90962c86b656c274bd51c2457952535872103590c87adaeccf0a29971ab1a88a196b5116b2b777a1898a76ff451625456a4c452d43454ece67b23)
(br 144
(k 8 11 0x56ca6ab73113151d1c67986595474fcdc2e6a962854b15864c5472f28e4bee661c6ca68c5568bb15b2718a774a898a2a23c8b654bd7a2ecc529a176bda88a6d448ba3cc42f6a257828cdd171551cec588c99438f0a10d2895ea2c4eeb215aaf98a12c5b2843a7c4a97a8b0b12f516cf1093b8a921d3ec5ad89bb1431b3162842a7cc526d342a4bb978c54faf6a249c632a2772ba25428cbb9da169a28d5a9f1823694d2ba6d429592ab4556a2c555161829f1659d90f1a0d28942af62b23)
(k 8 11 0x2c651c9c94a2a274ab1659ea5f73398a8c55071b16123b516790912a851b1429c62a49c514ae49e3acf2ca9ba5f1560d0c8e862aa49d10b8d348629dc4f916695191513d8ae4c8aa2d6116a2645aa24cfcfd44e218a4e4bf6547462cbd021155653e97a1d83230a2d453a2964089ea2d4323143448a59a542cf9c8214d2254d8a14e35130227b459c93a13e6f247772aa862a14391a9ca68a15453d9188ed0d2367ce55349))))
(br 98
(br 88
(br 142
(k 5 7 0x14b16e871711730686526460a4c8ea29932c249e93d9195d54484cf466983294c68703)
(k 8 13 0x42430613170cd8b9310b39ab360612149a36c718d276b50cdc9a972149c5c6695133622335830333d1c9daa234a1240c478ff23444c10c123e4e4a606752baa8818d764249c91c8494c0d8289668bd1031b51240c4a607612662a1b44a5552a9fe46cd5086924b0907f8495536cf449612bd2469288f0c791d56b648d358a8306fe2248fc4ae3239080cb373f86544ca44845b549468f81b34de9f0bd8a915348264f28aaf6620db3d0919fc919e532bd848518db030fe224da18289328919546d50a7cb08a7ca646c766b5cb58f2166819e428e33a2fad2966642ceb7759de34f321081a6cf2c1988438c11a526449b42aa7f36a843050e053553f99422e8aa1d461b432af4b331cfe798490319c4851249b044f9554989a9a424f266d8ac241b50e07355499949189f10ec78aa844c9e59aad))
(br 94
(k 8 14 0x9f07f41a75311974f856cbc9f5dc84598ad31a97d466227c0c431d3eae8a3b0946a28324254662798a8519944bd061fe4628d66552ba6b976790a38b897aecf33131a2472fa8c86120be4f5153ccc445491a765fefa9ec24a2123a59235198e51ae835cf228d06510bb919235198f278b8891e44dca28d02636b2895d4663a0e07514ea645664a0ab3122461b3c4bcf28d9b6421b49d17650dae1b55b312fa486b22438db089d26e90e36a231b61b2c8ccf8499546d3b09f2c2c7a8aaf2312f23ce63f84f9fc83584da4e8ad13cf3352a291c840a3d0cae835191a6188da0c349fd3f038aa8427cbb127aec7423a3d28c96a223d9e54414341df50908f4fa3b03a894481a12ad9890316b1e4a323126cf11741863125a8abb294fa258624650d035d30eb194726292c76a3032a3211425da3a2b2a156c24bea9)
(br 79
(br 80
(k 8 13 0x1092471512384aa418e8336836b35821410dac16692d3d84857b342e83fb351ac12ea84a36a1909919b62b352ea48d8250c63d459a0c15feb6cd4f6131706d4f6120d2569fcaf8a8ad09ae36b28d60891a8ea1ca42ff151ecd217763a0c7f368c146cd42a329448c0a34a6ac6304aca6b63ada2b8d3686071a670c3093f848efea90d6184f6c1abcdd9b030579b481a46c1ac8aac8c449830918331568608db352473b0da538556b2452069960cc69a46d73019d828dad8a59ec306829380dcda33b051b5bb9a4cc32b656e36147d591b5b9bc0c424c6aaac1ad971a8c8d9b21)
(br 96
(k 8 12 0x4ca77025526a5689adf475aec2493894a260690b3450c3a93255e2ecdada2a4bd372a266dcc2a4ad112cdb99673b1026b88966c8e421510cee7470cdadcd456e6b232d22596f51cc7430a9ab94736957948cd47cde066f0a8c0d35c68599271b22f03ae9211374d5210319b55e95c6924485760771b6ba49579044e890dd490a6b15a69034d4a8a7721c6851cb6afae866b240e3a0db034847724281a24a193a3f845d271bd548d835cd6074736acd9a8d)
(k 8 13 0x28890b34436115a484b33f8a1b2f55579766f22e9184b48e060fead319210ad2e984598a1dbd5e51aaa0c04d98d36a228c268ba558a91d1067f0b3293238ea7aa3848ad0d6a3668cd44435a060a73f946ba0c2289a693512220d3170c728d744245928d26a2650cd56966834ea64121b991153696930349115359b5b9bc0cf64441459b4d4488ba062e93245c9bc0e9b51486465048e8a4c74a3234c4a894d6688919a2cdce763364721066cdd31c083da63372a323948918f6369a488a42cd47c0cde564adb34b18242cd1ae6f5b819ec81866d34c694a24a594756ca8cdc146a34381cc41031be5c8f20423b498493d81893c751e3365251a881fc569acd30398884aa2cd90c8d06a9)))
(k 8 11 0x56acc20642242818b8a6ab74715ead81a84908ad24e9a97d4348e2e0e6a711da188d12a3da3abe06c10691ee0640cea46caf1026915e48503989035a4d3651738ba36a1d055a48ca1c9c6080f469479bea3038eaa42562e28cad81890c94ad598a32d46b95a51847ad448daea33bc0c4756a950ad4756ab34c94246d35084c5cabc0e6233441947095081e64731079c6d6e42ad2a28b943938aba631781c7552c3))))
(br 138
(br 129
(k 8 11 0x83bf957470478a14fe0cc3adcd45453e588aa95a6133627d56a114735f3655ac69216cb113258506a15e94715b413044f8a0d1d56a1055a3f0a1bc4a48eab56ac66b430995e8b1ddd57a48b304b2353e21d5aa103fa7d4255d4f58b5e6b231414f97a13f574858208d3f9b4c30b0a35ae58506bd2e2348a21651a2354e051ba8bd186c3952528d3fa7d422c2a1d1c2c8c0e154206b5792c0c27f50aae869f0a22922ae6b41a1ab5322b49f067147362eb41a19e42389f6b943a3a3c35f120fe9f35c6bec4a22ea7f339610caa84ff632b757a1ca56337)
(br 144
(k 7 11 0x4fa345997a5ccb34fa844fa642b56628cb319c4fa4d1eb10bd44844a7d1a31c97af445b0c23d121656129c609fcb611a30d3c30d6d169f509392b416c9ca2d424e52faaa7d3235cc116656dac6b84c9553e8f25e9cd556323)
(k 8 12 0xa3ca4509633b09f5086bca55558c8c5041fcb263a34c305dca8a29b42daf67f46a7d420adb593ec4d8c666531b0416b8e25155a1ae5bc8f879ccec3d94528e6f2358acc469060ccce6aa469b479023e7623e478555672590a1c8cb48f33b6b85ac8f91e149dd5672715881ae544dd39c293927381aaa34045d0f43859cac3992e213f2314663cef0a13e58cec4fc8eab7f50af41357aa085e9c4558750fe794fab5822645bd676d2861879cc8d1f85047e16720ee8f6b9c42ae520feb33cab56246c97c8cb1126258d74a51a618d70ccdd66ead58acc419ae18651d39b0f349a1341af5791a778106a45a3f0abd0832a89308b369635ecf27f0579187949dfc6a1e46d29c1b70a15791eac91dfeda552460f399a19fc9609223c7f1ae1449a3635e476d46a7d4335)))
(br 148
(k 8 12 0xc318630d3ec131c9bc8c5a8c1a298e18eb30589434f63c8e920a2a115b5888d50acc2b68ac19ac6c2a68a59947609570cda7d4258d1421d2558da413ed7156a75086f29cafb5ca8ad34758acca394e04faf5125bb4828ed75ea24194b6b1abb068628f5116b6328e0ff8d1434fdeea2445a55ecb5b1ddcabb042eb7b55d3e166575127f2d6c6a3d6e6e27ca8a64c111a5697a618abd446baa345448a294b46a7d4ea1157a49579bac64dd57bf87f568a71fc5c6a29a944676bac64703)
(br 163
(k 8 11 0x14136b0450b1c3a93a236d750acc266d22f74922246b5d664bd1d60af456e9652ee62851b598a4cdd2706d55c6e862fea1cd4ad88fa69212426d60cde069f22e4851749847c86762bc8bd7d27a1a0618e4f836a7e96931119aa6f0322e3985499c33a2c9093954a7d264de0689ad84feac8dcd517116731559093e35c8f11f4b2ae93d0e2e9306d4866e2d2a19e4485572ca3e6b036086d56c67d99c2d245a4df1722eb9c9c06db4b0b499c89f15b6b90cec2d86d525562ac2dd986b98e2de1c56f3f5f06da1aaf331b07923e6a2f67913e8f9bc0d66b1)
(k 8 14 0x2e69f30c27d273b26f030a1c9e2e1af3b90a061575757b3922e45e921523749a069fada248d8fe515398b88ea83432af3781849a06d790b044e4a2947754762e23a6bcbd39a489c95c616734948676156d718e90ecc4eeda526ab998d88d88fa1c945d517b887f6bcde06b3143458792928f1421fc40cfe7923cca28543065239e4ba823996868f4289d206655a4a392dc463a425188bd0e4e5a490c9c8e52497c84ff554f8b5d0d4940e3a1475d10a6aca35088531ce3492931b26e53c53cb75597c8423e6f036b92715b4df3e5a947ab2b6c70d72853e27eae55c3caaac74689f06a22762b331d474926e15735926a3a1c5e7323)))))))
(br 132
(br 102
(br 138
(k 8 13 0x2b5a215ad13ca7c6089d25441ab5a2ab1422b6060ad53c0c64d061fd5ac7558a1984a11615468648d5b2aa49ec743ac8acc8e833f04ad0e5aac8acd6c2b68737a0c0c289820ab030b958caa569fcc550cd53e990da2644cec69240c9d93349a0856e0c7127256cec08e35c0d3e999a815b352aa7c9b893b8b449b9a240c99a489f9a96c1aea0ae303a48b79273b68850e06166ad9b91e6a7f04591d5a17181a7cb6264ad3a9b4f212647acc6b836a1d5ac70ea24d5a1d4ad9ab4429c369ad0e0f25b28d1e28650ab42cee26513250c4e264b66b3fa7d56b11622c5a21b458d255612b4d4d49a99d422c42491b2b823ace92d103cb44b1a4aac538fe11e6d1fca6a6b3912353dfcaaa14f822562792e614f1b2380d53d34d34b1aaf352aa85ae5c42258f3f0c74988e48c23e473513f033fa84508fe9c87f4fb4506bd)
(br 158
(k 8 12 0x172b31439781e4834eacd3ed1103418832258609ca9a5168a755620c68aacd31d0aad6c89a08103509b69a5a4c74867eab5389f030d3f41ada248ea4250cfd8a991034fd065753f92810a51418f2b36892550827da2790654e64a2cc4bca6966692ab5ca687f59a7e6aa153af48e9351273b40c40c62d26b213e4c87956b1555a0a26b6056cd7426d049d7e86c70c5556b20daad1324292690b5e6aa12425198e3d8930a1206ad9ae852136aae7e2829a97355e2f4315b47cec56487cd6865e826a8587b45559da849a90fca9355e9438b94921e43e6f359d9e411cea2b53e49823b754e48e752a4a49e51e26b552aa47c3d030d787c6c2eb35208aad04da43cbad5e3b4342aad66b1)
(k 7 10 0x11e42d0d232862ccc7346475525e0bd32a7435d7a859192f02aae53e0655eae5af233c81542d44dc4d7ac82748559d0cbac8e3b2502e9326b30cae8639ad5d30e7e518e9555c424250a7d320f636a7c2655a7958cd6b6c5)))
(br 100
(br 98
(k 8 14 0x11512751c8c978a3678631dc456a2928da9f91a4497cc4214994ee2a23b2309d91a77152885c6bb233d86321d3b368a28bcae72304c94707438ed455b11da1cf55224ea32762871597cc44f6b24f7124f851a0e5ea110e27a6b6251d478634f88733d46915ecfc2b5419e8a727ed78d897af467a8e762b4594dabd91c8417347b3e7a0a31dd06cfa581ae3b3d14156e7b31a185ed4455f1aaed6e47171235385193ebd24648eb3251570cf28f07259fc76a226323b29235553f2aa9fc96b660c2eaa3a8cdd45031d0e4a96d662b03)
(br 94
(k 7 11 0x1438bcc44aa4a032e24db43a2cfc9ca421b67ea71238e8c148eb62e7319eaec508ca2373dbba3a09d4f712694764a2362731d91d7413d45a85472113191c0ecacf26e489424ee7a24e4889560d0c18e8703246c48952ec4c8daa74fcfeb248c20cd7918519dcbdd4468a2cbd91c559899b8c0c8cab12aacb136b939fe875d14656d3a5d86ba0d3b48c29eb2a6d0caa106ab122aba7422cdaa723cfe5f15)
(k 8 12 0x2e9b4a70a34caec9e8a1cbe9a536e250c97c8ebad107728ca0ab26daea5a14ea3a6c0c91a060d65dcfc818929acbb9fc8c91a06cfa88cf0a92aaa29b6873f9e8aca6e14d35e0d59a7c8c978a8d76b25469b432fa286c1d5c6d91a7a0a3232f65367f4397b449ba5a1ae5455d19f0723588a6d0d2d2822af4f9fc8eb3038aa7458921206b192921206b1ad82a4d14e94f3f1439f828ab1a1cfe3a6d106cf9e85890c274baa69b455cba55cabcbe9a25f23536ba2476f19ee2d128226e0db41a1dd54635d711375aeeb4158c0e2aad)))
(br 94
(k 8 13 0x16505f9180ca1cd0eca7959c94919272d3239288f26e93acc599fc1a88b9e49735adaecb29214745989c9e646b19a8b2c8410e9d50ac64acf11d818acd8d3924b1d0ea4288ec953b4d36829d179ddcd031392a9654d53a27c45d35a1c3d0a5128a28739b29b66214245cf33b04595542a710606d28a0cab3588510b3504bd0fac91ceb253ca740ff393a8a14e88b3680da473ac94f209f37c3d0ab159881a0c9ca6a792062b53943cfe2cd032aa859f3d1394e89f494ad3c89d2864dd66792ca4e66aa1c184feee5253f4d11b107435693b50efe4dc3fac577b1cd67a50ca12866f1712e2ad4e76e6d0ee127271dc1fe4eabb8e2c938b8da4b8d5e46a1a0e5f15)
(k 7 10 0xb92c73d2acaea7ab113eb185a506ab9784e4ea6d26e7f2844e4ea4faad6250c52d72246a5d550ecf09c94349e4ab1a88c4d5429cab9c67f031251d67e1c567439eaae3a9d0cf07f28659cf53e2cca1da55715741aae5f153a8a11662aca167d6c11d6643eb33d097a2cda3f9231273b558a19fc1fed2a103fd0ccb75143b4aae28591a2d266b1558852d9e8311781853cfcb3a1aae3aad))))
(br 102
(k 8 11 0x14506da28b5da9d454a742345597a654953a27eb6967453ae7417ab5a68adcfcb1ce44fd274b1571b9ade45cc5154217d1e9340e7e5a53f4e51b494b981ed4e6dadb3b4559ac435b1640cc72068da9e9a2726d050ad5274b11d538b51b563039f8589354ed8ca294e28a92a755621f2523a7558c0c31e6aa29351d56227c2ac827553c6d673d08d55926a3816b3fa5d8c58c0cf640c752070f316479269f6089f28a9ac3c29d1a5584ec3d630313d5aa6a0ab549275ba2c6d6729)
(k 8 12 0x15509faad264fd5d41d1c4fd319ccf498a964f573a385567b459fc0ca382368b8d5367e2c49fb3c87cf60627a49ac42de8bb3d06514348a39629b98cfd274b0c12cd4e5059e33d631b9a863af65ce7f47131878cf2a423d31baa4e7f3d296a3a7f038ead44c481956aa33e6a0cf87cd49ea4b031724f4a3ae66b1b1175ca6233e6b3918d5de7a33c9da2eb35893f4ed4b17359a96b12f8476073f28e4c67a6d33d0f454e8a39e45987946a3b3d0322068f67ac44968e2973f9e881ac59e8725e2d37324d621e53d818834f458a7b1da597d6a56d034752f25e8e82d53b1d43d2d82bd)))))
(br 146
(br 130
(br 98
(br 129
(br 100
(k 8 15 0x22ea7d2453e473115329663432ae24289a699e2c549918205521526f26e9b051a1c27866309b945462a63ba6cb4eacfe162a3b7896a544dcf69b539e55598d9404e9ecff090fa4494b219b89b1536909b3c937bac849ba870998d6c52a625353732e03b8b5468952cb44a8a34482ba8d4a29caf17aa3989e6424845283ba952aa31239ba627f84841a942953e29c15d4aa34a9dc9883ed6d4a9b5487f0952f662a309f26c8987809ba874f0b4637714988964ae8951a942966e4de124752da4e5d3b512ce919512a6922a2849afa92be2850797a184c6af09109b0d745495d4ed466f29)
(br 88
(k 8 12 0x13735c9b8b5a7c3c5a56a15b7909b56a3a87da58243ca7879a1d965a3045e9738eaa6a33107d4d91214a3e9e58d569496b92f098de6a33726aad931b2d3e1f2126a26c952965e14a47d4e860adb8ac75b9b88907f4fd8c9892d2b646d75094322426f314db5cf309157149afe2c98a929ed6e4652429277ab951b3c3e5e08d5758248c6691b5bba8b89429f84d5ccb86bb36c3519b89b92c65e6e07760913972de6e8729)
(br 96
(k 7 11 0x5a48eaa41dd1e1ed375b15a21f3750d37291318ba462bf29a18546631d479292854ecf014f5b20a3c9b3d82b8ad336b737448a8a53370669dcad408a6a867744dbc91836c8e6a54e860813b912cd2b2b09366d2b66f5b379692249b9619aca51a9f)
(k 8 13 0xa30cba7e5e28e86a527a2968667121528ad153a1a96ae0af10c7f15d5b41a7c51a96ee7717a1774195d5b528bd971556b67f0a8c8f2e2f27fada0d3f37163668a5276a210f4794a899690f0cf2c89f335123cd442c24b8ba6a3128917b599bd6e420da6907f31d3f631860a252b353f550531ecad3f8a36194309f3fc8d7ad784a848e93e334a1c749d2888314f56d3f719884fd8d422d32f05eeee89a8cdcbb89f9bd8c14b519b8a513731d069f30e9f0f888536a32f0a8b34a7adcdc41889289024bd37b8ab43c862e9f659687d14fb9cb444af6a30f90887cdc47420d4a3353e8126f113b848eee09f41d4686772c658d0fa8cdd1397262a48cfa1ab488cf652a9))))
(br 141
(k 8 12 0xa53c952c7036a94f2ac8529e55317018f8d529e6f2546b2b4cd45e84dd453a067a6cfab11375154b24609662a427b6558982c7ae8918c751c49a470fadaa6922bcb52b6a910f4d96956848eba8d336c2c19aca435e9a0af65a79835342beadb38c913759a7e4e8e30452982295627928ea99a9532934d0a53c83699a9f44d6c43d5327d122a7793cb042b6554dacd44835cada9a04f2b12b2528ad9670f0adb37274740aa68231b731935f193afd1e7721091c3ca2908524a3514851243d2109ea92c3a8a4289246578d72869ec3ecab13c89ed452164935186a919e48c765ed2143c9ebd10f9e94a6089ad4e469f1266093591b1d4309)
(br 145
(k 8 13 0x56e2f3dbbd44ae8bb96277a8aa4274c1b48b0d6d734d42263a4ed26a3310a8d3e6a334a8aa6932914a3e81843d3baa5a905143eba2f4a9d6a96a2057589928bd943175fa4864dcea75198cb49b86b9e5624ed8e29c5cea3371312d2ab9af43b2ab62745191343175abcdea2bd1695bd5198b1ea615d589134307713e892b4449ae569e56250d6c28f161dcbbada9e2e7bd988aba1e4772ea92268751a48770ee56cc4296e606d98a4d5ac107565cee2b66d5683bc3cad3cac443d8e544879045e8a36393e53a7894d5c54d8f6f56a866b09)
(br 157
(k 8 12 0x45c26ac1b99170bb326d353adc44312a3c5c588379fd93539885668f1788cb498859ab5624c427f1a26e9fab98f5b508c71379ea7c03cd6d63699aab44dd6659ed231c4470e4d66e9fadd8c31ea62b5620369df5f6726b374fd54de54c1fecb3164c244c5921e5460a92857abb12d5d662c9cd8b4ab4189b99bd5284a7ca684b47b5398b271a1e430e73a9b24648649836d2f455c59e4ec3370d2e7e6e6064f735de6c49d175d82a54abb59854ab593067cf86d11aa09e54abb498c10c73cac449aecc939e36b62be45caca7e6f93096e4e62a30b0cdd12292b156acc285525bd275d8589594fb06f60c1468c14fdecbb598a4a34bd127b2b243ca9264ac4e61924f9633113f4d51dce8f21)
(k 7 11 0x2ca55ee73114b490b12f4b9973a8c5e632728e2f7512b666de62e2a22257a9d0c62a29b52aa5922f4b54b44e95128f2d549518bb2429aa98bb06630f171ada621dc44a62608ad26e6f58d4d66112835cc988795895a12656f2e7755d130f10fad83cacd635d0b358864a7aa523a89a88ad324d798d4d7a2623cac4a115a50b066b09)))))
(br 104
(br 103
(k 8 13 0x22e9eda45a856d96d3310feb4832d5c7f5491d1928e91d3245b89192324e659ec6855ad4411a8bb491d2ac23a654688b52acea2055966a515854acec6324e7515a8b291da88841a6b24360c3c236a222f434d58208d2a2a5a19dc2248d55c5c459491175b50cd2a7548b1131abaa613231510f647859ea28fabaa62e087d467a23b512a35798aa6464a494d8caf0d2546b2949592252946b04ab853ab44588b52c3ed20ababc742ca654694152c3ea2a9a1c0c1666f5689e951a1ad63a8784d6de9ed4c11b55569922ce1f5b121a08b59ed3c8796a206b5bbd0d4e5453d2a25449b2a6822a66b5b1494f6d21530f21e6263ab5a8d0e2e5a42d6c658e133d153cf82a67b73b49432878f1532ce3a9ab1647687735ad464e15159c3c87b0494aba316a1dbea22a73ab54868f1b)
(br 148
(k 8 13 0x5767a54692a92baa894f350a9bd963af863aaf932d2b307f9bacf639a95d077a7a6f359189b9fc29c7fbbda44f926548e098456f2e779bd5cb493113d4f95ab1abcd4b4abe2c7699787f0498dcc24c55b3bd5e6f67a1c2423aa95294317b5a6879d4f8a9ae92312319b9db8d0d6256d4f1359187fa1a939714f48c5ed69b8d0cb77753848cb358d7c2a33591ddca08c34f638668a1ead6aa527a18e2961f5d334b546acc2be8daeb068e27aa4d75510d284da42186333821d0d622d54e06fc9b1ca3a3ab549a944752613e499dc8ea9e86c113e0eaa52c58e51c8e93f4353820eb76315a8e87f4fd0ceeb3b3c6c334a1ad44750f66aa54a21d5664866ca8c3ef7672475b10fa8cdc64a6e304669fcb555d0d4e4f543056ace8646b34569370ad59d0cff09169668a8cbc5994b438eaa56303)
(br 93
(k 7 12 0x16b5b5042ce60d7c0ae79ba89f60cdf3649c46dd4236ea8b16d46b071a564ba95960a4cacace8f21112a695a4dd7a57c56e367b092a227a27b51a4aa6b618ea984c8c58927554a9983679a99d2778b1694492759d9e7a27c49b044fa4e54acc5256660d9e8e091c3cb9ad6a243ca9ace133d166349234f8b358cd4598694fd06b71b)
(k 8 13 0x3240536cf738dc74a1a470fa8ad42955a8e95b2a2ccd0e1f09059a7c19327b9d964217bacaacae8549838523b31a8c3e86052acc8f5f1495298202a51b43c2b266359c3cc996652686ab8dd1ca486d526d25a8878f75b28664942a50adb1855d8e3a24f4387ace124c490a4c11b87d059a90acc90b242a6ba18e87b363657e4349a38b9da41cf369b8b555a241a552b4acc528e66488d54c3c97a3a474e6498cd4754a0cd3fa7d0f0669feef1d59c2443e86b4864a12735a446d6d4a0a9b985bb311d54c5d671b11a549923340eaa454a626b8ec0c43d1a29cc70a51961e8d11b32a3acd54c8ea2b1))))
(br 100
(br 84
(k 8 15 0x14a524fa14a6528943514442470fa48546627f07726ea30f81ca429331a1854693239e9235241dc9ba88c1a1c0e52a701a6ba8f529514a88f27223b23a484dca606654e9031033dcc422c4dca1a6f973b8878b677a8c0cae1572d93b8bd0c5a8a1a6e77cb957486a30321a94a480a5c2d5e5a56e1f4914b033b85466f0394979151b4853e2e1f499ec8cfab10413e9235087d20c51ced3612120d4b1b1c15093729373bcc8ccabb2a609bc9d47530632b64e65d3d9cc5c8d85463a2a397b298e1f49a1855e135312d0b1459deaf49042d0e1e9caa64c423c8b3b9499e9f5631791895262a19231822b66343b28650cb97a898c0b62879787a2ceea508ba18ee56ca606cf)
(br 77
(k 7 10 0x28ea52b451ea32d0aecdd271cea624e9526222d62a3a3cec24251d1d622b7535d8ada8eb112156ea6bb2a6cf8d84e6a2ad82970b3933b31a3ac421f394e90f60b3e871709dcb8f24bd3715d3b93b5b29d4a149b3cbc5454e3070655d51adcdc13ab12585a944893f831cdcab53d0e5303)
(k 8 12 0x9d2629489ece549bba12a709da49314e51ba9b3c4751b0952056a60ce59f1715a538475833923b514489d1a42d252dbd295acc428d0f4ed442b489b296f317659891d94b059f03276b1a865cd3b50cc62ec5ab3c832e65d9436798ea628e9ccec678a3ac456a7acf9cd0e2e5cd4790c9c91847a74a3678cf225028882c9ccb69944e63a89608919772d2145951d918a14c68619f1b0518ec8ea29da49391432326260a7aa71821678dd452744aec9ca4e4e443aa309918878db3ea651c44d44183533997317651d7e8f3b90842c8c791239ca6e2142ba5ecdd129da88ad2a29ca26872916221d46274a32c4aba8855d9c0ae3ba773757a1b3e067f)))
(br 148
(k 8 11 0x2ba284adac456b066b3b2c2175adac454ab66b23058f02a9a48589834f9ac3c4dd3bae828d434f0b33067631c2be4758da450a8e46ad9ac24224c718e87965a7accc146852d6ca4a24ad10fa48b363d3d531b10f58843c9f54ac54a26e9f26f0f608b348cc109bacc6b8d79ba93233f8918519bb5c9ac3d1ab1b082d2b3589fca956854cbca892354d24a896221ec1468cbd5c62d3f5154cdc1069f3f83be5c8d04dd3f5b3fe6c96424c131d0d1303)
(k 8 12 0x1a49f5942244facd1b1b2a490a4e54c449c9122f65eea7395e8412b66a4ee42c115d9382a6f38735c56a5ab30e65e5175b0a915f3295f44a36b71b909414842b64e968a98da2211a9da26437912162cc3abe6d5988d112a98d88915aa79e42a70a44a3c165663435d5c51221a1ce5824dc8d89f2bed73bacc1047935e9f230a1acd233f91a20909212d74e4a6a104faa68297823d82a935e6e31d218d88eacc2069f549571fe72c1a18143856b8414f823f0a9f54c26466504f995520ca4696c2cea67f9c86f1393f99c2065b28d520de9bd0ca9c8cfe9f84803532aa6069f90a26a2b1)))))
(br 132
(br 100
(br 129
(br 98
(k 8 11 0x2bf4529e16551d3eea0be55ee6a7a8c52a52b1a2c8ca793e14a53ca3714a4ee11c5c4bda7c8d4f2f17a96854edead9dc2da9d4a4a62b430cf3e95a29f1e29d4a0ee4aa9ca7a529f26c289ae1529153a8f062a4afa54a3b38cbaa24b4a3714a42399791a9e5f3f0a54e97a05db8d74294c69d3b93129536122a525e5ed8429e6252a6cad948aca541227726cfa56ac43d94b21ad8951363b8c77113656ca456af62b37)
(k 8 11 0x57d36a5055a6f2f4d87f0caa95e89bcbd5a0b69b87dafa6c4dab56250ca8c8c3f947372b2295465bd5b1fca958d7d3b2905ed464614a51cfc29d472354b3c344979942e4b1918329466e57156834e891a6ed6d3c9bb457a4a4358a9cdd4f675642ad3a25ed15e8d125255ac4862b4bd2f9fe8614f4d4b429e9a96906952e22c652a68750ee2f9fc9b956a797ab41ed0628e5a28c1d6a69495eb11971dcfe66d4f2f9ba753715))
(br 144
(k 7 11 0x314314b121ece594b153dcc62b0c62aa217ac59faaa15b4ff2ea71825466367afd4c2967a176a525ebd62867867d7d4a9b07d2b6b7271762ec9152b1457cad4d867d6e4e0a719af58a73066713739697359f1a9e98ea6152bd2e657d7a61d5f96b1452cf5473b)
(br 104
(k 8 11 0xa9a6ca911d2c536b186309b3993d31dcea6a7052ac6a28aa7b2719e5d453d7d364f44f48b652c64e167b99159bc9c4f64e9bd7ec60a79b8a5afa6c2bb9b8ac9c678b3d7d3659d5b2cf15939cc8a98ea73b14a56c8c4a6462d28790f3d09b0914a90e639ea9c2b8a926c861169b39ac54a0b3da4435391cb4a6e53817a750628b3705d588b7a2e5e66ecf6921a6c9e8a6aa7734dece6312a398bd4193b5954d2ea4bd062749dab66f67219fe2b43)
(br 94
(k 8 13 0xa2a7b7321f630914bd8a1fcc52ca4f98ec62be7f19ea919e59662c551cec4bcb9e7ea206953a8d520a7d954697cc4b086327c1453e519de9e9162c8c274a72b2b2b12630953b8c1569fe2a22a919dc2ae513b9598a94a911670a31decf4fb2cc58b4312f9d90629e864f4b39519ed0cc619e1166953a8d521513b95b2305123b513bd0c0a752b06772b6862ca7328e77670a39d9710ef6591cbca1cf58b3f176678bb33d0645414626ea34e95c608c14aa9e2b433189e946bb053c8d46cf54860aec146a24c4a11313b944c1a1c544393748d46cf3f96925e53ca33145448946a517627aa52e69bc54c627a529428f0fea7398cf1dc21d3719a9d473b0a54a8296ce87b4c6c4894605f296e21465fb2a1e5e2c2a8dd55bacc8d8b53)
(k 7 10 0x26f674f4a716218d4e5dc9c9690629d5a20c5b52a6c518c1a8c91946b11369695191cbee225f3104342ac49188f146349dd4a147694dc60e9f2328a46ba4bc3bc8c48c52a470663246872473b4ab140de8a1625b28a5da542c5225195791983163439b9954a28a53ca4cf56896a8c4d9631b25a5c4be0b65190d4b430fa574ee1513b95aa3c197197c8d8aa9)))))
(br 102
(br 135
(k 6 9 0x52962b3c4cf4c5044af449907899e98b5b14f9a95d050a8e9f3594c8c01dc4f49b1ebeb1b2852cd45994a166bd2954ed117a17b65ae8b39aac67b43)
(k 8 12 0xbd2c559446c69ccf458a4e62c548a856cfc3f830a7eaed19486ba2b4d035a7cfe205aebd15a2f5522a58a12cd71666bac4224b3c18f69f3fca606345352a64f66b63135948c552823cd562ad9dcdc2c68617a58d0e2a4544d4feb3036c9d669f05a567351522ccfed194a2b4314e0cab15489ea52b32f658d06a1c54ff039baac295a218e9a952d14987f171a1aa5120a2bd11268d0e2a0894fc7428d12a51858a1722c58e2b547292522a6a4d449aca57a26f03151b2d24146d7a78d72b65335589fc2b6ae1a53e584652257aa9094a7cad5284395ac72929aa7d62c5508a7a8c6ac6ba8ccaa913e2baa4b0a9f329fc408ad9f8d153c11d5a689566a34463a749f8ca68a4d520b99ad3c818b30a157d62479aab4ff2917aa493fa1c555723))
(k 8 12 0xad1274d4febd0a548424e6ab156e344a89aab5635524e5483fca53d9ad8c8a84d8bd2b4feb194d0c528914e57b032c6589278a8bd2b415ab1939b56615ab34f82f4ad58ca515a1850d554da9c58859ca55a115b1cbcb15e9fe06ab0cf2ad2f14a0c758ca55a559a8ad29553232b28ea7a2c65217b5916329ad858d442ad2958d3c56833efab152aa6462740e62846534accfebd031acb695e858ab429cf22ce559fd62bd598adda5670a7508a72c6d33552cf6870f)))
(k 8 10 0xbb1762ee4214b7b49e2b3709d2f693c56aa07f66a92b34faac0b98ac9eaa1ec93d04aca6ebd1553998d24f5522f3749ac576b50778a921b68a3cfebe163159392718ec6484534f4b7937bd99b45e4f15a9b249b817b5b4ec3c639635f28a9b8b1cdebf2946843e8a6089bded6b29058cdeb62525592f4dd929d3f8ab1552854b0f07f43d3ac9b6c553607f31d1acd29487ac414ab164a1f2905152ac99fb3d5303)))
(br 152
(br 104
(br 130
(br 161
(br 138
(br 63
(k 8 13 0x4a45d2641e6ea1b612b1054cdab1849cc0e7673786d55a1c1e6ea6093b27ca1175508d45093e4d55675849a456842af41cece36ab612336bda8b249b855dbc2e65ed9355d9d5b693c9826157b5f4616fabda884c87966d73ce899c28592d37d3eaf42cf99b999f33e6e184c10cc9d6f62cf69c99e556adbad1c169b0ab4f25e5825eca8a83570bdda6ea27a4f4f299ccd1e061f4baab4ba89ebda4863026d624f9e4c15692414ebd31a634a720667ba982ad3483ca92673eaac2c57a2c6a273b3c3c948b3ab6ea2642a9f453962952d6a31d)
(br 49
(k 7 12 0xaf4f4bd2ae33c665aa6e50449a7cde40d062cf6f0834f8ab34a4c55a9c948b55a4f2cfc6ab45a73a1b4852d57a2d49e94556abefe2bd7515a53c271ac90da595411127523d6a18224d5c0adb49d55e6d06957992b5b997b2d66f470b5a883062f7318267cdeaf1d15a6789ea64beb1267af6a211db3d456a10aa533ca71921e54ead45889265830f)
(k 8 12 0x33c33b75546d34715a2661e10cb3538c943d9f6719e0e6cf64a8f53060af68a20eaea382f4f3753061e15ea528e7d22f3d28e6496545e1ebd9395416369a38588b5478b52c8b53ad1c59ccf8785ada68f7d3e854f1ac90af15eabb4d1c59d3ba8c3e7a18357182a518212789a8ad63a1924cc3c87f6c2d2672bcea1dc6710c7353843092879cd9e3052773116588ba97fb49d68e67894b05266f22e15ec9a9857d1c55a9c930c187b3cd20934729c934f89bd6ca758e355a9b)))
(k 8 12 0x151a3aa4579825156a1455791e6f192ab54b3c16acfab81552aa9a8c74679291533d14e67d16e209f428da246859eaa415747b4ad4b387515f67c6841dd439d45922ae8fa3b3e2f27097d9ea224ec109b2ad836925e8ed468e1173d192b551445d6a51c1671ee250b3d47553515882f6cb5108e97485a8aa4166a1ba91d45ea2b514e2ca9b56a3ac167c3c64842c3d7a5fcbfc5c56e2e25f6753c3e7a27a3057b671062147f5edc458b2459d26294b8a7cb1ab89329e8a5a434e3437956c13fab65309))
(br 129
(k 8 13 0x3eac421e7d58a14a58abb3864c566e1e40d6ea27a554cc5453a161ebd0529d49495664aa2294abbd97b1576d44d1c569475ed567f8a82f687b3cbd370a8cbece9beac87d6c5a84cdd51d2b64222f15b691da8d1d6252c52d573722a28f69c2cbc15b153a88ec5455d1c424569e62a759788e9ec24375a38678aaae1f7b192182ab5290b5153a6c4f51d5291d5b55109956ca54e4442eb21a389921e64a16a22145162347b69f488842da46d25f5187cf4545331d5888e9a45ae1c4788b3bd5c1ed4757895558546af1d47c5c255561a54e51c3ea3b4b45c3d9ea9)
(br 145
(k 8 14 0x27aa7151a9a5e1214dea2794faec84b3c2161221f51212bb33efa1094295187ac4cf0a2dfe12bb5ea7a550cf0bfe1e7a8519eadb488b3068a0c723b57a495b8b9f6a2058aec8bc3d0a17f325575890f67a16da7d28a515774d09f9499ead8485b66e2b45f1378499b43ea27dadaec5959229e958e8499855acf90aa4486a6b9856c866e2aeb0af4c4a9a56aa4a695a2b4be25eabdb54d3e861e8a7d0c9a2a12bd2aaeeb633cbbb0eb9a6ebb22ea995b5dd3487863304589836b15364d859e55c8bd6ca984cd4ed631b2154ec3735daf6a20bfaaaadb4d2c2f5834516dabab6514c1296abc26ff35948af5cd172a22bc87d44aab50b4e1c87d46b69a857a977f05d2b685c495b69b8aa67b27)
(br 157
(k 8 14 0xa8a130f19232456d1d622a27f26d77212ea4f45d8aadd55b7b18714788dee9251e2f6d4d887977890ad24ac66b150aad5e528b863837a7cc615bbaa23373fcd62a1759a86fa8d1c58a2aad15fad94b57efe0c13f8dc654fe579baee420b1a385fe6f510c9cd57bba89f6089fa8d1d772117d544fe5441e4fb6d0bbc4aa33d17584ab53715b9a4c0eeb19083bc86a20ff691765d5630f09f5d87710f5e9556321043d0b7d0889fd7687af430652adba89f0fa5e956ff159a82148bcf5630f54acc9e9518b8c92bec9845d26a9b794b5cc5a8e67d03ecdcfebda8aee424dcc91656355aa89372fe9bdec9bd5eda9b2f62f639dfd5a2ceb4d5ca8aaf7f5dcd62b53)
(k 7 10 0x18c31af418e4ecf1511675eeff479084fd1c212834fca44f95ab1938a8a8f2128f2f28e8494790c9ee693067d7f5d97fb69615ed46422db37058cd6e65466f47978a6b3ccdb1abb05f90921c5d1e4f53)))))
(br 132
(k 8 11 0x53d0cc654d8d3fb24b9a4e22f65a1c3c569213374b5d929286b8d2d565c4ad841da4a194dfd2f031a0d77219192324685296a1cf4cf031d2d062933b599214be477d17f9192f4845690a79318a5a777350cff6909dacd433f93b2cd4309fa5a5f232aa861f3507f5692a207719784d55a4ee224d50325343baac52f509174bd3b2a29389ba7b519dd4c29d379789516297ab42c66e97a7537031629785ecbeca13a9b27a63167cd9ff1215ab107fb39625b65f899bd0d9315)
(br 136
(k 8 13 0x2ba2c4d92ceeb0f1624bc4a6bb3daa97387c6c3654a5059e0f2670ce5dd7c21d4a8309f99cbbba8cf41dcd262beb1a9d2c28aab0f259c3c87b0443ca9d2cada8f693cad66abd126649672a46ccd56a8784dad42eb35b385aa4e7f7354e8e16b7b4f42769643ef747147a58a3ce61ea98190f162b5141b684e8695ab666b3d8dc7422e326ceb19d8558bb5adccb9a831b49937a980b399d630fbaa74978bc21cb507b3a90eb116f97aad3a7f818b12ad0f2a64be06c912f8789d64a9481851d5703878ba9174ec0d9295b68255437509dba93d59c3c4bee64f6b71b9a8185aecbd6b5525e4ed064f15)
(k 8 12 0x1b5621f54b6d26a9783fad74326bad28681db562ad0fe5894a54c4d5627f0a59781474a6d06dc98ea7958a6d5b412424a85892f2c6f7030819427f58ace97d0d5a4bc476873d057aeb439ea5415b9aa4f1bb98a3d9d2f818b9dd4bacf418373b3c741d4f2588c99e4a7c6e7b8da1ab682ab2f62b5759a8a50ad5884ab054b7b81831a79cad051d021a64f21fd572f1421354ddd4cc87f26eea753cac41e55a4bc0f2ad2ad37414c9629512a559410e73550a96870f12910741a19351419e8a597d0cc647494a3aab236b13f91d1d44ee4227b4143a9443c871d4da5b5439cac536b5))))
(br 108
(k 8 12 0xb191d7c2c58f43015a7f4ca853e2064fab44f89581a9d92c518e819525c90357c2a443e7b03528e22eb4d09dc3cdb3d4acd56a40c8d861c6e7a8312a81ad427b1b8ba06c962c445b535419174d5862c4792f6a12ac31cdabd98b9318a9a890e4e6e55a8e764dc5690621cdb5b46c8790e2d51d2b6e37b1115a93e26ea7c3d4a1b4ad4a51764b1456858ab5219b9375a8b8d3c1d69f7387cd6061c4ae95b030c923b9b4184fab42c606b522ec9b9856b1c4a98e6355d0414aab63cb4157354f8b1818286ea19ecead8bcdc5584aa5aab63a0605d6833d52962938bc3e8715)
(br 130
(br 98
(br 129
(k 8 11 0xc313abd03fab4830a75e9e6129922a1b4612665a0a596a249696a9917a619e64206d569fc51b0c1a46f26e570da9f3faf612a107b3c91e0799b9ed36102ad089569b4424892b34736a853ec10ad1126d26c8f608ad16f84ca494a6cfe22a2265a2533725b23849fd420512257a8f15a1ecda2421265a6d3fa6c2b4ee4850f12d17996d84ae8936a8cf2136794f453c7436895079b59b5124ccb56ab1115368a78783ba8e9b04126d2aa75a84850216a513ba6c4b4da2f46d12612092ad4ea7c4f937888919eea6a73f9510891de1f4f4dc4d8a8d3cee13b514484ec3cda7f2968ba876f028a6d2aa70ae2c44495cda036a24ae3fcdcc61b49d4fd1d46c9)
(k 8 12 0x28e2c2c3d4c9f2f6a32103c942c1546432f1095e98e24cb9d46430f07f5891713321609174849092163a2eb13c92d111bdc542ec1fbfc85424b50f0996094218eb13cc872626e4de5a07715ee76f87c5c3c94227d93215185d837dfd73b7c5c3c8c9968499e58264eb61a9586fe52ee72d0f2bda8c86a73b0b1304589829f8a83b856d256315424266129d5e90f304a31468497b10c5e9635b87d462f4322e5a9176083c992bd5241835f49aff179680fe99a8af42b56204e9dc894cd457b490bda5aae29e24c49a855b57adaa335063af6a317848498a14fb042f5422b4a7cb562790b09b65a0a387eac31a9cf2c901630f287572da7c241753fa3a3275796eae9e05a3275fb08a52a63dabcb460c742ecc25d458d84f2bdb9d44177614482656a771825d192609b69a04f9fcef751765b4f3615e8c110e7956d6e4323))
(k 8 13 0x1210a995434a757a2742c50b21121a991543e0691af51254c11eb13bc84448ef034a887ac51545c18295149255628581c74113038a881aa6531533ca254ebd38d44948712d23b9fe2a29ea617329e8f1d2a22b6132903b90ea35884b5ad120b4e6d5a332ee58dad4e2b44b1476b3f89509f3f8438cd3743d4ead146a882d968a7475828931c560615b150b19c8609518ea24589515a512718ad1e2f4314651d6209553a8e760b187d0c45687478b89d109a1ca5150a1a76520ee95292ad8ad6c5257b5466e0c7292ce31c5686a72da456f627cb18b8cdc744f853dccc715a1d1e069b))
(k 7 12 0x1430a99fc4aa9e7abd0a79b42eaf6ca2a4bd94894d0ede2f55d0479b5522469f5e9dc90a6c4f8b1484fe43ab6b650c53e432396822f5b6195b20d7332a14d7b4ba9c6c4a67e43e2f439eb145e89b4fd8628317a188ba542b5462b7174add41dc5d682ada18a3628c5274ad4dd9e0715))))
(br 130
(br 98
(br 129
(k 8 15 0xfe13b5151c542967a14f4f94b512a33d918c31c452a862ad90abd6cc2a9f51089a8d264656c15556f0ab09853e51ddc27cb1b68c33129faa851d5ea32303fa853e2ea7f1468f58cd62b090a111eb1848a56c884a8c28ea551d462e28c7f14a2a2c9304c60c98a9fcb53da9c2c546c6d1c4f54ea3d4ca38ff6396c44456ee6184db054a29c9b4081424ea3d127f5e93d36427b57848f655e462c435234a8ac7118a9fc0513fe0e2a5755155e46a34fca45183c9ec29d3647ac436559a3a7d8202127f4fe0eaf295945189f668b0b36922f4f35191853d4f712a22a29fbdd1c4783fa6ca36182f4ff513053f838a84fa8f151e413f4f2587b0bd4793e4bb0eaca78ac8ba60db5365684248a8f2a25b54279b0d4c224c1228cd8ac46b721)
(k 8 14 0x14b031a94936cd0c498a524e962c4a89515dd4e47211b287a464ec58d9e2a28c51cec30e976709352ab62c39354647539084555b5656a5da3ca9982364675da4c4188d0f2a54986330c1e5924b5b2a551a245462a4565a91852b6509a5cf416ac92c4ce9b8ba54b184e96355e9e55d5b238486ca4ca30b0b06ae2b451d3e12305b32306094385849b3438a86d151c9a8c6cc8c6cd0c28f2618224d4ad9a5cb44e8d9608932a32351c262e071a8a8d5b08f378fec103648937b048a9827f498326a31551cec42466d44fe4ed0919b5151849b27531fd832390a7c1e64624e222a723849210aa546a60b7ab184226a35384c8c252b149909a185542647153f88a9514cd242253250c253abd))
(br 108
(k 8 12 0x28640e47350a5a98a9b0503b68889335b454fb2121e13f23123adb0e0656d03136b69f44f891d3d62cd9084b51b0f45411b438aa7c24d4a25b536083e8da9ba58cd91c841b4e245449a2b6d4b51b1709f6091519ab6c84db03b0a848b8bc9b64622cb699a46a7e2a27c3554c08f1740ca68d2429b528a9a2b2d14a40e2a1867f918a9cd4834f081c854a50d038aa6d2a60c23b21c1a94bb15150e2eab44d248a844677154a94b246a5a546194b2ad3e24ca315152d2ca8c8d2a8d8b86314d45706136a5adb0c45523368fa1639ac55234aac6073d)
(k 8 13 0x13ebd079a8884a529f13e793f8b346ac44561248490e142f5828d44890c549aca440e2a94a9d47a79772132324288c545e854647a9243855891a892464868e17591d4488cd62a48e534fa4827785a8c84089554fe2949938d4642b126a5987f304bd2c60613e81c2687151262436d1f56252487cd51a0f22aacc4496660a7c23512bd3fca6c2a124242484d0e2a19b94c2450cd412925c5454cdf354f9154a42b8caa354d66b13fab490a062f4b10a75ed545e8a629487af513490456c69f919230f6a12aa94a26064a427d7b5522b49909fea214a84ac25099451d2903faf6a315a4a2445d3907f58d262a0b18ac0e52ada18a31634b0618e75b588aaa93438ac5c2434758860ab65225290dd456d5460d435ed5b498ac0d36c9)))
(br 132
(k 8 13 0x2ac13d58a866b150498b18aa7d4226b1524629e869f55ab44a830532a14fb1426aa92527f5c98a5e91750e1e0349fe6a0d27f62ca440cfe40c8362a643f94e4086d10ac524618b214d6527f4f9751c44d4ff2959ac450e2a0fe456934f2e622b8d2aa973d9aaf5424f47b16650d0c2e69e2855b2316622f236ca2a7127aa955b344a5824f49ea52ad8e93d5e82b6da17ab9a8c0c26d2a5c88b94d81db445d2b5556d0e2a25a9e8f73f17a56e2e14628ee3171632981c54196a2ada3a3068ba078553cad8ac8d8ac9)
(k 8 14 0x27d8b2d028ea551aa78728e315279396c5c24c62d6d4a60c844ff0260847a95726689ed454514b2914a60c858b030a3b689f6291112628d3ec58b97b27c2862e4f8a145e0c22ef6a30ad4693d888ab2853f639a864c5c2244f4cd9fa349db27129f18649867559219f94955cc1129c288d0fea149d8cbca7a29c93b0cfd3f35918c18a52c6cf49156167d5d369261453b0749948a112a9b14655942ad9aa7c19a8911631ab53e2c258d9451eeb410c94489356d252b17a18a112a4853651ad44a51a1828d9a83052a66a35429f09ea849e98e6a088d35179ecd42e6224a5436d468b8a53214d856d1e2354f0f252a162a944d90a4a4513f89adc5173682351f174aac4526865242c65290ab6da0a79fa8d2162b260715)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x20000080008000020000000000000000000000, 0x22840282220000000000000000000000000) :=
  (br 110
(br 128
(br 136
(br 150
(k 8 14 0x1a56d2d3470feb112a7c8359d495b2851d367558969529e45947cdd47d295428503f9e5424cad4588389e434a744edcd2a21e27cfe795284ccf4e95ab0c1a67227e8c9e5394c9312951914e99b384eadc21532a5519530b742a667ac711d5d4b18c89f11d4aad4c3953546e25892b994c9d2c51313c8c38c89fce5321e4a6c64a6a7299ba84ad74b4a73530c5b4d1d62c1071509d27c94d8c96d31650c9c4fb144ed4793965a89e4e910a43d2a58c66e60eab1464f93a54657c38c9c4f8d6c5071939e4aeabe5764f393a458c667ecd)
(br 156
(br 154
(k 6 9 0x2a787142b3a5e0fa52d25621576359cad8a8aaec72f2c40fa70d245d273e94a1a581296ce30c9d2dac0b056232e97167c3b1e5e6f27614e5bd9d9e2458ea3)
(k 8 13 0x5454a57da5bead4ac959be8c1b6b542de5e2959b850c12a665eb37d4a8989449f0afdaeb26b3a835a84c12d5ab75046e0d9a122cdba86882cb44a650b354a16e0751a632912870acd0914c4a5b3ab3a5028b0ca51869fa88913053633430d4279132c15b861a82cd8cdd52b4d14662ca0956283274653e916681d34493b32ace2cb68fe4da326d58868b3462c1568d939b59a9124e564d64fac6ca3044f9fca307548b356a28c2756e27445cfa794dac5aa2661bcccb235f989334fd9a18c2d9e44cdab5facb04558ea1f82ad9b27464d25195128259c348c785bec9c58d7eb20d2ab2c49f9fa452b5d1aa8781d4a5ba9aa9d26e87ada795b95330f6717fb1ad77d0a9a9b87b38ace16c737a8846ab2952ac336ba989446a8cf295225ae2431c91b28cd19b654a8d12b618d8d576b2796a9aebf3d))
(br 102
(br 147
(k 7 11 0x5a4f909f2e6793a519a88ba88bc2a44b2da42e73f5d44a8eb8548c64e9a08a0a342ad1b650be839b2a44d25d4bd86b4fe549f85b3c8d89acd36540a56935d0819f969a396912214e91bac64e9a08cf13ea511b48846aad0285183bd93eb294a33d8b69a486188367dcc679493e54b5f04aa46327caaea31d)
(br 159
(k 7 11 0x1e4e92d27493b564e9c2aca0473594e850a755d94a5afa346394631ca3b29330ab35aca8d2eac14293707935a042ac6b40d24e94a8832ad1b19e33d8e06cab99a054ab72928e91d106510f38e8912069a9f159292ca13a813056e4ccbdd253f4d15f656926054912369349d31d35b1416248b16d25aeb217555a46a22a225f2f75a08255562553e91a684fa14952d6bb19)
(k 8 12 0x15f0f2b716e6294ac088c98a42d26ea18b3716e528c162d26d34d162524a4dd53a0af9c6b33d08cdd52b493cd748c8bab142eab7466c685a483158e87d244b92aa6c643b9e631d0fb181f4e29b1916e5298a57fae0f2b7314d629b7515f5b96546d750b49b992929b1906b6285394a8d18e54cb2d8e1eb742d271b1b0c15594a2942b27cdd53a21582ab058d64f9c2a36be4f41ec9ba7d0a11aab27d2b59060f4abadced24dcb526e9fac9e4f9a884ed641a5820c6691e4aca9227716c1baa14575022ea790b2146eac1aca54534f2a4a52a55b830459acc7411a9f0d2a5a497b1474def69f60827c694ed646953a5ce36b4869bad252940d358b33)))
(br 96
(k 7 11 0x11d27ca9a3a2ba91266734f9d427ceb6513349eba61ad423b33318ead515d13faea9b518c9310a27929a9389f9fc649ba668787337839a7e7e99ba96b4fcc2aa216e99baccc2170a10b85a885ba66eb4d09da93731ab5f9395f99d76b2952a25463623260c1a50aabb4c767f2f1471754cccc5d5333faca924cd531493cdd66a2929ac9c4fa8e356933312a6acfebab1)
(k 8 12 0x5648e1a5229500d2794a91d02b7119564ea0fab19ab448790f25333588244d23cdd5190cbadd19878692c43ce564f594ab0c4089b588b1102b4d64b212499ac4d20bdc9d3facadb493cb549782e859b58f27b679860f27f5cc9ba4f8d1693c93274b3c5a4f24cb1d4a0c327c81294b2950a527d5e46462a33a58a2843e67a21e5cc8599d66ba790359e43cdc5aa27a79528b58f27d0ace54a2914ab0c186799e861d6461a452a58e5e2322558775095ba9ab5d4d6f686b1c103194a9d20a691146999aa1ac54ed449f9338e8c731499cd5594c88ed063274862cfd2727e564f31db490d1aa2059e4cd3d61d641aa819fc64476b24cd3f058c32b29a93f8eb14e6564954d61e993a6a233c4889d51d3fac924991aaa3232518c34a67a2bf3d4ecafccc8ccfcb9a628cc9eb2793a6bab5)))))
(br 150
(br 142
(k 8 13 0x2644c8a29754154b3c0f3912d5322dd52c72323a8b74cb04152851826dc6854b3c2672ec509f4cb068a33caf16d6a2a46294e99011cf3914c9526921213353cd99b5b8a95596d8f670991bd4a06b29ce69960d8a02dd3731d0b712eaa49967a8c3c87f0b6a32caa92ca6d678a9628a9a5422c97b49d582b13a4204c74582172e814b881174730eaa6a7c54b1d331f2b52a94d3a4b8dacb58a9b38dc57ed33312a152ab0d6b740b1c54ad67e1847f0735968a9996a95075588c8d15335b8a8a336955a5c2ae4e3c8cf9fcc1d16928c9d29fb984dc83528e9294a95ba043aac546cd)
(br 135
(k 7 11 0xf259d3752d4c4e4f2848792a709408c513daf9fc62abecf5494550c29c1cf2eb7a1d7c529433c8a59c93b312cf54d4d63653e454d327c9193146299ea714ac7b389931c7cb3d462d25096554a959b4d0c3388fe304b631cd2142c32a919526e60dac3272a114a5bb389f31c18f673d9f2cf518a99d4990f2604dac50a55487d294f2cf0ee3cb056335)
(k 8 13 0x20547532eb470a3548a3156286a3b2b3502254a34cd04152a2ef4ba2dd5f398b49e40aec4e568631c7ea90b9d4c37d1ed2b1b28a959c9cb34f728eb39ee99a685b98e142cf16aab54b34e91392d59e31ee64c45acf4e918af7c6a646199a0c598da462ccd4526ac42a5620a92eb1e7a285ee4e4a966a96831b03ea7d4633c67d9c2658a2656567a8e6a254c37c836d94594b62118a9a9e462cfd63190b0b3612334f7548b7aa45494367e128105454236b3d32f73a682342b9a6454d3219f5327f06a33a66a28acf28df30d)))
(br 157
(br 135
(br 103
(k 6 8 0x10a54d449e88bb7aff090cd84ac7170d59e963424d208f9f2d86aac73da195142673272f62d57bd7a9a60c9ad64a8cf6ff37)
(k 8 13 0x45c9ba5c939dc60a2c3a8cd305620ee4bd94306fa9f6296c0ee27c8e5b26e2e2c46097c2959a770629825b4d8f62c4474585198c6096c2c517173badc5f6f0b18b97f93849e7aa6e0d879b858b07170cd3bc9c3b93ec39454f73f3721814acd939dc3d89b1dcb61aab145adc5f5b2fe1ab698ba4e356de0b2edd2f3b9354f6feb71875b83553ab739d6ee626e9719a629dcd689768b5409ed34e787d7917c7827a73bfe1c2a33dbfe9ede16566cf756b7b18cd16d7b1dc5f52f62cdc6694560894d158ab109ab175a45c9768b546099a3355dc58a2b0532079a6c6460cd52962adf066b16e4d53260545588a2ac4948792969b2f62852cf44bcb1a29a4264a59e945978a95896da24a494a7ca2ac4534aaa566884a64c113d428c134b4458a95aaa7))
(k 8 12 0x33d452baa2cd4b499e55969276e619b7fc3cf40b537b3c67d652a29aa5668a2ac449e8acda08344c15668ab12caa2b36d33918a191b9a8c29f0e3568f7ba8860b56d211a95060e0cb64bb567230668ac4a6a87679a8f91a34318259e8259daa182346a373acdac30787b59a339173b38cd32b67a0963ac828e6d58ca42c652a0d9c504b155d66d626541146d5a6cfe8b1931ab48aca72d51462059b41938304eb65161bdb1652294a9066d954ad114152acacf9e8950b5d651a33cd52826acfd47190629ae5e132c551ca68b09))
(br 87
(br 185
(k 8 13 0x912545718a1ad8266a7ccba4e464306b3331a260c9e3a0b548c759e4cc425231d619d4608519d2911332db058a4dc6f07bd06d61ee91334a93196c748a2b3462869ed9e49c93a667b61a34a8a8a4643b9ad823a49515284c34f70f61ece2b56786b0ae3bc9c4a8952849a9e4d73725d869919e59d0628c771467306327d9a3a49128d8a61a0c56314122c53b94e1543b94e634ea0c4f4cd998cd47613373d85354f1b24e4f96b1708d6794166c34669a2730e2518a3629a22359a572da948690961828a8cc9cf6a305724e77a89e56a1174d4f2b55084e9ac4cc6d4e849cea9f5a9e5a249c8d84c9ae132f136358635fc8d2da5582d5)
(br 178
(k 8 11 0x2842b29124eb53ab44465294d49fc74eac104a9d421a8e8d608751d24dd468d48b142851d10a5152a6f3491910948c74f93a83dca362a4451e128da841eebe22c7b9b89537aa51acf2125a5c39392e49e6e3e44a89162a371a11b09095468d61b4eac12d4dec307299a4bcc3a2c34b0833e8e5b38c24cdabf1b1685a99aa1344e6434255235f19a7b8a3334d1c396c2a52a6f23a8bcdcaea50852d542232b56884669b2f0750c65bbd88d0d69fa2a5582d5)
(br 164
(k 7 9 0x15928741106af862b0d2e5368e2f74193c6c4694ae994349c508a52359b334f93d2bf4d4d673171454c94649c4cc244c94745ac89cd365e3e4a2a359b1919a51963a2b7a15f9fa13470cd9fcdc1b6bf27bd93f49d3f1d)
(br 192
(k 8 13 0xe9628f9106af8a99bc759aa513a1d5224749a8429d56b593c91d15946a548ea6a475274a9ad8225c8ea348ec659a0ea2528eb34e946b047491daca458a9f09ec27128e834e251d11a49e3b6908e9e4958b8470f9476b29ad9e4e6fd787bca4a3c742131da3df408f59a3c67362549cb349fa3b6723a2528e91e374723a3e51d4a9d327af8852539b08d51e24f91832f74d9fa131d9bb3c849224c8b54d4608c12d62e9c9190239d5831d93a13593c8a284748a2c45eb28e9f2137ac91d326b4a846b045151aa1669d2c3)
(k 8 12 0x35c35192e2678cfac9091dece7b867d9d5b8b88ca2f6706b6a94aa7c396c8ba3629c6ac5e722725a8f9999548ee349ed044ca325ec3dad63a4e61b5993835a9c679833b848c751615931b5445b0c4cea2355359ca64d72723d7c30e364cc466829a8ad0cf4687e3a47938a57b868b5486a32cf5394506bb3ce44a892b38dc749de2e8303c982633a8318f2d54c93f19a19a752de5d3e0f3171634cc9645e5d8697)))))
(br 80
(br 178
(k 8 14 0xcf2049ea94b48812a68b2902956bbaaac37e1e8a6081afaddd587b4cf4f212ac39cca6d8c3a875234fec109eb56d22958e1bc93d668a8b9c84e54ac70ea52da44ad1613171391574167975282b4cbc2451acda68a50abbab3d1725f2919797a7f693220d76d978b1dfeeb4125ebaa925055284dce8a1864b95610e9c2a68a2956a6f037e5eeb410b5528cf9f88bc9c619574337da45151a4258e2c42b96951692a5679ab739ec6c336523567245d4d0f6668dc7ce0422f1b9ca12a50cd2deb1cbedb29a28a88cf18e9730e72791810ea794aa5ec19a9392a4a29529c96d2dcf661c6c0e23fa959a0c33ae1c46ea6618d6c1c5e72791065b4da2554952c267b0f0cd252c115351879594d64e2a22a6d34d1534119b299f8d88cf42d04a0a872984935042d659e8d0baa6a12a53e68b0d)
(br 185
(k 8 11 0x30ce67bd04ba85056b759a94104ab06eb351694e969bacf66606ba09ce13170d530ea24268a5646692a4c94b4d13a1c56ad59e83cd644ed14a48cf5493a53430eb3753cd44c0949132a8aeb593cb066b0f2e20a563aac99151ba9eecfa084e96ad514a3dcb567884a959a6ad067a5d52f19b4119b3da6c6c0f626b3d6ba28c16a969565330e9a882ae8e31f072f3a6d33fa687bd1466ccc234a53890a31d330918e6799b3fa08aca4e99dd45661e99d44acd166b0d)
(k 8 14 0x5d6c74102959b41ba8b7334e99c9694cd0917d528b6dd4b6a75ab399e9334e66a58c458d65d4a55ad2a66df569a2c5c2a64eb56fa425890a5b4db40abbae3ec727a08275aa94df68a2d32f08dc2b349cdd69b1b0794a9295283d8f2950c2c6c7f66a969a06f5929529a2852d4c3cb3c2768a9cb0c5d6b297b066b0f0a594832f7dbace45d67217dba9e49d99a4f3d1821594ab066659c0c7ac9ad875f9ccd419a5acd6b7ce51612a58b0ccd4e8cd60d162e16716369a2ca42359a5a67b4d8d959189adca40c19c936b294d1466b2a2b6b1cf70a0b6ea54e8b4d03ca96a62a7515d48b1f2a8a7279678550acdd56a2c5599c9e5860d69904c9ad869560cd61e3a4a5075accd474935acca461be61b81)))
(br 164
(br 66
(br 142
(k 7 10 0x51445855a0569b1b34c2973a29d228aab66b04b98f92059a9ed4433ee62a6d2534305455bdce5e74834fad67f1b5f0b2a34da31455a3522a2dcd9b1b0c5408e925f696089ba2c9e97397ade8a4bcb58d51576997e0ea203594eaba2b04a08b59a68a910c53496e8166cfc07f5bcbd824bc4ca5eb7629594f59e156690d645cab3fa059b09)
(k 8 15 0x356e759175d3b42a3a7b4119e11acd29557651753a41474facb9740b3682a28b9d94b4d1c5a6cb5f9e9410b7aea8b590caaea812c6206eb4da0b3435479ba9274ecf666514a0cf6131729a6a8c73a6be19b3d0b73367b4d212979459eb56e604beca6118a1251a9166818502cdbaad34d0c754b12264b4aa6da09955d8e4f3d0a95b81ceda939ae7a7488d07318f65d68cfbaa059a234997bd76831b035b6366ca69a2e72f3e5594a68a0a73da94cd1321747c92934b354ad1151514ba0936311a7c9eca2d4ecacf9ec3cbaa524a446a66b225eb727c66a5f1b2d2ae88d66cfe9a33451ca42e743938f96689951d668b19))
(br 59
(br 135
(k 6 8 0x97b044a562cd0b1609541e59e1534ccbcc093a54c3eb160cd42a7659e92f6384e67b6f16e93a7d9aa51325894d6685166e6354e5ec5)
(k 8 15 0x26f7f4f6b2a0a64a68e1b0d6b5bc5b8418835b92f2fcba4f53be86f16ec496fb6a4e8318a97a08515ab2f25f4d109396fa2a56e29ac529aa566d06e6294e9afc6c30666848426de8db3c0f28b29522c39e8c146c4d583331696aa6b3926f45589d249c9b8555ccb6a525213f33a6a8ac566c5c58d732c73719aa88c1ec5835fb08b9a6f630cdce98360d7efe2e74518aa916b97b044896f52a8acd8d84bf07512a26ab04d2aca13e2b1226b62b3479b369b8b2cbee7459f8b496b099a8a4f53beebc0d77bb5aa61cd7bb1cdc2665e294c1b286327a66c5c5ba64e77384c744a55960929252b1668b12a92f45e6a424a313a265832f14560ac5aa236cd424336ea09b9f58284adc2c4d6cdacd8c426b24265e1828d0f29fac59b731375ad2f8e8792b37593894d749799b1d16e27d9b4d9fe0d8b19))
(br 142
(k 6 10 0xcd1621558ab4b046081236fafe140c281c2acb8d66c6c6098531d8d18b6966cfcb98b4cbc5383373b839bdae7e5a49edce37450c54a94517d63a65619e8294ab19df44c956b7979652b446b059b09)
(br 135
(k 7 10 0x3e54d1220aac39ccd445eca0db175c66ab12521b4b15d460d166a515094ad6454c629ac94a7e9a45d29a2b3454e722e37354e8a5a69b2f24e4a4aa9a8cd0a9b1b3cafa4e9ab0d2a0b7669cc9c99a9d0f21367922ea64cca73db1d4b3d)
(k 8 13 0x2fa1adab59133410b1a66833d0b0dcd9e2955765175669759a9594f43199762d06ba2fea9a877da28953354132f3716f6082c66ac1de974668c30d656b353a2c4cd609cc668cd18a26f4d66ead3a1355bac4cd60a7e663342652b595142cb2752cf6122c4a6a94d5286b5aa618e6adacc4d4e7a294f966df49993ec4cdc634a5b284ecf5aa9ad7e73170d59c9092c484a4ecd06d468bad064e95ae848b0cc79a848d6493ac494b368b19162948e918a17d5964e95a08cf6add4a0a52f7ae929097d96e63dca9cbefa512526ba291728a51165b4a676f624c38b24fcb114aa92f9c361c5396b2fdcf161528d11ca0965b997fa76d2ca2cb63a0c9e7a4e53d3dcbd87bc58abcfb349ea5e7b9449ea5e51def890e5336e64cc7f1ecb2dad6e11acd08ee5558c16a9ae9b1b)))))
(k 8 14 0x84cbc791093f85b46a4ecd0ea26f1d39b0484a527484fd0946a4416d9a334e6c12072e4fc48c265ec5095408815a91b11d9f9678d9ad5212e3fa04ac9d27ca459a2a5190daafca425d1a51c75546d2424939a59a74c7582ab12a1ad520358413fd0612950ab35a359a4a495252cd62841c2487ab4a96884358aafca4515ab3583a9565b538b9c24cd254ff1d60adc54a120699eaa42a4e98d83dc82a984d051a3347babe1eea9315366915257cc54d8ad2a4d266a36527c87ca444f459ea33f23745b8a52468b4973a298f3d34aa63acf1ee235023dda2122730f948aac458f27c91d57e522d31d84a059a0cdafca43c94625f1b3faa58ea5020a54063bac252b452d502232b5688a2869426e2a6cbc0e4184c6a9d16128ca5582d5)))))))
(br 123
(k 8 12 0x67a34bd0cf3b8feb103467274cd4097a1ac57b292c63a8ab3a455e050319e3055749468771fcada5aa196c949e69725a4a692ab58d064b1b2a240da27481fe66ab03faa59ed13a68220739057a075168d6407568a86e630441b460696d0532049c49525ccc40838193720f16a968d340a9a6943ecc0c4ca85a3415288310751066d46ba98ccc3454a1a59eaf94c343144fe06b14c93f184b140d5608bbaac2cf0b162ae4428a8834dceca8540d56c1988b717b512f6a897ab103fd255625ca097aaba89492f4a49615ea5d6ec126ea495ea9949d206b9bc9c5592f91d45f31d)
(br 88
(br 136
(br 150
(br 54
(k 7 10 0x2e42e4eb5f13e87c5c5a4a325840e35693aa1ecf19e5e81fceecf0f36d4d8d708a35ceb8d159b18a9997120fed7afc3d6e0b9aa9fd8b3d32e539ae18a5545e9e4fe9fcf925354ccace8c9adacd948c98a9fc68d5119acd944d9898c98b4f0d24d97a2f58a9fb4d1c4a89f9a85866ab6a7c5b469dee0ed20eb75354c5165354f36d1364a87935d7eb229f5f0f36d1aa62e646a98a53ebe1aa79b6d657333)
(k 8 13 0x1398ba9462946294fe50a0409b514cd02164759e942970fe494a526e2d9d5468b22e4fa3210f1ffb259466a24648c8923f82da05ab69a3835a6c9f2643a9025d53225cc51fcb35999b04718712be9ba38a5a889b067ce5650cebe0d6cd232cf9badd464d49a9ab9709cd459ea5183a899f558784fd1cb1b2f3722f352b25ca6c57c9a0b4ab275bae5e7e45d3e5cade6625427e725ca94165820be5967d54fe9d1c61c49ba38a5a8947142cd1aa2c8b726cea8b2d89b1513a9ae29f510b71967add464f4a8a7b8b1519ea640d59ae0c92d66a22bab726e7b5f878a3a2f3508ba7d024b9354cadc4f97227c8a1d43a1ac3ad64b9409699aa6e6629419b8b4fd1c1945ca96bb3d1422cb3c2e88a27ccabd136143475445ed6452ce6aa335952f53e0f45e8bd9e9942489f21964508cf2d97a535c9d4fe79))
(br 102
(k 8 13 0x464cf122ab27c4baa21d516244388ab1d51b659fae42369227f479288b2a3812966b3b1419985b27f190792c94ea211a4fccc99e2c999b63a11a1a4e26b14155951b9a6eb9b29331027533ca8822cdd5f9fcf58a4655f5743cd448cabf0f1565cd37a883f8ee1e4f6b90c2d473612cab238f66bafccc245563c9a32792d642e51a0b7512a2530d264573653a862b3cab0918d93b9708a790ead1151999919cca66a1e457d3b308cf2aecb3f18a185462a33757e665261f29929f44f8469aebe13f49939390b9afa4f653a93b0773f96e9f099db5272d94d4a23443cfe9d03aa36676d175999659cd7cc59e95f0c5a4949ad813f8ba4e368f27928b4c9d3915f94963a4c3c2c741d39836b9692eb49b9cce6b17)
(br 96
(k 8 14 0x12261e34123255571a51eeb8b0aaa4591c69191a6ea53133302b4d1cb2349b49485926b916a4d203cda64e87cd406d4dc3eb611769a3d566203fc9eeb5b07f17e4f4713f3348c5c13349998aaa3b8d16e9da88ad9cc914ceba5d44e5474ceea52539626cb5d094d24948c4d725099139c1d26a25268e43e5355c593303c8b291c687f4e84d96c3c8b27f0798ca46bb830ab3586ba6ed2488fe1e667752981326f6b9293ba6c19652b70d2c5369f42f6a213e5915f5bcc666232464a7510b798cceba2335d119aea7eca49d29aa84ccb24cd33752324fe8e2d69f9ae675d5552a1338d3065d64f556295119fbaaca4dea25ee8f272a30f0b24a53e0f659079bad24d73392d641364bda6b613b35919b496d0fa883ca6c3149bb496cc689f26ed26da389b0b5d65833a97a6b27e66d5)
(br 78
(k 8 11 0x15c2c70f94add5916e26c31b28ab26737a7ab2cf10f9d8ea43d9ed5189678ea2bf658b8a321eb76a86183f8de5967a546a98367d24ad8a59495945e7ad1aa9272dc37c5c9990f46d9ed59ace42ae4e4a56e2442ca5325ac8999cccfce461c8e911679e8a4dce670f8b94759493c944ce4e7d6892751c5cd949fa54b29651a8eb2507f3b8319383d8675f2929da730f5b9f4878b4c9c93ccca4c3eca2ad6308b87d9e73176781d52e9b49c24f593886912d36cf059afa1e4fd3343c8e1a52e1c4593caddab5d)
(k 8 13 0x13d27b654d45c8cf2ba7f52d544c66657498b46ca346ab59053528c333eaa28421e45679b66a7d03e856cb35d52adc3aa6d161a445d6eb94bb543284baac9ec5d862aa954d57a49d1927e9eaaa9529426cfa8bcd59e1878d06546d7408dae9ec621fd178b0e63b9474585ec941cc6546d74625309fb171a236ba494951c8aa94992e3455897cfe4a1d495316ab750d7a79559c939b38bd0fecf30e29cd79caac9dc3eeb5dc593709fd571a0aed7aee0c2f4ae1d5373b83b8feb96bdd4a67d2ca9e8c5c683c89994f0325ba835035cb65e9e5727523295aed66a291)))))
(br 140
(br 129
(br 60
(k 7 11 0x9dda53526b5d0b4ced8221e9796d94b281326962891e5e6b6f1236553b3c96b8c0c6b22eb715658a3149c9d49cc3eca0b9518b95661ed51596a96187d965a244baa9266e877b09735ed64feeb698e8312ca9f9dc595729fdc421f599b9654b4b656462752caaca5abd92d441ab6b96811e6b5dcf9955ac62a6b5dbd896b140d371684a30de4f96e5ad52868dcd6d347)
(k 8 13 0x5245488d6096fb494648d441b58230ec530e9cd95235d28e368d725d472d0a70a7b3b16ca7183f8489aebf971459184fe8587b7a9c6aa8ad70686e6afe5cee35c915387f262a71dcd767a896535462d74594db2d13a6a8db45a382c29d1a2a325123356a2a3d155221ea28b93fcdc2a359ae825a368a974eb442a4911dc48f2e8b5395f2e6a7276ae959a2b16b62a45658a09ec5d8a3a50460ee34992a4462854dd63a5cc455264aa30a34685d0ee518b72335552063594e87714cb0c8d2345a88575222e851dad3f8d13e4b5ab692c211c9fb5d168f3f))
(br 94
(k 7 11 0xc1d1d3f1729a84b99525a896b544991aa53838d95468b10f2caa3a88a192c12c8f691fcb2a8e8e97969e44e6ba314a89568a24b8726a92ce4f2494132c5aea4b51183644d28e84a9a6b3459fa443565a28b83938aec9c0bed5b4cb4f25a4c3d167e4b425a414771b6523693d148e91d9284f996ca7912260d594768b3fa88596cf1b43c099c3a3706b3d1652c1)
(br 150
(k 8 12 0xdb472ca1aaa3516a27719733eca59cb8945ace6d87a88b39166da396c594da595470ea1474ba045ca2dab692a2a3acaa32d8845381f552b996d6e1b4646d65ba3cfc8798a6a82869b22f1a634fe87b3eca314629ab690ba0567533d5a7fa389d2b4a799f6538c18a51519832c33b5661f513b8c11fc173713fd1c6a8299d54e33d468b0963a88e9d53ba884b27e8e0fe750ba28f064b67a6c23ad5a88d5a3a64b679)
(k 8 12 0x14e911e56527eaea8a22cb9b06b745ede1e6cacf13f92ad21e4b2c6d3faed1c8da7e2c70fae854b22cfa2ca4a2a3633c8b9650a325afc9cad91733c6786ce3cdc3c4d59f393c8b716f831324f8cd495222dd9f5b0d7b89454bc13f07258ed467e060d9b8d369472546c49591b1c3cb5925c196346f2345949dcb29c69c8b49235b0da3066db4ca67e5d5399a929282a8a522a341246b394992ca4c248c8f3fa2856ee29488b66cfd3902eb34add067e914d468a5227445aa44b1aa669526d2fa919fd14d2334ada52245833f27f39129b4a7335151938a8aa5a2948d5040e35aa4735c94aa2229644688dc68d52cb04a8ab2919fd14b73b))))
(k 8 13 0x48d1433e76275422457b3913a5b9532d8bbe451d82147b4b0436922cd8d8c508bc6922cd263699f84f552d14a68a3044a6f64a551b58afca64b3f074d1552668e95452960c6cee26493be45a67e999d21d52551652c15e867ac24c9f3511672db51679410ae5392f5168aa411d160ea8d539f2cd169a38995a491a883add66613369244488a736d1c3549a06bafdd67f33a0b06062fea48a4b56d3472ea2bf6b586b3330fe1aa59548acb16ca286b49b46368667d69ba9fcbaad652686afa8e8e1aac12a42eac2555827f1613ca8ea22a3693043a94f57d6e35ab7b4dd4596d62beb7bad666731146f93a65b1d)))
(br 98
(br 116
(k 0 0 0x0)
(br 132
(br 72
(br 81
(k 7 13 0x44488a64a5059466b2bd13225d7a24688a949b92ebd1584fc9c2f6b3372de0c5fd1a1345b13a774c93759c4dcae0d4ee4be0c86e5d7a6b29c5066e29e9e31c5e8d73791b3c4dd9704470a515666e4b9ad3f3d24e234d660cc7528c1c9c61c9f20e4e4b9ad7a2bcbd222c711aa767d948e8a0a36ca20e9e16c7b52835a6e5703e8b51a3190d3594f29f432ba5d7a2ff9b1592bcdca99873e953a1a5d3f47)
(k 8 12 0x9912524b61248546335d47532bd23a5e91d12ebd398296925ed86ca26e9926e4baf43a941468b1c45862e6a2d857b650a4a66828e9494fc5270a0d337acd8e220d33713224e1d7a9f35cf43b815cc7374f8c1903b89fc7b52850c51b28f6a50928971dec24926456bd3c8264a8b0a510e7599b9dc4ec9d92381d653217d81e5d234de3a27a994ec92dc6229f0af61c8e27c30e494f95e6e3b863103cbb0e9f4baf4d72f2221d48e9474f565474a25653f3ac453e15e45e223c873125110571add6925b0d281a227b5284bdcc474ea3489731911137466b2492b83a924348c6854f96c1d46a18d0a28a9e93dacd8511249ad7a95))
(br 96
(k 7 11 0x40e8e9f252b732e1dc971326fb58c610f4d92e2c64b4ed956e2227f2642387f0ee6db2a353e6b0a4c3e224d9595942dabc4c91a9b4f822e6d4d82dcece69f0aab1ce614f7b579d44f89fcba7e0d76729375aad6c3d86b0ea5b57836a7d37476aa5488a3a2765251c889294750a690592d92a750fe56cbdca6ba0b665a393b2232935a353ecd)
(br 76
(k 8 14 0x21e511dca3a14a8885a3c0c9ec44868850bda89268a277298789743c104879a53a9f9e9ac2a31d4ed036389da635d87812f98c3d7a739e812d8e71ac9e416d4a53828834e5c829f1412086f124a9b54a230d14545ab0f4287b046348750ae34a0cb6792220572dced0308381d45aa7363a542635d516768885b9ada713a13a6b39a7e7a0fa974349f0773989ea0ca51754f506732d94f17a732583b9cc528613996c4bc195c61d6e5d53d9b87327ece09b5ba544fdfc6a9362dce661c18830616aa1486a6c918889253e7d04b4b83b9253e13e97af56e73cb9ac4194f18e5bc8cfa215114db3c20c855e86106125a15aa097c7911bad3c5d4a3233e8772141d44b9db542b88525af4e6a7a882b96c3e87d3a8c715c966f0a79b83ea9d0620c7d4bd3c28275968a51727512e070d0923ea7e8ea3)
(k 8 14 0x38ca54108d5b94ac70e2444fe4ea7c528c627cea09f36c46522f417528af4fe9f1aa2f52e8527442941444da8d3582f4c3610bd474c2165ae8d5a4a6c9d28d445ecc4f32f051a093a0a3414444451a9d29e975b9411253e8ea45d1b114fb344e85965a853a835a8e7d222754f8850a7429d4144f242886a14eb51020d4e853ad1daa5c457107471063d83b9d5367f5285d4a26b0b89849627cfa970889b4613e9653546128f313ca0c318de18c75358b8a231d04b96e6b29ea2a3b5496855ea8c0a3b5828d44f27b6a81ea6c1e86f1ecb29503f28ca243ca338a0d4aa9))))
(br 136
(br 96
(k 8 13 0x4fd65c082469b8509365a8c6429a51488fa26210fb285ba8945229f262d58c89f4cdd42c84ccb74f26d6e2145392e5b09996d329b0534b3332da442cabd3f5921e0db5b51e7e09735cfc3ec3c9493faca7c878ea1a6e29db56d2173552062e61e51207592361f61eb713b24b56a32f05916535c3d3a0f733525194a899a048c9d52e266631299282ca8e35efd7326697a6d6431959464b93acb413340f066e123514cee611a0ca3aa470b4d1474887740dc57205b35d442b3bfa6d1e3294944ad97343e4e968a6a5b972933599c5d3ecd)
(br 72
(k 8 14 0x8dd94566ca698ca5427d37a48a75c84fe929913fa48a75c9470a09d4f966b227c28a94a3a6412f3f46d7a43c53a8f034f9ae5e27ca6a0457af43e83d98c1ed3e6b2895514a28cf4934923a205862ea750b64294d24842d34b2514f8495ec652a0c48693eaf059e4e9b9ad3e4649967851c6b9babc4bd3da490d8c8c70a215752ca4fabc398f69dcd94425caf5e9470ee4b9ad3e7d015d539ba7d5e0289ae6e9f4ed65475104fc0e320a328a7d7227c4bb0c30c9f8c8fa312ca6193e2b6144c7a8c6549189ae7e04734834ccc7e7b08d1344ce2e289a4fec30c6c9d338b8b9151a68d31928a7c4ce92a54e88ba9422f49464ee635733db3e36cd)
(k 8 12 0x12910fb894427d3d289ac3e82dcfa6b4f83d9f54aa312f6192f07d288eaa34f897b0c1353e9447551a7ea2b513e27cbd0eab50f6018dc4fb4d4f84f8f67d52a748687b0b26305970649869d5aa5ea15472d10610aa30b246a5c53cb225c969d5b85129b2d0fa4eb62969249fa2e49d3f0a32d248a69443e9032d18e641a53a26b334fd1a0ff2d25a3140e041d4fa188820b63dd1c468a31fd3a6b28894a5c219fd03514fb3423ac701272e9facccd2a2a2a7c7439a7d4631d0f21e2e3599e9ac5c94a0b2869ceb24bc9aa7ca4a6a7b3ea8c4f88315d411ec359473da629f51cb53a30aacd444f90f27cbc25e6620c7b5c99ea307b678a3cb44da3b514fa556a99)))
(br 140
(br 96
(k 7 9 0x4b44691b4ee5e669dc2658e4a84ba359a46d0f97a1439936579032bd1a07757cfe5e252750ee12e77258b640cd68d66a7c4d8c74b87b4c8539cc6b0fb752b227e8a8d0e64d95f274a84295f3f16542c3e5ed5)
(k 8 14 0xb50bd4885eabe7e81d4412c9b40cb4122754f95117130a15aa27c98cb57aa311a27d6a4a45969b1b17a29e76246933fa8cbc50481a451a545415b88d27f4110346a453ecd12a12b1d3490209b256ceac9ec43d5197a05aaa90c71518195196906624c47b26c9696ac3409514fc51eba5345b2f6a303488a8c9ca92d413f4d476a32d09f9f810d3fa2d464e2056a145524b45ad44f359030c9ca9276b5ad83564e85a8dd52a13a7d14e914a459e7e29f6796d1c4883d8194d2d71d9685753a7b316cacc42895d47663430a248d36b22149b23a2e5aa61c18275aa0c4771876aa169b3b0616ac0eeb515186add4aeca45e83ccee9b512931b042c76a29d815cd6975ecfe5e99))
(k 7 11 0xa6cbc2665e264bd10a54b544b68e40ea225abd3cd642f67e81cbd73311524bc66a7d822a4c10c166ccd5e5eca44c94a5945a9655259b5114a67867abc67c0d6a5642f4a981cf4cd8978d84ca46072fa88bd5c429cf35996cc5722b32d4bc25a732beb34112fa4813245256635996adc08516ce699ac92940e5e25ab92672966a7d831d)))))
(br 103
(br 116
(k 0 0 0x0)
(br 102
(br 124
(k 0 0 0x0)
(br 92
(k 7 10 0xa0cb4287024fecb29142051369d51a284216aa92a365309075a084192325122276833546c643a840ca35124741469231d24a31c63d44fe276325b88b27a4ea0c40a4429d224e9d6822ac49ca755a463a12755a4420483508639d53a489c41d53a7f1564eadecb11)
(k 8 12 0x774e479141ac8a29d0b23c83ece4928eb5938d441ac8b98e929ccd445cd22946906b2e7a5b2c5c7da493330c57717659c9512935d085a893ac3059a8c743c949d287936d96b3270ea0f7714e87526a9da3818c940fefa8ea4a512ba5051d0fd2a75a8c6442a521fd4a083b2a964e2aaa89655264e8325259468206ca1ac3c97586832d632e4f619591a56b2b279b29ec21325b283ca4a0b2123f18659a88b2ce66a7124a20434a4451d4a83b283f20e827f88a84102a125a3a4742363b2508b1e88b2ca9612504496a24896f4a4d31d1252c95148a3632a9)))
(br 158
(br 132
(k 8 12 0x46b1c266822be3a7cc9c8ba4e49dc3418a1142850b1cee4e9117d48aa55658e1e4722251525948939d54531f25acce410642a348ba45721d48510ab717b2750823b4543d0a6914148a35536518e4764e5f441a6e87a955518e2dd2770d065d47cd561f9123888a52a50fea8a4f559c80a5e196e4e831753a8a56388bab327b4dcc444d214aa9c48509d4b1a16da15b8ba964f0fb29e440d8e1425f93891142418c6ca49d3721f4540e72a3)
(k 8 11 0x11b5142e6c5b2f31b29991e446c7998da56a15303a8ae440cc70755cd0c496065ed66a21742be919758f032cab9a4745548a89756ad124ea29274dc9c8d6ab8bbe43cb222e6ca1735d0d55c843cf317aecd56a1e4ac959355375f04ad944ad6517236aeb54f2b79c8a11424eae45c863ae50fafa6c0694a9f2a106d3cae6ca4fc63d8e72b79687915963a6e912b2354f231ca726e3e70a496b24748e9c4b5592bad53c86c6e38556523390792e4fe30d5d38ad6a311))
(br 81
(br 179
(k 8 15 0x8ca122e8c1c45199c8f95ad44849421e5f36504b4c88d35846a4506272992a4f6103469034cc643d94a5091d4cc443d828b7b53e8e991033adccb62cb454e61e122515428d41c24be44519212a1046a5abdd1503849038caa4dec701f65aa92f6325953f07ca86cb2d1424cce6222a2b2965b996c22351097299ccdc5ea5217c7f50a0e12b702723f469ed325086b18c4445ec650f20c9616ea1132a92d8bc13a8323435add32425425cd37548fcfa1194696c1fa0c549ac8898d2216e40d530911a4893319212548311327b2ddcc88939848a90f6998ccdc1ed3208da2d961288c3cbea7)
(br 193
(k 7 13 0x5e96b51206610c21032db2816cf2c729e06a90fa9c8f21363eaddaa4c86314b1d48c440308ea5fcd96c2fa0c3a8a1869bd8e474d51732da6e41a354e21abd0a2a4abdaca3449d7a514a54c9531d0614693610a4b54b56a209146aa41fc5f44542b71420ae81a78a765e7ec713b8cc9ecb090bd14e2044e4f3892ba2c426f627279939ae6ef9)
(k 8 13 0x4745a93a16e9db7a522067b1ad3b15f431aa5ba4f6ba89514b431ca7a8c0d53190b53d8b58e92728eb2cb4b2a673912a6a90a594d54e96b51509251023ad94b2ce44284ed95854aa4b5148c446a892c64c72e7273a8a74dd0d4e9450fea2a351d94854b54644b5c36ff4530294c96a22f42451a2050a12daaa90963fa8aa1b2c24a396e2c727378a70f637a741bcf25792351af89d2228cd44446c7659bbe42758e0f69d53863c0c939739babea225b6527ea2d442c95163c0d522743553a5796428f310b7594eb593d9aa792661e6ca1c44a9e40f631b9c66a20953dcce729126e8c9362b35128ea89ee824cd518ea66221530d137a790d1939bd3f426124e751452897a214a0a3aa50511851a4db553208d5ed65115054214b45214a118ea3c0d535104b0ea7f5154210a4db544694a9154d96122dc6f57df375)))
(br 74
(k 8 14 0x22c9aaea5465a7915e40d06a8ad42f87b0f610923810be7963835a347b538992355e0d5c69454b6ca1e491ba9849d34aa4079b2cb425b6d2cb0d3cd46b22aa9d59452d441f53a274712dcd20d29d2c8a8db4a5266b2cc4f37503e9e6a24c493b0d3b599c87525a4287b20d6b514c8594a29d0a35109a9453a1ec9398ec3a890322c93cfecb3909ab0c79a893f595510d2b58c8691163f0694e88430ea2b2cfca8af673751392be5ce4e52438a935f4668e31c2c7afa496b32f7b5ce632721f19b2d753a1641c8f2574b39d0ba57828d753a5ec66a35948c443f8f61bd5614e7b0b729cf63305087f2d4f3af93a2e6f07fb191d4ccf628491515173713aa296a13ca748aaeb21ec5b8f63302b86faf93a2e6f0a9276662047b5a8a748aaeeaf9)
(br 58
(k 8 13 0xbd2849acc44d6a25a8af2f48195f5b08d54eea9a9ab519cb440af40d235168c741432d86a3af9093abeea40c48aa2af4e8af2642067b2fa456a2742bd36b916a16d029996c648c947434a3d76eaaa92d7c92d1194cad63a0f69d05bae6ba9b6a81a6ba9ca6c910964e423d1c2e4c75d3d95d2bab91393db45369d1473d96e4d8b925b553fa86cb11102275a21394b7836d4644c9430dba888a742de7f96a86ca4456524f2d127adce6ab09)
(k 8 11 0x1293451d25b1913af91f284a52063a1ea986d466a5525a4351d426a24453a13b09aa91112986a3aa91f288a072d14216ed287c26ca851a28892d1a309ce888ce509ad84db4488a84888a984936ca2dc8b21e3d1164c81796d364b142831194c8d144542252222661221286d6c4695f03548e6a21a30909691d020ee81a89a31904da0499be65aaec453ad51514a61a0965456541c9e224445e8f626d945e8f60ff1146473514883882a63a5d8cd4454812cee41cfe33294c8811fc40a0c133193b881222994192c0a14087faea1b2788893decaea5b032bc698c9ed3ab5)))))))
(br 113
(br 94
(k 7 11 0x6a8b7aac4427c2967a953fc5c9396e94aa30d0ea3593d07f2b87f1c4dea3458378b6459fc27e6e26f6b378b60fe5745a8d2b2d08624751988c26882ea8c2d8b7998309c4b7519e65a8526e11c35a33378182acbe3f95f2ba564e40c9b8a3c3c9e8a1169526e0afab8b9e44466f5103cd953d3fd0c077afcf62e5661b279ca44119248ba914bcf226546595512ad2ab5)
(k 8 11 0x2742a4a125a140f33d8b87984d2412e799c8a384c442bf334e89994542c5e7a6352a0e65151cb4999195192d5483127e12b91429781e4eb1951ad45a8a15b88892309223394f9391174889cc5d3a22e972dc93aae126b117446721433a9fcb7849e67a2233997b444953a12d8c92588a74c625b1913793c24ea4b4a12d4272a4eae5a9d8b93301c3f96f8d3422bea2143174e95415f9996b7f939bc1fe6e3786f3d86f55d9c2bce2276222741ad334ea15022bd22091b28914e9c4b750d652a49d450999e450d26724cc3c9fe5b171229689bd4667110b75091150d2748896a22793fc267ac3))
(br 83
(br 158
(br 136
(k 7 12 0x99614d50cda49425c8b99698503a9235d66d453e26aacb444e52daf852a84b9a8b355613ea125e8e93eb95e9fc273514d59a5453e5e8a898e911421d4606ca9c8944fcd624a7d72cdc284ace4aea735f09f4289f92d46b21a29d6aa342157a4b53313a2f4f21fc87d759a9f06d0a2795e84ceca75669ab395c9091e49ca8c615598487f1e4a396b5c4e53ad55082e4f21e485acc244688dacb35a2b7)
(k 8 12 0xa9153691235198ae405d9294a57a44a9a88a9a2893c94af14355c0d9ad113e2641cd32854b44ca52a15b8a10a12652aa5638b289dadc9a2ae3a6b6896547427d72750479d8287038eb4425682a15594134494a853e8d14193951173b2a534368a959a4e4474a351075b29395290b3128616e852de8e986a24a662990da2a88d0eb654296512427d1a3ac945b839ade1e853cb441cd6e28d1a0d61f8359253f8312a3cd4cab3fa857b09))
(br 148
(br 102
(k 7 11 0x1458ea7649535566228d10ac108b3e90a4eca1a14b296599c451ab9088906693f90946a840c31b5c8259a48e9d5822148dc769211a2364a5945750451d46bb099d89baa36510a234aea164b5913a14957ebb655c9f622b7068a3487a66a2f2cd610ac1223094ee8e1442deca56cf7112b24453b28b442225142b06ba9f2362353511a4eca36f50da2a5)
(k 8 12 0x2d443e32c12123a8b2c451d60adc9ca120e71147582bd22224b095090923428a8d84a842cb1d84ae57aa32a28c83fd449fc66c6a18408813fb053e0b2a0d52d10b611c4b559099ba1ec15b84fb045451a5ed455ba6e23442adc86d0ed3095e84eac70f050a34133832dadd5950e12bd518aab04b2952157195acfc88c6c496328e9114763687d4460d1488ce4ba09ddbe1eb731c4c84296d391730f4fb0415909359090974dcd763ac83fa0c0c70f3b95e2b09931852c244cb056e5b3e909a1af4f32f))
(br 153
(br 136
(k 8 12 0x630bd16a316b9ae64a7fa88bd93a7c4e835a658225b83b287b428a1274c192adc274488c12466b51a484fb04d52ca2be7da8b5c608509f6a2bd9c85bb05650d5938c15ba74ae80b6b72cb0499d488d16f2d50d46b29525a1394eadcb96a85b9e496a6411d3cab35196ae57aa3091a4850b36519c84ec9c9bd44a8dc43061eb898c3c94d5767249eb218c2dd943f9ed72754f85110610a6be0d644e549488915c84e8de4e632be123592e63a1ecc6ce54907b4296b59cf891172511824e885496be274359a9a4d67f2b226ad4ce49aaa3494891b2754227e8dd94488fe42d45728d558596b28d09c9449b9a53a1642dce49c9d52ac111ba795d13a6bbf8bfb1e4e50daf9acf608555a345cd599289d3294427ee68da72576b275b2ae56ecd)
(k 6 8 0x17a4c5ab391aa2f672a313952b341d532266b227c5caad9a16e2ded2a316e2dcf227cb725583599885ed442e55657b35a31d))
(br 132
(k 7 11 0x42a4abd0630fe2b07f4f8c65b5e8c140c8c8c6445a2ab0bd9d5a2d52322341bc18594fed15596546d7b31af4d72f122464a96a8c10ba98d827f11b455e87b25c4c9525b0b6a50a52a8a146aad8e9527616d32154a95c825a6e20c4b3ea3454c5713ba292d1a31a642a8fe31ae57aa31278884ea848188d5c9831d2a21436593c45561ecab2dea1b454acd)
(k 8 12 0x40ccd25e17aa34bd73312ca06ba0cbccd81b441aaa396854d2b2d1322ad9b4160840d7da8cbc9f95e81b35a31d1693e969968b90c7488cd31d73510a8af65f1b0bdac9596082a39f4fb35732d3f959354292ab8da7ecd19a0b2b4b3455b1d22172cd8d85c942cd81d451a18f4928c6383193ebd3c947592925344b4b7875cd3e1427d4b43450d34d654908d2d8be5ccfeb955b364f1125e4bda2099a88b93a96d825c4888e488a74304b675668428929ae233f1229510a46f1a20ea24e8429d4b8d45724ed032b3116887531a2e8eb1160b3556344979271cb0428e5a4bd827524a4c81c9a3454296a25488cbd83515e96b4fc4293f1a5524452760a5459e5a1532db592d264a99fa8dab19)))))
(br 148
(br 136
(k 7 11 0xcd1029f1099799ac3186c71371d55510f6199b255c899b3582b719a574c13348e2e2b2b344d59b674be6e18652b3452cbd8f9b0970aaa4a6b5bb044c8235bb0e5e30c9a9a29f26a526ca0eb655cadd9a7d1865ca7274819692b721e99cd45ba6a43c0fa72cb8d4959b171519fa1e62e663446698eab2bab73a8b1c2468ce6aa18e74aac9f1193cb0d6a5442f75b4f87f60d870f2be2e2a12e2b9a8cce4b59)
(k 8 13 0x61b342959ac0abc16e3698f69978b731d9a29546344c10cd61a861e57c2867f0755cadd0acd99d9497963a4a7608d66c943051a51d144bc66aac9f92cec61abe7e163a88c12e6bb650a2a3692cd8dc6416e2866d9e99ac392852b3461e055e09b3fc3c68d64a317268a0c1ac83639433169b041b1cd68d618810948521a304da755ba8452986afb2825c92e0d6e6b25ed10d25b891adcae2de0eaa135adcda1a532c716e556a22be86cd9dc24e9))
(br 158
(k 8 13 0xc7488d0b35a251491ac885594c4a9428eaa99a0c242727f26a9f668a4a34a487e5c9fd861fd3313321363cbc3cb8abacd5b89cd9455d7c27e4a125b892b3761850932ab63d4499828a849987892ae59a4e4a88759ca849963adeb2244e92d430ca9ae6c78d8218d6992e61f5d15f10f2dee6c3ae85d58db6a6b495659b332d60aae357299d4d6e5945bd4ebf398b84fabe7f0595cadc5b875295722dd32c7172173895b838a66a2c39680e695a8d6457d49468a34cd7f5bce42be7915f3cd26ba5b45b4f29b9cb45ab11)
(k 8 14 0x6ba8c14aaf9c842da42955f39a0b34b287b428b992927688a4a62994b40bd3565051a88b9d764eb519916ea8dc5724dd2711a34951b8ae4c725618b749492b45aa15161a446ab045b922608c3354c137ce43d96e0b29acf2b796834d744e64ea88c721f27546bac3488491866a96583594a84dcb43b87b87adc1e4ead551975545350d64bc34b8896dd4ea5c64a25e6a9f0a6dce2e26a59244a134da45b8b78694d1a43453e753e8a6e362e284d128d6db285bf04a39ace443cc6142695595d16546db41a7b2dcebb272fe87975b9cd62f490d1ae95d346da1a2c8d76ca09f30e9bc111a27cc3a6d24526bb654287109b9ae9b2724e9f2dc50aad2a1e52726e93a7cc09a2ab14d2c972b792d659b11))))))))))
(br 125
(br 83
(br 132
(k 8 16 0x1252568ebd13d4861acf28a11614745af6f65b58818d1286aecc1d1d0151b541fc1ff426146815d9296e76915880b23ec664a8896d2a0ea95162912ce2b3231eec683030922330bc3f0ea1b9c4309f6e612f2492f30dccf624e7bc98b1ae75191a3546434389332d02babe1a2bab4cde7b2f15d96896d754786d8414737ae8f6546462349da467f253cb142e2b4e1ea60604b793a8d4c518a9e14ff639b84d64b512a73db3892d9d97b78bda467f10146906a30458c996d1241d964b2110d496a24967a284a996e0231483c9e7caa0aca355392d4492ac297cf4629119e9d411b619689fa8c7f92c06e6494b385b486decf0fe51a43510a21d73e20d46127b2c9642b4cf4b0a721473b92c06ba3042c26346cfc4b61a4365e436c288da68ecd)
(br 134
(k 6 11 0x3cd6488cf460cbcb29795a66651e7ecd25e07928c8a6adae5a54cd54bd7a28d214cc97cfe22430c1978c55183f22249d8796d745ea234766d8428f6566854ad2cd998a302f6d37fa3b365b35)
(br 136
(k 8 12 0x3544fe5e4e5aa08daeccd2192b344f4cd998d5518acb16432d14666a7a25f254f43a9221d68eaeb367e1e46aa8e5a1ab390cd46cfc408d5458cd528bc0816aa8cc6bb0459f44c9ccba1523ba359a4b0b3e4e4296866d1e668321827b5513260cb642c5146d510111ac53567a244a4ccc46c864acd2ce3403495d6ad5518d09731470f8d5a59a28cac8468f3bd1b8b4d74a928b36661a46aad47907fa9951b3ae6466bacd96d84275aa6685ad9ca3b5462b365a5cccbd7c18b6966d1e6735)
(k 7 13 0x12d2552167896d1d7a2733512d2db041430151ad5aa2429fc949fd152d1aa9c93914d5095f3f928af5bcb9cee8a5365b010c1a2daa495624ec2f51e59d49284b3a5ebd39dce7e29292ac65b4766858d945ed1c28aa49dc3dabe02a38cdb09633f08d2c6cb2103d91b672c4cd809592776f161a6d9eca59c348a32c4b783a3cb58b19))))
(br 91
(br 103
(k 7 11 0xd50fe426de90b3418a6a96d62122c59088cdbd21669dc908b19e4488f64d96e133b080a6f0d18b593c90916fb4c65621fca9102294b6a2a2c84a759a2c4494eb0d314ad336432d07f58a4a465aa1e4c9a673d86a8424acd624f62430d3144054a4e92acdb289514a4e9334ab35ab11)
(br 153
(k 6 10 0x4b496eed5f25a103bbb7abf21048b149d5e866d4d3596c346289aa7483669210792959a7769cc68c527ad54d8cd5366b97af89aa74be96d96a9ab4b169e4b428e5a3f0cdb0879484a34da066f11)
(k 8 12 0xbd2529d084cf59a6aac42133b4b5696694528dab012d28485b69cee09b69cb7099d87720d7a136c11693ca74418b6a396b144f5629484453a84b549d852a44ee1dc9da2cb657d6341b36021094b4f2a32be15b099b84896c9b9e64e7705b488552bea7d754683628bd2746aac4425aa2365b5a59b010f6244a341909584809078548ceec517a4e8d558851b5416d164b506cd808a31ec12abd489468362e1ede1aa94a7496ac4445aa28d450b279c459b0109b9dc838489ea6b1b0ee4f4a341c26220773ca7453c3da476341a8e5ac5cb95c21258cf414b6951511288a9cb6de5be770166841c240cdcca44b629491419dc9084f712c196e133b1738492f4f637110574ae2247e83518a31218d994071908b5625b4f8794ecb58a7f)))
(br 147
(k 8 14 0xa330a7fa0b36133d12516b6acb6320aed53342c6571fd9b3d03364a579f97f135bfd26d34784ac45e93d4861a484306bd92ac582424518a35642d96252421b7fb495d4783a3a7b2d2322c4a3a8e12bd6aaec2b3211ad596b2af08933479accb61a5acafad72124b670b949676a4e0ca489f92896ae72f478c92517a46ec6496e7350aca8361282acabb6b9ba4b3d27e4949507928cdebbb987b8d85ddfc9da7f25aed9434a7e074cb4df7fb4d1e12c51092133b285aa514a297d496133b1831c52a26a86e0d4674abc5d88d28e9fc19091fd6274cb58a4b42d51aaf12d479655252dde8dc3f8573b892c26ca5955e594aed065a5118351e8a64d8351e4a0ae7751cb1b564b6d27f84ced9b01)
(br 155
(br 136
(k 8 12 0x4ad4501062d67273305ee94b592890e961a19e16aa362d44518c590ccd019693d4353333c242c59999e121a8c3467cf77a3d09b0c2a362852c859f2d1fe24628c53f983485761ab8367892a5ae79bc1fd9b61998c540480874cb58a7f0b4b5726b1b3c25ac59096166ccc8e40466a42c5074cb58a7f16166ccc9085ab559acf3b848706cf3063352d4858a48466a438367d444861b292722d2cd96c04968acb54de28ccdb0cccae8106a99a5ecd6d261462da4668a306aa8f07692be1e5a355593366747)
(k 8 14 0x19a4058a7f2c6cf18a33e7f6696e7611ac52424faec484decf5796916290aed7a2a721968cf033f276b9ec843f8969fd47628a35d99f2509ea42c59d97b291b8cd13a11b3b4b55ac519a163cfced2d629fc9e9255899a3273d49642cf3b89db552101459aa115962af70254d47968c9d8d0151e772504f6d33b629354957b292bc249a8b1b1547089ac9aabb8493d27acf212cd0d9a6e7e26e6684abc4f55160d8a99976bdc093f4cd352be4ccee9bb2947243530a3a3a12176307632ba8e6b7f0427273d9086275e424b4a8b93cbcf6b2a3dae5b0d))
(br 163
(k 8 12 0x1d26a93366c6d0907f2d27307f6299a5b84cec8d87f3a458b3632212cd868336031b0fe33e7a2d30966c349a1fccd162c14fd1b03fb156266c6462a7a1aaa566c34b72d2d24bee62ff69968b106fb3a5e14592d9d2fb9cfe324663651448862a568b3f04da488f41868a74bf6984af419a6acd6d23349e99b9f96831a5f23d9a9eecc4b70ab4d4e3612a61c9117662ad64a0b6b52cf6980ecc8090992814522c3c971a3228f27d6a59d2fb4dce7e0c1a0cbe144fecd99c442c47d2133d5e93d2132f86888ad45a612b10a6cb417e5e5894709c1aec4be3213446e6b2f4f6229d6a909147594f4426224257b2f111cba5a25f7b4fe126f25a8d91b16dc1a7a4f6372dcb8c1cb69e7f6287509221916424e6235469d10930b1945ac427622163192d29da6711968a52c6127f2224ee024651b58a3d9a57)
(k 8 12 0x4065b11189b4c244059a46492c844049b25871494df0962e4c464b1212c5b68608dab111913bd094134dce7ec5928a2a5ac5092dce3254d3f8db360206380b3496a128084de4c0a334dccc73f92b14876f049613010838098d9a0e241c444851ba691944727251094665b01629fc968404db2d5884ee7f251739fa5b01668792ca6aa76cd8889c8628ea2779f569fc9192ac4494da1afb18b127753cfc94fecd84866c645692d4458b6d11a3072d10f560caa54595346511c9c9642cf))))))
(br 116
(k 0 0 0x0)
(br 128
(br 150
(br 102
(br 88
(br 85
(k 6 10 0x8511db28b4d950b435248c879134ea7281248f6b1347942dcc2725488e691524d3a9ca42434c6450d09b29c4444928d42cfc9993913f9c89ec3d21b4d96bf25)
(k 8 13 0x3152524a628c5b49fc67b1ca989daf8c59d9650ab7511ec53a88967c3c43eca5acc58e8c5596224e485ca8a51dc8507f2a6ca7524a5396b294fe14f8714a7f9e8b4a42a5298febe18593c3cf92d218a5b60cb0cf61e5f643650528fc75c299192c46762428b1fc9eaa48487f5167a0f2a524ea32996c424f9209728567a348c854e4aa2c9e76127a995d49678b5a244fc89b4d9431d0f9391a445213fa942d29ca0682226e24e44091b69b2c96bea10e21cc7718bad65c9a10ac724b219f86284b429e48ccfcb0aca5c490d964a1693cd958b5f2890f2bf812333f165445192435fc3a6e1b18a13738887022428b9f8fe765b4c39342cb438ee0c8ccec43d21b2d7c28ea1e0ebaa088ed0ecb0907f60d3bb690fa19974847ca7311afcf43e50a18a853c8772151e32f1d585759fdc4ea97))
(br 132
(k 7 9 0x10339938b7c3d69a1d4cbaa4b4710fba8a4add2742855c9d2a27667a8d6913db298b0f468628a716f40da6870f1736794229ccf879572752d043a8a39d5062e627ceb8333d1a18e7527ca18cb9d6e2b74b943093a145bb4a43734fd571d)
(br 66
(k 8 16 0x8d2221279fe14ad8eaac27c4f94d1a0b238a74ad19b88a3a3886b4fc8256e2c388974694d568123a316b8ade220e2a5508a6925a0c3c27c8e1356e46c442d96a234c59fc750279018eff715b83daa25bc8433ca3d7e830d52a24a98a99853175b0f4851a29b3309f40c3e8213e2e785559a4468591a5568116e898ed2450850dcc5593f9b888ab2eac2da455d142d8695ba263b190ea12ab5285024681a622830d21fd02970bab2a356e2dcb28869027f2de83111733f93317490d956f1d11d50450a668ee45252e9415a91120569486ca8d55ae4f9)
(br 99
(k 7 13 0xcf0cf509576b3422eb65a69e46785baac4ab3cf30f05a92e77448832be3aa5d6e112832d59e2a454cfd571d29a2544652a8304fcf234a5481288ea975b83494d878b9418409ed6a9507f2a502a16789ca544aa841b834a54d6a955c443d8879dc5c4f66796d6a116b71fc3faa5561c4a0a22909fd42a5)
(br 176
(k 8 14 0x1392241a67a4850fb8aa490a1e2a227e32512a281172a4e945ccb950d5f87860f3f5f17351908510d695d12698c94c67c2a26953c870e0d2a7b3e2d1b4d16f2dd022be7bccc5383db3e4eb58d867c9c929e44f9568f2ce3567f146cf9391e8118bb49253c840add275488da9c40adc234cf40c9d12a587d045a9560ee93a6e515051a534ab40899d7c678cf0a546d36e62f39faf84aadd57673065a54d999838ccdc6781a706cf9babe2d557272982a2a7a6d9caf95727c594346460e3337286558a2e4d6b27b8c7454726a6a4a9f8a51255296a79b48952048d11a102a52d95619f37de8dc4a9415364a86aca6b2d2578cf5aced525949f840a559eb50951d573be8952d5255353f3ca7d7311)
(k 7 10 0x1678daa28c843ec7ad121a8abf532984fc8428d1319c5a3424aaba8951081a6eb51a0b9c9d444cf5b4d4f84ace49c8a3495729f152a5a9c44359678d82569a89095a6ae4a60c534d34c1a9a9f2949faaf16514075cbadd2f85b8c74f9))))))
(br 98
(br 123
(k 3 5 0x10a4b99e9912eb1)
(br 144
(k 7 11 0x9727c30d5217fd0ced792e51a0d0c94858c9e426f476783ccfebe28ea99e6768d03ad1ee24febe16e799da5d636505d50a8325d3e30c9f52852a04992325cd94057a2c6502515325ca7d1b4d109588995b82a5093aac6ca29b47132a6e5d3e2c4544a2d29e46196e9929a305329f1825c9793cd951a2d2c333c0af512d9713ba656b1d)
(br 88
(k 7 12 0x1e4b8a5c4ec9946d9c43cf21ad1a475114be0c1e6e225c28f5d24b53849d44b9353ccef07bd26e0d78393839e0d2e9f19e8ca1204dd0d5328898946be67c3cf24251909b849d4b4b0243e635f4b9095053111e23e1e7927e9d87924b0967a36ce11f692d254cc0a3e1e7909b848f22e50a28b0916ea2c65468d27e43cc0a7e3f9d9190f29f9879dc24a22a519193a1a7f093aa5f0765)
(k 8 13 0x535651e44c9655356354c58cd62dc9cc73790d103653cc3c27d723a8c327d02971534f8c333d0243d32b50b733eca5153f1734d4f9653c82a54b6524e49c5b37a7e1e0c15cd942bcb960a7d1a13b93ae498b0c26b3c398c3268372e4b6995ad9c4453e52887a229fa69521e497434b514d30a129f4c83c9a4c4a945294d0eaa6a0c3aad53eb911a534536328324e1ad6e8d4f8938dc775aa66ce16a8ea7ca50b53a94aa908d5b84266a8d8696a2a7090b6d4cae94613970e646a3284e141aa7e1870b1d1064690b4d4fa6706a3))))
(k 8 11 0xb515190b3c26446956a9a09470b5a6ca49fe837303fe5d7fb9a9a64e8eab8d8b153642e514d889f23a9190a2a6c44569d53e5349f4356e16ea10791cd36b54c829a8d61ab429d3e09b5f1729f264f6b5b39453e457c7527d1a57c85558a39575f5456b1d9099112a4f8755c722970d21cc7d42aac1a531afa761d442c64f223a42abe472be774686926b091353adc4349658e8693a88ee053f1fd7d3b4b9250e24751a752d29383fda5273a9a411cc739823c9cd28555ab562c1)))
(br 135
(br 136
(br 146
(k 7 11 0xb114a2bb3d2e8f2b505b9038d12f31d8db8da6a24f41e6b61733dc2d456ad513a15323452d9e9aa32b72fa8b14ac933b48c6a349da8a9ac11594a50225c8d5894111a55ad5722bf332bf3d2eab4d0454aba252810b2a9c6d353a13799d35826345c64e5a6bf332b6afcf456ec629eea29d5b45d5fb4d04466c6c091906e35aa6d2aed34f2cd)
(k 8 12 0x18f75119141b687db8adeea0b95ba331b0c0a3556604635bb070a8518e15663039ba9e46387942e5d6e29c6391aab2debe50463ce4428559867963dd632950f245ca75b51a14c272b4db4b24aa056e4e45954a9427d3a1866d8d94130cb4b3e4deea9f4b8b90c25c9838d09d408c167e936946b145a95f9c82c6b656cf3395b88b8aca156e7ca7438ad6a212e574f26cd7325eb2e06375b0e620c4288523e3e3626e7310b653cd8ca086aae4f2295522cbd31ab9f059216378546db4589395d4b1aea972c75d3c8c8d8c7c93446e7d3b5f66cf42bb3dc9951608793041737da9ce49cd740b546ae70a7cd45aa27454d4dbab04c288da6d458b35))
(br 80
(k 8 13 0x4c87915a97ca48d929210a696e8d3e702236cb2f86b048b8a2a74c15b890a0cc30735b86c9384e99e4f5b9ef2e242852d54a4d49a886dd69ac127a0b74ecf6b29a959035d656e9da6d448695f9e8b7a6c84f21749522e5b8692149aad44ab072e4d0c79c90a5aa943585d45535ce62e4641ac836390ab73a89e8ad9ace49ec859e79b289a9e43ca949ed7e76d527294850ed2794268210a94a341e64eb11592363cd972ed52be42569a183d9e4b2c264ea59e9590d524eb12acf21c457d0263ce509528addb55f94d94466b22e2b1a1e064a134558ab40ca494b0431e522528546959a19298cc6e8a295654dc52836c6d1aa7046d1aa7afa86355298c82be6d8da3446d1aa925319dc9648c82ae3646f023729440ca51a851aa24a8154b1e9acd)
(br 157
(br 106
(k 8 13 0x2e4c114fb7242c527290a64b9a869392fb699d25497db79a4bd8a12b594bca8a6e5864f214cd144c899256b33515b5a6be2a29d4ccf44c95f22e5389643a89216084c9eceeb508ba34860f44ca34d61321a66f830d22da9c2f899349acc62c64f55b8b862d6c316fea79b92d1e01badac4ad9ada29715dc98bfa8769af95b1dd594c9392149ea6e772bb939a9614d48cedc5466e9908cd465e30eb790b169a79)
(k 8 11 0xc12525f56358929252a6ab6424dca706b46adc29c1cca335add1a6926e779784ea137d0d7630b73491a792128c96150efab19ab14594b5b08d1428afa14b59481b6861e6be58c8bd0c469493cc9d0b6558909143cea140f25b2ad84ad528b11435892cd3a868caac23349588692c68546850ec74955a745596e23562c1a288f0a1a56ca31bad33d8a79020683694e4f2a52c62ac5058a6b07916e4b629dc13e436096f1a2dcc1b09191826d1822cd244f96ec542a369acd))
(br 164
(k 8 14 0x97a4233d1758d94b1ca44c94d348a50e64fa65461e460867d4e12ad589535444c5336f97cd450433cc679071b0a728d28231a3d55884ce493dd4f2425390aba0acb61469a54a12244a945296502b55763b2dfca0dd64e7907cd872ac28b11c4d1b2a350a1e48d28222f1b4686327cf2a516e7c82a63785468790f3292c2c6a5e635a5cfa358a5d4a9e7ca0ef4468f29f0a746c854a690a516e55a06828c818d1552ab7316828116ea53c834e14c296435860a7c96c546a169a1a51b1627cda42c6b3191393071ab08acc5c60ca4ee0c14fd648d9836542a368acd)
(br 98
(k 7 10 0x204949a48489b9086b66a344266a1a5450f2ba86397d0652252c1b341e69a94cbd2146adc97a82515414d6324d61256ca0d9c59d5ba2e0e529f0469834d8ca12d52d246493da6862d2cda09419a8bf95a6f25284a368ab1)
(k 8 14 0x679e41628d055c4909b9cf54a4855b2506b5b99e6848312941abeb727a90b3d1a28a84cbc8491b2152c3414d55962ad928f915636a428d86b042a9691568233cb118214b171c4f369283093e68613d84a94848f2b13e64e08357e52426d2510835d6522ba40ca636436134115f9e89eda54a21b090a540da6822130d53486cf652795b8a1969a0c943ccf44f612710b1848a6db458ebf3d949051acd2129a8f94264e8c935212b74b96a2125059a952d2ac9f4f25053d2828c85bc25414652e334f2212cf46e848c8b7505194b96a3e5193cdd48224e89282334c13451b0929b193689e8cd294f244da4f9466be1e4a50b74652a52a2506d5))))))
(br 140
(br 142
(br 159
(k 8 13 0x2a491c6a8acd25e0f29d4252f5b8a6a0d9ac51595ad2f8496f66b542dc4b8f246b358a5cc5ee87594bc4bf32544cd23e0daa7706168ab74ded618aa7a18c52f62c516a8b549393751ed62ae9acdc18c2b345bb14b9973418b6b2b834bb565e852d6d98a6b04c510ab8947a6b36e62b2c51093a87b46b359e25d272a266d2416ece59d469799b736aabc5752f5a87d2544a96325156b56082a563692ce60d4697d458a56440da4acb0420d46255825cc31a056b516a85591b7b17b558b55c8ab48a14566f618a9124a6db4ac4122832acb52ce60ebf25ae89d0c19b64a5aa34169a69664a3068d62a44534ab538ab35a16e665d83156a74be3467867a0c975b9621225891c5ed2aa955b1d9b11)
(k 8 11 0xa2adca3a8ab1066d8e6e45cb4983b1cded6a180c6d5c1da65e2a25bb1458ab25a65ed518a25cb16ab34d258d69314354b1c2b342c706468cd55b050b492f6a1986514b88cd8bda5aa1124191acd67abc332b112ab5608b72c58a3540f28560ac4848c0a158359156654f257d6347b340ab42b07427cd0e921aa6d1a25698a912865ce8eb51aa61993b58d5ba86a98c244d6c3b3a545cdaaa315fc78a3a7cc30c6cfb9b355e2ba1ab93a8985079b9b3d9b4102156266e0ebe28c35b3559b1d24b9962574b9d46b264d5d33a0e58b6966d1e2327))
(br 146
(br 136
(k 7 14 0xacb1a9d11ecd0cf86d3170769acceca88c314e67dcd9b410c9b36a2336bb4708d6095113e9d5358a6a8cdd7c18f55a9d5bb18979ab51c1a5cafaea2ebad332b89522a48629c9bd6cf38db095f30631f5b71a886b71b4127e9b73085156c7a8d1cc58ab469734f95f58d759b3f)
(br 157
(br 98
(k 6 9 0x514d50acacb693cac415b67a2833cd68d19eb166cfc0cd23d6565588acb5466ac52e1cd6518268b553546c2461d3e5b8ad15a79588c695a8d187a69e5ab21)
(br 106
(k 8 12 0x1219b9e428e1251e429728461e425367e334b0ab28d8496c3b9454845a6b22251b099b851516694b8909e4a6cfcb7b712e1d44ba376e0cdc391c226133708e425219b9e46888d2b93619390d1c4e572485a3cd25a5cd261d372d484a5ccd97b9b95bc3a3450cc14f96a4dd1749d1a4fca3c252f8b16a3c8cd4e52129b3f46edcb66d2d2505699f8a1d9ccd9c8c6d6d3f27f7390d7cc994d51f6629aa3ecd932383b9e415cf249d764be7e8d0794091ee62d32719b392b6a393fb9c86be5a5452d23cc245176633f5bb9c866e16984cbc2891acd06bb9c852eaf)
(k 7 11 0x2c6424d612690399e53eaf0734f8ab468908da7758b044bd216888d16c46a7d82b5156678a9635695145cd6359f1ab489fcbe434d2c22bed6a5f739f9734fe8a57ccfac7619cd051a27256d63a2d040b6d184d64161c6a8b3fa0884b46b2949b4282915a67e2a4d19c95990d7d62cd)))
(k 8 12 0x58c8446962c10c155ad44b8813c9094851a2b53e57562c512f948acc851a26fad06d55a144f8a75589f2c90b4d2e29fac411b47a28592367f8166890ab490d341ee9a9381f4d63ad36437319a537066dc27c56832a290d7c6629b2118d418c6d46bf673dcfdaaa11733d8753e45694728c60a558a66a34c63442356ac50159ed1acd6789ca4e7914690b1e053d1d4666cfcb38ae79b99ec668a79788333c41a9ece5eca35652f486ca24f592bf2114e9bcbc2ec4a91b272386b33cee1728d53d9ee6636a84d5293aab414d3ca35222427940b142b2b50adbd947b9c84f2d50432e74733d1a6ab3586af)))
(br 154
(k 6 10 0x2c55b750ee2c50b6317557d745d53b3987d236ca2cb931464bdd68ad518259549444444de5953bc6d9cb1ade2873bb3a8c2b4524fa56e843698f5b3cac42b7494c949a6cbdab39)
(br 162
(br 102
(k 7 11 0x534428592169a165aa58dac162cfa084f8833db569b3f19d46e042ce67c6e5216c3554e93a0c4f98697c7851c634f9874d05929b3f50b56e6af005691e7e8555ac44859ed5ac85d706162b7b5cfe5349057a85aa7c9593e6c22156130f67a697311f610b9a36824dd736adae4e59d4115ad55cc5386da0836d1e52ab0b9ac68da09ab610559854be84c1d8d1b4d9f8a6ab6b1d04c388f4bb56733b)
(k 8 13 0xaf60a344685f4b68d9da64213652cacf2c2a6a7d1a5485bd645a8426b34946ced32a311a9d830f474f9732a3872bd67b2a768da6c84a48855697d02ca456e10948ade76772829493b39a151ab124e0b62764ce341be9ac157a342349d216d613b4d4ee7ea1b38cf49c579494ef1a0dea1276a6abd828dac836cec20ed616c979d89fc26b3490b525e7621359a4a645a867ad485b2884d6692184ad274972d676812ca16b39b58a6a769d276b59fa854622f491a29fcec4ea856251d3b29213260d845ccbf6b9d91b15e28e5b4dccfb27739ddaefa8d16b9d830f5b57ceeca59436d245a92e4ded73bacab4c39af14387b3856c2154f6746e1e7631c46a9cbb046a14af68d1c468a32d68da8853e34cad1ec33fb9d3642d5))
(br 106
(k 8 12 0x17312a6392fb4b0442973524b38c1a49b71a0f74963b345b6e628e761e44697295608a331c63d445098e15e9f12a8d36e349d8a1b889f0f689a4da59b3f31ab18952c64d94279b28c72eb632b631d9ab28cd11a4e86b669a52b83a486d2cec196c30f834da5e77390cbacf959f9875ee8e06b264fa790ae0fb69cacfd422e410262a15721e4a1214fb95b28a39acb4aea51ef63343150b95c38b4e54bdd667f83169d497bac8508a1429f4cdcadce922b6b708546a9c6691c15e7e61cc15445b94e51caf3f46811c5739a7eadadd473cdcc9f95b27f611a395a38b9a8eada6cb296545ab685c3a5e7721)
(k 7 13 0x27e51c5bd04a892fc6a34a3a5e7cc8414eab2de82282ab27d1b3fc2a1427650c841573b90d849c9122a29ca7e699d85b578538b5438d2a25ae7216d5e27e5950e551a31c63e15512837532a638c7ae863d06eb3f0b1adc28aacc363ce6229502da36f60c34bf1a8da489f25cc6a362220c8d0978881cd238d5a51ab71114b96922257e34a49ad1a9f9f8b91822472b4909fa7ee697cee42c5))))))
(br 155
(br 80
(k 8 12 0x2c6ca151b9d061ae503a91aad928997292129a8d2645ca5f1186b042a3499e84ecf44dd9672146564f249f2260dce1a2b27930492da44a9465650d13b3d998acc345acf67f512b2468c89e53626c4eade7b39888c6a34acab4589361649b165678a59de351a1bcb556d14b8b1254479ac8796544fea22eb51b4ae4938b5c9d9f59b2c3415a8b0afaddae4ea88b9b3e2e7959f96ca4975b2a2d33afcf642d512986a222ca12535112c442a7a2161a3546a964852c623331562051a86cfc2d69cabd3f9e852abcc14fe4b21af86ac8454a7f1106e52852cf49fc9622590cba04a53f849623592424467eb946a144368309a896b19e58d64b296b9dcf45954b25092d95aa42c344285ccfc790a27792c441ef7333d3ba0c264ecd)
(br 90
(k 8 13 0x18219ec52e227b367f1d19a474f2475824f4b5c767f2103159b5104cd45ab3d1aa355832590ceca893d9984fe528d2941e493cf5aa26e820f35b9adce1a2b2c55a427d8b81169a096526619a89b4dce8b27067b364e33d8a0dc6793c4b429334dcfe3a1ab512664b1aa3551a3564e6296c305aa3567a8e84edaa8da891d2b28edcc8e91dafd9428c2796dab3b938b4c758b610c54f99e49daa1aa8d314f6851a24a58a264a31e5aa9b90abc304a31725490acda8866da4afd663a584afd6451ab20f2ab66d464a15bbad7c54ab2564b96ad467a0d140987252eab4c74ac8c360a54544a8ae44e91a816aa8c29c8d3c83cd04579693cc96c2205692b2b942b364e19a436a233cab264277331a0b941d8d9a2ea8519a51e361a0cdc6d663a811598e9aa51a5e7e30ca895254451e34de4dc367311)
(br 85
(br 136
(k 8 12 0xa59cb4499a1ac11624a8afaf628e354a282b714e8d1b457d833599e2a4db7b05b86e81528b74297b306792bf6392da67e23a592b62d2acdcc3a851251b82ea85a0e9d6f7b0fe29b2560961294b1c942d375cb941b1a147e534534a952a4b8d23aa09590f6b93f91d505a954dd6e75f0864282ca9430eea236c2952825b8ac9f38546a169a2c295186a5282859e84f9867930610285aca364b519981e50b51052e342bf7353dd68261442a94c29855954b69a4c746883488b2da04596a2a0dccbe06b2f8cf2dc9e2944eb44ff73b1856667510855c951506f38d04d4fcd66194a2050b693cc964ecd)
(k 7 11 0x11d909212e727569cac127e0b9a08a27f236a223a90cfd6e4842e51a2e45ae7e69b48f31d93b3427f21529356091d11da08a946a548484f6c28d90a959a305ca08b569cac10b749e3a2dcf226684adc5fe3b27a088e9646163a350e3388b120cf51acd42d2442490a95a257d82052d064e92c2484aa230b49a295f92c859b3b))
(br 136
(k 7 11 0x3146ad44538b135b04948a6eb6d21b435deca3cd88d10ab710a1d4d6b1c1b34314282899eb56a2172511aa790d55464a8ed64b1608b118a9f13e56d5f5b9ac5896f8316e4f85b93f512dd4c6a98ac1b0c4f525a89522146b035a16bf172c635dfd6e0db5b0a3716292d9b330c34a8afa567a2561a58cafccc57cde2e4c14dc35ab39)
(k 8 12 0x1596a85bb363b3f1839f8d517294b14a9b2aa2adf0e4fc94ee494a34436a369bdc845649495f6acf4e59094528a4ceea544afce67ad529a356a2afb362e3353558c2bac1bdc84c1cfe3b490c133535028e0e52318cd505022544b46b153e0f3731213c9acb9cbc4c8cdb491d13662c84a26444d9bc9aa7cf38313ebd81d64383b292c484f22428d2669b4aa5e58c90a67733598daa08d4d4f24ab54484f22427925b149092145917484226435f469215488162b3586af1aa4d545bfa520aead2b1629696ae249eb3e316c735928334596fe336c28da8b545cd93acb14116c9842a9f0e22c4ce4ec3516acf4304afb34468f2c55898957c26e8f7b6ac96433b)))))
(br 80
(k 8 14 0x7fb98c6969b6dcd1a14b739e84fee69b86b94a69118690a565395141b8f3172b29cc453a0b99e97486925436b245d1b2e3279e9e49aa1a51c4bccd36a35ab5457d3f888cfa4b5f546367b8b957c53aac14d16234f6cf10311938529fc1ed9e558d5292a58ba232711b5ae7a24aa4a8b1b94855975728d42824f253c97594a04a4a9404735aad025294da4943186295572706b40aa6cb1b14ab2c34434d23c82969b393f83f95679938c32ad531163975149bac9c616732524f452be2d9433884912536ce51b1b0c6b0b2792c4562162292854684a9cb510b996e76558cf2acbf2752cf44089c9c40abb99c6d34352c3612cd)
(br 90
(k 8 12 0x2b24f6d27901e6bb3d6a84698b2924ab966c6c6364a5467a0db259ccec65d9a25c66d7c6ae1d4e7b8cd12f9fd1cf7b98953344fd9a9759c5384708f636793f19b69afc9c3344714ea3a384ddd4a890b679f9712541725b6aa8c224b9b090acd93dce3a51c418b896ee6cf2a219b5fba99f65c77b9ccc61daa2359b398b8cf3555b4bc5cdab3d1029522e93857f7727b085c98c7b42b3636af2ba8d9399789ccd5271724344dd7d27acaaccf3c81048112a5130ccfa8ae42563abaa658a46c9dcbc49c9b4492f5ca8c4f55929959ad93b979e5aa2724fd1a31c31d2a81a8881344952eabcad325939e467933a88a72ac4f4455390b51468a3903259396133d8ab913f2193f23692c9ec20dcb963aa59b11)
(k 8 13 0x46c458f2ac9255c85bcfe1a15a6d0cf8b81ca456e6351b291024951a234da50c20adc1b64a8dbdae6360db0d1722e61b6984b342374d474ba917a6a3a4251db7a959a7285d54d8b893cf4468b7235034d8d99523684e163acd42d245bcb124a218b633d6233d0b2710a596d2a492736c259b3b09eaa44353997a943a886a732f52a75a2234a92e6a3b44122589a6d25c94754cfc6382e4a9c2c7499cf6ea7524e0ba92c9c862f73f28e5bcccc8b0a2a56992c9ec22a4711458ea511dbd9274f6665eeba2a27107e0373c9ad02b70d6a963a544090d388f24fc488744fd1b48a5416e95409e6b25b463922b74fd270815ba7b33a48bdadc1b54e5bcfc11b852ea1b3330a29e4b275ca159b11)))))))
(br 114
(k 7 12 0x9fac4c50b78b448a151a15942d342367f295b85151b2958b440cf50d05a22f490cb45598a336a168d064b1b12729323718908aba49355ecdca9a6e4867f231f21c4a95c8ab98cb5af1d081ca54a50ccf0d167c0c305525c8b9152c181aac5599e428b0a72cf5280bf5b29da30305f68983734ca86820c155c0c558b44859e06d47c0d569b1216783faa4b2c8418351b2ca556859b9412e65b0d)
(br 124
(br 106
(br 90
(k 6 11 0x4de5b1924f0d4bc9691a4ed2d5489294f2d8683dd9424a42e1cb69bceca0c0c258ea545312a91b2d8ca8c5152524e4b89dd443ed970f4d0a3ae537378af2cb7542cb63321)
(k 8 13 0x15186c9c388a9155472d17a51e5b2109bd154628a952a2a39389b9ac3cd1c1d71a5154da8c0c5871a31a5fa2a9b3b9089d2b45496d3302d9cd824455999a548688bcce8257e233d12a216322561a4346f0953c90d5496e82135afa54296beb72f622a313d5b85e622b9a88a6d9c428b9c6d1e33219685268a95084a568b2d2332191a3456a6621223633454cc44666435231d4b7754a8a8c4523266549732d9e94627cb0a12a92dc4eede2341f70f4d31a42cb68f1990a5c256721ac1367207342d665a79b484466f3911a2e50d0b319c68612766a1aeb70ba1d6cab942cb5464f5754dc57e7a4f61a16e216bf3d8bcb66609551842cb67b1701bdad554ac668a16f2d2c24f56f032aa4ecb3aab2d30937bc842e5c79b2c6642a1))
(br 94
(k 8 12 0x14714e495338b9fc45caa40d21a3a34546228b9394442670f215089cd7cb592893a42c111a5664eb58ecdc07fafa86a19e8b7ade432302d853afd1ea2a29695164a28ab12a2a2d9c2564a306d2476a256d372ae8b599384595cc397b9babe431909eb5cf26081ae8d4ab043f8955a9a15453d469e445c3fb5c5ac9d2a1e67a0ae38d441462de1e8f1990f3cde185212e42556a0fe954ea84464ea28c8b4a9751424aedd6a2327529424a55ae5444ac9d19619e48c96a908a99fcb70919bdae5ba352ac1c68c12349085b986894aaac13a712de66908635a8712b51a16b5928c57c86327942823aac2ca929e55671047b428527556484a33cc644769e44855a1499a75ae0ee7d11e1f856c9495379cc39a9e5f60a35632d)
(k 7 11 0x58cb4ab04cdae974ec743d91d1193790b2d9092d11996c8586b510956840d3b4516291c263a4e53d4be1a4749ca7c81aad2f5ab44099a14c6b7266b14b9561094cd219693548c1163f46cb52eb110942846cde064854940e3a2c44dd2f2196aad5a595194b52f8689b9dd210b29515a489422852a4b642c3092a3a96d64f240d1d2332d90aad6ac1)))
(br 104
(br 134
(br 102
(k 8 12 0x9b96a50a940d6694ba06b710f3f8196caaaa5d6ebd1114288ca0c3aa5d5e5295948d0f1355087f43d2f2921f335e89a9e488aa45ec244257a8883fa46c781ca48197a5945287e50d066a20650d058f3355a744a457653034450626e8c919acc453e1613a9238ec0c8c919cd83cad6b311558552dc16f5d919035a87f50dbcaea8f4352884ab243cacd6f3e552426b10f9a81a9d4fe9726e87ccc428d64bc4488534d65434bca49b9118cd1d7aa71224452e05187ca4972324b8752056aaf027e8594cdd6a8cc453e10981c8d4ac5)
(br 144
(br 103
(k 8 14 0xa741d1ccb88322d6f23127a9c3c528a5578b70b7a9a3a510791ad4e13793d4c5694e8dadd657b8123231c45adc294bbc495a8d09ba36526a9514254b0f4293718d3cc645285b0f28b53c3d7a3546aa1420e6e3f0ca2de83528ac92c836ae34528429d5ab3104294a6ae4e829bd1c2a64a2a4792f93f2bc6a9e506ad50d946a83f06954d1e6e558af13d549e56b1114148e9e48ede08bbf9d4a8aeb0fcb95b1170f10a1168542482504f36f10b5f5b91927b0f165ac9aa4f541b790fba9e416b57d6f41c8ccb941afc3d0a15d3aa34d53c9310a09acebcb54d4509638546d7410c7a6c668f03)
(k 8 13 0x59445a2215457d76caa50aad1e6e51cb509bd1cfaa5818624aa2a6baa5b293c818b72f6ca6b156294d5639754a494c8d1914aa128e266a22667a40d6594a350a2ac2ac6927e222ae068d24e8c90922c42a1251474afa468cd96de4dcabacaf4f210b6544451eb3032deac8216df3d91af4c3a4607e4b9092e51a85286ca88b54d6a722224484982a11299bc451a27c751734d1738cabc3ac45aa21e5ce6f511592d66e56c67eb75387c9c4688d9b94d939370c6424adcfed773a39270d542d36a3195eaec565414f92914494d648490994a7d1a29c9b6a8b5888a2a349b5bc23446a46468cd648c9374db544251a87a960612e2d6b2752940ea974de4629a758cb555e23c6510356c9679151538915b8b716e91468a715b4194e6b4bc8c849094a6de6ac3c4b96e47841d666e53c657ac5))
(br 151
(k 8 11 0x15687a945a441c3e13350848ab2e52f97c8d0c08bb4c4632079b2c661214355d0537819390a140e1e6b0855b884e468621f099a9e67aa726e142915390f21e53c244dca78cabc4656a4f673116a8d727287cd4538b4c268f195eaec91825d4f5b8c814eaf2f6cb2314e3555e1228d0a735da57b198482d34f51613238184d56e6adc503212bd87b142b70f426ca5a55d4e62228e63aac424feb781969574286d2316333f0c1b493d40ebb0f081cdd0f5295b5a4b7aace4ba2cb694e454c0c2bb11bac6481c3cd729)
(br 158
(k 8 12 0x50a8646a9c22503879562ac3d312aca34a1a8a745460606ad46070f4685454b03558911d4d508d9a9ab5150aa481854da4206ad2fa6d4211a6ac0cbd87ce4558264a94eaae6618aa2d442172e6b8b7d44a953c0e4615284a3453867d949a9ab7317c426caa7bf85bc5d2719e4e9346aaa29397c356caa7ada84639435385151a850a8aa51ac767867aa5ab03879acc48adaf6725762216b5d54419e55b1cd745d6b33a08216d219f5f63d4435572c8cfe46131b4aa41a4eb090cfbf9326aa84a0863b3dab030974c6a209f54d06ad034a0eca62953baa16122b755262b535672bd8788e9174fabc4b897212adacaf4629aa354a12f6a215abaaf613735942dd0a2a2bd4e8d54258b034466e79)
(k 8 12 0x444bd2bc212752d5570313a2b7115a88cabc51d6b116a89ac2415f279ba1f3924e84d1c244b59ba461553187d457abb15e8188c9d61246484c0d6e12213792a46464dd438cc257ac51365798a4283147581b1c428bd9ac3ea231f3f057b5633272870f24e87d743554257887a14258354be093ab1e07515489bc7454e1e43eeb358486aa84446b73708d3557a18f5b81c3e7240d1729c2864e9fa1e26f3f22327b493743c3da86735b1199391108f039fd1c106a12755e274a75ed456acf)))))
(br 136
(br 135
(k 8 13 0x4844eb3c8c92f4851a273192dd9e4858b5b1092e32f326b4b358a2f464e9ecd948b4ce453f2619763ec74954ed2cd99cd419b355072627453ca2cdb49216785a66f4f52652574b6d3c5eda454ac4306cdda6a613a60da55253c2769f69acb36664cc8b97a17b9fb69712f64e12ecd484e393c90e0e9e4bcb1486ab37097ab2a9336d233e434130e2a484a4266d664e17562b362f49adc9454a1257e424cc5bd8c63d9f5e2a435445d7653c6ea77504b97f8db36a733135314a719aab4b8cd4263763041c96ce053b36c7975b82955325152d5b687d354594b541a66a99ad77265744d6bb670b517a6aa76ba9cd7e623342159a6a9e459612258335094bd8f06c5181908b5266d55490907d84c858b89092a357a2a445d1a9d668669098ba358a11b396adb4486ea2d44bb542a4796aa2c6a94e9d9cd7eb73d)
(br 140
(k 7 10 0x2ab276a8b4dcd1b4fe8ebb0aea756a6ab3c193b4d1e6a1295cc94aec767e9ccbc0c79fd1e3a0d325575520bd1b6b6d59cac493a7ea6a6a13f92ab2ab2b29f2f69fa36c524a9aac68e5754d09f15658aa64b3f13e31cb59ac6e52cd)
(br 155
(k 8 12 0x2ea528acc84acc264a07f58c266abd2722c6d24942e73fafcf642d50fe5649aa949f5388d1690ff5f49eb32524f3558b3415321054b3e431d52821325aca9c1ccf29d2aa9287f9aac57a15207e374693f3324e267252c92584a6a7f0ea57d2745ca99296949e6ab10ea92a6a4fcafccf36535652664ce8f25aca9d9aab23a92a5e476425355919eb92a46785d98b25ad94d998a6e61332aa2c33392c9eb27927ecd4095f3349e8c1c9ad321a3ad46a884c746a88485cfb3d6281af6d46d64999399ea74f22d24f6727f2ca2ae4a42ccc125b6d651a13fcda34b4cd424a8dafd6556a727e8483ac853305b46c253ec566884b14b6a7e62c74253698483157b7590c949c8336d33584c5c1d58a24b2166aa49c89ad1e12474bd90b556297)
(k 8 11 0x15d2eb1b27e9aae5391399acbc949254482eccf6ad7c2be8f275cc845e9276a85664f7313642b5449eb290af449eb2a7a388ec9d35678aecfd214e5359e9e418e99a753d6a89f22eb16684d6675d242153218ea948d8a50ea52b1cb9cd66626b3313d3ad654e4d4652ca4f4a99a9d562cd5593d29c9d93bac8793362e9f27a05b6393346a4f5953aac24f592a5353cb3c56d7667a5e4ccaea3abb33e421e48daa457e668dd75219eb556b41))))
(br 135
(br 94
(k 8 12 0x53b3c8cb144688518a42dd6cb3d10615a8d3559e0d2b2b165e27c6aab35106997b164a10b512a72525e226a6c527250d5d928cf0d27542d9429ccf45834a2d7519e629f543aecd410675428552924bd06859a89f21422eba42a9c1b4a642a764b599e9e42de9e53e6a083b7ad249eb69d2de64565a1925ac897576d22b327ada9e7acd0c1a5d8a22cbfd4429e8a2e731a88a129d9f750a72fade4e4a9dd6a34926e53b166a2ca5f23c471290f2398aeea56cb2d46924a4da8d0a9a8749a88acc9d9e566b67f0a725ce6c59285d727351353f89762da44ba6b7d03491e4e0be753f89729d8a79045cd4aa1565f3fa841464a9c84bc95391f9931cc538bf654293926e1bc9a7356a367ab1)
(k 8 12 0x11ab10cf4bd1a25e4f6428d94892d7425eb653a4b3d58b14a184b8974f92558b166a07146aaa314b119ee44b8f24d9eb342e32f13ab19a8c54844bac68ad50cf4694a13d66c5c9398acf58845d8acd27a6697192ac458d9a1631762cd4d34924245cc725c42a35622fe53ac5299e81a56e7909708534cf6fe16c23cd2790e63ea16eab19a85d6f2a7524baca4085baac6ca5668650d7518a5bca7bae4e6b3d668316428d10a3166a796acec33c5f9e8c72d33d9aa5233cb293d94ac54a29493975293699aac45d5659aca59aa1))
(br 140
(br 88
(k 8 11 0x17b35474ab17a8d0bd92a844957a2f5556a88d29c4b89b46c958b650638fea1ac9390db255e82dcd5aa13b30d644dcae15e4abd0b663b557628b3b0ad9d99a5166e290fea29aaa712e3a89b23497298a749d6735c958b5b28a18e2d2bd97dc416d694857b6513a6683c95cc55ed664a31467b54a2925679570328a1fd4592af63b510a4885629fcc79a9031455ea06ad8e86d17a6394536a5daa2accf06d56cec2e2cd9da14ac856cbf5956a84234e6156a711d163f81b726d091e8a6cc0db59c991c1b7276590af64b47)
(k 8 12 0x7f11ab4aec5754746acac518a0ea1b57ac592b542357a56d8a67cd409d92af4d56299f1d03fcd435c957a17b696a8235471e66a5a435ed2790d7b49693cd664abd11a26a5bb498ed55d83aa3a9f0da63b549ba4a1fc4ba451a092a5d228d28e0d35192da4d6bd62cbc4f91a14715ecb6f0b99d5766781b4529162d64b29652a3595d959629e64a654cf18a970bacecbd5d99e2078d2f58a8d0ea67d5433cacb155a31abb16535b3c819032f4e6c546c95ab211564957a11a8ea7d8acd))
(br 145
(k 8 12 0x17b350c76ad442153918ed59a9655863acf19e15b9bc957a1b49db1daac50756a80d25b46a9d7a29214e5be0eca6315e06b4bb5606750a725cd6bd62cbc0d6975e929aa95918eb683edb6ff2946867df42b59e1655e90ba562a3431446b3ed7556a8bd16e206752f6a2c52925256e9b937b0b3e3b211372dcc74485bd949f0bdc0cda63a354e125b498ea79a83d85b35a3442a5c5ba924b8a4a765b46a7c53aa658494c951aa562b342926940d9a5e82da14819255e8cd40c92af6b673169628cd31676818c55eca46a93a31ca4a765b66892b157b514b89ca4acd05b9a812d8a5b2526d92a143992e428cf2b63a18a5b159949b4b7b1e4b0326a2b4a498a85a2812d4e5b09492d4e08b25a9cd7299b64abd4685386d6b929638ad5bc94334ae05b31d1b5b22f51a4cd542b1)
(k 8 12 0x3544f93d5e9556ab140ff595e95953853e42d528e65eb624a892427315af58a7907f6288eb149aca53e0fe9d092d4535aca9d7acd0d53146ad443f827ed2cd2dcd6764f4d527a94ada316a3258195905bac8ff511692d88bda4ff353157ab119a12ead8fe1635953b344d49aab2a7669a6761691fca794c96062742368e2b5754955b3fac451460cd4909b7b4c96b2a75eaac1e43f8239fcae6256d36ac6b252917294235634507f2dc1165f1cd1a151b491cfeb1acc9456a4a2b5255242d81a984ff7558cd57a13b58d54a512706b515395149d622a6532515b58853a36d233e2c6e77525e2f64fac6eb693fcd59aa1))))))
(br 106
(br 134
(br 103
(br 80
(k 8 12 0x2a487afe1d5525acf42a67a09b8d15987d466a25a794dce45a87b578198a7b58959faa65a2dca915f9ead3913c8a328213747968a337e6cc896a9e834aa5464d48566cdc96334356c8cb4f2b741c44595519b9390555496b510795ad3f34cb6da43c4b6ca2d4a9a8a8eea2e41076d4df562543c0de4d9d4a39865a29c9509b3a9e6a2a9096e341d4de63d44f2b5ac9352c2639a4a0aa249c41d1ec29a9ed9b1910f9381a5024b54896c64a930896aa457d5451e2228f1996cfc28f378895f4665a793a97513154e24a3a5a11ac72de075f49e7a5643c9bc20d33a089b2143c9d45ba0e6f1107720d8e4668f032be53d6f17253dac96564b9554ea234564b942add072da8830d64458b716e7520d0ab92ab190832b54a26d475c90f23287da6b27910a1a51a51cadadc694084deb279a9aa6cb21)
(k 8 13 0x585510f35915146506cd0c791a1e5454643d034b6421c481c2440cb496a545e8c78191751cb6ab35196a8c0a72dd1e5a56c23d1e07218ca64668694a884d466e5b490d6c254d226f215795988eac4aa19210ca5dd442655a6115e3292a75c890940c2ff3790cb45465a8490908563c0c9bcb6427987896c3c48e06a30690bf03518ad2a295acc642eb195785bc8d0f818a39a4a3c0c63a546395fa3c943aa9c2a393ac90a84cde5b214682595b892b31928e0f6c790c0c51825b351e44c456aa90993149092aa9968154b5976a21036996d644ab3440d1e25b8d4a92d4dc84aca8240d16207215280bd6e7b4ac3cf202d916855bc844aad20ef372dca790c6452a2e2956e14b2d53c3d06464954f4368f29ed0456d0a8c8b7818cbadd4732a2eb19accde5b2146888aa53d027cde5a0b693cf488d450b210a747b356ab9))
(br 98
(br 140
(k 8 11 0x1412b24c6ea90aa445e12c109754a9caccdc938b4d3e121474f5665a0a35bb274f14f42d3642b91094b6b20bdb4c265e29ab914d5c94d19e4c5485718541a9d727590d1c5d8692ed8e879370511850625a513cae4173031731154dd546444264c30912a07530a8d060f4f2a9ac84c95ea715f266b337173c68bdb2853eb30314f9bd96ea17a42dce9ab990d4443c4bcc582848264c309ac93f0bdb9963b2c265e5345c9d4a6af429b31608bd0f2b711a3c9d573650d5d46b2a3c0e435b)
(k 8 13 0x7554c44147304932fb48bad4547090ea2bce225eafa06a9426f24455f2644090a468f2bd5cc840b4d7e8210b03acae64203ae5cbd2b33f90ae62228d21243478493118f0905f68eb998a22a30a988a135904b428a32a6233d03acc55214e734c84c97b970563ca0c5aea2081cbd4ca8a66e20f35116bb4879c9e5d7a4b5cc852f2d042a8c10aa35ca5e620c7a883aabd2ea904b72f514b851adc53a34418cbd44969742ae6422552f48457b062257a5d62f651324a898dd42891b835189990d46132302be859ecb4c1988a92a23c9514f6064f5532ff4196ae64226b8301e572a3486a2bd2ea90cb6130f))
(br 93
(k 8 11 0x42490a12831095492160c3c60a1e4c4b920e420a38b9048ba0e1319097da612546425446d24e26613594bc4dc2bd1ee7218cabc90912486a21844c61e28c5f642398cd4497a26124851925e546430f60af4127ad9e53f06351a4351aa93f24e7922f519b9170b9654ea8bcdd520a3c1d44acd1c4aa8e12a51e0ea33f25ea8ce6331111126288d1c5463284818d6a4667eb988e0d464448d30719183549835c57351ac8992e69bc645655235d594c5324dc539d4c98c77128e236fe995cd464226e8b85acc64eb9111c39ae117a8a0c8d4aaa67b2d)
(k 8 12 0x424142cd9f9512261228643192be2164211a54a166e10612f5cd545edaf67218cd9416acd57e322d4a885199b83b4c667e2bf4105ca34afaa50b3790c4460d8e46484a344fceaaf83ac4706a95182e4e254c44b585eda687190549d52f096682650a31ebe8d3061d6bea90aae7d0b1990cb49c83acb62228e41abe0c6b52166f112623060ea69afaa45490b3788dd54610f60ce42a56a1c4a950c459a223411514b89903a9ed0ab90ea6baa6bf2d10225c992a4b28a6b942cde43332724c931654267123345518e4c5a9be9a6bf2d548b54e49198b90d9462c6e571c58992f8a1cbcc50b2d5c896a14b51513a846cb466ad6bea91350b990a166e0859bd455f96a86233d))))
(br 132
(br 107
(k 7 11 0x9fc64234562aa752d9550755491b2d09fd27071925a5c45e922f64a31ca38e879879255249d334752069909fc75458caf52e2f451cb41d4bd2dcfca48ced26d6aa96b96da49a9524d8a19d5712f65a09fd2503c192c0e29f2d82dda4d76b8ca5e8eb125a5e8b5da4de274f62648ea14bda891917c266a26f879492f451cb41bd7a5b61f5b2b60d3492f646524bd8cd451abb)
(br 98
(br 140
(k 8 12 0xa2af52d10f318595732d17a969ae422245e87d4fae48e8995ed442246a60c4cc870f475181f5729f14654982754a87508911e759284792d4e4a9cc0f565968a38eae5629712a27461a8a82277214d52d29c4b64240d2d30a55324bc0da41aaa5b215c8a293b9296596c84a48992ca7581917579593436596a55828d1524c8af15e6b25ab28255d6a2a30a3548a31b5729528a9695321288b92fb652a22b2bad454690c0c5194790cb4c2831722b5524b52a09581c74a492a634bd9294924b6718f2f8e946a25244295f352b31da085cc9453e8eb2cb64217a4b2b49692d14cdc2587d2b6763a97b2516551d4617a4b4bae56279)
(k 7 10 0xa713a112575ee0c11c1ea6f27470b1516b21b65e2f42f6e3a5626435b1114498250c60e7e2e2a35643cb1321c9d1d2f2d053f0e9b946a20f24b079c39cd6256ca9152710e351304bfadeb1ac853a6e5460658457d44c783051a8962bd97c8c60eca53c5566f5b0894e91b51888952e43cac57b0f))
(k 7 10 0xcd24216d9b8714325a5c669554b64217b4f10a8951a0c5e8cdaa89728e3a0ea4f9549b05b4f892af4969549b25a5e8eb1023cae53e351a0b2e44af6b9693523446db51d0df2d4284693729e5e5b04eecb8d46a5b2157aec16cf214e83282a8a359a5958d334b2c94b2cb642cf)))
(br 107
(k 8 12 0xa12a4a09698cc6caf88d2a56a276cd5544bc76333f0b5284e225d3f548bd57d1b2d0b99681d5524b09faa6c29a98d2e153250a331ae56a305350e72d50ccc21e852d51a116cd10ab750835a344b6d625cc69f9d5533d037aa44d947193c81bd5260c3c2f49fd7eb222e9faa67b2d468294f618d46b95aaec4d98e5188ecfc2a5124dcb68e1eca3152891175292a6f8783b9372d137550673f0a9149a886c9625b5515f96cfc7f3b1361ad3b548cd51e327508943c8e25a6da3af52e27a1c4b796a149aa32cd096d1e322156e4d9e542b1)
(k 7 10 0x2a4609535106d5cc84ac86d5c8b4953592aa9fae52f2d03692ec15c8b9106a554c3c334a3a88a39692d0a366d45622db3916a51d1caa955469278ea5b515d8cd1b50f19ab56789289f851cfd07518eaa42764aa743073fa8c752e0b9baa551ac1182878126ca5950a54498d9552b9518494e61b5729758cb58b19))))
(br 134
(br 103
(k 8 14 0xf70f09fa8cc74dd8a16e63cfd37a88c549e1e8ca0c4444d4eb4107553a6f1d8c894a43034456a4d4a504b4784a9ec8b5b89563c0c2428f25813cf69522ceb1155aa488875a09754463a25b41878a723c955a90f04f3a9ec29c1a6bab72585749eb711d16e2f2da9cea8b11729c961114286d10a889fc2f1729cea8f558ab1112e97a31cea9d088cd4855b88cc458e9524210b293489ccd4ea545215e8b518f1988a9d06b91659a87f5e8811dc409ec5e031e823dd1cc34590b1108b61af4153092129489da0909b2cd62e2524ecd66e2bc8493788d964e8125925135848b29fe52811093fa955a14a40c2454d6584c9c5ec6426aa0a33475393726f272b84266b373b9c41154a6389ba94ae7f1118c92910a9aa5b111479aa4f09b294710993d8d336199f0d2c710990ab337109349095290347a091d06a1)
(br 98
(k 7 11 0x57d84854b9d41a632910ee1dcaf418af4442055e8892d2ea925223b038c8a327e91103215114a85127e752232951ae5064252d12220573114badc28885948513a929495115c87517281119489355cc452e22215e2a37196c466ab95aa7c16e8984824b6544c261ea5)
(br 83
(k 8 14 0x40c40e530f2424a572444a935881ca511aea0c819374662223311318910b588ae4ea57414434c957260c0c28f038cc440d303a3a86529f12d2eb035c8c10eab92841fd334f8852850648842ae4eb0394890a46b907160947119a39c4b75cc0e3a2528ca1414469bc85bca471429279a87933f392bea8d66820fb3f18381d1e32910fe5044fe7cd6464510ca4aa6a69a3a84564ea2d4864cc28e1493a327d4b66a14c298b7259a45d42ae622ab30a4e479a096a15d4b61e838483f18d88a5220e134750a94a388cc852e43c94a4287888d1e328312f458750e2553c87125f2123a8f42aac9ca4221622975c83f8a3a7c71428faab2661a4636b863464969760911464979474f91916d848c81f9a49f3fc2484884a0c77109a3a2ea6109a3a0e5e27a550fe1fe07474fcd542bd)
(k 8 12 0xb52840ee3daa56b0312e50d9450923a1a329f09992c304d26b4b87516f91a0e06b716e879525b48342542a5050b04426475150cfe35a97aaa10b3713f23b2a5d6e8caf415741286122729fcdd2d8882a5568109aaf5833913935acfc5c35aa5562ac859b8a95e4508f22853554da65b11999192f45e87f55b043a94a55aa4232a0aa4a181a22c70a7a830f6080d3334badd72850919b98e19192c8ea29ca6640d6587cd45082f6d27f9b9651477f27e2dcc7b7d0c5cb222f4c350c96461076587c26529d))))
(br 107
(k 8 11 0x55d044957aa10b9469424d45a66aa1cb46088d2e64b195e82d9d48caf43697b5a4b68d03686d2d9ecaaa2d1aa155843d1ab70ea4451a0f68d50aac4d54250e5a2861ebd9ea9c81887c957a18325046c3e2211b0f5eae426a7b468554f9254d57aa15395544ca43d9355585d6d3359b8b4a3543175b4cd65a2d72d4d44767f258c891ae445c9fd0d0a1e6eb19246aa9733512327f195e8079bd96e474955c96a2123b6cd55508d8892e545355090326aa191a1f259481eee71711aab0ac95329928a12aea258d5b2ea4fda66b37092a36daa1cb450442a4b65a19492cb6308539acb699ac3e7ab1)
(k 8 12 0x26a7524a3aa7c5c64abd2ea60c8197a2f53f719292d2849aa144fc968eb123a476aa28f1d9283ad3d5b49458941adce66acf04d53f3b4693b5884ee228d96838a944d6769707144851103aea9289a89372dd822072958a3646444594a37111acf16288ca61e17209da2f5b4fa3583352c2146a4d04c1a38691448511a40ca325a8c7415a7f43d1e14742cdd250aa92c5b9d50aa74692d34242825a3ca8d54b73b4bac632c5)))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x20000280008000000000000000000000000000, 0x22840282220020000000000000000000000) :=
  (br 116
(k 0 0 0x0)
(br 110
(br 140
(br 113
(k 8 12 0x1932d5053f147147a2e0d624fc4ff2ea71921ad7b3712dd1d1eb225f167d1621626b12dbad7cbfd452ea3d0cad8c38b155a9ede25b5952e8f3112a33cee19e3b4384aaf4e604b43af42450e4ab3d06344a8a5a2d64ba2af451522cf358951624717a4a9452f4d15899c28aa8e5c6e268910dc4d5e945275a287558c92f425ac92f46e25abd3ca1c65d9277518b5095216a34d0b5419561638951c216cb315e89564cb40f737a38b5b3643a0cab98d154f67)
(br 108
(br 88
(k 7 12 0x14eab0a7558846797a7914ed129662ece2a35f2d7111a23cd94cbaca1dcd7b7d06ea7512e59cee2ad4e2bf111561ad37419f8558d2a70ad55a6da295165988a72ac75a0ad41a288e3575a883b9af410816bd441a375a8d94ea28f4b2df415ac7415f42a4851ab63a1a3650af410abb5c743e14e4db44a0cfca6262a735e47451ae29d3135f2e2df4b14ea3d0cf335)
(br 102
(k 8 12 0x8d11a8b053a358ea30c58e91d4882eb355c8b594546d70d7b7a8f43a082974d28b14b501458b510ea56d4728cd6e29dae6229f141b78a0a876f6384726a8ed0c27e225463b0da3937088a54d14694144419d2257d1a56c76dec73588510a912828e95186c441c8da30268b1e868d53aac63956222a33bb0c50c55c46ba5469a167a0c44a3aa34d0d618e8355a170a15da0dbc538955595351ba8c30a9a8c741c8a96bd068ac9)
(br 81
(br 193
(k 7 11 0x30c2f4c946a9c3aa960c67d28a51618c52c34564b5c1f69a18ad6d353e30a5d6bb1113f35945289112f4fb4d618b594431b6b28e54192a9a5dd5458ed44223513c852d51869ae445512898f0a28b6b07729e1a14531b25ae8b548c333cbd045b0dae5398c14ebdb8a22793ed946bb0e4453a324bd2b853af4aea8ac94689ab5d3e1ae8b27f49514b2862e76d62f56588854b24b9bad463b6f)
(k 8 12 0x6b94f8745e04444faa19e42f70e1e58e6bdbc889315349fc445351186efcbe2fe8335cea17aa7064d84ead745d1c1fe9a186d6d370a574bf85edc6231d27ed6d358a5bc5e9f4888c3ec9e49cac381b2d44318a1b2612156b95ac6b854b254e634583aae43eb0c63b3cf25c55f4dc57d866b172618ab30e224c54564e5c2a4c628a9c152651929563b3ea233c2ba755c89f1ecb9abe631d592d7073cb93a4ec8ed44aa33cf2c7b7dd4516822f47b0dec3d5818a51619dc3189b94586d73f879678b5d34cf1458eaf54e0c6bd0dec30ab638ef9701d4fac33b845aa452f0a18cfac36b9fc3cb3c6294d4ec7e50ca9318324f65f1f59e4c4815ea9eca296a8c745463b6502fa9d9e37e5f55d045d6833bb780cb97ea2ab41b1c4755a17c289fd86d70a59ec7e314c60c92d4f71d0f683678635ea9e8f67))
(br 74
(k 8 12 0x63324ab0c92f54f871828d86e2f4f2222ab68b1c07db2e2cc5a6cdca296d9a935535062a31114e54d361a063a88ea9b62d1c187355443e855b255365cb8c30d6ab9b84fa6ca90d61ac2beb79ad9221c0941445a2ab63886a62c90c59d93f141a8869106ca6364a6c604d163863dbc2cb6f3db2662286c986aad4f7506327e314c69b5397a0825ea2d9e618282d163dbc338d163d1c624a0dbd8e32e5f19cc09a2c7a3a0c504b78a8a376510e042368219e22d1639ac5e963648b2696ea444c936a9d5767)
(k 7 11 0x29b411862828eae4eb7517a2237127f4d4f89f61b14546fe4fd4e26aa8b1c48d7aa7c384d7069f18ac39b8c3b3d6c4f8558eb753163a5068a2f5a710fc0b1c4fb5e6b6f167558b3a9c4dd3e8b0754fa6cb3aac4218a46f0b6f14f870653154f6729a548fb37318832cecf2ceab68d942e481539160854d54e8b5e8a8af4608755ca6c50e9a0a72acd5722142acd57a8b4f89f16a5e9f58679)))))
(br 103
(br 83
(br 81
(k 8 11 0x18136f4f0b1b586298e9e16c6b5ae7fa70b1a1a9e283739fe5ca083d963592e71d24a86d04a22d6831630f0c74b35d9cb5a8669c4b94591e5e9e1226b122c514db6a72a913a0fba7a585d46d2f90ec98798ecf65092d459a21ea5e9c17e1f97968cd0b53cac416eeab0aa6da18c8b0c5649ed3a122244ae1650ec918a9941dbc25a5bb992e4c4c5a588b10db0a1c1e95998dcc971620f27b0d663b38b598d2eda0f63143331d2d3a1226690e0c54899a3f35dac315924c9ed0747)
(br 65
(k 7 10 0xb3c242cf653292362a445bd519889aae448a658a4754d04788a3b65b38a6b14446cf650c71d0475a9ee8e17275122c5122b5ac9e45bd475784710db78ac3cd1ca18fb975a808eb5b7cc42c36f98d1e960d15a4da4883473a551968aaf165624238c63ddbda218d72b5b3a1c64a22564648c548eb51a223672e2a3b022662250cc548dbc2668a6385948d463a0c9244c6224da470c7a8d0c44a224cc3682cd)
(k 8 12 0x28a54cc466c34ac93158a5c4c522434bacc68b231311452edac546ff43acc3c2c68a4b96f0bb31a5d1ca8945a382c593452ea33cb8590b2d17667b05bbaa3a332de36745a398fb298e962a458dd4516b26d87d9c0eb4148848b44069a298c3e97598a1a7b4e86b48b24b54a84c44a9f4f6b516b4fcce45a456250d0d2bb67035e5e861164d0ad238d73f19263b3dbc0f635d041b4fa8bb387522e8632411cf69986d1d9aab)))
(br 65
(k 8 13 0x28c2bc2455e6b0f2b9a88a7e3d6bb2d64cd9a7070ebb59d3dfe9e52ebe2ac2ac8f4b0ab289734f10d345565cd7ea21ecbaa1a87ad84c93ab52b44b57aa314b98a860bea33349a2ea9568aaedec70cd5c8c69b54512a91578953b825ad6bd2be70ed65073663c7b0563de6ede2e74528c0777392a8a91a88575a25c95de1ad4235726888d48e346486aa749568d16caaf438b913ab5336ad0963da8c668899693a13ad1b28cd122d1a8aad8f6711dbf8fe438af238a09518ec348ed0f2226a8ea83432830d15ec5d68b90874bad421d6aa308712c16babaf98c8e1ec318964708e97bfabc4a886a548e2558eabac93108e5a8cd9ecd2c766208eaf1aa3da5d8b7fa585aa5464b34649a223a7925522af1695144aa455e6716b5e83268a5aa7495192a312a5a91d2f68a9157a1c2756a66d5a12c7b51896934d155b1ecf47)
(k 8 13 0xac975566877f30625a28d5343bad7c198b15589ca45475156c59462d2a52ecb5f19a4b4cb8dcd14adbd562ac2a65a4ee137f3563575f19247443811e6ff5106fbf8bf6f51b1c23b8d1a2306d391e7eb10c5a3495549235112a5452365558a92552d25b650a94a89168d44426ca12295a889a2346f3ca8d8e1b54b12a6f43d9c19c2c6d22c68a97459090895ee965f2f63023cd9ebe6f025aa491bfa5d4625b6725b4b109489d498a1a2c4cdcb8890e4b09b6ce3254b2c4aa0e50921a4b6ce6d22d14a586d588b14359b35099d295d4b50d0679fa5b6736a55574704b9c811d326b09679a5858a44de1621635d1892a91b28314f291a884a963974b854a54b116212a6f57d9d1677)))
(br 98
(br 163
(br 77
(k 7 9 0x2a31d354c32a24b53b544f213e6b29e7eb10af6a9864c5111aa3d14e63c35464fcae9e563672b625ab12694912260df448986a33192d306b3d35619f8b52e460b5496ac4f3592225ce9a18e4d18c19d8679bf861d343198e3ca6407b384fd34606fe2313f228f23d0c75ee9b0da889f16a451620cf5d619e4eb4b)
(k 8 14 0x2e4b114516912eb291579acac9860b73f4f84249d17a7c2d95cf60d54b4b83d8fa330893dcdc1aa5cfe1fc969627b0a7904f69d054696bd318b13de1d4e12d88cdd7f2d64b94b59ca58c6ca5fca58622db5d3e25c6187f2353ed711ea423a9f2f5723555233f2d32f45648a725d623d26e2444fac75a18c7b04f275135f2e618efe594893dcdc97ac8b109a224c6c913f7f0c94493f3f25f062a2b9d3427d9a2cbaba8d843a8c64c491c08288ea893cdfe965729a334517aa278cdc3a46c22fea6ea545132a68995352359a895159c30ec34b9889909dacd4430d3265d732d88c34d6a3088a457a0bdb58f6a75189f2bc15e4b18d7a790bff2c96144913da8eb209f4ca9c2234d4fdfc27efe11479539d42c38734eb0987a6dcd4e606ff510c63dd9e9617f4cd64b8853e9453b5b714cc459a83))
(br 173
(k 7 9 0x4452a1fc4c8ce914fcdcd08b10af84e845355f579a66e084d7cd691b39dc3d8b5af46a9dece2553e197289029f638c09ec7909988b354e832b2888c94a89d304afe046096ab1268c32be9da54af9699dabaa2ac67e182d52d2a8a6aaeac4f29b)
(br 168
(br 81
(k 8 15 0x354b117ac703a96d3ed72b217b976382e32357eea2e3730f75fac86a93e2bc1cdcee27e2b2e29d96c7b091dc55fba817a2491abe77ace5c22477574b7836b95c589864b861962779b8a90a23a93254a7c2793ac30f2b16b9fc18c7b6a9755884f6193b52c57f0657eb3974b8a5e2c9194dd3dcc3c95fc08d8d64acefc6ad7cc632b752e7599197b9deac4f9626189fefc48c8c6c7575f09f4898c9fb0cae1aa35277874be0c60415f06bac8c48f6f59b9892e0c61cfc3549dac8d5baeaebf979b99735424706bd6384b8eed50c65d532aea7c35532a909e57c4f3b94b091c1cdd3ec306a278992453e0af8754ac5ae6b11d5c9522a448a34548254ea57488634ed9461caf1d64815c7b54e1d62a7)
(k 7 10 0x163451627f13c58b5c52d222229d24572122774dd5e6b32e65c5e8ef67578bd32e9f6385ca7caca3a7915d4c89988b354e830913a9324dc4531875264af93463c08c3186919f856481b487b63b54f213eaf09d3186361d3ea74a89dc3c911025a47f43d522763aa075a790a723a3d48cfd629b))
(k 8 11 0x2dec3ace3cd2c59d5e27cbd63a543a8c14a9923249f0ea4b676b12694909d2459229d3e95318b4b042886865a6d3a81b47a566eb2d9dac4f29b035c869726f0635c2c4f29b3f848a7ca2a6eaf35b0c2752d649622f58e27dae5ac5eb1c565839b9dc42b063d8cbb244ea44ee52c424b78344b5cae18658d9c25b112c4ef3704f4249d6481a9e562d73f879192a2a7432662888a91e5632d16148a63093582a65a65e120a27b1113d98d3ac925a1e52dc3ac54ea3))))
(br 88
(br 163
(k 8 12 0x1452f4b3b0e5907a5e9f48898201fc6a5456d16ce25e8625b654d54598a2c2d58228a4750d31a082b50f1d287490c1219b516ab186608c130cf229e7e515a25145167e689146a9e436a7e354f25fda247b3868ad4b2cb43ca7f610c13c84cd15a37f988b532455b045a93b609e4aeb46869b0ea6aa6a4fcd13076ba28c697f6465b654d4a5d16622ac4d84d1fc91558a8a5d47912bb59a195d4fc96e54d52ba6365b65156bfac214e584da2b50eabb5d16ce6b0b95e84bd0c388ea619aa5a9e45756ab0cfc3d82bb56be2347b15c3aa7c9fb363570e872d8d52d4a2e0d2f6b518b513a60a046d1861b5aa5a9e496822a1d6aa2cfd36d7)
(k 8 13 0x13107fc5cdc3c868914793390f670619e53f0ae3fe2e6e0ea1e4fea30b8a46b615f929e4fec3b39dc2e5464fcb8dfd5626c51a5f0e28d8315f3be5c6197a30f2e7928b3f146c181475f929f72e146d52cb5d146578a3afc94f2183afc967f8b9b8579e4116911fd86115566716b32e7b518a32bea5a7291619dc4943f91422582274fe03f9fd05239755a1ece6b10e4897a1231e6caacc95825159a43cbfe6ca30fe60922aba188edd545182ac8c1bad96622642daac3d8995d556392ca474793464b712eab2899ac868ded45a080aac155e5cb49e63a87b3a9c2e4fe1830f244b49228786b619e448a8b3f4d96f0d5d7cd6b79dc4ea043364bd072ac181ecee6b10f3d95ebf97075b29aa10ec93368b6b192669aa09d48b264a0a743b24cda2cfc494ee1448710e3aa7c815c9e546d7))
(br 85
(k 7 10 0x595355048e8a8c76f630ba75eece1a31d6b6ff0d27e5be624757b868c14c4bdd0c649458eaf70dac88516ad1324368239d5652d63ac1b3a1cb097b5fe1a50c64c36b23444e83db1e22c9b3a545652d4744694f28a478ea2ca291123d06ce615352ba9ad068627d41222832225fc7208e31dfd3e446829928a308eaa8c761acd)
(k 8 12 0x2a2a30c64395da6d2caea5a14da8a12a3bd9d43458e4582fdb5851651f9ac9693b432cb3143546951064ec993d8650993d8c643d2ccd3089d03f9d94b3194b43a2c86887b3a0d1a2cec18a9a698ca58ca871813dad683165a6a7547450c143a6e1e4870c69712b37ac821ed39b0a2c251a63a58b50ae438c7590ae438549ac7931d2d0628b510eaa8c745488325b59988b940d9546bd0d79dae69b9374585ea1d061d4649656098f5119216b118687554662830a2e0c63228b4b04ad438f28ba58b4cd464d14a182d5731186a0d9a9f)))))))
(br 136
(br 98
(br 77
(k 8 15 0x4dc4c9fca88c61fd3347125848c14268e1fcc713ec1a889929236c267a5d063554b3cfeca4268e2cf0f0b918ef737a884ca7c1821d49933cdd3e63ae40c6a6cdd3eaf08609c973189918d3ea7a58b90eec31492aa5a2653b84848a9db29f9e9ac3645655596a7e994f82266e9f579834ecaa9ec1ed3a4898c554f65553f9d85b19c2d9ccc69f538bd9fc44b1c1d74a112672a861104348c330cc6ead952a541dd721d4aa9ec4c8de0aa4c93aa73d9dc4b95e2754e6364831e8f090fe998894684b98f471fd331fb654a43c18eda970d6278c9b69dd86a3081c69254f4aa172759684b6d29f9a49fa656a1353f09a9fcec60d2d9fa6582b1)
(br 65
(k 8 13 0x1ec2a36b529fcb496512a35d45220d50dd6c5aa62cf3babc3f84c8956a2387b122632d3672d2648cf13f6b13e4b5085447e6b17a954891d5e13f9751d1c0e76715d7a146284da1955512c234e836a1f713a85d28ccd4cae410db236572bd4fb1c31e1227db228f099789127c2653e9789f12d4fa1e890a3a7cc74bbfae4bf891c39332452fcbabcd627cb513ea514248abd2a1aa4fdac999dc51d332a2a3dac96197afcccf74f51a5c1fcc784852cc4b96c83f8a1b498f09979652f42ded93f93a9f2ce27cf61b38723a2748b470fe48a5a6ce9cc74b1221ec6384cbcd62f42b132368ae5e99f6b15e1f59e7b518991225928453c91a498c09d28dc5721a49aa7a5c944144b34d6c805d1c3f8e66b4ca7ca3aca0f6998eb3d9aa7)
(br 81
(br 53
(k 8 15 0x1724dc5c9925509f6489f4c89942949668c5222d6316cd441f6a309095215924349f4ccb4618f657e8e6390f6b858cfc1398c264b1b99512a284d1ef65942a29157b54b1af9ee6e4f17226e0fa2725c63516c8449815c8b2d2ccb88b47649b41ec5cb572e8596955089a3cb4b389b9152fa3d2c28f559b967a5d46136d15f9f8c72be18755cbcfdb21ab4715f1b67a4f70a3ecfc9ed2e1227c5ca128915f5c89fa966d215936509735ca72298e1135f2bf65cbd1e5a17229c9f4cb344353f9b94e43c15e92250956486f25d7a17b5512e636aa145cb346213d4f98b86ae4c905787a24aa910c3cb861752250fb75334622f4c318e6ba7caad935e6967e2bf3dc288eaf4fa0c6b5c74c2d55ab09a8e1c27c579ec60d873f9b83db54649ab373b98e4b54e9d)
(br 83
(k 6 11 0x648176a284cbd7a58db43a8e62f4c7870730f87e4b41dc55a8a5a57b588d2c467db46623423593873196c3b85bd1ac9318ac2c9321b562364256a2b2c242a93739a75927b)
(k 8 13 0x2b87b3f98e365094fd441ecae28ec9264ff2d04fae49b9734dcbaa5c62d9a880c942d45726312e2593d0ab473dd7c1ec97a3cee5a51c3ad449bb0e136d1714ecc60b7a5a631796c07bafe5e5a97a386493e112c1e5d4a5b06c8449967a35706632dcfc9692db785e4b66e7b2be1c4245e0b78719517dccc605bb998e664fc4fcb7830a50bcb605f373dd1cae16796c3c4b49651cf7373f93c0f685051188aa91a88b92a2d929f2db687b4e93713f9b8ac13a7b5295125b6d6bdbc5aee22d82ddccaf85bc193b379f93d03f9bd44f7972b858d9c318a5c1cdc9682672e3f5b6d6294c63b3f87b35c58858954f73717226f516c9711973dd7e5b6d13e3da766677)))
(k 7 11 0x54522bd07f338c621e09a67a8a7419ea2914c8848a5e8433e1ea2915ecdc52e8e17a6d1929699b3327a2f4b398c19ca25e966a2919babc9fa5e33d2a5886919f9b52ece2d52f254b11b25a99a0ce9135a7c44922318244d783a6abe6e771222d44b2546c9722a2bd489ae7a2e509364a683b5ea545eac52ed7))))
(br 154
(br 108
(k 8 14 0x5ecbda38a39e49bec4a22f6c1b0ec751edf4b137b198f6f4c751ede19c5872b6fae8bd30e9b98fb7a7ea33d0a253d632a3473383bb1c27d728e89f4ca9edf2f0bd33961b7853ea36f0b9a894451e66606a375519374cc20eeb4709f5cd459a53d47978538b8d573651172d395554569a387118627f5eb963dbe970d28e31ca39475ee6ca21e4954bd3d3382e696b6aba5054bbaa94a5e04a588e52cc7870c113b3d2bb5597e5cb4d1ca78a0993aacbeba1d50fa5b1edf310674d8b930c61a2d4630c051866d04d36ac4295865c9512a916a3ba9370b1a8a8d9a2bed899c4d861f0363d484ab0cb222c6924445a35738517a61d464d887e0cbd21e9961dbe7ad7)
(k 8 14 0x1860a3ccc3572a4d1c3c8668a3ccae53986b1c5bd721735d9895150cf41e4a8e5c28cab63e754215bd3d2ca5dbc273a7a5d3e1a6b855b046094a5e9e46682aaad83490a8a6d825e8cd1fc9b63a649689fd093a0ab66a970d35e6666c3a9ecbd28c9b63ae68e28413ea550b3466a64a8a626bae67aa71466f4b53567a172631722e4c797538c3083af883b79fc284b9358990f6b9419c58e52c5ccb44c972cd0b931a9c50a92475324cc3db1d7283a3b3c4b68e5cb8c6199e19f39cb94a045b06a34914f393c867a74b514ecd16a668874ee5c14f4966a94a89893e65a12dcba5c1aea337d792d0cf528cbb3edb39ce9e5422d2b5306622e41332d2929c955464e4c34d9345c93661a95aeb1))
(br 77
(br 108
(k 8 14 0x60d2d3927643e724c4d70a3dd53a2ca6b608a584d9e835d0a3d2cf2264b509926375a3aad2a4244edd5475529e18281282acccd1ba397542417e8eb3e44b3b06971d03e8c3acad4f21323053eb50c930cc7a3a66ab4a8c351d34528a51f853b24b13162c4b9baa967612ac92e425d722bb4721f3352b0cc60f29f19528375aeac4ea2b2c719c34662b12626183b64931294a3adf5563a543043ab4555ac8d10b93ad54ce6b55db412a47582d7589670754be5c68a7a08e754ecc1a8f674ab1d575f09f35821497aa8ed2a2c35d5886ba944a94a7b0a24ca7c4341ec7633d552a13433d54c935aad8e3244e66e9905553ac7358974aaac4aac45c4c5907524489510fd49049ea25aea5618257524112a55a258213e792ca30cabb389faa9acb7975ac8f251c357351)
(k 8 13 0x324c315e6193755d94d514d61a8e2e4a6b0d8e0635cb0eb27929a578c70f6d107d4b98ec955a54294a7a1ec363a8c14284a72968aaa36b2c7558346aa50ad5aa28431cd650d45873d084aada231d7218e5a41eceac73ccb4344ea4ac259215544a7cc960852d9275182075a3d2d926326ea38c94aaae662e67a13daa9562e50d35d4ac712f489690b6c710da5ccd3ec10790f6952aa6b12ed76384fa54ba937a59acd799b26a2a71569b860a3a996b824b040d155d9e835da38b3d1c4dd4b9ece4528810d5a3d74f32d1334a8d53cb06da4dc3047e25b5c245722d4b3ce5a33d276508c119210d568715647b38b3a76c16bd1ebe244294fa6a93396892954354d63e9af5d489494eb2425556c313fd3a6e2927926648cfc2af2e4ee6f8b3e84093f4aa26ce175a49dc8118544a7e956bb06a2b1))
(br 168
(br 63
(br 97
(k 6 9 0x5892c5299e588a52c66e8b0b955851d2cee2f44bd67aaaad8e2cf4b0ca42aae8e19c65d0a4a98b65d83aab64b19b9ac4a9720fa95528bdcdd462f562d7)
(k 8 15 0x2246ca7c97a0c2cb8c1952f359694389f1659aa70e62749290aa1042b649a13b3daaa0c9e842a84d6364a48b22661a4d2959aa755b1c5387521d465583c9ad9e1e4a566ac45399e33c3b8c931a9c14e5d0ba1772e5ce8e5558e5114e159d6e24ca7d0626ed716264b1a18db21d46ba1e1ea74589cac458b343a875588318811f8afa5ebad752b644cd4e7186b9e562c9518335b3670aacddb26b192e312213e86e344f8c7336690d555b2a755ae46b858d9d372126cdd4366971d538cb8b118e6e970978e858a3ab921c5d65e8e98eda55672a751821572d90b16ca6610a58b663aa7558a3156518ab14a7928e3a297474fb6497885359460a231c742e4ba9f3ca9d0614faacdc0ce6b21d5626ed953d9dc6bd))
(br 56
(k 8 13 0x10611aab35b1c2b39d4344c957376182e6969cc346193955a858f3315621ece097cbaaca31094494369a380dea161a8c64942ab638578c74bb0cee2aa8690d99d1c57a1f670c2ab2975c87b55b1d06cf1259b8a3b389d24acd35859539aea8ccd6bac41ad565193f59c2c6bf59146558c39bacf3d4a85ca344f946bd07d35f369785ca8e1a21ab92f63a75055b1c2accf67358b16b819cd7679e8ab1464faf61a95ba83583ea16e26333c6193eb90956780fb9daea8ceab121a18f5d0c786a149535aaeca0d69513b7133c990afb1d2a31d06ab0d64186b5587d20d46bd09f3c8ab358bd1ed5d51ae6aad90fa364b4abcb690e3ba8ecee3)
(k 8 14 0x30c2ad062acb935b1c28d4228c5092544aacd7330a5618255869f2b26383e8b2955ea8c156aa2ce6725d721122cb1d2aab3582667a9f13e8b29a1ad32a36b8a314733aac0b2a35e9470d76f0e6892eaaa96556c741b646184892e27f252f49533aac4ba8cd66bac430ecd0c64ec1f6f6490d0318d615dd4b3395e84cb1ca6b246c90abd41843a76b121e2ab3b6cae4525226c8239473a8c7834ec0fb790f364fac92122aa7d2aab96caf5162c46b14924a595cb346c90abd0599e8435429135833b652a59c35a859ac755a9c246aa2e592164aaae4ba89f28ca7aab657ae3)))
(br 70
(k 8 14 0x1832b34d0c35c8d5508a5356cf3d055d054d669655561213b39175a6b366608555ae4688335566b5cd9c0c572d7139c284bda3094e6eaa19ea9c608504eb33baa3a2b339292acb367ab1192e313bae8a0aac58c6f6b1565198c9e8fa1566db385ecf54d6ba54338fa18daea5c290d30e59d574115652d7a52ceaa0c7419d2a14b5074f6f17a5599ece4ecbd6bcf44a853c34c22547d2c85292a671f72229cab68d36ea20cac9ac19ab3aae7b830cd338fb4db294b14e5e9474712b410bdba85bcd6ab9799c296d256e727d1864e556273755ed66aad921a0d6c72e67a0fe488bad6549a3a6625d466b35d620835ea8c59cce28f676385cace6725c66afeb3b1cd6ab6c85cc25c75f)
(k 7 10 0x6bcba0cd717ac70a50a5cb5c6c95c91d5e8929ac9689cae4f2d758a8c65e8e25b672828eb358e14341474276fa2759a46d2db399418e470c796d9d9e335676ca1419ac759d9f253592d25c51cddc6ab))))))
(br 134
(br 108
(br 172
(br 168
(k 8 12 0x20d1aa72e42654e26441a9d8a2ea750c6b8cd5729f10abaa6a1531d146c4a3a5fd3e990752bea120d4610639a852a8d63aac1979b850a358e6b558c518ea11ae9b8276e73726f4fc08baa72750e231d428dcbcd45d57218c7762c741fcee2d65f18c62885314a2576b8cbcdc08d4eb14a2d735a6546c31654289fec6ea27ca7042c754e07142dd5354fa0cf213e6191aab4a89108d27e57dfcdcb6a72c7079604b7dad8e831025ad2341a9d46bd)
(k 8 12 0x2eb8127f6119759e8662af49f93f5ecc462922063d0d567568a631d10209bd8f628138a62b0cd44d6feaf93553d5f296a7d3ace0754fae40f283539351e53ebd4589bcd462a6425552c94d8d74dc95335875b0d19f868b1cd7a58b6d2cb6cfe625ccb094248d53895ee8a48d4b1459194f87e5c668712653ab183c8a1cad2ca5d3eeac72e298ac2d79adbc17b6da58af89dbde65752bf3f12268d769a214a5b44a5cc63a5c45858b8914e2544c992a34ddee8b47))
(br 168
(k 8 13 0x14b41986a32ea5d459d06a3a2d945151a30ccf2629918230d428dba860712a118155944c5145288fac311a629852eaa29f5869918e4c58359d8a4a8c711b674183ed954ebd5186b742c70a26098a9f02ae04a2c309f9f5869903eeb53e30a3e9ad861f5b15a6cabda5d346197223445c089ba9f81a284ccc58114fa28b2d3e622acc30a28dc0a8eea264143ad4cd844089f30d33756685cdfc2e531baeb555156618c31451a53446ce48b81a5cd4a18853169a30e4fdafb11ae5f30ec7ba8a71825d5720a2a720d7a9f3c862e64c4d94a293fb2d3429ed77f26aa18bd099d2b169b4b0bd42aaa2f68a62d9c1f587619522141c53e559d57212e1525163a0c4185940a9d7b75518aa943b2a1455952a28144ba9f62e7427d737508355952618c362a659b1d)
(k 8 12 0xa5a861858b611462458b711232e73fb096b25f9125f61c48b5cbee2c9147a1855cbca3a2c743042851a61dd69a57ca313a17fc29ad834b9a84f9874d4d40c346a869a9aa56b73928633d236496d30c50d9365a68a7ae7459a8475322a49f64d1c4ce9a1525f26c4cb5e8f73145b7c8d46035b26cb4d147b9a8ece2db7528e2876f8edc469efe30eb65eca9a3d345a6deadcd69650c7f1434be5c2ad9228d7aa714652d8e21e64a644c94b5ea8d4f6f15605f55c749aa64c94dd1e5f31)))
(br 132
(br 123
(k 0 0 0x0)
(br 103
(k 7 9 0x18a830a2c8d4e29ece2bcc703dd9d5e63a3506872d25c41fc4cb1ea31da396f5541fd32b2d44a958682cd10629e9faa54e2bec7046af58e83123a785ecf65bb3a9ea21452acbe8d2fe9710e3158e8317f1537b3d87b315064ba9e8ea3)
(k 8 13 0x3251d50447582558b2d8575648c90ea2faac1d59375bda6c2756564965147455eaa45e94546ac20b955c7452e3a5491abdbad441e4c618d2e2f69b0cf364b41335da08b2d06d37b55d0c12ab0d668a3125c55f09bcbda6865867f25296b09832d028f26b3a457a32e52d9ee34517a32459e8abd97cc6ca18218e8307564a8cc1b8cb42f6b25cc4bee73fb08c959ee3451752ceb0863badc4baafa30c9fb8a65922feb394ea314259497da68659c97a8712835ecc68e625250d6418b5d1cb89753077f59eca6b29d46bd137c1b546191a28d7a33a910a151af64b590911c6b229d69a594b4d84c92295335862e2b9863d1ebf67147488c338d6453a86b0d2c0d6d729e7e5168f8351c76a2c5)))
(br 152
(k 8 14 0x14d2834b0a6a6d92518beaa31d506962f4548bd136abb4b0460943968acd9535a893513560aacbdbaae4968489836525a9d4d8a2e54a68cb6554b268ea71522a5460af41831a0d7228eb2a75934314e55946a9b38419e4429065456526a833cae44e952c9acb3c2a63a678b52826bae54a27420cc76514699a5a4eaa592f709fd2d2f4c896af54b4bcf71479794a9b25ec314a51cacb73514c84189920d2351085b2cb57aa35c8a3a7cb383191e8e535eeaf02a6d32f35824d752d3c9eea70af4886b4eb0c4e8bae554d54a6c1cb1d9987bd0c123acdd72ea192dc4d3d4513a7290fa19534db283ccfce519359ee653d141e6ea0e36908a3d9e7132da3a8d92c5)
(k 8 13 0x2f42e50e66aae8ea710611a831e6b2cf3dc3342e854686cd4ca66ab539ee24a5aa0c31cb7ad5076715ef7678cd09928f4b4d8a5a5e9b23a4ca66b955a9c46972538b92a536f760897a6c4caa42653a608c2d9e5b4328e4e8a3d0c9d66ccc25b434e945254b2a8d5214546a869d13aa9ac8ab0a7b2aa4b7967538ab6395d4b68f4366b3c294a690f652755214ea314db2a0e86f764d0420c9f883afe9c23487aa54e61e5eb20ff5f2a6ce09a9aa79acae6a213ac11354e95f5d592a305b51b4dbf835b0c61a9fa7af861d7dae182c39b88d183355054f4b998b9282c12b22669d54941a1b25ef39))))
(br 142
(br 152
(br 168
(br 108
(k 7 13 0x26ad89c4c11563273a608c8dbd732ff694ca9a674296c8e9e8eaca6452d344ba514a32a99628b2a9428d32c51ee3464935389823169a5504bf3b475354a132a92d6a6af72a1525ed645ea472fb296b05edaf16c3cbeaa850b13f8754d9f232ab129432a666a132650ba4ca946497285548217635910b3d12f2f038a0d3e1327f539e43aac43e83fa5cc74186353a8d7b75)
(k 8 14 0xac955a5b2438d0e17ac551ae429b4b051af58b59648bd33c106b2e257ac55c962790cf589720a3679c448cb3db483518a5559fd92e50c719ebd688216b221d6931ececf08355bdc1caab3f95525536a70f7518a3102835394d29a46c564885314394e25957f1551ef97b7cbc28d8b6b42ec4594ca1caaa9fc395925e9c50a10abd04f9acce9962e241567f1569b538cf26425d4628d06bd62d857233c99302316d6154f36158a4429cc767862af429516cf5c8a6aea52d75caa54caa9a1971f9ad56f716d4a9a23b89553b3ca6835c7e53e1d46695950f251af54d41b15922f46886b67974688a7678cf2f4e3752d6314f2344936112a61d8a9958aa4b494d264c94d887558a592a9b998538814daadee1362ddec9a9cb691cb33588c5a658ac1))
(br 150
(k 7 12 0x51c0eb75a3ac4f7167b29470a3288c365678c97b87bd1c679842eb6fb38cf45ac6daa91721722e71a1895eae463b26cb67a3831ecec96785e9d56571826daf3316db39911f375b2d1d63430f75194d0cf2cb4d64ea4922b24cac464eb2b93a8f71362e422b25476534adfd1ecec5)
(k 8 14 0x2f4c927a27a69b2b3c5e9a50a31fa1592c526a5298ab104daad720f243ae59e718f91333cd64be867e66cea9588cf13267b1454a6a2658ab1b4ad4a5a664d53f17d1d6eb335889914b4c92451f1ab162b04092ab6080929b55b04a6962c933d52156c19a8c933d8ae50a7a6e5e0a755d3c17e932fb789ad567a09761cbc5e95917545d1d5210aab4ddb5439f85b6cea9042a9ecf431350606eb3545e9ca1943b8d9d4e59c26ee2c12b25ed3550ee2796393508b9add5436bdbc1e4c14d8d108bbaaa6da628baaff699ad1e96534a5d0cc5162a5b04a1cfc1d6f62f65f54959147c9dcd4ba1dd666d9)))
(br 132
(br 98
(br 77
(k 6 11 0xa33245c589529924c8b0a645794a890c7449255c863ae48b7127a97a97490a3418c7c3aa4a351152265b25247a1cbad5542575aaa8f6c25944c825c7a6b6ad46e29102933fc3cbcbed2d3ec1)
(k 8 12 0x9157d1c48959a8891b39dc1c53ed71251ae71b894b4f4b4a8a2bd1c5394752d452ba44a39ee3b8a5a8b652d3476b9c6c214bc08a39bc97b5dfc3658f671653647fb39ee77186306c91d4ce8e5b0a64e227ca49ca9913ea92c2b894b0d783a4b0ca2d7072e1d32524a967897e3c570c619863a593f919457aa7a8a8ca38b9a24a95797348c5cd234cd14c7292d9538f717209294639ee2be7ba395c5eb65462e428d7a64c945cb5451d4651d5e2bc122f47a28ea317aa72bd84c2394a914554d4432f514bdc4e22fa9295c5e8f414aa73c879b2dc4678c933c3d2955e0c61ae4699538679c4a1947af95c53e8ea551d452283))
(br 123
(k 0 0 0x0)
(br 113
(k 5 6 0x216a24f4b38aba1a1da2b9055d968621ca312e53aaea2c9)
(br 108
(k 8 13 0x68697650f251d542aca341967358ad28dae31d6927a35e837546cff5f0a59e6de1a27928e8e172c3324ab17275b68529e4baa8ebe9b0551ad4e9e83dcf431d56cd1ae186d7dba8ed659e5e04c8a742e457a51042db5728117a52b46ea1325106b28af430cc65555617285a485ca157a8114e2aca52eb451a13255b1c2ad3252b0c214d6b94d9ad5c4ab189aa840a1440aaa75baae4e35105ca0eaaa5814f67b8ae4c75299515b5f648319af4b29618cf28305398d4ba8a8d7a1ac5965e5554166a9caa92f0a746b36de0aaa0d1acdcbb1c1559a292cda8d1d5743)
(k 8 13 0x6117a813446099255556324c11ae326cfa1102b2da6f69b0a36b8b0af6cea90816497a17b690996497ab0dcc1a975d08bdb4d2ece28a4ab24bd6b9615d53f0c940da6ab5112d5e92f182cd55855e54bd9751577b5edccb2cb743430ea529ae0d13faad516689f264aaa86ab63828d4415773a1b457b3d15f9e93f538a09259ed7d8e18ea317b28ea34b1474488d2a6ca1e54b18ea3a8e74fa13d63a8e4f51b5f0a4a358ea3d46aa3445189ea0c519ad1b5f044a8aaf38863a9da214645a9c7f5ed4452d4e2daa751aa6cecf)))))
(br 124
(k 7 10 0x2aabd39446d7c215ee244854389139572364f7087558ab3654f675e8728e5ce9f42ae964fc64a96d3670a2cbd2214ebd6cd551a055b2457e8ebdce9f424448a1d5657d9ce35119f350c63f854722b12bf594b8429225152d43aac4b556a7b386cdd5514b68f43)
(br 108
(br 168
(br 107
(k 7 11 0x2c42596f35a7c17a4fe0cc3a582967f61a94112bd2e6969f14b5ea9cf266a2c32552324a4902a53c8bab0cc158a6c3198757c30cc6af8b1b89c44085ca04c6204ea1925b14f2328a146295512ec5c3a66d61923c8549558e810589fd72350631d762710c3208c338a66ea089b8952510a561a069aa3)
(br 83
(k 8 13 0x175214b9858a364745162a5169ba90a4bcb152855a042a59ac4aea2f4236d6ab42d94d78b0815e8c4aeb3f055cfe9685b299d1919f9754fd57691a241dce8a1a37514b3c9627d52d9c08e85ba827aab684d77f2cb3f2ca28eeb470832ad9e0bdb2efda5c8a7b67b980ab9fa16ca2cab8e84dfd354b67a5d0c5e8b2d9e96091ae4c72f50aab978429825ed2c5e8bda5a0c528c64fd329b3c8852659a3244685540af5475503d8c74b4f8c93c831a7a66a64a5a045367a5c9711234ccf69251418992445caf546c5)
(k 8 12 0x4fc3ea8c588d78317250c30d8a5d071175725e9ae7a314b59ac316c4d0cd755978751374358e5c2341751ab919a8355835962d116231b0d360a5b8936c30c3b88314dec33582fb0c3320cfea33bd9c2e53e694ab668bd3145e8b92f6865fd8a575184f9e4a1ac42a46298d46970f25891d3747026522c5518b90a9316d63c837a44aaa30ea42a8aaaaacd618a2ab912aa8c5d53eb919a1322adad46a90910bd175233d3582357a54955460674c9fca9292204b2265a28d66aad06067aaaac16fc1d54087026896faad2d3d559ac4f94a7906b61a8d36c7)))
(br 160
(k 7 11 0x1aecd2bf3f167baa86204aaacf91292af8a9b6cfc27cc92bec36ba2d4650cd7296a1d9d62175aa8a36bd7d350a5a9cc605558d06c72d6a755d0d9b6f1022c875298d79f853458a711b4dd0c3ab5d6226b5516f0abb7a0e374335d9b4728650caadd4aaa86676388da65ae2ab1ba3820e866bdd420d5763061a95aeb1a2ebe2d42254a8b2ea0c6a70caa9f66aba1d8ecf3d)
(k 8 12 0x4fd4b344c11aeb125e688aaa6d8218f4b1562af0ea3cbd3ddf97c6b92250d62182d730e6ba8765a5a7a8b10aa6ade16f41d8c7946d22286836885aedf8114a18b6f4cdc42ae86d12c54e2c5ae6055f4fe8ecd097d8e8a34f4fa5862e256d2c6a5d0e7e2fe2877f53885534d163acf6315fa194e6b96957ecf3f9e89f8c56695545e5c21575c5975aa98ac71453133f97a9f6713f0ea9fd2eead7b78689994588b608a6d5460b177f4b0cdd9f7f3fa38c9d0c5ad34b4abf3f0f25894d64f02536d2c11a26098b1375518226d62d73a9731365c54755c98a1e74346875566dd66759)))
(br 104
(k 8 13 0x19c9721ea20ce8d21d9aab28613d358fa25686aba894750d6a9b0a0aad5211a1e89738aac5ed4551c50f2e970ba5d54146b1d56a9a885c8c75594728b672ce7157d44a1ad506cf0c14d89ed9d5219b810b95a8b55498375a195528f43a48cd2ca2ae4a9112a10ec92c64aa90b6488172abb9b34fe4955212ac715745095c49534b2393f2e463a8b6f24ab9d64b9a96a935d9ca38354d8c72e4c10b955b34ce0b955b34de88b2ad1a2ad3691b7d544ba9614b6498d3619e9133506234990feb93049e89fe5cb624ab931c7e9155d0ea2a7)
(k 8 14 0x52c4cd1c33435a6d72ab24a26a92da4b62252257ca735e662ea6b50c4fd36d7a3ac44c836a6d56f7162316b2638a1d14c5b28b13346099b691632da383eaa451b15ee0abb2aab2f182cd0a7358494bb5528f432aa51e86616687da5b3c215522a4c251ca74897b09953e1c4cb5e962154597b149699a314cd4896506f72a91ea954584a5b2a4acdbd9654b46bb36d21ac247834972ea735e8ab1099519562ad9d3e8678914ca8d8af7a8855d1c50ede50e8ecf3dc0c72da1896d0caf8b3cb686cfa3a66890a7b39ee57e6626cb59ac43b5c2965b43a3ac42acd3975caa1e8e535ee35c65ece28dae5d6be3373fcaa1c50d4e09b25254d6ab5881c5229539453adaa967d4682c9))))))
(br 132
(br 146
(k 8 13 0x508596d2d1a1969a8af4519424f4d617a63d3ccd0346df45ce93dc583468b73b3d66a20d6a30bd50cf42463d9568d4189d861a867abd354d6c706f638a94385787b28d1a8727ac741846abc8b30cef67afb3ca1828f2e974debee33dc20c91b88cd2d32fa886b04bcbd7250846a84a8a441353f488d49f89fdc6a38735a8c9e851a443ca86b2594246e212e91c4a475197a0d7a24438d4453d22b084dca37114ebda8cbc5757225cd738ac21538357c6257a48d37b8cbc0915ea84549c72f59a8a8d9213757a44b086b86bafe0d59a8a8ca1814f1b4f369b8a5f2e06b48dc5230d737a8cbdaac5)
(k 8 13 0x2de2f6cda1d0466b3c123516a85ed9662c50d5a3857d1ad9031d079506d5caad1a31c368ab63a359e14e106a755a35b2cda0d54a58bd2829501ada2bdb6d2e8e1315eb1455a8218941af41325d4bdf58b51156234a159d4e2d3515858b4797d145498a1a2a8956a7979310a9a28b6a86a76c841b152231662bdb2851e86aaaac5568ecf16b5bea2a1a645bea2a1a96833d1415172e28b97a8898d14b2a8d522a283036f6b46a0ea2a3020eab4166dbc41d7d8e0d7a0a6214f4dcb7a36eb41aa830cbd31d1b7517aac94fbaa8c28d4f2fa2d45b27b86b56cd70638a2b25af61053d3eea97cc6ca0a5d753228b545965f310cbdce6e1af6b9f983a7d16a2a30d5051dae8abd639454c4acd6cae92fa2d4498997649614c57b6553a0d8b23))
(k 3 5 0x135156a7d0468c8cf9))))))
(br 134
(br 104
(br 77
(br 85
(k 8 13 0x92b0454a945768e9085a68f3f43ad41fc2d6ea17ebb470ce63974b6a4a6b9785668e29443b397c5aa0ca6a7f25439310b997e8e9bd366629aa1ad67a9d06706b94ae51a0ce5ba367e23aad18e35a368a1ac568b9469e4ea26e5b93ca19e56ad9182848a5c24c118e9d9488d296421d4a59e88c99c2d32997a7b430ea989474cd9260a749f83ad358e8d358349d52527410c2dade7e31e9a8d0d24fc750da8e97e8e50e7a50e66b53c8a3ad44e86d16d6a2cf2908747cd9444a49f97b3dd1d6b592ce16e7e0da4185aca7376721d0d0ea7)
(br 91
(k 7 11 0xba1ec375b0b7db6433316a16b332788ead40f74d4687b0dd6c878a5c756b333cb643c9312627941a4a1e5210f225e42d504fb49eeb626f3d26f2199b144c8f61292c292dbe82755abdc4648d324ba32411cda0761548e7b0f86d18cb6b5438a09151d01933fcd96c569b33701e0c226d218a4f56b67a68a0d9d8752d0f9898c438b5a688316b4b43f3a365712b34db49ecf2a7)
(k 8 13 0x2d40b49d68e99abcf2508a3cdc9094d63d6e32c51ee8789d3dd6a10f4ea1c2751a4b9ed8e11a3190f0f16f0c74343ad54ea5137c1852d3a6b2424e8755a9e4f62946b1213a9315a9e4c62d54b06303e7b5aa0d0e11a5a9e416a79bd9ec57d419c9395069a0f771536629d29a3dc86662d4262c7979252ba2ea7b988ac97557c83b39eeb6c743a74274f62964218c52d3a7b358a921e9d0ba8c53a0627b9fad50ea794937048a4347243333c99735a5c564f24244b86aa5d521ed6a7990b5cc182352e793192112ea59aca58a6c86d2793da9d8ac9)))
(br 65
(br 103
(br 123
(k 5 8 0x50c4a6d2c903da856e5842deb39656f6d50d6b41)
(br 144
(k 8 12 0x159544b2ab77f282566334f15187a476f0bf90f6bb784b84f7469719dfebe119addfca090f6f01c99c2fbf90f5fd3adc2a36bb7955504a8c8db3a786adfebe5ac2138924751b5dbc546d74f15a6a96a5c90f5fe396f2822d4d58cd3c6a96ad7afea7d7c4b9514654eb90b546a3287d3b1caf8acd555f64842e656d0568fe79cc88557d7d51a0863d7cc5141538a72ad8f51878a2d646aaa2b2d35418cd9c57aa250446b26be5f43c8b9a88d584dac5a8f62d51a15abd236ca0af426b36915f516adfe3347)
(k 8 12 0x2be330903de345cb1e329d096504c613a7b3e8b7465aa4a56f09cd0652b792e86b50d259442d4429f776f27e56c67a75b9515bcbf8a0d469fa70c5356a2506dfc7638ab09fdbd5150adc578c52d4d2a714e2d556c7b38a8b1c8cc24d908e232a7aead68e3555117b091450f68d3a8af2aa7415f639ed3aa193f8c80bd84c75bad50f5916ea18b750cf2544173431e6bab5a08afb4eb7129bf87b1ab7fafb1c1575f6394353d9e1e0c5b7d44c70795a85ea3a796cade473d)))
(br 83
(br 85
(k 7 9 0x16794a8f590f22cf5994a6627e4f70f6b0b59e9b367c4adc1ec9099aa53392524a8913a7bacd441eea2b28b3a1c2b2b59fb36521679f9b4a69679f9ee8f190fe5a91a0e2cd5285a9b4a5a6867ece7f9892f0b5989e4a0b372605f69729cdd9e7f43)
(k 8 16 0x1a491a1c368d610f29ac87b1a41d4b53684cd473aa3499b94a5ad4f68754db45fe8a57446d150e4c54d9082d50f5d94c640d643d9e5216b69a38637bd0c4b8335ac90c8c7e2ca6d25cc60751e5524e81b9ad42af3db1445b6654519439432cb1948ca22475121ea3d0d12464318ec2b499319ad2ebd0bd2deb9a8909274878a8cf646cd6292f33418d9a4fd0f670c6f7a1a944bd6552d921e61e21e321161e58a46e264621d3f08799b294294dc394110f199fdacc9a9a6310e334794243c90f3f2d917233685aa1ccd0f266a2c319412b70fb58ad1229642d04b7a86b519aa89170f2fe9e93d66b361172127acd13d2da1edf2352819d4a5d1e494894d74d944b345642a8f7acd2d6a011cb6755acc49182ca34cd2d8b68592da34625554a1cf6b7))
(k 8 15 0x119262add9d0e9d94b245485aa66c908cd1e3abd4e81aa631aa7b0d53dd6cd69707910936a42d58c91d037359ec3191d934702b33f5f0d8528ce7b5343392112f4baf44bb54f26686e8e0f26319225daa4b1926a9ee673762894ad4a6b5499933c498a59c63a1b25eeaf26e089a6a636763843a944393f38ad4aeaa2988b59f95f50e7a9d0752d69a9884659a479fb668e484d3afeafd2c19b3f2389d33cdc364af846dfe969da684eaa662c799aac5be5e296421ed33438b52b72366823b31b7a661a47bad94d594bb2123a4742152f655e96a790abb2a3acd6c899284b7c243687b5794b2112e2bc690b61aa913d826d22645b1aa7b9e87b2b4a12644854b99937ada5c967913248d4acd628331eca587f16fb69d682b5094da4adadb41b084bdb4c5a5b25eeb7)))
(br 85
(br 83
(k 8 14 0x14721ccd1b2b714bbd884e5e5e28a59427124cf361951d155a390e1b33f66e6e32512ca4bcea928b911d5e8912e51b5129a4769719358bd5948e897a3a5fba951b29d5253c94b51c8ec8d9a243294cc4a6ce19b29a5adc2eb4b94a9ac4890dacaaa8a99a0863daca7c8c1acb9baaab4b8ed445064227f1d66c678e2dc24475a59e48e8bacfe325bb3736671b21546b21e5210eb5a389b97f2ff47a5dd545496a2246cd27e4fd41b3c740993f1e56a669b56e0ea5aca49f94d8e933478cd64a7835a36fe2337f27e0cefeb7db88728260a7ecd17f87cf49ea532fcb88cb65512324e551a088ead565066e3a6dcadd697291319785af1e8229b8f1318edfe973db38306baa8d04a6af7552125553230666212c9bada68f43)
(k 7 12 0x2d4c146cdc234bd9b9749983aad45a6aab9a3a1c3f85b6968c97c67a38474bf471e52e17b650ba0be5c9d4b53ca366ed91724b85696a790b53887919d7321a3b3c928549d425d735515959d0f25469830ad2f72e971690bf4d46b1db2233210c1a3892ae52e1f42cadbd9d4790a7a5f63a359e51448e8a154262c7339d6da5f123aa8ea710a959f064ff2e99c953a6b))
(k 8 12 0x2a4b91525cdfc24697679eeaf02f6431967a3c09edacd69d364f74bb5c43d1a090c8c4f652216830f46ae4af67867c3d23067c3c909b32346d441e56767a5f4312e235652b852db35508746d163b195e842b640cf2ba157b0f10e0f75b2decf8794b0cc36a3a790cfb78da8791a356e1d4516ce197b7d164659e1e8716546c84908a2cbd214b8799b8a929b19a5d1ca196d908a9465433581d6b254db5192974343ca42c854e1c97b084a68769a5bdd92a7))))
(br 98
(br 77
(br 106
(k 8 12 0x16d56579a6d4460aa3090c1b88a8d64a8cf6bf110792e6e2624a896f75afc842b34da89511d62215fa7d444c92f5990a84133afa5c53ed2a3b06422bf3f01e91b5f4ab06232d13fa689fc96124b6221e42dcf34d2bea694d0963dd6cf229b3331a5c3ca9642c90975c8a6d9488a9b519b8595519b90f062549f8ce5bae6de29a97304b48954de9a790c15366e8f1724acfe8e2a2b967d952121869711e534f27b90d66b719)
(k 8 13 0x51d4b68c30e8f5b051dd561948a7a38a15144c54ea3a8cb7a8e919f829ec34b25321ad9ecaf89fd7c4a9d4484ea63a3830eb27507990d7eb62435f03b926c2afa874b94a5c4be624a52590a94e526e5c89e0519bccca75187b12947662832e459cf75b21e9bccc23b4d051a5ca63287a9cf22553f0b92792ac10b76082e7066b50cdc9886b18e9a0c190d6c98aa24dd5b5bd834b94c3c469425352a90c653e56cb92ce950975c92b191724ac3c445120634268e4fe66a34bcdd861875b0956b83b20d6e8913e0d6a33b9ae20d5b5b89fa9a1147920ece1e56f4b539ec4a92918e1214ea30f66b9f887a9cb73ca5d92d9))
(br 65
(br 108
(k 8 13 0x46496bd00eeb93d944a69d6325be4626e5725c776491918f2303cae499a89091e4ea975ea8c5654b4883c9474d3484863287a3a07934d443498e46512a28e8e6975ea9c484aa232519898751d374b8d9e1c5e95994cde4623418ea9a59ac951512aa12a33489e909275460ff2128cea21289274c7710a23891a445218caf4a18a1c49210a1359467111a50976ea2971988ca572034e63d2d4794c64f75b26e28f298ccfc4c894e1d8e4a66f2366a7c0aea248ce25088d28453ace48e52739087b25248ed62ad44d592353c2422a6648c949ed4f3f5191d56c8ccfc596525ae3b2366863147231b4285aa8ea242fea329e463696c368a344843efe9bccc6ad6d2e4b04cefe914b942539ecf2b7)
(br 106
(k 8 12 0x5843c92a1ecb951d4450969545722d3512049f94767a86b32d15e5184a9469714b0bdd5d652e9114719a889e99e63a54a3aeaaca7e67a8e5b1112d648c948828caf8ca4a59e5a6113f92a46c251c4dccf5193f4deb2a5c8c264cf51851d9cb4d2ca319a8c242dd9228f1911915f57cdeb35b3d9375341e7660f6a32bebe4669b4716bb8a9aafa9e51c1fcdeb35b4b93d54427a2f5bdbca7937acd6e46147ac9e49e897a3ae59e2964b68f5d534a792da38c92869b891224255a0aea30c624b693dabc84adcf35f08a535093cd454b21)
(k 8 12 0xa1a8a4fca5a9f4e12f53d3d4bc3867adc96a96a7b3d94afab29784becf69a189bace35eac5bdbcb7afe28d21c3a86a7a5ca44853e52cc493f374b9651e491c854f5b07b2b85295c474f83191d5e48428f0e32775b5d3c97cdc5a6b24749fa5a437f4b8989e4332623c87559d939098c5786d3ca8a0ad46142af296427b53d1c33d4d64b944cab64667e25226642b9089266a309918a8899908a750c2453c454a444a38a194a231959484848d32a7099b0985118cc759e42521051e7ea98cc441554244573711119b89b909a3d66320a1acc65119f8185212de33594488ed44566a31923b2191a644644dd5ea144887a32891529a8a92866e444a18c9eeb62a4565433716a44456a8ea1b4c667e16e2842d9454f872b73791ca53ecd)))
(br 81
(br 53
(k 8 12 0xcf88932cd1514b8c329a18d214baf6321514252e9f075175cbd452ebd91b641d47b3c8a91cc9ba445e93227ed6357513195d3dae52e25d0f0d31967823b7fa8a6f19a695129ea8e5c546122e642d71654f6425ccac879c5d7d83097bae5ea33791b5488923536421ec6f7283a8631eece7912314f31a5a745398bb38975b5373a8c350cfdb24a4f72e6af9ed6b092c857251d226304a4f7a15095f25c94947af9eec33f097d2e52186512d6970b9ca92954971969ee8f310973a865d4e585ae7527f25b294b94c8c34b3e12c9)
(br 83
(k 7 11 0x18d0f1926d33c1cd2e0c74b296245b323063489b43b8ae1331d31a5d92084b265f231926d5b879678ec5b89523a91648235b2b7122c99184252246b24da0ea8e89146b252e6796c144636c99e53d470556c9654b17133eca2f74b948cf4fc66e9731a3c25927b)
(br 59
(k 8 12 0xd5122c916a5096152d928913764a94192d74f89f9d45298daa09fb263a3253ed9999ee5ac6cc8c91b1c3c92a31ad6d7042e6e7e13ed935647973dc4a67e356465284ccdc896c8b51ae7bb26bb832b96c296756482b9456e5283de12c91925295c15ede3faded60d95b9fc9489b912b76c8afd45aa57918a50d5168d5a58a52ca7f3de12c93195f48c6b9370aa28ac984c8f2e570859bccd863b0b5129a5b26ce3256e31c64b5c2e73f618d55b86cadd6a64e5cae16acd999ee7b)
(k 8 15 0x95649b430cb79b92a890b62c2c99989bccc23456212c92d8bd3e192912345ca6e8908d3886a9926d2952a448b729484b242e5b0a53c8ecae630a5ae459cc737d784972f4f4de46246711926d29a389115ca24960dac9294767f04dc967f186575a8572127f6482b884a54fec91d8d51b28d1b2b50792c8d9a58256634784b245e7b0c31d8b60f2848ecf614d9bb6427cc96cdb6667b83252d4a8fc2e4b213eb92992c5b5923b3fa5c2b83a89131a5d7a52897678751472ba848c972246120752bc25b297618445096aa944cd2e25caebd1472b9ae9f33cb62e52313e890c61fd860f3974cc1e66ed95ea5c54b3c965b45286aa9a89294287073f48caf3716a3651ad73dc568f))))
(k 8 14 0x2e5370996484488925b253e4240ece2414bc84399473183fb24973da54678de2bf5b9b96f16a648cd398af5b5b8546b7371379099e999743247521a6667a552e0c93f89f2f0546b73726eb72b62ea5db248cada5dab21142cd2586f0ba2b6a166cdc4a94a3545cb6542b70454ce6ecb93333cba2d5376ed3333d2a973d9dc465091ed2a172970975c852d1c9ea1908a143c04b92e6f5bcbc845a8f6956c83ab6411e8e61e6e9928e4c8a38ed5994a859a8f11a51c66cdd42324366460db7d49592d70a5a8652142d9a68648732526d50e5ccfb0e19250dd72f5b918a893a8d284c944cdd3e0448db3740ca44859ed51221372b8ee7b84b255e6b))))
(br 107
(br 108
(br 97
(k 7 11 0x87a5c8d123468c913e22d524d44fdd5728da59ac4b94d48c535362b69b27b056b2126e4d92315264db4448e22a288a249722842d34710aa45c44bf37468af95fa399717e661ecaf3f2756aa305ed552e43c28cd7234684ba6ca6d7c2f8da57c90d352ea9648d4899a3e1f3529a4c9ec31ace87a6d6a95)
(k 8 12 0x6527d52254319ad1abd0ae4b98760c5c97a794849fb353e0a5dbd3e44485539e56f1912e0855e932569e56f0f119569521c53e25c4bb12a93069099b195384495b212b6222a79fb356ec916a09ec103dca453d361e0f75b0c7330c6a75a9e56e29c8d2b44a531baa9a2c25d662b5ac9e49b94e15b27b044f9e56b210d24f8c1c18c13180e532b53da55929b0975c993123ba8f6753356a4a41469a548a791a3498a46297310fb4d3c88123b314e8b69dd330c6a79fad56e2b462e7eb511a4495225c3da6c31a256b6d1332d51256cdc0f75f5a88b4fc9754a5418c40d356a15c4a9a6ca2b431ad63a1c52322431a5d1a26c4ec64474c6b50b5288c6b73da9d92a3))
(k 6 9 0x5b45167f1906328d524ddd4b38ac9468db6860ce49ca7f254eca460b94539190895b8b74654f29648a7266225092972316a5b88b15a8754cfe52c951b34d5))
(br 92
(br 108
(br 85
(k 8 14 0x4cc7f11a65eb22c7234fd5210b233f9ac2a49493d56457c6d35e0d3388a367e60a3c10acf9498319a4ab3e3227f1127ecd4868e26caf9ac9eccc0afa36ea97e0cd72302aca52f46b066e6705d4868d214f24a856a8c1fd7a1e51a85146b52629999e95478951754685672ebd4289fc452b5113546c3cd697098d9c98a7f3311acf41adc1e51a48d7a0f269123408a5aeb313caf49789125cd65a4baaa3233ca3491b366a4648d1426688d2e9b4218f235a042347f4b912bd42804341a7cd24688f0be8d409e56aa7)
(br 90
(k 6 10 0x7908c9d6233f14ecf07507729cda29cf64bca5060c6c129d369f02b9b84b4b8954d8608973759ceec3)
(br 140
(k 8 13 0x754a4b889fa8e7b48cea22d3567b544a8a7a6e9f28e51e7e5954784a8c5ea56960672b6bea3b5642970a74dd3e060dd7069f4d8c7618546cad59086b1868b2be9b4aa3425c8f4f96e33cbd11a5e99b3517a85538234a266cad82f3a8c76fbaa874b0146eaa1d2d1a4aa7c56d6ed54d8770511d4d69f04c50b1d2f8854baf4a889b9ae465467ed5519e4236966688e8c75f11b2942828d9a3f85f6f19b5b3a94726a19b35289353adc4b7856cd4a39d6965553566ca53e23acd2559e2548eb345aecb2112a9a8b2d9e864c6229cd2d7a56c5c6b7370ea5ed1c4fe8ea327e2474b178cd29795adadc4bb3daa83)
(k 8 13 0xbaca427c9ab0e52c10ad9a8b718daa30c61b56be23461a16522bf1105be6d0661d6c4d6e24e52235428dd6a3695ea5c092bd03fdd57b513580a375a8c754e545861354f9ad1604ab0eea754a44b8b73bb55421512a335538cf4a877135158ae9f05ecd53e97085a88bae044fd466aa735a2d1a085accfca8abf3d0b7af96316e5c70f4b9adfc4f56e31c204a19493d90adebe2dc850754f96f290a21c4f22551abd0cf42461ebf4b5bb56a205654f7f5b9814c4adca70f4b29ead89f5966f519add5072317514f594584fb13594184dabf4b11b51030cd68dbf8afd2c3ca4351baa140cfbac84c146840af452d890d6c3baa5e8d4289f48ceb5594853b3c08d2f6ea7953a7c14bbaa9cf2b70539ecf24fa6c679bf4f8a8cf71283075508639ad1ac39a835a7cb716b135a8a42795ba0c4dd4247b0dab0f))))
(br 106
(k 7 11 0x519414dce433a8e19c206424b09531896774b88799d4729e33a5c16cafd1d42119a3c852e8f09614b0f2428d5b8a11425b43ece774584fcf625a848c9195799c2355e871214b45fd5f19af88f2350e2ff210b5c86325516a714bd1c3b833bf8b5dbc566d33f052ad751bf8568ccef5fdb850cb519b3add06cf)
(br 102
(br 65
(k 8 12 0x4296b473dc0c27f2dca8ec5324655a3264b29027e6ea0c949616f4115a9fb58b713e9d1924c81b8ee553245608594d756ea73dd6c928a34e89298d6b094c653e4656e25319559b4a8888d1e327b539ef3f0c716ebf85bcde4a89119359192deba56a9e53231670c7888e3478c96e1215bc8ca1b26ca48c51e22a8c663a232ad16e2847ba89098ca6429cc7a38995ac85b3d0c5a8795ad8e57cc2d450a0c74715629cc7a79ac445b853adf4e2aca72dcc7b3c9682cf)
(k 7 11 0x26a5e8aaa6a9f94a9ccf051ccf416793ea113e19eb73b9095b5434654ec91296484cd3a52d4ec99f83585bb254f2991a8c1c47fa0884c7464e865b6d741a39ee634850958e84ca87bb2d7a7a0d1cf7358b51ec5056e445298c9b452e6a24485125a09a63a31a52e67358881566a7b1298ca1532c10b2a826d2665323051e327b4c894c651e1d4c6475210c9a0a326d45b3d4eab))
(k 6 9 0x4c6ea75286a5046d54aa2b43ea868d3a83c94b36d0d4a24755295254eca45babe31d062334714a56d0642cf16e0ceb7069949298e933496829b55852e52a70c618d4e8328c4181d6d283a5add92e5))))
(br 108
(br 65
(k 8 12 0x5840bf23ba917210a13c95b534426de9bd1642b728e2aece6694712a66b26aa5348eaca262b2ca69b67a5a1f4323a14248b56722c632469c0d9467a351d948971aa597022dc898ed342dcfeb7ab72308edd50934b3e435f14e9b887cc52a0bfd370363425319e85e96e912845fed20f2c74fcc6961421429f94c8d9b3526214ec931c2858ecf5193124467ad631d56a3b38b71aa0f22aa7e5255b1c25ca75184fa5c4eb1c34a9cd6c911d9884b98e6b48af69614e36ca4a10692ad231d14bb8a6ad5668bad1428f310795354798e1ecabd18991989536b655509a394d514a2a628bb2b24a699a84b564319)
(k 8 12 0x27f83192770c94dd1aa707f29d920f2a75e8ec2f66e4b1aa306c748d9e27e61cf31925d7a0e233cafdad2ac711291cdc46a9c848f250a5d926b1921929b9c53e1fd6e234b71230fa98c3eea0f251c663abd09f29663a1818cbe8d0aa9f8c8733356ec953a2c4b94523b19a3833d1c974a8c19b8bfc6464a1e9714b23b19469292529adfce229a98d0d2ac70cd2f4ce4d70b373589ba46a5d14339e44863acd252368513363b1919acd86b14bd89e4cd2889799b4f1559e99a3370b6333cd4a299a25e66b26aa25eb2cc61e3363223ab2d9e974353aac9993f5a8a112aab11d4a494e4557310539e55697638949c4a111d5955b388a31e54e1a4597232f0b5c8c74bf310753c890cdc96558950e298d2d2131a5d922341e494cbed20c73746aac9888d156aa1e56a4ab25829b))
(k 8 13 0x304a2b426114597a82752aa9d142928558c12baa54ddec14797dd6d2aa8a5a5d0d4f2915f13b191413aa53214188ccb4a94a546cf049652ab60b942be379dc8f21212b19424d6a30a18c88984a0d9ed52660f2ab678b0d0c2d34353ccc3234341850cd6ab25a6468683b0b3d920ab0a0cb59283afb3e422ac2954f3d186504b74d5065049ad1d56cf3de12474c1282c927c14191b254e0e31d2c2c8d050613fd3ad74130eb6142c304ce4682584c18eaac4ca3a133912d75ba0a0e8ecf8c84fcee0a28753b245491913540aa5420b73ba2592c309f2754221c16ec3449dc8ca86a764a2c4959e4dc31e87253584d4d29911930b241a66a47632c153aac5bd1216f6f1f4fe23ab7548a92c69f892874a9b4b26869a8890aaa11231d2ab418ca0e52cd))))))
(br 104
(br 114
(k 4 7 0xa7d042a51eb7862b3c4285059ea12cadd0723)
(br 136
(br 142
(k 8 13 0x2f68d1b3a51674c6da9d3343e4ca1ac32d9d3b651596c8d94f56e1b226e8f6d4ed544e99a950b72be51c893d1f460a3d1a182a68d94ddb4b2adeaaa528e999556c88760835b23754959a3644395590964365365d553311b254a3d4b410679b2b7315064f4c509e3cb653628eac89fa35528f0c75b8cf19e8fafa0c2f74710f6f57e661e4b16ca6e8228f5f29c57e8e29e9a51d5d29e629b09eaaa4798b3f4c71259c15f7f90d3433e7b3fafa0e96b5055ac6660955ba0d9e13f2ad633302252a835bb3c6791a4da76ba27ea5d56123142deb731506cf90b2451c2b381a3ad458b667e26283594aaaca38eeac1159a3b340f33faa82d4f371989415345ad568eb2b6696156b512a5ad345aac42ac2e58e834e88f1595bd0e51c34d949d4aa0d6acf09d156cd3a89b5bc7d5ab66bb19)
(br 146
(k 8 13 0x14e4bcdd0f2123249ec3d4a4659b291193250fb3b3c3063210eb1668872662d5339fac44bb3d1e534334b216b29aa8bd50adc11a58b36531953aac2aebe17350add4e242b7152afa766616943ad421d6a0f71966a9ca69199fa765225cc70a12b2955a89e93d56d2ea159e42b70955ac659e27e67ad2b5424a68674254a4dd5f2112a52b358a830d752884a94b54fd625753a27a5ac3c5654dc58b16bcde6621caacbc84ac4ada7e536d20d7b7a9559aead6523033f12ac1424b685aa356369142878afa776d4693b2135f9e8c9a6c858a9b212e3)
(k 8 11 0xb50c55056f192da8c9f2a08358469949533d2c7d08f6caa6caab242425214d8c12dc0f2b55b8adce6328367919036ce6f6b4addc6d527e08da5a827caaeda5343646ccfd576527eb13e6be3e47c86267e7caad1b5f053cff1214e83979f2b75e8ada4337152242835bc3c2859e087c4abf5b27536b56a85ba544251ab127e22642a11b24ec3c56c9e4a97558ad44a59e16a7b5343dcfe6e33cad92ca599e6387a0d8b3d)))
(br 132
(br 142
(k 7 10 0xa8a3c21cb77c8d99fe1c3667f4715aaf8aba58b2d2d555167e2de3eab251e435514e3168e106b7063b7916a7b3d2d9ec91b21634551cb5b667e4949d3541ac9723d624eaacac97fa5a0d9f191214796e08f5e94acf25ed953847c9465ca735b645bd5a52b3d56293210bd538975be5c5b8bd2354f510a5adefed914f90829d8b6fa5b3d0723)
(br 146
(k 8 12 0x9bad97b593129799a2b69b58ca4116bd3c85ed652a0a760ed204b6be0eb69b58a5c5667a1fc56542aaa9e5271aac2b69dac9514a4b697a3167618a9b94d6e6e2ce1ae9b5886ba6d8b5b16ef916290b3ebe29429536c52866a85952e9b62a3433ede4eeb62dea1cbc9fadea1ac652ad09797897628469ac8367af6d2c90d52d3594b81ed5f5b2b75927e13b596a846d953f14f5b58a6d8a57c56e7e830835ed64a28ab9dc841b57a55ac59f1914e24a8a0a15886d66a9e520d647ac59e1ac8f33c09f9b51aa7668c39ac57abe8f58ca55627f29029ea267c5ea9eb73762d645a67ea78bda8cbd0723)
(k 7 12 0x2deb7121ca8975c6d2af08d5a6329b1214184e92156a0e32cf38c4668e28e9b64890a0c28ead41c659e718568ada5dab192b64ded24bd3a162975684ea9d1ac919e978a3af52304bceb974b92352d2f53b24d616ebd4aa0d8b452ca4a57a0a55597a1623b25c5b92e8362ca66f3d)))
(k 8 13 0x14ebd27e5bd7f9182dd0a8da082558eab16e7d042a9d1a14e8d55d069acd28e5396514e4c53f4ddbd6e0755696a836796528f551435bd4eb555853d9c0c7b7d9d5aab0679734353af4d648d4d14e29b45315224fd2345adc5d4da51cb72e211ab536a9e7e55646ab66848ccfa29c4ae923a2ab438972538156b93aab4b59888b67dd5631d159a2847ac56a2f61e45b95e87b4b04b50975b8af4e96b456a8b754423453894dd5455856f2f2ea5e68a955ad54a281f506b75a85551a55448d450e16b3116a6cd556f8714d48a8a60951338835bd9d574b14d4a8872568a59551608911754ad44578872557a0c26d58d153a254254acac67e2de977509751d2b455ac663af9))))
(br 113
(br 140
(br 106
(k 8 13 0x969b45bd145155e5b85a502b712d36a8aaf43d9c32ea91425496ed212e41aa68a0975b93a2dd53454a9690a196ad4f3591473582056e1b15e07957d9d9e5b92c5787925a2f3627c23d9e2c26d4f9af062d49ba7cb3896d9ebeaf0b2255024badcc74b0b7a2947aa85cd545bd14a39f6fa2d747277250a9a8d157a52c4deb2a8cecaa97225c9f04d25b3aafbfd1e5a2dc57d9c25d9e106bd2d53e20d7d57d1e9b21042dac3acfd9225450ad6830a11bcdc41a1d7a484a5841ad69f9955542cb57205ecb50747112484fa16543371790ab8d9f8509d65a975a890d64b92423f09f96f0620ed63da043da5d6ea3)
(k 8 13 0x2a2cf13f5189fa8d65a895127eb1a2b24bab1a48b0496a4228258d1521165a58b19f8b1a2c744a8a7224b9988aca4aa6b6a892aa2e662534fb6590842a4a7d58cb5922c54b1754a9620fb3b53643251624fd4b13267e052b1d16e538a714f7540a8e3245893a5b9652f2d60ad42d5554a853a14a3ad6d21aca3d9555a883890b5117fa8a44b1a293716290858d152114e2435e6e6b928b729ca2a1d591375596f4b14e2acde2ab4da581faac9f42c84254a15674621cde4fc2fd56961642facab907fa8a550aa316e14f3144411883c7e26ce0a745974af983a5d34aac468ecf10e26f594854b4f890e1cb3cdd4ed729a095458a7122bc2da6ea7a38ab35b065abd))
(br 142
(br 100
(k 8 13 0x2c451cfa61edf550d7ac85aa7cfb4b2de5254bc1858ad4a3a3cb4294ad60d336b96735d4659cd73fd7c28c8552452a1d12123b54c57a14b111671ad465555685085ba8cba74a58894c72d85722aa9514aaaae51a254529cab91ca96cc4e3511594b9ae2a297a3858de53114655d9e5a18c99b5c4eaceab2cea3af99b07155d9e974316a5c95a2a2b95245250b31968b3b3c448894aaac9896590ab410f9b2ae5e307461e4c1b08b3a0c44aad0abdaa883076258cf2cabd41e6c5969a2cf31d398c594bebf965b3aae96172a30975c90992a7492ad44088758ab6beb7)
(k 7 10 0xad2628333c4850e2c271b39673942350ea55cb042ad825c85cb06c233e621894c56e5cb3c51e6a25d1a5bb06aab51555e9112c572063a7a1c2948d58d7d2e4c4226aa8d088921a7a5cfe2fe975b8b14851ab96788d524a18ab388b146ab4538b7468a191acf0c6b74b88755ae5832d))
(k 8 12 0x9aabe2b2b76a98235cd511a15f56ac6d2c196943183518ad58d7c13b5f5bd65932518235d55648a0db453592b7968554f2c916ec10b3d342c6b3975b8506de2decac9306db2d5a9372aa1aea92de6f2527a92885624b3d356e0ab54d3c9da6ea5d66da2629da8f6b536a32d5e99117b3d15546ae4142bd9e8a7cb53792925bd85ae5ab9a8aa4297412cf4dca9252544b6d6aaa868a13725f2f55496b2b76ac844b582155bacb59202dcab3950cdc5a4a6aab2164c9414aa5add420b69bd3e5bb5d1a2976d16f312a227ca346844a156f552432564cb57a15f3eadc3e8b71aeaa27b51485aeb909d9aa7a2dc9ccf5359ba84152956096e5549a96d54b5d724853d17a5556f2528299a42b946828c8125d6f550615e8b9548ace256f3d50cb45c89705952b0936db56e4864a27ca32da9296925eaab796b25ab11)))
(br 107
(br 114
(k 4 7 0x9b48c4b84c49492b4160a6d6b1d)
(br 132
(br 100
(k 8 11 0x5697b2d11b9fc744949fa46878e856cb49f91943c768eb10b98e8bd13f51b344b98266ac45466e3053fafa469d92ca41212aa9c1834742db45b6be5ec663ad90473d94b48cfe11d9194431a526d4f83b12c2b73725b4790ae4ad8fe12a7ba3ac52e121095516b7375395d1fd627b24211a635394516dadc85522bf252a490a7e9558a5d3652d9709f9be0c4a6da7f29c9692d2db1d31894db53f47053c668e948630c66b4b925252a72cea5d1cf73f16da3829ee34796cc45c45c7073f2975fb295d24a9d27e4c925afc76a294c8d46c5)
(k 8 12 0x469292f542a714728f2d9f8495635124b299189ea4b3f48d42a30a38ea8e137474b82ba8c15d473f15fa48274aea3a8c8c3593648d468d058c95374d818f06a357c65431e0c31d7e4751358218a94dcdeb65551127e2c55932721b4cb4486d29b97319a3a5d8ad51119a89f14756ea2c3629293354226ac512f1d0a12366a668a4a363aa39185197a66cd414546a1aea15f51c8caacfcf2085a88eab14bc7632d9))
(br 108
(k 8 12 0x4688b2b699d45873d0a334ec1b0e7ac50989352a69b3d61846cf45367ac36299b0f090b163ac90b1a7f3762a3a14d1dc3cb11a943d2b3d9a94d0b7312be79031c771212a9bcf6bf3f5184ad6c1167f370c14acd459cb753c7536b5186326422932913fa4b254613791d045b93710aa74f829e82c927d474d6683069745af430c9d5aa8c3a9375b6525eac44fa46cd9a8b72caa6af45ba6cc317229d9211ab96183a9828b3255a29e9a6b0a5a9e9a4454b32453adc2154ea5a7e7ecd0bd4b8b90e25cdd53a0e3750b7baab43aad536b10c5a48e225d72149288a49451a9d13f3189f97cb93aad5861d4c52de53a343894eb55b8b8a467b16a975894910a62d34546925269a5114e25d3622d6d5250a63058dad759f88d2069b2964a8e3b19)
(k 7 11 0x26aa895454919a389bd1e5a12e44aa4b7a8da44493d10f335b82bc746697296d1e333f2424cd92324f64949ed6c5a96eaf8b5c1cfcea25caf92e7b0c151e33834394715b5acf6769b04be0cc6242975e8a898244952974645a55290b242a5629f89560cb536544085a4b263a4953796da42e53b0b9255135f96cfd46c5))))
(br 98
(br 140
(br 108
(br 81
(k 8 12 0x16b5fc8eae41f4635b9674757aa718e19b970ecae2eb373f8b915c2b8fe3b3b846a7c7735890af4b288d2dadd4f230d60514fb1cb74189d32e571acee1446329a59e3ac9539ec5693a3569a54450b549f94d4eb268a0d53cae41d6961eece838ea245368a5745ce0e3a14f1d0a71bdd4474d7832baba86bc18c67e50c29b515e96e2f7071d0832b88ea9b5135b54f20ad649476ad1450e96bacd45fea22ff51c1c761297)
(k 8 13 0xbd14d8ea4218d215ea9c2f4692466a25e3a5164211aa766adca68a89513ddfc07cf6a71526cd8e53c7d4be1ca6cdca69115ea56961473ed34544bfd6ca8d1e9b45909354448edc49ab4e2aa469fca45087b88b3e22261d68bfa9d118ed359a9f0f66a82ff4d50b1c9aa9b374f8b7e9c53c74d53c8aea9a9f3552a29ac90adaa87d5169ad590a6c6852e334a15b84dc964aa749aa3ab908d1d70a25cfab5478d515ba6c843b95d5352e954d844cdcd6c3))
(k 8 12 0x83a3c7433c15d473f8e8a34ed442fa67476be9db045892a0af3f106cf51cb458853c7453d1d1a1627f13258a349aa858651c51d9f3527e919255759e18eb4d44c31d4189da5ccf1519bc8c51cfc4c498d95462cb4716541b3e432d125a8892d454628d4b9184194ea367c745955b3b93f4d85ba5433e8e33d5bac846b3cbdb2c85062f57d474cbd944bb5217b312bd1d47456481868b5112d3b91f2119e0469717244a7e57a39513b857073c3a5c61d37a8c8c63a8e92b3cd6a31462d31da58b925e42143369e55b2b73f5895f4ec0da63e352a4ed5528f2d90a35829b11a28ece5a6961e44ca54a30a92563b51308b8ab42a68abd19f2d90a0dab09))
(br 114
(k 0 0 0x0)
(br 132
(br 100
(k 8 12 0x13f2316dad95da892356e8a4bc97d1459e3a919f9dc0af519189fe0ca8cdc2f6d22e4c64a45d57b5191e5d2e12f9759c4e9678ed444ba7e2b33791ca4ee2cb4f04a72e18cd7834bcfccba76197b8e0e7e9481aca33f2b262ee205135ec7074fa8c8c48b3d4ea315f26f235183da8ece2bb9712b4512e56c57d475191cdeb20ae9f4adb884b8cd7b6909da8825d4b715957b239785d4a59bd44cf15f9bd6e428305ccdc9f53861e5c29d469098d2e29c486aa94cdc9b85b1793ecdd4ea525261e76306b128b592be9da9f219ba5eb60a9a2a5c3186353a8c5a6b629d4b674be7e9b)
(k 7 11 0xc34ec518acda4566d35b61ca453d3d888aea436546cb430e522c4c3468a558433e3a33ce20c746ae4a928d4418ecf9a8aca7e52a141c8c24297e5c5ee0ed21365658721ad84498227f834bd965a4bca31610c1d3d5f187a7a5f8f35d45469728a246a217b5197a0e46d5))
(k 6 10 0x25f5508dadc842f5536913d9085c67f3d1d4bda8a8457ca91674bd369da8a42c90cf28cb492167a0ea30f08367858a42a51525188f58d66d227b5f0a951ae67f2d))))
(br 108
(br 142
(k 8 13 0x1aa4eb5ecf2ab3f4c433d694796f51d3598dfc76f0e23d31d383bb3c3ea9c67a7e98dbecf7513111655b3ecf43085a894e354c70835ea9f0e31c42a9ece6b2a2b5851dab514b87f1ad559185bdbcb2d9d512a2504888b7badc6de2a37fa3d2e620775b95c6b0855ea9c55623479fa8c67975263353c8652152e0da23d2e855e86d1d429d56079c8d7452e5264531aedd4ca4c4eb6516f5d662a1cd55a26c23c67d0ea2976aac491aea0ab16e3541b3e8617b5531c2ad9e106a711a2154eab9fd9cd60a74194729d573f03a9aa67a3b3d1ecd)
(k 7 11 0x8d2f4b4d9447d6c67946505754e643971066193628ccf3bd9c5194214617dbc59e975b19acf4195b4dadc3891a27c39235064dd1c509235194356d3728cb6867d0d5ad5ba8cf12eab2622636db7a86790f24ea8c1b582a08d611667e355ab6b54446aaa184f9566d14356a0e62bda59550a750c8caaa8645850dbcb72874755b3d9b35))
(k 7 11 0x23aa3a8d5b0b3c3d161514bc3c4bad506cf23a2acb0d559a334d5047b36e32309fc959a0d6a36ac7436a3a6684bd0dab47588752ab1d16290c944b84bda447c85162cf4b0ad236ab2141b5423ebe57d4151e962de462dc1b6aaa75586aa4b6715116bc9d1e9e5bc5058f51918a08d5135541b359f09)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x20000080028000000000000000000000000000, 0x22a40282220020000000000000000000000) :=
  (br 140
(br 150
(br 106
(br 144
(k 7 11 0x54432737b5ade25d3b137b3dfc59e7ecd8256f33f9bdaf1a25d3b063b3dfc5153f4192e9bdad0a4de97592b2b2965177b333abce5efe62d3b0b942b473117a679379dd16d7470c3d1ed218741d9c4f857a7cc25a49b47c697f29620c7b67a88c5d1cb3967c3e5ecb4d)
(k 8 12 0x28f112a25b4d25cda429a83a88dd98d144d4d0acac1183a8d9e8a9510daf906284c1176a92d88308f548af2dd425b3c963544c116560979a8a568a11eb5d44c12e2a15ad6409d2a44b44db4554d6b9888bfa6aa38dcc128f31a28258c6af11e20d42c35ad2c0f34b2e41738312e96a921a52d9218421e6aa59a56e52d7ba1508dd195452e4af95fcfa8e12c85ac84ba58692e4dd172aaa17066108345d6a5c86eae6d2069435762551f7f29a9ddaf1a81a885d97a7917b592a251cc195f4bb68bb142bdac954a585dd2eda284b712abbac9a4a5aaa2d6aa9242dc7e6bd450a28552b98896f2746ed4410ab71baa9ace7437951af9062f26129aa9baa966506ed9f0e1171cae4de0dda3b0e2df37674199ba592e62a3))
(br 94
(br 144
(k 7 10 0x5443e8aa5944ad14d759167a299314560e1ecb472a210ab715641d9c183799fcdeb21915ff0e6f15e834de8f6b2b25c4c9adf592de2e581c3d968f2531a59d4b2ceb5d1d120a5a0f1f67a896765cb3831a1ca3a3e1cb3d2ecb4d)
(k 8 12 0xa105a9d49dd1b244a8e255622852225ac79a8b74596a2a38dd51947183515a965165b49b4a88ab16f43450ba0fa876ea8c3c90a23ca7608a3aab6d5164ab5c1ac4a8aaa2aa6dc6951556d21837f1bb4da28a196a3068bb74a850e342e49542b24312a6cc6ca1e45355fd8a14a9a8b75462d54512a182b5c2a74a887116ac1b5a236d2aaa2e1d63672aa2f3635be4a0f3552571a2fe8518242d54a68b79ae7725b48889e42a24a9447142b24214929e6cadd518852fe71152a11a14293ab116e256cac1a287914d518c4a6a844ab044a91e496da2553ab15ad64d88c4d9ecaaf82a285c2a8cc4823e8f6d56582b517960eb345bf8a32ce28e8f55889551fd4518d3fa8a6b2a22d582950b2aa2c955911152a1c1a8e9b4b))
(br 110
(k 7 13 0x4448912ab494681112af28a259758089557aa45a50eb903e912795196552cda50e4a5143ea8cbab11621a4af4a87d106af51ad40893c92a7f14d4052a58d153a27cb121aa1a556ac30854392a27f2509254a545b85bd970259cbae5cb2aceac967bae046e4067e851561595250a37c0ad79f042dac495633fc18b5a16a3b15188ed9c52c65d2b75a194723b5128f81b3c044ecc43686d9fac68ac9)
(k 8 14 0x1fc3fb0c2c51ad717212a7f2cb454b956c1087c29754a8b72ec3510280a5546224448d4439627d10a0c783536025898295a2b24aaa8a142a3143454e836975446978328a7f4a8afa9c51e8a4ed2cc68cf2eb17a2a55830d14225caaa86ab4a9672cf4d51ca18809f4a1b1a55865944edd551312b38afb0254d0d45bac04a68a5dd48532f9f5450229c5390a890feb99894b1dc8580a8ca88a74dd4b0752b88954418d950685ac8b895e8e225470ae2cf8f41d4459ca3e1f2f65a6c843e8591f4baa54ee56490e24aca6375269b12deba97c556daa2ab2772b24d9289522e559f50ab1648a1143590414b8559e467986559051e30d43210b229d012342ac8f8b0812c8e51eb10b761857b3cb70e6c3318b72d8af992c319ea70b6b73da5582b5))))
(br 144
(k 8 13 0xcf0c93ecec226764ecc3d1ecb4d145c38d65367e0d73bb7861c9c47de555ad860cdc5393b595926be1e8ebd0b5e56aa56523a285d815abd83459d84ca468d30765be94b16e832021076726b0c61ececbdac61e8e1826f12e61c866bc3684f8ecfb8737abc6268ab5856d5f87b3822f6787a3a172f6516a2149fa8cc6abcb62c33f07d1aeb9c68b517d0b874bcee9a1619dd649f9591af2fa58284eb475473b5514b20eb22a36b143590af608833898d50d1f3a234306c2a19dd14284831064dc68c3e343ead46770e83a8d34083554285cd34c9d155229c98aa56a3054251c9da8f253cd957ad5)
(br 147
(br 162
(k 8 15 0x13f6eda41baaba1d94a3847af517610dd9d892af6f22caaba1ac450af25867e0bf9becb9b0a3085cbded7fb2aae86189b2a7695addd45e5814185e85eb748521cb14589fb2546aba191d5d417b9b519bc2cb1da89823749dad50dbaaac05461b69ceacabd4ef3747bf97527e376762f467d0d3bcd9bca491d60949ba8bd2eadd9d9835e67eabbd86a943af5e4baacb0d142bca1a952c6b75914d11dac98fa6e0d7a9d82ff51ac98fa6af4ad9bb3bcf94d1615357a21daa15e8728dbb6598841b0220c3050b1d286badf41aaddbae5eca9561d9cbc979182bcd657a0acb7762af28ebdc08dd28460860d870ebd0c9b08c10c1b0e1d7a5fb282eb83a1d66934b)
(k 8 11 0x16512ab5acc7430d9f2457a23c955ac9486a3a2cb0d3f90d488a0979c7abc187438e86ea569b65095559aa081b6a3c55d0e4b3b5add45e9116a828d42d5a68d517b7b276a1d964a1659da8759156494478fb655ec7421e9ad50a743c358208151e1a50e4b5928e29ab2b5502a32ca17b6516d478fa595033b92ac56b6909d15e60d7a914a8c92f4b3aeb3f3450a2153b28d6a1ba872d460eca4de76a36a82f447da6ca8514622488dd56548a546188f182852e55e0dc29765a3a157ab58e9690d652cac94ba6ec50aaf02452b4b6094b6ac4420d11a38b2cc6ce36285ac8c6a15790dda6a23b1a5af61b51))
(k 8 14 0x5ad54a092f50eab0d31a2ad6b250956a90d4746b94f7b36922186c396fcb8acc351dd88830b153e1c2595797c7abc636daa69ba2aa5e5554ba9e4b3b5add4204a36a8d58693b19158a5ebd9292f25e5ec74aac34564f2d56084bd593c946083204c35b9e42de4ab1c7abc689623470259c9b952b1619596068ebd0f251825daaa3a68b125e4b3b5ada4b493b28e98af56a2f45185aa8d2f3ba68ceaf451f173b6e85aeeab51975ae3d492aa264588afd1caf9d63d6abd8e9752b2a5e3c4c546606aa254b5a8d6abd86d44b7ad6474dd809814ed49c19815242870248e939709d95e9746e1eea5d42f5bb7d4eece2bc2d4c3a5e76d52b20dd55d669212ed537676c916e3036b9ba8e6053bb38375238116ea3d4706bd518169a4ec49d94746e857b83092e757a09b9aeab5ee0e931d0acacf9d5ea9228f679db756345))))
(br 134
(br 150
(br 81
(br 100
(k 8 14 0x45c3fa1c52e8280ad488af4c0892942ada0a223473d54c8b9bd4b12a53a4aad262a0ad49290e59c7eab3fd7cc197514f5fb39410465e9c68f431839ca8aa195fa997533f11a5901444888acabe3f01e8c50a2254e0389468a58dba15d41078952ee4cb94a258d95e88755e7c6ca04e2564acd1ca1a962f4ad25d94ac89512a6ea870252e23832a6b2c04ab272a649c98d7e7a034a0d5b31ac81c68298965509d4a08a598cf6125d4d912a52c05ba2228d28e3f10e1fc9c438872551a4e5751fd7cb3d0e96a91833645ac053da985acc6be27457d3a9ea561207f5f2f4ac97cb7a1dba374c1dfc508954e8ab44db696b7)
(k 8 12 0x43d9e4ea10af2864e3f952b510244879204ab4e95205dc19ac3ca1c41ab257c2ea0283b39f542b713a1175aadc29683939aeab5db64285534684ac45515d8a8e1cc3aa28d15998aa2a95a8a92249894413dc88a5449e52a2249754c441bb51365060b5419a512294694aa044f4d92c834e0cd90813cd944297fafcf506a15bb544c48d6787f1d41fe63651315b8e252d5f27288a0cff516e8559bb311aa20c616ed455209c2dd0657c832c8decf07f262a9684c23ab7542374aca8a1bb4538d441c51e2dd062ea9ca0d6a272baa0dbb310fa52cfe1547d4a89555849ce252cfe956ec45b2bd))
(br 74
(br 186
(k 7 11 0xf2c9286d904e96b7964a041fc61b66b263465eb2d99c8a9a7b39c88bd272c9c082f68b431fca289d2d47934adee2a117a65453d929ae06662bf590d220947c88a5dbc14d1ce252c5dcd6f36d6cc445796a618a2b0db236565181a9d1593011865a8d745e6636457c716cde4366722d6f241b682368e326ca33e6b7916793a8771a287f2f2b8d148b8c931b6612c1)
(br 165
(k 7 13 0x31630365a7a8f332be2becea38ab0ab1576dd39ae4ed916da38c129ec1a346ad442aecf35318bd2acc3af8afd3c0cd94cc09ad2f5f99e9c6366b675b86cd7cafc04af9952d545ace0c6c9aa57d833593dfca0b06364b5a88d759e6a16e608b730cff8d1aed916eb5afce457ecf43)
(k 8 13 0x8d4cca114ad52a6aa8af9fcb8c0666a2b245589728445ce2ab619112023f94538dc592544a8c457ad915624ebb312b706b5be6c4f9866f186649116caacda2a66366ca8a6a54e4e6f27288aad5e594b70a1127126adb4c38bd3572751142a08d9a8dfc5545dd4f069e8d92d6a33918711418a730c57864a9cc33d8b6b64b555f0c6c96e2dc57b64b531a4d56b7d31a6c8c95a9e7865b05b3195e0fe83619cebf670a15e828672c904ed7e72bdcf8c32a250af4c4a4ec9a2850a0ccaa6acf28a50af4c95a9272be30c619c4d5bf86f375359ca842ad865d93538d446ec45b359)))
(br 67
(k 8 11 0x57d6f33156418833c81654f8d50af43c879379272d299d7f4650453afea584b245b8795e87164850b54c9142bd2d84e555496bebd0aa4e429e739f3ab24fe2fea1142bd24ec9a2d6417a64d7d4e1926090d563742a2ab609ba7fc68af35629ce75f19283156356a714e73af9fc202ab608aaa94d5649b42dd422857a4058214a5914b096483ca942df1aa16e96ed22ec609156350c5097a262556494760dd68b671aa608bd3041aea5648b3aad839f3f857b054308d28785649795c58375a2820ebf7f35cba95fbfd1e674b)
(br 60
(k 8 11 0xbb03494b7f5bb54a88e25459124fa3418429f4216cb312954ebd0d2aaa66426d26a9015c5550a7afccd6952b24648715e8d5324509ba0e2a72ad0abd2d84c4ea92af44f73ec93f856aec98b24444ea6aaf5b20b73986ece467cd506a10de29c57ade461bab7192a7afdbc938af34ae34726a225ab515ad64112b76a98259cab0ab52b2455b045e8a560e34fe32311097afdfcd72bf47998a88b8abdab7f1825ec4498b722ac9a40dd5b24d44f9dc57831abeff472ea5d95155c9c6e8a141add6b4b)
(k 8 12 0x13153aa4514a950af45e8bda28afa4ec6d6450cc5aad9084a9d0152854cc429ebea599853cc5b20bd53cc501a2b242155210620d0aa95e8b3d54156c34e8114e2835ed143895f41b55b222f5f0ea6adfc3ac059226b67143271822f49ae7cfe99855c9c4489741addb3a71aa5b56f6c9ae5055f4d6cf3906bdbeb2a38619d4594c7de6ceab9a860db46097a7f1af331aed9af87f31eb3d164f752eaafa4f4315f2bf479993526a4d56f670acaae6b276c8a0a6b670baa86b327a2dfe966b)))))
(br 108
(br 145
(k 7 9 0x5456f350c90c330686a8dd68a950afadf7526b7f61d6e5d5af4b27a4a895cb8a8cf4388b5469e4468afd845ed467a9553829c95a8a3430cc94aaa5ae10abd2acaca865d56594d2ca2cbcaf816d0a79539552b2cab54d4a3a596b285c8cf56f3f)
(br 165
(br 85
(k 7 12 0x25427e6b1e4d25fc2d6b33f2f879106a3c386b2beb2cfeceb72eab28bd0e28db685b9e6b611b59192a94ab5c80961536ca4d4a8a562223ab5063ed25fbfcd4348bb2f4bea32887f23c472dd0a5357f0fe47b0c0c3c79fcafb391c3074db2cfc2557a608951fc8f6189c5945ed83b6b171112b61d38c126a472df1e514255762358335bf97cd727)
(k 8 10 0xaa4295e6b0af35a641ae4e51d3e10747095c5c9d461064f9e44c93e6b0c3d44be12ca89fcfaa35baf449c3f94227d3ab735b0c0ee6351ca38baa0d6f3f1065b977273c8bd27cc30c393aed2a0992a906d51815164ea88dd0962c327a9a0e62bd51ad431a86519865b55f4b95f25c9f92ea9a38c35b43a854ce52b5f6b86b25ca350cc18607073fa689d16b3f5edb425ca327e3ca0daa5ad7d6e2dc8f08fc1a8c419862557628b8f0fd47a30f229ab527aa6d9545519464ec9))
(k 8 11 0x14759c50a8c9fcbc1563055e8d25e51ade7e16ea3135318c32f4fe959ce0429d6e4a82f546a725e0bea751ade7f8f2c25ba8615635cfe5e1ab3d3c85ed1cbaa72751615489fd351ad529a9cad422e5e9c51a4056b45518a3d0c4be7eb093d84adeaa2665d67e0fe6f58672952aa4ccbacfe624ccb0cfe9a0450e2adbad8672a327e37a12446aa27ea72661a67f756a880dd5272eb3f0619fcde1c6c339142b0c252b3dafb249a8b730e2dca755cfe5e1d43794e5b55104538add2741af546030a357a18c7f61a5414e8d2dd7aa316e16f8f9fcbeaa2f49fadc9c9274e55649ca715e53aad7a18c7f24f3522e9381dd2f97ba9171decf3961a544882dc3f392725567f8b273715ea8ebedd)))
(br 136
(k 7 11 0x2caa881aef27f9ab0428e9a12b4d60b2430d22dd29615f4a8c32f696dda883252aa3856e6aab93d2d8333095275820c33071aa926aa5addaa25e52b04688aaa95834b5589e946b4aa445d5656e4e6f0c8cc4972be57d0f675485d49a9d5bd2d922b32714e2b38d938ba9c6a2bd11212ed58082663f4ab54bda8adc0d75106b57947275e8952cf2761a4432475ba857b3cc39aa75bb39)
(br 94
(br 156
(k 7 10 0x37a746954aa2cf460a6209d2467aab28cde4f6c35f0ea948915d4b5be8acc94244ea244b5a8dd6bedd0872df0eb3844adc51d4454d6f4b5a8a5a84890de21cd715b98ade969d648552542acc33f861a54afa8e4e9114aaa8a1948b51315add555a89e43c8a5439511432951aa5bb81)
(br 147
(k 7 11 0x12a28d6b750c128f45438a127a5ad854769098dd559a8828eeab3a6751af85468a514a8aa6b287181308548d661a8a8ed2dd2e2a88a2a0c4aad7462a261ad4ac8a8a5456a1c546eaa29ae9aabbf9614c5691a3450b0cfc55b47625870f516e8a2db55b0a2c9161a2830e8691a8b76ca17f99d441715add6bf310b50af6226235dd4bf450c135895ad979546fe515922a2912caa96e931186955ad37034b)
(k 8 12 0x27b615194535da4246a2146122a3b5d46be0ab35cbca8a8ed2dd0514d68d6b860d14ad5bc8c14260aa6d228d23a2923071488a354b76a3650a29a2b52b51a1e4afa8d520e69f1454694b54aac2ad52c96b835d442af124c696b516aa28ad13a6bb4b2425e5b06ba8a8d52624a895151cc56add5be3c6e87729ece2bca59456e99c56a9c56646d7468a59dc3c946a70ab9194564b5d522a389155d1965b0b2454841a8c955ab74516b20d74597c8c2d6ea6c70e5955fb3d2d6f81151af83763b5116aa785ad7cff81aa9812beb4b245456e5968edd51a7a0c1afdd40ee636e97f55d44095596a35f55b5ca2d1e9733)))
(br 87
(k 8 12 0x213230833c8b751ad406b93935a0a7556918939e56ad12ce979671354055727a5b04a8a1249d6a49c438d628a94a86125aadda22ac5ba4e49f06a3055cff2e3136957e4f592a2a2a13676783896e9561b746a9822969d296c15593f13d9fe1e4610635aa44388529612d105bc25422135f5a53a25457e4e8754b3c5089113a48d145d523094ab0dbb651455092706b50add464049f93f16f39cb98993a86b22d455aa4a2883d78a3af956a1b3856501938c65ba558616a2ad9c214552750e2ae972725e568a56e827e93d6506795aadda2031ad6ce95282246b79fcbc5b8b511eabb386311eab93d2d8381)
(k 8 12 0xa690147c9c2dda2608d1097a5b0613232be57d522a5aa6885ba5586dd09fab6911a5aa5d582282a5b046e696c910e6789faa59225586dda2843adca59450ef414ab0432b126088752850ca3d8af741246a0d152ac91454285190e85679311524ed159225586dd8482567284a1cb524e5b84ea032713ab74ab0c4e4216cb095b8679e56ad10b2d344a8baa9065b4a9652cba9da28dd2a40aa951d5ba2cea92de969d9c96515b41051dd4ea4ece612c9282504556735f272aaa47754a855523c4adc9a96f399784050e4d64eab24e25d2ac307f25c9a30d2ab7a5b0702a1))))))
(br 142
(br 150
(br 110
(k 8 13 0x798085928c4a8852bd46795a84ba1d722eaa18959a9541b52e4aadd62cf06d4f9335687d2b457cc645a94f214a8b08e97588999e4ad2024483e9dd02b515e5aac52ac30aaa9e222eb65988610615ca1498d3511167c8a6271a886b29c5aa8c446db67938aae2431391a89c4b3aab1109f3c8a5438832e43f84bc39e547315b9672cea5d4459d47310a338ac686bd0bad966229c4294aab8894b808590abcedacb3c44c59671078b26271c48abce8b3d2e220a72af2f67a69fea22c451aeb47038a8d0e12a7f53d9e866741fd5629a7f539476719544901b2d0e4e364baccc4051258d144bb94998544fb333f90151a5452cf74b955203454a895101a2a244c6ca556a2b951a156ec9)
(br 92
(k 8 13 0x5a43ead4438554d74bccc304fab54acd4a584baad6b430395620f68752b5cc34b86d1d48510abd26651a955615151a9428ea2e5649c40eec35a83dcc616c7b43b5c4a94a9f13aaa8baa5521cbb3cc34b80faa543b05560b510a49988a5256235f04998d0c4a8f716bb9378b5a583ecc5495550b51649fc0bd2950ad7102c15584293acf1334a94b52b052e1b49d162e51012c499c855a4a9334e8b7acb854fd5551a1592b70fe588aaadd0a5a86d2d52a404a1aeab114daac859e12b112d255666b16b8aaa5cb716aab31a2eece267511af8d4aa95828d)
(br 128
(k 8 11 0x9aaac51a942deeab50895594a23d215ab0c5b9620c6cf5688f52cb1528a50fe49c8e1c4909fd1612e6b484c6ad5582ee8a9516d176679bf0a5266aad4688f15147c8430cfab103bb0cc62bc3b9ed9e955ab041a8fa6150a1765b9552a654b29a42ac90adf0a05381312810b3ade9f69ba9275a439c86ca855684a962254c75f2662eebe28f06870c650d89214e259d4b3faad4a1fc5452a2874bc198cbaa8650cfacf1121180c765119f50a2daad6ac9)
(k 8 13 0x1751471116290aa2b517199a8a2a258e44595ab04182b5112a8b24fe2a34b183895b9110b1c8b051abd0bdb88f752ea2675622a223562bd0b1c08a316b7bd16a2c90b1544a593a9714a8da2b052b491c16091a214449b3212c56e9a8bcac49508d5892b91a18d910a81035edf4b6cb043591e3075fb58bd26a52b6686b1a4852ccad916a810c92f5b25bc840ea8d5e846aec52b2405597caa32d551abd6cac44876a6c9622d68e486ca5d4b8d0f220c1d2d4ad9a4846956752949538b06daad14b61851b6452eea795e9670adbad654b6485d192851120bd3270f6753d3416242af6ca71a88b12ce0b16ce55ae5aaf428cb5b6a92c9a1843888b5cf2bd09d328baa234b2c54a2968329d6ad90d9a48e52d54bb6b256f31))))
(br 110
(br 108
(k 8 12 0x1e452a5e26a8d03ed148a32a64d6154b5264f2b70714b897468b71568d9fa4eb113f52e864fe6245d621fc6912e630a32ad35175b8a2a2408942a5cd669286538b691146a555b2451ea229e8613e0e75f9e9312ea9bdc696792bedba6ea35b943151a284894358e0442d46aa8d04c9dc9f13e6b20cf21073151ade7e26416d22ab2bc528a8a23675793d539e455ac4b39513ea86a393af452a6216ea5a64d626498a02a516b590ff4b3c84faf4a2a64556222d6b279448b522228a9935d2c4cac4fac3)
(k 8 14 0x25c9184ae42452a2dcf2b52120863ca556ac30622ddca2f65a561676a2712045597291848ab59c49d5648d614056f43a2b24848c930cee15584ae42dd5550e12c31317284ad0e8ac942d24a28163554c5679fadc6fecf275a8b3ae6125144cd6e12b6793ad45bc3b52aab09619510b3a0d335b82571256d9e4eb51679386752b7b19d4ad156f0968abc16264e2d679382deab4b07f35cf44caaa0d73d5cb0c5b89e9fca5a7a6d5cb4452eca2c22e6ab4ba882ce7fb7e7e7ac984c44468e23b987a38af52c67999434f4256bf9d93830d8491861aad44aaacea196793a468a12a519fc14bba9e662b703ccc56f3f159ce85512a58b0ece14761a1c9d6a28cab06b596a254491ce9f4676a249e6ea5d9dcabd))
(br 145
(k 8 13 0x12155ae455b0c5a95a2a695242b9aa9554fe4ac109d5b943c185c9af431ca5694b16d430b9408ff2ab755909afb2439572425a239592344b92caad608c10a1b053b3f394ee14b8495107a46c25aeb928ac928a554ab235723252a56b050b4902956f09688f711a7b82ace25bd94fb9d0c0a35659bd5582af02e65f517b86b30c515af431821aeab28a48a7c3055636a8bb53595a8d0c168860da54504696ef62d68da2ed4d656ade7e3041ae53cc69e13e53e3e5e67d1a4c4e3510ad4c73a58464ab45469f31b2ade42bd0a5688a4ac4b7d2d5a2dc58a34a596b978a1d556556d245b94b5656b151b5858a9edf2f46b4468975af85ad4e7da88a7a1cf67e262a72d414f315e95556ade42d9)
(br 100
(br 94
(k 8 12 0xde55dd45bc832aeeab754420d87468ace8c41956855bcfc2ceb59f4c3dbc3ea36a236b513224fd72855bc84157895ba4e1acd9a886b928b2c84a38519568535d45723044f6cb2156da490959197acccc306c3215b84f6b36728a586427d93cdc1765bdaf1e5870217939d467a2149d031d3d2ac115ad90a8d552ab5ba842d44a884ea16b2792ea216a295071a8a8e7e364b513d2cd9cd88a8a8e2e2d6b28f10e256a27d93d7c3e86bccebe121c18c69f28c6ba667f2667b9c6a2156d7a18586ca7d149d8ab23ea3c25460912b2a1d562a36551d0e4e1078f0d7c7d645ad7ca8ab250eca28c960a3ac92d1a2745ca8d0f9b0ad4193151d4c154ad4a8952e53a121b2eac3f8efa74f98c24435a54b61a22596743d941fecba712b5f1faad6f4b)
(k 8 13 0x27b09262263915ca0226280a94e351133426be59e97431564f5010d68612a3f90e6192156aacfa28f011439e94361e034b24a494fa2d6035f47c9c1f428e7e3ca241a89730cfa955a9314e82acf233cab9fc855ab7137a29512862ad164e52dca304a288f50e4e9d394ee49c5ba4f6939462d3a939cb511569393b4542d2415180c9d821729ed4455b0a556de27aab3ed7e1227a52e0351202524a5c06a32705bcff9f9ec253b11262262894050a4f4938a3b4a9701a28889633d2628911a2367e4f4a393c054a121a6a243ea8a4bc23d0aa3b4a962eb59afc056a12142e1493d944fcb15ba4f69286404b5a684056a50ecb27262b755d2ca68ab2c6864849fa42ab5bd5416f4b2633d318da27a630a731a344186b559750d30131ade7e1f48f5364e84d7d5ad9))
(br 155
(k 8 12 0x6ac88d8d3327e2ab63848cf2e4696aa52d3f6bb06da8d0366f37f2c6a5c46133504f54ad9bc86ccf4444fb4b1a26cab6aab713db1a661ca6ccfc889b3092ab2126658e135f4681b379bf94b88c266a304bd088d26c6366bf791820f3655793d6043cd957a1ad4d6ca23679390914944612d13042254a2d63f56b642d3334fdb228c389826ba289eac3655155590af56eab0d120259b385bb46aa59c57d1a5bd5424ec392e757a344b4a43552421fc1ed2ab760830f5e67c9cb7578b749d7a7db28b3987012ceaab45b2b5)
(br 90
(k 8 12 0x938fab9056aad83010608b168c9ec20c393c0480e042c2dfc9e0365b3a62af11e4185b82ecff6193955474a85ba0e62bd1825b5a24fcbaa0e6251c3e8ab30d1e28e872780b6452d822b3811636f51d5e14f7552ca32c4244612c6ea2868b8c37522e61a8f91a8a557a26a51962a76c8970b96098951d7a0b153b45b28d12a3455e25414e25315e88314658a9db2b79f8d917229c955e87d6c8bd3651b511315e8a6a24ad6cade4355)
(k 8 13 0x2a2892aad11123ca948094a9a8b6b5d27118d3adcd71919ec9c7ead09d68862512a50be5d84048f27608b68fd6ead6c8d115a127c1ab4892fdb449d671fa0ca8927c1a557b810121b0c9d5b01608e5242ad5c955336dfd9d5e1a29d17620327608688fd6ead6c9512df3d15f5b96993d34a896d0d75be44f2aad849face1e64f435ed947283070a5960327478e56b8f79787ba4e8fbf8d92deafc24cf951bfc9e87492624254faa85556ea54870eb38b2a023ee2c80d9e4f11)))))))
(br 136
(br 110
(br 150
(br 91
(k 7 13 0xcfaaac4aacf4557074b13a508529e5861e57a7f11258942294855e8a15c59d6a89bd8c4dd35aaa9b672aaac967b28b1b0f55c1d7c15ace2ab839bd2f8659c14b35d9d3110e041f55f0fb67a898326e66ece4ba58d52f6a679d8a8c508a109d9c8d640d9d0e2946b17a7d0e6a1518c333acf58da4496b21af1619d3cd7cace5d425bd5f98cccaaa6a52d172c418d1251af54ad9)
(k 8 11 0x1392273e8710ea30875385d2254667ae410f670c1d56c699cdd46294988956c89c16baae9e7a4353af451c52e74fa14b690bd4ab66ce0fa8529452b0c61458f3f5542ae453842e16ce52d6761c3654e51d7c4f6cf6baaaf4ff5113a509621b572644a5cdc36ad2255b36761cd430cb2d1d62142af2ae962976d0ab62ea36717a61e34fe30cbd17a872ce508e2b1b48ab1674aaf42953a0d7674ab0db20e6bd0b9648275e8bd4a8a52cf51559545c9515e9fd4727))
(k 8 13 0xa5a6a7d0855b8b73e8bacf662d91679a8b912b9d48842a8c546ce9509561cd5b32709d9381f59261a7475b282ac9c2f4fed903edb6ce2dc80d9c5ba86ea9d4a8262a745eeabd0a512a71b3d4463498cccf2295b2b79e833e795389bd8d8751af46198757c3654f6b5ed44c388bdd4d3b7f4b165b6a6387c68a5b48590e765566f607d57a95b2b7aa8711b25516d508551f53a1c4552da3ea7562cf043a8430a95aa1436d0da2c77a7d678a10aa25cfacf4e9b2b714b5b8b19387f0feb4a744ab66cec39ace4a38fa2e46194b28d735114b5ca34b38265b34b3c87f167578d1324ff7b5a50e595514a88936452ecf65085a584def783af94b042e57365931a7db3d4546b7aa864858cba7f5cd7c29563c68b7d2db2b7064a542cadea5b38b91b36faad467b09))
(br 106
(k 8 13 0x6093b354f42756e425215c93d4d49ea1290e74fa30490ae5ae27a31b39484fab729690a36aa17a5ad4b2965ff1ab79ece49ec8543370b99a81476d4f572d713d297335ccc55218c2e4d7551335ccc56e1e59f48429d765eb641b35f1654b5d96f3d11257d2a5e8956084f54aac965095bc94a593d18379998aad4642b94683cadc988a5aa4ced7e7b331555bc841cd7a2d6a95c8790b9428f3555ba8d432d24212b09242b690a7d2da90a36aa52c45eeb5f1719b8d7afd441434b54ce42e6a3219e86c9825ba542a54a306d9b68a950cf428d4e28edb310a94ce7a90c94554b2cf50a0855bd9428d6f7936ae65ac9)
(k 8 17 0x9ecdc60c9c9e9930913d3e810aa9afcf5ae0d746ac58228c57e66504b2d1d4775165a9ada1af33afcf5932d2ce4e56e12aaace4aa9632a461f12b79ca866e2be9bd4422f7573c38d44de21cb72aa7d07d52aa697390b9aac85920c3ada9f2124e5a45bd5642c9928618b74acf42dd0a548a961ae4364852e6ea5286cadeab3129e359872514614a89a896e1c4412946c89627c3c89f5e52b512a38526f553f9f67a4f4a5a24a590a0a99e8b54a71988a505b9ad2a9d1465ba15725d53d4864ac90c62545cdd67a1b3a914651e420588c3792a9793edb5b29512136ae6aa14628cdf6d2e44ab042f2b1b4842add5f99b5e4a8d1312e67a4c64e51cb11734bb681e6bf3d4a83ccc53d528c4e3460993b6a3416a96b7aaa865abd)))
(br 139
(br 150
(br 147
(k 8 11 0x60cb48b4991b2a8eff9b050dfc9d87b2da3d76015b26766f0c92f85ab549db06c94796d478731665d062938331623f07255d73660c58da44c5eec8d945251f75c3d4c5e6b25454960f0e2f35955d8ca68375574dc586ed953dba8b92720a35ae469b312a33d29a60c4c57a67d953d5b986dd41d9c324b645959b186b1ecacaced596c3d87bbfd8c66d8350b5e29addb39cd6e494b516a2d6eab3a545b925364b547ac4398d9d5cf5860a19cda4b38adac9651514ace67ad924a4a962b55d8952d498af412b515e99f569315ab24c1967a98de2d4a119b55475f)
(br 91
(br 175
(k 7 11 0xaadd4a687f29ab494687138dd3dd9c364b24e54609b8b175b2a73670b6518fed7d596b59c50b5ce73d1551de720ddaaa4b39ac985504c1b16d5ce44e54639dae7a16ac6d553d24a849bb41badbc55549a88649dc324d69758860eab39ba851a5451d55252aab5acd8ccb9550f797b58775fe7a262aaad6eb33)
(k 8 15 0x810bc91b676ac2450ac6d59639c8b7d4eea28b9358ed6dd27254c2bba8b5a6e9cd544c6de9ea6f53368d91635ace6dda4ac42636d5e54904a95733c7923292abb7d640972acbf33c78a2e3f0f55b5820e8a1476ba4e0ca48abc7dd42caa1c797f4b8a4e3d562937f9bd66c62eab1d54b298dbcd36ce2a45252ac1284306924de66231875d89ed14a34ced67117627a7db5b646b8d727b55c393db3dd6a7892b24c54902568b6f15733ba9ef5512a7bd34b7b263742fe3cbccde6759b58b5d2420e8a5ae938312a25557750dd3d8aacccb5d266e26624a894ce938f55d66c608351e0c107632ab339bd6441bdea60daab0cfb18dd4c5c31ba537863fc9a0ecf972c60592171eabb593d4c4b913d6c96a72b1a592aa3236b98a15062d66bcf442b569351))
(br 168
(k 7 11 0x59d6d644609fccfb1b3916260d2b4917f0514e28fbfe24c88e3395e8234855db540d9b5de567389393faf52b3d27217b912a5062736d053b3939b6a927f448e50c9051d9722ab5edace3312be28cb1ccef262485266e5262b513d9996a51b56d6394394b53fcc69ab9)
(k 8 13 0x5654d07e272a6aaf22dd2e254cc8d654558c9454d59c88dd588c8d1c6194258d4ee33d1715ac3fae4dd1f82e73ea311258ad4a9ccf23312cea98b19473716f5dc8c1dd9e61a5c7e5ad671629c993b5d64cfa4a5beeb53c8884a84a9ab21c4ada48b562ca3dd72215524a4b89c0ac454e7aac909b398d92810349c695ad52d4a986cab612c9bad051b6d10e4792e1064bb0c3250ebb050ce592a31f9256080dea15e864cf54abb27a2d4b3a1d82ab24a2e2a0e54b959c6094138af3754a8cfc95412eb319eb0c5e8bd1371388f4bab42e662b564a8cfe17a60aaca3891af67aa488715ab1293b160892af4b5c09594f682bb17ac0854daabb2a6c9a0a8d1b5f))))
(br 110
(br 91
(k 7 13 0x792d563391339c933acd342ea953defa274f7cbd149ea6684868c268a07358ad479021c434542c242c4fa2729534b3c59c3ccf672d509da28792767251612c350d943393a2847f2ea2867a9d9c82868b594f613491a298a6613dbacc68a284158b614269359e4568a29ad4227b7598aa4b59caf40fb395885a64e4c6668514399a4e84a9450d167ad9)
(k 8 12 0x7b50aa414339bfd0c4cc3659258c6b2b2566f68b5ece5522b4b92ce15991af448d7a2f5526b18eff3904f4d77f4bcce869f0b51b2b168850ac59e27287142c493b36722a90fa4f5421b34d2fe98cf7225354913b3b364b3272664ee7b436482c6633315a5a4d616b7598c9c548873f8afaa5160db672cb432d836aa677395eaac848952926ccf67228a954f450857cf27f5e9b3390d90ed2e0ff8f55cce861093bd7c5152a2953159e7a8316742942134ce3faae4ec3))
(k 8 13 0xb5885bae46a35f49c509430fe1fd7655d7ca8dbc256a233b7529365afe1e46175389513229be746bd24fe6f038b65162eab4e74f36164ce42ed921456cb244e6aa515399189d9b3392ab09a0dd52a14193cc4636cf3905ac04a108f50dd6822c6b7425679bd14526728491b555193705ba75512bf316cb242d38757d93270b7508285b2a92ca3670eb7919b952593399eb5416ea1a08b7919235058207150af44aced3164b942f5ee1822dcec5596547ad44ee82a2949176519573bb4b264e3065683c93b5f9eb24a0a46c695a177232d458adec9b6cec30d6a2d450d7b4ed5a61aae46564ba9838309d68ac33d64af67325)))
(br 132
(br 110
(k 8 12 0x34ea730ca2af6b707928a95539864b4558b6bd90f455bd64648a4b652d61d6f4b3dc2dc14ab7b2d2ca196510a2eb656f3d6882724528d5f4528a14767b2d2c9d8a128aa9b2cf59e0a1b2cf5872905d6a6afab2a10b4e46eb4716729743a08a5e1461e4542272afd9e636596857d6ed12ea5a6cacf131b293bcf896dd4a1d96d2295656cb24a4a5a282afa95b2284a1da4af956d9b2b0e7b2715fa496127b5fa38c928f5f2deb2564f7674fa1467f10268adeaa0a3a8ee2c930c9d96e2d33b9eb468725)
(k 8 14 0x3070642ac432706c69b42df9f64853dbccfa554b609fc53a6a33f3514f55609922de35d2cb15bb646785594379323696082c6afcf72aa52d21cc9ece547756484d4ba44dfdb32727a137b5d55895b94f2a6a7dd4b5d56db211a228a46cb42452eb16093d0a1da4cfad35f9ececba80a3a1dd4e371588b160cb59218257d920b49475f64cf50b3b3069d95991abc146b14850a0af9c50a51ac4b6c859208d1b5636904d4a9fca9c85832d56c944d64a183592622aa98e5d6f2112560a428d968a94dc4a95590a962554bafadc57d6ea58af2a4c32dc5065b7525b4b4a8b790a5c5b86ba58bab1b491b430693453652a1725bd56428d9189d098a42adaab641635a6bf254ecec2836d569215c890ab4b9989594864b2d64b54e5))
(k 7 11 0x62d5b3b13d5b9271b676d513d93d2c4ed1a2775149e7a127b2b05ca4ec2b6ca15ead9dde64b3714b21592083b2e5c60441e5d934d5b82deca92d4eda26214e55d94fac92620c67dcbadc2c69e28b9729767a9db4ce90a608a39bc2ba16d7515a9cb2d)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x20000080008002000000000000000000000000, 0x22a402a2220020000000000000000000000) :=
  (br 116
(k 0 0 0x0)
(br 110
(br 53
(br 128
(br 148
(k 6 11 0x145038c261a2970f21a0aaaca762f399a89ca750fa2a848486687560c3c1b4c13a98b0950d946694533463b045fe8aa187d24b399a6083034b60cd666044a7d8258e2ca5cd67311)
(br 181
(br 134
(k 7 9 0xd50e628a8d45a549c8a1a287d2859a4dc238df2713624ea8c44e2c74aaac27542137a2cbdb2b72822729112aab24f378883aa75090d56396f0f2ac53545bda4f375092711163aac2f693c768aa6cddb2a3)
(k 8 14 0x59ca3965516cf1931423b83b3c9c60f0e1875bcde1e9389b9f483579373b9cc978512ad9a4750fd7dec5666e24e9bb663a88ccc8795618b372b81448d62b64af43d6e24e99cdceea31818490943db243c776bccf96896a1f4d33c93a1243db226c2c632a3969d6ca4f43ba8c23487b254633d625527a1430f589168a4252743d3d0ae3b9279ba1ea36aa2c6a8750eaa28fcd58782247ed91de3a112ab19ed588b1c59e7a6aa8214618299a2abc4e66e93b6465499a6cb6322dd2d36426559a28b7a6a861e127d09335bcb45164eb7a6649c49e8b87219372df5eaf8e937131316f651ea33326eb3ce430f3751e3251ccab1ea32d2a254547969311c367e8367aec9e2295))
(br 192
(br 74
(k 8 11 0x64c4464c744485bc4438a8592cd192162af8b8c988a744765a88845c3d4209247092b757b048b88ba369a43d920eaaf232a39a8af15199a4eab88b64092c95b864a74913485b9fcb3a6e37a8cee1338891764a749ba4ea36c90d4651d12234c442380c91d1608e613ba655e631b23661e4b632469192133d0b787d344e62e3646987cd53225a6cc3d9213e57d932d05712247d7836b0532af8e89d3249aa324c64eaf087a675119365c5ade22790be9687f5b817d3a63235562644ccb4234c986a32d908d3261aa11370f32d64933115188ba6f331398ba324263a7517b239179c84744a655e37)
(k 8 12 0x29658d7d4d09936c74af0994db648ba1aa109130622649624e460a1296c7422e1e4b61ac907945ac4eb6529a5c454693434363a1430d11a0c75953546c922eb115e969b31d2a8aca64566fe59d17a1b24a19b2156892b5829e8c92359b1d22eb122d14364af4e85ba7cc10d986a7450d16b14d8c14b496c3cb3c655a2647524e2aa2c41b1c0aa8d1d5b252c3cac673170aa364eb0d50cd41fd6e51565578a3122778689112250b3413a514c85bb651a2646348a8d3ec5))
(br 60
(br 214
(k 8 12 0x996cadc0b2d758a691aa6348932af11d594ea19e8104dc3d42759a87744488a1ea16ab1c968c915e75b28c11826cc3c589432d2862226db3943399a8c129288ce5096aa2c534579b31d594ea25a1428187a234d45c568af22939524ca9913956942759a84ea2f1129ad7967adabc9ca85aa9f06391c11d8e87a7c9ca129b24e77568cf1399b8fca10accde22d916730737318427429ccdd32775190f13587cccafa6e7714d8e89ac3cd32d13d28e1ea125a4de720677314d51cde665fcb1cde1f115b891364213af8e9d423b336092719e8bce50948b5422e4f82e961af319242873a27d39c595e6e474999b35923b8d23a655e95)
(br 225
(k 7 11 0x2dc648572dceb6521228672d50296a3b8d9e3216db3c46722de1f352328e86323a75b2884abca16a8229aa991274de1ea121e969119cd9e6a9f0cf0d98e9d6ca1dd11285aa4651133c3661e759ab1c9c8b2a6a26b755bd24d929a6a92d4e66aa1878af29b8b26a6c94d57d9e32334d7c245d5332d8e84665a4dc779ca8c264cf93abc266924cd2d26f39a6ade2295)
(k 8 13 0x2c488a12669b2b72121fcd95b85758a91579dc284408ea9b5692f2b33312f2b3334da74a15b8751bc1d5430f51b1c119c8dc65a204c91b2579d6ca122acce5096a90f36459e3b2d4e66a8b29a8e8813244b63a75b291135eaf285aa14d4c5322705bb661e96ebe6a9f22246426b0f4dcc48b9167708ed9cef2d568139b198ece939dc4658e1f11963a4e59d393b9bc889672858f0f5193327a22eff0f2be770d32d17f87a8463a662390611722ec77f87c456e444305096a92d4cc749c823d9e4ecf232316125ba2e57c9908ecf1331d93ebd5e95)))
(br 49
(br 225
(k 7 11 0x5791c2bcdcaf93751adc5181fcef67a59674dc1f55f4707f132a3b39dc8610fc1acf372df5e9f10f21f2d14d4cd6f114e9220a3b3c65113b888d9c2123bc666e4464ea36c985133191271d582305331d24e3665b1157a543649a89d4ac464e364889b32704cd2ece0b3839b9dd46504aca9b11051dce8ad95b8364c59b84adfe4e470c59b895939dc3dadd5f0d)
(k 8 11 0x9f2322562eab16309587ccd3a12b0f45adc5b909519dc238d233487887a7666955b862a6449d9a7751cb4255820813fdcd37266b788bb1c3d3a244998de60cd44ea55562441dd2acd0d5188951fa75471106e21b3509f4ea564e13a958b86f26a4ac9c31666978770c584dcf7e2e657095b19df073751832a2445a649a98a9d5bb640f5220f69186836a648335e914f8d7ab5164cc3a85270727267af13745e72cf6aa448b95988b646095631a6d24ed923a652aaf))
(k 7 10 0x525192230f4b44344fdcd5e4748ec250f6c94d5065a1632db29d4444a4933514e84c8d29d9689b21a27d069921ea16ccd488850d2d8284b54578cd2741d55e519de1a424cd10648abc488ea1b28d4ca8d3ec5))))))
(br 132
(br 108
(br 178
(k 8 12 0xc91828d1829d112bd08d4e95e2975133556136c714b45b5d4665020e1a9d94851ae63a17224696a08d4509228e9c6ea2f440ae4409242459271b088cd0463d0c9392960c8b5b897a7daf4b609d4102ab28c468b703d5bead0216ea13bca61a2dc9d2846ba8d16234a35ea1413f50ca452d365791d3254677868293518ee0c21e6388dc51716e444713f8519c51b294f89f0b09be4ea35eb1460866aad0260d172ae22122508c6246d731ceaa313626d1963aad920dc8516337a4415d22a322e5ad5193abc2a3874884960a7d7a95)
(br 148
(k 6 9 0x26f0d2468e88bd848bd0e1b4b1433d10a304ea2dec7a185196e85ce88d21623550bd4296752c50cbf3b45132284988b0d2c9bdb54277868a35e81c5327f0e288a353ec5)
(br 158
(k 7 11 0xc8c5c625618b88b254458a14ae4408b37628a14aa7d322457b5912a4c842e54ba974615752ea64256ea2969f62a362f410bda88c5216831d04ca2cbdc2aaa22e8d0ab2f6deacd452a264a5c5c4493e52d37a8af58b11)
(k 8 13 0x215592821468b2f43a97b854294356449e86ace54d595fcb941319119fe152a133410994fb24bd62d742649bc8ccfa084a94b22dc54188d5491897ae32364a82173cee5c4697b0dacd142e4e2435322f50d429432e34b112cdaa95950ca1cbe8a306a4891266e29f15e4f92751af58b1d098b24a8c44c298b41ae96b504b5a7ea5d668a504a2a4f592b375159a58ab4ac46ab5b155316922acd72bf171576322c559ae5162f592b22be83674a91709563aac2153244888a7d8ab7668a0d745463ac52a262827d8a2ad2b5d39ac7752e65ce3a2664745979410fe15588811d12998edc6ceb72b227cacc36ea2a31d97b5c088ead8b2dd691dc0c5e976f))))
(br 103
(k 7 11 0x2c64dab4488354c548af6f645abc1fd7349c5a54228556c7b184dc911fd32b916931c2aa46b6a2a85173d0af4c8af08d63af6ab22d42cd1735583fae42458aaf3b842a5a88a6442a84af4587f0fe48ab4a11428b059ceec548abd7b4b06288d50af49e8c5a895e6e22c628febd938a28409c413eb28d55a858ea3)
(br 98
(br 94
(k 7 11 0x1fc33a842249988831a2431a64a252c1d463a5803a124a4c84feb361249a406723d9cd7c7847051a8a344fe9649d5e1d229f0929b53e4f4545750f3674a93797dec6bd23d684926e579fd2d22af09137a7e51caf0c27f10a51d22579b8566a33709527e13e1d226f9386f35637d9c1436da8cdceea3)
(k 8 12 0x14b0a1368feb7145bd8aa8f34b48abc28d0a4a48b99214cacd9652b75089290aa1354508631d522c957850adc09137a14a1b2a8c5181b4eaa144831a5f4b48abcef0d2a2286ca2c6831b816a64fe0774c9cc8ea8288a24488778e84cd04c9508554a3712f644a6623510ee324324ee51b88910c6508513bb26be284eb651322650a1d54347518289d511284306631a6225cc48ecaa3075378a4d74ef7b6aa455e9513a13b112228925a27622993f84dc4cd2cee58cb1cf40c5134b889fcd0942144992c73d22f4b88a45720916a932969dc3b8891dca20ef551ae3bcf5474c88d22653115185ba84952221461b7027544652892224dcee1dcc63a860eab4b8ba455e9f))
(k 8 14 0x4cd04509512864a50c50ce62ec916521e952644ac5d6e56555256a3111420da235161593ada4acd7d8ea1928b716e812bc45d1628dab4084691436902419d58ea1b288504622d0b5516e57481a8c9622515250755097a2f45190d5b95956d0d46a864b81077216aa4dcc596f7b0bd9b9464de5f5192c445e8ee21e6910d4fa356e23446af58e17ac718345228af2231735cca11abd06b6c2a0adc8d36a4a60a84ea05ba861a459d4bd42d951329))))
(br 136
(br 108
(br 74
(k 8 14 0xa5a729f971ad8739ed9c3c8419fc389e4aa4fd394cd235112235d321333745d16b118e4ce4e0f89fa665bd59cbb1ca8c9cde18b8332e1f52dc1d34cf1599ca5b3d03f4c9bfb989925a3eb2e3ca7fb161f0751099668b9efc4ea73a70ae3be0ea3339ba8c27e962ce1752e2e56c62ccc22c2ed447e910892a257c2a2e599b963159cbe6c33c8e1326dadd9c41932cd29652c913b8bd20c2f45db1a448f5193abc2455e4646e27d1932e4ccc7358b9350aa4cd23516b8a88da3f26a4d6ce26ed72d09120ea33f27e1f8712349bb9ccd8e4c4b2b34b2aab510832bc7227f9715f5b36d9e4eab)
(br 98
(k 8 14 0x59a59fd3ab72bc0ce1133752cee990324f63fd2cda9d5b891578a8cdc244a34b51c343e8a221f174688d1452205133a2f0f3f8732aa4de1e18ca5d565a7f102534b28c87f21e8d9e90f978229f423a041f4104a223a07562b2ce9b9fe969d5b87d051a8a4402ccdd6e9db8a2e8957809a9d5bd9c2dca2771bc16f3fcb869d6ed716f7199cdd469f13e51851cb4579473fb38af0fe6858748a7c9396d0af879ba8ea2bd)
(k 8 14 0x13633d460dd3f55b1c5c833992b74e95e17164d2d468b25249eba336a225ab498d2924e60ea33fa5c3427c8d2284f81514fadca2894e916e226c236ceab0b8a756e8b156ada52258c93fa7cda09da5d6d512a29694d1568d9c9fc5344e95651a36722dd519fe0e1a22d6707d3893946d45275ed5422c459029d044ebd16995b90d35c2536f63af69b0595470d9bd44638b2d2e1ab7998a30ceab17228c63aace24dd4428f0b1926e519374e97b43532b79f8545470d055b1ece274b399aab28e1b652caac82deb759a5d564e85045c552bd3a2ac9f5ed2ca58234aaab2dececd4189f182d709e9b4654c9626713258cb5362732f13a4b6e627d7b4b13e489754cd1a2f443d225dca89d22e8da09543388ba353e51867107174e91451a6225b650db39b39957335)))
(br 78
(br 153
(k 8 13 0x4498a9ad2c4ca965194b94885142b72c62e810156cd23c9c3159b1721eb7cb893aacc520d3d2b6a39353564f4bbf85356f253141a713adf16628c419c13add8a4d1322e7a75fd6e5252505b8c6a2c55c88c2dcfa146892458aaf9ba7c1122274f37a88674a351a69519687122e5be2c5ba4f31ae86916ec126b51127488244c63cc9e622df175da48b7c3ca6957272faa0ac6a5c5c6f54dc5a1b379c84d98b3745cbf90fcb971534319fe6eb764a54cb8a33345fb9855d2efe296519577b1825cc9c45ee6b79894b28cab1564ddb41f828ae69a17d3f0fd575129645e1eb7c593d0f294d2c8306fcb88d2fa8c4488d5bd271faad42c7)
(k 8 14 0x2ac558b2cb62f471422dd320a20a39f94b879469a0473ed34d290fc5935329f0449929143ee20919fd64c9a6a56a22cfab14b6491460e6f6306498cd5d345349a994f85bb252b5113751d1e5ac52ba27c22f6337306ac89f2b3375ba8c55b1ea226a155b19e56f5d0b74a8b74f98f51879310f218d5755528dc431e9717c4adcb892ac518e3266e0a3254c74493f71d7d465a0a4b252a9b031ccf6da59836366e16dc1d2e1eb71aa2556baad46733d1375b841b1d0a0672decf692cf192b614783a8cde4a5458a0a5a2d8369183b3983a589ed9c9adbcc71f8c711d742dcc7d58b71351fcdc41b1f075187836adcb38468b21a57d542976f6394b8b84198ea10b9606966db3cd67329))
(br 98
(k 7 12 0x26e9f17365e8e9bccc26e6ba8c0d7cbd34bdb9a7f0e2f54741cfc236964c9024fca334a51a653e144b2912cf4a94b2d218e8414d8ca934b4f85751e1c57942835ec9c2e53e13e895789f3246499e895184aa842652a5ea8d0b2d232469330c427cfe6713e2441dc7fa5a7c4fa54a2a34c87709f4192aaf50962cd)
(k 8 13 0x9f2bb5513943e5e2dc8555696c1055535a5ce43fa672d3b92913994cd427b17273299a9149aa8e4d4cd949551605cdae7293a4496c940f2999f58205cd4522559ca5b355e90f4cc2ddae5eb04544de15c6f459558b80f81f9bd5f5155a452ab1077b39674193731e1e183a5ac647065459194ad94b984ae86ce2f4a141a264e12b1943c2cb67558a8a5532588266a30d1545591d4327668bd0bd17b17a5cd426d42d5028ea2b2c9d4295132155421a428ea2994ab345e8aaaceb10bda8962559a89b6a93715e9bdec1e4c7b3d2c28cf249e7e4dc51b1d17c30ab4dd5e45e962bcb1458b3c9cc751e0c45e6a2aab3aac1fcde4f634aa46720c7474f236a6c4d92ab10852587f3390699087d445791e4e28d0f4da865acf))))
(br 140
(br 108
(br 173
(k 5 7 0x18521b810ce2df0f6b2e294a82a292986cfca596214ca5af69b27)
(k 8 13 0x95215394b44dd2ab125abd1759f85b4eb759ca8b4114b9fa8612341051d1686254c53ea0486a8a0a39fa7d8a51468630b7c1dac62c62f0b9d518cd5b44ae57573f19a11262cfd46286a34ae5d922e29516760d2aab18a4aa7c2052a61d8aa35ed34408b98690d65d0a24e9f1468517a4b4da99b3f4fd358a2acb127eb5a8e8b1d18a5366a19ed5d2ca5f0d361734d4d53e21a48f574b0b0d746ae834d4f88186b14b3828d8f7b2a266a7f07459fca46bb0e2552f52c6e0afbdd9c0fb37c1987b3a8d2f22e62e6e254a6916cf4b318cad2c37eb8d9c60d8337a5f0c4df0660ec76b0752569a60ec60d7afeaccf11d2c6eab0ebc518758ed3696799685358aa1a7c4f96d4ed2c1d5164aac61e17a5463a58e0c51a3a17aa32c473670616c74d50cc650c5e8bdd28a74d3cd2e4f65))
(k 8 12 0x18b0594eaa326cb43a85548abc0ef3f57a54609874e522bd0795e8bd5193f2621bc679faf4af48d1c2c68a2442f6b3459f85e95f7f0bda2cfca58b151cb68e5143253a3ccb6ca1dc12d4cadd0a57a5429a994e8a3244ee0ee9157a7c51899428235329f28c83083a584f94699d2c9d22bda8b14a88b1b288b52cc8aa2990458ee9b3f8bd51ac65a4b44aabcb166845ac42c5167709fa5562af10620e8a59c57d94256ca92d4672bd48b3c4ca8a21499518a2962c15e8cd24ac70b1c1ab345a4951514c119a22c8142d261f29))
(br 134
(br 108
(br 148
(k 8 11 0x18f4b29a17f59e9baba5ae4161b7b049d0fc4e96f4bdae69effaba5adc35ebe5454d9b8b4d0c429335166951077d3dec2870b5f2df612de8bd0c2bed3e0420d3b3563a6f7fa5ccc1d54230943a58c109da684c73a9d389d450ce22aca346877156c74d89d2856e85b29694c4c28716173a27485b2d44536978162cfc38942468ea2ac50d7ccd2feb8822917b1ae559c28276e250d673a1828d1172a8eaa1c0d2e6b39)
(br 168
(k 8 15 0x33ca69f4d70a14697ac715e0c69f9f69a49c87dbd2d9ad9c4c8995589127caf5ed64187b7c7428773cbd367e534b9dfc6b8515c58f5f29b37998a1b12408a1314a24dd7a0fb374cd3448ade96cd46ba4f1dc188d2be1d6e6772be4b66b2713e1c48d6393593aac18b9fe0e9b37b38b5cb455a6e2e69be5d6b50c9c55abe9ba861ae9d2de473faca8c214c52e8ea14695244ba873b0a045847e39a666a1569124e998eb341f49ad669a2677526b390baa64813e9bfacd34c6145435644293922af46294399c741d6e2ac8acd345651b3922cd702273591b160eeb1d0c3a06ca18a42a045650a99c28644faa1a04d4dd4d8e17074d9f893aeb1d099c2cd6ab4b)
(k 8 12 0x2ad1704daad922ad7ac70c927ebdb2d9ca1a7e16f5f9993f27e93aad6fb3a8ca6818abdb9d967f2f0d3a4f4d998c0cd49fc76df4b02354295af8c19783add4c08bb452f6e2554aad2c951632bf755189ba6ca2aaab7a5cce9a57cafa8c50d554cb346062f4b28a0d2284bdb8e0696306616c6254752f703a1266ab6f075264d0b06ab5b9ace445e6a1222f6aaaf58e4e24ebd4d65a2aca2e0c93883a296998af42ac91c0a631d9f9350a1ccd345e9554cabd632c65d545c0975b598131ec0a86ab39057f0375372508a12f703559c8d72f6baf0e633fad896d8417fbaade6a135b8a63755865b4b51452dae57d1d0284ef23b0a62995bcfc31ebe5b45bd7cea57c91286aa2de8a2be87a54cb967c0dc4cbac228c5eec702912be45c4a9d70230275266aaa19ace6df59)))
(k 7 10 0xc54b4b49d06394b99a16cb2909ad2c9aca53a5ea5b392720c750d2e8224b8119a21697652be9988b055b1c428aa67c0a35429d94b04a58af9c8a152e8224ac0a745b8b74eabe5232e98abc5b9335155e9d1654e89da0cb58ac9))
(br 108
(br 153
(k 7 10 0xab13719c4e579dc518ab28cea077b5a862873dbfc9ea2bd060a251a296c103f60aac9e85f30696b94d97135cb7afe34f7f0fd2c6f2ad46c711a5e951081306b25cd7f49ea245a29439a838e744dd46991ae6168b4d6289bdac4deb37326ebaaff4b17a559376096f6bebc9b937518ab66cfcea9f)
(k 8 12 0xc12bf3118ab596bbf9654d461f56d2eb55530f6bb3d44117c33194952cf259d55a18d0b5d170eaa1cc4264c741ba84cc8c9f146d7146c7b5dbc57820cce8d55946136770b69dd373713751b5c4dd36107971076f4cadd16204c11162dd47511925e8a1dbc5ed46aa5516d3075150ede35f4b117972861af4ba8dbeea1dcb6cdca8b5c60adeca7507144937488b725e29b5191b5d3751b153e112a3106ab2dc0f8c12e696296c155a6d8f3f162514b9a9743060a7f0659d97183bf5edaeb21635918a2659a18b99b3d067a183a5ae4ab28c2974d6283367eaa9d45cb1502a49679aa7c5fe960de41a97bf1c8af28caad2f4a214a2a654d9eaf6a327))
(k 7 10 0x9151c998a3a66a4d7c9957a542565a4b69209542d152d62b242e58a58a664cd82099a8d2a428795cb141b4ea2658a4cd2ab196cc46398a2bcb16686d10a27d5e030b1d568d5ea258231c3053eaf0d0d2cb160af66729)))))))
(br 59
(br 128
(br 134
(k 8 12 0x6c974a2a962b6a12ec2418a69578f636444b04b515e3d8df0218426d32b52ded61024b496cc532b52a2aca5eb3abcc60fe2f0afd065a5515e88a129152a542254a29425d6a578b7d7c3b529c6a24b450abc94a12a56282228b5294425a7e4e25a89052a2ede9508999a7d6ecd2662df334b893dcc9398a49cc5bacce6e49c2de5b6f26e06ccd72e971924ccdeea49e97333d9271c44d5273fd2c2dc43c18ff374594b31252ccbc9ca33726e7f1b21716cd449bcb4a33309763dbd36a3)
(br 98
(k 8 15 0x10231a9a286522849692988a04911db349b9334ba8c59e5a0334d9bad366f332c72d889278c97b173a2dbd5b848889545a8a388a332d2b7093d92d0f260e5b192a296c443f8d55296f094d8147074b306add7c1434d0bc7f41d9c578fe2d6beb721220e32978da542d66684857c244cad696132b515e5d47b99857d3636d90afae8a5a2c252a266ae929a2ad5625d511088dbd2e0a14fd355e15d6cd06eb3342452d5e2bf494bc6d9b17)
(br 152
(k 8 14 0x1651414c95bafc9c2be5be969b266b72df6796c745b96f9685d4c1bdb1cb9ade6612a832b34b93c443645c54a799e8a50a34558814b88a656a3474b529e58e49c9715bbaacf5f29665d5b4cebe22339096984f260d2452b644225c2b651baa675f1de9c4b5414c896a6d2ea5e3496abe4d95f939bd2b1b046d32b526a4d54a29542d92b6425c3be92e4cee616b33af9e67a5bc971672676fba9278d92f7d0ad8ce4e16e2835d93dd667730af366ea49d33b9939acd7d2a5a42837599dcc46d6a9cd7d6317)
(br 80
(k 8 13 0x294b28a52b6baebe7a57145b2ca45344caa3359989b951a5d9c9489752d9f3519aa492a9ad367224e8b1336f13333136cf96c444dace0aa579384591b6749c2bd06b74a88b02a95d172707941adc2e8f29b63c6c66a722566649c93b349389b5aac68a364b53345d6b6a28afab7272df0a592364cd6f710d95296fa2d245b933165baaff5b93ebc5b8b73032706eb667d9e7a294a29b2572b260a8a0554a95f12cf3756cccc56452d9f674a8b558ce66b17)
(k 8 14 0x96cdd27146c70fe9f1b227d4b306a32564e18c2c56a4a9e458dac205b25d5613ca965b1d16e4cca89839acb66e12a9993c44589274a852db2a563c6c0fe6ca94b5a58d91b2791b2a54a851652c12d56216a25a7d9b1705ac75464754a634d58884b22c492b67357833d4ad919eaf4189912a4fad45d5639ca3a4f44c9071d84822cff4b57e36a513229b3752d2a14b6314b4b4189f938089178fe834aad424f17a5a963711022a6a7f458790513f89aebede8b4c8434f84c8ea5892752a2c4445bc76a29adbccf02e85d168caa5459fd2b2d0ada0c2199e26e43b18ed2a4d52912a831459386fb790c09d2a1443652a6f21830a644b145d99441d522255b2368b43cb54375b45abc8e45cadc9d1b14a8da3246e3ad926a52e3609f14645dbe6b4b4de7311116474b7b799e1465c54a8b3fcb4fb67)))))
(br 103
(br 139
(k 7 11 0x1090a184a2c1072d8887984909bda6c2e63a15e8db341fcb62252c294fe52d3d489e4cd84b144c5b220ccd868b4b34d92c64bae77f1066c99b6f16f6695b16b6fa5c6c4b96f59e97392660ff4b20edf2d88cd44e6f663cc50319813cf0eca94d9e9719)
(k 8 13 0x212bd11b8891658d1b22cf33d1422944cabc25a861acd0ad8ff114649645ac48c8b1a444dcfc11c3f48c6e22952661e4316228cac496123114a8a156452b361a058a458a4b2541ec4c9835092d9b0d57844562954d812e227f0fe86ce450c244da32868a184dec212a1468d92223e942b14d886a228c9c4222b11fa6c567024e6a28dc1cfc4a494d563a2a2509c47f02474f831fa6e2262e334b45cdc21258a44964a8992561a18aa12543ca1a4b07f3c92b4b4186c95a2229158a55363641fc9b6ccb466c34139d9d44e229452cb4fe1066c83f48ce4258b941cb53711048ecd5e4e4489737158c645454a508a13c8a566c251767212137712ce7f889194246c822ebea58489a937712ce7f88cf44c4fe6c96f26e2212c9b8c829536d91371115a4dc66cf4b3c919091528835ac452a21a50c448cab41fc8d45a959ac7))
(br 108
(br 134
(k 8 14 0x7f27e91a975b13e0969f06eb63f9741c6a2b3a5e325420c6545329b0b1d46b20992f6de2f1fece4b62e8304cd46b2b39369f5a8add9d51091564176b767a8af49908d9f88daaa2d5e9515b2b63b4ca4e49c50903371064ce6e3b4f9332c696c5c4cea29fe5d2e12c2aa7126ea5c449610a4fc8a8345a656e12a2d4954c9c44cc44057aca6a714ca855ecd0af4b49695ede18a97021e5d2f7518e93d2e661832bc640df5f219c4264aeb712a198ca264a27f4586313faf92db98ccb89bc20484ae2751984a6a2759b90c4c83f15152e12333a9fc17cea29b37218146a34d16f119fa5a2aa7d1ae514b6960eac70c9a6a6a88e5eeb334d9094fc49ea7371759fc8c2c6d7af8b79182c33f5d56f232bdbc1c4c54b8713166e1516bd7c4d93f10d45cb8afd45ae9722265ea337baccc76a3)
(br 132
(k 8 12 0x27b170c54f94359051945595ba2c5188bdcd376693f2d7292be28d8a50d46b25ad7357e7a3b22e5b8c714517418a114b8b885316b279142cd258265aeb74584f92c4ca325551a8b1553154a0956bd95469b21e0c145418ec7b9e88babc418a5dc6aa62add9a234578f6c526d2a22ec50f232f713159ab72bdbc2864e978a5668af2de8ba952a2463b13eb913e4d89b3170a3162ea504fb159a4aabc862824735c45d2b3130a3362ec508bb154b450a2ac99a1d430a652b551322953627c88acebd45d8a15f5993cf4375b08b8f24aa0d4a22e9916e978f213752ca2c566a7c96051af8990d6aa25662a50d7afa6ea345831c4ccb4673c92aa509518a8d367f)
(br 140
(k 7 11 0x8d8a3256a37509f316a2cd1161365198c93a367913e458589f4c54da372909f258a34585189a7d162d7315375121e0c5e86e3191b2c6a68baebc62d36972d3c89f26c4d99c4593e25c9f22f2e25d23b59f4b984458b83d68af92e62e0ed72da8a527f1065349a91f4a46ca5a7335b887d15f2f136b124e1373f3ea2e9598866d3426c86a2cfc4ac6d8b5b)
(br 136
(br 153
(k 6 10 0xb71442d4954da7c04aea6a29b9b96f8b24e27caca0c63d2d6f311514bae6d709f9b9512f54652c2a8892e854c773731d452a49d372c23b352388a6e04b3170e2b0a559ac5)
(br 173
(k 7 11 0x65c11767b1a0c22edf9b15115145d8ecf4b014b51cfcf6ce2f44ca56ab372a22a27905b86ef6a8a64bdaa821b15519ecfcb784dd56ce504b392b55155b3a2fc3418aadbc5c4a69f49ab4fb1b1d9c62acf17a5c6c45e6a2f6bdaa89512a99297170f8a5c5ca62973117b5512a59d7a8bcd4db27)
(k 8 14 0x12717b1dcfc2949541c6c1635451767a58556961179fb3d4430ac5ca499aad8e6e27c1074bb3a6e8b9682978fb1937519396349d1b15193a369bcb9fca5841a64961aeb745955163b38c2ac451af495aacdc53eab4b025d4e6e14a6720c9b92e4bb185547f37a5cb4297514dc9c25b679e917a5c6cfe1513352e4b0c51f4b9b5d2a9b12a8d94b4d9174b66a1f44b164d7a8a2c87831361a67e28cbd968a3cd84b6c662b342366bcc796d4c2398b63b3a550622e5bd8d3fb98d7a2c98b1c58e5225b352a2d8d4c4d75f63b8d9c0b335b398b17a58989af3522ec5106a5adcae52ca5a2c518a516752a0d172d155b39174a869d16a9d9d17a5c6cff6f)))
(k 8 14 0x116b708b5bdd429a8b2719a57d631b22e4189927c9635d162eab10f2c14f4589829ed24606da26e3729097258c74d8c759c51b5d175121e0c63a2e2ded6262b7ba88b08b5bdd67e0b7a5932d78d8c55d44dac463ace2e3756ba8c6b98f3f19a2649b58c6c5f6f13e4d93d155a5a7c9ba696b4c4b3862e0ed7510f24c94a4d8afa2ed76f96863d545d35f5f167a9899258a54d9295470626c588be8bb7d2e367f2a25469a17b6bac85ed657f1374d5182ca04c56693131427eaa62ec44dd4666e7438a620e2c5d894b3373b7f46c5196f4d066b166e29ac58b89ee21512c42cb36d6546eb551176684fb372ec5a293118e9b2aa3525bd569a4c6eb590fab16089b1369712f3f18f5f13118a26d6b5952cf251d349a82c51a9725851b1d377546daf33)))))
(br 98
(br 132
(k 8 11 0x15f06d2467a6692c284da4f52227f232e6ae8959ea5337518ec11729d2d5e4185ba849f145508a144922af2585792c2a30d51a6c87832ce5ba7a5155e2bc1ed4a57a452a1426d668579ecae5a457d14876f1222462e4f85092a6d24412e9639cdc1424892e97175786d15f45218bd0a12646e950c4975420ba975c84fa242ea225ee52a1579b42945292e14d5ebd3c8af1118b9676aa952a910dd6c5b83cc5c0b4a28ba554a10d5ba645c8bd9e89966a7c96254992944b61a4fae5367f)
(k 8 14 0x1e65a994a42f6a21675e9e65ab912a0955188bd255e85a2851a544cd2aa49e65ac912d4a5464b5930d2ca16a48a5457d231da8cb9d64cda88b713e4b0b5b284fa890f062365e825d8c27c964de0e5b512361627996d94fe0af12a83a8a44b5334516924dcfc5ec6eb719097588571719b89f335183b13f46f620b1aca2428b26663f4a8952c569172b4ccc3193313d10eb64de673f46d327314658aa3295a81fd335122e4cd6ca4828e6e4b96243b189b86299a888b96994a855f3329a10db4a8652254b725c99a0d333f2324c894d2e2f1b66933099a659a3f1331d84cb3496730992e6660cfcde663b12ce60fe4b5bc66951ac993331fd8e5b11))
(k 8 12 0x46b0460c644cd822d45756ea59cc445e8459fd4b0916a8496f4cc764e43fc2516a305a27c8e2de1a5082de1a50c26ca46692cd048a56a245c9684acb666c1a082d63646cb4dbe5b5105bd7c959697b339888b08ba299b4908b4696abd94895272bd17a48ae45c47d92a8a2452a304b2ce57a512928dca63228c9506bcd5279986ba5c519194b8ec35d554b92c1f5228ba8af4a5a5a0b34b8d86ba6d4b1353c93596ae4bd8294f32d336da164a135e6b6f99c5c9a98235c4b5a89fb3452836d9e6b394595552d331559b97b4d697398bca622b1)))))
(br 77
(br 136
(br 74
(br 31
(k 7 10 0x4b932d906f488d231cd92a33364a7480a728484318e8b0c735cc27f0d730a5db2a518e314079b793142b24c69d99adc5562e4cc5559f0f4e8cf324d76c86f45caab160aa979eb3d22b104b8bf832189735cfe1b28516e6b86bd44a371037b24a34d10a6ca66661226f31c48a5d9ea3)
(k 8 13 0x10c510b525d621bd3aab0b3d7562cf09144837a7593811565898a2459f3f13a3e9ae4cd6e404995a9e4145019ca12a5064a742ad3ac72d72220262dc51718a430536629d9c95996ccccf878cf0915583189898d93335ba7419e919fac6ba69012e6398b26666785b98d8a850be43c5faa89b9af3308e22c60d452f470975195527d4a25c6ba7e674d2662f823d1cc52b2d74be0cc61fc554fe18d3e470613fb5c43d4ac74c89912e48ac425d06116c725e1ea5678d70c75518e4b97c4e90a17c8663d9c2758e1030d09f98e66d7a894b0c6a590ecf5d0d74ba3556d9))
(br 88
(k 7 10 0xc487b564724e0db0f9493599b04a9cb487887ca5824a44a4dac10cf87b65399a887d7494b052d1329e94224b1733c4b9672cf39d5ca4db3522848d44a399f2d2ce1e52950cd4c592d8b89767d54aa0378694e99cff8b25a07fbde2d3b172024bb3d4a8b)
(br 81
(k 6 9 0x5ba74319324eb6480cb4404cfae8b5276526d06f0509bf07376796e1b27f6ba2c13c973d89d2640f631b8a9425b474ce964bc34b8a84bec7)
(k 8 14 0x52c628d72dc816ccfc59ccea398a3fa7c55a8e30660e9f4b3fb1c9c8b562830a840daa163b3c5ab167a5d13a11ca1a5867dec4e96a6b89d50ccc46cfe43c43f56a521cbc9a835d124ec3f562aa9743e362de20f1771197b6cc4d799cf419d4a6786c9fc5cb3c5299e47aa86cd9c6c834d35714eccca3afa14ad9b39fc408d20f54acf988892744493b3333d434b6383245ba0e96a50878ff3152852a2543010a7d2c20cd3315c8c920c5446216d18cb6ba9acf54ad922ea5a62508878f4830c71e9074b52b3d162d449d0f5acc4508aea9452c24c194a240ff4bae88910c529fee22d4892e29990cc610c9f89b9fe1fc315d5a863a5cce524cc2626726867218feb54cb653e79))))
(br 108
(br 134
(k 6 10 0x10f2e62ad3fa38c73fdec6b93fa3d2c1c481aa85f2153225c4ec9d9211cd75aa546b818ceac94b89d264b74586f35cb707564942974083ab4e306c3ae675a397c4cc4adccea330ea3da5d8ea3)
(k 8 12 0xa516e296a5639e41ec99528a1e264e26222c7fa1a958e950b70869f16e4d4995354ac73c89385f22d8e14c9aa736f4ba952b0f296d5a1e2958e1613a902b92e24b52f2933db284c4a240d7652a53c83131d4614ba388618ec98daac309020ea6115550eca81b086112d23a05416249240411d8f414ca952b0902366a98ae4f21ed46286b91022dcd74697251d92a3094cd6e2c5ac5164fc21af64a496cd696794f9490b527cc63c91c648c522f129713f55b1d2b1906751e7e19d3f12d49c4e7f0144de276beb2a5ccc1325291cc6183373390cf22ad4b1714c98229611d0d315c833a675f25c8d92f2f03a984fe1d4552fd2d4a7912e262352fa8d8e2b20d68698ae48da7e5c4d718e6b9fe96a51aea30793a8a7a623edd5439f8b78dac5171d))
(br 80
(k 7 12 0x338be51b1cb796f3c94619d3f330a316f9ca5a7963b3ca38ce4b828e67e8c67e267a5d1e58f1b0995a89ccd45d5399ad2c5c575639499ccf4f213a8b58c5c6286297429692790ba2fad85551b414a445c99a092594eb48098b492068e24e4ba2c3c94551b1d9f0927ea5a8e424c513a6293c18f0913e037317899adc40a5c10987b3c9d080dcd326d07ac3ae2752fb1d470d)
(k 8 14 0x17dae9129d15998b04127bad74894e8b160ccc3c94a5371652e8698ce4588b14889ea554529b394e82c6861fe633560c3c5893d4a86aa5456ac491a2943163319c8b125ec760c6c18b454887907d45ac4a198a954ec640ff454c602678a562c243065228d513061a274c58c8af9169ea745c87f5193e2dd2ac50798b92ecf84862d14c128616e9562c644c59e2dc9f62c26928520219309031e36a5a5c04f20c9a3c6462c242758e878794c87915a9d648a532464cc67a18cad29697014a90f08b3cc65624cc4252a16e95a48953cb142048b84b3d0a031cb2a0572cf8c85cb3e122625ad2e02791724c845408cf16f01458cf0f6434bf0163a8c8c898969b2a1e8ec051945ac49b2d))))
(br 65
(br 74
(br 128
(k 8 12 0xa51233908931636cd1454498b09266335560c93683b3cb1d5a21ecd1e54b2d0915596e19a87a948c91967ad418f6749c8e46aac62544cd09145c3cab19ab71fc440ecc60f31723649cc588a6a63408989e51b4c88b4cc2bc6c1cc763dc9c3162297062e14fe3d9671d9435bd17175285f27c133b9a74be938dcc723228f4b63c6e49d4a4cccf49d473191d56d90d9408611ecc54c8cf2355611648a8e1226f33e4e470c58ba4e5707b0aa2e8a64762a5d4a0f679132b55ba8414cb726231436679179985f2e19e3143797266b7111c191d2895fad9972234b67c9c33d56458adc6f2f472382dc52c9c8f5b0b7d783724e472deb62f0b18772723b3eceaf)
(br 108
(k 8 12 0xaa91c4bb1462a4f471655664e314c7b78558bd57c6e8e2f04bb15275295c22c22cba91529fc56c31d44f613e3b4c95e2c7590e76722d7a0c26317c297474ccc717017932a146b1cb38b6b035523c9d570d05d605612cf415a96722e2f08e9f93f2871b1615361b4b17d1c62696cf5588b2ac558ba0e4822ad2240d9d7b1910f998c5398491163feac4c66a6295c9a98b170fe62a5cb3ac63c8e659cff27528989fc23262a7e2e32e23d6567939193152e3b04f2b846e8e5f1b92e7b5a92745c25ea26695b0dc47b38ec4ba2d5e17c59d9715e998b3aaaaf67d8c8f272ce2f857d9c5f1b88b0bf8f23c5c2670d2a91a29693d1c11e96cf11b1d5711)
(k 7 11 0x44401b8c77f0a1289924755c9e23330998c866a5b33132b58882f4af48e34a4917b2d16121230d0b74cc6415e1e16e995a85a99b971124799c4411d2ea38b751c5e2bc247610950a5cb519242542b73db1418a3fad48b857156479398aa1093eac8e044d548f275584f12723aae965449ccd423c9e6645a4622cf)))
(br 102
(br 99
(k 7 11 0x10d27c21a8521b356ca64679011a485a1942ad04a61a9924ea1888a180ad432467a12809a692264c99682d59e998889d0692ae22cf405421599a90d42a642748d1fcbe1548e8d81fd325f0aa4745aadb22316e3d86c9fc264a188ccc565bc6c9fc49e2228612cf07f6c8d98c8cf1fe234b0fe1fdb2731921fca188ccd5773)
(br 69
(k 7 12 0x5b9b47f09aa462294a74048c46ce3f222a53392ecf0911d6ca0a19399c4461a7f529430a534cb4528c94a4a58da842399e44abe8b012222236f2c608b3fccacacf1f8a1ab62f08d8ea22cf2127f528a55555d52d1b17c5711123a194be235299e8e2952e08f672124350991ab62f14a08b0d4c95c529fd6ed9)
(k 8 12 0x2ff4757888b656e971921292392933b14d2a112d80867d662225c33e4eab2ddb24246907180a84268d249eb3110ae08a674c92e2c667558995bb66e64a4c500de4e3d33b6427e2fd1db297033b1652a121250862a6499ca622a504cd6ad94b932b7d5a0431519238534962ff11998ae2bc1e532555574b055dfe233323d6e4e15c529fc365095fe966ac3191125dfe67470e61b31d44666314d9266af2588ea22b9ccc405b2316227f15e5d2e2bd5b1cc2881a47388a658a144868a59a49962c45b24ce024b111cba7e4b488a0269167848e6d93f8ad6e9f)))
(br 60
(br 165
(k 8 13 0x4452d15b1b89659cf6d90998acbf732662dd673f83727847511d5ccc0baa56c8467f238b52244295e062b52be229d09d2866a6bd6aa788ccd488a32b5bfb64969f232a184752944acb0962818a94af6c83161247057b3c8f2706e2f84c93e7f23c5c2b89f3fa2e4b415e50c258b7f17e8e97258c5023d452e2fb65330b9628a52e5b27f23284a4e0ff11133193392e3072717c2649133d9c7e2ce49d67a8a455ecf15af411c5a9fd3213a50b6428c075612d80a6404647889729d3d911085a8972d91422856b011b21fcd90fecf8884e911488b54cb3cd98c850cb488942b580eac96c706d43c7f8482848f5b1425295c15d4a7f8085f232470b74248f5b0c623b875b8d217a9f8c95c2f4b3ae53e4d51715cb7529fdb21438f49cc725d9e8b)
(br 158
(k 8 11 0x8d95f0e1331b3f96715c294ff1b2a333b8b6434a3a6484c516a518a6cb246c8b0b666329ae8c5a48d92b667c9c23a86989fc5784ccc42aa454a21e36afe9750b157b090cf638c709963d9cfe2d53309963a741fe1e43e621b1ca961c0dbd1baab666a2842642b8fea54593308f5559d3ed95bc44133115a8489a55a4d44cad425add421114e9fc730a1c5c45efa5be1e47cbccd3e0d9b895c366e23febc1b23398d6c33cd91fd4a5f0fe2858e12d3675e7f5bd9d1701)
(k 8 12 0x84b14d91fc286129388cd1c8cd9cce15e50e5d2ecf12e5946ca03352d4fe9f27e9384fc9c963644f98fab2b9cc9fa72315558491108ed92f4203676392cfe5cc65d2e0d5b399c4272e9715af426aa125ae6c767d8c2852e5c469639754e54d10293cd62e1325eb645345b845b37117a7f8e947284449316cadc23c9e23330bd84888ce5098083495c43d094f9fdb20e2a12bd9e8b2c631480b1e364246298f1ba38b1880c6d8f1105614b0962af4ff2f)))
(k 8 13 0x5b9562dc2e34399d453e28298a9433ecf3f45b64b398e2d66a545350a5a896f43e6a474c5b22644c94a12f0f4fb658b1117a27cbd42931a282ca928b2f54a0c7ab2bc398ec364fe2b0b92666212ed91b35b0266ead9529fe221b542bd629111271f87f28a3f8ae96bd1315288d50a2d9f0905aa6a2c93532a1888dac4d4e21856e4d50852b6435ea56cd0ca10a122ea3a95b25f0472226c99eb615652b64fe2844892d43db2a567d9d162846d142b522e4c4508bf2e1169714245e87af238731162d5567fb3b653f012120b55ad8e2f508b5888b50159fd3e099286ce6707fcba5d7b0962811e964fd1c3fb1c9f2f))))
(br 88
(k 6 10 0xfe8d9ecab11706c9566a46aae229508c9f5222f911244de315293642667a2985c92b51468526aa95262b99a92d62c444b44a61f8944814cf27f5cc652ebd)
(br 108
(br 74
(k 8 11 0x11aab11651822c39a845e8d55d04519471467155b2455af4a98266a35325c7b5a81fea32325c2353264a2c0e3590eac962831a666a3b51818d47350458bc81aca35570d1161094c8bd33558ab26689049264a3459fc264bd5a983265460be992b33317a430e6998992f48239559c6a212eb507b31932a306d09697ce299aa94710ca8cccc6ab07fb087b22c552ea4c9fee22ca8b2cb1b4ce7aa59a84098c3da94214c62f4e69f0634b9513da8d8b11)
(br 81
(k 8 13 0xbe8946c7417d1a5cc441ee8f19286ba947a88448fa5c41e6e2313898e7e2242df3316f159fee27196831d1c0eb2d159fe320fa6326611cdc0e23251263a8a5cab888132259fd8a71165318c512cfe8984a7c13371448a49fc631d57251c4315e7e4e42326a44aae22515651923ea744fceab98c8811d4a10a1a663a88a26128b26e236a21d48d04ba66127f158911d825b759aa5275088cfd0938a05722a2711332fa3412e2b2acc69f05ad445d2883ac26b28114bd584b17c468b44911214949d49d0ea40ad418d3e40a64fb0d)
(k 7 11 0xb918aa493264a844253e286a545a631d17243e6a62c44112bd31d562134718a434b85bcc6398bc3e90d3e2ac39a7c9f2f0226968b528545723ea952e22c634cc71071a89f46086312c96a2ea2894f8a514a4b8448e32d4cd3f5102de4744a2d4a1fd3f4cd3eb7889471654f89f25c8bc189fa3d2e322144f8feb712e2ea754fae61279)))
(k 7 10 0x5ac4416b194257a2a25bd54a896ea52d62279064a8e5a1424cd042dd42c906d24a81b2ca6128ca744252a254fe13d28612424f2bd064a94b588a552e2d45150a3fc242144f84cbc2d45acb62224612954f92d08996c4486a120994298c7388911051428a1a3c24f695039a45290fa3fa6431a6e07fa898d2e3188831b2496a22991921cd323b42a7d46c5)))))))
(br 128
(br 98
(br 59
(br 75
(k 8 11 0xe6536672114658a12424a6abd4990da43363a86867a86128dd0412cfe57d9ead82be9b2146f4258d1b41c646795b6491d56e3229628acd67892d95115ad06361355f56b4b0336fb5b5a945434a5d35434199c5c57d6352ed22faa9d2d363f9453646cd8c86d2c6c8b11b24312ce606ef6a5c86b610d84d8c69e12307af69e434b6792d28aa123a8691d4465b7114b27e3a2b325908cbc84a5b361b69094c464a48445d2988b361b5b09b52d2a2e6c1c459a33f114b44373f75a9d366737)
(br 103
(k 6 9 0x11914b8cc842371ab78a0ad75620ec6041ad4f6952a6972d23a2442534bb2d14a2ad682145bad2e331710d515426864212b2db18a494550c5d2108ead6ba23a9546cb69737)
(k 8 14 0x14b57b243fcb436593170d212986a22a1ba89596cdcb3a5a33521cb95f297170a9649172970d50cde6612a9159ca599b173022a4ce5942437b59cd70d57cdc5096557953192ca2861a534992676b2cf2954b248da664ce6a2652911ba5c5e8a08150b342aa561ab5ad9ec86884c34f62130d15284d14da0f32149cb7d9e5a5d52723b1b11d8d888c364f4b09b2c6de9095f0a34b9384b143b8dbecf2d5a92d142d915e2cf7196ad44865a7921a52e4252d5f4a6120ec7557e4e4262e6d0af2df2d15309b382ff5da5c364e7b64cc4a6893b34868af6f22e2371784d6c66cccb7a672d0e643490a1b6919b4d998999cc33886b355e7b26eb7375084cd06a92bc163339ba8c27837a55462544aa0d527b0fe0f3331fed22a47fada2e2a41a666a30added334247e7f9ba6d92a5)))
(br 65
(br 74
(k 8 13 0x46c8d4d51d26a24f712caa7d7caf90f3a886c25c62253c734ccb48699a9b9920ae21aa12d46e8f06eb73d90d10daf944579d4999458d91926737ba886c4697174bd6c64a1e297112e55b9b82eb3388cdc9b8bb64d6c8e12d9b95c3cadc5d437999332ee2e1e56faf26e1b29091c5764d6d4a06e4703799cdc4dd762b823543654346e8f24248adcf634eae96547d2ccf933011a3d7347a59eca399746cae1374d43b9f998ec21b336c8b988a6d2f4d2229382ea23271935b2390d06d15f5f2d12d93a2ec90bbd7c3d4a0b7d7cb42ecda3c93ac916e12f5baef5f0f289270f249eba28e47d5a3c134f2b73d88dc24889112223399a6c4d88fa3d2d2f310a15a8d64b45ac4435a8424abe96cf)
(k 8 15 0x6750d6c06b94a86132f0c9578a6a35b21924b68e4714a6711a6b175432111125250612a550b34a2a9a6791b4ccad8d9a6d2cf22b66d15e3649d509ed2f10f1a499a5ed225333ad8b08b36367b361a294536ca4665a49cb72962ca5f1e0794b9d49919a4bd36e6a110dad94714ab7266b9a5e9ad914a4b88c8cf0bd846f12e0dc673346b0d89733c8f4bb292d3261a1ec9733d6aaf90a0409d86b25af23845d42813389bc343366e1bc50b26b64719a22ea14099e9a48479067d7c3d4a07e6b066cde1aaf16790852d4329264d6102a13c8a1252812959a673d94d29b212bca1129a589698c9b8fd4a364af3ab352ea90d95c95e4e826737a694b1934dad91cda2744f09f210d20ae1e1b47350b354a21250c84529521d5294086d50b352e9f))
(br 71
(br 74
(br 87
(k 4 4 0x5acc40ed42a50e618c7697)
(k 8 13 0x28731047468b503735a8696cf0a28c85ab642ec8d23a86be26aa6b64a6a8467d0c364a115b535b24f3da3697170a1a195f0a1cbd0c763646ca34f6970a68d22d5b259c349cca691a4f50d7c25b315ad2cf64b411923d7d4b3dd6c364b506ba5a861a22259eeb712eb5f96cc45a86b50b3e4e14b43c315ac44262b59a82961e8d3269ad90471d88c93cac886a9b5923d2cf65350f07b33e963735a862e444a116a398cd2eb2d12d99b64c63b25a174a8972636c88b82d427b4beac64851b244711943e9a67cdcba99f27076163473da5c21f4d33e6e33e4e6996892a1a1eccfa8ad4cd29ab8aca3248a49ca6cdefb2d8885a94a4bd6c8b92f310a5648a59b88d1e62e28c7b4bd35b207ba699e146cf8ccdc4c8afd2c6e109868afdd65a51988b50d6a367c9c155098683cd2e9a28d0966c5c3da5d4223))
(k 8 12 0x444d94e95ec913a3a8c9615373da84678a18b88895ec929a67a84ae444a14ba8c1a450612a550b341659499cb2c252d508a16c894a8424942c957c84938b52859a1fc5365a25ab5a3a4ea1147a6b664233466a8466c4429735ad8cd14b4ba6b662e1434b04b4691c296a190c9c366be444a10a1a694ad9a5c5c57e420d946c870e1bba0a97338ba5f1e44499a5c5169693d94334f698ad41b26d5099b0d1312948e2966e2b7872d2adcdca5d1d2f2157a041a45db651a28d92484cd5094749c445b264a1ea314ba9c84908c921e57519b662142cd01a65a889b2c915a8d4a9f))
(br 77
(k 8 14 0x84a961f35193451460f30f0f652b26ea19f27a584b99ea90632a52ea307554925588afcc44bb3c53d2e2de322de1f4d4add42d48e33c8cd366e2833133e4e33c6792454acb4d4bd2c5370625c4f187238234bd3e8e12eafda4b2b3e6f2126cb41ed9246d2e21e86cc494da56a3254d12e8112e912d408ec95299e25487dc52ea9a888d19254812e7fbea561f7552e5b110de18cb509f25592a523833c3c33a966e11c6492d87a944849527d3331938239ec52a7d6e05cd34f28107551aa44dcde12454cb27b1466f3a888cc44b68e99d34c6954bb6408e6f13a5299d1a08e6f146971373599cf607937a5c2534704eca68e4f37929339291e52e7b5484b5175d94a8d4f8b70ba2524b164f29713e5b9ac242790a90f69da393c8e2ca794b9bd02a1)
(k 8 12 0x10220592af09d4b5b217b87cdd1764819cea910248ceafa5a0496a35429f11a15f372dd922044099c4d53a4aadc59494c3502af508a5c5c5b86f52d3b37088a969d9b96ec9057d9e33210955b8b1a56ca2dd37a7cb69a7b0a327cde2042055e25a814f9b486a4e1330d848d5a0495969ed4229684dfc3695e471678790936c5c3dadd93312220f2952365a2544a8dc2544a9a66e57508486f69507521a6f4a894d950d121248f26f40a855ecf)))))
(br 80
(br 102
(br 53
(k 8 11 0x4a4b29414a64a6511ad51196a8467032992822e8138840c5d52af14532846a04a9928711e4a906e8f4aaacf75b1926a8f611f170daab4688d2244a64a4a9ec1ed920da813c8594cb4594d2c40912c754d34468c9232d52c94724b298494d43446a54d529a94d1696c10ab2389694ba6a0552468a94a48d2c443d19948af2329ba2d6245a2858e04408812c5168f11987ca64a1c4a594b1669a8d14b4b6a24b6324b50d93c452a4dd2729a1599cc9e6e87964534f245d215348cd151f4b31daacf)
(br 59
(k 8 12 0x8ba3444b044a6ce4e62f6922e5288314a8b0e2549ecc224a8d23c93a95622a51914a5115e49d4a29b4b47c5c3d9528cca5120c93092944aa4606ce58a8a1aa89a6c64375b2b60ec7b308c9294a924a3da35120e246da493d6d633305145e4e22c71183052a2f07272395289b48afc9ca54a449d4a4951317ad83d91c3ca52a9a695c52e6e4268221a8dd068645c90a2e9ba2d1a0ca8126e7b0f69709bca4d246a2d522343491ad54b425e372512ebda3623d29a5d1632cf)
(k 8 11 0x4e94a152234a35f08d92acb2944da493a322732143444c96be24aa0abea908da2c66522344724a67295575b25217a8e2b8aa27ca5a6615e2fd2e8e4719d1a2048d49446a55534d1214098e14b270b29531ec607b23a5440956c7a58a54646a9c417a3516cf11a223270cf9392768d090afa2a9b4b8ba040ec7b8b8615588c9642d4f74b67a546e35457a6e33cce2ac55cdd2a8d0b1928cf6a84bd352b192664959f2790846a9487b1ec125212c22e96238ba253e8f)))
(br 106
(br 71
(k 7 10 0xd663d6767d2c0d75ba5c9c359461ae4e52c52ecb3790c345346b578af155464356a056c66434d3ca044491729b21529212430d08799c33c84d68d60a7c6788686b3bcdd3636467a8e3226e9126267a8e4e060d2ccfab8784c99f2706b33e6e9b0ada6c66428b1451ec43d7552cf4579a55d5830d09da6c648e098b65830d1829d388af3051a95)
(k 8 13 0x14b4b236a209acf8cc845a84ecf521cb886c8463cf6d61b28b5297433c8e3651a5ba5463a4299863ade7a46431d6f3d27335ad838cf59e33cad21e486325523660cae99ade9a790b7b594a16a8322e3a852a2cc2950c22e830c84955291b090a967a6116e893c86eb63644a9199082c7929a24e8d9e67a3652a0b2d6e4e5bd7e42a52b845d168d08d4ac644bc6c8691a5363321679dc979194354629a67c845a93a5d18e45a8c9a484cf1754a48429b1b4840f47141638ada24c14fccc9c826c869a117379eb3cf29b18e1ed3a1eccf6c92118f1918e5bc3d82304265822b59f352b6243c367cf44de72908254f6b78782dd2ac116ed90a3a4ce416f59608c7357472b59f218cd34f2182952e70f0c126ecf4695b212433d0dcd9d2a16e958795f43c3b96ea3c66434d13767ae6145224dd0f6c9371170f60c36d66b))
(br 96
(k 8 12 0x15a79254464d60eac90bb4da964248433e22955acb44a8ea1d487cbc5668e11e6b64c855a25a64c843a9e41d4ee9552c949494d468267692b6b3adb3946d368a091c0dd434a74b995f379732be6f228aa8d9a94b43c7701b54a2f2ed365d26e2748d64a7216e5154d9ba361e6b97887b3c5baec5351a13745aed4a5d14d4951a6b9087b1bc5519e649c4364b99a8e60cf179b4f68d145649634d4235172d6784c94a8b309dca682a8b72e6cecdd77354c93329b394b6225153111b4d649ad2b0d)
(k 8 12 0x4843c92a87d04678cf8796d2ea4ccf62f3506b33e6e297314a82ad2d6a22e14667d166e2561e8da694d11e751374c546b52726055233d313882ab3d024c4cf19e1170f989c420c8f67955329508bc3cb1a6622f0f9c9b69a0d622d2b0f24eb3cb59e8d9ac345ae9a51e621b4892625f3a86d2c521528a5928550ca20c6d3acc48925a2bca2c2489ad8d904f57c869a8d1315688f2e8a3928979744da8c92ab615a7515b719884d98e5b69733a69ae8a9d11a0478ea6d9e9761216b5689ba698428a96a6cc222c8d3697642a528a1528b908a92b29ec9e12153454869a1b48b274b592d6c86b2cb27849c4b7024a0c9a20c770de849ec31d56a697ed6a998a561ac9))))
(br 92
(br 108
(k 8 14 0x484a889587d04127479752a19e95c296798c44a596712ac2c3cb225445d462048d4ae148ca2f5b478baa230f98cd41f48f2424c4b88a9a6a8ca6c852f2d11654aad4a15159c54dd4ba60da452d351fc9b4f953315ac7412f2e8a59b40a9c0954c09b69b0f4b4d73546898c44272cf0da9bd6e6a2673732b0fa6a352a2b6951d4814744a931a589596c456b0d09b4784aa361a2a23aa7c40890dc5174fa1b370634f886b56810f29f4793619e632349b3bd2d6a10d60a9a9f06712a8f5282b4cc8baec8314d449ad3e8d14d3c87935ade1e6345a6a293c74909211ac25672909f71615446879234d6c128ece08b9ad3f0fa1d3632d5)
(k 8 13 0x2b54b4852a06f4adfc473102ecf712bac3429e7b2b426d8e5bcc52a6b09f5a89f5283f91a56d352a8f13e4aa421b452da49b96e2958f4d14a34a7921e9d4acc55a2435f01fcdaad4954b690a53f8badc53b31869a412590d7e1a0973fad436a420daad4961aa5b4890a126546d86a54568daa524e4d89b3fad6620db1d0bca86794aa322cf5f90ab69a7714a8c8529de3a0afa1a8d3bcd4d653425f0a25eeb1d0a54b96a25da721b3749e960fe8d2d6ce774a95f5c4bc9a41a55152d34262b53bc7642c11311b54a25a26751bad350d2944b69b254e95112786d6c868a5cb64f315a83b89a9dd6a274d74b10d9ca1f2f1519692d4663a2ea99a5a9786833e5a4d21a9b0fe4e48f679dd6a95608878f33913631851a262e67ad42d66e8c93587b05ab11))
(br 87
(k 7 12 0x21221290d9cf2811320f27767ad420d120ee23d02895ab3448447a36325ab040c266a1247ad89bd854b998989128102d25a6c3839091e4e306328b478a5090d6d4a8b0adc84cd28d167512d2d4aea43253c85b95b93d8425d2d9a893b88ba7421ad584a9a52c27e974d549b44864a4668a89090aa5162a66e2a5373bb04d6c9)
(br 150
(br 96
(k 7 10 0x162470cf23c9cc70c93f91731162255921167514546a563a6b14a1e423aad6210c4663a7523aab5353e22d37131af99f274aa3c2353e14b212c5362949f479a42be7f649362be7f058da48783938cf14d649b423c8b3787f33d6fa5c746492a1ac21e0d175fb380a2c923516232c92428d35e0c23490a4a9bafccca5b3e6e77)
(k 8 13 0x20c23e3ab553428ed649d1e2a63a58b3c4186955a944786d0eb45494d2334afc851d3b8478b898d3e639a4c196749ee20fe8baf9dc0458fe5d334ef0d0fe8fafe154a274a1a32cd286479341e52a18f831863230767909dc4a81ae3b895490f12b1da19b459e421fd3731ec231d47a1a969a5c4548831e58e75041aa43ca6d8e5ba4e9508f3f863a6cf2a515240826cf2c70c74daa6ca0f31b147bec856a5292108354851e865f4db1c99add274a93499824373afaff332be2bf4b8e8526bf6b90dbd8e1a5a197550f567f312a1dbece939de62c9))
(k 6 8 0x792242d3454eb2464895305560c652e2ec928693846ab4787d23d4526e43d1bb089563d3506cd03cb3431cf2cf6a88d6082874b8b88f30642cd306bf88b262c190c759277))))))
(br 134
(br 98
(br 108
(br 145
(k 8 14 0xa58ff6f2535b0bb9082b66adc2ed2b1719f58eb625577372fe14384a7f2e15ea12749f97614b64a9a97e1c84e5ca29f11a4e84b67b7f56cb9509b56e5440515197775a8cfc5ed761095ba3436a872e28b874fed65165f219b9aca88fe1476f1ac50ae4cbd6d6e0a89352a09a95ac9614a697098b9630a151921258a8c253f35e5c1cd7b90d6e6e7719287af229ab5236a243c4872f79d184a83f9d546b523443f2e975c9212ee6e544a88b764c86b6d7)
(br 75
(k 8 13 0x952e44a92126ea3257aa7526e205721d47f09b98d120ece29f518634ad445c8b92e94d4ac3c29643ad92d65e6633ebdc8466ccc137cbd464216b5b66934464bab92589b895334875b15fb093f45e5a4845193f58d6a50a166f331d9dc35ccd28e664de8e45c9e99b331424a99b5bb18908af1091da8cea425435f0c91d52a6695b90c641d546086b50c6af0573a8c6a31d9512049099a7725cdc9ea4266c3f2e8f1512866e878a5d34998ac509164256c22ccc22337add8c2b7171d6967b4a8c3dbc2979d9bccc949331588b472673f1118c9332ea8892e6f5b66a0c4645a936b64a66e0b2815c81fceb371720c63acce6e77518752a34d29a3acfc2d69a9a98d2a9b)
(br 68
(k 8 13 0x2d50f3245a99287dfc2967b3591d66a0c21f51c4851d45aab9176668ee544a33351e5c551183ac89cd625a93d66d614309978b7546233716a0eaaf6490f5fd210f66b41835a0cb55c86aa3283222b504596b252b3113a87a422327b358a3243190ba13a8d35c3d725452f222a8899a75511388d324866b1523b850d4666a39b95107b41c641a6a2544af4683bd4532b513ac94ad34324969925aa541ad3a5aae696324b91363ba54de0cf4f1dc1de5a465724b6db6741860eb38105197783acc84ac8a898f062357b110e2e0f025945bda622146b507751a86a34d9bcfc6a82673d35d469a5342a34d4ac444a895a689588d2d6a48425506bd25e212834ab54256969fc46321746b1765781c579d41065d57a845794b2e93f35add935b)
(k 8 12 0xcba3c6a96a11e3fa7c1ad22849dd935b0d65081d51ea35aae45e9924254b3595b90a0c2d410642c904deeb59909d70613d484d6c9af822c84addd466ad4278add2c88cdcd6c994888ad4a5a52152836ac3c4e86b48890e5d1e52c2de96454192ac99893f27f290578b99793c46a5696b512a4f54b9996d32f379f89552e42c9050e05613589d9885c99e430fa69b41734d22a5e20c479075b66877518994c488cfcaca2f4d4a92f071509bc8312a9f8b7ad85bccd3fcbac75f01635c771beb6077ad82ce259c50a64754a89395cb39dcb741d2d922a5b10b54a9140ce3ba0eb21b551a5563afcfe5a16e9099ba3094a84835488ea53699f8546d33f1422051b21a6ae49aa7e22e7fa6a549794d90833a6c336c6835495f58c5c9074b136431635089a296a15c9acee49c66a13174ad6e327b))))
(br 102
(k 8 13 0x24622a52bc26622b50889a42b612a5368a54f8994a44ca532140a842beb644454b3e5a146990cf243333d81ff76cf05988d6c96a99b8a91521799bca533115a867a047121294921424e24a9ec33d1923284c5d2e27ea310b33084d8d33948994a494ccce75b33e6e3b509dc44aca2bc94c850228d3204ce6f295782be6f299f9ec28c4fd5e599bb3e226b1653493357896abca5a524a54a5652d4ca86422642b6b54b532a18c92d0b09d4a590abc584a5908a596aa49e921a3a640cf36acb295283bdcd32a1848a512eb511994aa4548ee1dd4b968a98c92927e97252cf5aa642953226f2126769069057a59ed522973715cfe522d24b56b632533367a862283)
(br 106
(k 8 12 0xa35ec3c25499a5c8d9bc4406f64d96620afabd93310a39fa1f1926628e7f11b4827f3750c444fd0f51c66a2a926243e7a2233f17229f7552d533123254c3c297339894b889b52a0774bae44c52e444b4cc5926d03ddf52e1bcd66b864dbceea951cb436836b25228797108d2a4913aabc35af65e5057b2a22ce97d96630f21e57992914a8bd27e2549798cb41223ba5d7b5111a13196d1ccf4b8a097598cb5936551c249688f5e867cb52307b54c650650451a644192f0a321e5ceea932e5b90f29b195ea225ac518ae5ab94b85797b090bac257a990da4889925a9b42ae51a1142b6ca772e31129a3a82ca32979d66e244a50ee97928164da5d1ad06af6493719e950ee4aabc2550633cee9715b8c8cb9eccfac83ba5ccbb3d728502bf5b3bcfcaf6483b8ce7b5ca442bc6b1b85519ed609e9b12a839faa54321)
(k 8 13 0x2945192a2cea53bdc42ce52cfe4d60d465854b90d7c28e62132a3484becc49b4717f988a512e60d466d2a4ef3d0dab48b0d7e7e57c45f13a32a6afdfe6225c22e8f3692b312ce1b51f3fa3848a3c7312abb0b49b5212e99d4aa5eb615c0f636d7e7e6b14abb11e26662b4d1e5a5d5172435b1312986b9786d486b729c0841adc9716126e7e7715b479065492a494ade149b3b9444f642988519dce228f75929d4afa964b8770e26d5bca6caa124228c7614b36975064dd251299093c2bab65d28cee0714885bd2d066d02b8ee8f5086d4e85726e77489ecd6af))))
(br 107
(br 108
(br 74
(k 8 14 0xbd2aa3aa225ea5c2a646c8856ce24dd66aa484bd0bb1148c5ea233196aac173515669a27e969a62225a9f898d448b592b24d8771fd534d29a9893160cd532222224ff510be4b983355ead412dd1d667e2be5ad6646045ac73f48d33594d411299ac8bac8e6b5138825ea291cd4ac8358c43e956a34d408086ea849a19ccd49c84cd44fb4d6085469a0db75ad84f497a69835199831a6e7f3727f2d88a344c94d51890a4698a8c51a36be0ff6729b0f03aa5e7e0754bd7e62a316daca7a88aad3603ba8c8b9f8991177b9897c6d24229a491d7528786345a5d52c9)
(br 90
(k 7 11 0x14b1770f156918b7a5cfc2e53e1c5322b64d1c53612faaa631d14d40a22b924660e7f37054cc581a693f2eb51acd6c832105448629a5e7e0ef1d129ba9d6624c44be7e4fd51a6c842528ed452e7112e235121ecee5fb682fd4444a044f88c25cc618c88a24be0ad3e23c44aed03739b8a90548e3514b93727f19889a49789d0b2a5ca498cd485ba810c869a752ce12e3dd35230f73fa8a0572a3)
(k 8 13 0x565451573503eadd920e2c755dd46496955d34559924c4bb3d0715589fc75452e4ba1694f56ec914b4daacd72f040cdd92a315213a9a8afd1e321945d64275549752e1d4224e2851694b5129a9478c9740ce754891e137238e31910aa9449ad56bd24629652d573fa384c9c4b95d89ac445589f2ac5e2ad772f2e9232a25353f88cdc215224b622b928a28b379c8ab0755cc8e7e1836948c5ca6f4d87cbc8486d4593a1353689d3dae41d4f7914892313a4c9ed3910a488a34da89194a44663a2f4999a8652df3594dd45bd2d9ace4288fb4d608ab0ea429c6c34b359331933f48c32502888a8a5c4bcfce22533f1c496a9b112fdb4919334b8a6d451144cdd468d)))
(k 5 8 0x4650918242cb4bd4451a48451a14bd2421533751c456ad5))
(br 92
(br 108
(br 53
(br 70
(k 8 14 0x1234e491cfc6098125375a6c3c4a53925285c08426528535455487ca50a5366b815081554238cd491959488ac933c4cd54285057d7587d370eadb56a24cc42cfd2d88cf4608c14d833b055650822ca9ba88426d16713a90f165b5aea5669aa124e59c5958236cdcceab13fa6aea466caa9428c115942a8433e6e9b2463daa5ab210a69ec8513a5087f5597c445512849da6a3c31f4d3f836aac444da9d47c9c2eba7c183fd34da2a513371b8306329b0da218fe9f1825652936a84ee22c13d16154fe9f2221fc4f4f86d305169d0aa48e521d67ea913a304da1ec6e27a856e3052d0c19a94d222489eca1b050b1963d2c0e4593d8889ecaa0ee3f4589f3f814c5d26a29aca84c1444da95)
(k 7 13 0x75275291274fb540414297c42a26969188baedaa0ea6ac652a2d645b54954f88bc8c0a2750a2bd0a311a5c653a8308919e6e045176a23aa264e2142fcd62e46417e22a9088a6a6f0aa8f1bc9cada12a8a5b174aaac08f9c829ac9b427552953a8288f6a91b65212db591f3121e9694d45e465f0ce969ec54916cf0ee3d82ad353e5bb05aaa1))
(br 65
(k 8 12 0xa8a222aa340abaca851a8513ed51423a94d03b914f651cbf3f14255b3d1a19c67d1daa2155515188ad44b88a21585536a2176a5d3632d52088514b4bb54bb2110227ea6a362243d2d5e846db42e8c7516a8770b54ccee7b04fd77272b8093674da2ceecf0634da5c8a137371179a8548dd5625d374b031dcd472baec1a52e0fc690cf1fa34ee8b2f8a119e50a3467a33112f58e1aa910a96a88b00a70335ac9b51aa114d9a8c24892e812aa4d65a2a23bc9eb601eea3275ad2c9cc669a465279fc46c695)
(k 8 13 0x11abb1199fd1cb731c45867428a16a84282ace26d4699d6a29b110814bb54832112e354544fe695aa8c468999bc8a6389122244543469652e9505da7daa29ab521e2d64e4f0b5559514668e156419b8d51752e5f137508a12b8b51752f979082fcc42ee6e55a24063258b2b5a8899a04851fd7a975185dd2c9f99eab2960f74d33d571725c2f4aa2ed1a15414d768ddb896b3c9ba2e93d6e6a06d46ad4973fdcc5a8a106346ad62e4beac4646ae9b0f2be0ff4d87c5c33c469b4a60da5355cdc6e0aaa12d4ae0c6910ab469652f970a10aa46aac5095e6e21e59156758b83f91a594b97d2a8f02ed6c0979790b3daa27d2a03add6b626f2158d9e56c45b3ebe28c8b2bb5542050d3643191524b87f259744fa551a14d4097b12c9b6a89b8884a6ce9b27c844da54b7a664c4974d82aa052f1a4753da8d6a77)))
(k 7 15 0xbaaec2349529576a122e4863245d19468c19d419d1a9922e4c93135dfc98dd423d1a28d6a099a395c6727b1741a165a0c427f839b98c266839e8a8d6e971788887aa4b51759982ba2c8387a5412d2e2a48509722c2a4c19ba3375378a94d8aca836b26f7542a86ca152752d35115abea337527a0ee8dbcaa2545478cdae5a20c45cdcb51374daa29788c859ed5))
(k 7 10 0xbe0bea198cf412141aa424319adc257a0969ad46a903ba35524f48c88154d95432115251c259ed516a508c9286ca297411130908f608af9cccc4d542286cb294e929034b05562329941cb441abc206f60e2815197b069258d7373b840c9d1947893c251941a859ecd))))
(br 107
(br 108
(br 140
(k 8 12 0x48c97a8ec1079d594ba3cb44bdab359750f2572f6449826bc194d29b555168f3f05cce6be5b6ea28e9f2d617e8e5daa65a27ca6a6258aa4a39830c627ae4535752f96217d7597db5533f8ead45356ab28bb358989828f25d6257d65536424e45ccbc918a4a3d8227287ae52eb19a87f25b4d1ac919820d7559fcbc4e81c67f313051e25b111dca890ab94bac63abd16e5497a2d72f4847648c4868e9726888da454d348e9839f8a3a685c5494d3f94da3a5c28d77239b8a31834bc5469b4b9fc7452d21a6879b2921a3cb572c5)
(br 132
(k 7 10 0x146544c1a290b4924622d2eb909e8f2973f86b46860a34b8a6a98cb49887f23512086ab2347f4bcf52a4dd0f0d69ba471d0589febe59495a1cb455a4625a7f12358a352f355caf4509464fc35c8ca113736b24919424bae41ae46648259fd2ea34f93544450aec64a22326620d68d11b352cb2d91a8d2a13f2313b0f04ccc53a12b2d4fa5d7ac5)
(k 8 12 0x237851573127f3712d4b88d25aa0aa556b90a95c89f8b91573f9eaa44a890a94486c34d5cd465a236878ab9792d51ae44f6b65542a51787a5ab9a689ec6e62959aad49a9352662a3394ceb62a333a6987306c3d467f3d9b8aaa62950b9a992a224b92a29aa569a98cf61e27f3d27a46db49e94d5cd444acd65abd1375193f07fb3d352a254a6c84307339e93d4865b514b89ed6cb92435509751822973514acb49f96e12a97a8cdd6a485372aa1bcadd452a16399d44a8cfe6f3d0a32a66e544534df674acb59216b754bc58eea2a25cd36432d12a989372a2b3845a9ac695a6cf61ec5)))
(k 8 13 0x16d98898a568f2d098cf65a12aa8a7a858ea74319430a38ea7a51262634a88e93f235489559525039d1c3d95e7e12a4fae6624846d1ec0e66d0da5eb73d50860e7f1d1219fa633d8887f13f6f05ce14da4949f8fe95098c852b6fafd94073c3a566227d5f9fd1e5ac513a028e3a852f6a3193c85ca152d2f51a2545cdf425cc998d74224a987db42a25d8bbadc8d1a27c774bd244c6de1e4a95d93f12a4bcc68f2d15a4c4914e86b4f839d1ca2a1e0f2a99090d2ebd628a9aa44fcc18c9e44dca9c3e2e5ea3428d722249b54ad44867a8e844aa4959682d3371532d99a5c9692d9eb249088eaa6d24640eea94db267f833195b10f96cc62e1429f109484ba0ed2a975eb1622d5))
(br 98
(br 140
(br 108
(br 75
(k 7 11 0x15e5cc842e4961314e92c6ac96a3a585ca8e42bd24266a8e336b63da54516b63f8b9242a699a1d4cd1a8bd334375b1727fd09dc90ac614c472ba9092e962427317f2288117fa8af4f34ba382a58366d8c1e47ba3d2cae2f521152cd2422a59a2b3fa0c0fea3a8d5212d9ba9a6329a7f2a23ad6c5fcc618ea20c6a33ad1d2a9b)
(br 68
(k 8 15 0x27c3795b11b4d23a5411aa34f825a75215ea3ca694d8b84467f2d2d6a0d14b992f5d91112a3f12b73c18cdcbd366e234cbc9c0f327a6dfc0a63b490f20fe9f2751ab9028c5ea3f072d05cd2e5b8b14b0ff07275169b37a894d0ec97a464bca2d2e9b3703f93a9f46ae493a461673f8f317061468f327a6a56ca0cd93d34c488bd26c2a6d16b66b09fc1945ad8af07aa31e48d359510b7a8e5c484d73724266d6c7627ca35c92d193a1146694a9dc29b63a293f9685453abd04aa907fd68af1fcba9f17a790a0d8e8a2e5314fe5a95a594d152bd17a2369b2d90854c759a83)
(k 7 11 0x2434d51450851af4f2b915b90a0c09fd351a9f5b945425219b8a922f4b26f214192f22f4b484ee2bc4712a2353f171215466e7721c8c669462b66b1362b65cd3543214081dd244d92d50ae4358691d59a835481071ba6d6c242a5d351e11f4d23d1c3a94b25a7f3369b2725a6688f3fc5d2a7b)))
(k 7 12 0x324494bd051cfea31db4aa44a8c9172850cf358eea951cb42be3a2244bda4b39214191f3fa3ab65151d2bea2a84145174f88bd1552af171988a3d7ecb2d64851abd2d0bed244295e9d0a3a4c7444b7a12ea38ea8abd28d44428592a55f4115a5157a96cc45795a51ca9153255e94796c85ab09))
(k 8 11 0x13f21f2f0bd2366e64a1e13f50cdcc943d521331373f50cdc4f6e227e954db240d72fb4c3d3b5101eaa67a2a50f5ec842a75e2a454c86d25c4cf49c51a4254ae67f2d163147735e8b1d6c8d88889169aca4297969510bda8a445457b2f9191116741af61e106a514aa12421b50f50a7c2852d3b93f48d06a96689d4b49b8774b8979f98c88ca44867a253119b82b965174ee7b1063ba5e7e4de46a90ea484bdd96be12f8313a51e5b712f62744852e85b292196d7e7e13fb2add3791a559309))
(br 108
(br 106
(k 8 13 0x27f5f4444aa434125e2551b6d07a51af4b896926395afcb460d3e4d8a90c148d3e7935a5e0434b8579fe0cbb51c7412b8762d1e2bf210975086347e0cae2847d48454a559e0a34853e4aa3d7620c4a93e145528d25a2553612ac14f9e41451a20541268793ea84d74d2722be8bb04cfc697a0a4abec112acfc6a344b821a5d46bdaa921242419214be544f946081509ad6e04e3ba8caa7d12a908792559e2549b12a8f5d97549c5ba4f2135a369a26228c95a6e1c30695a6d8c5d696b49212435513646a569a7996d946099e2a8a1c697a12a22c4f9e44ba571a8d31abdaa85ba4f4b24e791360921ee357546a541364d11e43c396e4c6ce57c60e0e4f21a6d6c29b213384592c674b8371673cd2c5ae5a2369b214189f82f52f3fc1a8c12da6e2c5eae7553cd2c4fe5ab082be2c26a6c349028da6c851f47)
(k 8 12 0x25420d2a8103bd9d4740c844f946041d9e9a8f0aaacf4d4c507653162634b41d1d2b1122e979462ba87a3c171a6a3cba8115f20d1e8d4acd40832fa3cc5ace40e569a20c52d0785a391111f47aa841b3d31081296513a883104814ad36ca1099897c20ca9a588f58b3ca1a620ba96a1eb10832f91687d2d1e979aaf4229551e6ca55445428556cb2d9a830535359d53e114b2cd458cb4ba8a3916ab3f45888a352f548a5cb46509fd46223ad55352125567e855e89f4bc2623eaa4ea40a8d6b1d))
(k 5 7 0xad11d4b50a2a46345e2217a2d74796c845ac459ed5))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 112 238 (0x20000180008000200000000000000000000000, 0x22a402a2222020000000000000000000000) :=
  (br 65
(br 103
(k 8 13 0x2a72748452c24e10a32a90a0bf354ab661a12196a1a813856a264909219ca95caa11356c84089ccd51ad94a969484e13654a18e99096c9cae63a141fc3fa152b1138440886a6a81033d9d399aa352ad95a8af21c6ccdc87c5daab918b2bdaa08d8c90d26a23632479b8b1a1f358b83494a1251b6725b0f93a544d487a5532465aac76c893cdc536432d72ab44281935d4aad6222548e92ab56c8990c6add588511d5ab642556b11c78ab5788d1114d56a1b2ad869cb650d91b3195685764e9511ad95ac743ee92578b588b57060f72e51aad13656d242556ad9a98d92bc6a9cab39647290f71f1611943d5b2715ac5dbcbe232d91aa4aabece6b1b25a90f2d5aa729f421ed94cc36e6d1)
(br 82
(k 8 12 0x103112230f222fb11124e2550f2d5c89512136c354249c3ca428b53b242a48d8f2595539093549d314aab65a29b2121e43d4e15b3d3c90f90a2c956a848556ad0c65a9927d4c63ad90af908872e4a09e65a1e496a1c3647996815cf2a13661f214087906f1b8aea328a4355e5a622870f215d4628cde05ba9d9d1143c3d522ce31b646ca125343669a2f9b8266123f4dc4cc9ca08f2b796a8445d372b85b4450ec922e319af45d372b91143848d244c65b095bc3d2ac5)
(br 152
(k 8 12 0xe54747b24e7d893a865a3561f6b32e53c284d9a0a5b675b850b24d9558436da84d04fb1ab0f0c554862b254e3156f2db5e4c435921ed8a57c5ae5d0d07b64b168222ec98e843d2ab710f4aa7b1731dab331b224297c3c969ed8a0b5a0a3ad9558afc44b8d2c53a22132c7255b30f6a84b4b2c9d2b0d2ea49e2242888cb54eb514ed50872dd2a57ca7066873685492b6514b43ad493887b3c34f6c564dcc2b27b9458a3656a0f728b165a708d923686bedaa088c9d2b0d23a2225b21443a9e5ab5028d124cb654ed5121969ab12196d752a4841a50ea9167438855ba54f629cb384d1a4668736b159353)
(br 159
(br 100
(k 8 11 0x16a6ad9ca11aa5a8a70d95aadc68a36da23488c764f0d127968b531e221aa8513ab48b9aba872ad6b116885ba4e955097c5098a284c59384a91c6f6391912a8d086ad6223555ed1029b63b0cb6cec5438629a44e96162dac57892870924586b1a696632ad4e6d10e315722deb3e5c2fadf260c5af96405b2ca9ebeb731c5b95f3799896b143e9aa12b2d62c449694f2d58a535ab1910e638c7538af688366cea90b543a558b1d0a726f895482bd0f674dd8a2ae4f0db18a712db3888a1cfab52ce132d129cfad516eb6a4f0d095a6853d342547d54a1eca09a88a1d6a26f4d86b16e67b)
(k 7 10 0x23a9090aad2d4d105ae3b196897c22243ad5a21433710250cb421d6aa7c658a7b08d2d431d5b1d0b92451a14f4b8ec35b228a6c84ac453a3656b1d08d2d5b22d6230d68aac21e22205b2514a48812d6226cc745ce42578a3173210c6956cd3632d5))
(br 166
(k 8 14 0x6b32448495475b2ad1a212a8d6c89d485930d394a486f2dc4a98db2d511a0ce819b8d1438af0a75cb646c95e0a78ce0d531f857e4cc68d15e876a84ac3490ada14f218cb54047d3a1b338b846dac635392d07e484a396d9c0d36796a223343b1592222d11921b28db6a6a70c346cab4e5559b4102a1047b2a9f196296743cd139556344a708db6c342ca0d361a7aa65a2bf6768c25bb957e9e869642425d436cf4b5386c964855b886cce6ec56484e9b31b0afafc850f32659d39b185391c89b9c65aa7b)
(k 7 11 0x2d4d102163aad2d5b20b588c35a2ab384369b212786c953a4b443a82889b30d5ab2486a9229e2229ca36cb54578ad6c94224ec91aa364a164dac6c9aa2dd9353282978d946aae1a11b0d12786b244ab5413b2525592a1088aae6a72949444af6a855cd455a3464aa41b28d54ade1ad114253daa21c43d145790f0d64b14f75b))))))
(br 81
(br 83
(k 8 11 0x2d4e113a5ab2454622545b21ed8e72b546486ca35aa1196a896952691528762b24da0958cb54628b69ba1e35486b1696c93dd3462886aa5c20d9a6a547288536502b53edaa10ea910d3ca549b887b5a763ec86a54c689063e0d4b09562dccb60d2639b9b450839a558a354a112ac52d9a737f739b90d2e69bb4e632e327a59ed933f02865a87a558a70872902b56a834850c3d4b86a548684da972d2d9b2b529654834944a59ed2ac502dcd30f9da226cb559331)
(br 77
(k 7 13 0x23d0d16ea13ec6c90d648fb6a8909f6d536d345b88f3ed0e0fb43b54da1f69ba7631e4c3edaa648b71aac7b586b28677731aa31ca164e0cbf3f1aa21cb745d9235487c5c6a992871aa4aadc0b61f9447d97d6e1aac943b1ed618b0f21f930955b9ef739d8c51aab512d52ca22fb26a73121e10ec91933111164c357213254c3c43b258a2ddf6a51b22b49bb9542cf)
(k 8 13 0xd50529be4e5b94c3564e4b45f439b4435b2a90a60a6a562a7c27e70b253a7289d9b34d193316a833d1ad90734683d96f7b4ab24e55093738406e2b92a8d67956d910f9d9b2d5568c900af3f4696d3e6d09fd78c7a584fadc16e239985d2a50d27ee74d9b9ed8a6b05ab655643856a1c6a846a7c45c4b70ecba1ebac9629b69a3dc6a95a8712a5497c889c25093b2b5aa15d43b244ee4e10b8352d0e9f629b67e22255dac0af9787c5c43d27b59179de8c062d96d69dc3e2f930c52c4a5b556a21c8ba4e24ec5c39bd4b64d4e6239406946aa5b272ab59e8f)))
(br 153
(br 49
(k 8 13 0x6095a22f4b62c3c5698209ad2d832714ba6c5da2ab07ba687b6286a98baf8b82974d3db166ec91824754d4858a364d1117a5b161e1a21b58b1109f9f94a939215bb656a25a87242cb9598bb145a5a28910ea5305929b096d3527a59372b4d19ebec879aa09552b2464a96c509fa6f2e3244aa958243d4b19764c858a5b96854b243f14d30457e7e9bcba6e5b0c1928b58ed644a92d5282dcb69b5a9a2274b56acf49a8a8c36d263e622a77f9b86ae4c5fe1a11a6962d374f4b88823991afa4e10d1788e791ae6ec95790d055a8a5b4b4d46a85f1ab512a260c3e966b02ad6b0d9e85aa7c5374f0da59e4534ab57e5a23b3f9b8a8abf4d2ff274de97212969b8be4fc0cee7970c588a1b37c98ab12d62c44969ab212969bc36a221a96b044da4f31173af896a35413571e5cd5fcb90d5666f4d87a55b2a7)
(br 25
(br 150
(k 8 11 0x6c89b64c44435933d13fa6881afc8462a7e087536e69f1926ca554a2d6476e69f60e9c364c990890a9d52534c11314854ec94a857e42c52bf3f2426ca9429b734f8a6dfd0f57d2ac1d3860992262c99e842d3442d7e42a72a613ed95294d2558257e7e2fa6f2eb714a534a8a95925344769b4b23b216294b0b74a9114754d4f94428552ab60cdc4395f2ad4e486d25e4c52ff4b18b21a68afcf4afc8429b7fb58a7aff1c2be7f21d364f5213d8bf97988559f6316be3f15f4d9f7971628ef1e7ec7)
(k 8 14 0xab29696c113a5294b4ab24ac84faa70da589bc3642c518a639259094b192638c13266f4d5061b732ea52e529a91748462a14fb6ad246aa724353d5a82ad3a5056ad11f62d662d52f85ab24c53545d61a62d345496a9bcfcda21ad1172d5192c51aa2629d628c53562e2a45b9ba3c62b322d4c5356ea13ac9192c5a69375653d9fa9cf6062d7c879396e0649e4fe17d0f4b1933d63a6c69d3e3c8c4ae63cb1e7a4aa9d4a10d29ac94a9633726a5664b0f064a5493cd61a62993325ab4b60c449a8c98e8c90553dd449ba4ec111d4d6222be6388f8ba6f4da88d53449f608c723b370f63151f17ba9e69604e51b0fa6b540c147d2e2e18a52ca746d361f351aa0c960a7cab9b860c5d4da5c352a56c478b598c74262b94f88d3252ad50be2ac9fa7cda18fa8d2cbaaa30f3dc367a2a260d2c55cde42d9))
(br 41
(k 8 13 0x9f1374fd3e6b05b9cd9213e8d2de6e1ae1ea711a379374a5174fa3c1f6284fb58adc39a7c4f9026f4d89f45c4f983274786c163174081452aa7090a9502183114b52a9b5b85acdc0a1a8a566f4d384cb937174f927028a6ebe70adf1e0fb5b99763a6c62942a71fd4c0a14f992c5a5abe0d5afa35279b86ac3e2e43c2898e9bb24648b762a84d62d4b7354acaa6c9098c759227b116a8a130a316d228662c91fd7c6a8a5b15920c54aa845a284316bec91fd341e69690ca54e7b0d19e9622b445d275c98244434b65a28d478296c1182b924a6cb451a3252b0d06d6c982ad358609ec44712a0a3a4764e9a9c44092ab71223494a10d6cd353f68a354eab)
(k 8 12 0xa51b23dad44dd8214e60a658a2654aa109bc46d62145b4796118e3ddcd4e29536c909893f2da9ce2ab0b5314d56392527e60c75a22d4d54f9491256898b1143814e7baf898c75574123b371ab0f4ad645694256c8ecfda2b11921b2a11b23edaa2d45ab64d5b9a9d3e2d44cc34d504dcc54ec94a8509f63f1aa8796b86dcd8e3543561a4dcf75b1927dd347dcfda33d0536d69b142a7b997314d6aa3ad9af90d1b31d9b89514aa6b644688d8eb14628a52d48eaa6164f6c553b265b21))))
(br 169
(br 41
(br 125
(k 4 7 0x4bcd14d9164fadc678da6893f37)
(br 83
(k 8 11 0x2dcd50ba0c6b53cb245a98a4ed9216a50b642c94286b267a276d9084cb58aa12126cb252a364a88c7714ec354c92ec844358a79b4a942550d5289f2422be9dcb52aa550822d4b2121aaf8c69da5592c116e0a5a565ac5528d924ec38d5316e6511ab5f2433b5a896e1c3165b7318c968c75f12196ced933106cb154a0485736ca554ac512d61c31a958a1b2956ac3d1a21aa53644a8954f87929252d2143db29552b1542284d94f44361e969e423862d461e10f6cb165a950d507f52b14a221ed931c85934d)
(k 7 11 0xf71ef4b0509ec96b3e4f5f09bd343258b174f8a68c58ba7c72b3d425b2428b837982b111158a435f43e4e19eb524e2b44f8ceb946b566f3b15a435826285291ead1a2969b30d1176096e2dcc70b790d3d4ac587885364689314f96e5b1115bd7c52a62630d15bced6a4345f23d17262c711e8699ed116e52b15921e421aa590b046385b9757586b243243f902a59084b502a53cb15429b)))
(br 49
(br 125
(k 6 8 0x36511053c445353153b64bb2f13e26e6e09988a6d6e3654e79086d950a3165a65c53e1e223146905f29f0f111310bf2fc3ace85b984b53653e1cb687)
(k 8 12 0x4861ac1052c866ec516e295821b30d6888b8479b96ec110e2556ea562c3c6a94a13ed522e5bb1662b51172425aa1e622651186886da4cf689210baa562b24675675284aa9690a958a3543658a6ad340c5a6a55b2a514a4343654ac5a6862a641a4d932a958279879694c421ca5b48d59896c1e6d211d2ea7cd529662d95a8c3a1d3d06ab06424f6125a50f8898752c5aaa45cca5cc54a21d8a9f0aa609730dac5a688918a5adce62959696c4a94507b9092aa58e86890f45a1c3693a956a83da628732e87a558a690fa528a694b989f445a946a83eb54c5a694b9890642116a52d4c53c886b049692db9a96afcc49087da8a1a1544c8ba10cda3ddcd8b4d4ab6592a7))
(br 125
(k 4 6 0x29c3448e53a1c53a6e5b096a1ece3f)
(br 83
(k 8 11 0x29418e4ab658b4d1326082669a9562860902c53956e0b99ed2a9bb044ec5ccf6994ab154aa11b2354a5b484edb32d25b7357e62b5069438d916e62c8422cf2284513d8694391ebe1b2995366e4249ea435f052b14cfd7e4b3729b0f9d8c50d54b6ce08ed598887a558a6907d1325d1e53e2621ee9ac54ab6462a86e614b0925f6927a534a5545274acb48489dc86d216ac72a293a565b7318e132a504e8733e939ed2b5f0c5a6843a7cc729a9552c3cb6c9)
(k 7 12 0x62b24938315434105acc64f2dc39bc21c6f64d7c132ae9ed921430d3153f3715f43cb56895a26e43a543390e9f62cec24f5d6496a6284696a9f5096c6c9a20a564a2cd1238c921a8ea1e2be2764c8468ac64e19268cf46a9a2b18b8d9052c8542c10285621330dcfcdc4f2702f170a52da1ec74f863cb43154b0f1f8c52d462b246497c435a289045942796c90f0d987887d35432162a9486a5a64b056e9b)))))
(br 57
(br 185
(br 83
(k 8 12 0x69e5a955142558b49142324c59693b51156508c9356ce7d8e510e7bd149ea4272d443153e4bc7963d254b69096a7d42395563548e8d96aa5592c121e0e5609b3791693958223aad6cd9d560fa4da946caf221d212deced51b22c82da54da21c88a554ac5649f632497a4205a3da940b4da9f4ab15434d18a354b398a855a8d1558952bc8891d65e5f7911d2d65a3552d3486ab455f672224b45152b09b3a5e2be42c5649f612ac92d4e513a4bd2124345a69673dd2196b15433f1aa2d5921751571d6cad46c9f63645b64b545a89b648a6cbe1ec54f96b2ac629e496c858e2d416752a858b2d096942a5629ab0f09b8e89b27b276a896b649b4258ac94a9cb31)
(br 77
(k 8 12 0xa505e9f9fb1c6297f0a5238bf3fa6847afadc3dcde0ce5118a50a644c8ce9f1a22953eb79b827e4e638c55b8b7af9443258e11b2109f60c64c95b8b71466f4d19e0c688271a3831a29993850a65ee3269fb144b450cdc4e2629b89d332732e486fec74f82958a95344868848f2a562b1c7e1aa9e9ee4fd7f908d11fd342c6b24353d97abe2ca6ac869a51064c34e55090d395a22948c809d1a9f9bb058a995bdac090a358ac14f862a54d11a26f13713a7e4e7b8c539404e8d2966e9f2f262b456f3b14a3248e35460b464e242c90b5305a2795b9ee63)
(k 8 13 0x689e462821b679f912d123a1cac93e4fda32716263840a856e06294367a6944e14f813ec560c64fb09d62b250e14251068c65823159287c190d39444982d50f246ab4192870ae6390e9f3685b92a4f890a7e5a8d60b14728c5192c72dcfe25415cc73684c96582c54fa86d618287992d511aad059d0ec93680b62dc679ba7e328d60b1425413546cdd2d608da9f629caa19d84ab24c13942bc8d86b4412b316c8d160ab5566b)))
(k 7 12 0x18a50cb4305631918ac905bb048d8c99250d7c5bcdc649827290d68825512d91a2c156aac648d1af89fa5450c5c57593373d88b192d10b168cecde8f29a2d46cb26b20b723a4764e767a4f43da645a84ab6592639b8af8d99ba949babec91caab27a97c440f3596893f5352b199d86c8d91ee6ea127aafa6ec957a9c25b679f8594d55ae7b0d4492d4f42b4a79ea2d4afb))
(k 8 11 0x1fcd929ad506d4389390ead67a345c8a2a1c2390da596e7b0b74dcf73f62b24364fe3652a72893c35a212ad956aac2d556314939ac93a2e96364d19e8892ce54a94566feb39ac628cf6891d0efb18226f2f52ed218a86cfd6a304558f38d29697da47e4fcc111a354c51aa1ed8b6964a1c5298a79192314a2b269a13da2b267e953488d2d23586e28a8723b255e2a4569aa8b1aa5351b0d1572f099649561ed3f469ac14aad458a5da54d18b3f869e408ec55291913fb8a9b4b2bec391c9fcdd921acb50bf0d55a55b2a7))))))

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide)))) (redAt (p := 89) (hq (90, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide)))) (redAt (p := 129) (hq (130, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide)))) (redAt (p := 113) (hq (114, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed5
      (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide)))) (redAt (p := 128) (hq (129, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2.result
