import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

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
theorem closed0 : ClosedState 112 238 (0x20080008000020000000000000000000000, 0x828402822a6200000000000000000000000) :=
  (br 106
(br 128
(br 135
(br 157
(k 7 12 0x2431905ac8633cd2868ca642636f60d7ca181af0624ef2c10fe472424e89f135bda4d822f719db9dcda1218cd5c60921d59ac3ba4d3337132af83db04c3c6d6a26e53537d584bc3a74af82d98f0f1b46a9c2dea1c6eba50d1ba993d5844c94d2af3d3c943199089d1332671298b066ad713d3c95d428bdde51b30f5b090da4c690b858d91b50a9ebe0c1afcd666b7)
(k 8 13 0x8cb0449abe50c9e8ff53c5a2c0f260ade1a90aa75b139a985bd355390c6c9b82c58f15485161173154c868b763cbeb64e45baa7210795ba32c78d915236b50b79582dd16a56882c54ab7234f2286afa9513690ea82d645891b5ac650a0f27515a44c140d23cadca2c669a2b60a4d43099a6916e79121a6c6457750a9a1b2fad82df066b232b1916a795890a4cb6a87538da0c4656a4848ca156f5f50d9412137b5cb74282df2f3726e978486a6773f8989dcb749a2ef627a116b786cbeb757))
(br 125
(k 7 11 0x5b9e52634ccc8d855eb677232a79fad42ae0c777b784b55eb6770b582a9e5e54d498d844d053d27b0d112605699ed2666cd0589fda226a4d4b34d11199d756e4dcab9dc9a8aecd4f2b74e8cc9dd1b12f3b89ba34a19e8b3cec4a94258cbe33490adaae7729e5e1892bd5ca78ccfd9a11c13f97cd6ce4fd55ab9dc9a9119fa9d6b39)
(br 140
(br 144
(k 7 12 0x13f2bf372b219b3fafa84516569bd949597d4c8c6cfcbda7f455ac6697ba2c6ebe14f2b08dbd90649cfe9b4929aaf8a2945bea7b5f9bd5c3340fe8dc28fa77b3850b5cac88da4a9ca2a6ac682354345668b2d5e7a47c380d7a746e357d5253516bb3ab65a8addf40bd4f8d46d153daf864d1b4527a2caace1e8b6b16509b46df68a2d6c3df5659ed5e6f3b)
(br 159
(br 155
(k 7 12 0x1612936366c668a140842d7e0a0cdb0c172e932be0faa1a4a9cb4aae163509ecb48bce244babe0cae2f34d5a46b96c2af892b9b52622230589a4945366a28974dabe0ca495f52542a705f29b830ee2b9af5f368d72da4ef68b2be5ed269b053dee9aa2a232b)
(k 8 13 0xa702d54e4b9d9cc4e96e9b1050fcab92fa4a145254e204aea1c191b28a491ae539b6768b2c2b785aa36a756ece3032f2cf3b8284e60b111616bcedba2d63a27739126304aed70da264939e89924dbac7066276935aa7a4548d9552be76b546a9f0e5b1163343aa93673b89ae0c4d49a8af7bc1a2c49c6d2b09594d4bd178305e93a489388ebd9b639bc2b8caa9b39258829455bc4557ad816f11ada4e365144e6934d9589ad6c49c6d2bc3866adc6e96c02b4e99b5597c6c88a92a2caf36830c6e6cb75bc408851724491540e351a2142c915515551ee356aa79d91516ead2b64ee2a11a8892488a7661a2a066a0b553c44a4d36575f))
(k 8 12 0xa6b44a68adc154d66d2418d5ada54d30e57f1b45b3860d9c306d38728a516d35fa4cec2bf4966965a2caca0a9a1573ecdd412773d040d365e2aeb58dd9dd1422d5b4d9bd9da21b1b6d9c469422de1c5b9692354f5f165c5860d7c3d975cad36f657c9903db36f705175bdd36d630f6b058b354232aa6eacf3699dcde9257ca1831d9460d266f7b14d57ece97d6c57cb3abf37a1adf3b9ac54c3b16336775a6b60ef654463655d834ec61e7745049d5e6f4d6885f55ec3cec9bd3656143c0a654d0a75795556f0f3b9a8af1a41f8a7578d28d20a33676a12ce276cd2368d53905638c1276cd19a60a346b905639e70e5b13a4ca0a0cd4eeacc1a6866c1466d354226466c14abaf74d3ccdc534993c882a74409e58e11b97c1446e5e1437b5ae6f4d669bc959354c870eb65aede8dcbe0a65537a6a0e9339)))
(br 130
(k 8 13 0x68d9c1a25b53e1ca293bb485a983695263614f538acbc41ccc0d5ce6a67f149b5ccc093a9de5498a8c14c672779b8978bdcbc8f8763a6ca28d15385a67ea799931292688c288d68a9ecf1b11b4eda221b119bcccfe27e2bccdc46663bcdd375f29246c2369f2de6d5fb38a4c6c8dcec9da375f1168da0d4e56c9cc6c4fd1b2de6c98d7dae1332728b66d253b9bd0c29249a293f4bd8e1459fcc42254f1b0a14497f3c87b1cd9723ccebe525391498a8a19ca8c1314ea86934508928692143491137b3d8afc442d6576f79b4ed2537339b8952842373f525428514950c5444b3506b7)
(br 110
(k 8 12 0x345828b4ec5bcac9b94230460a4c9d6891195ccc9a95fcb863a867b1528a4ee2a5144d54315c082637b9f93f4cc8f5f26737608b2b4498962276b7a2a74b2a1a638ad68c548eaba1269b9885b16f5f8d8abd7c2dd373799b06d26916a4cc57e673560834677358a95d27a5756a23a9a9ad5d60ccc9e935afc56b24745667a4f56a4755d60ccc9ec6d15b49e40c19aa6c4cd3f9babf020eed74de762d49bc5499a344c6be093bdc549991e6e9baba641dcc74d8284f283267375b911222c13184d95f81137574c8831576084ccf260d5d6f37a688d0b723e1e7739)
(k 8 12 0x25613fafadd129d0b73a9324ece48690d4d67a4d84ce1ca6933434d58e0ea830ea22412536851fc7f5f5bc54568f24ed333f8894ac950af8fc934946b349ca2a4561a1fc26a6b4eadd5a4344849a27e1ac121a12135c358277356275263049d99add362dc15d6e09d98adef67709adecee8b10d66cfe5ec7f3b97b09d2596b66cf7335ba6f2e277214d44cd21b5a76b79e93916f212429a96f9716e909ac10b215ba6aa727a2de933395cdc61d8eb689b46e864c94335c0d12da9edb879d91b1368da4d5b2b64ee66d71159d8aec442dcec9db351246c4fcb68d98c7b5ca9ebe4cc4849d93b46c6ebe771214cebe57e77611064ee6a2b67b4eebf3d0b64fd1bafaae28455d325b63a6eaa1113f87729d33bdd7c9acac514c19985c8f37b22250d7cfe1d41e43ca66f6932be7f3ba6ca9a6a57c64ec33590cee6eb5))))))
(br 138
(br 112
(k 0 0 0x0)
(br 140
(br 107
(br 157
(k 8 11 0x16caf6f1fca4a464b66e9f07baf85250b4146a9c1fc9310a9d3c8258f69d5ab44234fe1feb29183fd9d579b9ab0feb50d6449ba8d4e8b5538d590a45d64d5ab25b20a214dd1f712155027913516dc4d279a57c4d4c6f04fa81308dd525353da3526c10a326a23a75ba07f358f69d1593693d334bda4a7c06bb7c0ebe0388def7492926095c829fcb6933cac410349458b6d645bc8e23447bdd2416c8b23851dd47f5f3d83d8dd0316c21e5d2fa2d262051b32623535bc937564989035720dd48db0e2eac396ede5ecbdad7879bd245d6f617b1f9ec8297b64c7e5b5385b0ca2c931414b67bb7d7cfe5bc2927f18bac88ba491edf8748ca497b4d69b370a33d91626a8b26a5bb7d7caea1)
(k 8 12 0x55c3790511b5f3f84ed954953cdc103975095f10550d254e26e3708d6096d273f2be20b492ca16e92a79b8ab88d58c5b1622f54d23acbab9bd2417142a0d3ad135dac0aa6f6885e95d4216f4ee0c963d95f0761a5a26f0de1fca697d821743f9e5a33749905096bd0a724d7a82e144be0a1725711a9327e4b5ea0410aa13d8a11425712f060ae234bec10a12e87f3cb452737bd92d4bc284fe5954e2f505a4cded68b0bd4159717a4f96941a9f364d54d97816b9bb7d643368353d9e7f1b))
(br 135
(k 8 13 0x50c10f064b1ec81aae5384cd054d9b8c2aae14f9ae0e6e7731ca745dec9ca064e53d14dafd06422be7731c55e4b03a199755c504ee63d9e5f5b13a53c3fa2c12caa9d508b70ff373c8b7a9ec71821e4b15b98330f5b63ce406b7574dbdb0775a78bda4c5d67a3069b83abcde060a742ae44dc5ec96a74298ea10c757c9950a2ca696a16e2d1ed1ac11621759ed5e6e2c41034fc689342dd55f5b9e6422b214f795b463dbe9e992f6b796f2f787ac850ab4d3a6e11b79c3a069f750a104750e1d4353d7e6b3b)
(br 156
(br 65
(k 7 11 0x12f4dc4bc21cdf064b27e58e93230755193ab789b9654e18790cdd160d15e942b70d12c949b0a9cab8810deb0a86933735dac40cea14e815e89d1573b96e539d45c4f227502bd688abc8cb09d44e8b645af4b78b727ec7cb99bb3c154206b458ef5729cc74cd6c18e50ecf8f4995b5ad2fc394353f371b)
(k 8 13 0x2764eceb5b1361d6b64b292307432933b359493f93b07f19bab9de7d3fada7c08f499da5e31b5b9f93fcb8588999aa7c08dd5ceeb64ee9259b3a9c97892d9d5b9db1c52503ad95b568a4a648dab6bd236c7cd9bc27e8b9792f142ad6392f08d3f8bf3b0236cf3ba49414eeb6a71612775b539d4b622c9d92c81a5e6ecb4a9f6f1335b9db1cada829782d92d234f79b099ad839a86924b9da9c9d921258a15b93b56cb15854e7523e1cad95b15b4ecb335b78b1e5c7b4ee7e2c73f5b812ef65beb68b1161175b90a7f3b6383d95d3b057933c1adaf3211325ae9b49abc8c597060239669b6758c0966f08e59a6d5f161dc1b8c13b89f0dcfe0eb9b2be5ca4a9c595260fe47c1a6c1bd421f57a48d833b84cd5c91d24b20dd3bd5c374da2baf4ea8bbd8a75c4b2aaea0c841647b0b1568b26b919830b37ba6d26d737))
(br 86
(k 8 12 0x40d49292572926b24c26b433c83baf4aa20cb731f321163f309fc5ea427513e4d9161071b22c8da7c9b3f9672bc8b07d4595e6d09dc6ceeb549b442d26d185ba664909544ecae0771fa2ebe61508116a12f4af372dc9b92116a0a6641f4724dcab655e9dcf2b10afcde92246b7ad881524a095fa486bb58b2af6f73717a68ace2bf491655e9a37b16235dae6e77162b74584d7368332e0fed141ade37630930a7da5a23316d9dd5cee46c4983f58942335b96b57cafaae770a14595b8db1cde2dc55f86a7d6c0a119e0c287064b57eb6b5a2c3f8a15b98f1b418a6ac6af849b0677bd85e95e57121cbb0677b5a2c5ba6c55d262d23be0cf213e5924cb28c38350cee6f71)
(k 8 10 0x18d3075726e25a46772dca7a6e818c0945688abd36832310a29cf626457a84d737a4dac4d64626aa7c39354bece33f2f48eaf5b09ee0457e4b4915fcb893c3cd54e26ab924c1fd0aa15bc6c2cf2f66d06284b728357918abc8caba8b3740ed6157918a19bd249199729e6f7b19b4195791d6cf62ce838d8b69a33b4fc33542a709b9faae6f097d9c1ae5f57ad95b46c3f95bcba9c1cd42b7cda0c26ef6099cba8d7b58ed61e4bd94ea19dcdee29f)))))
(br 104
(br 91
(k 7 10 0x2b460a248e835ebeb12b6922673b879e417aa74585ed6e1e1e4ad82a0c27d7227e8207f309821f4f2939cb744e435d12736081a4d620a838d9549ba1ec13f882a7c2e85d538fed709f0bad7a4a250a27293292851061a4d63d9fcf2a1)
(k 8 13 0x9e9579dc3c458d743d125ccc49ead229c41a949ba66d744822e1ea55cd041fa6e1171d82d2427d722ff5b2bd322d4adc3ebe4760a26e9f35c97c3e762d235cf305a49671319b949918276635d87cec47567afc6cc646c8e93b87a242f53b87ae40ee4c6d2d782d249b845d4d3b87ce446c82142771133d2a89dce4893980fd424911baf8c69da254a27646d6aa50ee9f5cd04ff432caa484e57a4c8bd3fa85160a74ca842f506132a12ac8ccdabe63b76b62849c98edd8d93906bd24ff370af98a72b515a9cb74baa6218f4f9cc3e77352720f23a96d3e474449713aa7e660f260a7cfe1ba9f1ba6f09dcc541b4a923763b5f0dd8ed5c6e96a13950954414aa60a7cfe6ad034ecb28c1d5ded27373b8dd16d8e9b))
(br 96
(k 8 13 0x2bab90d66ba845ba3a285616bc8c9ba769ac3cadae25382badd639182dcd76b4ec5c8a1376e29b9b8b917226d32dd8e8c2ae465e461ba49ac35b14397af9dc9ba46526866144994361afa25ae4d4afc9466c344c81feae819eef655d03ad840d0290e3676b987d045385cdfe6e2be771724ca6c8d95f135c4cdd36b58e86520a5089332ea1af9dc29d6a50a25ae1355c9949a93b3495f4ed724c9dc8987cc49d923a494d8690f5241dc20a7ea675414284eebd0ea224775ea348da7663a18dd43d6153c96a8265e461af3b879de6a142750fe4cc6edecf637517370dd2272e2935b1ec3aa2ec3232ae62d165d533ad86ee154f9dc3d6e414414b2c761c6e824d42772c8a10fe77242b74fcdd3739)
(br 92
(k 8 13 0x56c9e896d7d6a4fd614f5bad72ae26f2eb090a4f4c22bf2d5ac749d8894594150c96a253d8688b045d7e7b3b9ac3c3a855ebf6b136b58e82acf5372d44ed423c89da067f236b8bdadd35564a32b615f9ea36767f15f506b64d53d9d9e44f4abcecfe40ca75ed3b5b8a68d729eeb3b9aa2e1f2107f0fe779b88d0fea11859d8a15eb744d89ba6c8190d9689b1fd43953aa9a43d61142dd5ee5c4184da051a2c5bb895b90308196a1a55eb64de06752b6204c609ba9e7cada04eb83087cc5168d81a4ff2d0d72343cee23512bd24687cee8643c41adc247973bac2d703baf4996eac453e9a21e775e90f21f4f9da9e6b39)
(k 7 11 0x9b34a7e136753c842cfc26cea79bdadc8794f54d5b9e85d6b69baf44594e99b0cd45b8795fe469b87b27b3b22dae09db5cfe5b9e437a2e1f5f0f21d49aaf48795f4d55a8b2724089b56cfd424d4bd286639490929ccfccb0521e09cd24ff4321f355e9054dd1b0892a90a56cb45690f1d4d243e729d5ba843f84eda454cdb395bb7662b1))))))
(br 153
(br 83
(k 8 15 0x2aa9c96a24e1e197509270f0d150dacd657cb529b0f15f96dac3061f7b3d95f09ace61ebd0cd48543652be2d75f98820f075f90cb6560b0d8d9a8327df70d1ae2555f958d74ad724ec43416475cb9ee56305af5f12b5ad0607b0473d9d483cbcac2db5ebf2d0ea358a929eb70d666cf75f95cdd424d48ea5647431b5cb646c42a6f2b03fb195b95a0cf75f5a8afcf425a41b1a7d397dc444c539445824349cc469e273113867a056e1e4b27d830d1714fa73491c2306aa8ecfd124749d8c198c3da305)
(k 8 13 0xfb21e2593e27f0515a4fc35f647466982fb2bcdc50860c74f237468c148285f1bb4f88c6d061d460c144749f60a6e6e2b70d879490689e4c19cc442a65a608225829f3cc35f6b71118d9050829a6231b4181b9ae1ec721e376223744b4b75f9db5c43cc711d4dcdca496ee18295f272fb2560ea9a97d067db1c509ba8e9f6b714911268decf620b497d8a4add1d4d8509ba6b25a8195cde229d1822572d989039c9c257c378239d495b5ebf2d07b60d6e5e82de5b2bafcdc1fdae9b84ae5a4ad835f5bb76222a4a4dacfb182471521aed67d95c4f4de70b1c15efe4748e4c61e222b59ec4e53a60a6e6e13f497dade0ab1))
(br 83
(k 8 13 0xa3669395acfc5ad2b96a721425ac3c87ce5a20b1a0d9b2d7083aaa442a8424687d349954e2487854c3eb632e8595842ac32b2576b96a935f90c34a4945ad9852e256f0ab5e1e364d5394fc4850a4ecaed7d532d4682157321098a373fa295b15ba4a7f879cc64959ae4ed6d464b65ad0620cd72632bafcb49da5658d77cf8d73750854cd446e7f1906ba572d131aaa573f2d820cd742cb4216573f3dd7d6a13f2d0b3397dc44466364465a0164c7a4ce632a13853a2731918d8da3a87b44e15a91b086a856a232693858f3911b68c3d5305)
(k 8 13 0xbd3fb44a92ca55e7e819374fe5a4fc2728b2ab45531913966b849c9878d896896b5c1e57b398ce1c35cdc9592d4c5af5f508ae9195ecb5bb111716345195632708693865a50c9fc643ea852d4283aa54dd2630f2931d54c144d4458938db1c1a52d5053163aa4b128243d3fb4887c0e8a5c5039cb449f92d55cee5bb86320639bc48f02a2a867213758d160614663ce44bd8f5b0de41c6e7f1916ee182835c0c7dcfc9cd74af8b57d8fb23b5fab9dc9ca0a2737735cdc4e68a4ad1daf8969ad059b9397dadc4e4fe23a3ac6d2b0ea95e1cde7d83a97ce141b1e229d)))))
(br 104
(br 88
(br 110
(br 75
(k 8 12 0x8ca3a7523b351195ec94ac9599d8ad498b2d1424b5987d460656c9309b9de8b3b8092b4053988a742033b9481a603354c881c3c236770182aa413f8291693b286b2728bab90126b292729a9d4506030588899cd41695123c64a2c044fe0287c1676cd10392b943c935506d226a79266720d2754e42766b29187ada4eca5441fa6d430754d8a9d46de26d53809dc3486d0dab745a4eae2724e70f9d0d633b978d9fc568da2b4f3195e89b119459361de14cd882abe9b25845e5ed74324e066ad512a2117ab546e29fc644cc7e9b2d2a88ae49cdc8c9855bcea5bcb7a2c93569191194596c9380e1c0eb013486d49ade7715)
(br 91
(k 6 9 0x4d52511b4987b46d421014c8799d9dc3ea4d171511a1e47f4f91b1163c87c45517370ad36c8d26cd1162648ea028b21e22e033b3b91d40526a9)
(br 59
(k 8 12 0x1195ec945e9333520680a229d082c3c0e24cc16a31d81aa446d512da1e10f4e9ec8b2231bafb343686d1b84fb348ea02a92d812d2715115a2c744ee369fc06be0fb1523a22e2abd04dd465f0387d9c59492c0ebef711a454266729d8c8e55486ae2a54dec3f8fa2fb7b8ed441524e9ee5e133719dc661e4fc0e545c8e8a125c1a2e7f7b0b191e676b11587a033bafd5c43ea21ee2b93249aa49d9191ba74f60924b39424e769d0e54f9fd366ad63313153dc3e8ad1fca288225a4f1219b013dca37b2b2464a243c8aab7138b1198aaa249ced1737)
(k 7 12 0x8b1fcbf9326f0998c9d42f4938cab454822cde2f8cc049ca3a4662b2319717afe3fd7c455261fe665467640c9f13f3303f0f29f4d859174710a9ce61e958fd1645482c0c9cc44f67f2390127c38a069304fa74e60f27f2dcac499014e845529cbce70ea89ec5088d2a4b2124456326d2f8514154bdc1c5673b72732b3fa2caf3702fc8ef6b29390aeafaaf25508afc9606f7))))
(br 130
(br 138
(k 8 12 0x94849a49b46655f3fa3213ea122c524924ca5caa1c4993caf44989b1167f3787d073379fc8c9368b5081fc73ccc6c4da2d2e2dc0b7259ac3495ebe3aa5c15c594f824a7e62124348af43b29fcf2ad1493c96d126654492908b3f96e892520793d9fc4495f3cade92352d246e521fc32ade9249b08524ca892948082d9e5ae93169203199d82ab5e9297389490f21e5167f2524b8f2b705a4ec3cd27331956b3435c87a3643ea29721e799d8d71ae930e644c069222c8cb5c1a52f01368970b64f4d29f04992f491a94931f199eb5d7a4dc388fe1541e496655bc3c9b98e2dcf3012a2b4879a493b27ca18cb5cfa12cbf837b5c7725e8649037926367f04b328972fadd5a85)
(br 102
(k 7 11 0x14508899756e836906f2929745a774597cfca2945a4945049e868b3f9dc6c1ec8bb195b8794f5bc1ed1a88a9ca1ddc43e92664a9a2d6e37290b78d8c725292c0c379494bc6dae2372f25291d845ee0631e37258ed445b8961dc934b897b5887add373d9f62768524b1da88d3a5d3b3ec472027da6e7b9f8add75490935dd2e24d8f7f0236035f43d4e43cfb5b9ee3733)
(k 8 13 0x1324b9992ad6c819ec6b91ab5827a98e261f4940eb614991c3e775116e3e91a4c424d2f33ad9613cd330db019dcfc4053b56e7e4f52356e1e8b09dd0d01538992ff299993d17ba4abf512bf339f82be7fccaa32912e87cceb6034a5e677f27a25cda7f12eb71328db4c6c3283e9c4de43c4f437d76366d13731cde526ba1be027d4296d1f44460222e1ea511d5a6024063605b0199852636771812a94a8587d7446d3f3d83b9f53213f208630142d14214524ee4950b5d24a4282fa167681cf61e8ed451aa9)))
(k 8 14 0x484a51392f643353a466846b34235355e895cf59a979b94528acd042d15395e88db5d1d4e59b3d8cc444e84453b458c82acf4fb077458852be4c9dc4288b264ef0f3c85f1544593737165349652ac652ead14929255e76778789327627719af9dcf255c0fd7fab87f9bcec35a1470a4d2e9d8a9151277b04b9fa8b2b1892b62b3b1111399d8a9889d485094d6eae1d62211c2295f3ae667697a28a495f55cad5f6833b17d9d93b3aa5e2b1913b12bb1d950a46c8da354a4aca4a769d2771ba284e4f33b8ac3c4e54afb66c0412954e8749446f6b593652503959591364695f56c84a1c554221422ce34915aa1079a534955e4a28a8b2da94894a2d5a5f2ca9790a3646e5)))
(br 128
(br 82
(br 110
(k 6 10 0x99bdc28a859594d9c89c98d5208556d1457ce65365129668996251b9cc442dabe9b8999856f3b21e2654d4ee721ed370b71ed3ba0d7e662a63a43d450ada298986ce4c4b965357)
(k 8 13 0x2535b2d32b01ee5e77add5cb4a7a56e2b492361ed1b9e845da46b897d6cef57869690ff418a9bc8d85546e7a4a4af93994d5e1a8d19a267692d345549414a49f8b754da48da7f4511254d467616ea919a2155351044decf64fc8f45a491b2364dd358a86912f6ba6e8966817a4c43e6e8954d2449a6e33444c55af3b37826732b49296693314544c6d53111ae05ba250b330549233d44d6cf656d6b458d712227ca2a259b610fe6b96e03f8b3173d53a16374941c1446d332de0a9c8774e488c6c54889b4aea5260b3366bec53a6a2246247e9313d43f1240a16ca28226ea99497baf9ec2bf412be9fe247e4dd0f2aa6cfbab89f1fc25305368931fe6e5146247e40c56ae772821d87f3d87b3b941414b6d7011d122e8675f3d8a2a2b4103e94c14b6a79d90d272b9169afa244763618e99cfd1b82aa622b5))
(br 91
(br 110
(k 7 10 0x2a427f454555a54a14608aa3aa2a1d51549821e6b4ccbc1ee83334a50b570a29a6522151a62c94d5d5b09945ab70f17f69e1e12d2f333a826757871331cc9493d4c924d29726a1324714595dfd0a5c5573bc3cd61f4abafe9749cec59505668238aeaeb334b9d426ec5cce0a8d0afa6f4d99a158311)
(k 8 12 0x13388b04a90fa4358218c7f48a5c5167a8885d1635ae7b1b489494347d54a0c0ff378aa0a4544ee7b3522b058790524c459f75709328a28a160b494193b1153a81d4934582a1415305208416365f35a4d2ead1f627e1e1373bd251112612293c5cee0a11b42ca4fb0ea8a9454450b190c4a44c71224f9dc5a4ba85a4a23054191528a8acec828358b0d1676a93ac4446cc64fd7710cbe17e6e0ad21cdeca416fe930692ca75948a2c64b98889306b9de2d7182a152ecd23226caf894a16af0f8690f282b2890c669a852564589dcfc46e238d2163287d159a21443d524889fa45261536d24c4ceda498d78b1533d42d24879262369121e99a1716149a8a444dcee42aa67b3b056d8254c6e8a0faa91499fb349bb16c199c460a8d))
(br 79
(br 171
(k 6 9 0xef190468ea338c9191ba8ca4cb69da5c8a857933152d8374e206e3bded27193d8999ee4988edecfedd0ea3def62be76b54dcdc277152f62a277adcbe820f69d13ba2b06530f)
(k 8 12 0x12226d6a5b15a0dd3dcdc97489190f2414756b7b2421e42d4f3190ea82a5241ba87b13f46cad068523646d65cd8ad96d2e7b8f726b2b2661053acccee7ba6c3d8933dd37659babc8c93725c408579353bc65329d8a843d1a6311a5163329669ca07956c5427b5146a4446423a3636cd82d2418266c6e0a414f720b374d89c933414dc56e67059a84e53f9aad5c20fa750eacd2d4535bb7b2b656e0b1b08d2b2dd60ad220b7ba284bd6ce12b7055acfe331107b428bda371920a2bc28b191c9adba5b3ec62e0aa7b385a99b1913f46d2f0508db349ac563211a5b2df8b82e6dae28615c93bf971b3b2624c4b9bb71bdc5429ef628643c1c3e6f3b))
(k 5 9 0x2ca11b3b92e935acf499c3424d6b3502ba5e5e8d89faee974de6705))))
(br 123
(k 7 11 0x1352872924a4ca522650656d2f690c497254d7e6257e9a28699d94afd5e52a502868b112228d13188d4c94a624456a256511d5393a54365529290a2284fb352220ee751feca2b494d76d625365447369b4fcdc0752acd492a3450e5213238cd4a6a428dad9ac1542bcea4cdee6a7b4f850c54055adcd4748d28db2c854b23)
(br 138
(br 112
(k 0 0 0x0)
(br 130
(br 91
(k 8 12 0x17fadced032d31909deacd64c6b68923240d5bb49fc6ea061128306b18d12975e83fab41ad2e4f4febd1de1426d422538356e760854ee835b4ce0606545c64990d6245167953835a5ca15a443cd6459dd3d3f88b24417432a9606cd12e4a71a6153db0af416b81cf68243cd79789b4fa1513430998181e4ae35d8443cd64bc7b12e9f43e66854481753b4f9ac25f331b22cfe7d08ea44ca508d72671d3c84899448a848e9e4663047917f4fcec246f67b0fa15c6548a2e46284bf9e4091259e4a4996f68b0f29b2f6568a12f6796bcee6e17a9f06b15c92ad13e56b344ed1b5697c8da452e0f76713e17ccdcc8913dc6d0693)
(br 94
(k 8 12 0x5b6bcec6bc6cc2a922146bd86a27115a12e3bd8cbdb5e5e5fc31b6f2d881bdb5d1b3180b5069111dbd9519dcdce6945246cabfb5ce29312635c9dc3e6a0859eb5e322651b0b5b09c4a893b22e930f0892928ceac964667ad7a1a9c13f358c937a49512a2892629ad2446d3f191122bea1b0551948d74bc97c6e33c112f9d951276afd24478df5cee61c43e06bcd448db33491ae4f846f3f7197c667a22422d3bbcd449d887cd51659d998dd26a67f)
(k 8 11 0x1fc8ea33650a99fd425350b49149cd8dd0fe0f243499dc65cfe1fc933bdee6e9b1368c8509fc9b12fbac66ca16fcbcf40f2a13fb34428793fab6935b232578d719b9ad9e931b01ad439bb38bd951c1c3c5ed277f9b92907f5ac645703b9fd437510a56d25af3b12911b42d4498820d0b5144842a6277949fc49a6e63a6e0624c8dd0cc3a1ea98d7afcc411253a661e225af5113e48c1c5ae1fb496706fb4ab43ec3c4588b5691b38b5cef299d86bdbc9b96d6b8c74326c46caf1ece24da4c428ca0d37143c939a88d916835b48e99686a70a195469142893b8b1cdc23b6d2a937379a498a6e89a993b5ad1b9e9fe92a5)))
(br 110
(k 8 12 0x129b2a779b43c0ccea2d6af35a5c09dbf93b4bd0d32136b59d63a2332313626cfa499dc4ecb6265430ef1935a5e5357055c6e93bd8a0a5266d7bb8cccab9573a9fc934d8a8a52752fe4d42bca6f6939dcdc12f29ab92950845973291323e894d0d0b572b6a18699a84710a9794cec2d29ccd4a093e4d8d329a1860ca4faa13a89a8c194a84184ea0be818c88b949194a4d2ad06922c9bab8ad9da6526b713715cee50850d22ad96c6b4f8490d661cb7b8ce45966a1f4bf9ad6f290772773d97850f564b1decb194b89716e0cd2e2dc4e65e8c85bc76be97b59ac5093925f1923b5f2a6c0e1d2f1b1192b89cd4d428b3f89f2be3fa325ec4f95b3b9b95c41891af88bab83fa2e6e770919793e17b9bcecc646cfe9709c8fe368e441a644193e793eadd26bd)
(k 8 10 0xa1d5c26e8631d26a516e4a456a144baae9f2de862dd26a10569d456a4d6e4d881a949b5a8b71352f4fe8b1659487f24ee2143a0ccc939ca6d433709f42885586c64a4aba94bd6ba862f44a6ca4a57a594bd2ad6e6a5ec5e9cc61d5739af75b1ec4a49356a2d6f231651293bd5eb609b22ceaad5b9412b683252a1129a8822cff293e9692b741a1d5ca09164d87d3dc0d4a306a99fc3c9312843f9e4d24d4b797a2d7b0f))))
(br 148
(br 73
(k 8 12 0x2cb372f7713a47d8bda6cb74d5bb112f64444bd5ed215b2d52f57a097b2f65ad5e6f0d09acde225049ec8cabcde1b2119a4f66e294b54bc459373786854863512bc3791a54a2c35d22ad83051ad79daf42b75f45a5e08d3ddee6e1169bb5e76b782c0c88866ad44dcdcfb86825eba12f5d4d6d29f16d5f6ba5a66b3947466d362c68306b4ba7eb70d6e89d963474635126eaf04ba456e0a7c472e9da5d374fb060b330adcd5f61452bd7a16a9f66c44e18c85eab51d0b5ae852da673116e85165e5154f50f368323a4757b5f0b62d56956d06a731c235222b458d1a91198236be91044cbece2451dafe64292446bf97b1b167b41adc5683353bbfa348e91b974891d2254f5b9e64fa5e0b1b)
(br 83
(k 8 12 0x4d44697a152cd8dc64e9081d0ca950866ccc9ca6711257039b84aef62c32b3cf0f659184e71f5914a2951a27cb7509595ed945bc0e1f0d14a5ad438e82f73645d0cb7cedae083ada7c8188db5c76662d551304608a940ea35b05ad64a9a89833b0914694a3057a8b87887888d7d0f20d9a06b1ee770f46adc33506a484d6df0f9da7ca48b5332cd2890318d3ba1a94a8a7a2d4c1ac85b0c71d11ad7a1af63705)
(br 78
(k 7 14 0x9d8f64ecee74850d1b5b1ecaba14ada66af869394dd1988a7c27281ad4235373b98e037aa6b6575164d9deae26c6b9ee070f8681ecee63ccc4e43dc3cef572bc8da721dcfb116ea94495458c88b48c4b88dac8a112e8d45c3e1abd1199a8974de1ae1)
(k 8 13 0x444e905baa421642bd17a10a975bb36ca48c469515ec3e4a12266d0c668fe2149f2456599cdcaeaaf233ec3d87b0f64dd5c9993695d96a20aaaec84a945c3d4a1363dd44af2f56b0d1222a2973f825daec14681ed228e9dc50d225ab5d4a30545116245ae50e3b51306b58f7635b8549495b9033dd6c24aa554a2c9db0457ef62f72f8183ba441dd4aa9a48992c3499dd461e30427f363590327cf75106335818ea26bbb8c14ed3e9713737152668f624492b3443e5e4f8f685a89372069dc3c35a5d82b79990f57d8513f690f75b22250e077702b98d7a4fa5c4ed821234915d526df3ba883fe6e86d712f27e22515490d7adc0ed643e7623b5f2930f0cd4890a833dade3705))))
(br 153
(br 73
(k 8 14 0x13726e9b46c17fbba5c5eade6ae108d94e8327d6a0cd5b863cd4b78da0c2769f9a8bf860dfeb66b46d6e970cd8ed7dba4744f8b78ea6e6e2d466ce5f7110b7af8b79b856adca52beb509f4b8b716e6b418972db76b616f5f04313aa5cd83a9bb9b5bcdd36274ad19a2653b717dc342b51a5fcbf8e26b4f9498d8ad445f61069f4754e24426d822833526d227907965c6e03f3f1e407e7e3ce5cf657cb1abf991222f8562446e7b8da0c06e2b4334969fcbd6cd61222fe6636973ed6e1998da0d8e52446add1d16e9f03c90d3ebd82fb0460ded6e9b0cdb8bee6f05)
(k 8 13 0x6ea94bdb283dcde9a43e3a1bab914d476ae1c369b29f5431c2a9a893517b0f2ee8ecde722079b1374307d98c214ee7b52aa6830d08327dba27c0fa5741d5c9c9354fa5df626c8ecc47095fcd8faaca047d936979bc4427d6a0979e8b58ecae6e16e2cb6ba1952a110a2a454a16573714a2f47bad8bd4d4af9534195c3e1a0b6a50f60f68db35069ba7c5e841c0cf68dc74336ea60aa215f2932f3de5eb608dd3dd6762833b12f318f7498dc3e0aa7))
(k 8 11 0x10f2341ad5e9da645e9352d52e17b352d67e9cb844ad1da8a62818a0965428a0e6606a502e51b5145af61e53422d435ec3e730d11d8c94a2bb634752b9f8fb049233755aa8a9731e360eae10c69fc376af65514ea5ac66731109327d6a334b50855155f46a6a979b8a9152830fea2a34ada6e9f30ac691b5a93926e9f4768abd8c842a3442af44699aa52429ba476b24217b534c49888597e5e1e0a5b2842d0d7b0f91d6c42a6a2a32117a17b519ac3ede4d410ab5a8af44d48546adeb220c9a90342a35532b8690f13eb521e46db743d6b5d11b27c4593b46d3e8d2d29d88da4e92a548857e1f3b5ad442a298c3eb62a30f9d96b21f878dd160aa7)))))))
(br 102
(br 88
(br 128
(br 140
(k 8 12 0x13f4851d2be13b23a5ee28ecb48e88e9c46646290975399693b2432d3a84ba922256fafa532d25b1d42d54a0a3a28949506761b6524b427f1ba493fa0ceca4949b5ca48a17d9d8a0cfeae0d75f4ee228d25a2b78388888cfd219da5ceb451494febe4848dd26761719dcfc4893f9dd268270c545152f2bb3928a548665855514136ce70b3b9f85ee6f3f1619bc542b6b5d543d844e653f36e165e3ecb5adeb3e6435c6a656aa479dce69305)
(br 112
(k 6 8 0x6351b4cc4cca4cbcee54d5b3913f4ecea4fcb49959cd254b3d27268424e2ed224eae0a997e266662c6867252d5c114ae15289c5da6a611a2c912a5272b0c16932d)
(br 91
(k 8 12 0x25a4ce7f5f0f61de2a9fcdc4aebe15a1acef05a4c3c077b5ca53b9b83ba57651525285549a26be1529b9dc49a24c591213f2b8aba527f373bd260a1c4959ac089a48dcd6932664852baf8bbca42c9852ac16927787a3456a3a46d8b878792a6be13a459693c8829dd535f9f8a315f96a949dd1656dd0c74585f8d9379d91521443eb68d9499d9067a1cc459c45f26ebf9ad5a2149324263a2d1b18308596c86fe57c8ad266f3b4486b11132f2d1fc9d9aceb65129cb87526685b8d165697)
(br 84
(k 7 10 0x4ac4451a25a776e838b5c3bb7436a513b95896a7b0f3754a4b5cb290892d87b2da2c924ee049259dc2584d2764b44cb52e4ec05bb0a26bf2d879d44b54956c88a937b3d92d4596f273898d897cfc2233fa0836dee93330495ee5f391539dcb70a2d2c2cb5491859685b4938905736ce6927706099fc4e5eda2932f2f60c1bdcecdb39c2a4d1305)
(br 70
(k 8 12 0x54d5d52482882e746a414fa52482abaa49b6c27720a293653eaaa8912db2cf49e9ba2578b2ca89968dd266a4cb6521294b9dcb48394b78b9c844dae532d3a811cb2971494b9dc6267e2365b12d24e24cdb0f61a4a260b6d27e2da4916692574b2a532126e39acb499e872da41ecb6c6c7b88b239647e4b60b49165a9ae428b5ba4a43293b9112e4a512da9897c3d965610272cb446eca82d244b8da12db28fcba07f15394c2c1493891059fa3612e4924c959052d647a49b19096e5b612763b90549b05135f)
(k 7 12 0xe51ac7b0931eef625a7293aa1416d7370f64b5175311222516a4816d2e2b5432d90cec4b54a25b61b2cac52666949290ad416936b3586b92f2d25a5b526760f796d7c50926286c7374589720b3920ab4882e2e726920a12e82a2ca49059cc6f3a11697b09dc9fa733d0f24ec1dc97b2c16920daa4c1672ad13b4989dd24de24ca49be0a11b96a9243102a4cec8d9499d8fc9d8e52886bd960a934ba24e343))))))
(br 112
(k 6 9 0x282655564a9127b3913992829513694e67aad0486e29ca443b8c2ad9292103acb4eead25b39aac64524a4a867217b92d252215b355266705)
(br 130
(br 148
(k 8 13 0x143cd4748c84e6c21669e8d4657b5d2a22a2d7468afdb4b6add5a56d4150c9dd841956ead9282df5f6bcec476ce378b735ebf4313b5eea3378cc0c50e364e4ad465619d8508732ab7b3bd8487d3cb0a365c4d781c64cc91b5fd6eadaf82ab390aa9f5087b4edbb4f2b667352a29685c6a237a6e58d5d8790f999eef615a63cb533b5856dad0f9196d237a909bc0d19284ca43c7b3e8d7194b6a24921164716dbd9ec6b61146276764583b9e4655bab62a13325dc446d2f6323666e66466aa32ebba5ec69f0ee126975bab42b68ad711b4692554865cca930f27d5bc3eb749)
(k 8 14 0x56ed248c0c54b74ad099a5e6a5464a5455b0779a9ec4ce6b7f6ece435e9246c2bb0b396e89f13fadb5e4a13f251ba27cddc29dc06d5ba7ec612edd9cd3e67110c5ce6ba46cd08c2d9f17399f9551aec718fa11ae5bd7b9c95d5f9d89dd84245163dc9497a7f1b30a2778556c45a767fcf86b8572d9c6f62768d1958e09195513850a32ad541478b48cde509f7325bc910a75bd4656d3b3fe7c235113f86f5187d0892a8fa5719b48d4e9b994b77b3dce6925bc5a67e0aa4e8c71dca33285757c8b71122a9a0c94446f65855f9dcde0667467cfac2cd46170e2cf5508daac6c28355b3ce67e635399acec57d619b8a7e841655a6bd7e6b031351aae248d714f89bdb44dcf68d8d5ae1e447161a88933c9ece20799a8799be655a163c2dad3f33ec2cd4c3a465bcaad9f322876706dc2dbc8f3b9cd262b19))
(k 8 13 0x2a43ace52902cdc52d30a06d5ce16a62661dd73859acee7253c5b8aa20722ad0fe35e360d746a4eca96d86531504b491c1d457223496add252569c9390dcd676102b7028d03515c951c1896ae6bf651390fa969de669ecd4ea0b0d444bd3e673594c449488a2b75f2766bc0c8188ec0c8da563fafd45299293b1454debf299a8c2cec969395ed579ddc411b56d7cd296cd4b895ab5a364d4ea312928775695124a56984aa35ce22448f719dc0e2b19095af6462b7716e8509fc92d0d724944ae4622e5a9726e143bdd5d261fc54c765add94896a8622e5))))
(br 112
(br 128
(k 8 14 0x770ef4d26ec3cf456c975342df0f3d9cc6cbaac22eb850ae3fa96ae0772c9d20ec2365e5554e156a0ec8283fa054a89b4cb43ba7a13b0509d46cbe324be3605546d4b3d998208a316f97d5d1b85051e14ee147855356144c14234ee2c8146abe14c2175538944a965b49177abad255c2a54b3d2ef49978a35a454ad26f5de6e5853d2c29ed7cab94a5d4296ef2da4cbc5a54aaa8c4d8e9234b574165b4199c3415d5a0ae4bcb51241412fbba92a32d65b6f14997d6c0f77782cccee20b1912a2a56b3d119538fc464abacb3d4a9331b60a6928455caed54ea2a4a75a8a4cbc99a84449b60a774687b07b99837cceae57142a70969ec819983dcceb64b55b2a6ad8631027b99d5c526de68ca49ee677716aa7979dd4a5054d16a45cb44bc6c5dc611eee255eb60de66caf3727aa74accd273f)
(k 8 12 0x1554195b2d2c61be731101dd2256dde7e46e6b19242234a9cb6c646429475b4a332d486aa27e5251197911a996672a7292244b1a733d888bbaaa830b79aa44ad8688287924a89bb95c05b25bba6a690a12365ba245a2de6a7b0b4c34f220cb0a45135520a3064339137868c15a5392b9415c44352144e2426f0dbfda53934ab5262dc348c2930bd418632bac4a0e23632c2a492d24d3d58513552c24dd219ece54f33))
(br 91
(br 128
(br 75
(k 7 10 0x2433f2aebf9273315b9095b25b7f63a2c9fb0e157b0a24a4c678e12996c86fe5055f356c1d266f3b12624eca398449064a50515341d947693319111212442b73765498ec9f9266b2f8573566b18d3b23c6c8e89528225431f2f718ecb4358dda0a533b34899cdd19594464d6958884e912bf92c474d23a9ad0b2b)
(br 65
(k 8 13 0x49246c625b37519dc58e9258c3ba8e5aa70214aa77a48519dc82a265b3326e04aa428946a32699690a6b105448be20b3f1978788982ccc3e1224155333159292433f21e82cccd75b2ae252694169215a9ecbd8757c3b94582929476333796897c144a505a4a2319ad88504b8c9199fc442587e29cae638449e6a99a4ff2dc5a2c9497228256e530f1713bc15264a429485c7d3405b4d4a51b1911a22444dc4ef05a48949713bc14a298f198894359c18f6757e864be6749484a6a7ab8d4e5b1b048ca61e2533d006e898dd6d63cbd344750b19a48214959fd3425502dd88842d34f3172429d42151ba528288cf48ea2230e691feca133a09338e9a43cd47114a8515284aae50b8b14a12b1d8c8a96edc65b2b)
(br 70
(k 8 12 0x1cc4890a8b2561ac573b895e9557189572e89f9ec730f685236459192364b50516a24f6931656963648482a451646d3324c188ddb289d4495cf6770f89fc652b116398fc399a43d895ccca735a14093051ac5965a829d5524b488b753d55d3a7723d7c9694d4a48ac64851de920a7b1882d266677105126516664f3bdecf623b210ef4903955cef7b13f8ce2d1614f5f053487198ad26762934527620622dd23a204999a69a614c5a06232d95cdc4b449d24ee1de564cca489bd7656772595f25282857c5a938d95b2375f9dd249da5260ca4cee9b2b3584486b2aaa49d03e594253493ca245a6ea4c3b87914eb9359052ca14f70f)
(k 8 12 0x44488a3b5f2ea8acdc6391948896d2499cfebe2223b9fc22526445169da466f050959586b56842c6c6b3b8398a486cef1b031b1b44d250a7b528275028525656d2b869d4292778d8853da96522b70d04289b694491b3bd260b0f1163a43b926a91d2510f6498927925295a5a3301252b40d053a4a91ebe2a426677aba5a26677bd9ec1ad463172d434fe8b4eccb84745151eacd61472d3f840c46672b9b8a94141de1a2b73b95ca61edd))))
(k 8 14 0x135282a92721665b11041a9d7288c342925ea42b92822bf416e8bd1ad2ec186896a245ece60a4146e94f1bb2b9b8329ad3d1ba172dd25cad2e9d29e415220cb0554a4e23331822ba4cd2d9aae62253c87c649aa3aa9498932a45498224cb0aa4f75b1532b2564ad2d5492d08544ae646831821835544824cd30fad849c8516446569709f9b88122e9e273119594f1dc9a8609036192aa526dd869191714e54e7d1332c30d466b69323218f414443181832c351921e888ad40a740ad81a937741a24ee2324309641b748925e8e91b48a82ad49aa42b6933c881c64b094f4ec34ca0779da4dba4b4afa1e276a1d7d378cc0c1960696c3512c1829d3290f6418692f52e1413acec40cb5ba1ec5e916970895ea6b0528224e5213587ce49cd3d199d94126b2996b758315))
(br 94
(k 8 13 0x1510ff290949ad2b91b051112b22c38d44fe2a28acb50f125456a3210509566a112ad9ac8b1653ecacff295c93914250d359cc540934fa866a4aca121e773fca58227aa1116959fc95cb6230d2ee46951234a3818a71ae1fd554186d1fd3f9933a236aa478a849ca4a48915fe9e29eb0a3424e371994a862253c9295b86ce44bda111b898cc543f886a329d32846d742360719435120449b527614643bc34b084e9268d3b846b5c3c8da9f8ccd5432960c14e9)
(br 82
(br 128
(br 84
(k 7 11 0x484b2a2212b2263695a68b43d87740a36633129d82a9ee6e4ac3bcec999271b96ad406f9dcb4b613a58d2d2a9dcf62933314db0aee1bc7763a4e370f0573dcf64ece255d2d4ec0ec6e7a4ee562448b07bab92b9694d9d9543da0424eca9d824eca7bdc65b1b3bb744b53b2b89baef4902e2893dd26ee4ec9dcb6ce22d3b9be14a48b5cdd1611371126bb98e718d8436d72d2ee2b6b8a2713493de5cef05)
(br 70
(k 8 13 0x14f3d08353a244989320a3fcd8a4a4e1e584244d2ade2496c86be7729a94aa22c32d908831531f9e7370fe53d7ca32b089c4877409498295106f2d36144cb457905a8d2404cefb89b0a265b219d93d18d539dc728a79083ca9cd7a4a263615c8d87e892043ddba46c819695359c59e9ada954819bd4429b5133f2d9b91b53d7e565b20ab68a711ebe5ee6e9e87b94e3f25a7b8a99453b13f1fd7e6e57958a150c286f6b08cfcaca4ceea3370590b2dd4889321449859538fe3f50d7cee8b0aac6ca4cb6527992d5260a05ba4a24224ef9b37896a0a8941835cde4ccb28987882a246f13f525ae798811134982e6c2247e0a7448fe7679844d260b37a88a106194964793a4378812432908146cde2bcb349a688115740a83494a6c27485ad6c9506f969427fc4a26be7b)
(k 8 13 0x5390fa496c44844a9c3496a77af899d261f1b0f62bf2d8d9375067a4dd419587529ca0a256a244793a5ba0999234916d5f8d8693d9dc40961869539d86b9bc1bcf62463683a4a260a21e99cbca4cec20a77a48a0aa7059c949282829a482c75131ba19c49d92ba68895353ba0862d1622f2e894f43cc7e40cae6e25690a673b5a8793a5ba13b9b9dc9d88b26e7ba4a260a4a42da933b106374770a135cde890a13bab66e8ba183f25b21266544a9cb67667c819596c378770de5756886a772d8292d6ea2c204f21a4559e93329e5602ac848196ad4a6b1213502a116954e9305449eebe7f)))
(k 7 11 0x4f9565222d2daf9fc24b050938ea0add0d749a5625add26f05458830209dd26651611688337a24f70d94aa4539292530d828930bc9e527336e891105a8a9cf714e22c36924829a5268d25a7b8248fc94c15267f5083dad4488949961b0554c44e9))
(br 79
(br 140
(k 8 12 0x9293b9aae421f3560ca494a6a4a44eceb3560c54bba924ec8335c11b2de6e87770ff37819032ea8195f350c13f8ba0b77b11c961247b2f623974693b824d24498fa1acd51aa18ac14888634752934894896d549bc569a2d2766346897ab69dce4b7883b3c6e0a9080d682cdef67b12f3b13ba683b91b2f4ee0a3368325e231b9f827f5dcba9c94a224a54d22294e6d064b61e085a6b368343d4f670473585b0a6e7cb647538cda779f3fad604ad251a88d351dbdcde5701)
(br 70
(k 8 13 0x4b94da8c0444526584c18296718d4312e105bd95e6f5180cec80a227986ed544075f411830f22b23a68e94065240488a06c18281af3388a4c14244ca46ec5583053a44b5514496743c486a337b09379ec06765041136d12962f3761129bbcf6032d05869b6780c3c225820da59e936180c16360c12252e224a7b38b7a5d67054f3f2d4ce9b37a8c06565b2223760a1119ab74e9949058a8749138523a94d852b808f712eb58e9cb880d3541c2a254f25280cac423a426f3b057105132d2d89b8974de76894acd301518b93a47497256f2e771423cd05ad8e920a416db01c28e9cba2474d3c80cacba6b)
(k 8 15 0x12310182cec094a5d5b05609055045aa0baf43e031b095c357212b94c341d67229f3b94b74126a19c83b87749a8653056086e8a7878ad4ec436672b4bb046eae4e931cd480881416923043c94960ca41dcf260c144b52980a0b3b2d9151dc3752322a375cb6b4ecd3291ba4bc7480c14d655c8a93d80cdc449428295d0ca3aa3a1d62297277051a905129a0899d0505cd8f791d6c4de032b42882e6c4a6af234ec4de032b2e96c44542828449a5051a84b9a41a52e7751874a3a4de2297122dd183052e9ac80a760a4a860a4adae7b96f3619794d5ca73de4615382dec6ee2c206525ee0b491051ba82ddef7339b9eea237482a849bd3c4cdba8287ba86460815088141693233d9414152310553d3c88cf4414ddcd9dcb75b01de52a1609d33b0c186a224a4c12526b53cae6a7f)))
(k 0 0 0x0)))))))
(br 96
(br 128
(br 88
(br 110
(k 8 13 0x4e51513f459377b56ca291d28a8aa6d5b9f9ca771598a91b9c91522aad9884dcc426e63591454c6be232954c52f059f85c53236d16561c46d2f67b161ae97fa28979ce7456937812729b9196b96cbf86d9c945159a2dfc87ce73a1ec3dce449ade99dff027706da99393b933454acd1436ce6fe699acec13fc29d4a9a563a26c1dd373b04da55321d6d3534aee21dd2b26e16dae99a8b3b9acb45649b2bb194a836ce48ccfe0a119aecfd2d0b64bce66b11)
(k 8 13 0x31c7743ce525a4d52d56c1457d5a4ed358a921267494d61e6442663b15044dfd0f3b82ba2c9b9bab65a4e4516bf3f0b69b85b9ccd44d933b695513926d752227f19694b69b68b1128a4dc8db5ea62bf3b9fcb60a8d28a3f8954da52514699a826eaf1902c9d7224fcb44d921a49578c82fa149596ab63a237491375711a0d29b4653a4b5194dd5b3b13746676969d456632998a9ca5b4aea44a9b4b4534a9d0d20691edc5368dcb451405d29392b47215d332c2ad8ae226be02e944a95a3909a4e70b8b9f8568e44495b8ba9cee0a97))
(br 79
(br 155
(k 8 12 0x3757b14343073d1a42bdc648c8dd1751c66a5b9dc82942891ae3b9051dc828b9239ff2e53c66f67b04f498735392d0d2ad0c61a4fe225192b44147131eaef6931d8b3aae731358adecd64d4dd25b0520a6e9051ba38cd70a7715182a245ed679a93590c64b73b167c9af653823ade6611d8ca6ab51113fb74b6132dd1ba2331dbaa542369a4663b45175b3cd4d72b1ca3768a8a8332de3a5ec49d4e0a11b2916f1d0ef0538819ab47295aa104749e5d949325ed5324e0ab520a12a734c9053f926ddba8aaabb774ac12d5265333a1dae1a9b)
(k 8 12 0x2776126c1af0d46814e6b9b6bb355acb411aaecd44ee2294cb56b1927e264af23c73b388d129468912366a77465ae266af7bb745567e4cd3f8889b9688d1fc4c8db3b1cc218d6afb38399428511939ad54e25b350ee235124ee333f6bc1411b853b95a4460a1de320991cceedd223051054693f6ec64b61ba5fd613b90544b5c2df196bebe760b0dbdaebbcb435e7f052de4b6ef198d8b792d9992d0fedd2de5e569728a2929d3762a4343bb74238ab9ad6e4346e9578691cee8da6899aa65ba6c544a7b792db3cacb7cee6a13b9aad4a293b9ab7410ab7adc36522b45ba6c4dcb49acee0b0f))
(br 91
(br 110
(k 8 11 0x4752923a932a69acec9d933b8933ab893b0888d6d1bcb888ccc476ae8b0fe55d9786dac24cee6e2aeadc349dcd61e770398ee570951888b1cd0a3b9ac4b98e939f93b9ac644ce6a099a297b879ae762671d968c70d634a5c3fa544769a1f52a0998eccceb75266d3cd6232b088d7c87a66b6514428f24ccfc1a52f359988d0d2ba84943ebf5b055c828d9495734ccd3a4bc979244bb1c2488e4b8abc361f5b10f4c91a8eeacab84718e77879753370d23a3d9b9050394298d2f3335826a1ecdc5ee6b7f278790d29d3bc3d269b)
(k 8 11 0x4b40ff5d0fe6b96cdc4ae668c88c9334de444292a8996a5c115194ca3a5095925b5d2324b63a214878d29ba6d245b543354691d142991192333729b0f499428d4ac544da562240a29d216229b4ad4208b1125495a5c4aebe9a84da16528d9681e52a990a4a86be0d7332f74955e9a4e4afcd4554d6604aa8594a361f0d0a1bf848a243ca6e2243c87cbd1d21a8ea5c9990d4c83bc34f6a142888c642ea6c17b3bcdc446be869199ae6cf621e7709ba29231197a853a24c9d92a54d144991124eba911373326606a27691c29dc9bd291912635a6d43351334d88926e2226d4596c351b05))
(k 0 0 0x0))))
(br 112
(k 6 11 0x1050aaab4aaad6420b156c864a495552b60a20b71137550226fe8d255264ea7c13749a5d12ad86cccaa82b643555e9215aa4a2662b65a654961b29)
(br 110
(br 88
(br 138
(k 8 13 0x6bcec3b83a9debe9d964488b24b503b0a64b08954d43be65360ea5e8afd5d2d153a8a6abdcb9dc388fead03bcce764ca6eb33108b969358189d1642a3533fcb49ac0ee21141dc8d48d060a614614a7e466ba11574b94f2d95d339d855cb65723a4dcae1c491d866a770a9d863aac8619aab57a2065ed8498ac2b72ae5c557b089598a6d333915a27ea21375772828a77ced6cb0c6c8dcb456899dff0a4cce298cee6b29091b193746dae4ec35e774509735e769104ca4e821af3bacd5e7e6752d145208914e50f4cabebd9a856676d717a9d93b9b84bb5ebe35cb75702864735a5d1a2833757cee91025a5c77acc3e0719)
(br 148
(k 6 11 0x1af05237191454657a88cacad8ad8d8a2ce42c28b4cabf0f4ce76514bd21f2d8c8b4e94556d2999b623350ee4d897286afc6d7ae5)
(k 8 13 0x4c9d20ee910792b956721ae9bd4cb090f246733516e273616bcfe761ae2661f3126262d8d488412661f3981c149a93212a7154892ad2791369920aa9988b8ac3252f7359cc748e95ba29264fe764765a08da2cac2368a35d459d91dabcfd7a21f95122ac8bd8ec948e97ab485962c3591abd48c16071912a1554749dd4a648214f2b891af9e48d96e2453699bc824b599689aaf5059c9fcb26142be914767f2504ff0a3b0b29348c1633110759680d35fb0cd606257552072598887a6a92c0e72056d6c9b5dd2e9bc0c546073109143c156e2974ee6a2d2adc3c4d835d6c9bcba5d3781ce60a2649c92d0b75d4ce14b4969a88aeda48186b95d66bf2513e40e73050b48d7bc9b6be14f498e52f3588ccc5645ecd6722364dce481cc63af7)))
(br 123
(k 6 9 0x29a0eb619a9150ef1d4a4a69039ad6cd62ae7f26ead937b0cd4f64a44a4d7374da7c4d48dc7456aaf159c8556860eebf1b4ae52bd)
(br 138
(br 94
(k 7 12 0xee56d6425d5a073512cf353bce416d33469332469da7e6b290ee1dd3e0e41ccd5290d74893baba1f5946c641af5bac9324ed5a057488394696e59e6a770b08e66aad9c86bd6c5b8ad16d1b5d11b4ef364fcd65215f3b21e46cef2f15709f6ba450fe692a25c5757a3632930236979ace446ca55a54c45d644f8ad27eba9aca411753a891b9ace4ee4bc7708bafa34afcd6327f)
(k 8 12 0x4c8b9579d50f25227e4a61b51464ada765791d5c949333a9199d96b56c9fcee46d70712ae7f19781aae750c1cfe064a6ae6bad8246ea4d666d79da5c9987749ad61dd0524d362538323294a4e773709aa0b394a6c224cee1e49f4d8ae92a408692e5398e9d4114959c81ad1649ce63a1363d27c75a0a643a84688d3ba9e43d369386ca6ae4a41a5327746443d329b0d73f83fd4ceb6b047232973ac6e5a25c9ba32d71339ac3c6b84da9e8ccd61e9311a4e529329290829058e4d61f39a790f8c9d676b7))
(k 8 12 0x1574d425a6b6bd049c90f9dc14ac9369b825a344aa6b4195c449ca6a0ee6ba093b828959ac3dcde229f09b8891d13711097a089b889a6d226f0511a4dc46b226d1d26f051054ed2f3521e829370d9c89f474cb959a7c4421b514d4ef395e91d10d2089788d3c4c61e7726e21b3987a6d6e930d70eaafccc8892e91ce50f21e25ad743e1a4466b772564b61b4121e24b11958abc3e1b2f5b9110999ee76770ee2dd5b3dc344ce232b4f827ca7c45195ed74a79199da22276d7c4853ceb11bb8a793915b9b8290f8ca357a7990f12d1370f3697b4b50f20e84af12e82ccd3f35116ad817c3c7b3023e85f5ba790f10f3cef67b15756e1e8b3b89f31c55e1e04fabc3ef6b74dc352729))))
(k 7 12 0x25d3e22294c6c25d1b2b5e83b894a22614da7ca18ea23abd2c6564da5c5e87b0d69b4fa866e17aad9ac509ec5255b359493d85e9fc8d08d5e84f91abdad9ac2c51a7bd4a242529f4689726a9f24250921ada357aad09f9dc97588a4c8492925cea935123b355ecae46e5))))
(br 99
(k 8 14 0x2361c48dcb4b50ea37a64262774d8b26baa6524145453194ae4458df114e88b0991fa6c3f9264d4a99e85495e56214630fe934d849c6c9fa73110fe2b89b49cb7365b2ae444153673fcb6562a49587fcdc441ff36a192b1dd532d8d87f459bc2669b9788b26d3a46d2662c34a7375b2c3e0226c26cdb2d046e1f1947652a9056a1e998c89ca5697888ac99b95c466622c998b2264ea56a5c2e5172315b868998cc3e529d094a0c2648d9da74879230ee834749dc3e524d443e1a136a19aa743091b509b672755cc544ad424c850dd4994d8994582b6364b48595a84204998d92b3e842c6c6b34aa50626c4d91c46c8b4ea6449aa48d91b5693f1532b87535dfe5607535ccd36a14b84d4f26928697aa72d14a0f29308a349ad420d26b54d961f015bb74e1)
(br 107
(br 116
(k 0 0 0x0)
(br 110
(br 91
(k 8 11 0x14208badc35532909ab0a6b3ba5612d949dd724d5298ca74042e5cd699a8c3a87b4f9427f26a4a4ea0e2504d75946a75731525a2862a2523ccb48dc54fe4a4264ee49c65524fd2915f988ad0ee56ca494ce66b150fe9d9573073b3b927194eac409935a149da4d5222c1fea71b66c2a49dab6499f855d3a6b99d7cad93b9a8adaa49693554d86a70f3b93913145a36990994590f8daa4ad95320e373f1339dcd67a46cafceca2cd63301)
(k 8 13 0x7b4ac9593912b42917318ebdc4d49aca40b6819dc64ea1293bd441de53152764b4ee4ed1581c653a7ba7c46d2b3f83fb944b92b25cff2d8e82869fb09fd5f4ec81a6a3bce427277237619aca62a4d479012a36a2918889dcb492a724965b3d25a9c888d7e06223033a89ca2296cae4b5104e89127ec2929d60612e36903034d677158cac408d9dcce2227c9c856e6b393b89f8c9fc27cfe1968694bdd722b7290da0d66d1270f3cc641af524a511ada34415153c9ca4541562a27cf281dacd608ca7cf32d396561290b73946a8495115b79771fa5e367f0ee456620129ccae15c3f3fd462246c9da37452768dc544ad1b264af518ca4562bd))
(k 6 10 0x6b12d94d0c908544eaaf9fd424ac50e5b1b5aa942a25b4b83f284feb1125a184ad2eb1948c4a8426eb94b88b4ad4226e8baf9fc26e8b46d43359092d4de22bd)))
(br 88
(br 72
(k 8 13 0x1254d49e95b0ae7f4d4ef1522a5450511657c978dc54ff3118d0574bd743c82b9d57225505117792e6727fa8c4456d2e9b95b9f8414da41565c5e643aae6ba56d1b2c68dc0d3fa288b20a27f05459dc0aa4b174d62575f266b6972729fabe24b3927f5fab88dce49cc0cb8a369dcfcc3cad2e4acb2ce66e57a897116d5f27e43c9fd7ece772c6546761f49311c23b6e5745cdc28cd613b9fa6b392a21e42afab2591c559da37712b84fcd7032c78727757ada5e2b19)
(k 8 13 0x1190ad9ac8b918a9a2e1e16c476a30fb3aae770658eaaa2a28b82cdc15a4f9acfe4751146925147052cb3d8ca5c665398c9119988ccd652038996cb314a44d4ff1127a9a82ba659c92b92d4419475aecf6cb193ccb44dc972af439e95b2b615cff530aab3cd4ee09a9dd16710a9ce52e4e55a2e44e6a7514d4ee7f9883bc3cad29e21f053bd444cabe46caf8569573b5b15b874b887cee6f359495f1392bd5c4e5173715aa883495e72970aea5c9b867321dd3715b61e6a979c9b42dabe878af95eae13156a2e6e16b2f87734ab44fe625cce445c3d2e798cc544583aa2d2b3fa867489711a4bcac15a5f26a499dce20bf87468933fa2e52e5))
(k 7 13 0x1e41dcf33903cd46b25f5374d67291122244bece65e2de3a9925e25f5d8c83bce52d50ca40ae919e88dcc4ee2351909f8c841464af372b646a320e35125243e73351464fc66ce2326b9b9dc25e8c9ad46b70a1943625590bea7399e87132eb0cc4564acd4ea22849721f679ace4ee10615d22970d69f8c9fd7315116123b5c74fe31315a184b9fca184f9fea271949d2f7))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x20080008000000000000000000000000000, 0x82840282222220000000000000000000000) :=
  (br 81
(br 125
(br 144
(br 98
(k 8 12 0x96d0431f69968d79fd949e8cc8ec6c92e4f64621599a698cf21134d13744c8d67a88d92442b94ec90ae3d912d79fa542b8634b8ad15c8da68bb98cb19194f4f519232125bc9e519aaa4446a32ad0b298cae46b267ebd14a4ee9a29e5313d4cd3ba6956a22de65d379981aedf4f1274b15116cc60e36d2dd2733bba5c948835c9654ccc2a5042d969e16f5516f67a58b7112d799d365a0506a371cba5c2f52d446e3370c63586315c2d9aede0b6546e6634ee6606e2243e9749b5e7e9f)
(k 7 12 0x2943b94eb506315ab1998ad94ae41b79f8a8a7fb799c941ee66152959ec354ec904eca6d2d162f43d5c51901ed935fc48ad326efb79fa9e7a5a4a90a949cfc14dafaefb73ba5a1554aae3b79fa9e66cd08d1ed2a48d3f568ad08b56cb4b2c357220c86b24989659f9759ea6a27e972956b96ab57a20cc907748d1612655667579fab59ad9))
(br 159
(k 8 13 0x53ad46cae41b3116b92e1b31126c576031953b1416199cb6020889de0299b5c44602b96a9016489d0a7a7b1199926b505ae5d2e09735dc66e1119e86b80e144d266b56bcb58a9f0a75690110196b65720a797c0424e02b1034c0526ad6692527a1ae624f5b22b54f0564aa424db2a0941808d927a5043dcbe020f6950539ed2b3d4c5b2a96489d04be5a896bc045695540898c05aad95c84bb3410eb9809856bcb41b253a6e026ba545453a35c4d1af3796a7d8b0d056992a7172539273331464891d653156b661a53c48992d90a1b88c54f92564ccc3249748a5a6c8c9539273d889350ad96dbc6286cb254e15a64a9e461b2c2dc46294f5549cf632bd)
(k 8 14 0x2967b052665cb545896ecd151998a6c64cd969330a6b16324669e29d9b2daeaf49485ab542753ec580829d6a13e53ad572d704ed6f4d80b54cd9c9291af012a25544bc6652bd1016b829f5d2b6526d20294a94358853f815b9fbb9c5269762a7e5a18c4b53ed719a6b9dc1dc2032d62a7d2635d0509f62c04c69702652f054fda416aa8b14cdbb9aa5e85452e25b4f5bb14d74fd36673519aa88cd193318085258b5d54652325511aa629e41dd6e27cf631a742e4f24ea94316a2314f29708524d8a13ec5a8d34baaa22f5b23253b3199880ae4cd0b9368c64fb14205064b94a4cccd0999e54ad75b842a24d51aad95c943354a78c78f59c0e2492e54a44856a250a4ea7d8b690836b8894ccd5365725ecc417a6358b3d18b29c7c8e5b0d)))
(br 149
(br 128
(br 103
(br 99
(k 7 12 0x6ad064446e98b2da5d9c27f4152db259ca5cfe221374b083a5d9c2c51d5bd8e5ba712dbf92da786692e41e9d4f119b790dbde5e7e43c4fe8aa10dd9fc4420cb78e8cd374b710ec5a0cb6cf9b3cc649ba1363786f316cf9f5be5a1bb5152458e8a3c8dda8a8418b67a0cb61f6b15118b2dcb9653643342bb7543510a9316de18a83b3cb4565bd0f65d3753)
(br 74
(k 8 14 0x7f18c3255a6295e570b7cb6a60c52bcecbfa1f539ba5cf7071668fe3192d2f8c9a7e5741adc9b834b354e1a57b25a34c641d632cd5683192e18caf373dc0f26334a9d8a06ece63248676464c737578b1a9e971ba9096bb18c53ce7f371351396b4eefe5cd3b5ae6f0f5b9ac4dd5a17f96d4d376285ee1ac916b348c6c55392d375ee25a42b24d51924b4f205e6a9e4d641b156e9b0ae4b8d91a459284c7c354e3dc9b0691bace07f974b82edcc908b1c34c9997b1d3e5a3f9ba9d8a086971ee5f0c91b27d2191d2fa9d6a29e6b0a19682865a23b186ecb43765b63b3a7e8308699a151b9aba5f6e98b2dc984d74e17c472db18668c526c9fbf08e7f371ba1a49150c3d6e7b)
(k 8 15 0x53abc9b16b3512e0b26953921197a9cb592c52a2a6856c642ceaf8cd35aa2d5710ad64d954d9684ba6e53ad49babc5093659d3f4192d5ec6fcc65ccf73f9b83caa2a12a72d87ade1a8126a2d58a355594d54218ab153462858ce543359687b2c4469535894c2c65a7f25a272b15088d2c46357d15bae516e5161a2dcfa0af373dd5a0f610ac92bcdcf72dd4204291aad648691fc1893d8a18c316cab8e6d3b4b848b1410ac5df98c9ddecaf373dc5096310a5093f3ecdd0f6eadcd60566f3dc7488d1a53b569291635d62cdd1e0dd295925b496d4d8a14ac92a6c59ba5c58bdd360beb50196ca4b68a69568875ab244792e1925b2ea693a8588c43251a4303e8d69716e5a75a291d4642dd156acd25a2852dba91d4b43db88a7cb632099cbcb4852868a10ec902da1c8f64cb50f34b154ea9)))
(br 100
(br 153
(k 8 12 0x5453f12db18a9314f64445298b2d3184b58f7f4ded74d12d2c27ba08b1d05591415666e7b1516edad32335113161ad97b1cb45e50db08a72dec67b175cb89b2defe18b755ee6f6ba6a54b193f5bd615ff362c22ff63cad0462ac3594a42a49db9937578316c79796d34f64dc43f2f8f1415365a585596ce9cc65b453e5d6f14d5090f63dfc86896d358a2654dbdcded7450dd21b4f4ff365fed65acb5ade6254fa6a7ea71515354f4b8b5dfca4d3e1eb7d392d131b4a8286a5b9b05098a7ba68c50f6b5d36ff730f6536e6a48b5d365b0fcb9410ee9f18a5bb542a34db994da4989969ec434c5b985089f62d44f7bf10d3de6cbd95925b4dcbdae6f71)
(br 83
(k 8 12 0x62ca2d9c4d93743d6f0d12d5699a2772d5a8a962a5c549632759a2eb4f0bd96ee68786fcc6afa5d9e421511a95a75119569514659a950693684dd3d52c596d34b5a9615a5aaa45ad442cba75494b4ab145a98a41886b1551a5d9e5a18aa114db394db5cb61f312cec7b0e4b88cb569625a8eaa4439454cc37362c3410a9418c4d2f4e8710dba8b0e9e8297a649e8753165b711aa4d92e0c52ce5cb0d9ee6137730efa79b82a6ca96e9e974d3d937504628c5cb6964b4779bd345870ea5e3c5047e3643f1dc464629a65a8882e961a4d925a889b23f21a779be9cc64b43168a96a5e773f)
(k 8 12 0x26e4b98c18ab18316ff71c3a5e5b531d24a8b719a6eaa54212d508c786aa55a5f13dc399b31f630b2a54a93ddce7e07b5ae9a3143173f73a9cdc374569bb4d5084ad358b4f96a0c1430f54d5214d50c641d542a99b93f25a595632f79b9fcdc4b6d62e4f70f5b9dc376a22dd196696516e63d3531908851879da5cb3cc418c4fa3ab7a8971a5b74b198e0bae9cc7739b83b96e63b3d365a5051d4ec9e8a0b353d4b44b69b1d4ae143a9711514b66f4d31a7679d945b8634bb167e6b12d47435b76320996e9ed7b15a63548830ad458ad5497c4188b13b1532d98a6efe2f93f5142b4ee63b390d0e0c596a6c2b5525f0be3195c3cc9d98d2a0df3b08db2a7663549ac54d062a6a92f8a4d141ba166637fa9cb487974b9190259ad5a9b27e294ddb58dda9aa58f6f)))
(br 98
(k 8 12 0x63a7c26eb7508b3c86327b14d1be76799370a13de6e6b0579b9ee15c9f5ba0c58a9cf73f0b19687b94eb12dd6a2d6b727c29296e5ed6c718e6a8c4cb5626d87cc418cd615f2e99899d3d5363888ae44455244465ea72d4ca0c0c69deae6e6b4f8a10f7a9cb496a524b677694bc9f93b96c456297266111a7afe015d4ca7972b94f29f9714da9a76cbcdcfe2dc7b99a5e5a31d3b15231cd2264694d8b8a776f4ccb72d87a94a98b71793b0b14b92c5ba78c716c4bbf8b716f7327e54ede2dc5f970a94f85372e3da5d4a4cd6f4f12d0ad0e3f9ef674189710ec70b14b9fc5b98f333dd362dc5bdcc43d6e2dd8e7bdfc5bd9c58d0f5b9511632d1e73fd584aade667bcdcd6dd)
(k 8 12 0x5453b9696aa509d8a790d363229c3b9ca9b10f989336ecd5195a84aa849fc6499b745c54d5094d484d6095142773dcfd4e27e275bb711434d99cdc1e44092b7350a770f5bb54295b226c99adc5bc3c29ca19fc65aa16735a66b706b4cd6f9b0969b2a5549335bdac3bb0e132a9b7d4dbac714e26653d052e9b89fd04a6cdc5367e99b74aa458ad2945a9bab10b153a36da09b9fd2eb9152dd0c76ea96a24fc1ed434d252516764b86adc53b9f9bab106b4b94d5c89b98e7d06b3bd9dba9f8c84483fa0c4b4a921495d59ad2eb92ce8683da0e9a2d40eaa93da0e7ea7094a261a163712ca7521446a3a95358b391d9b91dd584fdd45720f2f2d3f929534a697f2a33735e2cb8a530d99b756ecd))))
(br 116
(k 0 0 0x0)
(br 110
(br 140
(br 148
(k 4 6 0x32458d52a283f99ea9a8af416ba8dbe8b3b)
(br 168
(br 103
(k 7 12 0x31c31e4a890bd5366e9501ad1a58af66e36435aa56e2346cc758e27eb723ac70d92f6bb37c59f45e9624fd6e63cc42065e8d4d64196e0915e9526b9b841a64a963b144186307e9c88e8f4d996d2cd626d03106bd4394106bcdc758f67)
(k 8 14 0x11128a8892d2149d9d7566b19a5c9527f0b2cb5ab358378ae31aa6dec925e0989165b61123aece6ca2dc854463abd05b1eee62be651d8318ec4b2983dad69731c3d896b74189510a37aa4a6a062449735cc69f18e4b66ebd17314d9bd9e7e47459e229f96adc14d48c4415e5a994f85c4a248a7c952a5925949793e91cfca687d4fcb57b97358889522d6a6cb5034ca7c366220f26cadca2bd3f92d1331d25b111522a52e2a5aec91224b98e32e9748d0665cc735af6dec516b57dae14d8a4ecbd246750aea5b7f4ca22c524725111969394b6ca2668a0d7b89445c53a752f64b973599b48c58d739b86f0f737b3efc888cd31606144756c87d3141ded7315ee5cfe2657102f9f57a62ace870c5b5821e5b6b4ec9daf70e9728a265524393e15c9f9d8878b6772724b8b69f3db5edeb1))
(k 7 11 0x152d72e42bf4b53e5aa2b249792d05f35cfca2dad3b4b93b63af44d8f626e7625b6b4b83582faa5ab3b63b3cae9925e85bd2d3b1632be8abd9c852cd60c6a93fadc8ea9ea2b2452ece474b13ea62bd968889aa64a7458c3ca28afad797a681fae4a6857a7b26225ad25445632d62863acf03031cbf03549b3751b220cc781a744aa06af11d5b85bac4fa2c58a2cf0f28b6f98cb59f65)))
(br 136
(br 153
(k 8 13 0x53c2f56e6bd7cac93716ea22db8ba582fb974ba6f7ba784eadc6bc0c35d628126e2356ebdafe6c35cb72c62b37313dacd8cb1e5d8a536f61731ad8a9f192468c54fd94566e6b1d06a337d381361f3b8d5cbadc5b84a97a6b629512e72d475413561b370b9cdc955bb5ebe6312da78b1af820f1f9b0ee5c46b1dc95cbd7d6e58c96862d66a37305c69f0dbd8b8a1b51b9e6c2556e1924358b2d12acd358c93bd7e6e7b0b116277162b6b5ebe21b5f0bdb6d644693662d366f6b)
(br 150
(br 158
(k 7 11 0x67b2e6298c6293b1635aeb3973585e8c5cbd4ca986cd4d6e0514fdc46b62efcfe0b29567cdc2c4fe1534cb14316a266b652a2d6b10b14bb16064dd9f5f30e6b8a11ae7fa893612e06f20c5f5363e5c2d852a549f4bb5d8b6f)
(k 8 13 0x1ae638fe314aea50574b862b1e3abd2c44eece3158ecf16e0d64dcfeb7b88955bebe5c427d53cbd34131cb95c6b648956c9cc3244febf0331c64a572e31ede3f628c71024a9ec3258b6b12a16e956498d9f650a64196b1925ee1c506beb58f76305ee6c63b3eacd61974f97ab906b9b8b3d4f562f44b8d69fcba64fe1329db5c54d32c7b785bc342952a5eb145047bb18bdc3b566b17157c4df7e8b5b8572971d5e9fc35cc71fc31d8a575291d5edbdb235c8197a4ef566b09bb5ccdcaabe0be4be1d672a7375e9fc4392e06b1fd2e9f6bdbd6253ca7b1c16f73af82270a14283c4a5e9f9717a0f68352d6e63d9c4acdd9f51))
(k 8 14 0x33d3d5bc2beb133d6f6c96f1af5f9ed745898e2765b6b86bb64b10f620d2ec518e2765b6bdbcae12f0fa6392e8d5eb644a9371af6f4f88317264e1c6392ed95eb145aef64ef5635edeb13586bb649baf45e93766ac43197a364aa4eb14fe53d6718ac767d44434b1a89ab4f4cbb64d64dcc726c142c7b28bdb8add9e33ca8a4b6f9d93116e6b17325f67a880bdc3a449da89af2e0976be1edec52ca2f4b2adea2594596bf3d0b9d96be57cb86be1eded913a3656ecf31cfc335329d8b3cd4b7d557a2f428531b6955a8a767a16e52ae4c92d41f59a6b9162d57ab10b79a99263a76524349ba762f4b7319591639bd472e6b0b15c85c6a64df7e8b5b93d0714a89befe97515e9fc63863ca42358ebdaa8319713dd9cc7a5dbdb24dcc717a7f26c638bd31ecf3504eef751a79670f763418c7d3c4ad9e962f4959badd9f39)))
(br 134
(br 108
(k 8 14 0x4e6a3354a44fea24a72e6b0a5ca6727f0b2dc54f2e26bd7ea22feb5d96522ea62d53514c63b330d6948d287b12e63359292baa6de2e32999b249693f98a522a6531dea22976514b5b987081d966fbf31a4751145b28916c4b59142c87d38a36a397358b08af2d4a459457969539cd44fe296630763583b2a2544c66b0be57cba5c1be46c7b78b726e5727294a342e27d31ea31d99af45e9290469f57b519b8711512fa348e91aa9639654e48e8b0d16cb3f11da88a6a283dd951db8ccd6ecf)
(k 7 13 0x5f3fd44c731467a8443cfe9caf4146827b89686b17f59d7b6f14a40d321ad7b97a88c72dc31b5e66c53de62272b72f44f97b8112526e7f35e676594ae415f35e5e5a14535e5c1968b6f988a9ce49f8549ae8a06bcbc965a27496aa66365678a929a5b9aec52753926e4b58a4b53b41998a914d62cc5ee0359ee72af2f652c9))
(k 8 12 0xbd58ca4206cfa88cf31666035af757511532d3dc2cf4d5492d4f44d9032f52b5167840d53510f22652a54cb4e562b245a9ca0cf8197b9d0e581d86a2133a5dfc99d7cce85497c5e9e6c35196ac66213167aa4545eec91caaf28abd949312cf5128aa931c57e6257ea291dbca885e98edf2f18705be9cc631d9f7fa88b6abf310d666c6bb398e4c6d751b7cb41fccf9e8d729731b78631fcb88d63196b6b86f63dbccfa8c0c5065a16d5c696c7a88cf3d84be9d373197f35c57dae262bd18c7b5be9caf8d7a0cdeea02fdcc1ad52971c7cdb1ea37f0976bd7c58e82ac8b8d657b37b5ccdb31d))))
(br 114
(k 7 12 0x35ca8837a3ac9988594debd2d648c48ed679b281bc97b6cb413797b5cdcbfc8eb2b110aac814edf23a98a728a6bb589ec8c144de42d94208a6a2d66ea59cb39bc4892a85a6b2642c51215a93112398b55520c6b50969c52eb126219606c9a8825a9758c84a69318e9754749590b258ab9)
(br 134
(br 108
(k 8 13 0x2d6be7514b9892e4c5295493729c2eb655bd333aa5ebec915925c4b98d523266222d3f12e0af21a9d175f4d646bd12d309374b642235424dc566473f26e9bbd86926ca70af90cdebe4dd239ab3c4dc918833da9ebe4a4d50f6a125d6e096a71753565a5103fa565a21646975eae45b98e4dcc73252e2ca16f11afa5e970c905bcf59311af9ee7e1535e95f6acb454c6b26f2e5b8afa6c3d8d5bad2d4ec99895114257c2854eafdac5bdfe621714caf6a32d137359872df2d5454e65c8326e6b2a25ba9eea05e8f26bb7a5cb7bfc8646c50819193148c94a9c18c97335a8b0ad4308a75ad7c29d2ac513d9886b9192926475258971642352f6131aa42233faf93348ec2116a7a5add92d7)
(k 8 13 0xa754ad49192e4a56ec90cf5494140c40cea40b3d92ad06b64864add4e2242bea788cfe660c95ba2490c8e52b90a12bc266832d0106c74cd065b6b4964214e7b17367ad42a66e2836307b9bd4666137af9ee7e2a43d8e220a665a9788b1464864cb457e7f116b94d29a25ab798dc488992d75c95315926f6b11696d4d5389054cb41536b96ae6621532d15235ca3230b9969ee421ecae8a996cc6235f4d67a17a918692f67e6265aa96784fe236909bb2a6616b30a0c438f6a12d25655f54b26621124a88914e7b0b253b3d52a10a7af86f52c5a6bf3336b26232d053adf5316fa9e5c6b99e538c943c678f6a1cbd7e7a2b2cf12d8783de1c9550aa4c3942b92629184d9af2e35ede1b54ec9b284c59e3da84a793faf9032be9ac999c858ad5))
(br 108
(k 8 12 0x27ecd016e63afcfe7a98ad48e88e98e7e12abd0571fee24c51d5ea965a4c426a638196725c4d4319eb5d52a55aae435cc75280c67ab4d453f0592a4c7528989cd7b2d4b93f5a8af951265525457b1d266988992a455551b88b7112cba3b51af98e7f3d07b5389715c57d9752cfc4ccc52a262735ecb592c511d4a454a5d9a12ead0854bb35625951d4d48ec8c5567e5949596a6a975e891af498cb41d4f62247b53dbdaa18ead2d49693b1ee7e0aea991b342776f16b319696f4a63ac912329d6a0d62d54ea8cfca8c8d9ab76b85707b4aa9c91b1c8e92a47498cb552c907b5389d9ad8eb716e20d4e1ab21919512cb2d48c8ea5f3f4baf58b19)
(k 7 12 0xa9054d7e5a0f75f9fa9c57e629f88757d633307b0a996cc54e32454865e5aa998a9e66b90cf03dcf67ec990899a942e2226bec94ec9d854d96be7bc4864d7caf9ed3bb9cfc1cc895097125453aa593310a9069c4d3c8950b3e5ac5)))))))
(br 157
(br 116
(k 0 0 0x0)
(br 128
(br 114
(k 7 11 0x4c52916f4b846a23732b49f83da7e5f3792eb16284bcfc17d8a11a1eb14df6767cb417c9fa6d6226426f12b162b74a8a86262b56a8b5142568dd28536b11431dd9c2d4bf53679530be0f69b1dac46bae656a7d8b37)
(br 144
(k 8 12 0x204ad96a9433d198a86bcb48d5acd44cdae5854e2d429c9746db45969a67c655a29d5121e22d519ba6c879892366eb727a4fc8b4a89726e8b2bd5b198ab2443d6e0af678af5acdc45c3e6a0c9a5abc5785bd5c55f573745c542bece26eaf4ab3c1734d2dcfe32d514e2caa5cfc16ad7b095a24c64ab7132d548d75b899945a496e2851ac9a88b11898a822ece7713ed7b7989538c4a559ec91b29f94b4dd16d58cb345b8b7a688d1aa2dc5e6b14e14d96b245e7ba7852cdc8d29c42add36334c4cb45bd363226487a9426ea61934d9f8a507ac9969ec136a7d4d3f96ac5520d7b790b151529319209a5bd36333f0d6af119c48b12955223c3b12e6b56cb53ec5)
(br 154
(k 7 10 0x26e2d56ecf0b567b64539539b8c3a5cd75289fa84535bb142da6e4e61ed502dac4b7678b76c9532ce9f9ec0f69735cca4da9446467981c4d4e5a9fac58aa90b726e6bad5aa59c4b438eacd73725a1baa949a2a05e5b22a6b0b653b993f0af2d8cb5d8a9f)
(k 8 13 0x29a569aca695aa72a3332a299a8ac52322d333a8b346b8de1b1b3b5e9655c465af7b4b8cd4b40d66ba5d9a25c2db5c9162ead26071649dc96b622d4b9314b608cc518a5c9ad2ed7b78629ac18a5bb9b5d579982e69797d051905ce6653cbe828c82c3414ba5ec925f19a6b341af7b2672fa294112e0b6d7b9ccc3165f19a6b7429e5e25e6629c53a84a2ccc6e95aa8cc5920b794e9797e1d5762c14648c9c59711aeb3d358a0a1438b56b94ec92ce35e9aabb14b617c678932f8ef6755cde5bd5723232499b6e1c3ba7c0f76f29f87c4e6c0872fb14629aee63344fb170a0c62597d6ad74bcb5533f))))
(br 110
(br 140
(br 103
(k 7 9 0x13712d23c9caa50f6709b2a25452e8fc3854a1ecf3f07d2f89c96d1e0b125dfca89ac1391dac5228f4b87d2b457d624e4b68fb3c0c6c8e62d82e70face1c5470f03048d044fd228d37d9cd653c4d51b6f2728792d54464a1ea92b607870c92d88d37d9cbec7)
(br 183
(k 7 11 0xde6b19b8a9153790c2f49b0ac9be2a77b388d15256b54b3a7d8e1112ceb196a7daf351926b93935d45588cd8de77097a8b5c9cab2a8b1e2a06b9ca5ebd17ab16ccfc13eb92c5ae10e2bb5ebe27c3b8d6c909f628d7cb53f5888acb53f16158d47360aec51b34b5470ed72d8abac4ad27c35b24de1aeb102c662d796dc43158e6bcd61f03)
(k 8 13 0xd94a51514316994d2efe5945894b4fca539456cf3518b0b6b5f1705a8891d5e2b3f09ed2c87a96d7bf97f21ed7058d46fe97c386fb3987151b293da5dfc4b6ca8ad9c0c9b698d5fecb8ba8dee6f0302f5b3654f459eb3159a8a6dc58711558951b689f2c53d456b20de2a2794bdeecb7f2ea1b39bdc6a2bd93dc3d5c366ca4de2b6781862963512af159f829f0f2534bbf9392ca94a734bb389cd3c9cd2f0f350d62c49f6b82baf4be0ecc3858b14316a2bdbf9ad2f03058b5d4da88abded678acff5693)))
(br 136
(k 8 13 0xbdd84891929b15796d449a9359cca53d0c59692d9e97b04e5b2bd388d727d8b2da88151c3a5d8b0327c11f4f5e94fa88a7af653390b65896ed7d5a4c2c65a4890364863cb55118f299cb3c9a96762992314cdcd5ae17a9759c9792ec727cb398ec91b2d79f8c51bc9f0cf63b242baa8e1cb6d78189b5442a767c28d914bb3ca69f359cdbc5e93e4fc57d2f03ab94f1bc3ba5d8e0ef032e65b135a8a72364b1b6a5daf33)
(k 8 15 0x1aeb104db3cc558cc45c8bd58ca410f54b14bda88a8af672151a784e70b5187aa443d8a33454af5633594898d44a8cfc3167f6f27f336482f6c3390c79c94135d3997881b5f569325e948b16b83eaf4a7b1e736f13f4b96e27a9c97c2f8c94ba6d8f336cc143958a17a9295a79ac8bd4c8bd26e7229e5bb34c510f82a6abd396525bc63a0785394162ada196ebd2df3527a2c440d626ad7427daf350a64d4eebdb78bd40d5d999ef312a22a35d6385bd3ed79a8299c4a1962d772ca57255c16daf6f4cc55cc5262cfa9af427662678a19bece26cb70ee2f4cfba933519fb1c4b985a8887a6ede31d9e25cc718ad799c0c54646053a1ae6524f662e564809564ab6ea35c979fc0c2359e4b5235bb1c244c94a539a78914c67a50c4de86b3a633556af5b315)))
(br 98
(br 130
(k 8 13 0xd92dc444af4b56255ca888aaa2b14998d0b1498b7b7b7b5e7e9f21e09ee26a30fa48998b79ad334b88c96c969ec66ecaa8e1d4ec99faa4364c9a892d8892d9190f0a764cb66209f5ee6f4913f351319bd4e2a23299a4453b244546ce1425d2351aa8b7649ae7ebd069464297294666b7f5684642f9fa9c25e916ccceaa524a494253cad58ca61e364589ac889b38525b3d2b4455519fc65aec713512f48d244c9ae9ad45b216fc4aeb5130a2bd222247b25a9ea5d636912f648c4d4563159493f1154c9b38111a3366ac5702a122ab117f8aaea2eab2d366f518c8d92de998a6a442a9ed4ec908929b19a8a7e4f65ad7888d70bdcddae7f2fe2c58e2a37b159594da596337f9b896ac5ae6b21e17d8e0ae4f96d0f6bdbc2c44ba6c5f5b8b117d8f3321e5e84b4dad715b0f588912b51912a9b64a9e6303)
(k 8 12 0x13f6ba849095f14e4fdae5b99b248797a10f5ea86420d758843ab57a7926e878d702f9ae9f0f63a863235cb70178d6d7b78b9b5d0f99a7d931527a246aa25cb56b92d4f49eaa44fc9da2c0c4693f97af59231c18f2356b5426b3f4452248c4b6ca4bcc55abd13f9684fd2e6bb783dcfd4ec98c864864cdeea792333f07b26592951aa55452ab4d79f8a535e5ac723224490a3454cf2975683595990a35534bd92bd8ab642f92d2ea4b53dc4b242e32d58c966226a2357aa12461ae4bdc65ab111a4f8a992d4d5d4be312592c54e246852478911b752a659d3f4d29b2642263370224b78f1c56227eb14688916d5e4ca44a64b694ea94b822422cc4908891eed33f588b397c9fa6d9f9b50cb49886b12d2d94ee61ac27f2d5897d12214b1a7b2622e5))
(br 92
(k 8 13 0x6494f33058c64b59a83589b95c4358c649a9199ca857a5253926ed586b96d0fb7c660648c9b0a75b9753fd7c5d61f3521e0b2d5e6e55c5bdae1e75d5843ceebad5c2da1ed7b7848e7e8104364a2d4f1990c5435e5a1aea55a81fd7aad091ab57b754fc2c58e2b57b2d1626aa84819aab58a812d4bb1d5a66ac45688aab4a20f26b1658aa7e96ab52ebd09b90e7956b5632d912325e5252843a5c10e25d7d2e7f588989441378f44a42b56a93d30aa9cb46165a9e84fd453131d0d92e5)
(k 8 13 0xb25b98e81c6427ea8b1d0358c54b791963a0729098c549fa06b18c96e16271016d3f159f85b81c66de27f19131949754656b21f6f8ac0d4ec9222022552b15a96e662d424d4ec718e5a96f2124216a9f0575096e5ac0c2925550b1e32b1185103415251a29d6e484484b12d90387dbc4584592c4698d8ea78cb262ad51529a99a27ec913f64ad42a51a31d6216fa2cfd92cd8c88cc0c8c846cf491825d278b5256f9fc6562c7828325172108d14e4bab5924dd6f0312e0c68d5394a2af1911a15a712370b2d58b1e2ad915248c48cfe58cd6424de22e5))))))
(br 165
(br 128
(br 99
(br 77
(k 7 11 0x10f6b266c91b24b4a96e8a7cb58acf20a678414a196b3d8a5053128498a670512da0c35926907e0d934f2d31b76662b409721e9ea996b140996285ba8aa65add6786b0639fd0c5ec6244cc4486de5384999c35931d099a74508d967a1c775684b04b41c1444b254ed5)
(br 53
(k 8 12 0x375273129a354b1828dd3883359e3743f3f1e55339169548a914fbb956ea3744fb153a374c9a8ccc6488958858a2454a059e1922448967aa45885520d9ec5b59e625c6aa841053ac74629a59ea9082c659a6a98ab1498ac82919449ba29c378b6550ae37aa4c56781bd924f8348af2d67aa45893e67b16d67986ac6420acd8c86d25d8ab11d233c976289f8d796a5d9a205baa949ecc6ea520fc18a6996d9d9e3757725a5383798b2d67d9ed631434b3c62ac41191bb159e6aa9d2743025d4e6e824cca750f26962aa44b48142866a04ae097969d63a18a7925cd2ad678224ee6cab5aa18a5cc444b9a4934f8a70434d2774b88e9a425acf34d050a4748eec4b8d045f12da699e69a189f17c969a632ad075968cd8cae59263)
(k 8 13 0x172630529dd726f0b941a7c5ae9e2e450973773b8a93cc62931296936b6b95c4b5196288ce6c584ca2c633b305c4b56202e9727d53ab6ba4c366c543906cf049aa59a24ca10ba4b69e99628cf126c558850c6396b35920696ca433f6aa9c3743767a29e9e284dd569566a20c41a9c6a94e6e8a767e6c1f436b554e938c81a506c913f368934b99ecd375521b33319f5127421c4ca0d9f2d628a90936ccd49a92954853a4e33391522a437956ea1bac54eaa333bd933266ad023a34a165acf5697c6a9922052ea73192c8c8364be63324d527d5a03897d0a1bceead588d9e1c63464ae2852619ab10a19aa32d52860c73f8cb254e8b)))
(br 144
(k 8 13 0x16a23ab567b642e49f93267ad66a1394fe9a0a79fd34f6b915a29d2acf8cb548e8a7868b5a890d5441ed4e2667729e3a29e1b7b4d965624b543429495b7a6653869165a699f895ed5b1d548b2d14a6b5632c904f6ca8ea9b3f09723acf2c49529494ad7132d549654742a5934da88aba7e27e5ac935632cd14d649aa11db88d629c538bcf74f26a15e9b1919e33d4d53a6d2a4d4989271d26a4d4f63263a1931db39715349aa6e9ba9d453f1320f66526d4a53c94a9a7b16a2669f1d6498953c4c8e2b558cb5525253f2522155b2d2ae9babc54a5203ab5d2ea9a6a4d3ec5)
(br 134
(k 8 10 0x6ccd41af35d3a6498c1416b432722656b356aae427c6e9055aa96a24146e94b29a1b3453c9b1b435ee65bc419ee9e25d36a95289906eb5d26a905b6b8a9358a7731334b6ae1ae6f4f2b53ec512e4b6da18c4b6635727f37a193113fb2953b6a872db793114da1a7a5655398cfca9882d95419fcb54e10f53e3c968924b5ae9f05c7669fabdb42d6ad4f85c66263abd0cb5a9a6b81ee9a53767690f24753b6b9bdee66c9)
(br 154
(k 7 12 0x3546e95ca72d46aae41ac27ea7179ee9e0f6cf8c8a74db1414e0c4d9d0e5f6ead59e126a89e4a8ccc3755db995d4d95a2d63a8ccfc529115888e80acf2c44da96ca0872fb3c4d90e9927e466ceb15a867a9c972840be634ff0e01f2f91ecfb3a1e9f2d62aa42d5aa0d72d12d3592d29d3c3fd9c2b9061b42e65a9735cdc9687b52454a4ee68cb5d8a9f)
(br 159
(k 8 14 0x9698ccd25ab98cd316ee9725ad723a4165a50c9ca5b193b8b8919a69dece4b433563496bdbc1631966866c149ba458a9313d0c5498cd0ba4fb16234d9b82b58b05988cf20a5ab14a98cfa0b242e5b22d59a35c6c88f1dca7dfddc6ce1d933d29a192633ceca41450ee22329fa6b152620aa6b254e1d56715d2b8b2d752ecd0dd25a6c2d92624d9a8f0ea326ce18a7b04b87d266b66a9d9f378e8ad3343db149b07bb78829ad9a414a1b3c16c7b67b145c5192589b3db254f7719224ccf438c523b4353d9c82a32a18258f6a76482ba4c3da9d8a0c5bb9bcb1835b36ee8f15c1ed8a1ed9aa767cdcb89e6d7058b759e2b50517143a9a82dbc5aa9c4749241542cf6494d14d64962491055aa9e5f20a64a858b8d0c55bd4a594a9971b2dbc2d50e4c98982a9d92141a7acac914eb567b665aa9)
(k 6 10 0x25a974f92d67867a0aa758b34999315d4b6dac989774c6de20b89b5ef459d9f4f15a9f96b2482828466956ea5b6a305998bba94514c6cf20a1954a98a7e5ac5))))))
(br 116
(k 0 0 0x0)
(br 110
(br 134
(br 153
(k 7 11 0x1fcd7b2d452d11d62847536c5b99419c94f13252a74968d7475415b857d0d514fa2652b90586e343968a0d14a0cb58a29b290c596a9b41283394eb2418cc792e9e2e218c4bd3d3d8e53cb0d7c4753264db6ae0c9b6973a8a7c8e9a72594fcddee6f1115e2a25727229a344dee65469f1d5e8c798e8d18e3a9926bd94989114c4989e6ea578afb5cc7a8c756ed9)
(k 8 11 0xb93265b111362e40ff632e2994fcb6235123a4fc6497b2db2888d9447505a8ce423b393b896d877ebd3f8a9b5c9c9ae4e63b5125a6b8bad45118ed944691da88912a31db2af52621c7725a9ca62a90c7298ee418c395cb6234b9c74d6bdb7b6455d722a2930b749b5c2f4f2459fd524d459cc6d986cc76d62f77e7f151448bd6cdbc1fcd75488d475b2939c96f0d9b09bfc9842d0d61c2d942e54a31593410b9b89ae224c5b79260c5b1aa4b38f2b93fa7e5b29))
(br 140
(br 129
(k 8 12 0x3caf4752de23d7a66c146b88798c7f162939ba5a5751d23a316a9bbd3420f6224f0e6b8992f58f2d17f43cc666dbf3f9115d41ad3e5749cdea2c509adc5726a829e63d463a573549884dee2b9888930b63595d229f628df9fc5fdae30ad7b5dbc5e95f43d8a57c6ba659a9358cf4a88ea5bc8b9a9354dd9a5bd925dc8e98c12f1d3192c8eaa24df567f18e43dbc568579c965273518ea4d7ad9020cb76f2f85b4787d2b48ea3c5e8963da0ece1ac3185444e9125a3c6269e25a9cd44d7774b84b0870c53c90e632597c2341e51aad15148af4c623aa9499ad8ecf)
(br 159
(k 8 13 0xafcb4b8a462c5264e59f350b8aef056c891d358a27c4f9ae8e9ac475522229cc757ad90c58e97182ac5260bab253982a3ad92cec72ba8e882c74961444b41864a733735af59f5130ebb9bf29ba761c4458a6cddcc63664626c5e92e8f0a931cdd9e088cdf7e4474e58e9aafe2c9b8b8951a6cdf7f7305d6a31db8abf8707713f3735858aa435896bd2f85eab413f3735b15226adaf7749cf4678b1135b3c75b25dcc711d63888c76a2c533c3b91a57ccf2c6bd8eb64c618e2eebd18ad70f8d74b9ac358be6b96d2617ad917a8708e91db8d448b6cb1e476f)
(k 8 13 0xb2ab42c4fe49a7c4a5265459f0f14f5965217a6b95c49a7e5a18c2229f031d963ad94a65ab79ac2f5b218b7794a4c94849a54d59c8c9354988bd88c765acfb3b1c5d67ab297722c49d8d455e8c718e2a6cf6516e58d7a18f676788b2e25e99f67b28c714545af45eac6ded99c87b2c4639112ceb16cdbc4f89f5899e17a588c78edc48ec45b3650572c55a2c5ae127a733e0fa93e188898f577705cd8e23d70fe071b8d9e879b4fca65b35)))
(br 136
(br 129
(k 7 11 0x2eea9d55b36f2df3d0c72c67a2e44989fb7d54c96295911231532834e4c967cb429f356c89ab3c6c89796b16ca1b34f1b3552db3905cb1d8a58cb6a2314a8dbc33d1e4b8c563e1caf98b579ec744e412d7a7d272a1199a891d96b169e3344db24ee1b23cdd49dab82ee4b2faf453ea29a91d27d8ab96385dea2bdce469d77a88c927c9762dc66f33)
(k 8 13 0x1510b79277326f3d35b143658a5a86299e995b82dc589dd37bcacecd1724de7a2e69ec54fcd45e4d9476ee2f6d9ae84fa4c631268b12d3d9c88327c24c17c53259fe7b530d659c9f22c678fe4ba7cd65a1632d0d629f356cdbc093b3cd46cd569f5126a5b817c6b1deef6f1b2938e8c596cf67ebd06cd5418c936cb167a16fbdb66624a422d7ad924c26d3d53d6ecf9c81b264d94895b97c948b88c6b76cd9c2f5b215c6b62dbc26b4f1ad8a9304cb157a07a830be6b05fbb88edc495b3a6d6ecf9684ea7ca7812f4f9ca842769e4b63ac5bbcd666c7))
(br 142
(br 108
(k 8 11 0x2cd44a8ccc35d321c4b9b88ad67ce42b59e2dcb9166e25bdae4c4b89af51a190517166a4c3260ab8dbc2d51e3e89bc14d6cf9ccfc5de6653d430ad439513bd9e72544b395a9ece6a6262a8e744f6a2acdc49897114ea3750cea4ea22db872eb719e88b1aedf399faf4a7aca0a54d91b6f45951185a0a62a8d9ca88a8dbd7335969776a45b97ab99989ecc49e891dc69f510fa59d9e123a7a7b514c6df7517a679310c68bb7ce67ec709b5ce6235c98b1e660cd52d05319e8aba86baccc26f3226b7515a4de66de4d46b935bfdf67b313c85ece4588a55c97b3d05d98dbd165d4b6ce4a19879ccf450e636f9f8998b12cfdbd4a6c5c97ab596f33c4baf7351af33bfdccaa89318ecf9c8a1dde674f2d65bf4e5c5a72c5ae5c423d52cf2da6cee29310f6f4c42f6eb3fc3cf6a303)
(k 7 10 0xbd1439ccf457a5b3326a819614e57b5104cdab0309a9e4febd9c82a4bda8dcca8cf58ab916f4ce0625a26c9fcf55331628a8cb45ed4c478a94d85ed445497b39c389b2f52b3f09731d0631cd70367b245c9514e424c6ba089340cb55329))
(k 7 10 0x992754521e17b3d4faa4544cfa9ce4678aad449bd0e6633ca8cfc5bccfa8977566670398b24303619e8a9151b08c0d467b3f4d672544c718e5d427551a7ce6ef352823c93a3253919277139bbb1c0e2bd9ccdea30399b640711dd530f5e8bd10f33abcce57aa915530e546ef4f9cb666b29)))))
(br 130
(br 98
(br 129
(k 8 12 0x2a32d171a49695dea22ef512a33d8eb644dca7ddea22ef5148829eee9bd459214d14b77bc977b6b265b110a958aa219f6f2d2c3cf66a1115eabb514fc13f59334d58c5e377e57a8d366f1925a626a24b56205ec65b279018a470a1fca78cd441c48eac70b2d0c2a24f60a3334da96ee43519119a89e4afb493d232569125ff0b8719225cd62251931cbe54488c64ad53ddd9f29075baa7e1ec9f0a93c95f695a8acccd3d9682eaa6de5929d13226562474bd535929111dbf84b1ac9b17eee5bc64e1c64ddd4e13f7f63850b250f9baa6a331)
(br 159
(k 7 13 0x2ead929f11262a68afacab199db8cb6233d0bba7cc691811135cde329f1224fd551d1b2d7499110a92f52e8f19b32553376784459ec723258a3a4f51d64aa4649b20f2c92468335af54f510c7499064748724cbe464498bc48eee43a0d4e365ae0bd549b2c714f69d4e13148c458e6ba4c4654f2335832a33750c953883152a7bbc44f76f)
(k 8 12 0x544346639e426d8f5154ca416f4fd4692c917a5c5114c61a6ce6e09d25c341926d8697ab70d95e94e17c5fe1ab7ab98f1e2a419351a4ababd14d2a3319bc36f65fc53c5ed452f7711186d5c2522a37188ddd31a48c94461b374f8d911d2eb69295b2790a56c971294366ffa7a78a7ca51114ad9bbd44489b29d63ccc88855d0ea9157438c95baf491a630d1495495a4c46ac359263c784f498dbd930d11d6c90d64aa4649310ad4b94f2325af6a60ea26f85a89c450e920a952e166a52662b12e311292444b7a673186b253e27c4d8a15693d2b563294445295191b658f2d)))
(k 7 10 0x5044c543539312624da766626ca19c4a994b2407f5ac0cc78c8c740c2b48c91ac740d63296692918e46606b1050a63515892927e81ac6336f27a01ed3b318cc0e52a76488cb242c28ed467e24ca781adc27e91a8424d2e29e471958b1db2d7))
(br 134
(br 108
(k 8 13 0x4e42bd933311d62992970c3d7cd7648b6d66724e4c9888b2af4538a7a88bdb7ad4b294e222c535edec98e85851153d7c9a86ba9ebf7924257e236518735ebe2c288a25aa08dd3b0e975edbe5b3f1511333cc757a17b53968b7a66d550899b5cbd23a56b556a2dc4596f4cd362d4970d55d54e4ba6ebe2cf5f0b3a1d6b1da1ab48e82a4a3676152927f3d5383d92ad51525ec7435cae53d4ede3551d99b1593312ca11daf98b6f54662332153b0a9f0f5f0c58ed467a17a6aa0c21ca754d92c5165a1953af853aae63d9453aaf535e8772bea731daaad35e5a0b78ed4423b5153e1cacaa343187afa862bec96bd867f23)
(k 8 12 0x91ae49196a034cfc96975e890cb40966956aa54364a9c14eaf276d33305aa25721fca95685484faa55a29e5118ea7282a8a25732d2bea8c86472905053f2d9191d12d4fa644ca96420b58ecfe22c501a552c925a1556e0a23d9a552b9171968b5c86464767f870c945b5ebe2d5119a8649725ee6e4b58ea79989fda488854b253d98cb49f8af99857d052d4fc2dca157a5b33d293f0d7b78c954d3f53cf4262c957a5b33afc858ad5))
(br 136
(k 7 14 0xc90f64e4bd98a9d330f61aa2ab6f5ea0e624c41d4eea55a8555318ea942a66a2ab1d8c88326252c765abd4bb644ce3a19333a28aa93d64cfe4257caa84f89b64e267b3f4c42c68350b3e5a4fd1912d9fd8c2f632096cfe9e2f63225b3fdfa4c13fa7af65b6f3a89931ca7af507550a7a5d196384da955213fa7cb40a26b9f93d98c657b1d09696f0f6a79ecfd5209e98cd73f5e898a7f1d81b25b2c5)
(k 8 11 0x31c948c74bb3425d5a66ac41fc18c57e7e8754a9e7a48c9fa06890773a903419eeded509cc750631c2868353cfc08353cf67e43918830a89dcb791891319ac8eaca6149fc750a356b78d44fe86859a92d2ebd08d63817c96c75696a2461444b4baa494b1d9a2d40933acfd2354b356e4b51d0965a9296692921e3b6f0aa5a845ab4b58e92966a9d92d702ea5e3a474936384b51d25b759faa44a63b036483aa544dcae5393f43aa4c76a8c72a30306b48cfcbb922356432323a12c9ea5225c755a6acc57ac5)))))))
(br 77
(br 181
(br 99
(k 8 13 0x97a4296c0497a424bd5796b2490833eeb393c8dd097ce5bac9a883262aa733c21c62b3e9f6f96e6c3160a0bc18a6954b3c64a9e0203f64a9e5f870d7cccbe5388aa9d92080cb686c902fa855a22aad2e593334386297c96c54364bedd0ee1bad91aa356ef012fdcd6e53c4310162822b65ba5f11a1873acb496a677312d3a8d99992cbe0d2c913a3ca84d943ab464a9d9e8312d3c98a105999e429572056dfe66a562cb5b21ac5b8b786ccc456fea7b3dba9706794b2d4bc8a99e1e54a698082872d8687729e5e133a4c544c5334be930d15a53d53ba867ab44aa9e922250d99cb4d301648c90ef0125e9999ea11154065e8ecb5bb0f)
(br 114
(k 5 6 0x90a02b513759d62c50af948a1d9e5a142314c77b1426ed9e6ecf)
(br 134
(k 8 13 0x4ce3add1523b84c5b32d53896b643fc54808fe99a1c1d65aa75c86eae49987922e6f015bb5428480b65bacf0b75097219ea78081a443c834ca1602b74a89710f96834c3c14996a6387a9c059e6aa1d52c50c522cbe02cf8987cb70ea967a661b27901dcb59f530d93c86b33d539698d2e116278bf3725c2cf2d364c636517971424e8a9cb5ba4ab3c2766e31ccd6e61d0f043c3cf24e9378886ac5f376c8ad21cd508734aa43cc7e4546acc45e959698c276d225b013666215ad98aa2d4e12d9484dd6edd8a84bab5b255ede21e9b98c4ddbab7d59ac55d7b8086b364f22af019693709e5c9016eadd3b3313a5d5694b83da7426f01a48b8cdd5f6cdd42675fcbace9bcb6622b47b3544089bd4e032d0af9a55ad98aa9ceec9)
(k 7 12 0xb923a15a8703b8f4f656a9e0ac90a88f37b828829e61e2242a7054061f4f96b1415b1919557e6e8b8a856c542a9199683186353b252ac56c84c55a23d318e834dd45d4d698a54ab8a79ba2e2ac90b76495319e2d63b7b9ba32d513318796d4d0e21e9bd4c1e43d9b90657add2ac5809d321))))
(br 205
(br 98
(k 8 13 0xa12e467c04588b19994e20b335bc0c06f6c9fd4a678a519e21867d3c7ec93d8818eac91150d51fcfd03649ec4b592cf5393f33ca990c242cfa997c2f882cdc9e17d4e679ec8e921648649ed0f279011711f86c979f9ad6e95033e5b110b78f3cc564872865a5926e405ba09767c442de3cf3969b562e50dd5899e54ca9a0626e1790c4297e7e7b043cbe2dcb6a69fb3d4e1146f0ea509ec53cf6a515307f1ec0c963dac49f89296ca1a9b3d2e04152f331ddec13e9e10f0dcb6876724229c86d9c29eca59ede404a721acf2d96725f4fd5e1e5b53043418de1ee83c78a719f673dee640492e1cf32dcfd0ea919e358a7ccd0e086874185f21e2f2028729c17fc3cb602cfa98dd0dd43c8e896b67569799adc4851199b3c96c7)
(br 100
(br 99
(k 6 9 0x2df3350c14c2b4d26c8ee4343a0c2840d2a196c059f5317b4b9724cd2f33c29f0d56a5c2f8b60d250ab52f3f80886a7ecf4cdba4b)
(k 8 13 0xb91018a8cf43ab45c9d29509d5692e1b296cdc25d3713d4c20d0e15f15365ab3f5381aceb152428ac048d2ea74a743c93a0d69d50953565b2dd5b93f54c694f60791387f2d3655aa722a1d279678b9153809a65a07b9fccc54e5b0188add2a1ec8a9b3672021edb22b46f4dccbadcb79ee2a6b2f62f6ad1f8b9abe2891d80b756e09eb709d5bb7480ae4f733050e5a3f203531ee62137bdc067e21c245aa59d0608196b566e3f02db550f530bdcbe027b8aa9cef0d0ac919b8cfd53b3843ae42c5022be3f26ebb9eceedd9983f2e54f03096cc443cfdb22ca6910ed96793f077a48cf29ea62d4a0a5e28543a9ab67f2d0be15a21d6b3f53c746952e1d50e0d29750896d4cd290f3f53c36024fcd954c869ec1ee0a0973f67a5c23b3f67a1dbaa9))
(k 8 13 0x1bb0334a6e8dd4385f48ed46a67f4cd2ea50dd8688eb7502b71332e56e083017db283a792e66b76eb1c2dc0a1c3cb6a6c7809ca7485b10ed9096c05113646d2556f0d11d478b6077595095ee52864182856e2d92f4f0b64bcfc964b44765ad9a9b1dbacf19e31c5bceeb56c85b88363c14b518e5aab404859f3786add020f6b57284399ead63a86022331518ecf04e66eb786850adc5b63c05ba4548326e1ed1596a843950d5387b3b87b9bc29e3a7baf8f74c9031dc6caa4e543ad48ab7572d5)))
(br 155
(k 8 13 0x6a98a3f1aa5ba9c4c61a16e7e1930d8a86c99250c0642cf0b514eb96a8cf151999dc80a9d9233d510a11da06790a92f87e57a06a73dd8a10581cccf733efe13315e3bc35ba4054ec9064a152a4054e7bb145e7b18a14eb56a822b03d3eac6e8ef331019090581a9d921baa92bc72952c567840c4e40f4fab2021e49d13162c1607331aaf72026495e6cb3efe2dc202b53756ec50ad6c98a6eb3c33d3386a065dcabeac2027bb8cccee0af86a06531013ddc54ec91798c6e8b95ddaa1aaa72a59240ca93958a0b56ca9c0754bc4552cf103bb9575df560f2a8c0e662e2a96782fb543f1aa1fb654ec911122e1a12235592c581adcc6082b269222ca96ca9ea64b)
(br 75
(k 8 11 0x14add14e374633f1ba7920a52818e66b76eb1c456021ba3660a63998dbd4c474751b30531ccd4a222a91bae558b14628c58c8c73a44fe22c58283d96223d7fb2931b9a849cc445566618f333c94f9fb65bacf20240d4e4859e20650abe4b99854e2ac74843d8964cdbb0311a929018e8a191d99c0dba31a88476ab0119e33ca70fc34f315303e5f29d8e375524b9f881a9e40efe5fc4e63177a18c55489fb658e4b2429fb3c9ca861b263a99e6a72fe23b4f105376077f3185de9e6325cccf2c9)
(k 8 13 0x59c318eef7121649b2a726267864c854f530648bcf73b83dd242e496d953cfc35486b2472b143bb74f63dc4e8b96c903bfadcc73306ed4d3f678375b34f4fd0e103a78af04e5c85ed99f98c1b30d6489fc060b53538dd7b84c58ecf135a7a663dd33bf8c711d2358acf18e2354ec91798cf3b980e55a98daa64ae4266a93950e1924fe0b5315e6c98d4ec5af96c529aa0d73f25e2de7b35d5c4c6ae99d7d924cc8683264259e7f8754b3d0e3544c56267b75ee6f)))))
(br 181
(br 53
(br 145
(k 8 13 0x8e85b8eed919e1ddb3196ece40ee27d6edd8c93d17b9bca445c65b3151d20a796b160a25c163398c88b2ddb3150d53662ac53a57b4907f6756e5053715e5fd16c92af398c89f628b71155e9556ac6419319bdb15b274c8418b4964951149a8b24e98e8a8ae4e9948c518b3790b941d22a49f66d2652545291b2b713dc3a9c3258a364ee324282592826364b15ae08f6491aad1943272e7753e3c2aed75545b9ae9d94894ae4c962a7e5a1bcdd31a0a14b56f416eb246487f6a85396e8b5eeb26256594b662a6dc2a54f6f16e10f96e3cbda2cbd87f2f6b7db9dd4f5f0cb9e456a2ef73722a474afab5b227c6f2f68562d5e430d)
(br 155
(br 134
(k 8 12 0x54a7ccf1b26ac45a3434643164d263a186cb46ad14e33d5a6b96433d5a6f0913bb7552c904ba7c630dd6a92d64a2426638cb592ada18a68c63ab5552b919e6a9338e81d52e67d7d1a1316cab6861bad924296b3d52bd1115f48aeaec61d6ae15285878cd0d55486aaa72e8919e648795eab48a8c74fbd8cf2246797a44dcc1b3155e85f29d92324f767ab6ce1594c90194cb496866a5d531112ebd4fb1442916404a15275625c48515ba9e464a74d58868bab98512d6e92d67a244e5bad5d5ece0c5a7cb4d1921115c4c07562cb290a0b757315192c5cbd5ca692d2f71a1ddbb334f8d92748b1336e89dcb9dc4e70e459334eb0a0d96eb272e890b2524cf908c9202858ad3ef6b7)
(k 7 12 0x22282cf5010cd80c3c18a3cdee0b33062eae0233ec64a501abace4053f2d1394662a12f156c92d0465437b829b315629d24c48ccf5290ddb1931abcb482ccc6a8b92ab291222dd3f196e88cd94bdb14232adb297b59ce6dd6cc56babd1112537b54929406863a50109f59e5b1162b940bd57d6e8cc55aa0bdddd7a9717a6ac55b213f152622cebd8ab64b3942e562867b1464c74334c53959f29809d321))
(br 153
(br 135
(k 6 8 0x53602cbcb441496b34c516e6290545592c780d244e49cb562a32432f4994992c582c0c5b8c9a491581863e92b74e8c5a88225bb5114e81d7f4e252669aab929a57e065149899b4196905a4b272f0d)
(br 175
(k 6 9 0xe6dd1156cc845b8a72df1e0c988b5ef70d0d93757a45445682dd648258445babd47a5c649deae222dd06c8dc2b5ba4b4bb25af03)
(br 185
(k 7 11 0x80ebcd762482a1a435ba8ae5c21b3163864a0a9887bc0d716ed463a0c564c8437c069a13e6b96f0d15d96aa25469a4360ac7a0dfc05ec46daa8b743d8795452ec98180bf0d62b545cb246ba5c5eb2e2b88097d6e836385c8f64bb245b898c3462c472edd4fd5c828c725d6e105abd249091148441e3e9ba529a0c9a6ea692416bb97628a4d5c565416e90182d76da06ec0e2280b146eb94a48dd81c16a377)
(k 8 12 0x3746295d6e862c542f6badd9e90513a1d65b15206dd56b1c648f61ba64c0dae365214bc9788eaf4c9b28c958f2f771432b93f8f056b74de0bd6e8bd3f0363a0c3245ea932d8a911096aa37f5de3a1137788c0dba15abd0b19e8b1a4b1c5457a6488eddd7f62c0e0a9706b89f7b131376ee772b86bb247b9aedd4f8f713a64880d0cc5968bd0a9b08ef0d6eb1cde10d6ba7c1d529968a0a74a4cb62a5fca8a875d6e82bb74a19436eab417cea94a271ec74182a5925dc575e87b3bdec12928cb6fe44418a38cb511cbc35ba9f1611622a5925bcb6fe12da0aa37f2824169377d58b13bb1d2f9b))))
(br 151
(k 8 12 0x63a932d063cb496aa30362c142e65a32462a02d54190d8788343ede40c87c372e25a32606c505bcb58e1e606d94bda43659218b05818436030514586a0ac5202d587cc446505628d514396b644b50fd5d9d8e0a8b2529829b2c58185e9b2c92cecbcb46ad8b731925b55732f4150dab0f86c54b1a222a27725c3792ed99c9292871912256b662a5bca1887d86a36763894cb459d978aa1f431714c5b280d14365520ee404aaca65b0f5bce61a0bf97031b657a972a247464c56cec71de06dd)
(br 161
(k 8 12 0x15b0364b762a4f602c70dd9c8c913d63b75059889e889a4adc32467b662a474c980b1e5a8317a7282ef0382cc472a0b2d6289f31ce50cb97e07770f781dfdba9721a51431d05a48c97286986c5652252c92330110d64a32b918ebb8c73decedd9c831e8325eef63063a9eee4648c94e19f6163a0c94915374cfb0a326fb3e7e5b9b292283298682f6c7492c64b84bd8d6f64c345ea1b679696781d7c8e880b1c40e0a22ac986e5c6494e454dd4058f6798881c14a08cf2831564c3429b1521a80b3d8e232cf5391540433e1aa70a6b262a50602c7d5d9e5b0f)
(k 8 12 0x56ae43b96e7915f5ca2e2ad522ad90f7103d5a0ee6af846606c54b8aa92e1e4f7b9abec91b280c66433d19287825d6eb94150f8e8bd1512de6c40e2a80c3e333918a464a8b162a2a2c767882ac6c7418a0ae2a2b2486c152e59c86d8ebe484ab965312cbd5e830d1058ad261f2908bcba1a0c5665210c9cbd258f6f09fd5d5cb62aeb729a13e81eac5c98b6f8a81a45f50b159ec722a15d8e41606a74195731c8090562eac31d8b9709f0c590c66034d292819010c52c98ec986c561e33d5f1518a8c76c9cab913e4846793e4aa8b0d639ab81b152f2d))))))
(br 61
(br 107
(k 7 10 0x87cbc3656e1513bb75732317262dbc4dcd95b86ccb58a12e5916a4ddba895c9fc8896e648b7b092316e48e5b5322e7a2e4c925a4050a6cadd12a714e544a74b8c91930512f11968c543c6ca9e3b0309bc458ae5)
(br 83
(k 8 12 0x5f2cb241a4414b2c9a695367b344cee6354cd54e1e15ed525a45b366f21137218952c854b24548c6cf5a84588ab342cb24ef3720a6a8219dd930f5bc34e51b240c0433ba0d6f0d6688311654c84509334f5521a44b4ee832856f0d6aae44066e13d96886c90be30f3d90a542a8c3dcd4f1933d96aa4e52f6474e59e89ea6434e5054cde02435927290c405113664205e5b3655272964c605f2d4f4bbccc96d3c9707e54a0e06c5)
(k 8 12 0x16716e67d4c6c8a95a8a9b3d6e0af512bcb581b742dca9a99152853181897b784faa46695e1ab1536606b799ae4a9ade999535bd330cf5bea6952669f9095727c6492acf05bcdd3f3386867a5c0be66b781b145b9162de1a19ec95482bb64cf10eb5142112a136552b70ae6796b036e82068348c88cdcae19ec940c3250a50c856e952664ccf259e5a5cc81a0c54e5b230a13c95396cdcae4cc79153919072d43aa58a5f23233533548d54cd6e2664cc6c92f4de0225b01106d999ade1acd1522c519098dbc82ccdb27baa606514f7057b7a66d912d2a8be25a5599ade1ac96e9031ba485ab310cd16e8cb56422325bc5606a106e88928b244ea856f0d19a6c94f40e321ba48daad954dbc5b8869924bdbab7668376a2a5106b76cccd7277)))
(br 83
(k 8 13 0x12d096b26030f2524f529a1d7c5ecdc20cea5887910d6a880c159a835b82dcb4319c40d32d3661a81add924b481105669016aadc4065a8c9035bb269a891925485e9922baa4b70a92dd93874184e592831ab0f979012df5f096c34d580c3e860b76a92d2a52164c045e94217ac9cb480c8592d99bcc44697a0432b87e8d6496e3248c86a9a51964ae413121b261b43af89888d508a1c365b010b78698e24242942b95eb561e0af3ab5501192e508d6486cb243561e432156f0d056d0cb746572bd9bc5412146b657a2f446b65922f4c9031c845b942bd8ab542c5422dc1f83f34af506d95c9d323)
(br 123
(k 5 7 0x1296eb5c4a5ba1d22a4b194b751ebd0899186ea86712a5021ba6f2a4eec9)
(br 63
(k 8 11 0xdd0a5418d92866e285ae16252cdceead080b34d9079cdd9a776e880d4d0f0693661b376badc888ee818b72843a9298aa06dd66821b23374ea832c46ea95b2142121919d506d9404419ba1de86af85ba0c5b9dc3be66422429cc3e07156aae46c8142770433b96e838ab5402890d6f2341b65727493926e4397c4b66e4dcae770289de4617c2b875289de6e246c3add0620c572c50d2228ed4e5a81b641975cadd0621cbe1b2752e487a6e57172b73bc55babd)
(k 8 13 0x25e5b25f0f2862dd01878ec26e74af52a2f45eaa5420bd9ba1ec917a2f6868d101648d95ec640ded96497aa95697c5ca06364e95e874b2487c0c4561e364e93766ebd2a8294dd9b8dd2e646d906eb266f01548086c5662c95c90d6ecdc6e8dd94a2a374649bab921c3c435ba32486b7573235b9dc262d95e881ae46e93a4c5b2bd2a8e931c6eaf51a0bd8ca0ad9405523742f6626e9af152326e9ae74b6419ab93758e3a643015ba0c2f55a2865f638a94046aae4648b15e98edd3b85ca866f1ba4046c97adda197c648dd5e8a1abec90c791b74549218cae4de7721e3655263972d717891d3cc715a15ab11521d34f8cb2523ab8376868d6397c6ea462e42e6622e54255ab865c2b80c3c375b25cc8d77549dc64864aa50fa990fa1b5caf6f))))))
(br 69
(br 189
(br 145
(k 7 12 0x4544857a50c90aa592d926e478ee2f5b2244e550921434a1b9592b93a40aaae9dd7a4648ed4c1dd26b7b1cb1919a1cd5b23a652464c90eebd20a8682f0ae5be5cd64351d0be2f4c717d4431e3b79498c7b7b667e4d46486cb256f0d0d99f83badeae0bede49b1c27e5214c916c85f31d5a4dc499c449adc5b9fcee1ac3ea4c87126c78caf62a17258ca42871594b25eedd)
(br 155
(k 8 13 0x1016bb542260222bab6bb74455aa2a654e2a3db55421b26b65cf76eae43640ff538aa857202faa527290d615c464bcdc45e77499b354c6b2a7970ad3ba4e72d91778c84c4af53cb88c97cb71a33462fbb89cc67567749c5431bddbabd0509dc468b150a9cf611a54a848ea422845f2dc778a9fc1ecb12f542a7a98868548869dcdf01568ad6bc144049ac54b156a844a56e8a82a5b220aa980c746b963199fb7526cd1ba978d92430108d2f8ef15a98b71babb82162ab95b88510b01365afab3588a9152cc34164318773daa67e27f6190c054e55d312e5eec9)
(k 7 10 0x14f67131539ef531925289317a9abddbb4f1ba23add1ba5ec644e70a2a535b0d943592653d45b210553b24414dd9a8dd8cb1e033f1ba2862b91535b1cf75689f83657ab924cd6c78c82e58f3f18edd0a16e86498f013dd5a5f23f0e6f192262dd0ef6f29e2a7b87722aa70f75c96e9e1674c4eedd16ed7037926dd178b9192d96bdbc11a2db562a262511ec5b1123d8b7616ca9e7f5f)))
(br 92
(br 140
(k 7 10 0x374830631ddba5c5396ccc43ba840ddafc0c63a195f9fb5c4ddba3548a9ba9caf5b21156a9924fc6bc0dbb37d584fcaf3727eb716e1b33f3be5e466b041c0f2e978225156a89f1af036ecdcc63d91522b49486467f06f1af5f31890b5cf60bd6ccfc8731e476f)
(k 8 14 0x2f5072d3750f1bb37041b554e15cee3df1f230bd6c8a7284c96684b4bd8aa3ac97284f98e6b131a989f9bbddba142cd36423ad92f49f41a1e9190317b154366edd3fd446a87b2f54214ad93ddba4061e1bacd0dd6ca944749bbddbabda886eb64375b2bd2226c9eed5afaa44049fb74f39b93f91886b74f348ea220c54c6ca261add3f82f46cabf0d91a0c668c6cb6be8197ac953880b54456468312918f15869d231c9bc3602c9157224d98685306b299533faf46b887c8cef0d8ab772eb714e378a70a75bb24cb9eedd4186aa9e1e2dc22a2b9154066eb7649014561ea726ef7096b56628a95f0ad478d9454f729cddba3761e7fa983594f0d26f010cbc566edd3186ab9416e836c98e3247f72c54cb98e4566e2f441b54c953c364743))
(br 100
(k 8 14 0x1525f27e988a95082f93717cc7430bea986ab48a88986a061039bd4c3d937a9d5cbe2dc27f19435b2a93bb74e908ac0d0f206835b8a9c0552d710f1776e95a5b844c34a92b5af373193f2c64feee7713f6eade461ba0bf3731d5a6b98c17d5a15cee3756f23cb9ac21e63a189197c246572fab50e10150ac44fc9fc8e321ad0f0d986c8e86ad63805495eef3f91b74ee43c18db2a96bdbc22aaf2c5432341dcb11ae3aa96ebdc9e92322a8daf825a1e2f4d991e5c10caf9662b37a1886adc4867b4d21a8290d16f056ccfc878f64dcc7156b9d225e32f679f9e618f2bcfd87a9a0c8a84565ea99a65a50c3c9fb0a1b389a9856d4e869087b54cde02a7)
(k 8 14 0x11a14a792366e29506d90499070154880cb441cfc30a6b44cde1add086c05ae24d0d6eb543b94e0a940e6e40ceedd58858a84435b280d0c365aa24d014faa480880aa53e1dd63195684366ed714e27a8ccddae8d02033fcb95c8c9fdae4054e830b19e93780901365524fc3667e9348c3b8d9093298d70144cdc2872d4e4fe8386b756ecd1b29e8b1a8891b6431c0686404809b2d51d2b18c849b756ec70a1c8db27489c8879199b90e3bce411e4b8ccb67a23c8712277a8ac4264fe94826ead4993f91ac6331505f4387504f3a9ac835b95313f8c8feb123254cff1d3b896ce4afcc5430de41cfc4887f478a9a2b652333956cdcaed916274bddbabd))))
(br 59
(k 8 11 0x2c4d918d192a4435b2090a8466d4257cb8b510d2f93aa153c05aab71156e8b78aa37552a510d6eaddb2434dd1ad6f0869d542a76aae4266b5152b11ba5a956a243521578a116255d5edd12f6ea32b937854ad4a1142b91032a93a22b0d22b03cb880add0399b766e2c458cfc35d62554bb349989b931b7a66dd81857b75ca1ac20315a690166c8429e6f038c8376b33310d5c9ba374d63745c94301998d54054f3721a22b0d2b94f235b9053345a99aa70f750b7552c9)
(br 107
(k 8 13 0x9f3241e62a376a23746e9566ab903cc5646b7062ad4c99f897a0ac50fe53ad52e2e49320b033de6e4549319249d5c4ab66460feb507fa886ed4440dba559aae49c94e2431536646b7b090d1924dcf22546c9013652a6313780a7ea32126a0dd6e868b74a86b24d3f3f26f03b999427d6962a5e22a80adcc50c93562a25602a718af79b9211b23262a27ed940c34e591a243656a13b1526f21111359273f4f8c529e0719)
(br 83
(k 7 12 0x192a919233c43552c99fe6c24e7e4fc9fb359e27f1964a5c11990abcb50a12752ab76a85ba5424e7e2aaa59a2a41534d9f962a121aaf64cdce90a1325aa86a061b2d554ae424c4995552525ca1b6061b2648a6ace59e6f3f80aa6e63246c88295101908c929b019faa48e90564c0e9e101b9cfc64a03212022a26cc74a6c067ea940e32c5)
(k 8 13 0x4dc66cfc2b96e4bd3c54a2454c648194226f03588f7578a91941f4ca19a57cdd130d5bb742dcabdfe464b83955ec92c44299a34aa66e0fea90af9b95c972dee6048682a2d5eff2311a6e8f76485bccee615e3715c3253eb7cbcdd123257f0cb99e6f1fd52193032a4af3709f0cd49aa66e978c81533f2b89f5bcdc488f210b0109f49a07052aa5e9ec51156a992374c99986f1aa99cdcae324dd121435925c5bb33027eaf15cbc8d6e13ecd05566d3c36552588cd4f9944fc652eb90b74a80af059fb2552748573dca12c46a9012a59e439eeb5044c04c9868508a19bce552b76e8911532bb24466026482272f372b8c92256e95111222b144b944993333c6ea4caa21467b2499c04f21929fdcd1927f230a13c8c98186490d80e5e7f372b83fc8d0e214897baa58a5f)))))))))))
(br 77
(br 99
(br 128
(br 73
(br 165
(k 8 11 0x16a2d4428a1a69059faa4dac517305da6ddc28652434a182d3c415437f54b742886ec469a06d31542dd2ee2ead6522147926a2850d9c9359ff1c50d5e0ac12ee524999f8994169e4d6fe4154e183350dd50a645f4a160c156ad50fe6a843cf20ba4f53d42c511d3592d629778783b97542dd5482d906c50ee359510b62fc3c154ecf0bfcd58a152c521a6c95329ab6ad31d629e60a0b294b04829651d652d15a85061a9912d86ca45461aa91b21e43cc3d52c56e88727c5050e4f96cb4a7a21e992362aca6ee4f18a6099c2a65b4386d19eb895527e6a909e49e3143cb04cf7f135949aa54cd5609dd42a5)
(br 135
(k 7 11 0x10552a9c54e0a2956a132b528a057530fa3493f4f2da9542c115333b2e50c25acfc3d4d4e504a0ccca0a6b43067c6e5b53bf95310c1e4d2c11058a9829f079174c1b49351875de372da9a969ec514327d5215b949a49f5b85bcbc4be667725a4b6534f86818b7f624d24fd3d432866249fa7dee6a0d94cadc9ab142788d92d3493efe13d772ee1d3ba86a6dd)
(br 65
(k 8 11 0x3741e5ba1b60a124689976be8675285aab5091258dd33921454272dd3c82667edd5af0c860776ee5c4484be9e676edce66b713f6e94253c5b94f3f2589e29f8709f628ea29e871dd6f3f24219ec52a6a7b765a2a2a70773cade7fab218dd0da6e9976aad42a23acfc5ea72d88ab1454b7428488e656ad5087a78dd3bade679b05114220a49549b58a04ccc519b98a1b2ad5aa18a511428929e3b83b8ac2f33b756f1b)
(br 45
(k 8 13 0x2d24b6ca5f419f2d62a87135310517f27b76a63745a9bb77139524fecfa784760a5a8bc54d4a679fdec18b05142dd5483a942b56a8a0ad4a9c149fb754b5b0a9d3e6a978b514e6729a262628bdba9f9f882a9435532b504fd445f3f0d58cc86b62637f14e97809edd5094162cb45052d509bb31bfd4c0c55a99d4e29c5f3f0a9a94a4828712c5a9b3e5a27e5f4f8ddcc4d52d044cb59e4fc385a6737b09ebddfe863745a87ea797882a5ec104fa85833907f5494e55482aaa7d3144389cd6c9ea152e1e9e1aab516596a84544a152d3c6290516a7517a7c18a86d460a315830eb055aa9e7f9b)
(k 7 10 0xd64348629c3f14a67a0a7739cfc528c5968a51aa875a89a95188adca51d5ba29f0d29ebfb1469e5faf25e6a8aec4477cbcfe0b3314f9aa5e3744f8c1184e63fc166626a1472e7714a2f0dd358e69f9fdec5fc1754f629e60a3156a1ac2dc5ebfb15ba09f4f27ca9dfd431b)))))
(br 49
(br 125
(k 0 0 0x0)
(br 165
(br 103
(k 7 11 0x1bb1d3541baa58e9ab550525931d569352a5ba6acc41530f42a222b4492165ac519282862d950a20b3f2ea369ab8edfdb219282a94ad04954552dd0a90ea69568812490ac596e1c42a5a2a5ba828c52b425296aa5ba2a4ad2160a693550218a64cb412ec5548f45497250cc50d655569a4ea0da356927d3143b90a4e5214b47a3551d60ef41888ea14b2629554b77)
(br 83
(k 7 10 0x5b1a42debbdc50f4b92d3443ba22c10591f672d98296aa506c9b4c18296ad50a98293f69c99a43773b9551ad31436221ab71415b253c4fe878f10db796f9fe9c60a6254ca9dd67f8706b1afa1c375241543be8b5a8dde5ac9)
(k 8 13 0xb50d9629295a91111db8b6422cd24463aa9cb5baa50f2305295a83acb5ba9f0898e91dd3886cc4a9cb6e227f214c46e95b2da691d94b241a4dd4f8dd2e4a4896d3442ca63aad648475ba5c9752424167f1d1312f92e60d255ac9060936222b4d29fd59ac1ba86dd456c16ee2d486a5cdda08888ad6cc363a414628593144469e3bc34ab77135bf9710a64b4d9b88cc544aa69bb98917786d0eaf4116f5de1a5dc4d74f7f6c977155d3cd65a0c596c86af1d5286cab488ad5aa0c521583572229698253d7f349114b4c9a1ec1182969a71faf12d544d2444b890f60a146e83c87d8269a78628c527a14649ba1fbfddd3f33)))
(br 141
(k 8 13 0xbb9a52f16a648474fe3c1a59225ab52da9c0c596dfc64a9ea6524839f84754f64b6f7b009d9f53bf85399f53bbcb41937b9f8c5192a7a9c475e9729219e29e5f494b69e23ac908e2e45ecf064a0a69bdd2432467b745396ef6d99f896ebd9725a325b2a71ba1fafe32454b74b629f2d5fd2ecfa9e1c9e89896562cb59e4c43159e1f4324833116a4fb154f2dbb8628c953831683490a50f30562d4d9f2da7828315649bb319f871d8a472f2aa9dc5b9054f9ac1065aa7c924b4eaa797897c146a89fd05ba4be0ad91ba1ae0a988a8a9aa4c158b1113ea0a5f2d99dcc3444a60ac5a48a9c15b229c53d3d432e64bed6376bb3315a62833d8b8753d4e5b0f)
(br 189
(k 8 12 0x3cc14c9292ab8cf9fa14a983cc14c919edd9fb645ca72a79315245cb667e324a9845c14c99fb654e5b19eaba6a29e5e19e19f65cba22abcc43594f2f9f85b8f26cb7427f3142b246dd7fc7a5f0517f2ff8f0a6e3eff97828bf97fe3e3cbfe9d924799dcc6c90a4fdba4fc1bb7fa0dce663649885ce82d9bfccd4a50d3f0859f9ac86a0a416ee4fe8229b118eccd9217f98a73531119cd3c569bb3f67a5c4d6869782965f0d11598a66c919282b440b7aa54a679e4d2c5a4965505532a2ac905a0ccc0ef3320aa752cbdb30f)
(k 8 13 0x1214bc6e834b265a1ba968bc6e94596d3c9684fcb45f432ddbc27cd25265e1a52fc7ccc908b299e851bad998823b744c6a2c9098d4592a70e626262d44b6cf96810cc1ade5a4705b2d54aa797e1ca8aae909312a2cf9692da796d16f2d9783154a2e8a5869e4ae8d510a9f86ad4ae84fdde1add262868eebfaeec90d53c860d5d2f5a84fd5d924711522505b88be105969a6ee3765e8399dcc528d6678434d24e9154355ac93444a439cbc308a5b4cccd2c5a48aea833320a5de664154b2f6c94928a60c3429e8219f41cbd0c306932f056d354a50d9215a7918a5296c3154a569cd9e0db8f0db4f61d4f5315abf8326824fe5c962839734b773bcce5b0f)))))
(br 37
(br 65
(br 171
(k 5 8 0x9927cfe99d2c22e824e5214ff8648696253c3c1d6c1324f9fc6eb12b6cce976b)
(br 59
(k 8 12 0x56d8f0d533c67e3f373f0a12a30dcd890e4ed6266dd33f1e1f7352332123a97ccf074f1c33ef076f035565c1899a329ab67375b9f83661b9b2b78f2b667dac0879b9f91d4be6783a791d11d9690d64ab464ad4458a72d67ed5b7e9cb896a6a89d4cc7f15a2db3d4206cd6ea73f25a87dbe627de5c2d5922d5aa454b535413aa764d545acc4b21aa750862b4f299086b78689d07527593331fc9f89fa5aada5b3d4377)
(k 8 14 0x2b6a9e5c3fa9c0794c8876fa986ac6eb63566615a431b20d95bc14b56acce7e5f0ad2d5aa14b236a5d365ac54f9b410f5b2189f3f91132462a7cb799b74c98314fe26a62cb4bead29e96cf05ade5311530d6e899628c915ad5152c50a96e85c96e7962cb4d20c986ad45bb1409f3f94f97c34c55a934549a62213f651ab4913e6a8cf64cc44ce222a4b76e8b56ac343f9494b666354991ba9fa5b150a414ad20a5390d56b244355acf0fa4fcb88cf34905add3e1a29f3362addb221c3693f05dba471aa5f013e5f4fbb8a7cbeb625b4fc186added7331b25a8dd3a896b753e7f29e9f807fb5cb69eada5b3d43ab0a7cb59e1b4c513edd548cba5a43132132dd4f9fd6a2642153e4c90427d0a4c9754e5b)))
(br 25
(br 205
(k 8 13 0x17b52c20a709a5925bccc3549f33e9e7f16ba78a5cb499a86fe870febd8a4ccd53878dd41429cbe4cd0ec901f1feee9f062d3d0e2f675bbb3e978f0ba9d5925b83ad2d9e266a7c3c4f8c917c9f0fd2c8e862d2e5a1d59220a855ba5cd633c6ea7cfe2b41ab4b62a143269625f0d3169ed914f99833c9f96dfe96a143eac52daa52ca58ad9f9d59e15acf13a56c1499842dd45dcbdcfe8221b7797ccd2e7513a568ad6e9aa1ad428106b33e9687648fb5b9dc5a88690ca76484090c60a9c629fd3e12d2a855a5a7e750c554a1d9e5b)
(k 7 12 0x14e8b14e29d926796c3a86e9d67e10e6b1a56e23a9d03bcbd1d4e9ad550d246c42d24d699a8592973ec6a8fb4f992315313ec4b98a7de0c860755ab54629f69f3f8444ead51165d4ea414d912d3553a7740b24428b69f53d4c21d6a55d2f8296e1ac5f14e5b6497b1b45ab043fa66dd0da60860ca56a1acaba9e7f6ea7c1aca72f9336e89f21d82c9a584ce0ab713a358dd9889d21e1ac9879f76b))
(br 33
(k 6 10 0xa917237552d94b44158a4b5ba0794fcb56b9b0796288696ac937440932c5968315324eaddb30f0755680eaa988b14ada785d22a29e1a2ea7498a1aad2d5921d410e4518a314e83ab655a795ba5cfb)
(br 9
(k 8 15 0x810a79fa145399c7f0b9ada2cc18fe53d9e2a6a74fc7f1b0a15a8b53254e1535b05554dad9e4541ab39c3b052d4fc4d52f8a8b90faa79fe4f365b16a2b699a841fd429960899142ad2d5ba314538429773fc456a2ae4150dcdd6cabccd42c10d63fb753e17c66eeaa4ade6b0ef330be60a9d922b4a913156b243052d56842cb58a6aa84324dd1413559ba7a871e1437f1926e8a0cb5439b2de1c509aa1524b55a81152569d60a28440932a96eddd9f4b01deef6b998c7a2ac516a4cca742b04dd4f85a93b1517c4e94ec10a9ad8a92de66dd64850b1434b74bf96b6ecac629bb4b67c3cfb028234dd51d9fe4c5dcee2b4dd317374b67867c74476966b13a81151229d46793315a413a81de9f3314e99d2c4be675b829a5921f61834fcdccd6e97)
(k 7 12 0x15b29dab4b10e5b99e7de0c2dd2e9f84716e9799a96374cf204fe2734f08ea5e66a5dfd0f9b0752859e19f4f6495b5b83a91cc904929ea13594e38ea123a7e96094b06b73352d53879f78f0c55c96a5b87f07917a2f2e33cc95390f25cbe3f099d6c2388736469adadd2e25c0fe45b048e9fa59f757)))))
(br 169
(br 103
(br 187
(k 7 11 0x1a42d8a61dcc51f8c9199d4429069908938663731618e9213c9834904f0cd423ee6a15aa1908c93ec7db544cb766252d1b8eb64a78894185ba0d0f399f62e61f96c4b882294b62a8991b436b16e64302fa94b629c7e530c9348851f6771fd4a53caa1c26d1c2c5b98ce3609e214be3bdfc1826e8fcee142a90ba70a14be0e182a94dd2d84c18a5f56a0e972d)
(br 195
(k 8 12 0x13d4e53127a9a91d20e624f692850c497f1e354dd2d8b98677b9a88317d7f988ad90a844f4dd2da6a354ad908ad3544197f4cb76622ab750f24b89e43dfe3ad908dcc57207da625b1c2648cd0aa9828c1142d9324692367d8cc60c142a297609931d528c94c49a9b264a855a26250aa4aa873b5a36b76e8e13134f17387dac386924d565386e6a7dd42374f548790cc2171a875c8a096ca91520e6454ce644388121d525053389b9dfd8b2d)
(k 8 14 0xdd4840b6a13ecee1826ea84fb314bf2d05260aa0db4d0b02292c5c6e26e623739bdd3c06687c6eaa2637b0671bb991b1cc10e1e770fb2787dc6d0e5b6c862ad67d92e1996c314130ccb63ece70f07d93c2ea5cb6342b996c06913a5ee608a8ea94b6531ba3252e8790d0e10a3ba941525f1dee6751f618b4f386e68719c6e5b7f2f643cd5374b6456e643e924d46ed4479305b21065f1f629ec5d590c7da3a4c4a16e83054d5294dbad3d8a5b04e132c5529313155a7396dbc3ee3616c7d9ccb99829cdec62a621425b4b9f6594fb0da62dcc671bbf8dd3ec7d99b3ecb61548316c528c92aae643d58c52b47da94e72db78969f62f20c584b2b074396e6e7f97)))
(br 91
(k 5 9 0x97b74a181a50f354458b2d12f6e8c55de5b1b3ec32464d246eb65060c54c426663876eb64875b)
(br 79
(k 8 10 0x11653085199cc37552106429d56a5b0dd8887529ac5969050ea20c419a4409065b62cb7064329e509051059fa92852872f5b04190c3ee5a5bb786ad06431ba5bbb8dd4b4d5c6d730dd3ec4d7367dcb6dfb7a783165b6f262908471576296e5b73116152dda886d09954b765a833ef2e7f20a648c1528e15a82e4a67f20d8a3248a88e21c14415923ec8362cb4d218a690ba18b053696e2229e0bede5b2de270fbb79053ee7f9720a7dddd0aa7)
(k 8 14 0x1425387da9cb50fea14c94b10a8892150ad42d622a73ab542d85f0dd3e9dd2e2223ec3cb165a5f21e7d9dc29b2d629f60e61e4bec56e8e11ba995a8bede43c11c5e0c582d24a12fe1c315ba82e5eb612dd5ddc6e9f76f0509aa377729931371b791c2e2a6dbd2e3ec9725babab89752eee7705e2e6284b63148602adc5b233398fb45cb6de18abd8bc21af7733eeaf973f94d364c51824452d6285ef0e470b23ece5b30520ab53ed4ea505097d0602fd954f6296a16c96b15baa517f1dcfac93ecbf92120e7e2b40dd5296efea7b670f5b222079b286e92e5ba7b165a6a85917f968b53b9f5936f2181996c21a5c0b72d52b74dbd5c6283c8cd42375aa52c2d4b67dedeae5f0cdcb4b68d8d5a5c6e8a13165a5bdb81825b5084b6ea5b62a94e1c3d3cfe87))))
(br 181
(br 79
(k 8 12 0x5a43061a095bac3515a690ec93ec1adba3267a2d4c95c9f60b9a690ec921ebfa7add3ecd2314b9862ae6de431ac629ba7d9fc3254a385515a98aa72dcb46a8a7528a8c346289916e1ac12e6a5cc56a1513f98ab56e9f711173338e399ca89fc8e16a1ba4cad6a27f1f6a72d82d4fe4f030652b53f8d15396c663741f16a538bc99a9e4f0b53f8b553a22ab889222ddd789eb76b647418dd0eb730a706733b9c44fb39a1413ca5dfc2af974191e6613c1034bb7b2e4cd4bab91c16d0e304730a283279151aa62a9495b74674f3f809f1c2677395dfc60860d25aa12d28c54c162d3cd6a1)
(br 91
(k 8 13 0x349516bca4eacd72f06b998772192d2feabccce64bc979bad59ac649416e9515fcbfb546e99377a690d21ac92d50e19798877256eebfd043bcbe0b3319dccfb15b33eea628a4ca44e52da79290dd3bd36677719e33c43add94d218a851338ad2482b645269e6783adde672da094956c6ea6614349bb9de5f0f29e3751597821edd3b8ec4bd424591c3997c08e8b428dd1d4ee19c5f6c8bc184ee4c5b243ad828299414bf770baa5b97546821ba7729a18a99416825fbba5f7311525edd3bc3e6653d9e83)
(br 103
(k 8 13 0x296a7c14376571110650d2b368c518a6ecad4281013548dd18b2d4155a8724216d0f95a9495a72152dd1f69590e360c537532a915246d4b42906a112a95c3e5a096dde96a1d74a7c3487a9f2b22d044b58aa7b264a52102ddff0e526ef2da58374b7871bb0f0875070ebbd2c87caca59f74f8d81de5b0f10d6e9f74f1736ea1f2b2190f04729cb74f39823b1486843cb58ab908724279ba943286730bf4b96ab506691ba7d91b3043ca0d42d5)
(br 67
(k 8 12 0xc9a0c07647466c13bccc43c561baa92d9155954f052c3e855686ed946ed046ae971d5497c666b0b55c80ee8343e636d03bc361f435690ce117f1925ac744aefe97c3e66474ab941474be143411ba50914a5c769e5b3f85a9dc55d0fa097cab9b752c5ba78ad157a5c742667dedeaf412f9fc664852b05b86899c3ca7ab65b10887ccc67410b62db732df0f3bcbcc3c7486a50888ef0d1987db154a284c507719d2c17e6621a7721a0d5a215112856ad5)
(br 82
(k 8 13 0x5d4c5099a147f86a561fca729687ccc434114e29757238509ba7f192a72d8a18375b0ee33cce1e690b62d486aaf332a36fa5c743a87fc38dd15bd78bc1f592a72d93387cbc9592b08e87cbc87d6c5e08ecb96cfb3f92f079b4c3e66730a8a9e5e0a4d454f2fc392fb99f64b50d4bc86a92690772792d3652ba528297dc61e4307d9dc1a51d2f9772e30f3ecee2fb78156eeb99718797c1824ee36ee87951b99de66324fb27b7713dbb9f6b99dc47577a5a564f50d9796d4e4b52929695d951d105b98b513d53c170f2f099c36e67d81e6e733c9d5c949ba0f30d8297350ddcfe33)
(k 7 10 0x12f53852e63572855a2d5112b48add4baa6614e5f374674121e144ddba90d99cbcea224dd12d869143b8e61722f29cb6266bb9de1f2f0b929cb64cca7a5c75322670d274225154eae420a7998a2a0c119d2d3aa727a5083b8be33a59772930587ab4d2c9))))))
(br 193
(br 25
(k 8 14 0x53c8299267cfc978c92de669705d27eee5265e15dbfa5e8616e9761c13f4d99a5f739fc6c9988ee1d1925ac3dbe7e38ec3c6432f3fb2b5e4749fd952ec3cb69e03549f50d36ff3306ea5b650c5969332670d315bb4dcbcfee72b10e4645a57752cb54e2aa648fc2ab35bf961135968a58293f51bb8b4d24d3d565f7399896e7c3bedc2673596dfc4d57b9ca664ce5b77a19211bac3ce422a776a8376e7335ba7464a324e533829336ed448a88eb3eee13543c54cfc3897a94b727e672da78c925a6ea949f1ba4465a20c772191135adc6e9511b355528a8dd45465eacccd924b53e75149555922e75123b555294f266d50ef2f5b8851853f0511d2f8a523ac93084365cee8725a325050ad8cb56b2484106b7316232db283baa4ad21c56905549d4164c54ba963acf9fe6cfb)
(k 8 14 0x2167b3f0b2a16b6670d5ada2c53142629aa97adc2f82fc3486374b56a896d3c3bcfc64a0b5b077cdcbc1b2431df360ea77adb556e12d3490cad825a493490f36474fa0cfb0ee29cb616cea3546add48e8b699172538b912aa72d92e69648338e7870792f8a1a7eb519b5dd879fb254e5b12da1829e6e7e0a1c767e0b27797e6c8697528ad20b7525ac515a8318aa51423a94ad51514b932414dd3ac759e374970eec90374b66b0955c95a43649a49586e93f6490f3625a29e9f9ad939b4b9071d0dd5296a33d067db550e0fb209214b58a0e6cf419d409c6c90d2e0e63b90c2ea6bc39d48f2f0c50d9286eb873a9f633d06d50c91926ee1c15ac98a9756ea5cfb358c937425b7552686973ec86695b83490c349426b043a8443ad8a10b996a9c2e65a43cd96c238472254e11c5e833ed3e03))
(br 25
(br 205
(br 103
(k 7 9 0x12d4ac95dfcbfe1c4b4ea20b39151a4cb54b77096d76fe292a5cb6ef430d561e724e6a261ca48c52b462e170e2ba75296ef4b96d3c968c941490b56b2484296221c262c44d32db2812f11868516eb97b9cac626960b7b0e5ee72da095518a5296eb7a5b1150e3b3f)
(br 67
(k 7 10 0x8698b2d12b2d83be9e9613f64dbc5867f7350c4b6828e9aa2853f4bd59ac454509f6a5a79fc1294d69e13ec1a5cb6fe63c77b78214a14f9ab35086d872e22a9d2d28acb6ff41135c7915a78a51354ea5b4fd3cbee733)
(k 8 13 0x14e3744cd6a17d4f3f3ab54429c24bc1dd4f338284fede25a9753dd46e82855a774bcccea142ad12d8a8baa752ea740b245dc4365b4b20a3a8533548ea5b712f8fb354969f7713bcfd4e4bc506e2829f73f135161cbd067e4d40eb0db0aaba797dcca18b8d052fa48216db0517350ca371a88b9c34fbb0dde6626b1123a2c33388858551349de5e25f553adc4e128a4b69255666a5ca6dea50f2454b9409c24553f8297f5dc25eef3f1ba87d3c376226aa821ba60f1e5f73384baaa2aaa5e142612e2509dcba5dc97d3c0ef2f528d96edcd030599adc3ee0a304dd948b92d87d8c162cb43aa52dd0fe2d5ba0ff2960882a0c6b9f9348294b968754167e5b8885b20c6e8c539ccc434fb39882c34b6a7129629f67f4284fd8a6d3740ea27b99cc6e856c5423b75026b08e2ee8a9bb2da79fd429f)))
(br 103
(k 7 11 0x5c94b829c28717225ad95c5053255a750ad368c9456ea1e58aa52629694b53e5231573256a5cb69a4b48894b96d3496a86a5ca6ee4ad4550c6ea0a61d7796d2c7092b20d9225ac51735bb76224b53182cfeca69139416ca242a1a68a59ab54968bda5d879f95da1818cc454a0a365ba7512dc3aee16cbb9dc5e95a96971d)
(k 8 14 0x14b3b94e1f6a72d4ead51165c820b334b9dd5a2744e92ad9538a714bb794f750dd27e973bcccea1ba2fab4a740b240b6ba8dd8ed2c5e55cbbaae7705d51dd78be976f65cfe29623b4b4ae7f111c282b654e017dde234b3ec23ad9308bbd2e227d97c95a1e7d85c63b6f05f57143c6dde967799a942b44af57753584b8c34d4bc2577f4bd0666708959fc6ae9e99d04a7cbd4a5cd4b0d962a94998feb509983ea1b48eead6aa1c5ec96a7f2b4b9f64fee617755fae972ee6cc3cfb99adc52cd65c9f60dd2e7566b1fcb60ea5d16a6d0eadd054a0e6614c2e9056091cfe46d4b3ecd64d053cfee65bcbb977b7d3ca7a596e220ba329fc6494c3a8fe4454e5b428a788e8305c94e9e14fabd2ce3b5f73239fc5bd4fa582e78ebfa9ec5b99ad429f)))
(k 8 13 0x9cb569fb3c9f8fc4d5826282f8ef4f6489f0d56094a870ee21d833312d2fb3d421dcb7a94608fe9f1422a5bacf2383154211f8e9f0fca74b14a2575b5b94b50d9e2152d18ad90ad8fcada1d4a52d43678868218fadade7721c09986a0bc7adade5e0612f8eea513a6e886c155a87296a1b3cd225a509ac30886d5a1d3f0f3ec1935b5bcbe07950ade472a29689fdbe22434f84a97c11c5f5093f504d56cd6d6e48417e972d12d314a72dc8f3f6786ad6c2f90d1ab15142ddadadc9f8adb7856a649fadeeecf3b889374e113f2f8dd1bb2fa79330ddcbcfeb6b727e22488b748e4b411e7f1121a7c4e4f2968c529c22a3ab79fb3f1e83))))))))
(br 110
(br 138
(br 91
(br 135
(k 6 10 0x94c34a7cd55304cccea16889d2a68564d948c933b5cb42b333a7987a981466a126c199d3c49d4ef64ced63250529f29adb64c397b56d33a786ccd5531599aaa66902859f599aa36ff3b)
(k 8 13 0x10532d9276ad8369acd111a1b5422aa9d90532d93ace44ff56132d967c74b39426c84c4eb5b0853493b469ac4291acfba8cf4c842b3e3ac92660ced949896b3c67e1ed646c54cee44927650258d2772089f90d0ed92ea5067f571426c80831b33b6527af2ae0cf1b5552787ad92d2ca0e73f4ce5acf133969339fb64b291996867cb49f9774fe83336ceac266676ca4f36830c91a65a08241d0cc56c84698a1a506d9ad82fab417e7ec9015b879aceeff5b0bddfe865ed6babe5c565b234413b64a15691d64eacd611c08e739ddfc106a136420d432dd58739dd3d9e60d3b2f65ed7f9df5c17e7e2b73f07f7728696dfe829ce6e6697))
(br 92
(k 8 11 0x3f90f229392771946cd443cd22b51b2908325efe0ea4511b871feaa26a752768ca367341011a47c392f7b46db21b65b1d13b4b6523143a8816290c96a766bbfa7266c1ff365b0ea3fa8503419312624c58b3503a8cd425fcb741b9896a772916b4ee528923a4e5319a92d949d61e9f0d60cc0d3394e9043889d209ae822869d9419faa6cf06650487a1833a89d5025bccf157546ce6b0abaa26bb7cc459e7621e0743688cfa627524a506729d04e8cd420c61ad0e9d81dee1ac9)
(k 8 13 0x12623447c3ce42648a50446ca61ac920a358acb14a9a6433b9929224931ae1e9f2a2878fe2529f9d5a205b34a1c43d32850e6932e67f60868c74c48d10c14c91f0e41ce5aab5103324d941a1e13e331d50f0c936506878bf2e0d2c915b4cd927536487a76cfbf8cf0cfa1c3c33ed627eb683b3846b64c95b42ded1132d96795b0994a92d40db46790f25edf7b648836acc4648cf6c93b069989a2c94b9350d14c6cac987d0c6a3649f8abdd6cec912d4ed9e0cfa1d9d930f13f6c895345929735825c833ab24991b43a9654a53a81015506d5988b7d9e52d112925ca9ace4bd050f68d0c679b25d4cf4cd920661d46968b252e33c9f87dec4f8d967cd542ad)))
(br 136
(br 91
(k 8 11 0x171414c50779992d6788d6cb2412dc1d3d739989aa7ed93153309fd5706b9a4e360936c896d9cc98e67767cfc20a678cee6139498b96cc3436466c5a7ccf368308e8d9959aca7b3c55cd667ce498a3a53e5733ac8c51923144eb64ea6b14f9fb3c4359253d7395cce5a9712d449923663a0c18e93ec523a64b64664e49e889266a2c52722644cdc63ad9050ddd3e1a673294998f5fd3f1b21de7e324b2c765a12a6b0d21b6e2a19cddca88596579b24db22eaa88930f9e4368d5baa76724a41e63b510c9428a111d1d3c97736d965b67678cdb1f0d3149aae7a7192274935098a4acb4cd74f7f10db6d5c6c982ae84a6fe9ca841b6fe8eb166a2e6770899ca3b4f86dde674b)
(k 8 13 0x2641ac82ce434a5b4b4fca42759206b1fd8a2ffaf49d2d3f3312f12d408cc5be5a9f92f2b27ea58754bc75b2a50d95cc1fd334ed2cce36418b2d198968ceab7323a4d47e272d911db7d4419a1cfe99d2cea2668ca5a116a29d648418db2d30440cbbcce96253651d65a5cc3f83fd46de1a6674b60b153e5441d656d914a52ceb39033bd8a62f6a89d4fe4fd398cd04435b296992296726903a90f3f6c8cda96750f2a59c89ad444acb2d2ecfdb96c759eb909ad554a29409fa6dde961433541a4e664bc95ccc30696999069f94855262830fe434952a9292ff3398d2c5bd322649fd9e561272d17333bfdcd8ab5))
(br 140
(br 98
(k 7 14 0x4b44190ede19c43ad8fe9906096ca7c3c60c0c40cb53eb923a0d30f23b2d23a2ce8787a4d9e151b9a4cadcec66d064ec609039b2d84a53b545261268135eac5ca7b6fa5cb4968c192860dfd4b9d91d416a3030d62048ea536749c3d3ea9021e0c93968b3a7f4b8e8b3e0ccf56e562b7291022b68194d74b299e364c149cd61eb7)
(k 8 13 0x2dc64d0c4fd93310c9b2a763065cd9e5a1b441b253a43c476961ad522a61e9f49ca421d2a1ac28a0a692de28375474d66315b218b2dd51d35a1d5250c64a3a9d9294294b1cc56ae7659aa0a11c97c19ac9a905684da11b35416ea2624b2821b41d6c8ea1e1319ac3d3a935bb644ca5a0699ddd53a2349c8da326ea9d6c9394b426b7528a5ad925a066594c687d9c3491a356cd0c6aa5a2528e9a5b3315692525a5044886d23847b793fa1a35b3355c8d52ce254662b5aa770d59c967a29a41aa87266621a45955ad540cb4474ee3e8829a54106956c750e1c502d914b8e84f1a51d87a4d52cf))
(br 142
(br 108
(k 8 12 0x2340cf334c9454145966285318429ad0ea911a12d3f90d42dd43f923393a8871312a9318da141dcca42a655252c31c3c1a3392cf41a18992de75988d412c94965cd8cc9ca7a94aca63a59ad5acf17250c1d43f95367238fb39689550ce472863eaa428a814cb16a25c53512f55033de867d9d524728ac5a098726b4b1529a87962ea4aba522cb536784c9759a8ad189e44294b9c9335bc97568cee3b315a50d4b87862239544b50f569ce62a512e8793f1579fa5ca1c3cb2a0a2cf6b9495112db3ca4c74bd584684091b4b94b043683e9e61e19d06994982e4da2737930d0461e6a2873515a4c8c6e331286a58739c94b2977520a6d25e7e0f36d8db459e09a879b8d46fe2a34fbbe6ceb8335af369732ebf905544a8c36d621bb32a29ce6e9f0f1a7a7864cab712d2b58c7a7bf860c36ae214c115a6090a55bbd2e66b7)
(k 7 10 0x5dd0f0544c1b8dde96d106b0fe46c86214d6b99684b50da5adc3595786aa4abb4527290106972d4f82a43c90a8196cc57240cc7cb486d4496a6741034d2ca5ade5b2960b1454887aa454553294282c241a0d2c4a89c887b2cc552c9041a08a998ae65acf))
(br 134
(k 8 11 0xa6a344e51ac11393188798da2a52ca2352f9c83a8c74da0b2420b39a5a1e2dc98a973968a4c4cd3e4b656256d513e95a1e990874c92d52ae662c510f5485d53350a7496a82a9648494759ca843252ba0cb572cf256648628a5a7d26c18783051b2518254c14b59c84eabaa8aa43255d2ef514ecceca25ca1d2c324774e92739ab8aed3cb0cccb3a6743067a5e9e12f6fa195d14164a5d0f99dac9c99212c62ae53f4b96ca44688d9490f548a2a0b2f10543898d950534aa592325052b66489d312999a93509ad3e1f77596526928a998a5ce4c1cae6a4ac49ad70f2aa82ce6528d2e64b94387cbd6ed9)
(k 8 11 0x25f0f0695690fb2b3c5089ca4ea29f1aa09c98e0733bd92f1424cd0aa9a8899aa4275022726954a859ec9020e669f548910f2498551271b54542a967b442a53e244d7a7e96879392dc35662c94e89d942b721e29659e1e6d21f334fa4e5243c9981a502a99890f94a7d8ac1099c3ca8a7a1a53310f2f9ca52c95484e4d27d1324d52987b154a143392733312e26499a8506266992946b15936a8673412364d6b6515064d61e1b4608e299d74184c1b38c135833d14556675950cd6728d12e25e72205922529cd753587cbd6ed9))))))
(br 104
(br 130
(br 135
(k 8 12 0x2dc266624ec5594d6ca0ccc5b88719b50adc1821b50a7eb652431949277510fd6f030546fea799d6e4ed3ea199b142358226ac1cb9151516290d46b06665052f28297b1460a36b64a42358a50ccd4ad90b5318d911d236521b329c29444699d4a4542967b3b21a4ee62854fa9c18d5b0a4d076f6b2a2b5ab77f0c612eb643541526d7779989a9b37f175b28a1524bb770c194d9e962a2a0c9446e926ccd6a6cf)
(k 8 13 0xac9266aa9c2859e20d26a91261b2c51746aa4f121d49719e49a0d0ab714a4cd0d6084aa0c8ca7a3ea862a14b60ccc06746d2d828db144a56a0baa1628466e65b20d2715bfa7c4f99e2062eaa199b142952f296089729246d42cfa291b4644fcd25b8abca434d254a97236b9a7e838a894c6c4c4419a606267752531550b14266c10671b50b3efe182a527c27d6a4cd82c527e27e566678126660a374550b3c19ea125c98a0e3220e5315c6ab44c67a5682ea9f9dd5aa909fcc50d99ad4b3a63155393f03bcfd0b330ad526635304b54e7e0a8e24ee5dcc6a9999a59ec90a2a9c67a7ea913f53c5446d9e66e2a77a484567f7b66c8327f4b498a5a94a5ccc52a9c296a2c50b64b94f54e36cdc56061154c8811e58226499b051ab70c5608c54ba95b31d))
(br 134
(br 135
(k 7 10 0x266316a29713e3156e8312e2dd06511c279090b3cd28d141678a514167ab6ca152c559496282cf5cc94839ca4d62a329999330ee56a0d9f65b5a84455921128ab250e5b894a2a9d2dc9653d4308d52993331a75dd414a6662954f4b31c0c46a663371da192926a8e9d48aa641e63ac5336252c12591d0eb29b5a356ed9)
(k 8 14 0x4f46293599b2a87088dde66958bbaaf338ed34999264754a222c14fca48a9152061de6649e9d0e09340eb7332232b0b5a077755e671da694324d0394915296314d655e664572a8713b2904b9fb3c183154f94519b94c555b7113a56cadd9cadcfd336296709710f672e647cdcfd9f2b2b69495b55c6ae062a2b625d4b3bddca5d5e673950d043373f99827607294ce7229ccf908a1844b556ea113b038a88a8a9678bd9d4a94ea843cc0c5b53a2729d948a92759f11b484e65214a772534f99a7416f0eb779998e06a7a5b24fb))
(k 8 13 0x2529e8811828d9a8938eb14608a193fa2a355acf00ee678ff9b528cd5a2b4818c8ba98256c972855ab714e1f4ad6084550a961e46ca4cf4ad1332db49b9842db5069d16750e722e33d2729d13926506ad5088314e29c8e2ddec41d0d93411824f95a1b56a07740a9d925342e89d24d0f5b15a13a872666a97e6d07196ac54e111d9893146e524c498cd67a4cc4a5829f6281829d99a7ad51823049ec8656c508e93ec54ec2249f62d3666b5a093d09d549315ada44c6971d0a2a96b6a7666d5648cf0c994ad49f895a844ea0d9ed51355365628a6ccfe3ac58c9f711)))
(br 98
(br 112
(k 0 0 0x0)
(br 130
(br 108
(k 7 12 0xa9017d1a41cfeaa2831520e3aa7106455261ab3d292869466611c97126282c152c9799a44454aba9f3f99a0eaa1237511a249414cc544688da8a82c187848c549710264d1a4ccf2c18eadc14b0f682991020f3512cb063a29250d441e51b7503da0942990f22aa792048e0f29328287a7b061ea5)
(br 96
(k 8 13 0x46d453f1b1324742ca7ea32d2d227d0f2d4b25450fbc887a7e76690a93cb22152792caf29305fcd335ac87f1263cc3d3243c359713fa7d52a10a5a7d423552d2d6d24cc13e6950a1c13ead32a05525551d10d43c3d3210d49c3c4363b5110fc4887c36824b4a5c0e3b333ccc4aa9599989dcb49fa361277f96dcc5fe5b4b0662857fa5ccd3f11023a349a8a5cd53b81dfd3e27d5a2042056e8d0915fd1a9f476a208db9a7c4fab62b1915233825a69476fe4c6d2792361e143930f2469055a11b5520649c744b61a296ad9e6070f5b8a5ab4ada970f4444769f2d6784b6ff3b04746c3c3f89d9a47f50833ccc349ac9aabb5946d2d3f29)
(k 6 9 0x4985d8e92ea50ad349262b4a8c3d42cf05ad6cad16f558a84896b511262b6835b9ad1079356c55422e25a67aa8cfc2a3314fc0d53190cfa88a5244133a5cb4daa92669686d4b6622a54b7f4faab11)))
(k 8 13 0x3048aa424d53b0a91edc444d5453e6621443aa59f2b88895cccb897395c8417fb9a7d831512699aaa182cf4ce5711a0a84418a93054228420d42ad8ac644555a262ad041d055b1550821d06a929c8a94b20d0ead8c8971823052e25d5b2d14211a2aab6ea2b499968bd821a369e8760c3c0c643c742047e754bc454a106ad041e0d1d4ae228a9314ac41c5542094c74ad46860d13113a9ac1831d2b62a88ccd2f2d182988973063a14418c693c91ac125e522fe9324294d6cc68ab7513226639a66f32d12e21c10e828946b062b0f0c623ac1948bfc3e7612f2b15a43c1883083aea0443e762530f2b4868d106d5ad88ed2c43a0c8e8830f49c656ed9)))
(k 8 15 0xa10c1358b49a497306677b04ccc703bda9c508526677b34b3c54850e5aa764b5494a6a0cba5ceb29035d6543355b833eb298a85aa29f152539732a5ae533322a11b9794d6c9a93599860c7686cf8783aa5a9729f0f1064b99e28487c856f8925a0a7e6ceebbb3eaa0d2284eb9b133cddad2e654cf87898c74234eb29a5d0c039ccc159aeea7525f1511a8ed552e2631d0eb29a593114398d949525f1587ded92d93ec46846c644d51aad8e88d0ea2449746ab62a26a8d2863494328694e6d6b46c3e1a0eb394ac12e6a12c958eb6b94c3c4b8cf8c8469d4096b5ca425cd51b0f86a744551a0851d6d7290ea50d0d46c561e47435a3632ad5b861531554b29704705b9ca842c93156a5e5a11c60a86592862ab3b0cc8e8d25a46a861f15529c2b9)))))
(br 103
(br 104
(br 91
(br 96
(k 7 10 0x31490b5462c3c13d222455e4752a429336ac148e89ac058a86a3201f279d29109e3b9013ce7ed982a344458a1b2475fe1e4344708ee6d4a4458a7323a8698e6e11ad982a5c3543553786966564152220b6d137bd9815cc270d879e6a1)
(br 72
(k 7 11 0xfa7dc041b3198e84c4d2d98aab4748932bc46a1450c9fd343fa508da293b8a8e602c5262174695685fa09f6d527e52c50a871ba283ca7f7b29e9fc6e2a07922a4c57a54286b68d1261ec8d5086498d5f4503c9065d57c5474b67121ec7311a326ca235b25517199850a629bcce8a3262aaf2867d83350c6d0b05)
(br 66
(k 7 12 0x98c444fdba1353cdd4137acca51b5187c3450ca187c143e8506f65053799cac596a30f86818d130f2660927d3db260a086dce7e3246bbdcac34ac962c6e03450a1326223249ac3e021ab2b14595943373ecba965a8c3e1b2117b988a1d054a374d21056ccd5218098d0a1c6e7620ab2b744b4515f98a929fccd21649431b35307d3189ba86631dd53c6989364aa5ed3b0fb53c39e41cea627655bdd461f15)
(k 8 11 0x4d48ec144766a464318ef0f8aab42b418eb2b98e82e6eb1db288c8aaad06387a364767e759aa0a23a56c0458a3b318ab746e9424ec3c8fc8ea229d9a44195a4358aa19098d2433f27f3b03dded1ba991924339069418c2c99fa862a434294a631b745290c8a83aab4c637486a6735959e4828831acd591dba464dd15a2e4ad419e44694a5690e9e0da474d2a59bcfdb2970dd1721ec65aa4de6623a476cadd0dd8ea548cb54da312c94a438a76b2984af8283819bd7e7f330d5418b2b763a0bc8d8cc50cdc3ba0c34a5d5a6d8a8ad03c98d2ac50869e5aa56a8456a03191120f30d56b264220c809067d11d3c9424c9114749a83ed4e2b39589d48e83cb753208b350f31d3aab5b2af))))
(br 123
(k 6 10 0x3cd942b456df47a1b5213cac458a34ac93b14354549bdcd62a10d3db043fa7e42cce220c1469635926256b5642a10993d82cf3bc4acb29349434c4a187b98abc4d47a4e5592b38f92a8562dd)
(br 83
(k 8 15 0x13d4044c4c588c742b662a1856d0cc580c543a83aabeca6ca2211d999b33f4ac2beca6cdec670d2222567e2bc9d2b62a14d9fa6a8ec058a06d515aa11ca25ca7474ab49584995f014467ec54188ea741b27758ab42b55e28b3f88b152e2e415a4ca4602c546c64252512a501959432564a51534b14e9a4a76294234c142c3429582162ad3cc55b30f1522543ca35b208d3581fcfd26912a58a18b1d3cd11364214a56ca5d8212b1d26a9b8c59fc043aab4067a73baa69b9b723b9b9fa5c215224351556a0d5f0522a454f24884a95b055483cc14e93b88ac067607b62aa454892da454d14929d8883daa4910434927754a2a1061d4f30d90ab4249452d2af97b57e6f3386a755ec9)
(br 75
(br 155
(br 159
(k 7 13 0x1872caad3a94abd90d3165618b2bc182b5624c6831528698c144ad01af8afacacb0d07557888d7e422bd392ca51692202776cd0c2bcea57d4b11288649bc8d1b2af97db2a97131dcd8cc6dd212ca0513bd0db31dcdd4c8284e992628cd520f30d5c87728462c456214586a745ec7ec5579ec1a4509bd5a1a5510d2a89e5721d49d0a0d95490bdc5686d93bab5624b)
(br 149
(k 6 10 0x21e3049ec8622c529ea695f53d512d793908d3dcc56d7cba9836b99854e6b732cb6b87818ef7211b30f0ea1d6ca2bd8b333c97b2ea16d9b99d7c29b5f99dcc670d)
(k 8 13 0x12987dac5fd0fc490fb2d2c1ed8a142c52c6a20eaad13b3a837a855a62ac4f20511fe3aa51ed82204316426f086c858a7b578a1a02b920a1e4c134d24405721247554c444e9013c840a9582d911d1d862c8466242429d48edbabcc77b21e0c1b8abb338285c9826913ab11494a450d7f37338a90d21a35715b5c3c2db11b9864e3b11af9f60c1b6abf0db5ccf6e2b44eac42c53a1ed5e1424a8767b6084c15fa51c8ad2746e93b511d50fb898c6e9154146095e7d1baa1bc8dd18266d5fa5272a10ad308a2548c13edc6621826cc54292b2e5f36bbc16860853c93ab910fb9b041a475cdabe1a33bd9dc5ee3a0a25cb661e2727f5a51d2773543c3046c94e025457514ac1878c917f9d942ad98860b663b7b8a91d0e114a3bcda03150afc0975b2c364353)))
(br 203
(br 159
(k 7 12 0x454316567995b0d22a4886295f0d4468a3a4446b6b2c364224a1cf368dd14294852d8ef21af888c9428a494e92514295a4a33548bad951190c36d2c90a1a29520a58eb65115c8404ef5f13150db31d588cd8cc3bac4455928e93149466691150d9b7c76a624a58a3b8310b5311d456639b199d55edd26a0b75b0c94761a0244679b57d948f7b9880ee649e64954da429eb28cd529192c148298afb)
(k 8 13 0x20a6c95f4321a415b20cd434f21e8d8c5524d92bef6064c8539bdc469e6313988a0a237050b19a90fa4c548a898d960ab780cf364149715bbdee8650cc9edc415b24848ece622416937ba79dc15edd8e8dd61cfb16264857b74589936fcd9f67304e5bb6fcdeac0ab4f1b37f9a8c11ba7ddbc509b37f98dee2a21b7b292544ee57b24fb9090522a82a849891550dcc82d263753090b16220674f86892da5454e492a1a53e8211b52886d6d8a5bafc859253c53e222bed36f1421633988c6dba0c1afc361f2b))
(k 8 12 0x868bccc5bb5309dd7c9d965b0905476937b5ce7fc71315f71208ed90d9a5856c56763bbd82e50b6516260b64284d98adcc5041bb9d98e6e2a82abc5ec6e992738aceea77f079305b215a33509493182853b3ee6a92c54649f7210bea4a50d253bdbc6ea62b47dae43ecd3491bb3b10586b641626b5690d648ad3042641a867f4f08adcc21b66a62b54921b112428d818a755497311bd98cb9921a48c16cd4c2584b15a588ccd654c4b0fa62962332d83d90c548a16287b588cc2b483d592c3e1734b0b1889cc5c8d95896c4357213a49365627b1fcfe9e06999a1f152ea2867f2107988905a4aa4272a4c3d4a50b04358d9a191d3756527b3998887b651186ae46e819877155696f4e8dd276222348a8873f15a79276922b46ed444646221cfc9d6cac4ef77)))
(br 67
(br 179
(k 8 14 0x21e19c5443d4554c668ea74446964748ed2c662742620a8ed2c444c621b41477569ddec3e0668ea943cb74b64fc04b7316e7f4521b2121aa41e4386428aa14a2a2a9d568829b48ca0a6496c56a32435932110d42834c35430f54b142486eb647d91d649bb3f5488ea7290b5456b646a9fc3f94c548ad6c90cf24fc879150ad24d14564acfea123ad923a0922a9bc33569e65bca5cec86774eac454887c3515428dd192859f88aa1aad10a3666a2776f1b3438ab7415aa98cb54f2273110a9c361e4650d6eb653ab920a414b25c905568ad4689d0a8c34b32b3ccafa96ad082d2d2b0b75309c3d42c1)
(k 8 11 0x79909078fa598c16d73bf83ca8b1910f3f97f3cc542a37f8a93e7609db25525515ac1050ab64222b3b9c9e40f26096e9263a7dec6c95b6ae4a4946cc767206d3642fc3c87ab0795c86c9e562285825b0b9c3c7520a6e97f87ab66a0c12ddfe637b8a85fe2aad3ec284852c4a4b04be1826296eff0f142086ad42b26435319b1929c9e77b2d86285b509312c2436c8f3bde6f564655f5cc46672182d98edef8e08f7b11d6ca434b12612521508ac568fb5c8d95890c10542b24c5549056096e9f3f))
(br 59
(br 155
(k 8 12 0x4549d2ea4e87927466159211119f92486a90dd879521ba439f8d50dd8791556b648a850c871556aa27f3c86ac553ab122a4552a2231d4548aa3a3648a91517dfe32ddb38c92c91d1ab15222446e26ab766211a475bad986ae46a972568a1c142b5b30d4689143c2948d8698182ab542c10490cdaa27eb3b550617b86ab59200d8679b56c3464e2ad5508b39832be86c073628ac910d80e6ef73f0afcfcafdec67338285749d8f4d93ede4a88d98e8a5af71d2ca3ec6672337938ad9c88a965ec6dc679b9f8afcfd7199cc41a54517933115c49a545cdc35baaf)
(br 179
(k 8 13 0x4840e4a187a744769627426474492d9450732121aa46e86e8b5521ba439f8878d96ec550515ad53c8fb296456870f2967dcfc508fb52c563991121dbc1ba929b6724e4c98aced3ab11432870d8786cc751535632454476734b13b2dcfc273352731513f9cc75b245676297398891c4e69e1b3391b31d9fc35bab91aa87a0a4142870d6cc3d1a27ea5c149d35542c11515bf3619294e6e86464af945b7b7676464c9909051ba82d94b28336a919416e2ad1b28295160cbae6dbb1d05b246624ee4a90b267e43486b24a2915b4a524fe3add1154767e374a4c5677190d98c8b6a3b196a82df3528a2db57231904fedf914a77f1d6ed2e72af)
(k 7 10 0x476964e88ed2c3d8d3331991d0ccb62233323a86c8486a9039b761e4555a1ba7d19243548fb43d6f4e85b0ad82a1e2b4667915a2761e798f32364eab466a13fac4374d608d6cc66861b3192969fb76620d99cb74a8aa70f86ae446846ebea5ab4529fd42284b615386a928d1052a70d09a861ec1)))
(br 87
(k 8 11 0x95a8480915574eadd0fa114ea1d47d098fc8ea0a1330127266e7e756e9450765c67f3348592730b9484ea4ce0a4752b31b1512247573396e8a99d5672677f133d388eccd01c6898b7505bfdec62cad926314b18ecea98d510131b7521bd9311ab210d5c48d5908ec488c564d9c2f6dd8ea421ce2b5306cb763a0d9150c98ee0c6ec04673fcd86e8d5c4dec142d5bdc84c1cfe566f18352d6b378c627264c554ba98d954c8e83a8ce020c937890c351d3a8cf079b9f8b38a70d14562b246ac665683)
(k 7 12 0x20a8513a214c6219ec284858797c5c4a1bd8566f0838a93a13b8ca0a7910a0f73f88b249587f09a8552c522220ad95290d1aa8790d959644151a9150b044fdb22431d4e4475ba4761f533f8d5df4487577f10f3249db7662a19112a2d986dec3dcfc3663a3661a2146eb662b6727ae43d84adbad93c92b4e888a74de22ad93149c8c5a983adec77872569d0dd54e1e95d44feb1))))))))
(br 114
(k 8 12 0x2c418d2b5786327eb12a622c502c6b3212b22a53a5961b116294b296130332dedccdcfc57ca1d94afacb0d9897f90dec43551ac9659acae02a11d21aaa10a180a355a11e972729581fc7936ab54a1ff1ea13a562222b1095abd628d1358088dcd42567fc7ac64252c3525957953674fe22a162cb4809333a41ed3217ba2a9a9acad2946c055e5653927e548692a6769aab3252c29c8f65853996c74e90e92be4bd14ee16c6d1d277968448ee473a55f292629a95e4d5314a676284514a54bcb67e2bc2e932c5272ac9399aa86562733123c578fe1a466a13bc0562dd)
(br 84
(br 83
(k 8 12 0x1ed830115e2d8632f88113b148795a2dbec25a6d26b2143d8a709d210f4295ac10864986d57893174b6c5829e4589820eec18686304b5c9ed3a5683d8c6af0493a96c3373f57c158a9707a808366f627e9692496a439321c061a2670d4e817e3a052eca499fd0c10d1bb2cc65b0121e9695e21db212e1dd5f7b0ee5798c1989d52435abef6066639984c40642248871f5b24334c355a0920984349345219a40bcf6af05d43849174fa5b03dcb42dd24d22445b57c158ac9)
(br 75
(br 155
(br 49
(k 6 11 0xbfdec889b32b0a55c8771bd5a4b4aeabdba2573f4449590d34aee8ecb46495a5cb67264921a4c50d64857a5b01629d41b32b868af6e8406225b0dd406f695abd8b510c13b93318a5b969b30f)
(k 8 12 0xc50f6c113b378dd3dabc25a0a6e84b49d25e4c4149733db8dd1b26eabcc10b925a76f67702be0a8ece52112d80d2c762bc80b14b75315a096ad14ba9b16024a458965327011930d9684b4ec3dbb2b15a5c43dc3486c8457d6b86ccf6e474808a88d9d29ff572d0c52dc844870e486ff4ba98b90c5bf869c9c046498a5461add958cd89d259dc4e9ec1dc96314f79315a629d431602375921ee57519f90c5eeca15ea4ccd530af23a5bcdcfd8a1d4b96c8a527e43c953b8771753bb24ea25a176961430dbdb24dead09de1e42958284d6c385b82e6e7e06f1d65a5b0de15a3b3aa86a6c5808a98b13bc3ca984b326f70d2ea508a1628c986cac1dd930a135b24d21dd4a4ac6486954e0264e3b9b37cfdba33))
(br 203
(br 59
(k 7 10 0x8787619dec434143a5729d0d90d919c3d72a510f8289580815f0d19b24ea1923b1e62b1d2405923337ab4204a5868692963a25b5315f87a5b2b2be694cddde3b3f6489d4fc989d32d58858a1b531d20867b18edeafcac66cd23183337cfd5edd)
(k 8 13 0x50c11da8a439b19d3c2bef64452d2225ba798c9686cc7521bd82d943018d82d99b43cb4404dd2dc6c86182578af90dec260d92be3a90dec404692425b9695f1b31d4c12b0d5c817f199bc8698d92ad21e4d48dd7c96860cb4552dd3eda14f8dcb6a6c5809d2204c913ad92bca795f24b69366ba57d0187cb5bb2b0314666b2225246d3498c3e0c918bab06edef36af199bc1b3ab0dd8daf6491986e8cc4b219ac44636bd8d93046e9a756631725052d03a8cf3705628649f4a14b4579c4628691bd5e496e96c2e2032b3cc314ea5246d1e6d9439111a4d931eac0eb2b31abc3cd0e18d8a2bd2d23a496e96c8f3f))
(k 8 12 0x14f4844351d8094f828ccb297fbd92da798c7986296d1e4b43647f219251218dcb4c6314dd2dedc58440713ab968b4a4b895ee739ba784068a6ccb456816e9f2d62c86ff530628cf367986e9a44058a5b056a1c7b5cb6406b56c059228424c058a3325a63a781bb3b0796c408f6d90ad80837c058a3305b2598cf347cfc628dd53d421f73353c237a924971a885c98b11a7decc619240469968336c98c318a11d8877325a4b51b25a7fdb8294c63f880a0496a941fb747860cb462c86fe5ba981d58a330963743ab14665b096630c51986c90cf61a4c61f0b625881318c5086d59ac0c622349b2630c96299b5296c1e192374c5cd8ccde8f9f8a53a44094add043274f6474748cd4ac1069998956c843e0a3aab60209666c673f6eb247493f4b4796eac4ef77)))
(br 67
(br 179
(k 7 11 0x4ae324e44e67ed98e895a3b2d259e6dd3043661e43c96ab4797d97b10d95b554226a4b5ab1921e79c346c9db96c75bab912125b0d2b542749294753f149348077312e9e52610da0aa6c150c3e0a25b1d3cc4d5265091996c3dbac50989a48eb66f613f90c35257d8a4c3d8a5ecb2cb51d2628c815a33cdb663b3f0b64e48ecfdb2514d90d25b96c35bac9)
(k 8 12 0x4ec4158a9d97c5fc5f64ca786ed04649bb1d2fe3e96631399aa92a58829d34910d484aa8db669e9d9212934f31905121bfd2d3b27dec18b2d4760224b1b1258da5b4f0c52fc3e0a093365bb1d14b96c0460843e02932858b059a8a4a84d90304b7252fc3c03497e1f6b189305c3a7e6cb60bf0f043a7e6f572d868629d2791aaa13ec708ad27696b1602c990d4c0c53cc564b4d921e6f56324a8a4add10a60e4a4b3ccb6202bd8ac4305b3192cf3e38327366924224a8437a4c909ba08ec064224a144750ad96490c15879b1466404628ec2c90c32501628ccf3038f32396d1e3ec629e6472764eed29088091dba430829acbc9424ba58a1325f607534a42433cc8e1f0a9bed4a20279ac4c96e8bac04f36296e9f3f))
(br 59
(br 155
(k 7 12 0xd91899991d6cb2460834b0426353198b2a9f2d2f643f1290c34d22973d8eb255b0110f6084cd21bac3592fb0a16c93d13d88a1aa16aae4a5896c74b1878c90b13c8c950e742764721e6b8cd9e564c480a335123b67272250b180d744988eb66f64644d5056c869b2dec9623a1596233cddde7e1453d8cbe24d30123a4d4a587ae4366624b60228b0550b261add)
(k 8 12 0x80bec8d91e9890143ca5de65a1b22b9fb747490f7db04998c4cce1e1d4956c84767e4b5b252e4225b5387ab602484ad13a4f42dcc5259fc14274c19989518c4e9824a8ce7f0d7d86cce5332a72d02de6c4c63b4b19cfdbac90e921ad98789cb55424653f15387c35bab91b25ed0f17343c66d96482870d8795ac1010e7f2186a4ac97d84b53986a8443542d95c9d211995dec435199596ca6818d9157c64a8c766b4b2568e8218b6c986cb44b535a98349ed530262db2458c66570f08e8cd5e23b7b1585892cf319247505588ccb613c04b1d5786cb2486330660b119e6e0a5bb9993162279652339157deebe06da09626ac644e449ddea31da5cfdbb67))
(k 8 13 0x9f8c9279ac6e88097458a051e5b090b246e8ef3648490dfea69597c7d9ba64a3a9f87fa989c7d89d9b4a98dd959fcd205d6493d0a7b20a6aa76096c53747621f053744c8fa325025953b3793c4765a9c89ece0a109e2d74534c3e02c5202948969a4b187b76563049ca42105a8e6c90a73c307df0e5a272de1c8ea1e436437b043d8b01b981eb14c118a272dd2ea6130f630486b25f63546c89cd95ab6710f86d4d7210d95a841be1e2f7695c592145a5cb4bdc35430127e4cd0d9694b0f37ba49334b5421bd5f056293f3272b10d41565509b37b0b29a54229452c365a0d237b243fac5b3ab2033b2f6588649f49137abdba331924b4d9073ab2bdba3ec8eb757225a1be1e257932e37b64c049693343e922d8c95fd5f05080a061a57919189c9a1f0196b758a63)))))
(br 134
(br 59
(br 91
(k 8 14 0x2b2e40870f5ca3423572454654cb7427e650d3156486987ab405587b64e94687da4c7d9723311a6a8ac43d727d90cf239b0448456d1ad93c8fb21eb9608e111ad9998dd172285b25521e50843d72a1bdb04262b40e532dd398366be83267370c16cc3c6a88d415b22e447532d96ee6c60bec86850e94994188a926c81e666e1374e902ad6d456eb66aa2665252987b8443dbad942843d1ad903aa2a69ac86996b75729d1d220264a5b9b19b6e5cda741866c673f25624296d4c95e4c514d9c98e6324873fcda0ece0c9cdae4e9079d9c95e5e7e99b7420a50901475bb3f4cf363a4d5414ddbd8cca18649b32d485931ce7e4b666ada5683af888cb533064d9573cb8ad376ce374406cb431b2908d9c98e63766775afcfc59f2699cac1827b27866266d92424e9b2c956901354c95c92b4cc3c80b9f5b3396edee6eaf)
(br 92
(k 8 11 0xaf9a497324648d950e1e4b4e912a26b2b87b644851580b24a984b0b6c9a795b086bd9a67edd4be5c99aa6a188790f2dd4eb64cd3f111999333cc439fd7c4ce5a4b67f43cd8d5324af8f34bb743051d9c9499a8d999c3ef7771156a88aa840fe756a96b4e52b46b665a07b9aaa6a1b661e64843ea25b09cc3ea3ab2720d39b96d3c6c99b1b30f9c96f5465b2b23abd97b34895a0eb73f6ed9c43dba6c8364873f4cc70c8636421c872620e6775af80cd1ad9a181ab3d59c872d1073350ed62a62548d6c83a9fdbb5112a2d92d25288b66675f95828a868d28228b74235b21b250a35830112145542d50af6e8270d24b4b98c1823a945436c83a8af46b645291ac180890a2aa16a8cef737)
(br 87
(k 8 15 0x56b24dd2a695d7c016124d1475cddec66c9569d2272d907519a840923350b25bb3f0c92f7019f856c66c677b649014b6de970d94ba0a64d7f2ea712b6c8a1abed9649d226296e6c3cef60b76f1b39396cac7489d16d922351d1b446a85b33f6ed9c1b39b64ebe326f61ab930361824f3d86ae6c677b508c9a660d9af8d9b38ce879b019abf3340592574aa99bafccdb37b5695f59c366bf3f2bf330639f99b99cac6c8c91b264d7e663251123a476a6d99cdedbb37)
(k 8 12 0xb2aea650d3150d2951150751992a57c86d99f8d91b35f96822a829a6be87cb41252ad93ca5c142d9aa84a9a475284e1b7a742c99274827eb5e4c4ba1f7b08d1996eee08d1996c09e4c4694a54cafe6f2a354ca93c7f4984cb548d09dee6f015080a5969960a0b8cdce69564895292a54bc049998d4961efb538bd91b373a4308494bb24266afb24e950dcc64e1e1c3531590136a6610f64c04e9afcb44d44326e7321e43c46a866f7b80d2415f8eb2515348851c2950e6c946b655ac1))))
(br 54
(br 91
(k 7 10 0x3044e57282b5496810682af12ea19c895cb49b97b2e52f3988b7403d42e365a4dc5ee6e9998d5387b84e908d9681ec9e95a361e11d90c3ca1568b88e294a0499a724767f1111d88a6421e71b88959d6229d25a267359c88d94a85bad9)
(k 8 15 0x50a0c9d2022c90150b0425aa690b0162875139bdc05baaf202b3887eaea63268793c96a1f5327280901509bb3fcd8a9c3df640454db30f21e44672ddbdae4628e120ac15686c97b09c3d9723c6e9f6374fb47cfc4b5ba7dd3d7210f60b1460ab450496cadba7d92d44413d06d910f6c911365ba43d58d943cdd2d84467edd43ef6b9b3a1c202335088088aa15693f25618e7f3307618e9e149366fa50cff0e0cc80896639bdec9f8cdcfd2b9693f21f15bd93799dcc95823a0e7e2ee63998364f24e8cc3667e1b33fbe98ef7ab125284509567e54c1a72f2b9696d72033cdcfc0339fdecde54c5c98b3f2d83a8ccf30c72b23e5c5ee021d5ba06fcdcfc6330ebdd4db33757a5c23972125b22e480b147485c925b29796885304e912b5cb661e354d93148082daf6632cf3f3cb060aa7))
(br 74
(k 8 13 0xc1080b65baaf07db6573b3a7e0d9b3a7f930d90d70f278ffab2193f9986cc3ef6b93364fd4fd5885366f62b4b90c956973ab0d91b2c1568d93ecc95cdeece871bab58969b2b9039cdabe7e304a98d99fae4375b2afcb888b044b42c8a6d964ab4969c26cae69e30415f22b6592ad087cac86bd9c22a634a0415195dd66a8d6cae49f8afcacc6a9abe6e9713a266879e49d9689d11a349e5b2404e11112232d4eb258a0d987bec25643879e4888218e7536cb244089991c4ce22405b23f3da5d8226e974155ea70326ce1927b9fcb7361baaf20274cb6564b61e17218d2e8590825b534fc922032dc9e6c32602b58857dc84c7a6e66c21603aba9c3c86324608514e8dd429244e85ce6e4f070cdc9e9d4994942c3c21e6313d264452e21efb1c2974295f21bd8c935444592dd05ce1e9d31b8666b7)
(br 91
(k 8 12 0xc11aa3a53b39042e1cf24ec5454d3fcd89d0d26090f5627495a1443c98429839b39cb4748969ba8519274a74c124d147092d648d50c6e11289595a8503d8d3711bb4564a74c109ccc18a3f18a748a16aabcf23ccc9608d525b0142c8414c633c834cb462a4c97608708c128cb41c33727a4c2989ea14e84684b6827934b149492d80b743d8d2e142c3c3559310b7b50841cdc35a35724fc87133a892b9fa14509115c9327917587a75bad9)
(k 8 13 0x3ecb2c10c90c70162abc4b4f227f0143d0a3575321f67b582661e4f15190a1f530754e5aa2bf754e64299cff360d5235b27921e851fc374aa43d0a608c95784c63bdae4608f20d37b3183647996d0ab93067e21ec125a275421824342ab43f84710f3c90c2860279a1e5b42ae6a620ac10649c243d587914234a7485bdab43c869354fe21edd14213cf37b095b55424b5ba5b42ae6ce8711a6081ee02c55785521e79a14a99013db14286a63a4d2a50723646c92b878fc5b29a35729710f11a9707b4692e855c870a743ec95c3e028562843df6850d94ae1e7915ac905298cd20f23f3da5d823652d2666cc144ad530d6319a47bb8b255ea7)))))
(br 74
(br 144
(k 7 13 0x16205688323d9cee1fd0f196a81d67256c644def70f8ab6425cda3258227e850a7b39833b568aea9a8521e9362b84609aa18315354b20e6366f7153544dd3964d7b8a8476aae6aa34aad4746ccb50f0a9a767708d8e669d8d96be3042deca858e82155b6515a735ee2ac99890f07b2cb1d5bb2446a329308d8cabc4b93f5385c8c152a5c930b764a169e53407ab764a16cb2d62c04e9)
(br 149
(k 7 12 0xd58cb6405ba16672d6484ec3c57b1421c4b4fe77589455b8b70ad6c9dd5f678c86c9374babc1b29991e6e4dd2eb126262adc489b24b86c9d443d9d624cd6f5d88b74e915a0a2c6ea72d62858cc4e9315ba1ab7907964cc4c518a3152e25d9287e5d4e3249727e326823151b96a149104c592856e8692a6a0a158b0f5b8d517b4e55e28a855bb746ade45957ba2a1e52e5a28a5961f2dbfb166f01)
(br 91
(k 6 9 0x993a4629ba748bdc0582491ba70ccc2c5ba709d26d0456f6c1809ba70c3c18c356224f2bcf227f112bd0608e7b09a2e50a314e95798d2e91)
(k 8 16 0x22212287b75b2b11198097b8291d2f7012444062b7f6eabc1f6bdc062a404d9968709b24f87ae4988fb0e6dd5886c9aa6b5c804721a74246a2969fdbab103cc8e9e75fbdcfc5eebf3b091589196cd2dbaaf02355a3548f196c9d2b9b386cabc22a4e9231912287b65bab12f69888acc46c9626b6e9f6ad12d6a8d510f8adedb2b99b9dc628ad499052a65c9fc46b05b24292d2140476cb75625ca7446b06ce871e62e40fb9dcfc8ad4db3b7a7846d2d7b0b9429156c86e86f1b27396c06764155f53bf8b903b0fef7b72a77f26207e1ac66dd5888ab657277bb8fb057dfea69f8e93bc6c22ad92369fabdba2b4a49b2b12be0a87def2e162dd10f80d4cfb21ea98d99fd2c4ec11ac180b64305b37f8a88522ad987dee6e970d958854d1d3c8829ec87ac52f01608a98e14067e20aaf319e44fe0287a5d8aa7))))
(k 7 11 0x8d3a42bab96ca03151654fd0a5d4af8a842d94429832d709d2ad14a0b72da998f3d8534683ddd53b26e284ad588c3a9c8c88564add3746d145d6ca54d4d9dcd42dcf608d42a9c42adf1e25d4b2d80b142e51515e56c05420479e55a2ca596572d6cae44dcb75795aa6c0632d5))))))
(br 91
(br 104
(br 83
(br 90
(br 15
(k 8 15 0x1531e69591b3b10343a0a3146d9dcfc41666534988d962c167e1aa80a0b9727e475b223ad9a8d9c8f732228183aa534113e81c166612703a181d69a79d06a641424e074328353232449033dcaece103239e440caa2b319308436b789d3a1c5ce574d2e610a4fddc8ad9f361b4c9adc167e830809931ba98c12f69987b446361599cbd8144f2608ce668d8fcee5ec0c103ccc6ea60e5cf74188ccc5ce231b95886cac5e6226cc746292b86c0421b3380889060e2666d98ec144453b399018dc64224239ee22c99fd7c416622d731ba9054351d6092b1debe2b72b276a9c0f0f0f22a4ce1a06cdeebf1d4ac9dc3e6a21ab5ce43162286caed2085339119f9044467eb12594323a56b142bf113cc360337)
(k 8 13 0x553041647211cdb1b036a1c8e0ccbe7906d60862c06364c48ac04298ee933c9240c186a63112ab544491134931314c220287a1d0a50c82c3417e1a3921e4459262506873c86c8d9a193752d271d20a86c3cda23a87c55112861e58b010892146d438c9297113cc349208786c449fa2a6d215aa432e62948aac5b20d2cccf30d18a86a7a4d21a1d63a6d888892cb370c71136445486c3c476c8c54362236431c4473a5044dce7e6c844a0d26531264ad29257338890527337256a9c3db26d16931059406e69309ecc563116a99c6c82890cee10a430ee1c8d9b5877158a6671b23647715824e0b9b2197c428a621b59406561dc4314f36279b84485d5299d06164631b25cd0a2721a6a90f10fad9e67a7719820e5664c44224436664ae7a451066d889a43d863164833c831c1512d910d9e895cf4b236a148e73))
(k 8 12 0x24a8aab46cb14434d90d9869441a9439893586c555a1b281c549a9038eb058b0f10f15a62a444c61e858a86d21e852d247606c56090d43c8e9224cb15b3050d9b58436826d07786946624558a4548eb648a96586a154a1d2ad05105d4f9ec6d42b163208e224ad2668a8514ad910a314d5214da9182a0c0f70dad90d36486a154a019e56c5429ec2563654580a149162cfe321649928a43cda91087a2d4a3151d9f84322d0222445a9462a3b3f0fb660a8d2420ad87a767740e2a314d52768197c6aa2522c9))
(br 73
(br 90
(br 125
(k 4 4 0x3544ce727b26656a7331)
(br 155
(k 8 12 0x4fc0427a0648503ab82538dabd9d2140f577f20a8c89fbf853529bbc36724f5292fe5dd3f338ed2c2be521e460ca4adbf821ba3afccc999333cde49fa0ad90afb294fabca63a0f2475b27d13f3ed0c11ad960b141824f0c679178a2a24411e4cf0d808436238308986a2b4d23a6091d4355f299cdec0860fce73f8084e61b418a89aab30d26add26b15c18404e73f22a5ee03832023467740eee2ea25c744447f019fccebe2b48ac06762064fb0b334c41b343c691d44c542bf0d80965203758ecfe0b9b)
(br 65
(k 8 13 0x1831b2872cec1c167e232c19414391d82cff564313f6c89fd7d058ac0c4393faf90327c2e64380b4e306b990c5a6e61fcbcfe0b330ee27c4e66218b19c186ae252143a0b3f202083014e61a4fd8bab21805f42867c4c16033f1414a43cc14869f998432bc94a428cce6075b09f8ca0a375199c9110fadd27e5cecf058e9431f43db16031b06d376320dd21a7efe21b219c87b4c4dd129164c22674d3c90c111bfcc4dd17abc9999e3b4b)
(k 8 11 0x99d341b2c11e4ee077608f6794f83da7e364743661a62c067f050e68dafe0ee1de7f330d99f97799dec1ccef1b8e82b0f64feb629e7b0fa869def64f09e0b2c13b9ce0211934c5450b7413d5f7f3cc819772223bcfe662f33f2ef33bd83f19d21266a1e26371d03a9dc9fd0cc2354c61ecc1628adccc0c13c99cef7b86c043f5f0675fd5a13133c4494c367220a9493d9f86321cf2430c6af18a9494d9999e3a34f0513f868949b60abfab4a690d94ce421ebe2b333a693f8295f0fadd94c74674b))))
(br 110
(k 6 9 0x22ac121442835c7407e9619e6e9f60ccc8a81ae66c18e9334549b8ee94b06726d0ea589820753ca64948fa4151ac18e87d20c28b0d8290d428853eb0602237291323aabd5ad9)
(k 8 14 0x1b56260b548e8634fe02c512162bec3a8673d86d2142935f3e89d86dc4d7d8a918a83686d4a90b3301351d4348a912084ccdabfa44bfc76bec560897b048089e9147b48844c553f8eb15b3051aa0da7d3a55a1112495a46e02850be9162833a45f627f1d0da6cabc1b52a15e494555a8503699ebe56889113156a83187eaf05e1f99d0a9182a0c534246033f1019fa064fb058a18a368317133f23631442c367f013da448e86cc35224f93340427f338e90d8087ebe145616531da591d27e1b33f86c066ec182a34266d518a0951a9f3cd823cd0521a8280fc6746e7a5d04f2e9f62ad5182234ce20a6d079307464fc36e2c51054551b20b3f2f8e136ab522a1)))
(br 153
(br 108
(br 130
(k 8 14 0xfa8690d4b87550a143987b204732a8dd0a5c48b89cd0a67a888d376362b6730e20f635ba94cf265ca0dff1e177cbaff8f0acd0d49228c207d50e5f97b4941bfdecc630491293732822969221ac137460edea25513560d64ee08dc494342d4446a1ac12d22d48a94a8511a86b043e4ec7b39dd6070f14a6e8434f6b537429a368dbd97b1bb4115187ae72f3193d5244688d3ede43e91b430dd14528ad49a81fa2a35830d3b8199dccb91cafa6a25a5f433145146627a773d99b1ee6a97c367f0127e258b5374c62030d182c50a5b8a5255d5da093f374c1acd0f7a25c11d32dd0c13b860a067e8d358c126443512b51431f56a4ba944342d9f9323141dea30d60a37131d)
(k 8 13 0x162ad0b8b152b4fe3a5ed033373f8a818d8a3ac7529868ad4354337012bcbd66bf1d6282368a8eb16022075f2248ecfe2a4ad1d2ee8e92b4745b0da5886c44436568096b1d4516f69598e3b5f23b299bad43166a23ac523aad0f2135569e4ab7514f8eb062a18d1507746b045dea22d6631d0b56094f0636092f51d39313054f08d60d44ab2986c3c1f6f257662141cba7b319582a8c7a30aa9c92987ded3f8a88883aa64d77906b9a97ba0d0e024fc9f91c08f7131e8c41cc43187598ae4b9a5607558d7c57c8e99bc9752bf1598865ee2634fe866b8e82651a2e46b202793acd49791a1dc46d461e59657290c613588d7f7a145229753aa64d60f2755cc761add))
(br 98
(br 138
(k 6 8 0x192d5afcec4de9234f3b31dec55d0a46cc150957101b5cdd5e9f20a9ecfc98969948c96a95b2772929a9dd260b03)
(br 96
(k 6 10 0x9f508a0a6ea195a1f690a195a1e8d05250b3587c044348d80a3a4dcbf90d9bcad4223a8923a695ac444f823479c4c7466e3a3f818809e55e0f639a7d4305)
(k 8 14 0x10fb4d043252f011019b857e6e7b05a9707b3e9259311192a0842a5e020854bc0418d5e56c4b9123d8f60640e761eca14fc141424bda487ca50b0da8a444ae1a21b039b9f64042347d88a5ca690d579e42bd0386a449ea15932112b88888d3482a025154d43623695792120a32e8764da67e1251e943050d30da884d51d326be3269a55e530d10d4d50b012ea94929545420a6279ec648f26357c1480a564ad1d3492b4490d28b010d2144893193d514c27d2429f99d93110f92902be7bc8b252988d1407a50e260a80a1b510c90a64c6077f57894cacc98692b14d3eb26224a488d160369248c909babd93692343d83aa5d5f0112bb49125a503337459b84493c1ec9e57cc79727a4564c444fcf21923f286b615f690f77581c14e6b5)))
(br 88
(k 7 10 0x48450a07151351b5ba908337979fa075f103afad7378aabc3d95d3b84c50f1195915818624ef05a8843cef3b12e20277afc463613740d124dcfa7309f138ce14e6e7b08e2035f198867757887111af888d7eb31d059bca870128623b0598b267eb5)
(br 128
(k 7 13 0x2d70d3ecad9225453f1510835b869f643429dc244ee1227dbc9f73b13f1924111d869e56b1105a9f6f226edd18e860795ab746e97b4b98c7b86abc07db4a1692579f63ec145b4cfd6b1113726e73cd82d49f373dabe1a890b58e91523ab516b0515e55e76dd3e8c91718ecdd8f55ca68a2a2a7d82d26867d98427f153491512f575781dd1b0504a92622578eedd608dd2af4312e6ea1f0d3ed0a6b)
(k 8 13 0x2877b4ec50a769f055a19ab03018ef64fa16ca32450f36318e697818850ab8e76942a7d033c881a5c64a52852add420cee9dc6c57cc655c376d7374f80f741cda775f81abc9b9054dc2be3a66d935f988649dc43592b9a0cfc2f3116e82d6d27b2075124a1a56ac186898e5c436a291206b508d368dd2d4c610add2353ec18283250f19287ded0a630928d9821bb974dd5e9f2f298a3a2b6aba0d5f53ccdcdd933f0c9a1942284258c74323b31829391695ab250f86c0e2a89)))))
(br 173
(br 53
(k 8 15 0x4fb044858a10b45193218092b6c8ad04af0f210ad39cfc8095b1b3c87322d1b192030508ab655a124d980b76be11190b149586ec655ad9a58cc272ddbf94f5fc31637970af366723150d90e1e56066c94acf31b20cc4b24914829b43373b15880c148609287414674f232828432488d0eaa13997e7e97105296c1bf8609eef64f86ec050d18a0ab296ce5e562024be2a8514f86a2a82b643770f3b4590112f829bad9042ca46ec5497c15b397182087ab1162ae3ed620b8f9dd5cef0f)
(br 33
(k 8 12 0x364589b30512f87c544f62a0d59ead51558816a6d8791943d5b152222662add6c81e4973ac548a90f5aac46e84bc555ad91acc42d60a589056c9053546a95782d0e025913f4e5295aa421e4c92aedd1ba2be8297077aba070f8a86e8b564a0d0f08352e7255d0387ca40bf574450657c0512046a0c46d2e72dd4148284163d0394c3db30d15a21d3b4a602a5820c75235b2ad1452355d9fc0632202b516b033660a0978a9240c6065784942c8466c33a593f5fc43a064fd9c8197d065fc234852fcfcbfc0d2eb564860aa62770581dfc0ce854fd3e1ec5)
(br 23
(k 8 10 0x6499cf313b3497b57854d16af8a8c910d64c54b18194c3ea860ee8b2bd622bc406367711b6ea2db2330a648419ad56220a1f1ba5306eca67237656336cd2c4490d2af7b1823c94db21976c93c4eca9ddd971f94d16153cec0c54e0787338b10f2d908b5891b21a8a886ca60b7b6c8ccef0f0556a8fa2bc8b05ab26a703868294dd45c343d9ba618089ec5445857976522bc6a9e62b0d3a51237422ca2cadba829f4e921e52c3a8414ca2dba82c35b283)
(k 8 13 0x429432b0ee2c439b172f3f0a6d06f64549db2421b6790cae061cd97040d92c53661a6ed9e7e326bdab44ad425ac84314b1cb8f3b3cfc675f18a588c13246c9e43e59c3149fbf9ec3c97ca62b42f8f72b0d588a0ab109e2f8b3c84f6c519d2c415b210d19b657fa589c9e439a869e1163f2ee4f1411427b27dfc1633b39882b6445ac46677ab8398fc2a2734498a4f098a2d6277cbc3c6a903a18286c981d9c87d5e1a0f2b52bd420cc9cd0a214be22cef0d186022bc1ee075108527e5f86c0406ab26cf038686a8f70350c55122b4dd20b0d0da568a16ed048182a95e7717e967b6c866ece244bf3f0444cf2b27e4215f679fd2c2ce3f43e56111cdd0482b36d59f93e7320a2439b6a85f3dc0d8a83))))
(br 53
(br 213
(k 8 11 0x80ce41792f151013158222cfb10a45a5e2b692722aedd474fb27e31a5e2a6d10510db4885286a2c513b9aa0b016088b10a06623a152e254854598c97957a18dd52453eff359d90e2b0f00cd0ac59f912314535aa4361f0160880c649da3a86b2421479286ee4e541b58c99dc3cfb8ac848a91511d3c91a0eb3f4bb16320cc1d4558aab42044f25cc695b161e25c50c3c21f2f1831d3c92ec523a25cc18791d3ce7e8d82856cfc27739b38456733bab93b9f91c143a8c76ce0ce7e116759cd2c1ccea2868b8a8438ce7e9713b1dc9ca768b2191d2b4544929931c3dbad9)
(br 203
(k 8 11 0x116bdc3d0b0509743d82dd22290ac48888297b87d458210f192879cd430d08564c4642c51438d897bd93f143afc6d5e0979f93f39e6c45dac42deeca15a8e93f474da50e1f05a481bb85878474ba2c649054b8630c13e9ee1f7babc548a84b89ecfd1b1d828ad23a56d7c8ea564aebe4711615a8edee7e4fe56976e8770ee4e498d0c234ef2f45dac2254f82c6c564ee1eeae4d494c143cc569e25e877b29e4bcae1ed9)
(k 8 12 0x29b2b9f9cc6ca5e535059fc6c46901304808cda3715569dcf2454f3183018286cab4454926cc05bb5f24208da3582c58c89fc6e0a27edd115a291590b2557af84051a6ab048094315097b644fdb28d80c149088518b219f88b4362ac922a216022c51515f01249393684ccfc752332b08d4cc05b2ddc391c4858a8a84ed5b150dbcee7e162469ce56c58c89de1dc713fbc97cabdfdba46c23a2c4bcea46cfe0a97042b1642fb)))
(k 8 13 0x3650d27e828b564b14588d9868d98c846b149fc14cdb760220ab51056292180cfc6aa1b15092dd6483058b014143156a484b544b26e647020a8b44c565e404a1b6450d2f8aa7c2b62a455bb530af3a9431353ac36024950d4645ac158a26b196ccff360dd6cd9c5913f4160221592c58da0c82854ed280b74809b31906ce6e7f05a184442b48d80cee7e81c6415eb53667e81c158a970d98696764c27d6762a1b578a855e1b299090525262b24b390162c841459231aad31ac91923760247a190315a648ad8098c8093e7362c56762a2c5088c3672d927e14556b14acc3643010d96e839b745255a35a184fd75a4ab58a4bd3586c57373727231642fb))))))
(br 98
(br 79
(br 90
(k 8 12 0x1010809cd1a21b0142cdc809928310f3984710382d2cf641842a6408e7b81c1432441a650b0121d6c1b62221a1ce06c93849a348e142a9c648c107364cc6060f6c9888c13255e4a54210b217087d19ca29cc42855c86854cc543393739b048e9373ee521f490a15927b808c116260ca42230d42a65bb331c2306022c4c1384d230460a1e6d164889c23050f828c121e5380cd470c848791da5c36520306ff3781a7f051379fc04e18c9d293)
(br 96
(k 8 13 0x10d2223d90207b44ccd5f0510242836a4c36d6c88840cd6ff33a5815f0d248da6b0da93169888acc4736505014465610244933692e4546e6abc461b339b824cd68112986a161edd1031aa2ff0382d2cf6398122339b9cc23882dfe9619c479b9ee660974b43c339ecd620a6702ff4b8294cda20a6d27882afe414dc5fd678292cce7b028c45059b9cd26a102784a53582dfc3f4b10552eb70f3684850a36cdca5a1f5b0432e92b33035134862fe879b4a6933391920213c491052610c3399cdce613c56d266d093172a13699c4846d9b9ccd68d)
(k 8 12 0x1830dd58a4c4c60a88ccc1427b80c8427f9799a4253505308b9368ad4149986ab264255266588d55c9b66f1524245444c46662773324229b339bc5592444a12660935b09598903339fb25ba0a4d1666a125aadb2420d3215aadc859228499b2464c3cc9a0ca315086a5a5166f335080cd11b99759bccd927b096e5e66083ad9244188ad066f339f887a669986b76024b44ccda90d35c2850e64f50d6487b1cd4210328c546d5383251542944415426d101113514574ebb94c20a7d10a896498c36833c166e28501879cc36a7a4c5058687318ce109a11d3740ea305649ee66225153ec36a34398a5cfca609641338890a2369cc07cce59e367b27a852691)))
(br 74
(br 129
(k 5 6 0x3051a4cc90d6d931118216b1d8c95188898dfc96c44888fd9305)
(br 149
(k 7 11 0x11132488b75211116ed2c6e828b678cb7423a9f018d888b7446a4287c06f66b19211a5a99e02a7096c459218298c7460833b06b264c45ba01f234a7ae6be348b942cb40b9d7e3a973197f9babc2d6ea37537a88a6aa210ac90996b5f96c460333)
(k 8 13 0xc9af70110a3051a4b93b2bdba491b4708c12663a7983c90e430939f87929dee02b50b59f85a99d4e9106e8dd2192fab318404d2635383843e304b5202709e48663202708c1404e12193d270f0b98cd831ec5aa4e02444529bb01c79111f70102d5bb1d88a038f20a889c2504fb43d5f10ac284e9e69a1e4996edce037b3186091aac85aa0d3209729d3d73019fccc20a6399911223338e824e0ac109754ea2e1878914b44896b11648286adb2649a28c90f2995a86325a4b757538790ccb95f3ee9e2f9a33184de235f34e5cf2f5b9fccc1279b053a296a679f80fa4c46d262a26f5f15e5145ad46224f09ba9f5f8898e677b80c3413f42b262254ca98c43daca0f74d99a14937097b184649aa3263ab90b5324875312e5a86746abc03b4cad6a61827946a4e0321)))
(br 129
(br 130
(k 8 13 0x9b9cc6096212a1e1e5b21e49d2449b9cc6ca0eaa324d906ca9c88ccc8b2f0aa48b54a39b0d9649554894e192511b355999ec878d907f0fde87b2b50f288d9183691b28d12311aaa4c0fe1e0479994ec93d8ad14ec92f846a44ad2b6538bfa5e66c91b258c3ce73b13f1ab330ce3666e41a4f121ec8aa848a92960a4c435826ab64a256811eb694b043c90627f1123257652c148b66aa0ad99d63310ad926c14686099d6329879b44bcd59d89930448b243f13743e5e3d8c18eb654e2aa87a3ac113a5a9758ab24a4943524c925f0f2891dc4aaad9097649825783db0460da443ca3776cd2c446be0d5c9d7cbfd2eaf3b99879365115943c906d50916c852ebe7960c752663)
(k 8 12 0x48c546482675f4dd02c98ac8456d931918250992588225933327c4450895c456a1194eb2499a5d0243488a629d1370da4744899a241fa4ce6b512f1ec64c7666973190f12b9b8751272987c34d38304a28d1d66a6ac64596ba8e88d21f1d8a849c3c56eb226692c986a040964c6d3336492f26e6750c98a9cbda4e1e23ac914329c93bdc3e2a0ce9323aa78c98cf210f8a8d58ca235f11921eb5348c15651b290918ca1e4545f2527b64a048a9774552610f47696938c86091d889a41e4ca2b4e6995a88e93186a2b336498c9ed9))
(br 134
(br 54
(k 7 12 0x6ab646c9211f641470ded420d2fb414c73348dc44cd5b046ca5b2708bbca541ada4c1ac3591f2f8f27929093b2849a5b7799b84828989a652d9318d9386a70f0c19992d25ab90b4c454199a52c16e9313545a89accdba57caf8cc57d1a6b96c4452e6687ca5b32b)
(br 153
(k 8 13 0x7d844dae1e2937356c404c9a2d7c39c3c8f970406239b4ed3ca5a5a2b53a5f1224846eb64f23741ee0285246a22b42f8f701080a4cf2234472983dc05426b0f6ad8c9a28cd9f611e1f97979453a26e7b57deca1ae6af8c17d857a0c305b20d5dc72f6bb49f70fc78971b2b49f61b3016e8bab64af648bc214930d28eb66d27dc3ef6631a734f01ad81d5ba82c7420b73283a7ad92f22341b492d4443547bba91ca74debf0110597a9ead937b294528a829eebec9cdcfc1cebe57e9e2223cd7cafa9ca5a5a4458fafd3f4e56c536837353c2bcd964911365ba53d7318ca0a5ca0a233f96d7c5ad1aa0c3f2e4b4b59654b622d907bd98a6da68a2a311b8c04a695e968d260b566f2b)
(k 8 14 0x6cb743660a10ad96ecff367dc044e95ec909f9e4af2d63d87b2984e95ec943cc64fbd833064da48d27dace627e1b2333c8364c67927e9d2795f7b04fb591127e33cd93f959cf0613a4293c2439b9b9cc6ca5648443b667e331824fc908bc3cc3c87d2c9e2ced90d94e90ac7c3c8663d59ac64895c3ce620264cfc3c83f39cac6659c829973987364cfc649bb2b2560acaf2467e8317b2799795c3c3636436592366033f0d9416022bcd964e6ccbaa70f21d6c4061e0a29d96891888fb2350a080c1448b24bf3f09164c540c70f3cb05b2a70d93763a09bcfd5b1bbab6c90c1233fcd9cc4895f0a1a2cde7e90dee0214b218870f98c54ca5ab77ba79530c12cb754bc50eaef7779b93e1e93)))
(k 7 13 0x28423a85043c882aa0cadd7ce6af64c5412b96ccd2e354514ec9ad74a29732d8c815526790f28305a4ed2946b262ad90f6e10a54684fd1b1948811c739fc542b733afa6e179ed5e2b48d08e09dd7c8e9bcff22c91926a91a5108c93f96e1c8e5d66e5f0c9a68a6d5c8e2af190ade5c8ec9afa6e7b4295b11d9b92b96ccd2f01)))))
(br 106
(br 128
(br 134
(k 8 13 0x53da482a443a86e9e4c93bad464893019deebe122339ba9c97ab6433b8a741516d91ba2f72f8292b55cd92444fad50614f7b11629c6c9aef72f4ae6f3917b4986cb24b5538b8a0c4593f3bd7eb62d4d99a88b0b56ea82831ab55ed61b375bdcde5f150d99f8bd926a19b84327e2629fd7eb6752569b9ac608b8cdc6090f5f6ca9d932117248915374f228450a14919f87b579211926eb052a4154f063cb91c4294e833ec42a7e5cd575794d60cdd3f33)
(k 8 12 0xaf2b4428ad3cc6411a6b2850ac92be3267e14564b06f2514ad8afa2b76621f4c12aa2bf5b1b2a798b26428b08d3768a1e4fb998223316eccc215924c5bb4595860d546090ac990a54608c1374c9046b04d651a68304f26b3187732e93262cba9e0a0b519d0aa715765e66a123849abc2bc921262a909e4143414d666324a1a2a428520a3aad50664c5cdec0a160dccaf99cac15b83318ea304d5abe7721173998434cc14e66219d42195999c1736075d3abc42a9c5a8c1509ba93bdcfe6e4e5f69f))
(k 8 13 0x121ada664c40ef21add7d062d66e53b244dcee484da0dab515e56d16c99892d090a627722c3b9168364d7c636beb8cde2ad91221930d998909233d5888b095c467e60c343ba849695b18321458634adaaa7b5b81c65b214e26f0d35ce40ea35cde72a1206908832b6359e55a40d370909d6b653a0e7319031943338185393757cea91868ad0d248a9c3b90d4084090d167590b262ab92725a8954e81823253b3188cac4d582222754d49bcfd629f0890898e98c2733744a7d830d99939263af66c99893bdcdc58cd43067264c362add01269f60c3666fb))
(br 100
(br 134
(br 83
(k 7 15 0x3061e90c045ed4b3ed3a202c190821c54204b93da748086b4eb061e255227704a98257d530b9afd053b01348e92be02aedc873320cafa67370b58a8956084ec54ab0fb5808721d7c923061e9d0aab5cdc04ef2d2969e9059994514f0ef5f4eccc0ef33af87b27c57f4a77cdad60311263031160ca8287d0c682994eec14e8468f6878999943c9c736875a83b9450873bad4a3310b291a793b88d45c555ad9)
(br 53
(k 8 14 0x3042870fd5895a5e66256421954520a27c328a1249de8add02bf2d6e924ee9560c0443c4c4f2756e821f6b3ba2caf1833b95e7915757dbac180c544b6023ec9504f3486eda48d3ed0210c7db04809f67b08132e3a9a6e2ab87515542dd3b84e66253394b51520a4a6729695f8ada48a95b80d14888fb408c12021a9ec0cd420d6aedd3bccc920a4ead33969a45ac7b27a8480850ccd016e93340582043d5a67b7292abdee2a7787a74274ee075b491a79274476d22976712bc1cde225ad1a8b0accdd1d4c94222c32b051a26294b049fa5b11075b6937cbce53a776e9152be97880a362a4ba2d5ad9)
(k 8 12 0x13a7722a11a4fcdd2f80cb49b91625b374bdbad914528a5acb5218092d1218a89bcbdba776ce6cfb12f3762a375121324487b4bceadd25ead6c92b1ba5ccc4407367b17328b5faa833c55734107787cbd3a15e6ec546ea2a444af80a2415f399494980a2a9d08b288989e48b8a8772628b6eb645e4848083b95f014e898d9c979218a9212be4beea51989ddb2ad2728090f2be2a05198a2c98a5e776cb74875b031a565a5a881a548198c5a922778a860b744a5416ec543c8dd255825ac05121031650f6136ec44a240572950f631863de9571434f1693ecc737aa8a128a041e4ce1ecc1808c11f67b0ce204a12a86718c92ddaa87b25add5c9dd3a13a7702bf3f21c54eead11a0f24ee9c559484ed152d19c2727d23b012a8411e4cf550f2513bb75b333)))
(k 8 16 0x1244dd833358b7442835b75820a798c156a2387b023a16668929d062b3832d43752d4c95982ccc538a6a2a6edc6677b9bc041b2a74cc5f12a9712ab52665e45acc54f1d80812d14aaa62d943c4084a8968a4651b6c880cc61e2f101609012ceaab642c5b243c5962280b648b7121e6ca05162c44e90b0113180c3d2a6b11258827622175afcb603314accdbb2b0854c60204c6021f53a556a00a2d4d5f626d6a72bf3380cb4a3310429ae02262d945a5c1d49dccc9da9caf9326b0854fa86031556c8503))
(br 96
(br 128
(br 79
(k 7 11 0x1192d4234d658b7465e660f3339a83bccca7143193a67f0511a8c8a75a899cd4ad933cbcfe0a4711a0cb0525a4ce1a8ead54e24c5c60a1ae1b335090d1ab249ac86a4c5c6f6958930af24a261b336ecdc11b15908d5c14b894250ca116cb4498d68d0339dcd64cd26dd9a8c99050469a44a9dcf26bd590c3490a8b1713b8a72b6930f97733cce1b0f)
(br 74
(k 7 10 0x12e5ac741334535823a666274b741f48d8a8b58ec842746b8a9d220a7916288ad54e43d370fa8ecb44c47d5ac444c91a264d60ce9958abcafa6e2661e936ecd403dcce2246cb496c3d722228913388865132493b9ac57cf24c9052661e936e887a230515f88ad54f0d)
(k 8 14 0x13388cb499a6a1b33388a3add0515bad9998cdb64e99fc141ad1196a0a47049a365a0f6d91a499a35ba0f2065aa8a2d93d91b338285a87b2bd1b2d07b1b2a199c141ac6ca4e7e1e52920a468858eb6666dd19810c10f1e9fe5f373320b5b08291b9b476669d10523add9997bab9ac8f5f0a710c9aa0a14e7314333afcff362844ce22510dd3594e2d526991712bea199c14234722851d4e87b6ac46e0cd60d29d234dd4994e6718324cb8ccdba2fbd89d09f91d99dcdba6b29e573714a1ac9312773468870b549886993272b15f469337b9a8210d38d2925eeae559482195b5de672f15f99821cced7b71579782e7339ab64f77b82c3c234b14c4a28879166a6b6e8a790846b74235536ed6c4e91d6e82d0b942a0a471376ca1fa71e73f469ac82a9e1a8b)))
(br 110
(br 134
(k 8 12 0x368c63bda50f112226d29f29652d0f1ccee4dc0fd2d3f390778888d11133d065687a7420a55d1b3943cda43ebe43d2b9989ba966d0d72d26e55f2e55eb70f102444c643c82cdd3f3344820a5ace4cf370b54ce3a1359c9b4bbccd3f4b17755e960767709c9b4496ee3d9dc9f57bdc3d27290934f92d25aabca61f1512fc1ab64b9112f7299b899c4499ca44c93388a526795820bab9f88149d44286aad7cbba6f4b319022e4498fa3d0b587ebe5ed5f9b99cef338e95165c8aaa29305c9dea3331324e4c60ee9926a81a8c748e846c767305296cb84dd9509f4f369576545dcab4f3bded262aaa598cb5a96aa9970b0d454fbdddcaa77998b50ec13ef69590208dbda4cee55adca61ed9)
(k 7 11 0x13710549c54474d649a2a1dc88905447373799ac443d1d4c93944458c76664749d88cced270f8a80f37b87c540a182a226da58bd9b53387ca419c49aaa771a9112bc8e1250f132446526d35ac53f3521e475b246d0f06d43d129f9491106d8893f29222d9ad8b13644fc46672b))
(k 6 10 0x4640dab109f4989f58ad667250934b61e5547731ebd89d3bc3c539269f99c34529038a8474d613387cd4a243d0e21487956528d86b64e9)))
(k 8 12 0x2aa8d0f225d5599c748c89727ea78e888cc418c33b389b99e228e9d26b6e85561e4721f1d25a1d48d163310ea2d755469ae2aad90a2c8c8a1056e33651aab62b03036cd54210a694b83a9e436a5d5a26694a5c1b55f3aa52444afc05959acb421c29eb3159a8d8a14970b5af74facc56530f4699b4e41166e0eb379c8bda7f3795894c3d2b10a18ceb1dd591d2be2d7374ae530f2724e66e22e1e75cb9ac958c1d567211a1426d22ceb399a842c3c3ace6535b12950a62051a7cd4758891125c85408b8ce433c74104eb1113a42b4e4bcab293bccdbb0d))))))
(br 83
(br 100
(br 104
(br 136
(k 7 11 0x5d61ac50929d06aa1b6d99ce40f69562875868d52bf0d206c518a314c209ecc4f6d526608b33afc34ea494ed142961a12e3daa58b21262868e98c89e88ea7b3f99cc4e903d90f3d9f89fe5c1a495d6cf67999c36be0a3310ea97043c34ea4752a4685d0ba510c6614e9ed8ab5)
(k 8 14 0xe9244628c5354ad82aa44a95a3551611d828d52315056c560a12254c16622870115b05359d277056c3c9ea449995a9ead60a0988b562e1ea64f9173d0794bab62a2633f22aa191598cdc116d58ad9cee4f49ec04456ce18a98d4e7b052dcec438f6b88912d49a2943d9228ab1498a52b58e8792a43191543ad55a0d77b0c68b2749096b75043e6e8627499bdc548a96a25eea53d3a10eb50774eaa4f7330a5c18734a4b4cc4c652c97174909e4f6c586c0c3145ac144f67f0d4b8434ea34ad5120308cf369dcfc9dc0c2bf3b4892156a2e2a13782857e7b9d534228b534da61a9715a5a91d10e0222c3510daa2a75f13909ea7678d82de1c90923371376aede771531921266a9121035c34ea4954b14b490d3a8b483a9ae8b0d24a742d305988ba9e501628bdb1e750aa52d5919e624060a7986ad4f6af))
(br 134
(br 108
(k 8 13 0x8d1051f46510e8b4e86a98c45a1c87aa654d1143ebe7b4ab04468bed7c5f6bf9743933031e4c96df4f61ee1f5f4aad4438b2a567e21f5f0c9d7c922fcfcf60e3054baa42233f3da0a4c52a1334be921ee629560bec060a3b6b24d7cee2bf1525d1a4c8249dc708e1468cc961e5314543e84b9dc6623ab2ad75f3c8af9dd2a691164062a0499ed7d2e8d3191d286a583c9175f0715a8556aaa4a3310af9dcf211b5f45c5450e3a8781556b1dafb050ead059663753c898a1c4453a7b5484c899319e42d45334a1c4c421889c24c54f526027b4a9334846a91d4bcbf3f21e2f892972e2249326ac5502c5)
(br 87
(k 6 9 0x959aa3591560cf3458fc2b5825a4e91a3af8b0e1e9626f210751ccfef7014b98c035a758b71182d54084e824dec67013a4ee12465202086404936999a8a90b15527b)
(br 129
(k 4 5 0x2cb7b0c61f8b5a1ca434aa9b495352e5ac5)
(br 136
(k 7 13 0x1214f4988a6dc5825cccca28c98eb5f5a826295306bf45145cb96c11a95afad65a18265197afa543c865d3f3d96b31d7d2a414e15b4679316d60df45a857e7e7b549d667010249ec24d14514ea912d52a20c27e5b98a1cc79ed52c5)
(k 8 14 0x5145153997a433d0b628ac10c1b4cc61e12aa9153529aac190c045a55308bafc8603150fb4164a5eca6b2f8f1829f87ccc2744ec3ca288bafc855a262952626aab45153a4852b01549294541ab7b52c6a8064265cb60952adc4b8cde1f01609dc3558a15f99aa4b50afcc66626640cc58b053a4316820eb3f10f21cac8baf8629534aa743d982a9c78972548b1f8c52ee97ccd21153b8a0b0fd5c04d221f2929219734d7e633322ad52e4e912a16a71296aa9f6da2d70f19b52e665addcb8cde86304b522a4cd619fa3452d6b9089519b4b983452d7152496b12e1e69087d8487dae660869502f4adaf262665ae9e967bafc04ee2beb51520a3316ab1454c5aa36be57d161a5522d5431a59f844db44c49219d0d3f9b09fc9daeee060a1d5221cee2df0f4fe6c25582305122a731454ab6bcbc04b72d)))))
(br 129
(k 7 9 0x12a7b4e91b110f60831131c743d91d2b4c71522224453408a913a5484c4aad427622d93d810ee27b0f6b522a914f9112a44b66236427753a5888e44888333841ddd2e532865466e2ef6918666253514b4d9a5dc4c705)
(br 144
(k 8 14 0x152c511612349bda32988af62c548a8234c6978892d455024f4644f71154b6405adde67114ee4ae10c1a291d5a845b05aa4fc5acb44b5534ab643652a454d545e1c0d96aa341b2d545c76f737aa85ec734a9b31d4b46aa762d65a5d16a1839d27a0bd7daa7d045d7e3a2a76b8a861d1b4eeca5ad7e5a362692be1a6d7372e222b6b9d93dafe1cd609dd94b5afcb4d53eab6621532d1021331d54b643d87b18d02af62c04e9)
(br 149
(k 8 13 0x23a0f6a996b143d92a0667b11b4fe7a13f4c48a18c99cb9ee5a9588b64529825167e5a4a295f6c854ad6a33f8e852ab44a93f54ad65a0a65916d0599fc668ad503eb0f1b5ced22a69a14a459f421ea25ec52e0d16599fc76f25b4d38bab66cb5f03d87b43d7d2a0f68754ad49e9695b68ad50959696a2a5b204aad4d9afc6c546bf3315122ebf3fcb845b6418d5e2a5b33f16b2dc3c76620d94b869366a60f72d364b588a541a4d996888cff3a07b969d4408491748e634baa58b01)
(k 8 12 0x25a511514ed3e579b27b0c69782b144a9458e83bc3ca694d4e9ec1753a978287b0c69762c045a92262a220b588c95c23053d22a0f6955ab160a0d215a493b8a5088d463a952db042552d12a96ddcb61643e9f6953bad60216d9983eb667b0510e2f898ab6693d88ecf40c60cca29d3d84e9ed0f116c82767b0fad448abc175aa1692e2f96c4395113d3ec44f6d982b1464d3ba29b221cafd2d3b5a8a2d0d3128a9d1512625f43ad63a4ecaf16c1ea5a4eb642f8773d85ab5828811024b85b6dd0e5f04ee5b8f2495e2644ec45b27b62c05533f))))))
(br 98
(br 79
(k 8 13 0x4c8998aa4440e324c83fa44b6096dc4fe48da4d2c10860889ed3db990cfe2ce259ec3d99d262daa44294a08590cb4a4c35820859684dcff7186b04b6fb0b6086ad124da0868724cf60b6242d10cc871909934486470709ec667487d0a1d285236a9172549b44c85121e9942812a665a81c545c8daa53fa0c74880a64e18a8216021f19c3527e24cd60a61f0272e4a66b2d90f414ce6d48a34808589a2692a60a414e1252384d25c9446890e2a1d40fc1416e02b912d889ca4460ab13a4da25a88ac4b923a44656690b1368e60553eac4a90f84333a4c7488da527521b11689c2853d9051c22aa96a3b118c9d29522220a9bc74e6910ba3492170a1582b5)
(br 82
(k 7 12 0x1533ccb60ac10c62f66387898b047b0796098e0b03070c3c60a02699681f8ff01304878882e23f222445072d4b9f611d6098e1ed99080e6d93187f3647f0581a040632d9053ed26c1080817a662a6387896c050382b64f220349027e3fcbcb4b28787d44602d94ba5446a0a12b88a072905f4088120cc6878c182b652ed1)
(k 8 13 0x634b831c3d8205f3492d97c067e15a1c90f5543c3648a3ddc6420d931a5c87a42c10a8ccc5a9b33580cfd2ae10e5968a59ed5e1a272ad62212d80a429510f5260aa92222d55ed11014852a25b05549112bda227a992125a43c88ad66260c045aa5ae59588288cad45aa3602950c18e87b0cc0db3b828871ed6a9380aa42d63a11b190ba88ad6022d60ad116a2d43d96b967e4f51d26e96b945686083e952063a2b42dc746085b0e66798c3d261828d8f4f70581ac421521455a212b3d8cd522e4d910a4a85167f01275a3194692d27b1d15a8e88e945073f182969019fc3446d3f45506d1828c11019fa55f6d5)))
(br 96
(br 90
(k 8 14 0x664edca4c4336884b2be57d4b296776cc0480b4444512e543b541dc18d12e50809cc7748836a1c1b50d2d98d12d16aa4c1515cc0622818b972839662748931d2850da04e731b4ba7b2ccec8ea1a72c0c98a1a4a6bf1113a0e76d8eb65a2a506d3a5ca111239532c8fb013a52ab10808b65a568568a5cd50f96c0444482cb60215ba8e91d3290b99691124853d5382cb61e4dc9aadfb726e593a67701368d10499b882cc6e7018e88890372ae44c67688b44414b22536d2d243653059690d88a77013ee669f)
(br 75
(k 8 15 0x87c342024b481828fc96a3a7b4a81c5161d2772025d4a8fc4b56ac440c10cee2d61345cb42567f4a8364ce56a02430269a4610f8ccee1dc7921a69206969a72be8ee35b20509a364c225a133387d17a50809018e888c056b8690c6891d43602339b8a981f4a886a7f5345c065a21b010a9c061b2d364475a30382dc48e851688950f28b808346079b8288b4065a531f8e9434406224d5b29510d80b444052a405a272cfc434e5168d11fcac68c0c242545b3a505909dc47e1b23943fa51f6868e4104c20cd05384b371219dcf6414e51cb030afc36032d04091c749ce3ad90d923b012ca56077c6c34868fc6c91cce3a486c061e40c0e6d18eb660a7d8d906c9cd2a2a695e361b0196dc4364f20f411db25940854c8e3d202593d94cc6a5)
(k 8 13 0x4446d1174325b314f85165a9513250db2a50ee9b85290a6d888c6d0e5a9f9a9314e533039144ee1dcd2133199a622a521e214b654e9654433043bb8674b88a7e1b011338289fccdaa12a9f13f5514b0f8684cd3f3f1559993392c84878bbcb4d509f8882a244ea6ee9fa4dc66607b4aa64816cc34cafb080a642193558ab4476067484c66b1502a96e930d80a961e1956c92952c35f6043438d123a2e93386c04b625b7129eb3a1e1e9f1330ae9b42d28896c750d22c053e950871b410c4180cb5034fab40db698092f1ec9991136a7ce99aa0604fd46662969f2a627e6627cdb8d4fe5b0186a960a79)))
(br 104
(br 90
(k 8 15 0x27f3382a2220a590690930f9e60b6513199cee2a07c4466286ccc3c90a4343e8304a8f210ccf4b49c74f69f11d809ca07c8ed860a475153942c3158ec1423ad99f86d4762a47b38224a612cda0af81c546ccfc8e4746a2d1ca11e0249a18396da6d2733d08757e231d989d2b10e5448b6c06768189ca351d455056c84762ad92526c83199ebf111ca1b31d82966ce0d98ec1420b8d494ee81905105b6827f4b19dde7b016c96427e760fd3f10e4498db247a19390d98e91d9ac44949038ec141248988b96627482513a72849a254341a1c4e67e0cc80cfcf7afc461aa52021ec3ac555e454e530a69d87b6c067627711173579399d93923c56ce0a6919afe062aaf0f7af9014566f3ba191d233394149dabe82ccca5b949cc566214b3a9ec0d213954853de04828879a856d3f3d94a3313f3de9687afc461ad5)
(k 7 11 0x23a6167aa1904364e5c288a946624568620d11868cc27a47235ab1915a40443c354b0f06c8d64653743e87151158ca0b315690510552a2d1a23a235ca292773655a4b11a11b05394b215305111414cea539662749ec05356d0e2a1d2ad8c8ad23ad9828fd2eb1))
(k 8 13 0x2050b0d04392e4ed2146c5516b112d8e95d21f1d10f3ee2a4b50f20287a5bdb8ea2e422d44ecb510f0f2cc5606a50167afcfe4257e62876c93f2a5f603311a439c5b27709328a514c71144b944443ea4d6248a7e0206d9091c9f842cccd986a2a5549f115459ae328d1b254bec3d91596836b64454db2d438388ea25b0d23a2b67ed93689ec448eb6512870ee6c90d958b3b663a7b549010b689294877285926621cda5b266434ee107334f5152dcb42690d9e83acfe03114fad572d5)))))
(br 87
(br 123
(k 7 12 0x106224752dca403e9a6634b949bab51424c54b5a850ceaab92936c54aca524c4b9abf679dc95bab11420f649a7cb15a84753bb984cc0486ca48689398c76962652903d35c766e9f0749dd3e23d263dac5bac1088cdc889d542111349ec5ccc63db056a1d3352631d6e89b85e7b01e9bd373d86c928ac83db4cb622753cd62c507b132c15080ea6968973310ae9372cd65a27b3056ad5)
(br 75
(br 100
(br 153
(k 8 12 0x5fc4ee42771073f06ecac7634418b1168cac7e66c869dc346b612fb4b470621a7721a1d482a8439dc5a23fcdcfc6620ad1053622d10fcad0316204e9ada36913fcd8cdc36f70119881e6d2b0d15acc44ff3695c3486773d8832de37446b16bf2b106434d94065677101316422bec595862d7e077f31e5c908dd95868cac7e1bc869dc17180dec5095969ee383cdcfc661bab1033b161a434a913a3ab45bb690218d11fd7e7e3443321a7710d828b8b15a23bbd886dc5b318a5ad7e57013d86eb1457e1ad90b8b161a1a21d61a9d16581b15ba2bf0d6cda411ac5454819a305b292b8ee0c5c4532437fbd88ee0c8698b5f95c04c737)
(k 8 11 0x41914812064192b689035ad2b45cdc2c5a265e561632b0d19d8b140697573b92b1bb031528f0dd988199d61a1d6ae77ad9ec18b456e87b21a8d0ce0234521062c851a4853f40eca20ac536490c56a73b11a2ecaf066303a9dc18b11cb845e0e6f2b158a63443661a90dec56a2c13ad13b82d911548569bb973b9d7373f19821c0c1981f4fc6e98b0321aa46c8494e84e86cc35bb7b19894a74819b2dd219dcf601ed8b0332ed1bf87c21b2b09d9cdfc3e1d485282869b29d3b90c1ba62aa4d1db880c86fe33197a089d3491cc66b))
(k 7 9 0x811a22c87362cdc6e9014643ab75a209d68ad468b76b67b06c92429a540eadd24a75a2345374ad036284ac778cb444ac7768b742eb14f66b12a1527b608952a5011529f91d81c158a13f5ac4aceadd39e5c9f92bb5cdc4fcee1bb2b0751988677cb96918b019b9eda333))
(br 155
(br 51
(br 153
(br 100
(k 7 11 0x9f39cfc145afcfe2237882a53832653f9b0c55b551b9868cfc3293303af89091181dfe960ec50ae2d110529b0dd38809a25961ba79f8dd08aa90b588931b4b46be13bd9ec316a2bf8c54055f1718090d1aa436e301629ec6cb045489d68a061aa299247586b76f663292069514267b0f66e98da210da70a1d7d24a08c1d7c853f6b)
(k 8 13 0xc1152818a9a0b144ff064aed623b3f498b50c44156a908ec433db442d50524aa25089321b1d053449050da29ded4358924a117ba08b124f37516e82e49eb5284889012d711959a79fa1add2e624ccddfe9640c5d74f3fbdc158a3041e60a28a7b30492416a21a5431447b3aad4498b124901416a20d2b53ab742c4261bab1314e6a168a7c24dba5c89f126d15a8dd4158a3150d15f405a224e1ab510d628c168c1458a8286b744184fdac304c6818dd95d7f5e10d5ab444e84358b74f7a91724e81f8b5219ed6222263364afa9b0d62e4c92111afae43658b051155c98add095d7c3747b31deda20a77b4fad4ea2148327c4fdac6284f2f63f099ed42d5))
(k 8 11 0xdd1bad50e62d303485675ac869f08637529296b9af7016080db678293c476ce40d21bf90d8a40c10d3e475011eb143765227e0ad1588d927c8ab0480a2ad12761d53b6e91582b15aa93081b75623145111c374a62437b40c8faf0d7dee026481b62cfd3e3146eb544fc3eb7562454a8cfd6b64b440c14ab64908956c982c5468d111581ced92630d522a60c056a40592344c54ee0a16b1520a8ace4cfca4baa1b016ea7c860e7151396ea5280b045ec9e41482a033b21b14819016284167eb5375a2b10c16c9531a3038a881b1676304ddbdb552783))
(br 59
(k 8 11 0x16b15274d90d14ee2a6e866c91a20995ab04c927e689d602375629f08aa848ab75aa0f701122132dd21b054a82a2999fb77069f045757414fac5822e4489b2dd0a22198210c39cfdbb8321a8186cab4489b2dd9f8375b26321ead926b0750995a850cfd0d828a8b74d6c180827f55082dee7f314fb040f6b5262dd4fb456214443466dd050c86ad359629f2be37571bd8c12829e880d06e2ddc988a9d44fad6330755f55a5ad2b6e9ac86630b1275a240c94a7410e0668ac5ba16b5112121b3fcd90d95d7c21a3350905376e37b809ed9333)
(br 153
(k 8 12 0x20c336a8819448964b1460837656b162a5419b9f92bb5b24e616b44b2506d105d152818f58a27eb90ddcd92bb58cdcfc66c56a903206512246eaa5926f2e647480d36f64fc6a9ba6f18a83cd818a6b6be837b101bae0c4c5156283758a753783267edd20ac535e6c661ba7518a44a0c4069b2b16a1d5ba374d622ad1093014190c419156a835cadba37421a6435b043150a4cdd54180ebed69f08a9d5a20c15ac045fe96b5b74c1c158a2742228d20a6ee5c7962886b1467931ba4e9b21016ea358b7d105115209a2b5368c540434b44b96e9d5aa19f68c5361b83afb74808d1af9822075f103afe4c3153f3f6edec909a23153e95dad9263)
(k 8 12 0x486033b1bb2b2060c546c862a3448ac86d608b6cb7656c905b4b5ba0dd68a262a0dadd0689d5ba5b588c906364886a2582dd11d1f4dda18614ae1ad18097322b05202415122145d5ae2a8320a176ea54d2b8696d8a9f1156a8b5c55921035897b4fc1444a2ac96289fdec09fa8cfef79b5adba1620c70106d80a2c894fb746a9421829f6eae4808ea0dd4a8fd620a93067e4ee2b050a93067e8ab753ec50d55c8891024fc558a20618e7ea92af0d6eb2756095a556245444ca5014fb7427dbab90375526f5890511594b753ec52569f890b55721034093f156286c9149fa7c8ac0c80a0647431c067ea9086364abc067f0d6eb27066b))))
(br 59
(br 171
(k 8 13 0x1bb0d3ac042833f3ab544fd83198754ccf6c9115359150c99097968c0666031c067e6bbd88adac494b8efcf73f16b80d341d59203aad4c19fc048cc553f2faddcc40642bd880c84688d148593339dd7c27c86908192d55c9ba330c61196ac850d1925ab44404d986b74f62f07b1bb29648dd5884c475d19ec868c190a7e0243b7860c844a4d56892986846602d5909eeb63445c5a29085ac843da0f1ec91ba48418e86436dac10b5609bad180a7e674b)
(k 8 15 0x86631bc376de434ddad9ec688adb443dc0c68ad592122dd2b607c86b50d1ad819d6c6b5cb545c9ba0d66f2be419eda2c93ac548e8da7482e66a9f1033d95b10c22b5b9da564567e6b1059f86b8adcd4b4fb041038aa46e24152954b25ba414dd09f4145ac75bb5102d9acde0b6dd05b35dcd3f1568ac426421add64d2c18e967bb78d53246a9a221ac96e9eeb6142b91a21bad13dac41532b27e52cc652cf70d6eb24d6d9))
(br 73
(k 7 10 0x3744a5ba1154a93e27e1a27cd911b159fb74b6c10af8d5535a829ad44fce62dc553e374374de414614467f1d0b69f58b443463a0c146c648ac14466064a952dd6a9e60da8906885e963457b20b4b279bc3a96d3ec5)
(k 8 12 0xd9315bab12d6d10b4b74869f0b16e93f648d54a89fb44e64544888a98b3f2396d3e0d96eb44c91039d98c2344fdba892da7c87830f318b71588dd365aa4546eac42d33fc1b25a20c146b1412a8d9692b4ee32d90758a868c54dd629b2c93186a99231b14628a9c6c62d2d92833d831562dd02db7706d106a9bbaf23a7c6e8d1648567b35858ad48ea1a3150da5b2460a2a11a4496c9fd2d8a16c549a2456e3456493b11c276894f96d62dd21dbc1358cb7571588dd6a8b5b2410cb6b16886280fc27ca53a62b4592833d82a58a374889bb2b68ac42c5a212ab96c8a90f719152dd62b543d9ba4a44e87b86b149f82bf9f13d4ce63575381c55a2c9378dd14c22a896e90c3756227f7b1cd8a11162a2b3f18a73cd9bc10d8a3dd2d3f5b))))))
(br 123
(k 8 12 0x88b146288d4358211160dacb602b373cd9ce42c127a64a4a8622aad988b90febab1456b06433b01154c6776722286cdcfe32e44c4552a162cb45461a9d899cc44ca4aa15889105b2777392ac4e913253496cd553016293540c58929b3cec0ef3b58a3a1dd675654d474b7731574c4a186b9dca60240ca690f31131bdca63b4b27298a028a84c8db3b949298ecdd82dd09980880d0c9da95723544466294a0c3b911bfccc2a62251652a52ba989115149d9067f52cdc266b19293720e52dd689113a4b908317d88d2c98cdcd27b1d226602dd629292537d286999e643d545363a2234d2cf3b29a9d96eab7315917259f1f4d14d88cee6213d1d0d4a1c36524a4499e498a524f1990118b1112622333474f3310f26896249ca4b74b0accc511a6862c4450c85324445cc0e524452928b219dcdd82b5)
(br 155
(br 51
(br 153
(br 98
(br 73
(k 7 10 0x446f7a713f16b75296f662707af0695a885225837719ba5af64059bb998308887ef7a79f8344d2b52a6ee4f19b819a7bd8a1547063d90d21e2525150dd46ed46ee4b29243d5186afe2d6ee252dd25215311b9903bfc173643)
(k 8 13 0x5644a8b534e9434982a11ba5294921460a844f831a25092dc98dd142c11d8b5374a113dac5a92d24311bf8692170622b7760c965245f5831121b2db590c608c11522d52a609362230464a550a1824f6a31116b86cb487993493498c21add15305cd8445a2b5256ddb597f0a4d0eeb83292888c9942d390143f5ec186887ebeeb6b0985a8c182951208b54ac442085cad4c14acb4c65b0dd138862b3a75fc6e8ea15186b75324b55182c47364b488e7ca494d86949bd8acc0657a7105a0b4ebf875264ac90da8c16239b3d9b710dbbb6e9922280839c4501bae9448756132c129a43bb843542991d76f6db5905214406566dda7b5cb4524b6aa30dd59492a30d5ec5aaa2567272bd385ae9cdbb4f93b5c44c77317188853583116e97f054983ab31ddc2e2a9306eb7b0bad66622eb771837f949510bf9eea37388e6e0b03))
(k 8 11 0x24c70cb43756214d4549cfc40d011433fbdae42843ac04ac97b888bbd7482a3b3fb289fc154db9a4d6a414b516b3f16b5158b44a285a9ecd5ae6a53090344868c1562c912d1557266cdbdacee5eee6375050e196a0650c5512414bb94d4b549b5d0cb98c6d9b066ccd3dcc63bbd44a48dd0c76929b6b88dee02222454a0c1606dd588446f7a7052b4f4dbd989c1ebc68881dedba7dddc3ef06346f63377b60c2e1a37b0f9732922928887f4f7b9f849142d51b366c88dedba1b0e2429121fbb94cbf8d1bb8416a2ddcd90d26c1))
(br 193
(k 8 12 0xc516319404182bab163218b758093b4fc62c0c2773162628755ac52cee02ad16262862cd5039dc14206dd588508f24e65ab9172d11f64b53bc990515453bdb062a41411c64e2a8192c08ec1b896eea1312d82881c65ba43629fc8088cd262a153012242c523156486eca429aa4ae5aa5545ed3b4cd45bb1513b2d93b3b8b489f3b4fc4c8999da937b50c05824546eaa439b042a756398b61cd4281c344ec7318303268352a4b60ea3f84c7350dd58a6b2025957316514349bdac5a21bb290ad5eda2465295d51d6ec54143494eef701609290165b2faa890148676431598c8829ceeb3f20a375059dc0c9f9519784f5286b41412273595424f22a4bbaded8a93)
(k 8 14 0xc9122c5028a84286022852227609cc3758a4a496c3c90ad6b3ced824309588e1b1ba4b6286a9a2b10b5689055cd3b2868cdad8301097cb5ba4f4969b56ac5219fc808b9c55752f71d0b54560ab16886e88ea937b5dc9e374871521a688a5a6a6d475bb291afbd852af729bb8d3dec8e8dabd8aecd4a4dee537727843c4345b05b9d2c87016085253b8adec90a964357587ddca68a6dde033f0a6e9ef65351db385a8a52886c8094a8698c8087308d2698c3e54d110ddec8086ea026314a8886e972901ba5b86ee4f175bd94b13b81dfc456eb7bd7887dd4464a9bad2c17536c04dda5ca6ee4b2521b5735fe0a16b4d0ddbf901bbca42ce7f549821826d5ac169606d9696981a437f9d90d8a93)))
(br 59
(br 96
(br 128
(k 8 12 0x32422886a54a2b52c4a4a5647450c167e2aeb5d0ca6d461a23cdd58ccc8aa0a1aa8294950e7543c19154166605550b7421e4347ab6ea2d74329b51135b9ad7ab105a1afaa8833122732728296d4383869ac12a51198793190d0aaa11d8630a8cfd294ed6a1059f975423b0a5288b9af7059f8cce61434cefa87ca4436e70517d5de5221f738295199d2c52cec86930d5368a50bab50284aaa5228a53486e52464b537429466a1288b537450ca16fea6286d77514bb9943b5c353250c54c4c4a1b99abbbe6eeb352a22a553bbc360a7f)
(k 7 11 0x3545d5734b73686b74a4850e37061296ed5ca1b584cae6dd527366fe76d106e88cb77077b0f88eb74e64146ecec860914696ad113536a3add948ad4343303b2d61a171cd90e0ad1129cd882e6ea240c39cfef6dd99a4c2626906d26929289ac3696c2d91e712524d4998a92b20b0399d05bab1))
(k 7 12 0x1c224e7f150939fc0425a7f8a82e94d3c9fd3f80ae40f3153f93f2a27f0ea9987914b513fc040738a9248607310c92a8c54f2082dec761f20aa590e7e935a85ac5415299415156ed442191d4cd6b3f58b445a94a16b4599882b74d62944a6826b2523453f82ccd62c9))
(br 153
(k 8 12 0xb10dd3aa7f010fe28602454892c67e96ae48893f03acfe23015a88890c5b2a27f58b4410aa5309034487b1524358b245caaeb986ec1424a1e50c551211141606dd5892d2a311214448d64312910ed67f14a66ef610d50c16a3731b3a1ad7570d7c353229343218df9e4893196e02c1050a662a485225281b6626ea855216b86a0b313756a1bb11101a6854c16624450d40dba551971714c60b4954886957cbad50a43a894d0c64443e34f112ddeccd9112cb9bdfdcd579f84cb5e610f6294926d2144072e7092986ad480a0a43d4a4147a40505a49832b39b0a58092986daf2ea9968448f64298c0dadd4091a2248531881b743690ab53d90c1bb97b5866336b58414f79719a86e610dbee4c125ba64d436bab9fc508a14c92912d5f61a4943c860ba879b4853196d82c5)
(br 63
(k 8 13 0x4b44860240ca14b62ab92a2808698a8dd4556a1bb3948437517990ba349435158b44265ba37489948995252d1a3731ba346f7578a864d336b2977323241543c9919b5d5cb897bb58b5414a1b984c6d672ea77babe5c20b73a985aca45aa66d6142511116eca4286a70519eae02c11215c843603313756a40481b74296024560a40dba5510a549575a90ea25cd5712b54f3f030dd416539321e374a12da062024064204c6e90e1b6bc9e5c3494a5ac52e4c2490a33a592b81901080d4e6305094daf2edd21eae5a29aa5a843744b4a2a1a5eacb5a9610d50d5f26099d7dec4841729980850d5e530db5e4f2e0dd2ddc4c9c37061306d202b5d5d6a4452d6e90d82c5)
(k 8 11 0x1345896e2a80b5425a81b051222c6096d62dd06eac4b58a90516b3b34880ad50ad1102818b5428c9c0481dcd0531819aa4692150620a809b48515782894e5dbaa9175809ba4b53b82ad4b6c51ba808277575ef06374a1264818d7568b8a8d5244b11ab80aa5924fca884f4067eb90dd9493f0632487c5b10f563744fef705cbaa58a374416f6c5082ded8b290d2628c5206dd588c550c5455c8b0f244843b596e5a05b2d68b46c04c5508455bb7b81e0c6e8632058a10218c4344b16521a4c51bab12862a2225084386a24509e46a911285ba8b80ead826b)))))
(br 67
(br 179
(k 8 12 0x2a4865b6eb042224444e622999ab75821baa968854b744b425486776eb048e90f285bad1a8ac4374fb3f8508b67f5c87f13b5888b3582d8bddcd43353fb75826488b20c20d6a448b55890c6b086428b530542284b12d49dae4b67f68c548791109e33a86965ec19e234b5a83d9bb4b428b516a90c442365b549115ac143686d2d8b92644c96c5c93f5888a96d82695a80db6f3496f65cb72d549110692661ac101b503699faa50add21831e29d2ccea106d6e836b7572026675096c408d23d85b0ce3d8616084d422849f92dcb96dbaa9358868b8dce2ad511b25a6d29466e1023b4b43c86b5348b622a60ab50d3572d50c14262a1b98c12861e19b6ae1e433360cd979596c4a7574b96b74fec5)
(br 165
(k 7 10 0x10d6eb040b599c1452a2da247445b45bab12421e56a31eb6c344ce5b21648ad2629692d4cd42a1c34528adb68d58cc85820f75b374152b16ea2c14ab599dd426663a1b05a3010b5998a4a1b2921e1fc6b50c844ee0a04d4333608a79fc5245b549b353cfe1d480cec876f1019093186cce5ac5)
(k 8 14 0x4049fb14344a08219dda27580899cfd8ab518229e5b3f85458b3d263011516298314a869921324291d8bab80cb497a5a487264bc80cb46bd5c548625a608a12db1490a1b9718a434c596862c850d648b6cb421b24ef012a20c16290da8e5e82d19987f3141a35115368b04ff15bd93327ec55ac9e8689513058b052a3a75ae674d1715fe4222a86e2551182a8e9c60aa36b99880e5d0d3ccbd9159088a98b7b92ece7f4121a1a786b04f65c50d8a91918a4705b4cd5d5485b608a0c056b979fcbeb773116046c04ddb5b0486162808c52929cb469e1922657568c5462899315a3019d90ede11568cec272d1b58c53a4d19d890901376d643d5d3cfe5053b13b94dbc2d602589dc5890d133212d6c7d2602c910a5a821487ab5eea2c510d9793b4786b2c4ee2433b1ab94a776fa7b06b70f)))
(br 59
(br 171
(br 96
(k 8 12 0x1522a5a30508ecfd336eac446449c15a22329fc14869625b6ec549788ea9a7f099a9e5c34e0e5a25aa6db490847532dd86d466620b33086b7486c16674d27f2fad92f25e25f5b35850c147349cfef7011056ea522524e6a68689381b762a1fc49905359053fdec435ba198d65b18f9d8266b70dc98568ad8ac8497ad70dd590e030f21a1860a6e905588829ba9394820b1da1b441fd322ef33829711bfc7893bbca6870d0ad354d62845a90d261aaa1252b53fc86034b)
(k 8 13 0x13f1196ec54484f22324beb7739fc041fc8cdce2a2427911921cfe02b91ba2f70f544fe14a1fe2b0f808b990d3f17b879fca184a6b705868552661f1415ce7ea890cea1bb7520b513fc04218416663320a4ccb2434594190c4762b7bb9a96935a89cb748291d4cdba23b051524c9715ee3add87d44829ba4756b3f58b4415a435a81f486b53d8430f6a907d68ad54a0ca4353f82b74d62a44beb70523aa4c3c96d2d62c9))
(br 187
(br 96
(k 8 12 0x1051ba34428532ddb996c0eccdcb5bb0f05ac3696544636e888c950d708fb8a911088cce6add0a5a67356ec3c86bee52930a8ab2a1828dd3f896ae41336b13866a1359330a14c9314b51ba99fc82899b59ac46ea69788deac39a4e7e3443598ca6886a86a305998cee61b42860b3305e1ec86124c66b1516e94293086ad863999512845aa0a433f8994a4d65b0a5324dd2886b12d9c9469a64c649ba5adf443535d0856cd672a19489a8b9a861b3309accd426b133435427f828ce965443d8693f8d649cd44cc7f1d94d49dcc4369ea99534cee72d1712862a86d261f0120a748a588f99c4499a9647cb416ee6a5cfcad836aa49998c0dba267255241cc662dcb5f6b1)
(k 7 12 0x993ec465ba7dc54248219268ccfcea1327f50c0416a7504cce479419fe2a106a180ae43540ce6999a8420d427f03ae750d266fb88c0452cfb2b531b2870ccd29888464eb3f11d3996946637150861c27919ccee6935a846d431522a6e9e46eaa43e9ba1baa199a3ab558b445a819ad4f65442b7212d4668790c155524355b5accd4a374d61bb2902a667514fdba68c1562c9))
(k 7 11 0x6d7d8a101543f3536a3adda5b046e9a2524e9222223050d3d2cdaada666add60825282c7488a65bac114a6eb46a2b11196e9f615b5a9d4476e6419fd721f6d509fa66764b61e2641fd3331466e6dd608dd648ad886b50a15a8dd43c2b5429ddcd827f20a20d6a9315a6e8dda8a365aac5a315)))
(br 98
(br 173
(k 7 10 0x5b4a0c3482a8624e77151059d9490b52a5bb3b2188287d273f292526a29097b6ad3b0b6939f9114542d4e649cff366f0994861a2933109394c6e0a16a60cc52b0f6415271b14d68c86234b0ea6e8d18283756b75b2854c16930f)
(k 8 12 0x11b34c14376ba50d3f8299b4ec6ea774d46ee65b0b58883046b2d27e8acec96c45bb6f222284dd5c82da247360c52e762349a2d9436f6085b0fa3ddbc2d90d526b05b508487365b96951bd8fb8d896845548da5ac140a9b896d2f96b77563543d94ae114b3da1add1aa5310ede7f16a2a6424d5218d8b5222a99f9192246e91182aa65a52ce129e5d6970f17fa5911435ba82cb4416971b9493f3ed1b4bc86cb49fa362a69652c9616b1b20b4b2d87c2a60a0865b6e9f611d4b60a6eaa6977120a20a6b16a609cc07e967b27854a2420bd3a59ec96a11d24fd7b46f0653a884490a1f0a24fe0b9b09120ab5bd9bc94a0b0f3ee2a93))
(k 7 13 0x4c82da662247526dd3242d60a285bad111143c96c35ba052e226d9ab7562434e92960868781570339145d38abcda59b66add49886a2592474ba9331120b4968ca4465ba7d89a9fc9c87f9696c3582de6cfb9ca85720b67db544d6764d449cfee62645ed273587b75822e46eac59211d5a8bcc76e6930fe2feb5498b9b06ea304ad5cd32a10a18c99217b11dd7c6cfeb182d25a315)))))))))))
(br 73
(br 125
(br 91
(br 153
(br 79
(k 8 11 0x2c37f34e4c54d69eff370b494eff73086b14d1b48d110b8f31ed3dce9b4f060a244351369628791ac106a2536882ff0d629a36909ab14a618a2335d369e15c6292c6b1516894e6e97079182531b84189d304a61f0689e5062449d304a637bf82530d5e8298dcb8ecc9ae6e234f1295e814e1b41536e64a53526b51536237fcbd6c6897356c13a5362a5e6a35cd11ab4912d628546b6c53d8c54bcd6221a24c4c16baf496a925fe5220c29a5d12c5908d729a6d1a22758a7b242122c5a8a5a8906b62a5c254463194e4bb061b77)
(k 8 13 0x1a22055b7729a0cdad91301bbd3c2055b970a6ede9e2d4790eb2d0959aa1a9dbf94c1016ad369e2752dab8a11a301bb97c4354d43c2bd6cda1e55b44887d355b2245de6ecf2994f2ff3714280ddcbf7b0cd112c1bb890a1b4d3320a96bd5ca6dfeeb650ad908651ae7986ddcd234535152651ae796a83cc34bfaca292486ca41446ee5724292a6a27467d44bb9e456a5e1a6916a0dc5335cf2d5bd931484bfc34608796895c1126899ead9089d4b4879e4314cf96a0e1a6920215b2d0a996a0c7986b571e630892195a0b55095a4152b350bb9a55b2121e5dc9d2ee6956c359e21f0d2d5824b4bd04ad06ae4d6ee56d77bdc35ae06915eea79112679354176f5116a9ea6a26b5f82c6da277))
(br 141
(k 6 9 0x13916aa917a33e6ad50a92a654ca9d3c5496a77b2c859ead0892bf199084b69f2187a02c513d8ca52b889ed3e724e602d1)
(k 8 12 0x12ab50ca5f2ce2b4b3ca42d55301969532b72990aae232ad2b7290cd86c061e77242152ad968652723297c9e35d39286406af0f157a185fa7e3c21b2d484d3673196714315b3bb3cb49da6f21203570cf9a8cf90a1b0f3beac35ca796894af6423561e35c30f5333642a71319ca5b0128668ca4ca242d14ba2c80844d445d53767cc462aea2ee31b169f29868918ad2559f353467233412b518689710abbd466e19c4b9e66ac50adb2965a090d34b3c5e8b2dfd8a0adbfcde1b2990dec253358c8bb8892758a60ca61a1199eb442d45ab46ce94cd6722534d2324a622bd0feabc344367a43652a99689f5a54d1399aa5acf56c679550799aa5b7f1354b6ee506cf4d62d445358a17f4fb14ad96825a9f62dfe1b291121aba6ddea29686319a8bc3cf6434b)))
(br 103
(k 8 12 0xa74f4d5141928297756ccb602a915236432cfc3289710aa6824f49ed9496939b2c94d3212421de5a9f941d592d2d33f39af627f5f35496a7f4199c34298ce3b892a0aa94b866c84998973b95b0d53b041dc99a9cf64b5394041dd427b35413d5096556c16720f656d6c8da56033f549190ce87a546c8671dd52139b2c9454cb4d2233651032d46ab6422370513f6a8b4cfe0b8d404a6890d4cd59ace5a2b50ad4683491aad14a25a6956496a8329569b61a087ad66a9099c87232a74a84656a4653b90ab5a2c5)
(br 83
(br 94
(k 8 15 0x8c95a2a654ede4698daed916a4c422ebf1905458b2d91622ea6572362203cd85759895c586468d86b5db33f177060d76de2a4c1bba7c9e8a93646b3f6b97b29b6f1af771dc568a91b2355b5af3f1521e5829f86ccc4a49b933cb9dc98a6692a9a891b2ac89f21e52ad8689ad2e330f0d706556dd5b22b445b5e7a2df4d1dca5a2c0ca796bcfc25c83569e63053704d5b265429253ccfc19716a5a2daf770d79e822e7ed70adbb84bab67f756cd4cae3cc536ab3d48d1a232d7588394f4a529a89314948ad99b053f21)
(k 7 12 0x13f2a48790f9084a943394055202d67f2d80aa56257c6ca428b14a4856a9500926335906202432cb333b9a52ea956b349fa5a5686ba3256cfe421019fc652a0838cc849fad432a953ec5015b0599a7e7e0c5cb8b59885698e972d13ea88b50eeb12e37799c964221eb09e41aa5d3346ca54b6334f2892b61ac1))
(br 79
(br 98
(k 8 14 0x50e36531778682dc3e5a183774fe42224c1133a6a0c6e33cdc50c43c322f75b2da4eccc6e41298121a595caa23090d2d1b2b889222492987cd62f52d25aa194ca592d06f358d8a1ca66613396a1ac12d4764112da5852e5b212b7358d860c341830da1ca6666bbf81dcfc9fdec94ccc1b835e66f60c188a5a07d129494ca89ae674f14354ca99ce5a4b486b042998260486a6b11adca6677fcb852d3f99896dfd622d4c1208ec24329bb85924296a26e22b5826b9ba5c2c49d0ad86b066617b5114a2c4b642831844ccca61f4bcfc2db0642149b7d4c36d0c8cad290cfc48676a18c19f96c3f94d90d2c5fd6fb49739f889274c12da298760b83b049a894c3e97bbcce5ad7)
(k 8 14 0x1051015686709bce54a4ccf677088ccc99c048213380cfd3782a5da2b5112484448dc1cd4a770adc8652486661294eccc94c861a5c67a97689252433d0a6d2e4329092a5ea213dbbd753f969774fc448b9cfcaddfc4a4ca2a4524a9249ae6b774bd461a4953b534ba879bfd6c25ea24f5253c8b9b2e9796ddc53512548853ccfe43336baf413b52e42ad49410b2d56c36520aca52532d65b3715532f25908949061a970aaab456c9642173bfd04569134d24b2986b5e66c1))
(k 6 7 0x495522b61ac108d2b61a15a4f5632168b144353a4cc4a65a414655a0ee3667f8527e0cb253bc8562bd)))))
(br 141
(br 110
(br 99
(br 59
(k 8 13 0x115091a8c4542bd29e0ceee26377a9883b383fc540914e555bb9fd43119a82661f3110f6a9f632b5296879061222035152e253b158d52591d068c754b290b88af1301b386ace4145070f3130121e132b5a5c766221e4a672cf0829b713015088792e43ccecf354d6a904add50e444d534833d422ca3a33a5866a64c495b0cb8a925f0eb76734ecbcfd0f310a7a62203890da1d52590d2a1418989314cc64ada9f0106ca32cfc7919bbcd480d4e1eb7)
(br 65
(k 8 12 0x1014d5190b295b35b1632a92225089eca420c7435c642163a8ca4552bd04f58a3e8a1dc4a1cf4d299202a9bb888a64a997882aa51d15218c4b4bc040bd25869428693fa642e62bcc46b34aa6ee2fcb943284cd2e67d0d14b834ddc8ca232f4c94354d7423a2860237c79394759bc384071e3705667d389912c2f4fa404765705667bbcfc628cbc04c62728eb651104ce1f123172f0125d4e9e0cd19a4b428632324b3ca643c896a10992582890c4a499208ecc68aa4b349fc50e3a1588d35989144d26722a22365475b22cb391522ccbe022028909633c66b60f223a1b33a6482a3a4765262602a921a1eceb7)
(k 7 12 0x9a88962848c457aa1282449a24049ac454214f3fa85aa2857ab518a2847150c8e91d8895380b169e28440512631c48090f0ce5b6cb16fea5089222bd5091d0c58ca4410eb3b1632d5080a3b4314b4899eee4750f21f5b1059ca3b3fcb9293454b0952267218b3587c649495da0c0487889a5c76fecf5494b4bc225530f11d4ba1f9711da5d9d6e6b)))
(br 91
(br 104
(k 8 12 0x2be8b01bab67e4fc3667f1dafe5c338d9a586cc750119c6c8de7f670d21d8a8c767e970da6c91d2847daf8ad47450a6222ad93584c5676c9ae3a4ce035f1318c819c736c9ae3a59e0373199dc4c46b15182b663a13f99de56780894ab4b3c74475b21fa586b25e1f4a1a78ec27715404775322a1f6022e745276b5db880cec965cc8e8266ee266e79b1bccc8a9b4d73f4b97c454d93e91d4072e284cd0d99c9f69e2e34f13d07d0a3f97c65e3a4c461e727d8a89c9f603530fa4746ae3b292a64e70654c8ed0f57152863567297c075e214259fcbf67318671fc1a4b250e24ee2338d0a0b662b3906b2a2afe5e662bc57967eb8dc3ee24aface6b6cc74085b997d4f998889d56a0fb33184af6cc067e83)
(k 7 11 0x264eec11329cc4441a72a287787c6443e522b67220d3b139a29b21de1e6b8c86c9ae3a01ad06cd6c8b5366333913360819d066b33db31d03306b82a0db3019faa422c32acf3f8e843aa445a7ed95689ccfd2e1526ccd43e96798a3a3662353177b382ceafd7b66a6630af53c2bc7e26288c750f676ccfd062a4549b48e906b519f0f0a92c8d6d904c5b2adafa1e73119879f4eebd))
(k 8 14 0x1a2314cdd457b2f54c35835ac5a23142b20c5498a6b5ecfc1c4c52981b63a48ac4d7030c640c45af4a65948ea2c47462a45630335dfc16e9669c8cd0c5ed7cd6232c523288af50617a4f1524757a5b2322d98a1848c8c39b5e9ac0896cc457a839f854a06c50a934503589ac31552818d568a0ccf672061a474c7552364286be444afc64df0304b15f8ecc4a13fb444c6de808d126a9f8b33127e8f8eaa56a365191518ed2c569220fed92a63b5f11d529190ecd5489bc54db274a330f5e88c9019faa443c7646413ba0c051d9fa3d522a51981ad42231d47af50e2a62d67ebfb442b51d2228e95b7f68c0c153432875f8181c55ed1232a99f82457a2863757c0efe6b1354640ccfed1142a95a854a351d54d7a2320967f688a154ad4469354fe3aa9af6ee774b8a912980ad474af5eecf)))
(br 116
(k 0 0 0x0)
(br 104
(br 130
(br 83
(k 8 14 0xc556481ca465d67a195f62c645b871529496a99a1ac1b4d683286975682865367060b35523196c66a0d3f710a93691a2345ce5e83b397b063dcd7b99a774f0d3d36e72f2be16da0a7aa92de7f8b0839793f57c5b9dd9cd613fa4e5c9dd9e8652c59e778d05bb3a7c97b1c5ce82536229786d25c5b2c4c5b0eb3d2e773f62c045a98e4192e2a49fa344565e9fa0ece4bc5bd3c52cc72e93f8b25e11a41cbe7f673589f94d31b3f4196f53d2e526bf970c14565367a18b152c8a94a8330e63a5c57d4fcb93dc3ace2a33d9f96d8b1d)
(br 99
(k 7 12 0x13e09f8cdcd6a7d0fea114b23a5bb381a66a9f25c9ad4c4bccd4bbfb144754a1bece16a6f25cfa097c4d3c33f1363509dc4884759e234974f9a44b93f53d9e91548971f56e19b0123a4fc544049f66a5d626b12e12e9f5a8cd10c50ac68e9b4a7a5d6e83)
(br 91
(k 8 13 0x2bc56836ab75e8b1424671a59e022a4d91528d167bda9e798ecfcb9a7c9f88a9f41b51a88b369e9703eca6ce6255b0b8e2522a11014759b9f8913d9f6be123710fb9d25f792036709150929b3d2c50ae24ce028e941267012891d50c459f43355a7335d7c667732e1b7a693cdb9de9e2032fb395140480d9c406ce672028eede7e4fc23b3d9fe1c2b66a2265367a58c51ac4ed12a78ec0eec703202db82ce74a1258db9875ec6124c051d35cfd2e5f0ee284b8a7e9e0c7d3e677129f019f8c7d3cb1cbcaf830e3e9f15063e9f33b8812254d34bea7cce033fdb82fd34508a2772be5c6b70301649a8b3892152333b898d8e88550cc580cff2e31b511b219b8ca7e2b351198a8890a297ca2e550ab0cfe032f12f1428193e7bad98d8aca6ce83)
(k 7 11 0x2c43c91d2db1462a0c23b3f589ac588b12964a4de1b1626296d4a66c29b1997dce2a1125b35a7c978fe0dc6337901182b4ab729a5906772a6062ab43f4f3581c4fa2c58a531ac106a5c2903b4dfc2258240494ab56a2877f4fcbfdec8ea24252c156d3cd628551056a852252b04252ad47606b53bb3f2e97))))
(br 140
(k 8 14 0x639bc638b60af1ad9cde9f16d0cd6aad16e568fa0f767578ad2fa0c4be7a29ecd19ab52f65217b3553459d7fa293b2fe183a766ece1f45ab36ef4b9aca414d4a71ab53d9635fd2f3d4f89ab5456d6a28a5aa859a18f716acf6731113f6693f3149899ebd9e860d8c4c56e67ab4678cdbc83ab34bdadce66a2b456853f1b2941adcb116e20d4ebd8ab644b862a341cc84c75b8359493ece4314269f67e9dc85aa2348896794a7c94a7eb129a9c853ad676d529a182a6c4446d265205b46a9c9fa5e76c5a289f27e2d7167d50c1f4f62bcb567b567a5046aa825ce9b2f05b5396a504b14bcee2b01)
(k 7 11 0xc731456adc20d6ed518a4fa73110c73f88920d6e1fca70ee6263a23b5f4a506b76c89e95f576671d135999639ea844f84febf334f63ac58891d276aed0ca98a93667e4fe3a3662ac58084f51d5b846b944fe631daf93d1ee5bde49c9395b952a113d8ecc66a4d49aafe9f4758b1111db3867a34faa1888ca51d62c0696b5)))
(br 98
(br 130
(br 99
(k 8 14 0xb719e40aa4222b12229f36880aa59f7325e9fb2e2b688a5c54b3eff3d0a15e91158ac64be024fc4d6b77f2962dd9d3f19141588b656c80cfcda2850f13e5b608670a0c051d33aa59e25e8899466e7e0715898329ae9044f923194bd3ca78d629e572ce33ca5a799c5615c4b0915ed1d4069e6b4b84f69f1d29e197a9d3e5b012d894a94c10bc6ccf42cb2d809961ea714253e22808d94067e6454f404ad8b7198a854a026529ebfc652e83048a9ca56c91114ad99e8acdfc2cf6334a931127e59e5e2ce16ea769524cf96c045e887cd52f1754ad9b989e89f9adfc5fe6b4b13d9aa033f13f59d064bcbe320a9b654a60c3c5ea0ca9840458d8f2e40491c3a5eca2baa9a5efea592c4059e21ed918297141a4a854a52c368e297588ac3069687850af41c49143ac52e6b24a526523379725ccf9696e9e53)
(k 8 12 0x35906a9165a59070315243c5a9195496e864448ac64a58b73f29889233354fc9aa7e4fcb687decd69f2222f40b59ed066aa967a1c818446074f3585ecd454a022f481a7e6b48ac42b60626aa91230335b3f2e9714b4d55222ad95e82ba66a3ab180aa48c91d6caf67e2a57b0669835543edf3516fa59073f15260880c66862333f27f7343ef7674f88c906a58970cf11a6798d225bc3d54a589face8352db31d81a9c8c841d9cb397b4b9061071953cfd3e24420e2a4767ed90d9aac457a06d0cece12d2e5f13f6c8b3a5f6388a0e06b7))
(br 128
(k 8 13 0xb72934d2d42cf73a69679dc644392e1429f539450b153a3ab529b199faa429c87ade9e534a6cb4a288da6cfe321aa43d9c1ab199fa9c4b93f53b3c0fe652b65a53e1e4ec16746d668a5169b3f8cadd0223aa723a4b93f53b3d5212db49ed3f0469ac536e7a7a7adc8e86ac669a1534d29f2996ddc3595b2982d6968798d4e20d6f674fc845385269aa702d9e54a4fcb54212d2da961e1e56a27c528d541c3cb509fd354e594a6a7e5a14597d944c52f53d361e153110a653d056b733285b0cf2dad496a964b482972521969b0f14150897879ac25e1e5a85e83129588948874a52e5245254b5367cb54229ca685594a961e1e46099f295a94e9e22aa6cbca4aba1836719f49a2ca48882c4fac12bacf9486926511a6cb632c7)
(k 7 10 0x5b20d3e20c2de075f56c64468a48a99aa3296d8c609235550c442958e40d6a18f2d2d62a20c41a1c9fa9c29e1ec71312a58e0da8353af457e6a5e8c71154194b57e6b03b18a70cc5e8895960663a0eaa87ade32d9)))
(br 83
(k 8 13 0xa2a9a1dd9ecd097ce43ec656a2c450a0d9a284a186d8c96d8241410a5b82b04a5821a7d062846b286b14bb35533f0b547582060d3e1eb70b3d367616e56d65554f42856e60d367f196a8a916f550b52c51a234835b833d1f1d2ef292c5532d1530f1aaa6c659b21105609052959a4b46ac3c3561e112d54b56a63a18c127e449620ce2da84114ce3b9ad9ecd54882b043684196b2f3eb544fd1582a22225aa4fd15588949a4d567b3632c7046b556ae5)
(k 8 12 0x8c859d1319077b39121dc1d6ee6b4baa59a149b39ee8d25d829f020d1305464414d6a99fa426aadc47a624744bb04a191ecd5492d72b3c4843bd9c909491dece3923494a0a5aaa59a52ca5a4377242973dd820b3051060833d983190489dcf70f90b556e33452c3ba5d9b3f18257c97668af9dcb76ac842a56ae56788a899a32532a67782b042243ead45352f3eb063233c2a7753bc3c8c912835bb54414d513f82a52b18c90520c05c67a788892aa2989829a4eecf54b358ea1))))))
(br 157
(br 107
(br 91
(br 80
(k 7 10 0xa752c19c561bc0c346f63645e8db058187919c4c60a7f036c0c9f8287e96374bd1b282c0e1e1fc0f82e15267115b38d50d9fcbf039b92c2f456092879dc3e20ad94a4da0be3b87c3b8ad52183030ab4b2c2a587c18277d58ad2253482af4b0a96354d98193da895448d8ba5923d5cb4bd929a5b04fe3b)
(br 70
(k 7 10 0x49468ccc29c0c2234d456073711507758c16070f03f2b44d67ed98c860c0d3f15160cb41630327d832982d2c4fd5246454515bdc8c6e3443a646a92321b4d991cfc566b0c1bd84169615cfda20ce53c148883f8bca782cdc8a8d982c3e067b07754915538305b294c14948d65385e20a6eca4d90fc66964a52d26b1525a40e2baf1ee6e22ad94061e8b)
(k 8 13 0xd95ecfc4fcd415d37458364ae8b2a34b091a8c8e7ed10594893692d6219ab1344d90da689b21fa59194c4949518c83fac48b689b3159b9313661f0308cd2c8c9b3239f861eb7454ccd904ec052a54c3e6a445531521b319a5919152d991cfc4a8952669f6093a1830f45843cef1954cd47a13ab12a44588b0da2bf01879dd53350576c90a1b31954af4cadd222a994b48e7e115ae8d99faf414e8b9ba4622d4b22b239fb441126d588306529892c4f662306520ba5868cc66f03828829b3030594af8753a2c0576727f56243574586690ca6a62274852c62a4b14e7b81cdc5feae21c8c218b14f4f613e572ce9e8bc6a957829dc960dc8b3580b10c2d3034fe0a4b2429f9af560b4d9e070553d2e321193b90546516bd1b23560321058b662a31531304d982c0e1e79)))
(br 99
(br 130
(k 8 14 0x135364770da27e6b1929a46b44235a24446ccf48aa7ed11a22f048f12d99e83fc0d3f688ed8aa50c5978c14f8749dcc54e83bd853d2525fcc53562b1950af4329a23644b5b265344749b268d451a0d12da946cd4c9f052995b268a366a364969b33d03c96e7ed16284bdbd6716f61ea25656f59dab1aa612362b3f8ca9c27e6d3290f1699fc8ef62a27127e918cd4bc64ee0cda89c49692d3cb14de40c52d7b4bdbd673f88181dede9748e967f27256e1e55cd5d6e461fc774b8ac5467e879572a33f918a1115b79fca89dd2f7b258332de4e67f4b12e8193f25eca297199c8ac11a419f86cc64d1232c54bdecd63452313f25ec288a724fe461d265344e227257525573fd441953d123b0a85b268cd4575159e9a2c512e54672544c18a818ded390d95ed443e9955e9391851b159fc64b6b1)
(k 7 11 0x252096812246a9ad8aa9016a5e7e918b2a249d11aa70469c4b625cd648cfab15eb649791a3149718aa113d2da354a25c87cd49ea34c4a725ec6562141183192d95b87825decb99025b91a85aa11250af5bb151ba35452b7417b19375b33f2d85eb746e90cde4643157a22444b165ad909f5e832b154add4bc44e9))
(br 79
(br 98
(k 8 11 0xc13fa8416d424cc8ccfda31101c552b9cb52e16c535086d284204359d5524b562978cc042258233458cb440d12c1888b105b9faa4548a99fdce024b452d2252ca59b4d609aa88d4692dcfc1b44491e5b0812d9ad524b55130563038cb745a5572d84e8206b31960cd448982d1bd8b10c1b4cd65a274972d34b06b0f87d0b27118c7b0da14d220a6890f9ad2f7b10123244a5d820c18ca3449583694896e7e54448c44446a212f6996ac4c295a2af370d6972d23692e5b8cb060705)
(br 96
(k 8 13 0x1fc40ec268d0c6a852e7f013459a0ae6ac557b1909aa326d218244549b4d6770f8454f7bdc8d371b845a441526b0f9166d115918dc7a50c5ccee44aa48a8911b67f193c827e572526d8ca3c5ea864fe322024b5fd52892db7412c2587c1aa798c96caa13507cb7731dcad1ab193883c9165712c2a901b98dd9896d52133b996d4b03b2d901a5d9c808e591d5c1862b373fa840ff198a8890e25094c809fe964cc74919449b43ba44404daa9358bdebc1fe534b4584109f83e32331120f31540632371192b8209c4a90f9ac3f87106d82a846e22482a843e5304de036122a80c651e4a501a5868a952a2f2da341a4798a844b7440e0b292ea4d5756ec544486eded4b3b889c5c048226f01a4866c04a881dcd77f9ab766697)
(k 8 14 0x414fed11a274cd450c64205baa91356e84bcfe024e4376dea1ca44d4b636a43192a84491947b755212e6512ead20a7d121969caa13f8792743949d4b9c4a9137509158ca0a7f68ac45d6ae374344f3153def64b4b7d45293de96152dd9981fd630522a52d7bd7cdc1bb57d5a9616268c56f7231624cc2077f96a7e6d6e9ca0ff0568a5c961d24907938c14488e936a344a4da4449fc6522dd1ca152b10a6916e9a297358bdd9c96929829158cdbc6890529236ebcde972534b0dd94815728c16f6d18acdd161ca74cb4285ca74c8c1c62a74848d4622dd0e23fa7a292d18a8cd2a2d194c144fe0a4fdba223514b4b7a9e7a94848b74525aaa10ae41692d18ac64b6bd)))
(br 83
(br 94
(k 8 13 0x6cc142334b46a5c828454d94687e460ca344689b28136a34395523651a5f4bdec6c9055092e444d10225b21f3695d1b5f015aa51a266366f68d4b98c1593311b7b4b8790409b45f0f85f23268919409b46e8d062d4479588d101fc2aa2d946a5e7e0d99f9830511a3060b370d99ba5e066b30ab38d1415192322dbd897b0854a366a1b38548c2968d6cc648a98a57c4be14468654b8f3516cc167e1199eb648295c465b272888c64713160ab11ca2333f6ca36065b08ccfdb21c49ec3c5265f193c85b25e525aa5f0558c95257508d954c10db32f1521f4b8828a597e333f0461398cb643e974551a8b)
(k 7 11 0x4451a8cc0cda0d73f548a8d2c829192dd9ca8cdc24a79668790cd8ca5ce2548404d966c6448db30546cfda2b122a1c60a33632152d540c389528b508e540c344e222cc6a54bb0425cc1689aa254a912e53696bd911223893589711ad524ab12db467e4443451a0c168974f705025e4b6582ac606c5))
(br 94
(k 8 12 0x2a456b442b632d903ecb4a1314a9888d925a2b476c582854943111b23658b0519d4c3658a28496aa622076c58281de2a6ccfe332f1a2225520455b26b16b049fa0ad156a34bd8446f7191128d2985491b7b2f814d126d04290cbe0b994b6234468a9236a2890dd41622c53586d18a18a6d18a651e9b253088a258a07f1ea843147a892996c156324688cb751203d8cb748a82d48c158a6b81808e323451b0501f9a95b9fb744fca96e820b85e1dbd7f1182360b3fad92cee2b4378ac82d2c3286e8f43cd6d420aa872bec59fd5b0322a68882c64d1a89191a28c8f5421fce556dec065a8dec46ad9dc76b1)
(k 7 11 0x26ad122c39472c04ee22d053955a22b371b2366f7051ca82c8da2c113d2b5b23195227e2a6b28cc763120b2368b1440dba375ca0ed5a1019a9054cd1581b746eb94ee135404eea915f3b86d9fb959a27e46602a90548f6324642265a6d82c0d8a1ca0fea12467b9c59a56dec5ee4627632829dc9ba3211b5182c0c91806e6b66b14669b28d82856db4b6a037b48c55e2b398ccfda2b1))))))
(br 110
(br 53
(br 91
(k 7 12 0x105444262ad6cc5487867ce6cec72721578ace646272c118c04a9f8a8abc56737f4bb44267a7bf894ce6ce1dc8a86311556a2db214b8cce4bdc568b7f9185eeca0ad161b53e23408cae9f63dfd2e364464da6cc566e173db88b2a575af9dc50915069bd91701080b5517194a9151531963dfc22c80ded2a405732037b4fcde1f352225463222aa5b64678da779190115abd2024550118b452f3f)
(br 99
(k 6 8 0x56c68915b3a7c5ce2a4e49ca46224a5151837f4faf49c868dfd3e43c4f8c3965a5b3e7367033b3e721a48d18ad5878c54fdfe32a9)
(k 8 14 0x4067e81848c657aa9087549aa2329146854d954166ab48c880c15524d44de6a5511ea9345624dc9fa6e6726e971032065b9b848a07373392ea96285b52c0b61f0cd22406f73f22a39901a59dc9fafe15248dec733b8998a9bd9dd2f5710187a2a20a5717b8cb148cc56073712946a6ab3bdd8212e6d0f71ee5b608c10a136982591e52e731159b80f3354662b7b4cc469ccee5fc8acdd2e7ba457a9f05e96c2f67f574788b2f6162bd45cd4246069722a12e9f3895357bf87301f67d7c9f815cff0e5b1525e82d98aa916980b44cf22a8caf67f9b17a354bd02b0ce72d145dfc3466a54bdc173628cc0d96d3e2c42d30158aa431466314b69f9f94b8199ece2531509f8ca0205b4fe7e2b3513d454da454c1232c548c0e6eaf)))
(br 71
(k 8 12 0x1c53f1aa4067ea90c12d97b572021cd5aab88cb04c5080ac4d58cd9c8098aa9232bd2da1c3182bc04765497a81cdc5e880aa4bd9fa0605490c79378ec203195496c0b70154a06670bd3684fe02a95a9dece5ec5a97a779bb3c19b194fcb61b4ee0db7b01bdec962f4b657ab95d0c58090118ab5a5929404306fe80dee2a08610c572de0c314ce2b8369dcf77b87cd48885458ab18c844519628dc6690cb6182466f6373dc0e6e9f)
(br 59
(k 8 14 0x18ba88c180d2d33122334c112f352a81d4bd4893139b04e2104488aa371429754dec3445ee6ac117b8aaf66eb398c7b8bd59c829994b22a0378cc5757371ef3f13fab9ef230a1669576082d1f4735ea5ef64b15268868aa56a1ef4b40c54ccd822a4d1152b5091388509a552c1bd9ec548a91d8d51aa3b5e91902ca73678c8331ee02a95ab3c9a87d26a54a852245519878bd458b52a44453d2223069f7b50af496c72024f46383a4db679cca53327a678afacf350305ab36d9e6b399489ac46660ba595f55d3f1a25ee6a07d45c567e6d0ad27c7b8aad455e72c79184a501cfcd4344da2f4d15ac566e31c1f63214f8aa02c1202a1203550cfafcc76e2537b2f7cf0c180e7c3d8c12f5177f9bcd61eb7)
(k 8 12 0x87e1c4b9ee40d3f2069fa5d3e19a9726660e1e12e7bdb90f4acd44584fa5c3b22cfabd5bd3c07d9aaf4d14599e40ccf4b838b444ba7eae21f393651113e2583ec551622b25a9b4452d3e266952669f3d84e70f5b45cd56f7f0b64b69623315818609a48917f9aa07194b9352324b2fe31a2cae17a468ad4ba2c60a061825e8c68b2b8b2dec1996c5e9a28b4ba7c4f8d93441f61f3545adf061a287ded9f370b581815606b51d867115466064b0eef60a9968ec2a65a5b20667b39010f61ef6e16b511ddee6e7b899a5452d82d127e07c96cdc4e4ad9fa5d7a4dc36515262ad4067e976892c2528ad3c6893960a7f5710160cdef627f0527311a58d127280aa59e4fc50c548c93f918a9af4508fad14bce49692f01d58ed6e5f))))
(br 116
(k 0 0 0x0)
(br 104
(br 83
(k 7 10 0x16b150a9989823584b9b49491a9145c1450a224fc6cc5633710cd2f66a12f19063b7c8e2a5051988ce498b943162a334334a6b167e8d18a978c84fe9c9b935a18a2d9e5f1508a9ac534b72fb39334bd8b3f828549b46a8a53d85b9233f25a3413f6a96d1b6726e27cb74313e4bc5b9fb156b01)
(br 53
(k 7 9 0x27cb70c590a731109f6095e0bd9c845add5a72a5e2b231396082da7cf24e62226a2f62b3919e4553533d6ead6c8b715e2c4ee5b9e4264b1568b76686327ca7cfd8a9780c6424a6663ace25cc10978aadcb3abc246b722a6f25d5f7f56827e97aba7c5166a53e7e27cc5a9f3f99ade0305)
(br 59
(k 8 12 0x11123696b522a0cc6aaf6321caa90563f8d53947fa592d6b672022b5018acdc0d533697119cb1c48e7208d45c155a1f4b3845d9c116798296b438acde02b7157bd8e69b834c54919494bdec731a8889cab5133bfc16621233dc3ccdd6a6326e7f16ab73e83489766aa4aba6e7f02eb04e6b750820b4905d9d2325c6ac730bd104f24edee2b37258b11c41069625e6633466a5cb12d6f6a922aa58b5298b521adcf69f)
(k 8 13 0x12320a3156a23256ded9e1f41d98c7115a80b142b6f615b7b40cdecf4b862ad50520a5711990aa64651610556af4c697045af74b4ba7eae40482d2c2a6b5a083e95a8b15b038ca0a9711545c8d6f7f062ad50508096e32cf4390152d6f671154f82dca105be34ae9745c555a1f42dc5796f7959cfa5ee871580cdc4542ddfc608eef6232c109614b3fb0476b505b6085b5ad9d0e48dee1019bb0491cfc2d497808adab4ae92320a9756e1c6ad2fb79f89ca845ea5d823b22282a6e4042d67280b04a0810d5b878ca0b3f4b92d6e5f))))
(br 98
(br 128
(k 8 12 0x23256b3ca8a5ab718c8c9aa26e5f1ad6f5719e4650f5bd345b94e29b3fa792d18c5ee9b3f8c84b67f4f05b98efea6c6642951193598725b115382d519b3a1c4866e9725aa6cfd9ea90306334b2daae1833510c3044b56935486323722a53c21a83192d99e6e096a7f4f4bd5c0f74f4badca6039afebdcd75f371195ee96286636f63dcd5219b99c9089b99e1eb72422f62369c4b5629fd5e9e0e25cc67ce6bde0caf351621c6ff219ba5cd614d969192d5833529687c84bd82987c7b0664657b0f8f7a7a5819ee74d2dcfd4e9f)
(br 130
(k 8 12 0x11955c2d66a2d45296c7b81cdc2669759e6a2320f89697183578194c4a4638a7ca45658319bdc5453e53339a8a5922bd80fa5eaf37819ac2a44b53394a329f9a896982b104b9ad3e5bca43595e5bc66060d69f25a1375092e9f60cc40e69f11b159f85b92c25d5e2454e6b81c671aad0b14f8a7a5c4fa9d8e16f35129a794f53b1e662f42469e2229153b1c60a220e6cd18288d45158ca7e7e09f8aa845a523110ad9894b2b6522448d35452eae9f8cb045b84b91126e4b904beb729d22d981d542b53508907153cf7124b55b0304fab606c19889f15b030a7819574f94f63ac4ab94f638ad4f54ea9948ba97b0317f29e06b716e2e65069f7553b1db30f)
(k 7 11 0x43c87a342f5030c1a78734c54ec7878609221b4fa8412260a7d4311031e5a972d6aa4dca118e5ed542de6e25a975eab45e93d08dbaaf6062f453c0d6e17fa792eb728628241082284b73d1aa65baa9d8f0f8a853c3cad09126ead5794ebd04b98d3f5e9435fd8e1229704bbfc3c2097ca781ade32d9)))
(br 83
(k 7 12 0x2544696aa901ed168d2856e06d2da7c44b956ad50bd86d526cf19a594511305534cf0f65081b6cf054cc58a972d35cfd52233150b2cb67f6111b4d908b172b346689fb3632464b72324beda4aaa41b54a2944f9b52b35828a519aa93952e0b74f9122dc549ecef730da25b3550ce25b9121534b0da968fb353bd3c9aa0a27d9a07d9aa5466a7dab195089a9ec2de7e9aa7c31b956ac1)
(k 8 14 0x1ce7f1958b342934b19aa4cdc9726e578c89bc651e26f7315190a6b4f14b66c64a61b4b9cd41ecda999494dcf70da4687c97bd83b3fd2ceec11194e6420813bb35524b543728771733bcdc4389ad9cef4b28aa939582cf05913e2748d2d4ee254908999ee1e77a7a333560890a66952669ba7daab71aa2328113f8c882cfc1ac758290550a244154227f0535a5d52cd20a1ad1a4dc9bcd429a9b9ee67bd8ff4b5080fe3bbd917430767721e24215e6b37249ad2ec14f8b5058a7ca935a5c456421172187b556e1821dd9aa916ae50a08d2a9508b7468e53b8a0a848d9f9ac4a9353044b46994b3552728ed9ead)))))))
(br 165
(br 53
(br 91
(br 116
(k 0 0 0x0)
(br 110
(br 134
(k 7 10 0x5451129a57ec231cd727e8253425d138558672139b6b048edcd618889c9dca8b3219c41552254f8a8cd457b56737f68ccc414c56089ab5c12d2e468eec1c2842aa423a894290f82b06c21837f4753968ca48293309d9cca457e679b4684a51a204c13be1488dcc9ab46ee584831164eb5d0fb29114a4bb860939b8ddd67dfd444dcc61ae279e4a93b89763cce3ad9)
(k 8 13 0x3667f39087dcea23467b3126a15b359cca45fd3e2fec7346ba19d139c0d56ffa79accc36529548b298e6cddc94d5c1deae12abf9e4c1bbcccb899e366a294d9da21431a3676cce4879a3511b33d2be17ac7bf8d1364a1ce6ef339a8c70b3b467220b399e8b2ce459da375a8b667f1d13511367638ae9692d294dde6b7f1b29ac76662ca6aace56caddfc6cd9e6ad19c89ccf4b3b1c5949bcf63ad99fc441f652595b243c4a63a4f8d99cd9d8e33cd90c767965515b36768831cba4fca4445b365222b282b46641d9c2b483b3d6c688c2aa507796cce46c8a1aa4b1b2c3e6a59d3d088ac67b8d0cfb3b1c4e66a4142a6eb1da88c51398ec15359e8312cdce66b67adb667f19))
(k 8 12 0x2f49f8dc8b04d6ff2123b3f5e8129d3cd6ff0f12f1d63b144753526a8edd67e26ab8b349aa3abd9cb4450831d2f1d04bcfd7a27e8963a0db2063a7e6a8e8b3b54d927e356e33d9cc65a31104fe32d95e88cb04465822b69e9b67e9f08ecfdb2bd0a7a5d8225db2364fa12eb166b1d8a48d3127a6d23ac72468eb64bf819b71bfa7f4e2bcc1abccda3050105214bca59a2348ea422f7215ea5ca16c9293549491ac108d4167e1e48d3b8415062051b3f1b87923516d96b8a484c897b4c144bb351212f1d20a66c3e9ec11314b8da4fdae48cb49519fc163a13c3698c10e97bfb1e1ed9628549825f1a4ab93d36529bf91d35e7f2323a09a973a8dfd3fa715e0f42f27d835799c15a30d)))
(br 103
(br 86
(k 8 12 0x8c89794b04a089729d3f8c8b3c0e52a90a725d77107678e9ca59c4a606c15160ad11456885ea06d9043d9d5ed18e8914b41de06cd26e2440ec33368b28cd2287b3abe32dd3a43655e2348c94246a06423740eb8706d4389133d9d5e2358319689ca27f050a2b166a12f2d1097b0af438cf6726266cfc8b41048cfe0a19b6510f329438f1025c4ee879437b0de6e87750d9e526920a1233f3781a59ac38b2b366f3f4bc7487a355301)
(br 87
(k 7 12 0x1822a59b3f0a759cd58c8bf833cfd4f8708eaf6529fd9e0ad101ab2125ef6b2c66022f6d38608da48a1c305a25499ece23a80dec919bcfc4892e53c0e0ac52fe27e379b84f0d12a67e8186898c34522830fa1c68838b441b63aa99f86d262918199ecedd)
(k 8 13 0x1c4c50c548b5448a342243398f1980872a0a8d68825e066891953d8f0518f0162b0423a1f80895355a2122d108ca8602d52862826aa8632cd6397a0493c8dc97091828d180cfc27f0523b010f93f25b4f2323a65b771b84748d8ca422336787a44cec70cd0ce9123ac182c0d8aa709f88d3bb35427484384a6f76781c15a21678e8394e247c74be46522dd5e819cf2174714b840d04ba895416926950b34e90b3c748ecfe0ad125209119ecf3943e3210f6704540d0482a5269808bf8ef770ce174404d14399d2a21d13678eb758e4fd110691ee7f0558cf31d24a60b0f031e077f27f3708998aa246652a1941a6d9e0a0d5b3903bf891a6c65bb1d14db2834cc418e69b2cb6e66885398e4fc637b04fe9a69bba3a5d11196d963225c1426721c6996b1c9aa864b6233fa7c058aa9)))
(br 79
(br 49
(k 8 11 0x7722c68a3240529203055489a9a475bba5c25d5a25da2af02ea25ba375a253b1c20d52578a92be6e0de418716e87d8e122af22255d3782824a444dd5e233aaa52e53b141bac725d8a20ac5375527485781729891bba5da2bd0ee31cf71e87bb44a73c84f03bab4d24887d1a2660f93307efe092cd2f4eed109157b14828879548ea0a49d0890dfc6683fa70ea34dde52316bfc144366a1d59b770d33799ab52ec1)
(br 161
(k 8 13 0x129bf9299b848ddc94cdd2e7bb742a5bac714d31e020ceb118f012a91a15b4492e492b6819b40b66726ac794b7431dba3a8a72bc56e921b67ead82c04e954b3404928652a96682ef354149246ab44b69a2b4cd94a860274855e3aa0ccd292669490f15e6de6ab43deae9bacf6120294c65bac11019c84b9f47babc6097a913884a53350b044cd574b94ebd46824b046eb1c6ea448284956825cef57609193758ecd05b6e92e7babd52d112986a1e4a606614488b2ebe1e12305122dda8c666e2633f4b4c289fe6d778ccdcce03e33a4407c67489194059a6d2d2c1538a08dd4c63a91dfc68a022071926b0119b0dbfddc4a60a0eaa980929c288d37f0526a9fc0633374b85fc1ad9d53193a4609a30d11996929b4c058ec5)
(br 189
(k 8 14 0x4148893382b440aa915e93735c54a450f829ee2ee9881af6dbbc0e72c1344346fe9bc1417b513889caf51b1199868abc8d223351ca82aa51994b744ea32548b1252af14e909548d1ca3a8d14fe0aa96684a632b10a125c89669056eaa58e2b3352a415a559a944b995a1d450b548e9aa8895632285520b48e98f999d51b4d0d1a29ca8c8dd9aca4549a2565314767e44499a366b0560c044a552225822ea2069aa9252c18c88cb44b99374fe32dd889112fe0554baa622752b20d199da5524d49ac86334d242223774de67298093526a232c12ff519884de3287affa794c0c8c923b488d2caadda6ea4c6233f0d1bf96f539039bcce0ac5)
(br 217
(br 98
(k 7 14 0x13fa090516982a02a93a4596debbacf199add496896ddc4f5528ca5e3a486835723227e90c667a0cd368c148c651a4d4465019fc75212423460333b4d342e22f6e73f17b779b9015c4549d4b4c1454850aa5223756757cdcce059e0a918c905066a15487c00cdb38c67e5328867054899d4e15269082a0632098c16033f0fa458e25a5c6df575dc8c8dd0eb01b9cdd2f11)
(k 8 12 0x139b8b75058eb043763abd18e1ba82ce5821bb393a57a1823070a4069f392acd4075a6a0b3360939484a6c457a3044869a8eaf6a20d19c9d2bd2021e42f6ef3999b066a8d12e509e61ba552bd7a0c196c0533828dd394f30dd8ea22bd06092d6698f3f808d199c17123ccbd2ca75266e526eb394f3458f05a885ce6e970d24359aa123a798a8c757add25a99c166aa91ba5853982848b74cd06e9e562d19e8cd1d46388d066c451d2a944284973b91a62e227560d34548c19a8cd26e2466ac126ac79fc160319))
(k 6 9 0xc5344316437f0a962819d52c53d85bd9aa1608c519a6d034c8542c1bba9c4a5236097af70755482343e4a4754baa5821bb2928b055881274e97232416537f1bb334857ad7)))))
(br 99
(k 8 13 0x673466608c99d0f0f24299a458a0eea7cd4bfa9ec514d9ac66023646b9056eccc989114651221aa160826a8787c65bac5548831336888380d344069ac153b54364e911a9ac140c1469ddb3196b8d920a6d25d8a3667489aa624bb6632d70e93563282b146ca5223a8ca44bb91a596322163ad7a8b75521d2970195359cb5db274c6474825e7ed9305af0553848c14e9099a4622dd50af4336020b9a9ec5809d2979686a98b018788e84a52ecd26a989824baf5aed919a182d53150e182c594c04e98c8539ae972226084458b9b4bd3c3a54e0c1d3c65af3909fa9cd74b862b04c3a5e9e13f66a9ce90c1404b2d4632d79cecc4e49ccfcda35c6bb4438a22c54b89ab5c4769ec560dee0ab1)
(br 87
(k 8 11 0x2b448952464f24c51948d061d427a07053d9bac52326888ca6b014cdbac119a08b8ccd50302b8ce8f54b35ba19a6cc75010828676ed9e3a414b3b7602710a755c6ed9e3a2cedd80aa5a248567169b390588cfc58e0a0cf678ec0d8ab10976c8106a738c144198220cc1ab883306ce263872c52e2731153c65a20836cc648889fc75b2972464f5119fc158a55cf708eb6529308d923a83889ef670b14b84f122629b33fcdcdc245621eea884a67287b398c7bc0c2b8f79187befd2e8b8edfdbabd)
(k 8 13 0x1a28c952045b445bceac16cc646cb143653f62a747b95f818d99f8e54644cd82ddbdaa63a1a2304ee9d21a3a97d4a4364eb1981886a32d99f8182510f8bed945ab51abd232214c55e8829e5a21a30519b5f20282ea48cb6466905688dd4157b7b3b88c9a3051a23748cc157b399f85e9518cb74bd9575ec5447619e1f662a24b0ed5bafc1606b1048b148090145b05aa15a9715213f82aa602cd088aa60a59d1181b149188b40c9a8d98ecfe321b33f82b45620b6548cd45c8c1e68b24203e851ae8b6ccfd1a5f1428c83cc649cc166211d4d5b3190b0a72d76cc167e4e46bc14e9919b46ba3250b04748d9628366ef030d96288d68cfc0fa2cbe4759a2343651a1f0e5bbc0c8286291b05396f69089ec642160a8ca35b33f6ba5d7aa7))))))
(br 69
(br 107
(k 8 13 0x2a5ba0ff2950a7c54a42464da6ca5c5281d286a352ea520abba8620aa13fa7e5211aa5082c65429f0d538952a780b040c16c93b1d8c86cc6486d4c3a86f17d123dc104cad93bc75522a40a2d968886ca582ad46890a863746eddcff294f9291b2208a9066995b28d25a5c4f632364a11525b0fa1c4b8e950aa60aa54a5e3a1a240a5c0e22311dd987db33f4697c948790da8d6c95d4ebd20a6a894a354a20a6eca4304973b8829fd4ad95e86ccf4415aa27a575e86ab34bd2ac64414b625879178a1339c4688d19489716c576ca354ec7105688749a22f43ba3583050e99a92d1530f86b765202baf54f3f0ee0e2ad23aa9c490a2f40ef29c2c34a2dd1053b8bd0c12bc154e7900d428996ee333b8a61dcad20aa72ba35b2b7)
(br 83
(k 7 11 0x242bd46b64c13a45289756890da457e433f5884154ad9142d514d0a1b8a9b3f8cb358e0cd3890f54c15190ad588c752a5c354a9a7a32a160c046686685b4fcfc12329b89318e91d4067e658284f67f1d19a414d52c9d3191d223b3f86c8d1a2342a66239505a1ac44348eb3496bd3cd2e334bd14a368e55897a8d2a542d1)
(k 8 14 0x1350db190ce7f0339fdba335373dc9768ac44f66e07d2e7baf440542143019b894a85373386e8d1376fe9bca42fe1f9bc052ec105e8bd43aae7bdfd376e84bb644bb349b90e1c5374bb055a1aa6edfcf71213dc3887efe9768abc1016a9c468880c146ab669e7f5086cafedd5e8cd3a4284fe38b4562c71a26e882b467a23215ebd44b745792e41497449651d49fc14fad11ba3767aad6c811b19bb88d416ce1b319bfb444d62286a1e2527d4369e23286ce6feddadadc5f08cc05aa11ad1528dd5e833b34e91118ea421ab199cb45623a4364f22b4d92c51ad10689667a26bab0e99a90586ce45ec3e520fb895544c95a516cb756e77)))
(br 37
(br 83
(br 99
(k 8 12 0x68c14689d2b50a1678284ab019ab544c53319f512a8576085be0b330a12ac3ccec51d225cc1629f4273199f8bd4b88ca8446602c567b345e87d608464faa10aa8305eb667e8d3686c9f4750992a57a834bb5c4654f59e1e0da2859e18a6a9b48098a74b3ecb75338a12d474a1f230aa2d8cd33b3cbba7253e1e4ccaa97a88c52f4b510129b053a8693b9193ea85822c241446af632d90d74760ad10b59aa33019fdec43d8a31482748d51d219c82c5489050c15ac04e93e8a934467b159a63)
(br 79
(k 7 10 0x5a99ad1066688bd151ae95b2966c34e50a93181eea296b14c1a68cd314c194c04ad96f9a89fe3d6e13560dbc80cfef64c43349fa46e3af06d246e3a72ca98866c067f7b9b83373f669830129e2d65ac5b38c11822d90196a15af05)
(k 8 13 0x8762a442a85f21aa44480db0d2ab15220aa6d10e8916c06a553691944a463754a0c2458a5ea343146908162ded9e0ea2a71d4097d7a970c12a48e8ca24b456e3152111d6c96788b459e21a72c0488b45aa08625c8760b457ab51632632d6c9821cb69304a696a2d582d50cd2d552cf809d22843dc6e21ad41588d1525bad4866d1821ba443351a3354206a50d9434c456a671314df463041257a630cd58aa4335625ea36f697689dc3544692ebd6c8d53942a56e2349711daa9399ac643891a5861a2167a4d55f8cc157ad96b8589824156ad50283195ab3450b0552cf808cd1b2ad12ebd0b250ad4669222f5067101dc43438988b31d34ad59e25c476beb558aa42c24647ecd19a6bc156216b3d0be35d9ad95ea344c410db30d5a93d23a2f421ad66ad98c93d4dc9eaa331292a8a7b1d82adda33f)))
(br 91
(br 107
(k 8 13 0x82a423452162d44464d18289fc65bb3d165b3a5a0a160c16060dd4fcb44c60b03aba43291426e85ea1adda98af935bb9fcee1421f4c60611d23abdc3b750504288541af4ae23282e1d0e21b772f87c379fb64908a9a1b350969ddba20b875de7f656c9051058c9a2c52065de7ed9a894d020c15b33f13f8cb767a2c428a42770b121c0c37454a0c869f29a05f3ba3482a85820ee0ff674fcd49ac35bb8f0e94490f4658210d9a9dc3fa7dbb7794eac1b2770bbca5b303252dd86868ac4c505750d87e3cee4f833713675fd870d1225838f1a244851625835f81ca60b5b06cc3c30460b661f030c16ea7e1b33)
(br 47
(k 8 12 0x4a44b9654b57ad915a11d4b860c756ad94145c5296c8aaa360a6d81818caba6223b19bbc0d2ed95eb14e923233eb29f92923ad92521de66c13161a16a6cd44c123a279833323a476cea9cb44b91ab297110abbd45658ecfd7add1038290a9091d215211d24745de52c581d8c864cd872222366fa716a4cdbb7725290d9c42846e34ca14291142a90fe3c1538d54666909dc2861a4ccb3e3e0b033398f242798d94445ac36737f0b53767211d6cce6ff871395089aa843e0ed5321b034bddc2d59e11a5ac74491421f94d9d8220a88cf45a9822847d2728e8c52e23b3123b0d2188ea0a7d23b0d20aa10fb667ed1)
(br 59
(k 8 12 0x252cd16ad93a413f908a3378691d1a4a10f27d04cef739909294fc356a33d293a432827cfd6a2893590b6632245311a794d9c98cdc19d5a5127a9ba624de3b3f17115a4fdff4e4c4546e3a79bcce0ad12aa50a1a1946d43c9e3549d21854a0c1562282a858e152344fe10d27aa4ca43519639442a4a163e2468a7cd20d19983051361346530d6691d11d466ef0f12d4a4da3c8c709d6cc36aa2b10f3c90f5093a4f0a24361e8e93e10daab644356a9aca44fcceee0f29f09f05ce43661b0fad8d1679fcfadd)
(br 65
(k 8 13 0xcd25a4d5379fb64e921a4f84c67b776382f6ee3721a5ed4c54a7c8c94227a8cca55206d96ce4b0c35b2c7bf82f5b33f27c4b5425483ea64a9285b2c7a78c717a5461a6385eaa65b29b3b744850331290b6481b3c9ca3b3320a1a53e43a888726e9706e4348661c1957a8287c5963a3f9bb667e2d447511c4ce52123a4744752f379fa42d905eddd3e63c6eddd8e025e72dd5e9054474e9f31efe34ebf911bba7e6f333cb441a2cd818d1244344762457a7f1b23a8cd23a22a44c69710ea21039491199dd43667a1bac7a7d44aa25c466fe1b377a790d12f4f3466643642c71b215bafb667a23b05688cd36633033c88299b111ba0f2c743a8454d7a132dd25d8ed93a65ac5)
(k 8 12 0x23268ddc31d038c9a26edfc2f5ba68cdcbb8a9b746e92f3f9b896ddd6762d94345ba374c4a42d16c92d26259d7f96c64d162d443446e96a9f1bac7bb898b6410e5ecc5b2c509ca86623152ed10c78ca3addbf83cb44dd9bcf412305366062c42858ed99c8b13644f9054358e20ac520ad181dfc4158b67988346fed90a0dfe1a88b16422f4d117b67034b74fa1bb7f1d2435bb4f50b1c689051830d43dba9f0b1aab050976c89f15d48e260b7f62882d9c33dfda30394d6c30431fa782a7c5091d4152ec76289f0fac76e8d91b233425d8ed986881b1f572529a96956d8e4453115a4a53f5b81e9e0ac518e25c4b8cf7715f56d83115a82b6064fe9e0ad12ee06d6093a1f1123ea5d3e07586a8494a0a25e3a7d63b76fe36427e1add0f240c9fa8b466f33)))))
(br 79
(br 107
(k 7 13 0x56cd4375531d19a629ca4c462c05196eac42325091236b0432b15521526556862aa43bab4a34d18226b7725a6edfd623446691962c043155286a6add3f8285824d4e52eed158c06872903fb349aa365240d8a08d1fd83293155a1514a59b1901b4b6dd609c42866d96b14668c1968cd9c9fd63050c1a8862d46324a5ca15ac13461a036a3471a18fec11518c8e26286e9ab393fac60abd)
(br 59
(k 8 11 0x8c9295ab342d6521b55782b046089708297794a5d9ac1a185092ec10fe8c825cd240ca430497348a125cbb0554b3602ad080ab4549054d4feb16692959cf725c478864b98cb3a1a7f6082d4793fac41d91918c6e183333fa457add1ca2b582445373dc99c144b94288ca56a1fcbd079318a8ddd673fad4fa129416cab507f2c87931af5225145ea3419e525352941686a91ba306ce2f46ead6ee7f129b386ecd4b5bb98d9ad1)
(k 8 13 0xcd1678ca9ec104dea2bd0aeb13e8c716a5ecdc05588af431e0a4bb06674f50b749487f5883725c1fd2f110673fa856a4cc9ba5d7ad103e304bd4169e292c14b4306435b339a75ec2494266dfc8ca02868c64069f774b860c648ccc52943ca7ccc6301b632a1b38c11c47da79fd8ec516a19c97608676284bb44fa252551574bb142252e630c1b3a6e7f66ab44a58a3155a508126528289788ad41fc3fcdd2ebd688f716a2a5bac71522eb14d218a14cfea112ed112ebd0971fd4225da2ad13f3444e88996b14923d8969a47b84a66e694bd0c6356aa59a8306766860d0c60c055a2f47b8cec12524a6864a4ae40458ca5ee15d1d33b35ba0d319224376a24edec2a57b6e82a60a6913a4a5837bab95c8c9824b5214480dc3cd22a4cd9b99d8a8f)))
(br 103
(br 59
(k 8 12 0x80b5423a9cc65a23a4d550af425da20d2cd3557750823e3add5e834c049486d80b74544a16e8a16ab458ea906ac6419b19b39fd8e33552404630b3b1d0388967809fc2049980aa4baa6247b464dc3e939ebddc6e26713196e88edbc34a5c1ba4d623394046396f4ec76ee276ce7f0da2e85d0ce3d9d4be23ad5488e50b3c16862237759e631d34aa5a2b50693560258c1b2b58edfc50e02c5cfc4fc9dd3dee6e474819a2549318cb74688a12d553013a6ee20c19aa980a844fe0a4b4689536580ad43f92223aa966854c0481b13195ab76cead)
(k 8 12 0x444e910ed118a38862a1daaa106ac658e2328717a4451981a5c9a9898cb1dba27e971034b98c7f68868d9c970405328715888ddc4c9a3673fb1d8ab51870dd3152240c4649ed15ad9d0e50d37119bbaff034bab45e880d447954a7e18a4850366aa4ce152dd7b880b74405034085ab7553870dd218dd314b6204629baa933d9d0e8f0c568887b14809bb4354812950e6d8b05376060c74f20a34521bda0741151278bd16aa9319052d4dd81c742a4bd6e92110154cb58a0b541552c5206dd20631b46823148290318d6ad10bd568bd54b763b67438dd0ad54ad5ee5f))
(br 99
(k 8 13 0x1c562d10182369fd6a7d0da4057f4b99562c5266033b066b4f388e94063221f1917799d3d8a3042c69e38cd480c643a90e5897ac51586d1aac10b180858c04fa354bd48d3cfea10a6a32dd6a83451962862c65bad55488c94f3f88caa4a136818d3ad94bb1450862c64c48b3c64568754b757a8312e6a9d24645ac040ac6ca45524a542bd6e880ad4a90fe20aa913a919399fc64da4bac5a2771016a8d91d2774f420c609ddb3190c53a632a15e80da4bc65b25843bc741dc969ff57196e9d2bd1196eb555228450a1c50905469c4299f427f19232a11d248e0a8d368e9202cd2f48c91946c152e771423a45b6c28cd5e46202a8c648d608c513a410ecb794cb7aee774b9fc17a2f59ad98c8cd0a16a98a993ce02465351429ccc52382ded62d7)
(k 8 14 0x1ca8195a37505394ee1013baa480b959a20b0362856dec5491b3f20b0313a4659a72a0a7768ac4549422b63a54419b5182a84428fead588b123a86aa490af6c50b1828ad869fea613558acad9123588b112358a3653051428c83072b6f3dd338e83453b393dd334686ec741e5b319182a8c15637b139828dd3467a2731d21a829fc1961aa96cd4cee0546ef1d135bbeae32d91312a2d98e8d92c632dd39454e625ff5611b29adc1606414f71ef7b484569623448cac4ad468751193b95b3554b667ebd))))))
(br 45
(br 83
(br 128
(k 8 13 0xa2995a2b502fa79a2c10c14a9a2c51821a35f5ab5431462cd712334c5908c568b3c53c1798c829c58205aa7a54d162921304688e511ad1afad5aa1ca54b0454b142f905b3b456200f789828bee6a7a32c508ead6ce4d51d4858ad167cfcb88c59493f8283acfc8ca245ab05aa33443cc7430f21f4c6354e3350973a94d53cf2c5528d5b5ed999cd98bc4b58a2a22f3e817cd4c552cfc8c889112cd05148756630c5d588cb34578f18a3154a66eccce19a6ac3c5286954c14528fab517d9c4b5423056a1aa7d0d550b36337767b1c878c101f609d5422eecd11950b041a465b99a24448d8cb169a2d2989694c75f670cdd7dec11b43b3e3cc4b16286f62849e95531a1dde524dc628548c67960d9c67e6e6cece7b1b35ed8e3144671ac4ecc5ae2e6e11dbde2d9b22223ac1222c5a8acbb3b3cfe0a9f)
(br 104
(k 7 11 0x2f5751622357b39232354356333111a33552294cd15a8672364548d94f6333127e8c96ac58ec445e8bdbd99a18e54ce542534a19af3f919433148d2a4beb1ebb8c19a87946953395ac346294a6a8c553cd3cdc5485ecbaa92458b3f4f93119a5d471a89832918215146a87236ccfdae27c35c98e1ede13133cce60ca6cf032a236551a1854cc4d9bacfe3b0511ae5)
(k 8 11 0x10527c7288c9e446d45b220ab12a53e12e5851a32a71123a8a360a4e4389234e5628d8cb667ebd0952f5b215361466064fb042c60a6a891836a36730511aa52c21c48d82838a3632bd6cb1c25e223055d4f84f5421833f8cc45aa35cd5464879aa262bd8cd0c488a79642f17a838ec45b2122d91b37310f6cd3caea071904f7677331e67c0e334d16f81860c667e4666e4a4d91b294d3d19b3d0c548a58182633f29f3354ecd3e364c12633faac460ac5)))
(br 107
(br 79
(k 8 11 0x4a5bb0110520a9168973122d180829b3fb4c040cd34c669a94b7552c50dd1791212980a344a632dd4788092b6102f25ce2d152882c648286c4a5333f86d0aa752e6710f94c2087f68896b16323b50b04669ca4c49ac05196e9e61537719a62dfc629d2729bb43080b35427f948cd19b3510154582710cd5092a7f27e96b160ab10d13892a13d96c1519508689c43299a8907f4fe0a7ba66a1298a920a2a4d13fca486ccd061e4334f2c1079609d28511a465ba74aa51ebd)
(k 8 11 0x34468b147287d8eaf43890539542b10d96885d5b2d127aa9628e531472a0ad15886caa4a10ca08ea247e652fac57b3f1053893d10d82b458a1a31d1baa92857a0e2395423b58c0c233016a882ca57a119233356e9196288917738a0db2bd10f86b55520d1a88c12aed162c341a2c56087f23448eeac56cc1426b29388a6912dd548d11a2bb87c68da58b01528e910e2e9e6232c594c044667255e4705252405298791a4fc1feaf23828bc8294d62c7))
(br 71
(k 8 12 0x15272ac5823944de6a1d129439ef67083b3a6e7bd457a15cf718d9add17a54c20e233fa888cc04328bd8ca0c233019f99ece40487ab89ea671d19b8cc066ec508ca7a550da6eaae570820d99d523147bb758231460d5c066376cea96299cf752862d344096a58b74809e65e84a6026eddef6304dd25a2522f60b16ae570dd9490d486020c72111922486d5cb58a18b4d252a6ebc94ddc31767ab9b99c3191af766a7c728cd548a94658274819c878ea02a927e7b9192a50ebd6e82a6033f094c749fc0552670a899c8cc0552202a9b3a1d8acf)
(br 47
(k 6 9 0xdd2d42d462aa6a37b1052946e844cc52d82aa58a6707f2a5a240c8eaf5ba54d8a2a41fd7a5ab448188ea657add1821db16ce8716af7)
(br 65
(k 8 13 0x9706748b44488688cb1d2a6a14baf48c9ca22280cd5196e98a0c5296ce6718a8726e818c59fa5da2b50ae15c976689baa46895297528c51ecb984b59b29bb821b466e14f4dea22065acd1ba5cf75a8a7a6e5719a975ea7c315423748c9a2cf050aeecfa7833cfecd0556aa1ecf0123a10e2ce8722dd6027993ec55a8570dc6ecb4554a50131413f82a52dd19ac54f9a46e9aa8754b1c2b631b4468bdc365116e92eab9ef530d17ba7efe19aa925c5474eb9b0f3f11117ad94bd4c314f63352e151d3e2d879f83718a97a9b466e4048cb56c519e23ad95e8cf2a40fb191259e63688355a25e94c6c9758a87252272d1678165a2cf1526892123aa96a89096ad167b167e670e9334d16ebdeceaf)
(br 99
(k 8 11 0x9f29479ac413f58b45b2284286233f8091d54c508895ac458b67262414dd262c5a8862d3505808d13741beee43c58c052ec515dfc0daa1365ba2fea11c452ace7f6884f9e6b50a18785ac465a29b6923b119fd9c9aa5228729b48b13667a305553cc5ac76234f0dd2d63a4f943968a5878194b31d27d2f7f62dbc4a97f2033d50828602a52f474ac4e21b280b74202b5b3b444849ecd69ea13f8a1202b51d2414cd68ac6324a494da53d252345214d44fca6d3671294653e06994a961e90dfd8b5b)
(k 7 12 0x4bb4461d2ec5071048af52ec5bf8979bdec404bd62d9c3dd1a6293c2d2c51014a888b15a267b3a6f3f0551c56211abd9986eb0446b449492d262328d9d0d124320b3f629193a494b444c67e11b4d44642c5add9cce0bd50b744b46e1fc37bbb1425a3b629431b8b88c5346530106eddbbdfc608d1448dd0fea4d4460c041a351068a95825e8ccff3350cdd2e044b05ba16a8d68dfdee9f)))))))
(br 91
(br 110
(k 7 9 0xb1266c123a284ee41aa45ce0a2c6322c43bb06229f2e282860cc63a15e591b27d03b9a931a6c442fa6225c9499ed93ec7672d11711a23b9d5056c85aa7c2797b3bce42aec1bdc3c27d411b3779cd6e525dd370d1bfe3c5f2ae3445466e07efec129a7c6c9a257c2725f33dec9f609de670d)
(k 8 12 0x11258c1458b543342865229e33058189d86b643045088367c45aa0b2ca67a2d66b19434446e24348ec0e52816c8d709e35e7f0d26a4d666089466cf119fa7c6c8cd61512444d99e86c912b296a810a16baca2856a6d069eb653bfa7e330382b144c47d8e9354f51d6289a9d529668a119e629293159b19252133bfd35294f825253579f6720fa629d4628facf8ead622151acb144e6d2475395accc6ba72af8c5b894418a9126737509514fe461b2afb340dd06795a9d431542918c7ccc6689f1d1514082fa049e0ea40d6d9b395aca61a4dc9b97c68e3a77060dcefe2620f5a7a6dc42a6e77f9b8bf94c77aba7c19ba79484c6ff331072958d221833119a60ca5ae16135e536766c67a9b5f8ec0c3055d489a74f523b18d91040ccce1bd7dae545758ecfe0ad1))
(br 87
(k 7 13 0x6089f66912dd0f720a436fe9738b4440c66a7d2ec5072b3c22467b3b35ba12e3ead47b92e710653a90552aa5a24349f14a1a321119415aa20ad167cfc465522530568c0ece670a921ad133c54a7e6e9762a0c4059a10154ac58a18b372b8dd7ba3c4760a464a92528eb15a23655511154c743150208d1796733b3d5301052c34e21aa67548809b45a906430a63723a6762b467ea7)
(br 83
(k 8 14 0x8cc0c8ca7c4f93f54c046687919a973887925d521b30517ca890aa506d6bb351ad108d464a56a88d00bd1f3f67aa59a7481b8ce6917c05a672f807e9719cb22d52a3405466286ecc866750d164cf1d3488291d6799cbea968ad45a877b98773a69e1dc529e439606294ee97077a7852d3cda3c8529dd2f35388cd0d127c9514241668be391016692e5a956320d22fa8466a5d52c10aa2143e10a335528329e5348fbbad4829215aecc8619aa12d4ce2cb0519eb4c04808a9c153eb53641a2b5828969b52180d342052e12166b450d368cf54854c144fd5498c0436632534cf5ac7766033ad553190b5294cd33b46bf119f86095211936b04d9aa8d96bc1416b1982d34414aa2f86cd551d2195516b1d1595516b1dd9c4606c5)
(br 103
(k 7 10 0x40e32689ee5f122668e21ca8093c8292267469dc4159a2845f689d205dcbb1980cfc1bb033397d8aa91213f89fb355219c7711e404eea9152e52222625525b6725e33036e880cfc4a8be6725d8a062a86ce3499c970278a8996631d0a127a45527709d2a4ee2a41073927d9cce7b97da2b5)
(k 8 13 0x10d066a661ad10388a68187f1db440ece21c51a7752b0440c13282b3476d1388e5314668fe62b45421bb03394cd032ce59a274cd388cd46b44eeb108c9dc9ba6b0526b296e8dd06d0dcab191fdae284f725c5ed5277097388fed7688dd232829d213320e53356eb3425d0604399d35050a5244ce4746f7b032a9469d9a0d523fb456a0912941854a7f50a5c8f1050ed2e4e4971566a406322842a8d2dd54829a841baa11da5c5095267bd9dc388661bb191d91921895202184a6a13fb5d820a12e8dd284d2a906d1559ab50a69544154d669a5528319c26e55548334caa9218a91b8cdca494a0b572537f29a5c464533f89d25c349694f6527f529011bb292af0558b5d8a9f)))))))))
(br 173
(br 45
(br 107
(k 8 12 0xbd1a2b10b132954295a2c117a8b1ba182a52c60a43c3057add99c0c3458a374235a3055881ac8958c5446c442c58a46c157b3f12f12f6cc3d7a43c43d8f1292539fb3e6e0b438181a2716086c9c415116cbdb28d5e8b1494349b33562c167ea70d160815333a88759fb144a512c12226291a9e888cf494a26fa3a511b9af5ba1294d6ce81e6c0613891abd8acbc3457a2e67122a8d6088aa449a912c162cfe0a32f7f07f8addc17b778adec0d120d8b0d908bd2c4449a2c18ad5e469f1ba4961e0a18aa02dd0c5988bda72d99ac167e45414aa9809019f850af62add1391b3151566a365390b14f5b31546c148a8dda8882a1ad9468dd435530f978cfaae9ac144698a30460aa61b0f054c3c62d5e1b2126a14ad9ba862b46a2544c1a24d160c5646c7)
(br 83
(k 7 11 0x20a4f67ea9123355422f71514f0c13487f2f33152cd8c4e5ee73f82a7c17a63a0db231d3340cb9a7a4d6333f82d548c860c172e36494c1606264253758ab640a93672f239ea9f0d25298c158f0f1820db3f6284f5530506286097460b35539782ccc82869e0b7b62c553e2340f70d46ad5230d7a633d888bd6cc6672d1)
(br 99
(k 8 12 0xcd19ab520a8cb04e90a15e8c114f3fc056add0cd5088729423339b3a841622f809e67d3f882ac4e2d110f21f6920226252da53f3f21e80a0b53b38dd1830514d8aa5290c04f31294954b0fa783666a4664301058c0ea226240e526960a7c1e57a404c128298a52d952c3efec50629018c93968d9c469a28cdfc3a51a27d8b4f20a6eaf5423a42360a25c25ce3158cb44253018c94f879154fe0ac5589414650f0f22848933833eee671b894b14ab4f0676e93f504b1809e62336753e1e870a16e83767f016889fc150143d8a69549ac374e950866b74a122a46672d13a41bb3f2a850b34fe19a4527d8b015a8d506b62887a15ba6a9a4252aeade49529c3c3d393c903a8b355283)
(br 87
(k 7 12 0xd113e22c91a7efedd23c358d115d62c644a83a9c5a233cca47814a7168b3d06dd9f99c3148f01a4d59ab167e838c827eb1809e6c55a95718a8cd9c17b61e6abd3463220c8f54ce461d1e22a80a339b119cda3c449a20d580f0e3283b3cfdba87035b742f5ba839f8688ed53041ccdba0dc6b1a283aba7efe97)
(k 8 12 0x3141ba6b548a1608a93456b3f048d4cd55e8bd3154a23281b74c523280b456a1a26297c4fe028f5486e98a89152d12322f4376028f54883554b293188c058b3fb3a1c2d468b06824050f20ea616a8cce42a96add153bfa9ec581890c04808a915339358d12f4b541e5e7e97060a25ba688e936691b4458b169e484375533312160c8efe094d453fa7aa42a5ba66af50630408d449a582dd10a08751111b9cfd5220a8946582c5478a1b143043ecd18a1bac1121d4b1512315351533f8ca3c74860e6da227ed14649fe6d0f6294cce0711fdbaa101c6a2333f8813346ec5142688d15e8a8b358a831a21559719d8a6b038a85ba16271688284661dd441999ca8982668dd8a17add34419cc11a9a2154c1cbb142f5a246505154c1628ecd63145e862b346f5141dfd2e9f)))))
(br 69
(br 110
(k 8 15 0xc72dc4f4b1aeb1557d0f5bebc6391a4556e2de6210e979a82f486ca67255e2a9718f0fa18af1b2868ad1b50f15ad98aade477f2525ea4621ec12f52e1fc50af58e0a24f8d9ce9f4949b280c356f4f10f5b83442b5b33591adf5e2ee0335b8bd63ce4576ae40eef15e1a5d5f18f0f13e4341b4d99aa1a27c569b456b65a3155bc8efe31d5f43c2debf3fb39ac2857a54c22aad368ad4c5b33f1555686cc548addcaed5e7323262a998e4e53186c3d6e7722a40ebe18f3187925a9832e7798b64304bd98a5e7ed7)
(k 8 12 0x12950a0acd16e17f46ade4217546ade1ed911a25d824159a15758a5c4bb0425d9a0e30f60b1d43011822f426ad95e86cc0c92cfd6f5f17a60a5e0a1dc46adc25f055b82de5f0d0894f65f055eb643062a80b561ed712986a2a27eb715a808cc639bc334bd115588b15eab5b2115214a21aceacd80a5e32202c7048dc4d79f8b8a02495356bcfc1e62a31aad1b30124a9ab5e7e335bd7c1c4b78a84662aad25f0111ad79fa5e0a21b7f17b392ae4f8b1638abac70515a4fa5ce22af711a7568d7631224f9e42b46c9aefe975bc5646d1))
(br 53
(br 145
(k 8 11 0x19e7706d1456e95efe45474c845bc3eee129bb8c5b79d32121b0fcb846a3329242c5086dfd2e3bd0c304663442ac84455a2332b9772efab1a39710d9098a30457b462b7f27adeae43c878cfd26aeb72929a8e9062a5d830d87e5ec69f27233dba0b71b3356ece60a2dcbf9ae970ad5b93c5496e7703bab4a767951112c11ba506fe4f1436c9dd6f0f8683bac4a71a22a86bd84d16086e8d9569a37f2789d0d7b09a2c13badc0f225af49a83ba457addbb8c15dc315838f2421dcbfb15a3ababa7e2b7b)
(br 135
(k 8 13 0x5165262c042629f62c14273015b8cd939bdc053f2109d548809529f62859e4acf02d62a5e948538774be5e669f6084eccc274e6306667732e3a4e69f0c5a88a125d823574f0d96281f5b2608bdbb97278cd0b4305aa5929a253511834d99b74ef7b5bc341528cab59a37582263431af3362c0c909d221aa6d0443565526820d590d06ef252ca58e7a58c59549588af361515b9cca4deeef296294129c82aa453c94dfe0a31602b11012830d044b16839bbf84e93c4358a671df1eb71414a58a1ab4d4a61b970b16296e1ab4d0a8b756f2986858b1494aa46a886dfd8a6eade03779986e9dc30712526a22b0d516edd3b8b16bddc608d52a2c5588314dd8cebcc294d8ceaef7679790158480cf429add8c853582d586e5c1b38586a020d597b1433daadd8cd9e86c7)
(br 110
(br 153
(k 8 12 0x12518b1158952bd20686aaeaf2e65cc77ab81f6b8a08a0d0f677f2f6545350eb4110da0d0eff7717a2f4660eef6d71a24a4bd608579d4bd888bd0a934b046d0535e8891dd829182e5d2e9f0170d21fbf818b0db4ca4bf897cbc1441b5552284a95eb1c1116be5e7e304792a498a226d4f85049adde037b20a19e02cbcfebe03c8ced1bfb1c889976bcfd064fc1b4a62f51125a7c14c299130d608414bd2b8cc17688cd222bd3699b08c2b101df935507360969f4172e172725044ed974e1413ac06ee3763dfd2eb7)
(br 159
(k 8 13 0xb8af6b3e160a2dcb3e162b411672dda216f655ce022c4bdac6b76c88197b4e5b22229f0974fd8d8b97021cc2b741af62e339d58911635ed5ed988d9e3335054d95416786897aaf5886297a83062b5f2ed3a5e0655c48a8b5f18a464ee315ae97398a0d5c59c675f05eb1d3e6f27213f192a4ee1d458d45ae97bdcc48a8c557c2258a8ad058219f0516f1568858dc4b498759d225cd8f3516e11a9f628af58881aa59f418c8d71826d15e5e85ea7d629188c9455d3e35c6be5d6e59c9f17ac7378c7152b7115b3d8d06272b718a2f4e69f1825e98e771735e8c50731b882ac456bdcbb5d2f2f)
(k 7 12 0xbd48929aba7c0ea41adc3053ebdbfb1c16f6341abf6710e63843abc13ece4f91963d8d062529f232c70bd488bd368a90b1ddc6eb72f58f7f4bce431eee5dc4d53951632ab939bbdfd2e0a98cb1c8304d6ff19bba5f5e5dd25afc0c2a58e18f634187727cc74b85e96ec712e732ce4fd8cb98c717ad74bdee2b2f)))
(br 130
(br 75
(k 8 12 0x305a29cadcd70bd9c8d7af9dc608d7668d71a3578a8335fc628c1688d158d5c15329091a8c449ab058a152790468b71a19b119ab05a39799a7c316e22fec54066a3657b55e5e35d4f9c94f1b29e84f80fa7ca7294069ec51015b862a92abe5d3ed199b1c53cb10ad46af5a257d571a7bfabf3315fa8a661ec576337f9ad3d8b03099b34ad808669827117a8d6b8ad0ad589c4538c1568d758a342669f668cd33d5aa915a4cec619b25111cd99bd3cce9e266311a75a462ad25e093a799c04beb76884f9251ecb20ad5bb44bd048e5e329f16e3466891538bd345ae24b4f35d3eb12621a36592a5ec70d5addb204fa472f194c60609f66c6448aa4d988cd58b3f)
(k 8 13 0x11997a7c18f80adcee344bfadd9708d688689dd6f574fccc0dd5a4cc9f538c199f0e19a1dc7368a7eae07939cc42c6d95bcbdaf3f15a0ad33d9e7e0913389139a673f538346033302c9526699da236567809696bcfd6e08d56cfc40d42871551a246ab4549a2b19fa9c3f5f024513971dcd70f93f21d9e2c45895218a4eac62a5133d8e6f0a7b1e2a2b44d51a3465ebd030a366a3364a97ade7e2b44fc5433d5a31d7a1528a98a4d5b2370be364c525ed1b399d6f3fb183472f254fc29ecf432ae3167e4942f4c553cff4fc357e0609f62b2ea70b997ccd8d93454e15242e6c672fe9c0851e6c6d11be5e7eb70d128832b14d136b1e6683))
(k 8 15 0x31cd90c76a8ad3556ed103169a9f4e5a31125227e976784bab44ce529f6288aa42c56a8afb04355823558ea90ad678c14fb1439a7256adda30d0b731daa4cd9a14c9aa7f4f13ead62c04e909f8a8c714e20d8ebd13f5e98eb76c8c113e792068303356ec59f8bd09ab36e2c54f8aba8b3d9cc44948bd6284292abd13f5eb167a171bd80eacd41adc4a95ebdb1cfc3a8835ece66a2ceaf15ab112e41ade2ad96884fb0463b544f9622c58ecd139a6929a29216a8c72ceaf09fd8d064bade2ad113e12eb7689aa4a59aad1a212e63dee6a111b3cd67e31d7b4fe42c5809d319)))))
(br 91
(br 104
(k 8 14 0x3753f0dd99d3480b3c69cbe3b8a7122774f828450e6f2f632e2122219df2e9f21a21a316c65fcbc04d79fc144cc9090d999de02415ae2663ba84999333bc043f5f0694a43e8dd3e5ecdda9a5c55d3e334751af059f86c8eaa6c6497c543a99e062cd72ed38d9b89d63267573062e6f2f1149488aaf2f82cfec600bf75cde9c69c5098b9bb1a039782cfc4a56a2730d4a41e4d2376ea0a9f998d52c6b5273191ae58c6be5c2458b9b92859216670581a0c15f570a1ab9cc5de2b634f82f8fa4893e20aa16bc56f723)
(k 8 13 0x2d409182882ccebf353bb040ccce485023049d4a899c150f20d3ed509f436464361e21a4fc8c65cee4bee6365073f82b5c6b84fe7b051063654f1981933097a629ac16033f1226b91980c84135c6a0e3303408d50c16bc1416a82dcca61073f107638cc052a5349fc1482c8c29e518088c87c1246f4f82a5c834fb141de66549111cd635ec4a6cb1512e2a507334f89f1cc4f8e70f087d3c65e1e4f29939157366730f3bdecafa1ec7866c042852e87b04111baaa237a7a0d3e0513eb04a89820f53acd3bcce1add))
(br 87
(k 5 9 0x1a26e93f8c99c27d8a00fa7ccac51294f9c5a218a2239768a7d0341a5c688d18c88cb4606a7)
(br 83
(k 7 10 0x9f046b5e0a27e32d109ca84e910d9c9e68d0d22faa5a2b50669e466a5c40e0b353880dab53999a38b46323a552c120a2321a2cd4672f63418d11b3056b88c836b5e0a83819192d5052432305488caa4da431b8551a2111669a552430fa0d3ec5)
(k 8 13 0x40c3360a91b440ec9a8767752b04374c5818818710d9469de7f0568ac45dcee1dd2e1427725cc55480cea9689350de87aa5ba0a968cfece770d13e8c55081fc0d0602ea0552dd0d246b44ee975ab3c3742c4e2d12322679794b142663fb05ba1c4829058c890e5e521f094b7494c06ee53440643290b281c172e7f62d3c03ea96885094a08655548a9bf87d8a834b8cd05d4d6f6c10a91299aac59a0754bcd425e0a1430534aa582dd19a588e20cd3aa5c58d0620c66a5e66b52c552d13b8dd1fcd112e3f9230d1508553ba5e6ac1123415a20ec6090d4a4a41be5e81a7f0558b15ae9f)))))))
(br 69
(br 189
(br 91
(k 8 13 0x4dc8e91d1eea2d19fb640598691d9fcdd0f4490f3dc044fcca84a9dcd7d5cdc8e8ad3e87735c8da31504755168b644766f019f85866ed70a71dc42b5e6e2448ed2646d18a8414d580844af5b2d73a61e791259f880cfc365af159b80a2ad6cc546bb061e0a2d93a4435056cb46468d046833a1acd44822a614faf4fb3768882962cd22a1b46c9f66ed156880b3455d438a92910e6182b44d697155a985708d94e0e9e358d94051d044c161a0fa6568ca66e06b32a0ad926e74ca646404808609dcd725c82b2ebc905262bdb2cde3a0ef1d0d63b99e46d99f83e98e5eca501272416ba415536384e9f44e63a89868ad9ab661e13244ce5290fe2b4dad113558836cdc919ac404a2569dda36507f12986c3c3a92ec760a025fcbf9ac15b899b8ad919dda357014523689dd3205e9f4963394d2e585310d6d156b662add)
(br 99
(k 7 11 0x87b5c27f2f2f323828dd43e521fc6ac660224646a943588d3661e43e46d58aa844e422543150fe3bb65ba12f1922282a946e9b206f43daaa18cc55aebd04be7f19669d227f05082cfcd614477378429ac669dd2f191151c48d3bc8da2b11352360a53c6a8d95ecfe32294456a640539a7a7f0527e6697b194b838c54e99184be0a4bd7ad91356c882a85ab013a61ea7)
(br 94
(k 8 13 0xdd60905465a3150c15688e89b9bb1d9a8b2c7632ad3182325135ab51a093192248c931486caad54b646e8dd948ad21c56a5db27b89bb644652ed106d9488725db210e17b667e7bb74d6af00c2333fa848aa52dd9b8dd07d2e7b84560a971294566e22b374b9eedd358415194b9191bac11494660ad19bc55ae9f054a5db21831521a4c51587838a25618288ea5c4093fa8915b2a3632d96b9151351c62b23046b5db24d46b9c62b0520a2b44b93f46b5db319689d2a7)
(k 8 12 0x1c408a9f5427f2bcdc971ac25ce221c9735abc6c8428199cd5a9738952203051d2a49b2a546a9c8a9b225d4e35c232a18a8a780cdc3462a7bc8c54a4236a5d3e1ba5501d8cf37509fc26add2a9526b115829372520db3f82d244fe0b6580a9d6248c46cdcf70ad2ba5cbf854b766e7b8d111254ab52e6b0b1cdd3f80868ce5631f880ac45ea757b340ef0111ad9529231ba46cdc8726e971ba27edd9b90e4b9ad5e21ea7a942c4a5a48712b4a56ca5c354e254a854e2469b937338d14b868b74d653ca4285aa0568e297abc15a215c4b91a68d5dbb15149539491426b14227ea13595c50b5ca4a9e6e4654f0490fe5c1243e07f073729e15ead9b9acd74bc053ec1))))
(br 75
(k 8 13 0x35abc549051d2a546a9c4f8829ac4760a80a9d6215a1f1a256cdc589ac58a9d5ecd2528082b458cfe0a8ac06ae2072910d968a59fc046bd5cb6344e925a4b44f9af579bc06421ac38a9c1a28d52b5db2c122a7491a456320d1569ac1d84687ca69f1052badd9488cb462ad7ab8e9908ad17f4bd5a6b1e62a55aa70815383063aad8c87529552074926721ae1a5f0289acfa2b066a9c3e4b46b5db2bd10d6e86ece52505ed0db21f7071568815b15689b42f5ba4e44767f050fb156883ec555ad99b94311568d74abc3413f435b2896e81db355b3735adc3756e0630b2879cb46861a35d25b0d35820a46c74f358b44dd3b8454d98caf5ae20ad90e93451b51246404e996d0d4ec7)
(br 145
(k 7 11 0x13f48add1ad93a48a93d2c616f438eb6438a3227f5f0d7631e56f15828c72a5423dc9fadc415b2c708ec167ea746b444fe6e3dd371ee4fe6e6b5781ac7768c543b9fc9ca7ebf833cfc86dfcd613968d8ccc91930cfceed95b89cd8c5e8d95bcfd8edd)
(br 155
(k 8 11 0x224cd1620a19fc0496ac681ca582530c62b4a13f8ad4686eaf427f5782b04d6572521a26eca57a29431c14465430160b5c305ba376322b51a13f8c9034fd52dd35abc455b216301668c117a8d182910d15886bc54215af3f5e85705a7160b660a344c122a90af542a71a2454455a38d369034c5151aa2ccfd22344d7455b23a43667ad711d9f86bd5c6263ad98ab442c477688a92029f6bc64f23053f1af1506ccfc9f9dda21f4ad6bc64568d9305af2d4683061a43673291621dda3150d1299293ba5a58c86d5e2a7f032d9557868d12530d8a90d3442261a0ef15689445455355e1a68996721056897a5304b3e8d277035a24aed79fb65bab7)
(k 7 11 0xd10bd2b30546cfc4b54235c8a8a9153b39fb460a6ed44162c79fc642c58e2f90d18f536b80518cb45626bb1f0e6f10e7b86ea1cd622abd0a9608bd96a84a19539689125ad90d75e96e7f05538d90d996b744a6ae2f41dcd75ea1b57968c181d0c20286cb51a344689dc334d1489b2a711a634858eb5e0a12d4c4eed96ecfd6f5f)))))
(br 91
(br 104
(k 8 13 0x19eb509fa699edd08d4893e476a216118a9fcbcbe020bf7f1712a39b548a8ac79b9f95d27e5f970489dd53a799c145084f1de0a0eecf266dd1591733bdfe67058e9334a429a9fdce670507799b76020af27ccc183336e8fa20aa1489dc5a88ec14e6a70fd7c1f4b987d3e20267d06a613f27c7d82d3cd69722a1ab311ab39868176627533c94a7229a67cce3b112baa6973446be949295dc948a73c966730d23a4a5024e428d7d292e6cfaec056a1f4cd2d52e4a4cf454d193f33050b047609499e668e93d6a5f0c24e4288d33333939369ddba4a4152a4c063b3f1ae55d652c25ade5120919fb3e9214e67306531505793c13ebea4cfcbfa7ca617f69cce4f06754a933f2f8b51f4cd0b2913bcce0b3703ac753f86835e92d904fe5e3a19ab1365af5182855d12a4c145a86a96a6750a9e2b23)
(k 8 15 0x3043cd7c3349fa3552d90b3cfe0a1dc1faf866dce6eb50cd5a8cd4fc3c22420b372925266f4f12a5a89182dce6a776083ea7c9f92a244ef0d086b3e6f216aa84118fe4fa1e4059a142c1405aa54c86c8db2d716a19b0558890a05b20d79f86c94642812929f0338697f4f809582c06ce6bc349f9f8809b2b548e4253b989b9019f8b527f3790a045ce029ba544fe0a0cea79b88294d2e9fa78164b182cdc2561b2344b14298298eeaf86987c06b29c90128552142329ac304b2534a7ca4d2531dd3e182b9cdc153374a9042d4c19ba2450887aa5126b0fa5083ec0487a850213b013052a531522a454956a25785a6530f455823b0693384cc6933a856a4055120294b0552137669ae6b2524cdb3554e9de1add))
(br 87
(k 7 11 0x25d3e728e544b7433d6a2b92e25c3ddba4b9f452a6b0d38b44266d12a70327d2ec50e28c867aa51225c3ddbaa91ee4b9c5a22061bc7954c6415281ac66e571059f84cccb05206dd9b99c9984f901b9aa4548cb8cd3f199ba5d8a6b080aa5ba04059aa99bb74ae7ba3c9b862c04236c2405030d232314cd2320bcd399e0acf80aa4868cf43419d2558c163a314b521a5496933d8b050594759f1980b467ea7)
(br 83
(k 8 12 0x27c4f90554c046687919a973889f8f30525d52202cd3946b903a881b59a247616cb5e7f0546b440ea33c5a58aa59a235196a9d227e6133c21a2cc74d216c4dd3f33c74bea909b8b686ccc33ccf1d2f85cd03169654a8d68ad44b80fc14b525ca6364973b895284688d1818a53ba5c2960a206a54b8cd434369dd433538880b344053e13e4ac067e818e47489f809563210580b344359a970d5868d266a8552c11212421cc3299ed2a9dcd6a5a41b69a1f08cc0505b994d9b99d422a653f0e4b8d79bc1606364689af0d0a906da9a85554f8a9364464d9c69645256992ac63a08d8a9b4d96bc14b993366a1a16297979330b29ac1433ee7190a9b99735269e25da259d695ce3337a6c067ec5)
(br 103
(k 7 11 0x13519b1980a5448b442f99cf71a229a5c3453a66886c04e257d0f4dd1a7719a748395425f6883b10147cfc9f99c2467e9762aa429f0d334fe20acd548d9207190be26e5f4a8f7479fc7b8f7478bbd4c1b37786ccc0dcab373baa5ba11a7d04f8e8ce7b97c0b2973e89f89759cce729a46e89e91549dda24653f0d14849e5f19c80a5d8ab5)
(k 8 13 0x40c6c8670ed9ad101f83f298389fc76d110f3666a1d9dd4ac1151819ca3959a40d8a1ac4e9533f98aa101f94e7e4744ca0acd1d9c44e84546e9d388545b305469dda2b11194140ef339aca5ba2031906d16e323fc15ae4545b3cc06e9d4b9c46b9fc13a52a5ceea9688dd1d2097298ef356eb343f84bccc948672cc74eed15a8688dd334a6a10d18e8d14e8b16e9c40ea668d73694d420b53bb74aa25282b743452ea514a1a436b5c34922369ddbaa138cd42eb058a89aa7f05809033465319097688669d4dd1ba20a5d66a84ee0691bb751ea9608b5044c451981b743742591903f4148a866e6706f0ea915489491982a45624cd570a24a5ba20607e7f9782d3ca6971055883746ea160b5d8a9f)))))))))))
(br 121
(k 0 0 0x0)
(br 125
(br 69
(br 83
(br 144
(k 7 12 0x224cd0ad9695f52e1b29056dd57a14a608ad5edd65a2920caad9fdd61ad902b5b261d3f52e230d64830f5367c86ad0b2d7d5306517ddeea12b53c6a96c929aba953bb8a99aa96d75e84ac44bbc949295b8d0d956911495937155454f0e2b4b19fce59b3d)
(k 8 12 0x2de32a7b050fe366b6528d52e4cd97cd45b9aa4a582304b61aa66cd4a9a9654ece19a80e1d6f59e5f0d3f860c348c8a548ec612f713052f10719569352a70d01954b3da9c45aebd6ccb44b44d686d95ea0225b53354b93242d92d304609dd6f56e5f2909598972165a1a5f315e9294bd82d986c3c6aa1a0c1529ab692d82fb24c148827a2733d91b260aa91614b4a9cf5ae0cb5f095c6b242bf3daaa6ad78caf4608b980831aa6bd6b83296554daebd1754ab266227aad0692567ac99189ed545689ed5716570bd9e8ad4f46627ac933dd420ac9b0a7b4997c35b33f))
(k 7 12 0x2026cae44e84b243836caf45e82b5b2bd09faf5b2b9319ac5e860a1aad0a5c85aebd096c657a2f4215832d86a765209ac850568a5d623244b61a6aae6029f0ee21a656b882d45621a25692d0a5d452d86c3c536cb215ea245e9494b61a9d948d10d59a8a6b35a33907f6bcb42aed12a6d7869396ac3e02b7))
(br 65
(br 79
(k 8 12 0x4345461b2117b2d1355a97a2f42d5a311436520d54d5a31117b0d99a745a85acb5335c92127a16d4a16d13335e85acb48683daa4b5ba835e62a92d65a4eccdaa21b3316b2164a9c8696a4b50d5c83d94ab56a85b89d13a9713d8d93aa55ac45a221b3364c045e8bda8897222111adc6cf64cd2f355a8bd214214890b6972ad449e97a12f3542c6e422142c7350761b4462dddcd6970d7173933f819c453aa510f8c84ce9f1129e9494fa4c04a58971ee53199a86aecf4b0429fd19b2d3c1fe9f3390d365ac5)
(br 83
(k 8 11 0x1210668b66512166cf4f6a906bc45b287896cf642bd2662765a21a31f5596d2e421239689719331a5890b24b75324606e653d8b744e3d5227523091d55253ca244f5773c8792da943346bc45b2878bbd2e42975e98c4b56a6484bb3449642c9548529523acb45d642c915233726334fe54c9be4e426de1e33666b78681124bc36e28cb64465b30f2ee9b8732ef6f0b64b4e6d9a9c8412d122357126269dbccd7a77)
(k 8 14 0x26f5317a2d59e2e456db2bd0f609b145a8c50d1628fd4a7f02d95a0569047f635ccb61a2d4a58d12dae46ca5aad90b3ea69714a12a4cd3424666444fea56294f25b6311168c6ca78a6d3c68d5cbe06f4f1a25fbbcce0221a68a94888f295678295530117a2f65a56e42c5242cf152a6894aa49492d5a602a511b2365f628d180d34fe25aa513590a559e63b38ad04895c3e21af413254b5e6a3346bcb4669af3386854a249ca66149b487b5dc3d90f1f33b1866d2636a568c044a84cc365a10b0d5084d56b331ab58dab390a586c85a2cf3b8689af354b496c344f47f8d8a68471bc19112f6b7211359ca5a336c6346370104ccb61a12a8516542a5b4b90b3ea6b7)))
(br 79
(br 98
(k 8 12 0x4152929a2745089eb5e22b5adcd4828bba36b508580865d77b9d46229d9a88890a9d0b75cc5bd3e22c186ccc2660cb3353d453a4348ccec99c458229a9ea848ccec2ef33232a79ac456b3f0fe29f77998509fc9d528b390129f63cb9fcb9a32a72922dca614982a5c274a6b7a7cce9a2d216d6a35dbc398b6203195aa9c1a46096ee28899753e03339f8609fc6093753c9bd8cfe4f54e1ae1794e7327e5bb7da4172411ad2e1429727485b4a7e5cd4f60cce1b2d29a3061a1323fb0429f1e53ce2b59694d0db3d14e60c349bcec4dc2ef6d4b94e664dcb7b5cfe1ae9b9fd4f2d2d86d25a650c9999f42256d96ac4ad94f1924352d44dfe66b72e68ca9d0b21)
(k 7 10 0xdc2d65280a6e7f04ea261a26b015aae4538274a75acfe0a86b2412d92a0a2c27713a4aa261aa7998a48f21a4854ec3652c12720ef77888cbaef1180899adc444fab516ab182829666b786b445256e5a8b127e4d460cfe2205b44b061aa7998b71335bce40b7adcce6a0d7ad9b5339fad602d5))
(br 83
(k 8 12 0x92a5ab51196bb143665a90921364c96093f1fc6098a85c78c7b06c20fe4e975120c999a7499a52a49b22249d64b04ef0d10f4cd6e13b194cd8a4f57535d0f232c527a364ef335a90f26644498b6582890c599cf61a19e4ec64cce4ab50446de8960c34325335a93b4449c9933360b3432632c590a543ba7a13f9eb3642334d91b22db2e7713f67cf60a3342cea9cb58218d12292c13bc361e16acf27e1633f998b596b3602194366673f12f9fc049f8674ac848889fccc4a899d4446cf4b32166c94a589e9de663343349d219dc3653b3d9fc14908828be7e0d921cfca9869364c612a6913fb2b64878f296a9a7e5b3284bd316ca421654e91a65256664311a593bc3592a9)
(k 8 13 0x64aa46489c992b99fa1c4fd6a21a90d4c404b73f5ccdc3456a5c85dd6aa13b85aaa4d115268c1487c345cc86a61a2910689b56b391722a4d15ac067e2377761c255b258868b156a345733f18a2e61a10ac568dbc3167e34477589ac3456a0ca9518a5cc344156262b46a67f6ba5c232471dec66b901879014f4c798c77998b140446542cf9c84e5aa0bbc14eecf9aa855235c3252ac59095719f212025cc3c4e8fe4dd9e18b2118b2d21e4c87ab74b0c93153a0a72d508c90d242b146484053b7f62e3cc63bcce1a54c854c462a034d03bc872611180ce6c609e9fe03118de5c2a60262880c6cee2c701484406224a6931bb39010d788a031ba9d6c4656a868d59c8c543642355050b54a92f1122282a8636cf08791d2a284a61344052e6914d80a14808cf5494b8f319053344066ab53bccda2b7)))))
(br 69
(br 83
(br 104
(br 91
(k 7 12 0xcd0cd42821652838ab642f45ea144c57a798a8a9e1c2a75bc38cc4c5155e9e452a361b0f12102890fa190d5b1586b2427691b38474ca64ca423a6532653670910fe48dde526727a1949d94c67091364677794b5e96122a5dc4c90c622b679d8948fe7ba5b5e6e2949b98bb391da598c9786351d94dde976b41894a6f4b28635cc3cc67630aa1a94546638797dacc3d6e1f05)
(k 8 12 0x46d444350f06cd4c6ca5d830531d0c3686bd652e12f5916f5661b0f10fb784191d46daed9acc16a22970d06386c3c2262a5150fa881868a6d1fe5208d94b5db305a188acf48a9654767a46b6420cd746a3b118caf445472a866e21e1e4e4cd14566a3a12ead8ab66326346c879a59453652f1d057a18a510a5723a59d1a7ba8c3e0ab1098c35ee08d5489b8630ceef39a1c3505396522d24385ec3d3731ab4ddc4dd0fc690ca294187964c7434662ac9))
(br 107
(k 8 15 0x14317a4891d87add190b7568ad464c2286adb4c544a56e15ac91379dc642dd92296b49b49160ca60acd088cb57ae51056082770fa1c557250d190714690d22b0f43ab44c5458e86512f8986aa59211a9ac149dc642333f82d2c8695a4c67a4c54b4ee330f20a5491a52d832ca4551b3b27687931a5dae32570aacfc5b8c8c92366e45531878a1cdca1cfd2e25ca1c3c8625c9b8b6ee20a8ce1d37b08a9c14b7aa73b4ae6a635e850e971d4548aa349496b5ea0c8e93f26f4526ea59961a2765e95a438ab244187b4ec4667653233770573e91920cfe9652c8ccee6f0516b2d6bd4ee2a82821a0a416d73b54f0e415159bc3d6ed9)
(k 7 11 0x18d0f5eb6443db2c10a9cdc4486690e2b895b80c252ed26336ca42f48798a52d9a1b249497a056a26534364818d8a98e86c97280c6a50c626a6341af52f3711a4c57a2f453edf351535e87d2765ed0cf22728689d1ab78ac3c8a99a0a246c548ab35625ac589318eab425e9647515b58aad2cb2cd4c6835ec65b2b9)))
(br 91
(br 107
(k 8 11 0x4140c13bb260a14a3355564c34295a2306570f64fd6d930544ca468822415d128352b4427d1221e850da8790d3ac98284eb243253a5709d64a1f5b09f8c8a5879a27f6ac543c8892b59213f8ca0a832d695d7c2631db5a570f1374ed825283053a7d2248e4ad0f3be0cae2b49d0d114b8ea254b0512952a62234b5a76a58ac3cfe262bd2972914b150274662f2624386b244683eca53a04697652d152c16b6d9)
(br 104
(k 8 12 0x98ca60b670d9a5c3c46cdc3661a25c8a9b2631935321e7fc5e5c446f28690f3f905097bc8fe7d59e762250d082a5db2589f41b4d99b90d8790c879ff17831b23671a52eee24a94ddebe454b10cd0fcb9151b3190758a90d455b30fbf9152c47f1b34bb3d6c6c91a1fcb8d6e0a56d924c45df5705105324f75ba584b2ce32422a6d6490f178320a7f9b89888d54ac44a429369b5cbe0ad91b2264f22c59315879dc294cd868252b6cd828892d643ea60c3d4e1f0d44d6c6260a98a1a7f8a81f54b0f0854bc64b5c148a905529fc4690d22b19416d6a9d6db283)
(k 8 13 0x4fd6d121aa8918dad90e2ac907f56c3fa0c90b561e242771539095398d6d92d915b4489090e2a23264a6e21aad1393ea1aa5879971394666e87e0c3ecec2435f6484387d6ca608ca7ceb5b13e27d7aaf9fd07156a84195c2fe3ea355a1e44491a7726283528830bd4195d2e19794a2a60a344693a4b94c2b6b68386c3c11c60e722748f8d4fd1a0bd4e93956a342f4ae972987f11d44aa4214ae9741c65b2b9)))
(br 79
(k 8 14 0x3dd351820c7052751564d0c9b88e8869c686c97280bacee330fab855e33839bc54f76aae4182063a18c18ca259305948608a193b8ca2593051192e506183839bb562a222bd09796ae5eed71351224d4996bc65724e49108cdfcd60a1a4633392a6ae11f199baf426b199bb3419a7f9b85af2e9721f5713b9a9458c93b82cdcd6119c1cdd1f51589531579ca630f13521e5d423d5e6e25c21cddaf19c18d7b7cec9a9359c8a1a5e3225c9db5f5e4e57718f9dd5e1f5b8a91d2aebd32464cc5eedd)
(k 8 13 0x20a9d1bb1508eaa59211d56c6447632a95eb6422aad388d9375535b0b6b646cc655a21ad9548a918c82a744ec54465522528cced1a15a8d27652f6656ebea9378464a2ad26e4d5458caa4c6d95e9acf70a968836922c9036922c96ec6413764d0d1968a421ba465aab90d58cb44da0ded109d95e6edd489d62a1928cc540cd36c662251436b260ad10c1a889bb3464c548e9268a3348c8d1b48d12ca3a25d93153687713b238af3702be0e6e5348b756234468931475bac9143688c93449345064b7431ae4324c6d1a1a6a6d0d115150e62dd64a45eeaf))))
(br 141
(br 110
(k 6 8 0x1eeb92328aaf435b24569112cb191928cc557a1722b59315139548adce54f5eb650ec71453d8af98e2a18a635e835dbc2575f3dd6c57eb617a465928735c56ceaf)
(br 104
(k 8 13 0xa1ad4828d6c907f82af4c720a1ed92314a50f6ad87b35b246a9deceaf111a0818e86b51ae4a46cd463ac58282222395ed631c64a98a8d4e3a364ae2a2a525e5467b1531c157a28ac5394a8951979774be530564a9c94a7a282af95f56cae504fea103fab54228632d98a9453648c9633368b292828ccf62224413d12a5c37489b391252bba7e97a245464a5dc2d2474c397bb98e524a69616ac52c715979fcaf8f65acb3963bb9ee535b0b0cbed65dd2f2964565f6b66c36334b3a7ed73da9e0ab7)
(br 98
(k 8 11 0x2dc9a8a6a7c5ee0543190bd6b92b5793d2435b5bc44262a2a2ac917b19539111318ab24489354a542115bbca54f195bb644b622262a764b94a589729463a7c5a6ee61696c9948a8a6a4f652a711264e7ab76c85dd9ba8d0c636a2afcfc1ed3da59772845a6ef51a1ca49f85be4522454cd1559fe0543358c94b27a1238d5a4c7a8cbc5393e544d906d549b3853283dd6e324fcc68c74ed467b3503269e97bbad219379a6cb62305)
(k 7 11 0x8ca7c3a9193fadc26ab503fb591531af54e2628a88d2629eaa4a1ad85ec554f195bb64649434fb949488cce45dd6e466961129f2dca7a1ca592066cfea18c8b764c55aa50c94a22b57285c95513fa8c149aa22b593f31c657a54482d0c8ac6592a720a2d28ace53153915416b650c8aa0a7f098e6e86a9a9c0ef418aa0b5bbb9194143d90521d6c20b73319735dc195199ae6c365c440c14f6a79faddb2d7))))
(br 149
(br 110
(k 8 14 0x18b3f53c27eb9a8d7e3a26ab5262b913d96818a46a2c5888a7abf658ce5c18abd2a4ae33c663645498abd2326288cad48e11d6ba7b3c9626a4699b2cbb38cb3d0ec719e3585e82be3b4891d9e6b31862b2428443bfb3cf60bd35b170e122a509ce34da3468a4448891b194888ea4464a344e8a2dbd6519b8e91a3dd452319438911928d03b1ed23193bb3ece0b4a67518eb25eeaf15109940c645a9514fd4f96c458a09aae6233323a2a53104b4ca06322d4276a26cf4e53f2eb988b158e9f)
(br 134
(br 104
(k 8 11 0x2a2548cfd992ec71ee9b85298ac91ee35a5cc6192a90f7648cdd7cf79bb14f6af0995366616a872945854b3daa6da0a694db6b24f74b14b294f73714b94c3d8a4dc56494dbd9e5657b0fa8a9ca095b5a8cf6486791c5f18a5399f9b1982fccca72cecf3186ab1cb50f2c919edb8a7c3c3ed62bf372d75b15f23afecf1d82356587a6ed92a2224aca5cf2c50b535454737415095f16587dfd2ecf2590f314d90a9a89b25fcbfcdd8b3305a8b5c69645ad8417e828550b3c3c88516a79ac86690f3f25e551e552042d6f0f0f33a9cf6b7)
(k 7 11 0xd91b2a9129668cf648b76cd7c2f4cf4c5b3351b212987b656e1b2b727e1b23371a5919a25a156ecfaf8cd0975b8cf2f61ed9a8867b3425d7a43d6e0f70f67b666ab90cf14aa914b5ae528ec844fa6e33d6b116684ce7e67cb43d8b75292d67c85aa0596234b64a9c5fd379993f1ed4e3250fadaddb2c5))
(k 8 13 0x5044c56e2969716a1f55b7567c742856e555319a898adca5aa229c53a7497bab3e3ab914e23a971fd5b0f6a75bb145a96e0b74c42f54e2ce7b1d53acf8ec6426aa767ad5b24842bcb79f863a859f2d02631d8caf4c95385293d2bf1d4b8cd6ed9628b2adc8ca9c9983159f65131d3cce96274cf485922ca2df5d5ab3c5b8b2a759ed98cc749094db4835d968227ec513f5ab3e3325067b0eb7af95fa085b94f3f9bcf5a31113119218ac953ae63ae5)))
(br 165
(br 61
(br 91
(k 8 12 0x33551828c2d461ad10d543572434626c6436a30568b64368af5a8d7252c986a322440dd6b3114329828a120a952b823993114646cc1486c5086d45a22fe22477bbc3c156ea085626ef05a8b45b20d1bfddd3702bed232b26fe0d1b8ddc94a9b7f9bc344884891232dfd922d4cd689775d425eef516cc158b331aa0af648b550c158a0d55088eddd2b111291debe12e50ca45acc6fe25eee4a6cf0568b3c2359a6285a98a66b462215194b644cedaa8b461a32440b642233f6cb1466894d9c6b94b77ba8cd2a485a891d9fb460aa7)
(k 8 14 0x3124e6cf193dc12b196c9ba1bb19b3ae42958a7b822b441a38723b1416b1d6c91d2a3196e88eb649aa3a54632ddbbae59e970c9374f75a89a9ba9d5c825b7782aa466efe4708e41666970c90dd23ae486224c9416b6d73dd8a9f1053950e324ac887548416b2cf8cb456a4649ac340ca5bd1d5a91d4d59b1967b65720d164c34ce8c9388a54cc141a2c98689f2625a65296b260b7514a728b489f3256b1982d34053c336d31954dc6ef054f827d526929e8c9f5920923449a6ca754b1162a9c2321231933911464ef676791d7b823a8cd9d9edd2ced55c8cf324829aa29cf764aa461c274ce2750e53d9d9f196897f19bbf8828bcd50c6c92535b0da488a12e912cfb399c6797f9ba5c648b6b261a16ac982a9c2d289262d164bdd8aaf))
(br 37
(br 91
(k 8 12 0x5455b86b3456e0a1338e91b05a8b442a33112fab15168ccca88d53cb375b8688925c1e4625235168ccc5a88966931cdd6e0ac523ac5a6e435294f57510dbbd46624749a9779ba5f56153510c5cc8ad11d82b4575bb8c51856289baf442c15a377a8a5c8688ec36ea476a33199825e322ea5ab461b7723444b544d490b261a224d1828a90fea18ce6eb6d923a17a9728572354c517f4b942d1888a11424bb460acf)
(k 8 14 0x2b4b58cb744445ac65bb673dc316b64366636446494b46ee7f0d35b1b22a4689fe1b335e8475ba0b588c758a11d5cb64a8b76338705ab75058c8a8d0c553145698e3a05d8caf4ae20a6ead4475196eae4ee2848e8d1445196e98ab51323e8d2ad099cb5192a31d6eae69f7767a5c2a5194e89d998cdc659e1ba99a7430e69f17194eb3cc6365331192228cc158a5d47923223a5f629195ca75b2bd01a2b52e63a47bf8465ba47c386e90523baba79feeecf4bb1c4359a3245493364b5cb9063aa4b8ae632132b94145cc4666dd4e8a8866ca686b97b8c918ea9394be9115490550896c16626d1059b8c97b8b92a5ae890a8b24266a2a90994e96ad782a5c13b5705ccce9ec788863ddc98a227f15731e635b8cb758a9f))
(br 53
(br 49
(k 7 12 0x1220bed9549313745e97d3a1ba5c9292873356b243655abd4bb1c0fa262dd34aa58a1929d3155a1124bb94112c59993309d88b158e475eedd5ca7c346ce02b6530537523676786eb3d2e3166e33cdd08eb14ca68b25eeaf0d94157a6486cc65050914648d2bc7e11b4d1b33f1bb242e4fe23a7cda08c57105568dc688a89a5b2bd4b817a66ae632d9048ca5a2bbc159ea7)
(k 8 12 0x3741533315ad9638c55791d25d4ec906eb64bba5d8e344c55789753af45c856b24445bab99994e325ee0979b86d9fdcc2a60a35cda31cd76edbc25d920623895a7d5488c944bd5cddd8a9f18e4b9195c812365b3c647ba3c0758cd969e97568b93141aa878cd9d5e2f468c442ef29475a30553b3c4ccd95495e15a4ccd954b1cb3abc43843c75771b6624ba9d920d943b1c3453a4babc4b8b3c74464af7798a9d7a112d51119993d12db9a7b111af1962b753e27ab915a59d5edd0fe0cdc69b2b98c8dd3558b110b2b154e31a4b58aa7bb894ab46290eaf143546524b58aa7b3c159f6b))
(k 8 13 0x2b6d90bd50b3c3456a2cf4346592172d95e844af4a52b8bd2950e0bd68c6488b159ea719a112cd538717b888a251962a7c63854463cb6de0649561ad799b153e11d98af46288768c44648548868768862a959b0d068ddd7a59d0e5dcaf05538dd2ce7f01e2bb1457d51688348aea762c1421ece5fc1156b774b866b644c58b0553c659f6b1115bc5ca6ef74f82f5b3350bd6c9cb512a22a50ed127a5cd3d4fb154e04bd44b5062d44bfdf52ea56ec74a88d1538a7b3c159f531b262972222b9314968ea4d4c5bead52e12d67a5d8e1eeb90156a21bacd96b1ede25e667bb153e03ec656a26b195e94ad9286e5082a94cf8886ca94cf1b21d9e8e52a248a6263c9fece2305328668cf5dea3058cb143683ad0d514497318b774b8265b29712e55262795e95104525c7b8b522dde1b430aa33b154a444a8acf0567b454e63))))
(br 173
(br 61
(br 153
(k 7 11 0x82a74b52bc32e872d54e0f764aa55e4c442a85111779c8afdfca76497f87c342871242859215924c4a8dde1f055bb4421ed95b84948da89779ab7622192b755c4f94e324bfc3d6f7786ae40cbdf56d88a1b6912e5bd7d920cf19622976e814b974fa5c165920b2c9d3853eeaa886521b26eea7091b8aaa64ade0ac5)
(k 8 12 0x6489f6e9411a2dd8694d888c582cc4324e1b45771924e5a387678c98286a9bac918a3556ed18a89e8c9a2b1623250afaddb2192d9888baf0d7710f538c93155167abf8786c8458c9d4b864a2290a32975c8655731510521b153e26a435a26cae44166ac553d3ca08a0b64273556c83672f711694f85be6ec6c3c458b199a83666b111b3410c55061ac9135505b3190a914eb7689694d5bf62c16623241138d829920b7af82dee3979ac1632c500eeaf5ab3d156aae46299e152c965d4e21ac9578afa830d19f1119b6299f055bb464b3f))
(br 45
(k 8 11 0x1b319169348c9a098d439052f457bb89ac1482d9464d067ea71ba6b9ee465392739fbb87bdfc445bb779983262a62b5cf79fa7c508414d2bd33d2e6388ab5c9c8b94e73f77062b5efe50505bbccd3f4f92c3641930d6390f53b46420bd5393e5beeaa8cc42859959eeab7ca6861ba9f2de416eea706933d2e2eeb90cac54f90f2737753dd413edd868a782d46676b1ee26add2d4a8935c3ae42425d2bb152e364c50ae43c558e0a1dd551bbae4a8b2e4858ec53dd3e4853517a4d59ed93944361e19f054364a2a662d1068cc5928788885768c949faa33182b154f53)
(k 7 12 0xa95e82bddc34532b903faf6be1b682ad67a5cbb8a12822f6ee97a7b1ca086ed5e3227e639bb97d384e51199a530513b4129f19bb88ad048aa22dd25256863b155305d78c51aab987a7c43c62cf4a8d064220a4141a30d4154f6787cc482abf29a19750af64a1ed52bedd06bd159227caf6ec443753eafa1f0d192314ad5e9772eec953c16676b)))
(br 53
(k 8 12 0x22b1902b573198add44550d5cd4468a325451990cf48aa3a87ce457cd55c8d52230562cb42f5b2192d9167678bd8eb762a2b4516ceaf2ee475a2a78291d252c90d194a82cf19f67af84b90553e5c4b44b756a767d9e1f4314e192d19481af4fae45eabdbb510c96e8c96394e87d0e2a12eaf2224f5116ea7c31cc982a9d8b2f28653552578d5068cc51553c142a31d5485698d736395edd5e8b910d68aa422b430ad4eaa52ec70636e8c5b4abc82905569056882a2c582ddee6a764888862ae6c98ab5428715989156484e99ac588b753f33)
(k 8 13 0xa0add6f2424f65a31487c35a231498b4462b260a5453d0c58ac8464cc5b2a70c56e82d70ec9868c58283155186ae65a2dc87b54628a8edcc4aa3875bc3642cf062a5c4b52eb96788cad40cda0c852da8a32b910596b154f4f0898a8c962ade064ad60ac519243e1a43c5ab260ad153cbc5a95e29c14ea9cbabc5d42161f518682cdd4af144a8951bb90d219750a95299b512ce245799252498d461e8582adda24355f0bbaaedd888bbb3e1b511754b55f1a35186add720ca68a5c2175e4165e0a564b46eea72be5d52d8685dda2430896c833d45a25982add8b33))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x80008a00000000000000000000000000, 0x20840280000000000000000000000000000) :=
  (br 128
(br 100
(br 134
(k 8 14 0x13d43c71cfc5197d4da1629a9fa5842e974f56e521534add4cd928b556ca9d2c4bc2e43331159881814ad36eb1599853512959089512a66895518c1267771653ab70609ad2a29a6d25d8aa93bd245bce34dc719164dcfea601b6ea2d6c277c68a371cfe9657d292ae160b52a53655cfc94a7c152874d89bafd4ca089ba984dd4cb5cfebe69156b594119b294f96c57ee612a5ac841467b6b4d8974c6164a553a59de672d16f13f5b19a8b16f24b5b5aa6cfb9f844936b51524c451a256b3d0870f95592535a3c3a9c69754b3667110a584f9e4a317dbc7d9ac2d65290d6e7ecb)
(br 102
(k 8 16 0x46cd69511616aab286a5a8cbe4744391eab368410ea8e9dc9293ba2c652e2223bad4164814744a486835a9ec214775a9b445542c10f61f4953483eaad0a3ba744651b5ba2424b693d9120da7b1cd4212c21ab67b3bac53f3f12a4555651895162894f889304449523052a4d969330894f88cc95521046b2252b2d04553e89257022e7474cc58516494f75b9f8b92aca947cecd22ae9743d3f25a42d5babccc99842f1e9f267bb2993fb98aba7c2c53e7b22eb73b3b822d5654c949283d8a69f609fc4553e89036b125d0fe4bc953eb150c844491b1173b4e84eceec1548524d76b2934b14d448a088946e343bac62b3b51899b0573296182898dd248dc444ccb610c12d0a58a26821823fa845ba25173b4f84f8bf3f1113173b12b733288b2567b1555c5cf9)
(br 98
(k 8 13 0x4444750e9da5a851464750a4b55d36c548e85b3688514756e0a450ee8ea23973d81625bb985bad88d4dcee2ab503ca6c1e51d3ba5d625a828c5f4f098ad65a9b09da8d720aa574da975891d27f2d5a9dd2a097454aa277454142ed7424cb4dab12ba1365a4fd2d4eceeb54fc840ae7708c9de8a2d53e6d9f832e3b730a39d9dc8ea6e621899da7c46ccb4f89f29dcc65d96267732c432ee6a39d9dca684fad4b121a6e2b1722a23b154d846933369dc46a152e0778288a41521cbcfc9dc54086ad9de7e4462a9b5ab443b84ec8760c862b8d6a39f8b6dd51114619615975654fcfc5198622ea332f214fd343b851986353334fc869a1339d997211464fc667f2d3693f52c3ea32595372144421d36a11219d8a5c74968a5d5e3b2199896a3b21859dd2ea9)
(br 90
(k 8 13 0x59d3d46424c744ed3db7843ac63215e4a21cb18e97c214708fb119e8854463a41420a9bc5e5c9ea0b159689dc542b6433d9dd3a0ca39a141ed0a7d0b69b2964a525ad8b9cec20b7592d6c862b89d96c9b999dd629f04fdb4b0d760a1369f2564a42c52d0b8ecccad8add5cfe8a93d1827d92cecee2369db1e9fa544aa7c2669b2ea609fc60a252a1754acc4c14f93499933a584f97311cce760b74a93f31859de5a2b75d27f1d0be98aa5972106d588c14c53e1dc9fe2e4a2353d13e6d1362343f8c4e05633d4a96c3f8da5fe66778a93b2764fc14b99334d89eccd3f1588843d1c18ceea3849707152ba8c10cee9b65c5c4ce7e0fe1638999c549f93f9289990c6d3121d64b3d8a96e762361ee7f2515d4f677154291b2528904dac63a4953d82cfc8e91d4f91d28a70a3b3d4dc5622d1)
(br 130
(k 7 10 0x3044b5565ba24a5a76ad9123eac49da622ac9d91d4fac62a60c5c58b449d956112ab3485592444a8d0a15b3dac4ee04da1cc498b2ca993e1dd633b8ba748d8b72ad3a494526de1c68f1d5888ec55a22873116e27d5651515305633b8b84fe9677296306372d16e28ea35584b9566d58cee4295)
(k 8 13 0x9b998a942cfc42852d46859fd2427a6d8b8a59ac4fd1e7ecb16f54d334f89508555ccdf21473f12aa2be6972d09dac68a99877266ab276b151836ae627c8916337a4892e0c2b93f4765d0c2ac9bb98b12249fa4ccc588576e6b1b384288551e25412dab1ac8589dc9f9ecee2e0afa1666b3a1c214a1559733d17210a8955a8df2025cafa669b92ceceeb1688d13e42adf230c21e66ab27b1b16228d3355dce2e1573390a8426cab22f31a19318d89d4f49e91460a349095515773c0836d546095773acd36674916b9993f1474309fbaccdf32d10a0224874dc690aa35c84305a7f1463f93a855b83e69a6d036a271a224449a50aa30852753ea09f33d55890a5c36a7c1750a554d13f8429746d4f96c2167aab1211fcc1274ee9b58ced2b15))))))
(br 112
(k 6 10 0x4c41b53e096dbd4736a7e3208d9e8bea925a26d359e896a7a6d3aa7e233f15b3d925464da46408c9b68e9f9fad66a2d51b68c144b444a3552112a95b828d4b4ecb5730d)
(br 88
(br 114
(k 0 0 0x0)
(br 110
(br 139
(br 157
(k 8 13 0x27e5b2cc2d96615c224ae5b4f87727c9a85ac44bfd9636874d90c4f91b237811e56627d610f65b95622a6f4dc6ee646d3931e98a363133d5249b811154e6621115950e9b8d9e42c31b439690eeb5b9cfc861b49101dd0e794fee65b0f61699ec6c8ddcceeb32bdbc60c5e3173f2789c8e29f3d826ed3310434f96959ce459d564dc6cde2229b32c559114df0c389524d9314fda432eff4543d1c2d9811e4da2c3739f97f1192353da1aff35163dd973c1cde1e5fc245961dc9bbfa87351223b93554c6672932aa2c35d2228dcf6dea38b5c544d702444f36f161c8b073fb9955135b0941aae445ce925a535aae0cb4cf6ff33)
(k 8 12 0x5998bbdce42d542879112842cc953fcde729b272cb2a64989c9fd424e4935589f16627c8783273470be8793f26b0f5493e9365d0c51d561d4a14d866e35692452659ccd2529a8b5b2a844aa0a9ad2424d52514914fb2e734b099659751576510e2be5c3fd0c5a6de16b11284ff53988b32a454cee13ab365c142ad525089b0fa469dca90d295a4d94575224d826ede5272f533bc46722df972aab4d1d4b1422cd974394c6c8d9560fe9f2b2b8afe774d85b0ee8aa6c6693655a4ee60a14d9dc558b59dca14da7c8a93260a2539a48b503fa6c8d9dd6b3d302b9957351561023f4fc27b59525425261e794dc562333))
(br 89
(k 8 13 0x10f0276d7058c95b87939111b9cc62b3b2225fc2747d234a6ab8accc0ff97cd84a4efa72ac948a2c16736bada6614c82a6d194f68e2cf150670551c9ecce771b0b7c3c9b86f159d93b44455c751599cd4ac89b8e92d32e320ef2d2931525a9a9498ac46661833519a98c145ccee4dc54a388f199d8ad9dc1ad333badcb597756c35dad3b3b95c3581b62b114baae373f2664ce760eb2d88860a5a9b8e8954149c899091889427b1fc5e444cb20cf4264ae1980af3d9cc145609e573d9dc32f333b9553f8829fcf61cc1dccc7f37a6e3753)
(k 8 14 0x13b5545654960a5b1d1399d8429fc546665a16b199c9394741b5392b29c964998de7715c092d09996c76aa1833b2671142e52183050b0c152d56c8e135c8a0b7398cec576624ee5b3325a659454d7324d4b3b232d1394b716479d865a1c32c86086cb0869bb79dc3ba4e97190775a9962223aa6e6632e860ea66dd6971d19624c9632e7a51911157499985b196a34e42397398c4677159fa7c46d8246eca94843c744487746ca4aa02daded71b28a96c752a0878da1e9b23a4b61e14f1f94f43a6e36771298d91d96c658a4ed4116d3356aa2ca44a4ee10e3ba6d459d89da6d971b08cd1706336961374668b8352c32e8bb13899325243b14956088709ed1752772dd3221c1c5564c994264eeb509317cb73ba56eb1d9f82764da1f024cd3b94c3c0993bccf025d67f1d032a665a9c8584ef2d9494b9fc666aa9)))
(br 102
(br 89
(br 157
(k 8 13 0x1c50a06d29a042d85b0b65736a24ada153e13329aac0929e49b7f889336ed0a3b2824b4b9bc4848629853196429433d24255693190694fb44762324495c8ba42910ea0ea35b4853888791d67a9f2d9fc5bd7f2b857198a311b45cae9d13fad851e26de9f218891464cd8f56d22b72dead88b9828904143e3560a444ce2e8dbf95c526de5fe662936f2927fc7911267152af21ad96f22e3068960dfcae9f2d831f8321dbce32de5bcae7191522a552049799dfcb79c767259dcb982d9bf161bc7a2929f24a246422fad890a7e8e7188ae2c4f921509b450d7c9ca424862b493f83fa7456e7e90a441fd3a4f0d0dcc8ae2c27f19bdf1cc9dfe8e62d73b7a8cae7b)
(k 8 13 0x1975ccaf4756e7e4b4428eb7157e6e8b91d28e113212bc5d97530336433bcfc379754fa8f1765848a7a4685312d3d4f9cc968be9712d879bd57432d60aaa2a8ba74913b91526e236931751dacd6111c1a5c9691a4892d075b98e3d5c452e6b08b9f50a10b2d4e92e6f55ccc1736f9fa662435b17fa3a879b198215125b129129a496c949aeb622f9f22e22e57bf9ae667705268b29ad82d95e8e73b590910b3d03b4292d3adc4017a167b6f2ab47398aaa662b3bc5c25ee236c16a65bc24482deedf3f0ea0eec5ce60a4454994d6c22aa12b9055d55b2ce4f6b65b0b6074fd1cf627b5b0910beb67b0cb4695b489aca49bc4090a51c9ed6ce613d17d6d473da7c4284f6b73f88868d26feb2a5d571b))
(br 124
(k 0 0 0x0)
(br 104
(k 8 12 0x22409e17e7f1146aac214ee5a87da387d10a77ad87d07b26682c6e921fc21cf25b1ee76778a921243691333fc546902a96cfe0558a924f2772368544a7c4ed09929050e67d90882c5d120e7212961cd565f0f20779dc951d24a427b0d607192cecae0d74b2acbe56c94a434b2b6b9cecee6d9f825ad23eaac57cd617d573303b22f433889c8ecfa0b77b24b6928e40cccf25c53a2223f50cdb3b8aa4c4ec6b06a714993313b38d26220714867693093389eea6214894f81c4f73b07b359255c9574cc414f64d28e998fce3112321ac7b8da14359214482faac1b9ec6b38a4e7e0f75b23a24e434b4cc9fa0a129add153388c6c998511944b49809a288ceb6933dcecee97)
(br 84
(k 7 10 0x14b49c5c51ad428d6b2d19d4e62f45121a2d6c2249d8b2934ea52c62da55b949de429711a4382423296e8a894f8774b9250793bb1526c113b0eecb5183e97d560716597c29ead8ee7624a6d4eca5ca49291db991d2bf25a1c5d9677498972ac9ec5c1736597d564bc6c12e65b292d62d2cd73f)
(br 79
(k 8 13 0x1d494c1452d3b11831659c0a533bc790563eee9704487f2246e599dc544893b276913b8829343aa0b5513b82ca512c106d3f87b3e894b14b2a52a132885d14571ec828da25305b48b0df5659e96d124a465905a4c6d33009b69aed5f02416533b3bd6c90a723d939658232828275252d33ba94b1195ceff3b2b9dc1c9298c92104daece60a89608526e628557330b9d263649597431479e84496ee6111acaaa30693732ba833b8ac5c32c7b8c89394828cd265a1c9304328ccb439b49e85d0e632134cb2c86d09ea3349ecfa1cc6d0e6970650beb61948c8be8e0ec1b473a38bd267b5089309665a1c0af161a6927b4494f31eb3d6c24e964b2dead93329c6c4ed5b1138321929043b986d2a944b9836dd6871749b2c4294652d3b218488dc21d298d865b3921cb90eb6474adc1465c5cadd2cb9b1e486b73b499ecef3f)
(k 7 11 0x2673f0e21c6c2416726512624c19526a33d93b8a81434f2989d9eee63f1d456e77054b9dc5a93b8a82992c9da8c9382a24908a38e828666ab8a973276b9c54ca139b49398293b8aa8c4e60a8aa4d124ec3da444ce8a52521828a5c753350c65e5e7e2e73b8aa8cb9a9664cbfa863b9d89cb044972f3f52c30321bfcec4e582494518db1d9fa2b4365a4cef17))))))
(br 98
(br 79
(k 8 14 0x59d3b60cd44b83bc848ccd58275212276b59fa2a277452aa8ccd583170592a4ee2772109d9c64349058677219496469828b4869b994c1ecea8b9dc2524990a128aa6d4228a4922e9aaa445e6b09329290853baa43aa4a4fc693bc64306ca8a894a2f674ee6a65090ca4415b4912c8d305ae9b45aa0a24b17416ba1263bc8426642244b5aecfcf61a50932a4ee6a5562e82d757d8a9f460929be894b05159a8b49b4aa93b4149a1149dd950536cc42a6628490b065b696db4ca45a0ef2926b064209ba9c851929729099a9a9705111b99534448a8a817d9c5705e7b2ceb99dd273b9fcb42d451d975acfcf62a41ee7e854b8cb4ccbe8931b8a81fc92990268ba494c865e5d0a07f21e365b1ecea773521df1e9507590a7e20859484a61264d3b9c5831d)
(br 104
(k 6 10 0x8d865ceeb59f9ec175259da231525210536d7642465210daa99f8a4ccc1e4fa149b6abb7b53cdb3b8aa4c20b21a9a7e4293b59475414ee5f4652fb1549505b6909468a5a4c2a67e469de3a97)
(br 84
(k 8 11 0x94a4c21d46499dc15d0a4cd0e4640e2cb9dcb446686a5c75273f1263b9254d8bacd43cc96ba4ec5949a87969190ae8521c52d832185a9b119ae9292436513b3bb2e5a939f9b4a7a324b41b65a3323a793b91d276a993b2589d8ec1dd4d17379f42b6998fcfa1e526772521f4b29b67e27f2d16a1d36c11214984d4ca4b5364da984997c6b9f85b46f351351aaa60fd351e6da6d1324fcea4ec99a98930eb5336cb446c99976da0929927e75a9c74ee97)
(k 8 14 0x24cca125366d05d4d83c974464766d4983b1dd2f5d0c79e52e1e5271d048a433f45526485154d83d8da8e865ad6ba02f8f6852ed751d9889db2c5ce76858aa8c36ae6a583b9d93f27e575820f29adce2b43115b697322b67aecec9fd2d969312225246d7390db55d368494db5d47662554b524a791974913524c262a266492865ce775d29292c75829b3bc5c2145ca1220b1d0f682cb642774b860a654f06b109369ed82774990916a43c99c75824c49b810c14ca13554fc084b065a93a9909182993bc8423ac14994365c812931d3b81dc92c146c5d3695))))
(br 104
(k 8 13 0x598a1a669b9fd5c55d33287459fa4cb2a92574a49733d9d88e9e426d1b8b9243d92e4cc7b59821a1d710a4926e3830bb3d4dcec43e3208eb32ed355c9351e4b4a829a9269285037c5d565266649541233359da4d3b1527eb4a6a2bb3b4fe4223a9e824cf4db4912e4fa6a858ac14ad96909b92a367e27a4e4fa9b8a89f0491ee7e9b02ba67154f899cfc8ca73154dcecee2dc07d9dc662a9f4287d2243b912a927e4e62a9f0494388713b43d1c8da535b3d9294480c4fa8927b398aa6e22b5)
(k 8 14 0x5a575092da5965a6ae24c3bb2e86095a49966da5853ed325263498d9750a6498a59ac92a6cef57999552cc8cada591c4599f47ca663fa144cd457ca565a5542668745cee9f2722349b22e77a483bcee32b311226b2d214448899da4c3e1133b09b8ba4d1a2344692489424ee958a84e66a57c48a66ba8ea34137399d852c669365a740da993b9314b5120a2b2e2e1267b9f9dd3a9f11baea3a5a65a54c4b6a62267e6d0bb1126d8d93b4e62e5140c49a919fd7426673354690f46d4311ba9b2c26456cf665e14ee0d3394d9458cced3ab309dc865a4752d4c92507f26a5b117a2d7676412248ba649d2632d9ca560a276b71965bc7f4ce769b05b1127b5b92d13b23a90cb532774da5425b392d92d11726c45364cc1e4db3b094df5365744c9b49d9dcd48d95d276b610e5b2b89496e673f17326cda4ea3b173ba7d6ac1))))))
(br 91
(br 102
(br 136
(k 7 12 0x40a1a26608dd84ea5b3da35a20ea2935b4ccd68d0ea9159aac4fd1699848ace76a30759f8798a83aa0c3c9dd02374b305b9da36d14693f1f44ce764ce36b34888ca145311b2cf3b429dd829f06534556246361f42c9dd8211b251614888b19168a368a0ef1bb29d566a9)
(br 130
(k 6 9 0x49a2e8b1a259aac1de9296c6c24d1224d4915cee1267b0913b9129f90829a7c8c9138b113498b87b0c194cee46d129f688448ae3fa34ad8c1ab6772b8fe9110a2b6a495c526de533ba75673b)
(k 8 12 0x2cc586664ce7f1527e425a32527e68855acd6510f4ccd695a4c6c125a1e2d334989c9fc934ce764ec6b07934757374ce93171664fe2a2164a3453f267498d84ed12dd1a2858b86b2ac68cec4ee671701dd2a42d344ec569242c4fee7339dc6d03412761dc3da253a2162670b49d5d3b32885a76775a822e6544a4caba7646ecea4a7e46e2e774695b14f99c2c8590bb2a4c2433db0cec4ccb0cee4286cb4ea4b486a9a134dd60849d350d112304dd54cb4cb652ae2333f9dc94d329090c6c85d5cee0f62675759ae42353a254774fb050a4fd173168b18227e9555d0c6eccd0b4989f0774653a4aacc1464e92b9159566b91560753ba558212a696e96559aa65b1d)))
(br 110
(k 8 13 0x518894aa044f8c1a673b8ba64087a2a2a77468778283ba3357135baa9a464999dd0b49115b399d22a9ae254dac88ca160b3b40806b8d9de921de771706b428698c8414973b46ceeb34ca741dd321662253e79ac89f04f933179d9dc0533ba7676b38289a917aca344ec49a2e2e990931dd3253c77acc748d91b133179dc152ac10698a93f4f8519dc8aa221dc4cd4d498dcf5660ee8713b2d8f69513e0fe99c6d3b3b88d156994acf62ea110b4666a16c992368a2256a5151b236990d64cd264b4d21ac934cdd52a474499574323a47557334ed4627e8524ca0a3621485a4e3a4d6528d02174f8ea552613e84d351d4290b1ac358851092c42eae2169251676413ba667aa9)
(k 8 12 0x51855cb50a4b53b1513b2931b4f9454c83cd644895b28a8911199acd533d12546c8da534548c151a5149dc844ec8ea7a933c89dcf42d9dc474b679077a69059ea153f154a93f12b150f627c828fe44a5676771120f3154f92a851122255220d154153f115ab440f9a2cd50d4e96a23a773e44f9a24ccd143ad6b22843ba66422644b5720ff494d4a48a7d7e6b59468bb0f65d954999adf31524a9a84b4bb757cc3416a4cd5d0a0f4794982ee66e3968779085aa1493acc752a3455701dd273fab849cfe5a8b13f88a5b1b12a11245d35c4a74f612a2652d4293425485c597429b162167e1de6a9d4f8b3254254932662e4a5a36113e4ca14117459dd333546cee0ac1)))
(br 85
(br 102
(k 8 13 0x1214b440a142a4fa204a94342db451f111113e840a1a4555b68c4485479d413f3aa3c8aa853e4854f13f3594c8b93f9099502474514d71b0ea5ad2c286a5a3e3a194929ac75a69b44692947494838cfe3b653296add54b2c6588dad82f10e862eaa4d6ce33d8e345806d46c4468d26b71b25a88cccd61f295040a0a4ad24d242a74de14ca12522162291204214954089998c73489d49d8e6344de9d38d3e26612b33274e3a48e39d9a4358249d55209a26653349ac6e9d523111022366b48a152eb302864a32d032927e65a5b1d3e4c227f1d0958e9f23e51b2d23a4091746b2c8da7e1a22dcce4a45c4cd2ed13e62a029ccd2eb33e50b113589ec74534f9b08d24650b3b0718a235ba8952348b2d8a95844585f54d34d23e50b2d1298ba1acb047ee43e773152c90b3e4de0d2a90b6d13e6c22ccf942c44eab9)
(k 8 13 0x12d0bad3d81969426d2aa5086996a14e50614aa5a12b175089f043c5d02112874fa742345f8b9699f88b9458da3484a8a2167e9a9767a0bf4b4ed46a96582467a4f4be751ee4752a25496cccd6a920a0d26f4da32284a9065c6cd6999ea75660b0984a0a2502117a0a650b3b0854ccb42050e51b2c0c244a050e43547115ab74828a2cec30c847c927154a82fcfc8ec553a27705275661f234a55724a45d9333acd411a6d5dc144fe3a23c8911e4d9d48d13f4551e4748e985365d9e8456ce9ecec4fe7b334394508f234db3b82c456ad1))
(br 97
(k 8 14 0x45c144b61a82a744161a09b8bc14284773ac853eb51331270d14b869338acd51a4c8909349308d5484da647f5a9de3a25ab582a54213254744d8b999c552a475050778e8619691b3da645aa7c4982e49b36d354281908a98a1a5c84a28a1909b44da8626e6613e772a6a1a6e373102235950a6e6612b338dc562e2d4a5834cc49799a8c5aa0494a22b98692d2041e4ea40ca5112528884190b499dcbf311464b53526529a5893252a1041c2c3aa6e662534f8d9de429754b1445424e2e774a88aa540b2934ec354628c47532952364f856532794d80bb538dcf623172230d5ab74e5)
(br 79
(br 90
(br 80
(k 6 9 0x4646e8dd1e583291296688a9ddba8104feb2dd439ee1d67a2363d8c33f1bb1766c4405b352552196860cd49526b21629ca263112aa9e85d4dc5dba99)
(br 136
(k 8 13 0x9499502549ca46c46d068ecfc8e89c9e67a7b93b4cd1b66acc9e87d474cd3cc55a21a31d0ee476b2870ee4dc1582611a2334b62443ba04489023994860ced1b8c8e50eec103b17566175823db443ba04f21347715d4ce2edd395327f12940952728cd5a49f93b8c82aa0c9b3c9ec46e323cacda20b685a044fcf251a65ba0ee8711e2deadcecef05609d4688d126d6728ccd1c868b34924ed1b8c8a3335521ec9a93582b0451b7532c5)
(k 8 14 0x253052a4416626e890c15829912a1d64246e0a548b32323362a8122a1529b3a88c9149cc55033513f8d83295cc5408712428cacc6ea6ceb291667284115c6d6098b08d3895da2234688e230537294658b059d96c46c90c76525496b52c0974b8eccc6ec2d1b4c87bd0cb6d6c909211bb1da59210eabe8238752ddced71d4dccc64e5221b336ec2eae1a2b32323362a81152574ea232450578cc55033513f8d8d12c285d7460a7f1b3a93331503291ee14cc13f8b9a876f242087acdbe2f7f11b16743b7affb72b82c9d44395c7f368c14fd150b32927e2459b1962c1442c9d3d9ca4b490cd44e8ae3fc15820459ac6499c5dba999d9dc0839fa2b056883c91d8cc149aa3a96a658222b3b08a9160a40c641166a6ea64fe0792648ec660ac108ba668251c818eb7421e6a0f35905d9e99b1982b44ea59499a5b974558a85)))
(br 89
(br 102
(k 8 11 0x889bb94ad733092ded5b04fb98a3c74ea4769b3723b17a99ecad84498e8e51c9095e2e10c219dca3c5e86cb2de718c6c54fe24b114547c8a4a460b21ad92d25b8b5242362a5cc2d955c8dfe2f33a083fa44a3ade1a6fe2de6ee67173b92ca3947bd921c39174652d456decb2fe484dd50961090c15826f4496caf3b2764ec4a5138d369055d4b9953a1d044943bc1676574883ad34516d72903ba222f3d86da9c16b624a9148494a7a8c9a27519648a745165256c18d1aa995e0a2468289a38bfcec44cb48e9152b27588dcc1a489b996b18c771587612491292852dd06671b)
(k 7 11 0x2522562e7f22e4ec1e6b3338a9d415d478c8a0ab64668f3b3d9431053bced969d1ca1252931b42c14e5488793dc1ee7f3da153ad124216c4ca242d90a9b4a8cb1373f1974306f1976114731a247f4687f4b50a4ec6cad84313a469fca624275277160fe9d0fe259a562cb68d2b8450ae1bc770fe958b4c85a64aa2aa71b0ad8bc57228573ccfd2136cee0ac1))
(br 96
(k 8 12 0x11b42c8b1ba1dd8a5b062a6d0f4b0933a82e9dd332128a5162e9286d515251253151e126c53b9a44b4466d246d15121948cd152d3b9d65210469050e2e936592d8d9de3a0d28f23656d73998752c9331d4867788b344682ecd4968ba99252242654c93f484a2a6690cd4ba0699fd24a3ae73546a1c16d1a264ee956284c62f5910b9a9159f89da96572967f8ba1c3ba55ba2373f0ca3b8652925744c5c53d8a92844c5c8dd251b2914918a1eee6652e67729a9dc667e194b4ae6929dd198bc459aa1)
(k 7 12 0x604968a38ccfc0ba9b17fa6c664281136174ee5192d2869a4c44992150da502232cd28cd3292168c93b51865cfd9b111021dd3204459a75499dc388ee632428892e763346698e360820ee932ec843a8a5a9e7718cbacd85a5c66824b3427e576667727f6966ca4d20174ef33948abcce3acd3dd02244f714b8e93b8ca8d32dd))))
(k 1 1 0xe5))))))))
(br 110
(br 140
(br 88
(br 159
(br 163
(k 6 9 0x26c62dcc49e2e765b05ed2d0335a5c5ccb9ced265717a969615aee62f63613c5b0b69f25a1825bb5ac3731254b53e4955212c96c44b95ee2e760b54dd9c2a536b5dce0687)
(br 183
(k 7 14 0xc7aac43b2c63ed296d2c5a84baf6d31b25a266d213e9b0eeb3b39694b7173b2d21665743d5e85727385bd97db4c14a0c952252cb99673b518bd5a9434c68b511364b8a30b64c4ee4c5473b4f8b5276772e57a13eb581c544989f65ad625aab0be9cb2e865a49113554a8c10d0e0869b3bad6962a43cad26d0b32f90e2ba445ead6373d)
(k 8 14 0x1231dc87048af42455643b2e4604156691a8b3651041522b3a89f448a7a94aa6366b18fb491b52eba0eea95a43bec68a2242d53691a878b1531b2d2519035ad2e7a314b3d245656a51dc4526ce0c6baacec62a1455496c1dd3e32d3b54a8c474ee4ed3e27d7ab5a8824556bd0915590ecb1452926154c6c549962a2915ed2c4d92e26d0e8a891a8c0cd6103a5a764b10e5ce765b04f523035994b519acaf8314528d962a49f2ac2fb2e866354560e7628e9652c16e0b3b06b0d4b49478762aa4415456085b549252770548af4247164169662e7703a8881a6c4971606e915171ea1b2c246e25c71a28c82a6a91c1d2e7a17b98cec5ecdaa2af4a2c0e2a93)))
(br 148
(k 7 12 0x4dc53e5f0b52c2cd2f1b0772e4f244477608224da3bb049684b1dd824cb1525549230818acec26e2a87a8b1b59d241dd264b8b3a6cb3a0424f1e63e9e775484ed5a4dd0c8582ae9b1ed9ca1dbcb3a878f9dcb53e236972769b0fe40d249959cd40fea3d9c1fcb5b7d865b17)
(br 181
(k 8 11 0x48aac4b9dc8d851cfb1b489514cacc91a169f13e2a81a8d27727d8a08d9ad2e7718a0b73b8aa7d7a11d2acf44f64651e764ed2f2df3d2720ae7db4d1e37051478da460af6f0fa4e6d3479dc5567491362ff5907f2d6e34b18350d67a5ce67a52c5997fa2cec4f87b21e772da3c5c13b3e9b4416721ecf27f0c18286da2a64524fe06b3dd1cae915988d9fcb9c2ca397f25b478d9ad2e1cc5986d14f91a867f6592c1fe8633f43a39238582bdbd479d96c9ea2e4b487159b8c8e1648c3ad1c19d3d6651d0bb99ed3f03)
(br 60
(br 129
(br 225
(k 7 10 0x2768dda424d835d2770b04eefb059c8a184cd9ef739aed1cab96a2d51bb492507f4dad4b8892dc517b2a0a9dae84da378b9ccf4ae84c6d33b82824e774f27347b889da634f27236d1c43a0a9dd26ca2869dcc4a18979dc96b315)
(k 8 13 0xb51825ada424d835d1759dc2cb282d2b3a4a3b3982d1c5d51d26e8e9d6ca26f5d629439284d93b4996c98a727f15d40a460b5119a1529b5a925a8925524c509b5aa0a99ae91d9c82a55d98d96eb3d28e15c9b17a93093a19fcae8932633ba19b6f650c40a6c5ea4ca39fc07f3b4dee26555d989b6d22769b5a8a1d6417b4349cee1f152d2306ba5754b4ee164c51d0a48555edf60b39296b09679cd768e2ea3ad949ba3ac50246bb7b55e721265b246770528725a884cad424a9b5ad7488a4b5115d928918289b5ace67a48d372b34326e9cd1c499312eb593689326c5d43f50e626db496a1369387cee2bad29ea3a721233927291a7d9651c91cf6160f6b325e3797))
(k 7 12 0x934e50f1328ac8c4be2b0b52c4bc772cd2f1b09d43849c3d8a0774bc6c1283e8ae9dd23510ab3d82ce45c93b3b87749856b2d3f155e89ccecbd04c8f691a8826e77470b29f6f7519cc14b4a1e276975e8b4cee0b1559d244da7a9d82460a5ad2c59696343259dd1e7317))
(k 8 13 0x12543932c510e0eef6272216870ef227db38abd3c92a728709385a64ee51c9dc2c3ece53f3510fa8a724e44bc6ebabd0a1d754b9e9655a54b296287699dce68f1709b87d4f55121e0c45c21cecee4ecde43dbc36836ad50f474d8969b485a452e52c9eaa2431519ddbc21d9612d36293173d81227b10efe9b2feb7d0e77472a251d3bb4947ae82daa47dabc2d3e2a41dc7d9db053d0cdbda964e42bda49b9dd1c9293b6285b17a40a460b510770df871d94b35c2d27032365590b0774bc6c55a160de3ba5e375d5e865d0e2e0ee21e16931478da5ca394351d9625b4785a7e062f72f097a3c6c4c95628f1b48d6655d1522b0b12f1b5ed24a1c5c2a35791939a382af233fa7d964149925e3629eab84b4ea7ba3a7c1d68e9785c0c6f97)))))
(br 133
(br 94
(k 8 11 0xb99294c6374f3261ac4f558cfac72d4fd1c11f35b9cec172715589f13f7f2993116e4fdfc24d536741893135c091fd716727d1eabb99313c8818ef2d1a947cd49695d4b46298296e066b7f28a94a6a524ab1355ba64a288936aa65b6735d2c548f20824d4a2a92e25c6ba2d66a999882d5332d8894b51c84a8a9a849c0c833c92335e3c4ee4a9aa2d233d18f5eeba8a89298b49848991328897253c43ecb49c789921e84d26f66325a9fb9815ed227d25a3969a785763e7b5d109b282df65849ae4a06348aa49f62d272e2dc48aac2f83597c8731a4c3065a2633d84a7ecf2f)
(k 7 12 0x2e5565ba049e94b4298a990d69680ca774c83ba770f498814ee0446ecf295b88125e4ed9a19aad23d832d4fcd4a7a5e2534b96c3422d3d4c84f4f2995a896926459ac26a6b4ccf55a1e41d582cd021d1f596083368e5ce972d1734783ddccee25a98dcd4b41d6532b518a408c119ac54caa53f03))
(br 138
(k 6 9 0x1051e53e2ac97ab502bd1494ed0226a754e903619562ac40a5d7ab901dd669d5b8bd96b3510e97a04a28ff054f89325c2ca6deb33b2b81feb279a4a7d7ac1)
(k 8 14 0x828c24142d6d219431aecd66206b81b0c3ba7d222cc5a98703a0a646684cadc0db3f4f8829c57aad608bd19a60cd5450cd28d3e1a5234ee4a4ee8b3f43d520f6494d2b724a51502a90ee618659dd2d4fb042ad3e8b94d04ecee9f9fa2e45a2859cfe0a2378117765a77310cd3ab066a994e84bcb098317a5a772d04bcc652cee2a6cf5d5ec6c13bb4893aba7c5a6b2bd6088ba74cd0814fa82a90bd82b068a2050d2a454932bd5acfd132909ec0d325181de970d09e9ad324bc0d7220609b9fa1d8252d351474dcfc66c0d32b51293482da1d0226ccb306570519dc83658434ddbc8199619a69a59030c73f9dd1d32a94f891122970854c88748a7ca59312467a10c1e462489ad2e1e5231313c90e97ceca28813684dea26b06b9fcbd234b4983b974874faa57ac5))))
(br 152
(br 88
(br 138
(br 60
(k 8 13 0x26d7b4cc4dab628e9e53ee73b13e2deacced025d55918716ca425ede2b68705a4acc1dc859fd3e56436e1c69025a7d5a0d29ccccef490b999cfd2e2d2714f443c339b6767749af4e50509fc934d85bd6b1031124e1e24cbaa05429b998872ca9d061a86669b8d84fa1c10f7321816ee681a397399a6c21e369dc814da4e77172b25cd05a4aba50ede24c62a929b2865d543a38872f6fa29343829179b9fc29f3b28773ac843dcd05a49b6f613e1b537595a81fd669d02f508ee930a1a766dac8bbd3d431273ba4a6e1e16a2f5173f8771950e9f16a50e0a19b5ee8e7b8b806a4336e06769b28652492276675654336a5c20536314ca29ec51dc9b36a4ed303)
(br 148
(k 7 11 0x56c50ce6930999dc93a489f5e9fc5689226a9f2f56a2cc3f96143af4c2126771668b9ecb491bb39fcdaa112617a9321e7e16b3fccc5ed0e2e729c42b4774f86062e658491a6927f599ca9d2668d850d9460cec9fc440d2c1a493388e5d36143652f49fcec2993b2f493368249b543cd0ee45d425ee5d5a4d44ce7e711665eb045997a9a93f394e2ada79651264baf49fc46c281)
(br 92
(k 5 7 0x2aacca30b38b90e9d0ab59836cee06204610baa04a6569b57a97)
(br 156
(k 7 10 0x16b3faf445cee729172cce530a743b8ca2ccc224cc15e9ca710ee4e93d1dcaa21c7327abd9fc81c3c8bcccc295081ad41dc61a4c142890e40d6b1d4a9243f840ee34f4f424cee22f7b3f8df022544392b171424e93d4ac0ed621e7e590ee4cd661fc3ba74bfa562e1fe0668c1ed2a4ed277f22f7b12a274a13fdac2748b8f6a13fe5c6e2d67e69)
(k 8 12 0x1b52f0310e26d033f905a1c5c45d3e1b48ba7c9d4092e1b52613e4bc0ca3c5ed645c9f099d1e2e2caa1a1a0497cb8dc859872771703693b75a7c0ed627a872042eb4f9d9de7e266ab56d0b1438b89dd3e062770345c6f6b222223992491160cfcd359105ad85b9de820ee9d08ea6ac143a54c21dd2507b4dc44287053fab4da0daa122e770ee1df121b623730ef4f01a8cc9d91cee4d542ad4086d2745995927f11508889b4ba9829d3bdcc2f5424a89d087bfa55821669d92d3c9f86d0da933b84a8933324eda482924da373f84a984c140ab4b227699933cba9e77182125669b1334b84eccd0f1b50265c393fab499a9e0e64ea047f569055d44eb0492d3c25c933b8bd3f83540ab7021424ad3c4f8fead29e2f66677cb8dc1844939850cc26dbd8baa227799cfcd349)))))
(br 136
(k 7 13 0x26c1338ba96ba31b055ecf457482af67a91199349722e4e24ccb42a69d90c7f13baeccd36285021329a899574da9b8193f27e8113b9fa2e4cd375d04cdbe7f354f83c8389e4993ba7d7ab5103ada5224b5b46e662cc5999440eb616c6b999dee64cc1fe3699a048b905266b621c81a3c0c56e7e4fe8e01e4b773a385badcfe7656c9dd1e062651799a7c1b48a135a3c5d2d32acd36c1)
(br 142
(k 8 13 0x10316ba3d2425d4b82a4abd0ca525594acb40ca9724d8a31536294ba859dd4e2650e3514083892a411329b4386d27ec525a9506d4ca733d0999a8495456162d2c2e8da2a8bd24c46e7f654d4ca1339fadd2b753baa49f81fe6717968a945d962ac9f5e82fb4b85a7c21f750f27f9e8a9264296c8e050e49a3a6e06b50499c4499520c2379ca543892e53b0824e7e24e067110b0b213f39a1cc35120a569e4b4132c5268ba984714ad45292369fa2f333b86f06d4090b32cfe9f2164a53332d0b19a4c2f4f24aa5d5a6a43d27f2916a01f8df574c854e050e614ad444b6a6a590521d5122e829260747094932779fa2f334db04e5)
(k 7 14 0x25e5242a703a4a740ada6c7936c0d51b485a6773f94b04afaa62ccbda3ce64a28a0add5cef9753ea39b1499c9cb4327232ea69a9ca0ef5753ca59aca287906bcba66a29cd6e069391850c5edae733d048c0e8a5ac65d4c2b6f74317bbfad33b9cd1e2f05))))
(br 92
(k 7 11 0x266a3146c312e1a48750af4968c3818bd3c85eadd0e43452d33031159792d43509a584c92f039eaf4d70b14f2961a9d152036aa4c6294a6790ca29a1c4c9ad7a29e3bc34528c64f5324bc0c27b094c8795086b4792ebd61b14f7)
(br 96
(k 8 12 0x25526a1049a6e2e42e06ad10520a352924a9dc99c462a27f290858e911509e4954152608740c548ac153a13f439a44a869a5a5e88a644c9594be22a1132408949b45b43aa58a9f15952d261572e9dc34a0a9d948acccd6132a4153a1dd274f8a8409329585adc414259e72a12a35d66668d82de9e569844552b672134b08f32a97569ae161ac952845084a8d72a416d22541ce2aa120d3c9da968a8454959dd654b999dc23b4b358308612ca13154a838ce50927f2982ab526bd)
(k 8 14 0x56d0b5b97a4d8204ca62a4ccb2f6c227c314e534d24528a59dd6e9310eb498abda7c3452c3bb167e2669fb1499a4ed272c7421662a165a13e0c3b3af51e3bcf40c48127f354fb156a17b2d16a45d6e4f485a1d7b1504fadc0aa79b0856e72afa16799eaf62a9309796943a7d6ac55089e9e4c54e5231116e13f3d5e84aa644a895568a6a55324f44ad9d42bd20646d252f6ab0a2d2d6e990da4952221c774f68aa95e9ae1621a8baac20b0356b0c4a552b715b8194352e52087a3d9d3d29e94d2c5bace5b4833193ea4cbe16bd499ee22e94aa41dc95488410ca28b0b3bd2c24ccb2f1538da2e214b3aa789b2a533d54824c7743d9d4b2a72f28e8b8a2acb1b446a73d50af58b09))))
(br 134
(br 96
(k 7 11 0xb50cb4e840a744388794b156a24d0b23ac526a19a9392821eba690cd99a058b2954a7c3594b4990515b66ccc1dd3e25aa49dd3a4d50520a8949d2e525052912a49894a74d7338a8b5a1d1104fc55132985adc1ae9620a9f03b954894f9529394884a5444cbe2a16d97933a5ca616bd)
(k 8 14 0x99e758911db29694d4e51c73a2174fc4d5c316ba72d345b93924ccb528359c57a07bcceae712663970b4d40d446296e19ac52df2e315854485ad2d360c5cea734ba7d042d65a0e29f978932d4499ef8d0b55eda67e25a9f17a892ae96a1e93918bd14a5eb14f715b52d6e0d74b5ea4e66052d065ea5cb43358b5954b4fcce176113681a16156cd292ad949b9cbe6711129628ab5e85eb152224d253dc3ba3a26f5125e915eb1553090336670b888f713a7bce455e821c4755065a455710973cd457b29a789703ab1546c30abca4714eadcee2f48ace4a48558ab348a9529c65a0a938d457b2921625f3394c4512b9))
(br 146
(br 132
(k 7 12 0x31435a34b33945690520b43223374fc0c25ec10fe56606a18a9471420a1b2d6d538d8abd242852696d4e8f3d07d2b58220d2220c569ae932f85887079186a211e8748aa4292874bec221d2fa787946cacc0c625593cd4e7aa1629eebd)
(br 136
(k 8 12 0x27a59accb49a92627d8acd0a49572a2ad9a2f51717b03acc5413d99af50385881d644f45e926a34962a4403f9a53e8d9489d99b1527e99e5cee04ecd2874158a9f4db0417aab3a92d40e1612ebd62ae49e84d927159d93b0f315097b4cd4b48ab9984389bad91ca4c5e773f4f95b1829b1373f4b4a3a5a4f4a4a6e2b3b12e948915c84bcecee2453b2ba9a99412e7677b093b9e85fe7694b05154b537335989fa52525292c8915c93f4cf2e7716a968a4cce2b612662e6ea9683cd64b98a96b3d5e8c2852e14ea4f62e32d7b37077c1949c596f10f83658afd24a991c3c97365adcfc2d5365653f26e2a302770f36185957244b59ecee06b1)
(k 8 14 0x2cce50978d9e5631d09745c9f961a4acce5588595427f0999e52eb15ec546695952446aa5628283fd248187fa4ac62a17a0cdbda1f1b1296a1375346e8e4d666244b32f45e9e412265274ee592a65991d245575ed1e0ab101fcf3595e8a7c3c596e317196bfa7c9d89b2362eb303b9f5264b9591e51abd58c5672c11492ad17079aca5ebd8a9ca27e1519fa4e868da171d5492f10b4fb34598ae83bb36928d4f84687721e99a34f3592672f5ec54468d2127574ee7e5989f0daad5ec158213b43869b2cfc87851ce53f9d95121ecda4acc1a582bd0b7ace3624cab15665d0c5a4975ec6e7e049cfebf438bc74438eeb28778b93b0b9c2a348d85765c5c9d8ad9dd2e0aaad1366d07722a74fe15aa132c0b6b28b9dd1b495984bae441126284822e49fa34a74f13e4fd2e499dc094754b9261e46146ab57b153956329)))
(br 158
(br 136
(br 129
(k 7 10 0xb52e45c96a1915ce3464c4f87532b5a3cb42657a4b94761c6c2d53b8d8b52e63a0994fb365ac526e30c1fe12bd5089730d731513b273378b81b5376f13b1b53651d67178d9472ae5acfe3a224612b27322e9b8b5d9c8de5e8e2d7471151846e6dc69fc9ba770f0ac9b536136994fad65ab1)
(k 8 13 0x5a9424dc6cb72e60aca6d6b2da98a983fb5854d3375507169b99810ede99a6c99a4e76b122c2d4cd4c8a18a85a86d0994dad5632d25b3b1622d6d6112b155a77338b845d6a45d96b115605b58a6ed6adcce7e9f08d9564f9d542276911338ad648d8a599865ea71b4cd220f29b2668d8a81ce2a5594a8d0b9328ea2727b52a459b1703aa5d9a0fe7536cb562b31090b59c8b596ac5962d42158a2d5632d0aa2ad722861e5ac5676424b50975c9431510a4894a106c325d42c512d5981be2e33a45564e4a98da48e352eb18d92d4e4c529245eb24e4895cc548d827ee73b46cae0f29f2d539ba9392d49fc56b6b19990f16733c6c97a6654448d7636b52363155d97c249a88de353357c4cd430fa4c54225622d5325b4a514a992e509a9cb616bd))
(k 8 14 0x14ab105588d8bacd620794bac4aca857b1517a14965acd3a1cabd50472a82a905ed2ca5a871b8b94f0a9b4ad62d6734b13949d0e7eb18eca4829295e8e54a4625294baf57203ce8529abaf552414a4a0640cbd629ef1d4a53246c2f65f0515710f5ed4c152c5b0d25331d21e14997af6362e4a91052cd7a2f57221ebd54d4c10abd5488db142f68b0b4cd263a51a883fc5c818ab3a9031451ab916e428a346aa4728494a6ae2e4b73f9295187f28ca21031ba535716e7f28cc299a08a0c5c5e854af58b1b4886d2528d282316529909362a5e45ca9d665a18aa9cbe360ab45296c594af54309))
(br 136
(k 7 11 0x3152917306d2d56317a3cb40b326e52b19a860e9224c1b479b4a7e8eb18bc5496807f4fc5c3faf70b2da3851d3596a7e9f162bd62d4c3062a277471729f9395045ce92794fe2f1507f2e747659479dcb56303055ac6eaac94925a8aaa60faaba4ac5660d655ac57a272a489bc189916b5996ac4126abb9b362f33)
(k 8 14 0x565373322e183530bd8bccd627bce49c849963839f88ba4c2aeb1c5aac7b84ff06b13dd7b6b998bb82a54693c19ef3f1613052626c4b7676158c5e97290499668bdb445e7e9c917b0e07065859a0c0a6d3f526d7839981551217a89b08bd24d5aab1661fd3ecb1660f25b1cccf9fd3e9ba189a9ca9f286b39d91d15672ac425d62bd11653c56d6255d85667284fd2eb15eca57240c65acf1728e234fe99d2466ae44a866c5e3a1675f050d26cb26efe1129546c5d6211d56dd45acd624d96b14bd7b391493c8bd12eb330865acd1ab38b313346a7d9a97ca5831508bd051d4f9515e9ee525032e6a4a068109798323b8af4a483f99b17a1c762a0ad66a97173965309)))))))
(br 112
(br 134
(br 133
(k 8 11 0x59c8722d4abb0635ea5c9f30a346973193e25c9fb5cb429aa512a2b54ac149856e9b3d28b3109f41cbd7a2b44588354a9410a8b4bae41954a98af4514a590b065b4b15a484c615b21a98486f66327a0f2a515a44aa643531dd7a24c5692fd198c49d4c5692f25fa331854aa26b3b83f18c9e97790a4ea6bd12168cc6a9ae52e5dc4852614a6343dec418a6d5d0e4f45685f0bf7752c8527535d84ba9a4955198af44ab053f33)
(br 93
(k 8 12 0x43d645297b2129614b2d9e8504572a64149ab431aa6a590cdc31833498330662f16c4e97d1e274ac817d1ea919d4c5288aa4d0494a5a8d4381b5265edd423d7a4850549ab4524ad4990ea52bcfc0a9a9cb67a12524a4149ab415cb2e8cc607d2ba4c879f89b134bd1062a5363f05f198ae93a9a9643331124693a266631213c93d20d4d4a234448cb278cb1332fa167e9d15316e7e27f3331a950e4a4294ae32d3f19aa75b45845b04a51bc4fc8b52a1d372f)
(k 7 11 0x1524dd6e4bd7b2d05ca1c9f172cd8cc13f6f9792c4dd4e5a2243493a09528aa48956cc44f65a0eea915c548493ca7e42bd29649454a821e53e952caa590b05273301e6669f5e8bd3a8ad12d4faf6aa056e357b2115d54cb54a1214fcdc15b7590cfc4f98d9fd2c0ad52c85820794fc857b33498b3ab72f0bd4894663c4d71ecb596d33f17b33133a59374fed613f35dad3397cb53b29)))
(br 130
(k 6 10 0x4fc6c84a3690852c6c8c896a32b592cfd214f8b4c6d2168ac4126adad8ad0991bd5b2f45805756d6e433f10a88c6da2bb)
(br 146
(k 8 11 0x1474ec26d0ebb4d41d6765d84c4c185cec4653f2d58c84589099a84aac4bb12d55e660da60a4cb19dc2e42ad04fe7abb5489eac426c8dcf552bb0b19d85a9633b9e82ca4d5b0b90a94608a3c2521ad897a8e973590943c485612c21e53f3d88cccb39612b7099e8a9426430b49828f3d465421528cc855a6d0ca13c47c855ac127a90a957608ccfcda2449560a7c90a62424a3c65829325a848b92543b8eaad90a5d62bd)
(br 94
(k 8 12 0x486ee4fca49d23254d0e1193694aad9095156c9894a832328797aec263751094992ead90884d1e32b112e5d8569135d0baac52f359490912254d1494a4c99c2c225524c542bb8894528a17d6b3f426322a42a447ab6ca2946451219aa6a6bb1754f8a94bac427d6225c9f998224fb4da5c2c4ee3254c30a7e2205b872c458852d4eef3315ba6d2e169390cf42ab2f212548a54c53f5081ae7f3732d133d8884ecbc24c979f86d2d53eb1044d3451d3f3f439552d65e4fc5a8db69126c158ca4a385aa0e965145a65e85a4c2ca49490dacb9fcf63255499a4c999334b85499526b10572c48f56847ab489548a90c28952aec55c14a634b9492a73d49dde661f4752c6762e4bf92c4beda556fe65a5c2e432d)
(k 6 9 0x7b688831ed3f1915217da311049a8ecb4d6324a4268c149c2c2630b6090b65a7c988cb9eaa6420710e2b19fc64a5885a327158c845d852cf53190aa56b2d)))))
(br 114
(k 0 0 0x0)
(br 124
(br 94
(br 138
(br 144
(k 6 9 0x1e427e9bd6d162b73d29f2522492a7a953caac8c84a2a8794a9129f1731567a26e2af6a550ab9bdcc4dc9baabb52a8157233d15737b9806c2a1)
(k 8 13 0x4ec554c1b08ab4283892530a22ab284a1919496776908ba1a767f29292cccf3592765589be365a055a1c8c185726254b252469d99fa19fc16d563061a6246b92cceea48c99e2416e67732470d3124ccd725aca548c835a2c5599f21d4a851564354a509e45293e8e9248c89f9b89da9f8f27e4a6db4883a2844a7e4faac255560e268aaeb70d0a7aaec62d38913f5dadc96672f0b9a947f4ccfa4cd2a5c8b907db49e41f44289d91ae6d261a889b8ff8d13f3308552ae62213b9b864a94db8d023cb914a1d4b691565c8ab52ccc428c4a74c9464b21ac4e6fa9528d15a232361246592222c945b091116499d873e5525e998515911fcbc4fccec20f21ad85110f25d2cdcd433d))
(br 150
(br 66
(k 7 11 0x859169f0b988aac1727526e898885c87d2e553119e97424d523053a5451155819622a99e8611c486b048caa49faae966b2320a2a761ac1a487d2a4c192860d94a8984753890b2aa0ea3893d4aab5ca1c86949224611c6a218486828d16929d60a549890b928abb589f2ae7e0de2549eab0950d8491b49e9f11d4a89512a01d0aa693aa8ab21d76b1)
(k 8 11 0x959edd555163250874593e5292f28b21164464ba1c54d90d2d42147b6a4cbb589b44a9725145ca544a90d9c9843592a71a886b1125c8c2879884392ac6964516334b5088709dcfcca1dd4293125a2a669558a7448d761ac99a1d5610d97a7aa5131449060a543aad7243c6933484ba9d486a94baa9a38d1696113314652558aa44be1612a6ba5824aa53792524a9558cec4aa5e58c2c94850c64ea5281f9fd2b4b498954ec254de8b598a109d2952b0d11e4ac9576c1))
(br 146
(k 8 13 0x6246b304276935889e962914ed745887e2c4d6126b123357162912d28caa6ba1272f2c5833f2222c438aac58abf11ae93b0c0a563a4be1abb60ccc4e8b4a3aab3728edd56297a7a304bde0448a5f0d27a27d63119984e92b5902ba143e9b51d5d5264fac49dcf607450999e491b282c8df5f4e8ae84b651a2156d11a2253c8919ad2a9d586b211737b44344f3619e8a293a5109321d3a65085d5c5b499227958ce44a8c12769f2acde1d4b909f128ea7d256c213e55972912aa9512a13b8c8e26d1191e6ba4ecdb8b3ea4d6321)
(br 134
(k 7 10 0x9109397b040b685294f24ad44ad835c8d2a97d1448a8a2cd821524c52351035dfed62ef23add167a304559774597860c742aa625ecd723a5ccca592a45c2daad8532f52da468a2225ea560d57125166339)
(k 8 13 0x554a2a72ab1561454991655a745bb05a25cd2c5167251521aa9215c864d14c10954e8f33968cdc3f8c91435d4ca79998c8ccea214a799ca433114b81c64596324648c8afc4666a9ae91947410b1998a3b032222ae3b33a891d123b5c6409558a163a88ccc56e62246528ec0e8a091a2e91aa95448a9488955294f234545489f452a46133556b7318896126698aac41aee2ea11330d1b5d14999e435a8e918b862666798ea56722e45c89c9e450a9658aa4cb650b9c5836922107952b7312aa85262ba913522d34d444da6509f29b8f1568ba5991322b9ad954fb55091dfd32264bca32911922fe998caa4fa56c9912215b42eeea5974da8350d1432942286ea2c2555d6aa2167d155bac5d2265463c6bcae3455532286721322651795b09542aa7247533753ca56433d)))))
(br 82
(br 96
(k 7 10 0x9b13b2d9362da5b2672dbaa552f0fe4ee5f3704aa4d1640c935244988746b453612a45d2e6f1d0939188bcb437a4e8e42d034b881a1c99a5b112068b9c4499361525bc89f496a4626c93a387b4ba55621f49b0874d91c4550f4f1272397c948b92925a42d2687a58bb22c93137290933e92a52d334da1e5f0d)
(k 8 11 0x951433d10e4bc50a1e2a852440ff338a9150baa67154293e5eb311742d3a26e3ab112a42c7b4f9464d89b45c27536878e8206874dc5c4d92d3893d2c4fb1113f0b0a59c53125f1196c355245c96c448883e94b38aa4889b65b0d22242a5b1d0f259c45d3650cf50e4a8891131121a7151c5556c9081da5521630b44488cbc42f62a090b596233d96899a1445c0c4bed6a59512c6861574b98cb63a53c0b685c8a9f694cc22cb3aae8622e4cc628524a3455142d3d239ea1c3441f9864a0dad10fe4b98492952228e93a444584853886eca2a27d2232d10b4344a8e2ab9))
(k 8 13 0x2053113342a5aab0ca494fa5252ab128a1629ba18b720624d034d976b1929494b5038cb04515621754e68ab14982f725a2ac606d10715b9622ec7599895496921fe0610a1ae96b710a4c6eab196ae45088e9847714281cf56e1ec2aa858210aa11ac9bad6ad9ed0b11a0db4d16e7615551282619681ad8436d35425845563a81102a142aad7207b51ae44dcd64240aa519ba14f685adc3690a214a1c7450a866d5192d214a19eaad921dc7b2acbb25e10b254ab0410b6b35843cd43f946853dae421777095358513da156e095a49a440a14a15583da5445a1c358f6b716550a8d72c94ec544e84286b3b86b42d2622e979ed66951493b94b1f50e978850d6931dd2a9d60851adc88a5aa90a38a8a5aa5493b93107d5bb065a9d0f29c9395589fa66a5adc91d5cee0ab2a4e3410872756ec196a55930d)))
(br 104
(br 134
(br 94
(br 133
(k 8 11 0x1519ec54a68ad534add867b21041a9498a7c62926d213e835a80bddd6153e422ab7504fda6b6839ccbc9489398841852a0d5fadca498ada2d6ff1d9c893089af88b8eaac629069f172979392a841568a6e5662a590d2c9c8ab2d224ebf21a68932ae9e0434ea4cee14ab70d64e9390ed4a930a61449d3589119c8f3189323c76abbd84eaec2b498a967293a987d14a89139979912e74b909c49895b251314489d1fc8552844521b98aaa5454b794b166ff3121a0d3f33)
(br 93
(k 7 11 0x2b9164a44cea67f6081e67a9995d6630484acd1a48c90a7e486665747909122426425cc246eb5b9797490c1526ad048cfcbe4483ca131d9180769fa3cf25113f979264751e5f11a56e5e8999aacb4879a88bc91e79106879c8456fea6cf52f9193954443e732f9982f9829117543ad5330c12250298ce6969d)
(k 8 14 0x97106930b991ab627293a59ac52e3a52e328b2ac5453e085b5accd622f510d6c2a2f39558750d627e9655da43586ba5956891314f877358274cb8122e6ba5825cd612e6bd198d1755ce527330de2decd4592e0fe8316c8b4f95f1225accd561069f16f566b64cc2964b99dbd594b9ac0fe9fa5a2ca5a66ab4e9372be4251a117d59ad8b99aacb2a6e48446c0e4625e11a97da7373f2629f99d6c25ca559c12e9d25e8d0625e5d2eacd9b93f19a20a3aa451a979ac9fa5e8badd2d272927e2ca930932b893ada2e6e25ead9ac24365afaae4625e9703facd4a4c53e24c9719a97a74d75b07990921348754f94f15bb2ca4adce65eab99c549985f4e820a91216469f10949894a4d3a6bad89d13a9721290a7c2f884a14234be9149899927514e9ae96c5)))
(br 129
(k 8 14 0x1152a435ab4315155692120a1133f43ca40f73790c556a9b27e91843ad44fc486b7372bacc27e874da7415f478e35b136adcfcbb8ba66cdd82939485ccfc48e833d1374fe52cd2461269b1377b1299cd6e6f218a9314f53f31b37094cfe0a0cd41d2c4493d4dccdcfe535b499ec9089fb060a9b628cd4f413994d6d8229b3162d2e16a511615c7b528cd06d45ab5260f69f81f4f75b9ba962a2ff5b55c56d26106750ea9354854ca420d5b949fc20e827552d2e16b7)
(br 136
(k 7 11 0x8d11a8726e0875b12ea513e0f72152a6cbb9fb143796f5d422c9f41d6e730b11d294c55486255264973731e56a2ac55d6c5156192953b689cdb4d3d8eb76913d296ba60855d04aecf56a176831536da2dce5e192a904da25564fad44995657c6d1261558a750c962c9536282afd743194d4fdce16a59084a54a9f0c14f8d655a4c1267116e5a53e8352c2d9b33)
(br 73
(br 185
(k 6 10 0x10b8eb14ad053643331361c616a960890a2445e6626c534caa0c2e42a962a9428333b4a328482fcfd76ab0ad2f82eab6a685866aad2107554c7666b7)
(br 171
(k 8 11 0x92ca46682da63292eb149093625d9a2b694a669b0ba66c2d82ad2165053918b8592116d373310b56d1e2675b3884fccd37296084dd4c66a7c0f7534dcfc4f427f3769949692166515d2dd05532162a9448cde266514b9292730b2d22d3299fcccbe05f38a7448cde4e5050b3212fab576ab089304ab03bca4d22eb293aaa59a05b60a7c3c8d6a946842a465126e92a0a4dd25949b4998a5a666d266915585497456e43055d9238597d5ab7)
(k 8 12 0x8d0ad96cbac50a92e894c15822a492ab72966ab494826e66a90ad9c49b978714388f66ca5821b45498333032d746d54c84149120b7411362d94552872663d892ca52185b358aa52d203698712650dac5933ad97c390c24dd25b49a65205f38a748cab576ab0c10beab0ba4a4ca2c26b0e35d3aaa59a07160a7c3c93335aa51a169408a2cd0e51906d9088ad0456ed329669a43a832ccc94c84ba42d3335aa55ab7)))
(k 7 9 0xd6a92b42d4a962a6c121adb1646246c526e662244ce432385a7c4742d697414e44a51291cce16b708d54816e83334f90b52899ab4b311a0d65da355242d3eb71525ca662de160b7449732f8aa96ca85)))))
(br 130
(br 146
(br 98
(k 8 11 0x12e7909781c2456cf24ed471592ed6cf6b511e498794b8932369784af40e33b918790d61dcf66d9f8ada326d1e6420790f62d9b6475b849214241ed6b3f109037a4e12ad36cc5360499eeae0f64d36cfc54c1ce8703ad881da6370913bb2a8e27e1ee779b0da2f4f293adc852eb12069f82460623c919fd6cf62449492960c0d219d92102ca4e7e19c41a4e067b12181c6d2e29a6d06d53eb653e52c14da944a426d5b69608499ed3b2f522193111362d8768b87bb7ced6a62d5b0ee49a6c6099226c8ce2e8e164c9adcee4205badc8e12244589dc122b5b4a7aa3cec848a548af6369f)
(k 8 14 0x779de3426da55acd31613eb2d5eb611e3882f614d49b9db0408b52ab59a29583030b74690356c244a8955581e4b63d90a772545ec6d3e46c2346dada8f3f0adcfd5d13f50cdb6994c0d364fc24c774b96a079526b693818b58dd444fd265285a4b2b346ca59a16d9fa627909338b348c89fc6c5eebf3ba4d1e42111526b625d372f0ab9b48d036d5d5a494d8b355d0ca1a8e4f5292a697b4890a5d0328ea9d26b71b28656d5f0855e99b69066d26b75743ea32384ac45689fad41b51e49ab4a89269da5556056cda9356c845965e2ce3691c2562544a4cbc59c2459c3d3f16a56e433b2fe526b69f854cb3add2613230c15693d2ad1e2b5224ac6d7abb))
(br 152
(br 138
(k 8 12 0x1b38eab69b1265ed37470cdad4cd8c09b52745adcfc9e89fa7d6b13e12ab127ece935e82d35bcd842a96d6bd1fca484a55ab725ebdada4d1623a1927f12a43c953bac55b4914a1fd622c50e2c4970314a29252836e252a491492492aad58a4d3612a44af44a9621b57a9355d0c4496a29464a54baba8589938142858b14526f6a5888adc3c87a14c4ada326b6143c4a24c94adbc368b5294ba5b55f42da67a1275103ca4cbb0eefe952226757b43d0b491761d8ab4bc9f2c6de52567a185251369485275b5e8952beaadb49496f4fd21648b39b4bb17c484da3bb4d6c5fd6f298795d94f2d3652cb6d36d255b3b)
(br 98
(k 7 10 0x48c52cf4bd206255621ed3eb515a26cad09a8ea64b6ca54ac113e4f57544562103948125266b91d6c4a449c8eb64d11e4b9265f56c240a4a6562798e84ce341e677755e94f0bb2bd4d232ea5fcaf3bb294b29b3b276bd13629a9b9dc0e8e09b24d6124ac406da9a95274d13626cee4249949ab42ec2da7f362ec9fac87915a6d49af6b721)
(k 8 12 0x2124ed5b60ab456d8215b5b84af4111a2cf56a2d49d84dadb04b6971adc257a891172495ba894b56e7a224ada6c54592955a8b504d2b6b34caf4092994a8995e84a895369fc4ec762fa9d8ed17a49e55b4790852d5b9ea148885b1266b42af48b84d89b59c5e8e40c36d6e52ad84ac410a994a890a12935688f05f4792142526ad030c85269da555656c9e9268515390951265099e9218ea5415b4c9e42b67336a4e422b74984ab5622a224eb72116690c5c2436db98dfc86b73f0bdc86b62b7219fd2cad95b878b9d4422526ac86154ef35b90cec2a6a48f6a2bf82c5263b2cc5ee4353adc8d7abb)))
(br 164
(k 8 12 0x33446d3e0859da7d2613b4fd1428a9f8d88f516767f56c5423c8a9a449add5a22a88aaca293d91a2aad27a11d32b35eaec0f29338932484909211213c8db698aeb48ad155a48c3f87124cb71513e9a93b17b514f64745428855d4918714ba64545332909f9c52e59d1c2b4714b87149c559ab108a954fa489761029f031a5d7a454974f85ea5c9f13eb44557a4fa3d5a1fc930ad8aa6c668909344e88a5d62c5)
(k 8 13 0x9ec8c62962b788f5d9152438b5cd273b0ad6088527a6d0ad498851b53323094b34853b842a4d5a9758827e8558a4c9913249ab49b5d84dad4a79033389727ede0de5b93f3b49ab62a05eaed568f0ad58a5c559094a49d93b55c555a06d91a14456762ae6d91ab562932fdb46089089f97da4b32db3f16a48d9a3349daccca92fb4cfc62f622d2cd4cc8eda336ff514a5622d57517a4113e10b3b4995c4fe0609356a6c36a14a2893668499362f3e989214dab19ddb413ead136b10ad2c642939ddfe2a710219d49f23649af62a08d9ed3eb56297683))))
(br 136
(br 146
(br 98
(k 7 11 0x2344baa442e12bd051cd2cd3f94919a334bb2936847ceca08cdb4c2d52334bd9ed2e18223d52870a93a8db214da944662e4c4a3c5616174454baa3e2e762147112984a340f67f28e7336a86b6129508ee08d49cccd75b2b73b4b9214243a921425192d4db3d4745aa3536b1147c594dad82a56b3f48536127370eab4a6e6607b66d6c56d2f3306950858b250b152d23a8e3219d8a3c54a3c8498cce169f)
(br 102
(k 8 11 0x17aa12764ec9dd24d256c37cee52a5041d1d334f8d70b09aa854a0da60aa56e10950c541253542543295ea4ca984ba3462e7e87558972528acdc297124b93f2bf15e994c3f95fa389751efe22a4b9fd479bacc5767e8a81b94a7f5984fa1c8d2c84ced35d07f59d1f1b8b9d8a128f15858309fc2c9ec5a8b425c935096946ca410b694f8970b73712f6949af44f92e0e7690e74149a1c126712850e0bb3346aaeb6b1)
(k 8 13 0x4f4b727a4f6769f28e27eba751214cd3e2668aa7ceb0b14227e8f55aec9f8ee1c53e5084395d8a88ea1e626d137adaa662cad9b48d2b28acf6767b4dac49d95d536422775d978a0b267a2baa6c845ccf4fe16e871825bc842e67a054da643334beba45454c868e758585a49b36a1d264dc24ebf3305a89ed7d299bc0eb67b13e0e24fd6d264f427eb6933d955284add74485433d1dcec3d90e4f9270b02536d509b62a2ba9eca49ea3a46b256a23a3691d1b4928754a6d62a5182a48c13ca5211aab133978a39d53da9a857612f64a9487a5ec116997c2452c861610b3b27a9d8ab24355a3c2c172859d95585cbe2a1669f084cc4da214792862a931564849bab7159da5d62bd)))
(br 155
(br 153
(k 7 10 0x90a7c34f714fdac19b714f9159fa4c2d56213d3fac49087d58ad62a0ba8e820d4b3d50c8412c933395b474b522f153fac58a9b0b18e859a5c4fcbe936684f89758af490962b511e588bd92e5f49b362aab16223c9b8e98a1153ccf42663b2114205f9fa2f1549ac57abb)
(br 157
(k 8 11 0x51e8acd16a336ae232b1a2cf4336521fcb9acd5b9ec3c13f8d62858b368e0b166d1cad99b299a826c97abb14c2acc5e84c96ab16690354c1ee8e9f62d6e7b2103fa6c44a4c4d93e7d192485133d5894d2b6b1836b268b3d5a849ac4589f54d2c62c68a51d5b57e433d528854d5212ab2f1760ed3e1fd2e1125717d26b15e824cf6a095b2e6ade1ca3ab6594fe345a8fa294d251d29143494fcd411cfe16356c767f4f92e1e43e8e3491432949ac59b15)
(k 7 11 0x2431d15fad81febe8bad5373d1622433521290d6c9c8b590cf57abb0b14d8adb367e5a55b4f61251c16293afd6c8e8afd6e7a9b2ee42c522a04bc1927154d8b328e4db1433466eed260fab14dc56f64a44f652cd12152945588b12426693d58a4cf64841ecb190cf536c516647857458b14d8b70c12f64266a9494936b149824d9b290d1d9c66e7ebf213dc56b703)))
(br 140
(k 6 9 0x10b2c51d12912f60c2e6a4e4b59eaf411b9a871a2d1c25d669fcf5622771b26ac185b3427e2ab3597c6d0613fa2aa458b3466b0692c5)
(k 8 13 0x2c4c102d37b2765cd9eda6d10f1d5882d285878adda49336d751d978adce42e4613f82ee250a899ec5458a9a2167a09b36cbc22f33418afce427cb1226dec9ad844a95733d8a85dae63ab514a277492764b97d6215b49936b1a2a9a8e8a50b52ea0c5894a295076d0b14285f448499362fac4da32413f8164c5458c24bb5b9eb148aaa615b498558fe93a3c5616316b223a4266a5548509dd24b9aa9e426a3bad879a4a862b750b59a824e765f2e62b675891d10985cd48d90f5c8a15550b167b4ceeb715978aface1422ba26e7090798a88a9e672b908acecbe1e48aa25722676b04fd755399c2c1e6a71b41dfc0b7e05921849f9e712898a89f2a689848455426110f8a9e672284c90b14f942792be418a129712895ad6e7abd))))
(br 146
(br 94
(k 8 14 0x1432ac4dc4fda686336475b2d2c782dd0eca04ae0ef68b2ad239789f0a12551691cbd26117431472553f1b3fc5448d3e48cd62348eaa66328425e424aa7e36c5021487234f836a72a126e91a552612e28b030368cc37c19dd2723358a114516d0a19b54ed2b33fa7c91a4256ca9dbc0cce635d3ed2978d84f27cb312a46c6c4a8f2118339ac93c798f27cb35652fadc8d56b121e1d50fb28c112250ace362cc23167831263596605996ef749adcbc1e8b48eca4d4cb3add6646bb0a3a4d4225e9325e755586d04fd6e5f6914997a9f0f98897abf7b09f2865f698a84aab44396590893668499b65ea1608abce535095558514fe0c24cf24766acd06ba494910a9327eb6a7cbe470b)
(k 8 14 0xdb6507f2e8b753606c910b9a82cceb3558891adc28f534d956b1021563354be4660c2eae23424d56b1a490b3244f4ea06536a4c26cda0de9b599fc4da369794ac606ad0ab2de1628448e171d091c2d6e8d4989710b38a4c2160d703ad945264bd7c4984b89f1dd275bab89ba4e072912385891a4c97ada1c4b8599cc4fa1d4249aad62cd12946891c75522ae754a55a48c4ba06ad64842c8c21c8585a36510fe1d487429ecaf8a4c8e162073715d3891b230514af03145369de466b14991c2c1cc3ba343faf8819b6527bada4c1b5423b8a2c0cd629f034a6369714346e062526d2b662253038a8970ea1b6523b0a20f7033aa52731151b67a1033aa5d5a49ada6d62c5))
(br 155
(k 8 14 0x94a4c979731172ae87492be1d6e21fe53035897323a2ed8391d25034ac542aa9aa7d26819492dc0daad49aae2a1294996c948add5d494f9534b91552c94d6d267b1420718a8bf1749aad62cd0ea2b6754749a83dd2d2729ab91da4825d36ad64827b5b819ec1eeae45e929f28e0eebe8b9150454a38981d7d29094c0c767bad8949ee96932628a84a6b73d249150ea94d6d5a13d81a5c9acc4a48e61fe0715baa6d62c508d8184a62b03588454ae418573fa856645491d5d3e12e7f2428e97562a5293a59350285272fbd8476f6cda497781c55164bc892ea3685eb111258d1c8ba521e46345c45d0e2a935593522417d26c11698aab612715a4c8c4f6424f692123a8cd53d28e9ed27560b39ac851db9d4d76bd)
(br 152
(k 8 13 0x36a7ab10fe4f4b29b562c925e949920be50dcc9ad2494c0d62ad05090b3d2b6ad649035d45f492bad1417535bad74ad8a79b44987a850954d9265dc48b29b42553649976eb3d09b8b80da93adc0e52ad58b14508950a246d7dbaac50a0daa12455a52c85c845686a5d0d6438ba43d6285182488a8c2c46d3ec51264bac50b6914f18b4b85c64348ba242ad0b1328ba4a46b753084aaec2e95ab12a8bb4a582a19a84861642cb1ba862a845f2bdfc2a85697d8a27c8b97d0a2843cb252b6d21625d62b905d5274743e4250d0f9487938e67085baa6a62dbd438dd6e7a4d55f2377d10a284db690fe950bdade7f85a363371ba1d9c45efa2b67f9acf436a8a25c42879216ea59cdb5bb4cbe2abd)
(k 7 9 0x2073d26b0b25e4bd9258c5424e3a4f4a397f85cd49ac5562cd04b95a24c9742d2562c510a5989ad1c8d91bc7cf52e2cd4b48d764f49ed94ab949a5949a794960cd61626b1b1352b693236294d28b4750cbf8fe59c58d0e373529ea194f50d9b2313e5ccbe2abd)))))))
(br 102
(br 134
(br 133
(br 153
(k 7 12 0x3bab40ee63358c89dceaa9088b14c6a518218d064e8494d6b90ea8354af4223532244952e77548bd222254ad608a7aa4c1d198c5a6caaf97a17aa9889835352a4c20ea613a64c54eeb7111a2893a785eae4c9446f6ab032c44445296296f69097b4a472554941141b9aae14a4baf69e7f17a8964852d7a8915b2505e8ecc62da55829f)
(k 8 12 0xad5d561adca40c93bd6e528e94f081adca5195ece43254a0ff572334560cb4949413897756d5a2952960852cb4c089352d06fe14a948bd64cf460cb6c225c94992891829315b4baf673210514cb113254a13f73b4945608a909a94b0432ed6a7ab69d15b41a267212e83020d7aa5548949b582932963052604fd2eb6835ea248889497331aa52632c52b05114fb16422f4a7a8ac1090a0d7ac98acbc4f88943903648cbcb4ab8ad2a5264fc0e52316bd0bfd5d6e4fc0e32196ad8bd64cf423a5eaa4c99e92d2a6cba0dfc2b74ba0d5c13f4bad8bda7cbe4323))
(br 98
(k 7 10 0x1eccb0558184f6528f096996221c432a0e429365aa411e4aa4cf62526525256a4d96c1032b04948c116994aa6660cac1252a99196eb6252a9081a4b044a5827ba5832894a04851fd5ac122223c81608949954a102652528f91aa5969f)
(br 138
(k 7 9 0x2c25aa8b3f126bd9964a4a792956c96b73716e5e875204ab2ca97af57215b40a7c2b52930a9435996bd60828cd76b0bd35aac27d7a27e075b64c8c2052d359564857a112225269f13a2757a6b60844a7c5b8bbd2541b59ac3aaad9333)
(k 8 12 0x5eae44b682c908e9ad7a0eeb727c0ee878e91d5e9ad8252cc0af43589155d2452e5a22e6b3bd059214b4147455a4a2c34b2aecabd04f8d6bd2ad5311044af53e2f4d668c42e2c474ee6ba5b05273315a0aba7ccea227aa513eada08ad03bb234b26a449295b41648928a341244244eec9122bd5c8b5ccc1dd6e4585cd2cf74f157818652e6971908b0fecb4fab582040af51e4f5194185ecfcee2dc9192e52af4ca0bf4b48c65a7d5aa902da7d4b4651e2f4a5adcee116a556b052613f834fc1672d3f8bd3586b0d73f81937556676b16616d3e127650c14f96e6620a52d253d2c33f4de075b13f524b9c585ada53f9b961304b095a7513e97d5456cae60a5f050bd54a9516060aded656ec365358a517224d024fceeb7106415829f3dd2d1329))))
(br 132
(br 140
(k 8 13 0xa95542ce722f4b3978a4e5c28e93392934391c1455566169417062147db8d250391c94ac88dad29f4b85bca0a24c19fd974317ac9c6d673d12e2cc26e858207697236b3bb84baccb5c0c4f97b4bb4d1ca58ee24c9754849646b1236b4cf49291b306eeb4d1d3ec50bbab2a106d8d93991ac57a142bd2accb0ab32d3e32d7b230db1b9a82c57aa12f64593719b5acff43659472f66d8da7e071508eac64a18d8116215558d5e4a41856d5d4f65a7c0fea1c0af66a17196ac44f69b25099123a7f0cc6099a7c8f03350c925a99a58734fd564214b48d32b729691a4c3a97a27b4f9294d28f154192365a7e070b)
(br 146
(k 8 14 0x1429f9bc0c548306862f6b7035082f543038aa4c12d90af52e246a95b84a972bd13591aa5562f4b725a4d54f91a7cfe2ac43f12a3826d4d214baf414251ebe6da68ad91aa45e82857a8d0a15e9069e56b05270b12912920b3534ab5823048ec8d52c501ad299bd6d0b1dd26287052868726f2903f92642c155a48cfa4a40db29ada5d2350cd42852e60c853e087a78eec148d525ec53d153ea7c4f477da9422bb4f32a4c5c823ab70b50a5d7a0ca7b1299b85b91b2c64456d253e50a14215568da5c3d956292ab1e44d543299ea3566b1)
(k 8 11 0x4baf67b35081aa8a59969f9aab452e0627b03194569d53e890b39e840d673d23a25ca9ace7a85ba8196898ba7c4f70654e8eadaceaa1475569e2cd5b9ea8440cb3a78b39eae4ad8b39e8659fc8194ab66ab115a9e8935489713d9a96c27a3b589ec94929919824849e95b35adb2d3ec523a1962c556ad9a8bd5242b526ab06749b2e2e6045e95565c5c45c4fa2e93d58bd07f2b53ecb162abc1d264624c0adc19fd3ecb1630f624c3da7eeb9f3f82049e9b5629315a9fb4d6c4989327cb627d962c440a8e9f3ddee0715)))
(br 140
(br 138
(k 6 10 0x9d04ecd52165a7c4f93abd24213e895e841a7e06c90933e89dc859616928cd20e33b3bd24a48a1ced3e1474944b2d6607d9cd242929f44b2c5553f499c57a24610f29a1a7c286719da4e06b1)
(k 8 14 0x4ed822467e4ed3f4989d926c113b5193b49cfe2e09dc858204d3dd25259f9dc525251793b499252863dd26467d13221455e724da48a340d2165a253e48c32e763e83fb2d129f0aacec2424d9da25825a6462ae7e9311b4ef1e24c5f44a5d7a0febd5b481c942142ba253e4eb2c0d525489254e8970fe9d38995215124bcb0a221dcec9dc5c2b8d67b3ed2566b1065ab5321123fb2d824ec40c4e50344b042bcfd264baf42929707f24d96c15689281dd247a7b3e84ec9b4909312f2a486fe4eed2cb44a7c62d214fe760ae9127e060f69f25c3ec4636b358d1c608b15983bac43ba257a22222345a4ac44182c6de49cee4a55c1b56345a4a7c286b18d892ac6d288af67e27f1b0609676f9d8b7927251276d5267f8b092da6762dc58a4e7f6716227ca5a4e7e274915989317acb60d0e0729))
(k 8 13 0x15ac929e26a9f0691b53e9356b04528949a449856ca53ea560b143c8889dc8893f15b21a4a7eb61f44853f3e83f8fb2156a7c34aada48cb0ca56dec48c8672b3a38b3272693242eaadcfd233e87d5e91b1f43ca726559d8415b326c93d9f53e485674f0cb8b8c5e5c40cf75b9f93927f218d9dea20f73f09da4cef0313b27ebd2860da939fc0cee5bd3f16f9fa0761599941dc939f83b9973504d48b0349598910ee1de769381ab652b1))))
(br 100
(br 130
(br 134
(k 7 10 0x272bd17a6593f48d4b96cc460c9bc596fb596930b39ad94956c22d495ecbe9625b492435b918609847725a4c54956e7f4b27e4c4b256e97234eca432c26e233f03da7c4c529ada6e7f035a9310ad528a588848d966d98cf4a596a88ca65a296a323a98ab460e97290c2b2cbd97826ea79b9fd6e42c5)
(br 140
(k 8 14 0x27f1727e4e5224fe62bd055ad465b057a13d9faf452d6a2d4c222427c49516b7b79313fd0cef034eca42744fe77471368e93a4fe7a778b84ea7a4ed31a3ce4196ada3c844942167aa8d2457c19114f42769351b78b985bc5cee8f3f4f91d1259f89a9d12e182989353f4fd1c5a9254eca606b10b1162ad1469da48197471fd5b3b90838a7cad06d559492ad2e0fe852426d4fa2442982305454c5129d5e858ab430c94ac55a9b143568ad5886d0da21506bd0daad44a7c5a8c22de2c5313fd0cee2626d16e26ad6fe9d81c544449d0f6b592915a48ad03fcecee65a7e4228f21121a4cfe2e4748aa42ad1364953eb581824b514ea5c41a764849149490a0e364549d65a7d7ac5)
(br 146
(k 8 13 0x7da4d445e8778190356ca432ea227e9d15b298189d4b448a5a1dd2d4ed2413f4293b9781c7454d3690d1c5452248ca59ccf52a214a525416b6f1fd2b1d12a9d0772182d4875b3d87b16a9b529f4568ad81ca4a993b5291b316a4d6e7f3d0a53e95a096e1676a525a6598b243759db062e0f78b46c65511ad85b2c24d9ef173b9fd1d3eb12a216556a5c2b52e25c3dad460e7e989211f6b6b14d9de065452d25b3112e212b14dc0c14a518be9e0c3adad4b13b8b115b3dad4a54dc852a16b2d0ad4e9224c56b030ee4d93a1444a9ed6b3f0569841deb6b53e83d9f523214f88d8909e55a4ea5c1f6124e93b2c31b48a7d7ac5)
(br 98
(k 8 11 0x52d1114756e771516226d5a2962d5971d15b5a94b4d2caa3cb52a4bca8ab72314a6468e566b73b4fc8412da8869a3d4d3625aa3d4d436585cede772cea3a6cb39154fede485934fe8e9f9dc5c0ee8e89528e6d96ac42592335ab52e5c5210a2ad15a48ac44555a812c25a94a954d9094742a93b36cb41fcda4893aa52764d8249fd96ad15b296adea4920e3711b495be871302959dad53f03025cec2f93a6b4b92352c1fc962c290a44b73b0da5dc994eb2d3ebd)
(br 88
(k 7 10 0x56ca3ab73b444a5c7409a658cb6150347568a9c7454e8f2d4ac8428ea32a232d49a3a6ea6545472accba18a8dbc5692a2abd13739b2939505b328ffa14fd1e771713e13e852965a0b665a7c3691d4dad4269498e8daa53884283bce53b491898a9b45e6fa26f2e50d4f8a97f0439253753a3c752a1364bb050909b3ba121029b13ecbcac543792e0fe9b4fd1d5b03)
(k 8 11 0x9f5e95b0314a4da8e2b41376ba4c5c4f8ad5acee2dead25c0e8613ebd1469ea545186d5241b6eb9306db4a7a414fab676149ad855dbd5b5ecfc65885156bd2d2ada4c5c9096fdb84dc86be06d4fab442af6933b026d6a2d96897071369069f5e89f13b22d3f4956c0d13150a993ecb8b90f948bd197172933b16a2d465906bd258b53bc0e2a4555b0a192c17ccba19de2b030451b5962869dd24a1b2e2b175693f1964eccb45c5c9f9478b9179d86b13bbc96e26d6a7781c552a9d))))))
(br 98
(k 8 12 0x2649292581ac442e422970b81881d2e6e52e1a296bd40c54c97c2d7a48607250fe97c36d209f2ca88d4e421373781c944a60697c36b69719640eb68e8cb4dd1d8c84fa5c4f8cb56eb297d4c252b1a28b14fc0e4a12d5ca8c2b945504d6a9282a5ca416c4b9ad5256d6e1b231438b89512950e4a27e6eb18194186c54918afcf42175f9ed95422ca85d14b2cf5962e2b29b65a2a69b2decb0889973da9c6e2e12958d1458d741b4fe4d9210dab14bab412e375893251e2f2d8181ed2a35b2eb913e4b91ead0a5eacd652ede4a6b6a98689189e95eb685aa48590b3b851e42a5c2e0627b1b0c70ba9a5c429521072f123211221dd0a9528839c6c3b8e70b4b8912b420cbaa136a7d7b31)
(k 8 12 0x102ab2b4a1c5c4952b032822b48129eadd06470d0954f84aa04c1568a3283598694317b1b8b827ca15ea1c9896e204a146856dd57295819fca2a624954b05d3049ecc65a3064b21568a2c8497a7a7524260a464be2a6b1654aa2a52d2125b539e84ad2ca594b90cf42565e81c54d731246244a9cf52f0a1b4ab7214b86092213f31b3a7a9518298c84fe4f441cbd0318b56d2f2135c957b0b28650e6215f92a623781865c944c52b2d26e26f156592396c5c85a528e92946426e6d94cc62a1d4a193f2992c0d5ab1)))
(br 140
(k 8 12 0xad15a488834c9dc44890a643691b3a8810373ba74849b41766a909fd96c156947183255aa7c4f5215688d93d56c25224841071b32d3f0913f26248a0ccba8a7532bd1264862e22a935e9032475d4f41ad1117e7ebd1354bed21434cd46470911b4ee8e132bda8c84b093b56c56924848dc244f93b81b0481881d3e372309f26d6a9081ecfa9f2f5233f928a5c248b87f51e069b08aa46775e943297218ba4c91a2a909312ab09454fe2b51d60a7d96b1)
(br 152
(br 88
(br 94
(k 6 9 0x10918128984659b4fe16d229f0fe24265a2456c24da16c91929a59ad220a2369dc28a642891243cda224778a9c4f29324624c2992e7612d2eb213b95b81c8cd697)
(br 79
(k 7 12 0x4549fa2b29092a7e9b60a2a69088cee2a90a248ba86cb8711270b090659a9092652a32cdb3d0d24c8994d851d3321658c1486971d196ad9324ed5b224da124349862a40d4904d1fcda9b1233fb2e125a4b49a4908cb04d4d9969336c241b5968960ab427f47a99254fe861475350d236592115152c8e960959fa2490a66772d)
(k 8 12 0x26c52512930f31d0773c926ad2a22641e526cb26ea632e8605461e57b9dbc9b27a56a5a939d8476929b40c5ca7a96144fead84b6466b0c2474a27f4b855474608ad8ed22ad0c12455a969352625c94b04608cdd6e2a30526ad4087b125258f67f24a25a4d3d9aca3923a597f22b439d89487932913614f491894c8c670511d9294249a7735ab6b6930de1fd265d52932e1cd26a3d243d953a18771fd275b1d88bc241e75b214b44a64a223472435b24db49a28e4b1ed969b36c0c4d41ec929b849151fd121038ae248bc2484a667a18207b5190a663a31a7f07a1fd4a9b212878fe931364c89da6cff1709fe2509b2860a4a9ba3c865a95)))
(k 8 13 0x2b64dc0c9fa5a9f13e911175190356865ab53e14b3597665ab57a2b49f036a4cbb56af5220eead1670fe4b9255a9f2ce878cb4faf53309088a773f09badc0c921ec489343b26c4095b869c4d256c3d89093536954c9692d33f454658ba32ce30909086d249bd96890e644909456f212c9b252cbc9881a6ccb2788f2248b9fc826956892cfcadc342053649813656a4cdb5b25a8ed1d1f030dcc86a60db0d1260f66d4dc0ed27908ea6d0253c8ea5a9b4aa644ed119fa1a2b43d9025a53e9b81ca54ac1))
(k 8 13 0x9f27e81d442f693212362b49fad90327c8d95b56af647092920ee8daf421c919f8772ba9fa6e06b59489b1dc1b6b65eda4b28bd4ee7e1e44eec26d2f427e6dd6ab6b7499082f69f1b1038d92f1495ea071b4bd6c24d961e52da484fd6d5a28624d96526b6bd40e9f2384ac44a94115a0f75b4a4ad9bd361ad5b0d6972124fd3b94a4cef03093a795b4da55624b5212b49a935b484fed29b889a45a676585515a4ab8e24eec2691a94d8a67e48c1612dd5eb73b2df4315a1053626b8115a469a6c33f81ca46594325471a793611b819973556c253ec115b137252b7599f852d46062b665ca413f81d6e52b52825052128234d46d226c97d2c9fa5b2394a95830d)))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 89) (hq (90, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 98) (hq (99, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide)))) (redAt (p := 107) (hq (108, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2.result
