import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2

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
theorem closed0 : ClosedState 112 238 (0x10000000088000000000000000000000000000, 0x101140310100110000000000000000000000) :=
  (br 84
(br 136
(br 102
(br 80
(br 83
(k 6 9 0xd29746cd30930368f739229a58a830692291a1253f08d944eeb549a440f651328651396d914d2034994f6db34d6a9f)
(br 98
(k 8 13 0x246ca6507f13d908b27b3293312b41cfc4af3ac8da44dd134ad072136827e0adb1069983da746d9cb0cd22ea51194b6841cfc418b6ea1062d9c9b5039513e2269f3684997d134882fb0c69a3e89a4cd212b6199c89a7d02b506f2727b3289c9244e56dba884da24c2c9ec0654fc4cf65c4256c3b2a9b690931d89363dd5066d10e4f86997c46d8e8349a44a22369f03b0f71320d3edb1134fb4c4383b0679c92506c33491304aeeab52db216199c34e6e1ec8f2725389a7c9f95727ec74ceea90857484c72ea2b765ceada6d9ca0d0245)
(k 7 11 0x1578716d13723cd395063b0e26679c95b09b61c4c5598e133289ec5919d865f95830b4c83aacc709f9ecc227249408670de33e54125333d984a2c341a7453d1f46d060a646d069789814bca9b6273923648d3346ec623419cdb9514f898db9b91b07bbdc4f3a4fe3e459ca0d8617c273a36983bb4d2226cdb4fcdc31cda4892325cad91b379367b4fc4d6a93)))
(br 152
(k 8 11 0x6191b4d8790ab3ada596f7083264aa3a88dd8ce523c28a0c9a52d1b05f6da369111bd8b4c36d1b4888dec5a64d29656db656e36654da4c5b8515a836b4cb526875264fa46c5a8510be755bb6c4f8511066d5bb4ccaa71a658db60752d74b1f958930be3ac8c32c91a7ee25f44d88317d9775b1b6c9bab60de9fa44144db69b18cba3b4e4e36c1bd224fceacb51d2b9995b32c2895b4f9236301e922b5bacae36c5)
(br 164
(k 7 12 0x9b0c226d3a539ec5391b3d8bf1b6462667b92e8dd350717f23d7a3c25d4e0d49326c44cf6a74f93f535cb671a6898a3c86470d11b9f835516460831aa8b231ec4fc6d48a04ca0d3b8a7c25cde196819fa456a17d28f758dd6c6d9478dcfe0ac5)
(br 176
(k 7 11 0x93c4c90a7f2346c48d3d12362cfeea44c5953d62c8e42014502c59fdd48385ab15359fc8523712468d8cb25e7e1b61ed96c59984da4c8d93f5aa9c1b6d3998de47cbaa067ec548891a051b26b331b61270d6594e2fb751876962cfd07630699fa4e4fd5369865c1e6631453b4c9098a27e90e561acb91861e7e91c84c3c7e37470db266cb9f832a452ee5)
(k 8 12 0x95a6c4da464bbdc9f92e4786d11386889c346a7b4da4c234d35a96e5353f27e5b6730d05f1b56f1f097afa6a7d3a90d1f436c9baf9a6b54f9caa70937f9a647e365346511356eeb059c8534a232e7e930a6cfccb393a85384716eb67b1332dc1c9707b698a76d936b507b1d47632cee31c6d2b6a9a05365113919617bb8551b68dcfd36654fb146197e0c3b4cdd4f7b843646c312e83a6c2d25131e1acb4e827b4532df40ada7cebb512ba6e74a36915bda9372a35bbe8544de91b6c158a2fcf709bcf67e32e460cb46a0b3983a74b684f8ea65be96d82b178259)))))
(br 98
(br 134
(k 7 12 0x48c4fc4c29b638999cb1b4c58e275117ebf898c16c6a3da419691193284a2bba5a460c3bea1e5617d699872ba8861cacbf2c705b4cfc5fafe187599765fc8e8e1c4a12ca0f6d25a8c35093c9f96a30d428795c8420ab5ada0ea59074bc50a1e5609756d4dc89942269ab516a5348125f2aa114f2ceeeb48baa645470abaad45091795adc162739)
(br 158
(k 8 12 0x14d1421b6a1289b4b38a5a632bb29672477d348f41b6a12885d93f7d3e97b2e2d8d9443828526bb27efa691ecfc45eb658ca9d566205fd6eff1791841f0f5346c5ac8e7f45083a46c489f1864f27edbb8a84c884f36d42753684faab671375fce227e4514b69a7f95b88b2c8f12a124641c5f3897162542d50e244c89c1c8d9a723aa91b5c4225a69fe5542751ec84a6854eaa7536889bb3052c8db4fcd5183227573696d41436f2a48d771b66dc4d547a75448cb2b7131b70720a691054ea645b4b8c14243bdca889c4d547a75388931ec2eba1229a4b3869936870be4db6d2e7532a9d2368984993d05136ca9075c60adb34863a4c9fa36db3a9b54339)
(br 166
(k 7 11 0x99ba80db4c844eb91a29941889b4f97558549488bf27210e568734ad442848ad6a227c48d246dcc6ea09f428eb91a294404f9d723453284f976875a9f4142938d9860518da6c4e63646d42932569cb0c660844d8c7419693aace514389c843912ce2ec9f5083ae444fc95c6f3aa1b497f16b63a2945b66d)
(br 78
(k 7 12 0x5d66f33caa848dd544c9715d54222444c142b68324a85033903d9a47a1a54212bca9c48927f712894728f1b4e6aa0be870daa11952893271b2da44f93244cbf38943450491645081edb67112b91a86d269036d2bad92b91ce54281ca82a9c4a2995336d107195b641e0a415b1143452c238943695d81c4f650b6c284f68707b3894243da6562b68309295a84126ab0520bb114345408655a5337d)
(k 8 11 0x1478d947142691d66636c7512b898816da86721b65f2ab674142be46a129e46ca1aa9d64395038cd60a34f5551e3628f051b6a199836f22651351872b13e2648c5546db6a19c8aaa7391095dc646a1081509d483a6647e3705909144382fa1d764f88712c538aa9127d02061cfe62296db1ff3f38dd47529658421d764fcc67eb5131a5a6a1875b46c98dd44fad67f05b48b30b332986bf18605f1eeff1b5da1c32aaa0eb5515565f04b201132a6427c62691713295b46eaa819886852265123b8aaa8117669a4b6e8a7d)))))
(br 106
(k 8 13 0x262ab13adb1538f8798d847d0e6d91b4fd3a8395a269b1218fa262349d308634eb0d2269dca852d1b2432b27b4c2c73fa5a2624646a32369e882942554eb6d4eb7086c16b68fa0e47e3618334c9254cc6879586d13a510db051b143a34434a2710a246e0a2928746a254ebb2661e6720f34728b050886d8f232e45559e899a7212b908f3474171b8509a22490a0a2128c5d9e71bb109ea9c79a39851a44c8984f958832429c9d5a6a707569a2444aee1a13395a726da5c2726d31cb6cccf3470b218f9550c153ab3)
(br 90
(br 134
(k 7 11 0x874d89b49c4c5d8b326e26bf089151a5b962622443aee56c30a49a52f26257a58e552561538e524f3112272d24728e5b08e59893424489b969209e91296e5b09952607f1aa645f4fa8d5db2c7298621c72a56618b72a29c7baac224c39cd6e9a2b6bb1c45da260a0e55f4ca50a4c891965d57d95a9d022461cb4b4d8cacdd42930874865641e72a7348d98bba5a9c05f3b8f2555393412cbb53a251ad3)
(br 158
(k 6 9 0x6dd9cb7175a68f465a34235a6a70a10691b54339498286723d23512671362369b11a36a9da69f0713491b515213e846c6a1d468d35b97b236a2a4236cda5106d97d2624c7a3e9a542bb)
(k 8 14 0x872fc839664d19359d967d0b3dd66614e5ddd67f610e52ad2b5985dacca71a85dafcc9acecb3ed2472a262ed4e28c396ce7965a242cf497b94e4fd2330ca493fafa4f31033a7f759891f8dd144fe62a4c157627ecb04f2aae565a2465a9d023427d2564397e3517e4f8a71967d5dd84176b308769a9c6a11b72976bf06a34b2cfb490cb259ca32d768946df45d843c7d310933cacca734859b0cca4485db6c5184f9760d6d29ca4cf269508bda4ebb3e869922930a7988935997b19727169958ab93af7bf2f94b61c11e5f44dec43865a4c675fb38bf5b88f1b6b30c39be1424c7f488f361a8944262cb7b834e629b0f2b349843b4d4e69268bf14e2ed8da8d8443d247b92657d4e29d51b0a924d0cb539767d0796185356d4e11ead9567965a251b4d)))
(k 8 13 0x2cc24a36536262348986f57055afb67a494b89ccd66c318648cfa8680fe8b61c8c61acd3a1371475532c8cb3048eaa51c68c5e369a1678d2f74dba845956b3268badf459a478d3ed241fe92227697075a11ba4a274dac9651abf0d2098e2f22ab3a9130c3a698da59961a2962ce677d3e83d1447f27e0cec359ccd3a16628e9a6531a6369a63493d36ea2eb7d12f615669fe34fb490bee087bac8f2590a6ccc2e51a251acb)))))
(br 130
(br 141
(br 110
(k 8 11 0xad19647e8f4504d97965ab68a2877b2cec70936589d24d8e2257b690c732d3a32d274538dc40dabd19a5edec9accc1b5262ce9389b1e7211363a6c16789ce58e931539c98ebba2a842665968abb9f85da276715b1f2d2274fe5ee67559a84cc7f5db54a2933514c240ab69210620d36235969d085659559ca4c59eaa2c6838faed8f5114e2f451d56cb448cd31c2f936cb499531134335447d55c89120be4da4d96852aa2768e9b545a1ce57721)
(br 131
(k 8 13 0x36c61041a2549499b69114f210931c5450ad3793775b8896d9c5f97d56d0ea20bb4d94ed309b7f9760c2ad28526c39f856a7aa10e24f54214e71284a234d037123a29cbb24d5b516d8bb0bb46db450d762cf75a3cb4a4949a1c7642b50c8a8492027512866615ac3147bda6c55448dc6a34916adb27321448a3a6ad328e2b66a9b1225ab6d4ecd2865a6a6605512c8a3d9d538f88115bc0aa2590c32eefea3c7c16dc8a44a12f848d6d4e9b9f848e444e4a654cff811554e95b4e59a5a53396d466a29ccb27e5568629d7f1ee1c54efe23b432a755d993929ca3aaacbce94c5fd4796a3a7f90b1418665da5122a68b53845a9c62e05022ecbf09cb6ce2c5488aadd4baaaa4f57526755c89854f575c08bb29ee339186898a744f0e26ba199d154227265aec1f596891a661996c5266a9a9e42bd)
(br 159
(k 8 12 0x61a8461d24508c326626cc569a9e9367063849a6ef73950830347bdaa367151bfb16935b0875d98f2eca88b5b8d6c711390c344dc6b60b556dc45a98b1d2b7394992112290b54b69a654492b55d97d362735b514ad97fa2d442723343d44d673aa2c841269b5d97a15b4489b49a439566dc50743023e045f7635105ad154230d43d88a122437ad746bbbf844ab4a71c45155a515215db545e96d5d5765b47129d5ab5b882b6ceadb06932ef5309b41823e449716a8953b4e8f1f)
(k 8 13 0x44c4e53a538a129d9a3233923e9ee0447d553fd458b3505b72abfb168655469d1e3f2113d65849b162644c1974344ecf511968985eb2e87716d825a439fea2c59a853d9c4b4bd62d0c6296b1f90868e8f715448f91329c6a94347d7a71b88316ab1d1968f88332e86bda8b6c196bdb386997a62d1e3e2f45eb16872144da426d8607789a84cb498a7050a4d5a2842455a50a4ca79cb34bf97fc88aaafead2bf39a8b166a18acd51448e0496dc453967ca8c3656ff51a489b2722f264551aace59a2d255673912735162cd42ed7e1649d122c54d84da7cbb53d24f615aa3dc4b6ab3510cd16b2db88aaaff8b58c4b6cf95a8d25135b))))
(br 137
(br 156
(br 168
(k 7 12 0x32cb394faacd45394b3fc34448c2dc58ab32ce1ee6a6169e17b3da84b3893b14f7b50f644967c8dd44d72b5566831f0a61502c5968b31ec5d5126130a18a59d1387baad61b5b0aa862d6f22cd9a91d31431435bf889646a6cd6dc1c127334eaa631ccd051c2985aaa766add)
(br 184
(k 7 10 0x6242856622c45936a1acd4c0dd5796962d9e9632cbcd9c66a4c56e0ec5a18a72b683b34dd19a6757ac5a7cd448ad214ebd11dab8b21d4a120486244a9a05369ab160e50d4f0a125b79628a15e59a9b31eb6db)
(k 8 13 0x53c62acca994f9ac1c5d58a208699b6c5389275eef35b0a7a96ade144be758a56c54eb7752aea9a9e434c74d6b7690db5e8a71b6896693517a1bd9b9d62d572291276599356e97b26c53ef69dcd40cd2f6c753c4af619a4ed4e6adb8393d2f6cc89d19f0f3509da98cd19a8b0c76ea766b7930e9383ed4ef619a8b1364598e09353bda669d9ad54b3a1a336b3b6ea775ad8b3d2cb30c749b7429f35bd84d70ea2d3c334a22af8727a7f514db536dc1cb3815b7549acc8b20edba982d4a2314db7586d6f021fc9b1375b136143bfd6db7672f618f55167a1dd6b70d1559d9665bd555660e24dba1b4bd3749398e99d542757a6e8289b48d2759b79adcd742a1)))
(k 8 11 0x1454345e98b35171a1943a88b706adc686dbb4a2424d6a2d2915458ab33029ab746d8bd26acdaa8dbb193536c155adb6ece5166ba15094b34d1d1673369363c09750716595b23b696dd9c5686dab6db49167aacd6a33315a2b59a2a77547463dfd8a2b44f88956b146382052e27adb839f4639158a71b88429072d4e3891954b8db838752fe36c44a06da27c89c29158a114229c416549498adc35125120e815aab6a32d))
(br 143
(br 109
(k 8 12 0x484b688ea8d4f3f2d24fe6f4b24259890acef3532e23077128d879f95355464569c3991bdaa74718a519835996915ab56982fd2c24d6b37d1dc64f5b02fda69660c34e5f56aceb690971147c9d6c544a8d97273b0b353983a5ec67f7f166176a7518aad15472e33fa9971061b4ed22d5465ff0e5a69f3fadc1c5fcbb9f82f4e3690932f906b3185ac96da284917a159c1dfd5a71b4cfd2db882f553b4841e3d5359c9c5e97f5691d14228aa12f8c538ab76a29e6354edb3fa88bb0bbb6c1c1b6da41acc3e99a5ea264343)
(k 7 12 0x136515422965b536ad01256a5f56aeea33f066e1b3f5dc849a9452eb3154cb31596a8d55997f4d6a6a73767e2cc2ff3f6aa9ca8a86dd9084d6622b621efeada897ca88baaff51569c52161cec58c2354f4715951d87b6d44ad8a353cc4a3c86ea098efed33f0a88e25a6633fbaa9e962cd2115b9faf37515b458b1a2e9e554a79374790c1ea613c4fea290db43073fb4a5a24f0d2e33fa8d6e86d3))
(br 147
(k 7 10 0x19693c9d0ee2b32760bbb1b6d51a1cfc545662a649ab4bf893baaec58ed212769ba893a8d0e6253c2eb6398aa2a9d6c5984d89b5ad6d1263424efb6398d0da70d05d666bfb2eaa36c65d2c659474e5666ecce9e266bb139a9cfe6e1b68319a9b2a269b2c4d84dd45693076d6dcfc225962edaa1ab1d5b58ab316d2a3695db768721)
(k 8 14 0x18a9b9bcfc1262d5869b151348bd316e2db9fd0c50e7f331394d99613612662a6d873fa1c349f83169eb39d8a72cc5dcde6721292a8a720b561a4c63526bb139b8aa2db9f8a4829cd2b39fd467629c9b302a8d6c0b5adce6a226e5ace4b49773118a13944bfc4e6b6935ad458743868132a766d1c66ada53e8e29ebd27ecd9bb6c5d8499776d0b55dd25364dcb52ac5a93762aed8616b2d3349c8e210a8c66d4cb785ea24b5b6a6e2eaa8a24b54dc27b319a5e8c35d91c5e8c326e6ea4985b7431a6598bd24d563349327c6769f472eb3965816af4dd354554d39ccd415f55b78cb376ce933fc968d51bb953086ed0d67b48ff03197edd55abd1b475dcce4307)))))
(br 137
(br 64
(br 110
(k 6 11 0x519a12665195c2a7435548e4dd1e7f65bdc2b4bf598e51ca8d18e9f65a741f5960cbaaec4e232d5a890a15688f2cd9653c711369f08f42c758e93)
(br 145
(k 8 14 0x25b7161afc24d421264b513811276156843417f02adc3981ada249090d4ee9225b956da9da61fca75f99314f3b65ad49c93927291c8832a9d09d6d9b543390ea4d4569d68a27c2ab4b8b8856d9d6af2db89712af2b4e575434514a9dc5754fcb642c509da96c37284e9fe8a3147f0abdd656a7908c55556132214f21aade41fca7bca84bc96a36d422d56114379baa8a584e50fe5eef3530ff21aaeb450d6f448db8f88b274fe1b77b53e34c88915a93526b811ad50957c8dc46f577abc86f36d9caf490a5a2c683244e525b61248bf1492eb9193b15321f45c5128f15547f22b0afc1a1aac85122ab212daaacd722c518a499554484696a89274932897aa19c8509551b6a1b88931278db0c9cb080ad5722274931122d50ce41147db8889584ea28c519acb55acd)
(br 131
(k 8 11 0xad0fecb0c1ce486c38adadb0c69996a70db46d5a2cd96930355f94213990d545555b754481f6728b08d1d4facb2a6db53af44b4fa124672b5425540bf55509373906f0b72a3aab512cd17556ada272908aace68a55d4556890dd4515375b4f90c273570a19ad15861bd355995c4e55a5e8c095ab5b69212424e6f335968d6fe2d4c3d14a289ad15556f59a1e4a2a845ef2355cece4aa8915e8992ab3966c86a6c5)
(br 89
(k 7 10 0x4752edb29c4746dab58665a4cc59392730d0a7d155a5106d9c9e7224345151ead4756a28a9cb5aad0b53695b6d2431daa991224c4aea9cde4569450f220a4c3e55cbc8f220a4c977f272a886dd5ee32714eabd4e5ac5)
(br 173
(k 8 12 0x5e80a33924a740ceff9ca4d9aa129c96892171bc82fccd572d542c39c84ea1b3919119a86a86724bca8a8cd4abcb4498a64d9792846718653258bd4352d1ace6fec514e274a75e82fe46b0cbd9ca84272c350a4d9a43406d508b6724b1519a8a11b69ab3430c96bd436724d65b7f05f94511d394db6d060a3552d52210a5fd36db2fe9ccd53f27629ec2f52d38896b14b509f20d8a71ba8aa933645815add46d866d556d8d96d99d4422f7f18f5310e756287566cb55a1a60768736d86ad151869a136caf12d3ab1d361948d0ca46d55651b6b2aaa2d50b341d4835095556af43355115a5f5a8bd594caa4f6d5090da596754da1256335b751aa826d8e7596b167289)
(k 6 10 0x4da8c55e729a89f041a4e72c35089ce850d31d96cd18e618334ffa12ae29ecd96b50e552c9cd5596bd27221b3927395258a5a4c9cecc31e5b7113e259fefec5))))))
(br 75
(br 94
(k 7 10 0xe515a53ce46d8790be65a355a539bb511125384912365a7ac52568ea9c823fc3caaadb5dc628fe5d54f2337443211125fd8a6586d996892fec51e96a46a445fc63985a3a896a4acff36ca32574b1519a9b75599827eee2af3b50e477512249908c52ee3b89d30d4415d064aca61352ba0d3a14d12c314ea312fc8a0e5fd3dad89ea9c22c9aa0efe9ed6f0e4f56f5fd5791b6e72a1)
(k 8 15 0x2a2c312612103338dc6ce9365b7414c86d45261367f1ca936185987750a4d8eb5126538935689329e4219156a4ca7488a70db4188363829a7c3b8f616ce56a56a4d42cd07f6188915a45112b0889a18aaa24b3951b653c849166826ab45929a56a242893d27a799cc84334ca242243559cdfd690ca6fbc833465bfad33944a4424cdb1266d8f67a1ed358682b876339b69a1b68326d5aa109e9bd233fd864b4550aa1565a45655260f6834382d3719c969696433d1219e954b88451f46fb4cb5b671629d4638a35a8b514ecd051b2d6a2cccb6e986a214ecd4884994ecd0cb44832f073949b76428d0e56585ab2c6e8db05a5a5459ecb58b7138856b342ab15223341fe1a1fc7b1d59a0eb39474379232adc491d140ee367f9eb164299))
(br 86
(br 80
(k 8 11 0x44a8c224eeb3122930cd6a97a8b15324e6a9b123b89455c535ad8a1a6e892b89ba263e2cd26db151aa85ac1cdd18689b493536c6e92b44d2c376a2a2d577e2d4dd0bdbaa270f1b2b224e2e4ec59cafd46ab1b9a8ada24b36d84fb4c4388941b0c44ace573308d9b6cd498b8db44d73b0717fd089321f234d6291a034914da15d0d2ae44ea126b7322c53744f80b72a9f668db5b95b28d8e89126b36a8aaa4648c8ac51a622c8761a257b39)
(k 8 13 0x32ca716a30c965ba24c1996930592ff91628932d413d26c5599a4134b309e6da27220b3ae3a1aa85731f2a89669d41d59a2d5661268d6e812c6f5ad64b70de1966f4696e6daf512116931b69ace4b4a9a4c95555c673a8a32ddaa1268d5acb407765a4d6a31c936aacc2dc5bd5d3a32cff49b76c2610bd9ca5a24dba1ab2d0c56ada426a093913acb58a5ec8c0dbb4b165b0719624cb20fea38fb76e236c36c79baaf41d58b070f751b76a27112614da2b1532315aa18a49ac2645611bd320835ba25aa51b494d31411512236352d3713688926ca25847ad5032c8a369bd120b7a8a247abdaa858492930b347a656a24c4997d072cd1a91))
(br 141
(br 110
(k 6 9 0xd52642257acb07f50939908832dd9a658a147d210b8a42a134964a18509de5e2434334f5b54e3e8308fb3c758e93)
(br 131
(k 7 12 0x14226aa1ad935998c34483548daa8ab3536d4ecd0cb36d4e0b2cb49ad4508a14489ad5461ea6db53af49682d3559acb4ea4745351db4cac4b4cd9a969115956d9d4a207c2aa27efe5b22db649d4d69488a6cacac991bccd4d506d9e9d422af5420b3cb6d33312d2debbcf6ab4306ad55399a8bd4f52b30f5508b5f93f7f6d81393adbeab3d49d4e42c5)
(k 8 12 0xb3d8ca8d5413a9350861a8450a4ca76697a1679c8b4a4f39c8a84334ea5fd7b5162cd45e841a858a142c54dcac19aa7126aa8cac5c892b01d9d58b692d22c7899cd5495969aa89b13523475bca4e7391049ce58a5ee05424b4e519a5e862caca35117e5556962a44aface5ec9f55456e4e316d3399a95f31656a13dd3436c2a6c74993d6de1d8a0879cc84e54686dadc24c9bb3b1daa2f46597b510aaaf5b6a10b3ce7220a9acf919cd55422575fa8cbe9a0cd6a97a910c8d34916691a5ed441d5863352624c9b61ea62bf592dc4f4afd3586ff95a86b689)))
(br 97
(k 8 13 0x116a1242990c226e42752432b195235122d246a26421163d906930f63fd1220d268d50ce40a69b61aa108da8964167212cc75262726148512b50e29081c6722aa7191afc41e562aa8310723107079ca853a17590836cb2870f6839ca8512bd27a3a96d17b913289a883877696d9d65a1d43a97a4b06dce57a8941c12c24d1222cb4ea51a887516941cac36d0748f2a6556941d239a90da68a6a46835e85ea1a371b4eb395092323aa289e99e0e20e4699071b482ba67079588526449926aa1e4117691e9c491a1aa19c9d642c51661172338865a245c51a34971149165266928acea2e5)
(br 196
(k 7 12 0x44b1c3351bb10cb46ad417a28e45550c591cb444926ddb88629d4629babda89c4628d53289c932c50db62af6aa29d1a0d34d4741f54e8d2f56a912661674b4ac6697adb9c8bd3e826e9a932f56aa119a2cdaa474d8a34d8b55ba4e46c56ed519a4e5ab2308f2ccf63355f075381f7237127b451b65b6a630f531fe14e9b6dd5c24ee35f9ec1c4ad2d4f5aa3ac8d8a0b2adacd9ca351321)
(k 8 12 0x2d4cd292c514d115127519a6c4b565a341d7224484d18e59108b59c8b531c6399aff3dc355661663799939519395aa9ec26120e474d5598c3ce459d845bb55ba354c895795a73230bd4796707538b8b5499322a9c1c12d5395a7323629132121a314d5328a7468c518b0707749acc895aa444d8c5ad85ec8ba6c9d2627c17a6eb553f21b88930934fb34a6d4533b182766d9856ed533466a1ac59ca8411f5bb54a8b354e4f426c9f6dc9d8a0db9cb148d18e6d96ed544862e444989362a84196b5968cb18a51a88c5489ec4cc6dce542a8846d4499a72a1ada269a29cbd0a75a8a75e93d62bfc4f8bd30b6c59d6a29b374f58a93838932f49c875968c8ce52255c65dbc571969390b146d893908db9ca86460c2bd2748918e31d1a484c76aa4dbb9f)))))))
(br 131
(br 102
(br 83
(k 7 11 0x26a28e9ad54c75320c9d8f62b516a30fa24448e62ad4c9315e89a84dd1c9dcd4c7534cc5e87562c8d3ecb11f04e992368e0ea1d58a872366a1b4ad112316c27591b4c27c48a6448a42bc8911a791c86c228b1b989d58a47c612373111b34847d06514ca455a0c32111b98815e72695093f1ff1b90a0d7adb)
(br 98
(k 8 13 0x27c15a45b0cbea110e32d3e91147c885b434575689fb094526e30c9f659466209bb0cdc9c86da868da6ec22190869a1c272cb32a7d227504fb2e4628a7508bab88722c9ba2ab58632cd304d924ea11fa2a6d5ac33b890ef4554ea48ac2490a108ab524355ca8a19a8790cb553ace46d933089ad8ec4d06d8b75b439164d97d8626d96ada9a04a983ab0cee4b45aa4422c844d92db0d6c9a34c408ee10d36c39b8db0ea1574dab44d9d50290b0cbe2b7a30ef610812455a8b0a29f28aa988128ead97d8669a6d9699)
(k 8 14 0x45c8c4db6c51c555872d46c92236c332e6611acae44569649ab2b61186354ad1b986a20f26e9454ce5aad0fa124a29855b4910d1e4dda98ee4117e061aaa1b4956d441f465c36ae20c659f6676140811655a36722ac28b5b24b0cce102c35697cdd0c21399595b58492c346861957330adbcd1502266a2b0cbcaad7a8350a745567256883037936c341ce46d8ad887772b66f61ab42852d1b190d567210ca12a355568b72a146968a30fb2d2493332b51268b52eb332665ac6c1ecb4c2adbe890a9a0a651a0672c32622ab3940b2c15ea226614673551472d40ab4ea13f3db4c1649fa56833db0c29946273512732161b2d1a6a8d30672f94d4e506c30494883ece64257d4d98b2d7a89)))
(br 98
(br 144
(k 8 14 0x1934b4a195995c34236933bc74868778ea44105965fd536da7ca1a4625a451438dc770e1438ec6ca1a662ed3d22a3b2d3f8afa872da2a645d8bb3894e4ad239b891923a39238daec6da7e5a177234ae1a50e3ad5236076bb919552470d027ea691cf5b77f38848da68d8f51d2570d26628f2d919ec4ad1b9faa62468de467aaf0938d93d4b6477f539555a45a67aa12876124636e5613d438ea5b710767f9b91d139206f2790f3910491c47b6909cde4db551766da66554bb91844d0e372db69d446c91a2d22114e26f43b953cbd14208ea4e51211579488a991432cefb1388f6aa1d42ecbf578bb286a9b6cbe710bbb0945c99234585dc8f2234cbbaa904ca25c8748c38da59d0ea95a3b870bb2f9fcf21c4a70bb53de41b72229f3a0c39c9b67a1765f29c5c6c25a6aa1a661da553dea7a71ba91542bd)
(br 109
(k 8 13 0x5b44c43dbecf456a044ec5ab0c598d6fea9d445f5869e8598ad97d877f256ada7b7d8fd14368fa1868716a93568c33a8a75e8710bd2f8ad9ad6c69aa6a7248714e8914c4c1d44599873b8eda40bec3c3a7a14ea12da9e9c6d2186bd2f73d06545dc45feda810b558591b6a9a912a606d2be44bda68c358e7aa19182cd236950e3b39171ada3a13537a7f612b6a1b0e6174771389175c67b2d0a2d4d222d456d4ca983db4a449195361931187a31d82ed433d47461e8ca77f2f8bd96a28f3f2f6d36106909d2d4d395b4d44077a328f8b3483b3f86d2d2bd29e442d49584996cb51dda4d224cfe48d532d2c329dfce254424d231adfc498876993591da48e96b3d0a6b19399dd4d4e22d53277231fe54cbe9328a514b5499454bb0d971b)
(br 95
(k 6 11 0x50cb31339a83b45c1d9d6461339fd1c86c8d32bb0ad4082b503512693954c60c26e7f478ddfc4e4ad2f4755084d9d4ad40d6cbe26c8b9b88da1c069b4a8b1b1d8b4881a2c6c45c9323ada2ce2c3)
(k 8 14 0x48c935ec91d5c36923ab87c24e3610339bd8a8c6c9d20496f066677273530a2277872ea474a2694cc8ec6e6217a4550da48da5a2f67206f3fe5769159b4c6e625a451d2bb4c6ca68ea30d7b3950cf424d1228a42854cb71b56b0d022668dd4446cd3a8d6c9a2735b0a19a91b4985fe8a5fc2d9dca2d4eb6ad40b0c46d267faecbe1271b0931d83708e3bab502c30511aa77498d37faece22875b29c266ad40840d6c9a1334099d1d0498ec8da6efe05b99a06b6ad2f849c6c4995ca987756a04e2c30a8ae2ad9c4b22567133b4c53853d44a20a2354ee932fe54499cc6d2ff38aeeb21538da9c9c94ea123695986246ff5d9c67a87))))
(br 94
(br 144
(k 7 11 0x5fb6c116179b86982fb6c7961ce5066e80ce799caea7d65a249f89fccca1c8e8e22c878d93348c919233cd1d1b65869e7c2986741891a86db2fd1d1b00bf390d4afa3418770bdb6cf65f9bb0d42bb2f64cd2326691c6d764344f9f59646c5193f53d07532c29ac8db6a7)
(br 156
(k 8 12 0x1350db4eb2c22c834eafc435966da9c5d8db05fa3a3622d86bf4e8aaa3edb53844d0c6d8ff36d77671b636c8b919756453db4c7ee2711793c96a1966da9c2d5b689b880d4715fa746591f6da9ec28102acb2cb6d97e9103769975274bb618d3091e44da5ab0e7a10644b4c4cd064ac24d6c186b2834eb0d0e2ed46116c35f8618c3c38c31fe61e1f220fe48da74683106a70a9d6d37a183d906592ea9ed86f65e66b2318655676a78615350628d235385ab0c458699ec9255aeca72fc7db6a1)
(k 8 13 0x1762ed4f3f10e32c91a9db65fc6c0f55a5090e142c332db6056d4e3edb5382b68361a853a1431b6635926a7fa1ca314253b6d764c46f177352a62df599ac8e660facb29c5a9c531186a10e22b6ea1f4568e2c350d64555420ad5d93b353fece0f43894f3114ea1aca1c4e93314f3b658a161afc177915097e2ecbf0c3368fea1419311f49127596277230c67f0837f9239d9a491aa68753b6e37691435d8c329c9a946284a76daee3e2ec5d5465fc8e662842b577670a750d644e99661afc378b4cc4a19a8a78fb6e3745)))
(br 106
(k 7 10 0x36c36d36892566da9c1fea24c4711376723693438b4a3e26b3147e361847196a9c476d25142ca6b698d82dd465aad6d94936d3348c6d8a70d2b391e24918832bd662bd231673353937472465389f4dc6e42bb)
(k 8 13 0x419571b090c8d0e4e48d90f51266092af22e472146aec348632eca8a4259b382aa8c46936bfaa840afc46c84facb0536d81f46f6db2c16d5a5b51d15b21ab5b62b546c30ad6183fa8d968d448db0912b50228d1acb048a1d0221d1ad35389b284909b617e72672371d0818d94610e6915b2fa05b6ad0be25a8eb6c134ce48a65362454e0d22a65f40b6d5ad3091a664f909214742627734848c866940ab54654c988b31b6db2d2613fba9e4bf13e270bf43c8c9f8c390bfc2b50e518c314243c6e429315a10ead38821526ad284be27c47ce25eca33ea1d4edb0fe07f1ecbf235f9662fc61a4243946ff10e934d8bf07143b6d5a990872fd4e2fca365a3576b5)))))
(br 134
(br 145
(k 8 13 0x2b6d317651b2cbf0935187f0fe93658a303fa641e95b4ca4e6220427eb62d441934fe99b0b2eeacd0bf5688dc8866865d978da1ab45d8bf17acd65d1ec22ecad937458bf5dab459d1d421675b196c50cba58fe0cbbad8c65dfeb6930cb50d373f8bd52c8728eb6bb98da4a38a7a59690a769b365622d2b0b1a46ea29695975d9a86d3910cb308a7d9865a44a32d6ea17a32d9a6114fb3b4d84d20f65dc7d2b0a19e861aed47691861b4a341855e56d353b370f3f15a15ba4ab56a3542ed32b50a35d8bf2ae518cead6685da6417d5a8d5a98465ac655d9a05392e961f59652ccb46ab56a81b0cb459865d1d8a1a72b53865d1c95869caf66a7349471865996d628c534d4f2bc3865dd432c1325fa3aeeea790c31865859747d58cb03caf596c5356ea8b05faee8618a61b174765cb4ff21)
(br 149
(k 7 13 0x698d3acd4416b510b5a89bc8161a1c206ea15120d5b7f1437561b346598610f69628a19667921d6a2eac366bfc4399a1675b58ca685db0c56d87a3ac987b1a8722234ad95ba5a070252c5658687336a20f2cb30c43af465881112a161b35ff3909ca5f3f618c559861af4619a6971862ecf26a98ab31862dac3c38335a6a73145d6fbb318787298d334cfe3f210988de50d3140d8d96f7)
(br 161
(k 8 12 0xa584c526b54d956ff0892ce72a595616e49a0cb35d97d0eaff3623355a1a662930932b59a62a053727126b68a6a242ec9bcecfe6e52d5509b499576302acbeb5ac84da259a60d4739adc7c113514c66e1ee2dd2cab044cddee9b7f84745f92e9619a934d89b18a7ba0d773f8b82d67e7116a891762ef022d45d8a3ade8672a127e167392c69ccfeb76109b2ee7e2b787136144a35dcfeb217a5f8ad66e6e9652def5113f9b9392eedb218fb0c5d87b9036130d36186569a4b0d6c2b6c21cb612b52290cbd2609393ad47f879176b593df424e4f6919a7b87fa4c24e9727126f75a8f728f27b49466224447526245ef174b848cbc0693bc9c79498becbdeeb5098a64693c92197b1566cb)
(k 8 13 0x166176b3a798d4e469131caaae6e323550932dd6a2b6d339adc9cb6ab62ac90aec16ad4ad95b5d9874627f69bcc7c26cc598b34939ad9a347849ad51d4e537377f856ac2b30934d6c6aa9675b23a2b73f06956e7effba85368d1e24d353fd37379382ed8a4dcfc5a9024fcb512e9fb152615a4b5ba9c55951674c1ce67e5469b371754b45d6fb27b1aaa1515ad64c59cd6e3e30c30cf737262ad8a898a668d3486f67b9b83cad4498bb3c8b193c796284e4ee93669eca893d34866a4eb65f9fbfcaa9ee2c38b56e7f171260bfab54766a4eb624d7f066a45692d526519893128e409691e41a6fab5988cd2fe5328e09e775ae2f26932624fd5b40b4cf60f2930c5a4526e508fa388e93ca39e526c559c9d974b))))
(br 127
(br 141
(br 149
(k 8 13 0x3142ae96890cb288cb48d341fca765b7418343b1d36374c516ab4a259626c628a3aac6d9fd12cb31d0c57c63539565dccca88cb3168a5b49fd668e06eb1ea2a2d0efe2a2c751533ad95b0a1a6a8b2fb18317075b0a1af46db1707470c5a393d3dca2b6ec60ab44af443869515b6c5a1dfed219b5b14d97d8f0e334b4b6c19a51d8d0c27ec76686694521d89693349fc870f8318a3755733afa0c0475d92e48512a14183c9fd216582f9a46da256a18e65cfc1429e946b608346a869a89668d0ada7717f338ee32cfe9b066ccd21af93312f45be8a89422867a909e44b8fedbb4a0d8ac3)
(k 8 11 0x36c26d8a9305a8b556b0c4fd67b4d1d3912669a1d375b1b648cdd186c252d3f48e4218b6719a4857a892c6ada7e24248b36ff232a210656b3502dda482d6fe7911d5a91d61b6e62cb17a24d8a558a136c62d25a63344f512628975253f66b4c4fd8a7b93f4ccc766b0c2257a2f4695155a1fd452249693fb4a7d8adb418b523ac5040b758e4758a8716af74d9692927f31cb50c74e8a4c8c63b75261025f6a35b0c740dc512cd0b8e0d2616a93989391395a8bdbed442ad7b6944b6d9743))
(k 8 11 0x26e2f4c5b1862cdf46a726e9b08f1315a8db62a6e6ed32629f93f9094d4fc2746962a4c978939fb0db629229e7edd51b2c315b65b4dd598347695eb6c36cd2bb538e50d33f13f62c866f33028dbb2da4821d8a61a6c27d462ceb528d26cb9f824e69bea5ac527e59817d02932a28965ad5b74317a0d3510fabc8c398dd436d4ba8d0c599ca1877b52d87a8cbe7e29e2eb7dafcc45a6db51998b327ebd316432b))
(k 7 10 0x102db1362631b5fb0c958c35f84db0c8d90291afefe7113248cab8495d87f55efe0ff1b4dd0d8650c116c391dfd7e831565db7447953b08712448d1336ea06aa26e5610218bbecfe5f6112f4492f5115152d694b89b06a93224979f840ad5bb71a18492ac8e8fa1873556da43c828926d2752663768654d33aaa0662cb)))))))
(br 136
(br 80
(br 102
(br 79
(k 7 10 0x1352568db4c9a85d2650adb2ac0dcf65583dc4da60d614873130f6081129650644d36d362abc46d8a20e484dd1b527134d91307b89a6ca8a9c247710875b9b9612154e4e5510fe5546e26c56d80ed375b1373703b3da4667c4c91885959210e66d8da9da6b5)
(k 8 13 0x8fc6c45b4c46d168698e2bc316473f0d236a3661b6c46d56c7b1a0c499562629fa4d6a31e8e36cab1a61a5b6b509389afee29126e89891cdca5c4cce2f644d8aaf4192318a48e971313f8fc6d1626f0723f4b0de30d4652d770c561d6d2e5ec3bd6d9f138681e49d22ef619c91a5c4c3763e89c6d8e0d2932ac43526b51134e98a590492e86d3495661a0db73911606926507596d8438ac9ed4ec509b90aa5a04cec311362a6c438a76d902d35a833e2633c8d26e2b66789906c5619392da09d2f67c85a68113626e428b0762c94edb57899a0469b3c40869a2c0da5f4d9a68167b0c46a6a20c41a6e2a26d9e4cc833fb1d572b))
(br 90
(br 134
(k 8 13 0x16e62cac56656d308795821e566969da417dadd6657510cf4f836eb636e6e51265760844f8995dd84f22966a69ab09a434cdbad8db6a5719ba26514894b05da26b6db44ea20bb9ba96db0db9bc8d1317627cd37d2269bd36d3271076d8d3a58bb1c45da9c34c7f5dcde4655626314ba9449baec27f59ba889d44d3aa8bab14cdb4f5a45044b0d6e2658a66c40d9da79519e5d8cf2a2c334cd234d037d95c841664098b1fa592729b4b035b4d221864cc7d775b6d84caecbdb1a2b7a3ba8c51636dd44d3c28d3d6914598b704538b15862050769e5430c43b4eb636cd33f87f1875b4c8c334d36562eb5b069cada54d17582975a6a44adad2296b4deeb224cc52eecf229758284da4c7f56e9a671699592b3f8b1b14d3ada7e2739)
(k 8 14 0x6db4d27315450db938556998b3914e15c3bada6f512d24f9664ad3363b746393e2375f545bb710db3d8ba31cb327adb3482dd86c7035b0d3669accce30c69acc2de56c705ba9d253481a79946c934516e107499258b399e815b2fb143c955265d05f2aa669adb5d867c4c69829265b6069b4a737b2724e4aa1a58b9989d34b88f28da8a26cb70ba34b16733d4f9b425636e6ebb3481a97b57ee37d0c3b29442ec2ec3a27c5251b285db6c629a69f229b436d1213e4ad137d348f46986de1c53a2745629767a49cc3266c76ec84544b2b4ca8df461966674e82dd872b27dba81))
(br 98
(br 78
(k 7 11 0x976ddb571024e64ba0931731d1a6d0bace4bb0d27e0bf89b1c206ca20e699a89b9e8b8a6b5bb6b6e73792e220d2b40852e7e5f6679d9a92b8a82de26c72b6093adcd4d25957140869165719e844d6cabac723b6b6c094b244d6d2486d2ecb683db4964b4924ba4ac5a4931334c367395)
(br 72
(k 7 9 0x24226f21449d489a0a095456d9a45162602928d15b74d11627da622a36a7cc71082432345aecde46c5fd367e8d06da273744a7e0d24148a24c452ab6c4b8d6d316d5d6b625c89b4975a6c4e7220edb0d3b8d2ca99a72b08b5d93769c8c4e489b48a9a9f3791c4e430d)
(k 8 15 0x23691b2e27cdb22dbc27c495391b41d235da4c125771705d19f918bb20a35165649599c09891d542e834084fabc65646752f28d2c89711b44d36af09247cbe1166ebb44840a5c4ada66da9c44d36af2661fe6e8a9374ae46bb14db40b46995e1e8bb209d4579772a30eb8b5313076bb228b49749e824f3abb2e8af3ae54b25945d089ce6da56599256c88c3ceaeeca450bb91a2666cb6d6657952483aa5c6da9c959a6af23ea58459586b66c14fcecdecab692646bb14c36426d1766d93513fbe9854d69a8da88c70db36db49a8b34db48db1b7694c8bf204d392bac951408db6d0db4d8a85d974555536d9d413745aee468d1b61768b36cbe2342ea258f3d11a4adb617d760db5d97d2f4cc364285)))
(br 106
(k 8 11 0x15b6da7f0d048c9f3a92a74b68599e8639269aa352218459dc5354ed140ab3d2c8dd9a8b32b68fb6d2b06b41567138696d11f6da5616e8989c352206b416f33d046b76576d0de8b344925679e8dbb6dc444d665571a12b5baccfa0dd63c6c6d8d68dc4ef3354ece42cc22d7e9149842acd4e2fcb31263eadc790b35385ba9ccf42944236b7498b75387d3cef67a2962ce4689a4c2357e0db14a156ea7136918d395b3e1a095a6d0ab308559adc5588559b1dbb21)
(k 8 12 0x99a7c14d3e9193d4cd2395aec2434f9991789890a2f2b4dacc9f933599351353c9b411a6d4d53ab39c8b3137178a90720cb74d44d96e852268d91346ef624cbb9a8815b9b410a368928b5da3642c31599592b3a91bb892b2573326725408ab133928e4799a8bb1767512b5d834a6d866d2f2b697b15d5f5b6e25b446dc4d693db898489de4da0f4b399db89a42de27799aa767246cb3861c6e5f2b8a92b2262ab512a36929f6d95a0d5f22695cce42c7)))))
(br 76
(br 98
(br 90
(k 8 12 0x2cc3350d6181dc6b66b0d020893badc3362a90a6db65251359cac32232912db8690d3881170b0d40ce4a693a0e3398687326c4350a5f59aec5986d96636cb3bad242aa053a04ddd6924da684fc8a810de1026b9fb6d9a0b39cb6c9d1bc65931485396d95417da5cbd973f86a445a53f113bac861a2929e974a48b340a749eb024885db4949a2876fa36cd310d9cc4c5843ba15b62934d4f50d4dd7c5853a4e48dd269a9edeece0eedb26d6e23c216561ccd39b91335b6c6990789a6d9a9f)
(k 8 14 0x32b6efa7d1b65f51a27ea691ab32c90213f7d27e8d1b64f85d29abe9f4aca7e8d5996481a286f14545904ca846d4e22d67552e91b3d05d97c7f146d24bd1b0d90a145570a36c55a48136dbbac55692aa27edbb886d82ab6eaa290b336e622c88dd5571a49968b7d3e89f2cc4f9bc34a8a11ba4d16fb3f46846a0a11a71b4dd49f86f4feea2dd052ac861a911174688dbe88da482451ab32c80db41d5c9248d55022350519982a040cf2b2cd1b710ba071accac25d1659c4d1a5e57582c36720a281059df4ca0bbccc5d1a5905facc4cefb17bb859a469749a2a744844bc4c0b28b9093986b0c868b8da4a20ff6382b6d6e20a195b8945060a33f48b6c86a0a5651a4fd0d08da6ce72128a7d4ecd))
(br 102
(k 8 12 0x20d572b45c1ccff09d4fa3447b4c989618a9bb275580d4ee935ab2cac87313e8daf9a65789f394ac8fa8289b913cfda50528b6d6ea71155b8fe2dc91c9d161fc8d8b91314793c8e1abf22e44d3e27c3a10286adc47886ce49149ad419e91236959d50241c95c55b64faac9a11b7293eab043492933b93eb51ee46d1353926b71a873144146d2829b4dd08da4d6e24d5e46c67cac83a2adb55dec2bdb624e362aeaf89c9c4093e5f81494edb46c72c4d5e36cada571b44d6f5f3e845656728ab488a3691562adee8d414b29b)
(k 8 14 0x246b32aa4fc5c97cac9586d11a5959ce4122db5f8436729321a21adb2fa24bb10d89b958621ae565839472ded869b1b624d22bf5b822649b6cb3488db5dafc2353a5d8a5c35cacbaf95b2248297c56c40c4d66cf13a13adb13ab3488712cd76bf07b2f80bf75a48810aad2eeb49bea74236934d079155264ec35221948d093bea742fa52cca93a4852d2665b0c35cacb938492445da7ce532c32c89d34236925269a19e7ba924889a7ca6a46ce41481194891224dbeacda6b5)))
(br 102
(br 95
(k 5 7 0x2a69328c2343daadcb3308b51c8c24cafd4d364c5571b146206462060f13)
(k 8 12 0x46c41a4b2b09d3ddb657d051277d8d8a6a4e26b70db4f89f2931b44c2c7492e90d28b6d26b512e52d69989334e82976928cc52649e2a266afa97a513e4cdcb699294610228a2a18e3ea352e4c50d4da4d6acb0939f89189b03a4cad9be2612e83081419362123e2b6671f6266f4fdb6256292266734c4dac2144819888444cce36c9f699bc2049c925960d6db4f824a428694463a35373f5ab14728b19ca6313528a7f1a24c21ad32895634d26db11b4d949a8886945a69f5a8931f4699ca0cad56d97ca38d5988ca8285a6f31f469b4699b610923c68db34e7e36d1521b23b09154fef226adb394290e5b48e662515b8958d389a7c24da64eb6c3e9268b0cb34d3e16a93302baac298945b6210cb4f891dc5b60d6318e69fcd8cb36c6dcd4fa43491a369f236db49cfd8aa7))
(br 98
(br 134
(k 8 14 0x131246989bc28a2444c4d954f6599492921dbe8db44d6e14b5994b91dc4a68844089d349bc52472551b6892fdd48985ab6ca4c4c6da2655ad81775b9bb6ca4c4d12089ddcbed6d034928e8959d4423487a597e8292f2c6d348c43caeea34d2ba8cfcb88b317bb8c1db62d371a59718989f9777f29f710cbb094917665d86eb479186a6ea1c459c2a3427f7946d94aba96a383d18e1c48a539f841a265144da6572110752da60b549d6c1ac59c14b5adc9cb4a971f6d8b552d690cf079583aa5cbcacc4bd79598842d54d3d8af4b9bc30b05ada9a550579b43db496a56c53cdb8582a262739)
(br 166
(k 6 11 0xdb21c6da7c599a66928a7507f5a884b49612eb495acfc55169a286ddd545093936dbbaad4a27d1796167251469146d26d3329a94b4397e615795249a904422fc3586b31d2f13378872468dafe7e8d)
(k 8 14 0x235710b4eb4a22eb7113fd6d151a6d0bade51a82a04aaa8a41673351661c8712920fe624c5495a889a3717236dbaaa068a1456dd5416a49165b7718a84573e829150f5052cdc4416c2a2cd45858b5ee7e8d9714486b2b71b19505095ccd1bdea0ab5a89712fe48ee209a2d248a94982834ae361035248b8eb68a0aa69bad256a814e891a662272325cde24f499fd145565e4fd7f151664b8292293f27f450d65fd850225cb31bca2829a8cfc2ccbb37351148b8a566b22e875a8d6937546df4121449d45e5b61ab3989979379396b42dd262bc851229b48448f4c4b524ac90c4cdb038de057d08730af038de81d4c84ea6a8a6aa4cd1b8288126abe8f4a4945456fa654e84988da9caf90a044ba7c9c92b4be42b3121958b305dabcb3219181c26cd3579210e6829b47b5d9bd1b6d)))
(br 90
(br 134
(k 8 12 0x28a9c49a56226261271359b1c49ea617727919232ce26bf0a39ed260aa794697d0a6945269b1664fc07b38928daf8389a4b0d3452eeab09491a87718ce28da889b2ec4c5361347d0be8d59a4c2cc0f235a497eea9d93b2c144c5a4db626e17c4dada4cee1ed3e08d4d9dc1ad3a8165836c6a0ee4d102352f91293089a89532055f15e7e15b44ce452c6a8d2929891245ba8a4875514171a131bad7d51a69454e2042353f634be23489c158d2c34da88a4d4429351baa376229a9f97c9fd470a5119d66d3)
(k 8 13 0x1d14e8918e1ad6619ec70ed946913f33c5f92765d26ca34b941cacb17565d26ca5b86b0d3538d3598d318ecb22669ace93651aa045246b2924d598452568989ab363831ce5aaa1c939ac4388b966812a2e535dd47285d5023ed2566796588ab1ce50be998931ec9b89acd7e8d06a49c6396624d1432cf667967513969222b6122436e3e7113e1ec59eea893586b1348959d2432d12e53493f454598b35fd84554d653889c5cd359d250252432d375f1965142cc6b75a48a2aeb4972c9c2759614edb5ba04fa46d1313a49acc59b4c5253a0a4a4e2e35409ca554aa9ad8e2743589a9306a7d59b2c63872b2cbe3d92344d66bf46df421cbf5851a49d6114e236bfb0913512691b2377b06d9f42ccbe5d1c91b2707d175b62fd1b15a48cb0935f9792ad966913624f795449a329742cc9265a35cb4d))
(k 5 7 0x15b6dadc45aec678bb9fb1c0a282b6d7644c9f0a2db5ba9c91a0ebf))))))
(br 110
(k 8 11 0x51d430bda1aec2ee771f05daf68651c12485c4aee3f1b1270b76186b5dcde461579cdb6571523626645b3c36af5562669f22c0d7230db339a8358fe4b17e86bd5d891a562f4462373545a344592b40a6c9c881959261e48b2863126d9aaf5767161c1c24cf645849e348916e57954814d9512bee222c2bf369b0ce5791630d9b4d8938da0c5e8639c485619aa75aa84d8ff9d0c3c4a244d857a6efecf95841acca5935acada2cc41af70e7917a8b1271b09f67abe7313)
(br 102
(br 65
(k 7 11 0xdb4ca9c1170761aac0cf29c528d4594533c592253e1641365d11a4d9b4533920e2ae722269b21b39959248a844cdb392265da2b148940abc9c8ab1fc8d5390748c10d1f69cad9e454be9513f91aa712345847cbad395b3cd208169b3c699fd3206d9ca348a8338f6da4c8bb89c92e3e972eb4d12bd)
(k 8 14 0x14310b5506dc7e1a8ace42d291a24cf868d38acac83956224c54ac4d97a55a45b77f1862a70769848d866dcfc6dabc5560e8a94b1b74386b4c52da634e46679c8db09c9ae1a2f60ed34883160edb2468ab4d3e48d151a6b28d3af89bd1a661ab512f6d32fc1e573720e6d9a636d22266ab34d3ea71a6a1840881a1b4d6a20445b157e20429a24cf578618cf69a04bf0c340abcce2f47d3549c93236ca2a055e6a9644c869a055e6795846d26bf0a30ba97355a6bd488629a64c939264fe0cf9cb4cd2b519ebd09b2246b136cfb881ed36cfa2abd3f13))
(br 94
(br 138
(k 7 14 0x5d9a7075fc4ce0e8991351eaa51c5dd5428f7b91a765ddc4ab9bdd44ce0e18a5dcde463153b89ce4a7a262275f49c3389cd6626d3c693b18a19d5969caf4643091cdd7624e22775a8cde76186c5546566f25689b1c1a6ab27e69aee6614fa3867cdef68b26ebb91a2761)
(br 54
(k 8 14 0x1064b96d9fcac2ceee678a2aeca18bb8fdd4a1b23399fc14918ab28c9ac8c5d85599c95a46bb21861d4cd38f88d8bbd54bf19e5de3672299ae44e233c9aaac44a057f286176d32e8450fe793887f08d5db0e73a34184acbbacb4c1a733287235d923176d30bddc30d8a6f05dc8c522d343c4cd66e10cc50554e6468dcd54f070d2538aab4c34aceee34c36c869aa9c1d586c58383f917390c39ac699fedb7509234cba9c86f5deeac50810cba0d03394584090eeaa79184ed4b9ca5679095dd6b2a1b4d9f13)
(br 68
(k 8 13 0x5b9a7a508d0971a991a6b28698f52f20e8987a8dc685d8bb24a3469ad29e91333b37b2894b487fde6caaa8f74b3920a898db3f96e26e5d10707286acc4da613f132265b91369976a21fcbb0b71cda65dce51b75067286338f6560fb8d0f63d5d8257655b4be3d069cac629a65f1ee742ed8a69869cac20ebb629a65f1edd4ba0c77fdb41a6ffb489bb4ecab696d1ee9436cfe0f4116b33716d1e99da78d0db3f85de6f0744da60de2b90e450db438f4698bb2f9758b759c9e42dca5b4f4a31b650f434eca5e56d1e977125b4bcada1ee94236bb36cfe5b886cdc6769e367226f4318aa19147d20a4191b898d46391f31d6e0c34321a44e871f69976ea910bb8294e246262ed3211b5d9fc6dadc868a1c366e89b4e72b5)
(br 180
(k 8 12 0x29c6d8db8fa9633c4e6b2619b71fa18b30b6d0f1231b599c93f61eeb1f958d52fb6113f2ee8633ec38d26e17737938d1aee86488bb09bb4d4322e346d85d5d8f4f37503b23eea1fd32b591c343f88d1fc5d924237779aef47a46c9bd0d35067e8d064acbb9bb4f1a2367f26f4312b1a59e4dc2ba0d76d3ba8db34c699c483069a0ca19c71a0d3bba0c46f161a74746eee71ba9145d935635756997d221a654d392fcdc3a8fe83061b16ca9a9430bb62d9435561bbcd77a3d26a54c1ecd5433f8678d5c8a0c67cdc6a9d5a78d17654d433f883176710915d975a605338a445d1763d62dd4f22867f08a9bb4d6b07)
(br 222
(k 8 12 0x69c1c41a5628d7e20e7f2cca36aa9c4143ebfcbe598aaac30d9187f30c41a6ea1b4e0ebb05d68f2b2c32386869aec69a2e0e27e26cf0cf1c450d9e07183b3ccf75958d34f83fa6576b50db34e0e54c89c8c1e91b3ac1cd3629352dcc70b38282fcde0f4345d7617626a834dda7070ba9a835a8caa355a71367a441224dc71b08db9ac1c6dc14247616dc368e50c4fe1b510cf89a0f659585fa9c2db57918db83b14898a1cd67648e56cf9c8ce9666787f91c344de4e8fc149a9612c24991a562c337a1c1d7679)
(k 7 11 0x1a7070970ae20f8d25daa836da9c95841b4d168284bb4c8389b3c41e6e58539264694187a0fe17cdb69c1d05c6867c14a188369c1eeabb18a44d9e51c2ec141859e550bb9a905b69a45d8971e8cf2a9274a20a34e0ebb20a89b3f1a0aac520ebb20acf0639a6716285731d7629059c15075d97d23c89b1d9e69baa440c334e570725628ea24ada7136789f5382f8e29126576b5))))))
(br 106
(k 7 10 0x17e0d642a9d670716e4598e625671311629d8a36d7e29d660db5bc8c4989335acc24d239ca567919e313236d855598628fb2bb4a16273d156a1a9617e29d8aa1c1db6166cf314628a7acd4f1f95829e56d30586eb4714f2b62b6c53ace462aa31657231362beb395b3e270d)
(br 98
(br 134
(k 8 11 0x26c4fe3ebb0b8cde0edb24e8f8bb169c2ce5a74b1476d8c304fb8a7ebb0d361ceadb8f8619766de745d9b78583d0c282b49deda07fb4aed061b6d35654e12f9fb0dfe186a08d61fce33711f69a9e0f2b10629f6d2f7379589126e53cada610a9f1a6bacac27cfe991a6756d836b4c7918614e6d6989b925168d0851899b9251a4cdc4699fd77231b62144291a91b899b2aea5d665627b7b52ca99afacb3c5a8449b51a1b4eb690459649bbd95995c567313)
(k 8 14 0xbb1c46d9765d1550db91c4f3a44d0a24c91b6e72751b614e2644885b88af54c9f07644eb39d0af419c43aa1457b3a892468a926aa15991c4d15958bfa2a12d279189b67c4e72812466991337a7e19f1306b5d824a2c8161c550a6253912b89b1215e48d17139c92439861c5417cba57106c49139c9251617c57a0c4da7d022915e5da24da8d177027cdb428da754b836adcb544da429e976d8974fc8e26136b516b450db4289f0bb6d8a74fe74850bb4991b6dce4da75048d769f0928b36a360f3d))
(k 8 12 0x26ec713e8111ba282ec9f38da495e445fce2176711a88f9fe35acea6ea27c9b89f1c8e2bbb09a45d8bb2272b2565d976ea0896199f139c8c31a633cac599a69f408c32569cc5446e72093a059f393393f134c827e738f93f9baee0b6d0afed4b89916a6ea35be822ce4da2873f236b092b2ec9fba8bb18e3b93f751adf47a31ccf2e869c1c9cc4c9c91454d369ca276504fc4d9e5d4ccf441db60a795b4c5d4d395b3c4ad9e852966d8c30cf0f48a33c5ad395ce50216795b4c95a9c102d395b3c50cbac4d3654c83d0db65a585a589f2b2566eab68d3d691419d8636d9b69e56573934895b0c67abc67895adc9b6199c9f26e0be793faed330d))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x100000000088000000000000000000000000000, 0x10101140200000000000000000000000000000) :=
  (br 116
(k 0 0 0x0)
(br 88
(br 84
(br 135
(br 141
(k 7 11 0x47aac15717bba76cb0626b637a2c4f8d9ae65dced163365c8c4492a2c72b50d1e11f2fa557613d6898aa747d434d83513c29e764d6c62cebb26a5edbe873d0a5a3c9adbc2f6b24f66aa7b1d459663017e0e955d89f1124fb35361334d4bf7729218b3d9ad8c9aa2e538cd48a6c2ac999ebfd969323e16b1f4a8c51fe4f49eaed1f95ad53617a7f04f9697b510de15cab3f8ff49cf449ccd96c3)
(br 145
(k 8 13 0xcb4ee8f2145c17d861d51759899c5cbd658a30c1a58a714ba6c7e56b30952cd82bb32d1429da20a742cb4a49f41f532dd10a374aa29a4cd2d2b2864d6df3b3eb04a483e92c3d53b15664844994f3d0c3dc643474cc17b21a391799d14534bda785198d4d2f49614d8b96590e254314b62cd6776f65a3c60865aeeb6999712b250ee2990bfda535486761ba8b4b6e3891355fe7619667b8d867aff08b5384b4ee955d88b5f43286250a8bda47b3d2423136356e9a56e2f2d0993b91740b7566d5)
(br 149
(k 7 13 0x95478306228f65aac0969dd2ad55d87f2ec888cb3f93b8fd8c4451f335598c304be1573d2ec58d571f4d817e7aff4cd96c3276354639ab7da88b73525114f32df68a28ad50a6a8b911137d609943050a7904499751516fa1e47fa244d50a60b2ed23d9e859cde0ccabada671714e57eb73b96899b0453b144cd820ab60d6c9a53a247f97699b2cfa20460bfc3b88b40b55bab3)
(br 153
(k 6 10 0x2ac13d56cb222c70a6d44a7cb676196d10cbccd8e235d29a57482a9a312cb55d8ca699ac18894d96d242245597609a89cc99462a45662cf2d2442ad82bd0693056f5151e24d8e23c5f55e659717)
(k 8 14 0xa4a4c2f64220f350c3b4a4f21608a2acf35b1d1c24d5f9a8cc8f55d15dcccd62226ac190cf42458e07b359e8b0a3cff6e8a330d7b510932ad66292790ab3fe92674d90553416ac7978a4d1e5a2f412671217130522f4da895458e8e1c54d64cad8ffa396c664f445d275b27a966709351d6f4792d2f417eaf4705fe6cf55624c5991238e6438af58e2bb514b5fe790dd8baae5e8b49e4dd34829f21b7a3cc5aacff82866a4c0e5265dd4445d273d1af3fd275b27b0597431460eed5599472ec97d8ca596322eb64868e23d4e5dacc1434d6ba909e47fa2c90971a1b132d9e863a143fd1252ad4bd11e7fb76a2a36584d94765a2e59aac59b1d873b)))))
(br 136
(br 102
(k 6 9 0x46c9723691d6d1f16b3323646eb619653c6e7a46c91d6d3d1b6244a765ccec69f26691d1c26e9ad286d9fcf22aed2e50b58d84fd7e660cbd197e4f2b)
(k 8 13 0xbb3b94f1b1453286191baddd5455ab14a2cd42dd7d17d99e645f6662ceb58dea6ea12bcccceba6a68b5f26e45c6382fccd6b2bba97d2d68a16abed7463a364ce6f75a484d9d46098a65034ccd837dccc9caf95fd48352b595ccf1216b99ae95f2bf9922f89a295f2bfa90becae67890b5ccd748babe2ef3223753c4d147b3d12b32b3257c4896eafc6c9b88dd256b27ba8838beb516a5da3e99e668a0ff2746c08b2bace4e30e361ff2710e55c6c3fe8ac15dd6c4ad3f1131bb48c4d54bba2c7c689964893f305765a4264877f814da265ad5577595ccefa313332be46d5fd487fcac07ac3adaab1bc4dd48babe2ef322ab17c4d167a2d3350d194e65cae675f18212ba7e663e4ac751837d99c9eba7d))
(br 131
(br 143
(k 6 10 0x4ac5ead2c49d4bb03ab34b54d8c518a668c62ed262d5869b2fdfc30e564ce9a0cabb1aa608b561cae7a4ac66576186c195e265a9516651722b49534d71248e562ce8e14d6db3522a7)
(k 8 13 0x1aabb4ae5b51040e25962accb958a529a935dccc8b8b1d14d595830d345fe8b71a38355771715328cfbc4d26672316a5a445ec6536867f2d65a6685dc8c50e565dda49182763d9aa2f23b48b8c8e8a7f0c38b93e5c4a1aa34d5dad67a1a4bf2922ee2f63013f5965e253f9d9494dccb8bd54102ab32e2f2b99c6c2ed2baca0a8b846d4f535552b6692d4ac5662e91d5666266ff143b8cac4143aa7ed52461fb48829c4990aca5576d530cb426ee2659865a44d9975355b346197e539894d596bda38a397f4fa9c7fa563fd3e3fd76cb0ba85eaeec3715a8cbaa95f1c32328747181b09ab35beea491a8e4ad17287471ff23b885dc8d439ada4538c3c6d23bf98d32c91dfd7615fbed4d23958d5186355765393ca1a46692fa3069753a3e267b21))
(k 8 12 0x11f394584d5b4a43350bf5dc8c5a4b4b2eb627643919262d2cb087230cb3847a93b8861a6c22efe4f526cb5d9ca167a89679e9fcf70bbafccc132b54d93d0bdb489b5ad6d96c395bfc30656bfab64ec216b7591894a8c34ccabadd365a17c4d9c59a16abb17eab6ec5c0b3a8ced33968cb5e9470bda3d0c51d962f4dd5dcce4e1772d7d85db2c908bb96cec2ccab13ecbaa86e98c59dac65a4cb598ea55dcce2e2ec37577211ba0dd48aceaa2cadd04ad462f4d12a5f9676b5dccc4b5aa2a72d5dbee3f05))))
(br 76
(br 147
(br 164
(k 7 11 0x1ff5b45c534599f432e66dd608266db48df417c36d8a4dbad344fb756a0b32b1166da440c199b2d1e9f66c44a384a96733be9232475b16591a224458333a285eb0547034acd83337fc3c222ab3feb64dcb1937bad04197756e84fb2d9b11998b2d1c334d711514336235395836c56a4ecb171731ba66d8ecaa9c463715)
(br 180
(k 7 11 0x599964868e4acb5cce2e242d514765a3e470f236a28cfd16ca4852b58461e57450736dd4e8e3ecb1cce83152422557648490a4d967dc1412ac10bea443ab50b30e9f6ba5d44f92ab51962ad66c16e80fed199a3c36cb20f2cb075a2ab66c4449966304ad1675d2f57650490c8e7a243750d647abc37566c19990f4468e345211539b95b65b6e2aff)
(br 204
(k 7 11 0xcb09f65c8c68a4c57582a2acc9192388b3c2f5229684ad2b4d57459af582bb28a8287fd0c48490b0566484ff65c8ca08c63fd572b87cf43462e578bd2bd22223530d2576232b0b35597641597176090590ccc29eb395945484fb82855966c12566db36231f11b3eee2196bb1b771a992b56c6d8db96b2e2e56d1b978a137466d14114596ed76222ba17ac11e5966ecce8315)
(k 8 13 0x2f523153445160a46c2f56a2f4f22f522db8ad4c8d865d061e515538acac9e96b5e9a215351527338286897b450aa9d67b715062b17147b2915182950d625566bb36c43ce651d1e51dfecb5e8cb668ff2477f1761e61ecb9ec848d83fe570f9ea8e58ca2ace3e344076235d088a367f876ba1e5a23fd7a5fad8aeb0445c60d75672346dba51d715740eacd3cb44304aebfe1ebd0b29e61e28ebd82c85960bb1caf468a140e836e5a1d3087fcf4bd90ad40e6476589597c7d08e735982cdfe470e6655db052b79))))
(br 112
(k 4 4 0x8db048fa372d18247e5a3fe7b21)
(br 161
(k 8 13 0x32c8654e573d2b33305ddac5da4e2f05059b046099c33d6a36cfe9f0b4ad63690aee7a05f6576996c868e30491cb417d91cf5764f4c14b68f21d182b2bb8bccd479b890d1c5ae8a416422b3178dcce930725a2dc7fb15820bad9647450b565c6c8d8cb6696b5d5e83e8599976996a141fc37a8e9b65b35a21225ec6cb08774f6375d0534f22797b3d8db34355661273d2d6acccd1ec10c632ed632cb2996b32552656cb2cf647458b861a374932c609566ab3c2ccbe030c6d86b5186c14a89b2cdba3fdab09f3fb3cbb65cf42e9aa5ac8dd662e30dff339586ac8c2f6ea2de6ad5e5b4728e48c5f6365f582956a9231c4304fa177235ea5448c9e9588f46d7acbb8cf6430f)
(br 98
(br 196
(k 7 10 0x45832cef1b8bc3c305664f843e5a8a9e55a115328b354caa7d488248a88ab6d9ad1196598cb22c32caa910e6658beb2caa166672b4ba798aaf419cf21443fd664d15522246183472f91b87d95056689dacca399c99a7c8790fb8a0a759685f0ea4fa9c2eae24fb2e7b21)
(k 8 12 0x43c598cd489232468b36c8aacd5a18248b2c8ab6c60acd3e15a4891613347b2d3f1736c3b491fe20f473a86db35221968b27659646b387882b2cacc5466d253f2121e4f95b15b42c8d661d42aa7db6d10736888b30456e1f2d117210d521effad9495146a860d25ff5b35ccc3561e7f8d53fc879369221e7312387bfd4f2b5991b1d4ad1658d91595a428b1498aa42b30ce0ba672b62a12b2e95b153caf5860d1968a751643072c6246371129226f07a38a49cd221ccff4f81e51ebd56c55b79708a9cd3e68848af42451e9f6589322a3caf5861228790fadccc3fcaea5a4da48ff16d4f2b02d94739cadfecb5984beb288c54668918ac5c2b62aff115486e26668a0e6713fc1db75f))
(k 8 13 0x257114544ae421639db6d2b8ac1c456560955dafd2b99c5c30d3309fac84faacba7fced96266d126661bfe570f0bb36c5d9cc21d7e9305eab57ec38a9173fc12ac13e9bb1199c6c6887fc5468a430f9d868c5451e4215338b362b0745db64b4c345413d9d97433ec71187df44462b53242d521e90bfe560c34a93e2d31168c56369b22a0c35061f4527aff958599214ace67fc3e4645495bfc619a2335b7118d895c3c0771cdb695d8c95d4cc38ac6ebe41466a9229e4230c7327aff46e570f0689cdb651656254d18dc5712b7)))))
(br 68
(br 196
(br 102
(k 7 11 0x41c43e761229f8bc6c28681394c756856a1e81484e56288145ce54db0c29c9da4e3149b8bcdc2eab7121206cb519d97b1f8a8535c49dd4d211231b83b6c24e2e31462c6c54d8e45e668dc9e2a4552120445d21a898b371231b838c514790d0c4858b1b1263186324e4e2429362b1e1ecb)
(br 150
(k 8 13 0x18eb510f2b58a559e42ccb52b49a3147a6a8879f45ac10f20fec75a8414c63fb2c65dc45f55a0c65b9f56749609640b56a12330e1e8b0cb87b1c4ad56315971714954cc65b91732d8ab360a042ec83cac196599591529b2b45d762d5a8ad0a7959cc3560e7f95149e2ebb23e5462e3fe56c312b18ce6b360a54829c23150a4944da0a4d10f63882aed2a1febb43e4a2d5a8c518a8dbfca896f0f0fa14e7d3a850e0f4716dc4e12e232c7fa55762873b87c15832109b6198ae5)
(br 94
(k 8 13 0x9998638d9414f651ee343295151f5214e3d3882ae8f07019747bed0d56196c38dc3cbb7517d939c23a873389596642d568c51fc1fd535598c6597638557330fab3043f0e3fa3d8ac32ec54ba887df64a3158d0ba3996682dd6a217449cbb7d8aa44082e56a36538921708196667f0c332c4a2430729265c3cc65940d38d0c8db871a0df051c250e43070c661aa22cc18c2e9fd56cba18b307f55b2e4f0fba82ea9cbb30c46f2b510bed1e5632cab99c9ce18ab04055a3d970f11f2731855a36a8c3c2c848944593e90f32c941154792a5965b04fe21e3d11b1e865c3ea2a70ff5da54e2b5)
(k 8 12 0x204d108dcada3690b290fbacad02222156b331e1f75a4b0460959c29810a795b05021e4a3aa76968c540b35f3c84ee8eb59289dabe70d650a20f4728e29eb31560c848792b688953449a32c5bcfb4903eb1e1e4add58221eb516b9924e8da54d1176a23322375baa9516649b1772d34304b509b5a98371ad86657610e28aec46d15cccac7ab51476386aa36bb8b88ab1cbab551b95b052a4ac20a3da8c3c3150a09b33ad426cea792489dda5113e9510cba0a14a3a1e959e4bb15688c503d5abfc316ea196c56083d5ac3c2d5821836927614acb639654aad47b71386433d0baa0b1722f2722e959551adbad050254431d9e628ab9382ae4f4140dd6930f608c354527102c58a847c5c2cd8ab8c55caad))))
(br 180
(br 112
(k 5 7 0x2e8bbbac846895d09f68cb642853944860a48c3fe564fc860e2b472c8e36c1)
(br 168
(k 8 14 0x10b2d20e08596cee1e121ba9e490d1c5d65646ca99c495dd677153fd7b7d1824a830c5dbacec0f37d51d17baa44186711eb043c8909c575bec54c891516a71494c696ac190bfd7a13b45f3adb2569ddf46891790c1d9b652422872187a2a05eaad820c1baaf6430f19a56c56764f4668db6885d8ec665865f56839aecc34a9fc66a6c336424a839c557a718b846d534ce432d0715aaf5ff5921e9391721e8bb2e8645d0f19a5f65a5f6eb219d8bb0c1599968f28e1c526ab05eb0566d51255ebfe6705)
(br 98
(k 6 9 0x11116b7fa463052318e7f9aa29a4acc5256615b155e91172b0c9591b4860e137afced41282396e2ad8a8b588b6c444fa244459e55a4b460974245827d2b48a2e296dd487a0ac19097acb)
(br 147
(k 7 10 0x4150ad12b436d9ad50cb87abac10b25d4c190888b047f9f6ba9e882b055a4550566e9492a2a2fb15489aa36c4558ecb66895256ab17a9292ab317a2b4bd55b2d823919a3351113e2f556c1658c11141577560af55a17ab53052a71)
(k 8 14 0x46c1827d3361e46e2b714144a8ab236237758ab6d4e46ca39ff0f6588dab6db1fe8dcdc335b70710790a1e8db2f4a2ec8da3ca48c146d2b2b176a9947070bd559b6a72ea18ead2f58266b2c7230c61a5683ab40e6bd558cd6da9c8d866af61ecb3882ce570f46d6e24468ad4394bb5d1755acf41c8e538cb436d1e6ab35375f0be177074a82fa85688c15ec3d960cf3e92a4b66f0713d6592a304d232da30f0d14861e8bc14c643d3d5b91719a2edd4d54d8e54143353d90c1c18e6766949485830fd289b837b052b072926592a304d30f12187a2f0519a23c5d8ec5597d5a2ed2a2423357b0f659fc82adc36d9a9b1c89f39418ecd03d4faf61ecb18230460c1d05968bb32c5dad57a950bd12b87dad8231d9a72ab4e343)))))
(br 164
(br 168
(k 7 11 0x22f2d245ab9509697ac17fa0e5744896a97a8f7512f4eeeac187df490a2a878c6822df61ec14555a2fa45d0f32b042fa9114327b061e8a9e4182631827f0ab539c61eb55e9172765acdb8bc1d9b651752ea9107187a4ab55e99a15357d6fc2c965b05)
(k 8 15 0xc326d47237151b636e6e36d1b4d87d4b48aab56624459a4643cc6c105b6096a81096a7d6560c85962dc48456cdd1e4d8b5236cd95b0c88937171aacae2adb087d6e66484729835b918c144425b234ceb654d119585c43e46486577f14acf2ec511b60b841ef1b29a46d9b0fc082461f6511b88bdeba46e5a28f7d28f592fabcd947ba8f259083fe4a43d0756cec63911a9cac4b4fe4456a63c6e2b5f0167bed1eeb2183872a5aff8d82ee6f33243058b8c122e12767659675b17556cc7b1733658b531d76770cd4b666a31820f2b363b3e1f430f77fa2e267472677d0cb498b332d56c712d60bfe1e05aa4462b06eb4d1ca1f4e53c922155835d8888d8ad6dc5cad97554e5747065c6cdb8b9255d68f650c126f7599d043ec462b27))
(br 172
(br 168
(k 8 13 0x31e377d95c5459c5a98b57d0b2bb1863b2c65cae870f20e2ae909e4b517d95cb42ed2bbedd46565a31ebaad8a8a716acb25a16b752fac15ec84c58619c58e305ab2b87cec2572d90850d7b21878cacb45fd825ceeb7d8ad1c314f243d159e84ae0f2111b95a433312b8dd4e5a1153cb048790f928bb1870f38ad57aff12dcc953ab91b959ee12b3f8ba56d7460cf4aeb3211bafdff2b2d8a84f59671047b2ee76f1961a8cb3b8572e7339ec6e1f17)
(k 8 15 0x257152570f5349989bab7334858615b151ca4922a79485b64842e8cb90a7c2cd82ad26ee5d2b14395fe8b89eb361e4f455a377525aad8a896bfd1725a31d9b0f0c556c54921645ab449da36e510f65853b6cbb21ecb9985ab44e55189b32d867f22e1c62ac53c80d2bd95a9cbb13395b2c4ad2a65b0c27c8165b142cd2e5aadd8228f2d2666196e32d8ac122e22b0f9ddd48d9159da672590d7c09f5ec860e1cb9f1ff3325b218db849e9ca0e30f5a89ec3c40b3454e2ee52485e85eb2c55aec3c87b342bb1b8bb94f243c2f6eaae9ca7950487ad58228ebd17b255764343))
(br 168
(k 6 9 0x4f496b548386095d6acecaecbe1e2425eb045e922d57fdf428e46e56d1839852d495a2e950d52897d3c8639e5821fd6abd87d3449ea60cda9cce2e1763fefac104f977952877d60af4a3b364305)
(k 8 15 0xfa46d9b0f5350510f9592d0c360a550704b5832b558cd6da9c6683fe1f2b96883df50590b2cfe29ae52a66aa36cd4dd7c16725182950cda08d196b2e1e83890c3e0a2cd6e1769505eab64a8f41c19a59e5b2b2e32187b2cfe48491394a99aa8db35374323e9589ba1872acc66a6c29a3e335365fad8e5166c14a84855d60acc66b6d1b928bac84428bd3cb04a5a0acd65c9cb8a0a14f0711b0930f6896541642cb2dc41db643e768da6ebe3950541c40aba5b9650cb66925a25c6430fa18c15c448e430f243054464fa50c3838409b7434d8c31ca2231bbfa6c72acc396365fad816d825aa0416b65415832165b1424a7921642395572bb3327a5ec8582e1))))))
(br 60
(br 164
(br 98
(k 7 10 0x15d4b4872f4e508765936ad45c8bc1446e56728cb30d5734a96ccd5a28f33091ba95adba0c541fd8650c691fcc1658bd30c60acdfe56cc5b052b1264b447927bf1c89da2c8fc5b2d8e24c5ea564db0c1277347860d955bbf92d6fc722b765c58adc5cbd91b2e370f)
(br 147
(k 7 10 0xa88e5adcd42a2cb60d9517282a38c5a574328f33be92b1223193352d26cb63856aac9094315432cb3bedd582bd7fc3c6da4aa9895d8d53127738d97554e8e4cdfe0ff4deeb33a0c5446d6a04dbaad426d6a574bae5a6846ebabe89f36cd1c6ad432d1659b04fa46c9f0cbc6b442cd224fb0454e37156e88f0a9c55b68da6ca9926a3860a4cc59831799b2d9b11)
(k 8 14 0x1ff3b4ac8ac6d2f121a39ee4b4ad25ac2b5ab2b362aab10f559fe24cc38dd6c29db632d3e1b6a732d2234495b6ccb22a4daec4f9766598ea622edb18e7b8dd8ac6d2632c5db6d4645c5ec3c2fc526ec55867f02b677751c61e2eab521e8ab748da2acd22a66ab43fc32e1e8aa2c15660b2e1e8f5e8b54559a712563360e46d2b19aaecee2a45c25ebd65cec7fcad1b879feca43c376433b19632cff3382d44608e5ac861b96ca8b9230a6c5e671b2b3218392113799a431782860c6c568936584baf566ab0ab68855cad5a1a2ab17ac3478dd34428d1ebd2ce4ecff3ba7d967f20e19a17c2fdd4c15ea3d967109f2ce8e51c66b3d567fa369b87d0c1fc124dd7fbdc6e8cd83d46360aadd17aa886ed44aa0b3a8af4a388bc6ea2adc6b04a3b361f35)))
(br 172
(br 112
(k 4 5 0x90c1c688bd5d849bfd3e4b5cb1b)
(br 98
(k 6 9 0x2f5b715115ad99632c65c1c65a371525cac2f42ce6681838cb1175fcbe36d4e811163faf62aad13646d5b8b86191bb4d6c6da9e2ae5)
(br 154
(k 6 9 0x9e95c6c5458272bfc8f815b8d3fda63690c1c6d67ac695f41ea231a31a7149542bd3764220e31ed2aecf4b4c7d9b0f)
(k 8 12 0x1969f07bd363693121658bb6da8c4ad1e5f85ec3d96c312b8a8e54ae224ae2e32cb1a3614eab30dff2b87ccc4fe2a21ecba58839ff152430f9d858e1f7d242ff959158da6c4ad7a22ead3360e0cb5d95b3b0ad5ec6c46d863045cf3eb4ab6a72b8a88f12b7fa3773061cad5624cc38dd8c68a568bcce1e0fe0b36955e2acd02e965258a88dac6d187ad53622b2b0a9c559a16b0f22f2d22e16b53959b715cc9643fefa5290f5a9bb211763065611ec310e4ad1eb5175b9c861e4851b4ad6317615d966dd4c6da8e2abd38d4456a562b5ca375532b692c6e2e15b172468db345ec860e169c68c71bb61bac5c27d972b22e62d33958bd09b659bb2bba830d1e2f5967f1a29baead431d1b8b8b4cf53395933aeb34237255e9ba23cbda3c861f43))))
(br 180
(br 112
(k 4 5 0x17690c14257215ec1c91a6b1b)
(br 154
(k 8 13 0x46cc6af41eb7461917658adc45234ae4e056d471b078d8bfb1e317133d0e2bd374a1832efaab2a31b838c72cd8b8d28e0e2628f46594e7d9e98d28ea8df55a8587b04a8a7a49d1f27aff17b075d865bfc9e8a9a877d6357b07a393b11f43276166c1a591bb3842d1ccccf6875f0c69f455a36859e852d838d5ec1c46d4e18e45cf438af45e9fc29e76c165b161f2111792a2254d4323717569bae520e8b8659b711939177b862dbcc3196c70a5a873d65a5683aae1ecd)
(br 98
(k 6 9 0x3d5d4bb1527e8d94790832e76c72771b878ae865cae430f13d909215e8ad72c6dff6520e4cc2b6765eb6e2a3447fcac638c7b0d761f4118600f6772d87c859705)
(br 147
(k 7 11 0x55c546592146c51ea7153e8aec3e86ff0c5c5d8e54c196ade26a7478a8a9af4569835d21f217fd944ad252564cebacb87858d97338ad0418ecb6681b715c2b34b22eb1508f6592b2565f55b35a224a6e8e436c46dbb8d2477f5da1e45c56d33659f6561daec44305215994328e2c347a1a672128e19ead0eebbc5abe332b1e2d5b99d4d9705)
(k 8 13 0x10f14783a2edb06dc560e87cec30d531da7f2b1ca54e231b20e256ab87a8e5bc2e9965a9f5fe54d8f36c4cea6ff10fbe9b6257537fcec4ce4347b289990723c96bfdb7151ff0fa083fe42cb82895d4c5399652cfb5d1a2dd336227f28e879537f92b51c30e42a3c3c54e2aff3884559ad148451e1e285fe36ccea8f7d061cee428bc3c28f15a9bfce2bdb290f22e0cb38af4dd90cec65887b2cff3382d445a8fe8392351c55923256cb479fc4853e246a3c851e71878bd39517237072ba68c3eca059065b1eeabd608cb31c23d7aab66c3e821962af472ae430f2a655c5e0b43)))))
(br 112
(k 4 6 0x428d15a91b2ed353d20ebd)
(br 98
(k 7 11 0xb323645e1ec30d241cfedb030cb356d84c78b891c5cff256c78787fa1e9b8dd6c909fe24e1e123231614793b1232b7fc3d6612d244ff076da9c9a93595840c5e0a121a9a0490bfc90a6b1b838c6b0463b344f6ca82c8448af42e99a5e8066b326a449b56a061ecb)
(br 77
(k 7 12 0x41d274847b88792dafb7468b3596445b62ae93b3521a9a044b5216181fd9b256d83f921a38afb76df0f65a3c72a8641d5b21e83a9e5641db60c69f36cb521ed165aac3958665888ad465c85a2ff2ba72a422bb0fa6887d7d079a872ad6231b)
(br 63
(k 8 15 0xab999338f97f5b15a4457f253746261e8292b2975d88b2c5f888a0ebf929ba2363fc31c6e66ab20edb5391b05e9f56b2b4b42e9052fa41e7b653ec840fa0ce4f9f6e6cd688cd5e8b29f642391b651da21f50590e95975f176559b6ad861ab4bf9288da3dba12d95a4207d6897b2b484730f65d0c5761e66495a8ed12fa8b8576faab5ec3e9a242cb82d449092b14387b2f6e14f1b4ac8da4287b2ebe445b618d60c6c1833dc6c860f35)
(k 8 12 0x15b67c3e46b336c28d238794382b2c10f6ec8d6621ec165a3c3745d8bb60d74e5888bb242cb82d4c998cd888bb2664b13365dae1ec7095a0b43598ba8aebd57d1141596ff0b34885f11f99acc88afe4a1775346dba48467c8d2b15190c143368f11658b30c759a5c4144cd570f59c94dd08115e4e504a3a7c90881ba8cfafa4490a4e1ecba188398e2b456d4446e0f8d87b042b4cb638cb0a79eaae1ecd2362fe2ee510a574ba21ec13e90f4157a54d1b6ec866a63))))))))
(br 164
(br 52
(br 72
(k 7 12 0x12ab593c4488b542556a2d6ba728c5254c116a87d74e526d349a8c743efa4d4d50ee72845f1b35a29076ae44a20cb6385518aaea2a8159b068282ab451c8d95a32d828187887d466a055b05664cc730add0efa8165c3ca0c564e0c1318e61ab2c319760f596ad3f8cb2cd8abd23624cb33b9153988ac6cfe28f0f0e640a6c5597617b0f659fe86395459a90f13e8b9472ba45cb3baccd831105d88c564edd)
(br 96
(k 8 12 0xb53140fe5d5043d4f88b1570f266aca7d4ebd126267754552d12e3d43ab415b994998e4f94d4b516a51156e88f5e8a707f5ea3c18d669712e07abd4799c25d66599592d22add4f8c5097599514d54ebd19617aff51566dd878a0c3c49d5d456822d11e4992423cc6388f42cc59a4cc6629844793e8d823a3d86375967f56a0407ab304732d867f16624f4f55996674787f2b4bb49915091b16b68ac3c55aec2ddba48e5a4accb48ce11ed1d167d)
(k 8 12 0x51cdd2f407abdbe9748787fccd515d905a3c946e95a3748a2ea42a887d2825d266878bd4fc94bac4449d7aac8771fc619b681a0ab4c31525a5152114d88aec4b4baa6a2d2ae51b62a27325cee14d8d974dd3f837a1c2fcfe5d2f4e2136dd12617631cc34d2686f5e893c45ba8704dcacce194545a2679cd3e0c34d174bd1334564edd5d8a6c45ca774a975444928bb2d25629ccb87af42fd8665b75021c307414559712ad772513e62c44bea5a164ba4ac87a0b47ba82eabd55d1c659664b21092e94c54098e31470ccd158d984fab5)))
(br 36
(br 72
(k 8 12 0x39a54db93c441fcb30febb4ab0417f2788b542d71a43eba394bb4d2a272b2aae82a8cb3fb0682314628659bca9a04c6c11e86b1ca6f0a2c3d15629ca7728a0aad146204409371b55845204c765845cbf11282c4832d96231541db6cd21e8290514527c3c658cb2cd82559a8871bc458ee3519632c659672b5593c222c18bd4c2550e26acb1a84b10e40aacadc8f0e133bb9dea65522a2acb332c9e446a663938bf4ac3b891c5d7ebb06345887cd52acb3f8409665dcac4ed164452a50e2ecb073c3915a9c6d36dd)
(br 64
(k 8 12 0x3fc6dc547fb7488a2acd0dd608d53360e4ee2a3745651ecd888658a516695609ab2d097598b332d2add136cd2c91112ac116a29465a55822547a254d52ecb44b8b34ab7447b34cf2b1115a8938bab505d5ae244a8fe628cb30c9e5bb065a1871518665ad41352ca55862dd66c16e862b2c5589398b3365a3c2acaa96a369b66c3c8bae230c1fd87656e824cce7f11536c86a36689505f59a3c930c3479266125608e8f61895659fc4564e554dd4d6a262a2d82ad)
(k 8 13 0x2cc2d4c1479cc871fc186dd8a8b76090f2ecad05324e4e318934d99d0e1822ac9c9b18272d34878934d84aee31543e4f2d14348d0e0ba2ed0f272a92322b1150d353188a9ca5d4db74e60bacb0b516a60cb45a982dd65c3c0854d2e857622b5304514bb156eaec88b94594c27285560ab4ee25a59511196556ec54374b2256475684396c4391d96117a097332d74ad14d31911438bf8bb7576c11658aa22e53fa542a832cb2c752819d0f65b04e54a85919ce526821d2ac11e825d8e10ecb0b6c34a86324c9aaa28730d16c13955a126cb196c7047c465656b6c88b959a71)))
(br 72
(k 8 14 0x2a30f54d051eea9a0a1ef4521e9297a1ee8f56d44ab350de48cee0bd59b362f64677dd88b32c4092b39aac9e29a6ec4515a985f5827d2aa1eab4166c187a2abd099a059632d465988720556dd2a888c5487a2228b118ae843de220cb66c462b5331c9c5fa560ba5f17a956d883a5491ab446cba5aa46bf5d81cd7b512a30712639c3c254fa6e99b110cda9a8aa8c55967f0d5aea9a569115cc7bc6c0d4522fb6c2fb2d9a9b0b3878cd0cb4d88a0ab7)
(br 74
(k 7 12 0xbd8a98488911a6b9428e2fdf4fa5e8baa68cb08f39934a69744b6ae8a9f4b4aa2bd92ad449ce1999ee49e2a2a30f0b549c9ce10be8f55a1025b2d57a10ecb969c4398cb9183b4988f256cb619ff0e093939549195156d960a5867124624d9621ecb619fce1278a8b2cfb45c6ea9b112565e95b072a25c64f15a98a6c4459c3d6ec1)
(k 8 12 0x6109b23ce6374eeb506152836cab4d9fc8f5a8c11825fa1c5a825ad49f60a3d7a28c8791172969356569b668e512e4548bcb50545b348a89309f24cab7daa89726a8b1e84f90f63df65ac1569c44159a4156a25a32e4ab5157454ba51ca1a370f4164a51daacd908cb2cc66a7c59847ad4cd65c3c20a9b66c4421f7d4d50566ab4c22b52b143878dd56b0c5e85518ea65bacc43ede9990702f51f43c3c3e8e0dd87cd6a2cb60a043990f2b511478ad15a8f1166da6c1a4d4d524e9ac447a136bb5a82e8a3c164a6ab34be8ba51d1592ad6421372528f2110515f2799865a568f26e8ecd136237254464f1530818f533859655a2c8a893c5459c3e8e4cc8aab48ad1ea61674727a3c51dfe243278aa4d827d)))))
(br 172
(br 52
(br 138
(k 7 11 0x63cac249824aa4272cec56d860ada0c5cbd6d89f2b4e5d2814f2bc6cb4ad2f4e5c4b148b862c1c2cdfebb20ec39da665c483cee3658d7d31d1b95d7c5a836d4e711e85096a5d142adae95d2543d2f67a46c2bacadfe2f2b0e5959825759556cee5b51)
(k 8 14 0x1672b87adcc50a3d7d43ba8d59685a4a8a86ea7f4d57a03dbe9f4a88afc3d6f2d42c845d8a71565f0715e946560c599cac68a9a61574688d16eabb698889ea43892224ceea4ce5a24853996bd11b95d352d3089dd1e435f09225661ba97590d0c688715e89530ccb6387f1967113d4aa6d560ab68a9c17468e267a45e5a2569b2b2f6375187ad496832e57332dcc58889997b754f490df5410256a738c86a262cb60e4cd1748465a5a29cb52432d38d44266816e8cb3f8dd1ba9eb2ce3430a7598dd90adcb488de7e7aa8cd61ec107f5694d888ab25b5304dd6f3295c6e2ee5))
(br 56
(k 7 11 0x12d17a24a42708bda8951384c3150e14d6aa087da67a952d28aab47a43c4852ba8c55ba45d3324cb7117658a9b2d2a294a9a564351236e196b042f52d2d2a8cf5fe0bd8b93311e5e92b3d95d4496c861e0e72b26ce105dc48609752a4ae5a12bc4df57a4adbb518aad436e2a4465624665c5cdb4555a46c9a91f45642810ab50af4a1b1e1ecd)
(br 74
(k 7 10 0x7087f544e12ac543132b136bb7f88da4b510929fea29b3862a46c1855d486be550fe2f64a1fe9b5187ad454c43dba559a84715148dba4ad6ac32429a89a9bf0e5449e20f514d6a6cb3f9412d5c20b387b7487cb56ec1)
(k 8 14 0x8f0e63d0ad499fc26cfe4544db34bf5b047a6c7f66cdc0fedb66c945461e2a30fae8bf4dc83c9495b749990f968cd2d642cb0ff3debb4324a375255a88f4957a23cbf19a5ab2cba256ab30c87b2d5b513f92d1caad0cb346be2b48a976a2cd4d8a09bac1050ab4dd8bb9447e1e5455583b366a43c6da763f21e635ba0415f96d3487a5ac49756a41c479370f4559a4d427c671972daf8679a9fcb70db4f9969b0d1457122ee4ab5b482e8cb2948adf64ab528e47e1e8ab364221e43c8f690d5496fb2145429acdaf9c32d22a1c32da6a4ab5308659568b07fa190f9a9c28f11f4f73251dfe8aa4d827d))))
(br 114
(k 6 8 0x4d5112542fee22544a974b8a8271c487f9d54192cb409b9dc54a1c5ee209b7fc6c8dc5e6aad04dbfca1c5e364568245e6add)
(br 96
(k 8 14 0xad0bf49aec498dd47b2c32e4e41e6a26aab32cbab748db165649ce12a22b27691dd496891cf66a70c1e428b1760f4385261dbfc43c7a6ea3d9610a6eb2c544e190a6aa723687a2e41e6aad55a7c9597e7d9862420cf0f9a8f424d35879f443d222153ead65b1c164829155a18a8b07399825e1e4b444c6708959964762a3c4ceba31a44ea27cb705d9ab1441463228cb18d0708f1eb166aad4285b2ac99911a38a7629c28f1fe933eacc269ba20e635747a0b3375568b23cfa28eb313587a0e630ab56847c3d07659fd220e61ccfe9f03d6594e8b0ff55851c8a7faae8a41455d141a10f82933546eacb1ea3ce2bd)
(br 90
(k 8 12 0x8baec58e66a28dda99cc88b1c3852583a22ff0fb3fcc71a2ab4f826cfb711648aa0a955d81b2d10a0e29b2c86d89363c84bd5d8c714e4dbfc3eaad3e43111223631b62f67b714f9332e35345c6eabb119587148488a54659424aaf5771b071a8a8e50e0e1fc717f89ea5b071636dc56824f44f4e2121a3a7a71a198b0709baf90a2a6bb6964a294bdc4c56e230c5e85ec868ecb828cf0c595b455d12b4a98968b762267)
(k 8 15 0x11670a54276a39f525b895f116d2b7622d10a1a894728f715064e629c2bd2fa050cdcddb89f43f94a27aa3d7cfb7d147be976ea43c82b743e9ba51c50aed7a35b090f2ee4a4ac4ad670f14a499754b52abb6ac842370f454521047a10767956d48a462453997711970568832e4e62a82d18a857e6ad1908f67a56c68c1432da37112a9aae282818c8762cd465b447b7d12387a6ab8887a237d4d47b5d07a0f4c5b89c3151168d899a8eb8c146a9c23dbe82887ad59ec84fa2cd15568c7254e13147d8632dc53b1566d196a14454144eedb2cc36cce8d97da8b555a0735999c415aa41422944875698c568631cd967f17e598ad65b157a09ac3d96672568b2669a9ff1b2364ce0b212362566597a6793c55ba91))))))))))
(br 96
(br 125
(k 8 13 0xff29e6611253cb63e4b41772d2b5671f9f8547123fed211fa9a6685acaec2fb3799c7643050b37f865ea6b39184e566ff9089192390cf45e89ea0d535264662d052732390ccd4e0959e8b7c8e3b21678ad2f52b058d4f3d59cfd218fc1c5f85dd4d6627aa7958aeddc24b5faede43fd777d1674913d5392b2b999690bed66675d15f4cd456acf67f1103dc76422a72f8f8bd1fe3fcf2a91fe9f2b41169954afd762dcad12791afdef1b)
(br 105
(br 138
(br 94
(k 8 12 0x15a8113741ed69d94595a3c2652a9e93d0945b11b2b2ff129e6663fe1e01e4fb537fa94b30a9bfcf2950abaca767fa8642bb0ac9c54228ea119b49047a556a41d2b50d64b20a9e1e4221eb2a1348a106b20d42550766585254e820c32ca556b894c90712bb311e54e7241e934724216b53c49028ebfc2a73d1c8d10268ab5316a571241c97caef37d2362375d2bab7a83538f8ab46e5646ca9aa2ff65d64f27f0acc7ea620cb58d8ab02d71b5965c6c4c895b88b323caae24cdd46b31f9d81e7122569092d3dacaad372425663e23cab83d4e8e3128710f32d332f18d9d8671f6a721266143338387956ca8c94955995165d65fe2ee8fd6424f33a4933a9e268289)
(k 8 11 0x25a56acc5265a66b449592b3c9219c890ce446e57594085ac8446e575934c74566fa12b42d663a16a99843c6e569f2cc4393922556d12e95917d979f41572bacc74cd40c443fe6610f1b11f55a1e8b133ac8878da5656083df4fb592571d9093968a947f8a78d8ff43d3303ea56b2978831771f9ed4d6623f3d3348de7c4f4fa66a834527aa4c3cb390f09f3c943116691d4467b336891d0fa1f450b36b35323e1f5ff3b9084a9f49eaa68dd64a48d1be96367cb52fb33a98419f42e99a9f8dc445653d8dc765699))
(br 135
(k 8 12 0x8da2466a3e9ea9c3feb64f53b53b1456d8a20465a3c336b24165aab46d4f670996694e565764bc53532cd6282ae8f8d11b19b8d53b15a20bb4ca5462cbd6621c2ca54cf5ed2441ed6658cb33ca2aee86062ace3f512862ae3f699d89eaec27cb3e9cb3dcd52c547e373523a67a7a2ec5dc1cc5b2e8e28acb33c106952cdaabba194347c29c813fd968b0c5aacd5538bb29d969f1476289529ebfbfd760fa810faab26a8fb554eb39d81e4818e9435dd449dcf51f8dc845d44f6b2a55382967a8529f1fa093d88810b3b4ccf427d4ebb0c6a2d4ecfbe866a5e334336f32da0a649181dd3d919957667af68a3144f4acd454b35302b49b330e73118d8b325427d42cf08910ea910e994aaec25fa34192f1533dadb14315335444a88754cf50a9a94d4f4cd8fa9dab2b)
(br 131
(br 153
(k 7 10 0x1394ac6a86aaed53952b26a92ba0853acc9ca56d188aac1474ab5642cf147167236a86696996d1c3397723ac866b441075d688ff59e5e2218b9723f2d2573da0a642cea6152bb9f8354d347156cd90c14559234488123d9e16590c154110659ca13fa4b4748d76bd)
(k 8 14 0xcb0ab6695b530a9aacd1156c5c84974b090aace72b1392a44b8e843cad073d12b9692313255cacbba579f1661128b7fd2e421434b4ac95242bd3f84864695a6495aad4e4d496b550512b12b1bafa0a2b5571da8839a6453aac2a54e08b4cc852ad5095a56d612b6b9aa471b9eaec25d4a1a254921b8a4cc64741ff47a5a87218291b24219cbb549c4cb23a9e8d22ecf2484bb54a9d0e0b0ad3218e890c74cdb2a4459952bb4cb142568f5e91d96896a9c488896681e63a969254a4f4cd508a762a2c23e8ebd29628f2352d161aaa55d91d51e569590b3c2aea6242d52464fe8f4554e56159a3c84538a725d8c24a4854e4b23b9baca474f2b25068aa997e9614f532f6371f))
(br 136
(k 8 12 0x2ae6ace46299b270cd4f6363fc6593d2b6cd2ce3699a8753c6e7e49c2b657e6687ac8c56693f9ec6e569f0cb47d2614acb5d9334ac5d8971f0b2ccc4ccf50f1b5390523614283236a795a1c415024cb358aa90833e99a23b1b0cda9c9d9627d3d0cb4fccc2967b1b5382653ecd2372b13e33452d34998da9d8a2b6b88b3391321135b2b2a755cac9b9571d8fb4449ea64cc559061f5231f5387fa64d55d88127c9e94d4f68a7fa658ab3)
(k 8 11 0x314a59325e8a4a7c21d2aa5a889f62b2c4851e11ba8b2d7621d2f52c9b95165c858b1d05e93b4cd3eb35da3a0b3ced335dacc2a2089bfd457abb9db2e4233c4d5962f4d559aec50d66296ff6599e50c62b2d9b21938bb3346acfc93ace1aa66a44bb908d59fd2c35642355259fccc2af163156614f47152599175b418c4a6423cab5eda52217a52a2c566c21669d96efe81166ab5689912dacb5453aac4a966735dd4e3f05)))))
(br 101
(br 98
(br 76
(k 7 9 0x49a3cb523a2454e1072d52848ad62e8111e4848dcad068b05b7f8d63fc9196d4e9f0fa43d9a1f4cd0fb69148acb365a1075908f3fe1f4d3c813e8f8bb360aa92228389ca1e4760b6125b534091d21e7911726c151e485432432b21f5b0bbacc55feb3)
(k 8 14 0xad12b45a9c1f50231c8118e9756846e568b3954e871020f2815388ec6c828895aa055a15344c140970f49cea2660f34f29327a5c3cd2c7246ff16a908d63c88e9a60a8159879111278f22424f1e62e8107a668833c9d443f327f98d23c938f6c799863c3d272423cbfe970554a4c4093d10e7f9743fcbb114144148756a051213d368c78ec143a820eaf0540b35520ada996c635641e91e63cf487887c5e8654cbac5e670534a7c9590563a4222f5525b212484f91b459749390f63a2f053492d21e49a424f18e1020cce22d9683d8e883106932664ce5a45e7a8f36c1552087a4caf1b20456505908486b31b2062e8b0578d9fe40aa414c8b20a3b8fa9387b1cf2a5))
(br 147
(k 8 11 0x5349e99b170bf52e9aae8a966c44aaa7256a82908990f6a92e6cfc3e2f051212a3538284cea6a52671139a3629682d6ca9d4448eb654ea2477faec9695a2d68a34556165a2d74a5d362254c90a4c546420e7698bd0ca9a2f3382b3c9a8a9529252f34d03a9e556cd88bdc5f57a132a4af68e336223dd2f25ebd07dae9ba66c4636055be8121c5a3efb89a3af4b5ac6072990e2bdc58a3aeb49b9d0466c466715)
(br 154
(k 7 11 0x48490c1c7f8b4ace770f0b1c3ed20b358e1f513c90f0932f63b1b54cf439890d947556c4ed0f5ea3b517f848c9319bfc48ae6879730909e57b537fd44528f243d533d8daeca492143cf2cf0ccc6d862a4a5a18246ca3ac6e22f7)
(br 161
(k 5 7 0xa53fc2a62e5d92d5144f9672c66368aad9f0f055d8d21878086ab87b3cac90fb392654cce2f05)
(br 168
(k 8 13 0xa695568958bb8ba545dc865b592a62045d8e41e96a1a6d229733a4df415499dd4f25ad661e072bee24be96a6ed662abd099c5d562ed2b7f8a7039c4ab209f1eda4d2bb05ea9d6b158dc741a55933d339085e967b491dacb3e2f050533c9532faacc6e2a16a5d2b244a5420ec645586999e61e159b3c6c99a9290c3c25773558938dc1c2ee56ff8e93354c53a763366721829fc828a4a2f0f3d890c1487af54e45c2963a12b3387c6c5e96646d26ff5d9eea9)
(k 8 13 0x41488d4c23a56ece0b171ec888ff17a5fa060e09721878bd0ee66c3d11416661325ec3c48e1e88c6e7aa722e12a9097f330be43e773d8d91d4b4952227910f3ca0b5b7faec2371d88bdc888f244482a0672345321875b2574721f334496313ebb21ecf3dc4ad2187a220ee67c3d114492d3ae2446d5a0d187b3cf75596354c87ccd4e39bc92143c87cad1b1673de2287cceca2a70714e2f4d155c3e7a18717061c5e1e7b13b879fe43e664cd3b9ea9c4ee367faec9984b88bdd535f))))))
(br 97
(br 91
(k 6 8 0x11f0814b9328320a63a8450d062231b3fc2be838dc56564145aa2482aa45151b95b12998fa54222c74490f4ae2a52deeb3)
(br 84
(k 7 11 0x10510f3c8eabb0c73c88f91fac9e57a82a248ea0a279077fa4c0be46d069be257a2b4829d526106bd10688817e1e8b21e835e9e43a95a22c835ec1576a107b4180cb179b89ec4636831054d7121951b3fd4a2678d2373d4cc1d7611b41a95ee31c63a9420b5952999237693acd4829053a9054ce263e953121fe0f275254f733499eeb3)
(k 8 13 0xacc6ea241d2b57a54cf3dc46c05d41c6c829ce0eaf4a9170af43e565da559e7bd0c46e2e0a15e849a952b075d8285070f09baf54243c5dc852b07679ee1e44a8812560f5908f2771f87af423d070cfac88fa2502b50f2a54a95b1d12a2263e07b50af49517b4367c16a2297235442e6bb909ef652a22945d9e8508a47389504116a15d9ee6904aa9446e1e36af576242879e59f59087a957656d266a7113220c8f5592b04f46bacc7c5657a475028f2cd4447d0c54415d767708b2b8369d4652868f95e36833c92b106a5d0d32a54a91746c9da371521e2f43ca962b2b0bd4562e3951722a4ce0abd8f8bd14a8e83caf43ca96b31595d447b8cf958566470f8fcd40ab8bc150647d0d5a7f)))
(br 93
(br 141
(k 8 13 0x12b054da54abf0a8c7c2acfea75e8c52fc1feb2a50acd4ce69b95941af62e27b9f17e9118b338ec5422eaca43c74394e8f8565065ad439aa1e570f12a5a6663dd3329723159a89ee2f4a5d7ea657d2199cac38951e38bd2567e4567610e3d1aa9a97b734ac9a94d2a2bdb9951959cc255aa27d4a5457a53a9d9d4eff12d22f3d5493da183eaa58a2427f2724cb149189ed0c4fd440ee939bb162f595286287f314ba2b2c536d744ca762d2958bcf448646544bf3162f2d6a95f13b9ed0d7a27f2118b1517da1cf490a7245c95aa54928641c871245ca9486b2484a934d463a474256a2b2a0c4ee3e2caad13bb4c76a37327b4315d50c29f474b9ec8e6b070c57299f1f43c9355220e6a4fd1752cf79b8a929ae58f842d7d4b0fe99a7e4ce1e4ce2f3d9587924e62850a94ee4d5274ac5ce523a3f923a288599aa57f11)
(br 145
(k 7 12 0xa6ce58a93c4449e22050ce434aa57a4f57721c2426f59c9d330f17b0732d14264e545c738888b98b331352f4ca04ca2e3ac54d4e72183cdc49e2e18b2d27a5e44acf6860d33d9a98b218393d0b4cf6772b29613b42da67b350a7a9c316deb3a38538c53ea6429ed229ec2699ec861ed51332660c519caeb70f5395948462c75664ce0eff)
(br 153
(k 8 14 0xa9a56bd53bfc5dc7341a562949bab6955fc5c29cd54753e4a895c3d7a26ea502ec1d4e9f105294414d5448e712294d5aca54ac9758f853aacd58784145a4ae96a77faf4ff5117e418952b2dd4dcc6055ac2c6dd57b4712a16692063acd8cbedae6f17838d52ae1f4307712120a697fa9c4854e25b219bc1d3e1074c9cc90a0aff09f448bf5243ec8532d559b1443d154452a3fd0590851e43150ff95c3c20d1fa9c157a4148290532d142965fd7e2282b5490a0aff598b5e5c559aabf1aa20f3687d0c9ecae2f272225962e45e0e0d22f53305057c5d6b12aa551e0b3732827a752f4f21d4dd106bd82a848384391d658bafd5610653a1c8388eda6229508bd34dd36a724f8969b4bd44c15aa10562da4aec4409cd2ebf2b4393e17b594157723a90d844a9894c8afcad0f4b31a9c4a8257767b4c9214149549acdfea9)
(k 8 14 0x16ebd90a2b1f15990a2aff26b071158388394e2e22f3747d0720e1fc7bcd62e47c8bc1f465313f8fdcce76312107d90c55fe2a2bf8b88adcc4860a8a94e3f5310f83d0c8b890cd44858a99242bd7f89a895a898c21f473fd32c51321352fc3cf6a96aacc0c5aca945662ebd8a89ccf62226a22eb350e1ebd2829922a73a29274450724e293275ea3a88a0e8313d3de2a106539e6236320f43045a948baf62a52d3d88d4d560b3a5c9c4395150d2a45c8ed5d4596854d4427d5262d1e43070a94d50e1528337427c832dcc695a184f4aa264be1f06f4ee7b8b59c3daa13f53c749092b0754c88a1e0f64caa5274a9ee2a44c94ec590acdff2b))))
(br 89
(br 153
(k 8 12 0x22e22f0548917a09057faacf71ee19188d3c639ba92dcc4c9124954949e2c2bb112a70549d2d2b31882a9210f8bcf532932826a93d82a24ab271aa7b83a8f620c1417cea9510f419053a895c3ebe99538a721eff09620a4b53d2c444f28288f17dfeab12747e0a5244ac4487a4305a5887a548bc16b67b49aa4958829a40f25ac1482a0696930d20da20c1552d505496ea671e565d6422426b52c7f8ffe3caf2e242752570fafa654e444d50aca9a79268792fcfa257115754d2ea669220aff204549fe1115fc5c96c15029317e4b5027fa643597e54d3d21f2d82b56b6c5)
(k 8 12 0x52c3aa2c25c3d1114954e22b72a61ab0790890c3d6e1ab0f9acf445d355489ac3d6f1f05bd1622f706b878a9c9ed62436b24d473de9214b9c84f4eb4b22e43072764f46a96b4f47e970f538a4a2f0f14d26481a29ab11adb14355520956ac3d6e4f5474444753215b42a3eab31d12b78a821e41908754a848e7b0f27b5f4caa48a95120458e7aab29e4ec1a6a3639eb561e7fadd4e22aab7b91547d211e4f71aa21f4b4bd32204c7355075b25e51e427b888cbc3fe3b213dc5222a9925f5b223473dc9b4913988899a2842ab6997f9112430725aa6a7b0f6aa9d8b2b))
(br 149
(k 8 13 0x2232724e330be3460e730b9e7e0e4f445b762283073bf83591129cceb62d6a8cf4bd2b506891535ba4e2a6b749d1211f41d4cac959b182fa7941af6a7512c6998419cd331076388888a0ea75f0a4d1d7a52623273fc549991e24e1d66b1741bdc2f845cf4cd3883a8fac710f9e99a174cd99a7c8b4191d22a63a94149a1c3e8241e6a815695b0433f8b50f27d31d2458e6a17c87d8cfe93a0da2cf08aa7b5939885296630859ec56c6a9843c3c52d7a88bfe662424fa1ed52424750247cff2670f5ed644557a43cffcd91d968810ff5a9a4344d23ca94a99fe87af6b27fa888d9ccff041cf61e2b33d4462b630895ea23535b89ea1e691111ff598d883879e66aa7)
(k 7 12 0x535112a2a1a44ff0b19d6ce87aa220f6920e879e66a59c7f8bd38d4666a70a9cd60e0ea9ea0c9e96e9389927a5ba4f393aa1ed103765f6349d06c788c7c2a52703aa0ec7358b854e4ebf03a9e66aa788bdc978b9d9d4e5660e1cd5b34458f3ee51269db1d7e4745aa2eacaf445c11fa99e507595ea3a7fa895b4dc72d8caa932ad97e8fd4d6e524a4af4516a6526e68f9499bc464f15))))))))
(br 104
(br 98
(br 109
(br 83
(k 8 13 0x58c4f54bb1ce44bcf296c3454a8e2a63a11ecd488171d2aa67e758884b23a918ac7ca881ec752589e9d4bea9889110b9ce6771d8ac6c4891d248624ea40a44f2475522a4a5ae619436a852d47a1a244b540ce6e252c3c87945d4c204f24cb4cfe14d222cd3aaa43a90d3352299a291d11da8c6c8e93f2d1331534c1c455664466647448a57753c83cc8515a891115288c767e5cd5309f49d9c20ea699cae36ff)
(br 155
(k 7 11 0x672ca8388aa4534be47a9417d1b499614d50621a9ca45425a81da3c88a0d52bf1061cc8aa0a8348886a4542106cd0ca82a2a914cadc8a9112730dad8add8e2e11d49ad451e3aa97f87334c48d4e3e9b08941839a659a48891528499dc9b5a8ff15b889fe831fe8f41d529f)
(k 8 13 0x11f1664fea7471521fe422369325c9b5ac741b47f54854d14b9aa67f909d45b9235f91f0e646d26bfb9854e0b1f4d833a4d4747d669124612d86c8e9e49cb7a9e46d1f0d3fe863fc8f02454a47c34ffab51c8a9ff97958a1a564547b7111b54a2a691119c8cd2453211b9ec4553450a58d91b13717a185bc36567fbfa0c4f8ee3541119c9de4f0d152ff4d86f25c2d61a671d49f1fe5e53986a456624e8f91f9c88f9a69b9599c6682fe7f11549d416aff16ab3bf9273ba7c7647c88a3f390ff549d445d364542664e9cc35668fa44be4543362241496de53916e245676986c9c1332d86c8c4af2635459c3545b1c5d075b1aa46c4cd154d4744fa9a8ead454b3622222a2c9c5fc6e2a09f48a9425e2a47522b304aefb113e9218eaa5ff49)))
(br 105
(br 83
(k 6 8 0x2a44469a8324410a51548d29f048a04f21b48f41552267072ce4ce0b0f34a1c12339248b4a5b0534a9447a3619b110c70f4183362b1b19a5490b0f4f890c7483b352299)
(k 8 15 0x49c1c4d882d2d1b49c7c8f91f5eacc5ae9e1feb309f86824aa5fe54f2e3ba6c27d7aa9c6e864448aa1f1b06354f567bc365621e8dd0ca39ef2bbfa0c2a4ee14a990930d14a3c93244552ff2053620472a1eff14a1e57b0d5981ae1a7f9273feaab30de27d1b33a6c7f8998d87fa0a7ba7d0f59dfc82899549dc4089b8dc7c7624c2a5221ca7faa50e43d4a9b1222454ab32f8414b72743ca9c6c46ed6a9cac4091b0a282c355210ea952a6c4150f408549cb11455fe20aa5122bd86acd075b23654c8313b46c77434783b866dbd474fc3c5754d7f8998dd6d3643c668cd8dc465620b530a988d14a6a222a435a4441922794cbfd67491fe4854a11ebd5791d5c4445526314b4d11141d52994980caa926622cd3dd3f37))
(br 89
(br 149
(k 8 16 0x484690d2793dc12e1a43c1324bd3cd70da58b3c3d152a686ce65e7b8c70a94be1eff1ef4f1593c9ef7f41d6c43e5e43e427b84cee6ff17b451324b86d488a2c852f3dd0626491358b2a670fa18f74bc7ba6c489326b1ee9792f4489935eec8e3dc266427ba0c6a8f7485fe890bda29217f9ac2f9713363a96446b64551143f2f4f0ff3c9ef7f148b9cbc5ed147b8f74bcca3dd2f4190fa18f71ef451367fcbc2f68a2be5fbb2389928a97a6c3c85ea4448a04d6290be5c4762287d3c3fcf27bdfc9b4916a4844cc344cd1762294999684c90aff0f24cc36b21e552132852a44ca3e42c85aaa7)
(k 7 12 0x9d86ac7e3a87a9c88d24a4d145362220b1f0f6416ab1743d02294a6c158e20b0f6a84cc550f7fd6cb19163fe7654d0f28f0da591143d7f2e29788bbfdad0648490a6a4f52f20f21cbdac43e7a90cec07922eff3d87a3e2bc4cb8e6b048e1c69329e60f4b538476971143cffa48a6a7b1127a97c3cff14d4887fda67a9783ccf52f8786acf55996c36b723))
(k 8 13 0x334536235526f1d08aced2b2be9ddfd4e4ecbf1ef2ba488ec566e222bf23b370893a93e27f0d446735b0cd2fe237f498b72fc1a47ea717e0bb2b27d4e7b14e632fe23b159b888ce6b69341dcc9b8a747ed627c57d4f2b3d90f9d87bcdc35522548794ca9cc64dc8bd6c27d9b1119a8ec55264752f256223159bd7c56d4256e234d25e7b8f75fc5d076314e1674bd4e41caeb6484797fa2a1159cafc20d5b5096acd88d4c3dc22523371235b86a1e3dd7f52487d6dff43))))
(br 103
(k 8 13 0x5ecd443d7a47c9c1d4953c92212a25506444c67920e91578a19fc5294b88c9d6aab21e43c29a6ed260a91558444974b1055a844c15223caae4e0ab352d6a586ac3d0dadc9e461ba910ab3513586a2e52c4898e9243d15445bb2710fa884e4f2992442455e4c97eb62969245463c3dba9b95acc242993c88e9429092a7925a4861a85579212931d11d9c91d90c1c95a924f67e2849e92673115abec5050a2a9c2132853854a18c87a048f48810cfe0867f111519ad3e2230d454ea1cc87a8d2a7920e5740a534d46fb1d87a45562543fa25151274c82ec9e2a1fd279c9e443d0249d1e915e85588e9cd470f05fce6a387c1428e0e0e6972cea38786921f052f6a2167398b3a0546089b1d9d570fa19fc5e90f8292b888aa05952a3c48aac87a8c8e146bd415113fc9d6acb)
(br 123
(k 6 11 0x5282b7592a62ea55f85a687350ea31c456f1b0a512a93c8d7e2852f2a645c8d6efb08b9469b22e86aa54a08f5489b069a6aa61aa50bcc36be5064f115ab2c8a92b868435272728b234ce22b3)
(br 138
(br 68
(k 8 15 0x2ac5eb6c2d63a4ac53b6c2ac21c48d2cb5ed44254e65a949598ff6d8c704ab1e5f118d84b51765a568dc76a29b12f47d662cca8d4db647453a5e4ad378e89bb6e23630db88d4e36b70243534368f2b02eaaf125aad2266aadb0dba3a5f715e8c4af4931b62f59733a085588c9c5a84910f9ea4a4ed0aa519fa98b39987fa7c9dc3f3233466e26d299a08a0dd4a9902b8ce4273b93c8cc9b6e21e6fa39043e5e3d5a575bed448f95e4f83fd3347021caf338a5335516fc094743ed341368a0953bed1d3908f558bba1c2ca833d4f974f254d0f0b21e97152ce56b895e84fd4d3f574d28a129452ad6720875aa97133d88b4ce1)
(br 63
(k 8 12 0x36c519b71138436d22236baa84b0ad6a20fab52426da4712bd11d5f8e112b8e853c77125d2829ec456a1061d08197d457510f5195349c99c3cbecad57895e8c6ad4e101da0aea23e2caaf1243e4abdb49e4236b58e84749fcf95fb3ad622624a0c957a0db5ba948ea4a36e22b5141ba8a3d4d7192af4d24748e8b788a545fa9493490f26e8510f2815a91b57cd305d558ab144ddafad622708911c2bf11d30922b70fb1c31b5f84467a8ed8c7dd4cd35b9254a34c6d9a6812be1b681a88519e440a85a6390d33cc748d87d285a657c8d91baf817d0255185a6a11cdc57b390ba3c8b243d9a0551e59b11939c246c6da37273857e0a36d997272fa3684f9f4f21b43fd3e79c4865a7ca32ab4d7a47c8ec6cada564ae368fb6cfb11b47cee27d4e4dd2b41b4d6e99)
(k 8 14 0xdb19a2ceb58ec6c16a792045256a698ed44245b616b1d107111b620e23538dadc4094a10230a96722548ea95693485ac742568da7d6b113c8ab10a9f16e834cb4c36e660b53c8834cb3622327414448f84b73f414464f5319a4e6be0b9cbd6a31cb55fd7e3b1b4d8951449cd7c992acb19639bc756e294af1328891d8dadca4834d054a08f3ca7b5327b3927e2247c5266e9ea5f1b8ead5a670a4c2dcdb8886da446d8db92add7a709895045594311059a463a286229b384888954d9c3693c80ba938dafc6eacc8692205a4f2ab66e7d2f88a8327222b189799d66515691231d8d8b4c45b6b738532474476375f07d599b64444ad5b88d4e36b73867275)))
(br 143
(br 68
(k 7 11 0xfb2c69984aa36a9889f6ab14e21ed325687a4a9c9e44164e2fa7d69a4556bd236475056d911938a6a94bd14d49c4448c14267672232b55c3da6b50ea9c95d8789cc45052bb0f268d5122a9956d35386dc9c5e891a990f55b4e4ab30b49696d946a9081145b636e9ab58889fa42db242fb828346a79dc6c538d34acae1eb7)
(k 8 13 0xcd47d8c90963669cc938432fd6cdd09ac3c5496b1155c6c255522a56e49d6a1235323b3382892afca383b6cada6e2557e54d6efb122908a5aac954960e4ec5091eab8791d43c21e7352a6c1e51e2a7050673cc4536ab5a9394143bc3d6ed31a64a93534e4a152751335ac74137376e71b5b91b13f666b6db93856c8edc4ceb569ce6222a4a7836a6c9fc74915ab4c488adaa566136d324454a671d5ab6e0a51cada6f3912db8c75f69316623ab52a6a212279166a99a809aab48ad5a62a45c5521531b9a9d6222d4791aaa90d55492c1aaa96d9d40da66aa5b629eb2a6447aa5a6918288d92195adc4ad675109eace4658e373508f2ad4a2ad6a105b7952915bb4e1ea7))
(br 83
(br 153
(k 7 11 0x1e4db13b2576365c3c37556445971b10743c3fd7a5ac6d560753c96aff6d85ec3c59e1f0565d447f90743daa4750f8282be22db0ff8ea648ecec8ec148ea374dc48484db59bfc111519ec96a65670fafaa427c27d6b1b88883282668a54169a91838132cd3ce341e6cf6108142acc82a765284b0966b4389ea2216e34446cf6155ad61ed3)
(k 8 13 0x90acc474bd90b6ca98932a551153359f8546a70d2971d90b2c59854d57514d40f30d49aa5962a7510f29fcd4166618eaa5b61965a8b5a882d6731d48d2c448ab3995f2b69c1cb1935598ab2ce965840f2cb2ce9eadaada70f087d8d96132a29ab39277215990f58d2d36d6e5349913f11242b8c3da7231a614f5b9a7218688ed9ca99a691afb2f31a2e2a9a28225a72b07969a7d6b118d8db4ac95a47392461672b48e3b2127e16a9b9591d27d264189b32ea691c6dfe28cb315d14659c86bea8a6b3b02659a5656aabb1809e892650ab704f6aaa5672b19613bacd4454cd6c71b16615217a3aa2f2eb35b879334a99ac8c3c8a55990d2ad1b5b827cf221cab28c4505112a55ab4e1f3d))
(k 8 12 0x88a4aab36c2d41bb0533a45563fdb68dd0c518db20acb5a88bafc5fc6c49e2283b2d567f09c9d44ac757e142795994726ea4ce51d5ab8412307a995e23ca68894791d65c44a99ff0514d9c94d48c1d6ad31554e48891d8b91123b17cc93cd32459641ce128f05052d353d9c8329dc8f4fc44289f66e828c5f3b984899b91165c756a16758ebe8b8799392782b2d8e41cff20e4f1fedb20e70939888dd8e9e42462e0da6ec5eaa4468e3fcfb8ec1566a9)))))))
(br 112
(br 103
(k 6 10 0xbb1330d0b34ac1135928e5a6573d86cb49ea0a09959cacbb86c854a791320795295a82c365a43642850ab099a4e3b214a9114ac8e88553c853e4f5211459fc444cc8ec84a2cfcf62669f53c1566b5)
(k 8 14 0xb34c86121b6910d226b3a156aec265768525a5163e29d7a52454e7a830da46dfe22506ad23e41a66a7091cb61a0f622a323ea48a2c7e7e28e96cfc59c9e1b055daa45693f13fcc93c7b548bd2b444481434ea5e91d4355aa95384cc34850ae90536bfd662cc0c23ce36b69ec365a5c642a5089308f2bd0f24144ccf442d44969214b4f249e0a2d146829261a0ff0d28c216a321121a98598b3b9c364f057faa576cb1524e64216ab34848e81ed02b559ccd26246a910dc78f42650a13983d4d0d3c811707319468128f0d549d4548a983845aa61aad538772b68b247537b84ca425aacc52556a9444295ca0da65a15522a49e2b626692a932c6c2924f4f2a50c8da4ea9ea665a90843d443f94955e4f4754c3576bf))
(br 136
(br 84
(br 98
(br 102
(br 109
(k 7 10 0x16313793ce430d06498874bd458d98e29b1b11fa6d158932944a291e9909b2e29f27e41ec7453284fd163649c8fcfc659071b639d426517266add7dad2293347efa0ca750654893f7da28bed7d1704543a2ea1196b5b2893dc426f6593ce60a81)
(k 8 13 0x1ec43eb76bb9a0c9ca8b53173878b52b69fb18b5286729318eb48811493dd8e0a2a61b506c71333da0a81288710c7515691e8c7829d44b8775aa048db1214d93d8c8bcff1a21a6d1333da0491ba88799d3fb49452653c9fa369b2ca8296ba50514992ba3828a0eb658e67274cb2c083d499446e7e4161a9302d86a1ca209b32ca35f10f65a3f0526a22937065ea6ca9a946be82a7c16abed6e56874088fa051b2369f0ae415029104d9967b5aa0b492372b4cb4c21c8da0c65236196e234ac4d962e829c495a1e435066d2882d636672360ec9a388fa834c89585129a0c6708a5aa6443d6a3296528dc499a1e72c5d02c3))
(br 134
(k 7 9 0x12728f454e4939279c8b4d1ca3ce449d769cb4e97050bba38bb2ff3d8dafc93a362ee8a46c5dd14958b58dce67a0914e636d305ac6e729b159be8a6a86722fad313fac8d3a5e56d32bada1c21c5ab0e36f7)
(br 142
(k 6 11 0x5c54912881acad42cf37266c7099b2c6d6b3913fac899c6d7e1fc1d6679527f716d89f21c049388d225ca8db5c55f2288726944a59d5ef69)
(br 158
(k 8 13 0x1ff2b07d21dfe1ff7dcccfc56efac4834b6c5da5687d4c6c10e6d99657eb63d266fa2b77d6a8b8a8457c4fb2c46d0e6ddfc7b7d3a95510f652aa2e2db509d43fc49196fa195321b6653a9f45f9b62675fad8554eadb658f75254c0ab5b8da6717c4d149588f16b1ba991b0a13ab6c536365aa1d053694f47c21d4247eab2b2361d5b636d5512e2367543a8505418829a47538dfc6a895a1e375b1b682b2c7b39)
(k 8 12 0x8710ebb2669f097488d34fa041333d98c75265b62664fdb669bfc2675f95c6d0e0a9c9c34ee33fada66ff82da48f8526aa46d76995f86661ec32b6d32ed0e10e9f2aa21d3e11fbac5d228109f6244fe64ca7508dea4d6da4521634193e5c6eb232e39913e0bc2548d24ca996dd144f91b4383ab6cb50756d96ba9a28b511ba4afd059c96755459c5ddd422514a2b51422b74528b6c7fa6654d0f49e73053692b49c09bad8ce571b0c75d45a1a56b3911bb396b4510e61bdc8d9ca49e724e472bfeb61369f20cb19d499944418eb7d132b5a2b6c9b4d)))))
(br 102
(k 7 12 0x1230f245b0c9cb6c6d846c8f20ecaa19b92709b392370f10faf963939ec9127ed3658d3244391aa34ca2614f4a393587a54236c79c89136cd35aa6e3e931656984156ed38f9051778dd7c21ca220d5ed39995f28416a8743c96236af2dd060cab54f9443ca642e3898d8f236cca759ea9c3c81ca86ca030cab4accd976528865246ab96599e4436d3355da4eaf7)
(br 114
(k 6 8 0x2bf693a9f426e75b496b1d11d91875157658dafc46e9a9a88d913712ad0dc4b0caf8916664e5a52723655d7cfa156afccd1b08dd96beb58e98d342b2c6e1acb)
(br 90
(k 8 13 0xb330cd30898786d49e9a54cb3a2f0f9e8c4a563acb17e938c329a06533b6d36d34984e69b2730c36cce48b4d131f08120a9309149d7d9624c24c879984990e519e92c6d90e9104d998369467a9f69a9c2aefa34ca5c9e9a13fb8b525c63a31e9b7505d67327a6a3b8d308a70db7f8cb63d7c22f1bbe824dc67215b8bdf6eb899e82563a6342fd6e1a6109595a1a2be951967136cf44a96610ed34d935320f30d1b693d3426a3a56e1a09b274745fa0aadc371a6129a063e4eea30a563b652b221cdb9caea1b7391688daba492be2d8e85ba935b86a244fc69c6c4fecb45d48414358689ad306d135ff5f9c89ccac8dc5d0525687c77133d288c303b3c84fdff5b43b4c8698eb3112a5a7a2253d82946cb326434c29eafd4abb)
(k 6 11 0x57896a71662244e7133d4763ec721a4744d9e844dc53d272aac763eb7036eb7554486dda6ca1d414899da4a2898e8be81672b9392b8da56d282d6e1a2ea4d095bfdf45149a1ed54a2c167abb)))))
(br 76
(br 98
(k 8 13 0x4344f61b9908f86d8a5021b6aa8a4599716d996937d3e8b49d4b4d961a20b491f51d0ca5d60b0d9ca44122db1488a40a7a2373f4ae3b15030c9c19c6dc6c2339a49994e48da4e36e734926a7a2ce3a059b6d23ad86d99ef32712b1aeb71b1b69fa3769514959634ae4e32d5b8dce61ab505ac6c6995b8dcad3e196123498d8a48cec34093eb58b88f9ccafa0a1857928a041fd1ea708a41d02958a49cc174d63ba053e1ccada0522b56d8cb15b93b6c508acdd427eb77d5ac6e1acd)
(k 8 13 0x2cc49e5661c545f89511b35b6d761b68dc54659072fcb76daeccfaf83891b2372b5da6c1b57645536db05db2f4ab369848d7436d2206d33a25a71f45419c9f4aa5e2ce96cf122b2a2a23e59b6cda2eb49a6830b2c59af20b3b49438d5e4c236d135b86aee4eb505546e7a8f8ab36e2a2573d1178d9b71533c455b610d55a9d967f12b36e36b7af833c1fd365ba9e569f1398f9262bd4edb6982ddb71f1b636d2645d2b0f2db3ac542548f5ab3e4ecd))
(br 80
(k 8 13 0x2bda6cd21a12bafd3462c34c22675fae95f34c18f2bafb74174dac58a862c35ca046d6e956ec548d8c586b946962a3dc1b63daddf58ab5b49a421abf7281b54abb36c5da6c434c28a87f18515bcc9c308a79e8b38a8ae976f227c86a1c86b3ed2d35a8bc8c24ac93c5e2a5d034cbe9299495bc89fb4c395a7598aa059a790da1b6c572836b143944399fb36995dafb4a21a6162d643de1a1375b4dc3dcdb9b9458b6912746e1b895aa242ee36176b5335b61772b039526cd8ac6d36038a6ec73688dcf61ab518e0db2b8ab756e21ad515bae8a3c34c231ccf44ad4dd11b1267bd9472cd938d50ae9748a33c894082ed135b12b4492ba689f52cf61ab519e33d5e434795ab35a61b66d1b634863cacb51b66db8cf42e9654081155e811cb347ba9641c1268326eb7276da562964dd6c1a75bbad7d4d8dc358b39)
(br 98
(k 8 10 0x1b7153948da8a1ee43a0a4d5ac34a2a9a454e58e8513945a6cb4586832d6a816685ab9472a2b1d24e8d92751eea72a8b0d34d240eadb8e85396adb66836d2f1b70593d6e1a4348e98d869d55504dc9db7051c8c74146d1491e8b8b6c6ada4b512c7410eb50db5a8db82c9eb70d34ce4525395f4fa25e6ddc4e5169454a34909c8c6e245436e2a25a48f63a0d256ca3490d21b682d6ca36939420b27adce61a89)
(k 8 14 0xc70bf5d8c767c9c0ba795f996e515da486e984899cb543e9ba698679749a57ca2881c6c9c7128ba530824d8f1b0b78dd9c8eb6e2a43cd32dc2e9342eccf0e863c750dd29845bc56721ef493750d1366ea1ac4de417727c698d9c8ddd29846dc54d2176dd2ba27cfa2edbb27032d74ba394fad3161288ba1742992651bc8bb4d86eac25119e659741769b34865e4d2528e34574e52e80ed7561434a379938869440abbc83ab3ae974a6b1a45699344d85a6fa174fadb4be4f153c81269b63c742eaaeb6e92c49f456ca55d9ef0d44ad467867a045a976f229cf733eca2376524e5d8a8ab3dccf2c85b96adb1279f8938db1c8a9645597e26c368a2a75ba0a31dba399c8a708dc7d365f831d273309b268eaf70ba3ac5596ab1052ba4cd2ab0d94a21369f2e8127636da6cb4a93278aad4f2cd)))))
(br 84
(br 98
(br 130
(k 7 12 0x1972728e8fdc465cbc1aa9cd96e2544fe4e50747d9a96b6c69ab234daa3171d41d0fc48d30ceac9329cb2e8e5552d34e3f4b23a43e1a436ea23adb21ecb3888eb6daa10d65c3c55e1b27a3d0c47712474bba88d5879fe2eccd8fcec32d8e6a8bb2aa5671a671763899a8ed441fe51354995dcb4ff33)
(br 134
(k 7 10 0x38da41772b38a1d5f246aea6448d69ba895a37893880ff23c6da532bd2be18d2d72b474c8611c453e46a892b48e8f750872478d388aaa15ed642eabd5d8bd6982fdfd3720895cbd0ed51021fd321672f14b698a4a6e375f328655799ea656a57c4e71abd18669a3651e478725622e46265598d9fed31d)
(br 135
(k 7 12 0x12712ae93936cf44593d1329cd15a62aa810ff95a378928a8da64a29238dce6cabd19a2050a19a81b0850a0452e361c54b3d1436591b61af713350d332c3fa644ec69aa2cb5aa5a81b08a1b2d8e27b237f8cb0a19fd2f2883fa5e4f40d441327fa5a873d8dc7445a56053c76e65ec6d2d5d84af46830bea7126388772054e411762e73553a1da6d5)
(k 8 13 0x1264ed4565dfc6553eac8d54f43a88363af6cb2b04ae675f968afb2cafcae360854089932e54b59792b37a52d7fb4cf6e232d231971b0cb61caf0f1d07faee462732354ca10d3328a71167150ad33d14f91dd4b4d568e25b71045969fc1dc9ba377f96a943fe8e27cbb1ff8d50aba4cca9d1c47e36aabdac8245a648d69247555daf434c69e44e22ed4e48cb89c4a3a46a71ecf48ba8eacae32d6a85a5553ab34a99455c5690e3896368ebd1aa2ec6357b47c48a5bfcd5b8cf66a2d4d51fc8d94f6a9433f84adfecbc3d44918d33892b34ca78750f697235391b65cf63b07))))
(br 93
(br 106
(k 8 12 0x22ca1c6d050834c83a8ca4f45845b742f8d283308651053da4c28cd224cda2a26952a0c04d87cb43fe9e86d471241491a0ef28520acc15141cadfe1a69f434e25186d23f3b82a6c919232472d46c36b4e1e267474d4264d25ec8e0e4acb325aafccc1d47a2778905143d7c9a0eab4944655ecf41941c4a2349d47a087289d49a5ed45fe52c5963f3b2733382a9c3a8d49467a4b4da6e93db28969735a55969c3ca5a6707a797325a9e92d839a48e93d474a243d0796a644f61f3b45e4651cc4a5a2472d288ff0514b53323a3e5496c161a95)
(k 8 12 0x46c4fa667d544388ff539973d272a8844a145450b1d0a1a16a30d28c141444360a8e986f20c31db2813ca22911bda8747fa36cb9ea64a19264acff618695c5a65c505525664150d5f863c3d3b21b0507d8e9a496829f8957e3aff9edc596a515125a8db1d4a4ccaf063a95969c984658a5ba89113e659450b5182b7447cee31c9cc6d05418a8ab33741c1a506ff13783d840a7471de6e47c9bc1cbe061c6c5a6d165ac82b986e2414d27d41ce483aca20eb22cb3f0d351635453a88fa0e8b07fdc4fa2eadb34a0e7a715088dc3c46e0e20d3328dfedb538ff4340b5fe86e34dd0837fa0ac7116448831fe93a2c5657116a24c248ce47fb124183c904fa9908db1e1e28f27868d31e4288f25acf45a87b517f9c596bd))
(k 7 13 0x137355071fe8e9aa19727669bb0517a474bd65820d7adb0ea6589169d2c6a97b2b839510d569cee1e122d319669c3d0d9182971da7c8c4984fb2d7a1b6bd6abfc32e3a2cdaa13f46d06db48c91a8d7b0723a13b959a6b36a891a8d7b0f9e814b2966395b6d7aff0b36a97b0799a9c1a6bda385eb6d1b9a8619121aad353cee1e112ab0bdaa8b4dac9917ad5a3b6ca3844a45a74b1a687cecb5cce0b1f)))
(br 76
(k 8 13 0x4f49ea2b0d25eaca7a2ba791656dc1410abb3f8215866da0e5f5986b14a19472cb0f25641ea697a77156993727c83628c513edb82b34246cf1b6c586809569c1d9eaf66b542ccc334e76958c38d862afe22a87b3d2a455479bb4cce21e8ab4d3e565331a72b24e2571520e8ad1da6cd28a47d151a41cecb459c831672db1fed32292a2ab7d2477122a34c7faa8629a79750f1b5911b4ada6315b7392a9848a86998b2f1a6315b67f9c927040d1d9ed306115c8a2a8fec5c69e506113890fe8a9c48394e44a7a51429dff71454e26d07f4a8954184ab4c1cd2a8302fe354a7f1c8a1dc48da0e86e341ccfe20ed3aca73653885f04aba9fc9cae345629846989386713da78d4a8ff0be3b106573f9e576bd)
(br 156
(k 8 15 0x8920ec5054cbe53b160e7fcf42571551e1a6ed645a8cd1687fe2451a4e33c33c55a648d0f629e5023343aa4a29cd3676f231702792362eda69390f41c69c57025fc4dda662e5d27c6ee4a3a76838634f2bb7fe247228a86d1d1f5e4a3a3ebc9d49188329dff3d12baf87fd4d3b69c5450cfe46d6e0a58f59eb521acd69886a0c8acdd8a8907d69883b3c51da715668619a651a1c8d85dd0e8e919157fa0c2eccf45495e5da64364e8b308d320e86b1483b3d1f25715488e6e221a4cd1fcbb4c1770da3d0c5da665fc86cdda623ed3668d30da51e1b8dc4a240c263597624f30769d944ed2baf9334ac9ddfd2569c5423e8e65e2a86b16b2bd062af46e9239e9845eb361e51ca3cf61ad527667857d438385dd0e4edba3862c1c2ad5e4dcddbac9e6705)
(br 172
(k 8 15 0x1bb05115d49ca2565dc358a0bb87d45baa519e20e86a0d3726e1fe5f1cc4d73a5341aeda614f2b106bb628a999d4187b4a8f40a55dd949f1e9fe4a4546d6ea62a2ba917630a6a23e6e99e5dd1f30dd6a20c7959777562839aec47efad38a8f45da6a0f445a88519a76529c86b3c63a0e2874786aecc28a8639a72b2ed8b8d38af466847ea2dd3360a434e510fa8b754a185aa590678bb92b4d7a728678c71aa7feb4729aaf434c67d0eeb8d3085a9ab0d1a65764a1fd6a21b7507faec7fba8f48d9ff8d30af6a221ab512bafaa227775267610ab2eea69dc95a6bd8a9a46292521ec3668729f4728ba3950b0d5286d29c368bb82cdc0dabb1fe8f886cbcffd1a0c41cff52d768fcdda603cc35069bdd58a5d1b650d515d9715b94b21f1f69c957a89)
(k 8 14 0x4f61edd1764564a6351521a8aad4e21fe5d6e2711a71506a1fc7b5122a2eca38e551ba9152a3752ea4a610678aa46fa0daa711b3aaa2494c2494dabb9aaf42f4d32dd4e10f435a6b36785eb3d22d50e520f899e820e3ae267ac50929d46d87b766a17661b760a08b5d87faed06d315314effc4b1450c1ce241ca6a696991f36c5947ac48d2bb3fc957a06d3961b893122370f6e98939487b754b352c29284371a7122f25b288fc966a1a662974710a3cd42ace365148a8aee4a20f3506fa38371a18a0be29176c69f4e292d96ea39c48bb21a455355db4c8a915bfa6b2534af6d2790418f50dc49794956a0da9bafb69091348725d4bab4c913371218a314de8fe26ca5d06db36e2a890f5f571b4851da70743f13255e892af4cd0bba98244babd336a2b8e260a89)))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x188000000000000000000000000000, 0x110101140200000000000000000000000000000) :=
  (k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x98000000000000000000000000000, 0x110101140300000000000000000000000000000) :=
  (br 136
(br 153
(br 104
(k 8 10 0x4f6baa2a744e8a9292b589a7c525525356a1b462a3454ad29da2d1c5356a2923553f9ea76ba4f4b315ec5156cf90cac22667ad42a45dece254abc99e69e9dae82e69f5d152bccf6431d0b9558a1075cc9e45f96b1b152528adacd6aaf4985c9e4a5945c6ad59e4dd1b14224c92b56295b107494ac5c9d4236da52f5a54eeba916a8389fad83ca7c75b4d9c418339ed8a19d6a4f52f0bf5b20c979ff1359a853b39)
(br 89
(k 8 12 0x53aa40be795493d28d054eaec908794e53a0ce9d5c82fa0455a4cbb09e51d393c92a9d54b2c5a857a04ab488d55dafc0f2b9908a5488a4d1428ea7d24ce3caac1ed2a40ae56a095b4973454f49e94b4f4a5d452b2b1aa356bab48508a13cb56724bd7335256a39679c92f2731325f052483d902491a444c95cdae482b56a3494eb3c409fe4bcda0e61f5fe4f08da2afd221fe5cc843988d5cd24bea3a815a86717c8ea5c474bb2f293130a9ce65f054eb141e4bf41576179aec968e13989a5e5d1761569149afc3fe8e95a491d23ab914f49b1a9cbfe4229f5d5f492c151f0ea5f84f6ba753ce349e88319c409de3f631052ca9739125276da496bb47a983d132244999097427d76539e45394b4ea5656c1)
(k 8 11 0x3ea9ccf3143148db6967aece49193960c74659722e68e19eb98e8aeae49b972c1908c11060beb513aaf55b3e5695149828ff1df1aa385ce3459eba82d1e4a214356a29516a2546d60d64608c5304df3d9582152ab506d2cae45cb2cc687a2a23d8e88ea54b936b041b6ca2929c9b6da1967a5463ac59085d972cf172cb13a5d951276925c96929f13485059cb166a9f24644846a9c51939544f2bb5c88e9e48291d1f4f2a712b24d4e956083da9c5c956bb5f83e91a810924091d55a4c2e66a20b39a4a741de0a5f96d1d8a517e8d5c9054eaed96a9)))
(br 144
(br 143
(k 6 8 0x7559b049cb14689f44e60e1d5661762ef1b3f226b6ce57e28ab321c9cafc4e51628a9159db58a8d0a90a9a9caf1216f54d33554aef253ca5d949fdae733d)
(k 8 13 0x3aafc47883218479d696c11966093f08db8a9429d4f91afc39a36264a93e8459e55552b067abb13fa494912672273674ac4ff4b49368236722569ca04578ce8d5c9b6da2245da6419d595c8bb4ad49449b61a137a4a24b4aaac1132166815cad63a2e4910a4984919fe34a4859cad2f5cc7410a9f41e6e24ca728abb4ae7f0da890d19c89dbcc10bb469b58911a3288d3f96a60a64469233063a95d24368b24c93718299aa8baa8a16645994b22ed4546cb3249851a27c712656b399eb144dcf282aba25653e26b9227378e85298a890ca991325c9b49f9e61a2cc95df4958675cc742cd125cc36a213e474eeb5cdc1ac558e83bcdd078310d1831d9bc4c9ca7e2ab0d9bc8ede21b794e48994f9199c6be2653e476f05def7899b886d3c27d83378994f91a4e7acf))
(br 156
(k 8 15 0x53aeccf13a5a4d23cb04b6a7a58e364f6a6c513da99131134158b1b9a8236a3592c626ea73d95a7c13d0565841cbd230c19594227c60a0e933d53895b04bf8f81e5965fa94658b95fc8c5fb0576a90b5899460acd5cb5aeb3cf217679257692564bc9ecaf3ea7a275728c1b5639582969d67cbeb64fc58e575728e7a4fcb685c9e71a6d8fe9c628369e59e23459cf26d8fe65aa27b2323f35a289ecadfe4f49eaec9ecac609361833d5384153b8d0da5aa933d62cbea6b30de8d8b54ad2f9f8a29be46166a90ceb50bf548675a9fc3554559a763e09324abc97a26b30e220f1d4094d5089b2049324ad58a0b3899245165e43d5459841abca2acc92a1050a75661069ba755e2744e9d5727922644c864ac83c769628a678fad59ed1)
(k 8 14 0x514a4b4458d06cb12a95b045b97e60da230430506b795c7c4ad3e4dcb4cd52b549454d4b4cac5489f65cde1abb28a22457b045450e9f959472745a4d2b56887f0add266a9ba449bab660e8e25e9715e5dc8d3a5a5234586b145165e5a5458f85ade5490a949bfcab957a8a8a21b2347ed275a381f582b317f232ba86cbc97a1ac50aecbd66cf1521054e98a5facca9be8b3a6c7d2231482a7a67c953e182a723e5767b63060a2d4f2328e51ed24344ea1a4368fb318ba5a7b73a881ab4b60a9c16b514f53acfaeace562c66348c918ada452ba889ec8e8b0d26e182ff928b1cf6569f27a8285fd1e4657431ab29e9e6564f4bf17ea6a7b47182a29aa5a53b058facc4989eace5614553cf6462745fdf53d8faa5773f))))
(br 134
(br 103
(k 8 14 0x28f2313d25e9ed16469d2822cf13b49555fc49514979feb2414566ab2fb790525f59a393744ea24f50515b131724152f24d5ca492f4c9734515a2642260aad6289f5c9fd3a28f592b2559511ab415ce7ca89472eca3caeb35709ec8d372493e16d765653d95905045c8efebad668f693c851e5eb9227691765c82772ab9ba856d475ca244fa8ec56ad2453e46978b4a244f88956b1491a5f8dad8224c5bf9e4a9a472fa3852a667b5936cb41d5664bc8e9b4855784cacc5990a4f8c4cf656af07f91a0abb528bb90ab8d042168291cac91966123c4a2445a155f1d6283acbc214ea26577231433794191c740da99a08578f29b97d949592a8ed457321)
(br 98
(br 144
(k 7 10 0xacec444dd44171abaa8a9911213e8906b4f91ab9389b49fa828e87126656790bb4ad120e2baa245148d506f22832db4a64c226e4b54f2b099bc9370bb89266d31d3ccf42d2898e94131e2f2b48f6d71d3c82cd131d11295a3a49c484dc5d44c16ea54c4ad1b5913e224539765741107a0c750b51)
(k 8 13 0x1e51d2d3412c3490b39381a636166b706959a4e4f6924889add273f94b2969b8c68bd4fcd3692b7499ac6c9aa9a4487b126b309f3d9734fd66690452169a89b48d55d6932748d4456a5649e965267a5265e246871415665e17ca75fd1c5665649d7f514288724ebf28299087add25234505255e8938824759c6aed2b3c8416836928b494e9052b2791495a62629f69a08ac8896a9b60a9f010a8989d06d222412671c6b6a116d5414505aa82ecd126dacab4a5ab2a0a465a60abbad8791573ce243c8855fa0b692d22dd243592e3f9670b227d128b30882a26d21acbf4284adaaa51fc95d5c2cda94c82ff8d6a9b54b693cd668e15959d5c44da482935b095a9d027e27694494726b134ba16a32d))
(k 8 14 0x8928aa8913bc92724f5b44ed2b31068eacea8824d4754c9c3c89f2c2754c94754cb56613593d4454d157acb04b6c2a927d1d658b0aa491c757e2ba122bfa2c8c549721d4ad6597f2da3a9c106ad4494748c48843ae43ca0a9bb4c6ca4949b4889146b3a8c9d5201b753691124d9738dac9e42cca4a26d305071b48ea504a4d5c3790b694492714723c6d6c419664c8a5246a71692d946b354cf415283b492759d465a49ca5905ad8ab9fea99e905a3acc5c55b9685eda52126b5b16996d1e365752d0a99ed252193a944f64e48490acc6da2927adcfc566b6132ada941fec23fd2751a42a99ec8d96036cb68ea5093a2a433f2a21233f294a4ace8f270c68ea7f9688d0c24b5613aa668a295210c4949b0a368aa99ec8d7ebb)))
(br 130
(br 144
(k 8 11 0x305395b47d13253d55c6a3424e6f1d25e127539b91d4e4b58732aa9caad4b2f1262929cabe8737b7b3c5d8bb176aadd5250a942a4b8d4680f5833728653e761591eb066f7f182152216b2c19baee5a2ac50d8b1b8ed44a49375458a495661971b11325c68c15a54920e9faba7d0a9ba868a649faa50a6744cdd71a8daa8acc1c20e81628cf2fccb09240b14da32cc53ed76720cfa1df45dd5f60c6cbe85771289d08575837d4e59f378eccc468438a9b6a36aa0e77327e18b6d8d8c192d4ca9135cf9354ff66a2acd771f)
(br 104
(k 6 11 0x2a4b5998c9b1416b373985ab3cc540858aa5aa9f96c4c5f8194972965a9f5885a68eb528e4fcb58b1b29a2d4536932d6292d67c74a08a93a8b54b63a29b4550416326da69a8ed45231f)
(br 154
(k 7 10 0x2ec5d9d44e4eb2d06942ab4b10ad4f533898838f29f8da744ce2613a5dce636a9139488a4a452a12d5dce440ab552bf162097d4e729d599399285865a798fb3c9c95a14d8dce5220db1b3487f8ad4e53b1309db4c7d66c5)
(k 8 11 0x29c206cac513a5eed6cf19e1667229e4ed6d51b48a88dac54f56b2d1472d6f217760d1eb25665a3fd5b13d60a9cbb226cf9cc944f6faa0856b049eaa6b21b5cd5fc5deb2b4d1c89867bf85ac4f32ad0a94e8acd15336a85aa8bb339aee5b1f18a4e82765f399989d2e29f16b399684e4399573367ad64a1aa9d0b233e9633ec2b529e2d65f2d8e92d17f3306aa9cbb9cc741394cd4abb2c59613d9c94799aed7f1b54d242722b33d4ab0424cacd0d539cb163617667ce64a081a2893a083692a9db48b51ab2d0819696c5d8b345acc7c5a87faeccf9cc956626e4e55a272ad6082a62997e8699aed7f1b09d2b7329e8ad053d15aabbacc7d533f))))
(br 141
(br 144
(k 8 13 0x25751139b7a7f3313f4aea227f2b99d7c27abfa7d2b5889f13f92a7acb5d8bb14a8392d60cad8b531062925251f64ea6730afa9a0d3360a7f2f079674e25a52d20f9d42852aec5cafe4a14abf122c50566cf6999d76733518a4cc5466624c9badd8a89b4859e969305adb52743839435446589f5caec2929903949abd02544428f42e489a88b53ec50e6c5a26f760c742a739a48bbaa743525ee4fc4de735d065de67e5ddca196ff9cd4e7b23)
(br 154
(br 156
(k 7 11 0x2fc44d969d1a2244a95fc7c246a1072a52a57ef70a9568a95c92d09f5c9e6b22a69656456cda99aa59629421c9152aa57ebb14a13e911a272924569a4a589f8986893e25488ad728a4729e6d213e16f6d729b468a75422da3dd6d2302cf13566b69f36e3454c4fe3ece8fa8e7bda65ac5)
(k 8 14 0x48b445fb94488c527abd4e8d11a32d0bf3797ae53cda444cc516999a8abd23e99b453ab913a5b95d5e43fd3e72da56227a9d2ec6657fb4ac5963dc2454abb055da46a42ac57ea918a658cb128fe47441e3a2ed7483a752235259ec20c5a6d9e8a42a445697a27cbd628956aa74a6a5a13d5ed842ad7a5db553a79b489f2145e97168a757213e9d27a3dcfc6595a23b3d47daa970b1689964cd7f0754d442b58a5c8689134fb14b90172c5b3ccd3e6d12b688b3ccd3e79968c50c536a844cd5f5f89b629e5ca4b4bd1f42c65a850bb5fab44996225a6d1e576d554d6413b07a88bda285d95b52d3b4529ae5be94524aa6b949993aa29cba532807ab13eaa4314b15ea4489afe3dd8a0fb3d68a754d28a2f4d10b74a9a53a09d289a46d54b56d225f5b4cc4e8d12e552d50b3a269f52d365b49))
(br 142
(k 7 11 0x4968f331234f53a62b444b82169ab960b944e8b541d5d628998992e6d2c504fa26b9b4b05cb39182093b3ccc5758b4d41da241c2de7ac1182bb2d241972c595d44608c132ed252cbf18d608a9b4cf57616e5793ec113d91b44bd628a396f4d1475bc8ca394791afc55afa13e5ba544fb144a94b448f41f55654946d22ac935ab05ef49)
(k 8 13 0x5a982b10a9cfd3e5657abb17672c8c5456259e66306562922935d6096ab12b2bb5e8458e7231564e491149938bf8349b05cb47089b2d334e830597475881fcc15fd1c56e4e2fe8f235d94d3053d4cc4f454ac51222e9a1629f628ab22c14c5c9cc4e9f60d1e5608b2ed124bd1c2657723127c194a2a62a5174749e46bf7295b0b729a9b89ad4e50f7c68b76287f0fe99d3427c9e162ab2de5769449490631068b11e0c5fed2addb52e27a4e8f7b8a9b835b429a9f58d24ad85fbb95322c4656c4cecea9da6da1636995d654b472d225eacb16724e549a38932a6b772c8da32d))))
(br 137
(br 144
(k 8 13 0x2aa4d6acf2869ec8c6793947566182b12becf4fcec2c57e4d996126608932cd9f772de9ec8caa14f3d33eba29459d3e9c8a54d742cf2ba396fa396b2a0a6b69166abc8ce647c4fa7227d39d0b3c3dd177719f3548d03531966298927696d748152a4629c4892d4fac449ad59e2dc5dc858ea7c5b93d4ed1d4fb144cd3d8e81796bdb9dca09ca4ce3b6727cf609f8ea151f41a9c2a52610291538a8a149ea76b14fb2d833718a2344b6de6d6783fb145465acfbf9752df5d9c8b39472d7285ed457f17b554e68205d9697b9d27d399a850e5af7918c10f29988502e8ae814b8814fb06a2c50a8a54b31befa272792166a91b3c5997e60bde3ab91224fa7a0a79cb0666182ba844a4efe9f133408b5244c15994f4dc49dfc2dd33754fd558aff)
(br 150
(k 8 14 0x13e25e91a9e733d25f330a95693d9c95b544a0c7ed22dac54f6ae18a67ab462839cbd9f395a93d274c1314cf19e2df2f99d54999335c6829f246978adcbd234e8ab96d8a67ce45a860b16a31da4acc25d8a2b6b94748f973393c88f86ad6cdb6928d334e86d53c29eb3b555336b146787f62d4450d8a585492eeb9a78bbd86cf334f85857f1f17e6accd5335133598adacd9e16f59e4d8a59c1fd3b71085a896799cd4266d5429695fd71267934ed053e13a9a87f2cc7c275721649f5ab3c9b82cacc9f208b3294b52db167216aa8b3c4d6c3332e233c99acecf1f8eb444dd6214a91923aba8d722e5662cca6cdc59ae58a1a5612461532345834a3d67532e57ee5)
(k 8 14 0x3fccf0a733e73492f42721d573235fb942a57a12749585824e89d2e6763066e093b097da88276c2815ed74126c1b0b966612e9d169b7b144eb3c6a8c14eaa45c63e16a93679412d69a26f3d47e46d11372e58a1736960b96731d0a9afea24f55d0bf54961a4b942e69a19f48ad36159d464e177b183fb2d3b612c6286b92aa28377b1d853b5d1fe1ff61548ff0b36599f614ed442ccbfb0b9666275270c56149999d3ab32a42669d5982f75b99a75726582ce3b1f3dd7e1669109f5c8ada445ee5f3359a759f61024566cf97d4c59bfc0829dad81b5669d5959e2cca798fb3d8c4f824ef6206f35b59a76662449d0bcd6e66b316e27566a98fb567335)))
(k 8 15 0x62e1eb2153552b339998aa95395d44246a2564a3afe8b3f2b2244a95fce63e28f6113dc7d44a8a2453962b90c158d241720f35d2f6b2574bda4b044f8cf2fcb53056751a38c103cd1d835918267d46573319e30443b3d3e1fec12fca733d6739928cf27aa906798b67b0cd42fd6db0a6e26aa3d2d9e17eb98fb463a3453d0579675d4985df16a724d82256b10b329e56c1acccc2f299246aa4cc9fa67534f8565029b17253ace56c529613949b063e4cc6b679711732b173396292b273331435959e3043fcdf39999b6ba1835513762833e2d832b9e97108fb0513550c55793347d832b5ed04496e22a6aa06d2ae675d9ccd44e49c976ba555394683395e2047d2f58355998af26ec11795a582832de6a48ba9ce43170f2b9ec8c55a6e5449ecdd8a2d412b7da1aac2df4348ebab906098c5a9dedf3767c764307))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x10000088000000000000000000000000000, 0x110101140310000000000000000000000000000) :=
  (br 137
(br 123
(br 156
(k 7 11 0x15ecd1672712e434449941869d25eb28d59b145f99a62a844ea4e285360a391a34a55f8a2a34a2cd527598af11aa70992368a2d2892648d86acd8ad111b3a866e26ca10f6d4e98a1874b045b158723ab846cf69f32cbf196d591656ca9da636c33f94b4dc61c6e660f652afcc332d46a924e548a9a58a726a9f8d98618b453fd6626aa7294bbad299aa596c1)
(br 154
(k 7 11 0x57c32d1bafd4c7fa3630499ac6fb4d0a6e36be56cff99d2c52852afcc548852afd42294a1608b68f4a1588bcccc186a53063753075274b1b3892d7d33bcd2cf369059944599e53a6085991a34b142cd8ac14889983ce66374d21cb7b3d63492a2bd8de4dd27c6846b2ccd48812afc8e91acb519512379952e664dc3fd2e24d2c2be7b7fccc248bf29ac337c6ed2a9)
(k 8 14 0x16d5455f08d588a5d7d5134d642d34bafd2458859b04c5be89b2cd4248c32d6a58b3ca5996c115b3596557ebab3a4c9c6294b928adb145999f27a48cd24ecf13216652e2d52cb14a67a0492a929db08b355caf8990c5b4d3453567571675fb59eca68c32a4a6b15675b1874b7f8a7d34aed7c23451af8add7cadd9cd3591271a59f490cb236be28549938acacc53966cb62a668a19662b0460d245b57bbbabf4d8dccc6787b2957e21ab688d5a486dee9aa915351058aa2bdd3552bf0b54c92307f459134d54b158630c54828a34a9b4a94549862a4b54c8c5ae2a952d342a2b551b3c2a4a5478a9d2d4ec16581a262d2532314b8b0cc652da4618b3db42a5877ba596d337518f86b939735ec27d67c9af75f07b05ac3b3906145b38be2c4ee2736263dbe0c5496218b693a9714cdae374d24e0ec61593cdad75990b3d3737)))
(br 153
(br 149
(br 89
(k 8 12 0x152c5152b10319a75d3c8ff9c96954a749c95d2a4c5ba85ac9cc52a6c64f42a58b1da894b19ed5698c52be3cbfc34d4254b549c9516296a575aa9dce9a463850da5216a86a9729d0beb175d5c9ab273191a41d4d57d6954a54ae89914962c5d6a59c673148babea906745c9da88a8b156b7d5c8d32a4a089d67ce5aa16a2a6a35f7fd6c7f8699535f6a8226bb1710245ebad517daf9671735f9a98c356bed3186a94e84b1356a98c3eb22276d2a95887f8acd7dab69151ac9122a35f0d58ed9cd658d044d4ac912854f93226aa6a7caca64d66348558df58ac1)
(br 97
(k 7 12 0x164ee1b51d47d9c9a85092ecec70a54794269cdc2d5424d4d36088bcd408f679fc3fb058e0a27f4ad45721435b41cb4942c1142b954a74638a8a3e6e21c63a869e13a56d1a3fd45352a4479ba275726307fa89179a9acb218ecf25ac4276a266a422e48f25db615b508ff19b37b4a0d52c5)
(br 101
(k 8 12 0x13eb113e15f25a752eb929e3da7a8d9354f51b0cd13e3acf54f37ce9f40774eb04a8ac53e0c194d833746d4e46d373e81724b4ea5c0ff1d5c83b90ec14e82dd4425a1c6694d629f2cd9c59d4a13aa6854d46cf1b2cec72be3f88160ae52e14dafc6c3fcdd4e304db33217389182819bdac2e6be535b65315f59e8259d696395f8d8379a47f9b867a44cd11219502c1be92c13b4106560df572182590b22e4878d9b9ed3ec518a0993f92ab516757cafa26361535f4bb16d2112b119a548fec5a682556b370fe4aae59e26f671626788162d7c54e0c2066f6b18a49cb3b16d6730c5276be638a6d7e36162c7053a1f0a8108162a7efa4b07f3c862ae6fa18a0869f54e354b9b9ed828f)
(k 8 12 0x14e2a55ed1162c7046ca6a94fb14588b12beff6683fd4e7f628589ad8e9709d5c95e31415ecdafbfd2e2e459d721ff5129b1438abc63c2758a4ca7c629d72a4f4545721f066d47362a2c5cb9513abfebea73dd6c638c74b810cb1ce8544afafbfd1bbcb354e14e6d15f11d3e054a16375f539fc538afa9dff5b62d340d75f688aface54a5d7211e2fb5faeae4305aa9f67869d511522a69b5f8da5c18ca606bafdaeb6af1821d8549a43335f21b04b60876ad5c6a8d5cb8c147d7c60843c68c142cdd060cdb388fa6d7cb3b54a69f628ad90b6b17d216d74d17d5350aa5e9cca99e1aed61838516b2d8d75bd3d9c56425953995c8cf56c4fb05aa56c12d3ec119b4f85a1a3793150a1749f9ad36375f29a5c8cf534d2175a598d822d4892e6d190c259b685af8c1060d372e4329a08f4f96d8285b5cdd4ed3))))
(br 142
(br 144
(k 8 11 0x12ab317234c9559ddc1a6915ada48d84ba5937658d559b040fec111e59aa72a0b4d9eb2a7aa45a94f1698dd9d8351c183451a3fde46595160d9ebe931521d56621c294ea46ccbafecca61a65463646cd3bba5c34e9654636a53f8266b2b51595a9850ffb6acd0b4110a32c934f88960ccb638ff355676960b14a8a9e11e59b56be9b8b308f4a95f599ec49946688911a5664ba58566ce1673f98a97afae460cdd96cf)
(k 8 12 0x14f54553690eab318b4d14118293a88a5acc102c2b050ecb628093bbd46376910f4b54809d59b1682c113729777548ace0ccf2cd8b396885450eb516a18b51089c1d6553691513492a3aacdb76729630465ae45cb6ea2166b903ab04b553860ddd3ad1698346db7711f2cda211fa6b6d5f52f72791263faa25cd6744ac2b516d44ac36954d745c95153c4e7222fd412ca4d820cb4eae44e7222a4b20ea4ed7572c11514bc4adad4a32d83a7438a896d645836913a0b3bba76a2b9177a88b0d46d2a9af93912f59ae459e725cd2c57d855cb2d9f35))
(br 156
(br 109
(k 7 11 0xa75cd9a20a7f62aa4286a21fd8ab50752759a5a8ac957b79fd4562862db45ad74691595496a7f44da43327b5cad235457682b9044a76d3a7438448314767ba29ffb94c850ad42753d6ab160b5b0b3a75322b6ff0b3a753345b48c5152d582acc153353f8a924e2a6a2b5142cd499510c69d5525c83dae59b3553818ea1a2dec5cd694883699a7554cd58b4d)
(br 144
(k 7 10 0x1372b31b060d5ed68d8609a7775a6962de2ceaf6b46f067507560875286ba9e9594f55d1698da0f062cf4b2973dd3a1c6693732d4b069dcd6dacc6cfe5b4aed04939a64f58b6b60a646aa6e2b337b593765818e93b6b04b2a7ad30c1376ceb6cd696cf)
(br 154
(k 8 13 0x2bab93042ba34b1c27542a960a4cadaa2a7a7c2855229c2849fada757204fa9c54a4ceb5d0b9638a154a758234c0d325d9e9615b25d2f3a9dd3a1cb5a925beda5bc1eccb60d3c46d520c31b63c7ee60c55498f6fa5d342e4608b3b5b5682166672d62ce9f09da0aceb6d52d213e0d350a75678fbd92f185a0d9ed7453d9415bc13b8fa0d159612665a746aa8ab32da306cec7a5b3c31d3a166c7508508a7276cea9668c7236598a52cd8e9113a32d8e8daa58a64449a8446d8a1ff5b46d2653d7765a7c46d262f29d65b1c4e967368a950acd8305)
(k 8 11 0x234c50cc8ced974e4bbbd2c305590dd82d45271b2c619aa982b2c167b992f59d52938d8499fc23cb349aa5975d196adada29b7bb991f1aaa2d6ccb93866a74bb88d9969d2c8b9a751f3ae0c46e3f4d6989d13a8760c3069d69d744e9695070667db4275a74c99e9f0c7548cd0da66db58a2a566306a9658a5a8ba728b83699d6ced1196546f2546ce46cc120aa6b2d8a264b69274d1a76713ab399a31c6727d26c56891b29acb15bb595bb2d9cb6899415779e893ea42367b34932cda6b15522af6952c516d2a59244146a93ad3ae9775a6db675456749))))
(br 72
(k 7 11 0x31414ec54fcd4a68c5284a69dc54a0c36c70d36285149ec559849a7c27cd362aa4bea8ab084fe36b628a609738dbdace6a314a318a082c5adace2e7b141aea9a594b318acf19b4da4945127732f34f0b9afd3460a925cb3e6acb2920a134b36a25445158a66a5ed23147bad88f126a12b65b68ac5a6818d024eb4c69ae4546fa11a4ed45fea2b1566db)
(br 65
(k 8 11 0x57ca2a7ad313e3fd5759d242e57d51566b289ed7d3f3518a4dd82518b9524b0d44b6d15671707718aa8a7c3fcbea8ace921dca797793a7ca699e51462bfe0ab39a997172a305d629972b87728397c5ace2f5b09d549820b28ba6aa90fa28b3762b455e0a2b15533518ad16984eae5464bd5f2a49394f2faa349146478a2b1482a74773559dec18aa915f4dd8ad157857e6ac5135afb053e4d42a8d2305690d882b054d25aa58f1b)
(k 8 14 0x57c632ce3b99b47c1462a6eb38c108d50b44ee1833531d1e1b07fb04d13b8c7478ec3b816b54a3d8b35345a6414075b4a0aa962854a848d8e68f60cd46288f60c5c19aa15495f06ea762b45260afd753ad3292c518aa484e879c6b066b7b0a8a7442a6ac16296733c9aa75a75b599ec59c3fb344eb1eba4154da494d33c829a233692182956666ba708dda4a99ad7d264d4c5afab92cf45137a48b3df5614def777054d166b5f3d8c714d506c24f6bf3519b49b5b2c11ea9499122d462b2d2e09953d6c2e54e56ca7d158b4d3d834932c50eaa8a74275a662ad566db))))))
(br 156
(br 143
(br 109
(k 8 12 0x2de2d61b4f30eb38869aa792f6b4a769eb31451e45158a8ba79670b3b1527c1d14284992358a0eab931553719bd345394d5bc516ab7b9bc8c49eba9ab325beea0ff9524f83c384dae5230674dacc6a9235a4b5b782e53a5aa243696ab38690f56334a298929e1ac545848acc9911209d86a256e5a58759c9c1d54e2d4a730d136f6985cd3ab93542e53a55461e8b23c1951b89d43456a13a7b5c87b5fa1c86a8a1670d15991d174eb7a66f75b)
(br 134
(br 173
(k 8 15 0x28c41b0c5182c9069b16e282b95192c5b8b95185ad042a4a15c96a5be3d367b0995ba4c777b0c54d9a628c9e1a31b0ec5186d4dae40ed362a5a6c53a88d876b704ed055526536b90c334ca6334a08ed36c52cd9c2a4ea669a26189326c915a89aaa2a733c3da8cc304e9ecea2d59ed35c9dc669351876f1538934d8a8b29a5ecc54c81ed42d367819e9d50ae5062e44cb152209150b4c1537b49cdad131454b54eab3)
(k 8 13 0xb394d35767b9cdcc18b967922534f266d8c544ea5f99e19f4f4bd4616f376985096ea8d3d66183b48a7aceeed114f59b151635e5070b2f14a1aab967cdd377b141a7a6e2aab3c38a6cdc1b561516c5b4d3ee258c8b30eb30b56297b58d36cf97dac5569a978aca9431cc334d7206d4694291629830a78518e675ad366f1b1a70c533a66b2b5869848a1f4ac5b891b0d13fb4c0b326f1e675a98f246ea26cfe2eabf89b1a67bb9e3e8ac52d250869dfd236d091629753031d5ad469b4b))
(br 144
(k 6 10 0x3740fea58dd94409876baa96b2db1baccdc6a8c1a29164d48b49cb6e6445dbed74f06299b651a7acdb6d34b)
(br 104
(k 8 12 0x2c75953ee267deca6dac376e34b0a6b1ed61a771a5891dc41e536cfbd92c24e36536b6274cf24f4d3696b2e34b045946e231d0e0f29b67dee3a237792ba376f73d166938b369a75324754d23a9e8a16093d4edc48d94da2cd58a5902743b954ca9a6791d19e51569a6b166a10ea916669b0456c69d2d82b71325291b548b34ea2ee26703baa58e14ecd5b94b16f7b8e88dadd3214ea9142c16282a44e9b6f6d5296c731a1f5163235d3049aa76b653571a5d156652c3fdec8dda415bc1d744edc53345698cd2f663c7466b149e945536ce2e4b75a541ae9b53675)
(k 7 11 0x6719ed514f05c9ed3acfbd818b8f4eb3eb7450b6a856909da7e46e22b7452e45ceb71ba6aa44d861e5e938d8499372fb58b8a9b1b14526cb8c6ec654555b5cbcc78b93046294260a2ed74f9a96f0cf9bd8c2cf061513cb0b2f4ddec11660e16f6c3dac2a2936e8c526f0a2aa752a371183b6d366f1b189b891d5d454b14c6a3abad4454b4e1826d5d7376da6d2ecec7)))))
(br 103
(br 168
(k 6 9 0x16f2824d89b2f79b9bcac4892b5aacc4ad6a31a1dd36bb9fcc6aeeb55cc34938b5c9cb7ac6b59414def72f4d8c559e961fd4b18ab30419e4ac8831fca29d5ca6e56c7)
(br 183
(k 6 9 0x17b25f5b19a6885a9ad8f4b15b86b0ccb0c72ee59e0f21a595b2cecb97cd44be1ad32421d5672ea60d6b57c866e2b7675ec3cb444eb1e5e9b)
(k 8 13 0x14b25767614a5a5e58e4e672cf592964ae5e0934dd8e4e11d3ca4ca5cac58c82ab37b4dcbcb1c9f32c725658e4e504489414d8912829bdadac69ec72b97b545b4d12cc66d9e969382ccc7686cf7b0a0b0f671436d5998f6b97d146e8af24ebdae53616a57b34bb8579729bbda7e42172939e42e5369d6389b0afbdd9c17536c568cdc9b8355725ad5f372bad7cbef64ac4ad0db1cbc5ae434f25631e96286f737628436d72f095ded3f3769cf4959a21a66299c3165759598279354f93559c9e8a2ce69cac27c9d629462e457a7536d11675c8a35084d6ce9b1a64da853ab36a869860ef7410a10ed5f694dd9c0ea9b25735cf8c6a6a2e537730b9172cd2da9d4d827573799ad06f72f0afb68f618a9327a56137a70cd4de5c9ad3d3e16aa159c9e1b5b)))
(br 98
(br 173
(br 130
(k 7 10 0xd554c5eea6b30b25d579c68919a8c4e7c45d5c548d62cca969ded370d0db2cc11d675527ea613a45adcb305f5b9666b14a6d966d332e3374dbf935a7a7e1b272f64f65e37f6729a5ed9aa99a89f2e72f0b5508699649f5498748d9e1b1b)
(br 76
(k 7 9 0x12b09b97868a1b678d91b43459d2c1ed9a27d6a9b95e5ca6a1a54d1bbb886cae9643486cbcb3c6d377b28a0a1b3cae3659d5713a6b12250c6ca0cbe1b6d28a2ce1a434b5a9a2cea7452c866a9b53436ee46ca6d544ad9a86dcd3727)
(k 8 14 0x8d5ca7c59b044354a4344146a4468846b6d722d61a0c6a84b2aad9e362d14d4f835542d14983571b2b1b56606d5c836d9e374d0a6d14ca1b54227c3454cabcaeaa21a8d9b46da5d433d548a0c343685a4db7186945a690522045b6e46a91536910d48d04689728d669d48d9276d85a8e565515a22e61b74f7b5166a36c9107a153551537595923303276d92349da2195aa86950894b8e466a9dc68db11b4b8d52571bb39b4356561529706a92691d3d9e6a59d6f515a29db68a9a372b1a27d11ba4a56979e8a5142a9112b51225c952545138109b1ec6194b4da2656089b4e9e376729669e5613534ef74197a5e1a34454854b4d516dae4a5a4f0d0bbc344f95355b3c6e9a87)))
(br 158
(k 8 13 0x55cabc849b96babe34aba424dd57c69642a59666526c708d087a8ad69e9b8acc36366557115549b0418395a5d5c5ad4b3385361c25d43714586b18e6aa4d834f90ddc4dd6a0ff0d2d7498d8a9dcd551425a836a86e260cfe60cde574d2de5268a26495945c4af771a996b5ecb52d6153556ee2ca2ef72112624d163128bb5b44a9af616a6fb1cacc1ac62ab2129b7bb7b6e6f23011f6fbdac6a9c8db652c61d4cb898930d53379594f52cb90b2dc6974506de0d713a8c12ee8b4ccdcc188d286e223cb961d4e4307)
(br 168
(k 7 12 0x18f3514b8d26acd18ea0c7408182e352255d2731a63522a58690566e148698db9854c16964366e3348719a4de1b059397155c0abe95230d13ac7b696fcad3e3b771b6b793708dc6d4e57070c6b522873f730304d69363d2c868db0d8e0cff0d50cde3621a65ea73793854d9c152a115286ad6ce18fa754eaf7316a19b712a42c9536d16b0d50cdc14ec1d9d53c2d06574d)
(k 8 14 0x102915c450a0e1057254a1c54c144145a8d5b62d656548a99fcb3d15a29930641d55508554eb832a6c2dc4da5a8870aa9d487c1985b8c85054888b2457117254cb4d26ea59d55aca1c40953054ee34a288d97e3d14b91d16422457106895f3717191d151b909d42bc894892354a1cda52d2741c1fd32c1ae3234edb49b95226ed116dbba0f21a5937a484854b5247a910d1d2a751a2e20f642a4cded259cb3a1c1fe42995ac745c4244a9b4a827514937937ca86f286e299918db2d23a93752d53515332129665ea72b83b34b3a4e153938ab9759bdeca9c9c4e9126e28746959375a50593b36e22645c9b4d106d5c8d14cb34116e231e92910b3b7e3ac6cda668b3905a4efeeaa93f854d9c6daa7231719bc9e8b4d))))
(br 83
(k 8 13 0x15128ad430697a72d62d61b4d09d2e51b711514d9076995b5a85aa6f4e61d21b8957a6cac20f53c38d3b78b75469a2e460a855143a0a2b6d114dabcac354cd5b84ed4572db1684de464de378d55cb59535ad1b21c86ee2e47d2b70d4da0c46d6a46e424154d25757091dbe6e29b2babe3490a4621a90cde377721868ad435a1ab94da7c555522a2b96d8b9868aba85a246d5328d571525bc8455db6868b6ee28491d4d0d246a99665dd0725c8454d529b953536af2ba5854b3486b44359910a35586ae53675)
(k 8 16 0x17348d4b13763a1b1b14b3595b4d95759cac0dac721a17edbb9d6e5e41c61d6e56143710c750a1c36d7e36d0db79d5724dd770bf97d6da218edd0b2d5075c18ada472f4dee2b903698f2f59b041666dddc59d2d724adba995b8a28d1368b317397a6c9255d1b1054dcbc5f5b0da187230c1125164bdb659c6923a598e5708db05239b8b397a4c48e6e05ca6f5ea14365e3060e7f54dec6d97748daf0c736f5e7550854cacbba574b12fa2c8d66374a7a354b48ef36d10da595b4de360c7b2e1b69bbdc36e61730daad6e5e5142cd74516e2bdb6c56e5e9bd264625e2e72f21b6babd6d7195b4c18e596e95b41d522b70d2a4ada96576aa574eb9510631cb21bb73554c618f5d43425e63e86baa93ae0c2975b5083ab1dbb715c860cff2b0932c8fe46d7754b1d8351)))))
(br 144
(br 143
(k 7 10 0x1832729f3528a234dda8cdc5ee7a5ee829a94522c4f5836b36e9e2d2c508567ae42a67ac19b9532a654d734114f54d73350dd19fa95c91746ed337488dd2a4c113d629824f4dd1a77d1826e91573a92a65ae8253e6b790c1b2a306d71b9bda4eb55)
(br 158
(br 149
(k 7 12 0x43b0ccb0f254acc5ce6eab93755c136d559d7f2e6b32a20ecbaf9fcaf9aa55552354a93ae0cab98365ebe5ee462be22953d59fc2bfb15995354e0c13f373ff126653235572143a91438954e5e0ec50cfd7f1a58a46052589abcdcffaf9f455d3e2e4eaa9042d7d7254b560ea72965554b9b9890b334f6234e1a6707912aaf4d8c169b56becf)
(k 8 13 0x4d84ce64fa20e9b509fc9329ea995722f532f75f3f8c111757f12a949b142bf4f31337bdb3c5ed6fa7891dbea62a4a219ab94685ad7ba7a5d4254c316476f46d4e2df6b05ce669e2e5899bded9f7111b4f8ea0f4755891b0c6dacafdd74218753b88f58a544a92a28da0c29777a8a36549d45ed366592e8d8a991f7748ca726ecf41854b4c57a6d1b3aea57205a24b1461cea5aac431cba34ceac107f6295346d8299062a948d3693e1d4b50b35ccea85be8c1183352975163ae6f35529eab860cdc45860dbed625c5491389bdd3c2a4a54d8c74982e5826b59d2eee36cb7dad7b097625534b09945cde0e2e5371162dc86ade8ba5d3e4655c5ae9e152c78b95992e97770ff5bed6075307136b62e6e2cc4ba5c1c1176fa785c854a2e9e4ba5c8d4e06096b490d55cea6f7372f74f0c1a49374c95f08535b556f5cd2d9f1d))
(br 103
(k 8 11 0x14f296334b9a2dc426eb986d545c84ad24579a74b9bc745745cb3459d5fbdc36821377b2f67fa491d12aaf16d3699a59b4e972b0b91734b9a824d8b4b1ba4fb2c8e85cd5479ba90d13f892aab8a055e9b9bdbc32d5547682196b99a8b917341a586e96b86d564e0ac99681c98c4adaddbd8cb62d7bb8a7c5c9bb559b834f3e3631d336f75f2ce57ccd375722b3672beb986d0441ebecd83175dafc1eb216661e6d8f4b0892e536524b9669592b2b986cde5751)
(k 8 12 0xb950421d96dd09b3aa2ecd11a6ed5454941564b2335833a8a0b750e0a6468b36eb2c23d966db36bf2b1459b8a2aa52651486d04fe265892d25ccd6e21173fcdc524db6daa84cd64acd2c2b252d726d8689966d04b699a4dd5f3fd2656565491bf2935f123a4e54feb8cdd358e895a442c912256b942945124b948e343044fa57075c860cdc50cd407560cdd3f714ad52cd09b9febe0754889152cdee20b9a0e141fca5dc4b3a6f83449536995c34636ceaa9555ca9e049bfd82a5a2465e9eacae6822be7fc1c5c736afda4449734114f43abf4995c76a2c5))))
(br 147
(br 143
(k 7 11 0x10d1696099b5c8a8a9f0553553350a2863dc6a2b94e889274a288da0b699ab155216954cd4c7608c4ae41b7515ca742e58ec10b4b14b4b066a0bdacd8353a2aa4eb5521a31cdba0a8a544a6aa66a15134866b155267969a6cd6c61b65ccb986d444161a6095214f4ed74598db31a639453a46d4573351824c95219fb35cd16e291)
(br 103
(k 8 11 0x135282a4d8c496965a6821fe932b17231450ae52345149b193e34c172634aace56b509b5c85c9ec5ca9a45e822449fa4a6ec616220dd15ca6e56cd0296bea46bab99a85a5492585cd74f735b184dc5c2e5a6b326a1a6b9a291728ab3d791c28ac526e2e265665faa85259a9b2922929d4356ab395d6c2e53a2e59a10349304284a2b908ba6d72cd488a318e9b0818b8aea75662cc5ca6d8e91135b589b9268ba453628cc126a9165a7ec63048b89b63a1a89048cd6fa4d5ba18d2d56663d753a18e9d2d61ab9aa82258a9f05a98d2a3045ca453ecb17266848ae4a233448ae62e9b11731cad95f52f66b948863a44254f64f8694344ae2cceb95aace5751)
(br 98
(br 168
(k 8 12 0x2dc10d54cd49369166205b75716660b1c1b77117335126add253b5506dd7d4d8d859d7ca4c5d020a59a99aa98294926a2fb17a4a76aa52459ae42fb493095b2fb35bca746d982cd2b62bca531ab3a4972a282ded2892966f0db8a4429e3066f97b897f4dca9a6a9beac225b654c449836365e5cfe45c5fc35a0b97b49a48910d2754a608c1a28754166ea94985a6be8bdfc0d691d3963cb945a790d274b4a364156986aa46668a48ae6ff35ada7c598b30a94d9662d2a93058e43c18b8b06a6a24c1112276922ae29b41b5e5d4f5caccd61378305aa7d72548a944d34a52be2a69ac13f99913659d7c5c8b386dc45098d5c91b15f489530db4cd411f1a08f17bed26b72b)
(k 7 11 0x21b350449fe374d29227c8dcae9a27c35caed2b50b9a48416e3375485c66ea931ab9369412c74991b34b4891aa452e461bd73b4a46e34523607daadd41837d08f9b2fb4dba97d3551bb4cae920b9a6a927b0496090d09f4eb04d210f0d21b050da1261b1b54da66a29aa922f8114d2faa699723995a4a9a2e57c4c8b3afa2f7da4d568b5b))
(k 6 8 0x15f1371723c293a722582b315f8b8afab7799a8a156c2cd8293b1a7ca0854b053a6e8549fc8ba6b5b3a93515dafd24b0a8b1748d5454cc7599b62cc6091e1bb5faa9fd972b))))
(br 158
(k 7 11 0x2d6575b29a636b76f0a899ab918ea99addc958c70ff2ba981d51783152a715293b18556f29d6e97b554698304ff7b2d6fa634b5aacaeb72f135a885268b632e224ec7511512e66b776092b6e84ad838116b7518395d469b3716e0dcb72a58e4d86ea74a93044e9825dd4d549d6ab1f)
(br 143
(k 6 8 0x41db45c9535d34443436ea371488a924c9136c5ac36ab370a8cdd725a462aa46698a9b2d25950d548a92e53683b186d98e1bb7148d44c12a25eeba13a8320a6469ac5b4aa6ab35)
(k 8 15 0x16d36ece306933720abc90514d1e11ec11837f4f8c1376ab350cbaf937a692f29b3757cce57d3726f4dac8aa964a6a3d532b28aaf8116a9b49fd459ba5e19b4d2924dc44d7d5369958526c61735f58e8a09d4fb04aa96386aa6d335066a6ebe2bf699a85f6d35fa4caeb60c756d3a31e3b4920a6d83fa961a1fc1fe1aa5292c1b18db0afb053b49aacdc2952223a9f6083360a3344b8c6a7d4b5f2990e910a64750ec1a48cd6e58d2c6a123a4ed55725fcb49fcb1d1427eb63351d6094ba715fb595519b05dfdcd53350c29534d5546369b692b62d335ca8c5aeaa9a6d2ece2a5495f65e1823ae0c1fcc1c587f305434d9b8a68a514ac12e54e26eb69f2b6539a514e5365886da421cff4d21a66d6d36a929244a9adbafcaea2c5))))))))
(br 141
(br 143
(br 97
(br 65
(k 8 14 0x2dc72b14126b76684badca562db449844a36a22766a4856e668cd2652128a266430d14d5db6d8aa12729aa6628a63a74a69b434d26144994ea5d9a19b3f04f4ae5953a5127e81c1a1c25ca5b6a6443ea24d6d243d5590c14958329fc9ad6e6617e829a42b959224927fb4851a2d358aa926a2656e4d44f56d4cadc9e8bb274f72c912a94a8b734c24c9ca74a2a950b045485452b5936c609bb211c8b1cdc9bd44428a6a55522f0ab508967a4dd51095608e4296ee6e951a6cf4fe2b26da428506d43aa58a18ec10a9db6de5553facc84868da21f5136ca8a1d1aa94494534c63aaa87d446da6e631655498a26cba2a4a8de51a872653ab9)
(br 114
(k 5 7 0x28a5f09bd355229aa92b6992fb140c53daa69abf099ada6a152632666e9b)
(br 93
(k 8 12 0x12b1121132b1ed535115b828a23cb041b55229ad312a4adb67b5aa849a98e1e44cea2894ab741fcd3288db1fcd3ac8ab04ecaca28754ae422e1a076996d8db092458fe2d49f94d5b3dc141d93fada1d52c502251ab14a8589515cd35055284cea2b529a12a512a28d43ae429a514382497c3b82b155210436a54db16f458955b862aa49594ba8ad45a2c72b0a94a9b75128d346e959182a9278c1b68a910d29ab6493dc15427702fa652a5d6a22a5a61335b10f3f10a5a8b6a1d534d5c81de1a5d12b54a1d8a9b)
(k 8 12 0x2844eb042858edd0a927ec736d3ab915b5fd0e0a134aa69a16986e5c5a6436d4cb14272dd2e4a207954ae43c9b689172c507d9a952b1a68a11122a4feb923c36a6d5633499844da5829512a3e83fd444aadd12dd13321d3a29a6ed2c54d54feb907d6e9722d2a91536d13271152b9629dc609728f036a74a69fc274db555c8992a4b48775b242aaae58a9b2ccac9a953cc9a62a436b1c448c590ce4458a9a99531dcd7462a4c718aa598f3918a2a6a7352989ab7429b592a6a21534d9aac429aa95c87b22d2a7f16d549a615c6e9737510f33a8a26562e4183514d52b2b2ee314dd459514d52b210a6cac6e9c6a224e6ac74794d2973918b35054ae44496295a6cad370f))))
(br 105
(br 104
(k 8 12 0x6daa45a53214edb54adc284ab09ea92f839e7c44ddd4ec12ba6268a2a642b917b359534d866aa41124b1cd4ec10e6224d6b70674c94d11b450f35d1535536ae4eb4716e36ee20d77749c9b4c9275582fa245352655ad43b87736cd6b729ac53389b49c4c8db26d72152db5b866d358b773ace4aaaa69f8b4a9c6095b2e41b582750fe675597f3e14d25a9f16296ab9384b54c0db4d5caad372b051ebb214f54a29d824e6b70f)
(k 8 15 0x52a9c628aea9d83852729995d528b929d8377172be8b926c596729366cfc668775a93962855ce45a8ea2d69a7716a6d50875242a585ad370e8d13ab70752aeb69fa049bab61d67e2ed45a69b5730d020ee2a15b99a02f98b3bdde9abb09f97d22a75a80be3fa25424caec48932a7628acaec990cfaae1a8917626ebba299a6d16e0912f9077753cfd72db16edd82ee7f05066a42755f4efa3538126c15393d0613cb71769320ca691219ab720c9360a9f165343c99ac107b55976b905a4c182937a6dcd5b49b1466a6a2d5121267560a9c4b8acce67e5544cc83909b7392ab533a8b905a8835ccf67edbb88cd0bb4e4a214eb93ab6e9a13f3daec6098a2d55548976a782ddcbe28e5dc149f982cd12618a2dd733f41b6e4e29a55ae45d8999cad417e7e4bb3536a9))
(br 77
(br 169
(k 7 11 0x151726d2d2a6b146294d66a642a4bb2d4da21ea928e2a54a44c154d6293f4f5329317e485aa4148a9a44397f5b20b2f6293f4559a8322a11389113590a8bd94593b45322fc44854d554ad5335062e464cc7548895cb545fcb96396ed1334db5d10f689151588a99ad14c84fe42d522acd41890b549396ed1099498b953b34db79)
(br 177
(k 7 10 0x22acd14e0ce1a72b141ee7b16266e0d6e1d44f4db2b55b44394be534aed1468ad468decee3343bb44869a2c5b3937272b496da69b58e933220dad13141e67289b4893e442e59b6d24e4d54e544aac9d72314c751edbb1127c89735cd769a1394dd6ed18a98c12b5b5c8959cab76685d1325bb358a19a5cd358e83)
(k 8 14 0x152d53345b9761a3692245969aa9639b426f69448b694e8754b14b69559792f5ecc64dcee535455ee7e991a22fd8a34454b140dac768899668a962d1c4dd8e4c84cb34a962ce4ea4846a9396698b0d0e2152779bb1d227284fd8eb9087aa97e4856e63b54d292bbe893cfe6ecd2729b8a2d1ca693756ed339868bbad347908556735b51e563345673aa2e94a2a9b279fb1507830a727a9564422ab4d66729e8d1a6dae569797b10d3467272d9e6e0c55d98c7b24f8329a22cc5a56a36b9f856e732f12ac89399bd9c4565e536962ec5654d3694d62ce66ec7139938bfaeccaa4f39b5833552912dcbbbbcfd2602a287b5b073f63ae4bbab60a99ea0b519fb54959399f92e272c78ab349f9774bcf65dcc656d214fca6b952bc193f18e7b2569fe0f7e534459ca9918eb9ca93f08795a7e694bc9fa575bb5b150773)))
(br 85
(br 177
(k 8 14 0x54ac4c125611a6a06d6e94c534c72b93b4419ad15b899a550da8857172609b4668aa4bee648976730cdc692e6aa719a30418cda0c78f99dcd522e4cd8695b13d2249dc793397dcc29a72670ae4d66613cb3b1f733f89cc9cb9adcda7543da21351988931dcc49d125363860a3d270dd6689ab751526b4d6898c4a935689cc0e295a893967d3d59e6a14d9e99a4318d53339597c6682849ec106693f1e04f50b065f73548adaa49e81f5427f9781d512478b93f9e552c114ecd958cd86809e3f93a4b27a2760a5f60a8425f739c92f44b758e83)
(br 147
(k 7 10 0x29b472b7390c1b8a56ada8a5a50d4ae8e831519b95128ac1d6c26b55addec5d57ec749834f3545a575b4dd0773151a38db172b4a0e6a15355173b8aab452962d3915cd4bcbcac32f55c4ad347ae8a6e3c95d1caa9554aee6c6cd6f353)
(k 8 13 0x86d6c609222dc1fd16c19c89bb6d777326aad89aa3c3751663d1d4c6d8909356894d6ddce72878d12a4a6df42736dac8a94d69a0876b69c2e5534da8dce57331b62ce6d9ac26b4d546d72b99848a9c9ea6a5f14c5a66a159bead351173352fcaea60a6ab32b6697cbf25e2eca6ce66eb70bb9ba668688a97db6254b5ce4aca9b3395d44b48a8a8b4d5c9672ab2f29b339ccd6e64d46889ad5742dd1a254dba4acd160e14334bf6d9a315d99cc2b33d95829b3d95a0d520a960cac59e562d29563c3e6614f2b2b697b069325656d26d1d4c54a426d80a99cdb6b2304acd6ea20a6a9a6dce5733cf9514d4a72b6930dd4567a304dd56e6b5315bc88546575bbeccf6687)))
(br 93
(br 153
(k 7 10 0x8d82843b56575105f60836b06d25350f5ccd409d3492b4adad0e16a6ec14566bab6a6a1625fcbd36c6c71355ad53a684a9355c98b4d27fb3398c52e50e14c9bce42e4873194d4d44893224d42c52fdcc2253fa88a6ae66a6bbbb6c5365614f05258c515360ab62b2a8e6eeeb1c1436eee09360cd462972dbcfd34be041e3c53b6eef732e629ad385cd36d78b41cac20d9f958a6cf5059ac3d0ea9)
(br 169
(k 8 13 0x485354fc534873b862e7c8753cac4fd0e938c52a493cfc54cd4be4fcb4cd6b6932425467e0a943c166a4841750f35cb93db1905454c71056eda64e8327a2656e9a82f8c6a9173354384cadca94fc7bcd6ee4d52bb186321c831525ce649aa8b890a94ad82254c76eda64f5d09a8bba467f734ad0e2a52b3b88d3154e4d4486da8a90d53cf42f93553dcc29b3d3b97f18b9f53cace61522a462a94b1b4c9c52896398c6a72995102797cb694e8790cf416ec1b4cd44166a9ed8c5d454523059f882da66b2741e8c17741cf458d779ea7e8da893f0c7b18dbbbcf56e1837714d416eeb19e4bba9ab99a8a5d44182839fd345c969a68c182cd64f79)
(k 8 14 0x15b10d4598f370c512a62e65524d6f33f0de26e43b1e4e29a314a6e6c5098b779bb6c30f6b9393d18b2114d62b6eef3f2f85aea33f26a48428a49354b92fb6e6e09d2a60b5114527b213d92335054b46639a8a912290b4663a8a1e7f7716bba9ee054b1454b06d33f82c9d0618a8b36c486a262cf46dcd40e5cdedd1634f9f6dcdc66c2545cb6f1f7139edfdaea22a2950875cb6f6622ca2a564f3f39dcc20ac5869ca1ec4adae564345df6e5ad8e774989ab143758e2a58a7729cc65144ad64a2854d358f3d0a8b161a152c53066b0514562bdd0763)))
(k 7 13 0x9c9a2b708762b1c24d524ac2b28d5c87554b142a4b962cd54e20d535b893907831399ba57732d6bbcccf62dc18aa92d50e54e4ec744d349384aa4433460efec541aa4112a92e69d41ae50e0a95c89962a0d6e20d3916a935f854d553920c3a89cb14b922522c5883049dccbe91bbd44314b91396297291d985cd542dd0739bbcd54f3f12b58848ad57e18a41d4d6e0b166d44b70e54cb154f15))))))
(br 149
(br 138
(br 104
(k 8 12 0x49c2c64b53b1409536da506b70dd2c6c61cc0fe7db1a0d6e28f55534bc8dbaad264eab14db18aad26a6cb16e8b9691fcfa05ae5d566b29cb38d64a95f589fc31d5683b98ad84a962733f9f4a68cda4c5ec65a43fd8c5d6932729317a9a6ca995f6da5e0c5a6b6ccd0b5449333d035ad4c56d93966e6ca22bedb4bc2dd320ff55558cdaff1c628895aec4ce4e45ab6ca4b344d86096f7b16e7f2d6e251d7ba6813e79124a2b5cacf4fad3)
(k 8 14 0x31c638db65ad463a5e4e420d8f496db14179469baab2d67229cc5a4b3434ccb5a8dd08bd36f226d33578dd5b9d45ba9d9a2b3552da2d59b3914a5905ab353e4f4cd458c306685ab5c69a416e2d1671a7f6dd242d6720adb371ab5a495b36c5acbeaa8162a644d98614f59699392da5b93d4db0dba3325662e6d22f2f0b240a1d8a5e463826eb6b56289f53d64408af6294f3966a845ee7a4dc950fa6ed7712089a6a555db48a732c810be44a5440b343888d65902c5ac8c332ccd17626c8f61e2c36d962c68b0fe8bb0dbb5507f4f87f18ec668d17a98c1ccc93a2f5365839e1c939fdb6194248fe8d0ceb561b1692b10c54593e18c2852a73cf92213ec59988318f5f18eb749d561625916743a544c9992ca92c529266c9d9623c32e5f5512a41add8629c1e54f9f49c3370a0b38d27e85aca1da6c1))
(br 98
(br 96
(k 7 11 0x7f2fb330a71acc74b0a927e660a2c69fd0faa86b50cf4999335563a5567b210bb29d1649d066347312c588bb4f98ec61fe93a7c53a1c117a8e4d0e6320c29d1673a98668b558d8c2bfb3be8afb1ed28799b2c4f89eb449099a9f39a4e29c242835d965083b5d6d4ea91964cd062675f214a533e159af90ed75b53a7d0ed3)
(br 173
(k 8 10 0x668a944843a454acb19a21d4a16ab121d129b0339e819a9f29a1d9733066a7d7254899aa443d529ccf5762732f09ec3d52870b9284dacd4da0c33466d7c994d84da949743820c9b43a242a50ea5a984bd0635abc9788d344d627c9766a6c3688326d3e29c9eb469aa0c2e56a9b54a1ed6d316a6689909b34d442656acd3b8264875a9dc509b61a3351627aa6ac45f66619c975ab342ed6a59cfe1b4bb3b93341a1d52c3)
(br 166
(k 7 10 0xdba4a8e30e7ab51a661b34668cdb685aa84910f636cdaa9538910cd418cd2c912a9658b18a9c1d7c47c9c4e6db3d16b47c394c36aeab48b10f6cd99861b345ace67a19a86a845c99aa929486a24668a72256b9da89a4c691212e8d5c88736e721b46194e6d9637554887b2d590b15b96387d242de9254a66a3da449db69984ddee7b39089868b154d456a7f)
(br 159
(k 8 13 0x1594bcacad65392129eca1dd862a28999a1ca59692d333a896528ed3aa96b56419ab5555725a469a9d536516a1a4a769d44476d22d751566fb334385ccb139987651a7471599e969a39a429ecaa3cbd33952aa2ca532d669a88aaad3470af49ca697d948e8b2dcc489523d1a73a97d450629cac85310e69a8aeccb998334a234aa42ca99aa4ee8715934a5e990772c8774dd077b12e58841a5d525fc549127743d4587831874beca0f4cb1972fa88b133a97a6c83026d4e455c84dd8ebaa0f3b51b98b98afcda9cd98a553d4461d4f47698ac99a13732eb281162a9ced46675f)
(k 8 11 0xa9b3ce454cbc5461a224b92a28746887476ab2109929234ea299aa50e43d4715263d7ca4a8f872be4750d5498d4c9fe4259d4757caf947054d65a75fd994ca3e1c2a36713347ca8a3e3427333b3a8f59c18d34cc9c8b24ce345b66759af9fd2e13790d2c4871b39121af89d5f51d3fd242be57d83b3ce6b24de933306d4343fa6661c7643470b3a1d525253a32ca4a1a69162548cb439ff06152c2b2d3721a2663d54e744e8a98ea1a7fafd451369)))))
(br 93
(br 96
(k 7 10 0x90a7a9513a61517b48a53cb2c53893a0c3fccd2a27c16f8341a6695c59ac4e9274d51632d524a88b37499a7a95c5853a2c11d6e93a6a95bc9f452831b2c43e7a90a9d3e1f53924e5ba2493b2c9a8909cd6ea7458af30c1b4ee57d4e872c553551a6549514a8ab34cc3a5854ce41533799a1f519e839d7cb734c4f4da3eaa642a1)
(br 110
(k 6 10 0x1490a4912914ad44a8c84c718b589f45a827521a4ac51627ab963d54485164a89ea0c486a22734d9eb0cb1ccd8ea1)
(br 90
(k 7 12 0x4e55121c5568e86c84143514d89f53854d447d435964dca9d7c4750d90d1c4ea3a45d472ea6dcde1b5144da499895292a8aa41ed518b9dd8610d43aa43688754a25a75b09b618b5cdd4769826da75b162bc8ff50ccebe56e4e12a8909bce43ca95720d3a5c9d4709cab28dba9736dcdd130d26e8b8ba2961aa1a8d346d951998952e4a6a85862a34d27c1a5360c6a72b634a6d0ea908753b6da73f)
(k 8 11 0x1b6b687549636916210ea941854dada73f0b4dc55baa8f258a946d921528874fd5b28e9fab64710f0d54a9c544226a29fdf49f91d44a420154ea2444c36a36948863151b4a0d52950a9ac8afd44554a1afd1e4226cd32aaa91552a54a43454d551351034e1f55548acad73786ce6b62846394245c8d285235121a4f6aa1b5421e54a0b24de1a7927a86942a946ce69a48455643b303bde5553a899d65435f273271aa20c6db4f624f4db11a43e0c3069ba5aaac3639590a9b8cf4aac7410695c1c364211b792b2a199d467eb9))))
(br 88
(k 8 12 0x2da2d3494de0c609baab0b4d764215d9096532153550acda6f7214d55631c4daa69ac309b685ba16b75a6a7e5346ea9a63b194d0a965b04dda98dd304a691ec71830f132c48c72545d4faa9bdad42ab479fc85873d18219b17b38ab26d423051e183792d224ecb60a3c658cb3f8a90a96596460a3f061828f53d8cc61fca129a8f2d25a6ce3051e50d4c304d61bacd4d84b9adb615c7f29a8f65dcce62929b19a60ace2a443a76aacb2b611640dd536a109db48852e69a8f61d445453f1a34d4486ad454d4fd2e26a7d1176697910e46d36be5e4485aa306b367a88cd2a26ad9c66b74c19a9ac15ecda69828f558872d28f6182a56da8a6b670c4cf429a7b9d548c19a9f411ab5448a5a687f2c6a960a3d9733)
(br 83
(k 8 13 0x26eb6a6aa4459ba05f65ec4aae0e9a3754da998c458d56e8b74d69a658d504cb36cf4d4fd36731fe137669b50fb193f6d8cd4da0c42a9aad95b604addd66e334c14844f90eb59f84fab6a6d9ea6043e1d6b3f1a254d6e5ed310d1e44fe1acd4d9711fe631cc20cb69d7065a4cdb8a6c60ad20c6910c19a9cf3e1aa68da536aba984de148ecfc668cd15e4484daacea27ea6dd497b1288890d6bc86b5c9124bacb443355e4daa42d452b04e62d5369f69d1c375a207b66a7cb391ed15c89f2b290d7c2c767adcd5820acd7e7e68ad45e6be9fae5b65342aece5f16bd389cb059515bcfaad5310a9ae9ece142b92ce52ab6c1afa1c2f24d73b9bafab6af6999f0e7630e67d0e621a3d9733)
(k 8 11 0x21c699acae98f470c332cca2e59117245d54a2509fc26f39508c34e6aa0fe8b3445591761b1f4220c9b30f5edd05ab4e8e56461b1c61def073f00ba7fb1b05560ba43d545ed730d6588726c3590e1ad5e19ad12a537710b94dad609717c2e96a7f4db455795699554e4dd3058d046aab0d5c883609fcb561d6c5a9519f89f15f1aeb6af698b91f49f93d8ba848f61866b444d73a7d0adcde7a4f6da56c54b06b2a116aad8a4b35ba27ad1609ad5633446d642a67a9aaf27d0b5b4a3c398c15586eaaf3e2ad830abb49cec622f3561d9d9733))))))
(br 155
(br 153
(br 98
(k 8 12 0x272bf1721cd1e9f11e16a1ccd6774f97e58d4e6905f9cc59cd7779c853dcec74507f1accd908db4863a344591b61335990dde72d30c736d2627399173854f8a6d1c529b68bddc961156da4c72abe2960a4bb18e511edb39b2c8b921a383fc84db9ca3a72b0ca685370b51ac8dbc6a3a28adb1526d964c7a48bbd44db2fca8846e64b21d4daa4e346d84ed4507638b8a127ea918d27cc752a467f1524fb0642bb)
(k 8 13 0x75334665213aaec28f215dd44d311a6988315e61afcb192162586cb2429fa9d52525175ec9fa4268b4f167d0db0dbbb97cbd8cd6dabe727297b2b22a6d749b19392e4bdb9434d6dacaa3212a317ce83749639b34124cd25aa5512a2c3242d3c5a3c8b8dd908afe367e0f74191739d7c545638baecfe14d6dded2128a18991ae569b1c5c8b94d6d939484dd5dd7c164255739b9f9638b8dd6346ed1e435146872a9c9315eab17e29db624d6a4fd1760aec2ecee2c71741b0d524fc5b6723368f2169a844568aa48bbb0739ac882b2c3599f65aae8e51d450cb9cddc6dabc3589365aee7faf88bd646e861505bb87fb1b2d8f472925dd266dce6a24fc2c77347aac182594989328f6307f14c934489352ddc96cb23a72b0d5234466c8422a59578c189657d3ed1bbce5a767))
(br 97
(br 93
(k 8 14 0xadc5cff515ca9422cf762aa41ed8b5482dca22a3053dad4546dab986a54a88b74a9b62a38b56d6b1b6c5e8c36da3a89469a0acd471783151c59ecaddac60cad9ed6fa3828ad9ec1533dc59455a6b6092893de5e2ea10c4add350a2aa62e36a3ecf642a1608486a28d2426dd546384fcbe3ba54dba293d90a85721526dda436905548ff212427b8a6a8427f8358cbe996dd158a830be6e84ac348b31d1756c3b90da8cfcdd16e18e09d5b8b91cfe086a5374ee23c19050484bac5e5a2c828635cb1c152473f8b9374ee546c717b6877698e522ea12c62a9b)
(k 8 13 0x10d1529b21a063265363b54dec132c586a428b136c721a3dada8a834aa456e1a1964de65530525ead8a94da658a2fc9b4540d2a9a688694d2d783bda42a9828cd36c9e99b211059eaa532c52cce45a98253419e424865e9962a2b1d0a96283faa459cfeab6588b2ac5a8512acfea95f88ad24c50c6558fe18ba6ded6aa90b1b382f8ef671130dbd8b562a6536e513263945284ad8ff515c8a2aa4c7608c18a85553a5b5123faa5ee214a5274db121828b928b638ba841fd695169a17f558b9552b621a9fa6d77c1ce52182aa4b485bedb23979395a6b60ee455161dc82a2f2b7b45cfe144195151b658e2f6d9197c0fabf335527ba2a658a83))
(br 105
(br 138
(k 6 8 0x56ca74cb3429cbb62b6c62539b383fb04b53c9679782d53f490a6a868a0f29f5ace59a14eb7132c509f53ad5b6d1)
(br 98
(k 7 13 0x2a2a71b6539cc1b6a94994e5f27eaf033673676883352fadce61a2aa286caa3ce4b91065799aa9908a90bea76d9212a290b32a90caaaae42433dd293daace569ca9d434539b39354e53f1274fb059a5dd49514a2cfc66a1b5104fc75834790853cfdb75f2722725d9e8d127c52552515a339669b74d0cd688b2d15b648c4f9267f3064214ea393f21242182a79eb449eb6ce636d5b9393f34452c853699)
(k 8 13 0x3442e42eb05a27f21a5c6469f8d160d149c93eb51524e5215c81832136d52354a95cd542ef4b90ce4ea27f450d1d56ef21418c1317230a1608964dddd3e304a9344079182cdc696948512d13ad9c0e6c13c8d14d59a3356b62e429fa3a9c9f8284a2b507527fb146ae4ee43450b0446ae4272adcfd6a1dca8cfe42795490d21a142b53ccf4539366089b6ac853e2a44f4a253ad4a28b52ef55d496b48d4d5082ad6b0d1b1509ed3fa8ae5b6bb)))
(br 145
(k 8 13 0x11790d54aacbc14e832ef39c1d144e9628b86697e57155b8adaa7548b10bea75b8694bc58d4e1d41bfa4a9ec683c1d158b3d05ba9d9a099aaadda213a28a834cadc9f29d8b1514d62bdc589778b8db16d9e92d521524f964b113e2661a27e2e45c97771b636d326361b636294d56c6da7e58e931593b2c15f3d8b917aa8d5868284b1a9d6adb1824850d5c4c628f213ae256e1b649aa49f8aaa7b95909d44f5525cc5c2f8515b65fbb8dbb1a641dcbe45c8bc841325fa2b6eee0d260e8adbb1e5c2ddb62a642484ea634a2d545fabca2d8e2f8962890b150d1213a87332d329f1655cc6350763a28c5cab6c4f57290a2a549630ff21121bbac74562c5eda183a2b6c2fc51532c56dc555b149a2bde4ebb)
(br 73
(br 177
(k 8 12 0x9ca9465b0456545868a99aa2e4d5964d4106c1a2c5d775b0dda48b23353e45c890a94ea9452716c16286ed246e9643062ea113a6db1416b694483cad54b0d5dd4459e92414ab9a84153f5b152a51356090552b2d8a1d49104ada5453a90d48d9c1d5369f53865a0b351aa62c3577470ea4c9350f25ad2468a6b776085ee72d12cea4b1dba049d8a85672f70d4d6b73d1399e9bfa2995b397157c51d5f4798b9509f4ddae9232ccd344526be51532c56d8991a2b4d555119aa88cd556be19b5f62d262f15)
(br 193
(br 93
(k 7 10 0x11722e6de2c1cd962a4c74d86dd7cfa3048b98edd2cd546d8774d97e6e86c4ef2145d82a124e26c892a436d173b97ea1a881e49fc1536a96ac341dc9b5562e86863cfc4e6b70d45e0a2a3451527f19615ea941b06420d25dc2fc9e8a836d8590c748983491454e5224cc357ec5)
(k 8 14 0x57aac9b059d7e9b68c54274a94db146086098d8a14d9c84a9675fa6cc5a4b462a121b3a6c26d8b3d18929b3968c54b31d090d2e7a264608c1c48db5a58aa9aa8db136a9434556f6b6b443068a52e42a705ac66ec6ce9b68c5453952658cd19aa94db1672312aa80794dec6738d22a9cad289b3b440cdc6d9d4e18d226ce9b62c345296753c868e75057aa33f3044da9e7a11e50845d7e9baab462a0d25dd39a2b6c548af2e97e15250ce59a9b62a0c29460a74dda4863d244dc848685472b21436cea7a384ecfd3928b6513a1dd8e1dca739b2c868c722f5b3d951272a15267e2c5129b6292719a9b2a22fc5f962cbaac5c5a97e524b162b6e2a91))
(br 185
(k 8 11 0x2fca4b1c5ab6c39a4e14a18eee45f3e07b21aa466c54d84da9c60c56e29f17ba694957e42304312a7bba93219e8314629364fd9da26dd262b1d1675393f674bb819b9fafb1c27ebed14dd9e2a1cc5154f7721a39a4ecb09fd7c66d34ea284d12a5325353f086d7e7f5b82a6d8b390284be95608909b77727f2762873115cac9d961b78b10d4598f275f89125417d22a905d628916aa7c62890d7c8aefd6b50b1d36bb)
(k 8 12 0x4fd3522e1533f45e8a5a66abb0dd4146eaac9faa85292d2726c4493b55628afd24a90c76e9644d90620c376435fd8a2ea11492a60a90b14a49aa45d8b0d5dd4454521a48d131c9f2ecf60e6cb26c258e629a7b162894db144f841ddc6ea6d8ebb4884f1969131243521636d21130d48d9c1527b16aa5225369f53d1c346aa4c827eced12a317b491d45c6b2ea3457f550c72ed7e66b144da2e8e82c4c69b4fd9e9315))))
(br 65
(br 177
(k 7 11 0x12aa986aecd131462bdc6299645f064355616ed114e7bb343b86d4fa2ec519aab0c58baecf75b1ca3dc7fbd882b15223ded2a50a527d8a2970627cc65253513d9aa9c29cc619aa14fbdd5620b353944153b175db041454cb15b62bf497285b8ff7b2ab690b7b8ad68bd15a315)
(br 193
(k 8 12 0x2dc5b94f7716f2732c8a8f793aac21a6db167e57c2848d5cd444161a1dcc7909156db149090d6a850a1aa95c9590c79ed441fd3982c343f98214365d88c1d1c858a5fbb93f05f9254515652c8552c112a609722430d54b54a290d02ca9583214587b27e13cf6a554b155e1cac10bf0a19fb6ea2b90990ee7b5fa0a054d967f456db164ebb093a2d1722aafcff164fd153dcbb50865bdc484c75c8bb6a8c768974728294998ab44fa2ecf7454b2bfaa8ab172a528ea704a98d1a528a95b40c689d8d45aabb17ef7868cd2fc5fdac51d9ab704fd73452e98c6395e394c74fd9a05e5f0fd7e7b0bb2be7e272432ed6e1ec39577154c83b8fe8b1773f528cd8a9b)
(k 7 10 0x16b2de15fc6b1576db0c553996172c7172db5d80f2b98689fb0542414a8c84a2b6d8abb2fddc4f8c6558629ca8b31c5ad5f5fa0b3f5dc9c548631ef1622aceaac7b5085dd6b6aaecf78689f05f5d8cc173454bcba6315f9f8bf539ed8a9b)))
(br 57
(k 8 12 0x22abf08b60942116c107f4fa84456bf67cf9592850d11d9e9ee59e2b9f49d7eab26a508318f69f6284850ac5c585164e8b0f6db5faecaf9392eea222d0d394db62917115a2aa227d995f6564e22d3f0a78e9766311edbc5b2c9f9694fd165151d8693f4f843672c50c6bba89512734d135b5b073f9e8a509fb6967afd35ee2bec513f170c5a4b943dcce59c3fb153ed18aa6c729a24158a32cd10696db146898aa5b48e50a6b9cd4395173baec4f5a259dcacb608aab45516e8cb19a27347b386718a9fa4a6c4e6aa2db692ced1e3692e51763156e478ab65b6c478cd4dc5e2b63)
(k 7 11 0x306f70f79c8c5a4d1c2ed6a62963510b79e89eb4672244c7a8b744d54e554c51ca9aa9d764d4c503eaa5323527f5588d2726a6289aac415cfeab11a4f9565b04a8865936d12e2dba480bd9f6ce62d1d36d10b76898adbd1862aec8f18a5da6e2f15))))))))
(br 101
(br 158
(br 179
(k 8 12 0x2d48aaac2958ac12e43053a62aa4beaaa4b1775483bb0449893a389399ddc559275b4e854ddc8bd6d8a1162668f54b040c347c5e67772675b5356225ed318e18da363054c5eee15317beccc970f29656c11e49c5eef33162609525ccd61e2e4a8e245455335aa8608c554d444cc563a4344996d4d8794cda6d109fb44b94e94e554368e244c158aa99c9d431eee414c3a6b5bb1855d6c82aab476997318fa361cc6cd521a9905093bb90f7304bbba3a3044bb1df6669f)
(br 197
(k 7 10 0x10d97d8d4b1626396d6ea9a8ad1ca383161f1799ddcb1a1e5ed0f4187543c8bdf6675b28a24cc1ca83ad570628ea53535529254d658a314a4aa59918b15126d3bd91d1837d2e373183549835cd56a33f1722742c4cecd479455d5992e2a710f8bb0c5351725db5522435513f9f2d44fd4b90c758a3449f28e4b21da723)
(k 8 13 0x2aa1639ac3eee2a6474b296aa9ba8a84549f11543aed8b238bd4c171a9e1ecaaa9bd555ba5554bbb9558a8b6ae353306b6a2c6994509966b161b77132c391d1c868b0d2d53145b2e0d8a18b4b1715df0755a89539a849b0ef73f29a4d6eea99332a7558b818b77062aa6ef1749d2c8bac608f24e2e5fbbcce1e31555374554ea41c545b6c643c8e5e605451a69ae545158a60eaa9a945a88a713597a4f8e9b11d6558a302c74866a476a2ff21a548b91330d2a58a19b799a9553145cc36a3779fdcc9c855b45a69a826e7258dec58a2f894d5520c39faa4a8a8a2a7068ac5cbd9391f49f9ada69ab46aa43cbb26a5d949879dc2e62ea48b99aa7caaa72878652d4313558b8f5621d4512c645e1f7d2d59a22e9a89f1a4a54ed44b1ce60aa9628c50cd2f7056296aa914ed116a5457620cd34eae61b5b)))
(br 170
(br 156
(k 6 12 0x41482dcc5c8b9868a9afd535b10e6d8a94d58d5b42a60b4db98bb93b8d5b54db3859d35bb843e767e9da88b6824c6536d360aa9adb144fd533058e132c56d9a315055d9d8207d60953b49fd52f7)
(br 154
(k 7 11 0xa5376a2912a272b0437522728b6a3b695458249060d2d215d89d0874ed445b4db2162ae490aa234d535dcc3a39697b81ef77528f751c4ed4583892a3492961be8e9fda6fe0dbbba7e4d90593d46e65ec61a4e8689d2c41260ac5b6da6b6a9)
(k 8 13 0x7bddcb1a990d2a7a714962c5e475b09936ea71518e5f9a652e4617c5fc8c9f0bf4cae282d4eb61ef4934c2457f23bfd1c4394533a9d2d31d6295932abfacf1d23a16959f071d628b1bd9931a767afd1ccaa3a11dc1a6efe60cc5516e614f4757c2945ca357771c5d46422e34b34d1551ca88bf5262a1498ac8d7648c1228b91afe8f7f17654697730b1c989322abfa9d6e4f3f28e61ac658f5e08322c52526c72a6a3839f91527e45d1e462926e83ae0e7e23b3f62d4431ca9608d33170a063d24a9c1d467f472b315b398552d3f03edf582f724e4ca8b15b985acfc30e2f51091396eaae8a9a8d26b72f)))
(br 164
(br 197
(k 7 10 0x2ee3b5f0c9c76bf4748c64d23b2ab65ccd3af834e96bb0bbb8c542e39349d6e7e12cb1b26931a6b1d7c2c448afd16244b566c8e8f2710f29e8e152c17b91d14a835cc9fb0ca3c8d8b2f05389ce6438830d8e521ca3d8d269183768f0545d4d29abe83774b4782a4cb1c8c9651d0f3958733)
(br 179
(k 7 11 0x11d183ca9833febf471ba5444fd6d8a1576330dee169cae4ca9bfcb4b0c87ad363a3cd45450f62a8f2f2dacfac65b45b69a5b4b2c32a79f14d6694d82d8d8a264ab0fea97b9530b1d358a69e1d738ace4489ca45cab879153990e5a44a95245ca936c3ce5618c52e64d6d2ab2b66ec16c733)
(br 173
(k 8 12 0x67c4991791c9cb19354f9278b8c17296426ef64e6be2ac55b45172f6b496ab1923cf8e46696ab1b3e8d9398d2c482d8e6a7d2d25a84cb942c68b17468a9087c6aed0f132e51ca8d043e3576879ca9dbe85aa6458d530509393a1f1766845f2f3310554ce446a722c6cdc6cd69ac50977b8123a5a464eb52a2b95d887126a72941a4ee4bd4b40ad42be939c82456a9393a642451a122775aae4668b1cd53982aa58b0d)
(k 8 13 0x3dd1519f3dd159c8dd2c7699a8b91ba4eb042d34b9aac44e9235c9356093558d1cf727f152c89fc54656729a8d348e4f473ede454491ae5767bc340cd91a668e57c435b62d59a992be87416722d2a510ec19a89cb0cc99765868f279fb14939ee8aa6667c5c982592c4f71959fc5469ac733bc8f78692f2be45e6610ec148e5f9f23a9aa5eff2676319a265172f860b36fe1529945f2e5d97552ea28a9157bc9d8b73))))
(k 7 12 0x1675b6729a83f9d57ed115f48ad4123272a339ad82a339aca975b5caec439b614a25d6b670ea0da2d4d3791650f5b9c92f51452afeb6861a5ca5b3d1ca2841d6452a4e735b4c85453a56db948a3448877206b6b55c92f15b9c9354e52e51c26a9cda4e35b52c1420b39ad8acd1d399fa46cd54b14a2a5e152970a9b4a9672f7))))
(br 95
(br 173
(k 8 13 0x344bd9672bcb9a6da339099ad5359f86295f234ce2ebb07bc9c9309b2492699aecc33e848dc4d13942729bbdabe10ec11864d9e66a24c49aa6ab12a30516bb939f466891aee2e2c5ca59bc849a4461a66e5b393924c5483d94aa99c9ca832d24fd459c9cac302971a9d48891459ca2be5364e9929552bb62d2449d16438af0f7a9c9d063044be2a8105d4e53ad1498871235cc9c61ea649e468b13993b942464e24f695150608b45cf648c9e46a95d88122ad114aa912265c5f3fad63d939c18992043153a4e62ad114aa9a9a0c629152d42a7154ece5a2934d8274a5272672d2a2a0d8aa913554b958755)
(br 179
(k 7 12 0x1150d61a3834dcfc2bd561d434673154d8469d451ce59a97368e739f36c4e5553a9229b39d4c5cd1d27272d25573323a2666b0e62fdcf3e0e26b5782bcbf3f11a6889162c55b64f45165f3927aa8837afedc8a98e4a8bc314a7a38a3da5499a86ea3b49048cfe935597e4c344c71a263cfe7227add1329c91d18e91a4cfcaac565f831553a8c748d4d36930c1a9a7b152a56289d29a0fea94cb163a295cac3)
(br 185
(k 8 13 0x27ebb418a9546dac53dc2d62a18a873d99f2f899e7c7bc9d562a2af933121a89cf173f093af9a343579a9828aa51510f519fc9d764fca51ba45c60e1a62a0c58a4e7f513dc11d5c7073f93c55374908eaa67e23b3f908c713aa90f631ca952a6cdb9c849b1d4b0db66d835d88b36ce612493ce5273fa89397b93f1332f0c56db3e15f67ea6d14dce62b552a60e68ab6c35a2a9b9789ab66871518ee2c0b923d45b339890cd429ed6d996b23b8fc5d450ebb0a7628950d653b44e614f2131d06272d149a6e7f3d)
(k 8 12 0x4d52304c952c55dcfc9aa7251e476d28e56553020d3b7b62c8c2ee47279f8b99a85667f831159fc8c2871a5ed5f8a9ef539cd5454ebe2da8d1ba9b4346193682b168e28ec30ab609bb539a826c8a862b1cdb9ca0f075f0ab63826ca22ad06c7c184ce8e4747938868b4e0e3b390b2aee8b230c3a3decc19a32cb838a86292622e4699a3c9c28e93a4f2618a6096941c9f07519fd2448d155d8c3d4c636f2aab75151162658723a38b0e648eb32a91768ed242a4cac86cb392aa2aa9b498aaa6e8f7b04941986a9d44a9cd67f3d))))
(br 173
(br 77
(br 154
(k 7 11 0x3346aaec0a9a8c145cb36c65a68e33454a1c4895106dc8da553059cb14a89510c5439ee58da552036aa50e29aa982b14f79cd54a897b668058d8d55629fea37b54cf4376a29c9ca13eb9a4cbcd4c3358ad3938bdce5692a266939b9a4c37b1ac315120b396288166b4f2a55569296246cea3848b362e932d2c3b188bb145cd17629ee8b49)
(k 8 13 0x4154d1ca1278354e8f452a64567e1277322a82d4cd3a2d5419b5f628cd8a8c1b4cbfaaa556beb8a4e7e2a67bd5458da68f491a218717a88a3ac451d0f336ea556a2c5a484371a41d542d6ab472a28b869d75a30f9ecbcb98b9ded5213a62b4c59da74b1423353f62dcda216ad320a43d4c4f58a4f50ea907f61b94628b59e98313d8ab4cd67bb46aa34c66b9434d4b9e9eeaa8f741459497e272a4150f3d19582b358aa913a7b8d63dc6bb3aaa05b4d27a9962b469207b439a6b9334bd87569b44a88b569820cb53cb442a4b53d906cda3a9c2a586f713fc1ada292b5698a9245aabb0992e58621da60a13a90ed31c750a0c979959f97ee63dc2ce892cea1aca1ed214e3be0c14f3f14e77c1a4c4399b5319a2a50ed3af8b516aa10bb1adaa1b45b9ec8949a443d9a6418d32f86d1fcb54399aa982b161b39))
(k 8 12 0xb6aa28b54ca8963418cd16ed149ce533172688912c44fae59a16726653147b1a0caa9f60cd44352226a8710f0d54820d23aaaa45588e4f54299907356097720b3527e2a55110eafa987b1fe5a4915150f539aa0c54ccd2362aec0691e58335438b4d54578bb4e49ca6b5543cfc669760c549a0d5e59d5519a4f89ab05065db150f495488327c554ea5f1269caaa24d06af688a2ae53920c43a7c438752941d49149a5e72c52b221f669aaee1ad3))
(br 158
(k 7 12 0x1b6b54cc6ea9a534970f153376428686a92654ce6b74d5a2454d518ba328a8790f48490de6a66312a868a9dbcd5689ccb1afa5b8a962a4d3624d450b9dde73336d843c8589043aa642b943c54d1c5ceee5de9627ea918ad14dce5a6750699837753515a991518a69dde6618b6b09bb5aee934cc62ed655418d0f73bbb4e7e9f)
(k 8 12 0x62a4cbeb4c689515a58a116c54d9a62c669d45475ccd41b6b927ea9a8a2a1629b152930d13595ed3a3cbc5497254db61c4a569854a76a27b8db39497b462b3933eb1a5e1ad519986eb34d13066a454631156688aa458a931cb336d897b14b6ab3791354e44d6c6acde6a6632a24fa5e4d6c62ac90a449aa7ea6730f708d57d6a6b689152729f9ad9a4bd8a934d85492c6d8a3aa33f54a4426e729aa669f69d248e88ecd4a58b5348a6d2cff39a89ee54d6327257e7e488c54bca295248cd7264e569b18a5a9a6e8f0d))))))))
(br 145
(br 105
(br 101
(k 8 13 0x4dd0d4fc87af36321a4fec69309fdfd265f1528a89d19b474f8c5408689726b16aa30b962b351a13d306424f172689266b09d9ea2a4f58acd28dc42aaa99fa1a22a9998b2f21a2e6bb3d528b1cf53e0c5a5a7a6b28c27d3f9b8c59c8a92e67acdb88d14342cda25fc19d487933c593d58495d2ec62570f2678b12b8792e2c349a3d8f2e22a13ea962b354b93d344acaecf4ba23cb5344f227c9322d9a2a4aab44bea1eb315243d6616487acda36d04fcf5379f87522a596885cacc454b2d1b6ddc6e242c545490a2a2450f999470b20d6c548e2d1e3353f4909f66933456433793a64c5853cbd3f9588b23a4599a99a06421764858ab98684ecfc5e60e8eccc528675ac55a287)
(br 149
(br 138
(k 6 9 0x5653f242669599c971625599e8b1dfd598f8c4932acdc41038d53ce65e5a49098729d9b71a3d4cc98adda73e64cade7c539a22dc683bb1457b44b21a2db07d4ccf50b37)
(k 8 12 0x2e4d510e85ada3f410cda988758eb74917f2b2c097f54dc6a617f5cb165c6a75db1cf45398d1726f52d9e14e4c99eb59e8aeaeb8ba38ac8b59ed8e3e29c5671aa5b3c5745ad6717472ba2d6b22d6831f0b92a45cdc4576ff595acf76652c619833d292a58cd3067acf1ab472fe0b73b92f755cc7ef73f0ac96da5d5d8a36cabb14bc98b4bad8ade8d4b9e85356b638f9573336313dccabc59845a45a7b1b3daa56c5a8a75661f3da9819f5962e3465c3159b7bc6d6cbd82cdef1b3d9bce44bed614f2fab8aadaf1a55cde3550da5955b889bd5c526f64fed78d0c1b5aae6f316599ab4b678d54dc6366e1595eed3372bb53dca64172c515ea5a9ea69bdc45984595f8b6aa6ecfa387f06f0a95cd2eca1727f5d861ecb4b53e54608a95c8b92a737628c3a7ea3d2d4f710ce284c16ab3e7b21))
(br 131
(k 8 12 0x2a6b3159a0b4424a87d256618bb0aa74b3070f68ccc5144f69753599375148b2b247ca9b159b5b2a74b688b91719b9530b9275777badb144693a628a73159a2642e576a95acf42f986a5c7db73927255c398fe9960cabdc66e55d4b679493171d4e45659fc58af33cbbbdcde8e2ab7b31616765576f747053b6ee3530af8e82e4bf9f23b8b09759abefe2be8e51c2ccb8d4ceaa70b95997126476bbbbd2e7a2a74b15da5d1c1d8b959aee6721)
(br 143
(k 8 14 0xa717253a8c45b345dac639ae2a6816bb3aecf41829d3554e6c572362b9d9d2c4f49eddd635cdee7eb313d3a89ec3f1227f950b959e0ca2a7e97947711821ad6e59a2ef60ee1d4d77b117630756697eb623b8b0b49d5b39fd8e96d10cd52d225ec5ad2e3a61d455dc34e50bb99847ccd5213f50adcae8752faf6266a6b31324dc2656753a2e7ce612f162733715d2848b2f86b53cfc53a6e29cbe15d5485f5ccfee263050aecee4fd4e27f5527f7125824573452bb392e2a927e4fee24ff06a72f9d44e433ae5663149cae6da99bb8a9272a107750d345c9ca5da6586db)
(k 8 13 0xbb0bb43e24284459ac87a737154cea21c5b4fb44576aa62949998b19d65edb4344f56d4c95751c5dcf77b6244bc15d2e3b6d8794bd1623b1825cae9ecea67cbc4f61e1d4cf97e7c4350f3dceb772f9492966dce429e7a54e73471539ccbd5e51457497d4d3267947a6d544ea1aa688118ab907618b7d0ecfa9d4c862a44b967d264eb30935a84cd556e33cbb5c90d3947b8d628ed6436b67b09160a2cdb0dba697b0ea67eec760a25cb6eb6144cf3046dae4d6bb5082a642931ee3dcf66da7c7b89f6d851618288eaa135aed8a30c42b14908ea72860c54f72c833e42c314a54b15177b09f1868bc597b22c93c34e535dac0d7335c98adb4786b242bb56c1471245502db08aa05b60d76b21b5b0d64e502db3a85dcd6db5d8b41b7774f831933775d90c6da662046b08b1adb7b39fa154f37)))))
(br 147
(br 101
(br 138
(k 7 11 0x2c70e33e7e33583491214c8a2aa6d128abcad321a7899dcd632c7bb2661628b2ce8f8b5144ccaa5c68f53a4a3c9f9456888bd4ca0a7eb4a66aa64ca3b34336ee3355d58d14c885f966dd1173cac433c6299bad86929d0db2c3214c8a9b6ca0aeb21b48c5274689b62aad1c992427d32cd1262c59e5da2e9337)
(br 153
(k 7 13 0x26459999c5d35535d28f2129a54ccf90cdc9c8ae8b1b4c3c54d333909799e8bd7467a2f45878b9c3e73994e8c5d1c3159b390994e88f165b0dcc3b8bed14246fa9dcbd6e2f0fba939117ba97233d17a2c3d826448799b7533c5cd36c749)
(k 8 12 0x870cda4a429b832d261a9926e65cb990e9226edbbb921516c26ac586425dd3e97710a5e7caa1634f35d34a2aaa21f4b2e73fa4c5cb1843d6647d269658d751669fcbee65d5219b8327754fcfc30516d111d45c869ecf0b94893a688b5868a5d562e0b35cd24aa9555cc5d0d5d8244879228bbad24a48cd36ea739010387bea64cfa4a1a0d659452eeb7d40d262f4562d6c9fa4212321b093f2bb7116227572cfa28bf15d5b4ba3aac571a99713442c2c52c53227c8b67c869e5d59358c90975487822c4cd4858a43c66e346289167c8717611411bac6a46eab6ae353a489924448752b925e6682c845a46c29990b14b6b3e1b47)))
(br 89
(br 167
(k 7 10 0x87a9ab10ea4989935d2c5886331696cf060ebab9aed0fa2d6c8ea7e3768230690dfe8a2c2a9cbc376a6b0cfef2b48c1a64cf2ed5ba4c5436ea6548db5ca922d35d0eb7d8e94b54c2eeea5f696a6d261f332e6485122438905f87860c8543bb5d858d24a2dceb747)
(k 8 13 0x28a52c90a8abbb0d1c7b9025a42e34bb4a668f5513f8a94b7b8487168b09586aee8f490132bf5db168a5168e0cf39cbc182998a9ec484ea51d32679153ded65a4ddc5a2cba93f1331532ab8d1e427baeeaa28e6f2c6a3a3c4868ebf0c54c8315ee990832fb3d177b0b11eec513abf4c8b1162476785f5f41bd822757e9909523b3f76bba4dcc0db5ddfca5d1e8a10da6d1c5d858b3d722fba9604aea1b694cd14a294da9ce6aa2ea9d4345cd3422c2967dbe88bc6a058a1626b162c18932c5535d5d82fd8ca5aea18b75cbc3e671716e434609a29d54817d3ad113abf468a3ac232365a2a7443e8a17e9db989116a9d40df54d14524c358a990dd489173547213a471263dd061aca2d55165f62b3e935b))
(k 8 13 0xb119eb5c55330cd909a24842c516d18a8d11628f67850ad499ae4a3045b16b6b71ee5c94608badb156e836d95b5c44547b88f46086d17067505cb6d0dcfd36b6550a16d8a12897d2dcc622462943392b6b93a9ac5084854295608514eadb21b735c8509ac455167bdcd8a835dcdc22caad6e2a2a47f132a79ac1f522515394589120d3b5b23b3316a4de3a0929d1756ac8bada66ab156d856efa9d17f36d21beae40a960df448a2d3ac528e2748aa8fa31d95d15347418a3aa4e5b982674e6262f451175484ed15b6b922ed5add54508d5459523373319ba2d6db74f1322742e5b672e754256d8915b6d9aeaa2a41edb79f153731424c9ad8b37090a2d32133455488b06ad75210ef462e5077f0995a94226552336993551773a3c3576bf)))
(br 98
(br 97
(br 76
(br 189
(k 7 13 0xb30bf4dc35cae7e4f54956cbf273074ac48656334a99ccdd16117072fc17e2aa288d9cacd3a5926e36c50a2c235168783aec36d459b8859582ee6edb10d3da560b65f9baa4aa51c2f9ad5b0be0bf4759afd2b0a99c8db8a99b1264337458549b7370b22a50b2b25e2ab7d12f24a2e8ab34ea0c17dad97d3a2a40b34954a0e6ee5)
(k 8 13 0x95c5c35acc958a9658aa10a54c7490cae7e10b4122a65235165a44f5674514959c544391646ce53a5916e669524acdb428db2e4474a232aa4aa2724943d330b3358b3659b7451b67f4e89d1961fd610ad0436d2f1973da299459a3516831b65cc8b0fe83958909b65f83aec20e6ee50596695236c32aa4484bb6d953752a8515665ba1486aa44de72cd0b74299a195528310a54aed160d6b311abb06554859a34625050283139328b32e35906216715ccc5d1a594e89d28a20d3b1f1533772db4334a92c9762a4db0db5d832aa4db41dd4aa12f52e92b305145b49598a0a725268ab3408611446554a0cbb169195520831ce926b599156d9653a274283532f9071f1b63bcddcb97))
(k 8 12 0x52cdc8b966059a4c54a4c85170f394515b6868bb083a284ad03178a895db49fcde4259ac9595a45662f1510d4192b45cacdc66f21449370669173767c84b690edb9ca8427462092a121eb508b9ad666da768a9c895a844ad2e4dd2bbdcfe42b928a9e9218e93d2cb456690f394bb1724516928c7421e7297cd2395037d0bf1453a39503710bf4ea1a2e49fc34a240e550e28a4e487633941ec3f1441f8a2659ba1a21d737b0a134db69a5d4e50b99ec84aa87720d7687d162ea9))
(br 101
(br 203
(k 7 11 0x266cd43c6da2f7725690d3c456fa66a1c1b69913258aa68a36d728697ca299a95a1a6d9371159bcad0d36c87631322c6a3a669221e2e2e2a4964bbac25146de64b233692998a8cd9c84ccf52f19aa94ac4cd4b2fc5e1e9d027ccacd2ce924de56167494ac8786366c8490843e92cd09966c85521637d5988e9e14d54d24b1cac27d9b1729254d479ea9f2125939058a7d9b2124299c5d0ec1)
(br 196
(k 7 11 0x99aa42ed52153910b19ead6ca16ab92e8912a6fa4acdb1b77133ec6550fa66834a9ca528e4869e294b12fa3c908879ca052219b392434f145437068b97d528b1b6669172933325739a5813d46c5e1f451b7395c8db0ca408a2cd54a7421e630c6a9a48526c7154e65628a43e6615b4fb34977728a99a1e2e2a73d04790224563833188b67d3ca2a1e42c1)
(br 210
(k 8 13 0x4f68abaa2c2a6922462e86a742a62e267174e94754d838b0c12669d8ba1a5cc5167b7f2e7379f899c5c965544ba8f3d13a4f55554e7f7313a45c1cbf7712b436e62645c91552e9286cf4ba588a4aa443e7a8acac17d330d6688ab06631334f55275083248ea4cc97a5c4627f7341cbe996dd8c5a4ea1d42cefa242c12c516cf10620d820d67720ccd4e8cd13fa29d427a2c4622a6d88b90d64b0933a9865a2aa4be99158db4ac335820be9945c87664f52b1492ed6ab493da2cfc4fd3e59c5413ecd9f8a2c3c54902cd60846a442c51e232a6a297d172131d3c435324cd7d172cd4e91719b2160886a644ec54a9ce516524484cd2d5330d22e4f94f05d8fcb3734882cdc427f1749435329d1223689f3589f4bae44ad7728a90d3eca99a067e87)
(k 7 11 0x5cb34668976da66a906daa84c994a4d56c65515251d1e868a930aac9528f149489520fa788154c4c9621955345434be19a9914a4e5029143a2c9e952958c5d2ccd8b854d244f4cd87c5e6622f490b25548da4a662a26f494ae729d2920cd43a042ea6642153494ac47973211e92b48515139a0aab6f29290aa4cac1))))
(br 93
(br 196
(k 7 12 0xd2a905fa2e7a99b544e8db48adc41cb390a4c11721116db48a344f49bc756a484db2e51a2433722a90cf4a3711ca4e6561127335642868e51826ac850dca9452433d1423949146ce6e27513da988b48a1a0691e8a2a94e86dce572870e5ad95b9e8c128a87a766627ac122a9d9b91f1266d95454afc484bf1facc2766e6b258f7b18d54ad0722aa2a423597f37578a489a43d069d2e50f17)
(br 182
(k 8 14 0x14f2664e65636c435524ea1eb60a16dd6cbf1f0ee56c9ccac8f0726621c76adafc485720ec90ae5122e4ee24410b592fe82992facc4e4c1a090d509454e49c84c942dbada0e5f07a2768217275509dc998a168c76adaff3e55095a758209dbba9f4110f4ea353253c3a9328bcdd4241c0cd3a39ecc2e4ea52daaaf1a7226434fe5886acc6d8912b29959d3c5a53948886a7533072b68acac43446dc5174e917172754f8566ef172d223672755094f17c734ccdf3e6b142284beb1969a78509cc7e4dca4d3c46d349e91b7131827e42b91ee4ce4369037b6ec6484e539ce4ea36c267494ea1b4f1410d25fa353a242c129286a769e0b32dd3adbb18dcaa93948682435425f1ee0a16097442a364213a3b13b596d9cd3214f53434958e52f91529345be86d2451687a7407aa960ae50f7312b9e8a9acd0d5f9ef47)
(br 189
(k 8 13 0xd19731f1215cac72b10e47cbe5f8bbc1c86c7c4647d675b05ad1456e8bb3438bf57886d14594bf9bd26ee4e46d95b8f97c21e3e2971f272aacdf4629a23ad887959dc869334df4624eb6bfcf95456f6613f375795b0aca750e57cac5144cd26ef37da8a5cac36d0d83d6cad95b428b2921aa98c36eb6486aa23bbcdf3e6b1aa9ba7a4861a26f1d4f50d1639b98f0626f3d13a868549267a511264f91a63b89371ef6313aa28e59b84dd17218697c35860e7e42734c9451ca3994557cdd0da6d1c2b68b9b85fcdf722a6b4cdd0a3dc45b6e3e1732109d5a93f8edc40beb39091f6da64dc9334dd0a2fc99b6e3f9f3993f28abf41c9e84fefa9d27f0dca88fd068bb317e4ce0e2fca997e3f9f4389facd1f3dc264be8385f59b6ec773)
(br 203
(k 8 12 0xa7c7c3b16695d244ac879c93d90ae44acdb8397e17d675b25616b45272a2ecd0e21f4104ed26eb3321b45bb9454569e21c2e3a38f97cd1850b6e6e4e6567710e08f46394dbadaff3e5520e2742760f452ae73d984c92349166c10b336e9286a769e22f2b256516b7b3141ada6f7721a455454e9834fda8b90b727ce6a11721832b39a6427d322f8993990e9dcf9ac7b82a9ec836d9530f6db2cc3566313359a653b771ee107376dd8cbe4854555c9b95732aa6cdf562aeb3b584f53e6b2ce579f21a7b9372cd076dd8ce62e50d17c4ee4ca2a677d43dcc869212a4a9acd8210d35cf459afd3b47)
(k 8 14 0x27ba316695d2447e7230642b9149be945868a929286a6e998e89b9dc2fafc1de6e8fa0ed18ec454ef2bcf954538af2b36b55e565bc4fabc66f3f779b89f913690c643d246aa7a5253ac118236d3da287590ae48a851609334f455336b8cfe8a99a79ac4749d9f98d2de6e26f9b14e2569dcf9cc9b9372fddc8aa8a306434f23a525454349bc74a2242b946dc4c647454cf4ea43427d8221e5154a748f82fcfcc64fe66b9438a4a74327378e85390f599b74932687aa4e54e9454861a51054afc3daccbe53c27566b913f3735ad420d6e27a9d484e5ac94f116875fa35337326e173219e89bc753d12143526166b94698f06484634a29d436e22427311a24cf452460c866f1d17e4f69217d5272a7490c353347)))))
(br 109
(br 79
(k 8 14 0x53c7f21b5b0e60deee7516353ce64394f5bf1e0fe53f360ff73d99cca78fab7a1ea60dc83a1eee5d2663968b7d27a06f779084dc6f779c9332e64b845dccd3630fe1075b1feda4def6370d67b899dcc0b522b349dac9acd23f9cd322729fcad0727e2a4fa99a9d0f950a19ca7e4e453c749fdf4d22e51a22b3722b3f22a90cf42e56e485428d474a21947d22a9ca749f818cf62a4f68b7d0cd4e8cd548fb650730b5359a4184e6270cd2d4d639ac87325c43861399aca28d4c89fa7b211ee4de7b4519a21c0dd076354ce4eb7111242873172a93a83753c66876156b2734c8b92a50e4fd074def64cc47a6f15172998e59bd172f4d)
(k 8 12 0x27448a736309f886730e68b4ca0c1ccaa1aa50932554189bd5d4f35cac4e4e64e4a7828dcca2a04e69941872a72a10e53f839dcc48a0506992fc7c5487d43522264a94f51514247553394589ea6422e3aa91069c87d2e68d48dee7e1498ac7443ce53abf2929ea3a47c3994547523492e43e5cc39c7c4cee61ce3e1fbd88fa448f13226446d252345728491037115bb18971717325ec62e56d5ec6e39a64318e524532b74eacc242a94588722b632729d9589953c4ea1c335524c8979f96c4e89d9f82750f3f95e4c40a9e8b0994f68a266721a44e86e998ad8d062929929a6d17d4c9f50d0b131d8c4ca668f84098e969d09c9b45f3190e8b0830d65f4c90e5b85cb348d23e9d31cfd2214339032aa6728b28a669398e9379ecfceaa7))
(br 189
(k 8 12 0x23f2f2c4515ee7b23e3ba5e23d628b23e47c3d946e22667747c3585fd258272d6d321ee7bb18dcad95b4f6e20d64cd034b25e5c4cf87d6c878e53a8cf45d1f161d45896d56e5e8b22a47e732bb192c2e4c1274f6242b913948572c110f97a765656539099a399f4904cc7cba3597e83459cc86afa458bf83a8fd7f5b2432b4183a9746b5cabc4fd0228a7b22e8e0b1dc65e9d33e51d9f28f634c8b1a0d9e8bb984e9ee7b16d244834ca2e3e1ec273774c9ac2ef539ca2c31b4954e72af0994eb96b65f)
(br 182
(k 7 14 0x10f51c8ad8c2671f5ccca394af468be13da4a2f45be8a28f714e2490dccea0bf3333eab9cd0753cd6293454e48aa425268a516722b0d6539ee4745dac9c92f3dec69993922f33358a9b04f72d90f27b152d245e7b454e5175b1aa5c93913936a9e99c850253c5f1eeaf0992fa2c3187bdc4ea8b92d2e434b8d4e8e13a4b2bc8ba1b5b28a2bcc190d3cd74b0978a758d4e2a21e3a99ed59c83aabe432b)
(br 196
(k 7 10 0x2bca7d24b196e87cac4e96e4090f4683eade5617c90adc1ad3b0f28dc453cb0cf642242d595a1a2c3214f454c372a2731d28a9ccf6e27529e1ca5bad8d148427492a7d26960eaaf9583d11265091328ac41852922831e8cbb345b3c9e90f9981aeef3d2c733a28b128b3d8aa4317)
(k 8 12 0xe77319e4d02669273b985168e9924235b3e9e8319ea70e6a78a733d174588105fb99ee53a2c39a0e4553fa79ac8e5ccbea04a494f5c9ac8f99e5fd064f5612c6928b15dac4f68e1533d27ab98382a53953973638f85d2c44b22c47642812aa173218e949879ae9f4b1495397243c6b9e939273b52969cd265e52453c54abe96a723a9eae6432b12f306e6275024cc72a66cfaae7341d4f359154e53328e7bd8c4e4be09627b0f394bf49999ac53e7a7b96eb6087a3b2160d3c5251753cd67297c4e9492789da388ba75024b92e9658d394848bb549c93d90ae49c86b87a765797))))))))
(br 91
(br 189
(k 8 12 0x17618635aee42142bb9ccf4375861ccc3609a315090a5582264c13462a8312a4c835a65621424acde2a0ee953741ce6ec112ad55dcac39873355760d3d16a69fa0c9c8839f9cc2867e4e4673df3e51539107534dc205073fbb97db71f0e60e71f12268c55b64e5153dc58d341ba8b339069961afc6ea8e0cf750db395167e264d5272c1878a6b073f2b70f0eac1a9b47589474ac0c36ea650225661b053b5b8a858d249d7b83d8c61cb454e4db4c93f27ed52fddc60c4e4816ddfc22adb40e9e7ecf9cc58953345160d1354ae31e0ca29a3713dd8e3eb3)
(br 196
(k 8 13 0x2ccbb16623ecd345b64dd761a2db2eca222adb4089baec5b952564dd764acf71b71f408b336c95aed636529e879398fb5411560cad66455b62ccbb1762cc3293d5ab6cbb0ae545262a9ec74d21eed127aca8539394ed4d45b2b042fd1fa5859ce6b645656c31ee8a88b2751f3dd1546b6c2d54226e46ad5b627a7327582bb28dc49085858baea1b5b2434b1216acad66143210a990b55764f447ede9bce4155add7673771a32f6d857a2c9589bc8490cadaabb2c6a7921a5853c5f68d750dad8c121e90b5656b31219e8a92e68a47d379cb6f06394cd0f768890d3c959cd82b30a76691568b6c274286433760aeee275)
(br 182
(k 8 13 0xa78be1726ab0656b3137959aabb23ea79159bb6c4545ccf50a2e53a2cc47d52db3284eacdba2566dc55037105f4ad665d8f7455623447bacc7bb0cbb0f761976a5116598f7619768d1f8729942158369374a117268a34519153dd865da948aac45b4d17e56c47e1e8acac27b1da591595890cac474f0d12d88ad8e56a597c356567359841921539cc9d13995b55765148aa247baa4b92569b8a11cd778fce5b6750d6a59160f72d8f71ee5fa5a5645b4416eb69585c96d2b1b833cace6c1598395665b040a4d660c149accd74b072c7d2a5f820ea6c1395668b1620d70f8f89ba0c50966678acad862428fae41b62ad121a2e4a78fb35b60a750b057699)
(k 8 11 0x4bcac95aec25e2adb2566d8a720d7626f15a68a588ab0656b3182bb3a92b36c2569d6092129daabb11d3cb18f7354b622b63958e5072a650a3dd52d1a58f7145409639bc55b6355765f1aa29f21608539cac15d9211a3156d9cc8a8775d91522a72eb472a35b647c90aec20d429bc56562eca5a565d9a4549728d2a6598b92c5b6456562d166305424dd0d5497251a68454f75996c2c440a4d6618230526b335d2c41aec72b6c8f8bb9088fae61e0e630507532c7378acad32c3))))
(br 84
(br 196
(br 139
(k 6 10 0x58d5b051962bbb1c7c8f88fa8cdb23ebbb1cde8a23c2f97d56d7687ace933317615eb399805f58ddeb6b32b6aa89dc5b2e1f3d)
(br 67
(k 6 11 0x2e4cd1335c8a747d9a2e49ccf447e3b335fb6c6daa6ada665f872b6e3e47e562fcf709d5cc7ee243c50cccf7cab0c43d3d5c89c95d4e656b98fa1abb)
(k 8 13 0x15d474cd0aac7e3a66894a48f78ea2451d1f9c9ee9d03351a4950860accbb908c13361f3d072983a924a1e32d9a08d437524943c4350f598b35d99623b18b10bb45cf53324295c3e9e2667bb6c2aba924916bb578a7abd5547cbb32c7b89d87accbe4f44f63a4f859aec23e7acb499447ba3e8121e21ea7b45b14e92143e7a8db898c2ef4617ebbbd88fce5451e5b62ab391b74528a3342e566db9c88ec64ac2cd966dccc2ccbb458a2acd8321a78b92fc86b2c86aec6a94553c9ca8b632b9394f495a74e5d3accbe4341ed425fb6c60886a4da21773d4e5336aacd5e142b909d2e577473dc515919cc7c5199a47ca19c8c190cf6e24cd55176306672109db6aba59aab39068a76ba998db1476aacd559c8a1434c8942d590cf72a75)))
(br 189
(k 8 12 0x8341cc5902af020e725111f41ae53a58afc689065f8b936ec623cbf258d143a8c7b9333dd061433943cb195843c3d332c60e116cd2c429b37aabdd7ec3306a6852e73452730f2b64990f0be75c1a9ab19e94d13aa6d24db060d261f5b0f707998588b14eb44608bed385fc19392c33fb8ddc5c4996095b173835c5a3638f802fb0d337da4a75eeb3272a38e530542149abcdc14a832aa875f84b58d6650b053a1dc2e6879fafe1a0eb2147c2be0e2bc2c97c578bf833aacdaa56c2fd1a45e66a6cf429b3799f0441a562349d0f73d5fd541d41873f2bf533d90c3413d4a8afc19d5aa20e7b6dacc2739fb9939ae89e883aaa1cbf1739fb6ee2107458bc7d72bb)
(k 8 12 0x47d2f06dcc8c36059a2b75345c1948d59d268a171c8e6456517cc8b30d595c7f727915923f994ba86bb3d0b3a5917a98a71328bace93211aa26f5595a8e12be0a8409d68a368a6aace7a03ae7d43712b236ee230eb1cf4cf9d69a6acae3f3911f9c8a155437a3f399bbdc2054f5cdb611725cdc8784fd8d0f4cd3d9609f4c91725b2f1603aae57636f834f121caa9a8bcdd422a72f45c45e1e2357d43c5da5ea297ee7491496a917a28992ef3d60c1c8792160cea28a9d2fac14c861d4e9b4f59867c32972c3a6d4c516c672c5e3f33)))
(k 8 15 0x4559f1966314e65a2c1732b61996670cb97a7a1b6b99cd648a8db9cafc2e5860dab95d88fce5155f93743c9bc8497a7b152de4ae6f39aca6409d2fb45262d345257396a9393950d5f8cd0e5518958f25f59b445f88a93790d64b211540a75373c872cdd12b11b619adb9ca42b9318cb22c4cd72db12b6589cae5b75921a6dafd0e1cab3146cd09d2c906cb172bb1a2a4a1abf4ce0c4ad39485ba0bf47a649ea7245532a1668a31ca9cacda20db23e9bd64bf4ece5215cdc4664915c8b9172919ca2a0b36188b0e6bb5fac459b45ca11ecb30c9c872ac6b211eb133b6d9b4d1428a97245656163a49695259b159b865a74cd292b7895a659b150bba9c867a48406dcca7573451ab8d13a2741729dc5d25970f0cda48cd2ecdba2d8ca2b966717))))))
(br 149
(br 135
(br 85
(br 106
(k 8 11 0x272d313a1ad7751083b182c6ba9d5984e972b369b3c83841ea3673366a2a241ebb5334cae95d4eace8253cd32b6a5a42b39cc7c08354d471625ec61a7633162e6c7a1678b334c54883a99a6870b320f3363ad9211a60c1c4d4c54b4f668715f69e7c5396614eb32a5a78b83cf4b4969939a65b53d1a7696089aa4b695644aae59a1253c973350359c53a95a88c111ab931c1ad822e4f2b324e1669d46b46720a1aecf45d8832cd3b392da1678dbe87a154bb46841a84b34ed455333)
(br 92
(k 8 12 0xd319a2cf32cf09f254b367826d2a5da6861aed1b51282ba83ae66722a4344fe565a65dae8a15e4b3a694d1a65dce415359699875146847b44cf2c6b166ccc27d9a2ccadb44b1982688d359d654e2a50734c54b057630c4f964b30b38b8b309b3c8ff67ace64699378b67cf4619a629b53288d12c4418e269b3cce0d39ed8c283752ea8db687f2829ed4da613646acc95a8c1c4699b5b0b5cc899d452b4dac827a79a6b0c30506bb13d838b6ac699abb3da993d05f34ea28dbea25531f)
(br 102
(k 8 12 0x2841fd53070c169d6c61ac4536b220e9f3ea9c609073047b2c6950a1288add7cd3acb454e13dbead29706b419963454e67ca950b04a98b6d4ecf074eccc2c683107995084ca6c95be834d3226543410d7494cc698994dcf716cf0bca644ad667a2b33d12a2c5a349c585396211abe9f48fda954c3139ad94999a06a65d426d8699a758f1514b5667a12acfa0833d329520ed114b2f9634baa6fa13a951353eab2d1182a9a994d0aca7673151424db3d8f1f)
(br 96
(k 8 12 0x316cf0a9564f243cccc588705fa5c86a71f149678b4cd4bad26668a9f415279ac86d4d4a914e871ae9629c54acd634d062cfed1999660d73320c1a254cccbe41a843f95969a9d0e2a37d2fa2c9424f4565e152b358a74548a9d3899d9c1fca9998a769a1c59b0c665592a875174b14b854acd8763be8acb44ace256310e0c6a907e2ab4cbf9f05f698a959b0ea614e0b3afb4cd629d33152b314ed3c492c29da68730f173d)
(k 8 13 0x4555d1a64d98fa718f2505dbc8c740ce42cd8e33d5b2675da5d242a2514a8d33e8954ea24998956586b32d8e1492252b5161ac430d2a1a69d33d66990b312ac334d1230d6247d76a9292152b354eba5649d9c869ad4b196ab102891a6b3c893d6d07ae8ff41e7206b2cdff3907f2a73269d76d29d998b5034eba799097d5755214eb34eda55b8f859c84b502b27959a6c9a9377d1378baea729d678a9cccb6ce42bf5d58a4349047d7ca4f1cce2c7712f223e935f2f37d0b3d6d8bc4abf533e89b8bcf62ad1)))))
(br 97
(br 92
(k 8 12 0x1a654d7421f663fce46793ac129a6c4a2273072db4dac883a1c62d35531f19eac95d8b8b745caed652a13ac516e629444e5365bd64aec5d6629459d0f070799cd35533d0dd67a2e14abb2c44d820d427126dbacf0830ba43a6d9e0469ac87b8945ba9d6386b18a58d342758b1709d4db3d6608d1fe9a67850a3f4d5dad42e87f9eb041a75f4bed0a6d9e83a752a27a9545c2ec59ee2c523426cd29d83a1c07b3d03d9ea548744852d539ec7d7662d355351)
(k 8 13 0x22c5b96a62acc16e814a8b759b041f5ba264c159949059a8d652ab12a24f55d5460e29735526d2a905f5898a05f58d452a2c4c5598b116a58a545898ab3478a8a54a9166991824a8c51698fe7c54d45178310e5992a23f6954dc4628ddb68c1a8c5d3a22a6291545e0c21d6222a83a1c7625ccc319592a50e5b5331f40d4c5355218a9d18c6098b4da88b118b4d9e87f20c2c4beb31594ca9b4f99bfc4d96e6689a9a48b89b6785ed4f2ca353b590874e89b036d65379967ce45b8bb33d36896e8a6aeccd5486b12a8f335620d62c69ab709d8faa582c7))
(br 105
(br 169
(k 8 12 0x5253954426d4e29e931518d14ecdc782da9ecf3323e41e66159d9ce466d262a1152ab0448566b90669a2a78aa3e7323e5262a81dca6497915668b28a78ab34335b58ad65279c98b30ecf9639793cbf95b107c3a9f66cd11541d4e30f155d9675fcaee7eb6879edc40cd1528762a6eb61dc21d828f2ce664549edb4548813e8a9b6a1c314b64f4a4c54e79f025cf50b8b25e5767b6311541d8a9b538549ab215dd7c19f43aa67a11a4388747a9c314a747a7d9b4d)
(k 8 12 0x19b49031a667a7d0812938d608b5132b368d6421d8a21d8227ac166aa458f4e136b312f362a6d6266ad933410aa41c973d19e59d0e1828733c662a6d613d9856e831f544157673dbf93d067d7e7b7f08757e8257e7bb30a8ece676bc584c99c275675908f3150ea915259e6caf89eaa6c6cd86091f599d48715959b3f664b066b155110f3354daf32b904eb3c54a1eb225f519a8182a7318cf31b592d25aeb76dd9a1cae99b279c829d725d8db5d0b397a74cda08872e43050743aa4b183053e59b3f664b16333c29d0f5f6098e7ad5))
(br 89
(br 169
(k 8 13 0x45437b144bd8b5b182c38629cd16a747c46a4ac3aec354f2909154cc7545cfa31b5122e8b0ea2ee2e7946890aec8a92260ac5bb892b68f9875d915314af862a2ea229ec521d6c2c4c515ccc4da664d69f1f0c5152d5188a1314d5458952c53a27d82bbcf91530418a8dadcbc29e758f8d55dc84398c62ed3314f3bd6ebe1525f1cc9b8bac7123f13a22e8d5885ab44c511553a66c1086314c68ba344cd82a8a2a9dbe8c50a73ca426d1598aa76da0f29d11a5ba9c52582b16ea042edba2ed361764eae5522556e58847d365d09d4c9e44cabeb1688bb1a26310a4eadc0bb41a665f4eaa5ab5d)
(br 127
(k 7 9 0x242892a4ac9835898b5b16397959485766cd83366afb067558d442beb99ad3a345593554e5cd63a685c5535d0662dc3caa7073906f2c552162a9628a96ad46b73d1a21eeb62b68d265521513daa44e91b754a97356ca6ab75f9e8182771d6be4b075a8e0d6333)
(br 106
(k 7 13 0x33cb49a2067cce976993834ac56e5e44696ea1a885b9d4cf69c15b2fe7d4f4698a93b46729d19e6291618a46ae6a22bf273cc8417d7660e664e452e6727318b1cf427a75b8c7d6e2e58ac10799caba176794693909997d43514e82e512aed8e7aa9)
(br 99
(k 8 11 0xea6b1761f83a9e5521e495197a5847af9ae2e8d0ac953832c63fa68672a4eab122e2758a2c7174db3c2675f1f8b73a99e45458d34275a25cb3eb21634d0b1c485d9e572755482ecf21ac794687358d7cc187b24f83cb88f26ebf4b07913b5167a67638be6429e6b4cf0614b8bccc2758a0b9ac9dd36cf259153062362f331522a2b946aec344b94db3cf78b2660eb1f05f4db3c661536758c3c96359c659bb9d349833329e2bf4f99e6c05f3ca6d9fb32592753ca786c2de9e53d4b938cf07a7)
(k 7 10 0x234a5b3c52e2e3191a12b1729249d62632929b67b741f8ba264d6c509b3cad226ca9ae84dcf62ad10d213d564d26b5b85d24e6b4c854e0c1533325d7d62c11ba18a6718ac1ba89d2a6ba9085d9628d3049ea5e58b144893a4db3ea226c9e9214f496c5132275965b8cf4dd64ae85893a8d27a58b16a31712a234f2a9cc8314e65747319e9b3d867d74973d306c28b76084eab29b67d4716b9)))))
(br 93
(br 169
(k 7 10 0xa10e69b1172a69ab915950b7445c54a1e7a90b14254a612a5455287418a7b49512735b18b695289cccd5547dbad50a64f46303eb54c6870d53fcc7730c64a8ff21d3e5553849d3e0f3896a94c21e7a1553a633b82e66d54a1c5646292a54d450e9d11facb1624389a7b5506c1)
(k 8 13 0xd7515652111590ce4315722a5aa29b877f862b66c5a1cffafcf445431d0f39ac8c717349909951ed83152ff0d531d5c1aa47c594d56d5263d7e7a1726a92a1ed8f5f151a497108fb7733219cdace77318e2b254ce5726a91517249cc563ad45e47faf8b116a95939e6ea0951fd72b508fa56ea35517a5a4462aa411f4aae56a0b94add48bd2d2241c63d3552550cf12b4d3758e12acf0d24ab1d721531f6a9e6a2565172a462df4acad78b06b3153e54b544a82ea6db6a54d6ff60959575352a4198c5318a94e5591523f2d61fe2454d776669152314a919d6c4386298d3e1a569144b154b046a9519a86b2927d316d5938c154a553b33))
(k 7 10 0x45454d44679b12aae73d0995a915589cc8311ed28551629f29c7209539e7c5671eafd8e7b332664cef24789099a834cd8a09d13b556792f3358a8313eb3866a7d8a2754d47ccefab90c52c483c18b38cd62a7c3a8d2c9e2e15f339d493c5f3220c2554a589cf4e8f99b1c2c6a29e862a9c19a9f6298ec615252b1506ff))))))
(br 147
(br 109
(br 138
(k 6 9 0x47cb331caeb2c658b35da641ae9252532cd06bb48b8cdca6d4e92066d2503531765bcdd32c53120c5339553ecded24dc2eac5614ce334fb53a4ac4af8aeda41029b6294d3ed26a6314add566ed1)
(br 143
(k 7 11 0x52caed4c69c5ad573321b3944d6c2ac5aaef3e2eb532eeba18f333d817351a99a79f2a6639a6688a999ca95cd75134d0a95c85fd5b5c8be9b69cfc588ab448d9b278f60c3551b6b2a234433ae4d59cd6cd60b9aac840b50a2c55cd2ee255d44a7a7eadce502132bb29634cce2ed52b92b62a4a999d72d126690b56bab3)
(br 153
(k 7 10 0x15d0b5509a2292bb629ac57995054dd6a35f6282758a57d72299ad762ec62956cb0b1cd951b5951af9ad135b02e4aac54f8aeae450abab55d8c56589c89cde572bb0a15d95b5453ec535d342db5b5c962139af9b5b4b54afbfc45d723553a908c298ab92756b7d359210c5bed4462e14175af8a4dd6fa9da898d9cd6d020f2ff12aadae454b5465d6bada746a88e54ac6bab3)
(k 8 11 0x2a6892cc50835a842d61a58cf6b9a681ad72d39f90d5a427eb9d988bae4d5c19ac54a421456321b8327d6b5d5981ed52b30776990d04cd74f6ff59ad4448ab1dda654d83089c4ce4508a1436fa0db8d55eab5d419391393bb0623499699ac0da7b54d7566b9adaec60d4d4485db4ca49214e5725245aae76ab33599302a50653c1cfd0218e6986bb48cf9546ba6a242b827d6a4e91748ae4d6b3a88546928911255c9140a0c2a69a27c5aa6d12d305c9dd229c90d5a8235225ad453940aceb6c5))))
(br 144
(br 89
(k 8 12 0x30435ae22353954ae46387d688671f5820fad1153338fac13ac54156c133949267696a80c74999b045a5a218ca3d2454cc69160d74fa2a51a17275023d2582ab6eac45086eb1c54b56a232cc1152d5b88c105d33ae4255728d172b10496be95998850b93da541ad728da8b54c634cdd0b94fb042555223436b52955cb54ea172d30c65241bebb477f8675cb0532bb0a965a9220c4748d31ebe2db55b8ae4ea21b870673fe3ac14cb146e8a163a1a314a4949aaad38b0b5a4df50d0dd63a1a51c28489a6244b523e2c375022f75f5aefa15db5b4c52ebaaf91d3768e63c5ae451f270d33811d39545baa11bab109526c5751ed33c8aaaa3a92a39942ae5aacf)
(br 105
(k 7 13 0x2e435adcb4982ab21a2a4d51738552854ae67e284b960aec5461a2d70d28e6d9f8a3e1c5d819687b9aeea28fa8f71528873346a9731d60b14a394728ea49f6a654d51554afd266f1527e30452b151611e5918a6aa6d3e64c52ecaa3d5c279064d85caad1f5f1396696a62936267855cdad02cf)
(br 93
(k 8 14 0x60aac1baab60e24a0949546be5469f5d23aae8b931ebe7fa1b470aba0a7e3568e51cafcfc5092b8304ca54a1459374fdac545ba60aacd62e2afcfc5e6be31f3f256e36b0fa4fdab834d95f264bfa1d9608d63cfc63b7430751296d28a8a923b7114e7ec50a95c8dd2a556c141dcc0c662a24c1b4851dba15747aeb04fa3149b2bac123edd6ad4c508992e52a549494941ba8367a84525bb993c8472da8d2da44a3b691728eb3c489728f942dda884a9ad5e1dc5586f156dd3d9aca99fe61572265533fcd52385c9aa6b1f4c6950a1ae8fa8eaa58333)
(k 8 12 0x52b143fa8eb114762a0c5e4c5454fe30462dc68f530a5628639737919a21ccfa8b153e2646287358a1cc2a6ecf47ccca7844d768e51d498a8b93042a337a7969a3e6c21b7b5c98c669a25798251678d551c57e9223e8f152824368e5043361b4741c7ee6354609bb4714231b493e949284a49f68f150aeb06aa0faddb4a96a0c7ea6544b4d2c609bb5318e2a76d3758289054ef2c1ae8c115e60a2693150b4d74c5d262a525372851f6e8bcb2d82b106091d0615edd0cd23de542374a7a0e3e05daea3b752be57efa2e63a183c2ae59b5133e475a233502c147b3e66ab))))
(br 102
(k 8 12 0x1151222a2b947b3c5cf1f1f1724588ad1d1f4d8b14551e0858fac4a7531624e8512e4fe4546eac46a8fa284863449531a74d62c45a69aa4c544f92acf47ccc3a8a96088b6e8a6899a49fe2a099142511f5ba0fe3eb44a960ccc19c7da4c553a283a72f35f0923ea0415e9531f221359b142511f6eb331724e4b1ae4c1c8869304b9badcc304d24c972173512d24cf0b4118e86ce4a23ee0d9e8322a29373175b9952c541820d82c51793169315a989d2c42729d5e5567d0875894d2a7498aa3c0c158953a32e51e1727b4540a6a9beb053ec599b2c065aae66c1267154e89b9734d45404399aa53ec16289c96a36ae455a2c20cb53151e4da7d9ed3)
(br 165
(br 89
(k 8 13 0x304d52d2a08d5a886aaae669d0662a2a9318334582d2a96a99c08f3f54b1cf6bb172524d52e53a31c4c99c3167b4ec5c3387b06933aaefa19d175c98d6acf0c14a875545721ab41544c9ad21aa6ed450212a55da4d3d6ebb334e85c8c16ae24536ea21b4da890db4d1c45d6a0333aaa2a95c9322a2544eaa96ad75761356ec5cd508bae52351033d47162e42f8a4a748f171f6fab5679e42ec28a2ecf5c98a374d1149adad2d50c58b9ab514e85cd44790ab19e5dae6a38b1762a2b962c344c8245a6cf5599c06769b3d56869f42e58a544be97d9f175a81ed725599c19d567d133547264ceb613abb316d2d5609ac2e8b96e8a6ae62e0494926ba4b54688913e8dd8b86ed25ab5d4e97351d5118e6ad755228f5d2ba4eda44e94d4782169a8f55ccca693a2a4bec703591d5615631d762e11f530ceab3ea4582b1)
(k 8 12 0x2a22551ecf29ac7c7c5485599c7d67b2c4a969a8a3ebb28e29ad18f947658b50d56e983695357651c1bad3dd5131f28ecb151151549555da68b5304cfa8e8f9e48fac6d2bb29d4c54c2d4c5b49ed1e0bea99fc14a6ad44c14a9ec63899358cb0c14a9ad0e18ecb0d54a9acf63306ada52a635d8a9d44b4d04aed344d53a1f6f2cb152a3979ae82d59e9503f9e582d1b4a3c0896ab758e1a263b753a316d15a8a107f90c634eb45826b55ccc23d564cd3a136a922d763059e266c50c14589b54aeccf438c508fd356aa8ae460a2c6287d4eb44d6d3))
(br 88
(br 186
(k 8 11 0x1471a29b22a609ac8aa3e39d8ca8a8207f8ab453622ad13051f532a6bea9a172d519e8222ad1304d622ad112217295a68b53eb3cc147ccc274306a67d1ce6654ca9d540ab4da9b14a6cb0d61f4d54598e0dd559ad7947d2a3051f1558aa3e63b18a11f42fc7c3ea3e631522394251cfa5363e53a98374c14a8c1bc9ac2f3514ac7c63a8666bb0bb5484faac8113a54d74422fb4913a54d447a11aa9156c109842d4c2ae9aa92d8d50ab6a8ab5492d8e292292ab2e59edd1153e91ac529a023ccd578b33863264fa2a3338bb0522b3)
(k 8 12 0x14728f1f11567a3e47ce7631825a63f53312274c13a8ce16a62e2ad1304d60fb1516acf3051f331825a97909d0fac199a1d1e22a5354eaacb1498a9151558aa3e63b18a3da48fa8f5da98b1ad41f4a94ed74a4c54658ff2752ac199aecb6a9a2142d9f43e9522a451ed2d52498e9dae89d29a3753b6902a4ea67559550dd399d49208e549d58f5d609690c13398f498aacc6098e1fd63318c13994d23c6b9984db3c68c54c12a4b207d31b3cc104cf1749ae89523ea2d54889b011d8295999ac2935d8b8fb7928576354a91525b0494e8506db891ad83330a8a76da22e9daea9ac71416a8a8aa4b65754707754d344ed058e2a4398d655a74c495635b0666750a4a75aa2d8c11de663558ebb0ba6e82e6bea9d24546bb418b8a4b04fa54a456783))
(k 8 11 0x398b53552241c7c0f26b20d8e9d11f5a863b44b941819a445a8a8ae50a8f1ba5ca0e66cf06eaae2a3759ecb0c13563e1692aea2a0c7c4f8c735557334e8a4a74d524a13691a8ae43c90d4c8dd08be2cf6c7488dd5f447cceb931ad59eb315209d2882ccf68d54b1ea2086957698fb3c19e53998e65f48d59b1d6a22459d24a16e809d6eccd0d47ea2910a4acc1ed6769a8aa5aa09999af26b132a10b94c93eb31496a912dd1aa5054da9c7d82bb))))))
(br 143
(br 156
(br 134
(k 8 14 0xb685cd3ef6ab0adae5764fd362d6ab29a29b9f14d6de1ed6bb39dcc419515a85ab3d721aab59e57763296314a6ab62da9ba59d73e25e3caa4c513fa5ade9e2da5f296b9151315721a2a8d6c56e96b94d8d133cb5aecbf9fb995b2845cd445667e732da1a35b2f89787717f3f5b0a8e3c4eaa39fadd2cadcfd729b13a52c5ab6ea20a5d6ef7595ae7f4fd98c5564469525cd8a56c912ecbc33d722a53568854b1daa79b1acc83a7e2ac5c90755d9caca9b3f0a6e6ece36ee650416adbaddc46d96783aaf674b4d815155ad69a2d6b2790abacb3415555d6d225acbec6d31420e2546b6a15a836da4b50772ed32549c44fd63b4a0d8a484177625456a5127e11246b4d515a85a96d36d6ca8cfd3b5908d4fc9d43aa572c3)
(br 106
(k 7 11 0x4eacc6d9bb71036eb76db88a09435b27b3fca9d49f8a91076b4cd76870c52e4a159b3c5c8b35386b18e68ef4488b399d6d3a18e59a6d9eab166c289110f33ad8aee44276bb41ca8ad8a9c2dcc4ed06b24cc6e96dc1a4299ace9fb504ecf58a69848b4cbdb3f734d9852f669836a6d675bb6855a7e730b33c952079c6accda33d8e9b2e66155b99a1eb236d33296c1a4299ace9fa7)
(k 8 11 0x52c69b444ea7e838b5a6b6c34da25b5b62dc4896ad316ac559868b4cdb15ba096d53696b3e38d136cd318a2cb4b4eacf366718a1b53a2f7a9b297f56eda5469a166dd56c314da6ec1ee6594a8d768359156b19a61e4db5982369a646b67f2d586545074fc544bb1d55620c4693ac343d6ee615636ee36d13db2cfcb8c1c6696a67cea5b499d451b4da5aa4334dd18b6b508ab13ac3cd9512a27318955d8d330b99ad6eb3338c12ca18687b8cfcd185db0d7260e974d5496b0c59fe0c60e9b4b1ba2ac50b3f0a0b6daf3e99a862b73ac8558bb2daabb5e7c53d56b9a0c53d763754b53d573311a2345acea55ecce66cc52d6e5b58a1e55383a781e5a25f06d358979b4f2b94dacc61559b68234b222c8add0fec119b28ab2b9a88a6d2cbb54b0f4ec7)))
(br 144
(br 85
(k 8 15 0xc127aa0db462cb4d4e822bb8b22ab4d4e8ed317317d61979b9dad539e9535568e6ccceaea02f9cdbb07d387326ed773169acd4e83512da2a445b0c30a7f39dcea2053b0515c5d1da78727a608a9b694116d1735da0d9c2f9875369861d4c5b71e62ed60ddc2a0fa75ad531bac292a63e2ecf410ddc796db5df43774eb685f46ee174f59cf83f9125d906c30a72574e73c5dcea33317229d6d26659d5363f175113669dfc2a6c1b6e26d21836d2662fb8ba9d445c85ca8217da8dceb3a72f947173675fd36d383d2c4368e112b7a7837682107d9c342e6a38ba39cee62a49b16f4f1aacfdcc33cce33cf2112b760ecd6629e60aa4548c112ad53c8a0b54be073376e78b0d3dceb2b5e7efb5199833d726b0d3d46b230b41b385c9a7acc1e965f185a0a8e730be5fd6a0be6d1475fe97075ca6da77b)
(br 105
(k 7 11 0x344c53549f9073393f41daab90b5aea7a6a82d6d34b868204da4686d4bae4619b6a9318c1354a58509b5822bb4b4f60e4f67eb93adc423d865a59339814b6dc1d3667282bea7f595ca645744db35020c1096b92e99a816a84ddec619415cd9e1acf)
(k 8 12 0x86b1462b1c54d37074545c57214f33a8cfcc5a8e26c1738f43e2e7e1a7a0e7d3f13dc585b98b9586d1ce62a454b5427e87b5b1e6618a4cd52c12da9922aa3a9771a9aec2d50d548a3af62a2b92f7599fadc4c9595cb140ce60ae58b9f399531f436adc2e56edd054e9ccf638b4aa559a9db46d54e2a3932ab3f5c8b4959a0b16db0da786aada5f254bd8cf13267ba84372771326cfa882150d6ae55599fae536b318a5d899998266b36d4795941c99c550237420cbba88c154a1c565424db3d8e2a2b504cd06dac5869510bba8a661776b51ca8cce0e1ba86d467f5927e05de9ea33f43aa572c3)))
(br 138
(k 7 11 0x2ba34eb33d534aca8f512f3875a4998a8de42556b599f8995444ad667a544a6cccb6aaaa896758eb33d55df4314c113d2d6a3d46e6187a32a26bbea84a88b9d45ba628c55898259ac895304d16244f533b9d641bb73398c5305062e75161e2c68ad2c4855b74b1acdf512c72ba16a0e659156bb63d46b253430d6a12b5944cf6fa624cf99f4cdd563aa85c6a39f4ced353)
(br 153
(br 168
(br 190
(k 7 11 0x5a4254e2334b35900d6abaca557689069de5aa157596e88baed6a5a44188120cd215b3774eab2cd659aa10cd29e44d2ef2b4a4445e962b36d4f53a5b441d57c14096336c8b88bde73e7fae88bcf66a0ab3d0bb5aa345d94d619fd2ab91868382e4c6bb30d122ecb317383ab6c38b836a8d5cad416ddca357289a68a11122edaa66a542f94d41cfe5643a8c321e0f3d44ae556a9)
(k 8 12 0x2af37590c129ab9376b230b59cfe9c2c6d5548b2d9d3d5c95b37585ace640835ca1c6aa54b5b1d76089a6aa415359a6b1d860d6dd0e29516d14d41ae50ea955e2c2db173f9a656cb6de512374aeada6ea744fccf34b346e99a30c4a9c53ab118631d56629a6c1ac8875947312a0fec363e9c8b95dacd4ca695db38d0d9e7a4f4ddace641fd864ae2d73410bc8c5d36b2b54a830d8b5ce9d5334eba534535425b55b535835918969e0ead8254c6bb2cf265e69ab9cc8d3967a9c1cb6d6ca98c3c5d35534b16bac8669c44aaa453d564fd75b5b1f162742a54dc7917b3b0ea769))
(k 8 12 0x4f54d29ab929a5366b79152a6d642c4a961853535bed8d56156a92b62a65f55ae5a63174d27a153cfdb69b4b18a345a74160e04be90716783d2e7a58c0cdacaa572c529666db69a2656d2e4a9b1661b4e83750cdbe8d527a02faaf4f7359e83175c999564a6d2c6466b7d54941191bed2d8b0db5cb0ccbd4da75d28226a952a5631534f0226db4d54e2d565b460d53595045cd6353edb4d29b356381a6c3cbd34b1cd6a769))
(k 8 12 0xa0ae42e58e182b95ad642ff83a0da436ee2434b96795d21b3d2829121a1cca726d72b5d9b4c0f67318ee61329b1624f5520eac75d56ec110daca83695983cd64d9d042d46ad1f673d69dec62d8e9e98b4f4e617273039ae7174d6d8a92ce18f4be3ae43169667d3cc0dcc5646389d4f52a0a2b56dae6e267ecd665c4869aa12cb896adb5ca6c17253a6db63045c522b925e2da609706bb8a6c875c8367594a94d31a8754ae45c8a691a8754c3576b514d548a913641ae4ddc583b877d383bd2c51bfae6b7d194b30e1de97a717620c5657254aef4e872b22e536cfd9b1d8751)))))
(br 127
(br 153
(br 93
(k 7 12 0x53cc741ae40fec14a82449d13a89a8a3572172638d53052b51c59ac6d8c15489a9535d0c1afc852a7d03d94ca6a7e6b6d87b152836183da9d6a0da7f2a582a115915157eb25ab6cd54682be956aa0c132c13c8a6abec74a94f1352154f5f6d9ed52b3152034a154e22506a9a882b6a78cd4ea9a5856cb55c953519e8b30b354da44e8a9538a6a7c5c922a759d45b619c2e76653107339fc8eb0642c5)
(br 89
(k 7 9 0xb56880f2abacc85621a2db0d1af9b6d5199346bf594ea344a8adb45b6156d12bf3d1569515b2ada2db4e847b443eb0562a91725349ea66b61496dda521249213a836efab48b95b4eb83534274c1349721533dadd7ea2c5)
(k 8 13 0xc518a315335b2a229d8b4d02258b950b135d6cbad353e5343152e314f75b53d3c2a26b4b93523d5e16a334c53fa5c19854897bcb3410d3a13aa9a8b14299d4f75b0b92bc971723a9ed9a58d5162d354f5f0b9a88545729f6285a963792a419a5350d441ec865886956d0ac553cfc566a2548a962825d9aa9a68b12a433866aa506c54cb0c4d4fa5080e6a166d1c8e1bad10a9508a8a860e0b2a16eb35062bec7344ad8d18398b272546b2a16eb34284fec13585659aa11724d4fa19b5150d1c1ba50d44e2066a86a3471826ea6f5f3f975159bab34172cdacd451a6b12e2a55115166d1e0e60a3d62484b12d4083acb442b2d1256ea536c68daf9639a83da7c95a8b344f8564bc98e96d1af8cd0a3de59a9f9ab054eab)))
(br 144
(br 98
(k 8 13 0x159099b485516931abd3facc3459d325cebe5a692183832cf5facc74618ce57825e999fe5459d7b9f8b360e0c59d7e3b550b3336be30c59abc59b04aca1a565498ecfd122bf0d0cd35683792be66d2443d657221d4954d942a54b578a9ba96b187cad9433371b985cb1d4959d7e7f3d0a925ca3a26d214acb9f8ac964658b52c5b6892d20b8a267a86aec2a576238a71d9fa0ee621a893043995965c1ea621a8923a66aa44292e5a55263618b58a98eecc9faaab4842952b93ae0c04494596555733f8ea1b7130e31e1a304a3a7fb38e8d507aa99ed7d6751)
(k 8 12 0x832a6cb10ab32a63556610ab39fcf459855b0c46acef61253c8a9aeacebe26c167595ca34658cba9986cda88c30b3afcfe7ab12bea58112b911b99d885e52b95badce7e14b9edc441aac5cc8b5981d566d51a5377b041cfee63667b26c6353dd9a35675fa386da255330c0f6a928acc0a98edccc39f8db156c38385c6e6236bea959ae49f8b12e29fa0ee6a9829d1a26c633cae423572a4aa566d50b38eb06a2bb))
(br 156
(k 7 10 0x15f289ab52d86b9054e1d5f59b44a98b93758630f3e7f2ba68986b503ab570657e7ec71961592a5a2b31ff1a12f631a29f5aa9c1ab0d3c85c9ae962a4b507fb69532cebe2fec3e366ab96d89babe792a661d2c2349fb1cd89526aa45722cd6adba882851a285523f93f63ae4142db2a854d46ba61ad67abb)
(k 8 13 0x5a54118366d249799b470c728ecb30d9b3d06bc1976162c5132c3ad8bb196162b54d98ac304a98ab5ba8b1b4ace8f7b18a09766b15b62a57605ae567a73b98db0b553996575773db1860ac4b998b5b12a1535d58d1c3e9522dca9152c72d6bb3d59d7c25d8a31596152c715d6da45761b6d9a445a98e3ce0410ebb0db5ddd52205497d7222716bb63a0ee618aa712b4718f2f12a275b77114e5dd34245724f5520c54eb6d3db88adb52b95a42ba3f58d9c54cf6bfb30b59e853d9c5acf6be27b8b1b78512a2edb6a9a6dcc152756394e2946396a6aa8e8d5d8bb244549d56231c6d962912d45c4a216c913ad6cc0a8e2c502cb13d2886da44c74962e0d6618e5aaec4e82e63adb3356ac505de0d6a6302fb1cb55dd358751))))
(br 139
(br 138
(k 8 12 0x267992c92a31289265a33d29a09966982592544db467a11ecd0609cd633fd7cbd96320cc33f97b67a6f16ab0c5224c1a6999544b1304664666e751509826917d156a16898255c307175fc489d54462b06b2899e8c52a24cd8b6b1865b717573175fa4b1c18b8b0feae8bb57551c48bed46b39f18b12aaedfd77579e9690d19eb149ed7e660cdb1e1d55544abac75f162aa9a21628f6698b6da4d4c4cea618b33a6859cc51a333a9cf40bf53cf868ac45ab6ec75527b51c482e69b346daafd345b5635529a186a10a1c29e59b51b48b998ba9e7c54d8b3319aaf84daacc336eaa2e2db62d8e9337)
(br 168
(k 8 13 0xae92a9e9744a8af50967478564e2a161b34b18c358f2e283636a8cb354536825b51ab9cc860cf4811828f0cd2cb0cb38c347b2c30d52b3a98cf8e61828f57aac334b2c39bac45746b5c87f608b917454a354216aafa345f712aed8c235726aabd66bb19341c7f20e8d5c8b935835aacc306b61ae460a6e1cc872cb2ece0cf6385c9652ac309561b2d1e56c0e707668a960aac39aec469692d49aae4e220d52c3508b91728d162594896a8955caa5669d0adacdb61720a941d6d3abb0b5275722059fa984bae45c93b9fbeb2d0e0d6b35795b2a45897d54d4c103595094d41d53371521535b4eae586c5)
(k 8 12 0x20eab1875320f370aba4a743369a13aab07760aecff5f0c1be8c5df6ba2d2b3b685d8a126eb12fa9d618b357d6cb69759b8cd2eabbbec1e7a2855f304b90ab32d1e59ac69aa929a32e7a292c3059618c165e059a53431d533d01dbed242924edf50e5997d65b042a68765b36eac51aa297692f256c6d9ff32b9172a9ae813a1d67ab9cc9671722ecf6fb81608d508f5598a15e9732cb4a92bcaacb4af2526aec34edf59b35)))
(br 153
(br 155
(k 7 11 0x186cb62429d52d302a75eb157895618d1675a68f159558ac953831522559ec313e4a8fe5489f11a950834eaa6b2aba88a6956a9345a6a10398d695a89522bc578cd46d4423d62a90a95798c0d69f17227eb2cda89cd5625423d56678af23c35aed2b51142a961829ecb4b11ea911ed169e2c12d4e5789f658b5a429f5d986c5)
(br 179
(k 7 10 0x6318a5ca5c928a6adabc02996572874fb2c5484ad044a9537d5c88f07687a9896c318a54d412b37d494b2314a9d8c4aabc2a5ab953a8cb07365d4c3058ab94c95912ab912a90b559eb30d1215a61fc27efb3534d9e2bc1977d9eaa460583352b26a9695493d334f2254a92fd45625a4a95b4b6ad3592b215966cf5537d0fa12b51ac93d54e2c2f8d1578d1399a659b553aab)
(br 163
(k 7 9 0x69e542cd5ecf0e657aacb69515b4c32bdcb5596d08fb6aacb4b0f075316619b7512a6099b51558478ceab618a98d368aaca894e34e4a304ab5cacc25566698792a25498cd355abe962da286bad30acd753a157596ed46838b)
(k 8 12 0x5ec41d6c6b061deeb2870a4cf6d656c284c5bda1eb395292628a9a8e0cb28c5a094d1a741c58bb2cc10ec3509675114259b4cc29022b28754b16fab90a96282bea38359854a1da6d5152266b226a7d19aa9b597362c30ca1266b261434d0ea9b5df5722a22d287b5aecd36a89a9f46198a69b37592b2c58a8e14314d3c7d66fab90b369b559e34cc30a92cf36b98cd1a66196b5daa6fab9a69792cc2c586b5a9667dab9915950935599b328461acc215a779c796d2a26bd522a5a795b5df452f9753059db55229a9ee349ea154b6996d1522a6b290da42a49f2dab10b2ddac8a9b5858a1ea77da8e2d5757))))
(br 138
(k 8 13 0xb5e1c305675f0a2374fa54430ee6cd306b3471594a8af9a67d2af5955858ebf59132b59fdf4187879cadac5823c81b1d2418b8766ac739c295509934f0f3d061b14d3c3ce4bcaaea3e2c29da636cb3afd8cfa51d63272a3d5eb353153aa98a0ab2929c9c59b5119ad3272c50cd525620c58ec84a4b35323bc291d242dd334af98b9b0628ab668c56d9cee6544c5618cd293211a2db69ec4a22acc334c14958a6d9a1877bd8a3c12566d46d258e72a12be1a77b58ed626c68b4f6355151af9322e35533f4db49530db5dd7e72c53396316ac30732939f2e77b559730ab635dd7c4f6c62d2991773939986c51a22f6c19e855b04a4a0451d56d1908d16db4cfb37)
(br 144
(br 158
(k 8 12 0x36ccf0afa39479faec354a8b173e19e794fcaf8d53ce7d360aed45722ed52d55784d95262c3462d8a54ae49289718b475c8af54b5766b3176628aad1c2ed362e58a2f7371730de3dacce314fa1719bb1455efa60d475ae6ebb54b0c868afdc47f51d721375f9b9a31529b0ab26ebe2e43ed7c974b539570abc5a6f47182136c6ded3fb89a333f8d55dac6a9b6172a943843dad375f5d93743457e1a67172d567b4c3135f2a716b68a39143fadac5e5d8a0d33aaa56d07569831566856a89f54e2d4f53)
(br 163
(k 8 11 0x8309b8eacc5c8fa6695f33e3ad3176b9822d4e62b34596aa554c9d658b1d698bb2a2aaded873702a5aabb418c5151c1abc5ca6d66315860d515ecfbda6c55576a927ec5ca84d8cd2be64e82b9a8b3c20ea26aaec50597598bddc586c5acc34669525898a34c9b2bc0f2aba8ac4c1ae2c5acd4ca8962a98d509ec55d82e59e9b2a447460e5d72c5598accdc8eae45c8c61a556bb04f0bab35c84da2e3a66b3c318892e4962a536a7698992ac1ba8b172a933aecb89719bb14a8aaaab937bdb3d878b)
(k 8 15 0x26e3556661a6c26ece5242ae929bbd89b4e6ae15ec596db3e6cc59675fa5b4c4ded20cfabd2c30d9e4ccdeb22e4a5834e96b936c36825b469b341375f69987372b3539cb145085a55986cdd1223a5b61b4b4dd5232c5fe96a70d353875c188699a811d46d96a66a3423b11874dd861223ab4d4e452da2b37186843abed32ce960d33fc3683975c862d6454d9660d86dd1562faa5d6423d576da98ab61b35625254b2bea5e2c2cebe61859c76e60b38edcc4755dafa7f411674bc58bca848e91ab3beae418a73b9854c7462f1a8d6988d0a4aa4a08f2b931c7566d517360e9618bb9987839fc340abac9cc6ee2ee65cd860ddc5dcebe2b39f20cb9b0f07375d812a21b4142ae42bab93cb5536b326ec32be52e3a14b5ca059a2bf3786b4d9f51)))
(br 156
(k 8 13 0xdb508dbaacdc699422854b0912d58f69b6d730d1b636d42599752b34d5566e1e469d2c4eb6cc6a96b586d44635b636d9a36c69986cd9b82056acd2af5958ea629adb1a6cd14d6d85651ad330d9b3719ab1957acd4ca08916d99a54d5f339520d33fa86b30da882659a0b94ca6db636c54ab26dc355343b4c66833b3532505530cf99d6b0d43b0eb6c533652cce2c659d46b252c30d9b45b366e56459d0e66ae417279ac856542d3142c366d6e1acf2c6ad86dd8cc6acebe1fcdb136b3ac862d34a6d2c699362ecc5b1d7d5219c5d576a931430eb656f2ab1ad4b1a977156434f2e2cc17279bdb4eb233ec509bbdaaeb92964dad6c75f868548a6d6cdb7b1712d587630db4d8bbb1d7c5d9861f559369b627ebd96ac354e0e6e2aec3aa4abd8cabd66a73d)
(k 8 12 0x955db0c58b3421a952c68e30666a745c8b5baaee7aa90c5ace8e0a92d6bb63163aeace7b5f0b55ed5fad866982172cd306ae21d6b3d5394b366db317472ae6a95f6095d5acf576d313d5c8b9ccaf24f45666e4f5738160855c756993761cf59a183370cd3066e86a654756ed2c52be2be515a859e2d0d16b3d5384dacca6ad25ab0d622be3a95e2a46ae555943a8e0b92a6969153b4c2c4db5cacc26e59ab8a928e56e7a675ab0d8a34cbeabf5910d548d54295f0a961e0d3b691a634d525b069d2f622e5525cdb365469e2daa910c35c86d9ccc318361cdc9e92b0d288b91870d43ad57751))))))))))
(br 153
(br 93
(br 143
(br 99
(k 8 12 0x5fd443ced4ae95da5a0a9d1125f9794ab544a91225521b4a7212a7913a484f3694e64eb513a44a72c5139484558ab4698b58cff512733507628c9dba29441a4d8aa11662542fed3275aac49f9055985fcdc11b513d8a6d8d1db48b354732955a88345d4d0da4ec158aa913535aba5cc1225f5074f1d438b186b3387b43cfe2e49d35679455449fa6a6b5cc07f5aa5441aa6a29ab0c52cfe9a85f9527993d769ab9)
(br 109
(k 7 10 0x5a54d11d4aa6f510be53aac34eba49d2a9d1324fd421426d13950cd4538539a566a94eb140a9c6d45394484a90553aa67e2a566d52ba2348ba748bcdcf62a4a8d749a81fae9ecba94531b5d699b69a1875b29e3994d1321da1cbe21d4f7309b9ed1a29c7b9a85f29da66b9f85dda634c8ba36fa6b2fa9c83d8ce958ed745454d398990a6974f65fbb807cf65fa7dcd66b9)
(k 8 13 0xa126add26a0db5962a74a89465753a5453548736b1ae420b539382aed21576dacb76a258c5c8e61dd864dd05b1d462e274d53044e98369322282c19ea42b99aa542d251439635460a15b2859123c144c9355460b3f0f71760817cf214f2ca0d7ec15582c95144c142986721d060f2ab414be9517d4688982a9daa41cc12a260c8461cfc5660e0da2a37331c1d5b9aaacc8a7a13db9d467f4d0c6ad83d8a8d2eb6c33b97e58cc30f6545137d41c5d72a918a60841532c5a98416f76318b1718b3518b61105bda6a2ef5b8bd1454a2eae963159ccad7771837901def70fbb8b543e4f5b82d4d3a26a90dcc265a66b1634a95205d3db3c93a65a75d5c85cc84242b99a9a6cf141bbac71708934d8254c15aab3)))
(br 131
(k 8 11 0x172a128e544bcb066a9f1479f9a654482b066ab314959c544d49ab768e4f48d27ac50aeb04c57f9567d5483f91ab91aa31b51c59ac9a9f42a582a1105b69379eb153e12513f6d3689329cfac111a24b83a38cf2a44cb4ebab90d32a6baa3846e7449b071ad559c844d58210667169a2a92774e8c518b77258314a15c9dd862925ccd4c50bf3d88941aa55e2e46b1f45cb146e95d5f572629dc2e482a758aa90b9a58cb2e6fa172afb0857aa53529751a4acf1a14550aa44dca6a0b5b50967511aa9bb16c717)
(br 139
(k 8 12 0x314a59d57d43c9394530492077939ed6b87d24aeb1a52cbba4f0f4e9512bc156c11067bbec9c10e93a74ee54e357e0c1be95d54e245f68b350576ef99bec9ccb81aeea9d93c3c468beddcbbd2c54abab1c153b5159810677bb90ec52e421cee54afcb697d5442e58a1dd524bbb85ca255eb30259dd8ac596d65ccb825a74ef7759c3e7b5b151a486b5c8963985495cad95135ae58628c3d86b31abc5c9cd7e62c549215ca848295e61b15061538b20a358551ac226a3051056592eee414bf57986c5c68dd060aa68a276a2a120ac51823054262a0ec737)
(br 147
(br 155
(k 6 8 0x16aa1126c50d6ada2abf1064158a112a1314bf6dd4c306fa29b9b3589962d24508a131413b998d1bb398291523a4fb0450949c5b74d721)
(br 167
(k 8 13 0xa5cd433d73210b93598ac70c12bb511b663a86be57e3a5e4bdaa721156a936c2f9154e8dda8b1f362a7212a4c7a3afcb18a9e0d5f121afa36da173358e89aa42c10c1ae63a356920c78f1aac893990d7e6a29b993529a29b5f9ace4546429ac74d617dc1e14b986ea8551afce46ac3c0792d4f66dae52a60c7428551af935536fa2fcc7173359c85c9e551878d51ab611b62faa6e0d5f3dae63aa90b9304a6a6a95be9519c833d729526ac18e8d58798eba52553153238c618d3e49ac42f86a9ec8ebf2beb9c868eb3)
(k 7 10 0x4155d173350d582d4c3560b0f15151e421ec1e4b93197e6b732a60f353598b96d83cacc376f25cb1ee6bf0bccd53a1638d13a2c58f793c8c74481ecd77912133aa6b35cb2c1535d4c99e162609bc58a965f2da2fafa87a64162632f86d1aa9d23b3ee60b5beddc6de6c319520b3793158e3049959dcd7e264cf0b34e98e931a7bbaa65cd6c52d632977751cf65dd47498bea654da9e2d9749)))
(k 8 12 0xd50c590aa427c5cb6e4a13f62aa44858a9f1722d4fa5081a67f1d62b6e9e062c850a9f0c190aa4548b55082a50a7b18d8adb9ba9cb19210955cd463a34c95132c10bf15a4882b046d8796aa3427c8e0f73f2fb4e4a27ac510555d5f20b9b69c96b6322c12e61ac9f5c8b9639aa8d12a6085c9a40f6c75c9aa953063aa91b62d2c190b169eb31491793169f35659490a8983259a89addc34cf63fcc63fe8f15a4dcc92862bfd77a4d6c53692274c1a99259ad3d670f)))))
(br 101
(br 135
(br 164
(k 8 11 0x20a8d29e30551bbcd4166abc5b4c668b131d8a0b0d8d56d169c5459862acd26a685f6780b3a7e9eca2c48ab368f8b55c9c062a7526adaccbe2a48299eb319e368b32a7436761817d66cf02faad675b938684b560d142ae4e63823c9c61b15677518ec28ab54d47172f0b0a4cbe13da89825fbb85f2ee8f0832f91e470c1339774784a98377e5e5d8625eb3175b0862e9c23d8f77a5a4e4e18baf5440cd4f53f6f62e5c4bc03e93beb172ebbc9eb624c4551a54aaca89cc13b4509d4995b25cf72f7713a36951152609b4b2c3b3866a74608c31726092d3aa90b3acd6b2588f61b140adcbc63c8f4b59a74f655c9f1717)
(k 8 13 0x551734f04eb17272ce9ea922a2a6ee18a28d531da78ab04312e9f5f92d9c2979922b4f9381e5669d27b63548a2c942662b3d69873055a76b21e4666b29dafa348eaa49e81fd578b92b4eced10dd978a95dece304a68c7a5da461ae460951b49736792852d3b692ceb983854d453949441482dcf4e2c5053274bafc9e9f350b92f815d4eaa2693072e5fbb96f2c24a833ddd529d062aa6a2b96183bb140a9259dd8b6fad91526a8a9cc54b0c0a93cded45479155d4acd14bdd853a27462b0427c952a74f515cddece172515a29d186107774eaa454b171717))
(br 131
(k 6 11 0x62accd10c5599a21a2a8a34d32925ccd64a3355d33ca78e63166f0526a27c4face5913e6b2cea269aae43470b3a8c55b35a2314b38ef6f18b372b261967a7d4e4339)
(br 147
(br 155
(k 7 10 0xb515355b94a9c849c86b7297b0b4ce557535ae422bf7b54c90939a98e45dd5fbd83352739a99b75e8f2a20cd55d4e928e95372e2c54d8e909ca31cdb47454ce52636c66d251d01b5527b2eec166ce53ec5)
(k 8 14 0x14d2245ec55acd51b9c745e6c25cca59822cd622a68f44de408f5999e96b9c5d1cb4829df75e5f6f25f58a3353919f470314beb34c89f2cd9e8ba4c1cbcbc7a2e326675448f28e5f2a21b5255451e51cbfd327219c8f72ebd66173995f6f2abb9869d4154d56a6b34668cf175cbaaee7470594ce47acd5654d5b5de9611e932a424d32b32f611c8f59aa6abbeb97174914d54b12bc897aa77da4854d7466829aa4b9becd469ee74920a15d59df65f51b19892a5214d44d55dbecbc5a9521ecdb5c8875358f8f046ae732179a8c86c2312e54d6fb5f8e95117baf89d2bec566d14d7b322f22d66d4e72135c7dccaeeec4d73a62dec4843164393afd8482d4c293cbb9e2e8f4f))
(k 7 13 0x5f446db42a58656c59952c3628cd18213a39b1532678a955df7172f139b6aa2668a931363be88d90854844aa5577d0b4acd53618ed3c59ebe2ce5154847aa4a7628545827f14a8d14ec590cdc0c5d9d56c13f8b5166d146c9517))))
(br 109
(k 8 15 0x1cd8b3718a16b4f59c9c4996626ec58a95b2ce4e5145cd1f378ba44598b3242a7a7a6e0d50eb5316daf964afcd5674f17e4e89f2fd8b3793866d442ccc32b2992ad1a66b4cb695b2e56659e2a9d099226b68a82e53b45599514d69a911a253572172b34e8b928ab349da62ad4d52d37a89d422b994d53a5b455decd3157bf2f859b4c5ca74ea2cea2678fce4908a8ae67e2e4b5928a8b145458a8f090b451a173515a4a88b93a9577d549213075162ace9e0a734b166e102b485c9d4abbeacc62cde4e13953b1445672ae92ab516608963a54a75a9835358aa91155f84b495662ac5599d6ad10ea1d6ee34c69d7443d467e173a8d769ab98fc742a63e2c43fcf6a95986d1ed9a27c358da2b6992b6a93da9c264be2654e1525f56c4ca9e3e2dabea654da4acd8ae5)
(br 89
(br 85
(br 105
(k 7 11 0x26b7313d5eece09da49aca49eeb70f06b87a0f8b29257549ad9ee25c5389caf6adcbe6a29ea65f8fd8c3964a1ca9da484e4344d70f4e97eb611f4783bfc23e8e24347c5a96a4865e5f49ad8adc3d2152e3f27)
(br 84
(k 7 11 0x20c8f12a3ca5c3e9860eb4f5fbdc1325f0352fb54f24a8951694a879689825f3d8d51732f853eba5f3c9275fb4419455e4e5f5fb05069d28e4f4d587887b441347da4b051eb107914920c33a569e690f24aad58e107052c44199c418be58a7420e3a796881e506393fc368ea5897d8293)
(br 70
(k 6 10 0x265065aa748f13a58a5c127394e8418d69d509495ab1c244b48f273588a4a729d6eafc4e842a9d72d505cce44fad4f208797d33450dd3996924f5b2fce53ad1)
(k 8 15 0x87ae6c320f4f27a8bace63cf72730fa78792e5398feac83861dcc97d8e3e2c487b04b9173251634e63f73a7e6c3fd8e2d2794e5a21e472d256220d2524b694e4b3ae692d25820f2cf5cdec1b6da275bac9afa12f4ea0c60a44bea58c9965a8d1f160f7609492f97f47928c7d8d53068c3ea77b21f4b8f8b1a735328e274dd313933a85e63b21a898992d7c9c921d38486a35fccdcc27305a9c3c7290f10fa99b4d56097258cc125e9d3d9615f472afcd54a961204cfb1e4bd5f207823b21f2513958e5eafdcf337b149a8973a38a8c863a2c61f8b0aeda4c9ad2678e8afda61f4ba78a3a24b918258d2236840afcd552c2a38da3e2d3b49033e5ee5a4d6c304d619caeae65451385b19532d345313ab62e8e040afd3aa1546722a292a6a546435f2438b2d34b0be5cc893aa4b7b8ed3c8f27))))
(br 165
(br 37
(k 7 12 0xb099328b7b11b770a769e2e4b0723f39067d751e1a35f18acf4eb942d327a78a7d75678fc74245392d58a2d46a99f3924f753c831572b508d6386762a44bba9aadaa6a218a93b44a8a7335172a9139369522a6ba53d519a9a52f2ee2cea7ddcda316d241d4fde8a49a4b9bad1405da4b162e31693c5cb3d7da35b4e84e6ef6707b4f16231c9c538f229ea758aa425cea0d7770d682d3d264f54d58b15830f)
(k 8 13 0x58b0457c1c8515187a3a15262b068a049abe0f470939299f8fa0f0fa9a043c94f338a73773a49d2a24e5798c9ca1e72a4e8a049d1e0eaf49ea68f067abe0e47e720c71f8ea1eb920e21f1f939074753957b544c9624698a20f7720eaf49ed65149d13ad1122c73548ea8e1345f05de8b494ca7427692c187b1526394930854c9172e53ac5618e529e7b9678fc748e8a7a75cb9b20f4716a0b163a46a25248135449b1d8231cd122e5dd2fa4b1417eee61a9f35117a4a3e2bf69a7c9d3b0f319ac4863e193307519095f4d4cf4f2bb1f8e817ccf496b68f8a947cafd6ec29d23f4572857c1e8e1829d16a6a94f608d52b6cf23c9c2d4f24bc57da35b1aa689175cd153a8d14e172c7356a21b43a90a369e42f8b9b6a3e9560817267239e419d826aa5417da24f4eaa61e7b))
(br 173
(k 8 11 0xc34698aff1535264e8f9a910597d45ff3931620b497f9494bd173fc546939b2587fb151749854b441f5621b60ac1046a05622a4c182b1493a9aaf893b160ad3a9c3ca692713ac54c91f10593b5420ba724d6b93d143451a5ada6ff9c85c93ad1314d304eb451a22e544a6e5f37496292c1822653b4962a4e1e6b09a95e3e47e2e0d18a93c4ca0b2f7f9274f897bfc82d243153a45d735c8c12bc7d222f35f5249a9aa4d68b1f292ff9c8991862658a2fac567a7449efaa6a4aff7288faa417eced331654c5c16a5f5732f6791a0994ab05520de82a7427572cf69d261e7b)
(br 61
(br 189
(k 8 12 0x13a8d11ed3a3a4e1514ecd61f250dd5349fa383174a5f28e6be5ecf9390527ac124e9513a1ba9d2fa0a34daf67cbe1f4909525f6d11add28e26a9da8c9431ccf62e5f4987d9c828344f29325e9d4689512a7923a9d5492f51d1d6282fb5d97cd428b3550ce451a5e9a96190c74afad2c5935a2d1e4e0d50dac154a4c8298218ca94aa761f4f12a4168e51e421a2d33162b072722a4953061e58c3459f4f04bea2675659eb90c1ac905a8b57325a55126aa8867ae7926911a355529527a7289d22b3da789ea6b4f13567d46c72fbe8a0a9f8323a17363978b94ab3ec227e9aa0c09aa758a69cbca367ce44cb968b1f)
(k 7 10 0x485172d2314bea8a72b3d24628a8d262e0d3aec868f07095a6895a885c9392fddc72b0d63548c107a979836d242b9629351735109cb56ee275861eeb4d86c6a905c9a46ab0732546fa4bec2c515882d44aed364f1f))
(k 5 9 0x1214e49c8698bea8bfe8eb3d24576430714d8e94d4be731f)))))
(br 105
(k 8 12 0x873588ad8716d1558558d6d1adc3c4195211e790ab8ab35a211d51d56d108fa383073b3950a4c66a3ac5909ee14b3b9572ad3f211575393cdcb38c566937059d1a6aab2ca336db4b9c8629ecab157395489face5ecf62ba2e64a75a585c9fe579d55747167ad854cb2cd558b2adb4b17b7faae4339087558ab53821d6aab8ac3da3070abaca960834767e909ec60972ab548b1a4ea6d6d4b1372fa4eab2965ed571d2b662ca9ab668d5bb197ca9c9d570f689cb1f)
(k 8 12 0x4fd07414909ca2429fc7d07a8a343969a82cd4c513f3de6e838a9484909cb670a98e9cb3f044aa5822749ab3d72c78f863c3cbf105908bf7b9058bcdc8b92a3155307bd9ec20a9fc7d524dc5ca3e4f4be2e9c821ea31f0a98fb14bf72d6c8e9ca2ee5453563c3d374797e4842a6bb1d11e35c3ce58fd2c43e2e1396ec7d8e729072551d45c28450a3a879ac6e982838fb1ce5a889ca749c9394eb3450b04879cab10b1908cf4aae66a4755b27287c1c3043fae63e832724e96272afd52ab))))))
(br 165
(br 105
(br 143
(br 147
(k 7 13 0x2e34d1a3a6955909210e5436a2a6e8ca6b6ee3a710d67d55b4a9a92d4c59862aa4b9a697fb499354eaa2a76921aa9d357672d148e9cb411450b3add7459ad353688cd5a643470cdc6a42147372a38d2ab21151c6e65520b5d8944b8a9aa90b30cf37a6daa29b8d54e6428cea1ec3dacca326d221aa549534d9bc775dee57256d251766c4a2b9bc8598b36891d54a74a68d2adc36d33f)
(br 77
(k 8 12 0x97892e7ea61266a9b59e2a6a3cded21762a68f3d0b3ae459cf68f4183c844e9562ac6da768a5c547191b8af7839b96d564b3937bddc61a39455c346699ec52644e875868409870d4482f8cfb359b6eb636c51edab1d9cc79a7b6877172b3cbc369a5bc5c8b5b7dc466e8a5c767670bf9655c6cf9ba2c8459c6bb8a9a0816ddbf062ce511ac56d675ca074f0d83ce429cb32ba2426f1eae45d96948c1490b3f3a4846a9a79b8db28d731db89694844857226f0d07ab9a699f9d2b35b11a4e8db2d4d54891d274a3548a3091274de2fb6d7371a887b166132375a8451e57254f1677059973953a828dc505e397ef61726b1722e4f697090b3d72322a716b370d6b9b8959585673489bce49cdc541566b67711d6d8a912654a44cac84ea8297f673f)
(k 8 11 0x5c860a9c29d825cc1e8e34ea3c1d77210bb508a9224bb12154b054e2dca30ee4352135a9d733f1825a5525c92f2a618b699bdc5220ecb8a0ac510760aac83922b95d97c28d6739462a0e25ed217262e3c3d95773a6c3672564518bb5a8892d5833d21b3920a279761225dad42e496a3d886655228d733dc6ece7f6309f9c53727e13a8e946e28290da697d52334c529a534ee6089c85fa6c356abb50851cfc868a39fc743f8d6214a93baed72c3)))
(br 147
(k 8 13 0x1768b00da44e562b6c15554da58a728a889933e92c5488a4e0c16a8754a4d773f11a137216a8b94968e0a9da6da2657355133496281f522a8d259e7b82e46d516aa751b635a44f70489f4becf0829bc829dc4c8be458a920ad5378cf062e4299ddb627454b541794723ae4274b94885f0d6b9a287cb2a8a2357faf83711e8e573daeeb6b307d598754155256c24ea31da48545265c6b69186843dcc8696654d454727e1727b59d6d767bb2c1277136c6b489713063a2e224c6b3aa46a20d626db691ad99e08b35b1426ee635d449a86b869b75b5d9ef37)
(k 8 12 0x2d44f4bf7309149854dcd77216585f0be1225fadb2e5e13d9c9ef1d13f4d852ddcb8971b2a8f691361658e8bd265dcfd8b219bbfc18adb4366e554a4d454706b51d6b3d9f84e853acd73470d559aee4a32a912ed1d23a47429c3577510ff60d2e27275539773d03e927393a89b4c8cd2ee8b678c518b5531a359715b46b86aeea20d62eec5c4ce412d4e1527522d8b1d18a4e54235aee7b3709cd9d9a4588e83d93e7ab95986d1ac9aac222e6ecd08b9bc741aab95981d55e4593d533d628b909b45952910b31738b2586b57854a2d3675538c55ec57cfc7f98a29c9b6aa2c08d27e2cf626daab35dd1e4307)))
(br 101
(br 147
(br 89
(k 8 17 0x5155509335d24aa88b9767b00d69d1f5225d97d3217d0f8ba4e937319729293c99492eed34f10fa491e52448d14091d298cc5a4ad6e613a912e458d228eb169ecf067359265346b06960810d33995025f1a5522925f1d44088ea1b4935945229362853d8b55ac29123a175222762eb9678b908d5c9ec24cbe3ba440934889154e8eba274cfb9cfca7d0577510a92458a152c5b686b2c4359ec608b154db40cf8b3584cdcc2acce47e2d6291aa97919eb91724845cac51f8b92d1c5585a9a42256a911a28d4994964d3f3e9472ab8d0f651d22b554bdc2387b14948a4c434b69a491498a3dfd4f3daa42e55609d52aa44aae467a44f647338cf22c0cf155d3c5d234916a9962840b14b154a4c4357621f2f0f9567b2f8c51ca48b6c5d84ea45051228162a4caf85ca35760d681629ecef5b)
(k 8 14 0xd11553f99e5550d5dd454709b23d6af70f7a4822d4abb3dcb4a7ec52f845aecf72a277c5a6e18baad1c4c90da8aec9bbdcc75328eb488697c77ad94d18b5b6d8a6aef5151d8e2a45d692b52b75d51e7e2a39f534a3ddc2ecef3f4dea65255151ca3971a8a9460b1c526a2a0c5c549162258e679535040d2c72a58b35a895117b54f2e544c1d1d568f69091c68cc899bceaeca35771155c3c5ea210dcaae25fa3cfc69eaa87886b3fb30335de9c4ea1ba3458869ff479f8c518a86d5417d3b0f8bd6ee651c1a28baad821f56acf033aad8d4890d08699d22a093d6af70a3c85226084491a915889912233da44fc7731c17e7e6791d60a0523495a8771fe4099c53549aaa426521a524ca4ddfe36cb0b35225154b1726932aa2d4a53761e07721d72a53755b5d8b511787b459ea3))
(br 139
(k 7 10 0x2a34949cdc24e0f21242cf13560969549514dd35488c533e43551512a75d4d84fd729b90aec9a89b30e4ae515b9785dd8b3d1865a4d3d46ef49151a49779ed9e6a29373292c317619a17c5cb0d3b779ea3467ab624ee661a6e4b0f)
(k 8 13 0x4fc2d552c327a1775151c548b9d456b3d9fbfc09362b6e6e4e43fd264d577512cf4716aa38afad45cacc4ba8f06b1cf67f07292518c551c314b948862acc4ea558254d466a2ee9309dbbb442eea9a8d24172c12a6a3359ec3c166bb51e0e136c73441775cd453a6685c966c360cd61f2523aa884d51d60d1c156934897751b48b108e91db8d46e65ce8ebb0bb3198628e912ec488af877c193d531d49b167e5445c6a3831165c4bba8a8d5310d1ff1d498c50c1bfd271d043e0ee6bba8a7b3f1367f8a8a6cff318a9862c367e9b153a898218c9957e7eff499674783883cf451ed2838d104cd160ec5cca2c4f69e7f81565cc1e7b4f59986c12d2166ab2e60f5187c844d44eb3c33e938b87955093486ab512aaa4bdc5556348a3a26b55a39ef739f8a95eca8a453929e2a2b561bdc598b3a4c3eb72f)))
(br 143
(br 89
(k 7 12 0x5a4628f24354da8ce46a890b56a20b8db6b73918fb9a0a15ef73f5484b13a7b13a775b84982a4be7509dcc9c81f24e7e812ab0562d3c2e63a2a4931ddcac32da545222149d6045c8b9caa44123515cc767e7285158a6adb409a9d5b5aa12233e7e1b5b1468683aaa433a458a18c3d9d53ab99ca6c8e8c52ec55727872aa5da74e5a28d51a26a8912ed735d2aa8ea067f27)
(k 8 14 0x34ecfcdc2eca9939134d09b17ea25a58f93cfc4fd230723a5ce6e31c5a98b739c8b885f0bef65ec86dc489b9ce6b6173629cb6d27351153548bb82945aec9e9a5653941429ca6812d226f839cdcc20a6fd53b999c4e58a2c5025f4ddec1362fe655226d8ba989b0c74da24315025fb9d444142fa05531ca1537f8ee0d37279f8bb0a75489d356a33f16a4342773e872e34f62886b17073983a4c5d92717309b5ce0e73070d593cfcda1a2b72d44e5364e84b53ae40d2a12e4ee29f731aa08f3fc5e3d4ebb3d891474438d52db6f4d96f69c5ca1cb79aa9bb9ce42e672938b723c7f4d8bc2de7e6892c439273b813a5aa1ea2b90879fb554ebb44a8c9b89bb167216d86ce4729eeb60a99bbdc16a7bd18c51525f2e6db39a68475525f05f9b91d5ca6c8e97609b5c97e82137629caa9176b93dd467ec3))
(k 8 15 0x5596d5762e166b93ad544fe6e17386c845094659cfe0e484d1cde2e534bf1aa0b5c1cfe9eb39382e66a9bc5c415465f82e51b1728b6d1ab0501ee2eb94e8c19ed6a3540a29d3dae5535d59c9eb6bb024e429adcc4766e9b9f89bce404ca46e65f4991d9fc860e0cdb8cdc5d96daac862e27e82acc5f9495a5373793804d91db997d229353cfcbf96647424ee33790c1c5ce6e4dc9bdb4cd90c5c02a6e2914dcdcbf49882d3d6727a88a71229ba6b170c18a90be81b1a45361ed7e13a3d886d454549a450559c9eb6c50315271d2aa5d85ddce3aa79f854d51c4c84c1859a5e4218a978ecfe0e2f3213062a2aec1e42bb8bcf424b174d92f5395330e6e15b4c99321b5b62cbd66f7))))
(br 169
(br 109
(br 143
(k 8 13 0x59d3d2f21a2269a3162a90cdc4998e29d79698a96a9515354f628234bf735f5733f15222a90ad299242a96293f0c52767f4513d9fc85722428a91c9d26aa28998a85c9b4aeaa642d3027702a95a6babccfcea2a49fae4485a69fd94909799fdfd23550b8b166e5057126b05598b907769ad415b2faaf122460aa0a2434eba314d582ace4e28499152c714fb8a0a9d06f21d3a2e65f2cce6b50b9abaa9b88aeaa60ad505f21f4e27a5f13a29cb346df6e22d49ed44b9d169ab99f9692c459a64b48832cc9d4cb162abb1625485497c5496eb36185f30c53add9a284891664dd3fb4a649faa58ae5)
(k 8 13 0xcb1973db993da7c840b969acd7725053d9ac52ab1518b53d4261cf64256cb8a9e4b071762a230c666e3739ecfe4257c62dc5258a8b8aa24e49ce24c39e8cd2d4b8b162b218384698a2367e3162b217bcdc9e82cc9162d562a27ec50ea1d4316ab7d4cc56e208362a9c9fa2acb0b74c8a965853d327362acdef2f0a4b16a258c5758758cfe49d562a7b822526cb2cc57566f7a784e60b3f14d63dc414241aec11b4dd1b15135127ef714da48b5ce85dad4d1aa8a487f9f2928162c566e2045dc1420505c6a341373762b342e5775d20a659362ec4d97226c939c93982b169a6d024672550919cc15762ec24672b4b15062aa21a5f1a618747379cb15361162a5062d526c565a2428b554e42a4919cc158a28a750a22aab93a8aad15394cd74549225a9ab055dacc62937b89ca15d9f9899ba24a49025e6ba99aac56b727))
(br 143
(br 93
(k 6 10 0x598ab534f33d3dc598e514eb3dc9720da8b2e407d2fe7d16a7558aea1a624992e67a41062717a39ba7e624992e4a99e93ee321182868d5132a708693d064fcbe4fd4fa3548a50e69908d54b556705)
(k 8 12 0x24c879caa7cf97c72b0c7b862c14834994628d672716e4956630482accbe17eee2cc3056779b193521f9f18a5b862c1567271cac3ad853b44c3024526a7908a743da2c10448eea9618a953a82c5c5a2c2423c99a994173e56cd531454a8a90ae4344a95c8414ba672b66f59d1cea242c51559f8a35489990ae5062cc6682face0b3f1724ca0a3342cf72994168eb8c85222e22d60b2105aa960a4cb4418ad1828b917325468a2d6cb94cace1e9b0a94d89b3f8ad983270b94d969cf97393c846888f4164e26c4de7c92c9e43473a90d2cc14e59b06d283c852226c5060e29d16225532117228e899388922c7f27ba356cbe17c7313d59f164b5395b454b94db446089e879ba97d3a24e8f44839e7d6353ace1eab))
(br 147
(k 7 12 0x28e7ba3c7bdaca3a6c7baac6a8d51a4c13c8ba7b9554960abb16549a8e24d478a89921c55583055d9ee2cd1522a93121a48a48b38aa3f3f4721a21d9722a7790aecf7c5b2c7b860c1576414e50a966d244154b0d6290d152d510f43854ce44d6d22d4919cc360a1b59ac50cd68c5536099aa84f62cbc869826a93918d9cd558b053dd675b21a54460aca4e6b6cd6282936366b445d8bb55527218a9ef37)
(k 8 12 0x20ab35de2e7e22a68d1e0e055e2c9b53b445582ba8acf716ab3ca0ab387c944f4c5a9ece33445966c13445c996c528227b6b62eae62e1ea783862cde294bebb28e1526f11c5fb9b2c65832d3657b168e1229b5aca3b2d4f079f87f2d6cb0b54d99616a9b32d27150a96284fdcd476584c97536bb1554e4bdd1d8a0bba4b7ba3a727d8ac1cf79bc8456e7e151adcfc56e7ecb62865b4431506264c13aace2a0315a3154d967671594d8871724e58a9b68845cf4ff139544de274c52fa6d675b879ef2f))))
(br 147
(br 89
(k 8 15 0x1aaab1454d5562ee2e8d09155a2e4e48bd14db6d1ee155a2a72b95dc342767e244990489df061debe276fab9a285a58a912922767eb5456e2132c57289112272cd4526bf4512245e8a08dc6a469389aa833ad45c9aa9d3dc86932c505ad457250848ae4ea2e43de7d32bb9c9ac2ab51a48beb14a4c5445f1a4ed467e2935f2d617da4b16bf55a296b554c59ca045089cd3447e738358d5228d9113917e3ea129ab56988adc56308ba75722656a122b92d5a627552bb176e5be868ce51522e17d322a5aabbb48ff1d49909134e3e8a899354b8a2eb95decc2e66b63aad74356aa514d55d8a9153354e58b05)
(br 105
(k 7 12 0x9cc34a2bb3442893ab913e1426b5db141d572272a90434f9728162a0c17ca30be5da4d6a09144b54144f62eceeb55b9454e5a20cd534bea90aa82aed8a274ab28c55854d359b3daed731f09ca25720f621a5f19d1291454f75a9452746d1393a8a20f66b33a445f5222491211f418be3392466a44f64d54536aa4525392939f2a85c99cd682ad58a9b)
(k 8 12 0xa4a6ec51362dd8ae518a0fe5b97ec5bd85b97ec545ce41ad720a89d4f6b91422aa0ac59baec27305369725589ca0ac55b83aaa22941576454548ab90d02c54d937204b90d18aaad9763292665519b83f8b5bd85a9ed7ec59c80aab5509dc1edaabf5d82d692c513f6297f1f1969f0a4b2ca2b462a2d4bf8f87b354ff2bf4562d572613982aec5da0c8a93721ab505f54a058a9b0b58a89904e4db3754c158acbb1a4c0ea829dd762ecc1cfc6a9ec9f87760e72898f8bb2c6cd1374fb462aa3)))
(br 143
(br 156
(br 97
(k 6 7 0x5445ca345a9524d45ad45734d0cd20d42274a320c5485ad453abb5ca1c3f850b34832ec4eb96da99)
(k 8 12 0x22c1fd725593f22d6e5fdec16f4f628915157728b4f5d8bb0895c98a3fa6c24a5f4fbddccb696d458b52ac3dafef614ec517eba84d9274f7b050c349d62aeee6930b7a1eaa2e4389def62e34f5b8b716e13a11d12b94ddec355736dc18a713553a1c5ca6c5d8a75a843b55727b041ae453aed0e2e53689b9a8c2443c8cf731587934e67bd8a95d8a8d341b4912f9d45158a5c83c97ef699bb8b6a84434752aee7511aaa2aa4c5122bd946b7a796d0ee2fdec28d4513b0daaecc1d4ce354be0ea6f518249a713bb35c99c317665fbddcd36b309b9d45068a1de6e99bd90d0b94370f4d17b48826b4dd3e1e8a752f9692aa750ce2e6da9905caaa750ee33a66f77716a0ce2facc5ee5ec1ae2b93a85a99ab94c83f8599accf7b55ecd36d3))
(k 7 12 0x44cdd0d09972d1472a8a3965e34472a6469b06c58aaa753661da66f1506b07e834d8236e29b2f8a2d95591a95668a5151b7d0e5a2ae255682083acd171a515713945653755bea745bb36f62e4ac8872b261c5efa8d3345e5125c8c0dc6aa17371414bed65769da884eda4246ba66ae4549722e58672d14728b9b8d3e6b3f))
(k 8 11 0x2e6142b95d82d572bb395ff250bb177073de4b37151aa9322a2c5b889ed8c449975b533558a95705ad6fcab4d3b5519a68c56724343fc4cd8d4e5f44cbfd0d59b1455946314a959b2c46854b2c86acd32c37bcbc7b8e50316fa9daaa7b2f0b5628bb4c88d2c6aaa6ed3378a8aad7d510c5aeebe11abba8c94316824f6e22bd73af82a70755a8cdcb48ab955b4aa53a5455d5c8c9aee8a2cc5150737b1cd67f17))))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 112 238 (0x88100000000000000000000000000, 0x110111140310000000000000000000000000000) :=
  (br 156
(br 138
(br 142
(k 8 13 0x14ea30205a77f2f773a8b6e3f6f0a6b6d8a485a73326e2f76123eb0845dc66edb6285eec31f0db8f88b62cdda7231715e58a34e9e5ad3ba48b3a0571a897147d671a6a8de459ed6545b62f45c69e751516d8b6b5093ceb0b41bda06c22f65449dd5f664ed2f25eb5b5a6c4493a2cd0222c9b52b140d74f4585051675b5a76b7639571a74f1215a85e96ad3126b73e8275a6bd2dcd77907d28275698a7ded6b5bacca684deac93a88b7a7d9dfe5ec3eadc616f6a6c7cb38bda2ca6b6c8229eaba2c6269b672db166f131711b69ed249ee751e4f45c6a31327f49bc9515353f09b5f83fd362749628c51379ea6c2a2939edcc6d8db4f4fe26e93bd8775fd3d5ad8d330c4cde9aa8c4ecf1b)
(br 94
(br 160
(k 7 13 0x1331b6225a7230a99fe2623f1329c47db6895b88fc4ca2a1adb62897a845a8ad9fc51894aa8121a44c7636c899475a9d23e56d136f6c286923a99e42c3130cf1f3f8831642c906514ea64bba3e48ea62271f86a25a785113a891348c3fa656e4ec48d3b5b0418b286a74136fe914c89d3cb6d8abf266bb899b4e0e0e22c8db69cec4eda7338f847ce77b314ada6e2b73b8fb4e476f)
(br 184
(k 8 12 0xbf8daac46c5fad4b2db1121124893adb2c88daad426e90d4f4dd38d44459ba2cc8350895aacdb3f846ed2509fc45838a46d27524841a9d3216935acc47d23b491f5ab6d12b709d2463d6db1427cfa5289f0c2a53a89ed150f4e83eaaca521e1c4ea9d2497b1ff0f448308db1da744e847a75b64347d66946d20d73d334408494e8c127412964eb4507d8990e66c3c44e3644c86236ff51cb244e3e7f0814ea8d421c44f9f44089f3e96410f0f2481d4f4b29d0cd8786b15ecd13adb2c8a10b72cdb6a533a256ad3)
(br 166
(k 8 11 0xab28c8da26a12d55f2362256a28d42b731427e36434ce224b50c23aa8421d422849f449e6de10d509ad473eb4c0831cc6cdb5b8b50ce3a92423cb3872898d8919e41d4bf45a65106da256e1f43e9e489698db23650adc508f228512d31c8599e58a991b62aca30f2b5a882366daa8a73cb6d8a0927d26427d9a19d6a891b6a384d2f699a25692d6de1691bcfeff3e9e5a611244cde0e469a26890bc6c4eed2aac7d6f89)
(k 8 11 0x3cb6c89aae1bd6a44dba0d45d4092b11f0deb53747389047a3e796da04ff511563fc5fa04a3918409bab389891d5423e8933922b56dadc8981dd6f0f9d91fa388109f3c90c4f9bdfe0f250a0c36d1391b0a0df53b78ec516262859a514e81c503551444e852c843f93a81508e45bc72074a250897a26b3337a5226a9a8502793a88fced2311fa3cdc103234ef1a43d2337d4c6da5e51ca267456e664845b8d27651d5390a5e6fc497f284b540bfd12d3))))
(br 160
(br 76
(k 8 12 0x23edb075869ba5fc4ef69b08fd6cdb2ce461853a90d53a6c519ac25aa335d6c47d9a6e9535ac8fd6e1b891361533aa2e1a58435a1a9b06d3b9471f6686b6edee26b7096c7e4647c1ad89ad82dddd1fbda4c669022b7b32a76b86a6e262452d0339e49189c34a988b86a5a9d15389889a0c9153b35b6c52e2918a232c7520d2618a792e63588fdcc9be26de5da689d5a4629534ec3e5a32d4f08f32e473725ac2c4c1d5820d7235bc7d9ad3)
(br 82
(k 8 12 0xadc4cdb2aa47d230ea29b98dba38b324889a6cc50a336ea6d32ca4c316c248ea6bf23ea986d926b37f9912cf8918a59e3e3f9b891d4c17f13bd853891679baa7732e88fa6c2471222d1f28492b71134dcc72cb14db4d0a68d3bb88b0ced3cac7c9bd4db606d62964b891f4bef25b9a6490164db8997d36270d0c7adac218f13b3a1a18aa8c4ea61c444d8a674cedfdad389652e43553a388fb6c8fc8c2e35bcb820dc595a8c4d032d)
(k 8 12 0x36cbc869eb4899d459dfe36d13a9974b2247533ce1448c4dc4ef648c5ec639d6a313ad83bad4b36da4c6d8a8b6e2617646bf0bf8abadc7c91cdda605f48c7db61d454d125fcec5f8c549892143ad44dc626cd05a95643c7db65ec26ef7951876989b0eb61bde141275bca94f10f5bc2c7e270d0b569889b148f981898d327713c2ad42c647d5fc0b4d6bad22834eb616a7434d5f2a751adad72a0bcc4ea22a659c3da69d05969953a8ad4bb2d)))
(br 166
(br 76
(k 7 12 0x28f1b5f96617f1baf850c4d2b1971bb6a6c0f27566862545b49d55e04ddbc4d3a8fa7959866af67f51446ea73360b4c2f76989891af6afd6d131c967557121237fd5436a86da44ca3cdc918a335a8e392aa50db4b3844d3736dc4ab1489bc8eab890b90d554869fe9724747bfadca9a8a8d88de3c3cb6e5e34cdb1a69e93d50c6e8e4dc29d9adb13ed32a6a2ace46c5)
(br 184
(k 7 10 0xfa610c2369440fad34986d1f4feb50c286863decb53ea842891b30aa32d11b5b4da1b4a14b58a590b75456a2d2611b632ad42dcd35a8b61a2d236d6b3d1e97b31451ad4fa8912d5f913524830b5a8b6d3606da24ceb569848c4c899b459d2436a0c8fa1adb5b844d430d113969f49108b4b6266d9b58a49)
(k 8 12 0x544ff2764ddb662c8cb7a477326e555fe546771b12327b1b5f9ee23e86ad5b74722646cbf558b544cf769886b6c89b4c8da6ef62b71b3febe2367d16ea38b58da245b8744d96e34caadec557035f8d8186369b2dc5ab4e8e39e8944628ba11b5f96a9b1263eb4c29c7f36847d366d194ea3eadca20dbaab14b209a2895f36d36194515b84399da6b5448328b72fe7f369448689bc8cff1f86d0da5126691a4c523fd231ffd10b73f8dbc687fbdf063755046cda9b498db136b708733b4d12224c71129b3fad47389)))
(k 7 9 0x11e8fad49dd54226395a92baaabe7f2e244ca24aeaa15f8792c0e459925b6675aa6ca88b3b48b7a0424f125daa84b27d6ad3091d54206aab32856e2572f1ff3b2d4a14d87f34c2fd1e59ad44acb39796f91d553b6d)))))
(br 134
(br 143
(br 137
(k 8 13 0x26ca29aa22cb716a59ace146a82a6f6674b6b35b0b3dce36237731e7134d1432dc2f4f6d3ad89d4b4d501d5369dae8b750eb7b736836a8b7906d28d16b71664ed0d322cccc96b26f0f2119a099adaccf38914ad3628b35dd691675b18a5aea39f2eead8a5488b617b5ba2827569c1a442dd12529670b7b6dd04536360f6a329a93ad8a91168d8bf7f1633131b3a99e7b0be2954ed30f62ff7129e7bb58488ea5fadacc5365eb3959a18cf18d3c99a75ada6d8a09117a9dbdd6c4e85a4eb7148acc3f8c692f4edc522a56dcd459963163288f37b4d89b097a751a27682a52e297acf0a56430e2c2ace66837b4d9b7432f609da0deee2c3d3eee18b6b06b3fd2c6de245feb2b5d469b1d)
(br 141
(k 7 9 0x13734cca8cad8eb269d6c26c62d8f134d09bad862a6e6e53522137b4d34ea18c2a7125356c19d326a8c4a9cb9a6a6ec636cadb5426cb22c6ab5ed6687472b66994d19a97b4d8a2ee66b4e0e287071713f97148a95b735)
(k 8 12 0x26aa6dac5365f6326b431b3398b73169e3dc4c97c7bb9a4cae5369a89b1635cd34c4a6a2b375bdd6e5eb303b2cd562ac4dd6e8209b2c973599a94d136a7d045295b62a0f359594d29ac5183d98add3d8b4129a20e9fa9e9e5441e5465456bb1b1c7696d326a838b334e9a2a3732a2a334c2828ed3d4eb30d3a0da421c2d6e34f8e8d354683072e6067b9ad73f4da58a5141275664d541b49511468723a4ed3e0eb9093e1449ddd4b37a184b54ec51425bacd4305ef3f7329ad34d9a50b362e7ccfae77ba7cbc136a3081c0d0c5594a5eb4cb22cc08952ad6eed31365eeef4333859dec2cca3b9d442ad4a53d7ad33034348d04468a35e82f5a77b3d8b8e342f54649a754a27493a821d6e29159cd6b6db)))
(br 123
(k 6 10 0x11b3fc8d89d65cbc8d8cb97a9405136cf48db172246ed2237695554a1672b46d1b4d1360995ccad9741)
(br 103
(k 7 10 0x11d1729b13d243478ec9c4692e504aca5f354e89a9e57a5a9210d5236a3354bd564853515b4dcbd672b0a1c74a6cbd3626aa6cbd9617baca6d4d159bdc767a2b32b24e1fd4d958b88ff2b4ecd465a9f1da889b137430a3a1c3d4f04e8f3674dcaca7861126a9abe4e12759cad3b3524e2358e9a8bd9ac5b499274d54643c316b23166a792825ee6a9d4dcbeb713)
(br 98
(k 8 14 0x41d4f4b4f55b0a1d2e3a8790795a4e4767a05943cd44395357cac4ad2fa0c3d27adb4c4d6563068d8e869caeb614e3fc744ccb68e169a1d1ca68b39ad6e4edb107a583fd666a5a54d9e86b20cb3a0f5326e0ffa383d8cbbd0e8e089c193224369afe24ad8a1a7eadd7c908fe99a3d6450ca5bb8752667f1d040a5ca5afcd4469732fd6a1d41b4ead5234993cd35361374d1593f8636bea7298669d457af6b7352865dd379ec75a71b096a966a2945eae22f571c6cd4b897a5984ed048d52c76ee2b2a09fcbadc69a16b8916b7313a564b33c96a5469b1d9e8d52949931e53afe1ac69d2cc7a784db54529332db3cac598a1c3897a0a5a1d46daf426e568d9ec9693aa5b389f122d3102b393cd443d1643da62dcaf2c98e31d6f0bea0dee6a0b54114a538a795952872821688d3da6436ee615e66e5682754dcbeb713)
(k 8 12 0x46d8c6b8ec1d0f23a97859ac71d4b60edb2ee6d96953466d6d361d4911cc5b8b732cbf772bc4f89f9b86ada48db3a6d261a36dd2ca8d84b48db83cdca6889b4d9c5588949d6ec606dddd4b670f24d59b5ba9c6c5342369a6aaa4a9ade361aa20c898994dc3eb35b0c8decb544d374d978b38b59b8bd9a737a68d39fc6ca7a969b88da6d4ba6c4e3a36c56d1622c8eaa712a8c4c6a89b2c7694feb22a56912eb5a6cadfe5a5270676d3636da37470ce57edf2f17b087af6d3438d9692d29faf5fe2be22cbdc6c1377bcac3d4a0a343d06146832cb4d7b5b97d6451c5ed0e362967f898226c7dc989d2a34499a689846f1351d291359d0fd6ad54a44cab598aca5f1b9fc753b3d)))))
(br 137
(br 142
(br 143
(br 184
(k 7 11 0x5bd0c5392e0daa71aa63a95262249724c2e61e9959b04bd9b629bb53289b224751668d5c92d166dd6a93b26d8ea9137919233134dc885cdbc1d7236118934e9b374685f882750eb61182d54dc45844adcdac7a08a32cdba912762ccbdb1d3604db1d4a4ecb7d2d668d4b4a78d5b0e59b0d070a087d84b7a2e9e9bdec49b6d3bbb851d0c4cb4c5651a96dbd370ea5189da96b387d86469d)
(k 8 13 0x2dcb330e3fddcacc8cb5821c9dd3d65aa53c53eef510dd5ed66de182505aa3050e9d25a2f69da0ddc2768723b0cd4312b7546965e49aa745baf24d42829d9ab56c34f312b58c5a089db2d2c21d3a5ad8e1824e9ac1e58b896aa6f59c2899ac75929ed50c1a7aa3614deee31c52d8e6aadc6da7663e978910e52d8f51a6d9cac8c3a8377b0a6e48d164dd855dd3650c5496e504a1c8d66c14bed62cc5e967772872325f4d6d8db48c289231ed993ce442890230f2387ad4357320ea9db0d06775d))
(br 103
(k 7 11 0x1ab352cc53daa9ba4c1ae8618f35b3862b5435b1d26126c70c7488554edc5674b16a639232e33559cec5873617159ae4c7a589d0c72e6df359d9875dd9b0a4dbe6b3b18e5dd35a889aa44c3e154db7d2ece4ec2b2b93c93b7b978af13ad9a95599ba6ca88a8d04b5a18912d4504ea1fef29db08b2d0e6ecb)
(k 8 12 0x1232965bc4bd8d4b91acca4852d668db8846dc6469d15da68c15dece2e4ff4bc54a6ac1598b32cea19fc59c75a0b045e9966d94a1412d6cecb282b360ddd3a1834308d11ba8ef6ce167a0952770ea8dc29412b2a1cdeef830a9aed352733059a34b52084ea3432a46a5e97775358e2341be46a6cbc5de967f9b94f205711833050f0713b258c2d38b8a36de59e9ac713b83a9a5dc2f6cf59d29675349da6ab3c1ca71ba882cecf4146d370db8da6e537826116614a7fbba9a8d999231aa5ee2445a1e9913291c843c8b7a6f7148d3a8d10ea689d46ad67ac5)))
(br 154
(br 103
(br 89
(k 8 11 0xe514226d7217940af5462e44da858e7930ea298e2f48d0eb235045e91b715c820a343c91b2340a441bc6a8e4f6123492bd3615bb08e43ad0441dc44ccfa4196114441dc4c2d04ea0f6834cd1bb52a8a1a44315223ea945bed6a9961744a213c79a0883b89d44187b4acfa56cf2d5ae8a121e48904a0882a30239068214aa3968259549b50924c893b50441a868a234dea841ed1aa085550e7482391224d9532476fce8999456f97848b14a495e9bad9e5029d)
(k 7 11 0x2754ac50d55084bd2d4ac10c54086ab14f60c56aa44d6af09d0614893ad52955e2a257a44409655e5aa7914e41849a2a757aa308d1032d2e29d13aa1a0d7214540a744ea958a29a6e8dd48ae42c9415c4c69d0519653a2752f0fad3acab7f4522d50fa9685bcd53ca4454c63b7a8d3a8157a6c0514e9c54a07951a04b3871a1a757a266591364cd3f6709f99d0d72cb))
(br 123
(k 5 8 0x872662755e931535151b5f94d28b7159a3454c51dbd3a266b37f899afe36a518228eb628e4681)
(br 98
(k 8 13 0x2946098925d4a9308d276e2b318252cbf5293608d48dc56631c32a5a8709dd657120a3434d0e9d83ca1c96ceef28132240af53b6f0b341e762cd7a3050720ea120e5ed4b60a1ea24ecbd0532cc9b52b1c6685b4393648d6681add4c195522a5693e99a5040b2874ea8502142911bd5081c73b85a0a757a13aa109d53869a449d598e51b4517a3c91a236b24ecbd4084994a5e91a0925a4697b5909f26e765ea04a611b4d2f42751aa697b592054241cbd1450579d527530f2a28a766a36e696d34731b13a29cbe2675b53c53c7cf60ff3b21d4a096e9d828705b4d4989d91a21eff5b47c54a953647d4d0794684b5029d31846a747f3b0f243d454eaf566d5)
(k 8 12 0x1833b53446af417a97304d76717a698bd6da8434d1aa687f9e4c15eacc2e6510a1a2e24598c150e355119a52f1379a6a4c2e6b6102d360811ece4b88d25cd6b905f69b073a15bb5e458d1673571a10e75c8859dbcb2d9f72512e66458db798d6144fdcecf5930a3c856d678d5088728722819d8b32df07081bcddc358839aece34ca350dcc1d6de16651d6cacc1e8b4b0cee14bbde6c241c2ce168b415ea745b95b4ed4e56ca2aa2538bd4eced46051add352613abd182a707bada765387b4ea8c3551aa690f5e87b2d33b4eacc11b5f86b63dce9a9399817e53dce671b13a234bda29ab5b1452454f230935485f97b1b488bd0ea934ea94488d54993312646d14a08bd25e499d6e2914eacdb71f))))
(br 144
(k 8 12 0x47ccf27a99062ccca786de1ebb1f9d95d05766e752658a2bcc167cf64789067e255d2f4c4869e24a62d3893fa96760bd2658962b543558a288c518ad5c494c4f51a5ed1647651267b8a29ccd533cf791899b3c2d37587c7c236da2e51b23e99b1d4a5ea24b4a3e7b96d67d945988dc2a466d48da641e6bad5b4b1677592da5e8d55158a19b6526f6d24e7f8cf2f66f5d9993713ba28cf9b9b4a2b3452b745ad665e5ba1b6d5bbaf63f41)
(k 8 12 0xb32869d61c50d3a21e665ed6450c34ecf3347d3a34c8f943ada76ca23f591434aeb29d04e9d63f655e846987a1b3c26ef636e871f6acec34c4f6a7434e91f1434e99e8fd6eca2b269a869d286cf0276e2b3a19456dc7d7a2cc47cc74323eb76ac8c4e89da18b3a75272cf43b295309d5297b59a880db5b6edc45b893ba8bd6dd9e3f41099918a4a0446a4eb327743679238f88fa7a1ad6f62d6cc6ada2959f3bb88a8b3c19f81b38c719f0fb8d6cb896f54eba2dc8fb4cc54089eacd1f315322aec56ac8c7b8c559c26d6662d6cf7b68ab98ec5a8ceeb22f2b92b6d511b8f91b62cbc36d8a1ab5b91c9c978bcdc4ca2b2b8cbd1b51a68a527443d374314a14a814eea61949d4ec43d9e6d6d26b6ab1427753628c50c74ee642750262d4d4b51087a753252ca8d6c40a958e1274096752a76c258462d9c4e98b5d6ac7e832d))))
(br 135
(br 103
(k 8 12 0x1aa8b10653a7435ad44ee864d66626a5d2b22e4c19a9e6a6ab2cead8b3ab72f2e82589dcd4f69d5188d51c979561571fa8cd4f231eacd0426eb33b151979bd13ad3b544ceb297d4cf335958a5cd44eb141e9cc998ad9e4969ac1cd6fcda6a8b4698b3b27a9dab72791acc4beb24b6821ae3a2ccbd17a2ce5a79121296b24b6824cd439aaac4d4d6292a1cd4f2b9b78b31e423566a30a313b415a84ea8c9a9e566811519d96799a86ab25e11b353c87526a8d35ae6c25045ec8491a8628d3a60cd68acb)
(br 98
(k 6 9 0x52cd452e6a153b496f214d6563044ca74794f4ada4f2f30e355822649da9d4745c8646b30a9a96ca20443a94a2c86821230f246a66436146e3a20e20582cd28e276a78fc8495cbe6ad3)
(br 143
(k 7 10 0x50c4ee8613b43b8a6aa304e9eccd9a85ccee8646c83ae4b4cce56ab2d2a0a6a2cf1d0790ab3ca76b3359993b04ed3b353cd649dd2c95cf646b325651c55cceee4d866b06765645ed049ddbc26d3bacc6d1217aab03d56e46b323b3d0c155b3426a799da8d3a26c95d3c26ab35199a90ced4ed3)
(k 8 14 0xb3c4e0ed32b1a7532be56d775ed6426ca1b2cd3add1c20d666991b21c65bfe8723256132b391ae22374716669c8eb32d065d6b4391c7452d5b2ad662cd4748eca2f50711ba8ddd230c65ebfeb250c1b59608d55d3d66146cb06aeb28d55aceef678e8bd18251b4c2e7239d891dbc41d47455eb2cac8bda588d28e8a60a5eb306b959964ac2f9ed2f035a369eb492511b4fbbd2d660a7ace96752a72b1422859b1b83aae6b3312152d66137538d9252434f26d1b169a7ab73b69883cee464ad1b6bc95a8f6916656469d9e8e5665b5b0adb4d0e152cb7fc8e7a1669d28e4adff651515ea0e919ff590a7ebc54e16cf1d15f4ec9d93b43b05a61ad4f0ff95da4284f2a591b66c1d562bf4f0a691ced96008f409557ac1167b2aacf35916f2dfa757e9e9dd2d2f59cd666a7))))
(br 131
(br 143
(k 8 14 0x1230bd69d04286a334e461675997160ee74b4ec4493b436dc7426b33051dc541a7d2da6059ae4a8a9e9f1d151a0d0c21c51af45faac51ae66b5b6d826a9d51d6d4b0a3051cd53a87adb6e476f0ab2f73b9a8ada773513358eb256676a5ace4626b330ab50e6a91dec17a91518a7cd59b5b29f4b698439415985ee3a87b9d2c2f773a88cfa7f739acec5065a146b90a3919a69d9ad6c21cfe4d6b7436dd84297419085eb3edb15b4cd7b4109ddcd43286bd051d6c4eceee6a1a35b60c55e8a746b6e478717ab393366966c11330ab30edb2fd6eee56e9ed39ad142acd31a667aca9a9d8bf02fcea2fd233b399774ee861726305fcfcae66ab28e2ac6d92136ceaa7bbb4e6b1b)
(br 103
(k 6 9 0x14b2ae4295acc2e4b2518d628d6628cb39674b8e93590b2c9d81e9e696172af909210b9277669dcd5964eca5a77430a2ced7a1034b57cd54723)
(br 98
(k 8 12 0x48c4ec8191d8448e434504e8f323a5847d2d334ae42a70bd1452455f4b3366a164087ad966b24cc10287a2a375ba5cd64646cb0a6ea391b586a34b8e9414d45164615e8fa589bc8e576526e4dc5eabe964dc53ddcaf8dd1e42d329a11b59143c4d1e6a03ca754e27625d7a9dadcd6460a6a2c8c5dd4f538acd84fe2f68b47909430815ad845acdc4eec21fc4893b5a94e375116153829c6c4eca7613fd1e3adb)
(k 8 12 0x11b23b73237232462be36d32c246c57d2da61a627ae7610acdb51a54e6abd6d8a5b4c9a935584465eb6ef28f2b626adb11a66b4e4217adb34c235b6235a79d92a843684d4921d4913cc96964741b4b5469a7256d92352e42b3040b2d8252d4d6994d49828eb625cada8cb3a597765af4586ef3b4e85ea7424c2755f5355afcaa9a65593b15ed3142ab4eb3636544d31a6bd08d3753a16141850cdc57a467fe14b2d35ed64ac85e9e54bce83caad4217b4b59848982ab498c10bf658c159cec614a115ea7d9da630566bd0b7d2d6636e8d52c438a2236b369b3aad3b35928549a759504234c2ade53f72755591b5ecd42ada60a946aac99ac8d3a08a998d468b4aa6c12cceaab9aa4e4333))))
(k 7 11 0x4ce5759246334db5392b2d291cf42cf43b4a667929eb26ac94334566be564db4ed0c2b2a76694d6dcae667bcd42c7678d849b2c52ecf1b48c50d678d9439f8b591a767a12160acc4949ed4566ab52c6dcdc52e6ac294b574db49d0e671d))))))
(br 164
(br 138
(br 142
(br 76
(k 6 9 0xd30794866f2b14690823d97479e865cf5fe2fc60eaaa3242d39bc8c246915f8dd9ec6c18b719b9233fc3166fa53c859c8c3ba7aff0abcf58b37a089f1dccf13a9ba8e5b13)
(br 52
(k 8 14 0xbd1225ae2c16b576db141ba554a8c72dcb348844ea2c70c5b1cdc24cfa244d662c6d6a2541bcca9113627b1bb398ab538895244c71a6bd0a75e85aa4c5e9fcfa4ec9dc4c8dcacd78b18e5e85e9fcfa17a9118e8dad4d7790498ff378d86396a9b2de77671376d8cf16b3d89b14938924e9191bb39410ab95a462e69b8dad44a91b5a9e67a184911361f46b5ba5435863ad4fa3333d0d58a7f89d3418b376d8cb5ccb398b379e857e6f678989386b5a9135be2c69a4eb3053cddb6c591d844accb0b544ace7a49cd314a59b172b31659c8e422d47d59cb313d05a7b49b1626c1)
(br 36
(br 64
(k 7 11 0xb525a5ae2c6db14274bbad5b7551b62d62618adb07d0fec56d92efe1b6898b78dcdc2df7f6dcecee4dc53adf3b518db16f2b07f24e36bf93e24137679b857e6f678985ba4f8b31647611275f85393749e5626c1)
(k 8 12 0x28cb512a5a94448c35c4d2b4118a44e82c116e2d4c52dc7a274fe608a7136b50d63eadd2a24edb24e5ce7b1b0db4f5072b55e240b7eb5b755b8862d675aaab712df41608d344c55a4e431be9a24eb1cdc4decf13127c598b23b094734c93a0edb13b157375cce669c6cb19373174769cac57d3b8d8c59bc4f12bd22e8da260ff2728eaa584af9a62c3272c2bcb4f72510fe44cce1829d418d349ee6305a5106714b92d1b755183a58ddc434c9d305552889d328608f48d95646ee224d824b09b4499e675ae24fa36cd326e63cac69c8c6da4e2fe7b1b478d319f1309d28b12144fe1234d62561b8b6d8aa5))
(k 8 11 0x1fc36d6a18b372d4a248e8246cb08a337e2d670fec5c49c459855e2da6c118a49d6a026b172b1360a0446c8d9fcab5a85a9b68f11b5ab145f849c6d6a7f095a6d3a27a9b5aaaf122acb3609742740e6ab1ead6a2528a8b2c1eb6c62c4d7a0919dadc89b145b9fc0aab735a544f6564f636ab2e83083431527218debd065c480ff8932a454a1811856e6b4a98a5da684e82489d042cc9a4f513b8913a0af41679589a058289))))
(br 160
(br 76
(k 8 12 0x1ca87ced131624d92d89d7c2a72d898ff13751d541ba81a98396f6937face46b7226336a643c87a3ca3a1f619989d3949311e5999e4644c2ac8f87af243ece59e5cca859c3d4ba596b4c247472270fc583585fa450f3975e20c5fa4716cb4787f8915cea6cb08f26ccbc289b126cb488c291d0737aa8ff25a376eaa6d4c3492d329136d86724ef632cdbd78276c6831ba9112d4ec3f176159c9c5893db08add86662444dd8c96c3e265849b09a4eacc20d3aa50f24eaf5a61273fa0c9e95396889ac4a7668b34ea7c48efe8ba45b6c5)
(br 94
(k 7 11 0x1272ccc524e9194d5a48994ac1b1a0c23d2a52a7c4cede2d2b1a9c3c8b8fe62a444cd230b3928a7d1eeb2745ea636c36d8a48eab8545e6e18b172670fb7a249192318ab0a0ec61835da386f70b531a76f8798b59c0cb91e2d1e14d58d4ca3d85672728e87b17522c6a3d846f489e454e4e9188b97f274895312569dbe1e49)
(k 8 13 0x5d444c62c8f2ab2a7489889c9eea4cd23c4974478c1b290f55430b1387aaa6b1a68fde925277cf31c44e4e9bd6b3428d2791b74c592318363418586c6792276b044d82c5cb913afd6d3e0afd9ea6d348c93abf1387cb44b4aba9a662c32733e4618b3316665c8c18acdc29535865b1387838c841758a6e892862e069a6522ea69691e921aa9759a891662275fb39e53e72ac44ec99aacba16e62dc4227993050649c6f48d8e9a163418ccdd4ccc961e6d19689b067a3326d226c19680f52d92c3c2df120fe5b8725da6a44938899fd8ac486291f3d3885994747cf64a9d448d32442469b551362bacb938b510f9eb05a68f2e2b0891a6b4a49c87cf54dc4acc92a5)))
(br 166
(br 76
(k 7 11 0x15f0fed3156ccc9d6d1223fb1451d064f86f28e95a6d222c4b372f4420c9fcf93344d2272d842ae56b39660522eb34b39ca953c9234ad5f49c2ce469592b8d9a5710cd348e52e8a21b67fa9cf27f62da48da469981b452cd95823cab2eb353e0ff48c2398a292eb35060de4da3cab0a4668fa490c537995235507f30347af9810e5c5af279939470f266a0c8999a9f3955f2ae3fc9d8b2d)
(k 8 13 0x34d12ab24e99bfc1e58a0a228e7fc49e40361095e244fb1448d693cc9cfa34c95b143153f270792d70e126ab894490c28f2b699374ad8a24a95b4cc5c48a31a659a6e2cd234dc72b518b695564e6f18a5a5239e8616d8610512d4fb3d0fb13051b496a1fdb68999e56226c5062dc5893eb05063124d0b7c49752244cdb1476d99c699b619c5ce269fb8984378197125d63a45122d447a54488b54fa8c18b6948899bfec64ee571334a9449e669186b1968f554c58d8c52aa36d8ad89452d116448f27d16d4d91b54e4e36cb3629379191ba399e562d446cc55ada40fb670e98a6107a0c4ca891661478da6ece794f824ad25d0ca1758a79255cab1))
(br 178
(br 94
(k 8 12 0x711ac90a26511f517102485822428f277122568f2ce4a102b310238a3c33cfe7d25c3c49d2395811f275a9bb8b18249f1355a399caa893a756a6ea44288a7103371a693a7451aa859997276ea640d3b5847bf9c589aa969184a254cb7aa609337313539592c9195524b8ba399c37a456a32dba8912b6d9bd2ce4ad1e7fa88cb2eab0855b2d2b358a3b2d1f8b17548de4162ab318aab39384ceb49d887e2d67a3a47a9147c48ff62d673fe35a679)
(k 8 12 0x1fd71aa85fd571212b9099c91122c4d55321328f09969acc17f710e29124ad44c963c48bf60d553b6d03f8bb894e831cfe5be249224e608b76a7124928ad251c91122918dba39256b5d033a54795a8427285d64ec69e4fa4ac92d7c959ca9b276918b4884e5c5c9c39492394f36d4e89599c9d24ed2a243392b44ad44ad56792564786dcac65c3d138b1254f84ccfe9f394f25ad9c2a8ca43c9199d124dd32544d892713556689f09d59ccc5555645d672b065c3ec25bc8dbab1))
(k 8 12 0x969244c93a48c999692525c3c9188948e562d4615a44e925969268e670aa4e8cd1864a4b5694ca7c1f4c207f32b34b54481c6d29d4c8891020eccacd166194fe4d88f1cb6738a749249496ad27116a892d29925a5a9245b95169389125a5321c52d12b46d1e62b349231499494dd05acb49599ce24cb375a2265a8fb2d3778a4525a3e81c43d24cb4c21552ce8e6712396c3d3aa5236494aac9ea63342d2aad6e4edb127658b5698b526e91b385fc9eab1b236237b13395346cfb2ba38d8944609122d4927d0aabfd9654cb5d16570f03db49ba46d6a21f5537438a4b69449329f24e54527379ba919d85fa9caa96646cb344e5c585b6c518da3866d1f4a28ac14958d0fa49499b48895acf72ed313d4c8c15856a183adaac9e46bd)))))
(br 130
(br 98
(k 8 11 0x2b6aac5cba92dad94b4ee5f0f097ace4226c5387faa536a512dba8912a53214790a4446902b5b0ace1ed307f908356429124296c762edb2d29f947c3852afc52d0cfe2bc4f912266d2a6a3c4fa1eada9da65a48ecfca690fb4cf45a44f92e61a1848cfc49cde5e11369534ff4726a21eb50b53da7e5b5b4dc6c112d5548a895166cd41519eaa5062a5233315255cc7b891b3f88953eb6534992d4638ca225aaa94fcb6c619f2d8e8a9294a715b33c924b6ea4ca6c54712baace1f13)
(br 103
(k 7 9 0x24411292a455743024557638b85aa5aab87a34998b58b8b50da1256b4512d3c8a8cccd7afeb1d0d6aab87b2c2f446ace1e4ce8a1334950223566205970f5a8af29426d5e43d6279065ea61e8ead65b13)
(k 8 12 0x8d15248aacdb13531d3e48c4c3e91e4f94348c6c32c9f548a8acd22196a931d358d8dd27c4ca4643550cb3760e166ff92865b1d358dd1c23e360b554c6ee21675ac6e3a56ca92d61e41c419231b17a19655d2d6a25a995d49ac95670f9991d2672125a8e859cce430725a2cc55ccd964ec2caab59d4da70f11e316cb1aef2534dd04f922a56991c4f922c9a66699aece159bc8d5a8aa42fa9b3764289aac6e8ea7065c866616b432867fa6c58d33c59534ceaa18d53a1b2e36242153338bb2c0f361a88cd99ae31329a3eae225c12a57d0e8f07558cd2a41f552a50cd3587f4ccfb07658a929c54a95371b4f84caa453a0e56d371b27a12e6b1337912da8d0d4659c4cafa36374b30c659a3496da6863122cd32a99e9731bb431ba4965a7908d52a0eb5112195ba38aa6a21ba9ab34468a5a1ad44b53d38932a999b2e1eb1)))
(br 135
(br 142
(k 7 10 0xb52277718569883b4e361a721919132cf1b2762c6cb8db748d859aa643239ea9c5dc53c8c8991353b05a625f3b14ea3c8c4f53260c4d66c50ab5189ad4566156a311ab39d93b133612caa8afa5ff16ab242b39a1a8ae68618b5d13d65ae646342b8d442df4392ac35d0b0ced662cd36c71513593e15197d9d434d9511ac1de5e9b59ae626cf)
(br 154
(br 88
(k 7 11 0x999331ed8416765248b0926664cc898d788667619682359671167612ce59c9432ece5844cd5725599e4bc899b2d13b3933626aa4cc41ccf2b0f2b492f6ec94abd856649a8a74167514e8d2514276d33d031a76a3893884eccc6947b3d2774501ea941eace7a59cb36ed442ae672db0aa46e923247335192b41d562ab330ab99c1c99b7596cd)
(k 8 12 0x8d021548a95297b69054a343caf72e6245e91b71b7d4420fa521c79558b31459d8b38bae459aad1a4bcc10fa59952ab52951494c68b3a89e4a183db2d1e54545599257b332ce9d830726b4d9e36182d30cb6091359cec2cd3a2754a122b92cd1aab182182ab07291b2d1e514c159af6661829dacc60de418333928dd28f698dd9e7aa7113528b0a9429d4ac1698495156130566c5145a88aaa86cb05d46acd3a32d822f45ed1462a5a31265313455e8dd1bb514b5029d17a528a555b0492624598b3c497a32c5d1bb6140a74c109d5acc140cb4f2cf))
(br 146
(k 8 11 0xa1a765acf1560cb8b90e8f1595c8a311a5d44ace7a21c5584a90f6169a3caf956b35389b32c4d9561568d26d974312ba99134d89d5651ab367a94a194fb28b3bba9618b65a3c28c79468ad9bda6b39e865a3cb307b4b53889b2c12c6093b1349d974313a18e4e274a346acd9ebd14633ca0a8e269188bd444cd2365e2d1e2275f15325b13b8d46ce0cf35a971319e47aac8d8ff33e269b0dd97a6627d670636ea468fa38b51729d67b2e86234c3aa2a388d969e4544a892d1a28e4586ed45032714140a569b248a3ea52d09b9795d63557513ca7566b1)
(br 150
(k 8 12 0x2473d25f512468dd1c46e8f75226ad891a9e7b611239ea8e14391a8f694e891cf491d1d52992b61c4699848daa6c22cea96082a62f6d998ab4f4af95747538b357d9e57c226b354b3ed332e48d2f16717b6ccc48eda11bc6c8e7a0d38d8b4dd26e8ea713a3c936afb3d3244d230cf56e275f58d64227023145d3c83ccccc5b08a1ccccf166c56084f432b4a741c499a7a494ed84159659c4478de494e98ac1528cb143559744e97d3c849e473d4cc936158899a7422753adb1466852accb14e867cf45898acdc08654e29db48cf0dab6cf4c560dc4166c16293d266a198b7d1a61676165956a54e8853341)
(k 7 10 0x123aca64bd50412346b2f163756159cec165b4dbd7aa0cf4599533fda60ffbaa8a97acd7a13da99fe99a0b1402cd567946d65320339b4c19ed042d51a2e93d1b4924cd954a2a2266ca374e745166b95eb3c4f71251e86143176ba791664ee8775a8889cec91aea8dd1eb22474707b3da0833d4659cec152a733d672b0a2e25610870f23021c393ba8c4ecab1)))))
(br 137
(br 142
(k 6 10 0xa8a6ec560cf452f163056631351234a58b5aba461336d137b5a378960cf58a4dcb3967610c19daa34367c844bca1d2c32743b0d459f2d)
(br 114
(k 5 9 0x12517e4954d59cd446afa96a64b2846d263fd37432ce4a2e65a1264dd0cc513a398973cace6ab1)
(br 149
(k 8 14 0x4b44b86f2424ba9a91ac67a29da66b0cb60c7f5888bcd44f996b19984dcb59e27b1b0a769ccc26d6267c845386729a9f58825a9da62833d33d372d35de44b64a2ae92cb52122e9a857d6b39ab65af2f1796a74a79e9254d5571518ba4a2d7179aa745489d2a6b624a9da2ac66624227e5a8d25a9b25aa0a6b2767acc5f466d36661835129b7d5a6362cb6930e2d337baced23193bad064248d415448bcccab80d6894193eb32ea9b8b95f5386b20ca2b4c0d5be9acc69972e4d75e14776b3a7d6e5ac5)
(k 7 10 0x15b5851b09d59941a18cd4f637252d614354ecec5ad82058335a882a76bcfc5d419ecb465ab62a2cf9aa443163645d1b9989e854da58b1b2cea094d45ed3334f91b33cb398aa08cf45ed333488a0b3c9999e7d069a76824d66667acc5654d8b84db54d3a084ced68146e6ac527a544cbd6c40a6e2e2d2c50d562cf436ecf33a0845d4dadb14adb3cb5a9a5ae2f339aa7e5b63))))
(br 131
(k 8 14 0x13512d8ba6a670fe66a5a59e4a90a7c968439098d0db1ae371d0db1ae372d151132d3219bb21bc91d2372d2ee6ec86aa46d2d4840ff358d87f2aaa1ad65a12b2a5563fde454d575515f439099c928ab1fe5a1566aaa446d5f4390a7d63470ab2ce5628e8d918286af559672b2872390b3c548cf8cf57aacb395833492c191848b342ad5e9daa52b2a2a9aaa27767b4d1e36256ab1a60be8d2da5cabd57471594d6aa58d3e066daeaaab2a2b395c5c5648d4d5064d53f239689a866aa33548d9c2c5672b929413fc2f512c1159b6a827faacaa966a0caca8982658992f5a6126d31626ad445c99eacaef4355d1e4333)
(k 8 13 0x4d996958afcad8b4785895153a7ce5b394713312e5632c794f89f66ac4f7a1858ab2cb04db56d2315734ce7f2b908c1394609ba910d624ca6d4cd34dd6c1838d183811b769a38c53dd063dd374309f4b8cda68631ef4354d360c1acaaaa72d250dbab155cac4f54e28e672469f58b2e6a1673f035ae506b1c6c4e859e373f48e433d2361dd2717f8da4f47ae97746c698db6a9833fa889bb4c305672b041cfe571b27b2390b163aff))))))
(br 144
(br 172
(br 123
(k 7 9 0x2db438d846d545291b4365c5c14a224c54cace568dc34166850b9224badd0b3428ff92a356221a591a49d93b34a6c2b972304892e4e67f5287f2769b23565182428c139972890731665746ac459b153313)
(br 163
(br 135
(k 7 10 0xa55ed7241e4ad3092d0d564ecc2a0f2569a2448c5f58b5c95186d0d96cf2362cd232765d6c219cc9dd40e783c2d471648e374365ac42c2b39d841f16ab0638fceda6125b3a3e83b4e362dccb34e46a7)
(br 131
(k 8 13 0x83a8a9c50d3eb117b58abe182a715e60b3c336a6059469e4928e2cd99ac6a22f639e2c58abe872b0c545846952ab9986788d58ae52510a157517f9521e58aa795acca59838d84f8ff33ac552317050ab4fa9c528b946b3c46d3e12d514b3672ce56b1a8b2c2acb33380d34f4193ea90c6296b38295751538a89cc57f164b07fa34cd55849bfebe5e99c3fa5a66a7d6229d45256539fd8adb153608892f6498b94499e3e08f5c8971d2c226486835381266747cdc8ea9d8ad3)
(k 8 11 0xb708b4194e4bd874b5b6c525665b3ca1afe9b9374d91d2a691a7c57d69959239ba0d4f1b2825dd7a2f636143a78baae537694fe571f0c52ef41a9a86254c2c95a659d434dca197f495a71f0bd47d43bfa6ec51339b8961838b21a92d9cc997799cdd3e1833741a9e37050b3a7a6e296bd2568d951998a8ccc971d09bbd89fa24c12cea29f2664fc42ace568da0d4e32c9fcad624ac4ad2e9fb6cd30a2cad064cd2b53acd8aff)))
(br 143
(k 8 13 0x2cc448ab4bd435c8b310a5e933694feff410c150d56598c126425af5a7070aba1826d13438d820f8bda907bfd44bfd0c5c94eb329652ea2a18b7598a997286a653713256546a60a5a8d4cfe4ad43177bf90592d4d12d3a088381eaad4f5344c15c157a153b0455c1ea71b9a8b32ff13166dd08929d7a2cc31e86bfc4d9e5d436aeab36ee84a78ab506fe0d32f787bfdd752225650bdbad4423775bfa9f43ceda4a188907aa76991b0a544962c7166d589e16770f)
(br 153
(k 7 12 0x2867f8cb8dc14558a790eab65c1c32cff15665c6e0a04694ea9bc8e429d5261182429ba8983a0caf96b9b8a198a21563671a7378393f011b73a8ac60eab169a78bd83acdff2b067df686060d0ce6cb9b93702ace657e3527438d85b4c559853acea34f27f2b0c1315a7377f8609ac5e86addcd222582b322e0c16ac67673068b97f0a166ff182d522ec7bba4c8b97a3091ac514bb0825d72cba1b3e271d)
(br 103
(k 8 11 0x5896643d964750f9a90762c8c4d975624979d896a4631edb3b87887d2e3b132da9a9324fc234da9b0af89b151243c6d4aa44d2f2b26a4ee1e48e578d24689c74f36513b11d235562355d5ca1b438793517ac492f3b2825e85cb2d2e506bb93097575737b042c354a50d4b5e9539a8c70eebfd0e770f296182b9436871d8984eea652e86ab0afced1a4dacc254a5558af598ab15eb38ec1c5ca1a59852d051d4dc4e5751)
(k 8 12 0x8dc1c6d8dbb794145d260e65cd7d073fc4c2a61ccb346bfe0e574872f410f695a8c9cb50b4106275757b4b273b89cac4ba0e2bf6941d662869b8d8a712b59e0c95a77730bdb49bb4365807a859697b412bf3512e5a4dd1bacb2b8c4acebf3b89c3c27775334c120e6998299226a9247554f822d6669c8c698a759c1c9da96a29073fc4e561937fb4c4de0f2b0bd7fa1b2326f138e834e5a710969c54a31d1a591b650d378d90d31cc118e7f89a247f883d3d436d90d20b438d83cd047fa1a839c44494ac189c741129fb6c355061e54eb37f8699675f14e69a1e0e28a60e4c46da4af90f0789caea2c5))))))
(br 92
(br 88
(k 8 12 0xcb9abfc02f4f3358daac23ca7429433fb6c1fe7f4fb2e8e1ab7d2a246d9450d7a0f50b4195c1c4d87fa19664946ddbc238b27fa884d9e59e1674d9ac3c896d050ab3959cb13085598670713cd445199a4f55d3cd0c9195659b56fa4b52327a2656eb30679ea5acb25acd2a2097cc9541ea14599d67a968659467f5e9e68212e91cecab0a391b2c44ea244c89d9c9ea8f43b48b3166d514f61bcd7c558b365c1e6b0f)
(br 123
(k 4 6 0xdab50cb8b865c5c286b395c353341)
(br 103
(k 8 12 0x4d5435742a35f9ac3ca0caca18a54b879aec7450e3a50e3e4ec50d4b41879435042f95f4783aaca1936155a3c764e4ae4651c99cd4a3a360e0e73b1aaa0cae1e4744dd0413e1c1d68248d334512b6a90f4ae8211ab58e9a626b30a1c4d22304bd12260a66ca30423522399a8b5304608aaaf347ba86b0b3d0e1e83d1f723918223444aac38a5d6a6912260a663a25426d0a9913548af42a23067a97388854da9682cb)
(k 8 13 0x6d81cd56db34e0f4714183cac9d9aa1a455a2669e866a2fb4344c9695da1b4e830f1664ec59a0f4769824442bd28e3aa66ca4343cacc6990f3caac1d50aa5021554ce182b315da1b4cea99a0a24bb8d39192346c91a37550db19f42acdab2b16691c75fe2cd0d1aa48e1a0f269305671d898dd12b52d3b59859c4ec28dc8c918d5226699a8d51372da0da61e1b6234a959c75072821826b0752c225f3b773489960ace3b13998a08d383cac6a859a275134e82237534ee6b0f8f859cac8ec6c6dc8c4cd5610a8da953f6d854cac4ae671d59bfc9a8235ab51958a9d451f07f41a3db6264ab47da64cc6a89996a343aaa41d9524748396b4d6707236276b30b39dcd54169c3e8ea7))))
(br 84
(br 196
(k 8 12 0x83a26dd12324713b2b148681eb549a8dd6aac6273d086da58a247135893d27b232d24cd0d4f58a4cd512473d53bfdab2b060c8d663433b9a848cae552be197232be1c286cb9ac6c26a3db491a5151b19683cd4d56ed45620a59ac4c9a8b12654eb314ed36285987144d4a2cdaa2fe53b4e0b3b14e11e36146d08b362cee27358fc3c47c65ac61e5a5238688dc1c499071ba4958aac3161f3b9a829ea759c3c2ccea629ba29d1b072468dc35ab4709be164e28793a888f2cdfe237770b5306ee592ce261feb321a434962651b4716144cff59853e470f4792386cf54e36cd525e991ab51091cf5aa0ef5d2473d4c81eb5420cee991ab514f74a792d41de66237431aaa72877fa8c158b1d)
(br 180
(k 8 12 0x47c9eaea51087cf50d28a642267566855c3d32baac45886dacc378b386b14839bab1a383fd0f9e8869d41d5666916699a3a9c839471673d87ac6fa4f48d2265991362c36cad522644e7a226b1628d50cd8f9443aac6aa23647cb155abf07a386a8d5288b0a34d534a9c438c1529aac527a57c55c1c59b16c21673d134dd6aac61f35236628d5314a189b276d38dc7e1e31454e7e3066b1f26a2d6cdb28a70da6aa64b1a9cceaa555271fe6ad3c4ec83cce9e1aa86c1c6ea1b1baaa9c43636166d5307a250c7f30532c51438d8a73fca1d5d96b12a6157536989b136a189b69ddc6d9a73b8dc7e8f05)
(br 188
(br 88
(k 6 9 0x2a32d1136ecf41e891c3e5a6edf444d3d5553e107b0bfe8e14eb32be629af236a783d849692d269bad587cd44ae260f24594791e1e1f650dd26e362373343c6e93383d1d9705)
(k 8 13 0x558dddccd4938cb838d5d08a24cc1483897d3c93d0c32d1b0782d1c2ccdda194f7f98357c6eaee592ce271d0dd26e366da2636d1b37412a7582d1d262ab0544c7c6088ed851a304468da24cea1d55eb36a887d843059a51cc17f9d411a21b0c7411d43e763a97d66d528833582754748782252669c6e8e29f472375599c148d966608a3d7d051c81d4beb328b574210dafacc86adca891312359c3e7b9528e2373d47e1f35060cd61e26a9da674f0c13ac7e8f0505aae71b16e49b0821916b36ac74d218257875bdacc20c7251c3546a8e6ab333ac142368e1ff3f48e7b1d4ca9c5753560861eff613054a4b4978c31d4f448c959b6bb656a90d0cd3acd51d1134f5b61d4a559b54a2028b3505609d460a948290db2a7a4b44211395accdb28b574221a435ab65226698fe49e5f1d093aff47ae87daac1532c5))
(k 8 13 0x4146db5487a0a5546595544dbb0f9aac4838ea21a75107b09a63a2566dacdaa0a9a85b624e3737296097a18dd560a4750523a5d60a1d5056a882b0482b5473a121a3366a5541d773618e955829458a11b4f90f41d973528650d362ccaab750765c15634720e41c55adb559a82eba1a8cdc49ea3430a7a898a2883bc6c1ca4f4218b4fb2d63558295d11ba8d0cd0d549bbfc599512cc46eef434998b138eccc23a1a55455c3c1bb3b8791e6a2246a8e4668d336ca9c6d4e36e6e75177a994354d3611a3894e23dec576a2b515dd0a25b6554a769d1c69c3e0b1f))))
(br 76
(br 196
(br 160
(k 8 14 0x34c8e1a1fccf89cf43353d9d95321b3791866a1b8589c54afa668f8254c1898ab86cf5aaa1cac918b334c436866ac4e3e8a93b2875f2de684d31ab13bad4c32e8689d5c2ad75339a62ad822106ad0e260fe55a2cd3156c1bf9644ac47a1a693056650d5615743699d67b0f0d332e1e34c34d1262d760e4f49eb4c9bccc9bc8e2a1fd2b48caf169958b7316478786d1c4548f3fe7a4ae1ae512331495a46cfa383fe27772274b998a548c37a55227753c8a736dde7a11313775afaaf3d2264cd23478c162cde2b1d)
(br 158
(k 7 11 0xcd22a7911a210ffa39063fd3e0cba39fe7987e341ca959ce2648e1a05f3b28b230da6852315686da4a211e6d4688416fae9e5627587d943fe5606959c368e145ba8c52370eb3878b344d820ff87a8f751665898a850b4d1d2386891dfe1f8d123958b38781a56723869d4f2d51615d61e19cda246cf4697d113538b362886c4d9f7718db0859c3cffa59655b69f2324644d7dabc54f31d)
(k 8 11 0x2f6a7154ec47c1551a66d96770f3948a86dc8daa48d1518a99c1c91c36cb4726667a0a11b47147c6923b2b3c6099ec52a891d1e2b1d1159b850d9e8a8d32366ac4e3f3b878d508ad4e5e33c6aaa70f2f3159dd965650cb734c959239ba1e14fa9b4e0e22caf86d943160e2ac7f166750fec586b568e19f47594c10cf0cf9136837d1c67a2b7d14e6798b914899449e6705093999074344dde493d959e34c09a7760acd8a26eb0d1e2a798ed74328cf269628a97d226e522acd08fcecb787867c3d1522b2f9591541e8ebdb28a123e22cbd6789162a35aa2de0b45)))
(br 180
(br 160
(k 8 12 0xcd33c8685b9627f33e273d10d4babb1513d47e1a435331755febf3d21b2d24e3058ad58987fccd1f83cac95891dbd9e1ff2b53c44ebe52ebb7f069b2e763562757055b3d2e307971e6bb439e853acca9b4c50e1b138f9175be2b0f1a61a79d5d495dac698d3ceaae4aeebb55388f91fa1b6c86cac1a61b23bf850d56db20ed39b8b3a86cd286215062153e210b3429644349a8aa45974719648e2a7f83fcae1ae5)
(k 8 12 0x3058b2314e5887f3058b470b126715a3865577a3e96ba34ccd07fa359a2118223686d0d5f3ce367a07510ab1a391330495a2644cfe0a734acd1a859ed7c1d489cf59e13e3a9e563436adf44ae6e2af0f9d90f15ec3c3469c1e8e1ab3b12b48e8f0d0b7aacd59da470f21f179e92303faf62a34e0e86d1eab6527623660cfc2bb1b9dc3e3e2361b556315835319b659984374b1b296a1c9ca1cec0da62b6ccb93a67552a632e86197439d94f50e675d20e41e9e8f836b4d57a1cb68f05))
(br 188
(br 142
(k 6 9 0x19309b3aa9c2ce1a14383d1d56cf1415595515f89d05ff1514e678b78a92f629750cfbad851a9111316146d1c9f8d391cf54e16d4bd66ff166ab8a84dabc2364626eba4368eb36789b34cb0acd8a79)
(br 160
(k 7 15 0xcbb1489c54cf41465b949d94f9192d3562629f2325a6ac4ca1a2a629155190d6795750e7bcb2be33edbb53591f828869ff1316e3058b234bc3c4358a57c83ad66b29eafa5e5aa1cac3157f19f6d419334ad2310749b4d4e4145edd45150ac165d5441ea691a5631495b3c67dfd061fed34a862acc4290648b6c87b4d4e14387a0e26e1ba51079699a868e59747)
(k 8 13 0x10d15f3154f550316ff8d3c92344d0b3d14246869a84656084567aaee34f233d2233c8da267f19e8d2fe89d0dab7d15d1139ea8e4ed47ae9cea62ab155582ac7f369cb47256aacbe1a2ba7520ecd3956227a3053baea8e5754739d4c9190fa386d1092345145a389197c357a0fe46d7c898f260b15ab6502ae0e3fc83d4c65c9d8333aa89d9a71f8795523e8ddfca2c9c5395d31b613c9274288fa377f54d2760e4c4696193e14418d34a8d353ddca288d99c1e8f05)))
(br 142
(k 7 10 0x5528659a2607991cec3064755b2b3ca1849e9765316aa28ccf89862a3541555ff330bbdd6824fd231552ef57c0833ddeeb41234da2267fa7e91a9c2ccaac52468789348e26cf3ccf42ea48ec279a79131378989bbad7e821656126f2b26e60c8eab15)
(k 8 11 0x15547c1ff753c90b3d0ff1ff3b46c2bf8d3cc3e7a334b11833d16e1ff533028969c56aa21a58d5448e863febf3d6adf44f65611a66cec9d96e31444edacf91d142ef572ef759d94532d1391cf61e36d33196455a72314f435378acbeab65137aa89bb1453a6e7543e3e0a7609d4c09f47f93fb6a3460af667051132277522644eaf7d9e953113afaa65516fa7a5e2a166cb728cd4b4b3aaf3d23e55e7b7d177113a9c543695f898867b7510da78bbcec89d5e7b65878b5cb483aa77d043f435f9edd4869ab65958bac54879b48aa3e58af491a870d0c18f865963238ab36ab41)))))
(br 68
(br 196
(br 160
(k 8 15 0x2ba6791358d4431e273d055062954ba1b655428f67a6e862c4d256690d07542d754a5ec5449d1f4cc9bc8e2a48e1a16aa52dea1af60f472fea78b3a593d54452b3e8623f436990d4f432e7ab19186690d52e14868a563d0e270f19e44cc73fd625e82958f3d2db07106b6c36872b0abd0c8f3166e2d4c57f86dddc9b868b52f450d6acb4ad5616e559d45b95ea5156bd24848a9c3594a44d3748c5444d362bcf2c52e8ff31c53b2c24d8eb30711fd9695aad831d)
(br 178
(k 8 12 0x4ec9dc3c19e561c61e20e3906799c426548a94c688f93d658ff89cee1e1f426e7d8fb6c34e0f4b069cde3e7fa1f3b0a5b4e0f33a388f99e8acec86a0e4362b47092e6cf2511074368e7f99c51e2a9e9f656bd2a29e8cd1e67641c54e3e9b97d92c568e0ce4971a23513454ea790ceb59593d1fd2f07d2ce56ab87ac4628a228f2b18b4fc391341d235786388ac9cb7c8a0a911153e8af629e4ba26f05645822763fe674f0ff21bc733caea22ae44f42cf48e7b1d)
(br 142
(k 8 12 0x2666d09b24d5e7920a4ac5bcdd43be8b3286631fc8aadcca91025b14cfa391b998a3e1e2a49062c1e8e28662c4c46e87059993707d95d1e2ac10f259c52a3caba76afe656a2bf9919f0dba8374aa19d1b1e94a33d1ab5be8b3afb570ab6e9b44d966792e85e9b424d8a5e9e4922ac6e974898ddcc9a448e1e2be9389db40f56a22add2e855e2ab73adf5833d055af4f25f48ae7495ed5220ab1eaf4678cf1c8cf1ea34a18d6869a56a15e7922a256ab31d9e912e88f315670a55f4ca50dbb7906397505aee442f4f250c6b17a8f488e49203d07a695ab2c4cdfeb322a09e3d5a97a27aa1c6d2b3aaad8351)
(k 7 10 0x4cd2f22a4ac8fd0e1f3b2865b85a8671f4f31569d1c66a5654d17055d4cae34ebf3b878ff28650ed2bbc3c1f5a715a3cf48ba762262ba873b959174bc8fa8647c65957432babf3b8788aced8b5bc4dc8acaf166721b43a3d4450d3ba88376771f093d4d2fa18ff5bc11ecb2b98b432a6286ab34e371f9dd461f05))))
(br 180
(k 8 12 0x1252a292c7c1ff2b2bf0f276bbd1e7a0f4b50711fc7a5d21e5fd43a3a2f7521ec1a89a44ed47a890f0e25ad1eea57c95cee4ab10b59ea4a10c9da2f1f5e8b50de86ba2bd28865b341d59a7118d3cdd48799b22b3b95c9563650ab4cd9e50d331519dc3c86a37478f975494ae92dda8bfd0e1ba12884ee3f0f25a2fac125abef16a3473482acff4f855d0e1ecb21e0e375a39435a90b1b58c143fe76314ff436462c62660d7f53c59d2ca899f432a643492c7e86d333a60c8cae866c956313879735747fac4bd2a2838c78994b2d156156972a75d87a1b43959150a1d7e7a96ac4a9c14679562a686d0d7a3fd0d82e7450e0e41d533fe0ac1153da82ae0f77bedd68f41)
(k 8 11 0x20c8d12d8ea0a390418f6a282a3a690cdb2ac4669472ad0d5e9473360a31449a668aa463b41093a9a365055346cc765850d5163c7463d06262371d25f0544e1a28e9134abd2c41b479d0c142f89b538c7679511b431ea29134c7454c5eaacda035c558f1d2f523412edd455547a989ec4d8e1bb7321b47528658db39d4d0d2baaa8d258c6e0a8515533c72134650ab8f8e6ca454456575d1573d3483fb2c41e8f5322eaba0899d545768e0cf55d0c418d33acceaa3907f65833527533fda74121e20e50efb5d23665896a9da751a39a60ac1)))
(br 60
(br 180
(br 88
(k 8 12 0x44d3d1059da361a47f89d45150cb5e83752ebd839374cd238a849b2dfe24e91c54a1c14388ff3fc1d3e2ac91acc468a75eb6ceb471252f47db28a1a5b418387d35462c8c4f5aa3565b418989704bb148d59c4ca8c1dff2b1136e892cd51ae5146468659ce8629d8a315364ac91a8c5187362832ce6a346889b14a34d8f70e143918b39a923ce98cafa6cd244ca32367fb2cfe1412e9ff2b0713e8b346b2d570f)
(k 8 12 0x43c879ba05b0f2ea849107fa9d8a2c253b170e55a3433cc587c1426c91156c167889abc8681ec4d1ab362b5432d9e256b30f46d96d29d665362af4c68ea10f6292b3d0ff44c43ec2a762a342bb07a381f5838d5761ebd9a8b309b1069759b15aa19e8fc3c15e95c68b56295d25bb53574347829449191a698959514f61f3b0a76591f559a7473f855966cf6a81a6bd87c7c2ef07a38c12f61ea716660bde6a0d38fc3c41e9e24e3e32d9e2c269a6b8d27696a6b7925a86d454f47829a4609132970f9e90f25a86d1e0a095c4d5e5587559b3c21e5f44d66c56a867c8ca1a3e48e2a48e1a156af1756d8ab69ddd4f83d1c47cc583cac1cd4655923286d35091533cc548c3d7b41))
(br 88
(k 7 10 0x20e1fe27514f416146e86cb828db0eaa73744fb2e0f47096d060e282577125d214d589cac2373589b945596600f4e6c559c8d4e28d1b6e846e1c6918e1fdaaa305d1ff61afa6e262474341c4694346dba83d4415e473d33d970f)
(br 160
(k 6 9 0x14710f89a142549218a53a8eb52ec7487a8e174958ec148394e1b59e8a953435750a73160e8ae24ba51c69a3c51cfeab60af4498bfa0c9511d35c4d9e1668304dcad1d35c4d8ad5)
(br 52
(k 7 10 0xa1d748ad4561067a2b5d3f97422aab3f9a6c107f8f8a32acb367b544eccf878c69d426daa608e450d9e53d8421ba95a92d608cf2c260a9f0b51a3c148992a5a8ff167132a216a35b0d1c0ba9f5a91b3d538a893db0af42ead62a16b132ac5a8a39751ab367c7482a3a43e3e27b1d2a65be7b0f11b8794f7f94f5860f47539ef35)
(br 40
(k 7 10 0xc59e8c5b2b5407d5ec1e8e17acf08d4db145e88546a9e1f35041ccfae976ea6a8952d4559aabdb0c74476ba21e859a859b3c26d66c56ae846a85ac3e0a31a8aa54d58e8b523b050cf4a98ad512a314fabdae82cd9e226b362b545a895249ab1d9e84bb14c6a342275d8ea544f4f64f48d53a166b89)
(br 28
(k 8 13 0x15130561161304eb6510fae9224697a244bd091ae91a35b094737467af5833504eedeb5a88cf0b36eaba1baa718ecf5a976ea29c951b6bd14e8a853dd453ad51a35b0c74599966e906304ea47cc5286cf879750b51ad863b0523e2a29a8958e9ac9d8958e81825d4897b139ad750567859a0c14eca8ec4d8ad509aa444f63ab515659535a9af4236b58edd4ba575052fa4168e9ea6abd6084ac751f27a22695aeb3c4d89157b15aba11668e8af2ad2a0decf1b465b7455c557a1426ecd4538cb34d1e7f91529d56bd6083f9a75d2bb650b34896f55c6794f5122653d756b1d2a28ec142f68e8e8a114760d447a2269117aa3b06ba72cd4ba26693156598b0860e35759e9ac3f9375d89b3c598b341848abca189b15ab89)
(k 6 10 0x6ec752234c59a2ac55e92415d67a446281d53ad63a12f87a3b51828574ea912f4ae97b7d61472b766a5d048a6c8d6797f17a9ec4c89e158ad5)))))))
(br 154
(k 6 8 0x214cd15f89cf48b95154e26e511350c44ea35f32e44efa2bf136aa9e7a17dd095d078fc3c50ca72371f878b11616dc7e0a0e79505d53af62acff4fdde0f47)
(br 160
(k 7 11 0x2a3472769191f0eb0743515a38754365624669a848a99e9187af444d9e2a33d25d5d8a8b3136cb729131ee3de870d9592d24a898d353c7cb7889b1cab9e8bd436a2cf19e4f71244d2eaec561e19f3d21e82b048a9432872b48e1b890dd4f76abedd68ea527a919518987fa38899fe672267f95844e564b61e711d59a2cc8f15f6d8cd19d974712d89cac8996617d1ecf4cd65c3d0a2cdcab1)
(k 8 13 0x9ec8d3b07d9d8b17fcac546762367b0f137256ffcf9432cc9ea2a4dea2a1b6c8ab4eee43c69aa3159dd1c48d3b9e9510b753966855899e10a48c44efb3b53cf444e7650e46cf8790f41d0d0bd5390f0b73054ebd33eee9ddf41b67f14e8d838488c2a786e568ed519e2771f878609d4b169453d1f6997fa1cb450e7636c50d7acf2c64f6114a48850ec29114e18595299ab754699a5d61a0a71b14ac132ad59689dc7c2c67743bed468f05)))))))))
(br 160
(br 92
(br 134
(k 8 13 0x24669c7c65b3c28f124c95ba8850f132b1a723b4895ad234e473d53838ad426d6617a792a31365a759e50c9eacd231aaa196650d371315950f3a17a9dc4b4e3f0f14e6791f51d3d14e8f99f5152842d440e33d368cf51cb4867c4ea30f4289f0afc4d364f5970f246a8d1d3aa5ce8227719ed7c87d0c2761e4911257cccd0e7a0e236cff434e842819f43bea16e33d0dba1a773b694c87f2f220d0f42a9c1e556918b4a6e26cf6acb44d81d50ab726d3209b529434ccad96f7)
(br 142
(k 8 11 0x9fb4c678ff43e67431124e9e410e9d2ea4489859f330f9e92727a99b2c1b4715290f4cb4d3ac126644f6a5d54d226c144887d1c34e1f1f1b634c7f87869b04baac2306867f89ccd3b5d0fe0eab334d4e07152b2d9e43c89a245f9aaa721e89b3d221b73343c1e83d4083f9363d52a242b31399a1ea714acf5a855e0f3f07f0d3439733a94ac189ccc2cc9b89889ddc4f6ef330a589b3d962b37741da70f4ed4433e8648e3e2cc3fb3c13adba182d6a27f275a71f838a899e14a7f1593f9a617566c14eccc1e6f24d4aed0d3a30459d5d2e94b4da8c7e272d)
(br 150
(br 135
(k 8 11 0x4cc7344c295564f532d30beb4c6992b938bd3214ad30acd460f2b55a242666634d1f51ef2214d508143a96a216641a14d523e34d66a59ea9c196479384f932cb3f8529b4545025448752a1536cf1961acb30fecba18599965d9386d0b3ae9061912b27ba535b046545dcb83591c32c8e5920efb6969832c9b59cf51f09b248b6e741650b61b486596443a765da8d740c7a1a3f134da5c97d1d4a9d1430bb69659134b81ea8e4612c3d03db4c8c564aa5bacc5196628ce23fb2d0a246a3136b303232899a8e47b4821471cea4a47a8b2d3a32c1751eab136b3038d84afc953a59156196714e90a2aca36a8f4f2b1)
(k 7 11 0x1436d9a71f20e8e4cd251339ac8d3e0c7b4f679accd230b3a8c944d5435596613adb69c7e57071325389b6782c9661fc4eacc59a8ac456f26cf04953ab1a895f15db498f279edc42ea9a5c55d9e8b3b2cb3b6e660f24eb2d9f634f89b2744eac41a6974c89d5889b67de46992753d751634dbc836d63514cece6b0a5063adc6742ac6a2151b4d7c576d3279e8d399ace5713))
(k 8 12 0x8f82c56634e3f2b99c1c586f22cd622a2b367a3e055adad6b316b4fb2cdb0cb2cece1ab67b5cae67130bd488a8a9d82055b04eaa7246b166867e24bd16632cd3bcb0441d33b091f4cc67e87125e98909b67ea41665dc4af4a1865b3ec22cc5eb4f12753cd745c47f51712196b108fc4ed644c9e93d99e9d9675b0867b2cd3295836929645d5926e56182ceacd8533b5989895a94bd698b1cac67c4ca2afb3365d453b0f08fb4e0e13a48dc44f4cf59cae2633ca899ebd1235d562cd2a230465da46791332f3b51528cf47d7a5a41669b0fecbced45629d182334c1ba8c492ebd1aa25d4ac1b484b8f4c11598985e9fc9b65850c7ea52f5a69da8cf61f25))))
(br 76
(br 138
(br 196
(br 105
(k 7 11 0x23edb0cd9191d33627711339b859c8c7fb6eb62dd1f314b389d74aaa3a5748e8ff7b19b4524ea9ccd822775d28c8e88e9cb1faedec4de3b333c9275c42f5b666d1ce5b4e140cb56e1f330ffadc8e7a18b239b84f54eadc3ce58fdbc4194739527a98c5cdc3ad6ccb9182bceb5526f474766693)
(k 8 13 0x13727b27087ac75b6282eb5345c1fec208e9d42b0717554dd973316649ea69987fcbc9bc9d0626f274f8998cb93d545ec9f62cdc4dce630f7fbdc7d22db04e91ecbb08bf12f458472c4cfa5ea2afd3a60b2eaa1966dd566e19aa714e9114e9f23e2771fbf87f97442a3e9ea743c93f0dadacd8a4dc72c7c4ee3e1ee5b22c8f902869ff99adacc58d0621b374f8c548b6d6f230add768a8697b1fe8691fb8dad365c42dcee93d8db6315271822f523712661468147cc59b9ff1dc288118a8688148d8d1d5f857d34cd3746d9360ddd3accc548d8c7f8c59bc752713))
(br 180
(k 8 11 0x227331138fa6c5ee46b727651e6651d5d5346dd8646d321e58cabdc6e6227713590fae854d974f47e8f2712d89a4647c0e71f91adef645c16f0d96c4ebe43c1ad4765a3c6dc7e4e0336a74fcea3c43ec22de5b6719a7297b1f699c428ed3998b3434b0dec35afe54ec2d3918b89aca7d1e4fa508b4eefe27a9dad93d56e66274a52b6b30cd1dae6a76985766f2321a4e89d48dc4919234bd8c48a6e2c64e9fe7bad923bfd1db66152d10d428512cd3a48dc4bd9220993321b2d4bd8c16652a750d96c3e26c5)
(br 204
(br 105
(k 8 12 0x836da5e20c7566d5428e271d17ba988fdec8fc3e7655487a8c3fe1f3d999531064fa8c918bfc8e7a97dec3fcafaaa3b3313d4be464bc91cf6ba13d8fdfc8fdd6a70f1ddbc48ef6247538793d54e6615b91c3d4515b8790f99d743949bcf6c2bfdef8e0ba5e8cfd4d9b55474e5c299c998bda673d33499a0eaa197338e9ca930a76296e23a9d16f9f125469995b16199d9c2b6b33153b5d15fbf8c5146b3add4e1f2d)
(k 8 11 0x14a7fdccdb12f5997f1317e529266d887a5e8ec4d375f09ed6d4528cdb27647c7fd6d666ddee4612d879ac3390f96a7c87886c3e5a4ee3b5f09bc76ea25c4bd6681b1dee26b728a08bbfcf61e27b5b9983da749b24c21f71ba886dec9dc3eff3d12d4f93b87d4e265149189bd56669f6db140cfaaa6ecb9d84eaad372c22a69d57573aa9559bb2e660cbb1d846e97e5744f4037365d545fe8a2ced60d67165d3c6d8aed55973791833a5a9f43e2727))
(k 8 13 0x8124f7322f0f474b2afadad849183aa06c613ab3879ca792265ed3648d135b9130dd599ac6edcc2cdba8193a448bace34d272be93a44939a6c1b889b2c33356c5b9665fc4ef611dbda6c54eded317f2717e4bd362ab2f4cda60cdaa9719eb2d139384ee61375f10f47626daadc658abada26d315553d96898a7923aab2d13b9c9cd62cc15f134dd7c1bb7b918bf4b496d7c60dee26b724648dba28b7154e272719a5983ab37022ccf233582d3408e456e464b567474488cb60dc62615569ccc56da72316eb3a3a2dd1d24e9109d2f6c2c1b8c4cd624623a6b89adc89a464755599b4d2e0b1aab2fadb6d3329e56d6e69c8d03a50db20d024f5331369db4c48b6d4e5857b25f3313e4cd2348b6c3350221ca54eb4eb654c8e9e40e6b34f92d87b0449cce2a7732a6815f97f49a4626c5))))
(br 150
(br 180
(k 8 13 0x8fabf0d256ab16612726d66856a90f558852275f042accde32d1351d0e1b3d10a2c9cab110f44c7fa183567b1393847d67131670f69a7466807fceade1a6d10f1564dbeb367a335622c4d31139e9138fc9c87837ac52e4368f434e9c45fd4e3559e4cc4db3d120fecf14387ccd3a51c2ce1e4ac59c3e7a9d0fe13eb31b536cf10826d9e6d09b67a142cf634ae26304319a6b3878cf22669cce0e9d2c9cb6d01e4b72b868891be1e19a3351e2953b0f6984ec1c8f89f919591be570d6d95315bb1a7c99cac0de9dadc3c4359a514bec346a9450a23e714edc46a90d42836c6f39acca54e96626c5)
(br 204
(k 7 11 0x286166a9c4d8b5b059c4c79518adc4eaf3d033711135891362859d4ccf0cf838b31fa291399cac13aa38f828daa4ec4e671d0cb86b94225665b858a3f2321a50e3e62d6d9a4f42cccc0ab43d0ac418c6b1551f938a517d8f8cfdf67a5569acc0331359b153a2ccc5474f30f)
(k 8 13 0x10f28a476661b71744f4ac513a629133967a59f4a28b1343c256594ec1f2ed316e878d5b398b59c623151dced7c1627faf848d1341d5c59ccd8a791964f56e4cd1f10e898a3d9d5387a748985987cf5a620ed30d5998adcae8b1362b04275665ba3a34c9720450d6747b88679b49d3386791210db1cf6e28527a9d4191f27acf09b67a14938b369a74b272899c5ccf90799a1f6f13e2c80fe9fb3c4d3a4750f36b546aa9a274b272d170213a1bd8ab304e98ab38799c67826acd8a8314e2cd9e9f1662cd8b1d394f20d38fc1cb89714f93319f4595c4c1a75b143ada7c21166ce19e47d037f084439665617c8718acdb8c3d8379)))
(k 8 12 0x87d1c44e1f1f127599fe0f233f33133fccc3153d3c8894f4da13d89ccd3a09e9b6273318a354ab9ec3f1206d27627330ab9ec3eb232d1323e1fcd333d2799a740d34edde1e50d2b052a76ef0fcccf6ea41c3f9a667c4ebac1099a3e75369336e847d4e6d26634d0f8fd952221e49d1d69b14879534fd0f69c7c127272ea1751daeb156614e7f659134748ea1f1f69ccd8224ec514543e273316e24d4e0dad348a8e182d387c7d9b052469f8628b308b91a56c54ec3eba52ccb728336ca22f2b3aa6c13472b2f65226758fadc3a93a488f795a266db168b0d)))
(br 68
(br 180
(br 130
(k 6 9 0x2b6d589cb43364e44e5a1538fc9d237122644c43626839691393d8c8fd1c869251aa1a71f55af41b5566acf58232c8fb4d9a156cb052a3ea655a1ad321a6ac4e5b0f)
(k 8 14 0xd59edc49e99f2b89c9c021e573dc4a946592ebd4e93d07f2dd2ebd608b166c3c34e561aa15f2ed745590f89312bd4e99b2b48e1f0d13a17589a765618a9d8790f536ba4368e062a7d8f1305d6689294eb316665a3c0f56665b1d0b0f588838b1162712de1e0a587cf442ac5672b1625283196f0f51c8c5c52b9e826d672b3584e8dac52573317f9595750e1f3daec4dab2d21a137a6c8eba047e267a3d0b791c342ca7491b882445373b1896c4c28c2e93b3db7e249e89edbf135d8782755f28956dba3891acc4f64ecb087c7f0a24b0fb7b4c23f6f2466722f6348893e24b7ddc2cccf1fa3b6d7a32caf93723d7adb2467517a23c31c62a3e7a3d091d76fe36e8e5d428752fea39759a9f0cb2ad7a44c3a8c7166ff1ecf432d1e32d8f2d42896a8ccb66c3d6315))
(br 196
(br 138
(k 8 13 0x5ecdc554a6d6dfe44c9ed1d6317b559bd7458e6e23f3789823d6abdcde47710b1cbe262942d54ad391c348fa76274ba5f4a3975b643e2644c4e99ad360887c4c9d8528528e879e4dd047d4cf236d13a8b35624cc245b651d0f69c7c8fa6e2aacb2ab371b71fa9c9c87c4d7a244791225d226c18ee141535ea3b1f6d90f09d5e95d5463a69c7e762b647db6c511f14b3d87b4e66106b309dd6d6610d47f5b376dadc9ba3e43c4ea1b8152b4e476f0b5a8892374cd6095f05d668f29f588d3092b52454a49c9ec8c2bac59bc4e3a932b649c9b65a462f4316fa9bac6910bd2a2ab9dc75b717)
(k 8 12 0xa8c4d1d0c15763e13e44d9e2e2918fe7d57a8c1424f2ba88b336eba1fe2cc9363ad43152631566c1898bac5c5deba7f9ab131518b8918fd5460844d1fa198a93b06ba354aebfea31d82ccc2265559996123b7c959a1971d28e227779ec94cd19a2271f5e92744c99a7acb8eb06ea04952ad41254a9d1332499b050cb4ec76ba3323d1ab752266a96a1671f2ed742692f1e8ab60cf44ad4a33cb52745a8d34ee757a07aa52f45e92b0a54a9d9ec9433c2967a9d95c34304b50d6295469d659335643fd834389c76a30f))
(br 172
(k 8 12 0x10723a8fc149199d69c34aa95d27e268f8c117c44d3a256ff18e7fc4d83518eccc2f51d6086698251d1f1ec9499c76ea21575286d5ae8baaf43567b051a5b3c748f81ea94b7af64a869a122699dde3ab519d958cf15369a579d17b3d9294344cba9a1a1cce3a9da8c3c9183f8629fe7b57899071579eab713082dae262a317436b683b1899c1e8e1ab7f21a63a671319e99c1e5625707067b058e4cdab138e81cd9644d375f27a589234ae3eb7059ce2cb9984cc83ada0eab2ce5654d2530627513021576723f536091f828b50b52cea29d52b4e1f2d)
(k 8 12 0x10b0d22643d131a90f3349386ac3d1723f5399b060b7527a45c60a7b0f9988fa875393887cae1a147529aba52de1758e175ab752de2267fcce9ab52de31cba4cdaa9d8ed445f58e20aa5868c709d52c34ba20f2b11d89b1c8393387a2f6fba88ea0aab25650d518eb1e9a2ac44c87a0aabc594b18f0f0c563c4efa097a0b43b8933b3c3ede816085b90f59cac21ab751c8c3154a5192b4d91d4acd6124793060a09b5998a9d30503136acb431c91a6857d36aa5454d21a215759ed8c978cb9e865976eaa6d56e623f7522691b045590f8f95393d4441aea2469ac55e8ff5cc59d226b16f5e8c7157731222ad3a6b2edd4545335588fcccabaa2b3c4d8e127137fd363a33441d8d1d08ed453a31462e044ed134ed44bb7505d59899c3c9523f2f335a62fe4b6e29f1a70f89b050315))))
(br 60
(br 180
(br 130
(k 6 9 0x89cb52707f9ab13998678d558c4c4aa0e5a0b3638c16ac4e4f6305a922db8fd1c8699a2542cccb42ac65a2ac9a9567fa9d830f)
(k 8 13 0x2aec24a90acd2b61661970f5592487a0e5dc484ceb6558d45990f55926c23964a9d113da863c4c42c3e7a29c9f21eab66b040ab226af4acb59e4ac9128496acd8a4f44ae2687d7487c943156658c56d672b8980f4ab39ace1f2d4eb544ae66928658b32e8cb38a742acb34eb5466b041653a34e3f25878cb3148fb4c257894e98966c3e1a48c49d2245d27c49234bd8c23f7d2e8d33792591c3c49db69997f24e69d8647478aaf42ff0f9e889b0f0fae9ca226971378bc8d9a4fd2b3944ba0e1569766c3e4a17f51d3e2ccab356570715dbf84e98e6a8f4639aa56c7f4e96657130ab4b8558cb3fa74b20ba25ce29d0bed50e2898c5598ce9cd96851ec3e5a127aedfc2f6a699961316474726632cc5918ff1964da76270f3962ab1))
(br 188
(br 138
(k 7 11 0x95156b52264a93a7516a6253a5d24644d335af122ae3a0a744ec249358db23ad33152ebd0c591897a4683d8c5463f1d6d84cd07633944bd752a6b3df6de2f486a9c99d6f0b0f27f1d699274b416597c36f6b3927a9d8c24f534370a4365b0f161b3c762681)
(k 8 13 0x4fc4ba7e855345e855c3d9a44c89a8f330439b67a5e8c566c3e0ac129a668bd3347a0726d10f53869cce2635226539763b7521ae5017d8bcae679d83866b1c639fe45e5733899770d5be899a26972b26ac1d85cea761e44d472c6a3c9c5a8bfdde7b0f8286acac8f95b41e570f869130a744cd51ae946add42e9074fc24ca740dd46a2573f1ff33a6ad4838ba4fc83a7e5dba9336aa763b5116a51c9d2e859b1433c579ae269516618ab38784ad666b89a75aa13e9586acad472cc1c0d6d595c4c315aa047429136a9ad4710a6aa5c7b0f5889a917474fe62c1c5853a5ac34558c527662cccaccad6610a99d8467b05970f13509b67a7ec62d76715f33ed7358789b2fa609aac518e60d4467cce561673316b1f8ec4d0219f131136793558889c5c6798b3541d8c86d1c286cf10ab1658d52c335436270f1135ac760b2d))
(k 8 15 0x4348b91f8292317a6acae1a314d325662ad4baa763b3f15d8995345cceaba60c4e567284fc4d478287744c9f96689d44ba835a8ad41dc49ad6ba24ca59dccfa8882ad45ad467ac18eccc33d1d9e8b16691dba842ad447cba4f51f1335ee7458a1444d663fb566a4cd75166d58ea76ba0ab5d57a42a9c5396629d824359eb50bd9590d27a41f3ab10e2bd1072ce56d59a856d7a2cd0758e74354bdadcf64a34c92c4e3a9da8c3c3553a5888999e83ac419e813553a44d629baf895a3e428998d6c28113389a1ed512b8392b89895c7d3387ac66a35443daa9d12b4e93383883e761eb11666784d889ab61fe0e5dce99592a0499a1ed54e8d41b707479138f8d529e9d1134ea6d67a112bb38933885aaacfec1a892b20f330eea9b6c31d33958d58ec4d8b2d)))
(br 172
(br 52
(k 8 12 0x4b44ad0fafac414b5f9684ae2687d7d622d4ba974712158a19266878b6ad4b6a965a2158a19a850e244c898b3878f50b2d21e72c956369087ccd4582834d4eb52965a28b331135bcb49a22682ccd2d15696c3e7a25b6347496a0a20aa58eb4c28e267054b63a9308ecce0a9f40acd8ac102862e7b0e24164a976691d0a3a1f75828a58e9744fe3a1620f59f0fc488fc76ea712267b8a714ab1156cf87c956a43d0523e29d7a0932ecb41dd2653c748e8e56a27d1d11d53b4c8283bcce3a4ccb596acd8a8122633d960a75591fa9c15a6a560843e0a22f3521f051ecf48ba0acd20a43d1323f05a99171670f21f1321e41c1ec4d3f454090745d0f47858859b045b1363cb4394becad8a20a6791733f3b2d52c350b51)
(br 78
(k 8 13 0x41c7bc5c95c4c175453549eb06d225689cf45e87158e76a30f0b52c5ee0a560da425689ac6ce2f4b1b48a52f6da059d578925d4b2b9ed461f252c648e8e4ccbfd16562a35724632d3f6316618e9752871588c0982c517fa2d4467ccd032b89860cd4a888760a046595632d362d465a66b3102c169a940cad29a87f1c4a9a5725a8ac61f2d02fc4e6643c4ce26c0b540ee2fc4e66c1ae8025a043fb2f271360ccc2e9139293344d830fa88c0b5411f43dfe0e204cf167b0ccd1f89b065b1d07b9741923a2ed45020d396b125d21443ea20fc9e98b1723eab969c54a1c5611513885dc4c3d7b0d)
(k 8 12 0x11d0bed466625cd362cb421f2d58ad4096c956262e044773a23a86e74e233cf71136e97ab192d456a23e67cb423a47666b5499ee67d444f9072ccb1a57131664d969131dc44e5b7f8eb158281087c4d825e867e044b52626d9f3d10d304a3b565ac5529b496860a4c4997433d6a37427d2667cb58281047e0ad31c52621a7167a96a22669333c60b544cd2667a967a1832d15b958ba176a30d27a8689593f1396b558a85)))
(br 130
(k 7 10 0xc789cb42d4c19ec9c13d42c4e5a19b134f64e47d513152371063a7c639ff338981d4a6d452658cce2e048acc45936c563c4e4f631530b54998a48b6e3f470c62458a305962a2a70c152b15a618a91182a50598f65a66ac6270f)
(k 8 13 0xa7049c4c89b7582a1069a9d9a09363c4c44d4ecd60a1444eba72a1a226a72ad9a91182244c187867c3e4a2d491868335a6a1069c7cea5aa5445db648c91dbd160fedb33a462abd1130ab9e974bd6088fc4d0f9282ae7b0f0c5a8867cf4c563c4e5a2a2b50b395b9445ccf4f50ab0cb61a23e62b6c29a6db8aba48e1b1321e8f90f998a336c7bb4c6db16476f10a2e8954cd232c713a6836dc426d6a9f51ce59e92386a4c91951b989b4bc5c27d6a43ce510d89a5d47a898b2d8aa9428a7127a4921f61668226a728b350a13f95ad489a5687b34e5928256715589f0f44fa568f42c1c55838a3c4951eb342c3c87a568f8b513e43cd685a282ce1e95a158f139682e266dccbd6d99c4b4c56d8cb2859a24e8f18e2cd1f2d166479750a9f029d17599963d9e91319d9dace5a32d9b0f3962ab1)))))))
(br 92
(br 134
(k 8 12 0xe21c48552d642b68dce895c9c1a771b48d3adc6f133511bc4a7f1d15b8786d897295071b9a93f8e859cac4b537b1aa658c83d4d56137bbac6836dc6e8ea70d59592d2cca68a1dd50755c6c2874d93a5adba39552345736c122ab8da570708d334a6aa4ea41d22a720e28f9d1668de25b69d9a8528a6cac9d59c9c69cfe3b1f22e93843c2cdab2d3cd6413a83bdac65596359cf6564d42166b2d06b9ac9c4b82e8e29d4fb2c26b0f4e93596a6e26cf11789896c5d96f7)
(br 142
(k 8 13 0x36d2b20f0f13634c5aa8e6629a52a6e5b1321e4ec5f567330b326e9b2d89a2421c75196a587889c6c9da3689c3eee0bb75287259f92d2770f27696c4e3e14ac1166ff0cb608519fc2e94ac1bba7e0c187ddf122cd130871d4a560c3f42390bdbb82f686d32cdfe0872958393182306c77789d66669d0dd5992b36c838d8accacdb0792751a36d52b39981fe5adb1b6b31666992b12e5b1f83825cb41b71f2ceee1615998b8fd74afcae9b338989da6ad3266ab3750787a9c599962ce3c8ab2ea349e93d5988da596755459cf666564accbc4e84686f5ae648205d9ea5e9d3ae8686cb8781f92d35a3450ece4f89d59891274234b2972ce662948d96b2c2e92296a6e26cf)
(br 154
(br 135
(k 8 12 0xa327a4ce56ab20ed30913044b5832b558c1182a569889cec5597a090ab998bd95e3ca559a9c4b6ce419530f3335588512b97a2691598204a596a144697a9125ac165b3c469aa41ca732c4ccbfcad3b96acd0ab112f598c1438659bbb90b39790f891c80a46565b3ee21134fb3c3cacd7a20e59d5567b2cd312d2e86b1e45d04835059358f28522e5dc789ecee4eb3468a3304b3cbc978899a67f1a6c1dc859166672a7123911b3f967978519c71a3052f2cd64519662b859b3c92cf6be44d07715285ea8c678a383b2c4ad0a44d2bafa0e99acd629d)
(k 8 11 0xa565cf499ac420d33559b6a72e21562c56733958a58b359e5733928559b6a71963355613ecb19aabb382573366aad1eb18d86da348dd1c31b531aa29ce61fca743ccd562ac736992d4ed672b8fc1c6784f54e0e53b3336d6634acf11f33d1a390a6811662351b8fdc52204dd6cf2b12664db3c6b1621fc6b8d832eef6199d9c2459e2c29d306666957196acd3e304b112d4db3c29cc1698cf4d9ac26d624b49b6785ea5c5365a9b36cd7671176794d29ab1968c48a7a6a4b5b30449d67b5a9b4599ace5713))
(br 146
(k 7 11 0xa54eac6e256c69a1cbd166a70a38992d59ac426d662ce8d65b3eb30f0b353836d6b4d13396d654a2ccdb6a823e66cd36ccb2cd622cc316cba1a37712a650c2371733659a6182ab8dd661f472e211e59ac65619e58acc5fc28a5958d9e572d898468a1b2d1b52d6456596cf12b96865a9460d97594eac61e7bc5c2ce664ce2616795d654d12bacda499933a3d7e3616665af459a9c59ac61eff)
(k 8 15 0xcb8782fb57c2d0e273b14b17046b2e1e3744f9caa589e74898ce7293b0b744acc2951e59b2e1e8504ec7b134f88d22e44eae9d879ca44c469174ec1c1e99a89226dd1ba13b693761f9d38859a272b1670f1ca6591359a250a2b70f28e8988bc6d5d87a74e523e237174e82768ba76d247eb70fce9c41cb3b8995b51c4aed2838c5dc55d54d673b878970879ca4d4084ae67672ceda46e7bc511b87e762e8521e1844b91e7133d9608187a9c87a75a6c152d642571f062e8f2b8fa3422e7f4f8335567f95ac60e27c2cd9f2b2863962e1ca95cec4bc5cd246d5dac89dbdccfb8a942e8cd3c83cde4bc9b66b10ab3959cab189d34a39439596629c42ac5b623e1633b95aac4692fac857e7a2dd633b95ace1ed5)))))
(br 84
(br 142
(k 8 13 0x63c5caa8cb376871b0b3a78aea3cb337686ff29619657d674fc6ca5b1cb232cff59c4caa90d11363c6c3fc3eee236c79f8598b355db453eef0f1831399a742351e434ff9fa1e24d6334e362aa3f8869a452e9a8d5ac6c6266a6ec3e7a46d5521e7fa3c5346a94d46e25feb399a9c1e41e6b24154f33598ab166d541db64349d20a4ea544ea1aa76990d29a24f329d936c789c7c2e22da6812eb293608498f50509307a4f826378906da27057fdc4ea237054345986090638c15a6555056ddfc1fcc1ccae21c6b36d09ee25332bb1b828acc6e5b1352812759639e456666b32fe3c8539860e0aab88b4538accfefe3d82b6daa24ca69eca50a520a9399acc978ff1071b27f0d82b4c8d8a72cdaa1aab32db3f7f86183b6c4f60a3892d14a49a6827d271b60c4cd2c5)
(br 154
(br 196
(k 8 11 0x1fef72b65f72216287958bed560a17daac1423657078b88d256c72ee97bfe27331220eacb2ce2e4ae1a23e933dcb189c9c1bac1099a14d546acd4e1e489a662cc89a96d23d10a8d12b658ff89b756208f528796aacc416270d6293320c53a66b30f220e99acd62cb10e2cd1a21d4ad34ec3c18d56226bf6d89f32c2fa2686c7d2626cc10ab63a341067155a943ca1a167998e60e754e89f3546e97e8d0b72fcf64b893609d54e1b6d50cd09cdb4f91319a9f2c6a3c3526752ba4ea958a2ac55a269705398d134b913528930ddec95af241eaa47b2c668cd2192e1349d52a7d631b)
(br 172
(k 8 13 0x669141694ea5e7a6696747dbab10dd4ea9425d3a43d136e91310dadcb54b9d19f27f059ea1aae886cf4cf83cace7a167b596ac42575b3d887ac60e43486dcd0508f539a49e91e6d5621170f4e955668de2846e0f2d20e3ca74adaba5fd5b8da9487a0e14eb30a7599573e1ff2b43ee641cb88b2a58da373a8521a5ed0d899132b6b8c6d3e728f71ee8d08dc4e8ab195d3409f498f50a0d362a7c8a20a3d06133a714ecb54ac113e27e562372b8392b8682c656ab12f99ace1ed5)
(br 188
(k 8 13 0x4e984a693a4ae3e6527a21e9d1a89329cf7a6a34328ad94e89a746a1fe55ccc10ea199a758247c8da9e9a75041ace664aee643eba31e36d513a1969a0f49d4288f9ee6514e7b9844b54d20893274b2854693f2349d2363159a27b5f226834eb0418b056691f46d34ea22edb13f1b6adc489836e26910c18289f89a8f3349889c3446c6c1d4f6b703d4350a14d89bfd0d3a886c7d13113b0961c2a0f0f46acc1059ea14751e99ac1538ff7b9054b46a8d5868b344e7a3d00b6938da9c6acd0a5a690d2372d6a9358a6912b528a311e8d22643a760e27a8f13432a349d598374b3878dd32d1b32ebc87a2632c9f8da9c8d87521e26ffb089593f071670f6a872872c4c8de299427e3689a9c4ce0e18b1b89cae9ab1)
(br 212
(k 8 15 0x2670723689c342752dc890f51caae446a8d09d2ba96c7f22a50c74363e18d59a34999d54e7bd3459b5482846ceb918684cd2662a944994e8d0c74691f669855fe8a0bfda463d9e8b91869d69a1ba5fe5b9111399a3e8d11744d4244c46d3489c372247d5521a8faaa3d2359a75b086de45aa27643a34869d49504e997224cd0d3a8bd889a76e733468d42fc938f859a34329d54e7bd3436d66d51ce84334ea33a9d4b50a1ee3ab343fd8a8fc169a14e47255ab710a344c51e1a938f9072dc9691f4691f86acd4e44dee44c7920a4147a3549b2d0a78d90569a270d29a58482d34eacd629a495a0e10a1c8a71332846e8e95c1c95c4ed22cd2706559c4c83a2e89d351a44c8ba267121ed50d57fd746593e32eab9d4e90720f611134b88d0ae559d60f4d6683fc9dd85970f0abbd90723c95d55971b1fe95c4dbab1)
(k 8 14 0x29c6db546d886c5d267b91310f9d90f44d0e1c44d0f62f3d4ea940b39ea749d9346da361f90e2767661b087f14e4d126539869a29c43a750a8d113638938f91b08697e363b19a434cd5b90e57539ee322beccc46d0a6090fb0cf53a752367b83ab358a36ca514add29a8d8f89392d89b14b2c7f0a236dd11a6acb6aa44c7f9826a917183134b88582dfc89d340c1cba9d0a44cbd95565e5d8f4ec6e7b71146898b3c4d4714786c7d261ff1311a4793db3c6c17f1ba3c3410f9dd84645234d4689ec6d0d3ac7d4e44dee1b58290b2d20a5cd0546e7a868f4969346da26304db2e31382b358a6910599883a7d0f8d86dc7d130cb8793f1b53899c5eae2ce62c6dfe4cd131ba899bc8388b97db159a1487b542cd91838b389d3656b1)))))
(br 150
(k 8 13 0x53859cae3f0718e8dc4c2571f8397113ec746e262751b43c0b67aa3c344ea1a45d3b8da8e2749dd749da2f1b27747cea1416834d0f0f23622e714bc4d3ac1095c7e0e12baeb1d1b89d36b2a52262962e6e91345ed21670f44d0722e21f47b4f150a13e9714a47eb623dbb0f14a2b70f5992b45d4783883d1c6db3e23e3717e2a16b20b1c5c32ef2599585c6771b4fc1c6389332cca959cb13a6ac42ad3b8d8db8b8b30c7acc6e1a23e95aac295120a758cee56b387b548b8db08a932958a14da1c6c6d844a55a71f08698b3750e3683a388da3c69059e6e86d1c47dc636a714a44d07226838b4d231cd3608db6ab1432d1e6a8a1a6f1b17932c4e9ab14f81e6b234a9c23d9659ac4a1a36d518a06942a9cc516b061f05)
(k 8 14 0x49c68444cd3795646b331a14893b1a6899ec47b6c75428a736dab1f0b8c6d4e5891b29dab6d22ea384de8f1b5396246c2d52653a463f4d1968991b6381c52e60a4e3e46c51d231f5389f23641d3f4d0ea7158b341231f4991f46d4e24e9f3126ac3d62dd04bef6c58d849ccc6295b97c6c312db32e2e5dc32e672f1338babb3b8d9d6aa052a3d97172ce1ab596294d589590c162ceefe2ba8bceeaa29ee31b4f8998b75fe3f890b36a82c93359ac48db17135b2e28bda42dd4e62b061e14e9f9ec49962a51063fca787acc29d3f4d11b5b88343d66d54691b27c32d1b538a507a38e24d558c3dbb3d1131a1a390facc6e3e2d4b9a36851668db542c7598da4e8fc167a20a53c6ca3c7ca39137b8d529459905529a58b270c53c85f29c59bdd1a166f752cae9b0d))))
(br 172
(br 60
(br 150
(k 8 11 0x11d1b71f09ba0e8e182a74fa3b1b02cf3a8d356565a495d6e370d11b22f634f9332ce7fa391b8e96316cb19fc598b133cc6a6e8d55cce57070c58281cb26cf1572c966b10b19a8cf82d8d3e30421ab39aa3442a9a8b82cd5e76b195899c6c2d45da68b360b1e3b1316a23aab16705448b5156c167856e0a2cd3eb50959ab054e08559a351d12b2568d59b553a2ccc588d376ce2375b3773a2cd0a2cdab8d1661568d4484ec6cad9bb9d388a991ab3428b36a8f42acbe2b75f4d8469bb9d3884e91b9d1bb9592965630f)
(br 135
(k 8 15 0x11d2f4d31567f33c8fa362f64a3746774246f1abd9a9358ea9c1831f8290517a4fa9c5e9bab192889a24a7226cf8ead4388b30ab41c1cc4b46936b31675d10eddd495f174625959e88726f3a8d2cac456d1232d2e1cd66bd9282668d65aac42a4a674ab9699ea1457e7b2546892ccdaab31335a4496665f598712cccb67af465b4233c4dacebe32c97ace662578d0ab95e760eb19a8d0c4c9e85997e677741e3a9d)
(k 8 13 0x536570d1a647cdba19073fe571d1130ff89cae6a5755309ba96aba9c1c59858b34a3a6a9d558afbfe272b928598c75ac7c4ac5a9826b63c4c2ac5392644acf5636cc12ccd327d6a05d55acd3f4ebfe3b3321a093ada5cc19a829d83352869a90d183052c42f61a9d9edfd3e008916e156b4d106c18289bcce0f25a396905946d342d2ff1fe970ff0758c943d8c5a693383863a664f6d29722e2acff074e844d7aa760cd65612aa714ec514d8994d3054e14d4da349362ad4998bd4367e83a763b1b)))
(br 44
(br 146
(k 8 12 0x51c14acf226b18bcac5a5fe16b058f84b53a5aa7c2d2839fc89b1d3a089b4bfd6b2b58c6c166b516a60c6e0a20b5359e0e2beab1731568d2953a0e63faac1439755a756307059d7dff13958aec148d91b899feb5055accafad5fe9d8eccc0a6a3566ff89bdc224cf60905034cbe8f82a2432d2b55b3c5192b5588923596b15a817c978bf9d2573d59a3440867b2c67ad4d0971d293323edab346c7432c9b5a84ad36cf5989b10e4d9cc419c556a506997d6a156d350855a1d1abd136898a508f46b75964ac59bfd8e15d0716652d57332f92b2f7131ba5a87f1dc6e9ad1acb97ac53b0f)
(br 142
(k 7 11 0x33f3a8d18a81097628ab679c44f52b5fccb10d16899d2cdacb58f13468dd26695b2c5193697c4d134d11b4691bbf97d2d59636c8d4fc2e91acf41c55a5a4fd0f44d6aa516a065935568d52e24e29d11b6291b4b4b5388ab044cfe69ccd6a930b3998935a91b96b15020cb4b9562dd26b516a25b1359b15122273343c32e1e27b1b1661755f49cce26b5266beada10f134081c6cf8d18b6d52cb53ac1)
(br 154
(k 8 13 0x2671313a1831362c6c062a14f669cb6260f699c4e2e06096c7f629637f0b1ad8afacf1399889b04ff638da7ca28fe47d371827f50827ab12f4fe9db481fe8db9973b4c1c608b3d151b4ec4e6623f452671b023502c542858d153b130e215ec542c365b2b0cf6082acbea132c598b344ccb6785f83e74999674f4dd23e4cecfb119e32dbb9d5897a710cb31a9eb3b1346a145e94ac14ec3c1374aefe813fe26e5)
(k 8 14 0x46d0f034d8b1b4f834eff1f87b048785aa7d4747d274504fa8ec58d89bc6d0f8f84e9c41c485cea94295ca0f74da9432e8626e268d5ad36570d04ad6ac7898cd1bab52fead89b898cb44d9e22e7f83a7453cb3a7c8bad6266e8a3a569d8385ac3c45e276909d89b773a71063c4d6a15689cace546d356233cb38adace7b0f02754663dc4e512e55d032b898b115d4e8cf42ace1f3b085868b187d1c6d87165824d0a8d162256db4e9c52e28cb8aaecea74999ee26d9e8518ac14082153a2ce9d38ccc4d99d38ac4c58dc5d4a2368fd1c8d99e9f28e46c5ac4d3f4d226a38cf87852c6ccf0bf89a818997f34e36c54fb060b2d))))
(br 52
(br 114
(k 5 6 0x4d414ab395c3429656928b14ee5a28a7325a813fe6b13)
(br 90
(k 8 11 0x96b4e3f052370d22e1ff13928cf8692d18a67c34cf2b27e09389b1c469a6ff9986b0d64f61aa7316362cc69a2686c7c55a1acf0894db14ce3fc29cd37fccc8998a13f9ec14a6c4c9ec354f1b1ec745383db144998224d4aa782899ace2e02354eb399c74414c153c6dfe2c460b1424c49d9c576eeff31e3b3318a4dc53d5e562c62e3141c58b7f8291b8ecb6269f09b6989b55882a3b794ad1223f1d052d748faf64b8517a069dacabb3cce0b5b538bd4b5622050d2ac1ac39aad1ab310546846c94a1c755686b2d9f0f)
(k 8 12 0x26e95859cac59a7e6a8d166868b12ce0e166a531547418a729458862c96a759c1c29d1a33d4a0e663acd6313958589670721a2c566167352c58b134f88fadc4154e12b86a359eb3153538b759ac61f2d0c78d8998a7a3c6d0615624a96aad63070a15ec365641d0d1971726a828c52c68a63853ac70599c6d3ecd0b344889b154a4d6d214e3f9a6bd0ba2ba5d52846e1e44d0f59a9d7b35508b321ed519a27c4d62a04226c54f9aa8508189a965a47c284c58d84ce4b1ba3a0c102c50ba11d97338984dd25a3a9c69b16369f0a75e8a7266b3628b30ab99af4c54493314e34d8b1b52c7426669aacfe67869a94102d396a143fa6abd53c3e0ac1)))
(br 150
(k 8 11 0x11720c62e4a43daa24b0fa9a2e8d18e5a887b558243c359631759cac20a8f2ce2e12bb1cec9798b5588d63cce1ecb09da8f0f52860886a950a8fc3e0ad30d33f8b3d1e66868b528e834743f8c599a7e0a47cadad43591f3fb04156b19993347b2c42aa69b0b5558c114a8516a60c7e0ad387c6c0c54fc5d1b4e8ae98e45f8ab104d21a5d8293b08386c1762a542856d66b3cbc46e1f059291b27431e9646e668104fa4c5d8d91f2d422b150305608828b15a5334292b5ac6c42b1e9b13)
(k 8 11 0x99e241354a8523615f1b4f93311b99c7e1ec123646e5611b2b7291b47c5e9aa2e68da962f2b9ec3489852ea707066a368e89cace599882cf571049cce0b472668b8a72c5ff2b8d8d52f436a4d528a56e8cf26656ccfdacf51a0e638aacd35ead42568d59895a373d51ca18308ba8d59cbd4a0e7971a65f4bd7a9d87c9446d8a44dba2373d4fc8d996598d52f557338288b99e4ad565d27a8d8cb3fe6606b65aace24fc4be2733ba87fccc0b355cceee83c3e4a8d4e92b0aa8b8c131e2647c4098f13358ff1963bb047f9c7133329a2a93f388b7b12db11362a666b2590520a9b2664aa8695aac95b6c7b1b1ba46d332668f3774211a1c71333bbc3d6b1d)))))
(br 68
(br 196
(br 138
(k 8 13 0x19f222143495a769d0ba0d35991f5b8f6fa2765d2776f28e9309b598b32456e3db486d44a911b621ccf2b5ad343a875aa8a55a875668154e2756e8879e432cca3a92b5ab746da26cdb288d8db8bcac958519fd7d1e9475f4ca7286dafb2b0ff473c974a3b369ab103cd365e3751b2a62d5a72ba391354c89aea7fdc4a99a689cae761b68dd1c4f91387cec2eae225c28b4cdc9e8c59b90f8fcec6e953b1a8e1ff1387cbede4dc8d836da71b9b8cf8b5d8b6e57472a647da659cbcce17d3897d3fcacb332c0e37daa8832ce56db8baf49592b5365e08fb06e31308ddccb38bcae7a4ad130798fa276f2361673dbe91b1677d6dc5e771d)
(k 8 15 0x3fae31b24e1694cc7a2e9d6375511b45efa5bc3cbba4e57e5e99ad49592b7285e9ab174167b0d16a22e9ead51a236652359a0a3e5dff1b065ac56a4ec3d7a44ca3ccc19e67284ddae97a20e6eac42cc9a6e99ebd5a8599afa1cbca5a5ebd4ec3eca46c87a2e15f87acdfe9d6a834e8e99c1c8dc4c28ea78dbfe9a11f48a377112f699fe5b9ba47d7a266bd0ffafcf56b0f82c9414b43678a1b1e260693897ac58d90533e4e4942ccee51a4f77065c8a0b4d10555b3e6619ecb49c49cc5599051743c87abd2ce2fa5d24e0a7555ccc9e99611ea755c6d8233cb3a1b1349c9e84dc4d8b1b0cf8791363832e870516749c4e362868d2262ccee93d74a6cadff335a859ccc2e2b3d0d0dbba0f1b2865598220eab8d867a7a5d0bb9767a6b286a365c3d3b1d))
(br 180
(br 88
(k 7 10 0x1ff2b6694d72c942cd0a10b1312e1ec3c87d1c5991b49842c4d1b52c5ee211b4f85aaae570713795852cae2f13a6823d0a66a7c4951a31a4d2363d42c3e0b2d2564dc8d9279ec5c8d92d95d1c8993dce91b45c6747b2d4297dbaceee24ed2b2d4a3a76dd0fe27d2b1fe76a3b36ca0db4dcac6d9ca45c2cf172d95cec59e3695d1e9b15)
(k 8 13 0x22f1b354b520a4ac5aaac49d6a7fa6c346a90d82cb43de9a2f4d58b90f82c948b823f2b5a9c41232b3347b758a822f3d96df5aa1eeff08d83917296272d11b9e8954f5990b259ed49a4ad4727b1b2568de64148b71eed4ba3343d18b95abeb55ec54296268d8f751c2d55644d671795c369a2c68796b3d0c187c94628c5183634f8d30ab6096b1ba386ab061f2d829a418489b365a26eb58682762f250951135cc5bc6e7a3d8a822adbcecac2d79a2d7633725646cf61b4d52813793ad69b0d06dc6c47e37272eb2ba39752eb8523f6f9dc557a46c48895cf4ff4ec9445e7a8dcb5aa21e2363d9396b3d21e46d0f8f88dc7e7e2378d2d67b25286af93d4f97d4f61e59c8d99743a3cb60b71))
(br 142
(k 7 13 0x8da5a408f3151ba4bc7a194d29113a274ca3c889a1ab53486585718d1a9d13f53ad5021e46ea1a254d291166235029d2edd4166752f4dd4881ab6c61c9232a94338b28d5a89110d4553d4154a4145946ad6e22440ff29aae5631cff6590d3fe268d91b32c97c4c6a236a71fecb0ff3fc4c1ab534d3418b1b4886db152d1e53ad5)
(k 8 10 0xbeddec65f61e49c3a9bb1bb8b048da4e07948ee433ad656534829a4bb8b5a6dc67b0d1ca123179582e85d978b38bcacd22377d16b73436e24bc8bcac156692568197b045bd6b57e762cd2b44caf89d41b4e5f71093c5c669425a9a65647ccd17d95a8495ad6e34d5ec5463a3615b316262dd889d93d8b859cad1b10df42ae37716a8135564cc99a7d0f8db04be817582ab8db560a3946696a2d54a6acac89907a39ca44c63a36a5356566923646c5a4a863a36cd469aa46c89a7e0b7110744d3e7282d55659c1d1395ac69b2d))))
(br 60
(br 180
(k 8 13 0x868953142545d489c43ab4e2abd04f5fe9d92b5446d0f9ec14b18435669d256cf9392b24486a0e9d8d85eaac429ba5eb049e86f58d9ecac4ce7a7555a761f3512b44e5a25652e8f75067959479391f31522b58684dd2b6da7a2ec548691b0ce8bcae2b4d5e86790d43d8b2d6a8ab21a5ea84a38236276399a4c2ff1a8698266848afcb34697aa717a6099a19a755390f06396a149159b166a33c4367a47c48b166a33c8396d8c938436cf1b24e29e371f9a893a3edb14f1b96d1c539221668d2565b0f829a46d8b34b515899158d9352360e28582cb45363715b191f09ac6e0f2d05ed4db62cf4d8dc568e3fc20f1b11b7fa27334ecd44ee9a9a87f04dd34a73589cb419d17b295351c6728f2d0de6dc5e9b15958b2bfc1668d26c7a32cfe32c99a5d070c646acd5735055ceecb1506f8291f44c429ab2b9acb61eb1)
(br 88
(k 6 9 0x11b8388dc1d134f8d511b2fb07998d656166658d56eccc95c1e1e18f1b20e9f20ea6cad9b3508bc1c9a94dbfc4d3e2148dd349a8d5133c0b171ba6c1e562577d10a6ac1495b0a28ca76ecd61f2d)
(br 64
(k 8 12 0x95ceca7a1e45e572f086c5c3dbeb546a8b0ad46a51d1728f5d608c1ca81ad84d52268bb06fb050c542889a561ed42853553a46c83d1c43d3a66e248db54a38b387a170a2ccbd1074b73a5d355ba12b87acc47e1ac687520e6a976ba91133d290e11399cad424ac65e94a121d0a46c99a37674bcb18b387c4ec2256b36aa746a47c83a1e14c96c3d139983f9d4918fa9c4b4bd65b3c66b1583350a74689308d9f9baa75a88ac4cb797ea74e9474ec59a2a83a9cbba0e8ac4c5996addb09073742f63e5f6571521a4b60e6ea2b6124899ddd0716add256ae95d4aefb15126539ba24c6ea9d6a4fc8fc1c2ad67154edd447c6ea0e59a9c4d9bb154888fc1c9da7f155ae74ba24459a75ab1d)
(br 52
(k 8 11 0x89cac46e8e95c344ac5ac9e9a21f3b21f2f22f2b0bec5e574d8aaf421e8d2565ad510f2c687b067a20c5399e9f0ab8d97d89c3e5b05087b4d564aeb68994716621582a3ccd260b63fb342fcb3a68c6accbf46a44122cd3a97ac1538c1048a4c83a363687a9c87824dab2d42922b362cd44aa2a33c49b1446e0ebf11555af499ae6126a721f131a8bab34886727c310b44127e169940ce2d4a9248989f53848a9e2a122a729b133297424c092fd752370d8983ba443d8ba9f538d56b1d)
(br 196
(k 7 12 0x5367b0d0c7a390f236dd4e8879748db74576574d48cd45f91367867967332674d628679246289f2454e5d5a9334ec741d42454eb5095a9e769d2e94d314a6b4d7b1513d8684ec3d1b22644d7d2f429cbec4c1a8dc688fd1d9b4d0753f8bd6985d0cd839d5222365ec4d2ac19a91f166a7226cf046c6d33538b367ad44ceba9d8e820d3a4f4dd44d6a5d1134ae7a5f46b9daf62a39)
(k 8 12 0x4ae5f151171831b96b540a789cad1a47c51d1ab58681fe2f2b8ad3496860cb68e1832d87c145752213e4896320f4743cea354e8579669d2f451c2fa453a2275d20e58e2687a74ea35b088f99e911b68da75aa28e95b3429ccf9590da3a469a2261eaf463913c685e9feba7519669a5420e89d74dd14ecd3a97a9160cd45a85f4e84eabcbd0a7ae8a74e8b31669d09f5396789ad51a35b0823c495792f59a4425eb34889f13e11226538d56a8d256455b6bda691b0b3baa348a853d7515a69d44557e59a7432841d4e4be269d1a91b6e848cbc13d1e329fe9a0a77fd1c53c6f3ab52e88da75ab1d))))))
(br 154
(k 8 12 0x2cc5fa274d13e5346dc6d4e1e9071b689acd1b0d1261665fa954e21ab314e44d668d6288788f4f86aace563d58cb41d67a5e91f20a11b89a9c7b3d04fa9e0b2d42862cf44283d2167a9697434ca782af54ac10c589841da71fa3883c952745c938c199c4d3e0b18bccc1dcb656cd0959cc53566ff89b94286c621a2ae0b7111a5e8bd1299aa1105c6889a34429769a6688dd361a938f8a6a1a9f967105b3a350dc6c6c89b6e435b62fe0f1f226c690544e9a0eac166ccd4e11b137b9914148990744d05a68a68a4d54171a8d20abd1b6416362fd1311a85a68db6ac3429da629ca189b358a91)
(br 130
(k 7 11 0xba8b36289f51d6b2716217a54e8f3f8f8a3a4cb1086dae26cf9391347c53527171ff0f51e674511b4cd0f588a72cc55996a560889c9c9dc6d6b3d2869f93d23646d233fb8852a7ac187c948b99e628d35b48da0e8e18e46da6c10471ad2a29c83b14cf46889a1a29e367331d4ab5236a399e46d4e2cd62854f859847a9cb3608b358a161f2d)
(k 8 11 0x4ec2154b1712508f3a96a718ab34334e22948788de753f3b1076dd1d0b2d22e46c8bcec669632b048dd656a126e45e56b58a8b14348daa6237372eb2ba393d5d44896a719dc56e2bd0bd2464a095ace1e1b70d43e8e2c62e8596b542562fe364ae2e8d8397139431eae9bcac4ac63dad1a4ac9752c5e265b4a563c4cd4e7bbfe4a44c4ad4ae502ceeac53de5651e3e911a61e92207f67c9c95bdd4a4ac95d1c7bc5d1ab58684f922b511f9da3619c3fc5e56a12d61366f9592b12d959744d98b6b256b79d859cae8eb102c4f74dcae2e0ce5f65b2ba391f23e639572b2e217b718fdbc3f937170899be572d9da962b4d))))))))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 112 238 (0x1000000088000000000000000000000000000, 0x110111140310100000000000000000000000000) :=
  (br 92
(br 137
(br 123
(k 7 9 0x26ec51366598b2d13b1375f49e7a26eb2a517d6198a14a3152f3b168c5ac9176eac4047a1b767618b23619962572359af4b49374ed864ec60b2c9da6ebe32c618a5659c49da6ea20974c89960b2c4d92ec32e260acd8b1d)
(br 103
(br 77
(br 154
(k 7 11 0x2c287cf4596b31d13db08acd2e3a31c628b7aa66daea0673871179ba864e6a62df7fa5883d0c4f9c4aaa73654f6d6af2ce47d413b9432cf3b2aa59e73654084a9e566d3286a58855854a2a70f8fcb420541bf88db594128225c8138dfc468e2554bb6bce88d21eb121e554aa81b095352e4b51)
(k 8 11 0xa8af73750c2a35396896a055e11a37abd237116226f6b50d5e96d540e3512560fe794fa96ca4ac5fe3eb7c3c3fa7eb2204ac9024b6e29f2ca8fce4b2cadab3b10d3c89935459d02cd2870d699439686acac9bce495c345ed4b5ad021329ca040ab6740b55a6cdb2842b54c78fe6f12b43cf2a59e84ace29297d10d87d650a8125a3c95920d2d1e50aa5a8d040f3754482ce975104ad44c2255234316fa1e3cde4dc57e6f6f28751ac8b29e44ece6310da0a1d64ef51429413c86d1e77ac31514f4c53c96f2c35130a5d4b1d))
(br 101
(k 7 11 0x11d2640ba8d8e8154795ea4562304914c8b8cac8ead440b054a8f23a4c895a354a565412829a9322354b0f2a31d4282ad44791626748acca88e24b50d628469dc46a563a0c52ccb4c14c8869dc810ca546568d12b4097ac552a5c5882991d2a246555e89acb4da10cf24b414b8d629841fc86794b97511a5ad355ed452220499096cd5024cb1425d3d3888162a95829f)
(br 97
(k 7 11 0x2f4d31422867221e1f410c11070f4e543350acd863a4e4acc76ce45e6e4d69e272c50eed34d6d67b246305439a85becf359c8b38785ea3c3ba5c6b18e0eea53f92b6104792d4a4cce63b4b18a50535264a53a8ce174b325ca1a46990d3478b6a58e91f87cec969753f8216837562859d5fa0ccca5d95a653d7525a12de2a9559928dd2f6ea2f6ac9c4d3b5d04166a5bac76a32b)
(br 89
(br 53
(k 7 9 0x9ad3c30741b3975afcaca09438e8a8c7541ac92528b399a96f2de69a4f614e6474b0ae2be27e872d10ab0d4440ab2a1aa3754689f34375079b7ce58b3b0da3742166a8d099a1af52217a912fa4d5238728691a823d29691a8345aa8af94562ceca29a693d06562cb4128b3511a62cee736b)
(k 8 13 0x475172961ed1b3527659e56c511f9d91fa591d4ae9ed31414ecf64ecba069a4e99a09ec9d976d64eca9cae4651427d1e2dcec4ee8a4a9ee6a09ad461e9cd2c1e57d6982c4bd4895e6b3b159a0a472bda954506b29a933b590f47491058a44ee30e914792c8e8d59a9ee961394895c08f24673873cb1443d1d5a88ea54f21ed22d39d848a8ac515f8e94b9198d2d89125b4e575d0ee4789a891699dc48a3c962a23c92b41161af8a7d1495b5939a5cd4f62a2589512c68a20c7b4ad0656122570ba5ea5ac50910f887a949f2da345aa922d42ea46fa11ebd2735d3cb4e7681))
(k 7 12 0x76a12644ced42563da857a02ead63a7b0a62846320c772b4ad74257230915ecd542474bd4c9ac1ac7baa9412942f4f2a19c96b48c2dcee568116b3588110335474f606fc7a5435dacafaff1d48e56af282958506561ce764b159a096b9a9ad02a713513bafedcee23b4b4ec26a6b02f479ecee2771d1dd3cbba6a9dc7ef62828128691b38a0a76b2dfd6b13b5ae836714ba08a552d758ed7e5697)))))
(br 143
(k 8 13 0x588d32ccdd5ececb4943287775a61a5dd7a545bb411aa3a8b3468d32cd7a6ecd426765a8951306865d412f43bba6c1fc91bbb6c30eb8d0ea21bb71338b360dae822f4599bb711fcc10fe83166a7a2e5e88558411b88fe609d66b550dd2eebdb8aca6842df5d52da6b25ad3b33427697ce99aaea1b7714386da4dda08c10bd419e41d4bd9997112e6eaf6862bb699d9fc1b456555c6af4cd1558dd76ee334368eb5db4b166b3929e54d365a435b0c9bb584cda69654c2cd3626e37430c7c6d6ba1a9f711864da1c2a6c38daf66a5ec5e98ec30699dcc7b49516ea8c1a69517544d4c669dcc7b4a6cba89eb158e169bad6462cd4f21a699beace770f)
(br 98
(br 153
(k 7 11 0x1410bd69d650718e9c81d4bdb5d05598eacc8394e4e52e294b4a0e9f13b9ca5d9627c2a50ea56d96732c65a8307ce94c11d3e538816986d20d8634c46da6106c30813cb4d4b39bb8b126455d5d46db661a942653e97b49354accb839fc14a5319a830638ea9d0227c14aaca0457585a0847b4a7e3a352762053339658751418ea044093ed523a7f91daca6566c1)
(br 178
(br 63
(k 7 11 0xcd4fa644ed2bab840a6cd3bba5c36aba23b395d4aaaa44753b50672790aecee726dbb91d5d426d8e792a465ee25750da09b6d2a5132504a15e89cb0cf22f7371aa0972bacd5da7231392a3974f85d3351d2f5a62829b2f40e351cba7d96159abcadb707)
(k 8 13 0xa0ce471284658975997518659e1c52b6d063d16634e474506994c8f11eb33a8db2cd221bcc7418714e44e55265c796a9d44ae822cf3a4acdbb88a9a6c4db6ca6a2a0c2f6b26a883a6d5e2a4ce976a214d458da7c87832d6142a2a0c29a8a9fac9aa56426db67931c368af2288f2bcf32309bc38ab957238b7b3a6c9f1eacf561ab2b17b3927a9ce749cdc40ded391d172e6b03ca933b59841b0cb36d99626a535145789dd3c41cdd237127b550b5ce9331d2464eef69ace45e196970f257c8cbaa72b33581ea0c0f73a13b1ee7545bf8dcdd6e29f02ead73a4cc74918bd9ace4876f0a5c8e5610e4b246d5409521025898c36a944fc1d360bbb4eae10eeb231ab076d9392564ac9dce47b871aa54dc4356569cd1566a7))
(br 158
(k 8 13 0x3ca6c214fe60a64b11822c4fe31eaa23c531aa60843a12c61f352aa3559db49551526ada40eac1aa887421fcc14cc741a67f0fe23c9ad3cd743277754e6ee1fd830a15e8bd52c87ac457b11a6452d6a9e5e46474659fc8ea9c529424751a45d1d15ec42a5a61b51a30c9b509149baba137434aebe284c3a9e5e0e05b95e5d23151ce8456acec6acd4a89821aa9c984c1c694f31d0b1db4dc44b821cba971e9823542c5672310a95a1f0718ec12fe666ae2965aa1973575aa43c183196660b54bbad3570b3305ab6b123cc8c1c58cee669f431325dd4f598d55aca7d0e462cccb60eac2e885588b36a84f85d4cacd83973584c95442982d5538a186d1e54a60ddc529aa4b4d5bfaae43e8769196ba90f2bb7fa1c8c32d3e6dc1cff41)
(k 7 12 0x4096a474f2b321e0815ad063b072824744f8f32d52827c79a0cb450f531d8391dce9c45c65a43495cb68243ccd0b387cb66a2341aa063a2c41a94125a46dc70a2771db4acc565418e8a589ba1c772f07ce81665d40d04141598a0e760e811ac7762852760bd4fceeb22eebda0dd4256971969f33459cb49699b3540830e9723c21a7d972d5289594e8109f4088152b2c4f8b73a8bbd04b740ace3ac1))))
(br 88
(k 8 12 0x224dd15f7d14a59b1c41e363565a1ba9b0fe6a9d48392e99096956e21564a89668691074d9967f3ca7c938284b3d8d072e1fe41c92b3f69a0d7e5a2cc9b6acac6383596e85598388f4b099d356fa551466389a95567873c8b8ceca9cd6360b7dc67630769a0d0c9d859da6835f96c3c35435674a646cfe30cb35065733282599174d6c2294b3428a0a143766b6118d5999a19a9b08d59a0ecb92dc52237420f832183aa2f073fdfc3c9c40bd3fcd5551ad844d9b60ca26c8acdb8c953e3741af479672da08a0e14a0c1f628502cebf49b2ab22f4dd1bacd2d2c29956e6e220f6757ef32da0c96564ecb314a52566c702ccea5dceac21a43757a7f3c8951ac16c8fafacd0ac313b5293b5a56683b2e1f51)
(k 7 10 0x41c1a457cf67f52b6c354d22a582b3041e574ba083ad9c60d7c1d59b399a86da945448f0ea6b40b04408ea2c3572774f34982b38eb4c2f5b61067f1b65566acd3041e2bf711a6a596869d8487aaa751831d0a115f236daf5525f4834e46da1b1d5f8d31467b08db6d0aa50d350c1cc110a10a4d1352d8854d4f79f2a865d6e853583aaa485aeacdab3d))))))
(br 131
(br 103
(br 145
(k 6 9 0xa70d323b4f2bc96b31433155e2f7433158654d4b0de2be976515f4769cac30d6629eb39a89f62b2c5798627c41a84aeace6a14739acda64f443b0c2baacdec2bce757dd87f20c2bd6673c1d1e86bb)
(br 149
(k 8 13 0x13330c6e97d4c8af435aa1638b133b597b5d30c97591365656609bb5b4c57aceba619bcb5ace10f9f1a78b15927a213ca6eba11f69a0c4a8de9b047b4ece546bf9f041a55a73361a9430d8a63e86186c7d9c61d4da634c31f675ada793b284e591b3b4c3a96b69db4b3d0e664957d1963d059e4d0a6ac3461b76a28114952c59943b3949566bf51ae84f6bea1dec5982b37da1d453d4ad5d871d1430d53277562acc53b4f161074310d4185ef0683a1aac10ad550d1a5158ab30de67d06d357886cdcc983fbdaac0f39352ccb356a35310dc98afbd89f0c6955dd0c6a8d52e99a4ab4cc5aa615e488fd3e1e427478af37acd36544bb0ce19d1ed31761bda75708f69847aacb3256a20834adf6873303b418a8a6cbe143bea0cce0c61f2ca6747ded8747)
(br 153
(k 7 11 0x46a8250e6a9507f15936cd71b5d16fb694ba195d5642ad034b1ba5ed066b39023d0c95558b3cd42bc8e18d0618cff433162ceaf26b4fa18236a38b29a7d7627c4a93e4b66b673159615e7b272a9aac142835d9569508f3daf5a65752d11a2ada7492eaa589aaeb9d5e82f6cea1d06ba26b6f969e44b4559a81bddcaf69858a14bbab27946df56747)
(k 8 11 0x21f3507359d1c2ce2c90747ac85986f1fd2b476aa6c5991d2731f16605293d678b258514f6b35781fcea3b08e8fa5406e7937acd374769d2c2ad3d9a89ec3d6727b35476ba43c55cd5021fc5ac9e8315e15f8339acc238734a966ab15da98cdb3834d9c4d4eb534a8730e6174da254f26f59a6e8e2548e88ed44790c61fbda14474390832f8be87d1f57bd84092a8f69895166671474092a5f39aaca08546f7173b85f26a8709adeda631a0c34c4c8bb2d3090a294f29b4aaed8743))))
(br 98
(br 60
(k 8 14 0xb6cf5350915ed945e8b69b52d9a8858ea0432d7a95ac46366a959760c68bd463a0c75f0972589ca5ccebda3d6432d021aa9109195a1e871024e4d5599d70616669d2d4325a436ca9ea8f2bafa2e3545bedb390b195dd57b4114e9984dc749c9aa912ec10e3a475228723a52e8275c18a1c762e47414edb2786da3ea7470a133836d2e822ea368a45540ce57a11a4750e8b88d9b71d5ed640d56da1c75c1a2e2ccdb32d7b411ee743b9434ad2e34d4e13647dbc6d96669a9c6a859cae82136818ee0cea8b8b312ba094c48e72356576508f6192b59c7d7b870a3c8c10e869b6d8bd29440863aca9c14a3ab6c8690e3aa06be9b69843a6d964d51d11a45c0cd5236a1d4b591aa1dcdb52d05767f1665288129ccb01b54b5954aed0ec1)
(br 47
(k 7 13 0x54a9d4326ab2a3e08d4097b355067226a9b87821e97bf287510a98dcf63ad308ba5c8ea1e3613943e3f4313f8ea3e65583a3c6d36c314b3068bc8d334b9534db2c2a51d10a8f6181fe3a75075a3d4c8e8fe4e63ea3d0d360638ed2c355235323a4767a13231c6d4fa3c8d4edb123296822d63a294da21c304da8da94123b8cb50e7554850d23b89d46a94b48d4e0fed352a1c5068a28f1b3fa65b6bb)
(br 203
(br 96
(k 6 10 0x8707353a04439234cc565414d4c65ce46474faec0993992b43a052e10f230cf8cd0f334fb2c3a902214816a84cd2b2dd1c2e9cd32b3)
(br 63
(k 6 9 0xc590f23539434db6c33827d1e5a2ca998daec27c43918c61368139b2c6aab2356822644ad0ea72561d499a3a6db60e6a728e8e95310f2b36e829b4097ad3)
(k 8 12 0x6ab4e8edb04fa3db634c8f886db4dd0c4f5a696c8ca09538f91d1aa3563a214d4b561b41a88bad04a0a3b5154ca0d767a4f5a956458a143197b750b2acad269b568f2b1aa8e8a3d956223a8745cbdac8851d442a5ab11a65d8876db5425da6bda08226832b50cb29a18e842ace8275139506cabd45f0e28f5126e4dd41a3b4c1868f6d8d328edb4dd0c5ea5a17b4769c8c4391a21d4e30d1e23459ac50a282d39c8732ec4687542acc96891a0873a3b4daa48c9ed043197b47bacaee23d17617a8d8d569d96461864895ebd2be2857b590d34b64615757dcc2c4d5c9cb65771a384086d2e99a5ea848b89b5451b14951bca3491cb66a36c598264bdb3d1da74b26f2310d4b5320eb0d2ca6a9b6e21237534caf5ecae8345)))
(br 34
(k 8 13 0x4f4acaca4f282cc86d506b36d08697b47ac848af6837508daca6a2d63b6123a3691d48b542d6ca19b354750233446da45ea86b24750da0ce4a091a504504da66e54ea0818ead48eaa4659b691438bb8b8db32c50522d35e81a6bd50d64284ba1b669a45ab410db48ac47b9d12b0b58ecf5652189bb783a932d3538a726e3e26d6f29c8ea827518648a3ebd45c7a256972565067ab290c48db61aa7569a9c05f1b6199614f1d6ddbca787147a1a461774307a468bb2a5425acad862573f65848b546a9b4475aaa92a23368e8fa048f95d2d33d13e8ebd69dc45290223a815388e99a810cd99a7d962942248736d744f89fa0c7576c1)
(br 216
(k 8 12 0x11abb2672b14f584bdb8a662f6a1b2c8c3fa6611b5935577171719e83a8db46dc4a5a7e34cc1d0e5a81a8c7447672176205a6d517b3917330d0e30d1e713088107527d0252d9c5ea84da20440a1d834109ca04b1b285897a34d4317a6acaf529cd1c58869a857b23b890d13ebd28e11243aed4b2d0354292b19a43ccd4736a36b25641824d40d44b506db435142a363a09fb3a1a2736d436ca57c3049b518ea0436933429512575f21eb218485167409b752d512d38aea1c4da10ecb10ebb60a94968da136c32cd0a6094b13f2b12b698a55da1cb1d486d9c9d44b95e1969f2727536af68211)
(k 7 11 0x9ec8c2ee2f6509bd08c15dd6540c744694220446943954396f2ee2e25c8d2857b3512b1663fd0e3a23f439a8c14b56591dc421d424750209f1b54a4b5028712b50a1ebdba8d32ec8790f409b44743ac3457af5a6916a8a72ec27d02cb09f40acd8213340a1c436565d9d44ce8632cdbb7af67341))))))
(br 93
(br 163
(br 76
(k 7 11 0xc39fcac5f567284b3958c38dd7c3997e5c431b83b4abb5916b1d8d89517130e344aa265a27c4f85d41a5408e734a9fd834314e1ecce20c185067f0fea7a9db604e62d2b17d2e84eb3a086d5299c8f94226c2393767a09fd2ad3)
(br 85
(k 6 10 0xdb0d32993536d071b0c32bd0620c41a86be354549b62850dc1a0cc3a89a72b0d2b983da5429a7c4f9346aa6a4fde4b227d43330835493e2a49f578a929edb15e9f2385f9a6319cc2365631a0d2b43)
(k 8 14 0xdb3f8f6d31a71b1a620cd350846bfc9b59cac5988326c6d9fd4a1fd624fd0c4f8d210a96a54dd58850cd2092890f242d46b31d14334951166a19a63a1fd635f27a58dc51a63166868ddc0834de716674a1d84ae8b3af2b4cf45f6875d10e845989b09b549fc9fa19a63a1ab2b04ab5566d31aab98af27d1343a085491b1d2f2b4b54576668dcd44d92a12ba89a6b31364fd0e3a2fc95142db9a9a44b52a4890ab126a14a6aa55a61829513657acc9fa1d072a1fe4db4c0cf4150860afa26daa733fd672b135286f2b3c6c13f8b3f89b2cc60a7f665842d6736aac3a91ab694ad0ebe06d5095150c3052ad3a0a9430e360c22352269e36873512a375222cd0ab10599a767173a8c3412cdbc6d0ed211a69cad431664b1a6ff041a9d1adbbcb56e275)))
(br 153
(k 7 10 0xa10d34caccac9421a75d59a73232ca2bab2a942353211a4925b5152d671b1714a698b99fc574c3b3d0c5753d52c61c7d2ad395d044aaf25891f0b1a192dbce550e12a63053a1a7d56075aed0e2e32a6e9b443869504eb5d9c8d50256cf518dcb44b455b56b2075968873cb04a1349b45dc96d663620c7761a371b35)
(br 143
(k 6 10 0x50c0fea56985ad86b9d441dece17417d5661a974ed3958b6c34c7d74174db4396f3bb0e87412e64b44fd86b9a35591b620c7710e63d2a5f61d3c5c418275dca571e8bd768735)
(k 8 12 0x54ace3a1ab5fa0cac183a7a59835ae9f231a64ad1748daa14b96b4cc5d0e82142bcc8d439ad748ea824dd4f9192304da561f4117d3185d0eea5b3c74ce885b089560cd686c3171a19439190d50e3a297439ac6c43aba5990d574b36d82a50f3f698acb0c10adb03ba2586b9a96e341095248a590b710b5a590b416daba4fc52aa4db1719689ba091c283834d8395050b0d61c76862c442b54619ab59186136b30aca0d0b0d6a9730c169d74698954db0d4b4106152d4a4f9b636c6a5d4d555c60d2b3f8689b04ab553e4698c095b9985aa3fd827559c76564b55909ba95860d546dc687172e6a597308e54d2ece3745488342a35433504a85d6d359c1cfe1a25a69092b39b7712e6dc91b59a1c763751))))
(br 88
(k 8 13 0x3746db34a18bd6dc7c286362a71ba88dd11b92b3432cfe29c919fd9b3db8a7c4d99647ca8b2c32ce661c6e6a46c8dd0e470f0c32cebe30e6654c4393355d66a230f439195f2ea96a660b36aa5cc39ed0c2168615459a5daa0479c50ac3166d5969bb51a0cac5981ce7edb46ea605ed3697619672b09b4bc6ebe12b6196613f59c1895a14dd1228d1b6cdb898cb2966618cd4b5b675066ccd1e59899b34d230e3e5657d3744aeb23553e6db36a6aba88ab2f465d2c5446932a57d4d5733095655565e8b4aae662f5871b9a80977d4b8256565ea5e36c3066a7e3661a6c4cc952a6af9584aa158627ca9abc958daacc9af618c9f26c7f30b6e8747)
(br 83
(k 8 13 0x2a6ab34c9592dae854a352d8db6c54d2b559232a35d2471b6d8a969a848d8a354db6698bb8d547696d391c3453c87d2e461a6d52a656b32562361ff1bcea0d236d8db69953081a8cac544a88dd4f236ff41b6c54862c967f20db6d3508cd54ca99538daac15753a8b6e1a03ad450a54cac5497adb0aba9a5623e96d359d1c51d2b559474ac43aa5a634c5e8a3b55354faad424d4d303ccd4d355d1c34e8f2b59ccc54d36156d5a88259335908a1a93ae2d4b0e72bbeb55a61332ce561232b6dd4443d5652c52d47bfcae5a1b75352cbfb1612275a88a9c37672b6ab4e8217adb4cca985594ad3a3c6e6b1f)
(k 8 12 0x304bd07350d83412a6565532ef430c6a9cd5571b282283439ca561cc67cbe39aaca997ba1a6e8edb17a52e7208155d4e1e17d539584e6ef43157539a8488e6ab1592ea5a6680766192a9454d2ba0a652a35435436a9696ab28625aa5061be94224d072e996da6e8ed30d3096b4d335911ba18c31871b08d47e2c1e5877d69af68e1332d6accad875110f45cdb08139cac9598c2ccb651a6d87431563a8ab5288315395c3c369d5322cc3392bcfd64959b625d57435eb4e8289))))))
(br 135
(br 143
(br 157
(k 8 12 0x95aacbb1560f2cf2ea37569a8b1d76731ba63a8c50d0e0776f11bb4d6464edf43478cf4d829f69acdd56b01e6d273c3d0e56287751435b7162e6b6d64234f343bada42db6b2deac97775a896d2f45bd2f412ea67ac68615e6ba163b0c2b2be8beab5e9530f22486d2a4bda98a911ebd95da54a56455b345a4933d60839902ab29c2f7594aa6d9ed31824d6a25b6b250485306869c8c113551559bfb4ca9ab2304d5a196d4d672793682954169df5324d42c6e2296825a469a366a5f2823066a796282fdc5415f4be961b895da0e4c2fabdb88bed0e821a77b61cb9e7eb36902aa3425c912fafabdb88bfd0cb69776fa0863adc3697ad31a6638bb1b4f28dace86eab3)
(k 8 14 0x2acbd15633c33d564fbd855a55660f28326433d0620c6f59b545644cdf566ab26ea6d3053b05a61a655b5469986bdb8869ddd69acc6c2ac5da0d9e17a790ab26f1ecf306a63045d936cf6394b599592ce2f6d259c9b112b35ed8bba8815defeab05f52899ac841a544cacdaabb04da5436aaf022cc264cfa9aef2651ca7d4ed34369869b34a1cf4545861375149ea630d550c3b5e5c21d377fa18d354c61dacb58b6a1a95c7959bfd0f42cf28609ba9b3da652c96d4c2f69e3732da9dd45b69e5fea74359e4c60d755ae5a54eb22ac52f2ec354caeaff6ba1da65741166678598ac89e9541b3d765ed612eed0dfd560c55984967a6c4e6d2b596933d565ac14a5f19e834ad4cc75db0e8659cc132a5597ac314a21d826ed0c0db25b482a50661a1cab608c36ed4e3735))
(br 158
(br 103
(k 8 12 0x151598b35fe7652d755fe46cb12a2824d702c30c0b0d2b7b04761e2d7611b7b34d4b24e2a78b69aec4cad22bb2324848ce68558ced662c4bd8da16757504f2c30993f9413c93536b4d3628f7117a1877d52a8f410f260cd49d859ced7628f755442cefe10ab3c3cec4eea38b3991d04761a9423d1d35bde845da972365d0c50d7fb88bf8d5abaccbfd0efa54c30ee2a9d0cbe869d76e37f9182eb8fa1e849684fb552dbaafe15557f2e6becec3a1a94556861a75dbfc8e832b)
(br 88
(k 7 12 0xbaae6b318607a85b884b467428c351cf343a0826d7613e4365d0c65a8cc35291b12a5e936c34b80f4ce96a3c4ed47ba92b316a25053b1719da834396a140751eb168250cc59a9e5676917a30e7959b7413f439d8a1a3cbaaf5865d8bd14677099a187fc3a7d9619d2d25a2e32d62a1425d8a34885c39e56723)
(br 83
(k 6 9 0x9aaa495a36dd1750c5599a74f9da362cc5fd7d6acec6ad065769060d867615352d677f9584cd4cae8979da96b313210ab39ddd69f23)
(k 8 12 0x256b307723c8ba0d4a17532cb069ae73b59ddc32e768d9873066a4c8bfcec5fe772b16e4368e9ad0ee229f3b15fbacac698b30f2bd61886a6460a959743a0da450d2b61850e7747046ced2e4742ea87414c9ad6623a8d0c1b8a2ea512e5993e8ea642e852d04f2bd65c8c91aa2132bfc8e56254c112a469a446a6446841aa48d349337d04c97e77715983fc6c2eb0434cc123660a94da236852366d46dc41673ba8841d0e3632cb3609a66a0badce7630469d3e46b327646e2ecb157beaaa08ddc54baf685ba1244cb2e47438e92b1865e68f4313b59ddc53e760c352d7c599a6d59598330c30533474d465e8e26d86a5a1da42156695afe5a4609a6490995ae045294757532cba1c8e82bb))))
(br 163
(br 161
(k 8 13 0x30a91b2c4dc6c46d36282992f5961312d9d8c3d05716589b32c3aa76b3c284ef0f3519669dc465d06d223ab346c46d3ecb91984185864d842a54a517b236586b0b617dbaa5ef635b0c11b7dba8bd3484b4c2c52370ecb59ac42658655834d2a258d6731873597c0fce62faad662f7412ce59cb3a54fed34d8b327c067e39cd6617b35c9c5bf26bdf1d3e47060c8e735997c4d9876765b3cb38434f94113e32eb3d06d2a518edd02fd4d2a6393ecf4d85f09ea90cf19ec301853255b3d878f2782797ea69505f67b1d06047699ccc704cb14e633cc74d97c17c9b1683c97d6730869c9c1e54a4c9cc9b239bcb38890e68da789198b9d9ac4ecf26f23a7d66bb)
(k 7 10 0x9f91d542c2b391e5c5e941a482ce4f2358a3c9191d9d893c8cac8c58eced977325a26d9e1bd7626d4e2ce962f4b134c4d9a6a78dd9c32c3151ec314ed314a0f6c25845bac4356a269aec2f6e2c5baace760cb4f8c51a6bb1a73b59dd6474f))
(br 168
(br 103
(k 8 12 0x61a76cb2ba0735586aa0676b32820bab38ea6da614abb2ac4351d30959505024754163a6c2ad1a21536b36193b11a0e33b5edc42365e2ea8d2f6775918a15942a961a2457b410bd8e6c352852d06b2104214e610aa5bdb0f431d65d0c28775d7861df4dd030d0f5ebdb88b36a8a5acd530aedef5f43ac8b308d428ddba97b7109fb88b3beb5417d86698ab842a06febaa34bad7d661a14092f7fa1d667614a892869f17fa98c5a18b454d6b2f652d0d0a62dab0d18669af6832b)
(k 8 14 0x30e60cee9f350cb34cbabbc749d97a256712158626a8d182a52eabd65854a94b31438eb05a77112e528d62154e12ebd16f4b89742acd86276b317a408793054b83102529755ed0d961023ca9453b0452acda74114118e85968cb30d7a46c34936c34b8c29e4618c3bea34287856589561cb54a50c2370a526764ec469ae86cb2b229d7a2dd2518a85968ace0ca72b2bea34496832dc2cad662cc5e96f59b0dbab116229f3b8e9412829d9174ee87592b29a93bb6943bea3450d868dcb450e830d5dca99a64ec86a3a3fb989da2e4ee569b6192b277438dda54a12da0caca1892d06567545c50d2d1433586f50d75b9a370a23b75346a19ac8edced33b5984a9438db5495a8661a941674f9d84f9bc65a16871d60843d0d35046ace9e1aab395863a6c4291ab3a1cedbabb))
(k 7 10 0x17f9da46cb12dae80d6739dace4618ebb2a61e58e9b13b26d8eb3031d772d139a09e537676193b0912352d58dc486861a04fe1824b15d3bcecc3628815750d4b537410da1dc369e70e60860a7c4dada7720c5993ec596cd59743)))))
(br 134
(br 145
(k 8 14 0x46c9bdec234878e8ead313753db7470baa65719387f0db4ca24685aaa09d6860ead507560e8741020f62715291b7117e6a89fcacbe95f41a1a667abb053c97b48ffaedfe82b894f1526ada63a2bb1d27e9ecac2ee9e075265777f475719bddc5d89fe4ccd658cb142bb9b9574fe566f1712bb1da794f1aaaf1326acbe574bb28c9c742ee8227e57d072a506e27512b9f93750e365a5b9373592b37196a64599b632cde15f2ba5af68ec516b27e9eb4e565d8996589918665c7420d76d512b6989ed0d7665ee4b224e1dca3ace86bb1435d9a72b193629474f686cb3784fef72b14716e56b328ea093f8eb2c938752243a89929513472833da1aed0acf)
(br 141
(k 8 13 0x2b33f091b494e132152c55eb0eca32aa523e5dd4b530bb17695e554b436a831ac518b2ba184798b672dc2ed2ba197cbaaf513691432f8bb29daa0bda1e367218b2b30c0be9995d0f0a47d3730ac697b43bba9447d366591fa985eb15873facd1ca187923434e6e1834d906bba1ddd4a4f4224c3a3cac6a8a4cf672075127068318a0c69b7bb0d1337b48d3183b9835e0e8660d960d69b26ea76996f2574761b14ac94736759147d09d4a62a23076943d64994aaee7f1d)
(br 149
(k 8 15 0x1662cee267af450cbeacd9e2e2b328621566cf06d95f7124aeed2d516b27aa3dd6d25d44ca567e5a4092d5b4cf49f969b8d458a1bc19cd559d1c69d5c15dc1d44aed1efb4367c743385a53fbaa66b226420ca9618c524567755e97910621566cf1673f6a8bd29eaab5469afacf9783165a991a634cda3ca9ed505ddaea234f42021557a1a8d0c55b4ef626d4329e4b536b312f6ab4f26cf14396a736916628497355a60cf26536b330ed69ccfe831f11d12e4bd66996289f9671d1439f8c549d669929596f72a2a3ae6315861b6629ee1539ca9576832ea4e5755db0ed216b4aaecbaa5e099baa5576c39f89ea143a93f4a8a3a6ee2bb099a09aa327471ab51b883cb5451eca26683870d52148371bf98728f71ba8506f74797b1462bdd66ff)
(k 8 11 0xa54ab55771f23f2f052cdc0ea8321d2b3f5dbfc3de6e5d5418f9370ab9b9ab6b4e4069b56837f8fddd4a25a184cf8d5bbdfe82354aaaf65f1f59b6c19d5934c62976a59b85db2e7e51c2cda71d0cba3a3abb9394125b2f141a8da45a67297b4e3f4b14aa08995065e06599ebdb8d1c2f571a8973545475d82af75a3b2d9f1d93869b3c156bd17aa517abfacdb7470bb6a85de4d9eb485de2c408ab4bdeeee16f5dddc72b3a9cda45d8abc3b3d8609961afe564c265539b4a9453d322da5569e99c98428d2992aeeeb36dd063f43))))
(br 127
(br 141
(k 8 12 0x634f94c52a6c61a4634c8e92d14a8d92aab5127e9192335cf5760c334e8f1d1239da7f6526a4fc9fc7535a38a54d42facf3fb2d5461d4a61e7e2ff35476473d62b2cafa8eb98c5619552a35f998ab047af562c317ab28b68be99152638ab3caf6b21a4a3b8a998ea24186aad1ee217b5fb294730c5568f338ea96d22ec57d573330d822bebb25eafa9c23b515d8a74bd8b8318aa382fa6d76c314e20d865651d17ca75dcce7f2b)
(k 8 12 0xb0aceaaaec136759b93f6589fb2c9f93fb2a8f3769b144df4aae8a7e4d6a2e36b29c9b96b53d66bb9e949177377bc8c6a82a50ab3a382349b61a466b0c1136d53a932b32a230d233589eaa28d13e4698c9959dd57648c1e5aa4f6e23434760acc919865a46acfcaa8d5a8cf6e20a09d6a22655fa3acd836b1825ee8e2cea32f6282f499acacdef2b11a2d67b36d8a24427cea4cb05761aa755442a2d55da54ab9e86d86b1835d5dacc2ce72305b557481b0a9c14ac50c51e9d5679318a09fc18eabb598bbb6c1d4ab968a39a6d3614bd4f51a796b1d55514e8f08f2d7d53ab26c59b8304aba8a141acb35da3430576a90b69d566c51662cc55a154e1ac304c6b35ddd65733))
(k 6 9 0xa555ccc30d1b52cf5250bdaa8992944dda53f9eb2c2c35161a66545336dc7c5d8ddac8dd2465f4a9e5c6592e1377761e654b3da08aaa4b991963fdf43fd657b43))))))
(br 84
(br 143
(br 130
(br 93
(k 8 13 0x2944b5aab318e6acfca2a7e0bf3fbfb4cbfa6e5389fa4f7f69d2c4b4b6dd6a6304d32a65f0c155a86b21836d17a565bb75a88acb546a8f25446ad667e968ab355836b044db42ad4359a9844af4dc879acb76a375c697d354106ab355836b04191c89a9844af65facdd6ab3315d27f59085639ab51c6a8e2f430d833728a635aaa71aa2a699e2c8e2ad12ddba93f05e9bb51d18c1bc94cbd8dda88d59fa8c6ab4c6a98eb3bfcec6e8dd5589fdfcdd6a8dd4dc60aac2352a6eb548e5a860e24428dd60aad124b4acb4e1b431532a687418a727695698c5618a2b053b51c3696d2f582107516ed4f221a633f59b697ac1b284cb141667ed5868c707d9f8ec4b486dd6a285069a5476995a86517a628eca886ea46ba491866ea144a86d095376da594395d2a62545b2d162dd2fb05131b)
(k 8 13 0xbed4c4d6864dcb4cfea6db26aa9ad210ebdc4c6c9a98a5888e8688517b754488d9ba389250db488db34609b138db499811d8b538da9c60cdc08159b06da4cd4f7909966983693a89b26e9fb6c559a611c62d3c9ba25b743060da5573325e2d72f3b8c5a98c1187331826ecbef230d3f0dd60cd6d25e49b8a79fd94bd9374fecac526e60d7b9f97b5d68689acc6d075515613693dfe96075bfa9e76182951368329ec5936a5a9ea65ac62e7e93dfc2254e59cec4fd065989fe4537ba93fbfa0f530c216ab3226fe9bd0db62ac1828353b4c29da78b2a6bb9532a622687775597c1b769558c529da73b0c734d6a1132d26f0d6293f0d3bfc1d9a9b8dd1c12aaba19070b3226b2a9cec2267743698314d34dd1c30c8f350ab318389828929da62da5f61cee370f))
(br 135
(k 8 13 0x2f435712b0895a1b4c30cdd449aa29eb257446d15659c8b2ac42fb5418a8361af67b1b0bb6e86ed74b49bb3d06d576d22a251f16a16088d98ebb6eaf6e211b317516ed74bbcf45de7a29cddaee24176dd23df5aa17ac11660f227b4cc32cd83890a5c2aef3908dcf58a305625fca75eda6ca3542c4b32edbba10d3538da37716374575886e95c6d52e1434d9a46eba3045ed445757a89b6da6b33b1762ed561836d53c5d93912b4f55b4e862c2a99ab7b06ed3ee22a68b5edae2634cb88aaa0d7ac306edc4bd9cd0c5582ad0e61b06ca0d5aeaf48f538d82859ac11a769374608d3538c15d9b44a94e176dd0bbcdb04da236a720e8453852acc2cd5dc4944528535998279c89421365db1c529831bb4b167735)
(k 8 15 0x354c52b26aacc0c54cd64d515661a7ebd95819a62e0d335909bc1b5418a8361af637470b8db44fedb436d86aaee662973d2f4c18bb97c41b0d7b7d06297c951b6a79e889968bb6e86d97ca1d3c5d8892fd06c35e89b1a627a9b0dded4f6adc48d94b11286c6e7e52e720c5ae99a9b1565f4a5b88c35ea2430d7b0d95d668e14f5e8abaab6c9f89b6996d1aabb176aba7961516734304753d569c8a7a342373634ef6ab5dccc4389b31499b4ebb238cd053af4eba12665cd56376e3790c35eb16731b9ac1c354bd9d8a2a375150d6511d4f9a8d55944dd33b5af7592c234daa8d88e356f2b48c53046087f31686a7dc43066f1711b3faf506584238d3c6ef2c13acd6aa1d4a2aba5155dc4b54a5d943558a314cf591826e82d26ea870f4328a22cdbc3d3ee2081b09aa8dddcdd5e8c1096a70aea96d2c59dcd67313)))
(br 98
(br 178
(br 137
(k 8 13 0x17527a9da64b794b4ee373921a474f2aa89cc749d939bc9393ce95911399aa3b55bba94c3ae2272277391ee1d71bb83547b871919ddc545c9acc334e21c5755295d295aa2642cdaa6d157958d503dc3a961f3d30e44b36761c452ce49eb566a224c494a710a5c6d373ace4998eda48790d264d595887d4cd59c89caa77126e4deae2af53197379c9fca2a2e3a858e24e21e4654c887acdaa54d453567387458d530c3d89f45a4d5e0f6658a69f28ab896b26f57c195c8e932435aaa76983c8da272659ea949ea1ad5037a2cfe142a720c195969f21af6eb23)
(br 134
(k 7 10 0x1455dbfcb4c3c5867e0bb4cace4e5461e24f1d69d2c32679598d55667e0bd26597471aa3fbfed32b2ee28f2b15d8ecded20bbbfc151d2fea9987479fc6c46ca246ca2a2cca1963acbcf212b87a942bb895295d1e5aa751961e4fe43c459966505f658ea7997a672a0f243a944ac9e4ac793ab54a2893cbd455999699c18bf34c958279468abb23a87969208ac9c4993cb2d7b23)
(k 8 12 0x91a7efe2f68e48d479eb2c619aa2d35d4f54a52425c38a273a3fda57b2b089b48b5b096917a3c844cfca4c8c751ee94b5389496e43ada5831d18b05ea736965d4e4e1739fafc19a5f60b2e362e73f2763fa5eff089658d31232f2fe7f1ba4953063b2e676926634c69967479dbfe9e564998bf5d474aea3a4cd9acb0acbfd765c5b6306373f9bc1446da615d08160c76924ec5d87919517239edcd662c263d2c246cd9cc6c4ee364ec9dc6ed216345312b9d1cb0d2e473d1859789cda593a58b332669dfc698790fab159dce7652d475fc0ff19ced828ddce4749658bb27a9ad2ca28b19ea6b2309ab4d4e2c27fc8d961d49eac4a51326a9028b59cee9e153b4a9460cbc4198630566ff28a7f8a76ac8e570f)))
(br 158
(br 142
(k 8 12 0x20e715e4308e4839493890a51051bc923a4a645e672c4932868a5c4d390a58dc3486b1257ef250d1bb0c1c5bd87b0c8f72792465399648ccb838856046adc6261d421cead56941087f0bed505f6a8f4a285bcd54528d52c23fd326a944388c14c9f42c2993093921a7114895a970d289d41aa453c836ce25eb543c97aa5288971a0c120a644c8a4354a628f1b3f89b21c5f12646cc12fa645a5142843ae27117928a14659fe35626a5161684c11c843936d518446dab7928844daa71b89d47b6918646cfe055868cb871fc3ab5)
(br 154
(k 8 11 0x17acb0c1144ca48d42356d21944ba46a15a6e254d1b1236a858994d560de569aac4c30cd091c1472b238d95f065ae8dabd2a646ef6a79d68e08db56269b0d5af8d5438ff194eadb1fe32b2d3e4dc9194b7f93f03b91e9e36750e2146c2bd1555a47ad55dc1c8991b3560e355619184192353d848db04bd08d8f50a1f582b1029cbe851eb56f235461ec32308d9b4a22f46d32e4418236c6cea41d7aa1c48c116d38e2491996639fe2f63649312ae9893a8d48f563610a72cd131eb56d30f)
(k 8 12 0x1234f9531373ac8e563fca74dc2ab5333b2e8f072bec4891cdc16bfed224632c4996c8bcfcb53e1d43a8c1d499462ea723aac4c11f23166ff89896c8c4507a0fb8996a95970f0ffb493934e464ec285fe1a6995d49b9433932c8e26196d318622da73723c4ca722f68b2866e47c8c117523a8ca1242f89229b4942ff83af4191289435d3a848d66993290748caa85369e1c5d9fc508f21765f32dd4538792be4683d757a48c38d5455ef23fd0d27c8bc1c52c8f72511071b717aaac47a2269f069d1e0ebd060aec4eeeed387817ed347838bd93f172d33b898f6e221e41e8f4f22644ed244e0e9f0b1bfa92145b5956272328e133871fe470d069d1e0ebd272838b32ee460a54f94786ddc8ba8f070aa3aa2e61e7723968513040933a9568f070ab2350836c713a8a448d0a48c4da84eb5db48f712d5)))
(br 163
(br 130
(k 8 11 0x53ea6d314fa1a7663a1acb2660bdb4b2ea615365cce9e1555a59753436872707f4be924cc13ecb698bfcb5673ba7865b066eff1396594f4ddb62e33734c4e61a4b5feaa8a9a4e6ecba5830dc6862cc1866ebb26ecb99c1c2678b6589b4d533838b4b2e9241ca714ed303fa4e0ea4869cfd4e9b0449fed26089c8fe9b26aff83b2ece304ac8839837fc1a4c30897339b8418e3750bdacce42b28326efe2f4298fe83b4a5c52449b2f0e2ec9b3fa943fc1c4184793f3b6589f69b06871b)
(br 134
(k 7 11 0x48d1b0bb9195d2929b8de542ba96c6d4a03fa9706afcb41fc8d8d72ab50289641a8c3269c4ff694c891aeabb186a107a0f2bb32f1b695ed64a4aa2ae92346c9184b8dee4f209ec38a4cbcc49577a995a85990761cac60d2659d3f4ad3761c6c46cfec3c8ed31d)
(br 131
(k 8 13 0x75272ac869a866abd11b5866ad4ab35d2364dd1b9c8aa84ccb6b3a108e9955e176af9bce6460aeaf6477126e2be5eb4e37350bd5084aef29996d646b7f0c35e9aa23b950d529af73a1614cc74ca8bed560858cdcff25ad5b8861af427b5430c30e366a94d7b9d1326589969b0415e6e7f8d36adc43e17b590db5ea5ad516246cea2c25f5ecd46b692b25866a3064aebf59052d653227dab71968279a7550fea296907b37514d089f55ced6491834c9f37aaa8b7118669cd57a2731b09ed53063557a272bd1ee7417e467f8e984509aac189bb56e23e82fd540bf71aaac5356685394c45b2c23d5ed303d45b0d7b53)
(k 7 10 0x32c35466a64bdaccac306cb8d9379989f99d1fed28319d12e7fb4b0c6a98297ace571d0a7b389aac59659c4f1673c986922ccbb23b23045acd4e3fc6165cee9e334304795decc919843cd248d8b0dc4bd26a8ee55271692d2731d30b2e870f))))
(br 153
(k 8 12 0x57c5667e2db51b59695841dd69b6b04b694f2fa7820ec27564e6f1d2d24ecbdca8b4cec3f982ffac96f0c1afc6c646ee4ec8d9d4d5b4ce66a1fcb325aaab0460e54566ee61272609892645a6243a8a2a5264922cc25b05ab698ec4c246bb5eb1227c9c85f6aaec4c97a1773795bfd17ac88ddb58d0b08cd4b6364f308439871b3b8cba9d5446d0232b1b3a8aec6d7b399ac1c20e36a49592b27f04fd66ba96b066e20e28460a26b337c6865d3d372d266937aec6c2cf1b0c25dcef37ac8cba9c1e7216960944a9a4e81024b063620e712a632e4ec140db4206724bd327d236159bac6e7e196531fe0ebd065b064e32e0e264cec1c83996c18db36aa1835d1ff4f1a3107778dd0c3f92760cde3b05)
(br 142
(k 8 12 0x4b505105bfa949a9053bc1c44da409e41a94a241c32e0f2d4089dddcc4a869ac1c436128669a264b54a43495bfc5aab39d9f96d1ff7112d40d85591433be260e089618f4b89d421a75cee244eca361b49c486a7e1de0e5c4b08893fc7a86946d211b29c34b322630cef0740a144ed1b107699c42cc715e68683bf853db7692cd3f16969a3695c1d4e63434dfe51127bb9956367e81a4b54b9895a36d51e8cbc3852887135032db687fa36d332e0a34c46d7f96c4c9d8dac6cff256a1b547ba122793258ff256a1c1d95052d765a3c934093c4c6cea529432cc3ab4daa3d3b9552ab49938d3126b891bca9d409a711d5a6d507122a96d2c1)
(k 8 15 0xb3a938d29e9da2f79071529076ad6489913529135985dd2e0f3503054a27c7fa24eb715894f13b89b2c9f10e0bb7fde69e26d3e7517960ac2a59a883aec50d764ed3587d3c8794383a7daa1d47f9078d92450d9623743879434dd76c120ea79791c53ed5828f49d8ff1493b30b891133ade44fb56e207160a9483b56b244c4ed078794acb2274f2a65c4608e281296269f9a841c5271071c6b545e596197438787522576c1828b41c49a20e60a7c89d54ea1964ace3712ab355895502aa053e2369f69b060acd1534adaa46c295593faec96c3e0b0d29e899139d93b2aa61dbc7f14341aed4a1431fe360a5a1dd64f0513528ae24ad2e44bfed24ac95c3431b556a836e86835bca72e2bbbac167ebd))))))
(br 93
(br 163
(br 131
(k 8 12 0x9fcf52d0b3289560769fcf5331d0d38d8ff9989ba1c1411aaf55a460ed3f8d9054dc4dc6d96dd0c32be361f459cb5fe22caac8c9b92b7f8af3fe3635bf8b9dec61849abcc324c6c1f4bf28412ab1662ccea2c4993ebfed2237834ad3502bc93838d9571d9eb042388dd0d060c62988b2bcdc23666ab1131b3e90d2474f086cad06ff6591b434436460f66515d067d538c35fc61cdcdd1860b8db389ba5329c558c30e25846aff2ba0c918c320d8950eea3fe7e0e4ff6097d42bd24615ea7ccd23aa92ba194f11c48d4f41857a0c8f431432f8839585792b337952fa66470d4a83dabc5f2470d53886cac414b260e1a9308ed325634ef61fd3f434d87b2674f26c91a9ea711a2544ae55713a845a553282abd66d5)
(k 8 13 0x32c17dba5f8b36ad0c32f162fc894fc9cb76ce15f33266b2afccbaa8c109bc1a4c1baaae548da8cce6e2f44d97aa51125f93b65b04b384de0ef24497513b31e0cbd65b76871b01965f91de532544ab12346d2a308cb9ea663a126a1c6e0a2ccbb9364167f1b19515e66cbe54c8315e49caa652b236a92329c9f83cc9e46cb5ec3458937126cb528cb4ae7e09995c7505598cb11641a941678d9f50d65cfd7a26c20e573f14f99a760994ac3656b36a92b4cc4b46991ece34cfacb093cae3ab360bfc609231aac14a9ba3753634c91d3d4e2872d304a4a8625ac722e9f3b0d553b4d6614a4b726b323659c8c4191b4491b91af4638b3d0e36dd27a4ee367fb05970f))
(br 153
(k 8 13 0x15f029e87b4b054e354afa7f2b1aa60d3d671d1669c96716665c9c9a8dd5f85f65c6eaa113172fcd506855edd4497e65c6e8627e6ed546e9f4a1083bb95f6b04bbb98657d0c4e5ba5acd0a4ca560c9cff1ba3742b8bec109561f5cee294619dc9f9ba610dd5392f2a044c76b33f3751b1b9bc141b4bd8d86088d57b7556057a36f6396a85e8b3b4b0459b55fe105578a4df44155627b5d6ae36eea5236374b6d5557598b8a15542c4bd8d850af5ff592aa4f43fcd257df4a795e7559b564627ac115e60b74a19599c829d0f6f0cbd3ad767aac6c5096960bfcaa96613ddae352a10f5553b566b07)
(br 158
(br 127
(k 7 9 0xb30fa1f6e2b10693e923869671d123958711234597c91a0e0e41ca1538d30ff0d27ec4aba41d8b59e367d65af448d2b86891c360e2948d9a7074d8626470d5392315f9593b4af1248d5723b75b98fc9192d41c7a3132386d7566d5)
(k 8 13 0xb9d0c17b6bb4cac9b86254a226d737b485473a4a944999fc6c8d92a5157a0ae944be0a25f3a82697c42aba494ca55ab2315650d2b6a89db2e3605285f37dce76b3bb8b7236a525614b3b59b542e6a707eb36a9171973b8db06d22f496b1c116a559859a9656d52a620c529629ba1c6dba17360af50d1434a94e0be3f1a6cfd7566d527630cbfb2e871b91c3ca18d528609b2ce0c3751343499ab718d9430d586c6c34cb39584ab4e86618aaa0cc32569fb4ca5aee254ddbed0e36a52365e9aadb8e85de6ed31826355d6ad0c9fa96a1c6e6a2f45eaab3717b0d15ebb85ea0ed60894350e57877a332e962bb8f18657dbc5d4bdb0aab77a1c6cae8b350cd22969e21aa729ea1a54be2ccaa8599d713451669557b564707))
(k 8 13 0x14e20d2b836a8cb5ecfc4fe8617b3f95c9c1aa2cd0a6ed0e3a9a86eac495a842156163820a941bb1d9a85f52d3daab31362b26328d9631cd559d0e770f06ad2e5a146224478d9ab431696a8294dba191c257065ac36373f15f6a9b6286868b36a9dc8d52cae3a4dcd529616a3a6a9bb1b9ac1c588868e33f8e8a5166b1475821534a8a713f41a56570d0afd26569dacdaa43486a9ca15ebfc28687cec20c89a1c6dba14e69051a9c3426f3b938cb8db7446e6e49c65c6e86bdba93710723a3b8d9574310732e8626e518dc344de762f25162636dd4294326c8da9cdd0acc36361269b15986a56870729236e96436869dacdaa08932e5b4b5549d849dfc778dcdc43e369d8d5104898e97a1131b6ed0d8305))))
(br 88
(br 163
(k 8 14 0xcb00bf694fcfacb61cac53dba7f80bd33cceaa32753a1c9d9632d67064f173365d5499cdc5f8cd4d860a7d97438dc142659a5a5536086eb2c65932cd1665587f65b06e26a865b7426e3645b3418d5622d96bd4889ed4c3359632dbb7952432dba32d2366a4423d2632d86ff1232ac61d7eb2156c1136cd30c1f6f2116c326eaa59b2ee32b045b0d7e0711a846b0cfa8b65af4ce5fc30d37371b74f038a6ee22ad825ea241f54e61967233a8db036d1b21d0d9a9b246999534d9fecb4fc1c22d822869b8d8839669561845acc585699ea0f4b04dc1f2607f17ecec141d871b0b0a3cb0a4dba11e6324d822c28f2aec159d0c16789a28b8d8461ec38913bb8ac3434798b18b4793f438dc8d970f)
(br 153
(k 6 10 0x15948c55997352b26d959658c1354968b5b2d836f06b61065e9eceafc6e6b1315641cba8cd60c9d962fcc332e37051672b)
(br 158
(k 8 14 0x91dfc91cdc529795a5b60db32dc646236a79ac4c189a9b6c19755a9c6c65c8e0e594328cbb488f6ecd44daca11b3fea46a91b3f8cb60de66b55342ca830596658ba4641d1711f23d490748c9dde65a29ed223ca195f47995bb7189a7c29ebe596ae5ae461ab7d296a9dc60e16bafa471316d17a6ae26a627ed590d4bafc1dff2b0b357e2644d2bb4852ecacb8b82cdfe50efb690cbb4865da4ddc195c182cbb49fc598a32cdfea79d82654eb31662aacb29d7b7d065a3cb3c38cb6091330ecbb0862e768f8dd9411f43658710e389183794c91b838c30a5a9e8f5e71230695a3e86cb2bdc6461238daa2cb113538a19c460de597a11babc91350ed35f0306df4b899aa5592350cb0b5229ef3538dc1e6b0f)
(k 8 13 0x6ab74593128913583a2779051a3e0aa19b632c9ba3c65d0e362775915f26ece47cd62622f4336c9b8cba1c6c2f4e213524ebecb60c4ee29f0cd4b6e29a97111b26f61d48c1187a7d86f3358985de871b82d541828f2ce261645660e4b5592c8b8b2d1f131aa46acdff2b19628d7741c59b5461966295962cca1b2c61966af8afab2d89dcac9da6b134584aa2424d4acb8db065a25c0ca13589a3ce230d13a165b057a0e2bd05559b041833b5851e50d132269da2c0ab6f29e76a3a296f24c0d66b138db2dbb0f))))
(br 83
(br 158
(k 8 14 0x27e9c844ee29ca2d0687c8c44d0f2586092321d84dd4fb2c4ed238995348c48cfa50dc4918ffbea0e0edb2568782f5b653c7569c1d0fa382f9dca59d46090f2e7135be5c95a1e0eb535772a43c57722aae54b4df532214ddd0dec0eb0d5b8d3609131473ac1c5083d20822cd2c126c3d6789918106a16daf49193b4ad66b77fb5455453c8dc8eaa8317a9f838c117a46daa3553e57483c6ceb55898cd069e7d82750ff46d96bd18248d466995f52d3b59b561f352763044ed9761918a7c8daa0a5cee46cb8d8651a71b14f2be46b31822d5a68f838608ca7d024b04fb1b2d6919a626adb5e8511e5828f0c146eaad589820f61afa3448e261f5461078923db6bd12b5997ad57f834d1e21093659a448d96bd2c257d6e5eb561b1d)
(k 8 11 0x4dd1d1a617d975529e1666dd3e3a2ce56ff09bd660a1974f9a88113f592b26ac8c8d99735aaa570712bac8d59d9075bc29982b5abf61060e9eceafc6c5e86d2f48d9d583399a9690756aacc6272a686aa32cb33b8c6d848f12649356d2c18ec4c26cddb389993ecb0c169d9eaa126dd9b830695cfd9a48d971b86811e6327e835eb6c608c149b2c2571d60acdfe14f6aaccb38c1045acec33ba7b4caa99334e365cd4f9d85863b8991b2e1e2fc4156a1d4a78617fa0d7adb13e489233e8b52f61acb0ea5a94f60b4c6990f34e0a32c65a65822472b15e22e9ed36aace0f47))
(k 8 11 0x5641835f8d8752470a0eb9545ed335117ac865adac19ac1c34c418eb6d60841b2d9a32d071971b6ec14132c10a9b0557353560e32c65aeb4f50c2eab3a7a6eff26e65c6c2a6ab608a8d3d970782d1c4d6261bb35838c12348d88307b36b2f0ab4b34dd82ce465a863766e31d693545b56631d3765b064e2142fb7447cdc5a8c1659bb438d88f0d53069eb37f86396165da4d50cb312bb951d09de5a686aa23c7f9aab3b4b04546be197678bb76271d))))))
(br 88
(br 164
(br 130
(k 7 11 0x4ec32ea31b0a89514dc6d235522e41c9dc5c9f8bf32dba50efe356ab1ba888d50c236913fd5666bb18ba182ce76c5b2833c5ea8f1625423cdebd61d0c6ec6c2fb695e85f4a765d85bb3ba8c3c1668fc59432cc6589159bfe762cc5d9960d55ddde87079989f14e48e546589f4de7c6ee2c32d763352d4fe0d5306b17ebb316cba8ccc4882260e6eaad5e18f165744baf444996dd9dd0e3747)
(br 160
(k 8 12 0x14b09b92caebe2573305fba865489d6dd5ba1ab7d2ef6f96d1e870704dd96c19981ab69af8c1169c3af75fb5892d7e0f3d95c4c9d87fa6ec5918b35d8c15d45d64e62af4154cc9753248b341832791b76aa334bd17393ccc6699e5e8c59bc8e8e375cb1518a18b15c481e47ac5ba96f54c59c9c5999617b938c1c5b2e8f430fe31ebac55e8c326c48e2acb14745596c166830ecbc5a4747968c544d230b35b9572f77509d9747a44cfe60e258a22789afd4e7b0f)
(br 178
(br 60
(k 8 12 0x11359b5432d1eb5113959875d4c3923baad23d87b1449cc5ba8d525687b14421474ad36d525612345967875a61ec51ecf43062a4d82cd831593889cac2670f0f628c13146092b246b4c3d8a3d9e95f028e5559b061f27be9f43592b2ac0f596c147860b2c225866b0c141d965f9f49ea5619e8e8f2262278b358c5c3d1f513f8246495121569160e2cfa51ca3c3d1ecb246978ab43d133190f22e4d0423fcab489f4aab39393d4ada521f690e543e46d2865c3ed27f16643f7ad2cbd8abd0679598d8794717562cad22315ca17b150a39f52233cace529889cacb0aeac6c3c0e33b8786795af462b947a1155e811ebd91a2acb939f4898c3246cb87b14fe0e2454fa4ad0f478a3a450f59af4e5558ff19e919bd196b5be8b3166c5c6c3e5e8d)
(br 76
(k 7 11 0xb0961a9c9c28b7f93cec3396e05db2e6f7f28f6193c8c5d95fa3c1c396471320e06091a219eb14a994ba2c9e46246c5059aae56cf978511825e9940c333b14c266a34246bd3099a48c93acd82210b35e8b3338b3316de2f4306eab33ea46770f08b5e8c566866d553e2f4b6c1d76091d158a93b2e1f17)
(br 68
(k 7 11 0x176d3754957a9121e43c670b419f0e3d46826e566743eaa20f4713b65a370f28e46e1e51d0f1edf48a91b87a371243c468ff6992b34a885e8f61e0ab4798b2b2cebb1026399a2567a23d7b0f25e5d97a28e6743d9b55388c7334bd92ad42a27f315962a69fd55699592317ab5127bfd562a2be7f8393b071a88b393af431596cd066923d2994420b73eacd231ecf61ec1)
(k 8 12 0x18f150db66a449e82890760a557abb02ce46c19e88ab1d9a11e715ec3c43d020c2c4af4a53052a182bd182cd38891c4c19e5612ac15dc1c48cb360c3ccb7d059b04ba33449cc528af5222f4cd0bd1ea3cc538da40fe59b05222a2a7091b154e8b03d8a833a1ecb60a3ce224447883d1cce4ad1b196c1879c59b552aa6284798a6766891c4d15728c518a91166bb11b478c9a478d3358b0fb08cd9291341c9da671504f6370f668cf72a3c4887372acc72866c3d9e91b17128d))))
(k 8 13 0xa728e306a2cb12bafa4630cc0855e555e1564f97775bbd0e8f072be9da4713059d0e763fc48cfb279e85cd2365c9c30d1e2ad66304608634bd67ba9a497e1d9743a38dd0cb6ea3c939770cadd24acc4793b598cb1bd3cb745fe7769a1dd432cb33389dc4ede4bd3ba1b06a30f1534ce5606b8d9b659d5538d444fa46a3d0c27e2e50c3372b2b1a154f02cac6e8e9b83933107afa7691a672b89b549d90f8987fb145a849a1aec62cae660c55e859bfc4cc8d1b137b93f05e5872d46ebe0afbdb043742acce5daf4be304234cf999e6fb75a1c1c919759d82cce616691dd6760f3753051b61af6870fa386eb0e5d61f3b1879d8e54ad1b6d0b516a6ea6c9f97f4cb123964a8d9dd7c48ca2cedbab392baaadc4f87fcedca54d4595b162b59))))
(br 172
(br 135
(k 8 12 0x113af891c1c799adbc2aa571fe995b860a56a7ceebf1512b2656e33416775bf98689af686186572644ddec8986edd69e1695e9bb75bfd0e761873b06e9873b89a37a141e6b1f23653d1f5b8b392d83c6d3baf859912bd2375d09330576dd2360fa6e91b5edd4d22ccc718f7d5845ec6f0ecb166b88cb46ebe156beb2f0a2eb5332d1bd0c96874714219e8a902b5d4860a4a71969770fea133a8a8a7609c57a16b5d276409aadd09a35e83d4cd56ede41fd7a07ac30cf4d8ff53355baa10c1968a7142cf4557a1363d4bc8980f57ac3a9a3cd56e9c4f2186bd3743c986287536e9c45aa3465a5a12b1360847b0c47b2d7a187536e95c4ee9e283835ce561825ebfe275f25aa0c1d122a69507f26c5724b5fae97796ad4183139d88f08f61861b06265741ea632c25596b5102c1a2b74b351)
(br 137
(k 8 12 0x57a6edecf0bd2a6dda099916f59b0677152be28289628cf19659b0444b165a0f29b0f2cb276c16e8cb1e460a257b51062ac2b51960cd02c199a2a2145b916c1448969833314199df5154cd546e97a26e9db04608f49db74bda882f6a260cee2b710b527607b9d2367f259e58a33257d833b8a8306bec32cc3050762d06662246e8c992d7ba926e3d16757e5a32c2be5d40b05ba5909be4efe4dc6093735eac1cd7a2f48925a9eaf3b18231421495be8bac19688394559b151a3057affa8cac42850ceccea8753be89b2fc25d66c511b24b0eda2cc29536cf052d84b2bf1794690a5e4516f28d4cb165a15e9b136bf305ba30c45acd7ae5)
(br 131
(br 93
(k 6 10 0x18c5fcb44caf41a65a8513626e5a33d171fc1fd3ed56e9351c455a3446d9612c5f509fd7a791ba12a3e9666a2541cc5d95895a3b74aaa3f351bb433884a9747d2f41753e4ab74fec1)
(k 8 14 0x934cc4a9171b23613699a9b6ca58cb2adbb41267150610fe79629375d686bd07a6e8895957a17a55ccdfe9195150c9b1372554217a61334e2991566d92d59850dd57a7909b658734cd8617ac37f9432bec38d8a8b34bda9a268e04595f2adfecda89c45ed56659fc65a6c3152e32d3609b6d4944db2ef21568b2f4e228662af54279045aadba30c713057a91860e2cafcdc2ac62af5871b066d46e250d7b53a38a9d445e986a9d1c59957337fa24962672d153306c366a66ff48c50d821251a3165a304cb116c36e8cb2f6ab2f654c5f426c3a8a2c65b6d9b472ccac13791b348962a2a50cc18a766c6c54d9a376832ba88ab0cd40a6acb1567fcae660cb6e933196dd266cd3fd44376eb430cd6d88daa6ff65b146e91b073408fa448a15e5335366a6e8e9f))
(k 7 13 0x17f1bb697a6ed0c728c10c12cf3fa3d559651c59cc3a3a66890cba98ab9996961b045b6a2a38afdb6673f95bfc979252ee3e08db6c5c65bfc18a9f166bb7fd3c19fba973bfd4ca8aacc75dc7e761fe9f11abb99862afebf18acb0bb5b84291ecb62d3e4628eb3276a3d4c6e9532fab3bf9532eb7d2ea5d576bddce76305510a9aacb33999c5f5677b97c7c312c5a38c5a2c8e5715))))
(br 76
(br 188
(br 137
(k 7 10 0x4f412d83cad0f9ed7c4f545b28a5cb46d93f3db8c5c2e265d0d65679ee3144f9ab7d0f25556b651559690a32f2d16da2df583719ec8c468e5a192b43daa19e919fc1bd9e55e4745b2845c3ce50f79198248d9fcb14221e7b8b65a46c55e47454697cab8cfaf89195e877db8cec4f8b5515221d49733cc166a5a30cabae67305d5a8750eb6966bfc1a762e744d9365a66b567b41)
(k 8 12 0x5eaec136c583b6c47c1be827fcac6788b62c8e1e82acc24462c8c314ba5ed060e2ee0a257334f5fe0ab51462c8eca26cc5a0c1c4f91f5dc149b6d13f7f85fe3ebb0bd60d1e0a21467ad45983fd0cb761b061e9509f828c5031b168edb18a335b6910db6287d4da7e0e04eeca4b682c559c8d1b87a9c51ca38bbb6a3466a6c0ca39d95223fd3ec5838ff0696092759a0f470c12374341e8ebb8291b12d32956cf12748c45c6eaa12747c8e9e305611664aaad1ba1d1c4a826b05665e8ff46d76276b3182b4d0d234fcf61ecb))
(br 196
(br 176
(k 7 11 0x13b0bb3ebfc83893cce2b470a9c4e7a247075d907a3853c8c4ee7b1387b544f6469d923247155d9ca09ea8b1b3058b07a388d33454e0e19a7f304c3d16473d87d9443e3f0517a13e87b354214383a2abd5a8ff3545b9b620e50e1f3d919d65a454bb02fcde0e4de2a9116645c3d1b71)
(br 56
(k 7 10 0x8aad4e53342a872db432d9e8aaf56a43d9b4519a1b6618c31fed2c54b94f50e46145b8a83855b60f2d0db11b459b73712d455b67517b0f6689f2ac3e9071ff155e9fcf223c43d1e62d942e964194839557a43c559648a82b4546dc56b3d)
(k 8 15 0x14741454d8a19ad5416879d6144ce0b6d25a668166752545d9f65ac112ab518acdb8cf44b4cd2d45a828609f4cd6ad741bd8210f5a9767a45c1fe2d3f8cb47ad41358a196c5d3862934dec196d040fb5db4a0a2d41dc579756b3da0f046685970f9d28e33cbd72ef483e168a43c99adb13ae844d2e59ddc8991387c8c27c5f66c1c43c9f66ef46a8723a90a1756a27d0f66da67aa12da2875311a4dc5b476148fdb6e243c87a2b7121f0505dc16fb85176b8db6ba57c3071b3b24ea1d1c2ed2b0c16696b478391b2d465b061f65143b49698395391891d4e2e2f5fe2ed0f498618eb0720f2b2ec5ec3cbe3355d11ab58adc67a10a6097487b3409a2ea558225412b7d9e9356a5909ea4e4d1758243d9a7513654cff628899d59a20e18d82655edc68289)))
(br 180
(br 176
(k 5 8 0x13783d1c2ec9da470f9e94341e8e48ca3c1c72a8e19d1a4de4eff5edf49d91b0c193b2e8f05)
(br 56
(k 7 11 0x6184693e734592d3f862cb5aa24667dd45c5ff155e9843393e728bd1ca5d0bdc69f4fe559e41773d4688bcf6ca2f4b8cf68220b2d0c39ea86bdda8bd17a234db2ccac4a97abb27efab51b612d83b6c26f1541db667a38af4b48b13d4548aa2ee25917f28f0745907315b66795a1ecd)
(k 8 14 0x1050c52bd6a15eb59ed049691b25aaaccc4a866b059747828b50e49b87589b142cc65b15827d06dbfd8acd26ea1b0a336aa44d1b117379ea36e215eb53042d4bb3d2be05d354de95a19430e8d3c4c4d628bb33a54cff5acace5b6cb683d9065b34b59e8bd116c530466915579839d14705787d0f3b2d066a362e4564618b370db669268f550b56694349d7a20e89cdcff628b5a0f370b2b546cf6e25b57d143a3cb4a996d32c9355828bb11e9b88b3fb341562987893af60ac1b287f974166562f576b518a1d527268ab3fcba5eb043393e216e222ceacda0a24a3aba2be1372b20f476acf6fa50d9d01fe8e615e91526f4766d5414e4ac1d754557a2350a1fd6a1165918a9f26e22e266766cf6e21e4cd17a2266766d5427d9a29c958792b27c7589cf6ca3141fcc5309cabd0ce2ad3e10a672269fb8b3682a1)))
(br 176
(k 7 11 0xa1afa773d16a9d89741cc18dc14236dac688bcf46d92791af460a0a97b36aa728cd05bd2d5391cf61f6519a43d1a0cf87a3450e7a8f9c47d9683151a5e8c566d945ec7c5a90f12322a7d9b3dde88b855668655ed54b56092f1559bc4c2859a143275e89ec3cbb46c8e2b71)
(br 68
(k 8 12 0x2ec8fdc454d5f8782de765d51b91c3eca237651fe177373fe474f1b68b97f7fd7c41e467f9753fd7619aa105b66cb53e48cbfaeb5f2762ed1b91d0e1f53b8cf4af85ce4ec191a5e2a72347caf89336e2e49d4316a669fc3e97ac191cf497a269593f153bfcf4ba8aa315873791c56e2236cd2367f22a83b049f9139e91b9bc5c334ea87cbeca4dc8dc7c60cce0b5524e5a9552143289f1d556c12e84aad65a2d57a19c7517f8a865a268b47a7d9b41)
(br 56
(k 8 14 0x1e466d54aaa7a0cb635764561f3d2be08b308aaa19fe4697d557b7d0a1286b53343362b6da2891af4cd22f1f02ac8d7a48d0f1d59b15aa848eaabd11a142ff065c3d45456ab235e9842470fa18bb08f91c3d1ab5083c8c91b6e562f61ecd9edc44573a1713956bb1b6883cdd3f15746e6e3fc8c87cbeaa16a20f55d0c5cd0a3683c8e7b6516a15427caa7f0afaaad4ba18aa19432fc8c0b58a97057e56b5c2ae30796835914b51541bc4f977233096b553957a1167543d9b41)
(k 7 12 0x227552da4ceab052fb41099d560a12d8f89bb362b550a1d7e5a1b64aa356a45c8dc8c8dcdc304fa0559b13aacf6e215f815c4b5abeb8cb683d917a8f96db2b0a17ab6dc5658a9433159d39495a1e0ab15b8b368204fa2cbb30af43393ecd28245d418fa67bd19b85089a7d9a2ed7b15aa941113aad9466dc4a08aad044ee265555391dc6fe091dc49f9d976bdbac567aa1)))))))
(br 68
(br 196
(br 160
(k 8 13 0x83b6c54d378ac8cc28fe4988f3fc6db1e7a32c810d28f3fcc736e3f83f9268bcfaf753a8c4c2bf3b48e2a82a0ebb05462665668968b489b350a286cb12616cca97a6565c4d820bda8a5ab520e1fe2d9697a09f32cdcab6eb05760eb150cb511968987f60b74b59b6bd48dc447d332a69bc8e2a31543246a1b7452d8a2acdda1cf44596650d567fcb60f4702fe670bb85ae8b3b1c62982ff96d445466e4dd5d57ca8abaafec4ce1ff5f96cf6264f49b8b52bf37d899c5b6fa156dd5b6a743182102b5be83fb04a8b15ff2d83cac65a26156c110a5a8539d5823d08b31c7f8981e9e59632c42aad825d9e8169875f14e7509b16ad442832ee23aa145ac596862b2c2773d899972d1433fd96c1668a1b2c5d9875318665b1ca1830686cb3f830686cb38aad7b0f)
(br 178
(k 8 12 0x23c2496b9d2562d66e0ff9dd3ca9caf7a5a462c3c9d99b95c573abd01fe273b3053e0db8fc5507a3b348a90f0b7a447b6962851cf2cfbc832d8b4f28f375e59a0becad373ec5449d7b05608b4a4443d8a3d05a50895b06fb8514f4ae1e0f32b89de4bb5d24eba81f6d32b0cb18f871e8cb3fc3d8a41c8dc3c8391b879259a21e8f31443cca5e90f46dc46298e4a8f56a09f65b14315970f60cf449ed2ba9518a828f7dba98c3e92a7f48819e5687a3c2f26746d967d0559e857c54153afb6e0f3d3e8c30fb535edc407d3fb2d7a915a9072771528e9120a36d429f43d9b25)
(br 184
(k 8 12 0x7ba3f4320e7f90724b0b470c589a8652e3f6d26e44cbaa5b0fa193b43d058f9230c1cbd4cb6cee2a4aca1a4b0f256305693766f15a3d74137b4e74a194316a71dadd42d4a1c15835d22a28632ad6bb255e90724a9dc5442a4a911054294392a7d9a05ec3d6b7508f47e77152569791316f159d8b74be0ac125e21f1ba3c95ba286314b73a889adf2ac10628f5827292450cb4e2e1e7f86568ec183e741e875608899fe852264ed2b44ed23fc96c116e148ba5620f1ba38a3e2cafa1c965b511079588541c66cb48aa0eb5a98af93f13052a15ff0f1baa9889b62675bea3159d91b14aff1079b9ff4f14a26f153ad74969ba528dd4b4ea46d4e4611346f2a93075a9c8c4698254e2abb05a6868d4995d54e470f8b8bb91bb495346e470f2d236cbe12a5e9c56a50cc560c1c117252a8b7608af3056a4ed23b4c568f3d)
(k 7 11 0x16a5d87987d7c5d915958570c12ed7e1f3b2762ce4e0c36ec1e87472ea89895bfd0f44d433f953166bc827c4279115a3a464a7d2274393d7495848cee3e196dd19657a1a2619d95d1c9bb3a5be7b3b8a92b0cf370cb33cf5ff510a1c6ea21568dd0c16e9560db450e668fd748f953a18ff64d3b2cf5f9b93750d3bbf84ee37432ced4cdd25c6d457623f5d153a18dd1ff4f0a5659bb439dd461f05))))
(br 180
(br 130
(k 7 9 0xcb14b3b28e2ab1f5dccc43d862870f658c313e8bb2ea68f0e24596628693ccc83a1ecba38cb49aac4967624ab399bfc32e6632e4a0dda8cfca396daacce0e304c518295186bd8f862a7c4b582950dd2eccba3af6871b)
(br 160
(k 8 10 0x8b9ff3b18a7fc8c63c4c4ee2a83ababb089b350a0c79ec4d8221455c1cff5d8a198b07226cd375237109bc8e2a544baa7a96b146ea6f4383d1c3042bf2d60dac2e2afbfea3258995f3fc1b76d55d0cbe82262db8d4462d7dff2d83cac17489a167a11316a165a21430d0aab067a1aea5fd431eb1caf97da88b71c4ea4a82d62cb5820bb75494628e23149133a71ba97d929e40f74a45c55d0eeac15e99d4944f98f2d1967fb059b0f)
(k 8 15 0x4ac50e1f3b2367fc8c9397541e874713b92d7427a11687759d833871cecee2a1c4c17fd449d824af6aa969956681773b4aea3155a816cb451c75aaa7acd2a2628628b65a314fa0db32c5f62c1d9b9d4285ab2c2d60e8acdc17da3c1d6a710628b65a314fa85ba82a34396816f51a1df67b3b15663a37470dd4b6a262895a1a470708da5d6e4f6471313d3892d336a31717aae8c517d1e85b5196bfd820c5b0e7b2b44ca8d4c11b518d88d244a536e871706dd0c9ed7e265762b3b92dc495a3e4f432e1f5d62922276b7137839fec508f839ff51668a73145551a3fd7ab5095d462a87b34e22d40f33b87a2ebd09da36c5878a15acf6ea24f3322a23650aecdab8b2b5a92b66d7c9b90f9ec5c2eb1593913afcee4a4ec8d93b48f4a66830e76c7bacf4a88b348d8b070fa668a89fd275ebfd8365)))
(br 130
(k 7 11 0xcb40ad4528ca32eba3fc41d97475e87f97acb1968dc3c5597abb5a88dc3c65a7d9b2511b66a140c63fccd762dd8621eafd0c41d3b4ce4a196aa49e867f19ac5658cb1023f96edd0a1a7c963bcb636c1)
(br 160
(k 7 11 0x1bb551ba92d1c959ba2fb5150cfe4daac95943a387f3157a2ea912d5bb531554f5824ae4a19ecd2566dc949985d4b58ac163c4c32cba226658b50a5a83d0feab18a5fc65dd4bac76094348c0c6c1a1aac2e96e1822d62b1e5a0ba983a5a198c5a94360aa27f0cbbab157a196c166c3c26c89cb4cd92824ea3130ee0afacceb135b87562cb582ff)
(k 8 14 0x151226317434f42ba471341cc651d511573d10f1f57f50d971341cfec113fafa762870fa3889d0c87c9c44e4e39aec9441c7562831d8a2d9685567ac53e832e8f0744d9a17a9504f71edd8387d28ebd156dd2b91321e89d7e4e6310f658bed460e54483d1c8dbfebe7f059d7e1e277514f626b70938980cacdaae5596c560844c87c7e86a3d7451c6dceeba3fc46dec87d0d6da99074eca9c5c9689fdf56affafcf48ba5e43c57e364b65707a3d464b7119621fa5ae8c52d41e4ba2d67b0fba92f1974724e5b98b3d04f636cb62c1c0c565b36aaff6082a6654d9474684d99487a36e2cd1837d20e2a70744c679588dbfd764f48dd1e1e4ad0f27a83a1e65b896d48ad64b65)))))
(br 60
(br 188
(br 135
(k 8 14 0x1aa4b6824d91b51123598b39293d2cccf6585760a3d6ed0c928b3659132ad6167865ad5832703eb05964684ee0a2f6835125691c9c4943068ecb342a3ac211b832f6a2dd828bda0d0c57750fe183355381f526c1658a1d4cd524e20687050812f5a1aecd5ba5704d91396d06a248ca0c4e861d42ae7a7d2341f67abd19646a14a1cb66b070c309f9ac4c55b2e862f6ca49446cec83c6c46dba33cb365d0e8e2348da5689cb42cca1b4af447a768d93589b76a23746ecec7fcac09a9a5676941e9633c46ace7651d414d686cb1aa49860a3c9db566a7fc4e7b5f04ee9e12254cfaff95acd4e256b3166d0845cf46a20e8b2bab3a988b165ae849c490a6aacf0e3d17a459fc2ce7ac18988b31c9dac27f98eb308da2e4631cff59e7431e872f0bd919fc26a7d9eb0596c5)
(k 8 13 0x9ad0c51d3d65857ed25b67f6595bfc9193d8d9650dd99cd46eafa32c5edb66b8d24648e377f5d859cf49ed4c595539ec8c495aa5e85af165f4ffb6d455f96d06563754112b598d23158246d433fd7c539964b4d56eb3c9a935968a9a7cb39e91aab0bad958a54c3d6366abda3c1c1ba376a634cd6a21666326c7f9e93d09ec1ecb5f0a9c1e7b231aa2d426cc49aac5c3d76cb3b27a26c6ab165b41958374bdb093ba793b46ea73572c4c50d1ba88dd24f250c54dc6ca09fe5e8a1c9d1b41d3ecba38ff4cc998ff46e8ecb1478d82368f2599c1c9d953546671f0dd4f8cb5e8d559d0d7705))
(br 56
(k 8 13 0x46a5adb0c32ad1ebd2ca8a91325d1b9e9430e649c6c60c4ea2287052ce3768707a3a7cb29230d59683d5ed060e13db2cec5465b41898ab57c9eaf4b2c6c276afcb6a257e7b137fcac4ad96284cb595418a8d513d6d0bd8d8bd7f8bf26daa7f13ec10db5faae0ebb1961bb2711b51136375763747a0add4506a233e6b07047b0c7ac5458d51aadd4f8528facb0c165b158e25765287350c14d67a4d47b8d25691c54256a7cec1968f6ed0ea25f4a1e768228f7d2bfa90867b755ec3ca0857e37172da5b561a9c4e6ae5)
(br 176
(k 7 11 0x13348ca3c1c339273ebfc87891aec4cd233fd1d1306359c3efa12383aed4724689c3f12d50166dd32e86bb1ba96c3ea28f850e4ecba3c1441e7a44ea20b6d0e0f3347c9191f8ddfd76010af4fa17b771e90b07a38a8a7a4f50a96d7c8990a96c1c2cd4e4f596c587889b748baf5cb35)
(br 80
(k 6 9 0x12b2ec690ba3e925355ba9b089c3d160d589cac19e8bc3c3c43ccf45cf4ba26ec35eb1414ca3294920db1477d3aaf64a0dd83d1c89c3daa7f)
(k 8 13 0x26c958c350e7691943a3af449c9b6ad7451e3ea18dda8c146a98a18ec59e86ab157b410c79e86ec7ca895147f0e39556b3929511435da1f3d20f476acd41972d6098d2a30f92831566c105d62cf43f93624d8b2da08e521fb518a3744db14fe5592472857cfedddac945287d2ccc61f4fe3958ac19a859a573326e2cdbb4718d37ac6d766a2ccc52ac4d9fc44d8b8718a4fc4cf5aa18acb3742cd8d9986e8b6a3251366281969b5a98a5dc492d92d047285790f62d749257461b964a11edd17422e8e7d60cd48992b999054dc3fb768e12b89e34a198b2d22644cdd87d767ad5e08c5266a8a82186e59ac9418b3da0b049e8dd1476366b3d1e843e7b3512b17626c5aeb575259)))))
(br 56
(k 7 12 0x2ec95916a70bb4a8a71ecb49fa4628f4f1b65dc8e7a7d09b3e8c74f86722b5128e17b518a93d7fdc44dcff25aab8392d89d065621c950ab839ff4109eed44f6ea92df60e2f62b715dad4498c34797e13e17b5195aad4e4d4dd10f479750c63d4faf459e0e1f4ab126c70bda08fa8f87cf596c114e32cce2fa50d51b8c1c25db645c4e56156a13052d87b349ba6a2264db0c89afe5a116a123d7ae5)
(br 80
(k 6 11 0x176670bb1d52a4985d926613eadc598cf459ca3fc3fcfb255056a9b0a32d67a0a35e9515acf6e236e822ec1e88b66cd6c2176c4af49237446cea2ed6a36dcabd116cd929aa7f)
(br 176
(k 7 9 0x1234148391b44ea3351aa267079a95120f1f828ff12383b542f6a305c689da477d4d48da7705bfaec8a943354bb8bd214cdcacd60e20ecb20ea1c6e0b472462773d8993b19743828951439ed7c48eee374cdcac1e6b0f)
(br 188
(k 8 12 0x2761bb07a3cb430525878af9fe0e14741c92bff7a5d04f6bf0f9da8e73059c4e87236adf49d893ccc8fcec96aa3435d88fcec4ed5fbe89bb5d0e1e18343544a1cb68f050c64a99a6e83fb052518682a8f53479050fe4dc1c1d49a4ac3d5647c65c3cce8598f52d60c4d8e13b95a0aa51d5ff41143287b711b8991b32c7bc4e875f2d628f0544e8733085658cb5d81a9d466a145da8e7d31c1d8241c83aeca895f41e7b0f6a8c68c1ae90abb050d835f9eaa30f3964b35)
(k 8 12 0x43c55a2a7fc9c13ecb29cfa7f0fa43d82176954292b12b0f1cb544898251ca38e5ab5d0bd929820e8d521424cfac10b5494fa428e67aa8dc446c48b0686a8c14244e53364a32cbd608cd42d043fc99d0caeaa71f92841d0abb2a30f286916acd44885a9cb41c48e5052a6c95a0ad4196919ab364a2cc750756ec9c3a9fc11edd3a9473ecd58207a7d294cd1474ceba916a89102eb752226c9520a7d5a89ab2c659f59b251ba66b5424433522479387d3f8b31675f5bb075259))))))))))
(br 96
(br 76
(br 98
(k 8 14 0x3da9cb722c498975282bc6c418ec244ee679ad4e1cccd10620f6133d1ea54588f19aa12c2a74fb4c48887cb423e8e416671d409ca17c8ea4447626e510a9f5388f05920e5a4ce3a810652c91b0bb15415068b52b2c1fea78e89bd04286b2a0c1c8d865d4e6f052833d20e1949b2d0734194b1d458328ff20a652ea1c1766e539cd3ebb2ae44e8a7f9533fcaa27222a595268282dfd653997947e7a113a7b545dc147fab244daa2d20e899ce5a1231dcec15c9a8b05510f4168e43e46750e85507991a449a17eb52661d105488be4d40d8444cea16b89cccbe4f4aad522a5062652547958912aaa0e64a7a265f99bfe3a2a67f9e429effb4aa72d2262470f247139eb542d87914481b08a390651106796a92b44cb77fc74fab3)
(br 105
(br 138
(k 7 12 0x4a9f45092b5a8a10aa2a72b584f2255437d3e853d5453839d957d4aa859b59059c488f2ac9b9565d9e85389c85d437711250c7d9b4114116616ad5c12c89d84a8fb3b22f16aacdc25646ffa493729e5566f232fb33b0c7413f534a84347d4213b4acce8f06747a859e12a670fb3713e33bfd12284a9841d4d3b8f84aace46731664ecac8fb5365bfd76bd)
(k 8 13 0x17b071075ea0c54d069509a4fb2c3561e839537faccb38a9ac34f8795353c0953e9d6c27383a9c919065999622c83254287471414ac8ce6b30e67f12a878398917d3e942bb1233e82ee476139acca08d58ec4cc683fb5489a771db0c3d4f3d1074752a28705142598952ced22cd419ec1d7628e19b47a790f0714ba093d8ec4d4f3303567a959589dcad4e116830d6a7095d04d60476aa957623ca145a560e040de5ab414742f54a256473d89b3c61916598b35385d9164b54b8918d50913594a8a792b39b54a5d14a5a5753a085392b531871b29ea193d2f2bdad24908f61d9ea7410b34a93d1f54f3b879592f24ee6e29dab418988325a5e91b2f48dcb61e1cd769521e5da661d4489766dae8bb1d65a66a9e0b1f))
(br 91
(k 7 13 0x10f106538b389cf44ae829d80a739af5773b112256d23bc6e0a5641cd162969d9d68a9bd06271f3dc47d8608ea156122d3b5996d5dd3c508950bd3ea9d77379182f5427330caca8ab32a659aae561dc24e9540a4c5068a1ddfeb306b59ced2b0a0974bd59a2e2715)
(br 147
(k 8 11 0x15e2677b22d7f4122aab11f2f88b11539af506283154143feda8f9ac398c4a0b3752a0d2a1b5155faec4293d1fe95a671d3a91544dee454ff1aa7fccc5162a7fc8d7616d82aac2e9334ae3a5ec5495bdc8292320a73a29aa277494adfebb318a1999aac15132271f1618e844d071224e931512b8aa26f72aacc3fe8e156662f4a1c145560b3322ef7bc90f20b61b291343e7a1b98e9645e67a5049bd740a6ab998ea141f57a2d5338ed862acb)
(k 7 12 0x11dbe8a7c1d56b3095d04b692b05b48256d307a396d2fab489309a8edf7129528248e3b0f9eaec48c44d6626f72965f95613d2ca3c256833e85747a958629c418a552d4ebd1374ae2a679079ea557630c2f6c21cc67cb4cd14b1aaf6f239113999136793444d9e7ba2444e0f3d65827a8f2c9ca46c47d065b52b0c41c43c5a8fa0d4abb1565dafc12a6d0e6bd5da842ad9e091679eeb58993382b2e867f)))))
(br 68
(br 94
(k 8 14 0x1fe91aecb30674f811f538a9f55632cf713e41d56bba198c558ce8b823f5953aec18e6b23d3e09b5953b2c8a99611e4ce3f5953aaea22bc46d769f1058faae8671063a5c24ec78aa7c12d1e1ba4b3e80964daca3ea2a765850d9643994ff01ce3f59a8a9c12e367f83793ce6a15d90726ea132c43ab210c7fe3cfaa7012c6ede8b825c7c99a9c2564b478bb12e3e4d23e5dacd441f65622a7d65c9c41dba153a8c14a18fd0d567f17320d4e43c22ea7159591f0413995613b89e35ff15598a1c7c41883a1c6c918a113ea655c5429e7655c3c53bfd76b705671a8f4f87f85b8d558a1e35762b227e2aff15932f1a8faad6616eb52869f1feb34a841c3c7f85f55c1c44e6ecf1fe558871508ddc676a0820f53bcc9537a3892a0e0beab87d4d372271bacc7d42d3)
(br 130
(k 8 13 0x15124e8399a96d1c5d8b355c7c5d92724e9330d9e628a723e4b60eab3fda74b10f156bb8f9a613ec509f55b3d97431fe25a9bbfc49cff5666f515d9434dd8a15361c3c2de6e55aee3f3b083a895165925555a634a9f03f8c6854f89badd164dc4b43d4fd0d2b515d824c9f9baeccb628c515653adc5396e9504b5387537556818fc6c2ed4224d1d2ed2a1fe9329e6996d4764eab598d31278924e379267fd049daa29c86ece68220eab1435463a36c6c69bfeb2450af5d8658d94f4ddfe50493a14dd55974658d35391b498b3286631fcd35d9a53e2ac9f16629da6750939387f34d27a898b4719a3353e0a7d4d970715654d3f1ba391b1de3b590c535859b14ba50e3a66ce50333)
(br 142
(br 64
(k 6 8 0x19659d44b714e0e29389ccc44ea2f716e61893cad5631d490fa4aadd671508ad04b5caafe31d961d47d09363855a097566c5)
(br 52
(k 6 8 0x26eb72ec4ae2a83aac156b745a9c4f94e50ca198c710832e9fe7f55b2c2667fa4c7f89f23caa4cc8eab93895a2622685a0c556eb3)
(k 8 13 0x165dab235d07db8b748a913aeadb411562ac8e2ed6e30c8d8a77faec2cd8abed747244c376aa45177272dc9e95e5d87f98f1359b16e22ac8f49c59adc2ed3e5984faecb316b1683690c589aa218cc53c9155c489d45ba1c51396862da4b8b752d3e84556f7d24e629e4628c589cb6ba0a72557624e27371158985bc4c498b566c70964996eaba0e248d98e43d0755829c771b31c7222622a9130d66c70176c583a7275ca899acebeff1662cd0a41dbaaba0831462c4d5e53c6c6184ac4bcee2ab721e1d51789a4d66c71264f85b98ebe32c4faed0eff0b75987113350d961544759c9c59adc1214eb311559a14dda0aaf123062d22a36796a549faf8af8bc6c57c62c5d66c7087c1853a1c8aadebeff11506ed9e57513f96ea1aaeb25d)))
(k 7 12 0x27c4fc1cb7b3c9593789ccc53956898a72ae1f1f18aa3a3e29cc543862e54cf44cff358a1d1d2b23ea714f391074568e950835792e2ccc74fb14bb5d2fe1337fc1d139585594b32b337fc1e8e18ecf2de626a71f87cb457b342571f1432eccd56898ab30e2add))))
(br 60
(br 172
(br 98
(k 7 10 0x256810bb8d902a5043a2e8b52846cd545a9420d2bbca04da504409430512624d5e50b541972b20e82aed1644d8ea52ed7465889a965611741516a55dcb4226354fa935985da2c5fd6949acd5e1ca81538d310545aed4b1d)
(br 168
(k 8 10 0x6ec3d1d16633cbb2c90f2eef241489c74196bd4ab3c1dd3e0e52abba198c528b227cd550a3a01cd4ef29511587a841e839356f244d42cf5eb4c109ba23a82ad4b21055a94b2d16add05593eb5268a54aaf6f22f64f915698390b434cd2455daf5427f14e13e956a82ed962d47d4a20ed56e88b08553a7c23cee176d567a563a2daa11578d15355c546189f65b3c43e3e5a553958c6a7d96a70508f4284d58fa877587850a3f538aaed7a71)
(k 8 13 0x1ef8b11399d9c2f4e3431265a8bd3e9860cf65aae861ad333dc1b4dd498bb33d2b431ee4ae66a3933226f747e6a082c6eda6d3745d82ed2b8d0caf6867f14e44d420d4953683fd4254d2abb04fc4d2acf5eb4c737910752a3a584951ee678e52a9045d8922ccc32aa857a2da6d474838a15d8bb43e3e7baf4720a187a947d0c6a542ae0e7fa857608f83a859ebd12a3ea9238c7420ebd5094e3fd0799820ea125576bd8f8e5a76526695a261563ea94598b3257171d0ee13e95156a1a9850c7c50bfcab5d847d4c95ac2a167af5a715)))
(br 188
(br 105
(k 7 12 0xff27c53ea68da26315ff3509f5297340c149a90689b54087d4e3e759a80eb0fa9c7e8241452e247fd043161e81b29473fc1c98ab2b54a3a262edff3506aa557620432a968f05ae9b44a9aa7d13ea0836c3d2a4d455d054a19e59c1c2853f136acf42ad4212a1a5439b1f49d8952844a9437dcd9d62a27c839358984fc4daaa1678b31aa13eb37fa5443d07559077fa8576bd)
(k 8 13 0x3dc27d9ecb095af62a50e0a32d2b7faec44c7d07d4892ab35e8bb32e0a4b44a867c4efabd0b3247075db5432d9e1669f126955dc16860b31f64a3ace4f7196cf12a5593e12aff1264ab5566bb0dd166953a8b7bfc7d5e913196559ac54e8eb340a9e6a6314ba085fa966a10672a95862f49f07d5ea9d9614e8397752cd45086d52c146582f4fb5353bfcd55d85ea3c256bd10e665f036dde3695a0cbf10720f3d39666a720a4557acb559fc2055d9aa8214f353561e09aa4502a720a0818d9b47d9c87fd0656a5659053540db5d4b54145a95764b41226d40cd50512e4989ca4c5d0a3dfc9b2d40b5566c5))
(br 164
(k 8 13 0x11516587aba96b149e8c718f3d18eae9747f9b58a34c29c5da55a61772714e1452ad3c59f487b16caa519e11789b3c87aeea228e9389472974551a614e939a67d10e24296be45e4e699e859c9c5db4cbbc568221e8ab2cd3093a562a14abb1ee5db2ca73e867b2ca747e2c30c538ff65d44fe33cbb03ea9576cb69d9c3fd7669acecabd0cf29e50eeebb838c589b5434d43a39ee30c5d8f759c9cc599ed30939a6bd289024db291b1a6898a51a629626514ab3c2ccba5284914a3d1fed09452a2549abba8869c8cb314f8787f34e278b237679e91325614a49c4ebe7f25691c9c538a7c58bd59b4e2a35410f4989aa769889a4c9da2e4d59a040d5a0a2d763548169a958b1d)
(br 156
(k 8 17 0x50c5eb4c3fd42296a1a0889d042c9421673347c59226a136cd6ba24b050aeee4829a543356e8107235d2665287b93503618e9352f51d20e47e260359aabd022266ecd42ce6705089b766a8ee44a52082ea04b35dd096728420aa13fd0c50a3ad306d1a91d2c95d039aeaf54335c69d449c83cd47dae826af4166d320e7d5e9441a64d5ea06c247c59e6f1d07253af4e226a34eee47e4ec4af441eba41c255ed054365123838cb48c22da7075292344daa166d350d130d353c3e3b3d0bd5d85868e4eea6bd504585671d69c5420429d031b9a937a0840d045994a2365d40cd44dc9bc7e82046cdb9140ccc8dc7e6b1335250d3741d1b2ec16ba226d59e8c722d4b57407749a054ed314abb091a06c244d8e6aace3ac5)
(br 98
(k 7 12 0x47421e3a829d4175421d566d52363561e474d58993507acb63a949aa0a968a3ea4a7d863a12259abc6448d9763a46e0aa711310516a5d088988716a38a4cbb1d41457942d5089a2ebaa5c48e412d65a958e1618ea0a935994463a0a126b36a8af1aa63a943555e31d4ba92c8d5294e214a6acf54341)
(br 168
(k 7 10 0xbd0bd52b0c34d7aab20a1bb05879073741c6271d99a4c598fe17aab17acb3891d69a9c95a1e50c30d2a7f9686ac3d7a0e28f083b4d1347a563acf2362cf1b8e8851660c6af1cd3e956a88526b2d0bd8f8bd50aac2952a25566d5878a714b2510a50c934aea41fe5a5911b83a3e4b4dda1d860a294a98d6a72843a90a5eacdfebb)
(k 8 14 0x1265db5430e8e27e867f05992abb5e90535212abbb0af6bad31055d93317e2ecf759905625414ad0c9986797695a193359cd4c629ca505f5d9869515da09356e97aa13f89a91f506da6d2568f82557b07a3d75a641499b54474b33510599a96a38d5a185ea866a7f02557653c1eba26a82d7459c7483af66617b358fb4f1a2bb47474ab947ae92b352ba28f3316dcccee6a22654dba2babd236dddacd722412be8e86329426a568212b5d14351ebb050a3d74da2edbb35e0967427524a4751f33caeaee4e0bd3560f5d1c4176bd1c8bda0a85a6276073c150cdc41d0f5ec7e6b652862821414aaedab43095d05475e853a563ad318d5d88d8aec8f1abb027d771b5ed1eee46d238ecd60e4ac72cd4d526a69c762628f350a54a814e240f5ab4150b3c50869e7d4a33d5614a952cdaabb13b559478da9e1f3d)))))))
(br 52
(br 172
(k 8 14 0x10f539b45913e17ea7368d41056eacd264fa6a27ca73f8d55ba149686a2ca9444ccd10667af5a60ab12a94fea113362c53d9d02528bd1564cd4e81296f225c47cf76e91f82a04414e2a51022045da94ff79a193423a5ea9d4a474a52c85396a29d7a3514e850bd1a65e8d54ea5bc8cf1064f91d40a9ce216e698d33faf5420935a96427d6a7111d5e4820cd82aac59a7cb21024fa9ccd08f27c8153c74e28517a2f496de4822c8bd38a9434d4a107076a99a1a6871132ece68310669a2c959a61a6455d9fd7aa11c829cff7914e7105da9ef224c5faec8fa9ce2a526d441cab76e80fb612cd6a226b76ea044aea25ba163a166a70975a8ab12eb76e9f41fea2106bb5b8431571f33c41aeda6a15e8d30bd8f838d051e2d4faa71a631cfa1fcb7156d35ea854b15)
(br 164
(k 7 9 0x2d4651511f54e4d0bb1135ba9cfb3d1b58a8cf123a3a1f15408a711f3d11f1552d04a382268353a0496a949a226a72967ad50d350e8e7b85a94acf3dc11ea752936a2144b511e24ecea59e833d4acb2ac2ac69a9596544d353e2c32e27670dd24d022dcb53eace2b1d)
(br 156
(k 8 15 0x20ebb6eaf4829133fc33c7a20e7f32dc4698ff354157aa104cf2e6aa9d7a810828d553976ba4145399483a2644e6a82a857aa5266b391d12267a6705a1899c74538a599c15a634c3341567fb7af5023fcbd52d04678c4d754b05bc9344b82886944b7932cd54e13499b740d326da4dd8e8a19a74782e345f82de8b47c754e71029d9a6ea8a351966b794883e899cd4d347a3ea752889cd44d60f5d07bcd62682b7444c89a0a6dae93347dba09f0f41c67c4d7b7915d9a8fa44d056e85168e4ed478fdc4538a7999078fcd57b8d509d427a0e33c32aeca9e5e4648d136a82896a7d2d25aa963b3d048d42bb01e9cd42b35b8b52a65e68a1ff5348ec2a1698b7af682226b7099bfe9eb0b4e3b15)
(br 158
(k 7 11 0x11b14e4294310a50cd4e213e50aec9a933be926ab3fc1c53c5f0a54e29c9185b93ea78dc742dd4e29d66d54283d1b48d98ebd166d5508cf2eca714138b2d4b0f0a74f8a58a1dc63693508a16a82cd2622cb353a163a236284fe9314338b2d4b13)
(k 8 13 0x156dd9aaf4a196e9a81fd26ab29e0a851355ea8453859574da969055ea9429ec23222eec2bd488538fa47a867f08b53b4d4a3541668f0baaba0a44414a73f882a9da6a5bc9342cd6a6697a1fe5c53587af54229ccd2664f88f0e28b2cd4f1d42853996226cf47c745d94e43d42bd5289f2ccd52945394242b344ad615a859a9c47b3d0a03a8f52c7419f0f50af44a474bd1ee50d1d5d889c757e1a68b2f54ea526d444d54e21ea76e8ab27c8f2fc47823e3a66d44b745a9c4744faecc647d6eb342907227330a7698a7a88d41a78d8e9346a899accab9a8b30cd3766aa71a89b7917e11e45c754e71488ab2ec2dc89a0ad34590f5ea9d4a2276d1bad50e589a1e227b5ae81567fdabdd5d3e87bc4ca3de5bb351fe47c4d47b513561e14769d7411e3f3583af54275)))))
(br 156
(br 28
(br 64
(k 7 11 0xc514102962cd62646e0b911aa5566a82de43fc5a9c6ca18ac895f33ef3559a92717f83c7ccf20e89b16836d0c357956cd29eb388dc16fe167052263ba9e667ba2a2275d0b4b6934228479545ab5161699970562c7433d4a598b290514465bccd54ebd)
(k 8 13 0xd30e6698d42e9054e2c35d6284723e8b10e41516c5065a7c8ba3cf41fd4ebd3285d99447eca9e98a0c547a2f2222d3d0b5b8db6f2410932ba8b62964da18a5d9953d0b54fc7455867a3d96bd38a945282e79b698d3acc5423ed33f82ea2d77655e85d98a8b1ab3d334107b2aed1620eab2ecfebd32841cd44ce8313167051136acf48287f1136e6668fed66add10618669a1cce09e3b12c2790743aacbb3faf4eaa114e50853c1c59c4d6d36889a9c53a7d9a23f136e85914236d754a43c2827533d27136a8a759431636599b469b345d87599b760a59c1d54e52b14c711323d4e0f58a65a7c1fe63e4499d84eab38e883aad1508fbc88f65b3c29596599451979a96f6f2f34350aed7a91))
(k 7 10 0x24c829aa910a0c4c3fe836d36846e27b56e8a29b4dd3160a1cc8fb7456626c52273d6aa84282506b3136284d626c53e862cd505668753dd1515e174d5598b38289f22a82a4d6ac58ea045d85bd0436d753d50869e35156591b4f489a0aa0c7432cca32d0234ccb8289f2366aa4ccb89d758aa5))
(br 164
(k 8 13 0xab8ab744ed6e95189a898a33c48a9c29e9621e0ebb4ab54156f7478b74b8599235dadd4e1153fb2c8a976b348818d66bb0a89fcb75da9d2abd266678d514ebda8823a87b4e8ea733c9a554aad94558554fad353c745395659d062a15e18d2d089d7d265153c758a8112a0513ec55261c419751a1889cac368e31d47a559e06538a1c69a2cbf0fa0fa51b0851505430a27da5a55762f481099d45767f22a55adc36ac2a581f4a36152d2a25a4d45502d35381f63a1f6b2cb2b28b08eb2ca232e5a8162a948a91305b2d62896b14255a627a955d8389154dda6956783fc45b1d963fcdb5d17689cf4899ff2d62d054a3148a98a9319e8aa4467a7a18eb58aa54899a61c422a8f69a559e46cd32821dc7a388facb62a9412ab53f95d2ff2d226b51ff471a659c558a818e8bb226cf059b4c67c4d2b3d099926a589b15aa59)
(br 82
(k 7 11 0x20e2bf138ea3f514542563acf22abb176b7039a5a95a89538a883ad211f39c1515a9a55762264b537a8a2a9567b4c8383ba7c3ea2d761158e937a091b96c1c639022060e1c46d8dc159609722d972b2ba05a5a6667196a7c6a89322cfa1cd7f40c7626c5)
(k 8 12 0x1a61dd8a931560d6ab6587fbdd668a89f0cf49e658a850c767a54618da50c4ccba3f8931cde41668eccd2632d9e08add13e5097577514285dd4ccf0fe4d13349843dfc4fd4d761759f514ac1424c99a7c95a1882a14559fc37467c4d0a1055dd4c89b3d2a39bc8b32269f2858ad515616705a18dd05ba4dba8523e67a547b8fe4dbc85faac87825aa7051663bc76669323af7096ad52acfa88a8b742acff1d8a91d12344c48c977f1de3ab30cb5a96e5fc2277f8ea4d669716a237052d6fe1165a06ba0acc9a0cbbf9139592b51f534122e828ee2bb412d482d1d15bfc74ba66a7d8a81))))))))
(br 156
(br 106
(k 7 14 0x113097c6e1a8982fd4b77374ff1f11f5b90d26abf0fe44d0f9aaf417b138f9133fe7ab73083fd231cd953d66a9c4ae1a1a6bd14645841b4cf2b387849c4ec767f3c8505233a9e435a44aea7c0d6f626bbdb3a8da6bd05551837abd4353d69e1cf2b30ea4f88d1e566af89b3c244be5ea362ba9ea9e1e4dc46ca39e54adb23ed3869412bb3b28257677770af4d83c93ebd69b3c092bdb28999ec8e26c5)
(br 94
(br 138
(k 7 13 0x12b0795d9fc95a4689adc898a0c4d1650486d6576c524a676c251d451ff9b0a3d8702bba8a7d1c94528a33a3c918c31ccfb374c93710d1f2fe1f66e89d850257c9dd3d5324a4ed4f89848c86cd2466bcd944161bdcde469d961a999c41d1348ec248d3f18da2925a9c3c864ee3e7db890d1339b99c33c7e824ac8fa0e958aaac2812f9077f35b250ffc692b86c4eb2d3)
(br 98
(k 7 11 0x51c50d2746e8f6927f052364593b53d2e1176591c4c24689a457f07095c3d0d418c39e51b8989b99c449454ca0c564ba19d0220e67249b443c7a7945b0ca1a8a8d80a5a5cf36da0c7e1a1c422d87378392308fd166b43135bba0e91d6626d30b7a96d29193f828a3e345d68f694fe1a099a3667c89c499a9c9182fddda628a8b61cde0ebb)
(br 158
(k 6 9 0x1771a70724e19b07698722267f09f89869c4ca3454cc8c53b1229c6992483e24a2ff1a652d2baf87fa0e41da74b20f4311f69977a1c6e8e2562ee870f19e7bc4c4dd76a1c1e4771)
(k 8 13 0x19a3fcdb5907fa08aec956db8c9c8fadc92959999ee2ba4beb31b0acdb6830d8fb4c83a4609da97879a9e62620ec334c9190f4368650d0d598911e469a2434e364de866183aec8d88daed6e9aa9e8e50c83d8434dff550aaadb1b4689bc1d1369a2483a2644ceb350bbaa841e363faeeea46cbaa3513059985de273b20e86d1c2db0f9da5e07f86d1cc359236a288311ba2c1cbbc4ceb358fe3412569d1c9dc7e1e3de2651e0e287472df1f1a70723f13a08bb1b447c1ee64fe47da67918db88c73fcd26111f878f733e2628699aed1f102cf838e66a51c5d9073f9073ccce0b7909ac1db626a790756dc6e664dc698d38da4707028f7b9bb4e0f335d8b7a3769276a0c4ca3846eb3339ac1e3e247137b895aa64ad8f0f1239a8b0c953769c1caca4e0c3186b2799a9592044cd153769c4d9f65))))
(br 102
(k 7 12 0x34d0f1375a95e8928e83b1424641db5860452ca048329da715039b291f21e2d4af89b3d1221e33e26896295f3149ba2644c864d93b8fb4e2a18a831162cacf3146293744d1f69c55026719e33d6a226b562a7d33411078f9136793320f1fb2867c4c1650e67c1d8a47c83a26cf0736511357b15033519e23653b6c9bb0d8b05)
(br 110
(k 5 8 0x83a0abb23c8aa0aab13545b0c5d533a08790c246ceb7923e99841c7d33bcc4e6a4ce0ac7)
(br 98
(br 134
(k 7 12 0x61a648d99e23e83b6c083529ff071b4cd1c2251543847e5795678c334cea059308f2b6c7cb696d3c9b41d63e44cda0cf69c7cf35d227155280bce58fb6c5ee2b134cd040ff592ee5d450cff1b83b6e8f05)
(k 8 14 0x2e3130cf516262465159f139aa049b8bfd95598da948292f283454c852903352a663d0440932c3c1c638c75290208340cd73a54caca6b6fc3c4c4194f53a6f053c8838cf54d45899070af67c4e6a81236092a74de0e0ca136cf409e45e6a68d99e4989a9433d07a9a6e5dc83b0b598dc14db5d14b32b538383c8f46d91cf43686794583cd4aa99e22e0f0507f83a6441ec231d459a883b6e0b710b0b0b1b3f976072734f8414931b20a4c892734591363d6433ca2c1e6a41e0a4d505c4837b4589cd483c16e29126a82935416e241c57a771326e5563705ac9b71a44c91a2b5928a2474546cda1b52328acf89cd6da8d))
(k 7 11 0x10d21acf21abf01fd9e89ae8cf17b89c561a30ccf1ff152275d23e67a2b0d1fe1b49ba26ba4561b414c86168f0d05b6572f86c5451d1f09b89c561b4113223ea749446eef071418f99f13ae869c1c89c8c34d0e28bfe7b65528839f48908192a6f654360ab5))))))
(br 172
(br 68
(br 76
(k 7 11 0x7d0b223e4db0ccf0879ca6989b4eda23e8a86d4db0ccf86ad4106bb4696e46cff44c3962683cdda6bd26e34d7a0cf2f5790f4dc8361b345b4a1a771317a668a1d1e1b37b885d91427d2b6d88b5d8b430a34cd13720d1330af4fe0ce72cdc7f94311f61cae1a21b2bb69239ba0e5ec5)
(br 94
(k 8 13 0x2262277d39834d558a9b4b540d4cbeafe3694e89c6c308da1b45a22682dc47fcba5e1a661becdc6986f1765f0766712812cbbc6b4cfa07b5d94c21ecf2ef1ad32565db147a66834d1b25cac276a0db63f0f05f9b91a37aecda44dca4902368b41d1c4192f45cac18e5fcf87720c5fceaed8a2dad4d74a39474bb348f9a9ae90fb69b45da5e434a0a8e6d13755b5279bb90d35226f55d6ada6d21a43d474bf52798fdd448d330a9c1e6f47bb9071075dcde979d6997420edd95883395b6105a1dc4398f5760735d8f45d9b461b341ba735db951a11bbba2687c7d155b947067d1e0f4b20e157155d94187c7da725)
(k 7 10 0xc31b4174dac52da92ad4878ba92b348796d125be9f50d5d8c36e8c36685ddb4b6a344906d23683299758b0510d6786191363a144576a5d5891ec944acbb42834e2a3d92df46d93611b5db6cff0d5a8cf024a2c89b1eba5d063d74bb75628bb226c709b42b0dbaa5)))
(br 76
(br 98
(k 7 12 0x539a69f394b68e52ea8a9857a25715668bacac50e8f3786dc44556a44c855945d8688514e5d66830c30a0d2e554e522715459557a1155e976613344dd1651cbe4362a8546d144366e4dcce11f4ada7150a1c8db628e8fb0e570d419cb2f16a3c8a526cbaaecc2428b2a0edb2a829506db0e9131064f9cadb0a545aec5a6686117c15c8a0be53aecc2a512e4f923395b6555e8db2ed1a7f)
(k 8 11 0x8344c66db4b71475e8cf20d9a898cd16d5e99b8d87b4c2fc8d6a8cf5a82ead43e94a699e57a41c87b3d9a47cbd2d48fb34e5b28e427e44d45bed557a41ccf668cd2dc4bc899fce55e99ad3b2821eb367a3433d5ecd1062dd4e1a70f4359e1cc7f073468ff432dc4cdfed35daf71a610d3040d4c2eda6ffb69b430c8a16f7d4a861cad1336c356a2ec7f2dc478ff2577f41883d844ad065dc7d2a39626d35e86193b4ddb55f0b52c85edfcce27d0f41c87c7c338beb3cb32b4a88fa6695af50653b4d9b15))
(br 52
(k 8 14 0x1f4e50a7838c367b341fcff1a63fa057ab50fa07a249fd7a2ed135a97572a9443d6a7282959e7ba6cf2dd0e5529236a8a2b551a27e91dd433cf7a19a69ae7463864d77d2c946b7d5e853c1ccf6686991f1762d3f846e8abb08319e9f2eeea35b0af434d9e18541e6b1f878b311a5eb4e8ed5c698486820d66cf0bfc3f1a8d19e2ccc30d6a90512e49a9467c356a1546f1a638a948788f2062635113539760e59dc4d9f9324a23e7f29c6aacc89b3c6a2ec5daead31caba85ad764a7f1c54b771051acfc14a7f3c8875a86d8e5699fc4a0cedfeea92c3cbac34c3695e8cf1b68d91b829fe83d1c67cad9b51147396ea928b0a4ab55291f44c34e8b2b23fb51b56a5a62777f1a77d1cb791a8a7ed495ea4e3751564cd3e4cd77612263951aa89135b96121e2ad771f69c957b15)
(br 44
(k 8 13 0x20ab51ca8d16a0f655b3c63aecb71fd0add10567b34226cf6a8cf6688d086a4e3e434b367b571a6121a226a541452a0a4150b0d5a8cf4142956a17705428e5ba66d44869516e88d16d3687186ad54b15095a0b895288da941ab9d516265d937a38d595976ba1b661c159a10a5d097cad9e61d2f147679b4ba21d15083678cfd89b4e2a523e36e8ed51b68dc161a20a39410ad5839c482a0efe19f074166e2aad510a2153e72cd6278d2c24ac72d0c95dfc1c4da42cdf0aa2c34899fe82847e1b8952db51ac5)
(br 94
(k 8 14 0xd567c3ce52caa181070f61b3c2e8e6618532ad061cc5f073baa2aa54aaeea27102a641e76cb2b25672c4c5a5ab0f09fa5f8d5451f95c344be1a51ec3156781b47b9d11541cbeab1b329a0c4f8f6955db4c8690db4883a1abb529aa354dd081a990733ac20f64aa51aa61bc90f39483aec9299d394a52485dc1c8f976a51c8ceda438a94c2d3b28cf22644f264345d71a712bb25bba9489b741763d2f94b69a890d21b7f151d4dcc51e676116147da7258a9fc618ff22ac30a538b6d0606aa0d2ed304b24b0e56728a9a9c20e5d1ee7417cba174a683049529fd76c5)
(k 7 13 0xd304bd0f2b2eb146ecd4d49516e82eaed8b0521a27d0f10f0da3ea1abbd994c7fd487f7283fc4cbb2269b9058d8492565db6b752ed74415b60d36792434e5e5d959770d628bb1769b102618255770f44d8f516ea948290543c5f9fe3e26c21e89b4d67650b383a1f5115159b74a192b0d395e355e143a8b4d670d67889cac6d84de5ea595c358ad5))))))
(br 76
(br 196
(k 8 14 0x1b72faec34b519ee511f6689ba862e99b5d62c1462965a28d319c9f1a70f0a7226ca6d107b2883d950633d3e12a3920a255d82ed8b05ae834eef07176ff9e9e71a45ca744d657284af2e2cd07a9cf41378dddc0db1b9eda46989b906d361c1f2e4ac83b6cbf472d26790f2fcec10f67d17272fb8af42470d075246b4cf51ab367891d1491cf453c358a1662ce46cf314499f428ecf3171abd3c89f0a78399e5519ea289fb28e42470d14f07a3a1f3d66b5444d0a354ea5b467c3444cdabd335124bc69d14bd147c39ef0d2e2cd628cf3142eca5368c52ead43f857d74856a9d43a9aa21e5daf56a29483af4da113cba7c69c3d9b7112b86b967b41)
(br 188
(k 8 12 0xda5dad4e515d3699a23483b358b050ff0cf135a8bb2a67fb141956a6d9e91351d2b43c44d9e44e2b7125633c2ec56262266727c314ba83ecd559b41051d9eb32fcc519e62a151a11367abd9ad522a33cb52fb15a281a67f838d387cf41fd4334e0e2ed2b8adf483c171a19c33822d1a6141cbca0861456fb45030a0d13459a67faa844c24c54ff9388344d8a8b20e48d2b8acfc19f1f8785dc7e2a12a614189f89b4ee245ca744dcabd)
(br 180
(k 8 14 0x1b67fa3c34b539405dc9e8f0d0c6c8e6e99c56c24eca5c8c619a606769a54699fcf216e0b51a691a67f21a9530d1c3fb967a43487937cea7a1a68dc8c69d1eaa7f0699e71a95b284566e43e77b513769e7418b65456464dcff4346d8ff4dda67fa3d549b97586a362eb372370f9d8b7a3d1b22a66895186eb0d918d35bc7d7fcf6e2bd0d3538d344d0d08546acc43da6bd679470f3651a642dc442850db747868d31e57a7f62b5428e87c559a1764f491c368e4f656b521a22cfec52c90d18a3150ad53a87f89d95fcc9c66f3d15e44c8b62862a15ab0d11e6a8bab546d8781be473754e2a86af45959e4358a15e69e762a18a9f50ccc883cedfe7acdb8867cf4bd435cb41)
(br 160
(k 7 12 0xbb115aab146786991f5311324da6ff055556feab8d3ce97748eeb375a9b417f2ff43b88b750efb3d4556a33daa1d472d944594a8adc58b0d1a64357647c6199cd311f698899858a8b8793d05593c54c5177cf061419455dc7eaa72af443e2a19f654545eea6be915b995f4b8cfa1cf6e2246bfa2647e56671238a94e456269f1138a8bd2acaa42a0eaacd)
(k 8 14 0x979719ead445d0d67b9434d1b2be3fcc2bb3967a1160ab15668a2dad1b30a0c30aeeaa31448d539b9239fc549d91f6293b4bc2ee47618ad148f91312737845a0cbbb0c8e2b5529646d5f1a67da9887ddc3393e5d861d4eeb159d8a1dbc46e8653f3a50eeb5305dd0cde14ebba5d545a97b2ee2b6191cf6e24fc839378aaec9b8ff550d35d56146ee33d030aef1a227b107d5dd3ee272d14396262468dcf61f3b1caa28e526f553fc5c5ae2a879cb2fb2af4556668f88fc34ea435555c58a21e869bd5e98467b36ca247553356519b712967ad50fe13f3096b4543c9f93f6da37558f8bd3166705)))))
(br 68
(br 196
(k 8 14 0x18763d7431f0e196ba3d05d9d922490a220f3d5c4fab51223c96e1511e95d1c9e491698d31a6409b41e8b7a2e3d0e58a094338f419c3d8f8e5a6792265b9a691b28b48899743d48d944ace5be843cbb7f869c1e8e6d396e33d18ba198a2462644ca8a377187d749234ce50d383d744ee3e1a707a393b08fb4e0f479e8bbbfea3711a644d9eb487f11fa3b4e0f6592af4668cf2364ee1e18a6eced435dc7c62cceba5c49da370f0795e855cedba5aaeea30518e368816690f44c245b6544735d9fcb710d2585a43576a583d1b63ed35e833cf482a26dd20acd19e36c6390639aecfe16b515b883c7da6bd928cd176dd21e2ee1a6ea950a33436a0a61d0d089ea42586d754ac51765b8434ce43d07a1c7da62ba3d05f47a6e6d62af4bb41)
(k 8 11 0xb89f64ab50489035d929750cf4565619a8da3c96ca0c3a9cf52f21e83d1c33e265747fa7aaed7e2b3bb8af4be8b5336a216b7519b254092f03757751a1c96e305105669ba18aa1d4cc75e96d05b975baa542881102c50ba5acf4528badd2a6638c31b4699ba638f45b9a6912eaf6ea4f49faa2dd09b2d4c340b345de86b7843ea71f33eda54c6d9fca991363adcd3a8af64b4103ec956a25725434c512b63b768219a45523511a6628d321ac5a1a2f4123636a6e184a70d337be8b7544915948a96e31d8a2dc43e3ed348d04bb7522e43d2bb295312734e2b3bb8869c1c5296f0fa0c957b69))
(br 60
(br 188
(br 160
(k 6 9 0xc505d0bac53954a166628f5ab3d27a176d30ce8f6a663b14ba31ca1b4c45481a99155598e7f9290703d69b3c69b15aabd)
(br 64
(k 6 9 0x3146798ad5043e6a82b16ba6d0c730e6add19e0832e91343daacf699072943954a3958487b546dc94fe26a6d1861b47529a5e5d0cadeb558abd)
(br 52
(k 7 10 0x44c25577611765d177251ee48ec22ae4a7f041aecba928a39075dc96c2d30c76e883a943fb75610839fed35d97420ebb698473dcab3fcff255ecd40ba39d48c3236bb6e85d9fd7b050239fe3e1a6b3083afb5d69af59ed5)
(k 8 14 0x22b3d1cb61176a188a9fe4e20f4769c941a71395b54728c5ae8e59e91f03d9eb15aa29489a4b2728e28f25338fa6ab4c6a9132f8532663d8394ac55ed9444c63a4b5d6e831c92dd4954a44d0f6a85d9cb6107a20e75ae9cb25062d761ed55ecd4374bd418ea3151b878c51f4a1b1abd18e8db7577050dd8292f5292f5e86ec1419f3d729baa519ed54d805f83aad7667af417487b0ebd67b55a6089cadaaa51b44d487c1452b56ba4d42272b52b567a5d1aa3fd4a678a744e0ebd6289320e33daabd0ba136b307a1134db3cc5ae974499f5aa34c639aacf1a651ebab0c1d7bbd18e41cba30cbb8287f5e9aadd2562472b396264f4575ab231562f4ff4705d9257a4f4bdc68abaecd60e1f43faf463a36dd82a947389))))
(br 160
(k 7 11 0xc38da33e1a0cf869b4878758683ac343ad770e5d05d9edd58a72a9444d8a314136b36798a3d9e869a8e34e56af2cc6d96589b161ad524a48c6d8d34793d559ab472862ad4318ad5c5cae0e2578918ad5869470bfa3dd5258a8699756758a5d22ac48638f6ea7114a50e6b252fe62b561ebd)
(br 52
(k 6 7 0x33c4de2abb27a2eec24553d929fc51e2a4545da8b4c10da3acc51d5169af59ed505d9873d6e84927b6120e43ea21fe7b255e9ab35)
(br 196
(k 8 12 0x63b0e5d05d4db74879ca57487e1d8a0e2e50ba9ea1a4f50dc3b16caa5024b0e531075daada6124e53892b0530f4ba6758724dbc1268ebf20e0b6e65870fc3cd58abd13b1a7471361d71a428a45787a09f2eabcbdb28d39ed759e4f4a3c34bd0bd2e87b9d03d9e9478688341cd35ee1d8ad50c72e9256e8b505daeb142e9ca19f136ecd54a22e50cd3a3cf45ad448f87129e76868a77f8d35985db4c11e53a3b160f651fe50d8d061b14935d878c699f30ebb8107aaeb1b7783cd57a0a3c36ba436a21a74717a6355e292262f5a651d8d57d767acf0cf8697a5773a1131ecf4a3c34bdc3b15aa39)
(k 7 11 0x95b3c20d7695aa64ac1fea73749c9ea0f439191b3962e67c93cf4698e3750d38a90d4f4e361a3af424e7a9285db4c83b14710a54f4e37507a2ee2f255e84ed3d95b15ab651256e8c521e89b7525528710e5c0c957a27a62c3dab35)))))
(k 8 15 0x1ff250bb9da2e5d27ac4a4a6d43486aeae50cf89b741d4610929b576c36e89329d9b350c228e1fd76619e8958b350e8e43e773d2491510d4896a8add41518ae759a1b79d21b755acf4e226f5315d8acee4a22b251159590d2571538b120cf2b2765fa2f3750eeb51115928a71febbba8339514565671668b722a712be1fe8f7528e21a7f9c6ea92dc56a28d251247faddcb3d2462d5232471520eff5d869c1d150ce435154893d4556a711764352249a3d86fa2ec186cf2d67a45e2a712a20da72924729c67b89115be8b7244ba454e3750a8d4e1e8ac96823345d0e59e924a39070491e985776121e539795446f47a6111fbc9719e9b5767bc966abd087cf45b9a634d67470db4ad0f5eb341b707a396e91538a3886d1ea2b3087b4d7acd0d35ea459ed5))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 148) (hq (149, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 92) (hq (93, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 88) (hq (89, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 152) (hq (153, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 148) (hq (149, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 148) (hq (149, 1) (by decide)))) (blueAt (p := 152) (hq (153, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 148) (hq (149, 1) (by decide)))) (blueAt (p := 152) (hq (153, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 136) (hq (137, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 148) (hq (149, 1) (by decide)))) (blueAt (p := 152) (hq (153, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed5
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 104) (hq (105, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 148) (hq (149, 1) (by decide)))) (blueAt (p := 152) (hq (153, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed6
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 144) (hq (145, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 148) (hq (149, 1) (by decide)))) (blueAt (p := 152) (hq (153, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2.result
