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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4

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
theorem closed0 : ClosedState 112 238 (0x80028000000000000000000000000000, 0x20022840282220020000000000000000000000) :=
  (br 140
(br 138
(br 106
(br 151
(k 8 11 0x13677163e18bd2ec6d276a3c68bd9084dd3f3b1729b2ef3e55286b789be34a0ad379b193b2ed6f33641a6f63e589d93677143b59639da7f3e6b2c658c266c781578bb4dd231775bab845841d9d7763968649cc05dabeb367cd96cc28c6d36cf379da04a1aae2beb615e7317264a8c57963519ac578a3649ae5b9d8a3053abe03591015ad0c4fd6d3621a9f0a35388349e1a55daf3f1ab66c662e5599dd9d7773)
(br 144
(k 7 11 0x14d4f48085ed66e33f141adcdc1438d4685fee75b9e89faed7b231921a5762ce4d1f6b217face343ea157a514286eab92ea4055f570bd2e50b519e8552045c942648a16b96cbf8a16b93f31a142af8093ece14eb92d4af15e331926b96f0f731ae4f44f9af730c687c3a5e9b3b)
(br 81
(k 7 11 0x16b16ab582e5035f458d75dd8c5d8bb37c9c1ec45a7b6bb1cdc1ae64ae51616b011019fb2537430b90eebccd6ce2e4c92cebb939412842e41738134a057633af85e8dc6b9e4b3aec59d766bd7cbd85cb5e7e176b9406cf732d82847dacd5c13ed79fae52e4b4bd0b54e97a3713db18b51bdac5e9e66f3b)
(k 8 13 0x2d2a6aae2ec404bb2daf3732f75f9acec6367626ca76495b05049a9b13ced77270bb50c6268b5b938b9136c10bdc091ea104b6ce9b5db2411a635ca5e7616e8689f5ed0c48eae5c5634056b3f17625aa160943287270fab6d9d6a1f5255ececf35924e9ba4609fb1a02b911a3caee764dd231325e89f5ccef1a177271424bcec1f57224661ae50a4e89da14b60854bae4926b14256cfa13abbb687f2f4a1ac9e6d226aac935564f33f2bf27282adcdc2e53e4055e57d7615f01c4864424a7cd6b94bceeae0e75f0e64fcec0bbafb455135c8e8b3d))))
(br 94
(br 157
(k 8 12 0x16a60e34a310e5caac31956d704fac921a2aec538ab14783648ab6b98124345243595d85b2ecb1847aad925dc9cb19922ad3f3708755b5c2773155cca5e2ae4211c7d35c60946156674a96451871559766fd18d10ab689242be434d13d68a642aa795792355b071a13e519e44f8afa5546c915f4a9826baad0a55090dfd3e5ee6e9389f2344fb24ab055b5d22609a2177271576713f375096428c7a146c99b897a7c38aadae28cbb939bf4656457d34a112a9eb44a493257cb95267e57a445d93757956c1c68af0eea326e27e9125e909c5ae60aad0a6b)
(br 93
(k 7 9 0x9ecf491173d0608eece10e90d153d45d6c518b0c9eb224359adcfc35d162ae7e27d3fb9ace0cf830ceacaac489a33d12a604ceaccfeb72f19bab8b099e7e304adac25eeaf2717bb0861d87473fac833dce5e2e26aeff5f1a35b9af6b04fdff0e93d6e7b23)
(br 85
(k 8 13 0x30c48e7a2f35d56e5e27f274dc92c8d8691097abda22849292f1b4e2d1418a6cf421cb259cde626f2534eb2f25e4bd42c130d236314d5667e4f6462453d0deb93065f550c1928c1495219f8a31475f9b94d27f590674a9675653d43d6cb18c1acd0e4e21cabc8442a4b3d9184f1222ab815c9b4c993dd5885117831feb62bb671d579b1a0e5ec927a9b803791c9f9348a0c4fd124f9b65e06d979e487a181aeef3f25f2509f5eea213d48a426b0e2909e67e8516997a7a4bd3db8a7646d7)
(k 8 12 0xaba53631072f19d9e95797cdc28e5e326ce5b89f18128592a39bd0c50906107ab1cd6e5785b89d1329115eac33f431af3fbb949aba6e735ed3f2315e4fd8613f41cbc2bd22c12ae9fb0eaa28460a9d935b0afd5d271472fb18c306f64a8e862aaaf91959127acd0c4f84fcde4323bd9630afd8eae6be2c68e7b2f1919e95797cdc37a6f430ee19d3e1219b9ad8650d4f23b58468de9120c5652f10d924bebaa73121072f24297b26ba9f24e0de912867a90b0eb68b))))
(br 90
(k 8 11 0x5549524e1f642c30abcd6da4dc5dc9e9a093abca46313f92858e7f4d4a9252c74d27aacb19765543d957632ed0255cafaea7e5ed12429792110d408b9aecbc4a8ab97d8d222776d57496a54ae87d9dc8425b555b43fc483189eabb9cbe02c127e9192d9392d62c96892a04c146d7e762141b69b3b2be534b33717226d821775f1a4b940cb6ce13a8113a96c041a44dd0e6e10dc0a050196d9c9fa760ee9d93d6546534770b91a5562e6872d18d2ab6d46877c59552ab6d29ab936cee5e09b47cec6d10a81d7497a062b38b9dd3642c9)
(br 78
(k 8 14 0x48a852ac316b4ed3ed709f09f9ea5d720913ca64b3942ab5db445c942142b72aebe0ab9acec1fd0b27b3861976489012eebea14a877142911335797b049d93b4893ba293717655ceeae28aabadcba2dc9f16e4f0d62ec3baea9b9da442149e0abd1aef791d4d757978dc9bc9d8fe9b28a50c9dcf43706f451727fafa150e10abb06ea2922ab2a2177596083070680d649229a60a853b27ab39268a2dc35942b93f8559bc81a6d235f0bb609513068a06b5b97442d446788b26e4ec13f81aaac559bc35a1a9b48d24b28ba60491176ea0b98092491a69b52a057e873fb5cdc9b87b1b86f2e63da249f9fae42ce4f27c6e1439b8dc4fb5c214d6b79faac59e5e4fe4e29c29e7f279daed46c9)
(br 74
(br 100
(k 8 14 0x40c7724e242e56d9084696ea317703750d8b446257301248bacec8b2ceb6cfe434d17511b250a31a851277013592150d35721b41ad729728d5619c9d91a8729a9693bb3a1a50c9d765509b3594223c731562ac5b7709a9bc18fe524a4a2c59e922ae76679e9271dc49d5637a861a910912684fd5efa043abadcba5445656e5d27765969450d135942b90ce2aa4409f43cec50c9d761346d558a12b32d122a299d6e25aa1d94895ce0c2456e5c9fcd885ce46a24ee4301a6a1493850cba86a6d6e0b25d0ef2d4354e2dca7176732be21455a6b0c2e86f86a4542c1)
(k 7 11 0x1b49d8a6cee036517ba193f50c90a93239e8aa9435750e5a48cfac325e12faaa0c19e4ebb157979f6da1232709f2dc50abe6e24433aee4f670914fcbe9a2464fadc28b85918a12ad3ebb04b9247f2453eb99eb444694e50d3b6798648c4dadca6b3d63488509745b8af39a349d89de1cb7508b705b579cd1b4d0b9abcb60216e43532a113b2da465ba3576c1))
(k 3 4 0x244bb09155e5ec1))))))
(br 150
(br 157
(br 106
(br 93
(k 7 12 0x16c9091c4492128c57b116736946af89fa5d8c224b6b382271a6d28d21b9cbc2a4b61596761c909464848e1cd652ddcc4fd2eea3069511c518b3e354e5b13ec5d2cda1fc4fd46a72c687afb24204715493a0be92aa4929641fd21acada714782fa4b112da714485b09fc5a3cabd548b8a5c84cf674a9e4204f217253aa28113f53cc54626c9fa9c98ae642b5)
(k 8 12 0xf250af4b914e1cef22cf81b2b045cc975085c97502b8a62b509323ca7368a5dfd37121b9cfc1e59e5a5451e8e36757890cfc5097223d272be575aa8cdb97f4fc5ff521ed9ebecf1baa59631399d26ca5a6e4b8189b30e4b9fabceb470d63995e5d4972bc909373c93750a6d6a27bcb554aacbc3d8a35ac469b4d7635ca7c284259e5260e2793594e0a1c688d242dea86f25d0a94b92150d95821529f16551a8418d0e1ad3e284853da5d72d715209a38aa5360d66d035d2c46e34da7f09b97ac6a92d53e23ca12ca9513644ad4c083f9b6aa07f8d9fae546485676dc2ce5bc3839c8490ad49fa8c3991ca6aaa6e8b54d96ee618d3f4bdd45487f4a93f2ce2eb9d9f9ed4643d7d4ec9))
(br 94
(k 8 12 0x2d47915e2c64a888499b425abccf471573588f29caf0da1ad1e5784296d4e75a38b3d94a388d286e6735db0418d4e24d6957849ad2af0f2a33a84452aa30b192aa49895e28c9610d568512558ad492a621c52558a226d4fb740a7399d58212ab509d154b54f956518af160a3228be850855c85c9d75225f794f71f552420c120d2d3d487434508990ad4da146450a73f85dd8d0e13a732d547591463b90f4b0444d6989ff4e5c531b2cf6bec90304b6b11583ae34c612c3c94b25a4c494f26b4f83ca3c9d2842cac698cf2a75d8a92c69fa158b27f5f2aa515374492528b6b4dd3e6a44871271b29b556d7)
(k 8 15 0x9525e1e4b1d0852e4ecfa387d29c4a8973d92152d26cf13629c7e4baae02c11014688d25e7d2558224263eb25f2aaaccbe4a4bc45d565964e5f11711b1e176b128e4e2bc585ca8d212ce484aaac70613f3759eca55455565b3dcc5580880a8c55d67c1c87522327e596cf2714dca8b12dab3c868a25460ac6ab8f368b128eb291440a62544c14a8b3c9c3b92e53e3d6359262608772ff27c4d2ebe5548f2b22c5212e75947c94a194db38c3d570628cc3ac6f2a716590ae418343b28c13f88f1835550f0695bab242c4da0f244a4d5e2e492ac4b53a8a2b121e622b1312b580965036ac4a94b8a94f89f4fc42a3d575709d216022bf0154892aa563451521b8b39dc398ded647892d7d8b2ceb193f759fa8d92dd)))
(br 165
(br 159
(k 8 12 0x155182d50dd436ea435aa51eab831bb012ea869ab3510d64975325ba5557a0b74485ba26e2a12bea3cc5aa434152c9bab74aaaf493886db6d64357116db5e0542d5c684359218749f06c96edd458cd42e444a747950b5762a305c55944d36aa173552e61729fc6d34646e2a3dadab2113560ebaaa8284af6d2ba85302ac90db6b045650a47583950bb51eda2f337acb56d617c2fd1cae8c1356db27978a109b4ab0521a682e5869b0bed3adc2e46a6a880de440746a1ae6286db83d8864de4b6e0d01c6c9c17389b790158ef25356b57c60cd501c6d9eeab5)
(br 155
(k 8 12 0x1861271a7f28c446ca444b1a2b242cf8d3fa8ac10956189519e5d156852634d64825255c055e2563b6760ad4888b58085ad9e3a2c457a74476ce1714d9e53eb56186d10a9f0a8d0d0b85222a18858ed9429b014c6d6c0d1592dd0c1c6946ab88530427a889e53f954a9af121b5aaec111d3f8a1ebd0a474cb8911d60d36ca595832cf472cfad2b2b2e04cca422bc6322f46b3aca155635253f6ba2860c749098293aac588b10a14197449c4a9a4b5aaf4b38a2b476b40d3104b5781e55e6791d0767a38755ac4daceb7131d1883b3b0d921e56b0793289ba319341d9c498a3dff37036b96b6041ad3116543b898ca196a5c9d4b38c65c6d74d18d70ee23c931486d622cc3138ace84afd7af53ed5)
(br 147
(k 8 14 0x5c5630bd096c951844a1b5fa2dfc3261a157a292c932f8d5142bca241b57651c36fe2f4bb0d53f901a2b0c8e1fd45080b06674dad457957136b53c85d90e9d2bca296a9bd791c10d4ab25765f0892d6f212abb86dfcc640464a8c2f68a5a8b5bca62c33be8c55943192b71433060264aacbe47416ac955e2c55a3b734786ad7c47a03572f23251286d1440556101c490a8f5888ed0cf2b5bf88f1aa44aff8d1866497a6ad5c57d12406cb454585e92c8e89b13592b715957d2a24cafe049a136b54795f23abd3cb0cef8f129b8929a68d5e344194d8ee7c3184f8bb28b51aa8ea5371055b24bd3063a5d8dd949014990117b1d3cd9736474808bb17a2d58679202938ed9467983290ab6e8bb358bb1267f4ad371e354b50951766317243aacfe27ab29154925b245a8a6ad6a2b2c746e8578a123d87755ac06bf67)
(k 7 10 0xb92bed52f4af9ae1bb652d4b2e7d458ed9c2dc40555bcd5cab8d590b5f1e354172d511d6faf0b590c324d78bab9dc868d7ae5aa1957ad74f85ea7c5f13e2f864856a30d6324869f3bd5c4f8bf47146868c12e5aa156655eb5f472f))))
(br 161
(br 85
(k 8 13 0x28cc11628e98628c954949f146abd9592dd0954f858da557192a3b2af4255930d29aba8970d23eadd464749d1273393d6223ac127ec997ad44a6928e855d2758a2f0622c5bc0eea214949c41465949f9f151306cb458ec9c304cfa8a710c1b2dd63b03b382f6c68b1b735ec69f129b19632188e93f276797e6c5d72e28a21c76ce35ca2d9e7e33eb3a9c6093f64adcd7979453068b25f639bdac5d592051cff2ec95baae304595160bf639fb264e16297af5af8b)
(k 7 10 0x5b8bd3553f6916e1cd03b3a7a16e4f9b5634504bc0e8e1bece183a2cfe6ea30974f98632493af4c1d7c66e4e6f5194757ca2a5c15fa29af57d47839fcded68b097b55aea39739399f17535546404609bb1da295f4dc5d63b675acfed622ca2d9c26e8bc1acf2f2ce4584dd163253f8397e7cba8b8af2a3d7d29b3c0c19f738e98363cee2cb750c930cb7834591db3c9f369b))
(br 177
(br 93
(k 7 10 0x21cc5a0c526b2ab05ed255654507671831793db1759cbacf470d530e92a69495344e4f4a4a7a7f458546cf4d0acc36fe354c3b3d262f2716e6b90d1fd164f8d727ee629bab28f9b1422d5726f3363549e8307f16ab72793eabb3cbc6090d162bd18297b54da0a15eb24d5518952c42ae0258b2451b556b3f)
(br 85
(k 8 11 0x16b524b5d1459c64c352a9284a6cf8ba685eca67b27051e0592609811ae7916aabca57a515250d74facf57cd9591ba09d7a9f1796e8a135d7a8bb5cdc1465aa56ceab8b59284fa1b7504fac4db69162268dd40d5c16f678ea8c12b75564be106b7b3ad7162f3172d2163795aa9cd70abde56a6be2ca294538cded73f2a25aad69f80ac83ab95536af5ae0abe166f6b5542f4b7ab8b735d4649ca759d6b3f64823af50d2d5832f)
(k 8 13 0x12f25f5706aae497af53e1aac12f55e6d1fc6a9272bf3f6493f21a9e907275ea8ca385aa9c9f15f53eec284b96a94d57d92a3186afb762eac9142d551e2e7e17119d3056a6acfef3590a16acf66e0519d593714a65e2be20d5f518d51b4afa8f173f0a36ba8e0a3f0d7a83d1cbc60864b7460af4565bb9d3e86f2c451b55422233d4bc9ea5ed56bcdd1668d4717931aa3cf68a376ea5d7173f05eb5da341cbca2815295bcb25ba6bc60de45b93ed75e830d91459914fdc5176acdcd76b)))
(k 7 10 0x5bd8309fb982e5aaa31729f07acf3d890a7ca319e2c5214f8d52f5477f45daca39923026aebec9558791ab1c592abb9cdcb984f62eab051b253655e0f165346ada4192ddba85ca848b6aa8c4c6ce564bd5cd3f4523aa3ae65d6ce15959f1ac9095306eb1d55ad6d73f)))))
(br 144
(br 106
(br 158
(k 8 12 0x9917d618a5cfd6ea10471549a4a8550ba2bd3f8d3e84eeeade974aac8c22c5622efa9f50ae40be2088b28a0d7a2ae835d88b2aa9fadd422eca28ae2ca674fd06b76482eb22b2d6caac8c45d062841fa5ca72384327697c8951556464527656ca8cef225d48bb29559197d7285103a3aea48d165794b35f2a24683147419c49193b538badc6b6a19897917664a3c2cb47419c45af5252ca3daef2a1a28d7234388f6359479894b6ba0c2977151ed65c67ea15caa41aebda895b55cada9771143691174eeaf7534824685aa942b70aa923a5e571a29627ed79542af4fa79)
(br 166
(k 8 11 0xa095198931a38a3e1e4e6bc55d754fdce5f5b2ca6497662cd1d541429b5c90108ab9c584fe372b739f95b554932bd572eea39ae0b99f95e9fc689f80dce5f4b16fa8a7e2d696324bb117bdd44b3a8eaf0c6d1e8a35c475ccfc2e71a8085ce2ea24055f4b16a4fc9fc04d75c828e7f8b5d592973481430157d9c4fd7259e038b296a891759c5cd1e7e1675ce346bdfeea2856551d5f7327850ae423d6b7f1510aeafb997356e624fc9fc5d1c4fd7250b5c307160d7c6936eac9031a1429ee26d5c8a708f46942af60c070f3b)
(k 8 12 0x15526f030b92de2e1e53249d2f1834743d6c5d9795feaa0bbbcd144fc80e6d87abd1c4fa4e515325562f73ad9518181a52abb17259d764d277011425b8a95d8a164891dcc40457cdc9e202afc3ced83451479d8af2838b15260de6b725246246afc091752c9fab723b9a0755c6a342f347ad8bc851f7a79b2d867623c834947d182950c6d86764c906a1a2810ab991cc455e8e56c45e8e972f1762e72fad9472e72fa5cfeaabd)))
(k 8 14 0x276a180b3cad853d6e5e2af6d91a8e14b9f8a592f579ddb602c126e26b2f1823077346cfc4d67e8f1927d28a2be8f5d316aad36b610456cb6c924e4b8a7589927d060b251f4d9dc945fea227e9a099536b7170add46d723aa85ae8e9da7cc395e10ac9b5c8e8a2d6b6dfc3c95b52e9b992fea586d3267652d3b3c96b18b09731a3aab5b172c4a9b4b45e1c4de8e67abeca13f0b649ecb47c594551c3268a22e8f2718ba3cfd1e28f2f25e61d73a3cfeab5b1ae32427f8b64a3ee60de45c676f6adb178718b64dccb68f26ed7a38b9cfc2ed6255b04af35cee4abd))
(br 129
(br 90
(k 7 12 0x474ab91d9fdd44fa3a2f4dd475b53a925474489a2ddb2da44d845e871d55d7413b4fb54c19a8419bb3f8ed2c8e827522c923a92b468a08fb68ab4fe3b2518335baa5423add6798320c5166f470813da7daa50d3b274514c240818dd6633f64a8ca29a251e623066a3045edc49f13f514fa2b35da1b264a4c4a5925ae9632768b4324a5d5565d696b5cfe3ab1)
(br 106
(k 7 9 0x1594f45a676c116e5653d54d1427ad75c89fade8a5a49d9431ae96d760cd435e6a1c4a1296b7146b90d73cb06d2192a928e9531aa316e35d533da884faf4a5adc27ca35e94b5ba74359465b8a364aa68b37)
(k 8 13 0x19ea889728ab168868a8b25648914d583431823235d488c951a8b3f2ca26365ae8952ab31a88af107650d6a59379da7e8a5acb2aa25454594a7b4328b3f8e9570214f3651aeb160da450d5b459435594327ea1ac5835d0ab58855a769d1a363aca7b4592af45c95d55d922769bd950a5351d4a9370a1c954767842dd4216cb3727e566872564d753a24442858a7c5c49ed8cd69192af4262855e9929ed455209124b1d58b3c22471a8a622bda227b3120c92a629f5484f66210e2ba8d3da8a1495131bd9314f95522bd1464c556106a310e33d2a1ad46ab24ab14897f28c92ac53a2c4ab93f36cdc9fa9645eeb3154b268add)))
(br 159
(br 90
(br 88
(k 7 13 0x1e455e037515baea14a381dd9db6d1426eb6a5d7602c1122276d108d9d97b8305ed57068f17a7db683ed8d432eca18bdc1e2c97d6eba57c2d3552d2bcd6e77a1a295d0c1aa9796753b4513b2395b0c946ced1f6dbac944955626d170b2ab60855975495a3735784964eab24abb5ec748e88edd4ba92828b012dcec1e67655abd9e136aba4c3b8b655abd864ec8e96c57460cfb6992aad7add)
(br 81
(k 7 10 0xa914b2033b4993b5794b2965b5eb3c1657a5d676c920224ca15ac4197abbb194d4d4a6d4493dd4285759ae069629c649dc51cbbaf8a72ea7b05953aec3b8f69bb98cc3b840e3501b390108d53aec53a4e2bd1ee65b1924fa5e76d5)
(br 74
(k 7 12 0x2f480cd42f5930d2b2406ab1d21a1822ef1ebd5ce3b5126a5ac2ad7b43c09354deae15f7926b5b9d8a1aaec31359ddcecf4529656c9b18668aaca1c09b11576f0b3011518e99e23a9b23a3523a8f6884d86716e971d60a4c4ea9a86a86e648c46adb2517680cd6ae23411b5547db5353767775)
(k 8 13 0x11d2ec4c57b8f2b615b6ac35424351d5ee044066b571579acec1dd6e5864e475551bb5d5e84d9d498acf1d1ba86d843b84d602d12b6ddd8dd42535b20e1aa10b0ed496aa9318696750e3abdc08a8aba4c6d6bac74aeaeb35b99359dd2c338930b64ed36d5578cbd1c1377333d9d3e2b68326c58d0620cbe5cc2f507630d5a0ec76733820da2af06741af48f275584d9438117655af491d5cc18c65e957735b81067757d2c20eb652caad6d5e5ccb9ced4e5b01d6c6d14f9ecada3ac095db9a76474c91559db571a9b2e808e674da7624abb5e82f54ea1c9556d120255426eab6d92894a461a26ca78eb049d8ada76af2d880969aadccb9d1d3620c9b5db54f32f))))
(br 96
(k 8 13 0x2c44daac2ce95a2d24246a25eeaa48cc1dec12a8db5ac68a17655d14246baa2ec41238baee44ae95dab95535caa9ae672471db4cbe4abd17a1759adb494943aad24d62451d2f21357b5516955d3b3597860f1b490c1e365f554d551123a491d23a5bbd8bbab8772a32748dd4ada6a3256b22ebb918bb23b27b3d152b0d173ab8c8ae4a1b49572e957136405473eda4b683ee342e76997db6aa09b8d86d2c80969aad64f2104b910d209738121a2be96ba852d67aaa8692e049add4b77b2aa2ed59142b9ba84bd1ab6973551770dc0d5cb39355d46192739d9ef62ec9d857a36eb5591d152ad5)
(br 162
(br 78
(k 7 12 0x12548c4359248dba23a54485c6c8d7b6b1236a97a2f6b65d0c1c3692ad9571ba6aabd1dbc8add2686142d5344678a193b26ea354b99dc4ee8ecf28727b3813ed18ea476b56e7a950bb6a88ed24a10ee358a155d0d3b648a8c75634ed7aa3093b9a922159256d3b1a2931356899eaf6e827c6bc8ed73d2b6344abc1c957ab1)
(k 8 12 0x3242bed651eb628eaf4ed9e688b1095559a4589dd92dd2d69d8a68aadda886eec5624dc83374b129a95b386ed44b108ee254dc1a56b248c4a76231edda186bec6476b0552553f5b9eaf450833abc161b3ced6257c0435ab60b13bdd676c96e85da8cb18a1a3a55aa37428edda8d64545bb8302dd1dbab109fad894a629f48ed73d5eaa4254c309ed0c49d57674a8b3ced46c96e85ba84c956c5b976a30c2a893ba6880d0d676e95b9ea55aa287510a7688a19a192b5d56b12a2245514a963670a8e0e4e287515196b58d6491929436b62c69f434d89a20d65ddcea323b5cf57a85))
(k 8 12 0x475860d6ab64b745371a2154d6e80ae85534c3c1af63a0ee2ad0ac9436ea9512fad9438e8bd86d5486a3a43447592a342957254206b23ea8cab9473d6a858dba51abc56dbb570205bac951a14689576ecd43023463b2f0fab1918d711d2457b235d8c1d0c91a3a28c5ea4722474a4d8c45c8f06b1246b8cf71660c55e8e9acf4a1cbeb725aea7408564b76ea09f2ed7a9da8c25646a6a7b576a858a8e8092564b7456e5e37562317435186bac54362c97d6eaebdae892b744f6e21bb2f085376e33d48848ac62adae7d58af4508b940a8e4d53d0a10b4b75906d268ca16d42693c869142b951b56d2a9))))
(br 90
(k 8 14 0x8096d1e5dcec5b6034b29623c47b249daed474d055cbece345225041a2ab578ab5ea46ba0afae833e1e8b7b45e8e0c3a5abc4294b578cf356774580b74506f65eeb618d8f12b7b9d8ab56c18e8b3b3e947056f5f4558856f5e5eef3450790bb6862eb1d7da6b213ac9baced1e0951dc6e98d4e5d5473b093b2a769b2babaa0212a632ea8093ef6564b2a03758baae872506ed2f1e08355d8d43b39474bc48a8e355774b3c94750c6a8bd64d2d4628f5117664d152b0d059d2a676489560858d0c9b079c4d2ca58c4d2cfa095c4a6caba1b044d83762556099a5a6c0fb433c962ab60dcd261738682152745b3d2d5e182544c14289130713432c6bb0d128b87306f658543c7850e6f65b3d2d7b1d)
(br 96
(k 8 12 0x1695141ae764ef3a2f745bc94732687590e72f2220a1a568a85145a5c4592514165bdd0e8a9b0a29f697110fe855587d59d232f628b65165ac9637b55d0c1f4559ae8a594a4d151e595512cb454ad2d7b1d06ba5855c755b1794685f4e8286936511d55a742763abca8e8d35d2e8a23b43043d15762929b8e86b48d2c9491dbacbd0a28624448d9693752eb510326cb7ba18d1b06c95feb656ece08b5da844eb2697454ac342751a97ad25461a58c52ed3472ca55ea2c9a68bb2b2a5c04a58addf4a5db602a11762e76753861a844da9b43176b985da7587674ab268ad5)
(br 162
(br 78
(k 8 11 0xa58ab43aec2bd762e6b295e88aad631d19e618c380b74618adade0228cb994635d9d76d5093c38a19d90d5ecd1afe8ba58d109534686ab147888af2ceaeaada34b8e8b108347a540bf99a58a14a9bd19d592b69dc5d0e5a55158b44b3b5576bd17baf8dd21a952c6ae34468aacb2ace21aa115685badee8622245cbadef12ab0952c5162f71242a3c525578b81647ea745886a2c6aa1b174a962bbad859d76d516221556dd9d8a30ab4a8ab688bd28cc347833a5576450856e841aeb118690d50e3a5f11186886c452221b75c0d2696c9)
(k 8 13 0x2542c4ce509062c5760a28b54592bd0af8094b20d7a2eaa8cec1c6a2bd64b74296bd30cce225760bb3d08f9db74a1a5445a8592d50a10aa56e2295648bfab641a3b4b31230c47b125ba5a761659e9635b11128b134b45e1c475560964ad2d06af0a29d90d2a9112b74d4ad457a13b12b4b57b3c13c55abd1ec3055baaa22eaab348a5a7775544eec908b2bd2a6254d2aaf5ba910875d8c308f548add456e09522d1f752ca9db635155b25ba45c5bd2d3b0c94a962bb011aeeb62eca3a593d1522c493558c951d2f328b29610da4d2e3a5dabc5da7621b1759c55b26b7515e8a5b0d011521cecebb0a15b8871519ea5552254a12dcbb51b25aa85))
(k 8 12 0x216e3659e8c392af49294710a915eb74ce9598690d284ea29cb921a479e576d50ada8698d9423eb6a1c957a023d476542b244c6ca143ace04a3d864abd6e886b44dd0af5d94d648d18e8af6e81fca364b750b75172988bb13188b261a33e2f479606f7438e8b1c441315cb2622750a364a15bb6517962f1a31747bd85967b8b5e6b632468b741bd1634556bda1c953b5d165868b2a8ebd028d0b5db2b25ba43447a1a634bfb1b3d28f0d46aecabaca9eb25aa1763461a30dba8521a8e828c51d7592dd42dd458d0659c28d0b5d648832ee1a29651d0e3b651764ed57648abb267ad54e830cee88b741a33d0fa86d957a4ec2bd0e11eab27e3c302bd346c6322c9baacb676ea14a695648f2a31e1a363b3d35ba44491af42974da1d94a5a87758e8bd86a552351)))))))))
(br 155
(br 165
(br 142
(br 161
(k 8 13 0x3652d18ca295d2aad99f85aefe9f4fe5aab29296b3c2b69229242e15556c81837fa4ae36306ca7eff6b30a5ad9e5b291556c9310eeb9b56d94e9715ccb8a8ad592930aaeeaf5f6b968cc8ab60e04b589b2029760b66f73321267e8a969595adb22d739035f81aac26dab5b64cfd26f636549172324c36cc24b684068b996ac1bba5b8ebed72d4f9812aab592d0adaab66dbaf12dd89994d5556cefe7f8302f6db89ccb0a2e32dc18333814065b83cf8b6b0b39bb8a28bbb3d9530a1e4febd9ce6424f83097678ef5e0b549c9c5599f39bbb06f66057b644d8b2a1b2ca9013476381c8e0c2f712322abb986c6db39068aaba9ccb6707bf16dca8d14e707779f8182abaee6c9485eb746caaf4a146bd3573f4b4db6b0c4e94c4afb99cd97dd589f28c36aad77cfefecf65)
(br 107
(k 6 10 0x13e6b5eb2427672968b2dae7eab17a2d365558c130c275b25b8b168aacc94ddec618c35599205bb2aad6e157492f4aab652d46db427d5608b4ca5c365a25caaeff35)
(br 152
(k 6 10 0x3f9ba0f8d10fe3655d4a556c3368e50a53973697374b9ad6e37b0b5ae29f1b23393a2ac55a655f7b99add35)
(br 170
(k 7 12 0x165444849655a88c6ea2c28e94c25ba1b3655a91c3655a2bc60b66669fa5c88a5a0aa445bb094841bf88e4c60dfea69fcb7064b436488b76124fe5b832425ae5b654ddb4606ce90921b5a9a4b488cf43051196d943652d2bd3f33c48c0ccc3074e9f8b4dad6190d96f6b71b22ae1251c306c78396860cb65e2ac55cb4c0b762335)
(k 8 12 0x25b8530b3d1094ddec6fd5d5585dd71a2c071a57549534a4d86529ec9c4f556264cf053c6a7aabbfcd44d8b6ae42ca58abcced14056a0fe4fb0c5b8fe5b18528a67689854b59e2c4969e5869b6e9012f4366caad16b183735693c26cce49cdeb1172f75591c5b9396e9275a89f376222b50113e51b765a05bd95a22c32780ad42556e3f9462dd26dd2d868ad42b59ec92e25c4b2e26da2cb7b49ec2dd4d84fcf52d101c6a7b1106dbd84b0767f5ba6a19932baf06790eaf0f6193d95567d202404c125a0e293d95826cab460b945b97f5dc7bacbbf93af5565945256f7b0b29fd2a72db59259459692426c25956f7b1110db2d0cad9b29cb6d109bb8c0d14b0d977f2730288cd5ba6b)))))
(br 136
(k 8 13 0x61d4345554a8ada9e864cf5316954a1436d4c68a59d532ce5e6e254cb8de6dab72e2b3d46ab2d04fae6f20b74d95e952e6aa09da7d732d1510fb7d4a9515f57215e952e65b551722e4d7314b9551d49e93d5565a3a8a913626d4a54b0c1f49d4d9314b4d6b731dc53b649354e42beaa2dd359ec84b0ada9eaceaa8bd27663452ce988a52e3555ba4e9a97154c19e4b3aabc59d553ca0edb2d50b5450849d42ab609512620a12a9be4eab64901203272daa6844dc54d4d5573161b941b3510a9e0d6ea8ce6aa213554d6624d64e27cb2a6a7d59d3126a998949ca0230cb716d98935aa9049a96e6dd089a9d4458a167c055e998fcbcacea9979556a2938b3d55799a9665add)
(k 8 11 0x14a9ade49e889b1992dd1ba64b54e50832ab5728d722b49ea942deae54452add5f556e9cb2910ab2856707550c997c0eda2b2426dac11795595e2fecf41ae66a0c1be8cf30460d5ebb0105e6db7f609511b22e54560cd6032d5a955155b6dfc56894addaf3d5e89adf4276b9a8d74aab242f3559acb40ad31dfe6ab08b75445fd73359e85857fa9a6c2e65f5117f55f0735aac0caea7660565aa93da893d93857ae4c155c33d5e234ad4f532a114233efa5febab59ac05ab21)))
(br 157
(br 138
(br 100
(k 7 10 0xaeab451b1a3052d5ed376d080d9ca153967285472712d59d4628ccfa6e5f43035a7c971bd7259cf70a32acde42cbe861ec6312d808f252a8c9091153496a7a85b3aae4e6d0a8943b3a8ca8cf62e1369e9437ba9c06f44a54a6bdeceab2ce2c6b39546e5449d5296350cf2a393d24bf8398b55593781969492daaacb5460a35c9dca7d4d679e8a30b9222a13faadef5f)
(k 8 14 0x12128d42d5057b565e4aa4633c528af1367f26b55420fe52b544d53e678d75193533cb58c6d535cf4545ab2106b26daaf74b92129e950974ab44147639a8f728e9218ebed755ae4a8a421475f10b5196851c9c28e4f8d13e2443cab5466f508446cf27127c696412f6b9c6a2a1967939bcaa82f66337d7dae8555af45783fa9c33cd6af508a7aae5e15ea10a5264bdb5cfe48a5c469513e8abd9d031321427fa4dec4a14280d7cb5d24f2ab7b8ad15b6d0f3250ab236bb0190b044f8aa9655a3044f9fc60a360215a4b2028d26c508b94f8d5568d51aa8d80d9d4635455b04c3a6c26ef2aad44cf9538082ad0a7fb1d0e5e26a4697954d36ad0791837992dc49a83cad6d50c77926b67aec0642b5))
(br 132
(k 7 10 0x9f2b425daa0b2a324e39cf5ba58b3c6e85ed3655ab59e4849392524e5fc1b744f9ee90a5daab9058a5cab24aaacb55a0faaf242976ab0450e4a51451c95ba728dd3546edec519ba91d0c254773d92d4f4c63554655c9cda48c3967b272f256d79ac9799ec96bec9)
(br 139
(k 7 9 0x50c4f5aa6ec4460a8a2b8a2cf4db2528a61edaa889ee1d7b0b9d693d4cd45aa182304ad1aa35d826d4ddecc3db64b212425967a27cae13158ed765d08b189fdb8c6a7d1a5736e2e490a7bb7c38b159ec66db68bd09fdb95ea32d)
(br 136
(k 8 12 0x49c64d1457e7a2352f608bcd7d932d0fa508ab254a1b6892aae9a25b554c498a4f4964b943b9421ee96a429731ab697996a858229c9f2aaaf15f2be5aa109eb5c9f968a8cb4a8cf642975c8c6d152d2c36d5249e92e254f7538a12e4285527b51d7d92d5155a89353664e59cb106d6aae43689b4f6bec996b742cf83a290316345928c939642284b90d65195e6f0f2aaac65a514519572d24a2144f4f764a8cab969febe2ab035152107f9e89fbc8afa3571aacb6a235cc91125caac516c2a1548e50a15197928b6755b264ebd)
(k 7 13 0x648b2d5e6a4c64a1835d0cf0fac1aecd464857a88b3d5e6b2d5a8558bdaad5ac1728b51315a96793a6a079306bab549d35e69b46095d5aa64bd93d5093509bc38ad26c9f5d5aabdaa304c918264c944d5821376d4b592b51923132d49552a8af4509ae5846bc94da1515ccf53225c9aad4bda6aa157b560721)))))
(br 173
(br 85
(k 8 12 0x1836515ad99aad459582e508318293569ca49cf76ec24545212d22c68a35d5590c957a55493a5493a72b16e8aa8a949e62c9142b3b040f331b38aadf4671fd160a998e453ec372c446355590827fab17b7b5b8bdadb65126b52f4da64d0721929454249ea7eb16ec5c0bd6ba7c547264d6c76741868a7c405815b726b1d9d5e2349f8c941a66ad2aa6b942bd908c12f4d59063455e4f1066ba2c6497a9f0a111a93b655a555255ec84569866895535d9216ed72840fe83a8a4e1bc7f22ebe7d5ecf4f21362ddaeb915ac91169995ebd0e2468a8e4d634fcbc57cd917a64f059d508b7aa888adc469365ba0d3327f5f6bcf416e855c9b24d47115e3656a9b1275a95eb76886f16e6704337d7c6ad365ba0d93674a8bd067939361573ea7cfec3083338a13fb245ecfe19d3257b05ef15)
(br 77
(k 8 13 0x1e51711a31b55568c30f2b74d5279ec84e50d91b2c33c839adab7173699786093d1767e4f4f2d5909ef1514588888cf4fe0d70eb5590c0d5a4949ec444467b1710654481a23331d6e21034fa0cbdcce2f216a881c5c6ccf52f0adb89038bc8415b5545e43331110f2d99ed7e2ac933a4949aa6529be9254a6ba4d4578af306e3258189fab21048327f310c181d5643258b856b040fb890feadb2a06d13642734d29baba98a8ead3e2bc579e46c9715555f5d547272f2aa5c4fa0dac3304c9b69292aa304fb71ae9552ab5d27e099bdd4d27b8a2f9d0c94f8c336db55b218aad42867a948f7928a2ac450dcc99d9464c0e2e49d5127b0912faace622dd)
(br 69
(k 8 12 0x5453ebd2aa595577bb0c2f53e1cb790ad60a2b5557a341deae455b220d272a6220f78ad0c4f5aa3dc1f51a54c857ba109e494f22f45eaa6da5351727abda8a0d3e22ad912150c8392c0c4c64e49ccf0f716af7422a32f3dd063debf1153b24a2a725b5279089ca8b3d15f211219a8bd242c39e9e48b89911aaf90a55aa02c6da9f5ec45ca2e4bd29c9093526b210991333590e0caac30c39a8485aac393abe2aa11278891722e424aeaf9094455e79222b1ac91722e88e0c91e7c919458bf04a28fea8a6b559e9eedd)
(br 61
(k 7 11 0x2d43a9175a93d5081427933aa66628454ad4b62d450b54dd49b0c3f8b51ba3f8d55aae66a242b9325529f2e61fc8d20423543730e2102a13fd962a4845a99315818729aac13743f952c988a9c0cf45e43255a845ece950a18bcf45467a27aa16784f666a18bc85aa4f427673116e88ba0c285035f1933d14d4a5072f0a161aba94842a84b58bc862ab7)
(k 8 11 0x7d142c10a18092228496771ca5e8b76e85bc556aa7109c18762f6420ef9b0b7508cc2f4ee4bb388d12180e0c407064b9fabc355422145d1e57a4556a0b56a97b5316a5e92ccf5792119c909e48ba42d50852e857b452a354b0af4f3151b22f642979878bc8c4bcf2454a14a848942d590ad56e830956e90112add1ba4558219e7ea13b86e943674fc1baa1389bc8a8d94e5096e890c5490b54dd509dd5e0faaac5499c5cae9554fe2a4862eb51aa5e8d516f151aa5e9764213f9eb5454af4f24d46aaa44fdaab74aa8506c30afbd9ae2f50630c2dd2ac1182d5091272909e53f9ea2abd508608c15b8949f459d075d80c84ac9553064317041b456e9788d10a3e942b790c556a1674c673110999fc5c9e8af61c25ba93)))))
(br 181
(br 77
(k 8 13 0xa1242a322a9091596e4c9e8d533d1145e5a2852d45c28d933ec556f890d9ae91113d59ee315968519b33d0a18a9318ec867f6d2122bc5ac745a8d9bc9112e2d9aa8339469950c56437b0a6a7c96c5eb22a6d94b64245c888b51c62f2d25a4f62a4a427ad76caef3f8e896cf4a494596e5e2eb7c489eb65152b31117196a8a27ad94b63b3f12dac92d9ec5ebe3dc728286c2bcd4d558a8d98ec86f73325a59c428a2ac542dd8b9170a1b69bf6de9280cfc51895bdd9d2f186f78a86089f6cd646c8a28e75f03f64a8f0628c6e8d2e0e93453561dd46d9b398336421577d29bf6970765accfc12b672ce85a48b8929b38b3cff06b16cdee3b43)
(br 85
(k 8 13 0xf722a51a2d1712d8892f8a87d25a84d563a8b8e544496c541a3799f97908f5545c74acc5ebe8d12d889598baa42529ec542553dbcc767e4b4aaaf31d23a96eae2eb717b8889eaf57b8b888bdc6b8da9ea2b3f06b1bcd59feb29ec5ebe554b2c7469ee29ea2a90cfc16babaf8b8c74aa8e26ccb72e2aba79095f9ec5d6f3305795533c551d6091d5e88b27e8aa9c554d7318d69727a2f628517157b9febe27add4255264c8e96d476420d77935c364d63ec567b3f035b74bd9ec5caa8b0aaa678aded6f231ba1394ad662e13f2d42436613594bc6c81476536d9c30947839cdec468afa2c38a8f0606ae92b136deca3b3844b6417aa3c1d141b3ab91d96b33f2caaaae20e2bd3568bb6571accce3a35f1d06b42a133f05eadc6f5191d13f274d637a8ef7670d9449ab4fcbe2b43)
(br 69
(k 8 13 0x61c748ab06475873d1112857a4751764a8c61c8c96a2a4bd72aa872a84bdd564223b2d17a4748b9558ecb563830bd88a2a8ecf4aa8bd888c13262b2fb18242b95097a9f0ad47582af9188e8af53e5a6445d51e0c2f284d563b592224462a19315115bccfe3b3d08aaf44551dc1b055f23afa343944f57a6349894258af6db2d8886a96d96a8e2e0bd96c44a28dd5b65b17b18bd06ed16af0991aa47b8f76192d9489c89fa7eb2dd8b8d9051b66135936f2f139c1dec468bd324516beb1c18d5af58305ea370745accfe3a09f1c67ec902e51ad7ead3f2f1725a57a2c22347fc0da76e18723bdbde2b43)
(br 53
(br 161
(k 7 11 0xe6b1a6622f594bcfe4748e8649b2dd8bd652eb71b2948509456cb246ae72bd3562e32456986d9145585923649ca8a916eaf63a3245e86f5875e36585bbcbc3fac2f78aa7c142d5142b9142bd1eeb3a6697b262a0c1cfc4c67e97aceb76eaf4b39454567e0fead2ceb7a68391b57ac98e884b248495f9f8c9b3c54c1b562ea3)
(k 8 14 0x192ad3199e970d50ee8b837c5e66c95c97b45c3ba2f635ea8c2b4c66791711764ac439af5460fe6c80ab15426c67f2757212d88d8d7a9f22e58896c5d7aa3b6a3427d2d88858a7c96a8e2e1455e8e5bdc4428abd3557b4f8d525abd51c5e6628a9f28b0991aa422ac93b9154f88a8c921eac3768a8a9ce7e0bd8e93f142c18ac86f6374c0a525c67a97c544c97a3757b4a4aca7b3fbc91527d7baac7406d3665a4b68add155515aa2f26bd25558aa8f062ab390bcd272e5e6bf2d1926cc76b317b182572e9f84752d649315ee5e2f590accfe3a4b62e3571512dd98a1d5c5ebf3d2ae15f1525b17cb8ce88ee9ecb55bdc8666b7))
(k 8 13 0x13d3dc31acea728c12da9c45ae4454e5189fb5c96a2a88a9ca3afa34246772852d8484f8b951b562e13d215615092d98b5622a914d14b298e85ac04434262a5653d182b18b8c912ea545491b5484b741aa3d2971a849176ecb4d2324dd13f10d098ad5c59f5659ca3c991d45c60917ce9f45a98355b191d1832199cb4ee474b3c54484dd8b93d4a5178e9678ad9459c60a12b1d54d78ad5c115477275345eaa98933262456a657252a5c493d59ebf2d428d54244049cb45ba4f499c85ab1727a8493d14a810a2c342c5542b7)))))
(br 189
(br 85
(br 144
(k 6 9 0x57d558325133151551359fb6f61182998a8b0d563b2324a53d55129a7aaac10b7b0cfe2a2ee27eb7b8d3c5bd563b33)
(k 8 14 0x9f93250535a4c54cca7e1a2932f34936c742c3411722656b358a888d143262a6d8ed8c3386f264324ce6d8ac0c2953abb85e9e43c93b778a84ec562e0c9368d90e26f24ca71d06b1fd922f48eb24f223a3fb24a09aeb92ac56c619315819294944254592c440fa56cd5725e8c2d7d931506ba487f1b93f4bc74929358a89f9455950a6cb24b08febd8ed0c8ac0f06a301827181ab45493346af64a4252748c21371bc8d994d0c5dc4451b5f29a461556ca6ee3338e8a18b1d16071724e5e44fe8b652ee27a729f9b494af24feca53a1c76ce22284c945851a2230917a84a34a4c9ec62ca516c3272cab0ce4516ca425976beab3fa1c7706b114193a6a9286b1feae1ad6117b258e9271fc549824b949378a1304fe3b18664a7e2224ebd0f25291dd0850b04d25cd3e0cfa757cc71199826d3560c560609f3fd5c92c7646f7))
(br 77
(k 8 14 0x366e31d3dc8b9ca5c64a2aac14fe2a15e6cab4c91b2b58ec841221796d6e2e4b51f89c992182af3656b1d24a1a25cc9d3f4e63b83588c91b2648c9182a18aa4aad1716c97d8895e1b333648aaa348aab542d50bcb04af286e611d31943830a18aa3b71b2961016e61e76667d8a9398edc5b2b590d4c5c9924759e494649af15143175b8b71ac509bc648cc1fc678322e45c991b4c98a893375098ea56ce1ba50c5cb2893945826e85adc5672cabca13836cc7562524a17bd0c57daa5b86a9ec49592244c935d6f8351864945c1c9562455ee182649332f2aab056b25133649332658315155929552ab8d468b50db1706b31875aaae6ba1e50916aaf56b564303)
(k 8 14 0x12e1d5925ac946089ca76924e4c988c74445ba4463a26b1522a4cc5ca4a231d4a8cf19e4d64e8bb54c9518dd1471581d9c2a48ea8ca7648a11428ea9d822229561bdc11b511433f5c8a12342dc93b2a231d60853b05ca2dcc90b799932a124ab3ac22dc53ae6fa8d1724985452eb981d75aa2af554c493284ae860d863a4c6ae1173eb05261cb6d50d4c476aa98943331aa142b760c0d6b2117a29dba27c2f91d538fc2f8d65706d923246ea4e8645415d7a4759edd0a155caec9a984b91164c949c9924251b1d1116e8bd4444459309928326137910946d54554aaacbbb071b2e5e7e146678dd2893f659c96593d0e3b835889917a2929761e0c8e8c90b94bb0e2b530c38ac8dee18267a3418f064c99f352a435d31d0a3ac911515b354ca848e846af446952c94f91d57961050a7cd75761c8e428b)))
(br 85
(br 213
(br 161
(k 7 11 0x22f251b29989ce0e4684c7492a3a2731d33eab9b24742e602689b56b15b3a544cd3f4263a16d26b6557e2a1c63b3fc184b4db1d064adcd61c4df15b3a8c1839fa07258484e437c0ebe4e6b3258b86ccfc9f9172726a4496a159c1cfe468d00a26d33d9c9f6ca6ccf86d9993513f569a3656c9c63ab115d36a0613f6933e81dcc477276723a0bed92d49f36d8e2b2f)
(br 177
(k 8 14 0x11d09fd65bacf2228b87f2de3ac915a589eec11163f917456a21627bb0458b466a0b592cfe4e14a9fa54a35b8a891196b24144b58ab4454a521ec67213839f89d2d5a2b128c64982f73e9251531722e2a47f45c6f811832905bc56ae2c53d306893de4b3f35de496a2e8a91d13db0aae3dc57159a8b0aaf1518da4a7b1d9395926a8ad5c8b9835de2b513e92d45c3664f1d2a29a957938445466ca25395bc54d76725214f648a55ecb6225662e0d9609542af672ac9c60a349ea5e09ccfcd63f1924f51ade2aa112d92896af6222b3258b8a504bd22bda89c44bc955ca3413c5f4f67e22539b3ade2ad7)
(k 8 12 0x9295ac12bec926aa886325a7faf8c93e93f252a8dfcd77915f9693d908b729aa899e2b670afcb622908678aa842be9b4d4b75fd5a72850a62a88b525ebe9b1319686757e4aa916a5e64ab764dcc1169fd5e4a0d6649cb791213dc5b9f872a3516a126a135b98ad3e17b8d364f70b736c867ed78a93557c4c4d73c9ee2b0d19aa7c365922bea7e74fa98a2c2decaaf9ae3dcb4d3c2f4fb5f92cfe3a4540bdafcf67f258bc8c294b596903928bbc944feef1d092af4e26cc84508c9bc848eef3f6bcf4bce5d6e246a52e6abcb488b76a29391d0fb3d23af727a7bd744e62b031238a8f74f45e51a6cd363b3f0b5ac91548c0dd4a8ace49c9af659ec5ebf33)))
(br 177
(k 8 15 0xa135c235278e87d222a1127889558eedf06b11575e64a24edd8897911a9ad54b296549d0e3b590b6aa32d5e89aa872d8e8c15453550e2b2f1512b35515557b765a2532d183352f29cadd2728a3647e272f29cb1a50e8a4f8e8a1a4e6baf41e4d252927b9b247bb04a29b224e6f19ee61466b0c9449ee7fab89c518bd254b9cbe8a5843472b35ab93516e5266aa549f1a4f8ad9c2c6521516ecb459dba5457b570bd96abe2204cd0e5e7123403fcbf0ab3a0d49a8a8612ab99ad5c3466aaf8aa7c20c589ef5f9289ab746ecb4aac96220d1578abb25062f4c950c5572628622b73c85a992b74acbc60bde2b0325a818a1c544ac0ecf17)
(k 8 13 0x28b252aaa8947152a29ac8411d2e458a33dcff5f15a4b93526a3f89d421fcb72424716e9a97eab570aae4e5a90828a71365366713654726ab9fe2b67111a8ace4444959268d14fa223455092d17a8a8c988d173e57545111bcace98d4726263252cf15abdcc59e5a27c8ad9c7f6c82d52b1545cb63261b73f2d06f1389f151928aa7c13aa8c573f175188eb65152feafcb4bb8524626f3658ed17072722e3072d1b4bc939c1c263b9f0b1948d78ad5d16495170c951a5f1581d0c5462254492d5c92d7d152aea8c86062ca60d0d2d4862f33)))
(br 153
(k 6 11 0x51c0d4ccf45c722bf531b2b5b8c749692d6e83cb0ccf0e26cd7c1a3a519e5adc6bfa354e3b59222f71829693254e2e1aa6ccb454cf2b7c48d5396a254e4f21)
(br 161
(k 7 10 0x4b41d4da40ebf252a296ca41466ed267259e071716a425921dc6a95f64c5c96a72a8d4c50592948c93cd9d464a460d6a949b499978c130def15084b668a2be8b1912d7035328b679695311616528f6f81a9e0c093c1b06e254d9f590d1a2d9e4f1d)
(br 169
(k 8 14 0x4943665a30e4e7523acf24e1b32d3a99e1b268d442d91781ce6ce950c9b899e15f45daab733c4c65ac90d75b9721dc8b9bd92a514ac3a7355b381e5426044471b9361eab2d22b510962aa7d2856e678aaa859339c1a8c45dba0b59cc5d1196896ad496a726d2bac1d7e4a2bebfcb53924a31b39b3c9e3ab106a8eb7196a3a2dc576da7516a998acbc45a0635c4752d5acc45b73a6b8d598937020cf6092522a92a0d1d64ab445d672858220d1d64ad44d55a28535808d792b54f222abcc0c22f3e0eb2d2d515c9db46182bd6b814ccd6ab21)
(k 7 12 0x4d4556db39333452428b8978a9bb5114524335b091114717b6d1c968a4e3452949c3ce468a2f45b68c9376a36708e284e667cb61ae5b0b735ce60a36ab24ee1b1f8b70a33fb24975f16e0be146c93045e6f2ce121c6aa2c9989ae3f04e9b38124aa513ad1a2e7c546e24b567af9154ce4c3622b5d514a29c44be8a90d042a32d516ce97a94f773))))))))))
(br 161
(br 145
(br 85
(br 139
(k 7 11 0x9fa2a72716eb0c86925ce9454e6fe4564ec91422fe9396d2232b3abd093d96721555eda5392ca165b4dee7f7592ac4064e768a95848bfe2d759c83fad37b9282eb49bfc9d655461a2daad494aaada2b64b75272aad7c6baab492ae555b7afa1cbaa1a958ad6457dae5544ab5f3e17f6eb644597fd5af6724e49c856757395e8ad3261b7f938375b38b06c8af5645dae7f3d)
(br 142
(k 8 12 0x51497a9c0b6d2c8f9fc18a2e0eff27292cf8a76c82329ed6d5edcbf8b1b7897a2d4e214d918b45a9eee2f42f4c6d96ba7c1ad823234b2c4a5d250a0e253b05262e4dd2dd7a3860a7c1c9f565b060ccf6d93d2d6aa28ad22ad117a3574b16f2f4488b3575d3074b56d245bb7422f0622dbb9e88b3565b978710be68a3562a76ccfc2a2b0a16ca2aaa8a457a0a4e0d1b3f5fc0c6a75a8524cead8a8a496d33e0ecb2724e9a8a4ddc538bd33c9f069536e42565bfa1eb215159692468b7358a8d25654addca4847e7ecb27a58524d93097271060ccf770d95eb5e7e8d1b7ac84f1b25169267c193f04291c4fcf9939fe0d7f116524abb7b2c9d637b)
(k 8 13 0x36442aae116253ababdd4da305b2b105ca1c4b90f7f13c5ca7eaf4b042ac45fd57bdd655b2502f55d3f5ba4e0eaaf80e253bf8be4fd5e96c943822cac87efe93b252add127a294b968c4c9cb0d64a492b4bb28a79e8c136445cb45769645af72724e318b2a1c9562516c9192129a5d5e5a9fbf864d64616af4b12fcb82f53f4babcb4d58aedfe96458b50c1a599ef6157bfd2c19d828b0b2d242f6eb2933ded5a18c33b128b64c9ee228b5916e3241db06af4b32e306af2d0526ee6311a955385b5b8324ce95bda973faac342832f2833d3682f50b59a4887091ba885244da9527e24abdba93d3689fd6692790a4a4abd1a292cbd3d3c8bd27d0e6ac13d6ceae7e5b063baaaf7b4aeddae2f45ed6eb91b28d32630695bd9490dfb2f49c1dee7f590b6c98a745cbc64dae63d514feef3daa8bd13fba93fafd64bbcf67315)))
(br 69
(k 8 12 0x4746c9ca3648f10e8ba85521b48b82aa1cfea10c655d0e4f5158bb655ac91ee349170d6d550ae452515438a1325ee27b1513d64858dfcb5cf5bb3924a118ab9c51e2c6fef78baf45dd923c86ca8ac94a81e4b19fb656b24e2f52a49d637b8e89512d1d55ab1848bd2f6c9046ab612b11922049ca2ad9bdd64b49595a41438964d14b4a8b7fad8b10c9a48bddbaff59bdc9d0e2ab6f4fc9fc743657b1506cdbd7a23ad923b6b9fddc22ac9b4ab72797a9c93895456ae7b8e524f0db894b55cf7af898bdd5b5244ab662e52c52e1217b7b8ec9c4788e4f436672b1389594f4ff176e87122b570ad3261a8ac9c3b9621c50d456b21b33f56e7b175084ca537b0e5589c43962e86aa52ec3)
(br 53
(k 8 13 0x6e92786a840ef5717b4fd5a8ec9e968f0b96483be2e7e0bed90d9649dc8b9ff5645c6de8b3f3984917228b7f4fe9285023a2a84d90bd2e4dddbade05e63bb9fef612617cfedd21264c342fa4f1d0935a4cf3fa5adc3b8d92f6ee7b80d315bf9159fc5cf71b2364b95b89c88ab66ff9f8b90f5612ab111a293770773fce49ccfe2e375eebd05df3f493754217b155b69e143493badce617b7717b1706312a8aaf56e4562f5923ab1028447778abdef60b110ead649722f4d58badfef6b98ad5c5662a59515bd8431cc47915bfdeeaf179d9551925ed5c324254eebd9cc740c349d94319334916ed9bb8b704b9ddaab91bac3056a1eeac9abc26969f)
(k 8 12 0x55f3e2ae793dc569f14e22eabd64f74fdec2f53e0f72eb175ea7c93a9ef69302f4ef5745d3e7305e8874f49e9ee2b31eac2f4b1aba2e734f88eaf42d4f219287ab9ee63127478b516a8f3b8b524e8f9f855e12793dd3ec3a592c272588777bbb953939172fe45476a9a2e935b91724e49e2e7706ba54b113ef649ea6554d78ba4d861eea52f6b92b29398f84a9e76304306fe4344ac74760bc4a8971ddfcc610d4a9dc2f9ae939fadc49909684ee0be6ba4c979fb0e965b))))
(br 139
(br 110
(br 85
(k 8 13 0x1654e49fa129c90c272550d98ea733f5ec0c9c93a27e7e1924e57b75b597523a9cd9757331720ea92de493d6d924748ed941169192925b1a3b274e57a272c9272bd2f25505eca6720d921a964f631ab49d929db384fa72c90afce716d58afce6eabd9ea1ca295f4f6724753d2eaa288ed94d5cf6737d27b41939454e49ccf49c8366930d2c6afce4ca1b2b54c827a6964986d980dd6669505ac75b209d196ca5acc4819719fc96ba27e9caf413f999ad1e43b644e9398e86528b8992c0ebe126b5aa84f6ca58caca76673928a515525aca422d220719ce2d5bac93f9e8b511b451262b57a91bac96d2b1)
(k 8 16 0x499e53f5aa6eca9db4481a76c909109248da4e2bd04dda562116bd7be6c0d99fcc440d925c9032557a1929d37ccd3b3589516a6f4ddcc324b9358abaf6b5b5ec945829b242c4a9649035c9aefe97079358b1459262e4b14d8b114558a6f361529bb986b1629b0955496a0d70358a3c2726f4d93935dfd2ecf15f099d7f1e1b3af06cccee78f2f9394a533bfa5cd62ca85056b454942866c8e7350d7c1b6121ca6d4cd3a5a8e52d4b7732b2266a28be51533bfd950a13fb2a53af266338b77f50a5d36b702b73d0a53fce48f5f05cac4e297458b112aa485896d4297035a86675f1274cd6a0b77b84dcd36c3))
(br 100
(br 175
(k 7 12 0x1634cc9712a9e90927b3f988328fe952e666a31335084a9dd875b06caaf311154e6af2556d864e53151a2c4548aa1b8199860ce4c1ab33fa48cdccc183598aab72581a6c9c95b2033d8685542b5b301ac93f4e67b1515a1b3014a93f56dab9ec36665e4a4ce41479140495ba89c96a20315254d743eaeb333122a2a7226280ab5b33d8e91552418315aca7abd2b2bcc0e4aab)
(k 8 13 0x27a86d5c2929b2ad7227a16c577365ecb5bf9be2aa32ceab9dc9c13dbbc5556454bbd653d4dccc2af77ac9159c881a776310355ddc456b29bbac944ed461494da8c1370d5196f3628c5d59d8aa1a9bb989e97b43947150c5cf5594399b51c355630c6bd4610d38a8c40e2a9fb989ec352e6b10d456e681886dd6929b06cd64abcf62a2848f2ae515b33d86aae662769ca065049dc062a790abab95749e773d2eacdaf627437a3ca4aea799da8c4e91a26c4dced4a56ac64b691569f851dcc45692971875b21ab989f95d536eb1522b0da4895566069b051a0295ba8ad2f51dac8a10febd9eaae6627eb108ac0d362f6f62f440ab6764e5622831524426e7e2962ac10918ace52b751494ee2a17b1581d664b55))
(k 7 11 0x2661debeb713e51cec256ea0f24aa145ea071d0c1b2a2ab191581c96b2ab11d494476ea952c5a24951d125475755ba545c63ab13dd823ddaa9b27a4e61a17b4dd9c4f5373315a2e603278a84dadcc1728b0adc24d2a4953e355473b13992982454bac952a5192524ad530dee9b5a85d56a60c9c608b2ab6b33943428ca4ac215ad180c9ece2e45dc7f568d6ab50ec1ac8d113eb99ec555741)))
(br 142
(br 165
(br 147
(k 8 12 0x30451a8acf116266ad4d89d15132856a14969b5b8bd136330bd2d89b19e0ca292d462544ad3586c908b5892d4d8b90b0d147fb295186af546514596f652551b3e6c192854d82db7f673f98d6e11e8b13663d7f45d14426f623f1e113096fece7f61b7424d6e36493375864fd460932caa89fd2ab717a2f592a32d8c903be3e020ef01589714ab0cc490ab74dad45145261a87bf85de928f10f7fcf8b2e6c08e8bcda3c526b2424c122c4599eca47ddc25349dfdfef62136562c2f4cfaf37e594471b223ebf062deee2d4306cb7b33894efd77b197c3456db2849ad4ce2e62cb09bd9515a99eee8f9f9494f46ea926cca55128aa48dd5265237549a8e6c526cb5d2929e8a4cb6522ef9f1277b018d9f7d5df3e4b1b21a293678b8a945e97d5d757291d8ba96c4f9bb2efeceab)
(br 179
(k 7 10 0x2cad59acd70d14d89cd952d558b2b756eb5080aad1e2e6dd2da6ee4c35ead6e101b2b24b53bb6416a6498d36498934f8498934dad454776292b29b6d64e77eab3380cf6bddaadaf7b0b2ad6a3139af89d31a6d9219b51a1dba2dd6a26c25536631723c9fc5974a5d4da13ad127adda299c17d28a4bcf90c596f7afdf828e73651a2a497329cda1d5703)
(k 8 14 0x932e4c30b6f2c962f5268d058a6ca32aa42ab4bd2593f61b245fef64bd3e3076f0294b6d9b6d7e7eab14a5c986252a8d25014696560c458b74d851a144b5369556d342b4a528e7f5f0f2bd6489f101bfccc0d9c8eaed662ebf3f55f1c425720d94fccc364bf3f5b82034d6c8b728c12a7735a7d7b3317a596924245eb1684a73b1518bdbd8970963ba9eb7193c1b5db33f1495b6ca33c5baf6a209da8e44dd1b2a8cc667036485693f6eadc1ba7d077318aab04d149a556e5b0c91a29f3b8609a2951b2dd5ba6d6a13ed90cf5251e0b5c9d94d9a7cfc3593333b16304be1a2344cb2930a6ecceff030e1e4c5eb165f9f96d2542552e3184ace4cf7f020b655a2e5464a97e06b71164f93916c42972a30715e85f5b9462b42db4562d99fb5d5777)))
(br 150
(br 85
(k 8 14 0x1928113e9fc045c8b1cfe4ea305f06f429c835c0cc1939d5cfd2e6ac999b22baaae2eeb3f6b9452ca5d6c6c1cfe4eb11031929f21a7e304b5963c5b2f3f5b8ae86c84997d6b8b6dec73f9385e97265d6f5ad133f16b5ea7daf2f0436c89e2026eb64a29016c93f262f35158c324bd43a8c51486047e26f351c9ac62a2bd33d464f28a162ad40451b75b2279385b99343e7c6ed160627ea313f6498303b587f2dc9b162a70d6439aea30165cd8ec64c0cfe4343e7c4d9ba2b5625c4a39f9351515eb746ea6b0197b675767)
(k 7 11 0x9f11a7713e51d1c4e93e23abeb714627f755ba5c979b21932719f939bd5f5195f16297b5a2c2be4bb5c664d960ebe51437466d9b9d9e7e5c41635fcba8f75171b9cbe662deb8dcc6ba5c49cb66c8c951e0c60c5a9474db993f28f334bdd435c5c56ac1153a6b26e72fc5859cb6b7192d70b3d7d930316719e7319ea319897d4d67378c30b1c1b24b7270b996f97c78c935c58abe4b81ccf369b))
(br 110
(k 8 13 0x6ca7c4f89caf547471729709fb652eb7061b652e20697aa9395aebe8b1030c9818d16c96f360cf3f40d2e2063650399e6c6c8c981a5eaa21416f8b9fb6503af885344818935ad445a819f515bb250b4510364987091350c6b527e975b85b98d924cd4561b66e69b09fd4438a7b454293910b51a488b16297146588b153ddca2a7367818871fcb52c458b0c36a8a528a321d0ac96c84bdb33f1262549781e5c818b516ed90b192dee7f77aa817a632c54e0a3b39ad6f3f01a379ac86b58e5d2f03af853af73f165bbccc42c9c40d9221d275e85b88748af42933f80aa2c942d149f881ac4a70c633d9cb70855ec9eea24c93af6a2b51270d633c0ec60acc0eef3349ea221417a672dcd72f033af49393d224bac45ba8e7ed90bbcf67e93c26e6ab)
(k 8 13 0xbddce7e930954bd6e3372f60c0c25e58b454e4cca305bb06e72f80b644feb20bf039789f93f2365e4a93f58a9c9f92a24b0397adf2e095b1c0c5382fcbd6ebdcfeeeab29a27cb75e853cbca2a7a97458a4a142669fcbd7b40497a6b64a6c0d364fc97c0c9f9b24fd6e3641e4c6bddbb5c56606564acb6503998b997e5c5ee7e2de5f77558a312eb727211517b39bba8c29eee6bb667e4fed68b1a551a8a1467725db21aea31826bb6716159db8a727a7713ddba5ed6d99993922a31d64146725d44b05ca76b2ba8968799e6e069b0d759c18d2e0d94d96c9e8bd4a98d4e2ce59d2a631ad6fab0a35e93d6ce2e7e6ac10e18d2b751254ed672e9712a51811eb39759d0eb781aaebec9))))
(br 138
(br 150
(br 85
(k 7 12 0x1410855cccc46b649384fae4bd15a92a0286a7235d3ec9baa8c5a606d59012075f9d8afad4d94a9014d547672022f4c99d8809aeb9326833d24e2f5ae17227d93011b2c11822f4f2518aeea202d70de2d30142b24da1363fb24648c9dbadc5e972449ab4fb5e672f)
(k 8 11 0xc951bdcb70b928f2e29ac97ba5c6b9ee146f7378d94b8a728c325466f27a7bd7c4f67e97c5a2c7b8d72a7831af4db986360d534b8f7af8f70f79fa5c4067e35e67730b6ce47bc067f5fb592910e94d9c51ace7bd7cafccc526ce9482d8a3ba949b3b26a727127c18c12858343a532fcda6c4bcf759d4e06d5d592b92f5465fc146b9bad9c33ecfaf378c117a60a844d90a28259d829b6c89b10e5b1eeb39bd46c913626e5eb3ad6e60d767172305ae9b00ee039fb3a9cb38d72cf8150816737a9592b9a0a8ebe28cb93045ccf45c8cf6085cdd5462e67b5706a9935f5cbdd2f3b))
(br 100
(br 151
(k 7 10 0xd92f53b1eecd9bc35d774ddccbb835db33f40d360d78b2ef035baac6c95d9d8b75e8bd1ef3b16b5ea769f0d622d462cea32ce9f9de6cde1675186b4fcec4e86c946adbaa6ee61b4645815e9b28b15a2157a29c87a78539e56b0314e10abd389369f55da44f5b2818c09b281aae9a175b3a6e7741)
(k 8 10 0x519579ed7c3f95f506ae2fb775189b0d6ab0afd3d2ac1506b30317b66efe2feb7a6e8212f7f27b6fb4903af8206a9d7ed2852d2afc26af3b2ee5dd3f097034d8712dd561a39714dbc9559cd7c29b775597d53537414a89fd7cab8ab26db3419e86b13faa90316bc8cfebeab080d34d657d4155ddcbb95d1b33f33703afa6eb3331815444ed3655c06b22764ceb39b1454ddcc0eece45aad0e09b0f33bcd96ccd93654c5a9de766f2ce45aad463362854d4d8ad28556b906328cab8497b068e6eea15aaee6e93674dcee8327))
(k 8 13 0x13f09da558214e5b9379799d6455881903dbaad6e1829b16eabbbcbcafaee9a8d60adc0e675f25d362649515b9eb5586534365369d92b670cfbed64f716e53cbd82137730c3cea744aace5ce5f4d2aa22d4a13f33b5cf5725645bcbc37cec4ec60d7eb23050197a6d6a2b44ab0c2a922136914a84ba5436a1d4a0da99cbd6ad110120645d8d2a61856a0269097d8d5b0368837cec46a85aeb9272049943ad43ab6b21bd772b55597b055741)))
(br 134
(br 147
(k 8 13 0x50dec2f437e6d162922de6cc589da4dcd3628d5927f2f5594466d16404b2ae6872e6d94d8a516ad914d5850ebd55e245e8b50fc325362f4c34596f362f5394049c9b2c9558bd11626c7e18767109a9ace9b0bd51a2cb79b0a4af6ce142c95190158d3f97aaed205ba9e0ca494451546ac8b797c054701da1d8364864a1e021930197aaee6dd1920a2144dec95185bdcc648b5324b61aa14543d4d92a3ba9835740a38364d4e5e525392cac9b3e6d3628c085b1c058222cc1a033f64cbd572d05f22c2fcfcbea9b6755895042b657a68843a146b60aaee2292a12d4bd86097c4aa924fc78a48c138ca6ce1296097c5265367b18255b34d0c1ba96b29bfaad5a3543390e1b142d94d62b4c791e5ec115637652c380823d573f25a6aa8aac89fa8cbfaad33a6945934b)
(k 8 12 0x324951921578351cfc202b75585173655b2427556bd99cbc1572f0c1358c13c8baaac375753ca7eaf4b9993952460c043566b2dd57672968089ad2e72dd9fca41929b3baae51c9b2aeab4f95f192c5d5e7a12a770eea32ac25cd632556c785e9acabcda7e962be51d9c406bf3d2a64f6bf8b025537019e8af95701b3dacb5993afd2e7e136c90c94d8a4dc41f48729e02c13065d67ac955d9c327714d88b2529bcdd1c10f012e25c73618cb8e6c8e5c6cf734da9613a468d70105f36e6b19e7ec955ade5f2d))
(k 8 13 0x4bc0daeb92965b562c13945c93d61b746b89715ab1609aa2ca852e215b5f58e0c57eae96cf415dcda6cabaf92d13666d5bafab6ea2deb3032f608253cfead12ea3081a5d5aababced920b1da5a2b92062af3b21426375b2c0d464ec51e76d19eb24c36ec9452c54eae5cd535ee7725395920ae54c58ceeeac913164b54192a33794d4a696224609928b4fd56ad968ad3542dd0a28daab90b62e4dea5836a1d3b1360c73b2ddcd4e16c0c775a6d2d6e1a236a2c45a7ea312d25a1bb2a729555b244b52a5fd5b9e86054156dfc3f91763a5b0dbb27))))))
(br 134
(br 145
(br 151
(br 147
(k 6 10 0x1834945997a9d6c304bdb89838eabca4aa655f46adadca5856a3ac13251628a5871ac9316b9a971d9faaca981ab49aeac33f66cbe6359b54eb60c91e6a67f2a6872a6cdab65f1ab10f8fa9a9f2ebb)
(k 8 13 0x2aec12968ead435e972d18264c5425aa2b65764b44a94aab648bd324a2a838d31a27d5731aa7648c16bcb6daa907d35ea64f8c11dcd9318d91dc6326635e7e9935933ad899133469324b6e3534fd762aa496e6554d7468d19ecfd562f5532aea2c54c6949a5ae64745a4d635d5777c5cfeda1ba25b33a49dc1c52d399550dd96d26669f04ea5a9f18d5bb89ec999731576beae7eab0a7286d2469572e7ab9f83b1ec64a1ea6bbcbadca58ab68811ba335d2c9faad6e2dc6bd6cabad2aa9338eaad8255c2ac839fb5c1838d8ad6c56eae524a1182d9998b6b065b4f0c13450a3054216153f8ea70cdd1667492675b6ce5d7735))
(br 158
(br 181
(k 7 12 0x969b2bb142c90a18b84e952a1649a25c496a7ea127ed16cadc5383652d53a2e7f5587f35ca75e8d76181b3174fcc6792923265a2749f9e5b27b13a2631796a7e6b5bd7c31aa9969a20d729d1a4aaec4768aaa93a6aaddb214e8b2660a29467eb7b993fa7aec6b84767e9927d6e6b14935aaa28b3f8ea34246921c46ca14f218cb74aaad7b51)
(k 8 12 0x244509554ab0c24495a8aecaa95552d6e245315db5468e965c515ad9312b771938ada3a989948e9e43caac48841a46aa6463a8da8af4989425492d3474b0f28ad6ebe25b31176a1296371438993b246898d1aebd1455eb25520f2bb145b9b442b6bb93aa2bd8a8a4aec9f8a727fab5d89fc9e97a315f3249aa8e2c1771793927b8d6db3612c21a35b4b457ae2324a2b65422bda3335b8b0d6c64ae32d2c28e85e9865bc5eb625b5363e9733af82b795b0b644cd77159a8bb17a578d923bab55d7ca2a5a2bc4195ebb25a8bd18c92bc2451ec30833258677c7d2c2f4c4b269228ac4b24488ab1ee66b72e24ab0ca48855e83776143e1db2bb8bd6e4f7f))
(br 165
(br 53
(k 8 12 0x8335c998b6aa3499fddd271ae5251d93d846b857d865da3e4e35ed657d3f27ed7176286e28ec9ec23042ad0620d778d0bd93dc43193e8f03455a6498d6e08b41b64c95d97c4b5354fb5eafa327e5b5ae2dec1cfcc5935c7b4ed7292b6ddeea54496a8b6db58bb2eab7e8c96db6af4f0c1182d91556cb1f771b294983579a857dc7bcb5c292c19a971b6d5e5a55d8f292abb1e16f574fcd455702a4945365496bdee661172d4742ea85948c12e2c1aee8b6117a8e8c32f46193555b055a15628a83d198c235828b5dd264f7f)
(br 67
(k 8 12 0x156a7b5c988a7d7e5b871492e35b6083764c9cd19ae262d95170e35e662f4c5aac3badc15f8763f46bb93d844a416ca733bd8ab0ba96d573357cbdaddae29e516db2dc3856af46085164945b0838b04a2b24608eef63048545aac14c3b23a6496ef6b71b26486c95fa3318ad45aee4f7f352b68bb27d7bad8ab324bdadc6096eafccc5b971afcb42f35f5677606493d565dd271f27bf89f15e8b2fe18264cb5164faac4d65a0afa29b28328a478bec993aef4757)
(k 8 13 0x5bd3f35cb682da839faad6e25b6d6bd3cb4af61062faae7e15341adf0e324a7ab7330c12a2b7a7cfeee52498a938b3475b9385eeeeafccd2d2da2dd51a4cfdaf7517b4cd3f18d9fe1d6e57cafccca8cfdae1065b9566498f61c3f9175b5de34a4a63714764f612da4ccb8c9eb632456d295dc9caf8bb5566b330c19a85dd264eb6cb747570b79a8abcd4c1db65a0a994a5b5f15bbb8c1abcd666253610d99ad6c325565b84198c8b5dd264f7f03ba4ebd57861ec25e6ff532a2a7ac33f5b8a9e0555132a7cfc3fa9f610ee5dea77f618992f42a52e28b612b77f93b0d160a96ba4ec308d6b93f5ba4ebd0b7bf85193b25564b4418833fb5c54cfe31b3f54d06b72ae52545b088bad86c98c3390a8bbfc9d7695)))
(br 172
(k 8 13 0x177352a23566b1506a956bb9ac9c292526aea7af464c98eae9ec955857e92bd2bec922e293ab09fab9ccd655aded61937145cbd0e65b9af4f0b696b315271a42a6b575dcb4a4b16a88bd8d5457474916e6b8b7525574fab85ed356cd945d9aa6bc56c208d5bd24b6e2c2d6da2acbda8d3ed73f0d919357b88d955d1550957454abcb6824b449d4f55d5624eab61b645d8b7afb566a244a115b55855a2f5b1af5f61b64968adaee4ebd32e3265de5d7b5b92daf89156d6193b268a317815446499753cb6eed76bdd5cc68366ee4d6afa31b3ab5d8b5c5af7612da28b9db099322f165442f56a236aeb7a7dae7e951564d54526b096884eabc9a9352a51a4f92725b4f15b5755b6576284a89754965b3125a2ee4f455e83645dd5e5b4915784a5b4105b24f575d92555d5fbd82ed16ba8c4dfccf27add159287)
(k 8 12 0x5c4c1abadcabc9c325820c12a712b6aec35d836b9681563764dec625922e749a9aec608a164d6e4f4511630d562b460b5eb626454612d913219d42c15dcd432527a99550c910aaaeed06b78b8b72342453e151cbc5d6f4935860a9c0ee9160992b717b93a2ec33d93514f64aa463e8a19327192b7a4c5d5617abd89f5eefe4551a29f89a9adcb09450a12c90ac1a4c9c66d61217022d68a8ed4421c54ec2c0dfc6bd15b21429960cd577332ae93831abd4e26b616b95508f6bd5f2e18d93a3c5e9565851ad7b98a7933bbd848bc58aab054908ea36ab5128aaa86b9a545d4d86f608da7d446bd26d73f)))))
(br 153
(br 165
(br 147
(k 7 11 0x2dc948afdd6622ed2ab517f5db2417aab2f823864c452f33aaee6151a6aac64a529ad26fe2e20a2c9a4e6c88afec33be3c3598616123b75d3dcd5b028d6f3217a6bbadfd565fcad8d62037518252577a756cbe06b68abd7506b43b06feab1d888911bad743074e5deeabfd24bf8af5d48099255b074e193111562b55f7fafd84c77b0a8e7e9a57551988c9a49711baaf29b615274753)
(k 8 11 0x2feab51c53eca2ca7d29f3188aaeb714f3597f3baaf8f2c2ab93dbfd4c6e956304689838f16a9f948c127c6cad4dd8e9572e65ceae654c0dceff55157c79574fd3e5b350abbf8474b77f3b8b730c3cad6ee23b775fea62d4dd02752add35dfcd392dbfb5c62c96ac39fbfd1c0795eb74b58e82d57a7994ddd3f510b7bb89ba3825cc77f16e53cd77751e5206e97f476f30a1acab06a63aadfc13abd0a8d56fed955b5c16f11a7ddcb2901546e698d1e3b7b))
(br 151
(k 8 13 0x515250c95da522ed7a17ad755cb4b599b3069e62d814a6ae20c92dcc9faac1834fdb901abd559254c64a0cabaac5e9574f085abdce5a13e7b0c6adad62e27727f369b043a6f3626cca9eeb60eebd25a5ea7ed6330dd688cddcd6b56ca79ed923185f55d7312d35ee61767b12d929ba6babe2c3dd6e7eabcbadc15360cb50e2aab53753213f2d58395ad8b50c1cacb576282d1202a0b04ab93f9b0d93072b5b55cd4cb95b3b85ee6ea656c55d53c5ab769149c7dcdbb27)
(br 158
(k 7 11 0x11522ad116e2beb7b597616ea8dcc516ff5f2a2bb041aa5aeab5e84dadc8baa7511a35e9015fed75f6ccb43647928a8eda45fe2f2d5588eb644dcb6e61114a91152cb55214d28d3a2af173ce2d5b9385e8b7ab98c0ca95406e6bfc5c80b473f065c889b2ac4eade0216f8f25a55c5eff6b22e24531ba9532223568755c5d3a0ab5e9b3179fd6ebec9)
(k 8 12 0x3548eb642b4b55d850d24a4cc5aa176b708355d7d7b2d12d5a88eadc4dabd9e5cc5baad7add28a9889b68c275af7312e45d57975b84d9493c9259fda45093755bd8a2dcc06f493cda64e04b9df2f8f45d5328aa98a73ddec6e8dd988ddb9dacbf83bbd94520e2e9faaebec92f64e488d1736302a2e249cdbeb629aa2d6cfe3034d2c3458098f56c80dee9e2f2bd17b1d1422dc610ff515ec5c3029b2ae7faf840537492f4a15bb26aa2e6aadec2c2ade5e8b5f292ad95baf8809616054345b9c9c2ad7a2f56b1d6e8a4aaca4e54555975b94f556be53e6b8108bd7c9aaecafa92406aa9bcd997b5d165a95))))
(br 147
(br 165
(br 85
(br 179
(k 8 12 0x64880a9329609e45157a32421b04763243fb044e872be4c8b556a9a327952ea324baa224fc9e6c5959bd7efc5252aa6ddfae370dd5e93f23c91648aba9a650c96e9115353b4517627436ab58335438ad1a22b5833512d58602b53c85aaf4a2b252a5104890ebb6c9710ec6e89f8f0d98e95b5f29a0f28394ec4595b3bf5e82b4e280901ad80da4157e52ad1da1d828513a5854d5fc5352a1069156aedb213abb68841ca4952a296dd46ca5b65176595bf8ed157a26a55eda514a8af335bf9c4469365089aca45eeeb6556d24a29756c66a6fdb142c05826b)
(k 8 13 0x8711c324c143dfc23887bfa144c44f6ca5a9446b2f8405a26731a446e28f0c9889499792f1a361288b8ac6bd304d65fb98afc0436856b04c94396e32456b04be1928710e4d51e51135609ac4f491a2535295e9933dbfe3c224ad5d8d622371292d3d944a880e7c42e9c9f5b47894cc417701ba96520359b08675974f73161a488b5dd6cbe2baa52be4455957f42536f25655fadd142bf7960ada2b2bb57eb735bfdec3392f15f8b3584b54a5b5615acbc5ad342a57a35dd42938397d6c2638f9aac21921446b5dadc1acda488515a99cd78de5f732f849c7480d6d1f3f))
(br 100
(br 40
(k 7 12 0x1dc4ea1c09a771fd2a5b07f4aa0c5a8560f2318b52dd9c4c5613c9debe419614be929b29a1fc830ee8ea2c2d4ee9b4ab0c516f2b2949c192d12c6e11196a54a4b5498ad4f21c45ae445ad751e1ba4ad352f9fa8ca4a8a29a17623454e96a2ce9b137496a9090c3508c12457b4512fa4cb52abb)
(k 8 12 0x5e96a790c66a85ea74d517f88a9576871525a9aaa2a8c17ea60d7966a6a316da9aeee630c2f259a9a8c4198664d9b5192c536da21e02bbb388330c1a6cea316e2d4515061d52aa95196c21cc612d4a97c478bd5190f73a98951535ea1ecebbde8dc6182fd4c585792f357a9a3d3f5182768a5aadc16a272dcb22be295068754a8d3616a790961d40be5741af6a6a3041a92bda29aa875d88720c3194543a6ca6b0ca68419d4bd3c85e6a76709b2a6a68f43aec4f445e6c9608897c7e41a2f0604b478bf57a9a8c0630c2f2c1a3ea61fa8cb385f1fc61a3c0bf573a97aa311e87a981148897d06951068731aec6fa3))
(k 8 12 0x2f40d9c1c45515db548096e2942a783b997b45136d95db0430db21b236692ad6a880d945da036d0bb9488530e034960a845b8202d54de8c419368506ca6cbe10a56b4506b717a6a82f931b0a6db2bb3c8832ec1557642b6428b052a0be9912a17c5dcc506bd1475457198b5546b504d9e480a8daa1b283041a2efe10b870b3a347d1c358a89e4a29af4a3650f1d0874188b13f27f534197c2b8968fa381f5b38b28a12db2878ea8d7a4445ab456e0b71ba0c42a2c9b091614953025dd1f45579ad86dd)))
(br 173
(k 8 11 0x27e24b3fc4aac9c9b251d599e84ece4b08bd68cf712525815646acf4a27913622f3d5d99b55d7301836511419d46cab4584da24692d528852ce5450ca6a94b3dc4a1c4387921d362928b17a6c8bd3667a7911145a1c062f4d922a514aa6a826dab39b3a1c9ca8a2050113a2adb2a1ac8d2aeb39b3a5427ea928a9d50853a2ca292c3fb3eab5e88f1e41e6c33f6ccf7124e4a4d1453672a2a543653a494f22f5494ad644e8bd33e95459a21ab694e4f24e67f3d28d7c5e96a2f54e1aabd5784e8774dc04afce56e272b71455b94562556c91524291655af42d25b1a3afce56e5e82ea79afce54564d9d0e36551135517125150a203351562038123d0f45acdcc9a93f2c349a289c9e6ea4e45b986648512f7899c9ecbd94536486abb3d7d2a364a4a8e54c6ccff136909fa02b73bdce5edd)
(br 169
(br 110
(k 7 9 0x23c0be47b3ee7590de05b6483b94e8312d3ca7f755ea8f168b1452548ea02a3d66e6080a8daab505396e0234506b70a79683c906a35bb27160b6cf02dd9d6e870c9a2a8c324f252a546a880b456e1468764cbf369b)
(br 150
(k 8 13 0xc1021db65e0f21dd4b9f51b2414ea35a8ad40582273670b7296e32f0f2d18419e41dc5bc4a950e2ce794fca2a364828d420eaa35ab544aa5ec10b53c81bee6a3d18c1a8c51b3c2d855354a551a1f1259c2d8b9ab5474928b27369b2ce4bf1613980e0cb3eac4c5938b419591925a9b3670d99785a946725b14997939b3e2f0e0be5b05f4add455e9367101b4a8e32e41a4cbcb888316e9b9785f23c9b06717d364796c649b2834a84db250fab0baacec9438870c9a4a03672029febf0604ae271a92ebd7bbbb98d92f4808da21cbd6c868c4a98389b6d1ca8d25aa8d029cb637b55464aad417b2551ee65d4c1cbc1bd7a21f0747b68b8cbd754e6ce2551706f2faf4294da5e8d5255b225eba964a713647dcc80d9cb687a4b2736bb)
(k 7 10 0x4e41b2bbb3a1c0b6b710e526e39b4d8bd1b229d7a875dcbc0de29c7741e2d1630e2e6ad3790127ea941e2ca28ada4e6d3623ca10594d9bc4ff1e4bd45b9a0c0a349c39739fa125b5da8c2c29fe2d16346c1a8c9c939cdd9d375f)))
(k 8 13 0x29c19b41a8f168b14e5093f1af1f8f78b2939b41aecb08a39f94d9788ee2e7aab17f2ff4913d51e2d165fd575f0a35a9861bca4d7c324bd51e2d16272bd0a557e725d4b9d9e7e9515e4fd922f6b3ce41bcfd7aa31572534db3894e2e7f2f55b745e99245c9c88b45e9397151565359c851dd43250f57a4d9c29359cb949293594f6fe16b592142e74960cd42d4ce439755493d524ff8db3eac9f8a8ce5ba6093f525938b558a8a939b06ca1c9c9594d6939b5590c5667baf1122b29ad254221cab4a89c9e98732eab3fa2cb6acea39595fc1b6e2acd9e9317041d9eb2b99492cf5955cfd772d))))
(br 159
(br 165
(k 8 13 0xda2dd22d126a4d4d64b96ec10bb11abd6b85d42f9aeee935bb646c9864e5515eb746c96e0cad92f6da292a5596bec90a3dceda5cc5eae63bd9c546e747068a0cdda8adcf216ebd05bcc5016cb254630460abcbd4aad4595514d460a5c52aee3045955f4d506d9b3adc2b5b214b515eb5d56142c32cabd6e85498b347611bb676ca8c5449656d822ddb2795aca4a38d7203833a86bcbd562d4d9051ef2d960a3450982b75e8c6d9c51cd7b68a31aad92d7162fac6e96cf3916d6b820db331606cf75af8a3db54f31b67055b5e9e65581b3dd4b9cbe6b2d)
(br 173
(k 6 10 0x15fbac5d3d2d2a483babc2dadeae4d46ca6c7705bad45adb57a83d785daf4abc56e60b54da6a2d56f552da9ad049a8c96b8d724c8ad9c498d92ecf7975b93d572f055add41978afb24a0cbe4a95)
(k 8 12 0x19e5badb2d19245eb37b0a7a54a3bd896b0e25b3dafa349e828d93579298757e5aa9c5a2c3652dd786492d5ba8ee6254a3bd81875bcbeaab504beab1d6cb245192a2de5edd3060c15aa553d8babf2dc5a6c9e9462aa96af4d707f174198f504505522aad92f56ec929e4f5975bcb70e12faaad48e9422dd7ac91810abc050663c19315ecb6e6bb17596837a132d5196b0832ac5622cab23e2e5e1ec1832db58c956496cf7168b1ae53aaebe25cd71828d18271132a686ccb5bb55aeca09bb7b9a92906edd5462ecab97c9428d0225ed09b46ba0d5f0c1369b24096b8b5590917b7322e6baad7668d0153c101d1dd54668daf2ae5f6db5cb55363)))
(br 151
(br 150
(k 8 14 0x51c6ea8f670bdb58855d820b163fa1cd755d3c53d562ecc929eab064a0d1620d76305562dc685eaadba1569f1568b28e6f46db4406ce53895033b9a1c808a760aad77350c49456e106a702357b47b6e2d163040b6604c4adb016485b60a1f3783192c98518b79b28acb944609ba635bdc536136c924abd1424293621cbd5cc406ce10e5ed3f57872d84397ac941945cbadc17b57b99894197329e2d5b86720cb9dbd3626cdf6d0b7ca826d8287cdcd57753155608d71b26a98115752d258355b98c1d5e9e2aea3947c5d4c5baba4051a3547735c2e60d47388b70b7b8e4409e928dc595d187bcb068da7a7c5e9825e4b7a1eae27c5fa38c16be8edb4b)
(k 7 11 0xab88d544cdbc6ca9251e234b1ba050b068256d413474b64c46daa91975559226dba2ac67cc1376aaa0c46b61ba49b4668c5ed6e229fa5adc1835b0c6db6b74b2acdd88cd45ccd94d8c1303871579cd6d6e2c613e53b64a1add34555b29b04db0736c38c10bd367024f6af75ad87926c30ed94dd4ed2b7649671565cc156553072b57adcd68315))
(k 8 13 0x5053917655947292da2aebe2aca9216a32d028ed60dec3db5772d46892ce4b58b3a0d772d54d1c1933d98a2b5b0abb24dd4f6622b2c95062a31654841add7618bafd2536c917b5b89b4392add9c854a0ccf3049cb2651adc5184ab0f168b01925b5aa8a9516a59cb8b037564a8f361392dd9c4f6bf8b0b725f5651daf0e5d4254b6175b6b25476700bd925bd584ab0d178b0a9305162dac951daf3e9b106546de157bfa0ca4895b6dd421c21d365246d5ba54b607f9355d0767cd85b6acb3b2eb729259d6b51c3aee5b53))))))
(br 128
(br 139
(br 110
(k 7 11 0x8f0ef55162ab5ab44999311521b33f276bf330956c97ba2c9d56c91529c8a92d49d9454d85aced56b9ac64ecf27e2ae4e2637b0b593a729ba9811c9e96a2d9de7f31292a2839a867b27ad86cd64646bf3d16a6cb442735f9eb5666b709ea6ea64444d8556fe975cef6b704ed6c3c93a9b5093d6cd7e662a6b12c6ab0b198dec2c68a0f2d99ed6e4ec3)
(k 8 14 0x157277511263556d508d51ab6d9da6c4fd364c56527e998998f741d6cf7573e8a9a4e3ab70c192894d153f4ceae06d1ef8bb6c96768d1765b93d49d727289b2e41ee9eccd36b76a82c7619389512a56adda2444a15cc5454b9556273252ce92a541769dd9daaa3126285aaf75ad049faa6ad8ee2b745889834852709eda64e2b6438b9d849d519e8873233dafb663a1b33d4945b9364a95f098aed3a6cd467b331764a8b3d0546928364f22eebf5b1695dcee7b2713d5086d4ce765443056ea1aac85aa0c5d664a0b54695a79546433b17590927a4ccc93927998647172530f27546773d292bda4a5644e93b47c942e77f55e773d93d04ad8535b359999599281ae7999e467b5f27611aa34f54a13b46c9455d495bccd1d4ad562ac9))
(br 138
(br 150
(k 8 15 0x324326ea21cabb3d2434ec9c58c5e9ebf3d2ae6c86caaece3642156e93b254655c9cb667b3f06ba0c41a9d92b58d72dc5350637b25760a526a8b4fd76d91673f84aa9d6e93b24938d945b05572f2ae53ca3ba9ee3dd399e85cecebad264e142a516a5d85b5bb044d8595d93db88a8e2e9ac997d4c0e75553c25d8227cafd3d92b706bae69f354a84195755157974d65e2ac2ed4a1aea5649735f9eccc11ec99395719327979ee3dc7bace3243265e7bc9464c445b8d02bf1b89b39bc61e5e7ba6c53852a1f0e469ef5f088a3413d1a85c7d46aa4d49cd7cc3aa32f172f7a78222a56caec25d4a25cb3aecab27d1a67ae42ec1d6d2adb685da74afaa34f27d725c459c8ea78399ff3b692d3272aeb898d53ed36d16955ebf5152b267b3b)
(br 100
(k 8 11 0x494adc8462eb255c566ab8bb6957046e84f35d1873c89b2c67f4ecf6be2bab69e446d46433b176ad96330e6f9d860b133b0a79dad6aa54c9da3a5ad5536554556a6ada1c556a655eb74d155b689d5d483adaad6e21456d87438b3c755b55c453ba8cbc29ad9aaaee5554e2544ad65216b98b2844eb5c2b349cbd04173575252b555b86069f4d5542171e554f25349d924ad9dcb187760a7e8d4ad64bb9593829d50879296aa4fdaf3dafccc978b509d5594e47b38baccc56aa25584ea1c279e70f3b479490c793c8ec8cf54233a9d2768f2ce5d6b3492c659e773da09672f256ece8706908dada3ca1ac93b1575bb3a549d93b13f4e916a1d383bcec4e9b2a1c8cf6bf27)
(k 7 13 0x4853b14e23b815b88e982b790ccc8e89db129c9f6da1562e87f895cd8215356cb655addb32f0c3093cf54a1226b56aedb20914e8a29c52abb14a1ad5ab7688d10914ac442be939b5a26bced7213504aa667aa512752916ad5d89549d86d913d27b27618adcd44beb699a6d6ed515f5ee661b49d1aa4e9866a93ae5420b9b1c9c6a9b218d56b54f24ad64b395a24f73142ad6a8ad6ccbd6b41)))
(br 142
(br 153
(k 8 13 0xc124f7301dcba98f2eb7055dceea2df1ed14d9312e755a5ad4303615a8b561b74304b992f92931a58256ea92de531afa75926ec4413ad7bd93e04bd567904d9e557a753a8e48455cbcba8ab9784da6643972ea518bb2ae43a75bd556a4bd4b57c6b95635e8a5695f52cf4a893f544529ae4fd5775afcc4305362dd5f5ad55922aa32f55979559eadca58a59eb0ca2885a6835a14a355b25bad92a24fd4baf855a14d90b1cbf120ba9bafb24ba947a5894a34ab97b0425f514d42ac57ea69b60e5d4e5fc97edc3169b2ad83975ba8eb528e12b5f64b76aa2bf5332ea8e2c21f56c5aac97b2ea8953cdaecc4d2e9f2d)
(k 8 13 0xd93241b3475ad2c448d766d87a78832ec4dae26e96b6d33735aa9790439fcb76ac5b9824f55d9c59ea259e6a106bb2ad6f55b18c1aa35551ca2a9e304d1d54d3d3d4ad7a5cb44b4e24b43176797d55350d99ed7d1a57c7b16a64aec579b2365922d4d96e80c295a6d9cc5cbe5aab5b897b641b3754ddec5d5b2bb2be5355f6cb2459464b6536dd16b908d75d45d6daafe2eaa98cb6a6304c9374a496a26551536aa8d1751554c6eb874b9315568e324ab192a56ba6c68eaa156d759c6ccc6eb35a5cfca4949b38ab3e89e9f6be9688b27a2b37959e92ab6e85950e67a5a51549afb24b0b76a65fc1de8b61292304b5b0e2c4d46ed16fe5967a1bfb2857e3461e1ebf45b0d9e9727))
(br 144
(k 8 12 0x6099f3554c9a935ad855cd926b73adb06db2f16e356a26566a3651a28ed517b56d5f35aeccc0836d9d86098bb6cecfaaa93362c49f168556849e673b16153e7e28666546774d09def4fa4ed275ccf4a68c112ea3b6666534adcfc5087d6c81f6e74dbdccd6e0a39f5b333a8d55aac904c5332730db25f55d24e9f93f3bdb41b6db4f2bab6d55822778b4cc9dd444ee7b271272a35519f35be93b057a3cfa9ac9ebab56ad2c1f5316493f32f335b892d4d2f29e25cc95493f15747b0498957c5b264b3bb68cf36455e765cb066a2dab5a6c18d92bb52c325365d955a5cbca9a52156c929eb7c48aba8979183559accc559b21f5512cf6d64836db5822976d54415b6d62553579880c94da9f0e2c6af6d92ced6a30dcb2d)
(k 8 12 0xaf84eda498d164ec915657c5b51a6d27642aa5ae27616dc8ced1ab110e9d9572f60855887a9db40a3a3e2ea7272a6a385da6c954f6bf3316d317279795f11e57daf6d9eced932d13a9c9252bf3d08533a29ecec1282af898aee969da2c9d92d5099b0c15367938bd847a36932760d2d5611aa98a7a354a55cec99b0e5ae51352a62aeb6b797852d44b709b588a3a6d933b969352be1ab5d5bcc452e6a4c452e624c67b5f25e9ed45932d998c32beadce452d86d909d5b8ab1e5860f26aa75924d49126a9d58d7457c6498775a5cb64edd)))))
(br 146
(br 145
(br 138
(k 8 12 0x1391933b15664835f473b2ae9da5b393c85e9dcaaae52b59156f733eb098f0c9b8d24b8ced233d1aa14e6bcf46baf4c96052227ad5b09795845d8479aebbbf8abaad649dbdd8212f6ad842d67ea283bd6676c1b6a3464885ac9ee12fab9dc93149aa93d6ba142962e0fa6ba56f65bad933064cccd6245afab149d5aae06d6b90c6b96eb7170fa6b82da44b527a97ccf173f0b96b81e57ad7ac9ef7b55871192813047b889102951a9a366d7b35d54488bd68868922bd418c1122bd46b5d76b7)
(br 132
(k 6 11 0xc925a46b041fc2349b8d5e582ad15a276c930dba1774f1d455e735f4edaa13b64ab44ed92dd43848aaead0ea4e5454b6be29d579db552b5928a5b86d9a93b23454b254a06d9a96e851829356ac4f7)
(br 139
(k 8 14 0xf75acfc35d632d189558a497acbcfc5e58251702607572d5d92d2b74535603497a8f35f56bb5ef460a545b0c9689ea3d7aabc5ce4ff5f165afaae2df6d1ba317690b4d66cb7f58dee763042f6be2f7162ef0613e5d9ae8fbaac45d857ed2bdc5cf67e4fc4c5775305956b31acb1a2f5636d09eead561ae4f51fab5dd7e5a4e45aabf3f27698d5deea904e6ff574fd263dc2938b9ceaca2dec2fef7bdd5c6b9ab9e9ef3f5589fa14515c72393f6baf4a2aa62c4f79fe5c06ba1c6b5ece52daf8a29acc1b36bdd56af7f5dab6b7)
(k 7 10 0x15f13f57e922fe29e735f08d58cfd177b0bdae93faf9331273f5b8f710c8b27a2f69f332ba29cd7af8d79a95f4bcf75bcff562b33907bab2116bebda2ccc2be8d5895f7bcfef6ab1822de7e4fc85a48b71ee4723c11d6e46dcd5e0c1b499c5bc5ee675946d7c25eaccceaa988bdccd3f6badd7abb))))
(br 110
(br 139
(k 7 11 0x2077956d56c91221c455a4552bd0bd5496e4b4a9ce586792be9d93b2766bbc848af426d5b61d7cadc9d1f3d061a4c346773940c818ad9dd875f4d855a7c4593611556c91456484ff236948b3d521375356d6e56cada6cadadc5cd5fadb0cbc8bdad865316bcda676ab93ac427e1af029124e54ac556f7)
(k 8 11 0x49d034cc29f3f5e6c63dc72cfd0399903cdaac9f93624eab7295f1532ad7b279ce2c26d621eeabb18ab1f472de4a2a735393861abc64c0c5884696f737baf6677b25e262c916f7b179b1a8f35122a38b14f5935f998c319e61a445c98b58d1c4c42ae667d589532767797b264e26c64cec324ab99adc62e8e2e6bcb26761178bb1c9e5b110a964b020faa92dee262c32435d84b7b47175f9e9ee33cbab242a4a364dec9e93d3dd722af7951cbc8d14ed64bc8a947cf5935f9d864987470a3c5a2c1a26bc589f9a6f2ab04de1cc59fd475302acd78b5e57223c794f447a8d933b0f20c2c93467a7bd6e4f09))
(br 100
(br 175
(br 158
(k 7 10 0x88c24999ac22e8fa993f23b3355eac3e9912af154767e4b4cf8bbabce42eeaf3fa9e2c5162227f494251145d1e45daf5b13aa289d18423ce2a90b21f4a5389e65a1ac49c9719193dc53a5057196a3cd78a83591e951a2ad0a9478ab3ea96133b)
(br 172
(k 7 11 0x1177956c09d21d379b1af7b8188958c25ad738dc429ed7388ad438969fc46d3d2ac18accc9683ba9cbb4e92d5695d05697b5d08f44cb4e37150456831ab4f211b2d2f52ac18acec157bfaecabb18a4c9eb717)
(k 8 13 0x4ec60cfc2f54160964183799d95b8b89dc251154a3c3fa764cede3369db0511969530592eea79b2ff7b56e2f5509ba995b9f81828781a229b29eab9992d2f43f8a524537159db5c99899a2f55a99534cf5628a9c97923d77530bca3ea72731e81aa65d95733cd899aac54d1f730a2c0e2f7fbd8974fc770ab8ab5c9f847de64f7315a4b62b7f9d92711e2adaf3f2076117ba288f93c4706a311d9f8b2c76664ec8ecfc08760a96233329e62e7e9dc0eba40d1d9c881cfc1f6ba56cee1240c54c989ed1d99a4e30c9cd4e2e2344a9732d0d75482de9c99d3e5b119da9447a3ab51094293f136d781ab6ea15351f167d29288a3c40cc5cb55a52435f17038ecfc26e06ad9861493172d61a2c28a872385bad4b69ba9c5f06b1)))
(br 147
(k 8 15 0x88c5445692536235322e27a613062a2b45662b7347cec288b1338c114658a762e48497a42485075b2429dcf414b1197877445637909f96d6e2cb115393f27a7921c9fac5578b3e8c5dcccb979b98a2dcd761bc5d921ceaf373bd975088e44de2dac4506e63e95b21c5d4c4449cc86a615abdacd6c5a86f13390d6c5d8426429ee1cb628cde16abd55e2eba1366f117c5aad5a2d5332ea2139b635629ede43ea7aac8bd206eb9d0bb28ea6a488bb06b12c3212e33daee2ee73b47da4283173173f5585acfcbfc5d76117c5aacfa65d7323d312e6cda62bb2221377358810e5b4aaec88a8eea97e2ea62b29e8ae8b5acdcf5e8f27aac8b2978958ade45cc822e6a5388aedccbf95db9a3ef37505a94773aeaae16cabaacfa156a32e2a0cf4156955d861ea66f2ad477547e2e772d)
(br 91
(k 8 13 0x16356cba961a0dec61cd1103bd99b5eede121a0a737bc3d542821070f032390341e5d36059bf96caba0d77532a6908ab2ab5b08f538a8a6dcc65d0ec5d4c10773145c4d8d125cd635aaae072f1735d865e5a692e2a29528522e8eaf55605b96a6c4b462506bdc38632f6e6bba9816317c1dcc3e8a34bf16ab819150b1486aaa0c5eb73f13655a2247497c44d60ab97e5ef266c276f69faadae454a985590abda7c44cd9765e51155e5e5a2df7b0b7ae64210355e5e5e25a9b145cba16b3150b5818ab5ec76ab33)
(br 84
(k 8 12 0x48427f534dac3752ea90c0d11056c842770356dd5377b09b20b2e5d41f6072f0a5b08bd388484fa38b5ef7338893f13a9faeb3b0b120af22c2bd3889ed8451a069b5689da7216ab14867f8b2b64da0cfb6d13f273594871626c712f2adbadee2f69109388a9d66624f4ac96f8493dd49045955b3190852a627d0b14f54a5e9c6221627142458c5c9f98b136b58bd4c29e5e62e7f030fa27b113889e93658c5c822f3a311756a6c2d52ab1baceedb2d)
(br 77
(k 8 11 0x51d179fe2ee6175b7c5f372d25f5b141cd9a760d5329aa9e2e5e0b14bd6a51e2d5b9fc0c8aa8e2df2d0b4dcf0656e433f8b881e1cc11218bcfcb4a42989732d2424ba8e4862e550d73571755ae64542d6b29ea4317c38af160e32d454b512d45d4a28c98c855a3162c6aa98c5d6a4105ccb451c5d4a22b3d28c27cf32156868c5d6a2bbacec9093135e069f86b22ad708adfd618ba8d5908d2b71622f8b35c83219d9451af034fc525034b975bc843d4c632e243e6ca4a22ab6bccc22b8b5e70e5d4bc8ac9e62b8b8b8aea949d22adeab5af3bb4890ccc4ce2b49175a9c441bd5a1e54625ca9b36d799c0c9fa1288b064554dac8b50b54562eaca34564ea45e06adbaceeab7b)
(k 7 11 0x54c0d28fa9aec445775b3225193e456b654c6b5dcbc28ec616ca381af60b64797b535d9031218baf6b73f28e2f296aaa97ab9152433f3045dcb496915aa95429d872d8a33792e27ca325caa2bc592131b152d45683cc5c1e52a56cb51e03ca56232d16b17aa9048ab862b7175052d146d70ad8bd570e11f8b22b55b98aeeb3b))))))
(br 150
(br 157
(k 8 12 0x2e4588b10cf1755af456b3c5cd1e8489b5a84dad4c393684ae52ed50cf3052e33cc1559730c13d8cf35a5c8baaf4603eb5d7aab2d56215a67ae44855a6bb04206ad60aac305316aad5362e635cda2c6ea2f4d5c5c5c2af5960c545c97a31a5cd36bb31ab96a8731af4f60c451b6d0ad56582235aa182305aa61d9e972ac5c9596096a305569b0a7ae4cf2b2d5a094f16b5960a362a1aec11aec7a06ab00c54f9ea957253c53956f75e89eae4bb6a8bb53ca7d65828d88d7c22ebb478ad67857ef2516e67360828d1f175a88b96a9cb055727)
(k 8 12 0x10918658c5c35488af4c1b18c12bf4fa9a3460860d54d70c13552e3556b1749ea621c4399f891826b92e8ad7e664bc306e73f04bab4d7608c12428ba5c90ad5ab532222df1333c5a6c4089891e6ad4e2e4448889fd7ef25922e6b0d6c113f28f173db5c908476085b62e93b551e2234f6bd4c2b35f6095f88ccd1abb0ad9797325f8b9f9271274fef2aab3c97b5c938c4c453f2bf176baf493893ab56249e5ec1b1835e9f112dc5c4c11af11d5d7e66ab))
(k 8 13 0x207212064a91749d866bc542ae53f1aad4bc53e7693cf62ad10d65284785964e8f8bcec4862e9312f4ee430356b04618d71b57213baaa6c8f2e582e513b57c909862b583278a82772790c5456d2626d155b46bd8bb2c9e761a36d57e07174786abde6226a3056f331822c6b75582dc60a6e078b162bc9835d6a77b9f8b10af9a8af136c1cba9c9a937470c1818ab5e9790f3592c74e5e52f2c4979f45ed672eb799c7416f53908a7048a5582b70c15bc8666097c3d6676304238ab60ade5f150a3a98d5047ac67ed113f55848af5775f4693f27e19d8293093b2d4c9fc0c7b8f7158d1ba9753dcda3dc58b46db3b4d8ab15fbf8f755977632c6bf945b6d6c7b8bbb185ebdcd09975b4da2f56d41c86b73f17617badcfee62433f4e6ca3055b1a20fb3960a6e07535bc5eaab5)))))
(br 152
(br 142
(br 145
(k 7 12 0x15d5ecccbacb4538a764986cb8d727aa71ae4f54fab1df473906b21c43a9d7a116a713ebdaad923dd8654d5f1b25ecbf2e4cc2e57b21a78bd4845ae42322bd3742accb21baa142f491cfaf69692d99a94afb94e3510ad2d643351214b6aa4cd0a3644e67b5f2bf7b21cf61779ca5f5313e60549d19ae9629c54d122d54ec929629c1e57a9925aa5a9a0d7629f214cca4d2c5be964e4f7afded56b7)
(br 153
(k 8 12 0x376237b1ef97091ba8324dd9c96b755ea5ba3103a597757f2e2bea5af4aaa97034b69e2952d0bae450a2452d529cac906bb585ec0e9655b74e35125a19f2d25bb55c8a7d2d2dc892d27eab193036e830e4254cacb454eb50b55cd2c2c6ea162b5ac9512ead9aa851db3753dee63dd47a5b76f63462e65aab186d18acb454e5cad4528559aed9336a5e8d06294b55389d2d44ea4572c919e44436cb4fe22eb13dd560b557b44cf22ec3b8b76be9b0b9bda064859129e57f474b1b2a75a8ab2e6cba7e2f69e83156a70a5d3d9e10ad755ae65a1756cab4e529ea58d765d4faf93f52ccda975fd1a0c2f6aa7285b4b4519ef5f5aa9c4e826e5aad12d18aa29d429cab96494b5ccb5cfca5d3ca9877a596bb994ba7d7ca595e52f164fc55a9ee62c4f7a7dec5a8d914d627be5dbab7)
(k 8 13 0x544b5376f69b1926ecbc4bd56156b7b5cfc484365499cd7d922dd5f6e8c962caf8bba8ce416abba8dae5a4849cb765e159bda6d2d16a7ba7b5f16a365bb2f12f5cd3696dae7f531035b881adda217a9f6b82de06d15a851d519cb44bd6e8c394da385eaef6f5bdb45aaea156a997f0e29281aacbda7d459237448af6a53946c9ba206635a8d90c6b52ae5f350992e3955a8d7979494b46c9066ead4e59c86bb646e81ddbb6f6ce0432ad9b786baad27730b5689930328f2dbaa6c40c992e3955a96f1b230f6f1b1dd8ef77a8e2d739786e8c5e06a2b539672364c92d41b2ab2dec938e441dc835a95a4b4e36d20664a5ab90b56344fb66de2e6d99e9815cea2ddbaade7f4b)))
(br 139
(br 110
(k 8 12 0x2a73956cada675910e7baac1ff1a1635ba2861ac4f75a86acb164ccca98508eeb14f666c3af816b33ae8b59cd64f715db987296b9d16a99aaac6f69b13d5c8a29aa9d9acad90691a2d7a3549db95450d64d841a475b45db472ded921459eaf4ca8a59e8851f4a12668f72b25561458186b24cb9327133d0c996ac59ea90792c6b64f4b14d8515637b056e343225d47d1e7a1366558d6d8627b3955c9c8b9a75627bccc589755ed232c59272d6d572709e93b2dcfaf63d97b5584e6f67b1eeab5ceae2f69ba997b2f65acef730ee36e5fbde2caa89b589ef97998a2aeac90f20ef3d0f6b1baccc0b6779e85b58cfc50bdeb6b7)
(br 150
(k 8 13 0x394d515155af45cc2eea767cd8548a96ae24272d915590a24559c57b51b589b2f454b5527c589b0d5a9aec2edaa5ee445d864aac9ea6691aecfe4cd375f2a727d1a0c564b7b582f5536ba39594f5450bb1565dce747579187b87bd1542bb19b62c41d9d77570a9458abc8c5eaae835d8b5146d54ddaea60c9224be2f4c938889112430864dc68e517a6558aa42420b1aca424d5ae2c484b528d5b7564a6e776d12716f6f5d88509bb3a959207f2dcd76b043a9a46bb266ab5e82749b44aec224a1a9a8dab49276276a31533d6a95f1ef8b0b7c5ccc64666a8cee9a05f99aac99883b3aed3bab89735c2be85c295faab2410ab7648a896e8535d56bd09b51ad49d95f5445089b4baa67a266215075190b56d6b9)
(k 8 10 0x6442eea739042d6ea21235b5bd549c8106bbd1ce6be4cc99aab5ba889cd7cc6d6e4f2304feca5b87d2f6a3215a8a34f4516a6519394cca8d6e7b5f13ba88a3484a890b3d4d83ed445450b3d5bd5592152508a11f7375b1515bd542b775998d99c9274ccd656cb749d5190cf646d516e2ec50ade4609bb6a84555373b5a941077abc8d8627aa12e49d95dabc8c55eb69d8a15bd54226222ac516db9750d7d92e5)))
(br 136
(k 8 13 0x1330153a34e6eb5f99b24a597253853d7c508c952db5524f438dd4b8a95452aea7b2eb730a2ecab538c95cd7e66145a3d2e4f2d0a3d2d722e6760b99d86114ea999cb54256d4b296a32965d454cb418d4e29cb996d7e7b3317627cb94d86c9c429c2eada7196cf5533b24f2f64b5450976167a5a66ab618969422bf5d16599cb4faa907d25aa199adc14e8b2f65ce8abba98a2db54dad8448b3aacfa4b16e55996972764b94649356c8c92b6a5ade725bd5f091679555c85beeb394252d64d9c9c8d957e5b474d67609cdd6ef5d51c4b5929c858ce4bdd1c29eba0ef6f356ea14e7796b25375f0a56ca5a175aea752d6486ad7e72b7998a5c2459eca1e54154c59ef74bcdd752d2121aba354e5b47266adce64edd)
(k 7 11 0x5b676c90b6a66c996ad420ca72dd510a7c4aa33b96af452c5ccedba13b64b5642242728b996b247bb74324f71655ccce2aec954cf5bb5b28e6a9ca2ae96e6c4b5aa5eeeb47395bb4b93858a94484b6d2d936f0b95dd2ebcaa220cc990b54e50adb26ba2deaa5143467f5b954d62ae1fd5749d565bb250e7bb764709))))
(br 110
(br 139
(k 8 12 0xc925abd12d5e95d48d92ab0a196b3c39956a9ab6b7276c39565ad3b59c4fe4681e2cd63650916214591aad9267aa44b59261a6d1e2a626e772d15ba2c8d436d25a9192d4d89bad83597f99dad5b5b8bd56c7b92d3defe16535dfca12ca9ca3f56adccc6ca8a4ccb103fb26d771968508a947eae732355d7c99811f395febeab15733c59470a91cd920b773a3a3c3265aab9d94707ba3d926796728ea161c26b727)
(br 142
(k 8 12 0x5d42677552b650939427f732f933bf9ac5ce7e4fd27b1d9c2f4ceac939514b9d464657e661cb5f177a29cb512b2af89999d59a8a3c57e7e516464cefe26619e7f51b99aef214599d7d51aa8235573fb3dac5cd6593927c28a8ccc7bcfc5a55eb9acb27339264d4b7d46aa364394d95bdc4b48b76cd44b2b1e212d1c2c9ecf4b1a29187f23c49aca6ca12729aeda1551aedeaccfebe0d968e164e2f4e505ec0d561b29f1ef039f89fb66476f0bd48d645e85e8d95bd2e7e0773dd7a91272d991a4ea38b)
(k 8 13 0x2ca2cac3b09a230a5cd7e764fca119222d3f55e2c2accf5c8508ab478ef8f11e18c692554e255476764cec6899e34424586689aef225a55cb2a8d52c9478c90c3d1a2c72877b186b174f7bfe3c5a6c33f508f7596cf4b1169f89db271630cd1a2c5a4d9b0cfd42324c3544d1b3d6e4f0905bac7796498b14a3553b79a88abaf423d4ac917259d929b9d815748d557b5117da8ccc6a951aace4648ab5b8358b9aae2c1b36355ad767a8cb65f11)))
(br 100
(br 147
(k 8 12 0xa1bac8c2e6761773bb48bb91b542ed42e51abaf847e2c1cb8b5585ea85775f91ce42acd1aeebe28291dd6772d12a26d4a72c241567db184fd578b918bd59cc88ab5e8c36c9f6971d282688b1aef564cd2dc58518ef8f45e765053b0e20955df4e76ad9ccf7029d5a733de7647b38bd13ab9c5c4eb54ada765d6469509b9d9415b51d9093b2f48568ab51e59c91b3a45eea4b523d5aec4b6c657e478b11e3b8e99ccf7b395929b67213578bcec5ff22b892111cace46d222cb4969486eb1791d6d4315)
(br 168
(k 8 14 0x2ae765e8bd2145eade47150a528b155ec7446888b54bd4888b1dd3f2b7174288acbece14a2ae8728d3b1512ee523a54e2e97d9c234e5146bd42d54b22464bec71509116e9d8a8a32ad0abd077071468bb1148899a6ca342b542aca342b94d607b2c50a9d091c553a4554a7f0974293a455228d6bae40a7afcb42965b332ab2f27697b56222769f0aa9e6ba35aac5bb545cab69db962e0b152b6429e461ca6bb5835a7e9622c6b5cd56bd8e9f429f2d14f96ccc1bc8596cbc23d792e65a0fea7cb66661e5ed58896704ddce6691dac0cb7399cec516435b1214b6fae51761760cb7fb5cccb9cecd6272716caf62e17fabcec1075b8ba77210aae246b41cbc388add2485488b5a168a90c8e2a48d6f45c4e9152149d1f95f16f2318f99d2cd6bd0afa8a7d99c463a95)
(br 175
(k 8 13 0x176bfd5c4e85da75ab111551fe762b35515b8bb5cf2645a30a6a872359159addc67e26d3917a2e6237922ed72b62156e5cc6b468832e536a14ec54ab959998b4dd6761373b34f3317f9989b9da86e206369f755394fbf94f3dd733ba08575868b2825c8d950aec5c6d7338b86aaed3917253d7a36ebfdadab3307fd3a9e5ac53d52952e5aa42439933a7a54cc96743a9eb98acee232d2922acb0add7a1625650aa116b2ad5b719695b172850d92c959428469642e6d25aeb285d0a84619aebc8ad388852b43890b754e54210aa15bdc41af493cb462b230ad6c86b1362f51e9517a7d488c6c55450b79c8b78aaf5a25242b4959c87d72af6c2276231d)
(k 8 12 0x25410a529f45094ad596c44aba4214248b56462ec8d2b255c48cd63f23746951454451aaedfe5b171912427d8e8142bb96d4e2e4742aeb7159786b91d4571645d4f2238b968bfc5eaaab25a888ab35d558edcc6a87d554d78ed2e662ace514535efead976d50ee3646ccfd571d15b6ba5a6cc5646b72e290859c46b5ede3ed2e3a5c4a292a285521728d8a854a2b756ac445149596a2b219d8454e59dda51d2d65d9ee254432c427cc3aef162ec9fbaa3427eea5ad75c3a6e772d8b82971a378bb316874edab2d47437936d09a21437112a50c465b159792d4751525a242bd8e8a14b62ab71215e8e55755396aa6476d))))
(br 145
(br 138
(br 91
(k 7 12 0xa8d746b085244a23caec1e6c2a1079245a2ab0b4d44a142cb45d8a8dded64cf160216ff17adc9c2f4d52b4bbb08bb62d0b5f2d2bacd54229f6b13f55e2c2fec6e1e2f5b6bd240d78ba96be266ad0d14b93250d7cd63441ac35f56799fab5561328311aaa9aead0913694aa15d856b5c2d9f454d5e584853c8216ff17938a59aa86b6d9)
(k 8 11 0x1322854a28450d851a142a735e6a164952fe2e7619fa864ed926a14f7935d1ad511e133478c77735e6a1b22fe5550a64ad8d922e95b0aae4ed10996a84ab5db211e5fd4223aec50d6e4e15ad506ba952ad93fb0cbca92bfaaa545271ee2ecd77f6a8ad95650c9c35a5a7f61861d7caf891a8a3456e929dcd5aeb91752ed221c6c2245565088735cbaaacaf2841c5b26bd851a344ad9fcab095122b96ba36a21735d8569e4a1adb0cb9850a2eb72f15b33ae28e86367f731435b5dd842f214291d5d7d769d82857717addfe4ebd))
(k 8 15 0xab35c28452dfd76d9085b2a5ae513e54d5f1435b6186ba8ac5cfc516ff335b55129296d7c0a1a2abf7f999ad5b5b8c6cecbfcb44796d25b5fbf89695ed6ada0d76d515f61899aded64cd27ad88f04396e5bafdfd6b24f5b5d93948490939a2d84ad976b706b5b8b0adc7f5dd7c2bf390aa23d877f5dc9d422666b0d1c6afe56ea29f0d14192a47aaa486b62be33a8fadc9efebb46890eacc59ab33ad73f0d790d6c55642556b7512fe396e62437fadc9c62ed65fe4e1a36ba28b15465a5ac47e8c2d8b2937578b9cd7d56bd1212d3495c9211635f17535b3e2eaab236e7515e8a4ae43f8ab93af58609cd2ca8dad06bd0b149d7a4d55535d76ad6c852aaa9108d5e85ea353b450c6d2499d94f33915a132aaaf68a2766a13f5bd548d52b65a31d))
(br 150
(br 80
(k 8 12 0x5ec843550a2e537170bd30c5f6d6b96ac449085da9652dab3388826ed62f5875dd4c2aab92ab95566e7338badc5b95217b6b6a89b8a84dc567e0b94dc542e4bd6ac4676041b5c26e7e37aef5e1aa9bb9d4c589373b8bdb42f49ca8d575c426d765fed733172ab8a0d3eea17341468b94dcee2a2f41cd7a5c9aed50a7b5d7a6acce220a3b5b55471360a556b6577530b95fed7338bd7c55e2e2ac2b5b2bb05ddfeb2abcee2b27)
(k 8 13 0x484854dab413345c5dced4b118ab5c56845d62ad5db64254e6c893b1c485a88b98a84a99f1790945277550a7a793e952d69d8b14a84fced6b5cb5e22bd04eea29f2dcb686ce36a290aee2e296b70e21656d3095227cafa974f3caee221b2bb0a49e6bf154855a4455109f88aa26b2423135f1555d9af5188a14a0a4214b4f9175d9ac42b5e22a95cb547289dc445bc5c9086b5bab5aa1551ad4b1373b56b3c88a425ac88cec9d9115b5516bd5fb5c5cd6d514b99842c445295f8895fa8c5676d75ca5c5d9211271468245d6290aed5a7288311154b5c90ab49391122290addae5889f45c2bf11a7a35276ca557a2422347d4b90aad24ea591799b0c8a825c859dd5d332f62210b113955222253cc2855bb5d72ab))
(k 7 15 0x24f213945d8d12e53629452976fe45c81e9eb62aed7ae75b2e66344fdfc4fd8eb7339a85dd8c45d773b93c546189aa4e95133a4935ad927c8a9ead5d86cab456a448ba95a221d4f26aa7a54484aa4d4d181ab57230dca222bd1ee5dd354f8f78187b8a7ddc931f56f8b1721b3755bd54068aef4e6b1f46887e13f7e935b85ec84cf6717a486ca4e69229468a92ad6cb5e7e4fc1263eefecb6793c7696ab))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x80008800000000000000000000000000, 0x200228402a2220020000000000000000000000) :=
  (br 125
(br 134
(br 153
(br 144
(br 98
(k 7 10 0x1dc9f98c6dcee21e7f9b2ea60a7f6f27f2d1363053fb7852a5cbb1b2294ee9b968bb0f29314a1b27960a6c675301d9e433499a2595491462929b22d5cef4119b9199103d2e0ce19cb4dbcc62dcee9b60842a1ca32929b9f93f2dc26a9429576bd1467796cbc5bd362ee1465342a5c654989fa24a510a4dd514b87e5a4b4a30b2949b24b512932a9411946c9452d14a2dcb64ba4d829f)
(k 8 12 0x27e60e4cb716e8517655e7e750b99f89f60d54324c1b2a5b2525a5d86d1232ca6d32adc94b05260ca42df45c9d5b3750a9a4d51548368ead9649550f2aaa24ad5c8a9c444faa2d913e27cb61654da9c13779b2adcf29360a545b9762e4b48f20ae6d498a796c409e50abb9f8a72dc5967e4945cd74ada9897cfc41a62aed4d52bb968631533f9532224298d36bb0de0e6f20f29f9484aaa4929e6ca9360a94177a7a7db2224bb8fc9f5389ea9c1beaa12e674a85569f5142b65562a45495aa713d5395c246ee54d0a12e6b968a51522a482972a88925ca6ae6569bd8253498a94248aab650a89112c11064dd2524a5cf29f4983ca52a514a22d943c98214e859fcbc5288543852a0c7e2941e54a5749d4d76bd))
(br 151
(k 8 12 0x1295a4d90559370f6c8549b2bd1321e5b2c54b8bd0bed91b2364cf4991dd432569888a4aed0a0a2a95930129c26e226a5253196d09f1151aed520eb4506297f233d2ca5a456ebb9b62ca45cc62ea693236ccfca985bae7493b8b996f49918bd09b9fb66529d0893c8a75245b68a2de93110a98ccee3645cef6a9d24c70f2224454e6458b254db045ce4658426edb471124dd26ee152b716e60a6cee3269b48c19d2e5b9575d8a53045b6ae6d16e609dd3769a98cfa5c4d9931d426936b74492f690a73cb053e2e4928276e6675eaac0973bc044d5294e06793495829b1252d88d21c662e68717d4617733a9c875e809b732fa8c9b3161d6e68736aee7f2d)
(k 8 13 0xc929e651dc6096e9b15a3244987962b0537252aebd824d6e77a8a932318a5286cca69a918b29ab310f2929495ce477b12914d4a56e5c946623152e9f1653aa4a2346a9b57653cad5c86cca44dcb46ac8d8b3fbaa8c182d9c18b72742355162b045ba8c5e9e5260bfddcd6252c13ca4c5d89b584f35396d2ca2aea2f5b25840632eeeb77a48a717a932edb35317ab0977a4cfe462949d2829f079498a541d4c549499182ef89269b265d771f88d21c7949aa6a6bb1493b9494fb144fe4612641b1aa9246a897753a6ed92ef49a9af65b3d)))
(br 159
(br 145
(k 7 11 0x2ec4a87b53e5c90df4559464997711a97ded4e5d97c2e54628d767506b29d72234935e8a728d8a11a87524cc868a3c8930a4cd9952d9242bd5dd4457d1a4d451b16b22ef7590ca45384aa9db2292a329d8a11a97a9c5851a245aa935e862af45ddb3371895d6ee23d25773d)
(br 81
(k 8 11 0x29d53490a50d69529d5311044a55562255ad92c62949d94853caa9328952cb602156ad14f90a55b2b916f29cf653496d8526090d94da63bd84fd1c569aca7b58d9abe932437b5af2604ba7db3294943b89f4684f98c539ed3709229ceb6b4bcb6c617288cbcc88b7a94a20f3652b5272115a51d655c84b8f2a53b88d172b5a5d3f2db9b144e88d448875282fa9417ee72f05f3cb54405128d5492d09d3c95c25a4da1c2d9565fb9cbc1693cd1e5ad528a1c44da1c8f96a34dabb)
(br 73
(k 8 11 0x305251b32916557f1a2ef37210426cb214a766242a7afd9c446629282ef76571a6437b25a1b32d3c92d062b64f329ba86cca4596ab21a6d2c2eeda17711988525b2bd20a3c95a17c715eb149e95251d6536aee5a13ebd0975295ac52caa0aee43731b25d9821b23646ca9e7abd0da52d0e29cf2c50a96c90520a8d1b2458ea7936aee5a928d914e48b14294ae2a452e5c9b19aec3657a29d8a14a3315d767900ec829f62a5e4353)
(k 8 12 0x1013142b50e4d836a1c5e97d56bb27a6c828e4f3cd642028b5dc140d28b5398a3646d5dcf65a203674164a2ec314f35912db4909488c56ccf6522ce82c94b48bd48ca428aa75e8559b5772d39d8c1728727c9ba382355a8f2ea33a6d7614e92d8c5498a28e53b16f69b1722e42f65ad9a39213654e12ed9aba2c68d162948d2226ca9d3621453af44db64539949286d3665a8d43aecc62b4978c9a28c59080f6474db171ea70874297a4b51a245213caece753))))
(br 135
(k 8 11 0x1015a4b4a8eceaccb414763b3ca4506b62b6a9d058a4c5b294c84c1ac64b6a654cad4a8b1d9d465ec344b4d955b6295b126c16cd4e433726254d3108b4989362d064219349d9c519268b94d2c52976628bbab828a9d40a257a2eee625a6d2e6774a4b4a62a5859d766298c77b9c05462f45385b90ca74d83ca14bd5d884a0eb6c5085a2aea16e7716e5da161216e538a55dda65b0108b15ac79cd4e182a74d843a24c15db66a72f)
(br 145
(k 7 12 0x29cbb0a951855ceea30a3abaa75962d444a88d518566a6bd9a8ab97c5d9d55b97b65291265ed6e15a6889f7b1262df3f535d8bd024d6e51d5e82c5a880662a55a526eebda9dd67a2f65227a608f789157318ef770be2eceaadcbc4997b0c52f67b93538a910ea715a995dd4db321242c7905484315265dd5ea69481b2bd1b2bbb1a9f8f1776bd761b2bb1b2bd538bd2dc11f0ebba4d4e7b2d)
(k 8 13 0xa589fb49670c54b9829f6cca45da962ef2913f6bc9882a24ad1aa3d8c2d1d3d52983671726093d538dfb47850c551da42250777a38730319adb24f6d28316962a8f569fb1826ea25a68e28e9ba5a7a7917660c16a72d165bd8506b6506f608588d6d3e93c98a514aa32ca52d3e93c18aad6c398cdd6d065453d0f2cdd6d26c505ea254e06353b053612ebd0f2c149b649885295c2dc763349aeea72129a2acbbb98bb3145dd35462af5392a5220ca6a122df5360884a0eb6c503d5e94a51ca46096f56e9a266921374d2b7092ce458bb29ce6c1a98314f245dbcba92b3151b664228e5ddad6912e2ed8217701063a3ae4b780f697b7b14eeb39012e4c54fda547732aec48a39e480a8e830bba38371b602a51165e8a764d8a97b49570d94589b5ddbc53a922db45b299f55e8e7360d4e5b2f)))))
(br 144
(br 130
(k 8 13 0x215a27d027e93589f5a23456a126ad09356a2c4184fcfa935896a48c9fa4d5ad1adaec888931ed2325c91d754d3e8a4a648965e5a5253f20c136a72d6220fe9b3bd4c173b79dd374ed3f4fa8c1e43cb06760b136a5b090d1b69e67e93b288d92e772ec7313e5b868cdd4d88a0c0dad1574ad9b83b90c5b9d8929b44bab67e93adb1460885041a6a5422d4abba4824edec10fa5cd3eb58c836a6c60d744d96a5194f4d0a53681b65ec1ae8a9cfc53d49a9cec4d89b5dcbe9a810c1ac94aae8a5574fa20451a762d67e7d1195a9b69a13f5a94b6d4dd4996a7d8ad9)
(br 98
(br 79
(k 8 13 0x304b7a9651a5e14f3d9fdcc4ecfe2b2b8d6cadcfc9e92a16c6651ced264b427a96dbcb64b4a6965473b0f61ad6f5189692ed9525273fb989314e9b13f49dec6093d24e6e3267e73a993f137252a226c939fcf45dca53069e928d99ecb6671115b49893c192d0632c52e93a98a32b75397892a4c3d89749d4e7f090c68e67fa994925b259983fab7533d8688876a4ef5b2a64f6964f468ab25b1deb7830bb98e9e2ee6360cb6132953bccd071b)
(k 8 12 0xa52ec5a94a6d126ad0b14296a126712144d94a5dae85ba14b5a689356cd425c9b3b8b72d4a5889112a69fc25273d0594da6a26d454d4da295230a784d6d25049d6cbb45ae8346b6b5554b290fadd1405ba94dc969a2a73b4fc5b87f4dc6d0924628e7e27f7348cf627f6f24ea745236589093256e2d9ea54648c11825dae8c2d6d19a689fa4d5a4454d544556233f041c452e5da331b9a8978f6c794a9b46442926ad92a043c92f4b94e0855395c9192516c9e91992e4d2eb14982ba4c15d261072f0f35343a9425f230f2a543a9d76bd))
(br 94
(k 8 13 0x127732aaa4a635309da4ee62b55517731a9d9410b49449735124729017f32d3d073114b498dccc24731ba8d11314255a2470968d6d761a2930d146d63239480db5b27f2d56db44fcb988d545ccb9ad6373125e4c6cb196c8ad3454f556673517609fbc952932b6672505d93549d36e62c6769198354c2cac6d36e6352a706d4ba4c92aeea73f84829d273f27f3327626b3fb984ba4c6f4d6669f26a4d526424c3b27779b8894b40c9bb9f71b7599831a9c54844a9cf24ba4c5287d5aaee7f53888ada468310612a691129f55b649993f91ac44586d478a9953918eeb62969292869112a90793e912a541aee373d)
(k 7 11 0x192a72ec96c6d37330a95dcf424e7a998b7019a4ccabb13324d829f1465953da9a2e5aad2764f62228c42a76d158846495a69743f93e2369f41933559b421c9f55ab5b20caa7ae5192caad35219572091c6d0ed956aa488b457613e9ecccaba76b10adb2a2227b1154aee4a04fe233d3e93148d5abb1762b50e55ae492a32464ad0a33fa66b96c8529f51953a7e5ab5))))
(br 104
(br 130
(k 7 9 0x17639ad4202855d9435ac645a89ea6e27a91a4aeea3230895d8316872f8c85092fa4aec524a15dd46470909b6293f5d94518b09c08bb1699e8bba2a442462368aa15d842da56309a494517628b3d5ad4c2d2b562cd6231b)
(k 8 11 0x4065e202852850e5cd4348d63192ba9e85f5dc444fc4e96b298c858a5e2c6a294c8c10a9358a5e122845a8b55267f1912f8c9358d89fd145a52f3594c267abd252526322d225c9b2ee8f2f09faf6d32984825e818ca742d3298893f8cad49f8ad17a56ac52e284ad2c4a48bbadcbe47099a84ecbd1b25e13543ca56b111499e93f43c6420c974f89b569235b88948d7709a2b145d897b693d4e63625c56e6a2a72f12f35a4c6c58847d4d762925a449d5e6ab1a8c8e122545496b3d13d5dcc44258a20c98a6d772f88897c248493558931167b99273f5dd1c275624d449db67e2dcb9a6c04588bb17b454e8419625ddb5015acf632d5))
(br 94
(br 132
(br 159
(k 7 10 0x25a7456b644e84d6ca7c4f4a4d1494b64c64f525a993d4942d92da28ad6cca686a726a2464aac8a4d0c526a3239789529c6c846a5d4e28aa739d8c92abe1b55fad94557d4f439eaac968a75265e0a79e98ec64f52f46d25a99250a76cd652f91aec9e94729a4f687358c95b15a4b545628a29b2a79ed0e520b16cd66462af352876704da3cf64a93)
(k 8 14 0x20e5ec5a288cda65a3148d96994d6e7a8912f5392656450c83a6cbf46162933b93750c8324d3e4a51b0c60c6a7a1cbd169709392b04968ad1dd514a64b2323250e3696a6e0c697151a2888b167a895cc8c91992d0e5e24b5b24b5191d2409762d1425d4d8dcf65e15197d16464dcb2c3d239690f32e60a46b12b691b1460aee4b53097a853a2b5b227c6c854cc72f53a2c6289f4e86b53a0c92a522c61e934b86ad64ad9b2544bdd6d772f17b0e697a98ee23d7b558a8ded535dac64735))
(br 140
(k 8 11 0x274978b14c6cad90b19aca46c94b59c91aee8a2ec8312951d0f4525e98a46d99a89a8b192d1c4e9124bd2e2974d306c691ca41753a494835acf6bb1b2c6a190f176b58d8a68b929ed343979291b29492fa3a5e6a51c931478dd8c9494d2c4b4cbe8f43a4cb429697a9e6ab7967135b4a5b2f2ce25b4da5a4cac8928929b50f67564e763a39592ceac9cc97ade5154e494b11356c96aa755d0cacc8ca592558a4e521b49197c91d24968bb5ac945153a17c3cabeab5a845d0d230f2936ca9e7b3f)
(k 8 12 0x9f94c6cb19273f12d8d94913e14d2f9915396cc6662672d9f8356da54eab2d2c3253cd64366ea8da4a952620a56cdde6e15b39d8cad855d6ec6830836c841a2498a8441a9577538d8b7aeea4a6a9f097489b2104892ee3f53833e973c854d16632d4984188325a933c90ea525b315dd4e660d953d4c2c8a7b09334d53eab2925dcd5b182be59c4a1e66152a114e790a514e89c4a1ea6bb30e3646ccb6e668412a9fb88d6664943654e43937494f32da9a4e7f3d2da097629771b4194543c3193e4f57553b642458a830a2a0d120f28723696a0d4a262835084d67f3d1068953aeea613e4b52ec513ea9a9c4fd4e4f5b2ab04193d2254e3fa9844a1c9eaa6a79faee672f)))
(br 154
(k 8 13 0x1772d13396ddd4a98ad5090bb6a9332664189ecccbb2f07d4da1c96880cb5425c85dcbcfaa35ac44404971ee320faa78884ea626d0b16a8a756d6a7b10125a99a8e22a55b81b5b26a841a1c96a026ca8d6b191aa13396cbc3a9b2a35ac457220a8ccb4a4a4a2d5071b153a3a66212b1498b123221622b551cfc9d93b8c8a99fe364bc13b2941c6eb656c58d7339a9c58a4e7e7b024e6ead27a56c9612099a8e7e28c5c9f65ab5888a38a3406772d172a39273f8c95b16a35a0e369704d87f41b6636236d90a7a8d721b5b32d88a958a9f084c8d3d4cc889394264b015b9115c82de13230d98d8d988850cfe1246d11424833d0b54c905445b22de127721227f3d888b512f09928d94242d67b118da6d8a95)
(br 159
(br 79
(k 8 12 0x58a022c5833914e62b2430456cf4a187116324d2ead51cb58a252c114528c51edc6280b164b0918a56e860a15ab54528f6c58096f56c18a73509b3532b74382c6c28c85828d55c8d51b3056093d3546a9d42c2b996b644d8c62547d39a9d6a035cb6c66314e7320a4b65e25b4729ea612596cbc5acf6669b1091832d8292a930d9137404b236cb54a07d36d8436a156aa362c444159210136ad525202d55c8b92772512e1f4771acdb016292f2ce314b597cb4a487b53cf42c65b011aa2d4d997880836ad68eb917206b369d602c596a8ca390162a4ee62e4358b5539ecab053b167a2d4c5949cc448c535888c954914962ca48298ad9b782e58a6d1725258b690c596a668ea3b18b9202949b2a30d95aa0a304e6149b58c6c5518224c6a32bdbc2e512608e6a712962a4e8719)
(k 6 9 0x2ee4a15a92aedab09192499764f47529c5bc99e267abb0509333ecf41f54a9b5dcb56a1825ca9c0f33d44aedab11))
(k 4 7 0x1123049ea9c25e8d2373d44aee22d5)))))))
(br 121
(k 0 0 0x0)
(br 129
(br 134
(br 77
(br 153
(k 8 12 0x18b9fa8d860a92be79909113065ac56aa5c1268e9e53d5b8b74f5a30f0c4b0e226147d60822622f76a9213dc66c6354d0ea522aada962dea74386289b98f327914ec190adda2092c116d4dd464ab0c9492114588e6ca24850f131ba9834bb78a5ca5113eaddb2b514652c27e266a31d51b0db2024df50f14f518ed2c8ebdd82dd1ba54b260a3374e92905bcdc467e374d90b71462a3652e2a44eb0dbaa3ba8b522a630349d52e8add45d4ea0f22add44954b2d62b54454c645433a5cb7ba824ab45bad582d9908b0aea9953466eb72911dab8ea18321a6db49c9754ca9a0b56cb06437b129add7e96c9)
(br 155
(br 173
(k 7 12 0x3060ac512ad93dd1509519305628689d5ef251923246a81e56b116c946e2364b51b25d58a222c5366f6c94c8a5182354f2b51aa0689d52e3ddd58a213754e5b2c9af81ec5a92f563242d6b375a995188b144456e3056ad982c842dc8103dc470a49a7d82243050b582e14c2d7d9207946adc60992414b69e56a9f0c12d60a35b0db207b25cb5529755b59321121528aaa347b5bc15a329)
(br 189
(k 7 14 0x242c9033a4c549fdaa4670641490a954e354096a96a94a7f242932422a5518ce0c528bac8592a7b2828ea2182a8d2d05a6c64262756495188c868ec52ea6045198c1fc47d1d46c38c9051824c4c1a3b2642d918261860b564af70538409ff064c6eac9518af98357da2c90c96aebe5d68ed590831b05ef15)
(br 165
(k 7 10 0x1826ec64f71058c8c194ce49e98a1ba60b6428ea35927a1d5056ccd63243cb8adc25d31305b335182183814c5b2415a31916e26299628d960d46537526a43ea21ec3d9acc5879bba4c6cecac387911a7bbba9c415b2304365826dd486cadcc523cd1b8e0c629aa5b4347627b64862a3d2961d1e334d)
(k 8 11 0x57c90a0b51364416a26ca9c20ac5908b3c1623470c9cb452d458a1ec23d8793ba89f30def73232545ba4a4366a721608c98a8c1364b29b31909f9fca41ee6fafa5315ab8a8946c515182b646cc8460819d870552ca622545153dc3060a64ca64b8318a605213f9ee15162c84152d51ba4854a3f27d8bab1214b58a9327a928d931642a7a99513dc64a9b150c15a8abc5593210796c9a230ca8b44629116c88d68cfcaaaa2546aec1828baddc5353961d7d9329182455921a431b0c82a7db230430672a6c55aa046c1582d9454e216b3f1b2890b782b049096e51c549a07ea36ec67078b))))
(br 159
(k 8 13 0x5aa1c97097a3c143260aaa8c911c6ea0a5b92864c94a494e37494c1430d8ac99296ecf8314682859e8e7be547bc16622bf1518b47186f796dcc315065453d538f7149312a8d9e0a52633291056c8d58a8f74f63a1934911d648619dcb72d9c652374304d194c148ab264b5fc194915f8a9ef2db9e2c08343d04324ddca8146d2ac982c582c46620c9b3d7c304c90989a582a48b564e6e0ac53de4a083b68d9af8cbdd55facb242dc5bad5b205bc3a7e8e0c5b4b0427d8ab509f5ab67370594d6c5443467b1927aa3a0b318e9319693d232a8d246c883af9778cd9c364b3ad7375b948b3d1c629ef2d2be2829330ca495153e6f1657d512bf47adca6c20b568c7424f462336753ca69a4f4a8d3c3debf671ef2d27a0c15ad35351865bc15b31915fb0841d7ece364c9adca6734b)
(k 7 10 0x4f49e94f53082c75514d461cc5b22eea0b24aca42c38adec0b53db46424945a8f6302d9a9c85935b05463b316291d0c1909518ece53526a5443c94d59f036f8ecc5b212ca4b0c29d92347abafaa367336bb8bbadea2364a5141258f6c9afd6e534b))))
(br 69
(br 155
(br 173
(k 7 9 0x4d4d10a7b766b1507f2de2a2f482abe7f12e64aa454d7a224ad64a0ab76cc843aa9a04356adc97af9ef252be4845396f056c95f448b74d46cb0b5f56854a5ccd9e866d442360a971925f4ad11a9382adda329)
(k 8 12 0xc11b29f27a1ad867f06fd7b5131a9c4a582364a71656ca529f5e882d7c8cefd869325a182d990d4c0fe9cb26be7b8a99083667e6098d2a29fddd6f0505d68846adc82946c3afb26520c182ca408e8982b6430d5a109179fd47158c95f040b75724142ba9d7b511720c1a6b6482ca53f1905360ad915a28e9b158c8349e44fb242ca128d94adca602255207d46c329a9f8cb6457d5a2bec951c546097a6190566861d7c51c65932935e0c9ca7a7b9650bd6cd464217ad92246097a5bb4417b754f4ad6ccd6520835edfc64d3453cf4306ea4157fa38bd307570ea82dd66a1ac5ea7c24f6623cd1c1d942f4f22f4d77727e47b0e9ad91836c99a2eaa6b66ca1825e9866b3366a1b2365837582ca6334b))
(k 8 12 0x15561e0c06b61d7e72a0c548acf48c919988a34b5318adac2362a5454f5b0a76885fe9b1d20a608a7d463a8cce4a797f8ccd49a82deea854d63b316c890d242956e10f5153b44304ada5d7a2a4b96193562d5b5bb66534b14e29d2e16ea7146539ac1b2c335d7c19a252cd1b3055b99d4e83b38416a22df6b0c130eeb358cb645a45ec67664667a29d4d105a8975989519cc75b223549126a3d7c0c936a9f462d6a71b34982c665367a592d29a17b518285ed3caa8d182cf63ad914d9e8357075f518afb264a96c5412ed90a36c8b766c56320a732b04244f241c6453841b34c15bb4408da8a9d7a2bf4b3056ed9828e192ec3db415c6b46849706575bd7c2929d13ad9828a38ac659329c58d926a3762b31145afc942dda226a29c9d46af457d2657f2eb76c84e547b4db4234c32ddb35f64ca6b73f))
(br 61
(br 165
(br 145
(k 7 12 0x2a36b5c9ad8a544544c3c0cd53d5842e4d76b6ceac465b2a884d5196ca0c6cb26ea2a223a0ed6a719230c49c666a26a6aae43656e931a29a8cd1a2b78ca9e7a27cc30c961a8c529776ad6e93047cdaee9a84713e20eeeb78ca9e537f1a2346524d45454eb76c85a84352a5c13d94ae4a521a7c4792e23a9c2a9314f4f2b762868b04bda9c5fda227c9d6cadd265fc366fab52946cadd875b)
(k 8 12 0xc5649824e5b30517598a72b514e2d6be19b9b364b52bf3916e57d6b61adca460862b25463056b2d1356ca7a126a3a8c6168e28e522d633a0d6ea7b3820e9b6f04c58b95416d6a6d1ee7191a22fe4eadcac8d6b7b0db2545191462dede498d10b5326331d66d4f7f2bf5b94c3ca3a7a18aa8cc6fe183519c8ad89ea9d590c9b8860a2449b460b47bfb164232468cf461d775fd4da883aa0b75536ca354356e27508f4f9a2991830513a60aa34da3b163212e5bb4444831482972dda3514d42d4c164860a7d9a68c665337))
(br 173
(k 8 11 0x13eb916a334668d93567a555ccd43254e8d04ea5c4fad41a39b94a9e0a0d119a944488e9f0ca0ada2a79b85a84352a5c294869f19223a9e46c504fca51227d8a0dac90ced1538d929c19d4a1a2a52b83719a6753eec53a1e46344d909543a4a94b2492a53059fadc41522415a225c82c8c82d3c8298a46b45823040c182b454ac55392520d5f0cd68cdd0f09eca4516ff056c84eb64d119c8d6e9314a4b84ca5c82ace7ba944aad42560ab79b825c832116f052124c8d982a544f1ae46c3)
(k 8 13 0x1194c456541304c996864c66631514e10562a324b75ea74185b0c5094ecc672cb24364ceb753a0ece32464986a308c94662454c596d1ee73f0c52df761b34f25a4f6bf735189f30cbf8c9a78852aeddcb8314ef5f27a3bdfd4f2a20aa77afe5d86a3358952eea789f7311a6b29e3649eae464abe214dd5ce5cd60d99e9514b53da7eac1b33daf941abe5ee6a33f840b64a7b24a79ac4f70e4f6c6544455931907e2a30569cc623b169e8353c8c242c38a8abcc53526a98935b1828c76931aeaeb9d44ab8b9a8ca88afa8eb258d5f5460ac39ab640d9cb927570a3b9d7e6aa0c5646314a72dc10962c868e7bb0c888f751c36e14a251cf76a829d8b191d83c8466be798a8afc5444a334764ae4a39eec33586ad4457dab152329086aae484b262b47b9a8e6f7b)))
(br 53
(br 165
(br 97
(k 7 11 0x912341446cc157a9d1aaad1b22355a1aa17db28d54a4c4645cb1592315ba1bb35153190dd9a8dd8cea4ea1c4a92469105eb051a54db436582829bb35be8609bc1c5b22a512365828d1376c9222442457ad91329d5cb76a29f1b2212d511253d7f4ce46d94684e92ad929a05f3fa7509989294ce462d73131ab7a8f619fb159232464951244778c95151e12c52a25ce7e4fe324fd7f91b65baa3)
(br 81
(k 7 10 0x31c6e83766a754a5b2b911a8292e2e5ba26f29416ca17fb591f230b9d46d73f8eb1404f945535142424d2e5854f5fe472162b54469334a4d95492123a9f86c3154f9fdacba86caa6c236533a7933bfc8cae27e91b1427f6b62df44a632cd4f88d05ca26bf293644f8831327f54b1496c9)
(br 73
(k 8 11 0x550d1268dc6892d32c50d148666c715268ab41baa9638910976cab4122973a86925e52a962846537a693f82ecc948a7828ad829f0a8b75521b248da2c50d59b97b2fab43763a243336aaa52e09794a46d9246d11370dddddfe32364d146ddc9192948c9bc669a1776cc8c25d1b29bad9414dd9b667e91c754e2469714c4b9825b26e4fc3e26e1358cb667e1f2b89729b3719ecc6c8a8c65ba2a512113514d4a899b19608ad3ebd)
(k 8 11 0x1511d4878ea5c2435119b194c9921051912c99dac8c92e5453b236ca7c1515ea64874b86ca7b510cd62891daea28916b9f9752537f91c653eb92661d43449a355923557a991aa874b86d232d953c51e9b372fa6692c53d8a5fe676b2524645fd7b356c93f2c2b5d3c23e7a94dfd8a175bbd3cbeada9adfe6654494b16b7234faa46e8b3cfd375e91964868db43757b510d9d9e7f19b5894dfc328515fe32c5133b6a32c92ee58451a78a94382199411eff194faf646a7))))
(br 181
(br 97
(k 7 10 0x2346e9055ea74234916aab4374f74f4649bb33b99510895ed646ccf6469f0dd1de7e3254757ca8ace0c92be2ebe12d62b7499b26e73f2d86ecce1e06cc167e5253dbf88d3269fab13aa8846cf6bf974ce46a3)
(k 8 14 0x264878ea5c465b2364c999919212144716cd46469f043af43567a994b93d0cd628334d937647592473da8a241b59a19a9eeae47194fae406ab16475924648dab3d4b9230c5919196acf418a2b9f84ca74d931646cd4faa48c9ba46430973236686e8dd2ee4bd3e323670f3f2da1a34fa884f4a34f8cc8d7a31462b4482a2a36463b3a471964a9c1233ac55724cd8a0975cb7406941c64dd62860c99b9b75733f0258a792c2b418996eaa58a25c4192f090a0e5eae5ce7edd5cc8d3e25b150afc3f2eb98ad4bccc232a71f93e4b92912d6288918b1994d9f0e4644c4a296b144754d60d8aa9b986325cc595ebf3f1158c8969fd19568c8a4453d84a7cc58a4ccb0a62c50dd5867ed954c8d92a3))
(k 8 12 0x12562a7c2652e4fae43552e4dd3ea913264972354875e8d913d94b14b68d99a8b1aa41453a224e2d9a8af46ca7a1513fb357f44ae53e2f4315923f9945eb454f23012390a652ec55490518337025e52a9628514a43155b0560c8d3e4cc11b974b88dafc1462d3e6e88d1aa2b51b5f2437b4bcdc2a5aa0be19ab51a1516c9a28d5397706ecd48d17e5c6093d55c46ddc3066b7f3786ecd46ca345e2b4fc8d7a931ba20abd4e95a2b4a94992910598a677311a4953a548a9218b6324dd3fcdc6ca7a649ba364ad82c8d3ec3)))
(br 165
(br 45
(br 65
(br 145
(k 7 11 0xf23fb64a509f6c98e5fd8aa9152066aa53f29bfadc54427eeb77a786898a6cadc2e4c96295f1e5b37503564298b1572315932dbfccc5469a0bda8941c3cfec24c4829090e2d95ed44a8b1e27cd9c3d8417a43d474f6ba786288c9532166a7c4f8d19988cdde524767ab7bfa9c5dd6e4ceda27ab7af8a72fe79c3898ae462b249aabe3cb66ea18a9f29e1211a4fb6487d346ad86a35b)
(k 8 11 0x131345190ada7e53612ae13f29ad894a7cb7bfccc2329fbf919bacdc324d52a52e519371136d137a3c653e56cf70bd94d845d68e7bcdc1b361225461b3612a2894f92f33cd92c23ab75382a31d09f2bb16e747119d99b34386d5b977a7a9e7e2ef514b4948d934f0fa892996dfe676b0852a4a56281d43c8429e4e3516ca7c4681f50a464f3b36c88cc748d68a9c474d5438f266aa57a3445f18a18ad912246b454e1b319549b56e93))
(br 73
(k 8 13 0xa904b9831d53af468a94b7157918bdd7b4e0a7b0e6c29d830fb38b714ec10cd3465209fb0addb323bf8bd14eb79b97b5dc5194add20a52933bda9c4fedb6717aab853b06eb3705eb7479ba84baf6a2246a76885ba7ca50a58ea9d837fdd94c529124166e1f4892686cc152a2dc9b9ba1aa97375124aaa42e1a260a9446adcbe3145ea346283cccd7b7b0d93451ab75381d58aa9032aa54ebd12e60854a5da2a51b2b71d844a7c2244fb658aa309768a941e51a4fd7b62868a356ea729e2c829513061e0b76cc3c448a76c93f68c16522dc31454652d160a94235775ba9cba9bacd96155e1e5d42f54d99a52c1bfaa6475b)
(k 7 11 0x3245a85aca5355c88d0ee2567ea9648772665f5bb6423b3fb984f9dc9f95ede14a4fdccb9cde8e2dc4a65a9f99b142a50e2478b5ba9c2e4a8a7dee29a28cdd256c227f6f3dca78b192848c94265a9089fa7ca327f478cdcc94a435b6284cc46df5822544aa7e4354a5c324b59082b6b79f9dca8a260a48d2a9f025ea333c596f51c376a333b9a8db2c3)))
(br 65
(k 8 13 0x2648c91990825ea31948532a30a3288cd9481fea2a32326eb35329f04cb348c93ad9918d10f2c56ab1c8c95f9988c9d5b228d8ac9022666a30519d4fe976483698462df4548dd6cb353eb52be4665228d8a25daa4c5354646ad446c8d923a1c336323dcc5a8a649a91966985466a3294fae44e9262326284cc75529309d629533326ead91c0a21d5a29d3c9fd2e18a1d11990b342b86c9e41c5b29d158bbc8c44b17373fd453ebd02a5a236b667e06d5ab6414532c5988c5ab7510465b29f2a526adcdc152938c9052d6533f2be9690fa8ccd12b7)
(k 8 12 0x970c9948b7ad5b30507f5be0a530fe1dc919fd3e0bb333dd2e27c4fdbcf729e2c09f6cc16462476190d6c5b8d55c9372ddb20ff33648c503fabec99489f6c8a7cccbfb07376288c648c9948c91933362861a0494a329f6c94f460b94395c3650f330d53ca124cd2e1838ccde9a365336e8a8ac34f57e467fc5a8c8e9474cdaa59d230d95bcdc2b4b76882deff336083fa7c1c53a1fd3ebd08d9baddb3a3298c515a2b57a0719bc656ed915a5bb44369b2998ad91b0418add25d522b57a5b8ec11b495ba66292792faa889a2fa34999b2dd919191fc68ade6e0bc59051529706cade1e2b43051a3cade0b2911e4f8424c1bea5d5a0f28d13edd1aa9754c8eb693)))
(br 97
(k 7 12 0x364416a27f20a609529317290848b160a7b86ca549fc14f75a8629b23648321123325aa0ea436ca55529704aa0b974b8c9109bbc8c5c913373f8bd414928eb9f0431c6a2849fc8e03fa34851c6a22a2d99a96e950ea37460c16a289178dd06cc14f760f2f3f182848662ef2199882e5c3060b77cfc8cee9f)
(k 8 13 0x564a0882cd623312ce629ef2519226ab582ca4242a9439411eedd3253e5bccc2f52e2253e3456f370c9354a94b947424f72664f66f8926eb0a9f6d1ee9f8ca449411ef3fb0e6d3e4b2ea5b462adaa8c566219215153d860b3f94dac3655211d331fd9f12c874b8a918aa55b854b14c2952d9095335726c90e21d448a85ed45b27917254c253e2ff33151448d10aa688bd6ccf56f87068adf0e2269e8753c8c24297629231216aa5d7a20a9ba1e5712a374893ca354e26ac1314336466eaa40c192e6e0a1fe6e4844d6ea6eea2d92da41c240be9e2675144b0646bd4f8484cd3758aa9082b166e316464167ed119a2d29ba5c236530568b054a49529085235a3370a999c3c12936506a9196c2354236eaa8b667a2a283069d3aee306fea768c8d6e93)))))))
(br 140
(br 108
(br 97
(br 165
(k 8 12 0x37505b386ed9e1e9b27222c9b9ee2d7320a17cdd258dd01f3bcfd3693075baa6a48eca4d57a48c46953492e58a1c49f8c5d464648d63498283169b314e5350c518b9cc167f5120a9ad942f50524785288bd2c5262c62f3d6e9ac4758a9c96a20b394dc9c9053166f4d05b69b3782a3b3f4484f7164b21229b8b25937370b64590527aa6b166e20b512a2b19f90c4df16934b89fc749aada2366f05608852c4a785a91782a3d3fc5ce449a2f352eabb91e5962e11e9345e6a1266b2d41ac8b4889340a8e9b376ee0c22d7a145176e89b92c7b6297f4dc5fc963de8ca65fc28d8b374d8bd26add1094b8a6cdd363db148bc76e747)
(k 8 13 0xdfcdc9bc148b95f04382a5e7e4542751210cfb059b81059c95c3f3f13d6ea2a03ea382cdcd78305b8b90507f24c9ac172f572735f91dec2e7472be5cc44851c16735fc19ae7e28c7f1ba1059fafe20b51a7eac6295f6e8dd82e5d466b91dac57e8e16c4a48d8a89f6ecdf060a6d24dd1051c441692ddafce42d6be4bca7073f29a29add252a6c5418c3ea7c8649c170737c59ab0f241497454dd3f905454dd3581096298d1e12cfea32c68f37bda6c48c4d8af839fa9e4843167a90e1e8f1b))
(br 79
(br 77
(k 7 10 0x42b26973f2923254e1833b37864ac66f150c10752de973f8e8b18aad46498216b1d3c842b24a1b050e2a67a047cd676c158b745491a29a94d44750a96ecee9690b146091a6e8b729d8a16e2354ec5c2b362c48aad431adcfa314c5a962349ab76763149db748d9bb05260314877f5ba4c5a93760d1c304b74997b319379da9e8705)
(br 69
(br 94
(k 8 12 0x135535151228910a035e1cdb3b197c3dae62115c3b74a6b173748836cec20eff6b62e233d2361ac4d4d7a162e7721083a187150c88cdc09e6e571b30fa47c3a863075727b639b9b67625c9b84b41a2460937584859f9c4445519b8c195c9327eab9ae72ddc5c1420add2993526b7f11724e6a82cdcd61273726add05315d26b5a9e864846ea4298944c126a2da71829b4374a64d45ccdc9adfcd624cb4972a7a1907425fc9ca626087938d0e3a3345de6e3754e0af3fb7853d0f36332dea38a3d1505e592c3894398dad0610b6527e1c4b9c1d541ba6bb7835cdc9cb770604694c3e7149c17174b)
(k 7 11 0xb590a51b74a58b590b4b6ea2aad2962968a9e55a4747d2760ab703aa1d5a11a428ea8729dba90846a8414d4342a9e0ac103cd2cea06b60906754e88d8a915046c467a2863aa1cc1afe6ba5cd5bab907b20c8a9f44dd92895b87529a539bac9568469114191152dbb3513b9a93594c5572cd))
(br 65
(br 141
(k 7 11 0x8a9f4a884ed2f0a3eaf49ea6aa937e4169e7f063a186307b20b9b9a8a8c153d91dce7e1299886691e474b50efe1f44f54b28dac8aa0a4f4fa5153d54c8e9ea728629b0526244ddc19a37539ee9618ccda1c3dd2c16ca24495cc5ae66b9fdbcb5819b29cdc56fe20b7711582e6e8747)
(k 8 13 0x3341ba9c2523aae46297b3d13da8a82cd9184557a5f428a235162cf494a46cd9f9ac989356e8bd3767e131bbd0c25377a195c3c8799fa9c17b1d98aff47b59875ac43aa428dfe460a966b1466adc66862d7f429e46e01f429e47120af526274a6b1427f6f5c97a7517a2f4ea12338af60a2e5610493e87f2ad358b5129a24d6b9f93d54646cd358c519ba8af40f2bd989779fadc2382f6474f4dcfe252c5112b703ca253f5b8829c6a2bd49eac11298dde860bd499b498a267f6f0a68a8af457779bd1c964c45cadf350b9a3c5c0372891d4e49dfc3a814e7d5bd731db8a0a20a3ea9c9391d3cf74b))
(br 73
(k 8 13 0xabc8c9b8b71de0a374b611a7719a5ecdc7137491afe7b2fe334bd9b860dfc27f05368cdbacdf7637471c596ca625c0bcdc415825e9c42c59add2fe596ee1c6de5fc4771f3f1291b59a214f3775396e862f4c50dd5e9d4129b08dd9cc157a3745960aa6cdd8b510a6a266e5397f163376eb34d74b1ba2dc631126e96e0a1c425d7a60b74608376eefe7b15120ac1bf8a89833716f7fc18dd0aa1c4dd60dfc4158337dd8710bd4491eddc596ca626e4b96e864145b57a7117a4fe46dd20a2f4e21b48aa0a7953d3c6280ae0a4169607e46bd3886d22a48e0a795389a9543075a630bd919e40b195457af37a968f6edfc25c488da552748a8919c60a795e88f1ba5526294a758a2cac08416db4bd79543160a9160cdcd73b)
(k 8 12 0x9aa6e44dcc62d43286573bdbc26f5123a62cfee747105336de68e8e50c6ae8623109308dd3894cfe4b0fe1fca65bf160fe97a1854687472dcec17262a5e7e60c8aa8b9709162846a7ac560ee73f0b928d3e4622f6b0ea829051d7162522bbfc8c9fdbc22a0a628c53a863c146e972c5a888913f28b759b83a5856b0a8b90512f29234fa0c9629bb514fd53831126e828d3c3cdfe460f29f92d2e53482d4454d3cd79afc5b0ebfd2e6fab366224dda5dbe766b12e22e7f0389734b17d1ee613b918f24bae4d67b)))))
(br 91
(br 73
(k 8 11 0x50c5b0f282cdc468e22d8792c42060a8d046cfe0acd99e6e20b5f4dc4de0b9ba1a6c5887106d389e53a1744750ea92341652da9e3a795e82767a5d28c948a75e8a78e9e58a1748ea2405b3ccf6ff236685966ec10d19bd342f49d13b3d9ccfc4f4c109d9e83689d3be26527bbfc8e0b4b05b163378a864653679f8530cd588ee46414c5508452c429936112570fa5096c9b0bcdc1ecb1829c4a697a2c59a16e864da9cf20ba5f0960daa717cb74305d28cbe45448d9a16d37b6c14e21e41e53f3696c3d8cd36a2d4e5306736915414f258a6d1b3b)
(br 77
(k 6 9 0x18a4de2a692c49d88ae44e245451b16936f0c1c166e416865ccb9d0e3620c36a1c21a7e879ee961b45896b151463cb1461cb659e6e6bca6e1c29a473ddfc5a4a767a5c1676a7)
(k 8 13 0x13f07f0c6a7b9c8c14e5f2d8f74b19a0f705455024fc429e4c73b27e27a416ee19a67b3cfd4e15289089a18a907b17c795aa8e7e051cc6864b3fdbc27e6db5a465fc94c8cbb92927305b3cfcf6a7a58135b7cfcaecd20a3149fc16de11b053fa841ec0fed620a373dd9e962ee63a18632e7230cd416e68752cb585b4699b19a673dd9e7ea78da0c349151523053a470fa568a3414e25cd941c5923ca26de3342259aa313f4dd9246a74ae112cd2a446ab446a629d3f866a0a8319b41a1f431674199ba1c6c115b3d0caae1cb64561e19b6320a61e82454d246d9e6f3b286568834d43cc757a08342a259a4fcc1183650519da6e41a868982d2d4e8b)))
(br 88
(k 8 13 0x20bbb2ae8b94c919ac3b9056897a1f4668ec829c58e4a429c14669235e8bd6e882cdc2b2982363abd12e9fc16865b1ba48d7f17b37828d9cfece135a7cfd23668cd879ad4f4b010d5b15415a203b2a89cc14dadd08d82b445493511a568e31536b3422a7937427b432dedcae50c415153c8ec1e79a22b3f5ee9e6b36af54e20a183298a9f494915689c44551a5e99aa763cec15c4e5ba5b25e7e1726695e462bf232de17323358b940dacf620a66c8c82a5c5c96a82849cfd9a7b2d60ef059f93f0ea815c8871dd9adda58b9038b759aa920a1238a9549d948f2c79da8c829159486ea044e46e9af064a6de779f8930dd82d444d6be94c3c4e88a8919acedba8123a52d299a89309a956da375233b829b5822d41ed6a14e8d4bc141f4e226ea11656f676792769756c55a29b)
(br 94
(br 73
(k 7 11 0x3749ed0c46cdc20caa20d3a1ac27242c74968311d4381cc742fa34d6ad11a8eaa52e0d615a863348b1359b9aed24dd434f6ca572721e48b1aefe5c54d06b28cc4d19ec740f271071668f2d12d8812733f2f72335a354f4b042cf5052fe5367b373752e4550518b3d5389d105b48855367aa72b83746ecf4d682a5c458a896e8617c3eb14668aa6d35a9d1b3b)
(k 8 11 0xb2cf53f27a4f69e48d4f0da6ed9e7ea705d11dc29526b51d2e112692346693f10a3cd46d657246870979f9670aed6546466b53d2c2353a2ca870cd4682b438af6b27e0d68da788d43c8c66aee4f6ca2a305071444dacd4698d4f1b27615269477164141a6ca46cecc4811a47369064b9bd2e8e29783316632973706360eca57d1b3b3585cd9416cd2469b4c1842885878c117e9743b5c7420e7e20d0fa1828e8d239b451f0e838d850c45b28b0d951a6d9d98c11f0e41841c14c3cf6d64143767a4f60b652226899a4de0a8d9d8532d25c91ba10335ae871d0dd198bbd0ed683a595d4e8b))
(k 8 13 0x5aa5c16a599f93f3584394f4fcf66107b948a943a369621d2114d45652cd03db34c288c1636a71524855a0876e99b451056eb04ad53a2c14f3f8e854e053f6e85bd3f45a1ead152b515a54b745696a11aad8a8ad10aa96ed9d0e908b5040b74c288a9e0a9b089235ba1222aced9a2467b4e98a2467b1369d8573b91d40cfc1ed029d5a88d21c7724625e7e4fd364dd234fe76630fe3194b43a2d5a2d442b742a323668a8c8c0ae55a0a1c48d068d6ed146e8653146e956a248cc5a6c53e4643d2e7e17cdd45c7552a3))))))
(br 110
(br 138
(br 88
(k 8 13 0xcd3166f050ee62a92b881b49135a5d7a31460d241ed8b7115735af7860d6bd0aa48b1435a7c468bd62a9f5a0ac3b59d8b9f82da7d1f3b0ee0c2ab397919aed60ff2325e36c303aa0b373c896dcd230972735f9f80af05a88ea77919aed65445c4b2154db2d149a8897968dc0ee614b43b903512a93a8f16768d8b1d8d73f0555c94920a6d629e676a30c5526764f94926e9ddd502276c536862a933b27c4dd3bbaa043558a6dd680fd8aa4ceca4a7c4dd3bbaa044158a6de1860cd649cec2d6769f10f244874158262a051e50d731412046dafe2c60d2f1b09cd7edaa485a91a5b25e9e1dc207365bb3cee7e9b)
(k 8 11 0xd51378286a945054e9412830556b0c22d3e2b502bd0c504dd174982ab5861170527d7a9106853e53af4469aa5ea1eb26689ab0ca71122735f5694ebd82b0422c9da8d022ae51cee6a28d356189d88b439419ea7c9a8510f349a8831851a4a242a9d6823073711654676750f6459fd02a36a84589da2cf20f28b53d644f856a7cc39884ed169f48cf57ab909f5c8b953887906a708156a6ece06d56a7c5c4525233b45a9d9a09f45898a0536ad1495445aeeeb2ce4c2a78280a4ff3750c53cfc3f8afcfd370fe56d0d178b26e5d5093184e9ad5f17538709318af89d8293703373ddec25a9ccfc141c2dce7f2335850ebe87ce441a1f3145dac2a845c294713e409ae922e3472e2a49ad5a06340d04a49028d1364e7021aed67b53ced46c9))
(br 158
(br 88
(k 8 12 0x4caa41ad524fd2220a9925ad520a6ace4f2bd1174fb3421f2d16954a5ac5334f20574f8a762aa40f25b4fb351f3b2e63143f8f65fcae9fc8cd61dc112a96a93f1e532c50879acee0eb2d36ae48e8289ad5a4fd32cda58b9149a893a2ea2246f7196dac3a82b9266b3ba3c5c46d262354aaa962972799da8c48d222d428a510ae9335a46962d49125e3609135c8cb989135b074b07fc5c6ceec3079b78754f8478433cced5227c26496498499dcba9be76a91522453e245273f15d5aa5a3682892c932ea28dab3b549e58a59d3f46d869b)
(k 8 12 0xf29db1c468aea77354cae45ab5414541829220fe3598142682a323c3c81348e8b35ab53223426a8b35a6572c302ff4b4dced8e4fc7b262a0d2c1d69615188a46768b5c8a5c74595164ec8e94b35a2c1467242a0d524ccc445933115ea9c4c9712e451aa5aa296538855ea645189d61ae4136998e8264d69b0d64ca8daaa9288bd0935eaa48e85493a6b0eaa8d2d3b4f85196a4f97aa3d2d8699988852d4cd16a4b53b66a66221819d83595d464246b4da7c2f4d6165351e84cc8c2a26b4cd2d1b2bb0d22c5))
(br 163
(br 88
(k 8 12 0xf2b399b370489ae6e13f376681ea7e6bb3d2c07b159aefe037369ee6e0c23d0d6a195cb624436b049b9ac66cb7434f8c14d52d2a29ca5a794fd2f3b06b25cea0972d848a3cd74b12f1b5eb0c498f21aed62d66b1712d8d767054b151e4b5053ccde964e4cd13f9ccd4a8a7f4517f35a862ff4b06b9fd9cda21c4b16c6b54cb676a312d3a848a7ea24b496b143686d96b06761aa1b60ac1096aa47ac50da3051d574122a44ed826d38825b3b36b049692d54b147bad12d9b8c14392d3a93915228cb536cb677c33c84ecb6c10c5a8837b14c19daa44ec9da45825aa7d1e08f21e962c39b2dd9e7e9b)
(k 8 12 0x415114b452e7f3106b5484f8f2a94d93151cec52e5a28e764154b9893ba792d13f3fb99892b22a69699444c1e188c182c79d89109f61ae44f97f49aa4548a95e9e6962228366a0a2973f151bd95158697371aa06bbfe45434fced463d14b4f89117fa5aa5260d74b619055ac3a92d2a215a7cc33583589954d466f4b13f3b5195c3a96a444b9438bd9379db060a5ac4dd173b668359161836920b811e5377f18215d8a264604d6c54d8b4973a145cde960f3594141d91d2765717f2b860a7c13691028d35d2c16e9622296dac638da0c516b21374f9266b21e960239b6d2c182a2d7a28d4b10e519d4419515752d51b14668b5d2ccd3096b21c22b351a4dc3d9533b51d14117370c64191739308918886b22d651ed1d51c1592a7))
(br 98
(br 168
(k 8 14 0x2b299122bd1692354e20c5dd655e9aa9354d342a6631d18f2d05351d4caa5aa12cc30c70968354a4d7a09305b4da0552d504b20d52bdac9e44895241b341ad2218248a7c48b254f0526e0d6539e44fa3c48cfe9611e3ccb40554096d82444794fd23059d90f0bd4ca2292a45860819d89da061ec10929e502911324fd37afa76a94dac49f94f9d923246536964dcfc98cec1227ec313224592632d6264b0c1696115499da7c6491d355624b51d4caa47a21428a74063314dd86992e413b829f4754fac44c9aa58aa6ea4dc0ccc8c8eaa6e73f35dac179a6ead7735a9e534a6d7662968990a6ddcd69f9bd2c58854cdcd62c662122b182cecaea3)
(k 7 12 0x97c3ced26a960b549daf45489d981a2aa5024dd35488d5608bd3cd2c263093054f0510fa592d25ac105b54a3c988fa306d243e5a799d8a2a45861759db0449cb427d825a848e0cd61ecfe0812db05268f21e1b4a95a8811b4b5276a9b48c1ae843e76a9262ac9b65a794dac41b5622d2b1548aea453a4dd4307558d2c4c59224c2a70e7958cee5a50e12a3))
(k 7 12 0x1053343c9aa27ca0aca48b0460922bd82d2c2ead6a060a668d55142622a96d8248c157b3b04fcae772a8d50aa6b4e83f994329dd5227635ce49127496922595254ea7c815c85acfe22305494aa9f24aa966a8c8295fc598253c9cd7d414882460b4b9f98b8d86b408974b449b0435a36915eb0c4092224a875485193ba2aa429c7e919f848cfc816188f4fd3b103052445495f92c3d829b)))))
(br 130
(br 98
(br 77
(k 8 13 0x59e2a930368f56347276a689d4267e0c99dab4b715ab18a8a44a67e13b3593ba3ac52e091d6891a6ab62a4d09fa396e8327e9d8a1a5cfe1233f276337432cb3b2cbbf2d93b37b052627b3f049d467e53d9b1be76c118b9f8b19da5f07250849b562274fe3068e2fec5a76930c95689d965269b5623f848adc48ac527ab1519f95160854522525514d613570db618ae0c2b662575518a8b160d1c7a04fd5d833b2767f0ad90946635214994d2a3313feac29b655452e29b6518d46a43516089d2aea4ac2ad5345baa2292be4d8ae0eeb3710225cc62d4f625c810da60a4c4093d24b5d369ed624fc49d0c9fc6c2d4f649d2c2cf872d890d9e6e19c234da5b2eab3847bf9ee973b5b884a2a7f162b505336a445ab053ea7)
(br 65
(k 7 11 0xc99fa9c09164cfd4e6b1a9518a14f8970c725a744e836c25429f5e866922d5a4c2624ba19a39fdbd6e24c9f2463449f3269a17536a84ba5b16e649ed4f4b050b552e2842227f509b49d4f87b132335429f5a852ede57050c56867f5b82ec549fdac3692e6313ea780fc571af2f770a2244d7739fc8c50866a853e649ed4f1b)
(br 81
(k 7 11 0x48c84909c08496bab13c86b6053e0af0931cdcd1853cc453c8ee6129a4cfc4fd4e4f433426d45633fa4c8cd76b1692fe27b7f358a8ca717231519194394cfe920ad589b54e1d4a8a5c9f8a89ac2e890d67b0b14256e668575d5426d9bd2c66891246cd091b356255a89150cd456938b9f815b493b92136ac4f25442cb243da853b3b)
(k 8 12 0x18b16c2d67f1b14b8d847c6f2e57137a58a494e367f246a593e6b135919bb0369e5626b9b89f9831ac9edfc9ee2e47491694f6fe0d74f9fa86a70669ac62f1b4dc3894a8ec1bf98d2fe46e153f4c47a06d60d94608ff51bacde9615ad50b64893ab713d4851518ecd588cd4856f492469089f15b6560c9435963545215b848a62b1048d456260a7c609578aadc7a2c4335621ad829f0da0ed83aba42b7bacdc25cda5ec9f9675beecb654686122304da14c66da53d3cac4760c1a58bad2c5a69eb2a5f661a216cf369236f6b135a9e7693))))
(br 138
(br 100
(k 8 11 0x29c538bfaf45fd7a715d6520a7bfaf6731b056d2636c316e1fdab2585393ab713e4dd86ad308b73ba2c3456a2d45ad34ba0b2611037f1dd3a0fe1fc2b750e25157f2ff476ae6f5f0c213aa14ecd25b4852768b4956a6c60e6e4a53712e8660d37071afa6ea1a2f160a78493b3726e9bbd9772b4a189d2b66257e733f106b99494e45894fd594f3f35c8ed662c2a2cd5895456a2c1ae462ae59687299ba7676a3)
(k 8 13 0xa1348a146a9c9b982b7056a873b15a8b12353a0d4226e53cec9b94e8b60a7c4dcc10daad18e569c6761ec1c4aa4eced46b118648d375b8815e85356a5ece44191b4ecae0e33b49dfc103992761667b8591db491849b355a1fc9d1234e8fe855bd24458b54d8b72f677375093b246908acceefe7114d9ddb45085ed5d219d9162748d4dcdd823340eeb73c8a40bd909e43ca8e764fc408da794dcdc4fc5ea82909e6762ff3723d3f4d9c562d508da5c46e8e3fa6d6a0a16aa4c15d1646d06a75e8a126c7f11b4ed162d47b4da9c1ab3750d362b41225d4d9e4a19da4d6e4dc03d42d44622146d1bc97218d5214669c4f33b0fa27737137b69f53d6a86d0da6f0965d676790909e6769756a6d62d1))
(br 148
(k 8 13 0x2468d2f45e8128e62ea6c2cb8d9d88da5af526c105d4d97a46c22cfd62b5053af5820e31d1f49f9232db3f306ba892962235d8d89f4ed3615d18cfd46a75a858aa27f276c7106b52a256551e09844f8972d4a74183049a814ddfc4956e2769fc9536419dc2877fa5a6e62c54697433165d697379f87b0aa6b91a8d3ac909645a7622444a7c52d11143a5da4da48a9c29d37a58892d29f9da4d8226e6d03c93512b72969b8b748a9c2656e1ed770f79b05ac46cecddac5ad2d4e8318d9b98b9d8449614f9b453da6969316e1634920ed69d94950cb0aef37a5a8e7e2dc2eab7a5a9c5fd8b9d84edfe96a30c6d8c51aeb579b82df1363029a7fa757bf949058adcda5e82b2dd3f7fa5a4e46cd)
(k 8 12 0x1471d1259f8c70f6a326a742f4f20919ad1a970fa7b42936d10f65d6da5263a1427b4e89c8d69bc8c91a6f4b07d4e9371c57b3b49860c749d4db549b93748e964fc90b0427cd19b9495d717239d84de7e8927624a654fc8d46cd15a9f8f64488b60845b04418831a51123516d15e8198ae830f6a1a6e2728b608b3ce67e6119a20d6b1116a292694755aa3648344de71183372fe4c66f4b18e6084fb053f6693f4c5a33b26e6396b2124ecc4b9cfd922e73f66a8c4fcda2751d60860a7d3f649310ad4bc845b676b568a6d63470bda888b2dcbd2e2d48b5c8f03390bd4dc2dcaf4991d154216a9714b26d6b3f04e964ae139a4d2d27235881b5228d091a3565a2a148d936b510a9d82d71f4b46d0645af49da122b43ca76b54dac5a33d))))
(br 132
(br 98
(k 8 14 0x66a7cc305cb267e22b3f91a8c1575194f739180632ba8ebf1505751d1e6e146b7851e4567a3cfc1468acff5723b59eca3983c589e923c19fd475194328f37498bba5d312a323418538535ce8ea30cd4f8bfc8d4e2249ba7c9b92e8e830c14f853ac5a22f5aa932d8544cd5c9529f246a7137ab8b1356ea930894c91a48daa0af4754592a32462a29f64b0cd64fc66a5a8edc447572b0a462bab8ac3479b9d41ac08e8e53a0d3e9913fb9a6f173dd2c648c928e9ea644d6965667a2474b12f4790af5071b13122a7f0a22b49fc94ea9758836ac49ba24a8cfcc105158c55aa4c418cb1afc55929b)
(k 8 12 0x24ad12f492b344b9239284dcfc495522669252d27238eb5452c32c75921063057b356688eb24cd1824fcf246d2ed558d1c2c49d8e91d236a724c3688d2cb4b53a2d7a0f61071b53d34518a6da441c6d4e28d633f66cf429e7a12e51d654ea6d622f44595f20cad4dd9c459365ac28cdcafd0c459374de0c91d653aa31252e67e6889b56ac5922f42b46496e9bb3a1c5689b2dc40ab59214135dac60ebeb5a2d72a316b518a3b444089d68b2457da2794dac5aa14191a8c9194114737bd9ec5685b927435187f28ed68b05ea9c2f54ec741c6d9b15))
(br 106
(br 138
(br 157
(k 8 13 0xa4abf471ac5e92160921346434d5729f1374f93ab70fe5a92131d5a2dc3f862d1c7f25ab542292506433d4b453c8b90cd57227296ae42a93a8f0c21dcfc5b86d628a4a7c811b5727958a8cba8a1106920b121e0cac86ba4959c58b52c69f6f9282dece21dbc7f29347167162bf90c6bb7a8f872d80fe870b52c50e47929256de876f14343d1ebe0ee0eead275a2b106d5889290eb1c19ac0c893496162d11fd3f067f0bfd7ce22435f5b41a55b81a4d1d2e2c4c10f61eece7f16a5893e17558b447e2c4c1358baac4569629ed5c87831925a9820f64fdfd63479ba6c09b204f2b7608abe2c388710da39a28d2d127a668521f43696d688b4bd9b862e3c5195c66d064a0b45e96d16d64a39f4cd389e5621466696e6084eb45621b29ec589718230d7e4a30543a4a1c31f320e247cd4c70f21f479928e2b1bfaf54293)
(k 8 13 0x1473905eae53e4f5860853cae4b151c8c55c9cd7e462e41e49d51d1c58a4e6e28d974fd2d356162163493467b5fcbc8ed67b05cce70609749d5ca39f95f1429099a518cd28e9b839b897172a3a193f2be1736928e8f431439e94739b5a2c4d6e60219275f92e0f1651c2feb128ebf8316527e2ae54bf9c451a2c2d5a251d37078b0c95195f23ca3b45637b9b92528f3729292a1c9b9254def74d0874994724f375fa1a6c5087f5b8509733d4b82f68e3fa843f9772d97ab94f866a7a20e9e66e869f27a974594714750cf5865bc4b53d20edf4f04f886b5b7cfc2b37b60d2ec3d1d371b))
(k 6 10 0x11d3342cea996a7e8917a972761f536c11373d06453dafa5e761e56b27f3b5186d25c476933f276c14dd1c26eb14b8b19f9694fc589b65a4b415149936b1b4a5c589473f5488ea5d82c5))
(k 5 8 0x2c46691d5e9633d17a106a724d9b2902633dbaad49d88dec4a94dd15622dd9ac5))))))
(br 146
(br 114
(k 7 12 0x13628c152973aa6e22b511651ae4c113709b2a58ab5889291aa56d438da0c54929a1a2d72246a1cec4ef0e37a6e9b60a7c91a528884fb75290979bc4516bd182236adc8c54973374b88dae42b294a5ceac1137115ab0c4b4dd061afc8e7626e0cb370ef23ad94f8da5d864dc48c96c458a2629748d733b5184ea3ab5062cee232d2760b49fa1d82dd09768a724ee524a412f5946a5b3b88cdd36b1)
(br 130
(br 98
(br 77
(br 173
(k 8 11 0xf6b72ba9e82a902c96eac42dca5a8a743373fb48d10cdcfed20f67daeac6522fb3f88ad4a6833cee9219c2295b374c59245c1639bba85a69fa95ff0f3b04bd58ac9b4ad1935da9cdcf32107b27d9228427f8354daa975682db579b9b429e799b9ec4dcf65253136a440ea775691a29f3750cda9758c24989210811ba6d58cc42bf3f88837ab427e6d58b766269b49210d29f06d234f2b7ac80836546adc408b513b379a45a9e4dab111a01f3695737cec49cff0e2366e9f9489f82dcff0e1baa12b48d9ba7c50cda1264146ac612c1)
(k 8 13 0x18216b6958cc460a5b1125a5a456a5b319085fef33b04083536da56331608c126e9dc85a2790b4cc56a9689b8d1536769712d9dcc642c9030562931064ba9e862e34332f830c3a9d231b9fc24374afaa73f14fb4854d4e919fc6e133d16913f490732dd9e7e5b4dd9b93f14e4feea52cdea63448487f6486c499cc60a7e860c137575297073709fc1cfc8484fda54f53d0f164d51714e25f3687d0c0dd3ce0ca764a1337bd9434fcacd3e3751336a893716ad4d7c1a2b52186096d3749e6e7e1829323a5894a4f8964244fb05279ba185ab533f8d83f93f53ad42c56a1b5871bd374fb067729))
(br 141
(k 6 9 0x13f5a83fa7d924d53f84c8c2127710eb64d54f3fa5c3b815d7a3ba8612053a5e874f6495b1092d52f432b654c571ed4e2465a96d6f3f2d25a8b784cf5a283)
(k 8 16 0x5472f5798c8c1aea337059509922dda21a2a1259092a2d19184f909213374fd2e410b52dccbb06979f97b2d509919dd862465448d213119b9699f9315644dd3f58acb09a7858b1b099e904234a15b94a09736c24cd58b452629c13f4dd5ac14f856c2453b457a31b3f4dc489832327cc70493ba4260865d5fb2cfc56cde129758a4c4f95a06d49a4562c3358528a13256e77066a954e2449ba7eb55bb442632314e5b963372ba27d9b3f0b4b050998a7e06d58c266f4f2133d208419974bcfc60a13233b81832394a9427e9b9b6124dd9ab10b23cadda293090d3c589b482424b50979fa44eec33dd6c30460c4460858d3d65909e6d244490a9ec10b7609213cb46b215b68b345d4509a279adc86920b1b09a2cd1622c6ca2d2692b53ec19485ba84a4a429e8b594ac41e64294b25473b)))
(br 148
(k 8 12 0x15b2b73f46c116bd509821f426a8d6097aa14993f14206d3dcdd3f3289f9438d9da4d636113b49916ad146304b505a4b2b5529f4424c1baab536182bd2b64eedaa8d84a1ab413fb6a86595a89c92f4356a6d4e28c7702ca9d1622cee56adc4fc56d633baf84e716adcfd1ba889d902b10971da1a6d3ac9286918d62dcf631cb548c5bcfc31d0e361436087f84af4c587bada76b745830f1b21d6ab71695756aa54d856a5c11b3fba84346ed2b5588bd036a35624fd5b5ec241cd362357a52b040c753a34b7ad88d11ab79db3526d1)
(k 8 14 0xeedd26ecd091a4ce31d137139918575d66fbb4994c52557919811e66e6b13a246776e9494e4af99a6e909c29944898266d3c66b44335a21393bb041e53e3bb34d1199414e44119a68dd7767b14f344e2272dd3451a6b49d6d1b056e1e4fce5820919cb05aa3054922e8da8797182205ba50c9d286ddcb9e430440a45ba0ee57eb69128d3b3f09dad8878fcfe4a8c14fa959211b0968a6c30cbd0afa6d865ea86126a8b4ad4596d23173f5bc2431a8d18f15fc6d6d2e9b84ac5a33d)))
(br 132
(br 141
(k 6 8 0x50cacc544ff0694b142b562163438a8bd09768ac52162da4041b16fabd9eb7418b7f53eb231d9a18a952c58723)
(br 173
(k 8 12 0x1a2c54d85a72e9bafac4b482c4ce43a6ebf672ce18b5f4467add2a656565cd99baa8ac8b2c56ce9baf9551375f6ed0c2b49d4d97a06d30526455163da7d9a2622857a3d983095c1d3c94ce536b105ec858a2f42894f3aa6d62d54b8a6b34888c50d69322d7b3d6e894b0c3154e619ec1754fb362a8b15f29b154a97157e4216dac9d406c7f68d7c2d35f5698b2958a6d93370c529d9a12ea767eb20b13bd658633411b35668b117d3c2c59a6517a5a45ea3562d1498cd05ea9da359068af6b20a7a35829f668bd01868b8368a5d62932b2c335827d9a58dd4538d158d64f723)
(k 8 11 0x4541ad8a5345895f53527ab192a6a9e2b370af9bb838a8af952dd9e8cd0c62aa8357d47152be2f67add4b6860dd8894d243535ea9c3259b29252af8c8b36862dc94d443f80bcfea3298a335d7f07159ba2c57d0e9681c6beb10b7673770612e2c425d632916251c56be4f5bb83c588ad6454d2e59c56a9f3769028e2b9b4badf5f0c56a8a345592dd27a457372da1837706afaeac5032451c8e0ebf1509f29d9222ac9c1ca48a853b2652314a7374589bb3da98c53753d19262ca42aeb194a9a28cb1afc57078b0f66e80fec9c1d7d4d8adee6e9b)))
(br 110
(br 136
(k 7 12 0xbd3042e67a2b6b90bd498d64dccea2a71369a8a327735060cd676102ac8f2c1326be9b9982f4f261d6c1d52227e8760a6ea2b10b1ba8524f2b1608b12b67f16a081a4b04c958a6ebe136adcf41629b55eb73f0cdb489b6497b2bf5b5ccdea31526e0c3589dcb1aa222eb1a489f25cc35ccf6b64f41ad3e6927e5c65aa39d82c6bf5122e9db042056913b2b75f60d2562691493191558b2536c5)
(k 8 12 0x28d925451b9ea9c60ea228e62c5123a88978d8c501f8c1a950f5154b2457c43caa87a895f99b0536b100ea8b9e6f69b6182f4f2a4cec45c1b5373b3cd658a186bd975ad9fc5887f6a965247595ed4451853af517431595e89da8d63315c8a1d64314348f29bacac4079a7af6b20c35ea343c88bc3c43c8a43e935f3ba6d63391596a88d6686549226d1b4958d0582114165722e35153d04a48adcfea20cd5c9635bcb9dc33636618a1a9c53a1c53b351650d7b14353ced474f1464585183fd059a8ba1ab443d5f56818b3b3ca9eb24ecad133ac933afb0d46077ae97540cc46a93345d3b3b8afe5d7540d244889715ba4949c2d7cee524afd05033f58a6d9315))
(br 136
(k 8 12 0xa917aa126c57c979dcb50f10fad85292ea19d896a7b3b518af8759b84ed2e71276a596ccc4dc96c858364d4536b116205ccf6772d2b68b97b27a5ed6e6f513f8a312d5cabe45d37a89fc60a4d1a4dc8b186498b0a7b373d9175b1929eced6e09757e772d27a284b1b4cdc4b562c94dc5427a411deb612f2d14f96a8e764f4a1099a769754cb4235224fc52cb552c94db141ec6b6285a9ec7f12ac55b86296e7b539150735b85e9e44a4bdada76b14bcdd2643c66ca45bc55164545b98a2956212ac50793691a9fac52f3718a455622537518ac152c3c316421625d8ab2426eb19488d47592266b7262b1193153c8c56084dd6ea70c94ab144ba829b95b2b69bccebeb19fad536d1)
(k 8 12 0x9e93d8d8a527d164f58660d7b4ed467f149b399a336b2126284f3592c672c104ea841dd62adb8858ab502106acd0c142a366967564b38515a0ca56add9a20cadd7ecf7115a43c8356e9e162cdcba0682564a88f2a317256b344d851a6e7e3355a9d09b5b92d2849151b149d860cef5f0aa4ea942955a794dac692c915a5a80ff9ba086b1febe9b64a1e03fa76764ed23c1a5c5253a051afa2f399b81fcf2ad151077b6ce6be656829d64a6d6252426c1ed3687d6ebe91ce42de925cd067ad1062e1e7603fa2d5b3baf82b65b5b89ea6cc1afcee822bebd8c5add3e1e1625a97b5b85752f3b62e1c53efe5cb044d8cd26ef657d41add466f21))))))
(br 155
(br 138
(br 157
(br 77
(k 8 14 0x546b67f1e472949364f3051294e94925249a86ad1aa2535b56dd4bd86db6c44fea10fe3d929c19ee9709d58921445aab507b6888d6c8d94f8d16a9214c4a8c44988d1262969a623692ea2eb0590882a9622414a11ee9768d240da492a296c444fab60b2958b144a60a4a5ca235b21eedd06eb66ea4a58b054f8829213cde490d25aa262d90d93952e1834fa3dbb491b272ca562c1090a238944a921829f09fbfac6522d42c70705688286424170693112142bcc84f35b6a8b50633381b4cf05c1a4c828d3abf93105bae1cb62ca6d33d6cad87d1e4635aa0aa76cadc9891a4b622374d9ba87922c53b74d5518a53642eb3140b745693ad1588d10b15196dbf83fb45496aab6420f63153e345632915b212ca56c5d2b58a34521bacc45396e589452f6c48611aa79b6dd55b490225463fdb53196c460ac9)
(br 81
(k 8 12 0x1422ba9f589cb29116d91ba1ba8dba9164eb244a5626484293488a42636aae450d6a1b3435c8d5116d95b84e97b3db147bd7c2c4fe468b15b94c6a8dd648dd4a52d589ac355724a4975889692eb12d864ae51743c2a24276922347f6489d4b56a2be7f1ba6acd40fed54b983649ad721fc969aa7b1495894925ab96a9ad8b4f09add44bd45722e4c19ac53e5b8b8888d2d22deea7916e8b6ccf42752d9a864a37162bec9458b9175214c6c91726a8949fc8f25d626492e863641b58ab10c55392d0f24597b829ab753fb24761aab904b3766a6690562ac4a4abe364d562b24d6ad)
(k 8 14 0x143a39ee635ca942b60a90b245c9433191abd090b6572608469bb5128663648dd4d43766a4695d7aa70968dd9eae62294890b04b9a88d90dd6caf4a795ac124228488b759ab99a83060a7ba2432ac9829eeada1a7c908a529d0a3651a3544a8d5d190c85648ad1a26c992891126c992286d11b21ab8968994615126895ac9d190c324d9ad94e854d60ab7242284d93454a2943454b05608d55e8079a498594c1498b74dac51b2224f236652bd09d2b44e9c4fe0ed8ad15883651a3db14689b246af46c8a1b64a1b44e23744a51136b351a12394c158ab15383fb646e8feb11120a711508dd588dd15a8b50db2bd286a495129335a786f0d99a9ad5ac10c396c33158892b68605b48c14889119eb7458a5cd6c54f86ca3436562a10ad9494208b68e24284c2ac58a2c5a32918a50962d93293d162d13cc156e93)))
(br 173
(br 77
(br 97
(k 7 12 0x2c462a7ad5131589119095f111cca6b4d9eb64e5032a35cc4f26d60d622c67add2f61fc6ca2ce506c9e46ea147f4f9213651641ba8dd2521bb759ab64da4f44d3746b08d4f5b26d11a9ea54e5af8a89fc58afa3656e0ce7b0b693509b49e91a88a558b05)
(br 73
(k 7 10 0x1091e44e8a8c84513fa846a94e344d95292903536aa250c241fa4562c50955282da3c955885d62edd2a219f1596d4203e5b62c153ec1067508317065b0baa7cb62f0b64a87320da23f06c8976711b833699e0ab7)
(br 61
(k 7 11 0x4144a4469704eac5a2b52dc6e86d2742e93a5b4da7f688d5192d15b86e9a30f60dd46a86899d6e831aa5289d3041fdab675a8dd09e9fece7bb456231282b459f5bd7c9a83fafa9a26a88cc521828b70c188de428563098b858b442af952591a2af6d88c1652c5)
(k 8 14 0xb727cb12422dc56a7e0a1ba68a527306eb2509ca9fd62613945b9052c5bb110d20ce695285a9fc816a827f5f4a99c25cb5689fd62444a520a90b5494917144a8c85a2b1378508b16499c34562735b8284dd60993750fe1b2829ba5145c9e144a89fc86c54f951037b45623658220ad95b8b10ad3753ec11a2649626cadc8375068ab5920fed15282355ac937833b44955bd7c25c3e88bcf4527f5888bac52a294528b6d503e88bcf4523f3fac458a54de2556e13d84c5d294fb1407830a14f84fe5521648b4b4482b249f5a8d90689d5aa13c3e9e5b3211b2344ce4186a93a56b2517055b84d4a3710d13168e9ac1490d7c0b50bc158a274b52bab6e7da32907fba9296289712e6718a949a27f21e6c5b53d3c94757da29a85860ac507dbeadad194e0d624b))))
(br 69
(k 7 12 0x28456b0c84898b75b2bd1b24b8cd6eae4539751056c98235573350bd3060b434f9c4648a120ccd882dd55b43253355e8949926edd4cda0d722ea3319a336527b538d915add172294adafb25867f1b22b4d9829093667a414a8cf53e584ad948849616ccfc282d99ea95299aa34485aa294ba907216c86cab4d1648c114ad911256b246a8d9106895281995c296ea7b53b460ab7)
(br 61
(k 8 12 0x129253350fe9f0fed10e246b044f5aa285a2b710914e5b92958d8484cf4824242420eeaf619487f129c2a7a6d84ac4ca448a71622c56ea116253a5da2c51722c46eae66a5b8208972d8a11733536a345c9fcb7ba8b13dc12e8d1fcea23d425be7ebe37628494ac6c24267a4104b8925bac482a84da40994485024aa258ac306acd48d5c8afa9468882b4592a711223a7d8a19c688799099ad50896481e4865719a6768c156e83)
(br 53
(k 7 10 0x27c5440f8c4a248e67cfeb94f86cae427ccac553c8c2c4d95e8ad6094f2b43757b513883667a545babd46856962bd17b58a9c4483e258892b84898351334569f62a4c5c90517a3652add589a956860ab42a2dd4686ed458ab14983aaa28d091a8b1416d1a6291c092b9be8b9a89fd3ec3)
(k 8 13 0xbd0cd5ea9c3657a328cd44a7c416225cadc68868a12bd4b8336123ce7c5be1c2e465b099f2e5139b4f92c1727f52896538bd1b2c5252364d55eae53e13d6ce1c4867a3ce7d6f23042905b248888b6413f116ccf4d1528a5105ca895468dd1d50560e9e44a7d8206eddcae222d946a9c888a1468e26297ba78179fe7a2868d315129f5e9290fea11a2710d10cb092258a1708d828c52357a4a43091b05a1a9c376ea2f4e23f885169a1a9d8a9f58836542354d932d84888a16ccf4038b347d6cac60a0a290d84b150b456e9302bf3d6cc142223fb160a5447f6eac4af85f46891628d95ba852657c2c52a5ca34588bd57d727f01b56265be86e9cab1a8851212889aabd12644c1542c54b88d10ac52dc355727f060a551a4ccfe5b8bc6a83174f17172d53f91d3ec3)))))
(br 77
(br 189
(k 8 12 0x1ba1628f296931105d54231b160b090a558852a54b1ba8b730c4258a63067a4a960ad90da1bb09146c9ba849a8eb13dee2314d10e5cea7484a8206353b26ca0c6c91929f126b1a3ab458849a7d826185257153d943da874764b760b310dd20ad1498346bf0920a0c3afc1612234c388d545b60a5b51a4ed470620b7d09c6a8ba8f2b16e858c260a7ba3c5c2950f186756c89d031b55922dc5b986796cdd546199306738322e4c75a478d95284b8fc2892c9368dd5633318232482b45aa20b5d0a3dfe0ab69e41e5b2b6dd4da14982b4458a221626199c5d6bab69e60ad920a415a20b19cb46fad53e851dc4585635f0f214279bab54d5831d1ca328fab3c89360c155b21)
(br 197
(k 7 11 0x1ee6f19234496b254e6322e7bb0c322b141526063518194c705bbca54e12def432a2b289caaed91574e55b0527ad5af93911a222dd61d54c48b4a7f77596da5fc68ce6bf498b8d4d24556be366daad1b22af555460ac51052dcd2151be989b69c562d194e0c3669a5357d43c354c9abadf120504c6c95184a6936524d6375a18bbd3557222dd222d512115ab1948a311b3da6b66db33)
(k 8 13 0x19258a9c3568e7b9bc6296a08641c170218a649fd4a3de7e9f20a5a8c529488b456254451dd41927fafe4e8e32458dc4314688fd624b59305539ec3c9115295fa39eec3051ca44f96527efe2dd470553864a8c64860ddd7f4fc168e7b9670c50fed158d1cf725828652b107fafafe28e94b14c12decf0549d0c27f296c8dd57c5048bd25aa325ba29db2b1081648a4b25aa6ca8eea5b42af6d948b6e7ebed92be60b5643332921b25d4525a26c9f60b6d2daa38d519305afab64229420aa162a7f0914952a7ed99a8415a349145568689936d2b60b21147a2ac228eeb0906898b05326da468b16ec462e0b5b0b64569cac108156aa2b6b2428db21866d2ae0ba7e0ac5082db4d25f4546436d58b465383)))
(k 8 13 0xb148458bdc3168e1eea1196c242453944d5a7917448c921258993bb0b750962354b132d845894e142b13fd3c761bab917232d842c60a21385355934f1865c884b34d5a8f5162a24d632457d8ad5292a88f2b11aa3587f178c91e49d20a45cd53f8bf093283c93a84b1513470f214592a7b9a8c588cd162dd16265b0a9e31450adda22c42c5ba334b132d843fa6b4f18a5bb4776163470dd336c22dda3d30d11a27f5bd9c1c48d6081e5ba68c15620bc7f5beeca60e2182dd4683cd8482d3d8ab135a4c2b6be43d29a884342431a9c15e0a935b8ad1864f456ca51b5f02ba92c2a24d194d44bb886234c9849092ee3491b2929adf0628c4156e1fcb751a4c4a6ee32546a73de868b))))
(br 136
(br 157
(br 77
(k 7 11 0x51551060c16a2c500dd49b058b5b29af7abcc420a8da88beadb051b33dabca4828ba8c5ad8d12b6c515962b04db05b68d50c49144fb658a18a976ad6e7b21060d44ba94aa719bafacf47629ca4f427d8a1b563476e84869ec54f41b5ba64d8b473ddab2d)
(k 8 12 0x14a1728d5e8989babd2e53e33468c156ed93dc374c14f86ea0b516485709796a342a6da376a261d639aa7d7a334b3c156ea704f476a5628c5234d55e83f912bd0f2d10892d9bb1d882e0444ca4d6c5588a13742a512c109e8aeb656c532b61fca65bdd897263051b2dd35af4608c12a417ad848c1448b741982e12c3e9735b153e304548dda886eb666abd0763585d2426bd9860922a52b635a7c56c5538d50d544a5a8d284968d160a621942da7ca2aa289adc156e9328e12d1616262d1cf73d93d55cab8f7b086ecf74f6728e51cdd9e951a7e1cababe2dca39ee65b082d4aea9a7e8c6ea9e3767b8b1d89aad44b5bab90d54494eb729837562c90d5325521bb510b4e1e8f2d58b1428f2d6eae4d6a3))
(br 173
(br 148
(k 7 15 0x61a94b56c90916d14389bac849093635b658a13ea157caba7f8966cf44f89eb144dad5b33503db36c29881b6121b5836d1211b6da212895ee144fd514849f49836ac4a735909334f61269706d27cf6cd209122136d4dd858a2f466adc3667f5f05ba2ec61379b2e24249bcda4eaf6d688abb153905ae65a258d3f62b667b05)
(br 152
(k 7 9 0x10510982b7453c7b9943de9a89628dd41526395051623160add4ddec3168a2c5055e84fd8255cb16cdd5bb3526a7ba0a4144b8f635b0ee641482b0c72a0a5ed8512314628c3729b462982dd4d9752c458b94498b7a2c15a36d)
(k 8 13 0x2c6135f334a7a1235af58b450c56a8976ccd4345625b4bd08b5b87d4db45b222497192848648ab754252e34449a6d826d11212697848d6bd06534526cd62c1409b588a94258b5f688a9b142dea6bd0f2b50512658a31445aa57a976c82735f4dac44b972c56acf4669ba3743459ab730c415a23567a6ea6d621356e96e9320a6eb0c1356eaf526414dd619ac27dba2e4529bac302f6a28982ade7a8b6c87b0f6950f63290544a7c107bb2d82b3596e93151424334f905375262a458a3ca8a7cd616a36c14f6c327aa2a4220a9ec84ce337459f9216081552260c16a20919eac4a984a6d8b17)))
(k 8 16 0x45c262a38294f9ad1c4875610566c86a237531484c113153d4709a3b14f70dd9689fcf5216c9ee335051b2669ca1828d08d68912b782e0e528b082a4ca7366ca18b2da884146158b17b3cb68e3746e8a55d65a25a6eeaea2c5262d92ca1bb5196a9ca883dac40f64f47847a86ea6c54ac5968588ac9158b2dc9d1c96bdee608da8b1455d3f82ca4514528d936c16db21c186aa634505d67f61628c57295f0a8a655f4ad65bb2d9986358a5a8dd9ccf44e67b330a89836d82a7b2113f3942da8d608b3abf3d9fc17072915218d4e7b852858a0b8d49b14a8a7aa7a98b6a7ad508bd4eda566a2dd99cb7161bab128a536a2c51ca829051b2394ab9346c9b6eac5a68a6b642c673474cdbb311350a51b5b305b6c86f69b)))
(br 132
(br 148
(k 8 13 0x15718b3f20ac10b0d5e0a9fe0c66860b36aa7289e8b768cfc2355a68b060a4fce51579fc144fe0b434de2c2b66a28427cc3162d14bcf58a32418a891ee7a9f6695d4e4586ba9c9fc18a4b26f57211a21a2b11623152626e86adca856ac2c53451a3167b57136b084da358a2c5a25867ad982d6c1a2c50aa4f58a09fc4cf66acd5084f66abd1612867a312b168b14e54b92d6482b489c2b14d1056d0d926885d08325a7d8a09f62ac4f650ca1b15135b2c256846adda23369b62b049e9466ccfcbe85c577bad0c27d8b35568bed85575ecc60b4b)
(br 145
(k 7 10 0x28c5d60ab116162a9cf71723157a3dcaab153e2f5350fe68b154e20ad108d5e8aaa34d6d91055ed554f847d3cadba854e4305516c2c5498c51627b994629ee89172394c5589ec628f73153e1ba55e0ac5479ad875b)
(k 8 13 0x4b505c9d1ca38c528f05a9cc4305378b0a3b060a20b473ddec9a8a9b060a1559adfea29e9350d14b8577713d62da45ea5b3110598d868f4b27a25d0518362d566a26a565354b992c50aea5d8ad52da3457a1eca389b3d92f560b14db44589822c458d74f6c5a9c16ea1b22f43d897ab14e0a1b6ab5375362c16c35b0c36e898c1420a9b98898dd6b7474f5621a347054b74b9a86ba8416fe3d2a375bdcc68e9b27a26cb0b768f4b1124d4dd0febda43054993d2b48293f4f8dd4151f6161935337450308f6b13f95248583750829b55a54d85375b6289e9120acd69305f508bd4f83757a9f35b0c5b8bd13f82add260b93fd6d8620a89518b70a3cf53e930a1498531fd3ec328cb61ba9328cb089fadb0cd74b15f2de7a29acd2929ec14dda58a127a4d55a9fada2db317)))
(br 130
(br 144
(br 98
(k 8 13 0x98a4d5b17a56e6456d7a66d444984da4ea6c102b52731a98c1c19b233466d44a89b29bbd896a8f31a595332ba30c1ca9ac3592d98a8c4b6629b9d95113616d575367919b5125eac334f61f43c982ad4dd4eb761147ae8d1106bd0f7ab192325a2264c9aed4eb61e44b92c1a2d91e6b753035a63610aa96e14ca32412d627956a8e761742a67913ed9ad99528e526d16aa98b14b81e6b75328d4a54d835d12e36850a9461cc4f260ab460992948a354c98cee8f2d4ddd43c8589ad262a6a7097a8d1cbba62a30c1c294798a4e9615a3b0ad3c8b1989ac2dc65b095a25c5e9e466b05a225c2f4f32311256b04d6939d87b354c5a96b10f6518a751eeea507951d5a544a8d1e5b3109fac9b22c450912b0ada9f948a5252b2db42b3294486f18c933ccb4ad0f8932a26ca9caea5b47a9b05377f)
(k 7 12 0x1f4f2c930460d453507d68856d31bab44f26095b2b660a6ebe9a9310a56499b490b64b8fe5b936d1a8ac42b656cfea1b095a16e4da8461edaad6485e8bd53d4449a962ebabadadc6085d4c36d5754a5fd5a9b68ca45754a5b8a8b0c51953609615ed552a2dc5554a9b04ddd54a30f29153b0d6cdb6d162cd50829d7b5115b49916b70a5588b1b68b13ea6da2d9))
(br 145
(k 8 13 0x2621ac98a8d6253d44f71b218a5bd44a88a8a7d7a13f3d16168a356ed92a24e51a9eac45b8c5ca8948bd1ac149929252c105d5514999489469519eb658618a071a8a7db2bd01954e8d316586f69f5e88d252cd31562151389848d60a4c2a2d94f95a4f48d23d62c3358c5252b712962b243356e4a5624c4c54a58293192314f798a52c33dd6ca8863557b0b34c684d55d62d86aec194894b046285356ec218b952528dabd45a226abd2dc6296f492c2af8629aec6abca45885eca6ad96c589ad1a5867b516c95762c1b375abb1653066b1562544c5649ad473b)
(k 8 16 0x59c326ff3b09b6493b58d453d03056ea8e0c9bc5849b0449a63579d95116b754e49c8d625f0777186bb8b3afea70b745e0f0ac114e26b7560aa331a586d2c75d127570da6888d4ddd42f526182b14d81eeef85306935be244eeea1273b1379babdb426dbfd589dca844b14d146d46b7290a8951a3ab69b28e4b41369d50d4662c92b6499514db458a4e5310c12d8ad8bcf6b7296adb0c31662a32722a251e5ac598854cde4ed3f472622969351649a29b5889e93d5ba4c2251a27f619eb0c4f9626b17a5b862c0da8d2fe1e7eb74995b618895185888d16f3d4fa4c3f926c328cb62a29f0dd61ac4a335d2c306c22f67a07944d34c15b8a551cec16f49448a1b08ada72a5089376c2bd07920d12b79ea2db317)))
(k 0 0 0x0)))))
(br 152
(br 130
(br 98
(br 77
(k 8 15 0x51cfc4f82791cf7471478883d28e838bd4c146ce23aa52c72ea993e107671920a4dd58e5c960fc9f54d4e32458d4c4b16a2da7e8e1675fe2a8e96cb296558c3d274323a24c30cff778a890895a8d1e2e09914d5760c744b9472584fd1cc628f9326b0f49c56877b024ea31da185349d0a6c18ed4424ca7bfca61f4b1263375728e5a98726b9babc5442484a44c16ec467e2d39b4f449868a4cc909756ac49fcdc568643c27cc750d1c5d55a06fc3d4e9b2127a3053b51083488995acfe2f5b0c1242c9b291115b608c18a8c188e248b8b5888953462ac934856c305263fe24de4a4794ba9412f898a84d0f32d90b24f61ac6ee6c324aa608d78752d3e454c12a33d22e2cab69e64211c408f2a78aab426517608a4cfca79e62add2421b54e324994acb5633b)
(br 157
(k 7 10 0x2f532376c2b1274224bc97a7958cb42493f488528d38968834a7c3ca934f22563150973682657b514885b95ba9a842657a53e5ab13cc843c8b6a98d153cf62243d9e56e0951ecb4ad099a7b756218536a856915b2912a894fb0429c538ddb29ad92544484ee5d4da7924229cdb2d589150f74713e374b65316564853cb5626ba781b562972ca25a6d58c3e86a3)
(k 8 13 0x147470076931af2f51abc8c3254e1b4ad12e0f22bd24ee4fd094b4dab151848ac4a8a7e5459791a8d8651c96828d4f770a28be5ea214ecbcb496d469e0d797abc8c29c83a78a7b9cfcf76b17a2556e2b8d205acfd9f0de6d234f8c116f65142849829f1a25a4354457a6e9154267ab149827c934883be5d2f3f2a284c8d8627c91a9c0ad91b053e31c489233c93f2aea8c8d2f972477b58a4c13e5b9f849ac646c33595713a5867b152b284c445b9af2f62de1d2661c5cb4aa22dc43ab951242849b477618a6c842770ea7d443473e212ddddd5d27233dd6c25aa32d63a066c969f5ea0c63d3e930a3a8c7686183511825aca4536a3218786eac21aca7b5d44183692fa53c26537f1a21d83f92c7b6197707b2d592c3ac89d14d3cc84be856ca53ecd8bfaaf7b2df12c12af0949d6e474b)))
(br 100
(k 8 12 0xb2dec8ed44cd9374309dc5d7b50d361fc4aadc11349b793a29cdd3f84b6928538a8c3749da484ab049d8ea6ea2b115b4ec9da6eda2d241af444a76a2162ad15a9d2a31da1ca4b5a2e9d853a2c37562a338844af41636f0c6a7879494ba8c4b853d9428d4f1d878a715a7fcda2e8605b17a83adcfc1574fc85b2e6c20f3687dad17430a1dbe1e2b6d190c276b68545ced6e2a3472ce5fd675388e8fc9fa38b48adbad5c56d9c974305d4ff77a7863a390f10e970ddcd92c608ea27c51c754e63a1dec5891714325e6cc35683f8f625a053a4194304ba18b130f3aad0c34e94e1e562dda4d6c2b6ca2c58548458b46ea56d652b42b54e10f569e562dda4ced3715)
(k 8 13 0x56d4b4d8ad9fe46b10c6474e24d5865351547536c1115024e47513f94b4fd174dac586022e87153fc243f8a89fd86b15e8b12eb1513958c7416d3e3184fc55174309daeb15ac933350f723a8aa9d3e22e8ed1c22e8e9ef69369e48b90fa1ce445cdaa8a65629b60b7458858516a75e8ad95b588a5af5067f0932d8878febd45a9e8607b9bd2653b048aa7a4f51d4494394ad42563a394953688794e7912a6f5691d242bdab49de1412a4904bcda76ad8ad0d2e1244fcdb3d4756ab14d91d09b9eac4a8a12126bd6081ed4f3f143ada6d6b290830bd5252941d6e7e22c8ea6cad8bd477368316b458cdd6d370fa185d529526b61e7365b02eb17c3d6d370f9dc556ed1)))
(br 114
(k 6 9 0x2769758cb45c89b2e4c558b74186b514b4db758211b419169f09712f1b5ab0d7248c255860e2754dad43a90edd58c74a68a6a3ab5a084ed526189b58b165b11)
(br 132
(k 8 12 0x2f4b10b1568a5a0c20d7a484aa97f94d2e6ac591b6445d469092912936ac6d212e4a8ad51dd48d965adc864648c276fea1ca69615a45d6b52d8b4796828d8a4d94f8d92d0574bb9156d0687750968db172f4c52d85698a9b378b5a8ca097a9541d9e2ac91511162f637436c9172f62a3248bc458a0a7b16d7235184d94e26c8aa36a74391551b241a54e4aaf6ce29ad90c5adaa323a582558b1122228e9f22c5484f8d77d62d6e2e054a5d8a53d4c8b18ac38daf67add)
(br 110
(br 138
(br 88
(k 8 12 0xe207f9e96d7a62d6c6c8e229e7962cec1aed60a1c3e9e7104bdd69ec59da8c8daa2041ada36bd11f1762b0c99a3656e2e0d2c59d838b046f4f88745c8d959609a50266c62cec45eb6183959dae6081608d34936448b27365b18666d0e9da5e7e5ecacb144ee666288b5d22e29f0f9dd244ee9213b99d754960a7c1d6b28e8c1a483ad64618ad64d241762ec5ad8194356498b6910e8b8c9316770fbaa045ecea8b917629b4f29b)
(k 8 11 0x4db0416b3ae553b5ca8c222c56c91d26b115ccf43658a136d95a88b2222e711349029b6089ea2c43a76a35cd649a8888c527ed951d653db88add641b25cc46b73d8bb0c287396084127c9aab5b210ea7b38364836126a20a7650d174fac85f51da191d30e6ad911d27d1613e6b61ae67abd15a4d89b0f89b8889dab4ee2864d89b3ae5451d8b711434ba1f3b51843cfe41a9c4755a2b52a9b1432864da1f2ab8a76a3b38358f77316b3f853cee864ed8b4f15d5c54612a632ea5069f3b53a6eb2c9))
(br 136
(k 7 12 0xd931c6cb0c5ccc95393b58b044cc9c93b60d756210f61dd458c6c57562c16cdec5d4c1588b19e8534adc5d8630d7a9523619b9fdf6b61274f26e76b116fa9887aeb7f9d827f7d5aa655d13fbedd6b73d6ccd4588b923699ba845c994dac58227e8dd555909f36aae1a443f4b4f34aabdce9a51eab7527ea309999eea1266197d9ad6e7e30e373d6c826462324daa32765eac4215920f76b46da54ca565ac5)
(br 108
(k 8 12 0xb50c33a932a30ea4d4b54cac49fa868724628ee6a78b8aeeb10854b951b98b187d0c152b1ba85d4f371acccd377b1974ccb9cfea217b3d6281de92c53d93d29e87d442e2a5304c9be88787d0d176b08353854b25360de9b58831426451a8af506a726c479324db0e7b1b26a1e73211735ba843a6d820d9d3e6b759f94f22cc30f661a6e3629e8b5ac5685edd571a7a4e865ce8e26cc517a1b53626cab75087dc536c1998caeec21ef62f53f73135438991572a159299e4a190649a1d7b4fa882c5536d162314314f232af533510bd5688ddcc29e377f4ccd4272bd498bd17a93d98b3a0c8bb5d0e7b4b)
(k 8 11 0x159136255534b04b5174317a42d44fe13d45af55252cbd4cd8226c5459b4dd0c54a964dccd92a7135205860f2bd548851aea21e4a3968a30a34a97a7909fa59590962664b4cd2d36136546969951aa59252d82c5054a644cb049a98abda58296a27f17a2656ac561809954b14d76b1511e5322d72a25b33b8d2d464b48b81e47aa89a596a658aa90da2652a25a9962ad450f2a4fea218b3312b514c90f8bb0536b1))))
(k 8 13 0x6267e29c62a5636b71154756e9b0b75ad04628bd5062a5891d0835b91d4dc56cec90b7ad93b4585acf45d4da4ee7b152671d4dc3c3163a23a9aaf44ee7ac587858887323538dc741e51b4ddec8e89943e7ac52364ee1e43d3f46e7b355a852db4c51599fa764fd3bc38adcfcadc6d06b7026a145b9754a09b58d255a15b27e8da0f2eb72e6419828dd0c56e7b355ad04b68bd2b56e2552128d8a13b25549baab4b723a25d5b43a089de1c2c6ce2f6b31b17a1629b12ea356dd6d2c908edc4c51714dcd69e3149e9823375b2e37bbaa6e665045ea4c2c50e9b19252a2e5651d5ea2e86314bd2dc53e6a17b7530686b10b1ba8b19e890d94596869aac55a9b0ad159a1af6ca296828b9dc3e2ad9)))))
(br 136
(k 8 14 0x19a27d2246b646eca660d361166b26efe0c3e25b28fadcecae81ac489b53ed99f8b0dbcc3d6e7717136334c52645a99ab10c3ada76d9ba89aabf5b26e7e57c9b1625c9390c29cac45e962d92b69dae4aa1635f3cdd49a95b5ad35b9abf3f8accc30ea257e7e54c1b2b562cfcb9adaa8ccd3657d51067b9abe30cc3906a362cfed71d2d627e5e559999ac25ea210fc4e2d473b628afcfc6294e9f8b124e2f530b1ac8c54cccc06d58a249962ced372d0d95397241986162c34d97f53c20d4e082a9d06add9c41d3cfe162c34debc1b2a75e98e4ddcea22d4bd2c458973150b92f5060bd41a9c45b0f0e26ee6d99a851ca6ada5c31909162894ba6c0ae3646ca64c6a75e82454ed952a0d8b1b)
(br 132
(k 6 10 0xa1546a68353af45ecb428d8a5ad4b18a22d4f1b5e8b918a2df1b53862a6552bd17a2d6b90b9a4b0cb5a96bd9f8a9a0cc38d946a231c52e8650ca2b930e831d)
(k 8 14 0x8d08bb5861d6c8bacaf4af91a664afd2461af4fed50b5c55433f9521e4a90a53f95261a88296a33c9fd631d2965449cb1c2a28353af429e7f28a6ac38d85393e54526bd15b3f893099a7abe7fa88a8d6e6ac31225293f286b2294186a54c84ea969a510d8a969a144654ca46a2c591941414a092382b0c2b69d9169f48af4163c0dfe76ad91ba089ad6d1b3f8a315bafa6ac3468afce536b18a8a92365343ca6536a50794e54ab9042914a5a47494c97223c46cfe1153771012a648582d254ac303c9266ba581ae973f4581e4d74b2ceb58ae1e4c71b0c53ca4c0f34b9fa2d4e2d623c6ba5a7d86bd2a2116b92891b13545ab45191b2a34b4d91b30b1c46c825184fa1d16b9528b5136a48b29aa95874108d618f613ecd1321e572a309cdd5513f835a3cb3aa27746b0e968d846ce4af865a5a644d5326d4dac63ad9))))))))
(br 97
(br 141
(br 128
(br 164
(k 8 16 0xc90a8a6d920fe9b25a56e5ed982a945db54528ee508366a69b14d4b60a774a84892ea54fb1452eb64146e9424146cb754a83cb8835b4a5a0b5120a6ad0c56ea385105c18dd416cf97449514850514bc4887d4d47bf8c39154858b8920b51ad95ba1ea4648b76e8c5272dd60d6243e4282e5d364144153ec50b1998a1c1672ddb0905354dd1ba9b20a2a6a56494b6ad443750fa9ade7b171aa099c5ab6a53f852a2a6ab2e891bb61a18d505d4e9b22faa8a55baab2ec2b64e5763fc15b228e52cff1d415920fe4eb25aa2967f2243fcb49d29a186721e48290f3c99c8798532d96ea9536374a6976d58cb1c6c82645d55b64106d9208a890c4e9fd36c95284db25191371d12a5066294921119a79e46969e95a6cb58aa91620addf536b182844aa556e5)
(br 108
(k 8 12 0x4da942969b52b74ad8a52ed370509e912c9528529fd1982852cfea5232ab6ed9cb08a0d1450e83154a915045577529fe87059c86ea5662192a51324c4bab5143a0c5417422cbb7129655a568620c775bb74a9a8652d438ec167b1713613da8a6c3e936a9649712a452895a8a32c914f554a8d2e631d5a95305ba96df4f29b390536b69b4a82b7535da6d4b2f8294d10f9796129e992c20ba9b561a9e269f4d96a9452cc98e82e69f4d96cc58b21)
(br 136
(k 7 12 0x9b62d7f0dd9e93d4a96347105609aa6e80e27f4bad4d5374674f06a9ba833f8dd0dd94e6c6eaae8f6727a59d06548d537482863448fe971770f4dd4c5b8dd9e84f72e8398939a385ab7465d413752a2ad6216edd9ecc6b62825861e951ba8aac42ee2a6dfaf0ddadaae823761f3d99c5c6284daae825b60a5844b9574f3142ad621fd3354db65ae5)
(br 150
(k 8 13 0x1128310525226ad553a794316a83b3eac9e951a9ccc0d29d296ba93d52cb6b5ae8b51772ae86a5b3d1c296a9d3ca1d9f5616b4b54ca5d9e8e99b04a1aba50d19b395150e660ee990313c92aa53fb7429e9b13d184416ee30d3d3653d5351529195444fd3c1ff2767099a8a324d5a8a59362a361b396d20b51a7a94a38fe0ec531531dcfe9ba784fd4519c5ad58228e6314a4ba7cb0a336720aa68c925c14d2eb54f91d0ee1dd4b291921370f528334bd35534f62c84468fe998b89dd6a628b10a64cd36a7d044dc16da16936dc553177b08b0aee8325e9f9b28a5ad2e86e5)
(k 7 9 0x354dd09b6a89ea0a9b6ed4c32edd3b8b1448b14153629b1513626d6ed52861b5434d96edd9ec5c2333d6a82e887d3c9b36d358b212868c9522a45da6ea6273050aed50a9a6b14a193dada5251c579cb762e192a51830527a5353d3ab54828a9174a79366da6b164365)))))
(br 140
(k 8 12 0xa3a842747f4f8572c45269e7f639490ada49fc9187f4b82c4fe9792828522bb1fd06bd62c142857a24242d24bd07954c44274995ec15762a42e4a2a0e7e204a144692bd0b2a5d7a2f60b21628634fc2933f82b1c5ad599f81e5433d41692bd8ab545252f20a7f8a882d742b4b934d2416a993ccb53a1722265e82c54c504ff065712347025c8f1e12d0fb394b3b9fd1e1fd2eb15eb74aa9060ba839e8a3aadba4be0a156dd050a3577052a40ba919e8c597891a7c91a760a22a8f58af69224620f0e20a83bb8cc4d8a4d9d56a58a5d345496a4fca4af8308f20d7abb27a8a85aac65297d1e7e14c15c4a33a0c5ed0ccbcbc0aba1a3d7ab113a1d8ce2ac9d5e860d0d3f059a89f9f49ea0a96ad42925ca7e9ac511e28f2d44820a255251c20f076729a919838b4faf642d9)
(br 146
(k 7 11 0x3cd25933d12112162a85930918a3245ec24f214248cef15060a34c54b88bd0c972528d3162abd58b7416f49244a1648ada84bd948c15d8bd27a63b256252454d767904bd2642b113e5893d27d4212e9f2b44bac4369ba4ba857b091224b6424b53ec962c14287299182f6b625277a1c8e920ab98ac49898aa1ae65ae5)
(br 152
(k 8 15 0x152832d443d2d9e97ac51176494197c542ad7226b0f5e82562ec962825b174ab148edec5890f4acd56a0b72f4b6aae7f550a185ba0c4ab16b7179ed04a1cb62ad904798a21e91d0c973faf562052a0ea73d04da94f2c70a8a0c0ff3d41a94f20fe8f58af5b2175adcd52f0adc5c27f755adbe6a950a56ca5e1852d0fe5bc27f75b08839ec5d6ad94ab1443cab8b87f3157ab1888c936426cab8b84b9fd7a04b52e773faf456d3655c5eeab106cd6e6a2ff3350c0bac5998bbb178626bc326ac993f0e55d6e2f3d04baf6b72f8ab741414ca858a26b2309ad0e7b0f5e99713656d6c949529094143e2f3d27e4f62f156490f0cbd6d7a2436541844d961e44592c5455aa59ca18ee0cc9b4acf41b29bad8fec70fe12ea162af5bb090adc864623ba9152aba4854957418883a956b116a9993388aa65ae5)
(k 8 13 0x11515162a645596f50e0a2d45a8ec5a956294b51ddbe22d902454ac52b91d18a3156a3cc466656ccbaa6999091352ec46b6c5e18adc16460b1c5b644d54a56d6f051b22858b09a59111071514ad9192286ab296a9a8688a95b25d2224e84e6869aa942254a20d32b76cc15164b43f915cb91562d24b09355053982b645063b0915b2c56e175adb666a2a70f14a0d2d95aa0d8b114ac5c4b4a18c94452a891727f8a905143094e8889358290544536a503da542ea66839a94323a83468670f653d0a4f4daadb2c70f26c962084a2375525575b22333054e22a56c848ceeb3905a9ce511589fea2455290b18e8b09fcab07f47ac60ad91058a89faadb309a182d5631122a48e0a0834cad622d99a91d1430930652d438b909446a70f48c20a22622d9222915295142542831334b42867f15888a184a5d8abd)))))
(br 145
(br 93
(br 114
(k 4 5 0x54c2f4cf3f494a9a0b31)
(br 108
(k 8 12 0x2f4254bd9f8468c5256ea90d84adcf62f1513d629352f8316c29ec5cfe544890fe95079379063fb157b054c4235053d86b1b44089e17c8325a7f4aad53204f4c8d68d02360a5653295b9ad5462f4950ce8d08d9e9050e28ba54cb355588d0fa991564183f906995a9041333d28c95a893d28e52651021514867f4d8e85d27e6b5ea25530d0c58b85aa8e1a14641ad408935a0e7ec5548a10a120e0a8d638b9a4c4f49fc8506a906f44aad7b19)
(k 7 12 0x8984a542c31508f3c823ec2799ba3321508912b64c51222522ad2a654cde41837a451ea184af46085ccfb510832d6a2bd12ac18292d20aa0b043157209697aa6d44828354c8428ea227f7390a2b1986844a543c88941aa463823522ad5ec5458c4f45cd6113534949fc65065ed9d2c2bdd266e4fca9cc49fcdc9fc66e75121a31d2622449ab69208941aa44c58a2251aad5ed6e12d5)))
(br 85
(k 8 13 0x56c8cc1446842cc552e50273195ea449d9ea522f42c69fa457b190bd8cdce2a45491214464436331548af72e2c50904e963490bd849ad1b15ad93523666dd17a4a89e45c2f4a98c88911319bdcfcbe041632bdcfc3b7d12f41632751054367e2a50db5919bdd453e0bea8a3531051a7d12244719a848ac3350894fd451a1125f54c3420a713753e20aa5cfc54a7d0627c28d3edd05f468339d5222453ebd5cc67564dc829ba98c249b8a106b8bcdd1b152122f9353a895486a30dad89b9619ac54909215c946297290a340d44a5a5e719a93d4a44fa7a5192b51468214d6831214192a4112a6504f9ad7a5463a8954c3666d9)
(br 165
(br 134
(k 8 13 0x4a41b3059692d9084b53ec50aa27da996b64b6832a26c8a8a7ca39489092d12d06d99ee2c10594a7ebab657f41814682d24956ca346ca52dd109629292c33f6ca0f16930536a33f6293d604169a8cf69a2a2c6e1ec33f6c93d149bbdd49fd865212d64b143b93ed51463b8b5cb53e353515867ed9a782c36b4d65a9f062cc65b3d1354b53f29bf9acbbafe1fca8a0f165fc177a8852a537796a7d078b2d9a75dc1344984d6cdd6ef4f0c13b96d1b3351356c8a92756f774fdfcd73318a6c81ad7a94b145cb661213cbe9743045352b516c96c2dcdd3b860dfc135296cdd53e1b3778b9ae675b)
(k 8 14 0x146a2d92fe9accc6480b73fc589f96e869300a2a34fd44b79fa2ebf9adb2adc1426b4f1b33d4cc1532d3ab963a4d55126b293dc728bd4f8771429f1ad5a31521b0d6e121499093ea1b153d4a450d62f712129f35ab862c857a084b17520fe62ea496ad53e935b82cc49e91750db2316d99088bd0ca181d497436cd95518491722e77162c70d5416922f9ba2f4a953c54b1c20b3f53d7f6ca7d0615f8bc24afb8f3fa196c5261213ec56a85ec25ba5fca49516ee2c4f952832120bdb8c167f436c92d2613d5b89493f62a7ea3490b0d46926a827eb1a8a45babd1213b882d25214f93d8b8a6b143742756f494fc167ed91056c8bd13eb5b667f4f27a84dfcd719))
(br 173
(br 45
(k 8 13 0x6482df0f176c9610d99a93d27ad9909ca9f0b72437b2424d67b876cc5e6e4bd3d22edd05e9dd62e592c541637b8b8f724218abdc2a24c09174870eabd853e0b1b99941213dd3ec5ab890b14f7bd9dc6a9ca899883df0a650c74b8c53dd3e7792c24366a24e70e584d39094a85857a93c3c5c143612261213594b75821128d4f5b29f9b81dca162963099289e9bab1162f714d2f4f20975093ebd84b1663050b75458a2dc4fa9b5118e66d3f870774bdedb22f4d92245ee158712162aa61225ca531c929210a2c15baa29f1b24b921529594f5214fe1c52dee2a554a0cbc25db3210d954a7b170b76ca529093d1b321a88d92832f1b32160a7e670d)
(br 53
(k 8 13 0x62962852424c6126eaf4830dd4991e03e9332893568195b30d10d6ea3c9f7b086886a364b15212c556909125398bdb1c1562314c1092af51a06ebd62ac4a949890c14366ab0d5b9dc1babd4784dd631516224d5b093993118a3652709090ab4478d949ac66f15bd864ab449a4ab11759bc26c61b337041b667b0d99c5c829ca314b76e92515237666496f6218e60b93064a8d08aade0ac922edd3fd24ee18273498849fc84a34e50e631662928d560c141441dd8a918489ac5582dd5e9151352de2a2c73d2f64f4e6bd82cdc2f58b31192c3b56544b73997d426c61dc2e3975bcbd212a22756f3d99c35b29f)
(k 7 10 0x728e524b09a992563e7c5b8e59298f57242638b512ab72788490963c973fab08f5a8c70ec50a3c82a428b98e93588815b9cc72a1a4258e3644f1739bc262f6324248462c245cc552a7287bc143156247c266245484ac2651ee3962a77928d909aeeeb213e4297c561b7b)))
(br 61
(k 8 13 0xe51b228e2a58c848649df1e1b30510964dce7ea33593d18a08db35331cff0d105909170b98d6a33b93f495314aeae1237490851a4e12375020abcc6e64fd73d5c252ac5a8849917408dd09351c158f19051a4c0be6b5196f979f851a4c90ad64d4a49ac9a11a6b9feac28c930a3469ae7f97bc88d146932a69f93160482cff577305aa8cb9a4c28d1a6b9fe5ea30d6c97355c1b2a34fe1a31e32931b24264a31e3212f4fd470d35eac27ec78c8a6d249fb661b978a81c60b3126244b05ef7b)
(k 8 12 0x354464eedd20c4de12356dd8ca7c266124647713ad50464feb13bb748ca0ca8a2a4249ec65b25f49ed45ba9f5ed24545b24144f5b23655213b055edce324dc3666f1599cfc4fb942c62f4a2b665f09146192ad192a32784be1264a8cee61c1d5513bd8d3f15cb8415bb292324fdba4b593151514549fc257a4fd1513f4bdbb09a49615453196b14264ee27a4169f3f4197b095648cbaff496e9dc82a9f3f51853f1253ea32d2fa4be325bc549e93da7cfd3ed9d59311926ea8c6ca832f18b2a29f6ccf6670d))))))
(br 153
(br 128
(br 77
(br 139
(k 8 12 0x10d3148a982dd22a14dba9b58a0ba3c96c41b1daa19c6aa2a228da792c5ba13b770dd2a23cb149e77044a8ea2374112474fb54f21e5825b0f2548c52aa374f2493b99ee6a121e0694e9751429d2e983156494b14a21e5d8ab24455bd2e93ea16289badc19d8e4fa85aa29a8a8b148dd42725116e6bd59422973949a74ad95ba1a6ac16ed246e8dd8a887b141e62ac91622a8a6decf2ddba851a7aa5a891505b1fe6e87ab29516f6eac58311)
(br 99
(k 8 15 0x1d4994548ea744465a18cab8ea944e8a59fd4a508a58784c9fc264ef2d1323ba85115ab044c65a60896a8e2a3642869315069968756cc353a28c36717210ba4b487854cb4bb2f37b213e91d3c99c0ba34cf65a4f6227f2428a89918d218e82a4eb2d869dd4a4544c92130c74aea1a625733138b90921264454ba753bcb49ec456ac91214456a242a144592d514a62e92b9a523172f4f65a354649ab491aa31cd62a1dcafaa32d031a64f225d46d925a265b3358e863354a529a9eaba246935129228ebb7b12fb992fbd8a3cdcd6222ac35d2cad86bb68ab296f72f16f2974f3ba8e1add)
(br 79
(k 7 11 0x6cb7496c54132dd1bb3d1572f9a93714b2d72c449e951098a656b2d0995a896d4696c14a8dd06cdcc955acb4be8218b6c9376e61336da5b065e4b496ae74712da8cddef0d27a9695666d4b18aa103bb053252b641832952cb56a534a925ab51155a94a7914a0f32d0f2d95ab059321)
(k 8 12 0xafae70d1153950d052cd65b213a9214c8953950d1922c351b989acb525a7c86bf9b04bb14c1115a49156c8dd5443196f87b0622959a81dee6a11ab49079182958aa3ad99086084ea8e2a326434914fbe8639b86ed45461bac197c444a8dd5449d5191516add1ba671ba9d0a6c3d2ac19791d182c990b661a26f1172dec9684b4c16ea663a5fe1e23a4b58a60cd45366a88e255232414a4d9692d6cad4324a5a88b529b4f96b1435592810d91525369ec59694924a62cb4d96492d132d95aa5642193210c9908b513c9ba8e3ad91ba28ea23749ba5583113365acb8c466e5b59512b71c5cb61b53))))
(br 85
(k 7 10 0x435115a9c48696a2552e4443ecb54aa906b888c79685461b2d12d9ac44e25449d46b741be224b5114fb948a94a25444d645fd5fd5cf62e2d52d0ca5f67add0cb7b9a93523a9d22e86a6ab526a8e8208cb3586a2edd38831c341789d86a7cb09ba13a89a584fa75519ec5d1a037a2483528894ec742554d3692e25b1144c3552d9)
(br 93
(k 6 9 0x4348305ba948d3062a62a841966a8694f0a562aa412a8349c36a608328dab1108d8698ad98b91529488b558f0f27a45d4653c8bc558a0c6a324214a831fd4c2948941c5db2b5)
(br 53
(k 7 10 0x54a92c739466d3e3dd3dbf8893129f9b8c70b76e92fbba7ee70d21a262c545c316428bc743065a3a862cb6fb0d64849c5c0755453f2d86a8dba0a949b1c6ea926cc5e1f4b0c59085bc5c2de1a2a58a77a485bc35156c84fc34589379ec5e2245497c346c93d4ec5c525118bac5bb5b)
(k 8 13 0x242242a1af9dc6ea4c4a8a2434ca434909b2753ba5c9087ba82c5182b78691522a4de43713a955504485926edcc3de1b37a692194a7c4dcb127add13dbadcd4220d41193614d49eb75b22a3414de2212b111ba2c521cdabe770b16ea4c1dc26b736ea6f754a8779083c974b74de7a9f1982d4c98a8b9cf429b7366f2ebbdd5ba7927c5c43462aa4fe63a2e5542a45620d8425d533d22e89121a88898bcdc3552e555ba25b1d2a3214fd3d0618a27aa13656b2127aa49211e5b317ad8b08d9af86ccf6ef17a1886973909dca88ea948a8b643765e37707358e80c13bad6e27525b4d18b2990a7c56f0a3767a2eabba7c2a377a1a0c629ba93b998b1839f2daba9836f106449753fa8777a482fa4c12aa5a88f2831ba544794181e6ea60d6cbaae6a1ddcee9f6cc5cb74b)))))
(br 114
(k 6 10 0x10d21a4dc4488883436961632d12596830499bdc84a8a7e6f114dad45289b9891d484112a99bc44de2e410b3154c343ec467e23ab90da1533744c453eab)
(br 110
(br 134
(k 8 11 0x364b71b2b516e182b73b9ac6c8c13256e9b12d13532c5db2ab1376ca222c2235126b5cd562a311129a883ba6f8b9fb65360d9b9cfcaf9dc53c4a995b2ab115275922f65ec3fa526f710ee9b8c94be2db29bbaa8c1dee64b5922ac96dc43ba6c29f518ea538b6c896b245d5564d4ab26e5ad94a89ca244e89d96b24253514fb046093523455a6d8e2a260c74b0937294f92d1129d8bb64d74b0a327c65d3ec52dee604fdf5b3352dc4485bc46e66bad98b56c3666abd96cbdab636541b99ae963646ccd5564b454c4a6934b5cd6ec11261734ccb58b1112a13c331d55652c60a23732e6a593d6e1dc3bd2cc5a5a9751b65372f)
(br 136
(k 8 12 0xd95b98a4be529f0de4b95d4d53e4d4831064f9faf4254b15ba6e1925f4b76cdd45ba6b3f9ec5c2c4a8a7d7a28d8e1374fd7a2de2eb126e16e79aca5e1fca88a8dcd375ea467a9fad9ac31d179e86ca36a222e5fd73097a7d17bed6db33d9aaac2a33d18a1ae6e1577b10655e5ca8cdeb29798b1446cd345a86b9ba646caae7b3f4f915132c50d6286eab10d7dcef627f15add640ff754a92d58cdc5cc5662a96b1442db7165649fc56b73d8b85184ab66b37b4940cc35d45b214b51b590f2842ac33a95b351c5cf58e9b)
(k 8 13 0x316bd13d6ca6c316625b4609b29f9b85aac45467a3893d46b65561469eb64609374bc98cf5b29f4dcfc52db335096ac53617a6cce69625ab12ae624e4d5941a5b667b1701dd6e4bd713aa533f4f860a5c60a7c4a51a4a58b3f5e84c6ea950774a93749ac41719fd85756ccf62e27b3718abd11ac70beb1409358dd62eb798862af64a272b93242e9625bb667b5b3583ab244fe7ad92b73509aa2e33ac6089b0d667f3d6ca3556018d8a8530410679aca6e2167ad99fa7c57e7a2933d5583aa146b27e77518a3285b260b1c4a86399d2d2db499e8bd9fc3243998a55820d60bb7524ca198a045d4508675f1752eb5b19dce627758c5d3715)))
(br 108
(br 134
(br 165
(k 7 11 0x12909725245f03ab408894884f98e6b4a6629d0ab2d4a20d65596a90d340753bad5462acd71d449292542d69b214bd44908bb5c44a8996295f23ee2c998cb45a89ad25212e85b11a4c9769b4a84a4da9f43c4fb24d6c1)
(k 8 11 0x173328ef1717a87993152c24d5829889fac25f88cb48a90a4544dcdd6a1499fc55922d462ccaab09b5a89b64cc41228d25593150c5996e62f7370c64a7173f0eb2d4da5eeaa31762258b558bb1529aaacba544262995aaec9a93f1071754aac9fa5a88a6d2a2bea891196aac2a58a5bb245d846ead56316ab8bc3cd73d0ada924d16a629c4305365bd55922d64fcbb5ae23730c9182b0ca45cc471218288dcd61b6e2e5a13749292a9e2c26d8f7387cbc5b8b6a3a994d8b52dc4a89555895add7d920b8ab6b5a8c44648c9208a9d6e7a12ac912abead537759b864a5488a52bead44a9114a56b8b2ec5493f5a93f4aaae5b21))
(k 8 11 0x156bd0bdb6c7413f96aa48bd456a15b8bd4425cfa1ad12a95ecf42a33d9f93d08d2d67abb8b85d8b5adcf49fb165dcb642c518e5ed6a5e896c5c56d92bdcfd8b3113fac93f27fab9e8b516a9f5b921242c72d4558c91d435aad8e90a5536193212825dc5cbd6280de954d89b31c8431412a79ba9829b90a7c94a3a07d2d8c69b4a8c52535b11aab11190a7a9b4f8c55ecfc27bbb508d623c47b14b75d8baa7a8d55c5e6f15))
(k 8 11 0x1394843262e3267a10ac9136a1176325373f172c190cdc26d8e136c9ba8c72e67a26c26e7e60cde43311498b85dcb52aac93f1772d9e866f162f5772d17b0f928ba8a99ecfc3258a5dc84314bb9f8bb9085daa7066327e35844aa576bd27a12128d42122952a592c54d8a34842252a544a8a25533d5dc5e6f1119290896b24d648496b253625b4b25b2113696c444862207f1d5529b09f98d2e5ac96289092d112c1a5a5d0f4992f054cf62f1109560c3c6265a485720b952c84a388ad5770d)))))
(br 85
(k 8 12 0xb12562b3f41405f96c3d8f0112a2549b8a88945422cbf0f80b641b3150c7095e89ac558e17a731b28b0b15e99c8a8636ca7e7edd0649b317828dd1ba5eca44e963258489eb749b8a8324d98bc14113056c92920a9ea6e94c5dbb0901758ea16e97a28463a6db20b133cfc2c4cf17af90545e931517d6ca48b3b1e5a8492d17b25d62bd20231e32848bd142cbcd62b2f162202952c62a27a9584c5dba12e6ec64252dd4657b0908cdee6b1518b58c8adec4be335d5e84657b0904a9469fcf867d1f75bdc566b370956e858b76328e84f632bd376120b12545e8d1122545e638ac5db347)
(br 77
(k 8 14 0x535191ab09147456e6466973512d456e6a5b1c848dd12998862e452e2b68b52d7b60c2456d161b2a518ef656c304d960eb68b12660d2a2846ca960b7b4fc566a14a609631572cdc66cfe366de4b825e6b015482dc04952128099c295ba9363c3c8a86757d4b84819b4fa85ba4f4c52c64b092aa82abe9b89ba2c3715ad82da7c62882a7e2ad522a08aa84a6234b69f82860c1632d918e0a587e0a5314a1b48a9e41b46c9e582b72943e5b4fb752625a0ef318290560c55ef3f082b062a4258a57d4b51c2c5ba82a2a66c3254777cf9015dd5ba59fe921625b5ed4b20abd89bc26961b027bdd1d42455050da5291527f0982b1413e4acdef62533f12a258b69fead5ba5b752717)
(br 69
(br 128
(k 7 10 0x394c722b7b0938ea334b02af7b9ac551db088aa97358ccdc0a58aa9e9552e6a28cc185097f2e09cb65724d8f0f0a5609052329e912d53742249d6a9bb8150844a550556c6a8dd56ec2304dd8cd2e9214a14b0f3c8a54ab74375699cc144dd63ad9351059ac3c60ec337bdc55b317)
(k 8 13 0x10513f8cb5445e1228e32dd12d4650924c8ca12a321227460a4c11ac149af67f056eca4f709d9fa2e45e0a105cd9059bcfc0af5f43d46c71199e91997856c24a4c660abd26e9e94907fadcc60b176a8bd056a5450c157b49082cdef73508d2deb61125b96c448c74ed7c46707372b84696f09050c149546b05273f15a18264ab5594a83077b9cd95491372caafd6d5b31828bd9ec5dba72c5450a2a8e88ed2e2e23b8b8793d09ea761e52c8bcf5bb092b2af897dee1f159888aa5414b176ec14143178297b20b178a88bb748b8adc5ea70517297a0a51c5483611175e854dba62e93178286e860e0e0b858e851c162a899b8a30b94fa7a1273f31d46dd2aa14b989767a4dc9397af40b62ba4e7e2dc4993744a8e2e13744dec1fc4fdba57c1d2c1fd129d5ec1632d9))
(br 165
(br 45
(k 8 12 0x6ea4d462f6d227a9f6ccfd0f01feeeadb666e1826e85460abd376ee13ed9adcde1206ecf66a9313e27aa537506314c7aeedd49e0c6ed6e031727a2a6ce4062e42458b6413ed96ecc496c05262c41bb174fe5337407061b258cfc324bd9f83167a2e7b3a7cfdbb31406df1d22e21ec726ac98c1af85fc7c5c6c92f20b29a48a684fb66e209f6cdc737676ecfd26080c15b29f0545b33f4fb74548bbcfd4617aa11394fcf24fd47514fa246c85dd3f1784a1e7f15726b778490f63858b762e2f4d51822a2bd58b7420ebe9b8bd376eed99fa4f0719)
(k 8 12 0x4ba7ce51262f6d220a9f6ccfd0f25e12729126b7b667e2930154824d62dd26e1b2939fc157b1d057db2bd9f86ccfd3e0ddb3af4fe25cc106eca460c1482a4db33f23a9a85ab667ea9047cd61e2d4d909f1622c51a54a5db2939faf707192722531923301b390164ebe2bed91830120a3cb75264dc27c9380b049488ea0a23d822fc6441632936ccfc2f45ea3c0fa7c4f86d33a4c182bd8c9fcf2143772f60addc189bc26b717))
(k 7 9 0x5e8bd829bb3f05eac67e3dc7717a64cf6132505eb160a16f31af872d84729292f694d866a9f09fdf9122130564cf7b0cfe6f1524a98882b0482dd6be2eab1199b0d7e6e37777bd820a93afcc44a5b2c0cdc2c5b2c09054fdee123649bb745666f090c598931af824d1ad99bc167f17))))))))
(br 93
(br 145
(br 114
(k 6 10 0xa931a26ae0a55ca0ea62ac55dec54572195535f10e14ab941d4ee71d414456f63451d9fc949e9214297a5ec58855d250a5e8b11ecab50cfe2a18268a360b37)
(br 108
(br 140
(k 8 14 0x834693751a061a24c49846c1506a1102122c12d497a160a1451aa76894d4a4ad14e02f9d506a39bad5533f050c150641692145c9d7d63bf8c511b0d11b059bc5c3686886d63a8423a8354868a1d730d4683a91ad117346b1d5a30a8ba041b51ad108ea250e27f7311d9fa0d46a95aaac4989fa4e2a346524b9b9c558e1c450cdd6a26e8d17309edcd8e85a4a6e7d82ac40d6ab97841cfe3a10631c14319e44753d3193d27b2f9fa1d4e4153d20a9e9a41534955cbc454ab56ac522484ad04dcc773448e24f506ab27a82c74526e72f0be4fc3c8ecfa3448a9e4e2b1498874145255ab10539a65e29e0a13ba4ab43068a8e9c563730b19b8b10c1569c50e4dc8b9c5560d129b51198c651539ac4fd7f35868aa26b9e8c70a33f2a2ab82a0d1abd)
(br 134
(br 91
(k 8 14 0x5dcaeb4cdc5951d1ad5c2348755868a34568aca24ad46aac5a63a5a65e0a47146a64e608d54dcd464dc14e9928cf2132ad559ac999051471d4be6f7331921084cbd5aab2d4777b048af556518f627b7f2133752cbf83ccf61f5b46c5cb086b2ea11a6b68ec37b5384688c4c856ded56224ad469ae92235890ad1a28d358a8a24d14196923746a70d6102cbaa26b4682ca895ed450749a78584204413460a1448ea667b5141e442363a27b515ed7a1328982d26e61052bd9420d219e9471d07d359351135141a366f3f0bdad8518ec43ab65ea9d6a1124d213372f25e9c44f61f5b46821d32bd1594ce24a697a2f692ad8a39bd44489320a35927ec3aff3d438a951cd50753)
(k 8 11 0x56c11b5ba8a0c236a29510e485263c9739a9371c43f90f3546ab4414f221d0646843ad4832366a1060ceb75316ba7c741aca28da8a9c11d44a1d6a21ca8c75062a26b2251aa917a468898e91d21e8dc48b90f617b3f8e9c41073f6885ecf44394e65288ad93ca72c238a1d128da88ad1375ccc610abd2042555a7507cbc2656a1952a7b12628d6a24c4fce28756c740a2d13a92d4261e10ed127a51a8a366aab))
(k 8 13 0xc5121b2d7e5a15aab20c97da66abd1214bd8a18b1d12a41828aa34946cd57a0c557cf260c842ad5a156959088906346ab57a4bcbd24c4992a5baada37b16e2def627a53a343073d5e9a2b7af93d2be476ae2f6c3219acfc28cb1b094d9e84aac49eaf4fe27a952f58a08d4aab4d115bc3a7f3d9a85098b612f49eb456f178a91d149448a2aa6a114ac5b0c5c316ba2a33d2c24f5620839ca96a27f13d2bb162e5545867f3d9aa5429d8a2a3611614cb14ca11a11ab7af88da8d249fa124854ac544854ea33914e9a961a8cfe7abd0835e84ca9cab318ab1073f4698a0af7f01da9ce60ed277b16246c5c0cee60fa5717d2635ebbcf436a35073f5bb460b37)))
(br 106
(br 134
(br 94
(k 6 10 0x22a24284a3da2ad08d225a260a9c848319ad4e48490d456a99041d46321063cd2c48ab72f8493d56c49953479e42046f47ad40be6513253561a9a7a41a89518ca0e42a9)
(k 8 15 0x4a91735e5c54a0b730a8d3d3d4c8994c5722650560a124d24252d3118b21998a38a9331bba0c841fc3ca0e43b924211b7b3593713f8cdcd474d2f6639739fe0c90a6e28e7f05a88242a8a2a35a8e3279151456328d02667a2a6a24190a122a63283a49214f431e9e31f4f512c29ec5d05968c708d0f24aa0d522346b5198c42431d47193c8a31ad1a2e4d10515b8de1bd8e0b790d3d6b0eb639f83c92bab31aa5074d08f27a4f4f24aa0d5211a6b20d4717416ca850a93c93f2a28d10f68d3f46eaee60a5908a8c8756a9418d1106b998e20e7ea91a2106371072154e54ea153adaa4848b9aa6327913f1464d254425464adeee631eb68d13d2b7510a89064295212409a22a2a5909e55283a6896aa484a3279052d447915120a5552834c8d13060a93))
(br 138
(k 6 9 0xb096f494ec5cc843142451aad84af45e9265396e0a7a89c4b75a93f27506d118e5e9492dd2f2c5a32517256882cfcc1126b15e882cfc1e57aad13d9fa74318589e4839fa4da22c58f19)
(k 8 14 0x12d2f6422a6bd97a0ca79a32511a4e8a95ec641e57a22f1923a46d24264fe4dd1abd358d103da997c2f40f57b2fa9cc458e2e9fc645e9264967f4f1176ae93374182f6422f6a68329a9f8a346cdc57d37908b14867f19b9d445e8bd31c5ec5c488bd1539f9098e4862e83988c728a97d244bea6bd92d6c489820bd84a9da242414e839fb441fd2a22e6535953345073123a5e853b4453af4d6157639494fd175ea6453b45071901f532c708d53b44b5b1e20ca746af67e0a331ebeabc844490962d4e6373276909094852a4248499484a241ec657a2f42367ea9dcca9a0da337a88a9ce4d5a2e316a721063aa6bd8490968c9460844af612112bda89175b82b49d5ec258b31ad8bd45c5893127eb15ec644fe324882f67ea75ab467b05)))
(br 104
(br 134
(k 7 11 0x46aa411b3f54d069908d54882cfd4f650418f2c50419e58b734c854a355a0915bcfd0915238a74829333ca3556930794256e4258a243374f6322e682d45090c53c93520e1233a990910608544c8532b727b19093378aca1c933c89fa7506c5979094cc90cf44fcd613d35cfe9e0992fa0d6db9d463a544b529b0915b8494456b051abd)
(br 130
(k 8 14 0x2365267e5dc45d499ec3eb75127e4fc5e90ea24a6fe0bda4cd6b7091534bd7a2a24be12bd2a9210c6d6d5b09628848b4dcea20eeb77b0b1af83dc3eb7175bcc41f51e559095e9534bc4bc7aab31841ca4626e7512a2adc251a2135b1214251ead2f690a9d8a4a4bfc54399152a373318a4aa3091ddec5262a5fe43172d6b2ae60a6e26e751469514a48a9074908da8dcc7a29a8312b65173398f61abbbcf48d41a8446a924a6ca2a29ed86e6932bcfd6f3722a27f3d304ab97d2527eafa9da31d853962850ad479564fd4ebd35917292abcfc4caf454515c7aad062f76555c55d260f615d26a129c47a322e5ad4955e7e839b8abac4a2d9417ac1426cba30d22c50a0f44689958e3d7a6b15f55d8f31a2e83bf81633fb48a6cfcc146d443198e058e250b451625ead67f3d25e5a58f558ad58c56e719)
(k 6 10 0xa4885286cac523a8aaaca4a3a285250c74ec662ab125e56c58aa74b14fa8ab72f9a89ad451518b5b9b95128a5a65f158c88d14f17ca48f6a28a8c554eb72f07a2a68dadd664abd)))
(k 7 12 0x1264854281089908a122612952eaa8a6e25b0d2e6486b7314a582a51730a5a9d84f20f32f9891504767f514ea42998c8ad0b9ab7512f74b173a8ab753348486a7511275b97cc42a321b98ca1229097d5a2a23d56d13370a1a4949b292525e99a8c6612bd)))))
(br 153
(br 128
(br 85
(k 7 9 0x4d44d4dab92a49a91a25b358aa54b996e43d17468c713f41aa63aa5135222545318ec36f62e71d26a5563b0d05f9a91a9523a4765a47682a99f8b0a1a56c839ea351d8bad436447683115a86ca6f3f086a4e7ea9368a289fc456b0d448888474f3114aade2ad1)
(k 8 12 0x11d45417397b054b0d14b5293f60aa418f2d12b4152832a9582254908484f32d638934aa958aa103cc55a211b0d6089791728c544ab058a58896b1cbac5c26e2e54824ea72f86b044d95118f755184dac317a584995ba9aa424ef65ccbac718254e5b0d97b154a09d8ab1c3048a9e5a227b7f8bcec27a958b9a21e58f116ac3c2fa2a133314552a4ec8a93f44c4427e5b9d85f2244dc5622b168843a34235129b0870ca999f912a910644820e7ea70f2a38aa049a85bc863a09b88cfc4c8bad4eee1073d8b89b9fc74418874dcd552a56c890a2a7922e18c26e7e5b68cec1c4896384fd129b688c73461e136d19bc45aab5))
(br 108
(br 134
(k 8 11 0x1b426c9906336ab4f254c3467b1746c3c8886345cda15453936790998ecc6ea16d8ea26a226353969115cd5524220547379fad4445126091d27a510f22352d1e55b152a296a245694ec18788f4544c6f64bd5523b379f97c484a78e9514688709b98cf2a75b887a1c8354a256abd0a5c5d6e9a8890bd44adb3f05b716cbcb67eb722a9fcd65e45c549370dab798dd4a588bad513512a2484859bcfe3a172530f2d127b3f10f40923152c29c92d88888a3b3d18e56e2f4ba8a251aab)
(k 8 14 0x2d417ab70cbcfd525ed7d6b2d11d18f2dae85b98b3d8bc3c16ad158863c3c8eaf58a21ead2d4cb838a9d6a4f61ebd5bc540227133f9eaa4ba8b19fb444c45c55f9fcf5532d5a858b44528892962e326892dc237265bd7d519fcf57a2f50f2d58a3452105d49eb16882f49631942558abba9e4c190dec94a3a4a8b50835aadcab688177c9adebf3d111afa357b3f0a32c6c2444bd9e84454a58a56da24c6f2f58a6252128c0a1419272133a14b15bc5e2b37))
(br 106
(k 8 13 0x226624857217b3768ad49c856e7b1798c3c4f4bd9f8225533d8b93f928242a54daa49fae43467a2b25fcb99eaa65b3117a27ab926204b18f133f9ea255258c4d8b741cfda3375a85467b1714a34583252365a88db1eba15b8d854dfe5b3d8bcc61f112963052f14b3d8885457ad129697b061e28c2dd51909e445d5209b2654aa990cb42f9a2bd09faa5a7439518b81c53626252ae67a3133d44aa65a5dc224a5bbe245493652c84a39bc456b0d)
(k 8 12 0x162b514f3c8bd6085ac7456e2a8dcf41e56e136b12dd6a45c8eadd7a62dd6630f041926a15b823a0d5613fafa524b27e54aaca9a2e9f91d54d1727a8ecff122c521bdadd6a28405f9fa0d4227e895aa558a1622c62ea9a8444982306da8d1159e8a123b739089fa4c8313f418b48a8835ad845aa152ab7142c55ecdc22e9d1828d0b79c917a89e57a27e4866f1111a22418d3f5b9e54ebd5a89fadc9d23408f2f913415ac444fcbe8a91d14ba8a349f88bad5514fcf2b744af5570d))))
(br 157
(br 81
(k 8 13 0xc7242209154d88d5296554c04828d616b1513f80a330590901121b992145e6f0511a0d23dcd4beab4a82965b2105ce5a8926d6b11090dcd3f2256a62c65521735682f89aad55c658ed920253418d9c9b69b1727ea9112c78c82948ca255311035c3e2f0146846501b9c844fe3244aa56a27e2034d4fcf28121e22a819bc5c4c962c782b542ac98cdc17380a1d37059082866220b732ae033f172638a85482fdcd4a5598c0a5c4cb6e655a4a2d43145f29ee72d98cfe22e5)
(br 73
(br 128
(k 8 15 0x1ca18a72cb642a11ca68a4a314304fe37a6e430515256d2d306430f1ca4842dc150e09b1056098a6ae4e42415a2795b872c14909530f5281b4be953948ab45566325e72a2a1aa54840b55a2798c8d912ac50a7867b9ac65ae5508d50b9cb64295057468455212ddcc4542dc86e6674db944383c90e5b5b86d23562d18282352b0520ad1395573f12a3f8a13387d0de7914b2b8ce950fe5fc5844c144f45bc860ad90ab82b441e61ed5ad8a5304d5394d129a2c4f54a2dc4aa84469354aa960a08926d2b0560810b1558957056893743c4aa958b17)
(br 140
(k 7 11 0x15b212428aaf4628a8c842ad5b15017ea3211631518dec60ae6244ad18868d8b45ab62b6582b448a8b19091a162a8cfc273255467f0517a2c44384b9fa6da3153cb54588b126e8d8289bb458a2ac8d2c49fac658c8be4e6e2c4e22ac1f58217e7eb1d194c4fcbe1164167eab27eb12985a62f370415596253c9e2c9e8ae4151a5265e1c58e1565f11a719fdcd7ad9)
(k 8 13 0x55863b661e504ab43ee7151ca395565ccd587c44354c68b85b98b1518e3162f2116e62cfeb614237c44adc86a605598d3f68c545ecc78aa5a4b67f1117a1fc6aa6c5ed32c52684cb14654d1da56f3f18cbe0c77f184a898b533952b21b9c141a23c85f4aaac97993908a4a352a8b2ea0cf2628549c1c5db227b1709aa352a12a44cf57a0a54aa358b0f1354a8955eaac5e8ab8ab4446b562204dd4662adc8430460a5642314c122ad95e8c1157156898c12abd485b2262ad9fcb716f1568a2cb08909b491888b0a55822344688962e144a8a643eb761316adcf5b232731304b296256f2616f7f2da5ec46c71568c5e0b3709b956d188888a432d7280db5f9c8f2b1304031b0a8642c515f9485eeb34708b4fcbb5b90b460b25)))
(br 169
(k 8 11 0x4f65b112d321053bdc96cf6220d5328a8af5a32182cc44fe5e2a4e5968134a772ad45394b058d831432a54e552c16421a290b545341e69a959082fc848754a961f0116a2d5b26a80cd4a2965f0f1aa10f2d52ad60248495182c524248602d912113f90c06e612d98c86be263219bb560a9b03456b311aa72890a5ab56ccde22525112a22f58b2117a9ec9498911365934c57a305aa45d2152cde0a0f3052d42d54e7b13624a43e36d153a34458b568adc4fda2285cab120a31487d364235462db3050d9829432145a960253)
(k 7 11 0x53aac55c9443a0b1909518305969051a2958acdc828abb38415163dd4e528e5116d155c566e464a72acf70d14594a3648ab455705d194c3547922a9acf6328294d5590522a097af513196caaece46482a32c117a355162354e12d5eb6557159b9ac2f43657a72a94292bd6c9a2ab8a93f4b43954a3455715055c15a272c6e02364d531c2acf6608ab8ab4422a19a1c46a9daa4bdb230491264ab82af63373))))
(br 65
(br 140
(k 8 12 0xd563c96d245252fa794917ad9356ce59cbd1f89e9574f52f1f4d1566ab1e2ce1fd1d2f5ec54525aa234d552c80cbca58a4b565e89a685097b671aa3446caac68a857b478a84bc46b6556344688b6a35b2bd2da5a702a48a988b547f9718a314d5a48d51a26ae657a16a30a35b3679fe0c445aa5ac68aac435e8c8868cbc86bdb39211ec6a931455a2344bdb3cbcc60f74d17a6ad9c3dd2c2ad7a25e9098c4c9edab4f6382648d1cc4f542b568c142230568b142a56a414b568aac9aa5e4f48d16b2f6893d235b2bd29e9790a26ca988844cf5155eb567f73)
(k 8 14 0x1091565e905a4b4415636b460b83212136a129236aa6d1829ca3f14a3467e1a305a9eac52a5a2f421e7ad505be5d359eb6452b956a21ebd16e1355aaae8287c441528788831af463a9eadc461ed510f5e95927e2dea73d888bd8ab6452956e5b9cc48b882d4c7f15315359e728d82c5ea214b21d6b1d54827296a35124ddb5ca3648112b1725a0fd36a9628364f644b4420ad968d4421c43a963a689caa95589125e9fa6c8296a27b51a4a142961e0c597a9c97a6e0b116a85dee682c844854a8b0875aaa412a854462ed5105286424ab1425f05428b51219fc15b22aab543c2d65f0588b456f01))
(br 169
(k 8 12 0x14d5b05bb667a7b8255b3553132d19dcc2e7559a9be22b5068b145e9366f0284fec526ecf0f1af378a526cc7ab82c941be0a0d1468d14d9bc1513db46b70f1f8d525490b44e5b98a525a82e1d0f105cb83f378b50c52790ea7a961e9b10a2d6223942a5b272ad4639cb05062cb58e18b2d90c3d4a1a2b55bdccc653446936a4a14469371120ab12a2414a1629162a27f65e2e20ad921e415b35120a1fd42c563a94a701)
(k 7 9 0x4b4ab0c5adc3c2f4d1a7c64878a4af63218a8ccc4484d18ce3e9e6323243e622f4e59684c6330911968c04c6232316024ac8452632bd97d9c6a8d1a084860a88b4602404538a76aaf44f66a1ab4d50642d18ccfc2ac46116ab5cce5157178082ac468b0de525576715659c8acf69ed18c8ab1574f1735a956189b3dcc365a272aae5f01105345561ab3da785e95237dcc1acc7b38bd455a2ab97c64c763))))))
(br 141
(br 85
(br 128
(br 161
(k 8 13 0x2248687b3b741b258d95bac90c258a32cd0cd50864b746cb369a19ad91b34b8e86c88da5a0a4a632cd031ab62a444a6c876542842c14cd5093308298ca99ec75b2c94fcfc4496e3245e1b2505938f4186499b4927ad9218aaa82cd1b22d2b127e76c9a38cd1779eb744e99a335bb731ba66d24ac8456e7412dc254c654b267a374bbcf59ad999c5c51c8ed250a27b15508a59479ed7418eee53431c568f67968a3cb454a842ca96cf68e08ea26cf2d21a1c4fc9b41859d3d34cb486956e842d24376fe107475767b2d266a78dd185520da41a9e32a16683249ed34d252d17a0b7445431ccd9218d4acd0a50a752dc67a0a543a2552306874dc75b2c726645427f064308b27edeb3a9c5262a699d89ed04a089ed054acd16b0514166820aa5a6dc4a5d9c2d60b3f9ec75b2d1)
(br 153
(br 91
(k 7 10 0x3446ba79414754f4bee6484aaa1ed1d198caa84741f8ce83b9b744bccdb9d05521b3550cdb98cd4bf2f4168cfcbd86ce4ede4749eb748e9bb3fb9844536dd222b589512addad8ddb9cf4328d139b372f17)
(k 8 12 0x11734468b2492888a5cb9a959a4bdbac70d9689171b2d15c9173943362eb90d95ab46da8d11123ad95a91122ad90d9a8850a146b23b519e8a8af74997b758e13f8ea948b98e5293a68ad44aa5edd23a2562a6e888a55213184ec54dd29ded929b06b4fc35b1d2e2d4c7528c76e85a9b4968c74a896ac56a9723a5a92d26d8ea5c4837562cd2e4508874db1eda31c63936446b622f3db9d043758f2d1115ce3a0a58bcf68217f35ae6c7968c76ed444f51d3968209b730fa6c99ac796e24861bac7052cb6421a44f14b899eb246682167ac76e896b369e6b16a72897669ba2932f3349784ad859b7108963cf6822d4dd33593733196b013d8f5d14b2196d3c87d6c325419f8fc3649fae466b1e825052d27edda888ed044f98f2dc4dcd06a9))
(br 65
(br 185
(k 8 11 0x10a6cc5e3b3d1363dd5331072d353e29d8f2d23a48466b1e5a98898b4e9fb79ee444669a29f10526271a88a6cb632c753d3c02a56f3d8b98edd396635b06e992a9c1864aa46c8d9d5adcd60b76cb454e1518eb240d6a95b94163b7662232c92e505035b250a4f429d6b6d0a75a973516cc76433f04456a430b588b467e0615a90cf71ca6b06eaa488b467eb7c4839552b90a93467eb71ba54b1eda215111924467f6f20a31dba6b111688c916a90b353e444c927e1bb740daa164a22cd63a9e332f)
(k 8 12 0x15b3244a94acd3944bcc4a5f6719a8b889b2d12b71713a449ba129adb7552534dd8cb1c728fc2fa2e359ee31c8d0cd3954a252c76eaa46888e8badeb78f19231e229789ed44889b3199f864c144658f111199fb654e222d104bc6ed1828a9346320432faa4218432fb44460d2d929c2a50a889b26b1fcfd6e11168d9c4be325b952232a91f81a69a8eb66ee1111fb454f3f13f649a21531d6384f5928ccfc889396cb447f47cb8a90c95496e8b12a1a42d6232f6889eb754b54cfc4d86954b1c648325baa925ed19f8fc087699f888cbc2d60a87d96da27c27b05a4a232fa8e3eb783))
(k 7 12 0x5451a34632cd098d6cbaa433f2432f29e23b3d4867f514d84be7e9f34632c9242485a2b709cc4466b65736888d2535b8b8f716e19ad18ca9c4b55219ac78cd1ca88a7066ced4ea3b46325313d6ea2e2a4d131c638fc19ad1c4ced2fb38c70cd88b44e5a79ac63872a9c1ada2728c4b46ce5262f6f9d88c86ca22cd53b44e597dccc763))))
(br 140
(br 108
(br 65
(br 83
(k 8 11 0x51c13e379fd9ca7a7f2308297a8d9f85e99a692358e2cb7f3061b88f3f2d29f9492cb35bf85d0890f9042f4f28fb390d3f430a1ad67e01fa1aee2151b3f5e84691d16234851ec50efe476388ca1a8e4b543b38234b9669435ab44216ee1ac873351abd9f8fca180df4e59c8625a43bbd2c27abd2892196d3c08723688bc9b4336eeb390e6b434f94150c10e8650ccf771774d6876724212d3392dd3d36cf4f63820a413694c17a9fa190c2f72e472de2ceb7b36cd289352343c92366a7e86370cd0f6b568821857770baa7d9d8e08e8d5e99e7f73)
(k 7 11 0x6697d8e4fd0c31dba22b35bb8b9087639a48aa7ece0be451a44eb1c3fb184598f430b53753651c5f459a411d7a2f491b3552334919844153a811675a84917646d1a1a7f06431352deeeb792d5be9e20b4d054ddd3f351539726b6f9f99752ec61bb351bb7f08fbb8176cf914d5394681726d9adcd3f3fc186319a54a7c13fbf11bb75dcdf88d27f6ebbeaee619aa9cbcfe466b))
(br 145
(k 7 12 0x18e9fa74136862f5125ca7c2448d5e8b94f93f11ad13393552ca488d19a9fc19773472f3f0cd5c84fd257b7fc289aae44d572cd05cdfe929fb75526b26a8a94b05ecf4cdb9cfc3353f7f2fe5dc546ef739f8970a34491011b5536886d106d46af6e73f031b073f11ae3cbee6c733811b556881b6aa4f6cb354fdfc5d46393e6d9addc41461bb88d3185cd63552ab77c1843438b990cbbb06634fcfe86a7)
(k 8 15 0x27cb3a9a6eaf42793e2f54d2929fb78d122a96a7d4f4f06d17353a8f495e845d1da231f4902a4d7496edfc5262aa68a6dbc8a8b9a6b37136720a456ce23444c1747470a79a8dd0d11a2a7a6dd42e4a7a6a8e6db3cbcc7632526884a50edd9a9359f89a8dd9f90c3362a1678a90e7e17cdd18c4363866c55a2a7ba827e6ab927e4d6c2dd0cd21dba6894d0cde6b766b47046b34b18a833505a69772c62b676888aa0b299f884a048d27eb108d66962c70cd45846b351e09ce65dcc62e4869f9aa9cda414cd18d3b031a3e2a9a836d34368c6dd047ab56211ebd82863a34c627ce71513843b1cbf47036d340cd4f93446962adb3c54dd1385893f299f85e93e273988d17b0531a9c376fe37e4549a56a7c2eaad8a9bab1b38456ce4a67e9f2ce10b458aa7eb1c1882d8c58e0c303154f8814556367a390e9343)))
(br 110
(k 7 10 0x2742766b91ac45496a4bc831229f8714fd0624692898a93f17223143438c982a2d4e23c7306b919224f332054c8cd78fa4cfd62bd038915525a82467ac98a8429ac6688541d1d3a0cd13d66a0e229127a336861ee46097c1523112f506c9041a159a4452382a654ec7)
(k 8 11 0x18f1504b8db3d5389ea9c13f3d2e72f9fa0e2abd09e9f6e62f6a2d2686246b190814ea14ea0c29f3b2854f2363841a4427b454189ea4693150a19ea744b93a112835a85aca49ca233d27b1536a9d7b050b14f88aac4d22c45253e11536a0d8ea7508284979ea9c9e863c8e4ab116202322cdaa750c557a4fc2e67d639495ec8c9fa8650d634705ed0e7e26b3b52453b1c53962bd91ca450a6aa484bd4ea10a153c8d8e2c5950ccd25628d5ec560acd047b3562293470b166a9d4212e19da1a2e7aa70972b32392ac422d4ea492f41c557a28426b3fb98a4c544fc8697a193b13f4793ebd1ae46b115a2359a313590b5319672dd0e760c736a440ce8363b354213f230ada4a5c2364a5688d38943459b57aa782841a520f25d4da839ead494a8e097dd6e6839fb349fac622d1)))
(br 146
(k 7 12 0x2c42c646a1246bd286ad85e9352f652a7046a84bd689434fe9eb191b342dc9d13e8e90fb296ea75eb242dd9213594a849184baf686c909f99d4a2d52991894d249489498d6b3ba1b454e26a46d6c368a497b3f4bd0c335a250c18f4f649a3513885eca484b451b2358c149e863a0ac918f094e88d19250cf484c1426d92c75392350ca90914692354af562dd0a95e8834cc9ec8d72e5)
(br 152
(k 8 14 0xa1a9ca1c544f48aadc91cd57a16aa716a9ac542556e54cce22d128652cadad3239a93f5b53526a4d57a7316a2dd7b338896d4d431cd1bd8cbaf56f3329227d7a9684f6df3545e83438ab645c8b517aa958848cd627f3d99aa44cc54ac51e45808520d0d6ea743af435b1db213f50cf42dd2f5ea9c22d6e63a2ed98482d57a63a9c56e6a26abd39b644f58e5bcce221493666abd0c74d8d92e66a8318e5bccc2e469b2a3a17ad94a8c94d48bd051d9e899c5cbd58d0e2add16a4b666e5)
(k 8 13 0x58c41d0c852c49aa457a29b35133511064d841a36a22b68314eadc8e6a6745d8ed91363648bd156ec90a75cc63c8e92272b9325512c57a4d4418d73f0d6bd099da62e5aca19858f412c5b31d02834363a6cb7649432873f287172862b6c79ad042f56e18e5d266732b7239ad25b31529254454e5e7e4fc9fcbc2dd7a73b9949b1820aa194a3b3f1b2286b717a1c2416b2f1b28d5e93519d8e31c4da249fab6d91b25a897cd52d25e6763a9c9a8d92dc364d68d5e9cee62928d0675396d19d06c70d93196e4bd7a0913199c33b658f35b186c935489352dee6bd16e5ec5c6c833d251746833a36a2067539b3739ab1e6711)))))
(br 161
(br 185
(k 8 11 0x5455263b650906c8d9b3d4c629b263548d945c648c743a2e630e553ace21efe282d1b7cee2a0c521967282d95398c6494d0a964cf5bb5384cc44569227cb16c856763b759e762a45493b6890ede27c5893e330b790e933b3f84fb6420b356ca5a6313e1672da7cc72189ea0b7f04f6731ced4f1927e22ea198a5a04fad67ed909fb649eda59245dbb33c18c93644f68215263cf5bb3106ecf58f2da99312b27b8f756667491a213f43a9e625248ecfe66d9153639cb2d31827eded145c07e1392ed15397b0775adbdee6305176f83bf8a0b447bd2553b790e7701)
(br 165
(k 6 8 0x27e72dbc7289a880d967f5b6c90c538b53dc96a9d06101ade3c72cb44149ad6eeed92192c425426c8d922f394a60227e3769329292376ca1829f086b16ccd63383)
(k 8 14 0x35443b74439ee53b144f89f96ad48294eb70dd344d98a977809ee2ef2d0c70fd05bbb654e6320240692415b2324b5a389f12aa909f2544ca2f3d80a0ab53f92d0d96484cb643f27e7a79152874154f530c7a9899b24a5319014a4416a76550820aa5326fe6328f53a4863031bdef654cbdbdf6ec7d3e760b582b444158a6092d4f58f01119415a227650c158207582b456a4f421a5463080ccefe4f427489299012ddfe8e8763b54a493b0a0c06769524a54e77056884ee7a952ee7f0831e67a6305260333bf93d0534e85b80dfe8e8763b2439676a9899e0ca19f87318a4eda23945fe4a80a92d12590ceeb1eba5ca489eb1db231c58b66324f468a9c509b2c92a621ac61245c3262e68c960a0c6a993d52b1ca485fd4f059db4465d8fadc5e030f)))
(br 153
(br 128
(br 135
(k 5 10 0xa4aa692b444bdba0adddca8ada43dfea73d16ba4aa72f52b1ca09621535bcf45af2ebdac5bb17)
(br 185
(k 8 14 0x56427e9f8eb64a489f09f9fb66aac918e5262edd0b78b8c11176089ed44a25b4f864cf5770dd9ecfc5de7f2f418a4ac577054b9443d26febba7c97b1c2968216e776ecfc30592292b16ec5c676b27e8b860a84c90d113a7eb54f83badc5062e9f13f5b9af22fa74fb2421d625fe2e9f845c5d9ed052d4f9ba04f7f2ff171bb3f6496c9794f5886eac4879fa5c8625a6904ed552d62e2490a9e9fd444b454b758a60854ab2b11593cb556b6d19cec476c25c55d1126ac5e7a1cb410b6d51a290b66aa68c5ab1cb71215aa7e5a12f6292f63a94b76e93f1525ac5c3091b590c32105aadf120dd42adca918e4a8f2b5a8cf59263)
(k 8 12 0x12d45d6a474dd54b248b8d52a472b76d23749dad6aa1535ac865ac12ee526d6ad8b4a5b77a789eddc9edad5bc494727b772ef5b04ca532dbbd3eda51c64a9e53eee630c7b68b4b245dd932d90d4f2e374192636e8dd54b1c6e8152633cb254e4b4dd09f54cbd2152b142567e476421322553d8bd06222434f5ac9e93dcad4e5ab5d7a0c4454e5a8dd14f90b04276a96e92f0c4d36a72196b1454ad54a4b46e83310f5362aa455676d158832e21d8b5396a545a62218d515ee76d1125504a8cb496a9287a99114ec88a77699f93d1539d8b596c84c6a925a5554927f531124addd8b08711dfc0fcea31ebea2bdb1d9297)))
(k 8 15 0xc76cc7421e6120cb14c9b21735b97343d62958b864a9cb986ccec8531a958f111623667a25b217293d292aca7b4118f2d18e68b646484eee6b18bb762a45c969bac13242a797117a9dfe820bfc5e7b5396809f5ad052d4a9eec5d7a0c9f896cf58e6e84f69b4168a5c5a89eb758a5fc72cb49eb249eb774e1bb3d3deee2eb1722e45da38925a6edb6d629a45e7b411cb2d13d2c62edd9ddcc13b58c5dba2b73d2e31d68c3e233125a6e9cb25))
(br 169
(br 128
(br 65
(k 8 11 0x14f25c9d0dd6281c6ca8727d92a910e2941ec54a1d92c5c48d9b693d5bc2e687648d152e5c6cd6ea2b5111238ee43c64c850a4b468a2f115a8ddc190f1113667ab5376b6b7079908d94f827ea2c4b2552264c90d11fa94105b9d456d52a7d6a7f21e96a0a1a285222c52e8a943863b5468adc3475e3f27a96eaeda10f7d43c1753e68adc6c83aa7d8a20a9f638d15bdb44393190a7e27e31e7b0513f18f3d829e6ef51b9864b1c325a32f0c963c1418ad9648d9828c996c872ea7)
(br 49
(k 8 13 0x1bab712d988999eb0e8789f19598c8488c5ee6b50a4a5b21cb810a870ce42c912d62a5e45c969347719ad6e648421d92b54b86098aa527aa7ade1e192554a4e5d4a9716ec4ada4f5923049ead60a4bc54a5dbb73c190c4f8de25ab518e1f8ea0a988ad4c11d488b140ea54bd1c82a7621d979689f811c850f976c831d920f2c725ac1829a44b51d5a93b5460ad9b9897b1c790c76a8fc609211aa52b1d92694b8874bc6e94a242c9a7a5e439a4bfb661ea7)
(k 8 12 0x51ccb8cf9eee67f1aa829ba9d8b513ec14290f6ca9ca584fad48610563a774b43d4e1214392d82b2460d272e13e48692c10d18ead6e7510374f214f3cb660aa5638c70a56cb456a11d8294ad110e52d0552b1c23b05b9a7d836d01e5b2a590812e7bbda94b12d5a225c7f20aa701e48f0552c973d84bd1c6c9fd0ea56384ee9e872774b0a73d8b505e7b2ee333fdcd3ec5192304b28a164b543249fc16e612d82ac52e87b14588d94c81d43ca7f0519dcd3eb59086f0331dee664ad44459210f3bcf5bab72e6c18b93d4e43056a2d56ed9445a273)))
(k 8 11 0x31cc903250e58aa5b31d152282435bc245a9b22dc1929596b162e2d44c9920c6916aa9d8f111515881335160d2454aa32d6292d2a5b2354dd09720daa31dbaa7096b74664b83267b4522e45e7b2d41b143f8a7475712da2d45a9fd2baf4189e9a29aad4ddb9b662204e95b4504ab672a8bcf58ac91b22a49ec5d8add84cc44f49eb14b1a482a58ac92854984896896b267aa712e525351a30f39ac46092d524d251c689cd4229ca54197731c3f9dc638d131cfea14b83454eadd2431d4f2d87b160b25))
(br 185
(br 65
(k 8 12 0x5aa2e63c446391d54b243456a1b2b50694458a6caa70609ae0d6b4b3f89e9b33f13f6b09791c676881591d3e3242b25e47639ec4867e3551525a88b165e6353c649f917151c195153cfd6a4fd6e18cc1d2d5b1b23d84f69a2d4c98ee0d4f3f9096b14e3dcc6b5d3e5a16e7727f1113f2235b5a8d12d56e7b1116889091d3e22a9f6385bad63da143a85ab456f119fa9e5f0122e2b6c511718b11648de95548c7223175a8b710ea931c0f843b550123a7d4e12162adc13d8bc0622b513e6e837602855b8d93123666b115ad6c5c5a203cad456474f87963a9cf631429b7769e5a2e389466220f2c70fc879f8354d15a98b1197a9cc731)
(k 8 13 0x22e45e6b3d12116f4d3b86cad4c94f93d2c4375627f1414f563118b911454888c91629eb76023262b17b5850b549aad4648a126ad95a86e96b110fea18b8cc6285bc5dba4f3dcc44f94916a9513e444c6a7989ca2e227cb7a6cc43645355b5a8bc3656a7f4f95b279ec4a94d809ee223775398e434f0d5988b51aa2ab6f6cc653e098a9a9f6cc643b85398ef61b4428eec10c27b4fc06432f12a22b410a18493d88b240b719cf62edd9883e8b110ca76aa7c4454ed18c8b5192066b10335acf62f311925ac63608c12d4672f0c18299232505a487b50c86033f))
(k 8 12 0x3148badc6cd443656e5556b111923154a7f1921aa6363a9c6e888ddc16eaaa79f85b60aaaf0e8e0c71b2c9538a13656a4ba58828b7aa94f3f1115a8b510e1fb254f47cb86287521c4fb656a3646cad56e20a6eadc6c87788ad49643adc0490a6a9f8a516b5b3dd4214b0514eb70a96e8c582b2693251aa5a8dd27ad52d6963541b2876eb2427e969fb148888aa7db2b51b26893fb3adc86374970c76e9b34b25227db23742b2c53268e94a2227db33fe1d9d4f19))))))
(br 85
(br 108
(br 140
(br 83
(br 159
(k 8 14 0x21ac721a8ed549bcd49b95f53ed71516bbb92f5ac5ad7bb7b989aa0addb466e08d6397b614bf8e6713db197533403dddec3bb298d62519a3bbd8b1b56831615ad63d59615455f6bef66b183b195f546f6d5eee6e4f5755acba93da68945357ac1b7667b9e14688cd638cd4752f5e846d542f4cd2a8cd17a558aa0a0b1b0a5ebd42eac63842da48d5edef323449788d37433b3776c730a969331e2bf3d2a3051263c96210abd27e0b8317ab5b2f2f1a2cb8a8962475a24fedf0643d59554bc4e6c25d6ab1509fba80f2712157b05a48ddddc20abd2e6e3978ed46f60bd08d5e97d2e3342db1c2166a476aabd498d98863f41dde9743)
(k 8 10 0x7917a42c2421692afd444390a4704299c8729926551a28693b9097512fa6c2521d18d11a2bd08d6897acd4bec60db0d16ad10ce3c926424794489c8e3053351abdbd98c10efe4842acd44857a85454a582aa1363bf8910bcb59cc5899b639be14a222abf8910e22f3196c43a6a689cca7afe0dd7f5dd074ba1a7cb984697c46af4cda1951a5846a7b732baa5d0ebe5344554bbbd0e5e115ae85ea4e424d6c7ab52e9ec7))
(br 73
(k 8 12 0x9d2b42345d20a8a9c5a24a51d0ea3193538b455acd21243521c9858522909030d21a1959a296836eaa42460a56852d1a830eaad66b467e13b052ca69504416c658d4b848418dcb197e7e8d8badc1b4f25693d27bab19a8d286c5cbc28625c5fabeae13a30cd1e4ce568a8c8484cbd137b3193d20ba14a4418cd424ce414cd2fa34b18b897e5458da4338672fa3420b499786ed463a8905f4b8b148ab43594b66882ead4b8ea0e7ebd1ba4149d20acd224828a8b356208c0b99d1b49374e252cafa7e2189fc16c616115b061296ed84c33fd599c90a7e2833fb181592c53a5a1d06c7)
(br 53
(br 213
(k 7 13 0x4341069d68cd419b574f935849371476b9fc54bd85ea5c82886839f99c52d572ae2f5137b27826e9ad5d730d34458e7284af4c617a5ccd49d8bcd8d09abc5407ca3488ed3e1925ea24429498aae42345ca061a6888d5e89d28d3e839fe14a89a25e66a9093d14b47446add065ccd67ea926a9b889908dd0ddbccd5059c9352929ec167f17)
(k 8 12 0x14d13f5ca7c4f97a13b7f68cd419b574f935849370c951dae7f1505c906bd2f6d19f99c2f48d318d114b25e3a58af67e13a66b2441af45e9ba27e8d66ae53e18bb18bdbd98cbaaae2e4a8af4d146a3b3f12858d7b10d7241cfccf850b1d268a52e6a908475737529b45173359faa46148e95fc2952431556153e54a8e7e27d1727a2150557ca9a49172a41fe15bb3fb1854cbc13d3e43547571410dd2e28a8ad253e0bd82ce62f63b5854aaa2a6924f9854e6fe4e62f6326a9ca2a17a8922a84ae70a54d5c8e8bd22ead6e844d4692555155ccfef797))
(k 8 13 0x344c718f6518e9fac414d435686d525129f0732886f548c713f37135c2953570894f83391c9aa928e97d2f3fb99054553f0a35ca044fa2a11e7e8517ac0818c5f8ea5c9f9fa268613ac710d19aa917d4620a9ea74a38ecfc08c9099a47c2815134d35473f27f215493720b57047175a21d469a8cfe869f41eac2750e106a91628e85c907b3bbd0e7e0852394cbfa0c41aa4374892e50e27e753343a8d35141d0d3f4b14b4253a05457a68d2686b1a5cc628641d7c9cd8d8e5754926e57441d2e87091065695154c853e25c6e9728715f4bcdc5497350c548a9a1e5d0e19cbaaa45a98e5ed0d2e5f10e3384bae489c28a3a194c518417569d28e3a61415546d5d0c19a691d4495a90aa94fa0e7f8b))))
(br 134
(br 91
(br 159
(k 8 13 0x1516ac29ea6a0f5629b89c59a454cbc409855654626f590bea934a5e2245488940d4454b451a0b940a8ca8975ac8ddb0844a06937bcb83523a8d16c6320c8e842cf5324e90c909611943746e082dd27a2502a3d59ac5e91a10abd0bf373751223433d2433cdd5a52c3391d218584cf7310ecaa5ead06930208fc4360e9e57d57cb8c1d3d062438926a46e044d6c3771929aea4546431db981fa0c5351da8dced624ccb9ac45f7ecbdcef65352f4a429b3d469758ed47173316152f0ebb85309329a05615aea2087875856bc486acce8316b33eec909026b9b84bc87a32c257e666b0ca688b2c14870fdef2e25e91175584e2bd11d416a22d6c2329128112f489053c879234875ab4716a7)
(k 7 13 0x13357c64d4f6b1a29092f26684cde9a17a84a248eab693ab03dda4e628c344ad614bfa5f73288ad339ce6623446ab4545219b8a328884cbeb254a24d62b4675444994f091d89928c9b8cdafa9c9a85197eae28e6e9317a2b47919eea26e69476a33331deca88267692faf5224cda215b9aa9a3467a690e2565024f50568a371226fab13dafa96931516857a297293493d52d1b3326611256d253d87d6ecb17))
(br 84
(k 8 14 0x57cafb177513db9a9657d4bc5d441a2a69512c6b5a7a0c4d54da8dcf564752f11da8dd7173f10f348c75d55121d6c66b124a89f27f63042d448232d2c42a257a5448510a4aa24d15c9ac2a33f8e86310b3f44846a2446a548e8cd3390e8363a4c327122149a5c8692a29f4f4648d295095b28b5c493d8e82b7610433485138d3f560aa429443490ee7514fa0c8211a29ec74fe3a833284683aa659a832e441ad5a2544a8c742a34d2891d40af51333)
(br 154
(br 173
(k 5 9 0x19d091a2cd13e84d4417566ca48b8a25c6ee2e53d4fd466625268df55584954212d1beaa28d)
(k 8 13 0x3354e526669f05c9af0a2ae9f998cd19b7f3029fdd54e4990f61481106d13029fd451a15127cd78313fbaafea72a25dd8f3338d3c2572e18c4fec29b94d4e2f49f8b0cfc4615476a74cf464744744fd4f692c2a4a372ebfaf4989a2b93588498d171519fa4c4be9333b9dec318569c45b0cd3894e634993329218d4e430c65ea4c1c48eaf5262b49fb454e23d19094fc31866a9c9e9a3334fdfc68a1e2669f132c7a88a887b27ec2413459a20a4cd47511a2cd388932a33346d3d0631c4fc553f27e17cc63466311da8cfd7a0ce832558e931722f92d6686ea0c1053d66a54a7a7ab9a8ccee64b425cc617f5d4ea5d4f85697c75091b0d451a27e7112e630752ea7c568eaa885f2c3511fa36ca524d497c759784295b094fe3abd0512367a4c55a11a9168ae4d7ab))
(k 8 13 0x15abd0871e57b6116ad103392956f5b5931ec221c9fd65a27517a5653d21e2e584d163c3c415325a81128522d949f32ea7c757a13b052d4b283594e894f8bacfe3abdb4882932c7518b50aaad67f1d09f4890abd5c95b10e3ca9c1c4859f87194885a6ae456e7a20491b0848d2c14e819fac3052546a14e811450a24d59105d8dac5152d82d8413fa7d2ca632dd4e2bd11248882994aca24e227f0568b1d1b51))))
(br 152
(k 4 7 0x5c95a5d4adb4cd57a18e4bcc7432ddbb09)
(br 155
(br 138
(k 8 11 0x93538ad33cfc56a7b170cd5c882d862e09e8fd273f2cb1712f485121732156ded7a0f32127ecd2123c8939fa2f890e63356949deda2b729a29e9223a23b2f416bb096882ef092f8b0af7bb2e6569a39f33a4e2e16568eac2dda26ad7a9317782836d86f6a79fd0c526c62f53f13f569ac848815c89527d1aa7bd8952433f083668c69f25ea709eaf52a1957225439af55a6b068cfd1766866b456e0d1bd98d1723b3f5ea4f56344584830bdd4dd70e5d6c717106baa7eb735)
(k 8 12 0x4d44f88150435b069ea25533f27a2269216e938b8a31a3351a251ade422a2894f45e912dd2a2a189f25441b475619c9a96f5935e0c235a214333eacb297bc1a357a28c33ead1d0d11f8be8d5ba4c6e951bd8083515e96e5b272236a37bdd8bdd942864bb2eac2f4a6b44b652551bda3446aa29acf706a79fc14aa9ba27f43828939a91d17a5160a2f458a0a3ab463b430ea4748d82adc126ad3594e2e46949d4bd4e2dcbd49b475735bc8a74fca6868af66a1a28d45c4a9ba9f82eac13f554ff0a19489d58d12542f9175bead2611b050a2cd17add53deea2554376a29a9c45e89f9a9351a37b26b638ba36b709))
(k 6 10 0x292c750cb70a1638bda1841b1e6a5bcfc5466a638bd0bd32506a90a943ac67f1d0b15e8a0c5cafac206749eac63accfe865b8a0dd5632c2a1cfe6b15)))))
(br 110
(k 8 12 0x25a3344399b61195265654b44c3455c8d8a89f829152a42a63b315eac42f42a53f318e84b513298688d0e2b13940d68d58af49f89fab96a0b69f51ca62ab916e4a67e19a2a5633f8e84eadc96ca61a2b629cc74304ad062eb78ab24448c753824aa99fa2eb711abd27ea1965a79124154f226b6c7498c725ebd19a3362e41446a457b370bd46851a256f0d8a9ef090910934896b5d5e851526a90b924d225aaf67e0a9589274931e0d64fac6c6bd082b1c296c753a4454ac692039926912d71eb15ecfe7a162abb35053173b27a2ba9eac552bd0c72c59a575255155293948692c6b90cd216925ce773f19a429270d1262768929d92c70b938846c142e57136cbd022e41a6be7524d2218b9fb2e399269158af62b19)
(br 114
(k 4 5 0x9295290af40d29f5ee62b9)
(br 104
(br 134
(k 7 10 0x911298ac642ca6d0e65943e5f9f933129174be54cfd1a2124cef66345c2cb29b49619ecfd9ab7097389524e8712a54a4cd1a56c5299b150a943cceae0b49c54b1508d135b494ce241ccee6c715f9093e2d67e5353a0e23c88d1a6d25cd466663c5ba2429cd365035d2d05a889ad2e128d0974e9129f94853b353d07d3486966d948ca7c048eae9a838ccbe2abd)
(br 132
(k 8 12 0xa29c4c711b051269c80ed27058c83127163a4c49863a36b6a192b349a823e3c0358dd278f9fa364abd13f9b9772c64a13f08d41b1d9b25b2858cd44967e9309ab364b65509054dc5b8935653506b49969c5cfd1b255eca412765668b4a529318e863356e56c97a9c4d42f6ab9867e8bac4e20ab9867e8bb356e939b866ac42c59aa113ac58c288cc29721851f756b1a4e3cd60cd31da57b53af4414d2063b4af65e0c79867e63eac31f567158a4e3315)
(k 7 10 0x1f446a4c24e334512655c49c9632c714e11953cfd7ab50e2266332105291b519f8adaf4a75acf4a88cd29e4a0c3519082d71633686b10cd589ac5dc4896b6b8c9494ee4aa7046a4446b3712036a359b25b2a4e7f29066cfe925266a52464a5224e92614f56e2b65392683312127abb0d26a208f38ac45e9aca88bd20d499fa9c348ad2f65e4fc30ad27158a4e3315)))
(br 102
(br 134
(k 6 10 0x1293245ca7a29a32bd06b8ca122a52d12abd64a741194ccf49ea321233dac8c93e9a6923265a2326b25c8cb257aa72e650652848638c7969895867f3308c8ca8334ca55293)
(k 8 12 0xc98a89f94a8413ea70a163a9e073c7ac33f31d1ab194c943594e1473f2438f2a850a4cb9a9d8e27e43062e4b8f125219c67f6903597e92093c797e7e8d5e8a7142931429f08d50863c8f2558af6521633b07bbda842853b5392f13f38ac526c7046a9d42524508666938f3ece43684691e927158af62b192aa53d720e33f051aa67e2a53e1f40a3653ea4c9aa858f4f92882d245264aa91422730549526c7046ce60a195055c49784782e3e4abd8c8aaac2a12b415b3550846a4c5966a127ab9fd3d7b2594850a7c5089549c5ca78a14fec2bd14f5e8234b149b1ca7af67f251055081f526b113f27f9949a858e1394971e5cac439949bd89fa3526a15ec662b09))
(k 7 11 0x17b29125a184eab56e2f633151625e88ea5ab192a6222f5b29c2ca8e93f5aaf54e63a1886ca48b93d5ec556e0acaf5131511540a749f93e63ac44f89f96e9d9ea5213a9f13abd8a9ac31d219d94201a6ca4feae2a4b09fa75433d5ea9e3305))))))
(br 157
(br 130
(k 8 16 0x22f3727e45cc76a8a8a42c54cc644dcc76281c632b54f852633170551ba7d3582a8dd3e9af069f5bb646a94966860d6ed53345b890dfd8a778b91913f8aa42c50abc866e7f0dd5b9373f93fc59572ff17a184fd376e9f49093f0a7d867f5127f298cb34968336a33790a7ec535eac315263fa861c46eadc90b14b60fb191fc2a82f3eadc2eb51456322a33790b14d7834f9ca4d48ca9c0cda8cfe338b18a15f53dd44fd4e7b8cdcd8eb116dc593708923d3f199093d4de2e15f9b9adbf137dfc5cfe0a6cfe337350c9ba2ea192c949735663227c1653f199093f5fd378b9af062b53146498a548cb1d4ec9)
(k 7 13 0xbad054d26ac5ca67e0d65d6873518a66c844d4d60a8a7dbb4dc5862a9c9a992dd0bad068a192dda6d46e73f6cc641ae925249f546421498b98ec99293f1734d2429fa7c53a9eab98b5ce7ec78c89bae5ca2429506b649031707f5691a1aec63ca7c324b9cfd8e1e563035e0ee73f4fc65b22ae9487725aa896d720934f6fe1ae6f634b5b20ed739fa7c6a93302ddcd4331a9d92c70b15cb95bb15))
(br 165
(br 134
(br 197
(k 7 10 0x13329e354f2c50c590897b1612932a225d9a29d92998c92ea4653ecd9488ca53512429989f94dfc84a672f23a23294aa509a8d858b490afa9cc56a85453ecd94862b544f9bb295c929848486cac52bf290b0d7e7aa72db3364cb45854f94875336320c594d8449b073fa893f133bdb14a9a9a54c96d96c35f27e27d3fc1c65922ff334fc999269f03b4993f539ec2a29f388bdccd3f409ad6ed9)
(k 8 12 0x1536ca9c6c8f296ccca99574f84fccc4cc935bf4cb65302129fa4b1410d3ed92d94e0d9ab85c65ac5364b69f99a0c18b5f6484c91d6cccef60ea1d652c513d9689ecd5b2b918a9e93519a4b736c59493513a2539b96b16662b2329e8411c5194d54194961121b6d5e66b74f9ac66863cb54e464b721249a669f6c855cfe9f0b731c999269fe996ca615f3165a31db2c9b24d58b0e1d8f252c7d5cfe9f057639ec3140fb653e314af96e584b74fb64ae2a296b14146eabfb666608dafb1cb087e1b36154add4e5b418316bec9060ea2d918a6cd870e31f610d9b0e1d933f0d9094cce9361c19355471e4a533bf8b0b6417f94b165a4b5612e37f6ceaf0e5b48cacad92329aca49a8c5d584eeecb8ead6f33aba7cd74f))
(k 8 15 0xa4b241acb19f853c2c6e38ba8cfd5263b640b764858addb33f4f86ce2d8f052a29989aa7d514a612063b16934f4f52982cc418f1da4863d267a093c5b1d29668224c766d24a489cd267f3d4a5925753d09360d3e63d4497acb2162863cf420a60eeb8b9e82eeb1829aca90b6c7a8cfdba50d171726e9175ba7c6a91d336921525ac4ff172f2ef434fd258b518489faa420a66d252650d4ec722e45c628570856e9432196c6bc194353cfd521065b0b6a1a9d8ec90bab164a6eedd26a6e9ad5224e2eb7129416922eaa18b7c5cfdba1ba524dd1de2d4331622f51334967f23a9aa524d4ea2de0a29a3760b3fc5935486fe6bd597112641b344187fc593fa1d445b98a5a8a19ba1f418c5a867729e2defe27f5116a81a1a0c864996c484948ea16f4982cfeee09aa0cea4fca2b90c528a0b49a78cd26a90adefe6bc1a7db319))
(br 61
(br 189
(br 185
(k 7 10 0x10b0d3cc8453abe8c93f86c2406b24ceeb7868a78c84853f27e775bc3490c66cad90b913c778685f57158c1420ac75886b4fb6632334335621631d988a79bc146cc36424345b89badd8a22e8131d63ab12a3751963a9e13510775c94a1ac7f64884b14215726b29e6e084ae5930d1626a92632f3f53b1c498b935a7e3315)
(k 8 11 0x1254c47718a53d844354f190f7abaca09f58a135121315b095129e3337037563578289cc15159282c33f5bb661a22f3924286927571b33f8ce5c10558a4eca26f2118e48453cfd8b510c74988953c54f7a4853cfc49c65b22cb370d986d847b893869dc162d99f8fe4844fe0ac749c64778b0b1cb88cce49084fac5273705ca7e322e61b978a9ee4349f464cb9dc2643bc153eb13dc3267e35719bf864c3458c672e2427ba245894f199bc569210d6290d0ef1564adc848bfb2e771376aa162ab919a8b90516b8c84feef05cb9dc6ea2e5760a934fac6ca065e92895846e9dd6f0d0f26485c99a9f58c65b26b))
(k 8 13 0x45c3165a6cc341932d3661aa73dc233978b864a9f2d29ed9869fc364649b30d5391901dd932d6292d6c8afa1f8f3f896b24d953c34778b22e1b281086a3592c753a0c18ab198a2a315198b854d92c51931525ad9868c53645c65a9f0c5a997c84a6f173f94f7326e2934f29ec56c9ca27319082cfe337310b37233978b8094d3f56d9848776e81de12c56a8314eedd0ef0964ae4106cdd584fb75721a4d59dd9206ee5d3f57082d4420b51dbd3f573f6cade1a6b))
(br 134
(k 8 12 0x6c8513646ca5cdd54b144b9b21518eb66122a28cb64a88b6b14ea776eae4153096295118b2d07542c64506a227c818ac2572d50cdb08c5109319d42a58a31c3c6ed24ee11b5f2a44c5bf3a94145e1ec59681d662ad0910ab619f96196aa5b2c90c9b08cd08d44b161222ad511584b244cea2a08992766242533b9b746a9924a428b142889d40c55bb493b89fc646aaaeb28d58ac250a4cc375724a6124f53364944449c65a2347714f94862b75329f2c26e909232dd1bb5113f6ed853e7104fe5d92374c98497599cc4276661ba9d2e6a7d45619f8c92748d26e4feca1dd92dd84a05b2b7)
(k 7 13 0x1514b4a89b31915162c24365621856255f5bb666e848c518a42b745b84de8acd3142166e0aa63b9b7592d98c8a8b646cc5416f1515a848cd112b78adedb3370dda4891184588c219a5164c54588c20c96e98c755485c8b16695162e648a98ac928e0db3194fcfc6a89eb24c582827caa3cb64149c1c55b30908ab26926cc166e162628c584d242353e6489f3259a08d2c502b782b663317172e5))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x80108000000000000000000000000000, 0x200228402a2a20020000000000000000000000) :=
  (k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x80008000000800000000000000000000, 0x200228403a2a20020000000000000000000000) :=
  (br 125
(br 134
(br 59
(br 100
(br 77
(k 7 10 0x17c629ee7f6b60c928d95b53d28b97908526ea9ec866e1827397d4c60843d2431652d99f90125ed987d0c274f62dd0f15260c96923272f09f8cf2619495bec850f6c9450c6101aee5c673f29a27b3fa289fa7b97aedbc1473f3dd7c10598a74f65289fa4a9560d4e2333)
(br 81
(k 7 10 0x7b0d991899b367f2f11217c66a265e2432319aa0841736cd97cfcb22d7312662d72f93c8c2249da28994a891e5d672cf6b97cfc878d0bd54844ab4244999fb15b20a1d964e21e5e496673f66d841ee7e4a64709)
(k 8 14 0xe224d144a67ed91b30f24e2bc5724e5968b9b0d24392e8613d65e433f0afcbcbea67309eaf44867a67abf024a46264e9fcf69228b0904b9790e1accba1c865ed4365c673f6cc8c16e7e365254dd27b18cd0cd608c1046e5ea6af199640ca4aaa44beee93a767a1537708d5489f9ac4f67e330678d4ec446695213b3f54d25c686bbbabf2e21ccdb090e6612aa90a94693ac7abca29294f6424f56199d24585524e98a4252ad9919ec2a7779b8c68117759eb66ef6f9189ed6c6cc8c48e8a144a51b289a1856ecf2f9ee346695a0a2acd6c8299b438c86cd8cbad0e7b7705524457ac6a9438d93c8892959b61938bacf412f9edbcadd7f4e2878f93e34668a519a694bf521742bd4acd2b6799eddc2a65e3c9b766d86661b2cf121c08a9cbecaa53026cc8e1283)))
(br 98
(k 8 12 0x8cd0c931096aa5c4b99e52a0c0f33324d824ccd54b909615334f484a4d4a4cd37122931aa9712e6794a8356884a948284dcccb6c14fdc40d54ba454624a14acd28e5b370bbcb59a2ef2d9eccc334a33d93d3354b2741d8c9285a6a6cd28e5a2a61fd4b2d9787b0c6498f77719a25a79b4a9497d3666525459387b0a394ecc2667b669412c67b51d144264a9512d398d935597a18b79a5bb98d539982c397b7aef333d8a125d472f9fc04a1863978a998c939b89094966a0c1e45766a4d4a4dc5965f434cc137653ca4d82034b365b674cc4959a15b5390cdd9f0f)
(k 8 13 0x4fe870113fa1a66ad03cd8e6e5dd8f99a0c4499e3c94a0f61ed4a83aa815f999ee7e67a1ca28449ee66a580821cfc349cc49a94aa8753492d6a955ad89ba67556784b4ae8952a0c4c8998c69fa4cd20cf366cb2d6aa5d5acd10980825b0108596ccd5b41a244b426f2da9893a5b69a1c04bbccd06a56682da8b2d4857b25a56c8c6688356ccc45a6624264e5b5365e6f0f67adcb184488941d541135541a1f3366822e462a68b4684922d2ead2861e48925d270f15f49c28ec6aa94646354569a52e2ce873548544a0db2bd24e26e66294266669b24eaab18255373326650cc5ccd3612b33b896c62d7199809a9b4accd26794f84cd26690d9a183325325998a5459955a22c65e5e292436684b6df2f4dccc9baa6334b7cbe664dd4325f334d98c0954d8e45859a26d2b713ca4e1ec1)))
(br 69
(br 145
(k 8 12 0x13d4244f6a72113d648a55d93d2b55f13d90a0d7a282a2d6d2914a4870a14a51a42ad66cf42948d64b3d5f812524a451a26c22ed298c8adac7270487477764ac73f9ed24aa912226a2948cf044b56aa2bd5acd9ecb49aa5e1a49795ca1d7f2e0c95468695334a2cbeee2f6bfddcc493d5feef5f17761e7b5323256cbe422eebfd8c0bd9e8fea6bb010d7a66dde7a18c93236dead968aab048c8bd9e9753898765c82e8ec2bb11923343033d1d86de19495bc8aa994baa9a954167ac925e4e94307d2be5ea657c5e65ec8d8421f1b3dc3ab67ed9)
(br 147
(k 7 10 0x5f2243265e6ad2c1ee9614b80b34c149e4c31a9a4845ea74cd0ba3c99aa541852b34a3b052783192212c9122cd528c9146cd4485e98d83630879a57a5b8a52136503352abc548a584af40bb194e953496486a82d9064b18e5e8905b97a959a4a58343)
(br 159
(k 8 15 0x32e48525b3af6366975519b0130e0753db245e31663a3b2666c18d9218d12324bfa3bda8c306529685264a9688e8a4952228f112ead91226cca448c94334a488e8a62c5274ebbd845de32569471fdd5b32d318c91927b51d8c90abe10e3249eb344b4505d67ac92ef1a27b8729b97aac855e16c4b54bbb92d046cbd2290c470e3644aa342f512791475e96caf8b0ddc844f7472dbb84867b1137f2d13dc6a03af0aab665a90e8f0f753193d27b5524b9706caf4c12bd1d27531564d44fca6c64945e96d579b329649654a42bd9e66cb60236494d94b792966ec72d0a9af67a27a2f6b7b665f815952dd095b58c94d952dba95c596535f11a9796582897a4ac90cd448d967c04d215b2da9abf2e51496cf49aaca2d923291559792f26b819e8bd30435ab65a2c6649ac7994b66ef43)
(k 8 13 0x33ece871632b75392a54a30bd20ca316c60a4e534b0a5b66622cecf112306ca26e9347928a396d0c336b633461746330cd8498590d6d4a0c68907ba6a634b51949090b25b215d76af17a3ca7a0bdc3a5cc1ba819d7b47236922038705d3365b4723490a5aba9e47e4f50127b8b65c5a5315e8a52f583472d98c4b72632479336de25b935292d4f70e174c912e52b368e83a9947171325b218369a3c64304c9b4ca4649490af976c86c85b42692c12a631883526d2bda3c3c28daa0c6bd2dd9a2a6d5b2f6f1a331ddd2e101a2b354a1e46857731dbcaaca46861e5485298cb74760cb6872f))))
(br 79
(k 8 12 0xbd06320d52d50ad548f252d3ac910a548d55c8d92226ca75923655b07343a141cc96cccd99ea329d629ec5c92a09b99c84a10875daf59232426cbb309224ea1c9562a9427ebb4392a133889769d267216484aaacb92f41553f438f2bb6c83659279418952f5268906b9795a1ec3165a1e5b26b00fa54f20515d9e50a44496cdc51e5b8328ecbb5f6f3f96d3615b330f23f912bb1123ca6c2549b6c813ad98c9ac95b184e92a890469b999ecc6324d92862b4206ee9b999ac4cd4a5e9e408c5b50c1991192ccd369539851e7e0673f226670501f4da32950594289b4a8ae25407cb6124595282d87d2a9b999e526c1)
(br 49
(br 94
(k 8 15 0x25d2f21c91951a3b344b88324cf2438266a3aa52e8366d846497613a0d5b5aef966b1aa4e95546b66461652e4249d0c938b354a2349314728cc49889d235b3230419c59aa51784eb242754a2a4794ba0c2950ebb32cf41a5920cd2bd1c66a9299c3d264bc25e73999e425f5348e922c34b99a1d761524ea1c9793a07e3719d2ecd25e7941a24a38c19396350e7e146c91830f146bba494750c235772327e87a5d8a347232248783569763d1a5d07190978488d22428a8c87a5db228c366464bdd44989751ccc4b90e835492f1266b25582ad)
(br 74
(k 7 10 0x1013149ea3227536c90ad6688cc3cad608c1a4a4ca9a5e13d5568a90d4d639f8485928906707e33ea592152c931602125a9b068e9b99c4455890a6c22546ad0b2cccd248d333daad921e45bd9258e327b121a9a86486669b6090f21f2119287c658ad9)
(k 8 15 0xc113ab0a24489824ea6c6498b1918a2ed8233cc521e56b04d32d2c690a5e2c6a5a8f33d184be8f33183639f92d0bba994bb1cfc4053733c786289b60d4c2458a60ccc7f11051ae4c16a92117682d84b3c643ca8699a6d8a3048d1012ed721766560b5496888cb6c243d3f8c9334db175620ac11925ca34465721ad0560b54a193f09906a232db093f43e320c197e345dcfd36c5c7b641e417c979fa443cb058a9327e19ecd3556e2b5820f6cd1933d26c60a4e922e43f92f99a7a0ea43a24b6bb099a6d72cf20220c099924654b9d48334a4d5acd0650cd44b561e3557656b065a304d5484a9cbc648c9b584db244daeea630545b1cfc4fc649967a12f5db55120ea49355373388891a0cb912933466d14ca82b2421c48cca816a92f51410cca545132346aedb2a9)))
(br 159
(br 94
(k 7 10 0x9192e60ab44cc8650d2310f33348bab649ec8c338e73397b2451e325ad230bc2892f334bf196485125d5aa3099b5467a388d06b6ca8e3528a556424a90f5356a4c5149221ea61ac8710ead10f3d044e5e5e2767a73998a9a1ca9c84b5ac2bbaa66acf49ea661ac7e4cd0f2f9181ccae51187438878c97d46bb)
(br 74
(k 7 12 0xd92355a80a4c80833ca5c0aca6ca4c1ac876caad5acd1264895ac11534cd014db144e89d2455626d521ccc0c6542156448304e7252ee4f6de334dccca388869102448f2ab0f60b27b2b416f269b19ccc97889464f7230ae3da8db2c9)
(k 8 14 0x2c6d9242a8882d8497c65b2bb0f62f6871acaf5d95a2ef2d4942ed832118217d761ed5f2f4dccc314c9a29b2192d955824b64ab252a88d9cbaee463242bd932115302f4d9ee02364af64cbe664325e48a421929b2b45dd832f4866624499c144899799cbc42aaa64c871e1832f04bd3ac912d14bb860e5e5f3319321579cc5d89b2243da344a646ad64a8c5683560b472b5822674729682a8b0162a4c8284692c469ac875d8a4cf410f3da4aec4091a234d62b50e1933d3d81aa5f4090ebb13ac94dccc6613ac90ad64ccc13d579b26508d2b66b2b6bb8b0c44a2b672f2f32ccd927b01949633151469ac46a1db2bb218b911a6aaec56b2546287010ca1ac6556b343551256b0526a9)))
(br 169
(br 29
(k 8 12 0x41926871b3050331ec839788324d0e2ee0b6105d21daa89030922af41926ad1822b64621c8648cf62ecc908943b544b8ad918b744b350633cc10ca1ed1220d5acd49aa4438cba1e462185291287398cd21c6c82959b4799d8428879528a512e6cc8c3a0ba9732cf44b90ead0c2428573c8794393d26651f0a9e88c6cea59a894188710687b344f66621d5a8795c8795a3349af45b8608c16490c734484961e892b52695)
(k 7 10 0x999ec0ba893d864ccd364315a4d89b579cc91886304cf266434d8c9182330c9199e4828cb233daa45b98248d639e9210c5808c164ccd474da545684ce4296c953658464ab43065a99a6c664cc2b59223420c7e815d8cd5213424f022192e8304e91ec9329eca38d94cec2585261d43294a12e6cdde46839eaf59a10914a67abccaad060c3e5e1935543c9899f5925f8d908649474cd8355182a592a6d2a13))
(k 8 15 0xad25e5688c9aad991aec731aaa318a314d2305aa9315a1aa568ce461aa89518892b526a91463052616ea30ae93cb833cca9356862a8c52c34d0e1e938ca540ce662b65b6672f91833ab523558892b456860a548cb361ed54985f25cad51af44b4239b82ad826b0a0c3d5673a183da043992a13ac9254f74d5183dd344087ba69214a420eee5550f1953d2b6b62a2849125fbdcdc6085f6a8a918a60a055b3dc9d279328e424c2c943dcb66e3544a94d519067b93d8c3064e3165a31460a52ad348836a8a53065e25e4be330f14a60c9d2a1aa8319e60a4d522d649db283304a55ed0c7767)))))))
(br 144
(br 130
(br 153
(k 8 12 0xc92245fe6e0d37d9895b56449d4e4aad2623165453fb8b364a0cf306a7250d2306a73156994928c6d558a324134c992897d558b973b860993250793264a24d5daab15364483096aaf14ac515e4965acf25a3aa7624c49a5b712ee4ac156a042bc91aa8535829b9c860a7f730bbede7e55582306ba5d13f4d9f5922bcc93055a950cba540bba4dceeea587919d367d2b5921254dad4245926ca958a4943da5a49892cb5764d09333893b8ab5829f)
(k 8 11 0x88b04668c15dd44ae92226d11199a69dd92232b519284a942695a233733985b49b053e48d732aa649dc4bcc6cff1e9b22227cb995b5349d6c648f36540b1411b834981cd7b52d5b65a995531e9684e4ad49e5ecb539f898dbd2d52646cf1822df8d1f592152c917f5d89927f4d64a26924b43e8aed55023053e9b09faa87d27f4d649dd8a16fa6cbc09584d35933b20c60a769fa4c5be9a2ee7ea30bea68a6b151a29ac112fa6b252a5e55b45c8e32d9))
(br 135
(k 7 12 0x4d42955b6285bcc63dd35b32f0c54f8f73b25e5166e5143bcdc92cbeb663c9f22e96831419b909306964d5414dd4bbd93726f5b145adcecee17ad93153e0c5a2d6c2b325adcdcadcec629124dd5a49e334bc18b2d1498cd43166b4b0cd27db216560c6427e8b5b62ceee69318aa315114d6cd54a88d9b9d24516933bc3860aa2535b2adcbece2a29b096b3ecaadab66f53)
(br 140
(k 8 13 0x4953d29ab884f8f787aa84faeeb616fa6cb5356ccbc4f8a6a7cf6ad8c90f64b5829f6c83da82c930f719ecec2f5762f67b3f0c597a0cad94d335b229acd9e856ee2ad296496b75514d9e8334c5bbd36e261ca0dd45de7b4daadce7e05a84d60b16e69f2b65367abf845a5ca0b3ee2ad19f399da4c4ed2e015eb566dbe9b2f05eab4c9a6cec2b66a4b464b36df3f6c94d0c9dbcecb585698a64ddca6af6e73f9ea8c57d5d9a8aab644fdb22aad962d16de22c139c3b65161dd8b450bd18b73176d9bdcd6b6021d7d7766cfc316be3140d243afaeecd9fedc514b19ca2cbb962a6af67b23)
(k 8 12 0xcf13f4a6aa9e93d27e9db3e4aad17320d51928c99eaf44192a4944a93b6a64b3d6482a6a0d36aad908906533a569b3d56b34125b99754955e75aa8d9649355253d0a592a7ac90b14bab57a15baacdd3b1832560c4f4ad528ad60d4d3ec5026d3f336499e041a7e5ab912b3d19e2661727a5ca6d93255a92524a4cccb7313392a24254894f8895d95312a2a6413ea949988b20e968964cf57a3243284accc07ba8a7f739999593250c6d2454964a989faa4f67d1a9a98596a76e956485acfc9f93f33a56733d6689f13e27d27731762a72f2a73faa8c95352a2ab3f2fe54c9fdceab2d10a529f48d4fa6c4b81273fa2d4d4a46854e7f554a86ca953f3d0bd4f84cf2e4fee72526628e7f3d6485d67b5304fa4eb656d3da9e4c5ccbbd16de28f272f1b25945eddc3d9262f437a1b987319710f2639a4ea73faa9dd8b11))))
(br 94
(br 140
(br 159
(k 8 12 0x27c4bd243434724b3da28db95ca6d25b28b182bb1925249ed14b3abeb5a38cb9693168f2f16b3d5d959334b5cf46684bb567b452d6c67328a5167a3424a692636c8afcf432486d955d0c97862cbef294856b64ab18d219aa31ad997aee7b2304bb644f68a19db38d56812e964fb643343cad742c3cf6aa0b0e649533b34c4a4aa6cf45ecbe4f925d0d9c3053e19d61534ae62d2e8e931b727acd6492d0c94ecf49797d22e7ad925e4bef233464b667b232882bd1cad4b82b98a16b66e8484b16e74718a978696aaec2ef3ddb96f51c2ba933d66b24bea3)
(k 8 12 0x4250f09ed8e4e96b64669276c866c96135b0a6d54a3a159a4b45dc9dab6925a4186325abd9174787a5c22c6c9064e49d63398a3c2424b47849aa8ba189f2870f49b04515290c6b669b3d93c8c2544bcf451c965e10b692aa22e8e973065a4b525147968a598d970c618cb74797a5d318793d17c50c3895b2f9ec8c6c85b11a9320d9a8928a5a9b2c193d7452db212f5dd6e461b2ad1634bd174702ba2e8e1174797cb44bcc612f6cd0f2e4bd7b2c6357068ba3c3d2f35))
(br 136
(k 8 14 0x92d1c9ba5f2d2622953e56cadcbea7330498a33ad1c33546c918abb2f92f5cc2868e754b849a1ccd52cfc9f92a10fa9c959a14741d4e5e25b4b083a9a672f1925464acdb0839839cfd932f27c3364a52e6293b999421297a88c527f316c93f09751cbe5221e9312e4f9936121e25d464bca54c50797999dca9897a2d53a381864a97d154a2a6a54c65a14ac915327c079baa0ede3eb254b712ee54c365077752d8e6617628d5345b64549b2c90a319e8e12f4393aa34cd535d95312f66a8d925f0c6499339784598c7324d3e03a8707d6ca2c4fa4ea6a512fa9ae616b51905553aa5e7f3d083aa94b9884be6643d334ab064a27e022d4cbb459689f95f534ce5ed99e92d177330c641cbc4b4614185d4e92d0c683235768706549a55aa89)
(k 8 12 0x1350a59ab142966b4918207931d0ca562947a4cb42f2a59aac243ca69957325b6114766832b565a89a48c9161b9d1c6ca2427d2fa389f2ad2f2492f6ca967b270c158535568772953f27ea1d145890f3b89756cd58a314890ba4bc493ca9452cd451d461b252b2686364a35854db1cfe7b291454a496d855a0635692f3ba7ea9d142a75b5d94356d5b35628d9030b14ca4bd12bba4c8ca3a460cd44d1d2648c54ce65c6472f5d9471ac5dae25ce8e195295c54735cbc529734bd3d9fa468704f6c73b5ce8e95a293d063b9aecc913d2b67e971763b8ad3265323518aea9254d2e57449b35135b12e335134d173a3824f4347a9b061f25)))
(br 84
(br 154
(k 6 8 0x15acf056a4cb16785acfc28ccc1f6721855acd92c145d8ad6793d10f4bab59b0916a1335a9ed9e4c44ab3c50ad4bb2e5aa12a5090f929dd9b11)
(br 159
(k 8 14 0x2a34913922d9e234d55d85276e9512a9931b392b5933d0bb18c934886a99a931264d880e6483750cf49d7d6a0ba56b2415b7580b35462bacd165568b6989b8d4e5b310a1c0aca284c0d7c2ee46326cb7719b47b9d4466976335934999c944960a20b2313b129ab25a2867c14d548864a46142c992b3547091aa0d944aee0a2029ecb525ba9313353227b2d28a5ac96c608d0ca43086b566c04254860b21a487256684e8cd274ee1f49d9e90e0ac90d544aec6493d21c956a84eb242e33dc5ae63046bbb98ccb89ecc6be27ba30219ed9260e5eee4c525406e63382a6e66202cd112c112564d9e27d470f64bc0666b5498b512a1b79ea560ac91725db5420b33809490f73d0f60554a9ecef2564b354711)
(k 7 10 0x3f8b33920d0f92c243048ba28cf192304ca6323e4b1112344846a24669964a4bc44a5e2fa632ee672588b544cd3a324bb9793b19e193773197733928d95cc5da2422c6cd4e733d0659cdec3b84ab267a4e44f6eec9318895dcce4705)))
(br 79
(k 8 16 0xd95ce1ed5232254b12e49991958ad5aa09d1cec649eab0904172e276ef338892f8cd358a7b1115c8d94242d5724ac45aa13b0f0834ec441954312d88a4b533992621d070962a943052250cc95a94916a60b266609139d8c60d0c58d4362ca43151a3154948862cb549a2c961216ac920abb16a4f49b5da944eb042d5921053ead49d629827b1775a8c116a8d2d8b518b98b0e9bd2cf63051609b1b2a2cf54a355128714a6089944c1576314628c59ecb4b38912d67b25b183e93a7b11a51c60ddcce9b092cbd4a608d515d8296512bb9998c1f45a8b53e93b056484e9ed8a4952d12a9d609cc1e49560896c149562a4e2232464a245e5296cb042558218a5acf462b64f7630a28875ab142742867a4b602b562dccf612a58d8c2928544497cb68f73609cc12a58ad58a535290ad4b68f7360a4e333f)
(k 7 11 0x445194244996a4e5620b5829664a10f6cad5258885eeb7230b5a1c3c246d9588496e67b2c56b3f8cb3c8889d8485ba4492a230143cee13d4bc443c96a84c953648d0f0ea28d221b25d1796cd3416731d8ca33da76033f8cb14a3a4a43cee246d925d5a51c87891929de2233c349432c95b3f27f8515a50e5e6ad342b67e0b256b66735b0b52446357156b667f3d019d26c5b98a4aad2e67d1e32cd))))))
(br 129
(br 110
(br 155
(br 85
(br 140
(k 8 13 0x1fc7d2653ecd244416921729f326ea48c2b0649a4b130858d3c9ad2e226dbc96327c64a5408ead6894947ac44893e1b4a5c459305b2b6416368cec569824fd920db3b68dd5621955681b687635c91b4105c9435e55b75b1cd40db415cb259a15acd304b3a86c92360b15192608bd3252a65cd1588c93060a2e45460ac920acd2c633505bddc482c269219b6920a9c9fc304ea4f9922319260858e229f66c34b1909c6945427362ba82acf43bdd0532444c93050d2540df2e2ce19e876368ac45e909273116494b44583052ce1da865758241612286b6e0434a3ca1b46c6cd36d1c6697f0da6697b633582cac456835ac4da282ad4cb345cc6b58af6f2595732b219ba72d683631750cf39b28cd2f69a3426d2668f4b06d458ce58d2217a6b56ceecf3d)
(br 77
(k 7 10 0x2c41fc67979631516a0fe338550753f99e7214359c8e7f56c5562d10b113999c164a174f70c272c1472ac62a5442153536d1c36858a06a29110552efe4946bb9a7e22c12660c11860b339293312b518883fdd40c37b828d158dc40c6913a86b66d022eab13fe2e2ac9)
(k 8 15 0x444d11558881aa7c88db59a1631568ae42e85ca7c2bbaa66bd20a4164a5ccb4e2c2ab4f344cecd8cb9a32f4970b7b8a9732daa59942e9628988b24255129284c97b2f192304c9264c3058a80c30599c941921841b486b968ac44ccc305272167c98ab750c30598dee8e2eac906d5cb4505266cda08a08d1ca984b919263498aa347cb8a0d8cb6a825d6634768decaa94105cb4683afb1e2e5f153fd0c0feb18a90d15a524ff151b214bb9d1c2f3734fd8cff116691522b110ad8ab657a2d408f58c56937b06540b6488915223475565e3660a7b98d833504d5518889acf419d021224fcce6536ac62ad95c91528f111098a849515b1a7d4788ae59a41509213251b284c544e67a9a96936533a8c457a8d)))
(br 77
(br 100
(br 49
(k 7 11 0x111494a3967a28a3414d1a8c646c846dfd465fd098291969c1ef3f71b3c5429aa09de3208dbac54234a3d0612237064c48ad05adbac65464e442687311312a73999c94244d9308c29527b51c660b7b18a0a388cce5a4151120b511462726927e0b33928a1a8c9d83f2354767075a98a7cc4d3058ae2c0f61d55199c465a5c4246e36513ea8949316cad9152989312295e515321465f62d1e334b)
(br 61
(k 7 11 0x49553050814e90d4655221325466b646488a337122309a8b149897b4b61a2129c8fb6d20aa5cbc4acb6221328289b810fe5166286b463347098ce6f6a892586860a5b6d18b5188ccc102799893b4a89520546040a8e770914771b3828d0fa98d1bddc464d87aa9a33b978304477b344aae144bd091624edc66262e6e0b15)
(k 8 11 0x2caa31418aac45885d978b111558a44a33adc42a3114565e990a340911348194a3655891197c14544ce0fe2c5471196848c14c592862aca690d662ac6322a37518b88cb42a58b2516220a692343e98ab1cdc640783053e5f51888213463212fa7e1c82d6c364a3b69a784965b8d9e2b3b0ad3c9320a31103c90cce778282a2914ce0b25105c094d9fc67060ca790556c983ad9cc288849760a1e5327f02193482b3e232e91c3f85115199c14e653a98b1123051058c884a50918892f8ad54546224152f8a9e6769f)))
(br 79
(k 8 12 0x54cc198c4c6228c8b18acec8a9155890520b156c892c16121269106748c144896ab1091829351230510e04988674898cad951a5cfe32455092a6d915306cd66aa954ca1458ad4b882da9635d6c1465ed9a895b84a4622c50359e6764543cc64a25340a315aacee820d6791353c83cd652f2674b2e98c9dab254519a58aad2d3b97946221152326d3cced6225b0d12da392dcba6a2ab2fa8c44316a212b811e68f192121e5627b89ddc65f154c95319c7717162ea243d3331663112aa3666a2443c9330f9889cc3e671528ead84468f4b9d891306d9a8c64204916283c88154cc45eea73999c960ac1)
(k 8 13 0x109979ee6cae4256220953fc24ea18e1ec52724ec6098a911d4609a339888c52b4b3a87392725c53f488c104e6ea7fa1b455b5318222e8e68cee2a314ad08f390d6629673143e98b9b01e0c628d1568c518a793468f3b8c833a1f3b2769fc64244ee2b5679fc541e6620fcd70515ad10f2232a3d6d220b616c88a333b2e8bc3c828c143c8e73b178866787b15264cc444db4722ae5131c08989b4f30f22a1b4416f7759293943e3222a751153ace4e50feac90554c3e62d1222464ea72b14f6b1)))
(br 69
(br 197
(k 6 9 0xa3111529620c63aae415af53e28d8d20ad91a2455922a7091728ac3d7b2546d44435159684ecbdbac54f792d0c43417a64b66a3059193d03e9030558d464aa9)
(br 173
(k 8 13 0xa98b192d0c36572608889e56222ad95ecd4335726086091c61d6366982792622cb456207b3fb453f6498348c9d95cbc8cdd8662a1a7c935ec64a18c1222bd9a8bd1827d2e45ecf482b66320d982c8c2c4c12f6a325272928bd988bd27c6493f3b17a93a1c6482445190c92f4649f4b98cd1d3d2be84a389f0cc7b098a7db3358a9452a29ab664617a5b2a70f0c93356227d7a7f1a25642f62b533fd0d350b60fa34af4fea99284ee6a66ae4c109a956764e5a2609710daad66ac413f3b6c9a29fb2633750bd2a64a8c8bd11ac913b649195e9268a0ea5e992571458c9542c57a64a34da119298b12bb2522af)
(br 157
(k 8 13 0x1b2bd11e326ce51c7923cd1324bd23c64193758ca4aa911519a3657a46c466a1a2c90793448eb11921a2c93d8365623c9f5314f88e33a32a2546aa304414cd2c5318ab64468cd1b2bd238a9af4c7119a82c48fa319a33562675d35ea3c2394b14b23e8eff318c94c4955219a36622b93044459a60ac41b29f88af66a29666ae431b048a9511e48f28e27cf24766982b10273a8af56809efe5730652efe23ec66d4faf44f9790969b6cb67165b3f0cc6c98c9ac4c456a346dea628c64d9efe638a9470d1b662b7556467d3e324192608d26890ecab1baab37f2ca162ad0c6c98a88ad8d69a3d9e3343)
(k 7 13 0x28e88cb43a965828bb9054fd345d69a2f66b7908298d920b94fe857b656c8b904fb366ab10b159cd60d66347af67a0796693968ac44989a9acc6bd16209f3598d9224c9889f3598d7a304187ce979437066b31b2417760d921b53e6b31af4ae0c6bd0bd4fcc40f623d1864d94d76720e843dae2828d10d663648933761a4d6635eabe8f19))))
(br 73
(br 157
(k 8 12 0x11acd0d924622c52325681ad9b19222319058cb64233059a8c71560905152cd08cb341cc828cc16b62ff19a196c3b909122bfc46c241509123119e89118288833a449b8118c8f8c9ad8a9f1b25498a0e63dd9cb1e8e3213f1914723e32c103d8cb14d64944698b150adba93123ca624a7923c548aa47b04a890f1512ba44f247b14d719bd84698b1517b2b967398d7e4d672a2bab5eb3decbdb277f2d83693ecd2c625efe415afbdb14d719a1ac411a5f119469d68e4442322bad9cd3e56c8cd0e1e09eb162250cb18cc3c2a6128cab47611a5f1827508cb04e69f143848af8cab4d6bd)
(k 8 13 0x68a1eb1082ac6323351a5314758854a7d8a13282ac5826b046622464a982b04a69193a8609d4465827382b153e27b191898ca644668e9c9318790fc4854b04c54fc15623141e51a4642f878ea7d0793653e11f3d8c89f15d8a735e826672b110f11982a7d62cd082ac6322c552c10ea2c475267052120ee430de239f11960952334fb14f61420d305549190eb3d0661dd1915c1522c5111a68c53a8c19a7bd81fcb9de0ac122a236222eb05152998c89ca8f0520a551058caa58220b614444967a43c914c99582c658ab10d927b19314e64456508cce4ceb157af4d75b1826c939c18d91832d8685ed446ca7b3516a4f95ba7a7ac58881ad22c11825fc3a87582d6cb62a4134446e33f33a44d6c527e6885d628cd26aa921e1dd22c54c89c95b651834706ba3d4456e8ecd82ac4468fa2bc306ca2a51a5f35af6334b))
(k 8 11 0x23228484b16e60c31935826612c52322658b9b1d884a4a0ee998ab149896551f2e51f03192883711a4c97d52c90cd3162203ba458a570cc7b8c90f1d42b83ac443a95b19319ad7a1196295c8c89cc6420633652b8914698c212c566c5358b2d8889d18a42571c0d445c8265538113a8498cbf478c9ed934b0a96048f6682e25748a1f19629112222c633472330f10f8c88caa43cb647615c8d5fd473598d7a1d477115b3965a39ac44515056c568633a988aaabb7a087bacf412c2276322fa34d66322a51d658c91918a3170e31519b3eec7618a772f7610b2d1f0319359ed933b)))))
(br 161
(br 140
(br 163
(br 85
(k 8 15 0x4b4306ce588bd213699e8c1428c74ad941b57a335921b56315182212ad4e40bf8d9cb04da4c4ff052729692aac931183398299b0d08e414cd3193d1925e9d535273053f93920c416731d075b39628a9314e60a7f2de4f6d64b539dd8d12b3855949cc173e4ed3123a58cb4234239d4b1256ca324b18a93b82ce6ce6dc680ea4f9b57a873341b58305087a489aa0a4d344dab1b4a2c8e99a534a8cc45ea3a3252a0db1558ce6ce52535182305518ece60a4d458ce458c58d9e73b7135c4905b2a0c2c56bb1c767ad916a303675ee622deb1883ae954a7b020d9c0ab6c7739a91d2ca8ad9c60c167341)
(k 8 14 0x4153e4d13e79182334828c2c158905648b11628d0b1d0da57a8b05727d8219a6727d62164cd3093946a4c649315e936165a8ded679da8ca8a5a4ddcc828589b4d99d9391059cb642ca98cf456c157a4550558da78618d362a296dac416f6e1ced462735b139bdcec4ee0a9ec6c06b1f57b6506b48ac676414bfcf637d749a5c2c59e3342c65a4edbe763033902baf6ca3156225b6f5ecb619f6f5ecd73b4999f27b6f024ecf659cd6c8a867cb421d7a67ce6cf6b458238609e526b12e64e6b69f4dc3c439054f9264c5390c9828cc4266259e7293ad86327abd8d86799a2ca68af67a262bd0e194672c982a2c9692db48b4cc48aa0a417333916798cb786879aed683))
(br 187
(br 85
(k 7 11 0x14113f48dc422e963244d59b712971d3380dac94aa0a63b28c7334a0925b8a46a2cf23a23b05a89050649838d2f60a6bb2945192952c6624149fd2ca5866d2e3a19a632973fb8dbd659ab644c6825645661236e6d922b32519a6557227ecd36cd6c65d436ac458992608b167c167315)
(br 65
(k 7 10 0x992345953935a8c535468295cb5882b6516330d68d846b66966308b15d460c71b1319cdae0a29a476635113145aa2d9a5af4b59391739bad8810475726ba8cc4a8a6a54662d9a5a7c4b539b594d4b5355c44b535c8975650828636cf3b65b3aa339a59254e45c48d66c662cb3923a283659c9b40fdb37131d2c9cdad16cf)
(k 8 13 0xb2c76d61720a3055c56247447466575e85c8cd6b4fa2c9b1325657a93cd96c33d16534d09b2bd0cd358669accecf498930635183aa7c686a31d49b145463aa6818d169f9a85ad93050da5463abd9cb64b60ea5887d5e94d1d4b11b2bd0cecf35a4c3aa0a4745e8c982ce42e53e5ecd5b219c5bc9ad963a476720fe9420b3948dc59e8b19d2c1395e87564857679ac6499e272a9d28cf234da8bb58a29b2c90c91895ec14cecf20a9b2a2b584e5afbfd4696a3319592a25eac43a9162cb39a8d2d2697)))
(br 179
(br 85
(k 8 12 0x474c10c19ca4446a764eefe506e225bbf8e89d08ec96e291a889d24463dc4969b436a34116918298ecacf162b78ad326ca067a56cac92c45a90b1d98867ac71d5442c68a08d459963a3059f17a60c754582d9672d9105b289dac41b677651954383691d9e2c456a1d739b649412d2468d1588344db7ba0ceec633c4891ab288708b689b5633b10e5d56336d067315162506c629eb15349297a4b6e3655055a2f6723437368c6856a5d57368ee38d27e3446768eeb892e37f0d95e99a4e421ad5a3ab021d8d3f5a85ad8d512fb3f6c9450aab52e21786890d3f41b6697b3272334a2b46ea514cab66a2303956bc2d48b10ad9c6eac2d5a3a39fdae3b3d)
(br 103
(k 7 12 0x33a44660cf1dd99912833911d87d971f4b498912722b63c5c4b2c7746536fe3643b0ff1e21c0fd5f8f3184e6e2b2c77674b2caa0a5a303419cdad066b2d625ac9283391659c96532a9f1d1991d17119e6c53d1b6b1929c8c94e41799fd98228ff1f1da598d0666c4c69b4b5ae1e8b)
(k 8 13 0x10f20c418839c8989828b8790f16b3467a8334d9454445acad192a728d1061e41e6d6871b2cdcfc2a39598a8c4e5b20bf8f9ea4c10f6b1b33f4189edc565499ae9620b391074b131189a7b46973d45c743654b458cd96d4666c20b154593935dad0633628ed7394ec9d99b4ee824ed1b154391d106275476511a52d46d911a4153bb2a831531b241fc68ced36455712e2105b88cf36594416e3514f6d74b458b94ec11a1d573391f8546d623a2e6a3390ff6519e6e962d6ad87a2c6845ece4b6a3438345159dce51d0c796e7a0b616f5f1db288f346834b04f4f371a5886acc3d26b1)))
(br 203
(k 8 14 0x5ac43f1e4ff369315943efec78566624761e83b59acbf8416cb7f3184d6fe28a9adff7e9716582a0d271b17f4bb3643c1b3359f840ac53187e6eb6115acc3ed68b0476e33d63c9aa2b9bb193508ead3719e9355c6ea3346cb8ac6acaca28339141a8a7f71dd8b1cd454682b2a6241141668d982a0c6622b3509cd85638a925a8d06f78f171b1a5a35f1d9c8d9273150d14188b5463a1a259db85d6e31db1cf4664549697527b1d9cedc364b8cf49eebe3b6343dae9e4d4828b14159f6509192a725d46cc163a16325acd442c4919a8aecd4688458d6d95ed944d448d64d78fd58a8d64a89171db5cf6fe18e4f6c64f66341182988634fee20cda0cf6c7350b8cf6c6366a31d09ee3531a096305ad0565b1ab66b1b2ba5468254531b285067b35b1971bde3c58f0a9697f31b412a31d98daedeab)
(k 7 11 0x1265b13d4fa6ca0a6a2aca3bd8bcaeab8aac335577b159506a34bc7d3c9e95b4f48aa7bad2b29ae6d1a20c4f4f29b2ad3e4f54b18fa8d663b7f1264d95626acd2829ad2f662feb8cf4319a2cd0cd28f130f9ddbcbd83342ccf5578f17155af73ba78244d135cf455dec59637b30c9b2a1e1a33d55ceefe0d966a7aab146334569233d55ceedfb7)))))
(br 146
(br 85
(k 8 14 0x23b09212545a245427f176f35cbc1fc8d688309fd92cd06b8485291ad114f3fb259bb726a594b2d463ab188ad045c6831b109b4a3a0c182d44b4aeb15a0e2c2725c8cd41d062a5453d4ce0b8fa788d90c1b5365b23663063b2899c171e4cef62668dcd8cc33eca4171e4cef60a8dc565bac744f63a27aa8c76ebb38d9aefe20b314244767a8ad0484a6a2c641c56838fb791d20a416933323a84cf4566e6102c9c6aab1597e5c668c94897b0ff718e82459b1d15148c159e2b2b9c743349d648044a7f2f7131da58209d1ad922258263c5868d641369f649a351cdc16662c74906d68dd4326eacd0448dd6359175b196928355c58b1aab41567372f8addc489415c63a3443260a636785453946e3ad19e8102d1a0d8c524689b5633912f4180fe87cdd053ba4b262b67)
(k 8 15 0x25a849ee9711217a8d689052c45ff2ebb9acbf9ef3b13d0a8b46ff05cbaee7bc6d2e87a4c4891268884a0b9717a2a50f67a98bd34526344d61673190520b67a9b44c51394267abd153a79538ab26368309f2a512454f76880d19ccf57a4f88d67d4c1929182915416ee8d98c17b3d19a9ea0abb89caf4cfb3d6ea617b3d5dc506debbe2cc7c317a7b8d167e6d061055ff367b88d18c829ef1bbbda47bd152e13158f1e63020acf19e6eb35b159cd881414415a34920b39a9d9e1e8b13d06384b15722125a98e1acf5a226227b714ed8eb9105b990587b053e5cc8ea5c49c3c9d882c3d2643d0ec10b61d4a9ddd2e2a70f43926d15890532eb38fc8729a3160a0b687c141a2b1b3c550f53068d9e2a4bcec646120a9b4c166228c1225bb999787c16a223a12f8bbbc166621d3b8a98d929b))
(br 134
(k 8 15 0x6b0a9b26923654798a6c32682156584a668af42aeb259569159badf69e3dda2c928e3449b64d06622ee64941caa6c84969109b4b266204cdee1260d1c688d1b3836b46ef63a0aae5e156c128e9c89bb4a1ed99ac54688546ce1b23f27eef6b13fb394f15199b46ee632cea3131a88d9b38cd1120f2d998d3cd1bba4cb08bbccc93689ae965dc29731b7aa2d90bda897517a1948964c167347458b93441755ee7347a99470a34e61f3331b2465d538796f0468bcc777a5a7d3610997a62d92635114bbf971584a8a5f6bcb86ca829cdf4cd0c182882b469751bbccca894154666183059cd1d571d28226e6250427e8299272bd608a0c542ffab55d1e1252c3faaca594c45887559534e455a974131a2421ece21ea63186aecf4755a6d932d)
(br 152
(br 142
(br 77
(k 8 12 0xc9192a3132b9172871b218a1d5a25b588254a964875327365b0a964a0d0e5444fca8decb7734fd4c144b921db2122b921e0be96c14f91559c1e52ac585eecf1543e546c96fa989551d34454f225582246a651c1592630c716ad152868d4421c43985830f58a4c4feb24f46ccfcc112a3f90e5fbe89c9618ab44ea20b655652fa88454d924df42c315689d44a8d93246ca471751bb899a5aa89bf4cefe36573b7eac60aa37ba397b2448dad4c905aead7ba3a2ac119227ad14ab1c2c5713688768b66ceab)
(br 85
(k 7 10 0xa5ab2d9099185825c8d12e67a1b44546e9125cd6122c913230b060a22ac94a98c688b16c8d9058df54b6cb44c215152d7ad916f09921a0f2e6ae8e2c49c8d93397d8debc4c90eced19e8b9b6442af4236d9b98615eab4297678d8b145915a8b45727f)
(k 8 12 0x3447351bb85ecf487b3dac4c82f67bafb38d1bb98c063a8d3eee2c2a7d453db3a8c9eaa21595ed44d1bb83469b5102a75f75c78c5d9cf6ce932ee8797759c546ee4e6ce634189f17568ddca89399e9514f4cb6749887a7a416e6652b45c85c9d45ccd9329a3515e819d9c5d6e62e5a35164a0ed66b10e4f6a62a34b0d1b397b3d319673448327a970a7d46ee544d5cf6cf4b49c6c6c8415924b57b6b418416caa91a220abd41868d9d0e7fcd80ce2a2a266c5eeddab8aa1ece1b459d912dfa3a78a30feb956830c159b68a1e8f6b878d9087b5d4416bbab669e20b711625d57b6b9ccf453db20cfd9b174fa8dde968b)))
(br 138
(br 77
(k 7 10 0x26441b130512f3b2a69da1c4c8b28ada9c14d2630b64ed2e1925b19211e7668c3d0e43d26b10f25de7e4fd2fcb87918ca3e6ee618a15a7964e6d060c9d697b3182e50ec114943b24f34725e31e5e1e9f15d5ee5ebbace183052ef41282ac93f978a7e2eeeb3b271a564349633b9c8649ac87095d5af663282505053495158b468eab)
(k 8 14 0x2f48797343d7ad90cf27ca65cd0f56ae42b52e878a7dd556c109906bada36bd13d1aeb69f41843da2b110e5ae0ac90791a4cda7d065ad472d69f87af516122d102aab562b91a25c884cbc0bc111a21bcbaef4156e344f6b3391920b15cb245d567439355a2c5055cc17365bad9da25a4326e66511e59caa4ea12ad0c212267426d20ceb15cb46f62c46c8d422d625eea36910e2b436b4562b91a367ecf3db5d1d567f10f53e7625c53e770f499054f46b46d06c5192878b91655eb448296743b250612e43c5ba7b243061e939d85ea0e3620ac90adc4af44157a64ebc7b82b4d6bd1053dda256b27869714f344d95e86895b6564c3d163449512fb2977a08915dc304d36782ab415ac93060b3917a9e8ad34468cf4d619e1a6ca4fb24c1828c94ad1d5663))
(k 5 8 0x1635103192751bda6c2a37b4dd9c59c308b9b06d37b4dd1c2974d6c9414e67b09)))
(br 132
(k 7 10 0xa0e5d63097191b7d74c74755cbc2ff4708da3aae771b18e17a9745941664952e682b4434551418516a26becf53b9af6365346c841b46cabda59412caa0ae468ae6bd0b90febdcc8bd68e374716fa0b1d571d)
(br 142
(br 108
(k 8 12 0x68afb6313fcbe2caaae76b11b638b929622e1ebd588b59ab31ba3b8d9c2d556296e246d9f7d1170f68ce4296e231552295a2624a9312c7aa6d10a9a0e365bcd11a28ddc5362df7d07fa7dc557af2aa54e3626ee62fb6f5cd573fcb8bd2ad0f1538d8abb5dccd99954e46573224f1f4fd784e71bab17a17a83c7b2bafb5a9b4bb3d44db96b46cbaad65c56bd7d445ad5763cb855954151b8dad564585c839b4563d7aad538de5ede5d44d557630ccd8d571ba3868dd45c72e3472a22ad1ccd8d515accc9510d12add75e5451265599068ebeea555ad2ecf41)
(k 7 10 0x11618d56cf03096367a5af4548a5099c0aad9a33c6aece2deb192732ab8a96b63db716245ad612e9354e36334455729155e5c1e5325d463e24ba63d8d5d463e269e2d76118f4d18e87e251367a88cf19e972fe6fd6bb3915a3aad0f0b5af4a2ad65eacb71b3d2e72d1))
(k 6 11 0x3444e57a2ada31b0a9ce497c1499867d8bcbac667daba3aae5f416890526a4bd42157634cd3558d6497897a368d65eaa31eab59ec62eaab0b1954a7995b1dcd5735a3d05b315)))))))
(br 167
(br 140
(br 141
(k 8 13 0x1652c48f04ddd5629ecc44d906c50c9bb892a73775960a48c26a7eab58849ae705156b124618c93c3ebd1e0c9baa55051236495c4158e6689cc159e649a434526558ab48cfa27291a4cab47ac6f23246328e326468312da3a4d8bbb246558bd4183a992b13e8cf0c9589f4a09232ad6259bc82c593751073d98a1c27b41594b2a832327a24c9bb7acb3bc396513b5893da0cc420d92c5d39232727d314aecc6ef4b14b3692621c930d222d1a6341843a0c595373b0b9444d24e49b22d1a63062d2d3615287335067b6493b2d69dce426e774714d9d9399e841ad68f891054b68f771b24c53bb893b4c4d96482d50e832df3ba3d95563769b5cc4f53bd19650cf3b4d8b28c59da6d274b0e63fae64ec7d4daad6367)
(br 157
(br 77
(k 7 12 0x3441b26763aacba8ce235b236556c91470da910f30f5889f639927d09f638d16496751c11163cf6969f147609a2b136831cd2ad282c90c9c393d61e969f09ca1e794fd82365923250f1b2ad68ac6ea31c9a8c79ee2416cab8ad044d4f29f9a2b14ccc4606ca25d0f28e1561e791933f58858c949f8c78324a497765b43c13dd6dff4e35b7fc3d2d3ec5)
(k 8 13 0xc925c25d0fa391521e51d9411cdb47988325398a9b49cb654bb3a2c5ae8e08f4722b39b39470daba95427e7a64d67b28439b68e4798aac61e8eb29653254725a08eab8ace6ce1228795b3d15a11e2a2d3872d32da3ac41a587968c943eeb6598861f5b472d76531e51d65c389ce1f5e8f195b593f4d71261e82139c3a8fad594fa63c4c90fbae1d1f792721ec8e4e69627f71192a3cb4a39418ace55767dd8ec2d80af47310668af768f0589226d5ecb6c54998343c4d6ea4e4a4ebc5e8b1bade51e1754391e63874594c4d58aa38b19c8c3ac61e43c19a9f06d5ede46497b3123e1d175b))
(br 145
(k 8 11 0xb9b243172e64a0c4c72e4146493d5ee5c3272ea341a2c4f83359387418546e25160b9708e20ac5cb90533592833d8b8b067f0c6ac68723e1c19f49199418694521e639745d6c299265fc7527acd34e476c247498b26eb5141818a316e38727ac741a7c2bb5198b24f65449106367a7b8d2fe19e8358766304b920ab12f48ed90bfd6c6497a836cddd174b04fcfa47dcf0631c2eb799ed8c9ed442c715b0cff7608323898a0f2e870ace5d1e868635de7e32e2cde67bbbb583de9c5474ebb8b7e9f463b13d5474ebba0e96ab)
(br 135
(k 7 10 0x9cd445bf4e29a4cd985ac869fd3a0c315392734749d6cad84399ab9296c7418b9dad9219a990f226373b5a8d627b098d1eb65454717a68d636722a59e8f2d096a8b67a3997ad8bd41cc6d68b2ce4e68ead8b8d9c988876c9319ee9e9652c3e98ab14994752cc69b)
(k 8 12 0x6c86d8a88aaf4cfb3a0cdd8c3941cbce52630787458c3e0d375b18a18d9e5cd922cf0533c53139d3d6d261679e8c5a8ecc6ceee09f8ecf427e3b51d3dac5a87559e7a246a2634189e98cade0cb888323ba3b5d9c4184c56bb7a0db24e6a3774589aa7cc527a6318a18b5158a4d374b0b3d062a2cf1d9e91520ab3ddee621b772ee565622d4d98ed9f0611d411799ec74474e633e8c415b20878ecc67a8334a43777771419c93d8e89ca3b3dd18a099d2d2a23667b1db9820a676cd44a0c54c48cd5663b3d41d9ed620d31020ed67598cf49ca63510674185f6c939a8ddc27b39b5a82365513120d92d6eb6fd3ad73d8ed9e96ab)))))
(br 134
(br 77
(k 8 12 0x873dcb50319a2476234b99b1c1e572c52a21824bdb30521e956290510560e1ca9c3eb634f112fa5d482ce6a20c64e4f282d474ec110e5443d927356082d9e58ed912f2e9114250f4ab16969f01fea69f087e5e666324b5b0f631d2d8a12f6c8828c77799d2eda0b7471478ec3ca591551d4b12582a5e5e28f1d4cc8ecc61e7b28e51e622ef4b9998ef6c91ee10f1d3de9613e8717c9c993150d117d9cad31dbdd1e5e18339444608d1324b4b044b053dc64a5666ab)
(k 8 15 0x18ac9054d44c5c588d09f476eec529a4c8ea464cca914288b16da031dde233323a2de0f36f98dd646d99a884a22c51b2638cd62a7c4fc31cce3a5d56191af6a28309ac5525a99a721f8703cdc53e7f9194b43d7b10f92854d8a266d9bfa7c6cc3e479749d6c14e96015262c15b3974fc8c5498a3352eb610ec968d4654464aa44465ec51359190e31491cd59a1a291b1c928c991b160b5b135919510d95c91163cd6662a31d1932322299cbd8b4b419ec9188ea46bd10e495235ea36a233c41672969316cc3ca8a6215bc4b259f23548b912341af42c6d991d6e6a8b1b2639052f4b9418668d11eeb941ccc91a66122c72e5068da88d91119cb04831596c8671fc5ecce3f8b931eec761b3051b2cd1b34b418be6aab))
(br 146
(br 98
(k 7 11 0x1059fe5c82a1323020f2f3f48ee287a4c298aaa44c3a7d273b1551231d8485ec24c941c6c48eb65191120ac910564c8d1b419ec0918489fc2553054f828dc472cec6088154c1487c456256cc3cec4b89d0fe79408a8c1509549ec588912a60a9f22a9989127f511533382854a5d0f5198d929b)
(br 154
(k 5 8 0x2fb331ee08f8e855a860b339cb0443d827b99f311824cd5ba895b4ed7311)
(k 8 13 0x11b0c155939131b8d2498b45624ec9dd54b8971526b259c9da5f592acc5931513964aaa2c458b0464a8cf798ccc344a11a22f5438b17b679e8adc24a31454b98b91a2d9e098a6e3a2ea60cc60b33bdaa4648bd4997717a64c8c2f4d12da4e3646cced6cf63070f306c694687c8c21f2350d6c326471b458b3c757b0918e96584c6c48d224bd8e998d18da0c18f2f4ce224be120b948c749fa5f0968e2d560c71b1927b18356e1e2aa58b26468b0e5526f6418d3911b3d8c425a2a0def162c464a138b9197723b735ec3463a2d371476238b99859e7a58dce36ab3f882a4cb9905ad9ec11d9ce0e1e15998c743254687c164620b23ada2c3260a2469320e3b1b54887b2497a36ab18e6093364860aac97a66c923d545a666133c5c16ca0d182cceb24765f310b16080ce9fc5aab052e63d956b1649f53751)))
(br 152
(br 98
(k 8 12 0x1226c8571d11d3c87b98d921932f05ed463a793dc36832962f53b52ca643cbdd2eb6222b109698ee71d0a73b518474f27bc6c2e9050ba9fc4882c8d11bb888e9487e242d6774c8174c6b9c48b9b0d463b4b4196c1b31dbdab63254b0ea5ac8eded7f64dcd464452310591dac2a3338e8a8c750591d2c3cc6d067b17229b1d10f88a55b21465484ec82970be5fd1129d2d2a455027b2b28282da1e950b687c16ce444416a31da583cc744b9ed46636491d22a88cec455922a34b8e9ec8aa3a4769634f4b87a4d6222a41cbc5dd614be3a0c65be77a788d2d3e9b)
(br 154
(k 7 12 0x60c8cbd8919ca5dc21e556ca945a88b6ccfeeb6f2de97841ae759bad46971d02e6ea305629b0acae69f4d8b91379755cbef6ad858c3c43c43cd960a6d621830fb2dd677152b62a7154fc9ed74a396f87dd6760b95acf4ad89b4995517dccc753b34f0fb7b669711)
(br 168
(k 8 14 0x247092ca58a36316ab97c54069d0e5edae1e2f6468b14b9788225e6768aaf160b121e36abb9868af45e9a239522c91325e8318b26897556b941c74918196eac6a1f238288da4c4fe9620b6b879655d50591a2c324f773192215055ea0e3aa90c984821e874fb0413e9960c145261e68ac49d8baeb6b2292c11499ddd6ca5665ec98a86ce9c43dec25f8fba855ca8c182d2c41582930992f6a59758262c4cf170528e876498c3dcb1a58a5b467a1927f4397514b3deef3306899ef72fc5aae3a9b)
(k 7 10 0x255931b1a25291bb79ee564ab2ea59e730fa386c9e4e521ec11390eb753c9cba5175bea1e5599c746390521f5960860c1443c75563456219d6f03aa0549256eb5964882b044750560972ab087ced8268ac4b393925f75acb24ab151459188b27b1b848b4e2d653dc8797b4717a68cf63a0793d98b4980aa7b24da2b14dc76f6a9))))
(br 136
(k 8 13 0x8dce48d8ab338bd49a3c459560bd63c6d076708eb458e58a6c614b24759a28cab1558ea2d7a0abb3aaa83050a4cb608e33cbd578b6385915699b3455897a8450e2d79d392f43ecebd2360b3dad0632767c5cbd56c73f82ac8ec74dd449d8ab2cb878e9632c6ada7715508476e733173b8ac72f52ca9ceef2aacd44b818ee6cd364bd4190f4ec3ab2e46d4bc591bada4c99866c769647636832d95b0eaa32962665e8da0cf610f4ab642e83990924a446c90a994aa7c9fac536c5)
(k 8 14 0xa88c74d4c518b590ab97d45b32300ceab48d458e5e95162949013291c4b1eab5168c6cac82c6ab26e5f51688b131411eb1baab24be83356cc5443ea215252ecf512c91e5249c98a9adc4bcace9aac45b6374102cb1c4cb15222944594646c8b3caf45ad1b4c84da644da7c8daf712c5289752ea5d4b3672e6c5a3d63516c88f22c5488326ef22a4ab1528314b55a6ecf6d11566556548ab16b8ddcc4bd56295725ea0c5e95623646aacbd418a5ac53647b38c72f4155b3750ab234b249e26aa2e62ac93c5ac46caf51f5168c742ae5e2f54d1572f8e8bd17959da22f49ca35436d23abea83511422fb1da8b163709))))))
(br 173
(br 77
(br 79
(k 8 13 0x324cbb044fd833517399a1e43cd609387d1e96c518a4ce1a20a053acdd6f67b24cd3aef330f24f6aa2ab590aad67369ee1cb60b69e555bae1e1f3b1723650e27643e1d9b2d8b53dd073f98c546044c7023cce68e31cc5263810bfcc58e7933e629693145ff5b31c396c1592c75b8798c3e764e483029cc7363147549d2c64823cee73870b4cd7362973124d3bb08c9276c19cd1e7f190b93250687887b052620b9b5dea6105cfe9cacdbc456fe4f4c93148f879d8589338296cc19534ce0ac905b589ee2a49182b167f25)
(k 8 13 0x2e4c518a5047b083b3d4c3657262c46631b13d68c9459c0f2ad43cc62a454023e6d5a8736cc632122569ac7d27621f3b3c89dce5479f89d9e4a3cfcfa4ec9d9e4439273fb3c6419cb64161e3944ee0b0f3d93b51ca3915b8a448cab47e2b43cc3d0f3160887c941274b43ecf1922219b439d4e52d8729ed2e4ec9d919a39ee1f316889fa2a4568e3d851ccf0f49cc451d0f3c92509761e7649d1e7f1962ac420d4b9890592851e7f191659fc97060b6b14e511336317132527e344416cf3f27f872d8c1d1d2f199d84fd47c19679dc648ca1e119cd96c46562a3c3e76163152cf1ba9cc466e7e4ee2b2543809d91ece86e0486b467319075cf9978891930e5a68e979d93b03cd66ea8ca234787841d9c8c97788d2e373120a9d8b12ef0599c94f6c9))
(br 69
(br 140
(k 8 14 0x46c6c8cfa089ab646caa6632309fdad064c61e2b08aa76d95c9236089acc491b04bcb356208a9b677690446769f36906d93430f5e90f276d95ac1b71a4edb33f6491c9a8c919eb19c89cd2e624d42acc466992296b95e9fe47771419884c737411afc18bab6737359f832559a0c346cafe1a364d16de20c2c49eaf68b7f3599b43cc6479714528b4b0c98dc167207d679e461e768f0b12f48f3f9a96119b24d7a82ce61a0bd23da43f87fd09070f1265489ae6c8315841a7c8f3f98d1ccd8254876497a3566d5256339a389ce6c1930519a0ca0a8ecd8cf418ac4e57a139cda1d62479f87b126bd093a5ac6360cd15abd27ec9c391e7767)
(k 7 11 0x1ee971b1924146493d5c89f13e835edbf2e2e498906bdbbc8c1271122b239e882a1b230b3d067e21264d157743e4725a8a3482a6219e9ec14196c2325a2a0c364619243e462450f82a12cf0b4c15875067e5157730f0f91d464aa905ca862a1556cc6e2209eb647f5ec541725eb667b119885ec5465db323868c12379f04c60aa99fda64b35))
(br 73
(br 140
(k 8 12 0x21b4713d4f97730ebbb14d7230d14b99e51d8b1b2720f260ce68e0add3dc4c496216c98a726bc3dfc344995897b77918b3ce44c4a3b15629720a2e3a7bfaef238ddec9c94728e507868313e4c68e162c126abd9c96e7e01f298751b30519a7c4f9319c96c58d8a13d62d8ede4e545bf9ae4660d4714762a5c9ea0c4f66262c8e3797058dd6724e68eb7891048da56182d1c5e963399f9bb24ab3a7e414b19dce49aa7619b356289f27f3b98d1f0e0cda0846a470e6b46d0651c5054782ce43659b3528e9a89ab06725b0c523c56922b166a6254446963679cc6e9629a2c479162c19cd1ca382c4d731c3cee1e2b)
(k 8 12 0x8aa4a1de1ac12464c62a03ba7f2f2386b641316cd846ccf4560d99ec6f2f112a22df516c82858ed98d95184a2217a2b8a86397b2386831cbd8489168d464a8d0bd17a8f346360b6304d7979884e666c13464a4c52304fe0a91e259f2584887c8e1aa92128881ad3f27f0992887905919ad1b98e5cee02da7f2e84c8c84c943c915588609e4a3c260a27d0fbd90f2c5591236094784c172f31b091542499a371122a6c92546e12264d90ee4fa46222b11b6ca124fc6c94784cc44b9071b88e5e7ac5))
(br 61
(k 7 10 0x26286ad43a94a67ae45c99e48e1a33cc94d64a8d082b1e4646d0d49592a90c98a8c90b9cf53f7f1b24e90564dde22262c98d8415b284a7c41662c991b144c68e14d35a0a11ecf3910f318d8c72e44708162e5c8299a5fc8ecbb264719)
(k 8 11 0x18a88cc413e7762c949898a2f48ea08874fc6461d6d9f88883f08e878ccfe62066a7d8b1599dac4f4cbccd318a997062c172f3f92d4ccb820a9fcbdfe664e42f62b3d2a2cdc396f69c6ca73872ee4f9fe9621f8727a98a339743c8c4f4a0db67e10527ca0969c391e333f98862c5666234435194682bd9f19a0dbc43448c659e1b33d26a84ab4605b31923e1c4f97a0a2bd0bd414669f3fddc2f67a8493318b314f60a4f49e8c958e8ac58ce5e466b17a41446af67a52c8ca0b77918c51471553ca0b679eaf6a60a9b397b192333111aa0c8c5e8cd2f525468c954d4d0e4f5310c94164a31427309cbaf67b530c564c8caf1b)))))
(br 140
(br 157
(br 85
(k 8 13 0x13d1820ce4734c5458888ac6ea1324734cb42e4cfb281738958d262a0f71102b11d16b1a3ce419ed69f82c9ecaa4f44299d6506d5689ca44ceb10ce22ac95970232547b59ec8e1a4468a4869234b136d1c8e8715a648ad08ec9b2945565627301624736d1cea1b4d1312550d945915c4868a76ca47649ec47a3115688c911811d1cfa0b556922d11222550556b1c12b75525b2c923a6c3259a4886d14d8ddbc5bd5a5bd924e48dd14cf656c8b19b432533590b156881245922dec98d86c522b19cd262a20aa086711a58dfd63d392d28b7fb2ab67a16c4e692c71624b4c1b29b46085699365188c1276725242da64468c158875326ca6de188e8e6b)
(k 8 13 0x33491364bd272ac8a49ad224fc9fd25b2c9272ac8a4c549ca9ad964a6c34892d2562024cd64dac62b499c8a319e5d447459ac11a9fd35b210ebdd262a9b6489cdd415a8ca089158939d9a4c314ce5c47e43828cea3ecfc549a28764a6f365b27264836d1d3101f588ac28e6d3656247458772ca19c0daad4391d628b0c5b28be9307558a72594a3acb6b649ec158bd23965154471983d9632d518b14b433eca2f68f3949eec76594594c60c765a3b2456836d1c7eb11479c93915b3c1621d4c93d87e8ea327a468d915b3d0ce9fd1d622fead312b2d1cb2ce59e933584168ec104b4f27ba3b143655ad10c6314a2dbc12b1b31d95b2674a2c6caf264c5a3b25374b))
(br 159
(br 85
(k 7 11 0x1b29edc54d1935921ac28bd8ad1c1233920b31a3ddc9ca349cab22d4d92928ba3ac48a915cdae214532a0c99a381b68b63928a3ad435a96456c6d99cd045a4b5a38b56c92516a6cd36e66742d67b4d1a382ce445c97062734710da386d6ce0c5464b73cd8b52ead91b35129a2d4244d7059cd1cba975d3975df8b5a694da3cf6961b351046c14b59c88b96d1c23ab251430a96d9c2cf6d71d)
(k 8 14 0xa8ab2474b121c932de0c51c4e4753951c7e51d514b48ae1c8a84728a63a385168f1d5e9414b48ace59fc34182383f1519cedc4735e1ca89c3a388e3186cb0e635e88d11a2b17798a72c398d9e8345dac44411182a0cc7776484148741ce421e72c9469631b0262a8c768ebd28e871412a31d2db3d06324874d827ad9418bacc49e86cc168f3945ecc665cc6b0ac6789ccf408f8d82d1f4631b4735a2c1396cc14b55e85aaf50e5052d4e59e83b5827246ddca6c75a7c6d1c41672d91054588d2d26c96b1d41af4b98d61e4912bc4896a5b4186ae0a8345b3cc60796c90e4e4d71d031c74c52d8b54188e9742460a5ece4d6cf0c515905273b33586c923514dac5274b))
(k 8 13 0x366930cf26c6c9774e44468963755a8d95469a5d6cb9523a5453da68608ca4ab6460992679aecb390bab6468eeb3d10f6b8e89e8b690795a8c769b310831523eb25b29e864cb4595b21055edae7b398886497520a839cb6431cb2af6733da6c6c5ec476c24769b4b16536e87a8dae62035b24833d831b24bd19258b3d176b9680c13da1c18287d3ac5377b0631ef3ecd893d1d2cd1858b3cd633ca2e8c1832fa1d922c59e6b45845af5076b9c8c91922cac9889a420e2227421eca11a0d927b03d92777a587f22d56b11052f4222bd82e6d061054198c11683318578f4f66b06bb58c65796b2226341841a3526bd05957b45d090526cf61ac9b49ac6960c9b59f46ca5a18cfa9b0f6828bd43a0c60a5a1fc9d0eac103ab071a5e827526b55ce63747)))
(br 146
(k 7 14 0x13921298b144159b41858c7443b2464a0ee7512360c931dcc49e6ca693d8ec6d8a04996f369b0d14daac0b6c93185b21f36122c13248d55dcca6862e6c5587b7313db9d1484da63b1ba8cfc21ec523a474b61513cb045ecf6d187ac402a63a87cd96d0f316a25c62ac94d88e88311241c451db188ab251dbdd45572f31611f0e0638b6c9c398519258b455715bd849893c58e59e99b4d96d8b3b)
(br 152
(br 98
(k 7 12 0x22b3bc58ec4be1ea59ac8e8654be1e254f6476977313b1628eaa29ed2f164ed0f1a79ed2cd6932964745d8d8349514f63b3f10d5cd932f06d649ec8ea1f4b0bd8e8f72d63d8c77364c6cca0c687d2c2ec6cee832125c8a6c74956c90522b2f4ec6c8a35cd1b41a967b08ea391b9fa76434188bb7358696636484a96c8ea76a59ec48a3a4769687a4d629b)
(k 8 14 0x68dac21ed74b1bf1a3771396cdae3a0798ea0ea71b055717153171d55831c6c8aaad072f09d2548dad5a2345720d98ec6d8221e674744756ad10d988a3ab95281e62a6d14b3cb2ec10b4cee2a156938db456265c19e97470ab34677156494d0438f6c916c1cac12d2c9d499b68aae2b3b21a5254d8e90f4ec1575dcdd044e5a3458acbc5582c6ea0d1ba9b65eab8a86324c82a3a115ba8d72a7b87d1ef625ed10913663ab920a2663ac123a23b1b2970f63a9412a35c75056091522a6cc75a2b121221cab2722544aefd8248d1cd98e93f20b2f8ab26a29b17b3d8b483da8ded3628b39848bdd1c1a67f2d868875ec415163ddaca896a2db474f4b5d460b4b151a5c6c5ecf615182b25361365b20e372f083b584e5633da58bd13da5b3f125acb9a8cd90bbd2eeb69a8cfe3aa9))
(br 158
(k 8 15 0x4d8b14ed0f62c443189b2f434672346a2ab8a8a3a72ab2de9b2c6272b1aaf1655539b5d4487ad69db16232f17a033cbea2ab2a2bd314b6955a8b460a5444694b498a9a3458c9ce5d2631cbd06bd848a5d1c28e93a5ce411da263a6c9786caf497b1d120a59fdb2bd1562d68d54e96c79cd441234b4986325ebd41b16231b0d143e965e85c8894e57b110a0ae5b2b10bd8482728b2ca95b2d11a258aa4689723456212f6396ad12c48e9bb69730bd2ac4da4f7e2f4b9b1647a2455e9e9a0654c64da4f777fa98bae558d2a6d6534de9761f4b2c6b5b0e878bd02e99db2d1123691135555cbcb4a96344ba46cab4494b9c8b5e1d731b2a68d9b5d2d520d958b45373fa887311b24c732f4a35111b626a2b0c24b9831dbe96093a5b36ca5ac458b1d)
(k 7 9 0xa885ea24d1548bdb253747147b58c114ba3b46daa8cfc28ec90d2a909b34b167f2d0f61b2890676cb4556083b5d1d5219232547c18c9457176d1395587b8790fa3941132c98aded36222831ec1067b64a6d8b2f)))))))))
(br 134
(br 104
(br 173
(br 77
(k 8 14 0x11a5d03d9d438a86835aa1c1a60a1212e9213ccdf06028e4341cc56a6960c243474192187d4d0e2baa3ca5051059090f12162905b6af737b385356a62c8696790becce962761e6b018486b54cd061e49d87a1cf6c92a626292d9c988c94164b3f4cf36504416ce9354c416ef33098894da71287a08876487916a878c869ece7b072c466292e6e0b3f4193124c98a533f07bbbcce962348291a6497464932c1882c86aa0f6b529a33a367223299cd9e66e5042350a4dd4b3c90e7b03a932799bd4e1eb7)
(br 69
(k 8 11 0x8d09d2961e1252528587a357257b3c41883348fe43c7fa1867a0c4850f2a95e3233c2161e57087948854de437506b67a0d1abd10e21c794857210f43a74678572f87b0fd0e8d1652759f89548bd246a59ac51e1e91a1d058c8571a41963292891948cc98a536b24b53a1b24468333344de7ecfe2cae1933f13f8cd2c82993371052b2799bc3eea15c529ec829e4c920a2942ca44ba0eab9244f216c8790d0e8d36846662929254c67e4566e3326294898939e1c66ce0cdc3c667f6b2427ba1f532fe5dc649214f61f8719c8d06b7)
(k 8 13 0x5041cb311ef25a0adc5056f3712519329b289490ec91958aade834317799816e8798e3456683399f882ddc087e3c66625453f94d9e876b141b8afe9baee2830fc39552830fa8c8c1f90e4dcfe0ae43c968650499b250f2ca98cdd235bd4c50e321b4234da8761d922534367871144928fc21af44f70ecf919ac234c564836b154a23519314233375784cf12a94650ec9082b358aa51582a969168551da1c19d2aad443cb68d43aa4105c4aee12987c86daa52ea1403e54ad50e7916d9490543d1243d0ecd5b9ec1990620c8d28ec552873335395b91920b430afa1a0c56b2f230c524719b289746af4d63143c8992830560adc2f4e22951a0b4cd1771b90e830be36982915bd545e82de833f122795ace4b693)))
(br 161
(br 85
(br 142
(k 8 12 0x262d95442634bbf905db84fea305cb811ad9a8c145ae720b9b2e2c66efe5cdc6a34bbbccc21377a5812e75bbacf4b3589faa2a099ba5d9d0e14a22eeec12333f6693f18d9fb642fec118377a59599fdd44899a335835182ca44c6d62ff4d4ff6e5956362c2a37f98daf2e105df89cdf8c6eff5e4667e751316043667f7dd1898dd44e67f7d5ff7f4b272a68d58b5baaa34b98804e6d8c981a5e8e7f6bb3cf4aa9518289e99aa54144c6a22d70599f1c4e23282dfc4c487670fe4152e19a7f43c43a7abd139d1b64876b5ed1e4e54d4c43ca0a9727acf0da84ddceb47)
(k 8 13 0x105a8c945ea6f190d682856d9d0e22a7f66ca422b318c9055664a0cdb1a0c9ba0aad948a387941663194944654b668b4b04a8d1c306d2ad82ca6ee07f94ab421e5252820a4756ca59a6d24a26f6314b66ab65283262296ad94cceca6927a998b3d75394de321b4552ef4b4f42b582a8c1458d8db482e5238d608b1da62acd9488722a6d2d214acd8a99e8392d049ca4a2d4829745c8c72e52e679ac21975a5a7210e8e58e7e8794a34199ae982266c1b4d043668e9ecc61e2cb2528f4d29b370bd878aec3cbaa136964cc49e89b5dd720c93ce6464eef63b4d062a4f4a5ae4cd909bdda4b4aaa2d5925b16758c213bfb1e2c0fe2047f33da68f7b2e8831558a9fd9b9310e66ad2184b1917698a8332d266cdc616ef4b849d6532f))
(br 77
(k 7 10 0xf71744fc44a7e835aa1c8aa0a454f251d1543887d1ea6253052b22a4b582dec9986b94d2cc6c912f878634deee0f33726f0fa99052a70fbd84a4b6b52cebbc644dc79bb8b51a6529794d0f2991724cdde3a63a5898a4b0522b414bd1d16a2a27bd9e0a930f243d4f36b7)
(k 8 14 0x335732921cb72624f63a948b9bb82e67f29439314fc36894c154b775bdac324da325123dd4a1b4890cd41652a5bb8f74b98c2626d3056e25c97c154a0d284a7e6d30443af6320795aa0b670795adde3a9306d25cc60a5cc6325125c10f3f3692e4cd29a5b244666294b3ed647577499ac9bafe416ee25c94cdd2624b0f20a4152f770f282cdcc61eec933692c142d32f8acdc9bc3ea617b1916f05252c92528c9675b88cd9d9e12997b2466c644a67f05bb83657a7933497a5305cd882ca75e8319e4f46cc157a253691ef4564a5c8e91d565059891516998d1e5f0fb589ec6498aee5b8bd20aa59ec74bf84697b192fb0523ac9b38394d6c90c952e457fbb82e2b2ebf16bbcbc49b3416941dde5e339bca6968b)))
(br 155
(br 85
(k 8 12 0x68c832428c8b59e8c1624c999844af44897a43d6a8d6c8940a385566322f4ba932b71d8235725ed44468919e8949698addd4b97adf1614a5cd442f4b9a5c649984bf162e6ee7f24696b7418ad0675b86d46a444087b52b0464a75365d2320bd1dc67460b946d4418c5690eee11adf162ee99a96b707ba5c650645434ab451e0a4cd92b50be555b25c98346415d1d335aa35367917b8a8e2444995d41b499c48f7a329691a0e32245750fe99116488adba87f4c847a30fe498ad458a58ed238b246a5a0d6ecd)
(k 8 11 0xbeb716e910f33918a0f26314a935e894a9a9f9b4244ba66a956e830ea16e75298750b73a94c3358a2a52146592174793356e83a59ec54d0628e8397a421425d4a641ca6a21a4234a66d20cc92f6322a40f28d5ed444888d17a6911a4a60aa52e8532b2572349117a693c8489b30566adf168b01a58331b2446ade0a31421696b716e8d1832dc3f9ee5e0af29a137b08d31e2e42c92e97b11383121a38a999a2a63097d1d33a584c4a990d1c90ccd15bd9eca6864dc449ab2418cf4db4899a2b9b19c935653227244d34c10a88b60a6727f9bc1adcf29b))
(br 167
(br 85
(k 8 11 0x3654720aa584baf4b935ccc9992f139bbcce9620b2f14197c549c85a643052da4cd065f4714b97a62414aad1e4333bda6c5ad4b8e8b2875baddc92a8e2f4236eabfa4e3b059996524b410a0c8460c154a4757a670bd98d661e18c6699c2319a0f31d5e9ac2758e0d365177c5b0f1d5ea0cb0a4a5c88363a36475123a33931ac983346ac959d3dac476d731127399f9a70b59edfc9ed2c9ea2a504a2c7431ddcceacdae4719)
(k 8 13 0x6b1233898a1d85de3a62e2c5dcbe6b5ed2c8c8c552862cbd236488adb48e939476333f43cb1a3aa08a898eef23358c50d94498a25e3224682a2497a8af462862dad39a8a946288c94434a5d7a6b2a262933649ee968321e091c757b191520b2c92f63223d1898a2b0f23b233588cb2467819c8ea25dd0f48e32bd418b290630f1d9ec641719ec757b51a58c917223b0f1258ec8d7b51c5a2c52c8343828a1e1e2f6892660a25c4ccc6c507b0673dc548e28e7b4cd2e139a398c5644cc8575a39ee1f7b25e17dbbc741e4badf6ee7b99d2d929b))
(br 151
(k 7 10 0x21cdac3b242a45aadf1219d23b2494a2ab7b6af67b094a36da5b8a908382aded68b10543e8e2525bc1808f97c3a1f53c58534f6c91925b115a085d5927ba3c3ef69b21e0d95c96a5931e5213a6b2d683a398762c13b419490f2d25cd062a10f8ee6419e1ec10ab75a3ded3613fc5d544ff16625076b20a4e515a0ded6eab)
(k 8 11 0x16366c3582aaac318f615a6755cc4319561e452992873dce5377b13133cc2aacd63564662b3919f292faa0cc5076b13d9ca42273519488ece48ea82232abc2ca58204d9ef365468329b489b252b0d04baaa216b395845edd4fe0c63da0c544ceab4cc76634b09c85d59b29cdc655608299249e6cb69b2528e89ce6e32abc18b6a0d4523a16c35951acaac366a28394c148aa8aac85df0a23b8d23aacd60436caf43699e6370e6b043c756e21d927b11dc69590da6728a512c8d9263452d486ab41c66d61ec16b47366da366a31d1755ae0a24d572928ea0947535419c96b5044db6777949052445489eadc9b49ad41ed0629a935e888a9abba4d56d98ec66973f))))))
(br 98
(br 77
(br 100
(k 8 11 0x56d6727e967b09d25e96631314e82dc633be2e7ea30674fd323173731a541a4a240897a0583307371f856d6740d2cf64fca5d0c87869b8cdcc6790999f92f07bb3953a594b25337979466228c8a95398cbca1a5e4a66f25097946624bd852253ca9a522b775a3cde430926e146860d35b9f9315b8b52953e4dd5b62c97adca5c18a5a9890944a514f90a3a9705dc733fb38a6dc66e59d77a1d2c9f84b88ea5f2f33a78b2c3c295064bdde865943493f7143e6f8b318a3a669717dbbd2cbda97670a3a63211c9212743cad6e3370bad1d71908b8cdc9ba977799888ad444652d99fd6cf705)
(k 7 11 0x2331d11d8c89362d5350d5b879e44aa7ce50bca5219c31ab662796089921e8eb6429679978794be1e52d438eb056e4bc8343c2a4eaa8a1f4b306446a65c431b074f2e287d4f163049888160dd4545718cd34bbc469737028cc5526c84099583430914c92928f3f5487b6c8408f66560d6d3f05))
(br 61
(k 8 14 0x23a64a0cb488294d8cc756e28e6b2623292db09298ca0d934b052a7f0541cbc0b2c925a193059789f3264683b5882a0c152b888cc8d32cd2fe5feef0541a7c5fcd62fa4156dbbccd06c9a5d3c4659249866ddc94dfc6499464d3c88a5290cf43353e055ce8d30564c65062964654f84b2493bdcdc9b82232954b340ca34ca59aa10d24fcc15a81b8372d8e6c126e6750c153e414328c0c6593371932329682866d1cc98c8a51934b14b059983b8c38550deef118cb3482a945dceea7a32c99b8ac444a14f819b29918d982a7cc92985ac140bb296cae424251212a126f114fb36324708cca4b9669ca64add075b)
(br 53
(k 8 12 0x9148c8c84697d5a50c8c97cad82891a1ea3d9417ecf1d6498c146325685f2b60a25d2343c918fca795d921932350ccd67dac2f52e05ecfdb24feee9f919052eec927d2313e6d2322e57a97318c90bb1919e7913e8f2ca0cdc3a7cc3d965213594ab45ff0f19d691c2ef294f9feb623b3d2cf4314f348c72324653c98d0e329f246a595a4fd438cb2429f23348696499f05094c55234fb36d6830ad414be246609542d9a419cda60a453e21e43d652360acf1420609a54329668a948c9f9b4114eec182a7eb693)
(k 8 13 0x6318b50cc6c90b29b5220ae9126f53474eeb71199b87929e6d27c536cf1dc589f5dc2961f67299774648299b5defe9f43c60931b3919bbc7686931265ac8ea4c3c98b8298e7e4c5755344c5774fa9a54c63bf9dc31693b2911486a73d105bb86943c66a7cda4bc666e4a48ecc494ad6294c677131b3d8414b678ecf48eaee2eeb719a9f3692f19a18a1ddd2303ca446d23a97648cd5298c52a4c2a6629194a2127f214ba171c396bbbc8d9a9fa7a0c94905b089fc149bb363243d3d16e7921ecd2ea9f8b0ca519cda1f05b5846a6f332423c90f66e1c0fe5d30e3fb353e4a5512ee795bd2e462428299a7bd8464e6e7bd3c4866e4861e91cf6a613e951e40c18ca472912950dc53e14b37a3860ca61ecd05315b2ea18c19180372a9b542296a260a7ee22ba466973717598a533fa38d91236c98253090eb6a26587c15275b))))
(br 92
(br 102
(br 85
(k 8 12 0x2445ea0c919fc18f7622b6348d4b41cd4b388e9c49fc46a25d48312352d074f9a8b713e419bb246a5a0e9f3522b430ecf49f8839b89f0da832834f9a9290750fc698a86960d0686ad05ac452d22a2226d5ac8eaef4bbaca67e13f369166914723b3d3686624426a999ec8cc7bb22a23b3d244d99f8b5c54a0a3acbcf6466b16b9f82eb6b8ecf64683a7888a7c0ff7552d3e13f6d369ac94a2aa5a46839b8606526d019d0a9994b0423cda45b3ca88cdd8d772536b4f817b47a666a5de5363a0c568719)
(k 8 12 0x29613f94a2b193db242f49fce9194c95d1355eb664626f1914394a676b16e4483faf62b5330e9989926655c48bd6c8233774fdd69661cb743c8eb64d54324627c27c8f7fad83699e7521421896a7fc348eef15b5c64d60c9bacfcbf9119fcdc9a9934f0ee2dd120da16b2964a3b3f8c887a4719a7dac264cf8c8712a4223359f82d6229f9bc64564d43aaa4639922649a8b59bc453f1923888cf489079216335d222d95bd6cf6830489d56e1a4754f9115e8449d49f0eacf0e288af42dccf3a86b0e2d95ec8d06056f1b3588a7c4faf54215b3f56ccba2b370ee504714484a62b4156d0c5d4ea8ac65928b))
(br 108
(k 8 12 0x9b28445906ad0b61ec35b5b87a2cf21174321f5b43a344688716b5b3d8552528d14b9aab4d61358c8546b735919298aa351621e7921e8d1112498221e69234f2b54da7ca1a222348793f8c9ec6bad89195b50e1e8d45b3c33ace2327923e8650c858e809b8ed9cd26d20420c6327cd246502795a894d1c87cbc16b1d4a6333f222545116c4a225f353384d8795ac7491a9735acd3c9a888e2c94a229b3c91113d33a6a88e155935cdc2b315c09518e8a5a6cad14b9fc66534346aac1ad2e214113bb4f9e4870559a9512dc5742d2c52c42d46326b418ad20c8e8850ada583cd6eeb3541c8c455350ae4195a853cc3c27aa5a163a5ad210a24bd2cb5a4215485a59e4a341c651648c24609f28a0e62792acd48c88c8ad879e66290c54a89218a9194b85d44a1556bd)
(k 6 9 0x13f2420f721464ea25f4352d1ca194acb828d162967f55d0d5a263250f67508e9e686a54dca420e860f7675188b03fd0d5aab14f10337bd9292ae869b97c54141a7a6e9b55852d065c52945d0d92e5)))
(br 108
(br 85
(k 7 12 0x2f24c7274714724e1f2f15597adcb286923498c768e2eb292344c7371d9fc6464842c745e91a8e890d35234778e6711d5ea4e3258c6bec71927f2321eaadec11f1d614a25dd274b9ad3c648bd0ce793356e324bd2363222b71262bd3066b3726a9491a177aaca53d8e9190bd8c9749886d8ca541a49194b342d2b3c3e6233466d553794cbf260a2bd0d247522cd3051e26b6525f154768b43)
(k 8 13 0x9bafe63a5af4918a1afe63a5b240fa2faf52e931236497a2f5379a8c91b497a19292f4484cd8ca6b23ad92313f6493f5ec64a28a5d9e3287d0ed68319a5b898a464843ccc61f75010a79389834b8c82a921429e61f1d0518c890a7ce6835e8256472125e9093719a54ca2c8e435bcbadc4fe9e2ca9fd9c536cb37a58154c29f236b7192525c4e260897adca598c9f21e634364a2c18e1e10f43ad5825b84c4f29905f989828708760e0c9892a262515b898944a1b050f5329652e7e2cb4b1333491b7b9b89ba8c9bd9c8ea534ba198d929b))
(br 102
(k 8 12 0x754ab24930518c81a4c228c8d526792356c53ed613f23adc645054bb5d0d92830c11527f244f22a454a7ca54194327f19242a19418cc5456e4228e320c67f0c2a3a1ca5928b0a0cd445682454e343129504da11d5069f3d9184a6c2a0d0d9e4d490a7c5ae9e9ba87418ac65324dc16a91ca453ed71530891d3d9f19252679613886797731d098a98683436486b2134f1924a60b191150c9414db298c86d3892909c9992936e4c8f31d0d82ab)
(k 8 12 0x2b618297a6ef60a698e8b378c9754be874704bc8d9ba6ef60fe8b28c519379b0bbd54a5a598c3a9773f892da65eaba1ca426d462e2a694146a6ece2ad372ceb71534d81b6636955d0e5f1515b8c831d2c4ce976ba1834a3a6319e51e876b51896cc48ece4a29471915b3ea325a47f28e8729459294dc9ba7e1868e67c6428a9d219390a2ddecb319992d23a3ace68e23b614c45eb0653435584761e92b0440d24308eb212d2143bbd94c62f725a9cc4989678e8751864223a96cc68627e618cd1c4c6ca46497deece27eb628c5198caba1ca537050a1a7d36e5))))))
(br 104
(br 140
(br 130
(br 161
(k 8 15 0x59c8d91b091bf891bd9ae8e970ad9dcdc56824466cf16e3a9bd2c648a23693f70d31b59260b79f9b497a5836856a459e18eef4b165948a2aa36598dacd60c649ca636832ee474c9b383698c9880b47ebd2dcda67dacbbab6144cf198cf4c6d79b418b5d3c17a696cd1c8d835d943686ba7cc6d7774b8c951464915304665d67649d6e6e2dccf0a4dde525de6f652634fa5a2c2ca31d34ad348978e8324ad1fcec93588b1046a168a6c944b296a6d0b58eb056e9b0b5a385a9a55a2b4c29e93751d3d213310acad2cd2d2acad6522c4a7c767b3f098ab4d21a456ac4c24c67b153691d22aad15ac901e4d26d56af49f8a39b636b54b8ad504948c31d608d904341ad44a82ca4d6a732922d5060da6527b4f8ea459eab)
(br 155
(k 6 11 0xa59b4ab15b1a11627798d96ea56c9eaae9a5ed3f0cd94a9b4bb889b2aefead11a04c9ed36b10e2abbf8d915f4588d1c53422ece62ab4c222c9894d2b58a9b3ba22c9)
(br 167
(k 7 11 0x16b67d54ad8ad67d1c19f7155683250a8a8b67b597708ea44cf83151a0c6d5b928506e264a3b6b98cfc237550c5c4a3acf2aa8ed441dd6bbbc567e0cb9aeb6a5b14a58adadad65169acf98846efe2348aac71aad18f552a31d9ec8c152972ca58aae8e2cb47488a393612f2149ac451cd64f48dd1d26ab56949624b793645d95933b)
(k 8 14 0x5a5571594d1c364b5a586b20cb5b58359065adae6206c974b5bad2c2b2abbba9632447162abc18468f683cdc6c3586d3647308f9b1b211f1b4b1476ce44acad5076b9496f19c8ee0c0b655ca53623b51b9e6c66e531b92cfc2b3a329915cd846a44ad325362444db24649379b2d965122568d69315a5894d64a6e9606d46810d5a5949947aca6ca6992236aa306fe5968e6b55cec33eaa15acfa38aa8f741928a0d54498f65ad2c30693bf8b1093188e66ba3a5c3da9683948c6d045ace628f695acc4244d914b41936b5b891b5ae8f299f89132464e6c979d88d8d6ad554648ad6272e8b06b2df4e6272e832625153141ddc2dd224c4c146d5a2dc849454f6379741dfe475b))))
(br 108
(br 142
(k 7 11 0xcf2d7310b51959e2acba996634b0b119ac1ae6abcd8b5b58c515204341adc9b49ad6973f059ed6a5aae621576b17555449d9cb3a636f5a98b4b9f8b50aadc67b4b13d0d1dbe7aab0d698ac72f6b91d3cb383caf41b6ce2cebd679ac4899a316ce183670c246ddcb693a5817b77a5995164d8aa9549f99e989942c4cd948792b6622cf752c74d16741cfc97106cf9ead55743)
(k 8 11 0xb52c8853389ca3446a142acb2b5db9b45a8851a487468a1dac35d6d091232a8695ad2cadad685b2a0c4a5119e8971cc4f4d2835eb1418a5aca67e2c6461067b028af6aa56c8e8a2c6c50f656ad511091d55068d2220f68325410cc22cad51aab02d51a6d41af69acd055ab448b365215aab242a68cd94a0c418af771064a89390d957a334669c4850cf391635d5564c433af5170f0879d836a1c2f6ca4c6e2514592e054a191f4910ed68a7cc4b2d0f266d55ab56315))
(br 136
(k 8 12 0x3353d09ec759e4744e6e2a0cf6630f11dcc9822731d988c14e6374713d337474e4ea64cec11d66dd74e9c925b48b5b368313aab192a391b4ec8f910cdc753a2ac83669ce8a11db9aac238473d8be9b11d4db244d93d24d564f4f65ac314b749d2d9e835acfc2971d5959e4c53ba393905add6966291d5ecc403b55dd63a1571d4191da2cfc2768a11da5a0d6acf9ed3c24e72588832629e9314a963456289fa8e87ca59a0b75550664cfc64cee4b5b05369615e8e334b1adb168a1925899b5b4a64a11e2f54228f4562d6e7b37)
(k 7 13 0x9dc853d16ecd090c958a175a693b5d4ee958ab242eaca1d4c96299a2771513948ca4cee2b7156ac42b562214cd468468ad95c6d4bd1c26f4d468a6cf52e0b9469b672752b4c9458a2d1c16250eca759e823ac62a6d5591b22a456d26788ad34a29918ad1f12216ca690a6cf4da22d9e8d41af459e7e4f4565573f29697306871d))))
(br 146
(br 130
(br 173
(k 8 11 0x14ac52dc5498a212c5528a096d6e23446891a354ac510ab7aaa445b8978d88d0ce2a6fe9735ab46256e17711a595ba46aa4a55a242bd2b592484526d2a911a5ed461e8b0975688d1ee1e2b56224456aab370f70f5b87b09b9eeba5d1094847e8793b4bab5929b094d0d6a0f6cd6289096a4fe12c56787f19a8d212c55e8332aa8d936932a243d168dc8c9b82cb36aa7b5b8b516a286b5ae9741fe125aaf4a9ab59283)
(br 161
(k 8 12 0x8eaee2bca49ed4c656ce4f6a625c123515292f29bb98c0a9d448eca6fe9712952a0c949292248ea9507678da4c59e520c729419774b8c90adb49b4213970c667ddd069ba449e86354ea30fc59299da2c5a84bd95292533b21c2b4d24cd518e98d9242494ad5620da225230926294ad48eb056e9b08eddd4a33cbba959227e8dda45666694dd56a1a5335640898e85eee2b5372960824582a4ccc5542cddd4a60ca59a47411b775a6aa2debd9fc91a8ca48ecf612ab)
(k 8 14 0x4f490ccc0f2909837b99a6cba9629e8a0a7b1b67aa44f53b48c48a5cd64189db249f94b3d14a4fd93334db148794298848a1f2318a4759258a6c8ea7a52819f4f8323a5e99a6b19f55388489ad0f5551aabc580d7878ecbc2ef1d4d850cbcbbd655733bd85de3a9123b3d23aaad0637510c90ad64dd5369e93f948305294858a1ee629b09bc1aae6621e8b0c962aaa9b159879921936518d2eb7b33ca6aaaba8cdc18d5baae7e02d67f754db16ca282a95742a683c691b8ec267a4dc66eba05aa363b5d8dcfc488b4d555a2d256a6d6d64cee521ac19e7f73048cfee62349fc75379b05eda67e8788488dc6a450f9b937a98192919be0d360a099d233f26e5be5e1364771a919fe0d578b061d3662d571d033a44c155c3e5e26e6f7b27a0cda4e3a919fc6ea367)))
(br 136
(k 8 11 0xc927e9b8a09933f2e7375595324c285067b0da46a6eb6106b517ac943c58d69c59691064c592b59f8c99dd9c4a59aaa8a14c61e22abd64cdf12b70931ac9b9ed0619a7b8d619b373da0f2e9d93743cb38631374ecef1212a9dcbb2536c50e59d94f2b73314f1d9533b6498b56c99ab74f8789318a6496e555267b4ec2988ada440d8f161428d2deb68b12a588b4ade1e45466cce54b15929b17a6690f468a54daae6f6d)
(k 8 14 0x5de8650d0450a6eb10bb9ed53ad951a79459f8c52cf7b9da8650c50cbb4d2340c4d7676b12e250e9b2f8a8b115d4da5e4994ab41e63608ad0e5e7f55846d4429906b725e0833fcbe2b4345af40ea975691a0932f41b16d22a48db149792262d56335598dd442b56265d1614541b16b35b918bd0bd9ca4c488a11dcec419ec29b1518db1ca6860c95bc54369525b858a5f63a1ca43269a1927fc685ea053125ed290d47162a4588a56497b51162508acaa73964d0eb68b03155a3f588b8a767b18b5133615a7f58ca4276ad589432777107b3fe6e5f1564a6c9e8a1cec332e22e45697b6964cbe2a2e2b1cbc56ac4b495acd94aae6f09)))
(br 130
(br 77
(k 8 13 0x13b50c348e5589567f14b878aba3888a1e692c472a1eb7ad91543e8769133b692f1511eeef33156596ff4790d34a1a1e287472a78b2cf3b153a1d6e2a10f24eb74588cf44dd679784b9b56251460dd4a28a4d0ed32f87854992b0d945de9a594af4ecb75f599bfccc01f3a952692c42a7371dcbef747908b6d0d371577303f4b8b69e5920d743169a1e24b4db556690f21371f9e4308b2ab3f8750ea3c8fd2eb18aab452c546f72f3f94b077bdcbd3f4c862933a8e2c31a2aa54648f649b16a34b161a8a1e2ee2976abfdd6677ba7868d5ab6ad49f85fcf230ab6eb1517f4a8319277f62897304c535d46871d)
(br 85
(k 7 10 0x6121235ba8610d6c2bd17a51e5e357614f61e0d2c926f0f1654bedb478a83accc1e73ab5183514563a2f4ad16b0f4745e8bd2b484f04c22f41b6ea84ab6d29ec54ff4322a8ea762c2d1c565e15a06729329c13f9845ec466e0c2b4dc50f1924de1f1506354a91a895102ad06df618ac7686b7)
(k 8 12 0x23b4b11d59d43a59472b6b647562a90a90e6912d4398ea975689ea44a18f31d2d82f6ca58d6c978670f63a58d2cd656c36921a39d4a7c74f6c50912b66e244b3b9447537c5a874b14148d6cb656cad9ccf6b70336289fadc9fb16ce122c529a8e8a956b244858a142a8c5686bd3584890e4522a2f6ea8490e5715243c1f92767629a412365091c259e69629ac2958a1128503b0b56a875b9eeb627a2f50e4524218a91a8c74318b5a19521744c98c93629a4629435457a3159e6b04485942a956e2bca5629ee968308ed843086b755e8a8c745152e9bc5433d830f06d2b5625a43490f155e9fe862bc4852a8e92956b24b15493f2d34b0b614e9645521b6cec9da973721e21f6f4ec649b787dae2a544cda1f158ed0c87a76588f64f4ad33ac9115a1aa2651a89e974729b4ad2cd6d6e8b)))
(k 8 14 0xbd1675588da0d675b858954a7cf463556356ab9ed1c0ba9578f67569675ac76874114a58aba2544dac4b50b1b4972ab5682ad0cc55ecdc8e89b855b3aad5a296da26c9dd6d6e26d8a05556d040aaad558ad4dc74a09abb3a5e8b25ec10ad0559955aa52f6ca294e08b1294aaada08ab50421d56a52f63b75a1c3c15b569422f507232964db253d6283dd9c569432c6ce2f4a7ab65f692ce156ad0ad9da8f9f0ad22d9367589394a4628b755dc42dd165a5560fe9d28a3fab536c997cde2b091922acc952852c3c4752a18b9799d3ac98a84ab24b554820d6b5543c4ee1e27ab52aa43eb69ba54da54d1b2ac326a65553797e257b1513da59921b31b27ea5e256b1d5b85883aac56a12f2ea751d64a6c46e2a9e8c935a0d8b110b9284b19b95346c3693a8b648b10ea4ea845bad44e87b6296e45b2622e5))))
(br 140
(br 98
(br 130
(br 77
(k 8 12 0x2053127f1d22a27731c09834ee7e6911534a3a630a39f898a4a88a7490acb4d9d89f89b4d1f414546444fe9d9b9ec47428f3fad8c6a8f5b9ba5f063242b52f479d81b5228ee1c2b4da1e5834b12256cdd260c1444db3b1322d622753251d3dac460d1b2534b9f8c955464b365b27ab2d2e762ab3d5dc48551bf9872dcec13bcda45633fad818e96cd96c288da83a18b10914686758ab4588f6c99badc4994720c94a7b4b3d8358b53ddfc1d48dc396e7660c636979b16a9dd1c0f8671ec8e24cb7879f8ad951a5cfc9f86d1ef762a4d61d48d2d8bfe9cb2e1e973ba788db3608c2e8be965b20e861ec849b460860d74ad26e04546628a98263131456eaa8983290adc689116eb5b8cfe6e9f)
(br 65
(k 8 13 0x1655453d23a246c92a31dbb8bbb1bc3b3cfc9892922b31e1d0c16b679f9ec98a6e27e7e4fed64fca3cdc46d9d2691827e7e2e2a3e5e6e930b4dc4b4dff2e4d6ee9b84f713971559addedf2335835a7c5ab246484e95233b7a6e364b59f9f4a39354dc508a15a9356ccfd3ecd3dd6c2465125ea25089722263648919442859a6d4f866a844691e88a459e4c44b89f98ddc3692f3723a13e6d33cd22a2cf2dd233f2ee13e4cddc49e9e9f232d9772ee64d3c334c6d46ee2e25c561cde9eb616b29b3cfc2a521142b54f85a9f593373dd2c15c8daa8b2a5e8e048e6b77ad93fb3d556e2ef3f063bb88636d0c5de4608e6b0aa911a5cd6fe037bbd2e8ecd3dd6d3e1ec48e7e6107badc45931b)
(br 73
(k 8 13 0xd73b27646d3b29e6c9f8568be3dcef462f6b12dca65ed6535d2c13e7ba584faf65b9d852e7a0ae77bb8d84fd3e918ad2c52f3b04ff6a6724660a7c91dff0e1b59fdc57fd3d2cd74f058d1e76121165bda7efe2c21ed468f3b04ca44ad5887b29a9f9b4c14fd2cd7370c15468e2a37b4b8bfd466e59c2c68e0b1a39aefe978d8acdfc1825b8ed9e974311ab2965336b288d5e8c14456267a388d2363491acf0b4c468eb1488b12ca1229758c6c5892e469ad5a0566d48c338e6488cd60848a8414efecbc8c5c48d15cdcda6b07304dcd6411cc5652c6e6d5083352d6a7b084b354219d2203e6d304ea16b3f52c2764144542cd3d82b19b4f542371621b4209eccd975421f3996d3f5b)
(k 7 11 0x13fb984ff6f2335dac27a31dfcd60c95ccf62f9fd2c648a607b64e1c18d93b71095452f4735cec2759227eb9a4407fa88913ab24c66b2622b34d649ee96324584a5d97463b2f6326fe24365a39ae77370b1988bbf0d2e53c948cdd46625b17f31cde96212a8a5ca8951bdcde7743))))
(br 108
(k 8 14 0xa74b4dc9da3743222468ee40d6c234da0c65111a6da5866a34668cdb1ca6362ab4d2533f29a336535b3da0c18c6d47409db2d2e6a8ea041469a0b74b94a34f29b23a2971d31a8c10a692d894d6cf65083594423630f4d88b3522349b51a13d4892a8d4d84f44fed6a1d2e3a4743d84ed6cd73d09a9ee7ecd88944888f615b9e869a59ac16d1a4fe22cd28d34284b63d85093f88d6c48da7238fea186d9bd2cd60daa114d0515140dca3359f9eeb71166ca5069f2528ea4225c9f1ec50e531d4849d93b0be634569a954d85687f2f9a48d29e7b2131529a94c7546c90be23a6b4b90f4742c9f4f205c9467b1b29613d2895c698d9e415a519889fd6d1b88a420a24bd46966b41820ecf3f263430b2648b7419232a2972465f35d2c9088d64ced46bd)
(k 7 9 0x52cb18ea348e91d5891a4d49f50a4c8d8ada369907b33d32a19a8618ea0c8e9315568a514ad9ae4228a7b0a99fac448a628aa544b663214d8a3cdcbda6ca3a5a48e3b4b2ca165a7a87c31192dbaced46c9)))
(br 108
(br 138
(k 7 12 0xad3343ea04508cda18287359e8b3dd642ad0ca5084758492cda08ad292cd94a343888d2ac4c5439a85425223d0c7d6b44e47d249d8289e5161a451559b55ab104f68653d439d95c0b1484e29f05158ab4f213e33d551a6d45869234b113d38a7c14562ad5584a6ce40d8428e69b2a7b312d6adc8506bd)
(br 142
(k 7 12 0x852d44485ecc50a33d6b4b0b5e140ce6d2b557754283c96c41902554a5dd6deab5acfc2ab3db4858a1c45af45be962f6d6ab9882de6d16a9f3d8a8835a6283badbd574b11a5adae7e2625567a4c555bad2c9e93d3e85ed46636b91d3c6795a6689b15aab1167d1569fa62679acca16b94adc11298d2d0620c332636b45af4a795a135a79133f4c57aab4282633f418c14faad6b43)
(k 8 11 0x8511b2927e5ac4453d563da46b10b15689ccc5060d68308336d942349caacda18c570a28d0a22968b334da9f41956aa0ce568ad559b44c491c86ca8342af4558ab7048793eb1508ab58455a16aa18c53c9f36aac20d1acfa18669ec468f74b15a076336866d41aac26c7b54855cfcc1a1a7d6a098d3d4352cae1624699c43ab49f36a2c42835a34b114358ab422e7e1fc8b98a7cdaab15d2ab1111bb2cc67a46d5b90891a9f550144f28b4fcc427e6343a5a0d7b35)))
(k 7 13 0xeb472471d13b67c941b4f69da8228367519631509dc559228f5b22b431353a97a1938113e792748aade77372b72310aaa9479ad2d1648d5151ca0cf45045eb1e2b1b28292850c566a4d4f626b5591d6d065c449515cea3c4193520d3e64a844f83b2de6b3688a9b6da46d07552e251d150cfaf20d1e27cc913e64db48aa0d43370d0cd5822d22c49fb1cd49a858f1a9f5ecdb418ad0d56cd)))
(br 130
(br 77
(k 8 13 0x4242423d1b57998873949e411b3f848879298e9e582b71821ec1f20d529f1224c49faa40bacdee29f43eb6aeca56a07ead0b71d033cc5270f3c8a1c747b4bac4889024749d4889bcecb729e630fe4fd43b493fa9853cb787243379d94312da1da40b78bbb959a8acb4f319466227c9d529371635b2ee2a299af667a78812c6b78305340a5e2b5633b03bb2a3a634b8949214c6b6b51514ce9e4feb773133ada0ca88cbdee6613a6b266be9334eeeeb6971625a82cd6e42544ddd6cadc269e13b5b13b713fcdcf6c9)
(k 8 14 0x4cd934f0b15694f2c294cdd933b2c213e6ba7891d3c90cdc8484b9aefead0794a58259d6584d567627a23b09a7e1cb28d69dc8c4269e978d825d620a66d2daaa9116a358370561999c288ce770433bad49e9553b91a6b9b97f26e1a6fe412120f7979b829e1eff4f4f4b69f26e262a914e9e9e81b4c150a7c4a482137c199ceeb135c3c2fe978d8245629735ab6b69301228d499214259f4fa84c92993f48c294ae192a567d3f533b884926ad358cd16a9f19a770eea90eec93d84f6b69f2b654c844f95b09f299233bd55422fea548c24526a23d852d0ca656b263683))
(k 7 11 0x773581b555209ae769f4b446894d6d07232422f54f486362533708d2869756965a7ced464c48ad0c45531c3cec51cfc50e769f93b8acb44187b4b8914f84692ea3484c76913fc1ae24b49f18ca9af6a1cee2a1f49d3360fb713d9d466ccd8fc9fc4ceeb6574588f64f9fc56eba911621e48dbaa8e53374db241599dcb5621532d09b54cde22e5))))))
(br 141
(br 85
(br 128
(br 161
(br 104
(k 8 13 0x4543368b2923a4768a8ac9c22a9f9383759a432d421ac42c62a9fb383891a5307f3687322692430c13991521a7c5264e27d89a3ace6334cec5dc67234938acad67b1db38aed058e11b4d3122d5020b53999ab726ee31d9f88d50446d9cb8af60fc43b3a2e76474336837b05b91b8d2246a8b14a255ba294b166b1c8aa0a3351a454a5b356249e3b3fa4a4c669054f927a086eb354b8e9413344fa4f050dd6697727e0a045dbd6edd29b972aa4f98f779e84fdde4f1db886ed346088d27e770515156460a7e0a14a6fcc77329a0c6b553eef4b14a2956b059ec76ce13d82d64417074d08d668d652c16b71a88bbe76b305938b514a5ac14186ee358b5c1d54aaa0b4b9ec767ed9)
(br 99
(k 8 15 0x19b1919a7129b7319a26dba4194233466936dd49d94648a695fb2a55713493e33418d9b55063bbd2e3ad9115bb93e588cd20c3356293b988307166864b3506a10529c59a19a636ea4eca3345894a6696c256ca608956eae625512691826e8c94754a27d4f2bf7313a892e2c10fe31b74d25cd9b7707f2293d081ba933b15e4d21c4a6334c65f96831a94192714a8dd095648baabf6552cb6e26922a66a7cca8fe066916e2ad2973d31c75b3671ba6690619b65498b10369678a9a5926ea24504b1afdce5b5d282588a503c8baada5b6426d2a2554ac98e8c9192b18a885034c648e4da55ba2b42b63b8308aa7d9258c64122a53485d589c4275922451d5298d9b49)
(k 6 12 0x850daa107342942c111d93942c929a27a27b5993b2431b060a33418d8305262136544cd2983731eceee042a93a906d1b98c5bb2e0c2d4b77793d2e3ad9)))
(br 179
(br 177
(k 7 12 0x16e589061bb2f31866a3ab994b4a527a4835e1676633493b4749c88c9ee768b02e90d4a9ca0c54696335479ca4e16e8ce8c8e9ae5e49c6ea332fb986ea2b892326e9332f9d98db22968c8b523d062ee97c74978f259b98d66349b4435906294e23346cddc5acbc5365e0d37716b2f11a0c668636ea4e320fc4e9ad7314a931292d5736ea0e4ec7)
(br 185
(br 73
(k 6 9 0x8e86cad4ce20a4bc93cf63ab52c8c135b4411d5aa348eadc588cd3891a304dd5b9ac609051715bc756a5968cfc19a67348d13340d3b71b98e4e0fa4159b2f19ab119a6e9a632c7)
(k 8 12 0x11197dd44164e41632c104464e372322f31b2464866c652a3053f13f6499a60c653f2116ee516249d3e2433f2b28ec9c11e7e4fcecd22be8ccec4fa8a2c51d9fc9e222d43763b514644760a1bb1d9ec9c18cf60b3194fcedb2d102d63b3f6c9ca4fc6694a4fd5a4724e2d65e0cd36862b59fc44037bbc76a25dd1d23b3d9385329e6b08616f1d2c99ca685952e3a479fb65a22634b4fc1b31568882a22cd09d1b2b523b267f1906c91988a0acd06c98c5696a4e91c6ec99f88968c9d3e13e348b5334e35125e3e92f13a1b542c925f1166888cb46e88a91d9b2f34c644bd2203ca7d92ad08618c6edd34864891888dc36a0a0f7458889d28b054462a4766c9d8e83))
(k 8 11 0x304d10cd38b1c638c11821b59ac734632394d146eec11ad9688b53743e8cd9398c669c58e831823058e334c10a511daacfd6a20b3f66a340a136b367e60c6776182162cd23a2c9630511a5bb767ed119a6eb1cd6294449ba4fc642d5a28d0a56685a41198dbb196382dd131168cbc415a214582b454a2224151d6cb444767a10a690d1c6b3446c76ec9c555056c8a13244748ed919a3f458cd0364db058cb253e0cd415ab23c9c6c8d591d9a4152f6ec658e5144648f0519a63a4c2d51a20acd3765e8ec448e837308a50ba2359ab524e235278ec148ed968cfd0783)))
(k 8 14 0x232c1116cd39428632c71a22431963a0c13d52eaad19f9052d4dd19d8e9b0989a6f625423311aab467e21490ddc428c9476ee710f62d321609a29b043358b4b06424853fbbc653e1a31105ddb35568cfc4659a46592555a29f2421a45a915669c6a25446cd55314d8c933496de43653a4456a66d5632c7418db9414eeaad109d8d62dc4d86b5b99d3bc38545364f56f1dbbd55a33f20aa0819d42cd3486b25e7d19b5519aa18c882b04529a26e99d36c749dcc88973498aa8d94188d167292519ecd0d2375067f0dd4186e86931e9ee6334dd49c658f6312f1ee4d8d33b04b9ada293bd89515582b467e5dc4b6ef6d105608b5416429fd453e20cbd8faaaa6c648c1828d10d2c93f8609776c90c6495582dcc934d9ad8f33)))
(br 110
(br 179
(br 161
(k 8 13 0x949354a452676afb271212b31b29a48d12907f44ce44a4fead5e89b26aa38e67f68ac4545a21b2bd3467b050bd9caa219ad12f6520b5265a2932e6bd1a22e2c7302a5b46720831ae9629a4171377b9b46a2d99e81fcd9568d99a8b50b743b667ebd151456921fcc12d57a5c57d2e7771ac4cac5b2d127a4ab1e631d02b50ec15e8c112ac963832502bd10664922d11224f4d6324934a8d12459ac7082a52d96880fccd6c98c9493293638af98c35a0a835eddc0d94098d7a1ac95048cf4d64ab258f65348122cd6cb1c205b2bd122365476fc7224aa2ca4da3643668f4f4e67ad14680fe45ab4862bf3f0fead39af49f86d1fd164988b39b456319)
(br 73
(k 8 12 0x418911366763b64d10c76c835a349b68c74364b5688b55e835a3435a6d8f111491230568c9425ec1116b15e82f19c8b20c41a3c0fc6c922679f9ada24bc6cce41226720cb219cd74763c644458e18f11a882f4ba3598e6a5b8d19286b0d12ca2c418fa0c72f1a28d35b1e336313d468ad15b315b846b44b895fa3cfc48b1e322dc4bd6abd04899a676898c4c4c61b3114951a1f45d33632c741898b4441498c46aac74de4c1b2c15e92f4c497c5466888a332f4756b3d6888c84756e8ca1db2bd1b2163318a8732444d91d5bad67ad19f8690d927a838cd8c978d946d558f73)
(br 65
(k 8 13 0x19c6caf4235b2d10676c9515e8bd26a135b791e7e93b65a31d0b6a351d6c96a4bd7a4b4d925a2363c4419b0568c942d6222b482a35b216a6c9fc5acfc82a2d7a25f4749c23b64968fa178692349ecbc8e2363c649a8d90bd68852cc6d16cdbe3a0b59ab4496b1e22324d19284470ab7916d10fa1f47f3584465e4766b1e321fd8c4f6220478ac378ecf53123b276c882c54468bad92d57a3349b14288cf44c453cb58ecf4ced90671adb25aaf67e1052c85d1236535c648ca0a1931966c544d6228c83dc465a1b3350d71933cf58f73)
(k 7 12 0x111b7cd44aa5e4b4b23ec6425f158c811d47b65a25d08f68a567b730d923aa888d88e9c2358e445a2122c71fce67a1fcc90d291094b1d356c97b7705ee156f68cbe326b1350fe97c444bedf1d149adc944a57a2c5a31911821e62476a24756e8caf49ea62d117a728f73b0955e87b15149e7b1d6898c4557a04e33937150cf3d68cfee673))))
(br 161
(br 99
(k 7 12 0x4644666a048a4c3199c33a0f777711d20f2e4251dbbe0e7e1a22cb4764d746891d11db2dddb335046a3a9317368c6e83bbcfcd73d0d2848c98ea96625774744767f099e8d11146c8614544c84590c5364b3eea2667a691393384356a36329509a8b2dde7ed98e94123ab9cfe123240cea146c264a324688c934464a47121b24569283a09a434539338d126ad9418a4d044944b3548a3632cd)
(br 159
(k 8 14 0x3649e91d20c6bcb955233712131dbb884dcd4220aba88edc55fdd8b141519c1e5ca6c9e922328d15ab118329e691acaa9b67b1d6cb4482891e05655cc46e0e7a1398cac436a662363305083438aaa1c8e8bf666ceb610687b9919424aaacb1dc1cf72e2cb7319248d299c9658ee0e4e2c494a33051715845d2c76eba8251750634468a54b18ecf48296206cc76a373058c76a3815967b8313d4283d036ce62b754b9ac426d24756a14c3492c22c7e836cd2eeebd)
(k 8 11 0x235b2608304d365236baa4860c16f6bd17a0cbaef719eb663a27a4ae044757a47577b8b653b524d21a51d4643994123632cd282469494ecbd92c16f6d10c10c1b29a48d232b10b18a821ac58223b31163196ccd451e0a0da438e6ad58d257a2c422a952c57b811053496214a417733d8e883234b147494a622ef6357e32559ab6446a4e18c9aa34364a6b1a3ceca58648e69511a58af4348cd08d1a15a23589563223a468d21a706cd19ab192d25a28b)))
(br 167
(k 8 11 0x554c4cc434663191339d97349893728531ef735edec555319e95524731438b124b9d0c93ea6261e9723a4923246832322dd1991e8c2936f24ec7bb689ca8b155284e623d5527a92dcd260939eadc47c66462aa23b77b9a4c4751941c8e9621c50aab3d04463b559e849a1e62b70b11f73a98c657b3f11d6884feab518293f234829f6321268d1732e6939f951a4de45ce7f559e8446f248c2aa8dd3c451da8cf44b493bb864ca4fa98c66965e45ad77bc95daad45312e6446ba674fa98c665ec7)
(k 8 12 0x13d1a3190fe1a57a12d9a08e1a48d12e147d27a3fc1a0c2357a1428d68a4c5553167498d94b2cd420b7bb2963495e8b70ceb1033c96aa50a348cd2da3232320d949c659a4d5270a21a52f1f8649a4a5a0b414bee68328297ccc496aa4be624bd6e223552132546888a8f794c632936891919c1f48e675551f8b9364b5b9a0c4665e4656246a4c5b91a97ccd7b3f1061499ca35265049cc15091354199c4e5154251a93e08275b305424848d99a99c46a6a93aa841cbc0ea9b49a544ac26621ac64850a3612cd109468932ef3335c164a20a12246e14d6832ca2c8691a28d35a4c4acc632c7))))
(br 104
(br 140
(br 161
(k 8 10 0x52493135469254d562cd26a4d53e19a56cd563151164f67ec489727f3d4682088aa4a6d29a2d623048322a4568f494faf46090633d671633f0919293ea106d9ea2abdb98234b19fe5c8ad9c5ee4b47a494728f490b11494f90e2a60d9e770519e6083496251304154a22d4db3d5e8144f21e4db3d1395e8459b54118dbacd55ab18a97108357e6a510715888b20ca3151299f89fad69a2f4b18a9b59a22c554da831829124660a7e0ad9)
(br 179
(k 8 12 0x2c623d1c4c6eb3d06d9eaf43054db18c127f4513f4da394d1064e5273f9eb34369825be2a1628b27c6b08adbd62230f6138146777509ac54d7494fdcce61e4bd29a26b733db3466c55062f45a86d9fb344a4d22b5631549b646c8554adba9333f2f8a3d3497e05113698224ed911e4bc8e367562d47f3f132a492f11a122c726e5e58cfcda51d8293c189ec9c9e8cddbe2b3b162454cf3f17a05a99e7f3d25f15368b52aacd3da0c368b54555a13d36a34b1aaa4ee705)
(k 8 14 0x5dd4b9fd55311559fa0cdd941143779f8c1115219ac4cddd3e3645c58e3da625de7f3d12f27e67bbc55060d6506ef3f06711a3748b1d27732d622ede2bb2fb98c749d8c496a23352f8a8aaaf4a11429ddbc2f6ef5910631ee693828cd4146393f7120b492e22e6359b4416ee83aacfdb32322217d42162670a10a2ac9ac2843e284f698dfc486825fd559a89ae7e636fd3899bba7ee631c8898e4bc978fe7f8306d5088299db22b27b1156c9453e1426749c4bedf979fdcd06125b8c1420d8f7308397893a0d3ebd24e4d48d2b305508a1aad240db6f97882dc45ee06ee20d274f850e145c4b220d426763b66464c45e8bdc0947246937b141aa9715e511a39052aba72f347a58a14c450d1c4456b559784d6722d68e8d20a5569288ac441542416ab2fc195f0db97b9cfc2462ea46aa4a96a5cd550daa166b1d275b)))
(k 8 14 0x2c49785c6b7359ed0452e5227c4fc8eb62869cd2d0f9e92f50e2b0915f05bc567f5b9993f57c5565e5e92726e2a0b52e93b150e693af53f5b23a2d5359e92706793b262b67b9c444748318ee68788aa52cd566462c70f08d509774f8712928dacc8eb62d2bd1165a53e58cec0d22b5267119a8d58c8c51e9226b3d51d7b0fa189f17a5cd26141a8dcd43bb03357b552866613b90ccd3d13f506ab51b99ac4fc9f5e9474993f0ad588c746d242359abdaa84fc8c4d58e9fdcc99a7e4f9ac46a7e3053f8350d6c1fd0f8483057a9f04ccb58eaf44263a93a8cfee69d8cd28f09a4d0cc09492ee4491d52af4c08949b6762b69fb369293c18476ee295359385099c33a0c8ea4e7f51b98306d33b2b28ed4549a1d9e0b25))
(k 7 13 0x13ebd0a1906a14f88b45450d6c4f93558d0d7acd123669024d42c6920aab19ac541b51a59c4fcdb430f620c41d9c58d0cda559a8a6d0c23687358ab344a68623642047cb5076718211c8f36d0e6ab54f8894544fa7e4fc9f4c6b648535214aaa6b3f22411d8cbb8434f9715567f73b3a0c27eb64d663230b18a85367b554567e0989553e2724358e5468563099ad0d7ad9))))
(br 77
(br 128
(br 161
(br 114
(k 5 8 0xc77ba7abf3b13e850963049f354c6770b5688dd2d58293)
(br 104
(k 7 14 0x956a89758b74258c6c90418fe7e5ecc65650552c46820b3f998b54164fb71f8a991d9fddc828595ac9cce5b0b5118f205a8fe7f9749e0a8349dcca089f27b278287916b058e882c755f1838292c8e91d0b52363ab782a4e7e4f46ea5493c16a6d91bab7a1e54ebe11d7f93858a5d0f08b18d2e87d768f3b0afe0cc1c9e9649c971bb0f1aa8ed6493d2d2a3741a68e9743d6265c2f6979dd1e0b49)
(k 8 10 0x296c123a10631d95ba5949496527cc74782b24bd89318cba20cc14fb1424d8a1b3053759e5942583585b82d94c6af0b2b7505349058eb659224f5562d776bc3663a365928c9831336cddcb2983a98d9bbc9e0b7302d6a2d9b891d4170616a9308d20b1da8b66ef4b4fcfca99262943189f1a6a6c9969834fc4b8d9649274b3585263a5765a2eedd49d2c49b06306c9ae852b74349b2c9a9cf4f24b4afce41a47e4f94c14a971f88796d3e0dd528fc326e69f29d4c6e833b76962a6a5b74b61baa587a4d2ac7)))
(br 169
(br 98
(k 7 10 0x4149da1e2669d9b60ad114a4b9922d36505290f0f4d8785697729cb53b82c842bf2d5652a16a49b456225c8328ebb86320f2e6d049ccd2d6394e0a4746cb250f27e9dc142c6ca14a5382a3b2d90eec9d8c3dd496a7f055485353f82a5a19281afe1c41431cb70e4142dcaa2a4b92064b2dafe5e4287082d252d21436a62638e6d9c398715268e5d0606a92cef9761d2f2f)
(k 8 13 0x1154746391d4a8a4ccd3bb6c144860a87022d3bbde1e0b2f10554882d253963a4209db260aa94850e063dee0b87979f416ed9106b6abf6518257d932d909654b52f6397711d415b296c84908c182af625b2126705afb1c18dbbdcd3b5a89327ac73060ad1082b652d90a1c20f2e65edb2f2c92d16e88a76d10d1cb868e5edb2f05a95f64cb422f2ed990a1c8f550096ab4d263afb264215217f0a631d959321afe1c9e82df0e0b52dcb4d9afb2643974397b65e5f31))
(br 153
(k 8 13 0x9f90a7e2be4bc150f04a93ac96394cd6524c729231ee6832f663a5e5e7b057d55608c4a54c162ac76e9f831693a743d3e4fc9f2983badc13a1e9f39cec304e5344ee6386eb0468aef3f27cb63153f20a3456a9f0dd415aa5ce5ec7418c787a4c6ea0a294894149f98edd41a1e56482a1f470b9b160b2fa495f2be5b28e9706b68c3e7639497d242e72f628a8a62696495f25d83219683558f5d39425f8b5ce0a27d8987d2429ac582cfe2263)
(br 185
(k 8 12 0x16f3f27c1b79f8eed15b8c534413862974629b70e5b4fcec7b1ca0c990cc4c5348973b8e52f6d1038b045e9f2d98c9f96e22498dc52f4f90e484d16dc416ef3f062c152fbbb4e9f171416eed3a5ec73d8649f53110e97b149892f12e17ab58a773464f84fc85923258f2d25a2e38918f5f989555265f1131a0c4c582629a23150687839582688cf3196d0fbd80da796084bc87875dd8b210ce1825b3589d87d8ad14f89f3442d4dd0c582d9460882c858b4d2aa20a8d62d04b78708d828dd14d62890c956a52dba554c6aca4951ac58296f0f3b27a9090616b7133e97779f93f4f490cb41bacf1bb71bb95d0f331d3d2c6a8f26b0d541cbd8e93)
(k 7 11 0x3056a68862d953163d74131dbad4ee638c7a5863c6494ad4a5aaa3e89f62c14b657c5aa7cc74184b56ac111a5893ec587c8436a7a3e9053758a2a50e2cac3ddd06067b16ca08d62d956d9de1c6edde973f)))))
(br 110
(br 161
(br 140
(k 7 13 0x304d91e49ccfc6098c318631628ba3887b14d5b38438c77f06382d1c3484d18daa58d9e92151b98b16cddd399faa44ed624ec7905ba2e764989743cc695192a3c1412d3b45ac44657445a0b47192469494edab672393b03f9da2c2593949cfc4b857d1c116af6ad9c8e6335b443592633d3b132069ba9ad926324e7a2763f24d2ac7)
(k 8 13 0x4ed3918e0979db46a74109ccfd527294116e58b6487ceda305151167a5ce5a201fd4cb398ea210608b3f33d4526d1b9939b289caa33f0c935b1c21e35588734e4d6d16cc7418c93638b732464d4c6c8b3d4e768d1b31d68c24588c7b98b1c685784ad9e76d1648356fad19c8b172819389688c924c9dcf58e69356121263445cda2934add49a9739f887a9cf49a97317349ece7f4b09552c3ca0ca584a96ee7bf0c78a9b35f318afb44365a3710b11eb04af85ecb5dfdccb687a552621d2d0956dda241dccc0d7ea7678ecc46a8c91273d126b18e812339afae73f06964d260a0636491d20d2773109b9cec25d5ea4857a76978aac4a98c6499299d909a4c15a24b416cc73b1a293638277732dac5cb25))
(br 179
(br 73
(k 8 13 0x26ac7296d118ec5063d9613250a931d0f62c6488863d54e5af8912d8445a2b7355060676cb1e1f31152638e5929394243458e3167f1d0d19fc941ae73192d8c541e0c9a8d92a488b1d8a212c73464a4e41d4730ea3655a774a8d1588a943d7c4d63a2a31da596c1e5a28398d4c7b8589aea2152c58486cb1c364672db4416da2639ac88b167a5c50f8c8556768ed3cf722a456aa2563a72d7c115689d6aa2a43a8b8cfca6d4f6e1e4ced18e9ca5b01e56ad15ba0c31552222d963c3e6373)
(k 8 14 0x324a3c149a864aa4c76285463a82b45451a2951524889aa133b365a38718e6240b695d5d45930f23cf468a221b33d8e89e8c78a9a463a2a8eb644ad7c1b33d8ed2c8e3646cc740755bdbcd568c544f6225446ccf63b4b1928a8a93463a192a931c5f732dcc44766231887864c3c8f3d0b6afcc5a243c633942d4b743e7a214d60e54296c7b10f4a98e62d1b99cc1a67a6891d5b93f438c9344324cec73d86ca92c905797446d120a3648288c828bd92c7318c9394d12ca18d8e324d131c8e324c762c64318a38c900cc3adc144d52e92e7e25faf31b4434a222e84467ec931b1c8e324c762cf706325050f243cc42a3056492d20aa905d88b558e174444ba3260a4768cf6a683))
(br 167
(k 7 12 0x1731ef331ca2458f9d109a9909b88b1729091ee24ebe23ceda355032666a9d260a049a469309639cac518a31c9f98ec5b9c6432f530d5a22e7712e73f15d346e64bd1d99b1ea223a84d4d3f3945750fb991199911a9b1d8b3d0bdb44c7aea7e394a4a7e3d89e98f111ef4931a0c728d102dac582e5bd89d91dbbd2e7e21e9563a4ee62f6d13de6610f3d17d68864b653d1b31d1a315c3cbea731)
(k 8 13 0x51cc720a87ccc9f8d131d2618f05998c7049b658e4109ce05b241509b9a22d11a8e513354db2c723d54364366a62ed2509549ca4258ec51a221293b990504255260a4e0ac7b28c71056898e934cc20b3f418629a33f49e0c213952aa62e7e0b53a4c944989f98e43ee69335821e7e49aa4c762c641114bda3559f98e18f2f1cc7b0ee223979f95543cb563a4ee627e9e98f1527f119981d6e643a1288cf432b9fb985490773cbcbea731))))
(br 140
(br 104
(k 8 12 0x111223550775b92ec50c63641b25b23cfd6f671b220d4788820d4b9fd569e11a51ebf110889d6aa5b1b21b5aa83b386b0b3553143167e8308d2726d9f982306be3550767c1a4c18e6227e4fcef762dd3f27c5b93f3b3589f85b4fdac7bad8b127c3656e4fad421e7b9e87b16e2ac9b38970415b26d5b8514fdac8a8d53692e6306391e0a16a9f3c86a89d6499c428b58891cba7b4189116aad0aab151b4b08d0c54696a75aa84307d3e5b0d52d6aa356620b736d3c79067aa9758a8349dcc418d6276975888d27c5693b62ac451d2a58b561235445571b3a4e932ce2d35f25e8f49064d9e2a456be4bcee0a0f25560ab705ac14838a8ad60a7c5a91a56ac5b343)
(k 8 13 0x13ed906d16d3ed51b24fc9088a9b67e632427b24244e0dab6702b69edc552876acc44553f2a5aa1ab4d023a1d6b3501b506d543aa4c76cd0c6c8d99f86ca7c97ad9212aa2546caa68f3f1b2c727e41421daad990d3c243954fd626c88d0da836ad9c51e7e6089fe1cb6364cccfd065949f0c7a395b5f0d52a68e63905364414d93687d3e5b1b24467e83ade0d2618c648c640c840c69dc14b69f13e4b81b50ea90d943a7ed6354d9454555aa6d20b4f3188705d6393f550875493ec93da0c0d62352a9f6c9210634fdfc1953e31ebe27cb627d075582a4ee609fa3c145884a5b26324d3f3f125a394743d2a11a41b6459e9641c153f350836ab1e86c5))
(br 104
(k 8 14 0x506762829ddccd6c9192b1025e87419db943d9433196702dae6afc56cf53115af92f439d94319f5387c240cfa8cfc67d4c6798c3047ba8d9c476a299846d5459d4d16733cfea31d1673146b0fa7cb64cc9e96423b3dce955adb150693b993d4cc9e94799969a9b142149305b499aeaa34e83152690b627d069362d6c31506b98a8d6d69a9d9c4fe3a324b151c4987ca8b555251e1343a48c527e292a9da53f62eec354c1486666b2a6b9d9c94897a3d0e77052863162213958b64283259db94a98b7cb8bacf7123dcc754ebe1755f29a9ed2c43c1e4f631a0f47730839ea9753b38834fc176969f1973d89f49dcd3314d57eab53adc456a12eaf8a1cf4b73b25e58abc57e862a663b989ed9c18b3d57ecf5321eb3d0e770913f9e887cf6ce22a5a9e50623b672cf3d25e65e7b5ba983187bada553d99c459331)
(k 7 12 0x2cf5390ced93090b196b9442416f0eb9cfd3e424af4ec16d264ecb33f2b62455b848b12b75164d25524cc4989348c2499926c163852cb4b9cfc2138d9fd94c1aa74712da3961b292d24d65b992d2ea424c9c893fb0a9365a98a909f96b241aaa93265a5928f4999d3ca997958441d24cb95543f0f7349d6e4305)))))
(br 128
(br 179
(br 65
(k 7 11 0x31a2ca2b14e518e31d218c8e52334918e7b42868c155e06321ee73f22c3db1db2d51522a4688dc179a211d533f31cf61ab2118f2d18a9f9165498ed908e2e721b2abcc61b55f2344698c8b0af16b839f857cfcf6a909d57b447ec91422a72d07e11a67b9cfdb23651603dcfe0ad9549ca1a482b65a2b7)
(k 8 13 0x10519208952d360a95192d114a1154aa0b2736592c725a4b60a10fcfd343d99f3fc16a24164e9f052ada93d2c52d7cf65cc239a3b694993d2d3f3b11a5a8a8d2c6292a3f9175f20ac7528fc6498e325a20ec8288ec14b56c8774b062a7cd5829312433b18f2d64827cf246c14b509ed345469b319098ec96cdcea6052b1462b265b7313d4b6e6d98798c298a9a54d112a871aa6c9ca68adee654c648c518b53828b50651b6a634b250e2a6d91a4c67287b0b50f70542adda373238828c9438c60c597da43169b534088cb64a9a32629fd3e68dce1e73))
(k 7 11 0xe51a53f09dcf442e9e429f063d243974663c44c7630c621ec51ef5f1ee348698798ee6276c557ca75309f31f4e04ab24d6c7af818cd6c787ccccdaaa3258e43c64cb463c44c61a48b31c728fec634f491cb1103db25525ada33f0c61acf61ec6364b1ee60793498c54a1c3458ab705d21d8a4b4a9344e55b868adc4ca9ac5286da3debf7305bdc55f5a8c5968fea683))
(br 140
(k 8 13 0xd900909b66ad92ce9fcc5528343841cd422d072135b549089d97b239f89f31d212473f6a891b1c48d3f212d621c5e9ac504bdb988d3590c2f4d62f50e8391cfdb22920874920a08d23dfc8735c3c8c3d841b5646c70bd2398d152639ec2d47f8341cfeb627630712d90952f41a4d55e91c366630fb99cc5ad02364d50635ec54a20f21aaa9102bd43b644fed63181fcff0705368d91aaa931cf683b3b149ea7e4f8908f73d0f6c74fd06222635cec61aa8ac244853d9f88d4f97ad99190f07e09395cb7b9cfed665cc73da0c12fcbdc521c08a1a498935746284d5638629a46296e4f5bb27bab61e4e734fc8eb65cc6ce244ef1216e6a8255926acf4f647b99cc828b5b586acff0660cc1cfd6e1b26d318af20a11d4f358f3733da0eced1)
(k 8 12 0x43d3f27cc48c92d74b9f8d563a0c1ee47b98b518aaf8f7b9b25075319287863c3cd7330836ac8c4550618e833d93d4466622a222b72f56a1447b2dd9283a986a8c54fd2c64a6b2f91d6c18c286127b64a1e5ac7b0bd3261263418728b9abcafcec8aaf612c9a9d9c27a4f4af9081e49529a957ac9849ca324a90a564af44fce654d3d13e566a77329a8408e9dc849fa0ee614a60c242777325a53b095b21a9d9e0a1ace51069d97a87a470902bcf6832a70f2bf23849ca27c47846a7d8a6927a5b9734fa84a993e54ca9a0d2334af60b5b057e761ed150f683b9c25920c7732e75387949292890488f6839f9271839fa0e7b7313db986091d0f298891ed075382d9da325)))))
(br 145
(br 93
(br 134
(br 173
(br 104
(k 8 12 0x5690e8b0a982b54828a91e48d9998a9f062b245b8ccbe2dc9d16e3053ec53982eb242dd0b0523702a103a90ec522d92af1321099797d8a42497c9c41adca8a12c505a91a234b7971214bc76546b3274384ea628a90abd160436283b99e5c1d8c5acb0e22eff2720a49c712dc4872f8f4c835a0a8f21d8a734faf446821d1a4cd4c8b5b843cbc8b0b70cce60b79719761c772743d4d7a0f635e5c4696c5e9cc5e91a2317a02a9ac868746a6418213a84e61c4184868d43b153ed9)
(k 7 11 0x464a495ed513e252232552269a9f468836ab64468a911b095e88b03ec849145adc2a56e991595155620ea62b2ab9784318443d553ec851abd00fcd65ea2d1ad56cab4578b0cc57a17a9f8c8bd6a860c8490d240f25f233515484be62529e642bd828bd15a8ccbc64b54a285ecc4ca21d5b530f65eb1c20aa12a82f50539a54a8a1c305426b8ca7db2c5))
(br 167
(k 8 13 0x152b74398e23aab2428d45b645e9aa2548731c2852a43a7db2c504598a739089fdac2f63b4b23a27f6b9e921ac9ccf213e8d171b7ab2bd1459f8ace5d3ed943b446c9aa02ded71d55b655a0735bc845654b9a8bd8c9e452c8eadd195ea1da2192d50ab6cab45e831af4f2364bd43b47763b232628bd0b94297aa36a81f48790adc22cf25183c9446d488bd1b50f3510f19102459aab910e2a25ba1e7e63b15b21356caac2f557214bc2ac996c8b75e9e41a7b5b473f5b805b5bd667e435ea1da28317a2f6322f5aa0832356ead020d0e6517a21d6f196281848690a342faac4748d90add5b3f2a23545091ac58ca7db23546491a1573f039d145562a7ecaa11459e89f4fe421064851a433050e22c4863b3f2faf4234835e91d2a28d0b5890d17468d43adc2350ebd9f8bd04ca1c868d4fb65a26b)
(k 8 12 0x82d94105b29cda2a12f6346a6bd105318fa2a79339b6427e321b25e90b6b6888c9e848dae323644f89f3c8306fe9f829cda25b07d6c9492429ed64e60d99ed344f64e8aa42bd1b23667e90c14665d43677624fbb226ff7712113e9f8bc82c658a4f4909219fd941ce0a485593cb65a36b11e8c64d2757949d58d9b58a4eac978d1364f36309ec8497c57576b4583667ac525ed105658b714bcc6af14d6c93d28f0e18cfe4851597eaea6156a2dac24f6bc186898a5664f6bddcf456455cf5b22ada2792ee2b2b7286d65dcd5dac665d412359c6daf070528e7e830a8d966213e23aa2b667e32b167a0e255b64426c6d50a4e5545bd93e13a0d984a84469fb18b596b58db39d2d7499fb163217b3188aa42bd458acaf54d9fb646aabd5a6b)))
(br 104
(br 155
(k 7 11 0x913c8a197c242e6912d6a2023542a9c0ae7519995b246130515b9792117a4292256c919395ba28a951551998acaf6423382cc427ad58a89fc759b17b27e5eacc24f217ad93465ed3fb9850a2c9fadc252a4c4c53262622318393a0ed649eb68b0a8cf4aec9ee69f15b2b69f17a3b508ad8ce620f6630f69f62dec13ddd8eca697346f05425257362cfe0b19)
(br 173
(br 140
(k 8 12 0x424c12b42a9926a8e66d2b212f0e53539939aa32f2797af4212bd366de4841425784e84566ab49bdb0e276a6a5f0593a2c1833518a1457b21084af642828cc6293911cbef6212bd039c858ad9b78c520a4c8416ff0962cd4bd90550905105bfc258b49c3873274524e6bd27a2150990a925270e10a8727a2dc993160a73bf94490951628358e6bd478c55270e08d5ec84995246491ac5bf90e4e9f0f2314a14a8938d9a5d3469d2734cbe0ac7)
(k 7 12 0x32426abdbfb146a8bd3549f62d2c17b9b9acbca288499d4bc9f9a8998cd614bea6bd9393b2121753ea10f258612bd6285ed445eb045ea2c14d2ea14bd1ace69f5b8a49a4a6a7a22d6e27a5d4fa1427e9a27c6636a85530518a978a12342f66a79028abdcbd4c9f62a1c549421d4bd62cbe122a33d0a9a8d24609732ef49a8ccc574ad549552851a276d511a9f21ebd62c260b25))
(k 6 9 0x354cdcbc4a68a2537f9ad2c21f354ecb4a2a27cc7a8cbe132524217b2f16f27d7b210c58eb6e17b6f23b3da6cfdb24d55152ca6c845e91605eb670e6b4f8a163cbe1319)))
(k 8 15 0x17a5191a54d3f131a9a7f4f64c24595099f94915b3317a2f55b09adc142a433a8f8ac85aa26a9f15590b55b20a241af4a89724192117b3f64c24b992126a90e5ca4a6b87358bd27d8e12a27d0e7b175c3dcc17a64e5cd2584bd0f624a7f0e05146af49f5b9ac6394d3555221d7a839fb6412b159aa42c3882c8413254c14d51e9b2bd0a8c14635e8eef61b2829444a8424a2bd35d246ca0a12a82c5613350c1b9905bdc853e22ad509ee56e627b592c395a4c142dcd611a51a3b4512b633186b4fb667f372426a9052c30910593cbcd55e8d94c4939614bc84a857b491b282821a342853260c16133503eb656e0fa4329ac117b0982c853e0f2bd0431ed3f0512a2f284c860ad563d6d8b19)))
(br 85
(br 110
(br 155
(br 159
(k 8 13 0x2dd191cc1b3798cdcc18c2316db216b2939d0c6688d22c5e3644625365347972a252653afa1dec9e836a2db2634bcc76e6544b2a72564a48d1acd963ad9a1eac09cd267b271394ccd968a363a5442b32936e3413e852d8b750d16d916f33828d92a2252545bb361b8b09ec9ec6bd821b192a91b7b4985eaf6932f8bdc145ea54c65d43652a62d2657cb75cca76320a5448ad7ca611ab11830507568b35277b338d11830517a4f8d149ac42157a952d82a9458288c8adcc3260a588b9d0c8aa7a6dc689cd0d6bab08aa337558843693192dd9a09cd0ec249eab154a412d3f5182dece7bb0648c9475b319868304a6a1102d94f81267382b057a6b)
(k 8 11 0x1cd3525226b7515d8ccbe2b932bf33066c661a4157a3442c57a86dd45e8676892986c1776364258d130c565e2f48c91d546121a2d923abd8acbc266d98681cc6149b05a2126c15ec14c77b23a4766a32529868d947505162286d98eb4672292d1436128b2d6426ea15a7f3588a955091b2851628b306922a2b1c655d122338b650ce6204a19cf0697d25a222b934cc3459b2715b6c866b664e2d6cd4be2a230a8a3305938cd4be2a99eae1a2f61abacb66ff051596cc742646a9e850d9b498e92f2327db1c566a9f))
(br 161
(br 99
(k 7 11 0x2faa8c6493a7eaaa3b151929a8565519fb663a09ac75b2a5cfe333d1272a8d94251a4549cdd45d7429cd441cf76a58498e7bbcb8dc6ace63257147446ddcce4fcfc22c7323b4632951924d67a1595467ed98e8a1848d9192324d929d84849b34f0996cb461a2524e62b492e33b08aa449564852e7f6f8eb6632cd)
(br 147
(k 8 10 0x8ca0b8f3188aa0b8d5fd3ed91151069cc671e4f6febd06098c4e5829f306a5a2e320bdd6e8a8a8630d9a8a7c2b52a8bb2c65a34916bac8bd272d98285e959545a2d98e8acc5460a142a31db58aeac2cd5453ed910a64a72173a8dae3abd8ccfc66905b28d92d6524a41a6ca4fe5e1a468c54b0b67122d7153653f8d648d92ca94d2d7b17b4389f25696828a4ac2d997a245e8831329f6cb46aa5242973fb5865ea29f112545a33fb2b663b0d)
(br 187
(k 7 11 0x28a5453f191b25c4b2c76124662b7b0d9318bd366323661228b191458ca7c18c5c91a9f849058adee92d127227e9646515bdcd4969514a410a4ac25b29fa58aad2c474c6d92ab15bdc34a89165944157a68d46f6654a8a2b552921a28dac88da8c761a3654922c2f72a7308ace6c2524a4a3ad9a8dec6365219dafcd48ed45b34b8c842b646ca2c4591d2a31939dac6d5b24e63a366d98cd2e7b3f)
(k 8 12 0x414b2a3abd98c596fe4d4d1b795f2f77f10922b5d6897b9adbd0e8b0d9d588ccf436757653486cd55394682f5a33d316d588521cb65ac86e2d16d98ecfc9a98b8683667b194248a9153665d70339d5cd6de43551454366129adbc27d1d6c8acb448ccd6737fbd85bda3c336e1b2634f96fe196c3663a364474696c90d1a1818ea1ad9c1a2c5263a34672159afc553d2beb9a471a4e45ec656a1a22dd7b1d0da6316e8b2e28e9614f6e633487af90db3ab232414b0ab3195e96555411263b2c761a23b71564498a4a3b0d31d94476a2b29052de0c6c8e72f1788d18ca897a18db3194fdee7f97))))
(br 173
(k 8 13 0x849fe4a5dc98ae5278caf4848b7929794c447846558cb4423293488b70fe2364c342361217a162bda4c9d798c8b1c9e1a424262d19c8bd93c64bb95593c36960398daad58935526cabd1625b9094651ad114164c350e8b20a97a1a17b0d469494363227a4be1b332c68ca1b159a90d29286a348acd70e5fd39292345b2b1aff0d0d9b1a7b1520a416922e61a435159a9fc435723457a8d05c91b7b436924c50d6c858a6a6d1254e6f686d2468a62835ec66ee26b0529282cc420d7aa4c64336924bc9ae1c5e843cbeaec634468e5eaa1aba5ccc305423459ad9bfc364e9f050b661a0aaa14667a0aaa14245864e46c344c464aeb0dc09a3194a832446b65433d425192922aaba232c96cc359a4cd550a792c6ccf53e2aa1f6ef4997a6a7f048cf6728d109b89319cc64cb90d21b592327dbbc9e0ac7)
(k 8 12 0x15116eb5cfc4d6a211e19eeb519fc749f9511b363a48a0b66ea0d9bccd65f151264cd7a3251527f0950820aa168cfc23542c7ce8b74d6764244258e31cff511a2b7c5c9414b45ade13310419842f66866ae6a2042d45b2bd11d8292ac74696322a99e8c6053f6c95120b33455a28326625333bf82eb029fb66eb4b9a8cd24cbd18b43833506d9a5a2c292a091469648c11b2d18ecfd6f0d0c78295d4c50d6c84be1ac90fb6f37697ad7638a93d65ccba520c623eee2a19ac7162bd3ee74245b22c2366ebbb4a847588dbadd9743de42d715a491d6cc367f19))))
(br 104
(br 134
(br 108
(k 8 13 0x46445adc8643d1d11e8c4ce6a2c7619f9ac9a93121f35e38b7a6899cd48bbfa0ca891d4d65e0a28326a9fbfd2c41ab257d1a8c8833125463b3f5bdacda95f4691516b5e63b3f5be2c564f2828ac84586e9f41eaefe24e1163f41e342331d9fe8ed65ec567569f066e14b36bdd8994765f37121af8232a8675b887adc43d1b5f11a83458ad0992a8c4a5e9938b341e6aa4161e8d6388ac9d3514da8e144ce6a19e4e990cda283884346e17660430fe1c546f3ab93a0d3f5b0835e85aacb0f13231c41cfeeeb2ab4d20414db654890f550c75467b0f469052aa19c6387a665e52c6691221e4c3c9820c67966a653e2b327181b5830daeb33f1990b641482dee8b3fac8aca345e99a55196136504cd54cbaef05517225dc336aa2f60a10f3f5a96d45e3d463b43)
(k 8 12 0x505591a45bca450d9a31ce2a51559f882a458e8d19a1c8c18c831b049ba873f34ab4175926681752f93954b75281b4bac7468832dc90845a0e5e551168702ec65929d28629441983272ab340da5d63a36caa12ee14bd1af6634fc454cdc290fa19a49ea36ca29a38ad4bb8cdb2c844e99a9096b29242b28ad4f91997c55061514873b4f151a2d0e3a5fda327c90925a8eac16982c96a38b4dc49c5dea3854fd6e66bd))
(br 140
(br 108
(k 8 13 0x1354549f9634845e5073fd599c1b51d119795fd4b03f9fdad076f23a1d8cd63835eae7e9316a9aa0a4765e3354298cdc20d3e455052c82ee93e169207d069f082a2cc7684da19b7baf828a7d0659aa9050b8aab3958b354209f9eaf6635b15a6685953f4b2f6a59963a534c18293d5562a60cb8cf4a895166dec60d2e7218cc70e6a5a0c3349fbfc7418f3d414da244bdde63b711658e9150f236b34b63368b49938438a4ddcd6430865dc468b25e10546c74932d8b8a3b735ac5ae3b2f20a9b89ace51ddbe0c87ab16920b55258cd338415718ed44bb8bbd24a8c760b55298568872a2b7a363a4b19a60a7c477b033b81b7cd63a474c7a7cc7a0e4e083b8af408683e3cd4306ab05306557671dbbd2e7f43)
(k 7 11 0x31e4acd09356b3c5e8bd2921b549d6ac59a2f45ea0e5f152bab791515597d464233d158485e9279d17a336e2a15567e4ec8f4c464a866e10956a4c50846552623348d50b1c29a6d0db8d64897c5498c26e252d6f25f27aaa2c4957f2a91a9fad9512e65ed74c6aab1524a163558ac24669712a31d5ed2616c4193d8ead45571e6d5e94533d292ab15a4cfe8705))
(k 8 14 0x5fc2b5634b4bc5e93d2c260a42bd10f27d7b352a84ee9f350bd93a134331831dec97a2d6f05165948bd14227cbda1e8d5ea7729668b8a0e5e334334d22b526710a124d9a2868b5ea3562149a8e2c5ea935b151cbd0c4d58218e04faf4e37119b49c5d3c6388d4fd6ea33314f50e521426724dbb0c9508bd24c8d23ab7c5d3c2857748864a3abd5ad0ea33f10f2871d46850846d47174f56d9e21ebd2bac58db3b94c260b25)))
(br 134
(br 92
(k 8 12 0xbd10227c38a050e21c9f10e4f86d2ec755a24414d235529f1d2aa5463a8124246502a198c8784747e534895a2873f26b150adaca868543a2c5362a2a2795a89f8adac95950e978111da7d466a9f4685b89f419e43589791a0e2514f9e4ab3524315286242a8d5450ea31d9f841a867945a157ad90d9568216c68edae325e8ad1a44867b1d27a8acbd162b408c8a9b283d5c653e364a4c64bd0d95e992428bd193493663256a2c5692158d278ca7eb60855eb644294c1b6924fc8b429b2ad1292ab15a49b21b2715ec668658d1d2ca365218eaf49097a6310623abd2bec9c585ea1696212a5b251d6dcb618cb48ad908429a5b283d5a2c17863a19330ad6c8d9c3d2c6ceae6a0aaa12f4d98ca7e9ecd)
(br 108
(k 8 12 0x83669fc8e91a8b266969619f84fdfcaacbe973523a4fdab33927190cf90834e4cce21c339e57a25e18910c863b3d23516b727e4583390620c6b21cfc9f92141a5e8bb5866e16f624379121bc94490e1498a4359d58634fc9f9178b0d69092a22d9b7b49cdc5e8bd624d29787924293a965f24f0f25e2b32934b358e2332132464cbc5ea351619c4599b352f261e1e66c9d3f5b14f4fd8e116218c74bbb87322c23a9121d173f060cfeef4baf8730c0c75173f25e468954ca3b7b2ee3064f4ba292d2453126e31a7f2f0d2d5b7610cb56ee7aa59311b499979e4b0a62458711b4992fa544c8c94a4d22e2c938822a5e9948b372743)
(k 6 11 0x10f4844f6872d1213c9821072f4a612bd26a4268622a45490a3d458ca6418c628a8e223cc2c9033a3e524fb06920690ff650da8b096d854934a7e52c14282873f424da96a6494831ca6ca45b0526cd)))
(k 7 11 0x1ae2aa14f88ec944e6f7155eb34106a16690211a06d50939a19566a4e5558ab3498ad53e13e4589f35d6c90a3a4266b3114b5463a8a91d55445a1515ae82b4f3099a8086858ee64aa9554d6ef4b08ee64bbd2ce22326a9c94baa935162a8a163a479fd0d7ad9))))
(br 110
(br 161
(br 69
(k 8 12 0x5bb2ed98c864b645c5b31d4243251a5e63a58c667e224ad1b31d424318c9678b5cfd77a8a5319a4aa4648ad549b227ab92629eb2427f3dbba6ed98e8ad15a162ad82cdcc5a7e2c5b33d8a88d474475059bc55298489fc74c94c48ea046c95a0da3a9443a95a799cac632bd24e0a62ba04938c84f593154248aa54649393ec651a36464c5498c241782717a2fbda771931b1c2328757cbd648bd046a849896cafb2a82c9948bd0b7db8892f7199b85b95c457575327e8dcbb25b221ea9364bd88ab67565ac7e57b259f0d)
(k 8 13 0xbd0c9cbc34a8856c14a8c648cc548cd757a4661b7b2e2568d99e89eb663a16e58992d98c8652b5150145b3519ec7404cedc7f1d9391d40963195e88ec661b3f26a42454632bd4d6f65449cc74324d8a3b4954858aa2d95ec667e5244a6c30d17a193298688ca134921294c34777b1498c88ec657a23b514a61b3f939311b2a7a4f0d19241c658f4b1524dd7a23284ded351274698f6aaf4c618d192bb0910fa7919b796d8f3b))
(br 155
(k 8 14 0x31ababd1922bc346ca664141b305466728ad257a0c98ac646483ad8cc65b9de1b7b0d99c8a1648b8b663a8c8c911a4e56315163192e31d5e8774661b3f23a4e6a654e1a11d0eec9a4aa48e8a12bd930dbd9ec4648aa324f50546553494348e8245b319868ad5c482d857b3f26a8688ecfd0911d4fdb3652135121a1dcad5ec56ea3649a9639fc6423abd9fc24364ee326330dc18d92f50d0931d90d2bd7c0d93b9f56e0cfb2a2b49b582dc362dc765719e5b89e7f9b82decd6324d91831633d9c8a8af78707764cfe0a84d24162ad3262a848b14c63abd212488d98e93f49c1d8b8d54a7d26eb1564c37168b1298aa124652711ac9212a9a4a6a20a59482ab692bd1758acd6f73b)
(br 157
(k 6 9 0x1152e24270f2527f191aa4c58712992c25538b03bd253f162afaa38b5e94c648466a3b73b909193199f86498d8e43d3513152592c73d884aeabd1538f4fc32509549318cb1c7773)
(k 8 12 0x262c72ea4a61e25ea0b2457c5b8954bcef9764cb494c3f162a2b754c326bec741c342f62a9893f8c813facaeab95bedcaf8d9a8e9e1a27aae90d5653d96af49ea344fd7a9ea1a2134917b0d3fd44546622e42e61e649446486c94d728186adc24a4959349a89294f67e4f52d2a33f8e93f1fd3184864a544157532e1e1aa9c5a2c1b33f8c92917b5161c2ddb33f20a6cb1e1a252426a2c3c353f0c6c73365b96c868b0b0f0d9f91d4351963f4ca615111d41553a7a491d63cc44a6c2af894e0c6ca537d1aa3663b75a8b0f0dc590d0bd98a1a4370ec7a2c11b615e864b641faf51621a3f1dc8696d6f3f21a8c8611544b232c795c77afb1d074b))))
(br 134
(br 161
(k 8 11 0xd90cd56cb496c3c5c9b32711564896b250fb78b92f64e364c91925710f62adf6e7704e96592232cbd941ddb2790ee9d93dec3657a0b742b663a4dd933f18a4242f4948a2c9c798c252aad85933f0d59e841af5b21b2c95fc3b86510e77b08b2ca5319ee3d8a5b0bd9f856b64145b2d5c79ae4f4b18e106d95e8bd2bc21cee49d5f292831503190f6138a62d9648cd0836caf4878d99b942d52823567a0d231b1cba85bd365e2f6f7098ab25728b)
(br 155
(k 7 10 0x3246495ca095a3c8a2b648c8ee3655bb92c8ad1aa7742dec2a4bd1216cb171a334b18b78eb650b3f1aa10b496291d06ba4a12c9bd9ec4982151ad95e857e3449e2a5e9b309648cd028a0db2bd1635545556f3f10b6b41b54a491584b25728b)
(k 8 12 0xc919a11ad95e82ca1d935f034b657a2a4aaadca16a90911584add92b90856a8d5c58d52dd06324354c7af8775ba0d8a07764aa464ae45e9922dc5ba14c75ca0d1611564a1e771933f25a1b2b71ab633b9160bd8cb243663ab79fe9c4b5922c2c91b236642324d587edcee0b72bb548517a58592ad45e5cd76b2d64bc2b92dc7ad75f418d51ab7f4a44fe3ad91aabfa522bec91190a35f45af5b2ad17a4b464ac2b1af4d63558e0b28b7cd9ad93619fb170e4644ce3b5f27a23212cd2bd6cb544f63a6a8d98cb245e91d04192e858eaf5b21d4b564857c7541cf42a4f631e3c6cad73f6aae48e8d620c0debec93d86494c485aa649acc63558e20d1d1922dd067b08eaded6506c26b9fb174f4b)))
(k 8 14 0xa90c98297f2e62cb3fc398f4f26b3784cec569374581fcb745a0d7a17ad5064d0d7a334c79dc561214345b3431d5ab113128552d5031a2d5a52c18cd6ad4b88ed0c4fcbbd0c868b27eaaa620408feef3f31e874b41af5b2484484d73b0bd418c3dce765acb5a0cf630f3b04756f49b5987193b79dc141ed525b97ad935cfc17ad941a76c72424145b15ab19ae761530517a2f5b26b9f8a9084cd415baddb965bfc8476324f77326a064d46429fc15523646c9933b5e9aef73717b5e858af45eb667e2f46ccd48483b5ec9c142a496d7a1b25b05ec76a349bbcfcc7a5854cdc3b98f2722b359dd0d8b19)))))
(br 153
(br 128
(br 155
(br 79
(k 8 12 0xc55ac6b10d21b9f5ec216e3bb82894ad6d69b15129b53d78226e305dd8790764712a4685d2556a2f4d98c508b8d4e0a31451304d629452a3410d429e583054d8cc416222dc4161b51608b894455559c189ba9c14ab6c842c15b911b49445a2530b73d911318a6b12a898e9611131d2efe0c6d9526f620a69105a4853a586bc59ec829216c88d1ff162a32d23ad92925a61b11a598eee4348eb649f90da5cb45664349c18b5121257121e460a65b3bb1926b17b0d69b1437128852a6e52330629a65a12ac549e2212a26cfa2dd12c92d4969939fa35b263b588c8291122a454c182b15a211d3573ac5cf4aec167e16e2976b6cc764373)
(k 8 12 0x34452f036b2a42bd924b0d13faac31622222c5688aca96d9908d143490949689a49094b5de1a68b644607b296fb053263450dbeb255e22ad14843048d6a886c1460c8592af062957056885360a2ef7da5c761a554b5a971d90b66f663090c553628582549152d5a209bbeb64415830d5284d9824ac3488b45ab530d53482e6635fb98a893d64e24d520b5925b5310b1d4a86313653cf6c52045ee9abbb0626ed62ef5d0b74ddacb618d5e9586820d1aab222b720a1b288c156e0e7112bd93bb11118ad95b9112bd92558cda21052fb64c1145d484b5098215e593db25533f))
(br 100
(k 8 13 0x344434b2225373d0c10c64f9ed3f2c93b4fd37211a26261a484d243d4b1754b69a2a58389183514f94d4b54566c12b895baae7fa710d9690d21f49312a6cb4879523770d2990fc589fa5b2141ee445542485b29699b88e8cb218a47497c35212dcb4baa5f112224be1a90b66c24550f2424fd532a49f2dcb44ff123450fc5b37110bea1c5ba993e20e7ed94de5c94833b986366d0613ab75586cc86be2426321a1ed52832ac0b70d97e6e5a0a8c471e6323a25b2f90888db61a9fa5ddcbca628691522b1115f8acb4d20969b2a5b22a542c7)
(k 8 11 0x1511833547413f6ac842dc9bbac75b24443654ba711d2adb229431a529f88dde96b514a8a8a5435159a886a345b89aaae7e21cab4fad62213e63a944fad63a27c545350f26c94d2aa513eab6085ce7e9521a27ed94a82e73f31ca69550a945c902102530a695508296437352d1a9f62cb4608c14f9a254cc5b269f9e8c59593c99b1aa234aa7f2e18a69296564c4ca7165241376fc9cd6763442b3159d955284f735b9a7f4e3541e5894f9aa230a6a6ba74f9116adcd8f0f)))
(br 134
(br 155
(k 8 12 0x2b68d06b3192d3653ed511a649b22b73f0d9289429f2222851162d3e2567e2f9e84fdac416221e5b2634db148e9112864209f88aa4f211b294746ce045097a27d0b65306bb97756d3e9fc460ad105a9218aa353e2343aad5aa146a78a9c553f9e89f4db64549b24467a1224c95311182d94dc158a5453f48454a4217b5327e96792522a4d9c089f23446b64bd2a62de7e25233114794fa16ca16dbbd2c39d6c60d4ca295bc6cfe23056896c5e94a2587b0cc9520a2a464a3cae3ba98326b72141482905cb9ec648e648505bd8d1bb88d2a72e579f8305aa52c145158a4554568b24c6af)
(br 173
(k 8 13 0x606529e8a94857a0067774fa7e5bcda6e22c509b82857b2488c150632505222639ec2ff274f8ce9687b549487b27a4d944875a893c3daa0454d6534fa35561362dc7b41c144fb363d860a7c60e6c674b32e544c193c3d8a31cb52ea60c3d5ad9093d4e0a0d663e0b7113f9b09fbb9ee9613f2f49e1e2e46706b9789182e6c23c7b2e8b935e155649c2d4a24171eab12782c3ce6325411829387b094a16eec14f82d33188e5e7f0524e3f9975dc5e91a5b4f92f28ba79faac2a665d3ebd2a260b664f0f093af44bd7aab6081e6ef271ec416ee93b053f4b1985443fcfaef2707b2ad72a2cfc2ad426cb1d06d1)
(k 7 10 0x3246bcfe4465f2d0b95a831adb1164d2c9697b0f043a6c535a84465a14d3e8d558b56a8b52965baac11c3d5a20c41cb416e55306ee63d2c638c994cc188d3f0f62b6439921112875ea220bebd089c08ab6ca1cc9aaa1e18c446ef310bd55b0696d1)))
(br 104
(br 146
(k 8 12 0x2d45267a24642c91125b6b69089fd6ebe2b29d5d4c105597b71cbaa75b8789d2b2954f5212ea9895f530559ea433f9bc44558a8ddcaf318a8d3489046566e6c14f8217174d0bda8cc4bac46a65455f12c88d4c2a4f6608cc9096d5cd81a8e0e7e5742aede2a755acc843685a86d54d748d3ddd43d8bba7a7bb987b13e5dea689a4d444ec4867691d385b2acb99560ba46aa4f63301a622b53d8a117b3144a0f2e6042a4f6339bcfc5e9562b2bda989bdb4ad2f67e16ebd4fb06b705)
(k 8 11 0x2f416a64b56b73d23a6ac8413e63c3e9e13608ee29f4fe6e0799bc76b209d6496a17a4fd255362d14bb8c7dd6ba9bc7696079276e30f0c718f75afabb4b15fa993f15fa9d041e49db8c3f2f5b9ec44314e6a593f3542f6be2a29fd4d07210bdb88afb06a616ebd9fc472e2a77f3057518da985eb5419aa6ff212ea5cd4b2f6e2306a711bb97513ec114d5098e5353f21106544b753938ab0afbd98c26d5bbb8adc444666ee69f0a160aa226d5f532a6136af4fccf915b9a7f362bc88cfed649d5315e10a65b9dfef6330558cc5cd7aa498ef6445494f9511215ecc6afa9d2e6f05))
(k 6 11 0x5b4fb2412d4fae51a27aa924243a7d931115a1924faa4648b63053f8895f214d89f034cd5274fcec1a4c94f98e7b1894fc3da7e233d182ad276484a91533f1829f88a6eb705))))
(br 128
(br 179
(br 81
(k 5 9 0xd28d4ab144a8e55ab544fdaa0c52ddcc2e8b66302e9eee65f1a52a12db9b1552c9)
(br 169
(k 7 11 0x1a24d62a57c96b3e67cf6c5102b79089a92593c544152db796e9aa4f214f8326132512d9aa4f150c94265a4b66a10518ac9a6e2696455093064f2131dccb4882b464a414292a56c98a952d2e509f82992d18a89aa4f0506df12c5b7cb43264e6349eb273f5f33e93cdc27b7f988c5a6d2e4253)
(k 8 15 0x11508ccf56961e2ad13946aad2354d123864c24c13f86adbcb49ed8a0c4c1519a6b44969cab4a056f211b2559aa5a46caacb4dec6cc9c309199e861bd8575b2c193a56421825a6f721183271698ca6a21369bd8c95ae4f156898c28466315926a890e54b0a43274a84846b9518a90a33690476a8ab56836c16bb27688ab72cfc18b699f8e513f062b365b9f8b443c693f42c9c9ecd62a22a953954929ac512d6c9f44de4e20a5b629b6424d43662a7d10a9d0a696e7e6d8ca7c2acf66a8a1728559931513a5cc9522a69c4a826ac65a236408d8aaadb3893541259fb2632a904cb641b59225556698ab44c763)))
(br 155
(br 169
(k 8 13 0x98a6a952a4f6254e51a2c90c568adc4570e3e87b5086499662104d10f74be2a909958a9f398a5b0fa312d49f0fc30f762a63b70c14f9aa315053c83eb54c546898c8592691aa3e8b598825bad32c14b511582a358a5b115c39214558a2a662127e1862a6335d1e1c2430f62a63b721b64c77301746d2c8fa0bb0562a7ce62a4d109f629aa11da25b0d513e79828c546921649a40f29f0239b44690d3e4154a959a9a21924309d150c9bfcc642d931a6c1ed1a115aab456e105aab44326626914a4c64268b64c62349085720b216ca945551ad50d228642c945921242263214ddec487162369351182b4a2b271b76c98212ad936915a4cd53e53)
(k 7 12 0xc50d155992331691932d878d110f0f65052d964297dec394465839d50852a2ad93448293a7289d2c92d50b06f2414d932662244991a48aad4c925aa162a7c6886b5ec94a32294c188a2ba331d8c395aa354c9349216c8485aa649a490b6746a3))
(k 6 10 0x242629a42ddec7bcfc87819c8490e4c536430fd381b26ac3e7b354ff0e9f05b8782d49b2d98d0e455254d48aa5b3d0b72fc38a12d5ef530b543daa648629ab4b0c3a558a18aa96496e7ea3)))
(br 104
(br 57
(br 185
(k 8 11 0x21e394d564c2427f0a27d51ac8f714dbdd1ece27cf717f2f53f5918a7ba8ed5adc14354c716a4ea7e1e3dd059fc445a93510d3e26c3493ec56489b1896489fcdb1482905cdcd4a218aad2d4629054f536c96ac5427a90b25aa13e27e6ea12b2b527a90b26222ac3562a2dc4a93ac53db26122d2356b660cfca38bad64c11ab3fadc8419359356ce61c6acfcc7adc260b2517a13b412f90559482d04da4c463d6ca092136896de48421c5e9e4c64553f3d27a27d3d4295a18288a7d7b052882b77f51e43051053dc26b231c5ecfca3a2b6713ac910e4fd6782ad5ab19)
(k 7 10 0x5562259c27e13599bd6c4552a3544a94c559aece2b29506d4384faf4d613ebd50aaeb71915b82a6e2be2dd3520a9ed7f0e9bd6e2226c9b9054d8b53247b96982e6eb65120a59c16ebf5b64b562a0b727d6a1ab1564a6c4164e2d4c913584a4f05c39055bc16d9249c7b82b56be59c908bd32613599bd6e4b53))
(k 7 12 0xc918d26e6f0513f829ee9bc444bd5d9b9052f45aadc5a539c4b24a220ab51053df0e67c9ee1ece5b55d9bb25ab150ba27a5d6493d4fd2724216ad58acde220c53d8d58ab26120d5b499f57c3d89f9aabf874de121ab379089095d63612d593d6e0b2508adce12304326e6559ab158c88aacf7322b199b890cf435593150e549511167af967c28f74f5ab156491511590aa33782cc6a663))
(k 8 14 0x27e4fe422429f8ab2488b94146a90209ef4251aa6263535493f212a653e7e0bf4f4f62a18d3d12a5352af5930913e51d0913e3cb045354790b26ce1932131c2f61226d933fad94625b314f490a7b3727e27cbd31e124dc9b2b64213d4f9099fe1c584cfdcd3f2729d6ea7050d50d554b66ce03edcd6a27f3154b55462544f9ac2e4a6e1c5e9a5b373091505b2470814d62b372b627e6e2f4d517a2f4c61433516f214f98ed926a2df7f2f6422643d91d8e13e9d2b45864ebd9f893a429f9b84c6d3152d3212d33f18e5567f27b3c16e673090b25aa132d56382357ad907b6c8c3aa592d59f84c482c86e6bd1520b29e66b31031138159e4be6b5ee8e6e4fc64b5427ec95498e12f3ccc57ad9b3a8d8b19))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 113) (hq (114, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 107) (hq (108, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 83) (hq (84, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4.result
