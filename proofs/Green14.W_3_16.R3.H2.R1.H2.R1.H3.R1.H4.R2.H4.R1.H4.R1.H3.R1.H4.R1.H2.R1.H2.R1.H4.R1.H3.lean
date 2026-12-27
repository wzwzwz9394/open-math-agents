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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3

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
theorem closed0 : ClosedState 112 238 (0x20000080008000200000000000000000000000, 0x22b402a2222020000000000000000000000) :=
  (br 104
(br 145
(br 132
(br 151
(k 8 11 0x87842a8a17f1ebda889f08d8e846c7692d91aa24a231565f5ed456e7b9ac3663a0632faf69218cde2c4ab3d8728b142d2463ea2316b6bd43b5c648ea5250e2848d474c55e86b95e62af4354aba49b22346b9b31d10ec55ee5c8617a8d06b6a95e23aab18a44a357b5111a3148d8e8792357ad931a9c354bd08721e5d4e6386314221d4e511ed6e65cc705ed4f3f37ad864a92c50e1a4b5461c43e5d4e4dcb72f862c9406eb735d1512bda89ee83)
(br 123
(k 0 0 0x0)
(br 144
(k 7 12 0x14fa497b28b6fcb9ac8e9aa29f3f165b7989a7d1549db8b7d172e83106c72b694cdc469922bc64856a0cc74dca746d15aa2960cfb2b268b6f0c728ab741853af58b4f1895b883c8965b68c516f6f5ed4f3f868af0c9a8af63b612b6050edcd634b6f41add37628d5514a2e5ca5865d7b65a2adc94cde1b7f)
(k 8 14 0x15b4dc35c5c8b95f6bce49485b0b68d5ec94b296f92c7447935ad91d26b3917b25a8b549a91d4946aadcbf887a7dab1735833c951d1255ea1daf831354188345cc72d222e7b4898ec5b291d4e453e6a9bc96a24348693b6a88d5ec94bd8a74888363cd6b647486cd5b2087a149499ea192ab492a8a23e2e24aab6baf423cb635e1e63b55621c4488836388d5848bdfe8a573644e64a5fd8d18f399a88bdfc5271a142c5cee5e8b5b28a9c8a11228799da2af64b514a827d1a64b14add242bac962cec8babc9c8a7458ad4945ee4abfcd6b62cb3f2deceacb4586af50f59106a48d754c87ac6be22e6ba8abd6a826af4234b29ae8ad50b2ca6a21aaa92dd175788b8d52f5ae6b15e5157a8762c345bef6a2c76c24a4c49aaa71492929116f53b666a2b77d36549a2e1eff4b))))
(k 8 13 0x5ec844bc952c57b3529631453d565f1d38456d424e676e5094a9c20d1aa95b862a9d3e2d252ea2a96a82a35b9e9cc46a8a4f6a28350819365a2cbd2907992d457a15194aff4b1321e6ff3d26a52e632f6c965165b5d44c8a9ad917a87151b2a82594bcca42d4596f66bb6d469b4b2d2a886ce24626cb290d98e9ab51b598918e5b8b7545079106cdaf12a8a9ec33d27a2e4cba9d196ccbe7e15220ca75b93e8d0cfacb5417c5668b3715141adee632420d2216e8339a36caa10b2a5fb527a9483cb16caad1379edce7e12935adc4cc65825cc216622e6855bdac5a53294d86a2bd073388be2ad37116a88992f9512a345464fab74185e97c4c8c15457a73538996bb6467d7f9babe430d))
(br 153
(br 134
(br 144
(k 7 11 0xb6dbc6789fdad53ad8911f5833711a1834b5e8bdaa8ada9b4b5d48e88d2f4ce3ed54ea92aac6c8a294a6e23ad944428a6f753c89494d46b6444af6a21ab4d4754115b88cde7eb51aa5aaea5e9372ae7e0f75b2ad5ec90a6a258a535514fecafb)
(br 158
(k 8 11 0xaf44464e2214257d06d2a917a224a950d44aa9ab3926e87b6433c5a93a895e841aac5bb255e09faa56f5d4e6228717fa08a2aaccbb4e445458b9eeb652d27151a09937fa695b17fadecc49ee6a58ab43d17ade3d6b988fb9f9ac2be822835133f5316aab111327027bad8b51b260537b99ec544d66ca269a23b514467e24e9ba3c4df06a9a6c26f714d98c49c93cdd1e272752353653075216a26c8d59c89d2856a836789390b65192c50ea2eab7649755ead66279)
(k 8 12 0x1394443dabd5114123506165a7e9d173dd6c31455a853a578ab09397d3a63448d3dfc545112229d55d1cf74d1925068a476ea325ab311420cf352dc8894e33d1c4f9115363ab2c9d56c11527d855b057a24eb50b5989542e67ba68b598a74beb06221f74d2a6324b5a3cc4c1318ab1562aad4ad87555a7444af45ce9a2ad123dabd068727226a50702b69eeb6504d905ca36ea5d56b112bc5b9563544387f530a98eaad066643857b5131a246c8af273991ab51448c70aba8d1d37b99ee9a2f4a0c3caa80cd1e8d2a66aab608a6af51133240993a534ac50b58edd66279)))
(k 8 13 0x70a7e564e1d2898d7cb7ba8c0a62c907b2dd6ad92daa6a7f216281f4aba5b0460b1403edd6968f3ed9eb59a8b6da467aa4306b248490d64c96281af8134972a917d536d2bad656b372ea33d694e842d65830f9292513560d2c1ae96aea7424a954ea42c90a929727478c51f5414dc478f24ed2e9a095c8d045ad3658cde7e13d2bf59dad054b98ad63a28221ed29d2b660a340f73dad99e5e525609e4263399ebec4e462a6e7bad9219f854a733d98b246785bcfcbacc63a484d792845d1e7b33c23b75576bf3f15fae814e75ced7eeb319ead5ab11))
(br 65
(br 169
(br 103
(k 7 13 0x1355e9f60fa4e89a9e542bd13ad5878048ade4a5d50811d6e9157af59309151878a8a2e5bc3c3f9174de723244e75eadcde4e0fe470c1a866e9395c4dade1f593c84ec3caf438d9132bd0ac91e4e2f56e2dd36a1142af90828b2764a85ef0d)
(k 8 13 0x6ac251105b6a2bd87a2325042d44b3a8f6f9083aaf4630bd356a26cadc649ecf22bcbd439ef0d0d5848d52844864a303219eb16221bc908bd1d4f2b7046b2490c3d7a8786821d6b1109ba2f1187b5415e7521e1248622132a12be1ac93dd6c1650de815cd92af0795ba84d98694b2b7212373d88846e7b110ce8b86327290adcf27b8bd43c351221a1a4348fa9521e226aad418a54abe1a46e22c93dd341030d139c38addce3711222d524e8d927a584e97e1abd5a9217d85967a595aa728b2cf57b091ca2d493a757a174872dc7292f629aa6d169629ed5f0d272a58c3ce44e5aac79ec459331))
(br 193
(br 103
(k 8 15 0x2857a88c94e51474950d5e9c21f69a21aa13666a46472835ab435a857b090f74d89ac24f7b9843d3a875e9351ad216cc37128d13d0b94e9162221e9ac257a2744ea842751e508d311929ca024f354dc67592f8f73ea84439279e9ee9d1215093d3dd3a4513a429b21ee9b1f5428d86d94889f608d27612bd029679b6cd53b1187810e9d84af452e73118cb5493a223644ae448d9b89bb645654b93c456a17b0924f116482d6226cd342d6221adb33f426331d)
(br 68
(k 8 14 0xe5474b294749c62c863b110ac9ab6d9c8d52b26ab24ac952aba58794e4f79b9217dc34888c50c92ad3a4244267bb74857b0d18a69b286745c2f4b986a238906b26cb911155a1e1b654689ec2470c349b8c57d8b518afbe399c50864db61a15e5ec36ce3844257ab72fdbc559c2a997887c245ec34a3c45ab691558e854d961a16d979ab0d2220b788a351dac9116ad556a21a3c96ab7046c36ca152478eaae6e25e5796f28b595ec344858957ede4e5ab1164cfc11abd10ed5888c90b790843d3a5aaf50e8d137339532f10ed586831443c356eb516510ebd8691735622c9019111595ea5e2cb272a41d64e21f135946c35575b)
(k 8 12 0x6a9b31912f50864cbd1d3555e16aab6cc346292192890b14236430db281e53ab51192d4d993a42ab16ac98ec441aac4c456e43447c7488a1ab712f8691112a5a91c49e22a98eaae96086d64aebd222b717a888b7b2a8416f0db282d48f278eaae6e092add7b0912f4e9275ec34438d521a9ee256e4764f116485a84456b291735ad1e1b2f0d9558d94457b1d17a10eb551e22d58c8e5142948af11ad9559652db2f2bd922bdab0d0acaf455c349497a5bca955c951a2d4ab326ca147adc348cc965e16a6cc645ab249096a9e847ad5b2ab8e810f698c8c3a1d6b5b16b476ac44db3f)))
(br 185
(br 61
(k 8 13 0x11d314242c9628b4aa454c85aa3546ad6c4eb3c4786f52e3a13d6ad748c95fb7919aadd73ab4cfc3c98e2556f1b152628691e4875bc856b1119e057c84ba2433f194b8da6cac962890c44c8acaaf057a76cb1943dab091b21ab191694396ec9578cf06ba2b25420f29d3645ba861e464595562836123311ca96551cb296a2356e6ad469b4b19232537c4aa33d1b32decf2f9f91915e87023632a92856e2ce5babd934d2646c8d95aaae430d)
(br 85
(k 7 11 0xd71d08eb649793f8ec857a11f2519f3519e11a54a3c7d9f85bcfe631d5ac44274890b76c93acf8e92725eb72cb312b6a5a257b090bd9889bcf59e2bc5a91a894c642159b4af4cf22221eb2ad99e8d4764e1478e8bd236cb2725f192ca2de5e4645ad2d378e84691c8ec9f8e6708db28b52bcbd8e8b7979f4444da6396a2226d46aa67f0d)
(br 49
(k 8 13 0xd3111116a843a757b0f222c91aa5ea3244592354bd222c944d34889aa4657a4459222365434b2851e1365cb9a3222a7c4b2451497c2521b2c64a22f41a57a6ac3c88b251243c86a22c921a4361e511aa5e89ec461e4459289d7911354bd24e6ac3c6c9aa4245aa54992757b1910a5ea22c92fcc42761a11d2726ca2a761212b115a8d903ca76b30d09d3c8bd1916a922af43c263213610ebd4ec345648d3555a1e43c90ebd4ec244d8d54ec461ecf)
(k 8 14 0x1110d543622b714e56e32bd0e525f0d50886da6225eb248e911649116a90f49d7a10e6a8b75ead46a97b1914d2f61a27ab51532188b267e5f222649aa4457a1ef21a6821d6e5ead416f5b88b246a849622b510f0dadc667e6d2ca8e911297193388ca342f6128891943e1b652226486b256331d3e884a230f223196ab3c11abd13f5a9274fc51e7f2164c744f67e90b56224bcacb242f512c5292a390f12133ecb19a2b548cc761227aa3a4ec943c49d93b2921a397fadc640d5a3c66424670e3264e5461e27b370b75eb2490a5f199f97c4fe2227e87274a1648d929aa15b9b42f4be338649746b3784eaf50e2f435a856e890d521eb2544acacb279eb3e1b6b))))
(br 87
(k 6 10 0x13d0b3d2c86ebd926313a4457aab08788893c35573f049d3b0d55a2443556cf02b29d6ada4d9888add1464da4d54fe1a435ca7b)
(br 199
(k 6 9 0xc52f479255b3190cf27aa8aac648f767957655093933c93cfd7a4642256555d2db30d06b46c4a61a6ace6d24e48ecfc9f9544a5699f8bd9ca04a68b7adc6d6a0aba5c644aad5b311)
(k 8 12 0x50957092ca10ebd359b30d2531112588854db4a0d452786909524394d22d4bea1364c3a6e849178dc44f75b0c91114aad4c623b110bb0d5591124f6b29622287d7854b24be6311186a3656d3d93aacda13d8dc445bb64f74d2222aaa0c9d4b2f8256b249cb79ecded60d95ec2492a3b1105aaf50e4458f0d5594921a5a46d35a8465d6a9b98f11364f73f03dd438127a7bd961a2746caac2ce6b5967a7ba861215d5ac9d391274ad648e9ab4b27f3d88b3c446725fe4e4744456f930466b6b6e4e966d9f8fb23b4b6790d4243661a88886a233949cdb4d222569114eb3cc6109b2a141936586a84d91aa9ba1213dafe5d379fc44f7ab))))))
(br 169
(br 41
(k 8 13 0x2431109b5b97367c34242cf08d2de4a9aaf61272853a34bd2bc33eb233d377386cdc4dd513dc678cf6c8a8c857a798687d2c45896e2be90a36a73dd6c5b853936b7224ce2dcfb4d2721b3738dcc622b515b304cf5e8a70c5ad98267af4538f33b6a8d52f45e8d9468bd50974679aa18990b04cf5e9e61a109929179e85396ed53dd6c9a84aa435b92b06230f05233d2a2c4a13f8b913e3dd6c8bd343eb3d1a0de3dd6c1b4764ad343dd491d83dc252b316290d10f21b59212578afc8622d50889656e57d8a513dd6c869ab4d16f3561217b4b86884a733d52e233153890cf457aaad533c6a94b4f4a20de9d18b1b44c4413a5d5085d33d5f0d4db244de1a27b21a69394352198890c359efb)
(k 8 14 0x315210af86857c36b243642871aab121af704957a6ac3e122122f6432509b136b13796e18a8f35d0f3d888192754d95e7919287a1e1a16a5097c43c43b261257cd531622284d53261a8f0c51cab75085bc456a1ab1109d62c244dd8b0d64a9cf75b12a4e67a7b95b29c7d10d64b56420fb21254f70d523d927da1d120b788ad4435aa314d553b24f74d21a4356e31484a1a9f21abd9bb0427b115a8a49bc7f109439eea487b4ab1484a7a7b9094f4f72d909b989ec26bea7090b56121332186a6d92485f731125888d9868d94445e83ccd5b30d6086cc359e09b3c88ea62a75ec34368fa438955946ca373da6852d5f9ece452e7b1b98c456a4344f6225761b4d222446962ab3d3dc84dcc4f6135f2390d4444a8953dc24b7312d214f3d3549ec450d9890d67a6d9233c5ec84678f25ec344f69a98c45f663))
(br 57
(br 185
(br 96
(k 6 8 0x90adc86a7c8693f410d6ab00e28d84d650e2844f89f479368d4a86ca34b2c94d51aa236825a48da6c364319)
(br 152
(k 8 14 0x17a691c272ac486a22d547419269b2a828e91d558e59d85256f1d3e886c9c8ec6c72c86b216e578c54794ec92b6b56a9b420487bf819dfd364450f6b84450e8f09fbf86adfd3627c4458a8747dac7642472c869205acfc6cabb0f9ec442f6ca6ac254e510a12685ac452a1aa954786c85acf67e16ad587c446ac254e7b1092224266ab15e9ca5061a212243658ca1449ed653af44aab29ec45aa3649fc463a5f)
(k 8 13 0x29221f653558b0924b11064cf43d89946cdeb23ed6d0793d91146cde8e2a359a0c3443e122c4874f62221c4db149b9aaa0a661a0d587c244864a4267b119d909435561ab111570d1ae4450d564d543a3c43c62c862221c4eb5612a73dd6c222a7233678d97b46cf7088c75927da828922217e1a7b90d345896a2431164886add41222b5222c9292fbb59119d90d05bc463b6f1f556444b2c351d27616b1155dbc889624463a7d1215a888a1c48622a7649f6d53684851158d1ce111d5891d0bd8eac4fa2338308f6b6ac9c8cade6a96f3556ea723a8684721a23b24fb6a8d5142473dcde10ac92d458a856e9b28244525589118eaacbe0a764b14908a764b54162b5ba8b59e8b7192c590c441f4d547c34f73f)))
(k 7 11 0x92c44314d57dc242a287ac86b9e9ef0d2764ee6e28246c355621aab029d8b3b84a23373dd6c8ea82445927d939254446369ccf4f736817ca786ce44f6231b3dd344e49ead464c26be2746bad45ea330924e56e330d559112bb592ba4fa3c434bd9ca22524a115f5ac44f7ab222af9b90d157092b24367a6d7dcfc5b888a54f79b9595582ad7a57909aca1c05eb651e9f9ba5632c1))
(k 7 11 0x7dc2511222544993157a2adb30d0bd3661a49d294f6224353921b3d21a44637293dcda0d92224f91d4eb516e7b94ec90b5888af0d65ab661aab3dd342f50e27cd717a873582f6975124ed93c90d1e4232a797893c7493c36966b55b0439592445f6cf))))))
(br 107
(br 114
(k 4 7 0x4842e65b0d0588d3312f56a2a5571d)
(br 112
(k 8 15 0x568a5a48b5266a588c945be66304a5928d584828d1a969f45c9259fa62b51315193125b3d44b5622a9156354c648488b56a68b125a98b790f330a54391f538d8b19cd532c73f15a92b0494935496a32384825ea7b99cc9e8a76accc27aa12e85723c9ea4aa73c844a9c3ca950f538884fd6225a59d2f9fd1ee67348e32bd0a915ea21466d6294b29b21998a5db4566da53a14a9a46043b567e52e2c52a65465653d36dac51a42acc965a27b63027cbd52a32a29eccc9f89fcde7b2d25a4b53f29a1d49ba7ccd2f54d4b218886525eab031a4625ec13ca9d02c50da18c999b67e314a91b6464cd2f60a35b24f415d6db99cc4f5212e90e4698b08752b14f35324210ea762c8c439379e95390ccd7b0d)
(br 108
(br 134
(k 8 12 0x8b087a6c5be1ea740b141d5361e532017e3a893a932a3548990a74fd12a340ad4a6a6622c4d9b4e61ec18a7b40a9e4629c712a5468d1352a4ba54c53b144c92f18244d4d4eb714f193c8c114f230715694e7914e60a551a54c23a892354e7907f31a556abd1234cd7a4d42546d409354cad4f6225352f4466c69199cb1a4658cc65cc5ec8d6f5905e9ae4651aa65e0332fa3c4dcd62dcf2890899192199847aa546b508b5ba32ad8e84accc99cfc27ea71cec6519ec3189b92b4d0f69b84aa6f51a68dd4613223b1ce68912212a6db08812651da8c8d1aab)
(k 8 11 0x13523682ab12ab1474c51825d5610c6a79192354c91cd4b2a633d878235127312a2dc97cd55b2355af409de149ddd54a956285292a1e52f235133d09b528a54bc44831a554b3d46b161e28c54ae414b3d449352c48d4aaf55616226d2f174c62e44fe7b3718a4fe7a98cb546a914a0855b9e51222662bd14d1538dcc66a08db0aaaab26651cfc43ebf3196a556b11017d46a95a98a1171d047a8d52b555854ad562121182b1b99cc246d214e6b0d72f0ad9b956b146c8d7b19))
(k 8 12 0x1e6a20c6a960c3c90c64a392313dc4aa2b513151c655248410ea95acc498ad68513343969b896d7248490a327910fb3a968d60cb45aa4611b51246a98c837c3c54a3582bd14623aa317a51d1e7e2a428e1aa497b519195b21a5ea5b2315254d235ea5a6f87886aa45c9ec4d952c1182305252164749119a898229e46bd282608c1a3cb51b090968a9a8cfd460c699a944788731aa44cd82ad9e61e4fcc12b612a44aa54a14d3360c3c21aa9448998634ed46a92e67e06354d65832d468890bd44ac44c51e24a2c66333388a323a86959998a329e7a6344aa421ef28c88ca8d024c427a894398c0be89319311832dcfd0ea354ae56b11))))
(br 125
(br 134
(br 98
(k 8 11 0xaf27433b644ea5a3c83ccb642a52a6364c618cd62668d16e53d4e4229ca99ce5ec125a97853b66432329a13ea64fcc605c89cd76b27e635182da2257a1c2d92d88a8d4a18d2f039cdc4fa983275396cdcc1a7e6b99c85829f12f538978e6a72889f48c1ad3f373072528a9084e914d5b48b791a0d120f24fedf21079b78a321f0b09079b4892a1e132d52af433a7e2d6a39089f1ad8219c9d509214bc19ecb332675348d5e4bc2d2819bc862251c41c9c569421bd36183211ad3f376c85ca7c28eb2d5294165a9cdcb790b04494c61cc43a8ed73f48e5a6d)
(br 83
(k 7 10 0x84d9448d1a52abc4ceba2964311098aa68a34aa2d2e420491f50e2cea9cbcbaa584af4548438cb514257a88887a668710a5ac91e1d52a396b5499854d7a519888110a6aaa68325e9f90c5f91855a0c469aa630855e9e40aa8d354c6a344b6454c27d4b653066b0f263999471e5239784c98d230a5319251361e50b6519cce42c1)
(k 8 13 0xd50be41d2c54e5b3d1b214da5e0e6627c4fabea73725e2672d6a84c9e5b21826cd4ece1aa235b263306a9a7e6e670a96a8a50da4c53f51a66d5968a5ccc6acb6228719212d44643332664b68248490cb6a6cf528c14444cd693c9832d6aadc2c33d2a49e936536969da292327aa58493f28b236c8a3b224b4a99bcf59ea125e238a9a8ec133ece16f2128c87bf92d4245fcdacf0a3a38bd2364ed9418c12ce578a9abe42cf928a3067a0f0627ed991eac41a4633ea6af9bab49092d319214185fe972d4cc4fdb2262d99695e8e4bca300d6a942b051a4b54b21222968b28d7334bc44492d9667216092f060a350b216c99c67a426c93e48467cb45093ed93695e6e20c13ed91e69b4b267211b2187a3cb444b65aaa393857c8420ececf2220aca965b36dc428e8f1996b550eb9)))
(br 144
(k 8 11 0x1092b49b95213e9b17337119408a54fa9db24cca58fa448cad95e85ba664cd53b293754b3cb9aa6083b3af43294a8b53a6ed956cb444853cf54a24e4d94e5e95b336089b96e5ca9454eca4cd52ad67c94528faa8a6618d339f849d1b3354d82594d911aafa28a70c1a8a6753136538b952d965a28c579473f08d56a24a9a5f230ae0f28328a87a996f4965ea55e8a6c948ccfc630c153dac5386718c609cece304739bd4c3196e182a7cb8b4d4e6e8dccc449095296b9fa8d3ec5)
(br 136
(k 7 10 0x8351d3620d4ed517229ca125a67ae56a25e874dc43946a7097d764a183592c2b6d2e5ab96aaa4849820b929ca396b656a26f532969eccc5b52d9b8a3a3ae4608732d26343a9daa2d618ec652c63999ac294e62673f31a1c4389bd353f31a8d8a9f24a09f4dc31adcd627c9d43a2427a87a9892c265ea562844a1c4650660d35354c74b0e6999573d27e2950643ea72f0c60fad598a8d4ebd)
(k 8 11 0xa11b2ad12d92853b655ad506328c439473f62897b15825ac6318b5328d4a9f12d0a329e5b252b5aaa906ca94899e9454fc514a3a8c8cc192820e8aa5041d154b25508448a352b642c64ac1568a98ed371424ea0d3f16fa2a5a2932f9e92f58ca39f85389141a1c41a8f0aa50a76a953356b229c1466b5b93532e4353d465f2362af457a5a6c8cf58d236a8c54fc10e6d18ac1b99cc112d96a92d4fc5b8c6b5a258aa34f821ee651d1c58946d9212a1097dcc3186398a8e8e20c4fe472f0a22fa8db2a724a16596c9413a87c18b2a1f2683a692510ea6a0d1229d0991b157b19))))
(br 98
(br 134
(br 106
(br 65
(k 7 12 0x16f090eaa92422a61248490aa6324cd090874bd19548b9d9cb736c8592af2320a8a44a3231228984af44667ea88c4cfe43112129b8a6a63a5a58a888ed469b3f2621b531a6c86320a33116e8987856e7a4ad44466a33f2965198e4ac24538e657c8646d90a6223598c853528b1a66872f421d19ac8a7d94a556623839f9412e2c92d65af2617fa3dc6e71998884973870b98ba56472d)
(k 8 12 0x28c518e68f0a0a25469b02d9475121e5a6c8a92f4d92d6a9cb493839af50f73478b98ae2f50e8f3cc3c1236ca7d722469f3981836bb99cd3343860a3287c9c4258287182af02ba2f23579110c199b653eb9478d91ec5ca9424612245b323538a318344888e0e7e1b22125ce0e435317222383b6ccd832d4da34a0843cc6d2246124cd232b652ea691d944d88747dce4260c5ce7f21888a51469995914b11c1cfc28d525c4db3104ac849953c8e5a2bd372dc5195e39a3c48898c3c4cc8ce6a709544a6db2c9))
(br 108
(k 8 12 0x8926c11b23b2839a351d448f68315e15f211e50628460a454e20c5bd2d3cb053681073508468e6a12450653897a04979d4539068d4d9b44d8d648c48cd6752669192340ca448c7b2462566ec139a654214639a3c36a6d6a25429ccc609cc48a9c3066629d1791893b0522137a6b045bc8ce66b018f06a6cdca698295a993713790a966b25a9599a6d1a9f14641a1e31c39a9c28d0620d4e14683489464620c16e3ca0d5a7305bc8d06af44af49390fba887d84518319b54f4b3c95b4dc20eb653d8418d4e465074b9f84a9ee1227c4495b4de46b70ae28cde146bd1b56e830899b83ca6f592632d93a3c3d84b6a78743e6228a595842b25e9469e63e8b0991a9ce62347923c28450c84ba16e913ca0c448c62445ba2646142a73d9ad5e09fa9895238264e631cdc835ba2536c9)
(k 7 11 0x13114b2127e48707650a5308b3cc565165989e52a12191a1ca55496c12aa3b589945ea64a56591899153293d841a554aa107b359310f68310e9ba2f2354abc2c36541890a5e96d4ce64c517262a70b2a9ce6519184c9e427ea67f0c287090d4d2fb08b0d4e4e0f321287128352af4a09822833f4c439a84534f656d4d908479075398abd92e5)))
(br 140
(br 108
(k 8 14 0x9f982951924dece29d37978b714e60d948927e14cc146a7e966b15f183374a8bd46d0f2620c14f94eb729a4fa29a10ec60d24a76ac8450833b051a29b2d648c12632d09b46d35aa5ea56e6730a69eeca18d1218c6a96e7bb1831a270631cd514ebd3c854b24bd1313983dd3531b2b540b9a6a3513839084d95ed54aa0c5092a255459092f0569f51b212971714226f0952c9bc853eb7358bd08d5ecbc5ea5446a960b711b5135c765f3f11a20e9a1848da2c854f231525e85ea9cb9b985ea9c5957a83d183eadc4fcdc45cb75e8b763a0c545215ea9c418c908d31af54e43918b913e9516e830c9548d54aa9cf61ec8f32414506b723a4dc6946a7d12a3)
(k 8 12 0x1653122eaa3b2cb42f429eca411868a17b650a7a8c74a32311d91848e4a6b11d91946a723a835492d4a9ec063c767e2b325476d283548565473f1062a4a5d1d473196839a3582304a70892f426d122432d60a56e673165224c22fb5b2b6a0a244befa2434796cc4a28318e2828909da26e7519f896d1c64cc9c84a7dd65b6598a8c504c14871abe88d2745e99212b7317a6b46d152514f1da88c6a34afa768ba7441912bdb2c8e12d5))
(k 8 14 0x2544a93790b04b48b4a0d4a60c3c4ea5a9092a12d27506a554b242b311448343473275390a55821aca726ea4aca2bcbda8a0e4614a60c44087ada0d12bd8785157aa74dc2e6a75ed444b54e28d5271153ada46243651424854e731236325aa303aa9ce641d6c4884ed652d50c8d2a20ca32e64ed6c9bc8d527b15226f3b4f887222a915248af5064ec268b6870f243af428a90dcce617a73ad92d4be469553a9593091236097ae5)))
(br 134
(br 92
(br 108
(br 106
(k 7 12 0x9f48c8f09f389230aea38c9e429e6a4b55211754d45359184a9eca58a34dc6e2a4ae750319b54e3c92a14e2b26d465341b69b4790a0632830759f890a559e0f267a6d8208f29ea3330a7a8a0e1e29a6b12a90a0e324849f2a3172428ba0c35a9aa791a340da9b083a3a6e4f9089f19933a6cf21d49f11e0a26353a0546b5)
(k 8 13 0x8d056d0620cd6a146cf45351a21e91a350a23d6b21153508b5284338ae83408838892110fa8a4259033a8506c726c4e49ce0542608bab04ac937baa06a33546a54a6a22408755087d1e428d1e750f653a056a21f4d26e3593729aa7a998c56c95a691222e9560ccc158512ba2e0a2434a49a98d4f2346a7c1d63a09f479d45194e27c4fee71d47a056a0e420caa31a0420caa3192727cba27d2f3ac452a45c5b25a3066e670f248452e2e951b867a54ce5301566a42d9cfe918332f6304666700df0a53478c133c9ca5c5e666b29a9ab1e1e53d4866623b512a26391a9c9a8a90369fc6e53d2cd60ce45909110509b69a1b55e37222045a8a04a6c466a674aa0d1aab))
(br 106
(k 8 14 0x4252115253a3428e1205729cea8390c641b50652c939ed9245e462424cd093db249ba2f23b289095c830908f2571ae4629b210c68741c643d92136b26e6af153b9854c3cf229d6a4cd232648f29d1a464952a48b9efb30e2634192314e8ba0c234b5b69194188c2d546233832a359b6aa60c66741dced64652116a41cc6ea4c52313199a3c46a9c29e4648c462668f09951a669bb9daca98a9cc547392422a51933e6375268b2d64f7634bfa33214cd5e19c4c6ce8711aa71313a99e531410814ddc49944a7e5c4b8da44da6662a324298cccc3c8c2553126371b6931a8a6a544c197319f83b5d1e32832dcb44ce7e2b696a0c307519fa8e3224499cb493c859226a54ccc98a8c15ba5d766656d31a9a6c5c6969f89fd2d0ea7027e758c88729681a8e0d352da0d6b11)
(k 6 10 0x139282995d4529314f52a5b24e141adacb19919460ea5952b190a3cf712b2c9d06a10596432546abc48592e5)))
(k 8 13 0x919238484de43238c92343c12d41cc43aa632154c64418c1c668e08141c641866b23adc257ad510f10f4dd4c466eb1d3a88347532142832a4af12d5648e16727a0d8e9b4684a8e735053a666b2f0909b64e8cc742252a4d44658e89418c148a3556122ab07954d2f9a94b484718e9d41128b4184f646b9aacb58e8a721e73121ada6e53c8e5e99106106c7448832a59e8d5b91d43cab09560a342ba3a5b8bacbc24448dce6f1d558c124460a54608fa489c51a6b2a68c857c8c194fb214691d1cd56a70cf25a33e1f215b84491a8eaac98c3e4e08db0c8c8790fb4cc66a624a593190d945ad471d8ca0d7a46418946c64fa25b198498925b3521f27ac848f467d4249a84ac8e5b5938d8424644d861e9121e8c8426325f9f883106af26d9e29a84c6446ade472110f2421175c4c2754a94719419210834c936a95acc5aad9))
(k 7 10 0x7d0fb6d146a8c750a234556d290c8d5e2424c547479682a61e2a56a83306a8a62a388b54469622c63a0eb31036a352a205468f09aa5506cf2469f5a84f8a0aa34d469ad2313e1369511e9f3ca8c45c45a9cd627e4c65aa95189fa632d19eb9857a386d1ed4f4d908a395c60ccf11263b399c60ecf174aa0daad9))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x20000080008000000000000000000000000000, 0x22a402a2222220000000000000000000000) :=
  (br 85
(br 107
(br 108
(br 153
(br 45
(k 8 13 0x54ae49faa20a351228cdcba142a682a8a24504a6a7f512a3655ca04e925a08696a5d9a1815ba7ea8a1466a55ba504a097b3d0a5a0cd42369fae6831d13e46d514fee61854fea29f25682dd0e22e51a2d5122f4cd1353ab752b2dcb8dd1ba51ce33512a4d5a25d44a96b5125b355ea3435a823366e25c5ad83d99392d72e8f198a088996ae546a90b946adcbe29a5ecf42357b2d0d14c56a52c74f311044c84a35a85f5452a12a10d7aa92dc790915b916ca09ecfd2dcbaa496cd4669114d5722a4cb8f2715ed453e0da6eadc14e964467ab9029d46963c838d452abd468a6ad49ea433f29607521572a3335bb5116a1b67e2d4859895114ba890c674b8cd6edd63b0d)
(br 185
(k 8 13 0x25a9f94351ea22e48d2a21749e98d6e89548b15e810c8b94eeb410cd2fabe33422a8e7f5140c74688a95c85c89fcdda31d26211a952a29a93d732d5a8c4cf45467a9f25ab10b9968799bc757a069afd9452d042a25f9f854d94234d6504c6954bae4a689edd535a0b459a33432f355c89a9aca766a7c23562bd0e246936c70639a8358e6c74d819c6619c5539b1d1a956ec44a89111658896527c6b73e1ad3d254a3d3a369b519b93d036dd56f4d262475ba1c8dd486e22351d9ed46be274a6a420daa998dd45a622596632d0cdcb91234f4b053a5a269a2ca8ee466228ccd6ed468e223750bf9104ad469a61451a7b7588a340e1df98e8e6144877ea9a6a7ca8898d7d51ae82f9bbbfc88a34f51b652a214eea66a7a90c767f0d)
(br 31
(k 7 12 0x26a4b53558846b4464a820d6c746a559a0cdafb1c3375f46962544c933682956ec44ba8c94a92d9a88109d375222f5126516e2257a8518e5e8a964a54708b7648b75e916ca1e41cd2e9513d1b46627aa8d7ce6c71374fe7a51add1b0d151afa624dda27495f554af8974c6eb4b222a69112ab219fcde1a2f439b1c5e851d7d8e850c74da045e85f5458e16b57cd6a95ba25bb1d)
(k 8 13 0xdd2d6223463a5328eadb0643086a9040c44a68d2be5b8255725f5182fae4bd0b78cdafae4bdb69a21bab912d4a83e544beb534c444fc79a39374fed64fca918934cb6bf0d4b98c1132d25ab127e26a712a4a8a7e96a352ecd0b15e8c94a88d63b7622112bd3a417b9129d0a46c25d7a63cfd1a2bf4d0bd2fdad12dd8e8a89ba5f56d370431ba275383491b2d11db8a7b514bd7cb2af6b58cd4853dafcfe1a6b019c36b65ac5457a6b0bd35efe7e0851e67b111d22b225eaabd6ec76de0b15e9bb1113d0dd199b51a1d5514bc745c57a16e6d25e425ad839ec36be67))))
(br 83
(br 145
(k 8 14 0x13f0dd17b97c751a33417a5b4b8bdaf4ce8da19455b894dd4475a32f9ac248e8bd23a7946836c3c5e836a361e6b3366a0794696d6f0d2c633a8636f7b58e6e5553548543a791d14d506eaa4850f2f7b8ed44334daa2ca67f1910a10d66d2cf64744ab34334b9a8c34e2435c25cd4f26ac292f9cd8c50f1e50e9e1ac409eebf4b25229769296b9a8cfe324316323b3f27ecd486323743292a3caf41b51a194953cb3612594469325d63b5107b668544cf3fbd88ed44b76b09feedc32d866e14a8d66f75f2a2668a8cf4cd4bf1f638698c2a30f4b61a2a37b8c84d6b6afe544299b69848b486b58ebe2f79797c26e61355e93566c2425ecd9a9c30d06758ebe19d4397c671e73)
(k 8 14 0x194a2cfc5c97a5bb749a89f4bd7a344a688d96ae59a2f4b98bd254c2b367222e5b35116b76ec446e9411ba2369ab7cbd9b190afa5d7a4fd2f66935264a8b122eacdb2d7c59ccd9a9b71f0d17a3459a334dd9c85bb765a0dd66cd4e18694d2df394b6322f45e9948926b5b0855bb761219b190cd6397a4d46396a9b4ac44135d3d6c1bb559a8dda8d9c2aadd9acbe2259d2f8cc6c1a24ad3623210bd32912ad896af6622f4956ec26e673296989419e99a588bd0ca42b34890a2ca52d5e99a19b550689c6ca336aa652163b3f057e1f654b5355ecc42167a2159a2352add8485c93f29c744266a16b3f8e860d1a5ccfcf32f042c257a2f65a2a2a58b5b88871d9f859e3aad11d1a50abd9882ea05bab12362f4c7a2c2d65e19d4b22c6310e3a6d9f85c91b1d10a5c86894d1b4d13597da52e2349f10a8b6eb363343))
(br 163
(br 121
(k 0 0 0x0)
(br 161
(k 7 11 0xe25459a8b0add191d023e62b93763b67c991d2c46eb373f19010cbecd45a331b17a1358caf48cb352e25abd988aaad6b785ca8c3490f269707121809f9338a7d468b04aa8c43c996b554954597c0be8b0433aa7d7202345ab495648955e98dbb09)
(br 81
(k 8 14 0x11909908f278a92fdcf0e2a727111c225aa93861a1bb8b2ab498ccfc8c84f23264ea25f389c30911dc18f616d1f5f06ec452a568908a9c185f646e78730613c5497ee73f10d4a8dda888947633936488ba4207f112eb7396e1c38871a88dd68484c76339304f478b2aea69474bf3f5c98c19b11c39090711ed3e4791d23a712327b2fcfef6af93f25a9fc46761cc7b1f86eb1c5567e98888a3a84a7c25a958889986a3a5f6e9c44b62265cc5dee1aa9066ae67e377422e4b394c28c24638ec67263269f8389eef6089254599fae4c69f07b4a93186a122a509c9a7e1cef606eb362227f2d86a54c65f1722d5124754a8fb98bc445bacda96083110cd8898f0e5348eabec391d57f3f11d183aaa51915247632b9c989ea1aa946642334ad2241c61b31076aca320951d6b2c746b761207)
(k 5 7 0x4c417d7a25d9b69064c35368cc845d662224a89c3315370e467272d))))
(br 173
(k 7 10 0x2f4cd3745e8d166846a55bb3927b0f097d566a2546b4684c8d68d87c34a49510fc33a2ea89ad1a4de6b0917a4d59a0ce956e8afcf457ca8cde1b1190831dba9b0dd63886a5c63b74d68d84dcc2a2435496e2a41ace6b70e62dcd68d878dd4342b3513595957c6b39a34b1a523465f3584c8cf3)
(br 183
(k 8 15 0x1c4852d44668679af405f51ae622446d2a50f345831af44651d5a99a7b4f87b338336322f453a19e68b119668b98ea8cbf3f04aa257a12b2d4645cc75464645ec76873100be4fb2546891356689f51ae6325544acb45c88b66846af52a12d638c6afa545e89aa565b7339d8c22c236a29aa54be12b750c6994fa8cf3888670c72f08e5e86692a8522c4adccc76319a4ad0e1227d2d3cc9b1d218c5f0a92f93f2d51a263add1122b4a48e24252abd988890ce2fc6c5e8ce2552e97c25ba4f42e59b1114166c640e3350479ca352a234898c8b706eaadcc4f70b8f8485c97a8d2dc9a99b191734890a2446e25ebd4bc44c6ddb1825455165b991a5bcfc4f92b2d6ec44668234622fb1c20a929f6ec6418e239f8dd13e23d186eaa45699a5ca7ee71d519e66b)
(br 53
(br 193
(k 8 13 0x33eb6324d612cd30ea5c7446e3a2e4730b984a8e1a8921a145593991d137254e62552151c35122cacd4752f4d19a27c8497e1a7988c952152752fb345c96e11aa9254bf0d51cfc2a4be4f88caa4862a42567f114252e2cf1b019d1a9588a328d9855661363399e644446c344a702236a223622234a98e8894a6333f23a4f881224a2234b7acc2546dd23a474b711a5b9d6ca9a90d27c376125861b652431d046a457215164a7cb2a3abd449470a4d46888d5eab4212bd4688db2ae44082cb3f46ae57a4252b8516b11a2938784d7ce616b849cef7c733817a8d6ec2410ab7c486d151cbdd6cb0d1513893f46c76b213f6ec6429a890ea42ae67f1d2a28785ea24952ea4a90ab99fc355323)
(k 8 12 0x22f7b53c4465a848cd4a73f5f2228c98f5ed5f86cfc6e88bdae1a1bb11cf898e1c6ed7e1229b5127a4b5bb11175af9552a65e192a9a6c367e61c4fabe534374b84a97cc88896ed9f0f2d1171bb672fc6ce77306ec44af9925cc352a374255bb114367a2820bab94697c478794f90c3aa9a2134122365af8afc45199fa5d9a224a48bd4352b4d2129685e96e4721a19b658b97f1e12a5f16f5f1fb74e646425ab98893f8cb340fe320b93aa7c64a5622dd26a2136527d92104468a8a346f5f6386927f650551d46e8bc829f5cc3547633cc13a7559468d463a5161a2f4cd17a890b784a32ada485457a28d514f56e896e89aaf5651596ed442cb5f5e9930d4a97509721d7caf8b5c270e21b739fa8c9c90f426a24642eb51a6c34d8a9a596eb1d9fdec9f896dd6125344253f4089fd95237586d8d7323))
(k 8 12 0x445191112925ca5ed24be9a4264644444a7f099eaf415591cd6122a53588891cd497d3632cd0890da97c6c4be9a94cfe3204cd46cf1b1368ccfe224f426e7a2c35f22d949f0bd33929a1cbe12dd06ea7f1e1134d272dd399192a417321a685ac44c99fa2418d3edd5185cd450f2be2148ca2454a54d3650ce54cbc54a7e470d137ba8a5aa69a2a64657c890bd4497213ad138c8c40a2228ea2dd84850dbb678d82a3194bc8c1bab945831946320754497c2d4e28f54a8c5c8c9296336aad1389d22bb952e3492a2b98c82e503712c4b6845ae49f516ed0e7f1d)))))))
(br 123
(k 4 5 0x11d54a42bd12d868a48a396cc63ab9)
(br 88
(k 8 15 0x19b3f4844f56a11b3d66d8c495352c7692bf3f6695f0bad7e7f1d09babe5b9fc94b4cd56b33050e8f2d56850ab44692a48d7d24aa3c64398a791a352ebd6889a88f4714e5c9a28d1026387328e8e7126a4d71e4d6e75b02f4ce6d31d4e31c86465432ca50eab7339892b066b28215365b9d1d473f26a019eca2146c957a554147499ccd41ad4657d5b063a9e9f9314e2f549addecb725a8c8d9b0916a17b35c8c4fe12998496a3099190c99a3227a92cfd23849cd7ae13a43341d28954af45a8a95193199931a8cb63a0a32d49a0359f49b9754cb4224b6488352de53da56abd0f35e879aa467d3e79dae5a4b67f472762d57b298c88ca8c4a8555c846ccd7a28c9acce72910734a9399aa32b51394a41f547194fb3622dd)
(br 83
(br 153
(k 7 13 0x23a26f2e13f4d91b2517598860c332da6e7f1dafa6ab511bac818d2e7958d3faf8a55b8a0a5e6acd0b66491d50496cd4b78881e67a9099c5a8679099b1168c346699225ac98e9391226b10a325225aa542e4c65b89f46b3622dd21a43642e1)
(k 8 14 0x48488b844757a4d55b4fd9b091928c866c663625d3106e4d887298bd31b7613430cd508fb0e184da57a0369a55943ad45bb36221bb2f17a23468a6a1fd944fe332f88b34c619b19384234736e8fb52c19325ce85d1bb25b2da57b09a18335bb190a28cd92892b36ca8d26a4d4da9f5ec2419b65afc36472909aad45acfc5bc84e127e96b762223ad131c3865e8eaf6120bd84adce10b7386237317a1932d27e22c3451a97b4af61243c6499a912c29a9bab58898ec60368e6dd5096519b41968d122470897dbd5f1925b45945c7cfc0f26364cc44591a31b757b09a1808d566bed13857a96c36473d))
(k 7 12 0x424e1474384d13254a3a56a16ad1099c854ae15ec3451846b1d4208d22d157a021871319168a4754abd54821af497c456add12d0e19b8e14aaf61a3845059b4919a64a14ad8a1946c9a3a844aae62568679af6124ec2bf09668b2c25baa10928da5f226124f5c2bd948064d7d378ee0474d957a3a65b0d070cb468a62bd86dce669d)))))
(br 125
(br 102
(k 8 14 0x33e428690d80833d2b010cf4a9a67619e6920258a2e5a14733a2c28f41478a399f414bcce956cab49985f1fc9f8fe1333dabca397d3a435b24cd9f371b90906b57c044595ed9086dec8b20ececf338529fc3da469d2c50ea12224466613357cfc8ca234d8092358b4433ea20fe7e27e7b0f83cb64a521ecf27a6cc8c4449d222b53dccc8613363123490b5b296599c443c85a8cf634ccf6d9319335cc5749996b733dcfc2ca1256a949ec8ce650d33039d248397a94266734286347b04a8a7b235e852b64295b33b165d0911a498c488cf435b3431b2a8a7b2319e64cb1b3d231fa0d16a7)
(br 134
(k 8 13 0x908832450ea54049788499c41d0e7a9d17a29509809112f54e51452aba1371b90ea1a29bc26711aea8a9b129978a394f3f9ec253ac913705ed7e66a790b044d94e1b445d541551245d155a4fc1bcdc84c9c3993299a9d2a4dc9b94ead0ce19d375694f2f609352ca1b65e851212c8151b299e672142a3499a469f94d27ea68de4e10d234cc98a7f4733a55722ff27267371174711227c448be379393148cceb90113653ca0c7e0d2734cc358893ca0f1ea75eb6411ad91426cc3c1656c99e8687d9d2a246426c699cdc4e916a70832c6379babcb3a66b79e846acb931415b8d99bc8c53d6e0fcaf9bcce42cf)
(k 8 11 0x53a2ccf1d24ce42c1121448a710a4cd3eb160842a559e40445a9c90b0422c46cce424852acf52c948ca221113da54b167827c7b4e99f1168888a9c2c53ec10af999522428510a3dc44af4ab3e4a4c4a326e27d4f211b212199a9c2669b90b6453ac53ec108691a6648552cf96ad4295a23064a212a109fc44528959fc267ad14e9092c2b54f49089f484a4cbe4ac1538569474cd4e11c22c8639a9e4ac1588a3c249391b4b68f1911944465aa94a25f119aae448e12232b12ca8496321968a1cfc4fa5f119ea9db2bd)))
(br 110
(br 65
(br 87
(br 179
(br 103
(k 7 12 0x2587eb7192348d94682567f27049db29596e4c8b88896a4f93326673de3b8312a1a48d8c88b28e1a3646891ca599c1aeca6cc9c4acb63b430a5c9e0225632112950953399793b463a3dc254f722e4c5ba8e1b730236729511af780812ad946e247bd061a1a408f9712b519381788fbf5bd06224a4338955b9ef950ce7ba4b8313dc18d1254ce7b84a8bc6892a475befc7bc5e3b63)
(k 8 12 0x4f43ad45b93ec91520e2a93696abd10e21d4a1532966827e2e514a943ca5929d28a043439d56a23454a942d45e28a6928ab2a368e611d45152a5082563b45549ad9a2a46d16ea30854486310ea94e85499497aca8535d1593012224f91108d8899c8619d172226bb7886833a362383ad82a5928bc044fe8e51c28cd6b719f070d0ce624e91aede11e8f1d2291d23a474ce4319a4a96e8b91d45c50adcd76f08caf52a08eb72826766823a7d4135d6ec628393088e0e7e431bf88b064451d222cd35c9c50c953585c9246f170a335adf2ed9093c3454c7592f7))
(br 191
(k 7 14 0x13b290cd3253a11b66821b348ad91a24ab3cce2f44f59251488ccd9a9d12a648e95e850c5e19fa18bf2f9308ea1343cb90d9ad91a24cd2acf23d1c0649f59b1199823486cd11d9e8a8af52a50c8e8ab3323a6b6691db3270bd2a4d603a5172d426de2f23a86ccc509adb20a1b18bc446c623e5d9eb719e2dd27648cd21a98b263af7)
(br 203
(k 8 12 0x4cc953a4ad933254d619e1ae736346c80ccebe4f4e919a51c047494628cd6d9b7adc3262ef71094e86690e024064e3443451301266358449ac548beded912acf5b9637b86c9d4b713a80844501b1b3d2b592aa404594d3099891d4066636509406873d3a4f78b85c4249d9484380835af435b446685e99c04b7a66284d6d92c64ab3d6e33c11db1b3d2b59143848b5d0e3b3d16b9987546e026795b23a88d8db2cd9388ea128dad7432aa8e93f49e2228484a3b552aa4be221b3558e90f2627c6cc75162f49d19b013663783080a344fc446cc759b33a39ee47)
(k 8 13 0x1b246e036f30684e1cf72b61ee6cadc5ecd6de252809733a5b36f13a508d112a752848abeccebf17054a76525449adbe023066b0b58086b6cdbd6e7b86cc22e6ebf330d9849011b219e9588a1b65348cf468a5c35438ee0c6c862d9e6c91b11b282559f11a083661b838ed8e4e4a419309c1c042971d406de0d991dbe12b7010c6b66c042191d14ba8af4d6d9326cfc190d08b5f99c9c5e8a2a66cd09fc1a66c94e836896e0e8a99b2493a664ce7ecd8085286146b344a9d24750d66915b234499a559f473df8e47))))
(br 185
(br 83
(k 8 11 0xd96898f01143668c99690a1ac358a223602cd16a6684c91acd35b45b2214875ec740ca52b641fd92a168866b643346b46a858e5952f042d9523469ac875ec244390921c11ad111a9f6c88d0d980a7c8eb4686cd2c866b1c43af4fa4b4bd20249e8e13ecd6cd0c51e973125a5e846b449f0fe5946f4b6cd9cd7192622341cc69219fcb2235424265e109275a22157a2b2afa347f63cf417a219fcba31eca0d9219fd3f4b358b54386b2840dd1a0436ca3446966ce1fc8d50b1c5441b887270866bc58a5c65350a3ece333f14b80c9ece27a1cea25550a7d9b11)
(br 179
(br 123
(k 4 5 0x1730d474808cbc75932d282a1)
(br 103
(k 7 10 0x1010b2d461aa1063935504cf01b190d476a2d928250575b2965474b2d2c63d06a311282254d22156e16b411b266c346cc744a99a1196ca54cd34a3b1133cfc1b2b54a866a04223636c8b1b64c69533851a040694c99d6a2aa5097d46955b8b1946c90265464d3d94b34c6426c42366a59465f26cf6255633674b34c458f2d)
(br 108
(k 8 12 0xa690caf94da8d1c2349f11a4fe06a31108d5046fe83452f81b4a34a90d3f190ea2a8cd912b2dbc6eb72be8c95f4668e04650d63a553747c9ac66708ca22956688eaa46691d2f5467f11d54983869ad6e5a49fa8ea312ab485353f4ab2547190c9449354c8a326acd4e8a8a7f190869b4ac458e1ac2a592958bcb4b28a8c44c496a34e15289d7adcd71d9e9112ca88b1c4f46eb70c0a36220d6b78e9ff2e1fc0be23486958ca22c708ca228d05493d9b1d359652228d0a966c748667c191d2dd1704467a6b05ecd5b9118bcd6df1b165a082f4cd2f8de3a18f5188888b1c44546668dcfe334a313d2f88d11ac713d464451d8d9ac5e91146d9a26b0d465116390f0727)
(k 7 10 0x12d63c440b7a2c7463c6d921479fc340d63fb267b1b5098313a5a88d5bca894d8cd1c31d926b66cfc2d5a21ac7f63c6e222a40bea328a17d466b1fd6e28a6b1524343b2428d3251d928d8cacd442b263209d21885359c435adc0cd21a7c9a7f88b1e5b01))))
(br 47
(br 108
(k 8 13 0x4dc253f19b934cc4251d9e8b1b3d476684f57a669ac2f6233314b6497a11d43592a911abd519652d44c91d88c359b471bc9c17a671ae7a18cd12f450e82c917a67141648dd2b17046954b1af48eaa49a82136fa29142f4689b51a553fd2cd61521ada31d12354a359a23a752342361a262458eaa546b71432030d4a84468ea321a546233321a4345d35e24f64f5454644cea227f51a6ab30d0144d689aa9830a393d1c9acce1b1146888ccc549ac66886a6ca94a9a44084ac250d465922557a45212254488a2a3868955544e92b0d88a36ca2671b050a352a49c2a32735a56b25743ad559a050a346e9511b559ec2450d2a50d9a4fe97191192352a1cc26d2b659893daac4682c7)
(k 8 10 0xc907b10944a358f1103d84499aa146b1e23331922a5096384751ba1d959a3343db1c12aa9669274f58e69968b5334346d2c90b51086b3d8d2c7888438a95bb2425464916ca0a3a3dac4acfe82c750c04848c72dc28d4b5bc2427434ad52a13ac75187d28f0d66c9e2219b11063b362286c9c52ca35b8a0cf449d6e24f4146a8d8f095086912a671022d493942a34aadca08848a3b5d054213a7b2686d19a4d34b1e5acf))
(br 191
(k 8 14 0x649430913163c442859203793b244a99ac788ccc378e921a51a7b272660a321d1c88a1b3393a7c6e2f4950c9a1a43a3b34ce13695141a899a98c6450805e21d0d1a953382ad048d27b813449f090a5ccd6b4a82accc46a4546326546664f594223352aa7d9b0d638999ac84ab621aa3998b1d6ccb96352e136f14b86cccd6375bb64154519c58e2873d09ba091a269a2c727863133192c644696b71319e8c766c2416f114accccecf0a10a9438428c2375bc7592f7)
(k 8 14 0x64a542bf6f8d9754f6661727c7499e5e99c6c99e19ad98dadc6c93388850eded9848c0dbc46ed72f2a2a1cfe02c70b764aa2f71d227a951ac7f2669f6497a1bc7f7b89f9514c52a66b649e8d6193a09334fd3ed9988cf50c441424f67828793a393caa9fdb30925a45ca09044653e349f68613ca928e6226b1145d43016382236f51854a2e2a4a3b79adb27b8dc2c68d9adb27b9fd6e1931725a99b1c3266274c0449c9e19a3acf10e5b89d688fc1924259a7f8099e18e66c043fb3e5a33484b3e22691ee22e5bc041ad222447f98bdd9209e4cc6f01638e531d9e852f428ccd3f84accc989d27f04acc67a74924758b86b2aa444d6cd0cd146aca7a668868250caac44aaa87094693c0871196a7d8e0c76f4cc99a368b851964445464911255b79ac4c9460d135d8ca3848469ae367f5bb642f97)))))
(br 199
(br 136
(k 8 12 0x33e7eb71273f85f1ed9f933cc2d4116b767b35028d8e965c9396e5f6c86cb346c5b2b905b92a5f6caf43659a29cd8b657365468b7232a8a9c35ce51b97e0c4b54e46cb491b5ace6521025bb3446ed2c98082e64e19b273482a3675bcb4286caa8c9e828112a1ed4789678cbadc96c5ca68b9b2c9c5067a2eb41a684ae25419a82199e951274b682cd238a6a7b8529b7505cd2f1213eb9a0cd4d76716e4e411ecb274a8a8a96a72dca5acb2735d548b84d53ecd538468a74fd445cd964f0d6cd8c2f4a88bd9ad2cd654535669312826b06b4fb372e11b3d0ff5f19e365725ecd62e5046cd8c58d51b2a835f18b5fea22049d2d4cdbad2e4e254cd28c4a99a518d10be33a54d3650d16690d3a5b28d0cd408cd688cd262cf4ad056f33)
(k 8 14 0x3a46c86cad442a5a6cadd9a21c26695429163fadd930113d3642d6c6cf09eb6682c980c5c19eb9129145ade24f64f9294ce82c9172152398e536a044e9cb3164d95420a9a0c0428cb580b3c08b657b9692cb418096550666c9968c92520aad19aae42672764a5406e815ba8c999834d464a9d3e15993b26cacd6c8b516aa70851fd1a4f84699d2a11ab751b657b0d19a33f1619b0133e8640451602c9428c90d2cf96843aa4a75e8b2af467ac61354b6df632fc5c93821572431355cd8ecea710a234feb717a1accf938b797c50592cf8ba544fd3e868a1a356e5064e27ca6a6a8d26a9388d49c8ea1d06cecd3a5b319))
(br 31
(br 94
(k 7 11 0x1fc35adc870fe1ac8b3683fae50aa709ed0e123a63286931085489ac0be9193a54e913184895868a32563245b29112ce2f8692154e0d27f5bd2c2f96ea3254e946839aca8d08593a441fd6e53d2ce92660bf335ba8e3ad9)
(br 100
(k 8 14 0x425011278681b6b70dc49ec27451cf6124cd2986d042a6023344067e4ed14e58683fa8c1fda22064a72da47b90219eb73dc8b458483f89523c9cf70fe448e54259eb742d945160209523c9c8ebdc4668228b018eadd0a19a54c0480c6472963b4867d0e8b1d34d2472901b493da2829c8b5909da28f751e24f62a46d1464d0de85080c36d2998511c501428b4c045bc244e8db0d509143346d8688cb3d01a2a6669b28539524cd2b0128691c2433cf7b295f9983f94e45a3c368219e26d443dd0a891521accf4ac063b2d1463289d688b716966a9d1616ea316f334ac441fd9a4a933197549fc28ed65f07f668734a91e4e19a8b19aa95b8cd07f528a566a2d4ed9)
(k 8 15 0x24e5392b4146419e50da269a49019683f99ca703394f439ea4ed16cc743f95214e047433fa94329adb225454a8c80bdc344a9809fc11b1168a9c0993f94e8b2a6822a45487f14334a9d16a50acaa3434d48a344692054a42a663a0b2164d28b051459a27f26a594ca23667549ad1ad96684a84ca54ce851ca1ada27f14a7b868d152a0fe9905d8e834c754a4251ad966a2c449114c9b217d42a367adc3f850ca4e50a14451a4f529111949fcd28b53829cff1168845cf44a4da22367055b39fc574feb714288922a745b359e1523455bb39fc5f14319a5fa391d11d4356fb18ccc7486d9706cd3a6ce6705e3359e0d146b34a33f8a9214b199c3448daa51a7f28cd6b70d13582c922d1111349352151a8b66a9db2b9)))
(br 108
(br 99
(k 8 13 0x111145dfc7488a3b832848b94584846ab40fe429a473c0a663b43023b6723b432fc6c849cf0627cbf91db39a44451d2a97ec608d0553fa7ec7670fe4e9839a87f50d832a97e966b282192554f9110d1a8c251a11c4c86146d0d364643992449d83b39bc19f43248406b667d8c19ec94467e68e0ece47348692228d11a6b5bc5491a55687471a2aab3cbe9502248db1a866b2de2ab27b388ca344d16f55d3b3c10c8ca12889ad1a2a435a228d8ee0cbfb0642687472fa8c8c8c2d9e2221423a324451a952233511a446a24351193888a55458cefd3e17546895aac242de5bcd763b394d4d687190baa6b63b3c468212b0909564c3435a1b11b281460234a14a90d14d48a1fd0a990b20d719186824fe221546568a363acd)
(k 8 13 0x424a1c6459da246e871d12a4f8a8b363a13e8b23a84e4c254bf1ba1b244aaf42f6d617aa3b18d129b63b384fa56b605190e869f19232552235655e84aa8c4adfe865fa39091a31d04fe0cbd218852d59e952ce67a8e12acf2aa689fec60be3fd951d0d13f93f344869fc1b348f271632de5fa58bd4a9d21729f1d43271ba185c9fc56d3e95b1d9c1ad521ace93f97c2e28e67d0c51d922157a2d59e953a48f170bd11a8eac6a9358549aeb619a8b11b548469c51615208ee9ec76745b36de2f33c8e08e9857aa30bd519accf2f858d1b35dbc2f65ac1955b190d60c4767ac1d8f0e33428cc2bd1633599ad1b797c475835e99b4f23a23b6318769ec6c1c6cd61548b6692d11a8eaf48b51d9cfeb7))
(br 103
(k 8 11 0x424b918e93a8a72a12c918e213633f8b745849ce5515931d4250b491418490d0c794c242361a0d2c94a613891393de1a48c3595b6384d0702033592c7a3a630d19228e62a3c26caa105d534a5036a56029eb24d2172a518e5b95a40531ae834c3686c9b28c997251d930d10db1c26823245c85904763d0d92851410c71b52b01b3a6220227ec764a5686698ecb45b88b0bec7c9827e68a558f5d09fcb4b54ae2415496a139112a5963c770631c63a8c5b8258a234a858e6b0d231c08e95939a6ca12b170955a946b70d2c7a0d76c711)
(k 8 14 0x5245ac44c91195950a159d6845b2c25422aa55214b588b1c3f90a0dc1b9092cf1b3fadc2290ac7358b504338aa50ebd0c91414b49398f6564a861221c1435146892a36b226c9996b1e22222cd142871658c8496cb0950826ca36f1364951a4cd6622c794a744f552236b58887f28623c9c508e25aa1c1fc5ac45a20fe969a552b766917056b34a3b2c9c42a8a439672dcd78305964e6d1fed22ca852caa1a2d6c2948e21d460a1b29d411cfea506e27c8e85b48a108e2fcb68b476491d0a3cfe3a53c1af07678db242a4ca05fc1c9d2a2b63f91d4f42d249fa524d42543e99a858d89584b26ca0516364564d94426869fc0a848e810f0612b43a3b243485497ccad9c9b1dc0835a8ec90a935c767f2d3262d4a089d284d76fb1835d948dcbd1dc1c458f011455b91d3f8b296550c342169209b5196c7592f7)))))))
(br 83
(br 145
(k 8 11 0xa2a7aa8d242eb51344b7aa8632dccb88b9ed6422f2f51a1b643259e2c44f916cd6ccb410b1d6c88e85ea149546b66a221ccd948c90cd256cad996c34364516df97a196f2ca97adf97988cf1456cb6e57d51252bd29ad9cbd0c6cc367f19036a2c46b1d9a5148523a2368a0bd42d9446d14d72f1424e91a328a8b068b5288b27d0acd0c217b7f8c8204cec746a55b259597165514d74b0bdd5446d767616f46a87556c95d10ad9b2b365309)
(br 153
(br 142
(br 185
(k 7 12 0x304db112223185c9b28d18268a6c60adc13f47a8888ae4d99390c2e8434f98cd78b03502c9eda2cd1274f9adb35525a5e806a81588cbdfd2735d4468b35b34332e1634757cfe2c464a541b4d15892b9706cb46be254d1a8e9cf74d8953dd6f31)
(k 8 14 0xd93dc68b342349b3587c5c863b04bd297112632d348206be7b6cdc46c8d9a18851fe633d10a1ac7b2a885085a88d166b651a182304d3112142150d544d6d94d90c5e9b22389b19e869889b04e5d3dc4b4d22041150a40b1db2473594c3483252a69888955e84b9accd6c98c1b3273d91118ea899ad946858b04854d92d0b16090d66c441aea2bd3f86b1a2649b205058da4d294858a05b37122231c5ea15b33d19850d0d46a5c3659a1b4914086c9829b429ac234da3652e429eca61820ff0d66c44668609accd68b6460af4c63f1ca1ca4fca582334e52565a13f12a4335e2c5bcc44a95166c36220b1a888d5452d66a7c988d6589512ab1b66b45b25a5294943191a3dc49f2eb13fd443651a4aadd7a5b))
(br 134
(k 8 14 0x8524f8f0bd4692d274c78e7360b9c1d46cba516e0d968e9ebe9ba8f710d22fe5f245a2a100fe994f902c111abda8842b06fa43282afa4e26b5f1f8bed7c446cb27c798c429a726a42d7c7e272bed7c3057327c794c0f6d914d8e2229d648bd13ac923431cbd6c82a9ed939b25a9884db246491ac76cd96ea950a88952ac464e12b115b92d0ab9b26a2226ccd72e4d64f8f4f87f1721fd932d2be52d6e0ec9c9566b11a0864d0493a6a1d57249d92215b311036adf6e9bca6cacd17250a5af7)
(k 8 14 0x12d28562136c71a25d4d743286830113e27c9a8e6b13684f92b510cf9fd9a3352b272a2939654a98c4dd9a2f6a25f44892a51d3f63d4536254c12756e2046389a1b9ee4e09d4ad056524a7f319372eacd182638854684953f473fd443352a10acd2569a1474fb364b27219af162929c962671822373e7b0553464e2756e3351a6b09f3584f9fd9a3356219ab1ce9cc2524a4ab3510a48cf4d6588b9a7d9a0b74aa749ab046892acdce8cd423376f51c5958e1414e9a39731cea27b65be8b29ac68ac4ff5f141283974aadc16b754a95f0b9a76ea9516a27d82b1aec9e6311)))
(br 161
(br 33
(br 132
(k 8 12 0x8d1646b13608133b651a951a21fc8d6cb349e9299d866cb5294f4d24f57a1ad2f14acd16546a55b3c719a192cd9690a25ebd948326625a5a2bd9e869344a89ac60d73c9cbca09655e88164a541b51a2bf633f90acd6ce5cac98f149aca54294fe42b36ca23a66a144759aa51b26492d5055963a56022cb3b24aaa84ac0436a3ad1b9d642e59a255920d79f63d067b27169438bd14ac75a70660c2351dc1b46c75a6de14a872aa52b346c88d63a573e5a4cd12a6688d9dd7c66969b9c9c66b1a27b2d63ad36fe18c1cf4429b2cd1415a6fe477065b8d8bd0bd2654a4bc43af4cd42da40d4692d97ac71659e8856686498e811926d4ab672747)
(br 142
(k 7 10 0x14508d4fc80c9f1a4a49fc068acd18214593b06928516a5fd2760af45cece52cd61fc8d1552aa2d6211a10a8dc68852aa2d9a57c1b46b6888b34e5ca2abe1a55fcb89b2ca6dcd834a16e7679f8d11673f90a2a27f2167a6b0feb10b9d8cfe42b364ed91014c972515926c85873f4b08b26ac44ab374227eb10cfd1e828099b67e6367b68b1594d919fb399a8d87f18d174707f18ece5249566c04d32d)
(k 8 12 0xc7304a2b3460a145886319aa534cb44684b762529a48db294b4f446b3682d918257d7a27c4aa34408949b6ce255362966b2551b3f1594cc9db22549f01a6bec980d944399aa5d065b0d0c7515925054724aa2ca44a68b0166880d9c324cd34c9e760814eb050a32421c4053a95648a2b26ca69093a55923368e9f101b89470aa8b26ac65a1829fca496d1d7a10207f9b11b8f3f90b674bc2358e293272357a08440b3c39c9d92951920dac746b344592a0dad14686940ac5b319)))
(br 57
(k 8 13 0xbd16c2d8b55ec64938990da1b55fc7d961a16375524a09454d4c36f05f18436c9ece978d158d96322c48db34bf8c293dce3ad91199f8d92f6361656684f97b6997e5e125fd3f4642a2cd4bf2f09c78dbc26772911b6c81bfb3b4636d9b986c97a475a263edc9f8a0e4efeb78366bf29c792f46c5ec76e7970aaa7eb227e69b2a3aa0c9e133d24e25b6749e3218f410959690a6cc741ae4e4289524e6b6cc64318693659233413b65a31bb98cd0b4d9d829f13d335929527e9d8cd255b2d11823365a8ea321fc9ea6c26d2b971595fd2b2784b1cb701)
(br 49
(k 7 9 0x3646c97b090ff1d03f92ebd51e132f032a05b21d52e2369782fd9e96d912e3651abd3f9ac4f8609f51649c2dc26760553fa2e5a15a46a2c4fa3222c9f8e899869fdb2cd25a46484d1c6489166c04a092751e333b0b2a3b0164cb4d222cb55e864d9444d04468cd93c2432512468c909799cd2b540c645e89f091449036564c35b295)
(br 142
(k 7 10 0x12f1b08e5bcbe11c3648e8d9fa2c10a9533811cda8545c9c4589ea2caa0c1429ad36c70910b54acb4d22550a1ac9f6c88d2dd7b7316f9fa4e0d9489272350a6b25ec625c870854d837469ae361b2b111a244d92a9a44a82ab65625249fb659a6d458fc2153646f6e1b31b4b68e11a2f4ea2f50e35434be154348c742a6c2f6368d4b9b73063477f27085a4a5a2e73d5e86b6ce5e7e5b)
(k 8 13 0x12dc9d042542558e69b28d10d6c7a092d58a6c8d1920b6c9a38d9638a0a52b92b257e52bd1295ed1d1a17a2f4d945ca42f46ca2e53975b82fd242ea8717eca1b53ec906e33575aa9553688b1b2234b750a54bf4193c24468648dcb5163cbb671e4b501364b626a948b7236caa10c94acb416e6b33652d9368cd31d0151d8fafc3421c2d8ce5b91a692c86710e214ce2152e6923881214d62032d045e5d02d909fc065a0b1dbb2e816c906ea25a9a8a5e04d1b2b644689fc9c45e5c8f0119a9fca44b56297d1cda253b712d45e5c96a3747af8459b423516691026724aa2a5219c9d202699ff1c22cda21cd23391b49d362046910243b452914d4a6f6b7cff8e471b25e85b438651229540840b1cbd429ae9319)))))
(br 57
(br 185
(k 8 13 0x444f70c72d8a542c042832784831e024267a7f888504fe3dd6f090b780c473aa11410d242c042c6824f6a246d2735b663a534545b33d1352de029e84d53e9929b1da8cb45bcfc30eb1a88649a2872560327888d11454b52735b649385365b110d143c9c888c13464f9d2c893dac88b44d0a7e27f11688e4b735c06336701a851204d6d98e93d27abaa374147612304bd0c631cc94d8b12c8951444aa04d6d90d126a956c8c99f863a6cb7968c784cf6235509b6492f27aa0c9e1216736abf4153493d6c506365065b6f12760834a558f010b757ede0ceb7b441b15bdd65ebd8d8b79f81329563a6cb796cf6221a25e93d2f5b31b1365bcb43dd82648b55bcfe3a16cbd2ea9789558b663331)
(k 7 12 0x141939fca0a5eb7e0a84205426cd5425eb724449f1a4b73e7f675422c44b57b5125e96cd4b72a327aa86cadc6846c9b4ab352a32d13327b3c444a44bc6bd2945ba96f4b4dad9b3c644a8c966857cff394fe52192a17bc3418992f05421eeaa27acea846cd564e0d92ace42646db3aa280c9c06f6734887202d1a0a5eb7888ad86d2660294d9e333b))
(k 8 13 0x4ac44f70951f8d30112a849512ca4fb3495888d91253faf45e9b21fc7449cda2446e494ff1135e2c12b4d6c8c93352d17b290d6254721849aa836fba8951acdad98c866b64bd2025e93d3344f9adb3738e9510b33d0993f91a0fe23cf45ab653e2354134e5cc7516cd09e9a56a1045e8672eb3b5a91db29504ab653a27cda2446e4e469d9fc78f69f494fe6b88d9c11a3454acd07b64a56120468d53e0869f35b646c97a3f8e95126b3d0c1324fe0aad9688975e9ac325b29588d5407f2d6732912f3599a31202698897a59c5e87f4f951b2967979ac5e92764a544a932264fecd6c90125263602304cd3f92311172304b91832f3592a3259ad90956caf47f0d)))))
(br 77
(br 121
(k 0 0 0x0)
(br 153
(br 134
(k 7 11 0x88b64cf0b2a76221d5b2c91556c8a64b42dcc69d648476a24a4d918c8ac101ec0ed9afb1c2cb11306bdd35b229a446cb27c78b9b1c88b068e5f0b2c45554a58215f7b64cdcd74b0a8ca4a1129b282fb9abd82f7)
(br 136
(k 8 13 0x13ac70ea252c134537b2d2c32492b053e275a2b109d63a7e275a2950d131ceabe8cbb044acdc2752ac7a8860ac4609a34b9390c1a2750bf65a584eb252a6309d2452a6089522eb16883453b651a24f89f21ac42759218d9e95c59f4949a218e9d198c709d639ae7a1a29d58a843a8b29ae7a3443ad944f57568ad56224432e8564cb4c9b648099e648c914ac76ce445a84f575cba5d924b496b658e7316e9389d2459e504baac51706f4ec9c4eadd9233c9d13a6913ed900cc8e9d366823f63d752b31)
(k 8 14 0x2637f06b638b7b7cf4f7a08648d6973dd6246c9d3049ea1427d9268abc2a68a63982a18bc04549ee182f7948219627bca43deff311a212e0a6b1a3858d1e4e470a964854ac5826ba181529758e5e63810d180835d06aa5fc45ca8dfd63410d701a18953dc339ef7f035a5d627be5e63735794319758cc4648c94a9630196825d92a908d5bb443491a2347ec71825444fb064e9b871eeb6f5fc2bf432395f5bc7e3363d2c23a6e9395211a674dd270d632e35ba95a9768ac5b31d)))
(br 161
(br 33
(k 8 13 0x57b24a481325b63c26761a29745d5e31c3487f2bd92639ac608c142a1d3b2928a07d68983452d55e9683fc9d292d22a6362cf6b96d1e32b109dd1493a8a95548af5a813e8510aa92d84fa14ff6910a476de8b84e9654750b8393d15923451708eab383a2c9c25e85b496b476092746c9391b9ecb58f0127a5882541fd2eb154c6d3b0fea3840727974b89563cb4d20249acfb4508e6d5782391da59ac64a550acf28e638306c123a7b2723a97b1cd61fd2725b4728e3452e1a27f2064f1d588a0b1c938a0d6451e831b63c24938d14fd8e2cb276786324e8db468f1909faaa99638cf13f2764c352ad9)
(br 57
(k 6 10 0xd94ab1c6c9a2364c12dece3064e4fccfa4ed917f93c058e16e8ed9c9e91d36f096c93d80b1ede182b11a263b644bdb30d03aa26522dc475279eb1c976cc272e6b08ea12c79e823ad993b45627f)
(k 8 12 0x8ea5e5b8091d4ab1c1298495f5fe3bc76393f2964651dd7b4429a8ed2da37f9397b17b13d8094b6cc778ec7b78b123ad912f2c6524346396f096cdec4a67a3644bac63b1bcb9acb796f9685f1b258dfe4e1632d0c131e02255b309c986cd64346323663ab10c94a85f97c26f64042346cc77064b423a8963d96ff3d12a2d4d968ac637471b2366ea0da6ca75624646cc04428d98ecf44bac636cf080a556e193014bc24493a364f92ed964a568e47411e4e23a853652e11d64a156e04754c755e95678366fec911d57b3c3052e32f095bcbc6491d678d919e514d964c0428acf579b31d9ec6c5788ec04a6a3ad923acf938af8bd2cd663)))
(k 7 12 0x84b441ad8e192c7988c7978a2b242226198a1a218c9344d6c74ac041a24458f3d358ad861c8635c252ec9109b78aac34436135b218aacb50935b1d2ad913e09c44662974a835a7d824643ead4358ad99e4ed968ac48691d98a02f7))))
(br 153
(br 142
(k 8 12 0xc10a2b049bd9696af13760af4182915c973578c9968893a57af70aa38868a2552304cd888b4b045cb365a222910ce4bb0433912a95eac41537d16f27bfa6e045a2a2495c089ab043a52acd888852a25ba5421552c10e94ab3450d925485f1fb1e5b0117f2feb72cb27a8ab2545654d6be2eabf97e962340e75946adcb596bacc9eaa16e5ea141a5733a839b456e8d56862ea28d1024885bdd55124e5b17556686aadcd1b3508b9c5222451a750de3392e25cb72d8b725ee6855c839946b714ba8951428a6a874b3a4eb6505bd6551a19d3451372c6b5c9da90455e8551d5a2b7ac943a8d5512d9)
(br 136
(k 8 14 0xc11a24fa8231c46863b3682a10c7a0dd50a27268b1cc90c9a0a4e0c9ca8c91a4e9bad056e46b352a3066b0103252b5d0b73ac36ea3464a52ccd9a8639a39b4689a89a31cd37313264abd3e1235916e74b34c90689d5420246bac734c9c6686964add2b750cd134d150cd68216ecd089a5b04349120d21991c4a97c7ec728e9b84dcd2955bb26ca9d2ca9a80c727488b75951a7529674cd486a82b2a15720749a56e31d0a0bf4b3a4eb6544927283972a246af4c90488d365388694681a6ca712347e2fe1a6ca4d5514f9c417f168db9b1d2ad928e2f464a566e0d1afc94fe117c592a45e7b750756892b654951a0cd8ba866a09cb466acd2ea346cb3119a68843bf93913e68d94ea13ad14a868d254792e2e4eb1)
(k 8 13 0xe914594929468bfcb56250c66cb4f70beb70bfa859a9eb1e83010a2c6c669274d6e69d08d12b4166a146393d5159aa11929babc4689aa74af4f8c5b4682d980c5caf8a5aa6524e529183012ea24f7fa5b666a17517fa8d2db33505cd2db25eca431d8218f4b25431e9735297296c97bad46846b64a31296cb343189731d464a4545ad6ccd59a26b2725ab9d1e977f14ba68af94cdd3e1d228c5cd2ca5af4baaff356cd443652a7bcc4336be30663cfcbe18e7bd4474d0efe5fd6d57c62e9abfd466f29b287bae4648c93a5125ccb45f6fe2759a7babca58a2b3602324e91472f8d3b1d47bfd2d3a0bfd951ac1040dfd6ec97ba86830d)))
(br 81
(br 99
(k 8 12 0x23aa917f03aa34da5f50c241128d888c908d888b710d1b4be8d84a86529d09ddb8954d441b38958882aab63a21a8edad292be11b5f8c88d88a3b671195251a0ea554aa898e97f062844111b5f0c9448a1d242065a9fd7d2b191922343d91b5f4ac4422445a084a96d3e524565430bd7d1b09cbb64968d94b5920f6b7889432861f8be59d4396ade3a12a2fb24166e613f2da19c464902a9a386ca7c61cba1f5031dc1c0464a328484890224e4f0eab788dcc86866ade236321245a0864a242e6c98c827b3448a925f88a54f60ad6cc6450ac62b6530946911112d9192b71b28d12d3eaa63acf)
(k 8 13 0x2a4578fecd12d3f8595b25f4a952c91720be8dcbaf4057a3b3fc5c648d4a8a154b3c8e8fe60d3e678950d9b3a8e4045b16bbf91db3b67069f6682a311464aa9123a474216cab925706d95e881152b92f46f272e65cd4343480adb190c98099f09a383665b7344423abdaae0c255925ed1cbe2dad91656c8d9b6cb4a89475be5a2f67e5b13f4a5516cc345bc6ce1e5a2aa256bf6317a4a97c5b9cc4467864a54244b9a8af5b309cb858b3427c958890a21b7312b836cb242e6a222231427062e562bd12acf9ba5c2f45c952c98ebdc948958084eacaa1096a05731d7b84444e6220c63b6f4ac059a5e830b294291d3aae420572a908ec250abd6c82665a2eb012650aa9152891ca8888d042d943f36abc594da5f86a84214af808c98ea324b40373d8c592cd88a559eb7))
(br 121
(k 0 0 0x0)
(br 145
(k 7 12 0x12da8ac4369453361329066d150d0b2aa53b099487f109b1a97452137b67897a968d28b3f13217e7f1d16597866a35a3091454fe5ea5c35b2b7163c58d9067dd492ca717190cf3659b0d9f85d52fa8b6492ca613371b2296b7b6632594b7d2c5052d516de32e81296bdb2b64b2965668470cfc7ade5fa5ca613170a8e2d41091a5cc63af7)
(br 161
(br 57
(k 8 12 0x9ec24bf1731f2722e24e5ce8b014a61a5cd274b63b6725ebf82328edff3fb7638911a2d91295ea1c80adc4ee32466377b27a21b810e22761b65948c711db9a5b450a29c63a2361b6580cfece17b194f44644242519476d651484a3a8cd95a2d9068b04c78ec064f8312f6c89ec25a23652d1b31d03aa867a2860227b7f27a5f6cc242aa6d57e53c76384ee022544d672d16c8a2cfe53190d96fee62c419b9557c067e60d7f96c76cf6f12229841438954b89721e3a193099e886a84af13f8cac46093f31f458c897b0539868b4af45ecf52f84a26524b52724e16f735685ea373d44c742decd5691225c31c36c9ecf6524f514ac6431d42568b797856b1cbd0aad19e9172de97056a3682c74ac25b397)
(br 33
(br 141
(k 7 11 0x6686996b3c63a4ed90fe968a91b57a49db2b125219ac76cc2412a68d04b1ba894ac68a31c44aa464834b258e95b2c04254d2688b14b4d917a4c8bda298e0fe8d6c8c42d91f2231c4297a22eb96ca3413c639a60295b292d21452d7b2925ab10c79eb65131d)
(k 8 13 0xc78089ac054113158a031d26b19a3cb44a72e17aad2bab4dac66e5c66dfe8f09167808678cd33f67a3cb63215e44ca4a3c06136f1b223b45b78d92f96f08ecc6bf9763863e6d9714536652b7c64b79454398f1db3cfc476ce3348ea12b9d648ed9f2e4742be328ea559e5140af36d9d2b6580819ad9a0e5c9fa131d9e9095f4c8884e37165f31ab484f65b8d5a4bf731658096958dfe8f271599493d3664e4a6ce4a496c044a46888ed150e63c063367b783e92b3918e8ba4f1d063c04d94ac359e3649fca46c8b293daab664e3665b1d0c8927b3d45b23355959e53192525453d22e4b89563b35b309cbd8c2032d8e894b1f6f33e3247494a3b6f4393d167b6b64435b280919a695128b012cad98ee0ca6a82256ca2caa915ea2a563acf938514bf8f59c2ceaf8085955f0193b3e2f4b))
(br 49
(k 8 13 0x11933c1730d67838c349fabe57c75b2cd2528ecf4366de4f497bf8a0ca72e1b36f12fb7d9d978c85fedf0109727a89b7b64b9a5b670974f5b3978eadc4f71e17a5786ed9cb8cbb7f1d67c9c808cf4a50166c5c648af25c5fd2ec96c88eabd9e1f44295ecf095a48954284f9f55f012ca1fe2e5b91945d3f4bb659a23a8cb64cba3ab706ce5d6f0997dec6491923b01679b219301b38cf0854884a8a4c9f071da2c0433e8233e2e274855bb659a274a0b64688c91b3414ac044a97a406e6516ca504153bf44add176cc767b1b067d146c916caa0a1a132d912acf8e97b080deecb6714d2cb1d6c85797f60c7603831418c88cb7f678eb3e4e3645f0364be57c071eb3b3e2f4b)
(k 8 13 0x6cd8e136f25eb7b1d17068ac6323663a67a2e252a0a4e46c6c5bc93e0e3649d6fa59274fef71d24e5eede27b1b5ee8f09e391ca3a32595b223284ca48ca3ad9b7867adcd9b1c366125d50957d2e6785c9495f0f95f49c6fdb3190b13ec755e4a4d90976cc2433425edf756cc671e47b1808f659fb645059acf067a5219ad9aa91e7f1d22e33e4e0d923ab131ea228a92a5e52479fc6431ea12bd3a0bc2dcb65791c11d8e5bcfdb309bd8284af9ea7463b649388725ce221c5ea5d1a1a2cf3648f1d06cd059a08d36a5d63198de5c5a52da3a4e21347b784767ad931c2b2cd80b3c8ca12474a8c655eaf86ca5319129c2c271e4359f97b182be830d22f1928f2735f09bd85d501535a327a593d2529d22e63b64595292cb4112ab13896546c042a89506968a5ce252458af48bb651b1d0d15899763a4e1b491a3c66377f))))
(br 177
(br 49
(k 8 15 0x68c443043fb34fa68860a14649652df2f60c445b8b2c258f5550d4baf51329145348c13350a14566c5c5fc8ca3b67a2adede15e15e6d1a29160c9c64a5ca2adf07011925e972b998b63cb288d216aa279389cb362e2ca476aa406ce895b8368fe4363a0912faf4254be430754aabc8f2711947488a13559ba5c4644b9a6ca2a65eb7c18a8a5a5f19b1d4241b8be21365c384bb46aa2228e911474fe89b3adc254be232951359ce8585b3c5ede13ead0912f96e4352eb90d1888850b75e92768d5446d1293d9e3b3d22e435114b8578dc4895f27222975e83745c8ca229764a572ed90d925c6c893c755e91688468a896e85c5889b3c755220291088b5f6fcba5c2450a112858eacea99e91723454a5d9a15f171930d122549a21228564c74669222bdb3114ab3c8ea02aa854abe1af7)
(k 8 12 0x2158e162af68c0480bdc06d5797ab124e4b527568a8cf512d98e8f718e2dda26692ad98484f52f44ca41b4aa4aac4448cbb1d3749d2ad988d544bd1219a49eff5b11a93e0e022245457a66a55b27bc3411d6ccd46a0cd5151ad9228aa22f01132364db191294b45367b276cc755a2441b56329102639a3013dcfa31c46af44a6322228dd09b4af1195e85e9fee612960af4a2b651b1d1ca609a2994491128b1d11d688ab3519a8d0d95e98f271810dad16c85059a4458f3f1b257b4603194ad9c18f178083252b0103ab1c95a0b64f728a9289957c9798f2cb5f9eadf5e334afcf6ab29848182754693b2909491cdab10856392b018889d11a97b640eac7428c74ac0464bde1aa1))
(k 8 14 0x4b62224e38abcbd17b1126219c0fc71cba1ecf19a8ac44744ac46a247511c38cbc6511b79a525ac70b5d96ce8ea22b12cf3d93844af4aa833d46ced11559a91245c674ac4436351b3c6636284b5cbc222c7aacf443632324e215f33b1d1a9584b64b390a043c76a3674de8a31c5167e2c64f671454d44f8978ed47664febe30488b1e4e710d160a346c8a29b28d6898eb7c191723627cc73464f7f11145f3a3361b37ad8a2b442fcfc46e2ea112a9fcc4c0a362de7f67b7c042830d4758214150add92f7))))))))))
(br 116
(k 0 0 0x0)
(br 104
(br 134
(br 108
(br 90
(k 7 13 0x2344689fa366626e5f4791d27c4fc8e14d21dccce8d41813f3a9b63a4fa0c1d43acce3a8f20c844cc7f1c63a4f8b914b027a58ce2e23a5ca34cf3302627f1b9d63a3da0d1e20333026e43909cee651e8626f219999c4449aa9a8d0eb1d99add3618ca1a66430bd14b29c767e236464842c9514fd2e665b159568c12be546668d9a85f1a57a2669f0d28388e3d4e7907b4192e0ea40c744b8973a9ed1ecd)
(br 154
(k 8 13 0x33d2349ca1a626795191c3c1d53e5d63a11e2465141a7c60a631d5e84db1d3a0c129ccc24e5399a6c4cd2e42646a7468c11837518e60a7c98c74938555384ccf65d1d58e9d2ea48c974f9194c5238eaf44ceb60a7332674d56d2e1433360a468d35d2c27d32425758e823a5f2eb1d3a2aa6b262795e899a137305d4ed64b9884a3a3d23b755b97a351273270f67a465546cf42654e5a54b14e29e621ac4ca9d830fa188ea9e472f06b29ec629e8652e6608bcce967bad856c2646cd)
(br 162
(k 7 12 0x48c536e68346832aab1d2f48321040519a5b063a0caaaa331d5680b739c864617e9631ceb4d296212a5ade471d46897a43230d2304aa2dc4491a5f2289125ceb4b5e9ac50ad2247693a838c8d7a4642b49953c8e3acd)
(br 170
(k 8 11 0x1326b13f48e3aad09fa4694e5491c7532cd10620cce48eb29794344448d4f593c85cb04a5cfc19e5220eb35b16f2335a342350629cad586461e414543a59ad82bd26607346c84cd0cd99e6ca22f439a352f17acd339273352fa199418e832b457d27569064249c46ccc5685f2b288ae51a9b0b75e8b9c755a833c82e63aad0f252d8e093d36b2889e5728d12e49c97a5a46bd358bd2b691ca42e6ea91c759a75)
(k 8 12 0x3349729a48563aca3431c99b34f624329106a1d651b9b14d3cb224fc0f333a6e46964fe331d1473066ba1cbc9089d2329091998ab450f229b95191b363a2424fc55a59828d2622ea8d52d6ead15a2674bada7e1a646cd948419ad294bc20652cd08d33c857a31c90890d745527ea5a47914663aad063a0e422973307fa5a668f3c8792a4a5b1c0db172de96b935a343c80be4fab46e5b9e5062432324e4bd2cd6bd11d12e48d0651c88a895329b4b34eb65)))))
(br 136
(k 8 12 0x27f0125227341809394f54e2529ed345a8cd4be53692032731d8ca595b9782947ea733e422d301242cf9384059b1d25e46da432b1c0fd4e67c8457424a7121e244624f1d4bd5eb59f852eb631c9ba8e21ad67f010b59fb3ee619ab48cd6391956c93a9ccf5acfc3a94a3f98e56cbd2ba2313749eb667abd6b39b1a0c4756a1e43d8b78ed7e42175adce44fc9e6794f21127219252cb366e16f5f16b2114a18ea929eca08354a766acda08c11a55aa6a12ea923ab5bac040f7b55a866eb6cd14d337313cad6ea0f35f15f3cdd56516a1459b3560a9c5b6ca3066a053d7c663f6385951dba9d43352f351364c4eab53c8536b69ac5d27060aa732bc88d28f41b4dcc5292751e6a3f2fa769733)
(br 94
(k 8 13 0x26621ad5068718db29ac496862371eb28fe17c919c67a2fe234bf4b9992f29643a3456e1f65067b388d8be3c14a472e8ce49c21a1c9187f5299f06564b9c5c4699eb659573a3cf4a8a72669514e4a54c6973341a74a588694a4652e6652ca51094654b3fd0d234cc7e1826695f2131d9ed0c2d327a5cccb625f4325e832865652191c74487128e88d2f264c747e2428d26a9f1931d2dccf0210c486bf2334f3314a486462a218341da6127fa1937052da6a34b998fc4a6862d2c19996eca50c19d43b292121d1b5f02dc8d5aa1d122e54a83097a188d28765af8989445aa242d4cda1a95073d1924d4cd8784facb27a5ccf1ea7)
(k 8 13 0x1068d3242ff431ccda3243f41a9c438c74699a3248d14b8b93d1fd053b332421354694b895067acf1221546d4682f8669eccc3249a23523067332f9ac6390915b4564a0d3a05d84cf4459379188d336a599c859e212c90aa2456e0c9489834343a944885d63a34cd53d940ba8346842506756489ad441529adfe964d67b4199854a133d67dcc1233d4182dd06875a86b20420d527509712f1e536896494125c4dcfc2dd064dd6ceab528645d276066613d3d49c08e715a9330e34716b6743a2506a5808b567897974a18750c74b999e480897998245334dc95926b13d1b43390eb5218711631154a64cf4b3acb29ad838ace9b85d9edce8e1e43ab243a9933d14acd999330ce7967a0d3aaf))))
(br 136
(br 153
(br 142
(k 7 11 0x13149458d752114a13fbcb34645799fa5535359352424d59aa529a26e7eb5478acad4548af3a94a2a4b75add6634105b6ff75a68306ca28e60e4ca3a4f4dbae2cfa0afa6d1ca6c9d1e3055d0d3d756ba50aedec2dafa4f4d95bd7f4e1825aa6c5296aa9a3dd6634b046d359a5285849b5a94b16a83c5dd4fa5345a99a15f29ad5373f29a2ea60d353f2de2c33eea57c430ce7e495824fc4f5b34d57ebd1f37)
(k 8 12 0x9f2c3651275b6ea5d53e2bca70d69db2d2c2548f6c84a9ac47b655211f7580d04588af9d4b546822f414de9b6d2729f85e6eb4da0acb5f66cf4337753045b5829f2c69622f3d097adac4d7a84608a69174b850e6d4b7516d53b06963044a944538cbb04d76f18dad8b147c5e837966849ef34b29a1f6d22975bce858c9ca0991a594bc0c5f5e8f5acd4878b51830f16a668cd14f2da34b1c188d2c467962332bf5f37478a50b12b2a79bb354325))
(br 65
(br 185
(k 7 11 0x294cf0954f5b31b1b229a9fa367abd2422757a2c651d3d407033f5548f5ac944e9093fa42242a509fcc4f2bd6c94152d930d998c6d2113d5387d8099112b5d1a59e4f447c85b33f5ac744fd8e3264d6967b294a6a7f3d538a6c6c4647d5a8591194a9ad8f3f80823eb6a529611e65ae95f9ecfc59e3657d199fd35b2cd)
(k 8 12 0x4844853f928fab514b9f8a152b34438a6a7f3d5e84eaf44fc8f11ad64a404a5d9429cda52ecb3f16aa566a3427b0f5a54a0b58cc967f2f2be5555f8d85a94b52b664e0b529ebf3d19a2558e232432bd6b010ca11d4a0864731c4649d5ed99f9211b23664e1e6129d12149f2631cafa5ad59f1d1b2202366aa1fccf3e843a94cf47ad66a27e47ad64a1028dc049f89c94b679a88f28367a6b659a2ba8727ec71099282d6ba8731d3b2909fb1e3a46c9fd756a2dc4ab1ca68b50d6c79fd751b66c0427d7a0f218e9d35cfe3a4dcc70d6b766b6418e9d8e84764e1556e955ab3c46274cd10166da49493f11f5b80834a547d67ad45e85bd359a26e9396f3f8eb655f63))
(k 8 12 0x4046c8d94ec74aa9751b31b9a869242d98ead4304fe6c8d95e8b126b1b4fc125b3c067f19669ac19a592369399e6a4c54d8e92123a24acd8ccfc9293f8ec9e8e4744945ac767f67808a0c6c2dd42a6c842d63a2d56f3f9ea9c9f97a4e53f0256cf019fc650f669352129fcf48e93fb3c045566a59d55948b74d67b8f0bd9a9274264a26ab12334166ced4e19ad947429ad9669fc4ab3c6084bca4a5b657a5a46c893d2f074d669ac26b6f6ca029e8d92bf0193833b661208f5acd487a1325127a686ca4f4d478c1536cecdc794d9da9cc763)))
(br 128
(br 108
(k 8 13 0x10643f26cf13347a335b1430d28f10fb4d054a234a5a291b28a5952a8d05391f418da42a5a6b3420d4d66852d341ccb36301bd4bb9dd67e1d446a969a2d6242b5c4838dceeb3f14b4d2ca0ece1674ce96c12322ea7529a51535b1d9e96ad145b59194ceea119569d69acd358a911caf24e8b95e12e6b334c76313f5a8b53355f334793f1459fb348d84cd9aa5a6d0426efe9e8a6846d967ea7b3a2e0c1acd141e46b6788f33cdfa9e7f6593d2e871d)
(k 8 12 0x143679199fd144191e4be86a52428e94d4a853cfd4d296538c13fa3d4a4cc0d7634cd1f9d2977927f43a2b34a196321343569671ac4648e1ace76314587d0d9a2d435b341826b14d8ca1ea766d0cb73b10e9088ea191e29211c9b326e73f07164a9a9399e184c147a963a474999f42c6d29fd0c51e8623b8199a3c678790a59f99e4725e4fd0c8f929211432325bd9e4a1e421a1ce33f8ea0d6a043a3d0c8e8ea25d633311754a4e49d17a187129850e9b1d3196323a58d0e3258ca6d0ca688be3e8b33a09ac2a652254a91c63a2a69a0873aaa4b73d9274f4476669d52a0d9aaf))
(br 132
(br 94
(k 8 12 0x334b951e86d92624c68e91ac424b4712ad98c86cc646c865eb297b498ec6131a3898983356cc644f64f4ba189745c9a8cba5cb792ca48e88b96f794bc5ba2f439ab66466b24a14ab7b288d45c9a94792e74339431f89b8fc679286726f2f27cbb3d4e80caa562491a7e6a5d11a9aa3aad6ca0c1965219cc5d66d227c6b162ce8819da848e858a866e4c44b9636949e3373399252240d33d50a948e98b9293726ab2a3b4b9e866994a56cdcd064e43351b250334ce676b28d9281638733907659aca48e9594c4a4cbe6ad9918d94f48c92591891c74988c18c91d91cd5b20b192c8e5224a5954b69097294b657e630f9ee5c2cb3f6c8b4c3d4b9ec9c305318cd1e86a7)
(k 8 12 0x2b28f24658d0c50d63491232466d58846a0d9ea112f9499e50d493494323d5e03fb267aa7242cf50a9458a7a50ccf5282eb3c9e90649e869188367a755e2c448d8f8924e50e5ec123251f2664c2dd93baa0d9e07512eb1a1d567e5142c6875506b4695909735cbe6a484b1aade646ad106cda5e48ca5d0c8f2ea95b31d08d17c839495e4a49e84de53252eaa1cd6766914a51d6594a854e2d29f9ac8b8d25782854e6d9fd0c2851a24b3b2be6a035554c79ccd4b7b0ebd98f25a8c8d624a4b2a94554e25555a2b50600e28d32e76876502354f972b6875591c745694a20eb6554a1aaaad91cd5b2cd))
(k 8 11 0xcf4c42ea8d4a96958ce43da8e5b85b131b7dcd4f1b2626089792a58d8c97b0458a5f239c8ad56cc18daf4569394fc9cc8e8258d391393dd6caa9632bedf239a93f0a950e7e9a9d45392e97af4a189aae44f94133a54d6246672aa4ad0d4e12a46f8fad16aa589563d05068da6b341433c93b99b29633356a2aab2d0d8204356815b91b2d9e97436785ca3ca49726b16aa70d6a488f5c9bf60c9f5142048fb98792dad54e53145a1832b34a588d97966aa3345b94b10d4f5535c8c2f6aa50d6a358590db4328a5ad344df062dcc7b785a9b54f7566a0e7f1d)))))
(br 128
(br 83
(br 153
(k 8 13 0x5085452a2a2951fc750d0b72dad6222627904aa5cf21fcdaad0690d2c73c94336a9413fc4c4536544434d35f5067a2227f26e969d21a12b5f988715b4b72dad65ac91421fd920e2142333fb1c544429fd8e97b488d0c7d0d2d878c7256234109f256a25e56e12ac996c769a088d058ea19c44aa344aade7ecd043a5b1252e3a7290d04461b4bcd9ec1e6961372196c745aac58e2235110da5cd41fc7b87e5c8790d4d6972704d65aad0c6444fecd3485465b314291150dcc28f6d968a3947a19fd9a5b4fb044843252b0f09e9e5214f83da6d2ab59684b736236829527d9a16a0c9988b69e582b5a88854fd9a9f14a1ac52aa23f4db1e3a1926094d4d71e9f0b533498a56229ae6c35a423252b8919aaf8cd9b8b53349a96b51a5c761ad9)
(br 161
(br 108
(k 8 11 0x98c3c638a53c8a59e88da7e11d12c94a8609e464a556b2d27ea58c90a564a2cc79e89ab049f842cfc7ec726a63ab4d600dcc6b99fad41f8c929696ae49a88d2c96d4a8b14a29452d4536c73cc74649454d55a26ab94694b10a9ac3e5e43ca293ac921f2f04fb06ce63d2cd6262c921487a5b351594bd921679fd2e3ab53c8c70e64d86d19e16731cfecb5f34b252b0d29a2148d10b4d11622e5a10b652d6965148ca147e2d6e73f8e94d16a1a52acf0953887913a4aa2cc613eb541cfd9229a4b67f1d0fec716511ba6d04c646a554acd)
(k 8 13 0x3c8674112b1d5289f4348ea1b310958ecfd6b2d28a9d84768a92a7436a4a2e6c73a88ea744ec3c1e4be1e4a639b1d2aad21a22cc73c8319e52aa5969a442496a761aa112f29696c754a1b50f5682b4d2530b196dcc9792d5a96d8e4b496a1423b4b086b19683aa1c348e6b142ab42c65a2c51d42ad53e4bc21d2c52ca6a1165a5cb61ac121e49612324b1294529734d24a4fb065a21ec122ca6a5446e8a2c51d4f8a527eb16389fb1c638c732d9525ae892a7ec986867d341cd8f3f4acb452e3a23b3f1934d4a8b2c754a31c8b3056904ad66333fa2d24d219ca6c6c18e69b28c74186d8ccfc1b516b9212638c72326d9f99eb11190a68c9b42196d1623a10e32470867f4fb050a1624709f609fc31d4a710ca1664a4a867b24b114b2723827f1b45ac463a94e209f99e6d8da2c954694c9f845b248d6788b52a0d42cd))
(br 65
(k 8 13 0x56b34508cd34b2414acda6a6a19b9352c810a54459a8bb28894fb6408586ae5b252ce51199f88ea359e52a2d9a52c8119a9289098d4a8b648fc2357266992408c9222cd459ca21427ea5c764ecd14a3664ec90174fea564842cfc9290acf0d948a1a2c942a566a2ce51fd8c64898ad43655a3656ac92323d80dc630b56c992479383718c8d8b52843e2191e326d9fb353e0ea6c96ac90429a5225088cab49d28592cd639cb73)
(k 8 12 0x52cc1334db0d097a949787952c358214a8b2559a3f096c34f228aa6a752a22d8209fa5b252947e11e979da2c49d4543d9295669a41663a474a29942c91ea5668b511a11d6564b352a09d60cd49516a2d460cd4da334c94ae3e1ad912a929822329516e59e328b6696705aac65a262ad1628ea62b54f9cac118e27cc757cfe5b8952d2b109f2565a18c9531e7f118cb341b2ad3346cad53e2943a9a488a42b51432508cde52ecd638476633d444988b588a6c3665a9fc641994236f75bc8a10dc5a91ece2d663274ab26e673))))
(br 92
(br 65
(br 108
(k 8 15 0x2352acf4c44c56a52c744ce9a98846c3d9f0d0fe10c6b0869f163549314f9fece0fe469b42970699e3d1e23486a046694a0a3969fd6aa9052e23479694b869319aa54be4c40474bb291b2d4a5b9c7426b5b04aa36a34da5c362e266af4b44451d54823d9a431ad1a23aa9ba886d8eca2344b51a951537504451dc190d53652fcfc4744aa361a8925a2a63aa59b8dc2352a08894167a352ab596823ecb112824465a16521a569a8d6680694acb6cb112424fd4d33d2a8d86840ad44350a528fc1ae7e4092133553738e99c5299a2943a8753db35520fcad43442b3516b7)
(k 8 11 0x3f9b48552827cfe16e9542cb55a43485136af5ab24254d624a6b24a49652af133928eb11548751ad6e06735a3427d0e1948d358eaa91ee7f125548a921cb73a82852a8d26658cce43aa462e66b7359ee9a102a92dc548a92f85bcce2242899aa42a50e6d579d42de6629b214cc8a152872dec6137928eaa914288a34da146950da51a671112a11a9554a84be6b9f87f1168d05e22cfe10a8b04867e4357a551b670fe4751b272c62227f2428145add9ecd))
(br 77
(k 7 10 0x14b092d4548ad2d53ec112a1934acb496a5e8e5b9414343cc764ed908717588c76960667f549ca2b43fad53e034a54f242cb410e7b4fad59212e4f8975acb42d5522d53f1d0624ce235894ba56229a94b8ec35b333)
(br 71
(br 81
(k 6 8 0x29a6d2d5251098b896d0d2e6310a22d4a2056a7f04fad65a27e1a14aa91fe3ad911d1390e31e5f9f8630d6a90d95a90aa69fd2ecd)
(br 153
(k 7 10 0x6694c21a9bd2d8253492b059b1110d4dd21608928a69766cb41d88129486112431474dcce2552e534683363b9731b6412ad90dacd4686ca54a60d6c125aa0b345ab64c6af21a96858abd111ef2d14b318a69691749c4694e234166866cb50d11a29acda0c5c9ea6aa0c9db245d271fd938f)
(k 8 13 0x16aa914b6c86cc355a6b06d1ac4465a26b2d86b3db29519e10c25682cf1825059e67938465827f0d9446824242e0db41c7b3e2e1ac2d5527f08dc7811d7cfe63e2ecf4bb34f710a968955a99a13f30527669ac335023652acf468d912ab5162cd0856c83656acd4094aa92962972d4f94b5492d2da852bd9a11dc992e23b6593e0c4651db3a4e8bb3cacd1db28d102548cd9d893a4acd968b53345490d36a34175522dc75b27f2185a94ad914b6c95a6b0855a90d6ca544b63a596821833b1823659e278b8a3d34a3b04938d98bb3cce18f678c7cb496d7cff97237474bb34c743)))
(k 8 13 0x36a5b730da88a5b2514b99843ccc3394cda8522223a6269b335950a19f43297339ab645b85967f1126e27f119698c536864d6668d6ca544750a12e631fc42499a152ab796834a7d8225499a341d53f1d6cab49bb9445cafbd9b250467c5cf74886d19f17468953949286ca352b8b4352e22e4fcc10cecfb3a344aadc3f857ca46cc755225b252d222ecf6cd951a430a6d0496c76ea4b4852be4a4b54108da154b67c5cb722e46e8e97b298e860b73cc343f84aa3b793dd344444463b4d2a3814aa5c24b11cda3ac113e4449292b1d0754ad055225b254690c13fbccdd2e4f8888594ba556e530bad2c5bcb63a117bfd353fa098e662a44b4d32521445cb73d8a9544447032d4bd3431823b274a97c6e18ca94b8474b0c452a5f5bcfd46cd))))
(br 86
(br 108
(br 65
(k 7 11 0x2425b84668e9391d2a11d3e1b44d8cc1e50a39d9c52a425ba2e3a26c4262f430989fc6e23c9cb786b2421a4669a473689567823227e4e4736cfccf8e8b704891e4e9552b344fa825148cd349f89fc649b4acb44f822ebe65256cb0d6489fd0d350fe6513646c7934a163a0f30d09f5065a990d2a289fc669a1d433c34cfe324da565a0bed693f22d949f86b26e6c7)
(k 8 11 0x127254c72841fc219e5930d10fa0a3a5094b0b526f758ec849586ccc53d8e24e9f23a17e1ac73c84bb243261ac74ad0c4858212a4fc359224f912824fd0ca0a959a13d968cf2959b430fea4a8e7619a7f0fe3c92a10d8210a5aa559e27c6794b414759b4311a3fa8c468f25e3263a23a11a691166a0869709adce3a733ab0425ceacd4f89722e4dc348cb352a21b73143b293fa289f0ff41a68751368ca565a0ff45112750d21e5369586b24219460794bade6617c2dc7f27e3fa468651d9c7e286b72867f11c758e6b))
(br 102
(br 65
(k 7 10 0x49d194a9ac50c8e3f9b4728c9145b1c752acf2943c80752acf294d25051d29463b3c2559e529a5932d19e5284706b23b1c3fd34a518ecf64a1433d9252867b263219ec9294e219ec9109368e534a94fea1)
(k 8 13 0x28e67a8c2837b1b8a2ad28521a6610a438c91c4083ad0d3333cd251c6726647143a3a6675008e6134d96c62da3484765a1b3d0a630814282050a63a188150666034b3e4e8122d467f0256bf656490fa0860a7c9f99ec72563a12acf1031d286928b73a83528c51cfc518f2cf4ab2425d3e0ca3acfd8eb117b28f1619295afcec4a51d13e40d94ca33c4b87167c740d53d28d2e67b252a72d24d228631c67a54d2c90a1a5ca691950d2e67a55925342dca3b190f29b1b2932da1b3d0341031b3cc134811a5c1a41a4c73f4b8318e34367a55924fd031d0a367853c2991e869763ac50a0711fe8281027d83433fa32c9071368c718ea367ac5426b))
(br 100
(br 150
(k 8 14 0xcf34a8c10a439391c0d2a3a5e869398c409167f18e428c758c428506e69763ccd6e5353f2fe63d8c9f975a6a8e3213f4ba549f8e23f96f6719f4cd2b4710a5b8fe0e25bdfc429cc2de3a5f10aa28a3cc54dba9a7021c4b7b58c1d9e7ec7a19ac5aa824f84ea563a18e6d0a586a134127d4207f3694147512732950a2be9393e7f05ba24cf4aa140862c647679b4794a90a119368f2952149f9cc1e6cb43b9b1cd28319e07f2f87f296c767d743f24e4342df5fa3cc67a73b9849c42b3d2b7514ab288494b694c6824f93f2beb2cc52b3d52e862dca504363b043492127e6b229312833d4aa5e669b)
(k 7 13 0x9d3048d93a60df4b7212908a3c5abf3b242162c1146564a541c86ca2d31b19f3f08a36b0459d43c0847e7420e4e8cd9d43cc8466ce49d19a1e46bb4504fa0ee651c84a2a4223d17498ea1459460a7c8b9089d19f0940836cbc60a7c29414a833f9b6120daa0d153a25e4fa6d83731163687360d961aa1))
(k 7 13 0x35a3483011a434fa1c45ac6865252d9981cd4259d3724f3308711db39fe5a49e1f4334a7c08e388e765429420999a4ff1d0d2219699987f25ce6b196b1c4d53352d1ae5358425430d4652d058c9c96d1d3e12d34c74a5a958f4309f13e8d5082c6d27913f4996ccd36c1))))
(k 8 13 0x8b1336392ac911a0be952658e52c52835a349aa7e96294535454d51b4b19ccc5289b97921969cd822a52f032d365ea0d145189fa0e5f2511621c7f22d821c47f36a940bed9389335b87b0bea30da8354a55930d0a0add064354b60b9425aa0a14b1938d91621796c184b14694e6606ecf5189388d8ccfcc10af21f6346e2e11c589c58ecf046d34da4dcb13d91123492a7d8218271234a73308d4a831ce246cfcda07f43a7d8273067a050a4a88b95ecf1b8548e2b3b3c5f63a8cd619f1129519222529c41ad0213a813daa43393a01ba153e473dc7b08ecf30a349f8fe0953daa50e2944666ea3e8c92c24185160fe6d4fa148ec91415486b0ff4d368d95059e0229aecaa9039d04d62a47fa69b411e82cfb9b1d06cd))))
(br 134
(br 92
(br 108
(br 65
(br 83
(k 6 10 0x358f248d9b350a12e99a458712257a85091468f266848ec6489ac1457a7913ecd9a835a3444af50a0aa813356b8f)
(k 8 15 0x27ab2a14348f2b514653496cc6e74729a98857aa34da5ccc9e9652352acf0be4b6ce11198cb68e52cc0b1f0fad8ad9512be9b4b999332321ad1a234b2aa49998cbf3f09f5e87f2a63a1ac5495e9546a2442a420afaf90e7f239b93116b2fafea1d1cb295926ab2d2e235b111b188f0ad256ca5f9f91144e0c60ece307673f852e7e95096cfd2a4312a12b83111b2e9ec75b18369c87472f8fcb380551b4bf4bb2d34a5844697652fcff0614da8d2e678f1633f91e4fc5ecc55a0a5dfcf7514c466a8e29765c1cfe2373938dc2557a0cf88a544650a2232d4ad94d212a810691752b113d89a8a92b50a6b1116b56a07122d950b2105935965173a695e8105f9fc448695468cd19a4528e678b399a6d2f6e6850219e481236e6b58e99c4684688d2a9fc469466b9a84597a56d9499c748d3a82eaf47b08a569b445b3d0ab7))
(br 83
(k 8 12 0x4b47f3343599aac88d96cd44687f3c99a1114699a6d9a89f3356b8f10225d7a0d3290429ac4d52279c0a34da24f4b167a5d963a06090b67a59ac1028db69754d44fad4d279334862f484cd44699ab531d0c22d1a31e8d4089acbd7a13521e6b135489e70290a34da0d2852dc334a8a350b658e8851514870e2428d349e445b348e935c3d2c25c8d30f4b9a8a8a350a6b2188d2f45e9164694b2aa5b352a266ad4c72317a2428d10abd24281218a5cd48ead4c64d4cd0bda8a238926a2a260c9e9765c788d16d1a4f2b512d1e53d0b78ec851a669b442af4b733)
(br 53
(k 8 13 0x16ec114b60d351136a3446a46bd0d22e87f244815e8795695116ead92745e674b24621f2336cbd1a2f42a6be18343183233694b99a34aa1513c9828d22cd4484f20ce916682fa3c0c71d2fa44a1a257a2466752c06b4d48822f4da5cce227916e33aa51a750b719cf6678669d44866616f238c82ca3c972666729a34da0f31d14ba18672de461652dccec152e668d4081fc7e9381fe87658b96e89091a896e975ea145d6a250a4248c553066312e8d5e9830c64b552c1a8c33604d9e4ce54d36ca8d9b89bcfe5b3388891cdc51a6727246ad99e536671711a28d3388a5e6a95)
(k 8 14 0x1fd475a97b33c3392e43469e44ba6a950851a514d1ab7a5819d0a3ca34349114766e93ad642097a8cd41652e4fc17d1b3733c452b3310a1fccf66888b3d2a233274b446a3acf25a3f866c759e63147ba8a5d95513051a3074b8e90e862971714b88c9c568813ca6c2e8544a6c446f4b25b213c94d52c88cd52a8d0558ba9618213cf32726ca94f840ad43ca6c5aaa63a305511358ba9b1105462f1127cf452ea21ec7517e229505f2535157e6e52e4f214690c908674d52a45c976698c93810d1a793384a99b974b98929727056e2365a5c5f1e4844d68e8bcb44462e3631193d2c13d2551b4da888514db2a562337b98ce6625c224759983725cff6527c2d5122d41024331953334bc75468f))))
(k 8 13 0xa10a53caf4cf15e5048e8a1a0dcc94a9620450a968365998594d28ea0c96933a5add92e502cb4135b06664189728e9392e2ce8bd06c615e63bdd0c84a42349350b740a16825963b23222205732864ca672d11767e6711a0893a6f338e92310a32623a1242af93f484da4858399db48887f28263429a6ca8f1191fd43c984a8fe21e4c8e8fe8b1514d68363b39654764e266950fe8b5ba0d9e25a4312d21c8c218c733125888889b4284dacf4186d2f49fd952da1864834a14da4857b65918fcb2a5a608c10c14f97a4445edb486444c61d1113066a3896e53998c388590d949ecb6465b05bca4cfa84a0aca419651829fd066711369330d626a9395667110aaa14f835c8c90a5e975ee3d4ecd))
(br 108
(br 185
(k 8 14 0x5509e2198e3a4cd5b5e97c49e660febd51cdc2f4c9b28cd4f91a9524e58e46475354cc4c6869a8b731e8b651639192f234e75b2f817a5f469144b8be7517a852463993d51447cb8b1c8c17a8d229ccbf5b1594d69652c859e8998bd8edac63a2dfce24bc909831d18266a7c18273c184b8e7213a81cd2f215b88c96f45183352faf66e13f2388d9084f37e5f389d44695f5e931648649a59f671924fb352a6b0be099638791c593914a95b2548ec866612ec908d90b04e69b0ac927b5a7ec76485f27e915e85184a97d6730d84918bd39c8498817cf251b1c6392790a55925155928627f4346723315ed94d20ea39af4263271b93319a4323b249f83acc489bfacec74f896890a56aa9a85167f21a6b1c224d23086b488424e6890c25f90af51a091669926d05f22522988bad7d2790af63a83)
(br 199
(k 8 13 0x16b2114b64841b24d3650b526a99286c953cbc1a4714851a1c49966899c8425ce2026c629735cc44d8a5d664f2134d9438ab653cbd92950735388917c998fe91418449c5213049985ba676b0e38535921287312633353853c9c48adc4b54b359478512a6741d94d21823897c2ce953594f5f2433305f309239086b48a0d1a12a2347353dd65ebd095a1866e5d2e26656ce69099260c3c306c64c4c1a1d9c36a42cd5384cefe3348e8313364912951823061e66a9e4e9f)
(br 17
(k 8 14 0x33c969474711a4863a6b0f257d6319f6716e6397c2dc97a194525cb79199e2dcc7c1dfcd67130a464e22dd1791d6ca18cf4d8bd131cba5c5c4e298c5c19b5f51838a6365a1b1cd6952b296a861547f04ed3531bfd1c8e8c6cd1125fd5b2faf4255925e99a479391d27c44851d1d5b98af4cf8b9210fe8b5b8a2c848b84499f5f19f35ac8610aa067914d65f51a84aca5321c4a344484351c91d6f1259c60c50d36cebfc9f7e9f0794fd0a09528ef2690e298e157a24f552543292a69065c29634fd9e456489f984a28146452f9acaaa10a2a2ab32146d94a18cf042d66bf8390c758e83)
(k 8 12 0x14b12e43efea590cc1a9665d3721c8c1a52a4689ba5c3352a471985f09534a5cb731ccc1974bd0d9259c9397d7a17c4ce627163a8c0e2434a89b9e43491a8ec86669b10f4feca2ce7fa589fd95160d238d84474d3310792563221ec99a663650859fca48610a23a7145b344588b3697c64a3a334b2a2ebe639183499c4491a5f12e338cc254e25b89719cd26399a9c99ab626639a3497b252a2142dd7a11b3363d6c2663a60c91add7b3705f63897d8cb2d0ece66a54d656c6497a5f192242895ecdc5e88b0da7f9b845c84952f4cda391c1225f5e99c1fd161ac22eca46d6d335eadd0622c9b0e2cd2f43c8662334326b59b396e10ac712ac91674aaf6ca692461936948cb3cfe872f017ce29090d8e184918bf215ea3456581b1898d2e862f56e17c9a9751622c233819fa452166c754e3f))))
(k 7 11 0x146cf0af94ea5c4853a96833d0a297e7a27451cf451d059ea1175949211867abd39407f53d8652424b2a94a08816085067a161e3d0666a7286486cacf649a65a0c948cbe60a7449d92266909fe521ac19d06929359b9fc81050d93635cd06c7a0b3d42cd)))
(br 108
(br 102
(k 7 12 0x1230a69f2e607e9cd9c952f4ce234bd5b822ecea399c67adc5b88e8611622cfe6706d45a9d428308d9b96e50ca699f679a91d30ab3cd45375a5894d8ed557a1273ad5448ede27323adcd53e2cf1113ea0923add3419d23adcd52a6b0a725e9a948691b493dcc04346d34da6799cb9a9d060ea371524aa5d4624e53cfc4fe3a971351d5164ab3e868f)
(k 8 13 0x45c29e3731036a0d3e5748105340a352a51a3c1434ba47639c92f287318d8428ad91d0c4bd5b3184af43066a22c12b31b290c45a8d6216147a5521040dc51f3513e0434fccf47a62834a947115a8a388d35a5c46e14a686d24e7512e954f963554d4589212424852b5da682c6bb6748663655ecb42ca8b88ca3b062c65a5ad3f93dccea4fc58cb51624698a8ca710a5887f2624bd1d468f14b9fa1212fae911216a33f1123acb6aa9a94d10b0929b2db29ad7a23c20c6e53a7d2f06e12e8147a8d6b1d))
(k 5 9 0x92af409f2f6920fa3faf6e32513f51d1d620a145c8d9ecd)))))))))
(br 121
(k 0 0 0x0)
(br 125
(br 81
(br 145
(k 7 13 0x135354505ad60d21a2dbcd72b32918a6c8d9172d735ade5458119a3146aaf71a564cd428c9b0b654e2f4979ae4bc177725914597a154ed990824259cba9d4f0a896561b79aed9041a863571a61ec36f53cf65b0d097ab68a25e31a9d7a312389aa9514ebd62886af42f64ab115e21a504fe4bcaeb70356bf835664a5ee5ea74a89f925cba9c25f975390d7ac5a883661ac924a58af429cb15eb165309)
(br 152
(k 7 11 0x8c893a7d6b2d0ad93c348ca1a4364e21a5153af4968798692d06ca54a53cc3572d704453a255b35d0956cc844fd522037327b654e96551c9fcbdb34586b245a85a5632d096d1d72172539457ad98c95d4b40d9aea5a5153af429e5a4ead480a66b78892d15993b6496adca8a5a14e516caf61ad5)
(br 159
(br 134
(k 8 10 0x14e6c95ac913353af4439112f43c9dd4ac50d60d92f8fc9e89f6b82e4bf0143dce8e3245f0992f8fd4f6b062d5ad964890c452d25a1d479b48bed95c8b90879695a6d1216ba8e27622a5628c51b20af8b4cd4e5f5e98c9290a284d901f4aa9c928ea4d8405028d2754eaf64894c84d7202d50a76ab65720bc5092a3b1dc28537578d72bf2e6b0a11bd5e1dc5c95daf6f15f3bccc62542888cd405b257ccb927b58c9b3e4c36543633ba9d8a7b)
(k 8 13 0x62a0252864ab497b14c64dcd765cd649c2ca1fe1cc62c677252d62c4c592dce8e2344953b12a635e97c152b13259a629ed4f090d73d8cd358cd03db34b2d553896b5c5068a5865aa7b78c510c629ac8749c0cc1ed5f8566846b346286adac9dd359b451639dc952aa78096728b25948d719aa709da5a9f6b9b44a8b92d266a9d7a5f18a4b4da25e570bea74a86c8a58afa15254e5f5edce8f190ae8aab665ad55c80f69f6ccb480b245393ed55a89d059592955a9252bc296c94aad4f6a76692d12f35464dccc6a71729d5e866acb4d14e378a53192f334f73d07736af46ba8e2953b12fcb86bdce8e632b9214f6664dc9b9dcd735a7d8b11))
(br 166
(br 61
(k 7 10 0x15f5cc4a501aca7b632be18ab743ee631519436c60629e5aeb92022e72162adf566b12a35d6e40449e1ad95c81aeb9d46429513a96a7d8a7f057b351627464b34afad4c54a8b2d2d271726286cc9c3c8c542c86ce18a9519281a5e4c192d993d8e1aa716526e9f88a421276cae480b2429d274de9690b161b33)
(k 8 13 0x324cd12ac5484628629fd33090b14feb5efd3e36462a54458c54a8cc62dac5c98a63b2c442bd21628c9315454ec3428ac9868cd326024445964f1915f2125a88821c6b10e57c1d95478caf459e5a14b5cab32d8885964f4502b96b13e0eca09e8f2d8c899cb6429f04ea8464abe8a90c358a6d05ba2c6282bab49a9f8c862d9622202af1b290ae4438af4fb141ad8a1ab51998c590ade1a44480866d1c4fb664e2dc62a7e5b1909f62c867629c40886b24d23151b651194859a86d048710d3490da090d6aadc2d80ed06c50853649d868836293cfe48425ba3629646a88ccb58b6135a7ed61aab721a6a86cc34d53cae413a9f2551a434f2c5090a82ad669114844453a9f62822d5ad986b24c689))
(br 82
(k 8 15 0x80b1420d8ab718a25ac5889293161ad712d4858a05b3d9ddae18a979aa7712f2758a2e4c51de6e0eec5939bc6498a3164e445ae87c190c31f6331888d8cf6106c50c5888c586b5ede0224aa7741b14809b21bca29454b7126c9dd8a4850d06494cde41c255b371724248d2c32d62c9c90b5f065725221b29405926684b56b116c9212c220d5b0914f96c442651184a5488c358a7f1419685cb642ce9f13b16234718a96a42192ad09b9dc83c18569dcd93f860ca627a380f257c1a0d7ac58489a9219692f4b57ac58886ba7466993010b61067b57a221092dcb44ccf6af4f929282a2c04aecdcee0ee611e4910f2835eb161b69)
(k 7 9 0x5c81d68ad9275930d21a54821ed683569194850d42b345096b21aa156854a856e036ac4d996c64306acb665b0d5cb540d6b721ed616cc660cd51ec97c24ee15f0d10d57858cdcb99696c94993b593313b293da0d3ec5))))))
(br 77
(br 153
(k 8 12 0x52c4f56f1b24a96b2e0629dedf2d27f256bc84304cf9081e5b29f29b350c93054f255a95127f2d28e96d2c5ce9a14d40ae559182b4db65b212ca2555fa695f5ce7f3d62854cb4173476785ca62a996d2c1a254cfd6a13a954c56f3d6ac449b89d52829f423cd846a9691e495b2c45822c3a722347988539af5f02f67994d974f371aa18ecb47a682bea99f95ec90b7f1d4e1b3119bb14489790793bda44ab253ab79e93f12dc999f531b21b2d7338fb4d2be5356fa995319e1e54f5f53c314f7975b84aa4ac112d306a61836f4b53ec56b965165a7b3cafcfcc498b699bc46430d)
(br 161
(k 8 11 0x6308767d1c3665e19f975bc3c16e8362862a9c6a98b695284a89f929ae53b167e254d54b44b562948b12558b2560c24125979636f116a76b8c19b443d2ac1031a9d2a1aca74fb641b383a69829fca49698a1e44aa74516ca6ca2daacfb383064b1b027b040db696aa2d632da3c6418ce61b29554c4fd9262cf46098b2f2193d19e31e5d6e1dc4fcf221dbca68c5365823644eabe7e6b0c1578c5968c16ca9c579b211ab290cee2850e21e5a12a772ca8787b3ece0cf316d29ecb68f0d)
(br 169
(k 8 13 0x18a1b2679b852b1567438b1364a6a925364ac56b9fc514b543858a1c86424588bd3f47057e4e6e46cc9856d961f6743890e4d6ecf0b76a8b762853a1c951b23643cb171a2030d31513695283b9fc43921c98c93551220415a7cf6a7a69210b76ac450d9890912d5692d28b0962c8490a8e25b939b92d16e8b25a2b32d3c92a24b2d90e4ecf0d67a0c86897c6d8a0c55b8c552da5310ee43b7a8e18230532a484ea941e6424ab058a2432d079868b3d3642d90b4e7ecf11a590c3043149960a5460aa4865b172435924946ad25828b53828a87a3c6c3c8c55252d43c249692d569494b58b210da4b58a70cb63652d45c359e630ee4c43b90dae294c10c560d9c2d5b22434d15590b058a42562d73f860b5e8e12112b0d6cb044e84c9032160b14314f229ac510d6cb052a7b192314f63154a2c4ad12d62c450d60a7d4e73)
(k 7 11 0x62dbc3641fc9fdbe4ac54f9dc3167f47086b05b216b2152488a558a09fd1e5a68c652158b5c30460b145a86cc858a7b4a825b478cb042167e5284865a2b490cb70f1960b153ea725e14eb76a90d16f5d628d9086c50d92ddaa2dd8a89a6993326a72026294eb752896ab434612c50d98695a21c3cadeba0ad96c854e25aad28ac534d94316423269bc861a8d0b788a5a84b559e83))))
(br 65
(br 83
(br 103
(k 6 9 0x50b344399a9d034cb58a791450f6d9486ceaf2b22446494a54d255688d62abc11a5910f4b96ad6428114a12c6cd9d9a1e5215c8908f2a50a522291aeb356e8b)
(br 145
(k 5 8 0x1210cd3170e4bc855e88b21462e25536c8165b22d7a72c3879edbe5b0d1215ea524845eb35b309)
(br 61
(k 7 10 0x424cbdbc3c953871024c552430a56687916b21408794f93154e4cb4afe1136912140d36ce13e98c44909b30dc3d2ca289f1aa66a26d23650f015696d90f8b5438f29fa6d8c3351232488a1ad598890a0424f8fa5a7e9b33)
(k 8 13 0xc91216caf443b54648d95e8876a81d6aaad2dc5ba2ca90696caf59a324174796caf443b56623541174b1e61ac9065356961e50abd3369a8906aa7479252bd0ff330ff2d888873346693e0f2c525f3d5eda6122132f109979e44267a514a29de022b53d03bae96f2b4ae19c371f9dcbdb4b361a2965154bc28c398719d2e9b831b2b78d996d4e42a519251d194cc86d4d7a324428876a82b974ca1748725af4648a966819b452e99466a144659a2a49d43b557b6904ec3592669530f261ea6571aa871532e90e6692d7b4d4488522c5e9e44597acd25e334d512f5e838b34793b8cf062045ca2c84a8e4f43f08b2e99a3c96f0ebda995c669023065728e1e909a2d4c3e8b4c26872f5ea1d4a43))))
(br 91
(br 103
(k 7 11 0x15d4a4cb14ad19a4392d2bd5a4b57215a40cb53204dcb72d3cd6436cf5430d14a8b08ca86ca4242bd0f450a184cf58a13d145b090b6550c242bd4b2186888a85aad106d909454e48ca1b815088ba495122c86937a8ccc5761e356736388886c84909144cd4b909a55e95)
(k 8 14 0x10d5eb442b59a10aa16a8999ac569aa0b2a152aad66a269a2d2d129a2128956b354a35663012de0af59f066b8d84f4af9be0e9627b09b18a127cf63347912d668f27f0cd8689f90ccf2621acd15c4b59a4452a4b7267f2963d8ae334449ee662cb5358c96e4cff695282372142923830af909ac26f4b13d90c6f06b19fc0d69f3f9b416c33e0d2232f5310fb2a53833fa940464a43e1ba17065289f25496a9494895b29b4fe4450d09f3570653d7f65d37a9a94a9921c1a266793169514d60b311091a5c3452ca62152b21999ee9a1ad494b646c5))
(br 87
(k 8 14 0x3156b1528091c8092162d7c9194d48f066b18a1ecce2129d21858c43c1a1cd61ec3d99c274c5338b4a1f06435289099c6292c4ea5a86a428716311383439ae9a14a4358c668a5d4e428118a86b4490a54b19531a5022430d6892a8703ccb61a424a9c858a254a98a596a430d569dd9f6711a3343351ac53b8d921ac912317490a551ac53785ea52238315021a57a373793f83534d5c8cd614bbfc34bfabe3152da994b86d366615a812424355a9512162a1ad10ad0f266a861a21a6f4a9dd9f370d20c546a269a2354a60c1b4869ed8b4d4c4d60691eebe988871ec5ff0743a6c366727)
(k 7 13 0x1ab04ab652d569211fc5c96caf37052b14fe1094453a6b22244d9d0e1dc2f4f22967f0bd87e0ca9886af4c18de9733a6a2436563c1983d585c9e43cda6663b8792ba966e49c9383ccdc64895629fe9a6d24e08e4de662e4ae4f0855e9e487b4843b141fe6e438d92bae4487064de66bda6a2444553356cb8792de0e6e296a6e0e4e0f337998d91e46ca54fea5c986b0c5448b92d69a5fd6393cccf69f))))
(br 69
(br 145
(k 6 11 0x9ad7d876ca520a2b670f5357c2be336a95918919d7f723135f2beafc0cfc5c95f2d86886aded917a2c6bf290bda8858af652554afc35b39784a9c2de9ecb61a16f53b3c5eca612b7)
(br 161
(k 8 12 0xa3a7c29abc514d6b70cf928b76ac3c4f57a14e5b66893abcb727a6ca9ca49275796e12f9eaf4cd53da54a29292af4af06625e6852594af4c6a79f8a71632936583091823065a0432da9ca2ca452e6214eb196b657a404d92d2b702dda68e15f9889544af4a4b05b2a714e5bb3daa2dc448c12468e17a896ca9c3646353b3d9b190439ac80c9cb49b3474f8124a6cf12d678809b243569dcc1c9d5e49d9725a6b33c5ea5a635b85c97a870d95ea54306435eedc2cb699f84f45b84a1ebd21e9fb64875f0d93049628b670d21a48704d34b3497832cf5321abd4f0d)
(k 8 14 0x15c36a766b10193abc9eabe13fcb95cee608cd19a570cd2ba94949b2c19d866b24c13da9c10e6bca41e5aed94f827a895eca42b456d351211d4b01172cf5b888af4b2b3443d7a435b259c9f87fa70d52f50e3c99b8f8885ec245e96566c44838b1094471e1b2b9222b70f252af7422f5111b2cddb95c3659a468bd33593495398c088b655ea51692b9114866252af48689ec84b2b0a12c9111435b2c1538d71ae7f51caf0a580901cb865cf7013fadc2425543a8e21ab95bb3ca610e1e5ae1fcf69f1971fc2b91e024b59eb712584892c26424b460b34468bebd8898f10d19f09b7e5d4721a43e22366438719bb72b886a438719f0f36e67c88d2ece17a791f880e1e762b19a33455622bd96887e154d929071624b094846694d9ea8f11a4a9cc753)))
(br 153
(br 83
(k 8 12 0x6cb54cd484486feb78a9a54a9c856f0cd90a7b5f1986a93f66aa442a7a12562a16429f19227e9eee4b25350a3366a95cb9632d2a6d4c33442c864a163d1a567b5f9bc44324ee1e46312ac12833f5489f9acd90d66ca575a0a8d7f2e1666f1124e57d6fd3d867a57d5315388e8c36511af86358b0cd839712dc9cdea65910e2dac1314e6060e5edebfd4c1837fb296d88d7c66859088157d370d9a6e9c4b6fe332625fca6e9db28898e970d)
(k 8 12 0x19a52d725a54d62c34314a934622103ad2bf3d2a62a6bf2152e1b3714d8682e4c16a8a9ada27cb4a6a546b62c449098b2bb7fa5c366e9f08693b113c8d5358436ca8509567c45a252c3ba949ba7c90921a79119bd358a324d50cf869aa5f10a88b44608c13b890a7ca5b490d09fcb89d8694b11a6b149e89bcf6225bcafdcc4ed2e1aa1198cd4849ea4218adc9649ecd72e5854b9bc442a35f9e8969664269d37a5c34a6b7))
(br 145
(k 6 9 0x21b370347570962a7a48652b70d50cda2dbd2a2a44bd8ab7897b16a295848486be39abc9ecb4b18e6163af90cd627ab0dbc9fa435f1996b1931ce8b6f97b661aa7)
(br 169
(k 8 14 0x874dc2df1b62b5cfe9f088cbe36404c50c55295ede14d68c048d8951db14fe172a92759eb710d484b22d260e1e124b4c121ec3e15310c52ca33edec1908c187e344f50d90e8c365830921892c243070ab493d59e9b11067b14c196c36c64f44b6a37f21a484bf890e3e9b0d6c886da45cf674d88d9c262a6b661a24227e5b4d4c62387a5a9c9b92158d6e2ce87236d7111b1e5c2d90d508b3c0622062cb7264b6c711cbadcfe0ee9babc25726b1add9e5300ed8a8705358b115ab5cfe5bd5e48460909182a6c858a9f29a54488a1ad960a554e73)
(k 8 12 0x2c459d8a076c5439676b9fcaf0b522214d268fa8590b153e1b2c10cdafad442582a69192d5219fb152aa71a22c424a52d9d8a0a5439aec54a86bb05627f4f8151b38a19eb150e3151958a7c668c5a684f48588ad67e21ad960a554e1dc06b9e5b2b91096b896d9d0ec53f86cab243ae4d69f0d180865e9a84a541fcd69f62843c87e3e229567adc3f89d18ab5438b53c8cf424669496ac45521dcd927f09202315b3190c56c93f5a8d524a9ae154d87c452a2d2a2b14b4c44668ae296c14c86694db3cfd8ad986a9cc763))))))))
(br 81
(br 110
(br 132
(br 123
(k 0 0 0x0)
(br 148
(k 8 12 0xc71acd7152aa8366cb3f86e4411ab727cfa29cb727e87ad14e4ed810fea2b3cbd19e538a7125d5a84fe6beb51a15d62eac515b3974f96b2ba9fd3ca2dfecb5929e5059e28a86b64a2af54e057d5dbfeacd6b718a326c2548584fa6b5ea9f0e13ed96bd2c35d925e845943869d4a5071ae90222cc76cb24ae1af6530e24a40af4fe6bd842a592364a1eb431e1a5488540d956e14e815ed4431e86548a916c6b5b86b5ea851a4ecaf1aeb5b646c8ee6b8d93f8c517f4ddb2b735cd67100567720cae594d6b76ca053f83)
(br 168
(br 103
(k 7 10 0x4653f139d5a7f9717a64a826acdc6c8a287d07f3ea95b34f458b29aa42d3d7a17ca2a840b65f28af58e830bd5b864a2d1a2f4a90c992b16e22c6b9ac38329e53f2f75a28c55ec9da974f1754e6f75f21a62cfe32a7)
(br 98
(k 8 12 0x2f40de515eb1c1aa4fcdc56770d52db5c29f872d86acdc6dd8e3566e2b3b887079284d9649496a96dae0b64aadcc705b318a65944cb64871db5ca48b5e0ca7dd4b62bf752d72f1d9df2e5717a17b971d8cba5e3b0c2648256c69f14ac91dcdcee132b7152509b2c96b9fcaf9834bd7a1e70e57cb9b073f3b86ca7c951259f87797af72e192631d452c3bd7dab4905c5839fa7d6ed96b9412764a952c93064bd75a49759db54869ad0d5b9e5eeabd9b9ac23a994a80b6953aa44256769909fa15223daa5aa364aaa849daa592475750772f564324c249543ad24aac8d5ba9531ae5f972c21b36549706ac8994740ff0f2f35cfd7aa7)
(k 7 10 0xbd18e7735c295723256e294b893f6b97119299a2a1ab7cb95c5e88b1162f48bd5d3c4fb5c1f51652c76775b9fc5c97a6b84bf2e17ac9c18c92f4ab452aa2be4370fab65eea751374597a855b9ac8e88122d0a19495649370a28d1932f28633a81bac757aa7)))
(k 8 12 0x1318c9710c731cbaf48eb5c2c2bd8c85ea9d1ac732e204bdc18c90d6bd4283fa0d4a4b496e0cb1b2ec39fc8ea82cb91d5059a4b7066b3aadc27cae1d49517a17b971d9fd6e32e57638399414c54b9707660d2f25e3bcb9fc171c1a94aec73b95f27e7712ac1dfc2f4f25d6ff872e25d6624fd71a0e5cd62be21706d50306573b9428754b24112d5324ee5c53e05142882c9192a14aaddae07548b545794210f973b80ec9a87548a1142410ea732452ac912f5d6e66c826d854228a35cbe62bd53b141aaa92357a262bd628870fa8b14e9f8c9464566d745bf9ac4091957d7a2951957d16830872d87d45875324d629451542bd41e5d6e28ad5abe9fa0d8ecf))))
(br 140
(k 8 14 0xd67915e5957b5d17a9b93715f7552eca31caf13153af6decf3165ae82254b5a68badc5415145bb2f35b78a1ac775043812a262c29b41c5cdeea97dac5154b262a18cbaba6554dd59208b3eadc77262a75e98ecad9087a78bd538c92f4cf17a7714f17c869dcae574b0d14d6b71832c68ab8a828ea9db22935d03554f4d27741ba8770914f8bed15aa14f878e96f077311da49412824fd36765e9ac496e252d3215ca7439413267622d5e29c4754f4b5eac41225ba0ca75e95ecf17a07dc5dd56217533f16cad76820409acfa2966b60f7e9f4bcba8855b8513258a6bd069a5342e271ce881a6ad435f16a197162e5435ed7450b12d73a578a964dd63ad9a8866d84515925eb5b510d66c8579acb5b677e1b2571ace22753b0b5a5b65029f2dec8a97411513364a163a4e0c6649d97bb1c1dad43a2ac6533f)
(br 134
(k 8 12 0xacacb2d029e79bacb66215e0a7cbd665b4125a2eb2d98d959ec90bdadec28e99133c5baf4c0c76ca5d4b5d641acb9b7e994f89160435365c1d14bad651b4d1a75b98e2dcc7a284096ea7c3831e0cb76bc76a214397171cbadcb0942c70cf4d6c36532e566a615fa785fa1dd465eeabdb2cc4205839a85ad3e995857b5196b64545425e8336ca19b6529b64a5b0626e284bd364beb735816d6e570a15bd048d53e1cb296ba88a7b0b5e7f29)
(k 8 14 0x2b3513dc53aca7b96ba8ac65a2a2e519e5b6a32d07bd94b7ab27bd465b311459e8b5d7c0a91adaf836299e2a54f3f3dea349648c3cc460d93b59733076bafd445686a2f506544a5aeb31c395933b6b2637517598e1d6e083a1d45412eb3163dbcb5981286b1b28c7155d3adede57ca1962624a1e36e365a4862e26820fa28a97dbf6e2f4be6b29e2fb560af6f3bb1c41b6e554c520c5887d40adf4e28a5baf58b04c98d7ac5c3a9cb282d95c61d526bc185baa54ed7a8cfdb31d))))
(br 134
(br 108
(br 107
(k 7 9 0xa6d456a950b562cdc1025714d909fd6a47494a6e7f4bae46287f07b40a9d6a08184cdc13a7b40a9d1ab713f56921048a433f54e452a4266e06b31d22595292ca94f1ec33f2be94831a56cb211024ac254ec9)
(br 92
(k 8 13 0x2527f094d447515cdd1722e044b170f1d4b9aca88ba9d6124fc629359b9d63a5444dcff09137a8c865283066dd4ea96841a7c06b21702a7e1e7e1067584d9652424970ea838eadc8b814516b72b95f04ff0e755ba2e57b79192122eb3f90a2e430d21a69a545091759f8bf21c1a2e20c8ca856e573b8b2ab3312d75126217540c66a30915f9b8a120c975bc84d62422a281c385118e335f14ba895525ca118e434d53b54a886ad96129088b88cc856e6b23a7f2aa1bcc7b587f3561229ab2d44a6c667e513060ee6f27d8e354484d240e1ca99aa4093f3492d4e434182f9754b75627c2b3b9fc3199a98842d3575a881e5ab2db78cd5452d175a8c2494c872e6b1022d8690fe81258791aa8131a9d2ebd)
(br 98
(k 8 12 0xaf171220f7972badca8afe950451e41923c85d122b071448b6212911de5cae2a2908ecff3719a65e2e08d4fadc2f72e8ba56fe1595972ea6d44b885135a94eac8b97b97a8c24a285e9470e5799b219b9ac5be629096f28a5853196c5c57a5a2b89f35adefe27e1fe43ab16e3f890dad3f2b85b9ac5ae427f2892121e0e6e830854194246846848cfd07512853248490f1c1c6c298a42109b89a467930f6a1648991a49f8d52da447b5b824871a89a43266131a5c4c96e25cc616f3104b4696b4fd0751349457aa7)
(k 8 13 0xc933e427f084b24af1726e2a47fb78bd67a5c27f1950f22c704ab1daa4dc8b1170c74ae5cd215916571099b9fd9226e7f5e9dc5096f5e854b249f668710d566a572e5ad312d6a5a53098b848a53090bd576f65d53faf9458cc866e6b1122a6421532122454a0c4bc98359c420d53216686392164e4c3e89097d928b4681a50620c97930f22582f9843f8be2be6117c7f21468474bec90e217e428d31a2d7aa7))))
(br 106
(k 8 13 0x4ccb4172a996cc45b862d95afd940350753134d7cc228cb5532108caf55246542cf017d187beaeb9742ae65b3115250953cb8af0af4fd2b734b6bf219e93f48490a12af2322e4b4aeb4d5664225c3b99e4dcd773069289239d84af4a596b42854a9cc3ae6432da88cb88bdf597429932d2b25fcaf8c82aa44d75492d4fcc3dfd4b64897d2c1d54fa0ab2855cc841dcd7a8a422435f2428ba14a887720e43832b95f2f4c3adcafb5ca5c5c52e4235ea3831724c541968b725d7b973599e092952e44c4d24297aa9028d7d0a9153c26cac5)
(k 8 14 0x508754a89fa84ee27e6b5e83b244289fc1453a468694a9ac2d9425e83aa84bd358b90ec6b3ba5c2e271c4a4a263432634fba86921c9512e770ea679b5422eb2129f315ea9f2e14f289fc0ea6d968bfd145e93f50d3ca26b11e29ea5af4d60a2af4e66bcba5c870289b443aa5422c2baa7ea5d7c26e0e5a05c72f75a7cc41e572975ea9f0e57daec50ba98736a62c5b28c561c62dc55e314ba92162a342458a9f5eca414f439695117ab790816e895c94eaf2f4649425c820d72852851212ebd142c953d96522caa1b2485192af0b2b24d223cb2cdd02a167894a0cb92845ba6e27d7250abc1d57fa0941528a584cb58acd)))
(br 107
(k 8 13 0x8d9ba7c9b94ec9a2b143269a3069f51652cd1839b8b731d4e0b62b89f35e0c32552a7a8c7458890a5d72e5042a5ca15892d2be8b9aca4e0c57c42e0cd62c48553a5c8d6a81c50a6324a8712d9292d25a6db6aa4488a2474c65b5422435f96a559211d25e92d513e21c8da488150b342748d6a82a7071d6494228415e3a264c7c752e46b5692c5a882c64acd949ee2c4c917229d8e0ea9f56c744a96e0e228a34974fb14baac231c9f18b658e8854a52f23254693759ab35b309)
(br 98
(br 140
(k 8 14 0x26e430b72d8bab074dcb8bad345ce9ac196e6e570863073726e63adcae7732e0fb4965cbd5b97523b839b9ac4a8a68b3753d8419a4956496e52c6b5ea9c6857a14eaf0fb751aa5c84fd06d553d469a276a6a7ca895ec915e4ed5aa6b5459592bda2c842f54e1aca5917c1945cba0c6a97aa7bf890d166e2745d6937d0264d94ab557d4693a5ed145e84bd7aa76c84fac431cb16a95c27cbd28b66931d2e21ab492baeb25a889aa3a9f048e750ab0af453997bf95d928a5e1e3ac92ea0a76ce351a255315053a28ad95eb56cb09)
(k 7 13 0xc1a7e7627d7a2aa50ced9a1525ee5c5497b8709753b1c4b4baaf59231cbd58e8427d62418bd61d937112f9fd86ca7b89bd653506a9ace5b9abc2570e30e5bb250a50d94142692c59a11a58835a54a3836ad2425e5163daa5cc6b4bc65cee14477c1a9411b975386b97e3c14f5cd2e2873b43cb945c3a6f7564af6a309))
(k 7 11 0x2aa5c64acd0cdaa842d263ad50b54f97a2f45e8c6a71024285ea0d9ab7021662a7909652635f2cb3926e65ccbe568650cfea34d6a8bd17a3026b0d743162a1b7ce66a2f43f82f52f87358b5d3e86aad44538bad54d6175c39ac31ebb432e755b7cfe3ad9)))))
(br 153
(br 128
(br 135
(k 6 11 0x4b4a6a2ea982b59257d4d15f5af4f3162cb6824952d344a29a796b1563755641a7b7d055364896b264a54dbb3d)
(k 8 12 0xa78a4c872e0476ab1f5e83054b158f5789eb569288a5cbf8284c590d372e2633d4762f730d99083ddce4a29b514c45bac42de42d914790962af8ed7c4f73e3153d8893d255b20cbcc46cd0e7ad52e66c85e5314add53d88c75922e7451172fec7395ab3d50d045245796f116a898d7c526635d1b345a08d54463a2bc4a70616e7d0c9bacc62228ed122e7357d744bae628d15627b97327f510e55b8834fd7f63a84649734fd7f63cc463d17579b218ee7439eb7453462c84a6a3aa9d3daf418a9a9e52b1c2434f242a52c58a06353aa41a4c618c536eb4f5ba5404687bfb1d93d74b83174f410a78e85474e635ae837fb985358ab72a69285ab4e635bb24326eab114d528b56084bd3cb502556f97a7d358a14ea3aa432f4fa68656a79798a5454c5ae5e62c764c86bf2d))
(k 8 13 0x286a8b244a8aab65a20b798cb40675f68b66ea36529c1ac45cd52554b7d0454cc5175785b953736ccf4345061bb7fb9b946489fcf56a282634fc9ec3d8a173b78b798f2a4f62f410ac96b9eaa76f53e632d6a85d5218ed7c4863a355420bacc63b5f27b4d5ad049ac3da243caf2dc5b8b517331adf167d0f65796a0c69d5bcc4319b2d70b54c8cbcb59243ca56cb14678c0cd5821d65a1ec9ad24aed4cee27f7343c8b98a175cbc5dafbd27e14b535aeea62c96b14d7c1dbc45ed69f9ad2a364c585bb4f31bad7450cd5a2b118a284ad939b6cc5a22dc9c8b7b6cc4192a72dea2968a9c3db2c506b588a8dce7e2d45ab14b7b7b5d2a5ad532a618a7bb9dfc5aee73f63cf5bb11))
(br 161
(br 128
(br 49
(k 8 12 0x8e893b265b3123a6a8a7b2ea3cb58b4d1b25786b29d6edd02edcd5f6e853b6592324a925a6d1ba914b8c9504a4c5e1ecf2e68790f516920b4a5c64b055f252831d3c8d50a6c655f252831d4ad6414eb8efe3a29c3763b83bf864c741828d4f9ac324dd8eb3f1e11d2c26ed159f8f8bd2c25452e8b1d20d92354514d6c9296348b5b88cf4a85968ac906954922cf35b755e197a9a8ec996852a9cb727cd11ac0cfb9d064ea3a55b33d0b7ade9233e5af7)
(br 169
(k 7 10 0x53a2f4d165a290a26442b2431d92790c734952a5969476cb7492867c768287d646e8dd8e9421e451532c11473759251d9f75097628b8973a2da59216c5399e530a72d824b3d2e4360e0e5ab1046878d518edd5082dedf7343db233c5696f98b24574a928e95648324865cd9f7f63b765b3d)
(k 8 14 0x2954752c9f0396caa14b50fbf8b1af8d145c594d2c73dee6cf16e730f7348c76c85d4d27ba8ecf131bf8a5afb1e5a4312deb8b1af8f7a5829cb74b14567a5d0f3648e93e27c9a3ccb48651d4b4f4f74192c45cb73dc6893ea716e471bee6256be0cbb767ea716964a7e3548d21d9e471ee6f27eacd7c359ef4b298a925ac715263a1c8ca5a9f27a8ca5a4719eacd7c8b9174fd2c8627e3767aa73dd060969b6d265e8acf14758d7c53a2e7bd2c58864c74f716e962c445c49a2b3d2e43142968433c8a7439ee83258a29739296214373106d59e92745e96c924e18ea3d35aa2e258a864b1919e5b8f717322c5894d9e20d6e69a489eb1ccf508c72ddb2dd2be2976551e9a29ac924f4b093d159eb18ecb46783)))
(br 132
(k 7 11 0x56b544759251daad727a9494a8e9476ab44878d90c63070621c60a371a56b56322a6b2cf45095e9729592c515f15e244c9b2b1429d92d90d53258a031cc58ad5578a76cd9d2a0876494a0afb398d2b6506b8e895b2b64b2a3a5968b29a586cb1c6892a60c6c98cd63654eb718a1acc5508688d131da545578956cb267add)
(k 8 12 0x64d9d3d27a18f512cf45a5ca42e783a29452a2a2a16974916267837ac69294929162d120c961a3992a279254c18e6b1a989e992a712a3468acf31abca0867d94b3d46632d0b7689836389398cd652cc716aa8b44324b7a59ae7a1ae5b8cd62d916e1bb494b52e506e6e50b94d65a6a8d5314629ab2735846b3d470754f89f1aacf19e0c24ed55c9676298d2a0d5679af2d588afd1c2c4861b229ac5a24b03cd94969b3674a8b7b5cb2c9e965949cae5450679b49b2d2e635c66d958e0c3165a3252712d2bd8a6cd9d2a06cade6b6f1aa6cabea728214167e3ecb27a598dbb19)))
(br 169
(br 128
(br 49
(k 8 12 0x3266216a97b15bab730e3148796b17b790c314b529652ed2c95286288747d2d83470a5355822e6d911d609165496d921931d192d5111365927dbc8d516a52dbac127a356422426925a5b4395f12db8abf27a5b266257c4b82de0e974709521e5a255b210f4a8a6a62952dcb44c54d9090f4ab66bf8718321e5a2229797e5d8aa7098c7457f2ec564931315ba28a4854562b249898adda48c9262dd6c8c13248f14a242ad6494b6ecc4a5997909450cba1d2f21a7b165acf)
(k 8 13 0xa143ad456af2042a1d5a7f9882b50e4d50b245052d65d0e0b52250f7fa58878c52d98388a1c4b52e2f8fc861929695f17d428710ea5b04314a1908fcfea511d889b2087649e44389cb747ea59895f25f4d0a54aa1c5b03654a956e8fd8aa70c99394129b2d163270c162942354c56484754b715ad2c5351762c3cb645c9894d49f0ea7b9a7c505424f49ee853165c6e9831733ecbc9ee62623165b2109894d5958b2d90e5d27af8284b2b154b7f13dbfc5e1ecf0d15462e4b5879396e0c990d7c97a4f730c9c3a1e9f0b61a247b9921afa1eb7539cc2e445c773dad53e18b3125e4ab740ea44b25aa4bdbb5b5b8b50b53e8d998b245a8b52b4fa354c99888745d2762a7c862d49737431e9e314ee9f3f8a51aa324fb790dd295aa14a693641e4d21e5b3730f25296d933129a909112950e294b73cb154e83))
(br 132
(k 7 11 0x4853db2b2435427a959892ec564b5c33e4a1ec53a5c628ad314c6cf5793d8886bd246796f888cf9ab161ed118a444c533c51eaa19e62da46b9a2d98e9e696192d9131a29612ab49ba8a3a242994729cc765a5b152a23ad929eec8a4a62d54772a2931d14b45c1b165e0a165e2ec712a6c8d9318831166353adc5796f2a7068b911538956c8a72dcb2aa58ac9131a28c529b3e7add)
(k 8 13 0x9e8b54f58a2c4c596d04b48b101eeac4bd2f97a8a9ccf578b3d942c6cf5196cc4a8a7a52d9e4bcc114f0c6a754b258a15ec12a32d27a26451a89cd63490b722c1f4344fbbf6c697512960b5b7adda252c8363cc4f229c8b07d689cd62d915b1fd6a09562b244f8634aad6e629ac587806717588a13258b731bd64ae2976a94b57d4d0bacf498a9ad95ac744c67ad5098ad66a8e84ca9b219eb15a235464abcb712e023e8f07551927da58b8d2c1ad546489759c8f3112a63b5e7aa70c729434663b786320d4eb73c853b252ad910e29ca520d8e1b2c90a731adc106451ecfea54ab146b90e29d27afa2e21e990b753d7d1739ac5bb11)))
(br 185
(br 65
(k 8 14 0x53cfe32c50c508e4f87f3f539eed104fa85aa629ee29462c654f01068a9c7e29d0e314a73dd6edd0c56a863d3429487014f96e3309e8f2a18084c56f016e91140454493c652d80a7c0939de02c54fd6c862029f3f837552315a2c90d968adc9ea322638718790987979748e9e6029f1ba152c90a921b16028753dac4c5aa808b76e86745c4c82d52addd7add8a7b8365a2a52dc80854a7b6713db3dad2f888b51e5b25b192af057b26026e89f62cfc0ea5ccc4c56a8909e592975398c6e98a8b8989bac55b8d53746ac06b640480854c648bad58a2e48c972d963d6c862ceafb542bf09908a6cbe020eac705ac448ed19e97447498b26021924fad5a212f08cc5ba193652d58a790c90d227ceec554a1d4e7b)
(br 49
(k 7 10 0x306c545c365aeb51b25a8c14053e316de431012b43d92ec56489f5a880c8468cf4ba202c527c2d45b138af445924fb44f21ba5e53180b042d8dd25d4a24413a5daac52020d3019685b1a62209d0f202b391db2c94aa9cf7)
(k 8 14 0x101a6adc3b99790d7c11758c45ae2034d57d173dd6f5b07f2547286b2c42c8b11397c6e8fda2b72029f2d83592ac50f21aa64b44d6b72389f1ae7f3dcde3dcc51b262b243762e3747eb11821dd1780a7c809b2405aa2431922280d358a162d16e9177badc6783111095375627f3ddae3745895ec51f94d0d56b93d68c443ba2e67c62e1d0f53c053e5355b18b0921268b741ba812f8dd2d8d12388c84764b54ddadc040dd28b66321872da7c62b4602a725a6ebdd6f6b09f16a58a6458c5dae0c9375625ab5eb612eb127c09945d63116bd6c860955a90936445e22dd58b5cfe1e46aa542d5630f1ba254d12385ab461f6718a4f93d133114acbd4e7b)))
(k 8 12 0xd92848489092d88b5427e9a44b6632c5053adc5b9ab558883153d6a93d8ec4592364d518a6a8bf3f25e32d11b24b5727b89f25c64a954e13e471928cb446a85d29592a73e82dd12d53dd4229c4a6320ee53c669a9f0a7649aa9725aa562c045c98a4041d55ec518a31496430aac44ea1f8c63167a43a9daa2a44b063a391c8087d218fe43b1c488629a51d4bc030d21a63a633c8a2cb50ea7648a10c750c045a92ac50d9b387945a9c68bdd6edd)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x80008000020000000000000000000000, 0x20022840282220000000000000000000000000) :=
  (br 113
(br 110
(br 104
(k 8 15 0x57e23335448ca3a476662333b93ad449e928e89d92c244ecc68b8b545cba1174dad4a207f8ba6cea2b56e1548ead48e9438b93b939d59e1430d13b2548daa10d939d48ed95515ece44294a45e72021632af9d98b1d445d23b5956559c945216a29104ee03278c80913aead5650ed7398ba742ae4e5ac40c8e246feaba19275542ae4f739dc24d6092a4633031235124e50d3340d362bea19d4d5b5ab7391438b96e45c9dacb2767c24f33d2a62d55651d63ad82d633639d8a896b1d1271e56aa2c366616b1d8189b174a8a444d6224452335a741aa9aa76224dd6b8e9e6732f2764d84d8aa5b45881a4e223391bd5c4fa03450a513f458b89f40457cea93a6b3988ccd3ab1)
(br 94
(k 8 13 0xd50ae1c4b7519172dcfe9505ba8d2a2dc6f1373ea7cff39394518e54ca14b195e27a559c89cc743f8f317a1a321ef23a8a448883cce4ea4349392349e7279232af23293d452272d6c273431239ca5b278b93921449ea2918883c96b2d0217422b95726f47579e65a9f13749ea2a2a46333b146258471fcea50d27568a3117569fed6355750b64704b5195a7112a13130a94ea15d5a7f9c81dce32d42815d2aadc9c93d1423aa21d42ba5445ebea1cf4fe57d23091b0c4e2b2c4d4caf7b56e4f394889b93d4de471d72a2c3f91d3950a5a835c9c139a1dd62e58c8f0d67f939541d5628b07f8ebdd22ab)
(br 97
(k 8 13 0x1d51711796a12ad26e24a913d8569fc92a45334da7445cf625b1d2b7174dad45148ba23394887f0ff1721291917546678b23291a676b3592315199a6c2227f96a4699daca895199a7245c5691748c9e135b3ccf415a9d968ad2761223a4055e88ce49bcb4f215e9d2d52212280c9cb58f2710f6b75091925a84c7517143bd93523345adc9ece09cd0d198b85b5bc8c16b178084e9369713ab72871786ccc2d4de478913551916b0110a50d0ef606e2f10150e2456a16b727ba84ba4496a46546678b119a2a7249e135b23299a476b9ea542e2ad96d164cc2da2e5a14249c5c55c9acce03114e888ccd1924a2b831479393bc9d22b1)
(br 103
(br 88
(k 6 9 0x9b0754da2c8889b155173925a8baa48182726647968750eb179c95a9d24e1e6323b89ca6c2628c9d6ba92c9e222a48e931a3c660691)
(k 8 13 0x8bce42663fa6ceb2d0858b87f8eab4a924e96a6a11c913d898ce48bab4914da748ba324667645c80c651d3dad415709939034e686084a86ab81c5ed6212852a4b5aaa919d89caa29128a8089ba2d2d8baa4ba57ca197399a6c88a320fe999bc99cde2f6b04ed762e2db1749e135b1012d93757eae9987548cecf33d25a8e85bcb48ec9e3240e2e11d42c9c46523450ab111b5cde2e8ece45683f9e4eb2dac91d2328ed1461e2e8ece45483cc46d72d9e8b1af7271199da660a7579e4ade064e10d466f72719d7c2d45a95c3d8de4e50c7f5143dad62e6f2665b84342a8df0363938912d4478a92f922378baaeea9524e0af216a72723a474a11494dd0a50d8e4e4448ea1b75999eef654c2bea77b2dd362233322337b582d93729c9c4e9371112d05b93a468e5152d80c6676a3))
(k 7 10 0x4ec464f0127c45e0245d3e2bf234643492d4ce7b1735dac3c8b75b2025684ce2e9d5093322f3927cad3ca6c26aaa556124fae409b3ac9e1a406320ea8c9e53b10193a329b9780f3273aa6c9681cced3e80c6546b5)))))
(br 90
(br 106
(br 81
(k 7 12 0x2433725a1be66485199bdac1d4be154e625d373f8af8cc4cabf373d8960f2466aa750aa12caf0ae7946c04b73b1319ba4a4dc3782f91f171392f470a19692e5b450cb62f553a82f9271392e755681dcf24ea84af0b69b92f3b80a6c538ae053cee3233af85ccb4bd3784365b2745c4965b3308d8088d8ccecb6bb)
(k 8 13 0x93c341259d95eae24aad4064f1513e0819dd5e2a4944fcde5a4945b64b0112d2bf259daee4f19101203192d84f91c774d97609da064a136af9bc5416e764b480c9d37192e8aa9d486c0439a6e464b73b2764b519202869018cc9c2662b372388aa7c2ac04ee9b2762649f2baecf32f02ceb9cb677195c824ceac192933466025ac24d5f3b15e9b9b8c124a8ccb49d88cb048ccb71657202405824c52596ccc8ca03750a3c6676284b94dabcba11a96ae4ad4c426d3e4b577190304afbdceca8d56bb01208ad5549bc64568ad15a69c093b2b6b20af9bcec8aa6cfb25045d367d0fb5daa87d04146827a6cfb5d15ead9bc04f321))
(br 96
(k 8 12 0x90c64499fc15c2bd6ca1909ee22e5518c969fd2a7b15a4dc8bdcd261338ac85422552196a6c2a83b95c6f2025c92d1a0ca509e424caa46a54f623223603210ba4e82598d2dc051b159d88ea1b011018aa3a5d1728c846a3b7380c848ba54f74da6457e2a4341be8755178913951a4bc75243478c8b0a552524a9782dc6642752ba2164a919daf42c9222f41fd262ff7b478de4e12d9b9fc3f8171ed1a09a174d97c8093b276ad8ce4a8f8b91d0fa48d754e03d97ec727122a797815a3b270b2dd53392a324ee027923a5c8758c93b4752d809064220725405eeab)
(k 8 11 0x2328a9e4ea48cec558555d4373d901494aba7751276af202559019dcb642b90319369f969252af511564cd372d909374b492a6f1d7281dd23191122544ae6d227f095378fe1fd221fc49e6f193caad7ac302ac3faf6731724f1992891c9e1a1252f686ab4cc53a4e5966f392668cc0e3a09daae4e4766e4729e4ee6e570f64d97a7709f8e84da945daf62a5d026ed27532b3b8a89cd6c53aed7a0fe5f559e65ed1)))
(br 85
(br 96
(k 8 13 0x24b390b2dde4a9113792893d96331d1334b52e123d5d964e48d278a89397c999bc7516949e727f8bab4b18245612fd8c9ead88ce8c1fec79b2c6ad91dcd93e6e4cd1d4042f8fe4050d12258cff1d27a7424e3a0aa0b35d279fd22bd5b94f2f2324941d66a19b239fc476da974691d4a64f3756c844cd2d808378c849e8b1d04717c7d3a8710b6469f63a48c957a133928458debd2163b3709717ce217d1a1e4974dcb55ab111a2f64d476462c6818c640cb6972d62bf7b2836b48f6e504afa675bcd9490214d691468a13ec451db19fe6ef7)
(br 104
(k 7 12 0x7f0555ea442462a22f0305fb1c9e322f6469d0a8b5d2235d3a1549b9ae8b22a4da4417b1d9b837af5ae9d27cbc4e4ea27275868ad9a8bd2662223a97cfe2f5229d9286ba749ace45b8a72dd7a244a74ec565e01c8eaa11350fe75c8a86698aab422e550b28ec8e721373f9f51d15f474b2918aaf4538bd2faea9a8aeaf64a0fa630fa490fa7f05f4da462a9d9e9e45ea122f41466e8c86e17b3799c753ab1)
(k 8 14 0x53e5a7f99844512568bd8fd527f9b848ab51d91b0c488550fc49122854b94a1373fa152d728852eab191691678909544922c9109a26743286973184f25a6b5ba142666f22e2a4aa94e56bae44b40c29ec8cf27f243198b88b27c27c6e6f27a56c568dcf223b5f7b9fe6e24247274d595a8510a465228f14313791def6e1e4f7b19fe4e11a06eb7449ac449bc2f8de931ee4a890deca1cccf21e4256465b0b106e792da9d262232d0373c921bdc8c5644a9125ccb49e0c2951bcccd64b53722a0798aa5a5b38d0c16cf216d4596a431937a142f871464d61c4a4c64a1a32634fa44a184565f439b91a4bc454f3438ca2daebd)))
(br 80
(br 150
(k 8 17 0x8bb546baf490b0c3fa42c11824dee61d48aa433709b89da4b554717a98979fc86d14455aaa3a18c12b216f7197a42d59985249a2dce20b75527d72d50d597a42c1c5a6c4e8c3609ca48c9f051e6f11436be8c9d44671a592326f13e28c7f051cc62eb726f196ba15aa11a3faf4c312a4056e1bd7ac113e2338d2c82b4ff5f21b431464fc64de25c46d550ad535872a35190ad54a33210de33e6ea319e3792311146742afcdf1a849fd1619e8be24c9db54312e9b87b21a08ed58badf124bc2dd830da188bcdd012e6bf334ddac729620793fd7d195e91960aec5299e6088d274569fc12d3a2543895a793fb5c236aaa183fd945d9ce32c15e8445152b6da2bf11aacdc8ba433112724fa32c857daeb94284fae5373d0f22e6aa2c651d94896b8b94fc65ab3b)
(br 155
(k 8 13 0x90939485175b13a266433b07b22d2a12b6b4858621245a549d6b848ab445d5a792da9e93a2dc22cae7f56cbda21392da6416d332f1324692756c85822c6793055b22c07e693fa32a1ab60553f8ec6b0933c9838d9d964b186bb06b60ad3f9e49d15ac19d8484aaad459bd7b1508b5e88d2c235af582e52324ccc1b4888c9c8ba3303a2825ec125e9da2a7b110c1a8d3db5c5e7213a1bcec57daca495eb19e415676b593b1b93915a4eec7493ce0c9c86ba149f3c8d12ae799d84e95eb1d7c48dae58d3f19b5cf42f499b5ab6146992be772f8a853e7b3b27a990ad8a8b99e89e9e70e8b11a4ccd75eb0426b55468795553b5ae7a19e7956abe42d5)
(k 8 13 0x1543d9ea5433caa8d19e61a74ad85ba449d2967ad109d1234d4ab042c7339e853c565e60c3460b942772f49e22276a324f674f62e4345ca1a1e602a32d65ac4dceebe9a93b93cf437946404b72f8a92790b544e8ab9e64225ec18697b27d3b28a80c9c5549f24e97c06b65ac799dc85aa0808a36bb566a14d80b54bd90cec4ed7a276bdb18bd5d8c093d3cb5603270bd9d8a1e04b1cec6be6cde49c81c38d13042db544caf6e72f8ac644e8bb9ca428c921127908a4dae733d16b22eabd6cea6bc65aa728abaf46b8b0dd57a2f49c85e96daf7560a552f17a60bdc6a8bb3551a35d3a28679484aacbd7b191721fd434ecbb5e88b274bd618134f24cefead4e44e8f2d76a88b17f9396e4d29da33d8a91503cab62ad502694f159e853c565ed11762b4bb97b061b23)))
(br 75
(k 8 12 0x4cd1539408d56c75620c6524b31d3956ec122a2c43995199cf646d1109109969a56e10b7b1594f51b332b29e9bdae27ad13a89eb440fe51a42558a8a348612b94fb5416d26ab8425aa56aa46ac662e2b47b96d21918b1162d11ee91b0c12a756a8514ded59e82fa3562490a94658233f2361c86d63dc548c1b04ea35533211826a88ebdd8723bda2c3542be56b56a7170d72dcb11ae5b9638b608ad12121a9561b5dab33968b71cac31711d642d50568fd822b5a228d212426f6a8d124256b556e35422f3ec9af7434cd879b0d13063a7296e395862dc8ca22d71d5ab6b9ba6c1249d359232daa991a0fd372d45582246b109f2b4d7156888cc842d88aa43514b4c6d709a57851db4d69f2021ae8d0d6554b6ba9d52a119d6b5c536330190b048c86bc5435e2b1904fa649bab62a799eb45ab3b)
(br 70
(br 145
(k 8 13 0x9d8e8958aae410b15085b9abb3b2d8acded3309d998fe0e29f48dacd62c4a70f2489fd76bd2420fe6b4f9212dd5a1e44cc4a5653d3f9ac9e9ec456b222f339ecedae49c1fd5ad715284896c36ea9512d86a332f28a1e62a5558da8896da493cce833d12d8b86924eaf8cc8576d50e62f4910b1848958ab5ce512a488b16bcecb62453304ab5d6e15a4d2557a7f07f1f8772b96e730acc55af3b358912b28692f8ab5c2b349bdc74e53d86b574910475eab49b943292c1dee4f1d4588bb552712a35dab151ae8b9325857a35e5f0d1ae9783fb5cf75e8730ded758c9576c1119435765ecbb8e82dac61247497c3666d1)
(br 140
(k 8 13 0x206d1162c119e0ae952dd831528a4bd830d1ae2e4aa242519bd37a392f25e91183471226b89107949b5e8f3b2d894a4296c5d2f2c73715fa2aaa1a363555224f82dcb421523156bcecd64bc0ae739b88f47162910c8d0e071d26e5ae7a5ad1597b5d164bd2703312e4f5b08b8ae73609af3b5daf42753e28b3d28dae51423c4f6a2a2e367657c6fb1aec9e89d3068b019393b49ca08ab90ab980cf45e9014ca8c5ac51cedae13279276638081ce765b5dcbe2a0f25c983471369f1365e97258c5ccee220b72f60b5c3f8a4d45115197357c254e657d125b9daee5a2d69bd1c978aa8f275a397322e9b879bea9b57808cd927b99a5775b0f23a91709e079a391cd3735d83c982571871cd82af0af15e473484b16f0e9980cee42d5)
(k 8 13 0x1621ac1ad3a9f8a91d0859d92b1552ae4a690a3084a9bc85388b921a5b64a798884450b3b2ed62bd0569ac568b73b5eb3c5694f5c85b11642ae454e2e22c855c8ad67e6d3617b112bf330a95ca42a8c5c51a7a9795f2a26f99c346b94786d0c62642152b988cded62421e536ad15a44512bd1093f9521af3d42ae6764848b9529502e85da8c45214291154ae48491145cc691157ceeda2c78705788dce4e504aca7b11afc9428cde1fc93a2ea3a992f99c3576d52028e90d3d9011299792ad74d9250734ad544950d9793b45d254352ad7127c8a9e4be1abb6a92521a1bc7f2ec6b56cbd2131a434de955e86b841524e60eb3b2ee4abd08b84a6626f6d90ab562c1)))
(k 8 12 0x14349c3e9221229997c5496a1ac1129a1a7a159a1a76c19295113751e4a244bb8eb064e2b75512361dac28f37ad83d2be772590828cdf6314658d0c58e6eaa9174dd2a12a7535d176b2ec12abb608d0a4c4995d5f6bcee5a29c9d9372542e98259c6a4497a469b86b9da7c9b91605b49e2449954494714f83716d266b9db5cacaee2abd182a886190d5dd44c19384bd27869013ea649bab2564ac95f9ed5c922046b3f901205469d276276930d69d6b93b4f576bd8a9170b644547472b22dd2a1fc1c55f3b5ea7c618ac9c53a2757a60b5c49d1751819a8c5457a5b9daee5a26427c993ecf40e2a90bb27c5a959dcb4428e227c15ee691aed2a4dcc3cec26676d73eaf642d5)))))))
(br 125
(br 98
(br 132
(br 147
(br 45
(k 8 12 0x12315d96daca0b3e60eba175489e7354f49aa8301b9d5c406c227a82947615390127c0bee69149850523b9d856b5dcfc1fed6576ae16980e0c9a9554f5225857f80a9ee73b1652ef23aea0a5551b4145e93f4f6ca64d7f9decc5dc8cbf8935ddcc665653d173a497a29d27350fe2c5233bcf85893b4fdc43ca0abb10d5766b01c1d6c8686ae0c4892773a496b16b3796149dcc5245386e93b9e0eee29d3b27abd12773053a4eee2767f6ae0eb6058ac37349a44b5a8e7f47)
(br 55
(k 8 14 0x13a368ff692caa3d5c5688d29a8cc989fa489f55e76691191aa17e5a8d20d46bd11a60d5b146adceefe41428d1aad9babc4def64dcbb19a4de4b7bbc9212f655e6e7f2085f0b89b55b37c9a4c5689913b5709dab9b44e93e7f348495e84fa2446d5c1ccae20cf3219b423577215791c608fe4ec56e779311a4f89f9d904d2274419194aa8d7a2249dab42b6e62b7565d9576b4344e365bdde41795a798cd1e4406ca33567ab9fef65d904608f24ee4d26372ae11a53518652b4fe4f5474d460d3f4909fb4aae13f3551cecd22b4490bb51d1a3cd474aa8d7a23411aa3bfd5c2248db390c4689f90d6c23642bb5789c9e90658e0258e6e5ec36d8c41a8c4f55a799511453b8090f062bc25dec36d8c908da1b1325a5574e90eb63cd01304792752677)
(br 65
(k 7 12 0x3e95d96af453abc93027c91236b3493b880873aca349f5793d1855194446d657a2b4bb46d2779147adb06b18b1a8f0d2c735968af1267f07f5b9232ba8eae7505793f5b24e7a15b3d86a42306adab4adc6e6b93)
(k 8 12 0x4e81995d22770a52b9fc7b09da92913b8f65242c579a49a458d1b199dcfe9f15b2f8aac149dab66e0ff551e65f13a48894da4aad6cfe713b858a454e9309789151d473b2b8693f8969a4af3d8f30ae0aea557a44ee404f3203650fe202575789aa1a66c06cb7b14728c6c1255ebb499e413b5795c5d8bb1b93b2ba7ce6179a49a4fe14eaf3d89e879cfe0248c339b901091aed8f065715a09f5521b010da292b148d8caf5b122a71232c75b2b95b4f9fcee0db6708d947bd94cda10cd27f13a3f9e64897ca7056e4caca52b2deeaa79892ac4e933602770bdd867eab83cc84bd921c685fb99fc82242bb31b1b2028299a2cb4792deef213d415233f2ab21c995d268d))))
(br 155
(k 8 13 0x416a371066b46d2a2d1cb5957a99694d68e33465eae55d69a9cbcb585d4eaa3336c747169b58abd66c73d86cb496a8e4eeb64bd3f2b65445460b7b88a5aabd4ec22ba093aed6f3f4727e4447d17b599a864f629da4557a9d8e7b25058f3f5d2eb359d95d2c70d2aab197da0856ac5413472fb8cd6ae29f3506ec48589dec619b35aa9e75704bd5e6b3b2ae196ea4ed3f2ee9e55da2b0d26a32322265ca72eefe44488a26e244523aa8bd20b110898690dc29571277ba789326aaf2f55b7113509f41ab88d3462355ad8a0d5c54d2f119ec84b490dbd8b0886e24924053b4b4e3695ecf2089aea44aea6b3b27f2d5892d25a9ecfc3c92d444fe2eb5d2ef4734cd45e94f51c5a4d36396c35464b460dfc0ff8796d564329)
(br 145
(k 7 12 0x832769125a9dadcaa8b13355b5729258d554b89da5eb09945ee9220b5558ee6cb9dd4e26abd26a97d253b5b89287741d8c4699a495220cd4bcd507553ceaf5113f5e84b9635bd3e5a24aad5567729149b19414d424e6a9de0d2f13515d9ad56420fead05b9aa456277ab8aad5c2c57b634bc07566d54b62c477b1e7d2e127771735053bb7973526ee330f3bdcbd4f5b)
(br 141
(k 7 10 0x8d20c929351eeb7633cc92c0427eb67996f56ec651603670feb48955e87f27d2927b3588841c449309ac16fea7a7c5a493a493d52535889fcaf4713553ec6b7121a998da38bd147889fc80951a3a4f760b1adaf5010a9a347e0fd4f5ed1e5e97)
(br 151
(k 8 13 0x2de5ae7f732de52488d4c7e7f21aa8857ae35b569e65cc56c94c2c66025e43a6e608d86dcc9b2d0a3118a8e5cde125a99cc31a8cbebd2a654ca3ab8a305fa99ce7e17c5a4ff4fbdc468e5702a9a6022b4809a4bd3275341adc2545f13fb9a8e8e56c24b512b82ba449faddc42f947475e8571cc4051a4357a5c11b113ccad87e146bd446e7479e99b24286dc4b9d1cca177494ec3dabc51d46bd8ca9c4b56f9288323325ad9252a6bdd949290612c83488b106fbdc153f5bb89e652425d61cbd4c28eae0e651d5c5f7325a86ca455d2d9ac649fa1a233579ac960277)
(k 8 13 0xaec055b0a39e8a3203576696751d63149a3dae324d5474f4a788cb4b096225a88d8d6b51ca42b7054b454d2f3daa9765c497b5866eb656ee755abc845cd53318bb0c65f54d364f81769304f51a63b9a8cbf472b867d4c49ac6ad89ad8c9adcf7e155bda4cb1b3c82ac75bd9d9ca988d1732da459e15a4fded27773b905123732a33d19e33e8f195383192618d4773147ddd4c9b4bc9427ea3aaa7a03db3c040a3cfac767ba84728e952cf01abcd632147aecf42c53dbacd5459486689a9feb6c9d8c5b8a7a38add8ca3b3d7464d5bb185ba956751eba51ca33342c24da3c145397358cef679fe342ceaea3429af4a3cf52a51d1419e730ee23e4ea6335679fa32574ad3233d2aab3ab7199ad5e4a494bd30eb382dadca7bfa7c4f64a55c97adab6433b))))))
(br 144
(br 170
(k 8 11 0xb9eb577acd6cb5975536b73d0a6a9e7a56466ebea0c9557adcfc5782bd365ab584bc95492f413e4f20ce65dabeb72f0af52418341a2a6b57ad85d975addce7b231514fd2228327175adcfc3b94e1e56f331514fd2349066a5d196088d534f3654989facb1905deca710248b6caad2ca8366a24574ba136bb469e55f0513dad894cf49e88930af55e27caca6d4f60827d46972d29ed4e5a234226a248af49b94facaa294cb65e12e99304b509556d2e2e56a534b9cb5829f26e53aec5eab69ea467f11)
(br 93
(k 7 13 0x54c436a2ade6c4c95bcdcbc5dea32306d0da6f4987f0c1869bd1a1bd3e0af4451a6f15d37a7c8e4154f2ba24e0ad1252ad2b92d544a8d1408937a352619499a253e0af37a341bd369f2394f2b4aec1bf81826f44a7ca0857d75054f91ca795a9e95ee3370431e6b28c848cae8d20c5651a6f0ac912409bc829f57837b0410282d6d73199574dd8d26e82dff065749c9cb98991323ce367a2f45ee3632a7)
(br 86
(k 7 10 0x4b41b6ca2cb2557a5a8912f25a830af41ddc26f4157937969bd130d15e4f4adcbd234192f15bc0cec4d6b73f92c642f44babc4c936b617a56d5e96a242beca9e93dd182bc9f65adc65061dcc0de423781181af967adcfcef1992e344dc6344825e66939693757825e5a1240dc99a5cde8960a4c25d8d137bd94d506666f44abe1a6ee377f)
(k 8 12 0x2b3252bc99a7e4c90544c449e86086525eee891693307949cdd370d27614127abc97a767920b3fad857c9c24a93b9cfc588f257cee7b1912e4d6b656d2a56c2dadca78295b06fa2c364e2a3533278329c54cb6113654a6f6939b84489f254b4545222492d4c92d12218d82932929babd13052a654527122b725c17bb836abc4bb0431a4f7337c36668d8b4994b52a2c297392a7b2d2224965a2f2889b52d44c14969771bd4f26d724bd270830c69799ddc0daaf0c6c1999bc9b44c344b4af9785eabd2d9d95b9fc66e29f))))
(br 141
(br 75
(k 7 13 0x149498ff5319749cfc4953dbbccc20b611638ccf72e17a2d98ca4a4eff47163a7a8e4cc11959623854b4c649d1e6a1113185f49d1e7e4d4cd4f427b63cb81f93f112d29fa4e8f051775265a4b64b01a9eec20e320c63342359a910be5ad53289d47f11a39492926312d88d4e032f)
(k 8 15 0x48a5a1d6227313230e25f61b58fc4698e222332d232275a311418469032d11a40c45365f13a27a5260acf0fe5a33c2948d28967c48fe227f0fe0b59ac452a274104d254cb72d08309263d59532dc460a9f0c6a986e2324ff661323fa9c44e62449aaf7bb1d282aed265bc26a96d4e0b7f2a74f4f89ac4453ea72d016e5b7d25b51a7979444bf493f95c49632044667a39ea0c0cd3dc466b5b0ac97a919aaa725b19e626696d4cb99332df0525f45b088cb3466abe4b3f80841a02636ac4067e3cd01cba4c8ca4a25b53b1817cfe036f2324bc9f809355dec75bb39dc2ff7327aaf4b60a1455ed74606b6a3cfca3d263228aaf0f21e56a2335f23341b98b0c644693a586ca466e7452832557cfc8ca5b4980c9c19a838c949444a4c1479088a559a12a66c452283b18414cda4a4444466d25225b266969e602b7))
(br 134
(br 150
(k 8 12 0x27c8d09f2b6ca2ee8ec10be1fcbb54d33c996e9d2921a4893f89ba24b4a5e9904b499985466e891024c9125d95b696082b49db49a424a92526d28936c141dc419a53e2e54a14c7125d1a23449ec29f2dd1226c1c4619aa0c3ba8e2c751252b5929b1e4e6e51dad5144f95b93939bd3aa3125248a75184b936d509b51a66d2126ee12e519d49be4cbbd1d061466f11a4c8a3cde7a4de0a47147c689ec9d37b492f26f3d09926a8eae5704696cc6a75d8586d3050a9db536137255a6e6b0cbe027904ea0444a942254b47418795260206f4ea4c137b8a0c8650441a6f69564de894655acd)
(k 8 12 0x1472828ca54b1a02a3a8c94a47510bb25e51ca72625ebb40593a28a2c8ea29d12582853aec244bb88d1e5ec1049d1d221124babc935692580b343b96e4a8a4cfcaf51882a4cb1944518bbc16932514734ca6a24040bb49d466b232a2546ea97ca53a27d051713b892dbd5e2549f2ee232f60880d24568ad2bed212691a4c8c161809e6f2a4c959b33051dcc80d267e20c28ee69f5785e9262b7594149528ddc0b4aa1dd5e9fa88bd0a6a7ea2af144a4882a5e495455f0113551d4d133bbdd67a29a4cd460a934e8934bc586ca5455f05608294a2571ed490809ef46af2020794896c5268e80decae15b71293010b9a93331b8b74734a4c28a922050157cbc1e526069a3a029328d959b27))
(br 136
(br 159
(k 8 12 0xa320aa6a7ab5122cd149a29d251c56e8f459eca4829051d2af4693d2ce9ea8ce9a288109b4a8fb7d0e9a8d343e9273d5a973535056088d3a44682d6f693235231966c94a296a56c1fd1cbb608a8c1420251dce93450ee5ca33354e92511b4506ad268a9d5e95520b51149a8a74489764c899a5d474fad67a266416b68105729ce64b88c944eb47175a4949a2a4b0166cbc11e8e265595a60a748a3a347728e97038af51a9d12e1ed320be3892e6d46ad5463cc7488d8cc059b2d)
(k 7 13 0x2d2a8d8465252749dca7aaa30319808aada48cd5e8f2f105809aa0b1ae67fa3a8d3f3b27a3a6022d4cd3a66e404c2947406d27326e53aaebb01f99b973f94e404865de4e5f5304da7a952a3053349ea9e183892e20c144dc6ef599b99b2d13dcbaaead92db4cbea613a53e5a990975193a4bd6ab928f299a93d06351177978bb4a6a29d12251d0197b3414d4f98d2a66b069333))
(br 140
(br 159
(br 150
(k 7 10 0x406cf6f51c3136780a8fa32039328e59e02634b3839a9cd3470a39a477b3c0746129b3c07276b1552aaa4dc67a53453d9c4d4f2b10aba369acd146ab8b791c3da9d5e55c2d6e2a75bcef2f808932c492cf418e9a5e8eb2f0a71ed9e8f730a7519599e8792ce37873539a68e16a7b1a48d3126469acd2c60363)
(k 8 14 0x1490a724aea56cf45cd815797a56eaf351754f87b17680a35462b67a24a5b292368575e92e17c9b1651aa348d1453aea2567a15cb39dc2ea9e0a25c92a0277ab94d1d492dd49e92fc984f4bcea48e4b5d05392e57202771896334dccada035711a4953e12546d76024955b81579013038d28f4d9dad4554aa9624ee0b7d25f5d20a92e36b62ceaca0a93a3b0446a02169516026f0e63da9e7649492c04244a7ad86071aa2a36033b16346a03493b89503ba763dc96028d578ad92556ee29124aad31a93c0416b255685ac9602430a4c9eb64968e5d41e56b2580ded26cd))
(k 7 11 0x2d34d24b3d29e14f87a395780cd451880a8f5b4928e1fca3203ada4dac0faa34f947538a6d9c3cac6033b147083519e65a3a54d4e8aecf5670b1d9c5e95f5d9ee8c9e858a4d9a334499dc5fae82d4cd9ea8a83b3d6c126cd82a8b0168851abc48c28cab75a2a744054751ac72d0a2d6eaaa3b04a6841d6d47aab369327))
(k 7 9 0x9dd44586ab3f2aa5d6b2a4ccc9a8af9f8b4a7f61276ba15ebb2d45267e93a46a33d0ea4f55a5dcb44999a15f519983ccb466cfd125953b1762ecf32d0f21773d9e66735ac89eccc0b77399b342665b36cb69325)))))))
(br 103
(br 155
(br 136
(k 8 13 0x24acd4c4b1921ada67051615a884c959a27490e0c99890ded3304a4c8092137dac1f8b52748e538592667729d26274df71828407275b19b6320a2750d4a8951633bc159a13d48cfd6a4f14e4fd2124296daf264b6c7673de244852a2760a1773f4856a0a2da61b2d4859a4cd551679fc044a877669024cc80cb60b633d866a0b634cc47906630c60b54b60b633d93c416f625b05b18cc669214092d1772182e0caf770792d6429c9331a4a7a389cd6c1b5774d65b6309d33482a8f7786a43334185496a66cfc9f90527ecdb1cb6024f5210d15ac1577650bb9f85493b059893d4cd3528e1fd062e4a95dc365ad5)
(br 134
(br 193
(k 7 10 0x1494242b6132515e11b573a82050557a357642454a12930bca7a8dab8bfaa6caaf56c8451d576a855565471e67a102bb294646a6ad90809281b1a8e83157a9c041bd5240612ad66993149626ef63484176a9a88bba4cce0b2d)
(k 8 11 0x91a5b630bb037abecaad90deca0a5258c94a43a3d4a7a0634a6ca96ab6ee55d47242ad2ed373305da92ab9be462a64a24acd8489ed5c9e8a39fd9a152cd17554c168a109a9cf43bb36af63968c984feca930de2a51aafbdab424cada46a9abd1abb908cc2ec56a7b332af3519b09918ad41422483c285067e84d5d5acd928cd1d457aec8493f27e84d5d262826f24a8d2ff6519b378ee1bcaf5757ab6425755551c51602abe8c266aa94e4c5d59a2b6424f4bb406af530ad9e89d1fd9a1525253a1535956c1444b368a15acd4f6af631539082b6a72117fa3844ddea705d48c9aef539ecce5a4f))
(k 7 11 0xa8a669c93f0bea7b61a9ce5421399ed149f93d3793958cce922ca2a7659c85d5535396ad454b0617698aa4224a95dd665a25aa8aa67f33928ba8549dcde2b5363343491254ab55f6508d5da73490a54489fd4cacccd5b2d90c145893566a0a29305142cda8a522b54514a56854603532a29a9fcb766d5e4a29492b34aba529eab64309)))
(br 91
(k 8 12 0x337063365b1902aea52dc95620b72566c244e59a64d5b210b7d4c832b61a3349d19a8b01dd635fa4c16722944e55545b34ad9096355c2b69f2921a2c456a7296b36a625b55334ad90dbe13230775897710648d264a4b6423349118d3d99a6ace6222ae90a5a7912d3ca0c54a5a4eab61b3314253e229682852b050fe5493d2de173cb5448516cd2c84d54288895a49499c9110ee3da86c7051198891924a8c9199c96c588b2b199692cd4886a84996d9b53808504fe1223fc840d26390dc4ca9314f3f854eee4f3ba855b1b)
(br 83
(br 159
(k 8 13 0x2d5212425ae5c2be121628b274b58c919585113c84596e8e4853b44488e5e72750a9a284ad8d195a84f61a94d8d7bcb89316b2508d0ee3da4d6b19b9c04242b592892c445cf2628b49bd8a392c5745c659a08b9ec8c0ee5bb9c94bd949ad82356a5bb9c660a910cd909195a8afc648127b05121c392a16b735be335521a2d64a2d633473a96913d888afdcc9adee32b58084651b052125a89cc8c9c977a8c960b3d1258893d0e773293478c81a4ee44c9424edea3c660acd48eec9093d49411747a297b1cd6b191115eeab213a88c8cd92893450958887b23632b58084e60a66c6466c8439905116cd3bc952367)
(k 7 10 0x66a8e51f0fb39cc64234d55899b0919a1b366c6673210cab1ade5248cce6be082d4e72a12c72dcb909212910a15260a9e8524a48ceb75f8cce70f23015f4948dcc9ccf64a9097357c60c6948ddca4d1e22594b0d1c3c8bbcf416ec28966a0e1b33))
(br 59
(br 179
(k 7 11 0x22db39cc640752454a0da7f56c95624642b4ff2566c2466a7268cd1a127356c840829ed6a66cb6222aa9c9c40e73d5a8b56a9398293b2772d66c0632066a46b7554e4aaab6414e2ad9095515f66c041b47e5152145ecc334afcf6021cd5a19a56b375fc985553990a2c9da239bd9d6c0b582ab44151b0121831ab466a129139dcc6686d244cd8482235bc6a44b582d8e4b3f)
(br 171
(k 7 12 0x4d51119325ba39ac642b684c955a9cc843360227acd0b9c067b31888c8ac4548a956901888b1aa62b84b364a3544e4e29295564c9ecd1755659b01101b595506701b9cf6320506f69369d9badd553990cfc4b466d55063344dc855a09166d8d3988ccc6a86a95b095885290956c364323)
(k 8 14 0x26b5b105a9c942e62233d284f735ad95392d8c38838852abe4b3da992112149aa7253037158eb6ad0cd4f4a128a668515533d5acb6a7010e22d64a414cd5240fab52e6cdb88dda7b05b1c952251555336b1893556da710c9d7d8bb884267b2da988c9b319319c671b3db9866c2484c16c72556882dcc4898c10cf206db9c959a932a621a8f0b52b67b29b1846ed305135bdc645491946e0a4959b45d18245ad92b3492922b4a8a327195acf44951a2332548c16e63307b4a6c6a990519a46e0b450cd3d866a4ef6b5c67464f19a5a84b60b69244d249492c6ee3bb80cfc4f60a908cd0fa66c164a4f4a4c9492c442c32d8692d88a0ec656c4b64b71236242acdc64b050cd41921ad8cd92c355b33)))
(k 8 13 0x1192ff210ca4856a6a8b146511273214792124383a79fc66ec64f6a65cc9ecc6228c8cdd6d5390890c352d0b93b17388a327ba788c97388eec2d92546456c84d24ed635ce223347cfc07f4195acd969779084f4f2bb4e44193560cff4f19a434514b6437f88ccc19b8309c9a4af66c86b61aa56ac4524a09ab35adb36122542b699d8d062bca156b342374684c861b2320a92ad215266c950d9982d99b250496cf3f399094fcb7199d93313f92c249e94982c6ca2a4a99c349982d545469cc99901a29bc36a8a8f9f8b4c142a60b498d9a4b989fc66762250d9996b10182d4e365b96823e7ecd12a6697416a3116d1e414cd8d99b99866cb51b19b3334d9468f3e4b7561cc0cf662eee68f9f83fece3613b053349599b562347)))))
(br 102
(br 128
(br 134
(br 147
(k 7 11 0x9eaa4aeb768956492925a39a4a2afe28b253b849cf533ab9895869229cb9a4c60d0264d7b4995eb21bc53aacbe94e9314a293334995e8f7728e9e93d508b4ab33dab8aa96ca1a4b54519474fd49bd85de7b6905744d649e8a1a3c24a21274724a95aa851e3454d844f68f09c4d945652d849970bacccf62dd065f149ad949999deee51c5556196dad4f2f)
(k 8 13 0x15f49082e26933f0c2d5e6e2a2af5e4ad889bbaa6661dc25d261e4a718934a4ceea925f09126cc8af284a3c4a12899fc94b29895a577a39110d347b590955c4488952da6a629ca115a554ee9d0a39fc7729d4a5ba24b78cbe6c52b0abb8beae25c5a4e647a3dccb08c9d5d6984d4e5e554b09270528e4986f5728e52a8c284a9141b0a26d2a4d167e495050c2a506f11377828b0a254a11305112a5c4aa414b5797905152a5bbd24348ad224a907928dd5553aa0a081cb9e410b3a56945b0897d57128952da6672d))
(br 141
(k 8 14 0x4f5452eeaeccc1ee6656ece24d2e24e4eaf2b61a3a3d165e4f55d99c449e9a23129347863125bfa4c96a7a4b68e2ff25bbeec318bf2f4b9650d1144799ec452d5b96f0639792d56d3d5be5c3c93d4466627a0a5c4cf5533396ddc23672b784e73ed1d951105e5b92683add9cef5327254d0992882ce459c6e28c96f6a293d49406e8d54ec3395a95f4ccafd9c9728a28a1baee33a09672324971277afc9ee617c49a5c2bf254f6ee24ece77093378afa4cae2be934cd67092d7d26adc9cee4bdcc30a7792b1a5aa8b655099b5bd332b767126970199dc7bb9817d96b6594a085f7349c9d5e4ccb0a7a57232346b9cf666b39dc9eb76514289d65e9788cfc59e5e93a8e9981deb7672e6adc9cbda67471b94d27a31b3d52a0a914cf1216f05634a0a0a9cdeca3ccedf49)
(br 140
(br 159
(br 90
(k 6 9 0x752ac2189ea9c6229cee0afc95392ca9c1ef126157a342bf7730939147bb87916c96f60ef25077468776a9e48693)
(k 8 14 0x1427b0a325cee1b542b11aaa292207e8b09792decda93122a2aac29c694b51a2237b2b79314e5246d93dcf5a13b929b46656250a8ee223c3c9635ecde147bda4cb19bc9daaea3a351e5715ea3845d1eae4717b9795b20a939395b24eae770ee0f77351818d1aa3bd8165428da2a9fa633145b78ae245454596708da6a8f6f518a755c61d4f47d196fc98692bc9389ed5e5f972ae770d5416d2a2ecc25cdaa282b91eaf93ad957024e8e5725f2e5254e29c6324a933be8c25d4788ecef61dca112a7514e29cf6ab27625cee1b542b129a4ed394b892a8d4596a36c655cba9d4a6d14c68bda4ebf272cead848d355553831a8ca49ce8f2f0589b5121b4594a850912490b261468b11623148c96e78514555c0ef459dc9eb61aa5151a1bc8f3491e8e07d82a440d5a498d1aa327696d154f6b))
(k 7 11 0x31b451559ccbc4e5753a8931656a4ee0a0e28d5768b270556b7052b745cf97d61c6660aa2dbf0630ab4c1545b18254d1c2d34aa9051573bd56b62f785a689d66495c1ce446cb65e23c47b549dd142a8932ae5b6ad564f49))
(k 8 12 0xaba345bb9d2440947518a5a4cb45693b2a8b29d6ba0b29b4eb6928e7e5d53913b2aa8ea5a4cf4c2a769984de72b531333968a8a769696424ee6568b2aba96dc499d4512a9093ad89dd6c5ed2653b082cb7b1fa4d5b399f8296aea12af2d07f24eaf37050e16ae285b336cec24d1a54d4d50849a345e69a5cecaa1bd844a34bdd1d462e72f08f2bd1c28f91bda4eaf3f84c943ca7a25cad9dc14a489c5276108d0bf1229c34942933baa4e99f95320b491a25260a56ca9e1e7b392c29c828d333ba9e9230aa70a79dd268a2a64a1475392f5328e28a8da4dce7b3f978083c2aa64a7714a74899c9553611d21579ba0d3354cf416326753cbcdcee3a499aa6c22bb39052e2666a99ecfe5b11))))
(br 153
(br 134
(k 8 13 0xa92544b6c2890a52185e99457a5aa38a9a8ea8e0d9fb1a26c224f6144425b6144d567a831692a6222aca5a4a441a6d2548222434d6d2792a4259a937a25060fb354895a9d2d293969aa8b49e41ed5e8925a29f2d31857939834b6d347419212febc89f982496f22d4489d18289a495c51535b486524b81a4925a39a45449e2d279526aa7b48890cdc1bc1befe695066e3046095f89cfa2410692d84bfab741cf9419baa55a93)
(k 7 11 0x9724a4b565569bb4b8cfab5395ba4c13956abeaa1128313a91a4868d6ca3d263614d49b445b42bd135549ab642554932a291312ac8a8ac693730d2356b22a7659c979121b2ce562ad92c1425d420a1a8ddd614f64a1a2970d23c9254895e8e344c116ea3c6e720fa91054a0ec61be733d14717b2f41b453a06517732c95237309a48826a464b6106324eee496a69785deba83b18599ccf54f11))
(br 88
(k 8 12 0x17b91a92194a4d864a84ce412f46d3fa4c164a9115a9c9215d53912624d2d1639dd6c49a43550981ea5a6f242653092d23ab6122f4d50714ecee3557b5b25e9695f356924b4eb39292526721e40d4a49970b3f92a44499423549dac73512755389211aa19cfe4aad8ccf4272a1ada922f78527222692911359cab64a13f9ec9c5544989b5b9393f25b5d1433592ab6125249f8cca3cfa690a4c1535cca843f8da14249de43fd7ce212619cfe4aad1094e66a2da5a19951d55355e9d44fe764957a29c5b17a614d28fa4a463347)
(br 83
(k 8 12 0x4344992f14b8988cfc9f9172110d4465a91828d764e046aa65192c452748d8c93a5a25b2f10c93a5b6144896a4e83848d54bc2d50d38dd49102f52db5d764e2f486cb65e838cd54908909666e050d4f0e9f9665e4bc15f46dae7e30b499185acfdaa5265e598c95328e13390fe29351489125243a9493f89fa35473d27a28d0725848b092f418adac683b28934bcada0e9327112177c2a24bbcf5072d86886a5a2c291929942e7899f9870458fea628c91b9cfe5e21a41a5f770eb3f96cf6224fca4cbc4bd8d28e928d28249c508d33fa495f27b49468a49173f49a441119ea3439b567e4fc4fdaa5ee84ae2733f1ab27af9d43472db595d21b2d2ab4993a0e3347)
(k 8 13 0x798935692d24e8ec993551ec656c56a8f632b637ab9654d5493f8511f4a4cb547270849c424949424e2832b65a0a3a9493895d497ab64f0d1779ba7e2b7390952467f479784e492833cc4d4fa49a4637110a3a3ade1feb61478dcd5224d44fe6ad511b9aa4427f6f2d2689446a9574995e5c4625ed56b658c5066a6ad1f2275389391fca305b8cd26ad0b715eee46e6a914a89725a7756d2315da39231b17a3e92f96856e8b1b49c9d0719)))))
(br 106
(br 128
(k 8 14 0x4f53fb2c6c9a93b27ab1d5e7f192daae899d4d5d4fe7b11149938772773527aa3820e0e5e346774915727a9368cfe724649f624a10939dda24cd5d5bd26364dca725e4149aa932f99a36b708d5165ed188a749c850d945871aaecee7e25f350ee49c9c4f4eaad8a394f6d0a7b684ed6ca7c69de7609a98479b9cf4a39399dc15264d49d0993bab449535b98594d4f73d50cfe3241427cf36525eb283caca77a9a863646cc69369a9248d8d127281274234e21853a90d3530cf67f1909fd7546b925e26a5799868cf6361554e9dc92d74346728ccf67e7988ad44199113b19979351fe4e29b2f26b276892716d9a855c515bf072fa6c6451893cd56277a49491629a8b18cb467607f3ca542af3f9a80fb5d3ccd64e8d86d92ac52709)
(br 93
(br 83
(k 6 9 0x2253d1062a43ead67b1111203f44cb61a0bd2cad45cd3f1fd1e322c6630a8e1ed72f0ae11b3d31cfc274c73388a8c4e90d13a6089d34886b043aaa4b6899689fc644ea262305)
(br 147
(k 7 12 0x51c2451d498ca0a424518828fe2e48951dce8e2a67b0d2685f55186daca4a4aa888695cb4e0d6ba3dccb72d1466093d1635b8c84f924b128e12bd10929259cb2d26326f588609530d828d14351910d3ccf41b67e25ab28ce922f65b15d2b6b67f84ac49b8af93f4368f731990dc1c14ae93)
(k 8 13 0x15925f333233d3ccb44bd3d9fc642e6939e83ccf4a39987928c18cbe9d97c448297d2d85ac164a0de5edadb312db5dce3211e378f33d0b592c16224b44d89b0d09b2349f82c466654c5e87f1bc7988cf45265a34623058d93d24b7344425b05928bd8c847a8c4f93b0588e6c0bf0523292d6f4624b3d25a92c16e69315a09982cb61a29ec1a8d0588ccc2f632274d9a7e224643fc469e25b0d17b191551453b112fcbc82888ecc662b73d4cd271b2bd1c4e93f03da9cb64a28a51a5b2584837494bd0a98294628f332b83ccf50523cb61a29286a8c9692d98c14a3a7a2a49d234ad8b5a9a7e0a471464fcb93c88228cc1cbe9e275479e92f6895e2337)))
(k 8 14 0xc14f45d52a4e67b110ad02a30d37a253ec19b85acdc21a9f6096b472b91149420f2f8d1bd2e5242258254c356f050de8d95b5244fe0b318885ac6c0796897c959c89ccbd330934b977a3c6d06151999e46f16725636a4cd53f111424e55b688bd3443f9355aa8a9f1a29aab4e2293454a92304bece7768c6d07199ea744bd12254a38884fa260a2731117b191119caa4509062e80b27551cfe320599fce60ab59e820e5a892e620d13114644656b3d09f4e888994a2c65829502fcfcea418830284595ac65099fa1a752ba8c4f9112662dcfcea09cc467f3d13b3ac656b05a3a9c9c95a2a49ca5ac19293f3444fd26365543464e92a7c4d692555499389b2e6752e656af64b478484ece423656a4c9aaf6125a45aed3491361bc2da7ed73f9689692da4b0427542d19cd1e32b1)))
(br 104
(br 130
(k 7 10 0x1e491a36a88b9a935590a444dc8d56aa49b91ba39713b8a91119b8952eb513e06d9ec255ab12360bf2f8491b11b4993f115a88e2bd49093b2a93210b69d6424fc795ac466e046e26a35b0b0ad4af65152848a94255a2ca9327d6aa12ca41abe4ebb2362bca4c6c4ed5b19a2827b3f46d144695f272229e8a2cf499a36931b5489e95e88c6c8d89393c656b01)
(k 8 13 0x8da525dc647495b4f66624c27c932bd1c2067f375d88c9e41e4fb2f4ec449789ea5f3f8cc0427e425943089e9f9493a04ec45192bcbce926e93c85764845d856e437556c2562133515260e949a7446e8e9baed6a13faaa4e431107146e6a20c713a81c53b1b31238cfc3899359e3656e4f5d5aa8a2ee431903acd5625d9e6176790499aac6c62ece926a7926ab1a3c267abd1095ea0214a11b27a8a742766a4054aa9093c257a1144667e998b2dd64e754e9e67a07599c444cedeaf28e2966693abaa90ad5490126480aa53b452524dd768082bd3b353cc265e07557ab44c8f35505fecaad0c288d55272902133719ab5260939b882611e57a2f42f4af371312b57b273aaee430d))
(br 134
(k 7 12 0x254911054987726d3a1124951b210e226d121126f4ec140de1e49b26e6f90a2526954f824a8990846aa4219254dcde8982a4d5b3328e15b2d0f333aa8ad524aa99643290be4dc32899a2974792b8224f2bd5382251a56cdc4d8474497a7913724e08e6f25a579babd1a13794ab493a7ca75e996424449325a929259389b0de49890e149a899ba349b86f49ab60abb)
(k 8 12 0x11947ac48caaaa2a253e465766513f27f478c9d490a122c4aec642ab293ac84e21620713ad5643299bab499828f2f8ccfd2194ad43b92a948a3c654e2542ce6d49896d1c2b8db3f84ac4ab813cae6f49a6721568bb0ad9bc845d85d88999d66224a44be7ea3aee3279084d1c8ca7d4e951374a43295a136e7478492914996823e4e9fe159faed1e32b15ec944b499c46622ee96cccadc6d5a28eb125a4dd1225b4756aec5451a29abba35bb4d896d653956cce4a1775113a5682dc96e64967696824d1ead1258891d7629a952329d53d1caaa62234ad92cce7e12d25a93a264a0de93d955abb04f9275da251a27c2b2894fa732509fb997357d552a26eaf16996ac4276a6c9555938accb66e9356cce4305)))))))
(br 141
(br 128
(br 185
(br 150
(br 114
(k 6 10 0x5c54da1ae4a48af85cadcafa9aa9b8e4cbbabf5d99b3412e3f5889fa6b1407f514b5afdc424ebf49a185b5fc5f0996e91a731fea6cf)
(br 169
(k 8 12 0xfe7726cb2849a64ba09354d944f4f2b552b1c4d96ec382f938c8aa56226458933895267acf0d7a1a4e49e5e9086930a90882995a60a0cbdc49b97b756e20b3b1a19da0b692be25567b8d2562c12d219e49e5d5a11b650a982b3c6249dda6cab112f5c8b9a694982a7cda11b651365aa7d76183052c46789dd956279162678974153f490a52c67612e9fa68b167ae4a6c50c5678975b8a5126cf2843185ac759e29b2152dc55245411ab54f962a721e14f415ab3c32f7724ab0b3ee214b714ec588b12bb3e7aa9cc8cf43cb51713b852d942354ab59eaa4a6a7a4ed4d092d3643b72b9050b552dc5062956f606be89c49055c4ad20a2c94c57d625b99e5346254db7c3f7a7329a41465f0243edf4d52905588c3c3d9e89143a68d711a62a9e0a9fa4b34e9)
(k 8 13 0x57caf889bb9775055658ccc4f4cda0963431112c498919bbd968a0932e6cab153686162cd0bb93d14314b7c4a334d97d9c65e3ab0866c646251966852ddc46e258b67a68bb82ab975ba62586ef5f8ed442a4226be496c3896684c9cc9f62d366628acd119a28a93154b650d7a8c142dca94659a11953e1d6762d367721067c7463d05ba53426d2b1d608b7cbca6ccd9a29b332e261f42c2860aae9b2f0bfb3463a18b8d9d41cdad631458b345c63aa6b065fbd3994d1452b5571d10557e9a2835f4145babea1d354a58849a0b4367b35120b396f2f8eb0443e8629c4669a90dbe5e29ad799b3411b2f828b3d0c236cf2fa6b153f49)))
(br 110
(br 157
(br 83
(k 8 15 0x2ab2759ccf93dc3c3cc3a5c9eb0e2ab9f313b7938b750ca2c9ece5b0d516305c0861d8b0533eb39deaa0f6530b6775282dcd7054bc2dd9c361826ada50f20a589e42ddac2058a3351a304ef5507b298eea50da33491359054be1e0f2950ee911aa852d92e1bb28cf22a3cad6c0c642158a608429ec796694c0f92e2f76719b272d9dcba0f6551826313a8c8c13b9190b6771e9190b6772cadcb59053c8971eccf2992f16425cb26b2ce5b3bb14e749232989190b1488b1bda67ad141aa919c8eed9a6dc39aac60949c28c4edea25b0c1182b72d919559ae0a0b787979492cb4528a2dcaba6c642dcb677b3cfc6aa0a9f9052e2cdaf8bda7aa913d30adc30c670e11a399054bef6488a921eb71ed274e0af051dc414ae6b27a82863bf96c39aae4e5155d0fc236223daac9e95e5ecf60ee1bded43cd96eced1)
(k 8 14 0x62dfc628415825f2cf5d16268da6871715d0f38f878a91526dc37628cc2959a2d53a0da48ac4661225ecf6c1464c6acb450fd7c525a2b7b38c526cb78bf4c0d749bd8a4d8d7f4b94925cb393152498d9ef65b15329a9ea0b493bc3d6e4f498882d454d8ccfc5a74e25f4d06b16d9b05bd866a34a519a60ac46a846b34b7d68b79f9aecb496b9492d25a9626290543d6f890b4d260a21f491496a9a3699edb62f6f15dd3887d25a73b93d2f72f19a1857b97cfdae0cd22a669ce924f5053226bb4db62f3316f61e7a052d261e7766874dec31f499e97e4e2aa63488c3c93e7e92cd1522dc2fc9e9228327848c38bcb6a877fb4cf62ecf))
(br 151
(br 164
(k 8 13 0x47431f33053040f705bab3465e3a31e0b4529a2ae0a29ac516f8ea9ac1b4a8ba7063e660a535825344ce0b7566971077cbd9c529c5cbd4e8a18a65d836910a10ac7b4c14294c1b48ab156950c787a94d584d34b3aa699854ca3711522156f05cbd14623142dd3255c2462da44a8812656e6ad342159b05093e5ecea99333585c72f1d0b7cbc150b450ddec84887a75ae628d507f5bc74a6da45c5aa8ed1582156d712258c64c52224696213a7740add9a7310a414a56390f6283172e538c535aa46a852aa58e62a168a294d50956a828a958f4d0a563aae122151d11ad51e64294d6ada4215566a879cfd63456085bdae2c54e93a34b7aa4538f33bb14a28a55d44098e9a1452096cc75590f2360ab766d941a3055b8932ad62f7)
(k 8 13 0xbd94e5ed27451420f319498c54654f4d15bcb853527692e9455a85ed274516e174bcdecc24655f4db3b44505425855516e4f5536349b947997b1aba5b89695c67a5ec49d5715053a955e2f64cd049edc50549d16c20ab8ae5c93cc425cb716ed7cbcf6b6105369715ada4399273156a993a6aa5bc5798c548b6cf542ab085b49452e82fbd8c124441b1eca93a6cfc8e8cd31d4a1e5096a8516e2a6cc45c6dac4cf5424c56d30f7b0bdc267e534b8cc6d204ca15ab315568b97499314f62353))
(br 153
(k 8 11 0x2a2aacfd1749c7419ab7a6866d86a311171c896d50e7a22f5b22f43829ee1558291d9edc49ed34f3690a0d14a2dd56245e0a7b830722b122e12341ad88b9748b9ceab051a2398d55acf4f7cca644149eaad4241463cf4f712e6382d97d6e22e19b3f34683915ed626b49aa46a943286738b839dfc22a66db4e717b589e9ccd5a68cd0e67badc2e8c7aaede7bd0c0c224b34e67bdb4548f715dd4c14be415424145751a54aad9a34e5bc16de335059fdee8349)
(br 147
(k 8 14 0x60c146a99a9ec251914a0fec7559050fe538be17d6f3d67aa428b5f2f665e8b538e89eadc358539ec362e9eecda087b98c65cc61fd5b3dc5c2d8953d8cb8bea6cf14e2f8a56398223429a459aabb28a9c742accf668cf9e8b3982956a8cd52d944f4f75b867a0429d569166d050a505653dca0969ade9c668c679d7c2647fb39d266d4cef4913f19b5b0c62ba9d4a1a33d14f056a822e6f0be5c414b6a767abcc493d3347ba122ae7acf0be66ac445d53a4b56ca13f54d153d82829d56cd05295f2e54cab53b1c2a67f22ea99bc3d8bf2e1576313617d4cbe0f65353b3e82a12ba8a868c64aac5c29d9b490d18ca2ea4d7c19ab11ff2e2548296c8353d4e8216f6717c54c9e09d245627719e5c1795f20b6b19a82d4cef5b33c3350657d56556a633c66a0cd60cd4198c8cabeabb3a9e7f11)
(k 8 13 0x514badb44ca12099de9ce93512d2a480b6a9b2d156e5a4b5b68a28cf489742668a489cc54ad6a33f15222e63578d12d42e2cdb28855aaa454e250949d0c28450aadca3a4f7a482c6caa6dd4e91ae33d522d2a95bcf62e29b490cfae88498454b3ecb1718f67165a48a167ac46794957d62f71ca2cb5d8bcf6866541e4994dc4424c6f0b94ecf59c2a58a678b8945af9dece2456951722b13a4b48b1b29aa889518ecf67e169514ee2235d51722b13a4314ad58bdc23a2d532930b54ca859e2647963cf6a731)))))
(br 130
(br 157
(br 104
(br 85
(k 7 11 0x8d18a9c19ab7169b6c5e933327a544d7b796d0a9a8cf66624448a3448b354e6901537fb6aa31713e15146a44d6d7b7819a6bb684fdfea31799836ad493b3427cbd9b59a13e16e34bd93f614886d5aa354e5b01b6c67f0ba5a86e5f8b848cf56e6dc236ce18d2ea376f9908d1bdfd4e93)
(k 8 14 0x6c732245ec569cd3249b5424d9a26ca724f169e9aab708a9f562608993050a08f155691922293e2d9a9f1360ef2729d262a2cd1263f93d3baa54a4f43bdf42da4cb093d1f4a0db6d22bb932bab69999eda6b2790b4d9eb3194fad4b383da4d6e1ad4e0cd2436935c5c5db5c1c4d61dc52a14f6a78791709b93a2edfa4c4f9aebb198a70ee590fe2954e8526c1aa855b8914f9ac53821523274faec8e35c15d674f807ca4e66ceb7e9a4c336cf91d3e3d9212a466961526436d27b518b8a50d6a49612ba7dae27cd54f56f6f0be335bb2ab6d27b518bccc1ed6e334428b2914f94a1225ad84b12b8b5132856a8cd584b111c428359a47948a7c1e53eb516a9cb68d0bb93a2e137212a6d222e938a96f151b7c5c334850b6b511aa49feded705150a5ad9d77274f854a4e1fe2edfa4c5462e1127f6bdbd4a6f))
(br 96
(k 7 11 0x16f05bb3a9cd7176456caa8c9c256a207bb4a45152a2b49d345aa849d2249cd369929555345b97629a5b2ad4f8d08d5a69b6f1ae93d46333f1592a2914987f0c53fa67558a8b4d0c27d43dfa4c5adbe4b170b6da69a2eeb20b6c52be7735c246a31709fdbd1ab7b084969b6923459e7e2cf3fb785b539de3321)
(br 102
(k 8 11 0xaf1705b5bd9c5886687927378466ce5b87cf624e1f359dc14d3fbf18a2144691e92214464b68d5b82b85711ab71b9ec5b9495051a2928d8ca7dae27f190662f68d35d245294318cb62948f6718a35e93170d546adcef6f1a53b91503bdb48e27cb755d262f3321e11236c55852d844a4d610934bd1b19908a906bcc9673d8b727c8e16746a4e6d55c667e5351514a42962a106e0f84f87cd6181cfd35852da34488546aab6a34a608e712a3118caae92a7)
(k 7 13 0xb652453693214293343d3a27429d3a8915e11d0a9922a1fdae795d9ad2ec8cc84b4c5c514b6d46333f5ab54b49629088ce355d132576922dc3d8cc84a482d8d631a53199649b4f87358c55222d28112233286c6d44604d23cc9b48d753a2dc5a449c5692164b190e9c5764e275215b84896e593cc46ac54f7b15205695d22b190d94f20774c89a5d8992a3199fa7d6ac5))))
(br 153
(br 164
(k 8 13 0x17b6384fe8a851113c9429d5bb544f92f27cd523a1e5441ee85b58f62d72f23add0f4685462e13e931124986c264be6b1ed6e8516e2dcbac74183f8bf172dcc755b440f647d38b12dcc7bd82e8634fc5c4893ab7468590bac741b145365e25ec5d38979dc4bce71110a235123b9ec1dede16444a172e475b855dfd2f0c58897fd3974bf8ab2e87b2ac8f7b638472837f7b8a1444a6926b5a34a8dc41525be255135d6c27f3e11a4717c5470b7f35aae2ecd)
(k 8 14 0x3141ed06d10c69f1a26aa9c314cd0c69f3bc5c18e4f4ae2b33d5bdac5b9edaa27cb716e2deab6b0b746848adcee7b090c5d1a72aad825643b96b565128d2a59aa11ee8b89fadcd7a9a356a3173d8d13dd17558b6b12d19ec44b489fd0ebe5565e2a55d2ab21d388314e3bae35f1554183bd36bf2113222552066aa72244955cd93c225072fcbcfd6e0b7aa943af85bbfb4457e86c17b89faa57b0a96698a2ada21a4796a97497ad58e2d427efe5b0b72f8a516b8d3ba0c3f8beab15f546aa5642346f2feaba8c7686c12a26368257cb73585471289aa8c4af2acc74455625e71b41a1b34a8951a089f3589f2a2acc744fd068669c9faab162e93))
(br 151
(br 164
(k 7 11 0xb78a517b46add0ad1106c50bda75aa5b5a232e2dd0ad517bcbb467f450bd9e56e5f54d8c8d75f48cd9cb695b0f0ba36a9ca696d5399724c855ba35a243c5ba3463a0caf1792a50616e47594f27762c8411ab768b9454ede32eb2d4cba891c087b16e1ecab53a355390dbe9a23423642189b3e8d87b2a9c5568a0a73db2a771262dca73da36439729a236436f9f863a1f752f6466eb9f32e8ce06b6cd)
(k 8 13 0x49d4c1b6d2095c0a356d18ecd8c989066e353eb8c662a16eb6da4bbc6643552d2335ca4545c632cd03b8a79398f1966d54638b6b5f2f5b9fd040c149c84c530f6db4889c48d133446b04a99ca57a6466a2b7913e5b8c5242c13d95f69b0868e42a0e24a9de6b60d13de7c142b73d927d722a5dc6aa9cb790a343555e18a68a0527698cd34344c14c853532b7bd8e95a6da057de5a3672d274cfe4e046b0642b49d36d068e5d794c9d327aad1454d274642d67f696a854d1424f8927eb3c662aa293f59c37e2cb8acecca0ed2930aac9e7e4645a68b27b3abda33d))
(br 147
(br 159
(k 8 14 0x2d251552c12d2d51e6378f63588a89f63522b4824d4567a291d76334d55386a98c730f611cdf9708ea767abc15f3d945b5c65aa514a8919a2db5820f655aa4544f6b5854d443567b67d7e831966a84059206a291629a25146291960d5428b556a95162e353a514b098da899d1f68b19668c12a5693a46089165ca0e14a29f59b19aec4416ab49bf2e3355519b6115d336c3a10cdb0844b36ab890b496b97378ad304cd358a0c64475a266aa467710d607919e5ed2474c536ecd54d9766624152335aabb1d18d18a66e5eba5a45ab140b5226bb8d65e32cdb0d0419a60e658954ad365c786f0de2f94520cee4f0c51790665cf23342fb448524b89548cea6494852f6344c1449539923a19b25548aac548e8cdc6d4513890916691a4499e5ec89588cd214a2af7556ac66be93)
(k 8 13 0x32293394aaa335d22a0f3550b568d859e06755cbc5c6794a5452619a635a319ae9ab8b83cd55cb5f115668cd5a40f2a766c55261798a98d44b342259aa1aa867b344495131acdc284fb16d29392d4c0cd68c6565ae8b2d76b6193b581ed9aa72b23563315af85ac448cd96eec732ec695957d2629d6b24d5ed1b398d2b37d2d2932b2a1175498d1354acb3622304a93323373e6770f59332c3de5435ba9d141b5ca24d67099adc5daa13eb5d9c549512d35b8b852ad591576822ba72e3ca8ae35b31f67aca4da33d32e6699719acf319ca1ab595a6a619e29ccf6898d5e2ac0cdbcd16ee19b7931f598ad4d420a0b472f5d63cae967eb8c9c7541cb83342e336839706f668bd9f17020d4f9f65ed20ee19a689aa5b53e7ca882de7e8b678ad4d2743))
(br 146
(k 8 14 0x31c346d215f4699a62a4ea3170a9668a89516299b1749d4c159a8b462e0d549d46a73d16731848d64af4988316949ade5456953d9ea62840c8e7ea2c6d3468da6ce304b4a7efe932a2b48fe0de2c4ef671676683d608bc3bdfd27ab0a8b46b2334d154857d4569bb8a106e93bfb3e2f43242b499a7481bcb567ddcb082dbb86ad9cf6a704fdbccf3bc5d5e0cf66aa49098233c5dc663d9dd9b193a542232a7119199dc8c96e0d65b53e1c2be2f6682c4c7668bd522a219b06d3170a8848ade32624a52bed38ba6aca59736224c0b2b19afd9d273f)
(k 8 12 0x526a2514b59f85ae6686d52a222e63a184896b172a3534fd260a58ad445c68b3fa4b442a68a2bca688d608b766a4cc4a643169a5355f69b08772355308d60860abc6282dd371d24582933cda6aa5b4b6a346ac8db3dac2cecbb3527950629abb15acee2dca70f45396e5746d3632474c0d348e91daf96916e8da6b445a436a35263bb1457cd5dac8b9bcafad6833b9616255f2b659d4f6b117b6869347034d46b369321))))))
(br 135
(br 106
(k 7 13 0x3d89e98cc7a1cc44669a119a6c84c6a9cbc2beb709957c6b3b95f5bddc16f3d99c5cf615fa2c941d41fd73173134d419333da9a844be8a2e32f2e28b95931ccd539ec445355fa1943988449ae662bf25155536332fb38ac96266d14accf52fa98afa9b314f55301decf19a6cbe4293232a29879e8c389d2d71f3daeaa6284634c6e4ebe2de4c8f69b191333d908b7c85552ba544cf4c96d10b5199cf62f3b)
(k 8 13 0x49ac4d11624869a2c4a4cbe220a991749ac6876592b1459cee126a9a2e77ad9970b28b6927907729284a42931e8a4a143ba4eb7555b953155c3b1f3b6784fccc9d959526674508bd6d194f8a4cecc4873cbccd6f3d889250a4a256ea189354cf4236922a67b1124212146e25524ecb750e1233f33152d68b797c24aa94229d1a14e8d9dc8469702234795b8792ca085128d54cf6934d5292f121c9cec15bafd668a11749d64c9d96872511a25f975b8b8c5d3b13b8bb3e864bd3b8ccf562cd))
(br 140
(br 106
(br 144
(k 7 11 0x2ef3d0cad5545669552f745c6842e5453abc2b87b53a8430481468f2bd8574fa4e9b3f05cdc67e097d0e54af284686de21477a48a75798c2ca2f2ec6265453e1d3e93a6cbc30367594b4dbeb22dc84b1b6731b3fa2a7a59d510a125ce64fdbc2648e16c9950835dbc23a9c23add1a0d653dbcb2b5d2e3d1ae29c1e6cb6fc395e9b3b)
(k 8 13 0x24c4f6e2afc9c264c62ca93a6cbc4953bac863a2a1e56b279e85cab33d42417b8495b69a6c565e24c9ec9c27b5545484d34f33b1269d8b4cf6aa0f33b2f657a4e9b2fb3b445156e334acc548a965b4cf6de4556b55412b8d84a2ab4a348aad279b384e99b550516be9dd559a0ace14acc568ab4cee7a8d2be9d8c6cee2a2d33b9e9e64e276cd4f43e97b5d59a1a26b0f33b2debd96f0f281b498e134d97d2455682282cd19b550c6e554166d16be0a724ece13a7b0363da846b6aa9366d7c24c7a9e9452842258e9366d364a2a257e8a2ab8d2d4aaabea8d175acd0bdc269a16aa702d7135553c9f1a2f74db7d9e760d7dc64f3d524112c7668b8a765c4bb693356b5513bb38d759ef605b44a4d8e21279b4d365f3f))
(br 102
(k 8 13 0x6b6aab098d5855106dc6eb64a19d58526532bf252beb0cecc686d0daa9b0eb68b3f048c9e2b491459d88adbc19faa96d7bc6cbe92125bb9679de34a88bbe1427d272513e3d9573bc6a4431b77498c8ac38d5475ab39670b3e35268aeb677459f8a72762454e14f3fbb9b325eb69f25e9f82e9124fcfd2630e579dade434d046b171a19f7715f2bb975467f4127e5245869259d273fc6cee8a27e2aeeb2f9ec449f89fd1622508d72ba1ae7ea75580ee4f8ccab9fd0424d5650dc45a504a0d549fa7a079a493b12727bd9b4c7a0c549d849942555569dcfe8345cc860cec4ee2a428eb3d494486764fc8ad268288a3436a9290a846386b6b85d0ba8d53aacf6b1)
(k 7 10 0x4fc84b1292559594c94913ba4d65631512149a82505621e56a4bc5749d9393b2ac9997d04a09414eac62ad119e2ce97d34cf469594bd3212e46d056220c8d2be678cf36ac4236ce2929fa35633b020526574695911b4d9dc868a276ad93f4ed6f21504a188d242514989fa428d9dac64ac5)))
(br 160
(br 80
(k 8 15 0x1372713692a353d67b94565454e93d0b4dc67a795a8b14bc05d1e732a530ab98ba933d8ab548b93354c92cfca61d371204ee22e932ad3b1793cc968654c5890214c2899eb1212a5c69b4529aab514e679151173c8ee44c953d49b1c15e2e65c17d27430b655a9ca633c6b24d5a3dc3da9c1b856933b9c427f25af93dc88cfa18d50a644a954e479393d067cfe4a81548d752499c5ca99499994a02da9c16d4ecbc9cdb5345c29a798a755e349249e1349aa893e34a4a45335167e5324ea29970572da9cda1b67e1af4da49158ba2445d49aa9279f8bd9b5170851b6aa5164b3f127c6a2b493d9772c44257716d34f3158b7955bdd24276a793d4d172d9dd1acd)
(br 90
(k 8 14 0x3540cd67d0e4a0cdb1b3e4f1725e669d33f2de4f462e354e3341671a314cdb0a9e4e5753f6b86acf4c6b362e0a913ec5c3a9c6a9a217d9e4fc4fb454f2713d6a84fea33366b5c0f2d59e93333d9b174293d1aa978d59e9e415dae998d5112a55397167b34ef3b1276a8a5668a71d297ddc7999e53c9e7e3544fb343cc2f971aaac8b9669de2eaf0a63b88e95b31ca8ad2a554cf429552f709f4d88124a8d489e5a22552f6284db44555273b955639e5aa748d10771983ba067e68de44bd433182deed2f4688d2a6d5aca24e903ba964a33cab8e9459d840c949edd712a966a4c45d45669ee9788d28acd2a71db08c59892f127bea3b593a6aa13b8bd467b11)
(k 8 14 0x4f5250fe2a48f2767b94a2854a952611725d269d8e82464e931222465ea527a49a762ad111a236caba8a6acb8d30a0a99ecce9b755294319e53c9e2a72829915a4a446788d539b49ea8a8accc5bcda998411154694e9206b6bccc46a9da25b9d95f1d33f0da728cba0d6f2f0ad36a125ec915cc9c3693d998534267f3b127234a656871102b717bccaba14daa94d3dc6a348349428c722aac953331522a6c34514e5b8a793817cfc14e8d49ca7490759391ad118dec8b94e235499789129cad5153d9392f0a92f94f270d8813a4939494694d3d02d945b88d1521f1537111a49515939b5a224e7114e8d2997429bdd2622a22e8d29ccc22b2729d244bd6e172a4c9c25ef6d1368a4a7f2729d846256da49338bcf622cd)))
(k 7 11 0x4698b15040a24e966a94a1ada2b6b9172532b2896689fdb66245d3b2b2172ac9e6d3271713c971509272ff179dd467a28a9fd7c5c8b9afd4642d512133512484cd33ca55c8609a245d276a9e43c8cf448cf5cb355e4cc9e9749519a890ba3152a990bba9c4fd9a97c9ef227e49e5ec1316d250eb27949c7425f593a68a3a464e3a62cbe7e25f159da7b11)))))))
(br 161
(br 150
(br 114
(k 7 10 0x94ae3771dc58586892ce54ca9cf493bb8a6d9ca68c3b8ddf5e58482a5367cda0c0c5b496c629866d186b5bf87918a2e4b161da461ad6de27a2d5124db0c6296b53bba5c54cb0b2f41589456687308e7f24c2938d199dd9e4a4ad12eae8b525ee29b2e25c4ee12779b3d85875f)
(k 8 13 0x504dd18ab135a33c33cb8afd363a22d62cd4f415aab588b2ac58a2b5190992ca8394cf5ba534558baa04d251d87290abbbac4619ba2b5571d66d9cb39621153763a9560859e9a58a0a9f629a105ba04c655afe27c9720a89a3ccc8aa7244b1c20a89a088914a5851b9f0b72aedeca889b1a069b0f66d248e8c333cbe6b85ba4d5a476c2186adb381e72256ac2c3322cf589992a458d942d5994cd067a26437abf1d2e223456b76ceb12d25844ca72b4ea53e077369fc9361c1582283750a69b167b295f25ca6b115a182594d369524da1e54929c158a6a54913d5491d0a7af999b8ac52e294b150b1c29a7a1129519e53408b8aa45c553998e815fccddca7392e2a98297108129ce4127713baa54ab5167528a9829475698f59ec21122e28354a82a52e24e6eab19ec3d9b53))
(br 157
(br 139
(k 7 12 0x28287b3f1e2d2bec150fa3d8c5059a43eb258e0a564628ad60c175243c8aa8add56415693a0b3413e9705b0b8de0cd2eab4982db494bda68f05689510cfa2dc433e8b650a9379aa564ace845720aac9b5a3699edfc67e8eb497f1ac347579b19a5146d26582455452936968aae0b67)
(br 169
(k 6 9 0x57c534334ee2fb789edbd4f0f1052c4a093debc3eded719f27169cdabe14518b6953e6c3559bb480b6d124f376953d7e0b67)
(k 8 13 0x10f35dbc162a0c16ded7023dee832727aac8bdc953d82d1c6e829b193cb56b263c355ae5a68f6f05ad56d2a8dfe7a21e6ea04b566dc4cd9562c4afb4abe1dc92a8b9b24aa2d7c3751a5894d2c5265151534aae322c4b79dc566d2a2945aee6c33ea3e6c6aeaed35f18d46962498538a74989358e84da45453d1532ab82d9c0c1b2ac62a464569a214f458cac5ba18b150c0c5632d5ac8b28d18aaac596822995f5055a234b124f4168b7433f4db79ae5368f0f14767851ef6b7d348ab32b12bed5cfc659a57c29e1e43cef6f0d1bf85f57b68a5c33b7b5c1b5a25741a39f53d1468c54629a369cd85bda451569cfa9ebe232cd14e6bb4557671a20d1bdc557f11568da46a17b8cb34d146d1e0b49)))
(br 164
(br 130
(k 8 14 0x9f99f7b3942fb5b2f73f68857f2eb3d6cbdcfd9a2325f5a3671a37f57dbb4517b2b5ba1139b04da262ec36a97b2b49b628cddecf708522ebfac52661885318b71aa631629330f2e892b64feb21068b9dd0239445c3677cfab59a45d472f67713f7f2de2dc42a7d2e5061e6305a62eb1a150606958a252e932f6448bfc5cd2ab68ccc0a2d55375f6199e232488a92454a57c6fa2b3c35d22a9917294bfd16bec36e97d574ba858da6faae9f4be89b16397ae8b74e97d2ae546e93b456a98f02690f5172e892b5626e846d9ec39b3424648aa2737472f6878911baadc3f3e2fa8913eada2d4c58a7e56e1e22465cdf7da2d7d9b39)
(k 8 13 0x8a927aa8a6a4f9f4495acd127104a69278ab445d4b7a6861035e3ef7278aab59aab18f5d45bf1b9f2b73966c3c25e52282acc9e2a2bf396a8cf19958aad394a59b191095b94242484d053226cad528ad465aa09398a7287939afab519b38cf514b2a831522a56a8422b47bda62596729308b272936081a4fec3157272dd5a24da2252938cd9d62504af9532352e2058e235ae9394ca691d2c49523aa5be939af851d27badec2ae4f65a0ab4454ba49d29bda72d12531966893106a98a2ca6beb7093afac5eedd))
(br 178
(br 73
(k 8 13 0xcd1ab0f087ac7221deeb974653d197584bea8f3d878496bea6b5633670d59c82c6bf392ab3d6e85d44be4e8f252be2d35f4b95b29ece2d29715ab0e6e8f3949e0a14f9f59cd0a8eb3ce61f531395859a9e89eda458a524d95b5f6e8af8a2a735f5b95b19b3951494c752f9719a55c9c55abe584b70663550677cdd9e0b3f21e2ff452c6bfc744d95b250da4a91a00d5b3982892c3c2ba87a6e4b056285a8b54b9394f5574127e31a9cd7d1231b250df3956c145d55a9e99715a9eeae730f66857ece2995fc5ce49c8b75894582a6c182668d2b10cd35a6936953059c80c35fa2b3652ad0bfaa42a6fec70a937b355617f378c3d5ce61f3d6ec5c414c3419771877f4b8dd1ba82ce426dbab3ca6bee5)
(k 8 14 0x58e44496bf7563d7437494c16bf3f067d655a564a94664a2c47ba7ccf948ad15a8cc94314cd4f86f67ca4379b0a5354fe355473dc8cd9cb6358bbadcd532e4153e6af5d2e20a414ad66c96be2d29e93d98c5e1e6319a9e95f5a5ba49c66c960a1626d2b2cd3161f5304fe0a9eaa59e069295533d6388ea4a112229531d24e539b67f0560831b0594cfc496824154194ab445e833d66aac0ef5f9f8cd2d257e72948cda086ece4e519f3f82ab5191128c9291ba4e60a66c5ce55686f3610747077af929496b613639eac4da7a5ba399f176189eb7466882ab45ded33d6ecfc8286d04738ab59a41494ab44186f36cf5bb17558cd354273ab56a7add0cdd4a7a4e5594f64b0f0cd929551624495f56937152feafd6d3f9cc16a6a1033e0a77cd90513933e0b5f3195f0cdad9052bb0c6790551ccf61e6e2eaf))
(k 7 11 0xac88da6b3430e2ea9b5457daa19b293567f191ee253455355a2a612b398bb554d4a67add09b8bace1711aa39a7317bbebe7a45cc322ea566892a7ad52b233e533f8c92720a27eee97082abf974ba4f3f1295a9299c93913956d9ccdaf8cd0cd9cb7416d9a4aad68225c30d26830d630c4e5868d4988d1de675f82c5f1eaf)))))
(br 173
(br 136
(br 135
(k 7 11 0x2c6535d16a59e8a35c97ade0aab19a414cbb673dae82d72f3d4e6ce26dae0a9bbd756e7b1af668c6b36661055bccd26119cb9ae27ac6e5c35b5d6ecd55d246e85ab44549975bcf59a3544db753d988afdfc66e5c2dd9a2253d6a8cd498afb35566b99c5c4f545bf8d704d9bdae19b3d18a3d89f228f3053be7eee19b4d099a6ef607f6addea30506a60a77bb8d1b3d7e722e22dba382d9e5f53)
(br 140
(k 7 10 0x1474f42143ad14b56694734e5dd6ba2c9e0b5d13e4e52f2f763d7abe4bd395b8d1d164f670a2ca56e4e68e374772dccba5e5e5164e28f7b16f4516e35505a3ce4bd93948cbc418336b34561c9f464a4355059cd1d27b1d242d67a10ab1a295516b3d979512b2a8dd55506aa159b4593897c9c97a8e831076b145669474b96eabd181ab2766d143564e5bc143345f27c6691e4e5baac3039728b7ba3a5f673f)
(br 130
(br 175
(k 6 9 0xa9e36a33f2c29f8d568866cff6661ea74527ed9ca41ba9b9f8890dd6aa6ea73922e14168bdcd5c5cf64fc17fc9d0777174997f19f6bcef7728b173dea733)
(br 85
(k 7 8 0x66c9c3364e530b76ecf424ec37295d267171525164ee560a246788bb74e5618972dd1724ee560a6c4a59a3046bded3617c35b1297548626528d50450549bd9132f5b85a653471624f866ac56bd9d164ed1)
(k 8 15 0x45c6a9dc7b91207b9795c6196ceeb70cd68819a62e5ceec35483db44374cdcb9dd6f890f71de6654ce597db43367230f2e449694fcbbd15a32716e334316fe571334db542ee7762a7ea61a23b877b2e5c4cd8b7f49816f2f2f0ee1dcb64dddc628218cd377f61a5c6689fcbd270b76686d628a16a8932dc561b499e255527e1f18a373de5cee186e503fd44b7cbb5512186dd0b5a88b750b567a1123dadc6696a5b9538928a9791799db4a9a8b27688b6a3468aa42a4f62a49b08733a9ddc978a995397ded360b597d4ea2d7377170bb9122ead54dd4e721aa419121b4c14d97768d4e8b273794552465c673f1265dea739015d277f26e2e35ccc449363353d1ae3e8b72fb449b11a4d95277cc8c354c8f2f4bebca396ba295d516925ee7e2de72514619396a8c30d2619bd8289252a384fd4c666a66fa2b464f87)))
(k 8 14 0x4bd3922a6a9ca0de4bce99fa6c6aa272e4bda2354e5c6a74255314a68b7d1ef5d1ab3d08ba753d6a88d5b5854f59a7289945cc4a0c4ca2e354cd9c89997ebc62e1c4cf1b5f5a92f0d79989cd15156888bcce7acd26630d36e555d045262a49ccf31462a4ecd299553344bd8a5a539454cd41e5cb884e69216aa52ed544bac4cdcbebc2ab978a99b5f3b84cd546a9329cd7cae898a93152bf39baac4e90a4aa797aa9572f4d849ece356ba9d24e2be7d9cc541754572f335bb3414ab524e52953b6da6ab2f689394cc9ce24bedb450555d7d467add))))
(br 164
(br 135
(k 8 15 0x151484a911aa99dc9e8c4aa33d3da144860a1632915a242772ac1526c523209f975b8a545c11c469df2eb79991900dc8fc2a369a2b53d5288cca68a829a4162c78c8c6e5c9eb5d6e85558cbd1c25d0ac4e3cc7941bf844e3e2e2f6c51553badf2f334983ec1414e0ac52dc51ca982dec2cf059cd7ea6cd04f71f975ba3229a0eecd82cbcc745e663137b5945882f7955be5e5f3349859ebe2dd81264a5a68c728ecf82ce6a6dd)
(br 130
(br 175
(k 5 9 0x589aa119aaac59a284932d6776e9e635b87044e259b95a9ce415acd90a8b29)
(k 8 15 0x334c30cd44967688c319a9f91293cbadc093246cb973bb14112c331e5e30cd18c3b59dc6051a3476b3badece31e8f1912fcb85074ec5bf9475fec628e5eefe6ae5ea632f2f18a315377f61a5c9e9a219a1dda29ee8cb1e5d6e34431da227f4a2c7a7cb9dd8a4bc516fb53a88a91124bef6d12529092fbdb343f97b5fd2f312bdd9c54ecf9754858f4f674be32c70bed4ea2d72a3173797f65cf3145335124648ba2cbfa6cd2334c519a58a2c9b3bb0c65e5e69efe0d77f8ba4d2faf09b0dd6a5377b46430cb7c4826f3f53bda32a106f6396e51c2fd957f4ba4e722c6a90c354dec24d8ecd0972def618f678cd14d1c8653870c3728a286fb1b3c6565e2324daa4f6136a9167d1c64d2c723250b0dba5fd170b72fec745e66936888d2a456926b70972dd1a67c659aab))
(br 110
(k 8 14 0xb130cbf92661a64c4c5c2ced105b24da2252cd3be5d6e14d97e5d8a2fb29938d529a94897e3532c38ca0c4a52f619e6504baa8a35d377b15597d44066b0e8b7d94c9c53529b385ecef6749c5e536c7193785b8b7208b70995b905a35527a4f5aa516537d19a5bb134141ebc13693ac6ca25ea892f6ec749ee58e5d429baa93d2c46267a98d345154b29be92710b4d0cd42ca632334f758d891a23dd2f5b92f4dded19a0aac5b8b13a4f74d9650d58cd367254c33d17618cbb3ea765938b2af75d12734519b38d1c9c30c8524d5b199ed1653872322321bcef4558955668569ef312aa0debfac6ca3de9b39a99e75f)
(k 7 13 0xd533458932e504aa7aa913d5751599add9a25f3372aac25345628ab22ab128b296692f121af83cce521a69444a9213ca65aa564d1129a2b149784baad625d53d01dd87a759efab5d1652cd061ce69a31d324b8274b59acef6749c97d787929a67a870ed5d1830dab4d28f270bda8a3366ca6c719))))
(br 178
(br 80
(br 175
(k 8 12 0x1e73f30a8cc8466a620cd539c8e50c79c866d5416424fd312a7391196a9ca82c842e27f213dca981fe72d590adc909c34d921ddc5c5f97082b355245d1a2434719e61aa527568a2df45160aa0ab44e6a6dd4ddfc3361e49c6a9fcb78295308bd16529cb74a29539cc155a41490b5633672725162e11965eab3951642334a2c84a0b0c4868aa09419f9ef2605dd97aaeb672a2c8417cff661aa3552717cfccfacecbce6a677)
(k 8 14 0x10520b21147bdb2f3f20b5319a415aa9328e1ab19416428bb0c5b68224e2a52761b345bb560a49c2f17d506da9396d187279e9272df2e77105b6a4ead6e8a691a32ec3bbc8632830e59e93632f751b4a289ca5397b4ab445d2645d86a9cf5ba27f6d5ee824844e64224f3f39742571ba3772e2427296e4a5537b49d5b7511254c72db536334c3548cd1532b9bc6798647939b60a09e9e5ab218ce1c6681a5cb695289cb745b8cd3964ead82a3215a49d1746c1411d5acd04e5829b82b945489fc9ca64a55a1bc949298291d36dd36863866aa6ce6bb74375525b8bc89094b764ead46506ab15658d678b8829b420cee4a552cd27a4183c906938cb564230b394f419fc39b6737b5b6a70f))
(br 73
(br 135
(k 7 11 0x3badd9a1dd8a4f0dd5498a07ea92be1b3bd9c09eb7c3945af9676065e31e8e354b727257d9a62ddd472fe2dca6ddcef9f05dcee8da6cbf67210cbb34cbd1652145afb045bb34298a2ca55a504eec52be5153d3bd9f27170a928b6d9e8b730f7b57e7353)
(k 8 13 0x8d5045488930e4e1dd6f05105569218cb143a88182b540f2c5464b7408b754b741a506379472988314c561ab2f0ea232d582d1cb65042dcd556c1420ad5a3c64be090b565f971176e8a6c8633773b8c3316fe9711a31d369e862c5e8231cb71d2ad1533d17f4b98e5bce49f8a2eed678bca5ba127df88bc9e8f933cc93aea4fd8b531276098e28ea92a7272b9bca386698a6ad1cbebfa5e0a13dc7d9c6aa7ac9c8633871979c86467ecda09218c845d824865345504304cd6b46097966ece421028d334336fec1a9ce45b6422b4b76096931b396a8a94a43becc49c5f5366cfe0a28b3f03b96eb13a5363a55b3127e59cb0e1ea7396ed7c45c2dd6754b1dba0b74d88d2fc1424f17136c7829b422edd58d7d823273f22eaaa833d0915bab59aab))
(k 8 16 0x5bb3446642d51aa6d1196add4a6a52c520b5320a8c91927f2637505a98c5504dd113051ab193da0c121c58da8d8296a1fdba19b051055b8cc8cd9cb6464dd419e64f420cd598b74c4aeb05a9e1ca0a421e46eaa5299f8e1c151922edd01dc67059feccf679898d146e88bc843b99f2582cfea75f1454f5aa5b87f18a971296698a77bb897a7a47a38669ab5d0a99e93db3ac71719a6a8cd35767213d844952b6cf6a70f046c8582505ca20ac76e9212dd276690f0a94d9474fd5b054646e93f0cd93d160a41ba8cd374415ba2324948d4d923056092766e846e89f927a2c158266f34da1bac727a938b95bb3506162c10ad94b3466a4272eccf3afaac4653e19a179dcf6464629bb1761828f1990b548bb0d2e1ecf31e6dd0cda0862b1ac36ec5c272d58cc86beaf)))
(br 87
(k 6 9 0x33541283172fa8c89330e829727eb38a2b74892d62f5f14d28ab4ca75e25239c5ebe4a43c893b675f9f84e6bf7725d4790b563381)
(k 8 16 0x22e948c29debe24b2954b349089ed9c9ec84f629b392daa8cf6a6d5013f459fb36522bec31b3af9b3b8cfc336aa27f59a2887dc67b216ac644566222ab12a68bcf5aa4f466887ce67b53a689ee142a59a9ed1652dd27e1559ca0d0fd195330c23586c10a9a8b366612741ce454e730f1aaa98c3304cd99d7f0a29a54d3a2673f272129a2db67e8b9b51ac109fe1434ce53a61ca2a735f2ca42d5272e528a99a525ac35b5f369535339672dd4d93f0cd90d3454e662a64e4865345054e4490e96f61cb5916b54dbbb9939214cc0696aeb643b3242a6d4ebf39568c331a09ba2a36db3f09d2b67ed50aace642234a3b3e7ecd8c89c89faa739228c3272c74cb7412a85a29192662a4fd539cb5467b967b05)))))
(br 179
(br 135
(k 8 14 0xc9dbcbb05bb79766f109526f618ca2a9b93cb9933448294d31d26de770c2a5b4dc9945688aba4a9c5d864d266317b49993319dc4753b1cd0aee4f5a15df161196ed2417e32c7bd91914288e857714944742bb98c1a6928880d3196ed24c76192514d8cb35577b0c32387f0d633632ab1fe6f4631c4f58e0c563c6653110ddcdd244488e119cb9ed8f2db195f042a9cc76ac642348cb1e5e9ed945388c93d8e29d1718613d26464f6c794c4420d5f6698a232cd3154f2dc9d1c6683767b05588cd125a3b454a53413eb2d36c32d62820aad346932f22282cb42937d147b89bb2d52911525af4b51b3db6868c944165e17762d3460c152596d84186dd22ed5d7cf6a20cd44976162933b8c52c54f2d096ddcee356c1334c729a304d5d59dd26414d1354c75d8b4d84d153ce6bf53)
(br 140
(br 177
(k 7 10 0x41b541732fa683350aab25e4794cb4554555262ad4f3d979290cd35526830a69b483668b525f056eaae8f110ab1ab3949ca3cbe2228a45a9c368f66f28a5a8d24986914e9336932ab9db44ac92918a6aa0c8292d8aaae8e0ee6b9bc415156898216e22d4f9f66aae7749)
(br 201
(k 8 11 0xd111159488acaa7af83371b1168d14aa855c46a2688195c3b56436519b2da6cbc2d2a2aad2f88823abed513d6ad943355658cb64230cab25e9ed944193d5585ab0c2b27b82aae531163d1c8299a066a9ebe7b031e4acdafa4daa0b229e4f5f5787b08e63aacaaa7b2f0f61eca2a3556514829ed622b219aaba8cf4c6a7b559795531a66d164ea70895b8a2e65622b2a8cf43556b5597832b8dafc14636bf4593a4e233f)
(br 209
(k 8 12 0x319872f08ad246aaed3e5b85d9ac8b18c28a6bcdadc31869284d69f53cec1ac1a5a26baee7613e3d9aca49fd6b1a22ec415ae7f58cef5e4fc6a89957d1c388d758cef366f0bb17749c4fd1f566b1aa4096a6307fa3b0c5554953911939390fec30e29fa39891454fc467f6be194910557d1cac98982a5251c0cdbac14f6a788cff36832229ea9a20a2ea85cab7692053dad9a22a29e0ad10bda9ed6cd348c730408dbda9ed6cd42d245ae0a4a482d645159b6b53c467e1a29f92d2f31138840a9c158fec7458fc388c1344fe67c5373e23121c0eacde334a29bdae222c11494467ecd222d153dac4156533542272d713e6bcfc374cd37b1e222aa4fe0a8ab3431e0a0cd9cc15153490adda4dee8e19a9f2dc7f0696889f19a344df7b6bd1c1b5215258248408e8b9f9b4444e61224745d259a414b520a6968a9e76ab)
(k 6 9 0x354b641877bdad62bedd93d244087f6385b09ec741af616e4e931aa3569208357c2420e12315bb492386aa0c3f92555dec92a5a94e6d8f47))))
(br 130
(br 158
(k 7 12 0x28a8b9536b81274552b45536d2a751022563a39dc9c626d6111aa8d5346a3931aa68d8e5e34424cf7c7e4e4e5b551a98c325a346d230d536d0e5619a327e1a0c68831d339325f975b8525aa525a32f029c8ed1d1ceeda13b8bb545d8bb2395934ac6d193e1c034aa74644565c99a724f39b1b758e58c97c445ba4e0d36dd1ceda2ab)
(br 176
(k 8 12 0x149978c4dae7ec525e4b6a75122296c9cbb92da99112a72d054cdab1608b168cee4e6f088cfcf354d8a4fcf309694f3f53a8829ceec9cfc978799de7e2433fd2879cff2ec51113ce7e978bba9d45079b0b6223939f8a4e24a4cbc14f1123cfd8a4b44a6233f06896f274593e1c46a22b1846d951112688e4e7e3058909960e96764e53f2c72fa889312608942dad4f45068a4e776393aac3454e4a68e5ec94d94374cd53a53119f9e614b6930f4933ea485196ce4c2979b4ceea75f)
(br 164
(k 8 12 0x2a219b175e6bf392f60c0ec787534185b5a7372f19bd1cfc4ed396a81bd4a58aa441add9a1459cb549c8bdcbe9a9fb372e890abbd8d1896d4f5e4bf36832aeda2d353af8830de55dec20cab5b88362db55fd48c52a6303539ca7fab18662a349fca72ead0a2db4a3dee76336314b790cfcba846ded3fa287729a8d90cbc90842a9c6f2aef65e5ab30e6f06d4686d88aaedb3bd18b4a7c8919bb6889afceea6d1)
(k 8 12 0x2a69396d15f1d46b0440861e73273693990b344e5aa4bc5b8af93d149160c442a7451065debf39508cd953afce6ca4bc6a98272ce6227716b54c48942153499bf5f279ca7e57ca79d86a9594751ac11539cb3424583110a9d64916099b3b44e144c92f07d16b60a368b2988893956932ec2d3155171b5310a5d81454fa15772737957a39db44a99539da7ea3849cde45cb7c692dbbb04a997b63526b1b349c927668c32ad82ad1539ca7e1e75f9d9df0a15e6292130eafda6a61bcabd1ceda325))))
(br 150
(k 8 13 0xf7147b6a4f3d1263155fa3e2c57d5b9b055ad33da393b03758eab9ed1ca3a768db693b0eea3a0d8a2d68393e8ca89295372e0839eaa2afb34c5a394772e4c53569a3820cdd9ea9329252a894d156a6d46c2252dd9ecbc418a955d1d8f63024cadaf9c4a9668c309529b498a858d7d5ac129247414ec34d90b342bf972b40f2a5a6d871a0b9a6d864ac546857d121078554b345c6d26299b1d24ea8927b8a76afc456a15f589b4afdc42856e37861dc5060a554dc59a57c37965656bf97589dcb6a4e3debead0a92c6ca88cf5bb53)
(br 110
(br 175
(k 6 11 0x88cfe4f930b19cd4c94898e4cccb620ff175e69228ab198d4f2e1299fe4c9cd4ec277139b2a762a69fe0451437ce6a7652a73b988513cc429267bd4e92ad0f729a554cd88ce453ceea6d1)
(k 8 14 0x28a5be372f5329a65e9228aa9cd9bc145cdd265e4e5310a2e5e932fa9a0c9d94d24f53989452a41ff469d84e50797a9adc1bc833f9ef27a4ab45b8a2cec6a88da2cbc9cb12b6d4e92d128eba8b1a981455be925b31a63965a2a0f0f5304198f87a9e256e0a9d274652677450a5a2894d15a263aa458d53a2adeda93cf444736568a9a0c8be6c514c73063a2c5aaad1271533b58a5ed1a488ed253b22a5ac46c215f8124ec3ac7491872ac93d8da33b9eda427293b293f8885be6cab9d93b1ef850a4cc539a9e5cb792f5441166d46a4f2e6f3364e53f0a788cbf0a25f11139a9d2497ac628a447632fa9f0c0f362d265f9bcba0cee18f65273111095093389223512ca9dc9e7a49c4e5295451a65d3f4bd6e4a55393d249792f5b9392732f93c44a38624b6a75b8ab93ceda355))
(k 6 11 0x10a544ab60c749cb545c4d59f8d59c9dc66e142a293b354a8ed853d09cb354a9492757dab3b0d54682d3716acbea2156c1354770c13551b85584474f27bb464e3dc2663b613458b11))))))
(br 203
(br 164
(k 8 12 0x2324161e55737a30aa95e8a0a288c8e4647ea755dac1ba418dd94cbc0b73bb765f9b0f76e99a8b82167a4db765eabb58ab29a1ba6696d576b0abc28b72ae9a6a811d5626f16b7336be847a6db5bb2fb7ccc171aae6e5e4cc18d2e232a71bb3355cbef73f27a33512688c3dac828514cd2f6eded364752d27a31d36dd5484b6679b0b5861bda6dbaaba882d2abb58908cd82ce4a6cbef7a30d519a3f9e93982d8e33471ca394a6b365a4b4532fa968c72df0f3d0b79e8de4ba6c4f6de978a9cd96f4bd062672f4b9ddba28b2f4b4bda6c4e52dc28689ab2fb4d460b53)
(k 8 13 0x355bb3151ca98d5416422ee6227cfc06ac3e9b6f9095518d55dbcb0dee7e2aa58a5ea72f06ad4c3569b6943ca8ac6a9c167a25ed513d6a93da6b74264e99792f54e7305aa8829ab3f8c9410b797936dd11a5b93f54441adcee27e374e5b69b5375546418b8cc868e9f88baaadd416a73db2a8472866c3c8bd053d5ae664151932637906558ab6889cac494a72c719d749eaab17a384bcee414f6376662aab72ab192339b4183f18d2f770a0d86677b9f8668f35ad041deaab09399eb744d93da8a7305a9c4454a42484e59988cac427aac8cc868e12e19b05099414de4bc7e97b6ac4089a8952cd3782667a33489b6aa55141a944f4cd41adea72d))
(br 191
(br 168
(k 7 10 0x1410ab9edac4b6ba90a926ac99917415125bcd8a4b74d155d1c9989ea432d25b33292999df5e3750513396e04d14b933294d587d4c9e93d9089f66cae10a8890f6acf6663544b921c2c14dd4c89eb745d848e16a679c16933b)
(k 8 12 0x2a7494ed6906ed4e7b0f2923673da393b1e625ee2b11e711a9cb44f6ba96a924b466f0b49a383b9e64f5332da992d9dd04b0a1e4cc893443767761a093b2821a33baa9412770592d1c4eeaa2c4f7a0858b761f334ddec22c856e8cd43c395563956252cb512276ab43da22936f11621d4c6ea1e58987333b8b5d24f722f3d0cd585129e882c45a3471a2ac866a8ad1829339e8669ac82a242c6cd82d845050f66cf482b46933b2762d5332ef5e222968ad2e2ed3387d4d1a415495bc68aec1bd77532a616ad50a9a9942dd9e8b5909ef330b54f5052386916cde27c6f558b113d6ea5ac31a2ab4bd1d376d))
(br 157
(k 8 12 0x6ec4fd6a1ab6590c64998aae3519c3dac6eb7652496d8736878d12930f5b890c1482a1e90cf549a88999a34920a4ba1e4cc9743d0a10536ecc4b59a6ecccb7611ba28317d99e60c7d74b8aeecf0e2b3332bb9387cf6da2d53f1ab2102d92f054be7e0e3052c4a6b5643b38cdbc4ccd6979b34fc99cbc4cc1ae33474bcde2929798dabd74b8a709b82aaa27c589bc1a4d69720aaaacbb38cd1f0e149b788d292b753c161f7b)
(k 8 11 0x5256300f719aac85429698f3ce936f04a75f49b592dbb90f16d968a6dec43e2f6da496edf33119b588298c97c644bdec82a336b1bb33a497b2d6c396c31b36105b0a7b51466d68388cfc9eada5746196e3214365524b284f98c50b0e92414cd3ccd59292db0e5bd74b92d161b583da36da2c6831a2d5a88838c8fcc2aaab0890ece325bcd89cd249692d5ecb5468b2a854918f2d4ddb43060a66869285862c47e16b35ecc485aac32dc670f47))))))))
(br 116
(k 0 0 0x0)
(br 140
(br 110
(br 107
(br 88
(k 8 12 0x69a4a0743123a481f5232381d3c9a92e505574725e4e68e4ec15c9186e7f19d3c488de4bd1e0612f48c15452de6a94fa2cf4b4a0b4716f59e9e2f43eaad2da389714ea39f56f9dc56936b0da244ae4c94f2ba5a69f3d0bd829434eef64eed351139273cd3693347819251af25f2348c142460b3d12e25cfe2d905b4d1c1eef62ca915e8b2ce43d848d96d33b82c56927912e25c9b2666a1827f1673fc5466e4b0f03329e9e29ecf45a4ca44b8c12a6d21571520a12f39a38cd9e8978ae34a78a99e967a3da4da17a6b11aa751e8a2235d20b490d64ed035385b17aabb7c540fcd60fd4e277730ef232bd444bd1d233f)
(k 8 11 0xb7264b91dc4683faddaa1e43a91ab75c9410b53c8d7314c848e06c348cf44bc7f5e86b33497275720414b93b2f08d4e83ba77160ee9d2bc1583150975e92d1ad562765e8f2b98a8b722a60932bd9482acf65ea5299222c18285cca4445154a572ab669433343548d5baa411b493597a2828d13bc3a1e8b5b85ea148d097e162246a4556b913a488f2207472476359c39a477335859e8f6353c9fd4776122a097479a1a667aa7))
(br 179
(br 163
(k 8 12 0xb5af4609a2ab037e6e5e0f637a65aa40cbd17a81e145eacb431832d559d443e7a096c461f3d619031a46199a6f1a27f55a742bebe1867f878990b54cc45061875f43eb6122bd09ee1522c31eb142b4838a883628c113213311878cd94a7586344828a9186529320a10a30a0e522229911ad1126919ea7556c72060b136a2c819ec933a86d24d2207b3ab56be18d5c9336b18c9311182926414f6d5418888d16a9eca48376a82d8bc588dd7a93878b11333d1a2304cd589b42f8992d8fe16c5e9fc2d8ffc31185bad85b459d4335721a420a6d46b35a283093a482db362203f66a34b145a4556a7)
(br 135
(k 6 10 0xc502cb2f48a4d8abd2a2288de13b291986b56cf625e4a6c7494d526b114d06a96a933ca65294e834a4d8ac725e9e97a163a4ac4f631c60af41832940949a8ac526a7)
(br 156
(k 7 11 0x15f3a9fc29d56afa446396e3458737849b1c63b5506415115584bcee6f2ad624456b11168888b44ea34522ab018d72bde18b9222d155a0d4f3d13b276cbe6cde346be20c41d8d7a0df9b05958d7c68a0daa132d5638473365b1a21fc8d58aac2f48e2879b2d8991245e91d567516291099345aa5ea0d4e2c4688ab3fad27513225ebd68a0d6f15)
(k 8 14 0x1fc9397c5456cc32d951afac48ab1cba84459b3d34962a70933b89d9dd6218ac32387f126c70b131cd19ea9d561a27725e24d866ab1c4d6ee1e418c2d4d18acc677b9b465ea72a29e95b9aa5ec50b7a1879049af71e53ee6d197c545e98633466a9d5618eab548b50c349b1d32126bd27b11525a32941d8c415226886ab46c63446aa66e22f4b7091498de775884cadc60b0c15266b456e930de5e96e27ea2e4c1829b369bceeb1948b12769ec143065e0ee6d58ca409ebd58d94a79a71de6a5be776325e1bd621fc4cad5aa344b1093a7da40d293689fd6e63dc62aad))))
(br 173
(br 135
(k 5 7 0xd53dcf412ec55e85ac44f64a49ea5ebd49d741633d94ae6252cd28eb2ae73d197cacbd2749)
(br 163
(k 8 12 0x3e83595ad52bdac0d7055897a0dc85a781ae0a911d54e930a7a4d223ab0c2b92f498344d25ccf464d272f6a82d88f2f09949cf586830912d92e444ea252c309309d4e378a923b3d9a0146739f2d8a93548e7b18e40cb614e6b4ba4e0a1aa45c0c819032c5521adaa7b1324fc81a3d226ab0c3a867a9d2231cde0fe8f65cc70b635a9d0618aa709181848c0d4e6b4ba4e7b8709db489cc0c0fc66918a84e46703a2811d234130c81ac59a4449fa9281dac88811d9f39819ec47892b550664cd5199294e4298d6a70674f4ba4e0b5f0d19e891122bd1265ea0c47cd6ca08d322b4cbc4aa712e4fd35539f4a799353a4e2214e54e8d63047b0b63cf8ad1a247a46f7d30914599f1a37b828c6e5d9f1237b66d0e92ab)
(br 177
(k 8 10 0xbba9a345975dee33d0d3dc54f1507f2d488d75039e93540e2a75132126d5688a2a74cd58861d245eac4293455b8cb8ccb54ba4e522ad87162525a2b749e2aad0c791849b1d563454e4d58732ea749e2a25c4bd2e931050d8a6d264e26a9786d2ec3628a0d441dca791819b35cba4d2e792ee5264e8f58a44c3a4e4d4cd26b054bd8a5249aa8a5258f050c7aecbe522acd528a559413489786c27a4d8699171536a21fcb531e821aab588ae4223355258649c9392ec55ea445b8f6444bd558c72dcd54bc2d6e29aa877749b467a83)
(k 8 13 0x1ab271034c899282d18aa0c5253240d495890550458d962a2dcc717a57c9d9e2f09e9a6d2162693f89fa9e2f638691fcc72523562a83cb8d14a44f57b1fc66ad4ee638beee24d1533c073679a4b1dd868aae5e41a9c04766aac29f23ddb3d4e25e34a9c6394f1541e5c5889ad7c5b6798e126ab539077748dc467ebe123588cf82a9f0e292b12becf8a4c8f0ecf938a720a3a9fc82a4a912d6345873790535646558a4c9c48e92b75884c8bd3a94948aad2353cf45585eaaf2e48d9fc39351a3495b96563c5420b03549a22066d5882c4cdaf8dc2c4f22df2e57d773b9ac66877a298e5156836ac42d8b1369ac2d67a4459ab93a866a0b7124649b3ea7246c72472748b3c5e222c31a2d50d19181798923a1a9c828bd17ab917ad120699cb8bdc3c550739))))
(br 167
(br 151
(k 6 9 0x53429daa58d7349cf468ccaa7a855ea77150aba38b73c888d8cad9493d445a215a9ce5c9ca9c20cae0fe7520d4e2a2934bd1d7b5d0a79e98d31b29568d1cf6725acbde8e8f49)
(br 221
(k 8 14 0xfebac54276b18ab3454686a0c14919475ea22141488a787e1d479dcf45e9159d93d0cd49ad2b731c163519284ed4f418aa7a91b88544b8c57673b9ccfc8a91525b970c533d2287a9c28b2987adc2450fd18ab0ab3fa5ec74709143d4e43d6f755888aa4420d726890f46ca5110f251515cc8b729cc2b166894a72a3a0c5b98e12763a3ab48a94e187515958e58e8e918289b65c5cd6348a1e5049143d8aa70504d56883f9a5638d5693b87adc355a224d2235622c72c7479ed24157973f9754145072f3d4993d1399ec4456a73056393d12367c144ecb666ac4504346833d91d8c41515a0a7739538ab27296a5ccd156169a4e1e7705156b78c9a4c4458b3bc3cf68f03)
(br 39
(k 7 10 0x4f4a899a5753f9ea4c6193d163714e4ae33691a1eb121f3d49e5c0cd5a15a87858ab72f493f93d1d458a8a558d10feb119ab4163514a4b9cf6930f49adcc698a253052e220cad2472f3d3f843e52cd1229cc142ba99879233d49b1c4e9861fc9d3160a29281a7481b144e98a8f186559fe7a2c45896c83206244b616cd5106bd828c361e7a7f2b84188349aac4e50655c14c3a1e282932bb7755cf58f47)
(k 8 13 0x19ea90cf819459f8a29222449c9fec64a61f974b84e834b3cfead2530f5b840cff5f048b169268a5e8e21f511514572e9715f87adeeab108329291a0a2243ca4aa45bb4652514972dc5c4af475889cd442c68315ba94753511061548b768ca4a394709356e34da25d474894787ac75acd18e18ecf92868ca491b19232771516219e4768ca55a2825eebeb7b3c58c56722235d0cf9cc0c58d8e1228d496f749a3c1409149af6ba093b8dce7e171b9a4d6f16b588b524483b8a7287830e5230c3aaaf1e526d67f2e2534a4ca74e2a2372171e93b1e5d2e093b1a0c0693fd25622f4b1ba74968ab44a573a4c3d6e27413b632b491cb9fc41a1e68922932721dd5acf63868d745ad2e4e55d20c5071b4355c0cb586ae058db1d268f3d))))
(br 161
(br 158
(k 7 11 0x171135cbc3c14e916898e4fd35b4856aa6cb770bd24c9c96ac6edd0fcb93943c9cc8d775398d4e4aeb2f0f5b93b40c32389aea9e8f6f197b793ba394163c5054f73bb8b2d1eba21e43cb54b85aa5f1f6f1695addc2c55db2d1e6a34624f2e1c54155d1e0763)
(k 8 14 0x6ace59ea915167a2a99087d7cb1c5551cb8691a248d9f3943c48ddd4e25a752b4cbc3d6e1a64e2e29c929b1a1f972a23a9394889387891bba9c51433cfe695699787adc4a5654e56334c9c3a8ad17a753f8612e465526a78794926b031254d6ca79015d86679a6925e85ee6b3b81a3d2347c8ac4504cf30e8e19e68ab43456a759490f3234722aa3cd4368d128ec74196324b4748d0529469511479a857cc349679a49340d62cd2c6b7856ca457d635a62b39cb82eaeecf2be33eef395385265397041a362a67ce46693fa2ab56e165cbd8c9ccfe4e5250316f4e6065be929109cd96ba4e6078d1822449d8c4b7963cd9aa47c88919c9274e6cb6911aae8bdb4891123690b2e55634985718c53a4fae8d4b86319aad1d4524c645434a9da29155dee8f05))
(k 8 12 0x2ba8acbc828a720ac78a94d1522c4bbcbd275d5467b3f0a4c9e2a16aa726a69ebb77282a4c9c29da222279346bb2f9e9271774152f3bb146392f49c346de49d054e093a0a9c3ec9e2aab2a253a4e12e5454e933c8a747ac523631620ef3fb782eed19fd355d0a4da55d9794d26a58d767f710936896e28ad16a94558d8e7a1aa5f2e297e5c678d5b8b1cb1c9e2aad26a668b2d24a4d4562109b7d240b753dbe93a709b6381ed254f879e89d8c7491691a36fa485a9e4d12cb6faecf65f0f))))))
(br 106
(br 107
(br 138
(k 8 13 0x1722833d5664b0328e13d5aa867e40da231dc49683ca06d12867a0f2a14b65e28ac12859b4d3161fd43b385ab449e99aa1068c0e7a66d3c5884f50ace5bc384fae43da8418e7126ab9ba89b0d369234a1a48cc5ca92162525729f292a1b783fa8450a354e5bb989f88d286934f9187f06353b1c319738b1a250c3f589b43189e82d0fd627f198c101257277a7a7cd7494bcec4ed432f7499284e92e13ab52e949494b93cb44276922926f3ca867a344a72e43450a368d15aa0e5e11aa2b044489fcd54ea16681722dd24fe9f13a079b2d24fea10b9208b9494da27b99596929758af42c456b467625ca125e614d19d9c6da40cd10fe2727fd1a85064f49d9a241d9c31d422daa19ecfd4e097b5ac45bed6a11425656b9fc8c5682dda4975885b0fe2bb1d4550cee9305)
(k 8 11 0x5c49924abd1499d97b1107924685a48a4a16da1dd3a48453e6490a93655e8cbade774459b0504e94f692357a2e73b0fa46a1453af60a88aec4fd49828a4c159b378d12a41ee9296a65061ec414f63f2425ad3c29305cd96c15ed665c1fd9cf68330e97538a1121c9e2c2869f3c90550e6c3d9055af16264bdcd9bc292c59bed630e3f9da5d63470b95ea7611aa95d82d4ba2a4a166dc42d6d6bd167baa933b5389fada48e92851320af3f142d153ad4a2a824956249463a8b4950a760b3d))
(br 98
(br 130
(k 8 11 0x22b3d0a6d1d25a7cec638c12b709aa969a38206b31508dc0ab2c10d1ac8bda8868e06ab09c6cfc4f458c1dd1f53695482ecad689633b8a8a3ab4b128e24b47a7e745d96251da37d84d24304ad5b8608f3253b87f126bb638ad2ec938c12364a33af94917ca715a5d9e48a9822ab7384a348e4248194f472124ed829f2d8a920451e12d12d21a58f2f41d9c5d94d165c6d6c1b4fb2f1492f6b73faa89de4ca6c0c4193b4baf45a4ce8835671a8d1ed9c11b41b2a065ed6e8f21)
(k 8 12 0x59cb925a97b0428aa3cfcea1dd5b0b14a9734f4fa5c25b5f54a0c58a42418608c19de345ea764ed8228eade353321468c10a3b44f3590ad3cac433cbda39479dc864a1776528f4327620c9d8f68f67058d25b9c699e1a258e357b5b9a813b59d829513321c6a34aca74688999089358ab6ab090b99785cd3c2e69f471a21b49958ab52e1626d097589fc4f5672386d1fe4ebb3c8132ad28b6351da33d0b9d6e6a1a34d0febdb3cbd0715))
(br 104
(br 138
(k 8 14 0x24e7f06156a5c3e96d4e863a843a8dbd3e769756dd49c83ad7c6f3f8b62765f29d436713e0c72a8ec458fe5f56971021d8e9e53e8ead1493fa7d2e56c31e9b4f5aca2c8ca298e49ad7474198713f73273231455687f3aa5d6231cb887f5ea0c1d4adc59235cd5e5c4bd41ad4ba49d47083a78bdada6a5cc4120ece0bd5ce46938d0471fd5a2b7354e49d869a6d8d47b682dac5736909f3f92661e8e59c5cedb7193ad4f33d17a2f53bd1849c93b8e06b62e4830b55ee3cc3907814eece053da69a24eb7710c3acf4f9e971a0853d9e9b63b9cbc25e762dc24cef67303474196729eb3d1c2be5f714f89924d2729ca4d6c16aa79da4f675d8a2ad4a6a7ac8a0c2d69e2e65fa694f16a93d9e8b6d171d98b996437c9f335b04b9b451ed2799dd255b05)
(k 8 11 0x5ce5ea2c9c5141e7673958b3c5652fb4858d9e6a25e8b470aacc54e3c8b3cecb1a284eaf4b5d3c2d49d5e99e43ee35b9ccf4484d649d0f31c1fc34b1e9b2f11a6388d31eb617a8317b0fa3c857651c4ed3b554d448d1a206a4a36b721678a4a761866a17b5151e4a7917a29f3b2f68e9758c24aa842d7c46a5c4454f07f67c9a8683a383ea7b4709daa2855e8fa9f212ad58850c8f47054a85362d51a49cb749ab59e544c883491d1a2473f9eb1c468a92d67aa71731273f9392324d8e48d4f5b0a713fb9c9ea22a441ad67a11ae1a0d5fa3d9d7705))
(k 8 12 0x5b4bd4b417739ad8cfb2cd49690a54885c6a1e2e29aa9ccf5acf42766b908835459a55417a9f4bd1d6212146d3490abd7624a40eab212ed0f67c245ba8e29c2be47b3d1e7e2dc3fa5c6066aa70adcd65e66ce45092e334669ed4f474185b94f4f09717aa7c3d6c5e86b56c833b8a120d4ea1d9c13b3b9fc8214f87303679aa076314e2decd29e86079c386b4bc0e9e08f9bb3d1d3e4f413e79a4c9c46a9d7715))))
(br 104
(br 130
(br 173
(br 61
(k 6 10 0x10b155b99e5d866adc6696aa74fdc4bb8b1638a2c8c8a98a9112662a0d6f630cfbb903638bb10a7310320d1acd538918bc25f234994940c49c8c5e9134e496468319a9f5bd544195747)
(k 8 13 0x28258993e99cc5ead44892f2e846af56a123634fa4c6057a1b483888ad27e92ab1815ea06a4c8cb8849aae8e5d99e2dcb784fa4527815e858a7c53aec29d766d57c0cc5b49b16e6157472ee2229ccf14e9f09124e4e27d4ebd15525eb8aee9f2ed4e176936393f93dcc57cab9385b2ad4f1109ecc1dee612e3b5e89717e222f4b8a8ed39745be8294a4e732d6d618140c92af67aa1dc45b8774f963632de5265e93d564631c56d1c1067d6394353a843ec445894353af556244cf15faa97b2d68e2536324648d4994d57128d1555398e4468e2b4638c4b567831d9a4a5225d5bd0491949454a3a9d56176419f4915ecbc63a4624e58d4718ded5ab12ce334bdc09638894728f63a48c3a9d27b9a7d2799))
(br 185
(k 8 13 0x15527ea71595064a2649da83b5133492bea0c96aa10a66a7c1ad43918792ea859db5d6224a5245051a5ec96aa916793b49cbd10628327929592b2bd53a35775115553829d32a4c8d6221420f1ab1e4549159506c6b8c94a4a765deb345488ad0c758d8d5229c50dae4fd778d1d148a9eac8678cd2fae8a7db4acc96a37124a5dd8d6a05e9cd762774f56e3446b475525e4ed636384cf4a0aba31e9e49ec617a9f6b84fb5c2c4aacbe4e6b97eda68cc713ed71265e9ab4fc9d064ecaa8b15db1c4f87b58b5e9229e245269f17abb212488244ba9f4289f5157a4bc27d232766d545e8bd286859eb5d4f15)
(br 161
(k 7 11 0xafa4c15a9f2f4fe6791c4999eaf0bd4f8bd6288a98a454c5ceaf4628af49c0f228328e5547f27ab54f8b4ca53d6b8a3a4c5dcba554a0d1c8eab8196f16f2f6afda68f351562d2aba3d9e76a71294f435d71a8e3d7a51c33691b4855da67aa3d9e762ee5de9aa0d446b88d2c6cf3d163b399b2aeee2dcb16bca607252a22ce9dd8c9d94e66562d78a97b09f236cf45948915a448ad29f13e4a52254dee8f49)
(br 167
(k 8 11 0xcf02b6536d499c45bd476299f2513e889230d649aae06a713e3685eab6be1268d1b4be27b0315f589695bd8b3b9286bc4435cd73b28e6b94762824646245576f24cd703538b41c5255b8851cccd53a8e19f250b7b1a8f494881ac5249e9391adc2e99aa74f949066cee4a0a28d1f692b12460d75955a9dae1295ba4cc501ba14b56b88d11aab27d9aa7419ecb49034ec4f9fede51c5f13e5ec945b8915ea0d8a27688d544293d46b5c6695520747468cd28e8dacaac4be8e4f4424d68d4bdaebd2de0b5c3cef4661e469f5394714e2f6e21c59b5068e9115252736a0ab59e47)
(k 8 14 0x111ae8a8c8e9227abd526df2f2464f54e2939bb782c4ef15bdcfc5d96b1065712e63538a75597b58d1cb78835d84bb1c546777b0b69f07d35c8d638b0d48e2ab2ef6b10611d579b948a397753dac51cd753e6c5b86bca737259f828eabcd9ec29e7a2aaa3a4c24556a794a345edae1ce8eb19d84a55623a4f3f05daacbc3191155d1c2c68e2ac11e8ebd418bb22297b5c2ae2220cab46d1d4f9127a625779f93d535515565f6d10353818b5d6068e8d5e96325c993b1574714d97a0c2ae2a1ed622766f162ab2f9271772f41db49485888ab5f0e6f1628aaae77492b25a53d9d855b368d4f68f25b1853adc9384f6b33b53a7c35c92aee762ec1527b58ca515d79bc9f8fe174b53185d25f155b87b4f85d93e8acfd47cda0c1067d3f96227b2f08f471699d8b59e8234eb3b0f7294f68f5953aaf4767)))))
(br 136
(k 8 12 0x1313c95b2a4ad9e6eb3d04e96347978934d414f313cad4ad96b3915e42963459eaf456e5e2a68a0a7885adca50658d167ac509aa7e9a87832ad4c50c5ad864f3e3170b0f18ab5b3cd4a78bdad8ab27ece59d5b6294f2ee53adb6713936d6d6345a3859c49d756b470b5b38b5adcd46b69e524a3926831ae5a94781a9ece2ee832ee2ad064fd1d0fadd165220c5aa7c63a6a2eebd2d69fa2a7406d46af68a43c236ef453a85b93f850bd4193e9342820eb28d0ea46a5ebd2b22b6b9a0d269f5aa9c46a1e51cb1ad4adc3d3ec51358795b29e6d4ec1d6b739a2ac67acd)
(k 8 12 0x90b3c13f25075495574753b342ac0ff6f8a9e55a13e0ff2f8aab44890a3e89f56b145593ecd3a8adb3c2ac9f2767acd067dcc4fd9e76c546cd44689dab67a3159a524a3acf3b1494ed9a19f4956984669ee4a56c1b67747292a3b341c4fa4989d9e46d31d9a654369d55b15b88ba99ea1163a3853b16e65d4c5b3cec5cc8ad9e76679250935599eadd08cdb8967314cfb34f7499aac415b21a28acd6cacd444ec8e938cf54446b1642669b358d1e4a2ee4b8bb5254f5b286ad83193bcd91ecf479a89f24a1b47fb8a6ab112e939732e69132369419270c53495f695395d33a3ed35732f8a92529cadacea4cbc5269e1f49343ece1f481a4eb747083628af3123165e474289f2bc6b51a2c7676153e4792d64083b3a7d2f8a861f3f472ef6392d34a388528ec7a374e63d9197977398bb925c7d0c58e935b4fcd67abd)))
(br 102
(br 130
(k 8 12 0x4d6075b046ca494dbe4a31c4a526b7a46924d42347748d249a93546c0c4d52311add8c5064208d81a4415b36a364a53a7d824944fd3553cec56d25635507554922234ada4453b053e0a748888a9f365247b56f0e5b08d9da229758d1c9d89098e7d9f891d24247493d95f2e52491486de5249d9ac7b0fb1153850aac488293512daad428d13e4b87d889255dd8b20629f324fd7a9ae854946ac68e30450a345593e2444f956a188a9c60a246396e247490656352263c9453d23358f6a746ac65212eb10b1cb897af49f0e2b1b79dc40cbd26b6d389062242aa5b246de1cc7b3eac6922925e81f4b67b81ac415647418ab4586d2c4f6a153a362ad7)
(k 7 13 0x9ea9d1533c13f3d53a2a67851e42a8a9d1533e9a4d41d4a7aac4d6869f9ea9c284da1d4ab27e87150a9144eacfa0a3427d3f09fd0cd54221ecf90af449535178bacd4ea43cb715b9ac953eb10a1878525568d172bd050aad1a484a15ecf54e09fa685254ea155a3411aa7508a736af62a0234b715a4aac2346d8aa4abd58b5c30490856d3e8d609d66a4d4cf125ac887dcd679aced62c5))
(br 163
(k 7 11 0x5375b7b0972d37bc3a9c1072f4957a81d7420d7a15b93a0853a4a4947a8d9dc844897a8892e41ac615a4fcee074909941abe20c2451a58d7c7b670934685ed3e8d2b846ad2b129ebe26454522bd4182f7039d8a4a4526b11622ba4795d22bd4bd0c17b6b041d3ca7488be934b8bd40c8896527e0613f032d9ec4883aa9e0614e2fe6448aab654ba4f0e2a4b2af424d2e5f4ad19ac6bf5b)
(br 170
(k 8 15 0x495412832122a40d494ec63d04adc8612444c74ea641e4fa2b62a27cad84ac45688497d6e5cc5b2063b88d2d9ccaf4fb044a857e7f519296517d65e7f510becfea2b2b1e922933b049a371a9e83982b9dc9391ac42391a9f35cfc4995e239072f538b2d7c67cb76f123a48a8d252e2932353e5c129a8e6e077749e8640c5edbc2f511d1a549093f48490cbf8e1033aa766bd1a9c2bf03a8921b293fb7c969e27e9da9d252774912627a7f22292a4d6e10749494ee2349f2c54e3d083d1a4b27b389915ab105f20cee6654e1dc84e6692486ca93132bd1231ed32235830313fa8c46b691)
(k 7 10 0x1595ea7a9113e2457a990c148a132516ea18835e84f9073f49d6c2bc8e24669538914fca75eaec9ea229d88356c48907732b610727a1841a4a919eaf6ba2ef5123c5a567beca4888b3b0d222552558cf4b3cee06097d1a542c67b25093b996181a235b9a81fc9161a0c13e48c969e1862f9294f6a291cba5c426d256d4f57d1148adc2b69158b1e9363)))))))
(br 146
(br 110
(br 130
(br 132
(k 8 11 0x625650d10ceba31e7f4f50cb196e5458f67142a3a76235699f8234b750b1ca88879146d52542c39ea742a4b79f8d1a1850d53b3d3c50f22a78a1aaef6d1a3821e6d5ea8454e1e2cf4f8eb467aa709ea454e302a7ce58e0d18ed3d6e5dc09d48d96ab3f2ee12254d433963d6ca4834556918e99a4fc5258faf19d3ea22f458523650b2aa31d9fdce4ecf0a22748d2dd8231a5272b51206ae943a4e8459549c8ac26911d9fa7654d1d9ee2522c5)
(k 8 12 0xb2b0c8eaf48784d702a12a349619355259e9d1ae35c0935be061f49a787756b342c96243d9e33c998ad4ccc0c3e934f668ab27a4d95b5b052d44aeaa281a48a89f4cd50d3d8ea90a7d44ad5496153c4742cb1a91818ad17b3693548cec34922bda3ac43594fa995b9acce724d42347718a9a9a7028e9d42d2b19d91d5eb5c24ca92cf5f50e7e51ccd9aab652c1048cf55217119f892bf02122cf2bc14b7148a3a93b9867a444f58f1d81aa6a219ab1052c3c83548a714724b3d2351a4841d2569574c12922b52615b4958b3652d1))
(br 132
(k 7 9 0x1650a1cfd4268ca4688a755853cfd9f1d0b9688b95089fb1522bd1a28ea524a58612654b1c94b154a0a3511533fa845a50f53b4412ea394c4962a457a790a735d8e8797b08335d1ac743e52068a3556a731443d52cf8e8590b256b1c50af6a1c3d4acd)
(br 142
(k 8 15 0x5041849133e72b9048ae448cc4dcd9ea9a890f48e72173512873904535526048976a37367aa4d64e45ea9cf2d115e5042ad2681a4855a9ccf5c92916ea70eec560850e9329094a369227a6909e9a69281a355601acf4d3494a54aa768b341a4ab252bd5c84dd245269e15fc6d06e6ab15f94af582f7139304c598a5216954cc6e624657c43edfb75b9ae7bd3c87ac645c5e4a7a8d7ea76707f3066268dcca88d1a18b2947c8d0e2e29ec17b88b9e42aea33134443ec6a1ca6ce930f29a857e7347156f7608f7988cd68857e9f6350e5269a4830cf233d2231a913dd833927a2a475a8b44546862f6f7169bbd469f3181853dcb290e5458878d1afd9c323a55d531afd3c68a46346bf433f8ba8e5949e4b946ce57ab1)
(br 114
(k 7 12 0x345391a25ee832914f0a1af8afdcd4fa4aae825343ad049a87527682cf688c119ed194a34349454d51a5c83491ac194af40d2511ecadabf23b886045169281b46bf7119b359c8526b7431556789ca84517134968d7c40e8656e9335988628a92e74967cc457e062ab5f152aba4b0450853ee3430eea7d7e060f75f33e92d1a08a199e7f23457cb1a4e9e57d23a1d2652b1)
(k 8 12 0x1e6a615b49313396ab44609721b452522c1468a4eb4c116ed194b344887f00d62e8d24a47221410cd0fe69afdc692ad68823eca3235fb8ab4d70c32f6ca26c569aeb7b89e45e8ea53daeb9136069afa6ee259450c734124ea7893dfe87912e3675689da6daf49988d50bad3e8223491b2ae42349b35cadb2d245f4a894356d94fe15b6546af4a8848a774faf8b713ba7d7e63710920cd2ed7c39b8849093310aab93a85e95f819fcb2d19c8d72b4689175687527ea4ab69e2a2a1d25af91068a866d2875f3a9436b9430933ba875f56d9e52b1)))))
(br 104
(br 130
(br 148
(k 8 13 0x4f99e7759c2450a235591a49aa46ba09346d759a2b73d122b4cfcbd93587d1cbd971b4d0e1248ca8ab34f13e5450656e4743020d26b5a1d9c0b66b2c40cd5148b16ee9714a2be89669b36644748adcd7c7af4b6975bf8d707b498c9b0a8da3836db5af5da796f21257eeb47a182a4da6f0daab15ebaad3632b2c2836aad5f14f9bb4d0ecf3b0529b448a371210648ace8dd891d16346846a157a8ea46a2020f135b62dfc58d1dc4af68d093664489527baddd428691a46f62f7236397f16346a44bfa7e675166d2408db7db6769f8afe2c3b9265454f9b06be24f60abbdabf9b1af89469633bb3858f4f995fcbfa7b230b52dd0631ccf2aab1add222c5ae7bad855dbc57cee083a8b76a7cd8476a2aaa9d577711d498ad58816d26545571d539632c455c756f6727658b5e8703)
(br 168
(br 164
(k 7 10 0xd3854fd1b4714a1af5351ca9cd6120699aef42368f5d48af415323428bfcccbfb2ab1d6e6a1bd48a139f2cf95a9cf42a8a1c8d3f548629555d48c74245030b7489354fd6d8a4842db5d6269ca9d1c9aa44a3a7e66cd)
(br 129
(k 6 8 0x1ec4759f4f1738eabac695535ed33f053d67365652607f5de131d5885dc6655a459f4311dac91d548919568d29491956cf315233d)
(br 185
(k 8 13 0x14ea51125da7c5da3a1635a9a522cf0cf2d4a516b592e85ad650906a99eb5ac891549767a2daa9176a682acaaa99ed642ec67a44ae41c251a2c59aa123a474c2d4e8699a7a13534ef4a9db6d20d2215233d16e1dc8e99362ee2a7bbccc27d22348bb314f335ac91d085accf443d4f43176b1cd612bd1355d95927a57e677f14148d3c0b291af9712e3332e341a7adc2d94f2be91b89414d6aaa7d381831d62d0ca6ae2cdabf3f2c68e841a142a54eb5b8cf6ce54c0bdc4aed8fa9abf3f19a3135f63e7e476a7412a6c48bb5a99f5a53f3511db88aeae363d393523acfc7cf64e474b115229b631371dacb162e93)
(k 7 10 0x33450d33aea7a9113534ada9eda425cadaff3562850a459f5923a6288e2b6c533eff0912e91aceaf10f4cd8228442a6abd4889ea14cd19a4f5354cd22bd2c866a849ea66bd3c843cd248a34cd2bd524f4ac90a54a34cd2bc4d6f687af61381))))
(br 132
(k 8 12 0x5b95314e5b9ae9f3f2e654cbfd668656491a4c2a77f62af418f7f58d266b5b2ba49cc5ac97b10fb3cd455c9f025ec56d63352f6a6d0e92156b3a6a31549a1a35279dd1c4f848a7cab4688d23a892157a14f27d228d2d21a61ebd3c82ac8e50cb7a78914fa34bd3588d06311a8f9a89193af5760675329244d6cb782acdaad476db4f6796f5b4c6d7451edaaee05492922877f9dda5620ea56ac4244dabd122566ce2d8c6a46e62a76f15d48af61e8d1268197329e33528af4f8a99b57a8317a61d03bf977a1893ada5d8b3d)
(k 8 13 0x1472b2c128ecd14d548ad5b456c0eb6276529562d9a49dac633cd2331e4878c0cd6c653c36a96e2a99eda4a08b9d4c15b7f554bbb995581d042aa932eee735ad82bf939dd668e159a3cecc0d6cbf8bfddd4e5556e244aad64a963dce6721162ad858e9e669e86a9748d176b114756cda2eb153dae8419dc46d8c419622453f7f43c21f5b58825c8349d6d8b470c0cd446b1d8a2dcbfab56333669474ccadaf656d47afac49983b9ecaaa8e93adb164349))))
(k 8 14 0x524afd145697a50c8c314b4a73432735191cf48186351b030a4e345b53a5271acf4689d33456cb6cf06d236da2359b5f58a86822072929217eb6506e6287294f8bfd2440ca4dfe835b0a4e36837367a34948b62dcda524a4b3c81ca51a15ab70ee67a3542b191b945e8c79a98a31cc5a885ec542f45157b778ea6b5115ac598b2905c6877753ea24ee522b43998abdadd6562287ad08e860687774fa9cd72ddecdd846a0d261aeb167eb6c7668a199f354a4162695595b67d24a385dd644e91d191a9cd49aa8e5cea789b7a860e634a9c8e8ea4291e9daccf4f22dc25d1a9d2865b92946a9d9a14253ca4aeab3dbcd532d44c7adeb3a8f43073ac8b39ce6a2e46ba8e73a1a344b8d2c558af61f09))
(br 98
(br 130
(br 132
(br 75
(k 7 11 0x147a9a7cc313fb2a4c499ac2457a49aeea38cc27ca72f503bb9496345ec3e8f430c14f893126b73c903122bd4a83a8fc144b69f01b4a63ba46ca935889303e91a492996e126ad86d7a9129238ac466122bd4845ecfc58aa34927649c0cd74f)
(k 8 12 0x33487a744e8afb09c451f4251e77210753f87536ac49fa860bb9fd96e64fc2dd0e0627d5e2eca39874f96c63c8e76c10a48f40b54e53a785bc0c3faf4a39369e8a3dee9e5bc38bd26b49878b2a764fea2a1d3e4656caea9248cc6d4e7e6366b5106658871526862931d9fd94636a258d8d27722596c33db9a4418f1d43ca29080b71d2930f28d44337479dc85122f4a39242f69e595498789fd3e462349d13ab724e5baf6e7512e624d9f9da926193b27f672774f5b96351ca3dd4bdd757b614885683ba25494895c1dc69499033a83686d5ea24a1aa34948d945760615d468db49489ed627921ec493d28a4210f54947a4881a927f147a4c3ca3514851259d27090d947f4985b81adc49d26546921773bd4606a519b2ba4e2b4ee5945b5baf52283))
(k 8 13 0x1492f456ec25242352781a7d741dc1de934f4890343c30349a78baa93650c7298ef7fb0a44604eead3c857449d269e5300cca6912b4c0abb6549d6d2ecd16a33d5a28258da67a4ec4099e12381ae87f56ea349a7aa4668bfd3c49488336b6594b8499551ae9e974485cc36d3cfeadc3c52ab415b8d576d26755da4a44f215b7f15b4d5265ccb2d3e5b0f15b4d95a19f2d15bbfaa667a4e9f4754c84cc889594f213f99ac8b1548474a9b9da67e6643caa4b4a7696ac4664d21364ed2f9944a7ea62be6a2bab15e413e8d66891b4a24a91222edaa2aa970cd46a253f599085752256cecb0a3a56c0c4fcb1cecb0c0d22b715e9da6a4fd4381a7e52c1))
(k 5 7 0x5e8c117ab1ac97b2a258b1d9a484cf24258af44d652cd87c24474afac66209758cb642e5))
(k 7 11 0xb760a9c123519c951908b7087dbcca2a2913e8a49f4a4a869e8d94ac4ad96153d4e04a69e8d50a9c2dcbd98e8da7ac60a0a15ea9c5eac49a97b2987c242dc3cd4562069b489b9cac4bb60891a62b9097a7a46564cda0b062a334b143c123a7d445ed1d630584b542ac5de86a7c0c58d5749a083066b290c19ad6c588ada48acca57b4327a4c4a1ca55b7791853edaa1ac65ae5))))
(br 152
(br 110
(br 132
(k 8 13 0x16513355165186639d683152224c9064888bd961e20c56af62b6710f21e54d954a45d3f2a4b2d765222e49ade224552731435d427f1179398a911af735a4596ba3162f0f5e8c55945956e7519e4fd6f1107313954abb5b67a644e6eeb2af4d62842ca88a1e9162a9448af449a1ea6811f3ec7a0a652b3d0938896543d4a2a6831ad0f2de54b5d4e29f450c72f6ba44565b3c3cd79493d1454f57b73165b9d2417b493b98f6762824e75a08b7b8ab465c79a7ce44d93f5bb5e2b2f)
(br 136
(k 8 13 0x35ef27916f3919e49cb9c569226e729118a5e4c59991d8aa6424c419aeb70bdd3e3abd8ad9c9ca1e25dae4e50f0f260b5d3629315266c125a8ab5ca4c3ee622b394750f12e6ba6c43d82c50ea6ba1eb7a78554d59cd6c15fa7d767296ccc57c9b3152257cafd3e724fd4f8e8b76bc56ea2cac121e43c4db5d83292d226c264b6c54899f0ee9b2de7265cb70fea78e89b6bc56ceb11671af5d948bd2ce5ee9eb717332f4f8e8a7ab6b79c841b1441add27aa9f45c8a7ab6b79cb549a8994a6aa53e3a2de72938acbc4e63a4e52d879ae0f30f1af150a9db5322a76553d732d31608329ece1fcc7cbe1ea61278d43eb7395b85ca3b1521f2d6286bd6c5e53b878aaa1e795ad748ba3a6bc566b3d)
(br 142
(br 88
(k 8 14 0x79b8ce4c52d29c8e594b04b4862ad2c14c8d1314a8951cc8a7ef4691ee9bb4b05537319e60a724e4c1728b2d0cf70b4d4ebe22e7fb9d9e2a2721335160e5c45582a1c5ccbcbcf72a63154e16d6e7bd9d2643c0912dd9f3659ebf5348c569aa45c6aa2a9960dccef490974c80cb653c9fe7222e71122c503f538752e7438b8d52b43454e3be6ece184976b9fe2a5449ca527122a978ad1dece7f60af4a88304596e691b4d467e1564bdf45262a2cb7ba8dce8650c26522c512e25c4fa8da4548bd499566cee77ba7c0c161afd9c54a9373a9855a9cd7a19431eeb72ceb98a9e5d77172a9d9e865d4c12a339a79ff1a2a27bdccaf9ee356a36712e25d8a13d4959ea22f6bf4fb4a1e2bf170b4e5cf7a7d4e672d)
(k 8 14 0x149bead32f3dc5481d522998a95129ea8aa45cee2af0ab2a54f032e81892e93351456e6cf2f4f25cc5aca4aaae71597b4413930aa6bd8a8a7d4443ceeb4ca4b2a06aa967b9c565e59c750428d349a7addeec12d233d5e29ccf818b9abc67c0c9c9738aaf4f245c176e6aacfca8d0cd6165aa9ac31d364b9fc2ce17b672dc97cbda5513f8b707f21e6b3bd9edec506bd9455c0e7a2dcf22e68add4d6a7978549aeab2ddeeb9))
(br 88
(k 8 14 0x2dd650b7b8a6450acab92a2b287d9dca41fd7a26c952f6ca5bc4ba6c4b94f2dadee20b3af6fa3454fb89fcb3390b952682524a4a6eca2cf490c1a48ab3519e525829bb888baf45e9f45962e4ba6e729104d8cebe3795b5cc3faacb98b99feb656eff35167558692936516937dfee743143b4a72304388febdc8826d65a29bca9aaa9c9fecf5f8b85ccfeaa88bdaefe6f2ae4e0ee458fe335b8a7adca18b74be9f9b1377f4bab440cea1277b94848d2582628b7a5b4f282afd0d9ee51222f69222e9d245725249b1724a9367f1173f936912d84f4fe950e24f4fe9d0b3d25829b379564a4a4dec2ad694cd727117a61951a79fc2936f61a6d2ed7)
(k 7 11 0x272a9af4245322b4d7949532f6732f12952556f70ba283719a830f7d9c850efb393cd4d7a133714e5aa4d45ee76b715b133739aa444c93b94d545b9ab39979297bb44504d65bd292f46ace45b89faf66ad797842aadeeb9)))))
(k 8 13 0x4d45e8bd41d445d858d457b0f087ac6664b4b508be256d9685da0c8bcce1ea99ec442c53d508a492eb196c5488911284aba089993388aa5439681d6a71d91b9415bb8899bfcf54229a9ac8d157289c8d56bd442b6bd9a862a5dab210b9cee6a0b14bea3352fa508c52bb353ccf57a4d458cedab0f849291733d27a791294f94af71aa1d467a75ca14ea7c7497a95561533d22aaca7a792baa6bdd6b4116a04edd63b330c5a2d6d62978574c62db5d9ddcc0b51e4c7935cd4f6716e62d3c05d3daa5aa2d58b5b9ec3e22d1))
(br 132
(br 167
(k 8 15 0xcd63cb1853e8e3aab2d2c7cecb6ad25a4189a8a4ee688c76ee2231db2cfc5cc53aaca3a4e3b4909541488af4cf8ed4c5458e2458a126c73c888b152a43d9a254a18776294e6303c9fcee935e8a9853c76e65b29288989c3868a9ee6835bd9c31d4218abd4891d504152aba3855a0c754999ec743d9a13a62a948a89162af49f96e63b3cf22c7410bd36a8a1fccf19ea91069363a845e95167838e251162a444762a4757367b460a332863f8cd21ec70feb71a25b9ae40d8eab4e85ba8f0f2232962854d67879dc524a187956c7272b98d14fd49558a187add264f18a23ac55454e274c52728e9fca898b5b16e29a9f0a18b4528e6294ec754841b145e95751147688bd346d2854ec40d06445039c9038ee25272f)
(br 156
(k 7 12 0x88b1ca90835e875678bdc6961a2841a4d852a58ea10a1a89272a751ad903a1e44679675b8bd93e1c2b6a1a6a06586ca2cf535462355094a0aa14e95353893af4b18b7a996d49f8683016f3e79a984473e2f50531f0353c4ada29e4f87b3df4b396da38444a7a8d9ea61515eecc5dea353ada870f)
(br 178
(k 7 9 0x2e711293410819d68288b1c0e28d35da4528a52e71d3881a4b7b1b1cd7a0aa45ead2638c7aa82f54f4713f45e4f5541863d3455a9dae2dc5ba9ca1ced2987a84444b7a8b53b99052c2bd978cf21eb38a9294bdb9b1712294c52f42f7231da18bd2cf870b6a1aac3154a5e8216936367dce4e91)
(k 8 13 0x16f18bb6d1cb48fe18bc3418bd1ecc32232f87d9c3474997d6ca18a134511504346e71d8a94330aa1c9c506a281a354e20a2e4fe3ac54a3a86c5618b4926a71ae53d448e96994d0c43d7245cd09329748b157a23aa88a4d049fc764f736785b68e97e2c4e8ab58c5ed4d4f9706baf462a823160b494465e45e535b07fa09054a53a28f0328f3b53d0c8f912828886b0d7611c4278d741b48829438ed468a06794f535e882dbe935122f118796917a7f006cdb5b15d869d0f2668b75ea9d424555515b0511d829fc2ad0656da48e91d82d1419aa52a6a1add4e56d9f0f688bbacf855bc2df738ee5c8ea0a35d7a10fb39af2fc28a759cd723b692770fb7d44b984a28373c68bd274cf13a67e362e05b6797b73d8c9c9d91d30cbdc8d0d2273))))
(br 136
(br 168
(k 8 12 0x4b4cd0d7b9a9487ac46795529f0f18e67dcd26912e66ba1e3556269d4f02e397add3d277d153ba953276a99270a31c9dd3d277348d243ca5a0bbd4e1e795299a1644b9e59f4cd0f588498935ed4c5ad63a7df4b1ad75548ce44e96a8e8a7488a7214b512e558d75e549b9a470a0c7d3a4431d0f4e84b98e7117aa4b15234f1366289a92b1d246f2b52fa4cd5387ce52643c6ba72411538786bb1ef254e72a596a648789d5b9ae554a796b732a70f538b56bd4107f2b69c9ac5d4893f4d56b550679756b73c291521433cf2b56a88335c6b8635d272a796443e7242af65ab9)
(br 154
(k 7 11 0x244b9087e9ece47266879cc56f324a8915c8a394f0f15387a3b733c8528cf355721278743c49dcd2279aead4b9a52595175c88bdcc314d22cf0f2ca918b9274918a33d6ab9ba88bdcd291653a96ab9aeb345f6ce20c48d24b9ad8b1d2448949999cc4753233c795cad6e715)
(k 8 12 0x8bdd443cf2d51425c86bac62e20d0f49b346b9624c94f5cc54a4a9e1aa9d87ce445e1e474d78a86199f0f07f58b5e5a4cd4f1af2d0a54ec3e729b2b6559390e69c9b71a54d1d20d8e25b7319a5de735b16256c9e4b7774f878b91ae30ab987b346bafb152ce2a74f878a76bcb4b3933a7ab739b68c71720d6992e4f30f14a5887521572cd23a56f221076735ce61ab33a7c54998b2ae6a60b95ed7553a7cb443d620db5343d720cf96c83c3d4caaa1f5b0b8b1aa699a1f4f10f49d6ce339cbadc09387d259a5d439aeb97313154882d6e64750652523150954191754e1f2d4c812eb7c2b34666e6625174891741c54594753694f5ecb572c5)))
(br 148
(k 6 9 0x2d33f145595496194967a746252672b44879655150f678108832b68b49688713442acd220cb733e8aa163aa4b0a822d361505522f466d25622f4a2d25a31d)
(br 104
(br 138
(k 8 12 0x2ad810429cb6931269c0a3a0ea50e7681aad22990a1a46764ee06b91895c73eb4839a0d1d23a1d6e60ea6b1755611d2e89485c4ad2914c84cb54915545ea071d5cd4422f7d6a8b75e84c936d50b2264b4dc5aaa10b95b82a9237da1af70218f511561577da3d0e073917f51cbfebd950ff639aa4e2b454d4122ed5d7a0d6e2b4b5aa76f0832ab542b60a3551d4156f6d23b51a78c706d4cc7587136559ab69b38117589ab3b56aa29b1634896958d7f56a3b352828e8b3c762e6ac9ee749)
(k 8 13 0x81a9440c48dcd4a9914ac0989ae8ade9c52bdc9dd3ed2a910f5285d9a90f2b6da29c913130fae849ab49104cc3c67ab6da16256d9f0fc4aa68a5cc7b25eb772d244c8852921dd620f54f0f5496353c55b1c2353205731a654aa70b8d3487e25520bac7a4b3d235114e0b5baaa59a14e912bd03143678a51d53526c7149a646797a81ae435ade3544fcd7452d732c48b9b3d5e2ce53d14c781aa6a26052316291af4b6951a7845f5e931322c552aba1a47039c8b71aaa916ba8cbc415222468a2ad4d66dcc27283bea1e24545336e76714591882a4545b9b3c2721b68a3d5494566ac6931d))
(k 5 6 0x2c4696921628d1535ed0e46293612445e8d5a4ac6d31d))))))))))
(br 145
(br 116
(k 0 0 0x0)
(br 110
(br 173
(br 140
(br 156
(k 8 11 0xbd5cdc4b8d743c8cfd24fe0bdc6c0cbd97a53d25230513231e0a6a89117a6ab454e0a70db65aeaf43573e539455b96593d2459462cbd48dc66f0358cf458863decb2e1d57a49571625c67a27ab1122bd3060b378192f61c81e5c3ca8ab731cc88d1978ab1d59b579ac546a9353553223461acabd3567a4d59a2929d2f481891b2aa60a4d449ca7458f2691352f383ab9dc1dd16415353caf423c9a8a4e670677abc0d62cf)
(br 177
(k 8 14 0x15d4a49ea9c574ee3057ab10a4d443fa7c3c91e913d95115d65d227910dabca4d6c51452ae8f488a704753e1c6c4da29d5f3714f4d163759e8abd447903ba4ca73da3d8b0312226e5ea44f212c41522335054f9ed1f092ae25f574c9576892713755d164dd57359dc61879589a2b7568a2ab2baa9c526c25854f873124d503b083c9feeb3732f27129668d19789d24c6d2527f58d5d3e0d6d107d47ac43f83b9d447ac4c09ac2c51e7f11e2eb3d1b8ef0a0d6773e87909f15b44828dd27371575857a25ebd1d8faacc9c264d64ed62334d155a9d2315)
(k 8 13 0x354b1574a494958c9c5e84c9226b578cd416124244b0d18b9ae06cf282304930bd3cac69208f3731e07150b1668096a69e66a4166e9108f9a8cda0b3c24e6e2d76f8bcf6ba1fd57105a6834a7958cdd3d92a46a21724152f3baf4829724ca7c48b3e1231c5d4feb1157498c7b7b442076f538544fb9f5ee6e16277aba7c3172e1a2ab638496a24eeeb9f093a8dee6e2c42f53b589dc2ea775899bababa462b71)))
(br 132
(k 8 14 0x335053dc3dd2fae8f7a2b148bab22f60b2919a7b9952f54197951103aaaa27f3029ce345457a1aa347135181ded4582c542987543e5e0e220d179389122ea4c3cad54b3c54e4e43ea2c5829ef3120a7b89bc14f767868ca6f64152902459f05b0949a78cf3dda28d077528cd3dd720aea494c6797a27ccf2d8d677509fc689ee12287c159ea9a88f71eead22a7bb468612212305aaa9c539ee8f25e60831e0aa548d8460863c15234f20aaa81527b48c154a4bc263895452305a792f12305b09dd8b252861865ed6429b152a2e258cd6c5978cf294a1ca59b0d)
(br 134
(k 7 11 0x5452f1322a37321f798289f25e82c3d8a1158bd24aea2b2fa0b048a8a8c3c99a1ec18291518aa90815c86053ea889f3deee660b760860adcf74987d3d9b2916d17315978a8ccc264a9a8a52a7152cf8291509f24d15abca59ad1)
(br 138
(k 8 13 0x1aab91ca4152227d6e990abb465e3dd2f5cd042f4b1b2a82082d851b030b6594cfe0737536095119ab768ce49a8d4cd6ae16ed1035eaf619aa2f836689a9a37b82ca428b838b86ba4cad053f4b8140b0b590cd569576be0e922862123ca0ab3610d7a494922e2e16349ac85469f4966ca57256458a86ad2874103bb5cada49430d23cd26b20a8a7cd7a795b4966ca5824e52927294d447b840ca4458ad49ac59ab768c942a2afc0eb2524b197fa4cd4a18af624a0b12b9a8a727127645c42b5493a4adda33d)
(k 8 17 0x14127cbd2622a48d68ac481903ce8f756ac2244bd26b33928d743c62804cdd6eec53bc3e9291125a4aa45483b98667d253b451732b59ee504e99f651513c89145af6a6544a92dc22d6eada48a981ce48181a53e2b556a140dee40d2727643e0751628bd2a3030c52a4ee8b8a972dcd4f24e54ab666c19893d13760af428b9d609454ce77350a9928cf02dcf293c0b349881ec62ddcef5192aa61f49948334c2a44499e666266912670f54c943db32624a690fc4a455239487ae23d97340f3291accf44ceba43c14e91d3ccea228a8d1cab728a528358693bb3d22a99ed2499892aa61e4cd0fa8949a2ca460460af64e30450b956e29351266e554cc5a305)))))
(br 157
(br 140
(k 8 15 0x5366f510a367c24a8ae73f06385711eae81a7854535c1d5c9add66f15034aad4e17b152c45e8b5ac4ef8306e3ba4c58a9e6f632a284a7e30e206af4f14e3077b49cde2a1dc9313f93a9c819498a8316927722abd1153cc0f060d7c14ef7b2dd262ca4b1ac1cf061b4913587c3753cdec69f1299f8638472deaf4f15749cde2a29258c9ca2866c967f2913d68877286d59ad6f588772dd27152865266e08ad0e4f4945c0d31560e9f3f3994681b3f1a454948d58a84596f1549cdec6ad0526cb454d59e55e2b3905d66f7b5ae060ee9128e7e4fe8a2d7519e94f948a32744093a4df566b048a359a35546a72921229f26a8d668bd17b3f1233582b0458c0b296f0f759b85386bc1cded77ba493755d6b818a7356b99aca28576696e939fac62ad7)
(k 8 11 0x1ae35e9ea4a069c8b994f81d453360cc4928c131e9e4c443ea33d53962d113a4fd9a6083064b334fe9ea195d9bca44a5821aeacca546344b90bdd25828d0afd269e68ca59a22c9f0b768d042cb17a1ce49fabe57e9ea1ca5622bb4310fa1d4458cb1c9cc621eb7a7d267a04692a58a4693751279e957a889329c4994f452f624ccfa2ab49a99a24e0a91a4b44a79a253c49b44a31579a9632c6a315b7ba4ac70628c4f94956dee0b299bc5429d4653d656792982831d22c518e33c9fca7134f292a7ade63aaf439284ca7c81905a4a44cf0935644fc16bb2928233cd52a2a4af435693835189f2b529668a4951d592763060dd53f5582c566f09))
(br 85
(br 197
(br 155
(k 8 15 0x454544b6b19277319e8a93f49ca0a0aaceacb614e93e0cf74588ccf4f7b1d242763257e2a7b84729cf7a8c0c589ee4795f11d394b681dcc4662a40e5e42456c54589038ac6673633fe7c24e3213b6308b828bd84a9c9fa729394868a12cd22e2a2125b0cd84d8c5ba2d9e7b849c6424e333d12653c54b1916cf3dd2222b491ee8b2bf03066c9c66eacb681a7c7b860c64b653d6b45a07b725240c60c5632252cd3de13633fe340ad6349853b457a46606b511a0fe4996e323562dd2653c16522b5192325b9ae93058cbd48c64be5b8ff9706e2e6cd32a5ea78a85049522ab1a4dd42148b0d13686e9327891119488dc5b35c159e15b297bdeca7854c142a60b295888aa52476e66553c8ecf5723948ad044f88edd6825353c93ab5822c494a3a8ab34548a711a9360c15a333)
(k 8 13 0x21361212424455728494ec256c942362a94cf42c6922457a22b631632c69122b7b2fcfd27190a72a2a90a7a8c7445e4f1516e4784ed44b753c944cea30d68849cbe6bc542a305454f79fc9612105538b8cf4a8b450629d274fcce6224d271ae2f64e0939fd8d034ecf41fec66389124daf1533e337304f5a24271a998c12929ea1acd3fd454e57c13a54c0c27a4da233e135122a5453f27f8367c658e213294544f72ea71839fb3c9799a7f05b24e2a4fd8367b1c988834351da8ccd6f4f1424989eae7273f93f4b413e6b5392624e9f3f96b290914e51ddb9af1511d9383fc9d1709ccfe3aa79e87f2d65247449b5e2bab2d9271495393f13fbbadc9e99e3fc9f1a11c9eedd8f8319f9f4591d232d708b93afecf27e9c9055b8b2c164f2924e18e9397ca7db8936bc56f743))
(br 189
(br 155
(k 8 14 0x33c5ec240ca56ce62a2075120649c56320ca568bd949a31516555d498a8abc545ed44022726bc546bd44b719c1ac4544aa8492965c93142cf27294ccc9e4a51923b093588ac6424e2a24d0967a664f0b1a891d998b94e4236928ec249a849d8d63198a9aeea30250f2e50cfe4253949c548ea2b33cf9514cc15b39b2a6a12723d0c938ec54abaca2b69329c1b345456b344a196e11cff970e650c8e3fa9e2b2f139468bd59549949432865b85f1be5c6095a143278b69f8ceac5250346a4e2068d49f2e7f0c13297549e322365ea725e06ea725884a32bd232cd3051a938a85e95b2915ac1292a89252a982d19988e854b46ca9315a2dae6346caa10b18e9432dd5a1ac424d67f13a8493c424d63f91ca748d259f051853295af7)
(k 7 10 0x4fc368b14fe922933f53c5633970936883456f1d678c718e9135e2a3dc4554ed14264a23af70f78e8a4dfe0b33988d715a8eb3c244a7b89971fc5264e33522a7b193f27e55eb39707d9fa9c58a4daf158cdcc244bd8c88cd2424e333f6b90523b0d12719678869718cb344fa725b8bd93c16521b42c6af490d13ac342f48e638936b9579cc662b43))
(br 213
(br 155
(k 8 14 0x464b1905b2b3c4e59a4e60b150a4a07196688ea0aa768cf4f70b12c7153dd3e09cac6333d1398ebdcff9f066ac63227e9ca4e5216268a12cd22e2a454a0c243462b1d2caa4ce59e49dee4e45ec644154e1a2a78ccf46092653c54f72e634519b290922b19a4b3d222c49ea1222ead39652cd149939eecf304588b1668f760a7c948bd19b038c8f784d8cff8d0aa4a855669eeb519e0939fa1a84ca42859e35cb749c559a4fd394745086697b193583749c5562475ef571ca6b8bd22a2f60b295888e9957219a7ba0a652be93ab582454b122a8eb34a88aa29c9360c15a333)
(br 161
(k 7 10 0x3f9ae93c1493a7a4b4a1678c749b3430482a3b273fac48c8d14667a0feab9acb19489c8b7c69ac9ca9e2a3349d4b485679cc2fe244a49ff1b270cd5bd5cb893d8eb1f062328ecf4cfcfa2c93a3a49e324749fc642f522b19e8212a96ba4e521629327eb7aaf394762a5b)
(k 8 13 0x2136126a56cc42362a98a533d09fac5154883362a5eac6ae17b3f5389e8912c43735d8d2719125534ca4c55a4ce7b7f212266cd68909029e3b51998a8cce0a58b464a2a429ea31d0a731ea3159e8f723a7319e7bd5c8e93daf91da8a4f3398848c9c4fee224f5714f3f8eb3c29ec658e4e9fcf427ec7b895731aa7b193d06b3e9273f6bc56337312d66a7a588b1b1c94a2ab749866cfc7f55c2d64191c7f8291966b1d9e4fd2d2c68e9635124a4fd638cc544767e8a9032d73f8ccf54e2662515a539aecd2c426729829091ae4fca59b0d22a16f25a8a533d26a40e7a58d1d5dcb731cd719f579fc6706274b1050ca5054f58e7f1a28e85048d41d8d1d63a4c9f4f)))
(br 155
(k 7 12 0x13d454f704767f199e9838a9ef451838a9ef57115416db331335c933454f76086b12f8a99f0d3deae454cd1058ad147bd5d33a4a144a50d42482305150a4a2f058a9ef095686794f8368a844f4d64bc8cc14fe2524a5198a9fc48983335884e6524be2b8d1194be2b45182214c135ccd4e4a5eebd)
(k 8 12 0x4f423286d5ce622b3d2ae4297a28b4953c66c6436679725a8a9ee33cf7ab9199f8cf22b3d19f3127a8a90a0feb129d7b19398cf14f3d4c453c66065451547468c3449e0a4173f3199dccb193d638d3cfd5710568a12c7678d12530d14516abd9f9594fd3d81c654e979054552908367a530d15a6b95158d971624f63b3f53c67074f2de575270d6d7919c7cfd4e2dc45e2a7f09d8bb3c0bd8ce548ccf54e67cfc588fe3454e21b2d0fe5553953af4434fe53a871e55486c757fb9c9c4fd6e63dbce631d3f272bf86de3aa79fa1b2716267e7d1743)))))
(br 69
(br 197
(br 155
(k 8 14 0x344a48bd20b653ace4555655262b1d3dc6884a62b49588bd238b116215cd6478c88c86ab13451d182689d4e54684f63a56d249c9493462b655b85262b750609dec70567c2528ed264ef7bd9b45699e5e8cd0b272b3d524a44e57a2b539a4a071958823363bac5582272a8a2b753def6052503b1ac6333d3df3e7f0a49b181dc42f64a24c4fcee6b82ce6321622b95f9cc6482c248c8bdc667365678a8c1481903334bd589270b8c16933f67c667a304bd1492b9053bb3c2728cac6ea2d7092a25ee931982849c667a6b23a5890914958c671b838a9317ba444667a2e62a20a81ac59a232af679514a4949159cae45885bb3e722c62b190b8dd4a8e0e2a7bc257aa3)
(k 8 12 0x4fea2b11627f13d48a4c4653db1a1eb72529e83fd4448a1ea95396e2333f2333d63e0c638436de8ecb42e4cd9697a7f33d6e11d58d445890687ca45b9312ef25a8c254ea314f3463a8c841672a7cc45895182b44939171275ea3e73196790527e93e0c939fc938d19c92756dec5b90d93a8e5234468dfd4f31c56c5c14e123076fa79a287c3493a73198a9514e565068ce57b1d27e0ff818b893e046968c54454aece57a0bd2c6bb39b2c667a15168cc468c55ef43))
(br 189
(k 8 13 0xa88cf9cc7424f53b084721e35a9da3050cd3dd724242f529abc54f7568cec752919b153dda325129b090568c34678c749c0d6475ec555a29c6394e93b3e3a29cab94993b3cc0c567319041292609de7209f9452620a915ece6324248ca129123211948d260b3927234441673194888cd1415305bcce63b65678ad0ea56e0c594ea4fd094e55b059495728416e8d4757a204a16a8cf668b715c9323294cd41ac49ab67255e333f23a2e319488a1d54949ad5b4958e0ca489917aa4ce5822a7572e2a0d2612093b193556d5c2393967d26337527209356d84afaaaa9ce40d7194887f24d5b9d5e848aa7394a468c66ca2c51d0d6498fead161469a25c589302b88c3b19ae3291a4c162a22b290555896b5954982b45ef37)
(k 8 13 0x8a9635710d464ee5b85ba74b12bdbc2af035891927a2e4b78ce5e2a7f09ed8d065151518ea2cf63a48a9c20d9e94a7a16f8957c2c63b51989971dcb72c68ea9e32a310220d9e20e5227f578c9514a481e5e7b831278284252da79a3554761a29cbd2736509cd15a3151655c853abda31d9e915475490cf53abcae88e19f398b93933d6e1d51d53af6334327230682c65221456894958c742f48e94548d267e59451835d8e8b499cc667a41486a129c9d44156230cb1358fead948bad5c82894c9d195e8c6d8cbad5f2e7f09cc168a48a9c6a8bd3f8b12323fae54e233392329167a8c8c8772b433e9319ba91945c51702b2cfc848b1a463349828aea93199e9ac4e5aa3a8a12724696f495886a8a35e9d48b8b7a4ac4d62c7171b7ab83f2dec7493f88ca4455e7e8b84151a91a4ce59f838a8949a31514968c15ef37)))
(br 61
(br 189
(k 8 15 0x464828266af038ce5c8495f9295f2af978cc54f72322335f4164e24e91848abc2420b5f9892514113345abc6606b1a88d50eb25097a66ae24ca4c9ec61329394f634f92f6bc662a14e82d7d490b768c344c8a8c0c86ade3a5442a4ee93b060b3199dcc454ea949514573e10358d444655f3a8d54c89949c56ea21235c8cce563514a481919a484fa44162cd36923490c19cd4d271582882c9c2c3058c84f82bd9503526730558d45290a4ce582949030dc2449f3e9aa778c8c10a4c163294e1482b54fe4bc2760b49105488eb031224a5059ca84af15cb89f20b271094f9030c19cc15635109f4e60b290b99d499ba84296c4f9fc3f9ac58a8e0a1054fb2f6540e5f15539291398ee7c4c8b0b06728ea1b7518594973608a8a92932c4235264f68c1666162c16148a8b182b45ef37)
(k 8 15 0x94cf5190a79e93d29d6f7f2524152998845e2ab99e8a0d5c828cf8eeb19e963253578ad24a2abe1feae1aa0a3a8b3e5713a7f58d7e7a1635f8ac0e33971a223b09629418a9274bc8e96351068d560a2da55ea3034363b339882b3578e90358d44a09af158c881c74266a78ea2ad112702c6baa8eadaf03afc667b7310d8a8828d78ca7ab1082d463a8cb1435e3315818a4b5c86cb486d5c6296216358b5e33032524365a212c5054563199eb5e07ab3f8b713e2458e7f115868c52af1981a8ede5945250d40d8c4c52986cb420b519896335c9f8cc0d4f4f21a01dd623f94f63a4a4f199e882c2539948a329220aabd26c655c48aae2b11955e92a3d59ac1054bd82850c120a872e7f25e939651aaa2d26c6a78a96d123051298ac5cbaa0b0d1624347f5ca8e6647458c15ef37))
(br 155
(k 8 11 0xf74341dd331527a7b9828286505bd24fe7727e5d692c18ace4678a49830599cc4ac807d2bd24526671758e0e2a1ca2848d56b3c35ec256b049f88aab692b182ca455eb23033f8292f1430529219ac557994357064365e4fc48d260a770a1e0e7e5ce2e50cb7a4ab62a7bc241493cce59e45c58d634949c678aeae6a4a46e23634958cfe7a19a416bb3f9493d2ae5ec341f5435e983abcfc2f522304921469f146d75b8245626966d262b19)
(k 8 13 0x4a494a2b61099c0ea2234918aa533d13d2929f89fcf606b10a39fc570719252b0a6222a52562b72a67b7f1418485193a77949054a533988b10b12462ab99e90528a12251c16be27d45abc0c2beb1ac6921aa1dca89fd635f81cf529282048ac67b5f818b1a8ab75445ea5357a4c5633971ca1aaafa888d10313345a8a9e3a49e2a4bc27f518e99e2a2d78ac244be2a67b461a151306aa2c55b330abd46071d2670d426622bb3d454a889fa9e2b711519f82f67e1753bd5e0751588a2cf440eae17cc19dcbba9e7f5162c7418305307459f8b10c6c5d633f9e92f1053ecfe2ad78cdcc9ca3a2c2c584862c25171518ec9c0b69f609278499422a9f508a75eb461a4a412273a2b442734568c544e67f1d9e9150b78e91da4a14af11d4e48e19f398b84c9cc474be17d72a35b82f751c7a4f3953af63343)))))))
(br 134
(br 104
(br 93
(br 94
(k 7 10 0x26e1ae819fa1f510bfc5ca79aa6f0909123345454d629a53d912b35bb5d44f33d05f53820e1335465af2f09fda58211749e675b2e72518dada7f61a89271732e761a8a6446a3b19a2c142bcc1ab862a336b11937d5c8e214359ccaf53893584aba5f196b9572b2828676b06ac3d8a1351a0dec14246e0d64b53d6c11b5b4dcde2b77f4dd3e42439b046e26ed52a35923dce4f21)
(k 8 12 0x63a6f3f26eadc9c9ac2411923506a1b589912650a36b73d15e5a91b210a9b28126b5b0c9ee62a3730a9378a942d966f0508d1e6662358a0f321ab89d08d1b8712ba45260e6550aab528a84842929829cd828d508a1048b166f0557a7ca6a0a3153e11e53a345f11ad754835d53510de4c93f2f08b2f8a8d65724f8379ac794cc86ae15ba888cdf5519b94f63dcc9791990d5c5aa1226f052b97c8285d1e441b98be157a8c850937b5d2649c47d6c978cf11eaf37151133a8b05219bc144652f233ab0df5b9ba0d5ed5))
(br 85
(br 73
(k 8 12 0x8e9af3f2869399d9ff0c8eb0249eca8b2124be2b6308d539154245686e6f9bc0c6696a8a94f58c90cfc4b96ec12ee336c351168278c74f1af7363ccc3060a4546bc2460891a8ca59a2c6912b44567a4647966916820c1668371aec691094aa4a566b5c4bab4d23044a533829619ed8c4ce7ad74692120a90d442c32153cf45460a5459a4fcc116a7990cce3bab22a25e97048b06feb731e660ad66ca515a188d17799c74979054865299a44ad9b8a0b352f0a966816cfc7990ccdaf7b22a40909388c15b866cccabc842c68366a6645a0884a3222eaa1c6c715169a0cce5e1e45b8371aec6910f24a55252b5c25d82ad348d7252638c793a124d667551519ea122c3694152f99d8d1b5b)
(k 7 10 0x5b8359b51a890834ce6a56cde2358e9d05d9ea66242a50aacd0d62ea36caa710515a69b2921a084ea0d1acf13e20d339790512260e34b510997c55124bc2f1291e509489ad334e91d4cc828b94650966e1466aca2d67b5909f22d065163b4353af42766667820d9ec71592b28da88546b36b8ca9e9e12284a9e6f03))
(br 173
(br 53
(k 8 15 0x234ad0f26098b7324282862a2a85c3843d2194a2a8545849b5d836514d4a6422529366d5c62a66908914845b1178ad8c44882a34f333048c9c5bd590949c66d1462a46c611a7999d946289199a420c53acd43a9072966d5d261052ab3460a354226a62a5c629dd5e9f105348af989821e49960531909054846050a10b0f54cf54e42457a7cb4a4250d1784ab484921aba070f6294128299534604b9a0a333d1324641a4eaadc085061e855cc862ad528a556425153a1699e96b82d446baaa6847926527219988533424d2227d9b51424aaa7b21949292669f060ade672105cc85196acf48493d15745d544d6af638ccbe2a42457a12275094fdfc8aa137125e545459ed8d8abd21e848207612c6595168587aa67a0a8a161ea98286acf446d0493aae8321257ab4a28d59e88d042d7c4f87187b2adefe10b41abc3e42cf)
(br 69
(k 7 11 0x10312ebd1064881e4b6b78790f97903242832445e84b41c3c66a720620ca5b284859a9143cd2126411751a0cd40d4a43d7aa7082a35224855a93198bd2dc66a744855a20a8d48a4c9f291818c840e1ed52f4f2106a52f59a24c4ca522de83551459387529d6f0f908b716e75232992122aab1d943a927578caf65f1512146a0a414bfaaf2120b63419411523ccf454c14a2a7a2a413f0eb7bf941abc861ecf)
(br 45
(br 135
(k 6 11 0xd590ac33d0bfc859f4113d908a116f03a0e64206a9828b0a4642067d06af210cf54a66b0a87052a8b0cf559131b0a87053cd442a4b75390513ecd62b0428b216299f09)
(k 8 12 0x10525eaf424449056289749af462905125bba6a79a8840e530560adc90893c86668a8c54a494b349994e62c85824d4449272704bca59ac55792126acd84855e522bd8b511292958b0925e252c566c5449d5e4152f608cfb3505a8ccee29f14a2bc5792ebd2a224282ca582b749881acb052954e464b731c5ba148c929bb8cd9aabc49e8624a918285295c7b668a0a535790d449099b09418abca4486ae8a89a9e6669310525e82af702b2a9d3e24e8ac64828ab210aa2d45d334e2af133b9a06a1941336ae92d449099b093ad543896e206a52f515448abc0c5bc543348d6085eadc8d3cccd262668522a418974be66bd03ca357a11a795bc0d4ed7))
(k 7 11 0x9331462c14bf899b04b9a0751828bfb5441b13292670590974ac890925a8cce0a2bc6ac0d312a3059e9e48c98a20c829e56e054ca506552050552b34498a70c55ba4455e830fbd83ccf452b3505b18a6a5321334214a9a8c14d501ba44d74994eb7818cc3aa520ab296692929bad908316e624cc581d460a58d3335d3e30460a348a98a795b93c878ab94b15b18d3a9a314b7b8d06672f))))
(br 69
(k 8 10 0x4a456a5f1524224d21ab849ab62a4759f3705ec0d4e10765243579491917a20eaeb78a82dca735a0d9e1065688313aad42d94474b65968a1ad22bda184ea848a8832f485b2a9c0ae4f41b3e6f6b08da8a322450f5b91533c57d4e33c97c556ebdc0897c54bbb0f212822167b0fb289708e99e6ba8a9e060ee24d6e9114e67c3c141aacbe2a65cbfc9e7b810cf878aecf64e4be2b65a1890cf46a9424bd7b152522de2a2dc94ab48aa1291498b720c5ba454f03056c9d21948cd4851533f1a121c1a944a55a9312127b3cde4552119e8316ead42d966f8b)
(k 8 14 0x2dc91050a44ae63c5482a5e0ea5fd22935bccc9085fe072982849cce3a48462c152f15e2b9053b84a5837f5ba4c4150b3348cdc90a5ed72425092f2ae13d8f4f22a4eb5e06b79611173b96e85077aab1c1e58a4e93ca0cbc4157142cde66107294140f2b74fa846bc0d4e266bd2666ac0c99dfc456ae12f154cd7a25c3f356079709f9cd635e8cf81890a849ea5e2ae739085b4e6b79faf44b94e3044bc55aa67c0c5a3342f58a67c852f848d71afab16e9f8b75b6ae7317a539aeabd8c6281733dcba5ca75e841a9d9f0342d3c6a97f55467867c9eaa85b289f0852b44f924e7450ee4ba44939558a89162860a7d4e5b5ed0c24284af58a27abd8a89f33c27f614fc54b612123b51322bfcf57ac51614fc54cf3991525c62b54cf8185fc5a42b149d99dccd76b)))))
(br 102
(br 85
(k 8 13 0x5693a8132a5cc543f88b93905455820aba159f1d10a8aaf5721a5412a260c745863acf54c841731da88349035cc745c90abd9e8609860a750a0e5ebd8ac649a875a091da888343d1db28bd15ac12c64f95aa18ac2416f4f2c2286dda9c9d32a7ca4a3224c194d2a7b0a44292294e87f25d26ad6089127a06534a4e9f0f09334b5d5230ca78c78cd8c49e0a61a4493952a0a7a0fea7a7c3c6091909c1ec853f96d4e9f047938639a6321024513750d35208b291ebe693fab5422aed5cd42fe2f53a141a47553cf42c6aaa154e8ac657329)
(br 173
(br 53
(k 8 12 0xa16787510f50b3daa2aa4bae4489274fa857a16960cce0b21105b58f22f45ea86e20758a9e6c62f45ea9c2b542cf456ab191aa4d4a0972d53a8509829f5e98a10f548a940d0441cd59f091424f440d061e054d05024950534a855a43c879828521e60a4d6e182ad2441024745d2756a84b19371537f103499396e83619430f20d2838195eb91490a2973496140e0ac115e424fe464b1ae27f1263f90f5685cc951526735b8954d249e0aa14f8d707f2ddae16ed7b29a448b0c495722c255508910fea10ca8960a7d7b29)
(k 8 14 0x57c6a88ad8d33ddc5c5c8d58c883849d4315828cc1435c49a44f21270341887aa54a24c609265794363081a4a7a8cc0d3e2ba82a7c15e8954a94418a148b0c9e15283106811530510f54a946086084269c4860d845bd3d0226ac182a7c58d06c3ddca443d51a7a7a40cb0c3d520d5abae42e557aa8b96b9543153eaf9085a449cab5794a843ca446a9515e86a85d5ea0c8a94e9f50d56322dc4652644af44156e4a57b7116e4158a2148adcd19aa82260b210a742899a1535a795729ec329b8a7c1293fa7c5a4febd4bb5c45e8216e5ed245856f4194c3d8233c50543449d48b9715e9272aa7f9489762a7c9aa52d70e21134162a530f8496c5c86197b1914f948c767c2433e12242b99e85eae411cdea18cd55064542b905b28b724293c14c3278a724eb8d8461cd467294883ac544254a1423361ca55a8b))
(br 181
(k 8 12 0x35c5ac0ca116f6f09f2071d628a53562a27c30485488a14fcdc4fb5e527f2425183058b21b9ccc2e5068294a2bb5f415aa5753ea71274185ec65295399e17a90a9c5085ec9d093f88553ca405ea85067f378569fe13151572136341b3e6e0b744ca45bc5425a84a0e52284ab85eadd57b7a0e2a7f05ec667a16e8324652a7163142a341b3e9e8b05ecf417a8342a2435d6e0d250ab586a907f4faea2f4c382b065217a9749c82b149f8972dc5a08941ae4a142d3c10a89419522b5429f8bd0b75ea5c4a64ea160cde4233d2119f031298197a35438af4de35494af50ab90beaf62a94b045e85ecdec62f52230d5a0df1522b294fa86321d441b3c678976a8525829f5ec541829f5e84dcfe9f508ad5841a4a14f96e5957b4f41ca6126b)
(k 7 13 0xb92671d0b765e5242a32911518e88ec8666244758adcc6ab5c49e3a8a9650f250a445bab652474488a156c5446522142c356ca66e1ac96a42484295063d9fea254a9ca89498cb1c4252db791d9fadcb2a7a0b9418c1569bc0d5b4d8d0656c262a0c69fc2ba8ec68324a24e81dc6ee910575b90561ab65337093b3d158c88bab6125945ed875518630d02ad94d0f168b))))
(br 106
(br 93
(br 96
(k 6 10 0x49c878ababe328d0938998ac64f217353eae15f159b95c37b5d1b2f0a96b85cc64f22e4264bdb9c9c2a3193e9733746c8429a226a265988b9cfe3305)
(br 132
(k 8 11 0x2824190d6c1af73a9a9ead8adc845857a4dd5e5849bc844bab151127adabca8af532732b2a097256c35d4533918c9e42be32283150c55ea935b12a35e424dd735e9612629add693514c86bd6435e332f448a78c70950832149b5ee751242082d74995f5b54a0c134714c9122a3735752d0466f737a8dd52a4544c97b515185ed6c8a887d36b7610afad93256e9b419788c98b5b15f51232b91725457f57aa6428d)
(k 8 13 0xada6f51082db6a33f137a887526f512093d10b513e855ea39b98c841e502a88abd668218f596364315137a892656d515785ccd74295f519f82a241499e52d08156432c74f229d1635c8b498c714e63d3cd79697c2093f4994f29ec72a2d714f639ae6596a944691905747a564e29c4f6ff27ad93d05aad4bcc6d6c2e6addd557cdc666eaf90aa42d67a1af3d378d753e42046cdcdf195788325ab5041a89510a4a6743279ec8428ea2103512d64e0a32648341146818a8539ae8390c650ab9)))
(br 173
(k 8 14 0x556429ea9c8493ec503ca6643150a6c862a5a49f628cc0f3270deb99090548582848c129c90a124850941b3eaa0f25c92160ccc48583156b831583310536e7519894d0813cb3ca6e1682172549545caba799ec8450642157a0c858b098796c43e424249ea3284a0c50424e855c8b2a078754cf6430f678c11095689ea5f21879e62a8b163079509810755c93279b1c56322672f414d720a62a830f60860c9cc50679e5771bd522a42bd521bcbdb3d4279c6ab46055253a2ad71165493d2625060751262c11b89eae49e8a6aaeb9cbd441be2a4f59e8b18ac1268c519f411733d3cc3c3e85ca154e14359045a073d42ae59f559084c9ae2344d17a79b1cbc4bd218786e2b6d6242ad157a0c3cf2c5083132ad065a6a830f90b3e126b)
(k 8 14 0x414608973343c1e58a8aa6e7514630642d70a30a19fc6498a6f219e9192fe9f27a51b5e2a4249f1214250615260c0e0b1d6292d48432ccc2ae9bc24849837f4f8a94255a18333109a788190aa930509b9d463ac510a4850958d060379e66f214255acf26e8490923284cdc60dfd3e1e450c64a093309568bd09728d0a102a384ae45eb05af1535dac2e6424755215321c5890ae50913790a124271628ec68326e50e0a2071948441c27171d12b0f6780ee6f216d7370a39bc241359b94926b37c6a86324bc5854197a2612ad43e2a8b)))
(k 7 10 0x1773f2c3030a331ea29d15b81ad4c6c84103bfa1f699896343ea22625351da8b0e321038edac4be1f5b0c7b9912bb90aa42a3030f28caca236067b489194a46923216cd373098ca6de5453749c0c57aed3ec1))))
(br 140
(br 130
(br 98
(br 173
(k 8 14 0x12f22e536bb652c24eaf45471a2eb8dc3cecae89b9e4c19a84dec72f26a4d70e53e3d7a2ed639d96357e931531a3b8b2dc4bdd54609aabb4985515a9798db09e57b211559a8bb53e6e2bb43b285f5637550cbdcbe922aa9f16258ed37d26e588ad908bb2c3638be36764ec9296f5ed5a123252ddc4b092f0f36135d8ca496b04ac5f1b619daed7b09169848963590913a4dd498493d536a29112548892d450958a7ee25bcb7aeb972ba3046bb7c5c98a6b77aa8c7ab49108e4b1062d4589fd3e13d6a5afe2b777127aa4d448bd345b9354dc9eddd85227b1a24d4b0cdef6b49aec703)
(k 8 14 0x16349c8e93ea707965ec6544a70fe49d8d3e8ecdc20ca78188ed266e1fc3fa4f5520640cfe2a33f53c76e627b2724f2f27aa495a2ef518ecfc84a4269d779f84c57a4aa5c9fa9e064fc9e93fa8c749e96f63a4d3c539150aec752b095ea93432426199e454aea43275e9092c715486933735dac49e6e292dfa4d6f212a497da8cdec649c938526eb519fdcc14f519fd3eab3b04696e764fd21578694f897a657a2648d2926924d8e1216aa5e4fec2950d21ed5e5ea9e4e634426926913f484ae9318d90abc2133b1519da9293122afb18a49a42ba4c49c4aa3582afb9a7c090e56c2a4c542444ef1a99b0d447a2ba909bc58ea2485336193af66ebb))
(br 104
(br 93
(k 8 12 0x42d26a32f22b6b13f418834948e4fcbe01eed73d9f97c485324bd7a836b80d2d59fa3416a42b567f3d539554f42f5061519fb554f6b93dccc38485ab4d14f2f6395111e24cb7a0e9b098b82ca8bc6d1445f1ab8cf53b04295b719ecbc5083b17d269dd364f5b2a25ce7e2caadd465e2d45971a8d27ed5165ad89352437d96f6cfa688f2926909fd167a8528a90a7aaf149348ad50890a3c9093da29bd0ab10af15aa127b3c05f2394e8b1215683cc85aa0950a8f2584f20cc613fa2a428f06d56a84a2a429937af6d737)
(br 103
(k 6 9 0x122ad90955ab422cbd4195a2122135b358930c7a7c0d565bd6550c93d6d168d48d542f52224f43bd89ba4e9fa4c5b8c7a7c0d571d)
(br 88
(k 7 12 0x24ce231ec653d178b065e933f4dea37b2424f95b5b0cd4f9ae0aaa14d584d444edaf15bd84edaf1536842885a8c242d3095697b8ea2e8b430cd9f87723a6ba3435d9b691aec784c9456d2e35c962a556474ad459090a4d16a31d028b49a8a9d0ad72d8ad1692a68b3d035a5dae08b2b9493591d5b15369652b6436b)
(k 8 11 0x26f6335daa5716e939ae12ead24483c882aeca6adacbdcbeda6b103cb8d515e6e3564e4d42f922855bd6c2deb6123519b84dd3f9b9f93fa189ba7c594d2ab16534830676d76a8e45971653d379d83b1238dadadcaa8ab6bd0c58c9ba2f161c537bd893af77126e6be4f63adcbe2a9319a4fd3e5dc3368727aa828769236d73f6b8b50cd32a441cc2f6a37b2c85b2877bd5879426d2d70aa242412456e3689f2859a27d2f5ed562a4751513f928bda8ad481aab3b16a156b548951aad6c28a48d46aa2065dc5ea64d59fd163a08e2d4f73f6bdae7aa7))))
(k 8 12 0x4fd7526f030f2aa851a867f49206216922061f6933f35dac2093f1759fa36e64fc3e8a724ce36907d359268da4aac9fada9b8a7cfd4e2d6147ad9fdd45b4f266e7f6131739a4cec358a155a76163494fc0ba9ad1b639bcee07291625249fa9c8195fa4ac408d555434940d636b3d83fa6e53a7c46b049f96bb683b08e24cf671a48a32875f2ea60d3d4e5ae6eb19d89d8715e926b101b6f68d53a85571526e2ee14ea3bed267e27f49139a49aed65b4a4a74b4877498a2a654925af41433cd26d252546cd9d818db0c8532bd042d24f68b8b9da4a3589f4895d83ea753129253a76a12922936b4289f97d3ab19e81e54d81879a494f371495094e49cfc8183f90aa1a4828e6eb140cd76b292639374fc4297563d270214f3f1e6424dc53cfd2160949151a4dac4994f3f58cec485824dc17d4624cdf4958aee2ad5)))
(br 132
(br 104
(k 8 14 0xd51255e9ab5b23a18ebb5551d6ab3c8e8adaf64a177352b755475aac509bc957a6a8bd29a9ab56b64951d2b68e95b35d8c9a92263aed8a123ad1e455a745595a752a2a694d9ab54499765a49295a811763ba4f713c856d2e41a44b49a4536ba9aa04536e624b69a795749eb77135af62b2f25e678ad2af35628cf137556d62e75108dc6d6e9abb6ac844bd574285b46a3a24c5b0d2b88a49245b4faf62acd13b46aae22c459ae9e23b4f23a4fb16ca13aad0cd4293e2d2970e64b92c2f8a2a5cda6b56b1492917a4aeeb62746ad140b6bdb28cd0852daf6e3251435388d6b8b59565bab8d5173c8c968a63c76a20c55e96c9c9264e9b4b2817f07499aa843685cdac4fd6d7a1b42da7c36ab6769718e13ad72b69207149b5cad36aae2ab1)
(k 8 12 0xbd0bdb58bd3cc7448527b9a6e25e536428dadaec11b5590b3c468b10ea3e97aa3b185eac4589492926d2f66ea39cc54282a2a2e4be926bb592124c9fa42bd2425191d3c92f46d25760a697b4935daca697a9f8bda4aee2ad716f2c620d4f50eaa163498e9aed60f2aadf41850624283276aa242612c55b8dad85bdf446a7c15b39ac52e135556b623e2ab13cab67623a5e944610c24851514935949486e7514c97245c8acdd828d27e12f8e946a210aa331e8256d55909e576c50bd9290324abd8e8b7d04d515e819d426a8d1d6b7392df1d67855c0cbd0b15ea7c25543a0963550c4d5e6ea48a0d6e6b398a817a6b8edac526aa2e34992aac162bda493f818819d46ad356b3d849a8449ac557156b827c609d6b735042ced3e1153492f3b56ac410b6ba8c758acd))
(br 107
(k 8 12 0x2e73f27e55e720a79fe5ec74d1491b9460791b9ad265cd4f5f20629b493f94e344c10ee4298c32acd9ba7abd0ea4f57b0335dac31840962a329a3aa750a182792c526344b15eaec1ad2e1543e9e54627f219a8afa5ca49e424ca74bc85a25242366acd1261270330635ded2f2160825d2427526d11273f048712aca4ebe1fc9ea4cb627c4996d5f5e83fc0d213a9e56227e7705716c7b9b87955f067f025e6f83bd83e8be971fc204fe4b9e4763d89f95466b04792da4ca489bdec6e28ed6689739fa9d433b)
(k 8 12 0x1e40d33b3cac4908909e71a07d9ba3582bb0a3a09820f2ad58d8c5389bc851a1633727735b682f66f490752f4f35b32a4d69a7b26e55d819aceca489fa92850cd5a69337b59412154928335ada0c5794e15f3729e6a1474d1473da4aeec64fd35282141abc84de4856227cbb9ad6c55e4222cbb177a3a4890df4a4db4cdb08bb1427558cde72b9063ced5a4e57a3c8ad4e445836ab6c62e672970b65245cce4da79c1857ceca298e8b1273caec2074fa6a8a5ac795ad8c2eca4dae6e5a44e8eb6d4dd49adce67a15a58eb658caf55ca731d77359781f4f35b15e56d372c5176b15a638ad9b87926f6bc6aec516ca5f6ae1068b2eebe0bd4595e7d07d45adc5ea7a55adce642d1))))
(br 107
(br 146
(k 8 14 0xcd08b954feb14f4ad977610cd9ca9ec127a97b441623cc56b628a8d17a652b57645418faba7827e652b527ab94853cb7498aaac979579a91520729328a956d6d9a2f42b68d5e85baf62b2f01b51a93558bd8ab3429c334e20e35146a4d564a576316a49c4a919a5ea36b6b168c246082766253e135158830e5ba7c244fe7640d3f3293f15709a7881a7f3b162ab56ca59a0915bb04609233f2caadc242075ba890f4fc730b7adc0e52a727e5453f948a19b49fa6e07949a35561c43da868dadd4612b10a4d6d3f17a6ac251abb68c14609a24a4ad3456217a1ed635b818b94f63ae5)
(br 152
(k 7 13 0xbb4844c890d344acd5060bdada5c5e8932743faf506bba8b5404a996a6c112a2f512146a15b8306d230509d596cad9cc90dece2b1a89539e8a7252849514f4ab35048d467a30652b768c142ecab8e95357c388c13fd6cab2ee0ae5)
(br 114
(k 6 8 0x2b461652b912956ae6c1038a0d4a1c562d12731d15a609434a458d25a3050f62b77517a71a893d3466b21)
(br 130
(k 8 11 0x40d6116e17aa1a8c8417749a88b754458ab62b0913984a760aba4c254227228693210ab5687b0b0a36f6ab50c262a0f6a788d2b6486767fb0a845bab652cd22a2f7152d8909952de2a89097216a28488d2bac6b619a3c8b705b84a350b510bfa5e422caab2baa895190ced232912e9d8bdd0c4292c252c19ddfce250d615fc3ccf56f1549824ea2909875eeb65b05acf67eab03aa5c9da44b6330852da2b2f5382aafe97af4149a29235184a3576d1)
(k 8 12 0x1851633d0c68b95b5ed84335720a650512cda4b049a98214a3c9399ed6c2a375a4ced420b0a7a79304ff5f05e94e921fe7ab0d444f5792a983355cc844ed2e0f2b79e89aaee5e0bbdbdf4bd1733505b1ed0ab790b44908ad58a3a4d4bd142274e25bac62a26abd0d5d24bd0a34be928d5dd4440d722f56255c46af53597c55aa0346f6aba4cd4aa8346af5b9aca42c28da68b697a6bb5846c0d351350d55ca360622e81509ec546c240eaa6896eb61ac5e942a70ea344b69355c559b09)))))
(br 104
(br 146
(br 130
(br 132
(k 8 12 0x13f2ec62d574f0bb1226397bc3ced8b651522c66a26e564a731e6a8d2a5761774ed2e2a58e31a919bd8cb7a9e1dcb8d3caaa9f4e2449321ea725f0f6909de1d2e5ed7761d4e4d53b63881a0c3ddecc4ae2919bd758b5b13e5261e21f438e826b4f4dd1aab1634dd1b5b678668aea457b5b628bd4fcc711a5e88d63d6cb981baf523375dd4431e7643d8f5945be6b3ba78ad27e29ef777a195d08d2b6f62b4bd0aaded268d48c0e6f29)
(br 153
(k 8 12 0x2bc5b6d2c129e27f4fb493b09f3727e13e6b60d3ebb2929a9a931d280691deef63ade24b1deeba11abfe257b27f8127e57da59b49023b8954ab277af88d5dcc75d84f51d53840e3aa7d5ddd5631d83177538cd5b9ac234b725ec7d388ea9eef8ba78912a44693c818f25c706bdb56ab17a46860a36f6bb9b8afd541ed1b0f2ec5b8c4ae6b7b18334f771af94997e9cafae6246065cf3f371995398a66d3e2c4c5b18b10d6c5879495dddeb751)
(k 8 12 0xcd2d32913b1062dcadb15233794d742b6c741a3a19ea731b375ec18ecfa7a6eab27aaa862cdd3db1d6d23510c1b493d2b656e7b5d3369215245d24b2858f135ba4d3e5214ebb14e29d574f1568bd0c2865dd534946989214a4abea707b48adc2a6937705b58aa9818a52ee91a4c5e7a0b1314ee5bddc9ea87175ed6ea30f12266aba5a67a22d4353c4ee9f692c65966f5d9489488d67a44316e645dec2ef8b48aaa524a98eaac2a7662d491c398e08dc6e6cb51537b9baeea33f)))
(br 132
(k 8 15 0x2f431e6a9bd449d93b6a84884be1d37b4d6d7ac50b717b718a97617b8756c2357626a236f757adb14314a1add7b15358c74dc3a97b5b0bb6a8bb5eb14156b73157b153ccbca2a6a55e9e4d4c5b28ad2f62a26ebb2f48e97aaba888d62c9db16522acbb0ad259459b98f5b1514a4e2524c5adeec2ba8655e9e28a9728abdddeb66b0d6316ca948bb5154f4dea2315494d42b17a538a163deeb65f17a56d5a69ac89714462af45ea2aab9788d253770ad3bd5d372d287e2cabaaa4f875129a1d155b3b17a22a9756aac2baec149a1ab46d38852a75522b51a21439a343590f2d82368a3a9ac4f96ce69762d6f06b1012e9f58d6c0b68d4fced8a16f4d2ca55ac45baf62a26aab0e656cec12681558ad45d0c27e7613f3b13f574993b53cdc5ecc79a813f69628abd553943d1a5b2a7075b94b34f7)
(k 6 10 0x54456adcc53122b4bba48ad9ce0cb1a1e1e56e0f2c55d8afd267628245e1f51079a4b14284aa21e973cadeb73d29a2f54d40c5eae6a32f0a15897b29a67971272afa82b89d4cf58d6e06e5)))
(br 130
(br 161
(k 6 8 0x13b3dcb715ac5109306d30f2b69493731b5b729732fe426b765b4c9c728c7d6c0fb5bcbd261f5115a2dc526ff7b2125261e525ca5bad894c255621f8f17bb8d9487d251745)
(br 173
(k 7 12 0x17b450a298956442c26e67d2e33d508a7161a8a12bb5ec9c2f58722e4248420d0a5f43ee25236b09da067db0c3ea229d296082f87b16efe7972adc2ed51b695a43e7a2b43486397d626aaeed622f090cf35976ad1cb3dbf867ab42b8d26aaec5b94ae5a6aa453487e1e4220648c85826345e831d3291306d75529245d03b0c3ea220610fa8d8458b56fa7d176489aabd081a5e9ea497618f699dab612c5)
(k 8 15 0x5ae4ebb2d65d93b29a24499aacccbf7f17655899d154d54452e5c8e1ed3b3b8c52dca2c9efe544cf15199aac7b96b15323af64ebb4196f05aea3275dd4c2b351b5a9b332a33b2fdb4545335da762a37b093af6a6bb2433b199515152115190cec8eadaa68af29ac1bfcccd697a9ca2969629ee17a912ed1da89775347298a5b54d54dfe6749129848b7b14cf0b7b14cf8497efe2438718b0923b51a48a8cec908a8cf50a116b75e90f2137f5ad8a6b4bd4f4f0a9bd857629ee6047298d5564365938af3de8a54d1d2aca998a306f6bb072aa4b242956305774d5ae662c3552a6bd921b0db45ec93aeec2bd2e672d36a337)))
(k 6 10 0xa75d841aedaa2ed35628bb162cf0ad17fb495b56af66ac50358b6c54b8c517d54aed06d5909ef09)))
(k 8 14 0xb147662e521e1e4a9a89179693756cb286981c3c56c3caab7b2b75181ccc5dcb58229e878878a76181d6c3caf421f492ea226a303ad93f9db345450fa4a7640d5d9e95aa921e4ee7e2bb3b2b4b093b5a55b5b81b065305105818488914767e4744e91a91a8c16e62248d13e2458e4481876348a3448a0cef0516343e0a544e55e97b50c828b12457aad0a91d5634fe195720a7720aa2a6b7311a3a93782ab6aa1355e93781c16526b1ee82a8a9a945b089f20b0fa789aa6ea48b8a1e9ba457b053b8e519e94b34a1a92545874b85ea06aad766f054496eb635aad0a32c53e56b54608c166a344a6ba2078d2b75d4fd634885a69f872bb374f93f5a48198eb1d6d5b059d8ada76639eead05e9ab739ba257709)))))))
(br 153
(br 128
(br 173
(br 135
(br 164
(br 96
(k 6 9 0x137112f62553e234468b74ca562b5928a0a1a2a2a69889155359f46b3494929a69752aa557028d2eb2986cbc2f6d74997b49cc53b8acb7433f2736b368a0cdaa97b6edc42ab6f4d927cfd662ab1)
(k 8 13 0xb12d8d69e9042c4b6359dc1cd3a9b25220a77978a93d82760a2a277979ed4ac7162979279e8cba4f3d8a8a9c548a81eefe2a4eeb72ad8c65e2a79042ebeee4f62f5182b4454d362e31558a5e45c3ba2e0d67726ea29d21aa913a66f2e32e9f8bc560ac50c0ac62e4e60a28505949772522460a41562cf83d9563940e5c2c72ec51978ba5f432b2359115588194c9cf233eab13b5b94349d566b1274688d3582a4ee8d3d9272a54a12c8ba4c3792945d1a7b4ed625528609eb72af2e2feb15de4e79b19892ff271279d8939dc964e57b4985de2e939dd3e15ab111c16317bfa5c44a528d17f939e56e6b14a1539711c3b95244a342272e795b84e4eeb1444bf8d7172ba44ca64e7b16e9392724e7f07f40add5a68aad3acd))
(br 157
(k 7 10 0x5745e51e0d5bfcf6e264d5f115b8e7ea72729a3350513d6ad44a88894ee240eeb7669ab4dc798f115829416691519b054f53b89162a289d9ec9c4e8d582d46fe1aa4d84edb5513be3c6e94566915505451123553a3546aa76fb518282d5ab519edff7717)
(k 8 12 0x33494897ce52982b042873da693d1ae5ed5151af93db88c13346ea6d3dba9715668627ad52c6cd35c5c669aa4e493dd4f2356a225f4d07f3bc1466b55835325e8b8d54bcc4d346a8afb567a29a2767acd35c5cf624e3133d6aa5e35497b0497de69b0d17f828acb367a31c5360ac527aa6b34d71749dcc416522be7926e9db884ec5460d445d5594e8bed7d83451721a26ae64f21aa669ed3b3d156356a2374d524ebab34f22253d314cd0cda296d57e7ad14e9ae2e22a9eb548a91582b44265a24d977b6abe1a32593dd44bd0562882ad4575399e9e5ab5127a668afc5da23457620aa5345369d10515fa2c5f7629a20b5192cdc09ba7d364709f218373d9de0b27cfb06a711)))
(br 130
(br 136
(br 104
(k 7 13 0x49cf72be2ba4e7ba3c2d94a7710a26c66a4cf254adc3042d95211acd608f3975b8837b86277e516bf3f67cf79b9ec6084d8fb2f19b25aa7774b8bd97d5f15260ddc4567e548f251583975b9ee27a99495299b8acb05290b9b051b4593e64528851e56e5dd2716ec13dcb649d561e4bbb2ec14bdfc5d712566be454b53343e454f20b657d2f45608ab19a9aabf3f0998a95f669e4d717)
(br 158
(k 5 9 0x79275510a8d25394e9514e4f24e5624e4afada790574fa5ce93174e9175ad4512d5)
(br 77
(k 8 13 0x1379c9e4348a22dcd69d2ee5dc4dcef6b93b942d67e524a105ba7f2f3922eb53c9530de9b88f2745c5458961a5ca4a7eb74eb542a421ab71bb154896a1f9f8495a424d449114a4baa53ac50479383b92f77263372725cea3278684bddcafc9c5d87f0fe2b10c31385ba959b891d3f37a99272e655adc0f23b91c1a5d923e6f2e97979732a24dc1e53e772dee70d09f2b2afaa39b9bcfcd621a46d454521aa6cc5ee0f25fc5166a436a39b57e2e7b96c57c778b9bc54cbfb0f2e12c234be30cef9b1137f8ba5f76c1)
(br 68
(k 7 11 0x24e549245a85952d44455973ca7e0fab5a8949137939698ba93a906f2939f3de5d3ad50ba378370ba1bd3a1bcff893d85b4828d2a4b62a294c34d62b3855cc1edaa589fc4eadc168e50b6b25ed73a2a34e62746d10d428379ecab4e9fcb686d0b71a16eee24a6d434de8d348b124e09d228ba9f2aea27f21a4eadd22c1)
(br 59
(k 8 13 0xe506ec567e0592643e912a6a2c51279c8a11cb39151cdd24b254443348a51b4a154b342eec54f8fe1ac35b51bb96f361ec8d26ab1af8a9e7c54f3e7b27e6b9bb042dc4fd6e1f13a7b93f2dcb127cdca4b1a2de7e830a99f871234a94e9bd9a1221f3760fabe6f4dd8210691122c10de0dea966aa25b86f4fa758a39413e8d11ab7488b11fd86c1272182b1378cf927cea7eb2cd0861ecb7337bb9f84fa5cb767d82c52de5c3c88d4c87927d2208e9f348c10f460a344e9bd8a2346f24cb71499f8473ca7d9a0669e52245d274691c45ce5d3cdd8610ab70dd2653ec516e1e53ecd0dddfd8f8bcec528c12bdac1b4a1468608d471182509252206b46b04c54cb0cb61221a4a92653ac515222e1f9f8b70de509a450aa53acd09d348c51868d4c8a154b04f773)
(k 6 10 0x45c49ed26922e0b2cd5bd24a49495885f55849a346e9260bc9a9d292b12b2a4a456e0ea4a9695651ab7608b716f3b0b14e8cd509ec5ba4daa79))))))
(br 157
(k 8 12 0x26b7f2ad5f26a2bf699fc94608ab9f9510d6970c146aaefe17f398ee8d2a23348e6b06693cee239eebf211564966a4bc92d7ea6564b9b14d12beb985b2ada26259a2ff736ad445a5993b8bfb34bfa7cde169bf97fcf8dd56c190c9c2a24b23ae655963b78d3b1f732aed63148ab7e33557630526e68d6284fd258949d9a9d13a0b6914f897122ab6884b956d16159a10a2ddcc2dd36976ad46fe5cc334a8b06e626ac119b511aa4f4c5354d2b36a219b5160dccb62fa16ef2b74bdff7717)
(br 164
(k 8 14 0x16cee33655dd55acd27ea8897b55365d4a6dfd3f1225090a1dc44a150625d364bcace6c5fe9a2365f732de5d6e625510eec4aa3a72b227e5d8e345ee20d891577b25f5117da8e6ca8dceef2127e4db3e17fcd81bdfd266b2ac5d4b6cf897bf9435067f975b89adfc0efa7358c52dc59bfa74b5cfd8f1502758b752ec9bd78d50eec502eb14ef751aabb4198f1137f4b97f171657379722a33797ba9e428b9bb5866dd72e19b9bbfd44ba99bb5cfcb611a4da7c6f1562d6b9a3569c789eaa2286ad669a46a8ad66a875e4728626d77a899a2b58a2ac736897c66c976897d2dc5deeb516286f2ea18aa1a7d2f9b29aa886fc4dcd9a772a234686334d5b54de2dc18a774f868a156e4b0d55d4f20d55bdac66b0ea25bcd9351e46a99b511bca89635459a0cd469dd8a47b98c715acd0431e4d2d155dfcd717)
(br 185
(k 8 13 0x8ba4ed508d399313b9511bbafcc5454db045a9ca131909ac776090d21a2d4c13362f5139424ecda8a9b2144e248b95190927394486d6619dcf3790c1335561dc3d8b6890b614d90a2e891bb0586a924a16b66d446085dd3ec13bd36422a2c35ac27d9a6b8bd644d6a226aabbf97f1064d897a34a8a9b7f2de5e420f241a5e7704f558a6c94485535f37dfc1ecee053af9beffc72ff976394d2b32134eac83599a689138915186de559afc966e2a4544c1beeb460e249092192d641877956486e26a21067721b37ba81bd339910da8e24cc951c493eff5f0b1b467b2f93857cf6770b126cde13399624b77f2be69d5fba8c52d2cd0f2d1bf9ae2e93)
(k 7 11 0x1272530d1758ac5c21a4f4d826e2ec335b1c9b853642795684349aa8a7e551392ca748a9392ca1a1a427eb2ad53642794db549c952544469527bcb8a956b341b95f4bc3e2d9371bc5b129869af0a565250b3532621525da2c5c2a6afc9e7294c353627294c355ac1)))))
(br 110
(br 136
(k 8 13 0x29b49b994c29b731ab5f525393c85ab14184f2c14ca6c4e84e98335aea2a525392fb5d272a4c56eab10c15b8d13a92a524bd8cbadc35b5ebf3f2be30cf257d62314d7178ad64a4a5257549293154a4b4ab22ac8b8b755dfe93732985ad745262e94c349c893c5e93153b9750b15bc55a2cd0cd15f669ae2e4dc32f598bdb5352b29cd7e2b3d0bccd6a2157359c855decbccd62a1dc3ba53af2ac4d8991e5293b87768a5efa15694c36d219b492db3d1325e4cad25833527e13e999ac56e72f)
(br 139
(k 8 11 0x1294d430ee630cb527d33150bed266a5854505b8aa64b0a8abacd6b29513e5a8a48266c2c3acc54f22a48a9e42dcfcbb3d0c18a8a9079644b616ca4a6d2f150b9ef6ea4d722c12e915182ba8de4bd54292ac96e2b734fac44a4506e66f3d8acac4af304b6cd22a26b3b5489fcd4a2b54456e29aac6ea0c33453ab111a292b0a86c33c87730cd758c56b25a549322a909d4c8a4a75ab451a261941b4a925ad61acc567a5041dca4ab53dac943a0ac456ca59a6b)
(k 7 12 0x9ccbcafae65cd3997cd49c9a2b093934561d682db9babda65f2927260535ac856702a11aaaf302b989fa6b593ce541e6d22c535acdc4ea2dc9e93f97b544beb224f7fa49359cac6762841a59a97a0450a7650693351429d927a4ac5561499aac4a09732feb9d266a12e4df3e791adab3d1396a95727ebcdce6a246832f1561dc1752d9dd41a4e5d6e4bd8e13bb9cd4baae74993d653315)))
(br 155
(k 8 12 0x115484629170f2936a9ac4a49eb504ec5ca522eb121b296685367b0d0acdc55fbac8457e424f62e6b6aa8433521618c55ac4872e2435fcfb0cb5a6c9089e7b5a9154849099a16eb1629aa6b2b227ad421a7f2dc9e2c5825648b9e42092145da2a966aad262a29eb12a0a9b0d026e4b514f5aaacc84a8abe545ab1750dcca19324569a2142153f75336c48d72194d5c435322ac14d560a6ab9fdcd9a19a9eaac4f409b3557736893d066dc64a312a8dc55f9e93d12ecda6d4c1e4b54da7a5c4752ad9b0dcf93d314535853b9519eb34629152be3bc942d68dc4cf59b3f0b9609361172845baaca773668c4b367b0d3581338d26e1ab52a26685451227d367f61aadef11)
(k 8 11 0x2bf7393b353519b2945449ee2afab21325cd7d590b6cbd320f6af5cab335b9806d4cae6e33505f7376d9aca6af2115790862a66b255e5217d5cc845cb35ab172725dd490a55ad5d9a18ae51ca1330d0a8b1533355a886b3429b95572f8885dcc3356a2cd056a7a9527b552234566aac172855159a0619e5ab3d0b95150a15e5bc6b356bbb8b8569e44e8ba3593526b433ccf43cac69a8b74d67f2f08d50e2ecd1aa0d745cf2d59e879344c5979172bf3b66ad42767a4465e2ddab0a4d856f63088d856f3f66aae2b41)))))
(br 155
(br 93
(k 8 12 0x5091a9508d2e7274490d49d7b0bd98c8e08f5350a1437f735ed5323a35370512d4561e4b51182ac4127acb060a182526a3054687d55c93c456a454524f30558b4420a931326f5680d3053791d362a2b543c8284e2345ac8448c148e9b0b582b453ec515345e2256408e9b608495453212146921ac9e424921a8a66e6af282a8af20b7539c93facc44be85f628576ef17a8d260a1ae79079266e69313f224a8a054606fa893689828812b3053cc456ad5)
(br 85
(br 104
(k 8 14 0x13c4151a58917456823929a18492a36be22a2363b5d0b53fc5c8292f0da1941939b4455ae505755361b3d10515f9f90528759aec74a8c851a2b31d30e6c8a94da8ab2544371522d6b27fcf8cc9fc92adc9f8b1472f8fe282486be5b1ff3e1fc414cd3cadc9f7b20a2c70562e2e19b418a829a4990d9aa505dea39f8b95190c1482a9a10c79a0c54d34931293949b1abe58f36024eea7fb1d1ef62d493d646ad9a47515608b5454f35f0d591cfe6155211dc2a2acd5bd8f3e14a82b346680dd276382a3416b593c8584bea966c748a91509d4d952479fac70619aa4e14b71525259b2708eaa4633f20a4542a6eb472b3056696a791260de8e1fa749f11)
(br 102
(k 8 13 0x48549444a491d5ae5a2e623710afc854946888d256e4552922b4d1ca35a8d2de7f11bd96944488a343094d5244fc5d1b4323aa0c9c526ba6b9911bba7b1adc0d311a88aec5cacd44282694bd7d1a24c86a7f1122e41623495be6c456822e2a0c9c88adf4e3373f222b9afdeee65311d2a23fb18a54b6ee085c4a1ab72832724288d46e645d2d173110acd7ee6968c2a2e9fd7e221db594d15253543734b48b8549ae7f11093d26828e90d5262241d5cf413cde4b917094c348e8bda4509820d2c12398490959b98948dc3491e5b5f3f941564790b0ac715a0a53499394901ae8269a48474c26996a056ead)
(k 7 11 0x26d3d3948b8432a224ead0929bb9a76921377325a05db9a6c62ea218c5296ca88fef689889fdcac323a25b2925b1d9088d1498aa6c5cca645536dd11db4912a49432365aad58886a34ad01b97cb7468b8d455950dccbf85461b631294d9135d46cb4a8951cf9512a246963839f95115144d8e1b1182890d2410b0d49d120c32e8d27f2a29f4dc45eec1)))
(br 77
(br 189
(k 8 13 0x13b0d82b0c4360a90b54a98afce52986b04aea4249ca3c8490a5daaaf2428286325daa5446a890b54f62a32161d7d42434b104faf95d14d4fd8a609a35f3bc1458482d46bea3c8527730c1948b12eb05878d5534a08d50f2509bb414c895a6dd44e8a109daeaddaa2743ca9ab7628a6cfcaaa9aae9e5a3058a8994a41fda262c1643490c33552e434c55a86929a9c94da49e46291d60a65ba048a5d6ec50b9b88afc1b554623a2848ab76eac1d7c8ad2422b89afd4d6213eb57b96b0c52788acc549546e35313f2c5824e5aa5354568d7e0b11)
(br 181
(k 8 14 0x306c12427b8f7be9215bb14304629a44b588524be4b2222722218d5e476a92118b2d445863547721a60cb56e2bc60ea462a223b95e750239ad8244496e4d8a5f18a42a5ab7468434ee8883ca64274d6a9beb1458b522f8d6c137c14608d557857e0ac3968c31ee9f8887bb141ddeec30af4eb549230cd52f8c52222424757b5449daaa3105968c39089f88bdceab50f7628c53555e49d5f8883de1b971ef5f21b27117a495e2938388df4889574464fa92490d274a4c140ef0d45f079722e96d0c12cc14c95388c9cbe30cd10d2c53a89ec548aa14199d3e5c4ea866b8b851e5e2b4923a86cb56edd22a434869ad860feb522a90a145a8a491d178a87557cab93f27909e427c5f2250a57c895acfc238d6af0a4c162a8ba75aa0c32e86f44c1403bb0cb7afc360a4152720a6ad7e426b3dd82a1)
(br 205
(br 98
(k 8 13 0x4fd593dc45526a4a2305121476ae4165a45c8f8890524282911ac9cc476b24460ba712d4692d4452f915b8476b22224782e9daa1831115396e44f7588f4bbaa650eba25b25446be484f7abc344b562908494f37122296d7e0aa508e51836cb4a9b05624b4a0d7543544f20692ed242a31745693a715f5bc360a0ff05105948a8c4482cb5329f5a8304b0cb53311079a49531839921e54d6f494cc54889615754330797a4c5dba50457972d5292888a9cb722b116282a5a41622111a4e9cb5c1b0d2f75)
(br 104
(k 6 11 0x16f1d1aa03a926d5afd5d6b2101dd5b7522a88a74a4a23834b95f6eac42427baba22f709f11a2e2a0d755f564ee93b987754ca8dfc8ad0e921ba86d7e2305)
(k 8 12 0xf24cdd55915fa99518891dac95f111bace562544526727921a284939ca760a20b2d445cac30b52b2869e63a5d5615762e12ea106f4bae4285734460a15e7528642b5af82d60b2521aba89d272b582c5c3c9575ac86a227ea3142272af977a89ad2e79172484f24867e21b21a8a145648bd2445517a491f4e52488a56725650544a756ed52e6566eea9838a1b812b375c190522e5091a82adf120998eadc3de52589aa82a7c17d6e414ee9315d86a2e56692c3a18ac9ef112b243642d522e2e353968566a6436ef71888606237124359b9c16a21bc7b24c484e22435dd4854c7e9725a3d9270592ac410cee24277ab8b520b0d96896c8410d0f9acef0550b0c8290d10aaa0dd5891cf225a8696c730a1829df0607910c14abaab210ee1ec8e24c7f3f35adebec1)))
(br 98
(k 7 11 0x183171aecb454d2f572a244490a235913e96d76ee4b49693193aa311a98ace9cb4e0eaf8510523497a48c12d62225eaed1151b8959546ea35486cb486d268615188a5ab725a97bb90520ab4905acc46a623b5923a0d2a3ba9efa704fb06d383abe5cc1a2e7b92e30e1e1ec0236098d1a485055a91c60adcf74f90529b254848ea2e90d668f73)
(k 8 13 0x2c50f4e86929229317ba9e48ba1a9d23a58cb686a88b550dcac3042a5ca14e89fc548a889b8a749fcb91d15d82c5ca4aae416bb15a185a93f5307f0fe475a96e7904ba9a74af938b520b25086ad64b1103aae4f2195a9d5d6b21a8b542935d5660a16e91469272ae45693436e858e0d2e13f752a27b24cfe222b525dae2b2d541449dcc82a2e8ad2493c46e2d12ee18c7b3061f4f858a542c6a7051155895982adf125650523aaca0a6b16267dae17d6e930a18b8f7a4b0c0b74fdd4d1aaaae20a8ec5eb383a182b28d54e0b2512d82c844a9ee4360a96c46a217786d451d15dbbaaf2916249921319211bab14c91182d4e4ec1)))))
(br 181
(br 53
(k 8 12 0x32290b043b8ab9cd5ac524288a9a57cae444e2cd18a52446e14a4a24a48dead66856cb4c108d3b8a4b0a8913aad96b356e44521091b98454d34956b145692d22b4944b34c6b958622f11062abd5a58d13496ac14c1911ac858b351749e7a10dafa4ec108bac44eadebe4364ecd16e162cd10dabadc6696e41c290d0d21e8b786e9527b9b14ee5244f8b766c7407b4966c5d5add04eaddaa1396ad7d9a22230e0a18705c2b04828939a53e49d62cd3b8909213e9058688a9f482c375206f86c1482c870ac11174851a2348ba1b73a19055497393b35124142756ed507f378bb89d37c35216191749d3e22f4349d62cd20a4fb055aa1)
(k 7 13 0x28490d7d270ecf49ea0a8914d0b728850ac47f5f1067a2852d0b190a3457962a949cb74494520b2703d20b71c4aa45091ab128ab73bb341521c8d2b8c14eec5292888a527d6ad127a44844a856e044c1712a51455c4ee469bab706ec353a69d5f2766813b71515ba2656a7762a8c968c5908d130c30d1268c1622f7))
(k 8 14 0x11d4846094dcb8a968c14a9a9a4a54dc2846952cd44a845d65244866c161e1ba31532a6dd41bb63d3a9a3458b058a831468d1ebb0590d240c182d4ec61b424562c128a5b94acdaf85260a20b49b8d8c526c777054dc60b53cb81f6c6d519727e6b828b17bb051233454d9ab506199a79a9b76c2334a4a8a516bf0515f66a0b9f3dda3110b0d14b093fa8c46e22bb1d20b15a0882dc4292c58ad04ba857a935d82d374e21aa4d8c0cd42c364a4164351a3813aa52660a7720a1725390b54514c2d454a908152771f9aa5098982e6e7ecd0ee54a426e93f1e42b8eeaf28a3cc460ad119a354cd6060a546422dcc511158b12cd19aa19f9ac3759a4460a90e7ebf73)))))
(br 185
(br 85
(br 110
(k 8 14 0x11d44460a637b27a3350d40a3a2831721a97c451d5b84be1b4d163614ddb42235d4e9832722a1ae2f430e6304c64751709f8ba868645c8ba4ca7aa955688454afd753aa8c467a304274c19ac546693b27d3a093d5d0c50f2f9f60c5c27b174e905575831134d6488922208c14546089f468c15bc44a614da0b34c120a0c756a8686b0c5410258d752a9a8cd5460a28f6d4d4234d166c9e2b11248828b1aea4314d5d4a656a759a4d5831714141450cd6ea23535b0860a84aca82cda1c545b83996e93a7ecd218c716e234b729b353a4d51560c44d34925a4e92d25a88a758630c2d48696a544ec1488a2b2f6391d06b4f9173788bac4468c736c14be9b608912742e91124e0ac168a649686893a415839f1a220a3120b0d9f9054e9ae2e1a33f10cc14b63aa9)
(br 104
(k 8 11 0x135468792263a93093c56760ea4f73266589bfc749e82ea9733150fe25c188318dd3a5f35c5d26294a2b34b519a9ac5466a5f3f093c559a3353d5a9e466915a49754567a9d88d048a863d442359a430fe2f9e62e49c2f8c12ab51bfc5c8aa4a2d260c964e2a28d1533d8b925539a6762641fcd25a86954a345a8418625f54cfc5a88d669e44683356e93a364ac188818f47bde6475cff170c1cc96e2c46b62e2e5f1823c846a44a5cca9c122794691d05b1acf28d5b82d291469e4c7278549235111ac12fdfd2705)
(br 102
(k 8 14 0x888978ed048e8b988cb42a31196852a8486aba7915d5462f5916a7296b29712a921a72ae4476ee1ae2e524a1aef0d1591ad3b17c591545e762f096a961a6257245ed245d11a4906833d141589172de0a16f6922e5d42764f15a484090c42a76d3412928b95993c14d2143a4c548eaea8528422f5950917a4c1431e864756f2d3cab455472c44b1a7f1513d8b8869ca9111a50d3a8111aa1b489faeb1709d93c56926917527f15b088ba4ca1aa89dc5eb22bb614f4454e25bc36d214a536aabac5c93c56927911a4fe224fe76b9a08378bf172228b91123a88ded3bbf893c954334da45ba4e92a87591513891722aa746888a7488926915bd260a16a5061a4345cc74c743282a891d526868d21a60972b70d23c969a18a4e5ca4a9cd7468434be21a79b4a92812e56f9b4ee5a53)
(k 8 15 0x9689b888a3cb425b476bc8e49d41cbc44fec308d0ba3cc75264d511169aa9559ac7446a230d135569474d56b2123a23a9731d5ab1968aa89d22a444e90a4689d063a8a14cb8be8db49a44890a1625f469e4a688bd0d25ac8a6da413e7f50d64f2ad0a8cc555cb8b5234be10d46c4417d1a5b21437a4ca192522f43a683fa1411e1a9da89a6d211b6d023a14d7512875d11b554c83fa74604fe855488b81cb31349fc8ea4c2f9714713f275091c1a4fe49b0651d273597eb29b21a445ee67d438b89ddfe4e1cca8a86cfc5c1363989c548defe23c9cde2d67b8f7337170be5c1b4a894d98e5c98dae2229aa8ab2695091cfe28511063488e6850d63c8e68d5b87f1a48ea5e24e85909ca7353a260ac1))))
(br 93
(k 8 11 0x29d0f098a1b510c649a775593c1435e1e82ac418ea318e53cbe1e243550de1e4a75107b3ca9c37b1e0a11c5c89982dfc5a92718cb529a9d3ec523a24f3ba09514ec9d91c348b52768d2da9e0a16a4e893ced1aa7878554f263c1562d12b29784ec54afc467a23a54642850799392163a4eaa304c52a22264a8d22a5fd264fc26d029d1e622c713d4850d243894c89ed755121a8927aaa921436a279b484ee4b5d27721acc9e0a5149ad449a8266fe6b9bd8e931356b8a727d3593cee1ed5)
(br 157
(br 45
(k 8 13 0x2b2afb053f43c4b4dd60c1ccbe304ef059fc4418b89a68c1169564f3255260b211aa4fdba96b6e17f4d5bac11bb3f4b62a908c14b52f17fa4ede1ed73068298324b059f85fdba29a29b160b15a486a94ac5304cd18a92cb6434718a20b156a86ab7521135c7aff055789ad8511486a3270b56a8b56284f9dd5e504dd16e6894962c167e052e3cff051a514e0ac50c2cf6820ee7f82b344159a07f6ba24995ab56a219b0f41482d440b1c0b76c2564ac93f05aacd58317)
(br 61
(k 8 12 0x115484448f220b3f88892c1642b71aa90c9c6ea0a2f921668dd4146ea42cd1053b90558b064e0b193b749aa63051596e8939de0ac5077105506ab7f93b362e6f19a4f4939155462e96b35421274b622cd08bd059aa50fe27b556a27427ad40793f9343c9a53645c1f3bb141e5158b93f929470ff17a4b3422f514fd1a2dc4949f4745cf2d18291c938bfc9e7a13aa8cf62e58c4456e9391749c27a4793ac4b7b1d259a5655501138982dfeaa2ab27cfc5c6052f6e827f5b1166d2582214b751c26a8ad242fd1e224d43bd543567b51bfc5da30f)
(br 77
(k 8 14 0x13b0f01f8f42c4af82e0c8e25ea09626f10557a7e4e27eb1082d448e9f8b83b91d0f25a87a3413a7787b7448496ac6fe2fa5d6ec51ae5b9512440aec567b274f96e790b90fe794fad48e2dd2e13f1525e58a7482d461ed10dd48492c151a52497979171bad720a03f053bc9c12fcfc9c870f4f81fa5ca4a2e2ba5662b4988b7437c149aa930f58b0413d6e45c938798baaab513e4864e1cc3f27c7f8b88ba756f052388a9518bd0427f5d988638a93d8bb752ed5)
(k 8 12 0x7307f5a91c6085f49863162d16aa5c0ff8f4fc3c314a74f8dd3345389751b156225c9ac3dab4725e5268263d9f1415aa0b7f4f84860a5a91c4f66b0f6ac9c13e6f3199f238971aaa32f96306fcfd443066a5550f0df05a898c379aa4153f27bfc5c8b88aaa3176689ac54b484bac59a51d8b219686f0b10d531a5e937f4bc35c5fe4e6ba7cde35c299a3474bc4424e9f6689f2dd2f176e82aac12b9216ac9c2451a0869f2aa45e92b16689f09aa453e58d2145d6e8d688a8a348b89db4a2a796a91c548348694ca753e0b192c9d8249ca4c5c5062e5564e9f669be0a060b764f6118296d544f46aafeccd553ab1882a7ad5a8c5c4552f62853455550aac9d636366849f5b1122b594bd834914e2a244cf52e22e8d1f866d8d5111a97b056e0d2a70468f24314997e3e4e774fb461e6b))))
(br 77
(br 181
(br 55
(k 7 11 0x16aa89432d11158c143b8234176a2955c92d4ca7d6a45c44488ac68e2be4e472225aa1a938b18b9de0ac506bc344845a67a90c5d43555a8a4c44286aa2861b2713a30622578a8b3e23b05431782b5429286d5d2704997962c103ec33b8a884ce665f0d6b8578af3bb144fb062edd)
(k 8 15 0xdd9687350adcaf16a2dc6198c5bd64f216ac12aa288d6dd4c8a10c161ad5727711d21a7bd7d4d629471b486d5d8201e49e998ab552d5091149ca4d1ca89dcaf10a3065ab712710ac76a86a9a4939111a485a397c445aac73d8a4dfd86214629832d5b9e42ddaa30c8ba42b760a860a10a88b443a9058895e1424f3db545454141622508abb1431b94eec30af8e8af1ec7f6a897dc6823165a9f5a91c3dd8316f4d62890b150d6092d508c1624d55652d504619111329f629aa4f11d2bc42d053ed15a84745c770b1314c18b8fc60a4e7bb0c908c53065a07542b54c150ade0a1dc589ae3f0ee1de1ac322e117acdb43bb44f23dc08a0f892c1b6927545a2774c8f7286d734a7c96897ab2994b63a0bf438baddba5b))
(br 205
(br 97
(k 8 13 0x5898b2d162dd152a4c14908dd28454cb4ea4b490b05322c5218b9510f745e86a4d755f828c118b2d26aa4b74a8a9305c08b13dd0f182dd15198a862769305cb9348b905a8a8221e314b731e0b519289ab7490d443dd6b41b080ef154c8b782cd517a18969156e95987a644d61e6ec5c2dc3bc5d8a22f0f6ec1692790b18795f5460a6a8afc15ca16a969e5baa51ba1829ac84ddab8c73dcdd1ee0ee7916e5bafc15262741e62add24245e0ac1509354765b55)
(k 8 12 0x3443749d0696eb0454b152eb108e0d2dd4bb5422e433b80d74760c141ad0560a846090a132411e4eeb523a7c3b86b0d6851827723862b061e10a9904bee3493b9e5ba13ec107920a6b23b55423546109a1aa5129dfc3a8851443c9d6fe6b1ba1d65a5f4badc12a9921e1ddbab16083ba7c0eb111dd2eb162897886a86aab508b9e622dd6a9bc4156e2d4ee2d458b740a38895f266ae8bb758a77378a4a9426a2e6396ec104ca2edd0f305a4b461e0f3051522793eb50798292d5ab1410d88d1e0a28f055890f142444a1214f3055bb045a88d11aa110da3a2f1182b548e7b0d71f8c72783bad53213c3060aac9052d532773c8c120a6e8c5488dd02f3cc1582b71426eb5cb613c275ba5ad5cc135cde16ec709d0ee795b92f63b1486949269710ee990ef053cb061e93))
(br 189
(k 8 13 0x10f0d1878c52dad10fe97b060b1109f60a84414de2f84ead48e0f22be0a6f0af379dc8291d8a05f37b74554df050d6589dc2661e8291d832709e1499797fd3c148e3061eb721e6e86a91d0f2d487b7622c714718b21828a3c141333560cbe1e24f1d37411d8262c1417f8291e4ed55795f58497c3c265494a949ac96197b745666293a5e35531af8c708e9fa3c16226322a829272dcdd08d97a2ac187817e2add3b897959a6932dd1619a8456b297b76930f18e4c549bfa5e93c162219997d043c93b050694e9493cb7426a42374d6264f22742746baa8572731e0ac150b0c278b893c631af59142475ba5aa64ee0c190a23bf1fc446fea397c2348504fbf9e60a23ac16eadc27e4565e1f29a7f6eb5cb613b05304305bad7378d725ec71629789d5b98ec522a0775bc161a554d731c07ceeb79ab061e93)
(br 97
(k 7 11 0xc7142a0a0a12f4727dba4345089f88b761e0a1aaad437c150f17e5c254c18b850b1c355436f282434a4b04e596d1ca391760c3f8e45d0f04fc5e0a87c445a8f24e90f1130560a872e470c12dc82bdcb60f2a14b52e45cf71bc5e1ab4110d2392e25d8a72cb4304b65248d4bb768e4349722260b1c3054288c5e1e5f1715365a505aa72897c340fe792dc5cb6a864f92f86d25bad7)
(k 8 12 0x4716e5f0892c5821e44ba058a2bc4b9aedd12723c15aa6f20a8b96e4151743cbe235052d45365a2c61e0b7468ac9787e0ac116a4b44f89f13e8f1182b142841e67b415a849f3e2b111a393e0ad5239ec17da20de4731d8a18a5b43c8ea5c2f8c16bb756e079828979d56a25a8ba342be8eb562896a1e13188a260b976091c222d15a9bad74f8af0793a95e88d0425cbe6bb7445cde0a4c5d27c1a5f971978b88993a7c8f056a98c20ac511782b046a85f2e09186adc60bdcbe2846a81f4f96edd6b8dd4146eb5cde93)))))
(br 61
(br 189
(k 8 16 0x8921acd093c7511b089791c97b1e1a22a2be3acd24e1aa4f24a60a24d1a3c86aab5111ac81449988b1c18a609dd33273789ac745c486d363ab751c3c933272db745464a3585313c5455944edd6e4458e112304dd3bd564e2be34582484888546836924349bfe6ca4cbf2eb70c119a6aa254f470a0a8f753c93557c9cb611a58dfcc1354d3afe1aa792b8bfb04a3c351215f86d146698215ec5334c1afd54ef27222526fe0a9528f4593bb1cde4bc9fcc4536fe938acb468f251124fd0d6695908d90a1a890c3aa96e7760a844bd8ea3897e9c97adc66d1e420cdbfe9cc718a66d1e2b4923c14a69470c182a5f4d868a88a6554eec19a94d06f23d1c2ab59609053bcd5420d19ad1e2225ec722ad126a868a6d662ac1222a692f82b36930f)
(k 8 12 0x4f48aa1acd0295127f2a59a434434eec5089af949a6b351b2d15f8a91d446ba9f92f868242a5546e2afb34c5969410afb08cd3150b1d2824b63ac3189448af68a94448f26092127b17509173455ed5aaad4c4aaa54517242a708342ade92544b71625bcc450d558243457e631116f496a8a90af44d54548c3a8890a0d6f490833490d5565e16e9db8b14234b7549322dcb198aaac13b9151515095eb51698ba929d9e93d444214913c8b631c44a15074968c14456925662e52496cbe1a2d31722a8bd267a22b4906966983171492a59a5260a5154997c34ee564991ac888b72f85d16ecd3ba0c45c8beecb8cbedaa896da2dd))
(k 8 12 0x1cb1145427cb16698319a5564286d7cb4921a4d351b2d29211d9a508c1292cd2b847304149bf9dc8e44b34de0ee39163172420ee5b20e1b2d182a15b8489dca4857c9d122343ca44eecd1559088911a7786b04bf8b6e56188b951a4a744e89d5089391d5ead0af4cb44060e9cfe6f2ddaf23afe896ac1461991ac90d077469cd32535170bea896e990b727d9a455873d1695253e2dcbe4454ed124e618990ff5111da8899b6b144cc9d3e09986c7466c5d6e772d854b342de2eac91545d51a4cf4475172fab4a88995b91153b45062c4456928b9743bc3449d17bf9ae265273ba7cdedd))))))
(br 161
(br 85
(k 8 13 0x19ac115a13b179eb745662a0a98ba2b05688b7c542ea60deca70f02973f174344e85298d1c9a4f315a091525cb7069b5b3f1782ab48aa0a43d0534b459a129668c197d8410534a756120ad135861882b355a68a74c1cfc5c33468a768206966ab4d182c55bb4926a2a53f8e92f86823b77b8b165b94e6121a28f974d95a51cd64712e44ac2454c5a5cc756ac45dc34d1e1a0c6b490a46c372e11b0d0bfd772e9710a46add361975fec69756c1582434468d74ff1653082c56924341862a5fc6186d24a4831d430db58b731d03693497f2fec713a4aadcf2ad4f59b2d)
(br 77
(br 205
(k 8 12 0x2b30f1358a94626b1558b748aa2e25c1bd4682c5daaaf025cd7c1b55467b857e3b593dc6aa868201aebf354feb315252ba97d2d6b31d45dbb570a0c5423563176e8a3c54214c36a90d27d8a2dc4b68c5c2837f1ab478a8d108925b54ddb0e2e9782860d650521a82cbc505358b8258dd61c5e0b7f87d242beb58691d43c5bb1c64562c36e90520aab8869e4855b9ee5b1bc3c9721cd62435869726a21b05afc3d8a2645851d4ca532f23a4d61eb12be21a9fa38c34b886d7d5d5bc15832d)
(k 7 11 0x1836e8beb0693170de25a6f588a13556e22e8d25ab11176e94982b54961058ad2423afeaf105a490d96adcc645c374c150d24bbcb4434608792fc5d4252482c365bd761a5c3494196850d24a3cb5870f06ed264e374af14d27ea3c162b494b84d65ec11591834d16f050c1aca0b478a86be6ac197d261f7b0c186882d262e2bc8e8c30ee5072eb786cb6bf6b))
(k 6 8 0x4349e91d45c8be3d5e22aad22ad1a4b74106a3c5437844b4483cdc5e93050cdd1d61a493f8e84a4de4a6c39b1b75bd7e1b2d)))
(br 203
(k 8 13 0x5262a88b548aa3a13d3cb5622354476d64749923b694a73757aaad44bc8aac5832d0beac48ba7d8225460ac5861a43a9498b9e56e25e1f5bc88adf7b0c1888bee7c8ab0e936b0b1618b1142b696c7f60e6cde0c6d5149b7aaac34b95922e398754bac44a963833dc8690d9688588daebedd05b618796081872f86b044bd864bef6cdb769266e5a262b1afc3c688792bf1143daabb1ba45d1519a2762e2c62add16366c3e92334528794f56a524b1a7f614f59a72d044bea25ec4dda55f9fb762227a97adce5086e2d522e59b299119eb365aab)
(br 197
(k 8 14 0x27ab51614f556cd10d4a85dc499eaad9a72cb413d96aad9b0f083968a51114fec296b355619aab08ad26df3b87adc6e8b5276aaa92dd4d8a4a769b4b8446c2dd12f4fe221366899b15a4d05562764ed37154961f7b1ca2ae1a14acd396c2294ab394dd9e85aaad0f6890f0df0d12dcda1e5d89fb355643d2d44d844ee1e25b3b282ab66852a2acd6ecf4222aba093b87b451a374688334fe5754935dbe1f3b09ccf4d166aad6e55c8aced4110d1bf364ba42589cb2d186435174f92d3056e09f2f2c4285862853b60ebcde1ab1525b1d4b829d247b9636115250cf556dd0f24bd822a71113a61d65bb0f4ddb48e84d9592c36988c75ba2231da093d484b0c7497906587365fd4755c465a12d4dddc0c73ba9cbe1f51)
(k 8 13 0xcd394af95f9e8b7292549bd5f3bb749090fa48dd2c4f78893d22296d7ed6027e4357aaad460c3c485832d2224c95226517a48b7518912744eadcaa887dd692c1589eeddcda6c4444f6bf0f6aaec5052d6688aa2ecd6e8b522a8bb7490cb46e8a0ded61669bf364b4376929ac55214b834531a9cf51519b21af84d96edd26a688b1b0e0c8b9a25b4d1a4ac2cd1316e8a90d6b76691545dab3d87cec4f9114b44b6bebda76530824b75625e773d669174745892966c44544916696253099889627ba6c8e835cee2f3d6e85a90f66cec494b53cc45a2ab)))))))
(br 134
(br 104
(br 85
(br 130
(k 8 12 0x5442d57ac12a22a3839b8c18897a4313781a229b1115a92143c47c7552cf17a1ad3505e956b727151bf9215451225c286eca459466da6a21129f2d450b3652bd1322ef25b495110e5303a1a9c6392121869334f2aa82a4867f1522dca99f9b41159a349e5062a4908b89e4690d28da8a836916560ca522264334b52187f25d8329568894a4546fe54531a7c0c245124855154863e0c11ac19be6e536515210cdd1b88926437682a95bdce3a93)
(br 102
(k 8 10 0x12917b63094c9d7ac11655e9d4122c12e70a4d450a0c9728814283246530311d9ca52bda1a9c5e935888550bd939fc938fe3994845d7b3944488943413c8a10c74d6831154a7412f3a873290618eaa44fcc1949a5ba0532906be346bd962237488856e0eca43949a4348f24a410f1b1154c766e1e43aaa424269b495218256da6536512e62d5b2f9373743feaf3f170a96383ca456e114650a9a88a94e9d4d64e48ba3aa9cfdfe8293)
(k 8 13 0x4ece48197b5109d9caa3370a9a8849a64a91539f4ed04276062344d53254a76826b0a7c0ca8a72bd87856d351d29b514466e13554a349aa74b513315a09e440e523049d05cd562a1529f93a8313a9fb4ca46396e2e8abd56b7396e95b4a61e2238b1ae4e9358adcc1825153a221556096d4d6c7652f65be65275b060da51550829cd6c181d0e832f11a8e83ca36060513cd857a17f5b5277314a8883aa34bfad49fa95275ba08c10935e9e41e4c1495260f27517ab50bddcab83aa34a5b2846ca54181829526a9636224314a278a39a452a862a4459e1d4d749a6e6f21)))
(br 93
(k 8 12 0x20d730f21828d11abd90cdc5045e9379fc849e20d510a3210d5418cf4bd21b9d04b9a221aed533c42af643373cad44d542131a89e57a272bd97c3c27c8f8b863b3c5462e24e4ebd41824ea74fa84a9af61e2a4bbd453514218d5e0be4dcc622470c1a38c1516220f28390817e4a15f7fdd98cada4c5084c95d7b6ba8c9c8892609b23aa59ec7b99292b67931424daaa90af625124465211ecf5487f27ccdabc90a52596a2bd0f25a89f60953110bddc3044fa844e0f2af2a71123a6c11ef6242a8a7d110b6a7e22990fe57aa73e2a4b2c844c953112cb29c1a166f05)
(br 77
(br 130
(k 8 12 0x8be6c494dd9891725d0fa895f94d941dd6e24ab725894d7d270316e87872c4736444a1a23296e860d7d0f21f8b034d4449b06ca88e6e4b4f16a21f6913e729323950fb493416cea66dca8797eda0b7448933cda45299ea992854b3c2dcb6936edcc53c9e126b73b849a44e55cc5b9cb9b2d862add2e19ea12530387d6c24d8227d6a2a34d1cb1109657951878c14fe251223a9340d114c856a3ad52a2545111fc72a1f5b3c83dc76397527550b3d52484c111d5495a72b3c5df16ada7c7b96f0313e72c465337)
(k 8 13 0x56a85833ccdc5c89c82fce55aa129a49aaea991d278b5c19e66f8b1698a85b5a8931e427d424f9b94187d6c948b50f250dcc5ba5e8224d7316e976e8306e3414a61f2f05b25eb604ba86735b127555a99f0d5cfce452d1c3aa44c1a529f1293a8c14986967ab46a8793a83a926d5afa52b511a6aa5e6f2105968ecf27e2212721a0888cdc40e522524fa09119ba956a5352509fa194faf96b4c5579bca5baf7))
(br 173
(br 61
(k 8 12 0x82a8a417035518e27894c156e912621db0a3eb94409525babe2449fb98f73347b93c9ad556a2145ba44e51524a6ee9a8a9152b742e6c2dd2245d3f7382829d3e27c144994f2f3dca892216e934fdcdba5b1520be4c45e3dc6e0fa156e4d4279ef410c7278a57bd7d6a16f2916e4e66b2f3ddba45c8b9ee638ac45eaa72d7c4293f57e52244f254ade0a832c62d454c171a2a4b72d454b125556394c150a5d467c15ba214dd7bcdca09054be5245ca70c182a5e8d20a6aaa441582354f2b75095f3342ef5194c16070f)
(br 45
(k 8 13 0xdd26a711729f850a7cf2b720aa895289106cf0dd4156ef716a2229f8290587b14a09773960a22ea1d075e4152e39541af9753dd119b9414145448daf8a8c173ebd283038785ad0462842ad49f3711718b294f8a75eb3429f2e8b8451e73e19f372dc9f0511220b1153cbc16f0588bdf364b1514a50a32e8540cafc44396ee2a45a2527f2a42a64294add0aa1a08509e450bde6e081acb2942d545951190b960a14e9f129aac1465d6e9393953cbcf76edac8a9414164243c82de62e57e4e1e52117acd10520b214f95187e244de422bd9b39cf89ca9c82a5cd795f279796526e82c45ef530f21e51a1832f2ef213349789cdde422bd9ab5a080d59cddc85afc84af9395eb341e6ee5dd6a4f9b91713f2916eaa8c12be732f6e829d1734b044696e790f20fe629a58216e794a5237118290889266a294d560a93)
(k 7 12 0x1055ac82a4c97a42234a74f839dfc4997d6e2dcf719b979eea76e8f72be50c5097a88adf364b03cd554f6b01f9f85bdfc48a9cf29382a0c3a9264f85f2b56e27ccf857a7eda27cee53cbdba314666e2b18aaa9c5eb17364b0965bdac2e32fcb8b720688e5f4e181a8d56be15fb289f88e9c4a57a88e5f369382a5c5086aacaa140c970f)))
(k 8 13 0x4a45b989b6907730cda156e8186099b295e8b73dee7052fe22b29414cd5397f0c6a74b84a6caa114ebdcdabe3dee6dd1211dcb74286294acd04848f471dc48906c7a093d6a2957731ccf8289d414506db2f6e97720a8508588bde6e4145bc44669ba40d1182d7c416070f088cd419e4f1727f3aa148e244a8c3d8e1266ec7482a450f5bdcc0ebad528a39230328e285228590854a245ba4c4451377093488a94a4ea8512267b760a4a442c4421622a57bcdef67b)))))
(br 96
(br 102
(br 85
(k 8 12 0x111111489349d13b392a40be914993a27ce5a4824682933c97204321622f7127889229d32dcc4997a08e92c5ba44a69307d50e5224c5ed6ca6a734d843f83f93e9d238915b8489a4374b917c74319436acfe9f5385a60a9107f53a7e5e43c389113fa44286a73fa7cd61272910542c45ef4f097a768226b41a48f209d2931734a4e724d4ad8559bc9c42942474ba24d02287492d75b1260b969a1a4f37349fe52ad)
(k 8 14 0x37af4b9a7c4a53e2dd7b3713e13f375ea848e986474632c3294fb744e45eca68606f44b0cb79bc1448888b753e24494a7cf79b894a84afa52dd2aaa78913de6f05252224658289d21e936eadc4e61ed5bd9ec5e8e509caf73e9f08ba527f4fd054245c08162e6c5bcbd3f296e94128216f974fa5f29878932dd394a4e516e24e7294a445e4bcc44f29c94f94824cdec544a7e0a2dc141628de8122f736e8b71bc8ba4f7382a7c081a4ca56e6ac3c3744f8b740c3e522dc5b97393a7e0b2f20af73d9411bb111866ad7c1ec69879373758612150cdcb0b7493927408cbd26eb0f4fca44456e50af44f8bd9c8c28cbd46e7119389f2b5399084fa84891224d53f4f1264dd86ad94c14d75b))
(br 106
(k 8 14 0x524dd1525ccb41330f508476da996ecc423a936ea1f390bdb486ba6cbb968ad936dd05ee06b70f9c94d0951e65a992daca9544c8bb4dae6832f17326d264c58a53c9624c4b0938973134d6e1e112c518b9b079c0ada226635b4f84462e9b04c9bd5e449892b751222270af3782d84473e5bc5d4d5b4f91d37370de2631123827d371115e6e2db51023a142668e6fa8cc64f735dc1426d2620705628961735b1374998a9b4f89b2d5ae2645cc2a6e66598c157721)
(br 110
(br 123
(k 6 8 0x12923b730eead85ae53434dcdc476e6afadc82a4a06134cc481ce63a10a9b0c5a16a2546aea4d3e52ab)
(k 8 14 0xbca041863a992a21364fa4ef21ae9331533112b62be7ba781e62246932934dce453cf64e4a918a994d8a7a9c9310f3b911b99295ce9e7b14e4a448a4c2ab7117a9e9eab0d725242add2621e9f62a6cba16b4fa9c1af73a7a4cb98a75ce9e7b10f03e6b90f5ba4d3e9b3c85b887a4d37971220abb09369f94d0c4e722bc9351559ae6d0f09f13ea12df3687e5cee272a0d5c3bb2b49b0837a7c284b7cbaac526530f4dd6c6ba2a0f24ca6c1dd3e9d316237335cbca78afda565137514998a16e930b2aad274f258c356c9ca524989d129264b2ae6793ba4d6e9b8789b22217a559a4a898a9998da40ab468775ed452653c34a6c81a22ab4ece52200f9df16792524c92922299c5b144ca9e10b514eaac24e62127312826ee6269b4888a7462e22c54c9512a2932229d9c8445365b49caff81c29accba4fbb94d6d3f05))
(k 8 12 0x24214fb2a8245499e4978f7290794d89b81c74475412626304c49a793ba4d370f0b64969e26495496e64a66e1dc4cdcc4ca5434a9f250b69f8914c8aea9e6b2a38394cdf1626c137798881ba4c4b511a8abf0a89049b373744dcd7624289137291137324221e6b94c0c4c844dc536265294885b22e6f129b8cdcd311ada7c266821ec8193788a6ca083de344a6869b9ba7d6a0859b9dcb7054e5d0a7b0c39b9373d985484b75b088db69ead84c63a0eca3a4e425bb987f2debe1fc2fe6c0ef0aa1a7e6e9b82826e220932a49a10b1d5ca6c0ec549362265b9d043c888d45120549a6223bad94f53c14444fe044c44ff8d2188f29c4495794951194892d9fd0a6142f71d1031051d9a4b79b44a3c544ba4a51d2a4d27f4dcdd56e5))))
(br 92
(br 110
(k 7 12 0x9787bad957112fe3dd5fcb888911cbdd66e0cd62c46e604eb3d9a97dccf61d4b9b3c1d5178889a9ad1194a7c276ae5965288ae64549d15e9fca46ba7311cbcbcf7ad9dc7b911979110756aa8cb9af72f3d829e5288e0c94a5b2f3dd574f18a315aa474d5c1861ca45b97321e4f61a74a0a22c5979ee9b)
(k 8 12 0x1292532d4d8529414b50a7f55b0c87864d772d8883689b98cb44456a2222d50abba79392d4974da8eea5042ee5b11978a8c3c43d772d1514dd6a1af6b05fc49172d6a2bb96c444444da866e2f5032ee1f399e94f29cbb15b177519e9365449b5cd43411762a23d97641a789c85335d6cbb9e875222bb1393a823e0d9ea125d37370a798b4727d362ee5dc9bde818e238333d1b515dcb642d517a2ee414f88922e226529f2f66e13e775086a97a27ccfa0a84678754a53eb517a94c3c4f88ba529f09f5baf44fa866e04b4fca61e6bad810349adca46a92907738a0d9ea112928335ad895081adeed9e14253c4467c85aab53d91123a7b90343c2165229e232d178a750c25c86b719e25a5b53cd4a74f10a2f6724755d25aa788cf556cd))
(br 136
(br 110
(k 7 13 0x25e794a433d3a3474f3cce4ad95b3b9390d2aba7a0c17a4dd9a79ad8bd0fecd53a7c8289ac5d9a09d3d893d6d3ecd13e5eda4f220b5109d3d8b9c5eb655b369213e55b345783dd3c9b3ca4c5598666a7672910c55e65a3156a26c1ded64ddd54630c31526b505b66abae5d85506b6a7ce49a893b68c528f6db986baae9f2d978a7986a8a745e9264ece60a99)
(br 102
(k 8 12 0xadda5493493d584f2ab07b5a89e9e4a48b794a1557371394a5562742cb4f94ea4821574f2e6a79e4a7ce4e212f5b26a1c4652ba1f4bbc5d3a79a898b731262a2851753ccd6b64bc4986942d444ecd5574fa4c146166e394729e429eb98f351829279bd246154fa8a7b39388e509fb59ac7289bd6d3e7b2523c84e9ca3f1ca7b34aacfea118647467aee20cdf371375a8b99dd4f82decf619ea10e21ad2e395433714230a37ce4e53286b0d63dce4e53bc16b6316395432d2c6968a50ecf40f747396e625ec7a783ad1c1d6c2e5037a4cd2d796862ec2932c2c8d6c1cb49c694735d8e4b4cf3dec373a08f70fc30f22a4841e24b289338c774643041dcd3a6f9b99556a9)
(k 8 14 0x96cc45293e08937a95769d0f65283494b63418890f6979bd76a91294f9251369f2a6d22933751caf9089b2fe2a64a13ac74fd77a4dcc112bbbb8895253737149186171893d16938883a4cd428a6d3b5ba8a4447493ad43d8ab045092693fa6d4aa103da8536214329429b9b89bc74a787f4d9a44dd367b55aa59e26444937948968ab1eca3514cad43d936137929fd5605f50a8926d573707b26e6e418226a27f55c14722ac419570512923421aad0a0d7294dcdf16a96184dcc35487b25a9b4cad58ae50d225f6d3c95b418894f8679e6721463cad45083147e9b256ea56c50a6e426a4a54767b37163419ae1a44acc4d74d93d19e518f2a509ec5d4a8d5dcb41e6da989319c97356d062249695f315dc1552d5)))
(br 144
(k 8 13 0x2b4579371d081a0cf626e3a2bd76a51539890649d378eb0c558ea2adae8e95b0389ae692ff1d49aac861dcad91d55a4c23a935590e7e4155e052e2e6f4729e4a5aeab96b3456cadd5ea24e46b26c3d9764b893aba06b59b84ba6c35f122951abb969032bd5b23a12aaf5ddcc3aab74f2629c81d55f378e893dcd375da6c4995e24cbb3a897abd8aad82b5456e825260a2b6af0adb59532d14f55889aa8948c522292949542a9fd3f516697310b3706b9bdac498975269e1d4932720fe4756b3e6e9b07982ae20f38d1ad5a526aa41427a8ae06ea7919eaf9cd6daaa1)
(k 8 11 0x26c4dc3c34ab41d51d4d93753cf6a509b4ba4e60c2b4de6b9bb0c0a7a166eab678429ec5aa6c10a81cdcfeab61b9497825a93b0cbc4d8476a331156a1a7c158e628ad9370f26e0ff4f55bdd9edd0d26196b40c8953cf6584af1899cd442c2a5418a0a6f579c867d8e1e7b29220b41205264dc04f50a755b05619aeb62944745956e69499944e6f2a492224b49a882d2816ea4c34b36c5cb6c211cc750d3d56cd))))))
(br 110
(br 146
(br 136
(br 173
(br 107
(k 6 7 0x4dc608f29b0b1608b14bed3350932c53d9f8b4ab2b10d6cd60d7c358cd097d3d82794981acee4a536c13356351)
(k 8 13 0x1491724bd6a0ab5cdcd6966cd468c9c9781e693512f212ec31eea3732b35fbb83fdcc5a65f35ab866e7ea9d7c5c8f3519b93729351293270baae6fa27eb91826b6a349b995749ed335b1a442ea5131494c166e17dab82e73373bbd74abda66a5dc53aaf692b205bcfddcf77320a1e4d64159320a9ee2c08f8b35e9e7e0f25ce7ea737a893713f9badc5de935117d15773538ccdcc419eeee5cc3bda6af350b9a6e7bbb82af3373d3c9ec613ba4dcc9dda49d956a4ad2cd0bb971a4d46e73d18a11e6a292590cdb366a795b95d0f61999aca448d273751bba4f05bfa7c14c9ba88524d6c16bc566eb5f091a48b15c8b16797a1729f2c583513b95f183515b90354c2b3773583070a1e5739fa9d466e5247b2beae95982d4e4f0f))
(br 157
(k 7 9 0x57d57135ab9572aefe9f2ba96959246bf47172ac82358e0a6ab93d8c524aceb51a1834958d1d2216916f49bfe9cbda6b47066d26ff274fdcc162c1a78ab27e60a6ed2183699a93525aa30b154d9a9edfebed7)
(br 85
(k 8 12 0x12d27f372b227ab93442cacd68d1d0616a1a6ca9d19a588b14db05221a4a8ae63b7320a35a61a3b514d59a54435e525ccd5622c44153b351626bd449f4f1ae8e8aed3cfe29f5d2e73f468a7d745d66f3f58851cb15c89d30693730cd94866a0b29aed3e6a1299fcdc416922c5737320a2525cb34b1c197197d3ea39b04e98347a48531699fca44de065ce7eb912225f4fb497119b47b9d26a38b1ae3342f8918289166a4cbaa4e9bac5825649399a4dcfe63a444de9e13469b9a7d3b7b)
(k 8 14 0x2e28eadd4723a6381d4fe4a66b4723d7ca989d1abc763a8e16e7928e4158e5456e9d27c3c43e921261728193d3a19a82a776f0f63a4e173350c787d268f730b76694d17351819692e6a73722a4ea5a14f97ad453e0ac19a95d13ad50f2488d55ca8d05047a79591e529d193f3592d5cac6be1729f8b99a905a4d3c2c5725647521f053cdcc5c959a990535e7f37a886b8794a6d28288eae52e274c11228e9ae79af91513b910f227c146ba8e27ac61f4f048a7458b04d22c458d64b8cbd7201457248b0e1e9d07b3aac443d8e933cdcc6aaea1e4b960d295892982cdef627eb927e96a054909d2c505a7829e9f60adc9789d3d85f61b1ee64166f7b26f270b13f9051234925ad72d88184ec16934f8784e962790632d93d33e1eb9b9843d722b294a84b922dc45c9719faa6819bd47169b))))
(br 130
(br 104
(k 7 10 0xb2d0c52ca49e9622c6622be53692860799aa7cad5885524c596d33f2be52cd1693aaca5943ada4a94984fb3412fa7b489faea4e52c110fa48b11593c952a7b99299b84dd3e79244a94d929049d9652c12929110635aa5560f29f24ca91262b3730b8a4d773cd253ecd156524a96795525e53e9c5c6b33749a46b751)
(k 8 12 0x151879dc28a6d9f8519ead03b9274940942171429429d15652a4d8e628a367d3c8792228e5954748d2418b6581aa6a2286a8c0cba8ada194fa8d267209b62aa4a48ab07b2ae93514fd3e0f3354fd5acd142a499e27c9aab59a9d94ac453d62126589e53654969a182c536792a6a22b47713bb98c7dd82b74f5b165a8dccd7699f969a989d05ea3cb2604d2b11811519ba3eb67703e5b98e206c318e55a453a4ec3ba6f0358a6c40e6e136c32ad3a4d50358ab481881aad3bbf94720661b1f774f9c826e3a53d655a4a7ab751137434f95b57c2b75fc0d956956cfc4eeb64ec6ef02a1a7cd652c1))
(k 8 13 0x2dd6224eb1b2881d64d1304306b257cd19eb542ea75182ab4d85c583031aa9baca514cdb8b46be52686b19c824e35a76795e93b60d641559dded65a484eef613739afdc44ed36a1a4e4e6bf65ba92d2b69d2e6c12b61837ba4d54304b7169033a9274ed7a79acac66252487a7eb125e879566dd8e0b1a4a6e8e69eb660e6f7b19aae95b9fd7c0cd4bd5763156adb5eca19ad1a4d0e53150bad4eca57cafb1e9e56481cc6e62be1af0358ce41a293ac8d740d625cdef311379f95f2926293aa21eeb94a50a4c49fcdd264c487ce6078b1624d5370a268a4c58c0e720f3590a8cfeea0a35f49a06b116267bde621633f1ca50e7f5794e6d360a781dccb997ab92a4549820d2c127f572e7037bcc49a935b2860bdc72ac57a55d5f0a7589ef4f81ce425e939f868e6c2a47149cfeae162715eca5571d)))
(br 152
(br 136
(br 77
(br 130
(k 7 10 0xb15c4bda5254d475894f5cd3762a7c18e935660657e2f0f19e6895917562d257148860cdc2f693609e45ee6eb9d1c9b8c1b9dfd3e2d2a48b1ccb446192258a74566068bb061f1517749ea6a48588c348a744ab04275861629f1ad83979b828d3a60dee9f39)
(k 8 13 0xa39af6d9687d1942e6ba758a9e487a744caca4b58a8ab0411734a76929c879608611d4cf454878c14fb153219e7b474d55182652ac113bbca9235d8256cafd3e735d08f3497213ba4a3d822e5499f93928e5b737491a23462e753cc545c8c10dab914a3a9e6f222e3ca06d32d58dd4628a14e8b96a8992459e1392481ec8ecf18eab34a7445492c10c18a84fb058a994a89119924ad32d2722531587a749f93b6a98a5249fa5427695248d69749d1f4d2818ab05625748789bb46725b65b7525a304cf0a7d761e9dbaa14574aeb0d3a9515f49ad4afb2e6189f3044b8c387ded5fa7893a2e9f22ecf13ec3b98b6dccb122ebdb0c3a98258addaf153cd64256e613b5b087cb5325c572c5cb96b09996dfc8aa735b09d8a9711ae87d665b73b68c735cbf91db9dac43cd7aecec35e2a1ab991ab539cd6ebf3d))
(k 8 16 0x58dac2a737bd89cd4c87c5eb67b08bc548b9727558aaccd88794d526ff7321e54d3f6bd7e7613f6bc543c93da9ce457549ba84fc5c54efb590a4c5ee2acdd49b9af3f8a8d54e8256ea2ea791de2b5904f9de2ab11174fc15839709bc5eea5767221f174e953345836dad91d35c35b4f346ea1ed3f2929f9a3758a9e453d5d87851d3e729d17521515256b24557322b4f58861cfe0ac1bdadc524aedac18317a3aaee6292183493dc3c829a339adc9c2453a53c5889fa4dcd8258427c914e9bb6097d27f2d0cac135dced62fe9743d5f21ea32da3069220b479fdce764143060a1ac2660ac1b984cc541a60ac1b8a7c3590560c3eb6c5))
(br 138
(br 88
(br 186
(k 8 12 0x5bcfd2e4e984344ea629e45eb045051d9f83cc754181ae426cb73c84eaad3b0da4e8b29b4f26b8b9432d66d06bd1ef613765a1947629e6076929e3042f64e5915650ed6244c1479a49d9e62e3144082ea04629b4f29b8189d93ec5097358b0e6cb6b71221dd821ae6d25a4ed2dafa04f29b9fd642f4aa097508a12ad7d361e56e5b45566f5f1425ed0e2e14768dec26e1e2ac9bbed0e073924e62893aac6083c9dc6956a6f7e2d655ab42ad5b2704e8f2d1569ae9b508b2927acd6c45d7bb8879b2879aca6e1e35c6bdb45ce2e53e8ec59d99750cd729e3455a970bdd053632e6bb5cdc1e6caac97b9dc3d6f49)
(k 8 12 0x2453694cfc0f4454d9e48e973a089db494f949c445cbd3c8afcfe525acb749c4b682b2d0e92ad276114d245d3b24aca2d6b717ab5deee2c123a1495babec1b8ce4568ad29267a6e725245acab26d5ac3139e9b3d3a5b55f23b439f92914381aa73960c14276b613a9927ed509fb0e657209f8ba752db48b8d6caba069d9ccf45b99b5ed6b4d8c11ab3d2929b24eafab53920761ad903207392e2cbd5e9e292c59e49391eab0f262a2f61157b6917afa4f6bb989e95b5b2929b2cab9887ab69281a7443e9281a4ec14fe8759))
(k 8 12 0x5842dd031d1391aeb69daf45653b5e84b62e27e7ebd09fa0d74d73d17a819ae2043aa7c99292d5276bdba8bd9ea8c133731375f5789c84e6b75fb8b5424533412be2bd3fa1c74d654cafdc42bf43b5c74f226c8eaa76b13f4319e57efe9388ba929ba1abc5ba873f08bd955a17a1a4b8a7d5a79b4943143b293b1a45bdc53e79a4881abc56d3e794cdd60ad117a475320fec35049cc74c25064e292409573ab0c5f73687a7c207320814d9dd53b8c746283b9376d3148a31502991432dc93d6cd69daf44c97a53ea695ac8afae62e693bf965a1a6c1de060abb9c9e2e4e6a79f16e3454f24f733da762049d022a7d427f0b645e1e934deec31425d0e06195acad6779f9ae0ac1))
(br 142
(k 8 15 0xa90d1b2cdc14f4781dcc2a232e7762c0c62c5ee62bc3056f3f40c2a33d5c982c512d8b8bd05bdd6e72d9f83a8bd416a37381ac4d76b18654d628791754ca9d5c54d17ac9ef2d9b896c5c25b176298c304819e5624f496ac572c31572dc60bde7e344c18ba4ee60f29eae4c1117b9a6e5b4acdc41cd6f5f54d1796ac6d618249854cfcd167d6424d830517260bdc7b860cfce5ba857ee6a19753deaf3f2be82aaf53498a18693a89907536902795bcfc33d71acd4cc8c5e5a28e1d6da5d505a8dcc3792625c974381ac7361eeb91eec128616ec127f759b866482da5837505b60b945bb46e6931059baa23dcd13aabc6090f499ee272729d499169a7c156303bda6c5653f13fa8b467a19ea9206264a792d26c1828abb3cb92e2b292681b05ee304395829b1821d5ca7f17d8198268aa562ab)
(k 6 10 0x2b751a4ca450ccfb2a8a24430ccf4ed142ac3c8cf4ea6e8739588baa4ea1e2c594b4dce86ab4ecaf96b57d27b989ba1e7c26e4e28b7f09bafa4f75ad89ba1eed8317))))
(br 155
(br 136
(br 77
(k 8 13 0x314cf3549ca5a4e46bd252d474d647572b11aa35499629496780fb79525267929233e72910b735d2667842a7d8a994a8afce41829f4c9721e495346721228b9e4b916d8ba7e931513e3696d11740de4f24c8a99b5732d58dd4186b53c89cc5d2a1710588f4bf8360d4c3155f60cfe3a0c5a9a7f9913e2dd538e8a9a161e8109d588316a69fe65329532654ccbcff3627f177196d641729cc56b625b9711d9fd7c969179cdb6d64b443e2a9690f4b44ece56f97027d87539686b13ac39cdb42e2c3a9d47173d0b187922544aca444c8bcb16b21273f94a7d8213f79505291750f4f266c3cded3e0f24eded23498a82c4f20513fa453ac309128b3c564bd9a53e48b067305)
(k 8 12 0x33d290a21a2b94e4eb9f1532a74113267d262a12658d4e3b7506164f39a982dcf315a4c1493905628c5a489d16246d7c27d9ac513d8a8d75889e9a7b8af69f09f34c758b3f13d9c8829871511766a7d8b4935dac4fc5461e19b539c9e60a20b39272818b94e6a715cf8336a668c149e93981818305c2ce49e9729cc56a79f3d95f1055053d8acfc2b375a68c6d667a20b4121e27d733d8ac5cd75b0b9d7d519f86bd7e2e35ca4b34a4e0c96d842752db693fafaa33d2095f2dc335ae8eaa25bcfc60aa25ee4e35d6f492987f234274b7b68507379fafc5c335ae8eaa233466c756f3f0864e98218593b35514f923493288aac427d83052da93a7e1d5050fe5bc55821d49f4eb35a2ab))
(br 138
(k 8 13 0xb7055a7cad58d94a18af5ad4309134858d543f87fbda7cf3754dc148289d05caaeeacd2bf3d15ea4c149e2c457c144882853f052c4b1924ab490aa4e99ab9cf8234d2ab14355ae44c94958827d1aab14955ae59b7513668af30560d0409b4e8abb1ac70657c2f56303526ea4767a474bd07b206ab2929bcf95f524d62ac5ba6f06b12be8ba92cd0c2d9686af84fd955fa989557d4381c1582079b8b54abc743ab340b94dc0cfe1579f4b8abb1851cad25eea9b3c8a18b94d9553ab168ce49ca9e0a1d24feab5689d13da212755b340d75b95e9215a7115e2e2ca96c5c1ae71b2cfc304d66b85bb053f494d893d24594e33f55ac7064fc3036d56d2450e7ec12865fd43a4b460b29)
(k 8 11 0x1392ca525369cca413f43c594366c55686abcf95f08d4dd0e722d7450a199b8b2c73f4168c5c314b59d450f160e3759fa4ee61566149b2aebf3f54eae4fc66b04af16266d5da22bcbd16549f0a316938b97b1629ba9b04578608f29327a66abeca26c4dad771abb467205edad5fc2965bdb944d99a1378b12d58daeb31725a0eac13b95a060d66d7651625a6b27bd5cac9ef2d4d8c124cbd1632d075c1979669ef5755cfe531d)))
(br 136
(br 173
(k 7 10 0xb8956cd4e4bab14a9939aedb42e6bb3509f26d632925c67eab43efb5113e6b8ccb5ebe40ca09aa5ce9335ab9915253927e578ec9c81acf2bd5cb54a98d74febe628afcfd6f59cbc5430c9a8b697669351734fdc4d743e2a18a60752ac8246eac54d692cd26a197b9a7ee24fdae5b55f2ea9d87c54d717)
(k 8 12 0x4b44ddac4b52f3b09fc76be4b45592d4bcab58d441627f358c74dd7ed7971560b1162994dcb6da0feb120c9fa8296aad0fa8e2c5df2ea8882b1cd725b8320a5f52da8e2d5612d4bb5cae99369d3a96c3e774f0c324d3e8e8a12c5ae474d7378b719ec71326318e25b6d8bb0e1e5b55f5449693a69066a7d3a8ad24618b1a458e4b5ae991ae282cd1ad4e19a489d448c5562b90cd2e2accb49db689fc76a38b558a8d245b5514fdc44fd51468b14db5c57d519fab31db584bec64be1fa712a9a951a4b5cac8bfd26ea96c5e7773))
(k 7 12 0x58e1455af48b858db60628703c283ca855f50d7b59081aaf162066b20743b5c744bea22ff495162e091a8c0cb10992a6a29327240ea2207754e42f67e0aa912a6075155e2c5ea06151cbc0d56566e612e8bc0c356b37358dae3a4d44d53eaf04f96b4eef291578830d6914ea64b59563556a0eaaf4fae42ff05b6a4e58cbfcec45ee35b9ad24b5858aad7a197add7ee22aeaf855df607438ece62ad1)))))
(br 107
(k 8 13 0xb113b3d508b909b4bac65a13b50cb7baac4ada773d87cc49c9213c9216085252f6b3588d5d85a9893cb443a942b11825a83aad20fe735f50c85373713d5a85e9e4156cd156bd3c8bd60c961e19aa916a668ab5b88aa3b21336f6156b992f83afcfc24d9ac127a4864a2de2a57d6a1525baad9a799b82c55253d534feb2312b6a245a96eb905cad5765fe76a99ecb4468b6a5c574b4c869f5f9d9575fc6f25cae9522c4939084bc869f5f4d893126689ac2a6a253d5396982bb87c943ca064f64224d1706590a5d6b35857d433d4841e542930754bac53645c4b552a8c3c28ea2688518c43464a9e9e552b55dcddab110b513eab8e83aa6ca12ac55cb5250fe468d616a9f4d89f55cde22e5)
(br 104
(br 146
(br 130
(br 173
(br 155
(k 6 9 0x163544a6a4298aa254d6354712ccaa45b4cdba8b9dc6a22eb5590d64909031222eee75fa88a6dcd6527f1154827ea371175aac86b20cdd967f7508d48d46524f)
(br 147
(k 6 9 0x1632e3511512caa8e26be127514eee6a915d54cbfb33214c4f243cb2aad82a8da460642b18bbe05994c6e22accfd4e1f59)
(k 8 14 0x244a88f3590b5baaa3291222c55a24433562ad35a5c4692256846a4526ab079a48b692faea36a30f2fe3b83355ab14b82a35f27b3d061064bd2293558932ac629495cea25443ccd4499577bbfa7c5d53f909356097316997d26a3552b25e83fe6d3ebb5383da44ad0589cefe2f8c14da5c3c94917c3766a0c3d94f131524f37f4f8bd2a2cdaa96c554b62aa5b3b9550b677af824d3f490791629fa4e6c5485b0dcf6830ba8b637cda5eff9f0f6bf824cf29103352679bfa7cb609146a4d564f2bea789f2b662234ad12e126792da7d9a6b5be9c52642595032ba66d24316b250c2879b5bb142b50f66ac69279ba894a935d0cddd462e0692cdb18cd18954931acdccb9a5216dcc9e6b2bd0a987c0c19b85b981ad222ee5f5d1225fd3ecdcdd26a22aca8a63990b99e6e24ba1e29cbb35d642ff432075135ca58377)))
(br 155
(k 8 13 0x16351262a890a58aa49095f162afd96a22a288dc5524fd1140e524f2420dab1355522a3652a303948a8a2353162a92a613e7749d6460965566424a58d1224fd34b8cf6a38306798c7b238ee2a462926b5b889124e064fc59510afdd662a8aa45560607960add2667d64236a2177c8cfeea88a0729cda6c5dcfe2ee7f2fe472df362a460ca6f6334b52a44699a819545488eadd2679279212caa6a4214347596a2a921e544a8e6ee290d64b2965ba85551b03a8ca706ab153a8aba152af90827a67dcd652e97b51b895949c546b2796095911a11b754295915d7b65175a9c446088d2a4ae930bda89475449354846d46b373cd9512bab2c8424f1258aa44fd1a88ca6f6bb)
(br 185
(k 8 13 0x5dddd4e0854d956915b849c745de3b8b93d442aea249d772130257c317034d57642596622349b0cf57926bb0c749aaea24c4a7a9b2123a40d1a475364755611ac723b275dd471257531034db51aa388d1aa6b0a5b8e263b51ccaa42db5da79655de9a4ec9d97b4f988306ff4f18a5d82def6c1bfd343cd56425dc2457a0934893eab66d945eefe62eef4da8da455824f5d3aae2b5334f21775d608b6da662060ded6e15f469e58e93d5457d1a17b9d93d1e4231d5f51c8199e49a6c625225a84fddc24f5d40eef1d51d4e4752751d26ab031b36a7bba8e18e4ebba8d642046946a7a5e8bb2ff895eca3d464216e5b26a2dcec0bba6a913cd454e58aad9a176a727655adc56976559062a27b87b1cbdaa24ecab66d1d5349)
(k 8 15 0x5dd4916e6343c87dec3058a16c27cb12d9dc2c49697bb8a8d268f9b1592a3274985deb2b2d44ba8a8b34c1538c15bca57a12e2d2cd18ba8c754f7781815121e168e2a22e279b4a9eeecda4aac476ee44463c0ebe07966ac4a4a9e1e152b12a254d8a58c3c5b96220751306be0f7513061f7b09734897a351da88c50b69360e6d361225299ab7253430c7b2a5e24c49adc49ab2a7d397108ea9d7b655244754f03bb94933c2349bd3a4e8f511260a9b2add434d67e485432533560831d22cd18f66a8424d1a58d695fd9b4917f16a8d1fd4e24d6ebda8e6c046e3cd7c763887da6ee30460a4e8f7b159a88ac965c4a356e2a565bb8a4a2247a38b70669e526c7278bd12e63ac43358e5ba4c468889a4388f67966a9cd7ab558a4d1c5a55651ebe79156aacfc568aeca6aa4a4bda6aaba3b06774f))))
(k 8 12 0xafcf449ecaa3939afc844f6730f39427423d7e8e514972dd4707731d3a7b2f6634d8a3b54bd1595add454893d76b29d0f2c15d88aaba358a12356218eab66a745b8b726aa755b045b8b7af93629cb8b1d762d359066b1d3a3d0a3deeb375559e69e0b1548469ad8a4d92ca989b2589d3d9dc31582b70aba48bd19b5fa9c9eb6172cd03f51d9a9093cf719a728bd3061e27cafb94bdabeb50b7cfc3cf75b115484ba2b2d53c887a756233cb57ba6c5e8c12d6e29e81d4f2b5908a158aec24357cd81bd1ef621ecd28e87a343c98b2a53f66c746693ab1c185bcfc669e42382cdc46e9d27aae6f11))
(br 130
(br 173
(br 135
(k 6 10 0xf62c56e27b41a18bd88c54525224a56a57d3b2fa7d24ebd8a84dd645f4fa157652ff3b568690fe9f15625ac57b153cdd4beaea2f6925f4bfcf41633bbfeee2f510bb67d7ac1)
(k 8 13 0x41aa42ee7f452e6a995f5d84fa46ab5105b5eb041533fa28bb2a43153e91a89ac2f5062f57616e735692715f20c9739adefe31aada1955129be9f44ed3ec0922bd17d3e858a645ba157a1a44ecfe9f1172f9171dac55a79ba8b12acaf8d6cbb1d3712e1dcd7172a62d7899eb149eade7e49cbb1349396f5507f4f84b9ae52ad60c5460a7e0b71702b9e4c55ee35761ec2b4e6b130551aa858d54be9f46798a3171a16299aaaf472965189b2cfc2dd573bc695f566aaadba8b72bf75177510796289da7d6ebd1753052e49cb7558a941ab6fe182ad276b9834ab49f3c85cf126b60dfce52b23157ba4d569b2116e45cbd6087909b3cad46297ac1b882c9371516a2d5537522f3f305765647d535cb11))
(br 155
(k 8 14 0x6299e4f9e41debe9303ba7cf3531755b4fa3045798375568b6a3ac504bbaab4f22b29f5ae6cbb9755545ed46fe51d77d595149cbf837a3aef75bdaac2db5388818b15a9dc6fe454c124e88879a99fef6bb1622437f2a711b689fa6a3a2234721f73182306ca456e35322228ea99f6da304795689fa6deca895e27cf22a23d0ee88dd4879b6da096bf879269dd5356e6d365dca8dfc566432722a60c45562236d5457303cc4582312c1b2915b8d4c2bd512db472cb53bf8af306239b121456a65d42f4c649b064e13ec12be237b5de7c2153f5b9522a56a474f20fb154851db5891154af14a11d3eb50cf0adb2d0c930933b8b2c0d6e7d8a856c0e42794d915484a889354936cf15e9fc457608aab4b53cdd467a233f545564f2220a1b6c4536f7)
(br 161
(k 7 9 0x57d49bf9655268f1509910697b695153c748e9ca87887a7d6a4b8b2c5c2592703bf85b25c2849756c545696d2588a9e4c70fa4a6c2b606bf88f2eaa8dfc62e2fa341881ad48a8939a582bd538b4c5692ab)
(k 8 15 0xb716e7b8b7096b1182a8ced2e8786b558b741dfc40cab15f90cecd6a70f75d55a28e9743cab5ea9b4914749d9b5d8c527663ed7511213c9824ec5ea3b6ba8e64a38c5a7aa2305322ac8ad3d5518abd1518bcf4f36917618d3627b51304f6474b64755622f5187aa449f565c57624eaf24351b5a0efe060c86ff5111da6e24a3aff690934d976558ab2dc544c7349fc9913e578f74de5c8e4ec72a6cb53bd64628d60d2930f31555890c9cc75da0ca68609dca3c9c45e4ebfd47324756b27ea6e255222b3b28ebbaeb51b49215ad11242a894762dd6b25fb693b1825aaac558a2b06e21772790e7cf712150922545215a4d217ac1214f210ab7315321746a9b5526b5396d122b697b510a8af4bbdb6d2554ee72c8413e2ea7956c5c67d1eda22e792f49ddb58b1522a2f67e72c469373))))
(k 7 11 0x9b2770f1392a9394ea841337f508a12769d87cf44d8695a83edf54321394285ca0934eb948a94aab0af9e67a7bad6e62d403ec5537754eac42de2a17b5f5a87b4ec5d6e2aed3c53aee2ff3b22a7b1ae2f5b4ecf61e2d40a14ed141fc9b4e89b2f4f315baac44da9a067a6cf76d50bde6f11)))
(br 130
(br 96
(k 7 11 0x31f7616c96ac4b735da42253e4b563530a62046d1ed1d3c89b92e894f9792776958c0c53a4e11e9f54eb219ab15485d8954f963530b7b4cfd13110932b53e6a812d5ab10ad58a4404956ac6637908daa8bb6ad64f20cd25d0215f590daacb351a9f15a12eb749ed2b14484db5553210de4d866e87774de0615a719a824d43d4a6c4d6229dd3d6e29e56d6c889774de069b15da7ced6329)
(k 8 13 0x12919b9b1129eaecbb94f638972e2b9b1c53f3659171a7ca417b71a8a243f3f18b44abca4893564b253d9a224bb418895aa746395a2ba3175da8d253ba7887a6c26e1e26c895d8bb41a9426d3a276a21769b2254f96b544884ba761ec38884d9762ecf6a509b56b0c564bb4d93156b5642a904f8379f4ef496690f25d522f43e9518eaa45490f2b4f221e5255a79cd9479dcb662033789a4d76b74f35215b3cea51a8ea6c1b69ea90a4d46b6293814ed5a1860a6912b5262d8f75b4ee9ecd9489727e912b4668a7a5d22569649689715acd2467e89122a912da38bd17a2f692814897503b378973b0ee9b569e642b1))
(k 5 10 0xb148407b1d4d85da542ed2a54d2f484dab909f9da5e5a1824f6a6bb87c444841ec9b9bc456ae5)))))))
(br 129
(br 116
(k 0 0 0x0)
(br 110
(br 140
(br 103
(br 161
(k 7 11 0x5741a442a58e43d4e9315121b2da38830d5cfd7e736b2722b54728e4bcd84cacec708f23d1ebe126d50e6d1117399267912c356a2969a229c6924cf26b87ceccd84e552798788e89da3ebe41d5cae0cc2e672cddad0f53a2ca0841d3d770418da91a0d9e7220d9b8e8911a29d09d3493fb8a3a5ae733d8b99b12215a2d506954ce04d16384995441672310fe68a752d05f53a2e8eab)
(br 167
(k 6 10 0x30f3914e2736b41a2c0e641ce6d6ab0c5d9858ecd4e1155ed4eb19c823f66a7a387b29c091dd96d1f472393927268b1c53871bd85b0b67b23d1d562b53915a9cb1c23d1ebf3b)
(br 173
(k 7 12 0x10f15a34531879fc0bc9d14d4f5aa091c3cf6ca799c95d51420b092d6d259d9b43e8b318bd1c24c82a6a11cb5045e0b9b2de9e4a91b889ead482c24a0a0b45066c46d2a2cd68e105afaae7729c11f0e41547af9acb585714149905b5a9f0e18d48c17365b9ccfc09fac64b9b28e59c48a8eb19ce1c9cb030f238ad122a2ce43bacec751ebf3b)
(k 8 12 0x2cb392cab893d9cdac694574f339bd82af56116ab20f873908bcd88b55cb6d747037e6c22f36a755820cd26f1ac336832ad2da381fa0c1f83fc39ac505225aaae72a715f105489ae7277b5cfc55915239570ef3f928354ef5f28a3458e1acee4715609677af898a648f09fac64a9123dc55a15b2da389925413a6d246be53ac44a82745bcd8adaf9dca758d94264b12389fac4b61231109d23ac5561abb591ebf479ccec23aab9e84767aab3f8a74d4b48b48f65a4241fc472d55c5e8e0a7a3ecca3cb451ca08831cf379753aae7f73))))
(br 138
(br 157
(br 88
(br 104
(k 6 8 0x4ccc44b8fa0aa50e625c9b4eb390971b8470939b9dca19269736ab453c56d96ea2e2b2d6e7256d4316506eb653dd66f0f)
(k 8 14 0x9160d9443d83490b1a9e8e2af0fa79472ae4c5a1bac3e6f3504de1e932447566dc453d67beaae0e369a184dcd63e95c22a3471b281acda87a5c50cd69123af4379573353e488c4da49bded57a38c12fa5caf67214f2de1d371475f30e496ea6d272bada44097a61cdb576b94f2a337191a7ce455e6e0d73ba4ca7a7937addd423811d3e5b3289be8cd74387eb459f0e314a39ae29e9736da4a3969650aad509146b04539834b823a5d322b94756ebebd9cdacc895f9c89c9872734748e354508f57ad86ba4413e4712297c3849a5daf8d30757a782448ea7047cd823e36be77b3cfc2f79137eb5e168e04b95f075710f4e70ea72d62fabd21ed59cd1e9e1228792f8715f61e7347048894d523a1f57ad84e493af9dc2d956a7b38930a34f923711236330608e7b538669e49d49c3c0af7bcad1e6e8f))
(k 8 12 0xc166cd49bae25bc4ba4d5a9cd0411a99608910973689749ab5a30509130f594153250428781488d798cd57201ca366acd0a396cab43e9e51e875914f4dcf248c15829f04b4894e1822ba4cac94e4710f5a52671b28a3926a88971ac99c0a4429f5949b051a262992b20e65b1ad8a49a442af43acb053ebd08791cb9408abb5d0f608a89e4b912e2b50f1265d9bb467a15150502750c226d0299518d10da51dd460ce60ad5))
(br 155
(br 173
(k 7 12 0x3fdb545568caa8b3f48ac4618bab0433582c39a8d16a8d162cb8dd4595475c8d75f589d45045454135b567a5c547504246e25c68ea08c468a1e459a5629903e9e4d64d49cd7d1627347b3835a4423d223b1326887958b54a38a2ce6be939eaf42655a2a2994f8c6a4ccf87d589260d6bdd592c3e92677135b1981a3a35224d49aab6ea57d632f747a185051ab11222353d58af448b067305)
(k 8 12 0x2e74105ed7f0739082ce7065cc14e6d5a5162d68367a1d1c668ad689655042c4a7479a39f4895f1a36519b35b493d3356b632be28ed5b3947b995f0ad58b446b9474ca0a79c1868d1ca18c2245727f28eb989ab36c6a72be506ce29c4f9227fb98b11263fc16c63755e6c2c7434886b8d59ce0c2c4d5416c65946b9aab2d5c5ea0a344b16ace7068b0689fc3068f3f92e8b58aaebe5d5572ea82d0c49a6ca1866d0cfe2b49125d26aba0e2c2c4f2688774c8932922735fa8e0d4728ed18286ad9ca0abf7521ea0abe51c6ad06ce9930258cf235eea65cc19cc14f617558b34259755051b050a782860c146f8105530562183350aa60ac59a8f0a39549d5884b82b45577b))
(br 161
(k 8 12 0x2baf73f7d9ca5d671676a99f03fe7ecf5f9c8b2af4ccacf7398d1c5e967828cdd9e1e0cdd9e73092629cb068e2735f55c4f97d4e52f472ce93053d9e736b35d6c29d226689957d056892d272162d11fd7c2b86b4ba65056a82b83353e6c53a4c565af8b2ca2d220ecb471515a68f9b9895f14f6071a4f6d3479cdad7a8b28e105bd80deb13c91f3747259269b131cb98e26b970bd9aacea7b1827b572fb5f35e5cc70a0d3f2eb3a9e722d28b4242b60a29d7a83282994b42c66d5954158a0b391822f57b47cd68eab)
(k 7 11 0x139c18fe8b15f3dded5b139bd83567a5957158ce6b74715fc18771ae51c8ed55ccc18afe0ece60d2e2c5af8b4d89329c2839b53d9c11b9b53dcd561af590fab3d1c59e8e35eb32d29e60ca716a2f4d52dab1c6d1ecf39b58acdc41f6d6abd1c5c6bf2528aba8baa7a991639eaf6af351a24d42f57182905a0e35224f56a1415cac53dabce6b73f))))
(br 98
(br 157
(k 8 10 0x28c3054f96b5430451d3e5ab100974747c24d212e0f3372bd1d1a5443587b26e574789bd452f4708e23e6e56d2f6358a44304a34f5aa025cc33d25b544b4b2dd66e2eb351332dd6ac4f22b6b1055e86371d97b07958a9cb6931aa0ee9351d624b47c3c5395721f4747816d4e4b82da3e8f8715729eea29d1f0fa793f27f8743cc391e9f957b8c94b4a8a137699fcd6b6544a8d1c55e1eb1dd411ec75b07b6095b28d32370a1d6c930a3a395c960dc333d89329c96aa37125a15ea3472da3e6e9f)
(br 77
(k 7 10 0x122c304891d2a06ba8a460a9f26e5884bb0c4b95b8b9d68e8e83b92cada4cbdb0e1e79137619374f84f6af178e893878a1ab617186972f601eb647a3a3cc19265455b6182d6b717183c58b11aeb6774f89ad6e8e42416755cd783b992f512e6a3e6e3b3f)
(br 173
(k 8 12 0x1051091e66e9fb0ca8ac412337a8905848b19fa7c336ba6095751461860e353f3f988849835d5166f4714da184fcf4608c1478f2b19885d72e372a224d828f162799bc3c514a2cd68e169b09e48f0f2b18ac9e4cda38790fe8fb38c124aa79828f1e5629109182899123050cdb0e5c6e0b63348e19a9d1e9f9b9eca285e8f293a1845d3f719f84fcfc4ff0e238b5cfd4eb3d1c45c7958c3e624fc5ce7f6327e1e4336d2a2cff2f479a82a3971b8f24b1229fa7c0c1c19b67e584372a28baca6c569ace045889ac953e27d261dd873f48d8c9eaba2f666e5c6e093a1da4aead2913cd1c24c6e3cc3e6e6b)
(k 7 10 0x8293f711054fd949aaa219a8fa6d1c1625acb68e2625965b47b38ab99fb3d1c4f53e22f3d8e8c34342c4ae0ad3ea7a389ec74af841a8f2347b3cfc4f96259ea265c8ea9c4f4af479692d29ca3a5c5463a54482da68f7398d0cd76b))))
(br 88
(br 163
(br 181
(k 6 10 0x14520a2c260c16a213f3fa2cc4a785b0914760aa2d7c538c18baaece0c6a2e3ad50609b5569ed948e91d4898305a1ce428cd0cf43138db39b6ca4746914636ae5aa5968b2d)
(br 157
(k 7 11 0xc13355130e5a6fa9ace44d434972d5b489aae34387cb460aa21461826db4df460cd6722f49a8b96ada4a795fa1c3e5bad33653849956a7b3cfc286a7cd487cb44c89c9e4ae915e84e66a7d07229f399aa458203491ebea4cd59a8f28ad1)
(k 8 11 0xc134453ae73f1395ce7e68da4a08cd47905689fcb188f4ff1a28650e7a8f45a441bd179c94527cb39055148f399b8c14b4d7b995f59cd724e861459cd8c478d123ec73728a28b4153827ce3698bdcc0c13366b574796568d0d579b2ca23b679ca6a25d9b24c102c11828f34682aba19693275120a0c1aed0557430b1d9e8a1e60b399bdec2753fa284cd7458d1f459b82474a2458336b0488a86cd017a4748b05335d08b47a7f459a95f2be4c84e9835f19cdc13291344829e66e57e7e752be11ebbcd505cd8d50a3055a4516be245454ca3c354daa2b466e14e6d2467e8b0d59e89da2c3e735b)))
(br 168
(k 8 13 0x97c18fe8b0af9ee737b2bf5b08bcd8559314e49cb052235573974b959173b59acac897b5a2c4759a48aad4e6bd0c2be9135e4a66cb99ae3044ba47169b091c594eab12298dae3a09582b0c1e52ebd24a30439af60b8d17aa30976a831b8b8ee0d5b92d5e733f122a789c939c3d3d4eab8912cab7ad72d2aeb7d0c82d3daf3b0790d8b34bdadd7e4a183051164172e79055d7cfe8fb18c12927923c24a915e9754959b714f85ee0b65099aeaea0d78b3060b410d61b83c9fd722e32503b9ad865ec15235f9c9752cb0506b61a6c2f6f73b2be4d9059deb53f6b86895b4cd64479753074568cee1f37)
(k 8 15 0xad66cfc9cb44669a36909cb46861a3639b9fc14e8b4794322e7e9104b4f27f0799ba7f8361817337c1ce5a21861227749cdc9f84e5a255d2f0fa79650cc9fc9120a4bafce66f832ae8bd0d1632f4328717175b88b2d7e7227e689b4910cd47875689fec73755e2c0e6a715d53957a7a2c19a9fb9853ce6ce6b9f8baa5d1759cbe8cd59d4e33466eae2eab0a79b52e12339b39ab8ba2e876b1454e99a4942459b690bacdd9b5db889acfc0eacd4f86d2652337b18a7a2f252caaccde1e4dcb5c4443d874b828ad1369712f5224b9bd7e735b02b77587b468a0f26d1711c4a343cf2bd969755acd108bd6c9356a3d9b3b)))
(k 8 14 0xf33b09ac5d3b88846a6b1148b344de0a26f5b09b22e6f8b8893f117889e5725ac26e913c91608e9135d6d32c315996959516a2a09515489cdb5590a2d0e726b68b5430e7e1d48d11a6b68aac222754ec35a459a1a28b13268d0c27cd65c93943da35b21e4fced7a59d73068d06c7370575074f23b6f020c6771a7ac78fcb8b92c69c85aece3ad1b3d0c3363a31339047acc76ce23ad1139688cc58d518edbc9c8b9122d18ed9e876b0b1cdd3f3b5586960c68820ece8b2e66b9fdac8e91a930931836b3583c9836b4582da6ed7109469d6765709166833622791d5820da0e496cf4f28f9d8c118293015e6e792dcec66dacd64f4cd19a072cd88972c13da7c688d64a848b4424622c18285aa6a832c2889d4d10854f86d3ab04416924fe6a4f63a9166aae8ea7)))))
(br 152
(br 98
(br 77
(k 7 12 0x43c7516a2752217182a46122b73d099bdcbd72c325e5792d4c93715b9bc144152299849090b4a460a6925e82a6582075265226b26e1acef2f3dd729f09f45c608c124aa9a8c3e0a132770c148a7ce50918ba0a4ca3c238c1266e245c258df3b22e1dd33711824cc161e729e62a13751d3e1758bd249987b06224fc7bd1d4309161897a1e2c55e8e077b3d465ea1dee3ab1)
(br 157
(k 7 11 0x27e1ec120b092b71117f02c7129f8a9578891c3124748d9f0e22a8891c135c4ac62b4387cf42c52209127cf64717a8284bb5a9f8a8c4a449f8896f0e20a97a44ad9478892f8aa7e6e16315444163158292e1f4f)
(k 8 12 0x11d53c4f89f37dcc7b9354162a20a4fc5623372e6088cf65aabdce8e4754f14e29e8f739794312faae1c23b3d9785454f1d9f9710414caa74f6a31da190d27ca19578bcf427cae2a3ab45efe47511538c6aeb65176ce65a3dccd76b16525448c16125cd4f082ac7362c586779284c83bc15825ca7c82972c328e728992e47f0e6c14f860c144fc5c3ca6522b18a90528e5261eb120b092d21829f0b8c161291c4882c24c31620dac6a460b9bcbcfe22223370778b89127d877327e4fee62fb479b84c8c149c161f6117d4161217ab904c9e522b18a91715948cfc313479fc26233d3590526b152d2abc4427c445099ed56ae1099ed5d45a3c5cf75b)))
(br 77
(k 8 14 0xd155987110245af052b6a1c5d8213548c148e9172e8a1d1c979789124c849fe0ad11260d27f24e5e197a3d0c1a5a3673592ac755887e2caca0b9b2b22649ac5e7a34f3782d6c4169e4166e0c1a7d1c930a3d3eb397097a7a6e7997ded871510523aab60bdc025f2f69a3a4a1b62f051178297508a32da66b1120a7b812da3a1e6c5596982dee8f1d024d25391353ba66ae1f5390938b9562ac934912251cca994793b1732dd5c8ea924ca440fa32cd53245cb8cee930f3cc55822a272c149cc442867587882d45531d0961bc3e9de7655c5ecee6d06f239173bc3d3a11c6f2de56e2e7b24c09dbdd1e8650e2eab3f95b4dc3ac5c65c7e51c3f9d93b258cb9fd4755d0d2f156883fcdd3f1518e83f975cd9e62a5d53c8888b9e53f8ad6c8792f8e860c768e12fac9324de0a798aded86b1)
(br 84
(k 6 9 0x3dc475eea50950f617d3c778e85461f052a31d68ac415ba393d2cad1a1c162e286ab1392b50f82d6d3b92853c3c4fe2e45cc7a1aaca1dee3acf)
(br 63
(k 8 12 0x27422a7926e5be8e9db988a9e42e5118aa769e55dec2f4b98a835eeb15888079b4dd563151758ac462f5b2e61628ea0b7b56e9e43cab1555595566e3b6b0b12b31511dbe91db4ded574f9782c58668868c55577b56e6f510bd8a843d7b159e843e2ab168867812f478a94ebd33ee76b358b919e3dda3573369314a3dd15689152b47b8bd8ab446635d275b1a21a3155e99e19f15cddad162f49eae40d25c9763a23b159790905da381a65f0956c560ad122e2a2918e84f6725cd1c2e4aa8f15a11e4e92247a3b3c4e7364e4692e68ed18aac55743)
(k 8 13 0x454acb3c2be2a5e905588f72e6a78e51ca53276589dcd24ecf315ac9174ecab0ab8e93b8aac692c119e1635b0d758924c18aae42c68e4dd3fd594729f2f22b3726eabbd91126e5669f159d82af752f582305631516a8ac46b622b0500935edfe9e3bd662ac11ee56467c7481264091359467529af62ab91829d90592843e72c121ecf0a620af62a53c72973abcfd0f8eac6a22941d4bd8a99b4eca6274f733ccab92765d51d5583ca72935e9eec1060c5e0a4b49cb063a04745af4518f745b3c43e72c18aac68671)))))
(br 146
(br 132
(k 7 12 0x3dcad92d9db3c9789bb56767bdec27c61c7782a46ca4753609182d6c24589add666e53c792948ea6e5e10560a7c29c8291f0e4b95b4f66e919db141571d53716354c31eeabb9ab626c55af74f97841522c50b8a7ce5bdcbc5e93a7b89162d646b9ef4d9bd44829675389b6284ba6f3b0a15ceb2bd8a9ef43)
(br 136
(k 8 13 0xf3372ac49cec48a1e22f0f13bae9173fb3487cb5626793d26e9f9578309fe1d0f58d6c668cda48a7ceeb29322e0cdb1a44adb5e6e7f1aa35d629b8ad7c19ab9ad8292b12e6eacd0adc5d735d9ecd49a830d738326cafd6e7a26d8b5ec29d56bdd3e5e53c57cab469378b14e4ddcc5c6ae57d5513d4fdc5235b9f848829af62a1af5f589e4488fe30d3a102ab25ebd8a81edaf5f58ae66f5109ed8e6e9daaa13ec107f4d93fad858c56769113b13d9f93f3bd6d2256d4f6096692036ced3ecd2d2579154ea441acb14da2a26a9fadb04d227e4549ba7ecd3b91710f3bcdc61cfe7b5b0c4d6d3e6051548cec66d7b3f89147706ada6d72c5)
(br 104
(k 8 13 0x395623f872b3d1b5f13db1866d8cb18ad0c4dc9ed0ec627b432cd643dd15af91d1ee67d8c6a96315a1ae47b82ad05a1d8e7aa91ca456f645c4d9eeb982c62a72a6eb73f11556ceebe414f70ad22e72d05626ac5687491eebd80eab9092a29729b8aac44ff163562b3d3debe282a28755cc54f7057e3aabc5ab73da1ce423ab19c84b56e7a2be1639b3dd3655d9c3795773105b39ee66493a0d6e7e18323aac20ac755e2c8edec60ca7558abbdd3e5e41457d6225e7f5e90f6ac566e29cf712c48a4c9b9414dd264145b105ccd07375b0de259269b091829418a848a721fd72a78eaae8751)
(k 7 11 0xb19ea2e60cafaa38b9f8a733e871d14f15645d43accf57a2b2a16a949159a7a7abd13d9ba9e7f26e5067f51097a79599ed0c8b8369d5aa9b58c542a63a1726b0b9173a1d251acd08da4ac62a1d4b11739fa6eab7b856ebf0f244bda7ea1c745e90f50c586e21e6929b0bd3ca35631509aaad5f4dd43abbde72c1))))
(br 155
(br 138
(br 154
(k 7 12 0x244ab8cdbdd2466ae4b9ac61fcc1097a38d7c1a6f362648f24cd50b9c091ec11aa3553679bd84cb0c3c9329f33e18a3fdcf7e3596922eb920a9ea65236303de7d755cad34727ed7ad8692645199ab90d59e9e420a992e70a545579e8969aab9a7e04488b4ac61e2c70529e9e937474fa3e7711)
(k 8 15 0x2cb9b058d95735f4244ee1e2ca2aebf8b3f94f1639ea9e9f6294760c11cd7a3ced371121219ab12e6221aa4e562b909e9d5aa2769cab562d14d84f70655ce49c8cdb495b2ad231119a444abc5911ad9fc5d68235e224446a9633901fecab14167288e6f061ab11ada6ebe5945a862cfecd2c5a3411361abb3ac50555ce44e60a416763368309a185c6b64153d9da7c4f6764889ed6ca4aaa9eced3f1162c5c5683fd0da21a2cba8f7314584955b68b8d5ea3834d8259879736e1d6af8332e30511aa858a5ca768aaf1635426ea230e830928221385a8c442ac99137396088291e12183392725968f5188e5c51d360d5a3a6e1208d6aa0a4ca6e727909724c29ea27f5589caac930ab3f8ab4bd1d36d1bd8a8a442e6a30f0adb1c24b8a22790bd172c588d54554ae545264db46772f))
(k 8 12 0x53b450d1973c94a5ee6a1633fa9c9ca6c1369fa883cd466b7ba3853d449c8c3a8a6c1c49ba8cee7a32f510cb472a25471632e52d46f69b14a26d611474faa9052a3559eced8b11109868559fc9db069b05a69f3b06d329fccd8b4d3e769b58d1c2be57d578b3f9373d28e51f062e49f43f162d29f43c5c93e2e61f3d1362c69f9e95928e9f479db16232d11a9c9a20bd4895b1233d4fb16124b44dce496939af9692cb2d9a84dcb4afce67ab125a2c216b3d96d1e7655563adb162317))
(br 134
(k 7 10 0x14f28c4c99ac1222157430d154686cf3de731d16b2d74f15628e6ba8cf74ddce7e3dc66b043368f09a1cb417e8e0bf4788812e5fa3c262a7b82234741b148adec5ee2a9b1415b5358a9eeaba7826556d1026737474d85068f1555c26872f)
(br 136
(k 7 11 0xd55cd6cc0861d3e48a3eb62a249eb45cb569f3b2762bab5173a3aab57adc5c59d731565cc58b5d378b058d7d1a157c2dcd8b6b9fc744d85896762dae8e62c4db167e18e6ba6c60585a3acec59dcb431d560c729ea2abb5826453ae6a3559d8276a22354eab2720abc194f39a894725a6b62dad3bb389b10928f2d25a7b62daee72f)
(k 8 13 0xb5ac43f9375905ed46d72f04bac4a745d3f50cc1a6ca7a86abc58539174b9577d17a50cfe7b85ea3422e867f58d7ed71d04cd0cb58559559d9c49ba785ed550fa1d462a0b3e0e733f0a8a44718a8911fd4f4316225a7ea181f8967524c2bf839c825a5e2ab14d8b18c759ea32f2ce546e73f116b188b0979f9177d9c848a9d5731ea34355e2c57e722e234972ab3f8b3d44a89533f17a1a4b92a29c99a8d55d0d4e544a8d5c4e51a6d0979795908bafce6867f58dae3ad10ab0a1a6682286ab8294318aa19ad7b6b2c73b97862cee2e53c4898e244c71a27f53d0c1b52e5cd364fc97d3ca089f8ff9753d0d578b1a2122bd4695117a0d2d155d0cfe7b97345c556862a21325748af6e66b62dae3b09)))))))
(br 134
(br 104
(br 155
(br 85
(k 8 12 0x20b1948411166d8cace0e339b2137b0b1a9e3212e8d4bca7c5cf4334097c6a4c8705b183f8ad2dd266915157d479095182a37065444ba4ca7093828a797d8c1a4de274864994f83cd85ba4c29ec72f1123f88cab49faaeb74994f83c59472129329c848b729eeecd0a72a8a724d830512e3f8b74994f2fbdca40f72917b6512741908bd093b48f650c6fb2ca424c6b51660d0f1b416684a6c7432aeb701fd4f63a1884d5d6f8b03ad1cfe3796e0992792f474ddee5f15)
(br 173
(k 8 14 0x28275314f722a43d8a484c5cf9ee0ea66c5487b14f7258a7314f719e6c2b8d70a2a5348c56a82dcee9135c236530f1986295c62adc6a9dc4ca3c97832ee429151094890729aa86acf672415ae93016e17b193ac862a4f1199093a4154e333df36253772321f4a95296e6905d1e433539ee8d242d5c180eaa78ccf45092f1520a349214151a15c46adc9e1aeb711abd19ca5268b0de1ae6fc192622487b144a51a3ca4d6e242ad15f60e43156aa6c909298280dd06c56a89329c29e1e855b93d253212530511a8a98ab7279ee7b)
(k 7 11 0xa10bb90b5194c14d688aa524f9094710a1272548ca60a284a3a465e215eea504cabf1590b5425897c5529498a73dc7b92c4be5293a192f29cf711950c54979511be0a2954224282a4d1b29c1a2c2dd267b86a86cf7b9862b545a8965b90c455aa6b96e933df061055ba4c569ee2b4f7cd9ae14282a4d6e1022d55a6bc55ab83c59152941ab154a6424a60a9309716a4b87590c55ab473def69b)))
(br 161
(k 8 13 0x4144b812f8d9ed1d0607f9ed1c975c8cf53c643dc9ea0b1998887b14f7928cd41652126a720a6aa5c949978cd7ca3c3cd75b14e4159e7b843d1267adcf71ef9b2587bc1519498cf3dc4659a7b9254a60b9b20a1dc4ba9e3293ad810653e3429f22adda6530527a0af3d25d3a28e836782ba0ccf106b753c66d68b0de314f75b897d1cc5112629eeb7258b72ae6f23a3dcb79490592d7d269b11d67817253c763251d57115b1aa391a0ca59a12e58e7e16153a46a3298290543c5a683152c60a7b1da68282ca65e2ff5765c538b936e4757fb1a9f2e4557521223b97c8919d1d8e8f6b14e6391d2537f2e41d63aa7cb93111aa0ca484a731da3eae7aab)
(k 7 13 0x26c26c678d67b2f99b4b9191ac54a32529ed4f5b306464c511545af49645429e426ad6cf6454484c1d66a28ca9d574f09e84956148ca60a8b24aafa6f162c6a7156c1e2c18b058e867a9c53a5c53aae336ba7812eab4e99f1923a7b8ab5b60b3115725b9833c67c95ef411cac4a4a2c65068f6994c14a385ed1e523567319adcfc5ac8adee823dc4db160a21ebdc54f70f651d3687b16e72f)))
(br 102
(br 85
(k 8 13 0x2749aa5acf2dcf722a07f54c45ef2f119539352c6b5c64f79f8a997d3c15b354749e87f31e2b2d84810b6b53ae4142a7a3cb411f63538a751e7a27c758acd6322dccf14e5b99429ec242cf431cfe60ab4a4841a854e1a4624349aeee0d285284c1a3a9cc265d57069508b1a15734723c6653430ad29f650ad2de53773483fa33754f9153dee64a41538d949fd153dc1fcca08fa3c4632a7b191915a8cc54b184e8ff6356ca6861824d612ad0c2d8e22306932c627f06a7949292f62b19cd848c451929c2dd5a16e938cca410956a06822dc37c66531505490b113fbdf1603fc45ee213418aa52650ea454aba232948c6426b15034984ff295088ca4cf760ab6f737)
(br 173
(k 8 12 0x2ea793044993e6b0a55489f8c9ee534706b2be930426d3152de6e324264a294932a4baad4a8c145d6ee2de82157cd96d3f1994d0c2af6319f552be3790666d4e1aa679ec8f478c905928609530509ac4436d868f1904fd8e335704fb2f9bb1823c668eb594cfc10562c464a28f110449bd7b1520ac5908752f43a97a28b112f68ea70b96a8a3a6b435ec54888ac891a8c460ac58c8619ac285220fea14f9598788513f43448a11ad5b971522e56a2b2b1cd5433d21e5dd7a445862af7143c888b9279eca388aaea4466b691836fe6b57b1a1e6b4fc665337)
(k 7 11 0x10520daf3f119488a130cfe0545237794c141872956a870737119678b73dccf66c96244b71830514e7ba8527431475ce5e51c509acf712982adc50894c1552a53566f7b15f1526bb99051ae5253c57e8e28b4735dce5a082b168f7397894cb415aa994c146781c4a141a9d7a1e453929bba0d6f1911914167d7e5231c848a18cd1ca3a83730a1b498f5f969ae876b)))
(br 106
(k 8 13 0x5ecd44bc810b73ca84ea9b3040f24de2e5e28cc5ad72f035dae5e51a365b0927e9a84c9841fc45936755ca044e5373aa85461855950426e61a8937a0a64428ad4d85cd0ed60bd1b9ac5c53643e6e9a9e6b6a19ec640c7add7e7256e821263f94f566335ba3887dee5e30465632990bd5c9fc2b64d9e5425eca3acaa0d6ca0abe1e68e9b5c9d66f2111914753c84d0cd72db592528e51c57a4cd721243051729bc3c5653f9a94743c06ea94193e7b27aac856a1f811b854507632b2a6d1d0f3c9ae6f19ad8ad12f2d0a99ba230526a9687911e9f10990ab66e51d1d9fc6536c503c95923c86b614f96dac20b398cd6e7e22c25b47b584f6ae77152b745c6686cf)
(k 8 12 0x28f731215453548cdc222a5a38a74be9e28f734bd4335dac9b84dee2c14f8beda494d7521a384a53ec1878a3a4448c4424cd261aa44a68626f29c1926c1359472525d6336331a2eab4ca68f3f3dd6c4fd6a13a918884b90f9bb0d522872947450d5b49c3cad828d6e8e0d3250a8e0c93c5894c3eb7373b95b5ba7d829b0c5af737618a53149b89b17b9b9fd5617b4dca56ac35c82ad52cf16a2ad52c33140853faad52152abb998b2f16a2d35110aa8ded5209b4b89b5ab0d8b378882869b5a9254bd4f55d04948ab97c1450d3624b5b16a4ba6d860a8a4b7b2d8b9e6d7b4793e9b55cdd82e5))))
(br 140
(br 106
(br 138
(br 107
(k 8 13 0x5cc57c1e5628291c68d9707372be59d5f82d0c2e58624c1e40db46be3469b839b89355c57eae51e0e7e65c4b24e862bea6e0c0ff5f53706d109368d0c58ade49cfd378b24a1d45954dc1a8f0500fed3833f926d19b882905688a39d4d5a8f053ccdcf77b050b36d2518a32cf479f850a93059cdac66ad69f8972422ca4c49a1449a6cf225c2058725cb78166e22d49d7e4a484669d4496cabd2da1129f0e29366eb66e79588b8a6a711022ce1ef56935bebf250fe5d66a0fe471087b24c573ccdc24d9a2b4cd1bad69f83ccde0b495084ba5b6b1633f10a0759b8b69f09697589e5720f35f0935089b3ccdc4e83fcdc2ac954205bc19fc3592c3c8fe38a4d2eb10fe24c969ec14589162849b9d4b14d860e6e754b8b3e1c92d7c1c69e9713dab8589f6eb3749c85a33b)
(br 104
(k 8 12 0x1360ff759da82a2ab4a2a830f09b5043c836a93834bced5b2513607badd7c5092f3b07925e769b9282aab49b9f42f4f3911d9733928e2d40da9325e54458a6a8b8d4d9dd5b0514d50c2d479af9634bced5a56cadd7e1e29b83183b8a6c56a1ea3d6c1641a562971e449ad55a1fc1ecff7587cee6e60cc1a6ca1dac1d4b1b683aac499ba937b89451e499c4d6c4dcfb4d2865b4c0a654d26e35dc43c93389add1e733d0b2d6d16284a7a6e979d95f0ad4bd3cc3892ab6bf6704ddec9ed6ebf379c98757d6703ae1d2f5b165adcde8e1ed411333705ece6b7471725d45bd5eb61899ed6cad856dd4ff579bcee1f21)
(k 8 12 0x5361f7128e6e4094709754479adcec9eaa215a551f4f33790a64908a69f61ec124a4943ca6c53c25d6c9b4bced5a26e496be1e6775b87ac41ad2e26b5b19a3c91f3b9b8668d7432b737419370f25acd6bd30e9bcec4c84b5e8a8d0d21b5a0c50ed69092150e6e17b6b2c3372d62fb5b9bc848e75a394f2866d27a58a640b1a1a5d3735af450ed6486b68328e57c636435b02da056e2c48f679d85b95f58d9d3da197b26ccad6c23cbd9e48f475066e759c9435055f28e2666f7b099a0abe08658ce4485325ecde8f5b09f25c8650d4f9a9754d48528c9a96226a58cdeea9f13e6b44125a5cf22b69b9dc9747cee1eb9)))
(br 130
(k 7 11 0x4dc52612ad1529ec7490b3ca2a824dc9fc95423456b0fa4ea6c33692484d16166f3b10a27f254ecf42736b2433ba493b3466f4758b5ca88499512d85ee3b514dd0ca8969adcfc27c61d2f5b84cee4a0acd6e136308dc6906274c14fd466e161adab45854da3cee42c5)
(k 8 13 0x15f87d1451d3f4deb73912d474f25ac9b4edae0a9276b70f077391393c99ab92d661676d79e88ece44dd2f452b6b399a0da97146879e65ab92f625b17b582d35f969e676d7a3ac44e56213b4513fadce67a087a2cf2a91773a93b51e1e43d069509ead5062767987a8572cf26e0b2aea6d5ca5ac1468a389ec3c4b4ea1ed1e6f3b0548a292d3b3d878c14fd6d2e27f2d13a22e54d14d61459eaa52b5b41b145ea6e2e73f8e8bd2d71d4b86d33427d6d5ccb4a196bb9c749aa7629f1d4b6d697a382b677210a3c851a41ae59e1472866b96daca39372c6fa544c12c44966f21c6d6c45eaa2b717a384b68ead474f2594be8b156d6d2e9b16711f0e51e6e2f4a3cb49095b9bab4f229eada6f47146589372d96b554d69f26e6349aac6b6ad4bced8b09)))
(br 104
(br 130
(br 155
(k 7 10 0x62d5b145ad8becec62c95236309d9fc938a98aad0546778d94824c969ecee2ad7046a4ca74589084992e87651515398a8d9daf450d3da393d3f8a8d1c23541ccacb6328212fab259419ec552611a88d1d4eab1323f8b1d1622425210cd3fa8b432ca94921126c687d3fe5445936778add55a126cd085a8a349b22a1fc31b184299b75a8825c55213ccedaeb1)
(br 157
(k 7 10 0x59c29eceb2adc5948d53888d6ca1a22a758d1c25eb69493f928b3ca6c60e2aba3a445b8a3aac6396f418a8b76286f25c287471dd24a39c4848b4cf4cdb1c9562ad04982eacaa7b3e1cb6129b3a4ebe16546a4c456ce0b7aca9e5bc392ea75e8a8c841e55a4c50b150a74694f49b3562d7)
(k 8 13 0x19e83b5969516b7310b10b115299a2a9ed62ac314d1b3d061565ad9c8ed3d4f6b0adba9892b547b5d6e6212658e2c6b8abb18abba8a70ee539ad910a755ad6d7672c614e4bdae8f5b9488eac76713d5399f73053aaf06546e79b162679362c4cf55e2c568a0b3d2269c730c566e24b1b496b5b92cfc2d509c889722c67aac5588b2af46a714741856a0f375b9888aa8aad0ab4999e910b2add565ac1fd6eabc8a0c51448e4428f91419aed608d6696a8319a60c74234b29155a9c12351bd8ab5ac244adbbdee8b492a266ec6aa969a3d6e5233c58a6c3ba2e58c5ac5d2619e830b7aa96f375b14e3fa7a2a2a7948a927eb567aae4b43)))
(k 8 13 0x13b03aaad4ecd0cf19a494754eaae7b1d0b1cee4a115a3a73894742ae869dd9435d472371210b470a7a1ce6ca1393a98b6b8e9ae7a1892b61d677659ed1e424951566af427ac54284f4ae2e4dabd9c8b5b34bd6b84de8a097399b64b3b139526764554992dc55a0c5b9d5d392caa38b7aef51928ab157859ed0c496aea2cfe3ab10aead59e43c629af25139a3c75621574f4fc474b116285a29459caf423a9d5e93f58b141eeb69d97a0a78ecfc9d55863a9c8eaf4cf3cad67a020d5616d616776358d166f471ae8783f058d6e8b479b862d5629f452d6d73f8ecf4ada6e51455a0e8e11aab3045592558a761e11abd1255151ab16bca59b11))
(br 102
(k 8 13 0x8eb049da7c24c2ba467ea196e0d6a1af6d622ca711a4fa841b71ab4b06772908d48a4222c9f50c5414593a88938aad65ac22b7b9bd445466f470ad8a98753a4a2eb159bca676b10b14893e4a6d62a44dd22c326e4dd829f2c64f89151d822449356ac454522aa81b53ec1a396c28f690b8e356988cd44f8b745d23259f8545614452363163479b9eeb6304b18b1cdd829f18259c37d6c47a5337b18c385349111c3a9c586c6a8cde8eb19db1445556454cfa09475e91527a8ad048aaf4b14f88ad0460aeb353a85ecf7732d68313d51d6267aae3a17b151637b13d4565b6b6b8a391d9f89ec74d76b01829fac961a3cde0a2a416d1ac113eb19ad6c1474fb051a07f569e562047d255ab113760851a3d629f82ced8b09)
(br 157
(k 7 12 0xdac111a9ed1ca888d2a3655b8c3a6e8d2be29e9ea1a6e29caf92f434dcae2c28898369adac68e05fa3a5d670b288f58e1d2f5b151252c0e15152b99f11f8dadcdec69108d848489368d5b8639bc8f2428491c484f250e12426c749494426c73758ab414e2ab4da3e1e9e25c5ee6c4a8b725e4a11d4f87ad8426a3471221b8bedee5247d8e6e9f)
(br 77
(k 7 14 0xaed6c0b7928f6ce26a45c09fbbe2cee5bd464b8307b47b98b3aaaa3da4aca8e9a99b27e4b8dadcfc51cb8a8e16f375b258772ceafadd274324226b5b9f89095b84ac424f364ff061dd112ba5eea24bada44589229fb88424eb5d54423a7e8f37)
(k 8 13 0x16351cf22c4ae911971b97594a7c5ce6251c3068f1d53c0f68f679f9311623230948841d3c51f237398a533f2a252441a9e5214eb1212830de33d077398d0cd76b2422ee771079715251d2e368a3a5d229308398dae862b2b59cc27d2e419439a8831269792a445493136853a0c5893e9712e41cc4b591d23699f82224ba8a4494a7ca6d1c2a3812a329be861a46bb634845853e245861235109161e046e27c9313eaf98649706919fe366e0446f737a882f72b3784892da484e367e912a26082364a9126b699fd542470e06d48a7d8211ac126f6184827f37615ae7f472d95d484306ba161a3d753db49111229d4d413a918b99569e6a556bf25c6cfc588b12453e0fe5aa7c4f4c0d764a0da46d76c291b189fa3cdcf75b))))))
(br 107
(br 155
(br 114
(k 6 8 0x1fd86b9b1626ca6cc6f656461d345493668c96b71109750e5230c61a6f1630c9f20a7bbd8b90eab1172c32f45ea849cc16b715)
(br 106
(k 8 12 0x2b62b66f25a28f2d1373d3ca84496b62d32d9da5e22137171394b49bafc853d07f27b5b149889a33b8b8d19095b57e4b5182ac468905848d151ee65e50907f8b87f4860b49c1835a4d4316ea884303fa843647afe0c5ccfed5951139928ad2a33d90d7f069bc580a8d7e42d13fe0c0f2a89fda34720a0dc6bd58d14d68e7bbd81433d3c849aeaa1a483fd3c2ae7fa8a6b3d5cc845e67a0f2a1a4844897c0e14336db4f16e51cff3d5cc4458cfe5064a51cb116e932f651ebe5a4792e557a89fe42d19d87f22468d046889b9e9515cc4468c242e62284cd45086d1394bd7f06424ad668a8abeb99ec94344c22f62222c4f542689e6d216e27b9f3fd7e7225c7509ea86be322a143ea27f5cc86b715)
(k 8 12 0x8a8226a34958c8408b8a94e9292c440feb75695f2b490a842c4469ed435bb0ca44696e51d15bd824d1a3f9353d88d1257a4f57526a7b58a86b70909b5884951594ac41a48d45af54223458a532513d5893d3132594b345e9164d96f1588884cf412eb69d9215293b56d6e60cc19162dcf75b2a33b53909136575119de34305519d911adc85272907fb29111ed415280f2bd4995c14f679d893bd929ad9ec56a229ed056f152221984f4fe1bc18962528d2127f498afa3427adc66909469fc19b11234ff7b3d83d915486ea55046b34fe07d8ad250b5117b8a8b71fe42799d84f55a7f4dac60ad1)))
(k 8 13 0x2f61e5ac444753d528854f57a214774f42f49e8ee2b3b27a52a2e860b622cdf1504d56ac53614f6b042b36838ad6ccda1e66d5b45887d6d374300f31553afe596b65bc38a7044e1c9f5b87ced6f05111ad9291a305a1b94355624f60a2f6adb562a8b90525a09368ca60a415378b1112bee5a0866da468cf458449b46d32982d6e7e20ab119a94e6c87a0a65162355273d1627b90917a5956305cd8bdc1526d10f72592d415260f30f25305ada2c42505ad9ee3555b3dc82905589ef9b2592d4146f20b5f43d269ba18344c1add7c274fe2b897a196f56c5c9d6bea14b48a96a0a5afcb457e5b156ac440b2ac6bf6117a57c36a86294b1afa342d82da4ebeb76696ad194c167725))
(br 104
(br 146
(br 130
(br 148
(k 8 11 0xb4adec78b10fa0854d450fa4dec57d5a29e3a312abb1cfc848bdd7563488b4d8c57cef3f56cec5a6aab196915f16eadb4d9c2decf639fd6c29d562dead92c2d219a2d4f9b19e4b95507f11a91a8c754eabbb86f24cbd90956ac4cf0b4d8d5155adc66eb62ae3aa7b3d0c5748d848ab2d50624cb531a424fe5ad8d5a1264f58d08daadee136318a18b633f8b75398957d7b49d74668cd30a2e38b58d275dbd8cd05d49a371b51489755742a51a1fcc15ed461f37)
(k 8 14 0x18d2f41d46514a8d097495483fd0d3f84c740ab2ea96a21238b04fd1a9155d463a2b751879691439da3b0958cf45466e424ad212b107949adc2e28ecff06575273d21e1274330649e2c97893a1dee3b514d94329f8d58c8482b9e4bd4892119b4956d967616d4b94a6351b092122959a0b79f9092d66e7bb1a0c1772d95c4dd267b0e6b1a34f22354a1e5095ea4416a939f8b1d0d3f35866a434908f53f13099dab4af8a88b74dd0f3615337c1c3eb6c502448d2a4ee5bd9e7ea181235153854d9d6f3f05946917549175ad0d5610fa89772a517430a911b09488468b641a46d25acfeb6cf))
(k 8 13 0x8b95692ad4e44dad4568ad9fc0fe49d7cea1513fe0e2e9b9ccdc25f834598307ba0cf4afc86b70f15b15b156a93b5e8949439dab5625654d08b568ad66811cfe56cdaad58ca5422b2a6cf45882dd7b71978cd4be9b1508e0daad5887316ead66ca5570913790894db65e56c22aab56e82094b37135b10208166ade2a9eaae6f634193f8e95b13629ecf2f183ad8d58a855e2d5b9ed3c55855e2b9b116115b1e25578b5ecfe2ad4e4a4b293d44adcc50f6c1dec6689ea2f0622f154a4f76dadcde1f1109fc44b5a08469164da5e6ee5))
(br 130
(br 91
(k 7 12 0x13d29c55dec9e9ef7322a5391db99451651ed06a28671731311adcfc5590912315538ab568a8923872fe9722e29f0f0fadcec20ed22b62e12ecdb962a175b0c543f94948d463a1499ddbc9da9d173364593614aa755e5e1f432528a9214a43a8b2df4fa5ec56aa18a444fb6d25ebd8788aa4d7f17b49915ad9dd5b37)
(k 8 12 0x58a144ee5ec496d476ea47509a6a94488835d4ba56d0abd21e13d5e99f6b3585296249c548a915cddad1612e9ed1d0f9d8a722a8b94e8311556d248e9062df4759edb3d05add5518bb3d574307b2d46f8a9ee28e51ece2d34759cbea49119bc5556097348458ed2112f093684bc8425c77153cab456b95629b11d0ba893dd4a21f3d21e7d4756216b56cbe87d1cb5911adcfc8ed0d9ea90911a51d2d8549d4f613b8795b1542407b518ea1ea93786929e246b67b4189724425d2243c4ca44b75b12f8a897896795696125d233b5e822a694893f3ddac48965498aacfcb64fcf75b6792122309063c54a8c85331d04b953512a81e95b25a64f30f0e64d825c76798a8379fc790e69784ab562c5))
(k 6 11 0xad558a12e2795e8b8ce44b9475b5421e5692aee2ad58c542c4a513a4e44dcfb0f97dec588bdcdd7ab78a9410f64542c53747bdc3e3a25e60c3d8b11050ac66e12958cde22e5)))
(br 130
(br 157
(k 7 10 0x46c25aac121222e1135b9bd8415bd2a869784cf6c691129609874de1222ec3d6c67c89ad8adc267b37b1890a5ab1242ada52c102252f5bc393d9bc26fe9f0790c0d8cf32914f35b5b3cc85622b7214a490a529f60825cdc1cd8e56e6e8d06d5898e56e6e6f0a7ac6d29482c66a0dab1c4e1d37ada5e12ad)
(k 8 14 0xa4dcc539ab44cdca18b7498b9cfc9f89fa8cdf0630c4a67e16a9f242ad9b8b392f3f45c27ea2bacdcd78322e4fe6ea1a4f1650d29186a1a6e2ab37c19434dcfe50c3bcdd2751bda6c1de625a487d45290adbbc26862a4c3ace61d6748c2458e52b50c13b93d538b2d570e4f6cf699f85b9624255166d8629f094faaa27b292a61e7727ea8951c4a42575512133f4faaa2235187a242c661a442c2c184a7c19a3cac55294c3cee1e48327d55129bdd8c94894d4521c192949c3d122eb2942521569ac1069155454a5224613633b9514453d27d5521363449ec2222135d54496911825aa7ee2aa85892ccd96e9387a6e6f5b))
(k 6 10 0xd75b44a7e224ec2b6421129facd6e12424972224de1213f110ad8ac252f3b9689e8c113db89838b9ae6f1187b540b50b65aa26b64dcde22e5))))))))
(br 121
(k 0 0 0x0)
(br 157
(br 104
(br 130
(br 94
(k 8 12 0xde8d2524f5118a8afab753446427f2125fe1e2b67d1a325dd62a0e6990a8e266e9f0a8cde435331856e237522a54e435f29253917ada6f513f84c8da6f212127892b434a5e998a8596b6574be427962cc4a28b9c8415b93d9f0e0c395eb727b997c10b456ceceaf98d13263b9a9c93893d9d17a28b2d64356f74790cded62e75b121a4b5c2da9c236433797c645a494a451a0b4db6528d5a8216cac19394758c26e939e73e9125215d9ba468f7b046e6cb64f4bfd6e4f698486d0ae792eb7f05cd5f3cb16fe27cd71752b8ba9ff2737cdd6c1b4b5b983c8da5adccde2637b15d84ab3939bd1e4325)
(br 106
(k 8 13 0x18f154258a485533124e0d35b54c9449c4cc56da264fa0eaa956c642b45248e2d97c52429baba4dee2a2b643378c84666e2d71927b6993c540e6993e95b21808c12ba1b583270a92b4d32115b09929e41365a64e7980890d4454cfe620ac8d387b49e5210afda53656d533f92834c949f89b24e4f6d1279b84b0be80c9eda7d2ce3ecf449ab632b512f0795a94560c9c45c3ccdd362ba793e8c134c860215f59d7393c0419b2dabf6707e0c4b5198c6c848f7334a9ca294d9384f8d38d90cde3209b1a6d2b1ad4c1080da4b4e056a60cfc4d95b27eacd950134c849bab6a48349e426cf35d62c264a8d)
(br 79
(k 8 13 0x117183939530e67f53e1c136178b892c064e49efe4975e6f12780c3c1b38cc86de10953a37362b3250c13495e2dc0492a02471318a9154248f1716a1a485489194948aa4f532622889fa3603b32da9f0f6712111b25bf82364325238b4857499755753dacc941e51a5753db3846c86ff019386285656b25ae9745a927a8cf45a921494a693242c65228d53dcc18b1522a9398a5a9369a42450a14466a2134f2b59e887db44d56dbac8448496486a75115b9aada5ee4215b5b62a9092c90d4ea251d638c85c0aa994296a2d4f3013e8a8d34ada9b27173c6c843c95b608910ae9384893d6cc590c9490890e3490d758225f0f05760899b0abb21a8c051b37)
(k 7 12 0x2a44c8a1938fe54db42f90f2648e22c1cc5491cbe13315808f44d3784d50cf43786f4c86397d5224cfe7d2323f850a2c458fe852323f84048e694d9e6421bc0631945a843fa1450826efe2bc04d2798a84daf73512693937252922397b1ccf31984ab428a90db490885a29090bcde324842bc264a2a43ec86028d))))
(br 140
(br 132
(k 8 12 0x16200fe573096923d664ab15693d11c5884f9acb1a49fd7aa117a24abd02d9ae9ad59781d4694884142af49b90f06953dccd62eb8d53482d5909a15a49ba4abd58a3415d1558853a142fa5ec5189a6cd40af373ec545392611e9d0b685acc957a59cac98e17a7f31ece08da4b67672de1d0f2425641a51a42c848e5255522a23cae15c8f259385b24d8f73175a49219292156d6915b759a811cff59a6cddaa79)
(k 8 14 0x7f18e932be2f48257c419fc849ea9216a4fcf6ce5ce42313a3534c6d7ca8a937321ec1a7a90921b99a35cecf470aa5c88f348ad90834ab5479ecdc8e53ca79214f6e61a49edcc8f472be090a3e7b8d08f23ac6e7270c6dc4abcd67a1267f3225b5894790cdcae0c6388fe936b9e456e4a9e92729cb9a7f254f65e234b4a753913a9cb55631118a06b9785367e29cd68522e9b90a49b0642d54684fdab215a8692d42056a9f011cd2ad8aac45c52108faf95e4e23e2e2d69291ee66344f62a85272afae64730f17b389ec9d21069242af2b8550d2ad23c566e10a990814995c7f6bb54f301))
(k 8 12 0x98a6c5893526b15234acc9d7a2b456c84a8a6b1502bac55a0b19a9fc91051cff759a95d7b2584cdc5c92f9892f1723cc866e0f23165f1525f3f030373adc9e5e4f6832526a4e851e4a9ec849ec54f3378893d4848a92f8892f4f6822428d27449d352b9e66e9f1159e89bc565e90b5602b50bd152d588862af4ba98b3535416b5d9ec4445d3a2b7179ea5e6ac5662314274792d53e274348854e9e563150af8d72724e49eb62e4569a66f2112153cbd1a0fe479374f89f22b3723c9c4853dadc5cd73cb56030f)))
(br 128
(br 106
(br 90
(k 7 11 0x469e42c82ba34f20ae79b994cad13f208fa24d3a568850da3e96edb1906d5195d134f222b870f2409352b84dc86bf510a64d851db6333f2d8469e49f9b490d7d0ab90a34164e1e62e0815751a5b9f8a307e2da34933693d24e9fc16be8905f4288d1055cd6746cfc3689b469e4b699)
(br 70
(k 8 14 0x4dc856735c2264e08f939ae9b4f4b78712154cd1961a9d9e4f5f2426b89f29cc4911b4cfc56582585332193dcc609498a8a8d6457857a6d3e9905334936c190cdc0b7e364317ad89cb3eb6ecece04795f075b14e53484c5c2729953cd76767041706a4c9d17ad85b11e6922e9aecc1fcd257e8ece47c3811e4224247d1d6c6b9215392108eaf35c90a7e4e62aa7d1d9ebe484b295c0b67f27e436720aa48b99091c5a51593a6a1ee7e1326990a9cd7b994d14d848b4ac73d5362b4901e49fabcf62b350b657827d733596c18cdbb3e57b9abc9e13e57e360a2e45c8c40f28f4c91cd3219bc6407fa8cdd4e584272b0c151f5b20b379389b95f266e7591154ccf66a1a42393e4254e27c3ca12aca3eb72714e4994a08491d3e5b5c89ed446d264d337908266a33724e454999e8c52ff8d90d6e2f0f)
(k 8 13 0x2b58a2b48f2116190936d712162937a8c5c2d9154848e4fcae95b21ac8c6856e36bf5b9c862d6d3d2a611ecf5f04e2d88f73b4c9c2d89fe1cb4a9208f21056c848fa3afc9c3e98311f0f17ad87d05f23c6dd9834ce40d2ad9cc9c8f87242485a3239af5fb384f6d32f06d23cfc56a7a2b60b2107d90b5ee626b0913d27a47ab94da4c544c86935a0a3227d9e9350b991d32af56c866f1913d8c89ed464217fc6b4627ee72115a62ec25866e25e5fb9d4c586a6456e615b3927b21ad91e4e3144c86612a333f93f5b8b84cc648b95f909fdaf0f)))
(br 98
(k 8 13 0x2cb7324281242538979a4933c95345d2f22e4b4ad9bc84df0f13a2e6532b5220d26d1369d13a9908ea93785a64b2704793a2e9b16d5364296d8440a5a57ab4f30511e4866e2329d2324ea641348f4cb060a2e50f16934c140d30548972a7093c16e614f7387890cb449e5a4886960c1483612e620b7323a2e20a2720a479ba6c82882e0d1e4848be6cada0a40847d194d4d517d9e1ece122a3414ab9154d521bda4e486b7839b92141482d9c5362a9a8a8c164337105318911a49935a9ee71946882cfc5ccb40472da2253ae6e653036a35721cd329b0a34167e24d3a2648196c656a9f)
(k 7 11 0x5cc93c650f09b4666b3746a54ad88cd362e5395d2e72d9391925a13651369e52a1553a43cb086b132579bc4e486ff7316147afe198c39becf1709bad899138990d28946436d6caec9c6e24f212525317b90c64af3746c1415d1a0e68d11a579693526cad1e456a5a15cd78ca362a0aead07f3689b1364d4e89b569bc154de06f9b9cc6e26e732b87b12a7f0826f6ba360ab1)))
(br 106
(k 8 16 0x5cc44449830902bdcc9b21289608c13cc144866e1262d89923d6c90cdcbe17a99539411841454169309186a2a0a42992424de0a4b445d2d84e1c4fd21c6c152ac14691715260cfc29a41ac8fb2126e11cbe15d831515a4e88f1fd1214747a5411ed62f6a29b97d33093c89fa8c9ea7f21147111370950f23935484ae8b858a43152432d1e8b14844795c96ab7113689f3e9e40badcf1b492d9499782396d2d28e4f9086b1024f6929a9e435ae657829ece5b9c9372bc9e035d1caca9a9e9053647132570d6a734c862a4fcbaa552f4f6228d5cc64a8896d1d3d8c93d22e4f5534d65b3712fa8a7b194688912114a793f9510ff3d0fe8951ae56a10a608a307d16d267f1265758c64539828d0fe538630f27f51ad62a0be2a321b991c1f6a3372624d9218c89b24a4566e454b3193cac49884d9964a17a658cb060ad7)
(k 8 11 0x121939230924245c484bb7302ed6c47b9a6d3d37aa49f95b90927243370494d9494de7a91849371137303495ee622e814d9211ad126f60a7c49c126433724e9b8472e72715b373ca4612bd27e45ca7cd9830b54c86916d22470694885bc1a9f0e24b9b09916d4e45e4f87b384c91c5852a23a43270d22da9ee652448891614d3632931549c2452612691b9c866e26f8d4c40de8d1ec8429337979613492515b456133746a449f88d4be2a5852f147310be918491590a657b19))))
(br 85
(br 110
(br 103
(k 5 11 0xb118e4584c62a0ad3f91c2b4fe398de32b14e8b14344c96319969a48508b8a97222e02a1)
(k 8 12 0x31c5092f2557a35c84c5c5f5b1192f64f97850c252a66d1c2f84657a91238a13058e6b1055e86b5c88d2b52d08d49d7b0517a62e5b2f609fc4146b42882a444fa145260a45e7a49cc735c66c5d0d94a861210286a32cd414638d68282b692692859b1560a740c29524ecd848ad08adec9256a042360a994e9824741a4ff2f18e2d893d84454d2ad6690d5ae5e8103ab1e8e35a665a1ac8d08b8bcf44d62a27c5f8bab44544f97a0a49d7b35a6d430107f93a0a117393349ca4e9d8c898dd4b483fa3e4ecd102489824ec948b8a85153b0509b4e91608b56937494d4df1550849cfe5448b08ba4c9d1e25e7f190598e93f49e32c112e60a521fe6216c7f0b649cfec12be22e92918cc557a5245526c9a834ab6927f0972d83f9b5731d05ba3811e4734ab423e6a753fc665ab1))
(k 8 13 0x43c46c5454abaa4905868472745ac8ead0470fec756ac43567f86c14d2414b52dcb40de9d26aad31e5e0be6b49d1782a8407d5eb04fe424a497ac12133d024e6956b04fe48ca53a2a59e4bd2724e49ca7612c697a52295375064ead129a2a2a11d3982c642760a127b095a694093d54919105208239a55a1a6326f26e22a829a45bb4a8b73a48b1aa4296c60dead5cd02455626912a2c5165b63cb446a4e435179e88b20c1bc8e494a5639c55a2bf171154691558a0b498ca8602cd))
(br 77
(br 189
(br 110
(k 8 11 0x10921f1508ca4f7580a545145361f0980cbc19787c0523050aea8a91067a3e72129939fd5a9d8c95960c1e48ecf1ae22e6f0526f298aac44c6a63599e2652a11d97ae4414949053ac1b2816e9962c2497ae4c1a4a14305012d90543c416925b3f9050a282b04de1151b43ec10c12d97c45582b98b122a80b061e4f5b85b0c12661e4f63a4c1274ca53494d62a252b9c5465eea4a4da43e9226aa6c3c3c93315b9c065e19e08e9bab653155886ba4e6d0db3f4344056e2dd2667dcc87a2a43c9bc560284d260aa1)
(k 8 11 0x10f162466927704d21b292665e1ae0aa112f8c88acbe6e0d797d349987887b5d0d32e3caab7382a4c4fe6e5b90924e9bc6484adee6213250ef19a49152dc16297c6505a49dc24893aa4de1fe6e10f279e56e9380b142d6022e749293658c88090a49c652a14315131101cbdcc0eaa180d962b370fe52527809738ac665e20293127456029fa1b650c545632456034982b5494894d262a49d6a40427f4994c360ae5))
(br 69
(k 7 11 0x11b2f2c456c5443cd64e8b15691496c144ca0a414b69510d10560b5e2a2328292f414ef4926e22e799c93d4bd058aa8602d512e4360ae519e4aa0a2ca9cc04915889d33d0a40480b044ccf4b29458e880c550f34835b06a3c642dd321b4993ac5443f1660d47cdc74b6b1968cf21209936c5d3580cf449cde3599f0521e0dead8a92d25c239029a897a4c5443cbf1780ac542dd)
(br 45
(br 213
(k 7 10 0x1050938287920b2d4ac3c2c444c264a23b498c8878ef4916e9324f2d80b144667a24e0a28e55e3b196288acf5050b5b9c9e02d510d96a0ae512e17d091ae35cfc8e98e1fe4f6bb9850c043c8b160c5482c242dcc73588ab04c713ed749cff3618b1d12e8bac426505a48794262e6b22e7f22a16ec52952a4060a54479126c1132406e32d58e6e1edd)
(k 8 15 0x57c8696f2df4980893dcd376e9ac86a927f2021732d86bdc5bd0586886dbcaba4d2a24d6a1578bc058a2a30923a305af1509355d6f8a91984c05aa22a2fdcc86a2eaba7ecbcdca8aaeb7c3c58860c550a7f08097c97b5ee6936e84066f1536e9fc35ef8b20a20aa116ec52c5ba43480cd458c5c8093545dbb570c52c5bb3fc1901101abc742962eaba1e42b74fe65c62cfcc71aa4153f6eb5d2625b1525a3067f0d7be6c4fd27b2919a4882cfebe4fc8aa4e9f8c150d946ed5e6f5b08698a264b16ec3c2fa395743c1d50da3cb4fe4353f35c80b1d2660c455ba809ae464c71bad722a8c9af37c1a4c405672c65a434c50b131d32dd87d1f3622ad527a58b748aa4e41449b767f650b19bd5eb793))
(k 7 13 0x1ad5f25c358ff270b16ec3c6a88bac5ba8288e405151013f8cebe0b19c9fd2e31422ab120284c16ea20b31060dd56325c5b761e25c3949e4350123c9c101b8a6ab16ec3e5a690404973c962dd879271bac735a8487a4ca3aca4feae4547bc347bcfe5a1194babf651ef57ad9571193fa8e728f786cb49a8a3a5d8a14a58d1dbb0f0978484b652f74161a25dba1dcc78ccff3793))))
(br 69
(br 110
(br 189
(k 8 11 0x115568ad466032708d0aeb78a894b1cdf9b23223a6bc6706971098e867ad666cd705252476a69ae0e2a22ac14244162b613290925280c74509095e85edd42f56383ab8572dd27155689fd5c80d2423d9c4a582cd2ca20267a46930504895d1e244fe15d26272792aec108f239052ba457ab18ccdc304a4a6b198a9198082663315233014a9154060a45451e634f00f2475ecc62a80ab411d7a08e55e8ebd47c65630f)
(k 8 13 0x1312af2926232898d7d5a0d5cc6af919ec542c447ab85f49866d5d9fcd85887f5fe7b57023ac6ae49c742f48f9fafce482855e2b650a9e0eae4073f3956857a455760c51e721059cd26039f8ccdc5babe122b123296adc8ca7a425198a9571579ca9e6d94a4ccfc18568b72bcdcd73f27a0f4ad0de472028eb1c23adcd62c458cb42b519115568c1244798c91d62bd3f8466725f0a12fb1d9f0f0b160cae454b73599e9385e9fc2f62a5796e6b2a686c9c8a99f3f9bdac4062a167b1ca67e2128cab45695ea4c0415aa12be028393929129b0898c155b1525216f31b095a55cc72de333fcd880a53450852e4676921a234b78a863ce6333faf9151578ad9460a1219a82c56c265212273752cb05165baa0a6b129b2a73838aab4a29225e8cd4e6ae4d482d8d3921b27b2c666f5b))
(br 128
(k 8 14 0x7715e96849963652ca96d84ee8cc148788d4365a2bd2d8285796b96c151252447a6f3541632950d2509395ed29286329d0b5cb60a20a772bcf215e47014522399ae6e77469374a44b4df0550ab418f3d4be2a2244487956a866e1e4ab88acbef7351429ec5c4dd3926f274a92797d263225436d9446431e2aad4c88acf519c5a861e0a11130d37d9416b65ef7378ad260ad52f6465154b75e233090cf8cce55b8b88cd24948499be0b5b938974b4bdd249697ba480b4da4559e3fdec5961a8bd6f2e77162524de2a5420b69322a8bd6d2e22b492848aa5f2e16d05b0a2445692968712a43be5d42ad0911fca697b60e2b89115448799c929bd860cef7bb59ae93199bb348aa5a5845ee924d56996c560ae5)
(k 6 10 0x135358a13cc541196089f2f1829ba327914246583058a9cad707f43e322e4b1a8e4648cdee1f2f8a8911fcb972850a447f01bd5a48c1652c126e2b54309056ca55260863a0c9150c659b0d)))
(br 173
(br 45
(k 8 14 0x93a522bcee45e7b01039583154261a22aa180d04425698091514180927aac267add1674f9278093f0eb554042662abda2e9fa7d2f191ba4661210562963314a4669616ea0b15c9886c142b2829156bcc6c2dd2926a9396ec667f9b15e8291915562c167f5f1092128ad85ba18284a2494e161a02653f6184b7442512252c11bb09c2c346a51245ec3010dd9fa1b19044b5c58b762a3061a63492da44ab761245632bd1623762a10d44e5d1980a87023746eb0480c9c4351580a339f13926b014662a394cba330d93886e5e7fdb139cf894e5e1a4054714d80ebc9c96180e7e2a1e6337bb289aca42c2d72c3019ac54213019ac66af37)
(k 8 12 0x465451ba8cb1c5247f31e33272124160224f096ea0c6e894c648cace9292582c5d079b2121596e93f4547f8ce34cbda7020ad8ab745a6530d1057355b011153ca5319b29290bacd5bb150cddd5679ac66af3706eb1d27808c703b3755a2534980c9e3225e252af66c346290db2c14a39299c915b081b8bd3fc555add0af66a5e454790deca1459ae8eaf199bdec22e142b2cf75edd22e0f284ab5ba579153346075e26b152af1756b7543010dd9fabf194190d15edd1ba124dd57866c04dd50e046e898a530d60a3230450abe03650c58089fa6b1526b196ed5e6e73))
(k 8 11 0x5163b492842f715a4c147292f6a84de2a96b544de5a2533793b354226e6f0dec5394c10516e727508a4d156996c060b0d2024048096eca404e69b92d4fe52524849633f8e92d262bd2ea16ef749056e0e6f3f8a8471425f115609961add09bc9e0a057bdcdd276e8a3cb57b2d265e8a20b0129a5368f0914dc18bae0f6e3372f15bdcde920b6254dd398ef272e696909cb90539866c54cb9dec6292b2a8fb7066c56924a515b2e5ef73786814507691493ba44849272533786b3422a730e6cf9b85b5bb767f19)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 89) (hq (90, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3.result
