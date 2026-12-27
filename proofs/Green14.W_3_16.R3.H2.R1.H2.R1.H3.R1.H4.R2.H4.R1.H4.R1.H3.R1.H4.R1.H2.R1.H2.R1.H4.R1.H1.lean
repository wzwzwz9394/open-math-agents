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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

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
theorem closed0 : ClosedState 112 238 (0x20000080008020000000000000000000000000, 0x22840282200000000000000000000000000) :=
  (br 124
(br 110
(br 132
(k 6 10 0x262af4dc0ee43a955f67156067d9d0e555312654ead17b1a38743aaebe7f0abac8fe0a7afa971d30ece2b42553d48aae2f4328650a623246d1fcf214ec92ad2a4dc4ca9d46a9)
(br 150
(k 7 13 0x59d46568a155a1c2ae233701e622989f491a1d7a55a9c435462cf1d4350a255b22ac59e3a868953caf48ead4ff510a721c538a32150f1db391d1468ed7e8f430a4ad2b1162b508b58b663a0b1b49e4a5962296ced98883c9b2a104ad9e72b586cd425425722771464ad1c5192aa78689f0b66268a2c4956ca2e2ea92be4768e0f2bd2d4a986858a8a5adb42a50a5ae466319)
(k 8 12 0x11b5526a29d56d914a51d31b2843deeaa544a3a468a29d475a80fab145947472d2a76cc74a8a8e98c6412f488856cd9c5594f43061e8f514894528ca2975aaac5b28d8e823556950af4680e4c6af28d52770549e48f470d2b39453651a16c0ccee31d7c4ac8d52a786834a045aa8b310a95145452ab553c36333f09e8539e6aa5596712b55a89fc17b2aabcc31321652ad9b3cd62207f2a712156956cd7c1329554848d450f87038952ab4a84c8a94f9e44f86ce455e950e20fd523fa8cee61d5f28cc4822d7db295538a8a86552ea579e50f678694518c3c8955151627b7522cc79f0953393e1929526248e86b145aa62f39)))
(br 94
(br 150
(br 140
(k 7 12 0x28cb10b1286fe554c45bcafa1cc395f28b87438a71257d8798a9c428b5abf83588cbdac5090e526df5facc5c1652c7125516ac350cdc5a8f2428a32d42bf55b69790b614e652848f55c3e0d622aa92d7eb24c4bfaaa6d2feb5a0d37165bca622634daae1e425fc23d524f98c5ab0ca68acaa30d28b79bfe0e9747)
(k 8 13 0x15392cdcbaad7671553294f54e4a1e4c14ae24248142b1c1af3558895447582ad19f4dd87588c18ea1a5a43ca8e2347111aa842a1c42a4ab1b496a0c0e1e2eb124a554f3115182aa3ca8e233709ec34faa733ecb94b04f11131bac770e2730d18daac46ce873fd7c5363a256220b2989e61a0f24c50ac918214f6b42aace2182c4a541e52a86972550a31631d4844852b11aa87986d1d1b51175098cf6bf672ea67ebf478685a81636dbae7ebf470a32d6db678ed0c9ba9aa394528aa10a181c84ba4850d26286886ad45b8d16a90a1486d2cf215ca714a92c4453c342368a23c5f55c5d460ceab15f3ec945acc562a9))
(k 8 13 0x1528ca8b251314382150ec9a391928e91a280ea8d2b51943aac5450ec960860a9d6b1d051d63458c9512a29111ac11518c8a3d451ab509115aa3b051a29ca3a356ab11225aa8e3a52c649dc1e48f471928c91d558c93044292a51ad6be91a9e1b3f167167cfb24a89533788975544649652acf258aa62e16317929672a2a5ad44c4c1a18755483cd0ca28f2a99eb261b3926e514a2aa6da446a24dc2c66ea9187a38584a3c3d1d1f1992856d5412a7d12ab5aa8c951d67a58a791d463b21))
(br 90
(k 8 12 0x5b583192aa23d552ab6d46a9a2a6722ad378189b91ea929b1990c944a857a3464aa4eea39232bc55d7c55cbc679569528d4e12a51d7d871564a8265b29528cee564a31569553d9c54c5e730d28615f4ba3855d8d4e26e33cb11624718d4f19106588ab28eb13382c6ceaf3b868a54a32be409b2b153a367e52ca72ab3715552ece4043ed551b5190c7430d2a2543688145c86d1c728f8c8c314eab3f823e8e338eeaf2ad1a26280c742c6631711755c35b219ea123437883469864dd1755a5445d56a35c853a544766e30e59539fc0e695479472bea8c5d462bed196492ac54e8d053c06424c62e5654b86aa41654e0aebaa3d6229c44c5c15e8e5f286b9519754847f18618ce7834ac65932d)
(br 86
(k 8 11 0x2126095faacdc326ab84c8c8488daa909a1b244851a29c4d61290cdc19ece9bd2d562aa553044fdb24f6135f27e4fdb227ea745e134364c74152c9a386c82fd8552c9538a0a8453a2eab2ce4f54e29d5214f6f3641fd0e8bcf686c984815fc0d9e96ab27a2ad4e14f6f36443a2f3da190929d52c99cc3410e7121423b67439fd561fd214688b21c29412d4e7f43aac2868b588fe0b19b90f6d90a358226a4f94aa123a3e851cea8b45d622db1752a3428d4aab6c967554c122ed9125458a76c87321d46051c36ce870b21d49584a9cff5f079484fa45ca72faa458aea1cca9a3a87b38a323b5fa3d0d932d)
(k 8 12 0x9eb25350a29f592a90a32d2b911758b065a8d04acdc4a98c28d72609c5562ea0fa87a5dec3eda448d0e5592d8bd1455a2e18248a548731d0d923043050ec915f648faa1cfc2569214560a1e020b26d5ccb51b1d142245564d443aad8216584a443c95f52d0e632bea389687184a8e2ea9648538c396a844b62e53aac2941fcc38d19e61d94d950b044e54e30491a9cab0a7558d9609c4539fe861832d8c88495f1fe967706cd7ec2968a29de131707faf92236539424d2a754b252a2ac27d527703ce748f470b0aa5920c3d852b236ca9c0dea59b6da51d4b548294dea5a1c19cc9a2a55822bc5192ac915eab6ccb51b0d)))))
(br 128
(br 110
(br 81
(br 147
(k 8 13 0x2b36b23243519ac8a2d66d60b70da9e54265061de1e2a48e94386d9d560566d6574cc3c4f888a7c6eabcb9fc2ad0d438b996c88a0c8c91941a645e2a48ea1aa511659ac464c8edcd524758eab2f85b087a1aac43858559b9e54b621d73a588755c340352ddccb2aae8719bfd1c1165496d0fca90f9d814511464b687e5487ced62a719247532264c9b38a2a84c9ac83fb0d021630f2d6835985f0be2354e28aa52b98c0ba46aacbe2b9fd522db6b54c830be18d535387f516cf4b02c6b343b58a7b1c3d16cf)
(k 8 14 0x4bd7131c344bcc70f083199098e86f588554f887d143168aa88a2dce7f2fcb93927f7343cc7830c618a2721a1a74cc37564322d8641831a7e1e7f0c5a7822cbf832a65b18ede20f2e2acfe2048e91a58a2c3c8c61628b379567fb3a1cb98b9c36ce46456c74318fe5a62250e329f0661e53f0d30e64d4b0e262e1efe2a4b32f935166c588858ace320a5b89e427c6fc3e5c649865f8695e5b47152599162a6e622e9628a8d87846887a64eec50879d66261d4b57a2c434ca0ca814daa5921679ccd462acc5b67f1d18a116b296d67190795482a97ca195d170f58a9ca18814a41bcfa99548629330d43c43ed61dc6f0a937c749fc190c3790d4746626511153a5b0f1d96d1c132b3388598ee99548876295d4a2641bc864351913f2da39c404fe871d3294b832188932f3fa3aa556c7))
(br 88
(br 89
(k 8 12 0x9ace52d19e96c74ad8ff1b135a295f4d67b0f0c39bd161be360de8b64c5a622516332d23d1c2f93e13ad13f85f21ea3a7c1114eaada20f75f33cf27f2386786773116314ff5f2b87f0914ec6613dbfcee1eafd6cef2724e574a54d6723147f969394b496b15351223453f36d163257c60dcc304a24fcfc4c93f2d8e8458990fccfa996cab8d82d93b2fa2c2d85b3fa7c3992c334ea4f535ac92d58ca5a48552968a7b87a9c2be774882da96d213d037733ba8e67a44306ca13e5b52da64e5a565295359c837e1c8cdbc4ea7e8a1826f1822747e7727c3075f3b88b1bc9f27657f067721dbc52452cf5453bd6c1dd2246c8b54b3e1f17)
(k 8 13 0x8b1fc8dd1d171458d9458ba8429ca5d1d274591b49e2f3112d4fb141feea2a65a13f0f9a91d46c45c3c4f83fc6c45c3d4f67237471164d89b1828b87c5ee21bc9b1367f34629e368baa43fa7c60e9687a2e7a2ac9f1168ea363461e46c4fc3ecea71758e8b58dd1c558474d8cf4ec879d6ca6289f4ee8b270674f9361819ccd44fd15171736d0c2753626cee24e579273f849d114391d4f671563f8578b8275567f938b513f49e328791d4f4368853a8443d4f6709895e4e37891afd4c8b86d244663789395c4e4f2a787d0d16732524d8264874b18a1d48e9b3b92716d8bdbc9c917a28564ace0edf178793915993e8c8b819ce31787dbc6a51467a2f810cf45e727908bc3d3b292acd443d4313587cc67a1fc9b50c3bd9cda7504da761e48a9516c3))
(br 102
(br 82
(k 8 14 0x14553421e8e18d4f1d054aac860a89cc54a0d56430d131a9ec604690ceed909f21a058647061a2d1a29c8313ec393a849c869424c2ce64e54c34849170a6a2a7a9d0f6525221eda2a746852475b2d6ca4d1c3d9a218d22a79382da2ca6a7552b30c7165475564f89f8b98f832191d0ab8ec9c20db221c6e8e2acb31668d13e3654b458489cc87225a26353d0c46879424a9388a2d06ea364a915271b0848d25293662251ca71226cc4488cb42a746614a31b0775984315d3e2929153c3e9ac5)
(br 97
(k 6 9 0x314430ab4f9fc52d3e77040a7e3a36519888a2a2e374704720e3a15b1daf8b513f4716b65c8ed9d3e7f55c9c3b94b5794b2de219cd561d5454584764e4691dba9d44e8cb4508d57b153f17)
(k 8 13 0x11b4341c50a9d07f42a842a4814e854d154329097a744656559a44ea2456b111a213f30a0c938c6a71fd231d1660a98ea2f4321460859c451d689d6ca20c22f8f94a3b4316668e368b9a38e914474a759a168a8d0a79398a21a6296c8695a212a762d2cc62b43172e3b94724e7fb3dcc46454b1652434c58ee0d065042b6972924e49e8e2966953c74056e5e3ac73f927a3a0c21281a0945948639b2ad182851b224ead3a8c732d9453906c524ec188d52d7353d163a43a18691828d0fe81031d151a1dd273f91d2354e8507f408488c7271227f28e24f1143eba8db28127689027f4e81b6bb1948c442158248c76ea7508e4291a0c73f43c9388e4461f7b16d222e69fd654927f2940b15669f)))
(br 67
(k 8 13 0xad2d44c55a31462da4c09a34553b24303315684586f813454e9f18e9896346e5e45d830b52fd1c514b5c3a4ea7a5a9408e9894b86a7ca58c14253ec553847516a72ca49e8a9acc55a2956a08ea1b6757b3c146ce1598a3261a4348b08b52d2c45e1c8ea7b1846c6629453a7cb77308b9e82954e8b1171bb3d7c28a6493ea733ece8bd2e866314557863abf434bd4a1422861a01767b984749db3b44c7a1aacfe5cc5a891272b516b53c391c2bda25b18a2ea344fe752944eb16d208f875ce8ac915927e81b1840d8cfe2cea191c86a867f68aad4e7315e2d4b389d3babd4a625730e223d8d56062e0e969d4f852a7455b1c24f4b46d3b4514b46d56b5a38ad31cae0b514a9168abd9e83)
(br 60
(br 158
(k 8 12 0x22e87a7c97d8c538e627d07530a545820e975b15a434fb0c136c75288b39854c8e9f4184727d860370ea471fd3e830c2083a5d6d3ec3b3a84398fe299112377d22f5f2c70f238c30a5a4a137316593c3cbe26b27212af95b87c5cee54c2f8d248d94b290f9aa7cba8995a88bc3e6ac326a2ca770ee2f20d52a5e085a848d761f65222b2a6a9f050d948e2656a15d8bc3e6ac306127552a5b3acc14b6528e3f9173ba7d0626a548a94d65ea521e446e626a5296f269f5993945ca8c6ea609959ad4afa9445e1f3561cc4948a9dcc59cc7b2d2e3630c52d949aaca698b8c92949f22ec326a1812136753a4fb3b29a40c931d94c3b39fc5d69ab7b0618ece63cbe1f43)
(br 151
(k 6 9 0x1391294e54b1b16620cc1a958e13959a942eb7b59a7d4f0f09f0834fb1c3d93959823477bdacd3ea787cd4212c55382d652a6cfc2d34394c245374a9ace54a4e54b4d49f92984d0d3f0d)
(k 8 13 0x9f8891721f9d466861330f44662750c93ad944fe321669984b144c84cacd86b5166629535a8938b34c9d44a543654f898abd930d1193a90f6198b4d117938992b45095a5ad944e6861fca8a9d669f03727e4e60c57286cf8bb0e1f3514e27f0627c3349d17cd862a9c45888b1d0d53a94a626a62a9c3150d53d949a8a749d172e29aefd3e11a67a9c67c5d27b2d0c17c774d965314a533d4e060c354e9b5453f53318579922a4772bc2ba2d4b6515a294cf4dd4c9a992103352869b2955a24ea38bd5e9f4187f06ccb622296374712d33e4e5706ca96ce7704333a8e93a7ca1a923165243e9a16acf1b2566eb2719f399ac5d874b)))
(br 151
(k 7 10 0x132b30a559d6c619fc132a9418731fcb3d6d560ee26ce64316759d6d4ac709f3f8b30b3378b33f8af1ba3848acc16e8641a7cb38832387f0471fd6a838d850a0d4384aad8e0967f14c730b55989b63a94214879fc9f98e86091a89830f59a7c05e9b398b38d88cd8c1cf2f4384aad4e5d)
(k 8 13 0x2a48b12254916a708b53d4c27d5a46c9398f6355a0c1fd3e424a545b0c283759392d88893b0c41b1ca98d90930c8d845a0cc323e5c559521b2c34597e2e09aa9516c320ecea1152299290c345a6445d9ea9238991fc93b3cbe2d422ccf52aa4ee2e6a913215773548a9b5c9d174442664e266a214f1d0eea50feab54c6f824a4a2a5a4d56a990fe1dd4a151c4c3d1d67aa6ceb316a4b6be57d273686cc3e6a14f1b08b4c91755845b3d4ab354cc4b294554854dd5659386384598d5d6cf5f52d4f3f0a2dcd954c8b2d2d73678a2e645296ad11732e7933faa557278e85389959dcc30ece93d2c1b5321148e9b58e2d4a08b58edd5a251c6728ec754aae362941a71257eca27cd116669cba9cacc9c52b1e1e3654528a2a64f750995a56a0a5b8a2cab6c8a5e0c2e37fb2aa6cfa2c6c28b972bc262f43)))))))
(br 100
(br 134
(br 67
(br 147
(k 7 11 0x13f131a9d9d3d09b5a87354e435f05aa4a8dc48a3b063aa98969e4c112152d84aca43a32c8bb2b35350c1e4b52d906a34d9630b2d6d4b3d14f4384da4988b550c2d4a5b4a6353318b997c596e75b131a9aed06173bfd1d314fd474b)
(k 8 12 0x1451fca324251a949f8eeb50a0d756a5ce8a60d6328f73b493f183c3d2e4251d212a76715360a7f4b96a343982967b2d0ff09b49610469bcdb3d52c30e6098d1b3f5a867a357307fb3863234319fd5bc3d4e435f2a6242792d59e28c52984a5a753e52c52c5c41828ea74b5385b163b0ad59f673b828d5a52d04a3851cc6972d0ca538a7b195b33cbb419975194b58c5372e1bd4b31a8c0e17773177533124272ea319d9c5690606f96a1397519d4dac514e5a582146314ff67988b485a94b3dcfd1cb08b5294b0b3ed216fa98cca5a7e6367968a3584b4831da6be1576908db4d7d4bb3a9e7f43))
(br 81
(k 8 11 0x29cb6a874b2a428aa74687729d8b210c1a869390cee307870d34b539732ec50d27219dc2ca5a98e96a72fcfc3689b22ea3d0c15283a3c9cea18624e6da29d53a2648110618cfe0f2991d5525f18651e86939b56a27484967b794e7713aa68b79dd061437d1e54d45d1e6d62cc40ca694092708b9bd1ea92bd6a0de29d36a96291d2e687db4909479694c909a4939fc20c549a6c2378d94dd151acf18a0df5317fb6d2e5a50c25f69a1e0cee51454e8a50e97098b8bb25a4f4bfd2ed34709e9b6d296b3e4ea5)
(br 60
(k 7 12 0x21ea588db285ad2e82a729652ecb270b2cf64e07746abc239273ba6ee67328e4254b25b4745eda08f4745ebe0a3a7a3ba6ecb7393a0c6cad20c598d2e5a5b55f07330e63afa9d47908b999f212d298d2e4f53052da61e4be7eb784b20c633f90f4b5616790929a1dc3d3f21e57e7f5927f2f0a24f8e621f614244253fc8d2cc7675385296b31a38a68c1c194167c3e2e5642b4a5b2cf64f43)
(k 8 12 0x2a41a51ad92125493a7513a4c5865644b56556cc4cfa1d1436a5a13b5f06f424a936d96d22d36b1524ed0e8aa5062983093fa8e297531568794b212cbc3c87435383f986a927cbc19ea5548549fd1a30d8a14aa915ec514a26d8b2d11a59ee62f7674948b61d7c1eca5548af6295e8e2643ba6c989472ee7e832964968ec32975393861aa447b144c93613fafd6d065154b61aa7272781dd362ed077319e4254b3f8c557c31d2d4e3168e3054552e4f5314b3f8435ecafa2c3153257a3862a8f3114a55a965d6bf5b93b0cbb21))))
(br 98
(k 8 15 0x84c74a6814b2be0e12a308795d469d5299f4519e15d1d0af5094e6d16d539ec4399e0ee7bb9a0c15e5a4b54d368790a7a6cb4f629c5320d9f5314d3d84cad46d98b0e428113a948d915d42c869628d87176530a3b59767f968872831708343cfc8d828e1f4b4e88dd2e434d07f518bea8d2118cbea1ee29d816d0ea39f84f0eea329641856c851951a1e9b2d368429715369618d77533d80db454398c43906af0bb4383bc84c243d0924e20cee2ed4543cb4da20c8d6ca8c87aea9791d2e325848a4a8c445472d0832c85dba9854be9b45a5a754a9f2ea8b9659f8a394f21a693b21e88a43711063ecfc20cc3909474d968a6c843ca0c52e8e93b0cf62426309fc74ca4746f23b4b478a74da8d9e23a848839090ccf1061071b25b212bd1c1ed8623b214188351c9c4754d51c5d4aa9)
(br 142
(br 82
(k 8 13 0x615271176c967a294748490d345468a5464287969834b52126c21e8a60e9259cb3d36435128f27b4894914306874a4677d22ea1a4f670d3a1d17a4d46969f1674394612f2cde425aaf9670a28a7d90d9c4fe9343468589b251931c2964519b250e8b492be57e8f214d821cb123823da41f69745cc9b423c3059e9fd0e97492bf2193a2ca2945848a995f6790843d2c43ebc57ce649c8741cfd6ad124a96abe678264fabb143484c623d46cf93945286630aec32c484a8e2e6d56727a24f3da186f1ec5f6197461ac423c6e20ca5a2e8f2ba8e8ea9)
(k 8 11 0x2a45ce8e2e67353cfc93a4a1fd0ac1106cf24222eea27eb4c9e8a28e53cfccfbc89fc8454a142a6d3250a733e4f45b39f46c896a8c4fccf51dd50a424a39285cd4f3f09f53b0428d52cfa2d0cb399e1472d15321a3cc44f5526c9315191712da3cc43051a54d9f0a1073f29a21cab609fc9fa8e4a21c4d86d0dc51a7e7f79054a16a23053f93d9c29e7e1fca760d0e8a9d0cea3c90d9c18d1b3f15190cc5022368f11faf12708f58a9c53a1ce649c5d99e8741cfda228e09bb9a96635397ca387d3683f9624a4af4729d172fcc4484c62144b6da8f5184798cb13eb3d52b5))
(br 146
(br 82
(k 8 14 0x26ca32a65c6b7270cfc9c5d61e9b0a3a889d15323e7c42d464e43d3631b882c65a5b43c276e24b64e46a8cb2106a110693d9e429f13654d430cfa1c3c5189ec3c47a8e4e1468f2853631b8858a8b532e3430b8a74a1cb5630f02bc3d3a49c3be254796a8cb210a21d3654e4ed7a84418c3d4ebe28b5393d9e428b05456b3dce8830a790d7c506c633ea727b38879695acf484a1c46d6a84ac686d112142486678a2c6d212369095e8e4b4baada28d6796ac43eadb2114630cfa1066191ece33d47a1cf64e30ca32a66191e51461da6ce21f4d30769a1cf62ea9)
(k 7 11 0x1537520cba8a957947afb0446b3c4e8c1548486be8d2b66099e9fc9c6099ea9b39f42f8cf45c68a1ece167b8d14b3a4e84a2f690c63cc3cfa29ccf10e2283fa1cb1ae952c123d0c6093f4589d19e854082bb3d52a114656e4e33c23296e751e27e4fcbb270c654d9e8db3c85022344688d6791c9f8c6a987b33d068f058c6ed221d9f4368828cea8327e7b2ea18cb13eb3d52b5))
(k 8 11 0xa0c9e626d162c11933ca3228c7987d949e9462367928eeaa914798843d7ece2c5952827510ea3d36ea4f5191674f64f0f131a38a9b3c86ca851462cf5390887d9e8614bbcd1d438c816353c088731c6d0f93d148da425c94349cae2435f28e53a6c1e5b236a1f430da8494987c9d16a50a3e751e33c8db38c354d51989451fc286a58d96230c59c828390890cc4af472221e498c3e7a5891943d472708d26cc651a9d52b5)))))
(br 102
(br 85
(br 140
(k 8 13 0x12954a8450c944891a478a3aa542053c6e4a8d36d34508c7b185a91a8323c0752350779a3aa45a942a1b1cbe10c147834788308ea0f0620ca1b997c52ca3c1a3ef347091284e611a93c7686a736cfc30d1e2a51150829e3a750c9c764e8bd14c690a58c9686c123a4b56a0c1cfd1b36a368a444369428d92888c94086832f911474752c51f470433274747817e4b112d6bdc746e31fbf0a2dae3b970852d63a5051da2e7c8e7f9389f32661925a3a3e2e1fc588fe9102ec94853fa758e11da2a14b516a4750a2c4752d4588b18ea140b8529a2c4504da8da2db42348e236da11a47b984691c5f0e95f0be4fc8e6d5081b5628ec9c58a3b752cc954eb3)
(br 160
(k 8 12 0x3398f6330c5494e30cfe20c8d14346a9c29e1e7f36d340c75497e8e20c5494f1d07163892a0d52a1008e811d5074754c36e60445076f63aa527b1cfc18f43218731a28d10f41aa6b6236a5b0c29683549422a61b7350e8e03651a47b44c7631a286a9b4353a94b5ac6b39092388ea142a63a8491f2e016d1f1b4688f54d6e2e08354d6c10a712ce5f4e885509fd8e64c54a8a3ac6c64e37270c6468179851e49cfe851720bf1b8b93f4b48eb11523fb1e8e1fc42a34468fe0eb0a236799ea44478528b4c721522710e61c51e1e49d3f8431253cd843cac51ad10e2468853fa854eb3)
(br 150
(k 7 11 0xc72a488a3b5118e31d6f0c751d1d521cc53d8cf73f24e28b1da187f2d214533d2d874728a18cc33fc9d52c119311dcb99392993084c772e47b99fe4e2c48ea758e444494fe1e51ab153acc2e3615498e31d65b78639e4d91061ec811023d9851ea9a3846acd4ea5)
(k 8 14 0x1111024a552c322e9087f0ca3aaa459d1748423c8653c6eca4851ba2a34db4d11a234da129868aed1e3a75ba88314227d1a6d2c60c28328c53d0cbe24f110433094e8d2c4da6515246ac650c86dd4639468314f1d2f84764f6923a8d369d6ca25f0d0a8dcca3a394f1d5acfc13a48b454e24e7f29c368fe5a6ca45d27a290e8623a7503ea35521fd3f4561b04b7823ca29d6cb2722e11f6593b0eb62a247cfca88bc97e4f731520cf27b9b0c4348f93a8e8e08d33b4446c8f68847b44c74353a943068357c5370743218fe57c2f2a4af9535b8b8adaa58e11110aa2a4ab159d6e4e1a26312728a58e4e8daeacc588c6a4b6552d0d4f0f))))
(br 82
(br 135
(k 7 11 0xa2a9b671675f169b296931e9b4313e18c4a51a9f3ba2e63b143b98e22f671413198f4311a41b14876f22e45f0631d27cb95c24e9f418c52772724e31c88acb270d9ed675b0e65ccc50ee29a553d97346cc68d5983baccb4969a08b4d9cb3a698e86a7)
(k 8 12 0x2cd6347166a708763939a290929e1a71057166a78d84e6d2a2ac408e8b61d2e2e8d102244c320d3e1cd8ec52865c4b8a1a88d1c63966a7938c71b2816294d1853169ad90a6af81cd1ca7a690f1d1460816294db3111526c8c521cc39835f8e8d9053d9f0f5f0816cb169b2146cb492a1a2a4b9a8f1d0f254c367e0854788959a34b7aa63658d532f25151db4d1c4e566a7938b8aa42a58730e2a6e35f2394741cfc6c9538524e23453c9ca6a283645923873271c4a9b8da65a11b96d948ba1b410f611ea925f0d31cfc4e62e59e3a5c52f8686722e93abe8b690f64788bd150d61d6e96b5))
(br 88
(k 8 13 0x444c50a0e7d66315431279dacc3695d488cee627e6093b4b5395991c488da33af94314128f7145f3eb32dc94315660eab3286ad8a915b93a1567659e96556ca1b04b893d9496f2835b8bace4b0f0b362a7e46c2cc8f8715d939a221e7f7313fa183b93f5394c4fd4e6d59d7e4a13bb9acca38acdce763462e6d14687a282b7171c851c5cdb25152ad81de2e53d7c478f32759cf61e2a451cfc30d52c105cd5f9fa9ca64ecb298592d7e7ab396a342be8a4287f2428d92846a3273116c30e62328b619eeb614e73296a39f91b24f0f051afcb49d93e45d2942d141febe1e47f14e94a368249c3fd7e1e2b74156425b3bcfdc44ec53d7c8f3f4a6332559a846188babe96286af2428ecb4b6494af0af399867bad821ee611968a9ebe7328e7eb5)
(k 8 13 0x1970f649512832122350ab316631e22474a6abc2983f94f6749ec242acc8ea22c146cb428eb9c464a222b35084951210d834314731b0645c51e9b872d89d91c224da29ca66313b9395b8b9dee6b34691d18e08e8da3d3431462ae6227b0b9929b4a7f25a1a242388edc64eb341c64a19275996728cb39494d28c24f5b92893a058ab388889304a18b96294908f40982c58ba4e535273f8910793be7cb3a778553acd1b0f2125a8b543c8620c20d530f2d4fe1527f28211c599fed20f74badad4ee2cc8e8afa343aa0c21f71cbda566609fd5b938514c5add2c56e96b50b330706adc64534ae3044facedf0f8b88d464a2921a68893074659094e95718cd84a6888d354150979316320f75b5ad2e8ec3))))
(br 98
(br 135
(k 8 12 0x8314ecf24e33e2ec3081d38a7a19070d0834f8212b33c98c59a7d4e20c10d849e4e6a563cbc29cc64b6be9d87729c4f94e63a64618b33b8b3538b363a969a1674594c8436911234099b9d9ca241cc48b841a647f3bacd3e15c30615343b385cde2a4af170c6a76797126467c9c5c9224c54d549670a0d9ea2a5c361224484aa68b1701a532431226f1313b95cf2c752a8c2e254abb65a1a8230252566c10f2524afac6508b33cdd55b090f216f3c96b75988a9079a0c259f5d9a89f1dcc72d42a4b3849093696b5d0d28c8c7848a350ab436a368a2cc2cf2e93885638c30de844f837accee19f679398e4f18e28cda28d4a60837b1ca759e1e5ab1)
(br 140
(k 7 12 0x14709d54d6c93a5e26642b3043d34a310ec1011ca7c3d364251acd1a4448b93f56e8f4d077a59ec05d4eae546b341a7c40892b0eba2b55d51488cb47b9f8539cd8211e1ecda0ee9156c952d12213f36d170e8d59ac42b693d1d862c44da4ec308f9394ea3549730f35f16257e420b1486be8f53d1c486be4850727598baac458d151d0a5d766a8ec262ecf)
(k 8 12 0x26219eadba8ad2762f0913f46ea3251520da9f8d8c328e2f451594bca3a289f33c679d49928aa586197a96130d22e97a4e2c68728d9e46d3f58890d1460c7490886c9e62c315288921a281f546a98eb3e96b504ca8d2198854a3ca3093dc58643a659e1363d8c367aa5624341cd8e14b4b20d3e8718631c84a1c15a53409e43050e364299e5021e47363d354b210a967a8c263692e6ca4f8872146d0569e50ea563ac5420af4729c8eac45383c8b636b3c0b6c11066d5ca7d0e14c6d58d9c4c8b92650e304a586d2c5c8d928e16653c39827952821d829f151a3899b3ace3a26430ea53ca045c9462e50e9fa6c851b2d)))
(br 96
(k 8 13 0x14314a4fb0c1e54e29c43a192161c34a998e30e2e31c558d798d9ed18e9430a651c9d0f2a731a9490b0e1ab528e085a2ac64e24ec0c941fd62b35585990e8d1561b48e74c5f1dd66b110e21c63ac55607f55ac5671d56894a3463ac458cd458863d0cb39fc756b191865691a50cc3a58a731e5e589210752be8d56829e872f529e4ac973212ad9a89db884695a8b619835149ad0d66b1929650a5b2852d94874313e264b3638a19e54f2f2524a52761c861b0f06d52a325a91116aa586853a94133454696a6307119e8d528a527d0d14ab531863aace767439450a38e69b2d45da36a611acf07967d1d862342a6bf25a6a94214366cea54684cacd6b1d9088507d42aaca18a946a940f33587893d0c9f1273facd5650c7d24e3bacd1aad14ea18a739ad5632d)
(br 104
(br 90
(k 8 13 0x11b43c49e82135a0dd61e7923b210b794eb3a0a1b690f6040b1ec67b4180dcfe8d1254d53d3cc5c2468240b1d675b059cbe824a421d473a94f41868c714b05d219137341967470b32e87343a9e3b3f047a6a73ad91d14e23b1921d0e7eb114ea38a19671b9e91b2730d978b4a727350d620834782a67a5d59a1b5b87887060e8e838ecfc1d61b5ba5a9446a42588b18ca8222faf22327048dd7270f9a8083b1d9d3f43d061a2c51922e24e8f484872ce15f2743ebcc64fd2108f93ace8741d2e3acf)
(k 8 11 0x29a5d19e5291e51c90b3ece8319e4e8a7122cf52d0ca6836d345a53ab2cfc369474ea950653453a96870d0a8c6e7a978b34e55a29458a9a9fa763a29c4da74a928624a790fe87b1ce61b4129a16345163259f93f29a58c94cf109588b1163736bc27556235625f92acd5b192862ac58c5cc75982a566b3815d5341a1da453cbd211432ce7a0a736acd1ab15281e62e538a74a49e93da1e4c4f62e63d6d56b32864c9351e52146b3cb48a7978a94252990a961b0f))
(k 8 14 0x4f86328d9e8d26a9905c687410da2634ba49e63628741878c4abf6515fb2a6e42a50a0c6c61c441768f2107d4c622a35488f1e4a32965b61ead88f33d46810c387a5e2628ba945d632cf51aa66ab51455284fab493a954630c9f99ead8c8a1a324c5419e97418e8e3fa8c14f3fa18a79893f25a9fd0d3163ab451d4631c51d53219692131c45d9e1749ea8e8ea9a5a955623ca30ab28e7e8126211ab4a62594ab9f98cc3a5a5e4c43bcfc419872d909310c645d568913fa594796a948b9274fc9394f2db6893cb6a6cf51aa56b1d07511e999892724f7324ec3534ad94d16d2fe0ca3a394353cfc4c9478e834a154524e50cd53a14e6d5acc5562344c4cf51ad430d6a14f6746cd65a0f2a10c398ad44685467ab2a350b4d25e5d4f20f28d3d83ca66621511e51b3d67cd61f0d)))))))
(br 110
(br 132
(br 103
(br 81
(k 7 10 0x675315a62d042a95b1d0811d4c61d46653c3505b30a236d8e84e6a2a2d4c4c9025453d3ad072e5141d4b61d467412961f475198a926d4b5ccb71db3a9c2c31da58c3ac91d2ac7f9e85383aa9c434130c297264954b1fea65ecbd22d8657a8cdc0fec31571db18bd166aad045e9531db9817a5961cdc83a98c32ae7a32652ee7190c315e1e419fc2faaecb27)
(k 8 12 0x54d445ec4448936d109111d4891da3550c39388322d3654a8481aa649d7a40d53311035790354b1449eca2cb29b3893a96625456515329628b2b665a2b41ed0681abc1dd0322d4ac3aa92912d59850ce61a56eaa2ccc92f6ca7516596a52850a92cd32122b329d7a1fe52c5ac84cacc2a54a4c4a1629a43255b8bd4c4a511aea92294c55eb0c3db2e3642ccee53c3ece31462d6e2e152a510620eb63faf64f659e9e491a063153dcb8a998c3455e8393854527a588b52ebf53093b455e83047522afa8c0ece87))
(br 108
(br 82
(k 8 11 0xc1c5c2555619a4a9cc795688b10f398f2adb3a9c12b439e94318c3368355474668ab31d94504b0d54a1b1855cee873d538256ab1127b65adc9c30d5131eaa57ece31e86b781dc67619e463a56b61499eb1c2ac9963a554e9b0cd5783ca9c10ece123712654e778183d9e44a4f266a9c378aea3638cd0892ba8c449753e5bca124419c751a875b094229d236514e4c6de33b452e8a34cd04a595114fa5b3861166ea306539843995f6f969310d23089918f5fccd840f72ac0b0a899ec452ac5)
(br 100
(k 8 12 0x253370c34fb5c3154e5153e3161a314629b67a5d206122c55795a7918a26cc5b38ac9dc9f6b91910ac515ad749c8c98a0c7372b5af832b84f93a0ea710a8b14a2774cb0c27e52ad3f8772054ea31593b89bab3514f49be0cae2648b0c63ad95513f9821fd31262710ff6f13626d3f5b568832de2f3064322e6b9bd56465515544cb149f86daa82c90481244c627c5b9527a2af2e9f81fd514f6c67b07f48a7cc65d15f1f898a22412441eec6cbb04c6444174e69155d954e95)
(k 8 12 0x5541363f90d32950d2215324a818d327f132852eb141194298aa72e8994452ac11065083fa56828e8aa8229768b4394ab4a185185731a652a47416f31c5ea7116291d18b295bc41a475b2869b8a39395ceaaf13d11245b349512a628254eec512a62cdcaf8322f6f0ac9c53213e4ab16235b5790d0eac5088cfd8b672b228b5c4086646488a52c59b89925288a322651162cdd27cb95c264a8c8dae9383cd642253240c389129f629466e7f51b0caa89555420e528ed0d8e1324fa241c49b4ca04956b86684dd05114ab1c668994452ad7b79190cd33b0c2ab1193a0c88a32255362f0c735e5e21aaaa74996694113693c452a43ad894c344759b5521a27c8eb36aa446cb271291765e1d4264eb5566b1cfe10b6528745050a7d0b3d08e9329f42b34509414c8556069b88a554eab)))
(br 98
(br 173
(k 8 13 0x14248c44348794cacc2842cebac1668ba224a13a8b34a4335065984320cb3a0d74c34c853954c30304ba55297310b2c34ad543fa1e21c3aa55233d88a7c274918689d244ee17491906874f88703ca44a27740c1554894d0e9f058cf67f13e91aa8146cb313ca554e29c9f24a4ac0c48a8a8354b249e89d19ed222e951224ea1e8a27e1e22f6548d030f6b36384912b451664fc3c379364fb1c862cc24da42bd2a43d1491c3c255324f90ec72b8077166e6571ece69903c94c506de339cd2aa10ee398f213e5312a7343a454ea50a1928a72221527f216629f9e81dd32b303995d32a73c8b303067350b1caea704c942373f9314286394d229f4a816d23298573991b2fb89029e267aa795d06a10b6919069f15939a9d0ebd)
(br 158
(br 83
(k 7 11 0x11d28421e22912524a9411d6ba991114a9490615cc7b638f2954c829a1c61455193b79a9c2dd6229548a9423a5110430b4930c4412cc36104fc3cee54c8f314c8193249e4e69504e7f07551a1d42bd06352eba21c7f5e83c98c1dc7f4ca8d5218c21c91319fc8ed142c263b2c3c2a6732b8989049131a8d2ac9)
(k 8 13 0x448898ea9451af454b2428d922a48ea554a7112f64ab22a4670549dd46d731e3b5112a20d32146952f451b0d1311044a963a2a57a2a59214ac730f171524752b373895930f1d1616ba6ec9a884aa8c5197a28cc752a245ccc351a6622146272a68d937c4e4d4256454c74c9061a1512648c724ea34cd0412b2d518c72e661a5aa34c9732beb5b275144c44307430bdb9dacc3a6f53c9a872e570ce625874f8529868319341a7c6fcb89143c43d0661a5498d14ee0de12b934da949f6389f6b8a9a7c87854f2731a2c5cd732e529934fb1cae2f44a8833b9978b98ea514a57b249894a18e7959a642568a27d8ea921dbc418d7518994a43aacd3e0d74a98c889744e821d7c754ab245652a0ee38a7c9528a64b361830cee43a8c4c4ba063489252a9f13e1dd4627131186954f946432cd7a7f))
(br 148
(k 8 14 0x14119351951a1a8b594bc389450775993f0f21ec7978c31829f6693731c61b5c30cee714454608951cdc29532c725e35ca5cdd461474b214a5d76c208951a9454b5d37a89c5110c34f88727d8ea12be0c4bcf231d9a0b38798e7918631d3ecd21830e97170b39799ac72bdbc518d5a64b3618b3141668cd3baa487906439ae13214512c39ba8d3e28d11146a15e9fc3c94214b91a1c05131a64b4b06bacd4f8a5a5e88a641e50ea15e8790b60c69f3fa1c5e89954a8d92a7)
(br 178
(k 8 12 0x1825d22eb88b89534ad9d2f98c445192214648dc51788b0c508a9baa5e31c28cee8b89f63a2416d0f8b8a115d51a258e57c18c722e63a244a99a26c9f638bc3354b8b844a1d8e57b7818e7539a5458429a7d0e21c1cec2494452a9153a945753e1e4a3548598691253e95018c929f4a9fd220794383ca1d4657029c950e519fc1cd2a0767943a9d42bd071a28a36b89f21e6b90ede0bdcba8ca185ed0eb32713e30c4a9538351b5cae274388d728a542452a4392721d46bd13635d46a93f82a5362630d489e448a8c3695d2cebacc61a5ea1c1e66228431a44978f361248a32a4ba28d0f88a554ec9)
(br 83
(k 7 9 0x910551d523110919661fcbea44c741aea644452a18ecd1e42ca7532222951114a83a94d3e8748a9412f51a1d4251491a1eaecbc9f14643c7532bd04ce5cfe3c8911648eaf50e18c3faa443af5460914fc45411335d0ab1d1420c65548d152ac9)
(k 8 13 0x29499185a0e7c51a2210a48d32a36185c55d4c952a32aaa2a56837532aaf97f0b99463327a1a8a0c3b9886a56a6a39bd64519ae147539bcbc0eea35e82a54677648a30991468963a946bb263a5150f051564eea3618c70eea34f85b28c2a53e2bec351b5c4c8c9578c34f8a98fd7312a42e24a9892d4ca212a81edeb2c351cdc1124cc754a142871455095d4ca8d7ac72be0c43cee6b89f6384d97a20d3ec7178d710e25ea15e8a94fb1caf6f05f6ba995489b13e4da8d9204fdc6225113e27d0a1c4aaa3a514ab240e23ba7c2e8c69528a643aacd862cc24428a22938dc264a21af5344522634a848cc69143a7c4c4a230c50986579b8c3137a9e5e4e184a143a8d7a7f))))))
(br 148
(k 8 14 0x31c8798e793344ca8c569668798e2a59a31ccd17dbc31d4a3c92f30d361070f19a5989941b1d535b0f20c3c1a654632f4518e71a18c75495c4bd5a548919074328a4c906a94f8b4d3c8724acd132afcdd5615f51b5c928a3446ab37619fca18812f4a55489b14a4f8a33e9aea91458b88e933456b85d28c4f9547523aa563d0c1af43388a1a94a19ae9f5495f0628426d424f686c728661b5c1af439e8a52f4f22a59a4328629441a7d5257b78639869b08628506a9ad9436745517a4f52f55c944954227d11aacdc52e8658c43d0d7a07751965876717aaa8a3a2b5cfe89282b2866a59565a4b624687a28a0a3ac951842a6453d56a5c744f8854c8a7aad4b8ed0c9293db2925595563d95550ca38ed7cfe2d2ab52c52cf46493e792be2da1c86a8d362b45513da5d0d2314628e8a21e7928e4ac90f22147d51af552a7)
(br 83
(k 8 13 0x133411934ab4468acc505221924aa47222b30f57da2470c99885ea55a22b30f5984ad7cb2a5f0f23d9c6490f5eb5c1d566649034c5552cd5643cab0f243a7d1d5e88eaf54b0c7d9d3e0c6bd17b9797c3c2df9797aae8647423a7368aac398c68eaf6be7f28254da2476a2153afa94c9988991a2a501d479318e79768b26861cd310c76715555c0c558c91923252b9114a43d5f64b472e0634cab4a521ec9b3d0c8e099a1aac2b52ac96ba6c8ea625083453e5e98c4745698c8f55282a1b18952f54617ab997355d6431ae631c21a55574117a27cb29a61e58c39ac77f55cee8612255a76a5142bd2b21ed2a254c69959c9c4c8494f250d3135d2a630d74aa8d9225f0318c6b8c781925319e450a8d7aa9)
(k 7 10 0x146156413f981216ab410f24c549489a1625a2624318a338a922295299a0a949b8d2555490ea95a88256aaab4dc441a29895e2e09161d6e4e514a35bc459a24ad6d362550f548888d728a54256625095968ab4ab10631aa4fec9))))))
(br 136
(br 108
(br 81
(br 129
(k 7 12 0x35ecd59c30ece791868b2ca15586d9736ac8fa4d430cbf316bede9d13a9ece4296da4193120c58db6ea4d4712de3ea370e59cc34587731ca74ed744fa8e6794f3f30a29495326aa2c4fa2ac9bb0e1a1323aac4288a53187f9bb0dae18e1be8e32f932ba94a3813cdcfe2bb0d8b51)
(k 8 14 0x20c419fcaa99d12b553e8b1d461b37162a715f0fe43b1815f31d8c8695a8916d709d10d56c71876b8ab0c62fb5e8e31461c341f471a898b671393bb5c55b1c6bd1c86678b153cfc26e99618c3408a51aec307529ac5164dc22457b78fed7326113370c5c9e5cae225af474f99719e3f861c34228a5cbb14af3700aea562b270630c4dd867fb39dca70775296a18d3761956d74a80ea5b44a942a8e2ab63cb42893554d4d9690da5ab229c721fca72b2cf2987f29c586cea5c34256aa254fa39173d68c52e70daca9653a894b56429d2a3917b0be53dceb2a594e8f27))
(br 97
(k 8 13 0x93a2e07acd40a643fa8e264cf938778ba546b8f20fe994aa6c3c82b9cd2a0ce3b9e41dc86954d9472049d0254c747218839e89bb89e53e12a2c954106794aa6c25a794daa25544ab5c4dcc66b3d45a941e6ce2659a3361a28e21d9c2e8f3510c5468fa41b353e4c42b9e44c94acd4586f22c9b916273373796411724d6c863789fd1cc69f28e1171717877034d664e4767a0d2aaf13e4dcd79796f20c590b54c92249d4741c359a5540df3751c8e0e737165acc9e1a245af51334578f665e8e1bc861634191d9f674aaac3b8772ceab8184ca6c3d95137aad2a22e952da4c5559a9b4626b64d6aa22f3598cf516b1)
(br 129
(k 8 11 0x254205223353a9f0f2b513598989b386bcf4989ae28f3135cda750770ded7b7a653635c35e6a994fac43154a294c51e426a5962b353e0a69eb14c909d628c55299371318952a29a8cd62a943c84893ac566811ccd4eb14c69fa681fd3e95087cc53e2c5af351754a8274c69f66b153267a9c14a26f264928e11c6d639d43993a57d23514a852cf78716f4ab1c2fa7f479887f0ff3712aa7137132a766d444fc755452a4d42553f5166d1e1a65c66b1c4aaaa1b53db78a399c7fafa3408f6f58833d1c0f6c733a9d2a9b0a7668aad1ca719a674092f14ab7b358e1ccb78e42c48d1c48f3d4ad46ceab)
(br 65
(k 7 12 0xb509b3c8d122c5bc372ce6711c7e31a554a51c3162e2f24f634f84b4cf3512b270d28ee0d9eaf26219cc718e31c9aa7ec6470c7c1927ad8c718f4ba3c359a49caae5c9894ba3b1c33819d1a4363e0c46a1a11caad6e4e15b4699c6feb727b3d8d2aab)
(br 57
(k 8 13 0xb126e307370b19bcb52721abc4a9ae06f33e674ab5ede19c2ce674ace42bd2b270ac88d33a567296e0c8611cc7224feab05124e990991633949c9ea739f23d7c2a992265630f3d8b531408ec54ab24c623295132489624652b3907b4acb4546ce25423d9d632755a9c1ec968aac54a95e1375795c628f618b714f4c6a7528954c424f934a95cb783ad7cd13fa6c2ba2c25532a758d4c5286f58893936c70914ab143d89698d8ac912a4cac54e0674aa9d1704329d2ad719a588c735c6710c4646ba6cf6a74acb459d4e58c9d5773)
(k 8 13 0x2543a8ee45abc4d85465b4d4ed4e49c256aa8d12ac557a9408b96cd6aa6b89ba2e7649e2eb110d3aa6a14a7553453ced17968cd4ed1793a7c1bc1dd2b375bc3c9414ab3d5e3344888667a55564fc6b98b3d13e14a8b4355e2956a7904709da6c3d3e14a469ec52e1a7f55b34b395f52c8e11a67559354be1e0994f88d4bc0ba50c54fa5f7115e43d8a53a893514a23d54d7052236c2c59e8af95f5526ec8a330d156d72be324528cb16ca9553849cf64b58a9514b3cabc136994a82da558a24f930c58bdbc4dc3cd2f2693d1d5e9f04fa758a30e9b9543364f8d2366f57a96a663))))))
(br 103
(br 90
(k 8 14 0x832047b4e9e44194a40d4e870afaa8fa818af41a544e5291fea218652ce429673299a830e9651da4b18c3b3ce42e7753c973b4859e2441b0eb6504c3a88d1b2d664e2558aa1008f59599ec3f89aa4f630815ed2d065755ec33c853c0d0e0d249eba226a3590694e98a0f62e8c75959c641ecc3288b1d951934ce52a911664a8438aea3a082544a2cf23478e84dc9658c11c238ad7b4b419e42a31d1e84f08f6341a54a361a6421e8e464c55389526e7712aab618872043f8552be4b43af546b1)
(br 78
(k 8 14 0xc327ab31258ccfc9e8b1a3a6a51e330313d588ce06d4dac4b3a32b38b94f0f346162b312a14ca49b562c3ad852eb6b38b3e2562c30bdd24fb631662cc6e146ab2cca373b2c9c2cd021f592206af0598cd22952062651928895314509d6b2a3a08b4d8cb32b24ac3c5ee8e1fecf033d81ed2224502951595ce4ea361843d428b142a32cf0312a9287f3eacd6351186324b15f434d34818afa1ecdd7562a09d428eba9ea96ea45c40da3310fa122515990398d7493936a51563a87fd88b3abf5dbd8b30d258b0e1e95b2887cdc1d6a2624c39b9fc589869b0b3d944ad6d8659559b1c9eaa18640d62552de49cfaa39ace44d67212a62d6502164b29e4ea5044187f51b0d3243c2b8c5a0a8d921428b0ff030f61642cd54feb31272b8b3a968b43a8d632d)
(k 8 12 0x2cc34e24648a350898a85676510e26f834588b5996781ac45283ecd4a55889b4d4256cb2750b0c5089b58881ac458da55e28444966b13f9732c6256e765061d966e5707d165628713228463b68b19ca9d4616664d942590626d42c320621e554589b4654616f3ad943ecd451967553fac4f32d29a1862daa8b3ac66a2bf554d6de12a52e267a2c42cd62750fe64834b0cb358a5438861d9e4ea5b287b24f1d11d2ad0f4a97a830c54a9278e962a31420f28328d7a1559ccdcb3ae62ceacec6c7274ab0c628c5cb9590bf4ba38b12ac2971215fb52acaea1e2daa9c458946c5b3c0c5889ca337528c4dca7d8cf4a25d4a32c4fa3149d879289d4baaba95acacea291)))
(br 98
(br 150
(k 8 15 0xa5ac4528812544092ac12da45eb26d58a24185464a9690c630f020ff6798a8cdac918e4a861a642c92ac951858d2a99087b1ac56a20487132224a643ac5822c51914613e7f13e4aa8f3e1853f9469fb4851a958e9966d440bdc09b56202f72f8136ac6b2254bd08a15330d46a52d52b994c8c4a9654f3e87843a8c5e8b6da116626d64cf4648cd8e8cd192a34f9531bca9dcca8969a9e1d62264588c9d546493e6340cc32ccfe2644930a64a3222712610870a27f4c9938151e7c3190613a995185b4da60e2493adb592b31958e3416a83ac95910e53d9d462ccb5087449b5624641465b4fa659b692281bfc9a8ea6b6aea40ca0a8ebe40cb323226566a3c3e7ca9899518449b5872b35358e34419032cd6204c9fcb69f6684fa1ca51124c9f427d32cd51da72e224c11033f93a51a658f47)
(br 102
(k 8 14 0x39a9caf0815a421d4e29eb623687a39641cd4e69a4a440774898c81a1e8d9cd4e0a277057a88a4cf6df7351d4699028accfe2bd4212a3ba8d32c30da338419b55e14e6714e29a9d49d3f2cd6430c9fd1c8104086eb61ee8ea52c8a721ea7a7431cfcd349075a898629e8f194890f54c4dd7393a1eb30b5d6d47a6c0d820eea321e14b31d1e06a74ca7c13db79d49aa7a998191722e910913bced661223facca3a8c4cc0d3eb1)
(k 8 16 0x10e1449f07f4fb0d469908706528a8d3e0faa74ab241d52a4f89f5183797aa3638b121c5e8bd2644a30e7e2f4c4aaab11f8c310ebd2aab12cec45890f8d43eb665d7f4fc2998e589470313e8d84f966f627d8e0f6378ce535886ba7c6f518bc4f8834386e8e0c69f21c27cbd4aacc30cb3aaac4fe12487264a48631dc811d63218d0e9f13e0c65111d319552ac920627c439640fc872ca3281c687327c29aceeab153a44465514a89550846c8eab3514a9fc248419cea2774c84fed24cc0c4c91918699a8a5562b521e8189e52c634394b24e81d641029151e920a459d6e324cdd4a98408ea915989981d452a52c8bc6c2b35593a7e73029d3351c68724fc2be91bac9ca64fd350912cd548dd1c8bd94dab30534d8af14f831b4ea4cc0d62c1)))
(br 88
(br 168
(br 89
(k 6 9 0x24e4682cce49dc64a691232cd19a29d2215ce21e5290f294a7c508a7553f9f4ae97a13b1927c6a13a591e53b0fe9f3a8baa449d4ad6456492182a78782666e7715cb4d1ce25543a9e4ff2d)
(br 170
(k 7 11 0xb516aa709cad5560b53d9fd4e951222853d87a2c53848b24bad252b7307d4e84c9e65ab184b68e15e6e53272468e3870559687d4e9ff0613a7f13a48dcc488389653b934f848954b5060e72792a96a615ea8c13aa19485aaad2a01fcfa91a48a4a4672552d57ac3)
(k 8 12 0x15c81947472524698352d36a707f28d3e28d03a38a31221fd3f03538e496a764f88191c57a394c3fa8e13e7f8187925a40cff470b2a751a1c2f54e2bec6618bda56062bc873e8af24a390fe4960629c7f51a1cb219ca727e391468707211aa75ec7f4396487aa6618b4a1d3d8191ede10e7f0ee1fd0e7d4fd9c2966a17b2533b359692552494a924a66a8b2553a10f6f0b7b0b352bf252ca2c3fa7d9a1271fce6a70aaa32556aa10ea43887c4887b78b79d45aede87408ab07e2643fa1d8207f2df1943912735aa9d7a1870f0fe4fd3691139b7b1261ad52a096af6793f89948c0c8c8e23fa8d3ed7)))
(br 163
(k 8 11 0xaab04b4cd40ae33a2e9645c6755b0caaa2eb3136576333f028d6b69988a332ec3aa82f95f2acfec133567271354c9a326335b489b46535609594645bebf3d4d59a335353124facc3693519b19c3843b36bed7036aacafa1f129ed9ebb033125963230c8cc0c1b48b4da32a31592bf8914797aa95f27c5ead4acc94c0993ac95fc4d54f27fcf95906db6a6cc4955acc9c35c40cc6cb19c68819e40f2a5b6a6cc8aaa16a52d54f3350815296a1935593f238bdbae1c2f6eb73aac9c1d4b56b8b598c66d32d)
(k 8 10 0x2ac608fe5ab0caaacc16340d7ed22d4a316b19aecfc8c8aea96995266a5a5430f0b5c28264af46db4519633f9a22fbbdaed7eaa57cb39aea32cc6ba2ec39ace446d9a33e7f28e720fe51ce4594fe51cb5362cc9f8b387b34b795db2959246ab39131b7881ad6ba45ca340e721af6f12aa796a6c668d7ae8b7b34258a73dd761e163aad64c3a62255af6f9c9952ba4c6de574bdc49e498d565a7faf8bab344c6de1325febf0f94d766b3d)))
(br 83
(k 8 13 0xc912d4ddc496af4b48b897a7da596911d264ff512d3359685a587a5af64e6305cd934fd64f224e96e7cc74a84b49f9b6328daacb4a7e5ce4e49c93da7269f66acc9685ecb592a3156968ab60859942cd4682651a910ea7f19a488ab4d8cd52c66aacfec718264975123553a94b69a881fd5654692c713221acdd08c1b28c1a6595a8da66a3244a8ab5ad649a8ab5a9352d61b4b0fe264b4c761a4d53ecd8cc0c436322accd4bcfe3345599f9c9fcafad45c4f266c3cc604cc3cf32f14a4fb35662d4c951ca4689391932d989ae0b33cce44c8a550b351a12b2d54ca302f6df539ca5a7f1669f99a2df532a656567899ca36be5545ab5c6493a12a99668a51ae598c561525228d1610d6aa27d66325ae254bd509fea22a2a1035d31ccdbd8e990cd19d8e5ac6ca8a524cc3e6b3d)
(k 8 13 0x1551ae50a94558c649586c1051a65ae26d42b52a24374a4bcc35a8c191b5f546ca1475f1469b4664a18643d2ca88c7aecbc59b363643426e8be0e1aa5594192a32ab12619a259ebb550cd2a8a151cd67231c2b299599e430c46a9566cd0fe15e6e63a8e1e0ff3906341a64c907f4a93264ea45653271041b1c819fd562956ad10afce4564f299389394d5a2564c90794c9c452a6ad123d5425586344468d2c725556a11922ac7faf894d766b3122e0a27f296be1fd5918e61a842b35d38a66a2237179aace7a9d))))))
(br 140
(br 98
(br 88
(k 8 13 0x811cc96a1c45eb67716a6698245175ae89f6089910e9f66df421d3225a5944fd6e8ba1504548c12a74227d44ee50427f0f5113260e854f970cd146a29388728f03151b8c3eba45c59cec6bc8c87a281b67643d9428d0e19b47546e29996843a1e81d74304da43d144ccb49a544524b098351c3d742a303c1860e86b3450acb041bd0983c3cb4436b093d642458365ba95917148d96d209a812077120759a894b46d0f28e879874dd4781da66a263652b218251b2c9cb28da2a39d596e30f0752656a2659a1235f60c0eba51c4dd944ca6acd09293201d0860d376527d665a792eaaea8a13ed730f6f05ceea92a466ecf06727c3994687c3a9ea2091cad449da5f69137b8dd429697b62912d6835d2faa0893e6d37acd16b618292f54619666906721d4f87a3cfcb49955a64a2d6ba123a8e0e8a52e3619b5d2baa8dc61f29)
(br 100
(k 7 14 0x2055115e29e7e910298c6915395f4b1514886f11c77548a3c0d3f1524e922630695489f9a5224c54d4ed642a4ba4cdd54e9529a0d99f9dc8dae853af66ccfd0fa8cbc4b6065489d25a5677e224771129f25586979546c9a535d531d28a4e95261a8854a8e2a4d99f90682114aecbc2a6a37513a4392a410a7ae952215b21165a51988cf0e64388d3193aa713aa8959938a79fd1d22a3)
(k 8 13 0x893a90419b514694d50512512441a50a2352a141469440a234d351a9166a9c4d82348966a7c46a555e1448912aa18a28d0952b9273fa8e7551b0c34902187a89442892fc3a149f891669a4814f83ba8d7aa911229a43d452a164a3a548192b354a4ea0532cd229521d022078712a0634eb0f5d51d9ab346b04544ee1dd060c3cdd474a9fc2469393ea277519514bd660854a89106e9d4381a6ba4304ed46baa398d9aa710620e1e0b27b1dc8366aa44c67e4fd2da3866922a91223a8953f8eec3a8a8d3e03ba62c3476a2a2a144f8d2a9051a0ea2915e88ed44910a8b0d6a091a0d45477506f518811033d92761cc4aea44f359136538c351d2d9e99)))
(br 103
(br 89
(k 7 9 0x995942a61e96cd430c2f8e27b4cad45456a2a31d13b5954a5417d6a8e8af2451a14e5f54a8c26e939fd3a12aa90929feba4a68a9d3489aa5a7912343d1624a5946aa487a4ea3a74be2cb515d545065b28774e66a791373bcfd22b1)
(k 8 13 0x2c61e91a2cafa468711c52c11c4edfd362a4b145c3ecb1721e518a305f14797ac8d6e611d1b487ba8b59feb37311c5ccb1ba95112b45ac831e7573a5e3ecb2726a656e24388e9632dc182553a5ad7527acd1c54431dbee69189907b23a549129e16b75b7a1e0650d2d16fbaa542ff65a1ac62e50c5d6b37304761d6c12ac92c6eaacd964e40d6b25b4305a75b7f96d64a297368e9a0c34ce8ca2989d294d4d6e2151488e571cac0eff4ba3cc436951cb84cabcf20c215502a70a8a372e14364d964e515519bdd5460ea9d141208c3409691e55138ad42bd3ac916a2d4f2d109b518c95449d4aaa6b30d))
(br 108
(br 107
(k 7 11 0x4a4c30a94fc4493d564fd3f2f08d1d55a17c7f1d481102b561947558c1cfc2a53f42adf7506345a7296d9422d4313f91aa70618ca8c8eeb4564a8c2354e5688d55b344d45106d4d9d60629c9b0fea3548554d496943819d53eb1)
(k 8 14 0x48d5f19aab29a9188edd6e3511459fca464a5e0c6d111aab668219fc8b1cd624726a60e9a9da520a294b372e4744759ad14a446c86334949654e4d529b7f1ca894626a67d75a0a34a8c759b9755b1c58857c1c5c1c8b1c8818eff4da582394f4bb2c9c23a6dc28a6a528eaacb8ac72219fb5cb70697d1c5194731e5e1a426b47a5a5e754f88bd6d47618ad14f75129a2aeaa34bd9245c22ca2aea559a96a11d2aa72caa29355869697d1d633129a9494d4a5526086912a8d1294e9d55e26a9512ab50fe16a432e2a895f064764e12a3712a57a3a8d86254ada8f350a95195166c742056b2955824e75b28c198caba2a8c52f2a06353dbeea26f7528b8107555dac1fe6e2454e2289bdd72e63b2a55930d))
(br 148
(k 8 12 0x4c82ad52a33368ad70c951868a1ca3166c35a828eab30d1acd92860d32a30ab30d1a50d32cda2a74335461328eb5d6a5bd47a2ac4519526086696923e5ca198e51b5c66962b39291d23aab125af9438eac56a28c58860a148766aac146816b9515ae8723a2a9c6194343898d765e31c68a9cc366943156b326a59d1c63d3229f45a4b5d631b18e618832d4a313232546a7868a730c544a96497158a8dae1fc66963aca2e9f0cd4fa9c14992a74cdb8ac5670f)
(br 88
(br 163
(k 7 12 0x4fd450f2b5cb43ca7eb5e4c2b90e2a4be53dcc5ae5a9fb0c51696b587925b6b25b591a23cd2eff0317a27d4652c9fd844b56aa2dae06d70cfd7cacb3e564e2abae99167c68e56365ed6b2ba05bcbd94d1bd965b5aac92dce4e5953133466a765b431274b52a60e8a10856cb4489945464e323716365b2511bb4cd4f22bb251164e99a7f11b36d15a215f53a2c369be7eb3)
(k 8 11 0x16f27e4ad14e496a1e4949f15691dbda29c91c08f973f94e5ff7e1fc23a9d0f272dead84c9825651dba96423b7559606474b387538512eb5993cc4ad8570ef254fca21323fa453e1253fb7e390fe496b653938950842d9464e58748cfc0fe8d66b44196ca245650d12cd664a7953acc596fa2d453c94495525e9442055da7a7c50d576fcb88e9233ad94b7ad4b7d16d62e2b327c96ab2b52be2f4af994609d6bb650cadd5220ab956694910375b2887d0eb3253c8a2a24baa4a810ce1dd3e19c2da7c876f16a2068a655411031d92a9e7ed7))
(k 7 11 0x2a254cc42a5ae2ca4ed161ac92e6558309463cdfe9652ccd234a5af451546c96b81a37f9b88755d64608b587bbfa6556cd23a1d551bdb0e151b7eb4c6cfec234496eb6ff4b86c0c5e9033484332493a5a3496ee646ebe46c132cd81c3466c9d5743182494954bc60b353e11a60b3556b3))))))
(br 134
(br 108
(br 100
(k 8 12 0x94cdcd728a948c598974584489333162863263274b55e7910669456696afb0dae1332f2354e0eb55142c52c2b893f27f9550d146189f6296ba2cc68e51409d2453e5118d8a1445d68e91284eb31b287526250b153994a8cba975a399359cb391691156b39167107353a4e1be7ea1a2838d8439986a19696b27f75182acd5450d45b88a9acdbe722a6a718a93a7ca5ab2a2aeb470a9538a73f893e74a3e8c6e2ad3f651820794cb154e4b57527ec5ac8a927f9d28a7fb2dbe6295)
(br 85
(k 7 11 0x167639fd5b0a71be7e5d14763817e8ed705fa3b1ce20bec750a8c30e72a389fa895b0b1c0d27d8d4430d8fadce66a0ce911a347306a3899388852654f518e820e6b3994b3457a7e4b68e5d545a88ac8acd6e72a12ea2354218c751865da8a669a15b5453950e5ca389f32fb1a898cad9b1a89519cd566a95)
(k 8 13 0x46a5a9395305320d428d2652a159a9932106a146a5546af21e1fc8d918512660629a4ca5428532cd62854532234ab35146850288e248a65462644cd652966b15522521369aa64f2136994aa9d8219a949a4286524e4a68b3279a9d4948a6d664e0a1a6a56728d26e22d23218710719a9141dd3a1c4ae750c1a89519a871aca54c60ae7151a655e9f12a0ee992dea884558d32951511fd2a9b5a8508ac9c532cd0735083993f594c87515bacc9c56e4e8bce66a9557835c5d28dc4a148c9387f6b8a14c4a5a4665ca19bd45334d0e25084c763510e250d643885750923713a8d751c28a3b14359cbaab514c96f132c389be5d55d8d4503350d751d3f0a727a8c7452dae9b8219dc60c86d79fca546c3)))
(br 148
(k 8 13 0xd10a93b9ae6385f6f1865a88363d6c5194b57f574716a21ca3b3b3c6091a131b4b04a34d85a9e4cd15fb6a8d52a7063883b4cbc4fb3410769979aea354982c526a14225f63409836913154d769a4d55f14dafa7427d5260b169658d2309fb1a474b09f3fa8ea30f07fb3846d9caa2a42aec767c48a514152c9497e2416ad152d7433582c3d58d1614668d1acc9535ce84d59ac1327022c73714343947676780c7674399b4328c688a1d9f3e28cb1cbf138f04394343cf8a3c4e054f39)
(k 8 12 0x11d2ac54af459a06a29519a861d4b4fd452a9913f558632cd0310366aad334114396969153458183a8ba9d6d32d206518a34ed1662c9052ea6a1d464e2aca6ab654adb4b055da50e66d044c99a3cd4606d1042a552f4c866a64a6cfe820a3a8d535d04ea1d4265ece97d14438a2a54516ceaca8e8f2d09d4b7560773fd9cb48fed7b78c3cbca2a5b6728aa6967a1dd54e103b4aa545ad9272073f13f97d14228bada4f32da3cc592c528e5d6ca254b3dbc51d1c4fd750fec54ad95522654d2cb593120d6cb754e945146a9312b288728edf2d09514eb299717e8ea34e95359a084ea1c4ea5457ca94edbe722d443e6b5105353a2e27475ad83add535a8ce44289d57849ceaa75a88527218c1ed92834eabc5294eb5b3a1da2cf)))
(br 148
(k 8 12 0x59aa4b3d1458ed22cf43a5b646b98e14f632ecbc29ca5d0d828728a5985b1fca1aab45608aa95222c459cee34315f45b0db214e2a5362f4d139d0cc35aac4af82a51620d5643c18a5d9cc0af620c87ded7e8e152b31a2589574353b343447d18f430ab5b546d7548206e21dc63a8ea2a9628cd2be770a3b3abec70a340b5c2996db89a3376c8af9dc92cdc5a89f2cca354b5d6215f6ba8cb3e4c59c38ac55661459f02abb4a96496bf83a38a09a22a64a16a87a1d9d9e2635f0b14dedb8318a54acc4dd522a6ce2dacb91c31d2c5b6d73762d8c5890e3455618e46f1acd06345b66be2cb67a5d0d4f3f)
(br 108
(br 168
(k 8 13 0x106d12bf5914db1a06a919e4d4a953cc42bca74f952c5071548a568d0c638ae156c73f855b1c27f0e55a974705bc39562da0fe4311a55cec0e961dc98c0e46a72ecbc1a2af18e2ba8e8b1224d4a268a9d4a0474c9fc63896b1d273f843a3a0c4882c9443fa458e0fe91265a2a7558a18549458a5d264578174a2c554d3463a8e8302ed34995495e770993d84c90a512458a1327f21556a74fb3462947aa840b1c5733cc4a9b475281024363e0ca7072c995514f83c3d1ed64bc3b93ed70a940b1cc185497daf4733ca79f8ab51cc70fa1fe863167aa993861ebe48cfed714ac70a930cae2ac559558f4729e06a318250c539af3f0d14691703ba85d536d726aa714a59e6a8b14eba8e24caa4a2175a1a6c49cea991713ba8e154c153a2eaa294204712aaac2ea644bc81dd4a6919d53eb1)
(br 158
(k 7 11 0x15653943b3d8c3468a0d153aac7fb1c9c9b8afd0d55315222d56228b43183cc943c0d55a33f18b49175332baa16ce029f66aba1d9ec6031d9d4e55466b1487632c6aaace286995359aaf93947314b1d0cb19aeaaac4aa943316c6cd8dd0450d1650d691430c6a7b3d2e3652c5cd53470a9bad7c3328553d0e7f31)
(k 8 13 0xb391caaa87bf16a9a8b56888dd3a9d17191c08c8e0427e8d55b459a27e4ff2e7558e0c071344db4358b3caa98a28c9fd549fb5c4fd4e5198d58efcbe29d7114ab1458850fe29c8f4335c40b159b4914e152a55556214358946a79f8a92c65b311829f93fa493f98820767baa921fe6216a99df8e49689a8ea8b6194b2bf3f819b446d3549ea633e06535884fce38107135d039109fa3527aab449f94327f81488990fead589a349031a7d32558ad29c7250c9f97b93d54db416684b4dfcff2235f028113f488ad265634927e558a4a6463a8696f64721af7529d04b3935458539f943524a996cc54747)))
(br 104
(k 8 11 0xa5d44989552a33181a86950c181a1cd089fa7ea250c54ace92cd0989675913264d0ea2255525656a2a209a99acd0caa8a8a6455d668647152b366cf45a85ae6549668988aadd6b2b5127a196663692cda38aad142ce4e7f0994faa4b5a8ac4a19494a8a7143555572707dc491229d9295038c0c81cc55e87a8845d0cb12065384d9fe4e2ce59a443e903988631bc7f5168695c4d45520a7a8912151a1aad2aa92caa28226e72704aaa4bb89a8d656acf)
(br 100
(k 8 11 0x25b31024f4345a468a98b3c5892f2c4c1b4855516b196860a244b5462872d44b3c244a9a2842d9e5ac51ae69ca9c5ca1aad3e314ba927a2b06aab1a0816262aa6d33f0953f98a2c6d32d98d1c4958aa093f98858922c5a2cf433d0a194c52c50215557d62c1032e754e448e2914a8bdc95451629196462a469e9c5522544ad1c54881a44d2aa68ec502552287a3b3c1fd2a314ba87d30fb1eaa55221025d27e9554a9e622aa40f0e55cbd3d14b4f55224f4b4f522cf0c1cb5461ae510a551d2c0bba54ccbc30cf55212aa749d22c52c2928a2a9c28d84aaa8b2548849cab554945544aa9d0f4560ac69351)
(k 8 12 0x5245eaea990cf528132c5b594b0333a4f6eb3fa8aa48d9752eaa7151978a9bad1e7eb50992d35f293432d45a932baaa68e14aa9a8cb49692d29d620872ca9c2a42e8b69953cc493aaa0c54feb2549646ba254e55416d3252569aaa9e62b1a885ea553f1565fd2a1376943c0c59d2fb9a96c504d4f981a585a98b699685aaaa6118681da67eb1043dcd3769d32206875580f966cd21d8a5249298a4d2064fcfc6196649eb25ee935558d068ec1)))))))))
(br 108
(br 134
(br 103
(br 74
(k 8 13 0x1ec518b541d4c418a13ab0c22c6f25abaa6c5d95a71286424b43a9766db0a3448ea62d58643d1914337142909645d632165272334790e8c30d4387a329b2464f61e153218cd851b4d2e2ac85d83794c8357a86a615e23d3aa16195303da84ea41b0d3230ca2a7245d45a8dd45c88bc3d2d61896d4c45e1ec39cd9c4191e57887ae4f612d55942751372bcaa8361d650228b75117ba861c3ecf3916a8baf2a28c1021de6ce815cd4457aa221ea8ae5021274dc46619274dd73631763ae5d435946cd4618c3968969eca8b0d6a30c6926f758cc44ac8b2378a922c20e4ebb0eea7b0857116a7131ba96422e3228d526f2c6a288b4feca54c1154f65bad84d207b3f87fa38c9d4e6e47090a0ece549dc08baf98e8651a9d36c9)
(k 8 12 0x99109a28a142911157692866a9d1a2346b229a8ea142e61f35a8a342d60634aa61929db282e66b51468579727521428499326a634ab4688ea0d14cd5487dd50a2e561096de573510baaae1ed19aa34167b1a07893d89ac9ea6544810adc490f9ab451ab5ac9e4325534d91d515321bcb5a8e51d3737d146193d8793791a148199322ea648d0a7946864a3c30d52991274c93c1a53740d1a326a6795ac8453838a42c92321bc83a2a84c3458bb29c57032d155ec90558594698d5e2aca161a74a883495ea620c690d2711f51a45c26b639b95d86b540896aa249c3f8a137cdc6e24e5f2b8c953a34a8a5a4b52711a4ca3b371b84698d4e45d27142544d3372bad552a3))
(br 100
(br 74
(br 96
(k 6 10 0xfb4d5943e8a745e8645e3254d11595172874d20dd4b285aa37068b893c5d43a69b42351618cb3a1e8f5a86f1868f50854cc67b53d7c4d81fc73b8d150f5385361e9b5a927272c4a354299)
(k 8 12 0x1090d26b93f51519d0d8428b8957d43ac8249a632810a7d193f3107d5383bb15af2127a8c98735c6bcf53790831aac9927ab2a4461a84348d71dc31a9e4661c844deca24f6341a062ad87119f967564310635aab24fd52411521887d20c44565792f28ce0e962aca767487e0ec2911370e6a797839a9ec6a1a685d94d5ad4c5d95765195a981042f610826fb2ab455981a6cbe626d0c5a2a7a3e95f6b8a3831c8d4f5f20640d4eab15f32b61908a1486b265622999f8a715275053c9f3a54aac548fa484486ea52d23a2e844e542909b6b299ad8af853d7cfe631d440d4e24f4729f3aab0d73c92f3a8b522a666216743d0248893e05399e891a9c55b5cb1c9eb62bf035ce8f5916393857a38a5933030426353aa69a7b))
(br 81
(k 7 10 0x41ab46b94e8d083548833bad45683a9fc8f5a87f0a79fa5aa932649ece9f2ce45d67b794e77628b28eaad1864fe3ab52fcc45a822cd38745cd7a583bb16125844fec28483fe1cd745e971922f432f9292b257e420c398d1aa79fd842cb21c387f6ba2f4b08b568814ec248723)
(br 60
(k 7 11 0x8d262ad051988ad32d94091a9d761f459579551a0a1c8ce26095f49e425556d54c4846c84654081376f989835306f4dcbcaf8be26caf60a34ee0ff4b15e9923c8d36ad408d319a54e29c2b44ca9cef3128891a96a714e484920d2a7b3a04f60aa11f3134922a7262c988314e63b38913aabcdac5)
(k 8 11 0x54a7484b0288cfd230be938cb452e21b62220c4c91441ab662c5136ad8fe206c1213239b827ec348c878318b5b6b898a2c4a53fa5a749e8a5cfe52129a5a129d3ad942a53a2651b450a22634d368754a4f6c52ecbcc0927464ad8c13f956aa59491983831335ba28a905f5495b93a640ca993b92d4fd529b5a9230a14c8551144d409ec534ad4f8a6c9d426d62817d5293d14548609f5360ee475529397d32b504f9dc7f9189924ea13d89f29a8f36b148205f54d1431a52284919822967d4669a6314299a2a349f89984891a34234db670daa157b14bb21))))
(br 85
(br 83
(k 8 12 0x254a590f9e9b42227b668bf3f0f2c11321ee9a609cc2f93f0f243d2b4d3698223b31304e60812fcfc274851e4954ccc4b48f2c121d0cac94b4642d4f25f9f9119898219a4685f5684a8c7514fd2c60935256630f4c95113a5f4648cb363a4d4236aa5a898d2d699a9e49f846c3e9a95334db0305f3f935287690f617cff3d4e95f26b591039ad452f0fe34c851a26a8d1022c2a8d646d46dd434846c3cc75f159aa95914b58e1f2f9aa64f2090aa26734a343da652a12213e85244d31d2b29793f485518ea659b23)
(br 163
(k 8 11 0x8bab3ad93d2c73121bda96c3232a59193994b6184d92a13a5d2548f4b818acdd44a891564f35d49ca5a332136d34b382291e9652d8623c67819a360c4464e52c8f8ce4ca5b0c52d1923c0cda5351d1471112788cb451959a8959b68447277393d2c41a5216b9588836b3429a8e3b192fcfc23b9123a4bd1d28a8c444a22d495c8a52c30f62f85d1113da548f03a585a8399867b4ac465b3125e23a8d30c474a233c0e42c1)
(br 173
(k 8 13 0x43cc12324f61e7b1278c8c19bdcc638a595faca9b3711ac736893c644442f3387b27893c653721e4c989cc564c745dbf4f93524f11b2d2ee631d272325664e11ac729727a69b459c436396714b88efca5e9c088b353e47a590e4e7bb1a0c668956b8669fe4e49e3220c7f0f63f914566fed9959d3d8c84aa217ca690eced72ea93c5e964454d3066ec3066d465225f6325e8bd2e6a1ae9b96d8752e422975f14b46d461f23)
(k 8 11 0x46c3c57e5b3f11ac11218e9192c75f8883ab443cc469a11b2160841a7c4a9bc254834f8de4709aa36a227d9a6791cdc908c311e5f9f84a9bc31a7e46d713648d2a2222fcfc3488ecfcbf23418464bf3f304418bf2346b1c58e5a43cc1c185d1e4546c660e4267ca6dcc3c98366a5f6381c8c23642c19b82e2b5a888513246ad67a23475216cb4d13d369839793823cbc40e976718217e47832463c91d66e5d8e7f))))
(br 97
(k 8 12 0x26ca91114e89f909114a87b5789fa46cd07bb1a5552830a69fd354f86d22d520c1a88bc9190d5e0c13fa7c3b8f658d06a918291abd2a0d73fc8d468d12a66894c5c3698337242335238b8a6a6a6d11ac19b8beb61ec5f2422f4d52926b2d04aa358337a38cbc8c1ed2a7512340ca451a64aea11ae13711123116b243d23a685f297518ea64508694d83fab72710f4db5d324f90841ca43b8713d9069915e3a9321d43ba667e8f668ada9a7b15ec1246484c10ff0f0813d85560d469a8d11a4d87b41c4422e17d351e5447f2b2cba3dae58d06994a8770de15347a5835edea3d2ca3312de2bed73fc8d46b5)
(k 8 14 0x206256734d29a81b04444c146cb40eaa34189a9d55a2858a0ea31d2d0350c8ecfc22ea19e69697879459434d3691726aa390c4d6b631c47a3d2c41d8c3355219b714a573033d84aa349784698e974312a90c0d831910240c634c9614851a4a42652b4d3d94318f2904320e860b7cd4f2a781a666204346a6b4302e707372187953c0d830f14dcba2e14ec3a2f35031a9e86163cbb0ea79aa6426eb7a7f7594c64f238e335524708661eb61722fb7c5c9085cd8cb5c853f2189aae4047bae7e5261e6a43ad828d45213fcdd061445cc5c25572750eb2904726a96c5c62cdc4641a6542284d1135314a32913528d442b74daccbc4c90a2e58b211195469a2869910a3add652197bac3d2d9a9e4569764dc86a30c2368319514ce0d179a9212b226521309024322ec1a6a551b23)))))
(br 140
(br 102
(br 88
(k 6 9 0x57d046184a54ea181cd4888afd54ba8a751eaaab0d14685497d1eb58e8ab0ab819ee8b3f14e6b9420d6522aaa710ad78e92935c5d54250cb4a86df0911750d55b7ce66b23)
(br 85
(k 7 11 0x4a535094d8d035396330eb64757b52cc317964d4ba8c0e8e12ac735ca1937ba9fc5d606a1a9c28a2e12746d55075b1032077b8dd1cdb4d14e1068da388f29c4797955507478e851a34a39a21c5528f11d11a4323a4e5158e832f808f93a5d1c539076330c46b2e2237918d64e9b55a3c0cf73f17551503949755044dcfe53a5218f55add3445ede55607354694335c35ed246a9e3b23)
(k 8 13 0x29a5482394da5d6e2e2bc62942a9a39ec4844a94ca1a68a3cfc5051b4d8ea243f9428bc8c50c8f5c935949358886313f0c53da874da39431ee526926a2a2c5151629a63a0da4eb1622510ae06d3081bae45728b166e16b1ee9a9fc764e75419420629530315228a0e8e0a0b15725140eb74d14231555a6939b7868d0cc52185c8a742aaa4fd2162d34baa9a616733528c8c586b645e468e9430da30b147524269142bc8c5add0415ec2d4413aaf2e6a35d4858a51a6a251a9f)))
(br 142
(k 8 14 0x56aac5d94719255a9cbb3f02aa513aae53e00fd45129199ec3469510ca10b510ca8b44b0d920aa3f96444485a8a246b9c5562a49891a9f13e63aacba88598b255a11a9f2620a2a960f261529194445d3e89a8b258a27ea1c0c27ec1a966311ac3306a3aacbe1d446aad122968923d9ea95aa8c10aa9328aad1c22e8ec10eb2328645eeacf468d7444c107b6784f94c6da39273f9c5561a28d18e31f265f13e0cf4eb4491a7cfe469d43690a48d1a8b56827ebaaa4812fa3c468ea0ee8c9f8d74c6da32a1493d556ab1)
(br 98
(k 7 11 0x9528c9091746d05290f7351729aa232d090a24c14a890a2546484a593b90a3682948bb28cc12e453531a593151c465a21e830b960a34a691aa10c643e2e305633ad2c1d48d91a8c43d1a535432f9aa7c1ed63a689d2b53f0eac1a25461972e8ad1ed534d9089dd14908f74d1124a86d28e8990cc65ac9)
(k 8 13 0x11708d2ca8698a9d2b7510353a2e28e8364d0f4a9474b21f2f095ba850a1e95a58a997b0c4e903050a75025e54346a56ea207474dc50e1f17a5b3c1e6061d50f12a6dae84e59e60db42f26bdb6eb45469370c194b5c9cc5d3ab10c14f8a5b0412ba1090a850789a29215cd351a1074513e13190d9467aca45a284c553653aa8c9086360898d94e695649714d5472636514316ba1d9662731659899ea3588b1112a3162518cf05551ac54227f6d19f652aac90a15568f4d90a0419267d94c35193930ca358aa46082adc59e30490883a28a3d55435cd351a08daaae5318882eb6598914484a8d169a989ccb1b0d921ccc358a556b2d))))
(br 132
(br 98
(k 8 13 0xaf0cd4c8cd3a8669d5724d490c766e4b62e9f2423e8a2306a352e2ea504c936c70c34b42ec6248d050612d33682993ca554a2949bb0d2311294a6a1d5722754a834fc3c9681eeda3052d4acd53e27a20cc39688330e82948c19aa7d3204fb3430499c28b9b0a565a2b45d31c0f4ba07a794ca567b410c32c2bad067a31ca0a565b6509b6385d3353e16fba8ea16f1add4c18bd04398f2994acd54aa10576633d3c85454a57518519dc59c91a9cef1d818aea3a14b98d748b9b67a5d24652899939ae284992096d30b1d2a661cf4bb2110625b312887702bc5cd28352a8d3e1eca514e52ada7d274153538db659881eecaa79182ca62bc8c4a152cb413fb1a9cf62f2988c4a10539b6229152cf52ac9)
(k 8 12 0xa9839ac4ff5f06bace91d052a58d0ca08c14a87348d633514a174a5648952be55dc42e96d3ad643c95622d433558de4528b1ac9756544d98593a96833d0c75196928c554db3d123a1aaad10be52ea29e8635c832975a2a52aa0b1aade4ea50caab3f26ad55890a9433d461828bafa863042ca16da1b6f21b5219eab5931d0ad52ab62ab3591825586a507f63c8d065654127f9510a9fac4a0a94a08baac4a5b2cb411758933491624cd56461864f459ba95a5552cd54249c30e973528629e4f3f18653850ab7352a84aa9cc6a52aaa8853c76861aea1d246b98f559ac8d56cd))
(br 90
(br 154
(k 7 12 0x58e1ec310fa69ec878aacf179a68c36793d5370355083a698212a36d34c16196728d4a12d2f35d2ea559e0db4d28c09536b0e9aab10328d1ea56bae420d4a20d9e47458a96aa19e54d8c7314a67a0d1ed10d78193d548a921e27b47a5c0ce211eb127a8354da243d4d21e52ca5a1f758dcf4938c387d752b3127a06987a5454b369a4b4f6c5)
(k 8 12 0x23c2551e52b44a5834a54dac5095344479b69a1eeca40d3f58854a3d4a256a2262a910f27f81348fa98a544a8f621e256a28921e0870fcb9b69a5552965d519f91b43e62c362cf4378a528eaa6294727b5f29664b160615f9fd1c41899058b927e89468a32c4cf53cf5521634719ca90ea14e5599f212c6ce23d9b5f083a58b1aa955a38b1bcc9da31d16f6b8c5b8830b5190a3c90b15021568f14ad713f61b0ac5089b388f225ae59d9e2c75f1ae2aeb3899fcf428c8a5964f3154893d5454586c521e11b55938c9629b4595475585cd45867b15659d2761823556830c693b0cda2a5271076324ec33dcfcaa972c107d102b9a883eacf3d549612a2b2967a59635593b3c5042c53a732ce83b993d2c6a652cb8e4d791636593cc52b2d))
(br 98
(k 8 13 0x9e8810ee9f29a940c67d05937a953ea306360836d35864fcb0af34d05da0c5da8f0a1cca39d8c1d84186caa8e1579a68fc9e8a354e762f34d3076dcb94d304812f260ec261b198c5e69a2f39731f0b1752a545851a23606224a6ab66d19aa94189527a6d4c445daf41aa5862432d1864d91f3d0b9242899e94d1872d4f52a23c81a9d9a8d22e5d9371772d9094d2833d0ae5dcb52a13e591864fd859a8352c3c614a95193f5364222551186412a2a90ae242890eea54f8a554a8c2a752368bb1b67e2ca4598839a9c618570fc5941aa42b9761bc7722816de53f6172ea352a565a28c518ba4b4cbcfc4fd478522837a965d3680827db0a24a590a7c4dc45b0a5e58c4fb0cba106a551aa43188f30d520b0c3d3fb198d4e4b461963319333f3d88baed121130f0db3f4b44b5464c5615490c3e883368e71b52a567ac9)
(k 8 12 0x4d48f67555a2144551d662ab2aac90c6588a908d505533d08d1469ea3d3128ed754ae440d52978283795568f9b2a642d15582a67e08375909f454cc592a518e9f9721734d0a7b39ae23da2a5878b0af28d4fca68d7ad9ec399064dca726b97478a36ba94012a4333a3d066da68a31d49e8d73da567eb9046a966a2e6834fc528a3a950652d414ad3452846a966a59b389bb0614aa92386d294ce8327e23452aa69b0347b4556cd))))))
(br 132
(br 100
(br 98
(br 103
(k 8 11 0x8e8317215d9ea8d4a8f17320ca3b3a1e1a6d15a4e8276ce832ce875780f6b1aea4416d22a7818a99e4b18b9dc3189d1e48741831a1d4e2b325137ac8419bc8f8bcf422f5d29e7b530919e893a2fb158ea31d2b25765a1fc6520c65e4a8f9380766950a1d4f6551af453829ece9bc86a62425162e8f11d4883ed152147a9e46244488f6a78185767a6911e23cd257069b98fe27a2a269aea3caf2708515cc6244de5ad6715d5ccde370a8d74d25747c5c18d220f26947a9d46a9)
(br 82
(br 173
(k 7 11 0x9d04e9454f6f0615d93a7d24e43e6ea912a9085eda4589df3a22e549dd53ae8b18bda9d9c36952b1bed14b1aa6514ce933414a9292cf4104a4a9413cd869659ca0cde5e06d12e1448d5353dbca2a62b0aa6430d043e1eba043d7f2ec3dbd4e2de6d053dbd229505753af4e60bd43aec283853693e2457b692cb452caa0b0659d37a9c850651454c8427a45873d)
(k 8 14 0x13e512a46753abaaf55d13a09d538b4cbe6f895f57b4510350d4e29e46b4c7423a97a0d6f3b91d434419254372e5725e4bebabb9b94152ca5c7451851e173b458b9851223ce84352754f2928a28a90cff062bc1452dcba8c5e8914a8a30c2bd12295b3aed0e10e4faee4e27c1c4f29510eaf10e9d23a5852586a454f6505c8e220c47172779b9518be0c8665c5fc67ebec9e5d471712a28d062d628ec6432d654ec793cbcdcae54487a8b8905d38d7451c5c5150651945c3838a46ce875d853122516f23898c2452a43d7a73538a1d9cc98a9e4cae30c871714528ca9c5d27bf97307343d4ecebb12a5cc90e1ea606387d9e86a7988889dc098e26e661d7d2b2126f459f8792449d18931365af9b4438a39d9370a3aee5e529f13a29cf2106bb438bb51af6d33d))
(br 145
(k 8 12 0x4ae74ba9d21e26e87944bb5d0a2acaf46753a4bd7b45095289633072f2c64fe5f8724225e7d21e5d4e1469084421e5cc1cbdaf1d0fa8b9ae35cf621c4fa8c4f95d54ac64a50c51b0c61921a090c4de427b86ca44a89f12a511b6ba4fc475525ea3d631212c37396a4a790792ecff2f1513883190e6d12d4368651c482d9474303ba54d243206969b6e797538574ee9f13e5ccc34792d2830d518144ee18d0a1b50ea3c195c57d460511b5470fcb95d0a951c3f0e7f312254cbb62a94bce2187a7af32d436ea28d2f1e42a76271b0828ca22547f895764aa76bd949d9592ba146a21627d17b59b49fc5e9063da466e5fd212c4b695db19ecc492147881e5ed66da292125e90d04b79594aa4345028d87aa29d4287d2e1b5b)
(br 152
(k 8 13 0x49c2f5474f36250e1f670fa4295f14f3b3cc8490a5e57c2be87a9c879fecf65a1861ca6970d167a59275d9732fb5f52d4e50cafa97530afe268602731d9ea67f2a645d764bc88d4d4ea3cf9532a235c8b5f1224ecb3d7cf365908a7132b930e9f312216cabdb4897af45953bb9a8c1a6be979675bc97a9ecb4309fb7b0e1f3d0fa4bd3a053a54f3219689086bd4cc33fa5461aa67a5a47312a54b0c94c0cb28c49e5459ed4e1a7b09f6b9035394353d6f14681a9c53c842c4795383c8bdbee6cff67968a1eac1fecf6f047c3a1e1e6bea78691715225f4b28a2f0dad8cfd0c8f30cb2967c288314154ecea3cfeac8b98950d3e0871761dbc10e8f41917a9854d7d1761d6c8889554c52f12afa8cb3d0f0a1fc52f12af98c31d0c54cb618e1ea3cfa9e7a6d)
(k 8 11 0xe73b152245213e84ad642eafb2f4ecdc5b4b3d76c620cb1bed14ae8c3242990e6619fd2a4dc9b95c369dc2b9293bb0d533d0ac961b2c84ae98729a59614867a54c4852f9bdcc9b877b3b0e822a6bb17763a2c3426e83ad86326f3dae95b29c29ed35d81810eb64f52721d76830875d96713a8753853aed32732b653c0ee6086d2c9e484875b619215144fb5c31831b5c876f1732238996a8aa72be27dae147119b86b90ede222634dd4f3d087a0850d7e421875f2f420cc3afc867a10e5ed653ba2d6cdb3f)))))
(br 134
(k 8 12 0x1b662ad018d46a19b67e2bf532cf4398a54938559cc489455ea7e63a1a94afa4e5a4a1d167e2ca2f39f51712959896745c8ba3a21ed1afa6cb2c9c87aa54a9d0a32467fa18c12ca5f5485d6865f12543b055a50d4a48cc14e52521e518af476f64e49fc96be9b12330e1ea92be9187f21ca7b3a2f434eca44de4e12b1904aa4337a9c9ce64dd6d22f192ca0f737a9c9d0629d176245153a2e52b199184edb652294b5ac627f1db9c9e7abb146596321469ed964e032a2c8f34c84a982054f6534a8d5228c43ade7514779283291413aa8b3d5681069b49ece8728b3d27a0ca2ee2525b2a8d3a121a99475f242484a39ba2ea92425951d9ec9d4acf)
(br 142
(k 8 12 0xb9344a92ce90a97270aad2e4e346ce9d152518a5c9d0ebd092b5e4610e8be0c494d143a9d4a10e48dcca32f42f54f230b928b253ea957628ca924ad10a992890d2d4568a94ac8fa46546bd67d441625dcdd5229e862429b0bd58cfb27b480d7b9d468a9d1631213edce4e26c3ec9d0ebb03edcce6a18950daad51a9e7e2a4d11369383f54a9443946bd14eaa8d13eab59f3d14e608a324aa96789297c2bb6792b3cc14e8a709d3f8389554ec12da14725afb3d5a34468828d1681da440ecf21af8a7bda6c4de4a33da2a90ae345624fd8553d0d4b29)
(br 146
(k 8 14 0x2054657d62439184fa1cb160ca49389d4f6cebc89092743b4451aa6a6206812ce50b4562cf12f10ebb41857d4e9bd45299189521d2960828cfe5490b5905398d0e11e50d45475f12128d5220c50a8e4e13fd8aeaaed7c45b3d949b92102b9a66ea354921142a8a8e4f5367af41a33d5382e61e9b99e771468725a50e1ea726e50d4e2b07d248ee43a0c688bb33e4228c56d6267d9cee0a3b3ac50e2435350d4f5f4d8b133c0dc6190647b38adac451b3d1e4f52143cfb3754851cfc58c90d4cfa22c8367d6c146cf5e93f2a6cfaed44c48b9d755b57847aa47dafcf64ea5)
(k 7 12 0x3454a0953cd9e62a72ea4f88350eca57d7527c5d93f4c54e67d94c727098845d159ea3508a733cfaa91113a90a4a85f5d8690fa95538a3051dce4f6554d9e7f0b9119538a393a86ca26cb3a6341136b1568cf14331cc414727509141fca998d4c52853d0e629f1625654e145284da7f057e4e6d3fac42a682175414aa9e6224e5709b49d16a7528a967ab67b2d)))))
(br 102
(br 98
(k 7 12 0x176e265443dc447cd6b6b10a75288f2cd630f1232470f5484d5335b25259c3c264572e42e4a35d2b58e1335b0a35a6a290ca66f234f85195c15ca215ea25a6b73702ba8d3e4c89395d530f52a0c4c87f4d57f15b694f460c4430441ab4fe994f84385686590a1d12c72060fead91a7d620c7438a28b85320ccf5b01ccceaf4a93e246876395c0b233a56e610e738da9d4aa1)
(br 148
(k 7 10 0xa91127f049487972253ec72465952554891ac66a2a468a2335225070f1860a32bc8d625389f112bd5488908940af42b56640cb3ad8ad55417d5a634afe05032591ac4fea118291ab60cb2534552125b4c8c91859d6d2323cdcfe31c6b98f6f56c8798cad89aa4a8363aa4163b4e5e462cc3d9675b24b239b9fd3a1a159a470f132c70ad4353263058d75661673760840d5b97919fd4eab)
(br 158
(k 8 11 0x3455b1865ea92b312f27d7a888c329499a0a0c10f929a57aa10c7528d159841b1c1c4a96390ede31c294b354c3eb61412aa28247cbd8e4e5a4288eb5b9baccfeab059559adc9c1c47fb4cd56656cad90f2ce6a550458beb62ccae7126e5ad7a2152526e5cd7ab3b484796773166adad9fd422deadcfc1550a478cfd8d6956cb5ab616cadad36323c9c21b1cfeb355ac45eaea27cda2862c4bd59d744d54aadb484ee4eb3ad85eacca5166551a26396626a878857a1ec3899d4b7346d421a2a0dcca1a4f3f0a19cd2a50da22826750a944e8711fd421543e84b1ed428504b4287b1d4fe8f58acd56a7)
(k 7 9 0x5591abec715baf8b9196467f1660b513590892f4fe2f440d96460863246c5287f07fc2d25673718e102c72a892a04ff239aa848c9a2346ca1a2a71feaa1499baccaa9a25cc8e6a56cb325eaca7e0ff1d59c6440881638409fed251c8e4aab))))
(br 94
(k 8 13 0x12706393a9c538b13f8b4cd42ceb33d0b319e915166a551666783e861adacccf5892a7f50cdc20c2cca15d99e1942c59ea1a29566b2306099f3716527d76678b348ca158c5c1cd424f4cf3ca9c33e6e27a679e54e639a9214942ca58dcd63a8cd45584fcd467a62ad9576514e9d86931da4f20b159955433d9388319e2c566304cf9acdc3196218c3caccd22c4e6a701e6b35192867967519a8b1162a10b39aaca799ec9cff0f12308553ace4a1699195959c949b90e2846a93d6d7626a7952c92acb210f213b2550ac59f19)
(k 8 11 0xcf12f5593f29286598f250c1fd3ab355847067986b69ed641fed32950ac43da5e2b6b166d42918598a9176fa165a1976d229ccf50cf49b9232a58e1673d50ac61ea5246054cdcaaa9e7f3d4a427a5d4889126f215283fac53acf55c744743f92243ca55648d294759e10f94a0c4390f9eb3c2b67a4093d8e82b4ea97974538fe8794aad3a2ac2e897acb5b55cf42a8a1cf48755a9c5a50f9e887d951d90b3d4b0d))))
(br 134
(br 104
(br 103
(br 144
(k 7 11 0x21e6708d8cd1c32669ac9592bcdcafa6e2df5f649370a746ad426c596b28dbab24a65bc6716b4716564c9c5964e5446bcaf27accdd07530af8bcf20a8e4e821be3247a390f2a487aa759938bd106a5034e4eb22345711a47549bc4a5522e469aca166eb321e2ac295170f02f9e61ea70854696a2359287b3941544bfc648ca0ca0aa20b28d8caac5a95e3385aa3d0f5fa3c0c438553128b21f2e64e6f23)
(k 8 12 0x12743c4691d2ac8d4cd44c68a50c998d96d25961ea909bb290a4d4ba881d950a5c4ab5d66b0fa895311b652145461f3554887937cda355309ba4f5b3ad5487cd67249d391399ad4456e72a08b93da3c0ea83a09391393ad04ae4d4f69d2722e53a5d6f24d4b1a469ad7c5d8bb54ca775a8a356a24e9b214428b1c3e6b51046da6ca43d0a2a30f9aaa4156ab3910a4e8c954d41478b0ce54146ad67a7909d64a4627f5f51cafae7275a891c0c81abe4fe47970afad607470b527b39649438cc9eb22b4c10a9ce4c62b6a2d8cbb41894a360613541935a9a8739106af89498e8703a0ad4aa87f5153a4fc4febf615ab26ce87))
(br 93
(k 7 10 0x31c911330f00c69987974879327959859a4545086c71330f252aec86468d152284aca9ca936890a84a705d3eaa4f627a4317b54a322626354e4f4b07508741cfcbe9b4e92127e1524e95eb649e7a7929620c9398d3a20d36875ab240fb37468419514dd67478c88354cb393893c84ba30411cde4e45ac84aeb304f91d669112728857599827d25e4652754c8caccae5f3c84fe3283243231238cb050ebd)
(br 83
(br 158
(k 7 11 0xa515629592a8a7464aa4429295bd4b2115607552ad44c6a6c92a29ac8ede206ab2a281c8eb2206ab0e73f48e86871472529ca956a26a57c732923a50c33da559e39a44fc9ac8eb24fd23a1a6556cd21e24643122b34c898cd5112226d2222c75946d7c56455aaa6a9955898944144aa98acc2630fba8ad4c97d7a2a4bace42b5593492208f4398ad59279)
(k 8 12 0x18f274b16a64951a5a6f2119b430ab02d726abaccfcf215615719c1cfd9a2d51957c5950b3702a96b93acaae42b31218c95d48592232632942a6da8cb269607b3cb266e2d469151a59e42d536c906916abd9e536a193f8c9b4546964fcb221d9216b9fb36331d0f24654366a6557030a1142a9b48b340eba2dea510ab315f46c8e422aca598c5ac453f50cac88d90c8c4fd6a29457632a1b2696918a5ad4c10c24fd1b1d55c0d0e29481d1c52ad450cc64fc4c93f8ec0e3209daca86b33faad9b29))
(k 8 12 0x156c70c79fda4b498e4de1e26e075d197b4b569ca0660c87d9d8e4f28e2cf6350e72131559fca58ab3f8a695fbad2d6b4705f1fd56c781a1c9fa461673731e1e5084fd06c70aa575535b2074716943d824dcc7599fd56cd26a1fc3fd9d8e56464cc52714b0f10f528a5468992a5562a498a4e87a95935d0a0ae61e2cca5469422b63fa6557512e85eacc59a952328426a39948a5165b4a82755491d50532ab669392e4cd5d44459a222ab21ec9aed94850a8c8ca8cc61f351413a8914694b07b23a6d9211a8f2cd7ab53c8559929b1438181e5570303d1c236069395c2d47ba685a91cab989fd0f3d))))
(br 98
(k 7 10 0x87ca519b193f48e96a9047cfd234c83396fb19eca32cd52b508f090a0652af3da845692926488b4a36cfc27f61948a8c666f235488895d219119f91159c644d66f235c8551b42652981929409ec8190388932c150a7c90a1e48511051266236927a2428188ca542a5)
(k 8 12 0x1374b55b1533f55c440ff4731d5660883286b6232a885caea7fb1cdc286dec7918137b4b04fe2ce9b9feb6ab9c8508ada8eab63aa463899244eb199f8555833518319186d098217b52d2e82a987ca4548a52ba18c9ac0d32ab286222a408656a653f192d44f94aa119f15d59d7c8c95b1d60903232731fc1192a9ec919fc869f26a4653559e06634caae52026c0d329f2d4444996096609f2d8e6c12cd7a0bd38da52952a846093f64c1e62294a32a12823ca5223abd44632c15982d7199fa64444da4ca844d6328885ecd4710858ec66d2c181aae8ea7)))
(br 102
(k 7 9 0x59418f199fa1f250b387cd49c8ab638a5abf5b87cf48c90343e4a2ce6a27e7340c565569b8470a2ab27e32b3a382869a59a344869a9f9592a5675f21f359ea9c242879cc4a64b0316a23542a5ad892c6446ad223c875aa33039f90f21f3512555a6e8cd1c558a19b93587cf566b1)
(br 142
(k 7 11 0x121242c911924ec9aea74a5a7e0c7632ce4e40c23e978957642b52aa9894d8d94d93867ae441a06c92e6a99f840d0eab09b4667e93ad4438b95add582304418aac0cb35597b64a742569a2ce8cc0cb39fad6ba2c467a942a41f5175552b242ab7359e7e2c726b590d1c4ff32648626971b4fd52192a5167afad6433d)
(k 8 13 0xb324227250dd490a1f55262b5589392cc313599ca4355272b546d7c678a3c640f2a79ec3c87ce53a252ab4650f608b957467d6cba8cf54e97472b6162a5b18cf2cf2a4bca0aa73d9892f0e6b1b484c67b410c6295074bbac6c5d56615d59cf6622cc506ea8367c3c2c65229610767aad8cb367ce56b351278c935564b98791924e87db487d6582172b1162b6a3458a8f2790833c3c4f61e2c6d2a919ec127a5742cd533d58859aa59f21528571fd192d2a9574554a119f63ba859d66adcf6bb0f30228ec0d7d3620cb3548b14be333f15db98b1b1959166cfad833a9da0858d6c676b393aadd68f2717a594bb2c68e2a5276782e73f5f9ec856b25)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x80028020000000000000000000000000, 0x20022840282200000000000000000000000000) :=
  (br 110
(br 132
(k 8 12 0x13712909f48c8d0eab12a2e29cca5234754aaf0abaf8619462654ead2ad519b9fc489373188710e8e93d8ba44a31174a91722e954898c9b94619250d5d0e7f55868d54429b413e851e5a2d90ab23ad9c1887256f227e98c5e7a9124614b299e929968d91919ea44a38e9c4928a5e0d290d1acc966e2aa8b12c5651753919fd5b43156b38852bc5799c4c97314331d7d5a55a9e7e17b92856d7f0ea726230aaaab653679d8afcb45567a51ca45187d2f3434ac74ad9469ec966e2544a922ab1163c8853693d48ab62e9b1929c8b2a8a6b165aba8b3d28e5227e287839ba8c9da86b0cf64a15164aea9526250c989deaf4b9183261a9ba5450e72568a52634564cf62ea9)
(br 129
(br 139
(k 7 10 0x1522453ebd2d44f956b3a1c9686ae86c1ce52d137679ba542f90e52875295360f254db5434f845ce48d4642b91e0da7926e6b4faa57a1b343063d8ba19ae7e9109f4e4d6a955cf426e8b6c8d94684fe8a918c81b6a72d06f458a1cfe8a910449b4de3b93f48ad536137390a545936c90ab9f9169114a4de8a30f712873992a7d52b1)
(k 8 12 0x1394940ef83306326a793518ab26c58cd4db2d25a2c5b22d32d162d99a96761c6c8b1d552337a8cbc518d9a8a6a26ab192898aced899c489b3599e89fb653d1b25acd436663519780b16ca4556365635443659b5599c5190b2d43d9c214b121d5516b2d55819d569b12d5a98ee6a725a2f4b65452db98b5ce52dafd1e871d06b2e73155cee5149891e8e24431ad451ee68f4c54e2d45a959a2a4415f45488690d291549aca8ab651e97319b89eaf42f50a4a87126ebd2c68a9126e5e86d28c4f58cb4a38c913e64a6f421e4b19934534aa41e522595478ead68719))
(br 159
(br 139
(k 8 13 0x12350c5496b191b23a828f3154a16caaa9195a9972f3372462b75f9b939a1e742a70227323a18b58c9494766f834ad64b2891aa8912a68a0ef5f4756a4b4a1b64556729115d5a51e0b7532bec59dd36b5262968a3b249f57e4aa9c8848d16d924a8d25a24a989b4596873948847c94308afd6cef31189b2ab7435aa6c4c51d40522475015ac6448e4a14a48c951e49539a1849d6d3b98aa6ea5cca1b0c5ecd69f0e6496469ba4c516f60fcb6036e042edc64b452eb3948819cee730776196d6a9b15b1694f86d33d0e6e27e468bc1ac423cb645937b683ca3d93054a0cee9ba2ebe18d5c6f2634d9c5aa448a8b199191923291252d91699294251662a9ad98b63c364c1b1f4545ae6245565f2e2abad255c131afeaf22c5a467264cda9525e5238fa295f12a5490aab6ca3e873d)
(br 140
(k 7 11 0x29624c9bb982d2b5a5dcd1e11eb161c1629b23d6b4b23d1cb990616bab16b8b919353122637131ad42a6ea4756b8ba5897d6d730bcaa59323276b1d7eae77145488acd8d1d5a8a2a4413d92d8d2264aa4d623a9ad2e6223b5913e474cf4ba1cdc2ea9518758d152216336a4ab19689143432a6a4adb45792286a6387095a29a55225439a8c8eaf4ab2022451d929451462459f752eac56aa7)
(k 8 14 0x54e5b4b296286954a6ce670a9556462ab23cbae614a5acd48d2b6afae691aa6ae58d4b16a2528354a972db39dc4bcf2504236ab234a8468675f51a9ca8abe5558b59e9625b4b0b1256977326a2a29119e4dad6960d95155628b3db9a969105598c9b4aad6876733898a448d12214699295b2af06b2629ba886b23d316cac43185cd62a3131b9d2d36b51015ce6a1377125697673b9593645c5623b8671626c8675adb6969b4d42c4ab28d59378634f89f13eb1238514b5c1a544896ab133d0e6e2872f0b527245a468695147163514882f8ca52ac5b28d10d25f312daf62e69b96d4618d5f27a55707374585aa54a308b6c922126559b56ab1a1a6d4f1d)))
(br 150
(k 8 13 0x4f461e7b514d4a58a52d6a22ab639a94759e871d023d1e9651d01282252a580db55252c5aa94ab9a94759e870d0d1d5cee21cabd2d434fc641c49b518bd3f95f16958cd4da2544f936a50b1a56be55ac5b2162339b764a2c36a622c54b30e869f8c8c1d7cc1cd46868ac08a9ac567c9d0c50cd9b88bd3662222238cd51958d8c9a851d0c16383a19b4a1b653e181b2d0d35b3d2e3b370da26c255364dd4aaf6c8b1cdc9a9c458a6d4630ea751c68d927729628d0e2a55e9f8ccec5381935faca5ea70ab2a59229687129549dd3f5786c8c03a9b5628ba983251f5f1924fcec16c9b648295928fc98cbabac945d4d521ce3317)
(k 8 11 0xa515eb1db428f754dd3612aaf0ee579e42945e9feab511620af4cc35b33597c44a3a6a52ea2131a5ddc43aa387918bd823abd31a5a6c676ca594d9d58b29fec7439bc744586b256ea0f3991225a95775bd8ab12b7b2f6551e44a93e2555a123bab65628b3897b2f743095568a1dd43a9552ab5f3786f60d9fa1a2d62912ea2866758869254f2b54d8a1823e46b1254ab752bea193d4dd2a23c9bcc49bd0cc5a6255e872358a2c91895494da2f75311f432d8955a9e55317)))))
(br 90
(br 144
(k 8 13 0x23a9a88d2a646a6c649f4a1b6ab44766a2ac9911db5a6c569614d73a7d286da4544fea71dbcae415a6f4c9538e8351f48ed2cb11532735b8a94b8ea6eda2b715a88ab193183b0deea6a5c766b551925c49bb6aa251e6a4d44b46ccdea651e969b8ecc44fcab9579fcd44762e476da4fe6b53aa89f8994eeae4fe8f35a59532e267a973f156a596d5455798cee5b0109da2ec94788bd6c28ab7d4d5b8b9bc45ea6b1aa89fa77870ab81cdc11e98904ada0d9317064e1e7ea398b504ba8db558b965234af15a6d9bded3625e9d9e441cfc9fcdc2c6db2d096cec80c5d928f1653c95b9f8b2cec9daa78996cc5524066b2525e23c2f70f739f93b13faa9deae9b93129aa1202c19a8157b6cfc9fc5eb75509aa2f6d9f864d340a3b9b166fa3af6768f928634fc142c180839af5766bd8b2eb3164cec2b8c99bc0e5b19)
(br 138
(k 8 13 0x7f1569b04ed438bc9536c92021f448e86ad6090d287256498c26d8623480a6d92772864ee32bd27e23247686bd918c920c4ee4657ab8ab1573f30e55cec3f8912acbd31c8d4e143468774de0e2e25b4306723a56a4ca7a18304e6933f8b95551a0ceb91823ba64c94dcdece950ee5cd4e4b4b99069b8b8aaa5a4b5371719207f513087f50cdf060863ccdc3783fcdd4e8d0c9a18a53266e9bb3a8c80aa24366a8c80b95593ec67f30eb191c2bec651d4c2b66a26c96ac67fa1c0e6e0827923473129528ff6311a21a8c98c28a028d4cabc1323f24e6ea320628703cd8a1cfee6474b9a7f0db38d96ac3454b9f9ba6cee26c8d1b27918b4d91d0b78ba68470db379db2432468c76868caf42c66d3caad4f2f)
(br 150
(k 8 12 0x4ddd5622a6a72c64a68e54d4f559785894bafa6e6213639a550126280895338c14c50153d9c2626d81d1e860c15cdb42ca95608c158d54a1aa64d963319bc74a592a26a3ba8f4b046d7d4ea32e650ece04d64d9cee1f460a6d4e959f95306f5295e2bd1c9a89ad8c80d0ece770a1406da4fe86518bd2ad2aa797c3429e760b9abd54146809934babcec23eae978a195e6fb73b947162419434c59337818b956460e6f4b14e3266e2304ab25830d2beb99010b12c92b1d11a254e6234954db254f759fc6432503549033053651ca39773b8c95509b2eea70d2beb6965acc94609421ccbb9dc652a307190578cd1cc1cdca890d4c498a1552325375304323464a6edaa885ee8498dd6333b5189b159b68a9d7d3654c941f5533128e4dc5d95c60d93759dc656317)
(br 129
(k 7 10 0x51c832ee554a95395727e2f6eea7a195950e6e139b2aac9c88fbaa549c89b64ac4324f23257560e7ea38bc943e94e14f55979391373f8b94b175a5cd6621629b28cba93f518bcb2ea751e5f550a3bbd2e862ea5197753a8f430b1262a39fc5e331d)
(br 159
(br 142
(k 8 15 0x3ad2d3649ace77192a713c26c554c6aca73432eaa2c67064671a345394484669ad10c375bc804ac1a198c1f66e34449b06869bb2891b44a594e8bd544694b60c3453a5f19a8a544081dd93192a84785ca74685c9dc3ba6450e2ec94da8c48d673b898d2e8e9b833cbd5396453a2e8f182ba917c79540ab8bd0d1e478c94305473b432eb44556870111ea192f1a375aac64ae8c7a9e5e51c5547ea50810b75d53e3f0634495bac951a24b5f1b3370b4eecb4917badee4b5507724a6ccdca222e9bdeeab4306fa39553398b50c98d9c98aab373bd2d36b1)
(k 8 12 0x23d55058c05825a468a3d1b6d25e589725b460b451a55547157a1c04bb5d2aa29747bca534d08fc6aca2ab0118d40593755193708d5288f1de875f12624d1a1b55f4de0c4d8c4d549546dd56211f6d06d236021b48dbaa8c48943ae847abe56edb5d18f28fa1368cba3ebf45c1847989aad155d08e2aa8d47db6eab11550b3773b95550d4f2f8cc94505192ab2315e24cee48c559b4af53cbcb985ed9cce5cc4d9274359cef4b3c829eeb2f0236f355bac94324ee122c953c8c5464631b25119c6aa323bac5d2a0bd24ac9afa9cb6a62554c9a1c5d470d))
(k 6 10 0x2ea9506daa8b1c58cbe1d370b160d7ea612a58b042b6ea0dab160dee869b0fa162795eaa452d520b451a6c4a947438bc34afa9652ca7918a31832634bbdb129b14607f26eca9560d0e6f1d))))))
(br 94
(br 140
(br 138
(k 7 9 0x5eeff3b2c72f1230fe48cbd3e0de41cbd477709f9d9875ce5e4a455ced2332e2fcbd0e2e641a8c0f3ab9193f48d069f3bd5c9fa5e27e9dc868a123a4e1c4ef124eee7a1ac8285777334a9c1c546154914f8910914fcbcb229a1bec6910fe48a7c3892260a9ac95083bb2413e28cefb7b1cbe8737)
(br 150
(k 8 15 0x909c54d0924c521a69815a623551214493d508bb15465624aac45634513e485122aa5da35632514b2dab1256ca25e51cc3c5e7711aa93d68c4ecdf212c64a7904ecbf11a298b2c64aa9075195522ad1a12a0df593aa842551ab1398a39d51d618ab11747839648eaa10f22551ab143b04c5a92649561ac15c8764a8c9faac6a12a38955315244f904c913e43aac4c66e8b9553275e554c913755b0e7e01038a8d9223c9521d5635d088e93eab22eaa93798b249e2777362d0d1635521a121aae54aa24b8b43490d56b212d55989e44c447a625717223ce28751b270e434869c4aac8427a51d1ed6a5cc50685)
(k 8 11 0xaacf498a7b4725215d60d664a1234524aa2aa2a99ed0c608b1d668628aa19ecdc45e3a4758226455e7a8523ac1aa8b11235d191ae85f2465ec19289128617c910c12f9228d92ac4534853063b590719888d588a3cc447956b113e58b450a05f35b448ed442d757ada873148cf68b3f29a5fc42e64b883c97331a3e1eca19222d3fa3dac428ca50987546f37fa2923085aba462654dadc5eaa0b9d1e7e51d3f47d6c608c1c59871ad7318b5ccdf4747cee4b21)))
(br 70
(br 150
(k 7 12 0x14510a58c948ba1a2a717475622b4b115992a1a7d22e86a1d820a2e25925dcf428b254f6a71724a514a3aacde235f2921827d2e6aa5e45cd546490a2e62257085649c67a48e1b51121caa8a0fac10a13e97311aa85cc443ca54388a8d9e23459e8519826f2222f34560d2e1a445211464ed53909826f22eb19794468e28f530db17aaac64b6d02b652c15461a0aa3ee84604b964d4e2a59cc1162a35163b43)
(k 8 11 0x244c19fc7481a1c0f4fe539212ab252aaa1c544858251515a1c74ce4840d36397c55433728a1469ec962e3063a0ea44c96060a38bcdc60b42284c1a98a8cbed228ca8aa634cbe6f438a915089b6c94516da2e6a33d90b245564a51448d561a1629ba44c18e8baa8a554c3c76a33d90829f171d17227a4addc851a8851729941d54216a256582244aba1c55d0e305574a8d74227c2575a9e90ac928b1d3485b12a16d0f93056a150e8ba9d0e2b23))
(br 84
(k 7 12 0x799e93d90c5c48d0d21b2d3a91748486c8c13e7da5cb68aa11114365a24a9f041cf68a92c466e27b2d1253393b96858c942d88fd5cf647398baac0fa3922275988509374bcfb451453ea94489314299d1a53c9f54a57d2d1062c24545922a125a2d857cba8f2186b459f68b179e8429a45dc86429944467a4f6424f50a7d9285ce8b2325f2522e52e5f390a51d71a1d4a5a5cb61ac9)
(br 161
(k 8 12 0x37d249cd8424672868489bc9eac3398ac8c86a2b2d0aba73231392b5461336397cde2a7f23a25f159b8c113e19e7e8ba46460daad4348193e21c9e8504b22a4fb3a8e5a2449b99ca73189c8a2d9e5b1d2ce9188ecbe6f153faac4b460a5b238684392ac110a255834512a43a463a1126134429d2ac1087478672146f4f956918a89cc5c9c9312cac196c342c34542945608a889f1bc85a2cfc37937a5ce5231d051a5f3704345c8eee08edcea33d12a51d250b153890d09505521c954fa46722a68596c74ba8a9cde5e25f3737891d5c51cdd0a25f5525f3714f23bbc54fec9)
(k 7 11 0x7964cf6cf2d051e0c6f03ca86ab8d9692d8ecdc3258296843a9e1b2313e2454a21c4567229e3b2309f4750a22e8751cb448917968838acdd56149b3c548b8858ecc4123398b94528a858e848cd7771372acd6858acf5920793ba7c2428aae50a4a9151ad312221646b8acdd3e1949553b244567610e9f918a2c4458d7219ce2ada93159baacff51)))))
(br 86
(br 100
(br 161
(k 8 12 0x4f82aa2d0f57060cfc5198254ce62e0fe5187f5d6eea70fe1637951cdc3f8632b8919fd0f5784c94496d2609b24943f9b3238493d49672297572cea3cbc4bd6753cfe5b0d058cdd824e454d0b2d27b091099bdecfe0fe4dd0b2d16309518155635511722e8745a945890e21ebe856cc744b50e282a38b823a7f4d92d43d9cb4c5f5e13643b0443a142825943a8c45d466f1b24388726d0a47b981fcf2a70a392c5c428ce5193612d5725b673fa1d565dc22db317087acd5e46304a304fceec615c6db4cbe6f15)
(k 8 11 0xaac84529831d04190890a46876089bc5db32d0809427f1e53e554430a19b9bd171509fc75b20b192a2d570c125516d922ea3968a72b29e84f6129cd8e3b370fa14f0d9695952e13233fd7c9b92a4843ca8e2e4843ccc410e423f9f64a27a49242c10ca21d4ad98e8d1243371a260d543f946609b2a18a8276a707f23cde132514e9bc743c90e153849bd4717af890c544c459e434b9f94b9bc742769fb056229d373f8a721d465558b2624190c96f69b098c049590898dd62e11748ebe7525a958684fc5c84de44f52f0c627ee641c87167d25e22f3f5189f5950190cc49c8a39fc364aa9))
(br 85
(k 8 12 0x10e710809d63a4dd7b4d6424b44399c909562a040d54da8727a9094737849fc4fe6a2ab371219bc96124de2a21c5566f3514b40e6e476cf4396a149ba120a1a166f099285044acdf422aa28cdc9f438aa441434d4f26903acbcf3378a8950fe29c7f84d7c8ba1a8e9294f61248d378ad0d22d10a5d0caba97354fe4658d2f48cb1a42286652d25193f55848aaa14a39fcde3a27f3526a97d0ca1c8c5ed3628cb1d9ca19a83fa8cb1cbe87378a843cd452a344394e9b038a7d0ea309da1ece1d43aa1d3e7f96b644384de3a6757d1a494b386781cdc5890f5f296485152ab1d9bded364353b21a0ff0d4eece8713b96a46a72da136b1486128a9678ecde6a29640c6e23b67339ac8b94b3383fcbd4e7909b2364a36446a463ab117b40eae25b1d14996c56ce8ba1e86c1)
(k 8 13 0x929174953e6caa490915ab95768821e1b574ddb33521a14ed98e84d70737908245174321a24686d9045a1e5ec18a8b155c7f1532110e2868b588a59628bab8fe4dd01101b6ac642c11554f642287158096d07545c7562087aaa2d1715e21e86c14054ad996a3404fcbe6e7f0da4892f9ba6e2a48d17135b6a032112d48e869bc54a5a5f0d608a1957193498aba1d1743918579b40d7350d76d979355b6428b26a2be5ea511a22ed24d42e91b6d909359ea7e6f1522e11745a3421e2a9b5288b89b8adb48ad0cce87521e5e21cff354fcb5b2a1)))
(br 82
(br 100
(br 138
(k 7 9 0x8516480a3c4be0226e80cec2cf3b37a1c21c9d9bd7717b6a342488b3068a405b25189e9248ed145ca8ea2147254def69b0b645871519174f5862924b48dbaa552f6084762e6f1468710a3ca6c4a98d5743)
(k 8 13 0xd184cf43e93da292d27f090c158a7b172d9172125d51a6c478afcfd090915c5019fa13439e847a565a08f8b96d2f20216d6284a233d3eaa460a8e28eba21d531473b2bf1796858c5e068d030a026d304a5d7e5a037aecc1a9c5c12d2da1ca4d15832f4d8952ac404ab97b06864bca395c9192f50cea48ebe771465f41162fb79dc4fd0e7b1754c34969171f67a24662058d9d46870b951a6f170a343aac438c12452a63a18d93044a98c2976dc1983a1a06872d6544952ea365519e9bea69692581c5d1a1172d93745c928b10ea322e18780cbd0343a142c52f2737b2d858c5d4b1562c62e43d0e8ac12be5581f7072f43b65371d))
(k 8 12 0x7d9ab44abae486895095c198e3a0e2b905da1e5ec18a89dc44bb2031d15221d572d82ed0e2ed62470b1459255d964dab911510f1d21a27e47a38be0211c8b92f43c3576c196a34609376c827e6f6d4d92d0a791cf45786c9d53f379a93d116b912a4065ec1a1848e964a4203352c9228797b061aa10a337896c74848308eb1d96a150e21c21a6518e8646a45a223c9ca03350873ca6c4b6028d0809a28d43c75b206311cde2029b18d4f2f14396896d9d03978bdacf0da5a1d82ab))
(br 74
(br 134
(k 7 11 0x50d3e710712a5573950cb42ad3e5d95226a9f0abab94f5526abb50c8c4553219cbb4681bccecf26542c124a2a48aa3b439c846aa65a0afce52260c7424416ca7afb06eb251822b29ea869bce8154a9c0a844091ac1c1cb67e17650ece8714d549dcada8655a9e5e46423582a108ac6522ab12d3f8c3a1e8a50db2a728a60f1a0af9d4b0dd68b97848c396aa646c9)
(k 8 11 0x538a18d69f9baac13eaf9b8558af4fcde6a0e246aae86a12324f89ba844f933195784650e4641f67a679babc8c919d599e26d43307199ea4556d1046532af468aa92d9cd0c489771950b04475329a9558c8aba420bb60d5632990af083289fcaa9f4692313f37027e6f55a19fc4c93e1332313f372a9828d24648efe11b7f4384cd8e6f195088726e5523443a6e429464649b48d54a193646c7556b924a0aaa15c9825ec594d9551728325b492e60ab38dccc347891aeca32acd73da88196e6a7155286b72f14eabcec6086db6848a9e7b2314d30543378c89691a2ce8753b042351612431a453e0de9b9fc914d87507f9ba7c8b9bd46b90a30c61ace2918e84898c7136aae86c9))
(k 7 9 0x1c45da86a10bb2ae5ec1043cbd76c9156146ab1754260845043cbc26ea717b6aeca5aa5932d05d50a4628d562448b94e99067125339e522ab688245566b0af3bcbd821220f26729d174daec4be8a0eb2f92aa5933f)))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x180008020000000000000000000000000, 0x200228402a2200000000000000000000000000) :=
  (br 141
(br 104
(br 130
(br 147
(br 169
(k 7 11 0x2b4d31533567410cd5468325058966930b3a08d9a2a9d9a454a731a46aee77552765a58d65e8b6716764d872ab5f106afc446542ed93af41955afe740ceb127cee6ecbf73a2d6c514a8c7453b745de3b710b35389b2cc8e0b33ba4c666db98a92b6b8a7c067712b8850ce6d49a950743)
(br 179
(k 8 13 0x2c5135f56429515c7cf44ecc654515177558aad7d2745c9acc343259d9515c569564166a75584faec27d66a73196925f1549d868a1b220dab3f94eab1761acbb4199729cbb5998c9794a4be2a454a945d66939edcc32e5d98c059a35078f2ee94e5cfe4beb6ab2b297a4e7a132ab0369325f55a4cbb9dd8cad8ceaac55e5c5ccc654556a78e8a5945b4cf42a56628aab60c76e25a58f27b77145c7b3b71948b556c5cd9a0f2cd55acc584676b653ddd56c1ac87729c4c92635e6308e6dee6b353aae7743)
(br 174
(k 7 10 0x55866c5d1d3b035d1d575b277a3119516be2aca0a4e960ceabe6b59a9c3b94e939ddcc334da51c54d06f624c99638318c749d2d6b631735ee820b58a99db4d0559bf823eb2a085ad642396b41d7b3ca0b742d68315c7818cb3bdaae8f43)
(k 8 12 0x28f5b27aad9f435b47ada3c2c393326c5e1e8eaf8bbd1455d1eb6b30b51552cd5777ad8b09ac49d7e82556777315b4186caa2ac9a4c1b9834d0406731a3d9f77a5833ef647046b74cf7f32e24c4f1aefe33b5b05490ccecfbba3d574317fa0a8e2822d67b8b1837fa585893f3dad85ff27413461577fc9d1c7d8cd64d563ec5aaae7b5b5985a8366aaa566d454502fa0d5634f174bd275b1560b2a522ecf305274bb986759a4bedb4718f6771619ea505959a4ee7411564bc5285597c7349dcf3a20d29c59f73db1836a8a6c94b09352a0d0a33ca514b412c56b3d1b21263306367d2d6b1d13d16a2d67b9db48acdce8aad053aac27cc655ddd665158227d9dadb368771))))
(br 157
(k 8 15 0xa29af37d0c514da59d7c14a9327c47a18a2d0c02b54a4cdbaf37e0ca5952a1dbc6e9661854a4543facd3e1bd9b1434586f59ac487a7caf4706b2ad260d75f3677f08e4993e08d369ac731fd2f11b7f55dcd6621e11aabbfacca8ad20daab43ebb43a3855a4cbdabf5309f11eda64ebe2936f2a519b980fd7ca9bfacf0e2cd530935b696a930ad080c6a546e36a75f15f238a28e53d0cd469b55743b3a9c536ce29b3db485cd269bbd9731731dd265a4332d566a9044aeea654cab3076714b37e2d73498bb51c66961526436f59a36da2935321e55acc498b08b59eacedf73a881b75e6f2ac11ed233f6928ab3ebcde5149f87e0c8aaa21573db4d1e8717)
(br 151
(k 8 11 0x15316354d1654d665f2a74f0b3c58430c76319b4fd4cbdaa62aec6b3b391c5986328b6354c2cd3e4718324d4b5116624d4a3053ea92d2a2b86ce772ce28ea5319260c70f0c76f15611ea76714966952526337359a9c1645594a7db987dbd8a558c830d693052a4eb6b329e1ac37d6d2659c49d6d677b2a6419671ad2614a9314a9959db55230437493b38b39bc99b1aac59cdeb1aa6126a959a96a222a90de55509366ace32c7)
(br 148
(k 8 12 0x16957ecf471564494b5b0772d2a4a8aa9b38c7a58ab4645f35b5ba38a90a5afd14a70ab529bac713663855d76326ac63e76bf47c9a4c2db67a298b2db67a38b6d9f1e19e31dba59e8aa91456eb36936312620d5f152ab638c15a4558b3a9363157a3b6aa51908d0cf23ead11c9847d9d7e8eb30cd8c74b05aaa54a830a5aa6d39dbb9690a9b4e768ea49750ee33982294b15a97114b3d3073b6915b24d4a215ba16660a7c1823749a94ee2a4c14f54953d16cf43)
(k 8 13 0x2ce15767a18935b45dc52e36e343a5a2a16b59a28b52ee14fbfb38b58bd0ca18b55993f5306fee767067e256b17a1aacb38a5638dd295b222ecf5ad2ea33d0acda551479195998154ca6da42cd4dad831d4ab3a9d4552042b1d4ab3054e2f6d3494b690b4d6ea62b6ab15b1265d54a9566b52b28c85a98f5154b36822343f88bd6e1f510ad16645d9f6d3486d0da10d0f1b4cf670852d842eacdb1752da4468aca36a20f35915a469a434a96d2c12d2548ab22e57b3eb20b2c108939b3e3a1535067a8ed454ab511a18246aaeb2575515483bacd5d8cb368725)))))
(br 102
(br 85
(br 73
(k 8 12 0x46d6c3182368f5b9f94bb3e4c318b346dcc2f8e12784fa18234da5f13d668f1522cf935ccbe0c627e4c1b48627d0d1e17c1b5661932f9b51e8d1bc5c4782355f47b075b9f88a98c7dae63135b50d1f3f93815252d2cdd4798c235ba7d86ea342a5bb1d3099350e973fb396711b5b1152a48d35dcc374d61bab514a05a1b90d1a6d47d0e2e6728614a6d23a45388a5286452865ccc1a3c52ccf43229b51a0f20dcda8d1c404334a326d468433897c469ad6611b5523cc18d74311d0da8d6e91d1ba52a36976711e11a6d1e4861e46eb331a9c5887913d1914a1ae8220448a0e3b43318a522ab138989106b309e505666e9ad52c7)
(br 89
(k 7 11 0x831bc9f232469221bd6730a3c0daa2a34a0a44d65fd194f84327e5899f30d1d1f2715b5ccd6378912870f4f83690cb3984b10432f854ac4b75b47c5c11d022ce610c25f173a091d0628e6123a6b48b1c1c63a52893d9c5b0ea63478388f20576718cb399fa196cda8f0ea929ad1aa7)
(k 8 12 0x5385f24f1d35a44938294ddb399d4e8d0a598933d9e8e06936a354e8f070835b751b673394e1ac46c5ca7b99cc1bb83b3815f23cfd5b35dce4e56c2367f470913086b8e96d5cc116e66b46d9cce147309153746d35a4454a2a11d416ea758e8306f0ce8f0751851e07a384891f1d2344562e4558363ebc1bb6751d8e8bddcd606936c744894a8f0ce1b54a6ea354e06b3388ecfc8e98d4e911ba8d3989f0ce4fa044f8388d73d14b4908e9f91728b3f359b4ce8d16a8a91d2a54a2a50f6091716731a7e5062e8d2aa60e96a0c74da8f218469ac4fd1c374d72701763a6b3693a4fb1d0743)))
(k 8 17 0x28e8d59d141524b4794e1baa72981dc968f232a73984ec6b36a3515117468af88eabf558ba968d2a67e8aad4fb13a13b32d148cc54da2a56add498c711e37e7c49c668d092aa4df0f3ec8784693a55aaa2a25224cd62367645a2b7566b12522528f9e847cf4b8975a8cfe3a2a26cc7529aa89114e4998947ce459a8628b393889c9c51a8904791e4e224a723d1ad908920c93598b898d3b47aa68205498ec6506868f1475488ba864330aa746ace1e2251d2129da722526927b410a2d2cc214f4b5ce7b1d31d0c4e68a695450b33928b2959a349d9414a67a13d31a53898e883122b3126c7a6aa4276b32b7532b852d1e41d1c3aa9cc7276e824d233d2929cd15f6a518224483121a694daa92192853dcc1d5275ba2a35661834313b28343468c2d1ca78cace1e9f))
(br 110
(br 88
(k 7 10 0xa9adb55094956aa43c3e83343cab55ae84e4a74127a1577f29ca571a2a74b4a1e22c94a2e6b14f3b24c378ee1f4cd954d65c676b3a2aa409b449b4e62a65b458932ad3a029d4d36551bc13c49accdaab3fc544fc4793717a18a72743ea6c2d85b43c9637a3ce61fc3694aa90891e51e3ea6d26b5)
(k 8 13 0x32457853ca4c62b4af24f43122936791d09146d5446a828e9710a994c5c8ed9c8b45559ac8899254c55a0c12641a956a1758ead42a526abb3a3cb9831d56b9c76a35516a454a964894d6c5d5524a56b715285d62f4118e5cd559f8b9d562e22b7d5cecf1d55d0c09154c76e687848c542463ab555887ad2a917554ad54ab32e829e86ad27687846a833b27f1db9acc215525a415b438ed155ec90b3d0e3a4745051d48d54ea504b3822e99c0ae767a1c762aab35cf44185aa4c2a6d22a6a2b30ae18ea94993d4a2cd272e659cc62d4911fd66a707fa78a549d51b3b1c05f59a9ee62cca731c14f1db9c9ece6b2b61fee653c4894b676393d572f))
(br 138
(k 8 12 0x324246828eaac29249cadd0e2f4155a94a1a3211659cff4364ab48c8a0a3c1568f3129daac7592b5070da457d15923251d18f4155919141a1b255a6b05cb24fe0e1a083fd0d3ec9b4919286c956845e82c95a9e42ab27b996a5542a7555c64e8364848aacad326332f24e4f6867d94303fd0686c9079a0c655a1360e6c93faacfb4e893a87452874109ca7b9da19433f839d4cb4a72932e627b1755d0d375511ea2c656ab1)
(br 142
(k 8 13 0x2744ec5cd913ab112750e8a51449c1adb2759f8244d67560d553a1264f29e4f6ce22f41ba95131d21aa9754b4b13f0a946b3e8a4bd2506b0e6b1a2cfd3a1b42a5634511654c854ac913da5832464e76ab3f1672eaa8cfeab2f155558117baa3cc62a5274b67808fa1c5ca8d4e96cf0b6e66965c455c96a20aba1a0d5531649ece676874bbaa96ee2436d2a75111eb38cedc6877508d5595164d567f3d2e849aa4cc953450e62ad1a2227347b3c5cce610e8611294a6ca949cfd62b5)
(k 8 12 0x24c8343cc959c08d35b3e7a58d0c4a4b187846cf52107717f66b18caccbaaa22a59242450e8351878b98a9a9b26420668d09daa8b8d16862149d39b2562a508d948b92d2a5648911062b717b4833baa96822b28d046d6512c93c8418b3aaa8da9b2642112c908d539262349b0893693a7301b4ee37a354a932cd5411b5fa9837a95268f03bc5d362243b94137a952608d44c5c3b089369644e87643cee8f39d0d62b5))))))
(br 99
(br 112
(k 0 0 0x0)
(br 85
(br 110
(k 8 14 0x10f4b334335028309312942b36bea513936859e4ea141c142944e91242a7a0d6a966d165224eb305f93a0e0a167aeca43367aa54542baa949e7a4a454d367305c48a5b04a119aa50a19ae962a59a28442aa50614bb399a85a4ca48c9521534994850a0e4f05b29a44995b13131dccb2d0cd60d9b89534307535d75499e806bb9c9d23112e254885a4a942a6920a1a7aa652286b99ae4e8166963132548a9a4ca459ae72782d0420a9ed1ece18c27a993f84d4a55225a9eaa4bbc9cc767b18c9d9c9b0c1d9cd6a9498cd0a9b3927b1cf5660fe87049a04913188354b342ce99cc93f089bed9d5216a9908552932d9183a5afaa9b8cf6871d30653d55296e61ae26d4f739f882a0c4c9553fd8c51cd651cfe18d295cc0b2611589e0833d23e0d06224611121acdf8313dc4dcd262e65cc833d59aa431f3db1c9ecf2f)
(k 8 11 0x2873d4b4113674186d4993da1d2ca184486f5499350d36938ea9450d4a293438a88304fcd663a5d0e3aad1194ea2a1369352c144769682a921274ea5e82c76ce1125a87f4eac415b1da598e8615234a244cd6c5691d2c5054e9ac4b55a4756a829fd661c4585666923a9b0b11a60a0fe7d105c9a869b8ea74474fa388712983c93c2c8a6874da940fa29a1d360db2f4746f3188ea429b3fad526c127a8c8499e43298d524448ce0c20e962c633430d6c192760c58a2373498accf51da19b67e2b66b2338317393a32930c61267158d0e2a0874328624e5350a4d4a142850814884f48f414e824a2b5497e8e830d22b502163191c50a15a8118ca0962712a53a129428eb410d258c65226b06f54927299430de711060834337aa67a0832849f9710a508e2a78ca4d66cd))
(br 88
(k 8 11 0x92c3c9382ca94529bd2615a6f59c141fca649d0e2bea5d742ac647f49ad487a5a2cc934b49cc14b522a21c935a94b829564e27c9fa2ca1942526aa1434552e7e2e33f8aa4ccf8662426f2863349ace3221e6256a224d69310549882a4cdeb354b3428ead9e49f2d43f87f4f8570bf2d05719ab50ea1299660673cc14528cd4b48136a8416592cfcda1f47760ad418279828791b5434b115166609e60a3347913f66a5a409b5421b48a9941e50e489dd6a330b3ae8524f2770eeb36683c9f40f369328979e4eea596c3d26c5)
(br 82
(br 73
(k 8 13 0x1e46766cb4112630eea966ad43143baa59add0ad9dca7306a628329348549af6c9963b0507d6c98a1f4a0a5ec53c838b3426cf2c5508244949e692c518a1e686a96ed2c177629949b96854b356a31462952cd6e8b3e4c0c53299c62a4a77d796753829772ef5315290e4cbb84f60b27c9d9c0ce69d5d3c5a9676ed0e960eec50c4cb4433bb646c862cb5827918226c1e6ee5362a84166775492d60ad43c8796c95221e6218b9b97b76e6331676e8dd3886d304b308959ad45989e8b28907a5c5052c9df1242b75526f12fb9952494aa943056096505c687653ccf5050379893baa6cf2f6e8a698c224461126f1dd66a9668b3cbc828244a93bd9e5edd0eaa129e2821fbf897d2497c86d24bc97d2496a5f213b9e58b0f)
(k 8 14 0x10f13e45b3429d9a6e8335164fa9d5b13e43dce4e41453b0453b753627ca3a1c21d9b4106726c4b4ce9f4095b0f2c3a974743c144d9471023c95d0edd6294c53a0a21c3363aa76e88ea1c6e92f87a9ece06f0fa32a6d760474d9e54ed932ea384d9e54ec1014d36811768796853977739784b52f5da6c5a5932ba1cf2c5136538a766ad40b3974386f13643887b3d2e8e5fc4d91c4596d4edda98336caa09e4112a766ad4c1a8e4d8574380d365a59e452d16cd53b768663015fa995d12b5031a660ac508b4153da986b95eb63146353b74eeb3))
(k 7 12 0x12f1431520a9d23aad0a64993a4154356b040bd9e425f6d4198e0aa90a982c669a12954c3d19449054662acd0c1319265041fe2a1fd830510229a53622829b4c1a5815281a69b4414eac187a4d42105a49731527e0cda6aa6220d3152040aab9cbcc6a9829b506c5)))))
(br 139
(br 110
(br 84
(br 73
(k 7 11 0x5fa198a6b069235754291da288e9756b3d1b29cc14478415124c6e7432f850e7b1d414de13f20a6f9ed0c8ea0b7333aac8299a21e17c6715e873d42846a1e0af69a1cf5059da9440817368de56cee4e49f97c4e53da1c3c9fa44d616b291439c88f5acf505c4847ad44f6870f173586ba26d61a28a1d8447e267a6721eb3882d74c1b99de76b1)
(k 8 13 0x51c9e8c54c6e6cf14ba390567a3cbface8b32e4790f19a2d33d82aae8e2c29ea2c8f0b49b33dd5aacd61ac5148eaacba594bbd14d73d28a157415164e9cc159e2643e85a6ceb16ba2452ec22167a6b162b0a7a8b1624155628ab1b0852a8a6be3c51ece336b6ab9ea3c1e67a8285b11d42d15165ce769b21d0c358318aea5286a2868eb743559ae7a5a545282052d0d57699e8cbd0e8b271573982a0c459052b666c5167353cb931b9ac4ee569532d282a8a8d2a6a195e414a1d14d26f21e0f24797e0ab128621e8b9d87731a94418853786947aae7ab3))
(br 64
(k 7 10 0x669b2a2d24516da9b1b2aea8ac50b3d868a33455c168343169a1862ad56230ca2b142d68ab0d0e962b43ba34adb159b2904ea6d63310d628a9d0e6b5588b9d0c4e96a3cb0e9622cb3166b12ac4a6b63b95547b0d9a058686ab6cd0421455e5e8659d160b27)
(br 89
(k 7 11 0x24d4a77156528a52ae4ead28a16956d0d5606d56d0e72157692bb4593c14b489da36920932fb0462a4e911164894ec21bd7328a32f539cd7c56ee7270f2066d6c49b06e74948b14ee1165f1572707723a5f416928d56ac4678da12469a484e924795890f515321636920b39059d56998e9059ce6416b6938dc44c8679c5635da1882d6c2f95b47e1c31dcc2e66b4890647aae4f3d)
(k 8 11 0x2bc418c51cc9ba983c922c549a9457c4ddcce606b669b42cf539cd7cbfa1e43d1e9b024693731993b87b1526b1082d6d0624d670cd94a635baf8af89eb677793d6e96c31624a460d67a5ce58619ac315a526c339af82736da5931adb0c30eafac6fe4f6b7534d94756c1670a59ca2d6cdb9304168ac9d7c43e1eb753938d70a59c9629b20a336afc1423c5f4b5787122409d1e9b58d848795e5958f1714ea730f58cf4528a2b24b2ac6ba3076762c11ab135ebcc188e60cbe1bd0f336ffcd14215c8f97a48510c6c913621ce2b136ab6868b))))
(br 100
(br 84
(k 7 11 0x4f423d6a22c8f26d4a9289b62c84a6a4a9ec1433ca54767a0cf4d95b250575296967cf60a27c8ed844951d5892582a6c52e3a11ecf0c195777b4a960b3d21d0c23b699e96990a624851d414da1771d23a411e44d92709fb4d0e7b0552a0c9e95b2b53d98905608410fa23b4b4586b95d073d05fcce7d21a6d4ac3)
(k 8 12 0xa893162dfca88bb93d9c5db0e14ba8a4ebbb3817dbee66309fe0f4a54cc1d6c4e9b22964373a895b93a0c938c19089d4f60a20b5105a67b15416b7273cb0c1569d2185c64b7722a9f89d2bcc66b0a8a77051633d5290f061059e90c366ee2b482cf6ce83ad91505a4c73d4e96956aac92c3e8f4318250e1e2364228b434ed5a087a9aecb10a1b053fc1892b0490983294fe8ead02e96347618afdfc5dd9ea60632ba1c57e8ab1a1a963a56cadd4c6caf74305b4da7a107454ed54418b130f3d52854d072703cd6d074356da62a15b6195ba9a6cad85768b5ba9c9ca58aec3c4db064a9d94b93d0e0a8b090d34da6789d0b9d35372121e22485a295f31642ad08946ad64a13a0e246ad6d2892a6b986ba1cfd318e85dd4c50e765155b93a2493b3e0a81))
(br 98
(k 8 12 0xd90d9a9987452a4568489b3152894b3354a2e656b34da9f1253c82a4eeb36689326224ee63316d620afa4d6215f49ac4b93695f439deaa18267c7696b51739da52252cd19330cb394ac4a681552659d6e5321a28a5484a08b3a38a950686b192c3c102cd564a8aa41dd9a1b582ac95d10f4dd4553439296154cb30d98e836de433ee75992d0c2b254e1cda5a9156cd064e2ba54a42c1454304ca2e7150dab31b2c146a7cb98a659893a58b9a4d4387a967705)
(br 102
(br 130
(k 7 10 0xb9ced392e62c4a512624cef972b67230773102ac9132513e52852a272e56ce4c7430a1ce56649424e87393b889059d26db3b15ea4ce70a574a8d044f82cedb49b7860a7c7749ceee68d0a4dce76165cf997bbd0e7224c29589a1943b99dc1630fa1879143a8a96e6287712c43bb0f2e8913e37ab64aa90c12838d3696a2e6c69b545aa9470a958a9655a4e862f72550c5651256d16b727)
(k 8 12 0xc31455894a7122a187853286d06196e4a65e8a81448d99ea3449586a90a9ad833aa6e651c56a7b5b618a293ead2b61b4a554cf6862b6c307112663a1ab46193b56d662e45c952aea44d9a1cf48a925398a69b4284cea949927234588468ea6b4fa456773a0aacad8938e8b11aea1a942b74347833cfc47a9526a99e8599878b167730ab59cf4204ddaa64b5b0a92ef71166ab49925add0e822c4a502364b5b5893952a2429512b315e1c456d268d589654a54a77aaad44489ea8ec35283173dc2d1cc5d6d6623c44a4c145adac5267711e24ceeb3af97329b3d4e4528b356cafd351b25a194d28ec3145165516bf2558892a7a8f529256086b11a449954549447a969a93056cb73d47824d1a494f2b13bacd530f))
(br 96
(k 8 12 0x1430626bab114a2b28d58c944394358c74ee10f43a5ad415b49a9642564b351cacae34358c3cbc89b2d6b223a87aa6a2534afd742acadd49a41dcad0da9bb8952a5b492554cb305ad74aeda45aad2ab928d90eeb58ed0caf8bbb3854a74ad186a9d76b656cac84324ccf44aae8745938b305cd668da8c848aa8b55152126ab93c942d32521f452192521e55d1526a3d0e7654ca3e2ccb927c2d9c57436e153a15f0ee55296a79714b8546d542cd5a0da57e438d5751b6109b2357d024cd2ada289b2357d2b54bad36865efa9d2b5524949d2d28daed0e7305)
(k 8 12 0x1699ec9c0a5a8d0e7a0a59ed9c14aa99ed0e960a92ecf4286cf047b3c49a94baa99ed2d6b1d16a6789d2d429aa5b88ab9da7263a18a1ce4b6ae6534a6889b6a96c33b0a54ed51a48296cf4b4ed4336cf51a0cfa1ce49ddcc536762fb439ca244e6cea182351e57aacc3448a1a3452f162e75152e871d6794b0fab3db4216a29d9699cd0d4b3d548ab2d4cb88d9eaa42a68a1769f2a67b5b06d2853f1516a08fa1a24215273d54b3c6748eafaa92a256d06772a373a18a2afa7d2a20b279c6a36c21863b9b424ece2ad7313242d2e86a99ea964f05))))))
(br 144
(br 98
(br 89
(k 6 11 0x3fd4d3b2d4978585072fa4852dbe7705024e9b7397c3c62d064144653e850998ca1e13e812660b6123d1c8c849ac60a2bf610792669b730296bf615ccf30528e31973586770f4651a2356aa7)
(k 8 14 0x4da949887d23d4ac909918c4795d4a830829954a297050cab13b84ff26a999e8e16ab10c158c3d4e931053b84da94cfa38a526daec311a9f8538d6625890f0a4a9b2f9dc154a2629f98c1365f9fe0c828c643c1dc6397c1706a54194b2ca6d1425acc429d1acf498a5ac42f99e3648d52a3a30e29ecea5a6cb461c6b9a96369b3b1616ca92ad8a9b4cbd4a67c1421ece6b857538c4e1d670d731cfcbe23c31a9cda51ca767b26a62945355b311dc6496708331c3d4a4b44767d1c5294d98b5d868114236485648c94fc6c972968c3dce32284a98cd46b642e902a9828b3943833135328e6bb0d934d36831a346c8c70524d821061b5034d4a420d0e66a3494836a34c315283a6c3c2ecc61f58641b242ee922ed9251ca794fb0d353b02e65346d34db2f6c8771374754c154a9f))
(br 102
(k 8 14 0x10520a2d502a523a28e4faae964754d968b315396a5f6716652d4a2cd5747828a789f9e98527d1243844acc9f1ac87962a5a4cef6713d224b159a9eda1573f29449a24529dc19ece9fd1c588593654a3042c829d3d42a582a2c2c52616289a385aa24b0aacb153acebe8d01025f9fb5c93514ca2cf4735d4a17129f658ecfc2a623d9cd79ea956a2ce55962b31620af4746b0464d2611a933b841dbdae126419945aa268ea59688f145b398c2cd6a57e8b2909360966b10611266712677b38b36ba961e0ab47d3421926a514bc288f126a5a693930a97a4aa54a6b6770b1065bc966a52b8adb269354ccf4718258a9e0aa9062f069f30e8e2ccc31732e661a269a51d7330d820a797dcd5b59a7e0a51c2aa47a4cc382b053f1558286664d5bcfacd6319)
(br 100
(k 8 13 0x21cb9d351b512a60c3c5953b3d84a9d3ebe197afd4d368b176a39aea913f296b3ae74d2e687a88aaacf5f06bd1d8614f14f97afd54d7a9a6d16106bb14d6183091ecf470ae08b26cfac320e8ed754c7452a8e5482ca6b9fd9cb394f31af8306cea91862638714f67a9a2d19968a9136468c3131c3acf53459535f14750c664aad096d9ea654ea229d1a4b6321ae9b0ce6b8828f11aa725a06119e7f47099c4b5c828309b52b0d52b513e2256a2cf5322ebe1ae618d7a9a2c2998628ea5a8a7d3621450ab63229452aa74729d5305)
(k 8 13 0x3125d5495aa6a94189a79754a0a3b5c24ecf2d54a95560a7b6849cfd312e93196aa56b1d0a7db65e2ac508bb264a5aa5128da6845861a2ca2aa69a8d1425acb59e4bcb0cb441aa62cebb2ce7745d7c1569353885536cf6d0d75d93e35cc345a6c2a74fbc84299ca6ab677b3aa54b0508db48bb5c95229d4730e1e10e3bd9cab8e853a8e166b18cc942528d21ece538b129414a5a56277b38b3a3a36be514b18ccb55a0bb1d5a85f11a7729c59e979308d589671ae9b52d4c11d1a6bb0c8e96d2cf51318469dca749847a34d761a7c23526618466fe28726a9a4e8e2b54ea90de0d2714653e558c35a827c8f47568cdb0c9f156358af4746ace0ac1))))
(br 89
(br 164
(br 102
(k 8 14 0x14354ca1ca41baa5a68a782cbc8a9bb2714d8a8a735c2c513478288cd343c852e7e7253429d1a49e170305979190df050a3c14deb111582a942323753aae76058c65571508f55b764e1426e855a3455ac632a711a234b18cb5c163193767670846a2a47a4c3591c46962a755c9f1a6d10a0a7b0a94a1a4e855581578d46d3446b1467e9a58c56324f4c57d89dac43ba3a4f67624c62a9e9aa524e8c92729d1a11aa7428a752aadba9120a376be0e146dce4e2ac77127aa95f2e41482ca4d71c257d5727ad88d0489dd1aa508d4f91c31905a996c6e84fd1b732992d9e93f57e32ab53d144bc9f31896d0d2608f4e98ac30ad466869fa38a5030a84deab6b89d83c91a774982851b4d55e7c234c65cd3e55e154f0f)
(k 8 15 0x14aa92745a4b14ed1c558ab8a85165f2d56b041e42b4969dece8d58823c3c939673ba0c59cfba28a9e357396a365e4ed2f169978473fcb458ac25848f4713a33cb13ca9e0ac52a62a5aea38b9b3c3faae4e152d705f49956a7156ad22a4ef4a18b5f1735bc673b36852aa6e277b38466f635ca7c58abad843f2e770a93ba4eadb3e8c1dd52ad866f2e7724eadb3d4c29d0a2ab450eec5588123673bb1411d49d9ceea949d4b739789d1529330c4698a4e57354ac4bd86fb494a03f9bcd2ab2948f470aa2bf533ba3215687ceee6a70b9a34a63b8b18cb5e0a2b422e2a2ad3ab11058aa84508a146d442e6578d305296d25943ba961e2e753a28a7476a233e5ce1e41c4aa41564758d8ba398b13f4bd57736bc642c741c3869ed25071b63558a0a5eab0852454f3bb9c9e7add))
(br 169
(br 110
(k 7 10 0x2b44189366899829dd3d14ec389ca8493a7aa982b3c5cca656820d229329cee4e5092e256ceea96685152f4e4ee5b828a2dc4b98b604987ee67748807ee6775aaa67aa50792a4ee2c2a724e0fece7708d13d2706d49d9cee33af8a749d3d01f99ea7b0e6c3f8752642a6eecf3bdccb62658705b54ace7707346b5cdeb1)
(k 8 14 0x2c258cb40cc5b4686ba34de2141b4ae3fa342d88d379a53e15f3fd9cd72bf2761c149283c93a5782856c9496c142964a0daa2a4c4e9fe0b673bb84a685c9b5625052f5a8571ddf60f2a703991c5b538969e4b5938609a4499e4a76108311e4ead069093ae92d409e4a61a44ee4aa0ab2276a0e66d2792825ce5a92aa4da7782b1429e760db3b14f5f469529692724e771624fa9c24c0dee68d3b82b9dc15d624fa9cb61dcd73784e6ce6b85b53a3453b1403289cc8b9d05593c8c28af9068dade667327c69b4b991229e862a457d1a0ee6d41c9eb74582945041d6e4a32e93b39ddf65c5272be2e28357eee24ece770ee282810c638dc5121bcc2b32599c835d125719756cae07d267754a956acd))
(k 8 14 0x1598ac649e848ac55ae112f11ab18c9f6c5091b98a9152795297329d2611aa12d4912a429e8629ee66b559454e405aaa6ce933b94f7308c83f35a9ee6ab978316d228a7754dcc378b39dc6615fb9d9ca7498a7244a955e643c8c52ce6d609390f2c54893d28a629dd536558b7429a8d066b18c86f6e83bc95f6119a391cd70a623632a75587da4c7dd9c2e68d27d56ad8ab3ec7749c9c2acb18cb5c2388d02f8d68dc2c6556a7c686e9dc2e7194f91c1267792bec1adae14ca8b0b1953aac358228da5f4984f9ac8e23435c65ae2c452b74fb3b835a4c4f91c5441b51b858caad4f8d4895b5ccab28efb1ae4ed6252a52dd0adae7410d64789153a35561ada093b88dcd3e2ac12727a0a523358c668a09354dcc5c63b550eeba8892a6e7410be11e4674747238836b87353aad6acd)))
(br 84
(br 159
(k 8 12 0x14f5f19e12d4f9b13653632b391914b9499edd14b9eb254e5cc4fd2daf83173329839e8a5c764e1ba67119c1a3daeab14b3ee7a3ee5e27d9a4745a5921925ab663a26ca70cf4b2de6791d278d6ab6ecf4475b2366de27cb2c9cd653b368663042aacd61baab8e852b745a4ad6486be0c339736baadba6b9e835b5ca2b146495e2e6d755b765e0c6d92d40ead98ca7c2182fdccd6a38234d74517393b64ce233451839cb65aeab66a0c7d84a7275b0d9c1e2d1e16ab115bc994ba1a3c5889eb64b52967de24b99ad9a5f938cd08d66bec94835cf63a3648ead54a2774523a91276b558b76ce2c54b07c52d631919afb0336e267c483593ecd106c58c883263736e9f77723a335f61898ead457f06476e6b16ed9cee16a4ec6b6eac40c558a44d96ed2d4e93)
(br 97
(k 6 10 0x14a2ad825146b8aea3a95931d14a14a776cc144a46782905a6945608a3d0c1264499c77a68194ef05add9d4acd25a989276784db243bc154ac5)
(br 73
(k 7 10 0xe10a532b145969acd02fc74635583599487a2444a2d62dd1ba374ca08f6eac60a0f2b162882b34dd21ec119a3c90f1b60a2444bee70f6eb154a77116a98c1306cd4f862c14d943d4a0dd58a2c3759a4660b431164fe0c7dd4ccf470add159a8e8c518b6911db9aa74518a52b665b2713130448b75624a479a586be52dd33cb3d0c1bb0533cf231dce1ea7)
(k 8 14 0x23ab10ddb3c14af9ba1924fd1c224a596d9e0b690c52959a09f55d1ca3a960ad9336af827d56b16b8cdd2cadb364e065276896eac4ad853ac432aadbacd2b66ec16cf45067a9d2735864c74214d6476ce464ab6bb767a0caab0ae096e143799489c4a3e8ea56691d1dcb38ae08bc5ace6f23d1e0a1ac96a3a4a51dc7c9c295ba089a3a969acd15fc18ddb397b0ab6ca1edd5349ca7769a3c1686364cd3ec9eb245293d64b745cd9e374cfc383bd34448ee53da6ce3ee8f05a998c4c431b75922ed4a23a4f5582260a3f862c14869f3b852a2c6308294ac94593e5713e364ab6e86c8d920cf49b5291e8e1ba6b4f4314ddb9cbca3ab6286b9aadbacd93852b24978214d64f55b749489f97b1455b35ae83))))
(k 7 10 0x2cf6f0c93598c49d3a455b23648ca4e6d66aac21d89167438a56bd45921dc5cb5e338305894e29e4f738c9737da4c2c58a3159a0bcb998d920ad9ec95f7530ad6c8d9668ab24ad749c2c452cf64b69018d4ec1b663b4b64829d571519b4d19a60ca6320b149c95f743)))))))
(br 157
(br 89
(br 112
(k 7 10 0x2a7394b4316ce1e4314ad9ad5c6698aa7928cd1355699aa118a2d33f669e64f0925ab195b9f89e8b1d4ecf2d07766cfd4e25a8d27e8f11093b36922c74755e6a10997c9414f2d97b149395b55cee5a54553b367f19)
(br 85
(br 102
(k 8 13 0xbd83fc153db1c9c8ccfc52a0b2111e39c5c3f88f2427f2188cd3490c16f78b08d23e4e495190319e47fbd81f043469fec72753823f270529c93c264211e58c1bdcd4f270a3a3e4e6b8a6a3493edd4f199f88f1ce2e6d11e25b213f87f939ae1acb19fc7324a446333f08558c854f5f08cb5c46a32a70d60429ad6252a9ee7271b92710568a32a73f9171053f91942922a73990535c87ca4a3926454fe07c7f53c9ec749)
(k 8 14 0xb54683f97e0b4703fab5624548ac66421cc2347f39dcc56d1a17d5b932fe2b6b735828dc0319b51b052f92111921c151e18c236e6b7882a36ce5f39c5c06d909cc9d8287b2432f5aa9c13ab10b18a9c6325460a0ff05484454d682d8c234fe5048d2f9cc5064a18c275627f8a8575525ad8c4cd444d51ac1828dc4e8275631908705a38b56791e4e049cdb730b93e105368cd1e430b3eccb38d7732f9ce2e1414bd3b154149a873af88d2947336ad54ed111e24f0509336ac48656c4d62b671672f8d24313d8aa3216b3537b5c27b154689798d438ca9c2c59e1623753811a5f36da42f8b10dd4e91358b14651f27b18d713c2466a08b458c80f982910d71193591cbe9d8aac46088c9b48c9198ad253b05bd8244becf0b9cd4cf2fc5c58c245a3435fd192390531a9ce6dd))
(br 135
(br 88
(k 8 13 0xa4ab51b1515a469859a822cbe8d8bc1422d5a1729d3c8548a945a342b62a61e427982b4445d1a24f17484da07396c86be5ec97a4f73127cfd0c4f64f63a4b349a9219691722e77608584c1d0e6a7745cde1f42183ec12871725a4851782d84455226693596c641fe6a1dd1737ab4f2c50a9948c38ad92ec727ae94335d271ae22d4e49ee787115bdb04152d7bf82b68d35dfc812fe0ef7fad9eccf93d8e924b55d18296d8433c9691e8e6bd0ca29828aa5a5393d09ed8d26776b99358c609ee4f7f9a821a648b1cc39917870a1a4cbe28b5b3b8772195b45b062edd)
(k 8 11 0x57d1a9081e6be8d9ead48b839972489e642c501c6ca2b51a79ac89aaa51515146e2422d4546d967add20a41466e0b5f04ec14f6999a8c5aff270f646c14545ae1cd4f2fa491714f2f1518bc144b45692d56ec27946c858a2c284c84bfab60ef27b9893cbe8656c8aa7b27b1d259a54493b343dc152f26aa893ab525e909294868e8b9bc2a2dd9ea42129a4a759a29e0a8d68a942ec2198c378b8344c63f90c1fe8f7b08d4158abb2385354a4318b5b19319a79b9921adc9c5191a334f233521add5cee077938791dc677350c242c5b9aec1ae0a1832706ea0b35c7d352fb987f29327a1ded4e9f))
(br 55
(br 139
(k 7 12 0x316c2bb18aa1d9c414a34f95123882c96a62721769f2b660ac6430529a0bb5893f21adc67676f1195d8ad0a2ac70719adcfc4fcb5a08b531427f2558b36322c40db393173f58a2dbb9b1091628cc86de08f839f890dbc23321b7a7ec551dcc4155320541468b3aed3e20a5ab4482a326e8a5669cc464adb77068b238b513d45b742666a9c89a98b2590c1490976b9c676787)
(k 8 13 0xcd35e359268ad8c24d9a67ad4b7abe27c4558293bd868ad44e64a8a9b492a2ab1099294938adcec705062a6b3f18b2d888b9b14bdcd62add036a6aad1bad18a9290b5b0dfe421632104851ab1adcd63218b2122abb13d4848f5b12d9aa437fc393525abfc86be2f6dd2cf2136611ec6a1c644d6335f3bd5c9ea0a9092156d43242ade1c51a5a28d7b90dcd6214a8b146bde2c4592dcdd0d1e12d4166b1527a29214d62cc6e77b82c86fe414b9c648c91582d8c4c919415627320a4f90511f1958b3422c8ad0c4c93f738c8d1857deee65cd7fc3c860ad12729688b8c817d16b1117878ab748f4713e4b52513f354696a45448632c1222a4d8c4e5218ca7c88a9290a959a4b482a6b19455bad7))
(br 175
(k 8 13 0x4f423446c658b2125a9c92d3456a16b0514505387ea705938b596b36222a4a12528d3142ce53a2d1a2a6469e58a6255328429e9207d268d66c1642a50dd163669bad72b8cd05790c1422cb191945e159a8d232a1127469458cb754e24449cda90919499e4ad96319aa72985eecea71f854afea701cd822f93d6cae24e6bc1456cd71949a34ee1b46098b210ee3352290c646687790836c9d2d07736c94538b3a2cef2182850d1e5729cbd8cd21817b3543459de328d2841de4e9fa5a4fe32dd198d11494fd9b190bec859a242d11a252642cd82848b14938ad94e6b0ce7e90b36328d27e0e72d90a8410566c9d2d369220f268a7e6d27e918cb748eb1)
(br 185
(k 8 16 0x416f6b51ae0f657ded4e12782a341272754ad4eecd1721e60ac50a4cfd2d88b740bb939ae7b03460aa91a262c664e24e37bd9426ea4cbe0f25703cc860a6e8429ec336323060a6ea4c6f7b28d4e27e91059d2782ded267925a56c46526439384860b6713f53c9ef68d3bac45a8910b128e328d2d58a49c939637b28dbacf1a260829e4ecd8c8b90908dac13cc145394619aa7bdc651a41429ef6cd5087914706ea78a8489191ba9e4f7b0d7a396f3ba8dba9f07f588a08b1a3c555a4689f152546428d8283b952a55a848c644e9524fc3687f1cd63a49ec9095e3262e5a8d08553844633493fa842354e286a7398292b146c14b53ba94508798284553f3c93f4851b1924305bda7d9a1631919a8a87990858da4a2a643ba2290ae65a24218c49d226b9f9769f1153c849d22779fa0a1fc73c3ac6328d2d58a47)
(k 7 11 0x16b3d022e4ea19e8571178b8cac4466f69f16a27e0a177a364c2c4f213f39ac49f46d6e32c513549e2a17c2ba2e2e26b152125fe2f279e99313e1459ae0d1f5b8cb74aa868d1b2111a9ec9e0a15958e92a3c9dba454cd09f66a344f814e5745c851b052d403594eab27466f649d16ddc58a524213ea72ee4f0522e12c9f096cf93b76ced1)))))))
(br 104
(br 73
(br 85
(k 8 12 0xfa7f13f39a96455091b782b053fbd83edec5aa433fc98bc98f4feab735fc8a86382d9ec65f17b4ff260dab5b1a3c2aa2768f732f8c117ba19e51e2866f046c9ce64fe96264236424164e6dbdb265f147bd836a344850536aa45493f268f1bc5c2c65f93ace11f271ba49d9a7104793f269b9f87152c1b51e0e66d38e4e2e87136244609b46688dc99e40db2f608f22b143b2a82730cd9396349e861e4b21b51e4331815b0f8329652f278b11b67017d3617d1ab5374b23347106e8d35dce7ea7)
(k 8 13 0x162cd0b166a34608b13cc141dcb2152a52b892cfc54a94cf36ad49f96797b740f6b59f9ba1823048b90a34dd13f88a42b55283064ab53759e14a90c14dd232a1927484fab50fd7c04347a945893f19abf355a822ed2a514ac1162a694a62ca560c860a0ee5397362cd60cd1f1945dbb4b0ad27e8aac59a316b3a2d510d26688f52b041b2c15288b58d6315828848d6ad0f236ac5ba2a445521a89172a49b9f846b6582a507d0fa593c91962c6d1363bd7e7eb15a9bc27e67c655afb))
(br 161
(k 8 15 0x16f51c49e1e29c22b6521e8dd1d1ec627087156a78aa2e22aab0a5878cd4bd6722a4553a0dc7f60ded56a793ebc22eab8a88acf505878a9a9c43cab8bd1e4f9307d9054fdbca78aa2e26b0fab95d27caec3cae8ee1ba8ad744f6bb9f4fdcc45557672cecf01623bd773e9f8781ff376755d6e4e0ab66c9d5d22a22b0fabcd4a38ee17fadaad1f17c9814f6514e6ba383655687a9f1e6324e7704c9bc8f29c538cf93aae2b67b19571578ad1c8cbec414cf2ba3226b19a386ea0b5d22b4993c3d164321ec8a7a828374cf58cd6324265257e4a105b287da1f35458b1bdc568e49457a825ccfb4166b15b38648ab9cc9487ace1637b9c90fabcd62e0c93759f730876ed645591743dba15f1717364a827dd9e2ab12e659dba0b164e24b3d062b3d04f6d28ac5e8e10e3343cb3aad4e1628bc3cabadc164e73)
(br 57
(k 8 12 0x87a2c49d573f30e4f64e2c49e90f872ab5727a82c9e6b7f3ec4c9f62c60a19a6ece509949359285ac5431b742828713b3cfb0dd41622163894962aab93d9c5260a909051153754e5d99f27b384166a8711e10590d6d3717379051ba82d9c49eb629d27aa909b3c94b39692cf5b82c86be7dd4c5554ea393f8b93d2f27dc144ca9b678a9151633f59e4a1054dc5c828a3c16c37915eafd9e4228a19e47648b5566ab2516a15a47648aed9d62326422ceb10b1b3d067b150ee10f676793d111b39646b53b7417e2e2aeb62c57614a15e609dc636ed54198c76753c164f73)
(k 8 14 0x49c49e924d632156b0c9d2fbdde49392f61c334875284899a1ba5f35e3d572753d544a54e1ba8aa9e4e1baa71559ea0aa59adfc93a0afb03748e375572788a125052f8ad9c9aa0a1deb629cafa2ac90a7afc145ce2a5a9152960a47b3857d7392a9c57e4b6745c53976222a7af83754f11a58bb0b3a9cee414675f52cb252ccf4fd7359c8f27aa84166b1515759e0b2145c56cee416cf273e9f6037a2456c5437b060a29dba9f1f615ede304dd03315ad54ea522a10e4560aa71058aaee4e5852515182d351590b24c753))))
(br 139
(br 161
(k 8 13 0x51ccd28ea30a3678dd4568f9f1160dd5899a8b398cf51d5c8c95967961b390533d3119f67cfebc504bdc1426d9ec914651ef651f269f8a882b04456ff4727acf19e4793dcc5ee7233c56db305334dd938cd146183055846696982c66f7392b604fada3f2619a19e0a93bd8cf51c9d5206d33e4c5cf269c89eda57b28e4f474faac0a3a7cc903cab4dd4dac62b590b48b4a4d52c1d4947546e7051096ecf662126b105651ab149dec829165181dd829328d63832f633383aed1c2b6b25968b7f1ba31732848b099116b8349ac50560d5e6a28b0514958a821827782c5422a77bd915182529deffbf08aa7b5747882a7bc727a2737b82edcbf470c1c981b67b9327a829ba8b218c9374e75b08b9eb3e4f0f)
(br 169
(k 7 12 0x1176f09b4f592bb02147d82aed3e08aa7d76c924edd4594c374c9459cc4d8e60a69f1ba3060a4fd7f2ffbf5899e931621bab11ba649dd367322a4f84553f62ac52667a8c67731050ad8ab2424ccfbdb75361bb055493f1465fca33bc558a1933f08a905929b27ea928219b419fb164a29a9b08325060ab6de1476fb996f56f0f05909bc5860a161b3c14cf06c9836182a4e4f4b)
(br 81
(k 7 11 0x90e1caaa3220a8cdbf5f8313a8482668e6cc1436b3726ab22a6682bb3cb7915c19dd8b0f22a2aeaa33e96125b4b27076722a295274560a262b124e9f09bb79274fc549f95f25648296a30529a87cf482c649fc95276686f2322c61e2433f92a0a5f08ad46fe234336ba7c21ea53c96a45464cff064c40f61f151933f08ac1498c3cfa2c49f4290c4162a2161e57b79dd8b73)
(br 73
(k 8 14 0x82cd67284dec0cd58c96b73f24a2ec8ca7d1e20a62aed3615a9ec16cf87066b060a2d22d36160c16434b0a8a96ca10d62105bc8bb628aeb70f27a2c30590860d344d5635908f4e82fac58220a98902b12b89d304ef570a2a9ac190862ac46859a4f93d6e1e414cd3742f63747823c6ea24da372f866a3d7f0cd47e2c4851e23e7a28446a3e326d33aa55793093b34dd5584667f2124acd27edd588c3c849099b3f15b8298b2717f1426297e4f932424959a182a8c850f82dec536423154d9ad2d5227ead2d43061e43c315830534852e6b83888546ff0fb2a82a513f9290908c99d6b3f6293f6e89293a8d0f305232b53746f52cbfc3d82b13b8a921ec112736a1e24f0592ac443e4f932429f860c149fb7490a7f1919a1f7b21e18b4d9096793d2d3f73)
(k 5 9 0x41458b7464aceaf050a352782992669096eaac56847588b50fab121860ac59e19e9b2355e77)))))
(br 144
(br 169
(br 100
(k 7 10 0x21c61d8a9b14ebb14b3f817a154a0cec555cb3ae7275da7c52905a58ad0f705afa2c538a79f8af8dec55d86f15a26e0b5f459cc4388298a33a588737a8c59cb3967b79bcfe153730c543d2d5724a41515b3c9d7601debccf6710598a7a316ce4942b60b490b55150254b16e6332ce59d27b98731368bc391d4e63)
(k 8 12 0x13d4d4810c54c84fb15624d4c51361b58a9307962853b14e6811368b5293d53c53ede3fa7c62a9c2954dc5d5cb48cd31535a6d9d1a15735db2a52d219ea362ac4314a5b28b098acf9aa056b2d056cc4f24b5521175b4559a234b39bc46aa5822daa6aec47b3435d761b2bb1e4a625abb39b145d9461dd572b72749aa4a795a2b7616c94f14e9b125ad8cd4b056aeece6b9bd828b529730a956b34568fe5483654b6130e93dcea2152368a952d3454cc65ac51675d8a535cc52ce630c679234294a62b452a4cf331a585b7166299c3bd5c56d26d737b053f05))
(br 81
(k 8 12 0x2042d66b1926a5296b2d1568a94735c46a9b6153d4b0512922b054f90f24a96cfc4651715588829dd671270abc5e4e8e2343baa7068f0ab54b5d4acd14a4165e296b39e48ca5a7706f5acfd62152a50ee6f23220a6152919489328d4fb140c5a5d5cd74f8d733d3f0a96baad0fa794b51ca70a955a1ed7c58c507762cb6ce18ab118a9f2ad0f09f96a0a55a1f4f0b127d5687e2f2625ab529a98c1426d275283b94f0f1bd5a8b1ae6788f35c7752aa7462d45aa9a98c14428b53167e4b462d353f3687752aa45693135d4a10e3b8cc6f62a7ee6c9)
(br 73
(br 185
(k 7 11 0x11ac12d482b348281dcb3056099a24e770f70562a9425aa52360a4fd4b35d9a16b3f12d59cde57452cb4f25a9dd8ab119a4fc3c9194b67ec558a04829059395a29415cf21a55a0dad728436ada79528368aea146c158225b050a1828a146b043787f50ac59a162a102154ed98782454f878ca344b4508d946b04da4c4c143c6f3f83b9b4a114a6554c158a9f)
(k 8 11 0x21e4d4a596ab440ad41aebb5286355c1419c5598c529de0a234ad1522851aa5458ad21e5291a35cde43eb7054fb0429ca59575146850cfc8285558a7e32232536973f0abb384f561c5d1e966b90d52cd046c65054f87711aada7e1e4fc46a7c68cee4fdfc13ea533f0a9fd3e96c5046cb55a4d4815a85aa94a6952ab82853927278c70520aa5a2c58498e2c6b97f53d3e0a24f0514246d3e1e9f6083069f0529f0f1525a9ae11a9f50a94bfb1618305368d7152a7edc509b61e5fc22d438b35ebeb1027f474799cd754aad9a0792d5623315b9f99e81054dec9f8288d0eeb12c29fbf9570ee9f88d4fcb429d3f05a7d2c0ca571dd4a1dd62408671dc508674a51b4f4fc3d8b93))
(k 6 8 0xb517929b6782a942354a19c8755b341e6624667e14f0f1622bd2d97c154ac51319285d2352d5a8c3cc45964f3f1199fd146ccb58a56c97d344d86a3bcc60ac9))))
(br 84
(br 159
(k 8 12 0x122931673ed4ea30a3968ad2aecd7dc9455ac624ef6375225852551c9c668a7b983254f7328e53d84539dc89b3818b2596cbccda985ab1435c6d2ce30ab9c9d4e7b3281b58ab53eceecd4986d192b51920ef4b1be5ac50ca3b8ccc94dacd51c449785eee62b72735d562e74528a16ad6d7e4a7b58b3424b2735ee72f0d9222b5969739ad2d261a735e6b4b11e24aab6be2c314628cd4e1623bb14ab939350ee324be330dd35838b74beab6bdcd4719)
(k 8 13 0x10f21ec910943d4a50ca34669a24f0f25319a2b34a086b86bdfe52931ae9793d5164ea387939109b2cf450cb1b28d749e53458cb7415b5359a50dbb478c92f28c97e1c94d1e1f0506eac63254c6ecf49e967528a5c484954a8d21e9fa1927496a7053180d29f50b145fe32dd18a2330f6e9e443db26ecf425b0f2d58a5141ad47bfce41a360eaf7f9498396c3dbab10c12fedd8ca4a3665a2aea7ca52d8786c8c53ecf75b2e6c193c1526464e110f9883cc3d4a0f2b154d9ec52c628ab19688d27c45894d16c65957f60e5ab187b754735))
(br 154
(k 8 12 0x52d153ec3654e8ab746085ce96c1539764e64a0fec53062b0529658915469f63653d2c44fd63156e856c54c1183391578a9156cb140bb6ce1e2b498294c20b7b8a8c122a87d1f264141b60ac15159355c3062ac98dd4541de2b93c1811e2b8325b93a3c3c874320a294879b55a10550a94ad6c8154da2730f0da879c53a4645148ac5ba43c23288dcc796ed2c3c887945bab111a6b8ad1e43ca354a2148d0de879b2a50de5cc989a61fb72b86cc9cb9a334b232969bc2965a93c3cdb0560860a7f19048a9e23731b21bcb9c3c7f24e879b582234654ec14424da1bd0a375221ba829bd82b162a4c3694a08f528a1c655b156c91528e59cee6f27e528d91bd0f8aa358a35c272d78c87755cd78ae0c59cee61d0e066b108adccd6ab6bdbc9c9b24b53f8c86c8df731226caae2a87d1dbaa3)
(k 7 10 0x6ec9c29f0e155a58aad2ee6a793c443352d508c56e9f7150915c8a5b2576151889594be2b87111b9c9d4e631b2969ba4b4dd888d72f6cd0f6b18c862d9c18addb39dcde25a55496b15bb1106bd346ccb6e719a58c57da4c60ece43a4e384cd24edd12d648979272d6e88d1ddf6c588888962dd16f3bb24b39bc46a4eab3ee2a35caa9574f0ab6b9f6554aba7e8c92a5a408d74689686b55b5d272cdce32a3)))))))
(br 161
(br 139
(br 147
(br 103
(br 165
(k 7 10 0xa9141ae8595b2d116531aa67a2c4ac8b1b2dd40a9949aeceafa2b746e847ad4b11226b6897759c6ca3c55986b11456e9ac32736a354c7411b1d6086cd046cd15022bc19d27671822a2a55aa3da206c8935adc6a31d03e94b69ccaa33d057b46da2a28f2a2d18e8711b28552d04bb99db2965b49655def24f4d9344c1b8d155305)
(k 8 12 0x15e731362a5479b0930bea3549a37b136470dd3490dad8599cc47965504f3c39e8c5102c9336575181cd515a9b35b16767c2fa8ed7732726c86757f0c409a22d48e22caf9b82a0c1e459d1e2c2d9c5e4c598b4a8367689ce7a182732d448a7e57b75625042fb2546324344daa92d4295b24c4d1ba9e48e86b1471d6c82ce6739ad5a35104699eceaf24a1277b5490d11219d2647c75a2c182aac0c14d9061703060a634d91f2e22c519061711ece0ddcba2cae082a4ef62f13d3455618a60c15265853d45d9cce59541046d457564a8c22d933d18266c41d64c7dad1a3145493645b06ca36683050a3548b3ba9821bb6b45ac4bf0f))
(br 173
(br 165
(k 7 10 0x5c494d94193b2b745f5596556527bf027d061998729cd9290b4df67b932521dd879bdfd5c0ba90e8b656883660b71105b8e4e7b6708620dbf2f93d4994520a83232668a586a4c19e3206ed963267bdb0f5e20a11eb3b74cd94d142a971c698159dba06cb0f330544cf76641428b296ea1a82a0c414eed48dd8cb0f3777)
(br 135
(k 7 11 0x16b2ac862124f49b344683ce5d3f5906627cf2c908f19d5606ea89822f8ceab46866aea7909b2f89333b06ca23c5ec47e3d5c2383cacc679727acdab2b2d9d3f0506696c6b558ab0bac5466c9374e62bb2519a22dbb650cba7ee2415710cd31add4fd9736331abcbacf6b20a11b656ad9aab218b2b14526b2326d5c953db886acefbfb2b3526b1)
(k 8 13 0xdd30e52cd22a4a4d16e9915d4d1aa8c5334a2b7632b1064aa40aa9fba95745ac48622c295529f61c142a643b26b20c9364bbd17322a4b5bae7445d960a125ba957a88c33989f15a57077b3b251705cd86490f591296e94a5ad933d169549b227ca2aae6ce653b05e1a0c16521aa67a0cd9eac422a69b2d6430e8a645594f6cb2924a8a98613a434f89f3c86e90d6243b26d20ddaca6c496b22359ad12ba5fd9739cf6aa304c9162165cb8cd7d16a759eb74d594994b363218345133512d26c8cd27ad9145249b3994e8c327eea099a2a252560e746c9192a479ba94562d751a1a2ab208fcdda64a6d60d942b2cdba83699ef616c870c4a3d26675a9516ceae0aab)))
(br 163
(br 85
(k 8 14 0x1ac26cdd0aab06eaa8ec4cdda75a302d91750db05cdda732357591bb7520a8ad44163654173769db97c2393d0b163d65691694e9931cd837522b512fe5c1e5664e46cd7551218b98d65f3980a51b90d15cba3ccd99b312cdc576e11aa518f15cb97d476b08e232671ad1e1b266aea791ba136ddaa86ea04dbb1eb29d0b106f0554b04bf7b0b2ce60a20ac1c9860c16621930d0b2ce58266c3389b2fdeeeb05b48d135773105baabac9817cc66bbda7421b26bdb05bb7f)
(k 8 13 0x20a9b105cb88ab2421b7536690b16685895f056ec64648b5aae694660a83192418d60a36498c6094a930cd962334d8a8ecc63115648cd463563349f1c475ba20e0a21c6e893608cd62066a913d4c552a364edcbe0c64997c1928adad06a314623893c98c72fa1c2ea692d3196e858992698a86eac418d3f05608cf2e1bb1906ec54cd34dd4baab282d444391c20ac14653e464457129d5d46eb056226c871829f648ceff73083198d6126b12d6464c119a7f2e317050a321e5c588b166dec4644e1af16334b4a7419b0727574786319aa30a91529b19882b2f6b51b242bb2e204a315c665cd7b49ac4bf0f))
(br 73
(k 8 12 0x1195048a95d5955360c14465624643b8bf0560e5c23ac14fe321dcab93e4354e0bab105c9a0c589518289ead45c683050669b3715156b775280cc6ca963b712521755756ab18ec667e4740948cceeb18ead4a28b58ec15834b22a2ca26ee33114934c558a0ef596acbdafe59d5914b7bcbda421aa4dd4d2a2c559a19a50a7c2b8cec32c419c19ecedfa7e0a0ee3cb3563651718283b91acd58d65830f14b8e91582894c3463a1c15b198eac417d6606e5f19d5305608bfa1c415820e31522a60c14829834bb399c3060a5284393c21ca5d599d6a8f688304962a46b1ba3c8c8962cc3aaa46e5f05f38a1c5246d6097b8a8b2dec2042cb3f9eaa4bf4bdf8d164c68c542d6973fd599d9aab)
(k 8 13 0xdd4246e947752ee37452a8c87053161755460b9bbb91515531f5152c16d683064cf43367757c1452967710c9518dd3990e6909f6ec64b609d3b90e1a546c9142518a33b8a343ac421d829f1985b41414aa382e6c9e8e60c9a8cf51551dad077316b4f84fdce7a22a2d7652d7596ea2d620c1b5a2ccdad68f2e69f828b9ad6a51595cca8dad931551c3c375163750e10f3748643d66692fe9fc653e18b0f41482a1f1515a5ccd25fcaeebe32dd61882c548ab44a58b3d062acd23a504bd98f593a95d15d9e95b598a97f2d6acd9d7b15ed9828549b49123b090861626c90eceaf2e73fb2b75566b)))))
(br 156
(br 110
(k 8 11 0x45a6ecab108ea999f05169ae952528b1ac969664b4956a2aa60b3d058acaa52d4cb94b297659ed155216b650ab3073f550d615eb11524e9aece66d15a21a35586ca4828bdc14b14681767867d156d1562357f4999f5917ba290f6ac6af237bace5d5a1cc8b1820ab83aba7f9b0d649dec55854aaef6cfb088d1e4bf8ab46a1c0b5b3a3d9e46ac5a3352ba22e8aa09652ca8d060d75bfc3e8ab19a95f1356b5dc1675da3e7cbd98324d9a11e6b32e9f45d160b19)
(k 8 14 0x4fd0e52c67c654735175b085ab3e33050b1a288d05520563455a833eb2a58b10af52d9f770eb3f5a90f8acd42c68222a792c61f25558b58cb4443c574ad9aad6b251c55a4d0e186ae9dc2a456cd61e169aeab4cacd6332501e55b3587c55621362d22d35f2ab353be5c67d854b0d15d449695df2e26d619a8aed16328d28e0d2930da87c95360ac2121e3bcd72e22c3baee998ca74319520c66d0ef0f458a94646a2d41e5170f098eb6ca564a54c7566d15849b3c98eb445e5f1216267cc6d6ad82b0449854a4cb15661e2942ea93b4aa434834a272e2ada28da09695dc499825a4b49a4a3b051397152ad82814a93a5aac49854a94afb4a7eb59485893a51d5e2fb47598b4d1c57cda9360c1632cd))
(br 159
(br 140
(k 8 13 0x5dc549635f2a266dcc05f54b250aaaa8ad59acb98dd175af975556e6cd588acaaacbddc21f2f5f55a4c332548ba975a3775c56acf028d5675162b59e85ab3455c56d656b758e82c552dd1ba16383668c537458956cde59ac66a7a3271d126cd68975a4ab46e8afab3838ea068b2908f67894aaa2e71da8abb836485aca4af973a8c7428d454e91d5ab267a5ec94e059b5cc56e520a9baa4e3aab6685e6bf1d15f2af79a28a9346d32918bae82d6ba790da5ada59b7158c946e8a35ec4695f8eead262b2bda36b634428d6a6ca0c3667a51c759e30460ab411a6ba5946c511a9e88d4f516dd4f8b515a02a96526775ab04ae843ad8a310c8e869ae8cf0635628c8da58a5d76e63324a509bd26c513d5a959ae866cd68ba2b756335)
(k 8 13 0x126d14f40be93568d70d2b73519a9a86c8bfbf4999f1d05c6d2b11731d928c4d766a364b10cd366e21b25f55a4c55971545b2cf056b367a5d559182c8d963b29159ad88d294b99a260ac52607941b44499dd9f35a5ad457db2b99833599e2b75f98835c754b5a65233ccd971b9aab83052da59e2d2afd6ccfba857737695cc1bc875fc1ac45b71214b73bb868ad4a5afcf64ac902f99a93558bbd2c6bdcf0214568d7eb2152cd51435693af9ab332d5ed696d9b895f136badcc558189d5e45ae933326acd9b896554d6ebe24c59756d7b9cf66216cb50de4c4479ad56af0b2a63c39ea0ca2945ac8ad3459a177b4d942c6d2b515b428d7459ed7c4f56a6050927b69b2d2e5227b5d0d92eaab9e8a2a353d58d7c4699e2acc48936ceae7b732ba2baad345b2678c0d7432799b6b02d99ed2e6add))
(br 135
(br 154
(br 165
(k 6 9 0x14a93126c50d0a7c862c4796ac467268d49b0422cc1327794988b1192fa4c16319ded5d5fc1811783c7893b3e067add30628f2664cee1524597c31916314c1499df1e1b375306cecf)
(k 8 12 0x105d59a4d9594c98a3e6f06bdd84625326c82c693ab33855d04b167d9c569ba585735fd9760d649e91533e0a28c16375c09b498c241b62a98e6c425637b6289ea64414796193d58905cde6415b7b4f4f2828cf2333d58dd5bb5d0c1152a36196732f5f2c2c08dd61e0d622c55d57cbc9616043b91b655894783cdd14647063059e1b3750cf24f1233c9361b060a22c4591ec308d63582235ba424dd16ac1c9a4d620c549d04679675d573c4840a3c6e9825f1827749ac43c8dd47815516dd0dd45a3cae0ddc197d2659c570f2ba88b6097d9ec3e58c15d44793f051155185ab044651add58e0f3630482a7b99159588b56c982374d919dacb07425c4d92e6c198dd498834cc4b162c242c6926c8ba9ba6ccc559348b9cc55960c575757))
(br 146
(k 8 12 0x2ac52cf42b7515ac1427519baac4141a8aa54a13a32e6f09f5299e9ba8aa60a46562c511a82849da54a18c4793f8b11b5f14ac54e9052c515296eacd1a22a4afa76d233cadd14528a54eda41bc9bacc57322749899eb509b3153a428a395daba6d1715ba97351d83085275565add44d88aa9a7751b16a2c9012765b4a959a5d4868c5a6d4449aaecd867a6d8657c564d266e5ecb69828b2aa571152b880d62c1)
(k 8 12 0x595b30d1ba27d9315192a30cf6e95715b5aeeb49077ba9b62ab1064851d467936c54c1ba8c1a2c14ac8e20434eb060a13b1516a4ec145884d14a4ec360ac11625460ac54d851c3464946315631504eda48a9e6ea629450de4dda5830556ea48a89f6484fc54baae28ab15462ca5aeb315589755444e89d8ab7429315ba86be349ba8b14678a8ad226c3c9dc87ab0c65288527cf37b49b060b7322a5295d2d2a8c141369db48c3ba95b84c359216231eb57119258d7459d3e2e29358909b2aa5bb3d)))
(br 138
(k 8 15 0x6045855555a8b990cfab8b50b3d5dba69b98a8d9c2836738e4d56d116a568ad33cb9d1cc651d362c42c6b22aefb3d0b3ac8da564c61e4b14d84cd767b736e8b527a5a828f5a790daa5568abd6c8b14a9f4d851dec10a69b996755eacc6c9031963ad568b9eb418ee75d9eb7428451a0d5a292aedd4d7b9b16820b4d1d5b6489b317326d1ba628dd5ceaf4982cc4173bdd6433f3eab9ab1477b318d5d745ceb30d46da5923328d172589732b542c509b55b446753a8693d1579e98da2c9a0c949e89eb64639b35d1637b13d2eb7f348872c58357b98ab2b2dd06c9a5ba36557750da848dd1ba68aaeeb7b1b25a9ba374d206fb3e6eb757a0868b64b08d99ed74ac9b34515911a996086dae8c1183590d13c89b60a6410a9f24ee614ad155b66eb7b068d240a3b0b66ea83cd8d91b2692b2c1b9d5e0b35)
(k 7 12 0x2b40a5bbd2d26ab0633065752b24c9852b44b9aa6ae1a22949f54e0c6895293a5b7413dadc35921562952655eb73d6ecc414a6099b4b5582a8aea504f6d2a596ca352c3451706ada62c564864ebf3d0cdcd821eff83afd5cd5af656455cf4e21e53d4dda4689652a5459e89ed9555514a2aae9b2eeb398ed34b6eca462849ab74b558c13163335))))))
(br 135
(br 134
(br 147
(k 8 11 0x3342b6622164ac104289f929a5827905458389988bdb3cc308d1a5829fb4aa496b64305316e92d116c156b244f9c22d3713859a2c6316a3459152953ec99e84e75b8b5ec1baa9599252cd565ed936506666d1e2fabaa3eb618233b9a7e0b471258485f29d562d2849693cb0466a06e228c7922b890539fd3eab116ad9822e69b4f66371648c956c6eab7610c1b2a7a6468a334b1b04548b0a2d92a596da415a61b258263d65a28a92e6c1b4cc60a51ca756c5955b3170cbc668ad2d5a233db22c71509d5599ed10b54d8b368b753216b75374cf27a15455a74cda2d460d2cf2acf315649c359)
(br 151
(br 99
(k 6 10 0x131454dd2ac28d35c1ad60f2a728a10edf673188ab44c155a6484849b04d1559095a706426e23141369918ceec125add9a82a491669a39526371a0909314b9893279693cb069aa5)
(br 163
(k 7 13 0x1164fdd5690c14f464ab5165f16614960da464acb151c260cb5162cc1153790cc36482b4d66f608c36ca2cbe05d45966c33f99767c04dad68b56a662bab0ace5cc1e7d1608773043b9ab7972e6acd9f5769056eac860868b0c1ab487abe3dbd3e4704e9829929a55d8e2a4f56396832b6132931569a36702aab3ab21a7cb3ba86d5243850a6ebb63b0adbdd6464a8ed2a7)
(k 8 12 0x4356b24a51bc4c5151166f649690c5b4eac31dbd4aa314515260e124d6282696a1f60a4c2d88316c4158210506eb4669d55a43d58a54c46494d62c55469f1924c8306638d1c8a58496b3686b28c409a50514a22ac5304d25160a77099028a58496b36ab6c232498ad67a133af156156ea56532436889f67ca28a527ed36b12d10369d5d9c294ab24c1b8a263b4dec3187911625a8d9222c3771a514aa635297c5a5828a96710a27c8b52b04b653445b0515a286303fb07569f6e90cb4969cf85527edebdacf2ea7)))
(k 8 13 0x26cad1363255aa3141136bad1d933d0fe55858d1ad99e84da642ae994e8f2c538547351c215a4dc55922340349e52677b3a94568ada394e2835732f673bb243ba62e1518a5079b4852a6ea2a91525ab2434856cc59259cb2d5ed22d261d7d479cb040d2cf2a2a5549655a582d18285a53960c14e128e4256951eca58cad34682a566c944698e145c195eae376ce384a72628a9de8226c1fd4eada383bc24a9384559668ad059a21254d04abace55c4ed9ebe28cd09bc22d3a9ba3b267a2cc516d2775bc296d2c9d7c5a531af861d7f964c6d619e609944fa4ac6ab54e2354128369283313bd9c30516282a54f8ad304a52caa0cc4ef571b22b5922b8c146a820ad26d93312d256936c14fd1e0b2d)))
(br 154
(br 99
(k 7 15 0x1a222ad13055a5aaac1b3159e862d944558b4151915534535b214e063b99dd27af0ee436093d6e9e40c53b967674993c3c92d6ea8e5ea529615a68d9cc1ae65e3646edbd4b9e89886d8ab1452b75469f06712677608c5496622ac672d62ab1)
(br 104
(k 7 10 0xc133c9e962aba8edd15a04b4f6eaa76ecbc53aae5d68e2afa16088d2c5ab67c944174a5d5ab9e8dd0ad8288b2d49d58e94b0a82c4cf6ce16525f63df8e4828dd2d49d58e9464ec658cb3ac647d5cf68e2c419eb11ab21a7f0627c4fc14c677060a7e0a14acf5895eaf15)
(br 89
(k 7 10 0x3bab43b94756c148c986b5167968b125f478c92f20a97dcca313e304679e433cf37507967e0d635712dc199eb08a34bd65cb92f162cd84d6518284a2a5be5f31b9d9ceec525e5248d33d5a6552f8c92f4648aeae7a4b451cbc8acf4458b1cbc654e14b2f4553d465aedd)
(k 8 16 0xc10515329358b744c4cf0a1b3c258a2c583250ddd18ddb38c1065b3b756214acf19ec514a58986c182cb41dcc32ac664d89689d2ce59cef2d52b1424db919936c1a697b2df6527aa2d9e620936ba95bb2f0c13b9835ecae2f72f414c627a8298f2609b4b6e625ec1b7eac862b46e98a8d0c12080868b2398d5bb90dd21a0430460aaf5610c304ddba98a2e4fb20d3c82ab53dd98c108f15317066712d628d9cb52f52841b1662384c58a8a6a0a1227529505dc8cc3c821926a58299d8277b39151260ad3c8a582ee482a6c86c1096b74bdc570608cb7515c183337451a0b15cbe6c8620ac1cb4415824b49b15c995eae45459eeabdcbca7a8c575b7c188291eae5180ea7956c548a8d94e60ac10796c91558982ddd590c1fcc5304b920ad98a8dd30482947ab96e4e8e9f))))
(br 104
(br 146
(k 8 11 0x1675f055b356667d648a8b167b24544d25656a2cd9b050d2608c919eb15a83060a9f2d259ac59a0b9da73a58a74c9951ad8b9a7493aa6d33d15604340da4c60c68920d52cd52dc42a84b2acfe33cc1468e61837b19e52eacc6234c1294b1066c1556335055290958e84da4bc5399e470cf2c56627c732584f90cb3559fc828794e4c9a098eea0295628bb48abba982b3282d598ebe0675599f0506798d0a33c66d6eca5a4a982a950767)
(k 8 11 0x574b484f9fc636e8dd638b4c1456563b4cf68e37410d12599baa3c16920abad8caeac52b1c31a9dbb3d09ea7ed21829f0a5b4ab6b33b845b874553c145395614f0526566415066543b94f053f82972b4113e27cee2654f0531c56cf2f0b3aac2d54b719e867d945545767b954c85aac59f596e866d24b2cbc6693d226ce09d4cf2cb1aed062a31e27eb2564ba98379b2d1497cf4ac93d5b513412ca5667aa29152b234b3e835d0fa156c166814b9db4b36820e2a916658a14b59edc60b27))
(br 99
(k 8 15 0x53415ab366aac22b2f6088aa9add031cbe9ac54fa644952d4f86e99ad594e8110214e499dee2c50eea9978336126c9b44b5ba10d9a8128e25a4118a652243165e7749aa6ca25e244624ee9351b149ea4e2d279224a9928d9204a6b142ffabb4d7e5acda0a94e124a5c65a7092556c0a293b4a944992d2a556b34559a17197d14126cd3b95f56c942e2772cd272d62ac49688a98a535ba9f4c9c221296ab625a6f09354aad66cd049cb4de8a95f98b15635d062ac6624554122aa0e6c8ad1e4e084a969acd084d354add978b5d3414b67628b5a2ab4a959b411c224ccdaf88ab34c5a0ac4a0847a6cbe5b49)
(k 8 12 0x49c5959ab48b89bb31a28cd534dd0be31969515513bd9c2b48b276d2a8d1e0b2f09351d4a29a9fcf85be9acd655452c20a5cbd04ee56b16ce534b9e54b49bb4529a53546c59794d33ccb8679debf571164fd1c12f2c6fb692c74dcb849ac6e76782cb4156b18a897c6455c262b1afd9e5a9392725a82d9e5e776292725e18e4ead023a5f594c833e4f5958c65ba4b46094a2965b4d15a29b55332b18caacba8a928f8b15aa196c1482a8e14a776b8ab9de5a93a059ab3)))))
(br 147
(br 134
(br 125
(k 6 8 0x3b95255d8455cf45cd2d56eca33745ac9b44167a2ea9d3645667e56d47b59b55b312522d255cb68e5ed7719a10e135b12db4d1c2d8c9a2a9e5ea5)
(br 165
(k 8 10 0x11d19298d64ac8498d953cfcbb8ad296cac18eaac5d52f6482b4d10b5d5dcd571d6089894ec914e5ac754b712d296a3a2ce66d945c569b2d14b08d9a8c7582564b2d855b1b2ac8c9566c31d6e861ad4b4cbe630515a64828ad42b6eac5988b0b3482b44689612b59aa72129fd6d4a2cb09066d973b692d259612c0afa16717f7e7f25a9fa9ed7616e96b594a483b4feca59505e6ab4b4893c5a7e60464a0b752ad845a6aa2aeca5684294b6982b458329)
(br 85
(br 130
(k 8 13 0x364b18d9346b2bb931b29a43f952c31632fcbc37edd08db1b3eb29792f364a3c59590c69fdba5659f63d585b155c6d8ca3b598c3052665c49dfc28cfe4995215a6b4097c9e1ac51ee66514e3397314f97a3a6c21582ad0af6e8756792560b44c77b11e358c1294da1b2548c14948ed84db733281b65b8916a54b667a27210d92609b55a0fe9923c3fa4c2358223c5487360a34862712560819f12694748f173b0867bba359e26573565ba6368d9c364928f228e6718d0a56dab3f90d8259cb999465eb6b9a6c54982d16ea7c669829e84e91ca109491cfec15680fe4354d44539e4234d266b05a2b3)
(k 7 11 0x28d2f2b297d9c34839a9e5f3f0f21e726519672b3254ea7c4be521b3810d15c9b3738e897cfc4f92f25ea79fa7497a9593552525642facf1db98978b190caf51df451592213512cf498edccca17dcbae72f4d8182cdb2ca458e5e66d54ac97f2d7678edcda2dd0a9425719789f8b39fca74fcbd92594a5182669949b13e608a32ca23cfd9aad14a64cf6532d))
(br 185
(k 8 13 0x1150a367c74678b9425432d0579879519e83ac8830b3d253f9508351b3e3add0b610e0cd47453072a4bcc1b88439958a91dab3f84fe54968c1b4dc68e1367908e39a1c2a466a367b242ccfe12fb483bb15662a3456e95f2e2a225fb1b4a9418efe9fa381932d54663ab1695296959d1c599532ccbe11d27a1ececf41898a7c16651a94ee0c952a8d0e4fe5c11ac13b9ab4f85eea76952a4c5aed254d925fd3f47054a8ea610ed1b38294e767d58af3053108dcad16f6cf1982d6c3608c9989fc6484f98d82598b33fe5c66459aa76952898d5cc9da53f47152304c952883509531b21cc4698d837b4db3c8f05)
(k 8 12 0x4b462c14b4969ad84392d4cd4d05c6905bbb248a81f6628ab254e20a43192528436ed1c10c8a9baa364a9f2e9b16a4154a2aadd0af52c1486d10cf25f5b2ce3265f2d19256cee192cfd4c155a2b297b244795e33d6a4bd935507723ec657c15a233c296532d28a2d5b30522a1094fa7f6bad86367b267a08aa2ea72f12d9796382a4c5c60acf0fe54d2f969310c61b371b38b5a9b3c4bec637456b3ece7f82eac21d2f5559225f7d2aad16e8265676112633b45a9b460b5bd792d4144a4c9253a99692d334a2b246499fa982ab424ab3a1d2f648c90cd5299eb5aa8546b649a945696acf82b473683)))))
(br 104
(br 138
(k 8 13 0x2d44cb772ab115f050dd588dd4c8b159e0a43282a8858ad416e3a2643358b743c9622a6a718d0ec9ca8506ceb5122dd09b10aa56482cea739a1d6a476783aaa365504304ea24c5b66aa3530fe27c4494a4c98d4e0dd53a1c93198a706353a1c538fe9f0ad53a648f6782dcc2e71d464a51419eb272a1ba69167a0cf59e2d422d4a2956a0f34156d4c51569528a557867926a55a899634a2969a0dcd5b6782a0cfb11d0795894a62dcbb9d059a0d3412bd1d5d4274b52e675a0cf4a88376256b05ae82c471bbd544654f2f9f95132a1fed6173c49ab35dac6495144d960b1d2c2b49515cca2aa28982cbcbb8b1e757b2c6aea7a676a389449693135192866922dd15dcc99f2c3c7ba8b4dd55db19b41fca7399268718fae8c75dea22d2512e6c73db9d06ceab)
(br 142
(br 85
(k 8 14 0x23c7f17fa58a52f649e4e0ac133c18233a4efe0ff97166cf4783354a415826320a9f03731982c70cd3facd4f7719a2cadd328b9b354b4920a0cbc15af3aded9f5d2a2678a2d972a2a2acf2ed62d4a919a1fdb20d93fb746cb3ccf630b8dcd52495895ad4467abc5cec211e44dc4566ca6dbb8c48d76b14e3fefdbac1828676c7055745ecb5b9dd467973bb832b896cc15756ed46826fc19cc6a7177b5889dfb046fcfe10d4edd3365d59ba08890a90c6b533e377ecfa5d9c53853ddc4699723d8cb8aef8b5eeaa33c67a3c66866a34d791cd65ad0e1ac8797a9e3216a23b3c33ca7555b243067df91e2ee6753a4e973f)
(k 8 12 0x2c4dd2944154a4fc82d9dba4311e5dc82d8f2eb59676853fd592f5042d566a9c1466867dc416acf49d9cbad4e0babd7854b745c65ea097782a945aace09eb582b3f368314a2bd9e4bcb1162cfaa821d6acf64846962b3304238b15ab3e320a7b3853d9d32334b13ae5421ca8a9c43d9c66cf6e9472a2a712616b51bbacca885989f419fc364a92da9ecedd08d11a47548932ce8311a475ab3c24d6a27d1a2348ec182dcc304dd5399e066a7066cfcd87f27e28b294fa9ed61fc16a33cdb3d060a2a0b676e9fc20baf6e90519a82a945c505528ceeea72ee26c19d524154a8f10533a9f1e28add033ac78f43ad45395e19d47aa6c656c16cecf31860c1404f60b64c4a0b2952905033e3cc68767ad5274b))
(k 8 13 0x66a9421999538b4a9d4a29d660b553da44696acf2f6b32d2c11984fb043f8b35ab3c528a553856d4d9f6923dcc52819b7154ed2a5548326a2b4a956a830b59e8c156847aa4ceda59a2a4cd51c5ad66ba2945a6eec1197676d2cd02d1b8afc4ad6ceab24a32459696aaca5bb090b3558b1678631928306d3595d4fc8eab5697138446b04949622d6b128b2955acd9a1621e556cd0b556b3c596b626c596b69f6088f31641a359f5d82866d642ee65443a373759a2cfc2ea7533c6496395ac965087bfae79516bbda09650b166d0427d835982d75bb19)))
(br 99
(k 8 13 0x7d8ad27ecd55cb4418978a7a0dcd4a06693341ae9d4a4a9556dd0da0a16ed6692374524b552d072a097974a36ed64376ba3369341559c315296252935894b32e18e969f6e896a2aad27aa513f9e82937759a2b410fe40cb55acd0b12cf2f9686b2c293a5b041ad513354e1533d27a33487cb9fc36a7aa7b38bb941a3d840fead66e5e92dd55c7437546418b119865ca59f6a7bba7cc652c83498dd11d669ba850cd58c55562c4992b771132335628eaace1ae829d3e708ab52d635912f19b53b2f7796959a2ca420d3e2eea755c767f19)
(br 89
(k 8 11 0x10512f96a0aad27f1905f20a7749844c148c91c56e0a774fb342b753cb96b9ea32dd1052b8d5c14ee0be414ee932a6adb0d9a33c33c8e54caead6eebcb88678b8b35071919eb50cf31b763a28233e3b2d0418eec362c6420cc60cd9edda48dd0dd505323759f1519e28cb8b356a33cad6ec746e9512a20db6ba2e66ee356770a7bbb34c1928772244ea5a334ddcc9b55d8ac16a77312f9691d4bd598c8a296b2d2b21ac4729e3a28a6b2b653196686b11e27cd62c59e472ba4748211d2947632a76e842c74acc540d27f4662a4748eab51997b745ce3a2951528296c755a474cf9558ea142b246dee83158cb3692ab)
(k 8 11 0x165b49f7250931b2a797cb4296ca13daaa66b294b7466853aad71649c23342ae8addac82ef49acab74594c642ad659784186b57557193eeb31523259dba5ec1b55a32a2b675581dd07194984eb24dd12631d2c4e99a2746b0eacd31aad4f1d1320baa65bb41968458c62177b41066ca58b2d2af458c894b24ab19251556c1192558a531696cf12933cb990795628b9d9c5ed572f19f4bb294b156679b452d9f57a2b763a2cadd2a65596558e5e0c5b2cbc558a797a8f1b2d19a648b55a4bacf4add16531914e55967679735ac5d67b632eb5d8c94516b54e8b750cdcb971126b1106a3b9d9c1565f106774997353cbe5a157650662cb29b58c931a9c5a8cd19d56930b5b89bfbb83491f8f0c6b3efecacfa5c767ea9)))))
(br 159
(br 140
(br 99
(k 7 11 0x3766a0cda2ca535bb8a34a46ea665e274d9204891ac5de9e374cd6bb2e93177978856682b7079730635a97779ea9e3aab18a6e85159add206522b456aa2dd0c6c54c9c2126a5a0c33706ab8ea7cad94e2eea71982f957bb9bc2866b7316666c675fc185096b5f077669bd2623b9328497a528eb35560cc60837a2d9b830d2408349cd0aab238aab34c1b145a8a16286d66a4e96b1)
(br 107
(k 7 11 0x13d13d8ead424e3a4a449c74becd0afc748617d26dd25e23a5f314dd51b2416d4e14b519378312c66adeab218ab19b4b49ac42d8772388324ca7036c75261cd4ecd55acc2ccee4d4fb2acc629a6319aab06d4559220d8a29620d571d6684eaac28e3b510c641b348b6ee0c8610c2ad9a635388d3ed4b20d269f)
(br 171
(k 6 12 0x58b3c67e0c56962930cd4f63a19a9a833d6b758e9bc264cf9adcc49d7d62a927a27a4770623a3562b3129498c1cd6e65646284d66ca7369f0cf198cf20f06474b14993e87)
(br 187
(k 8 13 0x2de67a6c2b59eaf06b6796a0e1669b5629305f218d61ac28f064325206eb5a5a4d6208d9a98a24d6b4b67aa457d1a2d4c567acc6c866a8f364d6963ec62d2cb598fa590ede3ec2dae64d451efe9783358831f6a31f77b19a62d2d269f2be3249c8d2cfa58314dd51ac4b62c57316c17c375d5ba5cc0977b1b9ad9aab59866aac4bc46b34c67ddec5b06291d66a746931833a4c6696b135c8aab7bdf894a3acde198f1e4b535cdd2d3e26a735ac39d7c1ba6b1226749d2c6e96c2cd1a06d46b34862d8668cc2359a6b1556696b4b0b5a590cce3349b04e20467e0c5e7139aada2a7)
(k 7 10 0xb116f319277303358d7c28d8a11d623743a91e5ecc6244e6cd55acc0d9375224759a63559f619a499dc4765e6316ee69f097963836e9354bc0cce78324ee605ab24934399b1d0b5398b61bab519ac6be2d48719a122cd15f23847cda1e3a589cd56d1)))))
(br 142
(br 150
(k 8 13 0xa72b4163456696a7709329eab66962514d91466ca8ac909333ee2b51b228cd9515925144999f715ad9c28b83648c9588b166d5cee2c458b745199a28ccd6caadae28c6e9755aac42058a6256ac953aa414659e5ec93b84bcabb98636e6d9b5d9c0c6eadb373b3aaf8335866a96772e6a5b5c20daedd498dd11a54cb655d14276ce668c92369633556d953a7c6696215a8352ca9a95ba0569aecec18668bf4f54a8d56c7)
(br 110
(k 8 12 0x53b44b88d1605573d5ec6c853b465f9b0639ab56b3458cd72e594b2c24c18cd35d14605b2ac9633568894932a71223599a4d8314d54ac72ea365561a556d668a2d449b66e2d10ccdd66218eab19322eda66b5f1233567b8aa67b5f156499ab0d8dc71f3d28d4e62cc71278f0c7ed5a3c1d3dae1a29e8be70d832acce5194f13e54cf4c6a7bb9ab2129ab442af46607573db3d2c0d946aacd61a254aad9e52d311a21566b54cf5264f46ad3e08d5595e399ac609229368d9d0e3349b28cb3044a8cc64f45583ea341a7c2c432962514a50a3c4995565f548634fa4dae2640d21f488c61b234d9cce0c6912da7ca885ba98588654f4d767334d2a90b639873cb810db28db3b454f73)
(k 8 14 0x2d79124c5553d31a9c66b5c6b9551826ca6c6093d6698c19a436ca354f7719a27c3594ec7c88cd5953546d9c9e96660d8e2e4624d955cf453cbda24d6f62e4c18d9accd46b98e4982dac46caad4f2fcd8a70b129e58e6c33552234a968897aa5629309368b3cee19ea91561566749b454f7716255894b44099c6efee255aa5263642a526d167d9c558cd0a9589dc66cf526c7a5ad4c194ebd93d8685aaac16cab53ddd57688a90eecf24a458a9b3a9c5161a6b05b318cfab82b5166306ba296a73b38539cda28714a4e96a19e851ac86b1af8a713e363931acee0c6a967894d945497c318c5359475153ddc0cea9678d92d4b5a8c9e9523653e6353d9e96c9)))
(br 138
(k 7 10 0x4c6cb2f0691834fa35b20bf8959c55a9c29d3ec74ccd464a9a086b66b29960d4d97d54fb086d95825550d0c986d965e1496c86c926d751a7c70b1e9a2349f1561269f6ba8c519663858eb118e1b24759561d5961cdcbe6b2d)
(br 134
(k 8 13 0x1dee64255afb2be54d464c455aca5dc8729e9b6997b244092f10395b0852e5466d95a210e344b79b2ce08643d9e5e830b553aad922cad156452b3446b26be15aab1572f27c2eb6b4f829ed781b2d9c2ad67638c1b24ee18c18d92331692355a1ada23467aab53dde962cea512f52c25f7291821b28729c1e49352b1d561824f712c906258367a1ecea5cd45586b52d83294696129ccd956a31574b035d85ba1aca5ab583294f8c9304c08cdbbaaf45a99831c2609ac52a4c24f2e66d4bc1ddc63581d5b06295268713a3ee7ab0894e2cb182f399f7a31635d56956ac39bbb8c4b24fb2cab496502f409ceee276ceabcba9c264c1a966a264b095aa594b1e5f2d)
(k 7 10 0x15270993454d41536596b3431c64aa42b54a9f96b14648c75294519a9ea94d228a52b1c63936d152c549452958f2d978a328a5167a18ac735d472d0c7418c608b41d14e262da53edd066aaeca5886d2b454ceea50969b55a12653ddc9ed9d4a9f7d8c10a34c451ab6e2a53446098a0b12d9467752aa59325)))))
(br 138
(br 134
(k 7 9 0x50468b244cdec52b063250e2c72d4c8b53256714abdb1f5e6f38663a8e1929f2836731ede2954db1a0ca38acb1c13341e5dbd3e18a5ad0460b072d5298358c43d9c5ecda4fd1d937313e4386d0ff772cd4e283090dd30542996389d04ea126da0a9c9aa82c7bd80bfab31d9cb3a1c2d4c659a9ec6ab)
(k 8 12 0x2837b0ab6eade6d17dc18fe294c9086318b49e4caa76f629c4f1fc63b1aae82475410c7bde0c2c7738e96958e55ba18c8709f31dcc18f56ab099b98a524cee18d0f631662ac459b54e04918d266f127733bdee0ad12ce19a89a39471bb99368dd4746e9b58e324d5af6dd0c1b9973b3a8f0568d4c415a24f96731c756c2a9942b3acc4f84363eaee6167611a22cd6b6718f5b1812c2ade558fab5583bd9c23a334710552859d1c0b5a091ee76755b46c65d583264586eb05232c19194c967232c7d79bc28ead8c8574742b2b34fdd5ba46418d8237b7431a8fb94c99530e9a30423b446ba8eb3a7e0b730c16e8d70c131a9d3e29da2374a363aaef735))
(br 132
(k 7 13 0x14954ca884a5bad117555a4b0db4dec18e327d935232d155dbc5d545a5b2a19325b492d19555c76924766a0d1b4d2c2ccfe5ed4b31aacfb869494d4316929aa0c0fe62ea4b4c961ac91120335786353c354afb3bddcb990db1841963b9c34436defb3b9733ed4f670dd3148c855aa5bb1da48c59ab5c4352918266aae5a294334d1869450dea5b3ca51d6e9255243055a62cd632c7)
(k 8 15 0xdd2cea63754d0db771ae28f1636accb0956c70c7bbd2e9215777146cab74bbd2e6b1d0b3669ba16267d66cdaa89f68cc733eb3628e1314b31775c9638eb048eb766b1909314e49e6ece31c32f6bc4997c1d1f3e20b7314ea3beede2ce4fa9c49821e0ca72d821f0ede51696b3839e0c27df76fdb9dc66b1eee31c3b88339883b1ddc2168e6385c60a77bbb35665bc1dd4ac7156b9d1c18f732ad2952858d56b9d1c1dcb5b1d9e0a2ad4759d936914e3b86f2ace63252918e4a5053b8e4a1253492dade1dc2b54eabb1860ee6b59dcc7a5ddd82169526ce87149b3b1cb18ab538a363859d46c720d845398e21cc750a6dbb0d)))))))
(br 165
(br 139
(br 185
(br 147
(k 8 13 0x9f0c56ca12ba88789ac3cef57bb9a15dd4960a7e42488ddc5de1aabb04b0cffa69313e59577082e9cee9f3d85de0a5de1a5f5585499a670bad94c49932956b35d3935bb9dc4167a2b252ad4304ceab9a97d2634ebb9dcb88ab9deef3561d6c35a0a2c305178471a7addd66a21e1566311d064f156046ad556d14188296ad14999ece18a68c745a952b0c1416aab24da33d0d1558c551862aa45aa0ad149cd4becf21e10d821b33f18a415b2a54195335616767751bab4a745855549b049088ea7aa95188ea7b61498484ceab28f7627a93d586e8aaa4d83a1617678706e87c4e90c243939f9616c91d561515d72664e7ea9518b513a23a6d10d82ab0a95295d27c709db4aa219c2754a2d59ed13645046b4eb755610d31a9462b3d465445054a9d0c5604a5548b2c35a26749e9cbf47)
(k 8 13 0x35c2f9af6d0b56baab192aa2aeea5ad442cb89548aab4452b26a216254b5d558cc248c866d563a15152b24b51628e8545568ca369acd9ec84307576e81deef576c852a4d99055f32936ed753a06bc65bab50cf408a54f8c0a9526d9ba8b8b3c8698b4da889f2a21e555ac94d59c4f8aaa96ee770aa9ddbab1159266ab05c0a4d8260cc9a4c18d265f05ad46ab810d9575bb4d15dc08dd2d42cabad9b6dd67e56cacb046c88ca7c36b0d8b4d9082961e535570d0778c824eeea50eecf878106cfaec6433cef0fbab161335))
(br 179
(br 169
(k 5 6 0x37417705af94d9ec84b0a0a55c52982bb2eaaab3e8b27)
(br 97
(k 8 13 0x4e5270cfd0927ad8bab3c62a6a93d6f52ad15f948a2b3e4f6126a56e4e1260cd1edd20cee4d52756d3e47452d355b20a52b242969aadb35533d129629454f66a57d35484084cd70b57cdc9c5164e4a5351bb27c295f49e7a43ad93d09e99e6a1dc4f61e67af95793eac9a8dd486be93d6d2617b62ca456cd49ac9c4d4ef5526a6ecf59fc3054d367a1b33d3064e5ec33d7d352c321a384868b2720a5a9bb3d6793527a16a559a93da6c8425375568772b66a5146ae7b8dafc9eb79324e66a0a3049ca949a894d1535ab8a2a6b2111327d4d6d5a0a184cd42ac9c485099ad34126359470d9ace70a4a53919f27b0819e6354c1444a7467ad42ae3a4d52782a944151224f5b2bf4752b2443d121535f5452752b349a8abd6ccf93b767bb3)
(k 7 11 0x6e8609627715f6e95f66aa4b0b161f2901deead99ea133528a9a823d6ad10aba6b367b210d15295f2bf35ad86099f45b08a892952e3482a24b0b64ad94a296eacd9ec9c5163a49d4a584625529acf69a3244a6c2c5679352249aa4221d7623ab515149e7acd31526a523a2b59224f4562b3f26a3)))
(br 173
(br 97
(k 8 13 0x2a4a2b1462cd49e8b6b14609546098b4d9ac840a18cac215a4d9b48c936a1bad153533866d1535579353049a97b27b93a3b7406bbad7d352caafa6b932b29ae1ccfaf2393d44435d844368e2ea6718a66abe8a26e6a8113555c4f5bba72783254a432b9a7367771b83767ab0e4cb0b47873677733a7c8c84648eddbd860c14cd0a295caa4648eddc9a2d1e5c57d2fb7b119578bea6d83771ab1ba6698ba720eee4d45de8a3766aaf1354797d0a6cdaab07375719a5d6be55e6a55f361558d27b57446efb32eaacabe55e6a2bf454d737a315917562d974eafa7a55cdd9ae4cef27)
(k 8 14 0xb08a56284fe653f425bb290d96e9052221b528752945711a3367cd4119878a94667acd4345956a0ef5787b76522b33f213574466a312c5042ac68b191ba14add2eacd5488133c5f27e7762dec08799d5240a3d0a594a24f7135f2da31613351351356097c9adeeae3153d11962cd69b210a1434ce27b0f2d4ee4444d60b8920a2a58a52866a850d55d9462ca1669354158ab12f843f56b113da3d948299b8921a1a2b53060b6105a8df4f5747c9f2693))
(k 8 12 0x529ba8cc2463ed33f8ecf421a3467b5f529994fd096eca420b196ece4374676ef3f23b219e8c13749ec6652414afca48886ee04afb360b199c9055b44fe522831d182366830593d845aa1257d098e8b50a555b364221aa9156cd1565a8a586b44688bab45568f93cf72693212af8aa95fb0c153f16b3d9081830590905a0d8432460d8521a3d5462d264f530dd2a454c642daa56494d66c867a2755543466cf49ec245263a9ec865227acd2bedd05aaa67a2bf6182c84a696522dba374609bb81306cd82c6672c3))))
(br 159
(br 81
(br 134
(k 7 13 0x58c6ba7a56e8c4749f63816dd3d8e8ea9c9c152ab8eb1cbe1532da1c34b0e633854e29b6d25a94d8470cf443a6daf8b2eab594d61cabd497b49ec24d5279e99b1aebb24e5acc670a9c2b6f747c9929534baa9b1d12dd2af341b1d9c2a71d6489304451d2faa59a0b55497db34755851ed29ec740d736b159321a684f8bec751ca689b8eb5f0659cd705f97c9dc373)
(br 144
(k 7 10 0x18e54aac2ae3aad26a8e91d40ad425eb2aa56a24ea894733d1628ed754a9455a5eb58eb242942650642aa467ad63a0c6a735c35c929f31e5ac52321ae6396a5f55893d94194c515cb51d5884a552b50614088f54aad4acd)
(k 8 14 0x6e98aa718ad73872726224ed996849ec2a7cb58a14b2d4f59b11193478be2ac5597dae1638325a9aa9c9ab5e9e0c588a9b2d0368d691156d76e8cf62cd6e7190be27b67478a397c67ace8f1b805edfb170649dcd270dd49d9cee132dd04cdd5bacf16a62b254e3745ab243ba942c5ba9317bc18c18d65ed27732faadaf1d10e3746eb15ae9385cece5da1cb3ae7278884d6ea439af4f135314a6b34da5354f6ee8c12d3ab14cd369350ee6b0eec529a5365e9ab5dbb738c8b3831b257687062b7f8318ee693893b39dca392625f4714d6ea4ef62e6a9d1c56d78ea7c16252cb59a28e1dd26a509f38aadba5d5553141c2cd3750a62d344b45897d8a5cdbb358c8548a966aac4f8be538d707749a94abb38631dca7a7b763ac7)))
(br 73
(br 185
(k 8 12 0x5dd759a9c212f55cd4e193c3409f6c98f4d9692d504668244cd62a353f4d9786c932dd2bab1b14534ab46cbc574c1db70f759ac64153475586b1566e8a95ab459e1af8751f060d7549a2ab292aa935525315493f7102b538d76aeeea3e0e5e2ac54b34d109f8c8dd9ea4411a9f8c842a7ca96e89b344a955b669b1d086aaeca23a9aaac26a8ea9f0f8316216b279aa3b71978d92c2a54642b50a5288d608ad295a214e8d66aae9b2110e24e2aece672ce87368b53b89ac748ca6b2f053d1d561f50d5ac9da21562aee25f2f617e4e0d7ab156bdefc98a5b47b399c131b8ad42d58adfe0eee2d6ce7716aa75481b58b19374232d996d34e14f8cd0d953b743365b4d2c46682a4db712656a31424467628cdbaa52caa096219aa797aad8f11)
(br 201
(k 8 12 0x12d4a45065a94c3463a5b190d724f67b28a92c5295a8b2aae1a31258a9f65167c48c0d9ebf2996c848c886ca437452aaaab9ec740a98e96129d1aa555c87162132905967aa96e89eaa5571d066aa4344cd33a355721b3d349a9c2968ab31cb5948cf12249d6ab101051eb59ab4458b1e3235c5a90e66a0c4f77e4f68eab02be879ab649eaa5ba18e631879eaa56b6719ebb977c1d3e3b75262bb95fb38cd938cdbd8fb37418b8d66aa4304f24a53d66c3522152770f266a9c55a1db21567903b8dc5599d9aa903ba6cfa86b456a29c18aa56e98730454a956a19c4f4ce6355d9c0f243b766a18b838ed3d8f11)
(k 8 12 0x2629092f5553d8e841c76ee4b5214744c6228eddc5ed21b89c3bfa388ead4586be2d6e32d93e2c0d996a7acd888bb99cd724e4599ab18c85253d93e2c9aa9a3473dbad9e3a1ba2a56b111b22ce9131649eced95595f4bc47aa56b1d0cdaa96a02fc764f8b55c65a229d4f24f6714ea78ab15727b3c745099a58c658e135b392dc5d1cad01b97e4e11b5f1472fc9f164746c89eddcc73549eceab86d8c888c4adb2d0a6d4642ab53857d5186a9c15263aae3a19c9f31e32d7bb9552329eeac466da2dab568e7b5f0b1c667a466dba7a387724387135af89ac84d7d1894c44253113397f4f47ad89e99f3530e25b19bbc744866a48653391a2c383baa6ee21c31579c4862d97462cb2d4775e670ce58ddc2c65ba763c469f83)))
(br 65
(br 185
(k 8 14 0x1b32d3746c9a2b528e51e9ac1abc4b58abb090dc6ce49cee0ce6bd1c3b8bc35f061dcf6434d862967868b568a1d76c921a232c518e6311196a3b6b56cb3862eacd78c8c990d1ee259c8cb1cb5952d723261e436f03db6632476ce1edaf47a68648d76ec74a38d764c84535ae3341d66ac55c95b19c1a7c909ae938a90409a22b438689529d3397c1525f15b5c2756a06d2f974474ea5296a876c88ea42a902fe4d8be3c9d196691e8e2a42e8a56691c17e1a445196e99ac7178a397c484a685f2eb64346c5cbf8e2a46ca74becda391c0b087d88ad552cd468795a4b54e99c26e1a12f8ca3a364899097d524752119b194fb5c8633493d9454927368d749db224f11639d43755263a14868c1aee46c34a6ab5b2464c1b65bb3535aac938910ee43b6443ad63acf)
(k 8 14 0x5ac451d07b4756ad11222b624eafa39d4bb5ac34b48875a8791ad5249cd759c27a7b939272d6535b86b248eb3c5b567a39352c327ad967135b3d1d5b3689ad9c476ce26b1109ab66cf1d46847e2e33470d908eb5a399eb38710ce8dadc9da20696e9ac436b65f2ce4f519ad9692ce49cbae2d676cb368e4716a4e92710b6911a913599c4a61a8cb5d522335b08e2f11d4e89ac7418e3aad6c91d56c2a63b676e856c8f2710b19669ad8eab1b2649274b4c71522a54ab5486e23143185c4bf2743b25764859f53047558066c7552435593ed7bb846d7c8e8b58cdb457eba5b55dd3b473d12fd195dd3d568e13590e1c4be4226a94a352f88d1eb6344274d69f0d94fddc374d28e8bac753ec70bb8e9194851d4db5e9f83))
(k 8 14 0x18a25aa513da3a4eab66c443174755c6462a9e0c0b667b472eb27c586edc45b68eab33449d566bb3c742d4dd528274d6dd3355614edd0cd5385564f8b17793a6b6735aae3a1221acbe66aae32c724e12f5b6c29ea9c2c36d53d1caf961a3c9f16386e66848ee9c38453aae6a93ddecf0d04d890efd0e589c25f24e6baec18edd458a12beb53d88b10d5ab450e1131d23ad10af8fc875ac85620912c4ea23b7153516244d924e5b43b753ea7c59710486e3474d97631c5096b2153a94e10a10a690ed98eb754e9fb996d1b290a944b50d8889b4f63a67ad4b888eb1c11db8e1d2723a7d4e67b744c54e1e6ee2232d47521a3886d84486c35593b24435b251e4230486e0c8edc4cf5a867a6c0cd8ea71710aa16d831d53a7dba1e48ea7c93c34a8aab2164dcc0d9c3a9c29f474788becc753))))
(br 147
(br 97
(br 134
(k 8 14 0x1531314f84153ec13f91cd7aee2d5054984be0ac1374b2ad77713282e9d3e770afd183f91ac14fd1c2d6e2828c14f5613f85d58b310eec127a56864c16e64d41de0b7360832aadba7f18a4149a83b84e9f5dd6b82dcd82194776e9af57670ad5cc235b30560827d56651ddba4c43bb042d6e24c4c182efd2615f730a35783356a6ed853d47e8c146c9377468b1926e8374d699147291386ea8f261ac334ce304d6ab15664dc6e69fa3dfc32505b08b0b748e4f5110c92fb0552d851e0d66723cdf9bfacabf7f14211d822b415d4b6164852d85ba8b2c2304ba83360ad4458a52d860a6c66c91095295edd179a75655fbf9def62fe4d6c77757c26b75c2a7a55b390523c629444a44ec1592a517306b4693559cfe475592f25e11c7703e9cc2ac25506b3f8ef7382b04ac835dfc8f55866da6522c2ab5f52f82b753f5b)
(k 7 10 0xb3c74a294acd0a54c80d6ad50d9d9ec520a27acf5a83bd9d315293115b6756ca31325455b8299f736288ea0b7360882b144460a4a50562a94177addcd0f82b04167878ffab56e0add4fcd41053ba7d822b2266af350ab9dd3f0598852a7e8e26a82aa466d8266a2c414673b84bc5f0545dec1832f23ccf8c1ab9de0a9fad8c919e60ad444b0ab9c1420b313f90567dac94b56304c567d86cf21))
(br 169
(br 179
(k 8 14 0x2637103dac5162ee532ea834fc148291e15b054f8829ba9f41eac10d3450ea55a843c35923443450ec9116438f6a5af88913143b24b0867c6975bca946898a64ec2baa7e0a0c998dc546374224d9b8ad4344cf05131d7aeeb1898c14cec910db889919396d844d5456e94560dd60a9f31a9c23ac9318a5418969315acd15861ac9b8abe116a50c910d5398ea53d8b9969b0a953e5318215ac1529694c5926382aec2e32d50825b61af91d436e2a55a8c118b312d2316620a160a9f269f2c24c71a2ae5cd8331bca960a930b0d263a2eab0c75a24748ea6ab5262b0c1642cf)
(k 8 13 0x649bb1d028f3182a953618addb0814add62d8482d563ac71698285f2828f52436433f0289a3d563ad1047b3ec297833e8f615a8a8af261c5f4aac1a3d844d9695b55b3182c84b883d8b6631b2538284c6e2263478297c27c7b828b631946a7649614bcb8a4c888c298524f5ea3cbd61b8898de460992bb51e0a5f2c216cc63452f20ac6d84a6a752c345a8a310d98a0d924c5214343063a474b49730d52ad4968771315d97e1ac9b884fb04a50d15394151ed36126a14a6097d765153553977a3d54548dd28ec1638ad32424d4756b0642151629837927c17d76a3b261b31828315578ed24585558eb459f73))
(br 81
(k 8 14 0x5fc477161a4932aefe5d46ecd6cf4930a29d7f23b676ec3420abb9e4ab528ab6eb1c1054799f4755c18f472f94f0dc590d18c4f9190a56393f05198435bac7242294dd86a7cc62420de1a9f10e364bec755d1c4f521147c2c354a4850d98a4efe0ad62cc5770c9989baa70c931642cfb3e4c334dd31847a944be1b317d864c8413dcec368e2e294e6cbb2422d48d86d1f0aa50c94f96b24d63311352c30da3b76fe5c40c937692a967c74bc8dd9ecd45d92144a62162a76e86e86e98d4ea967ca6cfa30cd19edd318cd3152633c67b746ecf488a13310635d97749a62555ba9f9a8cd0b262ad2a50ad8290527d8b31908bb51c978274bf7b27e8f6928e2f65f1de5f31063bd93edd86855aee434b58c65597e8e07962c1576a510520b6b20a50a4d8b3121a53b758f73)
(br 73
(br 185
(k 8 13 0x105334ab19a5065a2ce6b3163a4744bd8305908cf262a53842b7055284f67b145594256882b148d3bb066aa925e0c667609c263c424bf7b2ef6706e1064d98ccea91056288d2f2b5609dd4b0d28e53882a94ee0cf5d86e5f06b55a9c8293c529df1e51c4f21269cce5f0d60b235aacc6a714a77bd8b4a945953555b048eb3c0c1b8a960a7719e59541b0e3d77b3b441dd06182c521acd21a7550919435c22b6d917960c3cc78d90c1a3c76fe14ac52ca294f2c13bc342955166951628a7147bf9472b897d6cee8d11a4354a7960c842a54a3343ba3582d182a7c5290d5582ac9e2c54143dfc18ab12656a77d3828b14cd16a66aac5152d6283ca259ab10a4c365a558cd484bcc356a21bb187a96e2163311365096221c6955b044c71263e6a0f258dfe8e29cad96a43d7d3c9de5ea0a960ac7)
(k 8 12 0x82b4453c344151d6885565ea586e3c5a4c1d7b1c16ac704f63aad821571d2ee18f0fc2cd44a51d56a0b0d52dfc4d49a9a3a73b85721e43d4a7726b7f63d6c4f66a16ac12ac3667a2d48ea83afb0a958e177bfac2a58698d4346088767c749a94144c144748291a8ea971a16b1d44aada36719a2967a5853d82a225063a3171d2325fe3b0518d828b56343060a3056a898ed9da20aab667a6084f58f0f98dfc635a231aad988d111d4c6fed99ed9c16ad188d6e6a17c4f6529aa0b5b2cacdb1f6708b33cc1828b59e9654f6ce59447cf505add841eeb63166222c6ce1c8ed454a335351621e4ac8ce8d4fc144f8c75a9571d60dfe4218a70cc42cf0f949a71560a475a755b041f765ad82ad96ce4162211dd8e14aab4456884bbe349e956fe27cc5ab76520b8d1058e84a6b70f3eeca55b0a961b93))
(br 65
(k 8 13 0x2941476251d47b450d318dd1561765f08ecf31b4431c371e05774f472fb758f8b01ecbeab63d6c678a59a93d3d8cf31e3a4d51dc68be8cfb8c7482d06c206eaacfe67d843193550556d188d9c54a1a2eccf2381354bd4aa93dd6cee4c443592a51564742397cc6cfc789a95e63033b74c67f08ea44c60cebbc7556cf152679a2484d123b0d64aeece1ba4143fa709a97dbbab097a760b5b0be2825f2788e7f6387b18b0f0f70518b3115609da3862c174f0d3dd6c21dba5d5775ac5dc6edd3fd9c6e97102ca95530513a2757225f0554864dc55e7bad9dd3f73)
(k 8 13 0xbaacb8b6e8c98e9751bb35d186ecd6cf4909aa7ad791daaa9efe55443aec9a93567a9ee65853d1616e8b2a82dd9ed744a565505ba374d98ed27164d49a935889494d7128d26b2f0a7bf85399e47c5c774627b771119aa342eb779e97737443ad66b1d053c46e62d50544d06ced12ceb98b0ca61e5fcb99fcbfa9c5c577b9d9d56414af29c5ccfe53977b3aadba06d4396924516bb055a46d24756a2d4792b71a2d50f2aa9d4b0d18b132334374ea9c2448688c9127b88a75ba0fa9d0758ea45826b2ee0ee8e5391d4446be3aa7c58dd23ac1b39fd5621c86e2cbb0dd8ea5e2448b6696126b0f15b0d3ca9d4ac7))))))
(br 135
(br 144
(k 8 13 0x21a9ead2a533d4f25e63a8eabd6caba8e35d7618b514fdcc669574696205691b35d0b069e18a589dc077b0c3582c71828c92f62d5c60d1eb62d4c5052aa59a4a53562c2457e8a0b1bfc166218f7f9ab072620aa5334528b198b140ef4d828a54148d00ac9ec563882dec21a7eae77978c718a3c96a770a7c153e8d9ab06e6932621176d5460a2959a26ab9d44868cf948cf2ce9f9ac258aa30c15ce0a628c14994d20a9ab04fe1b360ce462b46336134db78c567860c157353eae1822fc34d18c14fdcca8853116ad60857d830d334c533d9e8e0fec193c82a2daec3)
(br 151
(k 7 13 0x1ba83186132266da70d14beada31eea28aa94ec16e7490a3aae631af8f5ecd11835bc60ddcee53a7c4993e0c1c0aeaa5dfb1ee735056e8d464a563252a4a624c5c24e531586daa32dabd88b6bb0f162da535c3832da185a6929536f6a90c09b277a6b170693ad83353a274c149a7c1714e982b6a6a9f3bd5c19a6293561a7c8f470a9e385a52624eee7752b1c3b862b469363b5ee70d)
(br 148
(k 8 13 0xc754b7457e1a9aa945ee9e424c1b3820dba69d8b674f8a50a2a953add152276bacd0dd5497f53e6ac16386e89aa7d830527a1835fb09e457d5262b361a09eb1efe2fa55d5ac118e55d3edda7cd4bf95f51d3dadc37069306ea2c98c243769e3746eddc6ed9cee9f9a8e11bb35868cd31a376ba386727922cbb8dda7b4618a6ed74cdc9a758ea30dd31aee2d7456bace5fc6ba8fa327b679a8b298cd751c40aee2b6776be3c425759ad9e1a59c3351a4358bc7aee2368e3842eaabbb905c4cd6ce6368866aacb3a8c53e6a53d8a8c8bbd246ecf54fafa4c20ac155824eef7f26b4f06e9a47bc4d9d4a6363d8c66a0a59c53cadb3b14608c11e4a399ece9f9a89f17cd727aaf86b12622cd75f5bcce58ccd19a67a3d9e1ac3)
(k 7 10 0x414142c1628306e6c5175608a76cb753f352ee177afcd69e374c5b38c55184ea8c4d60a5ed050c14fcd5ba3049d62a4ee6c70c11734f84fa4d822bb7367b14619790c751b14d7a78bb9ac588636053e63b14d7b9b766b19))))
(br 144
(br 185
(k 8 12 0x28a9aab4c5057b16620794da4ca3ab48d60c140c1529ddae21aab046a4d8305bd8a6a8ac914dc3a5a51d8305a9819357848313573ba4d837b105263355396d4d6aea3d4f7e5f23a8290d51c3056ad7262192a52d61a3060aa9bd8a99522a6ded71ae6391ba7082d574232505add5eda3328eb055b03b95b052d583319adf48498698896c169a53457c14b6c359231c82a7c6bb0d8251cbd92da9a0482aa42334d969829f182c762a8414e9fc38adc16ae534a4c1482dec58a9a2deadd5cc782db552304aad34b50a95365a60c158a1a1343874fd54b1046a7cc360c1632cd)
(k 8 13 0xd70d755d35312d231c2e5aea3d8555a684153ed71ae5f4986393ecd1ae17ca8b5f0aa5232466aa6bc84aa2d71196b94fa734747b0d3547832324645869bb34f8be1368b1294157952a7daec3292aa90555ed218a8edc42dac156c16622c2a8e1c98d5e9b5311d988d7618a309f539afa725b5708db683ba370a0eed761b07074f1054483371f5118a9ad5d47529050a555d6a2945e54ad717960d5e0a770c7052b05af7982da4304eea3a352619b8f19a9f51c09b45b643bb060a1dd6a29b5162b5d875b))
(k 8 14 0x61d6c306a3d6d362db0d3ed5b68863c1431dbb35a7c44828e130460ad46bb766b1918b146a99733bb16ae06362b754e54c6ee8dae1bac58c8a7c74609bb19177a79550ab60851e0dbb4f8e8c10eadd8ca7e6a584a9d243170618b839ad3c555ba374a10c3aee93608314a152e0dbb4f9ac44518dd5ce6b1963824dae3bdcc316e6c7094b86c2137715844cea4596c3994e6db851614984e70a9b157a9d86da14a930d1d85811a34ddc752a4db426e9335b9b04b0854d8450a6eda0a5a0b065aca526ee36d14aa48b8e64d9526db35b9b761b2d055d4add8e8c1182c54766a4651d6896517b6ed246edb46497b2cac1db5bb7317b3eec219277384abdeeb7291822836d6ecb61b09))))))
(br 159
(br 134
(k 8 15 0x16b15b4788f2707348a8aa715a14ad749c93cf453ab6d6a31272b627dae7a49d9a0f2d70793bc9c5954149d9b7b498ab0a6568ee9314f6b51e4c9e8a39d42ca6d398bb51c29b5c6b93e7751d9ca0b341bcc49af77a3cf65a181514e651ca29dd47670b348a120ee9354b364a2ad5b055d86ce4388d3ba4ca8ac2596eb350d228eea2ee5f9ed1e4e1b43dabc167439acdaab06fa38eeb306e0da2faed0e1ac87063969525f6b96709f369aceea397dcc2ef3d48946147670559a47b54a12cd928b5cf446a8c42682334f646d14166a19e99a23546ab968b31ec3dd6ca38d653aae4f6305f2b65db5c4f90f47051567879ea9e5e5e45d94f0921224d52cd928d9514ab9b26ba8b3d116a3873538a70cbd94c6875dcbe5b53)
(k 8 11 0xa2d8c59b14b0896acd8a146b30754bd673d66c9c5193d0ad31cbea64bc24ee73d146ad146cd5493d2b52f25a5798a771626698aa759c944f55228a51aa65a4bc968daa32cd8a153735242cee73d1752bd532d06514e579dd532566c4428ee64d5455983bace4a5ac2357551dcc58828ee72d97acd8a24e9311e24cc4a3c1eeb6479388d25e1ee4f5b092e8ef6043bba4e33b9a4cee3132568c0e74728f0b631250f7d31988dc2dcc2368b6b53acd9b19))
(br 147
(k 8 15 0x4648493d2ab1959b342b5521734fa961e0ae9e6e64f55b56acc2cd8a4f64aa584cd42ee58d74ea2ba752961211b19a28b12360ad10b3cd4b3cf6c6b98a295b9ee4c5797612fb4aec27ed34751884cd4234c64fd1d2773292a39652af779ed8d4a27b5b28e27ba3b5a8c2b4c63b8ab498abaec2fd1d4773989453275751c2b56115ab0e8e8e145bba138502f53e2ca3e5d930fe51d1e0bd4fa39edac9aa8a4c50530ecb957df989af93cb2e7e7a28acd28aad0cda2b4455cae1c48e4147928a8d47cf74628b0511e4993f3d03baa60a425751521e54a66d867a33084da67b2fd9d6c566ee13f59048b36b26cc82dde6a33ad81ec5e10d26772cac49febe28c7f1469fa38570aebb2125259b5b0a31ccbf4797dcc82a9220a66eec31a8e8e0a584d94296d21deaf779ed8d670d)
(k 8 13 0x14a62cd414f2ba8e6a68896b34a386d1cab9359c90db5911139bdcd496c34968b7d24ee5383bc64abce6b620b39bde8d6614796a8b0d29227e1a5251369109ab90d87d6c528a59a825b450ef69b5a961aa327a27b49829054d63231453c365a65c8cd6c16c5eadace4949ac66ae7729e12b3c18b3166166a6d161b2511a628b315759c666a1776715a3b8c3d9ed2a305fc295717c47a3811b83c2aef573bace1b2d13502f98dae4c4218aea53bc35470fb9945177570b942a1369057152849deaeb4acc868a2ab6a6c343351229ece15eaeb384c945999a514cfacd6996c46a72f)))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x80018020000000000000000000000000, 0x200229402a2200000000000000000000000000) :=
  (br 134
(br 147
(br 108
(k 8 13 0xa3062a9d9343042a9a9f28e5dc9fa16ca13b699aab4a33109ed952f13a93b992f61565a196128e9312aada5f439f8c0a7ead0c651c2aecf3dbbacb6312f62a0a52d774beb2a38c59e8af14bcca12554fecb43a69b42ce5794f3d0c953cfc1619aa7a9f41d6ec67b15e18d5628f050651e495a58a3aae0a63b18ad0ad90a0b5b52ca3dcd260adb2a534b1922ee634fc1427c82a2cbe86c10fe49897d5c87cb8a1e244f54353ddc9ecbc53b565de8cc65442f8bbd0d5e246a25dec73d0be3aa52416a22a4af252aaab67bb73b8b1eacaaa4c2355a0bf7918a5492b3d64a9c9e8978d58746aee7f23)
(br 98
(k 8 13 0x56cc90daab94f631469f842d8cee0f36159885146218bb51d0b3fcda34ad893608f612251d8c9ad6d6627b4b126b5a8c5d94626b7f51eb6b30b3b58833dd8c60d0f7e2872927f4710621482aed275bcda7c29d1a0eead07948a9c3ba352613c5392677083918bb49accae1269104ec8d4ec93d87b093a1d2c3ba322467a950c1b4c153f7727e59a8614e48eb21676b147235681ccb3b5dcc2ced7235de34a1959586d7719e8b348cc6967b894e4fd0eb64fc4fd477350cd9ace8f2f066b589fab4b8a1f4b13f568c152d3f5b4981b5763dabc4956b9fa8c608795282fd1e7e93b996b1ec3b87b2953e8314ab5a8ec651424cdb3f1094fb361469fb585127d26a507949b068627c305094fdac16d634f9ec1dc9fc994764ef613e33b9a4d6765)
(br 93
(k 8 14 0x27c20b77a389e9469fb589f0bb95d2633ad853cbc46a5e51d3f6b090944909f49f1212ba4c675bd9accb3897cff364fed621cc625ea3da42f65f978274fcc411e2fd1c4f4bf2f43cfd4623c11e2d2ddac518fe20a5186f7f0f2474f98d6613a790c60f34759d94414209e4ce19b121cddfd7719d6ca28199e51f472ba7cac82b8cf7f27e15d668fa3a352773087b58b3258411d4c60c1c7966630a731ddcae1676b19d4b54a1fd666098d1a10e2cf1a1827906b60cfc3caced263166a34fd8c2cc16d33518289d9e921087592eeb314656e43290a9829a2416c35128aad95151589b0aef3d4685398763cbf6b33632e5759d6e5f23)
(br 83
(k 8 12 0x286919ac4fa1c3c90f6119225f5b50cae3255e2f42ca3497a4265c2851e8469b09dc4bd822872f091a19474b4ec64978c148cd62950e14546ad28694860d0c2459ab3b085f3046aeb60eb7b5af46b1ace32183631534356d1c4f8ada596b51824f674728e910b6c9a7cd1899aa9224fdad6609d648a2932c99f97c978b648a8aa5a192f09790ccac6ab44888d56d544bf1ab08415536915345bbb26462ccad31a7f14a0cda3eed669128ec73d)
(k 8 14 0x598d62b8bd2b526730b3319576328a28ac928a5251b47c49452af195265e32441850e62a96492d0ef3156cbf1a2c79751c1175b478ee1dc6f5728e6495a2b48d166833249256d471bd14a39922b632326926dbb90ca3ac6669572449fa8cd44c4a6a957a1ed5e4c55b4b0a5166adc68a69579addd65b18606ae2b6d34daac24509522158248433aacc15290f21e2ceaa8d1661e5829f5e9355d5650ee1acce8d1069f2422cca584982575694303fa8e63b1849a46874b31a425222c659965a1924a68b3d3b1a7fb4cf439ab6bd947246872f0bad8d662b5260aeb32972e574529672da3a8d3b29)))))
(br 159
(br 163
(k 8 11 0x12f08f9ea5f6b119a292914939cbd22a7097a9cc64a497c66f615a4be32d71650b346cbcc6a7b5a8c4a977a58d99e8a327c5991c082bb51a1e5e28b3d14b6c99b3519a6ccbe3259c518a33194949b1497aee4a1326d0bd9ea3cab25e2759ab31ae2349f31b2e930da498ad11e2fc6576087979b4314da52a7daea396dcc5a53ea58a2d9cb9a920c6c5b0dd64a28caf98369364574d9468a34fc446cd2652564ab95b4127a438aca1e8a21db2264b351a341b46c9e4514da87318d751a7e5b632b24f68a5a49ed166211153cbe4a14b29dcc98ab46c8d9c49459885171377accf65b53)
(br 107
(k 8 10 0xbd13536ab4a9cb49a84349c8ca5946b1896d1521a98ad2f43295aa991a9c51831a449ea432315aa35382b64257e979319328ebf2349ca427c6b5187b18c194e75328c9ec8d4e27a51edc066775294e791215395a52d3a4899526c513d96a52056b054e63a98ad14e5f51821eac978bea32322b5522b52aa791865304368d246ab45692a28d1aab49b644be460a520d84294628cea654e5f3d25f193c891cbc10f2397891cf443cbc5cd4a0db8156c86a6332c636509a985ecf646453289329c9184b49a3c5296556d3d36a1d1abb)
(br 170
(k 7 11 0x4b5232d2a290e0f693abc6433509464aa212c9c4884a94c9ae84b612a556a9cb988d9182b6a6a715349a1eb65cd6324c53a5a90d4c4ca3297c8e7abb12d9e89513b3d0c237a2852cf4b6192810a9abca9a14c2ad90b3c2e6a1cbe322a6a715b3d147659689f2beabdcca306353a6f539096f24caf25e3baa3571265453d46cdc2544a8d49d469971792751777979971177912b3da9a9e46d9)
(br 177
(k 7 11 0x15b2ef3d0a728db2364bb2b2adb296518a32f77a2d65539ecb4167334f75b6294910f6767c943aab21b251a9ede584b0d4c5266e526ea32ea7b0dde7b23296c4845cf48756829cc61ee7a6b1826c6ba79212874885de7b230a7135ba98b3d358c53c9674398db21978ca9d4729)
(br 100
(k 8 11 0x28c58495a6c8c316421dc48eea48d8aa76cdbc92d9468ed60e721a992fa192136561053b15b37791cf453b26364b2c241d4c56cdd6865de4729097b66525246268b2f197a2d6446497d854f6f4a646019a9d8b5b4a46299f7310e6292167d4ce6262918a7b7acad925e8cca5479b242a18aca7acf0f2218b7d0c45c8cd64f59f77097a8ee64a687673b862a864f6466b12f11ea3b982751e73a983391aec08fc3d4c663db3d0e25e92a42494cbc84c75325e9289f0d9306eb2f94d0ca48a2b66de9481990cb0d4c51712516b32f9ec8d4f8d)
(k 8 12 0x94d0c49a7cb98cfa184999e4fab8d933c93bb89ed7d5327a97d5c58529a1d9cca7712f314d936833498398cc39abd9e8716725e4fa768610e4613b4325eafc8c9ea421ce5e1cf0ebbd4ccaa700792fa8cc649dcc4f65f2305f9786ccf45691e7308e2f98f0f534384fb26b348c4bec2264364ca8725e799e87321d5b53538ad96b91873a9c842e7679099c48e5e51a9c46ad608e49d6d67b98c39214bf2e73a99291412368b5191a1f36bb))))))
(br 135
(k 8 13 0x2d72937e0ef21c2825341d9d9c9f56d6c90a52ad890ded2651e0c2b4cf928a394d8cb1ae65cd194a92d12d31b059a13f7329d4747049b666215aadd064206553b048c9e4831822b48c9e726930d752a8e534b0a731ad618a18d76a518a2ec514eec552a8f060a562a8ee72f12f608978e55a25ec18c9450cd9687727c51cc6a797a9417197a04c64f92549b058a1572f0a714e6397b04b294797cc5b215224d822cb358ca559f43)
(br 145
(k 8 13 0x119544a997754e862acad9ab6435ea294a82a30c53d85458ab3a095b55c5cd8a79256a75915a15b356cb345bd7614456d655b28b6f6ccbc2b35382856a2c56a9c569dc4bd5b436c8bb0d7065a9aee0b77161419536b85cd97a99957757a8a520bba9e356105de5c2a78d5de1d4e6bcbca282be5ca9ac6635d95322d5a13ab1a0c3695554db2ad3b8514d95dd4daf779ecb4518ad6c99e57cad8a6d6e5e4f4c4a835b1414f4675314d6ccbf2f6f036517194f59222c45d4d5b875395f13dc9d4dae5ac84acc5d9514f727539b8378ae8b0d142d445d95a10abba8b3cad9412ecd7a8b14a4953988ad235539b8cd15a8b97b66af21)
(br 151
(k 8 12 0xc955eb6c5059d6d8a3534d07756ace7a534a350db31926ea099b636d250e972917314eb319f9bd4c2ccd1296adc1ca576293a959c5bd696171a2cf6fb8d94b9997a98acdc5675b628ab28c6089fb99313055b536cc841099ed1686173a0d1c2ed5284cf452cb0a879d28f8351ca70a1066b943bba133d0ada1a9c4f49fb9aa6bb146b98b3ab49fa1aa6c5b49471779e971629dcb08a393f6fd1a9ca3884cf547c2d4c556ae55c265765f13a47a3dcd66177671762d36f6ca8e5a46cd954739d4c2355e36516204ab53845b65474fd0c28f732dea75dacd832d)
(k 8 13 0x315852b55107b5ec35a7e962cc5deeb639e813e772b5abb1acd472913ea195151d9a1b3518285187f33d076319b550b1c1459a8d3f973b86795398d1c07fb1acd472956929425775a459ec656509a9b3cc996bb18a9d8e125ac6b5755aec745bbace7b2d0c1bd96b8485da9466c5055a506aa77141aa911b8a7eb6234212ad628c194aa341bda4c2355a66d6b5d894dac2eee20d13caeeab5bdc827a9f5ddac506aab8d6e12b3c98cf25a5da8c6095bb28774693e930c5568adb153e2d69f03cd56b6556d68d5d894ad69f84acf06424c9a7cc9262364aaa14c0c26b65ec20aed4bb2ab4ad82b6ca8567b4425abae4eaaa5cf6a721))))))
(br 130
(br 144
(br 108
(k 7 10 0x5bc7d0a53053e41a3448d373b857d36e613e6bac69e15f5535c57b24312a9469373532f52aed13490a9aed4a4b477538af0f25194ed714ec94a95b05d8cecea88a39dd3449b053ec512a4186bced274994623419a7695058ce6de3270e176b1aba2e4719)
(k 8 13 0x4c555429f43e92ad70d1a98d145893a4d3e0b1598b11852649ee66503ed26ba06f45cbc9fa6a254a18d5ccca26ec144c9449d83192ce45b451a224b30a71fc4f4080dcde9349d66c146c499ae1078354e5e9384710f2711a93a9e468b568649622c55226f2d2927d4fa2422c5f9192719d12d112d548c2912a913744b064a29a89152b368a36a2bb04bd3b8c9b43346d569274ed5e89a684a8634fd4c4fa4d8213746aec23512ad0de588896092784a7d660eea714d919829514d4486324d829f13e194895dacea2126c12943c982a714a53a54418609fd269f0aa9fd3e126c11372b9cc2b93e469fd5a26b2711256cdd76b3adb1415b7b11a41e0c546f62b42b726bbadaccbda96988c9a88569cd7b2ea2b73b93add4e6e4e5531162728b3bd5cd4860a36adbe82ed6357192a745d6ca9a5a46d4646cf))
(br 104
(k 5 8 0x919514f552bb15b51d7619e671dc2c67b275499b1b0ad9e92313d59ab5761629bc8d9f09)
(br 154
(k 8 13 0xaab645153a2946793d52d1c9194ad76cc6c51c91b3d3a48c30b234ed54a688319d3b196cce4559622b43db669a157aacf54a18d58d44ceabaa6b664709033e4b393b92313a950b1544fb253288dd1c294cabb9e8a9a7b23282cf56aa43145089d1acaf4a8bb62b6531368c54c424eb149d6cf64f45cc5d8c6a5af75397c44127c6cf6129cc943b973a482b563849536906d5092ad99e85a4d962a0c5ce4e93ad9693140bbb69b4c56cd840daa1255b33d2b68f1b52a7c9ba3619b1b0ad0fe9fbd8a749ed309628a2c8ca2cdc274ca56c9d764e450a741fd629512746d3a33428d329d84b16a259cb496954c9c938bbcdd2724f69b191b25ea729a928a1194ad9b55b27c6c267a465632332f4b42b553270c655892ce46e177cb98cb489d31e8c5e6ee5ed45adad3532b89d272336326d5142755a079c6a758b6923c6e8eb3)
(k 8 12 0x2ee732f25f251762ee5a56cabd44366ae771629bcf67323112ad858cdf3d0856799e8f1b062cde5a273470b63fa9c3b85b1fd4f9f28f7b978b1cdd4712f54e34538b1d9e765ee6f090bb0bb36abeb10c2ac6cb7b9bce64a0adb7cb44f6725d89e96c234febbc3a9c84cde4627a30b3db1b14ada7a4f6e22e233e8b3db1ddc56cb2b084f4db8d27a92ddc9ca5f5b5a4af478d99f17723123bb897aed4e48e6f0918a2753e5a4b491e8f1b25e91877b389ec8e6e0a93349d23919539fc92a9e8cdec8da3369a3ce692b3))))
(br 132
(br 98
(br 94
(k 8 12 0x7a890cab325e54eeb2324243e5f65246193531229f90d6c616b635c52d9e9f29161a7a4258cd79f84f94f9fa1561b2cb428b67146a1cbe7e524b32373fb28599133f0b3488649dd4723a88465129f0b34f87935c9f2c526911199087910e9143e5ebbadc94166a33493e2cd620b14be9ea497392c8c8887992acea22e72503bc94f2a52ceca1ae91a141dd6627c3cac5269112654e461e54a59aeeb735146368aba435328d4a56c50d5324f1e123432ae90d4f533f6b92f13b3f0a352b24528a148ab4a9a369388922293a94b397aef1a09d2453e89031ddd532b8bb2449528d3ea512a24e83519253cacec73d)
(br 89
(k 8 14 0x58e468325e91ab454ec628e4626b7197846d2f449222f12558b3c3ca4e7e17594d8c5c522568934f925b1cfcb8cbc32ac71bb395d0ab631229d8b128e475524224cde41ab6ae7724a4842e2aac855b352c325ad890cb42c55b359482b6d622393a9c84948acd764b639ecdc4beb64feca969212b42836b90d55639e8b1cf4b1c6c24d2224d777309e2456219b5b41ab66b271194a9761fd3e4f52230f191639ea444caecf22ec58a7c2eab19ea44caa7)
(k 7 12 0x19b3f15e53d6c2b65daed1420cc935eb635e7f3d0b11ee7e0af3baa75b0ef519192553ccd24a43d9a7705a49eab3d52cd456c9bb0458946a54993d56c418ad15b6951a94c1c1826f3d52d6c32b06a612755018d23639e93d56d75496ba0b3116c841a8d5aa59a83054e21d7610e6b182a7a182ce9d2454e8714e5d9aec663137194952c72652c9510a48ac686931762867749a8e7e9f)))
(br 102
(k 7 10 0x166538d124e194eeb3588a6abb2746c0779dacd62adb193f26a2c5a327039ad6b156c86aa1473f2ae56cabcfd62d118d93946ab94e27ea99d562b39ccf40f652c3d560499a6326d0b2a5568255570f106328506ab4d283354aab642d9)
(br 94
(k 8 13 0x1232468f3441e4ee214ca2bb0f44c94918b3688b9a46485666512f3c9428992890a1e831428cd2422643372f6112a4e948590cfc90d142432552824f212b9e45264eb159859ac52f30f5391cd6b6bb182baa8a146adb084f8b358b466a1dcad161224f229d935d2be58ece28e5f3f92ca41b67e1f4a72754a095a6a2414241524891b71e14e49d0c1b68b5345cfc083531b67e2429544ea5ae22411e6a4acfc1754a2954ec9145448612254e2243bacd62ad29e486a62cca346413e792c5675b938b30795390ea5978add1497aa6a59faef1a0a19ad3492ac42e945538a995c51a7d76a52368884fa8d275d8a327d4e12325116ad58acc1e53eb28adab8a909f88a745d9524e894bb94e4e8a4a7d7649a292524e4468a9d3692954c24f490d73f319669f2321b64ab148a26c73d)
(k 8 15 0x2a449d34226427d089908a9122b358b3c536ce66e5e1de6b29087a989f14f539fa5e56c59dce4e485921769f19e28d7658aa429cf25189158acec6524af8c3e3557a9cfe733d1559088caab216c8a7c84a7a873514761137326b190d56522ba4a452d753e2bd533f277219e86522c49aa42846f58acc2a73b90848acc308915893ba9c86b6cf26e1b41dea6b3093a9aa67e032de56251aaf63057e326d284a925e58a46f22a436a87038d9a857d62352bc9933fa9e36433d12f5493e2c45194a9f9aca64aad))))
(br 136
(br 102
(k 7 12 0x1236328a5292d59d1c28fa359ce41b7b9cfd66125aeacec62433f9c8529451d67e87af41473f4b45155f9fc64ea27a079c69964a57e333f48ace8ea70831a390a6aab4aa32d914a14f0f9089f8a746ec69123229636122a79fd1d66c5)
(br 98
(k 8 14 0x9d232d911b6c919968f60d951cb54a51cbb020912bb4392a29d3d2ce92a1c92a56c66312a930b22752d07d1de5ad9528a3cb4daa39fa7c2568e5353d0ca46d149d12ac19f8a396acc9e843d1d4613e13f25b98b3a9cfc1672f14a59cd6361468d08cd1d290fa7cac8a3b7cbe7f454893513f97818d3f1b3392927f1949d141124391a9f9fcb53abd09f9f8c94fcadcbc4f99c4f8343734fcfeaa4bc5bd473f648b9a7c97a8e1e77b381832f1233faaa937310f978c6b267e7709909fa5b24d92467f3d538224815da9432a9c9fa5ea325a37a6a9f6b89a9dd4f29ebd2aaa996bc294ba7cb44b4a5b26e214ad9aacf66f21)
(k 8 11 0x12f4d4598a9d75525cc9560cfc2a67f2d0bb9e99f211521774a9534543e4a24a894665a4bd2127e90c945096115397a264b5108cd2d3e274a9978a325f3f92898d3c9895992a244f9694fe5f1996d1d764bc97cfc12793147632cd3f350a90a3aaa75724d6332d948a8a4494894a25522a4674ed144489128d3a1424492fc6a46a222423aec50912a925e4bc978b71a0ca630ca46a4eee9da2cfc5287112f5d8714fcfd46624a90db3fa2cb464aaa14b4497653e4d3e2a49fa6ebba9c867abd)))
(br 140
(br 94
(br 158
(k 7 10 0x26b3f0e21c6379d0b38d895092c59fe249f834e24ba08d21cfce20db1b5243783151295bbcfd2345091a48aa9c525ae9452c6361d458a467ecd05a5625a557bbc9c1e557bbad32f598b3a48a298b892b458e8f259fcb427e9f48879245761ae5d9e54e5549da476f2369f91a27e8df4c666355526a4c6bcb56321)
(k 8 12 0x27f21514a2921ab92153cd493a5a1214fa1487a7452d2fae8a3909b69a1e43cc849d5982bf559f8539e66b2109f48a964fe4345adb148794b58e7e4fc979274fd635d608534c131c3c4fcb230b3f9aac59a3472729a8dcd449d63accfe8a1634309f6296944d3445ad2c125e8dacc4fa5e4bd6735097da69a2c5824bd67492b2b5897dad4b5184752ec61474b0c53982fd2d472fb9cfe5b47236a593f27f5d608aea6b4b0be4893aa3a2977237471662ef4560d248da5e4bd464be1f5d26a628bb2cd46a2cfe5b29))
(br 102
(k 7 12 0x27e6f34a4caf0a3cfcd2ab3144593f9ec8c27ed9559ec2973f3398a2acaf15650526ad6c856ac4419622c55ad945c84488b9abb55468ad27e0ce4f5549890939978b9a4e7e17349cfeee771262469224d8a0fe1dd26910eead58c9c0fc938959fd7522a79e893a449ca5e8dcd42f8c50de2451eb12385868a519d418c736288fa4a454f3fa3acc578630ce48cfd561fc8d24d6626a2cd3f3acf562d1)
(k 8 13 0xc10ee2c582b317558cd445966093adc9d3b049dcebf3f9e8a71dc9de0cb367c844f4ee1465d5b2755153e0b1a392916297d1d3ab39a8d92624f8b367d9492a8b3d90cb49fa1e29e8a1b47b6c8319771b4b47b06bd1cda0cf4b254b113d51ed652c4ea5b3d36a8ee61b4b788728e52a3a7a63b18b5a4e6b0d65398c35cda60a4e873f4f85153a515832725f2d13d5168e274a39e65b3513e11e4e4f4a2d6c24e7a1a427cad9ea76df7712fadd5cee28cc113e9d0514ea454f3f59823526ad246af30e235262353591a9c2b725ae8af13fc3a9e9a9ea544498249435d144127e61512a3b9a7c4ed5a265235d896ab497a47553b9a113f875398d14dac9262cb8da2d6c15a2a8b71a24d633d93ace42c5)))
(br 135
(k 8 12 0x19a29e98cee5aad1599b99f2524a9b8b1b382bac49e2b4a550452a34b13b92929a92a253ec514a44889948a52246289bdd52d52ca726a318a24b4d24b5b4482b8c6bb31462b654a678315134d0f22b4c594a954625a52eaaad13753cc653d373b929534539dd1a58894cdd3ec526f2549e0c236ad23d76514afcd43bcec5e8f296cbd4e0f34d17662d45462243ccc42b9aebb19ad90d7318d749cee1dd6229a9d9dd1a64d5b4fb152773)
(k 7 12 0x2fe4fd6c5295acf052ab59a62b643599e15b9749849a46b1a7cf427eb64fc7f13f31aeee62e62ec52a7eadc9ac52656c4d2b6891625d893ada96a6253452db2d4944d6a66cd6ca9cf49e896ab5b3710d966ce4ee0a55ddcc13f4d66d5f9fb061774fc9a4c13e5694abba6d4ccf671535d8a9cf525568a9847cd646b108f1128354891a1c54e7a835295abb5e843a9418c8352a041fcc641a7d8ad7)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x8000c020000000000000000000000000, 0x200229402b2200000000000000000000000000) :=
  (br 140
(br 129
(br 103
(br 139
(k 8 13 0x66cb7ecc9e91f832ca4c5577b30645a0a27a1ad1f6bc39574717f07759c3c84c767a4d6f623b3d175b08b14f6bb979f86b15ec523a8fa593513d98ad4989354c51ed910f1ecb68f73082d366220b659c858a2c4769a4e6d7b39e94d0459ac8f8ecf422d3d0bf653593d06946d9417ecb871075747ce69629a950a6c8d253bdbc30c48ac6e24448d30cb19c9732d34b8ecf67f8b14b3a94b21eb145848cfc58a755622d5927305a38b10c7d2d522c5573510f45ab2828954750fbacc40df9b2ad6217cc7a3e963648ea62a982ce6ca23cae93f0be9dabaac478c65fc2faff5755e2c156abe2d8f47d2ccf8ab52e736b9ed0c5e48fa5859ab67a5c50f41421ea9b489d246ba43e8ab192827a6a5635d48dc457522b6a8b479a827a58a44eeb313f3babc12aa92d63cac6fe48cee8b13f9e945a3a3e635b)
(br 163
(k 8 11 0x50c628418b14595633a1dfc2ae874f156415412726d2d2476733d5495113948dc4c98ea0ccc345cf5628f03ca367f59883579454e412c5b58a4425c6d1e26a82a7a8fbf935695712a3592721567f98c145f5934786573f6b57a1e2657d64d573da191c9e935a58a30f4d98793d41686286a909d23a8b8795b9fcc44ca9e52c58c3eb643e8739349730ea3cd2d5e163832b74b01aef3835895ba5ce43154523ba51c94b2c6e331296b98ab8da1e1b2aba1cf522a71839a99b98835a62a711d5a95f58a3ee60ce25b5fa7de63623d5913982a0c19dcc3666a65c82e7e7296d7e8687)
(br 171
(k 8 12 0x45b0c4c5465f0be2fe8b17c4788322c8f989519c8cf361669d27b5f43c4e51e08398dfcc497d479b25d0c2a48db28a9a88a3648589868f0b12888f54dfe73232624c4915889885902bbfcc5628b11d332a8a45628f09c9a44e6a29158ace4656c4189ec76e666e47971629e849563514f483c5d7e7e77056d1f9bc188f5cebe11f9b08eac4a2ace0f2e29eb10be2df31a7a8c5a939475628f91827a8faf92c418a32f84e5623347e6e8687)
(k 8 13 0x4c49a87998ac44c6960d74b2cd5a06b2cebf5b03cac5174b9cc6c183cd9bc8352f162cd4bb9cfc163394795b09ce2d1f5f0a5a8e622c51d47d3e462456b65c4e4db5b2634f11d5a8bd3173916b1d58a3e7e870634d6ad28aa0b24514d61226bc3b2f7f9193121eaddbc27a759193527a18d233187dfc318123a93591d31dfe478717131ab64d6ff77a597720a69d77a596c4c4ce47aacb886713168dbf128e88d048e34cf41091a8c74c611e62cf41550ea5cc44751e628a352e6263c388ea3c8eacc6494548b172f23a785e51e52e624758a6323a559596de47971924e72e1ae961929cdaf0f5b0a0c8d5a48d925463a52eee2c4574d6ad0d662b245d6a31dcbdce7e6cd9b0a8a5448ac4e6ab066ecab14f63a496b30f01ca54e60c6750d6246e28ba584899cac89158a0a7355dde86a7))))
(br 88
(br 163
(br 155
(br 71
(k 7 10 0x4149c8677d2935113e68b345262e274914cc3c5ea2a1b2678292d0cd8bda66bd922e82973db969628b4cd5322d37315682d8e93bf2b22bc5d0e3890cdb49225aa66fe22a30d8c51d76c25b5319cdc452d3258cc2cb62256c58e977935e733d)
(k 8 13 0x12d0c398a2c586ba263059cdf450d16ad28614e6d14ec53d88b11c245a9238ae9f306bd9831ed8aa1a9cd622455a9c2bef612224552af2b69f629667b18a50c8687959416a2969fc6f9706d16448b14f645820a3a95d163321e2cc8b3a9ed4e1ac3dacc25d0d3e2445192c3598a2b39f599ecc33f93d2b29e9d42a663350d79eb07152ba574fe1a4a8b34a8cc6f650db30520a1b6fe4d55db0889166992bb17b215259e649c9332d0bd8a859917179ae241ecea0a9b4a5a99263179a92d50e2a26339574d90afb8898ce4db7b82a7c3a98a8a93913f1722a998784c67275132c519b35456d24e44fc5d43bd9af5a791321498a8adaed0d39289452cd3150f12d1))
(br 152
(k 7 10 0xab1d56b28a5a70f5b12d3adcc264a7c38b4cd545cd9512af3d2d6a8d2ee73f12d8b81fd2a5eb0cae1ed6b538264f6b5a9c1e4c1629454ca3eb62f4b5dc55912db9cf69f0f169546d6159bd92d6b8783317b6b2cbd926b57066b5a1c2f62b5911e3384fb046096bbdd44b705cd88f2d29cdf44560a2d6719e9d4bdd455743)
(br 156
(k 6 9 0x2f65c7074f11687a9eb326a828678895f2ac9e867c1c3e9e0ab549ac2b8cddf4ce8f182d091717bfde4d726a9e8afcd487055e86cb3d2d6deabe1d55155c163b43)
(k 8 13 0x5a4a2ab5110d910245afa1b55a91ae8cd314d750ed258c669b245c4ed0d235d0d6628cd6bd148d843d0d5e50d17692e61acb31b3435587f13ec1878df2e19ac519b4317fb48cd102916294f598cae6c657364ba1eb41d9522b75d8b99b12e87973c8a90693d8ae33dcc19ca9bfab71b0c4ac2abda6e62f36d516b6574abd16ff172d28d995cd8cae6c9623a332ba9ea0b7d1633489982b35574347811f0eafe0ccdabe19a8dac369bc8a762d6cb4866e46c266517abdce7f352e61431be5cb494bb2dae3a0ab8de5d6ba281e4752ba7ca2a2c1c48aa96689ac3c2d6235913256d153a2e3892b5110d9dced71d10fb9aff591462656a5ae1ecdc397f19ab311bbfde4ea94ba89175255f66b5edb2d))))
(br 168
(br 155
(br 53
(k 8 12 0x15d0a0ab2914f8ae565a950cc5538812a5a912202b146692548e2cee12ac943c2a67a58d5baca446f970bdc595f18b3ad6448d97561ed2353866aa492d67065655f2b3a92cb3943c91abe496b371d682b37166a7d0f1253aa86576b291cb9e4af93225472548cbaac2580cc3c5850f1725b886c9477103d62a453e594b2965d4e2c2adb5319c84cd661e62c91a9c3d95f91eac3396548d52ace0dae8f125516be5171a2bf836b91150672315150afcf58348c96e33f)
(k 7 11 0x75be965d58552b93a7f2b2a70579590da46b653cfc30aaec3eb25666257cc184ec96b22e3254e67a7f29d228f00ae9d61c3eb26682f09ccf4259dd1e5646e7f29d239712233649717bf07ba5866a71596be0c564ea5c60bad3c8516b35b08e2ad834da9e7e48d5915c566e22b29b218af5b02a9e4b616d9a48a9d1e282c185c64b5baca44acafe50c9ec8c2aabb59b8b372e9f))
(br 107
(k 7 12 0x1391593c89caf51e1b860d531d564a228c4c9eedf4f46c12339af95f55ee61fc0ff3d288baa4b3d1533935d7c60d6b9c8371ae8357cb8a914e371529f2e2988a9264636e3259e9469f2323a879775be961fc19a9c19ead0f0b74bb58bb9fc0da0aa7cdd0c2893e1dc87b795f1b2518a3367072318391dcc1dd5f91854c8ee62468eaa559c1e5cd62e66b0b635a7c2925b3c9025ea1d4f3f)
(k 8 11 0x6c95c9eb626c9ac2b662f2e24a5547a444ab64d73f25a2ce7298931a59312bea5ce6361ae7e28d390c69af16a2abc4e6e260cea515329191ddcac8a9263592b99b15bcd95687a184e4a1c772e6b05497335c7706ad9de7e0cd8ea3c1ad1e871924c46b43941489dc262873f8c9474ae3151b4f1313b91b5b91d5c5be9608764c8d3fadafe09b55cfc26cf70f0f658d0e4f52323a794b2ac5591db9cfc416d62d7732734b199415c557431a29f8c52469e1feb723bb87b1590928aee71dc1891b5cfc4c53da788f23c382cf767b13d4e4b69108f55c6ca0a7a18b6fad859d053da7c8cacae64e573cd95606b23d0f7391cfc43ed621c5de4a9c8cf361cc489aca7a7e8755d0f2ea7)))
(br 158
(br 107
(k 8 14 0x13b450a9516474f025c3d1f4311213b23b58a32469f146b33c823197a7abe4b0919e69e5b4789f26c8904ce24513b9520f25b4fa3c87830ee599433793f50d3e13e7b2189f2ccaf6f3161eee65756321f4b066d2c2725751d7e478b15dafa969fdcc5193e47cdf564fd4b0479fabf2324648d3e2bf2347dfc19b4bd988ecfca2abb23afdcc5193e57d1f37c184e4b5d16bf23306047e5e0ebe30ee6159b1e46473fcb9ac58e462beb30b88ef75a7c8ed60c365d83afd3d1b0b3b5d0c57cf65b4564f773df95f5670737316cb8aed7d639b9755769f233c810e9e572ae43c5d70723a792c21e9925aa4488962a4aebd479fcba88f52c564f33726e15373cbcff061b54b0794f8ac9e4db373d85ce873fb58b1dfcb983f9ac7bb1cdc33ab254d3e46a7)
(br 155
(k 8 13 0x15958c65d163c9635c67f8312315f88cfec7ab1a13ca7f4b13a5651648845a7c459dc578df2e30c9f048c3c9fc19875b2bb233c89cc44baa4a496bb719fe2c43ee621e99132a7b18afa44a72b30fc184e69e4febf835cc122993f891288994f848d7cd763d585d6c7652ff35a582b771928571ad3e2db719cd744f82d916692b8c1d649632e4b7075961c3f168f1710d70fb9835a9ec643c489449f0a2d1272246c65661e79c198315987dcc87843cf79f538791233f3583d9e43da3cd13fd8f561114cd8cbaac69f2b22b3bf3d959c1c3c66869d49528bf4eb65042b725aedc41fd3e0ee6b11e7f48d8c1d6da48ce425525acc3f16b30b1a7f71ad87b5c5632e33f15256d228f4f888d9458d9a5d55dcacd61ec5)
(k 8 13 0x2465713f48f160ae955233f479aca5ab648c43e634bbf834a449504c9ee1e8f1233a87b87cc491a1ec5a79234fc9f90f14c91a1e6524687a3e9f7927e60e1e14554a7c9191b1419a1e0861ad5aa79fc9fa729155d0f2e1ed1b0b331436b5cfc4c447b169e13ec5cb8669226cdfc8f23c3a9c2670631662e0cae4d55f135c19de9608eab38bcb9ac8e84771783af9de7e11e2f55f8792c65c7f55a1e875716ba189f173abacc474a5c3d864fa3c47462dfc8e821a3e1f8bab830c868f15f55d1f8ba595f0621f8b65c98dfede167832afb310f59d7c4e4d1a5887e0eae29691a7e7f8b2e663c87d7e861b248a1f8bc1a3c4e75613e21e2747e0eae5acaba1dfc9c8246bf739f8afdac4d59a57e4aaba1e5cd61314584c6bb234fdfc6c866da4d94f98d2bea5da492d75237143eb717)))
(br 138
(k 8 14 0x45d0c6baaf3111e0e9313a9391679b3374345cdc08d53aae9e2aeab4e4ab957c6cc6865c4c58ade2d0e29d579119a1b36f98dd67e23cd16b466e625c5572876366dd4669a24e51f059bd0434e7917ab8dae6217ad70224a75e9e73658d5725a18a318256d23319fd6421f7521e48b166e10e4f337052ae8660d5729d1b12d5992da7aaf370438d415d4ea320aca8cf364dc4166f9b25d0cf229d8346c2aeaf432c66b9832f61e2c78550eae55d632b656f7f752aea7e0ee3374795b60c98ab4c1a44c18d9bad8cada87392ea5d4ea364c5cc98323b5e7f3527ebb85767f859b8c594f3f316acd8c33b3a9f122339af62f0b394784c9dc48a9c27225c2cdd6626f71066cdd3f28a7c9fa0ac96289cdfc23c123632770a506b26b2c67fcbd5c33935acd3c47cdc615592f72e32e875388f2b26bc1cfdaf23)
(br 108
(br 188
(k 8 11 0x157ba91722e8b410cdb196520a57a2cdc517062760a13a914761e22ea2a54a2a3b054590530eb1aea55d4fc1c74eb392ca45eea2b4b58ea8b3111d9f8a2d0d4f2ba6ba726d2735f828c495228d3c2229c9aebf3fc18879e43c879d09b41aeee8b97f6bd7e962ac870ea95038a2d5a14f2aa1c5194f584aa8bcb93452d3e50ec6117a19b61e7906b8ba3c08ec44aa876688745d163073745c23cd6d73acfeeb35)
(k 8 11 0xa18fea79d6ea5068b3105d69f714fe962967943c43a0a9faae863363de5c60d0f3f6bcd445d2a4e60a1718bcd4b8abf372738b47851737370a5945656ea55195bacff3735a18b51113add54506567f7113fb8ab6eb3598d6c2476b346729b94b22faf22f392daa28c1ebd5f48cdd1e51487ce429f4b47cd42a51f376b94508ba0a8ba28a4953a1117718ece411f1dbacd6862544a9a221f4f4defa29e28635b89d4276e3353cdd66365))
(k 7 10 0x5d450ee325087dd62e4955d5d4eab50793aa0a21f31ba89b9d4910d73acc6bac12fa87d14a19593a94587a4b2d2ba1dca7669255e8aec9435abb353a84fe4b6919b5db88a90911d66a0ea91b1b0427f7192848a3e6acd4f8a96493113750f36c1c961f5b))))))
(br 108
(br 85
(br 161
(k 7 11 0x19246835b1c875180d4a238cd59b751659b9bf3f8cd26f5153935b7d2c26aad419a228f9316328a42cfd5a22e6b54df427d5a54922cd34841963a0cd44d59a545415486968c751b3d28ea8866a7d479a828e8d60941545531d9c9453366f05)
(k 8 14 0xa34754120b390a3c5c8714f23c094f20b47cb94729d4f9fcd433712a087f618335813fdd4669b53f3727e45c6651d8bcfe6a10f9729c9faae5f9191b22f23bf951204950753353e6d0fe33d7e6e4e49ccfc4f42fd2c0bf6fa6a7b3f8bc8c37819a4346a7c7f2387f1b821e053f33cdf166b16ac5a2e2f347052ef347b9cfc32f3fb984f4cd9fdce8f179a9474fc54a8f179c86d19c2d495618d3390759a81b66acd88a4419d226088d54a7e6e8f1479a9575fc53cfe46444a328e23911a8d2c54622cd04fd45522db4d594223634fd4436a934733c166f0d09cc44c94a89a944a929a9adbe964fc2d67e690694ac467b31))
(br 97
(k 7 10 0x1029526ca39370d7919839b9ac11f3731d1c26e6b51cea3bc289135d4732e2aec53b84f88dc29ac4c58a55c814e9fdaf232e219b05cb882aaf4d20b5fc1888b1435e0a9d21248b270a2724fc1488e0c424cd829fd47cdcdca2a3)
(k 8 12 0x1c411a8745d2c15cc6262772452a82818e6f054daa49194348d3f10263a690e137c198c2629d62d342a66e2b69a9512a87a588e953392ca34cde0aa7071504bacc55a17c4691d0c68d2ad440af23b586bcdcc68b05398d1b3f54a8c534634149aa46cd04ad3487a59231373782b044459a33466a446491b833193754443cd33d0ce244c69509d888510ce6948b369a27b23181a888d66cde0ac55394d1468527a5189166cd491c142a34d8ea0ac517f12277628a6a140e28526f836b98d4682b25521639ac7427b358e8a32559204e9d66b4b4f4a33104edd4ea29731649170d7718e9c426c1acea87a5b055a9f)))
(br 98
(br 100
(k 8 12 0x912a37f2a27754a7c2a33748abc2655225b11534994e89910d9b98d22a712200f98ccf7f26277549a12a488911a6a74a6a229153a5422254911539fe6e2f6a9143b2c244ec5663051220c7454e93150e1250c98b2f3796848d662a11131a753114b88cb68e2465167e0920a6b8ee35c96b06829dd3e2869125b6b0a9c1cfe3a3d0c226eaf4f83b877cbcdc1466e7f61dd454aba8889bd6410a4ab0e6f0925a254899be044765a98daca22a43b912633095ea2a3)
(br 79
(k 8 13 0xbd13d3a835cf4a35e80b37186d2c9f8b8d6e6f3d1512756629a51187339d54ecd88a44424b64465a1fc6b22aa89dca20d28527451a45660656189598a1435a457a04388b3427e694a99a850889acd21fc4dcd31166a743182dd6e7a2759a9153a649e97a0415193666dcc28e5b474c94330247cde0a2641250f359a4a885d1a4fe42904216a251988cd08f35af466aa21ae1299488690ce9115147c1502a907748858cea9157863222911598b8ac9d522af4a88bc440df478b95e8d2228e8c191f6312215d1b479a9d44292254a659a181a3a47352621be4b4316551c566bb8d3697fabcde0ac1)
(k 7 12 0x31d46910de4f5221ae790e6855391d079878858e97c46a45469906b9ae3a4b5510792f8d2812444c4919ea0b1d4790f10651d0b1d21e1463b310d69151aa48e8bd04f4a251857e1c9d35cdea21174eacca366c45220ee4a8489fd5b0ff4712a371021e5238947ad4398570489e67b4747858e7a6b27b1d3bacc246d73b818ea2d73f8d726ecda5b0f2b87f04a9fe6e57a3a8d32c3)))
(br 138
(br 100
(k 7 10 0x4c74f412a2185311068226e9f9446bd1f06a32461de6255d3107798cfc2bcaba08a79fc8d0e28248d0d2d28e2a34729e869fcc462e7f2351d64a195912a215a3659898b04ee16aed7918a8951c29ac53b5c4c6874703fdee62c2931a1d966f05)
(k 8 13 0x24435e0c27ecd3ba7cab123ac8ab668c1859b35594f956759aa345692315ba0cdd862b55607f34ab5a22ea57aac9c8575d66eab98e9f60c144f84fe4759488568ad53c15a213e53b1651c4f94f432bd6582bd2721c68e18e7127a912d3770919b9ec33522335828d9a96351eb24c4cb9ac3f84168763a38a19ac7f1bcdc344fec704acdd9a51d39828cd46943245479ea9e824fd2327e0ac9d72e3f9de47570a38788f4703ab044f70a919a8a3e144895a51a0cdd8609598d0d2313d156cd4893f13d4e94451d5b9e94782d0e624c498c1453b35833509ec8c5460a66cdca22c628e73754f451e625253566c16874114348d22287350b330e1f312b655ee2bfc8d3a10fa1cd44fd35bcc8c87cc583594f9055641228dcd67a11d318290f28c23931a7a7eb27f1314f951828608d29faca9d7a99))
(br 83
(k 8 13 0x829a44595c51a1c2a51a43e3a2d2691739fc7437831315ce0aa5dac4166e8e8a95191a6317b5166e2a442a0ac110520552215056087ed224436aa51a274cd19a91075b498d29666da66e26acd87b06229f137a29451439ba6295ac89b99486a6295137459374c61f45a58a1b0ea5ce42bcc6545525ed833782b24bf8951a43053ecd9b8694fc274d22659b370484e983051434ca349bc468213982d0c668910d616cf63fb353225a75182cd36cde1aab1050828ecc5521514263ad74c90f2b48d07543cae0ad439e4569a4db65475a207f4e83fcc55a9912a4e8cd0fe9d2d4ea0ff310fe268bfac79751c8e28e2335d0d5ad113250d1a51c98d3c5e6c73715da3d0e8291559410cd13650cd3311881fe864ed04575354ecc482334559fc3499b0f28a64a0834a64511322157a4198aa459932293112653a0aa6354a453f3d)
(k 8 11 0x13920a4c8992229134859a873946e241478ba731148898c155268d944153219a991354ca46e22879755c35cdec64d4a1d768f410989315795915baec5d67114884959b410249173134c15524c46066a91131446ea1049bc45318285795b59d766bbf15b48a62444adcc60bad075ba8aecde0a28781147a1a96add766b414ca7c0679b85c6b6a3d762f114883193ec591e23d673709f9b9312ce8e5720a9ab164794756e621225d61e7959c5c518234d6a34f83c97c6b59b5d32c3)))))))
(br 161
(br 139
(br 148
(k 7 10 0x27aa599b8d11da5a7b812ca568b5a3da422d62474d632457c759e2b29edfeb745058b364a57c65eef59a289e962cdd159226aa2b1a936b858b343034b6c85ad64cdb4cd4061ab56babb48c0d6c98d7db33db882c56ac0b3460ed631585afb6460d3daf983152cfacd163b3f)
(br 158
(br 88
(k 8 13 0x123cb91c3697a5f17532b24918ab0336bb23d5a7cd62b29d3565151723addfc5d5562cacfa5c74b49ab2bd57471319a81572ab666aa2e65162cb2526a99135b4eac5953556e653a24c36447459344c6e2655319a9e44e9974f8d926a9d458b2e5d2a8f0794f9364ec39e0d1ed1bac3c87aba33cb8d74cfa975fc795d2e2829255c5758ed7f5641424b5fbcc76ae14bc5a3b7116aa2e84c4af2bf88bc5cc6cb391354984c94556d671a9c8bbd5c4e445b66f236383bad7d598e94b24bab5cdb91255653a9c94b5cc56e4bab6e71a91125d5da41bb12b51954591d5a85772bab9ab66e33f)
(k 8 13 0x55e3b0910a424b54c81450628a3147b249f54cc45d4af9382da966b24e7e50456d933184a444f89f16651d3955b451a141235064faa60a0d6690d68d0eac986b398ad45b0cad8576466311e43cd643d58ad45847d6e969f4c82b5a28715256a5498a1e4c68a8484c7575f263579c9ad929d069234c52e6af13f9a8d2296d146ab53e047d5d9a932fa2459a6b09fa4f262af3fbe9740d6a94d7022bf3568a828d109a09a30555898a2c4289d047bea452aab08bcbabc3166213935a4531bb9318ea82a964b644c6ba0e6abab8911528b1772cb8f4897e9628291344626eac92ca23eaf1d08fb9d1c9195739938991353ce6447662688935a83c97d677587805c474895b68e5cc491a264c9b886952ac99c9578ea3e7ecf))
(br 163
(k 7 11 0x306d9334337335d022cc1c8b073558da4ae855d342aebb4166811f7b61ac42f75d58aad73ac86ca0c3671ab4dcc2d2435891d6caae0b27098aa48eb660a60c6095f9b30c878b3af85ad82b32d91d2bab4b3487ab04c61e5f49dec55ccfaae4330cb60668f16b65c8f9faf8414f39f9b92523b3523b8387a2d6339)
(br 108
(k 8 11 0x14132e46d349ca1f35186a0b061a34d5051a1359cd7d578eb34a0887c9e9a4fd6912661d7e6b4b23a4768a28b7b5755f28aafabb83195afd2e6ab132e24d5619ec94764e30445ac51d035dac54a3d62cd9cc149a893a734107543f02a2cd42bcd71da583589ca4f974f99eaf1459ca12ab8291d08b24ed2678689d53b11e8bc69af390ba9ac8ee0d1e0ec4792b8d4587923a8f49c3d636517f8290526f4b6490516264e340c1a6a7e0b7f93863d75cacd45f736b8b267e2c61f5b)
(k 8 11 0xc11ac60c74a58b51e424e8ac158c3c183054f8b0a457b0924620c2ae571af572393858e544153f09b88bec9c13bc6dd51e564bee6e7f4513b54c259226f4b3345c44d98248d96eab187d6c20f2e23858a974510552e8b9b64858b36c926a262b1aedc67e52caca3445966b187945039a6d3ab12a42bca5a2e8b1d049d2d5213a9b13a54a2d630f2962344d4d74b263055485ac7487917450274a28f5870630c732ceea9158ce6cacf)))))
(br 159
(br 83
(br 52
(k 8 12 0x2bf77192a69458e858da4345568d9a8c925f4d1620daab46cd6ded92fab8a5e19b9bd16b215617555d8d26d99ad6cbe855a366a48c4c89948893a4562abacc5423a6e4d696b88871498a8aca4e87a2e3571569696b8d91a258d163b2912a54a6a4749a98a991b2c9b8891d64b1ae3352c71dc097724d6b2ef5f0736398f9394b64da3bbaac9a8d98edce62197238d7895dc247121ceeec9181cb999bbdc40ce39ddd57632ee918bbaaec631e7352c92eaebe2978f145c7b4777b5c75a22468b066166915595d57d6b9192712777a5e3c15233db863ce6ab29f23cb8b18b5b5aae4fab326beaea314a94c86b5688eac77523b2792dcd633d)
(k 8 13 0x8126454b24359666b9928d0d60ea670666b458265221f598861828711a4c899b88871ad929131a7c21e8a253492653e365622c4911b236529b4835a667a9fb888d2c446a441ac8649a7ec6514431cd9233433559a2ca4918bbaaec608b35a4cc79cd4b06bcbeaebe2978f145c78c0c8f4777b5cf4b88671d53e0eb7512325514d7518eb44be977b88c0b24496ee98ac6be234b199dbbac46cb340516ca2a9146e066a2c4b50bbaaec65d6bf3d1b2b5d463b39))
(br 103
(k 7 11 0x5182aad45188e89d68e6c6691ac51e1064ba7d5c418566b64721f2e5dc58e24516b39b4e51d47c9c1928d47446a3b5911f4b05790cde16691624e607348aacaf35ac48e535354744e51a8ea8c8eac4ad8b1326a35908fdfd2c6f37)
(br 73
(k 8 13 0x2531d1862cd62456ea31529ac9bc3a969348546e2a6dd462a5359378c69f2b24a69611a8eaac9495a9f6688ee0d5b454b8ab3514a56267252364bd8e84793d9caf4d158a1c338949bd3e0d641a7c47652332a92f53e2fcb827233707775599c13194aa4c62f54b5dcce9fa7b1c5889a8334cf5f5463ad90a32f8d933ca43887151929102ab218371b25133ac5520488c2d91c59a676380ce4d4be9158ce454a0d7a2a44b0d594799918d92c6a94198d3ed7)
(br 53
(k 8 12 0x1350e7834788d017c3e1baaec6830b12389d2c48273cbd5c5cd7718ab9e0c11e539bcb84f952c55e8c786cc77062c69ca3448aa383bb97c9488d4e866cd45693f290912359b1d6ce5d56c71160b1b1cf41665ee3ec715558252abb1e3d1e163acc542aec729d7843a5258eb3afad82f5225895b23934814e41a33da68588be22b8566aaeb3630b1316ee4f6c71dcbc9c9cab62b23177fab4f8b12528aa8c2c7565d55923a476ea54529ace6f2eaf08ecd52a086991b2ab54a3c6e23a58abc56529588adaaf838a846e5cdfd2c46935b4e0db29f238b15654b056737afc089ad67575b0589cc58b0d163645e952b1558aceac2310c66a96c34fe0ccf37)
(k 8 13 0x26d62312b13789d2c42c6d2d94f8145629b1b215968e2562ab2962d3abdb969316d9dfa7ccf37356418be4e4365571d19a9fcbb1c9489aca494a06e22046cdc595020552ab6cc746c87940a7ea22ac6705154a3c518b69f58b5c4e89fb8a7227f2e04e9125f97962ab1562528113aab418c69f6b820e521775c67b354a53a1634e51b774bdb2ab1af4e44d4c59186ca8f5f71e38ab1abb8c8f2e9f25eaf8274b13997c5899d562ac348bab6556634fb5c5f6f058a3d220b12d85b37cdd3e08f6caad2f094b648e9f41833cdd86041aac55b648ec7192336cbe3455d8eb22d26ca7a8ad8e532711a19b294f8acead5758cdc861974f84fe5f0609dcbe0d2f55b1c19b41c56b21076394c9c66a2a4d494d2db20e7ab26b5758cdc5f5b)))))
(br 134
(br 147
(k 8 13 0x4fa653128c2c72fa69925ec3c1fd9a1fd8e6acc70994e9837b3183920a6d59aacdf9862d21fd66336d6aba39650c2a66a3054f9921a241582305571d0a9306ca82a7cc953ca44c48ed45325ecc75482cd1e9961909648bd5f4a6c3c408c32cd2260d6cb9a1f4705560ca410a51205524a43fc158220a6503fa9d9a23ca74890e6b4cd453ec512a415294e482863949471a217d83658edec48a52123658eb1d562a4c4d95472ca102c18298d924a42d247cb8b19837d53cbc23b51a68b2a144099a3ab16534b0c1be99a051d8c74cda8c153ed9041e55226e6a232b4743e625643193eab14795648b4cc4649634c4c2d4533595e8c319f4ca7c2aec32f0abd1e6264d66531523a475322a59232546106992a4548c34cc3c689531d1528ab26b22722e7518eaa4274c645b260acf)
(k 8 13 0x4fa1ca723ac7296a88cba9d5764b642eb5b538af0d687ab9770aca1d175764c5453848d4e75b29b2424cd9684fa9d63041ead3e53ac6326f617ee62d6bed74d5da460dec1a26d53d8d57478acbc30db28a8a92bcae20ac9538518a3359154a95c358ae5ea9f6e2ea978a08eb2f099a0b368e4bd93150cd23b05a3ce6f6132750b1cd4bd8aa456651c1474bc099b291b33905eb16a3092ea6686befa66cbec6306a32fb2f32a94b373f154fcdc476721b267d94acc566a6555b046944634fb6436c565e1b34b26239a54a3ab8a698aa906d46a9cbf94e4c49162af58e1229f2a4c10c1a7d4ed933c14b4fd358a67d6c60ca3baa9630cb3acd4425f63307579ac566e474912a222b69546635904fe566a58e3acd26e6c98326aaca64acaf62a0b4ead632591a9f53cbe8f0f))
(br 154
(br 135
(br 163
(k 7 13 0x1a2b0a7c4f966b116932bab28d3e5a49f08e38acc5bf560f2a71c5665bd165a6f77116998d5d6391122654b0c756208eb1146656d26ca7d9b8323a22d625a4c98d160747639d981454989850bdb2e04b7cc74769d595d3036f58e373d1612455dc19ab35795b7860e56f6346b9b3453b46c72f)
(k 8 13 0x2f4c128a5fd69348bd17b3735c9eb1162564b117c28d1a58a46ca1628b1462a51765ab97b9bb3c306cf5889790d8e5fd4b60c5899f7b161c1b2e9f9b9ae474357575ccd758dd4a7a3a27c9bb3f034b0d75a6e32fb2863a7c60d1649ac6ded90bd2641fd2825ac4da264bd638b16b8ca8e5e56c62c2b12c2b1a67369ddd4bd89f5eec72f027dd545606c3839b85fe777513bba8995d5bfc191cd714619f75307455885d4f33111e3cac42f586c1ac95eaf15066da4599a56233c9f13260c6b20acc2cd3e5e98da21322653b13b3ca9da24315224d22bd63899244b16b8912c44989d4f915364a93443337f98ab2b14595eaf3d))
(br 141
(k 7 11 0x9ed8d66ab273231634e5675f0d955af61b2a2c8d177f11a9497a275292822448d2ab64bdbfb1c23d62163450b1aee5cae22cc7538bd166abb7b5c598692c6e268c45c8d5a2f458b64cf9c94b13946b3435ae232e83246c73d2f58e4c46c94e91182a2c142cd4ecd17a59ac5af770c8decca96d6260d692ccc7af848a0b693657b105bd871b4acc348d7468569c45fd06d11635a51a919eb1d5747)
(k 8 13 0x2c45a557c1f2c51d57c1aeab32caabb5617151b64c099b29a5a7c58e3a51d9b2f28a36440a8ccd4f86ba53451660eaa34fb35633b051acc58a2c45a1eae117832ea55cb156e8a0a346dd7036f17768828d1765c0d2db260c55d56162d7ba8aba3e0ad919a08b58adf91af96f58c6cded57479dce455b36584caeac132ab4e95d60dee8e35ca39e4156a7a3b46c61ae5a563a39591ae28efe9f06b93e522eb7f68ac6af9b1ae31efe163b4efe8e35cb4d1c6773139162d7ab8b1da54f048da5653a91ba3a3aae7618caba2c16211a2c306b257aba7c5893a16d82d7177ad8a32bdab28a8299ac1abce6465d4c1aea8b2ba9d89ddd4a2c1466a8b83aba7c14e27db851a4c6053edfe0eaed72d25a56660d99576f7470b128f2a36e6df369f32ab19d84f9a2cd18265ec268d160a2442472a751a2cd97d8e6f15)))
(br 164
(br 99
(k 7 10 0x968998a8609a28d6cab442831c7420efe99628a2a472794aa443c94e6cbb98c11c8e4e4ec93126319b493c8d1aa71279788d2659a066c9e9a8d085b2c75b2334c119a4eeb2998a95952c96aca3068a85494ac8d166c5652ab10260884a64a92041acc65185198d529162860d662a2a41132727b0652bd)
(br 89
(br 107
(k 6 9 0x552d60d4f25f066ce60a590ab8d89cc15634725b2903f87f1ccb58e51a544f25f12226e91c15293f8158b67f469656315)
(k 8 15 0x58ce49cc548d91e146b120d732f8c10998aa74cf0ab8aa5e4553b56c8e922aca2e1eb123d1c58833672b182a8243d5113b58e8315ba8335053fc544f9153f88299f8ae758ba384790f37d1c4a487a3712244a232a354f9ff2e08d253970cd8ae2d5a7f082a2b753ca7cd6b117523b052ea82e5ef6cf238c5307150ad8aaa3571478a91d5d5059cdecaf3728a2b29903cb057a7f8a89186b9b91e9f132c36285ee8ea2887a462b596787322c9ca3a570473ca7c948ac97a7915b296188a9653715a48866e5d3e47559fc1fd754887f66a3c9d91d918911cc454ad4682ec55227f0ad3fca413c913fa3d565f58c9c2c60a51d29252cd0e7518e858b353e26466b4451d518ece522595152f4cf11568ac61e2c412934f2c305577b93c742645d0aa594cb3958a442738f4bf2e08f34a72b1a3c3cbea7))
(br 104
(k 8 12 0x10f57165559634784184756aaf2f2707f5589dc9d622769513723aac9b67867cdd262c4a716257b3c29d224dca756a4c777b16335aee2cb29454a5b3e4e0ae2ac8ebfd1c8792721f4724e9b239770cd87d1c46a7d194719fc2aff3721e4566e4564faf022a7f66aae4e9bddc87b3ef66312222aad09567aa40d26b54a9d92454648732388a9a446a75e88d10e2308e4dca711ce69b22a65c475fc6a2742310c732a9ac2e86715caa8f2b2324b2ce4364c2ada2a3a9558a2c9386690e1e1fd3919b0f13a66d45620cdbbacb459489516345415b232494b34a28d94a59ab10abdfe46654364f25450b7f9bc162a9f)
(br 94
(k 8 10 0x10562aa4a5e0452d2f415531d042c753212fbd97d52133058ac24264a5a2e5a848468d2cf28b2918f24c9e17d8f31b15528112a2c616393d8613598a86b28c4249e9f62a4487a72087a2d2c5fca2c9d124f9488d0a793a54790b292d7f0ff274f93e2ac1096678b4a4ca31e81e4fe9328cae544acc552912679182548f207f6b92d2747e3c9e1ae7f21c2118254ca4549228f0258d22ac56b2489e53e22448a5460e8a51672828846086954ca4ac9227924647467244be1866918691c5a3d16b1)
(k 8 12 0x2bc48c964d8b155b5c4eea29495610d9f270b5cdd6223c7f5584a562554249e0998787923e72b105f53b3c33e6e4f49dec51e4e1393fc9c6be8c6ba725947f51e4f7b6c895414414da9498a2542aa8d056cdec1af656c8a3948a34168fa364843e972721ebba8e93e8c51e7243e6e141b2a564f7b6798c82831dc440ca54e414a312a51a35b2194468caa341448a542b94eaf67929252550cf47a532511d0cecd9cc142191e9558a2c9799a828a2879829543fad626e6f2051e334f2650ab9289bb360b47588506ba99414476a32d28e5383065f659bc3c919952fe4b2a3234c851a3e7727628ab4ec8509164902c5415b23152f2ca4b58a2ff5b59557a2c9e529f)))))
(br 174
(br 99
(k 7 11 0x1b2ab091c9e9a3649e83349d41c9db28ad05568d1095067a8a82567aa72a293b1445a1ea8c54086955395149d8a22d518ad041346362d353e9913d34897aca2a299306b24d25eb282ff5148c24c1ac98e2a24420c91518914fa6428eca2122453de198c7997aa58abd)
(br 94
(k 8 13 0x2ae4f591654e66209f3ca1c5a927849a5a33d2b2ab87f2cc92a7dae594b1d664e5641279ca4646ace2c5aa0a99a893920b955668eb128e9382cb1b5464e63c793946ef6272791a2b513749c8e91598790da4c9273390e910ae4c8c943cd219d22a945b3c2467a978b11af23083488d798cbefa62d832123689132493b45072fb2851b1f514249b8d791d160a0f2b14c4abc8c2626d20daea3cbcb9a1e4c4b1368cd96c29eff232a30f4c9634c4928bfec5335141c9eb3151325493713f278484fa141a431cbc47a7d0aa906918d0a43cf2999882f8d221e9397aa5020f31509e4faa5620b1b2b5c43d6c13f3d24daf8f146279661ad0921c674fc9d22c5)
(k 8 13 0xe75958c3c58a83390995ee1f2f1058a91a6788b27b591628a93967c8caf5711a58866ac61e9c9952c70f97d1c15a5758b3e2728a88dc4ac76e5056b16233cb129c571d89e9329682a5e63bd8cf03312e1eb15983350fa8ac41313aac6e2a6a0ad917f6560b154fcdc29c4bcea4bf2b150cacf54f594ca9a364366fea7828829054c899a3a9c1acea82c544199a12a8da08468ea9f82b65560954167aa717b9792a82c55925350506922c4597531ded936515a4590559a34a398d4e77e2cea251cc945d059e17f559419ca1f8f28e0cfab8cf3615c87b3ed643ce6272cf91a2c198ad2644e9025944d9d4feab19b0521a7c4e6d62a4d22ad0566acd6327)))
(k 6 11 0x15115158c94238d697a3a639635a68f3d27a3246ba0892e55620cd34966ab1519ec8eee27b416390516955cf42c6a325a3c6c12fa8a450555c246784dceab16c8b19291d14b91ddcc716587d1e7b39)))))))
(br 145
(br 159
(br 197
(br 103
(k 6 10 0x53c2d57a8f08e1629115f9ece44f6bf1d47c9c5654b2bcee9e8ae9dc576733d4889eabb714e56a296471624a96a776cc5c576e61ded623b3d086b106ea3258bcaa3755673737)
(br 73
(k 7 12 0xc30ee63a7c63946d724a438a96b88163c748e8ab2ce4a49546495394756ab114d4c8a90bd4ca458a4e4cd1528b86bd458d62a446658aa32d5633d26e2a5ae5aca49e9ae63858b34504c29128cc7158d731c5665ebd31c54518ad0a95d5ae852543b92947552c54f835e9a19d1b414a458eea5ac755635d62d9)
(k 8 14 0x9f62b1c589b227cce27cd223c6ca7e2e3650d3158e4a494a2a40dc43663a0caa91453f5104ed6aa947854a3d561dd3eb16be0c08bb8b355d589412b2b18a86aee32512f15a362a49fa5b14574afaa2aec956217ab8a3b5162cf450458dc6a22c6ba35eb3151419294b26e939afab6285364a55b24526ea4746ad177192ac42eb83a4b56c59e9412836108b9ed74439af598ae352209137e5cb1c9cac8b127aacb0f2e2c706455976ac928c94758a576528aec427f2e5791d24ab11624ecf51548e36ee939dc274912c53e1615353ec5548b118a631623bd7f0616385162a9162610b0ac7254f8c554b272ed75183bb24548a9558245933d11a27a9164d352b852c2b18549514fc745c67a2a6a2c92ba8eac7065dcaea9aa5c5edf7510d2a55e618244a2d7192af12252d02a94fb1468c55b26b)))
(br 155
(k 8 13 0xb12e22c557153372909ae0458c74ea66d160a74fa6455c55f3763cbcd4c90ab32f714f966b18a8325539304fa8cb1b888a8cfa2d5e839ba8dd428b97649ae0cfa2d5f36324b518a9ad5e53590b8a45464d545588d90d94fb36520b8a45164a59b491274f1b10c09ad3f9b28927578a94d324d712535ac429b5914771488a36ba7ea38316bb998d58d39d59733036b162a8eacd613a912c456a72cf30ab9973bca9ca89b1588b12d458cee91498589944ff054fab59866925366e7712e35162864aeb813575108f19ebe149c1b566b23ac5af3d)
(br 167
(k 8 12 0x5d526d70c56384fddc4fb1ede2ee7731c494c733894ac4eed7058d5cee4389f63e0cb890e27d8f6f4982a56243d5d9e2b1758a8a767861f5e30f752642467b1dbca9d1e31c4f93d8ea9d6624c8723a3242da7eee146c94770ea723a4753ec762851863b34a3d5a4c28f0e28e525662a1874fa467aa76b98cc1ab223b8358eea1626aef3572f249a1c8ea528a9294573a2c77512299476f2a74789319f5731ccdac658d3e8ea9d666ac93051e649549d5c2f526870154c6934fb1cb1840d8d3e565638e85b1225198d92a76295966c1553e2a464d64c627d0ea710e0c69f6695116266ca458cf73231ca930a4daf97)
(br 185
(k 8 14 0xc553b2429d92868ae8b8d3547831a96494d26b8158426a91475af41519354756375175a0891ae995a6cbef2d90758e8b327d62474314d7a09258eac7220c9192c54f8b5aaec52ae55d4d54d141ec963aa3028e8b57152c7c963ab1c18a2945cd8a2aa495a6b2419ea958b263242acc954ac4cf51c76eb5125e6b95d15797d8e6a55cb30c2d71622ae9fba85df2a935be5f63a08931b24ccd45765ebd0d724d83158d49472eb1b89832c74902453ea319f0697dc44f93bba97197d0593150d9b8962476a2122ab122bd26a29e4aa92f89132b71474b8a3ab197d1e5356326a588e218f1b58f1f710cf938771d57953c756658caeb1e6cdc464a3aae975b1ac46c54d31f258ed458a184c7aea325b23254e53526911455698f4c91dbaac5af3d)
(k 8 12 0x51ca428eaf71237511574f8c4ad4a347ac4afa5e57c5b757579485656dd5d5e2a147252eb591b28d892b25476105662b71a4864a8ec357cd85662b5710d1b0b154811e4b54ac4c22b29f24a629516caa592a3c1875141abca5153033d2b224ab19eeac18392d1652134518a34fe162b9bb19ac4ea722a6da16ca3b088d326b20d64315258a8ebe37729161acc544f9ab58cf6c6a725e5156214793092dc6ae28f27aba88495524ed141634518547830f3590b192945b6ac2cd948497575f06151e0c619ab58d8e7a93)))))
(br 138
(br 134
(k 7 12 0xa0a5e61a6497af4132a3ab897d06b609951d5e6e19b4119b4504cd655e5657b570935199b37bfa7c1dd3224e3ba6456566ab25ebd489454d4abd04516b2abaea97d6c4a44cd66837f157ba8996694197cdd3f631b22f582d70ba9828ba4959a289f4be82c9)
(br 154
(k 8 12 0xbd2b66b1756c88ba288b13b3598aa7b7893182c5aba7cba8d9b78b10f2b31626cb16ae5bc68858d5cf2b3568b0d3ca7dd418b97346b63169f6f2eac28775983c8d4478f29962d5d2371116175a7b65454f85ea2c56d416c882ab37fa2a7cd626f851238f0acdfe8a24eae9f47891122bd1324896260a7d8a56c93564a70a33f94e18114ed112a470a27c5392f3ba45273759d8cb1983416ae105a2d8ef2105c3aef7918e24eaeb3adce456856923634f83a8660d40ff6349a366e9f292bd6088f126479dc94accb1a521394ea8c9147a7d62d7)
(k 8 14 0x1515050503bcbeaec59ac288a72b6b1ddcbcd5f1e1dc914fa3c31cb7d3d571d81de6e6395731ce22b18e46e9e6349accb89ae105a7b5d3e18c5998a6b9e45c6aea8a0b37159489056084ca3d2958d14a8925116a8a64ac85b7148812a2d48dc41228f2fe79d5d65633d5e849d1464cbc9e83bac73dc59ac2c70a32541127c5cf71e4fa3c4bd6f0c693b8849cdec6b368d7458aee938b115e559638f162488b153f3a9f478589fcac95626f7156562910913ba8c5656220aa728a5c522b1c781ad059bd8ca29238709158a0b9d4fa3c588a32c55948b14488d4a7d8201b68b8f3b9fc2c765c7a4562d75e824abd46e9eabb5d8e35c3fa9ccf8589fca7b1cdc6797aa0a535716227d322f422e6eb1488914e4d712e14639636b8ba905a2d8e6e12958d8c185622baba4c58e4e53c2f5824a562d7abd656749)))
(br 156
(br 108
(k 7 13 0x911629526f0511db2b44325059e8c09a458a46cb170d1ae858c162e57c4fd8c688d1bbd6e6a5c427c2c5164fa9f0e52eee34468ddeb7350d248868a4581a59812ca9115a58dfcc3cdd171735de42c6ba4f4b18bcc422af208d2c6f3355490532eab6395f0b78752e2ed7)
(k 8 14 0xad8b2a471668d74c581af17654752a045a46bf8b56e4a31659b360b49132bca62122c91a2bdae891105cb922d7a489911731c672629f54c1428b8d688915162ec94e898ad4a2ae24c6ca5c56568d74ae8c5892dc56545a4462f56b5516be59697170596c6b5ea4b5e5e6e5dccfdac92a0a793443f9465ac7948acc57d37cf91d518b31667f1ad228fc593765c61f1665ec725415af4958cf4aba7a2d5620b13bd5c2636593e2c2cab393aaf5b4dca2945c19659eb46ba117370775e9522f493b16a9c7a3c5ad579b848e1c4ac9d57adace9230f792f255d675b9a8b1183459313569d82d5c58847d96978b0b39ecde2ecf))
(br 132
(k 8 12 0x18697acd7a910cd86aba436b22e2496b2915e8c182a7c8696b15e8f8bb2452460c153e086f1722928a2d24a2c36c2915e93128aa0c359365137978b5cbd61c698e2a49909f28c146190a4151d4c8d75488eae32f48af69208f5ad6148af42af37474b5d053e2b29f4757a9986d442f586a094b2836f5690d45c68a1b6522f4164a3acf068d244bd230d8e893a9c6baac27d2ad106b2bd3f178294b13a4ad3498d14a594582c5d92d9)
(br 141
(k 8 12 0x2a26ca9c274d941b1c5358a2c498a52c1c689127ad75a8c556c2b6cb3d1926bca68a0b55166251592324cf48a9c949456485aa9ec7276895b4142b4d7a7ca4948a962af58f5d019b9794acd8e166b15342c67b410b1a8dc52224eb356845a9c58a7a33f1e11ea962c9d92514165628a29ad578fb1877a5aa52f1519e8b32a4495022c487a89ff2e2ccc753d3daf49187ae826377add767a52d316c85debb5b2b60a7bab64a5d14d6296adddc52cafedcee45a9e637f568d91b263cf431c63d94297af3be3eef5b0d9d6f1e4388b53dfec651497dcc5a82af1f630ef4b54dfdaf35)
(br 139
(k 6 11 0x13d64c364d667e2c59979a58b5ac5175b08bad858a528b35836529d59ac4f4d90cc863654916218a33488cd6ccf75628b2945d6d3f7f19e122abd7462a0ad91316c98a9d858ca4cf45d16b6c9)
(k 8 13 0x2638728a4c67a4f45898b5b0c1a2a9d3f7f14e6789162b249b8b5d467b6315b5370e4c467ad498d97564c46c93db2845a9e8a6b14152db22654e4c6b69fbf8a2922a716b3188f45b3d923645e5b35b08b27d1e59a9ec6d10a762c9ed6ec6c7058a45524f4bd4288ee148eaa52a474a2b24d7b165e848e2d538f09d2c7169f478cf2525d67b631625459f1d5980c158d6d1e1834594aa42b27917a30d668f48866aa28f2ff294fd8c252479dca8a7d52c92a25451f1d62d2482982ad9056c82a4c162d5c33696d99493720ad918a4f9574166f29b18297456cd9467d463a5155b28a54b3c4e90560ca4a68c9d160a2a42f90594dfd5ba5b65930d)))))))
(br 141
(br 154
(k 8 13 0x6195dc1cfc6198315220d8e59d8d5630c2660a58acf3747105594b12ca19d6349b198735c24f26b19836be3c24f0629c93b1b1e9622cc718ec1a4c2574645b0e8f7f0d6988a765c1067759ddc2cd4e14eb3cb8c32bab3bba46e22cca58b355a44447864398e83b183ba4c1638330f0e1867731eef79156638a767ace7230c4467e63a4c63b141bd2614482ecebe0eac127a911442446b53a4ca955ace8f5b2d2438d10d198a4c9eacd4e4c4b32f58e24c8a868ac5b2639ac29d273118eb313dad8d924e977f56848b14598cba4d22b106b23cb35384188346b64bbacd8eabb194b059a4d6252d9ea731e1e2a4a7454b7835cfd0620d8ed913f59ac49e8b18aaf5af73)
(br 159
(k 8 12 0xa0d3eef31262cb9312b7177101994e676285f23f17470ab5e94d25f47548a922a62af7160a915789a3a352fad81ac8fa3de488b1422379cd9060b54799e8e3158f8b49e0cb8841ca59a35ca7ddc6ba8e8d9e8ad51cd75893b12f5e98c122735386fa388acbc35ac5aeabd1acc4785ae2d26938c5a3e8e51dae27224eee7735d66c313da684696315166cfa0897af48a99f4122a6cac45eaee52e8217749a9cbd97854a4c4951553acd6291b88cf156a72f48364825eab35a0ca2863e5eab9e8b18aacdaf73)
(br 164
(k 8 11 0x1472f44557a8328e63a4c49ee62acb1b18a3ac4a75e8504c76354a3c23d222154e5048321ea3a4d5263b145394710d0619164a833d0c74e88d6c82ac6322cbe6b64a0d522a441dcc4151a58d8c4495628e8f58b0d7ad70ab1579f023b0e8f8b2a20915585f87a9f774f16218741c9d86244c749c66d1d575bb1818d2dc3d1c30e8e9de2c30d061fc48a9cd755d3cc28d3a44c751d575bd193b4bc4ed57630b14999f0f31c27aabb1c9c156a79db5ee6b3)
(br 174
(k 8 13 0x1ad5a9320ab3066ab52621ea9033a7e6c9359ac49791e60d4f398ab4985dd566b1572f59a9cad89891ec9b98630c629b5b59aaec727035a4d163069358cc6414132a7adaac43c13d991551732b159d1c608a5ddcb8d94d252d3d46a5e12f31a9cab12f6b8a762d8ce606355c54c541858c3c87a9c2c52f3ba449788b28f9358a1d2624c47a54939aead2ac0eef62be8f3b83389128a3d16b161947094b5e8e2c673052ca5945aca6b635c489ae33a78559ae8f3d14729e9e1456f24eb653429e1f3db9cbd66bd1ae4542c66b46a621972fd1dae9d4188d4bcd7ab66b4c5261229306909e999e882a5e2667a8394a740d1469ad22a7598a73148a98a83018d8b2f48a4d7ac7)
(k 7 10 0x25f1512659b3c24b9b5986c8dead49ac447898dcce64c4a089197aad262c4588b6ad9d433e829143d66a722a8295f25e83358939893d14f9ed04a7cbd66c711663863b1863ac66b23d2617c47066c14ab49d6c0be97aaec62ac33d9d3d6747)))))
(br 157
(br 89
(br 159
(k 7 12 0x11533c51d1c51e0c678cf569ae23451ac68f930a7639af4f1569388aa645168e19a371b6aeb16bc39873c1b27870de0a3a454e6bb1858ab419a692c54e9139aac8e23429e8eb11cc16345a3e4ebf5b0a7b198351915057ded829f66a5e15bb1c9d1706e1463353d1ca2aa21277b8ab5d6373)
(br 139
(k 6 9 0xc5122cf047c3d2d1bac466a5a6b8cf0c1274eeb18790c43c9b896e2d3723d1d6243d5b21f3767a2c2b4adc3d6221f73212c1d6d9e73)
(k 8 12 0x2eb0f19a92ce44f5292f443d16b11d96318e669637b1371b98e7117a6349c54b8925127378a9472ad879c893d1c9cd7c87a8c4e68f7b22ac394787d3c4e70e0ae792d35f43e4e2be6161f2739d6f4624ead0a75882f94f2767c3c4be1e19f0f51e4ea310f33ecaa8927a398d2cb3714758c962b7bb9818f6bd22ab43d4f2704948f53e1c9ca1f4723847a1f8793d6c213759e93da2983162c285ee83a749dd62b37b1d242af3794858b368e2e34f0bda4ec6ada9f3708ea7971047dfd8e6f578a8ab0b1ab983c3811d4f8755ce630f47b1d6e722c48a9759e94d22b7b18f0e639ae0d21ea9e8f732b261d639e8b1162a733eea2349f25462aeb65010da3634f94712935d5d6247c1cde1f35)))
(br 81
(k 8 11 0x93a440aa9158a3c58893a7c93e1d22c51512fa6e938d7cdca3e0c93b5f73478c918c9ba4e7702748a7d8a1630f6baa413a8d2f4be27d8a2adaec713e262c7306d7558cf16252c4faadaf470d7d68cf126d7a094b24aa958e4c31cab9ddaf378c70c6d755e0f161af4107729d926bac453a4e2c68ebd08d6c97ac71418a85470f8313129b4b6bdbc52daf472c8c3e0c193156bdbc4c5af47c8a7ee73f0bd5485482fb5d8eab122bd4684dcab4e98a9918aa91315695721c2b6961ad56d72228acdcb2245612731146b653e58c38a5a7709147a2d3f08fbf88f28e98cfd2229cab9de1e2c6969dd3f6baa45783aa3dae35cc1cdf5e60ca386bd1f23739fa7d6335)
(br 73
(br 185
(k 8 15 0x1514246295a1625ec962a27aa714f8735c62cde1f4911e2c4c5031a7479c389b27d83ad17a26c694fa3ed214b6cd8cc1c093731c4f562334c114bbcb64869fba8398acda6f78718e4f8c0d668ac11a22c57a4dd3f630b1879a26397b26f634fdd62a0b1db9dcc7137879ae51559b18c7222d9a5a7e5b35141569311a7a5a634d05487923d63871b2c1b4852db29eac6eb35878678398ac719ed65470d96ba8f4b96c5c3662e1b31718e56e2e911914bef6a5a7ee2b1892dec88e4d8318a1626727d1ecd1699aa9b4ba382c72633152978bd2a562ab0d93169a5d5479ad2daf3f)
(br 177
(k 7 10 0x61c51e6a6bc28e8f15aae7f7913e27f573ba1ec518e6b86ca2ad79c855d94302d731f0e61e969f13ec38879deae2969f6bac66b7f11e35e9f0915e884aa53ec51af5eb5e925ecba858b351e10d8a9f116296d74fcb41829f2c6920c54fefeae2b69fbac566b37)
(k 8 13 0x45452d7ba397b9b94f4df0f35068d1d63170ab15a9e2af173f0ee878e655d4bbf8ade1d4b35f7b2f6a5b03179b82b6bd371394de2e9fd2f166b27e4def645d7b2aca7b174b9c852d62d94f97b0439ba7c56d631787a3c9f97b27b4b5fd3e27f4ba395731c10d3f370674f92d5ed3c5866eadc5e1ec526e4fe9e4fd0f1150fcdef631d1728e23db3394fe962a454a346c8c18aa7e9f45b5c4c62a56d5704a5637f98ab49baaf474b4058b066277ab98e2ea3b1dc96af69e27ad9d5c60aeb7b9bc3e6a262ad28e31cb46297a2e35728b5b2eb7b58c3e2e504b128258d6c45d56a5ae298ab452d6219d1e0b133a3eb747058a1d56a7b5e7f93)))
(k 8 13 0x30ea8c5458cfc8b9154b6e22b71730e9fdc4d64b42b37f9ac548acfe62ad162628adac51e3441dda2b126abd53c3c1ac5893f18d4e8f4c5a25052d33cd98bb242aeb62ac86163355384693758cd414eabadcfcd626f7914e087d7d6c2590ea758b4427ea4d6d6253af51e31cbd6284f956d70366726b6bdbc4575e6b90f62a9c27c879566b6b89f31c30e55a7cd6d7b7854a34b2aaca59569f53cd4364c56389f89f8bd8e8aaac9aa7e9f6b8d714b9faca19d3e8fa393f27c9aa7ec50a38d69f9ac3c4fd2a4d4a3cfcd61229513ecd4792f335aeab53dcc456f25949f22b472ca8a9153167aa7a48bd08a9a57b651b2b288652c6c90e8e5653d52d4e9f9acdcc763))))
(br 97
(br 139
(k 8 13 0x171bacfc48c245b68e9e835d633d5a89360cb6d1db32d0a4a3c24d83c299f796c88f2dab55968e1224f9dcd704aa0d9e5c45aaf4afa576628e22e1eb1c1a3e7b392924467a2c2b59f8c536460ec2b596ca41b3bcddc4fe2e7a19bbcddcb2a1f8b16221f779ea53b327a2b50fbce4d9e4e4cf61d8b17196e4e8e25b292e29cb0221f3588da4116b18785ac3e2235c446ee8f9cd943653e2b4b8ac5164a5ae0eeb526c9f62887efd7147d8707371ae5d51e558cf57896ac49382b4992dc1b6443d8a4751ecfb290f1dc5f19a2f90f9be2c8791d3070fc5a3c4261eae90fabb1458b06d79e8183bf47cd4cc9833726b3f27a3cc9c6c8589828fabcb68f732e2574b8cdc364c548aeaa3cd67e0c53b8455251ec905ab145358a7947d1e4f5b)
(k 8 13 0x14d444914a46b8931466be150a4ab64ada8e2a2d71ae6b0d9245ae751327751b14629739f89ec3eae11e8e16d3bcfe6e25a4fd0f24d832931426e759f840c44c196b653f3513719f27479ae15148ac421532545229f6286b93f2d084b153f370b15a93748a130f0d647822d33794c56223d9e28c2a2854c9229f62c9eba14748858ca5830f9a8891462656acf07748856e72919a89306ec4a3d6ab1060ea29f4889f2c451e4e9151b167ebd0775a8b5609114b435d162d3354153e993053a51d2708528d7b0906b4887f1dd46c90514286b4895b25acd25a955a89f1af3f1839bca42ba7e4fd1d46996293728c519dc2153e2e3376ac4e53f9be0c4ff0b47519440ea9d222954f98351e7f2d27e4fe8e0eed7a7d3f9b8775aa4db30d))
(br 81
(br 159
(k 8 12 0x2c48b6b8be931476baac0b10dd568f0c65597e8f6305f33d5635c6baad279302f9ae7a2be49b5eee18e5f2bed7a3e0c9aa7a35e520c553e9ec61926ba9f265dc337875dd4e8f126439875398ec50a95c5518e9814e66ad7c1d3c474ee23d9e32454ac54e1a7b88a7b5979bbcf44f8c64994f29b18b11625dc62a4d229f0b14890d4da9c4db5f07370c909f96c454126e3265f4d10e4bee25dd71b1cd4c39836bdbdb22eeb8cd488d34126cd4f97a0d653dad531d9e813f77a6e34a6dc41536b62983bac76a20c68717a438ab6397c1565f5498e346a6cd4132a935b153ed70a69336d0632de1d52262a8ada5f5ea9e8f73)
(k 8 12 0x18e1ad953c26a62e0e9e1356c9d4cdb98317074f11166dcd8e0bd3b97c13ed99aa1a750994f962cdd1cb45e949a89b3092625885e97c5ea4ceea390d51d4e26a86ca5ae23d47122246ee774f853922bd63c3cd18a3e8efe33ee629d8e19f8b0c773a48a70c75591d2c3a3bf96b13e23d56d9b9d1e1b273065ea6a0d94244f8364e1a1512acb45ad9a7f0ea66a1e931659696b222d986d1c6286b9fc82a525ea4e9233458b5c48c3e6a264af24c48b141fd56d986d8c4d5624d5ae08f9aac4d72a8ac9525dd267748e0d3f37))
(br 73
(br 185
(k 8 12 0x345b32f08f316ae4766f170d9a8875668d6d1c3cb665e08fab96a21db27523a4d8c65f157a3827d1eb16cb362f2d1b256d47bd9710d79ea8eab33d36106b7cd4b10b1bb8a6ddd17dfcf45a97a4b496ad437f2fb4cd563472f89d30451d3e5e8cf55a445e89ec759eb509d4f91735ca3a1d56d93a856cf4288c660952c518a5495ad927a235112d31d6caac2ea8f2ead79a95b22ea927d8ab1668a6cdcbac76a33f2ee8b8aeaf50d29286a7cdf94d2b3654f74e1834dbbc5e6e2eaaeb146c8bd6298c869e65e212a8af50d988d90911e5b23654760a9c8b86397a9aa918abd22e22e6b4c45d62ec53c94727c4f6eeab957bac5d1eb12ea4eb3e6b0f)
(br 201
(k 7 10 0x474569564766e2aeb119a6b8a3ad4632faac6bcde5b1711762895152489e57a253631372789ea9f57253373bcd447828a237b9bc5d630f11e23aa962843c757a35c888adcd6826754f8ea1c6b91186b34bd8cf5a98e2b5b29555818b8ba3a3b110c54889ec756a24498ab4d76cdd5633f)
(br 177
(k 7 10 0x1af351b30d0d16cc246ba8e4d69f2d0ea252d966905476120d7546cb499ccdcb098f9a80cea73c962d75e80cd159deef290c59a98f4f17523c48b166a3057586cdd3f0f0c62446cab4bd25235c876caacea12227db337458488c56c8ac314c7a798c2d65231cd76caac23cd76c848a7d8a5aac59b3f)
(k 8 13 0x9cb5c4f9aecd23a9c8c65f16a2fa0d5b0c5434ee3169e2f44753ed9849471a2d99ccbc3362e51cbe315ae27c2d6a22faf50623c0feead75591d09edc66a8edd48e8b7b666b39a78b54d52f26a4468f39adcfc55d8f31e6a09f4798a6bcd69e534434f32f0ee4f8b1664d329adc3ca6a3a43672144cf2f50d8786b99a244d9a8d242c49102b2bb5e6b23cc587cd45455220487ca48289b40a9d825ec353e2d4bd0b127277489ae8b27258b3458856a7cb13490d314bc86b434c5d79dd226bc3e2e2728ead4604d6adaa291035a9c218c5159dd3e13e536bb667f37))))
(br 65
(k 8 12 0x4fcc59ac2ad52d726a2ad7fc591e6b85359a5694557a7c2d67e5fe4eab94a742b435cd61a3354159aa94f82f8ff8b15bbfa7c8282a60a4a6b66bbfb1cb791d25585a3a9e51d27adcfd56d90ee5497a1276cabc9f86b336a240aa53ec502f6924d55da7cb58a0b567ce42a462af4bf2d56e2e0d9314d29f8795f27bab69c1b24716ad75590c4e8ab6c84faa58a6b05aa3e72cf14745d1f5b19e1524fb16ee3158e6bd3e7f8315e49d522bc66aa53e49d8b4c4d755848c3493a2e9faa409e35cd65459a5109b278d68154a7c318852a53ebd6288babc8ba7ea90ee4c55a5fcd71a21451acd415529f1479688706b2fb1c218d6d79f8a3c3445e8e5f10e4fd171ba3e4eab6c868847b44c72711e05b5aa3d0e26cef3f156314ee122b547c5d9f73)
(k 8 13 0x5d57f1779fcdc595562bca90a6c9da2434fd3f8b13e8f1735753e5d57f0919acdcd64d53f26a9fde448cde8ea71372929fe2cd61a5494fd1e2b4a2b242226913724abef215f378693f2ca7f43f169f4e93726f7924e1a66f0d53ca423c959f82554ea926eaf8698b147c5cfc86848a926b4358e62e7f2707535cdd565d4af0ee2554ebf857cd66e0779398f5d5244acff166b15654a3c54448b35565bd5e15485415530d4fb649f937539294dc2fcfd524fc84834a6552a75e888cb4a8cdc48848cdcea5dd4766cfc608d934897a9c35cdd7748c3d3ec5))))))))))
(br 134
(br 165
(br 108
(br 85
(k 8 12 0x4748ba3b391672cf7f2e34340ca42466a94d44a88a398c17e233f9a813ec3ac8aca7eef7f13eaa9552fd1e4e1824d51d48d2449e3b511179a88396c44cb73094cfea218b91a9c4fc66a7eb28bd6e4e247512ce639398bd0c5353264aa4b1894d8cfe5feb65fe8f27209494e493c15110d64296554ca4cb6118e6b89f4bd031862a29fa1c9e0a4bc3089f88cb44f853a66ab274a88ea5e9309341d0c978c18ec0d0e9b0a8a463a58c8bd0e7222e6b06ba1c8c2a43d8e865488873aa4c56e2e11c6b6389f4744ea350e839f9232a22ce874be8f1d818bfd6c4fcbf470cd539353586b13f5b2b73f18e4fd1d07632a2476ca2cf1d1295463a59ec7bf3f84884cb353e6353835a7c29b7f4fa0eb74304d6529fbf843a7d4e19b7fadc8e4ed1)
(br 97
(k 7 12 0x836126c35d360219d4833ba659a4444789b6b8308c506994aad445e722649145838a650513924f63489acee1834912241a54bfa6e5326e2665a4749ad362e04cd66ff5b939dee60c535c5cb186b12913359bfa7eb62568f27b0abc35d1615d0224e5735c6b83589d4fcd5519ba4e53b98a3c9c3165e544655fe46d7b083fb5d3615fb0c8d7f5cd6749c25a7fb984fdcc94aa385c1cdceea3)
(br 100
(k 8 11 0x175444ba8691e66240ca3b3ea494e145092a14d0e1dd463c92f0424cc8c4fc9d23610a64d848d433f85514caa93e6393d849b89fa2cc624f61a191d81a6d4ec128a9ca52122c53b893d245314793a7c22e9162a4e77b986315526c9c1c53e48c4fc9d22c502454e77049459950e27d468db081e51aa70f241946774dabcc08ca24448d24a6cc465b9894e04a112b314d86506ba7c368aa77194d6c50ae51c6e35896d952fb7a56c2a9)
(k 8 12 0x692069b1358787993879a192626646d114240922204534b29112f49d23613b848a5536c513627449cc61a48d41955a21ac6926448a5262d23a88910914ccc4d2b1751b9866a043349a99b09dc31a0a9b62aa440a0a3152712249d0f853b885132910c6876884090a871499a90a790634ca55360a26b1a22fe8d29a1c49e0a9b50b049a863bfa6e445051273a8a898d2a99066c9efe53b08add44c1075264d6912a22ff232475b93d84318999695b93dccee147a9843a191c49d06774d8114c64d4eb3904dd45433a83be0d5348e6b3f09190f43829239a84d529bfc8eb6a3c9da2af))))
(br 98
(br 77
(k 7 9 0x25e8e91d94aa420d3212ab54883fa8e12c328682a222849112254a66124fc43a8e630fe3396f29cc743212284d22872941552931328293f97c0d829f0ce57828d35454e911262799692d2624fca44a8914fd6e1228e512536f2a6819ec82a7d52c9)
(br 176
(k 8 13 0x1a53ecd0d291035a7d7a12b5b52848f0e93d8d0f50c248489324f2394b04969731432914f5b84b242954616a99889821528e9329f84843a8c87947b3a7d9213311152c9064b0ecaadc252a212911094c8d764a8c32522af1266487b1fc814faa4d6252672129143c88834b04a9948b497f93ca6129f1529692984b254241061c265e3265a18727b38425af2f49ee64b484cc6a249c5ed27a4a832f1864bed249cc790952c8d3331ad8b510a49cd751c24c123a5296354491c9d3ea921207f38a8d52c92ae1931d878a793dfc24661d8e4e3061e21e9348cc384d6c21e93c9ac767949dc5059222f274b6225048ed446497a2f448a96e60d6529469161d961210b09132c910a57b045e8a8c9c35c263a093a7c9e49d075d64aa65265)
(k 7 11 0x50cc9091d055154983292a2264c92f4d61832929426682c9ae81af5151a6451a4587092a64b59228243d7fa8aa49b86949b065225a94d9ca8cdc21f2f94d6e12772922a349488a528612143496086bcbd2728f2d64848a82c90a8a94c1a48b4d1c93d453264c44a082a5af2fb2aa309328c9060d265f0944454a1216493a66235122e052c25270f9783253e7b192c393d6cef73)))
(br 148
(k 8 14 0xc913ec11412f2a1b04d61070f48e0aa915243d6760831e0aa9529927712fad946142c9a18a3205869b2ce9b893d9c3d92755d6c54535ade0d062af5b91840b343fa1c2ce7f31d566ba1b4443a6e0c19b9ac873b825ea3b346bd08d327b08c5d556724f11595a21025924f61079b0a6c2d67f93b442c88ec9ec22ce55482c764f614d9391058e9091778ed471e2bd1db2c9da263a18771aed384177e9f20b6593d8487b46462a5610ca424a9b0882aa536c951a9c535410aa8494b515485ab045286b6bace9baa4ee21e88e4c849115089bd455f60ea41564f9a4996094341553854d826d4b0907529612a1033aac9f42a0a26c775ab0428d654296a334d2a5eb29e41ddaea352aa6c20d767152b51373fc2431cd64d4b50875aa2363a3ce5a293)
(k 6 9 0x4e4c9111978a39392f49ca761018ea62633781a7d8224e630754888154a8c9895e8e91dbdc0d929b16d978a6d464e24ebfe7493c4463a9859e7f1d498b6cbc0d739b3c7606d1))))
(br 161
(br 104
(br 102
(k 7 11 0x50533150634c95241448cd69957b644ff2a4549ace6fe0b39b9fc6ca72a9b487f5ac2bd079b167372b62ca6bbfc8e4f2924e6ae72415351759c89397491b2882c9ea31d6c98d655691694ca73358a8a91d5550d240c945a4b49fd331511d54cfc8a8592d43fa64eb391323a8a115e58cfe996c84e4eb555953a0434c9fd4f2794aac9c883106b32824fd5cc708354a4c43839a1d9d2a92731a9e52a5)
(k 8 13 0x49ce49cb646ad261ac93ab941bdc54272cf9286ca0c20f7e237376957e52272636bf298ecfc505923645ab3e3a15145672cf92c0c20e52a691533ee7272b687863938992bdb22ab3f4e41a61f2309c95c8dad8d3276784296a13955a345796355a7d3b290551d55e13a4fca43a87548c744e89d3a850923392aa3556d90552644ca755e1353ad4d4114f1d5ab3d0f5924e87887da41fed25a61ebd1475597ac918964c24654656c7694c848da593418a8995643ca9c3569998b048e88aead594cabc1d69a9a85d6b284d963aab6c81d55641da458ed33f17126eb2d8ed3091695ee8e5a6aa20cb4eac6cd96c71594cbc93a1e2a29905ec3e636960a5202aea31d3264e5461ea967818d375143c123d59ad474fabc28eaf0aab48a91424cabf1b2905ff57635ae3a2bd3f5193aadb305))
(br 77
(br 176
(k 7 10 0xa314e0ea998a90f0a994c758b0912f4c897ca52640c82c3c40a0aab5392f2530562b04938ab9484a946a967894cb42bea756d2b090834a946a962b24878bece50f9a935969599494d4a4255562f6abaa947b985a9e61f59145a88ab578a3954b6c3d7360c164e324438872ddcc4894740d3e29c8764aac27e8e638318fe9f53c3e5ed9)
(br 185
(k 6 9 0x26420aa926662c50953390e2632da38b2a2ea96782acfe9f2562ac91278e887942a5326ca12ac98ac248e91d3259ea38469929524f053382652aab63817e063f97b49aad0ed9)
(k 8 13 0x12714649e0a2f15631d46979291460a5f1293660b3724e28d05178ab129a3a4f2f18ea315754c14be18f0928c549826cc146498287b3e4459d8e49c4a5276c99e0a31d460206f69355b050e7121231c4f948949276caad2f1262d507674388731d4636494d446c97b2b32794ce60aa120a4153e4b5152928ace497a0a25ab4cbd054fca5820a1acc549ca5a4be2b4125a4bf1a306ca17c9398d3a2a493a5a28e4a9d6794521c1e522a7628558c68728c60a562b491054bed229cb614e4330cfe29d4729648a749d2d1924123b492844387f5189f97ca40eb394c845ca748e44712859315848954145261f2f0b58784fa54a88c1c89430555c9c4a92f41582416a22552f41692415433707355b1c4fabe12f4ca5493a5f0587839a55560914fcbc4689f4c863244c164a54a32a305a4a9c53abe05ac76f69355a1db397)))
(br 50
(k 8 13 0x2931522a24493d1ccf13e9392a5054715a4b2455c41763278e85709164aa448831b2582af0995d5224bd82a8aae92d92824b464d07223069224f1da89b24bca0b262b090c98a92f4165223b75335056c84a6a309324a8b649c98a3262a6cb04b219aa936454d044a55232682613043268240866cb5274bd836d27284882d46527d2466088aca592545296c8d917a64a3ac54a61241c88a34149c8b4a7e52c111594b24518c98a8528ba43cbccd1514c85764a8d8b0908d5599a4e55182981253712535151b64e38512d9799a234456722d29f94a9c94b158214ab2a9d150a52f55214628b6597a952227c94a8c168c32f4cb161249c9ca13291274a546cf0a0a52a354894a8c94cbe12c56489921e8104ca8eea2348bb0ecf392929cc1493a8e9cca49192349e929c90594b25b361)
(k 8 12 0x850a338906a5272c108ed950b091865e894d06724a494a4d831502bcf32d14a4aaa592cf28e8e84cd9c37a4729608b2a532d12751aa59228c51a845ea2e93a549384fa1493a54ae2469f6398930c91a4e950be5c2a53224c761fc934a94209c3f8044c89f5e93c939a4d767091c757a6497e12c516a489395090220412f63aac93a7d42759484f92aaf0b589f94c9d42ab8285ac5493d341fd570526a22b359ccfccaa8a9c887c9e9a1475453f278288bce66b970c3418830ea42aad234fca53221c1b5430508b57881559d40fea3548a9a455ec524e5494733d561865751a5592d9))))
(br 145
(br 104
(k 7 11 0x5449ab644fea28484eabca8ad59e23ab505feb72757a7c4fd1a56e4e14eadc9e6aab6ca1c5053226f1d04cabc93aaeb3356c89f43c2ae9f9bc9cab8aac9ea33594b3487864a1ea96784a53f2709f19b55a8a1f3524e32727a8d15b30526a26a91262bcc7432f7356e4e9aa7db32f)
(br 176
(br 108
(k 8 12 0x27e82840d253f94a7c578a2d354ec925282d445665256ca6cbd9282c9c122a74f95649c27f37971465597c51b5ee60af4f9575716a559860ce60a7f7763bf9712524a40b63adcd443d3f9490f156d725e919a82444260d25926518a56e4e49d53293579a89fc9c2fab621d27bfcd440932910a3638ab146c749f2e49efe9fb189913549ad44caa61e28c2049954a7c2655232f3f9aaadae2ac6252aa915257b140490fea14ae249fb2887a7eb727649045a841a541850648abc4884a58a7520427f97628fe996ba8d862feadaa293abca90992a42babce223484a652240b1497a0ac14f8a72bc5395f27132938aca454e57b14195461c4914aaa59277)
(k 8 13 0x1054c84cac72fa0b142bd52968acd16b61271954651477acaa59ec910e49c64aa4bad4546564bd8a825e9f28d22bd122a50a5a2b24ba99a31640c64a8ee765163a0d6e5e65051cbc1fd9221c43dcd7b97a28c4dac5989954e5e8217ad72cac99f90413ea32cac9ba945244648912a53341ac8bd31627fabb9d9421ac75b979dd8b0929208154cb509ac93f10f9a84fd5d0f13e55a075ac10aa5289f62881294caa966860c3e0b29))
(br 185
(k 8 12 0xcd62d24969278a9452b68ad254162b24192a367831d0f50af487922a514aa0b258b090cbd25314f9925654933cb1d6e4e29b9755571604175755354260d25319a84de0a9f21e4de0a8edd411ad79b963add36a2d918a33d1522b41649371522455e2445f0918eb34b193f8ed4557496c89fc74545477514acd1b25c4c10c251d058b2f8499482a822454125b3128b5b64828d22bd12548a941c682c916397d6cba8992f6b35184857b259e182a0b24ac893cbc25eb8b1522a35e8af49d93098a820d2ac31314153ea90d5d253197a0a49c27ea27116335a46b2af015ce33531448b073749d5e262a9648cbb14219fc498a89672f3720b2761a8db277)
(k 8 14 0x26ed9137a8a0b2927e9286bd466e2a337ba99a15ba0b165f091ae8297118ab6d059227e2836dbf8c1ca4c1c566ea315b62cbe124d49fe2c4166b5b062e0ee23069fa88a8c9e0b376c95915b879af5122a94b04628496e2c53062a0a78aa5ac5a092d94b249b98a54515035b153f835195149c216823899224a9f0a8cdd7b9f0992ca9351b0d22c52a25045ed458a67aa6b217a5c541648a362eca14121eaeb6c597c241c5329389aaa264b054e146c35a935ad8a320b291224d509b8d645d52230d3f519b82a2514c9fc26522c5091122c962864cbd82a70a6b02c948aa2a9a4b672e77))))
(br 151
(k 8 12 0x21ea93444387b87860ded569b282888a96883dded37370c18886097348c76120afb9aae2bc6b1fece7721ea717398cdd922a52d17b4d945306e7311354fed226c63dce5b11a3b1462826f47bda6e725ce6a52468853cfd3779054b24306f6ab4dd9c438549dc87bc81555660a1e8f738e8a4ac23da9cc313616bcb9dc9b539529f87b6421cb4aac5053213ad164ded362f428b718485edce62c96297350539159b9b666b15)
(k 8 12 0x1a2a736535029e0a9bbd88299ee62b3731925ed9e2b310c9b9cb46c8c1694adcd456eb2b3a824d567b9c56623078713655d9c5ce62c52ce28ee6cf16ab399a0a3dd6637351b663a54428a2215f48c25928a8cda9d9ea315f62b364a26c9ac540eec954b3c161acb266256464d9612264c988b165b3f18a366721929889fc1a6c596ea28e9928ec988b165a32464c44d5ab731091326239714682a6e4a192262d99add4263756c89b131a9b1592a30d99ab362b37)))))
(br 146
(br 138
(br 161
(br 100
(k 8 12 0x9eabc1250facab4272ad469595742da1f494dac426c33cd99559d59a98a0dcca314e579575931c0c43898cbd5661549949490a7aca5eab81822491a48b23cd653d2ba0869b0f327a4ac62e9f050a9d4618aa12084fa452f1824e6a3594485198433e879e52facb0428cc61e4ff31568aca12a12b3519eaf4beae6424b4afb313493e4c42e66357a468227254e13895067a10643a6c59c862f6067f9781169b1fcf210f4d9753f9d53b310aa0fe654ed1562d1)
(k 8 12 0x4e40ff594f88966d249f92f045eab593351b49608cf5a52f3344f9692ae5e7568ca427a7f9c87f224b9847c8d65220892b6b2949fcb1b15424e57353c3fa1ead2e6bea52292892e691ab6b2870adaca1294cbd8227a27c4fa1c919798c9e90924484a5269979fda2bd117a388ba7cb3a484fa24592a3490ad2251abd17a219c8a4a7ca082d1d487d64f252487d66e6ad159ae8792b2c55ed3e620aba486921ea4a73314d969525393fd944c4694d80b1b355649a4e5498b3cff4168846c5c9faf459917aa856dde47492922ad5e3fb4652b1))
(br 147
(k 7 11 0xbd13d5e8a9ac5a2c905256668ac4c9b9d04615a20e76716768b3c88d6ea6163112ced159858c445e8591e53ea733c88d1c4f97a18c7368b26e621251c9fd6f26b309f9b549598b32f4c2b46cf630518b15991f49a399e344639cc424da2349fa4acd4f73559112f4614cfa0b466f3b)
(br 98
(k 8 14 0xb12ccc71424267a58af422f59888244894fc44aca52b113ec9b886f09f8899213f113246773a4864a8c19e2217197dce12915e85251a9f0cebd1715ec2417a91b980b5234906748af62294ac454ca34f89f153b9a8d7ac9c486f15d5ed3c59884884a4e22915e8c137eb79595268f114f851af59373bdcec334a48bd6b844a8d3eb194850961153526c75912f4f9477148af6122929108d48ac41624329cee244a3358b18ba7c2454225e46a8c48a7ea2bd64c8c6bae20f2a4dc48bd65621719b97353e46a314f5ecbc13f71919170f248e7f7158917acd245384e9490c523713b88b93e31dc5365669f3164917117a98cd091649ae53a8ee33f051af6a66244488924592a3336e3371731233711212309224a29f0919faaac9b8813f093fa848918e915ecbe2303)
(k 8 13 0x1cc5595a9368ac4a38c3a6f535388727c9b85267e914f9a2b149ceca990fa7a5e2ea5d4ea8bac6b62ac21d5a21d56c903ccbc688f337baa36b13f89b868cc65ec910e3d81e4f655cc5a2b153c0c2e6b16884a6924a57a1bcab68ac4fe2f45eb0453b251a0abca692b131c849592b258e5f09a993d30c1f652b1a4af4a497a04fb3653492b294af5824a4ac922bd64a364625f5527cc303ba8c43b7ab62754ec9097d6498b26baa48326de7568ac4489595c5126882f4cd9b8aea7441af65e910ea1ad7aa1888449443465eab13e284aebd6491121e27d93972228f2e24c57a4c6ea2f4ae21e927913164a1ed1589fc5eab2a09452929114191a5f596492f07558993832c6ab25ebd88a360751))))
(br 132
(br 98
(br 129
(k 8 12 0x9ec75050979719b9452282a3ac3091e0cc625f713a84bd224bd1371888b2a62a8aa40a928d466e8909eaa6c6a182a7c28a625c428ee22a6ca1263a5126e9792fa4c451250855571a49e4a348a941463cd4441a7a7a20a9eb5d4225e28c83611474f18e9ba3a6bcf52223a8f25e2a60a9f44af44882a47728dc4bd051b897b519789b12f50eae830594e97a27c9b549fe0a123cbcbc3b94f3f2634314e4bca64d8214aea93bd4546c9)
(k 8 14 0x10e8953d3d0c932ec1a4547230de91cec3199e051989429f828a312f28c3c51a442890f98c14544c248c754a28a9ea7d1d028a7c91b886105551a463aa5083978428a54887c8f51b267ea91053490a23a87a955233c7519f1113d524f251a9522b30fe48844522439d505609055483ca4c7d2ca30a228910fa4a848e82883d3c83b49146a9b2a454ac712253942828a92a75123a9113f94963a9a867a131828a7d95475f14627ea3489454fd4950e5c064dce7f1d56464ae3755182eb57a9cdd31828a91525390ca7937a9d8c326c25769ea397d464612f19ea3b2ab6911371a45853d35a7d23630a928c51a7d221472f9f89114ea3a9b2676244a8a9487a84476a6638c213e874888743d439713f508978a720cc49f820b5ea6a1b29690c7ae8a120a8ea34f1458ea1e5cc8e8a59f90faee452243d532c73f50cf686bd))
(br 103
(k 7 10 0x54c8746c147235ea067f02725750acc50946bd3fd442451e50853c6c1231d9fc0cd6052c8ea29b95c2ba3aa751887c6c56e7215f989deae574326a3539bc8e0aa914956d3f9e85e9cca32c664cf67727)
(k 8 13 0x15288881aad43051a23464e345520c4d7da3659ca1ea515f49d1b1573597343d0da2c917a13f54ee71da89652e71d93851b2454d7c26f67b1c9e762f4b986baf66e25e7f55d460643c61322910449fd7a06abd54a8453563b48a6aa6c92cedbc745a6ca1fe5e8ed8ee6af8afa0ac90f2bd12f528635e8bd5d4476b3cb4fd9e1ed1a1a9c4d84996777595522a482a7a476cec70a566a0ad1a78a99f863a4c51d7c9b855df4abcdef624ca3afaa6762f55120a31c3460a7728eba18e51b367ea99184fa0c8ed7c64882ddd376ac961a4a50a71fef624eaf054bcc231c2d92f6398c107656ae5e7fb485463a41e6c579076928ab4d7ca899a97cdeced10cd4bd8228abd2bec744840ae3692bec718923b5f9ea5ed14d863aaecd1473713d639475f54cfe8729)))
(br 136
(k 8 16 0xcd0b3c6ac5292aa948c7afa6cb0858dd6e6b49671635f94cd40666a4a3dccdeb16089aa7cb9ad2a3d24b4ca59ac5058ca3a3a24c962cb45a8730eeb3628ab28c22ebf5b1490cd662ad4773a3c9c4166a10f4da942ae3a59e1f979786495d4da44649378d18d4891d66937699f8aca34478f27f1029a8915ee244d85e9e4fe9f9b8aea44334ab17346a952351052913514889bd4535b18a526ec387a7443eba9690f09fd7692cd468aee25373f897c3c48af49795f87d26a210fa8d266ab19e99e5a4a8d24c927b170c1ba8c1b4a5a4b67a2df4953c43cee43d4f67a8cbc22460e9f5b4f6c64f65a13f715a45e84f97a52a46e289105146a5b8922c9a8cdc1d5622c58266835f062ca442c4031e254a6748dcf1ab4b346691758b0692162978a5b39dc9ecdd174481470658a5e9164cfd8b03)
(br 130
(br 156
(k 8 13 0xb1c6d5d13b26cad50cd44d881a6e9229f431365ed44f22074f548469f4a902384d5459a4eacc4ed434da9ea9af94357cd652b1052a62939313faf54e51c4dc0d622e33d14a0c67f67c0d3a2ae8e89d529841f6b2a1081a747d67cc49189b0ee43e7b2328e9207d52d4606b154b2446d664d68661c3f997bdcdea6302599b445d2645d671b11d4790fa7917cb9172cc43430fe5e9819a88d054c751b571364751b0f81d456231c31e76918b0c8eb21dcad0eeb49a427ec28d66cd652c1)
(br 129
(k 7 11 0x4d9e61f4921e1351f69e56ca74dc3ea2a903fac55529454f2e52d0c25f55a4cc6a22c5310b13c94a6149ba18589e41dd9e58a96635154b24087a344911a55d0f47996a2b108b64a1e3250fa8b3d52d111d548799895b152b4a3c206d223c8154a7d8ac1)
(k 8 15 0x19ad14c415caa2c74966868aa462abf492c735aeca453e9235d3594992058d3e933107d5c66a1f435f9b14f8ba7dc4ab8a7e558508b2ba96ef5ba4ca4235622c4cf52b45521296bcd5835102970a4dd45525a4cd058a955351688cf16262ad2c1152346935198d0c0fecf02199552b11478b8cd1695899ea968d04568b3d44c168cc687270a9588b49433f95148e1ea964858a7aa911d679629e887ac59b490ab43e8e43d9e11a2487f43ccaa958d45a243c87a7b5d31c31535879350b18798e8d68b346391d23aab68887b35819ab0416333d9c5bb495111da8abb7b143b3da4fe2bb3d163b3d246eea2236bb4787829e49d8d068eaac1dd26a563aa6531b)))
(br 88
(br 129
(k 7 9 0xb514354ce42d662c5145a49670d6a99c857d5339a1cf497a924fd4964846a2549668512ac3293f3bb3cbbab233e9297cc423d1223446994d6d15480a2a927f2e571619c891d584887746ce72e6b2e6b49414887587a9d8351)
(k 8 14 0x54a6b393145167e035aa716d19ccf45ccd12e668aa66a324c12a69254c0a235d26be14577a9e2e7216a54b4433d52c99fd442a266b46925d55198951324055dcecf51ac9512a2cda4b464e4c4346a349167a4855aa68a303659b93d1465ae0545afca67e11254b442f512a7931055a359a6b68d4453e6245c26d978b9348bb0a2a536a7a3c54855aa536a7885822aebd9b4b50867f68d1c234892d4224aaa968cf4152af3062e2ce35aa4346af370a9518a95ad7e7f299cd0c286a998a72628c90d166d2454c8d15ab311abd2c2584aaa96096715687ddda339a383369221e91d0e72d19e82cce4246479fe72bd15648e9233c48af6a61233f2624f4e4d63253128aa4156329ad52d1a888d2bea1c5c8b97b671672869b68ad428ad146b344e56a57e8a43c6b957671573d5990f0afce56a879446b49aa6531b))
(br 96
(k 5 8 0x2be634399b4328e4be62c51261a28d6695f2ca30745afb352f9f8afaf4234a755b363729)
(k 8 14 0x45c3366eafcfca0820d120ce6143d4149a959b1b20614351d457a4090320628d7acf01478391d2428e93030819ad3e51af6a2c5488a880cb5191d24d73d063252309fd1a40a8c18541a2891cbc26c77288539dd22a3a8b14918850c691a8917a0853d253f07fa9d0c53c0d46cf54b24021c3ea32f21e5291b4e556cda186690e0d254b356614934a72326a291192a935e2c564a9a8824ca9b9d463767127668b887611e242ac9ac9192a9a895f48c325226b2becd9cd0e7a049aa54acd0d22aabe9ca5e27e874f56a0a0a3446aa526ab28e53857e7aa923526a566d0e52033f5fa1d9ecb3916757d444e68649eb2b502bcd689326a224743123c58ab46c2354f8ba19ae72224b3a87892c62bf3f81a4628a911a6864e48a4e41569146d44aa6b5488f103c5d0c5d5acf59ed1)))))))
(br 158
(br 132
(br 161
(br 139
(k 8 14 0x18aa50a5b2a3a6114a4fb442f8a96b8e2594a5ca54213f7f688acad3cb2b23186777237530c6b251d18ec99429593dcc516535f15a4e91d62c3f2e5709f8e88b43c2fd2e8a4752a2a487a7c4e6bac30c9bfa3aa5abfb340c648abb163aafa9630e1e9523a4e51e2af152f8b2a0a9d1422fb66feabd596512a5545a60a9d36557272d6246e6345b25158b1d0a93443a942893655729cb9ac2acb48a5a08b4a755659569afdfcc4acb0f988bfacf6b197b48acaca415595953b69bf9051a29daaaad4b13a4f97fb2c3e4e17b6903592764d0785b4aac68a8b5f28227c8968d56535b2ce9c9732acb9d9c559abb9b6ed715f82ce4afa9a2e6a52f6cb0f988a2ad2c6b5c1a345a5ce413e7568d56521527106da586d2542558aa9abd045e952910ea6691e294bdb3b463a93)
(br 129
(k 6 9 0x2aa2aac755d05052b2bd1ae9cc6c63855b1cb98a5af95f2e55d4b0c2488abb2f738aaf44558eab3f831866bd0c74b17f6fd2fcbaad4f1d)
(br 159
(k 7 10 0x2e72f56435ee6a6c6cb28cbaaaabac82ae96a7a6c9c2c72f4985e953912cb6155931071b1b445e838d8da2abb486ba8c68b6539a585eb5c4e71235d39b29a4c3afca422d4e31d7a1b34b13231552455455edcea222a2adb26b0ab26d0e63a4c5dc475589121c498ab39a553654a9da31d)
(k 8 13 0x5ad5b4123b0f04321e21e793388937a4d5257c4bd65475270f4aa9496963b9abe26250a9e1ebd21e53453c9c31b8956ca4d29789315f52c1adccc6a78e81fee6ad24e97a7439887c9ca58ad87c74c6a764849a147f056c76e7150879a4c60c643c74319a4fea75e9690aceae5e1cb53c740ff1d53cbf4b0f03fdac474955389d3f98e4f4b4fb442465e0a793a2aaba0893a629124f415292702bd2a9f25ea593c144bcb9d964e10521c9d4e8ab25a24c48d85693f5921f2f10fc4d964ed11615664e46d274888598b1497a0aacc557b5d1674bee65ce3a504639920d78ea8b775edce3753))))
(br 129
(k 8 12 0x15ad19887f50aac2962f5f20a53ac620a5e89b9fec72f8a95914e344e33f8e833c74b3d2c8e98eab8dd444f932528c4ce59e2946ba9c9cb3e361162451e59c5c2ce2e3f0a8af6e64fe96a78eaa45657a828414bdb0cdc083a9b5d7a55e0b318b88f29d654be362df2d4dc4de5a14b3797d8c96853a7cda04996d9431cea48d4cc312d8ba6e9f4ad546187f30ca727e9ba7d7ad7888991527108513f42af44fd466550b4917b594c8a5c6ca2cfd53510d731d12544c2c6c29d473f4cc442a423af4d652c3ab0cbd222a54aa463ac5)
(br 141
(br 147
(k 7 10 0x59cc78711764eb6ab050923850ce9caf4aac5eb6c30c66050629e9618555b1eba1436515341a4d8c9d93f17fadc5c9f91d2cb5b8ba0c5951d0fe489470a5488323e2eb3558a0a3a6b1528be5c2d985167494fd56a711d9f949b1b3cc773)
(k 8 13 0xb7a64a113fc1926c715a47556d128a2cb5b8784eb1d561a57a324d715652a0c5289dc3d9eb3059e0aa1c1aa64fd678e85ec5e1e93c4aa45497a4bd831672235b97d7549878346b6a0b1d4915bc1cfd561af5350454926a48712a67e1669314ea9a9c76e75114b6199236487e5c955285398c56d4f0ce3bd9e1e9363851593531458b85752a0c1234b2963a077a5ab7170ee639618ba961e935490f10f41a9434a3a61853a554a91122476e609e3c9dc8bb0d0624c1dcc397d249dc5e1e9959850da418e2b8fea16bac77d23a3251d23845d53c4a5f7d41e1ca993f54e3a35c54c746654cb1cbc52c750773053d4efe30daeb184c90aa7122a98ed2c6252625e914c6ba186b9cbe921274b1275b8bc3d7ac5))
(br 157
(k 8 11 0x934f99267c5c59a2f0f15d6390f96854d76535f2a6454a4c3e5f5113e43c4a49187a94948914c61ebdae84893ec714648af45e9634dd3e26ea364c56a601dd8e7352dce922cc296636529753017a6927d670fc9937a5e262ec505d53f6313eb368868dcc346caa0dd4b3ac6b9d86ba0bd87dccbf8a5a08a5a6f67161aeacd3f63a485edcc5ea8c58d220d7415696587acd9e2b2c72cb1716797d8c12938b44a9ae963a490f625658baceb727)
(k 8 13 0xa34a45b6921536da9c749482f6ce836882451162af4314c62bf6149aa6930f2be9488ed9cb29294f97523a367574db3d8da259541186146a7bf8b3d94c5b0c7693271639386b554c58e893c7494a853118b110996291d49d7a4a4a8c7553b15194d4a42457b1db491d08ee258aa895b93a7db33f1423253a24c9daf84a53a8310f6793911e6bc750fc4929afa4d5260d6735d550573129fad81425ee26b70f4989f2f5872917730e1f37085a08a9152cf15e5482548e0ec31d6295523a5eb3c678c509fab92355adb0e4f17)))))
(br 136
(br 141
(br 154
(k 8 12 0x93a59076318f471630f0a59d4835a82556b4b48a1f7f1554998e1a259ac61f7300d54ac2d8d2256cf2362878b1c3cf291a88c78ad242c6bb2914ba894ba495552ef214ecd2771513b1717ab38830d291b9a4d8e2cf2f166b9aa29d0c5528d158b361e35ca39ae631dca88f2b321e419ae95126c70bda5ca46295352efe35c6bdf448d2eb624cadc5cc7093a5c3ee7995aa6461ea61636330f4730f532625e5312ad2efe262aaa445a9555291755a0c52861a548bc391755b5eb621e932bca593ac52975109312683a5dd452d0f49ac49888e99c9127e83c188e98c4bcc6950ce49b1ec6ab14bba83fa443ba2e832de8bb5d2ac3b381dcd15a84e8e66907721d4e31d269162a94206a7b78738b88ba5526b12aa1b459cce8ba5435b1d228e8831ccc76baaee6d9)
(k 8 14 0x6bac50f0b13f8a512ab16cc0c1b34b5887f067b3b6556d10d96b896e0c989430324d56c714b43cb294a9d9c83cac42849955b1d0f668589665ccdb8d31e2a40c35d5635d631720643cd74e62e951568288f52b45b28d099366065998e364c9368b124431cc29918e18934a952245d6240cc74ce342cf0eb9c569233331132cd22e648489326491c83c38c9b9c548b9172a7994c9932d18631d4ad94a823ae65cc83c698e48c557ac521e9c97354d321ae8edce9259d7352c30b4948e344ab66060cea724c2937f9ddcc5991d2552f49c3c30767978938e8509b2671b29346aad8e2acc7063ce696879e4264e2b50c1ce4c9aaa1e18f770fe62d9e962cf1db9a457b51))
(br 129
(br 154
(k 8 12 0x15121f150af30ca54e99e43e2a910b598a2eb1162a887916387ac4b1a462b490f2a88b313ac58a90f25e9fdccb1ade28a2fcb10f8bd2c45d3a5a87106b48b162a650b7ac56a21f738aa6ef258c15d48a9cd74df6251062d3e1e2d4a5c3e62053b2b5d98c3e5f6f28ead8a5d770317cca644c9224e86f26e631227752835cc6a55a89fa9c4fcdd562b73f2b73713728f3f1479feaee64c6b7c7338666e65cf573f15356e6e0c354ef337b1862d4d5b9fc570a0a3b14d7b9cfca3947a5864e8f739fcc4a3ac63353e132a787cbede15d47d1ca3898d1e7f732ba4c67f5b147536e662d2e2ed9)
(br 98
(k 8 12 0x14a9119a8aac46367e2c4c3ae6918a84ea44b10b18ec56926909bcbd2227f1d1865e95121f6fc4ab32f8a85ed642556a16743f121beb38136ac65a8912a4fc08b8d9fc74b1a7e186eb2f6692f27f1d25e4e841ad4919fe962a4fc5be1e525855666f2fa88a514a952f40a32d6a6d743cc22c4a9882cd3ae644a97b5996a644e84e9452213a7f4c8992629526ca885c512cbcfc8a4bd2aa36191d04ee35124c57554463711a59890f97a554ad9)
(k 8 11 0x5be62a51b24e85be62d952b442ae2aa11739788bb5c45dae53a7e6eb12961ad4752e728e915149c5915b3dbc8ad665e8d0244d946e0e7251d4b055963476c8d946cfe3a2de0f26da3ac4a383cac66e7f96d7c6c8b18a867366960a7d8a44d99f91557c12bb151830d337187cde5a2546c95548a9c53983a78d5dad63b3b1cb18a70b33b94f83b3c3c0bd35d9d8e0d663811cf29f53e2cb785eb1cd643d4f6746e1c4b4dbe16ce286a643c30a91c19aca7306557167fb1cde5f51)))
(br 157
(k 8 11 0x60c61eba36561576eb3505d66a936c8276e65cdb335aecc451cc7ae8b13655db1ca4546921af7326d51aecbcc9864d1ad943eda17368dbc57953c3aeac59889b09f137b1d56a6c52b64dea75197848aa2a7c3c4f96f58ea6991465cc68e1d8e5444dd3e58d8e1f49093c3843ce787b78aeab7892c553ba859e8e27ea7815e6c6d99ac5463aa60989af734cd744fd4c87c5d362642254ad906c94e9f638a35ed4c56553c9991a5c5d8b2d)
(k 8 12 0x11d4b436586af9675b45dcda2f70e1b2c8d1d554a8c72bcb5b8b165b1707f31a6e293b1338c519b491b3354985c58f5f1634c96313b996c9555fcc0b4367aecd65205aa4c6cb158f672bf5d0a3266f22c65218f99063e6533755a8c317313f93ba89f31f32936ccd6623146185a93a9362cdc61893c18364bdbab0ece2ba9d16d349794add6e7358bc3c6684fca51d6c86ca0c6ca7c29706c9968324c74acb74a14a344b12ad6a468d91632d62e2c4758e28e8ea4f2767af853e1c6199cb98a9abf8718f77c597712aafe4ece93a894745c8b8a3cc4122c549c7732990b3d8d47aeca498a2e2a6c72f2a3c5d220ab5c703671b169f02a3993b8cc4a3c5d3e4dc6393e938eb666b3f))))
(br 138
(br 108
(br 161
(k 8 12 0x17d22f051620db7d48c26cda48ce2b168c748b86543ce668f733324eeeb0f0cc95f73a388be648b87a666a175d5a9eab051f2abed9d57bac3c9f89f9a848ab43fa65a3738ecc4262abbea461573f6396926291cfe2e2c44758e476722ee8ec5c8b81c284e55f171562ef8191cfc2bd3f91858a370385131818aaaad239fe652a23438b22b132b31ae9691322b6f223aab2b4e243c87a3a569c56243c4fab54381157b9999b4cc43030f13f73b1d866b59117324cf568d145d5e54c40f2a994142555f1711a969173455e2b4c911ab18d8cc5a881b3d5a2555e83b995d0c6d12ee6ba3b352eaae95dbfc5e4606ae4f63b3b442ced127ec7350c633d47c98a398d5e8dc5c59e3a26a59e3aa719ec645d478dc0d5741)
(k 8 14 0x12d41482b4406749ac5a31b20a0df732ad0558c0c5654223b1b0d8c76b30358a344748ea8e066484fe4641606a7064c5e46af4fb14639a2b194623ab1b44a4ab661c5e3631d171793162f592f2565425858b4991c9cb39614697519446ece628c740ccb81585325d57105dc08ad1e59a995089911b4cd9da20dacd08793e21b095a552ea11d8bdccc3ae6938dd9cb1a365cc2ad8c58caa21c082aa551ed758858e1cd8a6458e2421f2fb9d84c08244589270387bfcec61ee21ad509af81bf8addbc29cd7818c3c0c509353f6317935ec7814fec323ac963137b1de4d70bfa2ec611b63508af629636bc8c54efe0a135e076354ee665445a0763adc6e822a68dab4666e68e86d1af1bb082b6de8bdcc35eb71b4eeeab104bedf0f45cb08638bcfee64feb6153c3dfd759d8addc51d8da666335))
(br 104
(br 168
(k 8 12 0x5e92358a2448d3e0eaaad04bd48a6424646c91122c7355053205d2f7129164894476e61459fc7606312b0c9c9c8d62e66bbc8c4a24c94e6aa719199c58dab15687e2e5e4c421f893c84fa44b9c3d33359d82c54eab8d8bca6443859a658e7191dbc264bd4893e2c48926426d4e4758eab8d8559662668a639c64693141939536242f58948a64c98e92f0cdaad045544cdce7e2d7730914cd06cf1d5591d17a64831a9d372f879531c40b5a45331d9fc9e4743)
(br 161
(k 8 13 0xbad9c2eb03a39fc57c14c4cd42b60a43d7a20a625355e9a44d53608b8987ac6d27918db4a3a51cbec755626a3569f31dfc2bd35b4d1c14e75625231db98bd2c49d4ec5997a6387a64be859d237d22ea3da55645cbedd61e14e73085b390c7f147b3aba46ea663b9b2427c66ac6e609157a374726b635588eaacb1448ad2362455e1d49f2d8b341dcc318c6e252263c8c2ce6d1fd9a28f0331c36b346692745c9e22fc735a46360393a9b428e5a4d6633aa455e24448d8c3599b474eaad321bd8d22eaf0852629d569694bd5f730c648c8c09193d8d1db388d8cf51eea918baad934121e2297a2a731122bdbe8b181d58936a66ea2af3f133032af1738aacb396159eeb0f48e3b39)
(k 7 9 0x18740d1b09947c748e8b181ce48e9053267681cc48b91da49631668bcec8bc8e832711b4c8aeab77147412631da4f20ab4893448a6d333b9884897424922691e461d639d90fba8ab8dde463975489698dd9e9335)))
(br 100
(k 8 12 0x18d15162dad391569188eaae63432724d8a0dd4919233babd8a15b61c6ca0c8e4e0e21628bc09b4beb22509629515e4e923458abe040cb752bb1b55a452b4104eaaf5645aba46cb9a1ead13a48aad2b31a1c5c11b1d28aaca8491887a984f956718ba4686284626b250c9c54d1d3096f48d4692028cf353c4b1449ce6546a71b13256825e5f21d477343cf20aea32ac38874ad4298913f55df50f13246d3fc49895f6eb7348d0e62bd)
(k 8 11 0x15d31b3f1412eac256a445793b24cab8d91728703b582ea445d66a9d47da45c62e415718193b28f5b13eb893b18619c0e8f7328e55d739d86ac8b89a1c3e6a4d4472b46ba8eb0c0c6b8d75a49aab676286d717b4758607732060ad5e95ccc9b6870fac9e49da8e24d034389b8b859a451d0a74dc0cb6624b315b9a98b03238b51fc4f922c515a40cee24c738ba6cc49662a7473331da189f246065bb99351033fab44a9034fa6d560a32cefe54575b9cd428e539e66a11e8b26a35b59ad9e62f4309b9a986ada870387a6481881af6a213f4deb4950fe1caf456547259598bc3e8739))))
(br 142
(br 108
(br 129
(br 168
(k 6 9 0x35cab2c433a86a50a50a74cb14a34915716375a7afe53cce33589accd40cea5558b3a868d1c4829ad62d10ba15d4a132912958e4fcb9d0c2448d35b1d5615435c6e414a2264d6650659ca9562a9)
(k 8 12 0x2871715a548b54cd9ca294a91082e1450ce3713694752c38d0cd6b7a59ce3710da1b60a5289b0ca8f5aec552b1035963434696a0ce870d48f52b448ba72154c56442a90a62dc5220b389966d0ec62d67eab689b11541b48f9fad563590a56293534a4cb17021ac594d75f4d4c5b8811bc4aa60aab295a21b4a52b48286b5690545cd690529762a99cd7cb49af3558d2450cb38d596385a1d2d1615619a35aad8e2ceab539160a3e4d576733d0ec632f5328747058b5eda32f75a1d3e37410c510a2ac62a7cba588479748552aa6da1659c856e6453eae7e029eceb5a59b6eb7109b52b4415799ba8ab0feb15a98a23c8352aa6860d2a93025a834aacb136ab4369698d8c9ad22d733739fa64a5a9e50d73abdd66b31))
(br 141
(br 104
(k 7 11 0x9915535ab4b50ba2d4a1c16da50cc7b18c74feaa14322d14a4aa33508f2ead454712189a8974834cc16ceab11a0e28b07338a3c59e7256a6aaaa34aa14936a660a23c1cd1e715aac404355a0e8e53951604a88d6aa053d9d17559cc0aba391cce83a189a9525d988499dc266e6730c6910c618ce62ad266719a19c512e8cd1565d0ea0d1ea5)
(k 8 14 0x13f54c31716b3d2c5894b9a90f2cb4ba1a2ca98a9dfcbcdcc2a74b5ceea52c83c4d9ea203ba4ecf4b18767d4e62156b4971a59c452ae210c9358ce435e96162a735e464d41276733aacccd1431b5ee75119e5387729d27319f88f11e59cb3a3d5659c4e6e2a0a628f22cc74314360cd683171a18589c6525a553a095398a4e2e133690c54cd8c9aaa61ad0649d9c59e6b7124e5cece189b9ef46bc8ca351062d8f0211763b4d043286b1af239cac692a91491ae41a0887988a709962a4d225045494a4ccc455696556c64c69e1522a547c1a0cc1b2693b38a52e35150531a1a4556c7))
(br 165
(k 8 11 0x189344a1aa635e93230d1af8bae2c49d4d525d458aea6ac8f57e1687170d1162cccd662526c624635e6aa93440ba91b8b1ea210552a9ca926235ab48ba6a26a6d294546ea9c956e24d4feb145c3c505a29a855a9e922ced126a50e2f412cf4957841a86d152535a8c9ca19435885ad0c5ae35a22db81a48b6aa454abe59d739add4d58d5d9d4e1ad8e29c49eadaf43988316e66b29c4d4d1baa4c68d0c14f7359c4e31c4fa9ee231d561dcb99adaea9a89711a96c552b11a2a1943287856698320c68e8eeaa51a214a58ed4d48cd2c76a68eca4354ad6733f)
(br 161
(k 8 13 0xbadf5564c45595ed115f57afc5c2ae825442a30555d04c08afac905626a373688d5aae2f27122528a8e0c5298ca88a531f2c588b15398f7168963117319a852ce44d4aa9cdd62f0f1266799365ccbed4ab99e55f07b1145acac614f63c0e8d561b9cbd44197b8ee7075991849b45312da6c4d1876fa68d9a19998cd54545e3c362517461dbeace5145d66aa287d17b9af9b1145688ab5155351b996722e43091e3f6257d23d1a9ed62be1c434a2e314f8358c58f713025a855e06aa9c9732d6626d19732bb168d5636adcd4646373714c6be2eb51b9aa4106ab1a54a21d2f0a721aad6ad1c58d716349dc4b1b2e30a5ad66ce0d6d1546aeab1ae5c6a254c2c5af835aeb32304ce571a54f32a8dcc5c4d11719ad64338836b8d622d4f31cc9659cd7f573f)
(k 6 10 0x8b53c5466a536936303471751a98a962ca8b5e9339165c58a562813e6bb1dfe6b273166b8c75c58a316aa98a912d6b1346b235e722a54f26a688c517528b5d537329268862e54215af7554e2ea33f)))))
(br 104
(br 102
(k 7 11 0x51d4b431458d8c7c6c236a52d5533fa1a4c5558e554b39183fab491b1e861244d6926906d218a198c30339a19b411e86738da6556545291713ace487a93351661d4679183a98d3fa1c9c349161a5228d52a9c91a06272892645aaa6a229323939595266a6055914a5ae6454933514a42d6ea2d6caa2ce686b1)
(br 90
(k 7 12 0x8714343ce4ba93f254d22e8286553aa1d4a1d49c8ce955ea9c0ab5144a520a1a247152e2450cea519c871124891a52a46cba91b29781c4d44bacf0a995359d5351b0898e644d91e71ba92717d5d77219ecb430b3ed54746d1e2a66221e3f2ea2beca1d2fa8780e87a30819551e98a4e21e54ee40b392efaab1ff03a526365a194672b1)
(k 8 13 0xa2d0d4a286370bda1e252a49c4a84caaceb4335ce4478550ab89439c7565435793f28650ecf275583a8ba9959d440eb430bad0d273a9ac49d4a0e4ea959c8552bc2ea57a64ea6b1753a83aa666a1cc6752974448ea50d4a64a56a2a70e21751a0fe990b38ab8938b3c2e8aa8d828156c3955d4578dc0ab206472ea459f89055b3cc9489ad2a0e255c6e1dcba8912a8ab8970271c4b3d4a057f4a5587ac4a9a06358912bd1e54d4b0db7da18afb2891634c7baa56722944c8e3051511bb12952c681a4613f4ad46e66b1062c60619e952c51e2e75152c2e695a8c0cd7671620d6cf2c606545898dacc09b7965efa1ac294e2cf29ee6154117cfb33b32fbb167a542bcaa52ac67215755df41ae7f5f1392b6cf4b94d0e8aa9)))
(k 8 13 0xd731487a7e931319fa8c9f961b398b63296a09398b9319fd0c52e2e5a6c298a831b0952864aa6e72254ba85b4514da54bd9c9a445cba40cda07f6bdf41ea4d2a096715ea656a18b1b40c5ad444d462c0ea3611699a85596949d2cccd0e7e2a32f332b4df607750da0cf43604c6dd41c47a4fcda0f49f9b4c3654a8550f4af83d499854a206af8711fe87a30951c47fa19456b395481c67ebd3349f93faf93f5196d2ce3657c49d2c3885ace6be4e6973fa1aa652b10e20c6a70a24594343895515465458abd025686cf9cc5d2210553ce42962195f58ce6871709512aa70a5256f2b19c975a886356951d2c9cd0e633f0bba4432a9d1e62906544479ae8b2d2a8cfd4654462d8cb4a8a838d96120ab118a489634518a6b83147a4294462984ee0a7c5a3c53945b0b14cb5191d2552c9)))
(br 108
(br 141
(k 7 12 0x5854915ea4aac40eb69394391893e04af2a34955ce428434abc8bb0d4a49d03094a36cec70c7948a150e83470a93884511a55153452954339031d4268a34aa52d555683155284a8b1422e2ec35284992b3513539a46d11679aa731758c3c08b9ac5c4dc0c8192a4eb1448d0e53b1d4a135918a141b1d560a49329d9a8db031369c9353fa5562d714e24e54ce62ec9)
(k 8 12 0x51462916d71425498a9f2e25068e6bcd44595339296356a3a742ae8e6ae72afa1c9c2a355638b1a8450d649b8a914f4db892faad453e28aa11639aac55918630ca258d45ae1514fb44566aa2b3613157f0b0a96a2acd553f350c0a859317939450ab8b09be2702a11ae50b1c284a9afa4e274afa1c5c5086bac6be57c2aab22554b37a8c0e7323116a882b9e49522e8b5083ca84638a3516284ea7c91c0c14323c490324e5e2853ec7538689a4a52a227d2f52b1448e2ec9548ae9949c9b4525511c71266497d46c229238e249a89aa9323a8d8481ce702551039c9a4346a248e9222c50d2345926c228717247039ca95630f))
(br 84
(k 8 11 0x1438bce4a2a7240c4cd14a1ce62e9f0da40d4534945544e223c4da06a89e53218b45d0c91aa2a1c0e730f116538a798945177a1aa620cc5a87314e845c8d63398b917146a28b145ca589ca84d2a787c8c43c50d1712a8c6e92c91238791b21ea2c8d9232411a34d063608a34cc68aad123c488d26d5a11b34a2c8d59c3d9e3244588b23e92448db0f00212ac3d4b89a89c42ce1e9958b44ae8b19c8b32ff6313a13b934988b5195b516c74b15b29d27aea73238783450652c52b44598a791ac61f5d135389352095d21e69b68c911224a0c588b368c3d4b6918e346ce2ce9db46ba24789a4d163729)
(k 7 10 0xe28bb3c2bd92a4917326622926921e9953849967a1c6e52d10a19b42ef8da1af50324e2be871798851b3c528a530a62a7050d368b58c5d933911721f354c8d740c25449ad63c9b687179c89aace5216339025757439ccc5929d)))))))
(br 152
(br 138
(br 161
(br 104
(br 130
(k 8 12 0x33cc121e21f8f167655390f67d9ca3d4ca3a1e43d292eea3c5c20d9353939544260659d03ba85396ef61921b68e990ab36ab6d20c1b3916ad1924fdfe8a33ca78798c6484fc3cf28480ce379253f5b29c9b8a787ac5162c4cf0da2da9d5e085348f29f24d829b2ca2af37a9a06041d4d5b092fa08356d4e122c6a39b6484cd9cb3d443066f578e8ba82ad0f69ccc0c293759b8552eb51305577ba3867acc81a6c5ee8e29f364b2e6b78badcd8fb389f0e6a7bd98c2ea6d0e6a1b3dae1e7f)
(br 151
(k 6 10 0xa99fc3f9072717529ece07f53ddd67bea6f1d169a9ace59c865f5735446cdd4544fe32537698186ac6ce56fa276d2ab5cc5cd8b319b762cff37bdd1c58a7612351063cacd4c94c89f29d7b0f)
(br 179
(k 8 12 0x1470cf6c97f33d333515e558578e55767c74538d20fecf4d956c93360ff652933527eabc766e1093394e631fee611c670733fa66fabd129c69755e8834f9af4d6a62722be3a2bf366f0cf5797a830c9475363faaefa18c4755622caf649be8213ea987fcdb242d29fba903a0d1c1fe069fc76e68710f67839ab4c943d4e4a41e69210f679cdb3352a87521c21f75ada3cbe94756e6e45e1e2929aa3b752cb391a9f422c9219d3a19e2719ca7399042ac43a3873678875391d36129248f24a53b99149b2a5243e3b511b24389d4c82a9cd7a12d6b6789d2fa2af1d9b955577525223a67be91db9c6cfeb1)
(k 7 10 0x2f49aa2e2759221e635edfc2f6caa0c9c2bcbd2b8c9348612463acf2820736ccd4aa4d4474da27db2af10e19e7319a2c9c86787a75362829ada52717d4d6d2bd1033a89a9546c9d55a13b471d53227c9b26e9323b031ae543989d1ad663374781b3cfeb1))))
(br 86
(br 185
(k 8 12 0xea97e345e98d4cc14ac84a8d3498e87f2543ccd60a4242927f3ca138925e829a431ad618caedacd21fcf3595eb044a947559674fd3e2ac3aa2e28d569f8e96723a9acbc27cf3594cb64338e614f3f4f949082c3c1e74a0cd0f67a498c0ffad248871fd3a6d2a65190543c43d9d9e9581829cf2a307938953609fc82d157ac90e210e710cacd54228303195a493335379fc6e206870735e8551572d02e067fb584f9671d52a9b11d6c992719f843a8c9b1469f1053facc38828c5b0f3faf4f2b1)
(br 176
(k 7 11 0x16997ca45e85ee35330526a2a7353a92d12254cff375eb040956794755cd4ea1b4ae92a754d532d916912c9c99ece5a62e11d9ccb49ada7365a56b4a53f558c12530527f7503fb5c7627c8e09f3f9c42219c2548b2475647359294745957b39d7d9e6e2eb352ba8bdae1eb1)
(k 8 13 0x17b291493497a63533051358290549d5649d3e4155d253353a95921f2f1533fc157ac115b1b55d1564fcd4ea0f3590c7aca6b2f4cb645260a0b4a1f2a82a753f4f92f41420a74b2d743181fd0e67d9d461b4289e60b49818a321e519e4518a387dac3c87f9b8609fe1e2d4a57ac9096aea7f8185e9c44256c2923682cff030ab3facc1c4168a390fb3e8f327f05af6d645d8d66c2ba5e9b549b29759a8a4d956d025c495bccdd60b370fe28ead8ae8b8b905292124db658184591c7133230d6b169fd7a33c666f7ad9ac3cf22f4a0a6f49169a3cd652b117a6c9030febd6497559419347636069ad042cbad5ae07050a0e354781da5560c6a38bac7505b5c0c58afe51cd61f4f)))
(br 77
(k 7 12 0x4757d1b22ac5d57f12c86b115629e1ec14fcd418e1e2cf4721c1b6ee18e8ea755c0c25556c70c0ac62e2658eae84cb04b14a8389d4ba87987a64879694a44fb64ea8e94743d1d2484593e5a66e7947427cf30f4cac4a9b066b612a651d5614e29e92c9318b114e18e0a55c0c588c9a399f174a853a64a492ac9087a484caa65d9a8a74ab040acf21e47f218ab03fa1ca72dd4e06b14f84fa658f73)
(k 8 13 0x5ea85390ea075aca541d581baa1f354cb644d5662652a4d426505a9a553e66cacdcc97a0b375eb048baca3666a264a3c5c9c886ce1171715333e069557447532bdb59399f851af652b107f27ec5538d918c2c42f46ac9bab1464864ec4a3dd58a7116554ede0a3dbc0e8e27c4f8fe324c6994142158a31af54e5bb98d932506574b589935b05162bda3c0cac8796ccd61e26ad71352ba72a110f2bd5c2f6fe3659e27d3f13c6286735ce23358858883679564757b031736ccd5477517a27866193530bd64b3d2a2f49f13c5cd8a126d7388cd624d428f0329d7ac91036bac547590b1139d6a545ae1e55aa6216f6bd81827b066b0514ea38a75cc11d53c0eeeabbdcbc5f4f))))
(br 129
(br 154
(k 8 11 0x5be9e1533ccbed20f305a4a84061d1cf3735184dd1ca7c3e0a0a74d8ef7353e5e992921dc9b4c90f29e18c9bb9a665e43c29e7909b3cdce1e9982887d3c97dceb2c116fb9867956750a3c3ede0c6ad8ba652a1877345d3fac85bc53d653e18d3f55dce5ed90ad0e299828abd244cc140aa5bcfed9b9dd46e5648ba6e7704593f7135eb6a3a6d1e5d414773bab65599f93726ead2b29793753d5b0f7734f8b49b5495749ba5e9956dc49fafe07b8bd6f0e2d22b54fbddd66e5a4a4ad30526e26d8621c67752de3ea7f2fb9d1c2b5619b9495669e2933709f4dd1c3d9874fb9c3cf2b1)
(br 98
(k 8 13 0x46c82a2f474fc2f4be53cbc88986304d94f8c3034923a5889829f4c96f2bc9792f9ba9d92133532a63c93754d1f7b1539b9fd627709f33e228297a1e562444b14744ac1424612bd2082552311414ae8349469f4aa64244f24cac4ef612224f89f6485d58851c449f0c351b24c62c62e27c29d2ac91491b4f2b18283edcd7b13fac9736257b9791422d7430d462449f58d240f2a76493e954ca6c56441b3d054a94754e924dcac98288dcc58a0b5bb894915917dc5c753282a548488513f7564af6a22a697dcc414ce414fb3717a2f4995891d1753f8fb4782c3ef74f)
(br 168
(k 7 10 0x41464af49ba0a679dc132952f563610559d58228cab33d92574d9af6951323caf5634f20a0c6a9af47711d14d7b4f6487710f2652a1e57b6112f51e6e1e428a3cca9492f5476b87d3d622c51d1628ed9c59d73a387d9bc143266e5ec82e6d8bb78b13ecbda27f06087592146c932a2aeca8eac458853d4c58d1e6f05a48c117b43d4e55b24a2ac52a51c4cc744bd56c93121d50f2eac9b7ac5a29b)
(k 8 13 0x10553b0482b0c364a3c443fc16e6ab2ce4b5179b9bb346b6254430d12568e752746752aa71059b8bad54b7b465e7fb9b242bd492295d056d4d174915b9c95b5ce8e20a9f9b9b4f230f596ec1d73aa991b55dce7e1473797355e8c82a5e8be24b995a5a5936f68ac42c4ce0c9619d4688dab13c8c309c8f26d33ac42f8cec94e9594bc558c94e8ab324ea13e7923d63470ad8287920b4922f7558d6c5e2b36f01b4f6b1b38416eab133d1cac887186773c828f753c93ab12ada32f0b13e887a743472a3edd68f371571b3f81752a7b13a43d2a5698c51cf20da793dac41e6e69b86098e1e9f105163679b8b4d64184a251eded197aad4f7b))))
(br 141
(k 8 13 0x2ac88acc32493a6a69b299b33c6499e3353c4998b3ba0a3b732b6a7b0cd994f4fd5661d179d95b22ea7aac5e94e2aa8ecfcaacee2f7349835e6a8bd6d4f618551166d18a911fd66254a4af423a950fe3caf6e69308ba6eb6a7b0c27749b9a9eb3c8ac42cc49cd253e3b7326a93d4d7a2cc4453693dcd560939a6ca0935ecfe3b7304994e772b57b53438d121ccd8de7f093aad6f358fe1a2ab53dcc1a29b5587f26ea626aad26aa8a9e524d99fc76e693077499532d8711fcde1fcad55acd63670d72c4ab557462cc419ae93af5860de6493516649e6c3f95149a0d7b67a9888b1d2728a3667f3503a9e49959893e6da2b124ec93120fb3f938999aaf6e72f)
(br 77
(k 7 12 0x324638bc8b98e1354ac5cc717d6c414ab2c5a22558ea7162688772cea74ab3c6ba1e15a6baac87ac6ea344589711630f9ac5caab1ce63453f0d7b7c444bc69559353456375132182ab888acc5cd1588b458a76f620ac7222951a2b10c18289aa45629fc9a4ca309f2fed153845a9cc629ccf398b7d9cbdc5ee602b22da2870ad324e624ccfbdc5cde27c67839e6d4e2c439a9d26d145e6f53)
(k 8 13 0x2ccbaaf49ba7e18f75ae9dcb98b14bebb4f2ae5d66e21e9f2b2b128c4f94958acd53a7882acda21a305564acd44a4c4443cb1ac8c111e34a76926cdd6e654c27d46a9b649b899bf89f8f29dbaac4baa0a9b84a7276f87d3c8288fac851932d909f6c887d65694eac6ea61d3f2b6a7dd6237338905159b2aa6c1173609a29f29e53d6631c4fc3ee613ead6c86c93b732cda3750b33052652712a9c44c73504fa4c59d1c59a8ea7bd8d751813f35bfd1c27ef71735cde4be1e4249f3243996f518ac4ca12265825642d18249588a764decee19228d637527e9a947bdc444f8931ccbda8d7a12697a4567370b358c3e9ec5)))))
(br 130
(br 148
(k 6 10 0x28b7f91cd4166c1163519a89b13a53d83350bfaa66aa317ac3a585482b6a9b5d3ea3492c2a296f586a229e5514f60d16ff3591c3c2ff4519f579193729e8609f2e293a1b46cf09)
(br 103
(k 7 11 0x14f2b57ac916649c569fd7ab1087ad36534854e475164a14514a9a068bce56215b432a30364a742731da79360a8d0e1e91d2456a471715148e9e2bd5b03648a2c8c23cafa2c5c48d932711610a8ba2822cba42e26a30f68aa43464e19256d5cc58190345c2aea9819458bd6ca4b0c1935781a92515578bd943aa7249d455bd5a147b753c1a57a7f64d4e4709)
(br 98
(k 8 11 0xeea7c8c1e49d879575242467726d931d49c4c89191da79dc2063a9b81838e25630fa8aa4a38b35443b9371787856cee8f0f254a6c43d3699819230a5a873534c3c206d24c9810ee4da3d53034fb045cd4f0bdb0d4c43cbad3d3349918b3192a70d72930f4c917649dc5094a5ac822f499304ef6121e17b1148cee25f49bad3c939578ba6eb621e54af415e491c52a136a79b5421754f54a7c2a32381b26cb09)
(k 8 14 0x9f68b068615251b2427cc9a18d126d32c181cbca18c19c81a35164aa421f515490f21f51a1b06071d14b26b0360c445ce4e17d369164ea661e1a240e1ea9a28bad0c9da862d3352cc93ad3438bc3c15a4dc5eae2d3432d33517b3da6e1f036091d03ea2e6d2a48b94419cf66091145cf29f81a6d5f49c2c3032a63a1e4ba8abe2d8d60d862f439c85eca3d5c68cbd5303013279c6af6722a454d1454adeadd5e072309d1234ca72a9a485e4ee13a54eae9f239a97d27260aa4b981feee77ad9ab5269f2307729ca54d9a32f81c3ea2b1))))
(br 142
(br 163
(br 129
(k 8 13 0x4dd2c147510ab4de6eeb7301b6d6bd98ece3242f6a29528ee70f0ad346f62ae9e31ac118369b9cbc2ea5d6f7730c251c3ea209564d9e5b4309112aa96483fd44b512aa968b3c4fc29a9b54d441469b54cb59229f2f60b144f8ab2654e27f731837b29268d4535151beae743439352a42ae9e53c635122c2a6e73f51b640baded5154b44ad29668c51bda6ece2f70fa7833b64c12eaa91b24fefb6d04cb06d296b14c08b552d2fb4826ed2c12a41529fccafad9bacd45f6ea5f54987d46e64b4be96c5d551bea5aab0ad347362ce68e6c9653cd16fcbe9b6d70f10fba975a890f96dce86b1)
(k 7 10 0x5a982b18bdd43474a34693510b1af8ad162d10b168dee6e17568b3c8b89645d9eb128e1f390ad18f0fb3cb428cd119368ece19549b0551b9cd61e3441516cdd726a9a6c254ad518936ec366eaad3472767132549352a56215369628c54d44db4453aa5b25d59e2a5695edce7f4b))
(br 148
(k 6 10 0x6054f0c6d95b2d11a2a496b0b5688d5b6ac6dc4b3d469f439fd2c6ca860939fa8767588cad9cc32e2656cf43a5a5f1b)
(br 168
(br 103
(k 6 9 0x12a5ea4431491a54eea9152d90a94d69e2f5352f8a7c0c40e9f871038d89cd3e7e54c52a7f033bddefa55c4a98a994e692b120655e8626b2350eb24fd43b389fe1ca9a0640d4f7727e87d9e96d1)
(k 8 13 0x3f89b0ba3d10e5b53a645e87f206a74880632fa8cee4d89bdf9fc144ee0514a9478b4da9d52c927e4f899548ab26475688875ccd10a940ee64d410aa9818c5a4dae9e68eacfe53443a9ec714a29532a90ab3a94ad1498489323b89127e874f9537314640d0f4f15621d4a29532d153b649a86c95215d8b733b82bd2aa96896726b61167a1b44293233b94bb4aa77317759ec22f54940c55e46b0949a78ded62a4b568eacfe50c8dd4c91e1ca98878da87950b9d9e1e9f88755ca7b5e86524a7cd64627e5127e144288de99316bd3b8a7af50f678deac0b39de97954c8346873f558919dc16b534c953613457bbf4988db043fdd416d3260aea770a95e84cb145eaa606246a99ad84919439f9239a8354e4628fe54a7c31535489525181d3c1fd6a54b4416a9503da5532a9289432a64fd57034fa6d4eb1))
(k 8 14 0x4fd2d02d54f032929aab49ca7ed1a1816aa731ca29b14a9aab6376707126cbaab67e9188b19e53cfe06a30da40c1fd5b43688bab4433eeaa95288d8939faa424d52035ba94536d15a833375a1cfc2894352553b3c6e6ab115e29d439f89ad9d4d53cb9acf538dcbc1832f0a9dcd4f97c6ed227e8b8952c6cea9968605759aab4d123646e5e1034dad4689d56215a632936b206d1d59fc9a868ce52d173bd8438ad51d9d594bf573fa1863cbc54ac6369327e4fc5ce871bb39464e45ce873f0fa639531b97857d52b50faa558a9db224629e06a919222d52950955493925ac910ed9a1d9c9f9534dc9ad5e4627ed909568ce6875913612a695a8d16c9610b54ace450e73672864fefb7554ac59f65))))
(br 136
(br 165
(k 8 14 0x15343c87887ad575256064dda256d29ae849cfccf1a28199f5b4a418ed99fa0747aa894a8ec7af826f59ad895b785552b6f6395d12654edf5568b64688d94b46cd560747b6a6c2958e6885eb0eb6556521693edccb9cb553a3c9c2e2d96384c975188b0e652ad981853d6c6cd1cb3903ad9dc41a5218e81b64a7611715eedf4f1821829f6395b1715192b4781a6eaa051b260613ec76cdbc18e994dd1e5ac52aa43cd19483ba64aad6c2c53668932162790c663a6c3cb46d3472d3295a84c8b1b489918a2744fac44f932c54dda6e668d1c53e1e61ca58240caaa1e40f365112f15bb9a7d55193b39a20a6c7b9d1e7e53c2a96727cc7b9de41369f31ee74787a4cbf90fb39a2103aacfc61c3e9e2d3551ab9fd1c40cf2b3881a9e8e07b53a7d8f0fb9dbdb335)
(br 129
(k 7 11 0xc9304b121e5bd47178b516797d745a957553f846d2b4d12a3a97552d56dad905ada68e18373173878795aac443c995ab3c9f89fb5d0f27f474a84fefad743c43cf34758b66ea27e60dcc2c6e7690a74dc4fee747cd8a3c3eded997cd453eea35e36364adadf090a3db6df751899fa8c5c5b32faa8304b5b9cbc56d474c8996089f94f87a54a36cdd66a06d64d944cd1e5ac5)
(k 8 11 0x59cada8f552de94a8ec706ca2f6f968529e4c187db431db25bd294999e0b9946b19fd568f7b2ba2d4b122e163736cdbc2c4a3b9d1eea5a44f85a451b66e74758dd45196f2ea51d1ee7679fcd406cdceeb3526b69878b156cb3ad2264b9b66eb359f82e6a9a55b36f22e51d1e5ac521264ab6282b2dcc49d22c36790f13fb789fcd6cb7322ec36c8b9d9431db3530c3326ca2aab9d94136a752d4c26e6ac36ca56ce0b5365ae4ee1f730c559d3c5a8b52b6b32b6a7b0d9e2b7356cdd4b285bd37812a71709adbeaad16c8b330e5367589270aaa1e93b9cd52921e5a4d9aab165f1b)))
(br 148
(k 6 8 0xa2d0c51686a32b62ad0fd18bd61862ace762e345a1cbc15251906c253e8a28d7104fd8546c59f843d74918abdc68745555a34b)
(k 8 13 0xb0a44518513ba654517340c24f53a5a5f61ae8a92f555c4b24b394148e960798794b4bd22775c4a5a5e17b2fbeb24b9891cbec341ae94b09564a6eab5b0bad854f4a87125f0f5484add4348e2772eb4f0a74ad852243c87cbca7ac2a10d21a69e514a2d3d0a46d23b0a457a46c5d69eb0af49792f91c0d93651499195781903b385ce9b1b2a60eec581c8c81986938bd3450391d6c64887a969b51a5b3c4d98a45ede554639fc63a6c3f91b4ddbc1d5034ad469a554aaac2c5048a558b6f2e218f6f56859d8f612feaab464e2a697ab52714397c3d374d18a0c548dc462c3d2a53c14e9121e9b4ac6ece14d63c3e5f6552852ebb5b143b894d5fca6d4d2a14f7125eaed46470306b15a95b3c5d92d9))))))
(br 138
(br 129
(br 154
(k 8 12 0x27c912af49189c1850dd4cd4c8ab829431224586bc151a4143fdd46f8128679035d0fc08a4aa4888b9dd9a8f5892f041baa8b05175338c323d161576146b3682d908f589610535e8a12453f793c882a849120a9f14248aac51d1e5a62e0ff0f03ed8e1e8f13e1953ed8e1e7982ac692122a327cab10512247c5daeb16c80ca3b9af0658e5e9117508363b09690f23ed8e92306bb8651dec67da8a9f0f1793b8589a451d62519f4628b8b14eecdba94f51ca7dcd530fad6d8e5e21ebdd855b0fb510d9c283fc3cfb6382a7d3311)
(br 151
(k 8 12 0x27e7265c84b4479239fca08faa712d64a72307558880fb1155ce51b6d0c9a294754c17b6348905b6d5622c50caa642c7094fc1451ef6346c618c65e127f1b83fac66116384da48d53aae83430cba44aab2f5732ec1c3e7225438a44aa87725523416495303edc4a3aab852c83ca457b69161616c70f0bd3e818e175a1ac628d62ba7ccd855c290f031b4d1cb6ce4fa7fcbdee220509127f1324898f0aa1eb418b112f52214305264bd9c89501be14ff4f12a9b0a27764e5e1226c2672abdaa67f0ee4d8b12d2ab3f89b18bb18a12cef67f1de14589f45ecde2f4caad2ab3fd0da351)
(k 8 13 0x2c451983b89435b672c903aac4b8a7284a8d93530c32c706163670cdb48b187e0ea212a99099c1864e0ccdb891453d46bd62c44192a3514ba8b1c19536085ec1428b24fe2f5493251b57a88224bad459349028ea37564855ea2c932e306aa55ea29f82c258b23022e936558845ac592524aaa8f3988844c1422d67c4ac42eb41105b2acf39a3ded362f437b2464835c268375282524a38c0b3f479cd941ab36d1f0341b3ac42c48da0b34a9945a48369b375a08b0965584af9751e7305a1857b2482c2443eea416aa16b5396c458b17)))
(br 161
(br 104
(br 130
(k 7 11 0x2f4c9bcac3450a9e253e625935523abc88b11dc4b045ef57994c85d585555331d6cd0462e1e3572fb38c9a9d44586c61b3630a14ca3b7b044e363a47541596f2546db57b3ca41e53e2ac87af69514e2befe22cbdebd9f45318cf15e951165895f452ad3613ecc8f4ad4743379fb199f58ece24d77bd92c588b12b63a612c622ef6cf54cff49)
(br 151
(k 6 7 0x51ea3532cf0f26a24dab179a0dcecf63094d94fe15c9b252b98ae7f4994747453af4a3b4a84a7cc77b)
(br 102
(k 7 9 0x3fab652690fe2bd353a9170df674cd041d4933884f122b332a93d9cff1d1352a894ab407299b1aac932521231d3aaccfe9f1164a40faaba4cd4aa312b4d04477068bce4e2023d272a991498e8cad8e6aab16354527a4ca4feb1)
(k 8 13 0x3faf53b0bda4d9541283170d94c89f2f693351928493f33f539cc74a085ed9448d064e2644f8b1e857b499a98519f792ca193651938136aaf390cf24eae33caf15eab36d24c189f29d7b098ed9c0cbcd4fa7fa483fd24be8799a95450535a49a7021753915b35b683faaad92c6b6ac3398e96d4741167fb0d4c26eca8ea8b17544b0a3a2a33fb6ca4b091dab84590ccf8cf238ce734d849aae8b28f513fd2706127ab8da4324ca2b035b0551fd424e4daa711d9c8c4b2b5794db44a4fac0a8a4a41ff3ec681c4a26dccce63b611af3994e21f4729caa11d9c9f4538864701475667218e7730a721927af0931cd2aa2dfd36192569cc37f618e99b1561a5329f2c789b6f3449836e6c8616313944544aa4ee24e7af3fd26ceb1))))
(br 94
(k 7 9 0x1ae304918ec2411ab38b0c760ac19c811b17c0ac6524bc4e6a213e63061a491da99fec30584a24849390c6b5d25056088ed25624e509192a329294ac7021631d41458a3b290c651a5e9486098c7f82c26c2ad)
(br 89
(k 7 11 0x1351af491178e9538288d1d44d51a9f94b048e8a1829291331d293054fc24a48d71fc3f9469dc2850505c2823a91c2a7d8a99849795250920aa0941ae89127e924a66b610571acea414953f8915592f4153e4e4524ff2958e15826526a20a55f06012470dcd67fa483fac4a4a8245e3a54e0b3908d9aca5821533f983050fe509d4828c638a6612ad)
(k 8 11 0x61961578c956c143891211a7311a67568a4b25294dac48284d9cc60e7e8b64981032a4592234636cdd6824142b8607178558b04136b12af0a26c60a828b56b267247457c1482aac56aa6c98484c98123d6219b6322eb3e0682d99aa540459466bc1c8d9230455b07390abb3846b0707498e8ad15a30a4b5894783161a4b0b6794909324bdd048e831d044364dd4112c146b34426c25ec44b668254c6cd0459459c285b5ed2b3960c140cbd24869b1a893a9ac62e2449b069266eb491624c8794d8c0d9d8356882a6c97a2eada0b64335422af05608c2a6cc0ab4579476158ca66a9f))))
(br 145
(k 8 13 0x29264ce455d3f59a2f2904fd5497aceaeae9092f45e6aed1a9858e0d759f8bd129129a4a4d662af395eb0419d7ac9469090abca56349175cf8c1426a620a1deeb9f175b88b114694a0a9fc1d5e92bd3fd4416265d9371ba8c12c706094a4d3ec101d8fa9f23a97a453309598bad4529175b8848e5ec230aabdd6a3095e93f51465e83758bb142ad66266a60b1a4b475a0b348d24c923a28d7b09ba909324589921e4a74fb44606aaa8d4e0b2729219bcbd26ae9789f03bb2b711276d33649d853f052fe5a8ad0bed84cde04cddb60a2c2cd607069fabac6522cc414b3abca482945d7d245465f79688c0ac429f814fc1413246a853ecd05899a9f161669855e70295ba97197d0458b1209fb0d8c1453f57c1957046d85436311ad782848a542a8b14899a9fbad25b335)
(br 154
(k 8 14 0x335892ea21f754cde406547ac52a61c56d8d3e0c1469629505a9fba9832c7052a613e93b1d9c87dd5a349151bdb262a393c190518349b182cf06b1163b38b1a4e0b6dabca4a79a21a3695b4b1d25623441dd8b734f8b328c94963a4ada35ed2b1c18d11265a54959a7c14733ef74948a1e314adaa7796ca542c69143e92244d7b49b2b109f54d2aa3ba9873362c4ca68d8c2f363b9d2424ec7530cde56ea524dfe14d1b1d1ece60d47173b1a8c2c69fb6b64524b99a347b1c3e0b11)
(k 8 12 0x155488994fc4414f274fc2441449ab6c611e67c44888b1aa711bae164f492a62bb29468c916264a8c546129114988dcc4f926892baa4d3d8a0a3a4a9cad212a9c14424a4c454e67d9e4ebd0932b649d8e5e4d882acc5896359d9c11639c46ab532a627cb11cf3622254e8367334a9c141cc9b1544ab1c2a9cbdaa61667321e8b5883e8b191d6273b3b3e4ed1222222a0ded362bb7328a888ade16839314149ded8b17)))))
(br 136
(br 129
(k 8 12 0x69b4cd4aa853d8cb19466a29e316c7355647db2b649c94baa8264d9b1dd4b184dac4c53eda66b47175c4997171cbdd4a4ec4a219ab10996683fb2612c5c293921227d637b1494ec3c187715d6f21463ca7edad93e9692f68794a13e7d3cac414b712c8a15c532c50bbac77928b666a3374b14a224c93e9821865e9323d29522c514a58c51cd98318b61d75a5dc4fad9aad440adad279b9d2e6a2b6a3d2d8a15627d8b4d0d79f83ba3e97356cc5c159369d5622da3e9b59226c66a1e7104cd8d1e4d4f27f0c951851a961e564b16089966b16a22644a8ab12ac9b6a6c5a5333521e3135f3f9792d2999a8ab30247b2e3cc5c5b6e6a9a7d36b10bd5086526d320fea326d9252c87a546096ab113a15cdaa344b168f2d)
(k 8 14 0x15558d5114914916383416c7359483368f358bc3ca995327e6a5242cc5348aea3660b35a89492c7359481f5633567859c64c669f6d2b3b1cd4a6839b66ab53adc9c4f8c55e8c58b98321e5ced34730626c1f49b58da68e990bc94a9558866a4d512eab3d1d3ed92ce2cf07299acb4364cd62a5a56e4e0a362cb6521c54913225b556cea493a5b7353c94a5a365861b3a9a992916394c3cb18a76ccb69e0bbde65f0f0fb2719d062dc54b796ccb6e69f9a92703fc258a28cad8ada458a2250f67b0e4e96d444b66b4713e4d52626b4f5189328d4a26b4f61ca57a1b335109948cf51cfb6713e13ea731a8f5323a33ada9aa4da251c2537b4d82ce1def2d987dce6a0b15ad843668e534596eb3587dcd8a931396c85d453a3c3e6a51d0f192a3a1e8f19a96a7c488955ad858a12658ca40dab133d1ccf4db0e2f4b))
(br 132
(k 8 14 0x11726d27206254c58ba5ac917f8b92345e93051a21477145c0c6af528cd55b46871d152938a2c1646505b20a1c16bb170a08c9caa562f4562d6c20b496289fd054993830d7a59a8c16739a9c14c1851d16b2294ab6886b8a27f146ab81b64616ba1555c4a22f5af05a4864d6465e5f7103ba46e3492b33fa2b164751097a170a4be0a1233fc15820baa50551fd3e574a952b34918499171d27e8624d3b049d5ec21618e9fc4fb670ab6d0ece2c73b09fabc8ebb0568862d654d12d2e31d518b0b159b431521269f518b49b27923a24d3ea35296113e6ccb460c758b4b9f943286cd18ac19553158647555a1d2e2f29)
(br 142
(br 165
(k 8 13 0x9f9395869250c287894ace5a2cf01ad82754b70649ea6286c14b62e5ac3477f439f833d62676e2a9036e168654c5c63686668b1b6b46722865d0a39fa04a1a9e56850cca14536a99cac48bb044e6a64987f24c63a1b4692d9034387b2b3b5319e61985a9c5e7347085608c4a4eb3d8cc084f96d0d5224ed92c66168739688a350c316e258943315825e8a350d539d286b88d960819f71a1b656213954ac414b3954dc547859f98318ac31856c8c2b64b59cd0e2f29)
(br 161
(br 148
(k 6 9 0x1fd9b8d1b26359b492e22cf79668d92d4cd8bce45295751ace66cb42738530ad9b881af175f32a68d5c1b385b8d9c3456b59588ad0b5bcb459b3f)
(k 8 14 0xb12b466856a8ee222c9b58cfc615750b14d95b599f857a0a5d09e82a642c70682e1453502294a6a06e2a0a24829629b2b692a905c55b599f85060a89162ad9cc5cb396349c66cfe9222c4fd8c416ce5155f2704fcb8abd586e7365d7622af564324d633fac97530aba9443aa7c66d9f6aeeacd9cb44b0866d52d11615485ec8bc198356a55a33967867cd5172cf271561c58261702056ead56b168cfc5c44dac5522b4194db858b851075195578513e4fef213f289970ab168ce440882937392b562609274fc144ca1566566ce43139bbcad74568d25b3650cd366923065a2d77b09133ec220b85136d95898560d24bd843d7b60e15620b145e15b3170dab1af63643a859486753fac4c58b133cda95c2b467347))
(k 6 9 0x9f9a8afa9d641dd622c5a33926a938c2ce57528a64d65524e4a0dd454a4e6066b5958cfc33e6a2f2628d75d66b8333e7e5642a5b2accfe920b13baa458b44175bccfc589a34954b667365)))
(k 8 14 0x2b20b0d1d1b41ae96109fcba744f9a2b0dd68ad9143bf97bc299e22c1928b22606a92ba27ecaa489d2bcc1bc8ab2bc35c9f22a8ec114a65c28a2b06c3436cce4a897957c35e9209fb9a8ef3511450774fd66f22943b97914ac5b194f14a77aaa7c1fd3e1627f51b5ea3356c854c58cb1dfef22c355a8a7db335182365a217f4fb6432f7d2fac0d8c3039735dfd3f579aca64e1dd032aec115a0d3535ea2ecf1625496160ca407f58d4ea232f790fabcd44ee5451232f4361c65ebec3de62e5e4a101792bac4ef97585175f14a2aa1f6f277cb8a50aa3e94a650a361852de56277c281552b81b0d4606d99cc8c9a858b44b6b6692052dedb21b2a5a8c0e72061b653ba8cd539938a2d2481860b0ab0b6687398b8584c12c2cdb18c2ac363a8cd430a366c3a514ec75d2925e9862925ea4cc3b398328cc32c3634fd2e530f))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (redAt (p := 149) (hq (150, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (redAt (p := 113) (hq (114, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (redAt (p := 128) (hq (129, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (redAt (p := 110) (hq (111, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1.result
