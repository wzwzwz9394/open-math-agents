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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4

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
theorem closed0 : ClosedState 112 238 (0x880008000000000000000000000000000, 0x208241040280000000000000000000000000000) :=
  (br 144
(br 112
(br 145
(br 134
(br 66
(k 6 8 0x50445d6ca78c5a0c2d2928a2be838d17b54e6e32c94b068355153858546af0ba0b5c5795328db32b)
(k 8 14 0x42c22cca23d07530c62bea6c9262d715661db257cac6292bc4852d7d454c422eb6a78cb526bf3d858d9554858ad67cc465ade22c73c3cf6a619657dbe8212a62adf890c7cf6be63e9e95c2ca7d0429cafb7833c3d4c878d20a4f4d94a8c513d64a57893d8acb3c98b646bcf6a633c608c1a28c136b16822b4c50d94ae544f52b7d1b228b5b55d5e7530a669892b4c1ae955a2a961631e95adf8913dafa9e95c2c0c985a95454166229cad524b7abe7b530afb7d071a28aad27a951161975f56d57c49ec64857b66568d13d51549afc2c29cb7abce6604c0a938755d1613d53b64cbc9d4f46590c0a2ebe2175f11b37bd89edc5550ad0cd175b15f2bb783dcdc62d0456e6fa3ab9bc49835af49385856b15660c59ed6c6ca17532f7375798f1934908d5687b64b642a645b0ed9569536490ca4ab630ec9a0c93a985d4f77))
(k 8 14 0x15a22caaabd2b392de23485aba922bc4655f6f545b209590245dbd5b554661617c5e9d40953be4d2659b04949534aede2aea9d54acaa72bdf99aaf19a364914ad1b5162d14a284a895a88b145a9db21628b2ab516584aed622eb608ba294aa9a9e1cadaa76f579191ae64b2c649aed90aa5895ab362854edeaf1ab22ebe356c7d7c2c5274f0ad3254f53c98366e2692aab114e45d4edf7521608b19a9ea6019a9c87530c9ba88b56853eeb8f674870bc68c535c54cc5649af750ce54d5e45ab6ee15a6bdd563875ecf42af53678a8ac415b5357b3d9a4a435eea55652b15e84cd5465b5c4f555489e4ab9554895aaf62cd4aa9ae14d6baab514dd8a19a98b2458d5454eaa54cab95ead98dbc2b48d49a92058a56728b65d6d9e12b552922aab155c22d4f5b8cce5b305))
(br 149
(br 134
(k 8 12 0x17aa895f3d057d95b34b15e6c8af62dcc52d7a15ec92f65215acd27ec9858a693eb90a2a34c1d555abd29615b553a8aaacb3f4ab25b2544d927ebd2bc506e612b3f649412ca5ce82cddb4f23b10a5370ea89652be516cba316592dce7e510a5e0d93a894b578cd217939fd658aa318a6794121864c7fcbb06b7b1457b3cde19f114dacc5968a366a259c2be9b2bdb38329e9601e830d9a59ec11629ce6d9a2b0427b1118ad9539661a283062a17767357d46de34620e96bd0c9d88a733945b7b142f53e2f54e28aa91cd5f0b0c9569721078308d5c9fd0b4f90b5bd5e26c2da968b0667319a42aaa2f68a8353b670f53)
(k 8 14 0x44a52af0a394af414f792df6da98546db7310b9fe4d46d918a29ed608d6cacb9321668dceb219eb32de55549c3a9cbf90bc385b73a367779742edeafa98a9b142b5b262d944e70e9fc2e9acd09fb075f51888d4441abea654c858b7a9683a9abd5a2c56634659cfc9b94f5113e53aa25453f51b645bce65193759abd8a041d4ede10659e0f56af14b53807f4b53a2c57856d141c4ada2d2d4e83a98afe8c6295f83518c529cb159e1caf9295972659cfd7b3d0c1aa69b648468b353668bd0b366d45622a78f14d9fc44a095350479bc94157d5364cf44dea622457ae5664dc64b02b6cfd4765628afaa257acc4f6caa4b27536794160d7315128f06b9d7c45936399392e745c39115242b4e6afb7d4e1725))
(br 159
(br 169
(k 8 13 0x2aa44672cd05698e96cb15a2d5312b4e6c91ae15acb0ad65b3411293bc952bd9eac435c6dedac992a6e13eb305e4b9554d8ad59dbc2db25b88c8b26aaa71ae2b4d724b5544a4eca222aa9ae11a8956de45c5263254e2b449b5c4db26df899e89f1926b888d653e730b635ce612e19b5f2693adb1419617a7eb65bc324863269621b7b21a66d2d9632505315364e48699aad45a9cc61ae56c341166556b2c10f55569ae1555149214b32a9d16ad35e7abd03ad54b6a593d2e2ad0334f8eb5512ed7c9b1526d90b2b1571024d5a5ee4c5ec458b55a28a72a45c55264af4aa899569925c4c9c4b167a27ba5054ab67b75195596623778f15ba2e04a7ab76556e34a6aea29d7a1b3913275b14e21526cb56d561b0b)
(br 105
(k 6 9 0xad94b0d24cb99734995535d2909724d5a1494a57a936bcf6b6b107d232932a55a162518b29ad5ead15a57b2d9a1a29315e22424d971956d54196ad51866a247557b261b0b)
(br 185
(k 7 12 0x46c14cd095a694d435ae534cdb895f5b4cdaa8d72229f26a0d156e350d5b6821cca7afa4eb635caa9054369ea2a246bae442885b69695b54f51b26cac50a25947b0f7ab3585960ac9538a6ab4d71926b8e4a0853b24d7a6e2ede35cc9ab4a68ad28ebf0d0b8a7cd762c1526d9)
(k 8 13 0x15f2bec50bdaac34628772daa75e9654d4d15b457cca4f6581824b5393549596ad24a624d99ea7ee212c65a445383bb2f36182a70eecb25ab485ab26ca7eaa0fc1e5624317c9f18a10d62870b213ed9c68c549505588cdaf5b3026caca57dae15ac54144d45ad957a2d58b3db89352b685d646cdb365aad2c64817cf6be4e69a3148d2c4628c6572ca31a9ca2866cdec986c2ef613d42c54e35922caa715a279c8c94e6322f35e965c55757c5659257eab0d09f35d2627e174b03be6ede538566aacd155cdc36177bc9a8c5898acd8b10aad94aec5b79514a54e086ad09f9ea9ed6b3))))
(br 155
(br 169
(k 8 13 0x3145e95a1834b2a8eb55024cea9f62c14a48a5866c1155be99b878697b5c486a4a6cab48687392b24496f6494bd3370f556294b5ec92ce49ca0c86b3629cafacb2436981abb36157d19a78752eb21a75752d26ad67d9432f3624b97b8981093609a797aa84fb2cbb8fa7334ef624b39302b287d564aeb1693628bbc35b355c3d6c8290524a5b60a2db05468c165cc586a7efe0b6b14fa29c8f66c94ac83cae4c54fc36e3510a73652a4955a2ea364cbc3a9cfa24b511b22f553752ef4b053f137588989b2889312932a70387b886482f4f2336cdd54b171057a4d7ba96c8c0ec6f387aa94b162d30a91f4ab8718bb2833da78babc96733d)
(k 8 15 0x3646ca530d15fc4ae2aacf45559e175c9d56522eac3d567ab310d9493d13659c359ed314e365872d8d9c998710c05e98b59ba954790d9a0b041e6eaa88629bcb160dc53f9349849ab409ce1eca0eecfabab526db69d6c4e6ca1b2678d92ab515186902b51b554e60b6515186d64b29633549e0c67b4db615bacafe2b2c110d60d6d3d01f58b5588d46e2932aa9c8b6b14545b30dac8b13166b834fd2cc195f19ac1d95b24365207db890d196629f6ab83a8856b3cb89b30b13ee0eab510adaa82b51b5586ca5663345561b2915a2b59a324ad86b3da77b))
(k 7 11 0xd91533655a15f7162d14a486cb24648c1a4a972ac28bda286ba142caad0a4d4d4ad760a4c27d53bfabe830d15e32415283a9abd9a0f2932a6af628af0cd6d93e09f53dc4d74986da0c9f518a90c953e8ea787054d171a596e2aa82b5166eea6936bb4d7b3d)))))
(br 124
(br 106
(br 145
(k 7 11 0x137216556973529e2ec9fa5cf4aa931ae8a5c2e5a1930b9e88c8a72e6173dc19d44c72a134619a8d92e64dd45bea355d2b6aa555532a2d99ea64504bfd16ae4f6b627aa13666f17050a466e554aacc68a2970b968556b6a5c64c6aaa6bc2e7abd)
(br 165
(k 8 13 0x28a2e69b3115344565698cca7d658ccf464632263890ca26ca125c67465441377f468b9c8c653e0b99899450b12a88b51c4b98c92ecf2d25ab292d0d92627d81c198113f834c8b5a68a298198abcb967cd44c9bf15a5ee4cb2e9eaa545659e919155c0e44b0a7ab93030118b59d72172c3e2e024f17234eca4fa569a17b31232a3931c8a0c27e329526a6c632b996cfc968bd54d194d67a2ba8cad45fe6ab92b45a89aad55e2e5a67d0b65c67ea1096dad8227d7a6bbc92d4d6622f45ed4c595114dded5113267cd6ab37152608c108bc0ae52e25aa114724542bd1314650680ad460841a857297698aa95abd2d49b6793f0a9b3e7aa125a20c34ae67b790b8a32b9a3a03310d30f3195e89fc055b5ad555f0b)
(br 133
(k 7 11 0xa8dcd4e1cd5f7b32453467578496e6af278c3b38536f69766d17190c9dcd8645cb45e85ed4d6a30445ae52e1352d8d77b57b4c0c3d6d01579712f45e965a69054eb5aa8a6d5cbd29cad897a393d53602af8c94715a2629eab6e2a3dac9eaab83968bd10680ad4608a15ca5c41a0251c912aa835e9015cabda73f)
(k 8 12 0x19ae52e40566d3192166a1699110fb7d5766f7b0aa9437b9b8bd10eb9202b369a2c24ad39f814ed99f8cdd1cc38d936cfd6b7b0b515f7ba3a7ed3aa8447274724aaacfe8213d69dac80911928c6c44b2867a849e8b2e2d9aadee6e9b23230f199e919a081169fabc64a09192666b9b2822d5199adcc11687a989b0eece3968bcfaae09b57a025dcd6f6d3a39354648c8acc660222e9b466ab87302232bda2dcc266fa2e67a24c8b11ebb5eb4e7e4d49b32457b4c80a6a6a5459e880cd469a6b3dcea84b58a2e367e5ac80cfcbb790c18b981a9b0ea8a6a2f4b52a649936af69d566f5b))))
(br 94
(br 146
(k 6 10 0x9fd5451dec2c6aa548b11739fcc45189158d55a6cb02b562bbcdeaa4dd52162aacdc47af29b8af08b49ac6ab476994728f3f27e1f68f7928e9fd56335b1063251913f2db996108b43ac5a70b)
(br 158
(k 8 12 0x12d52c91896aae8a36491dd448e965dd151b6d1474aad6142950fa50b67556581967daad1ca2945508589f6ab37ad94506d3cd9496895b288edac18d53d1d1e8b8929a244951f6aa065a3b2e8a5551d4fc8e891a2d1ecba5a58597574f1975356c256eaa28369e6cb6d19faa8a92468a5c8c8e7d2ba591b4c51eca27f1751eaa28a1a3c4d16cb47a58aad6cb2d2e47192d6316b5e7c28eca65e4da6156cb28aaac644f94627ca9a8d0655b249ca8e5149512a43c683ed56c258b4e7e33b771af872fe0676bc3d4ca2879bad3e46064a14fa489ac6b95434e2296d141f6226457f96d545dd1e5b67e2b6a19c834d4345a3961aad96970b)
(k 8 12 0x1552ab4b111aacdc2a87a32d4b9f8596aa5e5655a9f662594955cb4c6996d98a9e51451662286aad302b6aa8d4f8950ad46d5415b55c196569c767e2aaad91db45567e30689a682ff453eaaa4b181aa8b9606ca5e58134789a29968f19a58069daecf71aba9aaacfc59da670cd3b595713e24c9fb3e4ee7470adb6841ad545147bc93e23c71b3d96322ceb6d166215a576fe2846cab722830b5db51a5b72295aad2e172d)))
(br 90
(k 8 13 0x3355cfc4dcfa4ff161976d27f19aac5c579525363269d1c15e5bad8a9192d365864d94bea9a62d311315b592b2d562ecb4dd4c34efa3aa9b0b0cf2ec9fbf9190cb56d2c33e96286b7378084c59699216adb0ca5b3e8e17301202559f4247193e9259c852c3edccdb3f80db42e68e9c852e8b472a73780d743e8ab126754a6daad60cd4366f61559fa349fa6f3504ad5526d36589fb241a78b15e325964044c9866d6cdee7f5502643c8b2c3b8dedb3374d8596ab354c4a38586f765aacdc596aa5b4b9d551a1ab65ea4b6a623044cdc602d94d9554c5a73fa584c6a27f26a8d172d391c74b98b9b24754fa9a55d55080d9eaeaae0cbca621014fe1cd3b3dae7e4c4598ab4fd3e4619f0116f98b24a684b24d41678b908d4136617671b242c859d48cd35922da9aa9ba92db4155cfc4054d10aab64a7e972d)
(k 7 11 0x366aac90c9aab02b2d2c648c94de965d464a6f5546db42ad9652d23428595574b0b1aac8d83352162b6c19b90b2aa55461d37bda6ca9a9a16cb64c941929f0d3a36b260ecb3fb6867d9cd71562ae025b562c19a86094f52d536d2fe2c51a52eaa35d795ccd646173b88b9a6d1c33d7216555db5822aa19f6db2d9c5c4c655a7d934b0ab30d722ad8256429675b6d94c1adb5564cfe172d))))
(br 128
(br 137
(br 106
(br 105
(k 8 12 0x67def3a8f4fc48cc45945a63b7b9bacc325365ed4f618afded3f5989ea6498ab49889ea627f5ca6c4df561b64dcdd3fc1aceae7719e1226b5683ca44167bacfe9a52e6ab90b3cd69642e7e3366ead4085ee965ee6e6b232c50a5cd6f656ecab94a93d30633ed7374fd66af1839b93f4698d4fd9a4fe9a52ccb9875ed4b67cdc85cfe8a5554b172bea34605458c89933eb2ad04cab702b9d366a53c4da966d835b0d162af37599542ef576188ba5c2c85cfe7aa1)
(br 140
(k 8 11 0x61c64c9b67dac5698d1437d60d7c2855a31ac12cb8746d64668cd5668a17632b5fbdd2410aa76d84987b675ddce9b3f14f52c59e96177679fdcd261168d28aad13f5393f4f93f29b4b4994f61dcc9f88ba589fe369f8150856a9b3f0ced955a167dfaee9b4b57cd4ad975af860d676b1875bc3850cd4c3aaa83189596ea0c345b6d55c3d7e9e2aaadcd54d2eaa48a72edb35f9f9352caab98b9fd7e6e142c709f1f73aaa85aa7c5ab1d429b326bb05089d8e1ed721b28d172795da2e973d)
(k 8 12 0x3149fafa669492fb971b38da293f9ed7c5655a52c56b6ee65649eae6cb3527e6c84cc2c508a14ccd52657c4f543174d86cc745ec9b2ecfe9f9835f1794c973359b89ade42be3a1819a93426d671dcca64d9aaad4305864fd765248f4c54d0d64fd3753d540936f5353d988d9aa86b50d7d361b33f13e364afac89f93fc1a16ab1d0af9889b2cebb9fd358a2bea4cfd31296142d92067f550bb428f226d8e10b3f6dcf616c9)))
(br 102
(br 142
(k 7 12 0x10a8b30c2356957ceaa92524fdb257b142946d9fea214a632be75548619b787628316ab3f1474b858952cea7a975129a9fa970b18629d9632d55255675f0db5c8db6cb151b2d27e32e9614f3f2be6e1875f4a495a96cf96ad423cad35d5215f3d4fe16c90b35567a5253d2af2da7917324cf4b6964b435b2412f5f85897c1ac67e1fd83166514d3492d6a58a90b1c1a5db72d2d6a5abe6ed3)
(br 166
(k 7 10 0xc554a945252952a8459ca8ad35f959492a485a7c5ca9edb9f865aa4b9a5a34c2aaa2be725bd4b96859a8453b2c5ee925cf2e9f9fc6406950b0e9e03dabe96cf028eef4f50b0d1ad30979fa562ca594c33f2332da582b8d6a1618465433f2332d6d87515f5527e96a55a6c9)
(k 8 13 0x2bc5eebf372729b845ccb492973969ae2b1032667ab6bf4f69ca49b8cb145698858ca842d6be2cc2b5125c94b9cc5da7655889502a5b2db539af611462be1642eca8506385952595a6ad648c94dc3fb062d2a15569e2c456dacb2b6e6ed394cf434e9664856b649f8a316750b3e96c9b293f5854b15ad909ea2422e7ea5e1c69508851a48cb2abc9d40b945c2f4e448fd2e0b322f128916645ae6cab132613fc9a5d4e52c85a5da62b586c9af983312a2869cf706db336af83fd5da76b2ae1fc55d666b1a68bb58aab4c60cd59aeaec56dcde532d)))
(br 98
(br 150
(br 165
(k 7 11 0x15d8ed3d652e2626cb3f16a19222e16cb2b0b2a8f0e324a7acaa527d9cc989326cea2bccb24c6c88d52aeece2eca68bb29ebecb9583329ab92367e810c9248ea57d715367e0cb8ed7c8ed365657d7114a85963355346055d5b56b1db3aa442d460aeb95087512651a656216585a8442d429b23a9367b1cb5aca4d53209ea1326e21325c9920a5b3e9c49ddd6b5093e9a9f)
(k 8 15 0xc3d94b5839e1ebf1d2cb452ce1cebf4d16b8e8ad0db56d7c69dae5225c6db4e142dbc6e1c0976de0edf73047b0c9f5d95f59c9f658469a64be0d5f13e4792e25c0fa730667919afe3429ebf736de4e6a2a4c193e9b4f2be36eaa324b9cd6a227c4774ab89294749f6b04ccd5294faed2bc9859a6d2b046daeaa5cea20a1b2e0e9edbc397159437f6b36ceb1d09f0d9efceab3b59830b9c1efca16dca6af372ae6981739334e3b710bcb134f3125c55aa78631d767578ee0eca2f28cd545d88ca34b9c1d3e6a2cac90d3306735885b5378764da432ee21734c59375b2ae4514b32563a9a9b3516ca8daf88eea4b4aa42cfa3af8d1aec2caa15de3c5792659ca153d3f83b993e9b3f))
(br 154
(k 8 12 0x4759632f32992db290b98b9320cb549336d58893152cb67d2c6d8b9d2d265782eee6932bd6a2cac686d93f59ceab5433704dd364dd1edb2a55a52d73a68a5b3cb157885cfd4b65b4c2442449359c496512f59428cb2ab7360858a4575097284db592eac08409626d10258a46cb450c3d96b21a63cd95638d0b9d6567a5e755a0b3d95262cb9365d3c45d5e102cb67d2eba0a1a7b2c3a9a62ce93a589f9fdce9b19)
(k 8 13 0x67d445355e674c5b13675fc536dab2ec4afe1ea2c909f33e9628ccb2bc2cb5f95865d7ea61022fb2cd9a5d459254465d2da7312ca2649faa854b2da62e7655644d9461029b6595e1574da04db42846b2c851ee1c65b5c2eebeb2a55933f13fb28c1498accfdb21fc55db6c12aaace749496a56526182976cefcea306bb186d9c9cdc2f2549b31db8aca1328dac8acab5421b31d2af295a92932c4a55aa6a85a62b45955a4cd6456973a6cfe3345)))
(br 90
(k 8 13 0x42ca28ff614a4296cfb2895d448c8bb5452b65296a8df6be94b2424d4b1a70bb994f4fd0b1274b96858b1cb36584e5191e4fa2327db9a4c294b13eabca587d5894acb68cd4196a92e6962bc5da4e6e2bc2c427cee7f24d3685d5c49a5624e162cc87265294dcb45888d2957257e521559aa52296a2774cb2d820d75d90b65a0460a6ed110a19532a91374092d54b0c689894dc2967f516bf2d54b3db24fd4f19f4b1171a6cfa595754c4d9a7371314d9a685d2c3b7d27e4fd522bf3f85d9c29d9618f6d4d8968a7b5e24c38cb6bdb5521dccb6997cd289bb289957caab3e5a2a4c39ae44977573667a2d62a6bf2b13267abf4b169ca8cb858a74dd4e620854ad946c86be5d975f9fd45931d)
(br 86
(k 8 13 0x5153559b4452d264d9356db043b81de6eb3588b108da2d24cb60b4c5791e4d8d223c579835355f9f9a44db044693642caf9b29b34d94b3865aa5372fdd50a42c9b0bacc5366917d26385a4b054a0d336967ba9dc8586b4da152ac90a14d85de251a2bf3f2cf4b858c70feb6aca33d5fa2a363a14b12b5fc28afdf68a60ca5dc55f4b9451729569c74a2a6f2927e1a767a784759f892db19a5cd5825b49b2beb6a930b12a47467d7c4fc2c85a94474d65261695478afc2c6995f4d94b526169515f8ea9a8598e14a6a6e0eac4a3b5f3128ed367e2cf4da7dd44d93f52e1642c6dad26934668da62978785dc46dc64ea022a86be9b06dd7e7e59c9ba5c2ca58b3ae732c0c650a26d0b2168f13159f626b4ad95932d)
(k 7 10 0x2e453b043eb445c91a116b92aa3e9728d60cb4306aa539a259ebe4b4c3983a518253d56a20b96785f2bf5153cc45ecbadf49fd454f554d83eb2c65b5d5227aa7a7f550c6dc93167d2cb3833eeaa925a95a8d7e16c9))))))
(br 149
(br 150
(br 100
(k 8 11 0xc23bd4465a3457e925be8f0b14221d4e29b3f5d89fa7c9faedb6c533242d9a625815690b2b4af94985a875e284ad1473ead73a196a927f0bb38a69571d131b7d7c659768d13e5d9562d4a565aa4a4839aae8f0bb9a0c14a5ad2c23c4a90e67b1697658e8ab32b830b892b7362cfcc18c3b171261cc5efd83a8d2e9a2d44f8b99fccbdc5b6c5296214317634bb98832965c6e6db0feabc9d44596de08f34aaf270ba3a8c0b547d7f062b68e08147d7c12a8faf90f561ad470c7526bea3c2c57e9aa3b14e65344d91f5f167526be0e75f08767a6e0c57e7b0bc38a8cf416b625435f52d242bc69588974d8b53145aaa41cca3b98519d7569537d1edec3)
(br 142
(k 8 11 0x1b63aa8a8d17261867abead3162b6cf4d46a941969960d0627d4661ad46590b5688d2e4b51696268e2ae92ad6196d18655d7cafaa2b559b044fc41dcd562b58611b4d5bc236d73f59851ae4364a2966cecb306b98b0dcede10b47c9acea215a514b379051965965cd9e16cd05bee2b9965c1b6d462c49f5996f28e2a279b99cd86132bb0a6b65b6189b9d34994fa8c12b6fa38530a6358d985e1e9aa2b0cbc9722a2cb27d32b3468548ad4fa8c4c94767acca2b0d6ac5)
(k 8 11 0xb9c2c50b16cf470695bd3f599690d36f61d7c5c83167eb30d2c3af8a5881a3b148915152c494f34762ae430c976294551e16655731a3a3b0ebed952d9442c85a0ee642d460a185b64a9306b997360c42945b0daf0ea5892acc2172b652c2c3af969364b985a359a1b2c32a228cc3b8b129913228c99c3a5c6a5b20e79f085abec3cfdcd4b2785cacc2189914ad939b0c4f96608651c2d878b32f45c3a358b4d)))
(br 155
(k 7 11 0x2cac52fa6cb545cdaa1869917351986a162d64a8830d49cfd7dab3d0a15885c6a264eb2a1b99516546486a99a832cd42c0cfc59995a8858b2ad9acc23581348b157b0e8f7bb2c945a8c32cc61949355669bbd8bc8d52ad6749366be1e4b33345a8b530d9aaf0d29d5b661b658b1d)
(k 8 13 0x18b7127f836ca8c9e8830cf54a8e3acb0af674b3dcda2534a895f1d16528f1da8dcc536da476a2a366aac26c5d986c56a9832da548b2a158b7392951334ad079a8b141577328e7e30e8eaf1674fd315a93f62b2c2b50a26dab498e8d5334286d7af1252d5976724a5a93f66a8c3c90b2a55ec39e93d49467ea22ac2ae7aa19febc1b2bb32e7f6705b58b3f92842d44ab2a2cb8e9515256f23a46cfd07730cb9e862e7adb0fe18a5b53b2f0f532ca65947263498e86add419a69bd8d598d469a1cc43196799eb0ebe2cb512acd51516d9ab3d29a14b5118a63658b52ca528ab5adb4c1d7ccea6259eba2accbc3d45065ec23eca2654a5956b6d0cb5ad440f35129ad96d8679324927f512b596c551c7696c9)))
(br 133
(br 165
(br 105
(k 7 10 0xcea3d3107528567b29654d5832d1356882e4d7c28519dcaf2d64ad44fc2b5933d5093f578aaa3ab109515eca5ab265acd14d05f49c76e64767e28421ee2932bc28d4256d5ecf0b2d6c2a4bf73498ad2e74d50b6e6a16b5aabe771933f1925947a38d9c25c8e15a50b26cadb96b144c475578adabd7212e7723218cd22d5329327e4aabd5a5353f11a33d5a2e69b350975c95e6d8b945cf542d5)
(br 81
(k 7 13 0x5341768d5684fae56b1d346b29712dab3d955a4c4b513f4b51e98ab63ac9018f83aacb54e568acac496b2542cd059557c3c64af9a8265931d9f8b113e750b8d95b69b14daaac2294b501bcea31e1db661f5f654d96508d3a99a9f35e0c4694a0c9c3d85672c2b38c6ca5ae8e5ac5)
(k 8 12 0x98c746acf48e86aa6e7a365a35a94c96b0e47af257d4f3b8c912d6499a1e69eab4f8cd32411e52542c956864a9d9b2d6d82d63ad116d569518eb245786cd3ea2172db50b545c852a855a2b54e143654b556cd9f8d50b56acd408da6d9c56b6d762ac2e556ad156b5649673529f15a2e54edb66cb6e623b3f0d54dcf46aad6a6831368e86093162c7463b56e22cac7af82ecd49e93d2eb54ab11d6c8aa8d9b2c767e132a19e8d52e357233659aad48e85adfc8d60852d94b527d8b2dc986a8a73163ab50f23b86727d1a15ead535aa55855c64995acd4535766085fee227e9a771b28d62cb6e693)))
(br 159
(br 105
(k 7 10 0x3240df652eab2a55932d11d6883aacf2d64ad45086b16796ca4a7aab1d559610b39be5aad0b2a16485c54223a8165d54205964b55b4558b34aa865aa4c5a565a5652904cdb6ab35099aac74a388d25ebe55706b5cb56226a755942c68a9aa84b5cb5b6c505353d8cabd72524af1493b869265275f568b50aab35629716227b5b107554aabd42d5)
(k 8 13 0x119055d9e9b2d156535358cdec6c992565358c862dc41936755d1e5a2bf1d27b190b8d7d8257c9762cb4356335b49e4c9e84a9571d11d3cad6aa2af358c86698b5519daa869062a353f872ae9b6718a32b5537ad8b2b6737818a6b352cb37d9c08d659becf95c38dde558b4bd5e5a1b31d3548e82ed6bb3c76be176d5aab243259a2e4a72cebb6ac641965ca94b58e8156cbb3ad45b6be4a692ad64851d9c2ceabc4d7d4d29b5566cb5078303463ad93a94266865898d94cb9ed7c6a8958ed559353))
(br 150
(k 7 10 0xcd346c91339b2ce20c8f0a2d9d128bd1d7c23ccf9ac8361996d30972ad8225d8a2ac6d85f2ce4fb255793518558a3b7e8c4ff0c11f67162dbaf96727d5793618496bac9064e0746055ddd1ec9c9d9c2c55a11d6562b6da78b039aaece6d869a5c2d949d594d0b5335439539a7eae5149892b650695581ab1527670cd2b40d48ec54b8c13152653b6c559262d273588c59aa7f2773)
(k 8 12 0x1a2799ade5690998eb642b64a54420ed2ab1875f8e89f2a654cf3752be7ac92623567a314b526a334dbc0a84cb1b7570d5316622f2999adeeaa18112f5758a84b2aae2cb93ada4c19b6716a66ded56cbaf8d51ab532b28d15a8e850a5c318c527abef73115a2992659d9621c3152e49b6eae36c68aac4c97f35abef735b9b4c5cd9a3169a55c305424a8db46dcdaa9c864b346d8d31a76b45b567a64c4fd5c314c1618ad046adabccb69dec2f669b169a5f4b2e754d56dce6b19))))
(br 165
(br 105
(br 159
(k 8 12 0x5ac742d52657c149a96a5952d82b0423e3aad905a3834d1c5cabcea071c1c7457c14d6cd12624c9a92d82b055a20a5ccb4a1668b2d1cbb0992366aa125aad85ccbaa92f8a94da4d8adb11a2b63a2bd498284aad4d2a0a2365aad609652bc596b21278d568d7b6cd4578596b39349c7451851aa4e22bcb58a1963d156659c44694611a43389ac5756c4f48a25d5b4766ac447496b14d618b2d18acb2ca4b58a829ac7a284106dbb9a8cae4148288c659715965a3d2ca518c55095e8e4141865ac55d905adb2416aad4989eab44ad6d5e26b5b0f6b28db19a8bc0d1c5aa4d42d5)
(br 155
(k 8 13 0x1733532422d1e16223d9e7712a549732d07134952936096564c742ad1d688af4b592b50a117275b2a5a5e4d108b936caaca868a2b456a84b2cb59212d2bd560aead67a3d558eb3459559588466ca0a1b2d6424ca12bd173a0996da871aad0754989b2ca932bd9f5d9a84db3c4de0c564eac9a4caf8e8b8a6a77075d09512849edb96b142c526578aca6c47ab6af5c8bdc74c198333d592b36b4d91e33e92772322ecd222cb54ca4c12cee135d4a06f60d6629c62eaf568a3acb175644684ca3c7956cd4122c14699b550db1728b2acf542d5)
(k 8 14 0x3036553456822f0255b2d9b052aa8286ae4c8b0659b6d3ad1977d20a2d5796ad155a0aec517257b569a18b732f6af1925a860aa58acb8ecc465864962a1162cb6682e516a16acf432e0a5a82f28d65c1459d56b5688a12bc8eac43e93650b6d8a2b459eb64aabc1815ca2caa36ee6a16acd4316ca9e91d98898ab4cd4590520a5950558b3458b140d611a3c7ac9b38b28a2cc582ad15550b342848e0af19b2b15b72d155a685255a2aab165b360a35b6557417377b2ab2a6abb7316b6d1a232ca8a4ca118255d323d629ab5511a2c56a2c58a6a832d568d354460cb55b4458b14d51e8d545d9e6a15e65ad4358a3ac596139b2ac70219259562a132eaacd1365789b1178150b567b17)))
(br 101
(br 159
(k 7 10 0x5ddac9a8d1d9e3b470c94755a1929aa346b993aac756a474a566e0c55860cb55a11a68cd4265820cb936cc756a16a771598c95f5365a8d62a4c8e8b29475296b1d6491d2da8d1565aaa5196684696b352ca26458dc4aaa9f839aa9b2d1b25a98735d931d62a8c146a78e82daafe4d271d1262db5f58cd56b53)
(k 8 13 0x50a345551b5360854d4d9b051522bd51648b7a8d9b3d20ab99050534699d5149959475822d4c1b3c3c987516328d0f257a8d8b3509aabe2e3248eaadb64b5514d55b4f9510db27ea28ccb535b989ec5c56844eb51d8298adb171968c14b53582a7c1831da8905629192366a20a8d2a28cb644151ac596dcc9696a545a24748ecd4678354151b2d6084165a8d15f338cd8b934982a56b1d414054a96cf514665ac92329e9514665acd29a8e8af9a85cc6491b93aab6cd0a0a9f96b15462a2b5031b0551988c5262c19ac16a747))
(br 81
(k 8 12 0x2a49b538a90faa15dc14464a1b296526256a963a0a14c5362626928552ad82b244b562465655c9195689f93fc4c14aca9a155b9cfe0b1910a27ec782d4542cd11d9b824a4c852866a1b24d51d3a8accd54337c388edcd35165161ae99b7382cdea255535534285376501eb263a14dc59378d3360ad9046c14c3ae31d6c96515b35535420c5264754d0cd469421b36553d27055385088d6cc14a7739f96518baa965a7e0c53e6a27e9a60d7111db88d929ececb73192b88d90c5b66ca66e263a2e21d6cba312629e7d5394f594bf739acdc2963a3651a10b5526fa32e269d4daa94d8cdceca056534fd1e5ac5)
(br 73
(k 8 12 0xa525a5295abb1560c73711b3f82b445595505f2951a8f1595cc54ee6b2cdd2d46a860a2c48ccd44b93555c742aee62ca5f09e9b5084f4b41a51a1a5376547c155ac1060977519f8acb033f8c850b04bb9bb5411a237276507d13e9146dce6a4c4b982f94f734689f37f73a9cfe0a29f83306a6dcc29ad909f3ec651b4796896a323a92da885fd9e2cb293556d6c468969d55182856a5a4f50a6c5948eecf164d43053eb2c15375312e414562f8a923431932972324677e752ba96d44a153dce6ec5)
(k 8 13 0x3341aa9b9bb241fd3e668c55289fa626cb154f050d96384d85490534a9db33f649359b8b95542a5354782ca634796550b265aad046a85764dc46cfda24b4548539f4a14dcfd930526a2e429d77519b9515243a8b9a8b6463972a19fb542aa55969195466e0d95ca34828ad6ac64a91192a54e3f35ea7eae7ecdc18b92622ec8cb265aad046a85766884c4a14faa51964c149f91918ea19a853aec5343fa7d42b9a8b543263246482d466e14d50c156d0c75397250d45199fb36e683)))))
(br 169
(br 105
(br 159
(k 7 11 0x5cd8a164b16688b0b212ec533562dbcb8cd19a5726eb60871627b66dce8ea108b0bd6218aa32aa28ee6b121e8ecb047c155a0be55d36c8a9ea9628ad15b8296ad12da337575953617db60f2812a596c5588c12d5aa93)
(k 8 13 0x8e8ad8294910556b3ccb648416ae9b32d8a2d6a485550a6c458914db3dab31060d955a55c56b2e0a0b1c5a2c5ed4622c45def2ecb66ce4ab8c96596b32eab3d2aa13daa8dbb4a4eca2fa19b81aaad2b1658356630502cc9b3f9f5aa5cd5a66a844d8b9aab17132459361973f95c6691a6f51c1562cbbd80adb2cc716322c56da4c32e7f21ca4a4b7d58b2c4766369162197619a8a8c766373abd1c26f5611d598752bb6f0623a9b5ac1629b2cd8a19ab318a9b56b6d9e4745ee3a03699acf8eded66d5a49351b71d0d24cb545ab44476aead965125ae9698ed5db6c549861e342d555588a4955ab3d0f65edb65a436daa9b0aab351633db6b103fb553615a5c99b8b655637bb28db372d50796aa6c3cac6af250635b6ad628adae4adb3cabb02996acd54337))
(br 155
(k 8 12 0x36449d5c53dec4d9573658a5ec49d5ebe5123ac39833078723b6918a4d4c5c3a4eca183bdc75b25c4354c521e0c3556662a4eae75093ab9356aa648e86289b67d5cee23ca912556a6c51b150a23aad315b2c908dbd95127e16c8ba8b567a2f62b702aba642b27956b166a2f75f1755f55a7532abd93d2f6ad3a9513159f652e218a75c18beb04c549866a3c45a959f5792a846695118262a4ee619b51316ca3048e97151b15b22855d52427e60d6542575652caa1146d9cbb14566ca32b75be965366ba1436552462b659b510c524ee735c3819b51b988d3142b59e9bb2a845f5a226d925459b4915b618529cc4da8d8ad9bd82b42a4decd50b0c5698aa30e6334ad11ec5618ad0eec5518ad09b3bb14878304dab5822cb1d1535d62a4c2858223a936284d926c156b3eaf05)
(k 8 12 0x4f415262a1e4a15ccb2869a26c56e4a83af86aa6c5c546c5aacfc2cc855cc42859b053697bd85ce3b31a88b33144bae6c19a8ad1665651a325376508d0b7736888f16d4684696ee6b326259ab58213f8b5944c8a316d537362a4c27c9360826d26c10ae39926c5568c514653ee2c9a68a8a9eadaa4c566a84a6854a9d8e285822e62da94a705b528c396c9753a4c5094a13ea5b084bae77161e9ea362b667f05)))
(br 155
(k 8 12 0xb9173571cc14257abaec62856a0ac113556b14e6364ad13d6c8aca34c5b2cfc5f60b575da4c22f0e315871825d8cd4588bc3846d540d2c146d16f6a1b2846a8ad50a146c1445e1c28446d55aa05dd951aa182dedb22b4c520a62ca42360a6a98b35abb0c27ad5568d50552ad164bac59a35456b1428aad628756a855ac59aa1b28d531529abb4c6a935568cd20a7d2e4304d349893364d6adbc8d51aa2cac182a346086acd73aad2a256469e764a18455a368acd5082b542414ee9f12ed310525db233542c30d32a2ab9dc5f46a4d8b73)
(k 8 12 0x4f42a66b0527a058b3456b55868b11a9c83168a61d94bddce6ac18c860cd4baae68304bdd58a26b9360a4e0a0d511a23e0ac15681aeaed5ab58a9301814ddee9a4f6285157bb9955abcd53d6a92924ba35dc4b89735ac59aa169d1c365aa0c1316da8d828d5062ab6d22b3650c3d66cb6d46c14afaaa0e64d6f25c976d58c839b35692360a83c189aab4b920abb0c59a9aa0dec564c316da5977ebb82a4c4d42cacd50c178249462c16d2324628c15597705469cee615b051525d847962d1047c151ac1568ad2358a931766a8b4b155a4f42c962ab66a85a73f)))))))
(br 130
(br 145
(br 148
(br 155
(k 7 11 0x10d1719aa92868a8a3535aaa8452552ad1762a29f65846a725245551b514fb2d42d90bbbd8a1a88aca930d54b24a4abe30f4954a6a183651554595349bd9550aab053e45b2caa8ab57865a3582bbab8235778d0853895746d56a2d10cb13ebbab813ec15d8335829f65d5efe5941776dbd8b0aec6696da8b2d3f57b885d6b69f64c0c19aeecc18cdcdb2d5b4fd5c598a15ddeeaac5)
(k 8 14 0x5157a51562b2d54aa97fc397f1bb3fd56f749139b08d3196c1813f8fdf8c53472acbcd97f1a36dbdcd4a895a182a8a3449b4da345aa858d54ad35c5daaa545aed915a54596c9152a895569b4693570aee74646ee314d1b6abb57aa86695b559c823542335b3550c1469a634dae18f9ab06fe2a28d11ad3aab468a2a269d542a59655cc311abb50b644355232c66ab5a6c9152a88aaa35a6d1a4d6c698cb548a1366aa155b6952c116baad44adb4da235d5512d32edaad1a65bc60a7c60b5d96c50add5d562fead0c1cdd5596d19a8d75fc6bafe66d7fade1e934f))
(br 108
(k 8 11 0x35c27ca8af2cba5b142eccb235421926ba86a235c64dbd4f13e32452a7d9611ba35dd2d8b611762aebb47596476be474a5b5ea3490a1bc815945b2f1a8d08d60d54658cb45d26be15f4b2b630696bb296d729a4a869045ac54d50d151a56d9acb8cce427eb65ed46214a8aa44f88b41a34a887d23427eb6a89645488d4593e85bda9cbd959ab97729559a8b157667c4368b1919ac513e464436329fabb0f5b0651f5a2868b155ebe8c8332858b7921a62d46062a373f8d5d9922ae9faad459737)
(br 103
(k 8 15 0x15515364a1a30ec7b2c6895f6ad25578ecc433555a4aaf370a5b163a196c564cb418b4bb08acb157f474a5b269e08ed458acb14dc58cbc389522ef75f1562b4c965d3c5d99246596155a215a28d92cb62d5e621a655d4b8cb267222c65d4c64dac545962ef4618acba9d5c11925acd1645d561ac68acd777b9bd942854518b4bb096d3151d3269e53cbb14ba79777f18771302ab9662c41e59753a5d566a053b36be33633610a72bcc15091964d56722ec4b552b31562ad4e3475f16b19162a965b2418d2696b653550d1aabd0cb4a965488c6ad8c857e0412a6b5dd5c56b2d52d129617ca11513cb2596c598dbc2ad9218150aacbbbd8555a28b5eeae2c4c36745daaa62b2c316e22db19aad5e6a1a6ad1d4a10a156b36735b)
(br 98
(k 8 13 0x3269e22427d4ec9b0d2c54d92171abc64c9508599a719079588a329cb16492d3047950b2e9f3117b3d8649554fa859609f5eec3575dcdc12b1d648bcb2c539a9475976109fa7847706b2b26c36da59610cd4cd566a23b6b29655d4b5d82cc5f6b2ef22952965ad6625b5f5da9c0c7cb5771dab8ccdde976d17631b4d31b2d6484f8c72bfabb9a972d1830d6b860a64b989f96aa45d952c98eb2e6215ea32cc436ae21a5b51b8db9aec2a54aaa8b9a7d7631a3ed7592cb9bd44aaaa666cf255ea2142c12f6abd45761822e3576aea29f659570ccd5522569e4ab8793054230d7abb0c33b99d2a663f525f5eb4c2a54a336da1839dacb2e6b5b)
(k 7 10 0x23ab326229c3eb2e3a5245ad973196b24556da468d534e3ad111da49553466a192a4d566ecd26e57c216f737539196b949063cb6bf312f73708ed7d1727e62cb648a68b58ed7cb485ac74c3572af3507dca8c25ecb29792cee78d46cdda2354d118da8eac5689f5ed5768a345e996305433915252d8d304bcaab5146822d62bd69cd6b6bb)))))
(br 165
(br 105
(k 8 14 0xc1314aa8a6c66821963276db3b165b510998e9496b849acaa4b445680da5f2d6d246a4c17f7e46af46350e2fc45a35b5d8135276d444608bb5c460d64c9b6d946ce8216289b28db2357a32464e6c86aee235b62cfc2555e4d99a609316497b2d4a2a62a923247662c90876d9354c746116bd4a8bbdec8caf2b52cb3f15a46a2341ad898af596d15d85eab4d11112d5413033f68d6c464c95688eabcbd68a542d36712a54d4e624659a2b4bcacf4117a11649d4ec21fc8b56cc5a2cb5886b89360cc42ed7a2ceaeaa55e464c1096a6c6bb3dfc235760de3b1764f4de8d26951770d73f5e8b3d04ce97a8891b3f49d6c29581bc97955519163819a852d9e8203b5891da9eac54d62c198b2d8b47)
(br 101
(br 163
(k 8 15 0xa8b6445d7636d1d23257a7db3832324d519c087f14d348ad45c67324c42fc65356082371aae86eb2e4c4756227d7773a883069f9bd449c95da0c65b22349882853e8ecc74a9ab048891a9acb452a2e6d8a94fd445466e5465b8305519c8b9b679a884f9fc2962e0cdb614ca54f99d825e4aeab29f0d9c2af3674c65b9362a4c116aac656257caf4b498d459226f0d2a35514286a7223683196c86345cdb15d334934f89f4c4aa36cf3511834fabc5e6e66d8cd5453e36c9f98cb58aa317958460efe6e476622ba26eab3703254e63548af15731b058b31bd8306f2d10c6ab662c59a8b995d62cdc111bce4c447177f9bc356133218a64efd0dc697dd5cc6a353)
(k 8 14 0x23acf2ec8ea9235d738cb64036db6f3672daafd6d260796ba3a93b9aa6c523216fafd25196cce4678acd6d5128d8b350d92ca27db3b8de42e3b3bce4d8a08d5d9ae8e9652bf511776f51b16c22e63251dc1b66932d15e5d8c91a2cf14a5455e6d835abd3ed9c1862849285b22b37f18b71a8a7c0c162d642b36d6c8236b252b058b5b05dd65b25641f6237162d453f9318a20db20d2cf2ec5db14d98b951165508bb29452aa6a2c52fa11ac1249655082357759a8b653f834985d8a93153f5908cb642a99ac5c1d945d849b14336caacb653e13f2d64d454620c306da62a7c475b208bd7b66da15a933358b652da3661a18aa50a962a4c0ad26314c6a7bf83f94e7d64d46a737))
(br 98
(k 8 13 0xa8a9c6c84fb66db3f141ad85f26a968489e4d92a6e28ca9c14aacb07269ad6e8e2ab8b2aa8cdcc23347b9f1c5d8b9b66ca2d373a8db446a2205d97edb9d2e389b98b9ada8dc9d6e7e2a251d5160a6c5e537872caa89511e8b2e75838b23a5d875544b2ecf165c44f89f3b867538aeb60562a486750244dec11dc9ea110d48a8e4b53f514de0c548488acee2fe5f18d762d42a77e75122a128f5153dce6e931426c8a1366a24b4b2829dbc9f2edb33fb68a1066a86e66cd452d2ca59547b9864b6421c7db9aeeda2ec244bb476e7511b3650a9b8a3347dacfd4e4b4508752870e5ce7e364c91b264dc65b651195099d96d1c22371a9846e0d365fd1913e88b1371b9d466ea3)
(k 8 11 0x16a49aa45181e5368328d92cf0a5498932a63b5a856956831425456a1839be2c0ae6e507275b60a4d9e034a3463a8cdc23d5219d1b3f28e28446cdea22b7b311e7f732da5fd062bf4728f3511b3fad82fcdc23d1b3fc18c14d4acd44a88c73728e56f673fb9a4d76d135e0a9cf8c751b994620ca8d4c51b3454546c96791961ca9a2d2d192147735dd45b26cc346a38328c2ef066888f556323348d2a4a6c6542d99f8a8b652d13f8c97f263ab69ea37313f6a88d2a5a22ca6ac657a9307d4343ec65765e8a115f46506bd2b59a5452d64a8c2e6b5a8d4e8ea7))))
(br 169
(br 109
(br 163
(k 7 11 0x1a665b249bb444fd664d85ced25cef2d19a9492cab8cdc1677b688494aab3668a964dcea2a71364dd0da8b643f84f94cb36093512628db33f0b29adec4f9664712532c5a24b3f2c8c19a96ee60fea313f51af49fb642a9665c55b53a4d2e26c671f43647d2a6e2a32ce6e5853526c92af5a6c5)
(k 8 12 0x126c12870f59067c389360a2492aea0a3cb95ca7c3b24bd997c39924355732e53deee35115539873bdd6ccdaf618a9318a14279c3d66ca326a2cf21a688c162939476f227c86dc6a214c2a48b4fb2c1469f65e0c4d952cf2ba2c2c94e69f5b0fa354a6a7bd8a72a4bf99351093127715553e2855164a3ac5c3b645ccc950a22143590939285edc71232ec1cdeb289028cae6fb9936c9b285071a9aab42b58365029a7d9a24d5aa119b11054ab526bdad8aab44161dfd6d51b68a89476d6496d8e93719a50a9c53dbc24f275baab15b33f))
(k 7 13 0x98a7226d82cf0bd9971d29a32e3ac523acf98d445995b6b89311149a6c24d376509149897122933d9114d89326daf5b62cfca4857b255a35c88acc525668b15a474ad64a6ca484ac74ad988ad4959a1fc33a2c1314c9b55a4c454a2cce9303f916ad98d5c5e66a2b6637b68b2d621356692633525579ecab95e88a6c2a4b1c9824ccea99a97b24ba5162649b58d17b92af428c33c99735fea31d98b2d8b47))
(br 163
(k 7 11 0x609ad5aa14fb1413e35abe8d1fda24dcaca858abb0bb50a4aabb264d6ea9f8cb27ea70f20ad2bf9365d1b459faeee68314292925ba982ab88d9f8c0cfee665c9705ce8ac1a088d9fc64b98fe25d8b350610835da36e65070215a86d053fb2d7f26930bb568cf0ad0d246aad76d124ac55e88f2822d246a3d76d115258535479654db1526d3)
(k 8 13 0x628c5a8d045d98b350bbbaaa2546ae18211b99bad5488d4415562a6ce78709f399352a4c55dd5d2609f39b145491aab85158d68a34c52e3574988d314e6bbb9826e1a1169f50b64ad2ea5570e5d55155d87398a8a3ca8d5d76177512a37111a88d56f6c561cdc156418a12ac8f20f061078d5b6e68d0299528f46b4d7624c24c10d068d093b4818473c2a4d1ed368aed5a15fc7e4c46aec2a4506aa8d5ddcc2f5b2935383553e5da84668bb4688d6c85da3d7a13ecd2f622c309756892a3d76468bb88b4c5eada2f4b8b52ad1aa221778d04facb8364eb35546a4d8b3f)))))
(br 134
(br 108
(br 145
(br 97
(k 7 12 0x94ae2bb11a2a337db88d42c972b16a46c7467aa204da6caeb62569f42ed6324459472bb792926494d45199b81527754cb61df26831428b19295a8ebecb09f8590b4b897152c94a91912bad976a92bea7c2d6ad7094a7d4225ca311d5a9548c92b469294756a43a884526ebb26f295785dd3e5ac5)
(br 101
(k 7 10 0x12b2162b456a36b29910b5a8acd552b46ca424ca8a656a55cd18635550b5f46c7410b56c74994184b58a41a654255485e549e8a5cf537c1c7452d1dc384591d18f45a8e1e574d137abca51a9f0af6283495946a9c1e4d2a318a9f0794b67a5969649c98a5a9ca5a8cbe13f550ca8d13243a549688757b1542c9)
(k 8 14 0x2565d53eb90ab90d4b5e92b0b94b91abd638389acc3b3e4b696834fab44b4a4ab4c7106af5e852d4f5ecc5294fa4c252cd568abca57218d296282bd1b2b2be4a616ad678972568ca168323a1175f95a9c458a908b95a0c959061d48b35a36be171146ca8b8c92b19e6b10aa5a0e16ad0f2476161e48d95b157a15f9ea6f2b0f2a4c2c3170e5795f15b0b96d2d92a30c94a94d4b56a106af29daa4dc26fab46a2c29d1aafbd846ae41aca746a7c4187d468a5cad72d5a8845a0c18331b56b37f5dc35efe1d8b915f7f17a8b41cc4293732eea29168396d5c20c4fd2e634f145b796f2fcae165bc35506356ff4b045d957a648b96ad3c5fd4f27d7a08bbfa0cc96acc42157a29c42ae5ab378c88d0b946b542e4ada1ca7159584e66b4684f50a7c12b31ba84a94bb8cc65a4dca757b258abb)))
(br 133
(br 150
(k 8 13 0xb3d957b4519b57e560de4b8bd1bc9795a8f2662ce1dac5ad5fd192be1dbc4d89f658d1d7f1793618731aa591bd571775d99625cc6a7d860992f52b915fc88b2d2793b9d1c5c84ab259609b4ad6403f4aa6eb39b5d9260be12a6f65b24a3abe57d7b2b0aca65293792e06f65b26be16f4cd64b392f4795e4c94856d7d7a2dac50aa9bd1a57eda256b2cb64e0d462be98959b3864977a3b0a5460d5f64db42551a26622948b5314af8774ca5592cb1061834ad66562f68eb961cfc2b46a97b6706156b6d761765feab591364f8d55dae70618a7113e9505f5d8d52f55a6bdcd26514b917264a6c17164b16da16d62b26b3830ad5e89885e97edac564e8d474b)
(k 8 12 0x30e2a665c768a1877b2e793a3cac6894d65cfca997a60836a754fc74bd35662043aef068324c5ea8e7f4b15930f532f6ba95f47958a30bb4a8aca5532cb9f82fe75baa7230d7395d1c4185a84aaa4b54db2d8609b32f2a950c5a6d2a4182765e1d473faf8c106088357a6ea62bd473110609b4ab15473fa5b24356e21ab73a685cd7bb2a8abd2e661b568e5341837b61d1e7255428ebe0a928ebe952aaadbeb2449986d5161a385ea8f065b42f64bafd1d5561d367f19))
(br 149
(br 150
(k 7 10 0x28a98b16e251edebb15ecb15a2e57618c4fa659616a5cd442e53611a7f53d7ca8846d96dabb2225b592cbc1a0c314afa36ca3145b51a62450d95b75f648a8d1446a54c511abd2966255fa393f155596db4bb7b26b260c46b2c594c514696db88a8c5ad37a896f18a60edb3fac822b14b7d468e3545c56a35d3707764b2d464531ebec3)
(k 8 12 0x444d50cb378a742c745ce3a54ebe7f2ce4a465c76a2216da8d1aa2354657ea62647504346932cb61a6c304a6d45b65346dd7c136b96d93351418bd2daafb0e4443a97128c76a2db51d2c2b26fc189532d862ce60e7e9bb685bf0ea3146af1832ba6365dec265836596fa99592a76f51db6962842b4ea7930429ca34a953153378c6a3b389fa8d42cb142137975ec21af6a91963153d2852aa39f982c3afb24b6aa22a2b58c683b983eab25667ea8e0d4664c9f0b6d5433c46d552a628cf261652ae0462d6542c965850dd45ad44566a3732da5c4b8d4c5ae0ea34b11a52d7354ea254c3035328a8d8b876d86aa8428e52b51295088ea14a8a6d6acb147a899211e42b35515a9530c0d6e538750b158737))
(k 8 12 0x15113311284c1c648c84aa7c2ed1aafa333fc196d314830b6a36aa1533f0fac14a8af6298ea615e59c8ca7e5b472aa5551a136634a8870f243e34b2cb58a4f4875acfd46c92be10661d7d928caa63273d0d58c849b048ed456b3108cb567a356aa1ab19b99935ccaf8d58ce8d262be8cb24bd51cb696334732ec446a250aae931420bebb499475c4e77316a177516289f285721cc8bc38a3976c528e0eb2950ae6f6c312d62a320d58c94724d8b710594bec551af6e64645d9115ad442232db6a32566a2932325670e4656d96aa2a3c1d2ca39755446095bbdd7d1a304b92bead172d51513a8509473adec6ad46e212757afad5365646699cac94375304b8a8f5162d4e6edb))))
(br 104
(br 133
(br 145
(k 7 11 0xb2a2f0e5bd87a98b2aac2af0e7911923387b2a2cd3af85954a6ad4c32e568ed7ea214ea1085b2ad2bd08b5ddbe9e2dbb5354a688e9a4c95785ae545cb557b81a5cc415e75aa842ae4c9b297f2af5515d1558ea5856b3d0b6546857b4d8a08722493a8c74a695a949d465a34c95a8731822b6af55f125515794b6e157ade24ca325335d0ea636522bcd3208c143ab54b41)
(k 8 12 0x65c64abadf410cb2bd6164854727591776fa0cac558b53c95e2ab871935f95856aec555925654d8c9112b66b2b696ab9f85ddfcbd2bc2d53e2edb74106dc65762be962bc5ad4683470af648a8c956f15787a0caee6830aba081c45f282cbb3aacaaa8f5b9f9812caaf947adcfc2985aaaeb741a58cb06141dbc15ea8a0efe476db4b2de6d93e14aa109a53506b52ae9741b9a4c2df3952893628a594b41a9ccb2e657e7e20c4c6fea7a5a4d6a51caf2bea708353aeadb64d4c5e96d6294d0932f63aa6dcd4a0a16db14558936dad4444ea3fa9ea5a08acab41d76abcad457e225795a98a96722ec2b4eaaf0af3e939554af2b526bd15b57a622529356a9449865294569d4be0aa359c4b94785ac44de1bc35a1c11ec9556cf83db86b0eab9126cb059222359d6726486f30a5f56d6f361d45c90eb55daae7ed3))
(br 145
(k 8 12 0xc4af6abcdc6086ae25521163553f7f2e445a363269d04142ab468a0d5c988999ba4c46506af6ad445799a15f2ba88c1142af142324a1579836511a6ad457614da08a12becac92f5a6c50b2d46de23a6b2eccb050d3d5a62d945be562d4c58ed4662605575445988b15eab2eef62ac8e9bc5da16af659b88ea2d2b2a255f3e2d4f235aac2ae57d6d525e56528456daaaf8c96555ea2bb026de5522d632152a512b42a36a2cba0b3cb699634cc3d942da8d2a6decbad8d35469e1a755155214c7cfaef5bab9512fe4acab34f0e546f7650de5974632cbb42d5e6f29)
(k 8 13 0x50542c5232830c9d06be516329305da34a3b1557498418c5c6a8ebbb98c5088ddeaa2b4ab2cabdc6aeda737165468b33055b62813373a0a6ec5a38649ecb2ab73769d4cb2919052a446933d7c8ee0d536589ba4c504aca82326cb9bad8c95fd1d9bb4d8a0b2c657a93046a86a22e71954431cdd26db11db2855d05510adc68db659fb4d774b26e6482851b511429b8af64b157633cafaa2a732c17b931ccc7a9e522a39367aac9b89fa36da4dea2bb15e324d5ad89fa36da2d4aba8dcd0608d53b3c57d4b538e6c50b53259367b2ea619e94d7d5118e54529429561fcac82ab1c8546d4467aa5434119e51d8a2ac86594c5151c1b26cf379115452918a3554e9709946952a142cdd672b)))
(br 102
(br 133
(br 159
(k 7 12 0x1022155a2ca3267aad358851723595b4b53aad5308e89cdf6234b5a82b38bc9d1c5654757f46c9cae5a2f63225420ceab9055106afac8a5e8c63a9783968b554a9d92a32aa2be320c955a5483969831065ec65964658ac3064a04ea23a48aad9612ac912964a24648c99695b4a55e7556854c748ea958ad3)
(br 163
(k 6 9 0x64cac55aef2d027db7572ce5553e6dd2e5a8354c52d5e17c41cad4b9695552ea64ad512ce2af169594b539972dc9a8c27b5d0bf935be5a6584ccb58ac3)
(k 8 14 0x1552b3572e215d57a7efe25a265978925b6baf851dfc14cd3b2815aabd198c8b968a71fd975fc9869a5a5adbb68f1e6322c19371968ab65b1c605420bf695ed3c2ca9fbfd6c474d5625525c99353c3cf42bd9225b672be4b55f6182bee35b57e479f19214e61dacc189532d875f96815ac996aa35f17264d4c193652cb29c0d6e47879e82b2c3b5cb40a14cd66df23a2cac192a8a9db65448ba98a8b1cc3a7c28702b2a2e461f4a8aa5462b4324a550a222a4b95ea5c5ea22ab05ca0ea6af6981ada357a8c0faaf5ad4c0d64488b54f0e975e832702b55c8c928464d5d5ad39c8bfa7c5554edb1672b29f55dcc3258e063b8e1cd0a7b7f4f8ad555172315aaa88327ab2ae45570ebfa9d92a30d5648b3b255a116ab6bb4e5b4b)))
(k 8 15 0x4dd6654cac27d662d5522aa584ad52d2456cdda7231190a3a58145aa51d2e3260c9bd4ea3476d8b327b831671d54c13e859b9475972647565c1937a9859b551d1660d5aca85b6172b355d1ce35112d59aa6562f7492a4658a1458a1146c99691da88a332d52324d58ccf646a7047ab5a611e56841a84a959b4ea62cc59888cdce3510b5598b355aa6564ac8caac458aec7556b92b64def6958969a5190c650b4d56ad2562336b2a32b23269ab542474ad54ace46cf0a59684a66e96cad6656c099cbc466e96cad8612229d33114644ccb5b609fb89454b403be36a3112c8b2ca50b3795b0c2a294c8d3e2472952b2c615599b89b9cd82151565332b96b6d424ad2313254c740859bb0e565c51d0859ba972b6dc456a2a656a3b3718623aa952c8da6c5))
(br 133
(br 159
(k 7 11 0xa9142131a3a3b3d54a4c18f595086d52aadd655215bc0d942bd06add65927529627b4ba995b698bd169af89b236b32d6182b32d2d95e8112d41b0c88852eca9557b4d76b91194995b57c13d722cb31307594acb46481dd9359c6a8f196185b2ec5792e2b2955d95b8d2d31d69b14649764645aa6d0e49888b26a6a7)
(br 149
(k 6 10 0x1735795f888af9eb24c38b92bca1a88baaf422f0f659ec8c57ee61735f918538b931e4661e1c61d87670c7918b96185cb0f3f5f9e85da0c2f3a3af95f107c310773b7b0e8f2d)
(k 8 13 0x6346baa35723a476a24748eaff7ba4820e3a8b1498eb4ea628445af4b9850a2f4635dbe9f3106b95b8d476be029e3c64e8e5b5fc98af30c8ea2f0f3d2d2bc88b34cb92845f54d919772e3870a69a5077fa9abf025f4d30d38ed469220c5aa4c2ed7259ca162b4ee615ec917d53aa2db24c41af236d72063bbb0eaf64d4c63aa25fd5e31d76264a72e51723152648911c464a558a2ec259533fa5d72d39e8549ae132db2e3675caec648b9075acdfd760ad5caec5a949143c7bbabea76de0c4a94e2e359b9a4c14e0ea9541dfd762ed8e0835caec5cab5172319217d2695ebb5c95952483324a9176b956b4e5b4b057a0c93b98a9abd9217b61d9462aca2e6a257dce3246422f26c354e7a25c4a94f4b0e60a96b9655c5734b418b96ddcc1d572093c9d7c1768fc9dcece20d93357a312f8b327736db0e5b47)))
(br 145
(k 8 12 0x172a882ad7d532b11db5951069afaa6576f06bb5826ea1a8e5d6f958a0e34a895eaccaeb618256a3b6b0a7a8842ae51b2b598509ac98a7b1d0afb28a10eaafadb25a6c5057a86561172b5c857cad5a142ad698508dead0a98ea2c57c4f6bf6f9685ed0ab9b2cad66cf34253d418c842ae415e4dd95eaae4ea50726c5b28aacdc15e752082e5171941d06b62b6af193a7cb42bd92c50b356d525cb4c4c9525cc667a5653119e23532c10cf968fe5cd57578af5398a29e5a6ae836baa44ae96578b56842aeb38ea568342ae6a2bb)
(br 149
(k 8 11 0xc3cf45ad44ba8b5a8d4c4c972a88afcb552172852343aa5aa9a3accbd8af5493708b5e6bf2d5c95f0eaa90a3cb552b5152183b7cb6be5ac54e836f28296d7cc9cdea2a159b3ca08c94f8c919273a982d8f26085056521e1d0ab9222579475c828e4b5ce4e5a97598acaf696a5c39a5a30f519ba8426d119fa5a0eb474dc1d6b35b57b2586c513752c59d45720b3a8aa42e4a9a8a56b22e2a0838936b988d4459906a95a85792d2bc9695f3761b1592bb)
(k 8 11 0xaf95bb89ec508ad9d5928e8488a13c9d6e29b052d948307720cf2b92a55acf3364984dabec9adcfc9e88b18c21e2215b8d57cfd7215f3369badb251d0adb2a3a505652b71abb0ace351d1199ee54ea4757a5ec4d926c1d4ee33762d2c5c6a65469618334d73511115cd6d765441d571b2aa2d30d34d94e1437130527531862f6c315a2f576d3c694b30c33b42a9b4ee35b628a7137619194dd26c517396a321598ccb54e17aa718250b15274b09bae6a20939ba84c962d4e8edb)))))))
(br 136
(br 106
(br 105
(k 7 12 0x525622ed533d23a24a75a3d4c4f434cb4ea2171d096a7a8b4da1626e9b45c59af6a7475889ed2d374741e6f22a48b9ed1d9e09ecb67f0b0870ea8f9fc4c96a7a3e827f5143aa51f4b5dae41ce5a2c457a463a166bb4b51d058525b2cb5766d23a476f6b2a45724f40ea9758b6d92474a3a5a5863a1923d9e91c284d48755d993919e97552c5)
(br 133
(k 7 11 0x5e66ad128e36d733d13d23ad1bc9b3552be2ba12b518ed7e922bf4906357d1a2be958ed567e097a9b5214e956a4c7831223edc413771a980f5377189d2c0cea76d841a9c4892eaea6ea62ea9fa6c1faee275f9eb241925ce1ed6af85ddcc628b95eb0e8e5545855589a849e92b4f4afd862661ae45c4bd618ac8a5aab6456656a12aac989b167e27ab914f7324c6494211ebb5c8bb284c962c4e972d)
(br 137
(k 8 12 0x5da57793125395f5ccf4aa8bb5c84dcaccb8eabb62b645ea5a2572d67895d2c33f0e2e6bf75062b7aa9c48a90aab9afcb419e5edc54e4aebe9a8dea4461ae58b379ea84689355c8b9173352a59e1766782ecc3caebab3afae4a5abed4b12a99e82eebeb96cad40959f9b6a75d8bb12aa74d8d90952854e11e50a9ebf3d5489b95b9fd551d155b2cb445c2ee97712285dcdcbe26c1ed2abbaf86cd7caf2af2dcbcf58ac9)
(k 8 12 0xc31555a8c364cfc2ef0660d2622e5eb15873716a27aa7315925ec6c98b711923033faad7c14e7aadaf66f530a75aa6e27cbb13d9a850e0ea25ccd93021f4a1c1cf67ea7418a134429e5ac517a688972858b3749d2c62995172d9418d909f648e6c508fa8906a7a98c52345485ad7c2968f5cd4706835d8d90a1a8b3c5c97b4b52e4b54226f3d12a5c85dcde7b7164b158615f5d99e2a33d50d040693aaa49b5891d24ab962854a149f8b9a8aec54b3d6a11a54cf43a936b12f6cf50cdc9e89faaa92d1c2357254846ae4a9c1cf6be0eab133c2a563871624dd764dd9f93a88acabe4fae427d729762cb5672b))))
(br 104
(br 142
(k 7 11 0x2d42a8aacfd6ac90b395862adeb589b3c2f5b636c659772b1ae62af3135ab6417acb5896155462ac25ed3f566aad3a585d82c4e6ab2eee60ea52aacb559d7c2d566c595d1c5d52bb9867692aacfd731735554a93a596729e24ece4ad4f15649d9ef34113f3a97d20c4fefaa73c865d04419973f6cd556a555494e495906a98c589d0460d060bbafe26273f6489ca6b4b1559aa834707915747aacfda70b)
(k 8 13 0x1552ec56e829b9ae2f4b55dc4c35c2a5b6bbada5226f4ba3b4c6d9564fcadce4c56989cd2c51d8ad3a2b340fa9f6d942032a969aa9699470f21e5270b1292edb689cdc42e5251c5e6b6aac2c4694b29309471062a8b93ac2cf2d35e8b9c2c94a8f3701574bbcd6e163150b6b8143b1a5ac4b9ad30ba3b4d9a4dd5303ea4eb624c836584797a629634769d2c6b9299c93f5dc4ca3ab651ee657682594c517634c5ed6e8e56e7379a582f2bdc09e6ab0b5acd44ac6da264de5623592c5b282f596b126e07355977732b254acebe16ab362cae8e2ac62906bb17a5d8b99cc1ce6e9362b6c5358a5a862aed93130db2f576324bb2ab3727ea3d4c6b9771362b4eb62a741172aa8a5a0d1c64854d345296a8da0cae1725))
(br 98
(br 100
(k 8 11 0x21741053753b1a8a6e2bd51a0db457aa2214d79fd54294af17d4616da8cdc8ea7f4b0c39fd4db64dc52e1cc30a5b2eceaf30636ea656d414dd87519587d65c5967e55752491659f97c8e852dd599057eeaa54aea4b207aa536d135189cf417eda474a88bf6d6589ba3a2a3b12a397b6a8c32d6db387d22561a8b0e561960bf4bb6a8c2aacb9fa8ec3858a8965a92ca124a7a965f5454b3d146475b62e224a952b552966a48210ea91416c54a952c8a3294bd44db6272d)
(br 90
(k 7 10 0x1731d4b4ea66c2c59e5a4b426c6fb3d567e2ab2d35d1d8988ed541be172d1558e88e9449996d4430a999e96196b3656c30cda69554dc2bf1352ea2bb19a266a32b9e95522651493a5aec534a244cea1d5725854b66cae5a504146973d051d2cbe21ea244c136895e52626f07373ad563adb)
(k 8 11 0x51a7c4d83eaed46db0cb51ac260c57f26c1b2eaa1b4af08ed57222cf1db6a8e96334619464f0a34f94b5fc9f55a3c2c2ed4a5bcb2e2c27cdb9b93caaabe53752c5e1c296dbc197a25587afdb5465b451e1cce8ac535969b915872b13757cc714edb146bd8e89b30cdb1d49903fa9db75f2f65626c6da9c579b67522e4a98e6dd4577132b666861cac2bd7b1d8995127c4fd142e33d5167e60c75b627c8ea8c2d6a3ade7361caca58952e36daa8c328e570b1b6bc9ae594c336e5629ebd11da5a4c95b0cdbc38db1b71d35c1934de0d979ba972bb6c4e5a97)))
(k 8 12 0x11335c4fd67898b3c4d2ba8864e4c3ecac0fb95516cf3f0c3a3b5e16b514a5e8bd5183257a19a1dd7c41877515a9f5b616d57d1ebd0c92ed1e546aa950bd9689b648bd5448e85edf551aad7d6a7d898c305dd7d6a50495cb553136b8a3a56cd1866b896c5cfa2aa7d2a4950fb371530db8ee55553ed2ea21ae9512a224b3a26c92c5524accd6d9f6beb565cf45e8a52f3138e82db0b5ea54a8a2612bbcc7616a514a14a3a97b2b13f0bb9852c2d864ac544870c61fd175f52c76268d968afcf48995f2df0ba092b1b5b8d2c67d7e7b1d2564acdb519671d4cf36e2636c47875519872b12b36ef29ec4ea21464fd9c51ceb2b85cb56ab9))))
(br 145
(k 7 12 0xbb2e2b2d2c6b9710adb8d94f3872e25ad5bbeabc518359393ed95764c57256ca5d545c696604b14e45d8f371d5b0f6556a2c1768d17fa68adabca15451a9fa08755e941061dc4f2bd0fa57b267ac53165aaaa4e54da28c3155beac4bd186c99eb3452e8a52eaa85955618a6cc41068d24c469068bba845a348357ab4144699e80d66946cf6f229a5edfe626842f51683aaa9c9e8f20af1ae8a4f46b1576d5)
(br 137
(br 150
(k 8 12 0x4d84b16d189644ca356833fd9d5abd0b3ab68a2b572d5b2d2cb5a7e2ec65b26ae5dc5bc15abd3fd9d7635c3127f5e8c49fd62adc6d941267f568c5648b96adc697170d7b086d88f4adb422d8750d143a917a114228aa12a92b9956852ecaadb8842c8956d14aadc46b85da9cd7b0836f274f4dcb6999626cf4b56d957a29ccd0a3b2ab4668adb2ad4568ad98b159216aa7066b6d4ec90db22d4e5c4a7a97655caec64e9e678b8d2c53f2645b6d4e066cc5c9d969f454c4b8a62b95dab5ab5f)
(k 8 11 0x17bbe8a11b6bda9f2b3f5045e81428bab5b68da08add0457d1a5058abb09fdf6be4deca0a7a873b7f11a31d438d08d19ea1c6d6e82ad6ad142ae30ee2c56497d30e55d4b9cd957a2cabb6a95527ea8a622b59ac9176a58bb35cb2ab51652c1af6556a2f0e2b461dc42271ab8e267ebd04fdb6a764822db6a719e30f4f16b3f6da6d5a255752e2becfc468aaa35068b5db56be0bac918d3141e59e52c79b89570218abb5cb56833d))
(br 133
(k 8 12 0x5957f2cadb0b96a97b675dcb41ab9d165355556dab65b830b3af42b5061fd2b4d9686a825d5abdb2cb72693032747711a3b685b59ead5ed9415ba35ed365aa3131a68d54e446d068a6754d0a2aeecf4b12e0bbb8dfe9625c5fd934b51e4c68ebe2becb2cea4ae6d6c319252d7a1636f32235456af5074b11ec3b38314bd5fd274b4f8cb09320d776f0b941d2db77396d1c28c0b596c32f45d8a3ae586d5a68a314d62b0e8a5356d176658cba3a4c2f432f2662706c9af85ee0e9aa328e51c4b336be59c64aab5fc186aae4b88b95169ac5b5b0e5b3f)
(k 8 13 0x4dc27ebd9e839aab3d6a82ec9fab68a4feaad5b9a0c27f555689f845d1b41c9d158a15f9ea8b3f6aa4c1879eb557228e9ecdca2a7b3f62b0c4c592172a2d94516ca93588b113151b256a26296b258a27f732aab1668aab345556a29d9ac927a16d56d565abd0a8d1e5aa692dbc856d1eaad51955569a4fc796a85697a29cb96ad1c5a85ca85aa98aab4d96dcc0fa5ecf58a5cc5955ab116556af65a4dc5556a4fa9c9fab5aa931164f58a5c4235899fd359a5942d68e0ea2aa8aad15a35b2af42d4c5b8acac93464fc18a7fb2d1ee74d96a8db74b))))))))))
(br 150
(br 124
(br 165
(br 159
(k 8 12 0x2e549293014c45e96f558376aacb3270615f5ce87650bd202c9a1e0f6237455c0531c6a8c6e8d3b884daac608b169dc60234e62b50bb3a94946898a6ebe2f4c1a1b645059257cab608c14c54116dafa82955a94317a4fc2d5f6c86c84b081c0e0d927513912c50e0d92ab16a2d662bd51c342f6aa6a855702c1c1a023566a15fbac342c5960b93add592dd14d476aabd518c140434d5609731405922857aa3080aad826a9e45d8fa136c9057a3edac1baac56b19)
(br 79
(br 100
(k 8 13 0x42d0a54a1aad1655561679202889521aa2b8c8b8aff838586a91b6d0d515c6460e474312a2026352c2eae6d0851aa529e42c9721e51a95c396d4644ed4a4ac2ece12b199b8a5063529aa790c6659369523a9d831a9617670c1d0e3a58e3337cf846db42ad8391d0c4443c98d4a18c6b4ac2ca4c66ae7f0f20abd0f06694a8a1c742eec719428a1a16bd4ed4aa30ad3f8ad4444457b0d4a854a1a876a8830823098c4390b5ec4460d0e5ec754ad92a226caba18ab9196d86858d8e32b5)
(k 8 11 0x9b11a5a84a9fc44a92388d94aa34b56aaec5683696b190fe36c45aab9054c8d5a21b6d14b516c850abc9aab414735464da464f2b121aa96eb2c3567a13d55e63234442d73b9ea8e8db6858b071d0ad2aa30aadb8de49c962b8e0eaf23a186cb7531284a497160e86272b8cf4b5cc70e2d6b116a6cdc6ff230b5a95750b69e6d7556ec46160f3472e41e4fe518790da7158a22dd038d14da4c4a13fb5c988795142368e6d1727f888b550b5632bd))
(br 179
(br 133
(k 7 11 0x20264ac441992b935467d4623851aaa751524e9b283c88ab44af420d722aca364851542c12e5aa12cc6b22b29fc09e4b518d73f88c554d749955518f423d561928f519c57a12aab172a31015188c4ddd56b190ab608af8ea7f04b3aa8c478445067928cfeab648438870f27fafacaab0964384b3f836506872787f3ba8d7b0d)
(k 8 12 0x1652c6dd2cb5f1825eb5c6495f5ac042f6722ad5f64c345181fc63bee7d563646463280e7ecaa8c74678cf12d5e2545cdc5ba24ca31452aaa36992d7a0d93299e9b1314dd7cb5d44af9a367cd63a1957111abd545350c919243b2d3617a65e6d475f869650b9305ab3526a17aafcd8bd49a8c6a982604bf8a1419ba4b5ed148086617aa32584b0ed26146bd86ad63347019d1b6d13d64d7d7a1466cdb5356e901146c918251cb9678a2d1d5e2ae795db542c5ba59423d49795947a4f5793236538af48092a32546202a32f3c311965baad6333b))
(br 209
(br 69
(k 8 12 0x17169e25354745ea028ec64bc8b8de67a10ed598a3a2f5314d46097b6d868b6cd42bdaa5e9795b535354db571ba2edaa10e5892d7b450f2a38cd1c4e57a145a3af6621825cb542bca3a39aebd8c96d0d7afd243044a6c8fe23d9f51af61b0b2169a8a4b055636454dc43fa6b8d65857e7a98af6724c63a3045e66a1aa60e34a4a6357699b46a982046a955ac1c68568f33159456de6ae7f027a8398a9487afb657723)
(k 8 12 0xf31934c69a4cc1919b5a6c28d9280867b74b5b245eb5e333b2e233c51b24d78c9791473d0d52d53651c66be1461f4a6a856b19bfc2c12d5e24c2ff814992da6106a52629365c8c4646a97a1767f64c8e625d42e633573646cd162228b4f14a47e2c57c56dfd3d9187d8cde4568a3d157a48d1d529ab310b6dbc60dfd76858a2af4c9a3c350e2ac325568f2e217b4788843aec2eedb4715f0b60c352a23365192366eb310c98898232d8d3f96d19347ab90b6cc34f263))
(k 7 12 0xd54053535e69c33d362dabb91ebede1e523c3867e1e6e254698d5295364d48755b0455af73e7f0f22aca55c9751e4a55ea8c589aa2d65dac45d94936a8453c7ea1aa57a4654f48c51d762f5af0d60d14578af5e96d2a2afc8d76d9)))))
(br 157
(br 158
(br 177
(k 6 8 0x28ebebd11a858cbaf8970b339d7daa2ae68d6751c2dbb110c7b5d794686be3cb3af83253ed785c946484959c2d6973fdc5aa2c44fe7caf9719b9ac9bd1d7b19)
(k 8 12 0x26f4726f7f17f70c8648ce76b1925e8d22bac94ed9c3c851d9cb3a38dd8098f0c617a4bc7911b39144c6cec79e59216280c94c79672356d7c8baba1b359576da13e192978ba46d5a886d2e25557a7f17b458c8aeb6492da45881b5636992a236d31a27e2351a78596b2ae827d7a8d88db4146bd4f8bd94c2c62531ac901aac66ce1ccbb1778f1658ca236717a1cc0f27f46aedaab3afe1c88a826484b8b121556b92828bb255a262c90bbaf8b31933121e8c2e6a2a08a12e6238d2d6545318c825eeb1954439d7e22856a98d0b2a16333115f2ac86c68b5c655f42c44af9559b89f06dc7b5d56b15e86262ea9055e153e1dc9fc7acf0b28e2b234a3d9232cc980c65bb57))
(br 88
(br 90
(k 7 12 0xa183ab051f6d095126da9ca4a551b33105365982a5272494aaa72929570258d43173aaa9e192398d95dd567e8fb68a348c466ab872339509fd3c5c4e755c3ac76d3e88594c80b054b8320209b6ea636d8b8dd0fb01155c490a405838f8cd9c4e5ba5b4bcd7c55cee4fc2e4a3263375)
(k 8 12 0x11ac1146c90da21427485a1493572166d28d9226c468da26cfb6904b3887346d5d8245db2ad183368cf5190b0f23887988c65421576ba7c2176933cfc2b6d235eae55c57ab232bb10ea3558a2c645e68a23317acc9451e4a364a356db4558cb1b4d9b19762da9fb2d475546af42bc4faa427cfa1579f4788cabe55e7d0ea35e89b066a315e5181be52a327d9c9c8a9809dc54c5d9e2024faa4af2165789f54d8c4655e7308ca16594f95715711b38558de8126e7ea36587509d558a924d5c42cea2eb6d6352a6d053c3ae24452ad90c1e3d6726eaa8c87792a8d92dd))
(br 81
(k 8 12 0x1376d069215932519667992dd2da1e49d1fe3224b79afaf42be7f64821556b92824fe625b62ec9568ab3648ca8232c1d64aad062b998b256a0a9af84e9969f85c944fd93196e8a10bcaa50b92cc4afa8e1dc9f85c457b75101445920d680a2ec9568466a20a5aa91f2580b256a192771372ad969f080c65933f6e88524a27e32dd232a12da8589d22e758cc457b830af956dd659722857a0abab864a6f0f6d8b865cc452ae465936324b91924faf616dd88858e02c92022e592dd0b9649116eaf63367)
(k 8 11 0x51c5955a7324a2cabd8cd8c508b2c657a2f5ba5b056a6d760eabd3571acf955b19fc2be42c959208642c957a26e226db192cb256a8ad19eaf09f8caf5bb57222374ea6ab6463c4650abd374b657ce65e4c797a6e96c57d5a7315f6a95abbab9792e62eef325556c62ac55f0c2b466af9cc2bcab6e96c29576579790c96eeac6e96cbb55d5c8ca868588e2bcdf63b3a1c31b57a0a3205eb66aba18894f55c52911b6d57062e32533e556af11a392528719b291958d9f232928a1306ab452aad92321838d4d4a38e6ddb684317a8592d5eb2644b8a836d2ae55f0658e8f111920f24ec44b2b057a5155f0c1c683a97679b296daa15e59b044071ac1e3c306cb755ac66ce95))))
(br 145
(br 158
(k 8 11 0x554b4969d5aacaadac283abb6aa217a196ad2ed0e8b176b3b786ca7c22f5627c56a2f168735634d6bc7951658ad0ad6593eb5d54634fe545b2bb4593f274f0bb32db2a887f2a4649766931739b883c9fc3f8d9514e371079d1971a2cc43246a9471a9cd44a288b3688b6cac70e2ec989bb32c8b1dee3a31926b89891ebb2788745e3c3255665971162d7285315dc5f26514599fca2b62b12aa9cd44658c9196bd9caab3107f10e3fb2c45c2f460e36549555c58cea557551555b5dc73f5f)
(k 8 13 0x2d75515518f6ed0ee35f1251676fa0d3c307c1609491435095560d16e224aa4e5683573165d8abcf945c99492939f364aad152a52432cee5451b9f5a4a4b64f217a6121ca4a35692a2afb669e1a38baec5de6c4fc2c5ae9e304859289f2e2166bb60e0e92950b660d515d9352ef36526d627e1679abd64143552ab31a284e51d1b4d9cfd27062ab45ac885ad6c1e7c8596636430db39145dbe8621c4d5769f1315e6eaac94511ad927a2c365915650e59dbc8e8afd251a54e1e9e22e94d254f2e4a19b1a4db4a4a87312e2116bd4f869af5ae18492a3577451ba4c57a2e442e869cdb531249316ce44a194a5c8529729fa7e0c9a9b22179d5e5ba28b6b5ed66aeb1))
(br 161
(br 133
(k 7 10 0x50af425ec63236d2daabab9554fc80dd6beb109fb0dba1635757d7b3d0c36e96a16a6ed8c5bcd96d35c61c06be2aead35c5196a6ec0557670b1618a36484ad9c619733d6a85250a6ed9cafcf4af956b15e9010ab80e3c0deb980dd46796764a8c214c1c785a58345baac56b19098b06bd2e298b06c951885374c10dd5e852b7592a328e2db715059295b3842af42629b53b267b0d)
(k 8 11 0x5ccf46467abd13edd05add6be376ce0b5bad7c64a8f67cf864b74c1aeab5c5a6c1474d648d7554306cb5f5357a40457e037527e3253ea32c56aab147cf95f51440556b5ba9459e84f57b450c14dad5636b28e2f67a4f427ece2567a6bb58619933d0d914ec99edac3254628ca3d9f3f9b4d869d5c60993ab2ca4e4c9b3a544e5a64a57a4fd6564a8c64cf5570d1a66c869a8eea0da6cac4a2975365626bb597560c519b23768b670a3c18d353c6cdbeeb8b16a514d91b36f58dad360431dead4503089fb4e03755aa544e8ddba89fdd56ab1175b793e193832eac1e2e7e0ff9f10112c295925ea1c6484b43a7f3fabb3a8d571d))
(br 133
(k 8 12 0x15e69dcca2945afe4c17ad3b58afdaf273d1621a6bd145cfe8e7a2f4ac8c31a6bd9ee8ec68b0734f4579495672ecdd8d064b8bd193293634add464d51b8d66e69f08769ae657c5189318d1ed35af3e24cd88872f49ea30b609e755185e95aa34391f5f08fafdac2c4de30d1e4f91143dcf26222bd06f20d861ec6b0f2a69bc13c174a8bd43a0d3f730bd2785897a8751b4ec7673065ad63588b6ab4126dd659830113e407161dec6a3b38285965c586dd28a515422e54558af67a17564c04baa8a4d54538ac42cf63a2885aaaf49e850d5d454ab54aa90120375b39632c77514280e0d462db8315f6496d60dd562b58c855b24326da506b2304a3ac741b3a54649020cb324de4fd9d6a2d481b183ab245e95564a8706a3146c896b98cf61b3f)
(br 101
(k 8 12 0x2a449b4c546e66989c436ea30d5208f598c85167b6b1b27b0dd30c21b85dddae7ba3af83050ea52f250af5a68b0de515522b2838c88d2a4434a3acc66e69f2f234eaa17133dba5557b59126466d73d145ac8588d7792867bcb458a95445ec653f3717a94812cee3d83f52a9c58ad6519bebe374afe2c7d10620ca7afc35524f4c595eafac415e95306935889351c746497b0d698c130628cafac6eab504f5881d4da49716b135a1add1594f5422ab831c430ed28b58af6333f)
(br 93
(k 7 11 0x9528cb228d0a7f0ad2395f66d06274b1205a68703dd9d0e2e27b5898906ac66cf71119b3e6c6608bb6aa445f77192a2347718cdcc218c6db55259e339b419592cc8b0b559a9c1ed1a5e4acb5e2e87af8c1117ab8dc5d62e466ce6d2d5a747141468bd2a4a6967a3c66e6235191192c942a7af82f67a2bd626d2d5a73f)
(k 8 13 0x5053912e1ec5897a936995518626cf6bf3f0d39e93d15f9e9b6ae2bf3d6c85ed7c5c97ad351d1c9b93714f9f949a3dd52a2cd3702867e756ac650d9e8d9274b514e4fb75624dc5c62257d19a3a7e4655f4dd3f3ccf49f949a3937ac9112bf474fe7a9515f2bcd39f91925d5fa388ca8469d566eb1182aca7a5889bd64464d3a3cf4920b39ecdcfe4f292c5949175a4ac4316d1c36be68da73da3e7d162db3f157b6d1c9f96515736706959bd6431757b6a8a1925ec667e354bd1a7b8c466f3d1493693e599195c4249b3859b84b97536c667e27cb38bac4d76b))))))))
(br 128
(br 149
(br 142
(br 110
(k 8 15 0x12a5f6490b66a8c33547130ea4ab0c5a94d5454651547ba8a31514d452aa546cba58626e34b08b54d344d6de5cebe51535bfd46261471329aa3b0f167d09f061a256aa2a54559fea23043f88eb59a8592d251aac22cc18991328cfa0fe67c4c3f8c6a32cb2d522ac2ae8a891dc679928304297d466391328d3ecb0a35a68e18ea9a68b8da68a60d7367c89e5419661a954689e1d6ba89f4618735599b27f8358d466b2c68989f0d9b8947514da8b6191e176729652f263a9875b6a260c3bd9c5493f135189f09b898630631bec69951aa596265870b8ad4ee64a5586c518e678b14d86f19a64a0ca3ade97518c93345259b9518e29416cd69564a8c5191628367c99bf57e9628c31a548b112a9b7b3d5617545d7c2acd641d9ca0abf63055e0d46112ab459494adbd8743)
(br 100
(k 8 13 0x16428c51f0b69b3b2ccd149858a4c2d626693131d69b28cfad23314770d4628d8eb4d9c666bab4b36eaad14e15126c634eae4504b1d26162158b1674fdd565a1ab54650ca1b344dae4b38c344e622cf7508651e2e86ad63a5420ca76d8506fb63287670fe50d5a4c5979f518b2e654d136a699967b6ca96c8a4c2c9b077a189b89a9c3f8594dae58ea50aeab5321fc56c2c50e969b5586195a53c2c89a6d8e19ea3146ab548a09dc6d6a23f8bb469314dae42acb6a74aad41fd461fd3232f67a68a328e28e96531765754669c1851b2c28d3e691fd520b60ee2df56cab50f24f96ac282a279c199fb1b2a8d2a51c256caa31652494ba8b64518a30aed2db151e9ea2872d2254cb51b3cd2aca52c4f9463fe1ece59c28f0628ee60475d9fec787a8d35b6c5)
(br 98
(k 8 12 0x9907f5cd94cb17295032f5db29e6d25a4cb5c9651467519a52c5e4f2272967faed35b2db27e4094d16c169b9b369a7f5c86698c668a5b36bb4d6c8d91b35d1473528a51904954ca7c6d9865a49914d0a5b1dc5b6d9398c71b7690b358986b9060eba529026314a569d5b6d9b28a6a26c1cfc577074333e57569c1d1d4b4fa5c42d46658d9166b89d45191328d52871135d94628c5dc4d66994f9710cdb89d43ba658607f13d52a30774ab0c4a9524cacd9eb5)
(k 8 12 0x60d5f172a5136599696dab436d6628b492bf6956887286db52aac5266aa281b47dc6ae54a514a2da55a8d0b35b4954c851eea79b494b26b1309959986955cad40a1b1cea9f568c718ead10b13e635188b2cb5189ae54a075ae8bcb6d43a2ab4a4aa25270ab281f51713af865a8cb398528b6e9a141a5b6d9ea546857d76cf2834503fdb59ea303aae5469f5ab64558ab51d4b5a8b9aacfe29cb3b2c14e92b493f5aacd1a5146b2268f051a551eb9147a285aaa451e8a59b3b2c2a68a225b51a8ab268b95252ab3a886cab45495a16aa908323552cb16ab92cde42acb25694d5cd9e16162db2ac618b10d951b6d2e28b4955ab44b9466d8b2a8c54902b555ae45a85ad8752102214b2d8752955c8c72d4b916aa9bc88129545a4ace86cd))))
(br 136
(br 98
(br 90
(k 6 10 0x1132c41d565899734106c99375b28c30b613b735199ab3b3d1c2558604761a543024fb9b0ea3b38711f46c8952044092a51a0ae62630d9b510b3d056557e274b)
(k 8 12 0x9914628d2a28caf61866b0c294b24aa8d3ed90b12a2dbb28a8dc54d4f9794c84db2cdb14d9899a9f28c40b0d5206936e345d93651b1c639861fd46cb2a21fc4db1e9661a7d72a114d408b2b6c9fc28107336d4c859ae613eb3cf9fd7228c61b3429d9a5454d1519d8b9a698c99d6b6c1864552b6a16f4dd470a29ac30e763b094b1b75f2c74db2a55b28d1b6365861866db64e610eb130c61846a9db6d9b2836cb33589fd372e8594ba3dcd3e970a6c4c898b165aa489889d7e825b6a21527da6b6ed2186950e661b6c29c53aed2a32d53136c9651642db65a5a9a6d031368756c84fee658f0e5972f4d0d252d44e6952a46c6e62a2c386077e7fb3d2efa2cf47cba7d46c9))
(br 110
(k 7 12 0x2aca329c9b0c30d961b36a2146c91a428d92cd85a545d54a9a8a52d5354f8cad442d5b30b4d52a44c51e165944a96acd44ea2c3c59f432c30e474c96f1ad47b8b0c10c6b63aac13f73559fea22265454d61ce66a2d4ab06b61a8c5cce6089559ad46c713f8999f6aee628f269f18214dc3ecd6361a2e1767136186b50ae35b1c40a6c558b5899fea25441a75252ce66a226c76245458ec910a5ada616a1)
(k 8 14 0x151059518a163b2430d0b5c8a50cf8993113e7d519fd520c32168167ae52a04dc2ebb311f40d926e2695106a93e95f98a9c59d518598e59c3f91a8f4c52ab9648cb09f4dc4c44ea2c31514fa26b360ad4a5858d9c52d2e8e52c6c94b576f2b4d1d1a2d4c1a2611b3f59e6c2f33fb49b22971329a61d8ba5d8cff65af8599b2a514d42a4adb05aacca3cfad2ab10e2d55617259e4d1326e277711574dc3a8f733f9131135394ba3a34c9a26364a931ee67fdfa7c3669a2e25ad52a163b0c28672216d26c8a31036918ba5b651a2d28530e58e72c718e1b78b6cd2cff65a88a5146bc9ac9cad2b096218ca3c5af27d13e4951a15659b38b124aa92c292a34b53eb2c6495614725bc84bb6442ad428a9aa33eae458971146c95a50a2be9cd44afad228cb5b0f0e9f8c3296c74d63a8616cd)))
(br 146
(k 8 12 0x2e4a8ce452945b482ce7f5fb2ac48593faf858ea2c707fafac6ca2c25c86cea2b328d45bc90b57cafd740d25958616a9b4a369acd0cd3c8599fcaeda5720875ad9c4bb6c5c85a4da1b47f6593eb96da368228481167a69962cca3175a098359e9a6d31ecab92a54a514afd1cb4836a35662e68f652d22043691aa55a465ae4f227ca2ad5534158b142bedba699a28f6d5a995217692cebb32c59d3e638b6b16d2db0b495fcfa873a33edbbc8afb1c36e839fb3a0ee62d4c732c65839b159f3f84b99a569cd8edbb18337074d04ad7e7aa099fa3ad414351af8a1a0a9ac7618b38b696dc4e0e7f3b0595293b14b71628b1ae663d9ea34116313bc3a7e32e6fb1e0d67628c1e7d671b66bd87c1d8ea34d12a3141d6e2cad453fd8862adb6732662d6db8d778659c2c93625d37b8d745c66f51cfd1d46c9)
(br 133
(br 110
(k 8 12 0x16b452a42dab54c95389145b1abf695241429518b616cd94314fa146c565428db345b3989898c514613651b1d5389051a5586187b3a8c62b36c2d92eb4952d3428c3658713b682d5126455227cc36cd9e8a020d9d6a62db412a51b645c4bacae66cf454c96d09fa2767b4d1562264d91962c6a36396412ad9618a32bf3d63d0c44d8e5a88b2cb136ca8432d520754aa8db2c552d04a18a1e0d131462da9f5a8a363d9f122df430a363b3e0c5c9a8f536754a933514a295960c6335576919aa3146c5276a54f80e6a561b6458d512e951147ca8a1b2dc59a16ca198ad952a8d2a136950734ad7c44ca35d50a2c6ca9cd6b4adc40a32aecf515b54a44f0a1462952b67bad04b38a159e82147679f89e95651cfc669476fa1d958ec9)
(br 98
(k 8 13 0x2d22f387196d3dce82b2d142e2db0734fd9ee7470a59f96758ee61b77312a26d02c328f0f4d03654b4d2623654b41398b198689d0596187a6b6c638956ca96cb5f18608a3ad9d3230d650fb5d9a8a2945a0d8c26e861d56da0d7d62b50d939852b66ca28d13a09130d95197929b698996c28ece899bd3e15f61e9ad928a5166a5146194787a6de430ea2a069b692fa1464fda453499b0b66ce1736929ad950d05b68d0c3d95461cc5a8dbb4c4ebe60c51d9c51851d8f5e6f5cc2d5375fa193b1b6b3dcc39d7e8e33c7513e2ed2a2c3932c66f51d9c2d52b13167b293228d9e1b2a1afb6e82c91628984a9cc5052b63619630a660cef6f13f6d2c787518c329a4fd471416cd7fa651c58db34dd39cca3a7c234668813aa95b22541d5477164d95b697)
(br 102
(k 7 11 0xad50c081afce58ea114725eea51d6a197795a68ab104496b5fa194315a5492aa39d9a3152b1a385755a97142146adbaa149e8a7399474f845c28d914685039cfebec7caa5428d4e1f54356ad6e2286ad58450d46b4a149f855cfc518a155dbe86c7b2b2455885102bc9639cb1d4214642a8430ec32ad3e07250d1552cb12ab48956cae51b4d)
(k 8 11 0x2c4a2aba62415669a1de6cf3519e515b633c5159edba085c6c7451522ed2b4d4c8cb26c50b1ca485ca5d2b4d11336818d7263a5d2b6552b64558e659ca9255062ad6312a2634142d741a52a51d9942d95462e275098a55466f1716d94a14b43227314aa6db228ca19434f6ca5b41d79331a0d74beac6b5d2426eca618a1a829e9d42ad626da84e75f63b24589132c53e4a8b38b94f92a294b1d142359e9589d05b24f56703b9755a2ad475d173510aba18ad3c96229e26c72623e8a33f8a31466f55aa42d84f5361573b39cc55a3136528e2deb1a0e877109dacf5fccd04428caa646397713515ca5592b5))))
(br 154
(k 7 12 0x2734b52427d365984361ad45351a30d6a1fdb619f4b6385ad7c5ad445b56b8904fa8c60d151a1e5425b5455ade5322fe9f10227cd2a113233cfea2ad552283750db8904d2be53b98a094ecfa931a638638ff674facb7930e2753e9714113f51c6a34afa962644cd06a2b55cb14a89422e351628a59b462951b3ad712284c518e62a8c4c82cb154a62562cb5494b0c7618c366c1ed9f4b51d9e72dd)
(br 160
(k 8 12 0xa51765284ad7d9e8d02e6ce8d678c30a357cfe4ab3d52b52da2144db66be1519d98e5309b5ca62955ab240cb2caa46183da8d9e2d4ff51b395f1675954a5fc67d9e8b5150b74b1963d38b6d4469e8ab2d8c294c9b286365d2ee21775116616d4f6b9d8bb5ac69d765cd9f630cb678475dd2efe2cb7162cb295d9d83676950e5e9b732ca1ef4f639f81777133d974b33f4d1b23651a64846d2edb652da2cc376e2a6efcfe2144ce1c13fb13dd2d761477316d69d474b67d4411c21e8acb376e214773a686d8db63dcd761477367e5ece61c2a736cb075136b9cb987b2852a871a6d0b1da6ca4c4b9659fc11adb56932d916611ab94aad6bec5)
(k 8 12 0x5cf0f5152d9429f0e2ed9f2cacfdfcb2e1ee6c931a2347f0bb9fb6cb095a956c852d8a6d19a616967f2d25aa9765588c527f652a4549862942ece665b17121773f14e315366197695b2b6421c52c52f63513daecc34aad5935f2be5a45499260d7357d6552c0ff5f0b9c2d9f5a61e7d1b51668205429b03ea9712a96e81b542b93124baa4618a12ba974fa645c832f3e7f07faea6479bc95d2e627e7e81b4a34b895267c52d6331ec52a20427dc44fd3e69b4b258b4d)))))))
(br 109
(br 98
(br 137
(br 159
(k 8 14 0x82aa4b2abea6b24414a526d521a4429377164d5c50a33450a7a9c43aef1a29e5b6bf934db64b28c9a6941595b213f05294b8b2464a149babeac5894254955535922ca9899aa12e6336c69763821576c920a27ee2a6aa6ae4d457eeab89a65cd4f4b95fccaa4afa9b19a2853d2ea72e2a96cc442c5a623ca69ed4210b655359211ebb08f5db24a7869b2b4eae285b263ae4bc8b3ae74106d184c1c2abb79ab8536f319a28b2859c292b8d2762bea72b4869b6ca34c194f61e0aa08a1c14aa8a1d8c44abb62aec74b9acf41b88b922263d0345173c7881c1840aa7431917327a0b71a68a158cb68a716f16b1b2c136a157579a1d96be16c624b6624e7830c4d3c67c3eacaf8c92370a5056542aee7769)
(br 167
(k 8 11 0x28a2a91dc6e4c4a53b3f8854789918d679768f23e1c3f93e14d508c7829fcb62829da9abb23dcc11a4711a870535d8852ecb68fc9d7c1327f13229aa0a74d62fa1d7620b8d03321d768547b4c9d89b6c98e2e4c72a94d31ee75d02da9c97b989712e5ddcf0e4a44be9c29ccfc9869f2319b7dce8a4653b5d42767f6091936e2433773bc82ba36336f15f33e322777325c54c14fe4648ce245cd837936e4f1b35)
(k 8 14 0xb69f0a7658b618d46b3ce616d4db2c56d942b45bb2a9c398adb2aef275f2aa2836d16246d56be25c2da9c2f94e594febbb98b3039d5562a0e742c4c6a36ab89b3e1cb2ae219ab3e0dab1653f8469fc8ebbc3885afd5c58cde55d2e172552ae6f698b94d4b388707f508a726c86331355754e5baf95d10bb8da52f9309716625ca7b488567d7ee36312e25cda2b4971975ca6c2d26940972b342b4eca167c9aae5b4fd0cafaaa57e8a5541cee7510b4d3551b98a7afe7c5a4d9b28d9a88c3a5e8b6309dac42ec62c3c885d99168f068f1773bb287332ebb4fd5ee23642ee7637929428934dd5ebb37)))
(br 133
(br 159
(k 7 10 0x51b4cb4abaaaa87830a92c686555a771286b3d345188eb0355c18972bebcd54cda9767b185314623e2cc592e6b69c4425ec628da624c17f0ea3146c91694985351b4ece163b293f690552d96527d2ea3a1ca452d460532dd9f0628c4b91c73698950ad3191c28ad3c88e66b197519a1d7abecbb186f14d51d2c8d25c948de4b86fcb783a5a7e8719)
(k 8 12 0x9734d4d2ba0d35cac451b26e325069a8f165e41ed9ec60c9cd51b452e369b9c64498532ca9b5182e4a6a3698549422caa364847595a7710d32984fa4ee7678885770f8334c519a76702f3772c2aae1f076551a6c9a88e4f95f30387b2858f0f933355db089312653b3e8c5d96553945699712e21e69b6527d27738cd2c6c8d94b89794864ec237893b9967a59e4978c8b9de45c5b2970a367b2428ee22aeb79bcb8d7d4228cb6dc52f29146474c95e6e228c56983799a86929ca3ae86918e6caf37128abccd451d74622e29a94240de4569475d0dc66ca2bab889794d5c129cde7ccde4cb60d319a5d9d3f43))
(br 161
(br 140
(k 8 13 0x67d15690755488558a8c2d379d08814746a97162172c73643496158a8e3a791b26784fa68a35166a8d3324a7aa6b4d2365bf2d26ca04588b4ca4d26db885ca8c60d14c4a341e49eb10c2634c728cf2699a91d1024693c0d93cab4858e99269ae99923bd535a692d26c8d9df8d9bcdc414246962c1a28236f373162a3cfcd42049e28d69192d934d74620a336b4d9352ca591dbcdc4c985c9d428ea33c9a73e0d2a12c6f3351022049e0f31d324d35d0dd945ccb3f6cb625d5d59d461725b1264dd1dc1a8e7e5c41d4a1c1cd460c9f4da5a7c23c8ede5d51a836eb48eaa4d20a5a8f071d536ba1b351dcc14783c6b4c2de6793345518b2b123d2e6575d71b930d0b3cd8e0d46302ad25f1b4b9a82bb1d51cd4b4ca45191a27d367f4f)
(k 7 13 0xccca438a852c54633d1ab9052a8d2e46b6482a7e4fd2a079949b25ca06e22e66a0c134ae451b66ba364c1946970a35cb4c10a95aeb24364153f2545ccd45c9475d14660c295b2a34b86c50ab130414669abae5a77118d942e4b3a8e0b637a3c77c1a8d9260c307573ba8d2e364a31d4649b34d4151a9f161ab85196ee60ee47b3e960a969b3e6a5cc2fb83a599b3f8a92c6a5aaec94aa8eba5e451ca67f4f))
(br 157
(br 140
(k 7 12 0x324b08b0dced2b38206d2b3e1e9a3066a5a54d29b674d4445b2b49a7128d30ed6969060a366a0d9d0cfc3ee1e2373499670a665e0c64dcd461adc3d34b0acf35040cfee69759a7c5c82e71ab48f4fe2346f2d2b92d2cd519292bf35a2ac4a58a5a8c2e5638d5147a325b23243c972b1b880d2ada5a8c5c8b958e3460d166b65)
(k 8 13 0x24c39a8439b245d97d51897598b99bc970c49a4daa149a7c25345248cd1a6d228d925a4c39d4a2cd52eb10c92e545b0969988a1416cf412d2aa96306ce275b73b087f24c173413f927791575994783b38b99aa34a09795045a599469936d18d2d8df89c38b930e9f2c4b4b1a5a41be9aaae370f89b980e79f46acebe14d88aa4b930e32765afd5d4531224c9b549835ccaf952695150369192625524da8e7e312b92ca3c89f54c14b198951b26ba5a43c95293162a3162b48b127d52970e65949f51b26e325))
(k 8 13 0xfe4fa352632547670a3c48a3146d925c28d72d3b89719acdc24db259d4f6644b90534e2417ee6b904aec702a0b2460d7156b12d951cfc5d94e285261936527d4611c26ca35cd95a61478304be46afa32af739a8cb24c2e6cad30509a526c70cbc491d57d26d90134da4ab243692ab92e2a9d284ad948edc7123634f12f819aa8e7f110a3a696553449b648e93e324cf0ae539b275b2a8ee219e3ad966a29c1939ad151a9328ad323a0d3679a93e135aae8596173b3ae259d73d3ab589536caa3a39353134d31c644cb8e846c7526d91558e8aa94faee0e6a4d465c76e211b890d9dcf0f1da6a8e7f19)))))
(br 102
(br 137
(br 159
(k 7 11 0xb10eb550b09a5670513ed58e62168ce56c669a1425c4be0da61a6b16acd627e162cc59a5c6f5716616393538b3524afa3aa6c644a2142350a40952b3304a48599d552b124d141736153b6429e1620c56a5e3a42eca2a44fc644bc2e9ac7)
(k 8 12 0x855e555063d34ab97da2ca4a6a53af50834e52afa845898ea7bcd240aa7f5bd160b169c5550b3d1e4fd9cab9b229a852bf4520a8eb64544d3c1859e0cd757a49655544670e5b059b3ec658d534504597552d9152698a908f106972bb4f0757b8cdc61ee62c6be1feae4145c96955d668dae81cc5bc3a3c12f0eafacc9fb3cec5498e1293fa0d3e1166f34c8356885840ca58e8b16367a3c458cd9fcb69f508b285b2aa85690df451a757598a6d543fc1539082da69a1436794aae9fa488cb0667a9b1d16705ae82c5435541410b40d5f32309991b2611885e6cf6355c8f9136630ebe5a5a634eae2eed912f0bc98ad376e097766f6269067ec502b10c953c2ec76519745957c9a7ee343))
(br 133
(k 8 11 0x11d29a1734d8c8875ce3b6712aaa831a8e4a155174a32558dc456979554163558ca86e213e51ae46055551a86cf4b04a9929fba895b28953255a28ab2ca5423242eb198eab6ba2aab115a2af9551440d954329172365062b52f1db8d0cab89f6c8a289763a9ccb1cc53a0ec618c50a2c298b928a6cab5069f28a63a9e86514ad69894ac4a18d32988e97c4772b6341ae4a1842a974341ab4a182bd8d0650e96a7165cd8aaa870641b2d473f)
(br 161
(k 8 13 0x14435293555142969faaac44aaba186956c94d638850a696ca3cfa96954fb245893f4f8b1526aa069569429faa41439fb3d268b2928e14ece27e921293fa7d65ab9195943fa7e8a1a418ac4a9518106239fa8c4a8c7458862cc230832f8a53b8bd476f0b14b91e15345364c7b79ac6c842d754951d1c438c74a8d30dc34d8254d14d9478b2b24d92a546cf5681fd075d5c46090b511615483fa7ee209f23aa6ba28d4f4284718eb0d3c9f4add45c50a57447328679713fa0cc49a52b655c8d8ddd63146b2dbc1558e6c8a959447ade60e974f51d748297352d3f4928a2e48563971106c76ccfd4f1d)
(k 8 11 0x2a2a919e5cb4c4155f6c98f3f083061c1a8ea347967a894926eb969c744a8a6dd546a294d15f53b1c1d6eaaab667e28c519422e6ce950b151d5545a3c642ced20dead28f63518b4e24192a3b8ac42cd89828c3d5eca8db6839d8c296ca82acebe152a8a7c46abeb10549a6fa5755f5451aca88f57ca99295128460a3451822a3566a982e26221661c94559e220a3b3a57128d0ad5192908e3fc45669f0b8d55662ce8a614a92ab7151ac6333b))))
(br 108
(k 8 12 0x14f5514f451523051a0fa8d1434bb1d4e5942c941a5d9d72a513f538bb182cb9d847a86a78e89b2ce9daa430d2a5d860a368a2ecfa17661d7d4aa114f4a93f63854cdc57d533f5da9e27052e25144da94a2aca2e52a8da09692cb710a9358b1d0cd204ba6f27652167398a54638734da95922e4aed9545216b296715343047d76ca694ab263210e67897b888a6905c8d319aea34b8859d43b8ae5062e2c14b850d1934d7460a3371b29d41a55231d2e16765aa54946d143051a5c686614a5a8b4985a963aad)
(br 96
(br 86
(k 8 12 0x34a1637984b9116466ca596c74301a5a76d89d3d4b05c686a7c4e0a2ba67d7e4a2ea82d3c625528ccecb8aca82d0cdb690aed96be4154f2c62529769d963a0d3b3cfc61d0e164757723a3270a8519553e3a95143b8c1626252a51438e9bc899e482939528a594a8442d3ec90ba4a48ea3e9e0cdca6871d42ecad33694344c236ca5c617252525c5492e223693955952a296a1d266a13169a877182c7493570d34151db884688f1d1671974fd0e3a49a4905069d5ee22fa8da4ad31d548b389ba877da4c74468124eba11c943322bcb0f6757ca20ca290e46d58cd63258c9aacf132333b0d35bc4755357b8a92023c2d2f574f8d34fccdcd69e42c85cd6cb4394d144ba9629e97898952161a4a531d8c4bd2c1731db78b985a2e86c7)
(k 7 11 0xab09fa1acc4d51ab916516327293b2d7e7609babb2455e6a22735a8956b98ea944967605bb3d3e261349f234596bf2550c57d459d84a8ec26d3e6193546e36864e54510a46da67f135993f2a2a2ced252864a94354494d15529f895b8831b79a7aa2a516fa7a53459ac4d4305))
(br 86
(k 8 13 0x2bf2500c68771069afe150a50c2a4d33f2877182c4c1ccc3478a7aa52e50c348cad052b1d2ca2ca85416d227ece2876513182aa4b3a8685b8c4c85c94935728612e4f9a4958e89f0b2a16833f143b29866590b4fdc62650c30c9fa184ae045cd067e20aa912ed31a64fd0ee31308506142dc6cb19c68b29710d347e1469d950a15269131a1dc60b13b49b40978596354c4e7e20e9612e5380cee297b2d8c2963ab29074ba1b1cb68cf698a934e6223b4d0752151f658c9310a926d1f6d028f71b29a51f199d84294329047b4ee3472ca33e3b4b85842965414d22834f5952b1d14fba87503698732aeae285b2c6686a3)
(k 7 12 0xb129c5595230a595ca14656a230a4915d6149389187b3d4572950b931c42d72a32f8554f2c732e9242c85b0a5d52a063678baaca333fd0cba90b0b36ae6ce0fe3996d51cee4aa51564ed1354851a771109504a9f72a98d5cc754c4d4231c6d286369bd53d5295226a1a754f05))))))
(br 154
(br 98
(br 137
(br 79
(k 8 12 0x217432fe57573b3cec8581fcb663536051ca6fa5b5de6e9e0b9aed6ac6d3e76336bb2bb3b9be4c0df0b0bb5a98f4fc193b13b518b9514b79bb38a6ecd832e282e6cc1971cdb2c5a95a2a5273bb9cfcd38518c75d95d2a527bf9f85db133b0cb538875de9e9e18e9b28c57552930bce6d365f4c723aec466ab0bbf87d5b45487f172c750dc4aed345d89b2b431b1d5305bb87f0fe1ae16a316a16ab9be8992d50563aec1a6225194d8ca4ecf4b)
(k 8 13 0x53d467929e9fad44756b89051d9f3e59431ace30cf34fc68b3b0d6ab9093a5b1e099a5a8c596964fb397116aa2cfd62217431774f61c642ee9e32cc31964ba94af93bc7d14c66ac3db2d43146c3cec626225c4438ed462e6a30cbc6c154a28acb04cd06f2c6a4c0ea272f94a43a8d9f4bb394504bd169ea306b10f4f51ac67ea917660e7e64cc19b4b5a18b2ad48d11aa531a636aaa2ac676b30cb2ef0e24cb12eee629458ae458977739f825d470ba189328c28cf299079518934b9415de0aa91764d92eb908525d4646499179b3c1526b110a2165b4d8a50fe9b49b3e96c7))
(k 8 13 0x54c449fc64b38d4c653e2a45491a9f9fa8c4fd3259c67aeab18c96730228d119fac552d31838c983093bac65862a45886b4ac66974311a5a8a34f9052c458a8d52157a2ac428d3f4b8c846926829671274b8ca7d773b14a19e87222b1a296159c2c6334351869d5c59e76a3659430c327ea3a1d5c51b0e50c67d2c9f675a8666aab116551d2c2ceb1498735954743638304a9b9a4c119c1d5e8687126b10b38abe0d678cd0f362cec1cec3a91966ece28a8cad6af433781d6ea1dcb697253c1d0d2e1524cc7435853d195759e8719a5a8d3e025ec2a3c18b996c519becf4304994743b8d2c549615cc4428e76146b99736196c14757cdae66f18697a184746b51b3c49aea9fa5c652b0b))
(br 110
(k 8 13 0x23a4752aab146264a3b571955b0c51a325153e111b9b1c27e32264a98ea8e7e2d589524a18cf2c6cf192ee4fd620a345e8d3f8eaa5a74b027caaa3051a4e96d78ccecba81872745b3831d33551960812a5566b63d9e7e2ce930ab2cea965a8e760ab4fb04184cf8c8abd243099f19b3a54464ab88fb39329f61850e0c379562deab2fd9d8ea30a967ac686464a916754854d9d6acf17f548934fb04888771acaa87d8cdfd4602fd9e32a3a1b1e970b18642d6a28c33e3ab5c485893b42d6acf16785b0e320a32d59f4b9c805f2969365d14b53b852d329db2d46b11462bc28eceb1a28a3167a5a4d6acf5489da96930d69ba969b04b28e16c31739f8319fc93a58b9cfd4ba2b2d3e32c4d84b4f819a4c9fb9cfc28cb79bcb7a5e17430c1132a9b88a9a694d5c54a24c50850dfd529b67d2d8f13)
(br 137
(k 8 13 0x524c3143a4a34a5a5ca49515c94b42d2ea509f29542698b3abe85d0c4fd2c2a49fa5abe27e9f8d3f94f12e145a13ae04a7ca4a196733d712ce8ed7e9749a28b12849763ab4b68931269fbc8a59c8a5de6be1976f5d4948b3e257954db69e4ec9c86bd9c9b4fd2ca881174bb3a7cd217954d2c54d3eda050d9d3f4b13e9b09dce696bb52e34fe1ae34ada59d4b4b6389d23466d96a899ba7aa42becba7ca68b05167859364fd4307d49d2d8e32d660ff932869f993a796d0b14f4dd3605096eaaa54fd273b04e54b3b49d2d3eb5)
(k 7 10 0x5148ca8a9f18e5acfc47516ab91d36867c752ad3145588955a8a4ac45693f22d2b4b8e91d2ad87430cb8283f8b358aecb58ccec2c495a1849a7e9612a55e24a184fd0e974952943097a1ac45268613e938cd2c34ada31d560a4a7d5743948b1604a2a8412a8da2a4e3367568932c42ac93a59629f0b9b38b2d0c5d713678ca556b0b))))
(br 159
(br 79
(br 133
(k 8 14 0x51d4d558cb66d870a665aae776729a2db3b2984323c64a0c6698a53b3d2cb392e36567a5855e2c29d2d47930dd6584ad9d92086d92ad9a292c5d5c31462b669a574314d641e1c38aae5231b4d20c157569accb378c941e1c38aae3b6751e0c18a8da68337075d1796698b672ce2bac95e707652ae2ad93b394b2aad885559bbfa5a8c2d58231d9aabc1dc43574b45dae3a3358f326972e222c65546cdbae6c335176b07714d9b5196555e0c33516419490336f281b285aa8ee345cd86ea04d5ab5576794d0c64906cd98330697ab94d4ed83192c1a0c5c4669933b518a513b5293c629a4b641e6ece3144ecc5c6a8c62676b51ab0d39bb88dda6b1e9713)
(k 8 12 0x173b0a96c519220b870c6e26ce5a60b7362c9431a325b36752d8b1928a24d46322b3b1712324368c551e245051a1578364db64a2e791129664c951e0e3218b890c951860d46c5c489311a2e38362a8edb1d0b0b171623a9318a336aaa3c188ee0d4724ca684759b4dc1a8e19b559da8ee719a5b2c18edd2eece19b4d4eeae334c18296a3746596764d046ea82828bb64cec6085dced928d2969bb68a5b3452d9b1d1555c59237453b36233b15a31cc96e8c728d9b4d8c8c1a6cb3d2e8662d4b297111832ef36445725c42d6970564d9459e962a60a55c51d2ee341042a86e6306e5dcd963077307b2384298f7350aef16574638a131c49a8f7f731b35d92767a5d34b69928c8a72ed6aab8b9a9caee0c29b8db9aeed226c26a8c4da9c6593783569891bc0b669c48b4e26221a4d751aa45a69a169a6dce231949ced8b13))
(br 89
(k 7 10 0x16b0b49bd5a82847ad59aab08d62823562c502364a6f29d4a28a51d1ca758b35973b0a6a34a765a762358a1a628b5f8eab415b69afc145c466e8b5f65945307579db343066f658c49bd5f08d3792f579db156313)
(br 99
(k 8 13 0x28462e255f0a9317071d0aae0e3a58c642cf4da59293142b82f66cde5959b4ba9410b5d55e521aecac90aab2c658be2f668359bc4497c2f8bdbaabc1836526a11163366f51837b6526dd13d4988b29a5c49825cdea32ce9362825e52a366ac462c0ef71a58c7ebd2e6b51b26c633450956c95346689326cee12e8b5c86eaac55d344aa9a649576551c745499a19a975185952ea36485092e284decd0a1314c9cda8c935882f8d2ad08fa3146657676f60c142cdb495f9e99c336d259d479b55ca6870b0c11bb411058ea9a37683895484dc768625c26d021b27549c4449a8d8a2ce28b79b1a6460ceb6519a093b3adf4b6e88b4bd36162a45398c4b0954caca0de952142b6ca81b8c2c508a153aec50571858a5b3652cc743d483342c4b50a6d9231462d0414665b168241449916978edc56313)
(br 137
(k 8 12 0x222c50dd62d5c8298a6d0a2d04cb0bba0d3d8aa319ab5046d7c314934171371889495e5718e84458a9316a6294565c2c514d75a843b5d1abba0b648284ed46a71835c676cb668369473b0a34cc7424d97416e89b021ced2609119a295f1ab21ceed31105fb396343a0a0decbb88626cf4b9da8d8ab1062b6576534a6ae357294a098da59414eeaf850a7c4a3b050bb126d2415b2141baac74b2c74d51e9cba29c296c543aec62d34b485a736a75182c9ed773ba799509b2ed0e3dd7c4394629d773b5a88d1878590b52a8c9b1696294d8c89b2d2a7b89ec4e98246936235462d2c55398d96c9)
(k 8 12 0x324d920a2d98a6ca4c64864a958aa3037b15260be306c937a34559830574737ac5465343258a1275f4656b1116a6c82ad6a53ca3d9d4b892bb190abd3ae2a3b076d51c7696cb1456e98a2de5b557c1d3c4982ddbc9355ad63a18b111a95d52a828a7b15466a42e3832eedb935ac7696d308eb0451b2dba1964aa8c65ad545668cd314314cd408cd4bca4a48b5a1862a8c2ac773066f51b2ecf1d5284b8a365b3432d461f46b69b7469946126d3658930a0d9e3a61c4f3aa8d6ac55884da8ca5095295478516969817c6bb3e1455dd547a7056a141bd0ac5157c3956a551b2c1d495335062accd698cd0de9b51ad5930b)))))
(br 164
(k 8 12 0x14553c13955b35662ac06b66a7f3f6b30622482ead560eec7b5c75874312a58cb19b2a58e864a9464ab464b7686192dd051e8c9fc28dd19e46b068b1da59671b259c28ecea513f7564ab4b399e60c379561bcab2fd9d46dd049b0426e862b546c9286498549337151b763b4b63c2c1964ca963a33c19767a5aec626be65b0e0a0a55b60b4114b29651a5d4b1d63810ab330ca45f55f4b859a151a12e2cd1b450b14b9575151a95568a59dc65a354b1d6086bb0aa5195536ea217674aab43baa226d5a13ebb364a35095f2bf4b65c145d8a528536554a52164dab68619e4dd04bb8a3d399e82c7696c764945112af142c3286c701febeb130d121744688b6190558a249f3591d30f450b1cba9a0fea594d5e6eb3252529451fe0a16d8ecb19e2b60a19e2b4a731a8d8e14ecbafd2d9b13)
(br 179
(br 161
(k 8 12 0x958c919678a3b7aacd5b3627c334decf18c375464759e93a5c4c1ccde66d9f2d8a116216ab13bb14b4a7a2a4d6dd498ad0656c6cdabf2966a845289957c57e533d56b75160d69f23a3142fb7653570bab7825723633b8dd6445963a18b412e254e565357cd9bc595923245f6e8dd8e965536334b518c9192cd5a412a432e27356942cf0cd2fa8c0e628cd6ad6489eab41534594a859a27a67252519ac5092a4a67a476ee7cb2a9a8ed2d570b)
(k 8 13 0x17309362d342658b9b0a9315262db2d6b19237516314a6a9429aa588dcd26324315622b4dd679ac2663a28450b14a7a3518b8c7433dbb4116a295ba2eaa5a6882c7464d371a4754db7e2414d50a0a9f5d8a15194d23ad9594b2a9a152b69a4828e250a96837949b141fd3e51867ecd7618a9f14d197712858a2e2cb6ea952751028c93b2b3cb2849b3f0e314dddfdc63a2ec62a4e9b190cf3f866dc4a137516162c506297d9ea11722cb7156b244f8ee33cbedd51827d425ab1454a9a5354add49c2e274b))
(k 7 14 0x62ead9b176223734988e91d26c559926bc3823a89aab26ee476ff830c529936bfe8d464456b1bb7f5dc628a96ed345491d608a32a58b0514106342d461bc7f49efcb8a825e6cb9b5af0e18a6ea8c828a96ea6efe18a6ea8c6ea4c829ba9bbbb3e274b29a324a315256b363a314afb2433d92a58afb0cab6696f51c761631f412964189933d6a216c34bc762743)))))))
(br 130
(br 108
(br 98
(br 137
(k 7 11 0x4445c6233d071aca22bd048e7650596a5499462db4b4fe3a545410d5a0a97672cb3f5db1c2ca9ec467e2a3112c73d4fd43b887130585283798e8ac97324d8f3f067538a14fd1f375db6c3894b4f542608a595f55e7ac92b252eda2545adf452eaf3b9eaee22065c76ae08952aee977913b5dcf68252c6189da4d8ed704aa94b5888c723b4b4caeca591d30d325e43ecf7125dcc388b26a317)
(k 8 12 0xb899b11177590b6d6577474fc34475110de5b6e7415291d1c3319769f27aa093d58427ee36d88a95471721a6595913d4dd7717177112db1d49851ea30d0bbb0a822c6a3dcea31702a91b6d5dc4546db15e4353626f4719a28edb2916da09731aa60db6a31d6dd0c4f9b69f8a38a509fa5d1cd749b2ca5a6e2965332c65cdd2606b4a9974b0544d36335cdd46bb8bcecb08476a217753ea28d4fb2d8e0c91c4649ae9965d44254d232d4a0d62969f65aeeb3618b832cbb9ed661b23))
(br 101
(k 8 14 0xdb28a35c29697391021839ca54815293b35e8b5146c5c6b8fab393b44db62549da9635c6b89511650a95774b2c323af8d72ce4ed4b6ba56a28d08d15e95359390a5ce471bcd449d8a3a5c44fa151bf951b8e241f69689ce542a98bcf42df6d57c5e5525c6a37302a29fb8a26f212641d7d43838b88e951a5b1c25562162d7296b5d445dd7d1b170b29c84e6a295b385e697711875c672256cf513e845e96bb32542a9898b1a7a145d0a36f2a11395884f4fa272a146ac58e2f2b8a85535f0afd2c54d8e722e21647dc4aa5121774b046ac52ac76b846a7ccfaae5c5771775fa5c5c58d4b4f93d28c9e9fc6ba728d58b1d435191d241474fa3622af8752ee830cdd68a128e51edaaca35769fa886b9935f11a58d8652423576c5e1d4b1635ce93574fd46470d)
(k 8 13 0x62c83afd2d8e10d32abbd269751063a84458a163d2e935f5dc8c1f62257d5186a762723269f948b29aa632bec9a9671273615ec3686db27e193432735d15f88992565439ccfe7a5dc5ec74548a8942a96d88925536c90db9b8bd31e961536f9faee93131179e9862c4c305852b179e82e641a358ea1a4852e93170c48fab5d248346b1ea2bb918468a5a56a3170afa367e02554b875dd774b14b5dd7ca585dd774ba88a5aeebe8d8bcf42f69616363c8c31d4b4b044d2e2f5f0bdaf92352ea28d5dd2626d7)))
(br 100
(br 148
(k 6 9 0x549a66d81f4ae29cc54fb6c609125b58ac386d0c314ab8a730c9fa1dc5b650cc72e2569af57a4c4c27cc79e85095aa9142c7a494f57caf9a74909f55d0e1b23)
(br 164
(k 7 11 0xcb34c518c7a59a71311d435b74329648d8e0cfb9b07170bbab9471313e0b1a5a8c5e6e3578bc8d9644c1434b63c8d4f510a713b0d6dd1c0a565a8c528feabb4e2e55cbbd2d6b18eabd64117cfd2d46abd7e2632c639a365ad632f3f5f09f65d8cafaa227d462a55163d2e473d)
(br 152
(k 8 12 0x28689b3d5a19f430cfa1c4d8a0a933cc5a1c4ee2db1b6176a39d86f1256dda62634c495473ba38b2ab25a4b4ea6bf139ecfc30cc5d7cb5869b2cc5b7977579e85bd625d8bbaed735ad8b57a88bb544095c6b2ea35791861cbb89d5c5cedb470bb6285de153e6a9691fd63519dc5c09f6da8e8e2cac518ac30b4a9e7a07951b3c5193a062a33cb16ca146c52de1e569c9a9e8edba1815743b2b3ca78a7aae863535f58571a5cf6470d)
(k 7 13 0x544a38052de6aecb8bc8ea325143a3c3428cd38b8a7a18accfc32eaec5a97178980a950d7c2d59751a5c5e473d27a2850d5181536d2a89527aa8cdc9e94fa906254db4d2a36282262f6d698db062d9cb6a7e8f0d16a2da5518aa551c5d965444fd7665d8c628b0b16a213e58c5e7aa39d9252966140955ae167edbb28ab96b17a8b144ec3e95f5c4cee358b4b0bbbfd5e2e15762d946a7135f9fcf62711))))
(br 98
(br 136
(k 7 11 0x4c9530d0fe639175d860aa47f2d68e931524c8a99a89f07d4caee2ea30a949834a84a8a6416b8b9eaa576db13d0fe3adb62e32d76d325235ca596a51d1e2e35d479a9ab6d96d133612aea594b4dea231a5acde8f174fd773b1265466a4ed578b93f24ccb36ec618b8b9576dcdd3f11245d3d54d2ee255c5e6a3351255b6a2164892645c6961a77fabaa67b17030d64992e2a99ecfd7626a5462f3b4fdaf13)
(k 8 13 0x5b449b2c8bb4c5a51d6dd0d3b04d50e52b2cdbb98bfa6cbfa4e9652d6905b5662f575d89dc5c52d26c76b9715763b132262d29ec4e7e2e656a3b5748c2b6aea8a8f3b8b8cb36c286936dc748b90da195943647652261898ed5c5dc8c6b9575dcee2e09991aec2ee46d786d44869179da874760cc423ac34d8a36da764d5515c6461694fd0ca184d8df41b493b63d9ca090226f71474e35d05b55b4f17751bfae335898a889fa7855eff4f063a8daf3b91cd53f58886a6c378b1b3e6edb4ec2ec4eec227cd7a7b2e6b2309f6d94f9a854abab8b6c31e9f35b689bd454f16a0eed2db08ee9e9ec7c2c4d8329))
(k 7 12 0x45cd30d32ccd75d859c7693230bbb79574fe7b1309dd664a8688ba1b512774798b040b35493f15159c5d12bb9d835e2e509712cd533d89c4467ad22a32533eae49547226cf888598d30ff3748d96b127e3f84d065a7d627d9a8152cb4fd8cd70613f87f6b95323a4a8460891cd4d358867dc46597189a841864669ac692ad0a1618a7608abd2563286c191c3652cd))))
(br 134
(br 108
(br 133
(br 165
(k 8 13 0x51b1cbb146c502ed06a12355adb16a28c51a0d7226571079458b8d8d0614c8351ae41634196d59d46755c83ab2b4732b715ab753f11083568ad098ab6be2de68dabb3daee2656cb434d9235d82aa319c6e218cbf9d662ad2da04c88cafd1d86b20be9998b1546c9192161aca357620c91857911b1a1c5c4ea7f07588aa38341aed722e5551734956431e92a10bfdad5f3435dca85dc8eb21b6bb24c5bcc7b5d0ee33156b54989612be50ed657d6191cc6fa1bac1b28caa54b515a518955f46ea2e462b445a7ed7490a35c82aab46aae4e31904ca8d8a20c3c8a347d7c22e4641dad5a0b5dd52a6aa0d7331b889326211f9fb6a8c24d3e15540db546dd1b627d06254c551ae622bd)
(br 161
(k 7 11 0x262ad3142b582147baae44b90663ab6636512e149baa5c835684aa0c5d52a975c8654e367116b3d25bb710a3988c119e57d47314a898a5692147310afd9d462bea36ddb58a1954ad25bac904acacc9988a4dc55118659cdb41d1ca8cad7228450d2441ace22cc76dcc55ad50ad17a40ae561246afe0c2e2b541abf6751864db428506ad18a27c8115fb8aa2755aae5b65442d5ba4e572810c96ea859b29)
(br 159
(k 8 10 0x5dd6465ab31112a9304aa7d96af9594b9675652656591057a7d9616a9f6ec444a5976141d8c354eaaf8b93757a66c4c97b4759498d7ece2ce833067517264d7cb6ad662f26c190699ac8a91966ec44b0a859ac3322948cd2ab59648c9594316c729062a35322c6c594d66c23245ed9457593599896351cb38afe8ec2951594f97ab92ce20ec627d864c592cb159aa853958a39bd5fc58b3aaa6f1655c9615557a83b1b7622a3)
(k 8 13 0x2e255c3adc5a3b09715ed1435545ac845dd427d024584688b4532a953554359b185c4d53252b7517133e8a6ad66af49058511083bfe552aaad64446aa15b711925bd63caa5555acd7e722c3cb48c5c6f2b0dacb18ddb9d9c25ecabda2cac5c6be566de19dafdbf160de36d2e4c5111bc9795a8f2659cc2d7ce1e2c70db666dac2ec958dbb5d7f4636d8b0de2fcaf876f04d96d5fb399a25db61b628c93b3d7f1793619a32239132265b6c36f164e420c97c8c44355729cb6f476d2b2ba8db6ad248881268f5ec450767b18af9bb1118d5d84e9114fb0c68cdd88a4f262e349546c60bb5ed8d0f6705db5555b88c90d19372a750379372a994a90f5910637586cd1725c4d52f417b91526c7a32c8c30c9b897abbbbb6ee747))))
(br 145
(k 7 10 0x2beaacac9e83312a2f1aede20d9f6b13e286c90aa98b3dafd66562bea1af4afb2696a3149aa95f2c6b5d468a2a22c73dcba7d8a046d86bf3d949492b2a5b14596962cb312867b5f64b2c1ab59b0864942284b1cf72f5915955f2f31628bba340651ac54a45393d041e0e574b5cb56a2bb)
(br 149
(br 97
(k 7 10 0x1ba62dc4af94351c628a3afd9662c9286af98a11a9ea54db12a136676dae6a2d50a2a7ec5b08a3dbd3fb689fd1c5552a2aaa3b093f70e6215551a6ee36faf96f58c376c7452c62c6955cb56a35909ea56b2a389fd9c2f67e59ccd22d1d8a26f551365ccbf47b69675acb9dbcb9a6e4be7c565719e8dd9bd8ea311)
(k 8 12 0x62aa295062a7e6e0356a34bb2860dab51aca34c7630d508ba5a9eda172d5a8a0c4f89f198b287558551aca34c6324f6a31765188315146a8d3e2c65195907d51c5d1a9f888790753ea549ca7a51ee6730f226d2a830c52293e12a686c3592c2256225546a8d92cb1476295f173510a5c451a565610cd53c46be16d46c445a853aec795cb56a3834185667aa2b1414f11af8538b55cc4452d7246b56a28314b628c54b8bb15f297938894ba8a9d1a63b195f11ac52ec62838b151abd01d7469b2c28daf9653122f6caa395fa5d658ac918aa8862a36b211ac5b28b7a34b388da8e246297365afc454605ea8ecb3116598d1e86db))
(br 161
(k 8 12 0x1473745194728e64a8f369b1474a99b6b08f9c9775bcc3b88aa9313055b19b285c55553a0c5bca1526e264ca5cf425cc76f98ab5aa2df3110660869b8867d956f98ab4988584d3890aa154c6d5b799532650cc6caa7648618d1a5ecb311655dcd261dc49ca9218d823260c7a3b1c6549b896f64cbb98771146c9d9662c9083538a72182e543195471a23c2d8a61713aae5069f1325ea9eee55c107955ca2cb8abea8a63934db568e064d36c1be97ab50b93a834df420f27bf172c98b8ae4eb9b5a8b1cdc9762a7c26d6a5858ac30e2568ad329752e2ad3a863d8cc962d9652db)
(k 8 12 0x51d445c6a228d8a0634ce9c17347cec5d1a1474394766dcc3772a0f2b9b8d8e33112ee446ca234b889588a63190755796b6d4196d2b2550ab6512a8c9594c58a9f51b24418bb32475b285ad442f54e0d5c1a0d7319126c5b898317751ac846aec2e57665a0c446eeb2a4c46acaa38b8a8aec51b148c860c66ca46af43154e6095f0b2ab6e319419192cb7113f3151b24af8b193d6555a0794fdcc284ff635cdc6320d3dc7060f29fb9ae6a216a9b49b568edb)))))
(br 102
(br 148
(k 8 11 0x324b5956691461ba2d98e6bb58c733d56c30b52b542315355c8abab582324569a6ca1fc16a63a84aaa7142c54f986db155a184fb04a9152c328616757a4b4ed61466b1fc61b3c16bb89febe1fcb5c9a9d564f41fec65444fb06ae53d2597230a11435f9e8a32d431cb5afaaf832ceb0e6c2d5a65d4b55196dc1ce418eaef24d22845c8976293d5ac463260d8e7e05ae8d42ad0a15e94a11793558c9971306c7a3af8b1a84c19fa9cab89720ec6aa95529592dd0cad5ee232b352a2b59c88322cca88310664a8746a3b1ae6870b)
(br 136
(k 8 14 0x106b29194fb2c519b6a713ec51633546ad441fd3559d1d4e54461aa430e8f356784c9429f0a8ae56a50b6cb31461355c533515ab0d8b2b0b1b1c2ad71cfcd6a23062af276715dcf85d72e52e7f075f2ba2d50629d514b8aea8caca1451b1ebf639e86eb176758431383afea42fa69851dd7075f9ece43153264559b08c9322bcdac5174663b07590bca8c41a5f4665d7e7a19d83b3d8c618b1d7d6a30d8e157591ba376c61728332c64a9f475f51cae7e172c70c753b6cd314e272b912a3fb24a612ac935a8c13e995a98760c5ad8d4e204b3ec53f0979e8815cceab51733a93b575ca0e960b52e69632ce6ab0fe1069f65d8cb7841de6960beabc592b29c55a56cbc98caa7c6498c133799e94bb3cfc65a96c6a30d627d3f10655a759612e9962b0e8f0b)
(br 140
(k 8 14 0x26a9927abd0b88b5c1a0ca3a398adb34c354c31aa61dc67a9a86a96b6b19eab0d55445a97a51a854e62b6e8f430993a912324c24f555060d3363ac860eb2bed8ebe4d4b1d7eaba118b615094560868ec60b55393e832aed3b5dc45c94236c3557283106a34c9790d5bc8c3612aaa164d64147794c96713b555098335a5850dc42c6a74195ad516ac9172050d8d4e83142ad6a895554c158428cc79edc5935f27229ca1aacd686354458db309950eaa3bc84a96abd2d2d59ea64b38b9146a76db242e5ab512c651b5a5a6d65a67e4d4c9354bdaaaa202c419e4bf89f65d56e2a12864d57a648c36ab068f0b)
(k 7 11 0x12353cf4cf081085e567aa15e8cf10295a870b9a8226e30b16916da1d5e17356082ee57e86db53cf44f5476da56cf30260981306860e24aa84c1be89eaeb4b16a4f6eb43b89693043c8caa552531dc68e5d5250a353d845ca04aaa4aa1acc2d9339))))
(br 110
(br 165
(k 7 11 0x9b8b549946cb0b6b244c97a64c6427cfe6389f498992cac951c459669b1421cab0ab918b931a653e0d550d644a9ab7112a255562e49d18aa951d0592314204c14fcd4b890259582bd28e18e936bb54255562b3615c546c98c8930bd51959aa9d414ed55c825cbca0546792d57a8318e419261f4b3ae5469f07955d062e4a0aaab6a745e9727951b26230b)
(br 81
(k 8 13 0x62d1d72274c564b0c13e65e0e532301fcb6e5e8e104a52caab6796532747acd05920fe504c34db3c649326ac4c9cd86c588cac0ff634f8bd2869f5c92950ca8d1e322655109933cab30f63b3d042f5062beaca66aa564aca64b995cfcd18ab4f8b3e4e5659ec747889490b9a3c44a0abe506c633f1150563a3855d1c548de2baa397d56b1d0656303190c5b8ca4ab8da095b69b4b62e54341a1d9c5fec6ab859d55b282aeab891575dafc467e173650a1afae3492e2508a5b0ca68783094d867e2aa92a8692594c50cbcad2392a74a9a0d65930b)
(k 7 12 0x64acacf51c50e32326230b1299c8cf2ae562a258e831151c282d3b1cfc26c39aad3e27e5217a9f8cd0e161861871167cac0c1b28a1986c7cad05926553f0c3478c831d93411553272ab1cfd4788c2d2b6719e4d65216551e82c909b6798b119585092954b149fa8e91ae40ea4e95395a0a3288a54648c95486aa468b5c9e61759)))
(br 133
(br 136
(k 7 8 0x61861dad5f5acf455d2a2c6872554e56469ad469ac7575ccfcb38629635c9d4b9a1eb225cb1d7e7b470d331ce224d2a3241b46dad6c68307520ec6935387f0a52a576d30ea36cfe176d3ab826db6751195dac6875aa0d734b)
(k 8 13 0x9509a9eaa4409e4c106dda58a6b947189565522574334d0e6dda46984aebf430bbb8d2c61d1db6b55c8db05daf9b7691860c39eaa52a6db1c0eb5fa197114f5fa58a7a3ad5933116b5d8b0e34aba6aafdd52a9e8d35ac50e0cb08c750d8eb25253f2621436345cf4041d8d0f735d987671862b4c3b995f25c5caa250a0ec6dba38989575c8b9b3a54b5853dad064b858d7371346b89a3a3cc6bf3d0b55681d56ac9538af916657269b16341a9d72dba18a9172c10b1a2cdb53814f715c98420d72a10bb5cb071a7f2e2b3d5c0b95dd9ee2135173715dd9d0e142830ea50a9ca194e26576b96dad456898ab686152d749b1e9719))
(k 8 13 0x1d553119ecac5c895898d7e86b9286c95a817798d0d6aa102ad0d6a23c16a753488f41d0e32b91630b7435ab268edb09ea5e56255862969eb25a624cd30b94c879648a3b24c19880feb9c684fae6d3478cd0c2145cb06d23058f2b6db145ada6918152a188ace56cf14a0b8a7ab58c84653252ad6a2835c85a9572d67ab91822e4da2db17abb15a61736718f112da6298ec90297635cd4622b595895151a5b042d2c59eb2646bb)))))
(br 136
(br 110
(br 149
(br 133
(br 81
(k 8 12 0x15517baf41803e6b09f0f94c5f9da5ca0a9a5370660d3d9d9bf0f6318a2acae86070771aae1c2f6aa839f82ad3b9319aace8e8f6f09faf736c58536265a67ea117a1652ac5d18952ab872c2c3d34c39875e9594acff06334b90b96494ac714a9527ea6a7abdb1d7c1bc5fc388315137e1f560a530c37b1f0f4109f418b88ea9d954df3fcd9550ab638ab20cafaba4f4acfc2f8648c32db716c9bd2a0895597c359966f63e1f0612a4f61c1143ba756dcd84ab2f0e6f09fcb8952f4beabc98951ac358278869565e1c05cd36e2d9d7a0ec767)
(k 8 10 0x4aa9c67cd64a9550c9a8b358eab14e3985393ec131c4f57a35d726345d8cb78bdc18b3ae4cbb1a0c193b3a7e5b4f83fad29f09fdbd2e0dea52f70ec7458b12d48b016c879bb3a7c2ce699f92ec74dc4c4f9561675ea0c29a6f4f92e43d58d904aa2556c704ab3f73b3987b5a7ce6354aca8468eb244cb1b49b461ed65ac44957b3b3b1c51cdab8b65162558f1bc9e86337a7c0a6a56c859db2955aa0c1933dc386920c258693b90783307d79fa5ec6c3))
(k 8 13 0x33c318f73d1622967b57cff5116f67cd44a93e0b26312ca62f4d6c5060d45621fc6b6c828d2a63dbc609ac5893e7f628810af6caba9506931572c767a6c518a594b67d9d558985eb3c4f62651ac435d835183fb64cf89a6ebe60c162d967c4c0d9c3a0458db295589c45a92527c8122695589fea22d43cda42c6d347089ac6721467f4cb3e6a0993252aa707b5398e26ea713753a7cc76315e0d9208d944a54c74d8b1ace7f4fc4c14ac919252d051d4a87f2e7474fa8d8acb23a12a73b987f0a8e5ce232cfeb133d46ab0a31e68e5053d0a34a9c345d1ede2c40cd51a5451b889ba5532d9183a3851e0ede9ba882aa6b9c6d2cfd1ca388317347b7b3e6a2a24333c67ade33d83d88acb794627cb3d3451d1f560c6a327ce64509712a519af0604b44cdca367837a8c97b7d8d8ac3))
(br 133
(br 159
(br 79
(k 7 10 0xabc58278ee83a5d9c658d965ca655d6709bb3d2d2793035e1c6f0d6abab8cd9bcabb38253933790767b5b0c25eae32651906554b79b16a276316e389c685c4d29b63d2ecf13051e5ec2aa8a311cb8b56a3a56ce0f2c322caaa744998669d786b30c89a4c14eaa9d165bc9a52e047a31a763c4c349af4ba4c1aece59c9ea3a584a51e32af42c2b3b64ea3654ab919a61ad50763)
(k 8 12 0x46451cc93e8b144e3a52d79226c9b082e6e3790b8d8ef217275c5d1c32d46c99e83652b4d14216a8751dc41a89e33869d2ccd9a76341d1c32d46c903098aa32e42d546d9a68b1a8ed31db3979294c3ac42ac61bc9895a8b1b4a24476e2b4a64614cb51b2420d6a474a50fab551b66aabd1565289db18bd1b2a58989903a98a6cf546a24cab3489306b2fa8f0f6706a44cc3c38bd19140a95b3558e83492e0e66b22556c309ed7c35d570629c429124a9af0e4ea8d92c7))
(k 8 12 0x6c91323a7c498b589b5c32d46c91b229451b267a0d327adb9f5a458d06afb66cf470a32d7462953e366aa1933d0a5ab96a890934f83fa9546d9b3d2c6b86b35d55b98b9d8ebe5546bc4eae1577332557156498294b6d71ae8b898cb44c9f325478704fb2c49947a311647c3893b9d8ece146c91b228d93550d658d2623a474be4de8d460b952c7413ab923a7c52a4c3b8bea30a58e8b92e2c14f9929b89d9e96c70ab2c49fb3894ac455d8e991474708b89b5c59d46898ab232b4a4ee69f9d8b55542f5622ff1360a7c19a63a7ef299026d8f1d051e7ef207f4dc4d8e9fb3ae4bc98a5c913bf82d6cebd27e8e162306cb678ec669735))
(br 137
(k 8 12 0x5ccf5293642ab4ba894b8c89496d6b32c27e533b136319262a29b67867946365271d07f24ea29f62d2ecec714b4f827d8a58b2c31ee2afd2e7a24d1918652d3b8caf5b33f13b4f9192e452d3e5cd458a4dd3b1650b59cd46ce59d7a1729b63d2d9e27c65d3c6393f3b94cd46b82d526b12e53e1122e50626c6b2cf899cd2c18aa149939634c74ddbd9e2ae32417b6d9ca4e9719315b218bcfd5457f0657ccbc5cfc4f852d56d75709babcec64834f17659c89cb4eab4b9e93927b6b18b61d63aacde5317)
(k 7 11 0x23a364c762cfc6399e6ca0c9a84657ab53667e3149c8ea41ad462b662e1b2a563a4c9a835c65350936397a24d3ec59fa8c1633f9e89aa2c55563670b1c6cfe8e18922e722b3552ae5ace6decf05ead6733d12626cea1622dab15e9b71a2f56a17b3d556af478bb4c08ccfca74f98ec6062ac62e26ab1b4d1c45e8e3aad48ca2ed92821bd734fb1d2626a4d4eab108ccfd35a3a7d473b))))
(br 106
(br 133
(k 8 14 0x12ac90b541a845d844d77732c75f63a8e36caa91398b1e975d296a3cd4b996b27acfd7e2625cbb12e5acf6c72b15fa3955232c0cf70625c2d542831798c8a19ee8ec6464a12aad385ead445926c7c3d2c46464cc6d22868a1433d55454cc56b5f89cfc9a8225268982e9732da4ecec7227359d9630b55dc4c9ea8e319475eb0e56d71524a94e26c49b1ece11da5895a3c64b09a6a99a8a916349a9c2aad92852632586951b28e8aab64d35d97157ca964c4e7e36cb99cc4d86cb257627e63a86b22953b284c9aac4c369476cb0e56c502d54e8334ee22da5dd2d479a8b2d8458e7a2f2bb58ec3572622eec2d914e1065dcf552b59f85d27ea388330d2ed927aa393da89516dad656b9)
(br 137
(k 8 13 0x81192952325ccd4639929d0abaeda62ed2b13e53b6d926d16b52d062e5760c74da86560d362834cdb8d2d5734bb7b3c5951a0db388a964d7e621712975f9889d9645ab6cbdbccfe321764d84d9777946d7c2e33f988a5c5ecb195c826d8e5ea2ebb2ca2cb59aa8aaab2d6a0444af6f32b176548bb2a5b6c962b64af86cd8e6e2342f6968314bb18bb599aea92e6ba554c3cec2c6aa315922a44db14419a604d152b523e2ebeb95dd5c2be8f5d8c934c64aed8b4b8b9632aa55706b1b6c60eaf8b59462458e9719638aac65b3712961b3550b553b25b651458d52b5053b6efa45b65775f9f85654b54e2464db44a952176956282ef16aaa54b90b6d65894ab151ad90b92f4509aea9afad6573d)
(br 149
(k 8 14 0x1b418a692551a4bb64929627302a542b55385aae5b2830d91b6c962864b144698b5f1b25a41ad8a254172dbc38692952b3753b651a63b1843a241b25ae0d1e98ae506bb08bad4cf06d92a58e7b5147b65721b46d8a8e0d174a895469514bb658ac318a18ab1a3947162c518a8d125678b6a1b484bb1431562469435115150850b222551383089af844d7eb36354cf58e2e49299ecd09b13646846d443b5d5c817572bb54cf56ab3)
(k 8 12 0x648d99fa9c2a298aa5761b2c1ac771098d7c47a63196ccfd4e83119232d99f86ccfd8a930c8aa62e45c1776d8bd5d453893f136514d71736e6e117b1d1c26e2e17d4dc5f1a7f0a397717d893545efb570a936d76b55cb4c3258a5c426ec5b8a7cc9a88b89662cec69f0e6c99e8b927a2c7374d4accfe8eb31726285567f5952e8e297174d6a22c6c7172d901ad7fabaa70f179ea34598b34488babb3d5cad42ba576aaa731473b1b25773b))))
(br 98
(br 100
(k 8 13 0x464a914731952a304fb2d473b027d8651b2d2b0b0cbb8b0a0f645166ea11d43aed7b1313dbb84a8bea5b68a5937163b6d2d46bb9d82beab90d4b47aec4ab2e271714632cb094e8e8b2dc6da4fe62a3a58bb0e76316dc496da0a8e761529ddc4abc5c2a4afa9f1a3064315f21e4d373f89b6c5d9b65854b13e3f8595853d39a54538e6cb14b53865a9cfa2ece6dbb1937152db161161b1cf6a211ca69bece956180f6bbd18a92ea954dcfc2ed7a1bc9b4ad5429db636cde255375104aa9d961327b5dd2e261512370a05a45b0a5489996224aaea40d231d489d956c2452c23483314c3bc3d8d2aa52f212567c2c742ca95d896528fa928f0b0754ef4629e275f228a744f2f31296a882f5654a847622cf5157cc1d1f2e4ec9ed45411653491260c7f2ed4b4bb1db5472b)
(br 75
(k 7 10 0xbdb7c76962f677130bd3a8b90aadc57b138e8c38d6a34fc2d1714e51c4aaca5ec4c2b97a2c65385e1d46306a344c2a5464ad442654db0b35872b1460fa4aa6f714f861c9d89cfe3a0631024bb296b130a73eadaa319a10d6fa8b0c44c955a9ce56db)
(br 70
(k 8 13 0x27c518a3a5c2c51849b5d4b131462f33b4f85ed2e3adb1195353e2748ea4c4a94f5ea8db630e336329f10e4a9261964aa7cbd51aecaa919b1b6e7609fa38cb8ed9c30aa3d7a9618651e6cd1d8d776128a565914a89d09f619478765d56164ec8e976db2aaafa3a35c15f87bcaeeb2bd89cfc28e6324d3e28db627cdb26e2969ba55262c78726f6d51aee764ec55c9fd7d4b9e94bb687f31ab1a3e6ebb89c5c6d95913edb5d82947d4fa540fea51729f4aaec6354b32d4edb21614a955d8bb6d9cec6136c714e4d8a8ced76952f45d8432e536334b5163afd954edb8983eb6c38a7c6d818e768be653e590735d8f632cb5218219f4219a53e0c2630b2616a2b0c5d4a952f54610c2c295a6d8c63486534a694db18cec3730c1d8ea33712a095b3c2cc1983b1d469a13f675e9bd872b)
(k 7 10 0x42c55d771704791c289bf561769939cac518a30a951ae428d329585a2e2ec4c99ac30a254a6e4aa8e569f13613624e97718e849cec252939ddc4618a749cfd3e052f0e7d4fcec4ac5c538fa2e68716973b087b21c4aa4e973f5d84a93f7312a1ed4e1cc994dc4c2653ec31321f6e21fd524aa8e56db))))
(br 92
(k 8 13 0xc736c23552b29d4a8a7e21631a8d139581975f89cad6d46a9436d1a42cdb1528d3a865a7c3a8c727d1adb4ab3441a266d8899b71913f59d06117854680e6632b4bc2d2a186a90a395c2d4abd0874193b44d0b519861632c779b394b98c2d3e20d3b176a8823d52bb678a8aed87138b8898c4d759151aa41fc8f5d906cf03e96798c2d469f0a6d9e165848bcf6a2c395852d069b14b85a7cb8a564ac3d91abbaf92b654c6e16a223429c8328d775f09f62e5751b0889a9ca32963aa7c10ebb518c34fe2c296835190b4fd9e3223423bb5ae89f23503511069592b4fc2ef27d1464ae264749f27ab29a4758c859d474b85cc5b6b5)
(br 101
(k 7 11 0x4fd567f19294a281ad46a92bcc34a8bc9ac58b5e32cd13b2275f0b3a8d13aeabf0b98822a173107db38996b99119e7daa8a0acac92c42cf7122c2e6295958950b39ae8d4ad446b846a8cfaa92273109fc4e63198b8c30355152b55106584716497111b5f19c831060e295a884aa9ebec99e9f4325362a4aaa56b13e84eee6899fce259d5f0c5d7e2612a5c4fa6f1935fc9cfe160ea36a6c958ccc5b6b5)
(k 8 11 0x12a8d2d42be51a556a5445edb5872b0cd8c8c79d84bb0cb505aa55873195c2c22cbb2cec7151c3c5e7613d54d7c2eca95e84ed52bb5ac667e42cb50a95a854ad5122a5511775f4acf45acc6571317a1195ea8e7e05b6aa9546af42548f1f67a98ad65629445a764f696bd2e23133d23a9eaa6be12ac92be326762f2aaa3576bd8ccfc19f515a8bd11e2f4fab59e89d9175f98cae2615d5c6a228c6486995c4c5e4d283afad41fc9eaa44ed46899c56b310a964857e7a8d5e8326be57f164ec89d46aa7d0c9518bb33ac989cc56a95058cc5455557a4fd3b0cdd7e7f132760aae259bafcfe267d5ac65b6a7))))))
(br 140
(br 108
(br 109
(br 98
(k 8 11 0xc8973670b932ebe58ee77129a537222c2a313ec35c81bd479313651e0c23a6fd0d8d973f16532d4e16b1d4f48ea3526514cd29abd262c914d98c75474b2e229cd52e365165356e273b18d50d46acf45368a8d4985ed9464a7c50a35473b0a33a8d54f851cc5920ad35440b221bb8e84326c26a8498cd5a695389b13675050cfcb6a5a7c575732d860a34519e6971d5c94d2f45977623a81c891da5dc44756a4fa533f9bd0c326ea285aa2ca649aa8ecc55a13656c758313)
(br 86
(br 152
(k 8 13 0x13b2ce2d459e1659edf75b8d2c9d85557a2d5ab714769657d472cb3b2165557a58a3b4b51e4cb38d516347146033a3dc727659d8a3ddd1d29a28e31b8a4ca38aa90bca97a6ad1ee26769a5bd478ea0e9773155065e4e175f9fc4ca3b26a58c9d7c8ef0ca6d2d061e41a4515ea0f22898a6993b2b2464ecb1dae86ad7c4195fcba8c5cecaae85a84dc4ecba3afe4c418b53c96757d1e57cc8dbed74bb885bd5db8c7458821d6b716ad7e7f43)
(k 8 13 0x1522c9d421d6a14b43ad4ba2ab3f17343126e9d2ceb1d055aa92a1d4b2d5506bd1460b2a33a88708e8306d419f56a3352ac910657d4b22649d9d552c8d620c6916b1d05aa1d4ecd1064f936b9a1b54a299a192335ab3f54851b24a299ad5a481f4eac918e66b56e2a112a29329065a4c76aa2768b947a49cdaa23ad51aa27a8da2af4dea5423a512551ea2d272251c51d2c554aa6a92a474d55ecfc476aa16f46c768a28652e16776ad274208f6794679059627879da872908e1367912ebd1266db2994a589728e8664d4b17343b29431134792e65aa9d44ba5409e794585ce8f3b39850a2c5d9368f89926d5b8ac4948875e949097a2acabd3e9722928d0b2e44ba94529ae9d424f263aad63ac1))
(br 92
(k 8 12 0xa1d8495098a0c408f2755181aa62832c52abd14322647a871d4d93e14b5da3c4fd0d1a52c546968129647d9ca88a726cb1a969fb8d0c6448e9a57154cc50611ec313629ec68327620e8e9f50b5450ea209fb895271060a7c38aa6863e9611b54275020ec743b88a127cde5c563b0a06522a450a041434b418539368327e87716a8a5a7c9b0a3a5aa2609f4576a210e3e9c4518b19f53e81b8d0c2ea31ae975549432df4bb8cc63ab5)
(k 8 13 0x2528eaa40e2551d516b10b14d893616e20b19ddc44098213b4d965633faa8b89d4255265c536b11364ab26621d43aac542b51421c446a858e1c465515621f429a7d16271aa954aa811f394096371b29942ca9cd0cce235760d3712c2812cb3164a557a13f4309fbc96210664aa49598841b25433f08b41838b256220c1767a71195520b11c67ac94a8cd50dc5aa071a89f41c63a2d74364cc4c9abe24c9b9d8b08a115598e55ab5f8986ad7d4d19329a1cfc508cf2f4f22f27d286c633d554fd262aacf0faaaa62bd5186727cb2962a39d91d0656a838d549519437a12524f93f6487d8e9a539061204b20ba610ba24a04fa3552903e9553f21a1cbd3894283a1dc56aa7))))
(br 137
(br 139
(k 7 12 0x22c9eaa2546c6bb1498e9515156218b5164b2c3555db885e9aa24c3aa1d3d5aaec4756221d92cbafcfc61ad635447b1460d8e830475893dc5d7d760935a9bb1d08eb991d2eebeb106f5790ec965d5c59eca2c4c90a12c576471395e99297abaa33b0a8c745686bad4dd02bb8ab4ca28c254509b55abb3fd956215a35c328feadc8846b5ec3655e8c533c336e36f031e7546cb2ed92079b8ae458ab5ab4b)
(k 8 14 0x287292540a144dc6be113718eb542d331af84a98b5f2c419a8344a76d5b88b4dbc6ade4629ab718ecfc9c84a90b15a8b6e8ddc7d94a5d54e2b082256556d7c5bd65569439cc766216b1d6096f0aad9e971d4a4589456b9725c55f058dc55a6ba2c2ed1232d9e970ba4856853a2506d5112116a716aa3a585684692d4e892d576474bb28e175f2726b853a35762bea7518ad24c9c9025aa8cbb85cee7ebd028d615ed9e9628659696cf1551470ba5898d9ecabd2aa355023556212f0ba186a97a3546aaf6df310d55ea04b1a5dc63a1976309785d0e520a326c93a78b8d96aa2ec1926b519beaf870d51aa89b88d51771a356f22b46a8bd2c4ca284ff71586cb4b192195622edaa0c92737d16264dc70f570bb326cf4b85cfe76c7))
(br 133
(k 8 13 0x19a68cddb3d0c49931419553053156961305ba4c58b4b0bd4a89517ac5a58b99cc930ad1936337827caae0cd66fc3abea32e62c2ddafd0c5da86375261ac3249fd682f6ca4497d77a350d474bb3b1c58c356c773b3895354648d55894d4ab1c22d2ec1856b546ed16cebda185cb5420d4345af42e2bdcaa8a176b96ad7c2c55a3068a6ac7697491318e832d6a62a8c509759883b8631d54671b8a5592106bb0ba5c51295335aa0ee1ad3137b2d62095a1946c90514a2ad51ac4c3638b50ea5aa8d4318a685434d17131865a8e76c929621e6204bdf54675588dd15b5510e143baae4eab5102c5b8c7466971569a16468a0b9bad0c2e4b8b7736c3d9d6a28d8b294f8655aaaad2c518d5a5cc4c112651ac4c516724d3e2c58623b4d07d5a9c44fd845aac546dd186204c551ae57b3f)
(k 8 12 0x50a3a0b549ac75f4756220ca31429f64cfc6491d0b5b686baed83b2832b5e3ab1499453351d0aa8eb240ee8724dae59542b151c5c2633d5e89ea4e7e1273f27e63e6d3617ab1d2427cc535cfed7432521834fa8d9208135e0c4fd1c5aa5293588519265aecab113f51b262e1acb99cc9318aa317a6a851d637316c2569a1c458b2ef34b4985aac462a7c2354ebd51cfc2b6960b5b8d2d620a6bdc18167a5b152a5894ca5a6e6bb182e58a533066b30ec1a6ecb51c5d773b))))
(br 133
(br 159
(k 8 12 0x1dca1a8e3aa9062a7d323159d1aa6154da46a9294f9920c53c946990d262aa63ac72b2614accd6ce27c3a97535e2c5a963b498f671955e9aa64d0e7a0f230a64a9bc8afd9cb5159b3cd45c975b3b141e53218e7726aa354de5037114b59d7a0b963a045e92940d8d3e124a9112c70a96a9c46164d848e8b5308d52e2ad23a1ab7156e6459e3b690718ead44d55a30ca38e9e57a2ae175465d4d5408694bc7451b255224c7514b89ceca1a2c49ad41f4c5b48cdcc9921ac77a5a8d3eb12520c332d3211e529fb19351634fd668e6559232b45169ea89e30f0f6706a59c9f4916b57d6ab4935ce889af7165a45a98f91b3db63ac1)
(br 154
(k 8 12 0x29b6755c61eb20d66f2aeaf7f167acaae187acaaf67bfab489b5c13f575884c95209e5b609636719a10d6357cd863858aadaf6f0498b69fcd8b1d8aef57b8859e8a173651ccb990655d9f3e28d4531edf6116a5cd3e3044fac763578ed0cb393e8e830de4a92e4308c53c9a33157213ec554a06e22ce8f44c127136b8c522c4da4d3f7f156899655e8b2af59549c75826449f1434fd5cc8913b897552424ca3478a389dc7560b554b5cbf913b8a7ef36758d2c27eae3228b2ae9f668bd165bca2c24ee69fa58b934ea90b92a5037133e3268fa28710d343a64d5b488fb8ac413e862acd330d7a3276949b06cf47)
(k 8 13 0x14b3165e69627b95a1dc459f02146c9a5967a3a04a383ed9696c1040d3532648812f4c9a195758cd714644b243264a12713abdc444e52163ace055a3035964a044a84f96e26c10c958d511aa2f572355321a59371388cdc4ca34089b25583430d1c75165c51d4d9431aec617ad7475261c426f0281518d527d1d0fa2a4d6c905cc753e5ea2c3886b1dd02a314d54a3a4fa4e274bb3b1c6a967b9892d6458b5c51d9ec6163675e94523c499a6d71738ed9c6b824daab1b3af42ce6bd8d2620546c7a58b1354948c1588c1c8974a28b96aa24a2a7c06ac75634b458a2ac6cebd14b6089d4a44ab06ce65529a8b1e8749)))
(br 137
(k 7 14 0x5c4c5d64bf9929c865dc4da3f89f32459bc8c347849d2daf1758cf426d72495625646494b6bc5e7aa8b141928163828d1e4aac42ceb1a5dbe6a5ac2c6cb3b1023369b58d2e2ecf09f9b8a189b61e77676389f29ecb171569af3b9a945162a6cde2f29)
(k 8 13 0x2c445ceaa2a6a13e28d634733cb3791510a3cfd3ea358b5c9f8813043bac52627eb151b146096208b16367a3cd41174758cfd522a4cf1479fac57a2c51d1820b3eaedb6b2aeb958d1c4fc6b8b8aa68f6b58cf430347409391674d88ba3dad62cf8bb4c67a8e29a8eb3ca2ca42699ba386baae5335026daeb194cfd5226a9fd2cb3834ca41a6533f58aac096c115a349b5628b5e894cfc4d4c7cda6c949624a4b1d5858cd68e67aac16ab15edad87431265197116db8a8d6218a55a8c498ab57d46b19484f43ca7f4758a4e2e09f608b4d1c317272958a4c1574fa7f473272958a8e6b3b))))
(br 108
(br 149
(k 8 13 0x61c2c859c41c6aa57d0b3aac43a98ac11622b30ba296f1630baad2462a861d41129b45a8d86063b9986a3a3852d0d5927e62d4b670ac9d53e30c52d0d16b12bf1385d042e49951812362a2546525365129a8152840962cb08166b0ca686fece4ce64aaeb502266921aba5e1c1673aaad9ee2a34f8b89d4297713ad542bd3258d145c692a28164a25dc484db0d321137151591a6a9516287895156d1625a9a5528c520c858b2a36585989e755351)
(k 7 12 0x94d05512821274119e5c54b5189d2c2e351a5986544296974185d0c0519e5630b5e8a1aa32305894767a18b1306970ba2806bb2f4aa9a8c8c515462863fa8d4554a8258c2d4b490714593656547658596877115359065965534189991185594b1b2345b8d9c314646e345b383aac6ab5914558983490a526c174892ca8c0df635189989b1c28f26b1a7ecf4185cfc29614b7965aa4a0b162717))
(k 8 13 0x286558d3a5b3c8982e313ced2e6a32e5629ea5c4c5fe8ab4cad621872ba38ad172c72544298e2a50eab135bf8ab59c9aa7f4b4392a62459e97352cf2b4fe269f13f17157e272bb4935a4ac61629735126698d3a1d1e72c1162678cf2c54a089a1c2c0a9628abab98f6785cfd17156386a318b69a38548b1c2a949516751b16163041c5536da8cae82146a1891946a9a8ac4a88ab918295535165b3ca5891d2f1a2c5592aa555474bdf84aeaaa30aaa8d8f4ba8854d4455ea395554d5b3c2e92c91566682acc59fac57a6385898354cfda620417eae37abe55a8ca89620812f54660860aa56345b3d24ac8a5c18b10815c6f22c722cda197130428ebe55ac4589062af83c394316b8355a7ca0982c71695170215b45b8a82a9b3cfe165ac41851c2d63cdd0c69996b58c3ac7559bc5e2729))))))))
(br 156
(br 130
(br 108
(br 145
(br 139
(k 7 11 0x9d93d5aa8cc329227aa1469492973d14b9e95da4a36a22c4bd8caec4ec67d2e3233e8650d1911914b4345ded86dd1711bb45a487d5e4196a6a19e9491162842ed179158cf4c3d8430387a48a19eaa6be0faae9ae32e61cd6cd50d245491a0c42754254d4b3eaa6f26ad5352daf3da894d162b0d2c5491a4e858a34c0a74b3790a361ebe19ab1a5b5c05730caa9dc0858a768a5256f66a8632cb)
(br 164
(k 8 12 0x30e45aec2873e1775b14acbc381f562cbb1a34e130ea58b12eec609dc3d2d63187498bb3ed7eca11aa7554fbadc6435eb608d142cd4591951b2c0faa3668a5a4c50a8d3ad7588d75d8c087d277637714b518fbafdec3e8468cd38a8d427de1d4f5114307db2c65462057656c45a3207dbca2e86a36e8c32edaebd0c96e85da24b883fae2b1a885293da5d4512cb162294c087d52ac596ddbc82c596957d864b2c678cb28d926189d374c28fbadb3443810cb9ec4c46aed42a9)
(k 8 12 0x45cf45dc645db5c4688b116915181f4c146857c6489d0ce28b61b7411b5b2f75f5bea2187ada9ccb16fa8951b185bf1751afa567a2ec58c60d5d3ecb29e322a4c3029ebf8b45a76a32a252b2dbac70956151a5942afad0fa8b19f0b51668e116365a86aa5847f1263e822e2787add44a96e8cb274618a1093b1ac5975f384584adddccbdc70e2b7973eede0d6952a132e3fa570e9dc095b0d74ab2cfbc7d467a03ea2e7aa335c57c11d861f5474345b757b53)))
(br 140
(br 137
(k 8 12 0x17132d3b19261cfcb2845c753b9f861a75ae2bc24eca9da2c45d745763a9dcfd4ebd0cb8ea8237e656ee2770f651424d91d5044593b6549d9e960d758e1c499bb679d8c316214ebdb8c75410ddadcee7ec701233bc6aed1a668c3cec5494337658bd14f2ed1a5add44ba6f510b62d2b2dee769be1c50e3a1554ba3676a0cfd4edb2962edb6177576189daf4c715ecf1620d68bbdb0dba20d434ec18eb15189daf5774b6b8117795ed6222c8f572f651cdcbba3a614a299a24c2aa74afc59ac66a8451926d758835de4a167d2d9717)
(k 8 13 0x5eb5c35e2e5a4b0e8e7ea358c2bf6322e8f4fdba25ccbcdef60b15eb76b64fd36c31a302c65546aee8e9f8695f5bc9d2bc4faa22346bc862ecab51275462ed27838b866ac4a90de11acd29693c1c5e76cb28a9e8244b220e96bb0a1873454ab051a6695f05ac37033715228c1552621a5551e056b4b29651ac73b65820d7a8b08b50cec4182ec868aab59bd444785da35433fa596527e8d24e778313f6696a4757b4353b6c3029fad5b6fb))
(k 8 12 0x2962a577130a5a357650d86db143a58b28cfbdd0d86dd153045b56bda86a751899592f212787a996127b794370751a5b2c1552f7676e8b3b7676c727adb89812661ad537370e25099aac89f6dd0e1b29143045d0d7b1335ccbb88d7226a5b2ea20c336cbd38dc450db66b8a5c5d9751171544a8b5e260c72a54b89d45967d9e8a1b6c1674fd4696cb8689b96f5946344dec9b28e2a62ecb18e59ca3137bda968b5e89b0a34598f5313d65c5cb78c4dc4c749916325373f54c4dbb1d)))
(br 102
(br 148
(k 8 14 0x9f24b3f11161cdc496ba06b5432559dee6a2a4b2a6a1470127d53256dcec4ed522a4bdae8ae84fceef60b8a846b7b143894ee4aa917ad36d8cb56c569ba16c9750dec59d9b161a7a5ef60c192a9c59ac70f3b9ac4c1835f5e9ba0d7ab81f562d7adc946e85eea2abac5436115a56d3b55d4217f36391bbd5c57ef628c45b2eaf3b58d566b23113227552b428d135899154b766a2b45093b0cf54a86f7016d8349ba6dd5e1b43)
(br 128
(k 8 12 0x6b4810535994550d2686db2ba165bda86a2142a294b3fd9687130c350996102a889ba7f51aba84cb054c5d96d3a99170d254cdedb0a32cdb789153153408b2e7c8146acdb75f9dc946596330d4245c9fac651d46db1796154d13a2aab151957778bb4e960ad2c6a16dd242ccc36dd7c6dd1e862cd572bb371466793f4b26e4694967865aa454ab4af27eb34f94f4dd874d898b086fb3acc22c7fd59669f0a3ac56608d4fe0e2ecb0b1acc5a567524a89671673e7959eb51a2b4c39675ef1eb34fb6e7719)
(k 8 14 0x17adb2763ef063eea7252960cb20e962ce77831494ef33436d9f719135554525c32350891aa5ba2bc3fb2c2467f24566e11a6ad8a355b264a2ae888bdd86773f16644caba46a5a76592f2a965c5c27c3075551b2e2e29ccb549234ec9103fc8d969de7c555123e850c8cf60b2771a51d4892323b133fded662ab3b2771330657d4e2eebab2d1b2363d26324942ccf3191178cd2c65a9219616542b392bec8e8cb16665b235392865aa4bd286b38cb4e8eb12926d8a49498cd2cab0c7a5c4cfb050d44e1928a5a0c66cb69bc4d438cb6d4e2bc0793eb4e9252491d5e2eb1050b1d5689b25116e889ac46050231d62c91b61a68f30eae77106618db518db30c4658f2355a847dabd5a0a49eef74f0b7deebf2317a36c6d91dbdd446ddbe934314792892a92a15be46e111989c4566cf)))
(br 110
(br 145
(k 7 12 0x65b241967f24703350c72f522548ab35d17588a30cb8bac465a2e63a75933d116474f2122bd9a862cc5d8523658b951474ada2ea4ac55231d530b18b8a163aac54b2d92cf1822bec15e8adaaa9d0fabd161ab8932ae9f0a146b1eb217750d6c05550a345e9438f30f3badde68ac100abc3cee8b5bbc8a2d6d3b19f57a1aa66b29)
(br 137
(k 8 14 0x2467e4462f191199f834d22c31934b14b55e32cb8b851982a94d6a2b119663a2e4de222f4c90915e865825737654dd2e2eb115b5e845e977965aa632cf050a229f4d89b6784dded8650c0c765dbeaa0c4a7d26c128acbb3d2c5152665cee6a18614ba2b053e33caeb2d533509dd156224ca2ac5822440cd9b6ca9ba5ac4b3996a96794331649b075761c5c568cb54b1e33010c1548c12f2a92f7672f6545273b63863d6c4ba22658b15edec31f5b5ed0c6092ebd8c71672c526bdc3cee6b29)
(k 8 13 0x2ac57decbda933780c5c6485ea1b2960c7427495157178089fa2d2666c4e93e2759eab57845a4422cf2cf5ec6460886d1e3215f011625498263a4c0a96798ef6afd4e2e4052530251546b1c646095d63a6b299db2c8e865c962e162cf2ae2c6aa5ec1267758e0545b3c051d2021231702f523ad8b9e428ebd48cfd6209b588589e4a92c227ab2ddece91d68a9c0c5d9f19a5857c045ec745485eaa61b29055f171749848ac460a4c4e99eaf4a81e55ecf5493d0b3916913c952cf5ec6686d3)))
(br 100
(br 83
(k 8 12 0x36e8f4b13f8ca533b15114319a59f610d658572a2696d886b6e3b4b2533b51e0c7da8e28ea8b6e3a152fb02a3313ca8ef628e7edb92d4c13da8a7f1928e256a25ec75b743065aa57a147190bb8c8a89e44c49734a7536c71962eeb64667aa8aa692152c39432a731466df3d23a56e7a9b17b4f95b2628ed455223b5156e32bb9f8678284cb3f9e929bdaa4262955493d38d442d9774a6f7432a2ad93d489315ac65b7131699e93b0bb60ac3252f628d9e9ed2465d4d7a4eca59f7530bbad951af84ea85511515dd7e9614ba8aac509f6a31513e86727542bbc3d258f23)
(br 86
(k 7 11 0x2bca58d3a9b2ce121a28ce16d9196391330c9b0ae56d868354a840c138b6e86305a6196c10a961a853b2908ea629d51e2e4658eb1117558a903bd2d8e9b898a921a22e7f4d9dc434a34dabc1ae96bd699f628cbd43428d5244e331765822731386ca45069d5d1e26250d0d46571898ba3213b5728cb5929a4ba869a86694e89b2f4cb60c75b6cf)
(k 8 12 0x123464465b6cf0d35ea1a1dca1048aada6bd1425eca53a28e286ab52e7b17051a753d8cb1d62d7095296a994ba38a91524aad67b175887d0fa588fe952462f29eaa692bd04fd1e330d24626c57aa45ab4e961a74ba38156ae51a54b5a8c5d76136a526291a544a97ac11362ac9b0799eaa2a34aaa454d0d518dba88958c8a31f552b56788307d58a967b0aa6d058c8e4a7f24688891ddc67a7b4ba4869cf6a6bd04acc63a2269b928a8c75259e85ed36a194b6c52e3252c4dd4c9189f9da96bb2a6c6ac6a252c69d4e8e34d370b1afc8c1aea32635769d4ca88632a4d32b94b4b9ec5c26ea6131286333da5c353acb)))
(br 112
(k 7 11 0x4f4cf056d1d526093d51c23552cb0c6ab67ec15882b5825ab6c2ccdbb19631b757a9d1d9f251824d5629e8b2acc5883cad5496dd0d9f1909aa929d658b39e8af0cb2cac44f6c61978d05296b879ed84a488b65ac6a6b32b64955ba9cd59f23)
(br 86
(k 7 10 0x27f5918954a87530369537b6da6b2918e26a69cff1a4fc1b6caabb6ea62cc2a66d6dd7c54ef3359dc9459db61d471187b911a4f9440cac66a595ad2542beeb3548c64119499a74b1b6d68934ad0eca62c49a6d4b1654d5b74344eae2cf4b65898decb2d0c6b6ca1445a75a4aac68b19159b3cd67717)
(br 78
(k 8 13 0x11322624adb50d5c459265569634c9ad2e26cb117a995334e961679a99422e599ad5627112a689858c4cbe185ac953aad9cc2da48a54c9a892cd6bf79152c2da48ba26378a12cd576749cec4a5250c2c4e5292dedb61627f50d51095cc9531127725a98aac4c4ed4327695a2c642aab354e77259a82ae76b3050f12696d8aba6f1350d86a10d3a987755696cb8bdf488834ea655e87318ba4a4fca2c5e321a416b1765b4cc0c649287f8b865c5da6277818c9670a444286a6889652a252db09b34c5c252db1962852636d2b17a28dc1535ecd3256d9fc25e26c7548b332c2cd32752268b9a44baae59d2688d54a9a77251574f8b3a7e8a1fc91aa8cb26cb35562e54c59aa73b929640d317159a9c95b650d86a10a12ab112ca566b9d059c5d259d84eece27691aaace220b355cec69c4d975d)
(k 7 13 0x13ea7276b309f899b4277599284fc4e322cc88c64ba950a1a9f139a93b01cd94c3cee8aa1143b285148ab39ddec059d54da919dcfc4eeaa2cca14893b6768b358c93f0d2aba7f5326a36ea61fc69245673b929111135dceca9a8608b8305b6da4cbb9dacca293b928b3cecb3aab4b9ab2e2e27c3593e465b654e2ecb1654668632d11899674a4ac923259daceba8d))))))))
(br 134
(br 108
(br 90
(br 109
(k 8 12 0x129286a7129a1ab42ce66caf021c48594f6d336535f2da6681378188d7cb690b66ca461d374d95d54a98bb2f42df53afc4451951a9d365629c212a229caabb08145ea285a86d18ed2c8ba5225381a18afc44a8d3468c5d1d468889512a35b29e9b2b47427cc3ad957a1ca537370a7eaec62c6afc454d14db1d1eb65348b9114752645cb7a2ea31769323a24e23512a983830537aabb088d37aaa3176932a98545ca3b0a8ba8c604d18e8d188a4c8763a5853b245383aa7ca768c768719)
(k 7 12 0x8ca0c444499aebd8c841a7e3b0b2168b9430ada5c2e3215f5c6cec9296af8c3a9c4485ac632ea63073761d36569502532b41b2ce361b3422f53152a3c75961371d4a5c6058d1e61e7eb9a5c74aaca41c63a64888902a58ea9f5c864cfd971985815f42eea552bee2c92a25450ba9abf111524d95f9e8a9cdd4ba8a174d19230c66b26be1fc88e1eaa13f83302c39bca656a3))
(br 74
(k 8 11 0x296a9b2415365dd66f170bd539865445d51b4d5088d4dc9f111a8abe2f5b15344daa311aab0dba5b436cc3668c329d435f0a1ad96d50e961d46d986cd186a1afdd4446bea69433238309bc89634fec38f2bea1e06b35564cac5d622a68d5d8e8e44451ac650b24458446a2830a788a4f060ad41ddec6dba58afaea15fba9c4c156b24c3a18b8ab4262713055a1c4c132e8ec90b9418307a1bea851b4d28e296830b8a7e97755cc461719)
(k 8 13 0x4eb6e52a11294ac52d5e54a75962172b4a495a853156b241a2e38e8a330e56dd08da68c1d34b1946c908d5c91d56b6e9608d5c9871da195f534cd2e2106ad16357d06b98ed0c0a7dc6c71d5691108d5cd353e64d2e17191b6539ba50e6e29a94a845182f475c3a8d86dd2be18633617839484a6ce20542a309d182ad4db6c1feb2cd2a8a337456db651ab4eac9958cd041c2ca764d0c2c70ba5d363355068a349b6d94d5082f5c71d4adba1974b42c216af985a3d8e962976f42d5fa1c745bcbb5d459e8e85a2363a5d363345)))
(br 102
(br 133
(k 8 14 0x257352c655e87293e4444b9958a1ca52b5aa4a28651af4a7c441731150eeb29053dd57a31e232b28eabc96be2af293032baab242e67a2b6a90cb518a35add42e4cb488adaa56a15661d6e6b6994b4c16ad15c8b914e68e055e29c5596ad112aabae57a19ca9152b92c6324b951d3e234b29e4a98b073558874444aaf488b2547832222d5555ed8c47596c3af84e8ea5eb4cc317a61d6c4469e19755986a7c46b65a6af839a9632ae5157b1d0a334d7a0972757ad3abcd41a3519a7b52a92e58c55b4da21076316368ebea353c46961a253b1e63e6aaf05aae63a1329d15e759ad5c4e8c7cd4075c0e353dcad7d4e157b4cd572bda18d15140ebab6195f476c6cb13526a9fa1d5c4e94e6193d2f29ead5850c745b1c468f19)
(k 7 12 0x1590a5c64c948c741974b8ea5632e331102c71da5a86db8c84de2264d4e564643263a32c9ad2632dba3a9c9b85caf4ab47428489c0b0c6993513e89286ae30d7adba182ab63a8a6a556869f26a54912c395ca42ac4766e55dee3245c948b32e516252a12bc8ed5d5743699630b95dda7370d39ba3b531290a2a857b193483497b198ed0db617a59d4c37622c395b3ce3))
(br 110
(k 7 11 0x2c651db451951ced841d746b19471910e47454c64c3a188330c6597230e235114657ec620c3a90687326a661dbe56cf0a926b89282a3b384ecd6b21938161963286ab0f359302b189d6189f2ac88b0eb232c9f09a98f114eb0f06a395ca4c094b6894ba896352e8e2f6862ae51d1e4a0bda1a8e5222c4392b5350e2ee3)
(br 104
(br 109
(k 8 11 0x16b1d16b190b546696464b3d5b2c55e8e0c6ad622a3c64b1caeb6bb26eb1a3232cb7accb0d8e565044951b3715f20cb3b7caea62944de3b5716a325374eaf686cf0d39b8b32a363958555374f8b0a94af8b6b5a0d5e8729094a9525608cb196ad1632ab1abd8c9554945e94a9125250a4a9d6489d2842963a2b63293698bd28494a9620d4288a7ca5a8650c19d4abd2c6a5c4506a710646421d071da58488cea7a1a4d6b0b)
(k 8 14 0x12b34d370559775b15664c2e57551435591769cd42835195947718a0d1e17250a0ca5a609adbea6cf286ab2ee562b743718ab0b4aab2b3a92b92b2413594c2d5611d9ab2cc94e8a1b8d295eb4eb287131a991949883233631072b2b6d35d8d30d350d5611141d3c41aae106755edb455d0d6b1d1164d5119f9434f8b896a751221d56b792aa05f40e0e6a9d5ec66167189f58c64a564652bb195b69aec2ac5b5a7358e9550ab60856ceabca448e9229d5ecd6330b09d8eb8cd60859c6ab1727f31e229d08ec2e228d07f8892b4c6d21313fc471abd085d3633551194f87532c889968d19663a7556233471a609a045dc572513ae345b4ea9d8cc2d7b350d35d953126445564d5714457b191921d57a5b6ae2fb4f88c761671ad4f34b))
(k 7 9 0x2acd31a69516a4fc5ad45574b12952d6a50c9fd2ca19571574354e2f891459e8aba1a16446973169af455aa614b4b88819717a9852d26875f22214943ca96d6154a5ad2e3a31acb5249887565a9258706a309dabd664ac9)))))
(br 124
(br 142
(br 165
(k 8 12 0x1978b0795e8b7cc57625597a30dd4a864a8cb292691529611978b3fd446e85296ad92cb496484c5b288b24197a3b3b768e9ba6c525ae1a2b516addb3cd49f851d6a2d5bb6117b3dc583052b491a2bd6b879244b598b4c3456a608b0e5583034f62791a2c92d6da1a36d58468b0ab0ec5bb655e85b54ac92d42f546dd6c86cb44c296d616cac92de4fecabd17b2de67ecf8927f83b2efc2be95c182f52ac9b2e569343)
(k 8 11 0x7f0bd304b56585a57b3f15fa386096acb9f9f7162d3474dd66d324a4f416acb4dc5ebe4f465c5d696984dd7cd318bbdad3474fdba60c26f069ed7c16783bdb4e6f5329225db226c6556566c379ba6999f3fead7aabaf8bb8d5e7f06ab0ab365637b9bd0c175566f68b131255a6cba9838898af4cb69ac42f4fec386cb2cfab7cf45e98765925c0d66be1b36f16f5edec59a9227b6f19f2cedfab0c37b5eaae8723))
(br 146
(br 158
(k 6 9 0x14932cad085a44adabeab9189121654d85922a43cd843c83cd65454eac42ba79c8991379629169af457d2323f16dd)
(k 8 14 0x9d9669d19e32464e36a6ad0addbe46554306b6a9c8e16624ada174769af4196d32bf47b1848af6a62ca85b24dd9d81c6c2d30a5246e2b0b2448848b2ea64d676ddc1a8c6496a30464b2d5a28e8f14a0a6a53c8d348d55ba28c42d12b514769a16915e84eb2448d3a3537d2c22767780db422596c93ead432596ad01a689b89f73a57c1659635b4f164ed3f2b69b1226256ad3aab742acfa858b51acadd1da6bdc18b51925aa74ad16a1226b51d3169af426c5eaa51e4ec294f226d22d3aab76eab10fe3c90b4889daf6abaad82075594fe0827f60952cb6489db242d279d09a34ec8c58aa412b23c2a6e596c26045126e7958b4d7a4ec9dab628a4eac4fb9d276af858a74165626157a91698cb27464922b154e2c28d622a69da6c5897ad348d55bb59))
(k 8 14 0xa2838e456d85d2d290d3658b6aae871726245c21d426ca2c50a74aa8ade7517ba898e7eca7901e4faa5d5aa6be1579f116a5ddc55dbe862ef5b57d4b0a9a473a33eb49e6cb878595d052b2d22122cba2cc5a7231551a62a93a15b55a5b4647350b116214b8b9ed0c9eab2b1959a1cde2e30c26a34f3b5b50845d4e87450cb3f97b69d54ab8bbabf5b19daddbd57e0850aa45eb4efe45ca19a6bda9d64a1943ba917aa84e96ad12aecb1424a4aac39aac40abafd6d42a185ab44cb9a865cd4a9b4eab4b2926c986091d5aacaf9a627d6fa1d6c366cb4b5e8af89169a855565cf646dd)))
(br 128
(br 110
(br 140
(k 8 11 0x47a55411624984aaad5f351479a9652da12275d4cd563358ab0a39aa648b99ab16b94b0d713f839aa8d639db2c9a8b5132af8b8d126aa0a6468c4556595451173c888d9cb396d88c5da24467f35589410b2d2ca5d5d262c4a93455f35a1b4c52c3456b458b8abc5cb2d76221ababa86c333c5898eae93b0cfc3acf4b8bd16822bc5685bc49d9e971757b3c55e2ec3a68c713b52cd652d26c127ea5b2c4889156824da2751263da656a2769954b3c2b6afa1b0c2bc67d2eca53c33eca1fca3b6d2e222cb4b658bdb0e6f25c12779b3867e1ecb4b9dac66b13)
(br 139
(br 149
(k 6 11 0xcf0af67a8452e26a995319f135084fc4c0de1ee971357b3ececb17bcb81ad5f4b5ed9eab041e1cabb3965af8162cb1aebec59f4a14d8aca8444e8aa0abf679a9835ec6b33e86c3)
(k 8 13 0x16315e58dec25536446f62cab1a19111594ca22cf068d56225248b0cd55b445aa56cab1a5b4ca19a634ef634e962c42bd9e61d94556f7114dc4ca28bdd1552688334b14f6ca514b5cc9b5865ec30f6d34f1659d55bdd5c30ef62f7992a5374389ca456aaa55526515571562223d22d635515e2b46b2ae5ac44a2a35260ec244d6af678d712a3b55d9da661d4b9d8b52c40ab4aabef62cac195377a5b3c589560cfaca8450df6f6c3a182c6df7b3062bef7432f624c37b2ccfaacec59416aa52c6cb55c397905aa4cf256d96ee09135b3c67b2c578d5a7d82514b56581ed65baad435876af67a4ece19eaf0fa59467c46aa9b19b33a156227b5899ecbb7d2e2735))
(k 8 11 0x15d4d4a12c6a9d9c46946ab14a4d8c3d4c4ad044aa7b37a88a0d9e6ac319e6194d137a8b0c2d6225668a28aa9a69532dac38cbbfd2e6b9d3e94d31c548af4ab3c468c1e1ca0c466ac313515b4d3f8a094b9a86f51aa59ecbb38a92b22a69b51067d2ede30eb6153a5b3ca699ecb282c3b3cd543130a358c51aac4da6ac395854d7450c49cee8a27ebad1061e2367bd97ba184bb0449b46761861555960deca1b1eab350cdb0f45b395d285362834554861e8b679acae2729)))
(br 102
(k 8 13 0x11352c44d622beb5888162b388d7e6f2b11342d2a45d6b1922e22f552d25aaa4596d2236ab5d698596232b9bca4286f60b2a26a188b4e9611a3f81b75aa158d968650d594de5657c284d169a17471661a2b1b196d59d5b89cee3242c285116d833eae286f7438bb4e5345088b4e960255437bb2a34bd942a9296d3898c1a8c59abe18711548113c5d2ecb5157d1b37958baaa485888b6e26d3949131b77727f0b14242cea52c6795b4f93761c4d0bba84bc4d0bc2a542269f6894b4ee2e166910daa90c3899a6a16dd142b74989a761871342c3b93f50827c92b96cb6f0a2bc9f82c6a14ae2676b330eaa1878758e8a8d8cd342250b9d850a352b9b828436cae6f5f14254ed268b4d6226e2bda2d3ac82c54285b4c55da62cb5f95cde5325)
(k 8 12 0x1a689d74ba9192339d5694122719aea042a8fab10698438cb5dd9e274b8b844edb3f226255566756d58a76338519688865c4e96948a5a836755459d43a5ab44e852ecf655551b8d093a58bb4f96752d577d8b944a58a9b2d620e69d286b388165d2e26a522e196a184ba7e77132764ee2717aa865c4c26c236ce938989319655d9d5569c5e9625469d2c14b9da6ca5a4d3e19f7b50d871328a2771a196c7b6ac632c126e24cd31a634cd76712657a3c1e5626dacd5a32d2b34c2e51a42c8d9aa5449869a4c3b8a5aab2d1a54c85a4cd34eac56a1b72926ab12a76905ef02a155db6615633710b06da345e6cab159cee6b1908d94965302b6cd562b51a20af8b636a36cadb9ba958325)))
(br 136
(br 110
(br 149
(br 97
(k 7 11 0x27428ca5aaca466eaa2f49f09becec68bad96703ea56ab5b218bd19451a54d6d908bad88b3565573655d9ede22c9bb644ddb26b33ef69b0a15f67a11494d74c1a8295aa8bdcdd3627a9d12ab1094d570e2aa959bb651b51226286ce0b69b6aa22eb729588b3aad9f35)
(k 8 13 0x17b291555eb649eaaa468a59ec5cd4cff5125220d4b5bd9f350c127652151aab056218f556c84def6a5abc5053a58a54c767a6c9b8c62aa9b1635189852a84d718e2cb514898752d5433e273514e28c9ac4d9e29c4895095c3ced353122971315189d5562cf0b7c4cacd8eab291622beb1aa8afac5ae33e953135f50cf4aa2bf550b6e0d13b496f59eaa58ebf290cdc4d63b3941aab3eba2d55d1365a846a8d6319f13ae95f9ed9cc38a3afb5c12b1303eade95b19832536f89a36da28c5bea61167fb1a56be4a4c1a275d18e8995f0aa24a3471b1a56a3556cb2c0e7294684d6bf2925258e0d46ab))
(k 8 13 0x2ca49aa6147ce9f458d2654e8f678e8a3cd4519654d6f2596c66b8c8366ea5a851d1e6b19183518b3abf55b1ca676cb17a4f62e5b428eb19aaf43471667c745ec4de06ce1552d57ab19e858a6c2a849244d6af13558a2cbd67c5e96d314b177a5b4e7a2dabb97bb389b0f693b7d2e6a26b51135a78b6cd4127bf9a8c3cd6ca31ea367a5b3c2e4752958e68b663a0b5c5c5c45e7ab114b8b82c526d18e89fc5cbdaeb645e9a22978b297674a9172969dd9d6a56d3b0b1bc858e26ce0b549d9eb656d7931367b2d2e6acf8c834eab7b061eaa13647aeded8e6884bdec61ef7559ad3caa9671553599f7b0bd31d27879acec16dbdd3426ccfbdd55638bcde5313))
(br 102
(k 8 14 0x518b2a5a9d2a50cf416b0b6d9671926e0cb5ad2c6d9965ccdc2d6a6fb9e842d3e23db6b90cad2db662e267d8fb047b6d72659f7752167de169a9510b9f9b63ecdb9e8951b6b9a6ad444daf458cb640c74e86993a7d5e4eb198586d85ac2ec7196c90b059a36573794834e8f192b729a280f2cb55d2c0cbbcb4d6319227290ab0aecfd4f36c3f98e8bbcc4c5ed4b2f33f55b4e330b9a8d31b6d926a35a8e179b1a2719a7c2e3ad1)
(k 8 14 0x6dca555464aa8a5c4c0f65dd2e26cf153aac2e5651d0b0b13e869d2eaa0cf89b073a9d03ad3e275d13e67a8e52d132e6174d8c8195856dbec588e16dd5652d10a94662627e8d2da8c97db66b8c31b7195c825694e0d53aaad432d5644e52d300fb7989aeeb61960fb6969d2e8e16a4ed2c18dc0979b69e4b6a741f6b6b5a5b4c3a8f208f4f1824ed2cfe2ba7d5ac4e171968af42da65c4e6e2a33f36c5ab2e9616752b244f6be32e16b59889e94b4f8a5cc5b6b55c93f2f4051a7d730b44e7e226a5cc5b6b58c8366ca58d5318b4c562d3a3d2c9b88ca4c2763365a58b517a5e5655ac65b3131a61355ad3e8251c9a9754e8bca62755acfe325b4a79d420e9ea49493ee744a8c95295353d6b31a5c2da31d)))
(br 140
(br 110
(br 137
(k 8 12 0x9291d9f9710b2e2eae0fe49ae365a5c5e7ab12e22b74d4889dd9d8e0d77915e5695bae8c489d56d2ece9368831c58d9f3a31367c0d2c9d8bcdec68d9e97650d6a1987162d35e826c93b3d2cb3d0eca0b14de1e775b9a84d6f22c73a59f036f1360ada5a4da20f2af28652cee9b58d962ecf02c6cb4b8b8cf05c89548a2cd1b2af6ba14bb3b3c15268a3468d962eb1028f0e8b1613452a32abecabda294b5145c69665b453f057d9696618b2d2c2bef35765c5e3ad9)
(br 145
(k 7 12 0x8ec945ab449298e688cb2ac63a8c639438bdd49a9a263865e1e2f4bb28cb55c45f16514afcd6f34b020d7b9aa8d162bd5743b795d26a0bdbdb1f3558de4ae8c7b2e8b17a55e7d3b9ad0eb6cf0cdc09171637922ed7658bd063b2d2546d9048dc57a1874fd2cb1a96d7a48c0ae29104896acbb894529771b2ac62f3d)
(k 8 12 0x4d68e2f7354a822d225a8cfa2cf3352b62d5573d5eac40d77b15e8b8b98e0b148a2d7acf08bc76ea2f517b289bc76f64d8b2af6b6d906bd1c4fd8b3593f33d5783518afcfc58b5ec62d5450c0e0e8f3513f45d2659467cd6f22eb3fb19ac13f54a8d624fdb2d7a5b2c1710f3658bcf42a66a2f2b3cd4f24d67e2f2b3cd4b4d15a347588358b3b16911354896a3cac75a17a2f5526bc0c5d9e097688a795717b7bbbcd68e2cb179eac42c5354a8a2a6aaf26b495488bacf4b152594a5cd5228b5eb3e86d3)))
(br 108
(br 142
(br 90
(k 7 12 0x10bafa9a21f2a32d6242d1361814675286875cc2d3e5ecfc0eecfb3a1620d232c459d1a4fd27135d898ac596d118351a862cf4b14665ddc5d99609358b44bda5d962717037b2e7e8994f0bb2e44f926d1b1d2ece4fd4b44e625c4a717b53c4c5399d5ccfc04343a9c9f418a749b4686db)
(k 8 13 0x2bb5157c61c5c65b4431cd1589791928f6dab429713b3891a26d1023e9771538519886da9da22514398cf516bd2f227c4f87141b6d72286b168852d06cb2971708365b453a1a313131a588325e86db5e4107634f852d3e8368943171b1d2c1434c697714192f4f6dc2d5a15e58b44898a1dc5b636c2359e5119e4f92f712c5a2ad0835c844ca3b9176252c5a2bdb29d48596f2930ba1861ecb49a58c31a2cd14e68af45261650db6adbd89119e61a746394b6893e15da09a3636dab459c0a28b59cab91488bb36da2bd418525a132ac432d62d118e8b8cb68a74899b608ac16b9872ecdb68af46d8bc9557a2fb91167b1979c8af56236c6d821e86db22d24859436da26bd608b1d7682087a1b6c6d8b1f46cb1368ab51b45))
(k 7 13 0x15b296618691628d29cd75dc8c6b971ae9658bc4c3493f9885f5896561d3f1712e3654896558d8d5a4c448962955cb6c0ad6db24e14a9891c236d17588db2c57b715a86da9cd110b56b868a0ea910db51436c6194e5910a5742a119658db6d11a2bd142618a16db245ab869acd))
(k 7 11 0x2c467acc4ec499b5b6c114719f3b6d824edab10ad95d2b52a6dd0ecacf9aad4468524b2db09fced660b3cd965423079b1a38565cd5621436da9ca49b6b19e848e92b3143a4a76db6789d16a27ea365b6e16cd)))
(br 137
(k 8 11 0x4fc64c5c4b9522bcbdb2e6a2bc930d6cb68d44a188b32d676896558c5b4d3c5af757126bd937438bca44dc137a1dee2e9b117346cb4b5786b14635e753d0f2519a7655e88bb24a89350b294aa55ed165b3c58a8613652d4130687852963f818a9537716385ee6e1719e89f9c6ca93a5d0d7a17119f65a18cfa8d2c5894a2cab1296a2cb68865d8caf2f46897a651676794b5e954498f64d849ac596b507d65a4608b99f792c9aecba0971068e24ced0ee36f2e29f8bad4c59d7f6894fbadc73b51a5a9552d9)
(k 8 14 0x30425562afaf460ae2d908bb673619e5c5b3759bdec6ca6c6796228e22ebeb15eaac4f67e304fa02aecf814fcd14994747589170fa52aa44999d3e8a2a2553b3b459e59460eda4dc16265162a5b2d273a7d049cff0654549a9b5ca3854d1d51b1887546a7676cb2c4f53f549a21164d88fa5845af686b96788b32c60c4d93f345979d0cb9be2e8e7d1361274765b5c0758bd868e17a8b917b0d1c689af166bd2ca389b2a4d118235a2d26156d15789ed2c55ecaba98bafa968b5ed0d62d30c19ae4a197610d661d266a32c249ada22c4bc8a958d267a0c7559974918655ae46389522d5e16b5165b459e2f29e82f6f6a3a1d4c0d750e96a30d754b2d4a28d4b0d14f6becba2d25b323))))))))
(br 142
(br 108
(br 155
(br 113
(k 5 8 0x514b1af6a5d5427b9d2b331b297baa8c1af755a5a6c28ab1b59832e251d969743)
(k 8 13 0xdd0829ac35a4dba8b18b49a6cc1a924d8c94458a5b462c667acb024b249f518a35389f5ac27d4618b9317cc6c95d827caf6e9ac13ebd8b8db58751b74d643462c44878318abb61cac3160219ac52326fd8ba118b6535e17aa7d3d8c4458a0be20d9b199e8ac99ac55ec3351e23e9235f69a6c660383a58572fa93029c054f7b5b6a6345494a4ae8c2d8e53190ea45815ddfa8ceac54982e6ea752f69b0a962972a3c185f051b152f713062d6cdd7953cbd343358b0553c0686db2be5c4b117148c16b218bafac4a59b6c58c32f5223550558dc63246575233711755485eaed2bd1d7e2257cb89a25eb14bd93626c549ac3a9169365b74a0911614d5b88b5314d5afc66f265c4dac78312268858b4693050d1628d1afc46ca09b22d265da9426cbb54b242b50a17c10ac54bdc462c154e4142f8eb834db6e0313))
(br 149
(br 110
(k 8 12 0x6b15f15c546bec92f6dea308350d3e44d3620cb6b361ac379debf8b14a5897a530c5378a6278bd41d140534b907af4f95557d7b710b3e0e9a32767a094106fb7e4c17d7aa8e0eaa1bd8b5c6bf8751c2c6299a13ecd4190b898429aea92c42c501b68c5a8a7c60eda16d31dcc5f470c6a70c937860f0e6f20d3f0b51b2c3b83ba8d3e29422cee9b0d73ba8c2c53615cb896d6b9dd461faf86b3144f8a322f370b1461828b4dd7c299474f84d9835f4593c518b8a8c305169bafdb41ac2c8d6b1151b3aab134585eb142a26b3ee0c9496707b5f289653ec2c458c5359376f51e1cde09eec6bf2911749504a0959d491613f73a8db4314ae1f451a6cbd94e17874b852dc435852b3617632aa528a5a2a2d06c3)
(k 7 11 0x15f085b6d061b6cb51a27112a257d510f62f5516d8db65a8c2eebf13888a93549f80d2c54881195722a58a6884fa8c4cc4e0341151a587daf94726c89c2d5f988a318611b852a546cb0a8d7d525ec4d8a20cc5028cbf4b53aecc31112bf3d2ed46cb869592a3b3304b2e1c50cae965a8b15b74b059d4689e1e8299026cc513a8f0e31451b2cd34d113c28cb3488363d7e02c9))
(br 148
(k 8 13 0x9f6e919093cd96bafb751620b9b2be6b4d9c6314c6b4459cc7d8c58e8a58e939b41856a0d49191b18b1cf75ea74bc65b74301c70ea362987306be23d430a8ad25361d7151e0c3235fa1b34b89822869f18285b28c162943a2d6461860d0fab18763418c12e399514c28c7a2d04c29a3ceda73609f37906c309bc19063678b171abad38337a8f0e32c58b0c3166fc3a8ebf676e858e0c282a36ed9c28cc31a2b14e8b91734366865a8ccd2badb2c55a09faedb46dae486a62cb42dd498a861524fa8ccd1a2b10835689f2d2a89d57264d96dbca8a30e2830db41b4457e62cb07d50d3e50c3aee5b6b9baad4181b3b2343a499650c5e93f676ed1461572147676eb16330b)
(br 152
(k 8 12 0x2a603130b9315522bf136889f80c2c898cb40617551525e84995fba962a9659b62ec8099771718a1a1c5c97aa3113628a9dc5731102eb43b38eb714fc06174b0cba585497ac58985497b13152afb2e162969b136a5d0df228ca18a385d7c629c62dac585d2e1a2a4db09b42d8e2274b6555299062c4e831718e021d6b9514a35d6b75a8c4d520f29b71d7e02c928e5b5262d664f2b47b99470b549e4c16a75a3dcd962e4545aa8b84193d5ea9ed60a7b5dbc52edf4f2eb5db8b6e8632d4b28e324bdaf85edb4c517ab932f26a30b1106db5c8db65b0cae8ad4183573acab1a3365be9eafe76eb715cd0e16075cad9d7905755adb4395d8bdf4aa96214e27a8956d557a2f4abc458a2b5ab710d5459751745aac4ba975a8b2453b5552689672aa6aa2c28c8bb7af3812f242edf5d5ed7e2719)
(br 137
(k 8 13 0x28edf4b1016e8a5dc41779132d635f8ca2c4d8c294bb8a95ba45c58dc6322ec8caa34b82b1c82835d875f8c882e1c82951c1b2620a8b14f51c5d7d761921bc77468c953d7d9619db7d4480a2214b750b5ce85ae27176fa8d7c6e8bb3160b71a5aa488a0a55444d7e32414c39111aeb1514c8b1b8bafc65760a7a14d515542a44aa9c41c5138114658e36e3190aac66e311a5af45a5922a240786971162de1c2e389a8b160a29c53c44b114e14f63155c1e1d06222bd2b42e97ac54bdc632db)
(k 8 15 0x659935f151af95f11f516e80b54be2ea25458b056dd4c86893203752c55218a49b1c35d26a9152b118a406da18b5331783a8a7dba544afd8c80ace869ae830c54f837e0c6ea1a6298d52a3648a90d66ba4c4461a0c531a8d52c918a21aaaa14a8b1706336c69f8c9512daa8c043e887628b95345c8c554dc6a2b52da2e38b54ea262c14a38c5901b3dc52626c4debc218faa385315a2f90cbbb8e2c16b71a8a4c1f6e269eaa83c198351c69d8acb2e22e2b9b3a0ec7196d967554bd2a2c971d2c0376e39945c66be1838cd7ed652cc32eaa8b25c61516497a62c1458c5ea46e217371808ad404b1963c78b19a505d7a9d2e29c0a7dfdc56bd7dbc55480d46e25d4419a9dfe3426c63d7e06d783a5c65b743))))))
(br 110
(br 162
(k 8 12 0xa8b4426ca3b2d63012d65ad192d649b4d96122b15653da9b8c129589aef627b6bb78bcc0529498608bd58ca5862f41ad7b6b71d0c808af31501bd8c50deb18c54072e9365c4c30ccba8832ea2b1688b12de5894f4332c58b0e522bc0a957dcecea1aac5ce8ecb80cac0895a6cf2b659592cebd2cf5705edaf02286a9a88cb1966a8cbd8aa448845daf62bd58cf63232c65aa4a1b1c8ccd432d49b4cae022f4bcb3495957a18a93069359202548936085590661d5ccb6684f840a158f010d61ad0217b8756aa54608e9f0cb51926a9143afaf56367056d9d4380865aa45aa64ad58cf6530b)
(br 168
(br 149
(k 7 11 0x32461b0464c042c586035e7547834a452e870142d24c18a30b5a1946b12e65cc41e5ece37f830d773a1c05562c586af063e0d4642c858c741e0c589077355842eaa3150bb3a6c33616a38989e883b3e1c6b05aa5556b113e0d69125f0ec561c44aaacea381bd478757e2631451c04a7b9880a0ccaa8c638c7202a354880aac68ac56a431125550216a7d61c2c51a9f06cb)
(k 8 16 0x2c41e85c6e69f0c98caa5962bd112238b26c54b2d631310116311222444d1588b9a7e02cb89893093888cee0d974f0c4a4e2671d9c15e88b4c62602cb4c9f355a5911223832234b28222711a5d9c2d4d11a9307795ac45335585cd40cb446169f3e5464041876785c458e19602237162a4f174b89911156cb3242226bc3b0e169f196898a1aacafd4c4999659c64d56238785b1ca4be5220cb8091342e22c7061c46169f5a8a18cb2c62625c32eea6b85c6432549859a659c35b5d970154cf452706317835b5672cecb5a830f074f59eca12634d5f1910bab84161ac1b290b4989f152d357df68729))
(br 102
(br 180
(k 7 11 0x588629633d658ab996b18983167acb85c64f90a9316561625650b5716540b2e17290771a6af256cb58862b2c20d970b4f8d30f948952cb1970b173b3cad570112b58861cac1229f65d958a04fb2d8b2b808853154d14bb3cd61711)
(k 8 14 0x27b191354f562564bccd4bc8bcc6461c2cf617111a62875995831e22abc645adc67b0112b1c658aad5e4647cc0596466221c7491598ca02cb12b42d5658c444a50b61871abd11558a7216ab65ad4aa8cb446b250c710e35589125d62d32ab0bb28659a70138e926d1013e480d250a2c5011198593d536587cac495c055e315012570b88a8ef60c52b617015240ab9ea9e171114e42c830a385e1c8094f4b4f81526b85a8d56cb6394344c59e324442a70655c667a30f6720254cf6530babe0442c42d0e522321c6af152cb94b448592955d0a658a357c044ad0142cb24050b68c469a2cb43101699c7370cb8090b186c588caeb260442e0357316629f2153193e56259cd780b2c464c50b2b895fc2c2d8e44c61996c50c52c8a5a46e21270b0b4fc467a0c394d0c405a671d2c2cb01a1cae938d))
(br 96
(k 7 12 0xa5a574712652caca86a5cd5a656432ef65acd62695c04618a0d9d5995ca45275618b59888126ab43d9d599491950cac8c58cd9e6b0b11165895d056250432d118cacb3585868d641b562c487dac90b11388dbc163bf2f8eb838ccd603752024045d5274718380b4e96162c395959898ccace1a70b110afc4d97415248c888ac6cf352ce594c5acca61769)
(k 8 11 0x42cb1504898c551cc0cd61719053a8ea3658d296742b1617291562ad9614689ea4a0d9d9232cc9baa0a6a44a5976762c0432e1614eb98889b163357c853cc1d5d630b1223a94e2af432230b58cf6322173504bac67a44c4469eabc2e6b1909304997562cb9aa7aa93e6022a4b12ae59d52265630b27a65861ac62617a750a9c0971abd9e171903eb4c65a6d62f912ba39675344cd540ab3aa66aa17ab1b3cd617110ab196b1548d3aa89f162a99e90b94c06d2b5)))))
(br 130
(br 137
(k 7 11 0x52459dc4c9346f60c25a89346b4576152d10d10b4b4b6ee7192e64d8d1bdabd8a12a57a9c92832984b55db4462eae52ee626cbb52d5ec598d44b1af662c49b16e6326ca62d43126c51b65db46ae51459a96215b6cda496714b57b14326d2b515e6b9892bd8b510b4d2d59578932e2bbabb06630120216245c65521b701a282a55e18bb4d5ea319628a4d45933d)
(k 8 13 0x262c52a33d15a2926b0d6ad6698b2919259445d5d82165caadf7b5aea29e86696619ab168dec324c5359269b2de0d1a88ad2cc5f7bc1849975c1d9736ab101b2aea59549a88bd32280d946268b49b7dae520c557dbd472ca4c68f6b1313456255e028b0afa39010c598a038b49a6ea6314649a22d249b98c15ed1c344b4b1501b9a935117a31552a8cf696d30bd68a7a169b9d442cb25b4cc454559c6b44bd628b33045a51ec955c2a2b356447ae6a9608488ad60da4b493e29f8db9aa58a93808a994751053b350a2e630759b2b05260c549d4663014f431461608616882b59a60c050a18a16a6168a4eae10acda4864a8d7b29a182e319ae947169629830198901b2a4c3267a152c933603491b516a60db68e9eaf696db))
(br 124
(k 8 13 0x2c596b5058946cb5a8bd32d935f14613ad1a28b1255822ec5195558b2d6b1904f522bda28baa545d81f57a9365ac58218365a8c5547d65ac56ad30169aaac4a365a341715eeaab160a6d6a2f69b2f42d42d4dea34685892ab5162c14db2d921925895e5edec5e95f6b05ed15222aab1608a31552ca6218f259df0620249d56eab15ab2da75318226eb5937bda16ca28b6b32aa8a8b7ba4828da68b2eaae97ba2aad7b43055b254a2f46497a6b17a64a8c5944c6bf49699a264d453a5957b55416ef627455ab6d335608b2d74202d3c1969b2d5417655b4ee611c9b17568b4f03311962ada2157651322c556af0c9d5562cb60cd56b4b)
(br 128
(br 100
(br 102
(k 6 8 0x95d34a18d695a530b146389521acaf44616ab0d655855b5d52d31815a55a23d570d64651e42c639ae86ad428aea7435831e0cab34a9e22db)
(br 96
(k 6 9 0x32d5315618e856dd0c32e5631c958583698e8532db67316998aa232c1b6ea4aab4d5ac9512eccbafc4c26ccb136ad549b6d3)
(br 90
(k 7 10 0x16b44cafa530b136a18afaee262645d6332985855a7c5d6bac08bb0bb43b16a295b2a14a5a260a3aeaa30b4f821e329d0d343962ab68abc61c5cea2aea5454aae56264519a6ab858a72ec992a21765454e87549a35f89c4444d020d34eac513688b144c184c537a8d52cb)
(k 8 15 0x18ca98ad5192a296a3628c755c8ca164aaaa4dd8aa3c98a198c1b7c311973a0a0c95a8685a8ece490a3345a6146c7858a3222c79597c535b628e572524a24acb408659a2af1a24a8cb27cd15797649ab8cb12565a0432c563c83150a194c5a58cb2cec6ba32d02a4a7c479491644e164d255b6c5cd72a4862d34ab88a55462ecafd24166f2aa9731163d4431c42ca5b2cc6a3358b3849495b7572166db1d3a10bb3834ab4c190c52cc65f65a8d8a32c49111baa4ac7296c597644eae24b4d4c546c5089decb644d8e3141974732d0546a5a8832e26d708395c941ad750cb95c94d2ad010b5f98c4cb61b6d32a2a6c4c9242c89a16a78ad4fa14a68d71a50f1106917cc6cb51b16d2a9))))
(br 105
(br 106
(k 6 9 0xbb43d2ea2af217571164d976a485dc4cbd96b4b57c5c127455889b5c89356b6c2d4dbc1ade51ca3c46a60cd6de0d6f07b45aee26b3)
(br 109
(k 7 11 0x9311e58a229d1262143aaa7115997211a3685f48a1418632245454688f1d43ad4ed29356b0425291609694a68a2baa2ad27549551ab8b88a38c96953d525f16960cba3170ba7d5c48846ab4b160d9526464b88a6e9d7b54da41277392d442a64a1bf4b9d66f4588b14b2a8a0f3594a4c688fb4ae440a860d74359d241ad5a42d4651d6757428ab2e454946c52a64dc55e6f13c1ace22cd)
(k 8 13 0x564c105c8d2a4acd0a3455ecd035b2d9a2b33568c2c51ca9668931552f8b547aec22319222b95acd5a34b2321dcaf3c92a17d2615645aa62ecb7cd6269d226b5a28d4a4aa921642d22428812544aa46b22f76f42e2745628b8a4d592af19024e87455a55a2a6934a82325cf1b35a5a4cef171362ac931dd961276962aa457d833baa61dc5789acd8215a51d968b14bb79dc28a929ad9612f4562aa45155e42d5663445d5c51ef7454bb442ac1df066ba1947117a3a2ccba9acd9ab1)))
(br 140
(k 8 12 0x5d56335c60d6336d545a98a5b57360cd412ec5548c19739aa4d822938316b60d0651cf59a18a60cd46094532ec1a159a94d2686db16a27cb11632eb43a2ab4b5608a327c27e86af14528a2a491ba966f2cb668a7b2c5e68a4fd5d8a31c18365d556751854ac4dbb18b5952afa1b367a05a98b6749e4cab844556b535507831755c6af439ac2c46969307714f9695c5621662e506cd2d5aa17bafd14a296a60959505bf6299a9f18a29acda48a29d4cd88b6c0ad59b34f25ab566e29e59ebed53066d98b5d0b14e8b15a9112d4248c257d228d628b9a229d2beb56ad145655e888af15fa293b114b859d3f8d0cbacd151a2969326ccb5ab066b13)
(k 8 12 0x304cd0cd88e5c6cd62a70929ad822c59b831662f62be57456288b12a52a6ca5a4d822f695ac4a366c4c11a54d156614e85222a9668b311159e0c19b83599ac59a4d822b294d5c153453aa4a930cdcb8514eb6954c458adb2a2505522e685d044898e24c46b2cc7a8d2d3a0a759cac528852bcc62aa9ab2cb4ab41e58ea549d2d8211a8530654cacafaa285ae6196a942d46034e0eb24ae9285216afa1d2d9aab19a60c9328d562a431553695882ad3d88d7cba91132ecf4106890d5e1ab1132cae95e6595150d9aab41857d0cc551d2e561339913266de41d4cd54da465865aa526608a766a94539115d91749a7c2ee6a1d45de4d36d58988f22688aaf67111b39792cf6958b1488aa2b48d1448c54cd5409f57ae6ca31555173674f46098b3188d2e16b5))))
(br 134
(k 8 12 0xc962888b25772b16a2bd11a884da8612a5ca46975162b4c2d34b2a2b9888545731169854cd3afc4592445315445c8a8a9c54622b943ad44a8c59ab06330b0bb9582af4355c66162828cd44a8a8a9d041c661669aa4859653153a34ea279ac85d95d65d1c558bb699532ed9751119baaa25b4bd446630ba5b449582459630e87191664659711085568429ada695ca53a286ab32d4e186b546452b4d8a051d7c51cf54e2e5a6173670c9539733da5c44b49a729172489a24298119668d744cd456a628baad2c12ead10b9b3c466a32c2b597811575c8c365d44564992d620ec6a96581935f51e0c5e68e4bd8d4e1ab595444bdd573119ec6616cd)
(k 8 13 0x2e6db52c2c64a2e6bb30d932b17a262b9a588330c59ad6574716229ce2324fa4d4a9152a75c8c7166b1166a76680b9d7a0f06a99a74b0a95acaea21b713a2cf44c506224548eb31263195a84aaa22c495545375f64844d536913d69d158a1a62d45acc6964f5318cdd40a95acf6968cd45730b06dad512648aa97598ad45556216b31a5b4c54854a0cb35acae8e554a7913b3cd4898935f5a73111398844ecf350b5899a731bab042cf199ab3498aae324ab638157674ec648cde4326cebc963aacacb39195e627315ad7616d1)))))))
(br 146
(br 128
(br 149
(k 8 11 0x2a6e6c7106b519ab688d314a6a0ee62e6afaec63b6ec62536d5442b55266d3547692c61734ed44548b1ae6c550d15b62bf6d0b562aa462d145b72628b4db9d46ce2d42e76d32a94963afe758a9d1925957362ab6eb4125218b29508c48afb6e8218adb0d5b4b369aa1b9851e0c5a5514698acd17b598c5c1e042d2a1598252cd42b6d8b63b28adaf6a90dbad8cda6b14b4b02b9866da431aeec63041538d5a70625c2a71b7353b35675f0db2caa30d5afacf061b6669478bb9d462337)
(br 157
(br 109
(k 7 11 0x4796705146c9049e3434a6e0a28d92c50a3648b313ea9b1441546c954d74596528c92920b57ae8734646295f4671aae81a4b68d2a626daa1a772949b6db05b4b045481a567690d22c8b337aa49482cd0269b4b160a58d8513e58ca6acf1ab49b4b1a8e32cd093549aa2a58a2ccc1182a095aa6b1446b542b773888d6c451a588b36ab363345)
(k 8 14 0x119034aa6d2c905a95aa7b4862d046898b19a284a6db69c1ac4688a931462d1682152a364d9c3456218fa6a3451a7caaad24a68ab18cb342d6d211b19a288cadb6923257592a3c196916a2d4d53168b411292c45ab56d227cb112a5ab568b190a3548a3aeb26ce1849d2caad2326489f62b0a03c9cc41b6a35a22ac13e58a4632afe341b5ab6d6093106947966d131451b255369169b689a8b5b6a35a20306db8794a358a11ad155816f06b9da5aa2daa364d760abb0b6a34adb48c901b9aaa36dab5b4ac706e3))
(br 169
(br 109
(k 8 11 0x4e88728d52c52ca314c149828b362209da8b148895fc6b04628a7af9972d23171aa7a6b354337057c1a8e16369b28b8ac458e0cb9d6cb9d1d421aac10c11e6d254b1526126c115f4e8b4aa69ac529a62f06adb3622d32e6ae99a29d5d195a8d3469b0469b34a22ba29aadb4aa41cd2ec13a9631ccd316c13f972ba8f5714da0ad220c88da4d2314ad0b9ae5a6cdb8a8d0ec90c5222cd12633458cd29359b06d2544cd1a6c1648b328c5a41a4ae4d46f2fa8cc762a4c33483508c113613e9bb4b1527571661b58a29ac53e98d9895d18e29d475166c455305)
(k 7 12 0x57edacb58ad4ab8b565b24ada0a2cd9a0cd54a8d5b1f251c43a631154a6c3e4468dea951b2d92189b2dbd5b2deada2cadb2c24d960f2c94d83452e599e4a96687ca4488a6cb9aaacb60dd42a60a1264de6c8891665e2c82d6f1a127571f2cbb682a54659dbd5b0b3b7ab68b2b6cb66da45c575b49735041d6eab4c45527cd1562d3))
(k 8 13 0x8bdd592a32d25a7062b6eab117665cf420ac59b8224c950a348899627446b354355046aad9635ac115f8cb3543790875d92e143191426b4fb16e611a88aeccb0a9b48a163b24d52be0cb559ced2ab82355673b9ac6cd4184e8569245d9966d54b4423632143374153a25232c82dce836912e515431154b14674b2dd6e6c1863ca45b48218b65604afdb4d369829454d56d574b4ab632c149856e3456aa4508549a39d88a7430a451654228556cd282a88892cb8d609052d32966854b1466a84162a7aa58a15b6560a4c6f572be314afac652129a7b16834526a3365225d62a09692e4cdb28596d2c10b2b060ad111ac5498cd508a935426cbb0a9afe353ac51621ad56cd889b5a62b42536db48afa6a9d2b6eab12baa2cf5c75b))))
(br 124
(k 8 13 0xd34ec5496d5a8a92742f6326ecec69acb5348da494b02b896a4ec8113626d7354a46ba4dcadb4c5b57a58cdd548dd0d1aadb4555ba911921a6dd13bd0db6aa7d5ada5638308d14abd6988d1535721a91648c12f68a634464bd2aeb6061c6a36768f4356a15a09b52b4cda46522c12a6468cb54c6bd6d7a8c89f2e2916ed145393634c9b2344d91c3451a59aaa62049aaf0610cbb19d6c5e7624662e549273b47ad56217aa922f7b0935a8b11452cad6aa86b2ca288135d0d54849b2d6b63192498bd17add169576f2c954ced4775316a295d1a6bb069e2c7d54b2ec62db612c55d0dd58d16b73d)
(br 130
(br 137
(k 8 14 0x2d3310a6b46d266c448891935d825a5921ae8d44450c642b51a59ca18cb0415b69a08a49aece50aa5a217615b8d05decee76d49ad41a4cca4ed2c10c6dc5415499232458c5bcd8c95c535b9a7c66b44634d266aa6d311222aa941c089f3341a14fe367688cd6ea31a27cb19d8bb2e616f369f88cd6d217b35aec658b5b0c90d7b794ecd1ba53a6cd7922aaa2ef6334506aeddad864b2e6b29ca117335adf11054c459253a6c27ee655d73508a90b649a7e235b07d5499a306aa29b1164b6d8a2ae636e719152468275538da6c4418a9fa685a6cb8d46b445953a054dcf1ac52cad1a6b2577512a21aaa905eb16e35d15762993518c8dd18e05d54dc58a31b7164d46233d)
(br 125
(k 5 8 0xc90e616b11a98a8b24c1166cdb9d1c2a59a9e8a9526a2b1025546b5648b9d74c133632c5)
(br 157
(k 7 12 0x464988889ccb4a32b1aaa93ad919a3b142a52666992a38b30b3d7a5d5fb1ca4444166b6a35a3290afacda228cb3cdac611ed1316b769548a91529f0b2e3427f1a9109394db51ad13241268d6892988d7418a141b6a3da293ad85b51a17cb354b44cdb1653695a8b9848c65570da4d91a5ccb655da5275b0c9988b0b56334708d2a5661562d9228d2d2c549ca582bb)
(k 8 13 0x3268e5c46b9165751ca3947459378b56ea2b11262236f223472235b3d93110d2cca3aa717114db14545923267a147a8d0460aa331060912a8da4a94f8b50fb5164c458a08966ca46984fad2c1142b549856aa48c9a65a489549b450ad576d10c72d50634526a728234d633d9698c834da557169106da2e6b6a34d2b56888d2522086071ab6d04d3696097a232cd119c6d4542274274fa66aa42a4c133493570fa608a9669b466ac60d3a96057609b549f592b588b16b6db))))
(br 134
(k 6 10 0xd788b34596c6a9828e22a4d8d53ba891152a3948a3183673358afb18a57430f1751948d1ba8a30a8a8dba9d196618514dec338546c5020ee6d1a0aeece4441736588b14618445873762ca59b2b)
(br 136
(br 110
(k 7 9 0x17acb0d12d2bd58e2c2d5626682c56a9328e8e2bf6319aa394cec35d3db193617aa36295f306b9d455613a58d449e99a5eb15872b25613f515889f05b26d3ec115b4fb3424c9719756ee3734fd458b13)
(k 8 14 0xcd0cd6dad4b4a24236e698b241728f35eea1b689d171a6048f162a14e8db44cd3ae835ebf455e9192765ccbd32626bb2566489d1718cb353e2f42362619d7d375db6c0d6976b849952db5db4d8b5b0c1e356228a2d4cdc6ac42eab558aee76166b595d1c0bd2fe6cc96993719b19b180bb589b745498db33567199d9691b62a4c566cde572928a5157a1af5b4996336c59a8a32546574bd0a998522cdbad1c2c6b5648b55e864d4d9b3d5393d33613f639482f653672333d48d141294f8c246dd6fa0c9a8eb567a686d136954d67ab52ea11b7d6db0448b358ae10958d366d45622f49de0c16aa716ab9adb6c6baaa649458c9a7135d82266de35828d0a9a2af40bb690bb8cd1565898b4a8b5b044aa71b516da758a44ca8abadb0bbaeaa654545adb4c5145aaa3536d95195cdc14f8d516271916a62bee7ad5))
(k 7 11 0x36c9f58c9aa4c5ce8a2c6356e6cd145b988d66b1459ac7221451ecec5f68aa0dccb1b3d1cb89a619ad5b1cf436d8a5e8c514658e7abd4885155adb60849e0413edba2ced6b290cda381bec74560ccd948246e3412a2196abd7d633d064d34b9927416582bf8f58b2e7a06958dc424c9bb8a7cc9adb1626dd))))))
(br 148
(br 134
(br 149
(k 8 12 0x65c2d6add1f763035a16ab6e9517dd0c316d27d831553696e8a896350c7da15b3650a1b659270b14f3592d257cb19873718afb6ccf4316baa8911059707875cd4435d8aa928e196ab8598113662a1711c1ad5ba29b8735c628c3c39af5f0d1dbeb26b8b6e0f0e30ea8b0cd7286bedd065d875fce9835470f3705ea16ca0c4b3da58afb6ca8cb295216a972e6162a450cc3a8d4f0baf8ab2ca25d8ac322230d8ab28c114a30ecaa132c30d0a6295d5ac46fa0c333b1c4ca22b5314b6ac765afc2dba27cbab0c604376b71161b166ecd)
(br 133
(k 8 13 0x2938320d46d90bd5185eb4da20ee9eb3465bed412ba1d4e1ba8ab87530267acb366b1956e349e8b52be3170e0eb758cb6546605752bea51568cad59a3657531460d06375862e5a6cd0cd15475b28d9628dd0dd3589f0e106cd558d9334575b2c52d632a3cd8d92c288b346c8dd669670a31eb6448b34eb653069e98266a9466ad71ac90dd419f612769374a5385a63846c8adb66ca629e6b2374d92d26c8bab84bab6792691ba2a6ba0fbb3b14568ad3a98b756c9112ae2bad9419a767223755ac65460a554b867a182c90619079bad9829f0cdd6cc14f8b530da664da460d7c889114f8b5a0c9730c88b24ea12e9f629115b57507588d7450a233d5ac659b63)
(k 7 11 0xd92d53d055b36ca142419126b61866d9466b021ad5e2769241412251e6cd6c56cb0d92082d7f56c338ccd866acf9b61d6c149bac64dd19a6cc158617a61b3441522c169a2ec743192b78c951ef619b1ef6eb4b66c656cd7193430af549b36328ea18527375d10a66d8562b66c6a3b38c51354f91aa90bd4f91a146ad146bdb28bd428b1da58ad9ac84d6d2a91432cb6362b667afb)))
(br 136
(br 125
(k 6 8 0x145147a2e2424f26b1a7c3254a5aa8b0b9eaf42b78515bb1c668a4d4b18b1a7cbdbab6417ba3b1d167ac5)
(k 8 13 0x12ea118b6966c0459e0258c698d34bc058b1902ed86b1b166e13730e9761b16322334580cf4499a6b894580cd4514a966893538a92cb8309f8cd8c5a8a9c4acad36889eaca40726b1a4c19b9b3dacad306958d3e26cb5649375db0d8b050b1d6ca4ab6cda2816abb589b633566d13766a19b012c69f2be80859d7d01b0880a4eb6152d1a4aee0b3b0a90d2c59b857c66b15b3379e82b35fd1b06a318b6311a23546ab183576a23346ccf58ac36ecac36c55835a85b6cd0b3d1462b6d9b692029ab45a60dbaeb44bd27a58c59e9b01a2b14628c5a29636886db143a8a15acf4b18b4a84adb152eaed1602cd8c88ca7d012b2365461adb4a04b1b459b2b32680cd462d7905aa56ab68e0d9a596b21a6405568730e5e8d3192ab4e96aa31655594a3656acdb3d7423d6a2c6566fa9f202c766cf5bb0b))
(br 140
(br 130
(k 8 11 0x538a2c04c2cd4f4bd14566813f0166ab4a2b46cf4905da7d9313e5a53d62d8d2658586d9093688b1d142d6af695e8d131ebd202515bfadd5c5ef2aa88b7dae8b495894936463d9a3243672acda4a7db651464a6a336e22b6c5549455ed5c0b1baa8a6b66d24afa6e171389829f6e9aed961d0c2d2bdc18a4ab78320247c39450b6a368b631a351a9c515a264c06be05f5ab44a35596d405630c22db955a5662cd46b1a7c5a8c156d05b73b)
(br 110
(k 7 11 0xcd0932f4d715f01a2ac4a88b19e9819a8b10d76335e8ac305195fb1ac4b188ecdd668b3b080cf68a50c5ed9ca2ac56ae31b259c33b5964a8eba4067a3456307d2f2cdc1acf5d16280cf56a4f425ec6808a364d758a57450ed2cc9575756a66a7c27c31706cbaec066a2865eac45e90632297305414fd8c32d560cbcc9c6a958819a69c0d0ce34fc068b0b)
(k 8 14 0x6896a62b66c63075780c2ca38a39d8a328e5a4adceec6db6c851d0c9da86d6ac44eed26053b51b6e0228e1a287286c6db2860c548e46c70b3e47c865aa6162af4338d3e5b57934ce3179548d30ee51937961833b4b99956c2d6213e859a450e9228ea39dac5b70166d144c59660428f89c0d15c20fb53ad42b5b67dd15b2145284b16dd0cf92867c84fd5ccb85851b2c3070b4fd5cea1524fc2d6a50cc3f147c8b1216d64bdd41527585ab68b01668a11874313e17a4de054e274d965b858b3d050d3f451434f97558ad5c2162d10badb562c114342eea27642cdba197b5d581d6ab4a1d368aaeb160335)))
(k 8 13 0x1b38b1b3439eb74314e3ad8c19c6d316b0bdd968ab169b7428ac514558b7471b35a75f1819acde87010b1aa57a36458a7a56dc4589459ed8dba2cadb28a535452e4a15582052ea16d8a157592cd18a594b59e82d5478338cc92ce9d96a676caabae88138c4bacb430cd13bb3a173a59686ab1962a73a60ac68add0a16d827aa14b956d3668638c752b345a8b5b4cf464866d94b555d7469a8634ece32e7a17455b358e4f5f3456ed7cad8aba5d46534b5b18216cadb69863ef265aa42daa3ae8c532cb2ac69da8c698a965ac68b676ed06030b))))
(br 149
(br 134
(br 108
(k 8 12 0x14d15f659657d870d950ba6c4442cc96597629df75913e29df62d6564c6a70fb4ac2d37431554f82557ab53257615edd0f227d2ac965a0c26622222b502e52288da616dda6861dbb0b5e8516d2bd1422f437a7ed2c5335c20e1b2abf112be9b95d2ab814ad646b565888b1eb44ae26b34d2be2bf75ac83ada450d7ecb3164a8c5362212b592be88cf45672a2f69512ab2a8ebf3164816d46e0d469ed3428d3da6c446495f5342772eafa149b50d666e0a24ca8c5e95f234a3aa2a3a6d6462d464c89bd64a88514dd3a18337c2f0ea3a6c45bac3)
(k 8 12 0x192e10cb518fb5986496566b867aa708788992196284cba8a34c4aa259aa5a2bb13d5b4a2d645097357d45c23266232d6330c5cdc2a3070a8f261c365b1d64385474ba084394769186cd166618e1172ddc0826ec36ee0eb35188b14a19590a79e965a883368b81596b3430b2d158a5854566a8dc23ee62029d9a146cd32ebb5f9eb24314cd51becb49695a85581bd8eab5185ca8c8305f51aad8783a8b7622544c938488b0cc09067dd8c324e1c98c5d7545b1d66830b))
(br 136
(br 158
(k 8 13 0x859712f489966a9afb54dd0b525546598fb171aaa9659ebeb56a81ab59b3a74566ceaac2dbb5d06396b5f5642bb955aacc9bb0daa172acec430c55996a3c1a26c7196619134f8c318689a7c5898a61a576214661e0d1363a4430d5d4c862a7d72b56ed4485885b76ea57c57d4f5d025d935f858e1c08a7aef556a15262cdcfb21609961b150b4fb771a2b30b2c651851c2dbb5f3ec5c6a2afd2d8ecd0b5b8a6e1baa330cac99b370c944f26376ce30c6dc4c2eb4b649676e98ee2324dd5ee258a116a70d1e058aa3708d52e2234b1c1a8cc1a6ec3062b24ddb8c4ea2355590cd6d9aa176d541d8c2ce324dda8e0f1222c31a542292b831161c35d6659b63b2a8cb285ee271a32ca3668dd458649bb89a8c4ebed9)
(br 166
(k 7 10 0x40459d460bf676398b1576761c2c31cc3858b9e5c64a540d69561e1d8a18e59d870b12ac5193014ed442264ab0d8a314b92263eda616b510629d4658c17a83b18c3af706a3858b39735d4fa4deb29518ba8859255374e8c1d4459cdf0bc3a8d86d91c2375b21adc2951b2a3602202db0cb6e8b3dfa7c3753e5c8b892aa36cd942a2a3a7dbac3628a12e46c8ace0d575f18630d57690a7b1bee16cd)
(k 8 13 0x1b24dd04b4913196b184fad62767a0c2c23435a278b0ab6395946d9e021aea344cb9b0db22bf8b0cb4ea2635783afd9e175118a5a8b5b490bae8c6b145eabb316c825512b31766d94959cec574fa30ca4e0d3b95a889b13bc1c2c26db215965b046189551a26d962949324b516a588b7e1c9551b66174127664947a5855d1ece5c455d9d864ec5c5865bf036752ee6085dc565b7a8c6541879585a8ef642d8e28c2de3e98d46c36ca57062d281254b4992c516a31cc3b49930b14a1629b28c2bf064cb0d2a0a5b8b0d16d989d45bb55)))
(k 7 10 0x5a89da74cbab42d397b9d354213656ca726d8b456a85b55d62d6dbb4126e52e9a2d3651662d536d5376bf3d0cb5a8156a142d94335b6d5b494932c5352ec4a845aa9265d7dba2cea344c5197989a842b2c5b799b14559596abb38325062dac54ba8ec626c366cea3066cdea3145cda7ececb89b76830b)))
(br 152
(br 136
(br 134
(k 6 10 0x4f42a6d22a6c96c9a74b2a69e8b2a8c6ba963267b536cbec8c82f5a74b68855d6469d2f3628cb495fbaea4a9a7a365478d6494b119119b3a97a36ca8c8cb0ca5d4e8f0b)
(k 8 14 0xa93442d5b37d2f4858d91f63661775147609b39d4e86cc2cba8d31a6b1b4d1d7a385010956493b5c4c95a9b30bae8db3ec34d6234db70b232b28d357602464d385c4e8ad514b0792e6978d17917644cea7dae95527655c64b94ec2cb3a962d234d138cad616bd216113216b54fe353a5eb15a22262d3195e869aeee2aac2c8c94b2d2ba969a5ef57b476a8b93545d54562e344caf22d5ab5d80cd4898d30c53ed4f8d2f65a6e6589aa54da6bda394528ad33244a9a62a74554a6ac10a9b4ca94d5822a58b8d80c142f5c242d130286e2a7548a12e5a689d2daa19254853e4d6ae10a5ae45ce65795ab56ba1528cb547ddac2d5aa7093217afb1c30554d4e8a06aaed01a59935f1961556ad7e2719022d4f535ebedb33d))
(br 140
(k 8 15 0xb5143a2be43ed432bf135894361b657b3d0b1688b15145acf5c33509aac54542c55d6b3d7095f42d4714333b132860836dd0cc9a9713cedd444d7769af94ba3cf4a5a763eee66196f4f627556cb549e9b215d3658d9eb268656417b6b5755956e342bed94a95d36546c90d56cd1e1638ccb2b2a0b243646cb26179b10baca838d0f9a89b347a5c345b6e62f4b6da5a65ccd51730d5b9a9d77699d83456ab1515f638451daaa916b6ad167a5ccacd0c5cd3dafc4c51eda1aaa7163134eceea305)
(k 8 13 0x32e8ad315769b5426f43173143376da7735628a1cf4db6ac049e8c9a1c34628b1688ad0b3a3b5516404abd1d36202406e6db2a24f4c5cb9ac15ac5183016da4e8651c2b5830114661d66bb9dc145c96d57532167858c251aa632c31aad50b6ee74109b5792631aad508a2ac5a6264b15acd58a4d4ad4f4366da1b69b9eb24ab9356086ddbd0b2d2bba2b4c1b2d0e66da1b3a1ae8aed9541a29659e945276166b6a76f35d2bab99aad5aa0d4b270ac6da4629933d09f54d5a09f56e344ecd36d6282cdaa1538735d93695a8cbd7cb2913690bbaf96db2d268a2bd575bc5893bc4aa78d0eab78b4ced592d353c6a741e45d93669ce8932beda676de2d33b1699dd5c5a53f5913b5994e1529749d4f1aad60c04152c580afa55415375648aaced7d564b9d4d838d4e8b08db2eeaec99ed460b13)))
(br 140
(br 154
(br 162
(br 128
(k 8 12 0x2b42ef228d15a276bb46a44536e60b346aee265896726eb36da141619da23ad6d8addcc24e86db26eb98cadcf5a16f37134f91358b0482850cbbadc4d3e2a5620468e69389a7c2371ab6ac582b509750e165e4b9d74b9d6ccdae76789859b04c6877235820becb2f33b48ab5625342c6e69dab450984a1a76a3444284923084bc44af979c3cec4ef2a576bea6dcd222765732688ae75b60a35b6c507ccec28d970b55832d470b12632f2e4eeb7134f871aacad8abb9abc85d5c17c8b89b2cb6973b0ab60af89d6c14713cdb2b6711360d66f33b58b744aa2644cb556849c4dba2769a2275b132a6c2cb9af33b0c72d617d73b88710f590b32e6c19db6c409875e4ad9d8c6cecdb14d3093b60aeee71346973113baa7622d5)
(k 7 12 0xe649b850b0c52265ac150d688d36aa1621a2e69dc14f9ca89dd9cf946834da22a4b9b12d189b16235bc6aecd71aa355612cec5b9888d9e1641459f0abdc446ddceb659cb397b59d47a338cade4c35daa6e87de459a6d8fb19dcdaecb182838e44ddb3dce7747))
(br 102
(k 8 13 0x34cc49ccc314270882e249d996b130d222271132c82b0d3f710db509c3551aeaa98930d8a1ab715554e32d712aa56b851158cf4e32ea19eb231c910a39d826522c56589f88b76e23076955c50e04f9aac2ca5ac2ad8d33ec0b911a8ece32f6934eb61a769bdc2e223ec7db14b11f63ed8a58da6e652d8314b3eed3730fbadd5eda3eca316257d4eb338c6d865e8c7d9b7735185731432d6257d4f85599c7699d83e446388d5c997359f134b0d515ee6629c73b051d9e96554519a63755767bdc2f0347)
(br 96
(k 8 13 0x1935bd672f38f09f80ae44158a19688dbcc8ac37380e5442d7a3e557634ea4e8994142269f4c9f2b580db433acb55e035921a6a957ad9ae41448888a453e11b89689aabb21a6bb8c1b5aa56c2f1a1ab4f0dd65885d0eaf591736d16a3e865ac55a21689a7c8590b5aac5bb9580dd40db48c16aa048a4d134fb44d55d8d70fb55718d585869d2c88c2cb9db45b5734996671cee8f690a5c36aa354868d36a95b8d858b3cec5ab1ab486ec2cd5698d571d2e8e21cb536c4abe42d53a6e8b50e622e26dd4c95d0cbbdaaedd226b53a93b2ce36cbbb99615b6f71382a7c4ec99d58995c97316a872b38d2276d4e85ac4cd36eb560381)
(br 90
(br 180
(k 8 12 0x3846e905574ddcadc470d54445224ecc52e70d0db4ed133ec45a24edaabb16228cb1aab8c386da307430d5c1d2f033d1aa1623aa7631e9dac53d48b76e2296814443eb5468be6ab0b0376cf0b30615c5ed6da74b888c4d2c58beee655c68589a583ab2ab17ddceda5cc1c6cf0b1a3c49671c74f4bc090514e37547a314bb3b8c1c7a7ad86eaaecf831f26e8dd08fa320a2f4ddc8ecec21c6538f4828bbd98a32ece34177e57a6dce7747)
(k 8 11 0x932643aace102af89c043030b8895b20bbd42c59e1642f7aab80b444fb8432e960754d87549c06262b49e8bda59d417b67a5d1c181b3c45570185b7452ccb51be42460a70a7a8596711a8890d689ab5b111489f242c7c911c4d6da234488ae56d6ae357652dae1c2ae89f6eb142c5bb0b02c5974b2230b6e8d570cf6e21970b2820fb1185b44f908710e629d6161a3052845758a22293689d6269f216488a1a16ddca85d32c3bb46dab1050c4e2e42c4f9a31343b560375))
(k 8 12 0x2af0bc09c2bd2963d9135d91314d89dcd67809c2c5296181b4d2e8e0a5a8d3ecb08b65956c780b745d8c71f4245768d8097a28ccb051a44ea9f09334e962b69f406862bcbd89c158a10b62af45c57a5c440933016590b183a5b2f62a317a85901314d765b1c13f0185d5dba056a4722b889f1f49188d6cf910b8697118a86aed4782b4486869b68cdb1b0dac885c3572d514b588a3244127134f84ca4616c514b50f033db88c0a9b4b42ca5946859c73ba3b76d2a9)))))
(br 137
(k 8 13 0x1451416c8913444fa74ab89f05948c4573628bdb175f6ca360a12254b74316b1af82eef661d7c2ef7e5ecbb61d371b056482829fa6b746483ed358a6e8a3668d114d518cd2e7bf1bac388b14b1488b11bac36cc16e35115913ea0d4460d9a336a2af8ab93ec1ac8dba0dd4b998d365b75d828cd0a7cd963050db539762f6a72ef4219aa72ef2ed53366dd64105b9aef362f39b18b736dd068a2e63160a10553a8446e259adb0912ccc90b9a46a2c58284db15ba222db66a7c17757216f62cc50e0ca766b569b01176c3951888b6ad2abe2c62d69abe0e9a60c5a7075758eb264c355525ee0cc1b2c0d91fa9daa41501176356c6d9c1b6c1aad9b889322c24db2cb1866da5f2e32f063648886ae34852c5b28f5de2ebf3d)
(k 8 14 0x2d7450afd16d73d0c346901668505b2d5bc8a0dcc5f526c68d38085d57dd3d66c711629632d46a850b3623010c5b882ef16c38b8c3afb667a605115646ccf4c30afd1576516fa5459b730d95d85a9b397b19878b0bb2d622304a8a4488ae6b50bbb9941b1b65262e688e34b9a22b511ac095150622d961b160a71d6c5460a2c4d51bacb1626ab4e7a0933546cd8db6355a73d8886cb4e6bcbb698234d5c1996830bb5ab4e233db58e31a6a8c34ad888b15015470705ac951196d9060d3ecb34cbba88d55ae7a71e3436751b984fe0d964f5a671dc4444b4e9d731aad3c5c069b4b15b628acd146ad36023543151a172d96ac040cdaf997aca9ad580d14534a6a4c60b6460d9a13ea364d2603056d8a6ae20cdacc3557adb1428c60ea371a6b65862b680d15c743)))
(br 154
(k 8 14 0x69aee96d122644eb62b2c4913504a5a2656e77895d8cd58d45a30518668a8a20ac52b6d11a6b927aaa851d26dd658a3cf41bab14cd55a781a582ec99aad1c17705375275b9d86bac4ad8c6c14dd48aaa32d3b56daec5152314b56a85160a35d6b5b68aee271120a2af05c18a95b6e62cb5b3024460b83155c0dcc5a95d13d6396a936eb2caa95db68c15eca30b295d8a9e860a2eaa911525cad702d3a585d4d5a5e0c2cb374168a28446aca9360b6e861770505da4e0b5b2b22a2aee0c6ddcd33559d865952153052d53e31454b1cb56e84ed76b56ad7415389a696a2740c4cb48b6c2e337bdab624ee69f62d444f9414dd8a56cb16e941354dd137628916ed65794c9055e4a0b142c2b1ca8cb46b7553450d5414b52b73a2d5052b4ac9795cea28dc688d17382a7cd5ae88b13f5b15cb98b551562936eb062701)
(k 8 12 0x1131b62ccbb89b5489b74ad9c61b65dd7e26524b2d4c1aaa1c0d2da73d2b640480d6c809b3412926c901adcf5b6544326bbaf86caeef7011b2a88d13145d6c6bb80d04354c980971374c56ccf627052a2a48adb66865453d69c344f58a366a260c4f7169313d6e85ab760221b5133ab8971df981c3cf7065dd2da64144d9462bcf43160a932c658d1ebb15182862d8e8a544d91b29318ac39ed6db65143168ad902cae2aab160b5102b2c5468b366d460a58c635777ba28dd0dbcbb369b01165c3831696c5a4d83a9865880b658d6de0c162c6aedb38bafcf62711)))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x20080008200000000000000000000000000, 0x840280000000000000000000000000000) :=
  (br 114
(k 0 0 0x0)
(br 128
(br 104
(br 91
(br 87
(k 7 10 0x10b2646306ed9c9983bad9f50d4f8b5489ec3b85fcfa246f7331235b3d97653021a1a7719b3fad9338d93f858955da0c2c7453a9ba28b33828ad0775490add4c92e4e49ed140fe7f212fe0496ede5433bccd2a6b)
(br 136
(k 8 11 0x3eac60a85099c34dd428b346b044ccee12c8b468249dcdd0b2b358b349988501b9e4ea839f88d6087f2173f0fb336ead46e90d4295b11b050fa44b75821d458d14adcfc56d671b0b9ba88d23635acd0da29794a54982ccd9a971ae1356628a8d6085d47d99b05ba9928a575694d45dd166628a7d06b16613999dca2870c34a29f666858293f23a9cd5c1952e177add74469de0b33065468975888b46c99d844bac4eb456681dd1a1f43ea36b67b0fa42c5145a8d86a256aa9)
(br 66
(k 8 11 0x2ee2b1927e4662b35282a7ca43e87d9e858cd55a454a2ca45b47d8a8add75695493f50e8b3382828b5b8dca403fd04d375a698b13f7182ccd9b4913794985167294f4b59413da16dd05a51b41c2842ed329bac341ded64351756cf606bc5a1a7b5d87b282637dc16675713f99933464b8d144682aacd633d6688da67412baa2ca5ba4fcc18d75dc6c3d9f62fe7b22f3d59cce0a59c5155b49292415333504bc19771b1f659949d38956bcce2b3b)
(br 59
(k 8 14 0x14d3dccd521f51d1af3d8aa544156612a4cc6c8b8aab4535123584f92b1b0958dab78d218951ecfbbb88e9a44aa044aa36c2112a927d62cd12a272c145c3752a112a93060b33b5983082ca7075b1826e8dd4342427559e5c15ab31f9fe6f6b458a90cd4355208284caa41492a921abb8b29199dac1ad0d9484a53eb520a4690d21aa44360a9199d6cf621a18c7b82ccdf621b3929a2a4b56eccca091d8ccfe17572661ee7e608ad133218999847f9a828a2cb558a562a15a468af8327e576535b0963d82a4f67dbc93d599f7338290509f8282353e4a90cfe11aa908da4a669f44e34a6a429494599d8422c82a8a895487b2248a9667f4fac59a2b685a66b111a4f8a94c8570a93dcccfb792b685d9c468f626424ab65745acdbb3b)
(k 6 9 0x242a28612364fda62aad23a4752aa2a2acd2c2b2815b71589d4ada6653a2935059aa563456e858a5c1664b4bab4649191e66a58a545a6822677f9ab762b3b)))))
(br 79
(br 87
(br 155
(k 7 10 0x455676b1ba5d53b4d91519b75435b62cc14539ab56629b6caf8307b4e98abb2ae43462c751518bb334866c346683db34eb7507b66b14b99a729397b5c56e2474c50d7dad366dd0d2a29bad27a5aeff1d524b5c44b48a0da58a86dce8b33)
(k 8 13 0x2e2a6887ad87d07586d6cef330430776f998b797f2bccd3f59b6c998b4e0c2bdbe7e37f7b173dfe0c05ad2c867b4ee7e3743d87bce9f50d2d641676b399dbcee23a90cfc166774d8bd817aced6773dccf2f1725290a7e1738e96990cfc4392f33cb92110e36c314f6534bccefe0b5ad8dda282ca7dbc966dd8cce49fa965e4b36694b86c844a82a529669d6ea21b5b2cc4ed5b3ab756a675431b70d82cccef5731e6d9574fd960f619adb46c38cecb6772caa6915276b59a8cdd165243b7866a240fa7b21a1bae8219ed068711b3d8cd27edd2d89db349db74db2526e9115345acd5213ea1a7b219deb62743394c82acd7767))
(br 101
(k 7 12 0x12943c258b6571152b48adae867f26a4d6ea26a7da48569fcbba58a4e0cb59fe86252dd20abb4389dc6c5259b29182252cd1438de3e920f2694ce0d0b13b8a9ba524dd0866649632c555a4ed667f3bd9c8e8c10b39d9fc574e65219b4590d5c60945668ba8ae552b5ba33642232b310d9adbc86aee7f17)
(br 136
(k 8 13 0x30459a743a89d58b7428a77589572ae7559b348c83bd2eea2cca5b7506b52de9b8b519a5dcdca290b2de42ecf5d0a669d0f5b5acd632173a2cf455cea5dcde3b3f05acfd5b3b8ad93b829dece105b7cec334f69cd6daf1b20a20b4db48b59c91d10a5ac349da2862a744d8469a44e92566c119245cf2374c1198791f492b5be808326f534dcbb14629bab110d4286e9a5824eacc6e8921ae832b69b3c95b548e11826e95652b53a8472de770c5a6dfc82d5c5158ad79d83bb043d8fa5e4d73bac41dc7d6ead4b581dcb7579da360752ba5c218854171a776d84ea7e773dacd9b33)
(br 66
(k 8 11 0xb8a9b1545c9f8ad8acd52910f2365243e6a53428333a6ca59a2ef290cd162599deee8bcce0a21f3313750e322ecb12b60b358ad242ee7e21a772ba2cb0db49bb379485a4acd7682169cbd76522d67a751059e882d354186d440f22b4d341b4905a4862d341d6d30d41652cd99d5c1fca6aee2a0578bcfc4169250cc4d3633159a83b98b579487f0b18adc44fcae3f93d29315b7b5e3616c9a94d8a935d3dbc8aa6b7f2e62d33db786b95d41bfc5c4168220b5d9ed5e673b)
(br 59
(k 8 13 0x3044553a0f7174159ab11450734cc553a20a492b6999ed9ab30cd4b8b1b3858a0acd2ce29c5446b0686485336349b89c6dd1566ad02dccf6e56d0b2646695c8accefe19d4e5629d4144a5055985722a82d253358b3499ad6de60c64cae2d3511674d99dfc2b9359c9454d42ce9b0599dbe2e45433eb32c62a5737e7f9b86e9c54d0fec128a828274863fac62b490ad10e8a8284eacc1947f4eac62a992365149aacc13b452189d334feb18ab6ecf3b094a3b4510d99c15821bacd0db26e0a86b055a094d6e8acd05b1ed9b05272514a2a727dbc84e8b699b3b756213a7b26cdb19a374cd48d945061a162556e87b0f67566d15661371d11d4dacc0cd86cce528e96758b742535b2530b41a3a164a912982de4b323a414c256ceb0d999ed6b57)
(k 8 11 0x1154fc6284aad462a6d0f570b35d86296a669fc62aec8e2ccaf37176314474d8bfccc5a9ba6691c20acd4495d671729a2d4c52e8b5468c12541e47f58a249988d4cc1d4922e95d12b366b5c3e860df5675693720b3366860b14cd13759ab4c214d8aa0aad16245e0acdb49f614560b1454c14cd4695d183451665488d2b583051524d582dd097b4897569056b94d2e2abd1446dae4bc1566cd066ac5ae28a7dad2571fcbb9bc567669))))))
(br 88
(br 75
(k 8 13 0x456d2ad105b49f6cd15a2cc5a567156e9451693895b151ae12d670566cec0daa1ab49d22e2a25250e2f4545499c159a0d61f88b2535bc18cc2b74566b6c2535b35905999eeae45436c7e710965155724dbcabd6c166cd4547e259fc829661f666c16ae097156bcce767706935c8d916b283b12e76b311a46d5ac5a29334a53d236252b8d2667456688b15b652669a937a1a373b8aa146684e4f6776e88d94c9ba197f26d8a36c454cd6ddfc669390db24d5c6607566d8466ce4f655c9f8dbab8ce867735abca282da6d4f566858284ece5ba2670520a4cca2a0b493b89e919a29d5059fb5c5950a1b63f21455eba8b8a94667e75a289dc6c23cce0ab36682350b452528e823ccc9ba773fa2b358b11)
(br 89
(k 8 11 0x4287b54a34216324591735cf69d18a14599c462e9b090c5d364d4cb28a0f6d78aa153a7f28a6ea4260c5d93b4d85c4d91e7e275ae6f055d968d22d5255cd74c84fceacd1bb352aecb4e95c283450e3056680ae75a2b351604b1ad144e68add28a42c151a22a41552dd4d839a14454f241552dd4c88a9e4379153ca648d5684685f429194a5393a8889d63a55cbe91b3b1679daae456ed144e5bb35099a495d1ed37145b88db679dc553a77)
(k 8 12 0x8aa749f8dd2750e13b9ac54ff6727e4a5bb5708b82843aa54510f694485723a2d4a9829ec32ca282f9f56b118e89ea54b5222a982a1e7e08735e7621cb94f50a951969d8aaec1f6d20b4ce4eb454159a4141eecf456e91506d8a905032d9cef4554b75320866f21c0b9b3cfd0e6b1059f890905086addf4fb678a8876e9dd2a0eecd28a3351d1acf73f0d61ae2e45ca2a6b790d61acf7673bb749b81b68a5a9decf154eabc6288b3f95e1ec8b11599b6cce07d8ad0cfb27e4e487d26b623b3f26635b76f229315a19f77711d9f84a91d3ede5bb573b93b3753f06b6e894d751627499edc82aee7f57438a289d9f5439cb74a198a2f89cdbc2bf9b36f066b1b6cdcccea26a829f4c59dcfe2e9b)))
(br 100
(k 8 14 0x8d16a7b13a368a9274f6bb0a9a68f6af11a549651334de7f4157a5cb292912e12f773dccd521339f9ed6b050bb88a522d405ee83454b9d55215b514f69b5ac443a95b5a863c4ec44eb41a2abe660eaad16a9b32c1d456b152eaf90c3445c2a2af99888ccd534512a62c869a274658cb5d8d4925515786d977374f553451961dc8698a5f4d95eb50ee2d5965455f219fc7427b3b4d94132d3a2669b9dd6a0ee9b29231676975688709d19d0b375d818b210eb33cba5d671b64c93a2ed334dcdd5f15)
(br 109
(k 8 13 0x4c862c50476ae6b3151aad04ccf68503390f33608879f9a58a0829deae6b0ce2350ac556911277150f6267574293988c35729b08d07b21cfa21ece8506d3050e1a4853db15522ae8722e4fc62a3a6b43c453a10a8356aec4e8fe2b42ba4499a6e6e0f6a91331a6929da449f88291b3b0c162c46669b2224ee4260d6f132c191c4d97d979f9bc4458a111cbccd3a7f8b882a342fe8d8288d66cec2747fa09324cd1a85062d051d4e93246c62a2e0be1a4da6315eff3346c452e0fecd10a48ab42af451719dc56829d03d222516af414e9ec9d83da160a99042d149d6691113342939a2d5e1a13b5262f3382a34eeb303da761a59c99cde2a2748b97fab93fb39ad76267171329714513315a08755163a9d0ee28a774891d4e932ad598b325ca28ea9d035d052a42d1d22a428d60f4ef414ea059aaf)
(k 4 6 0x33499c348d8598b34bddc5dd5e6705))))))
(br 139
(br 153
(br 157
(br 191
(k 7 11 0x14527a9a898b160b512d20b4ab7133182d5c6283c96a9f6e8ddd04d520a27dab6b5983748a2fe14a8cc4356e282da50a272dd0dd98a6b7306adc6d33d5084f6d2c2b3416305b4882e1672dd3bd546283db756e18a64dcc275ba6289b56eb4305ba6695d3e166c127a44b3482b1ec5c48c51452db395bb749e9515a6e6cda084f9ec1ed6e5f16b3d93eb30c1272b32f8a0a7cce2ecb943a6dab4d)
(k 8 12 0x534354ddaa955d3d841bb9dae837736dbcd6c2135c49aa18ad74febe9b7307b5b9665a49fa1d361aa534dd33a6f5e136c513f6284e47e9b6eac407daedcdbab72aa0a15bd36e62bb732936927a6167355b5b54be414cd946554ad5b9892c566cd0b58fd365ad410b1b595d66ee67b5bb74ef8f0574f8d51ec9f145629bc36daa674d96d4f44a8c5a28d51ea6c8e3144458a25ca5ad29b6eac45cd694d9050714db176959b54be414a5aba0ae9fa6b341ed2e14298ad536415660389ee97bb182b08c1a6dcd3edd3b851976b10636e89627a6eda4aeac2a6dccb69f6bdbc82845586aa9e8dd0dddbac44d9394a96915a4dce566d52f93120aaa94d5a67acd13ea0b74ef57))
(br 136
(br 77
(k 8 11 0x3d9355151a2848d2d5860feb54fc345f6bf05007a25c669da2a861ac9139131bed761a1834b55c8121aab83fb06bedb508304b5b597cafaae1bc9fbe87f50850dacbe172ae28b69b591d66d501aa7fb5ace721dc50a7c53537b5acd821312ceba0f29f869fc9aabac15ab74034a7e9b0d105434f60d30d6a8a14fdd5822e3730a99f982a4adb0529a0d2b30c1b9ae5b64fc36a20a9a6db4a68bed7d6bc2cdc2857dafcc68ac5)
(k 8 12 0x29ab9b34d519a6aae41dc3fa26822bc44942b7a6b74a2853b9b14448c5356621bab13555e27acd11257e7ad55987728c62a0ab30892bf3d59b54374ee1121bb973bda4238dd334ef3759a7cf76b29a31f453541ab0d4d4f7734f54209f3dd358a1629706696a35b0ceeaf05a8c1be9dcf69f6ed2c284d59e945142c941427d66d544aec6a8c115e4f68acd3554223505169a2a0a16297c29459eb344487f4f53ad55984bdcd8adb))
(br 87
(k 8 14 0x12a831ba890b3256df3d29aa8862992610ce8db6a8627e8a1b6674aa6c1aa62df4cdb7d244d8369aa9b1379d34836cce9b4adcc2e46a912354cda4accf61bab716ebb419365242ccdedb13e2d8629a54515f62cfc1dacc4f9677d18b5137a6c2f970a16a98a2546ea25612d73d3593d22566334d519a1edaab9374a61b619cf77b09fbd9b78303f5175e69c37753af33dad360ad358b1b6d66cd07b509635ad66d509bb5a1ac5a483753e7b36c6aa96831b61b74dcf94b434a8d374e6b09fb59b614dcf8b5d399cf69bb9cdc509454fc4d9b697568b129aa116606eb33ddac13ea13da9b4b1122b49cacc82a26d2166569bc85089c68be9adb6693953458f2f8f2ea2a4cda6dcc588a114534a7ca2b2eb13ddac618c30cd61df4f74b26dba77)
(br 80
(br 185
(k 7 10 0x5f418571bab7b59ac4d6a25a6aa27f35ba8d518a6acd413e7760b769a25c2247761a0c9b8c13ba7e961ba6aadc3ba7ed67b09f5ff36314b113ed53d92126a692437109d2eb058637427dab4d4f4305ab0db5a6c18a6b4b8bfa1ac52f617c7f60b5536db)
(k 8 12 0x14d21adb0dba69312ec86b6e8a29ad516da58b5a976d6ed17528918a555aa077afd149ad55ba4a4c92be52ed737868d50a3ba9aa5edbb451430ef9baf81dd877ba6c372e4c54b545350468ef435febf45145469451d5ba52d8a0fedb6ad37529b0b10db4bb259a5ac58d2dba1b76917f5bdb75552dab3d135468a90ee4db059227ca8c3486ab58a2cc3ba7cbb8c9506d34b155514ee2c52edb6686519b4d514206d26de5ca59b6ad14d2d2b3b5cf45beaa28acbe6d4bb483f9392facc27c9646b06d69b6ad24535aa0ee2fc344a56b6ea1bbb4d84db54775fc4c549bac355a29a58992cd12add0fe4ab567b57))
(k 8 12 0xcd2dc2567a20ee67923a98a7ab99145d866859da4ea976edb77f1696a8dd1ba7b5b97c59855566cd3756e162cd23a18faaadd9ab919f4f8a95bb74f62c458b74c94d82cd3a5574e2ce1a82b048696221423bbbc2d5566cd6d84bb3412e86c109766ae45ac4b1ed3e55586dda59dc8298228a82acc1ae966dab59a43451a24518606d74d4682fa7444b360a2746d89da2ab42750d3f89ca1ba92fa6ed2b36a8535366115a545369f0535194b36d5a1b65f5f5514dc358a354225aa7b2ec62d442256610d44accf627e960bead0b144acdb6cd4290d13546992c116e234aaa0ab15988527c4e60ab13d809782ddd3e35ab69628a2350a09db8a060ab36db34ef49)))))
(br 159
(br 103
(k 8 12 0xdb26a9b0669ec6b4b8c53751d4ddec12166acdb61aa7b1aa835d82d93c628c5a89bc444a1bd9113791d379707b0f78b5d84a8cd509ec314f66b2225092e57a6ef618aa307b12d52970af6a92a830f69ba58751362852ec50e61ed5e2c458a84ad4bb35b7371aa19921c1ae62bc5b94d3355ea1043466dd578d5374eaa88c10cd8cd5ed5096dd50a6ef62b45698c5c866d255a4b1ec3183e9421a59ab93dabc17921cd9695ec90e6c9609150b54f69ba58375361ba9b1ed5f7b2ba26e6b730b09ba9bbdae78f0ad04ca6daa4b9adbe7677)
(br 93
(k 6 8 0x2b46b89ba353f0d043b5e7688c14ab8b5659314de1a82b24369511ec876d8534c288c6465c473790e9b4fb142be575988b05f2e10eb92cc8e2be6ed5)
(k 8 13 0xa2ac42e4eeaf165bda2c2859a17d6359b6c1dd5e4d62259490d7f52a88771bcaf26c48536c91024d61a2a44caceea9f658c513664daa15e9766acdb62bab555e761574f92c55d3f7b272556af3b0c518a2855a5f4b8d520c4693a6f1376698a9759b6cae024b756f7b1216484847ac5327369b10e22d9b19862c8592cb0ad8e825e6eaf669191112fa6c9762b6cd7831ba555aa4460a586763344453b6e8a4c159a9f18ba4b569a62c5a47757d2c334c90ef4b57dd63a2cb7316b8b09dac5ba5953b6ace464a0a4358a314aeae5aa27c4eebab16ec46622d4515969d13b5a93ba2891222b59cac41142d48a568bc4648ad74f888a6c489525f6db1426c8b5893b1ecee26c45a1a62b2d3b4f85f276b3022b5c599ba779da7caec12762b827d373b1793b1195ce76431195ce76573b8c14e488a77192fb566b6f)))
(br 144
(br 157
(k 7 10 0x7f33c26d9e2b66e5954d8c9192e759544d0d366ac502cce22855b3db299233e9acd14527b5728a27a55ab95d6615dc6b053117bb3a96b9d34292abace7a55c16f1b67a6eacfe2ccc1167a71673698259e357618759d748cd14cfd34536325170f6729b7b09b3bd2d9ed5)
(k 8 13 0x2aacd4f49edcc272a2ac59a4f498d15ab652f6516d619a515ab6b161aa8c54c68b7bb2931b9abc6a8d5ba81aee6db035a84b366833d1a58d958a13d5093d59ce4285660aea326d9f656adaf0f4906da683569a53756a13f8c10b3cd58a0b93dd9dab4d5d8cd3547719a04d9df1e591324892a6b6a818fa6ce5356ad9d5a18fb3d358aaf028d9b29a28d59e89eb541ddaacd9c96727b8fa6a859f4b0c9b054da29852ca3fd3415dc1d55665ac7f2ed65a6b567219262c74bd81ae9b73d58af5db566212e27cb1599872544b8b159e0cd62962cf56773fb340ee7f2ee620bea107f60ed67759b567b57))
(br 110
(br 171
(k 7 9 0x15d66d545eeba54d1465945b783ba64feb51aa8289b6acfe2ca829ab69556df310b3dad620d53bdad6e1dd86133ab2f626756773f8cb28b3b105356d6b29ac2cf0a2cab1ae9055495f0651511183050c2ced778298b2becab10b316659c28c14ab56df19)
(k 8 12 0x5693626d5e22ccba7d977b14dbdaca29b7b28b6b06b13787b5869ceecf26c4a8b1549aef765578aa99a5a9552ce14556f70d88cdc618b10ee57b0d2213eb52c56513e26ab113eb5dfc44fe1fc6253e26d86b55142c59688c6459d862223fa76f659cb3a368a15a619dcaac456b35b783ba5c54a6d1113626d525ed631225ab776f63c0cd222d48ca44f7673babd9f4b30e26d6715e2fe9b5482b8b74cdfc2327b2325b57d9cef7b1365486aa32731aa9b59e1d9e53448854c168a0b3b3a54a9a6c64ae967297b1488b3d2d6a3541658ce86fe2bd1ab10d09dcb348952cfa2cd6df3b))
(br 106
(k 8 15 0x2bd9f7b185bdcec60820ecead0f60489aecead579775bd367767d2c35afa26c67a86f616acf4441433be3c66d259ead1120aa7f6085aa041ed5e4d9dd9ea1a58ad204516deb3614a28a4aceb7ace0b6917f4d9679a967a587d1369aa8413baf4da6ab3b7d3676524508cd0359decead285134d14553542c10f627b49066e1549a69ac4f70b8314235785185a6e8cef6fb584dd367609d57d9d76b3abc64416ca59d875be761dc3ba245f21a0ee7f9eda4c29b35ae7b55abcc429b6b599194f4aaa9b0d5098715a59a04040924d6912e59e59a540f67f0833db3d2aa1b283ba245a434a8cf20d61e52a691dd22cf02dd14afb5969045e5ed745b1accbb8cf24416f2f690cf4dd16d6436c628acfa5a869201ea44b5c2d5428b7d4f6925554b86a842d2a2d2555b5945b1ace2337)
(k 8 12 0x4ccec4d93f4b15a4a4a5cd51a52c5151a26c8d5acde230d027ede5ad2d961314fb2eae15ba1167c68d7bde142cebea7c6868ab14e8b156c644f89b13e55563854e96f2c55b319dc14aa8afb18ad03ad54b5b4cf6ae59ca2acead21a163655bccf54cf6962af850535434b2da59cee8b1116e0c1b7ced3e1a41dd2e67d255a28c8b05bd635550d129f658536df3b59c1632284206ea6d94d57d945156349032d969a5ae7a2d2a6a84b193d58ed6b3a2c466ecd))))))
(br 144
(br 106
(br 80
(br 155
(k 6 8 0x67d145999f0d19e29f7bbacd41ed3313783bd8c115747ccdb652573166b4a6357b5d7c599498a9456ad573f9451673d16740857a04ee59dfd9f3b)
(k 8 12 0x9b40cfc60b6c305368b0606d74d9ca7a33c33f033519e5369339a79391824d53d67e3c304fe9fa584d8913db3c51c2e7f770cfa589f9d93bb98b2a6b4b15e4fcee322169da0445b0c9fa784f94c8685327735a6d3c1f69b19438589ecc31353494b53e726b09dce4834f9fc8c94d57d199f856c66760d21ee728fa7b3cef6703d8bf3d3293d5363213e7b2d4434fec14d94d15e2cc3b3d27a52e9b190be59ab4ae1627b2b685a76a595c0afa6d2e726b13926d8236d667f3bd5ca6a7a998774ceb60a694e677319e57e1a4cc99cd69b4f0afcf6676b27a0b30d32f3d9f8339dc9fa7d6cf6149b4ce53f0eea4a7e5ce669529a5aa0616514a7a8b5f0fe3593e4fd6657cc32ca4f8794a8b6ef4d8d83f99f4d1673d0b36367a5909f9eac4afa6657cc22b8ad9c933a6cd676b7))
(br 87
(k 8 12 0x43d5c9dcdc1aee68cd9c0ee993093916e691b699488772dc9a8db0b5a2a04a226466a0487378a93b5a47716152d1e133314fcef5713526ebe9d89dd262a9fcdcda0d64ca543b8831ad6e26ca5a926b9ba059ead079359376d8b727f37218b3a7f5b0bbb38915ba0443a7e10dafcce6edb3d83d8b3d2e729f89126eca1199cd9c7b26e768113b4fd6e26a6bb389b9ba559e4fc9aa762d4654650e1ad0d3bd9c9da621de7f572768a94b6786db367f3736ae44e6d633e7e33e762fe47ab44f51947ae43a9619da64ad95b9d9deae12a4d9d41a6ba8d19ab38bd8cfb5d7e921d426ceb1d19b5fab94522a710bb5695e768115fb5aae2eece2eccf306579da666eb3)
(k 8 13 0x4dc9b464369663390d13267c744791a67d7e6e244955bab427a8f5c8b930e2328f5ca1ece2cc5ca1eae574abae49ea3227a4ddac5eebb612789b15f0eb39b851a3cab95d9ba6c26e621761d902cf55c33d026dcdd1ead02c6cb151655655a33e33459b9192b56eb334cec32e579f94b4feee19e8f19f0d19f319b89929a7f22a989ac5b91ecfb384cd9c1b47967cfc5acdbac35fbdcdd6657c98967b722a5996b3f847dec4dacd9f372be4c83f9f414d9e8f5688ce7c7f04b4cb3d67679d8cbcc4276434dcfc28c40cfe16536b67b1394c9391327f4db04434ce90b47875869b67e4ecad8d6510c9288b54c9b662ad04bc18f6ad8c1abf7b136133a3132b1117832b8991324de0cd657cff6b9b8b12c25895c155696d8a6c65335b116304b16d9367f9daceae77)))
(br 98
(br 101
(k 6 12 0x43cfc26e6235e7e8108ca3daea913640966b10182a699743732b6764d47b454c1a78a5aec8594c9f9293f89130576654382c5827f136bb0bba595eae276b11522a6e66510b9daae9fc65ae9f)
(br 87
(k 7 10 0xcf55c9fb0e476ae9712a8ccdc46502565937502ca7d622529f2c4ca712be17b67a6e7e11acf27c9ddcd1908d648534fa1ece2964da7c37a962a536c9abd3433e969d8c9ab8409ac8a99c33cd6579b8435524fb252ead)
(br 80
(k 8 11 0x7b28c1adb6970f69f17229b592e66a0972ee7496e25621842484ba04baa69b592531925192e25c25db77f3584b85b771934b28a48cd51e19e8f2169f0819a94616260d5d3e870b14fa5ca74f171594a2cd65a17764cfc53ee73504fb5e7e35d2d9a93e9b190730d44f478c327d0623cb152c5191e9f8cf23db64fcdcae23c9f176216810cf40b0d1e14d3f67338a913258b6c9f4bab45d494c344f99e6e1836d61d0e4345485d40db42a59258cfc61860db4f658b6d2e9b)
(k 8 12 0x2ce9bdac2c5825f26ebf88ce24b3a66b264c54408b5b6cd409fc6cfd0eab8c96b89bb6d345b676af8ba95ac9b28992b45cb343894f4c95aa914f4c826e6f83b5abec18e8b3167a5b3c5490253d33759a8cf13ec113260a6c1ff122345b52fa760d3c338c19b820e6e9f53d2ead94854b5c64982136471369f1374f54d5c232c9232993084727c3692f4f54a0c2ec5dd3c5c91954a1ece27ca96b93e9a08f2ec29a7e9e10b317bfa6cfc608c94d69b4f43d9c0990dac14fa6d0f571524a8a932438ac53ed71461ec6bb053e27ee608f27d82db4fe9e29f358c8674dcdcb72d))))
(br 102
(br 148
(k 8 12 0x22427ab13b912b3272a6ae41444367ac94ecee4f4a5d356957845c357111e86a5cabace5aad13e316ad4e49ca26d22c29c95b3dad858a841a51e4f54253e1aad6795f27b4b2cf4fa6994d88d9ce51a25d2d32c305425fa78b11722fa045795722d6665a36c20b6b1534658a12fd3c5f5722c597613293d166af16627ab39697ceb551ae53d3d509571622c6aea110207f4fb04cf3bd9d5a0eec10ef4d2cc3251e4b566ad3a8c129a0cfa7d2d82a129a60b5c152a6b3ecead32d142c481c78c386850b0cb71ae509eeb615b2c9dd662cc9ca846496540ab59eb5)
(br 142
(k 7 11 0x6b3185baccad3aaa457e1a4fd336bb2425d925881d6167b5bae4a588de0ccf9f8cf9b8b4abf8333c67cdcd3491522af330af37157999559fd357225ccf2cc64a3d5aaf03baa56e29695649622a4549dd66594ab8ea67a3c2dccf54acd5a35d5514d2b6ca752d453eee536c26489bd2d9e955ccb4ab962cb)
(k 8 13 0x3b85730eae0eec3bba844f844b6d2e5b93906f9c9d4b3c54eeb3077ab82bcef6715e97678af166695bae4a28a2a84b9aae96a5ebe28b159d81426596a7b890db112a4acd2e5248950ab4349124b57233d5361059d5cae5a4fe678ada7cb39e93f166cf27216dae5995b5ba283895b494e62b3bb2ac44ecaf095126cb2db080f69596acaa32caafa68a693f4ceae77097af899d2e9b2d07b16eb627c2c6ae9785851a24b5456673b6b8952ca8f2ca9ba9a1ac0d7894ad944348f67d165a0cf338db4ba3e76690fa41897358a6b0c318eb6547abc1d52e4ed1e069679168f14d9f9455965a6bb389fd945866630ed75f869dd5a594b5b3c23c976091529625d634556d7cb286be6eb3b3e8a2c62b3b1554542e6aa2dbb9192ca650d695a5d3542c9)))
(br 100
(br 90
(k 6 9 0x35cad929998ad8590b1863a35d6b9d9dc4355aaf2324fc8933d2a2ce672dc29f673393433e764cd36515572af4b859dd5a27d1b4ec4796e4fc2daf2d0894793628c8f85976cb)
(br 86
(k 8 12 0x13126387036acabacc4ee9513727e7dced14a78286d26929a52f477114b67a9b19b293133c9888167aa4476fe5f5294699ec10b150ace19f672855225d82751429888bb38c19accf549568a25c1a56f6706b8e9723483997234d9cee8f2ea2649a224cf1326b3bcc52b2d0694b4204453b9ac30e9a4fc9fd654d2a94d549d6ea1b49f98457e7e36c9b9bb3c2289b22425acfd89acee952ae9f867cdc1dcaa54cfeea1a457ae559368b9969d6ca42c57eca8ea9ba509fbf94625d9e550cf8ea9ac119e27e7533eca2f73fa6aa68b0d29e2b38906d9a59e59eb765162a14c67627b5f050d3e662855f9fd66ea2ca58cecb39dc526669dadc5c565a291da4cded628413f4ccee9b50ddcb706b3b81de328f9dd9e9b15)
(k 6 10 0x9fc555f4d07b59d7621e7ecb0679944dc569a515152e85529b1551582a10549ac5489fd856f573ba5a4b5720eeb929abb14ba6aa4a6ae6328eec150899d34535af3b13bbeab258a862a95)))
(k 7 12 0x514d08a4ccca4ae73f8a939a2d34284cb2aca411ab11de7611ab9cd542296a14761a9513e4d4a689ad2e529f348343454a4b996cd41b7372525125e5b1d3a82972996959307494a63b4516725e9b150a19d9962e52996cd51a25345524cb059ca68a28b199acb48e8779d9971558ab4588a7a8a9f0b9969970d94850b3cb12cc1d47f3b96d28a779687550a7e6a2c426e967f166312992e4ef2d32e3ab5)))))
(br 134
(br 153
(br 171
(br 79
(k 8 13 0x1690b39c8b51314d89b4e72ac1438c12d6a5cb45dd9a3c913510c514244b558349b8c44668c5415821bacd1aa2d4ad2459a18c8741583693c90510f6b548bea1d0564c741eeb6334dd858c913165536c543864cb46486aa24a25a4eacdb886db345bb7454b160b4111d56d0b5b82aa84916a850aba65ea2a9628d76489d5a4154ee34df418b11ba8b9aa56942d446badc348d5169395d48543a85834d16a0770f27f5adf4b72aa5aa858252c508db598db56da42b4b36d865ceeb33dd6d9a274cd30460c145f4fe1fd02204eab56e816d422a4c1cba1c4dd2ead3063050e4bd3d8b29)
(k 8 17 0x25e7eb92ecb31a37d8bb179a0a9b0b9f8dd129474b92858223aa0dcdbbb7011a858eb05722e6cbd04536e77763dba7b033572505bb8f3dd6cbb8f6c7bec9f875534aaca5bb0b3b83b86163a85669bb6b0dda6a52214dda0844a144752942b342a70addb59ecaa92afb59adca69822bcfbd180878d20b775b8f616a7b142c14ddad0b15b3d92d44850a6d838f3b95f5342d6d242e5b419fb24a698208f3dabcfbd195b304859f6cd9f8cd136470ada68a166982570a1216d628444dacf67dadd66d50773d8304cd3bb2419a7720a69649ad5a354dd92c60860b252ead0a790c5053a4b43812d0ec13bae53621cc52b4a15d8b9262c92822b52e28329adb355e314bb84297422e568255434da63acd11e1d4ae09d42b34ee7b0aad358262a3423ca12bb5566db))
(br 155
(br 136
(k 7 12 0x30b732ea2e58b7731a1dd364f9754e465d9345a6dac17365d8251b89c228abbdc6a21ba8518664d14153734db169a2ee5c5bbbda6c62a8a3744fb169b73a5da4628a16a862b6ea20b37b08559b6e8b631aa6143b853d1dcd6e0f677355360f677356d6355f60f6970a8b06e63bae466972af0c54b8853bacdb75f)
(k 8 13 0x4c4bf9b745354e116b5a582629c22e569454b5ce5aa1f7150b54b1524548d2ee9d3ba6d934d0a1da54d6294dbaca4948a5e9c36e8783a683263b85534515926ab6ebeaf2822a2a2951314ddbf9ec3362adbaf8352c59a46e98b45b4e9c28ba33d9b75fa68a2b24a891536d6bafd04628a9182b918b694696913f156a85ed375f0a91aac12f7154dda5934d50dcc8a9c2554bbdd6522e606950b2a2e6d5d4da706605a91aa33a84649ded69b0a14f982708c16aa141aa64e5eea0d315314285828ab56d211546b04c50b32dcd2d5aedde9b4913626d435d46685150e25b652c616ab6b2aa36c6dd7d55b4d0e532d))
(br 107
(k 7 10 0x304cdb0912691c22a592774fc25453b09123850a11ac12ea8ab24ef770b0b066a57cc327e5213f4b0ee4fc2d9270cb44fd4631466adc3589785b24e1548b8a539b2fa656ff6b282b9ddc34e43b994d2d6df0b3ed3f11)
(br 91
(br 187
(k 7 12 0x9e97c669dc1dd92ad1722256642cfb3494f20c5f252b3428949ac56bec94c2cef2d089105449dd3a2244e8ce774f831dfc775c83b8890414ae9d0f89d159deb67b13d4ebed67110ad94c1eeb69f0893dacefe03550289c79ec5a69b3f2ccbe0811ac4094f1e7b169a6cfc3eca69fa78c30c9a6dac32581a78b9d36d6376b67b14d6ec2c1989d3db84eea1)
(br 203
(k 7 12 0x2a25a6823769b7f161a6cfd4f13e252890894ec44ee1dd720dd4f94c42992535296e9dd425242271e374ef1159d6ca68a69dc598dd3bcb6fe050512a92829d969debf6b2ba0c13ddce9a29369a7a7f0b0c950aeca881ed675f88a5afb)
(k 8 13 0x8d5043769a7bb5a7e0b0d0d9241515a0cb419a8ad065a5cc5cc8b11bd9ecfbaf9dc2d34db5abe07b3bd46e6089a0a7a7b2e69f2cc828dd2ce820ddb6d04f65ae16779685313e534a6decee5371e7b0509dee63c9f75f88dfc29a5f2e6530dda69dcbb3eca6c2d434f0b0d3477111a0d6e7e28264dcc6198fa0cb4b9a22504c324d6c5cc5c9baafbd97331f2db59ecfbaf94d2832d0779683bcb430a771e55f7b3d9f75f0d62e4f6586235b16912a533d814d427bbd82e6f67b3ecc60a6da5126494d3e1126e94c3761651454b0eb66b0a96e8dd325427b3bdcefe56d2d15b3da7e2e63394c834f84d6e67b3ed0b3ba869fa7)))
(k 8 12 0x11ab30b93b82b68a77858284f73f14f5bf36284752582ea84f6774db243aa161dd4f1ec3b949a7a6ef6c329a578a13b8324dd3bdbe167da7c3d945315363355e075b0b2462857e5a7764a6d5a169adc4413f49cddbc6691b5f59b6c59866992ad1c2b3349293844569ac90c9a6a5270d24299b636e9b735085c9933f2ccbf9f69f070cd6920a7d7cd2ad64b6e5a061a6d8aa90c63867eb9046b04cd315b6b3889154d43353f293841f6275374d8ab244fad60c315a9b64c569b7310520a61ca59a034d362aad6484a9934d08d9aca5834920a4158220a94b343494b94b053e2b49494f52e0ac1375862eab370842ebebaae41acdb4793e063afb6cb092b0b4b9291a95d561cdd7d36ad64cb42529f6e8b5508c3325725ac2d8828dcf75b15182885149cbc159adb26a3360ae159c44ef77)))))
(br 150
(br 155
(k 8 13 0x26d8389b5969142c16de0c58f122b4972bdb6cf033f0b93aaa96626ae2ae5a68b830b5d16c6cf17266b86ca5146e8cf60a2462b244286dd5d8ab9b8867dac2cf0667b6ebf111c21c2bb549751b69b16e6195146b04e15ccd429eaba7f267d89f305b655cb4a1eabdac59becab8c32ae9f60b6c428b2a2ed67d96355db7972b85ad6e6919270a34abae2598c36e88d30d838335859adc64d57b5a7c55cc327ed67d856b0c56a7e97bf1665948d5b8a598c599ba26d836b4feacfe2cc5cb057655413755b5e4c7d81ac7b3faced61ed656dd8d9f29)
(br 159
(k 7 11 0x182cf09712f0b67c4442e2232cb4c2f1216a752aa8d15746e26f20ef7762c5bcf6cb0ee55d454bc2f2ac918a19ec51525b99ecd8886935dc252ca5b5c67946aba5426f362ae6f0cf56d86174564d94304e1c68b7a28b7385722eac19ccd4af9f60bcd174ec93857621c193ab9dc97afb24b3adcb2b8616193611453b9f6b3aef6307bcddcd9f41)
(br 165
(k 7 12 0x4c48281a5828b1ddae12950b04dd1822a4a334b5c046ca55a7f60850ca5ba77b3b0c55c446e2afd1485ad58255da315a57cbcd070a17685dc6e76798b24252c1b785da172907f31a6994e148284446dc0982c9b8cc42d652ddb3866ca585374b8a8331ab85718a5f5822bd5c60ad4abaec3060a183810893bb4acd949feee9f)
(k 8 14 0x375393bddc4a58233d2964aec64972438ad415352af2913eaba1d824a42dec9358c967ab52edb03498f3fd06d21fca0da59efb027d367f94a82252a0eac67867d04ef93b38dd3044a5ba13e7fb4a1eae0d7b707baf87f33d07930fe609bb575bdac0a2b24c14d9675f6d83bc3c1679f2be1dcfe5061fb7b5a2c51a1efb5b8b78fe2d2ad11b6cb7252449823842b5b665b247fc684155ac91ad3496fb89bc89b48cb5a9deee3ec3786dc6b6c8909f6584fb0423db6cf56d854f2c227e9e87064ab4d67dadccf8c128a4554519e6d6498d60ab43f915b4ae5b619ead7d8c91823fa7d9677b3827d97290ff412be32e5383077bb8c513ac9988c50c5b4ca5661c15a53f2960b6eaf43))))
(br 148
(k 7 11 0x66d9466856d9b69a0d5c66862e05834914d57415a85b5b36ca19e60dd465ed75da48609bab73240fe69c487fcba7eaf3709f36eae55c56d2d962d44fd2e224d411b055b9429d13e2856ec12a427cc33aad5ba2cc18689222cf40857a7ceab514f1745b93e75abd5407756d5ccba18ada7c159b39)
(br 152
(k 8 13 0x177a4dee82cf384b283bddede5dd671f6b7cfd7c415ab3908bcb830cd628d9f6b32d97b394157eaf0f0e1a88b4a8b650cfb5d26825cd9f17350a92cfaf8183491ba60d5dab4d9c8c5354e10dda68d53850b570ada099733c679dd9270d240d53fdacd59777316b36cae3257797a687b32422a54e5eca536e681679c2a187cdc3053e414508c1abd35ab4b2b2b995b15bd9dccc58b9eceb757a0856541cbd6d4bd395b0b760850a256ad51930eea11ae8bb789b1425a4a0d16227bad8a2a5e16c9af856cd2c52be889bab71119c982d51824456a2ae772bd5a2d58ac982840aa42f75fb98a9b2abd49169565aa172d59aa8539020b65bd945afaef9b4dd0c628a928ece3756e4e5452160eed53d88940ad5431167855ea215b052ca85b4aa5c33f)
(k 7 11 0x32cb294270d642846dbd946a6ae465ce46357229abae045ceeb594e542040ded6ea1142286eac503c9446946b06934f149284b72be609c277bb94f18361b3d0c2beb1a8457dcc5054f50dab655c8a6b12c1302d5a4cdc356ea173738885b99e750b966b548286bda56a52c56c2d9a06bafb2e8ac99e94960cc188d1527528a596ea23c9b889ed9f7b52c428a21ecb767aee6f1d)))))
(br 109
(br 155
(br 98
(k 8 13 0x6741aec4289f9764754a3c214d654a5c1b6663d87327e5b5d9069f13e1520d587589ad2e13ea90cebb41dcc4b416ca1a6aed1e16c3d982bb20d3e0a9678991ed768f0f641a7c8e06b509952f4f28a15c33a5a830ae15d069f1154b6ee4ee6a8f3489f2ee6ae6a8f1864f91e571629aa5d4213e5716217d929742ab49a93513f4db98336ee42d36922b31d2e613ef6477074d8884f96667d1420d0a13b5da3c8350d361e5346909f2c6d2a8cee2a1734d13eba97360ca1a936329b3f2bda4c1ac65367f450a2cd6ea0bb4fdd44f95e9b0f96c648a90f1b497679110ce9f2922bf4588dee662f67b01632d67c3ed6bf97c42a9e5159e8f1ab3599e1ee6697145c1896c4666671e85f3566b0428f7733685cdae1ecf04f478bf33152408ea97132c184293c8aa5a699999eea9b)
(br 102
(br 89
(k 8 10 0x25ac3a7f690979fd1429b2db3c3ca698b5ee3a5165a5ae2a4b4bdc546a8eaa6cff065703b92a810ee8da6a5215e274ee8129a1d63a8d02b9d52e4a4eeb1c19ac2337b3d91e2848ea548f2389faf675162584b13ad15152b9151b49151450a2b7b08550c3ceecf13e478754e42b8d6694b835aba7b1c24fa72419e858a5d5a2bc2169b570e1a6a53494498528b110c1aba5b5d253490a4c54d2224948cbd0692554edc4ef33)
(k 8 12 0x9f93f9ecb41ab4d4f9631913fa6a52534a6dc45368b3f96e5c4a44bcb7066b189608514d6b14b8a2cb55ecf042dce9a09f60d36924f42bd0a6ada410a7b4ed36e21629713d358a6af9fccc4b54214c4086d224ea6b22a678cf2b9dc6785fca6572e277999ed5eb927e28a58cb4fa7d894a84fb085a694d4a5421067510655d9d298b51e7de0cae12d45562970774583b8b51e27e7522a815784b6ca75252b14be0cd61dc58485a291d3a9028f16150e8a5951d3a84b6ca8aa8a6b58a5d9e10c4a43b8ae7535a3c087433ba7c3a94558a5e66ad))
(br 106
(k 7 11 0x1f40db154dae427c8e292afc550f3bacc2634516715b888ccfc2bd5a2bd6715a68b91421f53f191498ac77065708cd367252436abe2a18339045b0c12ece2face924d55f15c19ac06d47c555e23caf5688f4e457a771529a9d8af4c91c9d95d66bb06d4555e272af5c82768b1128a266fa136473aabd662933913a4a8959f82e7699ea1447a76e2a4d154333)
(k 8 13 0x968ee1d49b59b04305662bd7212d60acc4e65a136671dd9270ae52b1517255d355988503199e8f42a874515743c6db281d52e1376567aa44fac225d626da28972a4219626d4a89f4fc594ae53cd699a5c5946db493fa2a1ecf42cb4a6a82b497b4ce922675f079a48d66228a214dacf25aa4ccd1e5351d2ceaf2be5c69b2d2665361f4935c5592535354ec4a90a1d67e21464c56931d1458c8c3135309a65206128a7c4f834a7ca22d2cf4b9d63a2a44f1733918bb9a7f1d16187cd51a2cc7d25434cc56225c9b095248da7353c4a4ae4a6669f64cb582ad))))
(br 171
(br 153
(k 8 11 0x28427ca6089b4b55679714d5794d27d5a3556619a44abc9fb8dfc6a8aab3444b5566044abeaacd355722146688560c142259a9cb555a8f182828a6b042bc9b9cae5aa0b6a927632aec2757213e8e84c0f4a1099ec4b6766d54a6d8a8708f6488f60856b063a08f9686b26d82ad8286b1432c4d6ad0a491385428894f6aa18d2ab36688517f08f8512950d3cd66516653cd6ad14f9684753ca8c753a82a6d8a970974c59219375608598b99d55ac18e864982ad8288519295444555662cd731d09f609732b52e155672d13e4bc14a695a59955414634905e2148ea555a4a48527b5559d759a77)
(k 8 13 0x770c12cd9a82cec56d4d103675759b390a0c467e1456487760ab413656a238d9fb160a3041554dd7677391825c9365d85da3d972bcfdab3110e15f2e14556b2411f83534aecd9ec744a8b360a0a08f26277368508dd7129e3170b47cfd2ec904fa151e11a8f4b8b312a9b129626762cf06432765729e6b3bb055a3043588d1ac9d9fcaab3056954aad75660ad59a3c51567979f95c3ba929f83f91f3d0fe77598a79626b56a5d9a23c349529f0524a7974fdcc2cc59a0d3e1525a4db650c1524a685a7d1ead08f13e3053a655d83fae4a94da1c4d88e08d85ab51e20c23b49609ac7fa7a5d8b2d))
(br 179
(br 59
(k 8 11 0x252c1668d55c8324db2d1494b516c325a449829f56d3c5359a9886ad946a94556d24b28c1a4cd62a4d48a86b5992966abc4666b499c8b9414386e28a83b1bc4f89f649c38d368679b422d864fb068aad0aa22a2d9bed21666fa2b365b430d9cb57b12d649cd5a30416315ad839b0467eb6c18facd21ab53e12d6483e90ccf66ab41b49c96d9a6aae55e4b4b78ad8a88d01fd28da9f82b0446ec22c40da24a248663c431ccfe9f8cb3451446da6de033c2a742d846f56cf8dce69f3fb55673b)
(k 7 12 0x15e6684fcb58a05367a3c9f26a852de67cb49684f94c6b66abd5b4315e6a847a641126d47abe2a1528f17610d5b0818a982bb29a7d8a10a1aa811ccd225a85073969a59e8f034e7ca656c3068a5a4db6f21a7c6a99267c732ed1eaf56cec15e9d13957b5572232a105b96a32a9151298066e7e5b219ed071954a7c5365a27616e9e9f0d242a74ca26aa694d96aa4398b69f8caed8a87))
(br 187
(k 8 13 0x8299ab319aad0549926dc6864982ad11ac59986091966accceacaa4943b88c936846b044ab3447b2666ad34cb41d4d60ff2d314d5b35662674905a67ec9369715241ae9ec999cb55a8511d3352d2661233f1373318aa58a04dc15826698b3359c4464ad299848ccc1feda26e632d628a6ccc53d3fb4a672d66a84293391053f949b4a1f2da793922a9cd94335359cd240e15699b71b480daadb8b242b59e4d60ac1c6cb686027662ad96a2ac929a9a83a95b2d8e85265aad8a8a696da8a5ab382b044146356864ab52e08f29ab53e4444f949c2a149684e9ee930559b366677)
(k 8 14 0x98ade145a4a631b067ab4cd316e32dafd0c5365a56d452d296d36e25657110513a829dee34d0cd4488ab04a6b34ef49d3971252acd2736222c522488912b319a2b482b042e912cdb89debe19b711362cd9aaf0b38285a4eeb36685ed529b62c46ff330c5286525266618b330c910a58b3542534872faa6a858b4996d3c287456485155ac922250b0488b16623146785695cbec911962965057598693055b051828cb149369033c2e830ea5f568a6ab58250ca1336c19632bacd9a2848d106cf4458b459685f12d28482c458a9b18a66951334c6112cd2c66323862875588fcbeb399cfc0c99dc542be2ad55c88caa49da6c9f85b17e76bb6283068a22ac1336733b094ab50a19ecd50839b1431a3c5fedeb39dc6ca08cd0973b8d88ab04c59a87d23cc58ecfd2f87)))))
(br 154
(br 79
(br 98
(k 7 13 0x7f29f330a67b0a7dd4ca56822abb42e9e65216ad2165dc651e06960cb45bd5b9dc54a625b894a452596524a77329a6ad15bad3c1167e56e2a275822b69dcfc859774b4784fcf75b27f0b41c650f672e252cbbcce525489dc5499d2420c99e255265b98b7a5b3b0fe5aa934b19644430a224527715b7cfe32d705b9d92d6fcfe27e11cba9969e5ecbae0e328f183baa6d7737)
(br 110
(k 8 14 0x4e52d0ae2735999c542665a0cb4c9b49d996798aab45096f0aec467f0b8c899ced0b6b89ca853d0999d933509dc3363ddde6711adad450933143951a8a121ecb468bb855246765b27699899ceeb67b32cee4a5395f57316b1988b048882ce6e574ce7659c6bced750ee34f3b5bccc5fcd7119b7d9e7688d6cf62772d4451616f4d4445b9115a95b2d85860d0b3bd9c1dd66d765a741f50f3567632c9bcecae35ccb0a5a8a779d94b10e1b4ef3b6be3c2f02db6f3b6b95ede2d54513bbf8b588ce4077b3ced3259d5f15ad8771336728a9fa972d85877027739addfcf7a72fe16711272a13bddc3784b16ceed799ac4948a7ded0b1395ad2f02536e659c1375b52cd7bbcce222cf4b115b3d3d961979b42c28b29589455a8a156d2e5a7f)
(k 8 13 0x3fa66b31334b42ccb3e153b395889ccb55b0505d8b9b5e673f3685b9af5b3d93759ad41dd964656610ab31322ed1aa10ee598d765a762a13613b5b8ccfd2d04c9decf3b2960fe7717687b3b2c3b81eccb3ba75624644fcd28db3b209dd66d782826c827707b3ba16464999193696c2db1e16eb6779d88c9146588b5c1dcea53c3ad165aa15a898942415361fd967714221661479962964b1753fb2cef673073756b044ecfb5084e6677f0ef3f1434fd38534fb50d3c52cae534fe77bb83f9dc5689dc54fea113b3f83dd6c7f3bacece22a572768a9fc26d1959aee6ed5)))
(br 89
(k 8 13 0x3552d196304d5b7939096dd3ed9f3f1396e93d16196ab4b570ccc56daa3743591967decfb30a0cf1995d3dc66235b9f8bfdbc7b1321eeb6218b11624b33e0f6f67b67b74e119e2bc999c8afa738509967c662ad59dd9c1bb390add162b7f9d81985bf373f4cc969bbb84ceef0570a5c565394e81051b05b0a3213988d6c4f519a1b2c4ccbe9e83ddbe3256c8790c161a2f1ede57097333bcedbad708cd145ee928bad83549188d6e7e1ba770f75b0adbbbee664142560ac10ee879161a4a1ad87b678b11ee66dd0bfc56be1ee66d59dadc4b5f652428ab1359515159e5dcfc286ca2c4c516367976af847c1b569315bd9835ec8c949af8d5b2aa215b43aec54c18376cb83cf9615fd5fc9cb67737)
(br 84
(k 8 13 0x223191196bcb446986ad197050d799ace14596c467e25a3dd35312f69761826f4b31842d1e6704f8ca1ecf2d13b466ce6dd2e26c3dd2e6f3f67b141f4775193626c21cee62a8e5a578458a322cef6735d9659d371dc25c9b3e90e2cf3b2d843ad4ef2d16a46a849c81626bb3d2d3ba28b1d141decf39bdabd9e2843d84ccfd331ed5f5b2661dcb0acf3f96c2c4583dcccbe05f5899f4543cbc9af333bced6edd19e282ad828cf136b119ead9ed6ae1)
(k 8 15 0x1dc67962ad0ee132d70f6775b8772b5633b0993b919568991dc52ceec32dd732d1862b6c307761a64299862dcc3a7a362aa103ba5d624549d28a9cabe1ee6622d32775b8b116e16ac305acfe16b74088eace7758c641b4c111d278cf43ad4ee999689915518642d6f79a78266b7bdd66e65316e3c8b51874f03b1ad6f734c8cf4ce72775081dca6b11625b0b7c3ace2c46326ec3a59ac4dd9e9b57b74136b94289fd3c2e65b1950835a171926d5e2cf4b22b7b2f69735d860d71926c4b9377f58b142b4b104ea86ea286727b5ab84ac90f0a15bccd824fc52450c674eb72920bbb9cfe33671192ee7f37a2861aee770dd51a1eb707d50b045253b5ba74374635bcce72d5))))
(br 159
(br 79
(br 153
(k 8 13 0x2bb1b26e968cbb070bab859942cd04db056650b544da16dd07bb9936c588dc49e9974dd8f5790522aa120ab7a48adda53716e18277bbc162227b8320b8b42eaf590a2a0b11cb83362b4915b2668a16f9782c46f60c52df2e9b9ec6ddae18a5b9ef2f9bb99490c5aa6bab0cb44c83b9a60b11bb8314f78b16123f170b1053dd6eaf410d55998a26e9b13788ae6644a4dde82166b7c79eef60334af83b998330773dbb5c1eee6334c588dde362edf60776eadc53d8a4b70625a952d25318a8fc5d5e174d05ec9677d396929ab0cb47d9152d2dd2ddcdae19a5b466da5824385b6be2c5e46cebb69a08b8db4ad96e3eaf3b)
(br 150
(k 8 12 0x3ec5d596324dd63e760dd2b6af4d4ecaf830cdb5d965945359bb3e3696111327527735e760b3d48e33b1528e99bb287dad3b3a694d29a70f0aa35a5459db5c5e1f65a4aeac3c79db5caf6f192415823073729e4d832a328fb3a1d8abb0b2a9b45c996e4ec16b110c165e5dba2eb1962a1c2b592668a6a6511282b16e9dece63c59f0a5b56756979594376f34d050b3454b74ef71cbe4c2b4cd374ee15ac9594375174db3818d93652ce6ed372f832225868230443b14bce5c6286ea0d6f67a6e2eaf0b)
(k 8 13 0x13a811c3150d72de59b34ddc2aab05105668cd6a888d6dbb4104ac1582091d4c15ba2a4c185694d8bb7c159a2ef49177576ad345370627a991aa0af8362d35773722241582167050b3b7d34b56683bd9c5795b3baddaa3158f15c3888c99a5896b050b11825bbd96b156bdbc5baee771b1661193aac46baa59a18342eae88ac5ba50c8f0adabb2c5be3615f7ed764815b57bd9378307b62aee6f1d2f67d8ad3746bb1423159a8acf7513b569ba3375920a70d9482cedae2f07d9deee274dd13b32b15ae57b78a920a5ee23410c5c8abb651ba7d95a4d84db74379b20a416ca1129d4f6b218b5d22244ae69da09ec6bace888aaa0b9362eaf3bad8c50f7372ce872dd76314cb8cbb76f6b70ad6ed9e1731)))
(br 84
(br 100
(k 8 11 0xad2cf4d4dc5694d88ccca08adb2a873129a8d8951aea0d1442ebea6cf666cd15a2b4c5998b6b149d81ad2e6915ecaad98c1433d2a595ae8283ad14d75a94d0bca6c644ed0e4ba6d8a167cdd9485b041acc6504ea1ad9e8d1413b8771464db3e966596585ddd5b2d16a18cbd9969d162b56b88f16955eef31306414974311930686610972dc1dd2e5b92e0a25c8d0b72f92f7712ec1319ac359365949b9b849287454b96ecf5692d1112bd2e14d416ef2d2fea419e492225197e5b9309b98d458b1d)
(br 112
(k 5 7 0x1332ca594206cb715696b2d0599a52e2b4b393326771bbaccef05)
(br 88
(k 7 12 0x5eccb3b92db8d142de770514603dabcee756592d4742248ec64218ae9eec632c4b1ef2e773ad1456d1b4ecef0559b3499a622628dd048cc468a50c42d47572d25a5368cc463a33d8310b51d5c4da331196b14c1ab685859d0e199ac33c929b5786f6585c6af1d504a5a168729685b3e5a51432b572c8b5316ba5868b4126296d948d9319cc1676dd)
(k 8 12 0x10506346cd63d96616b2db391d0a13dd2e6e12ab925a2961dcde6b8eab52ecd23a4ed19b38cda6c9693bc3a3d2e29a1ee3b7b29a1ee3b4b9bb14bba1646885cb443acf3b0bacc6ca59e7659d7796a048da0898abe0a4dc4ba6eaf29685cb63add0ee1de0a444a1c74358ca3b87b0f677226ca7529a1ae3a9511d0ef0535ab41453ac662228a8ec64d205928361a28a294643b29d44ce9296a77053bacc0b4ee1de828e817cee7588b5d9a5dc96c2c126368d0492283be44a34291b42d6a46975092952d43b99e0ee4735d1533410a2a66af8d92d0d75785c74ad85756d339d88b594ada673b4281ac931b57c15bab7))))
(br 91
(k 7 10 0x5148dccd1911a224589de67152b6998899688d09a44a329d88c144c46609383458a2d9418e67118d9192635b0eecf0d3a5c7725cce76dd116516364ef064ed1b10731ad8a323685147156789e9127b99b5433c1de2333bd8222abd055f3dcceb6223395141dd5f5c8a0dee93338d92d56c3bb3c34eabac27b3bcce76cd)
(br 106
(k 7 10 0x19a40ced3d189c289d40d351d2b66cd5fcb983312763ec62e833b66983330ab9ec575d8cf136679835d91c14d8ce0d16464f657bd9337dcdc259f68d9973ec66f2f1b2b88cce59e232c1b373b26246d313dd6c2d96a56d3b98b3ece2327b262fb2768ee0c206762827b4ee635bab856856e5c978310a58c5a8a1d392cf6cf3ee6e77)
(k 8 17 0x13104ce6c973b25a4b5424e6f61439b8dddc5087b9691bbbb3426c3bb74a6a3acdbdcdc132770754cc64288773aab63a4744e92e274ef598a8625135f12d3bc44ad92e15c970ae776bcee0a4dc198ad26e76976297b56c464e61363f4b9154452d4e44ceee6592cef9b1110af1d62d5b4581fa5c4753325b36ad9dd361578e9dd97831194ccbe0d29912c1339b25b3c4c6b699d5cee232572b699d5d2e0b6259ddaf3b6e899dec5c5053db5c1d4be119284f77b9b820a91889427b6b95c046707372bab68b46c66258d79da5c0474ea579bab68b32c3597765e6c4dd5b459398decc6615c47706cb2588e91199ded5b15f415231b3d89992cad9ec614cf8cd9c96a67579d9dd9ab12ca5a850a541ee673d2321a5193a96b2d6693b46d2d067dc65a13b7199ddc58946276692b97799a5e0ae1)))))
(br 89
(br 106
(k 7 10 0xa689d282cd9eccc2b597a183636f9dc66722b59716badce43fcee36772be9d93b0b19dc667229b5b2b73929b3b13a9dd7e363ec2fdde66b7026ef74d4e8274cdb5b16bdd3632169ceab45a6835d0b15043d89b239e6f71d026c85cadee9a5aca1ad7699dc662a535630f60b67ba6ddcac8fb26e9b8314d4e55a28c7f4493d132a6a24f60da9f4ddae6737)
(k 8 14 0x129252b109f9ba371d05869ab746899d351d16e954c937096dc4ee4aa648c95aca91ab8ced63151394e8bbccd52e108d1bed69daee2c6456f67b9b94547456e8b2911b237291ae9bcec5a4ecc68d0d7999339b9339d83ba16528104e9dd0225cd720412e86999679da3513054f89da669113d42889594549ecee8d07f1ad0a4483ca155a08ea76e2216ae6b2ae26642a76e27b3ba048d8a0e16668e844e165a19e46d3496c752a4a51da296104cf176140d049bc762a695b88ca7a9526705708af96f46d199d856d6e5345099d167659416e2da2d6e52146b7142489dd9e8526e2359e4cc8cc6c99d05659dc543da720892b7172da198b4a51b9d8b716b3b8adae2773ddde670558b34bd93bb596bcb9114b85da762bcdc4293e975684ed3e972f61a61e1fcc19159daed3e0cda0c552d58cde32c5))
(k 8 12 0x27c516528d12922836b2a1a4cb27e9b754294d23d2ac928a12b2d568950d72b65b4560c7455d76658968b79de62cb2868da660d73133e8a59ccb12e9f96ab5930514d8da3a474c9162cb252a12b623a6311aadca58223c59e96a1679168a33c8d0f61dcd7358349ac3da859ec93852a16339534999120fa1a4d6c94b85dd67359dd9ead82b342af455365250c2b6d30598867c151d2b667d142b6ca8ecc427cbb33e8b3b8d840a7c4df2b450af4bc166619a32e1e53f1e6314d8c99620c8f21e9f6720a2050515ac9a68a14b8d721d8241460d3482a9a4b983ab30885d3546324870d3051025d5921a60b4db4a7e5ac5)))))))))
(br 112
(br 144
(br 133
(k 7 11 0x292595558c8d7649f4569776baa412e7732d5a0eea325e7acd0b52ed725dd574ec27a6552d2c4fad5ae08b4f88bbb867b3d2c4bcfc27ebb478ee116bb6b9715552f5756cb4ab858d5c31ac14fd9e772527aa082b52f77097bbd5e660ad3bb240eaad15a95bae345c87756d567e0d32d0a55cc4435c5de954ab28b95252daaaf6970d)
(br 103
(k 7 10 0x928774a94b0d272cd05b9dc9c8489dd5ab36687712f8707b5b89126c0cd662b79fb2ab4ef6792cec0af65868b95a99b1105dc354a19a5a9d4bb5989b11186a9487976b55c93716a92a524dcb71b697b29a49b8aacdeee13765b381b6336527b55a79dd5b2d)
(k 8 11 0xd7306aa2d75556cb43a8c12e4ad25abdaa8a5a6f1152c3499a726584ba677f2b57a2d45c95b2909b4f84faf5ae5555b33968524bdadcfc1af3baf8d79f898d6456b533babcce4a2ae5a89cacc556aead669dc4dd9acb13e6b9291972b8b32ae773fe4c594ee7556cb427cadb8aaa27daebd9eac4a584fe1aa52d6220db4f52d339686ba2c68996875e85ecfc6bccca7847b5e7e0fe6633cd85495a4f0aeb30b69f09f8682b9a4cb5682e54a59cb56a2cc9f5e86c4f90d4958217a56cdd6622c65a7d4a33c18b31fcc10fe4ce5aad09f2ce5ab508b56887548b34faf496bb)))
(br 134
(br 150
(k 8 12 0x2b4879696b859ab4da42d945b97a2f48560d545e96e35d52a529235d524446095a691834926aa08ea88ae41a4d79a8bbd5d7fa08d797aa66610ab72d29717a43cd75ca9453d373f89bd565eb312e568c2aeb0f428d752b06529d21e35e6652d3321e99e6c6659c9ea67572af4b2679b2584fcdc2867b2f25e4589bb2c99a6d3ea50b74de52c116309fbbccd579bacf06bb15a167b4ab4da878a92c6533045bace7f0ee4b8a0ab4bbc9ac769a781365951f7725d5a5dda67e2ab9307fb29839a8ad15a6dbbd8c4dc3e6e166b4d3d3706753a7759a1e5d8b49d41a4eea956dde66cf17a56569ab8b9b2757a0835eaf771ae5c9735dda6921aebb0b9306ce7f28cc288bbbd5e962b4a35a4c5ac7579f82ed12b92ae1dd2ead0774b8c14fb5e670b)
(k 8 13 0x1492f4672f5443b96e153659bb3c546ca9a95da4981524ada9b69196a4d765e27c53eca65da467976524cb4ed74bbaf619e4eddeeb519bca4246a267828592cf1aebb0cfafb042bb6528eea32622aba766225d5d5a435c6be6eb6bb10e4bc2e5f3f0bb2aa895e81d5722b56e850b95bc445097abc85cd8c42aee225fd4f2eb73cd83badc88acd49222b93e8bd2e687514e85feef414c4a0a623bd5c35d760d5bbd056f4924a35d6f110bb9aebd858bd13eb72b6b34e99e56c9fb5d77510ad679754445055b9d4e81ef4eb72cb57ad810b8d5ba745baee5e0bb88a942ed0a9d6bda5522ec1f69a2dca9a09dc6a88912eb90c1d566e9b429414a4ef491661dd3e2249d4baf444972598bb4dc45824fc9715a0ad37d5d3759859a0cad4b84895ab35ba7415b779b92e5bb3d9b33))
(br 130
(k 8 12 0x2cc2dd67110db5a96e27f975dd667732c608db5a96313ecba5ca4add664f4b89579fcc55b3327e9c8b34fe5a27cd74b4599832935b9ace45dc9da5c0f4574fb5ede35c9f2ceb73fa889aab4292775bacc3e95ad199ac42cece2767e9988735c6bcfc6589b2a622d103f9f93fada679b199492932d2ceadc6c5bccf0652d83152598a4cfda3514cc96bb01dd2f3f1695dd2edb968b392e13364d242667b64cfceea902b65a9760b6d360a99eccc27ab8a4667490b8cfd5b2d11114948c952d9fd9c88883099b34ee91a4add66cf)
(br 136
(k 8 13 0x8cd7433d0b8cb344ea7a9ab542bb7752c07d12289c6af6ba56e932f9e93d1669cb3cadaee6b1b06aaccae55eb6b7832f5b6bb363305ed5e7a4b5d89a850a44b592aa492aee9bacd9e5752f334d585cfc599a216ed127207b48ddd9eb303cd754a35d5d5aaf45097d2dd3759b567a5a4b9344346ffa717ad701deb6b8a852227cb70b53e9dd3a5ddde6a14259add571525eb5e4b330892e53a1193a912d7859575d85ab3c5e96a9d6d9510b567a52b0ae452e53199a89f4cc21e66bb0b59c976cf09f2ed421d4bb5cc2e7f2d)
(k 8 13 0x12533c92ca4668244b59ed757a4f5a22b614b4f6eaa1b286d5ead45899ecd9ac6c4d49d92f6f67a161255ead44d4ee2f52ecd9ecfc14350d959e4d49a8cf9fab64a0976d8a12dd66cf42d9a0ee9d15759cfc59d0f16eb367cd5ab3906d5a92f16b0b9f82773fb3dbc9fcf45aca5662cca188589b679dece19e6d4bab4a18cfb3ad5b62d49fac46aa7451836a7489a68c69b4b5599552d5832927e25ccd518a5b5d6a52ca68d760d2462f333fabc2d7b2d)))))
(br 110
(br 136
(br 156
(br 103
(k 8 13 0x16a4f5734b052d6297bb92d09157c66ce0ae9ed3a4cadc20d3a2d5324ec6a96522af266489722d66b1ed62970aeac53a2675d15559e973548a6e2e16d332dc65cf6b516a9b87b26e66b9869dc2e3338b89927e9d45cb5cde320ae9e66648c5d3607146cea9d15d1653ab113641a848e93a3a95d5aa642644feee8b9d44fcea31ae8b256d6745e6a913bacc448a34ce7a1fca38c88ea64b15a95b137b88feade142ef558da668908b92e965de373d14b828a5de55b9ac6522bd)
(br 88
(k 8 12 0x5ae14b3b0b35185aa8b3a6e96abc5c5a94b9ab4415b8cc170a466ba1dc9b9a882e1451d744dcd566415551058c84cdec912d70b5d4d57a295054d42330548e34414bd48897a327925e91ae9354edec4660b5781d442f52252d5b5a95b17ad5566ae12256d6abd0bd488bd5ae0e7e5ac2d6d7593173f2aa4896b4b09161977a58345378305e466de770dbaccaec597ed7578b8b340c5ad5b59a072f236c5ab73f0245667533430ac5a44599fd1717b58aacbeb757aecf42460a594b568828385346ef5b9a95705def27f9ed2c9ed762f33)
(k 7 11 0x5550d2aa82af4434aa82b04868ae90ea5688c32957ab522e20acbc351230d365743f96aa56887b2b64fc3486a2459a6c2ccae2e52e2d45796a575667b4fb46662ccacc0cab977a5c5c518918189f8c5ec69691297338bdc4356b64f98755e0662c5b58bb5d5d338bd7452b467a9d)))
(br 150
(br 79
(k 8 11 0x2f4436e694ad4ea1b5130b0d24a67a4a47f4d912c523244853559209a41a4f69d99919296a6a1a9ab1431469869558ba265221aa113f43c644c58a650a59a61a9fa2616c122e2c7352aa5acf49d9353dccd3a2969aaa29e9fc3f97a518814d56b6f26a564ace5d638bccd8a1679d967a5835f19b3d2ec65565f3503bd8d6e0eeaaad465ee2b1da6ce6646092eae91eaf3f85a641125b4ce768593b14b9ac2c13717b4ccefe52c9fdbc52e6a9fc2eaa0abace4785d5442e6ad79791722e4589acdd962333545e967f4cc11923cbd4b9a82991e7f0bb19032829bc5c85cff2eb1)
(k 8 12 0x42cb9a7a2d4d3592c29eca4b8a062d61a5ea244ced61ac7f0da40d6acfa586d2e70d85ae445ed6a58b585a643043071b5921b69448cf45c67c0d325acb799f4b42c8598240ea32f5c82c73752d631714b0d25e5b5622e616bd9488b90b9fa24a5ca4948899fd7c45eae4fed22cd3a2f50314b2f5aa640db3f8594b33c9fc2c221ec86a7f0bb1862a16495465eb941d541328cc2d7a10baaaa29911b99a6eb39a86289767dde071d16a117378b8b5cde1a40c52942bd6284294a5aa6499cd50d8584bc0cbd07f4bacd62d7))
(br 153
(br 107
(k 6 9 0x8bad48697a2248b97d9aced3ec504b9253bacc2d5259da7e7e1824f47766acc5fe769f9a816d3f3b8bac413e4c912b5bc8b59485cdcc4cae608699bf973b7a7e6a2942d6d218a8960a7e1b0b)
(k 8 13 0x8b8b3ad9ec86b1e2dd3d9fc2c45ed64341dcafbdc5cf625d0d858b2a6ecf0107799fa26a2bd0c3b483bb0cbd5cc34579662cd9a30d8317b8a442ceee26f298694d8b812958cd4ef7755eb65dc586ef350ee1de9b17bd8b721b57858a8c342f4c1ab8c15bc2c828996688926e8ba6c348b5a77174dacd82c516e4dc77258b316699166d111734566c13da76e229a9a935bab0409d3ed6eef511621ed0b4ed74ae9053162e283632eeaedf66a26a52ebab10f69d3c8aeb05137914dae9511d416f0b3ed34a5c161a5de6a05a9a4c13d93741060d34f69d8bda6fe9f068a5d3712f9b1514b96f1b27b0b9f84c96285e9c17b59d7e825a69616761a8dde6a066cdd8a315836909733eea16e9f8ef73a8ae61b1d))
(br 159
(k 8 13 0xa8917aea4435d8c2df79aed545e6aa0b73bb5d6a1af6f45d9a2f42d57a9113b97ade9f0bd196b3c189fb7899adb5cc18ea8d587b7c76a2b105ce3b513585cb3466cf42442952263818b159859a366b5ed470630c9f172cd13e66cf45e93e14b5ecd6bd27d2e2f49f6bd46de2a32511f5517a11eb3ced3e8708fab963cba5c4b93ed7adb144945bc6d6a2d5634181deba2bb0356cf2b55441669b8b8594aeb36688dddc46d7ac3a8dc563488772cc8daf43b8778dad4cd8eb3c66816277b3a7ec6544acad211e329f0bd4b8971a2b741823d9d3f6317a2ce474fd565e305559884396e60cc45d56a66cf63b0b)
(k 8 13 0x489ae554d73dd6c24494ad6a21222cc60a5daeb115548b3ebabd3442d4d541861d448bd75222cd37197aec5c1ed6a994f9572e452e6a991225ce34b184fad5af5d15b4f892e36d2ab82653e5b0994f9fd9a1327f4e92507f1ac43b2e5f6313b8db5c97a6b1d48d45620adcd5329f16227daf6926a4c676c10b9b2848ac4b913e999eb342d9373f89f4e8b493baba7d824d53b0abcf52f2f27aaa8578ccdd2351629771779aa4425c2752f772ab179a859d0eb598d2c135c49ecd513daeaa35548ced9f03)))))
(br 140
(br 104
(k 8 13 0xcb5783bb2d66991663b9972906b2d55e59459d6e763f85ba644e6369707f4b9d57a19657a644d99613765d74ae13b21d9ede65d7710616b3b3bd9eb67520a4188b5e85997b37659fd3f150ad5b83bd9d3e1320fb573aa7c2d42ce147dab95735ade7f0b21642c5bb88b895c2d95b5aabc135bdae2792d8cb3fa662a5141978342eaf510a9a281ed5d45132cda8c0e3a03b9fd3e4de742b915c5a3a06d8aa6f124bc9da8b29ce9c44e8cb4f881d9d372515d9a89f26a9d23a9aaa68a197351972f2a2adcee2a9987887d643bb2d03253451164bb340975ed74ae12e4eda4879e5322cc8183f92cee9b2dc1ae065ad435ea5cdb15568b50b557d945c6cb1d28225e3b252e2117b4abeca26235a54cd1e498ad63b3d09d25f1632c9884faf4fa79196cd4c856ec62dd1421eb6b557c5672b1)
(br 129
(br 103
(k 8 12 0x52cd6af06b56a3c2734f4fd662833f25a2ea4ca3c488f6af9cd2c4e5725689c9ed5e1333959ceece77048a651d5a891574a0a3ad7d3d7207b5a9315057339b381dc50d226b9cd9d5e870a59ec2cf39a189cd9c4e6ce339de966b57812d5a61e733b59c5c16325cb8cbc96a24ec41a624b27e2c71a52cb5d0efe6b5689e85492377a8d2e3a01aceeb1bb9fc8bd149d8962c4f65fc5ded74309adff0ebbd2ca5ab73f35a467297)
(br 138
(k 7 10 0x4ed372ba7c4f9aa13e755ec3c3ab1662ad413626f07353a89b6a83fa5d7ab926215b7b0ff631720ef5b5aa8b39a0853cef77183bdcde6a27c572cf6f56e76991ae50e7233635e63434feb24dc5146dcb9ac62e6e59c9cd3cb8cdf2e7f0309b55a9cd6e8253c970fe3bddca1b5cc1983bdcde6a2cf5954487d3c4dea2ac95c159544b69f6bdbc1454d95f39b3d6e76b1)
(br 98
(k 8 13 0xd52f42045d4f881131bfd157aa928a6a93b2d55d4b64ab11052f55230c6b8ae2d4fe9f4c85668abd17a358c327cae99488d502a62e894f9224d8574bc9466aba2a41aa468a96a65633d040c757205740aa454c142b9450bb571965754a653e028a7d328501ad32b92ba444c53e1ad2e27c7a2bc8ea5c65a7caea95e87f02443c8e9fd325651d608f455e4a2769f6089f23ab34c95d635121e4ed3e2769f98861cc53b3383dd8c41a7d2f5b)
(k 8 13 0x21ed511721c65b5e62488b5d687fa08a0acdaa26e8f09aae516d761a64a5ad626e8b6189112266a7cb78fe9528a6a9dc8d89cc5e964e66e25c9b27ecbab9aef25ac5fe77572d717a193f12f872869dc5c5968a59673579898708b53d2e4ecef57197a18b5c7539abc5c4eeaf3759856a720ae7b4c84eed65748acc0bb6f2d8f610ca1a965726e7f65a7c52cd63fa5dae122a1aaf3921e414ae55c16d3ed7b7ab73b28a3052a50e4b591579b8cbb5c6683a8b2914edc64a10520ac6ef756912e6734109cb2c7dbc897599575dd9b06bbb87f6bdae865bcbb9fe96272abc1455c65a46e325197459fc76a2b1))))
(br 139
(k 8 14 0x2764eee28e9dcab8a6c7448dc4bda584ea7c3175d55f06b165cf44f8d5989315c96252c588b34dcec4c6762a697654759e15255daa13b574ccc452ed64ed57bf8b8acc5feaf315693b52daeb19e860d345a97959cfe0c12c71a59f3e7f2f36f2e2cfb5867d9467eca7f1aeb5b0d2c5c51da588eac53da2d5e532d16e6a9712af314c96b27f5d30626365c59b705f35de4594eeb305e9fd1617edf31b5d5c4156548957116bd3f8489ecc4ae37935edf4b5885acbdc0a5b4b0b52f4c58318f677b3abe9612e1f5374b2634d9ddbc2cf4b3b8915e81367d1ae96772540af6148af5625ed4315b3b0ee5786b4b9374b54d959f39)
(br 154
(br 94
(k 8 11 0x188f2ad0fe5a81fd5a87c54f29910f6789962887b3c87b168aa910f2b70221ea30f2ad8a91522a1fd6b810ad43e2a794c887b3c6b92ec554a04a28ea2cb7143d452b6b2ce59e4fd0f08eb3d334562a442b8879393ba64fe0ead592d7f85b049c835b2d1622d3f2cd2e116535fc85af65f23696a2a9c9deee1f46b02da169f3693b46c27e777f4e5321642da7c91579dece2532d3561fd969dc566e35212d3f2cc7a9717b0912ddbe762de9b9fd9685a7daeb1)
(br 150
(k 7 11 0x22a858cf59a642659ea91598a861b8885a2a9f1665a9051dc09155c815d3ec513e2966b5bc2c87b3d52810a5a7cee5a58a13bc7ad45beb25bc7fa7c3e2a32e16c110f8a8778585b89ce3ece77678b3acacf1af2942d5233c1a44e53277b39af151326ba1f2959835dab65a771518328e872905ad2efe97c2d3eb1)
(k 8 16 0x272a913f4f8cf9c89f16267ce4cf670cf87cdc3153ed704cc550b4e854a7d8a2173f43d454e4bf939599690d7b7dfd3f15589a42b69f60a1642c4c982d50ae304432df5b3d8b72a6169f4e91535c13f154e6cf5b13d29f15c781b53eb3e3ede00b76f4ca7e2a9cd9eb64304f9676f6ba6e5722b0b58826cb387cdc5c55a2b67367679dc0ef7f4e4a5c759e28a5959f395889bb3c4dd9e995989d0ee13b10cef67adac53e252b11624fb1456a3a2ff870b148d9e72cf54abc454fe0ae9d102c522a7f9b82762ac16b822cd698967770fe13f15c1cdc45491265660ff154fb5d62cb)))
(br 159
(br 84
(k 7 11 0x2dc32d3e99262d507d929254890520aa39c945495ae16abd5ccb899632f07578e84b19631757aca3b83197239eac48e9ae23ab90ae8ea8d7a2d3831af6f4f8cb0cb31a476f04fb5d97839e89da7a9f58eb6c515e49458d457a5049da46722ee771364ee835b4f55a0bda8d2e3acf16e205aa5357a55c2cf4dabcbc266b211361a6cb6c618a91d345ed7455ca35693f2db894d0a29ad2dbc8b19ed5e3b0b)
(k 8 14 0x1374c9373ac54c51324ee2ab723a16f3b4cb3c8e945bdab69691516c35e0a4e4d78a89cd9d9e779d8911bc9ea2a7765ac4b48778a91d85896a2ccb1462d57b3a8cb4ec54608adb892d25b4d5057104b6eac2966af1d3a811eae75504aba5b4d16f714ec2c56ed232e7a23b694f56a5bd0b51b15321519d88a9b5962a33b2be0c9d93b3b93b5186592f2dceea232e7b6f0335796922a779dd6c4ca5e171cbcb4cb08ed14b2474fa77abc2d629f08e4e4ee9e88adc4a2c74b8a261628a48cf49885748a8d8a14d5ace485c759e10b2d122cf0c3b8a3a96b14988adbd93951c55720eb9508ed34970b6098319655e177d045a7a67a46728adc45a88725d72244b5217579e9472f12db897d454b3b3e7254425ea36f6bcecb195b22b714f9155696f13ecb52daf591399ea1625cd75cc61ef665a1757a8c7562bd))
(k 8 14 0x122cf25ac51434c55a1fd2e1372b8fe8b51c5415987e062a43c948d740e041453e27d46252a6b161e146144fe9f25f0f8ad450a42c545028933d6a33d390715c53e5692f87c54f221ec548a6487ac243ee24095722616273052e217b2bce50fc589157d950b67827e635746c8d84795d970f62aa43b8ad1433f9329f8a8a5cb616c115a4bdae25f051434defe690d29b9874bab41ad0b3689b9fd0b4fb5e2a565992a45adb65a4a4ac945949a435d664dd178787862d235108765972132cb122b39ecbc6b86b579514cc8e72b1))))))
(br 138
(br 104
(br 91
(k 7 11 0x2e50513f29169afaa29c88dce66a2b5392724ce6cb5a3743a083acd49cac4988d2a1ca6caa10ee2b6b60774fccc16a754fd6cf61073f59ca18af9de829ce3e36af12f9492f9c8af9fe3a2241f69e273835ae867f4593927256a3a7f1d4d626294a7ca8c8e16bd1422bc509dd3e1dc284eead0733482d6d2692bca61ccee9f588adc3c56d0443d66a1ca4a7a6622c97adce4eb3b)
(br 79
(k 7 11 0x266af22c26a7f02d4ea58a84f615b58a8537333bddc5095e4a5750ff43658b12d2252355a4fecb0af3a97a834381fd32baa73351064cca4658c196eb685cfc1125896ede2736f219692d6173b3bd9c9d9292b596151b8929aeb2cb08bf87db8ceccba8e0cae1413bdac57565b5a6e665cc286d23bd94b2dac8e85edd51db2941b9b2cff37)
(k 8 12 0xd29bacc4cabc51672273333a94356c2732f15f81c772e29eadbbc6cfe972621e6a20bdb0a5c995c897266521dc1f4ff370771fe6eb315b3695b3c9725a4a19e5322e412cfa99a894532d3b94a6e1e286971664d83b9cd2e9912eb916612d67167cd9dd362e4af96b4ed32734bcc49b937598cb19659e76774d93b0bd59830dc5434f4bca55a53c4cd4298a6c1ed5e07d599369913b3dabcef670fe5791d4d8514d6afb3a1c2b83fa2d6632d5e1fd334dcdc5a57140e8a594bd143bba6f033f8a11dc141cea85313b9677199a5e72b1)))
(br 96
(br 156
(k 7 12 0x11a9f05746af4adad49693b2856e1976158899099b38592b5616bac4a7a5a1d54f50add664b4a795a1ecee133bfe45623acec0ee7fb38b7d15aecb4f95b13328b8f46afe2b7234fd333bd843b92e3a88d3fd3c99a1e069185ae8d29e773fab57b350879a8c31129f9494f3565a6588d1dc895ec349b943cb98335941ad94f56d6a27d3b276cb95c9ba866b56e1f03)
(k 8 12 0xbd26a17aad2c9031644d95bab25816fbddce6b3bbf84f9aa56d633b1633f3bd6426c4e8fe77b89032e735bf93526c12e7e778e8651629b27677151b987fb0cd61e991326aae42b93bad93b998448774ce5442e8a99a353e0994fdcc5a95999cb432a7f4f89f4cb2e6a8695b2be4cad6074129e12ead2761fd969f3b95946898ac2b1050d85ae515432676156af4b189992c7707b3b9d44694f3b9fec29f9a85b97b0f065e7d0f2b8bd2d685cb6666548d62a7e1b29))
(br 92
(k 8 14 0x2b54f0ad1c69f61035e766dc09613cac428ce20af519075543d0b51096c3c58b5ec2162ad1434cdaf615ecd45550f5b8a15e8b297a3ad550f428c0d3d512aa6bd064b0d1ae8e84f6770f4766a474a31435ce3a50d5b7b43c6ba1e1fc3c95918ded6556d742c4976b93d8e83156cfd7a1aca1a76cf0874d91d276adb28b09331d0b3a1d3b4dc3c8eb106bdeec29e89756af60627e772e64dc3e1b3114135e7633c968b19de14b21aa6118553e76b10d7b08d753cee4da866a0d614ef69da8cb08fa585420eea10fab13c8ad2b69dd3c5f6f76130cd57a025e9e7767d0487a5eb1159477065ad1b6789d83b92e43d3d9f4112e2a93ab1c296453d0e15ba79deee6bcd4564612377b3f87f22e1ebd818cf0c3c190367cd44d9371874f3b95e1867596ca4a083ae0c3bb3d42d513356c89358a145af61b39)
(k 8 13 0x21e3cdc413b3bc942aab4f3591714f8b8a7ca8c77325447925a9dacc9da7eb212a0ee9f13e875ead4a39ccfc82a7643cad3c93b0ad9d9e53e21d435cc5ed9454569bfceeb217a659b42d33b3b89d9b5177f1965457b1d1965fe770f286b995e5e9376585ef7f7f9da7d333513bad89f5a8a1c14adcecda1679dd6c9ad44879af433c9712c2ad2b626f35a8c3c3cafe5685686721d372f8794321f518ee641b6e22b7355c55a26f3587a3b694c977286b0c7450ecf0f0bda1a76d7ac95932e9e95b2cdc4d58fe416b650d3b67a545155a5ae7abd9cc0c1a4ee448d70990ce644c92ec2a5a496b38136856e6456ac3812a8694c498dbc61e4b593c8a112e28a9745ab415f679c9dc518b2998b0dc459d33395689bd861e1338dab456ccb4692f616baccb197759c99d3e7254410f679c9af4326611d334fb0a7e6b29))))
(br 134
(br 104
(k 6 9 0x4d95ea50c115760dc53e4ccabcde1e0871ed6aaf0a52dd6a13e7b92d5e722d265ce50f15e65a7d3b291292f4ee1060eb7f1dcf69f5b89f4767f0b)
(br 96
(k 7 13 0x50ce435d6e224414ee7b4fd044d933a090511d4daa41529b10a50a2667414fb1427e6617a7923aa9b085488d44a7e830b21e4d4819690f0a987d5c4d4d32d5b83fad2c518a8d26e0ae899c8629126926cb491aa10349ed127799d5c1dcfe0ee57136c587b2c658c566840b145d4d49a9dc9ada4d32d4f92d02db68a120a9f34a257b29)
(k 8 12 0x18a85a7c2f58a0afb49a59f1d16e27d7ad70a51969f9789be2541113616bcb46b94f069cb9dd6e1334fa6d8a103815841ae6e99d451256c34ab74d67c3c235055b84dd054a20a968468e27b57942b714abd4487b25a57a6c5797b5b67ce423a61d2c619ed8a6797b4b6160bd476670b1334fe1667e5cee1aa1530f52b1487b3d3629a45e828d30ca5044ccd5e81850b546bb58892062dd3eb62a42d93799abd2d4db3e726154f14fab96529f573ad542bd57b4aa31d17ad719e2deae5ec3c6184dc94b56788924a5a88bccf1ecf57925296ae0e289112a95ece4297120eac32f4d894ba7936a53894f1515e8eb550b8cdd4fb5c3d0a0d36b0ea52a74187515054a899ccb652b9)))
(br 142
(br 88
(br 104
(k 7 11 0x4fd7140c416ae4174a3d10392e34bc8a99fad494840d0e195335113d38a4a8bca5534513208738a942874535a567a514658ef719483babe66154acae3514cc297335ecd4097b8ccf1b653c91b22f315ace41c44d4ee99a88cb9c8970579d5322668dad6af4bde4d612eaf116cba196b2a3030a99caa294b2d66cd)
(k 8 13 0x65cfc4972f0327f0b045f3ab6ac36996ccc2a3034592d123035984f6ae96c5ca8c0cb24b66a165494ca971163571a1ea457a171c68b0e360b030b3a794fb0cd452d175eccd8339151658a5d46365a53915a4d89b0de6c67a6633d33cd92c46c8b5eb0d0b9f9690b4d5e7b3919f2d16e09fb5adcf60f2af17d37338b821e96cf0da5f5615a8b5d0d4b32f579ccf49a887b5d576947a4e4124bd166722f5729125e0d76b50d3fcbaa71a96d46073129626c775797a1e457996590653592ea9045d0e96bd9c9372ab4b4e456d5c52eca26cb7aad865b29))
(k 7 12 0x772dc16ed199cd42f27d6885e98331344d73f0295521735ecfc5ec0ea217a531529b96cc57226c4dcc4a7899cc5294da7d82c513d586964b48182a50f0320692da56a0b9d95525ecfc9f977a5c0ea245e5b311aa9a96652ca5d962e11734aa65a1226b2869fc6d7a2865ee9f1b1179eaa34b81ce572cf))
(br 104
(k 6 9 0x55c4ba1a7cbcacf0f03e9de665149d8a5ae96b4ecb3b2e8b291573b835a6e061574595d975187899d444cd5a1673ba7cb387ca59ab1)
(br 96
(k 7 11 0x2773f09f669230327635e7e62c35c9dc3e6a9981cc42cc2b9dc2da1f359d9816581dc892b932915e931041264d61dcae9181ce4ad840eb69b98b14ada2e2ab179d89f162ad0acaab7b9dc5e62131077aaac62f3b09d9dd3e4d5174baf6733303ba5d622cca2a66770ca3493b2ba66894f83ba7c2db145993635cd259cd73bac4628570ee43d9c4fb5d62cb08d598c2b5cee56af66b29)
(k 8 13 0x16d18987a738508f4498b710c52261e8115e6590f6284791abd67cd44ce4a18b03267714fa1e04f587c4cd47a991329d1578180e367b2e252531292cd61ea9a888b9512ca6a1b5352a21b4268fb51c4af5229917f4f8abc0e1ea9a29654ec2c37d09b54d96a29ec0ca19575566650d5732c2dc5be26af6b9ec5e7213e5161ea9139077b890f670b34eb5d9615a3c99b3911b495394e9612b59ab309b9caa676352690eea95ecd652b1))))))))
(br 130
(br 104
(br 138
(br 91
(k 8 14 0x8e990fe2c532ad06b4593d3fa54a08b390d3e0fe9f9a8ad11695265633b15a2667b0f75b2ed3e32441c652a15d59d6c989ae512ce22daf430aea7b894496d4c8ad988bb8c9f67608124992ad0ad6b8adcd9444a6ce989236b99c574295af6d3695b431323f962099b49b4989fc56cbb91c3ebe26448ebb952db693133da29f6928523659c4a5975a58d3689599dacd606d9ea5576af12a594ae2a2614f65e063a2c6c87a2d3e225291324f84fc6fae772920d519979499d9431173b98e5443e769892f8c89f476933d3f823a4b35a649f5daf44ec0a5a1dad160ee9925e37972b8a1ca4324d79d8f63123e87356ced6331ad88dd0c45a372f21e6bcecff03)
(br 107
(k 8 12 0x58a15030fe1fd0a1b5173bb482926f42a267ab313b33562149b7ceca4d6e8a12fa295abd0214429de92819268a207454fc9f99b4936ac4d60d6b3276bda9420777a1859dbe76b13fa5c1839a853b7a7f1b07f5995a1ec5b58d6e924bc7f0fe0379b2538348cb75b15b4666a2cf439494597c6d7a12c524a2a196c5a76e5727f5b18a5e69214c4395c58da4b6a28c55adbc29b1a4f76e0476f306bd929526de53b39fe769f)
(br 75
(k 8 12 0x1ad451fc2c49217c579acdac926aa4859ac50a29f5b29e6b8181a566851d68a0ea5f103589acda4ec59d3cfead0ad13115a8ed0ceeb1a483fb14358fead06b1fd5a1acdab18182b5626b0a4d0cee15a6ba79fc98a93335eddc5986d5886d263331693593fa2d955e54456e625128a29e774f4ff9d17b358ad2268a3fd957a06b91ac44fdb6106b69f26619b334f866ac4db22d5b6310a22cda99b240ef43a287753cff1da483a8d6ad23a14f45e1424d0c53d5b6914353e5f7b359b4286c9ad859ac4ae17f58ed74335d14314b329250e52b18e83125f4f569fe0797)
(k 8 14 0x1634965d3c43e934314932e9e2c627f1aada1ca42c61e43c649b6da1034dd6c7f2cb8d56cc44f864e0e061845dda55f2f14f50d62192b52624743a916ada1ac536196bd2f27d2673123665acaa4d0d3e058ab44d6870f5995e990252989b496ad58a6c5167616335d2ae226ba55c6b64c466ca45a42d4a657c666a286ad949d48d8a494e764a49de3f06526b6b121850c93352765329f713fa7ece771621633d13f35a65760ae4cb24a29454aaed5e2d4819921fe3ab10288fb3b4584292d3d9faed360a564abcad9929b0779d80fa77b7cec4eceebd0835e86eb60cb3e8cb5ee545ada4fe9f0fa5ea6a5fc512fe7d9d95d132bd0cda6e7627d964b0854c83eb2d3f6997aeece87))))
(br 98
(br 102
(k 6 9 0x1fcaf09fac5ae2c55e971ae45c8db5c2cc962cd1a35ed3493480d27b6bd6d1b0bf9352f338887b46c8bccd5e9f)
(k 8 13 0x6913eb309f13e5b9d82f8fe9781a94649060c62dc6c4b9254494d3e27c624925dcb1cd5329759af40f55d5da3645e6625c3edd48e8a59c5259e8f5922365995c9aa9733529ab06b4bdfcaecf57aaf0d227d5e267170872ba7d9d9a4286612af3d9f94927f5727acbc5e66af06b19d3627ac692435a452f03a88af1b69f1112be361294c6b69b8199c59d76176692bea24d8698786d99a1c56c568c60655d7f0f64da379757a5ed2a910e8896640d362bc2671143a6d9223a9b5884fe334d19294df4b39338b9ae6914d6b917998b314d434d27b9f9331673d81f4f75b6bcfed31123699abd3eb50875d94a6344d234574bb7d4f88729426d0e151bfcce2e2531b6ba7cd224a09ae36d29f86cfc2cc439598ba6d3f33888294ce9b05752a5e06c1))
(br 93
(br 153
(k 7 10 0x4f86b16a2a5624703eaa5625f08e9f36d0f570af54820d0a4707b4283daa52207b42cf52a5f9f87b65d3eb72921377d8887b5793e2f5492fa5bc445ea922fb6f58e2217cb93d2629e84dcc622b52aea484472f69b69575c67a8523842d149dd0459d444eea33d14d57cb63167bab8879dcc6ff17)
(k 8 14 0x26566d713d5fd7a35d45496935b1514a6922368b571164f82c5528b2f8add5c0c14fa6d0a5ed9d0e1ac41af56e1628510e60d16bd6bcbc1f5312faae5b8b30c15ea2daf3b25e94ab625e4ecc194ab7675b83057b6713b4cacdaf1b1524f8be26cdb10d9293b17b9b98858aa6ae5f0951ac5950a9b18261ca84da16d25052546d9d0e0612357b6710a1536948842e552a5f5b9312445bb044aad5ae6355716e26d0b6917a2a62231b31b4ad42dd5e0dead46c26a3abd489115a9314bd0b459e89e90d1f6d2524bd0fa86da53da2a144d8cbc5d674f93b2f582149cbc5c17d0a875496c4350a5845756c3ed345059b4fc36d218d3daee97a1444966bd9e87b2cd1a9131a4c75215291a638dab96917c5b90ed79d843a549f5ead6a33f))
(br 88
(br 102
(k 7 9 0x1612469927f251321fd6656ca2cfd2ed7149ad87b0995844b452d67e9f2de32d11bbab6112b715a6bace060a9ad9dc1dece9f0a95b8428fe9f11aa93bace1f291660b3529ec4c9dd6e54529292ad4b87d097259432d858e227d3d9dc8b8ee2dc2d9dd0a5c4fe4bacd3f33)
(k 8 13 0x12f1699790f91d251933243ed3310fe25ec4d261e27cc9b691a04b1ad2ed72fe5242bb52993ba7d7a21f89324af22e9fa644bdaf499ed4415b67a1825c4bacebead819312ce1f290c9358b34c43d8d7975b859949a1da5318bccc525313e92946808e46d2fdea627d87a167a4748d11a8e91d2da8ee5d6e5b51d8bccc4696b46d6e4ff0e40d3fab8c94762f3da287d4745bc0fa775bcce9221459a36530fae844a94528be851323250a264167490575bdc61e859e810a2d9ec3eba7d0ae5b87759a349f87d5287b235322364b1da8aa43b835d127b528ada667b4a8955793f2667d1671f49ecc4ef0f1439fa631d4d89194a32e43c5cf421abcae9519fc74b4888a6d4a23b31085a8945576227d3dccd3eb5))
(k 8 13 0xbd524bb94930745336ce9f28a5157ac91665153e8884fdbc4fd9e76a4b5c5b8b75293d5e9af05bdad166dd0c56d6f4b0af5e94a1ed6e91b182d54ab30912347b52addae2bc5ed14a2ad5930316e2af695283b8b7ab5e860c344891b52d82bd2d255f2e50cabc34a8c94eecd4f891166b713e5e4b35b9ecabb6ec613e7717b4511186ad5933305ad6c5aa1d3619ac110e46c65d5ceebd4f8a4d3c8dddc52b5d6633433a94598acaf52219d9a9f0174c1bbb34ee42aa56f0f)))))
(br 98
(br 136
(br 150
(k 7 11 0xabd9ea29f1624cb5c4fab25888f2d420e2e9d6484fb04b4a645bd334faa4cb730bba09675ce961af3b2cf4b8184bcce7e17154d949d8c6dce97511762a6da2769fb9cce2e890a90abcee2f7f9984c667175d80d333544b211734cce62a964a6c45ef2948bd2d5320bd65d2e8bccd572d4a59174feae6d648a327f3309f226661b7715eddc63451d2c9fccee31755d533d)
(br 153
(k 8 12 0x9d54aa24d8bd2fa14d71ada444fb04cdc298d34a2b2890ff1a9113e64a767a13f588f62cdb630cbd36ee2911b69f05ea44a9a8b272e9700a77f23cf69f8681bd1e8927c549929b6d81846096d13690a9b4b2456f2eb98db4ddc423db7639f93f36c9f4bd5c3247f9889f13e26d773160973668a91633f8cbddd85b8d24153714885b553716482c4f6530c123860e16fe9b4fdcc57d223f97f04544a1b8d03d44aa45feee9db8cf6a317)
(k 8 12 0x16b4bd4448a2e6bcec2c4c6afa9f0c94ba6e7609bc1b2e9797d5c4f452523518b9572eeaba5e52324c155c245829798d2c0b7a7daf3b819690916bd46922ec9708cb06ab770c1aad9c065b7a7e76adb5e6b1b125b2843e3492c36b6594b19af5b2ca1875de3563ad95b6bda56a24aac9594489f04dd5d0ebb4e89888992da61b5b6081634929dccadc659a0996ba7aaaa2f35276ad99759cbd17a56e7aa943864835a46aa5f0bd2449eaa593974b83ddbd5b2f5af2f0512e7170cd8c912a9c68a925c60ee7174dc96a33f)))
(br 140
(k 8 12 0x2449db6c549554b8b4a1ece6bd245d92ebb95b21ece32cbd6bcd4204cb09dd9d3e99057d9d3eb19a94306921ecf3b6d84ba646bac57b1512fada2a17d8ea64b8c96a217553523510aea318dadda4a696e7627c27e4ab106117769122cfa895d1974baaf699eaa55e09e9469192aa455e7a51a4b510cfbd947155ecfc478a92b5361236f296cf57854a3c4ecb665a7eae2bb654f455d321b7434fe4a50c48e342984f94e877b55e63518b861a3c9f9579d8b12b8912245895cb48b6304da20d6a43b793122ab13fa7dae17159563251661ad62990259fea29d1773f99258c54359314f4921f58d0f5220578e922310923688ed2a90cf27f1a2c6ae474ad48b052f03)
(br 100
(br 152
(k 8 12 0x40dae4ce2ead04b8693354a6c2be7e8190d15b490d333087348929339da5d5f3f136ab827eb6ad4bc0d53691024a9b64753d9f94d2ae4dc760631a895e9174fd6a5dcdb2922562f3324b3f09667c0d3a55cabe142f67f3d11da48534d317998692be7e55e069b54d449d8ad1769dcfd7a59c43cecbd6d84ed3ed725e071513635d031a89b678acdc67a55cabddc9e9bc9e8ad33cabcf6efb71890328c2562f3d4c84ce9a2749ba8c5c8ba1ad7081569b68b94bc088306999a6d3d54dc425e86a5c0c9627b0d081869b69d13d868696da066d27e26cd281aa6d32d)
(k 7 14 0xb8cb48eaf45a6665c65b0d1690d74fdbc162adb4d6e7619c2b6d2d71ae1228926f2e97a1c0c409751b5225890f15a32d7752ca938dc46a89f5689b54ac65a2b56b21e4ec56c3f028110f81ac62a1155e82a47a8ad3e3a47416a965a34b3d027d5f3d1ea448ec5454cb712ba9c44e9520ca9d246a98e84e91d4f552510895e86526d52615289b48a6454852a3a59309622744893f4ec752d4dc96a349))
(br 96
(k 8 14 0x8d46c9f8a6dfe2f3310e6b899d5db68b9a426d35bc88ba6c2a4994d9125b13ea78aba7d0d448bb09fb3a1ca5aaf174d9a6a2634895b44381ed1da8a769b8bdce672d0b3de50d45e5a5641fd3f798ab2c9981377f8bcce9a59c8acd46b88735ed33f18d09f26e9b7f99c5cd226c4d80618bccd0e9b5484f8db1713f0d4496c4eece267699f95186827cbb2769ba689f33eb3330616ff3b4f8bb4dd462e699690f455964540f785328b30d7b7a7d124dd441edae1535715a914bd6e07311ae59cd7348abc3db628659d36a7de426eae50c33cd287b3b6c879ae4d49b2d856b6ccf1696d88da5a7cd30d9681fd3e43d9c56b5c879575a50f4fc359604b36d36670890e6ad4fb5c96997ab8189accf48a5e0729)
(k 8 13 0x1af3f40c1b67a40e3aa924a1665e8f53243c1ea4b1d5488ec5d3f5ad4413f35254bd26a4a8975ee653227c0d756ceeb703b482b5ae8ed0e93152beab94b2b4d7c4ad22a53b52e06157cc9b4991574faa62e43c26e1ea90b3dae8715a4cb46791b58c96dc50fc2971a784f9470f25aad23a969414c61f3dab85ec746d89b3488f5ec3c26d3e26db75712d4489899e694dd9d0e65c29f5199a5abd0cf55ea22af3d171a1e5ed3034b92d10ea929e9ea6422553250678f52544981969671469f8a96727d52122bd59d2435e2a35e5a43d3d03fa7daead8d91b1970f92cd443d36ab8cb8a9ab91d2e0ff2d2d315169a18a5ab71b0b743b78ad4f6ae9f6bc0d6329)))))
(br 100
(br 107
(k 8 13 0x17b3f45c4f82168aabaf67e4b5398b94427d7a911164b53e8b85ed6e7f3102d5062dcef191821de62ad8192d27296cbcd2ab61dd3d2b6df4b869454b4444b0d24b7d2e5a56c5ed2e730d12e045ddd3ab72b8b73d84b8a50daad45d2d86143369225755c277115e8259b55b6f4fc0d132912a22d5a4b53b0b6a296f51d251227a95131caa7a13e714c4a2a1f51a4a257a0ca0b5989dd2a0869f30435ab73156a749f919608a2c66a209615ed743149adcee628981c54c191b4ec446373d11b6c6922bd46de16c496927bad81ad6e2d657519dc9da7c0d632cae775193b32d3f518b84767246e774913ba4856d26b7310cd0ee9d2556e12a6b4b96f2ae2446696c2d90edeadd248bacac195d3f5109d5b8771ad2e52d5b55c464ee335120cb21a055b6f4fca606b1)
(k 8 13 0x15b2f4af2e29885a4c3610db4fb059a7709f2dc31578af11349025c952e25cb71b7715782bc92a5cd26b092a5cd257b6c2ae6960a6cef31998af05f22502609de529d098d94d220697ad89d04c46399ddcee8f25a36a8a5dd064e69e5de66976d84ccd29713913134cb4925de1e774db3c96a2a194a2a253d4553a111a2923aba1d764f49e9dc458ce4e450ea3574c4eeb1087a2eaebb548297575dedf3110fbb90e4c456b06af291393284588b98d5e7abb8688cb042b85792a94b7cc432f578e826d827756850d82774e835d9c3bd5d13291433b8579ad0f158185ae3b390a513b23a496f98cb427d122d45e706bdacebfd5e72bb17644531131abaed3e48ca49f49d96b5deaf3158848ede2c4bf4b14a2ef6f9897f5d852e0c98dad63579ccf62ecb))
(br 106
(k 7 12 0x2225248ccfd624444fd36b167835ce41fe724fe62b127e0cb398cb0409b56ce63215a56e7e9b58b3ece4cccf11927e2ac125a4e49f8884fe2a7713a9ea2a42c644e93f11a49110fea2c6606b15b813f4dab49faeecab11394e93f445524ecc5cfd633d0f6b5a7643539137316082a51349292afcc49c9533d88cce2eb3)
(br 107
(k 8 12 0x55c659c81eeb73f88c9451a065e89fc74572e22b96417a467d0fea092322e9fcecae894f8cb277170fa1f5222449d0f67dbdd251b0919dc0ca49458d81ecaf6f9dcfd67192920feb34e844af52e46c44b2c2b82aa247da4ce44bcda526761fd96ad4f8589030575693b354f89d5ec6583152068884fab4868bd8c8869051956a7427cad818b7296bd86a25824e5030ee2456f50d6640ccb1909907fa1a7e0613e81a6455edb61a4a24525023f95f2ca43c3b9b733495984e922b319614b21dbc8a9fc969f81ab56329)
(br 89
(k 8 12 0x8cb3c206204eeb709295b035ba265215b770892b4eeb744444977478273519fc443dc0d231967aa486a2208e9dcdb86af67250d4f1430ef4f86a32652b44edb62f6ee4b896c34a1c0d6e899486d92e9f16e13f433bc662ac10771353e8785dcee9f2aa32a4425ccaaaec50a5ecaea450fb08bda673913f11276a48972e299a1f49a78143b8a450f81add132992939143bb836d0d6e6666a62462492a2d945bc8ad0cdb99a4ca55a15b48949a8ce4cc86d286918dca44f89fa471607b67a449f368ad0473da449fa4d9c88a760a32c95b9911e9297048a72a92169218da8ce62213b48d9c246b73f81adc2873932d3ba8c5e32b1)
(k 7 10 0xcf2442b692da51267d04b4a724e59e59ca5a5c52cef0303ba253f5794b0427d119295708b48e73178c89ca7c18258d0e6b198a8103c5d0d631511e50cad4353ec10892b5624541fd3ec13bd9c0fe9f608466f2c104faf58254a24a4a06b12bd5e52cb)))))))
(br 134
(br 104
(br 93
(br 94
(k 7 10 0x10b2cc3c8949833946ab415c36d0615d17599b85f5b825cdc236731705f27a2eb73fa84918579b8598be573066d9bd06040e0e6e570514a72246b5d1645d5e51442e973925223b4b9ce15170832f9135943a74389153e86095410a513e913312981987f39cdd669f)
(k 8 12 0x1835743a7456d1799c4421c0d67bb49d48ba6e21c99c5cd6814eabc2e64097e6e234af4dd338ba842355221c3d855419d43588741a3622578456d28104a4f65f20d0217c7b082833aad4244f61ccd641a3542b72522af2940848952752055e12942a0542224a908744a66c1486222143aabc45d0a4dca2c5d5eb30512b83e8dd173d94543b2d3a204b98b340a84133be9e5363d899c5d67115a81554329224948f2285129b12915e6e10aa1097118bacc10f5126f2960b2d1a9f027a799888744ad5363141ed068d5481f931b4828a1d17a2cfc45ce53a2a410f3145536b502fa97394550e9d6589f092d664291136a913e9f83d9d66e4fc9fd5c97d9d0e5162e9d578671ec6d07b548a6d2d574de428ab143d83a8f7372fa7542c9))
(br 98
(br 79
(k 8 15 0x2ce8709fd9d0e7b26610eb3d6d333dd2cb390f0175fe6687abb6c338bfa7e5fe4287abc2c438448cd4bcce960bc19b372390e2bc4e96a579145adf6973317f0af21d9d0f5b3d9210a94fca5c850f57858972d4a56da0c45cf625297267116dacc4ce82b281076b9993f3dd6c1522a50b4d99c2e2248ca8a434b42d7ad710620cb5ae67b99828dacfe10a4493c57a22431fc3f96b99cdcce2976f151cb888dae6f338b8b39031107b14c67b382dd5e663fa850e9b)
(k 8 11 0x21e4a51d5a95a9b15a87aae88acc5086b906065482fc0db61ed11599291531d0876da070f4d8285225993356d067b42d5ea526e23a9d0f291578909fd330b3918894a4852b6d623a9d51456c86966b112aca52db4baf409a6b5495b12135ab456cd6a9818db4cc3d95a6b5089d4541593cab4d7215e852952670a935a5c0b6871ed5245c6713f2184799a1d6b110ce4b9155288709d35897999ed52a14d88712e7b021ecf5b3da16830a12a4b28593f2077f10f67ad95725290d9e966b04b9acde59c973da6d5ec9))
(br 133
(k 8 12 0x6d85e9b66b023cfd4a6da1c27e9ca75922257a77ababc9aa5e52e42242779f85e997972677f03fa856a1f57a22410d4b3dad5064fd968727e10eb99415f6bab50a58dd5e5aa74f619aaf2f51277ab848d6a1534142d5c14d3aad667110bcd355199a465bd7f20cb2c8539a5af5ae9f052e73110d720e96bd5297122329139a5af53e0be3bce5422f44553f7116ac90854553e13f3352b5c55d4220d5e2eeb5888a52af61a0888a0caf15e41ad697394484688ea728d9488543aa45e9924555aa13594f169a0cbc61e9e15f7f17294c76960a1a796488a3a4757f57d2e83212ae284afb4969284bda79112bc6b22441a9697390d63d87bc78a90d60d2a93d8b9aa76f4d454ee0cdc29528319729b57ae94db99ed3f33121649574463a2c37b32b5b25f69056ad6434b9ccfceab7)
(br 138
(br 78
(k 7 11 0x9cb2464da42f4bf7717ad702065a9ed92874d8cb4f864c0cafa72bd4b94429b39529f4326ca294c9a08bd26c65a7c81894d7d7a97bb81d5934127c978c9a093e87b384fa15831fc64a6c3068b2b8bd3fb2cbfac6c196599b6e6f43)
(k 8 12 0x4f96b29324117695b9722dd735085b90e7b1299b90edb578439af6f16e16b411ed0f5b15e22d6e5781a946d916508648a7b26b7211b7334b88b4faf4197694f8b70b4d6d429f408a0ae45a8b31665bda6caa116e668d75a8b330a7a504a1ca57303528594ee9ca844e5b6972b607d9b95d969f5e9fc25e524a4948f6a15b81e68216765cd67243c309a4cd94ab407bb3d6cdb57ad53e133a0dcc4d89b1b6af12f35c0d2ead6483592934929b2a5e9715b459751299b95d969f5e8c92833916e21573508db5796f2875b818a184aaf151a6a72b50a1e36528504da4505929ccf44d6a26494f5340cbb4ab6c664d0e5225f039c98450e825e88b16eb310e9b8188765ae54a75))
(br 78
(br 153
(k 8 14 0x17ef6475433b89cc762ebd020c774bd457a9f0b9889422d23322f4b578b5d7c0bf17077bb98d2f4b5e9ac88883578a90b2cde96af648b52cc12564aa6227707759a14216ae2fe9ba0c77a5abd3e7b0ee1458b9ec141addfd0e0ea9f3b8778b8771ee6e53087448f60f6778b9ad5e18c3255e5e9ad2e12e4f97a28297578a0a04bd16a4e4eb773b90c9c8bd3b95f8bcd4449720ee9f94a1566db08e4b89496525acc8ba341731d28a5148b398b9ecee07b3aad4abae50e03dc5c6347fa99cc454a08e8709754a843dabc0ccea28aa93d9dd929b)
(k 8 11 0xb90b38ea62bd145549515ca945cda15663a2eb1d9896328b1d88cfcb48adcbeba2eb1da8842a9465b24baaf6630f23a2d32f4768a13f3126f2f10f98c756a111bbcc4b8a232f12e8794517a7fa5c754b3904bdd72eab8a50a5a8d0e82306571fe6e25cc92ce6b92ea5a589b95c771ae26ecb5e9376dacc15da0cbd0e4dcc93ba6c565b60b36dd5d0a5e82bd5c3f8af3765a7e1e0ba2b69b3a9ec166af5aa044492ec91b656cabb6d5e4d4b588821a6ab365a7c2d446cd50252d2ebd111418b540c2bb2c1d56aafca8cbc2826d0e6bcbd37ae95b5a45717a7f4ba967329))
(k 8 11 0x21e2dd524857a246b4974309413ad842dc9f0bd4fd8e6617a9f87a159b651395b90f27d8243d395e85061e9f13950af59b25019a55adce4a13d83bb6d6607b3ab6c3d8999edb6915787510e574eb0f10e98b2536b506b8956a35eba246a258cd766888ad55d5445497416f572bed2cd9995740caba075d16555c4b510d75996ecd878419aeb527acab0a40d41ad8a0a975bda954157caabd9a812ae2d60688d76725842835b9ced456e738926e4e62257d7642a5))))))
(br 106
(br 92
(br 103
(k 8 12 0x43cbb09559caf27e99cb5762d5338e92d1153ba7aa187cc4aa8a51175da6c66dec85aaa8e976b59f91d26ebb99c4426e9e1074110b26eaa8ecfeee17626c26d5b553bcfece53c9f8a1a79ec408958e88d56c2d6e26c88aec17b4691e77568773d83bd55376b9bc842ee2e294566ce2ee6e8f18290881d6e829527a243593b94114d3d16e9b9dcb2a1c68a928230ab4b39335bd3e6a2d43f90688aec2862aad8549dc14277a79fe161e443ceea93dadc1067a44889284eeb30bd95e6e4fcada177b3ba3eee5ec3f8472f6b5cde67172922b6a9b3a1ca7ab6b495b9f915bd9dd3739)
(br 133
(k 7 10 0x4e45797b2156a3c9f94b4fd46272ad28456a2c3691283bb852e429c9d488a429ca8eae7706b23cf63b81d512812cf315193f59c9face8f5da1c2b51653c56d9ca628c6d1159c944ee2b44c55a7725a4294d152bdbba0d122849fc442b67e28ca1298b99ec9f9b4ef213a91125b312629983b9ee7b210bda787f0bd5269e4fbd8c12251655c3d9134b3bce4d6b7)
(k 8 16 0x11f571124da1c136419b687ab91115f4d03dabd11bd9d66e444bc8ababa59a6e237d272889d62f33166cba9a2734d166579d66e62483273874393f0832d4a988cb42455e1fd7188ce62f3d042d044750f69988296ee266abaee7f1105d8bbcba249b99887a167b319688709b8b8bb4446a34ccd8211e3390f4f137338bb56d3343a6c61d0e1fe6e0af574debe1662ccff3714252a1f2f3d90b14999422ec4d92505dd3ca6ad94f929032675ba19d72a14335cb4b4d6cadccebe5de9ac9a08bb26ea1dfc16b96d0ebe564acab73d5ec3e622075f2f4a088f234db22efe7515e4dc26eb6af284eac9141a7a6f0f2ee422cf2f1034f14258d5ba0843ac897e1d0f951034b69e176879a921286b38326a28430cb6b2bd0a32bc409373aa87022d737a4d367315)))
(br 98
(k 8 12 0x26c4f93634d245d93e4daa413e853289f96853517b8a7d4289133456921360bb43cb73144cce5a0aba1eb610e895b6669f50d044885121d4231aa1a08630694da1e6231a4dabc6046d57cc42636743a6f498a81b571b3a04a1115439338bd04af834ab4da22e9b255533196b249b89b9f8874de661768ecfca09520bb4dd26ea11227d368713627d4337b4ccd821129eaa4449529f043d5d52bb11254b265b110adad8a596a624b69e19261c8350ab45fe973dab85355ba0a634b4fc6095256d9219454a6d075727a15ba0a869e56d1d9fe1d0e524c12b2a4a841436b568adbfa1e12a60dfc3ac76661777f43cb4c767aa9075c19414c515b8819d4333afb266f21)
(k 8 12 0x139266ada0c4d93953cb72d64dcdd9f2109b8e9374750f9093726e8bc4576a92c217b3709bbec5e6627cb78ab045997a26cea2f467139289dc3f8eab7858506f74f02db28ef3716e91d6c5b857cfcef0b26d9e1313b9853d159919d4254ea56d7abb12a478819889b92a2deb677ac8859dd373088d15e26cee953a8b7177379eb3d52262512066314226d032864240c3bd6c81a2c3ba6e82752ae0ef5f2888a9dcc6147710a33b98d124542dcaca9e7757e7f213ac2d92ad)))
(br 100
(br 86
(k 8 12 0x9f1861553e772b64e52126690da5b6af2669294aa10b2d7e421b67740cc630c3bdac50a2c8192157b6e524a52109757ad640d17413ac548e9151826309799c5e9210fbbc5409731a2f4b3586345db733a08409827710222a816dabca194a742b84b8ae7740e824544b683653483ba3cb72469fa5eb62741a437d04a635a2406f499b94212da186399ddc5dd7b298e7373ba3c24269358a1418389bc9c9154ce824de42693ba5db6cf296a2a7252c448eb61a094152c90a833f0165289d643774b9419fd5cee19c5193e7727222541af94f1dd9e4f94a97508b725d7f20c2c3419f93f5b93fab9dd5f0b)
(k 8 12 0x282a309fadc5b94c409dd4627eab9dcaf146b70a62826917a94ce4ee9735c2c9095fa08518bd4bce6162d457c54a0c96528916e25c7b5082852f39077244df25a095b25e229d0f620499a755e22aa11b69d47891c853f0ef6b29e31a7e5ecee7b14f318bbd3cee11d4f111bb9de7f0b4bb3c40c5a9dcbdb097514128271c49824b4bd9ca262a024a96772667554a5c25d7a9f85899b0445cbdb8ce422ac144a7b2908b9365a8194b2a5173bd053ad7))
(br 136
(k 8 10 0xbbacb3724a1bc850f6525b74559ccc5e91d5bdcc5e94a06b9aa44a959856cb33aadc59af5733d27e25c4f8bd4bccdae0c2a167a174633baf44fcee2735b11d3acfe7ab75cc2c4dd424744cc4ba173f8ea727726e2d67242e3b3d5cb3c488afd44296bf455486735c608b1a854b492e4a2a5a3048b94248a969228c9733cc322e9f54996e612194a7c508b294a4467ae44f832a7cea25a2f0e2a49659696335f226552aa67ac5)
(br 96
(k 8 12 0x22459dc462c749792fb896153d2d0bd3fc2c5e95a2f69e9d33e6a42ccf8ece499a1617262ccc65c2cd22dc568f25c94422a775998613a6bc556f5f07b36cc599c5c36d5acf40823c796294c33e2a1a58aad52d0432d3a27e2a35eee13e87a7525428a4c54c52044f8aaa93156baf427d6617b2d6ba4a16934a7d8b97448910f6225b69f19e21e695bae44b99e25d4a14296da53ec5a788aa2427cfecb1152044faf512b3b08358652249ab8261096d253a449dc9a9122258b694f9a4478ee0d26b6789b8ee8f618650a68518a32b2c449dd3e8118a26e8f67a955b29)
(br 92
(k 8 13 0x754793a7b099a763a10f4e9a4759492940acc5698d15bc6abd2d9c8ada16819aa3a1ec25d1212f415681651e24a774bd3cf6691394482ef154d52d50ce69e069215b68f56a0652cf09752ce24555a55496c567215a33e9296a066a524af19f218e88512514682909a48a93915a8ad04a2909227511225b392169e56a0652b726a859358e90b4741dcd2a12452e4b47119ea1c491519e5561677225024751515538a4a556730b908cf4542152e4972e8915223acf0a134accee2a56e18c7722c319ad2f4f4f652bd)
(k 8 11 0xa5112139459032bcf6895299eb313d4e9612d42f6c2a544b5c1dc5950275448752743b902895b892a253e20487d6c96c2d9ead044da487d6d234f88143d1d6792552b143151230ebe2b42b6ca2b45b77678cf52467a24226be2b46dddd9f41528b35e8ad102c318a34a7c65a9442e9633c30c9f56ddcee314ad4be6cb08ba0a5b16ca810b0dc6caaaa955b2d94862c3c1c52562b5c6baf4629392b59e57ccf52d045e8ad3a857f12a56299f1d0d744840ab59e0c6d0512ad3a8b308b17b0b44b5d4a1ae56a256a4dd1d21e8e88e9254b5762ca55321)))))))
(br 106
(br 136
(br 98
(br 139
(k 7 10 0x25b4b1499fa4252ca594c54a6c3694b645a954a24aba971996d9436e7e063712f427d929d165a2945abaa65a1b62953e912aeaf971b2aa6433d09f5967a2254b0be4f67e2777f98d5e5a324a5d24b295213ea564cf4649312bf3d1536dc494ba4a268b33)
(k 8 14 0x27721103a2df48db0b6d14bb288f85cb4b9842d254c67f454b51240ca2a173f8c8b31662171dc1cfd2d11d9fc867b571b622422522bd0bb4485a44d6b745c6aed1d8caa67e1944fd533d90892a7c24b4999b6c0ca4da7d4a60c842a4db4d8ada6611d54e0cdbcba6c8e1892a899c76e640e3456d0b8ca145d8b621a6d1e21605b08f8d47c64895d89daed36a92fcfeae25e9ad6c608bd33d0ba2cfc17aa385cb442c9b96c86ce870b88ce9b4668a224678ce9b16667ae31996969159c2c84909799fcb49fa922e29f8756d91d37459990330633b7360db73f0bb10b712e2a99fcb436c52a7d2255d5f2e36554c867b37))
(br 92
(k 8 13 0x1233f2cc64cb4b2c84294b33c88b97a8948ce48b8a35e83da448ba6db647567330be921aed5d0e098aa4db43d5c1d65b3704dcc49fa636196c5e661233905952c843d83da455edb2429b87b1fc0f38337a6e2eb309fa1c61c8b9f9ed1e2ae87273179893b1d53715737c5d66a99eaec27b2118bdb889c1cfd1e4853116244cfcee4fd31044a067e98a8c4fd1ebb438a49ac988899faf41d67e6088752c856f0b023c0cbb27aada7217b3d4182fb3d9c9648b87b5bd74eeaf4892111f0311e41acd4a2d49e97a9101df7b3d90a5b5502f71a7f2d63245cb30a59dd22bd9ece54206d96890a5b5527b393bc5c969393b81b65abb4e62eb34d88f13d50dc423c890b34d9d40ef4b50a467b3904dc5e5a137179eaecb08ea4e4b59ec7552cf)
(k 8 11 0x555029d9fc645d88120c44aee6e2aa3a9073f5dc448a13a906b7adb3c8e852a2672236751c489a291d678714dc3795f175d8a2ac68311a4d95b46d312cce44fd379cb3d4217a17e7e5fe763bd5cad95b8d89f9dadc4844de14cf35cdc57430757b5966722767f4f93f28b575dc5d633d0b1b08a12c67a27c4fa75122c42769f58d8427d633d292895b89f089b4d245f6beb584ed12bb96cc444a82afcf62e27c5ec50dad1349139b585ddc65a1373f8ecc45c4509fd8535cf66f33)))
(br 92
(br 91
(k 6 9 0x35c844587d3b8d67904ee427d8184ecf70f20d66a509d9dd161dc45a0c750798e9ad7a4747b0b5eacd63fa2c87ced66a3236485024e49ac3d660eb3943d7aa1)
(br 155
(k 8 11 0xbb2332d5ec476622770f1364caee3335067e35760fe57e628b8e8206c258c8c2ed374d9cd24b582c5468b56a1e43c619882ccfe51dec1fe928b9caf415a3fa6ef61fe7703036a2c4ca0d761b583293334d859a641b4d69b3b83ba643aa6d5e524527066b0d24ed2d4c8b29b55ebb13f43e62a0a933347b6c2f341af8af2fe5da1f3dae85cd9a2be7f5ea077b19e5edac87ad62eeff3ba78b284ed5b65a0ac38d19a17b7bb5c74336ca5dd6b8ece69321)
(k 8 13 0x14f85af44585e9828b9c845ce54206d98a428b56b0c50a7e0ff496d875286509fca19ae069b0a1a7a7e273432434f07f91857b5a2c4e6c64e69e232759fc2d7aa32765d847cec2ed1f3f5789da2c42a76db06b8ec0d368714226a8f22e764e42dcecaf0f69b8182ee821372d2be9b2f03693256aed1e2c45ab245a92d3fce5373b6d84dcec2842ed39c8cfd3ba6a049c86b57937032765280db1947aed5e12d3fce536db21e9caf50e1933f1929a89b3250f90d3c67943879036493c4d88147a6227e26e76cf9094387921649a4858fe26d9e8313b589821d4b1ad96917b43099599474f3589682725a6cb33f94f0909ae9f6b27e59a6c484f62d96615b354794d2cd373b67ce4ef67)))
(br 89
(br 91
(k 7 10 0x4fee2a4a1415a7f52677350cf56ab63d93b2b69d9fe6b2113b4f9162b48795acf13e0e6a156cee6227420a7215c36e4c50d155a87cec9da4243c2ba849f819d632b11038783dc3d4207fa4a243f9cd3ec1)
(br 155
(k 8 13 0xb5d849ead2a4a727f2c253d4956a72cf19e5354fb4a4260d3e53c5a6777b5d85926cb3917619c88f276772763b9f61e2ecb0a6a57b198307bbdad61d422ef64e563b59df0617a3a8ef7b2436bd59ac13783bdad631aad14fbac3e767f1361373bb8853d492cdac526f69b9c94d4ee1ecf50c6440ca1b093b2d2994e67a1775f47491ce6926049925a9dda5391124f96b8ea73499889d9fc2ed3643cbb3f84d9fd3e472d64e49cd16ca2e29cdaec240c992f6c6570790f365185710cb95d1635d8d5a4ed618785ae93239c9de32b10fe4787f4f8b5ac31913f4914162a637f1b661238b0994890c3192b91923227f2e5723a879ac318ea4f9fceec1)
(k 7 12 0x4dab69e9db3c1acea2046b1029b141b5a7e26e864d4d5949cda6e773943d9e4c4a0a929dd6c3d89c92e861ee9e6b29e15b4f1373f4ee7287b3d33192729fa925ed3f2733b9293b13b3fa7ca1a7e9dab50f9895b1fc4fc96ad43c818ad4c8ad67d041e5395e93943d9f352da1211b59e4b5688b56c7f292cf9ccee32b11311ad32282a6c64ea53e1e16b191398cd6c399b64d9fd3ec1)))
(k 7 10 0x2bf0f3b149608bb8ca429f09db255f0325e27c60992bb9db6c177195e8bb6d8284af8cd3443cbb8caf427576db06d275922f632182591628926cfe4d48513b2d90a9b5da7ece87142819b6324dba09492f41a59252582db9882c5b65360769060e546dd069b670bd5d8bb3385ed14af638c94f1935f43c326bf7128aae88caf503a7dfc59d5e2b4a4a7d42284b15edae4337))))
(br 98
(br 144
(k 8 11 0x4f5452a559296ab860d36662244392e8310e9bad9140cd5a6e74d99a6f9710e509325cd1b4f8891b57abb0bd5354a4eeda0ce1b58d2777f4384fcd66d4bd6e8a61c2fd6c1ac16a252e6d09b2e93ea909752a9a12edb27eb77f9eb242a48d87f3da94334f617b454f6061ee7eb14b85d4f4cd5a44f677372b656cada933b2d95b3d9574ee17734fb5c0a9b9cfc3acdeca0fac92644fcb657aa67a1525f132565527508354b36671d)
(br 162
(k 8 11 0x325174dcada3ab306745d929b1ae1636556d92474b2ab6c94e8b99ad8356d52972b6474ade5d2e56daf1b22e1ed9b26ecdb257610f2f2fb31bd9674dd494c5b62e7831ed1b1714770657c8ed5ee611d4be5cc1cdec6db9e85f0be988a90bebbc6ac68706b648a0a76c92fa5c1ec6b4b89e99a7b4ed3ed7adcfc2e6478e86317b4fd5e851735a48ea9648b8dccdb4f94b15e05f2e2fa9b1768725eff5f8b85d94945e9683027f2e47b597625c9f6dacc60d92bf89fb89916163a9b9b818ef69fa5c5a4960c641dce364ed5b2da7daf33)
(k 8 10 0x13ea6cfc13f4d6bccc9f885d34988c94ba76672509d2a57609b9fcf59226ad70b39accc9e9195993553454cf4f73f4f834a626bcfc5d9620f74b1674d4fcd6d2b514a274276d3334f8adb5c2fb69adcfc11a9f6bcce6a1524fcce3ac114a267378e95e06dc746bab8db3f11b2c5ae282a98eccd2e2b735494496b64761757055204f6b515b5ac6c52d065249dace2e20c2a69a650bfd2d1b4198d2e0492d9fc16d42c1096976bccd3ecd)))
(br 102
(k 8 15 0x9f2eab2a6a5b68b3914b296724746da3b3f14b39ab88ba7c5ea848c9839fab6b3a2cf41d4a53d8549ecbd1378eb6d660b9dbef31d06b5788d5994a0c66b4dd7b394b8092530a9329dcf67d26e56c4bcd83dda4fa5fc7b8bacd3f330b4ab7456b96f52c56d6db4d16722b74b1667514256d67450a11427f5983b236282779d92d2ed713bb482765b25daea11dc45d42a0ace6a0b492d2e4dd173da8422ea1b4ace8a9f14a2bb799f8bd57d671d998b54cc3b92e529677f14aada7e14b8914236d66979ba33390c5cfcd62f44baa5671d14a56c3da953e0ee9f2b73f4b850a14529528d25d66d79eac40f677578608b523aadac4ef57132b3aae2c67217a8330666d74f8772ae4c916d70ea8ed2c4593e4d58252ce4264ee1ed3f3313561458e6b672724f9f4ea22c9935cfd6f0b)
(br 94
(k 8 12 0x2fadcd71064c93e11a4fc5d3a2729758ccc9c9394696745d3e26ea12349f5d86ba7297242a2acd632929a2ff4d9985acfe320fa870294eb9b2889c9845a982753eade970b16f9f82c6bf459499b8595713e5dadccd96285d7e67250b558859af2566da754953a4c4a6931a5ccc57e633f85c74ab93f27f794c6deac84ecfc52ca42767ec913a52d194fd756a0b34faecb117658ad42c67e25ccbaae9bd64bfc5d6622e9f98a768a45d3326652a8a9d26e4fd17a5ad6724746bc2c2349f5d8b32bf3f58c5c5a94a514b5589454d4b55d9f6433d)
(k 8 12 0x13fab937a2cf459a4aa29654d41d6ca9a9deee1669f594536bb25ab971305651913ad166f330d79093a1af3b28b69948c935e162844c5924ed0b6bd7c4d89f5baae27c4f8773b0a69353f0b6bda666043b2707212ae4de8a9d087548548fa7b12e43a6d3b3326227e662de7f0b8ea944e54259d3e09c9f54ab70fa4fece29b336ba7cea2cc21d4b39262599393ea7d3a0fa7b294989424ed173e89b52a7c5093ed75889f0b79f97c2749f3e82ecf413d6e4f9f5427b13eb35d86d9316493b6bca435d3d04fa1daf0b9dc846b8bb2ccd79ecfc57662131b4a7cc93b89ea856e10b4fd745dd7daf3392875262871664c487b78fe9d0b3908b71455d4aa989ae879faec419360fa59d353e03bd7c873ecfc43cc5622b2172753e9dc874eccc9893d13ed72bb31998c4cf42dd0f319fc2e3ab5)))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x22080008000000000000000000000000000, 0x840280200000000000000000000000000) :=
  (br 110
(br 138
(br 140
(br 154
(k 7 12 0x2b33b53ccd90691d0c56c37d0d8e0c7304715ecb7d6f373bb3a7c4fd7a30e9faf56217a9916e5bd69b3ac53e13f3786ccfd076727656caddd432db3619fcc55b7104baf54622c1b3610a36ca057a16a9368a0d6e2f4344c15eadc41ae7674fd8c4f941978638306f69fbfd667616c25f6f6f09332e525ed8e86d7)
(k 8 14 0x183294f4122999ecbc94a7a2a3712cf6397d3cb18b16b931b2d0c35d41ab83bdc4d79797f35e860de4d9274112dbf85b13e9b64f374304db04b615a8b045971204e6b7648aba04b69bc3959b9ceecec7123a19432877f56849adec6276ad2dc9f0834fa4caba761bcafd0ca1a638d5693b14116f3bc3d5d929bb3957059eae994fac4506ce575410c7adcee62ad08b9192f0fb4f41adee2d12b223d31a081dd866793151af44c5322cf414c5a22bab0cc57aad0b72b49197b65a774112fa8af53255c28e5e48eae99122c558a7ee20a34b8b728d072f05672e17b793ba7eae2f56f23b1815b5bdc46396ed19dcc427eb32d247432b2b895150416f974c94363d66475704ec993ba8c61e764ca6d8e2b3b12b25c65a65a6409bacd9f364bced3e2a2a35ecbd933f))
(br 148
(br 104
(k 7 9 0x85264ad0d955d062875791adc28757418a1d5e469f08b1633ba0d6e1bc5e96e830a1d5cae41c8d3e931725a8a8916835b9b22869f61d5fab831cb79b0da4ce1d5f9da6c16b5109b13263a7ea25bcd8aba7e46cb)
(k 8 12 0x2474f2de5a4b3cb6c743276305ae35cde4b50691dfc4cec253cc2e056140a6212e4ee5a91a7ca7a8aad60861916691af875884f96391d3c56d0c2fb63a189f48e9f619aaf46b88b5685a93ed71236bab582286d715b61e76a1dfe6a2b41dc96ab54609fb0b2743064a6d833b2de6c0734cb245c96d362644c8daad24c16e996485cb24b69b9de1ecec71ae2c32f1a333563b0d0eaa266968a1a09575052d4b95750c4cd84abd3e469f60951504a88cfb1a0ca891255e9e0eea3b1853e8751aaa7cd75c833a84cb4b414797448c155463e6d37430304e2b76c9555e8c1159b8cbc6cb03432874150d3d930d29e55c2a2b0a7d7258cb451af6862aab1045d7f0a57ecf4355e76e5))
(br 152
(br 104
(k 6 10 0x56b0ec713241adc4cd6e1e53e9309dae69f13f99ddcee106b9a7d0e474c916c64899324b77363863b2433c7724eca475b2835ba6ca989fae69bbb93f2a77330e33e866717356a3a16d3e87b398ecb)
(k 8 12 0x56c2642dac44c89b9db2737671654b72e970692656217f67ab458b5db22e66bb2cb092e2ff3b54ee6c12e53f351321711472f56ced436c9614f432e77739a857d2d51e5c5b97b4bddcb7d9c0d941a2d6f87a98afdd464cf44beaa54c5de3a24e5f554b84392f75afab426457d5ad9b88b92cad9aad867ebd0506e2992e53e505336b85ba8cc35cc13fbbae4ee2e52e4fc775ba6d930d13f968d91926cd5432ea72d568249b2c92e450a7a2a71d325365b13d4585ca442e6a71d172175266e33b5bb253647c393b26417b3faa8bd4b63ab90d715b1d3a8774c9612b57ad903ad0d365bea627cbaa5a4b9fb252e27c35d3e25e66c305360a4c4c9b213e994d57254d0d64a6ee6c7))
(br 160
(k 8 13 0x53eaf2325c4c8999d434942b91365cd4265a653f350bc9962af23bfae2994fc344989b968b90c3712658635ccaa777f092b16fe26e7697dcc6ba5c2aed7caae3234fb1c6598615b7158d9e4749692ead11aa30cf5c89fa451d51b0c4cd23b089726c9192f858e891a2d5ab763b6425b574c82f72fb3e6c979d8c3cb4c2ae24b53250cc5b0f259dd5c25eabe16ab3f05ba249dab70e15a6f5185c861502b9116364861148139adc8f872ea2ddcd3767638cb1714c97350e662665e1727533e4aa114619a9933d6e13b250a33883ada64b5f33c5a73a97a65732d86b2413ab1192ad4f8ad10655e469f09941886a875736646b745897d9d5f27f870835b897a7e5b639754fc0eed99fa5e67b3e6c64a3a2dc9dd9cd686e141bc9aa7efe57d2f4cd928ed0d3619ad94742c5129f0ad6c91d4c8751126cdc49941add26d1)
(k 7 10 0x50cb885e6e3579fa87230cb5e899196bdb88b4a6d932f2ee12779197439f81ad277950e7b1d0b7bd96a2c6d262463dcd694c9733516a35d860eed7588c91933f17164cbc5b9932d1af3586826d9ead35c489831d091519231831d5b8a156a641429725a91a2d5a22c979334ba6d6e17c50c8c9fb0cad51b258ed9)))))
(br 159
(br 136
(br 99
(br 165
(k 7 10 0x1791795c53e80d9c58c9b238b8c645b9729bb38bc89bb3dd592296024f46c9715ca6c205774db144d971b08772e2bba6ef29ea66ab2d19596aeac692d2f691047e384dcb6ce9fb893d808c5264bbeec3a97b6cd8496cf6ab311774da7a5bc4b56e3bddcb88b536537a9177a8cf6aa7645d5b22df8996b029b081c6971989756ae6b19182498d94db46cf1d)
(k 8 11 0x576ce4752baaa6c57536d1025b2b476b2aed9d366904b592a30a565a1f2e12b16aa543b2ece13252a2c618bd30db2a32f9552ab2b14a5ef1c509ac25aa15e97c8f870b3ad5265dcaa86b1dece9d51828d737111c5655517dbc32d3e196b54989ed4d479705197147586b935862a959767d792b22c0bc5352a4c30ee2314cb1af2e18b33d866bb38c32fa8f0e6f13e8098618a892852624cd655d6f4d8b7af7c72ae33d2bb7a6c8e142bd12b44b0c5280e7551fddd575ba6c30c315b24765abdc3847512d92c62f444a64449d6ef2d5ba8cbe1724b2ab632aab1955b7cacab91dbb85ea4ec619ec31be57d7069b085aa6c10d369daae6cee97))
(br 91
(br 65
(k 8 12 0xcb8be970bd5c8989d592a332e2f8649b516142d51794c8755caf423a5f4ab254679187b392a19f552d251cae1a31416532c94f93300c4d6c54ca8d7a8506db492f4b6ae132939981ad2ac929a2ce6b10d3ba04eab90591ac51c28fa1674fc64869de5a9951b344a8cf408892f21e6b32d25636861a24ee4fda54218943a2498aba75098dd63ab1a4da210aaa9dc338c2952f49f4cad414cb2e0c5cdc4ea555320f251ae4b50aaae4f383051c757287146cf30ead95b3b916998685c5169910d958b90793aa2cb58ea6da20fa9707729a943c83ed3cb197d2e932324c4b1ae3352884aeab712aaa8c74fa2ce2fdc49ac34b596a8d7ad9)
(k 7 10 0x9586ccaeea9d12b19ece991759592b4769e5306c936479688b53c2e6ea30ca34c9dc988a32d65b674f86c85f1dc9b51cb5924f426f529ed54ba955a8a7b4f0b4eac3669f519a8c6c665b678ed2c17a4fa4ca627cd661cad835a572e9b2386ca8c366568ea2c2f63a930c1cad2a2677786a6e9e24c5a5774c8449d497a672a6d1334d87533546950753e8c90e71d9686087d225b31d49af4be97))
(br 75
(k 8 14 0xb11730d16a192b92d61a151bbc7417eeecbcb41639ab64324ea1e5432dcb8b50a795c2f8fede4c4fad91b25091d2fcb6ee8315f958366e32b0868fb518e94e9e1f4648738ecb42aa393e9065558ad92fe1d7aa30be1b355474bda32beb0f2b4a83b85197f0e556ee9923a2f67795b3e1a1dd2b47407da8c769e2e31d2fe1c0734f3e9262865a6c8364fa47d44a15aa0d7ac30628ea66a0c1ac773aa4c4cd063bb0f2e9f)
(br 67
(k 7 11 0x12fc5a8c4657b5f0b165817ad9b1a8d0611d4aef6cb17b9592b8c841af6e2a3af8688c15a42d21a582c58ead5369f25a29ebdb88479350d9c6cb506bd8ca8e976705a922bd1bd960830a62574f41a056b0d095cb4b629e5b2983ec745b2f8b50c23ccb4aa91953e3ad941af54787)
(k 8 13 0x8306c98b57c5f96a0d7aa329ea9899b352dcb8cdc5a7c4d54b4f89f106285164fb0d4a2544db44658c516e764c93b13699a5a7d6252c86a3c57d969312a68a6c1cc5b4d82663a9ba5a7d6a6709ead6aa99850cf4c1d565a0ca15d06bdaf9330d9316575ea8c4b54245896a871699b0c6189b30e1a68813e1a68a6c5ea8cb607515d7aa3266c341e6c136cb6882b926a987515d06a35ed7c2f29e831351aac769ebd518c913d41d554f61d2eee16a9326cc321a255714ec994ea8c2c4b54d89b1325e8b537a8c9e6896c17ad9618990759783a9653eb90d91faf546831b216a51a7ec6808c0b6565189a7d463a232b51461b57161b66623645aa6c5c4da6cd8436451a02b5bc89fc6c665b4b0bd2f6930732556a9b6590d12636506bd51d7ece77)))))
(br 140
(br 171
(k 8 11 0x18b4fc04a1979c985497b79c194540786971972c58a17b77c5e1c32d5268d7cae89ee2c9eb1414d5ade4efd74b880cf70f2f306a188e9929f808acb137929a4757b7714d476f3834b858ac232ea3b8af6be32464d6419351b26f22b3831ab25ceecf71171bc99718f67c195f567171dc3cb4b8817b91bed0c2f6f2c6b245e91e628acb12992f6f363a28628c5c1d3d79a6847ad427f063e96362d3c08fdaad6a22f44fac44f97a9118335902a9a28b75c551515b379197ba8c1183bce068a30779a8d0e3b23)
(br 101
(k 6 8 0x4c454d845e9526896c28d5223b3119d7c316a33591f231622c5a2263615ea1cd388e1837d0ad37b372e61c62c8d7ac7)
(br 150
(k 8 15 0x28c5a8a3548a5906a35eddc26c5b1351b56b4b4f8305369f08e95aa94d99b0cda7cb78d4784095f98af506a343975152278a32d9076111d101bccd6ea17a5ce34b5a6d2c6192b5e4409638d51d7cef6715228d7a17aa32f8a916298af4ee19ab196345a7c57faa2f6da41a8f2e11c2f5465fc3a5c5851624c4704bbb85ea4ec65f4b828f16a1ddc6c8d928d022a60363159586ee4bc13f795672f61051cd72f43b183643f51dc545575591639aab361b3e6c566cf87419870a3a18ef771922d4b0b67562eb714ec205725ad371b67a5adc2ce932ce9b3481a89f4ea8c50d4db188b28c30e3a649aecfaf378bad64aca5761c3895dbca1ddc3b91649d8cb78a188b50e9b97b1ebcbbe1d2e017f37abb3abb3504cd9ee2acd84ac89f405799a9012e38d8edd41e4b3aa6e2275822ce9f80d3696c7)
(k 8 14 0x5aadc4fb1c91862cd56f45095ad69a18a1d52b5ad342d4c728ec735ae9355842395260d368b9d26a2fab8c8ca8c74b1982a2cd6878117a48cb1257852562472b46dd495ae32fa09230b1c8d2bbad068a2a2505515498b2a2171cd94654d468367959511535f98dd63a146c31616055d51af4b11755b9622ba831b57aad15a16141af5461525c4d15857a835bd8c5a89b25c835bc04a79670872f4a7dc56f63a1c766ad92a26297db3967b0827d523353a2ddb3754066a2034b12b63a5e9b3b))))
(br 128
(br 101
(k 7 11 0x26ccf13f6714a688a34fa1c4b53ec702b69aa32ce872f64b72e2a6ce9f6396109309ea3978b52b6eb6721c26546438752653ec7cd9bc11c18a9937a8c0bd329363831ece7328c4710d688b56396d0f871122637b49819aa49b1455a962933b8a53450f5f)
(br 81
(k 8 13 0x31c4f054b150e0bea963e1c1936715a95852da416d4b2dcb97d8e054b24ef6706cab46a4eb1f361525f1362fa1c678ad298c912dcaa94bec7c39bc6498a132b5152c93b8cf152c543895992548c5cbd33aba1454a844755586952d904ca14a92f961286c3b3689356c38a092a3fcdcaece294a9ac6c92e258d939b3bcb56e8304aade1a4f86caaeb76394d25f3d152588b8a1ad964cc42a5b2abc76d225f6305f1dc3f7b4ec6499ec381b935c4e5c2fa9f875485f1dd8ed907797d5e820c933c64a8552204c92958e9b0cf4094cbba3c3252a136c5325521b2752645c4ea4cb24ab8b6a56397c27c636486363883cd9de5a9729a2a50a33db23646395b759888707754ddc324ef670596e2c95696554c2fac38754b1e5b4b)
(k 8 13 0x2852d1825a4d643d9c6489796d5c0c92fcb435e1c1de5a971b2988a53265b4b56b1c4c8474faa5298474b95719b2d25a49097294ea4cb6506b702f14da592e775283b9d4334ef6712f5731d3e29e531525f2c617e66152a7f0eae1aab1a1c995a8d16ca0d6e9302daa4b121c569628689d82de5d926961d5297678d908521a54d10991574c9250a10f1d06b09a65b28b16909564ccc458c94a8c54fd150a34434486791a28b6c8d11a2752656a830cf249b21d44b63ac132ea7b6516192854aa5d6e0bea93442972e322a52f867a9452932b52561324ba984592eaeb723e1c1dd52364284c5a0a04bb82597eaf1d5b8750b7678431ccad3a85425aad3accc2dd9f1d6482b485b2b6419f65b7cac1850e0b7b2cb59f9b52a5ca690a6c805fa7bab666234f6f0bf770a5239162fac38796d2d8e9b)))
(br 142
(br 152
(k 7 11 0x2975118e569a25dd67a58d12cf81afb6452d8e5972e5955b2d1822a35fceb1e2b2b507754b24676a2c16582a6be5cad4c8acf51b29795945bb3c4299e65cafcaceab931ac19683694b9a8b516fbb65e1a1a57750d529b1654ba965c4679a55257d655eab4aa97bac967afcac63863a6d9e20c566a34b5bb45b375)
(k 8 13 0x43438caca7aab7118ec10754d96ed11a25f58e2e38152e6a171bbadcbbb1e474316db4abe2a65a2e25697c498b745e5cc1d3e47571572dd7a11254d94af97b91d5d2666d871275f189499574fc8d96177a7c8caa993af8c1d3e47572be9ab522f652f0eb7086c8f0ea929652d8391af69e04de1e1ab3cd5a22f6b70b8d574e28f0e556dec7155b8d9e57756cd4460992634bcb265a59c4782df2f672cf855e4b2a90cfb3979106a5d9d6ed12f22f72baa8544b79b0b8caea38752ecec76c8c7304afacf2da6824ef39732767556af41))
(k 8 11 0x5496f6164c8c679332b05bd545b952c9b0cb416f61aacd4674c1959352b32b6cd445a89f638cb16f659589924ccb25a65cad8232c57ecb2d4bc96891d14b3cb532afd5d93411462dc2852e5d4ef974d8cb688cb0753bcb46794596d945d6b21b43aa86cad9b086cd65611894d8c5d66ea2a6c2cf12e68965b0af71a2b2af9a22a4c10e537752f2b284daa59e3a8acdd545595b361d48a932496af49699b67d641925ee5d2e2cb9b5eecf5f0b3e6c1d5926ce1eca59ebf610b932d0e365325ecbe5731)))))
(br 150
(br 134
(br 160
(br 100
(k 7 11 0x52c9712ac70953b92e255161d4ce95546b718ab924a0774a88313512a35b95f27c4cadc4a8bfb1cafe1c2dd9d12a361b3452852b1467abf65888b918ccf0d655c6108b20da5727592a7450a4a4ab04528cf12f5f95819f8952965293b84cd5d36a9)
(k 8 13 0xb09a6fe9f30ab0b5c6b8b294a4cdfe5609bcba7c52d3e6bd9e52b90874f87f14a34da4b1d66561735ad8c3356e5ab5c57c276ba616a367cc8334b5dc9abcad9d5fb4cad322fe9f35c06bebf035913351b3abf2b5cc443386e6ce995b8b5116b76b85c826c87a740a1c6297f174d329157a2a6a4bd86195963265b0b3dccb60b963d9e97714da653ec114a5089b16e629855aa065259c5858e4ea944a53a4a59ab7111b485a4afd470aa5c4ad51230c33cc5418974eadc30c9bbcaba5b4bcd1492157c78a59decf79163c4db4c22cec2a8aa5a8ad53216e54d4367a04948afb3d29428a1ca4cf09b6398a87c4a94988abe468a09b18f63438a9e16af8952a655301))
(br 152
(k 7 12 0x54c59551998cba985653f11167167b8af277b597f5c6b2c3a5dcc52efe28ad9304a96b8b8ccd532ee5c483430793a9456cd2d93610316cf4b88943297118095f24b532ce59ecaa9abf430d91d72a1debe16e790ea1456ed91aa5bb06e34b64a6c0d95edc553193651923265d4bdc3b26cb67a28624d95ed96a32b)
(br 136
(k 8 11 0x2ca31ee3730c7b8a4cb9d5c35da524b71b998f7757cb9b0e116c7bf85b972d92d22e6e299b3863863e9d277309364d7f31ee7779982e4b6972d9418d8da5336730e26d932d373b7865dcd61b1cbeaa30e871875be0c2e5b2bda9cd4326ca40430f3ec9b68bbaaec38fe832b2b6af218685b8a66aa40464eae2843badc3f8753bb1eef552ae2e2c9bb8b884bb2b26ce6845df6230cd9caa0c5a9b299aaea536106b72b29f202aa84cd572a13eb9192ab84f9b6ceb7b8a6c5572a13eb90c927ca2b7b889f5eb0ee6294418a3648794faf42653e1bd3c9b37164adec34b)
(br 128
(k 7 12 0x2df1242a24790c7b0961c4aa42a555b09755854b02df2f694d8cdb3d5fb0d0eca5a495097e1ede4aecea182e8eab2b1e96a30c3d4c20f0f2b4bcb99063653357a2adee2c930a29585aa8a918e61a96c25949b0b7c7aaab2d8687290cf2a254712286cfb0a955228acf1672d5861a56e756c94b2c3439495504dcbeaaa5de42deab7114b512a261982287715bd853335)
(k 8 14 0x132b7256a331228c81b0d946b9679585ba0499668cf4ac750d73b87395a64b988330656b9bfcd4b89066b838b5d2ba285556f71102aaabf6116e2eab7b8ac3456485b9c495d456101374bb8adce220cbfcad42992c258563418b0d9e56819ad649986c6aa25c9fb0ccea255c5446c6a371bfe14bb971ab971d4865421762b9b8dff0b550b72f6aa2ca75099594eab72aabd2959215fc2a94e50a56b9cb655498361a58a8aa4b8b0419371b2804161946715cdc46245c6feb3ec5735106942992c1c2a24239574786391e554bf77052f62b9b8d9f0acba6c1d4cdaa8e55493560866a8c5bd54e525ea564d868729)))))
(br 114
(k 3 6 0x6b83c9269f26ecf4b)
(br 128
(br 149
(k 7 13 0xc930cbe54f2e9722230f31a89535856ba2b1c4bd7c22d735b85af5e6f2a210ecbb18659bc21d955296ea7870a64f9861cd330a11cea65b4ddcd8f7f0b6336b996d3e10d8621c6393e770cb43e1c2946b145cd8c921c4a993712670e5f638ee6f28a43808cbe3347e54e1d6e8351856932c70c9b8a0ca885972a51dae8a30c1bd86438474cb1cbe0326d745b8add078757d1767)
(br 154
(br 84
(k 7 10 0x181bfd2c31cba978d7bf96327d9631c1def27d284aeaa6c54ddcc3d93e659534787d4cd3bbc82deca4fa4c58ea6cb6bd84b185f31cd7b786f52efe28441adeef430b0a66a219773a6865e54a3a28a2d36761b4ad15ab0e1d73a99190a38c863a8ec39ba186298e930ee17c7763a8e9767)
(k 8 11 0xc32ca5aadc30cc12e8c1398b1877b3de450f12bcc756a991459d861d9e962dc5bd9e87191670cf52d94a2ad586d916f629735fd6e09399dfccc96194a324665ecbdbdae25e94a334564ca9e7c4652660851a654d3372961d2ece9f0a6dbee636451adec62c3872236f18236e245058a25d6e26d9ed9a985696351845ca4b3c675e6f2ee2b49b2848b233afb7a5e8616f28777cda8c50eee30ab0b0ede972c2aa895a6849a5d32126736cdce66102a31534d94626da706969d37afbface9f1325e5293c9b2a50995195a1e4c896a99678aaddd6727e9a30b552336794b0e96c7))
(k 8 14 0x14122373252a6ade53573aba5ca0d0c111a68699489efe444abaef4d2aa5556b296189b0ad4d88951ddd9f4b1466beca2c785948a311cb0963b98519af0e43173b1ebe822c609354dd4c5528774cdce9a14665ab46956f58cd7190c916d464a4cfb08a3b1e6e86026586a52fa2c16c67bf8a9358a509952ddcee931656182f13daf4f861a54a509552844a6587773b86494a2946365087264165d30a3e932892fa8e976702269aa95286cdfca60534bad7c4aa4b73b8262c937a977f056dbc2a54a64e1cde0a952a1e96265572943ab252e5f0a5a59dd462fe3b844b24bead12eb74584c9bc05a4caa4de931b25ccb25cd8740a1cb9a7d9632462a945b89918ccf5291c314e61f429752c50814c8daa12ddcc364c9258731df6e9709964989a682ddfc2e9137767d2d3753)))
(br 136
(br 149
(k 8 13 0x13145ae658d06b70de2a65b2a62d7511135350a2f0e27cc30138869f2da669bb9b1c2e5b207563e0cc4af6a60c735db363a884ba8c3652e65b5c1ae8b28f0e284c55a531ac8caa8461d16d7a8b1e776f02d45e9dd47974b86d364cb6bd7c61cc998964c45da70f831616c8cae4ed36f2d2b98639978330abdc3d4c5c9b22e45bb65062e2d9116d8993cada533519a828c8bb488b60eab87031cb69b28f36b997314787a9dbe7666d5135c574518a32dd4736021a7ccf2da6ee6c7051e5d51d7d8c28c4ca7f3613e9bb9e4c51832c9537a8d8e31c835456545e1e820b92d53ed72a6b58a3b1b1c2056e830b60b69f0c5264b6c74d816d3e9bc9ac77357e9b67)
(br 154
(k 8 11 0x679dcc14646b8b526c5a8d7999def28ca6429683aa8a56bb646c845adca596d586a6a32a6a5d550616d8cd2c6cd4e3a58d514ec24db3531513bccdaebd14226d8a172772969b4c8aa98b532aab38b2d9e334b8e8b52c224ceea109322db2a56bb1c2e73341a964cdae2e753232155d3ebd374b639530a8dfe76a9826eff73a5b1c546765cea6d7b796f2a21ae77aad8e5e33641d44546c626f27552ab3b136b9d4c618b1de4c7b997f0c511d609ad8faf8cd2ece9f)
(br 99
(k 8 12 0x4708eb509b5297ad904c6977f60a7c608c33654a30d6ad7023a64b9ebec63256f035eaeaaa270a8ce1c64dce765846c98a4cea45c5365cd19232aa8b918ac1b8a6f5e9f11628d2a255361127712a9b4cb2428cbe35860a546c983716053631b31b084dd94baafec6975df975cad34518a326f2b778cc7697672de1b377a58bd4ed3dc384ad046bd2f4d2feb09995c5374b8e845dfcb9b2c2e6e2060ea75f67a5a6d3e65c5f296770bd4489ea9771262bd2994b3ba2c4c445b892a9b6485e84baf54a930bd11263528a527a26447af3786c912bd112b94ba2daf53)
(k 7 10 0x51b645a9b21b34baaa0c2333160852d0f672cf311553c90a7d4ca7c27c4fb0e66113853644493e9332e76d72ae295b23646c91c7308e52eaa364836ba256e1fd574f89f2d46ba64226760f28325d6ed9498b5658cb9dcafb0e2ce9fa5d845c8c564cf54753))))
(br 140
(br 149
(k 7 11 0x169b38a316c975cd8f6f035e2efe1337f2d60c9dfd3395acad418d42acebdc3d96635105f519974b86498b3b6382da7c4ba2dae0a9acc94c9ade3629bb99835970f610a366c28dcf2659595c3daecf45163638812a498aa29902db1c5be4d3773b38d758ebf4d)
(br 154
(k 8 12 0x17117360ac363167b78b9b1d4dbf96756959060a2eb2a6dbdaf3b23a6bb2631c63831d525cd841c4d2b1b3e6cde05ba2c9fb1dc4b08b0d9c9fb1e6d065dc8eac658cb28c7b0c77af6f4bd0c18e87b1a3a18f635c94316a13e9b63dfd521295ea8c948ad27d3ac71462758eb909d63aa428d7ab2b645dd9f518629e427f023cae427d36a96391d6ca06e22bab8d9c5186bad4ee23b91458a34fdfd6218e4fa4c27d27632eb1d1672e53e2f44fa4d8e6cdfd834b)
(k 8 13 0x6545b5633d2624c5b24c69a0c56bb6557b8d0cb39675195a534a6dfcb8d5d3e24c306ae6c8995ab0daf4b013d2efe2ff3117b435682d5869914b38982bd6b88115a60dcc5a6b22de9bb9832481b8d5c28c994c59359c3cec5184ea8c8eb076f093b8d8cd61464d96d63cdd0c35daa304b5948d7304b2b26ea06b49a04bd14d54982d76281e4a9bcdc45c8c5bf95a24daf4d16a62a8b294c9652e227c31a6cc45165228cb8a6f5e2f8932e43ea8c51926bb9dc5fdf965146d797f2fdc70e81024f2ab7a684d89b49e56eec18ed2ecec7)))
(k 8 14 0xa0a62ad2a2b0ac79b1610b9d49650d9b5dc70a17ec28130a12ec2c19489b3245c599c2b65510c0a0571d4ac266c519b413647428b8a6d8babc2ca6825c575534ad1724fd86634b2e629a65dccb2967519552cb436cab4cfd86623045ff5351171a196150efe0cb324de1b29b23e1c629b2a8d2ecf41016eff870b3ae37fd4d2d36193652fea1b655a2cb87b0cc58f5306bdcd3e2c55a52d434d8a5a6ece2977f29652e8616b9d5e4a9a96c7bfd0454ee7516ccd4a28266ce59eab451719adfea21535bb1422daf5f0c75174eaf8b731d9e2be8b26c6766aa2d4426cb661c8fab6085905bdc444a670ec7191b8abe8b6cd9e820b8e1ea62c3abb3abf41266624c9b28bd65436421d47896570f6718bca86ce1eab5fb59a5039b252b950d9c3d96ff510c7bf93331d5f33f675cd36632b))))))
(br 153
(br 81
(k 8 12 0x14f5dc2a34bbfb1c5bd8f2b09fa59b24ec25d2a2de9752d8ed99a8bfb1ca0b6657012f26c95fb1898a5cbbd2d8e30c53d1da5af4b18955b452d7a77bba5c53d3e4b977a5adc5dd6f4ba96c79a8afd8c58d2eb731e571117a1debee513a2f53e17b7120d8f129a7afe1e49d4fd2cee5fca8d3cb0888e3e9e274a09067725288a7eaf4b5b9976bc1dcb0e9efe5344a5b2790be9dabd2d8e7b8abda42aa855e96ed9222262d93cdd4b0955b7895894a9aa0cacef5fcb8c727eaf630a7a7cc7abd452f0d)
(br 97
(k 8 12 0xc1aba7ca88bfd46e6d71730d9528895aa5dae05faba5cad1294992935e22b580b1c6c8254eb5909763a645fea2544c12fec7c0a844b84bdedae0ef7b63b66025dcb71ae990bbd45aed911d4b8a8dcdaebd29e32e995b96f6ba7c4f82024fdceff515086c98209f77a8dcdaec788cd46497a29ea8a5cc76c8a689bbfdcc63b66020a8a85365bdcd6f03be5d694bd3e232b1b2534a6d2e220974cb648891d445b2b5338831068513e3652ac70a54883674b735ab5cc18b54f8446e771dbd3c6c8775cd7c8882d4c7b9c445ab65ae29a50dcd113660377a885f5dc95b5c9593eb706bb9a561ad1217cb791d36c74e89597c2fddcb705aa5cc625e560b7732e6a5dfc2e77da5dbd3ed707f17d3635d7728a5ce9b6f4b84d91c5f35d7f11217d3777a5b1d830d)
(br 77
(k 8 13 0xb9869dc94bdc10d5add42d61b516882fec1abca5ee9f0c14f8b52028e96a772ba2fe8ed2d829f6894f1934b0d9a8a02649514184469e24e96d9098d2db3752771e770d15a894d2d829f86819dcc3392f4f95adc5fe566489d13531e0c95881297234d1826487928a2e8c1399456f7180888a442d34d5b8a952c04c9868bab64595b3352ba302a13666b0105cf4f7f09d3058a50dde6aaec445c8b53c9823383febf8e3275d1ac52880b7a134e9dc1b31d5b97eae0d95b97c3651198901326e677bbc36961530d10dbbb6ea509d26288dd4ee436eecf09655f2e1b31d40407580c3497572fadd2ec7)
(k 8 13 0x101052d7622bd0318eea95ec343d880b4f4d2f91da5880b450d21a2d428aa5a34d2f4688518885155435ee6aad461a2eb0dc7a0c4d63a5dd8f86d2ceeb705a4bfd2e52a9345061dcf7083b7a96d71d894bdc5e872a1a8960b5cb60bfd2e52f713a3b8cd0373cb4506b73d92908895294dfd6f9a860af61ad7d78794a488911b7997a7cd488911b98a6ca511182d7b785317a60b5c5e9deae0eb73075b4c4418369b7aaf29a7c352e9f1521753bb666a17fa58b4dfc775089f142bd2dcd62f4a56bcd46bd762216a5bd7412fa7b99736befe25d4b0d74c8a22dcd773bbcd6020a51a6d2145534d1b2bd2226b911173889dd6a6bd415cd526f2026bb1e09f29dff5e2bab98d166d7335dfc146027715252b5eef4b0c10a66b4faae295ae1b2bd3ba5e1ac7))))
(k 5 9 0x27e4a064a8e9f45157b3a7b4b2870d03bd7d620a358d157a17248d62a32e250e469fabc9652f7)))))
(br 128
(br 150
(br 98
(br 149
(k 8 13 0x535422874e36d0a5ba0c6da5c238b2a23974b85a89b4b85f970cf4d91d8f6f13fcb81751e9d46ddf407edb39888cfd4d9991d37974b854cf6cb0a6a059673169a09655a69b632d228662a6cccb2985b4965a68d4a6ccdbacfc276bb9f89fa9aa12d6c627e98d044a9b74d99e9c4c40e26d5292f69a085a8bbb4c467f8753d7ca08215374d04f4da544cd36d3953c391d6e0cf5ad4c1334ddcd434d63dfc1961cd4f11af85ab3c5a453cc70e29d8b9fd7e82165bfe1d352d65d75741a98b8e1d650994d56a64dd68a2c68704aead6e8314e41aea18dbca95414693531c6277e26b93bca9463d054373316cfd7e9b67)
(br 140
(k 8 15 0xaea934314352d8e50db7772ce297354853e6d8b3d149aae414e835ca5edb384da27c3c926c718ea1b6c4f98e4bdb6570d731d5f1b777a193597dd52f4d09363849b1d6216c9704fa6957d0d2d3e12f436db0454a4263d672a4c9b6cb3adec7a198f59cc78a3b3a92a92cf210439a6ca2ca7928536c7a5b3c2663a5155d9aa22316831573594bae8a94d54504ea4ab8e655d3e570cdd4a8b75a68aec7430797aecd42bea731a274de9a8ae264e1baa5f2e28d69bb9771f79763d368608b712be57eaf1d16e27c17f16c1c74e1d4d3692534474b99aa54384c9ac7a753b6caba7c297c72382e6229aa9aa1538b128d11384bec7aa8cf2969f02dbb921a5a6aa7106b70abc75352974d3c85f40b1c6d888b6c8e31c63b6ce6708f4b889f708450b5409d62233ca5dc66a52c9920cfba6dd42396a70b66cf3f)
(br 86
(k 8 12 0x992cf2928a59d5398a7ec90c9989672d45ad4d3f6794a294d9286b3ca45392ec936c3498851a1c29e8ab525d9e14e5f14b17d4f31031a6d4ecf1533a8989d5469764aa4243676484ed9367534a496564cfcda1b4cd52893608aba0d2e9f13e4786791b45364ce29247d5ca29b3674384d93ac93ed4e20c142d9b68319ce929b133d5aae8f0c246aa65f13349a9d2edb1322a65f1368700c59e8751854a7c5959e5f4dd2c51867a8c9894acb439bd4217c5b99e1b35352a6c5292958a8d2ec7)
(br 77
(br 99
(k 7 10 0x2666216e9960ad4294be38460a96fa215871b254d4cea11c2958227f9b4097d6e9738e19fc7b985b6afd350c294e14b96538697bb296a994bbbaaf732f8a5cd41026cdb531d494d29abb1cc21c26298674bb9d4efe5353f29a536cb432d2a6a7f570be518b991cfb25ce608eb2b3ce12dd4f2ea1)
(k 8 13 0x17f2a59e1b6a1131a9a7e5f4c973284b5608909336dd3427cdb468db50b042f96d2845fcbcfeae8732e2ab2fc385354aa90b7d372ecfa9864ca1678af40c3465d9e2fa5467aa67e2a6d904bcb96d61c23d5c27930888f5621b2c1529cc5894a2853b336da5c6d8a5c3486b6ebe2969d8aac473608e4cc8b85c9d7e7e21b3306399b6c39d4c1b74db9ad72f0b2ea7366a6a61cc64ccc5c686b6867932eab68b54ce8675afcff2e3262e2993acfcaacbf0e5f44a953a9242549a3111a5d4e1a6312a55597c9805a5412592a9d4cfc4bb6eeea7157a988319e979f8bbaae214429cf0f532ae1e5062154d4bcfe42266ab91c908b555e1b5319717d062926497d2f3f4a83dd5c10a4323a0d3eb7))
(br 185
(k 8 12 0x1715147094a2976716e5dd4d030d2a6a49322662f2b936d3465b066a2e54990a7c19ca74096a27cc34baa45084396c439cea6295761b41e69aa52d49749b1c238c729b772f977538a729aab8c12840fd0697d596c25d622ce8731c97529ccbba98aacd45a52f7138429d42524a4da493102a11a8a765d365edb059e76a55d9865345e533a6ae53e14e6329767196142a55dd4c29aa55d98695133a69724ed929f90836a94575574fccc306e34b29638577538682950f530e14faec4b8c125ee22d2a4a869a9363855d76c9d3404f674f8abd35775318e11c9f53ccdb653)
(k 7 10 0x223451072f1626d099a2b3c63b0420499a090d88cc45c945a6a1a2e4a5196c14f8d955c5da1ca6a5ea76da345a6ce29452db61a29db6fb13f36ebea993f506ea1cc9f242b90d74faa69a27cc71b258870a654edbaa8c11266d8f4609341b75fa2ca416e818698e6db66da264e11822c4937d0e67097c4fade9297))))))
(br 102
(br 159
(br 83
(k 8 14 0x18e8b1522667b6d92145890a2c1ed7258b6c8e1628d222c4a84b519d7c2cb5f64a9a2c4c95358e2beb54983db3c6487d474b01a477519d4c95493e515b627c2c30d56b251236d9e2d4ad52a0c51a665abec1536929b33516c62428b266dbaf87dd4c42961cd8b57dd8c2c32145847595b75fcb8b0a428b1759eac3530bcdc56590d2f0e25418c77518e149aa4908c999b6eee3241fac42b5853a91d5886352a2c0b1c184d1631b6ca68963aa4d8e97)
(k 8 13 0xc697cb9b216e648778ea5d8e8b077648de32e770eec9112b741883192589dd2ea30af428ce14c8313e6d91c5f4b8574cc458384beb14bb6d8e18e8b18e930c938502a33ba84097518974994c50a0c7d98e2fcb828cd66f0934f99c8e890a1516b7b39ab030e6364d14de18cb12952e8b12eb70752e2836485c4dec9638b8b252ea32f85b89763a2c59d3e9319b4188e87541d9e967d858d5764ccc834752ea33bab47d93e59c5154a49d7cfb3b852a4d8ecb))
(br 149
(k 7 10 0xa322cb72762fb2e5a43598651b3d8f6f053542dbcb94137242d345aa67a7064a970a14a4ba2cdbb4e1d4f5f0c9b6c5a54f873268e853c76c233cc9ba96cb499e83a295f14e470a72854b693266188351b3e8211a36d421b6a72d85ca1507730db53d7e9b67)
(br 134
(k 7 13 0x1293845ab2416b434f6527097218ec905964d7d4e325ae36c50c3aab5b6c918729386ee970c9af9c25853d948abce5792a76dca831e7b29aa831e53432ce63d2eca16acb0773852ea70557129ccf65270a86d2324196a92a6c9ca9d435c45a9d935f3870aa50a152814d4373888baa54256e34564b0429db614ec95185bd2e51e5caf96141d9c2b463a9db661dde86cf)
(br 144
(k 7 11 0x4bb2450b3d451425a4b2aaab946d3455d5f6497757c5dee6b0c76a230a35d4b732525cd569b33014f9364b5ebe0b4a2d4f5fb38c954efe12ec114aaf845b5d2f69ab8970cbb9a369b3b11d4a58e2ab291ae9de154a27cc306bb270a8b6085096753a8d9e18f671674985cd556745a7c4a542c31522cf6194a969b4b)
(k 8 13 0x50d4d33c14e499874bbb858b5eae9729a8e84a5927ddd45ac754a11d51d2d9f6719224cde7d8fba683b9426bd5d4d1620c6286a73adc59249ddd2e25cc930a65e0ce11f650d354a25ca167d4c70a8a608a51f69d20e9a38442aeea695a5dca2e9d4e97306e255c29d9e4f51919753431ec7773bab4bb824d8f77b1a9d2f71163678ad1f76152d9e8612a9712ea71f66093d1dc3bab4b9abe256eea74bdc6660ee9327c7d99ec705f9e8cf3b8bb97cbb8c7b78c7ab9dd5a9705bbb8b996ece5dc458c72da9411a6720cb6cfc38972d27f514c7b1a9ea6db)))))
(br 100
(br 86
(br 75
(k 8 13 0xc392f5254354f2f6f018cef6f21a2846b63d8f4e594a1a836354f2e5854b2c353c3cfc1d4695485087e5f1dd8f77050cbec7bb8434bf879fd5c274d92296a528ababf333a895cc46c81fa9ccf3bc352a1bc12b653498c5a931b281a70a6a66365869d55218cbe942cf19ea52dcb896e208434ef57999d58e9b21a5852b4844692a1f54ba16158212153d7e6218c993068f07ea5a9c1d412a13af8fd4e639de7e8b2ae5155f11f57d38a4d145254aa14c4aba3ce61dd3e50d3d0afcc72a950daa0995a48cf616c2a505515f989d6e3458692927e5dd7111a5c72b3fa198ca19452eea298f43143b8d5f2a514b6cff0e7527eb9ac25dd63a1b3ecadb)
(k 8 14 0x3babc35996a70ee639820e7536795398a6c15752a6cee162cb1628b266399169b53d7c4351e55d674f9314a403a97d1217d0a6b63b3c4c44a9ad4e255293b82d4610dbb9dc18e1a9f93fc3899c34869deeea72e217e6252929608795959ec74d88510dba9d45794f5f14560ca431f4e4feca3046154b29868cd174b10dc283aa8e7e0c3a5a3cce32f3f21a6793b5cc51d2e6206bcda8e7f670a54d8b2a532151ddcee30c0becf4a83685f678cf35d950aa30214c654c95295325f9f83ba643b85975f67296a9e1cbf7198a2d8e6f14e29e1a36eee48451c34db67933099dc61b4b292afa6616e53e1ea605c70bab3bd9ca2a9e976b1b60ef770dea5d9e1b43988b8a8c671461d55fabace7714598a1a1367522d5e59c6a6ca7534a9c2151217c1cceecf4dade7e83))
(br 90
(k 7 12 0x951870d10620d4b51d9c8695f9fd5c95975909110ee4692488df61a9703b9d536c70952d90d5c95e067752564ee7f115d83a95352cc19095386ddc9089586d7c57d2e5d875222444a2cc4eb5f9ecfd36a70294c1a5d5e422534b86b5c27f573b94e4ec53cac021d5d375f3b8624b75f53cfd5230e4aebea709fe16aab9945af9de1acb)
(br 134
(k 8 12 0x3036112f9fc44578c64c99e18c992c2cf2ad144fe22584b0aa4c0ad311a28cf14f3f27f11b29d463a7e0bb31132142afafa8214b88cc4285120c68b4db06e245a289f853ccd4b54e631118188d54156e25dc4bad33f171a5cc623753aa7425d865b8c715f9899e515825316e549dd4215f4dcfc2ca792a6ea6912b0ee2da6f2a7d19e165baa5e7f452ca0c72d8ef974aece26cc1afcc54e4f4c4d54958ba8891112713652e29d13f2a731889e572952e63382e74554d9cee1b419e24aaa64253552cb9936852ecaaade4f3115c8584531dd2e8b149948639d6662aab5877b0ca696c36b92b08b2e9b4b0aee678459b7125503bd9d32678579d460a2ebf310ee4584a4cf19ddd5f4da5d4e61d652641c430867dced311298c722cc33b9b495867a5cc74db0542a5)
(k 7 11 0x4c53f222556ea6582ab1130aaadd54f3f065d9cd7c28a92d3493eb048b4504765a14afa544b84dcff0e4cee60c190d448b1965384ad96a9a884d9132109fc854f2b4598ebe19677037b2d526397c5498f510896ba2d32186c71aea1d240d7b0e169721948c70a959ceecb04b9e58e5845d6da9d9ea5))))
(br 96
(br 90
(k 7 8 0x272a526430e87291695154a61c44273532dd362cf3561a549491e435356b839a9d2615723dcd4b4da7c4f894b5d2e4d529252a74987109adcd0ea5658434a31104edfd0e94a94544a12d87f23a6536c7)
(k 8 11 0x12a5389f177a5912c76b8d391c9f0d745ae6534ac238c722d4e9b52a5c5486be168a2e56d9a92b30a5311e9b0ce43b2c9ab5d4a8d1119a8b8cac544a695c452a655454a461949b9cd54a28b1117388933350c317251b9a541529b22ebe2c795256284ca9933e6a14f6126e52a54b9795b45c90b852da61460d0f69b9d1430b4b1ae9752ca46b9619985099469179a8ae5b20954cd84bcb6549a2cd51b0d1293a96252c18675a5cd4a28afd269a10e26d8f4b9aa954257c4fd2c4992907ebe2431d526966704a8cebe13e8ba5a1d1a05f63a949309098ea75293e8b0c6398b7c35875dc25aa6c72f9ab15f5747b6d2ead))
(k 8 14 0x28c51d5d52cb039d5d96db2d433d5215a8727ea1b3c13ea544b5d722cea9a94a988797cfc1b498a2d4ad710e9fb3d770d16e659350b74bdd572152b944457d8622c2392bb2c44639757297528555f71105cddd2f3512b6792e19eb988a545c8b95a45556f3f8893f152524b6ce5425cb3e6a8d8691d0b9bacd426662264b392e5dae59e952ea52ccf4c63a0d7133793283bb5c35ccb67c2a9465b3e6a09bba89588cc41dd974317261c7765d9e7e32c619dc5ca5cb795aa426539678c327ecf88c356a31c508bb31cbe3565f4b8a925d6e1965dd94b570cfc5ba3a594b2c34db70cc4485762ed2a32c43aedb613f43d9428cbe262633ba5d8ea504dcd4ee10d4d84ca1d77354a84ba6c5b88d43aeca35488f2ee770bbb3a1c50cee976d86d9364c89b52a8429652a6cee9763b3d5ad9)))))
(br 144
(br 140
(k 8 13 0x8d20467b4409646a7edaaeb046782937556cfeb219ec12af3f18259e7e8da6815b879d8afa5b3c56abac135a56eba56e7f751bf2bc3c9834fb98b79dd366ac50a13068aaa89729c62a8a2e6aa39d08c5214a1296cee84689395089de542960ee4a259cb995e658af50d14d22d75558851cec56885c4cf592cd14b67a7e234ba95ecf19a116a146b040e6678b536ab6b33fa2852d9e10e20d6f5b9cafa8d106585673688352d9ead9a8af2dc55ebf3f0b73c9a263b3e7a04eeae6d5c95740abc52d033f0b74d95ec10abcfebe2cf3ba592b2bca7a56136d19db06e6790cf5794b2935f9f94b0c331cdb27dcd82a12ea579579fa0e9ad5)
(br 100
(br 170
(k 7 10 0x157a2d2c23b6ba5cc46b971b491d98ccc356ca1452570b5f8e84da9f0d28a4a895c29573669f1dba8cd1970db0cfc2e7753089936931172974284ff1f9d17657997755a865d8416f1d0cf8edf56b7586845b1c116b94295f616693f0579426161a9417cc742cc5ab3d)
(k 8 13 0x3166244595f65509ae8514a1434fb888b9db542af5199a7e29f2b4fd9e94c74a48bad3e7a057e1f2a7533e7f0d0b3cff1abe8a7634abaea285b76d62853d9c53b5d9a36c2ae8b57857a17122a55aa135c429312633f3d95735c6696aa752b567a0af64d8a495444c552579313bb0c2bd4ebb2ce4fd0231551033a925b4794f6754b2c9f9ae5255314f3f98a2e3a30f3d53d2b4ccc3987b0aae165bda9361538c3abcc3a2c4b8af53d85574d9570b2d9ec2a765cfe1b5f1822b6626288b4a59a13fb2a2c428a956a84d70af4fcf62635f4ed4ad59e8abd65772ae4c6d7a72c29ea7e98d7ccf0a5458b5d24b4d5d0a55d5f298e828e62d92bc31d674586ccc70e365836b15b4fcee4fdb20b2cfd4f8757d846155f9e8b53144595f6594d5e1b4b))
(k 7 11 0x151bb9dc67a9c639773bb0c4a6ee9b06ad666294863ddc49cc63a47449b3457b567a0eea318e9b0ee59d0e3058e939adfc668b2b567a4a61a2b6a16757d13b60db66b390d59e8a5c38316535b57929354576530d05febbb599c75835727e33c8d4e66a27e818e8aecd44b931b984bcfe9f1d6289ec75296689915f394fc5f6729f9b427a9950b1c4c6e61e4baaaf3fa7a05ab55)))
(br 153
(br 125
(k 5 9 0x19b4d17613f545b6a766cf44a54964d8a2aab9a88bb32552177494c5b229d9b0d)
(br 100
(k 8 13 0x31c5ac88d7e622eb2b050a754edb088d7d3657c5555fc6e9d4e5bcfd8a4fc6391153b6d9b4518e2bedb31d3a5a8af2ee974acaa888a9ebf3f66cf494969098c454f5f959692829911153b26a884c55188a9d775f9fc7458e8a25f3faa8d3dad4126235531515837119a60ca69655c5dd9aa703a8f3970af6c94560b6d2e32f8105a9d41d4a397a2c454e9b0d94b9aec3af9730abd072a7517755e96045a2a742768ac5182d5288cd3adc44440634be5d5ecd538c086de5e229727b5732ec78cbd1622a74d8a2b65875f15e2e297ab83152f4f88ca6d30d)
(k 7 11 0x4f9b22c6db14db1cbc5b6bebdcfe8ac50a58697357e8a5ccb9dc4afcae9a5356d5567ecd2ae436be3452b0a75795762883295a30db48b9b1486d7e622f257e1b114c56d9f8c131c5297730cbb8994a58e9b60cd4b4a6aa089fb59575dcbae9d324444fd5e5229cc7a6cc3afc3696315352e6abb1c4bd1d4a6d2354d99fc36aab5)))
(br 156
(k 8 12 0xa684fe9ac795858d3c31e8b2b07963aab0d94b346abec256222ae4fd5d2f27ddd47de1622950973867f55a692ba28678fba69b60df2f63d249da7a1f74955e9b3f083a6cac2dcb9468cf5694d2db3f4e8aa93bb6cfd4d172688a163b3cf20db50d3c56f0e5b1162dac750d2d83356ac649593f4ae7a0b2aecf427a4ed4c539433f98a3355232d16a91118758d3f4494ad50cb2954fabca44c8a514acd2fac194d2c33c9fa6e22658294eb959783332c52ab75794856d8f2f2ae3aaab2966d061a33c95b6453db35514a2b2ada6cacab69360d2c2b59e4a9aa33da258c4ef1b5b15b4fdb425d6f5d60c666ab5)
(br 140
(k 8 13 0xd90b3cec7dd5d9b4d05aa9cc729b5715bcaa9b892b63eeaead14dab95b88a5d9b3d0b757c508db62a5e226a8c9292d519b411ab615368b2b1756784a9a2cf6c8ad2848f222a716e4fa6ccb608972ce9f0a1d6702ba8baa8b5959f3aad0814f8b15686db64bc8c1a7f0256e234546e3412fafa2d34c7987659b35d62867b446d98ec4b044e98e2d55b451814e9812eab0d155ab6b65ab352ea18e972bf454e8972b56a067dd686b568868ad5aa2ae5f2ae53997552be65aaf436685ade45be3c47b2c5c93aaeabe12eb715acfa0b643065bb155da4d34c5ace164b398553a1429ef2576ce956688f1f56a565aa097a6b34d91525bab225e9b6962c46560decb18333eba29e971e6e2d92c6c799608fb394ba1ab45cb55b3750b5ba967516c602d7434bb3dd69e316aa1a2b5aec466b1d)
(br 125
(k 5 7 0x56d3429d9b3d0975294166843aedb30d064996a90baa1f0e15a77bbb661b31)
(br 100
(k 8 11 0xb2c353d1699ed7c56ada30eb3d859a19ab2c4465d161b411839e850cec59e76c512f0da084fa6ccd3541b3454cc344bcf6ab2f0dbb689b2eadb5055a5b4b696db4abf4516b3d6a84d9aa56e2256d65ba8142974db14acad59f6908bb4945ca9690a74dd162216a6c8a7659d44454e8bbad7e1b31053d46be2cf5130e2d73a6759f69a08cf1511a951d38b3e6d9f4104599b79a098759ea35fba9832ea9512a4454e972ee2237767d2c55f0e67da455d2a306baa5e8a11666a9f4665ca89962d54588a9f0f5f9e95169d5550459ed2a1951bab3c152b39176988854d44b49b28bbad7e631d)
(k 8 12 0x4dcc59e21db22f32b167569632f2c3d9e572fa2b14214bdb1e9a2573b1064bd365ecd01d6ead509bafc461a1b3754466a61d65087b38a998b64596ce0eed9bbd0c5d551a79a959e620d1549315cdd67b118e888d3c638b966cf427c62b1e23310e65d8d53370a9ecbeaa5b5114ac2b72a59e772f054cee5ecd19a5166232b69344cd97c3459eea6c8d91b256f4e872665f351962ced16c868d9d310d131453ce94f5755fc39754acae22abc7682b5))))))))
(br 114
(br 100
(br 104
(k 6 8 0x12311194a42a71398a9213e9219e854f0f3957d4b86abc4e64621a552065248c4f6be142691fe249e9159ddce42bb)
(k 8 12 0x5a6e32d0912c32d4ba462c491d452b1d0b5cf6462c53d2565b15142081a19694bcb6e26153d2ee58c8e2a584b4aa299146bd8ece4c39694b94a25b710b8d0e5a972961a29e2ee7787143cb857d4743c28854e69e538aca44cab61b55b4ba2a5253d9193b48d3e5d4b12aa556be528634bd854e13d4ecdf73205764b50d1068aa464b523e59ac554564b50d2aa041430dac89d8a19fd865a975184ba14b3cb44f6ae13f1fa555ba492307f3f969dd87210a19693f284b8cb62a59d572c63a14f2becf29f3fa2ccc13fa2e0461034a8e769f9852a76d5568b6944cb62227e9727caf0afcee2a5153d9183f2be7d17c418bdbaa04c39faec48cd64fcbe257552931d2d30d28a8ecf4a2264852774f246a2caeb228ab4c445270a992d6b284cd17133d2ff2b96a8e42c5))
(br 145
(k 8 11 0x50d26af154941dd460a5bbd4506508974f63a0c358da4a355e4ab913e26ab1a882b37f50abd490a158d5e724d46ad242c6af39176176d5a48bb176bbd5e72838ab44588a1e154920d722bd49688abb0c4895761976bd0aba7d5ac10eeb12ae588a4af757618a322d7ab929250eaed192ca4525822f44f6feaf8a4d4d39abaed4209f97d46b10298beb1132bd51a858a0d64b84c8ea83285aaa311e0266f26937b5506bb0379de5a35c1a6be9f9dd2e57c2ee5bc5cfd5741b0d72129ab95e930a12f2d5418b16baeda321)
(k 8 12 0x2e415a7922542142a55cc849d92562c4414dbc9a333889110d127eae88c36534b19e161a8c34b16b8971498e89b0f6b2264715a92ec51596785dd4c5dda5ae163694fc578be31eb14db3d8aa190850d545dc342ae9f61ccc498895dcec548a5b0ee60b534ac4b3a4aa913f3d99e994d8a32c452cb3cfd864fd62b5276a9a7e971462d29f27ecf4da8512c58886b867efab286aa36ac5422ed251a5c143c2a96a252c2dec3c283bb0e1b434bca45294d27e892e6409ae5353f61a956a17aa3276a9b5cc34bc85732d)))
(br 112
(br 144
(br 134
(k 8 13 0x13f5cd54a7afead04aa6cad67ddca0941a78a098596b04a6aee962a4ad2ee7e4fcbd27ead3b896d2c5d54daacfd0f6706ca5acfbb94fc38a7a7ca6a9ec38a9a972dbbab6e21b2bd19eb9aaa5c25d5a13f2155a93658a6a46875c452d7b5527ea589b3bb254624660ab4a52463f94d48ee2875dd5c4fd1e222a4dd4b227f114da9618a9b17513fadc467a4db24a9a964fcafcf6ea92ab71a44499a6d4b59c4467a998bd2b65b77b88adcfc2f5119fe1c204ade14ad9fd9c52e7a2567f77aaa9c12d2c97b42d06ae1775be9b310499977fc6862b055142d04c6849af4bab0ea72eeef3da98932f42e5164f452cb577570a5989310caa5968bd0c560cb53f7fa58b7a7c3193e2aea8a5c3cd34afcc57a3466327d82931a227aee66d7)
(br 146
(k 7 11 0x1af77172a49a9526af4d2a229377bd97735edec3cc4adaf6abd04262a54d95756ce42e254592a712ed7bb95b0c9538976bddf0e024d7a976bea54dabcf40ee6da9eee5dcd7b783b9af51af98f182dbabccc64832516a7c38baab41828b4f99c1478b5694161ee2a7b38568eecbab96f29c5bf269f0c696d72304c95697a8b15a27d8a2c57a93126c9b2daf3b)
(br 150
(k 8 12 0x5eae46db14334bd538db2f5722f429e7edb629d42a73f6294e2e252d0e276731716096b4b33b16ce9f19e5e8439674fd4e8114b4fece9f62aec17fa59ed3e54d4b0b5b9ceca58ea6156d9ddbc10b4da5d9d8a4f4abc649ea320a9ddcfb3d4642fb72329e92c65c5ddce6254d75313579e93b8c9957ad70a9a9cb6d9d710cfb3d56962b33b2da566ab3f04fcc2d9c6aaa2a67b53ba93109de1662aab5d3f1539893f54eab770d22a7552086952f2767a68a6cec6789f62d2c19f4bb3a1c54ca916d2aa65a5a2d7616da5aa68b4fb5efe14a611174b333b71678c82f5b2c5b6dc42cf4d8c8a5306db7f0a51b33fb28d4e6519a6d56aead)
(k 7 12 0x27f551322af3f8cab53902b4eea3ab92e5443262377272658c988cfd4e12a44de4aac64bb8bab2519b88324f2a50a764dd71a3237530f29466aa7d119b8929466aa22d572eaa88bc9e54b45dddae9314e2ef756b912325295955aa95e8a9d5c8899c8c84ca32971695f55652194f25dd4f33dd43254e352c905e9954f71c491932cbd56888dc45ea23554bcfd8b3d))))
(br 134
(br 150
(k 8 14 0x29c4f54ec514e50f0ab90a76144b8cf53a6c29d12204a74d9d5735517258d8a0c1b1cfd4e146216d2c50fe316d21fd4ec1b3a7c1059a608cd4c8c6d958954867dc4678a1b3ceb6517a6599f55355b20d9bbd0c4fd2c61cd56cd4e621834b0d9bbacf4394861e7ecb27a9fb16b212f970a7cfd9c3354613254a4d9757a0ab4524da4bd3fb4897cfdb208f60a47531828b11f3fab9532b22c38da9cfc1136929323a9811c5fc5e1e7f5707f4bc5065e89b499e56430cbe7f674387f12f9fa8c9fccd4ebb31eab96912f570bbabd041b3615dcb9da6de2ec97abd265e0fe5a4c6e16af41157b997767d57b0d2412f77abcf6a6505290abd4d2f771125697a3657731129116b39ff1a50549ab9b2c1a589894b2936f49a7e66d7)
(k 8 12 0x24c870ad51a5c504b1ead9630702304b496148dde92a710e61c568912b52e324ee95519775728255d415242c367a4e6d76334b0ab6b3aaf41182595b349648a0b34d9aacbc12e4b195b21b38d1463071aa75d8d92d2a764cc4b195a09292b053e0cd306c2254c1b1cfc6484acfd9a60d7c9f8db0c988cfebf9753854a6c67a5cae99252ee220ec6324ee2a2cd6d866a62a4b2460aee7ea7bb8b93043244ad55639fa8c21e7ebbab8bfade9f0a695f98d457a2f663149536de9f60a4c5fd0e5bd2627aedaf33))
(k 8 14 0xbb68b54312a72ab9317628f175714f5b9e864d7d5d2aad598cfc48a7217adb066b456a4c57b5d1515357b4916a668cdbe8b1a5464d4f71afcfe7a0a9b0a7ad70aeddd53491495393edb92cccc2a7a5853d5d8b3b153e27a6ca527d14e4cc96890312d7bbcf531549575c9b35305ad9d3e29d773f5e809b5acfceb550a71859fd9d8a9f13d5ace5b72d02eeaf4d6a9b62e34d1672d69b4314d27b314198b4b1ae2af99a6855d4b25b5d8349058d0656dc6ee58ece2cf6f304a4ae29797b6e5a176d915548cad13b3966d34354bd5a853af456d4f2f668d12aed59ccf4629595aa72314d910e4b94eb556971146ad142478b3d350e53aed7a097b1e5c2d582189b48f4c69464ed4d5add58b674fcb67f19)))
(br 134
(br 104
(br 145
(k 8 13 0x2eccf2871d0b6b07022943f2ae959926b14d5aa06d218d52d86bb410bdcd94d959570d932d953514db2a6a8d2ae33bb5a6ad63b5117aa1a7e107619a85096b4f157bf96964d0e5250ca130e63d946484fdfe87570915095e2bf0abb25250d325a992cb102077c78d6d8eff57948815941a4c1bfd5d6e2ae832d54a93a0c544f84f96d0e30e9f96d4e14b183574fdfc2bebe1b2b5ce9831d16e2f6a2d74989f27e52c746ccacbf8c795a8461d4e2a62153f7f0ea6a86952c742c256d0b65c3cad6e83029d5ed5c0813f53e1e564ff1b610bd5bdfeca506aec9458abd4439959569b33f304abb5d7721)
(br 100
(br 180
(k 8 11 0x4bcc3ab64453229ebe26d9e32c6789bafc456b311314bd3628297abc98c456b330999798519eafd0e4a0cec2d04cd8695729d35903439494150d5398c5440a963542ed3b57508accc52f0dac796ab716ea5d5d5e55d4b16b891aa6b0b8dde97318886f0a996d4f8765ce426cea579411115ad2c2bd8a5ae2432a9b3a99b4ad33731f8ba9d4bac942bf3d8ab542bd36c53593f16acb153c38b0caebe15bacacb3f5babe6321)
(k 8 11 0x15733c55e529f8cb2bd9eb50c3d5caa56a944a6b69f8c71bcb3a0c566a6a7e1d9f2127ea78af15e25c297327ea7e6cce2ae83a1c549884dcc67e4cc2be83291363029b57cc62a13f34abc27e8b05ec232c4594265e044fd17112ca9c579579f87727e95a9eb608b5867e4fd96a7c3a6e435f2be2be5ecc67e4745a98526cad52ca414f875786adc62222d7b319c9872233f2aeaf2ec4fd316a931222636ca5552a2e434b))
(br 90
(k 8 13 0x874a46b9154a7366f182998818adccab93307953a4cf68314221d294d8caa1c23d34ab97f11e9b33b9911272af176444873f1119f91a4d49bd3a1c4490a5cd374d4a506b72ae4fd1d2f339888b3c4463dcc3bd5c8ecc5262572123a1d4a795cfc61ebb3965a945fd3f59c9f93fc392b2233fafa9d96cf2a6a780d333b1d7c33e724be2b8753856b2ece24c5a687291277315e56d7c9ca4299a1eaedb1b2888755087b4f830e8753c45aa0a743a257a44443a678d15e2e6226c93115f4d908aea631110ed99fc74306ae4cd752226ca344ff0e4fc3b27d06755b93122287535aa4453152ce536052a1cbdc68b3dd4b3d0e3b3131a27c7713e53bf95715794dde3b3306cca7bbacf4d55e3a16e6956ca889f6094c77bfc84536622feb694f2ea3b9077fadadcada7ea7d38a504c53711a68c136652b714ebdbb8c1abce5274b)
(k 8 12 0xb4d8d31089d282a5376962969b2cac6359a24c5b4bfdcd269ab049a89f62aa6d24d4528a94289d15285a6d96a33324ac682beb68929416ee624e96c114db9aec20d9e2cb2952ab6fe2a28d252ad0c12a4a8d651b2516733c41ae6b74d9b6c5132948223894d954adcda96572125e99933b884c98a52a7c4eaeed22ca65e6c2decaaba4cb18246caad0de41a7eff4394c549f9826794f1292526d2751b6908dc0aaf5b928ab8b755d06ad3362a18e27f9bc3b2c3a9131129649d5d4b39))))
(br 108
(br 100
(br 107
(k 6 9 0x6f4aca9077a594b4794b4b83bc8c0754acb4ee975485a952775bb0c1453b92a975492d1821be634b24217cee2af53319571dc909d51525a5d5a2729d066a2532830c196d2d6e8b)
(br 101
(k 6 8 0x12932a3c9895fa195f9fa6c8aa475704ac867e31ab098cb0abe4612ab512a5696a9bbb89528ab512a5cd5f569154c56a9b04ccfcdeafa8ece77)
(br 86
(br 81
(k 7 11 0x4545c5292fc8caf81bd42526435f8a8690d25515c4498e4626c9fd7c196634b131a598c27f5f8a9bece772628a99e33eaa0952fcc6960d27707eb1931a5961a1943ab890af67e5f91b1c2fac23345f0ee490ee3d17555e42310951d4cd38854af4abd7e429890e7e4fc1d6eb21454f24c44868a136759892115fb8cc4d39d0d64d91e4ac5ecfcc72f92cb89420eb6190b365a97)
(br 77
(k 7 12 0x5085ba0c6f90c54b396e63b3c4e4b8c84ea284b899f21258485b636d16999d69e9713133cee1dcde2dc2859e0eb7759e627741808a69318acddca994354edf313adc43eca49f91e073cbdbc9fa67773bb3d2f2d26254e5a5d44cdb7152cecf3b86304b087973bb3c22e624c6425242627545d0e5a5154f99b6d2f5f00f2513badc1e4ee254bec7989820eab712a3a8753bb1d2f4b)
(k 8 11 0x6f12d33d9caf94f399214b4d6c3955083a98989de872dbb87317ca29432f863086733bcb58e970ee157319dc4795f55cee6b4babc4fd15133233b875197379dd2e0aca64bf3f2569f9394feae48437897d73ba5c9f89f97f0e11b454acb19dd2f2d11212d2e1dc973e8652544c6d761171a2e14bf4b121067a11f4ee22a2592a2b298e568a9927ed0961c3a34bf236392325c1d52e0eb2d91d8410d065fe4619435abe973127e4b897aa93125e96057a5dfcab899398fa7791c856e8b)))
(k 6 10 0xa7aeca7a8c26ca96192f4fc26e7f2d5d99c28b11102af4d93f53d8727f97136a92bd86256631d42bf3f4daa4bd51a5c20d42618509454ca0c52d06c30b8cb6a65c4d51153ca66d29b408a5a8d7ab7))))
(br 145
(br 144
(k 8 13 0x6bb0c4488162863aec8b56adc16eada794b314a8ad6620cf5aae4a7945aaab456d5e7f1d0b7418b795841d16e24c53f8e895a2c8ea5c4fd2b42a0d724fca28a234d94145aadd67f1d2ae61d0e17d4f24cb89321dca28b5ba0c2dc995c516171b5cb4584d33f51a5d5a2ecb08157cfa975396ab526972eab09735865a836baf44c5068e8b795828eae7714646942b75c8ab857eb37fa5cb45fe973118e24d6e31cb7b0aaf3f56b54568aaab6c235c2aa8d116835eab69329)
(k 8 13 0x2c34550ca7a862e4a7a845fdb550ab702b880c2755155a8d14556a86c3351aaaa96353e6b49163b097b58d5f53c4685555a5c9f57b57a48b92aa63eae1dcb0a0c586aa8dbaab687290aca62895d945958224b8aa277aaa0cbb4ad7265852daa30d84a58b8dfd619aa84586961c4c133c5c516b7a1ca45e845d8c5e986c22f5822b2d550d242dcb28289dc5fb8a5d7a16f7f6acc55a099a9aa4932969a94b94b0c14b3bd7d2e5d446d5ca9a1c266a6835d951054adea6832c254d5a4ea5d26bd6bcb4b0857d5ab0e86fa12250ab5aa2b5812bec1183578e9352560bd60f0f7555e9f1d32ea247420d6e284eed5314cb0cf26445b554211acf19e990ee22d422dd06d5b0ab6b33f))
(br 150
(br 80
(k 7 12 0x9b4ac2257695b14639316d87567ab45b9a1272b09619f96795d659e21c43972cf4094b4bca1ce45655b61544ea314a499533eb2266a1b3ee2076c3b3c67a0c67a5ec2ad4ccd4046d0d73394dac208da1b3d5b292562e67719e262759ca6d2b5c826672cd11231e2a28d9f59012e86fa2a7a1b2889146cfac8b7296c7b8cc55ad5)
(br 75
(k 8 11 0xcd88a8a9fcac33d364d45e966560ef292ee5b93f67c44478953baf506b901d4eedb6387554d9e19a30d84c19a8a1b3c30686db948117298a9f5450be4994545b043e9725c68b2127252c1df2ebbd4c039309df2f5fb88959759fd15532ee63d0ecb315eab4a8a8aaf9315dea6145b8cc456935a9dde962624c582ad43832aa498ab4c64c4328ee9d08b54cfa54e62ad499770a91dea2526dec70892e4d2aa5164c454ddd8f4b0c7b9cbc51666afcad86d7)
(k 8 12 0x2524ca22bb1865bcac2ae754d99e59d862ce59ebea31313aa6daa136db03ba8c4e6629b3ab550eb912b889392232b3b8c3b3d0ecb1292b267b56421674ae5413214ca395ae93f1134bacb5662ad2228a898a656e4cc60d2c60a632b61b5c16e9928ac5888ac8be30ab4aaa565e92b2b44acdaabae5ab21057eb32b6285e537552b2afcad73119f8253912bfa1ac8bd30ab62a17767135206721ab554ae42b91332b2566eb3f90ab59e2a7870a9b14ce19e6b2b28a12b3565838a6d72bb1294e89a91d32d726a94ab5828d)))
(k 7 12 0x67abf3f13f255864fc9fe4d37771461ec8aa6db7572b626e7e26db667a1c20d8761a5c6a89cb56b294899a7f1d4a43899ed590ab44a62a23c4ad3fb39dc4ff0e8767b2c0a8abf7b4bcad3361b5c088e6d366d2531d5b8b3a8c4c5464fd76871299c88ecfece4bb0d724c459e626d2627727e1953aa528336890a62933badd5a4cc4c88ea257b311513bb0daf4b))))
(br 106
(br 100
(br 98
(k 6 7 0x2633f092d7d23a4c54b894252d3f16952aa622146af9b429ebea998cb45295f9f93d2af3f5089912b36a8c538d7af85b4caa65a57c36a2b7156d5f21)
(k 8 13 0x7518d1ea32bc16b2d6187526c968899fd7c96d2d461ac4c8368f7213aabc968813a92335a8eae1167512d5a8455364c9ac7545b0eee771120838aa6c459230ee4aa0d479511224663713aadc1dd461451657c6d1153ba46922e34b19a22ca54fe435f8895f1b44c93d52c9baf9ed5e2869fd7c8927f2b0c213244a8cee45cf4988979dd6a9b96a9c0f28117144a862a0518db952d7031518e2ca492be28ee381369595a853cf4b29d5532d98844a04af28422d8e584b528d5741cb49893128532b8d2e7227b23454348106519e9a65a171247873187f5f57a9c53e7e4c53f2622cb5f9f9a65a146612a542157afc545849fe66ca57eb2b89b55e7590ab41d56e52d5f03ad2cb72d25a18e7311538456ea7722499c4454932265120b52a697313acb586d7))
(br 145
(k 7 13 0x2d2257694196ab90a7165ac81dc86935a95706928a9c2f67a564eab741ab45d816f5321b0f3d14bc794b2eea72d41b5d522ec51a9c1d546770154d6bd1d56e4ad4e29ab7618a75da3418745dac2bd2bc3dd54e30ea317a23aaa90cea8b5b9ae2ab3faba0d724fc458a74ccf414e63a8d8b2b0cf2671263692534cfacab54321)
(k 8 13 0x20702af302aba8427ea12b6af5cc8415e9fc843198640ce5731106bb042b63b3f9884d56b4391d13d88cc72a55e9ab99c81dc6d3a8aac44afbc89f9dca59eae6434b2d22ecd7608cf30410f7f5d89fd64368813cd96aa2b33f95ae6425a460b5caf98230c2f32195a067eb9888a913d0ea8988aec19e559eab2ad0ee6093f27f79132becf6425e57d2865e5891ae95df67b5f139b4d4c61d0e4ad4e52c54aedaf59988cf35cbb0d72ec9b7910267959989d44feb24feaa8915f2637554833eee8335c9fae652e62753bcf622b95a93d2d216767cfeb24c6a72b10617aa92ca519894a13631d466f079408ee8367ab40f233e43554188a94b50d553aa6c14f53c3931a5826ea7870f74b3a8bec549f9eca533d073d9c93d4fc5667f112a69ece433eb24f6a73195ae5432d)))
(br 100
(br 107
(k 6 7 0x296b72429713d27b4b9092f55c94a3b4b9caf4a086b9cc44888a7256a5a5cb62ef5314a60d2e422c6974aca0921bbd2d8f2d)
(br 86
(k 8 11 0x51dc44b89f618a714ea9965a2b3ca294567dc54721296638ea29ebe18ea367d044f848696c7459152bf3f5188adc48111540ca433ec257d1533d022c33f454e3411b652c6268b8552897678beacb619fc865a771462a84ba8ebe4c915294aa851b29551228d9e14663cb67222aa30c744a6431d46cfa08830cf2aa5c63906c307727e420748a8e4309558e8b22a40a8e52a116e5052e28323056e432345adefe044a7d6f7f4192122c44916b70c62968920d46264909d517573b8830c6db0c61c5213aa2d4eaf)
(k 7 13 0x22ab99dc4e6b64a62a9f0992242da0d9e5062aa7040d0e2a157a1c542658f2da093f8889f25ca5a9c409421d5771bd4baba226d16e53a4428289c494b358379dd2ec79c9574b51122a094d2cab57aace4a0c96428b14b578c79685acb52e18f4109996c864609796cf459623212a7392be2252b96d067e1814be8644a9f2929f2104595f43c695763d062aa3)))
(br 90
(k 7 11 0x1552a32d4744c99f4102872b419c8ad4f65a27c4f98e53b6d7329052b3c5699699a08994e457efaad9492d27e4fe471d1ae1dcd7dc8ad24e9632d8f415486d99596a644f8a76dca457c75732117225ca5af895a720cec5b4a5ca518b3f4c8992a4b96789727b3f2e69620c6bddc4ba9c5299e35c239112e7113d95875659ae990ce62a8467ae65b11)
(k 8 13 0x13d2ca6bd8453d7a2b53d96ae44f94e14eaf24d5a2c32d6b82572dbfadc30ea5dfc506fea7d5d6e8b5cc849f9572e6520ad35d275715a14babb05aea917a55541abae6424acd70d7a08ad24215a93b0b5e524ac1c45eaca6549b5e22a9094a955a2af210afa9c895e96c4588aa257a2b42157a894fa4daec1089132d74f911224c72aa9ec857a2ae6b256a70c64f9dd46b996a5c27c4fae6862f42be7b2990833d155eae4448b95ec844fd3e3053f9589f4ad8a5cc9f99f3d19e9fcad7311172aa8b99c865e869eb1491a7acb4f965123a5c84296c2c156ca65a224b9126409862254b5f1021525ccae22cf095da58a256c50c5456e2ad90853cad820ee22c4641a7d729922a9ca7a958910a5d5cc7bf8a9b1a7c31e432b62896d94528ce33d2ec1157aa97f0694f94b57b2c855a18a25d02315329f5cca682a1))))))
(br 108
(br 138
(br 104
(k 8 13 0x525312629ae042439152d942af7194971989619a93126a3b99ea5b2e741553158843872199dccf5854b8d18e5782b4d76158b34262855d86ba94ba35c5bce59a1941d73a62a6cab989306ce5ba4e3a23a690a15b9d55ab52ae5d83badc9cde5264e5292e24a6ca07dc695f715969213952d945892952e36c2ad058b1d1631d26cd5086ad3fa1adc18b3f0ac5de7f635ba4c35d7a4fc1337962943535baed07230286a7b3c24c22ca34341add5a759a94333c22d06b7948ae931b8a6aad16d9c939669351394c4daa4931afdc55aa10d7aead56226aad2549316e2dd5e8307749ad57b19)
(br 107
(k 8 12 0x2e29dcb4589872314a0ef33619263253b2aeafc8d2a32464c6517210a4aaa4d65a2435f183498cab52e031b055a2623b93545ab65a116ad8ca5d2604aa5e5a7703ba5e46a526230632b5618b148c2355b192d576bd08cb044389549cb5622c44595ac1127235289dab59212a2c32d52b0c989498c9922932d52a2d2e1273b18649b045d926163599a8872af29a4cb450d3b2932930f415281bd5b3b64a2d42c7)
(br 98
(k 8 11 0x99157618c391c745b986c91235b8b7bf88715e9fa0d23abaec5d88d64821d76a59aa54175b8ab662041adee3490ad27e835b91d146ad4bc86462dc4c52e48491d269ea36488311a5789159d46870a39189acfd06b72f611ab730c56b12c2a8e7e978caf42b5921921cd5a0df931cd6a9b096dd6a697aecce52541137190bb0869bb3ad50e286b502f9cd5a1937d5aa6d2edb1761bd5a2af1d32cc1918ad3065a4648cd54c10a32fab40735296e9b0a4b0536470b711aa54d9465f96c752e27e8d27e1369996aec4d92326daa2835552ab542c7)
(br 92
(br 140
(k 7 10 0x2728d2b50eb117658672cf075a08cf19a759c88d12b575d8b11aa58a2d5b2108b6688d5d8679628d56b1c13946d053531e7e57c83a1b6c4a6c21c52222c53cee91a8d5a2bc57a4448d16ad4689d88f45ab52e2aa412b42de6aaf0772c6b74589ad3ece48d359fa8d06bd)
(k 8 12 0x2045789fe1d6743b6c4a8aca571a66861672aac84b385291b7d11d2b5376743b6d6b41292292cfa08b10ea272b143e0c14353c39634bb3ec2292554ad252589654d50339b085955a9cd4c9ca3a1ccfe62975e89b03a91d368715e16361504ee1619aa92c143a35b64e43ba9437ab4238b69b1291d672272a55da841dd461364701ea8e72778e95a9763cb40cfbce1d0e2bf1d19a283552ae564b1b0ce6fa950b0ce54214b1dbc80ea779fddcba8c2a567f57aaa2e4205114c6b56adcc30ee29e532fa77518358eead45a5c4e42056f49c084feef559085dca1d5ea61a4aaa6a819fa8c4b8a1aaa7513f4d673795ba2ec2835e836e8ed0c2555b55459dc5188e5f4a322cee9708e3ba858f23))
(k 7 9 0x2a6a799c46ab49f8a7a7f55a0d9c23ae62648791d5c918a991aa14381bd5b2db3cd49c86f568b121e322943ba6caf6489b2cea19554c4555332fb99dc4c4de23a1d6adb1554a8589bd5a10ead08728d5ab1918a193f4a6aab18c93b0be498ad43cfc24d2a0e633a1d5b2d17f4989187396ce4a0a46ad43a9542c7)))))
(br 140
(br 150
(br 98
(k 7 11 0xa131d11145889430a35eb1cdbbba5c2e5aa324d5508a29ab5f2e357908b4de4b4963a2d9c36d3665825d6ec706557af51210e4bb6d6b5588cfcb28db16554b240c44bdad4620efebd569a1296aadc49fa86a5a0cc96a85c6ee32697afcfc9fd2e233108ea6d8e26c4aaedaa524c1abf3f50db6c1)
(k 8 13 0x144b13e9947512e5889a8eab7459b6cd11a0833aa2d6e47490cd59e2733555562ad23a59488d56626788915a61b3d1a2a2a1a9731171c291d11371aa89cd566b3f4188f1434c6ca27277aa9944592b1173f41a552ebd27e1d4a59a4678a39fa0c57e7f570d252e7229628e7f3119ea141ddcee2434b04dd548f3f0b0aab5f61e7f5714b36d362254609e8f27e835dd9d0e1212b51a50d2c9599e9895517a54c74c3cd67e835bb541d4875499e106776185555f9fa1db6b527e6d9430ae9bc5ad7d533fbb93fab856ac58ecb15a3340ea9764ab656095ad58622eee970b595cc55230cb112ecd28a58ab58e29677296c70ee4d58e9326a8b0975a911135a5a368ac12aaa1971a5857d2e8b95cc57ad7))
(br 159
(br 142
(k 8 13 0xcf37abe24e4615fa1c8eae7736c43b1caa8b7ba89a84bdd56acf12e19a7541adc479692d35f98b555211b7521417bbad9e96aacd58e2ab8731db6052e72836a8a1d8cc6a734f9adc551171a1812ed8a16862162371a8d557ab90915e98e12e56903711b6c19a8b88bd51d76622f42fb1eae5542d395b38bdaf8bd5a6ab3109b29ea96d85169e8329e975ecd622c515a1369d678ad5b89d15b752474316e4e8a1a62755689d5ea0c10e13b4b67dd6ce19f750cb5da1a366a0874db6c21d36b76289b136770372f5264dadc2cf31af8aeaeb31a08aeac6b709b6099f679aa1d6ad1)
(k 8 13 0x909114877a7d0bd88cc4106bd10646d9c918a35eddcee09e2435f41d9c6de1d0e2e28348451af56eb90d55f45f511988d590d7c95cec0a956b24636428dbaa234162d1424d8e2aaa7a1d6a2746dab4aa8458a6fa0954dd9c8f5d8c3a1cb756b5431cb7b398333d71a1841a3456ac45b9d6aacd332163bed0e722b45195a972ce614cf149434e4cfcaa0ee22725106d41b5422d1a116ad4b98533d062911a116975694341e56aabd5c8b74ec2b56e870875d8b79cb3c286935bb3424d674396ebd6884eeeb67093bad6c48d7b5d167a7aba0b756d9d4f195bad7736bb17a1d46697a850cd2f497a7c45222f46128d5b710bb638876bc8325db61953a90e9312643b1d6e50c41a8b115ed8c6373a11f022ef7118f81a186da449d05d91f1abd88d558b35))
(k 8 14 0x95b5448c875a94f04bceccf66a8416f2369c5bb065eddec62dc31d3acf25f0f5516e6385c6eb233045ea5eef435c8cd09b5bad46796f5de4743091ac59aa168854ad411763a188ba594b08349d8e462b4b525d82bd6bcd4bc8d75e6ae4c53528a479356bd26962c6dbb44c735c2e58e0bd45a5daf6f2ca6d92e58e6a2f53535693771822ef495c64757a193532c4d4b567b469f1d02af2357ce42f697315c857982ab860b5457d83410c95191aadbab168a4e555045ab6b73b0c7c39ae0d75ee1cc1bb9870b791a2c5babc2f6dac1bfd2cb097630f712475510691dfcb38db62dd55a30f5b2eacf14b5b92ec19cd3e6b21)))
(br 100
(k 6 9 0x9fd9cef310af9de7f1d0112bda985a94a89256572d98b5c262a92aabd8e830abd98cfc5b4bdad9559fc868a2f4db12e4c49754855d2eb56da6caaada5ea244da7e4feaa5a531a9cae5ac5)
(br 90
(k 8 11 0x90a62c51a217262b36f298cd4909ae2cf3f628c509b136c59fb46f257c315522dcaed9da33f98c744c66a6293127262ace09bd1ade631d68d2c8e897958cf4a9b61b77312ea0aa72b12a2573f6dde58a2563baa44aecedb1362ec5d4a843895a8cef9754ae412f2b6db14a98bb95b5e632d25a4b6ce4c459ccf2d4a84c65a956b8c1abf3f27e3ccb433e5a951363269b43b6d721329509b9f84dd9d0e27e9b4bb6d8b55)
(k 8 13 0xb241abe948506be6321f0a60852c752b0875d8afd9e57610875e54a2bcbc92bd8a6daa5ed567eb92761ad6e2ec958c78512b21f0a950814d6d208f3b18c4d93b1bd1287c2b1d4a16e484c752dcca0cac5da57790bb5b8a54a89b2dd8e6ddb58222414a6728f0b1d18357ef32b18e475795e8c736214a95bcea5362bca32f29b12a5e851e1d8e89c28c795d567ec526254c63d542caa99886391c1e93fbcd96aaa5334585552492ba8847a945d1313b93f95ce54619418d2a8314ad745af572594c328a9d8c8af4dba995f54e6230f5314623cfeaa14ad730cdbb99945b8be05f63a94ea2a43a96ec736e3a9b17763aa602f9d58e5ed567e8913ba993baf88f052d7d36479fcad8a97)))))
(br 106
(br 136
(br 150
(k 8 12 0x15250b1c31c5767725b4a944d52b8cb042d6a64ecb988bc3d4d8e0a944aec31d428b95cc42f33528b1918e8946890a149ea32448b4a76aa8318e61b5c5649fc64e619e31e62a9b28a931d132b509212629faa457d4e19ca79fb6d92c52be52c29cb7776082aab39e6334b0b5a5c845b93dc9993aacad9e2a6db0da0f6a154a662b2a95acae6265c62481afa3c20c89618369d48951841b0c448e1cc4eaa3bb85e5475fab9dc5a88319ea12d4522ab5f08f87136225476740841a8c5ad9e628704dc84324a13ba8e96314409974ce62751468941adc11941d7e565667217a54a8c20ebf33152b5c48bd2a5332d6620b52988f5f16b4b03aad4aa31b55117792d4c6c64da8340a9e7eb9)
(k 8 12 0x285319eaa44c5764c6722f3392ee6a59c9fa73318eb449c826c43a6240a9e7edb5cd544c53d9c866cfd396d89ed7c53ced3f2964227f1d11d1319ed7e7e04dcc67ea76dd149e8a9528afcf4c39fc858a12baa84f4b35f90a2dae48429321afc74989719ca424fd21afcf5a2c911d1929d17698a3aa9a29822a4c10a19eb357229ebb2633d0fa0eab3d7e622d5831d689490a9a495b55e7f3d08350cd430c819f96b55256d72d2306da17b8114b60db6f26b94b53e3a31c52d9f492af3f9eb467319))
(br 140
(br 104
(k 8 11 0xabaec36a745da4ca1890d7c3b9bd5a2aec527e0b655c66879dd9d769b13a16e7d16e771434c672a74981a527216349faec1e47dc493158ce536b518e3e9029895a182c76b85b27e31ce6ad4d86399c17d8748d8ead35d16a109d5d85795f9fa14ad18e9d4d93126457942ad0da63a746384c6fe8590cf516c9179aba7a4e69256e6a1879cd5c55d73b8963b3d365e053af6f28b0a7c3aaf8f1639ad9e9e58c58c929b71ab4aaf492bf67a193917ac0ad49cc843b89b2c6935b93d5dd5e7e83)
(k 8 12 0xa4a76c905be351a4cd342855ead142142a3568795daf45d90e53b6c5db1c2bd925d93b13653e3539a686d276a314621c77479e49d847dd67eaf5695f2bc4ed5f7f2cebfaec4ef1a2af3dbfb2498ce516142a31461e451a86420f2a14d458c7551cfc9fc85073908b28cf214e8b081519b47941ab57a136b3d0c177679fa1ca699358e860a63248f5f1766496c5aa0e7ea76dae424c29ebe8b9d93b12350d342f2a141d0c24c8b9dc8441925af96f9d95f55e47495e8c909d13abd22439b42acb052645a858ed7))
(k 8 13 0x22ca48276e242d258adb0af1574182dcef0e8b5c8db62c844be724ee6205c756c3d4ceb314e8c4ced4929298dc67ad10af989572c72513f5d95e09b9ddd44eeeb3f53cc5a227ead9dc929758ea9c8e9b6c50c661b5c22eca8e95729cd79eb46435f34e63854c54efb3d50841b0ea755db6b99c85ca8cb515954f3229c53ae592db0d750992c798cb424c157a1e7516c927e31a9ad8c16ebbe771b3f488d758ed20d33faba0da2112bd091458459473d18677508c0d4c4f543494d49f9534feaf6141ae429d5e64883a18c7509760d72f522b72ec3e8bda1ad431c813a97a4ca8526d19c8abd24afcf49f98e2857ac52a6a79619c9394767e1dc2dcf250a8d7a4fc8ecf44f54254d5b2c357bcce516b915e4c8af1afab0d26baec2dcfab513d6b8b126672a14982dd5e53de43595aa145b464323)))
(br 140
(k 7 11 0x53d7d3d0cd3d94b16a83b18c519eb55dcd49a8fa56459d9f5f988c52d42d58b5907d4c56b756093d27b890b1b17579ea6a6b6689509db3cd42c52a2dc5d722c4d9c9ade4fa1622f53b9398ad6bb1d0aee54fa262aead435d82274a58fac13f96b355e9712aeb8cfc0eb5d418ba9ae974d18e1875396f7935cf60ea5b60cd59a5e4bda6a131aeb1cbcd5d2a574b74c56b3f16b98d2e3b39)
(k 8 12 0x3ab04552662db255353d90b1435d3918b699a858cec4eed2a992860a4c18ab99453ea9a6b349a9592eb793141375fba967aecc63a13f57e631d4d4afa6aaecf66624b2b02acfef31d0aa5d82ac9656a130e2a8bc89b2ac7512c5162d79093535e72121bfa7c285319e841a866b39139ce98a189b3cfd3998c744866a9c8c559c9c98b3d2ee5d6cf318ea6ca7a6253c67de453cc66a484315318ecfe7abba5ad44e457a97213e93f2bec395b57a7f216296906352852d7e7a2957b2192898cfc4c6973913d314bdc48c5678506ce5552c863ac9)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 131) (hq (132, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 153) (hq (154, 1) (by decide)))) (blueAt (p := 141) (hq (142, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 138) (hq (139, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide))))
      (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4.result
