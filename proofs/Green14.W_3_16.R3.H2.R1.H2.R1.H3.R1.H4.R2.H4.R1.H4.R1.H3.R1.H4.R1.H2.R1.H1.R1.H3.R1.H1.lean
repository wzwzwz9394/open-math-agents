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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1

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
theorem closed0 : ClosedState 112 238 (0x100088000000000000000000000000000, 0x20040202200000000000000000000000000) :=
  (br 149
(br 97
(br 96
(br 135
(k 8 11 0x1c4a915a8b1a18ca54286721aebe2bf4d99d2c3f8a12b59f2f18f5caa33d0b95b859cbc2e4d6957f9192dc535fe9513a5ba2eb2990f25b98e1ecb71fe175727f4a8cb1069554a9432c8f8c847d266a0fa4e9fd52464478d7356384597c159191fd168f15f50d359e87f116c7679ad2a26b1f08f9accc459ad66b10a54a8b909da4d445369697ce66a1f45d6929aa744e89d6ea9a958c82569e6b0d6b35b93d095529b43f90e32d627f9f4546fa9aa755311)
(br 139
(k 7 11 0x52a5454d2a478a54dcef5f286544a8d5ca8abb438e9512a24769654d354a5f48f1dc4a89552d44374a52c67a5f63b4313a2ccb94a84a9753228a5d58c66b20ba4ea54a6aa44eabb198898913aaca7ab92962cf819edf458d166b33)
(k 8 12 0x26458cb43b97257463d36ea1fc8f1ac3584f3ba569626ab352c3b831d65729599c742a46ba58358feab2da99979352a667110da3e94a254b48a9594afcc569be9f451ebf2d5887f07554dac52cee5ccbe3b211218e9591571c52a2e6431da189998c9ca2c959a896bfc1d4bb90c749a97d2544c956b113a8799c455307232548acc75354e521096d36a25b8b4c75211598ecce32485538b5c92d48454a6b33a9841f3e99aa4bca32951432f08ca556e28f19aca64099a6c668e9aac68a23d2f17562e8eb125e96a67351192b34b998b3a554b2cea5e9e5b1d16e13b19297a79c854a33a7166ab1352a72f4d99c458f1f)))
(br 90
(br 139
(k 8 12 0x18b75156a9d4431cacd0dbd9eb745654a204a8a968288e1450d11ae963be95163881a2cc45d545a08aed0d1d0c4a9375a0a5281be93d0ff41529512a2950c5da51e7f0d65f4bed76621452eac4a5b4d0c589322d343314204f3512883ca3a56e52810bab12623ba64d775ac98931444aba56e7b5188ccc55d32113518888893389979115893d544ccabe2cd1fa8a34b1aa2222892c53a9b2e613a99beb16b315)
(br 135
(k 7 11 0x4e4ab15390cec3f99f2f2be18e6b9789518996aa6760c735cbc54ceecab1172638953f8559acb36782a6794ca5452ace76050cf37598a65ff591366789b9888925a4906b56a6283a041e66283a652a18a4da6462a056741102b88c6a05564d84ccbd8a1377b0f2166511ac59d251233d075cd452a10e35b742ac6ea1ea29b2dd8e4f498d755311)
(k 8 14 0xb90b3559e42a24f98a54077a5cc52b2d0aba884e8fe2ecbc2a6b6a89e673112520b9b6d954a2ea4a672a914ab3b4857d56b1044a04e22ec74ac8a3e1d4b8ea6663212a22e51a4a51d6285919e6f0ba3b8969e68e19cab35a6c4751a4a4de51c6b4dc856627a5893d9cc442663a15c2247dbe91d40dd653215483febf2d595410544de6ed9e5a13c35e1e431d09b8ac452b0712a234253393ca428113128b075484784e93cf76759e5d8a4bd2909723c7b409714c8a50ee994d8ad4e41e472564ba9946accc723a4e652a9b684a559d7b7490c1c4854a4b56369a19390d6838b955ccc2eaea9ca9456a968a859d59b5aae671d25e2eac79c883e9c54854dd52aab99c46a31f)))
(br 92
(br 84
(k 7 12 0x5342369aadce41fcb1c7e7245c23469b4c3c34ce4666a28789d59e73119e84ce235b253692722dab1c3cd21339ca36234da59e48e84be6a4ce231fad92d020d768d8f9bc5451b11a68a1099c7d12446736783a1c08983d46224449247d5a0a5b4852da455b188d1a6a34d1071134da8c461e2b4225660d34f2263f4d96a5427a46ca67321)
(k 8 12 0x47d3d4db1c5061e3fe3a41ca516787a3f4d0ffa6c768629a56d9e6a9509694b758e9751332d36c843682ce4b36a251a23ea52821b63e23e6d5290f0acdb53536c7d5a9b638b11628d04d69b1f3f94b4db1c4d4a79131d56a4a234a8a947f87f52d04469a69a95968b1564aca53391624a8cf314679fd4b75909e41646d2dc1e54a9bb481acfe5b89aa53394dc7eb623c9b05f599a8974fe1765b1d06b3fa5b5b1631179acccc621f1f4dc1d2a2348bcd4444c69509a98d2a2b288c5e335d22f4512a2673d256a2a297508dc1a6725c28b1506d30f0b18786d256d25d6b61369583cb4b4929d9ab615b36c7e964467a23f5b97ce5669d))
(br 98
(k 8 11 0x51458cdc3fcf20b32f07bc2d2d3a1fe7958acc1e67244452d662a9082ccbca49152ca742ea2a969e4474c24a4f3214c82ea649b9378a88f4dc47a6f594a6427958a2c94966166799691d2c4286aebe899a2d662a4bc87043c1e662fabdd662b1717d5152e43d4b3595b22b2f11956e67593cacd3a23a611b42e94a5749ca36b23fe3a949e642812524e50fd191f45d0f1b812d9ace60e811374b439452a65163f39978879f487cb5621972d595290997fc7642a9)
(br 78
(k 8 13 0x1ad633326a99d14a4ab315087a256e509112b696059ca1239964956a050e0931509b5b9458c95d5166b0f58a2c4388aa729b273293489aca4ea5759508c96e6b889a4a54484d9e426d1287222456f622b2f52c8e445126b40b1c4e51a11b394c89a9a475069166728d047a5a048c939468735ba64d61d42f665cd55a2b3175451588a048c91a993c8490a235ccc1ce3e9995f08ebda2c7335c3d62b32a696846430ded4f56a066a0b2514d3690d2ad2a622b53acad2495880934155a2f7d4d40c638aad03512329a86b2cc8729251a8c3c5b951bec562295)
(k 7 10 0x2551212aff4cc742354736c8422d362249ba663a26ca893d18e6b21d365bc45421fc73514526233758c543fcb18c858c666a12aff296a58e8546b28116250cde2a0ff45a6447d0f4591f63a944d9351fe9b458a50a587a6d8ea19c84beea8ea94a1a6e94ac64279))))))
(br 89
(br 123
(k 7 10 0xab1822d2abbeaa7472fa2acabdf545a386ed1682266ab19f459a84bf0b6327eabb3e53192c62dca514593a66825366a51452f122dd2f639494d4d5825340e57229a30b27ae975334129b3562c7ca39622e439aac33d1a26dbb47132ffac8acd1d570575d6fb430ce7f88d4dade5321)
(br 88
(br 96
(br 127
(k 7 10 0x55dd6922655f157492d347998ae9bb5f9fc442a6d25a53a314becd55a2eaa2cc44ee8b356e8a1d7d534d65b0f18a3541eadefa314a90891136554df4fa31444aa65b212762b29927f5f332b2cecee59490d66d2099ba96baecfe22293112be52545559459dd964f19)
(k 8 13 0x2ac6ab1488c3c3b896a333528896d4c5a51999c5c3ba224cea70fc4888aa60e26611f8553c3c15353a69571f25d8ca494718e774463244432d8e6f549112673523288855a9d494ce6b0f2869a9338cc5ec65f11162a6a04892add1cc64ae919a6a5ac513231d45b1ade3e26a51633338b9cc909190246296e8ba28a19bc9aa9d1f23231517454789ac3c0d69725a6f87df45496e2dcb4c66b241d499ad153a1351e98c9aaa55616e4668b0f16e8fc85ab3b08cd968a485aa274464a2d55b81ccde5754935e0c55d6c354f237aeefa12b652b6355766f8b9494642d33d57643892be51676242631213a91ca955d945165a18f2d8a8be9f64371a3892d752d2f2c4aa48bd266a29254aacbea6a9d0239d55612a496a98e2acfa4653b5d26a274d508eaba4b762327))
(br 98
(k 7 13 0x63c64a68ac8b2e1c7d6aa335d2364217f11767ded34cb969e45ca822b529346d22ba318c88d5a4c7233458a8bad647d2364212c8b2644654e4cb2c534ff8c9329f96a1416682464a6944fa1ff195248123245cd55a4644671a8b468a4d362a1454ca352990a443c94d2d2264f2cb3e8a2cec264ee15c6f47bfd355365aa9)
(br 104
(k 8 13 0xdd1353e91a49e2a0ff4ddf43a8fa27a751f64e6351b6518d46d66427928227eb92651a0c75bda62a0c65bda4b6a528d9097915d51ea64798f6929a2de829aae65a850739993b0b27387824d152d12d249566a10213e33c3cfaab2829ad14a097212692551023c90f2aca0d1532479384d65b0f46825c8faf88117692492be2b649a4c3d369d135878a4e24798894d08587cf529b481f5ba9941c11e6f46a168a43e5a1f48d4a642a9)
(k 8 12 0x9392d254c627f21083cd4bb2d46a142e93f46a42910514ee8d4891921e1de7e8d03bcfd1b210a3dc53546cb50a23c6311e33f453ba353acb09508c976669089796a1493a5a26a5daea74aa1d41aebe850ee9d5bb1c4a4f21758cd1445aad224549a95b2ee76274524999d9ce8b0f088d75154e915486a6174ad2668b2705b27e918c89d09d2a4ef5b152a787bfd96dd2828c91918f991882ea849246507b4829311b4823da58f270c793ccc2a8c65bc3c0c67d8784ddb519b481564e4da2c92464189558e49d1f0830f5bd153a22ca107a2dd433d3169d95f07dae8bb1c8ab7b4d95f2fb3b2d347938dd8c9e642d5))))
(br 74
(br 106
(k 8 13 0x232dd232a11fe26d9e9904da68a19eae41a56e17c359752fa6c3489246469a8919a2add021e52508fc9d37410b49464f890f63196e18e4721eb78c8e6124c72ae0d64763c9d375144a743a9754c9112224cdad5e1ece629aa2c3cff49c3a89d3d9cc49ed6af01af3eb987835dac3d97c939cdba49e3a398c82325d2fc3c17d5cbfe3a27e6a2eb178cccc1d44e9eeba09d2f9ec9f5d8470badccf65f35c9cc62ca514bb191198fa4e5f13d93835cf61eb95bb044691d57572232a10bb939428ca6450a7a8eae50a4ed592fb1917d13ba2b76328108b46a645b85bda63ab9309190de26eba5668e3fc7fd75769915d2359e8123a475365957d4f51ab93c83a91d4c8c7271bb1914e17c2e87ab935add8321)
(k 8 16 0x3185753052d2440c6522ab15347833a444464e630f28d55ad4295763c91d23aaf9084b4ba6326d0a233110eb4d05f6ea5d93a431d4891d11d14baec44c72711f1e4929324f8ea356ab900924788a755652835aac33cbe2dc3c97cd69b232456220d69b1354474e44632acaac8e9d295022dc2756f5950830b12a5548488891129b175571106b54e92815a8969543ca6c4d8169a69a274a2244a9274eab724225b4d54a9572c71728ca7a13531ae47f84b66a635c9763a0dd31c9c4cd355c90f7fc662221eb946447d7229a6b7f8c72e4ff3ac7431dfe3fe1e9385f49c97bfceb115b9532b249ea68f2324669a26696985278e94d1595350a29c6b07335a7dbb752675d88bfc9685756a96c764e5342246bac90fa69b52d09fd74731d8c84764e835bae532c1))
(br 144
(br 142
(k 8 12 0x5ee8e2e696c514b51d8b9312e224ea2d6bed1ea34328e3576631ad1468265838b132af879b4b5529629ccb58f21d48dbea521e43cb15aaaf28e6281e572696aa6c5a8baaa25d688b991347608b50d628f4b374eac1be8c10c13ccecba983510d608db890285a8e641d5837d5c8529d452b3c4288960aad8e574544f2b90c5a157369183496ac9c127b5da4c9cc45a6d6afccea218360d7e92564baad65d56b5c6e7513625c4c1b580fd4b512deeb5f9f8aca643a98ac12e69485a4b75122f061519fb44c10c1b4b17726f1726a8b4aea5a6bb27608468f58a8508930552c718a6a8d25cc5f0bb9368a6e8eff)
(k 8 14 0x5cc791a20f32546df4a9a5e4e5fe2058946db44ec63d1d6a2e6ff51da33d05abfeea3fd822325d136b523226d6b6d368be97dbab04fa4fc57a7e5718a8b468b9189a8e54bec7d4711a1028d679758fcbd4b5919e2f86b1baa7398c1932cf9cc9b8f9692fa8d159428d602eb3ebb593ca6c1cf3e0f35d4dc7ca4a8a625490df69ae8495145ced67a232a12e499169509325c9e4264eac1bec9e8e1822bf59358a5564f38d2ba9ea143693dafb74314991326d2ba2329bb2afa79459824f4b4b135d42c9c6eab2be8795f6ca16e51f0ec1aec7e762ec6b02e706633065dceeca791421e5322647946df415960da50a26449d32c13e8609736936d74284b95b8afcfc5c94369938b94298727eb4b0e8d2d2cad44b4c9cf33d7fb54c397d286a9db5365b57d61e76169acdb53d1a37d838c72e4b6a7a51d3f46b4446b15ff29))
(br 60
(br 151
(k 8 12 0x444233114cb048ea33512da2a70e1335b09131eb7631825b5656a8a4b569b838c85589bd3b1c52ca5decda0da28a6d8ed52da61d4b62ca63f3918a6885adf55629aabde55913bbec7ea71514111b51bc8d5276c59c83fe9b3930a35503518c8734eca8bfcd6354566da26e7ab91566298e2ac5d45eb9b19519ddf44da721025d73e8ba8d4cba9c3306e1c657b9c88b5ec62d8ea2ffad9532fa306a76308dac941408c552cec5a8a5629cc54e724c54da8bfd4e4544d9534ec6395317d729bccce42e6c654d632f8afd6462a967617c774dd459f0f)
(br 165
(k 8 12 0x68d44af26c6a98b0ab5adf65b1d1aa182af998ab54e73111a2535524a52d25339b18cf31cd54a48ea832d088e9c56863e9edb59a096356653394dc7c536a2182c50aeab28fcbb1f43c58892d55f1709ace4a4d451a2234d267355485062f3333f161512d58b412a247ca754c44157511b99f35b191f025e22abbed6c2ee6ac517254e72cf034c467213b112d5562eccf2831f52b1d370f0b95a6a25a8bfd466a15dbf9331aa63bad063e49492d9430ab4a76a22ad6b412f2abcd62e3525f4b9e3c31cfea2b9081a8855ae68399151576fa5586b60d246aa8215aa5c59411a6fb698e8ab2f20d77da494960dd42655216b31bc8d3d955f04cad4d77da4d742bab2996b9cc8c12bab5bc8d51535aaba510c75a9ae935118e31c5a952d1152c1558ced74c16ada62327)
(br 172
(k 8 12 0xc70c534a335d23e1371fadad44653e0374db7b8cbfd32c126a628c58c8c1a32631a232d8b1708d68aaea218c62d6cab5a860cc6ff44431aac55b548e98a8ca658333055b44c64d863b7446b444d4ab468d131b56a22642ada29b2228d5a8d50ab351854d5aa525331960c3c689822ad33050d7f0683a6e2256d5d1114db1c9989b35a76d55a41569b6395b09b55d75ab418f86acec4c9aaff0c73527656dfe4cd533fea20cfcfcd4b6cecadbff328d17219e559b455d7d8e1fea9d6da29b87ce4305562355117d4cb16a715)
(k 7 11 0x2a4b54cca882a7335f998a908d35d7e73111526791133d724cdaa4d58307088b45362faa91aa469cc54957a1e2c1829f6aabe671713233c574cf1ae22d14d86ae65490b6d6e22d14683fca55c9834d17298899aec4552065d34d134a22ae982a99ac3c9d8b5a08c19aa2a183352ba60b562e5245c999b4a926b292b4d1e3b27))))
(br 53
(br 158
(k 7 10 0x1562ac42add8ea118eb517b4e896a1445d1d46ad59eb911a4c90f508ab2dc2891a9913346a720df4931c622d3392ca253ad5087a352d4286d1ba8aa5a854c85593f5ca356a0832fa64a88a0a664e55167a184c97e4e630593a85f55a6c8884c97cb4cce2e4e499059264bf5b5a61e8d4eb441873556e9acee1e4d45a4ab2dd3a4f8dd4cc764ec1)
(k 8 14 0x1d4915141bb838885d693194cb04ad951c1818277cfaf75b1820da63b05ab838c83070b6705d74fb3ada6ca8ceca8e1c5cd51b584ddec6aa765ed835cd3799ade7e3f391a22658a1334531e3f152ce4eeae1ccff4eee6137755459e27739276bae4eb62a25471673165a297da8cec3069aa29110dd60840c653ad5a8bff070f040a74cf62853b1ed113a96b151a1721329d13aab68a34be355175785ac7c2044ed64a6adb118fce4133414763f2d099baaa22353b0f4d9174751115631daa0ab88b1cd369117ba8b5156c118363f260d74e9d88d2418ecf23a9a868a74b530622aba4844556c151532066318f6559741037d8ea22b55c97c88911222c14c8449329d222c16a9dc6aafa2a216b655a6eb8fa091d3568e4c45ad0456d735188c7e4f4b))
(br 151
(br 46
(k 8 12 0x1510995ac74acaea5ecc7a8c644db0e2f6c131e322b79f2f73b30e464731729bcf8a6e1d7b9ddccb5ab65470e565513323d9a74dd6ef618e9ba5ecc222c7357329489ae1e8b638fce45e53b6253256cbeb3eb23449d1515ad4c2b33b4cd142d536c78fc543451a62915235118c84ea34a99fe99272d50c1888d14686f628d131d36431396a87f9a26ad451a05bd7bfc5475f635b8a511219d3a40b45362fad98b17c45502282546b36d5370a455a2850ff689aa35582dd2722449da88ab60cd54e2862f93775159a2a2b6310a5a9110ab3548d459f0f)
(k 7 11 0x2d4572335b151889518cd1c1a1c4e0f0e304c7189889ab838cce462a321aa5cdcc7317bb9cec63863b573261e524d68b639cc7c1ccc4d8e22528c12a28929a997f95313d5c8ab1578929ab9ae6fb630a8aaefaa9cec5358218988e0e7267ea2ffad8a897d3b135a296a8ad8d9e2a6830b9182d52aa636308ba9ac65f2be45cec2dc9d6a899629cd4f0f))
(k 7 11 0x4dc462aa10bb33d32b5046d44594e80fc5bd74b29aa7542d519e93896b3d365a49fa5acf4685d99e8516e9d12d4698e5651d4459e6dcc8cf3545ac46ba2b7519aae418ea58a888c550a1367d2142c8cf5ca356a11a5922446a2a2948d1ee1c26e1e1129b8aaac1ec6f4684585e6f0922c97d375b4eb448b9aa4ce3a2a30f9a85246913a44e262ed505adf45591e8e264ab1d9391d1aa263639ac3d6ec1))))))))
(br 101
(br 161
(k 8 14 0x13fb890d6297bfca284dab652f725e968a88d12ecf64f1d16a5c94a09bbead6520c10fa33bed1c37463b06fb1d93c842966a5053526a836795916341b484f52d52a63411333a95735638a88cfb1cbc13b6968860dd4505a3519793b9097429499ac9591534d978d10ab52b1e825752d9a9e413edd0fe27d9eab318d131d212d4c109f6e9829d218c739ac6fa4846097f67ac41cc9b58cbc33d71276bb58cd68a0c723cc9a7c878318225e83548a6b2629a4bd58c7674f9fdff0f3065d82d4c1ac9e45770619956b1998bb7b860d64cb929b39cc6092e3308d4b94a31662264a5181becd583b34394b151a2b3cbe8bfd5e520dcb9a2bdd3627a430999ea5f7d25e2eccf58d1455d36f79d9415155310252d2c52cf4a0bde4f17)
(br 153
(k 8 15 0xab021b4557671a35102c5576788aa45e4469292c4fe4bd9da2730314676702c622c54d43066a53b3ecd3e5e4a8935d9d9da287058aa6236326257d414d6ce23c2351eab1562c6a7c46be1576326b4fd3b1ca795f9e89faca822c73d9adf4f253c53efa9e90ca08ab9a98e7358c3c31aa59e4b155899344a988da8a7a7907db5abeb38270cd1eb1055d64f20ce8158e7ce62524718b9757c94a8b6715146a3227c3dd9c3d8ec1837d4fd4d8b9f26a27468d451a5648f8c8b392cb3d4c306a2830b5ab75952f2e222c1af8812829fb38cd8bb343c5c26ac523e321cc43aae2ef72be9e9628c898a04a9a962e1ed3d27a14a872aea3218e8a5a7b0f2964f6d7179a87b23c47aac5589d262b515f63b04668702bac1a9a1d1e2a75d98829d4caba58bb2a623d3a87baac62327)
(br 169
(br 57
(k 6 11 0x2a279176872eb2714a3de4f150315937f8c76364f65528afcc4c11324693b2bb47b2c9d6294c8443818ab153a2e2a51c2c70eff90c1ccb898c9d76544a0c9def17)
(k 8 12 0x8bbdc56927458ff5ddcc2ada22a5833d0ab688f749d82d7a3c548b1aada224e7f2a5823dd215c8ae91b21479353443f92154b04fb791522acad1ee90aa5ba27c52a3c7bac6ab60cc48a8f71ef9f26d278b92990b143c829ecebf97e962d5695d4b495d98d2e4e49e2a5b411b71a3ac529908b1c448711616369c997db1c54949ff21838f726c7bcec5050288c9e2e6324222339afa6a222ad97e4e1564f9074dd74888a3db54a6d16a41c67242795ca34afa6a48490ac53518258c464e7dbc89aada6d4b44d4daaf88b83a349087fafa6a7d20ecfac61948b58e7644452c85fe47b392125a90d7c8bd45351629c95d52e23279891118f150795b6ca2ba46d955958a53211365167693c5d8a53))
(br 177
(k 8 11 0x1728f4c431e1e27cbc608ab23d67565a243c43f06ab639e4b383faacfa4551e23d8e18b0f21e2b8ff15d4e4c5776b0c5878ae465155d94f3b45ac431632f70c18788f11ec10c760cc67a233392d64c5562acc722cba454988a562d44f30f978bc89962c65ee830c58c89b0ff5e481559f4678fe1330f53d9c7b88ac3d628f688538a6bfd294c98332e7f559e4f720e2ac9ad161eb1548ad33c2b65e5d1e423a5260ccf4ed07a2ac51663)
(k 8 14 0x2ac93b2e25cbe4860e7f0c75c9ca3972e2c48e1e4f72c4be9b0a5a8a6a304345ff514d54e30414add474e351173352cd9c58939af9399a8c1345213de4e18f5f273351ee4fcc158c9ef218e7f4d6ce7d1274d68a7f88894ab5156b163cc48ea8a29448a9dfe2e5ca43c4c94e41cc158d151610fa6a958ec50b93065e1731d909ee564d124ec1121be935a28dd7f8d10c793b048f9741c9a84d5833d9397c242ab6892760de4fa093ab452aa4bedd049d537d558979d58ec1989214bcf712f3dd36939ff971ee20473a298e14b217f91d8a0d1afa6cad8f74d9fea908d2a69e344c1cea3c485522a51e15955b4454b042e90e2954f3fd5245cf72428b9ee5f14790c1d36b92cde443e5e11d52bfe42535417bb170683)))))
(br 93
(br 65
(k 8 14 0x11114a88b3c0a593a45562a42dd125d1431163b74528b98e89d14d8fae622c10c18c84dc1c466a25bc7e7e112b71831987b540d54d85d5ca758e2668aa943167221eab60a2c2e9aa173119cb1cf22744e942dd09b28623e87aac02a491ba1ea2634eb544c89a9753a222870ba99295724cd0f6ab052b5912a21d8e27255a8411588a84d2c76e8850136874ad0d129d6a8a10a543aa43561e173278e93343e22950b26e8a5175420ba870ba99262a54ac5d833d08b27e98a55aa6246b94855b04c518aa1ae43552a136952e93152c1c2ddaa62bfe3b210ab4a55a2ad4a1fe8aa658a172a54d582f7)
(br 153
(br 99
(k 6 9 0x529ec1981ec8e38a54e6ab15a535728703cc9cb1d354a25aa514a87399dc448f649c1ba919391c1e64e715582553f6b0e2225aa508a16eaace62e46918a2ad425cc443895a62b548aac4666b)
(k 8 14 0xb1172870993c84ca9c889326343962a90771ad721dc6b50831a1d07242ff53a7c5c8b94f85c9443fc8cae4a28788888a8a1dea67310e9d06b43bfd6214eff2e45c94c1c4f25c9cd4a0d6b90ffd0aa663142a186b939118c9cd32950b1224d650c3d91218d826b5c846499428b99aa1d4e2752108e973a0dd64e7b088c648e31a1c98a3e2b26345e865166b0711d988fa22535223198fa9c0889e4c68f8ad34d45223fe4226487608872ac8c8cc545563046671011287a0d0d35839116e95957c876098d3a6b4ab542750e26452c8407ba59a54e11d67264c687548c102ca64d6538cc3066a5285d20f353183bc1ce76723a94c853ec5))
(br 161
(br 41
(k 7 13 0x117939dc4f8de2fa6c0fa22f274491a9f3594f49cee22f7f0d54fc1d36030b19a8b113545d9e8d5c89f13ecf94848536950b142922a4891bea7daa6319e12ac112a73588a514ac104693c9b4a860e2d3ecf5ca52182772420d665145829f6acec45c87d3c172a53561f3b169c1c9cee60d375312a48459f264d70e9f8389aa4448ab29aa7c56535679216aa54d6ab)
(br 49
(k 7 13 0x46ad42555639652b1026d1a5d4f88e975354aae45c81968a4ea5562254ab0ee35ae63ac11594853e1b44853f074d84d50e5b9a48d3bb144e93605d122c15c9dc43d12629726b2322468a9b4f89f043d0f692ad129d182476420307074391d129d304bb594d45793f3753a60add2ad5)
(k 8 14 0x449429f0a94397c22487639271bc1750f591272391aab0895790f4394f93dacc3a9eb38471726aa35573b4f9ac16317938791aa6b2b252acf539d829552c5067a34399a8a93783f2b54ab9439dc1b4cf5c9aa6393d3dc4383f3b21f539a8315726aa7c4488eae50ec72e8678cfbeae44fb5421e3d43b06c7242c184858e3d43d4d4a9b10e254be11911d64b14d51d3584f8a543a54b93b89b08d1646b5c8a2e0c484f2489ad369f24213a60dcd3f13a60df446d64ba9a87124ec123b2152a55aa2b24d5593585cc752990a7d8a12aa9aac27eb25b8950d5369ba9fb58d528450b75566b14243d4d2a731529dc474d54f98352a6d8e73)))
(br 169
(br 41
(k 7 12 0xa92b4951566d12a294fe2c4a545dd4b48739693b908738b8285ba52862a94a8a7f3e732434f062ae54a18aa527dab3b8784454a1ba4fc4456a96ea954844c6be8b95dd3a4a47eeab1939dc5585ba2c955288fa543fea3216a852c84f762a9c16ac7508d54b4c718a6aa2e4218a6a952242cf18a2f8fd8ea53c89f2945cb3cd54a890b55629b)
(k 8 13 0x26ad51620ba88a750e3055205499562c10474e9275bb552a135b3b1e3169e9dc3d274f9dc486961fe7d88843844a74c14ac3c98983216a9110db310d587a22c12231562a9c4c5625c91147d39263216a9314558a9b051449352eb274a858b1cfe0e2c14588fa95111164d52ad50c121ca54590f10b214fb154e2c53908b98c842528b90b1412b113553e4849507e316627952b1d36050a3e3f4c5ba06d8f8fd72a52c449d3e43887036e7d423f12b315287d1129558b044c64e534c4a94b3a3edd87b5443d594392990b14ee73))
(k 8 12 0x13b4dac46089962b944c98aa918211153b04c5354f247c7d2b4515aa9b58a2c5584dc7d722dc992c5823054511798a3f276aa541b5ca1e448ac51607ea524e2baa78ca652a09b58a2c23f5d4c64e956a9693dd8a156952c4b59dc262792554a9b638589f44ca848fa9c484ff53a7c26676e504726a65588b9528444d7272227fc6532951214c8476427bcdc9a846d6483d0533454589ad9c43ecea71597f860ae63b214fb140b79dc853629e1e242c5838629726b27e2437f93a6c0e26b3150e3fe42a74f91f122a2bfc2aeea515364c448b7423b04d72728a4ec3c98c8391d3b0f24e127b59744da96762bf492bf3f13c4767e697fc852ad5093aaed657c8722383095439114fdac6a942445baab3598313e254790fc909454b6b4db1ee673)))))
(br 96
(br 65
(k 7 11 0x88a6a36856c3cc6354a5389332678b14b633f9e4286dd8e86d0d67f22ca9839632c658ea3358795143c2bb7b67d0c544fe4d64f731523f9125cc938cd9f2e8a927454a250f338bcf4464b2639a25cc5498f639c99367d8b1525358d4d4be4c4d153d8e1f2f0aca94a186ea863ed5a38c3d0ca38fa4798bb597da1c9e3b21097974b7ac89e8a9a6c5d4a4666af7)
(br 153
(br 49
(k 6 10 0x4d43fcad238ff49cad2e4d61acb14798b53cff53a7c47aa48e8ba1647d29cf209ac469690bfc4768e9ac9cd6d1)
(k 8 16 0x31c21d1e4d52735a7c728224da8f09d6393e225a26b9391c9a935358d54744ecd5a271163479670b1569426b63863d0ea716757d0e6b4f8dd24e6d24f3d23e17ca7cb86bc791d2a735b3a1da27f050972870284ea8788c1cbe2c51ea926a6391149d3e21c132d126aa1358672c51f27238509ac29d0e9f1aa8e93d9ab44e223c6d135489322641d5473c8d68f369279e91d13b11172a543b446255a21d423fd2735b1c0ca87538ff21cd69f3f88710e2c4878897c3c9ee58a3d52330908f2d12f83fae40ff116387f4fa8447642445273f89ab54e2d13589a86b47cfed127d4e730a163911484b14f89ace4b12228904758ead489424446393f1d449ac49d3e72c648e26a6b0a12b4d61cd4e9f1476aa3a9ab44e209aa1e0e752c55253))
(k 8 13 0x43d2c14b1f5497c28e710fa7f688b154a3c93927a387fc990f2e72724f936386a9c43fd327f689ac3a962448d549c8fa0f35388839d4b15488b5b8890e2872a421da251d5307086239528f0471c4860e243c987111d38b46966ba194c297311167d538d53dc56ac51e2e48f08f9382e4d64790f2615a5c9ac56a3ef69f1474782fb1d35643932424d61f7b0ffc193567d2cd6d1a18044cc4d30f45a9ec663162508a1638b9a8f21689471a27110e2f9fe0e24e5ca7c90a4ed1111395120e23fa7ce55097247c9ec548ec848e91d90c9da373359210ff8747c90bdc35a3e2227f262712d2ff4f8710e25bc7d16465cb73232688979631f45d8d4e73)))
(br 99
(br 65
(k 7 10 0x810d68e86797a4432b1f448ea2552f40a74aca6a486522b31513a36ce622a1102a905ba549d09d23a9f8b3590f4a42ea9b1d3e94d1278eb7448b3e86d127a1730b728d8e5f394863e13a5095a712de1ed5)
(k 8 13 0x471624e9c4569427f0346678943a424325a52ca9ba9274596329687a197315b439e4c1d3c0889e50fa7d9d9e66530d54a642588c4a3247112714a9cc284255ba9118888c7cce1c4f264c38d2c93927c990c3c8715a9422dc5ba254d689ba73a1856b74053222896ea442c4869d9391c3c86aab488b76a24d65a354a12d2ad22ad10912764edd198a127a9d218d52841b5128ab449684ac46a2dd399c41a53a56915375a249c864b4e67f999ac2542f9e4da12a470f21e46d8f97cad8798fa1d121e43c96d9e51d1f23f4b58c43e7a51e4223b21c98979e6c643a1835a84508a135912d512a2248ec8522d10359762252ad4e69b))
(br 103
(k 8 15 0x1a44dae493a2c38894a8e8f46ad4479362d464eb3211219385aac41e57321c9a7c2049b579210feb93c8b19fcb1a356ad121d0c4d840a8f75938a8c84245374b11e8fc9d72163275a82e6425ae4c4781aa955cc84b527223b5990e64f223b212d6a228f2128f2757dec9a8b516b594d5a213583ae42fb414a4d647ad5034ba18790953c91d27ad48b1514d63ea71ee244594a896a557247c93c5c49e231558a3c139488db1f3c872a45621e495122b157a6ec66303a94a4849546a85ba485aa1123ca5490a45a2127a1cf521142486f210b2121e4c173baa44ce24e4f26c7f3c8a1c855f7b0911e5a210b2d4ad8d7283)
(br 104
(br 90
(k 8 11 0x9705897e3edd14988c541e51a5891f6e8576c7118a8792b68fa1c8f91193ac48fa9ca75309b2c8fa49e3e0fe8fa6ca7b1843a42a524eb124f110a5a89153c88894a7109b2c9753a2308135abee67306b2c52e0fe43a6d4a4749490247d626b6e90f16290e4d4b0e22c51a64c8e73153388a3b12714e51a5383d0c506a25064e47d4e25288d1c58a5c4464f1547858a22890fe5445346d6ca1a3e93b7449e2315358296a27f1255d563290a5bac460f33)
(k 8 12 0x9512a830898face4565e2536990a443f95e0873fa951d5365a20ea69fcd529a368c62223d0c66d4ba35211350d34d46cb4f24a4a2a1eb3a3f5b26a1e4fe1e51b070a0d46964ce734d4891f23c8308641a944191e23e3e52a243cace536860794d90e3e7554ae4236b24b88d838a6a365a0bb6907fafa4e7d8a8dd1336ecd4b4943223336e9338a9ac286496e9498aa6c1696a87f10faf9af1671398d528650cd78b31c1d3a28e7f93388da40ffb4d0d3647a5c1f536dd1353fe864d4ff29b1199c1d52b1))
(k 5 8 0xa713a5248948a543c89b235221ac2de825791d2b6a29114783c852ab9)))))))))
(br 153
(br 101
(br 131
(br 84
(k 7 12 0x16755a93050eeb396f2ad4582cd41f69e53c2368e1e417dbac1a9aae0a2ce2ad8659caba7cb653210de2946f04f4ea4c5615735bd80b39749d14a28a5a8d3529126415671f53155ddcbe2529329aa518a25c9360cd58613d52d44a2c14206c22af7d586a220b7759e8b359dc5c1dd3a5c9772f8c10c182962b359cc56189d17558e8b7d07d6898b699489ee266311)
(br 98
(k 7 11 0xb1056a71354a65bb3129ba9fc94821f66934e887242975c89d09d569295aa4c14d4a415455aa5d0317111439299a93b0b91968a608b929a1e2e29e3050f671595cd46429f22a09d3b83bae47a14a7325b29242b929d9c564f25883d90d873a274b96093b08d48ac68ab3)
(k 8 12 0x4b5724fd6b290b9b3a7e5153a0d69fc85031713a25a21d9d729f2c64865a20b45948969e4103453bac459e53215cacc2ad3225a7f2529d09d55946b1b392122f5b243550ab82a22147b4a752d94d9cb22ac4e56994a74276533f2532d35896a439d2424ea5aab1462756282d1566d118252521408c14f88bd0505688b520ad13f84b50217d40ace22b5117484b21027948566b929a312b582b451b51162036d153a818b8912ce9d2ceaad3d3b4f89f29653e428d08d8b87f2353e2a31713a96a769f23d9c34a8a2c434897559e51ab35c89d2aa712b61564e9ad170bb1991ece1224e966aa9f0b98bacd82525394a427556275624851760d9c9685ca7cab60892a1d3a7f0c12e53e275214b5625512d90aa2029966ce59ae4f224351488a7e948bd5c5162e874ea35a335)))
(br 139
(br 179
(br 84
(k 7 12 0x4f92e6f037db4f2b312e47a4c8797c20a9787852926771bd762a260d1451ae4ab0933ba753e1ec8893558a0b0f2f91112647bdc2e494d4cde0e432cf51ea309ea3ea613a9fa288f55c1497771896081bf12c18e8c151557342bbd866b3b0ee25cf616c5592e275265f878608f61115c9e4be9707b1952e19481499dc96c3)
(k 8 14 0x2436120b452a228ab160d2472ca456ebaa8982b91ca609694a5ab1ba98dac5a8b53c945105beecd82871614ea5265c60ece8a0259ae8ab5096c14786092d57771822750272b0e865a44c67b53105a4d16a271172558cedb6428a843896ab2235b16b15143949499a929173592236d25343ccd153a11144acc516b281135a2ac2d109d206222eeb4e663a6157718dadd166ab9a884a56a4a55a5592dca8d0c14785ca94a8a052e30cc106b97a0a9d598b31414988f24c49aceee5f02facd3ac3878528a56084854a975c9dc1dc2e6a24ea5d6a5692152a042e52e12e9d359513064213a81829513050511f8b19923cec5aa425cb0cf2b32582956621d26775d81a4c1bb92c415833b13a102445329dad8992e582154c129a1d3ec5))
(br 161
(br 47
(k 8 14 0x12c2d5029318e528792757260a0c24f2e2d26ee5ed6ab805ce3d2e3324eb681106c743eccb096108db0b56abb986e88354aaef6564418dd4e8a955df4282b3207976129a1534d32959cc8b5a0dec182930f9575b073156c21ba8303e39a4ef603e9343e9783cb959304acd6c5485a95351152c15c8812cd3b7d0c1bd935566b745c78b9cd43066a1824f6b6834edf46df0650535567276126ac1ca6aec315b4998f978b9e5d572a38fa08addec41926102ab18293bd929ade5c94abab9e3c63c9757be83068b991bb1d13182e3ed72714b8ea6a2a67a21c938a99eaad8e4f4a8dad690e59aa3b192ea72d06c252d69126e59484695399063d6cab5add45994a4895223b4b4f572152ab5ad449ea0a31305a58c743b0412c9347b96fa5a48cad20d9e773359a5e4c3060b510723050e4f57264c48adbb310faf35df68b77)
(br 71
(k 8 12 0x16b2d63ae3d572ba0ab5db5983ab8b1175a2ad4498b119b06be1635d55f167331e5ac3ad7cc18b4e5ed7b31823ae2f5e13560ecd8bc9a1c60b06c78b5072c1af82be0d662a2b540b0cc795d63ef663c4a71e4bab81bb45ccc146ea0b8fb5c9cb083930eb263d35e58c14a43393a4158345a585a952dd20a24d32c1be91d63ca2d64a2cd472ea45156a39712235737d2489e905a2ad2c1172e53a91d1198eae561060dae0b4514b4f63a2960a3dc8eb473d2af0527b7b34a9edac96205862d4a51a2c143df6a377)
(br 59
(k 7 12 0x13d2bb41177a8c74908a51d583351823050e2b6476d79763e4e304608eeee13560a1d2715bcb8add44c1c794b4d6bec30b530477775cdf4bb9864fd515989960872ab4a8b0d4a21d270c11dddd3a2efa52b6a51211cacd036109ea6813b193337932b060a18287182c3077779ad1416a6b24e619e56625c6651424e4e6195f39e4c7292e275677d248eb29)
(k 8 13 0x5644bcbc56cc141d5c274ab829ee5f55128a55c14f725ddcb595716a60cbf16730a90e6fa2af2624cabbb9050b6304e72f4bb0c49c9c4a506398de3450e20c2ccabc59cc10283558ae905b9aaccf2708d558abafb0c5a93e156a5305a287d791c2a4548d449d527d6e91d1f44f9320731dc192283105be856d0ebb986679a995820829e4fa173210cea9132c141e6415933a758b410ce91598609725ae4e55132c18e532a3424f1624c6793986a944855a0c6f62c18e82dad061825728a4153a9499d27270f74e8a949b0c528714993d31d560c14197479599cc5e0ab1982953aab20b6b41c9c4eb0c559662ccde244a3639cc2745cd454a60a1c8f97))))
(br 173
(br 47
(k 8 13 0x2a2ab15e3c4a545aa89362e5cc98b5aeb55126c5cb97931d454a49a8ee274568c54ed450263df71fb3166b984153a5cd5f273b34e0e562d6454d8bafbd8876ccbcafba704e8dd0773ab95918b414d4608a9152c15c87b20c566a25aa049aaa53b7d09eacd3aa6d171e2a42d51a549050872fd7acc606fa2d4a89ca9db6a9a464beaa6eb551263129354852f7e1f20a9320c874eb172ec30639573dc48e59a8a2aa272a34828faa911a20c7d548aef20b962553971ad661b3c4aa66212fb3252a2ac2a6e5c59833ac52652d054be9c1bd59a088324c5321efb530972948343b1d8b772a254e6227469ed6c79e8beddccb87b6674f6ba28baa4c0554b3cbd2502b5badf652126a909d554c5a8a94554aa09354d46e6c1105a294b4bea2b39a8515565cd661737d54d8b97087beddc418910ceb325e83558c10da9d49e9e2327)
(br 59
(k 8 15 0xbe8c13174e9d2a35309362dec8aaa24c67a204bc8bb629669d8292c02b49aec3e25226aafdac755468b8f151aae5cae0930cd8b7d20a316d76f0c10cc755458b53bb82e6a2a52a28909aa752218a8332b076687162548baad652072a91414a74a43ad5022a2a6d5460acc54b1572c313e25ca6519595375e27aa6e9eee2c25653b994fcac93504d4d6b34ee64566329acfedfa72f2566d627f59b7e4c8e18a5773214d836fd9cec306a23067aa997d02ae674e5572f6ba28a8de4a8cbc5ac97df6a2b951412351bed866a18262d44bbd24316a22eb4913b5140d845ac5f4f74ba8ae42fb2f13b05a8d4c62b262d262dad53cb85d6fb53bb849b044e946b3d3d162227419dd65327)
(br 95
(k 7 10 0x1ca8d2a4438a93dae45451a49cc354a0c55ae6518122ab23b76322a2d12051a1d53b0dda29cb190bedde222ac9f166b18217335a8854973354a6fa3943daa58630460df4639035143897ebcc5d5e775520a1ec83548a91bb114a64f31)
(k 8 13 0x1153335125ddd3b2aa988591525acc49e274b535c148c8182574ea4e4e3788ce2d2f2f035ddd56f7186438c311a871a8dd3042a69a97965060a343c9c72a34374c141aa4fa126c30cf27598655646f0de831829f22a19425b1d828762854a0c4993f272eac324e61964be8ce3d98697acc5f9725e13ec5418ab1ec60a0c69d5667938b7aac2044d67ea8ae5466f0b5cfeb282a7e7607b55849105249b5069d6189d28c60972ab13a609595ca7c28d31368a352a050e0c1206aa2b29f17683629190eac5c5a1c4f882a7d062cc3dd0555a0c314669f33862a7c3053e8328d0f270829ee9d4187b20c8143b0f2e09d294f641c9c9d9bc5c9561b4a540a1f8e47))))
(br 197
(br 140
(k 7 11 0xd659ae49f861a4e6b59b148e94582b04224b262819d3a609644e8c5ba98283598c102e8f28362982b317e5c2cd3fb993bb596b524a2b744e982283735ad06b3cb84384e9acc1559cc4e98a27582414b1105b5d152135acf5e4708eb06aa0f6b916224d3add35afc18305526d6ab8b5d14ea2c61e2d6acb06768f)
(br 147
(k 8 12 0x15554e5e93126670832ac3156693338814385981a54a4f145599834b4999c9f17e5ca5ad61eeab1ec314c12ab6b3da0c16b609ecb22ad6b25f5341acf2e17320b5355a9455aae2ea60df6a68314155aaea98a0aad5333acf5e470a0dcec21560fd06dd358c10e73b115374c1d78e5304f77daa8c12d6ab924b5aae7598afcc7a22b596bc98b33948294988b06fa574306af3d16b60d547b8f71d9292ad84ea1ec82dae1e2ae5acce1837da5ace768f)
(k 8 12 0x242b313ad115628b994ea7f492b2345292b3994ea7f6122a2b33b9f9cb550835f84f29af71830525841c442cf2e936186f2067653410f3c92f2e20c6f23acc3defa87a768f1ee829864767755b684191c8f14a304473e90f4ed1f6127e5854d5297d49d56f6a92b2a2a5e2dec10df2fc494512f2fb68934ecc3d987ba5f61bd86f21c304b6945359ed660d69f30c408ea8741ebc8e294c122a609250f0f7be893618c11d50f6122a0ea8760883124753d8304ba4b59d572e24cc31827543c59ced1ec5)))
(br 176
(k 8 12 0x1150a961a4e4ef5e4724e2ad525f1525451a1268d2a4be11a4d552d1305063048eaa4a8a35723744712168a34d62349aaa4fb7924e27e8d5c93f8c8a90ab5497cfa13d5718230c5f9723a2a53a27ed146afc61a76bd8392f6c32d687cb8c14564e5f2c82045f2fb275588361dec5373e4d64f6b27f3b23d541e4485725a9ac7224c33c9c15c67b59cca8833c9cf22fcb91930c35a963d9351511ca7b97b5c9c9f890d475f3b2393524e4f4ea2349ad5c234a9cecf53a791864644f5215c96a8d238a0dd449d44ab91597a7a9d939ac5b455a322a91a9d3989d49d26b12facc8889f1668124ec71caae24d1d694c3cb8791ac61a0c9da7c2753e872388e89fc851ab30a5548529e5669d151bb9779fa0465cacddd2743b1cbec5)
(k 8 14 0x4ec9d91c4190f97111608a90d18acbc13f27ab90ec1aa8abe25590a960a2b550c1338c12face7a2a2b33748290ec18cdf49d89d3048e0cec3cb85dcce39072635354391c3dd3d059c453ac3312aa89ea748f27338275824743e5c524992a6aa98afc49d6a464274795aa356627449ad44f4f61cb05520cfd567aa914da8a35a25fbeaac61a4e419512ae5a73b992f93f0a92fa5c54458d773222351beace3230ca88cfaa31db588eb065f991216249926a8eb070aa6df6aab9232afb2e2fc871523e91113a83629664649ea32d3c44ab1597eee0c1aea7a9313a609353d9554f6d64704ee74f6155546d6835597ca893d2a51982868553555266a4c45de974988e645755140852d444f4eac19a84189d49aa60a4c54988df64ec7))))))
(br 135
(br 154
(k 8 12 0x275262e453572a2e3c9ea924e9f093b195f1ba60c164ec714d2f882e66c619c5f93897d8c3a8c182c9cf630482a758613db0c9e76b3060dec9693a60acd864b49696b60cbec7430414975f4ed5230460a32a9bd9615653d2dea2c153e049d2d3d3ad7c3dd343054b499395b7662a4f70514a24c6b60aad8f4f272a888295582182544c159b0cb0a8a60d8e5e182b93125e6daa90a630ebe8291c17385979ee5b67)
(k 8 13 0x1410b540d444b4ea276220775a65a794e60ac509ed8e5e4f622a929a18b58b1682464a9888b125ac522296aa60b5d20a2cd1128b052389dac44faacfe51d115492f055a96a225a8aaacff4111a54c44548972aec692846de4a3da4b5aa65b05b3b443c93a60963544c155a9a0dda8cbc62cb60a12d97a764168a8128ea6a764eedea2a3c978c522ac311a549ee22186c5a08c55667615262cbe0a9d25e2260aac95260aad6616949e8225f2788aad3b2a2a2858aeeab96c15a2093ad4e3410e21b49d54c454d0a7a4d8a2cf2f54c158f49))
(br 147
(br 144
(k 7 10 0x5b4b6b0455b74599ba326b3376a22a49ea9583730a9558aa18b54aac20552dd15210a2ad4a695cda6a21545493e11d66ab1122ad52c7147528d22d532b960c74b58a8ad4c1b98791a25ad4459b07165a5554c45b5834fa98a90ddba9e48e9bb5123a6eb058f050236c37d157a3d0d662a5bb29)
(br 136
(k 8 13 0x2c2b355dec5994163a4a2cea35d14b5c92fb0cd451417d67614c97d4c45448e52d2f2facd57491291635b60b35c7860952c74d6be4957da984fa36f2065b69494d6fac14558a2bf5d98d3c68862cd4236f2d1394ee4c42359d3eb44afb96a618a5e5a37504e983793166b054f8470930914985f2e1069d2967ba448e672a2a2839a98992a63dc153a2a75f5c953949dcbb92f5aee654ca993b052a697aaf1a13a4b20c4d4d6ab0c54ea4f4e5f59d6c52f4e82a4a08c9574e87151baa96ab233056395d262ab0f24c553053260fb933a96992b4433833c1561cb8ab0c13acc482c951eb3a9860aaca90c14a696979242cc31d4b4eb0435966dd55d46922ad7b126bed4c11d5614452d578947acdcb8b)
(k 7 9 0x5b420459d74f2c72f2599694e58ec10b6d4ed2d116229f5f51e0aa486eca5cb192926384ea649e9d44eceda224c585562ad8f49b9c54598c15c8c1b08bf52c46454d3d83056385ce962ceef512c2a7aa66b1d)))
(k 7 10 0x1552acb6a6452cd4468b5969bb291215d6faa38dd0b34e9726ea66822cc34d146ea7e811775eec2374c1be9d66a316a1cfc30cce159bb99f16b326a16649d0d5a4d552dd94c649a98a5495313345b68b51527dae8609fcc52a69a2ccb6d4c29d8a5ad1454ca51a52c497162acf75b29459f4a08ca64d745368a931519c5acc92919a2a6a232815cf1aaecfd3b11)))))
(br 93
(br 139
(br 95
(k 8 13 0x18246d4460a5258c875ccd4525824cb140f769b597d0c13daeb4bbb8354deb331eaf2713a122b3232955889d245aa47d6b62d7259c8324e276b18ca542449558acd82091599194aac44ea42167b4a5522d5127b493513b118cb0433f45304aa35ae7a67307952915588315485499424d4a43b1d8a2349a8468552e9ec6d42d1436abb2114a15129a34a523aa57229452ae4ab0875c956471725992a5d07f529664652a7360e44398733f8a2d8e3e24d27ad8275068d169348f25ca941753a13a37b1a4e39a4cee16b0c12aabb61b39641eeba0e69360a845c9592e66a244c5cec575ba738cc7d2a23451aac3f906578f64f49d60c440c5a8a0e0aa554dec5c952234c50995d60a41e22550ee265669da28551265498e793f850a3fa362c39acd2a274b90454ee9d88a53271521fcc549a1eb6b5)
(br 89
(k 7 12 0x12112956d593c88ca460a9d1323ca42b904a98e0a0bb05232954c962a985513e951276ed6713f453dc144f89acece6b14e89ec442e850a335d4aa6572c10b59394a24e3991d6216a52963970a35291eb68fb1c4f8955c9322547d0f35d04f8e74537a6456e4e233490c695a8a253a2355d2c452a664220a7b25439a641cc6fc184aa1489ab9673da7d82d5)
(br 131
(k 7 10 0xb520ac12622e63ed515728b0560860ad687295ab430c118367a48c130d733518a44821d77888319ab0506172c30c7d6d867b1fc888896098a8723aa412b051054acf4dd298a1a6a9528621d3b23ae5aa5dcaf13a6ac14b3ab6264d68762a7c4a9ba11154d6d6316a528831a73d96b5b46d4572223892225153782d442b34582d0c17399328b948cd5822526511a12c8749a7461ae58a77)
(k 8 12 0x5d15e63a7f7b1aa890e63798e254c53749e03b172554a9742a5ba19d837b1ba0ba235c9aa890be5c6194a448b90891cd0ec10c143b552a30cd56391c48452ded8a295827724228521415824158a2c657b540dcf624d5e454913fb052a444c52c6d56381fd4b5114a58aa449b074320a588b111d8c5880ba7f52d4519cf9cc8283ca4c96052a0c9312d3b05b1b140a54ab06fa24cac854df623631594452a49b04922876318a6edd488b05422b30529aa0941beab2a511a62c46a2c33bcdca88b94e8730b95ad44fe0f644d45aa16f559cc5a9124a93f27572870b1adadec36385cc84195822f69d62c14908a9464336083cb5454f2619b04fe13ad5232466a2c143a542e6b218b5988854b760a6ab1d061ccb195b2228916a28c5d3ca96a2b910629452a84e620c934e8c329572c11521270521d3a14ac35cb14ef1f))))
(br 131
(k 8 14 0x8d222a91293551a15e354f639afc3563f0562925286c11598aa0ac54f83169b1154cfc13b238c150ae64a30409fceee6bfc8896aa389b389d306b2b98f84a522c50ee49b056620ac14a45dc82d649d60c953e157674152920a4ec1ec8f054e9562779110e5f8addb54b675cc7d53352a22658a12ad512a6e8fec10994fb160a11ab918a255aba718b0506198d723745cb05523546ae3d3eab9a8dd0fec51aa628d2b30c58292d61aa65321)
(br 143
(br 99
(k 8 13 0x79224273415697ed51359f8a53fae49f94a2ce9d48b14295598e8aecfc76ad8b3c75352829adcd5b2f811128cd67e9d26a48ab41fd725aa54d656caca22629ab3f41e9c2bb114a8ad272bf3169ad6d316a8549ab352d69ac743382248e8cd75354ec45baab18a2eb6d5462223ac550c5ae3a88d46ba545439f8b15666b4d0feac98a5656a059ad64e24ca5629e46ec652246562322bda9429bb91c8529277534b74a9893b5ad55305)
(k 8 12 0x1590b5d46a6305532ac60b56b305167485aa6083cb06b2374828576233f1dd0ec18c859e7f454844b54ac329a28cab3d92d52afc528529452d4650ec15ccd42d753558b5a8b0522230423b160a9d052dd69ab99f8a6c149d883644bdb4e4782a749c8bf4445097f5360aac59e3a2fc5f9ed1a1876d52ae66aa9276182b19a8c110548532c5a99595dca0d4c5668a163cd96fb59ce6a2d4c104ce66b6c5a9c14ac961b5862df559a98c518a8d2c66b3b4e8c55c89dae439a645de0a566769d1054ee32c11322653a132c560d4c9c88d1ec23673670c6bdd6677350991835982831a54aea648d9dc85aab3))
(br 135
(k 6 10 0x30505c9cd48888d2549ea7c04718d0e95326a7a7d83679aa9c49860cee924e4517329d13b93d448c89f17e4ec19aa861fe63d2410593a4cbe3149d24ec73bd4eb6314496ef3531631cd592c16ceb3)
(k 8 13 0xd518aa91824844866ac118230642c54f84cb05523544858a9f07d4c8bea658aa99ba9c484266428d6a89098c2c642a96089f9698ec1446aaa20b692e5832162817d8b11456b6b318e374b0889a8ddd299088295360aa4c705760ac1908b910562a4c4860aa5639de6e23aa5222222b950cd40ab82a96420a51ddec2970b4f56e6aa9055a45ba29291122b5242855281535daf8a982dd46ed44aa294dd4c4f24544394649a953ac75f82c48f5f1971bd27051329dd245f6768295116918dab3d276be9517fd863b2117e182a8c86764960b3529217db0aa3774a643430bedd53ba484c6bf111fe0c16adb4106474ea44ff88c16a62a2516523060b119ad6d6727)))))
(br 97
(br 85
(k 8 14 0x9acb45791aa123e8c91526a46c7d661065449ac65022331144c7d8e17d59e8311081a08a0c46329a98c409fc04724a35034511146c562e9d09ac84b39692d11a3fc84f220c2f7173dafc47d7e41a941251a17d4a892a221cce5748babb4d0cc9b66b393c9615365a7554ae454882c8488c5c1fe2f5ba88294f25a53b17a19052862e443a56a317112a1b1cd6102a889546c5c4452aa98383fae49515135846aa26b0f21e43f913511895f4340c5d1e1e49919540a7423d028908bd6cf20b24097d3a44a34a959ad421d5a5089aab4888e2a135905374888e2a1418a520e26a7541a85522741c88ecbd057fd0cb3a3e23c4153a7b8bc641324492e792c4ea2c53aa959b0431aa61ed312421fca98ba957e09d08f5b8ca6454afd66e5)
(br 157
(k 8 12 0x29546135b0ddc21eae33663717773fd6c1fc5e0eec7678bafc5dd6f9a96f909450f6c116330672a94844d546e5b38e515217e7f72d6c72a6a3ba9959294a2cd44095b0e6970ee47b066a04ee958b3d9fd4b612a24a9ca151a0df5025b5512a3795285c9dcb1aa281accbe2f1f0c192832b063e2a6306cf1f549052542fd8a810addf6a2a509d62d645ed3a2e6a22cf7da2cd62f071024153a52a6a1ac7b0f6470d62fca8cbcf75b0e63d9822329ab045e233a723c731a74e9194d4e67bb1d9e2e2d48baa48a8692b3458bb142749687b4a9e5720fa9d23caba2e5760cd60e315352fc62a3c103a5be8a8ad4ca91a18a6d2eaa69dac84e4da9d9a98e3eb3)
(br 165
(br 53
(k 7 11 0x8ba8c90859e6aa1b1e1e5441fd6aa689d1594a902b56ed0e2e8f08889d9ad6c728be2ebf0e58b8828fec714d5c8b52e51317a882e49717a1c7c22e9518e9312a639a816d8bad50293019d6a7b8ba758a45cb909aa2eb3a3e0deb65f3da751ab3)
(k 8 15 0x1274311747e86770a52a62e0a3cdc5eb6bf1172485ac5ca0c7d0211a4cc7c975cacc8f9378b91f6391f18a5497d5654d17c5d7e0bcbfb985a95251c5c8b9b33bc7c0feb52a47296b9b8bafeb62ce9d1124e8a913ac52f8bb85d25561cba744e8ceb9178c134e4795e9db38b502656ac52a4ce16aa917e5c88a6a178a9314ce47adc5c2a4ce13ac126ab92388baa45c89d60cd4be11f17b3c3c4eada2e589117cd95c4156ac75491713a2f62c7d667b0c7a5e2e45e860b7a5e2f1f26e4bd0cee31c12e528a5bbad482b046ea062f434784d64b0f09d828b528a9d304ba13a69304f31709d11a629742e4ee08d2f9ec948435c9df2e1120dd3a7b239e62f5b09acbe1e04ecd572550975ca243392e2b9453051eb58bd0c32f6da988982860a242758a5d8bc7d664b))
(br 173
(br 53
(k 7 11 0x41c3b8b9646cf1f18a8a882a5e23c466a8facc414a0d743060b358fb1ca0a6a505358f88c84eacd8a9988b94468816288387f5fdec57a2408e44c7d2a19c4d48e7b59ae45f96117e2f97566c54e84cae5ca4442b51288a05431518f840a757e7f1115c92940a34564ce25222b61aca0488e6d7e103298385b5264ea04274ce9959b156b17)
(k 8 12 0x47c8fb04087a9a0b1f9aaa4608bf889670c59fd07538fb948f84a72e65eee97c4462c55feb31325192a548b5948b1222990c5bd96aa94a44c9194a99954cdcca6445658b1517ee50af8a8a8df62217e7f132c5a097594ad5031704eb15155984be0b1114554c1c5158213a75535720eeb94155259c7e6a054c16ce374b99ac7d8e4d42cd322eeff4de9b11099a0a6a4de9b1f728a959ca318a8310e1dc13cf7c7827a74c797a0c8f1f0b3ae4c52f8156ce2a5467717283bd89d16a8728c8f0718a2f6b9549ca0a92bcdd290feb911f36911469ba815aafc18a9d232c12e863ae512252a917e2cb156a1825d2245491ab5af85f13a2d8ee2e46ea6a9d3389d63cbcbf23ace2e7b))
(k 8 14 0x30460c7c60c1c8fa0e105a8c7c9ac1d2b2111f60b942663209db3a66224860e4644d53a8d8f9feb323e13547c3c82a429ac7ce2c712183a3e484f741c4863f8f3b8c120e20e3b9aaa49a8b983c845fb96ce26a29ab954c7d8e115a4817d32afc750590bfc4d64307132276fab098e13b7d11a1cd8453552c7cbc7d6611c909499797c465054e860a74b99a86b4bd8e28e5865f4917263d83352fc3c2bd3a584b926a8f15257e32c787d9c0b99ee2cdd14d5cdce2ebf1822958e12b217fd3c4471a29b112c91d0d6777f9615348c94d54e84bb98e6e941b08a9a6df4a682ca853da8c462f371524a6422e4a2b1462964dd8b890b142a6a24a4b9c5d3ab99ac1ef67b)))))
(br 85
(br 84
(k 7 11 0x24c4e9ec7fa5c035589a50a3fcfa8f09d10675829393c9625f106274b9d1c6725b212792d20c19c9e7506d4789e898289c8eb1127299075bd9a4f213a791d4449f562d10675442f9e4ea2c53a2520d2854e60a9d6e84e45f3a9e425cea1d49d34c14b160819d4a935ab1c10a6958818dec3ace4f74182f9d4f6bf)
(br 70
(k 7 10 0xa8a1479088ac4e639515072dce4e8f93d3a4645ce4f112227b88ba74f7b9b7522bf05d50c1cc875124b2d5a8a6dcc8ea8a694899903dccc852d2724e4690d20a6a7408f6a29112582a22b53c88e92594a441e499359127301b5265d1fe3f2c95903d3d934f221f675cd274c97d3ad1)
(br 49
(br 161
(k 6 9 0x8513a2752209ab16a893a056ac70f20ea671123e9e5220d6811022ec156a04797a44589cd3ad11219392724f83058c5eb29ae647243c49a6b171219798ba38aea437d51e3b274892f23a9ac15fec1)
(k 8 13 0x11109d3558e4bd831713a445496084eafcc5a76c18bd9c1cd7e63c7c306f6344c1bb8b1cee2e357630b9b0cec275a22223d60bfee63446892c3992f9c8734e7561cc97ab339bdd8c275a254d7f3b8f8a719c60ce45ec3d6092c60bfc0f4bfbb860e9c96e8ecf3b83cd41e526224832788baeebda96d10998a88be2c2b48b04ce3444e8752c522c10d127a7c0893d90268a749ab0522c72384887910241924476ba8ba653ad11416e8f227a1af1e9aa8f7b52d3ac70d64183c9ec834c91114c174e6174d66d488912966d49b04be1ec9319c4712a73036a658224c834e97d7e0e6bf09dcc823ea78fa5b444ea0aa589d2a6bda9691278792969d2fb1e3f27))
(br 140
(k 7 11 0x122bf122214a89e5aac724e4d45fd64e6625350be93c44ea514489727b2221ef5b9ae644960a4d4eb5d3688524e8ba221b66a916e89ac155ac1073489350db116084eafc4eac6c708f3a9121ccf62229d26a546230548b062e102c720a48b04638475222fdac90d1c214ba4755d369494ec45837309d13a48976fa0c16ac5ed613abf292c188d6e4e47)
(k 8 13 0x11d31e4bec64146092397b5c5c3046a97d60e0e8f2108887b349254899c3d9054197d8230425f174153a7b04d726226d69d8b9ad8e21492a4492891359ed7f5b033a443387309935a04832fa75a220a7b0b90e6991c899275062746b3d88b84cd563a5d0ea58cd4414ea36a3a5253b114899c358a10da9ea0a9d418ad26aa10759a9b5225f6085ad44398829352ed7435ab522c12828290220bb73d888b05069d638850ba42899183393aa44139489d5827b22ea38408d29da48919c9cd7f73)))))
(br 157
(br 98
(br 53
(k 7 12 0xb14bcb685b6c28d1ec844d47b0f06a972972f97e2749f23c5c234992f85f05aa05494e982993d93f2723230b45097a66b3154ed9c2b33f25f0f1322e56a26a81488d2a6482a5e7b27d3b17239054d64f5b0516b33f8a82a28a9a53b9d2fa2ce9dacd162f07)
(br 61
(k 7 11 0x9962d29242ff0814eb5440982949fe3fcb0c9d672bb1f909040b2814f90a6089ca043448146cbd3a5d1052f84655b1b893ab6810f97c5ca9d1a0be9d09d2fa454a16193acead89cb563e5f23e8f4c9e423c9399c5aab25287d32bf)
(k 8 13 0x53c7d3f41ca54e8cc9f43e9bca711593ace16a393563e5f4c9cc2e5020f2610bab94c839da442ae562970a5dde2e2c37b2f76f0bd99d7f771bc19eee638f8995ec630de2396331c5cb6a828a8632b3638bc1ece8f2ce274c182896a14c158a7c27cd5608991ff052fc6f25c59d629fad84c97c8f26ab5aa3270814b85897ce65444cb044f7b2a25667e638f9175644b73a0f5830511ebf8396c58a0a047a9a2e77978b14154b8397b5ac9cddc5b561318666c28f18f76584a6db4c4e9d7ba5dbc2a77d31af72f8f8a9ac42c4588f51e564273a31ed8ca091a9d3187952c1ea4399bdc7c11a3d504c611e7903e9d23c5ece4b)))
(br 96
(k 7 13 0x9ab7458ace8f2e42f6952b29a9cdba8eb545ad218fa2e0d69d2be47d49466f6b127e6a2d67fc15350215325f0992f95c9f358355325f3ddcc90a6b1f939544c9354b97e3fd4e3fd2735893a6413a959ab54f6474d5564abcd6ce13f178398c3d9fe416720377b22562a9)
(br 104
(k 8 15 0x3da744893aada7c4a53a3c99d90ac49689d27c41e5ab1ce86aa768a6309d2f84f8813ff329d544d60d36b4d4638f84153e77adc9c416429c88fd148fc867e968bc853a8ec31f56ea248456d2f9c9291ab351ff99a2a7412335a291f3fe433f4b44f44750234d873aa29178383928a533563e26b27add44d6514a2a5f6d12d4d551ce85196282db551a2c1c9c8914e68a275779396b09d1e5ab7925e90d86a31f05460a7793d6c9658c9d41d67102acd44272791ea8b3527e516ce59d172cf45839395166a45d07a891c9ca5e47e8b7b57cf68d1fe3fd32528bda728d3fc47a94b64d49ac7d5b2948fac4960f2d08e44ee25292643fc624ea94f6a9)
(k 7 10 0x8ccd423cf22353f23f514bc849a91756446cd74e26b1fbd82d31da8a7f6159d1f90a1454890d84b3d166a8c945274645024ed6e4e06b4edbca6d4ca6a73458f82754b270a3a44488e68135a356a12717c845089ac7ef62c481398b115d8fdee42851022651e4644098ce61027335a75aabf))))
(br 61
(br 173
(br 147
(k 7 11 0x1fee505d6fb4594d241533d60a8a2958e3142932f4158a9d28ab9888276937d5a45f8204bfbeb16eb4594882dac2248e52d8a9d2fa2fed6c16ac5c2e5392e675afa528f89cb14276724fb060a18a6a983a71bd09ddedf44bd4b5ce9ea25dd6ba297482a7e2f35)
(k 8 12 0x11f1632e967182af4fc5c18e931115ca65820aa4fd3515c7c4e90560c5dab192725a9111ff056087fc15a222e889727fb44a6a3e415358bb1d4a1fec11117f8794eb4532a901021f5ac5c102b58babd7e25a15f1b9ad3a12c82a2f5143ec624b1143dfe77117b6917a89179a91fcf89ac450f7f8ff43cb1c5f2e4450f47ef65f68a343dc9495182cbc17e5f157f9351059addc4c89d0fd8c0bf414bd325de0b7b8f89f0d6304eab391c27c6e17e13a1f2e97f2e0ee2fa7413a992fad49f15ddc5f84e97cba2fc4987717d3a5d1590505f4e93207d1b2f2fc8f63017d1abfcbabe2ec5))
(br 189
(k 8 12 0x14d29b3517268cbc97b3e731598ca5f63242484486b32fa494d15217d8a4569b2f2435fb08b918c4143ca9da28d92bfc4d6aaae82c2c1bec7418b15a0d25320aaa4d8335829212426726ac1135828aa9ab3531f5e471aa3984f63afebf27060c4532133194ea520d59ab046a8d26084f4bfa762e5ed12c65486ad7e32c787d9c46894cd5aa2a290a34549a45dece8aa4b456888a9a48ad158b0715927f451b6222751d24f416a862b1ca0b548e8c549e83833a92128b111599fc741aa9d62a4f414c84d58268d14555515f42a62345499a74d64ec713a2a36b5658290b560b1f)
(br 165
(k 8 12 0x15df4315614e9726709d9a9830f17d43e2f670d1549a565d8b1f16918a8f8b82762ec583e2c494be182638b931e7a5f8b92913592c3c9a98ade91212d6a151b5a34a99ec5ece33aa2b449cb146a8d14688bd9d8a4b83ddcaf817e5c60abe1112358ab52245f678b8b922e3d272cbd160eaf13a19c3ead58a2e4518cfa7225aa3546731c2658a275aa6383494ad5b4a6397238b9292aba74274b54cb048bb1cbe485831ab175f91d5063f27)
(br 143
(k 7 10 0x3545c9396a99c264aa2658a730c1b097220a9099c4ea3daa12a4d6436112a90ae469ea29cb54bf7704662f51cc8aed348eabb51b0d8c5091a272c16a9211aaa6cd46a99ce60c120473612e4316ba183a7a8a72d5bb9191510e6c14e5ab990666a3174d73f7d081265a51c9396ad86c62b26a26b05a8882d768327)
(k 8 13 0x23b0632232672ff3e73182358d55f8c10c16aaff2eaf1bab09726a84f53a5d2a2b5bb8d531c609619797eaf1aa5cb225a88d39e7f2e4d49ed8462982b934ed52397c475216891d20b2154897c549fc7426505979832162bfc888754166a2a48ea0ac511a13d8ad50c58289ab06b0b04ea4723a3572a355321ab558297c639396aafe4205a582476a8abe26fb3d27a31c356d298e5c8e31c1a49dd3b54be0bac73557f518bc9c5043acd63211e2653ac5306224644e84eb06321826f0c1828ea8f25e2c09d4687c5e0c1a4a8b7d18319258c118a9f0d51797c27479629056092c57772a212e5e315056086ad246ad46320ded52fd05a2854cf4b0a635113f45afabe2f6711709da2a428d6a890a8a8d1052be2e90aa5a22a44162e695158b07)))))
(br 165
(br 37
(k 8 13 0x608c55a8316da4994797ad88d2244698ab5b3c5c929215eca2d9c90dbe0a2262f070c50d146c961e514c11525291a609ab3d8b86898a608d130512514c15ac5e8618a52848d451a12e5f1df3616a6b0a88f341629752717ad8d1305391829c844c5e86630b9274416da8f29da28d1218285cd9e2ec583ddc50c92d9e1e05719d27970c15488d2235309723d6a9362d9c344c5478d1126c14488f344a5033a4541cba4d6b438b917041517296da8f2a2a768a342b321829598bb160f8b2429495722468982b58b854cd2664b6d4d836b0665836baae9ca097917489a9e3e3e31c41488a44efa726abee5c2f92931cef7734e45c304c548e9efa26a18a6b88c5eeeafa4eb727)
(k 8 12 0x14531b44a2b142360e62ae42250ad52ce182a90de23d26c58f837d4c8ba52932535b50eee5f0891a24698ab58b85a9126f28a479aa93121bd9219c98e0eaf0c5be88f344d52d26899c8bdded6485511518286ac16d64451d1cb4143f07978f8afd1529356b72720e18a778b845da28d13a9cb152605f170c512ed531ecf0f1453153a6ac1cc623449a2ec509ac961e2cea198c3153a5aa4e2f772f841c2fa198c3791105f1749b155e15cc288db49bc51a86133412363f6b11f23e2f518ee63145628c10dac54e8c122eb551d7e5a56b28a949825f2d6ae8b5304bf8fa183162f7757d350be094ad58b17bbabf7dad85a6bb418fa4e4e6b))
(br 173
(br 53
(k 8 13 0x393bc64c526445d7e274556a9728d29a13a8350eee5f22eaf04ec451562bfc2762e214a318a9d4088fddc25d8aff34eaf8c1bb947275891920a49cff3b917b3b153e1fe2e49e45d2ec513a96b4ec59359391143dfed14683fe0a5895147daa55087bfc8fa2f7768a348b8eec509abfcef5f0c7d795e14988a2ac57f91f364b23205f9a905a1dde3e18e4727c2eb4520b51a1ddc2a98aaf8b85b55197b140be995f58b157f95d09da294531e0a2ae9d6ac5c2a3175c875416733593dac639aa609172728bcd53d1494d5ab272a83564ebf1fe88a3e2a2812762ed146898b045f4542fb29a49399ac9cb392f53505a4c3c588c78a9a74e93e102af253275ac5d8a93)
(k 8 13 0x5748fb545f2bc9aaba6ebfc2a44084bc45057fa35a222f8b20a7bbfd8a5dc8513ec16a86f28cf722e7bddc3562e7be2c236be949352bf3f4be0affcd92c45d1a2c58a45d7e18b17a284c95da6c7d722148bb05aa1a2a93152718b157fdacbda3e0a627408d541967c58409aa8d1025caa44f829a04369aa832fb16ee3149f11a548a960858c558a777f810305a8aea7704694cee9f06f40afc5d4bf1fe14d03053b8774fb14d593d4c5f8bf938d102fd4e0a25c9f5889397d7ec5409112a4c10cbc14bec57f8bd93e850bbc7eda7fb05aa93))
(k 8 14 0x6a8d5bba0b1f1a2a48d55cc5c5c8a3a0a8eb04d14c97e05f5aa99416428b97e86265058f868a642b8ded51424a902274b9588a3b04d14c97c264debf0e3b5642c7d0c8f2706a8e693c7d7e222991aaa1c9c8e932828d51cc7d83190a7a8888a74a722e93ace2e63e5f0ff488a31fe91ce9a47f94e47cbf2f048d4448a762f456889d3545f13545d3a6aa3f2720ec586962c7e735fa34266328885f8b8bed25314742925f4cafb151222658297c85fe2a26f1329888b933775a6c2bf11a4e9214c899378af274d54997e4e3fc5f7171724e575fe7724e2d62e5fa185051139a6469eeec589327d5f17b388b9e424cf244532c10bf4cd142662a8b9a60ec5)))))))))
(br 157
(br 97
(br 139
(br 154
(k 7 11 0x155ac9a131552f7019545b7dfd96516870f2b2316c2515612b39930f6da18cdb2da30c1d0d0eaf2106915a390a1c49744aa9413b458c8cab1608409e51904dd2a40974add095c666aa509715291a409b4a897dab967a2c1d7309)
(br 82
(k 7 11 0x2652124248507242bf2de7bb2d521fc679eecb41ca9ad22c353908a6ae613374ddec56472a6cc58a89917245c94b7ae68fd86436d19929a98a6f6955e122fb612db590c182ab369161409592c31d5c91f5790d0c56a9a8e9654747247502536e242456ae6820b98f9fca941d490b8e1d57a1a2b1d316fa5348f1c507316b351)
(br 172
(k 8 13 0x8c96d34919d384ab748a9caad16a7db2856a4b15424e546ac41bb45a1a32b696d464a295dccadb43d688aa436d31484a8b4324319b28dd1f484ab6fa0ab97c546ec2450d7d5b59367a2b2146a64166b537412b436eb0643051425c85a983218291548490dec6651f1e62a90db44868b191998495d908c3df447f0e16a6d304739926f8355e8b434c915484495377b16fc3b3222e436d0abb068b1921e84830787a9a6f5d909870609df0e304739955cae8bce1d93cee0e8b43589743f96a4255a425ba2b6ca11f56b135d374ba11562a7484b7484ab6fa3756d084d15ba31460e8343ae8cc8f315486da5d143242c5ae9ba2d55b65121a1884b76320fa47d3b1562df5324252118b151095691456d9428343ae921b69092af21ce97427a2a41c6eb32b68e462b0a83d5c62adb15079572db1531a356281)
(k 7 10 0xe51ca692128aa648a919849cb410b530643050c54c879304a8abab990c74568dd1ba450adae9ba213a9431f4dd2b6ca50ccc8c43162a7915da1a3309a085255a790e3218e9432128fe240794cad58a9d2861e612ad11984b744c56a6e84bd32c58ac76fa81))))
(br 143
(k 8 13 0x15150cb48a2cbd59b6959a8c548285b551bfd662a18a9d286a8ad6830f20e1cd66515532cd825490f2fc519673157ea99ccd43052a5456a33a9c9e58a182acc1460cd45a98a252c5272b9c391620a50cd5836d3682c516286b14d5835d3e822a94ce70f6d5445b672ccaa25f612b911614a813c825d6679073204f28bb6b151a30422c578b27218739ace86570c19a9b5bb2109acdd2931256c4ddbda1528a9264c5be8c526e6bb73b8589299ca9b9b1454eaec4d66e94e8cb6aa24e66a145be97c9ba6ee626a7707751a8a9bb7edd160995b94162e244e8a55cdb41b57e62cd6ce26a871355cd5a4d58a8b1512348ba6afea6e5)
(k 8 11 0xc5062ac6d2a4cdc52a5231458a5446afcd08b934a6e6f2111d19f5359855ece2cf799caa42e6ae30673252cf1d9ac1c32e5e29e83854e86a982cb66a26b7b54cbdaa68126a8c8b7cd5ba62a2c204c60cf4091cab97ea6162dd2a618335bda551f430a1aac6ea06f618a8116f588c1dbe9e8f45b2e420b567cbc5bc45b3d4397d4cac9074165b3508e4796f1025c91c4588b1ccd6a397ee64153506b828c53066a3d16aa5a1c85670f)))
(br 101
(br 89
(br 147
(k 8 13 0x90aa6470485729f2387fa64414ff2e4f618b9f39a94bf732425ded652d0c09d266e65f3d83dae43dbfd3e4f4b9d24b9a0b21cf811d62529dd46172a534684a8a9497335a5dfcc59735ed3e2427315190864e4291b097141535a287b27a90a0a737fdccbe0671854595f3e16190e1697a3161496439320a90867434785267b1523a476c2a1858b067b21bfd1c408735295f27e90e4c84951afaa7af239090cf4b15d45f673d252296a60e64712f272147835a5e1cc6bd791c244e64584273e8b2ae96132b92ae7a1414090922d4baf15352e1e5e5fb991704094a73d7cbcc3c8686cf08b33867bf8124ae8b2f91922e9adfc9adacee22e1ff0fb8ac52915784cd67a1530922a43ca3b8ac529978a92fa7fd4d35045d14abb69933dc5e0b5b)
(br 131
(k 6 10 0x12984a5ab1048b054e245624f98c2452d5885664b394b4f2475450a31e64b3924a87cb5a20d651c75050b98ed449e94982d7d6a8d135948bb8b8b91292e5472d8eaa44e9593c90f8291745562c5)
(br 135
(k 7 11 0xa923482826686b1b8cb429d5b04ea967257e8b732df4397d242b6472e6ad97cad9de5f1711a0b540db4584f26895262d954a25a2a5835f25ac50c13e91a62d9446d6562544c52feb9d243ca5a2d4d1a883cbfd8b6125ab69471e82fa39c3a3cab52d0e0b211b3b79059686ecc462d86422ff6f28aacc64b0c86e623490d1c3c922cf054a732d8286d11ec53275f908f457cc590a968735)
(br 139
(k 8 12 0xb126b592b29a98c4beda8c983bf8459474525e9d2bab9ad89ad7551b991c8e91d5aaa22758b15058aa51997828eae5148236e85499ac24ab868d5d1e0e640ac68a4743d102a55c82e84e8d0c5b0a042d63a1eae4d630f730393984c9ceaf430e62877dabdfcae1cc4f85f9323c628c5d98629099aeccd7670e62a4c516da4e4c4c98bb3218a318b832b29aeccaf7f0633993f5848e31535b3873156430519bc728a95eff73b789f9cc8b3151926a62d9c0b5a8e24814698b7f151ab823473590f335c3d0d9e26446d4c3151950d67358c550d67aeae57721)
(k 8 12 0x8d30446cb42a60a4b66a3069f12f0c1a368ab123d6c58a5f739fc64304b152632132a9cbc48ac58b150d62ecde27c8e51d1e18a7d0f23082e8d1a25498a850d6b153854ac431b05a8a34157272d0fa3151b490c15490596cc498cf6fe27e4584faed722ec53d7d6a8d0ee6270622e8e07ca311a8b5393f30576a90b11e92d52b16ce0829e51b6d0a8a360a1cc5f1bd623d03eb05325a5875451a5717bc38b0a36a211b6d9fa96e721)))))
(br 81
(br 104
(k 7 11 0x1aece8e952115bec76a24951d9ac1c1dc8b151d1a874997825ec255c1458dc482cd65a2ac47a86d19dc9aa2c47835d3d565ca7e430f02425752aa6f623b5523c4854aa928a0ab67d9e428db685e693212c267c76a2525454951d20a2351d67c86861eeb7a950710958b3e6b17015773cf84256252cbf5e470a5c5a3d9e59529414b8a0b6b0653baca82a9482cd6b727)
(k 8 12 0x56527162ff12223248d152d58cd449d63210409dc94aee4e2c2810aea4a3e1e1438cdbca77faa4a8877878cf938992b6274e24da94a18cf93898d648e87152d26a2818b84c9626f08990bfcb7ab660d5b2b90f538a73ea04379673ba2e485172b8b89dd0f098d464317b78abad976a554ad493836c3c2ec92d6ecf079a8a51073a94b3554893cfc7fa4ea59083b87c8f20e571438c9ac2428fbfacf6f0a59386b25f559f95749cb3cd6135b13e41d624c94abb8bae494972528ab8a93515c516869a9b490a662ee5))
(br 161
(k 8 12 0x21e4fade27e8f0516f47860d1e4e8bc84f710f6893610f59cfed155d8c5893e1b4a3aa42e9fed15590943c849b69a1ee33a6c4855658a3c35a8e9f6e92106554ac43fcfe1ac87a4e7f68aaca38ff49cd649cfe9f60dec2761e304aca6a9d182b98baec4d92143cff60d1e17d585a30f136ff242c192e3dd365dedceeb392d16f9ac64829472ee43271719692d9a85c91ea508f6099fc306b5caee430f4f85f642a2e1c4f956c10774d90f49d575b1574dbdc359214f81aeaf2118790e0d1e17f82d6d57930c128a9d242b94faee2e431724b956252cf93852b3c4eaec133452e92152ad45d8a8897c3c859eb909709099f0ea8aad9e818b829ab94dc5dca21e8bae452ad44e94ab116a2e62e972423c9ee2956a1ba9d1fd629b21e18259d2f218baada273)
(k 8 14 0x10721f4720aff28e465ff3f24e87cd42c3479397f8788b29e0ed139493ace4a42357f1d839ca5ec0f2a75abfd2718a1634593a2c589092a2b527eb790967ae503170a590849d4aab24eb98bb942ac7bafe4e4747bc9c8390745e6b672384ea3b610f793d5445e6b672c83febe1dace7f2ce8e8ff90a3490a0e87a2f3511755c9cd6136b120e31893b3e2eab3eb46e673068c5422ede3154e18262a7d77217f852da32583955040a2cfa6297d8b15584a2b5b9381b54ab92ac4f8f7a5893b74a28a590b1516818b82ab355db172712553c1c3de8224a8d16f3dd03410dd90c16fa17bbf97f2bdbcf713abbacc5c1a30592a2a5cd7d4d498862a7d830590bfcc649c4960e93b445280bea545aec408cf52e2e4e29cb522c5bd620da8f53b45ff212deaa91e4fc6798b5dded3623d31a882965ecf10233d4b8b93c5ce753))))
(br 89
(br 127
(k 7 11 0x12718c5644ec163241552990aa13a6f54ac48a91943e0a5740d6a73ca344687a5c54b6790b144e4b11ee3224279060a7f214c9cc90921bf9219f9eee60f64cc66ce2cf1927e608c1b3c854e18283c9427f8323851cfee6514a4ce6cf1918211d7f3c8c1b3c853ed5)
(br 139
(k 7 10 0x99aca34bf0b15fb7493b042456224e995a84885b4aac493a658345135588e62656a0ba9926ab160837a64165325d2d49f62a74465321e521628471274c9543b8de9b2a284b1226acfd15092a86f5ad5923b3535a359eb914993a4227d821dc9ea429f1ec126a223b69938b190976d624f094854a425212c44fb066ad5)
(br 143
(k 8 14 0x1326f23b6f14147696b9151bd846e349caa37b25b544649cdedaa5fd3994839decb08a2e469b19b188d264235193149ca3237a64b78d0ad9c836b547211a6d25dec4657bb0aff45d9d6462ade5c86d28daaa5026766266e7594a4e61b48d5c8c5265ab210732e45c9bd322345b543469b41aac6dfd6d4da869911507345c8532c5ac86a9b46a9529922a90b154b53090b3d72305aa08d67ae7421ab512b3451456acfc60ce60e2cf3f8e848a7290a9420a770e6bf48a358b35)
(k 8 12 0x58905949cc9aa745261241642d51aa1243db06a326a9184a2a28b05526335b14aa9882969bbdaca88319cc3cb55837d90d0c5453d9081e4e66ac86fa465455845cc844753a67ea6304b990df4de4144158a9d2e415e121327b90b554a2e490b540b9cce9e436d0956a9215c9ec5fa8a2fd3a2c572919adcc2e527a989d14b530a5565ab212b214ed590862dfc5298aa497e4f35b9896ac4b5242c509f60a7427b7d968cf2966a4d642b914a9a97d30627aae7990b56870f252475591aaa59f9050d584a73251aa2e65b1d4a66b07))))
(br 81
(k 7 10 0x4d48b858b753f0711772a6c14add0ba1b47b4c8939651f52ae52a2943d91f378572ad4add047e9a952e68552ae552152a51528d72afc1ee6a26d4a31234a4446afa0f6919a82b71b0952c5c488319f8dd8489117e993cc852a49d3ed5)
(br 161
(k 7 10 0x5ba558360c84f70a52c5820d77706bc1a7c304e77b90c5c484e60e7212a4e5a9831c845ed7790c5ce53588bc14f70da62c84ef1f07f0c68725a952528ea7e6a1dcb3b562f0703ca7d721625ca7ca611772ac48bb06b93985489d8bc14f7263216281e5092ee9f93c84b594a8490990c5daa9b)
(br 169
(k 8 13 0x10e45b141cb151ab217f86ac861e2a49ab563ea71615564e56436cd63ebf24e8b98a152c58f85947c2e6b3175fa6c8f927395175f8c526a953944543e98a6ac85fe878953963ea709a94b219393f8fafee625517062c864e5ee2f3708b9086d8bc7d36732aa2864a8b82a54a6d314628c5399aa778f88bdfc8b909263216acdc1b5aa2a58b1f4d8294c5182d590bfc316430f1aa394a962c7d4e00daa13166a52dce4327342534da62c7c1bab1ac95152c5d7e53)
(k 8 13 0x3dd170912358b1f41c549caa712a72917ac8469b47f9aafc8f935549ca036a357f358b8d547c8fa9d0711f4a8a92e51abfd194c8f80d25cafe3f35549cb730e54c89922e72a357e26b176aa6c8ba0e0fe958f8e5538e511f4ac5d7e47c2c63ee526e83836a3b352125452aa55fc5c8f88f942bf109529de2e1b5cba32984fe3ee526e47daa06fbfcfc2e94b075fc5d363744fc6f5fc9c1c44cadd8262c7c3fd4e4c45d2963e47d8249d7e20e0f73f8fafcdd1218f885274ff5888fafd6723f2148b5493a0e41d1d8fb066a9524e0db194546a983212430f5391d2728ecd60e9f0da14a6d5163e2942357eb190b96e673)))))))
(br 161
(br 101
(br 139
(br 147
(br 82
(k 6 9 0x18d5b45a5273d05aae64a5a67a122ab1237d25f5398d9433c304ad55a4ee71d32eb484ee66a25e4b97283dceadd84d0418351548b0a4aa8c86f22838719eb0a3c6895b27a9354aac55e7aa0a76d305)
(br 73
(k 7 12 0x5ac3285adb46516e543e95a4527e8d27a514be8793d2625753d6093d6dc793dd0d94b0a424bd2162890867df697495a81758e55e64639a1979492ae429160c74b0a8a1837bc7844ad416552c1be8ca2a44eb14132a94e8f255856aac72c1cc9690b51cacc5ab3edb050b3689ca165c7d2f525a4c7d2f260b689e81678baa456644ad6fb2916a18cc559831ad59e16a62d766341)
(k 8 12 0xe5145a4a4272ca490aee6e95127d9e2eccf60c7428a9d60aba90c14376fa0a955989183713a8548e51b990ab54db60a244d1030472b3347330532e5f5771d2edac13b45829972ca5b6525160b5b33eea15db89ac82b3e4223c23c0bf7b6eaacc6599ac5a8b5518a8a3c94a82aba5a0a11b7190b3f1e2b731151a58b590b2e416b6b316a2cf2e416b623deedd072ca5220c619ce6ab23c1551ea35ab3efa5b4aec3ca590fbad94153456eada15345487330527ecbc76d681)))
(br 97
(k 7 10 0x13130452d269d1356e867c94a2cc56a8114549aa429655e52a2d6e6a28b35608515294ea05bb091ba296d228c3775e4f0a5b49bb83cb89928cd62d459b044093c6e983832d26edb526224791261c89e771460da6e91b594a56a8167c8452e524854a5354115240ca6fa264a515a5aca6b2294c12a66af7)
(br 187
(k 7 11 0x17c4ca3cc62d52729a586f27a1d97c33cc64d4a52f8a525a3eae0d6ac85a95acf25efb290ad35cd68af713d3ddba2d39352c68e3c6ed64d085dd2f1e15addac98c0bf8fa5aa65252d459ac249aae6b4973c99833dcea4c6a249492b3c4a545b685ad4631aec233a394a4f323b26294d4cee37e27b7b52c7612558deea69303b4d9590db3549bdcbf3f)
(br 197
(k 8 12 0xbb18c49dfc5d89f31827a3c24dfd27210bb6285b18a2fcb833ca55caec8e1745c9526f176cf3193f14b159295d9bc23d12486fa52cea9299d269b13e1365f53f7b67890ab29f5d8206b67b96c7b92f6788e19e9fcb8cf3dd1f7b4185caec4a6b72f0b95d9ad66049be95392c853f242bf892c851f9309dcbafebb02059e4bca68a5fe7e15249496437b4992c16b1d2344bf5e472539710e7bdfe4227f6b0c1908b4dfe7f5924216321ace4c2e6437d2487ba5297c244bf42476d73f3a84695d296b254e0b21047d0cfe4a1ac5298ebb099a28ce2b3213cb3e1e73)
(br 77
(k 8 13 0x56d690762eccf39cfc40887dad8324d4ac721e19eb990df44c6ae2b7578482d6fadd9097b3065f5fe7f291351949aa46d660c6a7065f26224cf79adff6e27f6b09ad6c33e5fa1b5e1c2c4f794856ea57d9a8cf97def5e204bb132f70e5be92fb5b3f3609f5692f87b747290a204ad48b3f2f4505d8c567919cc9e45d99f51ab8dd14a6ea62930b9a8862de4dd3cb3f0e14bad8a5b752675546120f251a945652fad99eb92424c931a083cc866a2d49d82df498ab233e6a13add82d161e32f4b55c4cd145c9cc6256a5ca3defb313240972415211769f99e4d6b7993281dd274b19e4a5272148a822fe6f16a7713f5a8f7242cf5c9647b9762c4b96791ce612984d6ccf558a50a321d6c4394abb0c643a4d8e29a0bf210a99ac3dba93252b4a9af7063edb7b162559738790b3d1fc7)
(k 8 12 0x41642cf19e8ea537d2945d9ef3502e66b5d1275f878a0a53832bb7f129b4a836708124293c19ef5fc9837b262ceff2160eafcb09ac2424caa2c4a30be67aace25457d3756946c870e4c61f6b050663530d62c438a4ed32984894a64a50bb33cde176273ba8c5b505326b1a98b194a4c339872faae43ab14a988b5374aa2ec4d529c9a4cf252c1cf26bb11dc99931cb0648a4d824d45166a552d2b09594d68a71051d6ce231d2c5166212663949211b4839ae4e1228cb9a52ad9ac2be63336b59ccee63aec16a1f2f935204264da60d1416a1fadca4ee939f941153a0cc4374c72914560cd43294bc18b137439eacd60e62973625837472a5d653531e4d762d34b18a369833e84b1825a9623317dbb9349c876687))))))
(br 135
(br 144
(k 7 11 0x2352d28add0dd0a56e93f322a2cf332bae86db591ba11f061876f586ae55eb3471861cd4fa38a3da4c9a06c22a433f166d027a04b367a62b525ac155896d2460ce44b4c154cbd59a2c1431d8a2ada2166cf5c9994b53116158b753619c57ccfa14c482961afb769e2ac584f2cf2a43047a52acd8735)
(br 154
(k 7 10 0x4248499ed10ce2743d61882ce5fec1183192965accfb18a6dbe1215259e5c3069284dbc59b3e8b2f1026885be937f09d346924758859b3cb18cbdbd63bc9b36670edd15231cb323d365e0ffa6aa467b441ff79549619cb060b2d)
(k 8 13 0x2c7475354b055896a8baf3292d7fdc562a6cbc3768a2af3113a58dfec596c14504a3ac43fd636728ea09413fd8b059692d5064e12e37e5c7317bca96d4687367b0c2c5412f8993bc9c608c1b397b2f74756cbe544c13bbfe5eb324e316b62d662156628ff18b6349cbc57d4d2ae5f495294f28ea68c5a0cb428cab25b717f97517149b16c72f25e58c0eec1b8bfe5a50496dc64f490c5598adbfe635d58b1ca28b8cf68e16651d4b6933e825a4cf141b4d3c3195146bfca38a8ad29da08c182dc419f5982d764a55d83081b0a8a5a4aba3c1418d66416920dacf1375b14b69b896958d4fb3d065a25b5b11c2ce5a415bb9724e7f9dc20d4a30460a5baf678a2e3c4168ba11367fe5c96ebdba14ac706f59e5c31d6193852a8d367f9deb77113d51428cff75259af282a2e84c60eeb37fd9e5ed1)))
(br 147
(k 8 12 0x4b4296e7652a63758e72d049789fd2f1e166d149ca46393f9481662cef777bea8f297b86beb6c705f6eacc94cfc51e5249b965f1911a55e8e147df97caaada6ee4c5985aa359e2c5bb7d94c849cad21027911e895a8183657f860bfea769688608dda8aac54d14abd1d290cabe9afae867e4d69b68abd1c2a4f22a5837d18262553516ed4e43050a5a0b9359852ad59e312871326b4158233eba66c5471f9325a31ea377187a8cbe924955105ce64ffb8a534b182a8cf41fe949dc5ed295497d2667cbe7e1ba252b52add414768aacb9678a96ed445c851d565cd471628e8f32773b08265567d132b52e6a5beb04b58aadc58e94cfe431d)
(k 7 12 0x2532d26a567173f1322966a5f653210c7336b7cd6322ccb1b1e3a4a42d34594ac494dd428e5aa8814675569dc245265f548b163cbc2bb354e98359039ace5e0b3dc65ab9152b5518275735118a5e43d5ccb44fb042b58e0dab93053e1dd6717c4e8a396a349f59e0cd62a451cb4d1122c510e6349131e5ec1087b898217cbd93cc734459d5127aa65eb549c767eff))))
(br 139
(br 144
(k 8 12 0x14ab53dc18f871c8f7ab8c7d596c9a8f71c88faba8c7b835c3d255a88116ac725263eacb78b0a514aa33b8cf1fd0223c548ee9b91e39c183bae43fa041e6ee19eb92d70e1ba7f40a3eda17c374fe8fabdec2d6f667a3e172425ba811ba6ad66212dd408e7320f2849b4a9374ac90226cfe23c46acd9e1e63eb5b6aac39afa3758e64c2e51a2e63b7b3b84a4b9d5846ae6f677083ac855a0d4baf2785ce4c2961f8b09ba957220e772bdec62c2b8e77b4193c41c6ed665211d52b767712623a7752dee6e39c18bd85c9bb93af8558ef7bbba0c294cf5c98e9b0ee17277bdc1eda31c14a7963a6c182b94ac1eaebb23a9a98318ab49ba9b0cf5c9824a9770fedd40a3ef6132beddd6906396f06abb042e8e260b75124a49482ceb3993c91da88ab60e4cbe94a24a60e0d5757eb36920a30737ac97d94ddd6b4b)
(k 7 11 0x28a519455d82fb0e93a58b916c25299a2aa2bb4184493b5710258d141d44bdf6522c4abca64b8b4dbdc9797b609355d8ab47892a6b4b598a51619ab744d572a90671e662b54dc3c15b2ed2a49ac42ed2aa514b2c68a9bcd58228294e8425e9ba6a7aa517626f5b5165e1d5579ea97355c81b68259a652911a4bd372cd335918e26c9b9e52aa5262ac9572b297b1e8215b5994a05bb09))
(br 143
(k 8 14 0x6aefb8325a849595a884cb5ba0794496b2d58d046854dba96ba5c749789bc99410814992f3b9379396816f56ab8792f5fc14a89baa5e9b2ec97dbcba9ab26c94aae5f2d0b5a0c3d8f5316636e77296a094b94acee26dc52a52bba9b9454ab243c14387adb1e7231c6edac8cd6d059698d2b7457bcd41677d468415295ab3e5a17655cd459c15296e816acfc3cbd3526a4d46ea6a95c3aacbb0c19a8b5e1d56163354a5764be979927861ce74756505169376524a4d74b20a2ce525bd6b52c469b039d1cd5d64305670512d5a9bb291c9ab51c257578752c9eabc194b56408d39a96ab59c14c796f63d5618764eee9bcd8c7eaccce1ed7353361ba9aead875596f5dca6db21)
(br 135
(k 8 13 0x233454b45361259e5ab90b6bda965db04a38559372fac87920eb53060a2e4c10b9307324f1072f6cf5cd5e6a0ddab8bda6e5f590f25c8796ecd5032120a177679a8ab90890a0abb4189acbd2114d82a5e41e435328e5d9055a98d36a90ab2066a2bf3513538dad1e03c9d59e4e44ea05bb3513a3c844aeccf5c8559e56aa54db1c41d631074496bbb4be8e6785b35867d1ca3ac7bb18e2d9af3629a17cd65ac9419eb9a3c844872e29351173212fcbef6112a904c963471acc651d52c1089a388d67890decd6b5558afcd4af95757e6b210be48427a8335cbcbe96b3)
(k 8 13 0x55e52608bdaaead67894aec33e529b90cdc4b6322929acbe3aff28e2ed3d9a882aceb51055aacc2a6af358e82d457a06ce599cc4d4e7451676f1625988f5a8392cc62a055f7b1725a8409725496a39c18b52a481b6833d72892d4c984aae4b63586f67e6c5f5524b91f7baba6c9a9294d6de254b3678224e6ac8a55660a089a38d681948e7064d45caa45a8b51cacedaab04dc754a11ab9173579a860d64576f65eeae5588355c4f5cc744b5722787325a60ae6af354aaee4307)))))
(br 139
(br 97
(k 7 12 0x111223290d67b851c24abd16b7352424d48e23a90cf5352f92515944732a0ca49499e472428fc583ea6d2906dbd8cbd368b35ad99c97a122ac819084e89d469537926b55ad82fd527b20413b1194a5e49145979d47293725c58bc849354e8a6cbcb798b355c9254bf1649462a8ab7cd6cf0f)
(br 89
(k 8 11 0x15b54cee2b2ce59cee63242929215449094d97aa4c5b989ac3c14987df4c79adcc9aa1f5bbb97c282a995c528f62245f4b2448bd2667cb9412c3530f22accecf0631794133a4d1e0ae0a09653a55a4ccf970993d9565a72e54cb910935aad9e19c71e7f612a65a462a1fd3b0a74ab4997ee655c516229aa4423aac6889a99c7734e586e65fb6819c1f4080f9ad3a77094b14d65897d2293082df4ee17c57e222e4c59a9ac9ac172619c4717d4d74e5fb99eeb727)
(k 8 13 0x156f72ec979052e92724f414089b5dc629378bac92f045aef17278898cb3967084cd49aca6cf772f822345b3cd490b150e5f43397f1111f2508f178cf612f209499f4e5f13a1ed027762d6e4e10994d6c5f847a6c5f8bc189ec843150ebb9776710e3157d1d5254d86299c678bc13eaabf2c2584ea5064a8f93e2ea649d3f1552f88497c5f2f090b150e4d8488a497d6acf31f3f93d845296a1025497e1e0be33c9ea627f2f16956cc7cfcbf27b0a7415cb249c87358a91789a964234be6b33aac938938bd7ec7b9a4c5490e2641de4b07099add548f4d836aab5b9388726cadc9c2a37926aa8d56b6b3e6c33d5b93c3da249c8f13a87911476a35559d6aa3)))
(br 135
(k 8 12 0x3eaa458cc10933ca6ebe62b1c0faa951583350b3688c708d30d66b920ed19ac9488a6a3fc4d6ab8f689476393514a4c5495a8bfb26b9cd582c74981fc3fb3f1ed120ac75195b28e632ac8898ba3941157110f254c158f5d081297165154188d243db2e24cbe28a5454560a4eff3559c9c506b62cc1deb7a3166ad8ff538bc8994171ea928a67d274eaccbf73a4849b049ca62c528a33ca7c290930663499acbc27ac1a39555ce5e51c46cbc97ac6ca2a347033d03974c586b9cbeb218a6320eab186cf2124c5661ff6761d7e6a1f48d3745998a31dba2ccc5377328b0ff6351a1e463aa5bb510ff9a899a28c36eb060b21)
(br 147
(br 89
(br 191
(k 7 10 0x2d655a9529293352525ac2a6635f9a847e8d572468f210ab2ea0a1695ce7a5d0f705a396964c2c3475ae42410c19e975271d02b90cb6923a33b898e8d1e63c46aecf7131d1a3cc6558c9ad36d18b410f24a42caacce2c4be91498912d5a364c4d556948b968ebe790c19ac14f711)
(k 8 12 0xbb0495226b5599c5c911b187b22cae24c2c3532b84595c8f0563857161239ec2c912129b09648917a4ccf9731ed98b4c46a67b91d14184921bea04414cea9a94488f631c459e0f21f0f2571621545e6305ad4d971785766311b193c3ca82528aa67498bba631119349522306af21a3a3c293654a5358481de6a911229496d2453a930be05f4891cd6ab067238bb32e2fba309d35e4ebe1f1a3af95cee6ccbe7b88d6c163055d82126b48aacce03daad9e4f1698299e5715254d3a245092e59e1525911d5667cb89aa3a63c5ce9d0291282485234713215305264ae6789941448532829765733ea68b0a58299e19e9128e9d5588e94588d24a3c85327b0a9468a95a9612d48e87b13e23712a7054e961087470eaa913a8d55a4cbf73))
(br 81
(k 7 9 0x2c4b911da88cf9fad48b092545122437d5454a295721fc9915b40ca490c15baa90874485da1d4a20aa56eb1c26ac5911cbb74fe2529fa24b988f5a60aa549929415352db11ad94f063c5a3c94a9e2a38b47ad4b1af6a9aad9ed1)
(br 73
(k 8 12 0x16909e17e82b058e62c5dd3f63d55a31d0689deb6b48b8a74ff4a67e23c98a92aea7f7f27f4f63c448493f1feb6b462263463a533f132332c18ed5496cc48891d6388ed8642c5a795f3fcb6ded3f18218d3ac718a416ab1d07dbeada16a51d835515252b163b21bf8a3b44d38b899e8e8b121182d131888b452127dec34eafc469247642c7033ddefe5fcff179306299c9ebb99e294cf17898c457e155bbc446385889c4498da32547d4c689414d6123142c8b53582fbfcfad12f62ac9d5aa8ae50c1574da3053ac788882b140b52fbfeaac5b463a1a298982ab25e9ae9c628c760dc48e9551fec1c2ad298c164373)
(k 7 12 0x1355a4b093f1a263a3f164d45ab443fb1eab1d0b1a4a7e169c5aab8f688bead5ca1fc4eac58f11149889754c44590e7d20a4390590b14be51c9891a156c76ec47160dda48cf1162648b21d765f3ede45defa2eda765d17550ab52490a64bf311216794709d609bb115f890911cb9fc24a63dde224c59390d1c51e42cf47e2cc753))))
(k 7 10 0x9c96a9328c9a95f4f553310871537553526262a951c7460d679c92d2357328d53b0c84c5a622d57b18655aceb656c9aaaac69bb3f0a7153739fc7496aaa629822a6a70932fdce7e2e71d98c85ff2f0358bed19292596905305512a26325a54d3622c2f8ff672a2b3d4dfe932ce4211a59c9459d66131b8aa5ff1d13551d722bea718ca31323271dc18a92d426552c5b88ace4ebe937fc867f07))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x1000088000000000000000000000000000, 0x140200000000000000000000000000000) :=
  (br 121
(k 0 0 0x0)
(br 137
(br 123
(k 0 0 0x0)
(br 103
(br 77
(br 104
(k 8 12 0x5d1ec97a9e1ab909ad9d1f5c87514597a04949a5660dd234d6b92f2415294d6ce297294dc3ecd766af040cbe0a41449a36522be6ab3b8a443f83eabc0fb4d589fcc242892b741fa35220af2dd9c26b6796dbd7b0b9afcec0475cd7c3e88eafb3cdefe4d45250d5c96337047cba6f27b1a7c09346a443a9226d08d48d25662746d1fc4ea9c5ad356aa4572122754a41653a59d22d526f1157ce41454089163c1440a4b35598436a648dbd7229d630f)
(br 92
(br 99
(k 7 10 0x819a89f88e642769f1434d5284fd24839a84deaa8316f9ba7e226526a11b350dd9bc44a227673524838ba444393eb592f5451709ccbeb615b97c34a141cd4ea19a11ecd272ad12e14568ad66c5d2d408792b7492b62b7392b4761d4adb99b54b41)
(br 89
(k 6 9 0x8d2826d0da5f55e2bc88a826d0af35d167275069dbe6a2829d37c3ca9a7c0ea9d9a84693b35288a2823cd6e34b2767306d9ad8e2e91)
(k 8 13 0x769bded53418a0df4eb552824966b0f2224c89b95319decad91f1cc2c9427fbdd8d062c46b13b39a97672f71f0e64d69620c99bdd543ad8d221639919741035a366a37a455a2bca09b483196a0ab456dbdbe8a2df55a111aa97465ab6ba1adba9140c5c45c54ebe5cc9c8eef7415288d1633da844beb7419a92914b412c629535bd941b5cdc5389ace56ba0d4c9a94203bbda94adcd6832f3b89a937137bdc7e836b09691b712c74156a1f2f0a9e3e5254c59e5ed325e7b9a8bdca4bdc7cb397b8f8607437b97d6e833940c340f62de9c20ef75f29597238d0d7d1e4349ad55292c63fcf42c7678ba1a5eca115a88d4437a107f239415096b86a0d399b93514a9a92100e84246cf399d83562f7d2828694149c3f90639dee2e812ce45d4286a942468a0b28696eb6554aa8b250994add04354ba913fcd6a69f)))
(k 8 11 0xa52bc204cb5695f17142102174a0a04daa156b1c40856e0a889b53a204af242979290ee2fcbeda4a64e6d508911221d4adb0943534cacc2f8ba948176aa56c5c9f11712365408814fa655e2420e6484f21bd467540a65662b43e95a9104e95d3ea44ad8ba0456acc0653e9fcf226a7d48a7d62d5063ce48688963c3d86090d0532418a31414c9437b9ca042aa8696c8cc85322052150a7d5e16b05b40dee830d2822e824e830d4c93521b150a31262f4140a855a1352eab45690f90a042bef6444fe43cb6a827f9a8811cc4ecca194d6195427f90a7d62cd)))
(br 101
(br 140
(k 7 10 0x8b85b17d9ba777b4fdbc09d48a3e2e09d91ef75516f9a95d4ea3d3e26a9d59ae4dd22e27ee21129d28a6bbc8489374eefe9f135a7a6f39478b0ce4879236f2de2a97b1236f23cec2de91b89359cd3d66bd)
(br 147
(k 8 13 0x14ab92c502145630514ece57a8f08f0ed17132489f57aa307d5e56205147a441e4ca478514e52223d3a690fa4893b7110d3e90d9b9fd7a21f710a2274bdb8a442c658ca3519b9fd7215543ef6b1cf5829f1722761eb89390a3919277117c2e6e28fa9832dc424c5e691224997c288911ea3ec60d2b8e3cd0b26556fb7b0da4bc694886551d8e9e544aa9359ed8c12361556729ad4c47d2c4e8ad23c9f5193548d3caa2aa87d2c4be7211ea50915894681b8d4c5c8673484f972674b6e297d8c8eb3)
(k 8 12 0xb11625ca7c505030d0358fa9f58b4494ade43cfa252ad4089ba7eb2bd04fc5d0d5c8b1688b94340d69f58b449d98525f6fbe90f27cadacaf4ff511254e84ea7cfe1e4a08f22fa3db78fa27ca26311e7f48852e1e8114583902910814e9544e89d0f2359663e9953eb10814e81e9e52224424e25392a8a313a9f3faf5a21665153e910a22ce5e16665a2a7421a7745d2e12e9d4f9c42453a2751e28a914f808d0db3af52e5505ea751e15b674b95f5ed23053b1af7532f73b4f9fd720a7688a75e8478915c9b55f4f9d4408915e88f4fac424c1cd4e63b396723d7a2462e554a4af257eaa5906daea0a8f4fa7458d1e87890ac69faacf58335)))
(br 61
(br 89
(k 8 12 0x49c8b92146a84484939bc8ca4c6993b56e32814cb544e84e68a22e57adca5222249c9a65064e22f299aa449628c28eb6830939a7414c9430f37850a8c518a1a7851a86d61b4a3ad8b3390791053a276509bd470f2fab8869c1519b084125e82a8361288a4d84fa23423acb278ba4502bd25a2e35b94a962449d978910554190587d6448a4ea2204910a5d160e1474f41a742765e274a2a5291a598c9c93b52e1e22f45276adca5228d9ab448b94b14fb5cbc4a50288d6e4e44410a6b40a8449e924ee42996989d9bc272bda889caf6ca818c8276cf2f30a6ad3c2a345a793908bdf6a29197daca4827d160e5ecaf3b13a5968b4b11750836892834e89d4f86d2745ee1458c8f1748d6e6ab9)
(k 7 10 0x27cc11393b91e12c4b9753ebd15e2be1a204a10ee1da5c24672af5eae44f87f5089cb455e93041a859a6e9a220c9a840a2e8d41b448b87d0ecd60fab193c46c5d06a129d7aa317a22e102d386b34c10a234eb259c5ee5f0d87af5421d53917b0f0d340a649a8831070f5ea7572c3))
(br 53
(br 165
(k 7 12 0x1294d4c6d157a4c5886e9f57aa309ab44bd4088d2f65229d72b3044a4ca3408479674bb4c23562a35e92935566ad26a488ad28c1036d56b0e2e10ab91aaad13529d729159d549a8146915994941c97355e89aabc488915ea8c4891ab368ce42c546688a0c9ca2cd5670f)
(br 157
(k 7 11 0x19d42c70a19c8bdc5c1591722b194d6f6c756a3c2f4ad4f8688ad5ed9c9f468b108f56af4589c42b62e8da89171675451556b1ca8ae252672bd8c859d295457a22f512ceaad6d62ad0bdd64a28c3d6653395ea845eb466aa318e37856af4b14082e4ea910bdd9e8a0bcae59cc73547a684b791eb68d9a8a117a2655b6aa8c139a2a057a374bd22e8d5ca4632b3)
(br 173
(br 105
(k 6 9 0xa086195e8150b34468a7408a73bae412e1063b51a867259d7b167979674366b8d0eeb7830d430d59c773956af44c850c345088d48cd5722044892f4d71aad15e25e9a95d222d65751ce57ab3)
(k 8 12 0x31c9902f506ad8b8a88c746e344c8c750ce65f7b14e2455e4355a344a70818b93ead2d89a9d4a70d138abc8b838b361aadbda4c428bd4890f31c9c9299aa441424cae4bd418912653e479381026d9aae44faf45c8e42ba4e68abd408dd0a2094559caf5729116250926c78c8ad1b42470d87a144bed69a85b0fb7b919269146acc2f4c74342c69aa4b565e2845258e6aac66a0aad108e468bd3690d354aab317a4d4bd948bd639276aa44a4919a083eaf4d54884699ac70ded558ab6e21623ab544f8ad8698ecdaa97159c94d44514d55e98f1916ba78c797cd415cb3a7a3f871879aa3218e8d8f8c318e939786acbd1f91dec077235e85e8ed3e4a45ec345eb55662b416b239f542bd63c9e722c42586ac9e46b325e08f2f93b1e1ea3))
(k 8 14 0xee63ab7262725bd5a8f0af5098e83bdcdc31d0e09bded42c741cbc4d49ab1ef63455e0818b93e5b22e0dacd86ded5a930d5171a2a0c4e4d25f551b897123c9c5e8b91c89cd145bd7ab948c64a492d918b7a466a8da792717319234244aa2451a15448a371aad0a4dbd22354d14981b632af119505455e98e1548d5ca46f62322f5229939ce65eb325e544719a8349352ab935ee8b4f115bdcdc0c7a8e355a15127d9c4d58f9f0d52b83eaf49f7b9ca1f2f4684debabd25f6527297d463223c4d6e34f2825c4b8d358e2f50d8aa7b371515989e4e50f238434aeb319bcf93923b1e9f2f93a8c5c84d59aad0a0a0542b98681dd6750ce48a8a32793748c973bab57a2de8125e4be8a86ab4ae92fa2a1b39132d5041d3eaa0b79457a919cae566d3))))
(br 157
(br 105
(k 7 12 0x10f016d1e23d433560a7c4849096d321421cd4a4b0990e6a7879225b5cacc2b4ee5193e2240dcee39a456623c59c9f47ab44f91e43c9f39946132771ccb2a3c479f522b32d85251f7b1d459c3c060cd58b2da3ef625c8ca2a94a3ece59ab43051e0ae9ce46995988f50a7c76bd)
(k 8 12 0x8f25c8b98e25c5ea3e6a59d0f25cd5a3e324312e5b1ba688d145c68d7d1a29c3e94ed19a822f5156a3ca78c8b1142bd17a38d445882b6b28ba8445d427f5ecd456856b1d6215a9108f43eb28ba857b192585eb4427d6234487a857a142bd5694c0eabd9c93e17a8ac641e412cd2a15e9fd5a8f1da8c2889f2f62e0818793ed1ac8912722d84895b50af4da29a56a734f2be844797151428c94def0e5728a3d258912dc1c5c89f688569dc5ed027348a366a2f6730e6a3167398a3d98409cc8fbd8e45ec409cd3a1cd464709156851ecc0f457b7ded0213ac9947b32429adecaa11f6f53c2f52389139b38bdb7a048e4b0409aa991aab15181dd020e51ebd0ceb94896e32b3))
(br 165
(k 8 11 0x10213556c5cd160a4c3456228431a9c26b2907f50d455a49d228f5ea8c0eead8b83fa728f5eb0c4886a8f4b7dc458939b2d160e16f9ca8b490d1b79aa28c91b89675be8b07318d50b8af5228f11f23c473786f1a4c6a39389128cd507553ae5a6b30ee2524488faaab49cb452615a8f07d5381f4c69147af41ab0f53b454605ed955148c1c2145ca46e22145ea468a631aa23d2228cad246aa0dea387c9c5c8a31d6722f55a26b230d531a8e1e0579a9dc9348a35665b)
(k 8 12 0x29429672b91194c8c72f51aad0af6898d0e240c3486a7d5a3449f53a4c5e90f27c04f3ea357a836890d31c5eac4868bd48a0d5a344a9af54ea3048ceea759d7221aad59d7a12949ca0c8e1aad4fb4c4885ca4742245062aa87a14499354fa44408d1554ae264dea30914f8bd0ceb94191e4e2e4dd0b16aab42e522bd1621d4409b5722457a4709f6a89aae52263956321e4264c240abc589a2850b92047d253173b89181c8fd024141926911222048521e48e2452a7da20755e9f44e5a25937a8d1a28251a949915a578815753248af4264ee13593a5f6b41ae5a6b3)))))))
(br 138
(br 94
(br 156
(k 7 11 0x564512d6aca84912766194aac8d112268a74a76d9fca09ba344f647c1d5426bb5a761aca747c1ae828b08b1ae5e55d1f91daca9ced6612244a342fd2244d05b6b71a21f546534d13068a0f2a527cad4489f21aad236206b6a10f250b44fed31676d8b8d9c9bc8e9319)
(br 86
(k 7 12 0xa08bf5184bd373fdec3fd15a68b07d8d8ae2461acb28a1498cb04b19d86656248c4b60c64cca869a434b0d4e538d25221a7f5843f997299b8566a3539d834d5345c7c22e3f671130d10d3f8ecbf1531a70d91d66837f1594490228ca4b0d622fd22544b76e9490b3aecbc11ab1246933b8c8d32d66acd6ad9233f8ec244fe58afe8371)
(k 8 11 0xa751dec47ca7bdab6b346c3686d1fda60faa10fe9951a2ca68a69ec3f975a21fd32db15114246d1652545295bc5117da6a965e1b67fa088cacc2ce336f2325b88f08f939ac478db4e9fd965111a29b2f2933b8c9f45991923e59a35b60ee492823506a06a7720a648f967254e847e9a4e849528594cb6cfebfb8a44a29666589db4c9d90ede274b321ad3ad8d10e686b4c3eace86b2cfe26f232c2a088dd4e8b29b1829d1e86cdc3464a9bca483abe34ca26e859a451a2df498ccec9389396e4364699c2d06e29f)))
(br 104
(k 7 12 0xb1a732f13a4953e9ccec4b53b13bb4a46e217d8dcbec69cd349b9029384ec954d15fb3967719dac4236b7508a2acc1d69a534fab709d1f5025a4653adc5220fe59d633729b451661fd6e54cb7ab636c812848d9f4ff6758dfc1d4fa2cc599d53a25a358fb672cd63714f89d1660db870a56ea118f0eab74dd2350a067329)
(k 8 13 0x4a44d88b5ba64cb0754ed5a15b3b54527aa84b512adb88ad046d26b70933ae64da2b2ad4082b6da4ec49ded6e6db3a8652c7141137295b88b1ad2956953508a4a7c28d025c541a4ab56225f715052903a89b4fd5d5e103290814193f415ba649d9021fca4a9c3fa6d3eb16d8318b8e545b8a369e14eaad2840ad97ded36051bda2c24af69b1064fb6d6e990bda04309035b568c318656a05420aba6d13554b49cd84a11b615b7b4d97b26c53b6d6f414cca61acd16229a7d119aca829d4c81249145adea649c569199dac455d8b23f7b458b39d856d0e9da06321268b2e2aa94acb93d058ec1)))
(br 143
(br 135
(br 157
(k 8 12 0x6edd459962286b35ed141d47b3b91622d862dd6612c8b5ec5ca7a896995916fc4a87451aa2866d5d57b3968857171506866d136504bda889c937875be86891525bac58f5d2862eea5376a2286536a2bd619362a295305662ff590c109959ac6feb7167512cab7d0e8a286c30226a37f51936c72fe4d8639446f5bace83531851a661ddd4a322c36089eb0433e3569ed3baacd4e56416eb334eeabd0bad0d8e4f5435cd0512304305865715da1a656321)
(k 8 12 0x2366bea6bd16628d1bacaa6d1514688a1acc8b26ea72d1a15e96231da2ac91b1534d0c38db76a73d143a28b8d6e7225a5be86b3a98a32cd4b0b3b8cb45eaa6b8d142e2b336ce5a2059b4eb6356974d15b6acb61b230b7608c32ccad9ec8b1865d56645d4d7a24f4d26d5b59c4581b54ab94dd4d8e16ba1b0c1663d9375b52b4c30cb726d32cd0adb4d16bd1465987b2cac5d2d6e0ee5388959d6da6d58695329ea9a877b2d2576874b18262c99588bd3342dd86c144dae4341))
(br 86
(br 134
(k 7 11 0x22483618d33582477135b4e964dca4699860c7a1b0cb3b4cb60a5d0d12c312340b4cd625c1d5513fa9537410bdd56465a57b4c94b2fa506ab5b14297143b0955a0c8e52cd06b22c9731aa53f8236a2a0b0c94975a6a829131d12bd0d68db1a2c2a0c8cb33a828ca0a4e97232ce522472d11a96dc42d851d0cd335d0512d5)
(k 8 12 0x35454b045c5393593923d160ddb889bd46726b0f2665428b979235c422543399d858dec918d3565177f332a893744ce68228c5ed2351d2c44c6c2854611351112a961a2ea6bd16d44946598a0a245051215a8f16276adce49b16e1dc469acb3141a8b0c2a89ba97b09622502a9142b73696329e4b51371366ccce42f6f6112bddc64a5444de1d559cceccc815d66b1176f616e5aeaa6b067aaa2d125449d127cca267341ae868566b106c4177aaa946295365d11658d3c1dd1b236832cc4b65ea08a1d0676a32d96f49cb745a26a6c715151936252a0d0d51aab4e06c9b136a3bd89d8751ab6d9694b17a8b94aa428ef65fed2a5a5261c5fd473b2e34ba2d0e46286544b8d0e96545172902dab6a5b0cfe2764eefeaa96c63aaa6ba1d051317))
(br 156
(br 134
(k 7 10 0xa50bdacd6c46ede1a28d18968a86e74d1aa5e8a7e1eee4dcdb1a2a8d2e9a2f4c31725ea445674e624cd67f1ea31461554db6d7252d5559dec5e8b96d926c7adca44c95b668a19fc5997b6dadca688f5ed12d35e8cfb6c59decb5a974d1aa19ea25ee863428129429ef6db69d6d7341)
(br 109
(k 8 13 0x13b24e17e83d59175b0b92d9169114250ca68cf3b1115c9236acd36ad6cfe354b2a9abd48e345e88bad92d5069ac7276ada9a5be47450a75b8915f94559846aa4a50a2d351ab728a48acda250456cff2d29a44a3491a757234434ca3912468d09d2c8a2a7523415edc44eeee2767f5b551a6826cffab22cd3ad8a2acd7725aaad342da45d573e31329c3d6cea166d106d1fd51a6ae41fd5b5094d5b966bd48d9c13b5d6a9415e8aa8a09b53ad5091a0af5662bb4127613b61a0aceee2fcb32b32f17a59eda5b4cdaaca45c8b9669455ed06b62f5590b32fcc62cda65541415c98eab9f0249cc633b87359dfd6f3b0bd0bd45aa57e2f4d32a5675b2c2bf8831067f5f8a9244158f29d59d0e477b)
(br 104
(k 7 10 0x1232b33b0ddacac7451516ed3463cb49787b9192f8d911536b656451dcd239dd743768aa68bd99eb24b6b6159a2deece1439194551af4b8a5a48d3bc8b5450875c8c46ba5eca6adc9129a5ed744596e17add3228d488dd0b79b9368d3adc79a6d0c7a68599368908d548c752a4ee2354bd53440a9a29f121baa552ee33b0a6d2f1eb8ca52375)
(k 8 12 0x16b46c5196e285a7732f6b5cdc50cd3ad95b0a334e8a7b2b28bbdc8c28ca2b4eb61469d51448d4737bdd044c86d3a8b328d2206d3ba24282b759a7451a4411db3529735b8c3d0cda75db9411455496669e1c973b02cadca96e82a4bd0aa246ea4eea182555538516d24e369dd34b6d6cc4849d16f7a114d5b89b4e8dd49a442847f126a9c4894a835bbd8b729b11236bd846e3eb7cdb69d4da0cfaf78f4dd6c49c8b5b8d54ddaca7c445b93606ee2553871bb738d89b2a6b630aada4c56d36470ddb9a8365bdcbc5b9433695109bc3d0d1214a9b3fceebac7))))
(br 72
(br 170
(k 7 9 0x13abf06d1edb62cc9b0a69d512db6394d434535b6869d48d69ae486831cedb64d90d29a9b21aa324649e9adb5c83bc351705bd16465054adb5f8a529a9b3758ed526ea0a2e45d8e698d32829dadd66c1)
(br 184
(k 8 12 0x18edd18e48c91cdc5b6fb2f86d342a3119b95117b650d53e9ba5f4dd5ed76772129ea883551b68c14576df23a18574b4d4ef6b71024d852da5674317ad39dc944e846d94a1da61a6a84091b650a8cec59d0d1b8d13a53ca8dd51b7d08d5a6870d688205668d06dd0d67055eca4688b71a25fa4c2dda2970d15b97216ed1499b69a4ec8691ad312611b7d9492982b444688d2dd854eaf5662f639b6c86b4c69afa2cc6dafd1abd053e4a8d5f6525eb46460a6da5662232f82adc2f4ead360854966936ed145b94d5c98208952adc3a9aab9868aeab6d5166c14e831d4659d0dba14a9d102318bf5bacc286b3318a514abf3f88917e145669d5bb6c5c8b344b4d7b41)
(k 6 10 0x25f4d24626c63d3717a195b534ada9a4b97ca422e6e44448cc1bda2c9b29a4dc6e5e16650af46169ad19488bcdca688b26c24d8d63c6e0b2f29a535a248c68acea6166d12e4bd8bca49745)))
(br 65
(k 8 12 0x4eaa4286428bb0c13d4150952c714a13abf4c82ccbec714d52add52d50dd9482b75d4cd04adca61a53490a8453addb60db94aa58ecd129a189dce8d3136c72faa711163a76e214394a229da2894d140eb715451343506b645cad92356db77d11ac73fae44dcb5d064250e2e2dc5ba86c31998da4d8ec107f8283da372f2f723a293d2236b0b72a6364dcbd8e0c1bdacccb8aaaa4371b06a97289a6a6ea62a4a699a6a9455ecbc598bdbd851af5162e53729868a322c089cdd345f98f5b5ca6e2f63)
(k 7 11 0x276adb341de76c7242d32a2a1a9a2a3179da36c30c1a98f65fd4d24743ad85bb1e76b31421664daa5aa2a59a444812236322226e82c75c917282236a149b1c2dca92891150acd82222a93345058eb9091d2d525ba2e2369316eb363b079a6d0a36a85b608a1ae4b30c3d2e86c38b8d5282cd868d50fecd306429909b5b9211534534d6616289162a7668b4ab6892762cc69c8e8b7d0a532b1d72db))))))
(br 148
(br 156
(br 73
(k 7 11 0x284cb0b7236236b7cc91b16f99b39b5420db6754b1c504c22a62248d0d31c86afd22d517906956a85522bd4d6d84094215544a6d5e2255b5b868a10a1ada9a285baa963b341668d4887512236a3542122274914d91ab3142b735935135ada462be96752352e59cbf0a9d9dbab72ea57d2e3626b7118f6d07f9ade45f9235b83da45668d09b599235ba8502d1)
(br 83
(k 8 11 0x236db0915151a5993d4b5b6166752b68d86b4c5b8a6b6c225230d5c82e56f4144566d502e6cf1128552246b71522a4b62a4fe2a57b1433536ae5b61435b86b349196ea08aca2486aa6a232cdb40841a8c1fc5b8ff5919b536f61b6a6a941b6d42bd05ba352db8896d3e6a07bada9a6bb382352d5c97b5b2974d868752745e8d51d4bdc89952d2469da9609120891358fc7b122a3ada356617a0928159dbc5e9124fd64bf11a3aaa542d1)
(br 68
(br 134
(k 6 8 0x3494bb8d3d2f0b3a5ddc5ee820f6b736c2aeb3e5d6f4b3fd3428e5a157699ac688a315e9b66a071e14296b46b217aa155419aa8ae48261d05b75b)
(k 8 13 0xbbab62f44096ead0add446d5bb68b7ced1b31eacd6e861ad59445752eaa6e86f66d19a968968d757b684d9462df9a8d13651b742dd032da189d2f59116d35a34275032d5985b8b75192f11b5b599b488b0634e8dd6cf6af08196c1eced116d4e9235e543668a1d057a06b5ea446696d50d7b0753466aa2b6a875bb39710b383e1c5652fb39075369e3345ed64d5ab850af5875c7066b2e297dbc5e8b991955a69fc6697a125055567a30b415569b5bbdb6c34a5e28659b2ee20db59c1d2f1436e9677109bc3a4e50cdbab8b34ed1b36d8e43c189b54436ca6b88db31f0f43b7847ae4d11421228f6594320586bd2f626c2b6b288b2dba26e0f832aa4d8a6d9ea248e876f16e1069b32cb3d358e204b3899a1b2d7b973f859c9c444dbb3a4f9f187a1a4ec7123b2aaa334bd345119e867e4f23a6deeb753))
(br 173
(k 7 11 0xbf106c70d1938bd0d64b502d1838b908d68af4f656446b45baa30b91679aa857a868b93758ec32464b9021026d0814695ed1b38a324e8b0c3d095e9ba988111a5ed661a344a90b8d474a3473a646da8d17b57d9d279aacc9aa4e17b67a2897dc567ab98e2e4bd4bc97d5c25d36598af5608350af5162e4bf28aabacec65041b6db23081102b36899a1fd7a4959ef6db)
(k 8 13 0xa14bc659076dd5cb39662a46d20dbac70b76ea47451660a965acea68697b49cabc8c34c1db61320d15994507bda2d1b1ba4d64683b2f2e570a1b6e4632c34a8adb838bd3741a37b548dba1a6b454bd6632c6dc8c1a5456dc1c68b744152297840b468ab3178a14bc17a69a1d5c9d9661bd116eb1ccd8d11bb71a19079ad14876f1b686857b46e2344921a2dd638cb41d221465673236ceabd37486a641b6b35ea44d21b65bdec3695968b765e48c4ddbc50da3712823460e284d16ed9ca7923b7cd68a6b099658cb4d4b185cdc440deeaedb9186d153532b288b45ba34459468d9c2f547ab9d8cba9cd446d7259cbf5eb6e0e7f)))))
(br 86
(br 134
(k 7 12 0x1967525c081659fca32192ecd00d74b5cb4ccb91854af52ea71225b8548aae0ca1d0502505432366a4ca187fa08a8d06aa185b4a5a336ab430abb4efb41b88b4a5b43151be943c2d0461686a0d54d630c0fed3baaf41b682d518628546cd19a15fbfd04bd6196cbe8aab4c9bdd4167b4d070a968d5102cdaad0ee26ba589b8d3a0941ada044df1a4deeabd14148b551689)
(k 8 12 0x59adca92042869bdfeda8918f3796e408812dc83750a16e88116661d0c1d586b7449b4499966a8286b25b8a140b74b10a32cd592d9272dd165d45765a258e0deacacc236b632cff2314148cba8bacef1b59618572a41f6ce27e867f65a2465a9d7b531aa5c809ea154b35261225c8fa1a6b947aa54e196519665ec1d63350ea32d3230c9f32d0230c65a6572284919416ea059a245aa204b35645ec4dd0e0f352aa17ab3ad8b330cd649c2ab5b83cd51650d9723588cd2cc564abc8e86c328650f0a2ae7f15155edb43b89ac669665d4abd55874b2da2f6a22ce4e8b0694bcaaa87712b8409c4d6cb448892fc54b2c308dd225024d5622828109193e7f459376350b352717))
(br 79
(br 184
(br 73
(k 6 9 0x18ea91ba3756ed511e25d6249512cd11bad963a78829f50d9b83e96759d4c839b62cef74fa282350a48accb72368289711aa4b68cd4152d32ac686d1)
(br 83
(k 6 10 0x919696da6ea0a6acd2829bc3486a6e17a7d8384deaf0d1ae4655d532af4f59e5cab8b93d8b956d23448b92f60e29e41e76d159df4ad8bd3e91e0d54d5b6b9868911238914568a056763)
(k 8 13 0x3d8236b64368c8cdd066f3f235cb6c6e84cc8d7a32f9f132975cb2c1b617dbc4472e6ba286d8d59a954204d68dadacc4591141caaded362f596214668bd0aa156aecdd8a646697b75066ae5b61fc6b5bb56820b340863b56b7359553fdec2f6deadd7c42d46761029b32c669a6ab8c7c9b6cb4c6c32e462cdb62052319adb21dbc26cdbab84096d46638af2f45eacc5e17b5920adb0dd6c3756e32d7a1b70d0d56d91d727f172040d972ecd4c8db0bd828cdb4b464a17b592dc5c96663b6daa6ba1a241fc4e9ad9636c428a19ad32cb218495a2cd092b35b645cdb26597231a20d6cd6d86a932cd4dd6d121a26b4b8d11a27d09965af435946197232ae58e86db4d4fecd838d50add0da285085689f44c8b76da744caf566b1)))
(br 177
(k 8 12 0x59dbc60c86b10c7668c768a4c36922a70a96daae8d854b6c21b2ede57cb3b6c2cdb61524db6c876f58858b545b87d5889d10a9159b452620e7069b4f14da7d9c33ec4d369f3508532d6641cb3488db5353d144489b49834cf627442a45b6d15988b8cd6d91c68acca8a870d1b69d1352a5b64da9d722cc8929d7a45c9941c0dcee3399b1dece25d239ab6d635b12e6e88b46c68b6d6e29a83932cb5e841a36db20e4bb2c24683a0c7b6da9c19a9b19adb2389b0aa40b6e1a895c8db1966d94426ccbaf9320a6a6d9a472ce436da246da5c50ca1b07676d89bb443ea829eb6ea68bc1d627f)
(k 8 13 0x2aeb1041d966dd5d639d0a96596610a4cacd63451962ccd236ccba29122249b0aa4492edb2cd621a436c9965d14891454c8a926db6b121dbc5c8b95188124e55235661b6b917b0546c08186ae5462bcb94d851b45662f0bdab8cd24ed15185cb6c9b6390d120b69b0db2a936b31421b74328512132555986c4d4aa5494555d364358d6c1ed72236b96d8bd12eb9658814dc6dadc4caf4afaa22364091e86102db86ae51236c9b09d62e76a9c1c32c4da248f430cb3460e20a8db2c32a6d127d0fa14d9a33536a1589fc2a58e27436c4d9b75b44b1d7213c5354eb7054a257245121bda36931bac76a883c8490a9c2374390a4c53454dedb624e2e142b1356423d2fa2a52626b7d5c8a94d5622c58f5b14e205724853558890902b92829aa42b1be926196973746aa9a89639fd9b55)))
(br 72
(k 8 15 0xbf2dda2698274f2a0af5967f1163dd6c14eb72c4ea8693a31cd3468bf21ab96a8b71029d0b34697e6aa9c209028284ba368d20442448b710282afd4616e7f2ce5b74250ecb45c6a4da251429ab1a2dbc2cd624ed6c5b97e69897659fd7a4b1354357e29ab70a6a857e2356e1b48d59a4c5097e0da46a4d66a768883905265669d22e6a84bd04a1a6a257a69135588ea2047586869a9d1a48d1b4e848d4eb7083a9f3e8292107f83b6e36bf21ab96ad5421ab744a0e166a71aa355130d123cfa369d5c8a2c14204a7c15267d1aa3a9615d46ada47a2cccb0d08b1ed7e5b81ae3453d02a8c95662fc1952640acd4e8d093929aa4092308192acd1a9d6890725cb308d4c9abbd196598d42c3412364623428761a0a050559a742ce0aa0a257b71)
(br 65
(k 8 13 0x36cbd1b62b69b86ae4a18509fca1dc5b61b6a1a9adc22d6f978bd1a2552a2b9adacc143bdc1d7e204bf2e5361735b518458354af83135318d554dbdb7450a94b96f40d6d669d0c5a2e8a2cc4bd678b46c9ba981675ba7d351b9a854dec28da2b30d55997a8b1535ca6e1a17aa12cc2cda213ab313b0d5c8a95ed5c66924152b36899a2dc68942752057215240a857a6d1322856e34423cd2a15e9fdb6a709b638a96a854d6ea1105a291b5b98ea968836d6d13d52c766a4c22e90a8586242a1126a96386a48b5fa6488a36a96a8adc35212c23752626b514854ea914d4998629d5ea116e50553283716d8a0d6ca72861a90a259a37435adf451fc2ccca3de6c6190d4ca5cb88db1b69b1371b6434ddbca62dcfe33551ada2443456cda3fb6ec60f6bfbea9d7355)
(k 8 12 0x908b31b58ea10a95b8b163b549091724c6d88929c6d846e22a689506b6af0a790add32127610feada9a9b16130a42a754836ca94cb13711b6839fc1b75b5351248458db75783a6c0bea929b356da9d62cd1026d84c954486ae85598cb46c6da6b7d31d3a28c5a537835bc1ab67ab8b3a6f064f543b7e1c4b4d5ab8c7a18abdf4c7c188698f43b7dc42226d4d946be8a928c8a63d6d120d39a89b5361a0f67f6dd8d4eb9))))))
(br 158
(br 88
(k 8 13 0x4843b98ea526a90acc535525064220ea79ab3415263cd59618ea94853559b0432e2e28769ae93b287419083893619a9b21da6de28c4dd0c2dacc4d94216d661b1421275ca8c9ba189d2e56643ad8cb1b636d4a6091c63882d5d4a839f420e5339936a13f89acdc57549a0cb4aea0a2ce6b27b189d31c9a932a6b340ff076587359b06aa9f16eafa829d85bcec8d91b82b46d24bc295a305506b6276adcb456f16afc942a4bda68a150cc5932b3adcbea634460e2c3369a608cbc59f492a4e8f0c10b9bdd365e17dbdd350592ace922d36518250d8e18bb4d0d73419091b2bea52cc1a2a74b96769055d099a2cd7b4d13e6196657d961ac1e81ec6d4e9303da4acf3e2cc4e98ecb33b041665397b6fa5aa652cb9297539094b05edbd875314f3b8dc1e6b0f)
(br 83
(k 7 11 0x26b3721b2d26a34d168d91b2373515fbed4cafc369a574becd4bdc36b72f0c14c9378da7c968ea5f8534b74fa649a9d59a0b1a7e6f35107a094b2977788c85835511b5ea2221b5b26f4d17b189a98a1bddce9a54cb36750dada0e5f3914a4ed5b5994d66896d044eda26988d54cd5722cca6b2d7a16eb31325ed25211a654cb946d6e4ec49d2c9d8a6d4d271b9ae7d830f)
(k 8 13 0x344b311754b2c2cc9a91a43b4dbc2e54623482c9d675b1a22ba8dae5b6435967f1114d66e15da1d065a574307433526a6dd064e24ca9b740bdb9b6ef60a2a536d11ae8bd4166b5b9789acdc50e832d0c15deba5ad1b9a89ab060b274fd8c638adcd438933414457266849d171705d8294b35608c7334a0a22b911ba98afcdd278b82cca3052966ac14f8a0a22b9127505118b981445419ab04eb55054af6b218436c83ada8431ea6dd1a1bcab250ea6c1828548cb075416bac72dad16e973adcbe233916517b598d85e9bb650d1264c1d08c12f6b759978a4b050d18e60a942f6b72f0b3a4c9e8254c59b045bc509feeeadaf60a142bd071146a2a0ae492ad2d124a46ed25a563d0835acca59058da4f3e32c65a97972f6a5a5f6f33b066b0f)))
(k 8 12 0x18e4f8c74d61ea525e9a8c74f8c78784fd8c25d8f0f2ed3418d35acd225353b0c7a6a6ac387a344d60e27d4a1358bc44b8c95669d052b0c35b2e2e23c3b8d647a24ad89aa5cd6a314acb63ab414559dfc5da69374ec59cd53a29418546928b3bea3456e5e2ce6a9d87b4422c359fd8649d2f1b78d0fe23e1e1fca96583fd05b75da689f0234d6ad286b6c714229b6f47b0cdb4b8b90b928dc4adc3c93a6b4d13e5654987c945191a22e8a4d51ead59af490a6ac485064e9ba4b4d1252e4d61fd42971464d643074f8a9a6f1715b4bb1d5acd)))))))
(br 141
(br 143
(br 109
(br 93
(k 8 12 0xb1a8dccb694b4307f2a483a9891264a969a9c98b1a126b110689638b2aa4b1a28a2a9b0548a5434d433593b2777f3b8a9ca40dd6e41cff47418a51073f0d6284ee053a99defe0a29107f2462a63a26e33b03fb4cd60fea124507474a8458fe1528741d4d4ebd2e29487f5a490965b4ced4a54d3b296b9a4f1113b299f85cea2a1cec4eca60e34c46cec1a7071ec93450aeb4cbbd0e8e162890e6a59da227f11a508834a94ac7276a9883a188928e7b69a469ab9)
(br 156
(k 7 10 0xd32fc106a96394ecd147418834e8949d430e7e534a6c668e97a0d4253af4a294e50d7e494a75bb44b8ace5968e2cb3b4a60e106c3106b710e41a74a79f83fb0c9d8552cf8d48a8ad300bcfe739ddce9ab9)
(k 8 12 0x20ab71a641a9c3992641afc4e94520ad52334d4aaf41cd7e29d6ed120e1cc839f839a1bb92cb6911297c669ab919a1c4a71a6276d353adda229b2925252a7e4669b3b5c8a70a75bb44a685f9ce7eb9488bf18e5594ecd1459f94d94ae507550b7359431eca1aac932f84f6ee17b439daaca1b1c162955e869b363b50d72c34789306b5cb4d4e0bd31ca753107558b9b68bf0c68f0b99da4eab5ed0c2e556454995bb4cce14f930c729d4c29c6b5c97ad305f9fc41d4d5ca3e761274d93d0d220be5dd4eb72fc29d6e2858ecd11249d2230f4360c4c922587369d5f849c735ba242deeea88a9c9f3e7f5080f2a11bddd4ebd2aab4919050cf6d3655e93f6a84f4ea113275eda6525a5875c4c1c34a705baf52289a6ae50747)))
(br 105
(br 104
(k 7 11 0x4dd42539d451c9153c14444ea024d4e7536c16a6ab122414ea414aa8a7879b67a1b4a9a469aa506359e8e095b49d54a0a69b68e7531e26ca7a3a365226c43cdaab0ab36a24155d99b4eaa788ae459e0a414369d6aa9c863359530948eef622427b38bbb763b5cea6750e64a573a98c6915381421ad4e6d3ad54bace50f3badc43cee51c3fce52e12b4706b3a8912a73b47a2454d1e359fd56bd)
(k 8 13 0x51c13d424bd5a16e6316e774889ed1c5ccee1e8928e14535adf1616e5ec9747bb85b9de7663d6720c77619fc51d424ec3187fb3d1d2abb14221e8f106b70b947aad1211eab143478d385744ab506c33f82b4a144dd40e73d508a524f474aa0d775301ae8e4185d48d7582684bdaca5392944ddd075c827b4733ae4c78a3d953d52836d760ac102dc5d48aec07aa73ab043cae6bad54a8a70c15383ab04bb02d945d91c445721d466c1582895490f1075c8bdacb7741d434712a4ee1e20d251569515db893db2ae68e8926e419259da5218639d1d3b4aaed7b2129a29ab92f73e1362e58771568d52f6730d))
(br 97
(br 94
(k 8 13 0x20458afc485025886d13a334da8950d64568a6ad8bf0af162b4b12b2bbba82748128a844ea25062240ad4494f4617eadaddd4568b12b8b115e2c529532c6a9cbd12833fd4415360a0c20cdebb509724dcb92b456afc43e9a9c8c743d5a83a885d860a7490a2506a10ee51d06b91623fafedaa911a6eaca121b49fd4a5fd37ac81433fc3889b4d66520449fea6a516943d2144d660a5a50d48490a1f8f09ed752141b1d53a3d0c2b28b568a15d890cec299214df1631e8747478374fead5f93f1593f8536b2c7b1ad72f07fa8a423475d4851625f5d4858e13a2bb1d219fd1d0719)
(k 8 15 0x5949e8a1e0e769786ea842cb6341b060a1076327347888a19741d4ad2085f2ba25624154317221d5a334b92ec36ab4ee4de8456e2c888b6b36523060a839f8b92dd192b63be0c0ea94d1f46addb4b6b064149da8e8f20e2c464a9cc9290bb2254258d36db7507508e13ab99caa7121830510250ca487c46da6db38b143c21d5adb89db6ead3b95c53482b06aa50d5a14d9edb543879b444962129a1a255a2943bb75777525205ba8526dd0a94eb3622374c182a0ea6c705bd0e522ca2a5133f0c19ba7f110aca268729418891d42e65212ac1374932528c929a1a250783a38304dda9c441533dc1d1c28705449633b8793d27a951119e8b6aa51ab905bc15295087b52b75772110f4868e11a50d35730d))
(br 93
(k 8 12 0x8335454f225b6ca20cb2b552345222a18a96e858a0b1920b431068ca2c296a9c467a6eaa58220e99191414bb5d15350d22dd041d4dbaa96ac842a290a55ab0d098c3c914485664a89089ac96f3b0e641d1d2a242a921e89539430a75b9327328627a90a0ea747053a18a768453a64e64fc93887cdd4d07056093f053adc833b1222cb05a2d8c51f1e51c94e3e424a67f4314e27a9da9eea24f471522ead650d3d5295149e8f0541d4dbabd1ba14ea6242aca24dda1854b752618c208bf6ea4f161e5052626e9049e9592de764d89b5153d29d4c2ae8e2949088720a2486534dd31d0c225366ea4eea1539ea432909ed8d2750c445955216e5f2a648c9d4305111ac84156e954888884aadf3e5f1269b21d52d52b25b85096edd82827d8e8ebd22227f1146ae506c7)
(br 85
(br 169
(k 8 13 0x20e6eae42c60ecd16e4582faee8354b045c99b0d087a1ca6051d228920a2e9fdba63054a25ba53478732770f07f31ab54e2a45391e199994c49e2a50f77060c167a949850fe48df65f63105a3c9d06bd145cf9053345b87c8299bcd36a0e342570be8a94e5e9b4bbc1c8397a56e2a67a392118cc11299092ab703f9054498d1ebd48860cf452982a28c19ecee1ed10dd22458ab4a8ae68b31844c9c872986694a932244152224d9a1558a9d50f20a91689b53612246844a4d5215a51dbb292f898b55379f0a2b754d97a7a4be636311541495a3c9d06c7)
(br 134
(k 7 9 0x52ca533463b54668d5cf8e61aac74d94d93a0ca291917e8d0c6b99c863d364e29b279ed8ca685ea96f6334c629ab4d8cb4895a6c9d8f431aa14dade7d0609b638a2dc426d8f3941e7ee60eb4d1377b0a1a6db4195acd6e8ea6c66c72f)
(br 144
(k 6 10 0x4dcaaa450f0e64dd1c9b8376ab7b117771cc9ba3a0c5462252e5e54676aadcca397721ea3ceef617b4713b51d5963da2892ee9ddecc64a45fc439da258f43)
(k 8 12 0x234dd24e5b98e750b74686b93a444892f9c848cece7731120da48afe7241527082a46e629a2ce6162571b444a3ca714c82a73730da9b31d8c9c8bf3996349c5f9cef627624652894e45652944a738f1056ea0f7b31837672bf63d0c5a64e51e861732fc9c93bd858ee6a749c93ac615229d6f6349ee693458890ea87a5408936c960a9114d88ae415cea87ac4c606d43e8f431735394335849ec7194bca189eed4adc66c74741dec29875246e60dbd1e4f8313d49e8e4f65f6341a2cb99272f73ba18dd09dab6e65ed0fd1a9c122dda3a0ec6635e86e97c44527b98910da9bb1a4c4f6c65a64e51d879dd0c97a864d80bb050febda3e0e4e2236b0f6595ba49eb6a6d1c25a7a376232fb1a0d8f5d))))
(k 8 12 0xa6c3441cfcba8889b4c60bfa396f292a625460d0e9d9fc4506c7035d1e1a27e9125414499a3c357e27e910955368f0d5b84153aad12a8905322493ba8531126324cda242792543da1d06a963b544bcd58692914e20f062560f4743e420b7338a949dd418d120ea1c4cea9499b40652fcfd154e836aa5262e494add128363b34122bf07bb1adce61ec288f7474985ba4d4720b0f08d94a0a9116350d8ea387b29e1e0bab729c5f90563a4d2215ba83183c92a752940eb393c92a66a4d52c7050a4c679c89182afc29c1ae8ab89d4e6122bda9c82a24c619b3910a2559a750b8d360a9149adcdad1))))))
(br 138
(br 94
(k 8 16 0x50a323fa0c3faeca88c613b39d8c2de8a1ccff535dd9c20cc3b18a8c3497d768e10da3a2ea1246b15d834d3156d24525a7671025d986b1334c6ace30d622a37b6696318b23d2ad33ed1c26491a496266c8c4686123506434ef2fb88524344fb0dc1a0c9e98ebb0bb508a14199f47b0c23da208fbd96c6d449474bca3a54fe1423b1cd2f1a28f1dcfad3a6cdc0fe91b9848d2424563195ce4651ca71633f92349e1a9d122539233fdcd0614c2347f48dcc0b23cd8cfe4dcb995bb19fd22835589ca8456ac44e54258c644c63211ead589fd86bf0c636cbb4186d43466841a7502a1618db54c6d8dbb1a0cfe4955b26e568af689434769c1c9b9379796312f41a941fec6db169a4c8e4e5f428da498931449a27969858d22db0bf4e95a2933747a1b2315a5f4db9885c69a9186cbe32cb)
(br 104
(k 8 13 0x15526f4727a51cba2b6545399b975432f08f9b81ea7d47b39429536c498931222c71728a0cfebf26eb1a460855b70212713553a9230ff6318e214ff554f98b247552ce29b5348eaa7519a31c4c537b193ba99fcfa9fb8ac431d9a5f94d1f5221069187f2b6b1a6d26bf1075595e754e907033712a6d4d23aa9d4988cd1b6cbb389bad8a89fe0e9f58ca45f869a3c5fd55719b8d30bfaf95e9b02ea6d3a2fd4a679c827aa6a6ecf371739e9310b72bd3669d9e6f390d3359b632c1febe57a6d63553a8555377317e49d56cb15e07f5a536bf5285fc9c2fe2e9b55d6c57804ec5f07554dafd4a254d35b93155498aab7145d5737418a71a6334b14d997671a649d960fa508174771749ac5375b0c74d89e9fec6918cd69cdd3f11)
(k 7 13 0x50d142aa915f97650c444bd4213755a441753645d86a188b1c2b453b6cb0c35324dc8136d622842dc93339113a95a44450a245ba9d3e9902b5126e8e3714453215b17435437b3689bb0c9b97e9322424d96b163b3449d9629a1ce23371762ed222fd2f65c9e2e22258b0c56cae9072749afc24c49a942feab1193b2d8ec1)))
(br 148
(br 131
(br 144
(k 7 11 0x1559a9559ed4c53ae260c57d42c35dcfc4f836f06bbe359b2daacc8c6ed7d7633491b76ab4317a5a66a5142f6eb6918669df6ce2f6c20bdb3da67a156cd1a266e4426cab66dfc30d422fcbb54b76ab47)
(br 180
(k 7 10 0x5926ad50e25082ee6ac327d720ad2e66ab12fdab17098a643eac49aada715f85d1b43687f9aa7572db1726e898a86b19a96354ca393191cd421d3b558dd5dd0cfe54cbb14258b0d1a1b6bb69af427c51cea4909d9fd3ecb5884e89d3fafca693ab91433a8e213a9f3fac4a387fb1af5b6d1)
(br 162
(k 7 9 0xbd0a161926172becd577672fa2f72298cf446a7e284a75e8b1952bb8b9a2bf0995f8bf688989a26524a1fca953a857a344b3e44b38bd276bea893dc8a8572db0bb9a9024f86313a7f6d9aa1439153448efa50cc57a0b6a748daa9d4499633fa7da2b1)
(k 8 13 0x2e45ecc40eab96d88d34d7aa109caae86089bad1da6d12b6054af5b636d9a81b88cd1b77119a335b6a9a8855b6da217a36d536106da3d535113947aaad15385eb02a10bf55b44b895b1755ee454268a24b882f70b915086da0da2a736dec6da2e2c49db6d17b186dd1da645cadcd64617f170b15f850d0c4ed7d72db2620a76dd4d35508cb58af45c8a15e8835f8750fa4ea7d62d1c6827db6b908155af41cc68a0d7e0d1aad4d969d1a24f4bf9a8836da9c2ab53658d127ce627e46b1bd9fc172bb9aaaa2f4cb5885cc5c65af4d15f82ee86b9262bd14d5c97aa11354e8a3a3d312857b9104b1514e9c57e27753102bf68d55b691))))
(br 161
(br 68
(br 77
(k 7 10 0x30f7b0916a99a9f19a6ec844993e30c4fb3503170d53882eb75422ec4996e83c18989b45ca0d690cdb8a6290d7c7248b1c178a39d51e4e6ce0b7aa8b4d9e8e75117aa856d9b47cba0f061a1485725d1ac1b6f69086d57d8ecd1c8b96992141522d1)
(k 8 12 0x121204a39476e9625cb442e2a9c957a2aa5568f215cb4ca38b6ab62e28f6d6383fab45a6a690d1d7ac309d95f25688171bdd1eab230fe0f68f695cb6c3356e578bd33466d4da22d347908a3b1c6395960d5b3f45c6e8b93768f21618a927a90b1c5689131d2150af5762f451e0b5345c689476ec855618e4e563c283fda6a2bd05c68f635bb4457cb2c8f4a2436d536aa2649db4ae5b683068b6eaa3447134c34d7a49b486d963550bad2e461625598db769488bd374688bd2b45edd49d31da457eb26dd558e54555176692ac6697b7190882d4c5c6fecbb6c36d539295917adb9dd7c17b69ac89f6dd9cfecb))
(k 8 14 0x1069b186272d14d9b4639b61d5a21b6d11a223b69453282a54231db6830fecb5ea5c54850afd7a2ab4517b69658cb17e65ec49c96da39e45568f976dc8c0cb27a062e2acc3056d9d036d0ad4d99651d0783638cb28eab68b744d95a1949117e62122bf14747b0c438914783f98c9390d3ecb918ab0eac32ca344e69b4bac431d3636d7e056f0e30e46c0a84db7b11a20d422342daa941a86beaab1caa997216685a53e919443837b41a7e918c71229c956bfad9474e64a6d15e22eab65a5da2196ad48432e8355b1c1b5216689b639390fead65aa42bf2e4797e284a91078313a548e5362a596d16ea4c2ee2c67f450cb5ec84535725191863afc9b1b6354c736e7eb92f88d22e90a8490af48b9311293d2fd8e2fccb90aa5babb))
(br 173
(k 8 12 0x24c6164626b233751660d235498324d8ebb0b19f86d2c57a0b6c8eaaad8bb0c58c9354da217b9f57e6a2a42868a54cfebd5d8cd19aa906b5cb45a6a71790619fcd3afd9e72273679e94530d23135a5dc4546ce9ad8e623352759c63973352ea1ba44d4ebe152932c4552a68993b449a923938912a6c75155317aab2c49850b36a6049e1cdb7b5155219a6d2f65f9119e9aa1266d66aa66a2ec516c731088aa535bd935b486ee145f962a9a2d562e2be890b6a24da10eb9112cdafb0c2a6be6a898942a966a4c5455251c93508a9126916a84d5527b668b8d1d355ca0d8e1725d33498a9c4c54eb117e2e86395e5c974cd4494e8302ed4d562ad4ed31679f85fd9e7232a2c51a2cd9c5fa868e62d6730f3909d31ecf639e84fd8e6203ab3552c7117c1afcb1aaa4da29b)
(k 8 13 0x4fc20d1798d8c509ba58b0c50aaa588a5cc40ff274ed55b60ff550ec51eaa835dc8c1f6f225c4ed4b93c8c4ed11afb76aa1bfaf9fc48d7abb29e62176b1cf4113276da4224f4b8bd545157a515a28b849b0e7f31c5b2c929ba1a3259f8bb155b69ba93b1898ab5861a29b2aa2442474e97e2e62db01b676d14d9cc5569a334bd9886a98c9894d76334af88e13eb198b45375309f6697e152cd048e0cd624662d14da4c2e5a215ab94b8668489b572db0ea9c83d9285c8fe75aab469a34662d3538bd0c756e343767660cc39fdc430e7e6ece44f8dd5dcf41fe9a30d3b4b9116ed5417a9131d525d5a117adba8848b6e6a30cd329a288ad2edbb53afcc59767))))
(br 93
(br 173
(br 94
(k 8 13 0x12751c61c8c3052a18ec350d64494a13f98eb4a1f3d0ddb495649ea661c141bb759192769895057a298e15215d434531c8e8b08d12c8b568aca6a534a9fd8611260c1445d359e8911fcc331e0aa107b5093d609221638b8ccc33f8891ed8e9541cdc528914695252c43b04468a1c8cd6b156834e4b4708730e8723167c89625259160cd52a4d41eceed358c376864b04a9de8ac350c1c2944b3f95e4f5054195913545d2e46a713ec18960fe4b21d27a993510f434c49895213b4b48c3646cb)
(br 106
(k 8 12 0x52c9148c2a6a52982391843afd07170bf4181233193afe4626414f23a5a461a8b127b89319195344488a62830afa1a4f238b821d3ac12c4889825b5627f222588637225113b1960d14436a21a691d2d67b4898a1ab8dcc144fa86e3722919aa546356349d2a2560e10ed3539071a6499fc2890d44a45369f2eaa6842d366a4c61a4e42f9369521cb12629c9112ff314aa0a588968a1236ea55052c5224c61ea90b1c18b3a6295414256a655d0ca62549b14a58afd262b282aa44e45d5f93782a4506c7)
(br 96
(k 8 12 0x1c46108e167579d4e28b087238e29d29ab488714ad329cfa46442c155a7f0834e95d2b54a14d629120a0a367414ea1f45119563451220a7cf95d48a8a5d0cb29c6e48a766a9f0ad42843a9a1673adb53b350b11053aab66a7fa288787aa41833bb0e6e2c44a89bac448f1aa53b9fe865149113e275635fcee5dc3bd8d225512a2fc953e8c3126619dc58a455a7f9a8245964f4a1092509dc3f89d48a2d7f699387b60d55307632b2bf9434d6c67f43d5317)
(k 8 12 0x45c91886a2e7f17e8bb1d4b650c320d8e4364652d3d8bd3455552246cb14a91afe2f11058b0e2e2c52a5744aa1427c952a8952a50b9f13e144a12c52b8d3f8b107b236ced31524aafd222a28752cc88512fea28d44417d074a93eb1a287b2958f3509143d4a2453f828bf2c29e8919889143e9aa54149393d57c98c9cee244a14ac462e122bf59c9ec5c4f62e2fc98a7b17a6a94aa8aace4a21369324e4da0d2224c29493ae9529b50c158edd))))
(br 163
(br 131
(k 8 13 0x4854b6521a244588fe48a3448891c34fea10c1d0e77696dd341d55236cce0ff671b6a1698914850f0676dda6873514add2422cb215285faa56227b21286951a6a512ab19ab049a82bda735b38939f9671273f5489bd8c20d53234589a89186a5429c9bd08732e4a727c853e184a8a349dda41fd624d59f2775148afc34f3ea8a9ca1a1ab96db5441921448792c55a1a6b19fc09f3fd0ca73b30c2cf69a1883469a6af4a93f22c9f06d9ada626f43299067f50827a6d9fec68348d4ebd)
(br 155
(k 7 12 0x1ba60c850d21a5392208360a252390aa427ac14a8909f50d53af45c982c8853a7ac1376423561a1fca69ba9111321548c112a735ed9caaace355221cc4654323142a4a0d7a6466a0fe48d22d5868305078317a4db0c2dc86c67472390a2c1ae4648450b05a6355369f06ed8d260c35cd3490a92287495fe7225512dd4d85250d4ab54b1986bd10d5653d44d3506c7)
(k 8 12 0xc117a6e8956098c26aa526ac129d4c6a86d9727f5293527ca960b4c2f3396389b49e7e0db9d87b36c8b4c893a6477a31274ca0e4636c26d224e6c613739c1a4ecebf18e29463b76a2242a53745098ebd33905484b499352a46db2385a5233f921a98dd63e0c0a67f528c319e46dbbf854b0460e422472154d4c6ab1c48ca55cb6cbe4d521242a912654d9c43491b4a46db126091b2a94d56eb1d7e08c4fb4c4edaa8916260d4a2c4916ad34548c1a9424d22d563b753743)))
(br 158
(k 8 13 0xdb8ba245651241cdc58c1c45d12528d30f6c314a839b8699873583a8431a0ea70d383890aa54a50c7f34c14d4aa944b2c889114854a2cf215e826c939bb1c53a0ea19438b93729e0abd508c722e262c72169aa5286484b2d854d9daf450c1552dd20e5282392150a96762867f31c6dd4d4913ba1c5e9a1fca68fea1030e1e46c1ca550e243f88394a7f15369c3ea25114a21f4383ac66a0a6d46e73f0d6cb0b5c8535aa9174fd433788ae46989bdcd43c6ac68b94334d632865b9a78d5e8a90a1d9e76bd20a54efea1c5e8a2a618db1d75499daf455459ca15ee366e2fca4b4ebbcdd07cfcd49b882e0cbda1c5cfe32ca4a2e4d2a665a0f9f878bd50c69869dfecb3b16b9bc4408557d2d5dbf82866f5dc6911196b1aacd642c1)
(br 92
(k 7 11 0x20f655c4306a5a1c9c486e2a6cdc2fca1c1db650c2c4feb886eadf43b2d24aec854b3b122041925a6dcd1abf18659e9b373d8bf34c4f834cff676da9d4a2ce6d9ccc3296d383cd427f7332ef227f7313acbaa94d3746e935a6a849f93a6ed566f11)
(br 110
(k 7 10 0x63a9aa50c74894354b54538a565af426f6721f43308a197192af64229424d7ec72f52217b4313963cdd422cf4919755065d7d273728a4e61e4ee434354c149b8509233f1974904852691aa92150cdd8f11)
(k 8 13 0x10d21b7326a8695a18e9d15582ab67e5f1a6275065f9ec6d84ab6e762b429db621b694adccd39ac1c3b90e5a52a1b7554dc12a5129d9d4e20d0d2fe38b6cc721a0f6d2955fa9428a0e1e5075689312a4fd0c8bc1d3613a41cba930d6735fac49884743457a1a839b8474360e1073726b07569832953103cb1d4b430773f923074d890cc49f8536a66329ad39ad9c34e6b0753aa48289d8a58b9de6e83816f43319a6498528dc5f41cdc4c677074a90d24448a5445d2b6931c434fe435221269563cdc4ed318bc1d3612287aa4b3b6d0d53a249386da467e4fccdd4d4a053543696da24a58b834d228903dcd4a5488b72eaafd6512951a64d58b1ed86a120a1eca52b2894a83372590cd452c1542839b8891312866b6753935152a516750e0a073becc44deb3439da2596bd))))))
(br 88
(br 163
(k 8 12 0x1228954c930b6909213a92217d3b6393b4fd0c5e923a1823e92aa87fa1c8d22bf15248ca649563319221fc3992691a457e2421f4fed13353f07049a9eb622456e0c60d8e6e091459b7351b78327a2f2aaddc47ab60cca6af9ad4e0e2e4a6b441d5a26da5cc118ebf095909354deee18c910bd68aa72157868dec60e929f2be60d7bb4b6e7707a1aac284be142bd17aad5f83a87f6d93763db4254b3d946314928b2524a1e8d8396f1163fab44d60e1fd12679b8c74847f242638893f99c172893fab45c8631cd2b0fa1af51ec31860d69527ca1adcbf6a854c3c0d40ca9f2a5575383c859a50c57d9c44cdc9f0734b89515e751fd136d29da29b)
(br 158
(k 8 10 0x41c8bcdd2126e838a94d454e0d964f0cb639b65499424335549351535331854eded139a9c41db6335361f4be98d96153ade1c1f4636593769a193715241ef60ff079ad4cc18cb278db4d4cb43aa820a9365b1c2f5962f54210731b2c65b44fa7fb1a7c0cf3524e86838bd076a1a770761841d3e194a754b34d14d92f17b514d49890726a2fdce76731359898358d3560a4c4d4bd988b7ced1ec31599d823cafa19ad0d970f)
(k 8 11 0x41d3126a4d5316890732ee67322e9dd0c9a92123d9ac3041db74346836d96895e93f22f4318e4eb56aa4ec32d7b31126351434669a4e8d8dbc6d9967f5ea3ec69120e126db5393641466dc5831699d8898293baad0cd62a632d3ba1dbc488cba9a9c5359a9347a7c4b91224d178389f2dccd4d8bd17b431436397a3507f18d12499ad964ec8f08f63b344dd1ebd61ab413ad183907618d14d94d13a7330c4eb449a9492fb312b34344af5970f)))
(br 83
(br 163
(k 8 12 0x27f0626a2e6a377a9c1c1d483bd8869ac48466c36ee83c193510627ac19ae74226d30db1cdc2f6a9cd5261a2930aae7e6b53bb89f05e9f66aa119b0d21a4351693b1d6c076bd24452d4c5fa4ece106d526a2359a5093d86ae491ac62db23c593526a3715f9cd8d06bd83b6c49ace2428127c6b5c90d10a48d9c436b61ab53b390d3c8d6b96890715383d44689110aad34ead1c69b424eb683c3c64e7e21b5383c859a1a29327e60d16835fa6c2a5726088d14ad107d31b5590b546093d18321aacd6f60cd3e87320d42b70c5ced1e27b2120d42c14f8752b457825b6d42b90e6258aa903353184850777a9b060e1523053f350936093657b46b62948918b4498b52b4490ab61a26da6b3422418d1a9754852e9a8d295a21a24494a756dae49e825642689ac9a92eee2f6c9c84e6534415a25de438b9db06ced3)
(k 8 13 0x1315edccbda6e1426db9d35050cd6d9531b67f2a74568c445ee9a1679db460a48467ea6d18892115ed10d354ae4276d39bb066b5526e828b9d6cbdcde5e1834dcfcc1cdeaa00a1555828b55e9e6b370559fcbedeeb64d42acfe4d6f75b9bcbec68305b99a1cd3b60cdda62fe9dc1c4d4d3c3867da6c1bea72aad9ea654430e3059f3fcd6a61b6304db359dd9c566763045a5826d9acdec69f151ad85bb353626a56da24d4adc4552b9049ab753167a9a1d3bcfb05a634424cd3cfb042a535b1af5970f))
(k 8 13 0x2a454ae445d553683fafd52c1054945822a4cb0bf558f620d172d33bc1b454b590adb0c10f83e25867518632c1cb0cca31cdb30cf7515c8971ec6252e2c7373d9d43da95a20bf55ebc2ab1741a0e1899ba0ea1559792d2644cb6d659d5833522e1c44df06a16393550c4d51741afc50895a194347b0c9a82948ea9c1b2d830507f1b58630747136ad9063447327e83b9987395f8a94d42a61e544b393faaaa6738309fb3db59603695e9b689d48ba7e8315268dcc24d8ea48c19ad8c4fc4fd36c79c89fae45566ac141b0e6f1117e2fd07a39079c89cafc6883066ad1a1907494c1063d8e6e83e0542835595330e09ac1b4d0c304c650d2f4d50763089184c182ce4224a24d5a223d4360c3d962722244e5130528d4447a864e4a1c3d96c121e23cc4ab2836088f0a2c1e8e0db81ada0d1a2fc18e6f9ba0e8354a8586bd)))))))
(br 145
(br 93
(br 92
(br 143
(k 8 12 0x13a832cee25152b1712250c34123453a8b1339714e73edb06190e99a586ac34e5ba82830d519c430e1a7f11a18cfe5b49dd06d22c68a67146536c2276a35ee824d6dd0c1b70d04ad05b62e2dbbad35325350d6a846b6d631912a0a0a560f4b869ca1bc671dc0912fd3d665eca2e9eb67b08d3ba9c0e66b4c85f5295d4353b539fdb6d31b617e6da445fca51a075a2a74a593f5f9b68d88887d354a27683d2c46b6daaa9)
(br 148
(k 8 12 0x2fa9da8f550a5a7727aab2c586c64368f0715a36c6da1a91127cec847a2426d84eb6f12a9242d32423597d5989d3368d50cd68b4f08d909694844fc36e22428d13e48553550236eb5590c34ff370596da2e24f1713adbb88a5c5c4453adb5499f0915b5637128a5156649eaa9ca0f919a8b3122db14229adb49ca93aa8e1b5b0a59d61a27e4258941099a09637b1b636ef67f0f72c6e3451323a8d3a398721338990b8a161a6e9d43fa8a2846ad0546551ca928db044ea1235b1aa41cea7f3c87f14345244bf89242a093236e0ec321a72952adc29212425d6c21d53baadc4baa427f56e6f43)
(br 173
(k 8 14 0x25436d7f2734cc88b1236e33509ad257e27ca5aa42352288b6e0e591b68b858d355d45ce51624e91b35ce846afc29b9f11a4ee466b07bca843dd523dcbaac4ee13558a7ca9658db53852aa4e509ab29625153adb5fd542a771529aa9a8b11455689395ebaa30d62fd523bd2e2e72896927c294133a0c3f922514aa61d47076dd0c439416aaea20f1720e77a583ab0aa128a4668ea70754897da083a83ae87373550c1db70d0db3a89d588b133c9a8b769099526961dd630f16291058d769a0de2c6ff5d8b86f4ca8c13450c3532305aa26a9d0ca51cb56255938d51b6753744c9629d8c9111464a8a33ab54a55490f1329112b2d1aa36d4b0d6983c8cf35d2c1ad22223450ae91cfb6c24ac51ab3)
(k 8 13 0x50c1d0d13565a7c4d51990853e0f3546562b320e485074f86b03ba453a1dd1ab111b2159d94f706390825b53a0c84434fe4354a294a09412fa64cedba184854526b6d375381ab5da1c84908d54ac346a94286833a0e86db838a52641ef462a50649ca9b9cfc4a8a94690d4c98c468a0c341ec7f4a91b6527532484146f27f528b69fd62db5f8af3546aaa4486aa86c9c484ce67c64245b6355522426d9cda7071aa698cf2329f588a0e7c69889cfda4cfd15b61432790d3c133534368212a609cc4c9829f26818e8269da52133d0d6747))))
(br 106
(br 143
(k 8 13 0x2737b04ab04255220be9544d06f6b712ad3282a589dd06b343095ba85052b753b8a35389518359419752344ab4ca28755192d5361ea959d4c2deb229c4a94ea928a51acd3228a51d65073f1661454ac64b1e7d7e17f7d166a18b312b458cceeea12db6d8e97170a3254c2232614c899a0929505230d132488991520f65f11930a0d33450a91ccdea35981ee7ea94342a6a3a646e08354d169e0fea9576777d11246532153854897d4e29e39896d4cbf450a2d4f3e398b2a7f734c6777f0b127667a2841d4f3f4713b308a2ced5248e352adb)
(br 173
(k 8 13 0x3aa542c55a435634a95c2c55a4c50d21b8d4add45193126248c352a17cafa1a0ca58a0d2c2867f5eac55a4d457a774325aa096129b4148c352b0702f2c19a9f452535a5cc44c95248c352a254bd262a9518a90d3c2a44a2d1c09aa9a28a9518d321b8548d3db6a709536d0f28e622362210fa1d4d1724e50e330d14636da7410c246546a594528db7314c90f28a9528cdb2e6879b6194bf9ec7721ea751cc46da1e4a51b11549351192a55e956094f0ca1dcd22f90f09dd249aa32ac9cb482f4d23e8e4cfa294f49d471934219662146659683b8e50f4eaa562b308b9d851c9d35599451fc4ecfe4648da2a640fb2719a45b62c68312b6d024a44ee265677d26a28e4f3b24e1ee8a3f83348a2e2ebf)
(br 163
(k 8 13 0x9892186a542f6a66d85a6f654d5e959bd0c252a9908aeaf50d5693108354c34909214689fb4a6f434ac1c485a64c50d54887c34db1a6465324655321a79310470d1a6dda9e4c67622ede2ef0d31b55bdc866ea7132908b9a873b1211fd330d4a8458333fac41d92733886a772126a65b6bf1214c8891543482a76524a64b14a89543c2557b216091e4e27f4548490d3d438c85b43c5245ea5682988bd1755752a7912d4a9864299053a66421cd2ac1698832a74543c2c25715f6fc1c842425fa7e7c53cd39099d52b3)
(k 7 12 0x56c1c20d3246562b3046a0ea2890d3e3299116938a4d3e32b159d944c64e05f48a9c6d9315389da4aa326b21599a44c9315497e2c4a959d169e2ab350a98ba1b6326a14f3590d3e0e2fcb117a989a455453d4eee17f31b185d6ab7708f465dc5fd8d0610d486ab77359fe6e166b11b61454c97d25598a96e8931327f162a30be9156e144885855abd2a4d215b7b4ecba97f273fcde8729))))
(br 96
(br 78
(k 8 12 0x9a8b13b8a9d95354ac5cb311941eb22250752696bd03b9557a56d1f438adcd499135add26962657e0ee9508ecb12a9a952bf0fa1dcaab35885997b192dc20f4b2c6b7352484388ecb232b323e11d964d567910b1d6d9f8ba6abf2921631917dadaa62e0ee2cc657a9ad646f4512a658775988fa548ca6acb2cf22127adb3f1711758932b35f8b32f507127add26969117a2868faa50e127add2696093c5eb6cb149379493bacd630f)
(k 8 11 0x50c2877b5a52b591351232759ac429c939a6b3a3c842a62a57ea5d35322a6d32e2578872e295bc953b2d2c53d07a3c857a1221ad3ecb13eb30bd30aa623ebd3ba556229f150a727c95909215e8bd34d674716209558d0e2e2a77504cc64d34ad657b1f39d145169a528226e27f5e8a92957e0baa1a7cbf29a1867f5ea55620a1dc4989437d5ed1e4230d3b06ed1e428b17d37642264b1adaa45897b58e2e2bb21a3a2a952b80b1459f6ba2542ff1990a9d7b47095a187f5d4b15ec7c47d625fc54e737))
(br 94
(br 78
(k 7 10 0xa3514a916e87a721474329c43c822864193a32b34cd0450cd64952a23446a6566b10b10eedb5983b8f241c642663246722b109993d2d969120e41822eb30720d862b6830aa469dcb711f5b9392aa9db6a1)
(br 134
(k 8 11 0x1a6ad14d6dc54bacc521121baa2a233150f228965a2c849215a5990426a53312a90f15a2b6db5992965c9cc29910e5184a6fb4b98a42a91210bedb59835accad48417d66db129a5a42cb24a444a44ac7c4aaceea1fd2115b9b97c1aeb6958387f0939ae6e49c5541a8c2fc859e5d41dd2a51c7c518774ac1c83619651d4b28eb7f26b8d47cadca41d4a6ca6fe1134d26433b90614c8833988f9fc778502fd36b6069b0e9b418f85f2b73583e7db6a1)
(br 57
(k 8 12 0x6733e8f1926a4c64f530ba9b7271b6d3090962cf8c8a1245a7451216789936cd234e8b2959d3c4a8dd948912427b92594b4d67430db5b9a6286861426dadc17d425053159b4c50525ac85052a791865fbad0ea61346da5411a69aceea910db418b11852a53a64bd8a71af766ed7b173b6a4adb0c8d333817d3b6dc6420db6b71b6d3c2a868b1f1120b1ac94334eeb1f4a975264a19866b28a5184b1445d03b50efeb1906ea77242835091f2854f37)
(k 8 13 0xa716653b6c48686698ad15a91145c8a42a19ac1c5b6862b453a1c7f2240224e7d24e69904f24693717ca750a64a1832eeab13f9830c258dd42a6eb1f3dd463dcb0943aed1e42504b10db548db509627f0c24c5522cd620aa8d50a8c03c9a53361358a1d868f2194850c28ace4249262289546113223566286494aac41a6990dbc8a42a6ca4b12488d2733530899184519b729132b12aa84508a16d8a74caa68a65))))
(k 6 11 0xe737528a34e829621d7f2788a740b258511a4a753793a95222352112194856d4f4eace4ecf508bf0ca486528d08b95f1a4ea9552dd)))))
(br 101
(br 148
(br 147
(k 8 14 0xabaf44e97a9f2b46784999e81ce94c436ea6e8b166afe9c845a1acf09348893276cf51f26c669011f9340d5e8615a49484911238ba7811ecd5c95a8927436eae2cd5ab128662e9e15540d0c4f890a7f3737ab9af2e17ea3146cd4984eae490937baaf59f7104c48186ab45fd374fac59a15aabcd5212438b4dc90d0c4899f0d5c8536a655c56d2eff3112121a9fab921336a7371754854bcb8bad4d21d5d0d7a7f13136ea652e1a58c1e57b750795ed2ca5e7d222ccad15a071a28907f4f86b27775488924eaf6d22f5a32eabbaff170549228b27da22ef4b8b84fe7db7710ad5544e96255c8cd6ae69c36d0db1963d889ddfed20d19bdc458cd6af9122e6d836ee38b4895b4b0a99e4655e8432259b751164f92d6d9552977186939a9e7d475b)
(k 8 14 0xd11b7451fc68a9c66a4c4e89d4f898a7d9ab11a21d69e1024b090d16e2bcd3d1e03ab6ec656d3d6627f63868ab8cd90cdd391a26ed16ab6d17a568910caa3b88a30bd51ab4218b8a8cd69f0bd35a456222f4b0878328ac1887a5dbcaba9634a8a28a49296910caa3b89ad3a14b68accb12b5262b427d62d10ad58851e0c3ad2d3ab9388a309b570ad4097aad93a2769f5890c3a8a39d95c23cb8c859a935492117a86a429b860d473b30d534352140d5cff43262262db27c83ab562085868753e9522053ab304eda6ae29f4529e9dd5c58ca2db4fac5a21576d945688db489d48383fa7c4ea45b6b15c92112219e911e84e87a913fda44f8d19c99456ac69c9e57b3519a5c856c569fea690a257ad3))
(br 138
(k 7 11 0x28ac121abd141a7a920bdbad06c2505492ae54f3f554e855562d10b1d4c9f47af66e29424692bd86c9c5056627ea6d842aead86d059a6082453b3f335621233f05197f8b48a726b1229c8b7d76c6b30abd0537ae9634e54513f37a4a3c27ca236c5055a7f282506e29d48c357b19)
(br 140
(k 7 10 0x45c93a5f6b145988accd44fc849dc5d1e2e61b571215e9723749aa428f173714faab4f15a2b582485722b52f09d89da3d177f4fc857a1665eaaa910ba205354e82a93a992ba2652198dfd7a9f13e59ab5636f05ca7d621672f22e5689f172915eac4b604ece65ebd2c5162b22057f8baf5475b)
(k 8 12 0x5eb442457a2f4fe2b4b188ba7af42f55a7f1cde4116c143a9697a74839634de5e751021453a43c32745a7dff2297843d17b72b88b30caaa1e0eb117a12f68a053a63453d67571165bd676352cea2e39115caac1d622747515a4fac4e2275592e4aca961176397af4ff5b13a528514aee453e87a75621f4a5a5e58a7582294166912aa38a7d629d5c9215656343c98b05390bfd5d3e9cb8e4bd7fb1892dc563a798ca489f2ff3b839fd7b65047cc6a65569621b31b18b11539890f22e932fb98b12e425f354c6c62c6aa5509f5e8b9b18b1aa98e9e1a259a7435966b90815e9372e5637503eaf54613a3faf51643455d2d5195c2f5165f0a34191d672f1662cd3a5cd2eb727))))
(br 109
(br 143
(br 114
(k 0 0 0x0)
(br 156
(k 8 12 0x1431a6b311ab710227522a28752dd1907561db73eb908f465222b76fc69294673e11b4319ba59236da2af45c9433a834d66d5c681aa7f3a93ab91418caf68a56c6193a22a5f45b789d5b45168e9dadc0a3add157a2257319cfd74948a76a85e9ab6d16d5ee352217f5dd3b5bacc2e50e35632a751cfc9d88d275664ec915f82fa9c2a5669d0a9275665bd75a2668b70b2dddaa113114693b6d0cca64a93f8835194ecd16514a9da0a220a09fe76636ad75721424896689079bba761e4489436d469524949d92f39ae56e9d16146a822b26b20d42106a151812e86adddc2bab098d733b5f9fc51eee466761e48741a9d7b7b)
(br 163
(k 8 12 0x1b5451fd728f1451a66d47acc2642da54a13f850a748b35857125bd9cd66b71456257b549a6355712f6bd06bc9af6370d52daf65fbb80ced257553a2e4e9e51417345c4d753f155bf95d92dee76a7094a9aa95b853d4eb76682f63753aa441d4e54892d4d426d0a1bd97b268c3cf9fd7a0a2af5420fe99a097b19ee42da8a8102a7412fadcc33fe7d72830264433f97c3fa0d721ec834ec41977076a9e7cfe5f4a845d14a28da9d047af6ee2aba32f79f9d9fd7e0a1a3ef7770b1bd8b9af74539ced6667046aa4d55c85522420652d107333858c64d347af56611253b443987f2f8b90e67f41af40be952ba894194ed55b841dec1fd7b771162875dc9d3c464d62f5173b0b18c87f5b9cd7e91)
(k 8 11 0x2344693abf08da685b9d652d11065057212a5f9fc0c741a18955ba76c213a8316e589414eae53233e95232b69cc4aa3c62d3b3394528b6d16319cfae69abd17e29eb7668b28c3949fca0a24a18a9bea75722777d1454fca65f0a75bafc11aa7598a6a9d6ed107f94912588ae9746d6a8a7594b14686d3453ab94897d17c549a6b3129988bdaa562cd0a7598a9245451c4436e2a2902a75bb44464bd94f30ed329a1a7e1712875bd8a8d6996853e2511222b12e28897d4ea5b29a2ae4eb55))))
(br 123
(k 0 0 0x0)
(br 138
(k 6 9 0xd32c486af4868819f8b0a368e53549112d316140c66b610a28e97295a75b68acc1193fd1cce11e309fd0628b195894910d1fe92adc9c58c6522094d1d5b4ec9da2bf)
(br 148
(br 83
(k 8 14 0xd5131b1a0c2e4a9bd93107558d566a172d34095329657dec355665cb4e8f5b0cdb88cda988f2ceda4ec62d435b19a5fd56f63135b5bcaad5c2ab65abcee6a3544e5473aae5a70727e284972068aa382754d68d145868f211a266dc71264c5f0a1419676313ba38a2ae3634190d5f420cdb634f8d10fad548e243568a22e8e01dca2d54588cb34884588d3e1aa8b15358cda15d1615c695183d07975b8b7aaf710692ae28f13bbb1a0c2aab76aa445c83adf4219679758da22424d66a7e6a2e4d511659a7c43486acda2669712c22afc9c4d55475c9d5a74f)
(k 8 12 0x17a5cb4c152815e9a20eaa9152b719a9f102a35c8c3142bd09fcb88130ede1a6afa3ae51f430a15e851881277474fd0d7307055479b69b50d3a81d50b0d0a13a9b47d688a0a8ca0a6436aa5aa49c48adc56e722e52556e8ed35eacc51eda928b9aa95708f2717268aa4356aabfad89f0d7350750eb3515b3ac9da2245475eacc5148b54922bfa79532a76d0799caaa1a28356e8b7b00795ee75435b9caab358384eeb692b44b913e5bc93d6e725ee8fcb02a47f50af45eae672181506db7ba39e45985ca46e217b41dfc6899b5b0c6b9aa8b8e4c6195593dee8f97a1a7461a0e23c90a5d66515210a95e9fd7e5ed07068aa4b74bacc2aeb9a1a0e04d4293ab959d54ea1e46301f4febd2fafc53ca3d0d7ab9489350a3431435c9352a5a307093954968fab768acd3eb1))
(br 83
(k 8 12 0x33468a94479195cac4578af3a90da69199db541fd724c853d72b71125cc657a19a99172b14f83fa9458b34145a792cb98caf4ea0b7418eacd08334d72a511e46572b119ee4a78374c85bb543fae676344548892a4bd8deee56d07b18a9d1521a7af5065841733b588b08a910e84b15ed944354568d34bd859a62a934e0e1a37bad8b2c869ed53a8a6b45224d0b2adcb1688b9035d6d721a6af59e545c8b92ff2a9916e598d3488b72cceb3b6a84855b25c64a7adc22cb89b68a22d19908a924236c64960a9a2d8d191537b1ba0d7a81)
(k 7 10 0x243192449f1223353e122af30c4f96f262446696c2d8c6af2de25b0ef74311e3393f070472756e478243835bb552e25c8f489192a44657a9713a8ca0e73338a7adcd14faccb897a17b7f2dc49a2852516bd908276e341276d504eae58605c946768f31af4fe29ad52641ac53458b91aa5f0be8129a4d25af522bf))))))
(br 89
(br 69
(br 143
(k 8 12 0x5f99edd03223f4eafd221069d5092922e5fd1562bd0c3a5a764e4a9a2f4bcb887b04adb44c315852e8ac1b68264b1a2b040a394d8c58cecae83b46f6a904eafdba5355912a58c5d82434b0d14418a6d14da2c441a7532550da1225f2553227ecbdac9cded06395ec6427468c369e305696187bad26d10691398c121b7532e1ba99b6b0e9627473bd86d0af7b0b112a5f8671daf6f75d1ba5142be846ea66f73f9dadc09a0d6675088f1475348b3c256a65061a895e892a24295224bceaa7689cad3)
(br 173
(k 8 15 0x67a75293951712da38f7a2d4c68c34aca967b872e843a9aa4bd7a83678d1296813dc342bd50962245491468368b3d1b3505194948ac29d3549aca57e103293dda221a4f0a34195d4f0bd3565e7b9295897d9e14958b546aafc28e52146d558b44102a1338de354ae19e9e0995e9ab2f3dc72a1e48ac4becf2a851d62d51621323697c58a453abf04ea462ac123c9c5256214f2f282b1a8e9d0244d6bd4ea8b494362a7b84c962d51622e29d48af4534a39ca994e57a55d396a9541d451a757a6a9628d67c64688d558811aa751962d1949eea9146102d10ead54a54e2f62a28c19e92990ce3a922bd679eed3)
(br 167
(k 8 11 0xdd1aa5e91a8317a2f49328a7d469a691162233214188cc84b148dbc1a267d8d0618319283274885eb055a58cd3282b18c119ebd9fc64344bdc6ad327c596f9dc5417f7124abd4895a145b1b44345625fb2eb734c6ec9f163744957a911baada5ca45883ac8442b454e434cfd4c376e225a8da4aa7975b853a55216996f292b12ba486decf8c8bf149ba95dcf8cfd24d13771a912930f0955885d73e6767c864e058c85ab9f2ba2dd1990dbe7747)
(k 8 15 0x264338deb72349fa1b2924223c8148ac4f71a212ad5548484ead511abd8c897e2c11c4f60a427329290ced6e0c3a9a8b715345244ebd03aa1e48adce65b4bd6185965e2f6eb4993e2c4967e90a933b58858d1c091bdcbc48ac68ebd25eb789ddbc9fd1e322ab6d0be58d1e4e550246f65f354938bed1978915182fa45628d6782c2bae2d3ba4c9c133496092512751e0d590a79f93a86cbd7b198a9ef731626197f9dade1224ee1e41cd49c94b9adbd1a16325af5a633cb10956a8c32933b58aa45e8d553b4e8e4352128ea294f6326b3b16126b25348d11a725a2dee5307))))
(br 157
(k 8 14 0x14b0b4b5692952f6232730d5c3b4e9f21143688d15397a28721127465829129c39a4e8caf49620e53dec50e4e525218c84f55ca75b9ccd6242a2b0448686d52dac4588bd2c70a122a32c5593174b4094f9f95b2b668d65072c483a9e6a27d471472e5634390ca443c234aea5a45465f8aad150f5881b56ea1b542a4aeb12de1462fca33d93935ded6e255a6bdae8b150caaa8a246c7198b8991469ca4a567422fd32b705cd37061baadacc667f1f2324fd190b1609194cdf53a13f346f71f34c163739fc668a2c4bf4fe531512202c52257b8d3cacd6f4229f4b4a60e28cb7d3c56ab35b0910f69e28eb66b4681ae92a318311d475b9381dac45e9490d628ebd2dae56291161b8a72265ba293554e5aaa38c8a4af4488774b28c4f8d52eb87a3c85a6cf)
(br 165
(br 37
(k 7 11 0x10d2a469c1c5e95293ac4488aadbe0e2df4f318b0a444e85191dab5b938d52e43585ca46cb4f69b3cf71254e8d11250eaaf6897a9126aada788b8d186c9c518a92355f35ad849da35b37472c9472dd45fd5a0d66eab675aa9cb8b2b615246d6d3a7b92549abe87292ba2d38faaa1e6183569a28f12a905c9d546d3b185e9455b55214e7bd15a7630bd45eda54b0eea1734334c172a369d8e0f1f)
(k 8 13 0x41cb10aab464e9a8d1a786a95c354aeb11a293a1ca4f7121838ada794530caf41c588adb8aab4f9a90f24c4997caad3e4ecf1323469e12f6d10a4badc87aa5871f0d35383555ed3838d315a596ab4f048a928d9a8b9146a7b564e204d5292b969d6d9e7b84d6fab92b4489455cd5428cea2849925cce16e936e93f3964b4322e55d0d51ca3aef71938aac35a6244af9ad6e5216d1a77d4885f10da2922a72e6aa87d3c87ada03ba66daa0dbd6ec38f9ac1e7163a8c489348d3c3384c924939b47928cea13abd11ad148d6e527b8bf13ac31ca8b8d530edabdaa45fd86434e5baadc226c62fb4e3e7b))
(br 173
(br 45
(k 7 13 0x1aa68da44368f7b23e67c3c6990f8fa2a21f1f456b2951a255d4e12c68d3e3e3462a1a6af0a4b56732710f6a97b7512da7d659ea30afbd99f8f8a3d7493d4c68c362a091aeaf4d11a2625475313268c3449caf3c8579ad46d514e26457a9cd6b967cbc8b99e5e8549f48d2f42a5a3835d45ea068a1548d13ed194867c9d19097879228d5c8a395b1910f96aa44c8cf51953276aac4f7)
(k 8 14 0xd12f6950d11029d0a94d6aea7518d15fca48682b171436c624c578928a1b6737b5482f53a2b21b7b8c89528da71f0c1938c115d4ea1abd8c9a7153dc7b8b13dc2fd3a172b1489564e3dc1ee831bd5c4e9826d17e918c82fcda9d17e914697718258b0c3d89d33f1a305124bc608eca4e2d7a1629d0b15ca1a94a44ab2709d4357a1232f679ee1726ad24e517a3565f0da384cb0c25e9967abcc10bd40972911c8cf183451826d18267858ae49d5ea44ab191ca8789caf50243c5e8df3e1ca37428d113a2773e2f502bf09393b3d228dbd8f72e34f17a688bd8a86a94d86e5cb8d3d9e285151175e8a6c3daacf23c9c2e4d55e89caf51f3dd7e0bd40d150d2aa9cb559f1924ac581f25f8b258b8c64b8cd69e17f150d1869aacf93a354629c525aa5e9a2244adbaa8c338cf5690d29ccf87d648a8b928d9f2f3dda66b))
(k 8 12 0xa3539831a2a7ab854a9e8f071063a84bd7b191475ec9e2b7317d516ba2dcbaaab7786959139aa89cd66c3779f9290d35ea534505ed16bb391395f9ee4e42ba0eb33fb1c7c609a253d265eca906ad8d26146834e9414fef7192c65f946b78f9ee46428e5f390b9a7dbc4352f0bf3f8ca4e55434da220efa3456f71a7c54f718d5ee7e4b461ce68605ed05599fddc9fb0c5c67f4f8c8bd96c868d5c682f68377bd9b4a7906a35bc7cd76b)))))
(br 105
(br 143
(k 8 13 0x63d3b3184b1acee1ac2b542a3bd82f9428123d167f0a59dd2e47916cf0d50eeb95b8b94b8a11734b142cd47a2467c254ee089568eac333d1f8b040ab5875b45d4ca294b5b8b72e54a0da895e848a9c29cd72f05c9b54a5ea542456e5ea8ee2126a72e4c5d2c5b97a8ba9b4412b414dd7a669631455ea2ef607751ae425253d4d9a4a4bd18677358bdaf516adad94d41c0d6770d6635c97a912e212abd4585188153ae496ada5c34e5)
(k 8 13 0x4842254690ca427d7a2f547153dc4957a0d74b5c9262d23aaf62a24abd21a4ed4b5eab4a5ae59e4842b57b1533cf72428a9ee30c231878b15a6b45dec359ee0f745e2c5bc675e9ae2b6b15d3462a0ddaf4d29f67cee6e2e490cecf7a1a3c28ebd61848435af5868bbd866946d10cd56c36b6498b9006b40a8eb6cd569730d0879228b5094b28d5abd67c1c55c0ea25c8717476095524347a586692968adc68a42c12aa68c912b6534b26a3556e12167a3d833ba79772ee6b0cd252d15b86888927c7590d1d1560e2c2428b2424a59a9f29894b4521c5cee6e4c53525254c3421a2a55acda98d6af26a0d74768b043443a99f0d2d8d135ae6b6a7))
(br 97
(br 143
(k 8 12 0x4a6b28b17e4e6b33f39427542285730d15a0e5c8d16b6a5c5c949722b62e7293f0e5c7a2e2dd6c9f8772d98b25d2ca28a343d420be815687f5fa2edaa929608ba0a6456a9729296b9869cab712d17b399f89c9cb87056dbea68b96eb613fbf9dc9fa2e0bd3fd153fcda1e6b04db790d1dc72c5eea0a33adc4e543f164ba58e50e5b4987a2c5e774315d67ce5b9a7e6243f8bfa2a0ec633f5d21a2ff599fd168e264bd16c1ca259ae7ea3b58c8a5e7714d29b45cfa2ce52825c945117635ec3416ce5c3840d1537b1c5eb6035a8d4515af428b412b2bd56c5e7719)
(k 8 15 0x7b9593dcb75b02e2dd56c5c90cee528f2727285bc5450ca12329aedc5b51d6c56cf751cec8a9350b135dec3dcb1b88b13fe2d5b94a2d5a15b3510d8cc5422ef64d6772907bbd92145d1d1e232a119a4be2a7bab45e9ee0c121b2f3362a7bab4242bd3359ea145dec15b8d35a2b6b153cf917b182f62b2f05099c76cd3def6086c662a7bab42f4cd67a85175b41cdca195215a8b21b5b21a2af558ba77432b6669721162b6a35eab5633509ace53a2759a13acd569215caa6522046b22c28cbd5889d95928eb66b27287a2d425ccd59f0708f1fc5149b97e328b5e87f568cd28654a7622e8113f9caf4d60fecd28e41af5169d04d4febd56ac6522dc45822d5a81106289029d28456ac57b198a9eebf))
(br 103
(k 7 10 0x94c9c16d94cd502a113e68827eb6ad3591622d19296adcd54e1a33583abc08b5089f68cd60e09aced3e72ab441d274fb451e53ac4ad8d6106a74595b2524a69e8f29650a5223458ab49ca86b707272a7a522b42850656a36b6a79a88b0a1bad6cb8975277299ba3e4e0daad115508569ae3e8313b9ba9e8f14256a9e32bd)
(br 143
(k 8 13 0x102a953881284fe143a0dee6e29d435cd744594106f48dc4d73f0a75490745d4c8c9414661a0974b0ea27ea7259ecb0ced5229e9d95d0d5b82a6daa70a725cec2f683539ec9c9ad7ad50e558832a9463cc6bd09672ac6862249dc3ce508b53a456ed106b8ba1a15b5cc35634181b6f645af42e5525ecfe72434a5d4e1e5046ac6421e828cc345b5022624b6aaa55acd0a0a853a9f89da75a2434bd27e7b0968b4190d3442dda29329627e8d06d5ec64d61391b632bd375169d4885ea2c9f8bd8bcec11681284fe2a67e11737868baab3771065dd8fadd8e2e4b569cabf)
(k 8 13 0x8313154ab427256a9d7a2830d13b47ac40eb5554a9d72d529656e6e83853adcbd4884123c5e89acec8b58c1d3e4dc5396e8b01aeb28d2757b5b41b445c90d5693e24f8b4ee6e4e48bab4ba8ff3ba18891d40d6b16895b5ca7c86823a05522aeb19aab60e21a4c55355152ad538a726a24e7f9b82dd1337c5a2c5491a2e29f2877b86868d55911d42af9145a9e6a29c4def693a2ea75b41b349a95b689171328b41809da28d0710bd33ed1cda34d66d4895a26b5b04f408f6554d77b06aa2cda9111a276a95eab54e08b1b45b9eda29110286ab526bf14e09f14e839badda2265112f45e96e3b142689f4b5a7627d1722d3b9ba3c232bd4195aa766820d32cd1065081374946b19b89ad22bd0bd24d222456ed15fc54f7)))))))))
(br 157
(br 105
(br 143
(br 109
(k 8 14 0x5f4a6a6d4ab90994d890ae52959a242f6cd22abd3f8295727f33ce46897a12ab7528a514ad511ab32ca26a3259ae54e156949aab72e44e4be29a9c97d56156b959af51291166235725e829a5fbf94d2a54e29d66d11128ab34948a1da69ab9aa8bd50c2bb4d5c818d12b9bbaac1229099c5354a7f5ca6c688fe224a55ca9c496fa8a94eb3a395d1aa5c5734d22acd14d51d5d44a2abd9c9d4e501cc33e8bb9aaefe04a3faaeb65f0a139891558ee951250ce9539acd7a1fc770a505b52a644aa24fea70eeb36a83ba9c3f8d553a949e87746acd72bb)
(br 114
(k 0 0 0x0)
(br 144
(k 8 13 0xd516e7d23428d721755ba252abd0b92f463b38bd45829cfb7d598bd26c6099e4ddec4f4bd5c92944accce2f42d37f50d56539377b14526cbbe2efeb0d9c584f2beacceb4717245977a9a621dc451565f609532eab92b2306a77f4482f5677f06735566b96798b0a53aa646a9825cdd4bd8c1092cfa9dfd4f0f27a0ea52cf48d5c8608fb5d0b33c8b3bea35aa2860ba732aee65f0a5ba8ee950914942fa56ea4cacd7abb)
(br 104
(k 7 11 0x1735e9fc9ea0a17cad95c989b57a4f4bace51213da995d1ec154f0f0fa3b9362087d1565bc14ae41459a942b83936af5124140db8952d3454a354e9129ab8a1e20b454a68e19abd415710b3be96f530cd2c305a3a1ea9ae3a12b90f0c49f6babd8a70aecf47c585567aa521e33505aaadca1ae25344dd29c4ec4a9b3d1cda75)
(k 8 14 0x4f4bb4aa65051122090f2b4da15a8129532d50992967a2dca5368409e49546ae45d8911727f558559fe8625c1feeabbb385d26e790c6cdcf2ad2b29545831aac9ca1e3b0ea488751dd9c28d5a143475ce4a4aa2d1e25ca310250df4112ad9b8bb4ad644482452b7143f166de86b73b86d1463546aae4f2cf2ea2acb9488b78e4da891326aaed660ab44a55631660f289172174143593693cbe7f558159bf91f4e0c1454bf73bd9fc14bbfab6ab2f91e2e32559a2516ad11e105bfaacbe22d9e2eba52eb51172504bad46ff3d44c3c5655613c1e5422dd2b73015aad175bba8b70df5b15a2dd438b3b84949539dd49959aeea6bd)))))
(k 8 12 0x121458c5c8460931c5a7c968c9e2d6190ace9ead85cacca9d6ca9cb4a08a9dfe6b219e89ea6b2d059ae51a5e8a0ae465af67a0b9a1a9eb3161a7a9e8f215d8a98b9a4cbc1495296528d032f59d6d9f0f19e3dccf5c8e55d8db3dcbb23e862ec67890a9576242bb33d4c355769f1162f53e8f0758a9ee142bd245215d9de6e252a9d6ca98a9d6e528917a2357212aa551daa1727313d5297fa3e0cdba1887b544a9b6b9adaec28c51a4451d4e92147496a89e9e57229213d4b2f1aaa3adb3d660a53ac54f705f528914866e94899166a55caed9727))
(br 97
(br 135
(k 8 14 0x8bcb42cdbb2f1434a98e2154d598526deb316f98b2d7a09a4a9736f026cd52a0fe954d86b59d0c34321c18b9a868f1358bdfedecb41e7a2f44788fb7d0d07a3ac445cc75ca0ebb25e4bc54572b18c8b305ca6cbe23c5ca88b323e2c2b22e67b358bdfd9683b3c2ce86050512b9b7b0f43638b32de0ad5edfcb9a2aa417b65d08b7283a1b7d0ca09665fc62c2ee86ff893434d11a224ff755ed46a6374bac645d57b510e618f871bb6f44d0e431f)
(br 143
(br 161
(k 7 10 0xcce1d7b5d18e8b9936d96917b5d17b21a38db9c9d45758e8ba721fca322e6b0c1a835d638bfd062e5b44ab431d47095a0b6d121943f937415283bc5d8231dba08955844dd58ead0d651a843f8a53996fb289098e8726e639fd12955eaece5)
(k 8 14 0x1755a5d87b505392736f0f763b3963176b1d642c55a5ddbebac70755cb6c5dc84e515a253612f576242475545e88d2f48ebbc88a9d8c2e4f65ed1c5caeeca7b89d11a72afe5f1ca7108d646e2b99caa4ae97f22f0736c243b1288bd54d1c2f6ba4a54b9fce4ea092092b13fa5431d4a5e9532825eb1c2f6eb2150b74282db288a536e2e0ee8d29552b95d91504e58512dbc9cd658e5fc26d4a44ae62f41089c595945eea5488baa615dd42c4be162770cfd4ee65f4595cfebd569cb5115b3757a45cdb0b1362bd2892154d1c172bd6dce4ea22e9d11ab90c182b741214c9b65f508c1264264bf4704963b6d2abd5d80c744d64ae4ccfc2245e976fa0c1bf974aaa9a4caea89acc5d5b19))
(k 8 13 0x36c58823cbb58b6c25e8e815ed7c2f59e17b7d13db4cdd77359282a672bd0add0d7b5917a515533f1622eccd5489c9392b59e1468d5da845a4ce5d94556ac57b351762ee5a0a3ada8a754e86716214654d6d96756682ed6335176a95eb6e530714a9a9625462a13d5466f7d0b936907be9639bcd59e504a526f5917b350ac97b379a840df440a925ed6426f2335ad85066e8125eb90cb51af6a2cf0a5566a315569ca142174af592a214751a1a94cf8ad25693350a5285ba0679eaa22f737a1a95355ca6c2a359146a59b87712a4dd42bd0b1a28589dd46b99ac1d7717)))
(br 93
(br 89
(br 147
(k 8 12 0x4564b7350d1f24a0eedba18bf84e992e233c96fa28c51a84a5a0a6da46c29d19729051cc651d9f2aa44ada8e9ac3d3ac120a2358e31c0bdad95d4260df4de20ac716190ca68e24448a74c18f6508ad92b4907bad95d22c752b746e9055d6b611aa92648c9214c89d609ec9fa9217d4390e0c46549b4a1e1614aa929990af68e2c66a0c237642a928290a644495b2b85b0b69b2a692b15294347c13f432dda44cc842141f562893ba8db6d5132484c758851a64b1be93d484486fe31c732fe0c91a382c51b499a8570ae2a4dd234277317350c58d6c8e12ba1265375d242534d5c1d1d4a21416c6fbfa7cc3842a8c912a84696712ae9dc0c68aa8d299dd222145748e1d4aa7751d6c338a33789d1aa8d3bc7db6b9)
(k 8 15 0x2968627b43a9a6b2d0a8d1ee6a7853a8f732334fba89aa633d29351bf852d441729fa78bf47a1c8432efeb3ab656ea22b36f2df6706d9965b5b8c8529b6a8b54bfa7b21a18a1dfc2392a0a3ad994915cb6ca68b1d36ce105ade4cadd8efe58e87499ac5c17b19234c7ac88d0dd46962c7a3863a346f11a63890a34396ad6409e8d63d1c6388d6a85c8bea35aaa989cb758ea9bd8b1136a52428da18639ab591be3215ba82f94ed50a76a8a0a54b94ddec4a8be4868e26d4a37d0c6a921a38df194c814e9da8a3439c6446811a6b4ca9c46a563254b542a67a4e890a9c48855249dd1ab96dc7c292d528a6da52a9bd8db4a4153458fa52d5a891f5246a8469ddb6b9a186aaa22e67b171825c9476ac942457a1236711a575cca66b07))
(br 81
(br 131
(k 6 10 0x2524d48f670a952afc0a7a350e6a4d64a25a4e956520ef438fb6cdd2b2495293f8a536d5236e8616250d6d250b12459609ecf50ca66abd)
(br 143
(k 8 14 0x31c5e9dcbf0c75ed641ad8eb70a71bc489adba2a45fb1cbd3da860eedd33ea62e2c72fc379dc112c72b6a96a8ada357b590896a8a11aaa96eadc838b08d18ed514248af5ba45c5e8bf63dccf667825b1c6aafc2f521938de771aa1baa95ed64122bd6a9431ad8eb7208d50d56eaa452c5ce51621dd2250af4528d52e4f62dc21c861525b3de8c0e39352d0c2e8a952d6cee5549caaa25dac46913592dcd64db1c2b75044a9ca56a8a95fa642952a1ab5d286a55c81537d6aa254edb)
(k 8 13 0x1ba1bac7ad8d55392d0dd638a55cc85970f122294dd0489eef6bd638a1d449ad6daa286a914a0d64714a2e50e77ad819e916a94a471de6ec74d8dd1ba6794abd14a152a56e8a95e9943b88732a820b13eb3c5494348a957a29450d4a916e91d9612a3b98ea50c752b5411a0de3dd6d4a9163831cde8d1a16258ea554b757f2714abaab602969337a8889162a5adb55361aa358b5a6ad5ad9ec234996a81852b4926572a55f80e691678a952af4b595d292ad52ae59717)))
(br 161
(br 57
(k 7 11 0x13da6a34a55c9970f0cb5e865af4c7a69826e8cb27c29373bf8bfa3b1cbf8aea49dd4b2704deb28926e32cae57692a5a88772fc2671b670ddc4a0a98dfe7b1717a3569a254e5172c72f54a2f58218e1125f5eaadba2f54d12a2dc955eb040912faf450b1d56dd20817d2ac14cc7c0aca563f874de2f07)
(k 8 15 0x2f41b719a8a8232c5e95a7726ed243e62891222dd36dd28ec1044dfe2e36c4dd34dd8fe4c2fe4e172db1dc5fb763f7709b36c4dd1e4e36cba9b7691221537b5fd0edd8f97c2f65cb6e3e13adb948254b96dddd678bc1c2ea89639b6838509ac4deb6c3a4e0d76f53e1ecb4f8db175639b65f2b26da8a87c1d0e0bd8fa849b8895c9271730f65a7c6397536c6dc1d72873b8771729f12154917515214fb5460d416e86ea343c844d050ea55cb1d36431076d86d9944ab546d94247c1aa89c3c5d2b072ca2e55224ea512752b55b6bf3f898ab24f66b171b7294f8571b62fd4a36d3eb90b14a9529a9b649d171b6908898bd446dc7d4a17536e3e955b8954fb54ee59c5cc5c8b88b9fd5241d174fb553653))
(br 57
(k 8 14 0x2dd431f2a25ba9c0dbbfd4527093a952a16ec136d42778f8356a31f5394c49e6e2663e9b09b8b98b93b2c2e44ca563e3dc36ea3072ea83c7cee47d4e18c8d03dc5d2a7f142c70fe31cdb46a457e1ca8d2ff3141498a0a13e262a54ac5f1a7f10747e6247e0a9120a9ad149ba3e8388397f1723ebd09f14a958be34fe20e4f20f672fd23a32991759c39455572c793a2f371ca4cc7c47c6ad462f074d852a6f2765d8c0b96dc960e0bd26b3d65c861e26e1f6fa2aab19a9551367d52b2c5267e72860c851614ab93758ebf9386eb5429daa41182990b760a2ce514222495284be538dd0b7509274a97c2256ea72083f97c464be9507d28a32a74caf42c445975422952a2ac6e85d5ea84d664d7e4d8950895e962ab0ba1ad6ea120b1c17d7a0e2a11aa5ea54235562f7073fae6a22e44fcb4a557a5f8cb6e3f73)
(k 8 12 0x2a2b3a6f170ad416f21fc5326eaa2937926b55b98556ff3565860cf49ad566f27098d462e57cdb94c1c4c5173f85bb55220be5fdd58e2dc354fe48e8ca627ebd3944497e11648d74bfbab1ee6354c74dc7c1bb75938de054b76eb51ac87f5b86ac7d4e22e8fb5536151acc5c8a9829ac9d96182306b226337a8c5d0f1aa45456eaad50add55aa9b9b935172a565c9c1828b558bd12adb6a8db2ac1bb21ba9b6d5548296ea652ac152dd45c5baf6ea2f4529dc14d2897cfea76db56a21776a9cb7512adb93c7ca753)))))
(br 101
(br 123
(k 0 0 0x0)
(br 135
(k 7 11 0xa54c497a74274a1d34e60ba56a24a55189d59ae45be86286ab31e62233594d42055b4959af4149adcbeb2143adcbc415661a27751c9d4a49e6a2925662f5b2625e93118ec62d335a1855c5ea94d5676f1598ba4383589494b452a6b2153cf412768ac445af6e60ab0fb4558b44a2af5461b5070be1039f23c9c2f6393b92f2b36f238815644096f1cd2535b98a308f49adc6566cf)
(br 147
(k 8 12 0x4558b26a9bd8c4a5b7432ba9a8b32a268a8d3e1b6b32fa54c336ab716da265213631d3f430febf8913c8bfa7cca11d4aa30caab85511d5a175a4a32bd4a52217a4a522774facd6222c48b1617a91bc8a51a23aac6aaa30db2a8912c48eb38ad6c3eaaa5553758c9c92f48dcce612223d4a0fb8b07daacdd62d11394787d23cca091b99ac48a3cadb1627e6e7d23af54622e811555cd5b4089ed6e6a5532615a2fa81295237116251d57162ca52ebc4894623d4b9fb991d66cf)
(k 8 14 0x26c59d46b2cd53d2a31512d2b63fd9cb1d4db61725194edb14628cfe2a60ca81519f4b353aa6f62aa98a9c4084f9fece56e7e56c48a9db6a32ea29db753af953183beab33f05fd55a25559adba885c562689f531179555622b54e67e4c0bd2c7637f5ed9367acc51856ac456a72bd67856cc55553d4e6b292b61d55baa8a1d5d83286b784d6aea3ad8abd6eaa9f26e1679312211c6f26e6b143c395d5a2cc431ad3ea3ad8a986dcd5677fb7d4562155588e3518a8b12e45c89128ef69b04fb4546684a2c1d673512208badecc5cc45d6f66391222e6913991d66102ad51c659f17))))
(br 143
(br 114
(k 0 0 0x0)
(br 156
(k 7 10 0x2dcbd2fdfcbdc948c95db7a0e2e23aa6e7eb917228483ae57a142bd2e53a448368b753b552203b50af429d7aa92e298840ae512d53aa8c1d453aa49d6a94d1aa2e2a8a9e9a8d18d6aa75a2142a0ded27514a2a4a354eaa3019ecaaea7572915eacc17b8751821e1c354ad9270ea3ae8c3c1c4eacef743)
(k 8 12 0xdac712a2354e13b41a185cdf45baa373398b951b5429aa5b48538e74d46b44558236feb159844aac576826468ab09b51134115719a69241fc44ade82d54a97b13fb99cca30e62dd1250d1a1dc73143a297ca2b35caf454851a9d6e5f8a70e235436a8d4eb72cda21b46aa24b35c859a9cc70be4d94e54c712fea75b85f2a22dca9bda9d66d10b72c4d1bf8112a358a6eb6035512a958a8d4ecd162167456aa5249d19a6ae4eb5522a2ad192dd7a2ac589729b17ab73a850af47117a9527e4669ab94887d2a4bd13ad517a6704f1cda21248f1614a8675c9cd7a91599770fe5b0b7872d2aea4248463e0caea45379313d5c9298392959dee8747)))
(k 8 13 0x26a4d55158a2a286aa93ad5166bd2a315489cb170ce588489ccfe2aab10cd24562a32fc252d18a9932d2abd8c27da2344eea34e95717a91068a7ceea358aceb616227f0617bbfca68e3de9a1295c87f5890c5c8fea3ada24689ee2a67f35562a50d552afc2f572169adca53a54d292fe9f122146d14fd6c5c4b4dee522ab7bc5d1d62b3a1c9c34491588b10b14d5674792854d3eb15443a8a99fd3ecd0febd8a84e858d1daab92b60b1b1e34588eb7d4e89a8a32e6869f96b440a3aaa6c51a9cea29ca34f83fa6c4dd0c96ce4b387f58a7d72cd2865c87fb18b32d343a38a71461435ba19fca90f21e72250ca350d7d419caf65307))))))
(br 161
(br 101
(br 123
(k 0 0 0x0)
(br 139
(k 8 12 0x49a7c98ab490a624bd6745056d651252cdc52eee294dd4d96798860a1c9b9a90593893927aea945d45d2ea54a964ebda8aec938585830550419d823461b35aa95b2b649c9d3587835ab78b1733513549eb649eaa9f1126386b56f1630531a2c3d622e45ecc418d7286cd45b4bdb5927275dcf4205364d559ad9594d458a4c296599d6d22757291b8858a6a49da419b8fb8d04505125c526dd5694b0db1276da05a2b3081acb746ea4c668db3a97719add18e546f636eaf5b40a24a68d1152cdad89d34566b1aa9352f454b757729)
(k 8 11 0x2ba27e43410bdb895b2f4dc4149120aadb8d4c2d6bda985c6a77517b212422a6a55ec16a2bb2ba978b1aaa31d775d17721a0cf497a0a5d44ca7d394483aa8cdd21a6e8b31669d227566b153437566e9ff1e1628912254acc1466218ea944b352602c6c6cd49cc4244d64beb656d6224526b3171b48cd4995164c82da54dcb8a5a0b714bccbd4eb6896dca443527a09a12deae94186d6e5e5a66a16f92af54d0bd90d042e51252877598b3a2859af7172f18e50431d6fadcbeba14b6990826243afdbe6b3d58856ed649d2152ae418d8e86af5054d5770f)))
(br 109
(br 143
(br 114
(k 0 0 0x0)
(br 93
(k 8 12 0x2241fc7744c945b81fa44a5938c761a0c34d563f8bd97bbb8912964eab03ad356e2ea7ec74197c1433d8383fa8491528ab1fca6a441fca641b1d1295091494ee2fa9e1466f21a949de4eb32b6a895b4954a14596c1c4b68ea0a945354193a4a894a84c926371525f054927532f8ef4f2421bd472759b54354b8a1b4d418c30d5bbded273f8a6a1c589422a38752e9b3d8b95d20e59c849d0fe9527a4eb265083fa14be99166bd90790b54b8a9a0a26769855c34e22ba492844194d61d44fea5a089d1271d5324e99c2d2a59d61a4ed4652b9)
(br 156
(k 7 9 0x12d0d3ade1c465593561b7b0a509dbdacdaa434b320f6d1875b5e97741c5e8c752a74aeaf65ed5dcc8a8d6e1a895cd043129d6a8a15057a0d54da7428c51b1e1a26caac9ef689ad98f3622e56dc6ae38729eaadee0e181b69e4c1a842e546206f74b15bc1cb67f29)
(br 163
(k 8 11 0x5dc486ee2e34d061a0d72a5ed96c90a9e575212432944b4c52aca5b4b4af61a10668a42bd153b4d05122fcb319b695340835c9fd6e5ff6cb610654c2ced25c6b72933a25a727121194be0b16a97d225049105ca2682431534a572d33382fddc69a6c5e969485a6752fe5a44ddfe5291478335366717c2c4cf250cd2f8ce95498b3334b498e21a746189b2ccce0815e8475c99c435b85eda486d358e8941e4c2f463a4e4e2822ac5d556835ec345b6a219e4e334b10eab94dca6d226c9304b2357e27ad33544e913415c89d24e2ca4bbb9fd7a835285eda4b4ca60e13abd2d2bfca424e676884ea0d7b5311e41b55677b)
(k 7 11 0x12ab712a14b7b41afcd129e4a6f61564eacd0629f2f08993d052abd1122cca6c665e312dada6522c49d14d5cc288935d5ea2682b917e688a3505295c94b2974d2caa6ac2a2cfc6899b050d5b68cd09b59b46b617153451d6d8689186b35cca4ea2a4b72cc5284ee4d32bf11224329548c350b34bd8a8a7aa527490a26822d259e6d4d94ae50755)))))
(br 131
(k 8 12 0x27b415caec5d8b9189a5ddc59d72c34f66b170d52f65ec8eb9a38a0d44a487f11d73475dc842657e10da7acda2668792aeb1a84b18f20ff6350e1c4e976142bb698ff695e813665488b1246d2bf0be59af413562cd10e11493a787751ec6d1b683c9865a6c658cbebd02e3553a93eb166a6cbd8b1b487f5eafc519b343851ac4bfb1b46b61864f4ca336bfa504fa0c4f93647a3da426cbea8d045e8f228d86096bd2b6c3b195b0fe47a3a74b181fca3add8d3e2449f13a9b1fc58cfe47a3ac42e8674c93a61427e1b516a9a5284d295150e1c4371a14851c349d6187f11e8f6907f484ce62486b0f0b2d3aaed7329)
(br 139
(k 8 13 0x4c5234520aa0868c366a4d5633d2da344b98687f08959d6c93059c36b653417e9a17b69df9fcb496d4be835b448b349a0ec621a2e5125b4b6d5cc1dfd2f690b9cbd344493a86a9a0abd9562970a34b858b3586890b15c96368accea29ab9166d141d6eab293dc1ab31448d552852848c9c63b0d12bd509291419392161a9572172a55f83a875c5c9c28d5193b545ea63291322bc2494648c9d7a4f42469b274a5730d0ee578287130d4a64e16249163450eea36a9633544eca41dd221dd47275cd9566bb)
(br 147
(br 89
(k 8 12 0x27220e8ebd2a60b954d7a914f68227c122675e9726ae2c4fd4e8eb128ea08772443ba8ea68694d13233a7cb8885a694a51d33415c84868351121238b10736948527476aaecf70bd589762f45ea5b2f2d25589d2e2b4af68f7f4189d5349693413eb126b549c883a38835daf6da264a92c43aafe4b49a24c9d41b443c97b50a965ee0a20c51d12d3b4af6b604e95d7a9114d6ccea85091589ee5d8b13dc1d61abbda95472b1e2d24daa37117ba0ce7066b16281132225aa4b427537693a8471aa9f0794d56c19efe14c8e9f16d1d7329)
(k 8 15 0x5b97c2acbe5d2642ae32436d2828c7a0a2576bd12966809d2eaaca3add132918e31c4a4ae5598f312f85598e5f05e1fa451252aed7aa101fcba8928cb794b4497a822942f85b52d05767b840cfc56c4cda68e175aad6d028994ae4828ad8a963a4c5b9a209097eda26475adabcb7668752d21d76a6b2b63544369a75b4d1c2ab5b40a1d7289949ee224a52dc2af473a9294fb444f872cc4be1ca5b68f29032aaeb994e2c10e8f5344b35629b0916a8adb072912641a953a2ca49a456218341a82a5094a6463ac53f2f817d274752b5576bf))
(k 0 0 0x0)))))
(br 97
(br 143
(br 93
(k 7 14 0x89308895885f2c4175062ea7318e35a0cbe3b90e294fe894a86b28c224de52a0d42bd2d64843fb1d07a3832c5c121a9a2e7f4a88bc84ee63d054ab914220a7345d2a45d5210f48506a10733b90e3fa557ac114139a2e11a9d29452ae49488d278a5a0a858e14a892857add)
(br 85
(k 7 12 0xa9304548b93057a63d1ca08b2ae55205f20e42b93057a63a9445d720b2e36b6b9529ba45cad23d82811170a0a062ea16e883a857a2c6c754c56c5d829d28e0be59c3ce643ecab114114187c86a625d66484a58b8485031715a58cbe4bc7341b1dba45cb331d8207f568b387d2c63a1a20e2f630c79c87f418b597cb3879cd7a89)
(k 8 15 0xb498e9d21ab798e9f85996295044a157286a67565b31e1cb692df2159844a84b163a7e730a6b1d3f4490f4fdbaa3094cfc8b9059f92c27f299c8dd18e89569cbb75193f41459972831532bac7c9d1c2e67f3927225317094e1d93c182350329b692f56682c7449754bc18f4144b361aad394b75b1ba3b839707299f812b6949b36ad3962e17290a2460a4c86dbc4b945569ca575988ba6486ae2ad4e4e515994a2f9b21b0f358909824d0c15984987d425f13994a6edd112146b986a1e72e2c8b8b4ca61a879cb7525d2c2538148450d34da2c52e838948da2dca34c9d4415528343d1214ba0851d06b621a61a6a94548ea2ccc7a0a529d282484992826d3a863a54b5a1cadcbd068928e8795ab15c9ca9b)))
(br 123
(k 0 0 0x0)
(br 135
(k 7 11 0x28c3762f7b17a1677b60aac92d2c2ce5e262ab2cd7a0b799e6aab07f2cd729b9e85058e8f0be12ec5aa72183890dec4697a90e2c496f75347aac548b35ca6e8eb104d238506df212a68bcf75e12da9dfc8683757b21a9d1cbe12b415344845f4a84a97d8ea50a563b75364d4a3aa49ea6aa3c860ebb)
(k 8 13 0x28d77410bdaf44d97b2cc6926b53559d68e545350a097d2a10dbda0d7b475dc8434d4234ca35e82e61a892d858cd49aa1a4497b588a9434890dd1c6e9ac934d90d1433509caf6b210721a3a244d55a4d42e4eb21a3ac55626aa915a50883a38a19aaf5772913120e5286b2ad1337568ad8b15c8a0ae61b359e9350a1ac9722e42f6b2abb1a0c505456e8b1ac9079a817ab183cd4930d8b90be93868932e235971a583faf5575944ab6521122957216c9360d6c12a7f2e54b510872386b21d2a26a875e8c126e9aae4ef070ba27450b75265045ed441fed3314854a2945ee0a9eb066a8315113da0cd52152848542c76ea6d7717))))
(br 123
(k 0 0 0x0)
(br 143
(br 169
(k 7 10 0x2cc43d272f8278bf4f1479092582c9d1e1a2c10cd8697d261992fddcfeab0a3c1c2543a9b61a68a94c794a4a4d1a3a25720f26f59a6cbb8ee5985e973210c7a9fb587a541e567291822cd7b05dd9210772583edd4832fdec1df565653d24a268b32e4c133c86f74f05ca94c1909521cd7a17ac13be2c9ebb)
(k 8 12 0xa3847d1c2269b8f2796f59aac51e5ea683167f55d1d7a56d25828294bd1ddec772521ac9bc18b352c960febd03ae3d1e4f16f16f293592582acd568914a1dd6e93b8b4421ec1559760bd5294760aac2f8504be9549aec878a541e8e28e952ee4aaf5763bbd8c15dd833b9290df472528959c8424c36a32abbd8932ac4d9dc4dacf062b4ab08955836aad4ab909360cea13cb355b542cd56bdc785da4c604b3ccaac558ee2dd678305dd65679b17a668a32977bad98312c28d02ab29a7f2ed738f9482ce9ead1455595bbd8ab59d8e5f0d))
(k 8 11 0x131336248ade84166ab5ce3e1a2ce4251cc7a8e56d6619b475ca6c2e566aba9a2421d7251d5e35886ae451d72b34d856921a397b532cd5649c1c5ac9e5acee28f4fa992548496a435315382a8e4b26aa3d3d6616652d05354d85caa48289590af490890b55529b12290a7c12a50dad7a449827720a2e4954154a524c5c868e18ba3c84a3c16a6354b921a4921a91282132b9a3c86d6b39382e6830d10d6aa7a9a82f66f7ba3c841535986a424d57226ea15eca60ebb))))))
(br 165
(br 105
(br 143
(br 144
(k 7 11 0x1b51f6bac10756aada869114a51ab9083b55724aaf49489ec45293ad5424aa12e60e172cf24a8993836e0e26512b94d8bd2ca696faaec9c575729b4892726cdb17a30c5392d838b04db35336914e5e972054c467a59e5a2ce82b94dc1ceb4704957b47508ee538bd2d2b96d931304a3aff5d1832d4c859d4a62eff4114e5c8d54dd1e0ebb)
(br 162
(k 7 11 0x2e29ca8f4d1a30529b111ca5ed04688db6a991187254e57a3446db5436cbe67af65e304d182de44dac6a386892b71142b928f972e36da68bd2cf4d9cd94a9898af68f3d1724957a53459a9ab9176bd6d8bd29ab924c5351a2cceaa7689cb29)
(k 8 13 0x41cfe33512db1295c6720b994a0f39869d4a891220652ad1295e963a6ae25345ecc5391aaa68fa09544d057b716d85f440b6eb65469b2912fb89079cd061a910db669722825371683c355a51c2acbf5313d41ca6a0f473ab445055ac5a0f0d054c83a9a755ca6e8e1425c97d76db3f89929ab91564c893a3f1614d93d06babd18f51e9a2e329262a6d1f1683b44a0c3429d761574d0be53cc498acda224e9511212aab5d97d7a5052902fd36e32f5cb6d239f02e6b72f6da0e41f1615b9cca42b739c1d048692272851e16732fa78bb0a39ca6d1dca086717d123db6eb64460eb90b94882fb3cdab34ddec5367a4de220d1aa9cb8f2e259d71cd925a9cc4b89ca3970644559a9cde5204a833c9d72910cead5edc4e5a08b908f2cea6bd29a4dd29c48891fc91baa0ed11295c8b9618252a9ae5366793b6e8f69)))
(k 8 15 0x486a25567a1559ec86223442ed7a688b92ccdb4d8511aab31225daf4d157c9459aee172b3578cd1aab94d8552cb2522427ab308b6086a8c48959e2c964d86b579d54e322d5092a85775e97726daa690b95994e354b91aa5c92eee3543dae55e4f5dc868f07056b366e65890d5430771abd3c599b636c5c8916dace1b5b2c64352154eab37449ee1ca8b2a73726c5c9553969207749494b9478bd122b92f9491295e8915c97eb60925f0d6b92b4b4d8c5cd54e5a7acd9e26c5eb2c609724c5116aacc4c972852924d8bd65854ae56626c438eecb129868db5cacf624a486a6c42972cb1758684694572b3b4a445c845cf582197695e93126e65d4953d6665ef47a27aa7acc4d67acbaec857727))
(br 101
(br 147
(br 89
(k 8 13 0x10f2c4246b649ca41ee421ec932f8a524ceebb3dc498ae0f255a44ce0916784ec45767b0ca55a4cbe0a348b3cf74784993c671725da7a4c451923635565277058a2291679268fc585d6a29ed0436efb352e3292c72f091aa93513b115d8cf0caa312988da6c78fa78ad222bb3defe63094a441332f2fc3d9e1059eb0526244e56d8b93dc1577d54d63490f748b6e6a550b1aa91110255ac4d6295767b85c563489ca8f678518913dad6bb3dd93bf84f72eb117a4d67abb09d13ab93d89128f2e17ab2a451ecf3dee636687e5cb1cbc36e521227715d626787b5de9eb647)
(k 7 13 0x5ea52bb16268b3c4f45fdb69ab2f293f8d1678afcd5776927a274ab67c3c5d9ee3dc1bb1194cdca89292c6beb3d022ee238b31d4c0d155b059e7b891948e525b55252771ca8f25337a98569822ac94a45a36943ec62ec68b3c41535aaa1f3d396e6931225694a1630f9e84895a899482528f48b444888f063489f6c687af59e1ac3ba94dd13710f6b67a6a52af576a3))
(k 8 14 0x24a0b95dc86a24467a2434f26c90a63119bc1c438a34d9354dc4da6acf0dd60e6f2915a20f3526d9e0b3499730d94a444d5724389bd4c59d0d51ae536bbb89ca187374a456c54cce5dcf66e2a69328c58b76a993ac394860eb7371632db6844707374a6a29b25a544589773d9b881132baddca98abbdd34a2946598ab9d5875b94aa455d4d1362535761d6f46344b7ac461b3ee735aac5c2f4b9098df4619676f5e8b7cd572b1a88c3242345213fd444bca368a6c177b9d25074ea8a526a258c526cec3b7cd59e21ab7b0ca4dcc2ae6b31136888609a29d0bbd3d662c5876f2deb99ac9441e22a0883aac61a0eb99ac867b0f))
(br 143
(br 97
(k 6 10 0x3fae4bfab6b682cd6ea8ca5722e228ea3299c817d629b25a1fd52b9152bda39d42d28bd44295525f5caece5)
(k 8 13 0xe524e29e8ed11ca55af4b48a39d4912f86897e4e1a28b2521bdaa914dadc484a553848912b72fa4ebb112729a214a9495129daa915f85fb55769314d4fd72112b129c44ae59a29c504dab9172d12f45c9a355488a707527f836aa6c335524b45052f28294e0d375b1374d6aae454a8229c4ba7af67214249d72770548978b0a994e9cf62242635544df5aa0eaa95ca9d76a3048adc53672a96897a273113272f0d588a5f5117e0a73ad5494ce5a21737107b53ca576a90354eb550a1518b8dee7e98ce4f61722d92c48d55393bade9e054f3e67a38a39cb549c875c195b2e54713a2b69da2947393d84697cb948b45360f6338bebd2e45c9a248d54141c99b417a494eda521338bd48d1c338a3378ee48437a8daa121d999c519bc5769aad9dd72bb3964eb3))
(k 8 13 0x9a82c59aa330e522e5227285ccf426cabaa6b72908697b5b94a445490d11e6a4a535b3aed664a459972bb5fc5c2c4369d59a162cd13a58a4546244e50b915d5c95cf62521336d61d727b2f8354ab41173295a494cc4eebb1622526d0cf4708697d2691688e51627b91a915e8bd13a771727b10a0a4b94ea34234f60aa469ed729108d2c4996a813ba723a1572354b907b5c912473ba8d775b5985caec488915883da6576b3162245290fe48d6d76935fc9c5d85dcd6422a25caee224d53d15b968b321e6abb8b94124cb31624983191b771729b59c9417a755381228f53ddc5ca6d66162d149c868f07))))
(br 169
(br 109
(br 143
(br 114
(k 0 0 0x0)
(br 93
(k 8 14 0x890915285bcfd12830a9828bfa454d4368231e5a5f0fe505224fd1214a7f0fed32fa9c2651a0de53a65a619c6f14f9697d52b324a31c0ff47cda9a8907348a95064c43f9a79b15293c145b9a6acd04159cd8fab7156a94199f3fd1cbe4c4b8d042666207f39a454a0b729a45128316e49ed249e0a0fed50835b9a77f0892c5ab71a097d2a2345087f20d12b70bea95386f2449ea8aa3a342f8911bc4c99ce63bb4d66bd08354883938244a788cfc41d1c2c6a21750d6ad051207f69a0c41a9c5befe434e262c839381da9ca6a0da741528d514152932d314aa923566b9)
(br 163
(br 58
(k 7 12 0x186b116d436d296ca49397b92824acc81ca955b896994925829252ca399678958b44828bfa6498e249fd8652cd131be852add273e9291f492098e7ca9a8df569b08514ce184fb7d92af429cbfa6e7e334bd9889b2537b0b94dcfe0e2f66d12564e9e26c5fcfd1429d0a5954f54c8566d5)
(k 8 12 0x29e0a94b44254fa54af426cfe0b1c9a6ca620eab23c9fa6ce649b542dc688e63faac932f9770c729e7d1e1277712249c9d6609354b1c44962b71265b962d11525b87358b34122b1398a51328969ae53667054df54e0ab2f8894daa58e152a72ba9fa256e2acc308aa654e2b29944add9a112d50bba0e7f225aaab282225aa99066e6d3220eab19a996aca5721134f49c548fe19f509fc21abd8deee2a69ea70aed449d9f508a95ed4e7d0c7a89311aa91125a8b1c97aea284ab92c8512151bac9c618a11428b5ecbf9f3f84be8b4f53e6d7a83))
(k 7 13 0x6d14d97a82d3152415414a9312357d0869452a17d4f415b8a6cbd7d50572d511a9484c60a94a9d665cb44225562c5665349d4182cefb2f1a6225ab415c9051122485f16e896ad052abd1520bea75b8a729ab76893f1ab415c8c7131ad94ed1262cd0b79f89fa8b5b29c3894eb724e398a759ac5a2171b9a4f3f5cc449e826efeb341e8b293a853552c72dc5494e2acc350b349fa5225289274d5a0ae50755))))
(k 8 16 0x4c53e4467a8a830e7335081a798630ebea9027672c35c85890ca766a6e5217ad30618e78bbd8c3ab8b90b1688b15caac55d454d51a69af6fb251a221ad55c8835e830d377b544558c35ecd5632116d6a97a334b330eaa1727f19a5eb4c2750d5c95b4c59a9bb4ca68f07049cc43fa83559495514617a83d79fc938a9ee5a4a315266b1c51d0d44ae4146af66c5405f3fd1c9f6894727d9ab104997c4e6aa89949ee0bed12aab12f62acb22a1a66717e8e222d55d8346ab7b14768c54f73684a6f6670555a25edecd3155bd8bccf970b14d9265f15594976055bdca5a234c7d5e9dd221055d95526abbcb9bcb8935aa8bb9c8fa2ecd19684fca423aedaa7751aceb63345f29a33526ada24f7222354bd0bb244b73993eb1a382a902b92f449aaa5868f9308541851e157a0aa40e1572a1043b1883a3ade527bace9f27))
(br 143
(br 93
(k 8 16 0x2557bbb17bbfa23731ef5b142ad9dc609caa70950e77fa3a22b319e608c11828b538cf2e5360b75ea84a720e2c434bd678950eebd608444ee8d59845a849566c304e52f543bb1ca828e5a0dcc5ed6c90a0a08b5ea8476ad9dc2949560a1a72a9c9b1110a127d1d1a354b952acc2a223ab0bd50eec2f4e5a0dccaca235b05baf5427718272a9c1bd7a1dc6f46acc83751ca2e5360b94d8e66709a5c9bca759a6482915a289bc845eb0b05608bd24ca5126772dd2a0a99ea42b91665750d90b540baa11d8ca08917e0aad28e5ba55aabdcf82572e599cc41566132b31829590b549e84ab54a990ae42e850ca541ac8630e67da38609cd4abd279ee83)
(br 85
(k 8 12 0x5cacc931fc1a37b9e99a4f4444dab38297f584bfa65079083362282b0447af426f3e67d7320e9bbdc8449eb62c295d59895fcb292b2fbdace8e7514e2945f082dbd4eb3688a68538be7559c141f6bb21608a32c72f0cf6ac857217ca3a0a8f11e2f9fd7a9104b6e32f5c941668244506b26d2f90547a242e51e171cfac72f0dabac14be7f5e88959ab4a28d1167119e890c1c9ed842e642484959697b62e7b7520e16783db8b3c7c968e173811729b1024ae2c255ab0d15b3168f44af41179f0b99ed3d4e2ea4f44ace830f)
(br 77
(k 6 10 0x12986b0c1344457ba3a25aab320e3454a1ab0720e4bd4b0d0a692a7536b44fe0b3838a541944a3902888a6c35065060e7516699448bdb54a3e6c36856cbd030d2cd9eb9)
(k 8 13 0x282949414a4bead172a321a608831074f14a5f5ca9c4a55a5c9cac31053b881295064c4d2cb48294e7b97eee10f409dc33c52a9c7e83a793151e4eb30d160941879ca2f46797ac113dbaa4a20aa797d3ee61cab714ec10cf1f5465baf5060e552a9ccf089b694e4f4bf7728a5165e264d1132c19ed8c5d4accbeda928516fabd4a45ed07320e6bd252a725325308bd4ad3d665ec1caa733d679f1026097a0cb47294338be8159d3c51833e0b4759c9c19f4a4ae20c7b97d02bd2a30d56b0eb6048ca54ed1072a9d6e4355acd0671d52a88824526a7828a743c33d1e53d1e42c10896190f044d6492186a32bab4ee28c6782bb3d86a1052a8cae40ab5061fc2b2ad44b0ccf47af7168b))))
(br 147
(k 8 13 0x51cf733c414d5679ef8b082946d567a6c3559eab0d5829ee1ab5102f4790aec5a51517282946cf3dcb60bd5a513150be17daacf3dd161ab053dd7628e8919b15021f2f36ae61a146d559b3c82aed375b1ee67867dcc3052667e2d56454f7082946bd2e506cf2b651e2a7b85b17c6a95b0cd7a6767a2c4a4f744890ae59eab28e7b9350cf4790aed674f12628eb622e2a485763dc67e2c454f7b989333cf7c5aad1e093b4b34f719ea30578a9ee3059e8b12990aed0619ea3098b557694c84499552b62a4d59ecd4dcdc446b6335261d52f12f44d6c938a905253215d9eecb)
(k 8 13 0x679118a8cb2ac1276951a43710cdb4d54acae29cd5c54a42346225566b7b22230cbdc59362b2bd65d8e521a22ad6667c94033d67177b5e856d9d3d98c545e8a0af67a344bd66ca49eaea49859a2c355722059a9b67855ceb8b0a51376a9d58235491559377b53c868f0704151ec1458b93459f558305162e50e4dd6e5e2cc4b52124307c5b049b121c598b25a90ace9eab33e969375ba3859d9c59c9426ecf212ce08b6854aacacc9badcbd9e0b9525619089b1ce4ab316919390b06ceada9c26ac1968c19093d25452cb49a839a7e8f2159d3d770f))))
(br 143
(br 105
(k 7 11 0x146cd0910d6a70da29d227568883225aab302fa9c48a55aabb08955817d56bb4a9291fc337295d97d4253ca3c9c4897d66bd1555c493d367251461d46a294fbdce65246453d3ce529f399785dca4a2af73906ad95519cddc29e4d883bdce5aa96e0ccfaa27297b9ccbe820da1d5229b2ec4894f599711375d41a9c2e2836184b6e2aee7c339ab7b4d9fe8eb9)
(br 97
(k 7 11 0x88e7eaa59f0f39272a29450b9cfce48e2e4812c4fe1473927345063e7e7267e8a4725a1765f5c97e7f5493f505471551d547390eaa383af0c3aa8e72b9395376d1724a4ea2e48b17a5ca8e722c446a8427652a0ae57672d4431d9a1424e5034543408ebb50b1d7a0ea4328c4b69aa0aed7319)
(br 89
(k 7 11 0xbd06ac4673771465db064bf6651539bdd3c48939bb89cc452fa7d445d94113948cbef628cbf272bdbb84e4ab414bc9c851af65f7b05f6cd762ba7c64bd9310d50b9b6af74588ce6ee0b95d9ec5da0cbf0911b6f65fa7aa49f8d5a68becc539082e357d9fa36225ec1bd46bd9540752aa8e73839483452694a1a6d0ae91a3c9c5f9450cf4724e0ce9dbd84a53b7ba29473902faaca19488982a45a29b)
(k 8 13 0x53cc725e9b05398f4f5ea2c69e8a2f8d3d14c7a782e4ab2fddcfe5049f94588a8287d9aec9ca2e2730d18e471414bd72674d826e732fcf8b8952172a7172c7cfce49cd1e9f7b0a193a7e07f516baab142506ba5067ec79c9ca2f49b09dd3afc5493a51c86c7c982f8b898e5fd1e4ebd458d519f6aaac69cab2390d1f8e3d1c9fe9c6e9b011f3e939fe8e53af41b9474e57a25237274be9fd72bf1291424dd0672c7bde0c4d8830a5bda457e234c70bf732fd76137151513272748afda21621072754b1d9a9309d2826d5c8835e84d9d435536c71365393f3a93f1ab7d31d06b9aa81067f508a946454a5e7553af4bc8ea26c7725e4bd36a70f63a9067f6a894a1c0cd329d536419fc5e9294bceaa754ae67272893cc421a54ae6533929e23277152831522533fd3a9d0f9303da9e9e0b9448f6a743dcd76a3))))
(br 147
(br 89
(k 8 13 0xb909ea1468a74eb5509d33d1ca3a5245d3a2c4989d5116a87b4d49ec5d72bb05fa0c3da7d3a13a26cde751a28324d5c3462a7b840b445c9a35509ce0c535a347c382bd12d11a3a7aadec5e89b6897369949b41021392ac34eb29688509a7290a39ae2a147142bcdd4f6575dc34be8bf46a7403a957266999cd6ab5e8751329d13a1dd7ab13dc27446ec4a25489a9de2ebb5ca44689aa1dcd18a868cf42f48e0eebd102d12aca53a17a9108e9f1bd621171f7122c4996a81328523d7458955726f00af17aeae48e4349d1173aae421562d52a9dd76a3)
(k 8 12 0x9f28c3a88697b94e4cda55c86c55a627475518a358b340893d9261d54729549aac718e28f29c98f7bdac62941d4f65551329122b15198521b713dda6b91a215329245624c5290b1aac544e458973553285cca51541e8d464145c97a4c513291313f85f688ab5ec54f70b9948988fa8958894ac43eaf62aa30be5888aaacb166a4ec6cb0a55d8ab274d613ad13e8bd0b23ea742caeec604f1fd56832529112948939105835db5526bf))
(k 8 14 0x1775f0c35c9ab35928c5b44a787161cd4518a7a0c2e6ce2069ea3c18205477bb189ca8586a909cb0d9a2049cb0d729b948be8b1986b986cb45def2498a293abd136b9618ab354b969c941425ee1ab94d8a9436c617ed149825eaea2aa4588675ca6d862f450ae5a729a3c1c0fe1db34c74d99615258a6c10e3fca536b961896db5514d56618e68cd4a88c3bd983344c74eca452c544d49b13abf2830794d8d061673528228eaa20e5fa0c2a4aeb3b1ca522728abd5459972bb1365aea22ecf78ccc45b6c620ea95dca42e73d4e891589ee2fd075dcd67e166af0ee4997e4a515598b95053145507633965f17)))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x100000088000000000000000000000000000, 0x1140200000000000000000000000000000) :=
  (br 136
(br 156
(br 153
(br 114
(k 5 7 0x307672a2236da55e3b850c56694207db2d7462b3583450a119a596bac1a28c50c155d9e931b)
(br 109
(k 7 10 0x123b2d145391f488adaecdb5d2a31d15247d5f1a78fe36b6526468d16d4757252551014a26ea36db4b3aa31d54b548d9512a2a98eb1411ea9285260eaaf2e54e26498a4491ae45266a15f4f86548916ea23675a2aa58acd)
(br 99
(k 7 12 0x23eab3ec4c6ca30caba88c3a3c6c5b566b383ddb68e2ce304e130a756d2ce30b76cb491423ed4f1bb9b5cc658fb678b96ee653a44ec604ed3e3eab32d82305472e6b1969b3d26373508d943795459a2cc5dae42cd3548855d8d4f2de8def4a2dd19a70a36226a12376760da465854b2e37774ed74b68c113a59d66cf8984e99650aad9b2b)
(k 8 11 0x60b2c89dad2322656e3767091a66ca66b146282eb3ce14e81f53b650ab60b74ccdb5aa15bc6d94b59f76743e8ab32ce0c1b3d6c66b2e3619f677d8c12b665b347da84578cf29c93609736789860a0c4899c33a74a4a9f13049aad8243c89acee11132f399b6a853ad51726283ad75822fd050addaecf134ed156615fa2c6c65882d163623ecd19ac5b4862c4d1fada5c13b2f44d726aacc32d9a0cda2aae3e21d05898b2ada646ba9d0aed14eacd8db05533515634c5cb0d52304cb2ba21f1a56eca9aaa453d9e13acf6aace260b36b2373530acb26e8daacc6a3e32ebe9aaa59b2b))))
(br 98
(br 102
(k 8 13 0x26d2641cdd525cc9c98853a4cdb1f0d31a7371a70dad8c719f0d8fcac1b6b927e9595b6dcde9a149adb6ce5a2c8c51ea2544a48228973aa46a38d86857d2250d1c416b7499a8c689b48d6c0912672b2f5aeb74927e31c914bd46ea47cc6d1c284ba4690d307853a90d4cd6e8a2446352256e561735b9aa7c09346a6d2250b1c488509b63edb06d0aa991a66182297c6dcc8f6690d31b50f1d841a7c875c9d70a2648f98e69baaa69b1b14f4d5457b8a91821a59f751376d8488675cdc448e1427ceaa995d36a24d45483a9ec3a9b5b6b929b450b3d35354f8a6d240da3ba6cd55272c6eb713)
(br 134
(k 7 12 0x2526434cb3339265cc9334c1d4ceb38fa4419ea22b72f0cedb8fcaca293221c5150e82a84ba897a2a653a028b5b2db4ece870f661afcf714da8869dec2bf754d8759ada6b7055483dafc2526eadc1435905534da448bf0dc6b3da4c536a226d0520a93addcc6d93782d8c6d95b4395b82b4d231b)
(br 142
(k 5 7 0x25e9f85dcddca1234d6dc8c5465e1f66ddbe9e169a4aaef7054b6e9aa4d966f13)
(k 8 13 0x95d3d510e58d8e5b7d54899cb4522644e5672d94173a7c4d2b678a3c6eee9fcd4a8887b886dd14da2266d98d025c48dd6c4c96f43d969244c5ce7f1b8292b08dcd44a93cbc91afc5deca596563635b23412281091409c261bad96924ac556b72f9ac4c55e269f9132b71b9ac153b8d1051373386d9ac4d3e515662858e44c09431cd37522e1436c6da6cc7bad24128db44e8b350cc965358d844f0b35a28c72e4610ca22dc44d98e664c224c6732826ae6b749baa344153e599f41263ad9427e365cd6e2647c871d5b631a452368d0b2cde2618f3756e3799829b52222c2b64feeb1b4397c36e6e1b1adb6e8a7528a36d139b94512e36cbf758da64a29139b8990eb4527e10f1f34933758d9f41b73789844d429f15bb1a4e360938dc142cebac6eb68734913236adb6c36e37053a9b5534d))))
(br 123
(k 6 9 0x46cab923b4945d09d49d22644d7ea110d3aaca48c44c6d3a1871b0c38dda4fe48eae26f130bf9bc8d46a91665d93726b4589805a7daeda4d095db2d1636c1)
(br 143
(k 8 14 0x30c0539e4daa311ab35d82cc9b49d230d699d40db6d07551c357259428c521871a8d54b54ae93f2f8a72e4dacd1aa5fa7efb1a12759a978bf3367e26c83036b353649d077309366d8c107639789d66b0d8e2a434cc39797eb90abad869a44c79fb361a0d33acdca694d46cfcd502f94d36cfd4ecd6dc6c536d65d8d55988926e5c54d576b69f9d417d52d513f2bab93ab35b72317516586304cf9fc375561a75b2a5722e4cf29e6d59decad99e60a44599862aaabb18b1a0c54b0c67ace9ec7978672b6224c7a6999c6aa41a75b3f886b1ad3489d45498ed56d8a931c1575bc7c345c8c755b3c29b1b4898210d2a5235115248db6755ca9c50535c78c3b5861d3c3e9535dc1a759b2b)
(k 8 11 0x7fcbd2313f6682bda7675489fb344da0d6386c6c2a449b1e36918639967da6f1b828baa34d513f868936388d355b63060b1ba8891966bf09d598c134caaaa426ed30d8dc142cd553693731b2786859a4f8d4690d11aa96ab6eb6bb13a0da9d6a897ace46060de6b665dbc29e750ce9d15b4ed1572284a4a75aab30a484ed9ea32f1515ccdef67db1e261aa1ab8d376472f0b36ac4c559a6458d386b340d5376475743e5e2aa5998e29a6e9e4cda76f6b989d942765e34e4e19bbdcdc6853ac789d4656cf)))))
(br 162
(br 114
(k 8 14 0x9f9241ed2330df4899769d0c1a0e370d1b63a95b26777292268a3650e7891172feb45990e8b969badf51a32caf99eb34e8b326e596631b86a44539665d9bd0c48ba92d08312b22dc29845396691041aeca248e351a07b32d67332e69bc8c2356524858666b348e3448d7648c35ccd677d4e8b34dc9bc6e1a9911a24d7e23691b6d6e13165ccc57d2998c6d5625d3f246b71236d86f89abc33e66ab4c86d4cc4cd236da26af156bf50b34559662ee8fa56ca3222506724e6691846d56a10aa99d0b1a75368559327511b3ad942649195bc4899c8e34ea0d73726f230b341cceca1234cd32b362df4fa30c1d636ab13231a9955b2d9ac1)
(br 153
(br 102
(k 6 10 0x2362ada6a913144d96c724626ecb8da26db137315351968fcfd522631b63a0c11edb4a517918a4cde3632c45cf75b15f45c96c189a7c62d968da6a63d1c23735539358f94918b3515b60c5d970f)
(br 78
(k 8 12 0x2cf16ab0c32ad831b3ec7dad23856617291173996787dd1d835d058c8e9e93891ab727c6891cdc31b594fd9ec6162a90ab608c1acace1f4915229f233eeba47cb996f60e9f23be91f196919f69f2cc15b43a0b598faa71a28c60e9e30e6ebb0c5beb2cac9771f13efbb197346cfba3cfc5fa0a2b71fc68b92c49527c60c145b569afc4ec63ee8e0a78dd9e1f3515e2457e56e3e105addf56d9b93f47c5c98b371521eeb2091599660b5bc6860c4cc318f2cec791c918c54fe5eb6b3166ab10541882a0e3e56d66bbb1851aceacd6cadb2e1f17)
(k 8 14 0x2e458d7317059aa57223f0544d83350c12e5aa2e45cc5c36d7244c8fc1583353ae349a92a1d4d55487da1f6760d945c8b3ae522166bb11e59b5553290b1113598bb6da4427db634cb1878495daa58a226830634c966167239fa6a254bf8baec41c3d827d09aae4f60db2c58a5ce1535b1a1e11736f0a2ce6ab9b693f13e15b5c9b577990592058a1779910f40d45738517258cd71a2c624659ac6db166b1b686daec59ac71ab918e599b68786d83159ac6c616646db6bb11b6d86d5ddd4164351664fb1ac71ac54884796693166bb14e2fc91c7cb35dae5528d19e23e598cb2cf0ab9588878b1b1ae4ea196b10b3589d43ad1d82031245722cd4760ac50a0c08946d953915c847e6a8bc158275048cb3c89d451d633aa457228e9560d94da0bf3a91717e75b28b31771f58b04fb5d)))
(br 141
(br 148
(k 6 11 0x14759ec679d6c66a473f062a3e27ecf63ad94d19a97a38554fa66d6e9217d5ddfcb38bfa68212cf8166d1e7ea916da3a92b3841e0cc39fb1c23ebb9fac6db)
(k 8 14 0x2265dc9c535b636e1a52479cd46dc377f371a62becd34c24ebf13167a6d8cf39a866aab3f2be59ec679cd552196cd58e1a1a6658d34fcfc1d24732d523a53f350c59b9599fc35775b0c1afa1a0bfc1aee7e1e60c52e7070d5d9eca4a7ec10f327e5361abb3d9494fd83b19bd4417ec5159628c1b169a6c647378685fdfc57d0560d26415a75b2ff239f8e926e126cd3a6b658c82b4cf3b3a9c619d218f8d58d4d66b1455a0ab1986b19ad1c4dece6d95b062d1e9b37869631e7bf2ee0c8ddecf932dab0d8e9a57464f234d2c70560d1c6696330c6d1914ea0d2a58c2cebbe469a6460b473cd535b9a9a92b7bf2b2566b63374db9aec66a9a26e0a20f0660d8604741af6cd69d1e7f1f))
(k 8 17 0x13e48a6a4d491152489f6fac512962b3420d8aaa859aa577172820a343aa54f5dc7c167055d860c168e94812b4d489054eace3efb196075c5b2eaa3eccb5d80a9c8df6c74f29e5d85a69ecb4fdfe5228c59883c5a2cfb0fb36d7218a53b6eff5529e265625f466d734d6d97d19bb4ac74dba97b58eb2bb8f82ef222ccbb8f98318b7f62d96b13168f8a9bfafc30e3e5cc5fe2d96cda3c8c34c548beb152393aa8910ff549238d048c358a0a6a148e6d43572d3122418935f93f15248b4d67835d8db0db62aec8b86ddf4cfaa8b30c5ba8b159860b542ccc5c1a757f174344c9aa125724342cda6b9488bf2cd52db5dd6c6594f2925fe2f5b5d859d6cadc5cdbaaca4335965f8bfb14cd86d1e4618adb12605da6902c5adc5ca4867d7e5257427434f7b59c8efa18261d026ddf6bf490c5b5abe316fb17add562679c9d0f))))
(br 114
(br 96
(k 6 9 0xb33a99a0eb4f3e8a732c59a0cba32c3eacc1b47d5996453d5159a1716ab15e5ed3f6584c8e6bb91a2737081574fa2fccba383e99a9919aae976931b)
(k 8 15 0x196ab246b714989a66af133988930f6ab5f85fa931b5ba444cdb62ad7ea122626e4ec8d7643436aeca76d9374fc32e7e2ea08361cfefa9d59cccba88908d47792512491d02669d1ad66fa86dd4c210d8d94f3717d59cced34917526e61918658bea75666199d053218d1322627e5199b2c419360819fa368326e0a36147e633353b6c4c8fa17e4687d505337d4e92786acd22c51275589128e6e1873789894a8e0c54a516c31865faee6f5717d5d91f9482ed8b4910261d666f3f9182266f49247471235a69230cbf32e8e7f044da68e44d235a692918d8db0988f6a72cdb6c502b283a7acd56bf26e6d9561378eb143dafc94956b34282ceca9d18acd13b5d26f1d28b0c1d48d299312cf1615617d3ab3d1898b345994c2b33166aba2ae3b8b28b2e66a9))
(br 102
(br 135
(k 6 10 0x18f1f34c5893aa4a6a31662d262ecb18e0aed363f479ac6c32d8a27ccf69853d6baead231e634d18f418f8acdf4c326aacaac374cf5af1662d241975f526ea19e9daed06672b)
(br 153
(k 8 12 0xab69a36a909aca4ab65b1c3b91347898ac4c5659130c72353b6c13a62d2465a3f3f548cb2ad8e8311b22e48db68f20e6e46d4e2929fc8ca4c9d9626acb36cb595b6d860a4e2e53e6a7b89a7c32e92132cb4fe465253f14f674de374710e4c823c4b89a9caf159c690a9ab153e27c29c4fac5828f0a9575633118522f494f8531b552605699ab15962bc63ac420d3a699514a44ed655d28aa586274cb08367a842b6c14c54e1f4cb2c467d1ecf9388f32e2e9f060a0ccb4e962a90af12351678a111734a4a914ea55564a51713e355295388bca52f5b4c42bd4e15ea7ae8a78fcfdb72b)
(br 141
(k 8 11 0x253494d44b98258cac2a2a9628a958d1c9493f0a6e65725254d54dd58a4a45646dd365613f5ca7e521730d15b5c93560a7e8ea708d5c9591474fd3542c5c69b494841d1c32d064fca55230695cfc24cc39fca53a0ace0e7e26c20d368d136a1a6ae44f8a3d6495a9b7509332d44a21273f34aa58a4ac95a5d62c70b931b2ba692b09f4ce36920d31625d362c69ce574d8f89ae3462d6737923c6d244ad7131eea5855fc6cfe522be62a5e94d24609bb370d395893639710c2e0d0613e5169caf1b3fa8863d455d14da8832f269363cfc659232926d868adcd52314ed34f862a0c2c5969363e368e91)
(k 8 13 0x194b932c4a53514e916285389a9b56941b16c6ff47c24465a7e528f88b21ab4b2e8f23063a0d8a20d4e14f0d0a7b9b1596152c5162c76190d2b230eae106c529ccbb4ca64629d69106c70b94c96ed321a2c58ec38fcac09334d22c5b88b113f53662c5b184de9aa4b14c6ada526ea26283b19370435c962cb4fca42d2c54fcc698b0d65d1e464a4a8a5233c0d775a4ca6e291137a882b6b1dd58b4994a7e2644c34c3dd242a9fe9b9991b4ff1a737c6d36b644c69b06a2c52a21f4a89470605b4fd46261568b1369f69b3c28ec1ac6835594769c7e5727))))
(br 96
(br 153
(br 174
(br 149
(k 7 11 0x21c49d66b11674a83aa0c598b33aa762621c30d3a4284767ec38fa5467c4f16b906a56513418b120d5616640ab23eece95122b117965867a2e95618a7d655f1592ec5d67134edf42ad1267859a55622e42eaaccb0ace0d1761966953065cd578bc4c658ab59ac53ac704ed667e2c68e44c60e8eafd6421d87671e93f59eb71b)
(k 8 14 0xa945c6eae51b27e4a94f5894f5fa7448d17a4882ab241559c5a767f8d0ab448176fab3538ab46d262fab347c526ee45eb7132eead820ace7f050b332d2622e3d61a553a45c162abc58ab0b29a92a58a76fab30a1072b3498cb58b1d222cc59c1465966b12fa5ca36955d8a716665a54559d4226ce5053f3a9b48b97d91a26dd10223c32acd62198392c5354143ecda33b38b3d04ea31d17a8a753f630bf196c748cfbc58fb1f7678dd1cb989dc58b98f86653b4f2df1f9a83ed12950fb64d0264d512e8cb2acfba78fbb3a758f1d))
(br 168
(k 7 12 0xb2a044385654e5f96261b2aa457d256650205d9850f2b0ea45d2b30d955210e5f96365a4e342b6b32acadc3cadaee2e2eb0fa4810e588f5535915210a588f52b7595df45585f5696659e9503aec706a995859cb32eec6936d236558aba4a7e59c05f4ab54c6b30b92c4d559d7c20566ab95b74559679f821d535915f5985db3e3e951026357d5c8cf63c4e571d)
(br 186
(k 8 12 0x1574109b848903996ed8e83172b21f45f6cb3111d11dd3eb50213b7d474d3eb52a2857d54d669e5b4b5eb450937b5e145b54287d7e832b22e638fb6a95fa085498a831964f8a91b57695a742557695b748fc76b33f06116765152c54182fa26da352d521e5d162226c5102c72c6562ec4a9638b0b195a1e1f7d159878810b33e97daa56489cac4c881439630fbe895a1cbf2c6cb8d4e892a1f8b59cb2962065bea653a10765156b117692a1e9d31acdbb49)
(k 8 13 0x686cf1b06d3a9134ed3c4ac95a1f35a792b23735a3d948ea2e30b472ca2149dbed3e562369d4767f5902268162877aa13f4af0a44e6ac5428752244497dcc91dc2a15ba0eb3520b650c2cde576d167d0c74da59d6d23a5f657ad12bb2e6444ebea3cd53b410b2b751d98846edb4745c09dbe97dd6a54a9a791ba3cac54b0a26e63c7e3b3fac91b2ce8dd1e6a0a92ccfb8d2da6d147125c5ac7064d4307b1b6d1ece89a769369))))
(br 141
(k 8 12 0x47c95882e34dd31aaf8369d60b6d9ad1c37231d8d40a76ab3f2922924166a9d04d53b7d3767ebbad819bcfd9d37a6cd4acaaa554accae9b3f8f859e6f492aa19154c7e9b3f0a6a56b231d632b20a2c69a9f8c713a9fc6cd68f6927e1b48326a2ceb5cc6574d063b0e561b4915dcfe3e0da4fcfc634ea2fd0557d3a2fc54c7ed647d8d40cd4698a695b1768bc19fd872b163419861969330d62c7a3d749b90f9795d2ce59e932f13e27693376396926e9f186c79f8c70bb4a8ea18aa95882ce149523f5d2ed348fb745595d524c72daaea54619132548741aa7062acbbafa765751)
(k 8 13 0xa7d5c53eb60539f566b147ec7752b66ea6a56e9369199a092fa49ba307852569b5128e56d4759a2e5248b8aaa769351898b32a2355ba8faec32cbb07f4a95665dcce6091a8abb8329a524fa6394d504add25237559ac40bb4d166b11a6cfa8c4e57271764dcc75882c576b318659d735341d5638359d443065392b590a7c1cbc12e39d7ebab159d1dfe255990bb2cef6d519e2c69a59b1e3e13ecb1aab7d1cbab1abd8bb29b37b4c7e4625436ac69f1055d9055347fd768e8facdf73f)))
(br 168
(br 84
(br 98
(k 7 11 0x10f2b9fa5c1339fdd50e089944c369b28999a68727f05095c9cbb8d5526d33330d971a16621cbf4167e6909fc14f621d053493f21f3313f43cad0261bea741675650e5a4c76dcfe5659c44ed32b4fe671d0accac61afca38bfab73f93851ef6639ec899bc16370d)
(k 8 13 0x27e598a786886a9d0211d61a2443486934a2bb4a91f02ed7799b6d6647d339fc750d3a897059b2cf2106db063a0e3699b0e3e89266a7133ad86590b5917e08dd67e05141c7c4fc3bb0e3f59031e7e838fb6d12254db59aed1a0c399acc87a364ac30e2f6d99d6c10ec346d8e99cfc32e660638cbbb9e51b335984dedb33ad8598a246a36c74ce7fb11771339fc74a24fceb5d4eae428d8d9f8a3acd0f1735d9a60f38d2ea9d23f1d12b0d59cfe56112bb3636d2fa5d431e7f7d2576dd8a7431e3e4147f1599fb1d770d8d8598a7166bb95dd429eb34291f2cc536d0b336d7229c57acd778d0b3c5a2e166bbba855a2eb3b6853acd75095d95665de344ad6620b3f2cd777d30a744fe3e4fc6d92b2b59c7666d5))
(br 72
(br 98
(k 8 15 0x2c44fd6249c31c9f82a573f0c5cae7f7522e14599d24292b1671712b9fdc4b8810297ad96629dc84b9344b902452e28b9877b49ba836cbe899640db2cf172b9f93fb8dd69a4dc2c52f2b196256c7256af59c9c4152e59ccc46d2baa863ccc2c9031b8280c1e2e574dc2ae24508bf06fab8a06eb3fc6a34baaca1640d432b2a0a81c68a4a0a6919e0943559a06fa9d0b32673f40833cfee20db28cfc95d245992b9fa044b1d034cf73708334d132b9392b12b51e9a29aa14151337093e0d7e23f470834df165ae4ebb82cfe370d)
(k 8 16 0x43e93335985dc6c2ad264157e18d696922cf8b2cf81aed94a22045face59d251b336395d23459ace89d94095c592f44d02256fa3ab3d6667958a3aad0f4fc65859aac55b2ccf2b58b74ad895a68954ea922cccf9782ee1b374bc2ec59b3c19d66b1ba844d3445d76b36dcac2cd623742ccce8ba759f139388d18e869ba2ec8facd670ea46b6d2f28833e3e97acccf2b9f8958bb11f4aa1a899bd34dd19608d5de0d0669cfe3618eb314e166b14692b31dba81117be93f6663a950bb45d6622e67db57d4e82c59eb36ed240166cfc5a0d1fdab2a514a8b34fcea27c58a3eb30cf2cd628fa046d88bac58e850892cd621ec8faaccb67a54ba2042cca3650790ce1d599d5ba45c599457d13e2266745d66751174f851598c42ccba2fb17448b298b0b367ed63b750cfb2e04a2954ed7666b9))
(k 8 12 0xf6b346c699672b25646c6790f4cd672bb6a54aa889c5d2b1174aefb414084166e31e7f1b86b14e905b52aa4acc9fc6c11f2faee664954907a34834cceda9559cadaa2ed0f4fc35966128cb3f85d99659ccd4987cadbab115b27e922ae20d8f130acaec67895b8acc94a3ec363cfc56c95a09714be930f958adc350f149235ba21c8d30e7ec78d80b3c5e34f2510b30f5637d13e0f258b3d667510e32d3e5948bdf4af81e6ea511759f1d598c45d8cb4f9a911eae96504e358e1778bb17b131b655f4288b3b636d17d67d762e3159d246648b8f4ba3a833c598e5623d1d6fa19f2b4fe3a5f4d29448d99611f41b0e565d19e208acb3cd262c2578b67ed4a31d0b332f0275aea5666b9)))
(br 84
(k 8 13 0x11a17395acd3a4fc8292b1b8692748c55567b68bb86c6e8e51c2576da3c6c167754ea1b3f94882a744789d508ab2c489a9e8ea742ad1d4e97d66c705929e9520aaf23a4e97d66bb99b542c656434a6ae698cdd472b6a3d264e5d4a3afa9d20a9ba8f0d0899b929163474292924c9ac14db21cdb4d8d91b23c2fa5f6cb599596520b7da498d9aa7436d2ba7a8f1d998556375b13348d771f09d5094e21b7dadcac30e56554adcae376713a434a728eaac7e37050124f6c391891a6643aeca3b0e36bf2362ccfab12b61a60a3fc4895eea46d292364ad1b949b69a4ce3adb9fb141359f830e372b2fe8ebb0add1d4d8d851b1a7518e4081d5b72bc6a2414430d0f2b63a767f1f0894a89fe64ea594891999a9d4da2b2c6a6a21d618e944754eccd735d)
(br 110
(k 8 13 0xadd2428eb3a4a26048acd636523f4151e572728e8f83ad1c5f6b31f95cfc18f6330e8ea4c6c13f59256a4e3535288ea2049f2c243c566272bbeacd322ed3526a27f59506fa592827525687887dbc1f5664accb4fdf4b2504ea504339913e176391e81d0f4d24153521e1f6577d2c93f4d4eb690ee4f83ad8411e472c8eb7d599e56228eb32ac2c58b2277d59cac8f81a6fb7541566bb0ab4a966c68b0ace8ebf1473591e45d66cb12f25741be8951564d9a86958da494fc0af36514fbc913c0cd4a2256ab0aba78ab3188eb340b1d2333)
(k 8 13 0x59cfcb10599a741ad859a82adcaca3c8e4e5242549fada47478d8c6aae67d6c97923635223eeae1872b63d1c2465f9a7b14894619eb312a146b2c315961c6d8f1f9f8cb0c39f96f6790f8b89fb0c4789fa0c41aee3e7db3e56951172468f3ed969f1f64acfb23e7daed9e58caccac7d92a48975354767ec716245d3270867638916992b26495c5d861f667564a38fb8e97429e5d95c4c65823c3d1d3da263168e9445dac9e448ac4248f22c2513a80f48862591289e428a463a9567ace66b9)))))))))
(br 125
(br 96
(br 114
(k 7 10 0x29c5b966b946cb2912ab236574ad5c8264ea6d2f4206faada2c8c2364f27d5a2b49f5d84a9cc256468f0479d4dab95981b573651725655d92a245757e56935574706b5ce425968aae97b4128e4e493d851e2922049b65127a4a25560ff7b1499588397d5ca0ccc2658a28e9f30a993ace5731d)
(br 144
(k 6 8 0x12b37a7c7d0754e44a923ae9b52db7b3c29d022ccfa2c4bea9d7a254ae9b52d5c9234be37332764e69e2eeb29689da9f6525f555157b1f)
(br 149
(k 6 11 0x53a2c9f33c539760e6a7918abd652f2bab15982fa7fa46bab1938f38d8e91663fac65b471478da8a4bd665157a1673f46c1e69d5b96653d152b1f17d28b59a0892a7cae95d5997ab13a459a568f33)
(k 8 13 0x4bd621560c61f5678348ac64f4708128a83539470fa1e6daab5892364c37a8f67048ac6837d4eccc2fcb193897d552d24689a5f392eeb64bcabcb49789158c9e8e1229d2b213a9ccbcde4b577a38992c6479f17e9799c1665e5f92a8199897823d22b4ac64f471124bd3a12a4d13b5d58ccd7b4915e2c5764bc97d1c45ab4bb538505275b2ce24e0a585391cec74716258eea1637d566761255852767a3853a74ad82ccd3e08196cec3fd232f048ac41bcdb057faec4e5aa506f6b49224144add4b1d368b1f17a5d52f4e84ad65052fd2f338bf2556320a5fd5503332ae6156b3985b6a96b55d3a1264ab557e24cb1040cce4a95b386755d61ac83693b8524a9389d23d74516d6a6a560a1024b532c52bab1122245fea797d1d673f))))
(br 98
(br 114
(k 7 12 0x25c3dcfc25d7a2fb23468b326b3f0afbfa93233984ceb69fcd42728bad845abd072340d1420c4cd4f3f3d92e26a91598a0c8c91cfcabce6de14759a442cca748cfc2ce562ec9aace47570af0faa73d8671f56733be8184bb7d51c146c6a187b2ce67350875d9066351f4d6b61bd43a4c8e8a9d09f16e979aa8e02fa2eb6a11454eaecb791c6c4bd2e91831a5d3f4d93f48d7613a991e44ca2566b9)
(k 8 12 0x51c95d242cd5a48c23ace8eadc9c55c9197a0b3f1050f633b392f599356240d65f613a57b3309accce94f92314ebf868a1cfc4ae6b333a53a56ca1cfd3307b5e8811334959afce948d1433eca28b4d25c7313f82a042cf134166a0db059fa753e3544d92eb907dae9493a68a911459a92b227491ab35c6889cd63a20b6151482a7f6faea756739058cfc44eb644e664bcd444e664d4fe9d133b39d211b3da9f5b4ce266d4f8a3ab75726b331474d6664cd49899d29d25e5f97759c6a9724ed6e6a959132fe926d59895cfc8dd1c50e52872fc2875bc687f55e8f2f86cb4918b327d72869594b4bd8f8cf2cc4bd330d2569c9e45d95d9c9b6ca2eb5d4b4bd1354fc6e6721))
(br 106
(k 8 11 0x95a6cd52b0a15e82ce564cd3e2dd5b674a820d665eccd460bb59cfe0a9d0bb33d66033ece4d4fae66a958293055d82066b332b6a49b505133b3a9ea4c4d9eb34ece44cc5d8519b5733f15a588650cb291340c367678c6d9cad949b573354f8a312f92a56106349866aad0bb5f946958a3a4a6412eb936902959292c66a7926aa489aa8d7655c9acccb112f99a931367a756625ecf0bb5c8cf978a75fd1c56ca61b2d)
(br 103
(k 8 11 0x25f6125ead1355689f9619aab53e0f7612c249312ba97453c4ad067e163619aab5673327e27ebca555a26b330b34cd5a2b6ea9517599c153b4502be6b334142ce9d5cc4d3e2b4136899d572792de1233526a79b08914ce0a14f59ec33589a75673921a2cc9f3a826576b327d622cd0d21b2925e750b999a26598a1cbe1aad36813d672f1671313544d3e28e6d4ccaec4d66b904cccd66b14ecb44888d559652549acb49c92a177594e51a7913e48d1a27cb2a66af246bb3a9b57321)
(k 8 11 0x1633f27eb3045d152d56c34bd27e5e97609159c9d3f1672d58d1c1b55aa284ea5caccfd3e2444b65e4b4b1a48ad4e489d866a9d59a4262497d844ed14aac857b3313f5185d5594fcfc4b89d59cd4146b356c365b2906156822e46bb8690d4a459ab4bd488ad2ee722b5291335783b2657658ace5a176b91671f9081cd948d8fa48d1a752e44992926a6d9894724b29598acc6c1b49b792365158311757d0984c19232991ab44cd1b9a8a39f8ad28b790a3acca4578aec95467591894a449491e7559af5cabf)))))
(br 137
(br 123
(br 154
(k 6 8 0x3fc6c9194646ca3b8a04376369128630d02146dd5ed8440856a357e66856b3d8a0f6cf0cf4eacd7aa10a716b46d2661315023035d5849b881267a1b0d3c598b348893508a740d14eac1)
(k 8 12 0x2c33319e65cac359b765d0c1037db0828efacba1861d6ccb0c165dac50ab66ed946ea86ad8ada8ccb99a5759a2af41ae8630e6e0c1a1aaf45117371719c96f0b935ae35ba18bd93f6b22e6ea316f9c8b956e8630460ab25904cd94d6dda2acd7b2317d0992f573579597d5842058230cb34ac59b2d7351998519376b177a7b2c1174fb5dbc5ae9f619c82e24af5ecb4798b4f273490bd6e8b5dc64632d83579bc741229b22a498e245502c326e24566584beab371a1b2d5a28699a4c37a459a1435170281037df596915e832cc3186a3590a1ab5962a28dd0c1975159ccd86930bd2fdba8112babc8d52099668b361a6c4884cd0d774b842a455959b2d7329))
(br 138
(br 88
(br 149
(br 148
(k 7 12 0x1ba8152455cb65fd653f8599f522bd29aa49572b37baf80cd31cfb45cc9646daf6ce0a6b349dcc966d3b129e204ce4dc57e772fc28815b94531c30b69af99b616ce5312e334bd48e2db66143c93abdacd445f5594096e15b519b89d0abeacabe1d164eda453d5fbf8c72b37b97aaf519d91b15946d5e9371)
(k 8 13 0x2c6c9d94b695ec9ac74d2ca1979756efe1fc619f55946d5e8a2cb492cb451966dd366f230fa0af510acd46fac56381b763c6af67f1b6912b2244c1aeaae1b75b1b767a8b1e9a59445b625690b7117b1b767a88692debaabd366f2f15fa88fa17b67d7c99879591375b136cf3f8b30a12caacd5f566b1b75b1715b9676de6497959b395923eaf8b0adcbd4f55cae12eb3629b77d63836ebe1b79d2145ff2aadb885d2b6cb5108b19f32306ae2dcdba88952af7196d366e0cb33ed6addfca6ad73709d306f617b65c3d9cac9652a28d5397fadd5e8b3b))
(br 144
(k 7 11 0x17b411239b9652dea8983599d85ad6ec52f4be8893157da8b34dda0866d04d58bd216a33bb8a7c1d4c512263af4a7893e14ffb584fe16aecda0d545ac3370b5717166d3e820cda48cba7bfd4555c60ca8ab36fb9dfe770f)
(br 109
(k 8 11 0x14d29a8d29a28b7d08b46d6f4d3e89da145bd365a9f0f21e6ce564acd9d020bb41536ba29a61a4830a2c8529a4292f534c2c729a91b8ab4a884dcae0b787a28315458e8b2667956851236bf08b3e8ea236505177f2bfaa352c618f71289a45154193a5e12c3fdfe778748af42b419edb4d2c8915e85682b6df6da6964bdb394d0fe5694d48d8ca08c75a491a6d56921333b0eab48593f87d63a7c0c51647ad222c44a5d8ead0a6aa33b2a341bf85346a5930a46e2cd)
(k 8 12 0x4dc9381a51f4d9bc8c29f5519659dc5222042aa7761c6cff56a1f2f2aa276b651527081b0cbd3745873091d864e9ba3c918556ae992aa87e2cba9d65d047992f8d8f39d879cec79907164ec93031d5676b3998206364799935a4c4a52e4bd162e212c21a2d02ad9dacd8a057459820cbbfb166e32e67412b60b75ba6a6611d8b2faeb1c63d1e536aa2dc94bfd5a4ec56d054d6087fa44936285055a6125b6b18e94d349da8231e9ac1598b198a08ec1aab2c60acc2aa5b25d8232c0ff87277a1b2e34f2ad2829dc3c458fa5f96f15545818f16955951e512fd961a47d51a457b49))))
(br 76
(br 94
(k 8 12 0xbda0c50666b888b1e6f6ad28a49e8222ee23fa44a687f554b0ae3379180de91b889158ec34d9796b5dcb3a1e9195593d14b8955c2848a757f6119e5c5635fcde835d10260891246c150420491b8983a32c84e49ca0465a474771504de1022736548dc453653412ce3d92ac1bb8912ba27d675389bd9cff634e6c3492362849f9494d4dd230cb4e84eb2d3e57e8cb225e5165381196dcdc4de305bb2b1619ca8a273655c66e1226f11f779d9375de822e3374edff21)
(k 7 11 0xa6a454125aa09613fe9ac113bb893b60a36246c1a28cd12366a841752368cb226ee0d750ac1a68cd2046299a50861b74c540e04ab9579b89111a334c3571bb699d8cda4dc6532b0ad489712469a0931ad54aa8ffb89ac56a3e824a45352371272122adbf8b1ca456cde4e14ecd1fe40ab4c34162b6c2777d3e92b6295521eaab144d9714e66e2fb777fb368321))
(k 8 14 0xa68ad4d97d535172948456941408b8d351a2fd26c72564a51acd13b4e8b2c9d61069dc69b3718eb5841d85373d862ab431ef6b5a0d168dcbc4e9a615a8b5fab341ae9412827b139918c7a0a2c4f973151b898bb2e761e5c5659ccee4211b2a9160de7d564f2145594eb0c4b9452cf29c685115a6e64b592cb4e56bd3a4b098356cb3ced8e554dd90937040d7419e813ecae8b23151958a8cad55aecbc90a562bf2ba892baacecb784a8fb491233ecac958e7424bc3eadc024faffc489f28497859959d4a728d3451646574a799f2b9797f2b4636430f0cb6396755e8b2b9dd6456a1eaa8514c7aad770a58c4bd8ebed5463afb0facd057ac1)))
(br 153
(br 96
(br 73
(k 8 12 0x43ef64142ed7d661693ad7d3f352aaa0c849a8b3b09356a82736782b1c18e5d27eaa18f059ccd4d75b135b094145c8299f354e84e53f356a94148428b67828951dc9f678b31ccc6a8243e8a9fafcd44de0a28b05aaa3b17b5941484a09375160aaaa3b17145356d213ea70954e9aaa167cd6f67b2421451cc145cd5fa089f2b60b550616383ae84a8977a1a76c2185aed0e6f1d8b8b1272d09d4588b321cea5b4a7b7a3d45162c703922fab3b8246875f07317b499e9d9ab2c3558e4be0a5556902587d3ba054e25e5b6cf553ae5417b4fd54b5ce6cf0513eb4891a189f0a927cf795aad7e6b1b)
(br 101
(br 154
(k 8 11 0x6d4097aa7047ae53e237552cc5bc728f539d411b1a8915c9d4a1ad69c939a0a05054fb1427cba1dd7a33c77409052f428a042ce9ea1c941ed6645d3e1d48167d0427eaa92a83bf1c8a70a2bd10fc7881488755ca7cda5ad8f5bd4f17a40840de473c107b4f8655eb3c4f8398bda427ceab943a744f812c91aad7d1e0bd87a3c2759a9f08f678b0d0cc9d54efbf1c846ebe57c96556769f298c7123430c9d757a31d5a13ecf5a53b5511bafcad0eb1)
(k 8 14 0x1669d1214ca76b104ed0e8204ee16ab5d978684974ed562ebd04ec5eab052560b32c8b34aa762f1d0b358a0a14e505628f23a2eed3a0a757a4ecaac5c9584ea7cb35889d34d7b414149b84ca762f1d2edac5eaaa254bd8e858a548baf65690917089538974eaf4514aea76829dac4965248b93b4fd545ec3c5e96226f6ba0cac5f5379584f9669d8bc74bb59155aea768b82f61f492433b2aa4dc58e845897a9d95c5eb2524bac3c18f49487260755ea9263cb9aaf7d8ba770a19d5f53b17d0d545ea4339117b9abe9c89bd64afa6e5549bd7e4f85b5cae820774eaf42e6ae25b7da7a6f2b13e4b84b8b3e0984a1966774ec5e3a4741df06163b325b1c27c4fe141643bacd3ba1aa8308ee9d8ec5e0a81))
(br 89
(k 8 12 0x6d4b4eb354140dab93aa571d23a2e8309ac7b40a643baf4b49122832b3a831a773530b542d335a281b45d40cd41135d2ec757223a3ea04ae9725d4c89a95926a8340cb427e6a5a6571d6ab149a8ee619052f49612c2595549155afcd6d645c4b8e65d292811a65c89fb4cd42f6929a851409ac1cd0218d4907b354f9ab5e92e7614187d2440ab2aaa765854920b55161a8c76d7172760e450af4ee0751cb0cd5b4822f5d1c839619d573353d8bd564be863c96b256463a06a31d10235693a04d62b3855acc72ed044093eaf85ae8a775ecd6569d1aa0aacd7364b30c9a9414d5051841ab354e91eab6b35882a048ba93594d4bea929a9494d4c20c65b8bd54c5a6b0f9d9590a2b564f4106ac5c5a5ab5fb5cd656b1)
(k 8 13 0xbd256256ad14f958f69d5ecd42f52b56a042568126552102a902ea84eebd4e895a541ed2b50af59e970f61352aa3d5a0754783d985ab35508631ec47906ad4e9212832b082d9e36418cd16954a1d1f3562a7c5064253d37506560752d91b2588d8c70f4ad2a87063b38cf9581f4c543aa496087ace774aa1cd68127659e3618ad523cb69f9aa9c5785918e096bd282810eb3595a3d5a1ed2b254c712b478c723d2ebd50825a8418e5d2b335b484d69eb3cac7b6792b2f45cb1c8135a1c5e89622e3da9e3913b28b2b67af66a8f067af66a4d457e6b1b318bd26b1b63a2e2eab5d0455f171d2aa45d4f081bea375f438bd50cd656834e826a8f2c8d60d69d87a544e85104b5757a4d44b2058e7947ab562c3))))
(br 92
(br 89
(k 8 12 0x11d54d452d042a65a62144b502a9277216aa9c579ba129ada568312b57c84da5452131eb586115e759ace4f22ba20d037d0ddb28b0af4dda0dac9c95e1d51d272bd69cd522cf25a4b5064d67226abd1359ce452212e17b4348ce6822828e9b73910285a89414d52b1419ace642c508d246c6216a24ac4d6566996ac4a885ed45864aeba5944e57b411395ec744696223b255ed64962c42f6bb41474969a92831daed64589515e8b1a48a0ac6bb7d2e91717a4b30ca0a3aa4a2f6b141a489f8b9512854917a8ec5ed67b22e5f6933b059f16518e96755e525ae832b378574a2910ea2ab614e57b412aa42ac292ac45888521f61a2981584b58bbaf6c3412d6b1aeefcceac21443aa452bae8e44e529c09453325ece6826d161a28cf2f67233c95ac49c925c0ac2bdaea866a9d)
(br 103
(k 7 10 0x4b43d837a6a8f95a543d82724b29d9e560f695a0d5e59c59d5a5b2ce4ed359ca3a7b0356cf359c85696ed72b47af44842f543393c8bd4ac9583dc7492cad2a1518ea727b15192a732b5ea3d3ac30baa7e9e1354ea7c8e1354ea7e8609d5ea5c5d75e4e5772c5129f62826a9f9ca44117b5af4962c4ba4945e95d4fd7d179aa751ecb)
(k 8 12 0x9aa7c35af45e95ed317a55506c302f66b396da9c244d626b39539a609d54a0d86c518d5e94e19b1706b9db1d46504a30ad519dc4a6a2a0a0d861ec3358a6994c2529f66a726b6d8acac4d515958c5c59ca9a8c741b75154ca6d28923a23652474ba476d655c2a6532b4844752b6199717ac82853a6923466986b19a887ac4b5b3459d7ad305e98e8f87b0c23c22f518e9ac20917a18bd4792d3a0c70829f2ed049ace58acbbb93505542b35ced62c71321dd672d72b5eb4c27506c3ada5c4e921122bd5883cac446a7586dd)))
(br 88
(k 8 13 0x18e519872d0a9499296db342aadb25b294158a45c8bc152966da46196356db623c8786b0aa934fa84499696dab59a46c8da56b1b6cc34158a9710f18ead16e7617a25d052595827cc71612dc5d1e4b49daaa1f3b518be9213c95d257514eaf596cf06b4f8ad5f84fb35211221aeba90af54643c4bcad8612717077286b5a7e6b63013a57bc9dc0e51e0e6869f9ac3d2b65b7419625729929414d6c232c45eaa95daca0a6b61ccd14879459590f4ad7b5d4e81b68f48ab4274acca656dd0ad174b0dac4a55ab0b6d22117b5cad614953abda890f4ac2b50f4ad0a25230ad28534b144e84ee9e5faa93587a56d59684b16962dac1225f15a351aa696297adb12dc2905b49772ba9d5e856ac3356eb2ec6b3)
(br 84
(k 8 13 0xdb13b35135b1ca46d812d429d1b650a9c7abd0a8c15b69a94f07a416eb510a156a7395258811b68da64c2c52a22766a1b75194891144949d490a658a4a4949295460ac515ad544da453893568a72766a2b434a865229d7a1864b2ba4a54241529a8e5482933696280834ea85865fb3428d4ebd1024a4912ba5764e81c0929a8b14f64a45460ac5094d455a41672bd0db6391722e81c0b55135b02065a2c2818ea9cb09429d6986aa523572a4b1aa9aa3a61253270da09681569698e824d02adc8a4424c8136e53514858ab30a8825cad02c70962cd02cb4e8af20a94b1c50c8f6389ac3d5159b2d26dd)
(br 80
(k 8 13 0x2ab17252a0cacb5ac33559a744ad5a0c7db4d0e359f350b34ad02276b39ab1d3b390af33d1b210db56889b4939574aeb2b4115a416bb51ad89313ac367b1431487a76a2908db0f5419c85761e95a7407b9ace53b77598a331462a44598b39389a9ed464aea22fb61ae8a0e3c31f41aedac5991a6647b51cd6729dad84d6727921e9ca742736729caaa728f518274ee5534d664b0273a125a3c9ca0d3a10625a7566139b3a9f3569cac69834dab393c92b2c35d12595d4414f59e6ab0ec4a20bf356ace53a7b67af44c8db82935273415e929b4861c149913abd0938b9b6275415866a11751a757a7b2ba2eed336d7a89ad84fcd4c311e25a8c9a93561cac578c35442ea6ad35e9ed9ecd)
(k 8 12 0xbd04ad3ac53750b454e48b95933d8a6acb4215664a59a2b6679bd7a515ba1b61542a9648559b146da52cd1a647545628be902591bd3abdc0a442745f840a75671736daa0b33d9a6cf048c5c8ed753940a757b612ee5f59e4adba21f772eeb0a04959bd7a18a33d7a912c21aa67dd5638b82cdba810c5429bb6b95a768a1854e86970b679b967b0dac5e9ba375aa9bcacb0922db9c837927170cf37af4356b6db66d0433daa356763568321))))))
(br 148
(br 150
(k 8 12 0xb9075a68b3b342ff17a6b148a22f69112c7caaa45257222ead548a4a642b49d0a34ea669228e6ab92ae5a4ff49969524b4cd54ea9b098418e896a8b8d5445cc74ea5ca482dc6d46b1c546b317b8a25724d5176e9c462845d35addfc4f9125c5672726a5f89d10ab0a4d8edd549d22cccf18e18f634f9355255b811b68ba935114e52456984da1139554dc5728116628ab4b34a2acdb636d358b9355256d1669d1578b8cf9adfc6da2e16f4d25cb3a4837526ff29c63d866b631ba112d51b69966862acd0a374b34edc53e36d171b68ba048bdc436cb6aae564dbc6c5cf2334c3490f2b4861538b3375ff35569e6b1)
(br 141
(k 8 12 0x9b36c535b7432da07156d0dba58d2ba6cd4958b3a5cdd639494aca1a57690315ff7b95a927f0b3cae9a2877f35f2f13f674b9bac7548b4858e86db17b2ba6a242c74d6d862ec656a4a5d235102b6e2a9a88dd3174d1b656cddb8d456229b8d36844a925ed4453461a8aa4ad8932cebaaa289a6a8459d27a68978dbb3d452eb163935026d727ba4d6c63f62b39992c7915871a2c7671532ba8d3522cd1ba2c426d8b2bada4e52427efe686c735af8ad2fac5191ac858e46faaf8315872b126c7c18c8cd44d94e2fb815458b2b3dd6c1275bb183dd4415335508a9a8a9c6d8a9c1ac6574d0b195b76cf45)
(k 8 12 0x29aa1ab44982ad3491ab6feaad14a1ab60b12b552892826da68ad27e46cd17a18b4317b51548cbb0743155a1d6c13375a1c8d9b7115b30a56d8ea2555995c551a0833efa1737dad88124d9615a2c6ad48a25b75104da85415455a2a35b58e9a27c58a4458ae23695154ab6aacda18be95b919430c5c8aa35b56dfca18a8df4d0e26b755a2c5c0c37d5c8ad08933caaddefab9488b3548cf48c56d5fa8d568a13e13f4323d5a548b1aaab0dd5326114d54512678cf5447956ac433c29c48ad8b1c4d54d636c36d6399037dd53248d631756a459b49)))
(br 103
(br 173
(br 150
(k 6 8 0x2769d2565162e2573b2571758d646384d9672b9d8c9947490c1becee2ed52c2608d5146c70c73c9a5634d09ce34a1d85720a74e8d35c9d4c989f2d9a68160827cb69b2cc31cb3568b34fa8d6335)
(k 8 14 0x4e9512fb5d5e89330424d59b3d442c6fb5d63cbc6693a12fa8df4bda756626da72b13e275664bc50d4f97df58e09d5985193649ebd4f63df4518aad156723a48b109ba1dc426ef62a2a2e9c8e5ecbf558b8a893b4509da2ace5727141a2848f1a4db4daa1b54531e34e776f05c96ede334c7a86f74f9a850b545a4b60db35bd9a6b9016fae9b457b74ea46cd57291145356562f745106a312246ae66a9d59855142609235d183450b33d90530b412cf35a2935b7a744e840dec286f69d1236e8af2766a9159891d84879bc508834e9430c535dbd233569ae44c93a1429d132af14260a7da613aa151b557a26ab930420b8d97a822cd2618f35a84185432f2742869f872ce30c6b50b066b7b040e843094fc393b3550a8d8f39))
(br 168
(k 8 11 0xb103d9d89d58d950524228abd608b297b2b4ed044849b32f42932deb097b1625ed265e5fc608c2cbd3b5f958a1a928bb2ca7abf2b938524ba60c74a6ac65a057524bfa865d2f2815ecec9d95da1d06437d063af65631ca097f9dcad3a1719dc5c28b67c9cae5a071306fe0cb60dfd7b3b17b4190d645c62e56521a09178285c6765164f1710f5c8a0a0495a2cac515655c676a0c856213b2b051d0ccb99395d162f27286b095db7ce451682256c69236521f459dc857b6b)
(br 183
(k 8 14 0x13ebda5ea481834d28460b353e285674f9ace41e651a7c5c962b39a9378bcb41e68789fafd0c20eaa9cd3e6a1559ad3c2bd4679cde472104f8255727727e1f35b580f62f6b4e44f96b5c66b219b9353340f6925d6d72d2ce3b98f3997a6c5153a27d8226ac197848982a4af42752229c31a744969e9f60cd6720c52b66f170879e56227d833596827e6f2325a3c922588bd17ab160cd642cb0cb29a31c9fb4b346996128457f62c3ac53a60d166a0a6af6d7492c25154d5089f32d823434552460d36ce1dc79d9c5ed96699469f146c704ee85422844edc522b3a7cd672065a68b15c4b8adaadacc5c13b615c83d2da3c96dbfae2ad14dcc94f0f5880f53ed360cd65a1666717a2b2812c536518accb6e29f05e8a30ceb3c398335a7ce43b93e2c536519592863d5d5670f3ce433b)
(k 8 13 0x1714ac28741bec3c8b8b5d065619c5eb4e1e0b3c9864dab6ba0cac64d6b95a764ad3b25657e76b19ac3d3b4517a95b02123bdcac31d729bd768216b5ea873517a59d7349b08b087b32d7a95a64b089917b31d4328af682b91aa2ced59a8206837b26b2b4ed8e10f9acec515ab2b5ea853a6649ad1463a6f7117a2f5454c84ad234d6f663e15435cd0448c144bdd0d7ab9a48bda77670c2af6d72f9ad85233918a61d62102139a0a04185b59d682995cd74da276795d44dd3695abd1a2e4911421ab2b5c922d309cd267627749273416aa2e09de35a72bac9e57b21))))
(br 98
(br 173
(br 147
(k 7 10 0x13905ea258e4e5ab710b129e4eaf6fb5d1662cca6b1f4210f4cacefa31db7490b9b886aa2cbd18251562b3a48b1a7c9cb5458d15b723145b297d5e85f5025f5834904ea84c1bed15aa2d66dcac36d36575662ba9bbfae45e9262a2bd2c5b6c712d1af42d5a6c5c45e9a1ab17a1850b548dd767305)
(br 150
(k 7 10 0x45c2e6928b8612e4ac9b6a99ddc5aa354c75fc1b672b99aa04ac85105174ea98de84634c7516fe27631e9f7fc8a066a4ad175241ac8159927356ab040eb4d264855b846d34472ae4acad6ad3c9f59825935b4acc5998e4fa4d8225e35677712d24bd8f592fe46885348b3182c75bd3512b1)
(br 156
(k 8 12 0x9d32a30dab654965caa44ad719da465c66aa12ca5c66a910244c15c9d66a46c24d42c782b34286ca2a4b8a84c148c2eaa1b8cedaa5e4285aadb828b5aee31c0eab35cdbee2910d8d9eaa53c6669f7b0b94bdbee2a10bf8c3794093b6554fd0b066b8d1720b9b7dc646060e565f1b828a79839119f19d7253edf719a860dfc369353a8b3d0d7ab917a5cd16835d0c19a91a17b2f183358d854a84636569ab05aa304bd036c14bd509837f1428d638186835e899668d09a45edc552a12e24693233441af55291305734d)
(k 7 11 0x29b51047639735d0a97f91a0c74d89b1ad66475cd246096b4ed3e51458a5c2e6fa545fe894d85368a2d2c1515aa1f0b12de9a2eb4f9db1c5465e515513069aff59cac24d5d638b398f5517b0fa4829b454dbfc46b2a6845497b51a6cbe56174a6962c119a0bd536ce2b6bf455089f09f56da4b3abf4560e84609672f44fd7efe79e466b1b))))
(br 168
(br 96
(k 6 10 0x63e14c2a2f7d2faad08bb1e4e5552b90d741033ba495d22e95aba2e69281968b7a044ed02c79cc744e4a0c9eba8bc14486ba2bb7d9697d242cd12b31e4f5da092782893164a9414ae8b395ade9ab1)
(k 8 13 0x5255b3b4151d11b4867616eb111758ab65a277050815cc7463d067210a8ecac1b6ad58ceed297026d8f71468915e9390db48af5422571b10b2d5885ea0d050ea31ee33954969152b923496c5c2448a5090554b6c28aa1548939bd22bd3d89106f8b8916d8b91b6b163b345889166d744891496a3646cff4fa2e2c5b612224edb66ac58e5908db6e0a12bd0b3562a90b93fc4b8b961914255493922f27488145069caa4be893b6c8a272879bcb13aa46babd44d340615a65a31e731d5481a69b2d028769b8cb50aff24e909590d25bd365ac725ab4890a151a16b95d364f45589215d44b6e262c9da0a3a8505c47b1d33341bbce4afae265ca7ab8cb9af1620c2f5226b23e865d541b3d3572b3))
(k 8 12 0x46c265770df23a0c9c3fe5e4d6fe10f97d363616231d37b8d364e4d44c94258c6c82c9ed2a905ae5727a0ad291848d4dd0a840919d49a3ed3742b15484d6d29195da6e442c6461544d1b4bda6d05234520a9aad24ad35918bd1b65eaa69a5a44c8aaaaf8540acf0214320a8ee156691aa4b4a46ab8bda69574ea84a1999638a6a77492eeb4a4743b785d55d6dd346dabb239ba46e2173993322770ab317a9ba8b232ceabaee50cb9d145eb56bbcde475d0da4deba2ba56a64bd48d3683391aa589393129c8b94e44e5725da0a042478995ac4918ba99ae8a0a649dce49393baba720d5a0a04504d395daf26b30f211669a45322feabcadaa2debbd5c526ee22cdf379cc8d7b21)))
(br 96
(k 7 11 0xee5261e5264f2f2be11595a497f5b6433b2ba45e4f0515f958c745c2beb3358ff2b93855d1665d550f0cec2cae434109506d6d95839cad1b04146e564bb58d0c5d2608da558659cad6f4d0c7ae8a6cbe561e661da11975f56c5c2bf7f5162e9d8b7a6cae5a62ca2b1630ebf2b878cb2770f0775fe829dcae4359)
(k 8 13 0x6392a8596ae449d2d8ba7682b341732d618a0a444eeb32d6386dcbca1a5ec718f2d46d9b5b18e36c2f59ab92fa15acd15b35a86916db1e4e17a9112b1b6911b6c7ccb36362aecd19ad0c5c4ad6ed0b1e5b4d08f959d213b5690f61ae58e048d35b71b24b215e93b15597d6c9584d9432fccd34978ad9d9174acb7a6cb49d827ee2aad06ef2166a5c11a910a68f6de244d685256a4a744865687b0c4b4965261e0ee35a349d48b1d7207a484d65f83bc9db6912567492b5264a32e4e9d5eacc8792f25f1b10250ed7274881c61f595c5419097b24287a2c5b87f1dc28a4247242879ad87670f24e84e95d960a2915eace56dd))))))))
(br 127
(br 138
(br 145
(k 8 12 0x10d48446b34a7a8a5154d9b8256b253d3c66cde7e2c34f272316c33790af49093b598d0a9a53eb33f31657c844dd3bb293b4feb3495eb0428eeaac865d3c316eb370913b8518cb97d06e618db5d669eb39f8a09e41fd5a48cbc4dd8617f65682ad65b361a21ac53345750d628305969f66d66420516581da1acbcfb349f939b88315237112361a6cbc284c15993f302b4dc45db0597591615daaa09fd3f1abb556b21739fb2c14f619fd3caecdee3215ea6429ea2e466e29c5dcdcaa8274a291b8891949634ec9db06b2cb13bba8bd56eae2e35758e9eb3a48459773718aaa8aedd451dcc48b153ecb0ee2ed411222f54771b99615d465a763314655e7681282acdae9eb39f85857acb08ba789faf59755166137555169daf4628c54484491e551ad32cd65a7c166bd65aee42b1)
(br 141
(k 6 10 0x49dcc5d8c5086636dd8c31d375b18b9f85558b9dd66920915698adb131ae9614c67e127668c19dd273e1a73b31630491aab370abd4c89f9b773129335b62535b5cca3e4d8e9315a4fe8e6db0d62cb)
(br 157
(k 8 12 0x1214c8c6a657a58d82a712162927242acaf449caab160acc51863ac46697f588cd31d8c58a8d7a5045eb04374b7e0c245bb7392ac56656415998a8d7a4bd2d17656d644692f23e1566992e655531518773062b6f74f12246a4f5b2dea0ae37359ac67e2b2b30cdac8bb2b38d09fac9bd7a9917a6385446abd5185da92a796f566e6bd59ac642cb25ab195a1cc68ecea4996246b6b3628b32c7a3122988b390e357a0288bd2fd1ee6cb14e23d960911ab2d7aa315a1f5221776b15a5d9e456cfa97a457ab358b6c5e88f32c5d9671b749242cb59b144c5216583ccc4b88cbacc871abd4c8ad27e5664299121658112cbacc84a688f2eeff49c6af582d3)
(k 6 10 0xd32cc9f8fe15a932cd225f0ad2fb0d94a9a4912621aad4189ba4c24f633f926ab658b8d8c9ba4d4ecd1965386d2049159af43e91a11a915684cb15496689b4bd3761893cfc948775ea4566b1))))
(br 148
(br 150
(k 7 13 0x59d66db0ddb082ecc3615c8b358cd4ab96f518baac258acece0bbb0e369f3f0dbb18dd65c6cb88cd316c225ecb2a2cd08a36d02c554859f2b490a4d5d5559d2f44854a2503715842cd49519b69789fb3d457236d471664fdb6ad0cd5d44fee3831ba9d65a7d6343)
(br 141
(k 8 12 0x24c1629b9a841537479fd6ca395b9a8b162e7ecb27e1629b564376e3059a88332c2257b856dd0c4c48736d061fc51d06db2c5862f53121c62b6c32ee261ac6872b058cacfe24abd2c450e925eae58e13a36e9ab916332c1b68fb3a0b4344af5222f5752574d0555e9ba450cb6e9844c58a27e95d351a31dbb951baba94359c6dd8c2e45eef4aabacae9bb154d4419705548a958895a845fd53670ad48857e62ad53552db0be469352455ab1628b112b4ba445388f29f7e1a767414db0e2b1d8aa57b4509fb6d262f6b62a4606f6a2cd4a8b6ca88ada7f4527ec75093f2acdb48a0e8618e31d53511ba153233768a4fd8eb1171ad851918a6d251291658a9284ada44142a8a9e9a2aeb7631ba06b4fcfdb65454765d0c508dd58850a24286b6b163b0e56cd)
(br 159
(br 102
(k 7 10 0x54512db0a356c1138dc1963adb6d073726e2d22c76949d6db6a72f22c7756286b2c6c59d89f4354f14648e2e4605fb0a44b114628cd614663ac55a5d449ab523712b6244b149d8e86cb14e106a7b1a862c4ad51d960833154258d142851225cad58b1d872b)
(k 8 14 0x62ab6e3751674d9675b6c213620abb2b5675bbacec9bc8c6d85e90f5936d420c350a624c962c5bacac10c936586dc145ea44197376d8934dab6e21b75bb1a5743095c957a4ad62058acc0e37bbaa4ac3958c3a1b1ca1a8d72434b10cb928ad9152550af424a4954d28ace561b6571b60cb92af6e2959ae86b9488baab6a7cec43a5e6d8c747462dd4979b6c1d356631d872b10aba85bd72db126cb8e8b310e574354d44166a1b2d62162cb5489aacc658a1b2d66b117653aa4a1859ac64a9d5e92b0a15494d48a4edb1665e85ea646d966ad4882cd537d42ac58b45))
(k 7 9 0x15b1619789dbad0c1972358d14a192350da650c154ad54c8d96cd2a26682d30562aa4a8acd961225266e32e86cd91c3421ac5362bd17b5fd23452a22f4449677bb4aa42a28386a9acda183155a5edc420d7a5345e9495cc3523512f7451719b88965b36b6db))))
(br 98
(br 173
(br 141
(k 7 10 0x32d9a32e9a1ecaaaff2343865b060b354ac2ecb941833562cb49b1c2653abd135499456194e4c4a2abb3543c82963474d897af493a5f494fc66a0a978cda2905b4cd596136871972f334a28bb3fb0e56a9)
(br 147
(k 7 12 0x105105599ac9b03befc598b329a933bebc868931dd679797854c360acb1a659882a6c5460ab39fcec13ecb0b8a4562b3a4a1b2309ddd5672b29a2cc58d9434d334d20a5c69b51488a6c14b16685893182a4c5694d0432fab5260bf0569a6c3069baed7a2eb434fd512a2aed360a832d2a286d23849936ad2facd52db)
(k 8 13 0x13621a24d665f0a9498b1d75667765cbc69cec2e24695b3b02369b63a8cbd672b057af4b33592f127354d8b1a0c5ecd6ad618b8cdc244bdb8cbc56a6e2b6635932aac8b8d765f35658a2d8cba8b5da60abb00ad98da60aa94d92f161b4c1566d39d8584b19aa3426a8da2a441221028363d772a2f5725643e8835e841af420eead52862778dbac155b3114758ec335b4aa49a8c30da9f9b8499414fcdc58cd5965848d086979619aa0d4ecd6d86aab38328ac31456d86ad1562b3063acea2166911637118f41aecbc2cca2a66b2152db1456d962b36add6573f)))
(br 168
(br 141
(k 6 10 0x2ec97d8c27c916da4c4194d4b53b5c8449833ba4d0c539060a6a7d734317a17f63aa5aa836d8d52b2a6dcc5669b434d8bd535872b043ebb4d0a2b1988850acaf5534d44866ac582cb)
(k 8 12 0x96ae566415529b0bd2cd7210259ae44749343a0aa94db4c5fc31c9f419368903ba4572b393983525379fb6c23ac7978306932f8782cd5db1cbc86c164e5542465f1d9fb2c274bd53ac648490d3d662eab33042f567210589cee73f658a79973f1615ec85a627eb158c17b319bb4d4310a4895216c96c84a697a915cacdb73b13e4b93f16273b985c94f4db19492e686305632fe485633d97f12dacd3512835d8b12c67b10a2a69a8923a1cd62c1658b11637513f8e89758a1421e6daf5534d618d523a18258da48d6a8a4355824846aaa50a16996b5446cbd7558a9c36d522ea5310b7158b2c6d86d8b76931c58a467e2c44931e5a0d6b1cbe1e504c10c9dc65ad53272f21b7590ae5672b))
(br 163
(k 8 13 0xc16695d97b2c5342a61b050bf2f658b3083b499ad36dc9c2c53602fc3cc759cbd960b3b4985316dcb413ea73987350db613596d0c2f53217c89305627365859e7f0525b2127ea293f9094f176b996b6c93a7e2c582a28c3ac65a2f52d90b2d661219ba7c96a6e9b24248572b319a8284f966bd90b2da73b19a6d86ad9465986670bd4c5862d6b959abc59b0642065e4db7431b65373ec32621935cdc6428e82e64371588c718dc9b6e8636e9ab3968cb2425cd96b309b29a9f2426f59d9c36d06242a692197a141ac309ced6b159a9e7f2b12624c7a22427da649b0490863a4d837f6586da5c36cfca2d3420d42588974fe42c3958136b1b4a24959059a92bae99a96a5c18e930c62dafe9f65b06871b)
(k 7 12 0xa934c654c197b2c97cec14eb332d6214d54d765f2b033ab5624e8535b7712c45685ea0b711b731a6d754554858d24ba9972b60c9c1b62873148d6291a28a1d64b1056cc686a6d7491ace56498a05b658d15521ab2b34c9da5e82962cb60c6c06d4c5a659af6762bcc3b4c17acbbfa7c32d4f5ed542a5aa46824596a93557abb9187903cacd72d51820ea5d58d746ac34588c3ac449c48972ecb36aaf65721))))
(br 93
(br 173
(k 8 12 0xae905c6cc4a10a2d6505508b358a741394dd42db4188327d669109fa4f316d8db95905256db5094e2c50565aa4c293a282799c8b3087cac0be8b959234ae4f4559a75620b4cfdb73115130a5436e6291a9c8d9261c53169a6c6d8db21a4ae9a51a890509320d4556b6e622765f58acd52d511b9a899166b1ae8b321ad529a8da8841848a341d66a6d59b6e72b90956189ad654e4fcaaa633501aaf6b282b4cac9352932758c8d96254b14d429c4e8d69f4a82fda60a2449f58cfc1634993c8cbaa1e27c87ae5274a86f1229f58cad66c1)
(br 168
(k 8 12 0x16305897a4fb068e60c475ce7ecb06da8d37538c1090cc5522632160af5962429fa7c2357247149ba85cb551a3554d1464685148d857b731aa2c53a14e48572d546832a3db2c857b4f59cec3c8916d844a0d8e11259c95621b690a0d520954965a43d3ab3121243592d2534c331419212424a9ec2569a36caa20cd28d2c566a96a8495866b1ab0d2ce4e61a58c46b0cf74d1b69088d3570648446b1d873f1222453e12a245b74d4696225abd96c5492a58c3c8691b216aacd7212109f42a5566d50b4d64de242226b369c6af4618956588b1bc9d97a9f59ac5832b)
(k 8 12 0x65cfc5ec842d2bd908bd65b0436ece65d8c12160a6490af596d312127e93927a28bd9097ca28bd30642a7b992112d90dae9e4b56b121d1ce496ad6306720928a2c65a2933f27e4699f5ed842f58325908f40c2996a84c97cd98e4d360a2eceb312a6d89aaaac109360e2d971b0a6cfe8a1ab3f24e12ba15eb06421b745484908a1a68db1aa4857a5f9fe0d061692fcfd21242a686390d9097e7eb917a2e52ac1619210be96860b5643850c190e4c538b1ae9711aa8b506cf3f12d19396d9d2a2d33f0a19fd152d6dd344b49fa4465d156228b3f4b5b60fabd27e172c8e4e5ad512d6a97a93972c190dad672b)))
(br 88
(br 163
(k 8 15 0x2f4a0acd562cd370f25e4beba4be6a2ccc725f49939351664be6a9d96b2c31d3fb9935a194926ac1ab33f11a304915ec85673b064ec292d167e27f731960aeb0a457ab39d849936892a2b30d559cb686db0c19384dcfdb626260c853f658cb36c7f306658434c5b727a187f31d8705f63cfc5cd679f8a8b0e5c73e4b983694c53fb5826ecf3f92c858616c5e98b60a44183c2a46a2a2c942e35dc1d0c5c52235541a296d2e263d765e5c45c523515164b3f0b96a8db49e863568a63cb4122bd9facaae8c11aab91826ad24b8b2ed60fa46a5b852beb3cfd9392c85672b0c156c5548fc997f27f8bc1b2d261ba09d3057b6947cacbf8be116c108b60966aa304dd47b2d860c7b4aac17a29b055636d0f61a3c9b1ba306c72b32b60b2e871b)
(br 149
(k 8 12 0x49cd617b6953aac66b6c60a6215c7f2c8c147b2c0a6c165d8c10db61fcbd94912b97399ad5624e979fc60d565657a4fc3fb76e24365d0c389821830f486ca4fcddb884c61e49446dd6436519a4b9bb71af9b11bb710fe751bb9718f5ba0983306b8944c5b2e16706adaac6693a375b13889d928712549d4846b60af6b2c32ea242756a95f4bc2f5aa96dacafad77324e13b712aef743131af9279d86ed064a5d487d6687ab358972b34531c494eb2113bbaabf0f1aaa18d5baabe0dda1c3d3f978dd4942da7c6ea4a376870fac9ac92925242d53a8bd4895f06564549825b31c49575b8a440b6d55d677270d5bac3eb6123250a2a436b96b545665a2b33f1759dc3dbac10771136960af54eb3)
(k 7 14 0x9197d54245672709b8790f059e2e1ec705e8b3376e30f97d2406375f8b92aea91b8ab33f6589f0b8ac72f93a45b7432b64be1e28c5ce1eb390975307559f8cd0b2d857a9109766a7db73b09fab6935389da7f732ca4fa1e9321ec365898a1f590b2aeb6fa4cee871b)))
(k 7 12 0xc121ebd58c5497a18490a0b6960acc436c62f6122b3cfd8e5e2e4139c69b48ebd0ad66a4c5eace7e4dca697b6717ab39db6c5a5822b2c16584fd724fd7adb41897b04431594bd82852b25ee5edd17225582172dbc9cb41826b6a81d57297b550b2159cac0d5aaae4bd958c132c60997834985e8636dd9ec71b))))))
(br 135
(br 149
(br 154
(k 8 13 0x34cc143f1c9c9832f2b29786668a9d58841a5418b67a2b4c5feb33b2faa2b0d82cf0b5a9ec32b8a6da539166535a74509b6791a183456a90e6d172c5b39694b4b3ac74502c6c7454b7425709d5c8989e4875482f972ab29ab312ad3609b45144ad8f1e2a52d306d683ac8469634d0a2dfcc7d3742275594189509d41d6686ab0cf2755612ac13a8ab5eb4c508bd608c758b0d9b1f29e2fb4353c63e86b5d1434d9e2362d71bb6d54d3d3c684d0e0593b2d1582872aaae94f9691b5ae8ab1b38d50aacb56960c6c17b7359d8231f6359e8613ac118f60a1c6e8cb60ac6d745ac8bd13ecf182cb16229cc7da58220d9eab0cf508dd588950d3a2a36bd60b0d9b33)
(br 160
(br 88
(k 7 11 0x133546fa5477e39067d4687712ba8f8cf306a21829d2d66f99aec2eb1f0af51a182929f256b215ac140dd46099a1832714e5e92c812a8c133c951cdae66ab19a336623344593665a759e2fe8f0c7ba88fa3efe1ad9e9532d82c32a2a28a8a14c5ae812ac5b1eeaa2b055a244a8a8ac15e84aa9333095bad1456d735d286ba975496be12b7599d453ab3)
(k 8 13 0x15137939243518fc3430b672dd598fd145d8bbacb1c2875167a66638a6b0ca699ed3242b38fae48fafa19e6f04aa76ce5b99facc7e8a274cf63b044ce3e04195c4b63d659e18a8517a5bc7da62dca290d90d65662a2852a25d8cf6992159c7d721734333c66ab3330de267854289da563ed312a629598facc5b8debb60b540b3d470a9d4356619f2118e5663e9d5e8a730d8a4cc50e431f28a4be735b0c5545225d55190b3d7247c5152a266c7bea7419ec7be91f4bc9c93347eeb4316b57eea186cf16561a1e8b59d6ab428a77ac8c332d9e2cf452b25659390db63ebd60a04b3a8632d8a515363056325eb30b9314cfa2b4eb639e6f0cd4a8cdaea16661aa29b7560a5434d6ecd2865545e99ac1d084ed82d30daa1acf27212d65fe862eb2128ac1d0a621a745add663e99))
(br 151
(k 8 12 0x236cb14e730ab65d0c2ac9b3f8c135b0c597163169d9af062c77dad8baabed553acc4c57a07353acdaa1965c8bb7d236b7a687752425cae5f4fecb14d8d86092c58acdaaa7b286ab2a5cb4c8685ca6c66ea33bbeaceb6c5166204599649b69869b0490ac46a921ac921be974526429ca06ca354692f622c5ca449d5989d61ac45e9ab6b13a9282cf169db297d5e817c4b4eacdaa811a61aa792be9d598be8c3167afc5dee8759a8b3c9c819d63510b358af3590b12f6faab0eec79d8b130430d62c70bd50c369b15)
(br 157
(br 172
(k 8 15 0x2637d516fed30a93057a4844ab04b76a8bad0c1778ba1ac757173398c1b2c3b96e2f85f399a11bc86bba18bb0c147e0d877f17fb19a72b77d2fb73bad7d63510bedd6a228658b045985fa1d46ae3045dd4413ab132ea2c328ab297a635aad3bfb3caba9e19ab13044c97f55c59d3d629dbe861966b1638c358c23c47a658262d6234c6357b6550dfe8b15013391b9d145991363a685c8bb6edccc5af2b5a2466afa30ab36edeeea544d3afa2e4ddc5dd69e5d443d0c514e6304895ee86ab165a182c6a37d0bd2676345b9ac6c3095668955c8c59337d12b455e88f0cf56d2aa76ab4eff1f)
(k 8 13 0x8fb068a990b340860c7d6ed511547d7a34c6a91f5e976d6454262d36a869986c1a6c7d6ecd2a231cb5d16ca47d1533a2cc8f2058351be8102d32cd9e5dd44a894fb2c7dab211515143057b210abb068b75b287335e1ad36c3316a694da28952e58e29d1f2a28ff5daab35b85391f558cb2dd76731515c832efebad44bfd968ac3b5840aac1f4b75d8b926ca732ec67317f8f8bdd44cf659872eac1dfcb75dd0c55d9e2eccf18babc84338d5a5687750ba97e86a784b9828fbfe0ea228add06b1828fc5a629519ecb8a845b7462d2e8f1729b2e2db932116ddba97e3ec3187c186785bdc58b83a694557d21ab94907dc3d9430d726395118a85408abe1cdf7123ea88ba47c6333d02d5baacefab1))
(k 7 11 0x1665db546a8a6acc9b30d9e5d8bb43d9c1976b35666cd0cb0cb60d0d7a182990bf8ee8760af42f50e6f5d8a88cd50850d8ec360af44d93361a659f590514c7435d8add34a88d52a49da2d95665c4a2d94b894559ca29ba5153b75b2e85025443546a90d573326673b5807330f2f4399e2c60ab658c65dacb5ac63072f75998c32cc9d1694eaf459aea5ae66c1a8d16b2b1)))))
(br 161
(br 143
(k 7 12 0xa3ac45cc74a69665da36bd2ea19a74d067296c342786331d86142cf12ac16991b0c797d8659ae4dd50430d563057625cc18daf43071e18277bf96927572d3accd41777d5eab26a95d16669ae46699f7fa08c11669b1735dad6c30c3609bb1b9a8d50d546df4dd2b345236b08dda7cd67721)
(br 153
(k 8 14 0x45d62ab18e2ba286cec35e9592bf679ac6c8e91b2b2bb5e85ed652f17b41a491b0cf0bb46f02a2b071f591572f9a8bdb0c24eea3263be3c39e5eb2bb8ba0c4be4e25f273584d5aa9d26a5e9729505f49d820bf274e99f2f2b6ae893b172fa49a124d598b8bdcbd679aac55628e8be0cae95da39599ad3cc794745f0652517ace2d76b315612a8ea8383151316b1a3a835934a36cbd7a2b25d58266e3c5e95dacd1c19eb31afbeaf6f60549665f55dee4e2ac59a640ef65a8af7172fa4836d755f32f6b19a23ac197866dd4c78c1acf2e9d39e2cb989719eabbdb16183410bdcbe3aa0df45eb063744eac2c5b06f759cb859d64470a2a774a5fc782ebcb478e6bec32820c5d95638fba817d568105f55dacb099a4754160a4e5f278b858b74c123631f6ba2d641620e5837d2f76161836b04ddb1cbe6acb)
(br 103
(k 8 13 0x13cf305ca549ec3121102c760aac2d78b278ee564182952f68f2161aec0e6b930d563cd761ba7319c27476378b78ecb7827ae68ebb39833dbf5e47090e1cb92af652b290d1ce65f2922debb5c9de76b30e64e8a3c8572798a0b1d2d139a0a744ed94485621e463aec90811e5e954eded735161859b144850256c9aa424726b674a967484cdad70d3b96717c7759ae5a69b0b34858a2b297a757a514559e46e95a146810ce73a29569113e39a2e9a8acadf5d5157a9d588a0a1b752a3590e60b139acd171668b84ac5c58af6f69da88b396cbc5ea76a0896a6c96cee6aa3846ac448af6a3215c8a2a5f351622c461a56b224cbdd465f1709f5ec8582cb)
(br 98
(k 8 11 0x5da6c26e5ebfa0c4bc97a69821acbb59ae48ed249da2ec193b0ba60d06422f5413045763b312e34d97b2c2ed364189ad9c69cbe92305830a6aa6a227424d62c760cbd97651764863617721a78bb2431b2f8bb2cc485062cf4d4d92159985721372f186485062d296d35364bd2159986920c6a921a9aa7c58b1d83097598b958496c34bf2f04b567875890d30682237b34c66b2165d1c699e646c9921a40d048dac53634cf359831e4f1760c4345ca7e8224d62cd0b8ae48bd8459c34be136830de40acc31d62933bcbd975b)
(br 93
(k 8 13 0x535313745ea362b31d2fa0c2c6ea17b3b506422426ea349d982bd13b90a2eb1acb2c3b96246879262414753e17a469dc65a769f259753a52163cc5a775937926b3139a09278b8baab3179dd6c29e9fac821a7e4231d310a1638618c64718f4fc984c97ac318cc72fc85060c66397c18663a2572245bb674d8398731625449b909d3c723ace6f0c1ac8730a49bea24d927cb91c0978ba8d3e42b3a7c2433b3997d6747)
(k 8 12 0x2421032131e765653b8b9362ac9359b0c18217dbdb04ddb28b3376e32fa486edc4214245bb75b8983accec5ed0642304a6ae5612af458bb2c1bb7b0ab46c60dee429514962d564d5218d892c6ecebd31d861ba4a952c34d85254155a764eec207a2f68321c5b0d6662c93a5ebd13e63ab22cc5e966b097e5f4913e4b65f35236669835e8b4dc65a3051b1a8bd09298dbb1b34849b1c46c869f17263867a78be4ec3360d1eb3c3c859747))))))
(br 153
(br 154
(k 8 11 0xcf2ee6eaa44799eb11696459a2ab69516b230e5ec100f68b61ac9390c161b2e5eb3182236872accf698354bd43b057635497df4505821729d67d844e68258756ab0733daed67671596595f32c5d92dac8f566102539595de04668cda2866acfa7336c081eacf275996d8467d9b396095d4e403d59aeebe4b677616ed3c09db9d868a304b3a785847760b4cb1aab1b66859b56ab161d3aecd3aab1b2ab6bb384ee8a2accf96d845585ed153b60c6eb31f)
(br 139
(k 7 10 0x544a8df4bad642757523c60831a056297c58ace2d776712d306b22fad5566ea504a8d8c32f7da8c9cd7cee5f5b25eac8c10c158d94306eb59a497d5d4d08a38ed86a228b592b361292565637515197acb27175bb95912f31531d99dedf3bad9751625d52d97a0447582668a4dcd5b97df42c4e76b0b1ba84ea642cf06b19688e97a4b16697cec1eee6c360d6716cb)
(k 8 12 0x6b2ee831f0c18e8956aab633c1275f8ed3d7624ab10e69284b4b89d2c4bed555acc32d721974723ead99741588598515d996b98e95113116bbbae6a31d2ce1565dd9cb3977a8dae3e3341bd732f5f4a89a76badd042c4aaecc950b8cd166b1478bb16f62d563169d5dacece6456334d51a7d1d7b5d0c6d8545bead6048a75677dba89d1677353c59d9e8e32c59ea262d82b397860b345899a53c2cd6367b2d1cc8aa22a213b8b60acc0c540d6d52c2b2efb2f5e96111533d82bd2ba1838b5862a53ac446ece17a63d55961632d316c159cbc668a751453eeab328a8aaf582115c5aaacb0317b1b7c56eab358ceeb205d53a9960acc97af417d67ded151762c4b955b05676709798abd6592f59d6e8349)))
(br 141
(k 8 12 0x13126c9097b5129a798d34d886cb4398a64dcd6c7470c5a696229a58cb469cbcbd28e12db1d1e5f0d53d6c9aa4229b7397858afa186b190ceea210253526c5ad8bd08f618c36eac45e8c5a4a1b5ba3b2c09bb1987672b255469d9dab211ab0d1d2356433918634c26d8ab1b38dd1565eb0431cc24ad359a34c6997ac390cd68e28ac318669b34a29a1b4d64b2961a38d50374af7db6869ae769342c14c6cabda88306f6d3acc86771f)
(br 157
(br 154
(k 6 10 0x5198b652ca0c5b0c868e564ac9454858b652c2a299166860a8b39586434765dcc5bd7a18669b34b7ac321a3d3c909464856629abe991b0da5390c3dcf6e5cc6b6398b45618bdb349c8c5b0c85a71f)
(k 8 13 0xd303368ed347d3cb188aac54662ca395197ab35525ec55e858d5466b1552cb2ea97a9e535754e4be9a72fad9655d42de732f566e6b305cab35b5984c5825fedecf3062e5462c6e75108b5882058b2fbe96f6ceb20d6acacc2cd72bb33d475b65c5c515598a975a88dd272bda39155045d99e0de9962af46ea2a67867ebc51f268f6185d8bd67df4988cfc9957c1d6464d1f4759ac44551e2a3a3988c6af5a77f11533416f47c56b2dd588b5d44a395158a8a63d942b36f4798f155edcd962d65baf496851dacc1d6437706c35882eab31cd64b75dd442f6cb471660b358d64abb78baac58f15a78acdd46397b5122c0b763dcea2a30d52636f0d51beeb73aca8eb3166a08dd5897ac33cc17b66d65326a83168111773a8ab37f5eb4e3f21))
(k 0 0 0x0))))))
(br 130
(br 141
(br 96
(br 144
(k 8 13 0x19ac50cd6292f2eeaccfe3e156a70c38fdb4afb2e675515f19b5599ce4aaab25643ad566647caccceba47c4a8b79dd45ba4dcacd0c6583badc224df599bd445449bd949b8739fa26b29a89514277266a79dc7d7abb0dd5d85f1cd96069ddcbd2ee6b53d9d1f193c5a774302ee6669a9ece34e3e34c5d996bda1e549630693068f06cb3182f676cb4fd0c2769f658cd53b4efe564acaee6d26a58b745d99634e3e12a44aecb132b51a1af6d347)
(br 154
(k 8 14 0x57cb39d391067d0e6db497fa2e84bd887b484b196874f98ec50bd1c89327c9d13e5ee84a22ceadb4cf353809dd0944814fe358a2d3631234358d1c2ac79b1c2c4e695272559692fd7679a9ece3cd39087639965dc8753e86b66e5851a64f89d5ee84a386592a9d5e8cb145afab38f4ff0687330bb3cd0e274275767991f2207541aaef61b42c745b398d9f89d41da45686d15b450de1e687d3de42b48f8d3a8ad588bb4e9dcac98d2c6d23cc374e6bba29852a266bb0ee22ed283176b15e8bf2b412d3a832c656b0d8f1f)
(k 8 12 0x1dc999e6bf0ad999871f26ea18accdc912c6a218d3732c65ac4a7a3850e8eb38a7ca92c29ecf6912fbead62d2bbac9de662ce3bccc5bd141dea32f176798bb5de6f5917f9ba4f478f86d37432ed232cee9d11e3cd7e51d3365ac427cb165b1449c175264ed8c566c6c341c7d8f5d18a28e56aa63e08125a771f1770f55b62a7d4e15541ccc2255b1f6191f16b8f9b447da61a71fc8d1437847c886ad6513330266c33bd666e2dd471424ad663e2d33353af42673b53a7d773f)))
(br 110
(k 7 11 0x3993a57456d14bb5e83c87348aec17b25449974790ac42f6862fe7217eb11122c489319271f488a38c743143a3ac71f41858d1c50d0656ca53648499a724cc9d41a3c107634e49e26b2931d0d9611b4928a63cfc9f849999493f91f6394428f39b891231cbd065b8946a2910a1b2e9a137496aac44e66630aa291339a384689dae25142dd4d5a8c8576a9)
(br 159
(br 88
(k 5 8 0x22414c4b19a63090a7d9a9344866c84e69b08956976c3)
(k 8 13 0x51427486a9d9a0adce61a9b6286db14bdc0a444e9396291f10ec5a459b6114e434a391b8d5d859e8e8fa9d9a176a72257a2cf4728e2eeb229d59aac7d8b2108d90863c7d3629c4eb0c2451236cdabb5e85344364e6d9a52948d4420d8e57d23391161472f836b2489b14e4da5e951176a3d661b216291f106a723e56c49cdc8362a6c9c97f2255ac366a842f84da4d8e11f2fab4a6944c721b215d85fa74a88c39b836ab506890bb20db6a75e8832fcb89712e25168f5b4d97f292a227490a26aa24c4db4e8f1f2ce2b63e24d3609156d9d1f69a9d9a126c74cc53449dd6d25fca6d1eba0934da4f5b9c831e728123e4da6702912ea272936389cdec49b1d33c0a8407b34a4486947a689b569452629cc70bedec8956c7db65d49108956ccc2b536c740d449a8aaa659a5457586c858aa9))
(br 166
(k 6 10 0x139063c7c2b5b60fe639461abba8962a911a26a63d1d6236cc78fb345086d86986d4522142db162c76695d093369a48fa649ca84244c766ac4ae8c7175bdab5b615da3cdc31cd33986d4552c5)
(k 8 13 0x1473cc9c8d336e8e36cd73314754b2c6d8c30dbc1dfc9bb397118b3921b5109b20d8b21a3d0c86869cee4231454b366b1f1e634c6dccd8a314a96585e82f55b470d3ac8835ec858aa9136b1a18275064a94ebd0439268329d52c58f8d52f4576422c57acb02a5b727a38a3c86771f090b1438a42094ef47aada8af5522a45ec85634344da42c59a545595fd335a58a32c14f39a387797d757a13940b1462a6c99c7d8e18b49034c9b54b1a812658b39869395c4e918630efea10c3bd93eb19a961102bd3a4a389caf4cd9a86d24462ded4586a84a2a6a4a426e92c5c8881574a2c3426d0349c08a3b1c9ccd494d26e20c566abac713997d250da8aa4f65a55d162cd2e2a896224a9cdc551aeaf4334e9b895fa8c35135b)))))
(br 147
(br 121
(k 0 0 0x0)
(br 153
(br 144
(k 6 10 0x147151a3acd1f15d18f6589f6ed468f430cbaa8cb06eac582b3a3e2cba832f17472eabba881264fe2e8e9cb2d82c70a1d1d7614fb2ace4a182b1182bb6eb54b59b6574abd946dd7d7737)
(k 8 13 0x605225099144d6c2f68ab30b3b59250b358b068e2b76ba297b9b84c89d5089d48e055112fb1aaa53ca88a8b755743a3b06fa515376d89cd4459a84b12b611dbea8e9d5585489d0bea9bea05470a3ab6553da829365b058f5d18a1b75f5ad575d8a8aaca8cec5d68a34f6b2b6a2546c657c608cbd46fb2f28a2f58230662056df732aee9ea36baad6d6609da28a298ea9a8ab4306a31d1414e9625d45aeb75154855d6ba8df40bd1c8c710e9d40d46fa042df72f6ba2d6c09d429636ba2e2d835565866a4c32eaa98dac5499a32d822aac11521965ee645eee4555968160d453b7d0b4b042776a13f7dadd4566d52ca56ea2262cbdad765a460aa35baad168717))
(br 157
(k 7 12 0x2248facc2cd8a19632e875116628cb3b59b75b5dc5c15154b15a6060b54639bcbf470c6b15a65153924ab59bc4e4bf4736d775b5980b5e9c8e354c79caceb6bb5f8b32a25ed6b2eab5e8d662cc5868a2d6b0af6a273b9ac6bb28a28ab36085de4494a2552d38fcfc0c15993ebda38585974762a3e47c152d528ac15e8a1dfc58aff6b286b76ed44588b34fd1a0d69532c255aab35e86a98eb36ed1d7721)
(br 161
(k 8 13 0xadd8494ac33f23f21024526c55d890aed2a2ec9f1768fcfefe2525984db14bb98c345f5632d37194cfeb6a90b3488a6aee7e17abb90b04ad8c12e8cf4085887f60df45898361a38c519b31051ed2126a394481c6b1662a9868b4a8ac12bac509d62832a4d775b0206fb575158251563518b8cf27c49aec5456213eb1be85eb042cc9f5eac6c286d1e42cb17e48576166bb5e90d22456c7d9a26e869669121acd0d3a3c858a27e31b634fd5b44b349097a2b59b1f0f22cc8348aec2ec9b10d48d6cbe121334da2ecad48a4e6e334911e506c55082eb7198b345e89b66a24156bd44c7c2b5062cdaabb090b4d362d25fad9510494897198da65226c19c4897d3665a4c0db71bd8368dc5148a42839bb1552db)
(k 7 11 0x2f421a9162ce42dd8ab093f18b0d98b34b085f098b1f26836285daf68a2cc17d224dd06c59c893126c512651c7d9aa10515554db3526056a7d3665912cdba8ad112bd1364c55acd8f84dd5a83166d55d89fab45a67f751361b566d5122b1850dec273634da4527371399f8a8d35393d856a7ca69eec61067b13966a9a6d49b1d8aa9)))))
(br 143
(br 153
(br 121
(k 0 0 0x0)
(br 181
(k 7 10 0xa8cfcb3aac2b454c767f372a25e8aad749fd453a2f4c50ea9d942c1b784b2da2771d9fd45216aacc4fd9a0a32cd52d5a886ad46aa5463adb0b1ae8349633fa88a0d742abc13b93f27f8b4eed2c1b785a57ac15591713fc6c843067e8e93fb1d766e11a31b3f51aa4476a25462ec126e6ec85aabb)
(k 8 12 0x15155460aa2aa9ac5571e909550c128ab1d0d8e6a63d77062d7a89aca6ac38baac9f854d6565a8aaa8eb6c65ec621ef61459aab33f2b337cd826a1cd26c1daa54304bd61b16b1b74a28bdd66a35bc7aec58d8e2a36316631d8755ad8a8df67658d5568446921d0a4c2b74fae8adc5d21a8df4b195baacd5572f27ebd917558beacd222ccdb0b3ac9560a99fd66b683aa8db0b360e642773f2b69dc5d666da046a9028b85992e7618b31112628892cdab5114eacd55b6a95684fcc76aaa459a7655b063a166274d554df4556822a4d52ba5455317486ca930c1ae8c19087b1133f3541ecd3b2912932b645d21b28d544814f516acfef64b54d646382b48da8a42a96ab6d7775)))
(br 144
(k 7 11 0xab2d6bb0bb4a89bbfb4c176d517a5dcde7edb142a196614f61136152cd53dfda61f42cc996aa345995198856454d45ab7f0c748d867e5144ae2c45a8a99166539b582bd044b06b228ac11838b08d1955375a8b75773b)
(k 8 13 0x1aacd15a31d7aa2849b3224e6aad66a84c69aa264bd912ad0c7a8917a2b56fe23431ca3a8ab4252a72255acd083638c7b4b16eaa90549c4a1c6961153292a30db485661b5b21abba297f0c14a9865fc60a5736bb1366189b1af362b371c1d6da60bd94a8a66a845a6e253c2f4d5bf8919ba26a2a96dd0c33466a25462a5665145455260c7444824da4a34e85d2c58ead6189d2f4cd0408c5102d5c6ab51d5357fa8aa44b96e15a972dcee28aa9538d514f7513b6159b05a626258b1cb485671a6d6ab04588b14889112ad56089d16629cb714edb51b54bab1d53511ba36ac228cd3bf86ea8c54b4c8e2c4589329d1615ea4434ed2256fec139d15773b)))
(br 139
(br 153
(br 93
(k 8 11 0x13b5ac2c69224dba0eeb284739d14524ded5b5d9c28add4e956264c16a855acb3b09d60a1eb6bf0516aa9d60860dbe762d639b0454b1c28b791275560a7716cb162608c12c68e9befa315b6142c1ac8771cc634c24686f41abcc58ee12637cfd0763b5cdc6241beb2bd2658218224d13972fd5616699162dd31a0914eda6b66e8730ca5eb1a8765b068a0bed244e91add598a9419bcdb6a9af0ee4b02b526c13bb0c57d06af0c19f83755bdbd94735f849baec13bd8e6f43)
(k 8 13 0x1310c5988b313762b6c314ce55d3acba8aa4199d0a768a24c2456681a8ac44ecb497a08f5b48aad663834554421e8a93137516878319ebd062df573a8a875765b045593718246aad0623c66b142fd8a916d95d16960dd4a8945526eb67141aeaa25653b5244e96345bad6c04492d22c111ab10c12f491b491a9d55d0d676315b36d7e0cfb3db44e8d52b49158953491223035d5453a0eec55496718b955a5835b598a0a742759a4c58aa92a24eac4d3afab79456553b13aa2b0eb60cc97b6b4385edaf1e21ebf45a189d09d2b4937d13ecd156a0867dae8a754ef16c165d545753104eb2d8a6ad45521519d8dd55accb995119f57a1833e87572d24999f8b5598e2bb439bb2d831d))
(k 6 9 0x18b7b26e26f7b49aec5ee6e17b7b4e8bb3161b5b027c4fecca8a8a4759aeeb73b1372cc2cd52d5ad8cd0c754d458adb137629620c1acaf57616603bb066ebda8aee7721))
(k 0 0 0x0)))))
(br 134
(br 92
(br 145
(k 7 10 0x5c58a5dd6cae94da2d1c5f8a3b2236d436966ca4518a3336d22eb4d0618fd668a18b1f0cdb4ca7221453366b1f17eac89166ca7022445ad46abc749599651b341977fa3895d654d8fd16833f0a16295d1b6c8d168f1b0bb379772565d66e6f13737b3eca10a46eeedb196cf1b63784cd657142b14085d0abc5f50b594c83aa646f132856aaee8f21)
(br 141
(k 7 12 0x139509235b3dc4e69b1f0c19868a56d69b884b9375fc95d0cbf6917661cfe42244b1ae2508911234512285a8a369a36cc319612a9d61a5c535b661a257a29d1f039a9d565d8ada9b2b2433f4d91f15144cdec683112628895dd0dab472e20eb4d2e2acd6d76645816286129a535a7911959fe043a93a25c9d96dc63f35)
(br 149
(k 8 13 0x15119a2b6a6e1db61222f4d5a6b6c9a8d3adb3682059ebe9f7b19bb8aaaa0d6c1e58e2e2c548d365e51cb8cd65a034f4359a7b3c545aa64d9e4b6d3472866a9512f635726d367d064250d4714343a426f13633521c794f252566838f31929cdb4c5055128295aca42b328a6382eb1eb22b351282c75152a90b0e7f1f0236a34d29ac56d8cb354a18a8b142469abb59b6c4c94317133cbba8acdab21a38a699e2467f512d2a6b6e3b2728a10ab308559d1e420acb2e7e32ca292259642c559a668254465cfe5209965cfca0ace3af7)
(k 8 13 0x45c2a3932a2b3968d551c48d34b8cd41ecb36295144d06731f1222f6b19a6c52ecf64e46994d4a5077113794d4512354136c547d234d4a567270a8b0e529f8994a65e252f7094d66a26742ef5994d45973f8b85d6a31d13626cbbc18b355ca47b966678f7b58bd12159a468e3dccf40b2c151c1b7f290d32f9ee0ea9194a6c336524a6b6a6a0d1210a21407cbe9b48b14f71ca909a648aed66db9388e8ab2ef5e4f13f5092db8a43832f49c8b333e43411465b851a258660c51906c3358c78cd486fa752f620f0623abd92f36cf19e4767ec34d8909d57614190dec24512b355b4c49c55683395345468e49e5369448506725064289047dc5221a6850b987cbe914db142664ebb59b6e3f43))))
(br 116
(k 0 0 0x0)
(br 84
(br 145
(k 8 12 0x49d5923ebf1465fd140becb5dc84061598bebb4a94613f59853a64bd57aee42d517a4d52b8f8a3126cb0a36582b54f91197614888b4ad433f94b3447e9a9a969949455095908b41977915fc336d3291662fd7665d1ec256ccb47426248a6576bf142266eacd9385dafd2f12f336c75b12f564bdb0d1e3628769177610ae99b954c83ce357b5913e0be8b1e5762a848a2c32c81a3d857a2cc4dcbebb6ad9642c5)
(k 8 13 0x3143dcca9b112bb9fc5c2cc9e334ca242bb5ec7c06ab35265597658d55adca64e4a4a6a529b2422f736bb0bdbd966ab8fb4c1615667f2f949510ad66ca405fbecfe52f78b94d474204931023352651989672993b2ca88c5938791868705db1ea290b54544f2106c34382f6b34790b149497a5b8bd4484b226b64a67ecd8f8157518e8379036394b2def2b040a9b39ad9ee2734d8f85389762c854d1961124bd8d0625e86484cd32cbf61af44853618a9b2ed061364a99b5111f9fc8526d5a3828b595eaec2ad9a2b297a0c50a5d7b1f01459f9eec2989a4438cd49944ea5a45fd157a1b52d17fb397f4540b166b1b))
(br 80
(br 106
(k 7 9 0x46ccf05ed6db636d8e36d471f28e8f85067e2fe7967c7e562869fd1e364ac459554aecacf12b4594e236c56dd1e47212364acad94723678ad0cfa392ba0d4436d5a5ea263e15a8b34c15e56d6db691c9e52cd)
(br 94
(k 8 15 0x1a6b795128a446b682790a3c7cb34899b2719a2ec32b5b2ef85a0a6b392a297a83218f92f1120bb59a43510cd94b4d22242b323e20ccd94a24f2db93d0c56545334686ce19fa88c5544f2db0a8e16dacda084edc65f390791877fac99a0f73997c548aa724558930e9fa668e0d3c9b3cb6cfe83218f8cd1065fe4205da0e8659d45b74793cac6192951826561b4ca64e314cd2c228c1c6ff59d8a768a18b651126358a29f0e4ae7f47908959068b2fc12ba388fdfe7f59a28971068b90b0c668a2a422bc593762b4c2ceb6244833d867a0d16a309d28cb0961a09e6b2132b09e642bb8ac8c8f92734cc38a8c518a97a8a5dcc34bc7e6a14d9bc56461071506396e8344848a0d8a58d4edb14e2352741aec6399a5a431d07b14eb0e8f1b)
(br 102
(k 6 11 0x95917231871502fb5156d6db691c9c95921121d5984e58d91b9792b8b80c28353b14a2867d1e42c328e460c54e6b6db18b2b2428ac8e8230c15b69ada47274565299)
(k 8 15 0x13f8f9474fd7e8d88d8932de3e24d7edb132bba18c359c215867747c6da6a949154ca6c24db636d6e1456da65761d48130c47d2756b6c9ac6d365fad921535354a45d9276d84f98e5656edb242c328636d1a4caee574f11631db629a91b6d6e1b68d0fe90a65771f23e1eebb1ca4886397c435b88d0be995db6e8630c505eebb0864b8735b88d0de3fa6576db95dfc133153c88d94d95c5539978a0aedee49c72d149ace5b75b419172466de85b10dba8a4491a5f150ad69945485b7411b18d94d6c5b7351238aca4a692116e856d92128a51e4285618e51b6396e2491fc1848d2164648e83215da666e1ef6326b1b17e90c8c3d89bc6ec61231b498a3a832191b6c4d4ea2474140b4d4ec5))))
(br 98
(br 141
(k 6 9 0x27331098ce69a9127f2104dd746dd169a5642fe4e25e618ad36c216e184855dd64bba5c23e9b24cc3accfe43471451914892f8ad34a294530d66c29880e69facd1e4323)
(k 8 12 0x98a824c4934511fa0a62499867f1365b94e2dcca4e5154a4922b4a74989cc7c58cce0a2652aa525ec9d6691282979458b8b326c44aee3e4bc484a29235b59c7d17091ad848adcbb2f921448c5a44a280f97d235b0b8a6c5ed85234959c9db6131569215e8f71ca394bf2f485672702f9669193a8b1765d0c9c81b667a6c5539489279886263f3927e2ecb37bd168229c59bdc6a8a7196f7acd1c2cd4e196b37bd06432b048b2e5e17548d368a6691d122a089dacd14cd9f92f14994975a6a443c92f0cb9fd64c204197d345f9b72948d842b4cd2885d959ab96cb19fcf22cc6d9669f195ac8fead308bf2fe7933523418a85f30e599e432d760c395a0c1cf57375b89594f2c3aba3a0d668b079b0957616820cb95c5430e5747accfe4323))
(br 102
(k 8 12 0x12f45c224a315e5a49156a4e5327065673418ac7c505ee56529485418f826e632747cf76d898c9cf765d0c319065e8a0d648f99f4322a7316e835591522ab19cc7ba0c98d0db628a90c7d872b1598a971242d50c2b08a790d668f1b13f5387b12241a2d7e2c2a0c548aab48d858ec297d6d1f283378aa9db60ea41a2c47d153a9069522a4565222b45a0ab58658c55549b8830d8521ac81d6fe67f2aad0adbf8ad30ddc488ad3094761a0c542453a1354113a919f89d09b610bfd5eee136c3418aca59723)
(k 8 13 0x455972f25a1972fb0a0467ad2122dead249f26244555a6facbb0a572900bb91d1f1b651470bb2b2cb67c8f1a4d90859996bb48961024d66474125651e37394e85daccc3c7c2cdb60b3a3c863f2b10236d221b727b08206c2989fc65a465f1b25eb886ddfe822489f86b28d16831169f90941282495a53a28e832b425e32e7f8dac9c4bd8cfab947412ca161cacfeb259451ec37d10865c9ca4d9497895b3ca3aee7f59c6c84f208b0b2cb5fa74bb48c8e2abd06da091f2528fa2ebb098aee8f2b0bba3c6e5a48c95a361441cc5f1ff2a610a708b2f984aa9d72a6d14e8591aec106bb0da1b4ea53d2b30ace46cf0a3aee568dc7e42d5)))))))
(br 138
(br 88
(br 145
(br 144
(k 7 12 0x1275e8b8a2e9eb313f6dafc2e2aad3e8217fa7a7e7613b65dfe8e18bc3b2d33b0a3cab82ff2b6673a28f8db09545988f5e9495fcfac1b285feaf2b2573fac85ad975515511627d828f65dfe83452bab0809e7d284e61b6b0d1d2b47af6ca19adb11ecb2ec5feca17b7faed1e82264cd2aedd2eb5d0b5d3d1e2de9fd3f3a27e53d969162d86e337)
(br 149
(k 8 12 0xcbacd5c65d1c29eb3aeaaa554fa91091b88bad5eca0fe8f5ec30f1615b756358b71a4847b2c0fa95619fc4fdb623d9691a6cdc5667e29f3730f47b48bd0cb30dc46591659a923357bb1ab96351c31596175b8ced63459595ed5cfe0b3338b33eaf42af49ba832e8ebdb4ec436ca22cccb338b336cfb7148ca4204bfd74ab8bfd768f7dac83e92a5ed3565147b489fdacbfd958359d087d061e2d834711660d5c36efe0756194f4dc3c7ca6865b36d2334c2196cf1977f6096c66840a2c9530859a042cf161ca3d822530a32c94947c48bda6accce182b314d5eb6cfa91c8833d835d4a49f859916c1aed645ac48da70e0e35960846dcd6b0cdc3da4e632c914eaf76345)
(br 109
(k 7 9 0x2ad343f9f421499be97126f5d1869a26f4d46a4442a6647c1f517372d85251f4d48ab44794d12abbcc84b99cbb0b651ab4f21665f2542cd5a2ccad26e2ccbe35b0a040c77f65a3e2bcb0d8c5c5971b9ba3d22bd14956a3e47c1f5165c4d617d1f375385195c19e9209f1aa46e2652c6246e20ce912d349a3a3d96cd)
(k 8 13 0xc325e9bb2c122b3458b35d8bb9b9378d9cc3c982245463174112260d1566812363167f28cb34594708b2d9469f0bfa8f41c1841314b1ccf229165a3c246822cc22cfecba385c54165a448257941584254cb3ab0433e8f259985f4beb30288d52217cb2cb4ca745f81fd1e7911ec156813e7d9ba3ca7519762d2a3848a64c1aaa742c7852fc53c3345851614c78f4891b19c586fe6be6f855653e8f6595728e92ccc15bc1d1d172724eacd14a38b1d5c6e8c537706bac9eb62af712c65852540e0e9f2959d24538bfc6c24706ac86b66a74334cac5658a3183d7a3ebb17e1e49151a045097e51c1dcb238d55969d5e8244ee9d28a17763b0c7c245165c45e8d8a666724efa58edf414e94d50458e821ce9b91a2dcc566d64cca08abb76e29117aa34e8b696d5de342fb6153723632c2186af71948cb2ec5dad783a2d3d673f))))
(br 121
(k 0 0 0x0)
(br 141
(br 148
(k 7 9 0x31c5697adb2c62ab49a382b586c59f8bdd1d3f0e66194933526dbc5b2c5e863a4cc39fd6c17166b6c6daf54e36d6308d5e9b7335fd9c2927d488bd564fe525450d1af4ff59318c1b6d5f1b73f17a2ceb4af763479989f85ea3e8f332b6564dbaf8bda39fc47b1d872b)
(k 8 13 0xbd14d6d95daa858db67324ee2911561dd3f6198e14e49a44c74cdb6ad29a0cba6d64fe29a910fa3fd8ce656c56c4ad8e9a7f61cac061cded6196c1acaf6922445dccc8fb0e7e061a4ab4686934d159a485bd22cbb8b345399a5d99908b61d4479568658cbb19cc65ccd22bd6dcec11f3747ca65d99624e9bd24e618acb09159d7e659cdb632c1234966b6c4deee32e4ec1b1d26254659364792a7f1374fc1838947ad32ba280d5173706591e8b9bd2447cacfebd1962a266af68a1e4c53fb6c15b370a20ec955ecad1ec761836ece51656af0bb09f6da9ece2aac5a3c36cabcfd9e575915d5266e29c5e9b6bfb39592922b3675ee8462ecf9195d966747))
(br 143
(k 8 12 0x1552e25d8812acc756d044499a51566514c761d1caa8b5d6e833309b5d95614e4ad15662baa888d33cd6bfb1c2f42f92b4d63df4c3ab2b285fd7a5f2a22658295a6d1586244398b3bd891b19515ed63c5aac2558659b1e5f2b176274c717fa282fab58ec32661777d31eea1ccc7a6ace7e17a2adbabb9086f58c29abaa373e93945b1aac90895159b9959b189456d7a15cb71fd2b4da285f2a24e82b60a558ec317a4e98e0ae4ca568ab3958206eb712e27d0639f6e34d2e26b502ad26e2b459d352a18651a2c28d8f3f071ce99d568257632b36371a6d44aa2ad373caf49b8c32893744b35b73b)
(k 8 12 0x949974905f2fd37326cb94b144d92965a8c48855a457ab31219b97e5ad490fa514c737dcd6656d212436b02accebd90ac617d490ce1455e99ee72159d1d961cc4d896d6d96a3145adacdb73b29e14765b06822c34f5042d66bb095665cbd7a504659614a56747a4865d1c342c1a3d94b9860b2eab41908a4ca4a0cddb7332aa2ec7f292a89777339860d6ec715b1f583a6d145157a2ea9d2b745338554bf5b132dd29a64d5bb2c94fa96df566514608c1559977d1765591e658305572136ecb33033d457a24267608954958e1f44853360aac60b1efa62492acaa699c48982b284ae0e9a7da2ace8f2b)))))
(br 76
(br 94
(br 141
(k 7 10 0x1593dc3954ec125e4bd3f8f818eb266d1d2f95b4c56897a7f1f19a2765f2b41812b4795d651e2757ec30aa3f8da14ecd0fe2cf47be9e6c209a569e451f5b7116e3166e5f94f814085dab491906bf4893f4a431aadacaab3b98b6cc5aaa564acb02b4e2cbdb02b4d56e2594524b32911e336ab71066d1c1ba4f2328d852223c2b33f66a5f5560856cbe62cb)
(br 145
(k 8 13 0xe515995a842fd4d5fcb21b72b2fccb37983b0a44564db24f2116190d3d662835d053d857faccfe3e284c10acdff1b21958489432b948bb0a12c9ba27ea18f9ac619467709162830642bb50a0ca79b9cc6d9495fe425e456eaf81be814f1fbfb6cbbc868255c2a9837fac95b4ac0febf6ddfe521dc604f25086b57b0c72872a8672a305eebb1fa081234162d76fe31672db9b848851a5f5dad9ac3f94e7b122166cf4195a8b1065685fd6e59b1522dbb0a04a789f9b97f5242ccde562fc95d6521618908e4b0b148929d660c524642b3043a776f908679e49da2eb29f658b18a7b2cdd4d079246824495e53dfc29e8e29e6f616da3c1822c8a2cb668b37b819f02b0df466dc4658aaa0c91ae9cb41979bd1162459697cfc4188b32d235d5f83168fd1c81196c19fa577d2e2a0821d977d60d76b29d)
(k 7 11 0xb3a38b394cac167472c3294097d149b08dd32efb470cbb9a6f4106da8f61a4ca6660c6dfe421cdb745958a085ddfe43452feadca4399464857769cde772728e28d61516824e49d2b69cd06661822ce909b765bfd16565046ddbc9fa5656e721a72b12a619a6c10bb9fd04176d3b2ab321bfd146dcde771f)))
(br 148
(k 7 10 0xcb3149189b32e36cd1619192362923a4acc5652f6e8a12e256cc44e879eb55a816285be34c1ab69b48c9892291a2d9b2b08156891a693115a818d8b8a44b8a054d4b424502ad9389b14f1b28224622923a6d8523492622b5222fa3aa44626547536dc59adb059cac30e6f235682b692b8ac2915059ae5)
(br 160
(k 7 12 0x6299b1f17db98cbc58db9b9454842055a12aad66b6e3f3b1662cee63166e56c90ce63f3316351dba0a4b35594eb2cbacdc4e832efa9d6294525e575470a3a7dc6fa9d6eace7e1e49f09b4d23e246ba24502ad23e0d45795a6147b35b64dca3aaac526e4deeecd908b31676f14262cddcb23)
(k 8 14 0xf34ccab95715762ae260a76faa2cac96a6615a53b1466dc46299aa109599b8233495bf9cac195c6c066e7eeabe84ab068b2b19adb05995977218f9670a74099adb8dcec798e54e8f30dd5f6574f17d95ced5608d4aded3f131448ad5398adb396372f09f98a81b892b2575d6093b0c1599ca9db78a48cd90ccca78c1598dd18a6edf5033fb08db48412ac158efe0a1485a6575837fa38bf99ec1abcac5e46791b6b9584858b2b274bea06ff3fa2865afa66b6ce58dc8c123bfb6c26edb8d8db5664749b092358427e916dcdee24ac51d23958ab2569f236db48dc48d8a2c6c48e92916dd859a48d1b246b325e46c4d0ee851f6b20ef2fd8846d3ecda4893d151b0bf91e7d3348feb68ba14acad834d))))
(br 96
(br 94
(k 8 13 0x1574f2ab5950429f8b1977d908aac868255451efa65d765f27083bf8cf18641dff165f40b32af127dbec864e2cdee97cac32c517432b24f4d668c37b9331a6618d303fa3f168fb0efe72caeb229c8334c0723aa84eec315a51d59aa95998b2e5f1b0bf9ce8a639212b8a2a429fb0c2fe959595a2ff2b47b4f165ad5999829c4cd77598f95965cfc3366e65d263619699b4d2f1a6059d7ccf51be8599f465e6ecb2193cec9b89ccad5d978b31433716f1c853b2ca28f1455856681908c8cad4915d8dcbe9a20caf15b599976f059399214792b4844e99c90dbc73a11862572159a06fa090a3da6275664859623c9dd899c1dcf714f6ec8566484aea75976fa087d11f3b99e951662ce8a81242ae86366749b08a71dc61996cfa2a3c29f33bea8a2afada494595981504be8f6ba9d1493173f65c6eb323)
(k 5 6 0x47c5246ec85664e63f3324261845a427529290ced6723))
(br 80
(br 94
(k 8 13 0x15a29e9b4507751986c79f853ce6431f137a08b0ace5e29e9bb4e4213990cbcada73418fccc15747698699c4b2c94a297f496fb47909ee62ca6df419a90b4cacb0eff450adbf8a8861a558f7d19b45a6d1cc594dbecbe3f2b0aeafc95a0cae94795ccd5625f5d25e49d3b9fc7c4bf46564b3ca52f2c9594be3f2b69845afd2f23e5fcfc3ca8e51ca3a259a97cad871b1375d96612f9bc9440df453e4b5925e4bcf75366f7126e4dd5a23e9b412665f8a0ccc61a0e5f61ae93746c5169e5fe3e3de6e731596193769853a2c3de6e6b51a045995723f412892f338a32cd7e5f45d90761aca767e24a41a524a545ac964565866f24a9ba537117f479867b94d49429ac323ed3bfa4b45ace865658420d7d18b71b0cdc34efe9b8bfd941becb379c879b0a04459376193769a3e4323)
(k 6 8 0x46c46d8e66cfc20d8a05d41986ab66cac242d362d041e6bf8d88db1ccd9f820497a0ca78db14a885931ee2151a6a4b1b46b365729))
(k 0 0 0x0)))))
(br 161
(k 8 12 0x9599699244a15c41bacb4cd04175650c1ae9a50cb60d76837d4c98b0a36d890a5d977d5eae42b624ca965cd50237426681569ba4cd3a2ea3071b33b2d653236c4849d4b9872751ecb5ed8460e66176aba0e46176c1958cb36cc0c8ca8922909214c8db508bb32d837d1024853236d4260d657a36d5b196c19ad1461836cbbbaab6fe0e651af4b2848dd6c2ad659ba30cbf05fa0d7620db630d377f3744b89d2c2a8a040fcd67e5f440cd5ba055cbf7540ab662cb5484ca4465a0440d645dc8c9f94591b6d7329)
(k 8 13 0x102505733f18651b2c5e8c3a29415cc7c3d9721722fb6150460cd6b6c38f88eb04aa91da88ab182b9a0df4476a228c17c7243dee83610990e49ad5d862b462ae50e21d46183411ad310bea058693d55575b0bdb5894df559186bf21c9497b54a4e7f8b65ccc235762aab918745ad8a097faacfc58c21d762e5875bbfd163f232463066694865832d823063b7d4a55733a88306c75115733a08c51374104c95f5b0a13bdad77232ce065a3d82abb5ccc5784c51ecd0993f8b947b055609937a0c2f542775dd8e8b2b))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x10000000088000100000000000000000000000, 0x101140200000000000000000000000000000) :=
  (br 131
(br 156
(br 78
(br 63
(k 7 11 0x2fecb099ab68718b2365cd42359632d799aaa45185fa6a9165af425da63349a8259650f673ed9615546d12c6a994310f2b69c34123d88a71227c89a87b18d841dec6985ea84538909b6ac8669d1c3a8a15ec6cf215721ad119f5ea84863577f2ce8ca397b59e376126ec6db)
(br 162
(k 8 12 0x47c88a6ca189123f9656ac655c518a96d9b48768d9c898ad6d83798dc29d48da35a246cdb30f8d12365a37775ed4c43a262f4c8b46b23745ed0e66c7e4656c3a8a0c7d7bb10d3a0ab5636dcac2cc8d0b346af72215956e47851b62379d5ee042279759841e1c2a88f9717d7b91509c22d248f0a11bceaf70230c75052ce985deaf722a1384c21b64f97a6751b9117a08dd9f0f9dd09670a9ced6d9717a5fc8a84e1bc832af4329d4438871b887129442f8b348a35a335)
(br 173
(k 8 13 0x1d4348eac30a13da343d820d527b61996bd344264a1a1a75418c4986790a2ad43b6c30e6a31469a857a32cfb68888aa4bd14341b446189f3d9694396941cd44a3ec20c879aaa407b43b0d42bd1a67db442733089a9db636c9aa86435d9134d8bb6a45f9b6344dbd49d5251b6a14187b1355ea0c418eb811b7410a154c45866d01a5869b6d8bb1362cb6f0a2a28d869a2b522636c289eda636cbd41a443449aaf44da9eb1b6da67082f522771434f97a83086e6c767b0db41823d9cf79f2a89f5688710edb2f586a3)
(k 8 13 0xbb0db5dc8c6d9cc36d1e4db0c8697e265b6b51a65f84db4c9aacc8dace736da444d94367caa56986a3123658876d841a8465b466643446b4432cc636d06bd48850ceb0d34430db626edb69af5463448d9b64da440c369b6d7aa3c38f459843b6e1a5e85e94e59a3c56986870aa619ed46234a89430d5a8c510dbac44e13682ee6b6725c36d37412565d9b711384468a13846de14da36e1ab511e0612ba3c5d94e7bcd87b47cbbb3a8f0e10da8944436a2610f6a117a2b3239accc12d3087950b6c9f9a8db1b743868a15ea8c2a49b3c8be142c50a16da6e821444d6f2a1889c26dce888db41ed0e21c27350a109af436e1ab503c95b356d86dd0e1a1c423ce3412857aa30979e9690cf599a95351eea36c36d869b142c5a0935142a91870d0ea50b6e22709b76669))))
(br 98
(br 102
(k 7 10 0x5b503832194e9f1524d53f1311b4ac19f87c7a6c26d9f0d4088d9d44b4ea8154b4c2d50d2a5022a496a05360ce8d06748da43fcb53ecb0489d54e222489d42861a2d642990f21654296a053609b5a857b12d22a542c3840ad4102b521eac89deeb6451133d840c4d3660d4739d8d3edb)
(br 60
(k 8 13 0x9721ad0a04c8a5b3517a2a461af5433d17a534d1af6566052d9ac4c12e6713659409c24344cc4b9b586bd50d6450f1e3ba7e55f5214e5b5366d3a8a92569728633cbb95a6ece186bd5085e9547d8bd8d9b450f7e50acf751867d9964d8f73a3ed2b2de53c6c29caf6998659d6623436a3a86a0536270f70e12e53b4ccb2ec435029b3fc8447847af4bb5089121c4097b650ea7b53850922751223aa5a1d47b8692d8ea0536db)
(k 8 12 0x1d47106d9d6ae8110246b52103410828d3a89b2828123661c4dda55e8db38a1cf42be870d50c8427d96698a1a351d0af95c34338bba193c95a365d89f65a1e42474bd899650ca673228e86f4351da0a0486a64bd6da44065a06cf0d4392b89886a3a8110250e7a5bcb6d0e3a50e1b670cacae1aa1908509a49092d58e1a9913e968c8db44f8de8fdd595868b38b69f8ea05b6b5169b38bb508821952d1029b12ec3142bd8984b9238d92d40b4cbb16a2065a4348d8f6bd50b0d0e0434f9fc4fa3c5aa2250a1c476420871e9c40f66d4da867a7509f5a8b58ea5a8111e53af5b6a9)))
(br 103
(k 8 12 0x2cca891b0d142bd069af50d3c869c442ee8699ab469a045eb0ece8716a2232b142bd434f33d1369a89aa44b55982870f35286915e846acda31312bab95925757a1815f6da1d5c338b5a1d842bc579e51b59d488d13eb530ab788151e8644f0e791434697ad32662649b1d9875a6b228281a1abece2ac44cf37b0bda1dd43766a11a4090e86af08fcad7ad350c844d53e50d3355855ad4a1095a3c4b68695a6d030d2f5a6cd)
(br 93
(k 8 12 0x1673ca3420c4456a56a1cd24452b17f35142b6a3b213a8ff4444450f2b10e48d7f3523ea19472d42c914a1d7ece46cc3115432146aa44683c87990a35a6b3135619632238315646b4c90b0e570d095b4e1a47cba15287224d225a8da1c7f34d320511c50e690912d4e2419a699568909b4318a16989f3f9e42870d8f86d0d3b4c366a9108738812e941845b2d8e83cc4491060563ada0e9aa13688756aa4eadb)
(br 83
(k 8 13 0x553c80da839a9e4fe28c8f08ddec0b4da53535219e56341a8552db11b9094626b0d2471f6d8912a41ee268d59b441edb616341c6c6dc8e3e86856aa5f6bf09b6d90d46d0e475021b615b8fb6ea28156843aa4869e44ad67650a154966af46821a30b6ca2910aa2ad66145b679136444794686da850ea93ab4c5592d6d88daa6d1484b0b6f3a1b76f4b434aa6f2023637594faacd3079419513f887265a61ecbd16319b21915066954b6d4248c68b4c4d93b5194f69a46db8f8b19466984dcdea6db2a654caf9594dd8db669cae1acd)
(br 68
(br 143
(k 6 10 0x68aacb30a959856b35465a5434db6c908db5186dab56a2a2830b4b6c5b43946ad0a338902909d552c3256a18a3ad8bd4b417e421fd28a317a30d5adbb88b5445219e8b1cae46d3)
(k 8 14 0x9db0c4fb6c486d25bcab298cb90c7f89e3461b7446e421d5b69b13e51845c6836d02a32ac86379513350628ec33353628c99b0c51933618b461854b0d7a611a621a66af03ab6ee22457a48c559469768d944636c558b5307696de3461956dd0b6b36424848ead4cd6da6c8f431561224cd52d3958c334c619a65f186699d48d94609b33a35a6cd9092b2aca368869da46f19a9b6da3c658cb4ec659436d88d2a677a30da5e8889e51b8d218484f28d0bd3c96ad307546aa4de30c469a66dd1d36b314656d370668ea814d95743698ada6ca3866a6eb73717528351518b556ec6544c263469af656ec69b23d0db654461ad43a99b6907f69888ad47f9b76921e346d8a96187f56da66f088b2eb690643ad8cd3fa6e570d))
(k 6 8 0x2f743061e77436dafc36eb61b68da8365a1aaca18c39e67691a8c2aeeeb18810a160db3ad987a1b6d36d3)))))))
(br 144
(br 163
(br 141
(k 7 10 0x143b8cf559302284bdbad841e57a1b5ba544d32a29f2ee67d42bdba862d85678e86de8dbf17b5483aaa5a6684dfb4777a1d9e7b6917565ec21758ea6d8ba191d2f5865d450ecf1dbc869d14a8c77635f05e702c5d0ebe2d343a88c515647d36750ea23461a6d76a9344a1a7ecf2d)
(br 149
(k 7 11 0x157b8d0c2ae4fb8a8ab30d573e86ab169bd957afcfc57cc9da63a59d432d3579eb4c31675316d516757f1610b69ace14ac8b5217637d8685a567e2a14b4969c6b563b512865a4616d359c9850d7a46d642be875757efa2d35757c27afa5e8629b61b59508a1abf3d23acada434daa2f51da1d06ce0895493c795f4a0b522cf231d08dbec36a375)
(k 8 12 0x13d3345793d23aac62b2c53ed24f682db0a8d5ef655841aa57601ddf6f6810692eacc2248eab166bb6989f26cc31623f89f26f1626c8f6188fa7e4c5442f6b375be85eb0d4fb4dec419625444dac4bbce9752ec4fac6e227c69a6cfe616dd0c2eccbb086995743586d250c32ea22cebba1da432c7a2ecfe5ed5150d577d19650d56bdba8b3e747f0ba8828d5493ebb0b33d854d9c9f162b323943418d30f6b368aae5b330bbbb95e27c5d9e4af4b58a30cabcb4bb8ce55e5a57aee8632c59aecb0b6da723)))
(br 149
(br 106
(k 6 10 0xa769d7c4f4a0aa37528365c5ab21a689d7f3e5528626d6647cb3acd8a2475757d4e97169ac95357db71b)
(br 136
(k 6 11 0x54c4cc32f0d5b6eb57ac889d7cc32b2d497bc2953b6a06a337086dd7165f45d8a734c36b219b59b2cfcb285651b793eedb49061d4ca985395497afd5d533d)
(br 186
(k 8 12 0x36ca8c3444c7486a3a810b586b14a9a865b58d47d5228486887c6a3ea90cb3f9e6b28d11f628d3308d31b4fe54d434888920d8d47d52bd06d869620f51d2d21b7a3a8c348f97d8686f8ea056a2be3f08157d0c284db594689f0d3286a6af99c368ab2927f3cd6457d0c2fa50e8c860be8937a3ea95e9c4434f22a62c6be67069e8cf21ed645090e57d0d7a17fb6d4c9fd7c6299f430812f89ba0533a88d4a84db594694310246db53d2871d5a97454f26b3967409432cca9286b19e82ed4450eb37d5e58714250ea281868cf1363f974818e89fd7d53176a924657d0ca18c32f90d509371b3b4db585a8d651a85)
(k 8 11 0x544bf8af6a687572fe566af650a93aaa35f12ebe8bed1502545fe27f7dacd9ca0a8650d6957cce55d5e57d7f16da9e3e362876d17dac863efb4328741b6c3431f6da1c76a250c50e8b570bcdf67f592fa21b7dac90da8d9c4fea29ed7f628511b30ed220450d66e257cabb4d43559592f7652876da2857e82d3187a9aaf45cb8a995946db4ab8b6da6b3432f9430bba1abc57e8650f1f1b17a27a75369672fb1d5a8570cea1e3d9ad3e2959286acd5c206aeacd9c4753d3a93d66d7f6299))))
(k 8 15 0x27e27edb40d4c3173a1368167953062a6ccb40cdcff130ba955b6335972327e3f95326ca153c6c1027fa1866b6c96b2e46096d0f26055cea87512bef69b25a4b59adb17a4684f968cd236a2cb898b11fc36d42a78d88fb6c5489ba3ea797db681067a0556434bd0bda0a05b74312e33caf34d7a544c3b4d9b131962ea69a05b72308fd4e8a47e7e1fe871b48dc411a9688dc6aa44194f55ee3232b24fc46c34ee2467510e8d548a126417d328703aa14eea36dd0d8627cb3d24c69ba5b6b33f046b376daca5a5de47432da6e96d13f3525adba1d7e36bb0314cf659516dd3c6182e3576d9d58b37899678d82357759051aeceadb0ab448fe5dc6c428ba30cde5658a971865c45315f6f08f6d95c7f62a06871d)))
(br 150
(br 142
(k 7 8 0x2a4d1151b3d24b38a3d9e7e5c42a48e346db676dcec347064fcd15f91b4fcd1b394f2d427d7627c694e91c5d93a616dd0c32ece29c4f9522367f4ed9db62a4cb1123fc6c5453adba483fd046dd2462cde2f13)
(br 93
(k 7 12 0x1470d23651a7c7faa410a755187f4f97d0f63f9b532db06a9e53e5484cb0d1b6d8265b62746d9d552c31323ac6cc36109ad9e668695928d3e4cd953fd5215aa9146852744fb544293a756d9350f35913e2d53adb2889f1b6a19358f8c1c6e2e69135b389d18656a8db67530d4413371099b8c7db6186b1b6d238b8a31a7232c6132dba3d0e1b411339aa4611c4d4fe592753e26a8510a7f6d98951d66b1)
(br 86
(k 7 11 0x9188f89cd4a48a79a8d51d432ca7a4a6a81b884da8f1b23f35a8aa426b516588f8995b9188f15199d9e37170a22a5353a8b1d268247d4e10b4511e21a8d62db2a214683538a319ad3075a8b6e8632c53b6e470d)
(k 8 13 0x43486a269b21acb28668a2f1b2e248d6686850cfe994eb6c156d143455e3cc69f93d2c56626c4db144289b3fac44c9629d6d868a1a156cd46f1e634fc9eacc19a7b538d13353adb418cd4fc58acc4feb628a552e29ae363626646db0dba1a470d3ad1c068d5efb1703ccecfe1eeb7358989aa1a62b2cb39193b0dba1a764ef3e07fa1b6c6ddf41b743add26af13054b2c40b3edbab86d9468119651e7eb723143a4c6ee226c277274326a1b743a4c6c4359618a592c5b723a393b2cc564adab31789a6c4e89fa9345998a9518b3b450d3fb2c4e85a91e4728e44eb67b628204f6b553839a26c5047a1d2439a27672870d3fb6ec69f))))
(br 141
(br 180
(k 8 13 0x9f3449a895e2da27f17131b354f9356d81fc7a752748d68a44439355880eb9136a7aa16d8a72c5a21b6751b79113e68a3434db6ad1474ae6a29da34d1b636d8a32cab58af5221d46dd446d850b6f5a6d058db4dd56cd436d9d3a82fcb2cb46b44186b132edb958af30cfba3858b2c58b0cdbb1af53b4513e15a4e9338523a2b533716d8db68ad42f4421fce217aff1bd4210aba96c6a9fc6a86d5ea84e1ac895a856105e8df2b0a211c2abb9a9ff670c3314d5236a27092b50d650e0de7fcac1be57358988b8d11873fa38ad26661d1cbb9a89c5353d8b84529a61ac83d9873fa394316756dfd7117b479a8e426d3a6f5f8a8c745454ead1429d11d428a70b69f568d1244dad50ad1b43fa74a25349d508b6a3a252e21fec33d1e9d423e910fe308c548d847a4f44514e6150af5b6a9)
(br 162
(k 7 12 0x4d5592fc47c8999ba1408852442ee86a9afc54d3669b3430abcb232badc4e6a15aa90e154a345d93ea1ac9651536323e47cc528e4448ad4b3aa630858e9a752f522177670de42d8d52a16de1c2b66a17f636d943df889a7eb62c6c52b6a1539172a44f830c8f672fd533527628686db5d9250db69d9e8f5f05dd0c53d4ee256c3ef0f49b18a4d8c659355dd6efe1255ed4c92b6e8f23)
(k 8 13 0x4fcb88afa1cbf9f923a4aa4d117152421d524ea3b613491d40b6ca48a3a7c62a9db61a2a70d15396c20656b50db53a470e18a539b451d4e9118ab5af8811426d28e9a8d33153528ea49942a69a9a9472250a4533c084d9a6610db53a44b78b1a39592564896aa153d7f1acd1a213b6d54879644c897515aa6e4762a90dba489f1b7259a87da35a236c8344cb188989e7d527f2ca9a98d734473151a44c1d71a28a3c1feceadb172233495a8f4d24b9f1b78d50a44d08d17f8696d8d32fcdba3ad6bf51)))
(br 159
(br 162
(k 7 11 0x2447d8db59a9c2ce8e6daecbe8d32ecad6d95357c59da37da3a74b18dba98a92ee667dc44618c5b1820d5a36d86bba18bb2c75999c5c6d891b18fb2825895b54d4edb568506a6db3ee8e0204ded36da6c58869a6db6c30408ce9b275b624562b31635986dd95a6a7958a3accb48ad1b6e20ad4ed6e6adb10e1ec876daa5771f)
(br 168
(k 8 16 0xad25621d1236d4e4ae663723a11146aeca70a2c395a89d8840dd4c2186234ad5dd650e29d7e2d2ad03dbead31d6d96c2055a10ead538ad15a755da8c6d889256a769862b2e6610236d62ad51b344acd2ad854b3a6956e6626a86ab5469d0ad348a9a56dbc3ab62ec30cd229d02a33342b4d231502dbc1866cac6d94f1d2ec959764355a36e3a691764eefe50e3a18640b6e57870c35d8db30d5a36e575b05d8816dc7d5a3159a4ad438edc6ea47450db69f12bc392bada7450e3a204db56a246daeeceb51475d9336588728da62871d171a0858a070f1f6d8ff444ad14e0be854458a81256afad347c182e26336da72b50d33b38d32769594c95d6f2291)
(k 8 13 0x1b651a049ea34c5256a711abb0bb64511548bbb086d9e6826928630e5630d4630d7e2b4c323a816de1c184beaa46d3488f94e81568818e91b71143be8a489f68df6ca1a29db0826c79176a9bdabf119ed6c958d3386b2439461751eac2711b6436561b66d28d76a16191f0bbb3a44e15695913332d1a61afc619368eb6e8e28c6988751ab4349fe2b456a65b6c30a95f861d6db7475ada458ca9aa53626c538766323e4e94e4b9584dac4589692c4b3674342a68e4ac914b9334fb159634c958c540c451f18a50c1b506204ad51d6ef656d4729eaf811628f94e56a8f8d162a3da5b6cd)))
(k 8 11 0x2cf229d34e8b3515f1726a2bcbdd462e334a92f4286bb32ea31756e342cc9d09d6584eb2ea69ad15622a34928abd196d15f841956d3169b398acb66d1c2a6fa898fb19a7dc8ea659ccd54491d169256c2468a1dcb393f5ba8a922fd52bb8bd8c4d45b446df622a9a8863eb77d0a911754df6a35715109d9ac5ed2516fb674395b1fc6595659a442b3698bd15625341434d54da49baaeb3d44b1834f1f4122e34d0a2b2d34d53b7db3d16262d367054c4d3ec512ea3821d5311be88f9bb4c4f8a153850cc646abc18c7f4f9a35158aad9b2b))))))
(br 134
(br 159
(br 173
(k 7 12 0x13927216aad4e50381273510a3c9d663fd860b39cbfc30769bfc5e86cb0c3a58889ee4e7f893dd5b15a44b98743b18b4d4c4d912113831527b176b5a5bfccd8c7ab29bc18acdd6971f9cb4c07b6295135d2d666995116dc18b5d9a1d8627a97acc5a8bd85b93646ce58e9d35b0dff2b17550ed251becf3)
(br 151
(k 5 8 0x1670f7598f325a90b3d3633cbebdd97433ec56563598909ad867d9e632def2b)
(br 52
(k 8 13 0x88dd40f3a8c5e869b24623f1d1598fce5a679d2cfb2225b6721867ba88cdb4843ad4cd272bac85124e461ad451d6652c8761b1d3a27a90acc5a646d353cac959964e4e52a3571a3692d89ccac1e6a19cdec50e349c92bd08d3689c369368c32b4f72467da9d461ac7da56cf342708cadd6225d4c2942610a13170a236ea29a8a758e0d395a467da9c6a8da668992569b42b3e43c90f322e66d9523e6169d0d361bf45ea290d0c90c8d963064e5ff5128f231ca4e51d5191d90b4c4e9eecb3ce979d0cd3cd47918cdd0cf34d872a735148c3fcbac7e72d33ce9612f1f175909ee4b2d212153d66eb2309612e965a67a25ccf29c8f92c75909eeb313a5a86396b1f43897246cf90b0cf395851ab5f7b3)
(k 8 14 0x9bc9c485771f3cc47c9623b7dbd91fcd951485862b2c35d860ea3173fd974319ea3804546a84da4fc8577231fe225469089d26c976584decb27151187374d996ff08eb1b514e5224e5464e6431f699e6197694b4a7a872191d2c0b6d663e8ba6e862ee4648ca37d8674e4e909b16ea769b3426d860d6c34494f219588f91f619e7430be854c7eb351a192d91aec8f85d9518e9599cc7da67991f91d2c09d4b94e4b243236994b15188a46870da4b843aa49b44c858679cac39a4651bec7b8717649d23a5850ed251cb5217d8c33ec61e0d4724630f06a3b145956d69a9c9eaee561fe79d0ca1aec4e69e4e4f39b83dd023fea290b0e874b15a5dbec485865d92116a2da8552e42b32ae55c2d6977553b4e467d9e67bcaf660ffcd8ff618c35dd0d231438b80bf374db4ccb7f87b9215a576d39392191d2f3a53))))
(br 144
(br 145
(k 8 13 0xc3297430d159dfccf143a38c5959e4a38b3959770756d9768533a17e67542752350a51c509d48d88846e214395accfb2861d64e53b6ca6af137888aac9c3884bda5ab4fa186a8eb550a1db4d6bb302a1836d9511356972b3ceaed30bba78c5a39552d25a68347a181b6b7a59d54727ca3aeeaf2d03ce2757a495505f65a565dd5e86204bb3cc1766719655aa96d55e567f1595a85f244799b51a08daadf446adf621865d99c34d02a70556da8747719b849d7665dfccbaf737085628bcd64f3bdcac0c5b8d658742986798896d8dfa15965c4428de7f5dd0e8f75)
(br 103
(k 8 12 0x23e7992f7dd4c2052f7d8f32ac5c726bb8f855a0455e8e51d53a8b2e4f430c5a397ba18bad1c2ccabbdd0ea253ca7a87932b2a18b4d669f7b69859dec2cf4342d45f679cac358aad0c9b85ea5e865dbe92b2869b2562beaad0d36a10d39c89f3ce876716a5559a5d6a3a116f4b66e1f665d56877d408cb026d3e95987939bdd48ed0c4daee5eed20daaf2f6d3b3ce6b217b95d7c7da574f1aa5bc27f2759408d361cde2313)
(br 89
(k 8 14 0x6b204fb2871f1f629e7bbd89b13629e9611b88c31f653c6da5a9cbaa728934c4c0d5b8d44a3d56860aca65ef43978506fe2de734f0f72be9691a11b893934d0e2604e72ec72beb8a169e5468f8729e5668e50547afdec9ca8e97abf4b95e144e62616f3955e560d21b675b8c4cc1c9d1fa184b6af1315f9caaf2b0ba2156e55d8357db743e58b88a734c4c3df3614b5ba24a7afcad2e26447e877516e3ace58647d4b06332e4f4307bd0cbe6a995bacae8f690d6a386b51c2d26b17531d1db6893de8628edb0d34b1476d81d50adb0284eadb429aa11b88e534d0e3e5246dd0c1137d11a6a840a450a11a1dc42eb1d39512539a6262ae5969f4b1831a44ddc63f432ea354cadd6d232b75546e3479584acd336a34baa5a850f269a5a752868e8baa5a4db6e8e61c6ad0656c523e7d8d395a9c95bde5f93)
(k 8 12 0xd7135fc228a3b6cc32fd0c69aa6bf8fb2e25449ba3c9c5468e2ece561c7e879d06dd4d1302674771899ac264959fe26c39b92b22695ed41863ec3a19370c38f98793d0c8fcae8f752a636e2611f6dd0ca19a72b18a59cea3159a5bc4cd60af93d0e8e50d2b096a392b7f92b2fd9c36adc729d587392f65583de8608161d0ef69b3ec699861a71d4e58a18d6753d2e2650c23f756189cc7da72b08a287973f94b55c629cacdd0f3a12343ba8bd9435932eb79cc4ed297))))
(br 156
(br 103
(k 7 11 0xcd50c2b69d28653da77b16a97959b4d8e571f3cc23d862f72b6987f2d5960ba9d0daa0a22794d95b4ad594d43c96b111989d136d113640d05110e85531c6d2f625cc34453666d5995a742c8d31a67bada56b55085eeee7f136c717bbb89b5ed8e9d06b468389775d5028daca22b5a88a787bad88195b4c50a6a8881e4a1abef66d0d3bdaa65ecf67f40a6d9b13)
(br 89
(k 8 12 0x1434ac5b6574d5dc8fa2624e97adf55c28b6a441ad47489b4e5a6823552d10db110f24092f0db137fd04a08291e49a8a0f2caad335844e82c540a47aa75081899ca0ea46b45522964725c449442891b114e8a0b14628c52add40aa7553b4c9d48adc34eb67b8c3d0c26d6b5b6d8912d4302a7b6eb74b2ef438f9872af6d171a7e1416adb7f8bad2cdb8fd6e5611a34d8c5e8b5468b50fd6c1a6ee5eeb7570c2a768230aada765b7189d44244b516b1f698991b6752357647cb4cac8fa57872963fe572f06d6186d0d64db1d1a4b9a40ba6b0a51a3fc8d2dc51e2497698699ec48af5b620cb18ffbd96a7b61d6d3aa1)
(br 166
(k 8 12 0x5a71f63a5c7c559863dda679cac7b88d2f54e5d4b562c4c51889a22a0d5cf2177a8b03b155d225546a86aaed2341ea8186899fca28d0c7a89427908d5d86a9e45562a46ea303511769104fd9c25c6b51549426917619d8a991a2344be344378aa9117651a8a356a7b15b938546eb1fa587fcdd1f54ca091f3c88fd44995ad6db60dbb18b561bfc54586698bb56511b1c7e56314badeca0e24a098928255ad9d4302555d522b726e616822d4c48cfd9f0b41add46268926e8f841c9c30679519871fad8a7a6f27a99e62bedb1ee558f76dd8d53111baac6c33ce562229b624b1868a9cc557dec88cd42bf226899f88a82751223155eb70db5386b2dc8d36cc362a86266d)
(br 173
(br 68
(k 8 11 0x6db4c34c3696a9b6dcdc1fec62f618b1c6d136db61cac26ea6050d4737218d1d0d8e83067419a65448e334afd44759b83aa0cd32fa6db72704455143b0e565b5813365ef0683286baacea32a24eb0db63364717bbad2c559872b0692056a504a0da4b5b6967aab6da71f179ba8c70d37fd2ca1922e6a6f0a5ed89aa8911e4aa9545070aaa9b440cb4ea2aa28755d0a04ff2eaaab6d9a52c488af34da3691a6174bd4ed0418f7ba0d545186d0da81b88cd1b682335a32d5b8cd8a9f370f75054d9f13552f65eda649ca18db95d9d365dd593fe963069b1fec32c6db63e16a313)
(k 8 13 0xd317bbac7cbd9a613ac334e6e2ec4d93a5dd8c4b5064da8c2449d4db4e4e1064b706a3296c316a30d3a518752d448b143aa7536d38fb6c0c7d9bfec601448da5b1cd626db69d09d638bb5ac7d872b3cc5198f4d8d3152c317b97a4e30ebdb6e3e1038514bc294c409239db3a6d8a28c2e3855decfa71a6ff16e4d5463b0b3d2cda075b39b53697b0d3a2f75928c8885a91a9b689545182d4a25495537891a262a054f130a88f6831acb38ba1b4d254436d9d1a9b16720d862342c922814db1434cee26e56a78991307b2ad22d31a661a746183da45a6c50699de2679a9e3e97))
(k 8 13 0x50c66d961974353ef6555570c569d3c152918883f922c59ad9c11a9b358c33fb1e971330e0cd699d4d6568b703d3ab149587fb0c5eb6e863a8ff47c7fcac1d70b13b386988d8983d6da756e71b88db286c2caca5c7c5ba5a1fe6dd9c4888e9a45d4eadf0b13a089592b35b4c50e5628f43939438fb6c334db5b8db1b629c487533466adcd7136894b0b1e3e96d30d3ac8d3c79ee50cc37fcac6888d9a99a274995092b06bd3aef4b5bc4d2f69)))))
(br 150
(br 145
(k 8 13 0x5242d6fa47ca5c4d6e51ca3846ec64f4940dc42fe8ee12e22b771d89410c2d8dc56a1c254e83471c35515524ed33fce256e8371b4d0c7d84fd1d96066bb0e1a0ab453a8249ce1308bb2c6b89d4b736870d8cbb18ec47f8b7a0e7d4627c850816c687952965053227cad40df42fa356a56cd1166e129e10b9731743add06d37f11a16b43b486d9d4c23349aa8661408cb36c275966da7da25f54315bb8947195bbdc68661033f3b4342da68357)
(k 8 13 0x2861a29ad0d967d86399669ab697131599b97d3fc7b9478fb0e863fe2614737036addab137d8a78cb3ee87134bda451c206e32715193d5caa8c3a3cbdb67d8a3205552feaba7e2647c31eaa12d5a4fc4d2e21ca314b4bcc7d0e3ed32d251bec18f7d63ca8d550628ca1967aba6d3e2b240a8c3786bc1b4c34ee2a0aa2c356c4d135b24e1bd27ab8b50eaa39792725f1f15b53e4e2ea618fb6ea645c56da620597271a61b5752eadbc9c7e962eaa34bdf658d9320cf705db6cf752ea22054768c9ca08b5176a3176555475b5a5b65c56356c6169c7e8610b512b636c4b9035bb1a0c348c5356b69f1a2e589acc40a3e2b72f16ad319727a192f7d9511367dd8c15bb19eefe5f559baa7c0b6d32829bad836a0df665ab626cf))
(br 147
(br 168
(k 8 14 0x1370a32e2d358db62ecc4d54b89894e97775a494b44e6b5b1539b8a5afac72d6862267d856d2d536dcdc3126155a8326db63ec4897f68ccde1f26dbba85b9b6ada589b174b715a4f8eadb89d0ed25c489df4555b67d8d7d5627750c19228334c6aa8db7371b6bf8214adbeb6ee22d2dbba81d536dba58b713e4d8ba5c7077d09f26f26db89d0eb689035aee96899890446e39389852eeab5556b66b088a44b562a069216adb1b689df436d234b2faaa89d14e246585d2de262d45ea45b66b16a1b75710ab562a068652ca596916aaab0f8ba1b6e8eb32a626c5ab2e26cf)
(k 8 12 0x11d13e33c8b492220554cb15234d0cf19f5ba49231535b13e48976b333c677d15b59a8613db8d0c1ae2240d2da6244bb122445334d15a4c97d535235b6d82b50215ba5d25237115b4dd22122995dc46465f2fa2444f9a499a6a842eb55919b1246d1c4844b855a2fe8e1b7470db23522235a22466b36f265f11a4c8baa65237d13e4ca856b6922644ca3a74154c23552268a244f8ad69b3c28cdb685421026113a91b89530f34988c8eea1324ec8c289a61d4514edc4a399e106db91a844c835b4c554aa93e29c48cbd0cd60ea9ba3b6d12d1b4b342869934566e5))
(k 6 9 0xd10d136d346592b68acc16a669a438a9a75b48cb44c65cad2e1a42892ba09d567511b6544ff61861c4c65987694b941344348b544d469a282c31b64da6442add674b))))))
(br 136
(br 144
(br 110
(k 6 8 0x11b1125891b4dded5f2469592b8ddb444cc32a9136691b36cd449c19e575140891a26af1022569b68c6cda2bc89d449e8c7a3c6d0b55)
(br 102
(k 6 12 0xf389d2c52e268fc6c13747ea699b6ca9a66cb165ac88154b4d8a4ac35b6c4adb66a5a71b53cfc6596d256d35393f06b206ca8db6c2db2bac88154b4d8b23065286a2559e64ac9599c95d65a6cf)
(k 8 14 0x2bd9ea10a2c8d5e8dd542936529f9540939c882fa24c9aee2ce4646c9bc8c5281aa87b1769f19e4ae468150b14256d340855e6ea7a8414cd39bd5646752268f8a92ea790d63cb4caa8d31e62654e3f772562569716281af92ba3e15664acb8cdd352b249f22694aa27c58a5c7a27295a24bb54977605222ccc334c69a9c1ad42bb36d95459f8f309f2ec851e6b21e552b30bb3ce9630e66293592b36595cfc11337ac957a4a8a5fcf327f2bb29451a74b0bda06eb37aac8efa46c428c9a058536a2e54acc4aeae17eafa783ecff7534e6f23b6a348d913a58bda971359852d43131ab2b67830c65b4dfe07ad38fd2c32b4bb2aaeafcac4ad862cb2b6991f1a7a54d6971b9f9474dc1e4aa9d5525bd8ba528e8d92b5d51b5b8aaac34769e5c3da262eb47959530ce5786369d566f7b05dc5ea6a7db6473d)))
(br 156
(br 84
(br 166
(k 7 10 0x27d4e091b3a1d124d1426d36247c21c7b6da854ecd14e19aa1628c525c13667629768711b30e567f5a9a4c2a7aaa947155451b62aa8e28459db65118e798d9b48f98acdc89d4618a58979597556e36d3538d309769986870ea0ceb5a88b527c75b39e5122573d2fc5d63f51285768d)
(k 8 13 0x1771021d46ad9cf24acdbaa9435b11f6dc8c2ce795985d6b32b9f9350f243cacad951113673c861cacc743914ad90e5fb46da8d23e9b913aa9759f8b3c4cb3113aa87b30c1d9137b3f850d9535998b3b468b5b11b63cff3a10f1b08d9592bca88d68d6c9583c9d5b723b6a746896616b2b2aa5b8caa5d431312f2976795c6eb6142b3d7c5c6971f2f71b9f8bf36c58e3edf9d46448d8f92b25eaab7286473d08d68a6a1b6a713aa10db5a942c50b6e466a47cc595a5eb6106c714234e3ea7041b6cd35096ac59f8296db53a845655b6dc7c13ea113eb56db1646cd))
(br 104
(k 7 11 0x34d632f7590a25eeb3a90812351267112cd97bac93f672266986997e34c559a7670eb1f28a3434d1a57c8ddb5ba9953b347d887264ada468d658aca35a62568d2ae234db2f2fc7d9a687d485513dbcacb3f15795a7f233745b6b69f8b36eea4ea2cbb111b5910e4c9ba34cacacd1a591ba1668dac93528a7cada7e144b36e9d6ce27e91b2cd30550c45f9051a113ada7e26b5bbc9ac69c7ca3913759a9d)
(br 109
(k 7 10 0x75284f35b142aa8f3232e33d27e938169456e07b36a84ceaca57e7b3f3223376350c8ee266c1e467d436dcd9ed3f9aa742ea512d4a1b8a6a204286ca9edc450cd67e16d62a045a9b532ab2e6d437191b34b6a4e0f2224629756a4518ab681ae6ebb3164e6dc281d4ba1b6aa910515383699b913a9e66b4d)
(k 8 13 0x29afb48c66826ecacd19bad40859cf35911a0ff374dc4f0a48d13b8cac5192b668a693b5589cd4276e22e31f9194d7d84eb0c89dc4a69bb85206a635413a6b1e53619d6ec32da8109e9ad6a30c11a6d61c4c314da6b4edc444d6a48cf3859594b19e48899d6cadde44b9879b4ec4e6ab31f61ba9d8d88db754da98fb9f82bb3651061deecab69b1b199c2c67fa6a7f599588d27e67b3502534339768d29a227376e8871b4bb469e41b5ba21d1310e899b69ab5c284fe3f1b1ba276cf13050c4d9e21cafcf4cd9f8b51599eada9d6ecaee22ab4d11ba2a343ab1a44c67d9cda7914665b345b54219e7faa86e9fc47e7e44dba69bca766ac7))))
(br 162
(k 8 12 0x525173ec7de342daa4d3e46525f65349a891b396745cdbaddf62763123a7d1cf326a44e2e2ed556d832b1444cdec6a3456e2ea3a756624489b12344aaa3a7479b359e45c2456236db4a79713ce92cd2e25c42a95535d252211acb54a76462a71f53e9b270d18f935152d1197170a99a96714e4eaa5a226e2e7bad8a9947b3c7c9aa2ea3d6e9a0cd54d1cad95b65c5e471b1254f9e651cf3428d357c3853eb8df53a0c7162b35da347986523462cd31a9a8b8a7cca2ed352477146a7491b1a27d02c2923b8ad7024957d24b4d2faa6ad40a2b5234999f77da4a74a39e6cda89230fb53a7c46d239ed1c368514e8bf46aed520f366d6c56e3f1b57ca4a3e33527a7c8c9a917a4891a350232d5b4bdf5233f)
(br 168
(br 159
(k 8 13 0x2ceeabb166b1059d25590b3a492bb8dd48a40ad44af0a177653c92b2567921c69a9c8f8b5a590e5faeeeaa9079959763ccba9767b2cc62a5d224bc95e1c95844aa6b6b0927a4dd56b7d26e1e72bc3853d9d6a14e6a61c9597e47cf28d54d342cd769593edd1473a91a5957d18862d1a2ce7dad48dba92b5c495cbecb8d1772d595badf6924ccc704ac6f8d998b08fba4e358f75548c69bb9524b4b9aa742a6699b68da46e232e8e31c6dccc25d52d3959e6cd)
(k 8 12 0x2e2a4834d256a3159aa6d6c3766f5314616a7b13a91598a4acda6798cf99b5b535b74b1539b98d2fa9d3369219e91171489ac33d224511a668a66b130cd9a9355b4a5b36b61a62267b9ad7c4ad534ba689d2ecafa6dbb1b2fa0ff2b6e8dd4ad9a5f422695e357d59a34be9ba26f5ba697d37502b5c28b32fa6ead46ea5e2577dada749b917beb36920a14297459f1aa5913bea3456e9658d6156efa44d4b92a7495a26b38c6b032ba5afacd9a822f6db197d2fb6d95d6c1132b2ecf20f28d12bbeb0d3ab30b33141ed8acd0cb3f9421e5668d95d355333))
(br 102
(br 192
(k 7 11 0xc5b2d8c2751e16d95d6c28d358aa9069cacfe4ad573527a18aa945eb64d4a92569a96279075548c536e469a919bb1b14e08d48d958a2c4246cac508f86de3d8b2bb2f05021d22d58b650c5bdcf43151a18a515aa46e234ca747c65427ceb9128865a056ac5549875c66b3f)
(k 8 11 0x49f23655344aeca2a6a5a7f65e0a0415f58d363633e4e2572f1a7879fd244cd1ba691325733679915e67f351492668dcd69a292a5c4c2ae6b33679652cb71256b8a5f490a7359fa4425650a9e9a32c9729e7ea918a36cda5358e292c55a8c5999710676299f4993895a4b8d13fc6a044d92b6d874c9d3f493c8a15e4959434d27ebcac28116756e7e36c40a4b3fb0dc42b66adec6ac9e7e27e672fd8e3547b6dd25221b6a3a5613eb52463623fb31435f9fa9c3d8fe47cf20a1cacac9f3493312347b2d1a9d10648895a450e46ccb27ea6b6d3e20c8724665a7cd20f75b099a7db7230a1368ca2848a32d6b3f40b155375))
(k 8 11 0xd349ca3490639676528a440a9524f33359869a045da4f49292792a67e8d0699f9a224e4ca46922a4a4cccd49a211391548d12fc5daa6c2ac8acded27a4cfd1b7d0a9b3abe0f32ba3967a48286a7372be688afe14599439154cac5ecbf4999967322c5cad5f9f86295bbed242a79f9b86dd6e925f0da1b69f54a864f4d18a3c8144daa113f67548bb57c176b1decbeb8b1459e04790a7316563153e5daa67f3d))))))
(br 137
(br 103
(br 144
(k 8 16 0x1751bc9ccd5231454f6aabf92b31caf26c95df4de3ec4f84893e79d9d1a58a6e6a52d1753e462ea48c57e86a7e4c91deefe9f2a259eeb2b09b6e99b393cf6a5511f5de964aece3cc2cf438e9e65dbe8f314b57ce66a53e4626a9113b4cc745e89ed7e5657e3b75122669ba59d598ed84f329693a9e4d6cf39da895dd4a589c9e74bc79bcb0a733529f23cf9aca5a2e23a79d0ece256c71a6bd27cba2cf1d4ac4f97a5d05d8e8d35e92eb267417a9127f3b7f1719dd8469ce4f39a869d3e46971594d58e2341a50a9b246995997547495a0d7ac30afab3759d8359b5420f3751c485a892b3cc95ad4ba8ba74a44a88913ceea5470a85be8bad642bf5995a0ca89a608da1dc44cd1566915e8bfac3516e8176a22eaa9dfe769f968b08a7ace972be72d30aa429432e2a2e855e4e49dd0da696a6d9a81)
(br 150
(k 7 10 0xb4af35b1673fbeccb2b291891ad5021029f16a33546922b68313a9f9aacc2743da7d662ce961fc4fd14ad9ed414d862a6b332d597171f60cd4da042b5037da0b1c50d367d83ed2e9d4f84edf5598e89ad44a1ab29ad9e72d1)
(br 156
(k 7 11 0x1f63c9511e7428117b590974e840d0c5393b59b3b44122d14d8e92f456976b20da792b44db342d996bd40a4753048af5a61a76715a5e95566e850259cc50795eb4c2cf4d9bd46b291cac5343f987a2e351a15eb30aa4696350b4d7a0c2bd11b8d2b64f8a88ff4b123875e95414dada44e1b38bd509b4f2142d312256c57da53e9b6687f0d14b9868d0a132d2e1c4a161af53b35)
(k 8 12 0x293752469a8f35057113e798bd488cefa1369155543450bd488b316a489e65d16a810f6a58814d99717be89d03fd2d5bc2a2e919ad4413550d3f17102c74db3495897688d11554aefb49ba86594d958388d340ab6937d12b4088125da35915a5d57a17a32d5b4919717be8cb08d2f5675b9aa448b8a4a5cad2e824b2b61af4d1aca6a9da88cb23c26b7b599671ed97631868b8addf49d31e2eb91546fa91a4d545369e54575b3cae8a13541d546acad9b33))))
(br 110
(k 8 13 0x5456306b68a249d1a21a2cd588275679cb45353584ecd4f75b1214e4ea0636384b68a263a152bd31d5b4b121a8881345219692113f2d5885ba6ac73453a3fc102bd31d0c5eaa5ef3b17a3945ea5d6213215ba1ce51ad111a2728d68a5d3ab312d54696264ad8d9391028bcb451c85124ac79589354b52b25611aa19ace44e66a5c5391b47f83fce657353a895a8495d4456d4223c9aa0ce33946b1d3ac31393077122f5b2191d0cd40a7cfe486aa48468ce42183d3fc7468863a04d196a429fb389f2425c42fabdbc7f47895b344859a9f12d273218eb1c2de722e33916b1d06d2d63a47a1890cac96a431d15e25a6d2d63b39b3b44d6242579e46895116e9acb53e2d2d14c82437144a7d5ecd5895f2c44e4da1b4ce236c741a3463816ea163ce4da4e5a2754e8beac4810d613effa1966d12fdee9b)
(br 145
(br 150
(k 7 13 0x68902b30a359bec5393adb0db5b99a1b7691c2a9484eb55171b78c510363ad8b7344a18d6cd4ed462b6abdc493aaf636d8c514f55e866289db790c2c2d1276e26b0bfb36a633e93b6d354e9fd969f0cb14f3554861d2caab2e2e16cb50a72d96a43171a094e6d6dab455d1a5a5576d95b504b0d5ea636c2773ea305bd6e3e4edff699ace450d869d9f6e5)
(br 144
(k 8 14 0x1a6a72ea890d3369ca34cb0dc47faa9711a6d54e68a50c4f922b711aa0cec6994ea1ba82654babd14b0aaf75296b09452927fba83a8d350916e3550a0de555ab8bcd5d933a96e2ea7934d4365de97526abadc440a6e4dd4f39394729225b8d3508eb55ce84fabc911e4e5beaf40eb4b1554494edb5783ad54ab8c655db7394ada6cd16f25eaa54cbed56eab096167c3dc2bb156665a5efe5dd4326f5352e733d)
(k 8 15 0x2aea352e8670bdc36c2cefb4901974330a7c4ea44206e2a9a4854a0caf17137a7db6cdba87dab43fd8c32cdb66dc458db78315a45ee2aa97145e7a9ad6ed27297513aba8d3b8e5c29e16281abdc5b7833dc284b1aad6e8b2727a34d4e20c992359767c69a5d3a55cabd842b6a1a776256c7c4e95555c1445a9db08cfa74cd14e4eab4668d3568b716f9f0daad4ee74166d3a1cf63f7b6d8bd2869ddc5ca36c6dab7271662759614f616dd5cf7a98ac89f3f8b3ada7436ea666d4d19a9dadc9cc382c257b7b4c5feb3879d9bd12e2cd4d0d697b7b4c668b3cd8bd0777b2cd2f87ad8fbb1c7e6a2ccb1cdc5fd79b2aaaa68cb15ba6acc53979cbb4e9679d5e5739)))
(br 89
(br 173
(k 8 12 0x2a335085a8dc46daa236cb1c490363162515035505eea341a685866b51312244816dd16fa5a4286eb4513a0ba9d5ed46aa24a9d514a28d34e91b7d14fa28cbaf75fa8d3657331a26a8d50d13a96e6d448489b4a94d58a0b544b467a25c579eca318a915e81de154330bad0ff688abdc41ed377b6d850e1e6b9d4f46888d9aa7a3457a97151288419d4c2235422f65ed52b8a867a5eb0d3b391494492e132c5409510c8a142ee750275aa81bd2e9d0d6d514d4b93a2648d2056ac54f846a5cdb013681369d58e6dd9c5a98618e6d40d4c63cd6732d)
(br 162
(k 8 13 0x1892ea6b15142ac45393e22f2b4282aac51748df4368552a2b148af4909061b462ad53f2d12279a564ac4fcb52e61a746882724ba5b4cd612285588a72568524a91be81d6aa8506f46a64539625d9689c9ee49562915e8c594bb8d9d5f0ba4cc4692c5dac96e9aa5ca09413088558b0d3b8510a488e51a65ba5c9c9cac3099496e23952e61df53a152276e2a111a6248d359592dd2ed19e9272e3752823ddfe5b691410aa5ea458a135b3d2c6269e9cb6c42a6a31f7926b67a5cad4e214ab8b7c5a45634d)
(br 151
(k 7 10 0xdb35d448e8b0d345d69262f0b552cf1da8ccc506e254d4f554da17b58ecf411575d4a094363c4d569b392aa59e7215268d9d498e8b8a93550612a5a21a29730d3a2d58b1dc9818429ea66daa4eb550639d6ce586e3391465bd8e99c770b2d)
(br 52
(k 8 15 0x2b2e51359399d99d44be872dd57a0b3d46ea898ec843153e1a289141abb163a30dcb2d2424cd964cdf612153c74e53ce962972d0a5c754f211355d559a5ce73a32c16e6b25a81c7846c752daca6b4bb89713cc96a7ae52964e89d5d57a9e8a0d2e5b392a9392967dcb44f67296e1c52e7214f4b96dc6c61bcb74d42265a16e892ae24b0abeab9ac27e5a8193ddc635354cea214f1d90869a9c5073a9d2f459e831d9c89f175a594bafa925c49db0c74504da13b52cda4eb1ee33996e14474e596850dbc504db679c850d4438697391f61b6972de4d342d485969351c24494eb5394709632d1492d16a8d16a72e249694314f759089d9c890c744ece4e51b8db13a61257173983ace64fcb3588d2c4428da27d1ad116e2964b46b4c4f91acb4b85053b3908d27672728dd8769)
(k 7 11 0x121122908549d44ada6a79ce349c8959cb2125739b4cf414648e167239472e4e42bd1024d49ada5859c9cb2d1ca12275214f710ac5040a165a2fa85908b63a2eb7d2429ca44e55e91d18abec845389ea913590a729146850ad2750da0a736c868228c743564250af49c8851b458956428d0a98c72cf85409d4da0b2504ea8503a8635bd2d3b449b63a72cb42371)))))
(br 75
(br 173
(k 8 12 0x1174193e7b0c797a6a8b8cd2b430d8e53e849db3d543582f53a8361cac31ece06bb3adca2d64a8bfe9203b1dc9fbd89b3ccc363d44afd166a28a54535a5959c1d9d2f167689a661d7e571b15563a2e31d5a0f6d118e16ecd58a8d3f2d1365e86b5b8bdac92d1ff4325a5bc7c4489d27eb3676886294cc734cf30bab451a40a6e560bd36d9c5e9dcc717aa709f31e5a26d9a244c35eb144f8bda0da64d8bd61a766b39)
(br 180
(k 8 14 0x31d1722e68cb4215754488558c8448a56e522e32d2d63865a7e42122cb7297450e362ff6745d9618a68d9d173d84e5a36745c8ea8721ab838d9da60569c5a6a8d9e56235630d3469634518e21e568b95c4e6422354e31cc3958f4619c234450ea29dc851b7525863a2f850c58ec84e52ed64a183baf6c37294b297552773d29634e767dd3e42152c395bfc2771f1ad364e446dc5a20d76704dd9f07399588309f18d12629ac59cd655d43419fc3596262e0cc1a771f90adc62865a349c9a53a58832cc34e9a456ac4659868d38865a748d13a46b447fb1caf35)
(br 166
(k 7 13 0x4ad4913f2d167a1b9495866dd69296848b2dca5d12b25b67cb85eb9545a18b1cac55e5b67a88a4b1cbd394ba2562bf2b99d45452cf3903d689518b81ed9e932d17ae525d6496a360d6891fda22372da4835d9d3995adc30ef61f72da48a8b0e56ff0a79c86395e5a2f4b134837a44bd29c61ac68a4e446cb4a2a73c32fe8f95cff35)
(br 63
(k 7 11 0xa723b4b25aa491d396fb3b296282ba95490a6b2d9db3417a7b1a2729ac478eef615a9caf448b44e5b3835932d10960ba4b9d9218daf4eed30ee419cac31ca4086923a81438e558a6ca0939aa9491a32d396fa4e52d39492d24a8a725f68767ac84fa34911c66acb)
(br 184
(k 6 10 0x3231d57c90d54a1a9647490942bd24a4e52da8a34962eabd2ab1d151a5cb5035923626e3e13944b44b3b1c63c84d6b717b4da3629cf731e96ff12d273c31192113b391fe53cb4e335)
(k 8 13 0xa5dec4e4d64e6664e5a272d9c5055996c5c1a68d5396226c52eaaff25a2ad658b211364e66a8b8d313bc9a36431876f4ce424852d5887726b67538771068eb1c556a31708ecb539358cb4e6676702df3b218e899933a5d9e72c525ab10eeb3a9f66531623594e121c190c6b6394b8b8f704b69c7c30c40a9e427709b0b74d9ad6f90b1c5ed4b4dc5c7a2431f048a9e6a2fb3b2c49da9e427708635b1c5ed371713e1c5e9fe2f4ff3586d08626cd6c74e838cb562205351a2631a27753896a42b1069c74f390a9c2b65a2c3359c9ca9dce84e547351e7211215bc86274b135b1c0d67ba3e9630d3717c38a8ccd57139b3d2c969e69c93d72954485359c9ca79b376669))))))
(br 68
(br 173
(k 8 12 0x9e862a862046c686dbcddc6eacd0a4df6e228717063df73749aa8db54e9b510fb3d9b615a4e97b5259a35ec2c5c69cc5ebeeb49bed46aa29c59ea2618c3699ac14ecec595cccb4975554316574da89551ec31d02344a9b1d6e9b66c6c18f5484de0d8f4945cc78a891d5363a2f55418a58d41ad5161c5c20546c7568d12ae3356255d8ea322e1ada255d4163a6d3f2d05bcec23e7716e6b56b0c2058a4b4a0a7c9136a6c2d9414dd4d8e4b427d3767096d9d462ea96d9d3743075b3c7da20d6c7186d31550a0b469b673598a9b9585453e6b13a5c6c6536f683169ba969506caaaa7a18948d569a9b0d3b3981bdc7db739)
(br 180
(br 184
(k 7 13 0x1b65a7148432c2348ad38d8cb34d5a152376192c59ccb0ea66a6e9650d2518d4f6873b23b51ac84f89f659a66b2b4c3be9bc4e986274a326d3e2b407135d0e7256a7c4d9ca28d52c33a92d334ad588d1136e54cbfc5486295397908b11ac4ecd6a312135a6d8e1aca311b5392d3584f9ae868fa6da2b7035d0ca1e0d9a27aa98d869344a91aa148751e9b6721b43ac7435b3642db)
(k 8 14 0x31c2455adb18e6d8c736f0a6d09b6daea31e73212ce0d69ba185f6ce9b95b4457e360e246d44e156aa428d6261b94104e136816e9b63c7539909a230ccd729a436c61384da47539908fb4ada2729391b459e72d1167baa732125a2bc63a6e422ce9b688752b45754e0c4ec21b6e728ddbc26d86f70d347a9ca60b79da8c23435adda2242872dd8e9b11b909675b92158b6ca892b47446dd49ea3b3990b0c7a12b689cad30b79da8c1a229c4895b443396ec73591d18f2d2573d8da6c56676234852b6a25bb0c8d9852a436d0466b46721d435b351d90b6c4f87096904d24c92dc29c218751385524e49c93311b3914e2425b679c9ac59ec659e7259e571b688a3132cd132cb30dca2ae8dc74214cdbea64be96e968b5186858e84fb2c54b0d1b7511d9d96e66ce6427f))
(k 7 11 0xc68db999558db3431429ebf678da675118e45d5216f1d68cb415367c885497b37a89671b4bda0846d4e35d9d1f68ce41a7419c8a913ed196a4a06b46da32d5b83097b412c423f39c4852ecf3935b459a07ac316a1969f01e9753eb1668a946b44549752fa3d4884f9ad9abd2b24ac0f4bb85beb96a27f)))
(br 61
(br 173
(k 8 13 0xa91369125a5e97b59da26dce4152835096e4d4bd3cd5e0a1204da66aa4419220da914f42a502cd9c88196b6d362ce939bca8a5b353ecf30816d8a6c9e6a8b8a11393699a9133696a06fe46ccd2a22a49c9b5032db3a6d3ec51e611f51a0cee04b4cdb3c6d36a93440db1b3ed53354f86b31459c336ced13588162c6e562aa7519a9f053c6f634193f2d2f68f897d8d7b4d93329f639ace5b6a713e969e6958bd26a13e517fb444f936db9c85ee6cff0bd9c9a796b6c5489f2dd355e9a214123d544db1497c7db6550cd8ed7a4d4ff6899b151aaccc3ca660a21b4cf9dbdce4aaa732d6d9af3e4bc99a0c41cac95841cd57a25a752f4bdcbdb739618215612ce99ce66a30e56a90b769986bd1367db46369d)
(k 7 11 0x58c8ec5c06b68c765a136d136e7367050ad491958919a828d041b5aa35536514cd4ca445166aa16d8915e8911b62f586a154b141acd16d8d11b6551639a97b545b79f09b9a95733f675ed636de26720fb4fcd452d36d11a2a48759ab6e5a18a9ad442ea6bb3a3ed11754bece5552bafb6e36a7))
(k 7 11 0x36c26e72d1141aa95b5345caaa7270cd40a969abc6da7c1acea378752aa6d2270830d53692c695d14618db3a97a137892bc8f95356ecf1b9ace542c52d211b9aaa42a91b061289d71adbc88a92f446c9ace4d641b6d4217adba093905d4dc6c9cc7c34c0c69bb3c6e569c9ada2a704b5369968856d65c2f7))))))))
(br 127
(br 141
(br 161
(k 8 13 0x302a13853f48c2f5a6618b52a53697035dc6d21875b9c93313d21ed2a5b1cbe106d330c6888d0bebfa1d8e9b4b8a913fb4af45aad2d191811a7921d8e9b6ea743753a31e5a11eab32d9ab10dd4d84bdc44ba6d86f71a6658911ba81c0841b0dca1ba196cd36d6b710b8c956daf82d6e33da592baab4672171536cec73965a0f2bd1855e8549ca750dd5670abd38dc472ac4e10bd17b5913a5d6d9625fc60e733f0e507aa93adc45a8990d6af4dd9e7ad1b4865b34122bdb4b6c2b77f256a6d1d3fb4d6431e5a31469abcb694d1eb6ed36706dad486069ec57a9131cd623a48d9c9584b2d291b3efc338aaaf523b13fd2ea289)
(k 8 13 0x688a6ab29adb1564fc438276726b68b4c9fa922a367176a163b0d375b054b0ece4fc27c865ddfc2449ada53f5b9187f62c93c8cd31479095ba4b145a41a6d1b4d9d219ea928f1a26da425c52124323bf834e72d12961eda6ce0ab35b46b75544b2c41a46628b1525a2fb09eda6b648551070a855236d21a8da68e19a51112908c766aa45e52544d66be1599e8af9c49ee3e96890a7558792a2db3f86d9febe5565f4d3744e53db48a8d565e187a6b6c29e9acdafa0ec6062a9c55e5ed216931aaef747053cfca69fdb61fc6da9d7665c8f594335a27b55d7e663226da84b512e4fdb62858e2845a4fec55496b510106a95da84f25353f6dce42cf39448a10eec59fc85872b))
(k 8 12 0x53c28c3ab0ee290a9a9fcdc18b3f9bb4c59c93da512544c5147679fb2c27ec56d97b1864bc851e25ea906b205b78f5980d74d6ddec61a732118b3f9bccc5997d9f8659b6b34fe5a0d634a5eb30d4d2ea22a2bea5a6bb8cfd3a36c60e7e4fd6a6edc4b39b7411464fd96a0cb44fd8617d35cfd965353f6dd4513432a25a4e5169c194b3def6af8b4c969f519997114e5daccb89536939461ace628b4b66695c52f59a87519f8b31677f13330e7e29cbb59dd6432b))
(k 8 12 0x7f31a5a792f410655a2436aecf22ec9f9bc5dcd50ea923a4fd362bd7a06b26ece748714e6426d4fb147292354afc25d3e242895482b55289121449514ea5d7acb14d7b885395622bc9f4e8bd4754d2b65b949a88e527ecf2d44b44918ddb38aaa24a5a5d9620c91868a3f12a929b51958c4aa5518f84b831a24974cb2cc309b2f59617a909a439205875911b61826506c35dc8c5697a9e8b192815ed25a702b12d3511b69a28c3383b2fa6e7e2bc27506c391b6e8717))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x10000000188000000000000000000000000000, 0x101140200000100000000000000000000000) :=
  (k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 112 238 (0x10000000098000000000000000000000000000, 0x101140300000100000000000000000000000) :=
  (br 134
(k 8 13 0xa5a6e27489a1ab4498bd5dcc45fd1c538892b5766895b658a75fcfc5f8792fc5f926d214ead2ed4628d3a2c35328e56d47751465de87672574b4888917e492627f16644a8cb0a26135b4d6cfe51a741acb0a04f618b1311628e7f4b448bf44c40a8f4b59a464f510c544897ab59e51ca3dfe46054dd68f2305b976d554822777bfacf59569b71a27c58d064f9895daa45497e25c4eacd96ad5185668ebaa6a1a6fa44db13aa141674768a742ef1232d2e32cbfa3aa4b3854b2d465f8aae6461044d0f06315fe06db3d0c42d3e837f89ab6d32d0975b9262dc931265db2c8e976bf548a5a44a72ed7a22443a444b4ea46a1429afebb19d448afc792219da1d050b1d2221bc20f0ab6a153e2cd3719e834d81e6f28553cad8b21)
(br 141
(br 104
(k 8 13 0x485224eaf4167899ec89a4cd61edeeb50533f93609d83984e516a4e832a5e5b7f49ac44bd3a274aca4c18d266b5a85a8b5b4a424b089268e29f58aac1cd23359260cb210b59ea5e9d5e8b51264e67a6b2672f1454f8856cd4549c858a089275277f266484e72b58abc2c7691434bdb472a5a98d24c60ee8b9184b9479edb4358b3cf6735b0c250e3a2ce5f72d25262a72f2d291c844b552f74183da44830b5a6c74b3849d9c7bad8b52469b3989adc898a97b8a10f69fa6d8a588369452fa44284da44c57d6d6a44c1beb74d11a234f62846f26cdb6d48ce448883d9d6b1d12358b9526bf04486ba2a757a27556121838a944a7d62cb)
(k 8 13 0x13a299aa7c8991350aa44f93f10e8354969244a956aec2eaa91569d50af42cf4d41ec622507a989728aaf044a6d6e1775357a2e4224444a8a4acf69d0a58a68a20d3a24642af11210e91484dabb5e81b53a5ad0ca982ca140e67eb5ac8bb0635dd0c449114d4f733b3a1c5aac4139ad97a7b091166ce979ac4c1d96750d2e1ac930a99c577459f85ace424eda7183c853ec511d62891abcb145811a91a3ac44fc43c8cbebb54891090a2e0eb15e8569b4c7916a9cc458e8e1a6df2372afc5882766aad26a41e42b14f89f17d1ea25452660bb754490709297a2a7420e714fc857a224918794b891bfe0f350ca4e9074693396a8b49093bda669c9471275bb4a8b3f0ff44cbbbf94b41e3a1768d9cc8552cb))
(br 136
(k 8 14 0xaccac2fb49227355153a0ba6297f495aacc51d3a2c69f4ad6ad11753e8a4d442fea658e93454683cb2d3aa913a0fb7d53451ca94888d2a5762f642d6d3f755a8b50d5baaa4badf467a5ebea746296b4da8835a62bb0bf46a9a9ed1e8b3f0bf5493da398d4096329a9eaccb38a19eaa67e0bf315434d266518adcce962ce269d9a84eaec2cd425ab3c2aab6a053ac59582491a2266750d344f91333cf449aa441ecaba89fcbe8e5955514689e356d40955056d4241b28b3176ab9d16aaacf433d5e0ce41a85676d249529d68ce40aa458f28d17640afc5548d2ab3d44926d1548d11a27d17e4e52b68cf56a5a42ccaf36859afc48d5e6f48a344ad1a13e715acf58b21)
(br 137
(br 144
(k 7 10 0x25c6299f1d17ee519e59d434b8d172833e876726f550b567d7e3b75246394ba2485d4d2b3166cf2a92333d0254418a53566cf4323b4b0c5428b4ada6961f125ec9f2cf3b4f4bdfc5b96623a91628cb2fd5227a8e85bcf51d33e1caca7a8edd56b39)
(k 8 13 0x126b327c59d4409d56acea33509327e9225d35b491d175aad245f4bed56c256e9b35a8ccc67ab63f8b31935ab16fe2a42de9ab58e867a7cb4862ab56ab3a981aab754d8c33c6887b5a96799d6c549fec69f14d5a8b7cbd662cd531da48c5554bb83dd854db18adacca92c4c5bfa7c3152e1fd9e28d611b566266cb2fd52ad9acb44b6c219eb4ab66db388131b8730f7b9787f18b4f16667cbc2b64ba7c4b49d49b3d6a1ad2a65b5b16a48d356e0daa699f2f1755094b36d6d6767688b70349053ac53442fcd5314d21e456a44142d1315020a220b3cc556a76b6b315a12eb368933658ad5faa66b3904cd513da8d6a25c4b94dc49a56606949ab4568d2b32de9c96393c8d7ee5))
(k 8 13 0x2b5660bdc8a468a2fd6a5d5352d44d4d151857d4d7f4591863c1cf16c7dd68e14f45b1afca88a6afe8a53acc2fc91a296b259f92b27ab313a27ea354b2c2ceb29eb144d54e4d52559afc518578af5aa4c2bd22c55fb467216da9cdc33aaf5d666151b3cccb6d0d2e0c5cea34bd40d544696a2f457a159d0bb89689454f414e85ce8b5c4db58b2b25624c68afc5ab3cc5a1c748e8bf2cd1a09346b2c53afd520d133edb675a857db44094e599e463d2346a3a91049db6ceb562ce64307)))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 112 238 (0x10000000088100000000000000000000000000, 0x101140310000100000000000000000000000) :=
  (br 137
(br 114
(br 89
(k 8 13 0x12711b351624682a66a8d13dc49293345085266fe2364a6911a1268d48824d2d3249c235222868d0ffa1a6423710ea2745124a91122392ce594694349d334511a29a8d11a93489434c9a7966b25637696374288aa8d036a65ba1cd0d46846e22c4b48fa1b5ba9911611f92932912b84ca44e68da284ca34679364896a6b1ba1cc57469542d4dacea1a6e82fd227315d1a2934e244c92b62ca1c8d1a2c4991228d1462352227b88752c42447e51a340da3f28d1a592668a0ca9598c9b0b549932a912b7f95132a34d297)
(k 8 12 0x4494b969ba990994d952930814e822e6db887da2a6d32cf0ea328814e8a31527b13b22d4723152dd46afc2254e10e690fe811028d4b837503510ca4391acb0a1d45033b5184f9a41fe4eda52ea6a353624e549441f489a18fe2253625d526910d168514b2c6c953a8d092d16861dcfe28b255451a8149ad454f163fca7a581fcca8aafca78d9515ec928e23b94f3b518af9575796f45c6e9544eebe8123d9c376af4347d36b1))
(br 156
(br 64
(br 90
(k 8 13 0x5145948e8e6f3612b691c7cb697a8e96dbc941a29642c89328449b1444927ad6686d2bc91b6f1a15b4f96e5b5320e8a9072db151e94324c8a924c68b38a8e5222b72d22aa283e94e28cd72dad8e53e2a38d1a6b6eb45dd15c692d25a53c28c2d64acd5c29aee56c46e16b35130b41b696c61f1a45541b68db14628ca6abe3e5b792a6ac98dd8a96a0d14b36719632cb3c294b23acbbb8a8953bcb6e2a127792876d2f7850f6519660595ede5b7870da5deeb4b12e5645ba25262bccab6cb22bcdb4fcb6b70d04bb69070cf15a8951658c5598b32db072db2314fcac55a72b)
(br 150
(k 7 12 0xbca26b691adc8e8419b51ac50da2a75711515bbca256ea366a642fc5c762b3518bbd64ca8bbd6f3b712ef6dab98e157adb6c5b6b78f051abcabacf1f6724e0b393a875702dabdb72a55e3a48d1b7118e3fcd6f29d)
(br 160
(k 7 11 0x11d62841a657b850bd5b90d629b4868b3b0b158e97f49c4988adfee31d2da2f6378a70b0d3a82a95f430fe57afd7a9116e16e62a4c49a5c24cb3979b8d0ecab6a26b624c676cab6b16461715457b5ba4c62afe2acd062abc51452314ce28acc32f1e6d89728c4abdc284dd6cc7ac6cb8eabd0a369936b3a18a5b149b097628514dacd2626d1541c2b6b3bd907c3b6ca2c8d7e9d)
(br 80
(k 8 14 0x1460ead3b78fabd0b8c36f6316da6d17583a2a1fc12f7a19c750ea338e4491719a9673a86d6e960da1476d2e8843fc20a8b9b418ce26c7f3a8a43e8b331ca3418b33a8ce390af2cd063392428d7a135ceadb5b20f45598a3579670e2f45ea8ca58cd96546125ceadb71abd6c5c56dc88b319c7b06759894a31c8598fc2528cb2062dc4b2bd2f36519dbccd4934591a7434c36eb69b4498a1657e1123f9dcbf28d7acd)
(k 8 15 0x5eb348a915868ba8df0d4758a6691d5b5329116e0493589b3eabc515a693856e46ac923c6d166ab34e94441ca617e16e53bad44a28bbab74b63eea1b75a24c837117529ee433957b692b106ea18a59afe8b911484130e7fdd4a58cf26b07c398d91dc46b4aa16eea674411ff75a8ee42db23b88b333d07ba94531f751a8adacd0733c5ed1455de89336e44720a318a971274bad8c51169391add9a4ad572cec6967c2ec452f1e30b4b61eb2496477129691a22890b8d6e9629cbd2226748251acf0e4ad71918e45fa220b3c3e7461edb111cee4598acacc56d664117a8f98a2456656e9611692ace4745149592fc28eb25faf42a89ae756dac97e1b4bf08b41d6546b31ce453a8d)))))
(br 141
(br 180
(k 7 13 0x9d0b54997418ea92bd3e07f26c4e96542bf18aaf04f638590f58aa94989ea2a2c88aa6cdaa115b14a9a9112647e7a1fd45a6aa56e752a6ad8dba18564f644b14142935494d48adeced504da857e1b43d92e915b89b2fcb39ad6a41c9126c62adc49a0e62ad4b20dab712e31536b5448b7015cbe935b904bf54a342a58a24cdb49c2a4f71f5f8dd2442ce93a19b56e99)
(k 8 12 0x41f1ebba4c6ea0f6118f4bd264be2a83d1417f4383d649593d16f674985bd840fb895bd9e2a0c550d26bf83d4c2dcf61593fd6a8d26410eceb74d97f5657717e5be3c18a8d5b8bcd156dc1d9c376ce83d4d275b093ad98fb7856c5f5be3cc7bba3e4d4334d33d823522cd49d6c5489132848adc63aa51a179a2aa4a2b129aaa29150846a6c932234512624d8e7f5ad345349d4d8b731e1d51d5be648ebfd26ddb3d2c2fcb7634fe0cd46adc46aa58e04d86d49e3cc6adb59b3a356b2d))
(br 75
(br 76
(k 7 10 0x34ccf0cb36e8622446a75a6bd1224ea8a244594d69d06b4ed0d1a0aa9d6989312622c666da7552b31522226b24cdb538a91574ceb62368a9d24566c50736d8db4188b36d6625a22cea24cce6d08326893cf94f33b34d6b7)
(br 94
(k 7 11 0x69a7434cb5274d68d08327caa368eaa10a1504ae9107d3a94228433e820d65550d0c509f5224918a1acb332d3a33c4688ad4542d313ab316a56d42dbc38b50c54e95969a86461224e894919b61b69dd6d0e825916e658cb09125891c29ac9188d5bb35a655c698b39bd6f870dea1d05b689)
(k 8 13 0x33424cdaa913d654ada7b65549a653d4b9aa741544999d521b68924d6eb515e24d6636c930af49d045996e650ce0c2af498771662cc9b5bdfe8219ad31a786abed229488af2cc3168619d26b716e59508b716e6d012e820a4b68f6d2b766b143b84d9b6b7bf866b4c1ac3eafb4a451243423f2349859e45b6650593d96ea11b643841add9a164b719d4215e93065a245c6b629e97cd20d26cd18adb1eda5527516650d6a146b538850d5135ad4c2154d324c5b99d222cc1266b26d9ab70ff1972b2592b33ad512112cd1b51d0cd4db141b4554e89d2dcd651acc639234e99a47546b52c8b72cc87053c7d26126c765b342cc5b32d1253a8d528d)))
(br 53
(br 207
(k 7 11 0x4893a10e9c6d95429c9f65893c8c0913dd153acbcd546bd09f93824ccf112e84fa75515e89d4452310d338594ea4d1ab50bdd6d4b33844932cd458b536e592b69f20d46314459d49da7c18e93ad99d362843692d66a64b56dadc2445ea766a5b94f0b55b94f59c6f1233562d6ca78c633d2d2615b44addb655cb79ff4b2b6b7cbd36af)
(br 229
(br 90
(k 6 7 0x19c9f24224ece19c9f889741fc9f3989d22476bd13651926445234e9452778739888a6c33a4d8e8d)
(k 8 13 0x2b6288ea9d09f51886d6e4e9906d4c8d548b3c4d5111cd361aa9d1273aa4526c513219d45454c21268911aa106745839a6d5e993681945562a645048e24d4229b27329d449a352253c8ad5c1844d4f6516a8b6da45a4a249126593a92326ca7e1430a965946837caca5a777130b674cd1434ca21249f092933a837b14124ea63a6daa1464895ed30671be96c54c8a7d2c9accc9da9663d3563d9c308f6ff46d6d3ab31321aa46cf4dd454c22ae9b1368d0cea1039dc48d9688b1fcce3aa64da5a42a28951836a24734da343749a4b44912dab9cd3617b93a3f5b06d28d3cce9966adc57836985a2a74234fa91598274975b4ed462bc5b84ed9e6a1dacc1da8e9652c2754626b878f9a793d6c2748d3749b57918d550c6a8abdc6872303ba756657b6e82bd))
(k 8 13 0x146990b73e8b76aa2a6105ba6d125085ed36b31263a87529e67ceadd326d1322ae0ce8969a655e0b218e9b44a344b6da52f2e2465129f69116ddbda656ecd036cce26c8b499d449a356612606549ace4e7513524d9ed557a44338ca3e85099d1228448c74ba0d3b4d6427ca224cc2184499447213787449cc56c2cd9e5ac746ad44c8505665ba642f4b311a5e8674cadd1652c1d5434557c84da0291644da251a1349b049deeb6a199d32b71421277b1375b4cabc50a96a0af59a069d351d3a94324d1ab30753569a8eabc7f8b31674b508d515edba0af52265433d944f5422463a5d15e6996e284916daf426ce663a356b89)))
(br 42
(br 196
(k 8 11 0x26411add5b8bd8a9fc1b5426a8a127a46a642cd0d46ad4a241c1b7828fc8c3a84190436a8d1ab354a9c9a89a8929159891a6491578a348d115ab3c6689e8abab659b6c8cdb59829c9b7fa356a153716142967f47d46dd454b296dc38ab9d48db8c8cb2ada5956dc396da093da5d6d6e89091a7e222644c922b748d662cccf22a1d4d5adadd114d8bd1aa5ee444f646a12d45e9aa354bd07efe0debda9d05b6c5)
(k 8 13 0x25a50a64244994db3c0cd4dd9c4b536a5c351215226d42896ea468aadcacaeab284f50ea12e867912734351ab5020d52d5142751221c9322dc41106a354a354e26448a359e33c4888d08dc4267a32c9372f07f96c7b19d3653d67a5d6d12b304b6b6a9245aa244a13a92d444cf4cb14ad96a1aabd3154e2a5355788f9ec4b58b2321a62c556e1ab3511ab524623e50a766abd0f61fca79dadd4622a264c5ad848cd5114bd9eaf11ab522a29c27ca62194689adadd361468d21a3eaf5979f))
(br 196
(k 8 13 0x1468b1b6cbabc4cc541651a29d422dcc529c4556e7f4c826d5e2bd7adb13b0cfb34d9b6b744b34b28ba2257a1366734d1ab50cd3a91a15bdea9aa15e8d52348916e99141284ea46d442253659e1cce0bd1297e315ab410895ea8453a35160ea6ad351d19ea0af55e29c46b15a6910b314121b693aadd322dc468754c85f97c9b50a2c2f70e435454c942af908b4a6c45936af13ebd284538cb0671cd6e9b448b21268b26d428d0ba26d062dcc52c836adc26d12af33826cce45adc43512af3aa659a0ba9317a89146a8873698ce8d5a8cd1946d059edaa6d056936b54c3ac650859a2cafb49410b3a2e445051606f62b555e6da682ccbf8ef8f499152fd6f418e85b68222cd3b4add9a750d3508d511f2b9aab70de8fb6e82bd29a669a618a53afc5b87b0ad669345824cda3dadcb533a352229)
(k 7 11 0x13522c3dade1f53f5b135cdd2c5456e4ce6b3b14e9192788b2c3555e265fe315750892194e67abe220af3ac549d8a3ada256e9b08b5083fadc5398acd4c81bcbd6294e8b14eaf0fe49d536299d2210c6716e8b16e33536af4490714e7b20fcb4bc436a2264bd62c553adb)))))))
(br 142
(br 138
(k 7 13 0x2829b34c0a76d8db38d444eb4d6a13b51d7d575b85aa6c5ab4c4c8895aadef26b05aa6ebe25ca7b2e6b157cb9fca7a4d6e7d16a29ab516a71a88af0e2624bab54d896840ad5266b29a53549cb86f28cfe53d267d5bd9cb08a0a45320ba4ccec48adcd3348969a74f534b6a9ea6d465eb3282626a2a6899151c4a9a1aad72a5444df124cd044bd36fe0b24da4d9ec5)
(br 144
(k 8 11 0x2c2be8cfa0a44a916a5e8936e9438385aa359e16e5ea0e910d596aa73a53126538936e92b525438389b679172f449b7459e92a1c1ccf298a3314a70c746a4c1ad6e49b745aa92a1c1c538935ab3c7b8716a1ab77598b3838a5adc5d46ab525a1ac97bbacc1c51b54b7446e870749820eb5a8e24638a1ad60e4ecc48652652f4359dd45b94343483dd56b87448b32b2bd0e21cd1ab5679a46991b498b70b25aa4dba4dc4989f6dd0e0e12651ad59e7f)
(k 8 10 0x659276712697acd4d167af8cba1b3c8395fa6c6cbd98e41d3a59c59d1b4d2bf07488a1c1d2b52452cfe97d9d6a166b08db1b77d52e871718a2d5672b28668526ac9b76799d440deb32dc24d5e5b924b231ca35c49993328f2667cbc7f4e9372a3615b462c8399f43b09434be9b49089a0943157a198551b09795d4bc96430912469fe9b675a835513b518e41e922d4dd027a4d8f4db3c6c49852567acd351a2dd329718e5b81477144b55661ab4983c15532d)))
(br 149
(br 138
(k 8 11 0xad8afafb6c53d3e57d4f57b4cada6eafa6c629362bcb5698b11b69b0a2a056ad30dd28acd35a1ab716a53d45536d2c5d89449ba5ead84d89b5b9336dd3549af815c6b5baccd3a780d6376b6b7598c569d3c62cd62d34d6297b4cd675fd889720436d36b11a6af0d3a7abeb3cd99c5894d2044ed4dbe9636dd7d360e76929ab517d5aa6c516fa5aacd8a1574b95c2aa367f11b4b9326b0973397514fcb99c8b2b86722cd6b316232f5757c9da8b6735a6d6e7d)
(br 144
(k 8 13 0x53edb3313634c9b3fe5d2319a69c1c4db061ad83a2acc1ae0e0fe6b4b8dd1167d6593d60c1febedd4d82a4ae35a2d66b117541ecec1897998ac957cb95c699515995f4d9ac34d2f333494f041adc33acc3dcb95c0fb3baba9ea587dc18511f436d2e4d8f72e6bc38c5959b3db40d2872356a32ed35b866db4abcf563691961953f073fa24838a5b4e462db232db07169888b4d5d5f6d8b6d5e469727a83c6d524446b46cbaa364b236215065721a5e9ceb215e1a426e2516b36aa9c5aaa2544c5599512bd36cf)
(k 8 12 0x1110bcf04c25d6234d14e578a72bcd6071579ac4ea9d2f6909f29ca88a89fd1259b3854a7c54a5cfacb12e10adb0bd6da5eb616aa715b44a84444cac5a68cdabca783b4c17b755aaa21593dd2c52d1a54da408d5ad36fa2f4aca36eb51ad95b20f63169adac79724b4f31e10b7dd38d39288d36eeb67a2acc14f5fa695b062df65f4d097cf53683812389d8cbc2dc9f8891b5fa6ad6ea2b72f135b3d2c33536839ba36d6754caca369b5fa88a9cbc0cd469ed365e45651b7da689b6ed9cb38a9a9f0f07a283e8875b0a7a2aff070a15aaa25466a29ccb19f5384b16a7bada6e975f16dac94d153519a8a689b3ead4a6aa69614f9b63d250cb26d626f0a8e0e9b59a2d9ed31b)))
(br 79
(br 184
(br 138
(k 7 12 0x102baa744e9414b4aa990a0a5a554c8a0cb5628501fc6b399f4754c886b6d89145a7a769725b1b428b10b13fa653b6921a2fab16e87f9c57a14325668ce8bdba9c4b4a83254e82cd3a7516289062966b1969a50b510fa3a8d31d53a4b4cd2c292965620ec5164aa15e984498449d449d04668fb7d1e8690fa9907d5b9d4ca2f54291)
(k 8 11 0x5a5452d2085c1b6e8a4305a6875ba8882a141aed29966a244349d428850d69da2accaf9424d6a2cf149a895127b69449512a22349da1da42a5690c766d45275b4b8bd3360f1b14e29e8a3fad22ae1a45a8108b26f628d16e4bda58a22425db6c520e36d8a205662d1f56223458d841a5696287d05ad8a2562851020b43592e73b4a659a23628cd6af06f40834cc281518165028535425ed299a2acc4284b9ace23544b865d7dba712c838da532b14e836d8a4329c0a316b55123560f050b14c87f4e8cb63a5cb483eac4fe63c6d532d))
(br 177
(br 162
(k 7 10 0x62c4d69e48d1650d375b09d598d8a1437a654d58b2c5366a31f43b38b3a9b6c29a65d9e9e1b681a9c54a78c8dd6ce34f6737431f7d88cd6b65245d717676589714da7ace7b09d6984ec458ab36dccc12683d0ebe143d88629aa669ed375b0f63bb064d45f4ef7bd39b6115c7b065365ccecf1b)
(k 8 13 0x59a4ccf16aa88c566849b35962cdb73305a6cf33499434ce0f1b13629d332ea3889329d0ab56d829a4d078dcb410b51085a8a066e24d2da08912cf612669315105b489b2f29ab2dba32d9e18350ea250d351bac1aef6766b2ca6b6e66204316a23759a9b0cd1f46119b9aab24758b2c4ba0edb968a8aa73718b495046da5c26ef66da062a25a26767b4a245dd5f3b977b38530eccb36e869728618349d9e67072663152da4c56367f135a889ea6b05b48599475112e82da43d8ee54566db9987b17da8967b4a4e365242dd51312a8a0527418a935293b50f69746c638594ea0a8dda45796a2d49d50c9ac36c259c8da683170b3530aa68ac94d57e2d9d0b5104cca340acd3a136b30ca595884b902b3143c9af2212c2a69656a6121a62933cf8a79ee0a06534a4c8b36d2e0a6d46ce938daa65b5b))
(br 63
(k 7 11 0xcd06eb356228d6b510b1a8937838a1ab29ad459e552764eea297081a085b8b7d9efa551161dd3a819d8b12dc9da066f152d236d3dad94121a818a95122dbb27083566b656c4d44cdf5625bced460e64c89962ac5360cd274b2414fab165cb4229074998e1f4839dc9b20edb5a97a25c32e77071b60a767a2c55631b)
(br 173
(k 7 11 0x1692d33d514a2aa3352a69d9690ce49ad3990c54370a2a68149d46831511621440ad4891c433552832d87b10c5a8856295117d42d5cb52a96d662a4c718f052ae814d8b10652ca1a890b51d9167d02aac4b63d9dc5ba0c2156e135b090b512aacd472d22a50d124548614c96a2438858d7ca625a669ed374520f53091afa0e3dcd5271b)
(k 8 13 0x1510cd6d932b11324b51b42b148da5a62dbc90859cee5acf0cb458cd12e36e2a93c36a262e5a50e369318a54490d5d621366dac4c504da2d624549b6290ede0b142c849dc559e237532374349859b14214e2b1042953576295125b575888ab1426d16b1b790ca88a8cee2a4ee5acf2864588525d1549ea2968b18da4cd24b496c54c718a36d63210db4b9ba18b3b8a858cb458c849dc54876f16217b3b8a8552c642cf15129e97908cb67e5a93857ed3438da4c7b9d0fa1964da6491aa646ecedb5883eb2c6dacd3a2149b13d2a95337b6d8a544971969dcb457aa315099659156d92d4567643b793509694cfa31255205673b15150ef69da6c2149d5886323566cb67833ecf53336a18dba9dbca7923a1c9caf9234b891a062a29eb393deca9915c1c6d2745)))))
(br 72
(br 184
(k 7 11 0x31a6257544b348285bc36d2046d0cd77511a85598bd67d444984ee341b50a26d336d5988d2bd6d2f59f450cba882f51351ad9453360e12ec6a349db4c6c214cdbe817f9d336cb410fa17e9b1453eadc7a214cd18a9da0df5022744eafa65035c9d7d4ed0532142bf136af282285414dacc10b418693b514fab73a8a304ed857f412857b15)
(k 8 12 0x12308114293598cb67882a259b7511a2259a2d4cd82da4829535b8a1e25b624d2f2daa6d6c6288b499a56632ca6cd59f51126b389359d0a5366a5a4547137d59cbeace852d2a6cd6b62829304b1ed022cd276729a54545be897b4cd59605ed474ab50966ad2f4d08949a4f5b19a2bcb3828694bda5b73312f2935b29659d53a6a92b5ba8b6afb5b41c9a97dada5f4da88bf9ec59d2e59d1aa9d3430e93378db42c1e8a53450db4535264e9bc891075f96e5ae36d31b23624d6654c49d9d6e0a46d964519bd7a1945ed7f410a76dad5020ff511b6c52ddfe1362f5967f2935bbb85ae14408b78da4c4d942504a1598cd5a99cd315))
(k 8 14 0x2bc57a04869dc579471708929eae2a54682869a7502b31a63b88515451a0567150c52ceee12d59d3e6a2a5978bccca899a1471729ea6cd68a08559b1451adc5e96ed38adec6683eadc7f29e2a25c45492b3112a32c2428858aa9c2a9ff1626b8f45496cbc12dda955055992719e0c55e5a8a935a28b7274102b396a9d4723ada2c16e8966833e2eaf0fa2258a31caf86d6e5a54c5f824902c55bdee2a9b09ec15520a944add9a10aa72a42aea2a05669d0a6d4e8a12e85ab905b4b165a17a62a9c132850554c9029b62adc0aa994293a28b2f4bace2adb179a9863cb45bc564e514a6a2b53979154bd5f08ab16925e6a65d0af548b226cb7508c754d8a8949897b1454afc3f87f938a797addb71b)))))))
(br 109
(br 131
(br 98
(k 8 13 0x15b2faa44e85f54a5c0e27f4850a56d376688f0719d94d520d2770ee274d612d91ead631dd6c25a693bcdc4ed5350ca61ace6715aa7c54a42214a92c667a38b510e9d0eaa99c8a98e829aa44990d2f4bea148afc42922276d9a44a62d48aa44d24ad1116aa0d4e8ab309d0a3c87268d8b1216c72b2593f0cd8dd4421454b363745032b35533928e34e463fc5f8d88795c84ea1160867b5a8b72324c5aacd3e2377f16646d275312b54e424d51f9c81c8e90a5516669afe47c9d336d221c29a2c93a9cfd22a7)
(br 84
(k 7 10 0x2744ea4c11b36a3a7553841a64874eafc1d54e2a7454e8991d44b69e933491d1b5223eacc668b6dd63a27d1d444a213ea723a9334ad45985f5b4ff0bf2b338b307db48659f4a7a2c6c66c84ea10a6911e44b3448ca6519f53eb1)
(br 105
(k 7 10 0x48932a713229d22752720ea2449a9923e81a29569d156454fe122b324248aad1223745028d9b631dc5450dfe8a8205464b9642cd0256d2e6fb1ce53abd13a17a890733890e9d558814754609648a0448a1d4e19c50d031d14235881538693ba4526b5)
(k 8 12 0x4eafc08e9f428734eac44f90da989f47546b506959844aac77272a316359a0eda1579528e922fe6e051956914eaf42048747d4628cab4ead41571b5aa421469f96ac4e34311b48846ceacd25685589394b496a36ab1699cd153a0ea9d13abf13abd25a25a8590ac4e22f428a7559824755d8ce57a9d25a51d2b13a96a168a51ca7a7e42b12acd456ca3c991b2733ba994718ba9939b1cac1cd5313ea38acecc18bf214318cb39ac6c658d3ba9c6ebe0833a9612a65940a74434835394228f534eafc2165a1cca354d9a146550ea494712c9cd3ab110227c4fade5fd4ce61dd2625b3b51ad6a22fcff0895a97e112b525a90ac4e22f4ff41db42f51f9cd6c5a89d0539dad63690d26867f))))
(br 127
(br 138
(k 7 11 0x49e2cb1c9d3b2de49893658b78fab39dd9c658c651da613e53957a314e673713e2ad0624eab0fe2d64e936587f12226e9fd8d06c55389faf651caacbca3cff269316ad34d8194fb550692650a4e89d2d53e27f6121522c52aa12e9164e825aa6c2f8aa96a25c289f27e83b7b4d675b)
(br 141
(k 7 10 0x14d0c5a6842b167eb1863c9a4c23ab59881c4a9c9a4c5a8fe1fd3db4d8d12cb089388bd2c64a27c55af5060aaa4449ad6a29c87d246d28965d0c316d251d4daf8c59f8af906a727a890ab3f87f31706314265526353d36c65a56315e4951e13f5a7365353d7e6659cab2bca6a628f20c0fe9f038da4feab44b2e872b)
(k 8 13 0xb519b331a69da672114d4fe7220c448b559a7c5a8b309ad156683b1cfc2856a2756739ad8b4d3cadcdd3999860d63b4d7c2d6c612ea959ce459c842b6a762a7e5b53513fb4b169e15e8f0c53d8ab318a62a4eaa7152b3afcce5711059b4eb6163a3d0d4d2864d85aa25a75b9b8b556c58d1258d3b6995859cae4209149cdc1076944a6255465da5674305d6e2b59882a2935aa6d12126915a4ab96a50d235113b3959d6e4f0d2661369329e7e29ab314f95ccc828c54885d5053a4cc65d0c1b93f2b5acfea226e99d34059a06e2b5a1cfe724ac95cfe431d)))
(br 138
(br 147
(k 8 13 0x833fd26c71b045a768f23048d8d1d07f2fc8f47a4969989630fe4c526a3d4eaa51d6316351eab3b058a2c9fa3c8efecb0b5598b52fe28d06b3162cb16ab4a46e221b890c525ab3a4a0531b185f9ac5aaccc51695e82aa15615985f4dc342eabdb4cc68e0671befe3b12d4e92218b9710b7f3ea0c0aa854c82aa15225f08b1f56217ad196485089258fa2fac4fe264ab2f43a8654fac4aacb13a2152210ca9a2d633789d34637a457abf0924485a9c45a8ed3e274092895b95699418814882aaad6919a490249b69a2ad9a292c44996691153a2a8e9d3aa6eab5b083a98832c627d8a43c1816b71d1a05314993147432d575599820eaf0d169baa44437124350298d8c88a9aba957107752a9115d5025c6622db715ec2f50655ceb0dc4d56b737)
(k 8 13 0x9159a6ec51265994608559b1459931205269b18a83b187f048d8d66c51464c4811667520ec69baad6c998afaaeb322248897b4abf634d8d5945c1acc16a4b5a712a6d8ea204d20ec64dacd8b2b1a628b5551c9334f1634cd618b3313b62d4cd329955155a3873af9fc54eaac52c6a99630d6c5d7cfe5b91d1325ea458b675f8b1d54554aae2e8e54d8b2ab63b39fd9625ca717c11f6daf84796a9f1a6abcf8d3c59cc2be5108faf99da6af2be57cfa2ac838bd8e571b14e58c4b5635396359d1eb62bc5995f574fe56264912765797bb1d5457c366e29d2b16e5bd0d5384eaf51f376984ea0c4ca4445d47b189d2457e08541d8d4753d6c5393e14e9f09dcfa77a362c16c9f29cd283b885f94f6307b48a2c88a0eb73714e29cb4ec4a2167633e9638bcad8b23))
(br 134
(k 8 13 0x8153d2ca196769534519430b3b34db3e21c6989d59a6f2a13ab3122d3a7d6c2ce3e1574c842da53ec50ba50d329d91cb4c58be4ad4e51e6e29695a9d6615eb729e9bb4c48a5a4ada6a712d25b87a3b16472116313e20aa6869baa4526b516e20ab549b36622649c96a8289f20c0e5e94b124aa910c54284099d6a1974b272a8d6caf0c657e3522931434184bf2e19e8f436583aaa2cb25a9c8aaa06a249ada756625ab32845a9669f15e32cb5b482ea665a9d9185a69f4324620ab308559b36a6a0e876d0b3091a8ac649a0e877f13617a915a89b122b5b4848905418eb43a88752cc59ad219b89aac7c4083b8f8912d4be9b9cd6c5a4a633454f1224e636948ee220c9b5582f6ea9116a2d53641d8c5aad2a8d545ec6f68d0628c6997e3e2d45096a552053739adcdd1327)
(br 136
(k 8 12 0x46c1365bb164e8db3491a37452628da8a48e425349d46c48d3a0fa48e7aa912791a7637450fa9ec84eb5519a4494d1029d598b8cdc2766e99a7f692b629cb1ac69f4502aa9eff219196308958b2e369f18a54a7e2bf3f2c634eceafd36361f49d4fca694b534fa12caf4ec6c27f313491b5882edf53aa6ad6d20a769c8c275562a55f330b1af842a9d6a52c5a8b758d353fc6c6d9a4fd1b14f0d6c494ecab6c8e432b0972cca1628a72cc3ab15525143a994284b3237913a9b4368bab5a68a7a849bc8c2ccda2463daa84d9d446cea6d50aa42272aa68bab59e8534ca25ed27523e1748f98a29b4a6431502b509f5a89f2a41b4baa762a859a15f1b166669632ce4f5b10233b5b9392b4f6373f2aeadb621bd4bb1c8d3b39)
(k 7 10 0x14f0bd4195165d0d3f2665eacc4869e24455a0ccba181752321c28c79655b707439fc744883eaa596106c5a193d152cb24a418549f59743448b4ccca3b4c54efebf107439fc6ca29459e9316684c8994db1426d6a9316e598d34da242ff459e99a75a39452ab21047aad12bd27e5d4da17b7544931aab35222973f17f2ff3b50e7f514b63b1f))))))
(br 105
(br 131
(br 102
(k 8 12 0x1221527595835d64289d4914684b8eca924532a714e19c9143ad4998999d43d8d739ad891944ada04539d6562b68919c539d532af091164cb3f93313740a853a26a75244b553aac4795628e0862cccede2accf153f825a845a52e47abd125a499a726504cf566b28d0220f3f550830eeaa4cd1ba38873fc3b1421dc5465d8e736f1025a49b903392c9394951b41d641ae922b73946d065f4b6da49a9bd0d3abd)
(k 8 13 0xce715494ec5050a0672bd1220cb4e84b5ecce7206c5591566d5e6b22a7f04b0c55798c9aaaf1ea9cce57672ee4389d5784baaaa0cccadd0ece1969dac8b316324b394eaf5068e9434cc4688124658c1f6f50d7b3948a8c8da1a4691d14752636910a3c6d23695a93316ac6824e7eb58ec6ea2126122b5c6a34bda29472371d96c145e88f8deb096dcea348d953cd91ba1af5222a4b313733a86bd3a85adf42d51a41cb4ac857aae86196b32ac3aabccebda3853acc598b35488dd9d6b6d312a1c34224c25a84ccd79b50d22bd9c8554c7d868ea1c6e3a29cb52641bd6a62a1c1cd661568929d6a29d8a8d12e2f8ab4388928e6f57af65721))
(br 127
(k 8 11 0x1150d651d524f48728f055a90559d6c476962355691899e2e7656cadc8c4e65e82ced674f0939f84e5376d1662ccee9f8449273f9cd6e1a4942756751167398e8a920ab50cda486693abd2ceb592a3cb482de7e912a60a0bd3ba5c9ccfd9a838dd0c0bb7719a7b5a8bd2b69dad53e2972122acd5b95b418bd2964ed3eb52bc4564266aad1e111474bab54dcdc0fecd2451248c894553a10e9b19a828774e95f4754311d2ec6d36935a87b11b4ec548d89d4c89d246928955882a2497a7566cb)
(br 138
(k 7 12 0x13b28f530b355947658b332e674f126c1a4224d3b4cd9b37099b34a3b1897c46aa3368f5b0659d6aa1364cea755ad8af9444d99e5617a5a8731d54f671565a857a0d4e13957d14b54dd6ca395f2884dd7c1ac8326f2e57d1f4733cad9b1b065a753e277370b5348eaa716f4e96acb19f29e43c69472239f2ccad9a4ac51e56cd065b368f6126f3990c8cf7)
(br 130
(k 8 14 0xb3b6d0c59d6c20e8656c56ccbb1c36629329e15690db4cba19a110d2d6d311ada242aab4a24aa9552452e09135d1e7ea7b391d0a962a5c2f57db69962455502bc9b38d9eda65d1ed2122839fa2686089a1a4431419d1259cf6b54dd1c515224f48d54813747bda67755159b55adc6c538cdad925066c9ed2a28b396d6c9e862a9d9a75a388dcfc54d9a869472c2102c524eeb639f971137478dd6ca38935c67f2510db8822526cda3a9d224fc50e7f514b63b1f)
(br 136
(k 8 12 0x224449cab524e91acc5549f16acb8dd9c9c84fad5790eb4b32c9789d51ace4e2d4516aa2bd064fa9c2d672359474e59a9b8dd6c4e51290824e63634e59a7b87b8d24587b47dec9cd6ccb91cdc5c54e51ed22f6cd2c73f2963159b579c86b27b470d6a3b144f843a8e4ba5a9e421840a7aca34c26b08d538cf6916a9e93f97ce428e894693d9fc842bd8a17536d3457eeb3116757c973f53b36372b09ca4d9a13966895a5e4275538e529612e56a728a9cd6d66136ab13656e72933956a28c7ba4e6d0eb3d1523956b0d086c848251839a64b535a34132469d4e553b356f1f)
(k 7 15 0x16e272b0d2d2b9f89139423a4b58d662cd5627e6b315260d64b5bd2c5654f599395589fe2c8ed3d6f2b5393f50c2067ea6d2e6e4ad2d02056b5916e91ba8cd62ce6b71f1664d8c5cdd56658a32ea912eab4d54226d339ad86b4c4546b665a042aeda65e3cb7a193f1cb3126eb71978f151a6cd6972727e334a599a9119632eb69f19a1ae573fb48abd6e5a067696a7abcae4323))))))
(br 101
(br 131
(br 84
(k 7 10 0x23451aac3a89117f0d146b34693ea710610675075459069908d9fcbe8d5fa74208989a54646c166365f82a4c49891a67552ceda7f9330fb1b1330fe2fda454e8e91d1637553a8a72428b9584e9543f912cd0c62432328c86998ff3f9f53eb1)
(br 154
(k 7 9 0x1f48d4844fcb44694713153cac99946319333fa7d62cd2a22fd260b346c84a98e222d3f46afd4e9111a0ff55589534cd565544ccd6ab099d5472bf12b24ac72246c3636996d552b08746d1a2352d2f75540ce6b24cd5b1335f9663926757046ce55599a1ece9d)
(k 8 14 0xe681102a34eaaca3895a76ce3748d89399a76aab110da99671035599946b505ea74dd66a4258c9d2cf2d9d9831622c6f363127538d89d19a0a9d1d7e7523699a053aab0918e8913493346d02b50a99674e9d68e13b1b2b212e8f334f86ed6656b1a89fc3fd6a2768a9691d13a5ad144e96b2d25a2d636cd0c8b14b4a384d2ce59a2a74554d6146b12669d2cb3419e56b5b484c8b259cfebf276a31465fad42648935851ad417c7f28d7a55a74b2cd9c8b111d4acbeb50b235b364211b1bc72145d0a74932cd5446d26a3da42142cee339408669653b234893948451e3b3b1055a9620fe931cf0624ea65545ade6c71baf82c4b3accac51d3fc195316a5f9622d462d6b8335a4ece1634709151d27830bfd8d8eab1b095a8f694b6ce3178313e95d1c59d2653e8f21167cfafa5d545d9c5eaa4155945d2159ccea28d)))
(br 127
(k 8 14 0x2242757a1137f55c6c9b88ea05479f844c9c8ea8f3fc99671624dc54174b14d89ea3d52890fe6396add11e06366aacb52c6aa98e4e369324256e2a0b154cfc588b154c8656b325e9392f49c5aa8f3f498a3c9e76102cd43440cfe56174cd2a35b1636916747841b36920fe5398e5615658a7429e56b5aab7493c56376309f93ab38684c5273f16652e7f5110f398e8b516a4f4106c755b353a1372b58b745a95552d05a885ab36721ad052c6d2898dd0c0bdada753fb4a42484242a4d553eb18a8a727a5159a9d2d4242712422668aa94fac63723)
(br 139
(k 7 12 0x544cf0a8d2d661434f71235da6469d0692d35ba1819e69a8d0e3b3f13f2d15206558c6efe27449ca2aa6462a483c1c6eaa153751365a99b1b95c449586691d5f962930514b2bdd5527534ad3656d1b2ab110336b77f4f8c8d6eab2393c5428c99a1c50cc651a34a9833e2e9699848a3417525ba89bac97726efa69a1a4d6af7)
(br 138
(k 7 10 0x2ac9d3a8915e855692c5d1d6232b6354e5e2fca3947a989f49ac4e31b0ab1512e8b188a8f630b7ad355a3d4caa91e334bf2c6a228ebcd56f6938da6c389635fd5b8d8b1aa7554ce222d458aa75512159cec19b75aaa9f33a387527c2aa7754f3ebf19f5e96a62c4faa61d561266e35558b3451f569fc864727)
(br 136
(k 8 13 0x1370b346a6a4c4993169ba9e8d54ccc4e53a4e52129e4e8cd4e6c78954c8c958b5274962d4b139866cac4aec64b0b1959cc2fe72065394859b6d468394ac2d4722a623d5466cc54e58e575f08f6e9694edb53629cb112e6ea766a4f4469a4225627d1674bb342256214758a271648c59d9a970b13ea26c64b12e16a3eac5129b262515534beaa13d5b6ab47bf898cbd3f9595324c4787d29ccece5f54c6cb1939396665553991963414dd1ba17cdd152b3468e7322be9bccc90921bc89d336e3232aa26f393966628b554e647af14da78cf2cadd9b89f39693993282c4be8d1626eb346e939998514bebf17ecd91a76db27)
(k 8 11 0x49d0caa88eacccf49850eff5105eacccfa1dd68f2110a1f5525a8cd28e4987d55aa4b5ad85a84fb351abd11d5aa4ca74b858c845393351d62cd1068eaa5bb1b0b358e8619f439b8a9a8775159b1ace5624c245273128e7b8c69475491a9149accab94b25f473dc2d4a9348f74fd2293598abd1c5e96a4901a6ea8124d6b5167d0e4e2e249c9c16a93b1866dc454d6d3a6767f6924e58493e767f21051acd064fcb6470d))))))
(br 141
(br 77
(br 161
(k 7 10 0x396eafc48431a0e8e2d63a2a6afd546e8b5c1c7454d1eda0935acfc33512dd1c897049cfe3a66a252305098dd5695a89d091448dd9cd2cd6152c5112b5828a68634b9bab77b839d144faa4e504e91b2b4b8714951215f2b6ead562ff)
(br 169
(k 7 13 0x9fa9a6112b58da44ae7a5fce49f9bb2112b369ba375394ae96cd2b633657171479585fce521aa898a9c58d6ca3caed3a32b6958aaa4d2d0b8d551151d064e5874b4bc939d9a8f5549d6c2deaaafa2f2b66829a7caaa8e49d6cafa2f2b588a3ac4afa5a0eacdaaa4c16d37873c6d54ea2045316a496d2aaa4d23670a397539419472d53949d6d7f1527a4f6b651e3e47c2a5625ad6d1220dbb05)
(br 177
(k 7 11 0xcd396961ed7f135b3a9e3e2d4b133466a0eb62d414d31dd56ab111a6298e29c735ab3657111168b949555474bc49afece334bf091514b5669175f89f58a4eb62be4465e7d19a58c5e5715048dfe3e0b50cae9ece9f3d85bd9c9f44a4eb705)
(k 8 13 0x5258b3f14e454cda3888c8488b36bf2b2aa9e8b7139a2c459a31462c557e18a8982d6c8a93e7294762915929711ff7711248cbc488894f89fcad1eaa37662024acdb39ee0b5f19a24b055a89699b494fdc4122cd82a5a18acd8a8cd51457d9b1592d1c0ee91b382dd9a893fd05638890f631d135f0b13b835d7d4e656cfa74fd56b61ec72a9c31eb612211a9153d1e7f058f88ad251724aa4cfc5457ba380f6933f62892cfc9f092cfe0a88d1cd6554378bc3f8a4a4b1513d1c29291829498acfd7f6720a2a3673d8cd8a8bed24a48ff9ea7ee25a4c722a4551218f055acfc169b39ee0a2c62a9fa38ff2cf259c83fd3f492f6b4945454ffc3d9c5162b17aad6c4e5553a9ca1699fd1c5a67e9182c7f0693))))
(br 131
(k 8 15 0x15f7f97e8d1620c767c1a4c13eb138857a7d179a858a74b50374d514d5f47b38b3d1eaa7106b2fd3b351622c46aa9b48bf2de1834d4d73bb3d544ecc605fcecd76723d1c2db83a385897ecf2b46ccc6e8b12d45898c5898d2256a7115e1fc589c53e12138abe2fab2582fd062bc432c495df44e55e8ba4ce36d07157d6c9c8c68b92195b76d22249316a7fac41bb679d9fe471ba0deef1746d0c6684d4bf2b5882993524f1a915f87f1222460a29d9a4b1478299ab517fa393eb1bb84fd645a6aa9ccd67613a54afc3892b54ac46e9471d4e21634724d5219a9d242b19ad5416da1d1d6249c155f53)
(k 8 12 0x58c2dce64f89cb349fb1d9c23526548c6ce53abf24e49cea51ea628a669d466ce6c71f2660bf5319a5ae7ce626b3357854ac417d53690dd97ce423d6253b36c72b13e14c6698c93b38dd19ab52242a49e4fac49a8dd66a0e86534b4b74a69bb5f1ba44d6c3347319a39d654e4bc53b3507632d25a6f61ba53b3429ac6bf3316233506057d9dba9d35d0e56ff0a60c77f49483a1814338a3d7a918f977038a24c7432c624b43bbc7d2e112a902671b553a906cd6e824cbf1f2fc4ceee24dfea7adc141acb13f86b5b87f2dd7e1fcb724e92afeb62c6285627f14e97ade5715)))
(br 145
(br 89
(k 8 13 0x20457a1a8ad1c4967e86c7c9ca43071497b9021a545454484d30da39118f925564a2c860e28b471070d1020e6b73168f152424b5215394548622163c1a43278ad3c51e4307c5a2c3dc57916abd1c62c7c90d3e2213fa3a5abf48448522a786d2c0ae8113a45d1c242cedfd255bd3e2a17f394b60f3b145223399e83e98b15589ee5143dd6e29f7f418af2b2215528b53da4628aba9cabe24a6a2d942a4bfabeae53d5729d4306ba799f0e4567f6d90cac15551e4f4504f4be8b4ece6221699e96316e9f51cb61a14248adc4f89f316755b88562ac44f96228c3aac56e11683244b162e0e2b5b)
(k 7 10 0x4b6e2ad8cd2b72db189fb352148896d6d3f0d13e728e50d28317e1a5067b47ef6a594527c8f86529ea739adc442768f2b65ea0e6e2457e2445388941cdc2041bd028b48afd6f150a9b1a4217f2dad9352bd63485224d4af58c1579aced632d4853e2bc9d17a578d68b152a9821d3abd0bd2aabe6b5b152a185653abd9acee7307))
(br 149
(br 89
(k 7 13 0x139147223397f82b7892461a206233929b152ecbc0ffc1c34abaf65ac467264e2a1ff399e939446966b083d153a4cd5245e2ab114f5389b1bb4f8891108d42a9ca1ab2538b1234832b2a7d99cc5483aa9d8aaf839492b254a0c2a6daa4ac441a92c518a4fd1a2c416e5d8691a85ac8b154a9dff210264fab78a8a90eab709916e2df228534a0c468a95ba9e1af7)
(k 8 11 0x535691cd432d25a8cd39c445394358d121b563a688b58eb653c2b2a766d8e22ff15f54d4366c1ca199e889fe312a3d4c1cc51dbb8ba88b55673233cbdd1d5f4383c84546a61fc669629b19e2b69b88d4e2f151022a42c55369454579632bd1ecd888ac8cd9a8b120d524c46758caf272ad86bb4a76bf117f85d57b6716aa8854a246eb3d5f211434d4549119aabd3acd15250c96286b50bea9338439352f90c50f3228e470fe6bb49cd3a5a466cd488aa55e2d4668a14eda45a6b29ac5c4699b21a8ac60f33))
(k 6 10 0xa1c844bd3aadc54286c6adc44274bba354fa5bdc2c70597a7620b3555a8618b15416b6ff0c5ada23172c64d462afd05a289ac967653ca7db49aa9d4904ecd4f623446d452d17e9d23d1c5fce55707))))))))

set_option maxHeartbeats 0 in
theorem closed7 : ClosedState 112 238 (0x10000000088000010000000000000000000000, 0x101140310100100000000000000000000000) :=
  (br 137
(br 114
(k 8 12 0x15e8f26f8b087388ef3b0b69592723516b313e12c8b22b1b5384c8d423a3ea713a1268fc3abd36cd145545155684891aad1354882ba4463259dd2b598516969da5c2c86a57a042066e9dab31534a4d49ac9d8fb8a44a4cad36cf1ba52d160fe65456362fb55143afb75360a4a35165253629116ad59afc5189322cbe1fe67943919c47f04945a34ee2ae9aa2c0fe5946c557e25c11aa29952e5b1514695754a2d661fe8b0ab966ce2976707f61cb21c46b7baa8cfa194b59d2456a9a25e864548e25ccf2f7152c8bf59d7d36c3)
(br 149
(br 144
(k 8 14 0x2ca37462952cdb6d3c3766ea5d9c349513f862acf0f5f2caa893d5a565c48a897b410cb11a6bcb99f45b38a8dec2ce929ee1ebf0718a6586918aa58b2adb87a7d15662a36d54c18b67a8e4f0627a204db66a6c4f4fa6e8a9b15ab45840a2367a8b2cfe13f512a2b315f316a22055e9b67dfc9e80ffab29ecb3b52444586445673dc383e9aaa70b73e9ab972464d83583168a5759c8f2e31462acd4f8727a4f455132cd3f848acc9b35ead1654c91b6c549332cb0d5e2dc336d26eaa4676da5e99d445bb59a8d5c4f5124cd5f6e865d3d62e1c65e8b67196c3d7e0f1b)
(br 138
(k 8 13 0x1666dd7ca48cf335029b07d6682b4facd40adc4ceda59ca98cf6da2ab2374ac8c5a29670a54c5bd3d590a7e66fa59d6dc3d150236d4d564acb157a2bebde445358ab5a4e0440b12624614b369628aa923b4a2cab8c340adc43aae9bbd840b0cb3059b4b6ebfb10812ccdbaf9591b6cd4d8554ce2b4993eb356e28b9717fc3aae2b4cdb4a2caf145be945b4d8d8b7129e1c45d0970a4bc97d6c5d166813392519b4908d95bbdb0cce815b8b8d6c510a6e7d1baf95b1fc51b3e6c5688f0957b856d8bfaaf3b57c428bda6df6b351)
(k 8 13 0x14b61d446065e59cd8afb2fa8d345a95f4f553691b6516ce31751af8cd0c7142b5a8967a2b0eb630cadaceafb16d2971672f586554264ff6765b74bdb0260c61d6c65cd6d22b6b3865a447fafcd6a254c2a57d61d6ca9845936c3ade1c34e566a6c3add9e8b070a7af951abab618a592a6d24d4a7abf4d2d22fb5129eaca2f6d276b66b15f3fab614ea9b4d5d2e33c1a6a29f151348c792cff571523f88e6283360f8320f1b0db60d8b514f94c258b541f0687658691fd8119a54da457a9e2bd253071bb3d14cea9eb3aae19a8f0e2973482350e1c52ea120e8f4ed458656c2158a2149dadd443194fa6967a89074ed156733)))
(br 86
(br 138
(k 7 11 0x24922c5048aa6cb62b1c25a1d6ab714d816dc448995b8dfc25eaaa689722d9a3ce658adb0f226d3a2458a638b726ca0b2a1e4bac56da047f96e1541e6ce25eaa9b097aaaddb60bb555358b4918a093d56363518d3c9a448cfe04945a356787a4927155505168115145aab59091b888b93c8ea61172703ed55162837f4897f3cb15b6bd)
(k 8 13 0x16749be9492ab33de9549aa148d86def4aa17f350c6dbc6af49aa740b3458df2746c521078dbfe6a0d2551b7630b62cc0d6c559a2f0e17ab3a8c9c2f60f1b488511665916948cd48ba6add4ed143f98d9a91752453cd6a214d31b6ec6196c7067a6c8124f1e2466a1978d27c65a2e4717081b6a9a116b7b489f91b6e4e3fd0731ca492e5160edb8db34468839c452075208b326907388a70a0b315f221969f38bfca79a8a0ae29ada4126929a9444083aa062e13e293fe6add4e94b0fa56cbe6d9371722e0d8d5cb3494d5ab8d159a9a2e31c91c5f0a1675328317409612deff9adfcf22a2a5d248384b967325569241cbec8ee2db1b655441cddaaa83c1408751275b722452aeb6966e2224db29a62c8e931732a5a4ea3c9072d297069b4a147906827ee307375237f8550aa9f53cd59b2d))
(br 79
(br 184
(k 8 12 0x16667d14354a9b48a10d6cb9199ecd19ab492e09b48b360f1b1ba24a4cb6d9a24753283495ec5466842a258a335322243559adb0aa66a66ae62d931533f94f7b83891b3466a648a94f55d12c52a707d597b36c6e8d50e69966a6d5e2f45b51285a88a1c1e37210a915f389329d6595731caba641f71241c974caa425e6a313353e8b35a4890db348c4a26a7ad5f45a8562883a6c4787dd1aa462865c85128522e13659226420b3152db0725db6996685baa4cd032a6d9b0733cdd10a4eacdab2d)
(br 177
(k 8 13 0x13346c82a668dda4678cd36e668dd44a484cb35b715236315b72d0cd4544d4ca8a93511566d264f9b4d8cd314a70cd939572aec58aa6db6135679bb511b6206466eb345dd83a890766ccc54d0a6e883913494d59b2d0a4b6cab1565854da46da5c6dc1c5ec56367f18a316923166a0cd5098a53a4d16335072cd3526a96c5d360cd4da24b3167331415258b1514e4d9672d6dd6c8b8c529eb650d5b4d9492473554d9655c972cc35693076d941524db8a89aa4d830c559b6e6616db3b146dc54a48a76dc1e3745)
(br 191
(br 63
(k 7 11 0x29a2c6a88b6682c94d26a108b22b1b112a8a36db29b1446e2a24c8ad9db620f1ba98314cb2d46e6a25aa8994545b1329551b1532a35f6ea0642cb08dc1e6a14296b342e902546f6cf19e9906799aa1103559b97b46ea70701177b66c1d15a98cd2645db6b164241c40c55b69b)
(k 8 12 0x26c90b2c66b6c969214b4876f20e6d9150e32d62a4c90b3c9689b1b6a105d428a166b16422a35318449a4418b6f2189b67b34b24846edbc6ea4d520a8d4cb31526b2d0bdd4d360b250b35b6071354aa5912e678a58b211e95136ca8d4c4d9261268bcc850b36a32120f1b19a22f5731d8b2d34e742158a3153610abcc8596247216d8102598ad4465cb4658a8b1676455b643b78a9af69b1524d95162b6c54ede5eca33295f6eb2c8aa0f1b49862acc4eb2c4895e9b67d144d5460b529a4d4218e531270e244cb4b6459358da4d8a36d151459a8b72d5983362adb45c48cd5375b))
(br 162
(k 7 11 0x334c56d8abc8d858ba046a89d38af4b7b12245aa88d2463579a9911b6c845447d6c59a2047d3346697a91c4861275890c25a93bb13884eec5216a89d889644092e5e46591465d2462a4e0e17a716eaa483823b2c5988291d97994e8a119a67a6d5e36290d265a17bb3c1e3699)
(k 8 12 0xcd10b2d1b64d86edbe6aa88a11c6db21090db490d4ce2308bd488484d68b66964839baa90dd5865a1bacb36c4bb145388124536b089b50c1e421969d33483c6d2d2a66dc541365d6689162c84b20932c8cbb0c1c32cbd38b75523d02aeac81908bde262a16999a2acb4e84b95f83c849d8b7ec693158d84e8a71a86593659624ba49d0acd0669968190b76a216735b14a71969d26a676a226438e76436d2be07f9f46ed2b7d4e5a7f2361dc599266dccc335271ba88c52f6db54c66991a6d262a49c2a54f352769adb45a56fb10c53893542d465b5b)))))
(br 72
(br 177
(k 7 10 0x1052464d844a6d05b4b3422f89a6854d1ecb26d9e2349a8796daf5675118fa4a6a2b6b4e243354e970fa2b6795157ab36dccca685497b4da8ad231c66a6ca6b6d2e2f45c68aa1b6e0f1b091b2c3151665a47535e8cb3142f6fe6907d2e8a0d269a17b61308a2e141fd7ebdbf92db715)
(k 8 11 0x8b161a1a6b6933261d664449967d1445d9e2f567511265a5b633cb34e88510b6d0b22cec29da8ccca8ad231459cd6c719a9b316db4b865cd4bd07f5f94ea18c3e46a6db83c6ca9866b6f222a6c713adbc294d2cc534a9a4ecdb2b6e92314a991b2fec56dafd7b15115b0863df422cdec5468895842250ab0b0e67246839028b1535260f1b668d2afaccaf299354c38b3454fa1ad857b2122a1677d115265166f4693a4943570b450c56a85994183a2ef216635b091321137236991668d3e82748b40acc46cfedb5fc557a1156da6c44a4b510d66786d9ac9b8aa74448aaa6a9bc1e420db35a662a8b1076d907658a94dc6d9b71))
(k 8 12 0x9b11655ec2c30e214e49b0af4d52421b78724f535e861c8490aa6bd30c5496a421666d98e12e29408538a66b2d04ccb5b62cd8f2162a1451a6a8b8b88b3a2965aa1c4d545424ac3515ea748d82d2bc8f6433d1022af17486465e43d1f66a26c8b29eb6a5db72d62891d14838af91c857aa924222ca962854854a5d7aa7518c71464b5333f961b8cd445c5d9604cdf516164ab8936140c84c485d40a6b174d85ba646384c97c0a50ac7b696e970b24c95247b2c4550725d1b908571266a22c9754a9c9085d4852e2a6bec860e099b89648126f218aa6db6cd))))))
(br 138
(br 149
(br 98
(k 8 11 0x14e631025395fa4d4c5389bc1ce614e9b20e73a9a660e29dac69f2c69da9e46db09bbe9712059a22c81568a1092795e85e99b5514d66ad41b7174d8a6921169923c44a6c458d622c814d8a4479338b8591714793689838ee6ec308ba46aa12c489f54eb3171a889929c486da490a3a2d9a73b48a8db5b10e6b1cceaa03ea24637111630c8b4d93e590f2bdbe9674fd49098d9d47b48351a6fabd8d84d987558b88b28f7529f632c78908bb4ae290db646cb)
(br 91
(k 5 7 0xb18a754ce629c7354c53c8db6cd1b6458ee2428b5984095b9f8c7af9de36c3)
(k 8 13 0x124b517a730a39b63c9439d5e8cb6ed4c446a61115094e7321e662f4ad1634fb75762c64b335b63758611e98d6517176659cc5d931658a723cbb107b4b2cc614eab2eccb39d4c0bd65d1d1e8bb0ea27f1762f59632ce60e6a119a8f142bb045c1d37b3b2ea623c22c67a3a23550be20e496ea858659850b34c715925833d4d02bd1babb08f1ad7a2f6b22b4dd40b0c126b28bacebe37445e2c6385088b6eb0ccbcdd5432cc34599a186c78d8aaa2cb391d642cc4588baa966cb157919494ce22c36e82225950b0ccb66c5eda8d06de1c36e2f6d6685ab2c249cacf2be1253ab6b34c6176cf2d259d55b6b2c8bad2aa9171b7872ae8bda6a222e8113f1b0733eb6ebecda98ac88b6eb3d660fe1ea04b3132a48ac9252183a2c24a428d8ad0ff113561fec6db8bb34a487d13a58ccf176dad5869b)))
(br 145
(br 98
(k 7 10 0x17abf07d4596e53cdcbe88b13ba7cfd1a29ead97d7ab32fa14947b6d9a22cb346845d16490d65bc7da3a368f5eb2c3ca6e157a4a2d9627f4f117ada043c94d48d2566204459755b4add34f25fd23496d8992842eb493fa2e14fc396c659fefe790a7ab65f5984965a457aad08f29c9d9ae6e10a48d6d664eccd1214788f4b4aa8b242850bd478cd32a45969f)
(k 8 13 0x8b0c33b82d48baaaed7e554aaa2d9717079569495dacc07d9bb6d4e22c525175b598e5024b7516b336d7eb70459260fedb1473596347af5222b66b56b2f162aea294728add65dfc4597e154dd2357b5b5986daf417db6375661bcbdadafc8bac6123892eb472925eab6a613e5271256d5d6307fa4a4347bf94754c28acd6d8badc57b492665d6925de8b17adb2eaa1616eacc59d6c37566bb19f5e835cfc35a8e8b90b2e9e2f45faec5557edb0adc592113e56d16dbaab2e6f27))
(br 141
(k 8 13 0xdb136e51553164cca7496db1454d336daf419a9309f13ec5498889dc8161c5d375b0db26c2b58a235762053653a98a4d1d3f58c36ca64dd4d2651cc5d7c5098ba4aaa8d3149b61872a7f491b6a3955524e7631a326ce6234c513b6d9fc9b29d4ca391a62ccece126bb12662a2c56a0449b1c234c561af6b6bf15304fb16cedb2b26dc5eaa2a7310938b9276dd56e2163a8951becc454e4e62d557a2cedb2cec715b9393b49ea6998a9d1d7a51c27c913fb15276d861d6c62ccc51623538bd5692cb1596698a204499038f09f13e8162d662e17e73196164b1aa75f5f9fc4faaa1c4a9a9d02c56d95316ac3079658cb61b157b07)
(br 153
(k 7 9 0x9bc5c9ba4256d378b8b341caa8cb166dd5dc5eda8d15b598b30cd4f94f376d8791dc9106b599b665d562e4ecb317a2f517486aa2f68ecb83b1431d7e58d5509155af427d8a3157f376d8ab0672f93a45d49b1d6d66292586aa9d28e1475ee2cbe9936dd6eab752922a7376dd8d9727)
(br 157
(k 8 12 0xcf5198630cdbaf84f4c6a3370b332efe0b332db77fa48cb362d1accbad4c1555eacc31f27756dd26b609baaac618b75a9b6e6f27149658cb36e6e4dcbb316b396f5fd3f487261554c6ff5149c86cb5181f5222b485246b6c52ecaa88e2a2bd4689095a850bdb78fa9162b2d66ff0a3658c32a62b586c55e828b3f65b156625a668bd2febe7f07d6189ba4a810b28bb55d28a7492f64c8488c481448b6b2cb37166a6c0d586b19532cd3e33459af52255d710ba81122bd56b15b707)
(k 8 12 0x28298856a4d470cdbad06aa155baeb54d0585277162e54299716297e4de8e6f270b54d8914c58a0a766a6c34995b8b166e166334e62e2d1da541b1893092ad61b14628672e23f9cd9a9ba3c1c334ada0888b14629869b9f86cec6c515a4db0e6e0a9ae2cdaaa6c58ee255d86c5056e2d674d848a4cc362cfc24cc333536153bfa4c12516514b533b0d8b478387f196102a3146910676186f51ab59a9b09b66966504abd8c49848d046b7f2c6a29dd5ac58b845b2c3a898e7f2aa396961eaa9b0cb4d8a4b2c1169240a6d9a26e1fc56a44be9b2fc155372c9534b692cb62a4c204526aa294d845d7b310772c96a1f57b5565a8c1957d2b5220be2445355292795eace4f5b))))))
(br 131
(br 144
(br 149
(k 8 14 0x15f2a2af9535c55f9b8a9aaca1aec88b0dbb8b28632ca9cdd9a0815ad0cd56e8659979bb3422ca9a3b76d2544a8b76cf952f65ed5e17ba3b2d498dd644697a4fc5ed51ce89944cdd4966d942a5865f51a0c365dec1c5875f1961c555549bd674f2c550d7b7517a2f4cbd98c3dec2a2716eecd8656422cafbd98b5791854e2551a98554e25f6cedda1d14b3aae2477159ea66c4ab9e4a3aae55ea7976282a68ec30d893eab23bd975061e1cf29fe2ebe27c2ecc3c4a249ba1cf4a195fb49432faa95a8125864595959b151a0b3af899d4f366704cce375b4d6430d674318a30d96a95e86708922d1b591b74306d995120a46da278a851120a595aa9691b62ede4895a844d54bc9128dce8a1a935505955da7b2991522a235be937b4c459a1544db3450c525488148ce2286b52ee244cd966195966c45bb6d)
(br 93
(k 7 11 0x1bb3f13665d1c6593e6d8cb9fe0c26b3f51dbac308db2eaa5980ee8edd28ecb197552cd52187550a19baab570f22858632cd74f9ac8c5e96627cb3a88cb1473cb766a2fca7b2c2255e584fadd54ccc354bf26e9207f3caf4bf26e6e28426c7f3ca7c24e8e8d91b91aa5bb43)
(k 8 14 0x1870afbd8ab9a9514b5376dd0c6e967332da1ac2d337b6e2c4df577b45c8c28b53bf8cd19a99029d488942e76da2c2c3335bb1b26e5ecab36e86998db9195548c5eb74bf8cad553648db6a78d8a9b2c0be9326d96a92cc26d9adb28650e5a6ed04554695258699bfc6197b36e8699943918a1aacb0a92c30c345956cb8daf4cf4719a5e937a185eb6c17a4945b2e4629c9fb2e3626648e8acd1b65982046b7565af68e08b46c6f62db46d87fd25660d42ea8191a2c99c6d96bd26650d2333865c8d1626ca98ab99b2e36cdaaa446685ee7b47c58a3a7ecda794f137628c3b264366a6e862f4a88814383d2ae9e2cf510c34fa3b2e6612d22cb6a6e7306b45d3d8adb096d3cffc996d668ff45b2e4614e5495628f4928e1f54f534db34b6afe17fa9a9d36c51fe2a49b668ff27a7f2a62a77fa384f6cea8a4eaa6562b2e369f)))
(br 150
(k 8 13 0xfa9f658b350c5f77665e25762d465a7c9989348d6abb8daa53f13b0cb569779191824da4b0892cd0cb8d865c6ceb47032d3471355babb548c51fd432cf332aa67d4628c45d5d3b30f5bac9550cdbfd965fc3fd5677571474f2aa62d6f23234fcd45a85aad29328a5ab0ca3ad8318cb5498b4505d1cd7e66535629fca493e5dad63628d6d50ca18cc95b7d092b4831429527562dc4336e25bc28f3f57aacd646db0cb61976196c328d5a16a938d963159408abdb5568d9592df3565d5459d51498dd9aaee662db5513526aa4ab49f659455b467cd5775728a4fb2e5c555b697f5c41464fc8ab2029abe46db559ad6c5d8a4aa6da0a9a2a2cdb62d8e4717)
(br 141
(br 162
(br 84
(k 7 11 0x23c9b4ac136c38f955629d42f253a9a66910cd136ab36cc6137476192b0ddec2454e31586116bf5dc8c9f9b60774b936c3958a699a9b48891afd76b514e049d6c9a54d4e9b62a7c4993656cadcad863749592763067a389ed6e56c32aa45d8b23d886ed1c95927630815389ba38b3a6d262c7693135529d4c13f5a99e8e56c4dd1e56c31b66e86562c8ef22cf47153a38bb62ecf5529295d8e66cb)
(k 8 12 0xc798c669975313a1358fa8e9b3159a135c8a7492c326a257354e95b6689348d220b8ad5229326649b0c16b992c923a4a6abb3b81968527586ad0c3c3cac2b58a66a450317026d34b5122cb628a732cc50aad1c9aa9ea69b66a7c30d4331817d22bf093658bb29a915fad4fe32c2455a66a042f249569225f4a166cd58adb11a26a6128e65ec418671a39961c543694e82ee867f2565da356a2ecab24623666cb25d22bd))
(br 102
(k 7 9 0x9592e479a4548973bd6c2a53ecb09fa995331895af51a54aac6d97a136548977514d54d4656073a3a6d3eb50a91525318d4e2a646a9d5614f5318da9a67550c54f8a953c8d9618da1cd4b889f39d1d3691)
(k 8 13 0xdd11e43889baaf45f91e9d0cb4e85ef4c66268945e9ba07a715843a92b5d97c3236c9319723cf8bf17eab2ec3893b3e8becb3394324d367f0712257a32d3a1c4af112c326c628892757b553a889312cb21465a765626add5d92432d7a9127aa49496d93e4ac9f2c36d4087f15f65a357a5b49fbfcbd4ac26d8a9f04d0a6df97e9a156cb5ea4426d7e24d96bb5489f18adb09b6593e2867f4f5b7712462ecb6d1e7e17c6594e7d6d815bbecf586ff14d3eb6e56a917e2acbb6e85dd0cfe2dacb468bb2acc354af6d2b51864d5aa0634eb740b2cb2edbb3302cb2cbb6e9fd521166dab46dafc2369a36d3556b15220cb5da4c8127c5253adb256a382cb2d1a2aacb6eaa56b51)))
(br 153
(k 8 11 0x256bd1855a4bb32e5659d442b32bb492b27d9b350cb9598a334cb2ee6a5156613e3358b11a53a3b2cbb2da316ea2f74d18b51196cdbe8b332ed32b54c442a4c55e8334aadb5962c6a7d1576a9a483339b2b6af5dd142b6a332cafaab366b231352044eab5860cd5466a59d5556235350ce4d4a94e861d6ea355658a8d24a2a6e2cf699a8336d25988b0c668cf2ab5940854da6220a8e46ae142afb3da66aab0672cce6102ab6189aaad0ecb958c315232ca1baad488893a1895da66a375534526a5ad457717)
(k 8 12 0x5a426efeb1d144f58a51d36b529e4dac6a309ba289b33976136cd56b0cc394fb19470d9a44b5628ada8d063e5447109f5a8ad66a6e4b5313628a49c5d76334add8c5095bb4ab4bb47db7430bfb696636cb4953b8d1451db75f1676d4d8db2a661da66a0e7452b42868a122adb8969a3b6c58ed21b76d15bc9cd68a30cb3a8aee3f3b0cd4d866d3b45334920ce9b5a966186cd09b61ad459d7c5a8911a5675188859986a93340bd4ed94736196604b53acc276ca39b0c93450a759a445d8bb61ad63f2b)))))
(br 136
(br 149
(k 8 13 0xa961ad4cd57cd99fe2d58316b1f61d44153695a8dda883fb74c312edb668afd356908f5598637596cd19a628cf65967518bccc4fc44d34d68b76257ba487d316bd889afd3498aa6189bea6c44b2d873d54dd56a30c9985253aa6ad586970a946a243fb76a230cbed449acc49986761a5c40916dd66c6c316dd6196630c890cd19b7b61cfcb37f846a24658cb61cfc61ada2dac345b76365ecb297baca9eb727ac517661b0ea786073b4f9bdb64721)
(br 141
(k 7 13 0x4c52211a914bb1412f4d3769227c3cb9662cd08127caa912a90895493e9318aaa8a95db0d375b0d21d8a6ad89ea620d3a31ca6d94e477f091d55535b2f85dc85babf2da9389f62917ad8bb1792c6c5a485169327122c5aa917adc8c5345a935beb35225dcc4be0faa91fe4883eaa576b544822d77216eb2c9a8b4e8ea6187479f8c34b862aa462c84e54485de2dbb1f)
(k 8 13 0x5d893a3cfcaac5c3fe8e5d8a4aa6484a922526b5131b1b3523271968b89b08949b2cb3938246624e8b5a6c9eaa2fcb35d80f2c359a742d2a2cc4974db35ca4dc9f94d448e559c7c2f2cd989124c56727a989aa2f630bb498a8d351207d48b156727adb6c0cd245b65dd8d47a7844b6e6e2b6242dd9baee2e166db19a18e6dad4cd48b2c2db4f65d1c58eb62db4758e9e142b50f2dd9baee4e08d1dd86b30c314f92afd66ab36dcb3324232d371cb7d28f3d0be53b3456d677b19659a436d548f70699ba3f3f1475569e1babb9bc856e043245b7631459e8cb668b1cdef73f053d3db66582cd16914f6aa13f3da3c858a1766291f3713a4886b11737d6d76bf0d226349a29212d2b6d169e516b6b319aaa859d1c66963cca7cca28ecdb688d53411e5fa68479553f36d21bead4cd48b2e4f23)))
(br 130
(k 7 11 0x5dccc9da672106ed0c99cdd765fd3353cb08bdbad0c2eb559997d24cbad1e869f2669b95124e86bb65c9c5689fa6abd5d89aab42642dcbf759f85e97cdd90aee771f1472a5361529b2d5761974714765a3e0bda3b2e872119a968cda882d5975154d7b5b14e28ea912166a7d373f4485ea9cc3090b34b554a6d2e0cba38795dc846589ad4c44d0cd55daa5bb1b)
(k 8 13 0x47c61a5630ccf4d85dc8d7e1434db0c286cd4db6cbf7f25650e3e4ac2b37557d86079b4b35b7434d82ee87235fc9424ebe55826d2691afd76dd098b152614761a6eb64c43757aab2926db0c4c5ca28ea962a6e863744f84fcfd31298669ad564dd0c4ba629f8539ba14ebdb4d7d565dccc2a496375160e2a12b656edac54b8c5225314788b04ccf56aa94db0e562f6c9d9c26e56c312656a574313d5a85acf4a33125618f494f44ad6b710b5559ce862a49ea7f2118e3159350e7ecd27e3352231d76b54984fccf472b49fab610aa917ab5b4cad86891865e92b24d52dd1635486e89f54d16fe03776345bfd244fb166a09fb8d0e7e2977f90c8d96ff))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 128) (hq (129, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 132) (hq (133, 0) (by decide))))
      (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 140) (hq (141, 0) (by decide))))
      (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 148) (hq (149, 0) (by decide)))) (redAt (p := 92) (hq (93, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 148) (hq (149, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 92) (hq (93, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed5
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 148) (hq (149, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 92) (hq (93, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed6
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 148) (hq (149, 0) (by decide)))) (redAt (p := 104) (hq (105, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 92) (hq (93, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed7
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (redAt (p := 148) (hq (149, 0) (by decide)))) (redAt (p := 88) (hq (89, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 92) (hq (93, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1.result
