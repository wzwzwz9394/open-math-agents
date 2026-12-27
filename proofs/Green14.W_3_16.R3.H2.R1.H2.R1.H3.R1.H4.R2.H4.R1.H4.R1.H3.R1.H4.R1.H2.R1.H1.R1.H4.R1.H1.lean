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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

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
theorem closed0 : ClosedState 112 238 (0x2008000a000000000000000000000000000, 0x2840280200000000000000000000000000) :=
  (br 130
(br 98
(br 150
(br 86
(k 8 14 0x24c9e92eb314208365a0b3c25c19dcd6d998974541e571ac825cd69f54cce6233e52c1071b8942152a10a999dc6925a49e843188b7aae87b49850db0d2a654ecaa9159868a7a9ad792692d21f497456ae0694e89f54c94349f667710cfa686d05f53ad6a70398b241b6ca999320c259acb84e93326484ea04b49e4c910e10e7963ecca60ce539b443c3c43b1ca489b29c87658a9498f43c8973688d21d9625cabcfccf5089f0e1b4c72d2abd0c4a5020927554a4c64a662626f26eae54d8ea1b888d1d26115331608131a9a0f122a592748a7ace87106a7b49b453ca7d7d4e9bccc4f8c133c67a9f67438a9ad7499bc3c4f8bb083cba7cae11ebb0da99a6d0f5729e2a6a61533fb29570b5aa5075398b1cd301)
(br 77
(br 153
(k 7 12 0x152379a49ba846c9370b56ca5d831d0afd05823045254b756cc3c4b8436632510d3dc453a09d1e4a23092b514c54a40c889652ae9f989a4596e2d95484bc445492a86cc56ac9129348975987da646c86d436d23651ac15283069fab14219c8734984d39574fa9f1154843a642830daf93fa7c454f01)
(k 8 16 0x2d5675de7e3eeaf43087cb99e3249dc042fb97c7aef3f61d4f531f618f572033f419674ee6f830d661937535578e89732c6ccdc53eeb8729e5ccc1a6cfd57809e62d74f4ec19d2612ed92af013fd4e1e4fc2cb9faba7b37008ec725d5275546034f15743e6ea7dacc2b5253e0287cec4ba1e25d3724c9ba9cce06580a5c6ca030f3f8d916a754441253e28824c05262953f6caa5075321eac07b0c22c8fe9e97cb96725d9e59c5a9016ccfc0c2b56487f366034f538fb4fc2d69ecb99e870c926855ccb4f1014769f971112496a4754b836ca5c27f112a2d96487f222d980a9c8793097598c11830114231ad94b9fc87a6e43d8e9312e4058ecf5287f26e63a4d6a730a1ca58254e2225d0f0a788ad59303))
(br 158
(k 7 12 0x4eb8454463d4e22a902d6233759817f2f1133c2643a976382d532041d672f3f54c445ab853f630694c49fa649fa6224ad4cfc54d5934ae33117aa622264d485facc45b2bb2ae0bba654b576cc3c5494950852e2492d26a20bb96cb29a552d506d419713e8a921813e6924aa4df899896d60499a9ecf0fac0cfc2d6a6abcc622c9)
(br 167
(k 8 13 0x4cc444bca4608c16cc742d3516c8c15a6530f3ccc08a7169c0a74b588b2465926438876482f96c934b89f32cbc8c73897cbba6a8f528872226d18e4394d36a542950e25cda7f53c042cb11549660b32a667110fe60ca53e3663a36529879e611ea50daa70499b552528f41ed4e6794a6914e6794d047639c54a0e2a6a94aa0be34aa4a6a971a7f0cdab886a6b6d50843b2c25eee9aa3d4ac1809944f82ba4c43ccf5488095d4a8f2665a8ae2d410f57570b33323a7e6e0a52bc3c6b20c6094a9f63864cccd92e641b1c64b542061ed2b11648b4cfce90c64ccf6534b6951fe026d538bc6193e3988ea4ccb16a21f6f55d829f4389d28487a9443d423056a4050f52a4c6087dc054a9f638266cf2953a5ab24888792752a14a6dc38c9dcc3c9b2a53fc054e53)
(br 185
(k 8 11 0xbca66bb15263cc414b57b891da0b64e13a429b334f9e71113e30c9f13e49b1d4a137338cb63a4c31d573f87f60a7d524fd375a4305328d29a4ca0c284a9266a65f5d8991c4baa9224ea7871538889a9e440aa69b71071a48548d69a536761b2548665b20ea67f53c045d98e438989b4cf0c74990eb50c9304ce3a58ebb4e8c90369a48f5731c26757238e1326ceb54f88f45c6593e872669f949366a6c7508d909f33ddc5d9674f964809c217680dd5b33505b15d0f43832ea76749870d253ec752864d3464d7c198b77730e63501b3cec0ff1bcfade16f0e0c7a4c048ab645d96a2cb26ce0e90fe2de7ea227d4d80c6eef53149808b2c05116ccfd4e53)
(k 7 11 0x748439a582bb1d210e5b21e9b9a5829f1d225d82b3063c05327091d1119fc05b2a70c24c9c2264d3ca58211b75202992025db05b2a50446ce674984099cbba9d1e2da55ccd2d89926a8f34c041ed2e19e7b47e9c0ff4d4452e1119b9bd1f65239292530f27624d490674994f67a9c0596304612deb3897abda432c3f96c1fcc7ba883ab9a603530cd596a626f6dabc453ea9))))))
(br 138
(br 155
(k 8 13 0x53549202335260a5aec3ccd6cd046c957305790aea971229daa26d82d9a082b4d2911222461ec91265ad5734b445294ed9a4c74809c24ecbd6885e90f9eaf2d119741277014c84f6f2aea86296eb416c85da4487830dd522d103ca96ead9a4cd4255324769227ea89534ce245b4bda8de45c5ad5eada8ed25a22ae56e2579608bd151bf95f67951a99a4a9c0d93312ce526c6326ae5c456c0cd109340da2474aba7d8235ca861c0cd927681b446095a12355544d9136c1c29570ce932eda21f1b24d455e3a9b608b315a9b688d6fe3459f290a75d85dd9d5d4f8a6b245374ed10506bead689937b368a8d0ca4a77410c1ae8b323ec6570a7af8cd24e929ddd522574a88f465a77415a82eebab52026aa9db319)
(br 153
(k 7 14 0x26c60ad5b22bebfa6e0616ad92f6ee972aaad8d990c56d8dc495b5576646d4dbd96468a0335b78349ab7d1b2cd1ab3baf89eb645c59b492baac8acdd6b73f06adf4cd6cd7f2e16c68af468c0c28301afab22b3a92fafa5259ad9bba9c4da761b29b1c294a021d3344693f3b4bd5c378a75fd267090f10f4da4d036089e8c14da94bb8504cb759fa9db2c7)
(br 157
(k 7 11 0x1572db695fc87a7c55e1e2ce1a26fceab463acecdbfd0426d8dba85699d731375fb385fef70f25eae15ac163cc4202bfe1cb992fa32c8aad7c11d76282ad127014b8aac04556bf4153e1c0b34d8088d1aaafd654d8cd9f1a5fc56b04d963c6c63ace46ca8dff0e17f48c64a6c04608c16c96761e03894681c256e3373bfb1c7dae7674f97f2ea406ff870a780d9ea735)
(k 8 13 0xa897a912a243c26ea357a4b4429d2255e92312a535682d9081a5cb4aff57033dfd1d4dd9e8729101626a2b3881a0cc6e6ede17a31ee631e0751bf8af89b15cc7b9d46ae0bdbd98f950bd4898ecf08fa88a0dcecf579f8bd1772d86f25ef74915a20d4e1377f0c9a9a3b774bc0caf92f57a1cc4163a4b44132cb80901a4d3420287dcc80d270e18780d26ee404bd202cb364809a349b3dd4344639974118331197014c865c04e1ac85d90fc4d05016cdfea662416a67122a7b398f191a2bd233032b20915da02a7296ead99f86cc046c8c181a5c364c18194f772024657a6c963a4d9e8735))))
(br 153
(br 108
(k 8 12 0x5f2a215b44d44de65e6a5d551406ee9712e1453552a3c5498214cfb52823b0f5294d2614a5f0a123aa935d3c9f95187a3b3d4bb1c2958e2f814cdf173d90e27b3f2244f62ea147aec5b682809221115d4ce4ea5c4f592446028ecfd5213f9ec443052f0f097a888d5b455ea30d60c756a11d468979ed45750fa99282236021516647aae9e4506ba8d8eb054a9b2be26ca8ddd925d55108edc69f5909b64d6c1367b64895293a756602171a89c63b774b87b23a287512bf1bc4901ba974404d2404f69952880dd44f59280c445072e7d99b4bb1c2e34fc287b07b88dc67a2ec5ecba70c068250e3b770d2aa89ed7c88dcd765b43eeeb5d80cd67ea7)
(br 96
(br 136
(k 7 12 0x615710639ac8e7d823e5ccdd3d2e5066e1942c912972e69b92ea909726337ba90da8a86e206b239f6c72d229a9ad3cca2cda22e2c6aef5144a5ca69772ee8926ea337bfa7c1ecca27c5313e9aaa34f10d2a93a0a93da750d13f4dbaa6d4226e4ba6d67011a28b8d12251abb)
(k 8 13 0x6b4397f53d370f639a48b82353667135338674dc5c5a93687b1ee621cc705931cd697aba4c25e8243d1711e4d8bfa6ebe1649b9bd5c31e6a26e8ba6c4fb1e6227f3731c56c5e8373ba9172be1414fe349b9bd5c1644fa6c8e8b85926d174385309fa0a029b63dcea24d4434bcdfc2ef4f25831e9e6930dd66b010b69a45ce9b71549333113e298bf91a9f6886b5655a26e9f2b454c3d374129e10ead4d84da5c4bb1c962b59f29c0a844753631c878f62d4978ea6c43d8e185599b92e9f9884da8626eae9704fdfd373704fd6d364bb1e5303))
(br 102
(k 7 12 0x972a267893b4d3c678a0b3eeab4ab41fe2e15a8ea4d2e093284d6974f84893f714754ed10912b52e53b840f659d74346ef75a0a7605b8d22e4b9bc53b1d262eb4114c94d3cbaa52a4ab5430113a16665b1834a9c0cb9eeeb493293f68aa42cd2f7f18e15b1fc92d12cd2f634f83d8d3494a4b3075688b4d0425eeb4912e3f81eeee9f30ee34d32aa60311)
(br 90
(k 8 12 0x13b38468ca42a42b71ab1d66821370314224c8615b25eac40c977f4db46623240d21e5436d54ab455efe67b4652132548d1b1a7c4d5a2bb0a709a9ba6b2623752ae55cc73493b2aed1385260adaee979fcc60614f4eac69f0a768912bb14f94a62a6b26236917664859dd4ae9319ee24d23844764a9d89aaec4bae71dc48974fb45260ba86b45424f58916625cb3bfa7c166992a67a4dc33ddc45eb66f44aec349525e54d22f3d4ab262351)
(br 84
(k 8 13 0xfb75a687d4e89f9753fd34b711101af98eab93d06f56a7a3d06f56dd464a769255c6d09bc6a762269262262ad0ad12ed1bb99eea111496e6a717798a22979fc0c30d660f25b25c9e89756e9d4e25eae12e6b05ff327987a6d8e9312643e921a4cf24458e9f71093c2d0432b46522926900d265b6b2a5d1aa4e035d23a0934bb1d3594853b245e27c4f874c683da3c3d9ad3a2ee33cde8f13aa717b267a157cb9bc5eb1a13a6f5d8248314ea5c8f4fc45124f51d2029d1373d99c809e44453a8e92507b119eb248ea0226e6737a4c206406b74d2a90119e3d8471ad2ec94ea853655c26f124fcdc137038e9033ea5c4747d4b9240cf8da68b5a351)
(k 8 12 0x136a71695288d5388ea969e12eb34dc0427aa72eaa68b6ee37936c91598ea6a13e2ca6b7d26e26cb38b8a52f52e49c4840e7a3d69440eef5d4c8a126c268793241b8d2075da68599a4a090d9496424d4e9b32e526ee8bcd6ead109e912a15d88d33c4da5d4e14e8d13613e3d44a5d67112921674916693808a70f6528a12969e5a5490f34d4dc0426ca78181eca6a750814d9e8f25c29a9d7ac91010fa26cf6c9538b8cdc972448b92f0159850932649673d122895dc46a29d))))))
(br 141
(k 8 12 0x2ee2d54ed10a89754a2e7519fb64a08cb177b9d4c53d2e20ece12f03bbd0c1525bb48935956a3a51963cfea229e53ec6a9324b49035ab467b251e6494cb3658e9e8b309761ef611d4b91d8ecfa484192e2cd69b3966872912e40eee366ce18ec11d26cdbc53aee306ce25d7714f6768d445dea25de225ddb33da98aaa9c53b64576326caab3d1b27496714f7368a7b519fcd4b78aaa028d4b9194fcf32a335af823c6097e1e2953f23aecc68b4982935befe971222595350431b416cda54a2ecf3598b286cd06038d9fa9f0e24c80aec80a7c5d847b9abe8703c96b8d9f8b3101c6cfc8e0d980a6b3f2942aaa68b71a9a96ee6252406d2b32cb3fafa9ece3cc4714a609519fdcc1826b439270f04a5830fa78549826bbfa5d8f3b)
(br 159
(br 146
(k 8 16 0x15b31262d13a4a6c46d2a90a988a62ae85cf1a691035498d68cc4e929f11b4ad431a93b4a9270854a7e22cd0262ad8186d464a50adc6cc5262ae490b29764f9bcb2a3288a0f1a6d34da5520ad98a8399181c698f19057cd34131b1146881ab52f696088c9a3630a98882854eb39b4c78ca7c050e37326d31e821414993e6d31e32ad669650b1b3732aec64bacc4ccada2c6cdc0d042a71a1933181861d57c6b44020d0e539a5a2adc6cc43466b194984ee357d33623695ad6c688a496ad1386bb3d23a4657523b8d5488d1035ce3aa91269d22211dc6aa6069723a0d25d1f57527a5241a71b038e8f5525bb485da3c07a5b0dd5224c4f976a9b4e349bab8cd304466f6798bd8e9195daa58e0b399c87c6b440b24ddcd820f54168c74a119279c456b51)
(br 152
(k 8 12 0x111111808afa4eb767049d6d65c6cecbdacaadd049e96fb3ec42b6bba5e06636ae5f62256cadadac90adb2861acaad15b17ade36eab52ce0baa86da8ee5c196e633c934d93725d5b8d809732e65cf1a9d2be55d2eadadb042f53dc4aea66cb3dccc112e91bd96a19f75639732a737ab9756ac40d7bbab3c55f133d8b90308eaa71247583571a28cdd72a1930714adeeca23a9181d0c26d3a5edd4b996510341d4caf9af2e47501498c6cdc11d3723ea7735dd5f6351)
(k 8 14 0x284a8acb754f45ecb508f5db66ee244b54d94d4053d159c2af6406e751c6c44b9a22111baa9acdbd95d5eca694d50a238d489b29e8b3b165a971bd861dc5b25f407a91b8cf76311088a07774883371aa131b11a0d34b98d94d8bdc06ee335031594699b11c6dd6a319222407125051127688c05523449dc06b230c4f622bb6c83ddc460d545554e5db642ef635a8b1abe29eab116ccf41537112209f549237166e341269f668bbc3da62205a45ca10c1c4ced0356e346c8cd88dc4818cd88d8eeb5b15922246a4582575b3018ccd461d9d6ca9214d48aae930a55d95353b66021920ab92712a6a44b568d442e789a8840ea297a1b667b1d)))
(br 135
(k 8 12 0x1575440abaeea968d467a52683250d9b4989a88545a33d0a8d6d427496956d83419288692c86b0a436b75124b6915bcad2460aff3513b3d94d3c5a6ca3ce8218210d04609a53656c26e82a52fe2769e56b058e27d7b27ab4d76ae17c43dbc2b49b60dfc4f84bdfef75798cec1a365ae8b1cf68205e6f69ba0dfc3068212f63d7b3c2c75d0a9c498351bf9512837f282cfbae16520bfdd652c104b64982594b2d5f2e29a99b9850eac9333d3613ebb2cacf68d466337)
(k 8 11 0x4a44c62225d92b5364a4a5226369252d9cc92916b31ba9e44c5924459a4a5b29d0979884bd0c4fcde52c127a12ea7c666a9b857efeaba5c4d5833794d8c525b218337948a71a24dd82b58cd7426d222e6c725c39957244d626d27374f8988cf889544499e4ba757a131bba440b29748b442666294b049493d8eb654a3449d13223ad126f19a688ca5e22911774b94ad9539192524d58e465354a6e2911378c9379485366f194a6e22b73d4c5290919b98f19bfa7c19e4baf6322629d1234d4db2413668d4e6254c4bd3e7a1546caafa514e33d17378bbe342471a6ce952faf18d989775ee4b9ba1c755351)))))))
(br 104
(br 138
(br 155
(br 140
(k 7 10 0x59d5d20229ccfa2dec2ccaf6304c55b41369b23344febead48dd45456a1364f9dc6797647b38bcd145796b513e95198dfc5a829ef73b40c668a7276bba291ece28aaf2d42648ebb3e9712762b6cb0159d343a9b24fc1677bb295f06167010b2d155a611bfb19dc32ef6b1dfd2638261167cf901bd9dd4e151b2ded9f43)
(k 8 13 0x2f526679f466a8250448d263a1a4bdb04596ff0394853b246355a40c48963569a6ca6368329129406fa4a4eb330bbdeeca24cc1abeae2c6cfa4c74c74304994f732f4d22f6a7bb859cf4a4ab68212eb516a7d2faae81f196ea24eff67122bca524f56312375a4acc58e9343389315042ed33794a457b643294994dd480949b1d0cab351515a8b53e84752653ad4ad11d24d6a7d13e8e99e23ab55391ece36464a3a2da8523a95238faaf252649298ead40d6921bc348b38d94ab6862d43edb425c7427e9999d262bd7125d9e4fd352654ead9886f1e42d6666791c9759a6ce1))
(br 171
(k 6 9 0x1f6f3511414bd0c43d7fb6ace09bbda92972935fa1ca41515aa7cbb3f9c210fadad48195ebfa5c305262d4fe774dcc42d57f4b86b26c4df5e867d85750aaf15e5a8ad60a6ebf33)
(br 179
(k 8 13 0x192244b52b44755a873797558d8f21cc6a9c4398d53ebcb08a7429379b41965504bab26bf4317f2a39f4d95f26e7e106594de594b2a0f1aad031a9d7ac90b510e6fd7b371da1cc40ad2d4ce538a296b735797b190f680a82d99f8a72ff8915b4127c1bec749a189143c8785eedd6a5cd0f4cde42b6e769364568569bc87af5162ecad18d26a73504fc649bbfb1a17a56ae78d988c3d4c9f9a8808274fdcc59ab75f3b89b165afa625cc6ad7e338d2be9ac054f3b)
(br 187
(k 6 9 0x418df435693150d335aa6c5696a9f17a52475286879033ab3d5a13f8191d6ca6c0e33f5fd061c47f13531d0ca0ccceecf5aa5c9aa664ccd6282a4ccd35a188caf4476866317a5d9fc5aa6e62a7)
(k 8 13 0x2629ad4c476d62cea607f98d4cef431295e9b24d693331311b335a9894b64156536516598951594b29b65303a18bd40c4db66677f098d9541a1aa64f481d0c579ed4199d7c3783aaccb60d99aa62434183250aaf2f43aab4d61669b2f8bdcc46ccd4526c6afccc8f3f0971644752eb3388b0dec1c6de11925acd31bda5e7e10b1926c64a02337367b2324dd9498864cc632d5af93366ca98b2953a48b51191d81ebe86832a65956b27b53a1a5c4d5664d6860b58195e9b98cfc545760ada0cd529c68ad01e3ddbcbca625109b98b56e215f3380d7f2ea70a4af27d3ee6a1f7359f85ddfcbc979a9cd6760ad4066b530d99acfc2f9292a735bfced2e09ad4d3b1019dd7cb3790d55d93580acd4f87)))))
(br 153
(br 155
(br 77
(k 7 11 0x4745353d548a6a142bc7b67aa68ac912ea882450b51b88af4fcb2a92912a68ab30514eaa8b251d538baab498c752627f1d6cad4868b52ae88c05122a22e688e0d6a4699c8e91d2b71210d3e7749856a8450dcd1167901475b2c1)
(k 8 12 0xb33842bcb2a5cc62aeb1a24b19633ad6527431a3129d1a46ca544a0b047927e3056618269a1d651a24ca6a62a1a9c2e34d509a3b290188acd520c49a6cab522255d03a1a34a183aa4d66a921e34202cdc0871234b6954cda88c2dc4c11821d2a3891829fba870e0460d141835fa68a1b06b375d182d6f22d6b28d0a149911193035387b44566a9c6964284be04b27a43086955a88d609dd2e524bb16a54b3c66953710bb88b05662ed3e14d54a873f2e28194321dd42ce8232459ba8a940e9b5153ddc574d9544a8eccd22a3494a9825253d13e5390d5d94915371222c159d06ee2ec29cf6a91494689eaa622b33ec3075946d0e7e25c59a4c3c8bb4ca34e10a73da8617c5eee27b59aa69a85))
(br 139
(k 7 11 0xbbb4d24cb901599775111d2f82a6fe5f1dc7f1989a9dd5e5fc60c045491d2b582cf1825a91d377315a30602404809fd663242ce6a4dc040b9352de5c506027757833ebd7f135214fe475dd7c2ce02d7880a6c244c62a2912b8793053b80acefe18d318877f3644354357842d1446b045251acd59c0450d51cdade4c54116a42d46fecf3b85fcb6c454980accbe97)
(br 171
(k 7 10 0x43a8450a6c08e8754880b04474ddb4bf8af3585d936474388ea02c110d60a7c4dabcef5110a5d85a9837f4d8850ad405829b3bd7cfb08e63485bf8ee2d2c12e37f0aeaa6ffc306b18293a1822b05495c6a2774f91d11d60c04306026cdfd3697)
(br 187
(k 8 12 0x14110dc4d461eb527c3369259549142b567acc5985353dbface22282a89595463ab56c8549ab60a6c364ad15aa1608234667311a709ec88a064d44946d519e98d6a7767a5c292b34c4a4a9f6d5493f9a9752925a99369a183661a8d1793661a7129e5af2e2ce865712250d0a2364a2da893f0a9508a92d663511512c81ed53511fd42546625bb98ad13d3daec11864ad4a60bbb989cd6444d9338331ecee1f20208d9faa39b245762a5925baf84fc38b656a5ec750119aad0ad549515ab252ea7)
(k 8 12 0x1ab18257c0d1116650cb7ace9221aaf27e5048daface230123a23a3bb19520ec17bf82b4a1609ac609dd3e14127d422ff3d57e048085499aad246c62353f4908dbf870dfd3f1159a4c294a16093526d5ed91355469e4d4545369a9434fb989a9379b292636b6cddec547362eb51c1d3c0b6f62b5019adbd2e0c95aa6c4db367b10a2b4c94dd94222c95a91154b5410e5953ba8e35762ce028daf949236b4d3c59a62293832d37ba1cfca68cdd6d51137319fdcc527361939bad91d0a4d0eb39bbd9894748d8b8cff06ade6e9e15a808af8947468d8d54a6b9bb7a5c428851925de6cf6151cdaec5cea301468b319aad10a445670105a428b39aaee8221444592a913f5d992b56ad7f2ea7)))))
(br 141
(k 8 12 0x6ccf467cd45a93f3666a13ea59490121eaf88e93f43c28a1a947b07d3fa7ed3293bd9ccb94111259a9f97499292ff3b8085be922bf2981e5c50d7b22447cbcfc4a4c1569534f26a11d94abf0352686252c1252b5a78c11119ead6ee7767a5c9fa8a65d7716a9714fbcdcea22d4bb0d54756b3d92859aecf30d9b8d0c9e8d90b9d9ea39b5d8d91b33d166b3d46e33f9a8a0d7c27d1d5291d52567671b264d66185cd96ca4a5da712254e1d9e36511b4d3e5220246a5c429e6404f3203ad469ab5f1198092928a42945c6c06bf6703648ebbc69e614166897a2acc4b08ebb80e1e76a7)
(br 159
(br 108
(k 6 8 0x28543222a1c64468a288d32dd6ce0d3896768650e2f352ce30686293430dca19d389b282d4714bd0e7b1d)
(br 128
(k 7 9 0x2a71aa2acc2bcb3b2d0c53424e9b67b98bda4545a48a6b3466dec5eebeb198db3d16231912223559a28235829122211b11cda83458ccd45cd2250e8a50c5d5661676516749a1a4c598ca984cfa1abe6f1d)
(br 103
(k 8 13 0x59c65350555ecc51d11d2471a5b54d4744d69a9ea3abd89e9751d16559a371a91a8859d5b31059a14ba468529744c6ca9eab492594db25b4aa421ebe53d2e59c25d67989aede11b6915e4da46a2c1056a5f2e233512868ed966e14156c666a2ecad0aa4da444f4fa5955aa998d142cd5208750a07893133d5be3224d1721c20c7323cdc21e4a9be6d7646446687250a953cc59228325b1919152464a9b995e233255ed463ab5)
(k 8 12 0x262b516a4c552c90496d2a2b25537116aa2c745a8b5469652ba550b3216ca44541c69a5521bcbae3424ca136816a8349e355aa9988b55a54519bd09d4a29734888745c889110fa9d6b8d9a91911a0a1c4e351d8cad42ce4a29325b4911a2aa67a3a4cda3aa685b2e6b592c64598b3608b348844d9c53acd6a8d2ae53455f1b3d428434d42e8fa85034accae15e8a16a34b64f4951668d4883390e539ecb3093b991db2a765f5aaa6a2bb))))
(k 8 12 0x1714742d53632f434dd5e033d9e869babd260a8a0ecf434dd4f2913d8eb64a8a4a2a2a99889ec969e2a29745c506d2ae969a8c9457aa3311630ad2bd0b6547405b8d1bdb28ada0a16c75f4b8831dc672a2afabca7b3ca686cf151a9854936d93124d86ce2552cf9b8872b2a4a822ef519eb3e4a153371654d6a2cf988a2935c2ad227c9bab9dc1b2cd9b3abd6d368715152512305b21829baba5c304fe1a541ad9765744bb2698deeaf3b26a27cae59ca8aaea95d96317626c77bd854acec75167cde530f)))))
(br 116
(k 0 0 0x0)
(br 89
(br 112
(k 7 10 0x19b0114e9bb3c53982122a767cfc54c5c6d2cd808732e23fd8c8087bb1ddd4f29c9ccdd9f2d07b80901203974b9771a4bbdc66e2254e25d3726e93609492b49ea9c53e722233d13b494889cd952d56cdd9f33)
(br 102
(br 128
(k 8 14 0x91a19c47f23a9694e9ba34634fe139369a46a922594683f85946e346fb0815188e352e37ccc9b94d54496d0e6629aa8a8733b49e4286860d2a2a366e1378bd44b897750850a74df4399d2457c7fa1ca72e7708e2d929659434dca1ca6ca61d29097cbaee2b66f0dec2a5e2f33133a89454698554cde924ccb389ca5f0f1b237619da248b8999bcee4e448d252e45c973188119e6f0de932f6571394ccdf170de9754ab49d891a4817bafa9ecf3b8d853454d062228311369411974468291bd860ec6506f711a2cde7e117a6911a0cfc5154da48c2d9ca2b0b6388cdcb492e55445d1a4bc3cee7319)
(k 7 11 0x678a792d3ca492ead139a895e94889273514a54319094a0c9492953a7d4213799d3d6103bd44ada9f3599c340b339a8a531948c4488856d0456a5e2e4e66e21b1113550d174b90d9bce53a57d0f4dc4fa9e5683b8fe48a843bab52657512979487109de1d2e11246d14919bc662ac1))
(br 106
(k 7 10 0x4fc2856a29d533d2724e54e4e4a0d8e6f152664cca2a3244aed531105dd7c9c8bb86a63379989da24654dc2f66f198ab041377b2873345d3a04fe8a8acdebe8d0ad9c851533378ac657610f9ca7767053673192dabf1704ac651a26d1950a7626d1988cdd8301)
(k 8 12 0x11a7f13546d0c96af665e375f12da9c3ca1888ccd2daf856ccccb4b61f7705851b3f09aa367e99e6cb60a126f023124713b3188ccebf1704d8ef979992d878712228908e9b4652a27d5a13a0ee9356a6c24d5a4d89d15c27537333be5d195089b2b51926615a372a257499192b576af4ec06a54559c2e36324667226c6069aa2e5ca8e16671127e4e4a9c6cb51b372722367e2beb6a6ead999192b5420ba86a143f9124da749ba664d53726a56667bf1cb4a8d8889fa342371a7706b46a6c2bd26ad968ad0bda4e6f5311bbf97b25b539b839ce533267898ba34bda7e7697))))
(br 101
(br 108
(k 8 12 0x19ece53cec5a95e11b53d3f0e22ea937a1f3926e4d83da554e61c4365b67080e4ecf4302851a753267337578b3a861be6f3901dcd3379c87787a4c96a3a53c21e9f874de72a75ab3c14980853c05328d2555e21f615ac54878ce385924e48ecdc8d90f08fc4d063b3d448c912d234ce87993495552a33d421c24dd4c9698ea90ae25b5f43d26c31412367657e86af80a944761a12dafd0d3b8089ba34aa9d52a46c9c82ce15719692d23459d43969966b015288ed0c5852a0b2933b838ca5370d5a84745c4dcdca790fa09376184d50f0112a195199a9d51ba110e67831e9e5b43caf9326a45cc79689686b33ea28f9bddd42c1)
(br 100
(k 8 12 0x52a62a9384514d687aae21ac14c66e1ad574dd1329060a554a5a91926d5a2b53a5253b1364fcdc9ba86770433b90f6f15a579ac708a1d5cb68795d131503bcb6862cf659d8bb9dd170ee8b90ede4a41535150eaf2d087d5e6229f5796dbc50c45aa65b972b8a922aaf0c154a7457887b0d1d45854d9d574fab4d70115e2bcf2548af1369d13798aa68a1532d5a54525b01233153690d1369d0f68eca41373798c556aa71521bd17a197b2d4bdd166e0e270a94bd25ab4937a2aa51e2872d4e43050e4de2e04760a1d174dc93451522b4ef0f4d826d3a10c9b54d148c92d4e5526d262549318c937a1ad54ecf)
(k 8 14 0x1065aa9087a4e6a2db3115396a1f0d0c718f0f4996536093b6cb450e5a9cc34e2a512daf8549369f87ab44f92d5482a967a2b0c694e95f43d5a030e3516b790c21e9d9a95c47b3d4a6505b9c854dcca2aae8729e5cea6c7968a90614fb1e1ea115f21ece30e87466720f254f0454e3454dce5a4b47f2a7455dc9d8296738d96d9d179aa341be764e66e26f1960829d12a926f150ad194ee43eae9bb065251436a9c60ca4a18a7dec63d448aaef438d88b9bc9de1e333922a11aa10caa9528a183b5ccef6721eb99733bd5d832d80b34679821571b67a1526d80ab65ae1)))
(br 125
(k 7 13 0x4bccc5967228293998930d2974ce5acf27221c3487746ab441a7227f654b55a9725a54c56e7e2333fc3acf8d4d428965b7d8672a767ad40a7b4aa4b5988cf9285aa9cd90ad4d91953b3e7206721d522756a9b018c9b34b3c4da7a7b54856a7b3f5aa9e66c92764dd260b54ba672d678d91b2324b513aadab825b71d3ab2771b2679b8ad4bccd36c1)
(br 128
(br 86
(br 96
(br 75
(k 7 10 0x13f15f9995fa2cdc9ca3218e9a9ad521a536a10d6474c64351a18e6b5488708d999848e90e469ad375708754a6a23c8beb51aa988d1ad3f3b21a2ef0db8a6a13f714fd3538939468434a5234c33321a4391a6b063c98e6cf4d88f13e26cc79f9439a9ad532d)
(k 8 12 0x8c91a770d69f1179a85166b6746a4c17e662858e4b4a2cccee9b12d3389b4384ceae9b12d4cd7fabb0cee2668f08f57846cfc2371b2db399c4daa6464a10ba7961919469dc675f25ab684ee637b2661dc87afc353608f96d4c9886731e5b67548185374f262266a1acdcc069296cf39a984391739a7cb53b9ac3ca184b61b434d6524d63211647abc85548a5139968776bd5ec30474ee349ad369f3c89f0cf4795e634643591ea91834ccce5153343cee9b6484b66a710ae26a932f85735aa42ee61159bb93e6b33c67a4cee9b509194e447a3259e734d08cd9d434a9459ad845152a9ad651b37))
(br 102
(k 8 11 0x81b4cb49ba5a0df4199d2429c97bbac2091679874926696c34df3912d678a722e6f08ab888534a5f5e4a4ab965a2cb4abccebe6318127f7309327f5b3b36847b0c679866f1421bd22930c39c9c4948919c98e9319025a6f35a3d9e14e83169a4a5a292434f92d679ad2e06531a973590c5fd2e6f5784302ba249722e2c7374bb3cd606d0dccecf479bd264dc27cd625d077719e27e67cdcae272cf8b8258b1cdd9e6b4b9bc19e973589741b1d42a9)
(k 8 13 0x11a4da44a1a333909b3688ba4c544de2a1031546aec41a32c72ae9990a0ed3f3682312aa49ae2a1dcaf05ed9f3f8ea14cc8b2abd024a84df06bdd1533a4c5457e1a55d4511e539711bd2e6db2cb4c64746328a2ce33365a1d166f158c8af25c9fa8685142af89fa1853d7c86953afa5d3a4350f30c40db455c4bccc93433ccb4bd933a486b12a654d6799891f154d9311334fe63490da67a144c67e99abc9fa629d86d11e4db3d0a1ac4dd3e9733d5e1066d13f4c43e98e9f35a5c8d936cf50d141bc9b0286b4f898dc4595539f9339899f4550836cfc4d89ba7b3d0a31c6d16527cdb3113fb29064cd36287655246394324cfcd69714912f69a788f29ea19ac21a6ecacf34cb552c9)))
(br 83
(br 100
(k 7 12 0x112d512b1509fd8418dafcf486296c263a1844b363207d6aa7536af07929e559692d12f3312e96d3c349b33f4da32c727e4749ec6d33a896547488d368a069afe9c63d946ca6c6d71262551888636a65ba6d3e5a27b3f28b4d0d94d9ec1067a1ec5d4da5d3a2cf110fb450f6679a4a69041ee665167e65088a9b379fc659aa9)
(k 8 14 0x3da8450a549a89ace51aa51114e51a1fc8d8a84651b32aa419552952ce1f465273193d88f59d121953226a48ce5428d9f8654f422b35a99fc0a641d455f2ea7259d1b2732db0a354abb2729a8296eea1023cd54b67968cf1369aa969e04ddde9e9799826d514ea0427553228d2992aa5088ed5536a59fb1c2663257d3313319468834658ed514a46919549392bf334483daa42258536aba5344de333954a345291a0f6655488cce51243c69192250a0b60ae34a4cda4fc226833946c14e7f2d6ca36c214f96a66712729fc644f94f232a149aa58ecd))
(br 96
(br 77
(k 7 11 0x1ce5a43421c962d246667b21e08e198c729986661dc4743cfe9f25a5ccb696d16cb66a4e52d023dc6ae27d8f6d368324c33309f4993343c94a7cc35725227cfe4999f2d86a9426f3986b54358779986b6187f3550e04bd3e22a99fc4381f9152e10d9b83e4352f9b3bcccf61dc19965269d067ae72d09bdae733386835ccc8715f96cdc99c5e6a8d)
(k 8 12 0x2148711a27d5227ccf31c4fcde6a6b21a968bb1b3513f8d94692d26759186a9afed99a94c6392e19e9726a6689a9ba7cd626b3712ec3035846e34b61396b3d1e10fa885b67a1c2730d46a6b3709f544cf9ab1ca74f2eea88a8a7cc73f90d13e854684e886ddea3331639bcb66a544459267f10d42a3457ca7e0446ab6bbb66661a4a1a9aa596cd72e4c44f9fc42a349b84cde4d9968436a37799cd6e67708727ca62730d46851539a699466db552891679d866a9b3716d3698146cd67e25461d37c6a342a6ee4449f2cb367319))
(k 8 13 0x32eb3cfca083ba6d1b371262f89d4b86b2159ec71069984dccd4a13a5447952cceb6c307b9f99e2f93526e8d29826e6d46cfc4291acf1393f89ba2e5346a967a27228a8d99c5d1256c46cfe32bb354174d613f398c899d6c4e6325ed1945d1a137449acbb4d2958613346a241bd9f191372b91935899cdc6b9fa7d5ecd08519e08535cde7f1927e678851aa9d99a6d5e4fcd95d8c727433c7b3ea14ab89d4b92d36a0c6689b9ec8f1165fa2994a6a371919e1ac11e667b4ea6d52c9))))
(k 7 12 0x27333097a1ca499a72711394b54e107396780ee43989869d2524dc5dd2e9bcc666a727a1334b9a6ee263452632db2860ce5378eb3cc602bf3d9694662b50bbabe8e9a66613934ccc50e7a2be1aeca6947667314b80ecc52960a742ca699680d32dd18a33114396a72a14e899ce52960b3d36c9))))))))
(br 116
(k 0 0 0x0)
(br 128
(br 100
(br 138
(br 98
(k 7 11 0x2928d6aa6c11a994da9c18d4e29c65a1a874dab42b53e4d853dcc6a8929b0a72191e43ab4d211e6721ca28daa765a744e88d1aa9d09f29f1a5b9d8a6d5c16d3ea70db1996973464174b2a56caec8c843e92ad16e5a08d4dab5b29706724208e43aba1d362769f5897b1cc970cb43a6c19c1b9d93b474ca9374d2890e9f568329a29d23229a7d7685)
(br 77
(k 8 13 0x754cabc4dd5e1dc484aaaf286855c8234aaaf1215788d6ca2d4ed503b869265b2c75388b1e411d7b35a1572950776595e21e6385ed0dab90d219dc934d30a4ccf621a15721aaaf1241765ac753a740e2cb58867dccabc3d820eec735418516991a22e75590a15721e4b904bcb4ee6cb1d4ea53521d66626f834593727e92062aba5c23ba9a4cdef61c4afada7912e25b3bafd043ca041cc9fa5b65af8ab9dcd9bda54af869207632129243eda4eca49abab9dc3c897c3d3745b66f66550f077aba6f3b14e8baf9ae6226299a5c6795f99cdc365334b8d94ce6e56d3387d2481077bb8afcc6ae2bf892bf199bc851e2af314cc366b610fab9dee72f1573b9536ccdc45a62968c18a7bda2e6e29a7543e675f25ea099322c3accebe5ec3acce6e11769525410aba2ea622f476596d0e1aad)
(br 140
(k 8 11 0x4f89f4855eb90ba5b4da1b2bb08eaf46a9c0da1ae6f3b4f8d51c4634da5884ef4e4757a34aaa924eca4e24e214136cec45d25aa5b69a8953b3417606db3aed3f3b29a29a9f266cf2d5c8366aa1a51abb31d4e9512e638972be6e4b52f1454f8af31a58a2d4f37b384bcbca4cb45365e968bde0ccf9b8d4bb95fb39494fc1a54f7b9b9ae860db2d13b6acd667cdc4a82da4a428d0af9b8d94dc2dbb8de4298d1ead)
(br 112
(k 0 0 0x0)
(br 70
(k 8 12 0x86abc5dcee2186321cae67a946185cece6710611e7a44a1d7621b4d1dc9ea3d5e09f4ad349909d298ee85a884de9a6d045a5499a5b0d3be5cabcf686b90d230f8d2d93d1de5a31b3b15f439a427689afb6576137536be0ef974f6863571a4325e4de864cebe15f86b5424355b992f21b45cbd37723571a59578cf15e66e2562a712da4a424b6ce4ed332670f2932d478a759c254ea9d92d13fbdc8716b3a3c9b8af99c36be10b6525fc126e96ab225c7936682950af9b897306ee32c99abcb4cb4df0d137a29374b5b299d2686ad)
(k 8 12 0xc7096b1d4e95176428d18798ea5020d4a4a9555932e8915f9fa1b3d5384c94aaf6884189720e5a19e83a0abe230c74584bddc96b1d070d097c35494b8a4904759689712e419068221b650d2ced244aa93a99b8af21aa7af9ad5a25a5de82ad0c75692a294a715a61a550634496a82ad4bebc2ceaf5c86915759eca55d6786abcc3568d568c0ad869a65b8d31b6715b7753d7c2254e29286abda258c33e3b7b0eb3356cdcc743))))))
(br 150
(br 98
(br 75
(k 7 12 0x14e590dab10b23794a588592954f2b061cd6cf5497714f419f54f190732da46f0e6b10a836784353ab4879b261842c3ca9aaed92185498c6103ddc5b2a706117c4715b6d1b224e1eca57d578690f262745f15b831626b0f2cf3988f53c85444af91e3989529b2fa791186a76669b)
(k 8 12 0x1965da3c53c87997b99469a94a7c5d836aed3e19e8f0d69f5684fcfc2db3e32670adb18734284eccd862326f2c65f14d95815d433f8ca0c9594d8ca3d7625656ccc8caec238ae830f6119a6934a1369ad3e276abb56431cc4e88f3d94b332660f652ccee2674dcdc5d8bb26e7e21e9b11ead0b64daa59e02991ee69f2ec266a93d93352a6eae0b642b3c635062a4d69f14d2c852aa4859594d8caeece8709b989770929b9f8550da2e67b52b72590a61b454f2e5ba6827e7f1988e3414499a7ddd761f43e9b41e888e4cb4d9cfa18c3a9a456902873689b2e62db2d6514d19d3cbf3f16210d5a1a4cb17d37310a2c44d210e432c410cd29bb28b4837a29a4a110e5ba788f1f49b65b3d520d29f5351d2fa0c7779f8a132e9a6d26e434d929a494d9ec4ca953aa7))
(br 86
(br 140
(k 6 10 0x63d34a6ace19e6f4789fa1827e9a5729a6b428c34bceb752e204de05432159c3672610793b3d0d9e10a6d23aa94869b6508d1d74267a9a9fa860a9b2b3c2a6c34d4fecf45)
(br 161
(k 8 11 0xc9d5d332834f09232f5f9998e54db30d1964ce1a0d30d4b8d94190d12e1336431b1f2aa506db8a921bd4f25ebb99e98c34ea25cb3d7c9f0c308a69afc352a15c9757ccb0a24ea7d0b7506faf8c1234419824baa53e12ea9a7897aa69b86d14bba7e1b42fb1f5e29c10d4f6755c679bebe2de63e7ec70a9aa69a28aa79f9b43689b6ca944d84d90f2665ec6cf418cf14a4c6ae14f979fa2c678cfb8a7f639b83aa2c4592f2da5bf2f4554898e5cc9d852b3f3261a746a9c3429d061d4d60d6755480c50a570492198e693196f04b20c92bbaaf934ddc52f65)
(k 8 13 0x871b4c113647b3c3491e4c48d33cd69508fc294510e43d9ea5a4847e154518752d964219e98d948d19eb295759e52452ce9493f33d31b29d436894c3d8223d9e855494929494d14d7a3c4ba6664d9ea12a6266a5abcc5376d18625c34a9e9e6588708334a9c0c66953a5c10a8f3185392e452366935b3eca29b4506353a5c12e6129cc6a510e3b9372986b4b8cb087674354e46c1a4926320c24895486767347b3d1a149229cccb03b9cd9e4df5e8f157438cf29e39ccd2ea10a24ccea0d275b489712ed91e59e608a725c7926667b054b0d0cf1dcd229d375ad5722861d143499f653a812f330d9b8b3cee7307367d949987739973b29ac43cee1a5b30d4a88b19ec108a1ccd2d952cc5375f)))
(k 8 13 0xc143a9b51097a7d0c909214d86d2568601dea2572de0c3b98743b3d9633c9b10e67a9a4d8e3510c64d89b12b4f2aa7f4353a9433d4a21c775094e19ea12e4a7af8551d43a92e60a7419ea160a94608aa3a84c4c122d14baa224b9d53a13ab94a89d2e433d42c152d7d365044b9829b0de33caa8d097538cf5ca546384df6c761865d30413330a85829bc683ca6d4f2aa96870d2be358c1a8860d3457b3d1a2552b5494d0c79f885609ac2a52acf8c857b3d7212a970ea19e69024b659e7b4aaa44a863a543ba32754b846d9c5151a751b24658e95678c71628d52dcc318773a8639d4484b27ba684ab1d9e0c7a7d0c8d52954b0864ec24712b65af8b2cf44ad3e862be4fe75431d41b361af810ec2d931eca31d43a7a555214f4ab644ab1cafa9b458ccfd4ecd)))
(br 134
(k 8 12 0x25d4265b14cd0ab9dcabb2c6795fa2a8536c113270a7a0e197d2662d9025d36ad136c0d35421428d09bdce9a9b5782862f6d15b0f6a0d7d5e9b13153b162215b752d2af2925798ce1668a49dc2349bd0d5fa2abc4686a9ac1a56da29841dc46954af9168a9d4da858215a58d5515b45b4a245155a3148953a5c64e8a51542c12b65c577ab8a2b041aaad3a8c350dd6bf316cccc9982be7b87142c1af860a945de6614e8b305570a99555b759bdec1a6ea186c3a95160d29728a8d578263652aeba9d52ead6c8baab42b6ca6aabcf214a26e6b6aa8452ab5835f4d8671316c9e58b21)
(br 142
(br 144
(k 6 9 0x15a852a24ff16a530ece8c198a6c1a55a1ad0a45d4aa914e26c5361d0ac51573573a988a545ccf08b568ad66ded5262cdc27f5152861d45306f64fd1733ea2a54d84da158b55)
(k 8 13 0x1431b2c515367867d4eee2a262cad29a7d045254a06f3292f42ab55225c5268a9d34eb989724859e57732daa4d962da461ca7b4823e32aae1c29eef739e835ab49b04daa68a1177511b436ca9e6e54ca2a6341187b4a32b2e9cb49699ee0d0e14963aae46e2283169568a7888a757a5c46ace29d67b4a7a0a957de65f7318a15acb95ca28d69b2ed0a30455d972b6f74557cde9a504acaaa29b7360ed33d08b0d6cd57cde2e28767085a288729db3510d95159324823d537550ecead0b389b1a4936951552c504b9ac54a3d5a0c74ac4446912af28a52b654ecd67cfc8b88bb65110ad6cebcde4455715a5158b691b2abd552e54462d14a6aa29883654f4562da4aba2f55b98a2aa4b0aaf430af6095545db37d157a1b366f33))
(br 106
(k 8 13 0x2e6113196ccbc16d6ca6d3b3108708ccff1a4fd9aa79da631b2da66827536d998cccba975afa3215f9b843c6e7f8d468a74659b212320af99a86b4a3487863cfc53a771bc6c659a0c157ccd3f0a7b995b306be9b0bb42b149d8a4d7c29d9a2eca7ca973739fc66434d2be4ce868c899a7eaf23257936ad0b8d7e6646499d7e7ea76c8c38a79fa945d54a5790a9b29a4fcbbd34f71990cf429e622b66e50427e1f2f4cc31aa78d8a799a435f50d1a0c717dbc282afa76635b15e15b31458a9abf314ea9c4dd5e428892f7731118bd7c2d27bbda87374e95f4dd833309e95a60cc6bf214d89d90a90d3456cd6c10bb428d94f43058e5795d42334a0b655a2b51b1119db64acaab2153cfe3211ad92146c93f888551bc50911dea7e9b98a758b45)
(br 102
(br 162
(k 8 10 0x8513ec127eb10a6a7d8229a85578e430cafa68af8b83babd9e8d04bb1e561accf8c92b0cf35c652a13e6b19e8f32aa430ebe28695524638c82e9d42bc8a8f09720d8e33cdea10da6088f67d9c4a6be9b89f8cd0d52ad11b2834d29a14245256833f8c93f059c2a434d075063209b48e1ed13610ea1b457d859eb146850b1a444af286e74d15f8db3c594b3d04c60d67d1ed9e1ac35916692be0d361679ed2a0f6630d63db3cca2cf11097b0962af3acfd52a7)
(k 8 12 0x1118ca7c504b2c851a8cabc9093338519429412a51957ab4525213b9190db1b283332669fb125b6cb2157820d8f2b46d3388a9c2944ad445545b8da0965556427092911ecf282955482b8d64fd0f4add46363652643558ca842355e1bcc754921aa9650e246abd0a0f6cf4a8c3214e1133579c54a13e57a349f98e87a43195c9332666306ccfd0fbac64e10da678b2abcea3652aa956846542c728667b64aa82a53b4d4a838dc54952ccc3a95257d19aa94d52c846c861f02d95a454c86ca24365444ea16531abc56b654a07b88ccc45b1c234d63d899d7cc6d94acfd4f3d))
(k 8 12 0x2b4daa106d50aec10c8d53811a639fa6d5a23576d9065ca5325a62228375444da0631111ecb13f18a36204aaa119646c55509b457d198895f43d967da693f33c4392e32f1a43055509966f050a6655ba953142970d2cf9fa6d5aa909709f36aa425f419faeeda17c9f136678cf2ec9b2f82eece7b33cfa2328f13e871f4daa9a6826cbf3f14157cce242874db3c0ab4f08d9f8c5369756a14c684391a2579dcacfc4288750d34f609dccd36a13652e3649b528c6cbc9dc6c169a6cdcf626c1ed36a74bcce2225c878d41ec505534d509977f444ac8df69948072fa97aa6550cb568a72b45b8d1861a4a15d9bc88a1e284d91531199a6e629d)))))))
(br 125
(br 98
(k 8 12 0x2a33525e056a9e5ed99acfc24d49292cd3645389b59d461a12ebbd441eca513a56cfd4ed99accc598ad27cce10a9f13ab310a294ce9b9b8aba6c67ab41370f4e89b3fa950e2144296c25f3f42852a6d3b331365d4f21714c9e54ad925e54ece1b22d8c77326d4a599fd4e14d2659e5896913288b643d93f2d926164c77353994a485274f6f949b29b16650c5a67f8753c64c3a5e4c8878db4f8c82348aa76cab52f2d)
(k 8 12 0x14a8713552a9c23c9b2cd5259424ca436a1eb942b3c0cb355283bd5c294ee24ccf673693a33c46a9d522948c9b50acb0d996897aae67cb566262d90a76cccc6585389b90d368567cb5730d25e13f53cbe724fe6625c3bb2c25f734fed255666a796853cbd330456c81a4a56cd952e1523a90b651374bc3c4982e269b2a5cea52b659f2d56825e7b2f14d9f8a71512d8e73d97ce4126bacf52a434624aa56cf54a3129ccf6ab332729ea3202a6cb859cd5d330975693a54da4ea55c54ccc7f52cb566cd))
(br 135
(br 98
(br 75
(br 171
(k 6 8 0xad0ad9b92d16329a79ac32b0c4283187e37cdd262528568acc4ee9e42ab6234b13584294d54a043647ea52c4fe9b)
(k 8 13 0x54d7f2e6cd85724ea74f26629b739789f0d6b1a7e9c2675bbf84f835589ac56a0e9fc709b282a6ab666173a6ccc4347396d4c2945894475b893256cb9db69b2f2f89ad4ca0a9b33bf860ccca088354e9b2d13a968a5b884da954335a7ddc94849d34ea24d322655a14dc6da4cf5286d11a8514ad909d618e621a3f1845892cfe67a85364ac8c9fc930993088e49d2497816369236bf2b3f89b99899d7c8f2d5985688d506da365a333149544429434db78a0c354dadcbc2b92d0fd36364a6a85874f2fe5ca09418aa8a305632c64e9b4ae8991b2a5a8dc48693aa19a8992326c8ad5c4a14ccd4a0ca4a0a5215ca98be9312d41b3e6aa5ba86b0832f63554eca9397891284c12e6968d45df061cee6830da24ee250a745fd260e69b67d4e9b37))
(br 99
(k 8 11 0x6ca942d8c65f0a515e9e182692c4d62924d5b25469ea529a4c32d4a16da9eac529cc11e5ea0cce5a2625cd9e7515a990b9a4ea65ccd999a966a9b0da4b54a1b448b04d62a653073298cf1aac1358ad0e14d2bd3cbfa9e304cf8c9aca9973b389aa52c10ea4a533ada969e53498a7a1c27d4143ccc409332f94f0bf334394c2784fa7a4c09e93529cd36a10d64ac2855a53bf9532f89584b69a5336a2b674f853499bc2a526205422828196850496d346ca5a51b3cac4e8db2f9892d0ad4ccd42665b2f8a850535a9ab59e83)
(br 67
(k 7 11 0x11b0ad9ddfcbf97f1413c98d46eac8625a7f33c504f269d1a43c9a6c6a8a8cd51a2a33b8a8a796995a368352aec2b422d365a1b2a0985332b2ab65b5326a20cc108a46d365b4f052dd4228a546d365b2b5d8535832d20c1ad82a14fd9c2a50653ca79acfe0549832dc690a5b2391525a8d182614ca2146f56a3c15f56cb71a835d83fe4cbf92d0c12965baba790d3757)
(br 155
(br 51
(k 6 8 0x83173998ad232469ac5fbda4c4b666119a6ded2635a7cb588d14db990d11b4dbdda4baa9a36d4d265252908d4ed36669b)
(k 8 13 0x2355a59a4c2b59e0a6ddf2ebb4189d2649312bb3919bbd34a2929349a357599bc46835acc4caed060b1a0ca1ba8a92f6b3a6c64a4a9a0df69142cfbaab5265f1269983791a2f74d8ca4d6623437954c10ad464a1ba8a7a769b7b5da3c274a6932526f77512668d5cde16ca4860d3d195d9691828d49ded1e1668524d069f099344be264de02aa14de2c7193599eb30a6a64debb41899acc59886536f64a54d9997c0f32d285822cca9356b993d0acf4d8b5a6c508b30b94e9434d469191bd32bb4791910a8314f2d8df3306f47aec5d9064692d304832d915304d21b4c1509ad3e4704e94a0a52fdce9b975d97b0515ecbebb4982447915e0c465422af292cb3b5688d2394f4649d82b49ab6f6bb4781988d1ba4c5df065b29eab94f29b19bdaec5d93127715306f66b0a539a0d3e57))
(k 7 8 0x2b45495b2d67a4c4a55a24d5224ca89072b9884acfe830b2cb6a69352b0c9692b9892d4be2a12da9853978cb95d351a9f096d3d1e14b4f6188329a14a53a79fc1273b5692d3069e8f5d87332ca6ae2831064715a8f05254b4d9685594d3d3f57)))))
(br 106
(k 7 10 0x262b30c350843aed5a183575985689abb256b3afa342b58654c60d9cb33b860856d4e2a15ad9b3aed0e30430676b9142c31654ecd61dd26b31b20c12cd1e8d9daee6e26498a1c21d82256cfb04aaa163cd426f3b5d89ba6460a7d7214db3a242ecd99ba77155693b1dd6630c639868929a3349ba774d4f94d63b04334c197881b387930453582939bacd4319)
(br 102
(k 8 11 0x12b26777252cbd5d66770958ef2d32f2907165eaeb159a5c19f411391e4aa68d6714a3addd134d0891d69a975982c5264b53359c30a5596d5d66770969332679731d049592b3c899a4d134d59a5ebe8d08d8eb292c6ca5289494aaf8a5c4d965a32c63a52a123424d66659d4bda5459a969a5344b98f4102cf2e97378b3ab440a858f291574bd7e8aa917233d3b59860a8411596d9d374fae44beee5dd2e9bace9a0638cf6756d144b9d65223696d54979379dc54a4a7741097a2ca56319)
(br 134
(k 8 12 0x12f63abead2624689b2748d5c897cc4a4aa7150b9a9b3d5b351161dd3627c33db214a77aba6d723657617667cdc5d65e2ee6e09cded372f4a4ef5732d66d113610aa10cb3c849e9c4e6925528a4bd33b4dcd429b52847adb574ac2e7375096da4ccc0c6553b9574b8a2a66db2f4681a50a1425b5553ce3455e725552a6e5225a56d3c155424ea644e65a12dbed242b672b932cf214f9cd24a8dcc5de732d50a940d381526ee9b8a8ac7370bba792bb3a1f4e1dc59d0f3932cc0aa20cfa9a9f679cb6499915a6a5f492a94d544aaaa2b0b64348a14c9515ce245357379115a6a5f49b9a366ac1)
(k 8 12 0xbb26c33d1a14950a6d4b41063a854a14aa167cd410aa9292549848ca551a1432129261948cf54ca6a34438be2ba8431a8d4789759a5409b4bebd421dc975989f09f4699c77b39866ac111a2366a085af9539aae54a26c46d6459c8f46d04978bb4793b4bc97dd66335568a6a644dc87167acac66aad0aaa6e9a2e53119656d9e6aa51622249b4e94d26e9d8b34c47243cd55a9712a095c6ab562119bdce55325a99d249dc869a09f21c4fcdd7379196338ada989f0ba4fab66f671619bace6a8d6084da3213b56c66cab1065a769da895f9984dd66ad8cd044392e276f2292596773759865ae27754c2657737b3cd5a315)))))
(br 140
(br 106
(br 65
(k 7 12 0x167a2cac29a4f8dac52eee614956da54515ac766821e9e44ab4aa8ad2366a14442ae4a7aecf627b372871d44a9db33f0b6d269a5359a56c5b4ad9acfdb33902154f1b1b69a0a742ae4bb0a1639765f1b26d9f866cfc9bd9466d2567210a72b5654982158aa70859baccb292650ceeada4811ac52ca44ae6bea72be2bf439aab5b315)
(br 80
(k 7 11 0x364a28c75169acd1679da56c116d15e4fa6e4dd274d608a4d34c714d9b95a8dd159a15c930be3da9db33f1356099a33445d9baf37853b1c6394966a240e63fc5d9ab319ac1c39450c4b36934d9bce4628a76389e99b3f14f4d3d93714d42ae4afa8aaaa9acd59866ab2bed1426f8d4e51b35197b9d358321)
(br 60
(k 7 11 0x1714ec2ce63e359b4d2364d51d18f7529b69b98aaa9a6d31d9a474b3a6a8eabc9aab5b33f2da6689da0457b35722da304aaae71a8d2b66a172a4cde9b3927e4e4aadf4ce966ad9a95f15a45d7373a6c844867e26e7650eee2b49f2bc23d5a0b99ddcd3e2b4b90b99dda423d5ad95799c4eee64ed5b1ad5e599dece0c6ae4cdafd043666b432ca1b2b295eadc699b492ea9f8afb4824d662e53e5bbdd366f15)
(k 8 14 0x14d14d276a69b71acd36429f0e3054d19a5916685b396795d1446f1a6366a29268d36d20a7b9da59a06299b8dc3a9c53cbd3d1415c85ca9c5d53f03356c85dd9c42823d9c6cacf731b35fc6a9c2e6bbb398729b7353cac608c5305b3350a7629026698257db337a2cfc568892aa9ecfd722aaa4accaa8af4aae59a3076745c59857cd48f8729b3760ce415e6da68a71395cabcaaa6a5ce9a6d29a5697e7e2bea719a9dcfc2bea75cabd664fc16b9bced674515e9c8adceefb3522f4d60c8408f5cabd0e15e2bd3eb9176ad15f599dc23d7687b3818b499d8b58c4ad75919b49b3cec8f87052637670478de1e7608dceef7595365f730d92f7219f8636b2636931b1678ddb416bb3e34858de1e775f5389aa7745176608bfd1535b19619fd7c9f9029ad3414f87b5a9a29ac52b4a2304c64f54d4cd266f15))))
(br 102
(br 70
(k 8 12 0x2cd226ccfc47a5427f6915f9fb670b2d09be6ebe30a25f422a517e8ac42cc5a8beb6774515f26f610c6d7e771b13b166cfc2ab739a282f73fb085cb6672cf0b3cff1259e733b8ad0459945654ea14cc9d0d9e555114be7f1d1422bf555981aee65b2a467abc4b6be284afb99dece2ab392f73f2435f0af9fdce2e4bd9707b13b2d9b58ad1242485a35f2229692b4b6be445722446d11b36a858a83538248ae288ea256ee2df398bacc2392a10a6d6288957a9d2e4e42ba2aa2cb428b119cdec628da31515088e171a8a9b6f615ed219724c6bbdc4457af773a2cfe6f4d)
(br 88
(k 7 11 0xb49272d17113e29ed27f31e5b552aa4ee9227f8d196a49559ddee831519e27f212437d08518e5db8cb6aa4e5292726649cd26d311a2a84908b39691111123cb58a4ed1d1872e8b4e1e528ecb6aa1959fcdc5a54257d6657d5b62ced1d237290cf45e224fe7741a29374bc5570f3b05149a922bf879dd062a97)
(k 8 15 0x14518232e9a751895159e5354508325d53693acb42557229cb3548679a44bd4f175a6cded26c9d4f233c5994556b0461cea5dd7134aa52e314568429ec9353a0cc38ad41a5ca28a4aa2c59797113d49c5c4b52acfba9a45d6d26c8d929d06314af4b456b652e759fc74244c74b831e832b4ee9a1734d25e4dc1a15cdecde63d04c31d69a959c9951d4245690d64bdec4ace6ee12acb94e9f1229330a62976834d0b9cad37ba8a92cc4298aa7418a72cc2454e1d552c54bc767e18bb49b2a90fe63b0a852764ae9a2e5b21458e950a9a786ccdea228475a6b165a122c513f48acc948eaa914e344910da3aaa58a2451d30c4def69f59a5ca0afa1fc57d2b9518a4a89f2cdf73218a6d1824f9874913e26e6f164f6a92e949186592b66367e6f27ec734a868b11)))
(br 98
(br 150
(br 75
(k 6 9 0xb1cdc6c8c159c7467a2215275204889568a20499081b2d14fa111a2ad26c9d454a063a831522b8aa133350a7aac44fa081b2dd4a78b19fc468a364b129ea9149b8cbe3b87)
(k 8 14 0x27f69a7b3e222234f26b3f36b026914d4fe2227f114a54db48b10fe2046954d959f452229aa9a534f61fca967890a6582b919e1866a3e8309a467ad329c0834ae26d14d63826cda75b4ca4b15c9372e32f50c40d363a790ad348bbc3911176691365de1d0e13f88d7c216228a99f732228a99eb982d24742c467f875389d942852bac111d428b9475823d14e27d824d54d5d95c26d82d99ba342ed5a5484333cbb0a2d357767438cf28a517874d1723666a5363a15fa6cae238d2222e51a0fa46d3f674bd4f3da2a67dcc50c4cdd66a28440932a913285a68a7aa4b486b5ce8a8588cfd4e2e681034cd54d889112fcfc9ac544c95a16d72cf638a294e50835acc234daa75ca14368a70da21a7e7e1455348f6559aa4b1850c454d9faee6e83))
(br 138
(k 7 11 0xca9744de774d2929dab4176ba6b49dd043ccd55a0919bded2127697167a4a0e9a99137ae97f569490859dab52eb117d065c6f0eb19d8b3cee5e17bc495b8d1679dcbca49b25467737a08b9d1460821c97c6e1eb33b4bc5244fc68cbb1a7f439a87913ca4a0e9a8d)
(k 8 12 0xcb15a2234dba846b2ebac115a053ae6ab8d5751ad915b9d846abb5b09156b3cf201251b3bc6ab464e9f5d6081e6ba75ba822e8d9fdcc8bcee9b21282a6a5e4bd5d195a884959c0eb95b8d465e083caa069b69548930d6126d245c5b4dd228d2925a62297608c0cd4aa84bdc6a311053a5ee32f6cc7411ac1266b233c569422b6acced1ac15d66a4ee9a2beb3853622a4855aea5e9f2905354297a78d9173a6a86cf2b05254e8d162afa5f0e1828db3cee362eb350cfbad0433c4fa0d345353e15aa6933734468253458c54d9e6f118ea0cac8bae55119a883a69622eaad14e4ca762f73788d36825349ac463a970d919b6ce066a2c5418d967141afcdc6095fa0b03353071d88841a44c1474a89ad63d2341a6a367f45)))
(k 8 14 0x13b9c9368d25a282a1a72af46cd42c2a6d1457a5d1a29a59c7f3666a8d5cb041765cd345ca66822e43ca666a58b44204a6a3434aa68a09bd7d224cd0448cd426e65a2eca90ac4a0a6a831662cd3248469165a1d1562978a9291721629706e144b13ea368b351454b832d23351a5276399aa5d62484525224ee434d0c259c724ec9bace9332c92909871ac9bd0cb348cd51b151374684d68a9328a4d4eaaf4b81664ff06d0cde8a8d18e2c33561e8a9796c758218d48d2467d742e3656788f12f438a82a972cf172c117210e29c874aaec9ca762bb619ba3ece3049cae4cba1c551b35021d1b351d5822cf4f0bba5f2743679433034519643abaa7843cd4ba32d4512f4f0cfb8d74eb759fc75b2ad))))
(br 150
(br 75
(br 98
(br 86
(k 7 12 0x54c7d36468438a4d5229ea1a1db31d165b4ca41b6d253d8226cf21e541010c63713cd9421ac639d4c0fc634d985b2a529216552a3a636ca3466921073b2dc5420f2cf4c69208a36d3c4294f3cdb652b114a66461a793e364e699)
(br 77
(k 7 11 0xea469ac5cedec39fca6b0c3facc5dd8755cfe049549358e12446a9cc1a95b2430a910b6929f11cb8cbaa59e2a423622d9539690a74298258ca419c4926aa48894a11b1153b64879304d12d025291a55c97aae30ebfa723881234a586881182a5a79692c48d11d4091a85055a7c46db33092888b11422e31d6ca958273)
(k 8 11 0xb10e2a906d67a3c19b6d589ac9f83197cdaa70b23042d985326c899364a2aa70d5384912fc3ca4304e6995887526461934ab957b296c4dd069f548932945493e6b1525891ca9a6e9988354d336397c1076910258aa4d9b282a6ca5b18c8ea7b98993349a8cd4193531cbea52523d86b23c8eb10c62583ab34d60c6cd063d167e754184ce256f0c6c72faa41ea8a0f52f153451c8a50632597cda2943da4d42a7a79948e83fb0f5fa08d931c4c850964c752d042a7453a8a11426552cd6ea69c29f2f730730ff65cbd7c63864e42cf2a4266b19febea7cbd3c5089f1cf3e99cde9a21ac10b34ee64468fad90fe5882ad3d322ea7d1625c4eacd32aa6232b)))
(k 8 12 0x14aa721a1dd360f2631dc549aec64dce6ad04d91d1ea954e142a50758eaa4a08a98ed0c52a1a58e873556b1cc329e04534a6e224a9355292b26c1d49b4ac540d311c6c35663654957c2963a53e521cd4d16329afa6ca287594a3aa90a2a369a5c55753c54a923b1b2a4cfe3a21b7113f4994d0c2370633f2699824a727714ad94a894aef3311a694a54db64c2034c349f3be5c364e73757cd55ac115128911294a7a7aafac4fe04accb1135b3d520b28d2842c8a19d6c2a9142a1820c75b2a4d52c719e0aa7faf847995455493329ec714f4f48232cfe86b1538a9162549bc57d1a54cfc46885588596bea1952b120cf4156a2085b4d96bf2b0b13891a2e33307fc2d5c506ae8d284b12a9dd66294a4ac494a3a295b26308a06f32da6ca2869f3a8479a41d59f438eaa55acd))
(br 70
(br 98
(br 155
(k 6 8 0x21479295350c1be8a7b3856accc13a99f1d0b4d4656133830e6b2d7e7e434a8ae4bca64d960c442e6e613f73958792e54a5cc5a5433f05ce5d3e5dd5caf4d)
(br 83
(k 8 11 0xa7d0636cf256a7867a151123e1c2e4874f8cf5369e83136958ad29b2b1369591eca1e4d9658a2d04a50f25cd369f5f19e14f8891f0e0da1a4873088ebb1b29d0979ed72854186cc443c972445b3650a6c38d9a2b2ebf3f0d62e4a622a2b54b3b33c508f2275734d1986d33c69e8a7b06d215726cd95060b24293f2be54ecf2b3db2c5285cd372e9f06d1fd726cd944a885a28a53f87fbbb0f4f2d95319e4d49b28a85a6cfc3f94db2d7c536665369e97e9c4467f8722229a5329a88e34b25883fe35453666a2e4a2d24a0a9aa88cf1a7136942d9c8f73)
(k 7 10 0x53429ebb9de1c2ec14d729fa6dcc27d7227c41aec29576236a54985d8feb94f94ee63655a19e8f2e69f099a6aee56670bb08699a6ebe182532ec9b060e0e3aa082e54389a6d3ee633c4184d4b6c1359733fa7c39957534d636506bbb3856b3c55c869b11d4d5822b51e41aef0e87)))
(br 102
(k 8 11 0x57f0ab99944f8ff2b13e4ad8b10253b4867abdb2b91834ef0e536e7570b3418b92cab3af8b910ab337861a84b9b9867e6ccbd7c5cb64a29b26f060a7d722bebf73b388a94a598b2accdf5f060a7d725359773ab9dca68a2678a90cf9c88b23abc5362a9f5c83ad5ca6cfc586be88cf42a965afcac678ea30b572a9dd673730a296564dd5f9991d2bf4d9082cabdb21b2951076d1729bd0c88945659213646cd16cb5f9f805b613191c4bcf6cb07f1b2cf456a253d65afae454ebeb6ac6e6a7)
(k 8 13 0xb906fb2ab42655e179c4ce5720b2d9d72950c2d86cf45474107675c812a671e6ceb9b08b9514834de873556b3c4399e0538cebecb2ec5d865d7c3bcdd5ecf56a9429e6a13b9caec4e55ecb5290d21a21b3537b2c2550d9aaed5a4754115a2ce95a0d7c26cadc49439c941312a98cfa0d9d43b0cd5731510e254aea144d95fa7af8871378357ee62e54917295099a7f439b84f06730d4ebeada685ce1a5b14f8691c636be26c1aaa695b9ddc2e70d2390d2d90d31a295b25ce1ab915f6cab4ce63469f1ac9d7c5145cb661a3655b733bd9c3661a2c7a1484a4ac2d956cde6a0b952a1c658a526ab923e1c2a54a29a6266b515c96756dcc26ca4e346055b3fa19611d4cf9acde3ac1)))
(br 98
(br 77
(k 5 8 0x1ab33c4c6229489f274a5a6ccc57e6664f0e8719e534cf2f8730e60feb91024fc46677323906c7)
(br 86
(k 5 7 0x832d258c936784094abb2bcdc2ed06c702f99ec74186397cb1b3cde87)
(br 149
(k 8 11 0xb6cf27c4f899b1660d344f97667de51e27e67a0c3b37099419655354f01b5074dd78bb9fd9d3e14c6b0a641b3cc39074f43b1caf8471b4b9b3cd629f1b69c9fa66b9cdcf6254528f67f21c164f621d9e1d14d5cd3f3d88567994b633c47a946783f9b8cf14b4db98a6dcc2969b8d0d33faf9ec6628a7b0f73f08887ec62db3c5d46a63a6a0b418c72c4409b45895f9f881a69ec4096938a9aa50b942b3ca6a7)
(k 8 12 0x9f3fb1c498cf43d9c4fcdc358a5498992e4a5438c721c8ecb12624d0e5f0da46d9e4dcf6214872d67f2d8679ac5d9964f9ec660bea949a9c5d8a506ca94fe9314d288ea29a511d6ce9f6383d99f6709fbc84fae622c113e2a76763a950e083369d458cc45a4e2a6a945354b5110a4e84720cda81058a14b654e36cf5394c88a5231ca2a9d9e05a31ecacf11b67e3466e229d843c459f3f10e0cd4e47c388710e6b0c74397ca714e3303da9c6a47b98c3b2ca28472d65b5282de1c54d159ea7af84997c5d96367911625356ccae2eccf23a3c2d8d6222a6d14f61ac516c6999ec6658c549ed26a79b97302de1d9e3053e8719e33cb6126cf0938dd4c41e0f0e223831722e5034d236cfb9b1c0dab930eb9cfc36a9502153bae1c0b25b42e4c30f215250b1b67a9ca74f))))
(k 7 12 0x556782a99f354c8c712641b3c9b52ab461869252450ba4292922a6e2229eb9c452a53cc49fc9b0ee61949979879ccd54a13534ca4639379a82ee613bd7c4ccc3374da955ac10b3589335284ac44a5a88a7ca452a0c6f027c815ca55458888531d4b510b1598a553d7cfe31c1968b2907b30431ececf32c4552cd))))
(br 155
(br 80
(k 8 13 0x13511a514a54da421454694a2965216946d16229b99b042669b9c857e669b13dbacd6422632108f4e95f3361886933afa34a6a1a5550d90890ded2606b29a5f0f95e4799a6c236433560b544e61a2caa54453da8845d331ab21afcf415f1799888d7e7f452be5ee2e13f5995e4f276669cd351a2344fd3388a549c8654ad3420440cfc3291a6fa0a234554b346698d33b7530545569312b3510cfc38abd9467a6375b89e4c18686095fa089b2b66345111a4a8250529b48afab40f64725f2eb9a6e630d19aa28a2a6ea223c214653da9c0967b238814ba6d3b4d998222afe353a149889959a2c68326d7b1655ce835f50d5756d1426d3a33b7556cd41454dae74199860e3413f69b9abf4195d367ec5)
(br 98
(k 8 12 0x9db049ad4428b3b60aa37b13b67e1c10d516ca93364eaa8dd4477062cd27570c1c6a426c963a29634463a1b3352b22b5b31d15d9a8d90d649d5c6cc463bbf3a94d2e335a891112b2a6234d0cfa48cf1e48b99ea9498cf2a6226cc759b3f1826883ecec68a64a8a77494281754f73132d1132ad4982b926a508d9a8a2d8e3aa76cc542837511d9fc454e11b492e62ceae9336430acd32a1a8ec47aa282444498eb649894a10a364a23647e9ba2d44498a9889b2cd4e859d5c5990d28246d154e931718e97553b6460a1a5663a3045663b3f53569a2c45a333)
(br 102
(k 7 10 0x4cd151559f856b3e2b1d166528b388d441642db3c8927e516beb1538516a34d2d35f29a3468624d33afc5c688d123a6929a89b49b9445439c9d5668d15a3e8b12b51e1d5662867508fc394b210a192aa7679433acfe3a624378b37b07545d2645d5f3f22e0d6af444eb33a682677f4fd6922acc4fd4d468888b258a9c35a76b3b49d42bc4327eb153b3e8aa9)
(k 8 13 0xa513b8a89fa2a9b287458eab4c31333a88d26c8ea2411b4d476ae9d8a9512544da562649f44a361a0cf4da6aa52340d6756793549857cb8a94d4bdd0f0628aa91316ccd6421b2abd0e671d29a36419e8da4d0e3a2c34511ad99ac555ac10fa1d4a2a75662b455d5e6c9d48ba18a928a6caaf439983aacc2c6f2a590826d827d2c612667cd46ca6d8215a254ee7126d63431623a9354c8b11d49956ace2a2ca750ee1d536ad11a50d51998ad678be29452b3d36c11351c5261333ad5c3ac453a127454456546ace1ad1))))
(k 8 13 0x4ba76a215a4cdd45cc9b4ed467e1735c92e9d868d92a298929a695431cafc5cda57d173d84daa4814ba7415375b684ad02a9a68d905f0faa55a13634aa48d1b22b42788e9b54a053b3f29e0cf2ddcc42a9e83958b12152e33c33e7ea715a97c38532534f29b2b106ad63c6e8ac51439e93511a399133d9988d2eb359f933056b666ac709d26aad6cb168a2da9b21b434d672d51459d97325c4b98e932e6a7a68a75d4428c563d36562cea7d3422e53ef74554ca431ea32b9c8536f68d177a68a9a2a5c5269a5358a2928d42945588c511a8518a25ac70e536eea719e294b94a451502a9a6b1e3615a556a2256b33f95162c3412eb9d462e4ad710a5a8c5ebf3d173af8514a52e31529638316fe972235f8bd1418ea5256814b854c4557af80de89579728d172c514546902a9b9d3666cd)))))))
(br 112
(br 134
(br 153
(k 8 11 0xc11829f2c63153e56acc5693e1b224c9d52b053626a9358c9f1124cab566524c12f43153eb313211234b3ed26cab52f7719227497064a74d9609dd5a12e554ee9103ba05124cab567570bb9dd5a0eead4b85a5265dd4ac52e4316eec14f8968c537ab45f467af94ac12ae1d50f6acceb94d82fe9358eee91025d8b1126eee9f1653ba8213a60da5124ca52ad59cdc25f49536de27555536be0f25c53b5b286a6dbc2355a275935fcb9831a313a9bb8d7c42834a16d3639b8933149f1b246849b34bd4bab4364f2524cd4eb26eea7)
(k 8 12 0x12f09ba493798b645456b9bb3c545874392e59d3e304b793e670c156e9a979785c8bda8a7467b6427d0a4db066f29055d8b51a083b89122d4f7555c636b62ea45a9eef879e8bbaaf412a245cf69e2d365053d66ca948b5a9ccf8712e21462a5caa21f654a4f3750aaa1e8594b0413ec5b8a1e1cc5994f7baad466f2106299ed914a7f539371b462d5c7f598cd2f433d36b904db3d723349d599d6aa2ccc10b7d4d3739b2618236da47fb1b153e1631694850ab9b2b3c1656698a69b4ab33d050d9e9d304596c66db4a43292ca2f4c54b9822c7552c74f50c594e6b1d4d9ed9568bd097a78939bb045c996d9033a6c9ba7d82294ad14a9b4bb1426ece1376b9bb3e1f2d))
(br 144
(br 146
(k 7 11 0x89141bda6ea25dd35adb144b6ee4e70ecf022d4f89116c9bbaaf3d056d6c64a9f0eabcec4b85aa1c4f95a976288f08f56a5d9e2bf9332f532aab8b1427cad62d6c62913510cb3084bab6e2334b50caa964a733d53cfc4fd5a69d732aa4d72f5b27aaa8c92b67e312c9cbd7d4e27ead035d6d7153b26ee0eead15a6489762a6eaf33)
(br 150
(k 7 12 0x1328ca5cc1193a784fcb36d27b531b2438d90c319182594bd3eea29f194c69a4f439cdc9baae6f29a5b531ab994678c5b29539e96d99a5ee2ad2ae03fa5d8a25d7767e4e9e4f6a614eb93344654ebd1334a553ba84b94f3f14f4f70f3788aaec53a8bba6ec54f9291993ad4cc9dacbbd355756d54a9864d8a97a78293ab94dae6e136c514a5956f4db66af0f)
(k 8 11 0x29c5955acf0ad22205a912b526b34b93f53b1426ea999f0ea882b5673725c5dccba685ab2622a79f97105296a4353b244a566162970b19fa2d4f555e93b14f111b2466e229f931d6aa57ca9e1d774dccf752826484cd049bc46ab5129a29c6cad5922a7751b311536aa222910bda6a2297b8cfd8b3d15a539334e4b1688b943c1a35dc3ce40cea6ad6782733f53c64d11160a7adce67ead668b109758acc419532e37556a9d7a2a29fd54a997127e97bbd349daa617a9719e4385ed552f873c93710eb8a5ea37f282232910b8cdccf7f4f9193644bdc4364ea29d379d99d5a29e972e33787dd58b35)))
(br 140
(k 8 12 0x19e9492f6ccd456c2876567cd56a276cf16f56c9ee1e5ea70b329d9f6766ce46296a5eade0d9cba5c0f6b5628b124435ab5b2a7066d555d0e6cf5ac96b6033a4569668cf5a9b29726a0ad5ea2db24bc22e5e25e6acd4887b0bdaa87ba6abe5566a650c9d7f1231b6f5ce5e0d92f6ab9358eee495aa9e7b3f15a5550f629434ec4b93953cfd6a29f3b0774d94e29d2f2f6c9310557274326aaad3d6acf0c9d9e9a2ab8729b679d85de6a97a796733cb1963bba5e86c5b28bd12ec50ad6299b69032d555a1934bab58ad914eac8539c4b1aead67a43ca78c396fb3da4d9aa89787b14a784bd3e6a29e9dd550fb3ad4a784bd3e6a214750cf4d94f93b3ab6532d)
(k 8 12 0xbd62d5418b554b8a8b142f4c564b643e8c9aaad54f3d19e17564cf57b3117364825592b567864ad58b250a75c9296893d66ce45dd226482752a7b0c95754eb51379cacc64af44899a27c2d46ca754ec99f8c90c9baa44cd366e2c59e862a7c56e5e27f2ea712e5e98a29ec612ec54fdde6a314173a8ad43d91acd53b264b3309eddd2e9b85ad454f6793d18b4f0c5ab83b5acdd662f4a78b35c67a64d36c50cf26ca72e56a2d459b04d9629d6aa2ce399372d8599a4c12ce7fb185ca74c1b8b153e18d4d5315cad6732d))))
(br 134
(br 104
(br 135
(br 77
(k 8 14 0x252b9ad65f0b2accb9ba8c1b5b3c659516c8b7c0cd9978d5a5e62c0cd9a99519b99c4ccea504a0cbd538a826583356c8d91b250ccd9e36414181d6ccf92860b3e6b532825062a54db32fb3897ca42837b97c5429eb594b66ae4a4bd8b92b6eab5b3e6e770cf19e5fa987f1836f1b294d6e9e142c11fd6f0d5d6ccf9287f33e6b534aece1fcb4929add3eae872a6b8867d4c59941af99f333b95f0afcce066327a5466675a796b57c94973283032a2d9afccc2cee2506532f0c5b28c5818ad11ab56cd3f2e505290c156b3e6e4a44e9dc4a69f5b14f569666b0c5599295a92931475529feae97)
(k 8 12 0x2b6bb27219d59a0b3c2d672d9097678cba5c8a8cfbb894af52eb33fd7c4a44c8bb4117a794e8975286597ab30eea527c475b2975a84f9677713e5dd9c4548aaccee4a450652b32ee9f572662ce9e1dd4f0fb33bb88aa52b3aba5cfe5651d0cf333645666e1b2b54bb3c5666e2148343aed1b510a9c553e27c5966667acc4553f673b85f53c54d77674385fd969d364c18d9b189d4f95c516c63b945bab3c4e88d5085ea74a891aa1239459784c91aa111619e2f91d06bd04741b66eabb9b84cc7f5e9654eacc1ec39b656a54c4748dbfcdc835eb3d2f3513741823cdc7f0bd182d95693a875d894897ba929a88439ad82a14f8d51775730a41af420652ab8892de99a65295ea5d66c5))
(br 155
(br 75
(k 8 12 0x18a2042b4f2bd8aacc628ee57894ce4a193538848d5d8b1559a4c2d5b228b7b2b25ecb2daf0b87909536ac163a1b255e4d4c55ee042f6c656993658a91529a2c74394ad446af4246e24559244529b1b1606a717b4da86366a219226c7556decb28b8a8a839ad8e2a23a5b1cc2a28d3b888945377b90b3c0b32cb71bfaaf294285396cb2acc6cefe63485579a32bf8d17b77538488b2ca6d363069b2dfd6663a18538cc90a727517c4e6ee4ad0b514688e8f64468a81a9c2a25b4f8852668a2144fc4582b362857929baab4326beb516957ecc536e6145bd5d6d6142c9afd140f74d0eaab9435f64c0c3255e5991d10a529ed8b711022b54a46b053733)
(br 100
(k 7 10 0x4cd5f13994881a9e664a42ef035389122d5e638ad0c48450e25064f911115418f70353b149490362a2a1115aa43290594a77b6594d0a6b8d4e071553822b7b4ed15216788aad414e7b5add43b9031dcea50a74a6877ab88913acf09d5f4179d4ce7bafabe669b)
(k 8 13 0x11d18b3d1372917355eff510abca40ea88a4e537b4da86365891b2c1141c39838126357a8ce49e84da4c9cac6a794c0cab8b1a9e065a4a8d8e6a25351151b1cd4e2093ab95740e5281629291b22ae4d4c54a55d4d6ace53715282bb8a090a7715e538599dc578d281a9d2663a185ced26ca14539113a8be5344e69abda8ddd1a222b306988a06a7628b5911a6cac313034469a206a594ce4aeaae6a69b1d4dccc0bb90d441549d306ee42ccd1a1299c9dc4e6f6cf15e535512f8a78964fce4af8a72b2385055b710bdd37226249fb6ce4ef334d8b1a9c24c55a88f24a5832113e0c11ba4c9b2f87b53ccd8aa1)))
(br 160
(br 90
(k 8 12 0x17f4f48ed44bf982a8d3c29f0f2b0b3abd1167957336c388dc0b3ea232ca8a875794ce446925a19639e806b71b97afd8ed255e734394c0c9a925a68c5678ad326be18b29978afa9d6732caf83ba5ca7bb89b24a8712541a9ecf0309794abf57a1c5433d570932566491d3717b98a70ccbf834a4cee538499dca719ab426e2f2b14e27536c9af97f256569935f046a269a126528c9349dd9f771733b8649debe44488aceff1715fcb84f96c5698efe4d85f653431935f3bd5d2f33)
(k 7 12 0xad1824f9764d4cd515320915298b51948ab8c12be2f7322e2344d98b31488275367756d7c6088bcacad4d89d132c162a5ed33304bb058a3155a5d89761e5721092a759e0a567cd467c96a226a97998cd136a594ce46288bccd3a1332449dbda6c998a594d0e7226cc59089d14e4eab42be4a99d7c5289b4e899c0c40cc7635698d26d5f433162ac9))
(k 7 14 0x20733142bb2720b597ce6520f24c597538a8b7a5ea689da7a5e662742732f9494d54e2ab5b6a6c2668add53640c97957b2c56521154a499dde0775253639cd0c09b4bad5218884da5c244ce3ca9e06c50af4a51100f7114dddcd598a5292dd66613646b121368d5953b330af1973da753731a284dd0c5e859f369b57cc62a256a71338a8af67911266c3abd4e9b10612f032853619c7953b16435f))))
(br 108
(br 98
(k 8 12 0xc322a2352e4844ceeb315aa6c25d31999435f5678aa9c94a6214e56cc62a15a9729e67690b8a5ed2608246c6a7306522b4a2aeac99888ea9cbaaa331142c19089b16a671365694e5b48ea76ee9712b2fb1d4db042a2892ecde52551bb95f1937147537319996319aad252b5129b3931beb262b3719a2229b1375964820d655a0c988a6c2229b6491133656a715950ab6d215a26d02c98a823573112b456942bb60971142bb0bd356d654e232b14e4b84ec44adc6853ab434cf6ee2ecde25cb50d23ca9d36c998cb44567a09b97c54adcf460d3e5211d5aa5c8e899091b9a34a789795dfe6ac1a896917756d5a9709156c5425f7346a524a63ac1a484ddc456d9494831f2ebbdd6b6abcf44766ebaaae2b44ddd44cb065f4918230d32b5aae4d529bad46630f)
(br 86
(br 154
(k 7 12 0x14260ce411b4917b312d62b370bd3342574546b3ca280d54e692357a97153ac8cd4b9c6c23342b2755c4aa2bd1acf508d09729ca35832d0f25262a0ea46879c0b3d422eec725ea9c54ac9324ad1acfb088d2c259edf5353d290795e91b4960897d26630f)
(k 8 13 0xb0cb45a94927a9bd159235499b26fa21e96af45fe8ac9b2c8496a569bd649983b90e6f29e1d4a79794f99a5c9ca675564863cc498a6697b244bede99c74b3ab6a4a66a7ca61e2d44559e97b244e6671d1316481d756c929c9397a3a55cd3299b8cf17d594d32935498b12050d8499d5cea97b292d2425c663156a8b0cb43e84b43a973ac84baaaeb594599cc4d25845865b590614b8af678a2e25832146b26be9b0146636922e25333177bace4ea2ee632529b5a845dd62a11ac1139ac9c6aa97193356621364bcc6675f6492913364cc45ea52330e22859e22c08bb7a6d935f98a0c64c63c684de36524c460a357a979688e97a47592c10afcceee40cafaef33218afaf4b523ac92ccc464835b252e0932a97ba32c8b2c544994f33bb8bd429c46088ecce72aca34969394b652263654a62a57c33929474ee5599a6e6f43))
(br 92
(k 8 13 0x1d4c133c4d4a290a2a2aa292a7de7833526a5ddcd822e260cd460b55432d143286a7cd672131afc448898335959112a3355d84d6564dce44d557579393051511a57cf7570ad9eceb774d9dc4d6fea79114a51dab853e7335b3a1c33cd53d9115451a20d5f40a9eaa2ec33ca610c31b3ceeaf11523a41b3d1aa71339586794827269338546666746b049cc57069b9bad423a18e61af461c74e22671d46d442a37598831d0e8d60cd53a0e35135460814d1abb67cd5422623cdd48d214b526242aaa5ad444c4ea1ec8722a989d56b290b594833ea3754e4ea0ee4cd0ec1179a8a72cf46cd5370f)
(k 7 12 0x4aea28d4a421d1ac929c1d40ab350cf3ad66724d40eaa19ab3e568d9685393967a6c5843ace461ea69bc859e485438aa3592af0326ae774d89b3f93926f0f4986910e4db254e12baf8649dc679ba6c2ae774ddbc43d367f13787a4d8243c29e860a798d6536c926ea1ca460a1f358a88d4d44e51a9a87795a876725aa1c5c3b88d37cdcafacea183191a779ba4c4d70e4aebe23a546c6779ba9d9eb5))))
(br 102
(br 98
(k 7 12 0x2cc4ca84449329712b67896a7d6a0cebaa5a0cb3790250da48e9f878b32844566e55e1e96a5d83290b39691d5a84a6565949f2ad04115325dd4b2d50894cdc25a8594889266829760c844cd724ad334c8c113e5a65733508cf094a7d82a10c3caea24a5824a49999a5e6e544971375092e4f46541d8c182a119eb54c8b55ccae5b11)
(k 8 13 0x2569ca862260acc5059e33ca75aae4948ad60853a0c29ccfa0d7ca086799cc114e2bd2e37d075e1578a8a716acf9689799d041168261ca6bead6488ead4568cf50b04282a78a899d0457ce59e4cccf19f15063d062b490af679418ace55ac938d0c5390f2b62a13a4ca859e14255949290eeb333c5e92619f154a55a9715a949294e99ea1608a733c4ae669c8aaa14dc95a5216ab967cb62335034a532d0949294fcb5431112927d420bdaf93e9787b056633c29d06608b367cb45cd3e20d5f53ad45984553f679ac3d727f))
(k 8 13 0x2be661375794f212064c6be57d4e9b08b4b49babeaf9890315f9695ea7a0d0e2ac912d4ce2226e235773310f9bc5582b30c92eb8764e422d44850a2cd315ad7e5a4dc324989a65a4c46055e96c844c55b95993115ad7e662232d43d762629c931968abacf430929953415ea756d7e82b51664c4bb9ac3c4dd5e539030a7a0a4254f375f4d896838e5448d7d5f31224488a0ad65a32f5f0873757a9e86c98aae421495c85722ec57e832b6085353e26e9f13f6da0ccc6392b4cd823066f2126253c505329f60cb5424cc97a2b574b4968c760cc4294c14c9375cc861e2628acb4818a119c7990a4592c5))))
(br 108
(br 140
(br 98
(br 83
(br 138
(k 6 10 0x4a541c89295ad8c9111a028d051a472d50a12123a35aabb1aa4f57a0a198d67af890e36774146ab44685f4b89e974ad5a922c9)
(k 8 14 0x1210812366e091b1cd6ee2a33d0fb7590841c44669118e8bd41dde5a970c9ba86add6421655ea3aad2cad513baac465a4ad7320c21cbd9ad7e3731122438f222247175062f48719221d765d46485a88f5546c44b78704284cd631881444632f65dcecbd19846cecbd26a4750a872ddcc20463b897b372f88d20c444b657d0629eaac46f32d066a0e224397a08e8322241d542b8b543aed1b350b8a0e6a324bdbb8c4c44b18c0c46ab3546a5f3d3685d8ba88cd49ae9c2f647c385111d11b984753521e9f1141dc42ee6a4d49eb2423466508bad5ba8215066497464b2c9a8833190eb588d7cf627b1d0bd6897310d7bc3cbc46a6a4f593750a7c75a260c3ecac8e99c1ed773eb2491c380f640c76e2511226323abd41c452f3f))
(br 77
(k 8 13 0xa28325ac90831e65a1fd6f60e3a10c87851c39ad1ab910f9a83aa36ba3073f8e8c127f1196ad44c5924bd7f10635498a0c54c146ab4378a917c43c185ca3456a3a9da4c22a60ab51a1a47523a57d515a95a8d218b5182ad49e0ccf370569a4839f87f2b643c981bd5a8ecfd0fbd88788f3b10f3695a3f841e0c41a1f5b21e4c43d824d6b69d8ad4d67f7bc3a1c474ea3251d4688ec455226a8ea355a1d44695256e1eb617788aa48e8350fb87648c1cdc8eb443a9412ff359de1d1aad35875103873fa5c2451a21c8ea055223a810679d90e8d5c8d510f26a979d860ab64343a355ac7)
(k 8 12 0x12d9da6e27e678b88543aec3246a2b6c927f1dc389341a5c27ec6b042ed82b99a82ee6a2ecc7c6b068a66941324d59e85c91a94993753542ed1a5ca526ab065aa111156d1224c23a890be8741b1c45e3a1266746d06c325e356ea13d42a3cb529e57e7aad91da8a0e22bb9f93d1d4c917425abbaf89ecfeb71125a27abbafab6d59895130e5d30ebaa2213f8896d06c34baa48b83716a2451a679b85fcae831226b057318912762ff452fe1cd68d04c52141d6c862debf85f9fa9e832b841c6c4eefe25e9e270914191d4bd1458d1b4192ea935a1d8e17f48af42f62a8d11a1828a88d33dfe6e8ba3c418694683719c8aa7ebfa3c6aa5e9e867bf97e6e2357f8ba4c0de8f6a91a08d8a98787ceefe43c838da1d76ad)))
(br 101
(k 8 13 0x11b353249b93b64831eab3b26ecf46ac44699228a5f588c90a19aa34b167850e6a8d252b96082df55b888bb2ac6622633727e94acac91559f955678a1b3eca8d8e89dd549dc3c2ab3b4389da3487639bc51464a529a9d68632663378aab44b4ea57c6f43d261cc7726c284de50cbdcc4ee474bdac7432f6d5cc4ce939b850b3c9c93f50e3a938b86f03dcd543874380cfbc9651b8711a98cac46ab49da222b66a61d390b1aa9436d143456789cc46632d162569630872dd55931515d67a7e4fc0b6879fefcbe0cf21cb73fa8c754eb52a224c11d47dcc479beba476a22b6bf1726a22e8d2be939e85ac7513370f60a35f4ed6257c36ced1aa79f8aacec9d91b4128650ec628675b0cd4525439bca62acd)
(br 92
(br 138
(k 8 13 0x2545dab49a93956a6c5e84aaec915792d4d94e1615255d9a85897aa7067589aa9b0ddec9d8538cebe25e9dd9cde163490c6a6d625ed0e6f652255a790874dd762cabd6386aab536204336bb58ebed51634e4d258d356a81984e4d26d2be4345d0ecabd53a0c6a8ad2c36750e6a357222bb4950c2b56355b286726a3509ba3d76af13587a6caa976a723856d944ee92d5137af890ab6774144859eaabd0c3d957a2b7876acecad80cf879dd26ce20e8735033853b370b87021ccfadc3d6e761abb3cfd430510b5e370e679da875567d06728d0ee5d860a35354a86a8d44b48db391d360ad43b54968fa811439a881a0a354eb5)
(br 106
(k 7 12 0x55441a1d17292aa8c13589cb04eeaf09ccbd3faa9773b90e9b15f5566210e469425b0369135faa9318e86d1ee6a839fa9c25b4323696d5663650aacfebe1762e35f8b97116341d7d4f3f3d814f5588cfd3144cf411c9b9daee19b57d8720ccf3f10e4eccf39b393906351abb239410ce32d7d073f539214e417787438bb8b85d91c21cda334f68353cfe6a4fd3927e9ca241719a8bbafa9d179f9ee7b5b)
(k 8 12 0x3dc449fa828d139aaac4678aaacacf468c9b1ca908b156aa2250aa741af44c44f6627b348ea19ea70aece6b6a1833d9c3d99ea7aa91d1a22c57841d554e8d09ea0cafa535b539ec2aa9ca354e13f3cac441a7a8d47b3d9a11aaf08d41a9c5571aae8912bc41a9cdb310909e6ca053479e56215aa71628f0c6af46b3d7b350a727a94a3d9e33c4e5828d4a49883ca3c9b67ac55a235290b2d467226cb394e47aa88d254fa5755598c456a107350a33112a15a7947856d951acf5ecb429e7e5553567853d3d5d08353d5489111aacc43aaaa29caf9ab3d7a13faea9e750a0a0e9f5529e29eaaa86cf10f46b04aecc6df35286525439c8a1cc65b65568a919e22450da2cf46859d5167d3c59e6b3f43a9c08753cfc8e98a6d6b1d)))
(k 8 12 0x286509412c55e97162578b517c5acc4468834a9395ab3c2b52a5a90a975ecf44e54e4fcbb1630f9e931262978d2755682d07ba2867ab45a29cbb5948f6715a2b45b43468579ec2356a5883ace55e97668adce453cfc5789ccfd4e6b08d5398227f3912ab167d9c4e52e2b45ed2f3967d0c4fe226095b5756556cc57b350b157826e774babc4e66aa2a9d7a27f5d53c4e59e98d9498a72175a7abb6f9fcd429f439fd155a58d4f26ea7c3ca194f13743bb95198ce4576f2a8843a9dd71b82bd7a2cea75759f79c48bd12e25ccf53ddc2ccd6df3f5ac7450d6a33434a5ead9a820c9734ab4a0a8a069c6ab686b594836a5ccd0935d8cd9cad44d8539653ea6cf24c44dd0d2ead58856a5c15a8b24e6ebb137678ee5a81d72ead12f569dd2eaf07725d5a2866941a9d7b15))))
(br 138
(br 98
(br 90
(k 7 12 0x2b4265768326c4d97c2355a0d293276952657617268ca48e95a6493331056dedab49ab7414d84caec2f6bb2f8ad65a4c6ad264750f99a6e6e6715a43cb387b506fe5f5d85061e10e777f13bbfa876708d1a2695690f4c90f60d5d3687252325321fd06485411833313148486c94da5ca0b4e0ad46d044c6cec9af88d2b49088d56b26762aba756652a7)
(k 8 12 0x4753d23a306669b26646ab4b895a2b5292f72223832a531d2c60f38d9d99aad2ea9c60e3a26cadac99132e82294a0ab414a9b8e91c3053626d5a734bcb423a8126a304cb226828d5c86aaea52583210d59ed0429941164d54483047a8718d5cd82674d9e42268215c679ba0c9e933638b993323b0536975288d1044788f060ded1f572b97f14147d4d6711f5743aec4ce6e2352e23a0dded0e9b0a0dfc5f46936418979cc46b052ec756c3c11e4bb0c19d060ce289216ae350ebb11a4ba6d4a0c3c84f214998a427933831941c89e45291a734ba6d5a0a62cdcc4874e237233d10620d5a2b4be4da5c174cb12e439655a234492642cab536792ee354994da454ec9))
(br 104
(k 7 11 0x11d4a46089cdf4795e98c5ee6217b635ee8638cd44e41f63ac1528a531a9fac41d59f3156a6c20e52069b2a5f29262596531d318ad474719a93927294c75360b2a505d53a725695d4de3b430bbaf93912f1da19fc4a63a9ba0ad44dc9710659d0ebb9a89892ea52921166f28279b389aa2c2c70b4117b57e827998ab43f8b13c8a560ad5370f)
(br 92
(k 8 12 0x52433ef34127221d6310e5e953c3ce6cf611615dacb5f11d32e8217b61282834de734314e0830a2a7aad051a12aaf15f2366e474b60e2870cf40a3506a7a19431315da9495011ecf41439394f5672834346a9e6a50d310585434190e5a9bce421d2998c740974146836a42470f2304ee4a51d339654b554dad4a0aea50434963295689d99c9d99f41468cf16faa9e43786721c313cab43c982b58e89d8b596a668d0a0cccee2ceabd050e9baf8a4ac2d7cdc2d5377926f31067d266e1765e99f39a9d9e6b0f)
(k 8 12 0x14130452859586dab19ca542c53537a6ead0c14d91a254293372352b35588750ee1ae6e1e66335137b389a9d51a9313b33867cdcee9b56c3c2c52a183672924de4355568a4a3433ca714e59aa8cf116a798ab405996b04a7116b14a858d24a48b3550876793753cc55b6d4d8a704db044dac4a74a8a718d57a2c5d4eeaba6d5b37a1b249e8c1145aac855a1f427e60a4ca756d5426e936089326ea79fcc49e9552527d56833d9d9b2af7343c53cde636d4d859c49cdd5a4de1f319a931141253615689da9c4ecc69398cde86b5))))
(br 100
(k 8 13 0x4c42be67a627d01f4f75f33d3153a565ab5099a5c11298df425c679fcf410d339fa632d4a92d1459f87dadcf6429b5a8379ac9fa624bb0c0b32d4f67e07da2e4496a3a1f67a594b93d2669d27b3f2de65e672d98a6d524843390e952562a33f2af319eaa5760ce5ce673d04eaa5362cd1415357cdb7913a2e9667a25b4f15f1a4f606773177372fcf6ee095af92d4f55225a99d7d3a7b4dcfc1934ae5b5f6348627f3dbb8452549995f9f9530f75f96aa5373103da767d20824aee7b4da5d4ec5)
(br 90
(k 8 13 0x33e572d0cf5891214f3f474fb3d0934d853caebe27f552566b3125a029e9f3f9acb67210ea733e3a234cf4743d99e4acbbafaa32d3e80eb2b96d7c9fcd6624744fd214d8c9a6e5b5f08729c819fa4226ccf96d448d89d2549b9f81fd5b4dd9c5d99f372ce43857d3b36cfd1aa723cd6aab926a476f24ac5759f1d9889aa9c8e9f5319bb444cc61d33adcf656514a8a4298cf5760a9a797cb1aafbf8e8bb5142bf2b9fcf45e4eb1d9b87b51497131183374d8cba6d2e1024684699ca35f08d33ced4f2b262c1c749589513b4690ea7bc98d9e95f98aee5a24c5d9265f041a658620cad887935ecb7cb5362ec939b99c12b875d820c873f107574da1c0fe5b41890a255b1fd3697018c933f3693f21ce223407b33cfd1b35047468f67128857d779fcb51d40a9eaac5)
(k 7 14 0xbda7c767f3523b311061699f97c40a6d5211a4fe9e9127f2b081b897b1d53b142c33509b3352b5f2aa09c996f208ed4de6ab355e8a723c14e4aaed399ade44d965afd55aa6d5c829cdac726a256b936a741729d9b54ebb62826daab913523a9b5cb158214f0b298a6e3a0eb6553e56a9081196e25e831d94a79649892e560ca7d1029b41a9d2f2d)))))
(br 106
(br 138
(br 104
(k 8 15 0x934c49cd0cbf9c4bc91d989833134d9ca6c2266226eb988f672ce9a4e6769a9311061266f4d4ee864945cab424cfebbafd0426d3f4389b27e5a65e6713e77b389f15c9329abb9b84703a97d6619c2c737a28b3af98d5a5da4c19cbf9a5261e4759ca6c43a76277372ce59cfb73a6a7d6a5dc2ee7e26cce0bc4f9fc46d6a933bd9c2c64f936b5498995dcdc2d4adb2885a48692c69cae57aa741c64106bd1325f9b89daae992750e157275766f0c14c9314d53a77598a0a32854ed3f0f0bba9e822cf5f4dc51692a731857aec9d93d5da7c2d42da6d58a2e7615b8d16536a2c9957a9e3213ebb276a7628c507557ccc2bf7d1d66620c97906af8832635f17d6c6bb399c1674eab4b58184742a1c5696a56c4357821924b55882c93b98d6c434e8af95a9d244d6770913b822e6e779d89d2d414ebe9157a9d36c9)
(br 92
(br 140
(k 8 13 0x12f15a57c834d8834fd0c11f3b4c88f0bb47cfd5e4da1c358a6a7e9d96caf4f94d0adadcfc4e48f3b4d810773a6cbcbd96b3f18d4fa72c385b0b633478c6a7ca73b5d8b084ecb67f9aa7c358fe9b06d20e7e11a6b9daed0e4ec09b56d7d0f0dd6c3490f9c9ac20d3e7f3bd9c2c677598774d94d4f84fd7ba6a7c16160d353f832b857a644c97ba6a7c4869213587b069b83121a49691029ac3c1dd3f7ba6eacd62769fd7c19cc6cfd7b40a6b4d08fc684f96ca25a5214cd2577371215d812682bbc3859c8f87283379c8c6aec59d8c534b69bce56a22cb525a4282d67f2dcdaec2867f2d6c2216836307f5ece506162a0ace2c6f66d28698ad49dc8592a7)
(k 8 13 0x2e69f2829ace440a6a15d8ed0e6250cafa6b210e24dcc66e26cbb17626d0e164afd5c4d93b4fd9cee7f286a6a76afa9e82b5262277214684f9fc263379daee6a137b98679ec8441cc58b0f05d824b879de354f850a7c691349a08538628f908a49e48b1123594f411493594f370b12c902a4a424b456dfe635f4d8c2a0419a894895f58d244766e4f6be2d65b3127611a9f26d124ec97cb4af85310e6eaf53d068631aa740c14f8d1a6760da9f4f65abb0bb4c9214da158ac9))
(k 8 11 0x932b644926b5276448d60af2cad477499634b4af071b3abe475dcdc4857641a9caf8526f623aee6e28b1926e8c8f27787ac42655f2a70f13187d5cee2729094d8783ba4d6a43c44a7cbb46c666ec11313061e4dc4fe428d0929090a30a0c5d9e43cac413ebb46b06322b4529629b20640d224ed0a9f0a4a77313483117ba48b12dced22a714e4e8d1b1aa70a7c696e7629d3d4665a13b1865121d1e9f42aed92c5)))
(br 98
(k 8 12 0x5d97924b659f8a714eb34284fde582b90a75da5a2e6c6cfd822c73f4dd2d09fcf68a514a2a636596aa507192428d9336092b305454ea7a27aa93063213f33266aaac6244b8aa6433d9b853ae46185aa92744197c1452b54cc46396d4fb065aa126628a909eeb647456eaa8e95f17e7b2113630c474f69b5489d13a855d8a9244274b3730d14e9231b1223dac44e9229b53d144f55229ca95d84ede42fcf565b991761cb67e0afcf5521766f1930f73353a6d3b450951b53a14eabccc36a7c438b8d14bf6554cb662c9)
(k 8 13 0x22eb309aa9d735514568b24166a98b859ad54e306fa167455e853e1e73190af2754244826ab53e890a9d43370a117d6b199f851592a92be8cad6622d457d6aa719216b311925acfd760326e73fafc8450a322c6aacfebeb5539ec9ca2572176b925a8d8a90a754a0e8b1919a42854d1435a37215384de735726f454ea8413b175d9350429d4bd9fc644ad63418b95dd7d4eb559cf46485e4da8f2f2c12d4c95d92d4dc5e65b3527e9884ae632d1a85a9422d6632d324d35f538c128b3708baa55f988a14c66eb5112bc8516be9d09ed7cf627b5f43aa662c9688275771722ea122e0b95dc5cde1d4a0c5c2e45ca9d1abbafcb429d5211cb6a7a95aa5421434516d0a75cd7e572d46cdd6733)))
(br 140
(k 7 15 0x5dacc0fecf9ace467a52c10b32bb359f8958bd9ccd456449810f973aa5d067d9facb1d67a521638ecfc8d8bbd8e7f5d23a5096698d143a943399ead45163a9c82d672a123aa29635a9638d95b51421ad672b353860a9b1b94b344f537b189a94fa2ca4106b3b19634bcf63628b1d2820974fb343e99ab59a82d54f8d3241078925d739ad8e8b5b0a6c745dec7755a8c4d7d632b31da2cf67ec5)
(br 155
(k 8 12 0x2744d56b1d0c9a288eb3458d1dc897d98d167e4746467f4590b149aca454859a7d8a166a929ab888507b2fa85762341ed3a9b64b168a26c4b8b598aa4a2875608c144952565315e56a64b163b3314224299b3c62890b14cd5085998b7d33495a72a15acff120cd4eccccf0c49525f592c55a92112162d144fb35433fb993517a5a9f414e49b3552a108d5e89a8eaa96695f27f355aacc548a9324fa2d4264a9b8ccd9a6140cbd7d36c999963313738ecfe8a28b3f90b152f3d)
(k 8 12 0x12114e2653f3311b5154e46c99b0430532a6d8d3e066c96d33f13653a2f332365358253b0f2195854a9d175db149a969224a94858a273351319aaec0d369928bba28a6aa642c5ad862a7c10abb62d144b8972eebe2c32b2ee2f3512e3169b1d99814ea9baabb1b26a0a224aa52e334bbafccc95a3b219ead44fe42099a74a998ad64a29b338e898ab625d1799d14b293fad91b9ec844fe7a27f3d908b120c589079710ebb0124f69d5484ed6c27e97cbccd6a9b07b4a91a4384ecfd334da9e8b5f1334e8c3a1c10e36ad426d3aa9cba5c5b55219d1a0f646a6d3aa7a2da58ac9))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0xa0080008000000000000000000000000000, 0x2840282200000000000000000000000000) :=
  (br 130
(br 153
(br 104
(br 93
(k 8 13 0x4dabc27cd64dd2c2a41375f88cfc19dd5513395f57a0ca888d446b611aa6e042b96f11af8b494946dd45a8662495b5bc44b18a0a4eb65a4a2c47361741e5c55e964f6be544a4d8c6c99b88d7f2e6ec3f0a9316df4b1363d86a8963dc450f5fd791ca883066b45504bea1b51ad95753456e8a98a837514149d8ccdd45063046b0aa8313c419573d91c2a9354185a9e4c14da1c4185d6626d224c1c78894999ebf7f17b546ca2a34b09bbda4f021ecc12a259682a4a34b18a49feeecfba8b2d455f282afa4efe1fca684ddd6b2c1282d92c63233f304b32db31afd162337)
(br 77
(br 96
(k 6 9 0x62410b0d376e24344de9b7f62a7c6798a33cc5a0ab44498a16ba6b157598827c46e261b732fe2d6e731a8c74a1862dcea25cd4318b11179ba8d4dced30da69599a9112235b50e8b01)
(k 8 12 0x5b33c4f9e43d8bab1712428cf314aa27c5092623a4962e24f2b719e4050a1318ea7a3d5d4bad358aaf15a1a4c9678a1a1ab72a22aacc224995b992af808cf2cc106935b99c808a497bc8e259eaf48d143c9315782b4ea356ea7921a6e95b3f1aa1313aa02ad24abf522f627edac09e42c4eeaf9d8552f6af901ad8ce5944ee035b21cfcb5b2233cbdad6809d4a1a1abe8a16252a5c8319ec906358a9fa683e9122e98da6b17122ccc9428b44298a2159e20d26c7a8aa41529f326a22bc2b6790c4cf6a2a94fdfca6a62a5c75261119eb24a8c75624fc6489f326b37521a326ea1529f32713510adaccb6c36822ae9dd6e7a19cafa2da602b5))
(br 89
(k 7 10 0x15f010854c6a210a83a4e6c88d7c28b0188945a4cdc4b94507fbbd47362a2b1af9ac12648d145baa5062a2b587949dfd2e404244ee244b50f86b2445baa46e833d8cf062dff369f3361533f30623012dd6cad8bfd6e021dd012b6a8dfd2f3b)
(k 8 16 0xaf4746b0595bd6c639755448e9ed6e57d2cb18d61529f3babe2dc2dcd6122d3adcbe27c6c86754adcee330be5bb9869d52b70b74494c182a94f8b524469c9133aa56e779b8c52a4b50be3babe4b83e9dc58c67d397c624ef5f31a978085fcce2d4a9b997c4d4339671242a4506b70a93b92e2dd069f03caa2972fecbdcd3e2b49f0be21c5f6ca0c5fd8f80d7d6e6b01063711235deee77f4f96eb6304579ac9ea920f6b7b28c12dc77a086095f415696f2e630622d3cdd3f712dac2957a0aa31d15e4dd3f01a585453e06087689a895135a7d2f7f0546db7f5b8b9dfc55ef2774fc067693))))
(br 89
(k 8 12 0x13b454e457d3a57e5ad5099489515ae5ac52b64ec8197f9dd6d2e50cbb15581d6ebe2ee6e2765dd549da5c4d977379c82ef2f5b54412d8a972d63bcdc96896a6ed6ad9775f98b04628d618a7bad8524eecd14a226b64db14a4ab7634885466f774ec292c5cd9355dccde5ec625c4debc4e88962e6eff5b4f86aaa36b9c8a911a54a24cda769b0912a6a21825a96c6f4d8acabf9358c5293f5144b1577110cd2d8d59e89cb542d89d3b91ac14d89b0b641e3d5e5ad392743530d2ee236b6b5d4536c50a8a273615ac29ae6e32e569bc56a5eb6cda48b1304524afe5d9a0a957f2e5b60d6caf96e1519baec4b969afd6d828915f6acf416b5f6a8295522a53b51628b5b375f35ed4830ea39b2d810b0d2f5b0a2aa35fcdad73760a6e223145451209fbfd6d379b1125698a5fd6f60a5e7701)
(br 98
(br 77
(br 96
(k 7 12 0x1848d07957c749d808f734fa84af3095946cd427efe1430d287a95498147450aa44f89dd772a489732bd2d8ea271247555ac8bfa4cace5cbf8c224d1abbbcd045495f09fbc994a8a66fe2aaada7d5f25c962c42be3ab703191c5bb99599ba7cc22b31d2b59f3100ce5b11ee75b2a2548dd5deb3714f92d13e7f18dada357613f4d26a2b29fa6dd43489f3f89f3dd460311)
(k 8 15 0x27c5567a8ea642a2a9bfa3a56cb4177259774ff0771968a9292535024a96a5353a40caf2b6a12ea6de9a6954d449e99e151bf96d034c8a91537140c972d98b2427eb2a095b988a48b740a7451aa6ba1494888ecc5524910d24ca154dd4868be3d886a766924d524c56a9913e11c9fac861d64c94e9574ecb998450a8d534da8c045350d4c9522a59201fc65ad8f67a8694d436ea591752d89e8d38d5d4ce2db7315b4fcf4ab771522a6ea4f4b5aeb49579852b749159c2d345f6930d2fe09f44ef6e33d2aa44c2ae65fe7a324bbaa49fadad42ee51a48a55d886d24a980841912c364a76a22a57f1124c97754aec434955a93114b9754b265b11))
(br 93
(k 7 14 0x1329d05b4fb04c918211b7520d4ad90b6d452d88951504a8cc6fe4c42ef31a8b2417b771e8bdc69825a8309b4c196c44bf81beef5188b670a5044b5934d1595365a2a40bddc5ed8d3598d41964ad9bea311cba24ad0adaeeafcc6a227cbbaa49f94b1538dada240f6e2548834ea94bb95f9f8d7dbd5757e632d888a8c45770afdfea35b15f2bf7188cfdb33d)
(k 8 15 0x4c45bb64a885bd442ef4b54a7ee209fa8a259311111448a92dcbe13e1b2335bdcca6037af92e4184adccbeb727caa8c120c8f4f96c12f7f5897f20c366ff5f5b8639bc0cd52975cd3e6bad8892b46163ad927ab293f11111b995b01a5931046d05835515ab9c0444522548304763583354ebd2e27cb7b9dfe76930a9b98d944512404549b20a9a8dfcca1112cd4512153012f96c9e95a088d451256a0f3627ad9af84e89d09fbf9955351222cd0670ce835496ed9b99aeb6203372025f222809ec2248e13d4bdde6e404be27cbd4792c9e91144856c040caa9b9a7b11a68cd15ed96e9ae96c326e2f8b9a6e5f4482c7114497c888c9a6864cf4225932d989aed615ad7dac6786e12c7b4bddc9ea9a6b29a1949f30b9b2d89733c968f23a5ce222b6025fa582066512e89a8cc4a692d9894cb997f3797f4ba3c8097e76a3)))
(br 110
(br 77
(k 8 12 0x895bc044c53b64aa42a440d3ac9988ba828552c957e042a5933b80d149a8c9a194d59559556f605188b3c88c06ea222cf162c9578c333cbd8950a6a15bc442dd8e284bdc4587010accc555bd903a1b253b3926e2734b8e91d284ad618bc9e49ba253e3241b542c3040b5592b74e8a1d04aaa873928a2bcb9cec64d7eab31588952a42de22472be13f7d4ee6a8f04fdf55e224935bc341534d9884ed366a069264da54cc4ad8b99deb335ba96b566724ec5aef61dca9566be56d5fd4b2f81a2a8602c1)
(k 8 13 0x27254b24d916e2255e6784494c4dd6e776084bb04bf90619b5f3badc0a7736099e5b17a0adb992ecd5b98e6bad91d287390895063a18fa1e153d9cb649cc445689f5798263c069618e60a637317f4badc6c9015496f6d1114053e4e563359da4c4a91208d508af87d6ec112eb9abeaf3b860a5426aa1202b7609dc2026ccd4ee5b04490156a0f361b3351b241adee6404ccafebab66be6bad8173609b3014e4ef3527b4313d368c14a8d92dc576faaf2be555739ab04ee7b1115b86cadf0a2767a1439cb04a1c055a4b16e2b53d9c9732b6ea6bc406be1dedf3526eb75793926b731115ba24a1cf450e02ad4e9ae96c3))
(br 86
(k 7 11 0xc30a21533dc4a3a1aca4828b3d1d0a2c398a6d3ac913b13b49a28a6aaf319c84d8a309d9a5369754da4a59365ac5ad462753743a4a774564835adcaf0449ae96c30afa5952a366852c969f30c47aecbe8979d850efb574ed1e5ccbed5e1a4d4648af92d5331514abab33950a6d8301)
(k 8 13 0x2b6186a9669827b0b753672a88b11834ba28166a2c3222354cda49ec6c906bbcba240eeb70549ecee9f608d9335461527b0f66b0cd2a6a28914d4d58233419ccda8935609ec14da8ddd354f96eb613f7ba59dd877318e4e5860a988d159212ac32ed3f13f625762745ad45875b6ccf42b749a28b5cc6721869d044a7d0a25d3b45648438ee164772a73a9d2b65e56b2a66e1b4a9d48d594a651975feb78126b75b9d344f95757d435544cb1264d6cee57d554466e4dd43d48c0d6d373035fcb864d34ada9a98dd452889c495351b9c35829b))))))
(br 156
(br 128
(br 155
(k 8 14 0x21aa109b2dd2a615025985ba55436529a2d71932b43519432d7194e850e2452d9f4348d248689ed956e33cb38cc44889260a932d941def64fd179729ab1ad71950997093a197b27f43358676f73f45d955a162912320467566ba4ddec76b59b344d91921a9b50889464cb94d8c90d4da84545125ae324dace22c127a1b5360bdb3d376b578619b46780dab12a6f65ac2452a1ed537bcdb3d3652d86af057b3cc3a5857b3c1b522c316e1ad52cdbda4eca30cc12dcb5836abe971988b742ec6f52d9e5d49ed967e27ac32eeee22c22d86c10c2945160a3515da95ae141bdadc60d2cbd919a5b0dbad9)
(br 140
(k 8 13 0xbb1778b066a86ab7b06eaaa1268bebded2e334974fcb5b044593619ab165b770f571496a858b2d9a4186aa6c1ad9f6596f365ed2f430b1182beb54cd598b0acdba2decd15566ac4de11b832ec5159660859cb3616d3491675566ac4525665f4cd374b6d5c38b30b1b0a4cc18b1b7b352f3b0b52859e10461a74a68adc6a4415ba19dad663463d8779a6d158214d5dcec5959ea6a84678fa534cfa2ab5aa28c17d9e0a9b3b3d865054d49a84ba94d30ecea4ab4449262ee5569a9fb7b2d9a07757b3c06bbca2c6ba7ede352a967b2c22cad2bc4c95a7fd58af67b0c368c14a866d9c8f2cb4356967167a0b3d522cf3b0cb336f3411976558a4dbb4b)
(k 7 12 0x4dd4ca9a7426ea619753cd96c4ed6656a5c4354220d6e2d683a1b5454caad5f3227ecf3052a86845983530cb5695355d377b549574ed6e24ccf0a9b2e5c4192ead1973da1b744fc29696cbc2ac258418546acf365852f3b1364bd0c33b5959d5a1b20b5c7893529dd9656d9f0b4b60826ef76119b2c297608c39bd973b0cf5e56fc28cf0cbd58cb0dac33b95b85b3d2c32eba2f7595699bb0d0dbb35)))
(br 108
(br 110
(k 8 15 0x8b2320d75e6c7375b9530b15e83a9f4d75b84dd6f854645b94428b375b9aef248ede8bbd816323a1e142de47611622fe975bc6676287852876109d2a56e2c57b190cf8cac36f14305b9decf35c2943b08bd1873d9656251ab71aeb18cde41af655ba8613a57d96333da5a4c11337a182c67ea1d746252f578c84666e61519c48a1c8ccbcdcd646491a6f8505f9b877919449b9aef2b7a2ef611233ec3431712553b190b241919164833f806b3bd9e6b8506b158259af8549c675622457c659f792e20d74ed96325de873d065b8dbe96c30af12ab1bc985448afb0845c8e7a584162d73b943b0de66a33cc90336969d3b8a18b2930cd239572aa75161265e517454aac6322c41192ca75629302ade63227b5d3383494b3d64a2ca18cf3393d64abd52cb)
(br 101
(k 8 13 0x52a6b2d1ae1626794b510aa0b146d454a65c28aea5b51b092d5084e95f43186235761768dc2828a34469f51d678574a2a5336475144d24b09925859f0d13767858de464a864616fa5a6f773969ba96cf171548d5b0f5352ef2162956bc8ea25dc12b6ba88d7a5c8e873d2965e4c909da2a3ab16089d0abeacd652d26c327a2c28d2768a08bc2d459ab19196b5ec8e9610b3794f51d46828a3ca14ed2c13a5724cd7abe6e6353d2cb1da5d0d9f19)
(k 8 11 0x13f48c296a32d2962df2d2344b477a8a56c2186102a515d40a3577510a8d84fa2ca61ea34bc2add13490c2ac34b11337608177859bac3519fc34a5937195b7d2eee356c3d4d6b2ef4b919ab4fc9fade5bf57535ac18552ddedeb5d2d1a0b2b173fc4d2d6e52e873d16e142142934ed2d8252d5d316a4961a5dbc9daf62e3875dd6fa5d467e142bb0c35094b284a5a767d58a4c13b655b93b2ed8e0d69d3ba8e4719)))
(br 103
(k 7 10 0x4f416f37888a2d95434fe3266acc2d787a98a1a58a5dae3252e86b7847ad444b6e17b4325a8ea2cb1929a82a5274b8c8a9a86cb13757b0f6b152a1858da6334b9e8952f44daa4579375bc44a597b1974309b6353a1366d2f4f34b58826ecf7b1974305f658b3d05274b54c66cadd)
(k 8 13 0x18245828c742da7d4a9b13a8ec644fa764669629691c6546287194ed662af2518e15d57608abddd6b01c4cb85b8ad61ac57bba8e47196588f0ae246cd35a8c4a89b96949232c14c63acb64ac40f630d16a10a163ad6b38c8a9acd195d8bb143b58aac64de464f20d2bb54acd62185575320cbabcc553190b7247439896b0bb98691c5ad75d16b62f0f5703171dd5dc6d26aed6123710da5e68ba1b2d2e32b16e82de96a30152afb59ad36dd0b5a8936546324c425516dd0952bc8d52cb06ba591952ca34582bcd6dd4d8b495131a97432469b95728b6fa5c65969d1364c498a94546a72354aed933d))))
(br 150
(br 108
(k 8 12 0x19e2854b610cf2967aa90a115e60b3c5bd42a5b082a495a8dfe7a8d4744a90d111bbcf552c90a5bc9795beb214ac111a3b846e4d874ac8ea265d7514b52a7f6f123296c351a484fce3615249fc44608a2d8647518684dd3b88ac2a50a5e1ec3230626479352d775f14a9f861962cb14245aeebe222a51462c6c323a8a345d912b494b9185dc467eb79eb5c15752b2d65a0a2214a60aeea2474a9a82126cb2f6a2d713fb7a762ea88a959653b98b8aa3495cc182bb4eea22f2c1a0dfc649476b0a5ddef20bb4eea2a5c296f16f52ddedb1144959123c4d44529865dd971104ee82a8dfd320cb4ef0b534fe22d7151bf9aa66444ddc4aafa5c56f3f88aee7ac5)
(br 100
(k 7 12 0xad14b51b1454d5f15333d4235c9b32d636b586e219ecb2be5dcb8cfea62da52de6aec5888d7019f89a9aaf7754b2c2ef6bac82a71a6d2d4bbdfc51daea630e4b2ef7fabb16633d01ace2a35889533c4c6ef3d0cab0b6f98855e4616d4b49c19c45889528c8b2928e93ea55d94b0a5a4d4d9e9b658d5a6c98b2c2daec2767a27434aa49b1114fa24961967926c894ca8c177534ee6238ad58b51)
(k 8 13 0x16515357efe2ddaf3d15709b18f0354d46fe55cd58e95132d6b6b949036e267ab29e55ac5052c9b5aaae9284fb2cd5a3a9bb9b145be766b8c4d5e3a59d575dcc6a2c104d88954aee7a16eb16b99a52c2049f0da612c5126244c722ac8a5d6531d4a242623db885c67f915da6d536502dba954996e62daa95fcbb4d98d31b6d0c2b07538914a60de4ab9795b71b5944d4462c5bea6bbd2d5226ecb1264c6df3bbf8692246a56a992ee54d8e13731ab8c7b889f95754e621a4a5bb9bc113719f953c88c32f469bba0f1aa95d95927eb56bcf58b11)))
(br 159
(br 128
(br 155
(k 8 12 0x18acf14226aa16086796f0d35da22a31962a4c605822bf11c686baddb20d7284ad6688cc44d960a4ef68b18a6488f19a568a9629ad9e54caeac4ba9b3b9af69f2e6224b5c593562c3bdef4ec3b3d274b1515a8b88a4b5ed1b2d0e8a324d628c576a2915159e324c3a4c61c60ddd22cfa58c91516286256e671528ca7d82930a9628c919259736afa29112a22f60b3ef69b2f65ed3d50a925eeca2cc35da36528b4908d2ddaed9b0886a32a118a54d9448a8b4923a3461ad9ba826c5353775bd845a6d75c6b0431a9160860e1437e5d1962d44637360d1dde0ec6324d7346f7451ae62a1a9eb6622bb)
(k 8 12 0xd92aebb1baa88d9a1d2c0c159c3456d36ddb4886a7b5f21b7ba284ef0e5c6e75b15f137736095162a4c314c5d7d1ebbab89319255d828b0a8b3eee5b571ad99b19e97bda6e860c106f629ed277b1aa6095a304c549d6c16e49b155abb0cf57d73cd860a4c4448e5972ebb165a885b182913bb3ef6305590d588d7c2a5bb65ada6eeb31111638c72b6cfa28ada7ca68b557a775d0adc453626c51b124daa6e7516290d093b98b9d367751276ada86506b25355b50e3345688315371150c175adc45361629b15c933ba649895b1b6f6638b98bda36c3814ce24c0a775917344522ac959ba82371aaed5561c095ba2c6582314b733c888b98c520d1ab7c48314cf5ad6c4458b7ba0a4c9e87b1a36dba8d7b0aedb335))
(br 158
(k 8 15 0x2235d1928e9aed91571973d82b8df77c1aa711629835854955da22ccc92a69bac2abb468a2848694283054ee33788b142de465dea608fc1cde22d76c80d15991e4b8354c55ea22a325c1818b1192d46a787222c18b2c46a7372928ca9b23d582932554b455d1a2315590c5c6d7e6ed9c5aec1435aae2d18c911ae82e74d8c8b8dccaacd622c5135c6a3ad1a883169333e47715441af5191d84316e29ac45b34b15188862aec2d622d76c9190c5b88dd88d742a71a5c632171c1b15920c72e98148dc5a3519298d2a46895764d44afd16635b)
(br 168
(br 98
(k 8 15 0x1970b18c9acbe6ba8ccba6e29955474be2c4b9cd5ae931532d8f640c61ded5731cab893c698d599ec5a86ba4c5ce228cb0f065c5665b9286c994b9b466b5b0bad263211951b3cb8b0e11988dc6e6939b8689b3855566b4b02c4d66bdbd464651117352d23ba973a6b5d273b19213546947756c8636b6a4c4431a364c6a44552d6ef119ba63850c6aef3788e5d1217a14d3e6117a2cd3f530b52456e2453e8d6891d183baabe27cba996f6496b78d0a259b1caea9a5d5334b8caecae8fa608bec44496329d488ddaf73713b55d8226e9f6888ce155b88e348c931a4a4a2b7250912d70b3788e6d762328d2744c95d4c632c1aa85adf492d3456d31a9931111c6c95869d6485dd660b55ef2ed107b19c1c963a9b)
(k 8 13 0x244232b8a464a9dac44449dc644ed46c958949052ce32315b14773baac3356191d0eec3274a5976a35bc3452cbb9b85b9877518d4697b6191c65b2d711d11d2856ed74991d11a6c99ad71ae9dacc4963a9b5887d07d4db2426e631d678234a992acd31049accde153311222451ab32b88766cd79bc14325cda0c41967230be5c4c70a099bdabf9bb083376191acc0992de6ec30d2a6af8596c37bcdcc72e2774d1692a6caa4c975e471665ee6266e1a4c6c228565a6cdc09346a45664388d143255881b28db0a2450b04235427b5bb5d76d1))
(br 173
(k 8 12 0xd1a5d8c5bb5cb0b0c35db34105c71ac5819636cac240cbb1634998d9d8b581b14b1976d9bac64aa96933a86d14d75d9711522444f9777b0bbc6ad633756296334461976c5030ef6dd176d1c2861b74b5b08b586b5db311119598336e3196e8931829b16a2d4c1b49dda2444c910dcb859856a35af695a8b4d7d82d15d854a4c26f02c1175549931118f4902471ab5ba827d266b1415571a4f9ed9a5c6bb1962c94183691524de355aaa858aa69b648b88a2c6736b316944b5cc91525d536152571362a5062eb8dc388720f3617cb82d466142b541addaed15d95504362335cd888cd71a15230e54cf31a868b326dbb1160dd58b31)
(k 7 9 0x41a4620c68acc8ebb135a59dc13b6bc44346b36d2c621abb6893b5edaf619ab648885dcc45dc9424e962cd76b51364dc54aec98a6ef7456885259ad11525252566c458a04ee8ad7a4c8c35e8234549a59612c2b70d7498b741b44c55dcddb365)))))
(br 108
(k 6 10 0x2d665d5c3749dc288b546d34b052d06c5b195b30f3b2b62df73466eb4b6bcd452c65d44a495d9e862b2c32d8a511af3ba8e154a35c32f0635d2751608c332dbb37)
(br 103
(k 6 8 0x283250cb0a365b26a3310a8ad35b15198def5e4c498d45974329a6889ec4418a56d5acdb8866982c5aac666b4b)
(k 8 13 0x32c6ba4b1126e8e84ed26c16b8cdddd3b2233759c641ad464c596c92620a52364b1d5491d66b4435c9ac45456e8a2acc12319ae845c7531a2b745468ad158cf44eca5cd632262c1c08b524a98aa42cb199d8b8d8ca5c466a5fc4fb06635bba9354dc58cf6ba1225363a1374392b4427b6f155b9a7b4b9a84f9929d2445c53d2caf25c448cf5138d0a9b6af25e5437b9bc4429657a695b17732f5e2b65bcdd0e4a564cd185a5a4453552274a93f85748e34b8dee6f19276a49a23244d462996947a4eca69437b27aa6aaa8ed5caa475250adb249b4dc68bd03dc4cf431a5da6c646347da69195eb249eb4a696865ceaf1d549571024d35c4bc75820c6a7d534d27a476ae9912ec1122112619ad46c94ecc6a2c5)))))))
(br 128
(br 110
(br 156
(br 165
(br 77
(k 7 11 0x1dc5d4fe9f10d5a8d50ee3eac55ed108f58849a449d9374ad42552b53ec106b889334448e2fb1ccfb120ab0d1783397c4f8cd26cb15a26a728e5d09b421a65622f6c3cdccdaaa5f4fa509dd5ecf1165558211e2fd5d260867724ccf6595516f45a94060eeeef7daaad6222d4a2aab992db0d0b7d54aa5dcb78cfbbd556daccd542c3)
(k 8 15 0x16735ac44ed1ec116535854ac51ecd578b50b2ca56d5ed525968653632cd29a4a686536320aa56d9e6ac14f8d76381984196ca092c8a26b7526b633dad41a27bb39412cb370179c4a90b8cf6735abd9e93232569625b44590f352ce1526b3b91907e19af62368b3545ac431329549658c8c29ac2a4d7892cead9aa7ede15b3516a516324448d9aac456b3e082911b7569f49833aa433ad41acc4ad5528f2ce63c1b6f2aadbc5166b673babd9ecb167c2a1a9984aa1b612ef3da1867e1455e9a1628b126afb2a56325545be562d633672eeaa848b54568d92bcee6d181d0c646ac57b3f4215fbd0cfa2e86df2bb3954b381ff57673ba32d70bbd0d5a95d666ac3))
(br 155
(k 7 13 0x5ab2eb729b7b15565d374328a9498950eb2a6abc2b8cf30cda33ec3286cd14d3c86d5d5360ad2a53e5bb34488dac345ded2650cc3066a2ef6930aa99ba1b3ef606d17b3c67e1ed69b57d94ac861dec575872ba0b643069a616aa0fe6ce2d2b65c2ce7fa6aab7b5b96533ebda563311)
(br 195
(k 7 10 0x5566acb2ef8b065b3e6a4d6b231eb2a6eab7b17b4d8c32db6b136d0dee52594b5b173d049dee83458cd5c5b8b2ded3753165355365566a08b2f2b3abecb458ccec01f9b2c3041c45867fb3d06ba2cd6516d4c465d16b3b2dac418af11ab7ced664d5976715f63a285be26a72b)
(br 75
(k 7 10 0x5349ab0d5307749d5c594d9a1a7e0a62fa4caaa33d7ab854c5963357bfa4ef68b036b0eae50d3f6793f286cf4cf5e554a128619eaf9fd94a9c47369b2c65ed6d2da9adf519b7cac688ee13ec1bf84cd6ec10473695ecf4d8a2ac48ca8ad1133bf97f4f8a1d553558b05673b)
(k 8 14 0x16f1673b23265ef74327ebead213b2acd68a2ceaf4fe836127ea193550efa5949ad0c32e6b3f8c8a18c333c67deeceaf4fe835d13695d4c30e662769fcd70a27743196166c19dcd6c35505796b7b4d89dd94246774d9a8cb59c4dacc65ab49da545ac57deecb45a18bf836b2e624eeda9b162948a29ca8d2969aa91622cb974f4d22f765a2d0ed250d530ceacb35a1a577b4fd33a082d6f633ca2b2f769b4f6aa4ed6f2ea57deca0832f3f65a19839fd74b39ab9d8b6dee7f4d8c835857d1553958b7a7ecf9dacc1fe22444b0abda2276509b4990f2b32864ed3f3babd9e9b0a1aa7753c93b035deecf43578b2a6b9d135aec667ecbcd9bc50ca193733b5935959432d2b2963889b32be1850cd6b31b22bcc3a2aa72b073b29975ac67dbd5e5555388a6f3683)))))
(br 153
(br 77
(br 157
(k 5 8 0x5744fec345a094d31f5d98dec2f345689596289f93b4564db42bac528aaeb06f2586b335)
(k 8 14 0x4cad4c10995a9d45aadcb68acdd66b4b1355061a30c3b8bc9aa829fba941bf8755f4b7a6dec536d22b21e53254ad4e514d98a6ac1ba8356eaadad4326ea66d755367f451326a80c2c3b78c54f9a44a61a25e6ab72e864d35310c3a2ca4accd466c1c0a84314a15486ad6d6a56d435aca194dbdab73f0c99edd68a28b6b5344f8924a8c919df434a844b886dec3bd7e6eb7608a08c93bc34193312867b6b2ba7284d61a9f35421b695bc75834d099608995b9aa64dd6e605b20da23f0b68f1820cc60a8ab591dba98d9277c7abca1861db6e60c18ed7ed64a49ed7c17f1ebbd0c9e8ccad63b6da5d5c638b7618628adcd55961a6494da44f97d2dd866ad756a2bea5d74bc8bab0379a5cd45baee314286eb7b2bb354f850a533561d358311))
(br 97
(k 8 13 0xaf8d9a2a9a652242a8556e7350ceb76089729b7329a536fb5f579dc11a2bd555b9dc6c91ebe0b7b666a774b84d56b750d92d4eeaf18a9d4189d36450e7a56ebc3259a6c907730915799a12a3babdb35f35969364628b0b65739add49ab2e0c2df766c799b2ea6cdcf2f353babc1dd555ce6ac12dd6c1dd6a3642a93d27b353cad6ea2e7356085ccb9dbe6a77578baa044f6ea60a54a29822df759a9dcf61b288ad4a1ab4962b4b0a7a319453666a62abcd74b03bd64c52deea13264dd42dd3560d37024d55f4dc3b876514cd35dd41dd3735d355e25cc5a1b612821d441a866a132775bdd5b23544b95d4f44e9834db9adcc515db9a526ccd6232b)
(k 8 13 0x8f2c43146294c77b9a7c446829b86c98a2eb5d66d041aefe2a4be26e5f3fd36e6344d94dc68a6e531416c9debeb705cd83353153e57c276be13e374bdfc832e6af9dd6e444bfdcc5159ab11ae1416fc6e97bf98fafadcd62bc18b11d793556577b9a7cb75b0cd578f6588948a2e9ee2a6dec5d67ab9894cd4c588ddca18ef574fd2c3046b2823597d6e3149737e0c16bd375f7355c29a9adcd837f4fcecb68609dca2b453daf96d15f4332286d7cd64f4d110dc7d7c506239b1a2d7ad62c2b5abd11cd96c68b5e141cbabd11cd98127b11af9eeb628a9ab0456f2ec7abc5a4316d69fa68aed64afda68311958628472de6c1acaf4feda9aa5e76b3)))
(br 159
(br 155
(k 6 8 0x4759eb5048a7d9a2b4c3abd9e6b13edf99e5b08cc4448a222eab76ca4f160b1368a2addb2cd119889356cb06f68b28a324d6678c91829333e9628ac90a12dd829304495365a2b3ef69b)
(br 154
(k 8 12 0x15d15345b28baad6222d5459dacc57d82054b5d6ed913eae9b24f5425b11a6395f60a2eb613e529d456a7aa122e96535619da4c2b7110af266f33b60852cda2da4d750c1a599ee5bd9812235d638e5276132c7356235d13eb295e1ab198886ad6d43755a96156c4c9535f2b65867719a2a6ca296f0de936c8755d45d696932962a58f5d119cdd153e08b4896a930d250d3a10c9da4d6b5d11a1268db0d15620bd99cde8f1454791c2d45855ed93bdcc319362d52627ab547d2d9ecb)
(k 8 13 0x334d916a5d4595b34349d2cb9abe59422ebf833585991f931d59e5ccb49635f152ba98ba1d2d26cb0935498a16e93358b39d82a4b7b48b32debead0b724eb73d45849aa4af91d16fa2b2552ad15f54cf59650cb2aa66783349dccc48aa8b7aeec5752ab89b9a879b187abcec5159216d8224d8e44450a233d238dd95fd4e6cba8b530713874796d19bbad7cee0649ab81b4d0c27cd5b2dd46096b11cbd6c2b773aa95524cadad6ea1ab7518355476d272965165cbd0cc3abf57a2ded3731)))
(k 6 8 0xa5b349d935a5b053e2862d66b4b67860b14aba6a16d4b608a5cd58a9f1655796207757ca457a8b35a5b3d36f7))))
(br 100
(br 144
(k 8 12 0x5b430ca5a7f2227e8daca52ad27654cc3afa974d045cf4296af568891ad434d6194b10a56dac4295b45173b5a764fd332be974d51b344dd31be99a232cd27e9899b7118298df68a014285ade2426d0a5ad7d6f31136a59e8b997bafd6c99d2c5ced62be7631696a323268836a145293eaf62aec2f94a3c9829ba6b5426e999aed61aea915ac5a589bdec14d54cf6de2be674b61852b157623c35ab44c47ac5266308d6770459ad5a62d241454b9ad5a19f8f62abd365353128a2aaa59e8a8aee635729233e7b4b183af8cf2ec22ebea9ba8a528ac5a6cfd971d)
(br 153
(k 8 13 0x1372a26c8db3106cd0e6e8918a13dbbdadae19a9f18c23463b4a243ba5cd62a28911e9725d2ccd854ab4a6b14c6544cddc46bd434529b37b5cac568546e741514a8cf59a18a5b6acec0b157b34ee6285a952836b8628cda69b466a24d612e8323c8699a770c12a49eb34ee27c54a0dae5b1522859a1c48d449ae9616157ab4234a9a2835addaa31c29b7554d2e1aa112e588a2d3696c595b0ca88d92dc5368a60aa54221ca921a896892b1b2153751a33f2229dd368a6d043a0e56a562aec55e3a314a8a955225d510d19e8af5d61b5b5a898a9ac5276a5044a85aa2829762a14347029d89712ec588ad428511619816a8a14493b52856ef6afc451d29288a762355ec54ba768a13ac71aab4aea2368b0d28abe89d86ab5829b)
(k 7 11 0x12d4d54c18d5e9b1a2bb2be077a5b3cc6a988f5a4dddd57328ac9aa25d5175fc1b2c4d95a5b452536b695b451373d6a91155c61623530cad4d6b590badbc6aaa75b4dd7c5a96955e8b4186818bb488b4f551afa3d77570cf65dd63b3103359e6b518bda8d1651451888dee8a6b17ba2b3d36306af175a2d241830dc490d98c4462b657737)))
(br 140
(br 159
(br 106
(k 7 10 0xd74ec35e9616e7629a7bcb95c47b3c5bcf652490d555fc185162335ad95b09a92ce62342ba85165156d2de1e76b309d5ba7629b3b0ea2bc8ba594d1e6762fb789093b4468b35ad89dd34b6ab43cc8446942c167a6cab8a2cd6221354ec44a2abcd91995f4dc448f6835b8b335cafe0cc192c599eca6a42568ad6c9e4c1a0d16554206da56e6b870ad24279a69559ad2e76bb)
(k 8 12 0x5b4d713eb350c9d976176b967b644d93e2ceb66788d302ac95b9d06d46e345bd7526c10baa44bd9629da28cb55c5b849b2c7567dd56a35c274b565d0ca695e5169337608aeab45daddb31d0bb5ee6e26caed363a16a4f8506b74546e3447b026c8cdd755f65d0c4f98d19f9d5685ba8c57996cfaedd43128d197776794b4ec686e7550c6d2ee75d4fd366ac513b16f9d8933591618936d2cb9c85969f0b33db3e9a50425d4bbca54bbcf457e8a19f7b52e9b37889455895f16f4f99e35d274b0bbd5d62cb0d95ed1633c4f6e25a69a93a5cde3acd))
(br 156
(br 106
(k 8 13 0x4e957c3d241773bc3d545ad374ef0e2eec745040abd3a4ecaf3349a9573b89aa055e9d4691130eaf5a86b30f5716bab8c1e1e775514950cb1cded6306b7e1e7745b48abaab6bbbacc2fa7d186cd2da96364be9b2a5cee8a59c1f4b77d9ab049da865b4568d1b6d9e962d61d44aa86cb4b9e8284ab7513bcdb0eb78b7b0ea3b5826d4365bd8a1ab43ba8696af3068a1377b2f61e45996f0f3b09b5793d335434baab3c4ad0619557decb3d266e33cc32cebb15e1763d98b63d9eaf3cd9418c7b5781e55e6dd58a160d5c5c856569425e4a334e5e71ebb3ccee974d)
(k 7 11 0x1850a5dd4a1abd9ed9276a1831b4549d9c59f1b55a5b04678cf2aea5ddc13759ac459b3ed65a55714257d9c14369588cf3592f499dd16222cc972769b8b3c28bdad7370c3c5d2eea9513e52d864bd145ae762bcc1344b9c2833d5f4baa93713759942afa2a369acd))
(k 8 11 0x159193b5830a8db5abd9e5f582d53121669f31295c298a304284b39e55e60d2daa0c156d642dd1b4d0b6a5ea2cd17d5354256ccf2b7bd15759e1c2a9b2c146b568b3b2de0d351c2aaa5556252d7515e1ada230d435b1499ba96cf149b5828b65a48c491eb7879d8bb56d5f316284792ca8bad93b1fc61d6d1f87abacdab3d19eba815f89468a157502cf6c9592355d608ad9596095b3055b3b5d465867b0c4f9d48d57967042a7cb746b06774d6295f0bb142b3dcd5f4b05ddbeb6b08579774ba6cedab35)))
(br 90
(br 165
(br 159
(k 7 13 0x54576546a6acc345dea33d06ad967b2109b0d9bbaa67a177aca7a93a1c746586aa6c5e7b8d11a2a54997623c36596776785f14a932ec47b3c4e5366789b23d7627c3862a4c9eaaabb176cf4a823d9ecb1ee9b2b228686b986326eaa4ef1a5dd555cea29360834672bb6b8608a96898a932ec625a988a6eb735)
(br 153
(k 8 11 0xe51cab1286274fe4ec9d6bb54688af6683b98630ea24e9fc107512758695bba5c498e5222d5618344ee9305b6685f12d2b26d8ac34b827d8a2bdaa9b0d53151ebb0a926d425cc47cac508becd50d88a6d8ac33dd6c4d8fe26c7fb48930e2c30c36aa6eb64747f0f6394d961d6d7217c7711186a6da24ec6cb0c6caedaea518e14a774f812eae77096ad1730b6559aa84d7618d52bcad8a1007422a30d6885df3e56c36729f1268884ecd50d50b0d36c1)
(k 8 13 0xc333c679a34512650d36c1948a1132af303431a3119abdc126cf3395e2a3112ea5dccfa1ca67a26d436a9510c33f87f499512aaa1ca54b7707fa1da454622111beb0d4394b061a364932ec33a9d436ce30c6cb56fab2dbc444b3b6441b454b770d96193658d5515a68d9d260cb28742c2d5432c36b0f0b67b7b041b59603051acbb3e165635e7d6896d2ef430fa508d947d9d5acf9ace418acf19eadabc4a58ac1a285b67257ac4afca4d59e9370d5b499f3d8e8c286783b95b8560df6ce15f85b6ce66b21)))
(br 155
(k 8 12 0x1476567868b15277b16b5786aa84fe315269b2f69e959327619acec594a52ca6c9e6ea0a56ccd6a2bb2f695828cf64d976b750daa15ed51aad90c3b2f6959d6e1265d9754dd4d55bd8c6937851365dddea31186ce414586b44c54988ed94a2b12c53549aa3a435a262a4d361755b92650d948698a2ddab11052a4d0633d1ed95dcfc5acc13d86ad14369aac14d84db554212b414756b2d25a5872b060abe3a9bb98c31aa2973abb6c95f136c5152cd2be6acf42cca0a8a9baf9635dd5fa8c362333)
(br 170
(k 8 14 0x4d45ccc53f03babd83332de2eb899f8af4ee662b77d54c508c599db6be4e53b139988bb24f133fc396c2cc475899f9541b75e58cc58a4c5aa6f2ca888ee2624ce7f9b2675b2fa0c909ee474c599a5c9a8d5ae9216689fb5ccb8684cebe9aacc5c8afa6b5b599ec4d5664bcec66b2cee3a4988b5d5e675f28288d451213b9ccd472a6b7d1aa9aa74728afae5ab5d1899a8d555e670d4de144d64209b6aa3b311578ec8474874d4713359f89ab0c5fd473b1122e461b04ee7b1696a8c12fed55c8b95658a9b99dcc2af39057a6ef619eaecfd964e55d9dcd499c75824453b26aafaccc2939b389b3aa76b96a9cb6115f599334a6b69d8a52bf6f11a936593f4e42b69b41d0d35090ae5675f6a85cb55cb3d)
(k 8 13 0x16ecf0cf95b345a6ae2cf852c76995c3428ef633f0aa1cd45d9362a4d962969152aeb161a1b3758e8c50d917e7437945688b9c458b7b0b0decc3dcd96cf15abd97b57eda35cbdd9486e5ec2bb15d1d26bb66c21364ea1b7b062a4cf64ddce235b9acfc59ae614ab3888af8e8bb28a516b69b151b9aae9f12644536a58686baec0f75b618a1176d752cd5b22229b222b32e73f088e1488a76a2aed6c5784cadeae18588ada9922244656b9a8c34ab957a89b31d1b2bf8bed6e23456294521b7316630ea22dcc313d88accf75b1519ecec5a55b618afa7b1159cad9a2776109b57d6c446b615b9ac47366f088aeec626b11ad943aba0c6b83dd6d86575692ba7f03cc36d35b4ddcc2b72b4088f35cd15d8d14d9571731159d7dab33))))
(br 155
(br 80
(k 8 15 0x29a9b2b4cec845372e95867d24a4a7c9aaa55b452d29f96227f654ad3ba0a2252c4e622952669fd7c5c623519e845deca898a9ed2c061d951a95515533912b5996b173a5a4d3e4ad772aa2a6d34b61cce9acd09b67814b256fa66d968b4327a33e56588cf4dade725cc9b28a8d3345968aad26aafcf64267555534aa85b9ed46950a29834d0c1a6da5554da7cd495a9e8a4ade5650d5f4dace66d50c14997b458cf0a95158a60ded3618293a58ad16926e22c13657652d2b26ca4d144a4b4c45860ff6952b34514d22d6b98669b5b9755253252981948625514f9877532e64461975374588b04d91755a53626d6650d9a6cb566628ab5b052932e5b8552d7754db5426c2676bca933bed0dab4932e5d65630ca2a34b4a9536669552ddab1112aa297d6ab66730d)
(k 8 10 0xd10ad49b0426d5acf049b46f6126c126c67d2d5b210b9abda26cccc296d14989b6785ee22d116388b04d99c8598b730d36c109fa596629536d199c341277b4eefe52c5369751297430b2ab5277b9c82cd26bda2c67854ab5274b9f85694661d2c57d672b99b345152633ca88be35a4e962a45b9ac2f63f578bdc3622cf4d8a2ced7590911127733444f83cab5465cd874b15f15f4d619672b0b7579512b34588a6e66c5))
(k 7 13 0xada2b550d09b4358a222c5a29732b5b33501114dcfcc34e92b26b7386d44a6a762a559888b6dd57f56a57456289e9354f586d96a8b10892d8964f444a04f657e569dacc52eeaa885b1ed4a58a4cad98e5882a69b7551696c366ccc52d43276a5ccc5a56da28678fec7d2e9b2b668cf2dab48b75b69b3329652d9e9fcd5ab39))))))
(br 116
(k 0 0 0x0)
(br 114
(br 110
(k 7 12 0x17260a6c13769564bda182c583699ac94648c94592613ec14dc7426da2648c133c4985b5cc1de76af152cf1699dd649fcd536b192860a4c27d829b8ecc455c8bbd854c7696162af0b157b0458b3d3729)
(k 8 15 0x252c100bf3b51937255882ef132d1571132d5dc75921860f5362ec5659e15a0b76d4cac47a9b50cb4589865dc8c058c8cbf3b518af2be55450d7cda6254d91cf443885ab8c32be9a895db264217d54c9dbdb13550bbaaa761874b998bb13fb993f515135598b2430c9da8ee6025f365f9da8caaada1aee6c311a32456be815afac9c293fcbaed122a47f2c49fa96cf0cb9ec98a7c3484558b3d423d2b2296c333d524cc35372d88b144ba4648cabcb6a2a19232865096ad515f6a855d176925ac564c34af98a2a29b1869712b62b265b1d989230bb25a9b61ad4988afa1b265218635461cb5375f0970bb96ad58664d449d98606d9e912c95d936c590ae49484dd6d4d4a5358884693154929a5854cc446c86bebb6493b277211324698a192c52ae9dab68d3588392aee46d1))
(br 134
(br 153
(br 110
(br 77
(k 8 11 0x476f64fec34516e60457d3557628a5a7c5ce971d49b0460850e068a96b243058a355221a954857d75734d958c18e8a9314a6a7593310b92828d2aac94e8a5dbca5e3d5e192a1d2eaf3918226a30e9ac1488a08c55769ab9065c60e3ee74d4eda6562ae5b4c5a5cb5922f65b6d74d55c16e9db6d2e73110a154862ad45bd9f3957829ab9446575d11152b0a9aaab394e8316fa6489f224c55b8b0cd5438115f95895d6e9711296326bf576094b324b5d565b29)
(br 73
(k 7 11 0x4e48e9379cd342be3a9cd045cd6f5532e30541b88a0cd573b1aaa1afb30d96be5c6c8b788dccd62cc3a9a28314368ebc5366230683732dd6c2d31d608a1a25611858ea6ad915e63d6e1ad3ed19c89c82be4b5ba2583850b555583611359cb46521739aa7c26ad1b6ce6234b)
(k 8 13 0xb7669dcafb44cf3144a49f4e9acb58c29a29dcd96b2d8910de9f0afa75a2833dd6caaab6b79b72ff639b8adaded7a0e6a1a36d0a2dfc97b1888da6b73514166860860dff37415bd7d3a0c194a234d12dbf8afae6234162caca08d98e8974de72aa894d5444ac2324d9af89d262d9b99ac628af6c96eb63249cb6488dcc7758431592353812bf6150e525b5439c8c94e49cdb62289a58296229d0c1948ff5f111608508a1bfd05294e4a6ab663e97114e8afd2db2b72524c9724e4155432918fa5c453a0ade3e229cd2db3352624b54da08add2d4d88b1656c3)))
(br 100
(k 7 12 0x2635f2625c90c315b2970d90ada289652a76d2a6d2c52d5fcd85bb34d931945b5cac6c88362862b646c9b46ca24d635c35db24b09d449ae9616e62b6656c315205ac468ac50a154b3c234ea515429d68a6c2b63693144b658a35488ad46a8d5b8ce4282a12bf0253421cb4a0cda12d134188d15a2bb)
(br 90
(k 8 12 0x56a565cca4137a8ace562ccc3629271117226b11598089a0aa5ae57573115db545449ab0e5666c6ba0d762a35f5accf30c088a25af77a8aee6e1724451369176161afb0e575b08f35d86c1a5b643d99b12f6357e5612e5b9dc16e2da7efe25ec75b4991d4e4b9862adebf2b4d91116388aae835d85b9dc2228595accb196388aec6a94d546e65ad5f88a6e6e0be2de3047bbba7cef392ee17c77a6c741aaaf2d311959298e856a4e729b1aa3d95144aee96d1)
(br 80
(k 8 13 0x65cad15195c44608a5b1622d51aa4ad8a2ed293555ad902a62260a7cad498c1222c56189f2b426b7fadabf2b59841acc4dae44f92b30c9b96b15aa16c4b1067b2fe25ec6276bf2b2a2a28b09973ddcd5f060d371e5f9594b5dd579ca6cbfaecb989158d392f89b2dc5ceb763297393b84f860a7cb635d6cbbbfa4da341141608c515a62aa65215195acc24d3e95b16220f64e536b925ac56a9653149593151b55b216e9cd2c2d36544656b32eea59114298a296216c711a28a5d16cabb2ca09d88d1488b06e2305450b2ded73a6d4656234d509d306d65b697119ca6da337)
(k 7 10 0x122651872b88b1421656b318a27d2b59ae45e92b618a3568a330d8ad915e5b8ee17b25adc4e551bba7e962f4b594525a156611162adc88aa2544b5d16cacf4db446289b2dd722baa92ccb9179504852e6c15cb16223045dae430982ad28a9f8bb60b5db20c156ca459a962ce57112564a92b62898af49356b652f2d)))))
(br 150
(br 108
(k 8 13 0xd70d7b2adc569ae2b438982d75bd2c98864abead918d73d8cf58c35663571ae35f3e65ede636ae526c723358932236f13d2b692b0c8e961fcc93549732e326de4d47f2f6a3230a13272e2a23152f65324d5b7cc450846d666acf95a8c2cab76e854a55ae5449ab7462b24305519c8a8ce457e7f61b7b5e961538895f9ad44546a622353d58ddc1e1c37516314d751dbc26a6ece5111af5648c4e66addb7d2e56c326a54535619356a8bd044c45522a4a5a6ab74ca34254a9619232dea8a257ab56b846984a10565136128712b72c25098335568564ace267b11292566e2a8c8cc116f59eea2df53bf83daa78748eaf3162aec949454a51154973151c9cdd3f9a93526a7508d888a28bf6f9acac2466b152934696ad76192328ac15b42228da28c4d85314452a5aaa421eb294ae28893d10f6f98b1592cb)
(k 7 10 0x111324256a12965be569788b14222a3222b395b3c57e7aab8fe4dc9ec8cab93d9baced615aa16589aab4afcf6972904596ea9c4855cda50c44a08a132662192a988cf58a257354f45acc4c105cd55431167b549589d224a987f61936b98889f94195c445092b0a2d4d36c998858e6b554fe236f6785b673570afa6b8516bc3a6eab3716faf860e145beab119ad2e52dd))
(br 156
(br 108
(k 8 11 0x2d445a86ad161468a9c385aaa4decb01d53246abc2a68ac96595350ca9cad8615350ef6c31434d55e4d56acbbeb744e8c1356b96193d2ee2b583294989ecfd762b36d13f61d44b3cd6de27b43182bb0cbb6dbd926ac65344498618c3b8d9e6b292da2ce59cc7e1656c39adbdbb4b1a232e68c7552375453556e5dd3f19e9f93fc4ade7a2b20ff43a5ad6522545d9a22f6b230495b3e52186b919ecb88ad6a337)
(k 8 13 0x4dc448bd9ba82b50a8d2caccdda2193892962a7895466ed15dcf450d55649535acb5adca9cfe6e4d49f8a9a9aaac917b4d9672637ba9857da4b6a6b5595b76de2e45a857ad59608d312bd5ae066ed1a8b3c569572a4aacdd425a43fa4ccf5a96930d925354355c16115a40d9d829329abb5ad2ca1a9650c52d2d96192b4c94498a5976933fad6af4116a2ee18377bdd354b88cdda22d51104fb04c9578c188a6c30e6a52d8157841a6eae2daa503fcaedb55095b0e9735888b52df4b65a7426c4de6c83b3ac6294b59b85ed5e9b32e86cf12e25e864455532c0f34d5a8c1aadee6e5545573260f4c30ab5d5d0cc29a335a5a4dbb29))
(br 108
(k 7 11 0x689af753245cd5ba88bb88832e3ad12f76117a6bc45bb3514365854c3bb0d976f56ebe30c35ec28b192cb6ecc4658dd68aca5969259662284d7a88a4d8caca631d5468635c1975f9eb244f56abb88cdc2c2c9658234c92593361bd943165bdac7619a8cb1775d8c965d867a2f4b0e6c1768d2d45dade6a5e81768dbdcd6c2d7a896317661849d2cbb46af45db54cb851713619eb269323)
(k 8 13 0x1110c9c6a3ad1098a6b115a888ad67a2a626f373152c888b564b360df9735e4a9ad049ba633d026541cda345091abd918aba7c48eb2bd5ad45a2bb11166813711928d726e635b6e9534dc4c5920bba2d966f1117b2ee8a4d4c499325add0424e3a2caabc8d775168b14173115a98256d9a032ca154a6d93312aa64c45ba1929b1777b26226d1d6e9450bbcda6a2ec64b1a9b92d6c8ed468224e47972c68e82a68a9b649dc2c6224a9bdd16caa8cdda2cf)))))
(br 136
(br 110
(br 153
(br 77
(k 7 10 0x2cc4d586c1126629292241a69a9ab15820f262dd4b9aba3169ac12d655e772dbfa7c2c4b9989750b198d756a5045c991a5cd430d3a0825ba7d8b4d608cf314262b7aeae498abea6da46296557cc5508ce9979898b735bd665b2b063adc9898ac29144ed6227cc75ba565ac90a5833e636b9bd36f6594d51aaaf2964f59f7526e33f6b5de96254d1a6aba9db68b6d2e6b39)
(k 8 13 0x9eb145c96a6cd6c9a98a4b5929cd2c1ed5e2575d4e8a6e3ca6dfcc7d6c2ca6bc5aaf4b2baa6973ade5ca585ce565ccd69da6ded6e33465d4b4adb33d0b9d656d95cb58a141536e72b13a5cc4ea7ee21065b6b8975cc666e73d2d34195d6c2a98fb9a722d37356c50dbe574b9ab0c081b4672aea745fd2e9badeda1aa5956f2b0f607f969ec3069daea5b3d95ac6be2821bc2e47ba0ac6bf2b1610bfe657341ae8694fccdceed35b9a8669834d13f2d25ab8cf42e457e5b59a08c14a496a646359a13f8596ae69b2b62acc2c69cd7682014d83735b8c162a7c3452e9bce69a17357e7b710b9e5e6a5ce9b632e62c6af1aeb76c89726a1b2d75bdcd5f669ac5a66a2d3355cee25cdae5bad93516e3051e3166e9f05ba6ad1b69772de7b39a58d70d1a6ce44badc4f8adab3736bb149c8bfda4a5ce53e58cd67693))
(br 150
(br 148
(k 6 9 0xc3abf3d1399e9376b27219793a68afe2d872d763aacdc4f58a8c8c54d42e4fe64c6586315393249c9fc62a7264aab6f18e64b3d36304b09194fd8c628755bda99ad54143679ace5274b)
(br 158
(k 7 11 0x4ad62b3276a58c94e87f12a6d588c90cb95992b1afa6c419539b844a4ebe1fd9395957064ac70667927899d89f1ab359fc67a6c0a1b2e2e72aaa4e96b70d7ac8b9eac9c8d945e2eba324b28b1b5ce6ae4e4498c90b1b2ce4d78b0d564858d967379a5c64c6a76126b7c0ea6ab8b954ee2312892645eb1233f62b9aa93b16acb6b8cb64849364ac8b31660ba9eac3f9b232d8e3f16656c5)
(k 8 11 0x12b1864910230a243f96a12b59181c4ab26d44a32b1296618a986d31c7f2b5985dcda9f4ad36b90c1ac735aa895d6676232779f84d9dc2e4b1ce8ff8d26a8cad44d8bec7a595513965cfc449720f24d57355418b69069b2cf199cd2c2d29b3a84eacc9b5c935296c72c69ada5432bb2b3c8c9ae464d79d8892e7655bc04ae266b795963339a59191798c9934b1afa5935b7cad8652d2b0a59fb5c57d625b52b32697190c752b1596d9)))
(br 156
(k 8 12 0x27f552576d196a6c649f97b1a295a848cde45f6575509b30e5626c9368d9e973504a89b3aded559b856537675bc9bd8e565b4275a24a8c35ac644ad5450af227fbb33a2571f2baa83f2568c8efa15decf35a5d944ad6e0f61876545d5c5e5973f8c8106d108349c64688cf8cdbece2bc2ca4c67c59cb2cf5786d16758cb2af58c66f34b9ab64a598d534d6d2e6e4dc588a14ed2d360d9a9cdccbcacb8849e2eca0fe49e2edb4b5b808bc3ddf173f058aced7572da55c6cd9413ab92bc49ac6ca6bc58d506d1229544d96f34b8ccf42c49daa8aae1eae2f74d5566e4dd570992be9a09360abeab7b4d98558c616ab7b2f757061e0f0e53555b1cac2f6aa557134b5b8c3ac75505ecd9cecac26c35a4d5ed1b39a90bee7ede1fd9f2baad2e6b29)
(k 8 13 0x60cc5355941eec6aaa3257676cf14b4c84dd3f4b669551aeb109aa46e217335aaa76bb3d262296a50cfa5d8cd79ab644642d84f96d264d44fd5536c12329ab36b60cbb9cd5190c51693bcd6aab526ab1992cd678c726a9155431596aaad44d58e297352338d4899232c65b15aecd9e8d718a18acb64857d1ecb6b8629926bd6c57e32cb98cf40addec3bb2efa45b0d5e0cb629a4b7b0d4a035a4eb683b193b03b96d875b09ba4d4a24d62cb6bcd5b33f))))
(br 106
(br 98
(k 8 11 0x2ee9fde6ca42982b92564ad3d5db646081038d5db04d99f86ccfcc19689acfcad89eaec9ad6e7f45112b28aba97653695759552177316ccb5071904fe7a4f5122d7334f6933727aad95b81c668a14a2973f9bcf64219f4b090b3eaa95b0c1fd2a35d2b548a944a8c2a452c8ec7958a597fabccd3e9b96a8490889968a2b649ec870a5144d9124cd3f2d989450afcc65b33092a946ca25773d9f8a92aa2967b211416186d294895d93124417722a92629d4dd16b6c9)
(br 89
(k 7 11 0x2be9aaab3f28ac3a4a08f92e350298c64554831195aaee6e9585566ab50cdaee7f19adb3c0b9aeaa57648428e7290a8b372be4ad394e95567cb5422ec2ee425567f3502625b37aa412b2ed765ab95dd7d6a31655571adcfcaa84c5773faf85e57b55abcb4b5a7e2d65de1eaf398ccf40f6bbafa6a56c4ecd53d5096157c182a1b5d166e13bb0a7ab926204db0a7abb5cad44f9ae3375f95a865b33)
(k 8 12 0xaf0a1a5a32cf0af5a88cce53a1924c56b3d02e30498ad4c963a76665a45b53da5ce42db4b514a5cf6731967a6c26397ada7a2cb3d9c84e97d4f537315a85f426d3b3398d1444cf592bb0214cd3da8424536c99e95d27e64c844fc4fe6b794c65b3316a4fd339a81e52a54cb6be2aa55e632d8ccf57613d47cd49f8afdc5399ec64a5a56262b55189e8a5bca349fa63195dcb5b212241952c325a9b041b0cbb9aad49f81fc50ad4f3559693b4f44b6cb4b18226cda5ad56731967ae49d93b998a927f3d27f191a21532d9888d556b63444fc1d44d98cb512a99ead576d7)))
(br 104
(br 146
(k 6 9 0x27f2113fa2866dfe435b4f4664cf9f8275773f17721ad9219ead4b493d505699f84e9975dd6cc4cf426eb694c0e8a13618a35a25775b0bbafcf642c90c9ab85d8831925f62d6c31b89a2cf67f19)
(k 8 16 0x29627d424e56a9323216d9ccdd1949ca426f334f88ca7d66c526e4dd264665235db208d99a6cc4aa6bb1294cd934b035d9ac2987b6d6e420d99f9828d3358514dadcc42a5936d99d0431abed6e7e32464d2e531903eaed4bc88a4cfd1a52c57d929b3225353150992bb99cdd8b45027567759b8bb0932ed3ea9cdd6e13f5da573708d5db26be15f9fd14ab94bb5ce63227c12f37273194eacc8cafe2a73727eb6a334b9c9196ba4d9a09fa299712bafcdd5e12b4bcdcb50da27536c9baccc50537156ea07d4db255f2106c8baadd6abb044e25315db271a29737b8cfd8b3d2421ae04bd8eb6a5ccd3e936689f2845d8bb6b92f219b9451b256e8ac508d6bb343657b398c8b9a7a2eeb73f0bb1b3454f67f3719a9ea7233c4eaec275775b9f93d0936cb14d725625eb6b399d04644c4a739d3e89ce453d508bb62d2d6b35))
(br 98
(k 8 13 0x4acb515f2c65dd6e7f1926e08dc2ad44c6da4c44edb52a2ed7ac94493126e4d6b73f8cd141334ddae95b0d6a35c619715d9af3f8c82eeeea5083225775b14a98852d44af5d89561ccc30e9630c2a75f238a9d7f2e9ba0c256fa8f5d88f28c5195347aa5973f64cf49f946146126cb1961fd129552a34b56b851d94a0851b1c4a94ea28d3045bea731958c32cb310aca266e11e51e367a608abcec4097706931e5631d13854ad454a8d27a98ad57652c44a8c4c56a10e9544aec478a55188f54b2d932d)
(k 8 12 0x67a545445daa73a7d4c49fa8a2c4afcf56598c64165cec651e98cd45a8574b558ce632cd0955d99224c2c241cd67ea98c8c91351e52654947196685ecfc2257612a2dd12bbafcb4448225532d51c640cb2f9473f15196a94fa1866554aa908d5d986bd4484b5773f0fe9acc52b3d5ab5cb29655899e61420d2b195e84fd626793f4e57b190a8b5e7a4c42574b464f68f6789fcc45da3c20e829bb5d86b59a80bb2b4e52e35c9acad86bd0d720d46112a95d8af11ebb67935067d2d071914b2ed075161ad65ab9)))))
(br 110
(br 140
(br 129
(br 108
(k 6 9 0x5e926c70218d78316b3588f26e6bc1ade8b58b2c5889d0d6ad075a5a5d062a452e3ab509aa3a4ba59359dab526cf1399a91d5a9572629ad8462d4b45ce562c3)
(k 8 14 0x2777fbaa3a4b57a6aaa458e8a96ac42f4b1aea769f8b1a294505ca46bb710b1358f7639a82875d516fe9f326635b15216a54a7d325748e95f454889ca346ba7231ee29911a26a2bb35b8a445766b312e3414ca7ca0859ce5a2d54e866da42b6c5cfe4b5d16b091adc96ba336d2122d5a2caea8a9d4b6fe9f0911966dbf8cb0574d3699ab352db8ab46196616a66a64334d6ad2bf2565b5c62c62f075752ed260d6b52e8b1d23ab88b5d0cc3d5c0ffa145d2ecb3958cf465857dbe7e035dfd2ead11a2f5533918d5699b61e72b39d96716796dc496c741d51e2a4be6bd794ef0e1865f6a6ee2bc1ac35b455a9330ecf39106475276f054e2c5a99b4d50e3a53423cea2fd95873536b9ccf6963344ed7452c96126a90b9a97719ab34d6ad326b6cf))
(br 150
(br 148
(k 6 10 0xd8ad6b119360d341836ba2d5cb79453259e2f36f33d961937928a058b0f7b71b2d9eae087c28932df136731b79a68930b10feb93a8b133c56ae4cb6511d616ce6bad6c34b)
(k 8 12 0x5d4a2dfc92af4d50696adc45357a3569b6acc42a48ea16e24ec26c2bd587930f274d98ae4b1193a684da06964c423e9652e56815484ed5a95d142cf396191d1d43d4dd2d622cec8d14b08815940f536b1ac9612e65acc69b3b0cb4ecef3f093b3856a6c93408b387a9b58d2edecf27616335a580b1b8cd6734b61864aa4a29399aac5963244d516b111d5e8296d79ab2d6293b786bcec61cac4c45ae62bd08e4bac6729dd5c408c32063a206c21949cb0c6b8d73ba4d634bb2b646c85e89d6a854d64c4dbd93572de5bccfb58ad326af3b98832712ace342d6c9d674217a49553599d8459ac5a6cb31342c927eaf7f0c5cc6cb3908b5ac497173faeab23641fd376ba5dc5633d))
(br 156
(br 108
(k 8 11 0x9516e50d575ed9415ebd45dec5bc19d5f65a2cec4685b8af58e142bececf9a858ef233ecf35b7a7a2bc9a8d18eadc68ac42c51620d5ebdb2d2c9aa3a5a91e23a752868d5784755345648a0a3b4528a15f3faea973514b35e6b6f23b3d08f1263bb5d3a5783ae34aeaae2568a6f45d9562cb2824a8ab92b41a295d19743030a5557dc6cf4b9a95752e7a0bd0eb8d15d5eb1bab58a2c5ca6a0ea8b58a74cb88b49abecac3)
(k 8 11 0x6596a992aec916b3455ed502decbb5e3e962f298ad71dab8579974330f57316a1969b887f23aa2a4f434bb2ac41978b1976ba58a19976bc0832e7f5d0cb688469aad12ea6acc6774d0fa1dece66e761ac5ea0d261ad974bb781224aa3526a90b3aa526145a0a4e778717ba185c5a375a689323a59e6b8715375a59e452c36aea694d868a3526286a2a4ab165a7426d3bb393759f0e28b3bb796714d4d877676cf3728b3b0d6659374dd0ef613759d223f09535536499f40c61521735a6ecf43a5abecacf))
(k 8 13 0xbaac7351064989da6c8e5c51f250b34c4057e3e6ab148dc44db24515371d3b925059b3676093b9a773548dc4c9adb3c4d6c22976313b52d6ed7476f25c45883badcb1b1cd6b6474475620bd5f7b52c2eb7b9ad6d86324648b09dd9eaf11da2845d7c6bd866ab1161648b19adbd96d90cdab93a4c4956c98d0910b14998769578b16cdc6b650c33d226315b2e2cf48962c32e28e91dba8d1a6a4e9628ab12beac9b2c91526c8d4d7559c0a6224cafc9562d70c709d9ada5325bd921235d5a49ab64b49a919a48e2ebb2558dc455d62514a299ab118655d62d9358d924a5cd5fabac5265a55967c75973d))))
(br 148
(k 8 12 0xabaa4d90d62f65649d8c50db228647a6f4b4996617da1d1536af15f0d925d0e96959662c258431e5f5b92e874b498be96f8155d36c10b553541b68a0ad297092d8577bde1eae2da5ad6460d366e345452d49eaa45970a1838bb0833a6d57b3c5959e33d278707f24e8ac1b3dee961c42af714bb042bd3630596d124b4116a58445d8ecb372ae1b27f33ece1633333d3633d9636ab5171b3d14585522ef3d589a36549d2e873928222d8365ad6314b0ad69b998b08b093733b5d54b098b5ad834d9b89b06133d0a2cb676c85aa4d822e58a0b519e65b2d85538904cd13850ee38277588b7b0d7365b0d7e972d)
(br 108
(k 8 14 0x14362c1a293a1adf4b1439b937bc9439eb2c38895ad495cd56260cb42e7752269695862eda5b6ea2b4d1a1d2d27330a1aea60d2e6615258b2e7b0303ba64a55ed160af2a6eb3f2af2d65867986615174b9e857d570c1cc97bbad0e969315f9597528757a5b0e67411965ad419697515b7b09123d9e2f6afd5d4349b2e7e0346eb5fa09eca0cae67310569434bb3e964581ad2eb72aea98358be3ba5c2decb3745dec579822dcb117759e86d131262535b38bbcfcafa1e145893f2bda36db29890afc2cd56db786bdb5439ed2d26594a1a9425cee5047716e8945dec5c56d08945d0c3bb3c57cccb8adb6fc29439ed2d864dc2966f4355c2976d54a873d068cdc68d2e8630a12667e16ce2c4d1b6d2e6a09fa4ccab108f0d7a5a4f461dca2a554d959739)
(k 8 12 0x33eb2a299a19a62b0c2de5a9b6495f0b95ba6c1eebe1ed2b6185f2aab74dac40a9d0dcd1e18b734d96132a2ea8dacd0e969360ccc314cf9f8204a94dae44ad72b7b3e5a27e6954a6aac41ec9b588256cf3ad66eab513655426d6a6ada56226ca962b045996d5bd5f16257e9ab3959692e5a915f536e61635fcd8b1b5add372d99cc49b957165c59af4bb696b1167f24e864dc304a1abe96c3075819354c55e9b0688ee971654dcdef616e579f49bd0cb08bba355758686c1a5a4e6615e932a654e5a0b90a1e0e6ed1b2abef69b05a82b706af9bb46cacb19625b6f4f53627a25d0ca1b0ca1a5a9b5c96d50c17b6749dbd3d16d0d79c6db9d3e8499e41fabece0c69b32cb3a4e876568d2d9f39))))
(br 150
(k 8 12 0x2ced52df3f1625ea5c2b5622724ad3b4bd957a6acc46aa3a0b2d9d9e834769623b5195b0c3a91a11ecf58840a3c41b3d6a19e6b2beb4aca8f165abcc5aabb05e91d5ad4545988b52eca2a6a9360835926cd14b9aaf53d17a3254610ebd5ddbe7ed71515e890992a330e963545dd5e7e17d0bb12f3babd957aad2be2e29da8cbbabb566223a9360b146b9829484c526b58e840a84ad4a51d678c133435d1a22d42ad2c26ba52284abcc6ca2da8f0bbb69c4479963ab55884c52a16f60b5d31a2ab419e5f47a62b531592cb)
(br 162
(k 8 12 0x4749c93b5685954b9ccd57a0adadadd9a16767d2e3a93167678439eccf5a8608d68d11a2899e835eaec2ed6e24765618c320c17651919828d2469fcf57a304bdcfe3a11a11a58aa5472366b5c4988d1ae9ca756209d2b6cb75142af678c12c4cf19ec919e64ab4bf93dce9ae304cfa1ad63a4fd230b4a8646b166b2c356ea19cc1bf808191a371b751823edfd764d4bd6b861a47895059215a41adcc34c6062becb2c69a8bb58daa57d5b64dd46351e60d5b2fd5e7ec5)
(br 142
(k 8 11 0x32cc515a19eadbad96635d1975116b51ad250d829e8935be63570bbd0d9eb78306d74905d6ee5ad959f43948659af699ed2c596920cfa0c975ca2c9bb2e861166896a971760bb98d9572262b565e1eae17aa30b7b292f692dec1176594a8aca752eeb5499512caa8b0c5aaed7227ab6a86b565b3e9739139a88d535c6bded162d45a4d1678d7315273d0d79cdbe962d4d70c547d5c5a8ad2d5a26bce5761466b152932c4a895d9ab3c2d2b1af8932c4cfa8ad411d73ab89ee0cbbafb25973f)
(k 8 14 0x31456ccf948bd98ab4d731235cd5326fa186152c3bab14b1262d5b8cfcba8d5b886599c519967922efe2febd2625cb55766b8ad8c33e8addc662c564c842d43469648d3135d1657d957a30f5715e9fd2dab390cb56e86182b8ab4d71af75a585b897a1d2ec6584ad95ba0a777f123b78bad6e7aa0a96bb282a5b5e4235c58e9657d5d4f576236b6c533c2ed8a2d5aec3262d52bea597b0c56bb2ef231449d8cadadd0c17ad717b5db797158eb7619f819f679dd24669afb69ae172cfb3d2c296835e85897b4b688b1575977914b5e93b50c2cfab57850b2d3b4b6793b13aa4af34b2974391d967335)))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x20080008020000000000000000000000000, 0x82840282200000000000000000000000000) :=
  (br 128
(br 99
(br 112
(k 0 0 0x0)
(br 82
(br 135
(br 161
(k 7 10 0x262992ce98dc42b58a6e94118a9f5265b4d0b4adfc7868a6ede92117830219dcc6a70dd10ec293b3cbc52ee22e69a28ca7cd8ca97152f66293ab97dbc3ca9cc60aa98b044e712dd12fcaae2d94985d72ab29971264fccd848ace70735)
(k 8 12 0x129b2d154d2a251462814d02c54fd372a29d9ba0d9c292b2b168a314b4a9e82a6dac4586e9a5365dcae18b9b5d81e46659ed69f2ca2d74e31535c790531535b398d4e09ad9ca7c799c571351bb4d988a93754194ddd274b0b99a9360ae60cd49be081466927cc650cd41ba671dd26a9b386ecd6aa1cca31361e54e63060ca66740a7c2934d968a6a367994882a8c6e8d93c857366ef7f9aa4d8b4f26a5a88b0b531a9f0635c77314c49b2b2b33354987722c9f0199bd8abb1691846ae6a7731a9c3666a374631ab158dd5993d525cd8a93b389f2f62d34920b51cd831502432cf063318b29d664d5492c75162c8663b784169221dbc628c507911cc29b318c5b3a9ed72f))
(br 110
(k 8 12 0x37a645ccc69b135c3a2c2a4de4bc54cb6e69f14d22eea1bd324acb9cbc4d93e48b144bcc637a667e0994589b22c675313659cbc62a7e5a4e56506f4c9464dcbc112a92098a9f21dbc95943173bbd4c62d5ca789ae5571a9e1e5a53c43917538d94b16671146a914397a5608719e6c5de96639a9950c54095288dc4626974da9cb6de1bc45e1c45c6c4f85b4393545cb70657088b64a9968a90b254b163619c4495c2b8cec5129314e22b8cc9483b9544f8ae790f2679694d12dd5ca467770a9b88c5a697119cfe96286630f2711666b9298684fa3a63414978b99df1242a66a2132329a27131630e638ea24189b8a673677b3aa4969674c42a4cb2db9b14de93)
(br 130
(k 8 13 0x13626d172f073538d111532942d9458bb4dd4c4d51b1b227c9b62cb6a626c39a9e5e4d46ccbc6bd271b1525e432aa58203ada4a9a99e58a18a8718a79136a16ccb467730bd98c33e0e9e2f66311653d3783017a6d4f6b9789b21c5718a4de341962a36421e92c596954a3a986c899366a73526b2f46c2df3559e9e2a535978c1364364a60995da1cca5bcf2c5a9cb6e6087b38cc53dac1f4a1314af4f10e15262cb6d2214878ad4f365b0d14d46689368aa45cc4796b165e1b33519a68aa44d6e624ca4e1c3cab4439af49dce5ac5a99bc29f356089b988526a3394a6360d73289bbbb6418d0e458a9cd54e0ce9b49b040c68728cae30b9b13e43937535d83cd4d4e2ff8526d4f49b165b4b)
(k 7 10 0x1734c5261294fd163624449a1e2ac515a24ccd3889924cc14d82989f4d87353a04194b68700ccea79b986c8f373328732ff4b4da4d8b2d1129486f49929a585396c9adccb98e224d372d14e4a5274b608430c6a1a9c1d52954a4d9ab5))))
(br 88
(k 7 11 0x2870f152117358ac149f9394662ab509aab42b49d9a9960a16c2971d48a9c8c8fe935ab042d4ea2d4fe2d4a9c1552554a0c54515672908b9ca2b058cb3490a5a28c931833515a4be2a50d666f878a70409272db89b425617d5b7196cc44293216c9aab50f155092924c4c86528526875a92f46c2b66209943d2cb6d3d832d02dd26a6a78a7aa64197c560ac5)
(k 8 12 0x19a19a4b44b4a3314558b6737c3c4e5528a897a5aa925b310df15628ad688ad0d7a9cb4a9854cb697352ee216e62161f2f12d5384dd2d0f569e583052324393609ba5c155a4544560b1912f82912a96692d0fe4282b46a7f82c544082a45a81a6854d1414c7f5ccb4ea4b515829b421e5a13221e232d25b05b985c8d79fd0f2da58752161ec162a8452e6a2a735b9a5644847296934d89ca7e2184a75f43669bc4665a3f89aa0a408cedf4b28653cae35c3d5a52c4b66a5d54162a3a8127e1a434dc6966309d0c5668e22bcb50221ec134ca46087f0de63697753496753c24ecf2f87c143e85b0fa430fa576282da972d3fa6552dd))))
(br 107
(br 134
(br 159
(k 6 9 0x135314534a5a655259b743356a4bcc593e28c9f17dbc48a4dbaa514a315b2276620daa52a4b909fb9b165ae108b27d5218a9f0634589d3153e2fb7823cc6194c54faa4d618b2106554cf54ec9)
(k 8 14 0x64c84296be32eb7d7c1baa9366da152529bcfbb39970a58c5285d94ea523e1cfb052e5ca745d7ec23847096b772cc70cc67a28c70952bbb9cb43066a1c26ca732db689aa73294841869952cb6ce262272374c1d8d9e6a0c33f8dd49ec43fdaedbab0f6a985f6192914d54cc535d8ad76f3b86496b2126a548a9a98b2aa76f4f9514d56f3bcb6e64a470951192d0b275f6084caa5bb2db0870cc470a967b4b1ba09fb9b15929c81529ad86c62de6c55f0a416d2fb14652535b3905386a654893127533b9ab10521dbd3f7396860a2c62a8c931bc608a324c49b3424e9ac154849d14328eec19a824eceb99958aa511628c15d4a8b548a362b246c94996b861f2f))
(br 144
(k 6 9 0x9ac3c18e7e2bb242cd62232b150b343253e2c41533f8eb242653e8794d0854fcfd9373328c92c48129a64a7e32c519a27ec55766a2e7310a7b9cfe3a598b319ab10a323d9aa511e53b2552b5)
(br 89
(k 8 12 0x1632d21f1528461449985209dd194695fa9c143fad497889232a154cde11250cb416d13051265386f24d5210289586870f06d2d4df5312dafcfd4a5552911b8c97b87cec8c91b4665e2dacba24bbabe3ed8519a1c142b8e64141b8e62be7b1ccff2d37d4c0ef2dafcfd62cd1194b7362f677151bddbc2c34558d8e1e16732b972fc3d3d07f2c61f19a198710f49decb0a32519176f9d896e1d5f26a116a94d4be1454595c589fc8e2a6bf3d052aa4b7a66be77a9827e327561c219260da9358d7e7edd)
(k 8 13 0x2e70509ddce5ac514666c9ddce8add0829bb6f1f7430df3b8adec6e836b141729d62a945893add232c29773f8c2dbe8ac196d2c96896c658a2c435b05ba18c235926e8194a731d35836296c2365a0c146b341b54e50b1632275150433590ac56491ee613b5881f60a4c8c8b16e9732771962dbc66973276bbc658aa7a58b49694291951cb5f73f12d609450aea56488d031a4e1ea5668c93058a30ea5b744658a15c932765184e6967749ac5bb0f0c5529822640a3b99f4ca3ba941dd2650d4b9489321ea34cac5bb2d9a83256a6699ca30b67da3c0d67d97d161ad1e18ac95398c6e88d17bafa964cb75627da4c2326498c37486330ea112dd3196ee62654d2deb3cee967da7e7ea9))))
(br 83
(br 195
(br 100
(k 8 11 0x11a8ead42d66267b1427436536a58e84dc7423aa54551a4c536ad90a2cb0a56032d84c6afaf92f2b4a2887a5cad8a2bf2d14b628a9a7536296c595cc4228d217d361364797867a36c33f4096127f2b0ca52d7c979839fa964fc9f98ef62948e887a9b06be9b385170d0ce0d2c6ac247318514eb0d2d4239f6632f84b15a631538284da04962b445a6cc65f9891d414a293645ab58225a909ac23cb616d37530fa4785acb51a6306b19d5a23d6a05b4d9f4810d28f62cfd9ea913f8e845cbe2a454d619e16a90a34a99fc7515b385ac845aa2a4fe429b12167aa61ad1)
(br 112
(k 5 9 0xad2625295a8b12d4499ea925e23254e7b2f8283076f5ae932f1123fd4e5a3146265e96b367eb3)
(k 8 14 0x23426a815a840ad67f0d06b5688d17d6aa9152c126a4b56b11196cfe1a1426b20b53081968933c890a4d6a631195096b3f5488d4ed66c511a4d60a23a9aa348e91d23d9d0d0e6b35ab444144ae22416a735608979e58a08d9aad41e65a2341e6cb0f90b15024ac87831d9c9f9f4a143e56d9139829054db0516414509128d08d87b1566066acd1b051354368252cdcd04b22cd1220418cce8d11a408474ce8db3965b2b568a948296a2328d12d46a332b096a0a4712ba487f44d7d1a7342b82168a82d7d43990710da594695557c22e7682d2542478cacca296a27e8d15cea11959d260aa9669534ac96ab28ec6c6093f3c93f11ecf5aaa433c1c8cd2229136a3632b362813fa2acd9a8d19b0f02cd1aa933636166798ac1411b354767e13f33a34871524692659b3ad5a2b1)))
(br 179
(br 125
(k 5 7 0x17b8290d8783b95b0d9fcbc598ee568449e46c996e25a4519b33f2d2a6c3e5e0ee44accff2d)
(br 135
(k 8 13 0x8b2cc4d4e219b291a305469ec688cd3154126a586d22cc8e3bcbcf2184299dd6a3642534b2732f5a966d13151a631161dd6630441552cd3d851656c5182455a223566cd25ac490a0a2a45ab466a6cd31292598772b61b2da18d14b4689830d034a04a933b1656cf0a9828798a843535829a4536861de6aa560860aa496a5f4366897c353509326a53a792995a84958a29329dd3834d3481c691514da4a96e68d62a7c62856cc60a4a5a29089f2c258cb65614554d845355227d8b2f03d8a0ab48131d36562b54d13ec598d2c09f3690d5a988469dc2d9169f97d0e1ac9)
(br 165
(k 8 11 0x1cd14a5162cd052c85024fb141632b6692b6284fb34549534f89f298b6a7e9e14c3354c198a67b95b165aa11434d582988afa8628b6d57e76d18d8a294552b045b545609b2a4aa421d825154b0d96c14335525148ecfda207760c34a18532374546890b65399ab454a3148e9634b68a05f96d158aa923a4758223a47a2b459eb52564ee0a1a79598e3a28331098b64d260c767e2d429bbf95a7e8d057cae9a9f860d14b554c34868afc6e8ac59084f92b2b5520a9a9dc712c528a4349f628ad0fa58d2b2f82d536d062e9e5631643510c59088d868219ec9598c58495914f60ce0b319f5535f15a13e639f8ad86d0e5ac9)
(br 175
(k 8 10 0x28aad294295021fd66c50b354d62cd10d95859895acd62cd0a9c850254b165aa10d923aa2d067e51440b64c19686cd5460cb54a010e8b3f66aa48ea8ad158ad40c13b913535995386b260d8cb6a6b3286234b19db4637050c5bd8458fc878d8a9145469531d1521a54546c341f87b21b167e0e645cad9325a9d94d5ee572123a3471a296c31b24296858caca2b463a68cd12c32b86cfc8e4850509fc756ad104fcca8f62aa4235936365a5ecb0d04a2983959fc34b6c9)
(k 8 12 0x3349489fb45624ac42d159e1dc3054b612ceaab5054c744bed2516830d9f92f8ab2413f2b628cd1664fb151a252b1152cf5a87727c5a98aa964cb4346a2c18a4ce6f6113498d827d1b3be5c3061b61236d1a183db04a926a8db469e4c4c2943b0cb496a62112b33462b6f0a2db55168896a7d671ba9c142a6c5968a6b1592324234236f6a1a4831b3fa2a7592c54f92b19e82cd5a223a3151da0cfc9f8cf11a0863708677cb9ecfa33c4eb24bf2d54905324cd13f2a72d50a0a21d92c52564166ad10c5a093507d6299b53968626a697a6b2d82aa4b631462b2446905609059a89f95396a84bdc14908434ad3ac962a7c4166ad114d33e3a19eb5a08316a64ecac5a9965a0c1365939acb4d182aa48f73)))))
(br 187
(br 125
(k 6 8 0x26a5c61b431b221ad9b8d4c146b3436df2f04f8ad54cb6e24b63213e331ec2a4628cdbdacc5e4f98e5f3f)
(k 8 14 0x4fe5ac90b50a19fb159e2e32d02fcb462e24c73f64aa4d1086ab59a4b48d0cd29a858a1b5929f0a99688e96412dd598d9216bab67aa45d9229f9f8c9a1a59e6c3665a18acf8c85d94c39b05195acfebe3050d20a5add54931a2d5524fcb48e84f99f1948832552cf6c868b3d6b3fa58cc2d248b167e53c62d4d1b09b6492d62cfd521ada225b492737b149bd84b693051a2a5599515253f6f1a220ad118262cd53f4f14a1937b2592d2956620b15292c9cb51b4fd0c64886b254a233351664f8a92d29fb891167cb58a12c68e54476f6cf5acff3654ccd8305139fa9acc969a31b08d1424b592a96288caa4d15a852ad49689b98b261b3faf8c11dc98a5ac92a64fcf60c531cfd9254cb525a4d52d9fb159ea909a99eb59fb4446896b1486b35422959219b3931b2d82a7e965b))
(br 203
(br 135
(k 8 12 0x1932ca5a682314cda6e3c0cf3058b29a2858d8b4528a282c5a6c371f6b0a4b159e2c48da3486b270a58d0d5253db48c518a60a943061ac9a6d7c0cd316beb3067956bf0d96846acc5d4c167ad40c793156bf2d0963186798ec66adb3b7c566b4321a9a935544416925661b69bd90d1595462a51549b4e6c18a60eac416f6b34f85361b951a262e1a9590c6288d66acd4a631494aee621a5a60abcd271620b49082c35834d0d18a94982d46f67bb782d30545686d118b2b2d2609598ac36d72f19a335828a8cd305153e84158266a7d420b560cd686182a913a9694a2f7358a8a160a7d8b4f)
(br 175
(k 8 11 0x12b16f95b249aa421dc8b4d50d19ab3a182ab96731622a47b64a2d6f166a6d8ea6524a9ad7855a460b0a5ac89b48a53269b9f19231487678d916ac6e1421d9e52da43fd348f6395cb450c909a28b145a4ace5222c67d4c6698a226a6b3051502c5292b0acea7219680a379315931d08d3254a629855a682294c9a6cb6571b0b551445e8d920a96296f2c56b199a90d2e629a1ab523b1905296b790f6c58e89b1a4c186b26562c404740d158a10e23e8e1ac99081dd1aad28ab53045a91a50b14629453056a1e4d91b34546a9462945484b566ac43d90e1ef26508a54585494245b6445e24b643426cf6a913a3654a8b23b265b3f)
(k 8 14 0x82a2a416860b38ac16a77b09f8a882cd539608a1b46374f13525f158c89ab449f54c4e6d254e2b2f82949182b313f4f2d32b062aa69f5396dbc4be1a8e8475b37ba095d0cb1d26ac58c961169c48b5ae9b3830a9b175253d436f96cfc18268c145098b2da9853692a91a31b20a5098a195a3159781367d649a2b50f628454b253ec519208d66c6467ad4c9328192a9cecb4fa53433d6a0be9b64aa4275929f628c52a44658a2da7d423319e50850a7c10cf631aa65a2d466a845448d4fb1632295150a93ead41324d9ed5221ca90f69d4fb1592479fdcc82a6a0ff530b4acea6436df2f9683d46466a1a27cb362cbe7efb)))
(br 135
(k 8 15 0x135135a68314d268ca535b2e8cb290d3da2cb5847359314d4c628ad198c98dac862949ac14cd3da7c4a53186a6a2341a4d194a6b65d193534498b470d45d7c2524c4d76b0ce21a4c669ed3e1830d04ed061b3111660c845a8c4b169b3531e3c94831aa4b3af84c5528b1051ed529f376b3b78fb2ccc10c1b7d366a3045988d18ab2b24c62b48c91acd0ce234c6c54fdbc62965529635f90cec484a514b89468a5b28a5242c9458a692d609a3490a92359a29b3b4a58b2118a12d83354fd3c0b2af341b4c16f60b4c16937b0f6b30b31664717d4a6310d063d5cd4860cdbd9ec6e9fb791514b350c664c36c72f262192a90cf68cd56a16acf2a2d914ac1046d2ef658d2f5beda534a69e6bec98688d2c459a959a19e4f99c7306133cf229424502cf46886a8b3133c2768aa7abf4d6498d8b2b)
(br 175
(k 8 13 0x2963bb3ca5d2431c3467982193854c5b243460cc56b2b045ac6d608b96ac496d867614d3ddcc39dac3325b6f1937b9592d4348c84ad8a7b6492dd1d34a2ab2a69622d421951318a545b263b6ba5c841a259d244b677214ac3e14a8b2cc19e8d968b5136c98ecac8f1b0c5588d91b3450d158c651a051632b358b344865a8cb154223a4b2326c982630ea40ac27b068a1c965048d498f61f28298a3a15268a36c224e2233068b668a60a940f6cd549a2b15a80cea931b14434a8ad4438e79b2592d9d91d2848b21b610da316434d3d87c2d4bdd4452a2e3a4641b4c63daa58a12c219ec1e7263a8c14598e1a47649f73f)
(k 8 12 0x12d192a924225b2162921a4a7c6889f96cbc9a94d909452ea62c87274f0679ee5a5ed2b20a6688ac65056292164a7e760f62374521a7e5e472929585498ac90a53d9624d50d40ad64224243521b5a7c4ad218c9115366ba396862d252b18233c515829f9a8b7b16572d13b0c64b53b4fdce364f48ecb51963c529829fb5c869e314554c58ca345353b6683dcacaac658aa118225b3b588d91a3193059eb50233d95521ab52f62776f96a1ac531829b1dbd9ed3b0f829b212d65a86dbc2db4d8edec66c99fd2c86a5e21ad92f6cd2c628cd9b7cb67efb)))))))
(br 171
(br 43
(br 144
(k 7 12 0x2c4fe54b34b2a9a29ac9d2d3ec529a306963056218b4d18a6cd144ecc659aa68ee1c54e9ac152a34334c5a58a6b153257c6692d62ced63190cd3169a33460b165212966a1ac1a592d18b4d16d8a8c5d1d948a86251ac16694f62a7c8a99a62ac6770f26252e1a182a956852a1a8acf48684593e8721a6352cb51a1530fa43cda9fa6cb4b795356cc58ac9)
(br 134
(k 8 13 0x2e67dd4c32464b16e72f2be0d9ba89f60ddcccd04596de49a7b439888b10c7b0e151af620a52aa4e1153974597c708a4dac60e246c9277b549de5f0f252415294be1e25f0514382a534b041582a997c3d4b390c5a08cbcbe1e376960b99c46157332aa48d82b045992954b741944c93f41b98439e49956b154a4a422d4b5f20a6244bf133d045d4ede7752aa44f93156b1422c22f2fcbaf977a5d0d922e4ad0c2a2e5ea9a940aeeeb08b95dd6997acdc32d)
(k 7 13 0x9ea62afb74fb13d6e98a27aa5a886282db354a8d376be0b6a5315f72d12f3360a14d9797753652cd062a954d978c998c161e06356b2433464ab465d0a634519211a8f66a9443d3ea9b145dd4a15143d4a65262ad6288911e12fa69958aa566897c7456cc46288f9e98560cbca87973ba959305968a0cb46691962d7c294c596bed67490bcc142960b4997887a332f8a859bed1945487b7672d1)))
(br 59
(br 73
(k 7 14 0x14a4d89fcbdb320a3ea6286a6c866dcb115eac908b10376ea7e7f7b2420dd54a8e5a4b65e162a90b154d8c9f9f9bc82845d4d662d61a5a53b4649dad642374a2a823063ab5049668cd516323356a4b5316eac67f5f21a436528c88d4144fc365a14ac14649690d60ad6434b27213fb88fea91531fd16b396bec828cd5994145470cc494d2c17b60a6c6e982a952cbe1a10d4551a5ab0460b36430f)
(br 63
(k 6 10 0x4d92c598b590b0c46a0a25a8d414dd2d860a5a8d1a260c14dda5894a0b0d22a1832f82b442932d1215271ec1468b33cb344a50db5b761e9f)
(k 8 12 0x15125a4be0a48419c759261a6c484a4cb6a28ca7c23532a18b3486330f08ea1b2d9fd7c2ce5afb0879f6a5668bbd0c96bec64cc60a2f6a1b34589ba4b5f7535982ce1f291667dcbda252c5ce2b534a4a5882b243ee8771516a72d1495989b4b6e61164ddecbdb24e187cbe1a11586a62c90b55284dc35926126243d66891828a9552cd9ab1908296c982aa42330f948b3c3e5ed109f596965ad7397c342c58221b4b64c84876f0cd90ae628c4ed6645ac4b584e81f60e3ef69f8796520ab130c90a0a6ea1a9f0a1c353f770a4aa55e2a53e7ba589f5444fc6412de5b267f5f1522a51622c37acd62033486f65b4fc3f0620aa927f1925a596434b0a9459465ac4b5884bd828c90c8aa0a2dded430c930486634fc3f566b)))
(k 7 11 0x4764aec27e96ac464c758a0a2b051546b2464a951602dd3542c50a162c6431576c915a324a162d2d3f210da41454e0ac55d89fabca1a2c3293662aed924bc2b5262e5694c497cfd772d7083f96c828c564aec608c13f8c55d86165ac53dd2d3f0d126374e1869192333d8e9432a24fe32466e72f8a92f22b199c8c946642d1)))
(br 179
(br 59
(br 63
(k 8 12 0xc119a5889f568c1328d13051b0510520a991b67213e869943e89f61cd65add06d49ad4608c182845b0c3060a0866b6ea7e9612cc325a4886d4b51ecfaf91c08d47b3cc35485ab3c8b4c8a0b340a9ba8b3a4e6c60d2d9b0517526736a5b753e5b166b589616ac1296dd4983cc543c90563c9a8b92ac351ac10b894d4165f433c8c129a6d5251acd3324d582ba83040ba55c53214b9ac14dadd4f92b1526086eaa6969367c3c19e655691b14946cb566fb)
(br 103
(k 8 13 0x4346ad4234b60b641466c1afa961a1ba432926cc860c1528ad7b1996c2565b64e5a14ac928ab53767f5f1925156a1934982834cfdbb4b54a3c21ec111d2356ad15290d16a60b455a3751d182a2cb41a41226b6ed155a235823924251446b065a6d15a6edc552930c92146ea642f75f66e7e16d731619fd7e568d86894d0c82899099a2a45bb3568852b042963a2c28d86b241b2a4cb6970525628b35a58a586f1ee8a999684891a639fb7552af20a8792d7093f4aca2a349faf632f3f21896d4c28b97a0cfcb6a9159488a69bd594cc3ca8a5a475711a44c898ded53459fd7dbab3)
(br 73
(k 8 14 0x9ab7427f7b9aa344ed6a0db3b6e82fc6e0aa926a356a997905146bdb753e3345551d4693f4b552b509116a5993e559a86d46852a6552ddcd9bc908a56c9823641b5671b8280db4554e6c6c97f60945548cc3988e8d99acfef6234a98d88d2a5621f5a95327668c6c2ce8a6c9455a88daa5633f6ed7c909b20ad9a914751b236a9582252d1096a34dac10a952b660a23a63052b061a295a28d14aa2aa56a2528ea34689394fcd46094a09c965a34558aa5bb4b16654826712a9435ba25ea96c85499586a358211a54b34294f226a9490d1ac14f94312f82aa5212962c74597b744695f908711ba790a582a34b59ab05630f23614c2b67e3c8ad32dc65ae1)
(br 53
(k 8 13 0x2cd3f0f13e61852dba9f31cd41bc1e5829f30e0a133354145355197a7dba41482b049fb7592a90c3324d24b4a1c1573023cd6870f10d828d9a7c0f98c96b0e6b4b6088b08620aa92da7e5e8d27e41512e1132325524ecc34583498cc3518b98c9374b4a8b05a5aa414b86a3582139a2d2dbb3526a31a1f434f8bd8dd292a9a5a7c2f6a99d8c1374329926eaa696af3d89f0122c1a598d3edd11a29b0d0c6dd54b2496bee7e08d37b7466ccdac65f0f59dbc2ce1e27c155830513e22d6231b766a1123456613e6560c142667e28b2f2e73f4fb7443d3e9f856d15056093f6eb255237430d664353e5b105545354fdcc9fd7c50d660cd1625e8b6491b304a19b430486994fc3d1a225c383)
(br 183
(k 8 11 0x28b2b30c4ca6a3755222ac93751a6f29aa882649da2b766b730b14c89d14554ac51a50c68cd74616a6ece44d56b21d8d2c4bc324d26330e1a1ba991333b18c4b592c354a8c4b4264ea58b74de1a34312b31cbca1ac61e14997cb5f6b32761bab16ccf669db3619f62346f0de14a6d19e0c979b3a59ee1e8b14d1832f87818d830509d408c6dd9a88513b0d28ab88a4b24c136c142d8634b6e6a5b75522ccb6a878f02db355ea515e36860c168a3061e7529a9aa960dab387a751a9f)
(k 7 11 0x2d4dd152c90a59fd7cc30a9e18469325bcdac66f052d0c3051a6488d87cae1a1bc318c92c47236d7d528f0dd3267e7d8712863276e1b4668d0a55892f569be1e8b1864b42c67edd3786ecfebe4b5f60dd95cd5432a29a8d1a1a56a587acc649ba1296ea0aa914a514ea8d2d831b7482c6ee625f431833503ab051a6d04ee946d46a661e9f))))))
(br 67
(br 104
(k 6 10 0x5da3424dbb2f0c1365ba2ec935ac74297355a95150c578992bcdea0929a5cd5bb3913f8ea6a43593210cdd0e5e23acf15e4f962dd2f2a49b3053ee6b15)
(br 79
(k 8 12 0x5ce7f1b1210568cd8227a583315e4708b7d9210d260e9e96639feac16ee614582b04dd18262c843766a51521629ec315926ecfe976f0358b7356089aa34c58288d0852da96c5649f61924f064a0a656296cfbcb88d3849fa9670860a0b4b3ef0a414c92423268a4d58233b9994315932b23aec82832c14a16290501734db9cb54282b1458b74b60b99595b3105a56845e35454689c89c99e8b3582b04253355895a28e5adda581ee5a86d35f67f)
(k 7 14 0x58b14162cf62ad423d622663ac90bb629c25284acdec3cb4a2cfc3667e316821772da9914569a59e2d4af20a708bb64a943665a13952cb69666d4511ac19f8c99789a992b5121649c2a5b0935176b7cb54b15f968d99acfc176a5629c32fb99945a84d582b53759e64cac60832cb5f61bd6a1bc6b64ab4db0d14a57cbb6482ed4b6114364852cb5c2ad868a5324273356e9fe568b)))
(br 79
(br 93
(k 6 12 0x28a44e1482b449fa56c505c881528182335cd351ac5968548a98b58b4d090d358b3b648a8cb5354ee0b731296282432d28b15426cd9226ac1314d182d2c153b4cb4dafb)
(br 73
(k 7 9 0x4b4dd19a6eab48293b6ee14a1a0ad12629ac3c608a92270a306c2415a222454a52cd0a154905a488d949a55b4b0ddbdae67d93550e1f830da4d61e908a925243e0ab120a486967da1ead34832ab531286a5b74fe2429a935a1c3c414f22b4568cc4490d1a50d2d83ab)
(k 8 12 0x4eca6a0a29a14e36c4b15359ddcc6090d15ac56493b27369515ba4d4a18d18dda54582d2cd8a562249aab4c64d462846d166b2b15b43c7921286a5cd7670f0dd95a7e192a58d92b0c59dc6c324dda6cfee61728d05cd3656c587e0c065199ee964847b4fef618a3766a7b50f1e1c46497ba291c30466194536c48f4b3ee764d49d94da5c876630d3f6cc87d0ca586d43e86270c350e1e48462dac828ad9ab0e96c1d588d8c99f91cfb26a18b35a1c3f066b064e8b2b87887e8c6288d37482b066ac31ba7ba5887cd54306e98b4d4166b4bd98c5235053ee763ec08d4246d4b829f7afa9896c3c9692d87d0cb2d2c45866982304b705a5d4c8792c3742434da592da1c3ed6431823060a22435a62c526a82b061e21f356eb0c415125c83ec3c8d1126f5698f567f)))
(br 69
(k 7 11 0x3848aa355ac90ea508d146ac44361e4845697c829a786a422b66baba5921a7b0c1726f5890f0c154c14dd61856d343746f5690f19a60c1552c3056b051a87a0a6eac6de7f0449216cab54a182ad48466982a96186e8dd44aa46eb4562931a223426b2d50a0ad95284fe1b2d70868a1a8d2962967b19aa592bb)
(br 104
(k 6 9 0x19eb54151a4e9ec6e93a0c63d9ba916789fa0b830893750537b3d4a64abc2b5c222457d4b4359e7dab4c62a452e6add3ee7e93)
(br 84
(k 8 12 0x2348e20a33e7e651425156b2b19905294c920a4fd934b119ec4fc664ec5b066bbaf86296227e6564aec4adbacfa588919a8d065469138319223466bb20a62856a35924ad874b4234c73f6eb3cdeaf2c21bcca2ec1ae0a2be43c19764b5884498d4a0c5a7b245299225a5ba7a56b519252c3789c62cae5a3069de1e7e6511a3786f31a259e8f09aa5a6d628205425f98982194a2a254a708b98b9b16e2296b9b168a652428925aa9840b1419dec90d7e963572d0c317e5ba9a1ab59e2242424d1c59ead318b505add14523aa2b656a2d5baa51425a848cc4528d31d6eb3c96bee7e93)
(k 7 11 0xc94154a7b0199951a0bb32d2d2b3dabc192cf528678cf52ad6560668d1bcca8f1b254c57d433f196e6306c2384509d4631f73f56a4c14b2d0b54994ee611ea5b0833cdeaf0cf629c293568bb11e3fb0c2855e47b3e562d48e833d1eb59aa943f85aa7eb12951acd15a28abb528b129495b3d422c45d66a25b5f52e52cf5a867a9e9387b144785d99eaf46b264281)))))))
(br 187
(br 89
(k 7 11 0x5260a6d9cdbc8d89ac652dc1d0c5a86b232cf6ecfc5a9356ea3696896b36864643ab34b0955bdb767e6f19a0e6b1eeea625b538d866c648c982b5132498cf131bd8ac66dd9fd7ca99538d90d17b97926cd9fbec9a935c197b292b1149546f621a96df0f)
(br 134
(k 8 11 0x4fccf1fd32b513f2182a33f2db059ea52964c4da4fec21a47f9eaa411b0f60852b055243c9fbed5a52ca9a7ecf0586f66f43e5e43d82a55aa4c4144b4dab56084c9b5ba43c4eb04dd10f16a87985824321e3056a9352857e7f3121f2f27ea9cb44b52f9f85b27ab543ede4364896abf531521b2c9348c960cfd9e9b13f0da6f43c860e24db044fd8210fa4a9bab97aa487ae4b620b3920a374ff2d18294c3e969f)
(k 8 13 0x5693912f87a7487cb562dd091a58dd2d97b53c0f33182d2e1ec11ba162dd2d893056ead466bb98669311adbb6f1ba93a59f73f20a0a35be5f05878ad10f3ed9aa504490f28d4b71669b243ca1dc450d4b2f64c165a1bc6e8d49b6334b16a0b6c1c6847b3cb8a95b32d13e7d88f1823753f7929b31a597b58e5f0f9a86490c475926eb3c466be358b516a491bb5167a3c358c921a7ca98fb318d6a31ba5a8cf1d4661319ead4cd262dd379717da4e7ea91393686d268a52d6da1b45adb68627f7321f6f1fc588c15295f1538dd2c6ecff3aa1b3cfa4d416562dd1626e88e8da595ade42375f26b4b5ad0cfb4988da7f731bb4b43c4d457474a625f0fb8894d2c8ac3cfa0b687d3d3f20b4b35de4414b641697433ed3ed1)))
(k 8 15 0x67ad4c91621632d5096a4c496b3d92c5131c7a5e17cdd0e15da945fc26f52509145d95a5796b3ea61baa59585284db24648ccbebb11ecf9f93516a6ecfcc93849582b592c5386a61c2bb9f864cac304cf9a9c3530c95dcff7e5f0ad12d67a6ea63265609b47b3e7e75296060b3cc4aed4a51994ad18a4b59e9ba98b5326577d36c341771d64846a849a945b59fdba08aa34d6c90d94695f64a96421455da3454d77053745d936afb2498a7ee186a2c24c95ac4cf6e8b5908a2cbc7dd3c3265e3ee9e8b25e7083ec14fb9ad4e2a4ecaf3365e50d4da9ecf04768a9d6490d5aaec6ea327da4e7ed1)))))))
(br 108
(br 112
(k 8 12 0x119273050224a59699248ca1246959cd260aa9015f26a5469650c1b6904a0acb933295214e29d772d2558a1234994a24caba2cdead66c841dcad0779bb0652252b2ab662054eeb5f91cf42a4952b59e2b583370792cac94acc6420ee2ec556869aab5160bbbbcf44f5776fa9c8c153535d93750c2a5775356b3c56a0a62b065a5545cb5c1d43b88b9ea555212a7712a62cf54ec90a7328da15191a5e650db3d46aecac955909759895f127752be256eacf11635c69499b6ca4bc5656153a344beb29894435c69499b454976cf9eab67f0d)
(br 100
(br 134
(br 98
(k 7 12 0x19c54a3c2066eaf048efe47d5c468dd47cdd5e22a6ea8cafcb95c1839fcf51e152d70ae6be5d4612f439b481579ac5784e9b50e178ab9aea30a598eaeaf2bdbc15f53ab823d5e570da6f9b84acf49b43aec488ad26d321367b5493d4a86357c8736843d219e98c3dcae464dc439b44da562a4dd2311d3189b3da6452e7a56936870a221cb389263368a104dcf493113dd7e7ea7)
(br 84
(k 8 13 0x1d40878331a3c12a4931a9cc3ae63a83a96b5925aa2cbd325f16f29d320954c84912a8b31a9ebe7b2de2b36f159b7db44aeda9e959b7e553216b4b43e521ec4a85756dbebf311460af574dd165844c4ab7743c3ba7e4b27e87a6ebb98d4e0aeb79dc242573ba2c55caeb7abc476d61212198c7b286ea5941a51ac9916431eec2a7af8517064cd84596c34908b06525517833184a98746d853321c4c8c948652c277094d851657cb8b2d15394a70608b1167bab9dcd70b3abc8b3b9ac2a6a5b5cb0d5d1657b7b742355e1951e27e9b09d2355e4ac394dd9cee0d28f11a234eeaf0de4f4ee9b9b89d0868d11a56846c84cb452230512146ad415f219ed3615c91921af9250f34a554ecf)
(br 77
(k 8 12 0xaf27e2566e670c157d5a34aabb056a7705a97c7b2be0f29957d6b773bdbc5790e26e731829d04aa36be7925657c7250ee25c5799babceecf102167a98c119a1d2a2040cd0e95bdaec33d15468439dd6a12f60d244bd82994a88d254a988ed567e254b78743c1462a2a663608632e27767cdc2d4959880ce3b2960d2ef62544a73605e63bbd2c18ecf0f4de8613d4a8889267e7b02561e7756b3c18d0e25a1cede7b4ab06bea7)
(k 8 11 0x2bd611465854e9504c9df0a9e85191e7721c43a9ec2b50a34a85948d4b43852d4e8745ab432e54d2a775396127a9d5785be62cb9dcbbcf491aa661d856a0bbc8ce3611534750ec126e8e843b28a7bbcc55a6325e28e6e4a52fb092926e6709fa2d5e7d3284dd9e8f242a70a79796fb9a965e66eaf3b8d71ba2bd9f3713767a9e56584a5ab53922a569239ed64979823060729a18ad28c5695e5715a578d61dc8f2bc878315a2aeaf2b8af17dbc21d6a5183bd9d3757b3c3296a44452c4850f612dabcf643caf0ca5a9b451457e1ca29a6c21177530f619090e462842cc844ad2d4a5215a8695155f6167a9ebe8d))))
(br 129
(k 8 12 0x14618d4f110c55295f8cb7413f31a9d8a2aa628a75aaa33f14f311652aa9d2d54ecf8c822caf97054ce51615fb39dd378333dbb1d13a21dba52cdd8c822d52dd14b4e9bb198e84a9524d86b51b766e062d548ed254b775a41ad6f5185466e774db765e136c5232c133e53050a528426e6b33ab497a629bd0c3756213746d254156c65161e45bcef9b2ae6f0d737518952b498894ab66e6346448b14218a1ca4b2287492531958a354e4dc55cef6f16a628c54690f56a9d3715)
(br 144
(k 7 9 0xc89125acf42ee5a9e95259555089cbcf49683ee467aa99fb14624a2ac6be08b31b2898d956a2b52d2629f88514e7b54cf58b1913d3393643c3594b37137b6a6cb8846dbe77195682cacaad165569575bc679ec6462452d067ac52aa3133d62862d1632189293659d99d59b6a352b15)
(k 8 12 0x8eb3c5dd392556225a9b59c4aa9c2565b376781f4a19ccf49e8953bcb64705136588991ae63a88c530628c96990af239ae3b98cd61dcc9acf376793109ed7e631d23a26e5a0fa5c4a8d7cf6a74de7ac5888dd03d8c331b16e33d12a62895316232d2ae48ea222c35e0c314d6a718a51af85d6a35f67c76333f26e519361dc54b5c2a5ae5745898a942bcaa9de6e6b8aeb7b740f61f4c6a79f9830a36bdbc629aeb7cf5ba29c8d5442ce774db740a52ba8dae4c4a553b165a9502a35f3da9e7e0b21ed4ec59693107d528f6c58eaa6222622556a62cb49f8ad45c745151d96cdc4788f5391d0a295d5a10cb895d52dd45b5e332b))))
(br 103
(br 155
(br 134
(k 8 12 0x1536b054a8cde06954a8cfe47d8c2b260aa28d969519cd4c545352a6a9378569bd2609aa549ca372e6f578952a51f3f23a48d53468990c68d0959d52a0a73f0a72b469bd5e2a57327f3d16b2b478a914287ae42c8b927288d54eaaf12a60c304da4ad4cc1aa73946aed36471462b4dd1d8a33189cd4496cd490dec2b65a9cd8ea658c46b26bd88d31a8c2a67d5d9fc50a3e56570b2878595788e98c810c68d5a8549a28d56a9c9a856ca53596a0a0b2574eaaf6e8444eb392529acac94ab459e421244989f799fc756a0c18ead454ab41b319a35721828d56a6cb5943bdb6e474b511aadb3a9e1e77)
(k 8 13 0x8ccb4968b387f26eaadd88843d6256b749595d87ad42572d6ec445261f0521e5d47629c7749843ec3499685ec5ebf831d06c6ad2f70fa1c566a26a88ad48c8b51768dc294121f3549c56429521e958a0e4c9ca62bcd9e7e4c53d8882363aad0759f93f9a8b996ad4958476f393283519fb7632091d444b6a6bb476724b61f4982aa45392657a2215a4d95f196e89309fd0d1a24d6b1905a9de7e4d81b9bc77112489373957b763a26c2a260d9d3729828122af29ece98e14bca6250a4c4a86949c64254e60f25a9cd4e0eec103fad4ef634fd274312a5288e89948abdba5388795a7915edd3ba6e2ad1))
(br 83
(k 8 13 0xa52c4435830f10359e8686824562ad8c90d2c60a790a52c52a868a52066743e0aa122a1a31d2070f82891c54475530530e9591d82a470d57891a1e951394f54387842885afc8428669948d19ad86470d23a4a90f5de871956a34a990d9f95321a31cfc54535a990d455199f91f0e9184688db7cd49a89546c550d23286c14b20cf3508db795e4d51196c64236462048dafc36562868a92386a355a4ac285021551a39cd459e87150b3d2d4368c143d93d26b2b50d1b0d8789fcf44995f48d0e4851a7726a46a3210e710f62da34ee29687ab3354654331c0c26aad4391250ca1c641990f0d46b44468b124c50e1a50e328d2f8124c68d0c619c1990cee9334aa63ab5)
(br 67
(k 8 14 0x1762c4a5a7eaf6e84e56256b7423d315dad6322a6bb16fa9ce60a4ed4f29e2b49c9055d91d23bfd4c286e22a6a7de6733f8a8234cf152b6429511d1d44aaec8f08da8939161a8cb57b9adfea61371d12abb0ca26a8d969ba8f9fc34a788ecf4c2a973512a1b4b74f23a238b531cfd1f032326e93f8e84e8cdcfe727522a8ca455e16b3f5d94b40cbe52c465ba8aa977b21a909051053748e4c59dbe9421d4a1bda77358ad4efe27a9cc741bb1d3e905374b379136a1a7b4417387b0a926089ad4d3f8681bd36ad0df2d435424d51d0ad34456cb66b1511d9f88d50c58dab9ad4e5b0d5a82b447c3963b9c54296a1abc57cfe3a2b54309dabf0eb9cd62ad11398ec0c4e4ea8e91d9fa8626a751519fc756b0d6e881ca52d03462b535d8c3a96959ccd60b67)
(br 59
(k 8 11 0x8a81fe62dd68a1aad14b2347f6893f50e1ab510d4691d6e9354754331627f1924cc496a1f0d5aaa42b46a293050fadd5488e905ce9f446a0b4310f4748aa3aad6ecc5a24fe1a9b2aa2467237820a48d2ea339172c99494fea31d548b913d9fad61a8f13586868846cd446d0e1a9b87823cd44ac544684d67e8daac341b66a8ea2a272aa9b61a8f23a8a8556be8d1bd0f86a4d6a1a281d2c2566b3f15f2b1294d90f2566b1503fad456a6ca589b9fabda2103a8d2ca8dd49fa1e14b6516b51a5ce5531d02a67e935a8754748ecfc218b64fc5bb9abf2b57c35ba21f2910f5494386cb434696346869690d9cc760b67)
(k 7 12 0x16a20a7d50a3482aa41426f299fc2352a276416a69523854994d11524ad1a5b3d8950a0aa6634acd4475ba82aa44d5054a905549352a2cdcb53f25b2b86a34deaf046a54a93290d95811a952a65a654aee612d86cac234e665239031428116a6ea0aa92d83999454a244356b2b37a3c4092a21f435481cd6a6f08915286ab61f433193b0dd8e9762b4bb16a6edec675f12a688dd549be7e93)))))
(br 82
(br 130
(br 104
(k 6 8 0x28633cf429e8629c93b3ca44d88b2b85de974353c0c182b54dc542189bd0cae4d8b78ce6314131964a108b468b531d0d4f0f)
(br 129
(k 7 9 0x6e964d71299ba3c4de7216e3a9b18a4dcb60c594cdcc6614630b260a342caa51628c8e877879ae8bcb95c4a5ae21e77252d745835d171b21f2f0d79eca4af6f1424e4a160951284b1a486d142c71362851ab19e92914b948a898e5f0f4758aa7)
(br 99
(k 8 12 0x152b12a2444444da8d6b81f65e0ccda9b135bd89a99cda8daa8878795da6ca9161408d709361059499af3958a36929507749b741a8bb546a635c49aee7a5244592633cd42a3ada9853c3c96adabba48934e45391649b5c4592349aee6a6546846926bb4da84a098216c8e9769b21ca5a4e36142932ba9a846d4541bc94126a444b351c299488cf44c9831d1420fb515053288aee5a1cc6307d2fe652843cb06a253d3da0a4c2838752c17cbd4e175266a251284c149a6e1ec5)
(k 8 11 0x1111159ea851658582d718d46a7a1429ed262a0428d14c1aeb3a36c3492ce185a8d4d36c596aec9e84f563618a955a092d30435d67b7aab61a8c3c06b9b1a99b5622c35350d265a342ce9949192fc6d54409792cf892ef6f58d251a22cb12bdbb3906743dba4dd8a13958a54a0a728908ea1e8913943d13372b8a8ce56733844c750f3b9bc2e93222d6746d76174a8a661e03d8ee9e954479bd2ab19c99692a9))))
(br 138
(k 8 13 0x49ab4969545da6c63b14287612e29dd7662314aea9f3526a8b909350c662a9c3b8a198d4e9b819e416156e56a65267a2933d878b915b532933d9b8a4a565a09363aed3614f1333d9aa5421e93398504ce5743b1d8aa103071d49cdd0f68849b466a29c307390fac18eb4536b5058d842ba932d045cb577414386088b58d267621f3b26a4a66e2c2a191860ca53b87a2e4215c29e82870aaa933787ca6064a48713ba089de1c8e24cb1378329768714fcdca4b72d087a0a522933954e8621cc54f4a7d244fdaf619ac8c53e525242713548537939dc3d8e8d)
(br 136
(k 8 13 0xc18a8e0c45d7ef31d1766693b10e9dcfcd713f0da5de14c298ebe9dcad2a1ae066671cd773b1768763b14176a99e8a911d54cf5120b198e3a8f5bc54aed7214e98cd429ebf1d68ad4314d75192b3455e4e419d6b9bcacd123c96847964d73191a8b18e4dcc73a97131c81cdcce9b07735c8f2a833a2caf468c718f2d40d8a57c189b16437936c7116d712a318af46837cacd76295ede35c274b24d88ea6d6ad11aea5839d4c339233f37b1d26dd)
(k 7 12 0x2873968abc145a1b46e22be6b8a379a0854dc46bd7ea24ae528b15226e9b18e8b6892b1164dd36d19488f26c09b1ea6539b39dc81916d731ea240c1f5434594357b44a1a572911e30c14672b14595f512be0c9c89c9dca235c774c8d72144e4ef710ee632667e504448ca43ce648a640a37144828dc5292e294932d73baa58e131626ee77296c72a226e633f2864683ead5362525954ce5a293))))
(br 88
(br 138
(br 154
(k 8 13 0x26542ad10f5390f14933ab66e19c3fa6c87143b4aa620aa13da9cda21e9bd0c5a9534ddbb3127ed73bc0c3c91d5a84da65ba43c91ddc8e95b37a184dab4a717626c7f56cdd42126cd07f9b89b9be1ead13647526ddb3b44284da0aaa14685ca34878b0c64936ba859a0b2c8e865fc13d95ae8d2060de8b0ae2fa1ccea156b1c09b3695edd3b850d536ed8468ce450e6f19c188d17235e468c96a6d0ad35eb22fb672a7879cb746e95e53e921bb6735cdba70a7b6e6d2ceaf6edc50e3746eab45a942bb0b1cf6c260559c1898cdee30f4c91915a6b9bc6b96f87d0ca98c735c96d9d1b39143a788b31eb24b537a9dfe764649cb7435e7a5251a055a7ce5bb810d7a4db46b8586725546d160a95)
(k 8 13 0x4dc21dba82c0c4a86f568aca54b60fa6ba3b4982b1c9b860e7243b75058188ead50516f98a3a61c6f5a5379cb75a21324ec995aa5446cfe1ed4f031396e90513936a3ab5376ce2b4b50fe49b76621b4dd10ead50b46f69b14e414cd917299b9314e4caa6497c161e2932343c7f0959692f4b496ce61e5253954e468d6388ec152908b24dbb3904152949d8e6e0ae8b879fc16b1d9b93122e1e9b68d0c9fa762b48729e9b8871765695eaf3b4588755c56a4c06d56cbeba25456a4eaf3113756a1f4319a21d5a3344dcae43ab51608756dc67ea16886ece49c94f69d0eb8a0b4105719b499bca6061b49533421495829bc1b52a22d9a28c398672fa2cb2a1d5aa1139a093f1ada4d96762ae8dadb499495d139c3a374982a358f19))
(br 130
(k 8 12 0x11b3516d0ca46d166a2531d81c648e8deaa339bc89ece52a50e320770774ece70252539a2a566a5443e91dab94e8b6893d05f146a349068a7b5d23a474fb49a882370266d866b0f27a07db187d52cbf3da8836a866a2925263a8d2aa2928da8b36333963c8c166f219ece2a37914b544ef674de1e11ed71ae10433985585ae55c08d75be8b390bc9570215fc0956a30f4a9670ee4741f4fe34ca5170f688147199ab5c37a961f5459794f117458cce44c8999e85907f4d9b459ceea99cc7606dd)
(br 140
(k 8 13 0xca973550db35252c113daa89dc852bb2cc494849d7d8318342a73233045964652582ad46c744c5659589daa67e2769d12b53abc14596d846ba63113d881255835f0aacb443cf67e254d25e4412aa50843a9daf3fb687521d3b989b66a0e2329d460c0c9f9114e662d18ead48e8ea2d418f3b4595f52d262768b24ef33526aafcf4da093afaae7735c11e76446bea73d9355c53b08b9a89c9af359dc84aa95f9aa7622ceb3f91b3435e7614b6bca4968aecc46bdc4aeec4e22cad79c9444c4ea0fe44673794c50e4ec43ef2759ba566a95893075bc846de5266b1524d93949cc42766b4c5162726b9fa1c11db2dc672126879fd5c4988b4fe8698cdda24748ea72aecd415a6b9b9ae54435f333528d7c60d3650716af898a73658e93128657c26cdb0fbccdcd79a9d422cd63fa1e06dd)
(k 8 13 0x14b19e367f4dc5e6721c56a2a3a51b45feb2676a27119d388ce9c40ef67bcce4cb719aa52302b8967a08d7a8cd423d2b3f926b54caa410f35117973588da82266a39526b7121e6b8b8d96cfab028d453645e5cfe16b3d4d4b6a6b3906bcd4a24d4d751c1c0c3a82a4ab351d516272d19352d4a27f4d87f2362a67e65272b549b442e59a1b435cdb350d71ae5f65b5f26a6d4acf4474fad126ac11523444ad532daf88e8bed11766ba566b315a8b78c0c6d23551952a88f8d8939fb5c2cf7d554dec394f16f33d9cd79dce40de2be0e6e19c3fcdd3615f339b403ae0e5b553fcdd172b0ee0939ac767e2da9b08719ecf359cb44ca8d79e88ea6d6a23b831518ea1c8ed7eca474d726e6b9d49b88f6ba644fdae879ac0dbb11))))
(br 107
(k 7 11 0x4ad374c911414994a84a98c4310321e0c0830d4c84c90c634ac3cfeb5086a757254a2c142c511b0d54a4c91929414376969f96c6e8ee9fc8c4fcb61dd3f91e5cd607edd2064ac95c3482c0dbb371051bb0da9a56243573bc8cfe27e1165f1dc174b0dd2b8fe4553fdfcdc9f886b74ef234985a9ba3760b4b0895a9ba1526b2f94b2b96edea3)
(br 155
(k 8 11 0x11d6ea8c21a88cad1d6edc44e96a48d520cfd9e1add51ca486a064e51d51953050afcff160eeb527ea9bd88d18b91912a94583a810d52b58e922775193f11657105a588b27f4b5481fdba9913991c154677dfa4c4995e20695a8cfe2bc95a062a5167f2381d56a9b0dda8a56a30a1a1aa99ca4c264af6e854c167220aa98e9acee1530506ec660a869d4919bb2b4742a5170f2be5c888628935ac444856a50849ad6226d9f84fe42b51354a916af8a9030953ba6c81877255367f24c4a82c8cf8955426712aa95c9f9ae1aaf6e89d08d458459ad1ea10692c8ce2066312a774784326cfe5ed26b513512b3a90d33a348621add35abd8383)
(k 8 12 0xbcce50f91c15211522a4ea2e51e1bd470312b1fd29152b537622829311ba4e50fb090f4dd0c3763b3f0af479362a4ff2b8699c8292248e7209b5a9470313f5aa0aa98e881b74222dd51837606a3066a661ab53ad5454a869f93f5181b66a7537854c1491103828b5869d6962a64739bb8608eb0d26233875252958afa52938ed2c4996f9fd561ab507f9587f147038e8488b69927e35abc4786d4d81d4da9b4994b3fad61add16a54c16ce77))))))))
(br 112
(br 148
(k 8 11 0xc525abd26a60a1e5242ceef3596c6452846d6432d3eda52c2be4eaa53d4913756a9f55175aa94b3d247355e89f13e851e408d56d9d0226ebb598a5b053f2d0f33d62c84ae8b4961c1a936f6082b6cea70a5b08c156b5e965742759f512f2214ee52d5ac19b860a94208aead15ac5282a1857aa98a5b296978b1da66e7f1ae4bed22c73759a46a3292165512b421582779bc3e5a27a6b8d114160ab6cf4b19e52865314a573cde59c346cf7f2aa3061f6b428c1a5cde430d)
(br 158
(k 8 12 0x2d2049acd9b1948ddc54b5c35c9ab16a231492a4d46152bd1664bd7b5114ecdc68c516656962ab859a454ecd8c81ec95c686927daea9151a99462c353c683ddded3230f2634d72eca7548a766cbe1b3f2329284bd3755d534982ce4636a65644f8c6a39f86d31453a92b32ae98a924be7ebd8c84e8abaed5349828177b49953a0c2296d2bb36a645d85db16b227c4156552aec59b16d2791055690561c5d4ea55e0a7fb185a6ea75295aea986cb42b562165505761775f58d5539ab85dacd3f2d7cf27ea9d2d3525aaaa72b19b8369945495345a9454d5254d4abd024a4dc7cfd7ab10935e92a29a7f2de535539fa453ec56b8c388db7cec57d1b3f2765957311a5d9231ed935f9fe8c2a787af8bcd4e7f3513e569531536bcfe4a54e72b113fa686269b3fd39532733fc386270f3f9bd2d4f21)
(br 168
(k 8 13 0x6bdee7f253342264a8d93596b149a8899293506bcc6a622e7f25588a0aab25668a32ce9f057538a75e8852cec14f82ba9cb30b311ac196a7f0a6510e0f35d9b82bacc4dd829f96d3c4fe4a2cc2ecce305ae9ba7e5a8962c8497a6a4dc7f1466694f54d24518cfbdcd67209f2ee92a918d2c94613ac54f9534dd76b396c1429e1e1829f0b34cae665628572f49f1825082a64b3f157a9cb483611664b5822828285220ea45051b7954833cc1a9cb4439af3fb98468aba36473f2a6a5cb6c26508590b45770d)
(k 8 11 0x11910f86b34868c2a1a6d2262227cb34d6332d13e2b4811469f23627cb996e154a26e7f26ead26ebb5991b4ec30b894489f5c82ba24ab984790b3ab93e332da68c9254668935ddc44994613f9129d0ad79fc8425a8d19b90cfd26234a9096c36eead20a4fd2dbbaccee2cc2a55a2bf8b27eb3cec0caad39d4e4b2127e96890b250f3b8316433f56c354e1e48789fc36d2a900ee56ac6a6b382ce426e7f14e9bda566314b90fea986cb4c284fd52a72729d93b9fd9c235532d568856285dcfc548ad43d0b3786c86cacf))))
(br 110
(br 138
(br 140
(br 104
(k 7 11 0x2a26b15d9fcc46793f091579635115f793597b4ed3f98a1cc715e2bcee049dfe835d0ce49d466219e9927c4c867a649f1de142eb714e6f613e77b1a4d662cb5120619d276321e4f8fe32b635fd2643d9f5da1cdc26571948ad828a1a749fabd9227c7f13e9e8710ac7f3ba4d7a22c9309bab526b3030d968b4310fb789f13aad49cc56357)
(br 129
(k 7 10 0x2f68731272337439bac418cbbe6e864fe5a2af0f2dec3cfe635927213258ce4c99b97330aa1cdc16305272b1a666fab358c32ae2af5158e6e19ba1cdf2eb13f97767d044dcea21e754f97a21c3190fa7b1c5fd0f2b96113f63358b0c3c2f53f633fcdd325dc1773fe6e86d728aa795d58e86163265679728b83b0cdd6335)
(br 154
(k 8 11 0x915ede53117a87098c3ccd848d3ef771ae81e491bddc4a1c3ec21169105995e47358ad3fa7ec7370459fc9348898ab53ec726e286d7598b0af6236c73721e3f92343c5855d9bdecaead2c6af4f89327c2353e145aecdd5a5716a3fa657ac118a2733f22d7a53c9fcc6ee17b632fe22e860ee4cd8d66ad12a3b9310d236d0d1653cb183f91f2f4359c3c4fef63566b24efe5155d8781b499b0acc66b1428cfe20a6749d0ec69f9b81dcfe48a4c48860a343f8da93d0acc1c4389b4c52b2592c669c28aedec668eb639ba7daeb1)
(k 8 13 0x91b044dc9bb5d3e568adc587f22cc10694c65eac9e4488d743cb8a1f372fab8c8c35f0f59db9b435e862b66f8b08ec5589590bfcf64697dc445aa226f51b8937b1a7c1232345ab4949634b55197c3d32bd056646935e92315a2a3234fdc433c939b98e2ae7705111e6f974fd0448eb22467227c27c8e91b8af53226433c93a0cdc24f1648ceed71ae2644ce5c93a089935c24e8337091eacd649d5ee29f04748aa29d85748e9191898a8c9d8ae91e4649a46e230e8709f23b5eb2bd5885cdaf6f05192371a88d7ac848ee39716383ab9ac21d2f5181ad22c54faf5933f))))
(br 104
(br 168
(k 8 12 0x10f09bdfd3f292f629f6787ce45995e4dc9babd3e126b31269f5e867abc8731d2343c5995e15c934fcde866304ccdc9f59848a643589d4c96926eb9d5cea9f13233c0ea2d439ad22c957849acc24d229f5e89b82bd5f3a7d2ae24c9f9bd0c2b90f27e6eb33121eede6784e8dd2619cd767589c41d4b7b24a983da466ecf5784fc74b794567abd629b1662a69902bcdceab34f88795d1d10fab83ea666e10e99249572f645cdc872ba7d7a36e570f24ea640fb374cd8c1e6d262e521f49d4cc3c33687d9e531d19e66c43e1d37a9ce5627f)
(k 8 14 0x3ec74099b3a869e12737abca42c4c9b79261459babd9f3116a1fc9310ecf19e1112667a855a26e7f11b9c9f43390ea12ae6795726f533f86749cc5637b0c9be97fb4b3655cc78789b15e49936cf23a7f9b8b12243786b4f937b197b31c57de5898ea643589babd9ec9a089bd4c5780ff37a995c91a1d7b7d116578cf4ed6215c98a46875ed94678994899b410993244a8fe4c92343ac70608b2bcdd7a12643d9c2bd2a3fcdd9f1d9c89bd5d632c631c870fe5bcd9630ff579bd9e534321e2c456922589a6d224487d0c26f714fa1e5c6d35d13e8ed4d320fe48a7c1ac7f4f867a47122bc6266ead2c61af569fb4a6682132274c1bfd3c5153e4dec7439489faa76153ca7ddc33caf588b10d69f091499bd0f3b8a9857ac7366f0d62d95337e1d0f6707556b1e7335))
(br 100
(k 7 11 0x2197198dbc2248da889ee0d31a18cbd058a6b09f28ce25651da189ed0cc59889e9c44dcaf43087628a367cc6a6bd14311aa1e5cd62b450eceaf6785e895112bd38d449b887a6e57cb88767d0c9b9c9531dcc517aad2e29b98c0c282afa19410afa0dcd8a05f6f33d370d)
(br 96
(br 148
(k 6 10 0x3fa7cae887d9d435eb1cb082ba5a5fe0a9fa78b398f4f878a1a9ec79190f13eced848787721e75b0d45439bcd4545559b90f5e82867fb0c8c1fc3fe5cee4dcdd3f0d)
(br 156
(k 8 12 0x1d51d1353adc43ba6e990d79a89ac3e070507f4c92f050decff3582831d1b3f18f359182b58e8d20659e6a778789fc743fa07059ba7c1fcee30b37a184da7e7e4144aa3446897a870fd59ac878bdada87a551a4de0e065dc5993e10e5991f0e1de1f67069b09612b9718eb5e6ab12a65fe9e2c4ee4751205f4f0914f961589dc2d8f230a251a434474721b7bd97dab89fdfcdcee48d3744d4cfe14254cae02da7ea67f2353227c43e8b8526f618ea2487a6eada198748d4f2b22447f14ab4b3a9e31e4615b4f879de6abd)
(k 7 10 0xeebd10fa196130eab96ea62770f4994321e93d589f1534fc144d50e43e76b11535d66abdb7d6423b533f849dcc878a8af66e546e67f3b8b113e27ede7f24d36992ba05b4fc166a41482a7c3f8936550e9dac4b22c462a7d122449bc744881de6b998eac4b9a469a8898eae210e3ba4421ef2448ef97358a1143973fa7d3341)))
(k 8 12 0x43a0bab2cc5c505b799f0303695e9f9a8b89365c50e32a9f82dbccf819e49a95a4fc67b324918a5be6a9126a81da4d22cf351ae3bacc4389ad86e267c0c38a8615d0f9a98abd3cd642e6bda9a0616c4d89b56d9c56e1d0e43c9faa6546cf350b9d4d7a59e6a7f1532e73f59e6a2ceab9fe069b3b8b51fc49aa221f513f9dc398fead19e4d5033ba6e6e9917a61e7a2b53da189550c9e8774f6a2bd0ad4f687033f854cef034dce4302558298a29f0f21e546f7373141de1e56a649b98ab329e53d43b39ae5ed612ff4f2c7439ba7e6b29)))))
(br 148
(br 135
(br 134
(k 7 10 0xc51869d12b5084dcdeae20539263992bb63a6898a74b0a4e960774989d2c23ba4d4ad726e32e774ad7a4f9fea2a907f9587f4d84dd66c32563b8cb9dd2b54a7d3a104548a8e5d7a77062a7e969b49b045453e5459ed1)
(k 8 13 0x55458d519b88f54447a043482cef4fab13baa4314314e37154426c9cd3d276754b1c608a2a4a55c3fcdeba1feceb126e4dd36cf54b440e235ebe2653e9d1374f9a2cd5894b2a24ed3c628b124e9e2bf713bd9c4f89f6284da7d26c72baa8cdd52057266729f314c48573153e4dd869315fb8a461dece2beb36b9519bac5833508929e53d4bb8a4d5215155d375899ea90fe358549acaf8a9a89fd6267d9da31d04eacea266885262b52c43487722d2daba6e2da936baa4a78bd6289327d32c71255496a67937125458929dd66b127d3ad1ae8aede427ef2576634b0c54fb1c166b1b7854982bd31e96d711e5a55d6dd1652ef61674fb09313069b379a826d3ec50cf4c83d15d8b370b14e89d458af9fd6f51b5e5719))
(br 150
(k 7 10 0x15114b4fb14a094b5b50252d831d16a2d4fe5458e0b5ac93d6d060b153ec78cd74639715994b099a198ac72c6b4cdd3e13a990eac11662753eb16b8b10c7a5ce49db5c9d851d8e6e232990a1a7b1e969f88cd46085466e9f09fa8a82d7548c12a2a5aa40c14fd466f973b8528eb391523058a9f14bb796f6293767b253652c5ab04295ae246a595d3ea933ec30d)
(k 8 14 0x12f2eeb3d0c8e88e9fece63d3c68a566b83463a9363951167a1c746baef19cd9bc1a295e0c56a228e9dc5ea1ecf5f26a2576f6b8bd26a33b441867f95c4424da31db387f24c59e3aa563d2c6087d26e57162595495113e2976749aa58e0b89c4ef6709f49b1c4f84cd9d2349b040ee9f5796718213f234eb5d32b19a8c73446095e095d76ab9b4dd1b6d14f59f3666d4b6395d19bae8995ed56575105ad9cb3cecde24c5be9f7706b33d5e31c874cd9e97358889f2d2a0a969330450d9a2ae6f2af4b4dd52163a0d0c1625ba1943a0e6c033d9687ab3f9ab498b567d2c5aacb37b3b463a1a3432ae2651d4d4474179b23a6becece6155530eef4b02f553053f946152775acdc2bf36a18a1abc2d4b3511525ad8e6ecf09f5deaa18385828d761868a94a09463456b85223550a3c2937059ba761b39)))
(br 103
(br 155
(k 8 10 0x4740c51fcae5b11096d75355994b18b47966770b3c9b16247b7b98de7f192620a998b261a4fc218c95795ad10a9ce67e96cc63a31468ce41d54264cb6224e4bbc3cae93a0afaeb46737b21e59cae33652ca9aa7216b391670f868255226f1dc2544aa44b5c485961ce4b493986850857589fc3f9469d2d6572d8890f1669cb44968b8ded672b17ba086b588b312251139489acee1d4b54acc929a588a6ce58657682911bcfe3351)
(br 67
(k 8 10 0x9cc449c96a4c963191930d23a27ac54e5922733f27216b3fa8c76224b49cd742c5225acfe32bd26a235921329ccd6220b5096b147cfc2c51f4f8cc0c3245ac754f9f91916b1d13a9b1639aa3223b53bfabe72d11039c9518e824672a8c749894196a730d6482be562d569546730d0a1ce4c494335d455e313515ac75a216a69095ce66ab12ba224c9968a5cd673651395ea062072da585e8955ac767e12b1d5bc58989579643d955625635d95d462367)
(k 8 13 0x12d2077323681868ce7365b068c74c9a884b5934123731afd4c989598c88cad4159364652691a8919103a8892a4632b31529b2d8a91525a911b191d19a4c545221cc5bb4a6ee61529326c2a5222b0a9368a95a8a8b44389371123a546e319488cebf3f0913449aa0aa9988a93e9510d62b4a927eb598c645a8b55ec45262c42a33f8caa4488931b911464b6bd47d2c4c55e54da22973182825a9558a6e22023672a9579714db242be3ad126a4b4958d1a5ce53711b282fc7403954a6c0e552af8eb248693915f4b0af4896b3f0af12224aa67e6b8eb440ff2d4e6564ac9b5cc4ac1379724c9f1d48d7e7e2d52d4ae9711a88c92963167f111394350388d44297392b5a29321a4d62220686b249fa72d10d19c98b11b28c90952c6918eb442569181895a452b11a8abccf67)))
(br 98
(br 168
(br 140
(k 8 12 0x26f0f13f2d0935485ecb53ec7054b5c15e9b378784fb5c304a94fb1c5bdae4466e3d17a2f4a913ec2a25ae306cbdc66e2658e5796cac31d364dc54b5d1e6ad3e27cd7040dc53e27dae2fb789d17a27c99ba8a3a0a44534cbd166e43b2463c74479462445493c9d4fb5cd608750732a5a442450e63c744f97a2c4bd54b5d273f0a5a7c358fe8f6b89f6387f0d6cba7c9f8d63fa3c102a94fb1c12122b287f60ebf371522a5465ac50f2f654fb5c7a1666094d1979bc15529f07b54b26ea10aa927c5be9623e86d714392a6357193bbaae28d0f0c6cd9ff560a96ba3c306fa9fc191143c64abcb284eb0eb29fcbcdcaf03)
(k 8 12 0x166145531d0938e89aa6495a6b1d96a7c35b249a89b4f6062d495b04099d59fc9358aa4c98e89986cc42569f6082ccff2b4fd2231c2f7132b02f58f595a6572d0955a82da7d8209d4f89f5e9ac52d7a9348cfc18e9f608c725e9b9ac5e9fd23034492b1739586f97b1c4884e9fe57370de10e561ac938ecfc238b71b0b5b383fcac518b8b34fe9f9b87f28cb56b85193aa527d8f2d4c83590ea30bd26f0335a459311))
(k 8 12 0x27c969ac09b86dbd93310b4c0d2d4095d08596d346b82bc3cd747a04915e92d26296c0d92514aea5b2558c645a69a1d56224424d2258cfd9a2bf4b0c1903af9b5628904ded2af28cdac996c4409fa65531d9881ae8f5e88709b4fb1c2a4d6d74c9933129a10b5d5e83593a9f28abd4c88e9ad929113502bdfe6e11ea927daf0309f6bcfd3255c4f89f47b5e4ab18c86ba644f9035893f46c31e7e8ddd532cd27e184625593120de49ace04dab14486ba8c49b1c9d2d53206d4f97aa364cb6233d))
(br 158
(br 88
(br 140
(k 8 14 0x19a9bc3c52ecb3928259460f9759879655c6721319c9e4911512ca799ca5a9f25a9c89c95e6e1e49143a2c9698b23c3c922b39b93913948e2c4cabe247168f1b55aacb310f248aceee152572378f6b9dd7b5d0a5ddcd7ae852cca9909fa5b3459a629b8b36bd761f35099548b335cda3128f5a923b7835f56c331e0a992b629128f572309f5487726e43a2cd8a7cda21c16daf8f04764b5fab91155e6e8b48e0cd613f9719c4971ab496a15a8ed7eae1228b62c8f2ce6e77262476ae872860cb699a8a992b5d273f0d643c476bf3f52c22c9d35a1c09d92d661e8ea7257ab82596fafd0c5cc47d7f073f16b35adf4b6b830f16d59ac2b357df9fc2a3598784315f5615c43c589f0e2459dc1f95757c8e7f15d661528f27dae135878a927dae2b35759f2c82acb8b35e0e6f03)
(k 7 10 0x4c42961ea082cb0f81d5e62a91432a4549aeb3a98ab9fe073905a95351287396882a6a220aa913351143a9ce7567f26a266a24fe729398c74af85a922bda88999a92d1273f2a29ad2d5fbb81ac9348a3430eaf9bea67f6b9514fc2c72ba8ce42575f3f9554dcb66f11))
(k 7 12 0x1664389a966a56395109540ea33915959983aacac256a32d9bc4410f4335c289053ccc5322e24171737578d743c15c9a935168626b4c824cc638d8da33759941207051ae6395e995493f4d423c8b062c591e9f2b29face6e1469f10f2facdae99619392de15e9f28aa935cfd9319))
(br 140
(k 8 13 0x2b28ec3c5c6724c5378793125e87a473921c87882a667337087a4c8f25e77bd8915984cce53ed75ed74596de43d452be7f25a57598264aea302b9336f96a7c474caa2a4ab36bcac5bd6a126b58e85a8d71d2ee57caf90f1daba2c344a9cb8a949d064a1c4abd64cd927411ae24d83abc768b3f09bd5cb62af378789b96c618514793f0f28655c6e55d0f2b266a8ca243d374fe5cae286afb5d570b3bb8dcca88ece6ca55e4a475398294452cd7bbaae15c82a666e9f3f9371ae9beac15f92a467e51457cff059be0c18bafc967e5652d594bdd144fc166f973593121d572be12bb595d460eb594fb5edf03)
(br 136
(k 8 13 0x9115e9f1465098523b4fbcce41ac4d6728195d822659a126d23349d5185ea4c1dd66459ad228d26e59ede49a6c4e49966881b3449b4882e5d2b0bdcfcb44cb344d66e9d5196f2debd5a9c459e5612a999a8a9af45a53335181af887b496d496b2555332b9684ccac2d92b3797b82cd4959ae5df3629e95a1f0e0a7ddcef67a5a6ebd9c84ca725b13211c7e25905338c4cad3943d9c27cde57e56d72722666a5a58d96cde067f)
(k 8 12 0x5b66c0c179c4a4ac92ce07dbca65899a8a592c3d52d10fa3f8790eea99a8a91fc609536f81cc403ecbf0b795493521e919534d4ae550fe9ab358207f5ed843fc0e63390abc0c44881a242555277cb9ac0eb69969fc9a9259fa4d822a42f64a2c27f2ae1ae1f038296753c43f07619ab067226b611524d4b54c85ead4a9ca85aa645ea0aa90a59dec339a984c8a9264ef612ce9aa6cb3caf567f1322f45eefd520b55ea646b8eea90afc3d5335b08a94da4e62265392d40cba99295319a59e8a774caa5a31d))))))))
(br 130
(br 100
(br 129
(br 103
(k 6 10 0x629521ec549dc87a584e9dc2971d274c687a1d9c8ca8c2744b531b9a55522b5316292d16e9e11d31d9e864648cd44b48baa8b9d5a6df310955498b2d0a4ac4b09eede09d87d4543b3889bbca696a7)
(br 138
(k 7 11 0x27d8a27e32514b54dcdc5dcee50dae21f434bc876f05195e8544898c756255c4756268e5e864a4b28670da8bc1cde322bc4c52a65d12a36295c525464a97a4dc9b98e8661d314a4b28b2a8f5622f07378c8af0d5cdd12a3629acb5a721373918a26e7331a98b105ba9a6cc597843d9c0eea32b8677713e4b4b3cc4c70fa18a8ace770ccbb977a689bb298c29595309195ecee7b0a8a6263519395ad4e6ea7)
(k 8 12 0x2140aea554db415d4a262287194c4aa956093142c74262c14a853a6c4d87d3baa54b2d1821836f98a74989315a8a1cc65a262a314a2049b98aa44c61e0d74dcae8951a76a2c516f29d6a2a277137c190c44868aa516089a8e5d465729c4dd6f43ea259c28caf375496b852ae57e861572bcbf062a489152c5b794f695284ed441527787a862d4a9119a2aa29da5dbc4dd46a2868d455252d6aa7988ad16a26e1e9d0e28c936890bda588cd2d6a26f5107b4daa34b87a9d8329)))
(br 134
(k 7 12 0xa91455bd9e2aebca758713b459ecc4276965a8afd2d8329056d0e6218ab89772a4c598d4c5a66365678a9142c530a67c4452c55cbfe1f1353628c533ca9a9ebe31aa755e87319e9490a2a59535f0a55691127e7ac50a5276e214ea560d0e532d02c31d60d2d4e678679534dd4f3d060d2e537b5493129c14a8ea9d832921e9bb3e8739)
(br 104
(k 7 11 0x4a4253675aa9c9ba924a4cfb3854512a71769b5a96726267d249483ed267b6919e294afa1442a4abcd267a29429e6267d9e3b5154c3c52516bcace5149ea3ab3d44b48f22a68b4a8379628b17a56a168b492469b9379892926f31b3810d4e8b2be9263a189ec748ed242854356ca45d9511e4b553cc5364bca69b428d5c16d575154217b45a1d263315)
(br 164
(k 8 14 0x2954544cb42254e51b3c43c61448ad98c54679318a843d4e4c4cf519e405b2bc553e67a16a2710cf9c9510aa4ea862b1906327e1e27abb13f0f11e2a35327d0ea396887a6450aec1c52a4786f43a8e2ac529a2a6cf53830e4fb154f65125315633d2629e91b67d144284dcc76219e6519e775e865097cc54e9b06b5894e679de3a62c2c4fa29e468b0c552a7e7b518791911991a625dc744a8a74e887aeea5aa6a721f3709b56d9eca12b1da8b3c1573ea956248d4e5159e12a8f28aa18c8276e30f187bbd5ea33d9c82055aa71dc919715159f2921e9c9420a153c8f020fab12a6116516a78752e46a74dee33d028a879f6461d9e8672a65d99ea74d82d2612c61e2c458a965ea29f448ca55899e953bd465aa9)
(k 7 12 0x1be7b2d062cf65b77304db8a32eeca2df5f1c428cf2c52a67a05d1c712b0a9cbb33c4f546c5a88cf29c29ce3430da29c8751b162b312624f54e2d4a3678b0a9c51b3c4c62a4dd9e63a18cf1375d99e30f312a32353cf55339)))))
(br 104
(br 138
(br 140
(k 7 9 0x2cd0a08e8536ac49b897cf6aebd26e0f2695e91b06222cc2a12ae3a9e4ab830d16926f58ab4b497f2ff6fa78a2cdec64dd4315e516869506a4f2694caf6ba092334fea2d8e9217b9bacd311759b8bacdcfe15b4f6393715a61aba86e29f)
(br 168
(k 8 11 0x137574a9af45ed144cb1c2866e10a4c9f5622659b24c4383c95e6e7d5e9fc9b87d58a6c5258952895074335326b09352e24de14b89167cdca56b1d12a12a8b2cc5ac742cd324d9f56203e9bcee850c68b0e2a726d4a59c2666eb31372b8ee8b13b4bede2c485a1a9d7b0f14d15f43318e219ab1254fe21c8b4a45867b4907d19d769b29219b9b2d8a4dc41a5325e403639b8a4cf61e7f50826baf50ccf670a9e5cfe246af3bd5c668853e87d5db1ca2894d5ca4deee21c4a4af7452ae13353bd9fec60ae8507d5887d5e9fc0fe853eaee1f373792f2e2b1cdc2a6bb5c66e0cd59e6cb77b07f66da41533eae3794c66e91d5c2567a2873d5e825e9a9fd7b793ec3cf29f)
(k 8 13 0x1672c8fa5149ba4c29375309f54329276a9953a289f2a6bb24eaf3126e18243e5f6714956a86820b52b6ce3e9bc4dd5aa1948bb067aeeda7d16b1d06f458a160953524679f4f2ad98dec55d5398a520ca9fe5337b189888b94843ca4cf6748c2c60fe77abd9e521fe9337568ab82b4c3632be6f4903fd266f29262093abcde52b5057a1ece55e464c4abca410d455797b3575745d266e6f8e8aecdc66d9c2f2999bc7423b6155ecf310b5d9e6255e4655c3fdd51d9bd261f4304fabc3499a79b4887cf434ab456b0acd4c9454dcb3d0c2bed25fd3353988b1d0cb189f60d3e52137a28162cd2f6f7373fd8c9b87fb1ab40bdcdd4ece16d459baec4df0eb180ff9b9bd8e862b4bdbac3e9335)))
(br 135
(k 8 15 0x4c9f491a34468a74db043ea1a46aa42ccc1468234d2c13faf4a491a4c57a077b3a256a24a12f1fd6665aea3448d314c88d92c7552b112fb48a8a9e4626569988ad26246aec544fa0aea52baa8ad2a48da07b512d2a4d14fa853789ad4446d2559d251ab1548a8a9ca5262b15acf41dd664dd762346096b595381668d26c82a72623d912a915a5a4ca2ed1a4db04919822a512cd4f8043bbaccef6f15c1169f9a8b5468b5304a2334c12d4cea75293517b510b3d7d1da8ad446e6acd11d334ca59815ec68d4589eda63631a8d2631da8aa5632905295154d9c1834bb3a6cee1fc3fd9c6086093ece304ee9b129294a15a8106a27750d52b39b848d1a69224a0975949371dca1acca1d9ea2b50852f51da8b044a6ce0f6950b3a8a34d24daa54ecf)
(k 7 12 0x2c43356329152a489ed2e6214f4b94b3c0c1a5a9c16a2d6cf4b53a965216a66ca459859a6431acd254cb251ad53515897b514c115e43857d154b53ad59f1d05499aa52cca1a5f1d0c127d4e63aeea233c2a4a12cd62c70a1b991da5a9e7a056c0e875f13f4b0cd588a514b49b063a14a24d834b4f85a526a533d9c5e99a2363a476be13e0fe9f31ddc2d54a4749f60d9e96a7182149475274b52b1e531b)))
(br 98
(br 96
(k 8 14 0x26b1925a87cc44ed2f638bbaa773099bcc466a159c6ad208252dcc4d94b4b63a7c2d25ade66a54cd70b1995529f868654744c9529f63d0486cc65a4bd3518927d370d09d9a81e7124fa6e1b318784d4b76904b4ca814fb1c27e6f190a74f84dc3cf33181d449b82653f799a88ea1e99638c70894ac0d359892f40c31c1af593351a7f4fcd6331512da594f87896d2eba1630f15ab30d2468ad58b1c6384b8782769696da4d3c3cca454a5a5b6912da5b1c92c3d1a9f9a85da6c668c752ab45dea2a59415695752d370f86835ebf4321e56936545575895143d574fcdc4f83da7ede4443cda54e67d2e0729)
(br 136
(k 7 11 0x11231d4b51548065b7a054ac70b3a8cdd9a9f35c508c718f7f2ed5235d9a5ac6c81ad213a54a958e0fe43d9c0caa952b1c5196737b193714ddf9943f8a963a86e24dd4b4d422498cf553535d89913781a25af2d)
(br 140
(k 7 10 0x2a4c7142669534916667cd45d831ca218693514f97b0aa9f2ae9db1c50c4fd3eb20da9fb1cd5422f4cd0cda4ab563150a5a872907fb19af37a8856c54b59884fda53108926e6f4fd45523343353f510cf234c3569430673fcdd3f155092935c2a6a31d0afe6e872514929f358aab56303)
(k 8 12 0x4741e6a30f13587ad49e8bd4483ccf49217a599e55a17a550ad5e9e533151121b4a11137f2930f2de63b5c9226c35ea73d4c887dce4a1126d206639e55b2d18e1f4a5879495b463a955a112a79c42f546990ad599e62a1ae13337cbc0c598994958f4f0fe4b5660fe9f2ce064b4a11e58ead66848e7ac75a8a714ac7282167379783e89f66d8ca4c74fe14944a7d75112292894f53e71067d2e92adb8cb40a32bcdcb79bd4a988cf0b3d2ed3315695f14e59d9f4b8ec0c5c70aa79232925767aa51234c69281a26ae032a7caea508fbfacca8989676bab5b3e6e48cb30ad40b3d4e48cb313d26cf2a563c3d5329))))
(br 148
(k 8 13 0x2ca7cad8ac644686bd444fd3d6613e5466f0348c556c2568a8aaf3729f35035ca94331cc25857546d253f158ca842b5254f84969289528a4a2443c444ff939bb0d6615b715444dd861eca72253ea191aa435e320fe9f13a1754fa1f3713ed74991153a866a21e9d14287a9c43c75548632344de32a94f84fd5d0f5ea260609f4e994508a11954f611521429f3fab61ac11525452d43d66166d743e461e451933511325e96159a362a5a5232722470fa4969586066511aa4837a1f2f50e0689928bf8a74f21e16663d85ae8d2be1af5f0d787d26ee5854991844d244c8d743e93618a9fd4226f151660df498ac0c2ce075f0de3331550cd55a5dcc115a5b4ad9ac542bed70ee53ddc546ef375983296d822f62867fb1aaf378ac0e32b1)
(k 8 13 0x1032a4890b632ce4a4961598d792c449789bc8d1131e7212f4dcfecc971c28b1aee8955cb31665dd8e8d1661c58ea391ce6922a5431116b9833781c649a8ad2f5359c8bd0b1961bdcdcc74f9992ab3b5ea845542d36fc3ce67614528e6eb331e46b10a4ab5622342c39b589fd3e17b33a869fa6c0c5ec8d60939139a4e146bdb4a19495b5ae7103cd24dead5882c5af632c60969fb093465449dfc49a353f6d1164989bac4fead50cd63315)))))
(br 104
(br 134
(br 100
(k 7 11 0x145131abd0cbb1692634516a52c86be5de86a72624e521b68ad2d53914b21539310a597da414bbb9554b394eca4438875a89c93a635783ecdc87143121349e416a1d6aa746937132af13a4ad53165909a51aa75493116d0f15a43d3b451524dd0f4ece452c8536cf25214e9121c5693a2d33753a2cc62d4a68874dea62b6ea4cdec4e96a4dd0f56d0d3715)
(br 135
(k 8 13 0x2188d4f6ef6f079319fd3a770573f87715d3a8b0b30c12cf067f9baec545438a88d25822c999e9e48d31a9c0ee85219164bd3626c18e41082430822a95e528d4e84ca733d1514699a11a6719ca54ea50b346860a468d4c87d5e84c931bacd40d6775994a8d26ebb132132b3163cbc8d1a5d4ba9514ccd4f2a79e8b324a9aae4208aea518e2cca5aaec19baec1fe6a548b1acd2346a9e522536354494a844dcfe4a4a8cd76e571355e95194dd4a892f4de6a4d541a1a662a9f046d0cee2752b099ba9fc3d8de07d318f68d3f8594f63fd8c8e13b591335158ca8842a76cacbd0ceeb3151bd84fb3860a34ee9b9b9410d6b314534d7c2a279b78586f6b1d46be0f27bcb88d0992f9ec3ca6ecf2b139b3ad73716327b5fa0a722ce6e099989e418e4a8db3d0d4ecf)
(k 8 12 0x14523a26aa2a644898f1d5dd446082971294cad4e099a8d1576256a767c849e921948ad8a89329d4a2bc4acaf2528aab6ce8729d9e2a2596428d0ea9499ea9918c11773d243290aa1327f4d55b1522a1224eaccc14689e96b94accc109f50e73153faf453a943d936908af26d761fc3f95d5a295159cb3e6ea11519c9395393740c4dd1d9ca4c1834b9c8a5d0e06a7949290af94a83398a9292ec9e91d94a9c4990e53c8c4e9761667f252774985d9e54f375e8af24caf86f4983136337a4ece77252216a22ed3fc3a1c9fa5611c4748f3fc392b4febea71212568ecfd4f2315e2cca8ac6933f8284deaf0a1599fc8e474ee4849cd45153c8a10fe1fe3a4d4f69d069bda7e4e51d273632a4ee9327cdd9eb5)))
(k 7 11 0xf2b12725de961ed1958ad413b45485932519228a9d8e9214fc2549354a331d27e3e9394e8a952d198ecd56b6523214f4b2ecbc87d57ce56a26a9ba56b50c14fc659a92ca4484959354fb366e2cc0b150d153abd14531ca19f8afc749f59b36322634517b216491b23b4b4dc90a6e19ebb476973513f2bb872bb4b988bb4dccf59c644742ec8e870b9de6eaa2cdc47662a79f92b1671d90d7d6b3d))
(k 7 11 0x296cb2d0a5155260a5a0d8cc596ca49e92d4a5352f62ab922a28735505820fe9f091d254b9a98ac10c14f832a4d4aa9949e426e932c3230ee328b09de5ea5948a909352ca4c588972b517a2f4389664d4a99fc454e14ea5222510c1889119ea658a4e456a649ea42bd8a8c324c9ea56a70bd53887c8c56b0526a907b3053e2b41ed3f3d52b1412669918f60f22acdd66137569a495a65822ccc15e9fe52a1)))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x20080008002000000000000000000000000, 0x82840282220000000000000000000000000) :=
  (br 116
(k 0 0 0x0)
(br 110
(br 134
(br 108
(br 77
(br 91
(k 8 12 0x4dc96e6c27f2b45804e95a2cef37bd84dd176b4ac273519ba1f7bcb8472870f12db29052cf71a884d67295d9e534bd59ac9895f9a955949552b288cae7e25c5ecda3566d45e1c4aeb29a8c794d2e735b27e4dd0f56dab2195f0da19cef3729e1353dd3c9f0fbd88531c7703e183393b89e6da5a4c1d4be222512782a3298793d0a5181cae2634b94b2724f0c1a5aaa13187a749f7b15f4de9626b3908311a7cad3f368878d797101bb97c52d8f5ccbe20c66eef0f33d3d8e20c455612388d9bb04132755089acac4cc75826d099aa8a2b50b2c46561069b99e3a8529613fcb8d72b9ba8cef33)
(k 8 12 0x1b60a7705136a4c9a89ccce0a13936956528d126214820da670927735a643692a1336927f110ea4133818441369d52e25669139556ee8ea524e4b0d551d209d452e722e73556602142411424fb38a12566e993bad467aa24e52b57c41b3d1a18f0f26218f2b43ce3751712e3773b8ace0c564677163ce4ea544216a28d0e2546ea5c672758e9514b45aa5f0f26625cc74be1e8504b98f6b87b04183150d638cd51a18ea10a228483513ace652133958cf37097408c528dc426a8d9cca49a90acf88ae44c8755086f2528e8fe546df4bb884cdc44ac8635e5c96a7e4a511a8cce6e4cc9990c67cfc9599e19e81c3cb52e2353f17117dbd330ea07e750754c8ee2fb799e5b0a13aa5d8ea3))
(br 149
(br 91
(k 7 13 0x13743cb2cfcbd84fd069945e0c9488b28ea22cb3f01339bbfdc6a294d2f564fc9fdec4fd328bc19acb88a5d45324dcaae1d4b94851c44b2d2e5a12f94a74949064d4d699879fc94897bd97f4a49adc69622c20d326b9fd6c2e6974181066ea33585111da8d7d293d84b1ecd392950a0cda0d6a314219d32836385c592891ec1d66a272609f652a10ce08e4466e4535a64ef33)
(k 8 15 0x5aaeb4b03bd9d37578284de1426f35b1c9713294b5d460c199ca6be8d075baa8a2668117f586669c9d652554252b5c2aaa45174275465cd96221467735c19f759f99799a5e3a1339babc30e6f6383e9666ea35e8264531ec2b4bad46ba6e4465a2a74b2a7379ca8cfe2724a622b92840868b3babc2f8a5d64d614d2e12c284de6b6382546245a65aea346d4412c820fe38a654610233cf6b513759ceeaf0ee5bdae0ee6bdbd1620433e6e4b98c25cb2711d8811d4a8af49b8aa3f9943a8595e9bc8d35a8d2a1c539067469ac2056a9712d3792ea35c8cf03d4a8775aa644b49d5195e7510255063a8cd68d5087f11653d5122ccf6703aa7572c741cd42542a333378fe2ba8e6e0ff370ea1e92d3fa55ae56c87e5c831594b4fe5d51199b5d2ec5))
(br 69
(k 8 13 0xa8de45189d13a6b5be4408235a656e57a0c5195e8f038a0266882835b87108624a35372dd5e12671126b71fd464e4afcfd232722a739bd97bb5cdf2e7727e2a3059c85172f4354646222b716f4b10164a238596a24468975794b2460c9b797c77a5b1cd751844b24c1066875194d72d448216b64113f444826b41a656f61143638861dcae20c3a96e9d26ea33f9014e45b97151c748788f1de7329bd820d6e7f02b8b6b90468bd465f6385c6cea33bdbe9648c61c5de6b4b9cca6b74f)
(br 165
(k 8 13 0x1ae932464d6535b142544b988366e9f35b38a7ddd2e0574d4eea36381c4eea36bdbc4b4306f6973b9110be91b7ba89de6e2a2a315151c0daf330b9d4ede29e53bb8ad94c94a056e2a62c33181dbdae1476f16b77127670c15095e8d2de0c146a84998c62aad6ee4b6cf3517717bbfa8e6628c5194526b73b9ec9cac25dc4b6ef4fd58b75846397f6b816f5128d3eefab4993115163ca6b616e772a249c0c4e9375190a63d034489a96e993be1454652afd845ec156f7772dcee16e7716e8363d3e664b12dbf862cb6222f4a8c167213ab72bc35f226291ea312dbfa869ca241fd825787f102b7519df0a4b5ab4cc5463a195b7cc5019a93726e77acdd42deea62a5a1af334de3a56c65151999de6b7f13a0599bdc54711b9850c8d639aea32bc325461d5050c7208ef29508851b46483fb05ae774cadec26b)
(k 8 13 0x546ff73586620596794cb70a632b5c5bf2e546ee779ad4c1dc3bca6722649cca460c566b4f1154e6a616e6ba4d670a16095f6fa2893a7cbc29ea8aee774b8630a28a1a887ebe775bccc1de8a9784497b5bcef450ee5bce6a61dccf5be9e08d3ba5c28aa33bade662741dd1ea1112266673b87f17b9b9dd321fd3ab71452253a50d7328761968b9abf33a8a8cd76b326252c1bd829e6dc3dee7212f31818835441de0697011ebec7a84eeb79982dd5f3f0c72dd429c8b98cc6f9fdec98c0c16e44ac283cd8d702bd32473badebe31cd7106b7b9cccd61324989493267cd47f3152eb50b39dcc741899aa2773152ea10ee13513fcda34ef974babcb75b)))))
(br 128
(br 150
(k 8 12 0x2876126ea1a245a8b5999531673333d2e2a65ae0c93097bbabf335b8446a3775bd4330e0eb35b792999d3d8e1669d086b533c94cce6e9b03166f9367ade0a33bade664dcaaccc4454199dcc544a0ade662de87613593715fa1d84c1adf4f458546677314fc999e99cdca7aa243e86c7043c18afd0412ca666b74ddac546822225fe6a277329918aa1b26e24cebe27d5f165a7967b0d0caa9679c852d5536a7cd6534b081a098333e2215fb0b13410a5a8b131144867c4467cd6722a3714e417152d475657e67412deb396108789b986d51cd53214b5f30699adc222454eb15932b)
(br 136
(k 8 14 0x297753345059a31d6d2deba9d10594a6a5b535a58aeaeb7b0b7bdadb054d69ac116a13a9f828af14a8ead4488fac129e9d15d608a7c7427a456a4ee65335118230406b50d2d820c1b781dd42c1bbd2d8e1fccf4b82aa6b3b8b5b4b0426583759bded36414bbdad4d0724c96b6154a6156b2ba8826d32b5082a24994b92b2ab7b9ba745ed5320b5b4b8bd9fd339bb056e0d29d13a9904e9a70253d5552edac11834ca9a2b73382a466b39)
(k 8 14 0x1131509bad6f64c4a6cbc5ba6d4b878a694da8a242d58e304ee31c3398277cca666773116a899a174d58a899b048b15199d6c2b73994826a6960ca42ef35a5cccef4f252891393266226a82907399481125113a4158269a6ce46083bb069ac9034cd50560ca6669b0cd26ac13599e29ac914d60ca6664d41d4a69a66b299ccaf022964dd37311462d59e13aa313ec135cac4d9599a875098a6d829997c545a83ba6d820d560d36d229a9d0ee31c5154d2e8d6774db059333b9a8452e6a296c3a843486d46b065214b9a9dcc3adf1e0b797d6e2a0f614daf8ee567710657cd6b730aa697ba59295355f9583752cbfa9b2b01df4f7b2bf2bbfa9a6bb9cde66af)))
(br 136
(br 98
(k 8 12 0x26a5cd971223fe0e6f5105c8d74ad334dba94b53d9a24c4f97395adc0d691adb5c285715bd3c0b6974f95b6bddc5de96bd93e6b96d5a4b929f2995cdea33317226ea3ac91d1b1a697a4494d2f5721078b4ccad221329b04b2b5a8545332b66cfc2f529a589b0bbdcea34bb88896b8b7a8c44a9f33129a59b5924cc99822456b9a884cadcd705eac67899a8a662ccbd4cc1b512a8a67b115889264c9228fe572d)
(br 103
(k 7 10 0x9bce44ba6f2b0c79584bcad6a1672b4eae42667b07b5aa245ecf74f9c85959c429062757220d32c70a39f85999cde5671272187a7ce6b612f391515a93ab926625e7228cfe9995cd417283968b920d3a9b)
(br 148
(k 7 10 0x52cee21536c135c16e64dec82db4929ae495054fd4582890d62dc9b648add456f53c5bd7f63d2ca7a9aa8cde569d16b26e6e185c5cdea22a36ba78c72fe1fcaab1d1249a7c2ef4f4fcd6972d1362b2b5116cda78b54c84fd3c3534b4dcce9b60846a0ac12d5121734d26e4dea22e32ba596d1569ea52564d88d132a5b6852db6a35514f2bb975b844e36a305033d9c557076f95899ae4a3a7cd53b39)
(k 8 11 0x305050d7608b8a6d05b4a24a88bccd4177a5d3ee2add45222b697137371774d8bd1425bdc69f4b60ce49caf2a8979171a7d44fe1ad6e182a8c74a8863d2cbdcdd83394da6427e9e3d96f325360fb2b26f2e20c6b1392889aa0c4b4ccac2a251958a7d2e7264a6d8e4e54f5342cc634ddb4a59364f8a7937719c94d2eb7159657519b8449ac4d87b26e9f39027e6f4b448c74db249b89bd2c3ed3ca5a6e51b89371726726e9c863b49f69a2cc6b4ccad6e9d))))
(br 100
(k 8 13 0x53656b718e81a5a9b0c72bc5b53703a6ce42851a1426b5b90328537412ca16e669d4a5969652bc4dcb53b2916e133414a51a40c288c794a85361422b699d7e828d057e5cee13aa1a7adc5c8c7518b72e6d62bf335ec1dc67bdae60604b9554657d22770d656d4f99b1d429b3a9593042856f710ac8234836da7a8672b28c196ca435863a1903266a14d83aa538106dadabd2d5bd05131513a4cd5e2bc4ad5e206069d989292837340caf8a84ca7457e674129e4cca65ac5)
(br 96
(k 8 17 0xa695f8e89bbca6423a9b4c85bde4285aa5a8b782da51341105c09378183da5eb653c6388d81a241fcb7258b7359de9619c8926e63c0d373920a414a686bd2e6b039c83d8a135a24818c748a6c46cae829d0a2aa30f4c94f1719b96f532a6bd0bdbdab7359c86bd7cbcae212dbfae36b2075b4f84dd369ac0cd5cb67299a0c5453c3f9dd260b74f91a890b71152614b49c3c448a5a4e1e01144a07c829b36a4c45a76726714b3b9129f3488906795939455126b2660bdd3e4a218783b9544122420a6d4f8ce699ca4d1aa113e0ef4b4991522a4144af7022ab3750c4c93e2674f87a6ca7b2a1fd7b6b26a4d5ae2aa5ad0d354fd2e5b29)
(k 8 12 0x14b56ccf4545cdae679dc53467a0735878b58ea6c0fe4db1d9e25cd7274b5151597632d62cac4d4ea0bbd2d5bb8cd6062064ae5ab5031d368d50a069d679594d427536cf1aa505332d159c1941a895b9ac0c3587722516bd8ace45a843ea3250eb398a94d2b631d5b3a836917ab34ce53a5445450b15b2810a5bad93907fa79135145c557a2d71526e4e69650c28755b8a836b1434cf62504105335163d2f0a890692a27f459552df39a5d3ca7933a181feceb7ce69626e29475aadc4a086c4c355b8e14a08c5d187f33ecf4fb5a6e5b29))))))
(br 128
(br 149
(br 99
(k 8 13 0x8b71a2a6c2569a18299a2adc60a721753cc3d2909b3c8d3393a96f2d4c14ccd4a6a7a0d67533c999a8accd4358334ddfe6773067ce66a0759aa44b54d935106b55bd942b8544a3673f99e14d28537731374b135a5dbd4f9995152d5d4d49aca44ba96cf2ce59e974d9cc440999a937335187f03ca654298a6d4a0a5a0d1443e6a7512e41ae687a656ed9135a985b9ac508d69b1365bdac67d4c3a88ce9e9a4d4d3a6e663229b67d2efe1428e875136996dea7510a89d5b2284b34ccd6de5bd91a7888dbc6b16a30ea5a2d4a7f0a36ccd4a684cefcfe2cc6bc189928d9f1910623626756833fadecf2d)
(br 155
(k 8 11 0x88d9c5992965d8345e1c5459f4b00d659abecacfae8aeb02af16b4ac469b7b173cb89aa2cd61e459d459e26a8b6cc3c1ad2a023c3d9d160a311189b9b174da598743ca9a9e5153560835b649ad147e4d55fcf86b14f9a8fe1e8bc18a3167aed2d9f2d06e0a15b8ee7b22262a6ca2171c5ae75128a8ea9b7b17bce8b762d7cd60d629aa14ddec2bd2a444fa1ad435116e09157df4d6c54f9972237b23a96d7d6733)
(k 8 13 0x183306adef41b243c184cce6b789236218d94d8968ad665149c9b25745dbcc38d5916bddfeb6a7833d4288df6de14a53ef645b661e314cf18a67d9467abc53d9e59c4636142af8dcb8abf6f09bb795e88acc1da7e67970a6a861e284c7abe960d9879fc56c366e27f52a0c8889956935509ad1619eaf20c26aaf3582869a6b4f8246b63fd35174b2320fe679e6a25cc5cf0b35b789adbccf1320ad35dc53e6cc294a3196e3ab459fe972d096971a5d46de28b1929aaed2d5fad8b3051afa2cff1b3bd9ca783fc449507f889b28bc387f28c598fe1b2a29076757cd68b9689aa2c5fd4f459a435a84988d6d9878afe5c2656a12441abed94594559d6c0a56ca0d16041e36cf2d599fe36142750dc284f6445365112d19373bf896e9ebe6b12dafacca79110f29bcba7e66b7)))
(br 154
(br 165
(k 8 12 0xf20d77f60af7330a35cef20aacfaaaa72d2de2d479bca32295b233c5a8392a947199cd9c4b53645953bba5c0a56cd954d968a69dd263645dd535adfc6cc3d9f371b2b981fecf2d5ccee9eb5c2985cd42c120a302c194ce45a94db99472d3b95b10f569ac0aac19485b0f2609ae5a77b389ea844c9272d6b8b9cb45cd2da6a0a939ba7c466e626c3070329509b228c4daca88ca6720a7a86abc705550ddc13aa32b6ee6b0a15569e2526c9546cdcefe31ea1b78ad1f44f8a797ede13c9f17c609dcd6a1bba6e66464d91b2750a33c982c88a34fa648ca720ad3429f5d596ee126a1266ce26cad31251d3edf290b5408a34c89c965b8b0e9b50b3e5ac7)
(br 173
(k 7 11 0x4bc8366d870ea16cc3deee61d45d505ac93220b59264b7735095e25cd70a12656ec76cc5459820d422dcd6d96387b4bc266f65998e1d17363dbc6384cdccb9b5cb69fcb89929b5129aa1272bd9292726b5989499b9cc142da653f1117b3b86b63b66ef33)
(k 8 13 0x4cc2d88296c414a6434b8935bd4c4cd6e0fb33bb9939b9dc50c5beef334b9335b8a9f0d939bacc1425b99896a1e5b64e6e1e56e9f0fa16d4225a9ce0c6cc142e6c18aa5a99a993910fd5d4ca3a184453e71eab4f28aa7961aadbc3e97f50dce66c72a25654225db24be7226f730eea1182d98a8972e6b7999112bd19182579dd6621e4f2e6359dc25e73110752debbccccf4bb6425c4e687774dc5662a9cd95424ce22b30b55ba6e9f099365391270fa997f25c605422dca56cc3e861f416d0f49a869e1dd11142d91820eaa16cc3c3e90f20a3350dce66c74d8a11424ab644a69f3914228ca16cc55177b)))
(br 99
(br 174
(k 7 11 0x60ce49496f330b726e66232bdab73914b4dcceae1316aad6ca930711329b9990515999a656ed926205bdde37532374f9c8b51fcb70b5989669b99c444a835a24d92da99a08b6a32b5948598b38c8a7c6d6e950cf266a28cad6232d)
(k 8 12 0x4bcad91629b19a5ce42866bb597108b529fc1acbe67a9f43028ee2a6a54b5d58b528d9f19a5cb420cd9ad92f50c29b2f50d671902b33add26294b512f52b64a595197c44a194bdf92968c52ea2a1947572d3fc6c594b798b49a2e5a22241ad45fc7749a943ba7ab38d85b25a88c6c968616972d458b8d9d778da9461d164e636b33f821f6f62e5a8b13d509b224c5699e631abb39fe5b1ba182fa5c4c926831852c84ca0ee24b13d4ba1e3b84c8967f31eab95d068b5b9432cc61d0f50cda365114ace4238286f787a78ef2f30ead86091d7325ef6304c3951a5a567236467e3637311261b44c99e81183bf8aad2eeeabdc6da2631d0a14c6e699a890f46d9ba1cb53753))
(k 7 10 0x1b45ba5428b1b5b9373120a46cd245458ce4f246c26e9b8a9e48292b3950d941def60fe9ccc5162721dd277b4dd5cc1a0a105266f69b9893d29a3375182ce63711222a693e50eca2b4a1a6e9b3c95150e7222d1b16e9b35d332d))))
(br 140
(br 129
(br 138
(k 7 8 0x31c4c5929ca5cbcaae0b75b46d8e5052d17fadcd44995b9ace52f4f2b2496be4d898ddcaecd44bd7e3613f971394cd5eb73f15fc18abd04a0983bfd7f164155f2beb121e9919243e6a32459ce683972be9aa6ef737)
(br 108
(k 8 12 0x15d8894111e75116679a8316e3110c29ac8a40c743170a1d4cf354dae450435d2f110ef0a4451d3e82f4be971dd26b526a13982d043b92e228d749d942bc58516730529e28abdb2cd49ca8a9aaa3b7088d76ca047d448b48ce60b8b2b8879af354aebe1648114b9c9dc60d1e23d2652cef57296d706e5ca5e3ab105d60b390d749cd69626b4b9f8a5a4d979b94b1ae19f4b63a744aebaab8d7a589b9fcfa55d4b49a2eca35c33e97852ae6fc8eb348ba5a4e7a2578512b9b9444ae6e4fc414a0e14a231c773ed2f566b0de4adbf9b9391ae4bcad373e9fc1ae964bb3c6b8d79baf635c5960b392622f6731da5a4ea2a3)
(br 103
(k 6 11 0x56856d7d660af48cac1e4af9ca5b4b19a272b148d4448abe57e564ac5ace6975bb39dc95840ad5722e49113f9ca56b5273773b89c891a592c4896a7b47a5ca5898a5d7252c59d6d32c7)
(br 98
(k 7 12 0x98a6a52dae444b19bad42c69e4dc35eee35ecfaba5cb54507f24ca595eae21f4b9b94b6bcf4359573f92d2b2969fc930b94293ad70490f16c27dae4466e6b17a2f5725886bdad5725a5c67b114c9fc5e911588bd2cd32931e89d06b4ea8c4eb24b9ba92d09d95e5c4892b42e1c5de962249f9fb5d5732e1fe962bb9714d59e0e57372bd443382da7ca2b2429935c3cad2f5b)
(k 8 11 0x3ba545ec949891d9cc144990511e7ba583fd2e361224e6b71b12a4e60b4bde8dc5e9393a89102b9d5669d92ae44e53fab89cd9495d14123659cc166e13a7f0913faf5ae12a1b1228ece44df0aae8a0c94475233918891b2c14ee512b64e4416721ab9cc14cf6713982b5e9657c3c95f3fa1e670af9fd3a48946d795983095415178b20ab2d2c1668a60d9782dee6e6b139aba6e578aecd431c51b8c457226ed74e4a0ab35d0acdfebb352a21d6ea6a8a5a375d9adc53247449ce49891b59e5cbc95b9f95b0ee93a5d5cab8adaf8bfb1693a5cdc1fc77a5b5d633d)))))
(br 149
(br 148
(k 5 7 0xa35141fd82bd14f52ebad92ca1fe226c8af29f11598c9297111724eb658e302990c13ea5d7b1b)
(k 8 13 0xae444bd3fc6c4c4b13ccb4a2818596d9e97ab35859c96b5fbfa5dc55f11b3e8c3a8e5abd3f92d51706d91b21d83ec6d7a15ea59dece2bc09b3bd9e5b4b25a6cc3e6e12da5a1f6763b3c8d98e05e9dcc79cd2ece30eb731c4febaa285ecd74a4e6e3676c967057a2283222b35b85e94d2f1b62d6c14695648990f2859695e1838e85ecd79760e9b3f04ad2f572d888a32645153285088cff0e41a457a2ca9521e6acfec1cb5110b2d2eda9c84e72e911fc489ae6e245ae4e41fe5a48ae52ebd588a321425b6713a5123a85b8885af88edd44748acbd94ea8b0c9444c626e6b3aa542bb37578b126eaf4a95f1f4c1cb52e18ecb9ac969fd46bd6c83706e5caf43177b06b4ad2cef6718b2db739f835b644e4d6af2ccaeaf6f6534a6af697371322e57a1663597367888a0acaa36cb1d9f51))
(br 154
(br 173
(k 6 8 0x143286bda7d1b063b652211148b34b398ed99f86ce5cbaaf7778adc46395e2f6ca162bd1636512e17b4bb3c459e23cbb9ac5d6ef430af3074a13a83b8d9db339)
(k 8 13 0x3b98ed903fa649fdd7061dcc76c8c726e4316d271529ea1ca4aea9e2c34353e7231cb8a2e7e2bad902f516d9a1ce6ca9482c34353ca7edcae2e29cd85325c57fafaf44e4d71434aac5164dc5cb1d36d98adec12d6caf6ca9e89f43e5243c9cd9c5ed9427eba14dccaeb7787cf5261394adc435eba5c6cebd0c76c82c672d95ed9433a8619a6cdc52617ad987cf459efe132aedfcb283fa653f67b885edfe1f29d590f27f3d1b365272596ce27f774b90f9baf4989714e43e8d998c3eee21f291b25c57365b3b1d9f4b0bdaba32e91afc553d9f9890b15e9b3970d794a2a4557a5855f6c9fc273775e90f63b3c5961e10f5bacc41b1c6e4e4b3c3f1293a18b297194d9c1b2d76393d5edddbf252273772cbbfc4a4c0a1ae536c7bbb3e971b))
(br 159
(k 8 14 0xa33164b696bd06b12242a6d3e0d68da457a2f693048ce60b110d71171d6096a22c4760a9c95d22bd5888edc451c14829458e85196305c597120a273718ea4e9641636bd6c8a5cdc8dc9463a971d137888bcacf116394d46d7b3967d44366ae2aeb1286d9091589b3832b896a229d364d613935d6699166b1365264bd4d8d88ea237153402460b11c5ae751b881b2d75e98f71d5a4c20d2e62e6e1367763b3e973d15fab97755d8e2e26bd64b8d7d7a2f4632bf831b257d7a6b1b235d3946a4ef60ef576accf0ee63a4c96e6d3615d49cbc98d7e3715067d066220e5e4146cb1d9236463aaf15025e5cee55d0625f5e65ee72f18e59cb9d5cc748c96e24f45985b3b9072f0d96395718ecf2af1559d06735b)
(k 8 13 0x13ea3060dee6e4f49bdedaf1513767848abc2b89157a8db3392ae2eeaba7cb65ec59d573b92e5b9cd6c4dccf16ea205c9e6caad13e0b13b93e7f2584f9fcd6d796d2c9690f20b393044dc9bd46729158888a473943db255cadd3c25eae12dc5d7daf432ae57d97bd8992e397b5cde2a8b15f8a89156a72b39152a22b77b67ce4a78b3cbc3d2e2cf4b50daf1b22282882a2d1b4c88312d4e926999482af4153d07290febd15a50daec113e17a91b8a1e998a94b3162b85ad2d06b929ead90fa5a659e10a4dae450d5b45a1eb72726ba8db225b4b0d73f9271b28a4b697bf22266820ecb4b96dc557286252546724a65a9916ab9a5b3c2e2452059247487a15721718890b6522282992b74e867d2c065b2c76972d51b66cec7)))))
(br 136
(br 154
(br 141
(k 8 12 0x2a256d619fded650b523c5a9deee1dece09ba5b3cd9638c72b7293142f56ad941d540c7a9d9db24a4cf13f54f36d91b21435b4b86caa767cde5cee13f63a0c24c55bb8934ff534b4dce49e862d4f2e14b9fa656e08e98b649fb3d8e2f4c51325eb66cf1d153bf841876bd5a6de2c41d97ac5c396e52d8e18e672960db4b94ac4c50b7a0e5a08323cb6a21366f0d7e0cfe61eb683aa8cddbe96d9b3cac25c41a556a1226f0bd5a96f3f9292f66697588295175316ca9ab656d1e6f17a07f4aad53222c7f16abd52a0db2d7)
(br 149
(k 8 11 0x33cb7b64c3a6f4b0c75ec6693f694c867aba91274c75c8c74dc9bb14d76cd44314fa65d6e52d8e25d4ba78c735edf330b3942cf3c85ad446bccca8a67694c8679e43074f5bc6ad4b3fd9d9ec75c835d7ab516faa98b4f296d988bc196767d95b32d16e6385b9f42cf834598e679486b8d725ea2bd0b94b836d9d1659ca5621bc45a0c31edf4b35cc39834c86d14ac7948588714adbd7b556c8a129ea5b1c17a77366c7a5d9d9f39)
(br 165
(k 8 11 0x9b6092d136c1bbca42e67a4cee69d137b9b1456ef6165b9a7a5e69f77999514a44ce9e264b7ae67a9d06b4ea5a2659ac54fdc45deb69e95b4f67e03fae59ec716a33e9ed92529f96d545bdb216fa7b657a0b5a887996ae459d7a2958ed9678d92e6b38a7e546cdc6ab514cc5473224db33d4cc74142c725277bb84a52651a7f770c767a5367d496f5542f7365b8b7d558f8704eadaa1b79290a122ceebdad86799194dbeaa2decf18f290bd2753eb7ccef3770cfb78bd364cfa88b7e6d7794d9e9f39)
(k 8 11 0x9fa7ccc8e98a25b4f10631ea7396c8b731e6699139a794f99ca453d6612e9116f1d2ce6629e9bd44bbcce060934bd3c5bca7c75b33f458a7a6f51122aa8d9264cf8ecfc63929315714f9518eccc4cd054a737394ddecaa9aea783149b48a5d6709bb3d544c5b2d79f862a5ca89294993b77062a7d2e29f9b13ea8dceef710d95e9519484a53f51bb81329fa8a44c135b5e6616733141556ee5a449d072e97053d669729ea0dde679b61e735b))))
(br 98
(br 129
(k 7 12 0x13116f4d9024b4da67192544a8a5b9b4d8a882c89bbbdc53e64cce961fc19c7e9b27a0fe5a11c670fc5ce7aa6966a26b95cdc3f8c927e662e49e99797a6f531559584994e3b870c94a8895e89794cb3054889f0814cda56a173958fc53e5664e1c4cd93779693f4c53d2aa5188edc5724752b5ed45b2972660ab7d9584cdd56a26e99d4495cc41461dbe8be07f5294689a8cf5b24cd1b05622cae5ad7)
(k 8 13 0x13e9b13e25af408325e7ad75ec6c2df3d5345ccfb51bf84eda69e13d2e74dcbd6c536b74b106b4a974f5b9ae19a33ab6dcea34d2962e25e92b73a8cf66e13259adc19295a899a978d86baf45e8762dd6705eac364a34cd2a5e8fc25d724c84ba257a2b13e3657a12a59adcb3b5c5b9ae0bd5853e6611371265b295044d45b2bd1f9165b2b187519366b89ba6c519ac835b89b4b8266a2b8a444dc7420d6e15c9b4bcad6624a5ad6c415226685ba6f734f6966b09131933a6932324911229699a510b74e86be5d234d1374e9229935cac5a96e9b4f92b236992564fa9eb923620cb660cd6892572d0ae106ad96d2e12ea56bb657b3f))
(br 168
(br 129
(k 8 13 0x132c7016f2f9bad8166e3375de9617135a7c4f60b392e24ccad3b330296ba9e93b3982ac407d9cc156221442944991559b86b63af42f339326670551b649985569e9731cbbcce7252ca5d9e3a2843bd9c2ce6f5192ec795b3c41499639590bd4898339059b1eba9d998123859cc156211e99a941ad469926705099a5d46bd6ca34ba850b1c25cc719e5631d2264a76664cc9958955294998b9294a37106723d4a99035dee5e99c15b29b14a5c57223d322f4a52644dcd62952252c29505b8cde721673795a76660b3a7b1c52e737712da5a57676781df17672ce5ceaf1d10548b5cae94ab289bcbcbccce0b395894b1579ec744ba6f2f1ae1713bd2ece307559bcadb27f)
(br 159
(k 7 11 0x4cb1c6b91d8d863a6f2b4eccc8286bad57ab1155b88994a895a8d8e4ac95d751d15e9c9af052568ea5f555eb64a593931c978d9670b3370979c8b3d2c5341b1e56cf2662730518241522bd5889913282b1c256ea35e0aaaaf5b28d0be599373588346c1acb395a76661af055895b1594c89d266e26b2e2828d6c76cadc5c49b9adb22dc5b8d9b09f52a2253e52c99902a1638c71bc95cdc58a5d669b)
(br 149
(k 8 13 0xcf18b5899f7d26e67d34c38c2e1e6ea5cf412ac7b7897183c3a2c60eceb7987b5af4b78b7b3d46a5a574214367ad867cdd6f66c59452ca5b28b0579b2a594def0b5505198f71d78b525428d6a2ce4b35cfebd5895d0bd146ce12b6735eac29f55c3b578314630b87458d79e8c718fafa5dbdb22555d1ab0c741a9b4bb39fd9f2d0c74eb362724eca4556ced9418c71554eca44c97ab10aad3d8ecf4b8bfb1c5c6b612d1dcb7b8b65293fd9e971b19d3e826d3a67a84b3638584cedc74f4b33b735b896a84c196e4b4b14bace9e284535437f07d3b8b8aca9535e2d4f0a1ce8770592849e9c52a6bc586b6bdce6f33)
(k 7 12 0x237390bda373982ac4a7882ce57199ae627e962964fcb539b389f0bcc16673913352cb62cd778d9fd2e4bc5fc13f9bc5ddeb69686bb9ccdae4f52d30a82ce4236d79699726e8de141178b4791b6bcf672d9a9af42aa6ccf6d64e44a7371ba7833eab2da58b317f35a7ccdce4d7998a583fd2d0652db22ee8ed2d9f2d17b1271bcd84aa245dd9f4fa5ce6ce13949c6c9c8b24b51b6bb66a6c7))))
(br 91
(k 7 11 0x2ae35e661064dccd3f3f272cb93923b3f192aea766646d4b106a5d9e521125914a4cc74aa936c9136215974ca0db2c712d4e49fa37974e853e6e5c54f494a5a6f4dbd8a7d64a6a7f730b69f559a6cdf2e9d9994f52c536969b99da7ccc5746d3283e9e49d5296b399484e94b652aa99a64a5ca4596966fcfe26e4bce4bdcff061145c6cf1b1333fada2db32b)
(k 8 11 0x23ad909ecae5240cb3cadb31b04ad2a992ba2575d25655aaaf5b215d2f6aa5754b2b94ce4c991b19a6b6386093b4d1b226e6b35672bd4160614fcbb1cd70bd9ea9b3795ccc36452ca5a95b36713f5d63899acc52cef6725220d9ec729613f9d99cde561622734d4eccc60d4a82b660612e5989752d8f390a5d9ca5a644ccae732909fcdd1611d35a633f12e25697396385f18c46eaa16e3a9941606d9131a5859cad0306cb24b981ddd2e27c2869b2b09da6c0e6e29a9fcc4286b20c7595c973286de970c15de62535434b63ccef69b)))))
(br 138
(br 108
(k 8 12 0xb1b098359143391365ee1e18245dec82d6e729721f3709fac4b5ad8b12d636d708b9fa522d68b117533f95926e4bd4c1ae57c5a3635d1b3fa1848d65316294f2f2989ae772724b89fac5af5b131584b16bc6e6abd129aa8ae9d6624753f576864e433c6b469393ad0d319a8306a69b08d3b8ea033ce536755ccd54208d91a2c6492d23b3fcd99b0eb2d4ba6d4626aa101ff164e5554c6b6834ca2c286894d498cfc4e67ea141c6c4e4c9ad9334b82385e410b99a99b9fccc19d429341819ef6931439acce1e9b5bb1c9b833e72b107b999370f733a0d7d1a2f298a5cd70979c88d12e35ccdaf5b18e6bc6e6a26aa10999ecc58a28b2f161cd945bdccc8e863de61f35162509928e85ed5799d7eab4126a0da60ac6e208e8787f4ce6f7b4ccc42c6e2554baa366d182951463046d58dc6f613231ceaa19ace53703)
(br 148
(k 7 10 0x15730255682b714f96d4499a9e26cbd93eb7abb044591a10f409621ae77609fea24c4b162af49c90f584a7ce7022871b968a8d6d1b5e87709b9dd5a8b29e2f5879c8ada9f875b97b9b8b2d6daeb35897f28a7708b2723a93756af6f62bf438de048dcb58335)
(br 152
(br 100
(k 6 9 0xb726c5b93675041dc53615b41adc5b442deee29b3a84db153f3f0ca2645660a95159998ba95999a7440ac6f662dc53703)
(br 92
(k 7 12 0x2dc9b4d44da6a992be15f3badec256e7a2728e9dd3626f2d2be18a574cd5ea61dc9b9aacca19538ea6a475356791b26ca34cb1ca091da889baa77b9a8c54d59e47455c36d0433d66f69b3148e93787cd533030d79e95a5ee6a4f4132912ca85a8d7425e3631cad1dd175314356ab68dcd4fe2b68dcf58abd)
(k 8 12 0x2a7052e287cd40b7733f8abc149b0a99dd7a7f1424a8a6569d4f22be9f9dd7f13f5334d64b09362c2758e84dcfc4ac0e0a077a89fd7b390a12bc4e566935b8fe15f352dcca26eb717a7f3b84cd7b9b90387a4d36990a12bd32116b70ba4c83b9b6729b2ae4c824d3357bd8ad09679566ca0cf9b92e9b0ad1d6e2b79cd4cb4acb35599590978d8572be7745d4c3bab3353157a56d1b10f474f24c89eaf6735124a4c8d72667ac523aac93924ab496d9c86725cf275b888e8951b6f739828672e65ee6e774ca6e06b1)))
(br 156
(k 8 14 0xaf2b68925a0ae35add42286a6c70ea4c84ad54a14dc0c50a5a0da9b8184b4ea8b03b96e7536a6c8d8a120b1cc2a5a1b5433f0da08d22e16a30304bc0d324b4b711b26d42c73acd7061375311a9a93596b1c46f0a46e6b0367879162678d69112e87a6e11255d373ba2d1ba99fc9b91a0c73fa2c4bc6ea74329e8d8d731eb7355eae4126b74a88e9328b26f0682896aae9b17babadee20eb1b16ec3a464dd5c4488ea5706586e32d63844a4c5e44c873613b9127f246225168dd0d7a4dc26e6bab8c70d7574a8970d6c718eabd457a8d049a5d8eb72ae96a6e7e2aac2a54a7912bd08e9d52b6d1514ca0a07d4c87728decce916e2077bdc143b98e994aa6e0618e5b18f0f20705099d3e0a4c84dd3e0612f4f5edec2a787093489ae194773aa5ec31b02ef9d3bc8d7a31ca0a5c2460b8781d6e6ac1)
(k 7 11 0x1af351af5f26a3f9644d86b5c58e2675f2bf892be9b81a242b73519935359572b61ae6703afae4598b3bc8adae73531213535adc9bbcdc53e2455b20627d1b33aa84fd6e9a9dc63a06890b69ba6e3a9917b56d322dd5b01d502a14d832f713aa856f3f638ada675f2665084ce6f7b35a6e06c9)))))
(br 130
(br 108
(br 129
(k 7 13 0x50cd51d25e9985c76287ccc5aeaa87cbe7a2974f01629b2ade61e46eaa6bdee6a14a58dc410a999eaf63b5104da866a28ca511a113335194f529d6aa56dae2c5338ed040db790ef675886d508b398e6bd2c62d26528a52d6c5ef4fb2f05b1af1655eaa2c4a5a8ce22bb554dccc9e93d5ec76a22f21856be1eb71b179bb86deaa9b63cce6b39)
(br 99
(k 8 11 0x3b91a08d9c4a6154ee939a819c9c9ae6a8d12243cce934da8416c8ea2c45a367fa891b15daa8996ba540ba554982a9dd16a19a828d5495061aa8792aa7550cd536a51164e529a591d35c35d451a1426bd2e6a4fd4b33c9a8a14bccd36a309ad553257535267412664cd5b9a95bb391c10f9ca35821b52f135aaccd3a6b4d9294e4264e3612529c85191b3938d44fa077b8ce450539368a89147532420e3739b8cfcc0aa2155061368d2b27528a839c899d3d4b87cd542b7)
(k 7 11 0x13350c99d548db5c1af1b1d93735d275121e99d641271bb38bdccd2e30a772b68dd85af390fe9a88d9fcb0cd52231446ea67f077a5967106d78d88911e6bcf47745a46a254411757a8c74a587745a45463055120c22d359c8771ac8b46ea2915784d6aa4fe3a1168f8791b6bd44378913b855574fa13d8ed4cfe181476a6553887d08ba99fc6b9c68635c52dae779ace562bd)))
(k 8 13 0xbd1ea644ca7440c4d536914cd1426ea64feca0ff435e8274fe4dd460739272a8a8a0a7ac255c0cd57b2916e6295107550add8e1469504ea5536b131606c916631a12361164aa11353abce57a23a8908f31097494aa98a3a26c8d6352225d85ab8571ac4da4e1f39818bdab49f0ad2c93b5909baa89b40e3a9908d26e06891731749f4d8ac9622f73709fa5b1d269b81cc421ec718e4ba741dcd6b11853094b2bab13b95d113854689d12ab14dd460609b63c0c0ee975ea06b10ee29f815b87726d8e939ace6662c4a8a7c29ea5e055757526c728a1e4aea8a7149856af49998e9d15a15b7b04dc3e9ec72969f50827e9e56d2d7a93c0cd652c1))
(br 108
(br 129
(k 8 11 0xafb043adc44ad2e60ad44b955c895f5c5022af3f22d22a32daaf8d79aac4b38b8a6eda9ace453e6a46c65d17579e86bdd5572af3f99d04087ae487a958f7bb8842af58a237532df4b9acc4388ba98c759a897304b28ea85408bd1d432d14c387f25daf3558831cb74b46c2d8773da5c1fcee1327f6ba2c6b8f621e7f45a3c3c9629a89740a6d4a0811363fdc6ce77035a6e96c70992e2af87e9629699dc4b6d713653c1dcac7b26cf20dcb918a5d4751)
(br 99
(k 8 11 0x1431ae52850c133e6a8d102135988d6ea2866d4d6727517245a560ea1d666b9252c14d8919dc4c66a22d0283106214a5a1f5599a6d32b70b3d2d353184ad7b512251a25c949261ae674b5b97b1724ce6c5c82fb3d334cd2c974da8c2728b32895a5ca607f95d44fa0b7b8d043f87f6b822cff2bc4a73514487f4ad1b09c9fe4624c6b9fe968b3b850d39d2aa23093128269662990c298ce4637105e48e61a0a63351724a533a0875a8a0536a5)
(k 8 12 0xb3983c394b60eff510a36b95f989675aea36f09b932b72bcd6c18b8d46df3f2de0ff5f3b96e13154696a56bc6c26351b3a6e4f49325943544a8cb4ba931b2897a1ce51657d512a25895152b5e3635c7123435ce22727746deca88d7a186bd0c196ca8d9cd2c53ea2295af1b9f94f272770c52f93d25916546ce5966e0d7734f5af4b098a95af1b9a86bdbd3f4cd2926a4b899a5daf312d610e369f899dcd874b83fa945d666976bd4656bd)))
(k 8 13 0x7a975e96b51206296bdb985e9e6572d2065e89ac0d6a31d0f0c225cf2bd96b3c0ff4b0da9b6388f0f4294f27f46d7a25d5181ce42f6721035196a57290ee2af034489b4c89b40e62157a5c0e7252d5713e4dcb487a969317b2b94b04ab835d0e5a5965614542a5b2b25b0362b241354ceac0eb2581e5c9596635d5781ccd824cca8a7e4995196accb69339a8b2a4b714d4495355ca449ab06a3030ea928794b4999b66a4d492a6b5160af672634628991752e3d1320e2995e899b4ad440c95d556a64903b48951d4bd0bd5aa66a2c11262a27f5e8b38f27f2e29b81ce416f2b99849a54139b2d4ec295af6a32d9885158160af652b1))))))))
(br 128
(br 98
(br 149
(br 155
(k 8 11 0xb5abf33266af09d475b215fb8cccbb96a6c43d765ae66833060d783bd85adae66b309fa28a93069f968672bd1115a88cb61a60c51706afccd2e5ecb5ccd6769059d5d2a6ff2da58baaa2a11472d87b3c13a2059b7519f51508868a2dcc66d26ea28a2d39d86dcea2a10cdba97f14b8b5cea31112a598649ad3e069af9bd4b86abe665d4a52a4b5ae65cf862955d2a6976530660e674f2e6cf836aee965ac52dccc6a962399a7e5b4d)
(k 8 12 0x26267c45732d14d47c3c5a4cf468d920e1e14b4785d9bd4b41a845365a53696af90a0429a81294265767b41aa452d428784a4db4b129a5ad450c3e622850f52a7caf8a7cb6dead853e5b6f2375b2b857d4fb7cb4fe4cc8d8285529b99da4515428887b5cc509b35f99d0429f458dc6411d06678ae4d5b30fcba5ca08a7cce5a25aa5266978783d85d4ba84af9084b4a1af9074d26a4d91b13733ada5c8784dd365aa513351682968b5abf2d2861f314a8cba6c4b4a187a94cba6a974f90f444b3a3699cb566b7))
(br 89
(k 6 9 0x99a5b0556c4987f969ef1b0a8d25219b97b4b457c86d6ad841d244b6be90a5e371905ba990f446f65f5113272db5888ad5ee05f40a744b4d2499e56e5bc87ddc4919b99aa6ab905adc452e9b)
(br 114
(k 5 7 0x29a3c87958834869c7d35322969f237534bcb49a95e33c96a6622b5)
(br 134
(k 8 13 0x6cc3c546f6535518880eef73757ccc99a8aa98712a6995d82eefe9926375a5cb435e6625c5f20aa6b5e961063b26e99af6a598cf612624d32812ce27a0c27b5d7659ca6a6653696d72ce5ecc643d354fcdc968d79982be667b18ca5a7e6f7f3587b20a4d69abb0b7102d75dcbc4c69a5d92e53440aedaf4b29dcc1aed65d8bba594b2237b2425dd4ca5a7e6e035a7e2abb17699937bd92d4cc4eded2a7b5b84f814eee9f2dd2ca99ed2f4f2620832bca198d2cd65d898a4c9694226731a59ac24caf4093154aee6e10315126bb5bab433d5118ef627490d445ad9e5dcb6a65ac456a296dcd3e0f77b54c18ef617217542bba99b4998d3cc4a5a583fd2d769f33899854419a76233331decad83f081b889cfe5452d67d4d2e25a274d2499ec9f087d452206b2893c634ea056e9b)
(br 144
(k 8 12 0x1ec25aa15baec96a9b4b0799a9539b84c935bba94cf2374d96d3c3652e9b0b3d3e9a52e6a2eacf4566f1905b364932f8834dc5e0bf31106670be67cdd5a0a2a669b2d29e2669b358c97b25b5319c678c629a7533ea6974daa4a78afccc23d3d6e465ae25c9bb64af25b8f319330bb569754dcdc8a95e6309b648b9cd61e6baae4fbd81261ad5f4b338bb9bab44b69a29b2d4dd9f1926a2eccf0bb41d365a5bd3ece15aa10bb5361f350a8c56ae53cadbacdc5d89b91c24d9536193652d55a2eca685debf4dc6c6e9f2da9a04389322a69a4752909bd2a334da49312955a324a92642663a9491926e9b492d897252b529a94a444192d948a525ceaa9498bb52c5365b4f12f190a935a36ad12d454a55ba6d42081102c935ab44bc655e9f)
(k 8 13 0x2534530e5765298c144990618c4dd4c31e5d2e6bc6c26f114a68a0cda693f371369782ccc35f1e466ce2ae570a6a0ece672a697a784099226e0b4d136a525d3f2d0f65b9530f616a21f4d2993d76b717b09dbdd4cf697a796715d2762b7b1155dadcbda5e3222a5ce975321f7b111bd8d92972da9a5c275264162254e5ab74d89b35c5ed2e1b29d04da869b51a58b3cc4a513ad75dc3c4154d5d8632e6136b5bb9ae0cf5adcd659bd4c2869a67d9e972d5493715e43e8a1526b8bb9bd2e5b4d0a98785dc3e8a26e6bd2e5aa50ca0a77735c968a64666e6b96e96970995ecb74d94f133375dc553f35))))))
(br 80
(br 106
(br 154
(k 7 10 0x1679913745886b052a2431959dd4b99159b890deca4ce63246427d8229ec152f030f16d349990d2b8a7a1a22a795695c20d8f333087d1c4a58b34595431cf29b498306320fa87b04cf672f65ef073735a642b6420af8cd2d21297773b88aa437b12b4b9b95b4ac2a8466ea6b499671225a99c5a9e506242794dd2d8ecf)
(br 91
(k 7 11 0x121a68a69ed829520aa6a7c149a29ed3ab313aad81e507218d90d0f6536372116ddc2bf55534536373d90844b041373bdee42999ee1a0eaafcf49c95f99c342769243c1ad8227f1b33b9d3656591462d4ce0d6415277b6089d40844a4499a6ec14f826e49a4a75669b17b3580cd360c14d91cd733b98959ae1e19c790793aa0a45444a4479a6c6d06c7)
(k 8 12 0x15b4928a43e7ac726299c3420ab3a48778684991256d250da18b4cac3066f21afa3413ab32568b33c1bd660d6c14fccc486f6183334f99e6e2730d2bf2115f90d5c59833ded266785ef066b067bda4d83373b8a0a0c86d2c97a728d94b16a44a0e676d26633ca49ac076671ae67732392f2d8675fd2b182182d391ccf33a5ded8e9b14d8d8598d66791e7222c60ded1b0a1e6ece6baae06bb5a2c2ef05bea9b7b9bce41e4c3cbd4d9cb1e9246cb2a933919e46eb226e3048e95a6d165659d370bd8cfb5d166e22cb5ace7b5f0c7a7a96ab91b43cc6989ab8cfb2d2e7233c6fe966b0d66799c5cecec795d364319)))
(br 102
(br 84
(k 8 11 0x1265f0cb4508d49a5425b673b9494ae6e25696a8a6525ab512bb2a8a8da09494ad1b2572d88b3c29b4b9592d8695b165b3caca4a56ab92b33d2e106ad639168a25a8921a935aca40ef4b6792f5983bc6c8d92d4495ab3a981ae972d11ba12724e7724e49ca5ba3378d7a1f1b63d3418f755165252d2f0591a6eb199c9572a2c799d6c20c969dc224ee4ba588933c3baccd64e5332bf2d3ddde9256cc10a8d6c9cb0666624c1969746094b56cee569a61b05)
(k 8 11 0xa5364c91935f27252a22cf04b77a24d4b496381b35b3bcce1b0511b3b83bab69233d8e0d72d2be1de0b3386d0c4486d33c57e7a41537cbd24ee2554533c9999eafcde562949594b4529a4a6da33d575debe649dc2536bafcde428d0a5b3eea2b6b333d06236bbaae7710549a5c3598328a4162a7bbd85ad7bc19ad173729a82a52c7a4846869326eb4d08da68a7d265345959150abcde2a4ab242a8498d67746d364319))
(br 100
(k 8 13 0x31d4f0d7651523070650d5731c608aa95e0cd699d14a5056d05322eeb7d0c2b440a753733a68bb09d5da6ea65348d14d46a542ded64584dcd68b30536ad90c5425d33ad89ba68ad15a9d98827cda5dcb420cbb4d85dcb5535312d4a8a92b48ca750613a9b465165444c68aa92b6d9262a6cb4fb4963c146c8556084b6966b0bbb04d677044b04d6afcdd1a11a6b0673b819e2b7b45818582779997737030466613ba5c1862a6084ce2a610199de66c152889106754eb1d364a44e857d34da534f64b9d40d65dcc68a29a3d92f45306663041d55b3196c1552136304d6305768d1829518e4ac4f0fac74da756f0d)
(br 96
(br 130
(k 8 13 0xee8ca4c56936126a9126969320ee9336a6d8f5329e4d97308cd14f62e75b2334b3ba54a79372d2e81dd269b09b1989b2389b63a9454a5a95368c72321d58f5507ba7a32950ea22d5222d8e654e973464a7a329f17396cdc549664fadcd715257d261b4d605b3a97335dde667746835aa4af89fa5854d2ece772e64a65b3714b45b1d5b3528a0a93d9137398a52555812d6aa955bba9aadcbc29aa9e242a55a69c08ada6e23319c8549373709b389129f1774489bc4536b331c5de6a2d4c7b58b54d433adcc715f35844a5c4bd3d732dddeb62e25aef737025d3d2e1ad3f77a58930332294a56984368aa297774dd73569ad367799863dac21f37a9aec5449bd4c1773bcce875fcd8a7eac63b3d33b5a6c6c9519c8a594d2e5b0d)
(k 8 12 0x3ea9449a6424c9fa5933959d49094a52457e8b2194822a6c1f573338931acee8d1d41369f94a966a137214444c89949a564a49333e97355acb41322958f4914f87a6721a689ba5a2551b4d13646b3c4652a566b67514a0ee954b4ba254fa1dd1a999ac540aa2787bb9a6d4a136b74680bb7b0ef734da94b48a2a2a9b52f02069b4d1515b9a366e272a4d345cb3c4dc9b8b69a2f73767a34878772e96a174196e62a9ad1a0f6650d65b9dd2a999a92121e4e85546e041dd1a0ad3491a459a96a17690a6c0cebba793d4b2d9484dd2c5baa212ab72a435836a94ba9bbd8a912914b4dbdda4516e35199cdc6785ace53214b4f94cb6230d))
(k 8 13 0x968969d552154994acd433c992a91a27a4aa73359089a93596a82a563c544a94b26d6a176550e24b672b512d1dc95cdd9e8d04b4ee7b0ee9733c4b52a33d6b75388ada2b9525acf9c9d41dd9e26e6515e774a83b93c3ba556a999ac342733dad81de5a8d6795b11acf1761ed2e4b59e26ebb8a84ea5c8ab5eb6959a9191528ca6b3d1525166b2d2742e9165b823d253526b394da958e4cc07757d6e1dd2f7b31e675b09bb59535db3e1b05)))))
(br 92
(br 108
(k 7 12 0x459e6eb2108b90c5467c349a867c452a0a7d2e6a908c795c754a086af99ea5137151952be67de66b0d46cb4035a6e87358a846c84a36ac642f6cf9a850cd7b0cd54a4b49d19e8d8692119f356ac3c33d2e52888cac07f6130481af92d0bb96a044b9768d67cd52a26290c7499b0625aa53a99f355489ba6c9c9aac19d4183338e9ab5f0774a87b26f2b4bb3e1ab5)
(k 8 15 0x751367f5ac848caa64de43150b50a6a5498ab6ea4dea31590b2457c2dd16c926e9ec6642d505ba5959183294db944d55a1a54a8c89526a26c1dcc21dcba286a8dc4d335869210fa5b1de3aa54b83ba542ae5b4ac55290a595a431d1762ed4a5ce1a4ac8695b4b3b90d34cd51a26c266bac7099a8c844d8a59fc9e266a67719e52d320fe9919f4b2dcd48684dacc26cfe9f2d886a6b392964f3bca56a2dd192a2a1d4c52898a54a5568775acac45aa24655a545195ac84aa96f31e95ccebe2ee555373315f8a9ae870d648132a5af85a4ff67a1ca42d6961528b8d9294da5dcb2d01ecba954b81766a46cb54a4cc99899a942899e9596a5e1a4cc256a32d2720fe9933ea30d0fa3d8266fab3ca4fe4b59f355a8b516a151a6a54b595a1b2d648b546c4366e67ce5ab11))
(br 89
(br 96
(k 8 13 0xad334264cd5367290b54254cd8884d912952b65b050d5525262c298c1495b3463ab65b0f15e1dcb615f2baf80fb49a6b55210bdd3693159b86bb0e4ce6f11828d70d66be1c267616b816c9255c3e772dd135f0779988ac671618d4595735e0c57f0b33b58c698721e0ca2cce57379691508c97dae21a8ad256e9325626d8d0d6895b91b6bcb61e8d1eead93607f4dad7373b8f7257375792b09b60e6e62499afc740db538d8c74dc1431d574d9218dca65a167a9b0e5b2329a9359587f4cc26933209dcf74dcde22b511a3ba0a8c889464469123b8336934319b578ca4c2a48d9696f24c31d6e574485795caba4e338b04565e4b8cd6d161436bcb44460a5c65a7720a4cd5f2934303fa74cdb8d4e5a892b7198d866d0f34d24b88998f6372d133cd87fa9aae2ea99c16b7114d9112de6acfe99cb65697)
(br 106
(k 7 11 0x9c9e42bd57908ab9dc90abcf2ad1498a94d9ca750f08db3d268887533d574dd5eb50794588c96ac78d887d4eae3349d22a9c9e48a8458de3cab59a1ae6f4ec169227226eb782a74639678cad622891193c96a22cee14d9c9e43c8934ec16922435f55c486324cd1a5acdd5e99)
(br 102
(br 150
(k 8 13 0xf7163372c225d6357252588551bd1a7f0b4e0e6f212cea9a86c71ee20a8c99e7bcdf2609b9bcb1c4a253d0b72bf3746d866631c54cddab13a312895853d46cccd62c283020d13713f98f05232484aa1dcde8d45dac3b95a25c4badc9ca7a8d4656261d192b44189edbd2e2a787464ade08ec31e862c256dc4b899f3da98f799954486ee21e90ddd2e24c5b639bd5218f430b7624378b63baa6e2163719ed4c7b890e2529bbccd131b1624e42bf41c2a9aa908325d52c714ab12a94126f1d2ce9bd341d52eb12de23a83b3b1d132b)
(k 8 12 0x1872730505ad44799b89cc15177b12f82d6c204894b9521439cd4e0a54cb7286c787c6c90a324644552144a328bbd941466b60afd44f6b5243193bd5c2dc5bc6e1e69c24ac4ad1374b8b15ba260a23622c1431b1b5b92e8d2369491b4e60ab18c8891137b4ac5d65614b4d8dc3ca6a8a2c62b19232236474b8544f77b30f6b9bc14d2162a2a2b190a8c66f61b6722a5519984bcbd67145add7e37053bd242833911b295a8a0a3ab50a5a4c144dd2b5a91b82a349083d882924b68da4c65120eb190419be930554abc95895ad66e1272f2f65ad5b9989766e3677828416d615bc5c165f494ac59d2badc6e3311))
(k 6 7 0x5ec9b162125122c53662c1f568449438d9434dac52f2d1113c95744652445122f65ae229b9b82d129b5a6c94c6e5ab5))))
(br 86
(br 87
(k 7 10 0x67cad0503bd9e424862b190b74651219e86c1552cd0829ac20a6ba58ccee486ae1e4b50ee8d9bb045ab9460805f4b3ba2c5496e6b9089bd0d5b1373b96e8b868969bc2a4d74b3062a6673728a5aade56c9)
(br 73
(k 7 10 0x16a455170d11b4186946a325ac84379060cf37c14d623683236b59094b22e1acd045d2d0f13645cdcce20a9683f5f4dc1fc55c96475164996d2cee19c27d3690a1a775ab04868fa4a44c8199dc2eece4f94d2d6ae5)
(br 59
(k 8 12 0xc76788f90a2a791164a63629b1b454f2cd05346b0426222e1a919c8918a87922c63c6d9b050c166898b1e2a52c5b94a16e8bb5e648692957ed6a6b042cf734dcd77590b244653eaf8e59b898a7eb657c2ce4c72ec9909ca1311ad9321396f7374595f1cabdcdc8f26f4320a1832164cc53611660a66c70d5b251628a5ac75832139697571523c88931c1bd130d828cf11d40a256a1293e8a5ca61a8d728a5cd457ed64a6970d053d39a5cd60a7909aa7e0a3aad44d96755c1faf9572be23e3b67a59330d34b0ce9b12bc1a2e6e8d60821e0d6f2421535f86ccc219210eb0d9989090dc9cdd165250d26e4850d99ddc292afc366621b339b90cd76b0a998895415824c498c846255253687670d64dddc54a86c7b782d537212eeafc36674b045cdf06b784399cad932d)
(k 8 12 0x4a88363b54468536ca8a9e494a568da0d9b0f06b46d9b0510d4548a98ee22dcc116f1baf84dc544d89bc54d77522ac10835b90f63c6e9a31ca982b2422d8e3592b4784599c9088f95cdc414f25ab1d8213341936c718e99cc490a3ca58b5b1e929096526295959ad927286796294863a0e5623e370f18e54c1494a1a27cd6e516918f8d3f93508f9ac14f246b045048ad3454c158e31d2b10d21a6c50caf1bc194b19c54a86c7b7886a7d2b15250d465dd061d4609ad36c799b24d32d))))
(br 108
(k 7 13 0x52d32a514b2965da0d6a25aa513d0196cf4b9ccb54b052b656cf61314c99576b54acd408b9b89964c754a23a750ee9903dcd5329515d9aa3a815ac844e864c74968779ac154ac71461d42d91697548ad92d32662a94a81928945adc4d532a94e899a5c264ee414b74b0ee2637b52cfe20a95ad9ec52c9ab2b314caed6b0d)
(k 8 14 0xa94e849a2c49c3c14c77436968dcb54a9701252b159a89a9270f26a4d4c2a6b4b0a5b0d56532d86a342732d4a81fd2a9aa958e14b110a2cdd6e54419477459775313594d2d4b2d86c14a5a420ee4a4b60b6c727ede99d2c9487f63c6e5a56cc720a3dc3622b52422b70d88886d2ca98b5908a9a96a986dbc46d6a57d7752e1b339680f645cb41dd5243b7845aa4aea5455052665184ab0434a756e4f4359dd530da4b2452e42485054648299277a49211574591963c3d05498c198c9cc1622d52222363bac4a917629a94a25520ef8558a365a2534b444af93225c3b912a594cb56ae5)))))))
(br 98
(br 130
(br 108
(k 8 14 0x54e2a9faec9fab63d936972a64467ed71769193f12f9fa5a896b89fdbd5b1ec88a6d2e04cee3494a6ea4cdaa9109fa5b892e375a4a52a12b629f69969354b67f1136c3425dae46c7b25c5255152e669b5b899a6c1e52e9fd2d4609928d44113514f4b29ac454a1926ba8c1ae9ed4622a54a86a94a910d79a89fe2575a4a52a11364b96a4f54b1136c0c8e8bb87a062ee7e1bd0f4b55b126418a090536a5096a0cc288cfcce26c0ed76292474de152317147435e6d3620c8899d773f9b90315b23a4319e069f96c2ef4b9694b9fa0c08928d4492266c988a6d2ea9123a5ab61aa388cc46e930f4885292e2a6a5448baba887cf496dfc1068948c9ea95ae2064b4bd2d325115b44a4671a889b82dd452e4dc97aaa449f93f9baec4fd768db5e22bd)
(br 136
(br 150
(k 7 9 0xa946c94903448b54c97724d534b137548973349e926a9a5dc49489f2f5124c86467f3754aec5d96246cbb5ab5c5d8da1b71227a4dddd525442969b999ecb893e4a830d2cda898182ef133d1374f133bba6226777b6d2e1ac9)
(k 8 15 0x2529fa366713e64a5c8d97629b0327e26cb799c35924fdae2333514d2ff4f86ccc548a6a7ca9649af3f1526b89b1f59303baad41ecbd5d9332666b46c1ad1b4fd54bb4c86b146254f6137333ec0d922cc649669f5a94909f4d96f9ecd44dd665c44fade6a26eb305de53719ba7e1b3307125c32a1a154fa1ad3a894f98b4f426d2f715982da5c4bd12d75ecfc4ce9613da58c42d93735cd65784baf53d8def47a4dc4ba9a25f559e97b570c9bf89f2f443537bdb8cccaa234aca327f21a599ec8697a89c6852e6e5719c598aa9ed36b74ec0d2214b27e971ecf435af416e9626f4b3584499d360e2832068923697bfa7c1129f232bbcfe6ebb27a13a7b136a69f6062328324b4d31b3d9fb25535113a06735aa67e0df512745b99e062973346c5086b54919284a7a32a9a5dc53ecd))
(br 140
(k 8 12 0x634ba44a89663249754d2427e9652e7aadcd4a89622c4aba84b3a485edfc2b566b117a4fa866b1515226454ac6ba292a925c50add57ad848d245793211a912d5429f04bc95424dee60fa9123b7b12f69a4817d765713697abaa48e93a35cb325d222a458a464abda88bb2cc2bd922442d9ac5d9bc8da0d429f12e5da36bd8acfc546aa9ea6a13e8ea5d35a78ad99e5a67b2915bbb9af352ea5a854dd42a6ce30ac6a4464aa6ef4da8cc69611b92d448dcf459ebe9ad6e7e2ccd765c30775cda6c5fe9a3fd2e6f03)
(br 100
(k 8 11 0x1432d099495362f69b9b89b6a496aa385a5c0c578bb96848906af27b2d548af1762976f2ee7a99cb61a25c5192e13e89614974b044d2d3e1af4b519ac3294b255127b0a8ddc5466f7b0972defe5466f4b9985a52ea9ada6e073123a4e9714ce5a2a226d428920e2a2ee5d9294ce966d8684f8ab1d23a9d04a9e6a299cb44b8954d86b29a9b46d1226c26d46951b4f7158190f19c9704dc0e3a24a9d9ed444fc2f9e88356867266974dcb55349)
(k 8 12 0x1150d7a9cb44ca6a950a8c0e2a1367996acc1ae1467956d2e5a2662abd14312fc54963a13233d4440d372d87aa44492d4d896a25ae1af2d38a4a4552d5691511296d9c92a5a8ac0d7a45448d452d04891a244f3494987b1fe06b71360ae1b4b6918da5d665d52d05dd065a9a832d2e078519f4f091c3e9281d5c0d37f868a8dc69230e4ed7443471c49335187858e14cf2ce5a2a2547369b52e073702a96d1bad8b340c12e969fb890d52452e7a4dc0e3a2645b0b3cbc6c50a4a9b87a5d5329)))))
(br 114
(k 8 12 0x12da8c542ed6ba8c7425a814b9035a92524ab5588c4d4ca8d7c59d75b8975af9332074ba6c3415f890c61fa14a625417e9703a6c75933109b9688d9372d4b8224e24ccb56a26e96a5c4cad5720894c8518de256ee892ef4fa696c28c518be7a172831465f4494d4c53d29a14214759e8850eb4d44abd932129633d362f4a92e29902eedb69136248cb794ca365a19e9ba4452ca258a242cd9e13537136b9d2e9aa904ce964dc34534ce476b3799b81c6f22ee1b5196a656a4c4264f7370a33585da973129dcc0bb2fcfd0614d2f4f0a3b9a6e26251c34becb44e8a34a851d9d514fd34a225ca3318b50bea34ca259311)
(br 108
(br 134
(br 155
(k 7 11 0x266bd98c224baa230399d2c22692226a225f7325ac2a26ce1d48a88f209522252a990a328912bda98992f4ac889c197b119faec21e5ddd6625d62a204358be6d5b82166244aa46d0c9549acce1039483398d03b8ccd2e9b151889512222bf5194ccd2e4855905ae0eb3119f951197bac86472b)
(k 8 12 0x1319fda4057ab9593f2524c532a92626d5dcb45444dd0e630f04dccc4cd36a96497510c176ea219034e92c5d6664ccc69b8789fd2c22cacafa462a5935b12b91a5a7fc389b57c56c9fcaca7230b690e5626d3b0fcba5c5a84da24999ed924c496a1f831aa8888325d93710ea26daa20d935f17620c976494b53e1e43d4f52e5729368830534984c97506bb0c928863af92b53e527b1293253a2148d2e5426b0979f9494a53a45431a5e1e2749796a6d02b72ce26a94dd6a2888bb05eec6fe05ea760729bad2e622ed4b0bad1496d2c64cfe622630f4b49fc8ea265b9933099a88bdd8cc45466698dac9fcbc2ee5b114494b18c545752d697032ea4c6de2dcf64b4a8c3d77532b6a5cfe7a07f28e468d14b51b24274bb3f91e48d46b5123a888792c432752d3f818f2f6d0ac21f6b118cbdd6be4b99a5e56d7))
(br 138
(k 7 11 0x26f7b176af192668bb26e3b3f026e3b993c95f6b282318c9b68b708f0faedd45293d648c9318bb09ba0cdd320bb9edd48d0d7bd98c5da666a9512e3591916ec93d8cd9e4ad8853ca5c475924890f3687931adc4a61e4ccc6674d95f35e370317610fa9a7ebb9b90f6b92ebd)
(br 140
(k 8 12 0x5dd145798c9ad752d28a8e91d3a88ea5e520ce4b8d69b0feb50fe4d87f4badc959ab3594b4acfea331c0c326422bc570bbb897c9aabf310d53ac8e6e3244d8ae3f98c519d52e9512d6489bcf5aa106853563a0ba6aa233f2224c5ab2d053e233f4189fc452f1db886b0831066beacd620c40a22973fdc420d124be0cc623a9325c850cd9add496b54ea27b034b44c4ce8513d81c4652a9025d2cbb9892b15c5d97c27696445773148e6e0899fa0c4c50a9d6b827b87a8898a15114ec0c4fd26ad96c2b896a224b3fcad2ebd)
(k 7 12 0xcea54a44ca54bd1064cc961fc1533f8eccd36485335a53f9588ea6c8ed2c5e8a92f4565c4992f48b2b96a5c2072b4b89b12b9bcce7e474d71ae2f31d90a045d93d6ba549682f9967a4f662a94c897256a91af0394ad45287b25aa560e562252b4c896a6c1654aadcf4106cb97c9bd467a27b713191d4b4a8cf5333f132968d725e7b2b5482a6da2551a153314ed1452d8331c7606c9))))
(br 106
(k 8 11 0xaf8d72bf0f419432d15e19caf989331af3fa48bb4c428e62a0ccca0a62a996b244b50643d1a21e835490f18754d955b0852a65a153652573dbacdc3d93e17d0ab7508144cea90cf03133369762655f54cb41b56e9babd93211762f5421770f0910d6795e8af4fa864227c878bb4185d97c5dc3e6e990ad8197a0ae854fa863228456abc5d8b74d93f28455eb65dabe429f1422ee5a086b757c342e34d4084dadc26d6f7124a9109d40932a1a484dabf334de430364c545e96513d3195b5eaa63213f9e93d99cdc3595799cb41532d9889d4b512bd15213a5ea444fcaf90a5b2b9bb3d422fa4fe7b4513765e7b210a9a9a660fd77b2cb42433dcb92d4f6de4b44c56f4b296be84dcfd6f379984dcfc2a536a5c198d9311)
(k 7 9 0x12d2570f16a102ad5089d4b61f3725687a5a97081a084a61f2db58cf19e9729429433a5a99a092d19e529326794dad43212962a4999589996833e3a1c656a914b8e92995a656a052e52a5b8a7ca59064b93f02cb3f3b699bcad4311)))))
(br 92
(br 114
(k 8 12 0x12914b8ed44214bba2eb67f14b2163aa90a4d4427b21af9fcb6524a94585b0a4c74c65454940e529b14913729bd898898dee2b43368a4a6e428b9b8be86d45845da66213746cc69b90d7c918b1989852e30d94d0c5ae422876b4da975196a5c3565a089a6cb64a2969b03c9debf2d40e3a2f69b0a6d9ec236226d335186cb40ad3bd2d5252d37039489ba6ca6977a7853d6734ddc59ca536086cced69ba8cb642b517614f3a25f0e52c8b8196b25b1b038dc53196c3686c9)
(br 108
(br 134
(br 90
(k 7 10 0x8311d10e6e9b10626c8226a9b8a9124d46a935bb9dc9ab5f2a751331d6fe2969eb5c545313acaeea1dd376a84feeb210289d4ee2669740d441d6de5d4d528cc63b5f142548832ab773b85488d4aaee6e4e47b0564d477cbcad2ecf25613739137673b9ae0974b2f69b15f65e1e61c87e5ea32b4b92b0da9b0c1a589baa8304da9bb39dcd727899ace7711ed70432567fa8a5d4729)
(k 8 12 0x9bdf9fc2dc2b959294dccc234954db3c33d1a3a81dd9e0913bb04cf35a365230460b3daaa10ea94867ce52b6a82ea751517a6ba552e19e9b1d4c58d5b58ea4455141ce488b5c9a93622552bb1115466a5476219f3563cad1b2d0d52565a54463838b1d7b2d4e82dcd73f29248975a8a5a4ac0c73bcac437590aa51a19e90c7435d1b2915212c5b3faf52e19e8d13f429d40ee6b46ca45b8afade56d550c8c07538d4535458225ae8b548674d92d5a49b098b1cea22d7a9d4181ad172333c216521395d657299ab046a99e44aa43a863b3e6a31cba8b74093790c544286d0d6c72ab06529b4687f11acf0cf4690b1d05326d1b292f52e09b67a349c99e2dcf6750f633c31c5be55366b46ca433e6e5bb55430f))
(br 138
(k 8 12 0xa10bb9ba1ea508d3c8468f2a5ba88d60d7416b7b948eb1d142554234fabdadd351559194f87d7d4a8b0cf43d422be4dcdcbd9165bc6766d370f5284b9ed1b12e474ee9b5ac0c05d91d368d25e5a22cbb9188b19e53e529b87b1c9a9591194689cd865b353a93316158961ac93da0c848795b11b7b6bcd6be4e45dac44bd64afa3281846a6d8f4104dc3d1a8d92d106c75dcd59e9521e4e50f489191e48d4788b4b91b22d4325b3552946bd)
(k 8 12 0x4fe57511533515222c548a37133d4a5ec749a895d5495951206f228dc4cf5284a87f52d4495cd57a4d45e66a0875552c752927ebd46cb44fe5647454a7f2b969351feaa0d7818d74c55335948b3a624b5032551f3567ad43391a12c674b93f0574bc0d16444146e267d9422a144ac9b67cd58e067c46ca652147554929077204fa0bb33ea33f54c741ae3be160657c25d06cf4a87b25ccf54cd56a0cf88a535526267d9422242d46aa1514c4cb39b2c740e28b9c838a7455aa82228354a242d916974284ba4488a0d2b3d063a56836782584b67d2c35d5296cac489075b4bcd57a33c41af41021ad424ae351a5ed541767baf99e5e9210ce33e368d2f6aa0953cb3e5b651061065dd7cbd10677ab95f1034ff168933e6e0c6a95bcf5ab19)))
(br 138
(br 91
(k 7 9 0x4d851a5ac986864d0451c66075f07959a1b4d052a0c56a36be0ee9f43c5947e4845a8d1168da0e9a7f14228450cfd6628298931afcb426d2242a861a0c93bd5c2ccf64da8642137371170f13743e728ce0c337379087f19b4dccd5ba0d7e0675)
(k 8 13 0x2071914148632bfab48c90d2852d467362641acbda2cfebd91ce446a321370d27e57cb7033ab2456e8625a812f4535033940c9cd2429b41878bbd3673218c89cc64afa862733f273218c9d48e9239c9fcef5711d3f8754f89f339831fcc9b3cee1dc8c95c2b890c64d7830bd87abe2af218c9ff1640ccf0eea321eb30c111a7f3b88cd3435ddcae2248c9fc909191fe926bc1a2c3b8909d7063f8c1206679999e9bbd8a155c679dc1930d485363fd7c28298d9549292c1bd9491370d99d0c22cb39c88b504abb0655d493f99f7511ac190c66d64fc2650a8b4349aa7d7737133a08878bb5ac84fe1233fd253fa188b46d5b2ee6a1465717aafc0c16d3e51d2417b7b2b9378188b909d44587940d464dc11749b5d5d3e7f2ee32d7))
(k 6 9 0x1494b48cc4420e423f895cb66a548a1ad72d2ca5a96596d9cee327210bddd643651822572196a7f339b850d54be93d50ce4134a95a896d9632284a933d9c136a9257355093d8ccde22cf))))
(br 107
(br 114
(k 6 10 0x2c48ed2c54a2c1fc3da3671588a3548b121b1146cb41212ceb65b0713b9ec8d589492257322a92a528d60c8c8195f5890324ab12365daa6522f44a912b1909514d44c5773755622b5)
(br 108
(br 134
(br 84
(k 7 11 0x24c52ebe8305da0d6a11783106996497c13a45d2d060da956482ed06992556b311460fe49a652a1b44c8bd264833d29652e5a2ee7e65419752972d2573f3bc8c4fd0616a99174ee18f6f24d3310c27ec9c9923a8d6cb624d1622c96af42a24125ad4b29512f56a4fc3fc8cea7d0c922cea9595a5c626be3aa222ca3acb44bad57a89)
(k 8 13 0x20c22d053784592d73225067110612d3d2a69ed46d64f553257359c9fc5453d2252b259160a6c107fa8a24d68d0f607f4acbe4b5e87b4188f20c20e6a2964b2ecfe414c87b2b63da0c264f62351e484551332d3faed2a16c7b13f3bd442aa8d52cb615f25a353595ccc57c6616b57cfb2b15f3b89926a8ed7e56412594b2d8f67f4bad44b8c5cccbb5a82bf23a8ad4fe48c970994a83dd2d2b3bad66a0aca65059fd85110994acd4c0897b0d7c265124167e4fe475146a8c204775a8830889826b3b8a5b05168d10612ceeb54c83dad430516c910254482932c945a253ab7))
(br 130
(k 8 13 0x932724ee142372da49dcae9492d55d46a5b610a14feb6149b7a96364fd6a4fe473d11b4a85866b1b4a5422535f23aaf91da8a348d91250adc8d8a15acd67a06ba59dc27a895b9375ad4b51a2e330303fac6a25249ecb4918e21634946d442ee4608d529de921515dc8e7b354a89309dbd89eaee4613a9338cd44590622cca19c379947749a35420fab1176a102f9f56222c8aaed428d045a4d429d8cb1c458fe24445d453a0559a93548cfea5126c28ee2ed1bb0ac45284bac4ee29513494a848d6213242d4c614454a7f123455628d246318a54545dc8cfe0be4bac51a9523650c4aa07513f9514451a899e84780bf3f3eaed2627e774bac44b88d608546972325d064fc8b44a7632bd)
(k 8 13 0x132c94c42672b2365abd05e8bdca9566a152b72aa4acd66264cb70a55ed445ea242f6a22f49ba666a959ead49f91663832dc4754a5520ff0312911225cad1b3f85197c894a576a95a87f16511b3513f3eaed261fc1fe56774bac49a87f4b9ab9884b92c38a35824fca5c8c9f84d696599897c45a5d066ac146733d12d35c75129d0b53b88ea6a832f8b5112144e2839889310a839183f9265d4baa57b1914246e064742dc9b8859ed7e0663a2496a7a5b92946a854a14b832e2752422c37b2475b9ad7d2a2365da542ed1b4794311e31c2fcfd27193e87f1399ea352ab127a0ae8b077a49fe869aa957b15)))
(k 8 12 0xb55bc0c2970315b81ade529d0775b83896e77a898eb1063236b74498e15d5b26f1981c54197a294b49a86324466604c904a51467a8330460c1411944aa57a82c45762dca1844af68b46e7e4fc2885d44a2f0628c6397a909490552e8f2bdbda2d271909baf6534bd4fc64f21ec2dc6d6a224869133913a4fc651a4cc5b87b22c45e0e32570b33d8bdc65169350b044658e464ad81886a3490adc4588b81c64ea1071b08b8c94346692c70774b56f0d10d2be9bd256e4de330344b262ad5)))
(br 89
(br 114
(k 7 12 0x224a91536b089589537b07558846ca4bd98d829b1115489b1dc2b5168d9fd62136a912a15289c5943090d7d4336d3e360ea714dac52f2d17b4592505f56a2c4485f56c841528945a5d6203dac5125ed5a8d60c8c86886cdef64b5368d812eaf2123626f034dca582236a917b2f70d4dcdc4a66a0fb3560d5622b5)
(br 106
(k 8 13 0xc728a9caa456d8e55481ce68aa111931919829374ac9b98e8350c44272a95084fcdd0f608c704fe6d37378289b93f05889394c4638c74192b105a4dec50db66f114eccc2b44ae5ac712bba92db5cdd525c51d2ca98ce45155a59cbdcdc16c9d0b279adb1e72a18c90516b2b13d5ac749b8c709b99cde5627f1941a8622cf0b0c8e724e4ae2fa1066b45ce4bdc3e6e13a45ce50f6389babe9b26f352dc2c8af236790d68b08bab98e4d96f7156820b5b9f883a7b1c5c6b66392fc3822f577b56e475705e8b357c588b486d613a4595d7518324eaf3fbdcde722748b87c654217f4dcdc1193a91f0e24a234b750d845256b242536937babc6646142b5d84998a14da7c161bdad6778c9666f392631d0a1238932856e2dc6396f8b45c3d8315)
(br 130
(k 8 13 0x9121b334549690d99a2b3910d15ba7d26a24e9256793e2c499d3c5449d99c36731109be2d225ecccb1c9fc7411a591f4659ca46924951d8184e66e7b18f1b139bb903106a163d6d9e2f53540c488ad81939a4ac449849d6d8e1393ddecbddae6ea18ac64b489bc0d221334e4b7772be87a46b71615894921ea95094f86a333729249488c36728bbd899adc99933a4cdc12f0ea7a6eb78a4d3ccbcdcae112912b454a0cfe8b2be163495b94f6398d5ed339b9aed60b6c12b42dc58b1e2a12ec114f92a44ad99dc422cb756a33550276ee63c3552b284bb057a88ce6b62bf5b09996f3619f192f640d23552b6bf770774666a56e929715f818adac692b70ad549192b56215aa92b71950b1e3729)
(k 6 9 0x8e84dd03414759e4ac4e66e7b12eb7142ad8a1958a145ab652a9067ad55233c9b99ea950c44153299b82f44298c972b17b1505b4f887ccc9317a8925ca52ec1))))
(k 7 12 0x26cb78a89b67b541ad1d6789fcdc3a9325797abb16a2054225a6b46b3daa3336516a81102819d482d6c878c796c8c4143486540a84d6cf12d5ab9652a909b94838894c1552a166b044b4e25b8304d74b292969434fadd9a234b701de42cd5ba2c2a8b74588b2d5362dd9a758a841aa4b726216e4da85490a92dcd6197639453731998c12bc5496ea194c153ac9))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x20080008000200000000000000000000000, 0x82840282222000000000000000000000000) :=
  (br 130
(br 104
(br 138
(br 91
(br 80
(k 8 10 0x14913f8c91ba4ab4a8961a49499aaf4516322c3492928ccd57a1c2a2c644f67f310555ea9a9ed2762511453869a545b1534ba51467d249fcf470949d8d34da03224d1428a9fc6549cdcc55a670912548cad69a2af9d4bca4d34ba0be9529ac5368398db454d57a09b28a364f02c4926da4a333f56a4c9882aa647927751bc9b214db893f4d417ab2dab88a8dff3659eca738c95128aa8dc457e8a2eb6da8d9e5243d37137ba8bd1ae543d96d5367e2c3655eb3c5854dbbcf6927d)
(k 8 14 0x7d544a0ab491a6f4d2824666f5d17b6ae6f671933f23294ace4f6624f5332d29ecbc0d4fb29c189ea549f3d92935cfb91d5c6ba62465316a823d9c53b5e021745f19427ce6793ecec4c8914c54e2d299358b4d7c4c9043e8589f5170f3c86b4c59233c26eafa473f3e9af3d41d244895f0db233584da14c56489f136299b429a44f227a8b12a488952467b3f41abc264fa29cca27a9941848a9c3ca6c1492a93d3f3c93d41a658a06d43cfc4fcfa9b5ab6405136a9ce657c266f3233589fa9c9f5a9490ad27e92d50ba4a8734c93e7d3c8c1a468b2623e92a25f8348e7b3f41af43e81f0cf374d8c5163546ce9fcdcbe7d8574fa4a94c2778db393e0d4cf09e33cde7e9b3c93f17f4887c2b4fb3718a28b3f9b97c0fb959f84dd169fc655ad73ecca0c5c6b1c4dcd79ecfd0693))
(br 112
(k 0 0 0x0)
(br 98
(k 8 12 0xd497ca9a63671223c8a726cb73b037d2522af15a48889312914186922457a44de282a4e2459cecf2930914d89b0551e5368705ba9a7ea79d8a69aa91578a69b542c9046ea69ed24d2579425342ea8582149a9a7a3d101a69347d4887d3125d0c9a8a334d5aa7c142812a8da2cf3b2779546c962ee26e914fd46fe0de993241899b8ecf37927e2ae3f92299a8cc49886f9ba6b49a98aee54aeaaf812af312af4909f248574cd467abd)
(br 77
(k 8 12 0x354354f33b1fc1e4af6a9bc578af3652a42b3c3c8ea0693ea84fe1aa752a6cda764049db5566792d8de9f039a7d0a16a9fd783e9429fbc8bfa4c1277bb2a924b17fb68999fd4e621374fc6b832d229a8ea7c6a9315a14293b28d5cde924b0c0dfe624748bc39358dd4ece6713b2393b0fb53bc854eca852fe930bebfcee62276a991d7f2769eaa77923a9e8c3a2ea731ab8abcc40968509667a4e633f2ca0973f499b32f15a5cd3e6a9933bb3a1c19931a989fced6a1539ececaf6484dca6d9cb73b29a98a153ea70514f849c644fe668ea7d6a24c9fb3d0625e4ec9b7310b3d47592c7)
(br 140
(k 8 15 0xa8cbc24dae13749d35660b53e8b556a4ca1ca92c21c15b376b90e3bbd98e10e63cec6b84f37b3dfc59e7e2cc4a95e6ecf0996a89913e853567a097e54516ceb8adaaedfc97cf562850a4db4a4cf532d53e856c6cd8e7b2f16397a775710e4fdfd7a551494d6ce2ea1bc790f71bb4d9e760de4b0835ce9b69157b1ae33d979752ea4b2773d2eacf9b9fc2560229daa2629513e80a144cb544aa8229d3e6a9367a27a67a545095758a1453532d5368a6a540f77f509635fd32b10abdcc2eb7f4f50b3729a7c4049ddfd32d53e8516cf3b27627e6f7f2769ed5d7a47)
(k 8 12 0x1666ca933d098d46764ee522c33da49f4524fa0f29f9ea544a9ae4386773749288990952e93283c28516f298a645fea2a2ca4caaa69ed24fabd1329d86922499428ad2cd261494ec97314f498d4d7a15a509673767845ac75746d622d27d0f2ad09a254ba4ec4ad24fa9f0c759ea61b2a4dee6ecf04dea647a48c115ba4dd662bd9a8a12c44fcf4cf093b089fa6ad45984ccf49a26259a7cba1669f032a7d1228532b13ea144c6a6057a9953b9cdf36098a466e5721cd74982a88f7521c9eb5c4a4992a85d264f2573eaf6a27f))))))
(br 159
(br 108
(br 94
(k 6 8 0x3ea1c469164988d41a6421d2ab1112195162dd2621cb73582ea1cb741abc4c86d46aea476ba4d42251b4918319b79355145b98b4911b192888eadc41b143588b1acd223a6d43a36b2a7)
(k 8 13 0x1524d8b9a6d8e2a49b1234195247536c7cbace26c46a0c1f506579bb3c3687b46845aa4889328d3e888c645aaa41ecfa246889326b43a352a2ce6712fb3a1d36b113229c17d221d5129b2d29ea64f226c9101ec767a88a65061592ecf5424349b2c43ea64264fa0cd4e650ba1d445549414ca0c4f4d617c334d83e88c2673d2f8ccf62eeb2cf506a142888a1c830f608a79161444f62d0c5434be8143a9c17c7d3d87b41a84444a927aa12fa4c229113a8851e4752f9414f4da9b5a8164f658511168caa70f61ec23a150622c8353a441527b358549ed067d21a59d0dcd8b506b9dc6f1a26411f1235b063a9b13215c6720c2b291c68679e9ed421068902d9e9b4144aa9d8ac8b4467b53b5d1ab7))
(br 96
(k 8 14 0xb704c54ea9465aa29d3e5bcec53462c353e0da615b84a9ad9eaf16e8caf4126911b42f46dc68adb4d7c14136e34a0da6634b089368853161a5e96eb626e97d3426eae5755957c75358084a98d49d5cb9a764657a27685b48bdab96c6297a91a885ed6c2d289b6d7c6790d4c6223144d8b72f94e3316eab91ed37321a6793188cde6679125131506e75724b8d2624891126373bdaaf7526a0b78d98d16b633cac8a92e6b721b37a2c466631a6154c5d0267894f96e5d2650b0d119ac926bda8a84b394506bdce5e0f76992d0421f2e2be4fe36cf19ad8b70858c97397d5c9aa6f110b7b39af3b80887142cf2ae09b49dcc87b39199ba7c0af19498abcdeb291a884396f972ae4709bc48b6a84b3accde668d)
(br 90
(br 168
(k 7 13 0x16f29a5d2627d0f220d528d05ba6cbe2dd1227b011897516e8321d5c20c5f26ece3125f0bf67438cf6394127c44953895b8c711aa6a3a2350454dd6ca1c28726e405892fadeae931e627c9a2b22ee267a3ccfa3a474dcc79d5e1aa11258c9195651a29c398873e9278927d6ebd38e18b8731c91ad2b72f8baa336d4c4a691aa94054e14ebd2c45b9edaf3b)
(br 180
(k 8 12 0x27c999121e6872dcbe9b0835493e310c3e2e7a4beb64324a1d325ada7a0408cd6ead4f6636502f98e6f14f5fada6614f5f25ea29458cc0429ebf33428c395dcdd9c1b5365f0cd8be9badb1cd713612f6ba1d1a535921748d4fa9cb73b2022e6406ae9b13662856f1a8090eae5f09b55eb680d9d0e2a426d0e1bc5f9713bada03676381f94c1fa0c80d9c2c91248c19a0e8a464821d48920d525f5ba4c4c6ca4be0215d979314368b73998a72ccd75f42df2e6bd749a898b16fa3373192817f2e9b52c69f12835bc36b711)
(k 8 14 0x14112fcac4425e9325e99e76823846367b8988aa4e920255e66b39335966e55caf9f7119ed6492a9a4f50127a80a16ae085c7cf57a26b5b31297cf6231908e29b19b392522221b1130959c691162cd430f59cd93b0b9a23899a886c46b39bc6cc6b64c4b1931c6c44c926232f31add666618192c4497ab274d046a592197cdd6eb331b285055226b738ca4c86c4603750276d52f6bf59468b10b3af93f593a44283ed7e22c94d830c4457c9731122309012cd649897a075c0cc622c93a56e21559202ada6741142ab8a153cc49b898a1b33b990dad95f6267b115496766c59e6a636635b15749a226356d9dc04afcf63345)))
(br 84
(br 168
(k 8 11 0x4dc4f8832bd5c5b8a1bbaba9527a2ca6620391ab8262c92fd5cae06b199f46f438470a1324f64997c0f65f9ea0d6e850c93d93233c50b24834a8b30b3c6a84934685506546d74c5ae60cf19dcecf4d05f5b94e285312b9571ecf455c7a2668a55eb70d42a44c4aea17e76235422cd261ac43a6c20c8e1f4deb327a3e8b78697d0ac705f14e7b648891ed3e0be3db252a535251ecbaa1a329749da651a55c92925ae8a14c4b39e974b89e6a69579e9330b1deb1eba7d19e59a3415c9913899a29535cd57adc350a5b)
(br 162
(k 7 12 0x44592a72622ce3a2636d36b54988b3c049daa667db4324b750cf429d6674d74da404589012c8b4c07236d2a6978c92c8b8992a1c8cf44c89f1bd635d3e86d2253d2b24ce825ed35889d49ea661a850b72bc5ba8420d6e93869374f646ad21a50819d4242add0621467a84d6165bd95cc729d668d)
(br 180
(k 8 12 0xbac3424d74468c93564a1b4354da3eb1453859d0ea7c2a36765b29a9e88711aa71296d536ea18b4d4f4da49501ae8b353446d76226346a8ccb6aba2b421daa8dc6e145386a9b4b2ab64343a6e7669020e4a872dc2fcb8525061aa56a1c674dd6d01b381749b37906872dc43b140866f438835bab4be9315d29e6620c5d9e84396f9759ca756849a6c9f13d438ce4db258aaf125b3997b2949282506da43662750b719e5e890fab19982fa1cb71664da9c66e1ab692521b31b293315a55e1b3121a3492325c69d45b89f53a243eac6b629216f6da0cccb6865e836da485ba0c122b7a0dce9b2f808874941072f8099e17cc733ade7a85)
(k 7 10 0x293654f48cc04919119285b125b2a149324aaf48e34496b69ea035724a9d8d4acf494ecd210659e5c59d9d26594b29635b404918835ba4b3d42b1c11a9ee06022bcada4c434b346e768223446c94c5a4b3da49894346927ae12ca9ed662333))))
(br 72
(k 8 13 0x1593a42ccd24c9019aa34cd89991d35638d553a6c4c537c4af65253199898d943988d0fd7c989334c50a83ad959264652360227cb2a5e8516542d7c6b95f56e63899eadc11a4fe36b62147b33c9f80a7b19020d0eaf2859e106cf2b215cfaa15b8a124d5d2d2a9dd449aaea4cf416f571ec7413e93b494dacc341249949849579f58a35d8913eb312650b3d1a2ae5735c0be83c493eb718a4685f5ba4c988b72e86bacd33595e9413845782f87d8e53a6cac8fa0f639d643d8e67d5085f3282bb3cb492f9e97c2f9ed06b708e2859e27d668d10ecd90d4f6b21673d436022b30d149164358c9de91391cdae37d2e33d0e92677a44a662658f5d3e9550b51)
(k 8 13 0xa9d445ed64e9202175cddf6a25e9239e9354dc3e97b512c68dcf48f190934c99e089b98679ba7d4219e19d127d64a6c0f6588d649a490154632678812c45448e99b487b28248cd6164f6132924f63233049888b8e2444d967a735094101fa54a2254a18c9241ed42590da12a244362215c114925f97a650611b58e7a7d1013ee745e8bee6cfb3117d534fa5ed9d92b708e1b4c22ccd25a4202b3a891c589ed321427b27c9eaa24748e328d))))))
(br 141
(k 8 14 0x16da2cbc25f5da48d9524f75b1452d65f4d0d62033b2f49632451676d53d82d473ad9ec50b0459cc56a87b6489ea659c6b152c92f5162e62a7671679dd2e9a692a254a245dc9aa7767a5a1ec14f95d59d5317a266d52f48f5f1aa5655159d3f0f16a5481fd4d7a8359a9c2769b2392f2f84eeba57e928965caf91c35a9d1622253ddd3e20294cec94a5e24cf75b1454ee02a8d342393baf846ca696c1b3adc0d9b38b9ac6a75b3d8b754c4f13b1b2995ba2d1211c2ba444687f2a66f5ead5661195393b0a14ccd4febd0a5a9d1652eceb760b5c2ea8a59d6a244a4aa223849b54ba70aa49dad5662854b2b60ce961425fa9a6c37a4d9ec7)
(br 153
(br 99
(k 7 12 0x1a4932e653a1452493368b333d0a1912688ad424d660ba4993c5554d74d916a5cd525fd7798850926e3dfd77678b30d95fd774d94b34f4550b3caa55c0ba69278cf128ab5d29a223792cccfae8cf9aad4d93cdd45a95244441aa4f25fd9e1268359d8c5982a50d1f50a5f0a1b994b0ce8349dfd9f51)
(br 89
(k 6 10 0xacc3e6b6f26b5f21e1eede2bcbdafe5c314d53d906afddc524b5ba8216eaa6d9494d26a26095116dbfe05110afbd97fcd8bcdec546ff9bb2d76be59549145b2dfca2c46c737)
(k 8 15 0x5acc4da44dfc5f43d5c23833d26531ac33eea57a6efe574d91776797798dd449d8cbeb70b9d7c52eee5f29aa2817ee789a88189a89ee9a2a30d67dcc3d89baf86c9ee975bd3dfc878a6cbc165353ddfee7975b9512be0bb51cda222b43f926a11455ba6eeacf05a9e6ea13654d155e2bcb5093b9e26a34d9b85162228a3ecc133eea7f04b678ce9bcd8a12626095d27371ddec5b975548a6dd56a0555aadc6b0a92d25750d88ad6ea26285a8a9cf626cb70b75794d29cb724ea29114e49aa5121121134bbfadc5b91b3714bab96e6b1118692a2d30d4290d11186a15422dc62d749bc351a9b17a54542b484c61a852f44dce6a188a9d829f)))
(br 96
(k 7 10 0x98c353b21a8eb6456e6212f5d6de496b27fa8af456a766c8b706133e62a89fd7a651369d9450b3acd457a06b22d6e9b6ca345b99e2dc4d6b36d4695a11a4da7cb786856e6233d459497b27d730776f13e27caf59a89fd7aa1)
(br 168
(k 8 13 0x1f5929b1668d1359189aa924f937b3e6e62551239d923ada2c1358a4686493e5b9d9595150d508cf2ba2867a9f21ab710daca34a4a621327d236ba224abd642cd3f499e84c6af292af59869550a0ba92aeaa127cba88e6bacd7a912469889fac89f3e892d74a9d5c91a633b42856ea73d13f0d5097524a42a34b72a63a4aa3c9fd7ab527a3e8994698923aaec944ccecd20b59e974e918a5aa1a46c9542262ab953978b346db45999e448b3468fb5d0cf48d425997f98cf4c4989c0883b2923abc350aa9058d9c8b948b6a7a216d32f44863ace2849b59e6f296789dd5c5b87d46d849a9539ecbe46d9)
(k 7 11 0x1010bd98984a4b2e4a531af9299aa44598a75e8e90c248ca542b519ed90ba3698d34898d6d011673d42833e9269246850d399ae8852f5991415999e56e63755a8a0d6d1d27a5666a31733236c9e49a9422dd355e891cecabd6cad95b98dd50a5740fb992fd5d492b648eba57c97d2429e5f3b0bf57b489ecc4892cf5685285522535b043ac51a10eb1548c3a5ea75bc8db28b)))))))
(br 134
(br 153
(br 86
(k 4 7 0x27e6394a2bdab0118ac10b4d0552e1)
(br 89
(k 6 9 0x15262cf4385aa892ca151c28c523a24629c33db180dd129e88c5c4962cb4d09751c1888b14f65bbbcdc6a9c2c7)
(k 8 14 0x4fc2de7e2249b9375ba6d3ec109b5489d5bb24649515bc26e234b608c94c4a5638526ee25f49293772de6d379fa9c4ddb227c4fcf54e5ec505822eea797cfc0ceee9f4dbec0fb2fa4d0e11c24ca77f19b199f65de965f5b8a58a6cbc17d260d9d394cf77fb9adccd8549ff0a29b51448a8cc4c1d35373704b24e6e3bbd84bc2c9eee6872b64d95b0b69bcd9f6a7149614be22385ad8871ec3da544a85ac44adb65061e420536d91997ee6b715211154e25824f48895e0be27add269b4acde7e075a5d5c7d9773ec47b983d91c2bcf6498d74b112fbbfadc4467a4b49f8968ceee5b4da9c6498223ee615260d44546232d4480f777a8c467a0e62a31119dcc306af8324d37374f849a6c2585cf36339f97c88849c0511222d99f849aa6626d2ba13d88a44a9a889996a958ec5)))
(br 159
(br 158
(k 6 10 0x184aca2499187acaa65ac5123012d25b888cb58ac9153649375b92f5093506d4c87d224a75eaddae544c09876265b1162b644e92f54845cbdb20d52aeb0d4f1b872032f056d955310f2f36b5e5ae1)
(br 128
(k 8 12 0x3260bf735be5c55d6a609b389282a6aeb7b0c089fb9aa66aac862aa6ca54e7212d534dcfb28228aa131351a9dceae0d55b9c28918a70992a08c52a6c14f8c16aa6e233118a638b4b15062d2c514e18e526cf89548c13666a5bcd8a5234a905f53a6ccbb1617c6731ef66fc389b16e2dd37970c52b4661b2b7298c541d9c3386cb150e314b4a22335b97c2556ed7b9866e92d97dcbc3ecc196118a5bda71373ab8387376f65cc4969d088735cb7cbdcc6c989abad383a484ca22c5a08e118a70ea470a2cb6a86a6364c90855495ae1054a6e2256b16ca08ea2d8c286e6b6d4c749456cd866b2d)
(k 8 14 0x65c74d9c11b2d538e16b95917397d258ad90635520db8d96e1dc27480c998cbd2588aa4b49592d2897082d37336a26232d628889432d35c4465aa4b15b36522235c88e1ea6222b4aa6ca0a9629d260da539a0870a4c2d2a9b29692aea9a0ecc22369c3d4c5a870a4c2249bcb96e6bc46d2a2e6d39988cb8ce639bc2de6c0baa6cc5c6a1c2d288b1736b7cb8d96bdcc35ccb92d53c696910ed9cdbee5f5b1252d9350c6e26af53988295529b31a8988860a1454c945cd57a98b9a937b55d1b23708314d718a6bdd6e616ed74482056e70b5ec3236c9d351)))
(br 150
(br 165
(k 6 11 0x404e118ac919255cab83363c458b770a9db602272a513e62d45293f8a9db529ab935a2953514e16cb041c34109b649c3538089cd4ea3312da9aaa323)
(br 169
(k 8 12 0x9be256d10fbbcd4baad262941b68a52db859a86ccd5c38d26e1fc5735c3f916a7149b4afe4e561b3a1f0e26ea50c5a0a93691c20aea162cc6af972da1c35961428f12192c5abcc66f651b236498c458a2ee35e635770cf4404d962c609b3abbb9013649ceaece39f7f4e66e14a7d923d5ddcb098a304a56bd9c65d3dbb9393670b37b18c2cdcc2ae77f1d26cce460d84709693a582851b2167439379726361cd86ca64c5d5e270e3a4d90c1988b4a629ee34b4a629b4398d264b487fbbdcd3d2bb144a97ad7abd4421ece598d92a2892b44458b3d53901304d96b843c8321d8b5710f609b2d7dd98718b670a72da4797131628956bdcc4055262ab73655c44d24978d7c49b2abcf5f76f)
(k 7 13 0xe9a2a7a4f6eec70366c22349fb9d46935728a19780da6922c2cdd14b0901386d349b789eac34107fb6a6b45b18e11295253d62a9487a82a2b04a4c8eaf2f26228aa8b06c64d46cf2eee157b2cc4ab8791c2894a535a8b053e544a889ee4eb2b5316d59af0f0e11c35116b850aed6565a896523e5d125155a222c53867b63598538b76b9365155ba92a24be02bba63730c54d565a8e16cf37)))
(k 8 11 0x4bd29354e92a215198b1602253571ae13d01b99e58274a4ca5aa2749922a3372a29494e26d6f8120294901584ad2b880a356f5760a84649d2bd0a4da54e2475129c22d32b76b85d6a32309b9494b9ab058ad92ae05b80cc45064a406637b549573a4d9a8a6a203311d3291b274d4426cad60cd6960b76aaa3311b262577324d9bdaa3299b880b5464e24ad8d5809b2511b264859a2480a6cadbdaa42f6d70d96bd6e1e27d6715780dee6eb7053b0e87b0602136c16ccd65f39))))
(br 99
(br 98
(br 138
(k 7 10 0x46af446e7e97e6c61d359ddfc2d5069184ccbd7a234352ea6d4fa845cd2613f499689348898d4c3293a5acb45fd36934c919099a9a942ea5a153b9a334d36a7d43013849788d2a697901aba665a13218a4491a8ca0a332f9f85d1364ecfe473ec4ff2270a0e361bc330a12ea4c9a95da0a9228ca0a0299c2995191c21f48d4c83ea44239c28d6aa6eead9)
(br 150
(k 7 14 0x4ca74a913236a462021a6cea4a654ad90e109f36cfc499e6a9cc41e4a9a6854d4d32a58085f0fa70c8c08e57202694ca95b2404e13a43c9b20694fc04e9364db3f09f809d3310e13c9116ca94a7731c2386021c3731c250d95011c24456e5f9f93313f019896611a670fc3c899445b27314254a7ce152a6c748b70f2a580ab4285b223585132b3132142691d55331159625b220d533f889c33d)
(k 8 15 0x575510b3a4e625a44dd465f013a45d53b949755465e0b9dd6a3352a33d91b6488ad25982762351199368546e66526eead9528ba93d54888a953b5125ed9a48e11c2b30b98e19e9e5b2a5aeccc549113856a27ca8a744d8caa91360be8727a2eb5132ef4ba70b654a2a487ceca4aa71124d671b0be446327483a43e491d224cbd249e6ba233731f48ca34bdba88ca3a4d1f4bd2a993101499044c9d205f4188674af4536322fa8726133193a4820de4197e23514e8b3a76694443790613e5b19d3693048af63280d749e89f4d828a7e33515488c85fa8a8465d3605336a7e329305f1521d29d536d26db9a7b115a9494644653da890c4c94e2932351853b98bd8c93620d239e97c499410878daeb853295d545119e81f91d36a50e99a94128229e6a53b9825f6d6ad04239c3354d9112aad58c85d11b119e9b5b33f)))
(k 8 14 0x9f923127152b56319061cd24daa6220934ed9cb3c6c9ecfc8a9159fa929925e4eece24c7924623a226f9fac632b30a4c553220416679a492699bd96e14d4fc2c5ae938acbc9f89d29a79a4ce633010bda75361b5521a4a9968b514a9d464a98893d027c96a99f67aa911597c644bc4fd2427e5b534284717d3a9b50b242559212ac98a87f26c575283688aadccf9ea142dc7f299352de7a03336d052f4da954211a9503f46c6411b39246858c87f0575262a2325536a35421940652aa4cda8d22a7f4aac458480a652a19445cf54215396a7a7d0ca951394b6a6247499ea842c4574a92d4f543353f8b0ce409c99e5b35b0a845898b1b424d63494a85d544a48db35195433d46a95aed9384e9))
(br 94
(br 98
(k 8 16 0x232a909ecfe329108cd649315748c65649d2296998ca8e7e1333d2249fb266609ea6692513a61e13b3d2243254a09d3993f3f9e9592a61be7e3d44c44598a5a644fa5f119fc65220e9c2a7a44c3c2253f331224657b132528a320c8ce34bf572b9112244885f51c650e11943a8d4f3f54d4491848ea222663252a29891299649d2055d4b77089c6aaf319ed4c565121125c5926d2a67b3f88cb4091c0aa25912fbda6e5ec2be8eae6f26216e4dcaf8148cd532133191122253353044a33574caeb4964c548c9198a8a52926522519b884fe7a4f489a4b541bf2299488bf97f9997fb386bddc1126996e16a6a51352891255d75a9c8cba89948889174993a41970b7528cfea205470b2d52d4c9aaa28c8470fa52e467a4f55127b2d44cfe22d9)
(k 7 13 0x30511234272b18a9159f9393054f1918211a5ba253d8885a94558cfc1e53f58c56322a206f28d454b5322a8d11624c88a9c41a967eb7027d46a629d1a1114c91153cfd6e2948d0a53c9612651ab7a4a244e561328892a73d3f84394e8946a544542fcfd2613949cfd1e22c306de19481224a8a228d28885205113ecfd4f196cb5ce9))
(br 89
(br 107
(k 5 8 0x8d1624b6a627a97c051a034a76033909d2767958c542c62a26442a75112bf3b80cfe32d5)
(br 83
(k 7 10 0x4d4fe4463270a7c4b5827084cc4496b867a1334913f1b13b4453f3f8cb1430602314e132816622a99e8609ec80a34a938512404c500c4f73d88aa49e93d22622e111a9e95f11a5b1831505b46c067608dc6d6e23199f919224469391019dc5632993847085913d9fa8a858caa692d5)
(k 8 12 0x3044ee2a2b65ac51c227aa94b415e992c633150bf336a8a8aef3321e99cb480c558b4917b4b5c211b01609391779ecb4469c3156ad4c2d489708445627b15e2c73f54e222bce126e5a9f608990969fcf62228911154e1488cf4dea513a8a880c56762a33f888c1578a9a242653644e1488cf65a9f629671019c823533012c62b7b2325aa8a0f79baf85d47b34d2437abd11bdcfc6292d524c58a8e19e93947603536a91c5ec56ccdc22346511a9fc6470ab5824f4652b49e8b1a64b18ac64608ad549337097b2f74927b118ccfdaa2baaf901a9cec80d242b47fa989899434ab5472d18ba8a5a88888cd4f348896ab51925a88e2c74a23abc688aaa319bdcfd8a57)))
(br 84
(br 159
(br 98
(br 83
(k 7 9 0x1b281043479ec4b6226ca0c293693667a634d98c851444411b3190b63641696cbe9b4382bed2a5cc49298da89112c91157e973d1513671a2c9232d697193db241ec1ed6a433494211e7b32e11c8f5aa1cb69f)
(k 8 14 0x13e48d079727a919870da6937810f22c927f1a48c4f5935fbba3c3d8d92763da8c93378101a9926313788f915eee6546465f0da568224b69f13e6aa4c20d265a9494ed2d2d8936c87ed22bcb525ad93099c354c905b419111197cf61b2d511154eea6cb245791d6c88327b9d34a94de175199e66b0d250a3d3e5953d2a37b09b4fad430a7a2a33d88ccc3ccde49b64ce6446493f932842f94256d948cd448c9516ca233d2bcdc56c92d4cb6358368b66ca6c8e0ded527a4f49bc8b251e12f475b26f15324cded527a111c6cf49bc891926cb2c92f84d96d2310613725106798f34dd472e4704311992b548cb271a4949330f3b4da3c9d98d119194f49d9269b2d80ae76a324cde1641bdaa932a353b9a465fab8ad2ba56aa28084d96c6a8bad90fda46c8a896cd94d91d8c986ce87))
(k 8 12 0x6542a7c43ab415e6e4f82e97d6ea1044a36ce1948c832a16e67b11a893e91925b3710a0449767a853e88946add42d90699e8419f49e9943ec649b42897885608f74513da886450a7ba29248c9b53a1a4b70da870afe9d659e9ec1ec5790e8a464da9d1b227a7d88ad54ec906617b49a6cb995a4dd9cce27a4f4338714a591266ca243673d1988516797b677a7d0449bd262d56767ab50e1aa225b2871232d8d92a65b218b53649ec8c464b53bece9))
(k 8 12 0x14107d43a6c49893a9ab4e909f32846de51926d422355a74b0429450b3e0274b6412db992d9b994338d959d0e9b52919151101c2cb66e0d32d2854e6510e18252cb66e1945b53a6d3ec5096b3d424f4590da1ec4d9749f3ea14534da4f5193da7496a62a76489cc8c8905bb3e5a44a7aa1043b654a356624ccb3a1d9e9b7d9d2047a1d266d57404d9759269b4a744d853996461b33d09343a6d4a44d44262a6cdc5366e3bbd8a72035d2eaae8a54467b514fccc5a6a62a280da420d3b4d6d287b38f32a643d3f4d53c6c2f88f21eae097ab25f69b38d948c89a989b91e1a54e65224449339894a9b4fcb58b49))
(br 79
(br 154
(k 8 15 0x254528d25850a5e65a6511a236f25348d299594b4a52344291ab74d895137515328d8ca84e91c2609d2164e95b850c05113a44051a5254269538911494ea2a96a64e13a4b3a6e13aa74dcd2094b0287b3a6e69968b3d2d3757b04ba9754b69a07b34a7448c55327093112d3494299609d373328993867a222a1266e13a4910e1284dab50924c9c3150da96852cb4d2579371fd4221c50a0359264c2ca51ac14d85cd6a7b3042029e9ec509b56a5cc235230160cfc2867e5b8b48a6cfd3b46dccfbb394d58d5d9bc5632c5)
(br 98
(k 8 13 0x11946b0414b46da5825b11946870c54c14d897c56f625b01b49b42853b8c8509b536b50488d66fcb8f311f532388ac66475725a4d8433cc1d65a1924347d4c8e25b9723e4626c219e64ee967d9a43271a24696af18d08d8aa6e761372dcd94da596ece8708cb04a6c54d626636c54c107abaad5360b9a471a48cf3ab9ac524a8c64d77b2b888922244799eca59e65b34a3c218692471a1ee96799ac2326b19a2240450c67066fc889112de5c378b757a9a6c8f3707b80acabd87b2387b1d28cd9e962347d0c92271a1b696af358e9123512a23591c546cf4b1425792d888baa84afc18c1c646749cdd36b71920b4b053264cb4b62751527a4f72e2d58316b534dcb4a582ddcd4bb3cecd224436cb4c10951b592b588848d24444b25322264cf4a588d22a6dc6c6542a7)
(k 6 10 0xa2cdd0a9b0da29a52cdd364b56e2551ac1232889192d44ca350a284471119badc11d0a25a6598a6d822851126e471312da6cb764a9c4389999e6e5089d2d4d510a4ea5ac153bece9)))
(k 8 12 0xb12152d2bc6ba342f32d5295a79099bc9592988d8ca84126cf9b82a64732d9ca12ab3d11123832e25112e84fec367636728d53846cfc9f84546d5097419d43230ea941b4aa16d46956aa4fe7a2032d11691cf44b46db09fca8a029c97b25b2321e41ce6c28d52995aed93a411a930f6222d930f7ba9a7ea70a9d0436c45b33d0d927eb3a4cce0fd4e43a6d4a524809e4e94f4968f25a97b132b5978c146a6c9f85ad9cc0a773f8ac656ec5))))))))
(br 116
(k 0 0 0x0)
(br 128
(br 100
(br 98
(br 104
(k 7 11 0x4845bd14274b759e8a15e42a748d88735aa6662bc27c993e88d9f68a8590829e374515f2136d3410eaf8688712143a0c4388dc6a9e8a16954e8a8523a087216e74597c4416d97a1e8b3b2f87d2550d2431d0669b9112c8431bcd62bc5493b11c689d20c239ad0b453dcfc1a67601a6a65d4d821cd25d4fd340ae499f93e9d4281a89fb4a755f15)
(br 84
(k 8 12 0x10d0df732f62646f12daba1ea69b132264ae52c8ec640b619dcf2e3571d25addd4eae4b51dc3a6d0f3f21a2ca879592d0ba4aeda4ae1a0a795d965a879f921149d486908143d949f958876a4438958b4d381a7cb49492955c87cdc4fa9c5a243192cf2b43d169a6d12d5385f4c457a9e86937958265223ad91298ea14a694d9694d8e9f53252c15fdcd34b2a594b216cf2b11d9f829767959739fd169b19439ec438ca15c650ae16957d9d0f2b4186704ee832d475321f49daba1d36a5)
(br 79
(k 8 13 0x8757c54a79154dcb49893315e42d153a4c56a14b53a6e6d0daa50a6e5ecf3196cac4d8a6dcc9d823dcd37c695e42d153a2573328c3da1465c2da6823d9d0e9d9b65a4ec70a766d1ed6a4dcfb05b358a153dcc4dd0253557b9a374f13a4de9a5365b1910e5a8b9937a990d0a9b8acfc1ee5a20499284438a721e36a53094d14d9696ca688d5299739a84408a6af368439b5151154c6ae532a621f2e27f758aa6d0b21)
(k 8 13 0x29ca6a527b0ce6f098ca4f68f0a71f86b949c28d2ce59cd93290f2234b95a1c9f9159d93f11b15b68a9dd4b2cc65a2ae8ad163a2bc264f66114e509b44389ba9854cbe9b5ba169a2645b026e5e3dcfcacc5532d91293dabc145b49748ad353a1ecacc55b21ec530a74f4acdaa186a04516362845b89ba9a169a1333f14c2e67e21ea69b8e89904cd4d37312e25950a596eb3f29e2687b46454cb34f3693f29f5342d365a2dc275434d12d2c87b23c1b2998aa9a2f14c9e52d4d0a9a1e5a479067f4f16e1532f99d0e9b8683dcfcd1a961f95f4dc9fa9a5912d348d94cd2cf6a70f6b7023a96a79692d2a7454e816e632d018cc65b115a86d16e7b42a1e5695))))
(br 134
(k 7 11 0xa794faba8452c7e94932116af4448aa7e45b650ea70c750846a7c608a596c444090ed92bd4e0968b34467132c7025a65b2a7bda6c4fd6a57821c57d351b450d943ad417c6c9ed3243a554e11a6525542a90a089b33ee73f5a95e4cc98cfc9f8fc21d1a5ab654e26cd902aa6d829f2a4a6a529d1063ea5542b71b2e1)
(br 106
(k 7 12 0x44515236578a54d89fcf54d157a69b49fa9a9ec56332122216b6927ad90c14ecd25793b255b3459582be9b3f2aaa6c6ca6aaa144faafa6c4551a9e8af04ed1a95369a69b190816cade423656d29b1963a9c9e94911b9fcf48c81aeaf1910a36e74fa2761f48d236b991e7f192decf4d90890d342fcfd79121af8855b93b2764ee434d23a14e6d46cfe3367a28a689d2396f6713b27b2f8c9ae2ad1)
(k 8 12 0x9fa5490d446392a9b12a9fc645d5525d4ba2772b31ce22549f90ea96c898cac4a9195484aaa5199d8a9afcfe22a71732d67e10f2b12a2d6a32146896cc42d52d63cfc32f3163cac18f3152c853612dba93f57c2565b4da29a4af1899fa624ac2543eaa50f3f888086710be7d9faa5b2b512a29ab0c849527d1a18ed92424acc47d4da954e15f452d5a31d1574b4af5c88ca554266d3b13396a76690952ca854e11d9893e9b13eb529a4289dd354e2cb4d2dca6a354295908e12e2a48736c819a84fb42a6c464a796ad49690a6749792f28d34e150a7425ab95ed365b92f25b9b25a978b3cbd73838ca558e2148e93b1369ea14d6951367089b57a75a315))))
(br 90
(br 108
(k 8 13 0x13f9ae9c9904cab4a19ab3c8a88d9a867cd551ae853aea3519e52cd65a0afb5d6f3f14e2ddaea58e853b54284d75ba644d542cf86a04a084c97c27211a0d1ab99a84691f530834691e6e20419d068d11aad43a549a80ba7b17e7ea708ea0512d74393221c1bd324f428c679fa250ed75289906d9aa844b6828e82766f9fab48e810d1a6f56d9d0e11e6e8f679534bc0cf2965a33a982fa1e5f3570aa429c9b289112367622440c5429d1a11d53b5c3c902c5a0cfd0e1068d2a43ea559ed1)
(br 106
(k 8 14 0x15735c68e1c5993568853b46da57d35aecfcabb943449a23315b687d224b9ae868dd459b3c6b90f59d7e7a54c344b943868a1cb721cfc13ed1b988d408d7ae9e6ae15d1673dcc9e4599a22cca2b46da4d4afd5ebb3f13e29d66136b722a2ea9da31b9da140b786a04e55689da6d670894d99f0d16e26d194389fc659e7d0be67beda24e5632744cb1d669303d96f69448b35c8d107b53acc7e31c09bcacfe1ad118f55173350d768d7c0d768e4cb79fc650e2cd9e4fc4fd4eb32329c8aecfc3ece66ad1709191ee2cd458c8aef366a6d4cc4d9ae29d6672d7e7711)
(br 98
(k 8 13 0x32a41c653b1214189323b191063ca6d2a54ca9a0d8e99007f53418f2954c84ee6ead0834cdcd022644bd32950668128cc46887926f3b4a5027b0acab50211aa0a063224c286a683041464be19d3695106c74cc54204a94294b88896a1429967352325c840c566a8d28a131beae65b119d82e92b40cc41754eb39480b6873293f8c9ec2d9431508626f5339816ea67307326e674290e2a9b2321ec8e7bacd329f1262228ccb53e4b566e1)
(k 7 13 0x1533d08d2062289152b108d49854cb566099564ab352a542cf043b5e7e194ba97254d5a59b3e6ae116710e7d10ed75888d16e589c3150e1419635443857294d8470dd6be2c35f9dcd50a2cc3e93567859b3cfe1f49b97c184fa86a0d6e810f767833d3f9b9f49b20d6e8d0b726c5b97cfab127eb2b85264a435c7097e7e1f59e385673502de326ba1e7e16f3f2cd9f1d13f4dd6e67c3622d1))))
(br 125
(k 8 11 0x10e6d2a70f9aaa436843b3e6ad90b3a89b259c11ecf3f0daa50ad9b94eb396b149a911b4933a486f04e9b4cf688ab95d669327e2329ea756627e9d68c46726cb54ae8a53665e2a4ac9166ab66622a4ba9aad91ae0db752348109617d67cd88ba9a1db32f9f849b144fdaea91a22cd8b5109e0db2f9fb666611aa92a6b993f0ff53548a9cc516a526a5551ad927e1fc26cadc3a1c54adea6595532948d9bb3c3665e10a56cbc5a6ca9add5113684a622569b54a59b165b0d)
(br 80
(br 98
(br 82
(k 8 10 0x29a9513619460a6e9a9f05c9469a4c92194c3460929306424bc4fc862a12ac115a799a88a9e43f8933687f4fb061b0f28a6c81469a9f31c2e69a4cc362b4117253cad948991b4569e44a4da3cc350229a94a6c2a74d4ed72948cd3e036d4d36812524989b2654da99fc3654d4a4fe09f299366d408cc5689b2b6524c9e58e2dc1ec731a87323a9caf9119d863ae69a2cb5f14e5bcec2369259463a7d734db9860cec31d72206934da794d2b2d)
(k 8 13 0x42cb4ad05a8d12b9884f4d8f6514831072d1362a73156cdcbf0d0969a66a16428a1e1a65b35b98993047b9592b0d6418f6b28a2cfc9113f968818a9a69f358ca5413a86d152d43c146834cc54a213f28288d34677321a54d5a1329b2b65a4fe32832fb1c153413685ccb443d6e9bb051a1ec6d04d8ccda8125a4d4da06996d3490835d366ac1468b67610aa0d344d8a29728c9b65a304349b6761358cd14369339bb04464b936cb69b1112d26e4deff35608c18a88d8d69112d9b8b9a98d26d2361a4d6c1a6a34a228a4b48792d9be0c31d3693a69b4514da86854c665a7b0da2e8878bb4d06b9acb4d24d52d5155946b065218246860ae65b1922a60a6c394c13488c2a65d234358a886a9cf64b4469352365a4c4a4d161b37609cd329f))
(k 8 12 0x63ab40aa991195ca366a1064db1d5a4dc638654a9374093746cd61acf26e4d537338878669b6384da2c2b6bf3716ec715f459759b8ad43c53d5328cb58e0bcd3ccb2d2824ccf52b358aa944694a121468a4a732152d344f94f4659e4b45e49bdf51b194c93717328a7c5e65a29b372983665a53a7a554b358a8b702a56f736785396e4714e5b4ccd453f0ea5ca452a522954e07b52a7c298b9d4e6a955bc3c27d352dd2a2e49a8b4358a2b74a41b66a14595dce9acf468524ab3512bb38f60ab4d0fa5ccd6a68d4c84a53eb72e227d31a6d440da535c8ad9494d446933552cde1ac1086a7d822435f22351056d4eea88cd59e0a5b2858a6e2228a990b14dc45399ab3e5ae5))
(br 135
(br 106
(k 8 11 0x11b56495a6b190a545aeb15079ba959466372109eb442670e316ea60c365e23c3cdd4c190d5c488b32be8d4589ea73218d84f642d72ccf24850d18e2f8c741b144e8f2d7b984e446b065f0d0d74598321aba4c4c92126b1536915c3853accd14e810aa75bc863628b2b17da2a9b2111e5b9619b8b36bcd582086d1243571218c8c19a890c648acd48f370689a4d6b71a227b5f27a2669b1990b5cf33b09531d4a18b211164190f355c833e6b7d1e4950f235848a1c9941b1c9daae6386b4ed6e43a2d5a4c4c746c5ba2c555692431545a354ed9)
(br 98
(k 8 14 0x4cb1c24cf2811533c8a99e6821364f02a9442a90ea6834c90d2551b1511a035a6d1b3568b049688f041598af370a6c74089b0552743510e6f1513acb88eb34c89d0d21a5732d086d36a29682e69b8d53acc4eea2968a8cb66a2325cd32852324d6e69d0b9cee6b2da6c544388d9a46b0da42e9e5205b1a71a6b047368d62dca773a6b051a9f2528a851dd66a29b35a992b454378b7d469b352569b9aeab9534acc1a696e7602393f4d5c95210d326f04ed4d321532ba6495a1d5283025532733c92b2cd061529915cd71533e902c7379a42a5064692b66d3b988c714c7114da98de9940843aeb3530626d4fa9a569dd36e65b96822b534cacb2d066a98b715a4da1efe254c7bacd5b20adb397f4d8be8735c2994f12d4c90e9b3cb1d26a5)
(k 7 12 0xa50ae43a349a8a0cc54ad904a93f355284ee9b210d724d2a59cd51a11a2e48e57e626ba942566a254a991a8b4d54b2113252b1db216ead19f350fa5693a2b49da0a644e8850e29d3cac5a31526a056d266a8524d4a24c5cc9f2d93754d9e4ccb42669235d274d0a5c49352952642ca51a067aa51b6568854e2a3051a4dc2b5322e51b5367cd5b30d)))
(br 140
(br 70
(br 106
(k 8 13 0xaface7749183057d36ce7ba2cac499455344de9a0faa2e1e76b3a493b15e9dd365626459e96cf19e2778752d8385187187c6a1ece5bd6c0c6abecf3ba5d366b3915f9d8a6a666e2be97a6eb39ac549782ddee6a2922e5a34db48c6a55b202dace778d4f42777b366da364cf18730f552cf4b57cef1b352aea4845d9e774d9c829ece5b02dceef651937abace2a5cd5f089afa9b372b24eec22cf3ba6cac636225ccb0af33ba6cd68b3f2368a860b3c99a2822db33f2646c8b3d2d5ecf9a83066f7d0c10b739cfec21cc59ce7458de353daf86094b9ce342b2b9be939c6c5427e2dd678da0456636d12b2c1c689946c9cb06fb4515e8dcf6764fc4ee7e852bc3150a57e5c306e627ec5afadc4982f75faccfe9224c599027b578b70f6609ac1ee361a67ea72cadf98dd8d2e776715e609739fd5e9b21)
(k 7 11 0x2544d52a1f562c11454d42559ead6089baccd128aad9fc742566a1579dc845997390d3459821d9e15e9f5cd9c4cacd2b3560c54a684cc545789ba7b052a21407d2b29e39cfd36c1688a2a5b3b090a4e8a2d32d5c88dd15234d13f9bacc4ec1456e33b98b90d68755e964ec1ccd6579bb044dd2f9a89dcdcd995726d2606b338299a54f674de7773a6c553ec5))
(br 65
(k 8 13 0x4555ad125a31c88b44d2126ad4084aa4d322553f3d8998ab14689153655acf11533d8e2beb1cdd6626b451b31d9f85b89fa550e4711515b3f6cd3c534b3b3e973915a242af365020fcb7af8c715e6ccfd0e10e9567e6c6618e87264264de43d9c4fc4ad25321369531d0e4912ab71111f96e1664f6ae854c9154ac0d12fa7622255b33f4386c03f40a76224289510ead6c8cf0603669f3f62a544e42be9b21958aba144ee4442a234f4e67ed11ae3373f5396366c5362a9ce2e6eb33d8b305bcfd2a6387d0fb6728aa6a22c568d3c8913a2cc8f5694d0b6d367b574cce526d5)
(k 8 11 0x3440d26b1f5a2990b18aa74282990b34d90ab18a98233db2ad1a227e9511d324d51d23b3708ed7d37a69eca089aa466f1540b144ae9a6c81b6e6b4d34346e71d0ad63b667e2db3f0fb4915abe8cf44461e773fb6cd44be933d07d274ada48c7aaeaf26a35da33ba5957166cad266f4d9c9351b24fd5ead0cf2ce76166addd6bf3d12b4fe922dd651959fd2557af9b121c59d7365062ae6cf3b0da9ea7757a58254b9269ec27d72264953eb0433aae6b9b6e74d908c5136b917234ab42e4adaf93d2b66e8b16757a7caf893276af09d3591e6e6bacc29a474c8b726e9913655d325b9d89d55c4f89b3e96c2669b2142859e726d1374fd579dc855e26cd746c8149b462ad5)))
(k 8 12 0x1534ec44ac45889498412da4afc84a356b3c2cd0a26cd75293326a9f1359b962b38a85ba6433c99a2cd49a85b1af37c4ca61a254b3086a6d16a526a2766b54b3d5ac11325689cc34a28b3a1e6a2ca21e6a33478afa3ca29675ccd52aad6782b6428b27222ec211ca7b39616b95a952a54ad9172b9853d9d023043f1b28726aa49215cd352a29d6653410e9ba986c90f851734d95a54b3a885329c5c895c45b29514e5cace762950d18226460933793ca556e1a437ca4173a6d7454d0f4914f9aca4d2c11530d235087c0c44da1453b4a45ccce4a53b9b9b40d26bb3a1d82b9266a89662ba4ecd73f2969a84390c734ed377360a653ec5)))))))
(br 114
(br 100
(k 8 13 0x3d29485abcb42891210f3a45489298d31d14d2ce50d7cb38fa595436d1121f4f61ec89b6c4488c351a1574ecc412ab598d3421c319894255d5f0d54b44185566462e2712865b1525a9ec769213b9515f4ee7a5d043d4ee252e9b0d157af92d25ad99a48da569b1d988af102bd1575789dc8c3e95f5f24e24c695e14e815e90d4f450d642048637d946b7527a05fbbd5e5a4348d2e4968b9d4e1a5f5084f647771bd7a992460df7311295ec54f0de2eeb54a9365a5dc4f9bd7a1bc5172ad8e355f4d15e07bb7cf44c4f72d2354223c37ae4870f6132958e97d461137b14d3e859082776914d4eca29fa9cc40832d052d0f732097e7f4f13728b3f9096d10f0d2974d98b449094d9b84dd3b35a7d4d9684f89d18e0421c75a993f699885f31254ee72131221b53b9cb427d534eed3319fa2622c5)
(k 8 12 0x2a2a32c42bc8421a896b98b110b2cd4d568857e6268b55524942f64ab304aea325609256bca416d5eab4a8d25822258b211495983d966b16b82f2694f9ac4face42d146c8c1d4679f49d0cb9d53e67c36221625266b318a965444132ad6bcd4568d14f858d659e9b067ab56627cad68a349a89b8882fd65155eb16421a26793111ad15897b2527a093679396bab66a15ecf03ece66ad14684793ebd62c864609ba6e221a42fa6e42b3222225215e92b2433523562d7029a26220e615cbe91c857ac596a842c46ac34355731d98824cd2b31625eb5c49b465211d58b5cd10d7509a33509368a3457d724eda29b172c59084d4a9b088d0d598a6ea944b5cc525219e41cd49317e6209fa6a1b319bb4622b5))
(br 112
(br 134
(br 150
(br 107
(k 7 9 0x829323c9d06150ed99fa9ca4a52a5246306ce5943ab273d127339f844d941991b5107fab8a5909b33da9aa4a59372534bb393325f3d10ecd927659f8b4849ab5b3651593a98a52cf6a66d04a55ad9586962584a561d9d2d2659498d4443a6221d4b3d15aa899732f6f113779ea4ea68b)
(k 8 14 0x26d3117226ca75dd4a98a7c29e5f3f1613c94e9bacc4dd661fc5b897a254f8d54cf44e88891454ecad53689bc452f4f856ca4b2d4c2e5293693a9f5288706d9ed4e4615366ecb872ca99b372f9f8991e43f95d238ad2c73d2bcdca759b14b3a7e30e835456fa986370f3f02b6b3874decab7d4c242b9b2a53673689b0d51ab8d3695387e1cb383324ea67f5498354c23727212233359b3c2058a59cb2d4c8b6a821cbda9d944596fa9b566259c5489b6a97f10f610cea956d4d9e55c53aae8b16f53d4e4610eaa8a7b7853d4d5506db08a79bb2e1c17d674388155417edf9b53cbe7ed9067102a76c89fcbc3f93a16e9b225aa27d8b419984cd4d5529246c941948da98a7599411262dd4d3ec5a892f1025293352d3ea718a314bd32adc3156610b83136934fcde52c1))
(br 144
(k 8 11 0x3445d53f3289fd048d3aab43389b6082b9b456a2daea516635e7e2b66bcfcda13f692af4106744a3582234506fe5710e6667f7308d4494b653cb1464a4a0796bcfc94b054a09159d446bcfc27ed246b058b110a25556532856d949f9d51a1366d62b64225ae6088b2b73f20c94898d95b2655693f1b44fea633282544c19baa62067e571829f6289bdd44595367d44adcfc94aae4fe6ec146a146293392844d9499c949fb149e83cb5e7e608974a4cc2253d52864cfd8b11c683b27c8b2460d7a9d966351153ad85295daf3f129aab050a29c4fcc410ed95691b232cc928ad42b06eabd)
(br 153
(k 8 13 0x2dc43860a9cb69f05a65f6f32f5b31b77538876bcfc9b9ae0ec5ba7c4393604d8d502a71fae73f19e6ca699ec78a8ad2892945eb053e20ca89833729d6783010b57cbaf6d709dcb98dbda9e7e1cd66111cbd6c0d5ad9ad6f8f4f860a7c53acf0615bb2cfcb31ae3f16f8fcd92c3546895e6e15a57355ae29e2a6eeb706cdc6ef370679e6ea18b5d4ee3c9e1827f0be378af37598871aa26aa08b0e6eef7b338d52f87d2b4aed79f9770fe57136672dd3e93)
(k 8 11 0x3fb0e2ef4122c9f5b8a092c5b82b6ee8b6ba4e96182a6ddc3f9823b093a084993d1b671363069a9f9bca42a213d2777bd86a93e4b0d956a826a93e93a5cc42750a2ca9dae9494a45252945af58209ba4b05316ccbcab9464992f88856e821b4f38d1aa4f5af5727a354d756e6229cd766d3d97da55224a8d2ae51a742258a1265eb5e4691a88ab8d7a9a4a0aed70b648a9e5f5b1553164616c9192d45821b4594da29cad5e95c32b544d50e0875854f8d1398211b514f5af230ce22dae2f45849ba4a054e2246aa6c19aa75b131a9d9454d173d43cbdb33f))))
(br 144
(br 146
(k 7 10 0x8516659c96c1af45ba4c2796656c217076f18a2e78353ddd3f330c543911152bd53852a2cb3ab6876b862a1c56d1ed706f3635cad1aebd0bd439af9b258c504da7d8a6718a870ad32b5d273f0612e4ab9af3f236b3b3eca0ae126894f966c518a29d12bda89972b46296f0e73f53951bbdceb614f9714db7a7ed72f25497135cc264ddc2eea56bd5e7b53)
(br 150
(k 8 12 0x54ae42e552d927ad7044a32c15389fcf5192a2896baf4252654583296b3d548a788daaca5824dca9adca5919a6d9c438935baa44cefeb367853835d2661dc8cc5d67f3708767a7a1a662a913f234833a993093b69bc53a0d4a53d4b55c09ad72b90e35d26596af5332a2db2ad1363653f528994fcae04f674fd1a29ca4d4565a996714e3654b5326e29d033f5e840d441fd1a2caa8d5d932bcdc4c91aa7598a5224b5214465292329499ece5c4889fe6e119a69956e6d1372d9374689bdb4b799824e978517f9b96f4f94b053ec5)
(k 8 11 0x6348d93749acc33937189269f0d75291129aaeb1468ad6a224c6bd4c24eee27ee2626a7110a52a2c5c68ad134da5ad367e0c5bbadc54eee21c4b11f539fb5e362e21af53c690c6f2aa0f3719b849b156e0f35b2a64353849cfc8b54daf77baaf456952679a22fe2b57f4e6cad14981a5264fb46221534fc43c6d5aa96c89f9534093e1023cc6c3cdd6ca93364145530da9fa6859d54b59ec458a09ea6265baa36ad2322a69f88f8d9955ad70a529cf22cd3f15b3cd4caaddcae4fb1415cb1498b34fb457b35)))
(br 136
(k 8 12 0x4fc266a99fcb427aa92ce7e05ca6d3d54cfe5a26cb327c5ba7221c43d7e7e2ce66d19aad49694a182a713d96cde7e1033727aa759859cd5a2c50c52e54a13d96983372662d8a55aa9e7e092cfe5a9b098a4b2d079236ba0973396cf67e89548afcfc9ca5a9e93d526673725a56c5acf67e12e66a759827d6a7d16a9ba74327199f823666a918d3c952b5ae85d2349d2a69fad6733d68b5416ab715b4c6a6d79e8b72b62a6a6d79a8a8d242ce7a35cb392d74529673599898d6c54a3214f19315b3352eaae8aed848999961226a3251ae5487d3459216aa70874eb443c952d7ae95310ea9cbcb308735d2289a88d736e9a89622d2fa9a9db33d9f8d714eb30d962a333504b06becee2939e92514292d84b89b224eb33d99cfc0b56baa40dab59fa63599e8c50894be7aa76cd4e5abd)
(k 7 10 0x18a6d1494f54f3f29a9ea5a4f67e4fc9fcb54eb30aba76724e53f0a19fcf421cb7498b750cd56ad124a25f3f048e5f8d9fcf48d8b12b7614be7f356c898cd46096b1b0d924ab59ecfeba4fc1a4409e69a9ad944fe5f3d087d9cd73696660ca65abd))))
(br 108
(br 134
(br 100
(k 8 12 0x25e21e5b830cc3a87126d0e94cc44193d43c8c246522965f4c90e7b26e3382f95c7b4c85f2244c8ce9b43a5462431b9791dd68a2846aa4444a1ccaaa68e832c8eea5c65e99a49232472d25b15175c188926d0e485333fac8a7c549198553e2b7b94a0415491509372db2d112b8cc4ea11252d22af27aa90caa74394f2ef3d29697cae526d15e2bc6370610ea71997e7e2977b2223312c44d4e62564accbc4c66e96d4e2a1465ece641adc474be44a1e46bd)
(br 94
(k 8 13 0x242b74d44455e8ab14626228a87d2b582d72425645567f61048d853156b551d9a8144d7ba8d7b086bdd55722d4c9f93dbac76a251451b1422f0e3443f8e643c856ead05bd855a4b55115921a1c90abc9162a0c23aadba985346c2a72a25ec24c8328d645482a9ad6153d467e292ad8ab5d1b23116456a60a27921d8a1cc3e9e448ea6836b8652632d2ca594a29692d9192d44b5d5224654e2b7523a256c1a98adcf553979e40877591a2a8d538652352d08b0cca6455214188b07f22ca77b11590e24f2b7131ba931b28910c331a4b148a88ace491d65a24e42351f496097d98cd55b0f11a21e586475943838cc42fa0c5b8564871da8a243f88d43a548e9332dc52d239fc7553439150f28946a9c0cb1d988992364623421e7f1d44aa5aeb5)
(br 106
(k 7 12 0x6721c2251a21d6a4e511c4aa411b376785aa6d0f352429888d0acd2d0e33ad44b6b22b32321ecf90e255224291a3449952b515943d23468930872faa56b970236b2cf90e256e5c418ecfac8456462665a33e1f593892348d845aa1f319aab413f43c46b21364aa1d7202fc8506999193d12d37cc61ec5)
(br 103
(k 8 12 0xa125a3c942814442066a4a88154ad4548959377b15263d46524e44dd43810874db042a61e3065a1534dc3eea43e73519aa344d850a0e462a65093375594a9850d64a9a8cd61e09ca263a752856ad121e02a9ad1b2916a26eb5bac7446835a3652234b58ee255220c515a28d1230d12ae251b2913748d0fbac756e2a610f612a615ea1b295c87c76b22a72d2a70f9c9d415ea68ea6421c61292c14a923184a16384e6a70f68a366aad)
(br 90
(k 7 9 0x15486831322663a5f0ea4c86746b5c889314a51d2628e8874da655a14e8d038aa4474868943a65ae6d25221d4e1238e97d321068910ea712343a52a3097d651d44a65ae8123a24c799a891cd70626c812468d27e91c75114381d6637504f204f646d4652d1)
(k 8 12 0x1d42892d26b5921a64153bfc8d324c43a8c74fd5347533239aa0c29f379784195c13d272f9a86397d531266392d2bc9336cbd32a1136288999892f94a3a26294a3ac754c948758e88eaff5327e4d6a68123ac74cc8d0617d5313191cbc564cacc4ea17d534bd33350a7b1eee3d90f97ca542c524214268d666a1448a81ccd6ad91d642253711c18c10c762c4460a6b0f13fd38c52b468d4468d666b23438155459a915accb460a3a456b30f28aa89518e88b0d122cd62d31c68a423449a22a2ae24509a33533e549f97fbb890ab423afed1c4e0eb3234c8a8916d10913690f689aec1106137672048b9b8c715a8b87c543e8564553594ead4598e2964d69f0f95c8e528d))))))
(br 138
(br 104
(k 8 13 0x2867b3509aa829950828cd463a6e1e594758cab4348fe4a942b507d878812a691a65064f5420fb0f116a98758c8bfb1646831612a828e6c93988579492f25f3526215f3a4c527414ca855a0a1569033500eef61264fb3e1cce8dca4539291d5371d5aadc9a83ece63261466c7d10f0f4d9e40ce5524e321cd6e0da9309db5cdf1943c33d63b292fcccdcfe2820eb211466e674da855a2dc19c878c91b3fa543fa329e9293ea84a987610ea98ecf22de3610e6d1f67e9b5aac46b93f54d6e62814e8b4194421c76314b73e9e61e0ad254762b4953e8b735d267932233eca838c8348a2a71658ca556abd)
(br 98
(k 8 11 0x13c792e3ab04dadd1ac10649e63b3f18254d6757dfc9aa82294a227eb7293539d90f326da14b0f466bb75126aea7a2934f21e9b0bac84a149cf66a54cba857e7f59b6a344ff0b3d64a542450f4d92d23443d36995082355a8728a48f27291799692d8797591a65064b414496ab6828d25a2b6520fead07f9ea6682a15288710e4ca0c96a1e2b506485364c981484122475ff0f419da35aac70a29683b0964867a4f15590d4c979216ac64f259cc715590d4ca485b975a4d4ee2554a99e64323122205ab194182b6322bcad46722910869f95f21468b75ec46d9c235020a349147594891d28d3d98cfc4b6e224438896e5d0371ac885266635313f16f9b289754c555acc8592bd)
(k 8 12 0x91cf44ee7aa113fb0a7643a3456a7a21c2a90f3f46ac45092a1173d5289fad41f54a8b5bc844683fa848d94621ca28d56858cb42b51a27a7f235433552b1c9e95915b3f5251a1227d0839e841cfd4e8908b9e89146ab56e14925b6146ab66a27e7111a4789b9e48d499f42051aa70b292d3d3c92325a28cd41452258d951aad8caf448cce15fbcd046b8ea43d865a0af8fc969398ca1ece10f3f6ba356208d9dc649dcb446819d628db3a1c5865b3767867b543e95314a4f46d7426daa52c7419d1a20433ab28d9a95f0cf355289ca345845057d8cce51b3f58a5454d394687906a8d568aaa34a11f54a234ab91a21e6b0f0a74694156c65aa8b9089aa0c46a6c2328326d1aad04b6936735d1a1ae8d568679fc8711aad8cac41416ba342466746a5aa19aa958eb9)))
(br 140
(br 98
(k 8 14 0x4ec3053b46cd42b51198853d373547582028b051b3526b1bb3856cd51d9582faada151b414f43055b46a7b350c14450f1d9fb444c51d10e94a0cd220ca1408446768948d1ac725a15f9fcf488cad2a2232d029d0f3f88c7552c928a14f4528826e8ab79d93f96860d14596629fcb49fcf44dd7227e87418a727f3b1828746cd4909823053196cad2a27e4c65a0a79fa1e3ac90f61bc369eee227f373a93113598d9c2f833c991db3cfd0e83548811021114da252346cec11d44a0c19946225065f9fa628763b54a292131e7a5452146c97ec44750655c969a48dcbd1d3cab51111114506d5988af55e4657d3513b48d4662491c751b57051b1c87379715748ed46472f23a53c890a7aa4be44c750646c467ebd)
(br 104
(k 7 11 0x106755697c469ecb111aaf88d41b3c4d67e4c4a2cfd623374b29f3f093418a29f51b396783acc4179afe8cbce250f3f09b98821ede9b9fac43e93f49b3d6b1d15e1f497939b2cc5162558916b2f9f811a6591ce4b51659195f9fd163a29c30428cfd4e6b18211a43ce59f6713991b5c4198246d2f5689588cc66abd)
(k 8 12 0x4a44688d63c742566a11aa943a6eb518e33e5ab125a26d3711aa715a15546b053610e8d53c851621c43d5c9dacb2d16233e6f3d13796cac98a6e10226d828db3cd52a4b51d292ad99e12d46b3ece6b08d4b59ead93f9ea3c4393f8e841dc565969214fe7b3154b5411d44a35524c49191b1d5884fd1e11bb3a47354ac10a226bf1d43cfd6ea95a810e2764d2956a345fe5a9e841aa43cab4ae978b3a568f5890f16b398ecc4183889531d4188723a8f08ec450ea75a935162651c40668756b044467a52d2f8ea251b3f13f4688d55c46ce63a2733f9ec8d7ad7)))
(br 90
(k 7 14 0x47512264895e92b31043a957a13f43a9446810e7e87264a55b92d54af5124fc98cd4bd4acf42354a4a843cc44188943b5ccf0cf9e88ecd662d554ae40e22648ea8a879ecfc8ea7a95cc55214f3f5bb144695f13f4db167a10e136891eebeb72f4cf19e538a9498afadd37318e93f27ed704dc74bd9fcc66ad1)
(k 8 13 0x14e8b1f90e4d454ebf7703aa768f11755afcfdaab9039a6c5793b4dcfd6e1295b87f538cd4a10e9b159aa8b9bccfc9f90e21ea24acbccfe76a54a85b8b736cfc4d85926e524d44494e4de14c389b9acfe76a563810ec6e0d5e895eb1454ca2aab3f9695310f3f9e85d46d9e93b96a9e5612d177a9cf4b2a525a4c498c753661c43d2cb28349ed4f5f0afa0c57d0e9bc18993de4c6f4baa7d467b3f0af8b2a59ed4f2b548a516e1bc875292d98d4c29d4a98cacaa8c4d565a0af4396e89a28a721c2a499297224769e21cb744e0c1137d4798753d07539ecfd7ac9)))))
(br 106
(br 138
(br 100
(k 8 11 0x26216d1f1908b13145d7d36116852722071a06240d9e9a6d8cc850d05ba6d0a4744d8919b6334d5784d9e443abc34643dcd5e6d8685b15743a14245772da9c16d0214481429229b0b621d5f0d13f428358de4da444da155f214fb1431d4e244554d8a6a7aa702ea2e7a9b132629365b9d8b71361324dd349d8cd9c27d6e0b2874f5373109fcf5364f93f27d3ac5428338a71fd7c26d22b71319e81ad72993693b190515b93e5a44f8dc6d4e8a48d4436a66d48b155ed1)
(br 140
(br 104
(k 8 13 0x275571454eaf45789ca657a2b4b9368bd0b35ea4c24d8a9b0a7a473d20a650a31c638a2cf28a8789363cf42cd5e0474c9ad0b694ea0c4fd3626cb64fc9f07d1b4d29b4293f27c20c7140a757a18e33d9c4dcc433d3b6381f46d6e7d13b63acd26b513dab84320d0e20c5785e9548eb39b82e6beb8e0d9b0b39e8b721cfa850b74df36af13f13fc387d2b6ce33438b50e75f4dd6f3b4d9671f45bace6b05e9566eb34f842db47d4e93d0d72cc5b6d0da691f52679)
(k 8 15 0x9f17fc0a6290af44851a2425120506c72624088ba4939908af0a4da4e33548424257eacf21c49cc851a572923023c9540aa799a9ace217a6b908cdd7e62479b83f1ec90a354e1bd211c4a308d276da55e7a303594ee5a4163acc27427b3f3ca4d7a6382ca7d2ca6916d2a91e6e274936b9e566b10bd6b8d76556626c1aeb21ae8a9f35ca4a420b623890d5caeaf9b82ba4daeb346b040b2e34f33b2bd5a09f7b18d9dd9c2bf1b3fa687908d349068527248d39ababd162d4b0cd459cf29e8c513f4d94d9ad9d1a276cdcfe5a5b09bb386d09b9dd9d1aaf4f896a05215244d5494c9211b4a4a6b2d0aa52442c84d68d2393f4ec3a932691354788146abcaf370853fb5c1026d1f8a69b4f64ed2d5a9492c2712bea6a04408d72146a9d66b9))
(k 8 12 0x5285ccb6afd5d720b69bd5e72c1057cd4c5909215249c88ba49545394d08eaf4890d56adc15e91264f22668216f5309d6bab74d17b25a4b15a22b42cc9c9fe6e53c844f816cd69f629612c244cdd666bb051b231355e98e263355985e64227b213cceca794f54ec298cb57225b0d4e45c98b2112d868b99c8c51799dae6428d6082664298d5cae84cdd67aa0a733b2624e49ca0ca226a9916f393caf5a30f042d04485675f1664867696cd57224c8d8e335276266af93e2e50e850bfd34b26390e93a0a6c504f243d41449232cb3714ebd9cadda2b5)))
(br 136
(br 100
(k 8 12 0x2b7212549ca42256be9b4648687d4367e57c4ea245aadc9daa66257c8cc6caf90d43e2426d525c68a9ccc67a4fd210a9d7e634519d3e85c6333998cf416a9b2a4ea26d2109b5bad44e4aa98aa50f0dadb4423b259f843c36664f53b21c2890e46d8d47498a3692cf67ea909f54eb646e6226209bb9a1c7e9d087256fa21e7a859fb468a153691835c498d94db0d05cd31998c52a2dc874ed3e24a9e8a4b294514dcc57f2f3154cfe5a5dd5711d26f452895f438afa547e2a48f29c2152a474915497c869b6e64f6373f02fa1eae2547e8da9642c5)
(br 90
(k 8 14 0x5eac44c67a23d1938896843d061b3325a2772dc4a3225b2b4febf3d44aa4594479373d38863a94d744acc598b349863acb194e846636b32ba9ccc427d21b985baf4cfc48b74d498d7e965149a8d7262752dd4bafdd6333f9e820e720a726cda1138941a1e7f0d0834488357d4ed709b5b9358697f2faa798d2c27b3f4396e9884159c66b6152cf2f73b13d449662a5af5f13a33d31bad2c5eb1247545bd93d516bf3799b449b9414ec6ba969bded5252cd727e879a89fe0c338b3539ec4ae629fa1ebe10f3f26c9f0876b8d710f259f887197af9d495cee62a92764b453d740ba348f73f538febeb39e8af86f54b5c9e9199d89fcf49ec86bea710226da20f75752d3e574449ae4ee633d4355287ad82248f54cdd9eb9)
(k 8 13 0x2cc4ff06486be6d095a1a89629522be9dacc3addc4ad0e57e4a3a9732e6226bf619dcfd733315d4ecae9135f5995f05756721afddc12a54ccd21afcfd733d25a17246d533f9e8a2cd52b0b4adc92d5d822cc53966d1a2cfc539354f5722cda339ad836cb46353d9f93504958b8326b4fadcfd3a18f6f56cb8a7f3d9cb444ae5a46d3114663a7257e8b3f9e866d8d9fd149897259ce6b6a9418d125b6512f2c7719f8a92cc51ae65b3d0ab8b9c6cfd821579eb44b99cd6cf319)))
(k 8 13 0x29567890439339790ae416f4199b042f55b0932bc529449954e264212bad8a5c485eb456e1973aae58b2146c8c1832348682536624c41aea9c4aeb219e8c3aa6ca19e4e5415ccf2c149833cf24cc59984599e583390c52a4f260c857a0a54c58b652821fc296a6d7c4cf498855e833162a6ab93065b0f13d9189eb5c93246bd9f80bda9cf5af89968a90cf98a6b2d5c898a1c99a7b4d163a08a92b7419f856e7ea990854936c727eb718e13c795b9d41e53fb9a9687aba4c9fa421e54b16f379caf5a2b509089fa1e83a7153566438314b98dc4a081b6833f60eca4d62890826487ad9b44189914bada1d4e7b54b441d66299a5a13336d34534da52dc41f823cf2cb9b4ea52d0f5b90b155ec9)))
(br 134
(br 100
(k 8 13 0x2fb1c6705f638cf6d1161f4f60f675b6aa41556d9c848aeb21b29390cfb2c864a53499136cfa2a34419225344ecc68a4a62a4dc4ca9b3f90b1433ef624b390cfa0d143dded521ec98cfc98d14536825a6531503696fd9d352244824a91d3a1cbaca42966bbfd36b60da8732e75a2c858aaf0929e43a9b64210e7b5486718e9c89b98f45bda6cbaa4a0eaa1a285167275b6aa53a17c89087c4aa4296875393e5d429687adcfd36b75a83daa4ba8874ead4b4a6221ee656c4190f455494d0a2dcd31b4a1d6b3f0895789bd167f2162c449085aa1d1221d9e2629d263151222455e11aa73cc858a4c4aba1f39053c3e726744c86b4fd6e427905794d122fa445650e4fad56ebd)
(br 135
(k 8 11 0x1334108da89822cc8e4dca42668227c5651a8b94adc204f2468812353e2529d67d9462859d448b3051a1759a935b98835d6cb37679290854692933cab511353a9327912946b056ea113751642564abca6725648aca44a58267a2b399a9294858a45426375908a9b3c3ec567279262918798aa2c1f4fe43b056e1423ca9c54cf2d713e508ec1fd662eaabca5395085171375115a9d5d327d2ea08a2aa449d5081993e592256a2465d53567ef4890cf5b8ff313c892c8c4ac5b90f5341b3c29caa29d02b346d66a2bd)
(br 145
(k 7 10 0x5342a68acf157c1a9a2444ca84a68eab512650a356e31c10b4563a34b56791d16a475022353379040d4c8dabd657b5118a112812656e26eb74d6522dc3caf44a56e62a842dd025ead6a31505156a9316f293a82a757498ab9cd42c54c84cdcd57079a89421e56ab711d3c942c55e9572d4c517fb2aa35b2ca9e8c4d9435dcd57a8d14c4af262b051b21)
(br 90
(k 8 13 0x44488e6ca689f94537731428881ee6711136548a9a68cee624c94a844fd0e8d1359f82fa4ea27541adc2ef332f88150843aa41e542b788b3c4466a29cf610e5fe9aaba4c4a4833aa8494826e82870f34d0bb9e69b3311b29bd9752b73f9ac456e4743f88e97d6f310b78e89d46a257b4b13fa688a9674d4f9734459e5e8a699f73152948546e6ab94d5cccf2fadd02a129a948a6ccc4c6eb295b89ad8d5967c444f89aa770649af49e0ea7f111289351277310a49d5d113aadc888fecf0c4d4511bc849ade7213f51acaf4f337)
(k 8 11 0x2aaccc10734d8c1ab8896389152d4ec515e0752373649a6d8ecf02fcd69627e4fcbe67cd5061d488a641316097e9624506931214cd658a20c429829b2529146adc10a55599514a5820ba730fe3793133a6d8a144ac9d490aae88ca4a9afe48499b06e630622991521562a0ce993687926a75079aba64bead1459f9828d5b83d8eaa91113aa6c22b41b9881b2ab4b28474da359e314b71329c9446091a6285f2b86097d6e930c551643592ca18351469159a83ca4c3c9fca98c14997c488f2835b9f57b37)))))
(br 90
(br 154
(k 7 13 0x1fd4f4b2761f56e5ecfc9993d10f1d11943919499f56e4e48ec657a2dc56d3b5b9195ecfe625f1ae28417c534a9438f2b753053d7e372b08dada664667b3f5b94b4dc9886962a9d3e7b26e4dd3eb316e119aea7295bc8c712a275073f989662833112b450f69b9f542cf)
(k 8 11 0x892338d9fa345967f4d0a73d93759a7cafa422bf7d53466ee698d944c6fa29f1b5b9fb242ab12a58b1236be46cc493997cfe3205d539ecb328a90adc54e361a48d9f5319fa8a11b3ecae42c962cf41e64211ab9d146297b3129a678606d38d276b741046e355dad8c6e254d4be7b199fc942398e098a54a99fb3eca27353165a5a32624c4b037346e8a296b72975f08726c98d2ebf19bacfc57ca5abf739fa37219e8aba0c62dccbd98a98d2c959735d4c8d167f370badecb3908c183eadcf74d0f731958955758d2c464849a256e9b9fd7e671d))
(k 8 12 0x1390c79c94531d06cf08b549658ca8ac928a4866a514a2a242567290add923049e89ad6d3d9fd1429cb7ada7b398caf422642548a74cd825a436c842bf4546a9a1739fd1666c15b82353e5967a5c43d93e2f565a4dec60f1a31a93bd97d2f7373f99d166e2529ad149a80b69f106b7cddf420cc15b8a74fe368a4767b3f8c93f13ea986b29cab86753a6f8d0929b9f91b10e3d94d2c89527443b1a6d53cfd5226e9f46c2f84da1eae4f46d267850929b5b899931b28ce6f3f42d142db3d11b44d16b619d56d4535abc3697757d6f1ba68c69f51d0b729ebe5966f459fc8592c5))))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 112 238 (0x20080008080020000000000000000000000, 0x82840282222200000000000000000000000) :=
  (br 155
(br 157
(k 8 11 0x119808f3a7cd42d4b289b5ba8eff531292bf019a8536036b95e4c9e95a7984d4b2cb6a77f28a96dae021e4accb44f6ea28b01968f3406a35f53f260d5578d55fe6b01bdc8405966ad1135bac66e2dd4892107fbd96ad1326bd8156eb7b508d114fc98611e6f6a1c6c6409b68da6621a4d1949714d632dd56890dac9ad7c6694d13668dfea37b155bd94e5752d2595105bbd8e753bfe1e03151654066a12d80cd6fe12168c545766a0c3cd532dd0b296e56c5a88626ca626e37f96c06a61434e919ba85c5a37f5d6a246490a32792628ca75ab15155c38b8b1462932dda8c06f70f)
(br 125
(k 7 12 0x13d43539066ab61b332024167215b0d9993f09fab6f7212724181a61a9d0ef3f56ccd27652721229cc166690d2413f82cc6724f482d243361a4f52363163a4ce6664e50d21a8190c4456a72888552a67f8093f0fe10363418acd94b1ca55b0d0cd1b411363a99fd4a6296b01b4886a0c86ab6660b93f9d45aee215c93bfab6432d)
(br 149
(br 136
(k 7 12 0x4b48692114f99cb5aaa111d689196aad4a8848d567229fab1665add0d12f442b55424e42e50b2d6e8fc545ba908d5374625bb2db1807eb7518bdd4522dd0950d285245bb899f9ac9ca5a0a7aa32d3f9529ab344b43b96e54cfeca29f2d99b554214186b349ab448cb556a09751534668772dea33f060ec7654cc7e2674f2ccb5ba81)
(br 150
(k 6 10 0x54c5ae675f6a8acaa2a172c84a8c64e913f21eb1d4cc4abeb1b29530b940aa6c4a94142816698a8da685fea70f64cbf8c4aa5bb639a816f074d08ce0e9a60ebf3f18a6ed8e3b01)
(k 8 16 0x1cb210b1a8c64e90b56891d11a4fe3ab580880ad5ca1a31d2a319312273894694d8ec05ba464437365108da89196e9ca74d657a4643951b0d1ca4d6a64d563011415449aca61a8117a4185f569d22530d273016ee25438110f8c9ca13ad1869d248474c741d25b20e7e2feb4b461e2e4274f64cc60e67a929b6d2eb974db44e96ec34153759f85b97b4d9453bcfdba2a6791ba62d443c83b9eeff6387c050a047b3c64e52426ec34232a298ca296c4e6321135d19a81a29ed6a03591ca2daef6b1ce4139bdeccc6034e251bb1c1cfdbb01578948832b2d590c34579216ac04e90d11756ac861a434a696242b343ca7edd80a048c866ca4e93124cebebdc861a33b5327ea304e67f4d2d745cedeccb945c89454e73b6380ab54365011aadaca86427487911dbdcfc336c70f09ec850a5154d668ad72a860349)))
(br 77
(br 205
(br 59
(k 7 14 0x4542b5430d0f2468a25157142c14163592631150b9482a320b6a14664223a8096e8a407264e44e60aad03ca8643010ad524f29f93b15bdb548a922998bdcfe322e291a28a9a8331203295081a522a2cfd0f1391525ca73712ee87a8662546528cdec98a5210b452f37168cceca29499cfc87d4c5ca030d968bd91d99c3496848aef7b9ccfe22dd)
(k 8 14 0x285aa6eddc809a2444d16e8d5050c065a90a14d7ab0dd122d11a3333da4c4e885274346721fbd8d19988d344468a350b5440546ddd597c205aa58922234dd4286a9ba75518314d5518dd21a14d6234d109942b74e63f0bac64f225b6b469752bd2d4460a2351d21f151430d21e2bc853c842a451b0568850c84828bdd4e2a4b49f81fd3aa1bdd944850d50ccceb3913382c7412186a850a2845b1bd5f016a9534fc808eb0d17b4ccea1ad22af1a24fe0257c2daf7754a49fa1b335088d27e0da48ce6f6999d55f6510d2f73f9cc44808312a5b2c061e2023d515339f90f21f0186cb5ba4712916527abc809632d6e8969635917b98c4542f7))
(k 8 14 0x1ba3f3dc4352d1014e6cb41105286029cd270fab0d590a225d43d9ab0d96e4c2b61a09d9c91daa2e2c53460a3950d6eccc509624851a282472846294257d94d59011cb211ecb70e34f711116ac84e599dfc4464215ad59689d21aafb76660eeb17bedc18da2b74ee34438c045048f05bf9412828795b0d26294875868a2ea602283434062add1a286a2a242af80b54e550869ee28ab44145c6c55a213a27456774991d2a30157b74455016a854cf23453b156e8770f73572a841222449edd3b8688a98086994b750a414287153c90d4e9839fb74999211213bab501bab55424b079285a246494a84498da203754cd42791532148e29b7754cee9d6ec3eca41457a2ad53dc6a880b54454f2d182856a02d55092c8291522b0568c3e923540f3396ac144e5016a9caa11779f84ec341deef3f9cb76237b))
(br 181
(br 61
(k 7 11 0x414549a480d14407269ca4319272405392d886ce53a2a519579caa120a8c919b08de23482a45ba16f1548472ccd0a242a358c90ccc9c9224660272ded436503cc06f6202cd10658e02d5395421a2912f70123266ce468cce0b49072ca4bdc66720d19c9caa91cac5998a92d643111114e4ea334465424550d5cb55060775b949afb34c525255488cf61b93809011ac2d39380d75cb2d)
(k 8 14 0x4056d1012db2146eac808b14a8dd4c9ca4655e18af71d2334578c8653dc17cda6695d8a27b594a56f2d0a4a42578cabd46242a31e612257c4aa4aa87be5d12554e59eb14a293912d4e59b01a490190c64b6484b696e890dd395525bab5410b2a8e7296919b487292996a344352d5b8e9396daa12031990d2757872d25a62a07d94c56462024054582d2403fa865397a190162911146950b2a855a239ff5614246da480d14ef0d96d8c0534f2d580d2494c367220272d94988b194a32bd058c159a6a81bd9b19809cb498a80f2d5396468d02b61a792bdaa72a86437b))
(k 8 14 0x139414869ba34501829a4415a24760345139cdc64a2953cba9e515a229f2910d40a0b419c8809dd4f3469a45494c14728ee8c9c43a9227295ec2a10a987851553973b880a0b7f4485cdd541b089d20a916883463a24602dd0916893f80c14cdc655e3742dd9a242378c8468dcb73551227ecd154ef0116a2d44ec749613a7716aa73a88295117dba371dd22d14982be026a8a906f549a45b90554dc4b1b37453be5c6aa0a72d85191531523ed461e0fa6ec152272b45436513f18aaf1aa62915cd9e602202cd87822435c6602cd08946602d5395424748ac04406eac5050c551d4e63215e772241e62a57d975467f1980b3429aa98088d48b460b490cd80a3a9c880b349ca02d515f98b95423448eb5408e1f9f95e3f2042033f6a9a24d5cb315a82de1b396e89101b83cd0522cd8cc053321a336b3c659a6ece60b11))))))
(br 123
(k 8 13 0xa50f7111118d9113dc044c8a7c6d5f54841cac74a0258880a8c58c843fa50c396d5f588890b6b1809b51a54c5649b2564cd3751cd96c9aa0c2783dccc8e4ccb61dc9996c7bb587b09b2369ea19dc798a1a9e69112a5cd9fe375f50cb49c8b1474a7a7f7b4d8e940c8e8b2d3e537d5544dcb6a2404e96284b5374f0f753129a78c520335a996f0e494e914b0124a54525b49694b60274cad062525ee63331299992d4ccfe4997b2f73f2ca5ae5a473b8689cd3357a6c2b8570b1346527f129a79dc664a4e925b0123c6ebedd16fa188d2c44d51a2cb352635f2dc86b66aca2ded632b65b2c6ad9ac358a358d06484ef6f0478ef7b90cfe5723)
(br 99
(br 125
(k 0 0 0x0)
(br 135
(k 8 13 0x1d3210829baa9526a207754e3c126a9c7e5c285498689382e1cf3230b39564a6b12da092da9a0a13386a0a79524504eea195382a85a266c04b274ef77b2d6c24db366ecb43203536ea6c82919049a5b5dbfc06860e9077bbb1b011196a9d321b2866d0480e3e9293ad84b6027712626c7796dfc378be4049cc14ee3a53d18b0196ddc1396eaf7014d89eaf70149e1ea71b0409332db385c99a6a9dc9499a6ae5d63252206d1469aa2a4a8a8ad1b2dbe1a1635b54cb1aa616f7558d5350d952d292c1aa76f26a1bb510f2a8a86ca1539ab7420ecac596d9e032b2b62346a9dc1aa99398b2a6cefc7b788d15b4c9ccacaf65fc38a116f8ccb41dd429d2a25ec5b2a6775c8a9d45a2dd8a9d33b)
(br 145
(k 6 9 0x414f33913f9c89cb442067e56a73196e9d33b0e905b2a2a1b29d32106ac861a74cb6de0b78af5608f6f2da0c465ba749de7f2b)
(br 65
(k 8 12 0x1051732d1ba404d5a539b96d0c3c919819631a305a7850d0449737059f8374f34f2924d51950cfcb75b0b5c4459e6aa8a8682285111a2141a8944d588c0dba6dc90812e678388d3c4058a2a7019adbc141a8b762216edd3160367968a98b72733550d049c93f4e6ca4cd3f888a792e06dd16f9ca065767f192c659f660c5cf935b7c06a6222a6d9c8098a5ba324b1324ccee22367d58ac23542234c518a79232b54c96f072de1881a2221a6aadc3461a66d4543411116aa0274cb4948a168a3a5948ecb60227367151206674f037b14b7b3cfe22dd2924a53fb7896b769e08ec067f1123a88cb4a08acd145155db2881a8d05bb03b3c67372b)
(br 55
(k 8 12 0x354445a2445aa4ad11808e90a956b3454a86d550d046a9671d26aaa5423a51b2d090a72a2cad3bb3895c067f191654b53f35888dfc445199c84cc655b679d9970606032d50f2f7f103a188c9de7f778d880a32466f67705b3b9654b72f6f1322591a4a454e5b015490151dfcbd94623480aa42a6f6a31427f2d84cc6447532a907dbda8c976795b744065a2071916eb60d1444a1c048ca224b6022f49dde360ddb596c8c89cd9dba4b1016e86ac64dd1196ecb6cf97062c04508a12db76ce7f95ebc4842c2798939ce5cb73fad846603970f39a875406a77f1fe361154667256b767787)
(br 45
(k 8 12 0x35454468d3c56f133f8688daa480d459a34454b5488c056b411012a59a222a96a86aaa4c55a8e946cb412db3cac62cfe027493b2033f6ac644b6a619b392521428d24ce99cc6c314e98dcb69e2732546c5498a68a6e7f0507f232992328d09b5c9a2759c8750259dd331909bb285093341a8c46565452d54c3bcfc9fc6c59ea2a29119fcae3a09b96d4c1332da283ba66732b012f2e9b23896aa4a12329913219a6cef3f80b74908dd8888293b8cb541fd264651add1aa21ab5688b90998ab45ba759c9e62fe9303371293316362843a91bb2820d053596b753753093538bd8c61a28528496b772e9b23cfe0387)
(k 7 10 0x171488f305085254ea4b502a120a4e52279a34798f34ecd61391987675149689ba913ce367f0859f89cb54266724647948b7676730509199db75221190fe3ac6d42d517248b76721bb5320a4b5ba50cfe029b)))))))
(br 91
(br 65
(k 7 11 0xafa469c8a396ac74353c51a9e20696903d3d7e667b126488792441433d0ba89238be850f824d9a2b0dd4c9ccd75b0794a92217d0a1aaa124496101968fcfe1425705e5ad6719a311f9ac3a58a4659a0f2a16a8a16e92d460db2d142790d59086e9aa5f3ca8c8094a468e951b3443e029115cac998950a333484da0a13cce449c84b196124c624f2a1a7cb4fe2236348488ccd22fb)
(br 125
(k 6 12 0x99a748d8548ff1b90a7624c53d52771fe5aad1118d95146e42910236932792d3fab55204e52d3690d9993cee0dcfead4e90548a8499a42414167499fdaa66966721fe02222cd13388c152279)
(br 135
(br 110
(k 8 11 0x7ba9ddc4ac3452b3da84bdaf868942159ecad9014e6767307b1a2739df1f0e4707b958a6caebe46c3d8bd3fcaeb646c0d127a6cd62ba9ac6cfe1a27323e3e879709ea992b12ca293cbd2572d1014649e21ceebe2eb45534b194d8dd6c5351b95d7f2e1a28e8a8d6e1b331363dd4eee770f6404d13989d9cca98a11430195a767b1b8689cc4065661e766b0f23449313aa1b292b96a767b27880cac95d4c5ee56a9cec56c265523550a055c4aa4570195e5c21b33adddcef7f)
(k 8 12 0x14114931652b110a48b44e90ee1533b87f49c063604742b4421a85689dd361a46aaa454a4c6888624e37492572d20225a8dc06be18b5ee37013a70f3b358b1054a4c858d95f96c042a6061533382b44455726891b80b54f68d10a10a6b1fcaa154524f71b828279547b22a7f05d6032145572852a48ca75aa74a84509a22ff879d848eb695c8450572cd14240d525d440d1a5ed450ad186862a62b10bdc4a2a54b460a4153b20a8504da4e9230f159d84da577196b144b4a9ab7498d9499d83d8fe690953da147795b3413d90c6d2bb291b06bbfe1e76d5809d279))
(br 145
(k 7 10 0x3f89fa5add3bcac9d87492bcbd8d87b588ea434f2c6c3a7695cb41ddba9dcfc620b96a9a274a34429156a9d2a114528e5a2572dafa7edd2a882a2b6329fab0e990d6cbd96353cb2cff572b146bd9192b4e9c3cecf26b)
(br 175
(br 35
(k 8 13 0xd53a418a851de4261e7b010731de020f7030da908809cd22692f46686d485aa773cc644293613a1a65680b54f6202d51aa2b3ba840cc56398733582c63a80b3413d1a668c5142d181a44f62146a846a45a2774dc144b50a10cd6214256491b6369984da14a10f90128495a37971be3c88a5680cecf647413285a2c04e613701085809e6214f324d1426294d951112ccc1e68d9f91d18d8dcaf2e2344ae3685d39b4eedd)
(k 8 12 0x12b1aa356031b2564063646e5a8d098cfef61233fad8589a2ad0d13bae2918d87b26c315628ca020da9168c6d1a01ed23319fded5b094ac4d15687f8092948c6cf30521a8c8312778da460a74842c0446cfead6aa849691b404f6274853b8279ec5495a9325a26d2b9f91d2b636773689fded5b0a98084990a7756c6e8a101cbcb48082563bd954f34e5d5b1b3fb7423505374f61ecae09b375193c98c0dd8da4cc64046ed4c81cacf62fcb848a024d9cc49a0a4151a4b5ba2f731415427bb387320a509ed4e1f))
(k 6 9 0x81079a85528d1e6430912363282875405ba731aa37672285222441bac59da7f0142a6c908792e4a13682853ad511acd050a74dadd1ba4459a599c881c15227b))))))
(br 83
(br 195
(br 157
(k 7 10 0x2320b31946c567202a96d437587b544fcb64649ec852256e72e13a4669aa5bd5f9e91b43da217bc498d8d96c2d65514966c6cb68f19a02dd2562cd3c96a730cd3c83096c334d59ce6c5ee730f469ae3301)
(k 8 13 0x4656a836acfc1548c9e60a6885a87554cfdab39106122d124e0b0f2a29e9633cebe1e70d4640912a8f2479cc143360a11c8cb46733f272079a4c14508b2b450b0d87c8eb66b04f642d51424d42fa861ed1869d23a487b460a10d5085b82881cd633391e64e6077ba788caf6d51196aa0c26b0da0a32464cd8290d416f7399f9ec525390a92da424f56b2da992d44488911aaa442cb5b54e7a4d6333925a8cc067efb0f64983ce824b4f6a1091358f61a4bd3c8f30ea799ed431909188a02b520279939404f3368594056a0ae3cd1a0f9ac7348c148e1aa2334f344ada7ed52cce42aa54e72cd3460a91082b35526284f622752867f012d8314334f7292535fa4c141499ab460a17c7380d4e1f1b))
(br 187
(k 7 11 0xbdd452d46c96819b393ddee0b33139828d5404314f7058dcfc416675b29e9991d105b2a93019f933ad87b08ca34a135a4c2e2914760a4fe025b8dd7ca1866d44a7a66c53d88cce4b1a5b434cf3619b0d3a458d5586ad5190cd3a67299c16b68308316b019692d44490834c454992a4496c067e44441d8e66fb)
(br 179
(k 8 12 0x4648c8b0c656a277194762ad50a0d156a2568d3165a12dc4ceca2a5b2b8cc049f898d4ed61229ccfeb7051052169e4b68612da99ef3626a629d341464a185671b190ace36339b9fc16b613a5ac64159c6cfe32d523206d5ab165a3144fc62d3545c6c67870195a0c8c93b8a816a7380cec1126296e032b96b2627715bd84652bada2ad516a8c82d7367325b619d84463b194b657012b7059fd7c1514c68705ad9512844694d2d58b2d95c3c4b521398cbc86a62d48c8b339046c656b011113b93b39a467efb)
(br 203
(br 175
(k 7 13 0x58c7b0434b72387d6c445019fbec9f92d07b509073f6a91109696d0b21222cd21e10b3f43cb6d186877096dad0608362cb42d4ea50cff865b0c59687787d8e032b0508890e91771a44a355e573d86aa850510548a4cd6042c056a7b0a1414d6af23866c146acac524d182c743165a534d50893165a7b958d512b8cb167f012d829a6a9de5701292a1c161f1b)
(k 8 12 0x13525a4b71240d36032b50c8282a64695c36c64ed6c4649aa7263e030f9596b0938dc3e8643501256830779c87b41c1429b014e65afba990520abd2c6434bdad9ac096d4468d14d685b5cac96bee476f018a68ca6371d1198d8589ecaf3982896a32d5139adc150658d5b4ae474f1398283070196b14c6c66564c496a332b08eaa56a828b5455058c843656a1159bdab7196a9054652d0f696a332b6296f36216464444c4ee4867a2235b8cce4988b596c05f73f))
(k 8 12 0xd125229aa4a1466a86032b04e57b23ad9232530f0852861f019582752b86c3c20e1afb0c5949c21a51d2370f68c16676f2828c882b14506222cc66b620a628928d7118cd6c2c632314b7ab7196a97b23b052b7196896f36242bd919112222d4b33916b010ee29acd494bdc169288a45f73f119688c53460a2b65256b8dc148e12b5a8d12a29aa861b4113f6ac649484459b39adc150658d5b17b2b91d3c4fe0a27ed5416aa48c5567f5b3582d468c3e1a3460b3320a465058e8a12cab0ad602adcfcf62c6aaccc1dc90d251148a033f7d82d67e90b54908468f2548795a96da21426b66c341427b1dd6a908a6d8e1f019589316c4720216e22b50809e693358af23895b54b719024526373587b23826acdb8a4468c74b70543e375f)))))
(br 179
(br 125
(k 7 9 0x92892e7ce73b54c6695192c84a683fc8555c9949446c607f90ab5011ce760db0129b6f082b79cc41ade2d42948e7f80d8ea72d10196a4a1b52516556c86e2055c2c96b653439cec19b554893b5697b1ce735b0da4892d5ac06333f)
(br 135
(k 6 8 0x2a234663051d29b09cb74e94dd4c536062c49d2665a0ab350796e84d542796ad944c94d5048966cb6032b)
(br 175
(k 8 11 0x96cac25b019d92d9595b25b2be196c9695ba98dd2b43765b019d9cca0a5ab5a87930b0d44dd9489d1196edd676202b506add4af9dc66437b2d6a19a2256adc45156a80d6ad8ccec2b3413f9518ccadbb0319a445015a931829018c896a0a245456ed948c8b2cc60a464b2cc5bb7b4d8d1b362aba31bb9bbac544cb361316ea33a3bdc0676222dd3a446446523036ed449688cb54b61ba8cc76f70195855656d50b526b196ac044d495c96324649b88b74405419888c9a7b4dc55592c16b73f)
(br 205
(br 45
(k 8 12 0x1e44ae7290abc256a180cb496a0a4b5ba4145167eddbda6c818b527edda09532b64c6f73f8292b1ba95c7433f536ec04809aa2a7016edb65aa90b5a082acae5a0a194dec96adf531a33f828b2a5b531114dcfc47511aa89fc4488c0e821530196cadbb51139a8a5a28ad53a428a91a88b12665a5742e6a257d0672dd958354ab7501ce739fa28dd26e2aaf1ba80cb6762f492c144c91d54846a849926d5ed5272246220a8d051d81a2291959114d92b405399db767f19)
(k 8 11 0x45492d51013d880a36aab51ab2d22296895b56064fd3b23ad13a44567ed5bdc64548994e88a89da2a64922a48c9527b12b4fef69b3684b5527b5ab74232277456edecd616426cdadd0e2b51365ee7637656133d8dd0ddbd9ac8e1525751a7b27e27eddbda6c66af0a8a665628add234d6432b64680b30581cfe324047490320615a34819fdbb510a8a65ba2182e4992bdbb033d89927e96eac234912a2ada65bb0315c665683))
(k 6 7 0x996a92d531052233534e26bb388c667e7b25a50488b752d9a8c692d9ab54e90af48846ae53a2de9d4cb76332b)))))
(br 125
(k 7 9 0x232b52422d533b1a0c336e24fc4ce0a9da489ac6cada92336e33301ed42cdb8cfe22911199fa361533f09d998699f97166e3693b28a92a6274a999dc429b33b89a44f67f1996ab4b496a0b596d4e36334969a496c667f01)
(br 135
(k 7 11 0x1055ed744f4d5b2c848195b129ad92d4dae43d972cd054d442a6835b3d9654db461a374b1236526ba5a84d9753e89baca442ca81dfd0a40d49c4aa6a2d182ccc54501908a4decf65ed364049cc149caf43360274cb63753)
(k 8 14 0xb96ece6061bb3599a74465424e42960b75464f25b23a6a85696b414b61a11b96d0c8c9364651d8dcfe020f64dccc2a48c8dd26359373f6e93306ea74b515899d6d1b51465061858288ec15a21e541082ce6b7516eccc5892da48a98690d4650568892ce417b119cd742b7519ca5b0d6ed3c548a9b88b8c148888e8369181b76a23549c8dd48a031b12d6ea6e333f2de6c29f51908829616ec76663350d2d4336e24c4d3052a280c667e4b4554912ab21c9cfc6eccc8c90537666262a15448cc867f7b4d8a7c8416e0a56cceb620aad1a2828549b45a8ddbb1d24227f21b2a2296c0496894a358d2d42b7034d63250d3594a460a1525ac15a27485c52d81aa74112da9cc4a8aa735071489654d8669221b1b81536548e6d7b15cfdba3311d6a81ed358c9a29110368c760a27f654452d8096e375f)))))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 112 238 (0x20080008004020000000000000000000000, 0x828402822a2200000000000000000000000) :=
  (br 75
(br 112
(k 8 12 0xc15893f2136e4fcfc182895888d8c90653d372ff97183330b5dc66e7f4f91980cb49f93d2528d9085b9212bddd0627f1926d2225a9b0639fc66022421fd33969641b6426f4f84b20257057a9a644b6028d05ae5b373f9774ee669f2d92109e9065aa712db1a0c9f89db05334fee215c8db1a446893f4b633011fc4410d99a46a2444539572bc665a1253c89a9e5062325748d5448a324b51b44ab422491a88bae4d979b93b99a7e42bd099a449fb888ccfc9bc86aa55490ded1bd9841202cd202244ad4059a25b012095c4d69e2ef339ba7c8dac7324b49d11248519b8ab42d93fbd8abc86675525b01b2844954c126e9adec44cb4ada6b1b04b5122c533775a6e2224ad13f0d6082fadc404b797adccefe93)
(br 88
(br 130
(br 77
(k 5 7 0x999cc7f444608790ad0f6666d96934608de1d460ccc965b)
(k 8 13 0x43ca9334a4a32888752aa44155233f09181b040ce7e4cc2453256c557a13fb2a22cd197448dd3ca452612ca1b0603c8672e371121749a46060994895b154b429ead258ae8f55b252c395d2303b59ac4986e3f97f4fd2d2b830e798aa7e57488638c7c3d6c60a5a7f4cce64042baf4306f6932f880cfd0320629ead969344f861e2a5748af45fd223061e2b50127e7e0c1d38de6643e0693358d1264ad05e926918ae1c879359987381b0452533aa891122993061f510adb6a622036d4c4e666cb496060a462a9fd548cc04688c14deff0f2dcec44440a4c62444269266b21e165265ba78406da6d454a996d9db04e64642dcb48093e56a4c80c459a0732baf41b488994ae9305f3f8189265f11144dfcae3b04bd3d81dacc3cecae225266b036ca511449558c9119e96d231b))
(k 8 14 0x2573f19b1904f9229926e6214f4fcd65212b4ccc5298e8b9264d2b1ac13342ff3b4fa3a95cb6224ec88cac8a9830327e8e903446565acfe2ca6517d262770f2232b13b12d3703d08bd2a41ad222fa4faa3506d95926b713212c17e3693b1896d454506f0ca572d93735cec549659692e57878cb744849b9b94912bb5af646444264919ce564dc865ae50097572fc650a2325f4989fc64b60be932532d3449692d4a56549c66361532d92f25d9457d450992dd4eff2d0db11958511d43cd049489fd152d394eb114d856b048a8608ff1a56857c8fcc91123d159b1914545583372324fe56dd1111e84d26529568aa8965544b2be1e322a77f95cb67701))
(br 94
(k 8 11 0x4765b312144ac4735823657512ba4458d312ee6ed45230512d72834b776363207b7707322e35130515e1053227b0302b9644935cfe32dd48c4426e6b106220578184198e7e6b8c91910d95a33310a8c750b119693121f198a9372e24ccb5cab923214d2d79d55e426b0a7accdc5be570f868bfca53d5d446eef2511d359772ca6a991294889f1512c8799aa44924a43cd255a0b3332770f262879e446e6a914cc560ad1)
(br 79
(br 53
(k 8 12 0x4444d222af2324453241440e0b1912657a25820914ce0a932bda35b057b461a40caf0339fc45bb2b089346ae444d141446457a232b6084cd6d72ddcb91c728994ae02344e591929132adc44105733d060c741f66696c472f2b6e81273388a075b4ee0b7f22218266c45a2134931828193588e5c819038ddde0b4f2226e9ca25240caf8c831d8c566676b88b7501959294f45ee07112f65c60695c6487911306f705016f077b5063295c067737)
(k 8 13 0x111829ef7f015ef69355efe215110d1031b062babbda4e6f3b222a789913266a668540c25a992b99b53e6711cb888a065708516bb8c444681cce6e4cc49dfc39873a7e9d571032b87d1b46349cde764b19b48c6edae565bd5b9f8dd4053bab9333dc5c92926441ae67a449050afabc8da35b4ec4b4d18692d8092d111b5ccdbb2bbf94940c19b99b76e311111222d18692925b192d2aca5b116ecac335a224dba9dd5c43505446a220657266416e21c61e3760888c163777a797520a29a35346025720a809fc668330761995c388dd22932328089fc0425b53808cd245bb972b89debd2d60ca9ad7973f8407066312d869bb6b99cae6e5b))
(k 8 11 0x474c125a88cac3588db292681860cac669831988b444e85f4291d0fa9d8884c90d94835cae328519a12b66a065b115c83a9ac932333b06b4c8eb2d1338e87f063b8cce571160b742450f4b49d8961cd37036091b4ec8d93626c4dc762a26d83036887f0827319a8327e4d89ed441dd8e369188c1462e5655d3637460b441ce66304d69b09fc6e324dc4b95839ccd363f1ba688398c73308d609ad3646c2b846b04d73f8c8c6223162f92f9d9fc2f92b9992c3a87512e662828ecccc69b0c13a8d10ab97c8f194c9ad0a17c2f8963445d99812e6ed1bdcec244c62324898c76345191a26b2fc6d2701)))))
(br 91
(br 65
(br 141
(k 7 9 0x4149924e5a791c2384f2386421bab920ad13862a7f11168870a5444a4cf2344e136b3463a8a1158cb45aa2b468c3c46945889724cc660225a996ea14a289ad8d017d851472457170119ae18c81259b4957c21f89235a2bd13d11a8ee25a30331658e7a1951966c460a91)
(k 8 13 0x10310aa725b33080c8451633491158c9bb5742837572215a3154857a0856a9196eae44ca33013a65a6b0911aa8510194a0a791b841522930aeb34ea850f87f17a24d8f151014c90f688d14064234457e33013762a851e627e398c6222550a0ad26cd35d6c1cd9a4044b488dd1019087d4047e6b42847111668d58dc374fa808fd0a6b14e214f61f9f8e9206355a2216030f374aa2f50310a81b3446603213c86b464222856a90d2a3190da42c45bab93a44684d2177e154a310d349e44aa1a4ca17160f2690ea1ad3285b8c065b2b0f2091a8a4ca4c459a2f45447999a4e4206d4f9267f2c63fa660be7a53e320da6944a8e5afb))
(br 70
(br 135
(k 7 11 0x3f27c2593b4dd6c829a24b53b80ccc8094f54c4169e938d9fc959574d91b2032b04e92e034922a7492d69c3c93a60e34a380cecd2123595a30d232dd14e13d3626f4e0e73b15a4ed363fc693b51c050a0853486d2744b668dc2557f6093d266b)
(br 145
(k 5 8 0x7f04e9fc86a9d0a47563499ec595ab95a761829f2b62a095b450b0d909053a65a6b)
(br 155
(k 8 13 0x2b47e123052b4ae7320617c86932d64d4ddc1881e5c96374405ba4b99880cb4ff2b090c04dd429215e9011e680a8c28e93632033321a4ce9290eac6a9d22be2bc660357969334846a9d2534a6e2e032d03075f88ccdba3a4a6b1701968fe562b48cc0455e03212423999b67c95a03ab51cb6766b25640c3170195cb49a13a7f1bb332022e65aa74282260b7b499ec19b86a160207b012b4689829f398969a43490a43105cd92db592c42a5a73103429ee664157b2f62450d0f9ab10b9b2197d263043a93edd1270512d04e662164251c04d69b)
(k 7 10 0x43085808486028535a6c26cea202576564b2b92d1d490c04d673122376567b0ada9c428851f856c6d26373586b0914993cf625a404ad8d9635ed1b1f9acfe5ec0fc8625abfccc99cec96730ae1bb3329d0a0f31d0bb01245267b0f9013cc9692d202cd9d8dc2670121a6c9d92b99896834c0677334d89d25a55d824ad014e92c2153275359cc2029d244371cc9a29c0dd4f19136dd429ec8f5f))))
(br 110
(k 8 13 0xc780a56991ec404808c7349ae5a2b635c050a9b2664d89b3981825ccaeff333d91b2327d26d262235b02f0f52a7f07e9b202931989d0bd3c888ccd014750a99099a33014e92a7b3064066688812503014e8306671d0ada049255c3de5e670142a6c8f5f2ca9d89da7e2a1fc6b4ec989d32b96c8c21511cd81b4a30da51eae226b95860c939da7c4ca768cc062a202869fc869ac3ccca406333b20210139e0c80eacd649a6c1cca3cb8158e7ab1b4b1d145947e58f56a335888a8ca6e4c59572809518cd8cff2b9687b11124f363051d0d24c87922251a672f0186a6c808aff2c1447e1cc8e8188cae673704b53701998a9a66bdcec809831b4984d9330113396ac4e605ecd52bcba9f1b3f863a6c7310d4da5626b3b4ac26771cdb569b34cb425280a6e1a4a4d595a143049d06e799a898a029b86a4cd70f)
(br 60
(k 8 14 0x26ce925a1ccada6d0a4b45a4924891c6aaae1ce42852d293af89dc5429aa3b2cb44842fa8cd68524e6f010d557d1b49834c044c9d2934d84dc3426cd212c9b42c04e646cfe4ac9b04b1369598e0246c80cae5a1624da6b019d9a4344d5868a31324bc56ee2abd048e9b0afcee320de56a780a14404e92789ea326910258b349da375f1046e9335c3c405360e71b08e2fa6c2c63a3449a7b818913a4d15e8489ecbfa7640c4b66d37372768d94f3f86093c208dcd70f01ec6b1e8448dc96b16691b0b27b488bd8f6914dd7d2705091406662f40ae935ea46420a34dc044d87f499d65afb)
(k 7 12 0x24456c3427e231b1824e84e9278d13e893fcb415a933f85fcbfccea28da4d23211023a4fe1367da441343f488c1aac6c79829ce691afa6f3f1f679cb6221fc3992cafc6c2450256c227369dccce69b25228c9d27c467b818295129d5e8cd0589fe5a162ad669b44ca74a8a7e1fe0607c9617b0f97d367d9cd223658da452705)))))
(br 99
(k 8 15 0x305594a8c14490f0694a93705548465218087360a5411b8cc04ad3f88d97ce141a7482875405ba41445602dd2d9f69b4092121ec13851a26c7d8c1454921e4832f91942d244d9194851539cec8c8e18a8e199cb42b70f908470fc6f0963790c3784b4195e33034c90f1198096c8084cc650687c6d3b2020df0f3584063223aa982a0c8089f0f8d9199d9a440482e6cfe9b49b5449a524c825b2b809be1e4689340c4f5226bcdea7a66244378cdb2a4d03ad9ac245152b4f3c382dcfe4607e7324c4c6fe6f87cec809e61fc4fc628ca9e93cd853cb69387c6e0a7dac4918ad12280c6c9b0d148e3a8096e0a2e448c440992d9cc265526f9685496d37016e827c6c13b178fce65bc1a305b7ced5b378809e422636224dea94996c3093a4ec3450134cccc61e43cc05269b879f6a5)
(br 83
(br 149
(k 7 11 0x4c8853dc64485aa2152168890b544a53e819291e57ad1066a7c5b96868a7d0b01878d524219a6916c534ba66932854fc06328325a1732106942b461a7282168b8711b2da7c4294d90b54151a6cecd229a4b42c3c2e442ac49fc6cb6028d069ac85cb361a096d9f369b96c1d63294a1602b5)
(br 140
(k 8 13 0x6aabc4fa034940c2c4bd3c880d252d485034684e84e974fe9f1d2bd1498aa42d54190104b4f33780a0ab112da488390b54f76b015ed18aa0daa7484f91148cfc41c0e0a3549f3cc22ad5b1a06833d821f1541b5445448cfeab052dd6c27d6a08187b26431620fcc2a34690527c9097bb383ca437b9bc04f33d828d233f042c0562791e69ba1e06e0fc06f6819234dc25c3d468d3589f8918ac145af3ebd896d0f362c70e1433cac66f012dcec0a4cecd7016a9e61b40f73b80b54085162911fa34d611a6ac04f33d87ebe04f67688ac52305046d240d5c6a347b679d8a6cee7f012d81a4c6235270187874af450eee8784fede4714f3fa87771012dd9f369f08ab44b92e94524b4922b35484d6d541c6ca4a761233b909632224887b111cb9cd3f5b0b596c067efb)
(k 8 12 0x87b54e505ac465a1035590b84708e109fb8b0470d24d22449d3051d4c84b63a87ac5520aac112296982b194c142df1d82881c16f62523dc14444e982a36763a4879e7051d24a50f3ce0a6d106d58d874c1435505889d28d13eb520811142ae51ad53941524cac4c1948addc6230532d3c2e45ca35aa72825ad554887aa53223a87a64f221f1b4b652b12ab11828526a24467e90a4488a5aaed8c0fd5d90d55c33d21a4548ad6d061114193b9ba469f5a90d21aa4a066b08516e033b13b80c6e1e0e70f18248a1e4cc11b8d4d6eb0f9d96c20c58d7e663cc81c3eb63cc4688dd3c3e766b06d2d67e277018a91d11a88c06667b2a63351a526be5dd060b546c444988d23d7cb3aee2c6be1633bc396c2d4cd88a0e027982dcecbd87c6e0ad1)))
(br 123
(k 6 8 0x17c448a34cc45013a42653e17a58c851b2312d0ad96a0c3dc8c688994dcdd3eb517226d627485b264b14ae02dd)
(br 155
(br 43
(k 8 13 0x27ed12031908ca360a376e2163654563a1631980e5c404b61938ea032dcb8bd0b1a4b34748abdf4cda489f86cb44f4ea8099b2135dac90903ab84faba5b46a0a5c4bfa7c4fa437b4988a91181b741ae070512d82ab4f3d595127c4fd252108cc051a6e9cc37522375054fc0c399192021cd2315a19210aa3c9014ec56f64b06edc522232dd4153e0454c1bdac51e1ad7b4fc66025bc1cec2c6021d280c6506203191aa7496b58c4febe0b69fa69e7970dec6e0e032d4684c9895ca44536a319040decb61525bc185e848d46237b35cfc2c5518c866d942653b518884fe0c529324fe5e032d6ecac088e177f63111b1b264d53fe1e5cbfac620486ab70609f5c503112c656c3501cbda486a035796860a7c9f95a1129fa89119edc4ab926204adc1d5642fb)
(br 35
(br 153
(k 8 13 0x1032cab1971a794f346bf110dd318489ec4baf880dd4ba92f060eb5f04b8e88ed954fbd827f973aaa301afc442bceaa8921a7dff369b2022ae9b4f44fd3e5a58c68c0426e9eb1a7e22fb0505294fb04d18682c6bf2d808b4c0440ad456529264d6274589fc258f69f40b76232b19729b2b8084a622d125634537015a827cd7112024b41829faba9b11cba6c4b60253559206232b6e8536230d1bf2f8b166d260b6b)
(br 63
(br 213
(k 7 10 0x6ed46232b1622aec14f868c34a6a930195901416770f21a2a982404de27a86d44a4a22c14fc8411b3b1632b27440656a525687a6c7e0b94a93a6b2024ebec81a6cde2c4304d26b1296ea6d0319a9594f4f5f76327a4eece4ad0fa99014f6d619a4ddad3bab96d3f2d)
(k 8 13 0x7da7b2d4549d9f757c98e63eec66f04eecf9f2d895cb44567757c9ac69f04a622c11e4b62d7490792dcee2a2c69f0b682a2464cb5aaf634fcf5192c63756252cae5a7b05ca545ea74fb0b195a6cde274b112224482c3cb73b0915892d52cac4754a6aa569b1f8c9d6474cb53b05b96bec45503a895760870e4e5a9b0e225ad5375724b582749ad3f8309b5ec2312d7dd5cde4b4cd06ea45621ba912752d25a5b52cac96bec304968f5620dd30cb49d52a6c7e12d66d5c54488b04406d72d2dcacb5a06375532024b5bb6baba6c2d79358e5afb4f911105216931504ea7ef695c0c1cc4fd8df664c808dd08d3f63b585af2681b7426c79a7dbab11baa595cb4f797))
(k 8 12 0x10108547a7c0d220caa15e8340a7cb72b0defb07a23d4a206561b4215ba8298c4688160880b750a214755a96d3e9b11941848602d54d8752f55e2bcde0d240cdac11825d63280a74b1a063749dc04b691202af4f8dd1218ca0c6aa6c3a97aaf15796a42959362f55e6f05b02da36026d608b92d64f09a3490d3a0e2dd0714e90360a3458e7e5e87c6e93fac860a36025b4884ef1abdc143047148b755e9fd59190419e949486336b1ba6aa6c5eabcb5ac62431d43ef66f1ba0f818311288c1829ab7b4d83a51b4f111465bb639586e866c77565b1bb7b024cb59b63b5a7f2e6b)))
(br 53
(k 7 11 0x48c64484419e88d5684062b49203218cdac207ab8c82f4c7ab3c83cc7998d47ab1191aac1bda4d1b3b09d3d9260636eae57aaf10155d3b0fd1a3d825b3b468fc809e61e5227b58811b2d59ed63f1d2635e9fc1ea0216358d2494a32bd10d5197db1cb441af72115a09d82d250dbe99b33b588295a2cb2d80ac4f39d874af496ace87b56566f)
(br 153
(k 7 9 0x60a7c449bc81a22b129edd07a4193e44a7b6b05c892d58896b8085eca5018787b1bc88af4949518884092daedae029f6ecac2c96227a68a444ec04be222177cbcb43b7d13d1932ddc6ef514f84ea7cbe96966ab42a29fbbaaab1cf4defb)
(k 8 12 0x27c1a29fba92c4793e11ed50854196a434aa4344565d029f2dcac37bec879215a92164ed661481c66ce13f01d5879276560f39dac42072b6e881cac8aced6a9f20220248dad622d40caddb5d5c2ac0d3f973d890879a34b5e5d461a5114e96b307634ec18565b1ead3f2d7d9fc404a6a229f8c9054a4464be9113f8cc046e93f82a7f2e40490dfc2d55b6712c346ce5744660321ab9215fe1e5b2028c868c06425d4a79a37f1018ca34b491a25e0c2d4be1e4de258d12330f233012deae2b7b10f8290f232465ab15356546ff054447a0b69fbac0e760ad3fcb479eacc196c90dedf693)))))
(k 7 12 0x809ad5f2025bebf3b0b18096b1ed3b3789dc04b61466b1ec3d91c4ee027996d1a11f3b2768daf95f2c69f89d5df875b41c6465c5b9f96b1419fd6c4051e24501bd97b3788caaa80e0c9fd6c8f3bc38b7ceebedd1261bb2d15e13f0d969aed65c4378996a9bb15ad8ad3a48cb76772332e65d9a3cc932f8a895b7127b559089d20258e7b9710679a025f0b1cf72e4f5192f9552b4f3a79fe5afb)))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed5
      (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 89) (hq (90, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed6
      (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (redAt (p := 89) (hq (90, 0) (by decide)))) (redAt (p := 98) (hq (99, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1.result
