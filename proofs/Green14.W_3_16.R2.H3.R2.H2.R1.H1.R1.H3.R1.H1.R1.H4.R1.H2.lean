import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
W(3,16) upper bound, 1 prescribed case. A new branching certificate on cells 0..237.
The prefix code uses a one-bit leaf or a one followed by an eight-bit pivot,
least significant bit first, red subtree before blue. The kernel checks both
subtrees, including three further automatic splits at packed leaves.
This version uses 480-bit lanes (239 live plus 241 guard), skips mirror folding
and masks the output of the red rule only after combining the differences.

Checker, soundness and board interface adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1.lean
proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.lean
at b63247b99c1438bebd38d49ca7f96b6655737d09, in turn based on Michael Siebert's
lane-parallel unit propagation for Green14.W_3_15. No symmetry is assumed (e = 0).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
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
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land s.1 M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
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
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let r0 := Nat.land s.1 M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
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
theorem closed0 : ClosedState 0 238 (0x200020c000000000000000000000000000, 0x810e1010100000000000000000000000000) :=
  (br 134
(br 116
(br 94
(br 90
(br 168
(br 95
(k 6 7 0x8725c4b8973db5c3d912113254b852c4429cfaa29850f47112075529e452a262229b6d1547d09925d14c283)
(k 8 13 0x2da92a3eb8d145551f2fe89a3f25a0a52a528a7d222a088724c755294d62541a28c1444fa143556674114791a521438fd1c836d176aa91f59e8e54ee34506bdfca39ae4b28f53a08aacfc6bccc4cdaf4788a944cdde6b88fc468e7d4492746caa94b55e4aef2ae27e4ed712644941208973084fa0c8938c4ca28a58dca5dbd766bc7cef85222499111c54a2d652da527a29135352a25c9f3e821c978fdec4b89325d064d5334abbc6bd4ca62e33350d4514aa2877a1d1154e463bd6799d051209f918732ec9f93b5c92a6a9989aaec9f93c4c61841d15771f3bdcc2de4628e8992849aec9727e2613350952499454aaec266269f3b84aaec9185399a87471269f5393558c5389f4c9354ac8c5494e559321dd2a4bccdaf4f))
(k 7 13 0x4d5254a4a689514bbc8756469a63692796043ca9a636927dba83ca9220e719a9f420c713a912a5b4c4453855a4ca74187d534b8d144992b49a392752441ca53ec1083a0e9231b4917199c96d2a2a84348a3db5351479fc7cb1853e976346d4b25b4963304266460f75599e3448d25b1841976a1c698428513998a12de462ec8392a268b41))
(br 84
(br 79
(k 7 10 0x141142286c226ba128a99a8835c933295344d16832314f626a2052a26d2852a258c8b3051345a0c94b087928a5266ad7105a7906a7a8c9c20d4e5368a29d25a18d914a516267e634a7d4424e8a42a268321)
(br 93
(k 7 11 0xee7b1439f95c3b8d951a14418a70be838385b0283512a9c68a833ba1c3caa28983295479a58570ef2b90f7322677d8499c1c14538d44aa3c9dd069320a2a3452aa8423ac1a2945b08c12fb3f908b2d16a213fb4a428524620ea29f9051948560d168289)
(br 65
(k 8 13 0x13240cd44c91b9085f49503330594c8891fd044768a23b45a493524e91d1423b699a9270aa5f22e8a81b087b2641551a52832a6489a2946a254448cbe226c745a094108da6889a0d54296ce45c74a88c621d23bd93350ece9fd1e42bf0be4ccfe2348928e1f97dae2253529499a4cae0aa6143aac918bf5849658490c75474084b9ec55e6a4095cd612e2b92cfea30b62a2909026b24a4fe8a156aa51525a39857e2848b839250f74544824e834510290c741550e2cd8ceea7)
(k 8 11 0x1f44b28e87076234893b90eb70aaa7090c0c9998e8e5066a97053e46551212aa5cee53a4c515613422fca24cd466a4851b47e828b12610b4144aaca6a8a27f45a488929c83d25824d4a5839bcaca2951222c3e954c34508942b06c209342b1b6914bc682f24d2a932a73089729c9f9825f17e53d8c60a4d1345a085e4c2a709fd24967d1c438d545f88b3e8a1a2d3f4499417f4517f556c8a72ac9344a144994544a96431d))))
(br 96
(k 8 12 0x2ec83849c1e3a8928e31902225074990745a0c828aa24c8b4291d4a95b50c4292a53a788b54d3323a9320e0e1a51d2825077a90c94953024a4fa48c938ea14102919cd7611d9194c6ba3a732391d24649d1cb624a8541d1512a718655892a9c24e4a82aac5154e55d1d06504498fb252a2950c23136153ea248eca4143f91513455da845160a23485418590d277a84a2a5441a78909474a64ea29fc93a54ca25454e8b2128a9ac9c5ad359fca60e4a49510a92904b09534fd21a09a44fe5224a85a0c74a0aa6069539af539096910a53d4e4a1071d93d15129f)
(br 144
(br 66
(k 8 12 0x13f2248e8bbb0ca44fdb223b7944a93750a522d1ba0c944a4a33c8e220c5f90741aac22d069f208ab0e244dc43a89f44d07022ac5f93e4fef2949e4116831dd3e559c42a711a392e0f24928691a2d3e24d56898e8754a40eb07419c422d861e53fa391108bb692651efb418da254a0a19557ea32ac1c947a78c2a724ea393f29547b3947a18752aee68311ba0b5d7355044dd48b939559f925b8824c5fc6a9c338a724e3628f539fa268345)
(k 8 13 0x51c4a9122263e087a1dcca1d85061128b5faac41c255774f3884a91da2cfc8b40a8c22dae1d49583a7c5254d2a85c8f64a0b93a9121c52a3d1562ac559c52a28294a0c46cfe4b9d54255aa8a31792550244a9c25556a8d349191b498a89154e5e451995020a741d1cbb50d068a610aa23a4b894999298e95595528c69798e88322c51ee3515c91d4a8f4126a529dae05353d3c529430713f459464b94abf3a8bf17e83a8c83a9d0655aa9431723d9283ac8c41a9c3aa8c51d462554e2ab4792d0c171a8a9a7529eaf92e9553ccc223552eca31129f3a87515f2ba9c3e8d29f4acfeea79))
(k 8 13 0x4a442aeb491691573faa82fe9e2ac958f89599dd69a5b573025d2da499a96c48b9a0ca5afc52cee28e755fdb6d3759ac445f94b46e6a29f639484452eb71124197eab99dc431b3f556529a87d16d2a8fa830956046991a52ab30859c8b41a8c91a52ab40d84b6899dd5253e84b93e792357227c4593e8d0bba79324f9f4a217277266a1a6b730aac69254d6eb4f38d44c79464fc99c169212b350519569281b8923224a324693a06c227c495274fa244f88351a640a31ea666a53c4ccd533b89c6a24748ed2438dc493aca14f278e8b4ccc5d81cde63b2740d845c8b90be5911db1a7e2669f8ce5f22f1a48ecaa73088fa4b69246529dc929634fef35344d050b45)))))
(br 91
(br 73
(k 8 12 0xa2d4cb0a9254d4d524a6a93993c8d74e969234ba93ab491a3325ecf3312e2a335283215164625253894b05369f0ea949294daec91b5e960ab53937011de223730ef4b4daec11b23778053b2e7f1723a98995345553b2352ceed799d3c04e9dd536ba274591809f4db366a7924a94a7447523a091d5966a54ca9a049aa9244e3a9f94b0696142791535109da0a3a4a602cd0a93c84ab34a9a8891ca5414eb5c8289bb995635ea6c199d5c6183a933732832366854d447927426b7309d4c48525a5a469f6b94f05391a254e4945163a8acd4a585dd3c9e29f692357377ccd3747)
(br 80
(k 6 8 0x133a2c4c408814dca42ab293aae41d5254cd6ac3094a4a8924a9992c4f94e4dc9e0a404224d64da7d1ac1)
(br 164
(k 7 11 0x4c9cc8229b5c22daeb909faa428e0a9d4088e9ae8140532bf11d2e494a029d40845c0499b5d329b2525c8256665f9e56a4053b1114a8a9415a9414e8a1a8a9d2d57e618791368e8654f89a8116594a75826918654c0d797151a2dceae1029d0814e9ecbba7c8c2065248c6b4c92a132d927537336b845c9c2652993c0422d3f54c757e77)
(br 136
(k 7 11 0xa9a3acd2a2368f64aad44f9324759a2ed555ad2c8e8274a35fdec1ecf2539369f1335393d1ca893a90d04a58ce09b257334f3caa22746d0d73a9569519a26c4ddccda2ad2a4fb38265024a9e45fa746bd46a6535532262a775545af5701e6e63aa6dae1514aad49d5dd3cef330fa26cab44891a2d4727d72264a0a3aa3a6ca7ab6a7669860a3157233ad5440d1c99aaa5284cece9966c757f3f)
(br 171
(k 7 12 0x4a4949f48914b49ea654c39a7e461126f99b5c5ce3a5c8a2c14b8a0260c7513132665da3a1327907d8eb0493a663aa029d2025dcfd020f2992e49d129b89c49a9768eb04da2033f458734fa6c276b25660aa6a4a0a9266a3239a92352e821e44c953512e620541a5a469d998995452515335099398b527537332a24149fa0552bb08da8902b96c83789da5a8cb9a97130b64d6e623b75a5ccd9a77)
(k 8 13 0x28e6b4b13e5da3b4314d66497264f24e89b60ccc52e6a2651d99d9cb09753045653351a59612532109b4f89b5dd2e8608cdd5024ccd68a1c4ab1325583bd3446cd536d7404bb99d3c1e6c26088d1ae406b299a888d0d7a8a64534ee9d242b0953275021a4b9967a5b5cee9b9982053b054742b3014e8d744d55a8a668b27027cf72791a665446d182b58f2815f890d0d331465ccd5de09d40a8d43169a98aad4cda1034d77ccd3747242a39768e8c15545594747267015f88727482a8c998992947494a3a2ed1d29d0c809768ea8c8ec4c51d01409553691353f3655ccd373f))))))
(br 97
(br 143
(k 8 12 0x59d4214a50cfeee7716a50945bba5c5594509988cfd6a871515166a4d64f010b55243b8b543d367e11b4b83aad4a343d8c8ddc66a911119f916264a2a559a58c3050f3f52d5628244cfd4b27e42d154b1d13f5091e53d4b14252850a0e9b3f3b93f0833bd2d739389f8eab543aec4c8ab409074a85510741c6cc65045ce8b35b388310f730c1a5a8a89778b9a9f358188397f4d0bfa6a8c246832baac56716ad8914c8508b5bed074e41cbfa6a1e7f47)
(br 95
(k 6 10 0x4d53f26a9fa2ca3a0e9913f408ea1dc8b282a3935488d94463acd4ca8ca39060eaa326522b90ea1d52e40cb3aa3490c618cef114cad41dd3210267428811dd22243033a85ac443bc0d12a5)
(br 161
(k 7 10 0x51c3eac34924219e8e2250ea111594840840a7d73296c8bb16ad90d26ca54b9a4852d053309091c6b4f9772950c1c4a5720c19fa1d47558995a851d576116b07147b9a0e69a48a52822966627ca594c1c4ce0e33d1c1d54a5ca5d0a2ce48e8e29d84485473390e4ba24a0915998acd549fadf6394c1d4283)
(br 131
(k 7 13 0x18222a939ad1c5263a28549a08d9a685b0a3378d677183b6ab283088ad466a9507632931d106304b555aee529acfc28f0a5aaaa2d45ada555888832eca6d55422d45aaee6a4745da868a474c1955ad91daf9ac4fd06b9aee9327052d54de1dc5b14a6f4982a2a4bbd32b52aab392977834903815167e0eab52eceea1127a292aa5418a529e771721d47ea3d9d2e13f47aec23ece9fa555733)
(k 8 11 0x52c8420d4a10693afcccad9074b28a20c55a59230ea90d5490aee7e770b5a0a8aaf9235551d9fa1c889062949510e294ce8315619d4a53b993514c2a29109933a154a83266a1b094114556e832128b251423f8a515d273344d1c4f91222321508912ecee1fc9f11c294a14988911d3e67a39334fd4b0b897733b99a32394b3bd9cb9839dcca8cd5224a60297133526be4444fa2457f1e53088afe234fd6d73a59550eabb91c9d1f4f)))))
(br 85
(br 96
(k 8 12 0x157a5848ea6852d5359fa7c22c5544a6a25365141a9d150a24a890c685053d4d0a9f34c745153a2db291554524645c750a2c29128e49a469d13e1bc93a988b30a14d22a535153a8c8ca991227d43292ec144f88fd0535243295d89a984894a63a122bf2864fe3e830bb474c28f13a4fd33bf89311f1d30c1cce4d48f927451299288ed15299a9f481a740aa39aee8294929136618ea154e4143514392a6b691456c8d251491cfe3a1073f5d9846c861224b21cd3e5d923534385c86731965415459f8b95dd042d31fa2a4a29cb48c29b42c745d4cdb491f3668b35a3a041fc18e8e5708b8ec1c874188e89fa0c7da3a048093f8ea2cce27e8b09a4953a810efa3a0e63488890c7071129b09b15e8e1cc9d43a0e8323d3e8d)
(br 95
(k 8 14 0x264a52229d27e24228321429d45444f9aa457227f212a2207512ca454a29d4722329125a398d3aef0913394d123352836314e28b21a3cfc488ff1b5c83ac6c5d8eb3f17680d1492a454a24439122809845184dcd522750be2a9fd9a20ca0b347528e669413ac8c1b369828a9a470544692334b4a0745a0945a6ccc6baba5959a8aca429cd7a783ed24838f8913668f254ea049f9554fe6a4d50735d322235f2449fa0d0735d72080cfe5223e8192d645567f1109fa448353c8d3a8b0654c82fa0d1a4950a286634fe3e0832068f35031d8d49a0a140c34b41c7dae484b994647547a1c7e0e2349fc14a1a46850b1cfe860c33f41c7c80c0d0ea9)
(k 7 10 0x132a90ea48c6cca67e29cce9f13329f3588a54133a8a454a2549490a8fa053a1064395137a942168a2a9414ea055213e7511282902a9285b2bb08fa791f07f4093e9b29e57a392e09127d4f4f13e4d68f07102205224f89f20e813aa6d9a4d5332a227ca0a2ceb071353992146ea654439a9c8f27e464456346ca999d3daeb9)))
(k 5 7 0x48d444ed14246a299a46404544fea909f9dea2912522049192a7692bf)))))
(br 128
(br 97
(br 143
(k 7 9 0x524a294a89146a597e99a0cb4ba959a88bab65595068a28c4adcc4cafe5b351439086525c22252e0d4144b1e972925217fa5ca692555512e75b17528f1f4f9a81a502475124d5594cdd68a20c8b31e8f27)
(br 95
(k 8 13 0x12d106b9a5c96afe4c5214b6cf4b346af94915fbdd2efe1dc8bb99490ee57d02d905b9dc816c8b757e9299132528a54884aa0d6a390a2a665a2ac5de6aaca66926d13a0ca48a5447a36995a89d55a1ecf2713a90888a5e5229b214a6661414c8b588cc4b3cce3626b6103fadcee991162656f11252366bf4993d3c4c56722e3a9a91d24e991a6922666324f7b2636706326732555229522e222e69918c8b16b2950216a52c45121fc8b116b72aa9716a874cd9e5b47)
(k 8 13 0x25225243dfe5b4b043e0d559a975a284c90e8330643dcc43aae9212b352b345156aca422d5834ad26b61daacd1443ab349af847abf67222a12eab512aa5a5c9c16a88d2d219894b9a845e5c256f6438a145dfe4e25444d05352965b470a190a524849593812331908ef671212e841ccd2a51a5c15d2a829112b2d931e4fa85565eda7222279494146caac4e3be3c4a87554488a86b63049d41a7e9620ad9131c490533a86bf2747d3c50a5212aa596852cb68e24294a869e24296d9c4b6cf6116b296ceb0d1c48547339294b931485b34f4192925ae3242969b3610d9908a14bd3d1f43)))
(br 91
(br 147
(br 113
(k 6 11 0x2ac4c8de9525254d0e6c8994a69251c3c94b6725a4e9464a4f7534fd020ea7b13aab4a8b9949c1a1caaa6428ef73f15251d4ceebf13221c3ca6450aaea38a3a6d3233b994756cdec7)
(k 8 14 0x102bf1560f687302ab0a5439576d5fdcc5a5559488b55d3d5b2ea98a6a18b45077b3cd50e1dcab90e0ee8755ece8b1313c9169b4c94555c53d16c57384da643144db66a7350d7d9559abd145d9164dcfcde2a44aa8b4f1329f8792753f40a6c21cf2d098a21d328b5fc4c1336ba28d99a8aba7479aca424d4a2d644f89ac14ef5b13182a434f4d95b29c98b5c87094d3d5b4dc86a61b34521c6c90e167ace6565a295398a6428b4f4598ee709f6b8be6f899cc8994f2d87b4d42753e398734cb5c3ba6aa78ea18e37c4d329bb9829a9c9b5587b135b9aac4a4abb48d9aad4c775fccc584de538b5ab66f4d83ba64810f21ae7e39c4ca152a13c3f40e2c4a55229ea9db4a74094d7ea3))
(br 159
(k 8 15 0x4eb64a68b095ba8958e9dc4c99b256c227c8b448c1ab6c73342ed8f9b3b9bc1dc509cf0e60b8c255822c3532d25870ebbaae6f898baa936125a508364cac196c8ed5f0e55e5c214e74a8f3334b4aed025fa183cf364fd842698e629114a6ae66c21ccb870be5c4b5e6214d9c0921cd83c9bd9a2658e77ad899c844d6ea55cd96288b1dd832de1c2a72162b9caba7a6c16b290a1c3c869e07340b9e86053a19c614ce32de1ca1aad8250cab66a9c0f2694c8e34cece2648951896a14b53044b62655946894a83490e9d29c7193321c6f4eaac798f31e4b61e6269b316364a6738533b8d6a3408870eea313328db2133b39dc94a8e926b548a93652968c62d3c484a7ca74625aa7d4ca6a310e4c6f6c1c4d16bf)
(k 8 13 0x2c253d0c50e420957686cb362233683318d8a726c296d26c853a483c84eda6a6814dafc4d8a95face14c4aa6c8ddf555a9aac242be92a9ba993e972929884ba7e9a5d66b7399d3cb9899334c55144b89b584a309b40b3652226a5336822a69528e6b439689f53c286c74da5c13295b3a8635e5a29a9d4b44a8f60e6993bd9c536d25489b4cb1c35d3e6f18e4fa5e277399d5c366ce988b383c9d6d37517e2fece53ea663c6c332b4c45574a9434d8ab539671b3535fc7666524e29ec50e645f569a4a9c509532a44da7db229ca50a1ccbb69333908851ae4c5825189b6688914644a9cbab8ece54c51d9c29531a98e328ece8122d7f11146669531c651d9c8b5fd04a9a8a518d738ece54d73267675fcd65b47)))
(br 85
(br 93
(k 7 11 0x4c5214b4a7107431124cc257161cee7536b851d9c4d6cf3307bc5ace17c6fb9d4d7f2715944890a4f511214b74628f1609e2fb9cb1a1d07675f8b3aa361a1cfcb18a6d8e9604acd5b265b9851935566c73f087b394db19474b5f879967b1cfc4a6c6b9aea5ce234b50d131f0225069d4092949d5214abf2a7275186c9459ac7c4fd06b9a66a9c9d2a2a446d352913f40a96434f)
(br 96
(k 8 13 0x6949c4ccb43b533314a422cc78894d2227b4fe8e4d922851da4cc9698c8f92db3cfe8f450834c92211e99244da10648a653a19c8f20d1a2448d152468e44692253132469b4ca1b43fa7494a348b3523a1a51a476ea12742c768b2110a214a98e84fe224464e8594b3446834cc6224c45cea6152e3b3c9c98844a9ccda38b3d4e4f971b88f97f1d112ed1122fc9b4296b11153359f898a4ee30ca5f27ca94785fa96c294b49a14b54d65287099baa62379454c68e1bc50d064dd1d356c94729ca394f4f4988924ea1a6ca3849ca54e93d3d4305)
(br 95
(k 8 13 0x93967989469525a8d832a44ce811361d4673f91b489b49688d3388f98dae8b0d2147114084ac44989552b288cfe3ad91419f9a522cd19a0c72d0969d58e891274fd1ba288fa933f46e42524991c72996a050a28269063a671a66d4442c8522a514d9a8752362226a65348d926b29030a16924152d9492d5249fccc6134a9c20a52da4d294d05025351126a4094b4929a26a8125622d90718cc3b0fc4aa6a5294e22694890544429622a306f1a6e285448890de1b3052fa04369b2554a5a89227f1168d28a2065a3487538c93a0cbe634ca7490921a6947132658e8994766a27f214a454e9ebf8a3a6a63b0c9dce1273094134a944a89d52d34939276c89ad14d29924e9491d6c8d25da4843cfd2181851cd44d6ea8d97463916296a2991519a88722d519fd363e08323c879f8838d8634ed9c2764ee30d243a2d0aa9)
(k 7 11 0x1362043aa6e3ad94a4a9042a6491998a5328a914c4cd84fa51d332a499a544b68e874484a99449ac621c4b6e6952fa263e2429f933610ba4a5422229d2952a895394b08749a674749c528a594a7e2968e29d3f2434730d0c90a52ca91b32f43287474fed293d6d36c7))))
(br 82
(br 93
(k 7 12 0x25ad747c3c96a90df4476669395926620b274e9052067ea92268a0bfa4842d251f40cfe4296d9ca49350f388d25222b2a495505135799ae26696bce221dc9da6a04f221cf33125d1c48ea424d53f8fd35523cc2ec15135120a4b58aa1)
(br 95
(k 8 16 0x99a7f7751c4a8e41dd5253088a5b4b4093f3b92c1dd5f4092e4b49693c672ce8fa5e8e63067a39bc5ad7744c40a37679f93fa3a1c4a8855494d4448f2643aa15029b2a2a496394a6a57c40d1e5a7b09b25e8ea30812a454d14a6a93219f84ed44a2a14a4a8a99938a6c8430a4ea66a31129a2664f4999bb45155109520f1629a8c53547219f91d14d54d166a5f420d0e66d33510a351ea29a9d64e6045193f51d076796b9c28e424854513351938a3d3485515514752913fa693f42c869305)
(k 7 13 0x9b28c9f13228e9b3c8550ee4da645065a89438877684ac9d2124ea489d13b454c89fb8d430553893d2c4393fa6c842654d8f8f649ca1c8536e70aba7e938984ceaeb9c4c49d6d370554b1c828478baa926536141aba9b7304a52761388cad70a932a3c5144852d25d7349b9e3e7729a414ba535424ca6d8e1e490a44a4a52a2d340f27790974995390324c93a9e8f9dc536429113a96a6546c5)))
(br 115
(br 95
(k 8 13 0x83475291134583941cc440cd6a710607d1620d4e691314b47fa98a998f4b93ae64a4899062a6635a94727a7a6c418d216a33d2c51ace88cfe6213aa393a4423e81102914e841cfc41c7c20e7e948b1a0e3e9d53875031a6ca7256228912a9127e318d6812ba96a8a1eece24f1d262eda8a656a0992066294a6b4b2a727206103674188fa0dda59e6b3f54a1c21451a6561a2a5213b2752c4093b511b253553459a8c529a28e4e94a748f8be266a2083a6c7d21b386f20c5345aa67e8d)
(k 8 11 0x48490a5b611e640cd64b5215867e77242a588758ca6d2cef1f0819f887cb826d0ea910e4a51a81b0d0c2567e5654b94953236434f0914d84ac7c3ac4d264443ca443889fc7e22894389344c3b8aea1d128f2b689a6d321353baae23ca6932949de3e931359389ac9c4fd2729ad823a612e9da87266869b54b1c2c67723506a592127c9494d90a34a7a795312daba1c94a34a70a8d867eb392946a0e862a44ec443ba0420c2a4ba389dd02931420ef4d274a762a363ebb))
(br 118
(k 8 13 0x29749262525535d16a2af27584afa974954d1449d4b4d89b4a8399dca1a6d0e49c8f9ec93a6d521ec7353b1c0ef2714993a3ea74e9494742163a5264e5263f455493f0439de4f49075a8951aca66666631126a29693a6b6743c7d6abf10e26d5247c5250a8fc9c4d86d43ad57e106bf4c50527e49ca2c7ef249d31a4d2d4ec126a9994b25d464fd1b0835054b9fc7c9fc854e27e910f24cd1247d32b523a90a3ea96384dd2c8faa44fc9b2434f98a6aa7609334fc536434f5da4c22279136995a829e7f2149d525d84dd2ca5c7420c50c169f270a7a6ee61a457cd345a4c844395128a44a864e15fa2c9eaf1360a7c93a421458fa744fd218184cdae3ea95f91f106479429f608609e455e3a908a11035793aa5768d)
(k 8 14 0xcd296a31454a52da58815152d41a9c2158ab508329f4b53b04378abc4e960bf1326d82bb12a5483b89b43aa5460ee9d514a5cb54e12a4186522696a7608972069f8da31a1c439ecaca3a18448c45022ce874aa0ca394743a6c5251f149d4d149247443a6b1fb382366b1fa8aa48190201f2bd3cee51d1f359360ec691dcf6a711f5392e47d2da3a8d7e992525d93353c4cdaf671674189ad6d36871434191120c50c8e9b439112749aa52a96bd5c41889a592d111b3ccd43af94b29729a7a9d829f)))))))
(br 96
(br 121
(br 143
(k 7 12 0x20ece50a1ca38a7d05294189fd1e42464a12240eda0a42899fa528343aac12b470814ea1cbebb2324a8ab156891ab1990a9c549472ce514c281254a38879f9ac51c9e7b4c9472f69fa6a21d535126a106879fd9d56bf)
(br 163
(k 7 11 0x264bfb293f52e6b690bf57e662fe7e13abfa5dd45fabea096713f55d6e6b1b2b626e6215b35d329b668c7b5e961029b0a2d053540aac318a4a1589a9a7e995fcb42fece2acbfa1a7e3565a5f416754dce0b4114e31aa72dc583cc14b98a729296a6daa29d7b7914ebc95226c29cbd54e25ab513b66214ebd4b68b21)
(br 171
(k 7 12 0x50c22249a9c5bb5e97190415376750e8213250d56a7040aac12735c7d2d4e52d6f6710650cd6099b4a9e0a29d2a9f8cccc19abccfeb628a4fd2e322a74528b4b0d74c88144b36832d0a894283a78ada9e9b9f95b1561369f99d3c2850e41d0d9a50e262dc4185bd6d26a704f41849a055dad8bb89ded5326a50c498f61560b4f5392d24dae89a7e9729)
(br 159
(k 7 12 0xab2fd131362ad7f1d0bfa4c84112224be07ca693a5890d6c56d67988a09b5421024796e1c96a92dbb0e3362de5eb66f129ad93a4495b2748940aad364d549135a1cb444a54a0a9244e5a6d096d0cdeab5fadcb085bcb6262a72d12dc38cd94a43430955b8ab2dc8e22331486cf5b4d8b52550316f2d0a94c96e44489559a416cd6898b7a191b44521b3a157e87)
(k 8 12 0xbfa5cc44d8ab5fccc25a9fa58832ce9b29a498bed2d4d545065372e22283b3a7e66d711156d43055d9d115f9678cd2e6250c4faa74b968a1a7c13e93b29212257a2d74109f2f56b5188d9e66a72ce093a88936a85ba5623658c8223672de6623511126b7a5840a0b3316f4bc088da2c666a4cc265ae13540aacb5a6a9953c0cb2a96930bfb28b293b754a89aa9e97110475b8995f99b1b988a72fccd053ddcd72781e692a7bd814261e22831067b24cf2a74fd2e534f)))))
(br 79
(br 85
(k 8 12 0x26c2a69616944d1e3b41116175224e9032853254cc453d4e2475122eae1036722d0a6cc640bb7d48eae0ba832257a11e4dd5db224e6f1132350ca47689394e899186c9a44490a4537848e4e8f031d3e8e9b0a3d3e061026d4192739a9c9e44444505a3bbc2228983a0c494d698d3fa3a6c824fc53a2c4a455b688b8ee14366a241c93a0ca74592950c144767e41ca75dd14bb21143619421fc9492358c76897788c95b50cbb329cd4e50c3b2ce49512838f63390d1e1a441e527f1b234a24a3889a1c0d362a49aa0a1a41c91a44b66ce0ca8923d29929b4539ccb3a061cdb29d41a1c2852d20e93ccc734d9272222694394c1d0616488944814e84ce0e4969f11122b92224893b19088a46852687320e7e992320ba1ca151d13a653984c8d3111325d41ca54ecd)
(br 94
(br 68
(k 7 12 0x52c586424753f948a8c848ea7f2914b5b921a0894db6a3bd1e8a1a7eb8aa321bac14526862534b48551169a1e947a09199a8625196ea2826996c949697190867209758e84ce235148a544b52977913c091313f4b549baa4b2128381348a7223071aec710544e4a578e877c9522851714aa0a21c95a483192543d2ca991b1341682114651da108838ec9c539af530d61947f41a364345)
(k 8 14 0x1052d294976ef126365de95046a4ad791a6a0f2952468512aef50db235d2651dda83092a47314a423c854e0a75b6535751c94c9c1e54f2144d062642664f6509188d443d8a8c8ce67787941b652a1236c8a89cc48e62936ba544cdae2421e48626b5ce61e52522c3cd1cae49dda0f2b39212627992b5d268320d3c3d9162468520a99398795940e662888731ad32a4d452a1a494a42a911127d8c909515ce46889e43c8a9222796b95c524e68707993a86ed0a911b29253631e5ae2523cb5e4e7f252154549293cc1521a78852642629928f271c9e6c2a7419942521fe666b105484d6c303cd2cd6935081d9494b4a2c8492d94a885125a59e49503b5534b92a5b41055476971112729179269252d64a8edb294c850707))
(br 91
(k 8 12 0xb8a244a6ae4727e226af230e2a394da2894a34235774f5088c9ad2a114a0a849908eb78a590eae4946047685b8ca512ef0e638852cd7358c86b0f220a4d2a296a3aaf23223132527b22c94a4d12d71168c87b22d1250c4c9944c882a1511a7a3323398add2c62e9f2349a9c3392d28e49521a7dccb6252abdc51da594f07935dcc1e5b222250dbcd653cf633d2e664154f09a35882d5c90d3f37330a72860b3f1766f3981e5765c51d44896a5357474d622494c74f74b898ab86cc169f33157a792153505a3dcc6c82d8813cda46ca328d8287936519a695b44d3f2674f94d2d269b)
(k 8 13 0x27e5ce4e8313623542a08a7c9c93da449d429998c1424ea13588290f25111a8a925ce3b272ce83d0d060f7033028ea4613282d3e6288a0ca693182a4d4e53c4c6ce4d6a31d147a69318288318d0f2528e8ec9d374b2be57c53d374b8893127f11438a894fa6977119384788ed2d2343d06af130a3d0d0619421d42894788751c8eaa4a3a4ebb4d94d131bf94fa3c14a4a068753c84b39212436ba390521c8c9122567ec70448474adfe4f4f47835a2420a895091c3291248ebe52ece87121a78ca26421e5b1144d1dde09394a84224b627e6b27493a850682a1c94b3423a66a66229525299911a397220b735dc860ec3))))
(br 93
(br 94
(k 7 10 0x2149110e94a34949f477a0e47d079093f032d9d071f41d0e890852f91341d0e21d1a4a4fa1f482c74494faa2c844292135cb721e8b4144aa42c2794183ecfe0e1ec14e9691d252a4a482d0441521a0d143d8309cd0f1d1f512a71499092944c5c5132192921262a92da988ab29828b2d252aa1)
(br 85
(k 8 13 0x8927ea3aa7113b492a5247d523651f36a3412948c7f1f4450611da994c632ce328dc41a9e4e23e88a0e0e3648394f1917c7d33a0412294c9d0211e5ba06864a519286d925224683574293f23c8949929107949b4a950c142162251c634688d0d58889146d75610b9468b9a08d98ed9c53d4e2357f533688f24c6ca346517f25125488ba85415024149310a6ad2493c7d532107650ea650c83846a0c85a1df4b79f811a835fb6424e82890c246c66ce13c9a94752c8cd0efe18641d2d47119429b343b48d993d9ca197f530e61d81963ed911283a4d06106d9a1cfd0220c5b11e8508f27e838fa4d5287)
(k 8 14 0x44494a0a93089c45124452642a1c53499a63054988943a544660a318de0c58e9e44fe228943a042569a828f610b43111449028343a9c10f31b287b21e9210e8393c7b23a52e535749810f199fd3457697298faa4438874d89b2a50a36437a049d1b2a108720e8250aa51a10f5753c52c15287a0d9e4b0749bb422526255054e840ca411b4f9492aa11261fc2260a5f50aa62610e4a96c50ca74b29e54e87235387909fc651b0514fa594ba991d9fca423498a5285899268710e1e62650c16a632128646c14b63788992687141a28d9086853289fc4c269b25310cf25f2ce46a9ea196e968108742926287190a2829e4b6954d873094d2ea620b73999731294e85f50d2e267b1334093339846a0a53505b9cccb62527906d408cf130a996d0246cce9637a6ddeb711f24c41a050e0a311127054a86d083ca4db0525542c3)))
(br 142
(br 85
(br 95
(k 7 10 0x14d151a1cfca8d1c91c0c5492924f49369293e92946c941168d6c89fc644fed3418fd148c9da264a9a88992448d6ccd48c932525c6524fe52499c64a4a324db28a9265da18c989b476a22a3a4e8310e07f40d264e8f6c83e8a24197419d4e8127eb79493f5c494949504b248d4c1a64294c9ca0c451285)
(k 8 13 0x1270a719c6ca0e869385491233a6c225192ca9f2e371114c6369391b49d022249354a3c839354d9262a319539195042fab541c9d133f125a0a86113414c6d22cf1908d9ab648c9122d4856ca04a94788340ca6a823b5131f262206334308940aa6a1c1e7e1271f27f4394d2c2cb314c9128c854d052983903252bd2a294b66870512250d521475ec1c252895e9b343828891614c68e365499fb8c28e8346d0c44a5307428895cca1b6549a2c844893220a42a64913f8991531f49830c6445ca49111926a5299538a3d9c42a044c51926a526d2a536cd))
(br 83
(k 8 12 0xa8d7c44a1c4cd269484ad46235711224ea24a844a049518aa8a526ba58c52bf512972990d244192a11283d46971f149908a4cc438e932143890d7c41abe9093fa5a1d261365f8b39c769a5cc532ed25251cf24a686093a59e4a5929938239076b296909e68e8726a90a55c62826159490ca60e21c9527f491512160b2910aa8a8a514a5ad50f4108a59d7542949a28999ec1ccf29321d2b2144af4a9a6638e96918a0d9d4b26d232a3430e317f67b4a935313691951a1a2e8e22c485315e94ba4b8c52d7a99d9c29669a4891916895ed0e7e09ba5d4ca5ccca589b99d9c11ce646646a5d0eaeb7)
(k 8 13 0x287474fd271b3051c6baaa26cd34a1aae9392717ca449a660fc874a6a6d71c6a1a0a22e9a59c9522e4e297670da3931294db5419f99c22c7d8c89322d120852f4fa44d2c9571891a2471cfe2610e6d24649d3fb6a828b5f8999499f82fb8e4f6d1b2a9894d2e27572a34124e49a66d7222369131bc899274b2793311b3f26727b6a82674da644191e49d12044c9d1e23c41a868943b0c21d12b7a5848d12b78988123c339063da1cb75f84991144b1c4c4da24c4c57e992868763bb419e9624c44a652936add364c48726aa28832f441e2293a8849d3fa8a1d12c3089438895e86b26c934cadd2ab51121ed1e2548ca0e8f2252649c52c3e55ea693b5d3652447cc746d05da35c49a257a12a930f624685a4afc584a891b41abc4d6ea9)))
(br 72
(br 163
(k 7 11 0x2925ab1c49d0e98887909312924990f219fa9c21c98a654eed14b52542bd08fa4c4a912875a85117a6712a8b0bd33a4c243079fa1d42c32222264a29ab2a15255f99a3660a53449e23490b966cc72e13c5c941a4c944c9b2264d94d85744c144c972cd31898d9c98c14222a0a15325cb346ca0e1632268365428d9829339aafca69da2e5aa82c867eab)
(k 8 12 0x43843cc6d621d1ea72f44dabe9fa6a31c43a9e620f29321cb91321e52627e8311fb491136d2d0ea776887093a584c5274ba4a857a0ce4a8692649543ad44796733933839254c4d91732cf4b88d250ea16193324a9ae3c1b3358ccfc9ac7c4d9351bc7f2257ec7125a0a6a27e495314d53f45c459aa7246a1a620d28ca9c89478a4a9b230364a3358889d46c667e8755d8c3548dd254d0ab6697f258885594f6929ab99094917a9294d5cc86862e4ab17b4911399a36a5c466a2fcd72862f696c705fa1e86236aba99610c729e238f1117197e87a5d9c538b3c6d21a1a921565398ee3063d9e229b2fe975f05fdd66692a422644cb5447aad4e172c52f5af4f9888918e4160e6313282a3c49972ed11257d1f63843c7c50c86ce4860ec3149508b544af68371))
(br 163
(br 107
(k 7 11 0x24cb526c90a0a0f64394c8291693cb84193731b5a9c548b5d04b5822d0665ca7313cd84545695060a2a27990d3cb3a82516428953af45e90e099535de9b998a73bc538ef4e9ee462aea5dcc4852db9a2d26b7)
(br 65
(k 8 12 0x872e48b2a4a0a2247d528d04093331242415176b20a20a9321e433f6a8e32c2b5d055f127154f2266c249683051353ca0e448b6cfe8214c3c90ae398d2c2a8fa4485d40ed652471aa4a2a267e49d314945e5692d36198c14f3215ea9c5060a2a57e3e881416622659a1548b41c5716192c844cb34989265ea066cc1438ca1afc90a924cd3cce214cd2394b0cf3350e0fc33186165b632474b28226d0788b3498c144b51fa58875f5499191fb183394f7f12d33d9e66bf1daa29aa1de3354bbfd86462febbb6629f176799c867eab05777845a8642668992744299aab0ab77a9e242ab83f0cc613b6723e90bbc50a2ed64b52128290e15611452d50e242a0a2563c2c7c2b8cd1572133b8c4a99a90c1e7ec3)
(k 8 14 0x4b50f6709d26d6e5b556bf0b391f5ecfe8a4b6db5117a4b43e9e53f5b8b99572d07d96a56ce48d330f29fadc9faad7e26b6d03da6ca734855af4819c6a73e86322448d335b9e6db7913563d3f93da69609b4caac4dadd9b1116e1569931466a85c608b4c891a2d3ab70e39faad7e2d4d524e52ca5a4d3388adc364993698eab4d8bf0935e9e45e97f492664d6962acd52fe5a938cd2dc5b9e6469953cc41954d71a6610e2569ae3111a5a4f321873f0695b9e4638e4779ec41d865baf5420d92347b4d98c1a69226db33f558934cc76a150516e1a47d5e9e41f493d157a89246af81a6c3235e93f55d254f2126211699668265569b318a5da417e8b5b97b2d47ca7a8b21b59115156310726cbf96a3e2fe46990b56185aa84a75e8bd485235ba2410eb72ad7e90d267f41)))
(br 107
(k 8 12 0x26a4395749aa452c55d2637ccca5cd453e9249cc5529b20a48d332b891c65050e64195d3223c834850508991a54f641491c841f48f96d8ea9d2d2647c49d2d0ea72a699a9654d33b79230eca714e22502730949b53a2152a7b2ce998992524aea6a69b12d899131bc88dcea68b9383bcb7332a72303be669b2d8a754e4673105a59454864693a792d282141b9d16a723111b983dd4e472709b266cea9ccc439290b7334d84ac4d233d9190be298875349d2eaeb709354849a46890e649849c8d129908b24d3251512955b882899a5d05290951b848ebf313c83bd074b486524cd4b2975729d841167926299828794a493908266636b0819275b989e4654ad3ca0921348fa41521a2a254ebd)
(k 8 13 0x5a51933477b0c5a98125b3f5097e4953347c4d59b3f558fc4466a2ae3f771254a5424a59a17b2d4cd2a4957f0713118d6a09e3550527e1d99d7a13c9d4aa842e7432829a92dd7cfece09977e1cb994144a3367a5ad586296ef5dca0d9ca1d5c4d6ceab8dc135445b34b26b1fb393550d05aba3d2925a4669a364498596cc666a332c1c642f68729bb88917da18deaf3f55a1c28a53e4a81a093f9a9354942e9b48b949292be4a4ba34a2d9a08936c44112692389327a050e262bf2464fe222ac88a06634b768536cf1941c4d65a5367e2a46d06d889421b5264fa5a1daa50c889e444cfc838279547b3c894954790f276a0e4f43d2d7aa7))))))))
(br 92
(br 144
(br 94
(br 79
(k 7 10 0x1270e73c9d4ad85d1e4e2d7048c7e3da0cf2a70d91e4ea1e4756b9045cea25d452c45ae22ca92521fd4f889e50628e7953a242e7511e64e4c67e0f37325e9e544949e41ccf34f6b879539dc8aa8a5294d28f254543ca973e454a55149a116891227514aa29748a9e6d707)
(br 72
(k 6 9 0x24abf14d506369709761a848397e53d070c2246473d87b2fafcea2148d9167544aac5c442a057e20f476282ae8f070d6bf055409dceaa3)
(br 121
(k 6 11 0x6bd1c53846c8327a9c544d6a94693f296a3a7e83518830f6818b3d1cc66b4bafca5a3e2fe7e7711b5382dd0aab29d1628f2523685222794b842d055289)
(br 107
(k 7 9 0x103aa9d4444f2428ab5488310696974889e54e890854096e1e43ca254e2aa1355539dcc18e8f535581f29e25aa6dce8e5352a2c4485d03541a055218a8352881283470c541a94c654c3c8c2a53d8891055697)
(k 8 12 0x27e969dc093112a86b3cafc46d4e62d333ba9455a3453e7e50ee203cc457ea7afa2c2155653a2444849ebe8b0fea52863592757d16a35f8174feab28e0e286bf0fe20eadd4d434594c459130306b14d0a1e41e4a68ba7a0ea353d1c30e3e8983c9d4d925c93aac2952ec30623c8184aa5d1e52e4445d1e636a7a792712ea1b0ee653449c51b9ca7428a739e9b230ea92a9aa503a904894293f3cc457e30c519862ac45882a3a194148d33116505118194d4f4f07f0bf43559030612e923444f34f53a24a0aee5ce8b072e22eb4955491dc54142828cc23cdc64a28a42a2c4b946d92ea7528b51a685d6d68514e7988afe8e83)))))
(br 148
(k 6 11 0x27cf31e62aaa6a7db28f852c7e822a6a7d245b98f43d5a2c4474a47ce7446aa8a9496ad445c686554b5d2d5b8f911356bf2d0c3354619aa29d6dd994cb68a9529aaab5d86ab9c52adde73f)
(br 82
(k 7 12 0x5daacf302cf7955cb5767993418c8b5595979a24d8845afa5bb5e8257cc727f592225cca1b0eb3b114d22efa5348b2bf1b63d06aa46c83a2e4a75081a888da8e5d885619d46b8d7428d792aae8227ebb2a2f3a6984206a2ca8c6a4b4518a8b079ec7073fac8c52a27ba684fd766baae82a91e63cc892aa6e6a275888629d442a7ef3ac83ad44c5266d8a169a79)
(br 106
(k 8 13 0xa75541ce46a9e8e26eaa9135c525765c5360bb4da454663098a7e35cc68515b2b2d7a493f8fdd58a244e70919fc7ea34d28e2ab4f26d2209b4893d4e1479faa576ab1225b8ef22222c5f4f4642151e1b5225d05f48905561174f117434ccaaabe83a327322240a0c41d225d1ad4e1ce20d0d3f14e41d1c14d559f9dc29d03195193113fac873a9c53d7d4d409111bd174724e3b8834593f2e24111a9136d54409334fe221e65abb4d9d44d95123229d375f040d448b4dd1e62147a1a6e6628c5da6e7ef3)
(k 8 14 0x2be9fbcc5d8bb3088db9d2d3a8a1896d1eb251e9ebf35e4a46c5d5368a28442a2e2aab29e4f943292bf799aeb70b77989fc1d7615622d1be2a145dc968ec3073a4473c943dd16a22dc4d8eee7628ab2aaa115555a0c5498655aec3c89baa8279168a9f6c9450c7929171531425d470699290abf55c7c5664a45c0e828d123a68ab2dc26d6e245574d9995f60c539e4910d955d64539226cd367e51e5a0ab5ae7f5927e4cca7cfceb4d18646899adcbeaacea3ccc32faab44d04519365593f6c8ab1865b97d55cfeb2a4a5b75428ab11252d0ac3122428a7244559b2859f829d5691216828d0a79f93e1cc9fa8c9b18329e7f755b88b5f491085a0b5c60e7ed9559d6aa54d735254d29a15773a8ccc5f8be6385d6694745d0452ece0b73adc41d6b2aba3cb64b11)))))
(br 152
(br 95
(k 8 12 0x26ce74448113ad71474fd4613f359153aa0536f31e62047548888d1d3a0c645d7c20cc7474bb0c494ea40e2a28c8b1fd9a22a8f1068b3e88154965514acc54594ea30275968ef22db31127e45ca50a4951505573cd41b66a7519b1148aac96a2a455455c5e61ce27ee73bd8cb3a7f4741853d7c2be5354b5c35ebea3a0d16062a71175f025d9c8b3c8c747102494c6d728a8a85498c8a9e68ef34b86b1ec751759aa4b5124ea3c5446c2a8eb5173a7eab1752aa4a42aa522bd0ed1175f4b95f538514c285738b508ad9d0abd2c6a1a2c1865a594817392d1262275a389728a3ab3446eca8aa8a8522281a75e613b3525a752ca2d230d965aa2a1434a22b56b88dd94b4aea750eb350e73ad45152d52299)
(br 77
(k 8 13 0x6924eed15176b1ca193e79adc5a93a4887396f71206c74f84d5256cbb44fadcf34b12d52e2216b11af888d8e5227e3b9d5e61330ea81b8a7c358853a93f4ce22f35b83f97448a041358da44da2453e14ca09747121502755588322253a4410cea9f28e246222f84fcb4fe9394eab15622d3eb72364f8489d4ee1cc8522d6ef34cb3445522145064fde60d6913d850ad515081a3cb4ea1b4f35b8c53540eee7b1a0c1ddaa545ce9127ef34ca8c4fde65d8e72b6b89d4c74f8afdc4f3dd8b8d2d2757ee713)
(k 8 15 0x9f14b4fadc135536c74b89d9c5d85ea7daf2702dd474b5384faf6273f099abe5bb354b6ba262e227cf74b0b76b8d75ec9cef7307fa39534fc8b2f54e39d1e1169fb542a6eabd13e8f418970e73a96e5ea9c5da3c4fd7a55a0c16ea720e8e2ace75dd649f8e75c52249ce75dd2ca61151e7516a8f35ea9c27eb68f3b89f50c5b8e722aef29d7b751ae35cee22ad75bd643d9da6b96e5444bb64419dd7b4b3c85587b5b86caace2d7045aacb7888e74ca9c25dae2228b5396e530f34f853a7c4cb5d6e7766d3c2dc5fd75b8a9b670d596d7d3f26a7996e79a5848a9c4d54553a7ca789ac453eb726a2833352c88d3dae2448b045a46224ca7d4eab668e716eef25a40d2d4c96e53e461ce992ee7ea71224b91e2ec75264b753d0d4719)))
(br 148
(br 102
(k 7 12 0x8303798a7739d464d8bf2252ef328258d025466aaa8b514fb1cd62212340a235155435ad5321b64a2249b2873f1ce4fd4b54622449114ed3de69f1322641d6ae216ca41a093f0854dd5c26e4a1dd714d496936456a2993aa7cd74093f14e3cd369f35e22b7081418811ae2ba328312540a6d3e1168322250a7d4e29c2aa6c219166c8aa833f82ad042d5b259535a8c4426d3e13f075a9112666a8aa04eaab)
(br 165
(k 8 13 0x1431114fa743d97b633065ecfcacac630b83525659fe3461525a084fd0c276834f47ec62d4ad9434d8d5a78a1a6f22a118a5ad067f69111496aa1023ccd427c7d2f69f25d28684b7a7c971a29e551aa2ad54169d2af51f928796a8f41c54a2951f9283d94a5b9e5ab8d5483b8d7358aaa657f831e66b9ec5594a40a9c938f6a094e30cd535a265514326c6b2ff06a091f6b90c7394a6a9e56a246e730c3be22390f335d6ea71b26b9ec29e99b2a4b414ed4461aa29988f8bd2ae7ea7157c7d55061115faacc3186d55d829499356ff51505ae0a3ade5c3a94a8926c27e755bc653f2d)
(k 8 14 0x1aaa12b74128250ad42ad76d920e3557679d4416ba8d3d7727151938b7a1c5447c83cfc3bd55062af435d85067f0717183d0d3f2d0b1a8551a1a4e545499682d6aed90b5b48bb968f316b4d35702a12b66cc442acc33557679d467e1ab4349c508b76c8f3a8cfc2b7119fcb4f35915b93b2e5c5512aaafa5b412e2a08bda8ccd1225cb705328d6ea12c7514d427d7b4149c5bcce9e2dd35504546ab274cc65d5fa1cb537132c635d27458d92d67e2ee5a1772db893f27f2d888468ead91e6554392ab6d20a74b50b73e91a5487530caac44e71cea74e8c32656a8a9449283a94b2d454f25489939cc35aa04295522d69a2f533928e7555352946b935d6ad479c553261a885ad444e916266922157b15143afa7e2ad766bcb682bf)))
(br 140
(br 150
(k 6 9 0xab9b33526a6ad2cb195f2edaa26451b54388a36aaec3666a9fb8a042cb4b565ab51029d9a28d6e61a7cbba59632c6add667f11)
(k 8 13 0x2b2a6c44156b5ac8b54469a912823569a1cea355aec5a8a32fd766043669aa4c46c616a53e2a5bd3f0e741a974fa2afc8aa8aa311554532cda093f14e9f09fa5dc687231766b9571b5152d4ea2ec5d2c6a35594f2a4b5798d72b2f3102ac89fa7c8d2049fd66eb8148861a74175b1cfd46a5b64b1b36221573a8e258d33150b197552468d73cd3345a09591752ae9ecd055b65462ad9b5728650d9b1b149446ce58c793a879276d26682de2213eb730cabbad3c5b957576cd2ee3352a213a20477ba8c35ad462215679ae3752641b25d559329129f119a89913a5ad4545a08d9222366e3495140b76cdc4f3ba85bdd692791b248a22a0876a64c32dd7e4d4f29d13a1776cc46ea505115a9ab51a58752644d6229f0b54f8912c7119a93fa0aad9b33))
(br 136
(br 150
(k 8 13 0x14689146a70bd51c1c6a899adcf210245b5546204ab2dd9a9b32e638b7146bd3c8e717b3302f93f1626ea6a3b3822d6e5eddd5992afc26d6e0b74d9e499a589fbbc8913f52daa9b518bd1124dadc52eae5eb1e26364571565ea8f5f0892b8ab51ebe54532111325e956415fd542a245a4a29ecebf5e8a35642ad1659d7abf2f9571124d8bd5fcfc0ea53946bf5e9e4a5a8e9f97eaa225850ab4dd6d130a3af54707b1a0c2dd5fb3aa624f132fe6a14ab73342f5320833caf54a55afe8e25cb7156bf2d4cda0b5c20d7a20c99aad9a56c790f21e6977105e91eb641a9617b5b9fd8d462977119a5aa6426a55544f2bd3b85d22653c9441d46368e73c9d42f4f2a54484c957b8c4c266b73cb641e6b6364a59564cd6e75b883a9e451cea7f2aec6cd4da7c3f8bf146d53a851b54c3b890708142afd56bb)
(br 102
(k 7 11 0x55cccaf96e22d560eaab102227653aade663cd47157b38f3a7d944f956b59fd44a5aa23cd3e4cc1d53e4cb5cb9947472a23a83bd2d3af35b89f963bcae2812e6a5ae2910fe594913a8916ce643f81aa45b246ceb8103a917731034b2f8f35c6fa26ec75155cd44cd254884cde6b708d8ba9153840cfc8b1231b3aaaf020ab9196799d9479957250995b87555cd6a341)
(br 168
(br 78
(k 6 10 0x26c838a5a48b76c93fac9e49fa6a1d56e47c47d3d0761a8c26cb763c4c1868b13277244c1abe31323a0a6a75aa84c9865ba2cc7a383ba357616e9f9672968fd3e6a999dde6bf)
(k 8 13 0xa323eb289f2ad4757c2ad1f458f249d1f519d6ab3f13e558f225e4b3313e27d1a1364f8a355a0d332a8550aa7517e89a34a39e6eb350bf2eb4f47e7e2275f17a51a9747938a38f38fa473f0ab2f57e89ccc1e74f9fa6649d33c6d9429e2ad7f3f9192351e4f553a9535cc5e58d297032ad0444ee628f67a5cce4a52c2ab4f9fa8daa09f3c9742ad13458f28d1462ad7e2ad3655692838ab35499af74a52cbf26713be9132267d14f28e4a89e96e25514fbe93353c31d87a3c9d13b9879a8f2549e97759aa446b94ea993e30d8e53c3a94e21c951ba094d56cab1ae52e8eaac9d1b9a8527062fd13488ab53c9c264a0a8c7aad9571f29e89a8e52eab239f86394e791e65dd321e68f1dd86bf1324fc4e66b5))
(k 7 11 0xbf1e4244f349ece3cd2718e75a6cfc59c48b0d7e31c75a6ccc29655488bb52c3c92253d9c9a2acea30d3b3509d60cab9985d6a63ba973317ea7a662ae3e23f7511f24f85aca142aceab5cc8acdfd63163bac7c4e8ab42d57033fa697352c9fe24bea9771133a7893df546898ab15b4d97f4758d71a5e6493a664ce9aa9841d9eaa2dcbd8993f49d4609daaac7252ab27a5e066ad9))))
(br 168
(k 8 12 0x5ac8c899a12d6462ac55c9f13452b21c53e50cea23c1d502bf55c94081c2ad45fd164e9185dd7f3350c5f8bfb3ab345929752e22284540d151b4d09b1ae9f2dcc33a91b2369b09f91d3c5193e5d08351a26c495b236ade14469232d4eb4fba9c6e253c9b09bba9d420d0220ceaa30be2e85d2447592afd5613a5593e7513659d7e8d041d9d5bc18ada8eae810b9aceab0eac35fa469b3507545859e6b4d495222248b08da6a4a830a3dd4b3d366a92a45524952e14d494f6911225c4f29f1279aa4aa924a97a59352dc48a5e261253c902830b3d366a51e4a91040a0c915f9dc91a4e0e28355c3893e3ae248fa8f759a9654d54792d3d46bd)
(k 7 10 0x604a2879122bf9fc8c2ab819fa8b2728a514a2d3491938a1a8aa192bb435d83536c624a9f30c1d53e61e0caa8d745aac2aa8d1d53b4d488a2c7d5b181a5d3c53e9696e7491d36e33505d55a9a0bf559754db8845aad5f53428e477124e5b94649696a17689707751d468307f1ed561e53fa5935247912477151a457b49)))))))
(br 84
(br 148
(br 159
(br 121
(k 5 7 0x53c21ea2b516acd2ba50853d075751b142ad7d15751738a4b07515050e224a49ad6ebf)
(k 8 14 0x21c4399a10ea16aa9c14e8750956b51234590e4694a2053521d56bf29698a861dc87296a7348a7ad844a1d562c3814c5b2bd16a4158b2472716582e0482a9453cc57a50ce363855b1c4c696829316caf6c69f146999de8f921292b0a421f57a1f45555886fa14aef30691a674fa89070fa98af4ab508585035d484caab22106f52cee53adc5b97a0f73a2bb4b4170e55a84c08d5ac84eabaa52d4b24c41c5ab591ed46fe1312ed0c828fa16b4f586b25fa04428b5594fa98af4c38bf558530835e926aba896ea516e071aea96a2d5c694311a5294b5e88d8c8bf17e8731d577d11a5e956a1b1aec8f8a6ab343525b26259a56483b0657e874990949a08bd119414d5ac8bdb58bd416de17f4b31289b2d0c83965a186ac64abc1d26a25642ad3331753bfafcac99a5bd65a8d0e631d))
(br 144
(k 6 10 0x6398ae747c8eaf42aa9f4757a3ce3e2f57da089f35cbf314b709fa7d044760e5bd0f568b08ed0f1217b61aa9491c5596a94f17aa0c7c2eac26ad254b51)
(br 153
(k 7 12 0x1310bb27e0e41c1ed7a795f8abc94a1898abbcca7aaeab66d8c838a5aaad26054298833556d727cf3d58abbcc66aaec69d04fd3d7a41d8e31c9f1df5f0d50b0af702a4b5cf34fa58af84fd7ec227e9ebd12eb7898a511d24b3155b648e95f53daebd5f8b705bd845ad3eae9323a26c49d024ca0d56d92859b51)
(k 8 15 0x4c4b2ac24c71accb3417d5fdfe62a48cd20c6397a9fa184be1c5f94ef31cebb0f2be99ad71ae31e8c5d8989e4d95ea7e9e2863f630a4b5efeaa8f30d75edad611766357aceac26a90417b554b83eaf54e2f5ae830b76c9ce29482a6b315ea646bb3a5197735eff49a78973bc47576c739c14a835da3b411765fdae73d263e073af4525c6c7bfa7c89c746c8a52d4d55eb5ebf51089d5c9316e6697eab6b93118d7b19a62d5de619b571ec93126abb1d3e2aeb1a048fa94a7a3f5129e8fd75769d2a2545ae17a6690552d46aa1234ed745d86ad86962baa55fd46925854f1562fe9252cbf5eb5c5862635ea617f232b353a7aee6327))))
(br 140
(br 93
(k 8 13 0x2b29acfc9327cb713fac871a09211565bccc20d4e83951a1926255355596f3f28bb490933a889fa6698d44a24c44c67f21acb5450cf229f232d21554743a295729a90d05310d951ad335a586ac14546fe5f9549d0d5829e67999905292a8c7448d34baac33510a2c242b9d56bf1612150e76b14524b3a97518e853c854baca62d59fa0405fd8c9d40d166a24223b61356a2511512fcaa4e8f2819985368b512446aa9a9aa3bb920a90923591438288f51882b9d7e0ab596aa067e5148fd34999059f818ca240a768a90a16828d)
(br 91
(k 6 9 0x264c73cc4cece29eae48c49ccca7266bf2ce53d0e7f1d0a6b1644921a094e93a789348c3c93566cceaed7)
(k 8 13 0xed26290b5499a8255daa970299073f8e9457989fc749fbb41e51bb395f45bcd264c4911319fc7448bb423e8a55e6603e43d9e62f34c88127eb2cc5216aa9c48a3a79a8c8f93f4cc9fda5517693527eef26a9b559414d49a8a8a4e62d510e3e912ab6b9354cc739e4525359fa45412d3312867684dc149fa555612dab518e92126a9313f90a1450d36e709fda536ab4fb1c505da505024d445a0522102989222154da0cfe3a59de61ae5463ad928290c7c2a31d9f8f3204919ab9d1a544918a798862cc442c8d220c598cfe3ae715f20673d3e6223f679abcd324c535282872621fe6a46c89639054d50e9128298898a833f41c874187f225231d26a43bcc468d947e6a5a48d42b5d56bf23a5453221d3e4d5e621c4cb35564d53114310f1f9fa6698d45aab5)))
(br 144
(br 159
(br 94
(k 8 13 0x23ebf0fa524962b6a595526a711671c8c4c54f3314aa48ab28aa729a51dca835520e6a90e0aee341d4663842df54118b4d5f83eaaca8a92dc94541aaa44a69518294a15182923a2b8c82a8aa7a38a694d1cee541aaa7c20e44a1c8fa4cbe539133b8bab1aa3a04a3e24a6d050610e44d265f12352e26770baa8a812f96141d0e83218a5d34ed3caec5051f3b8519ad7ef31432aaa2c4d12346a31175314b43838a1a2c226aa5569698a1479aaaa4d357f1d)
(k 8 15 0x2471d29a42d049123e2c2a6d4449086850ed278ae318dea312241a2dce8d29a282799237d24f4942aac8e947a08a4d848544a94538ab6688706b438d922556855357e06ba4afde64fadc0c343a4830a4649d2423b51dc889aca835524671d1d22266a192371d253ec714e3b44394940b54a5489433647797e354a5a1d263ac5126534739760a2d2e70a4995034b6a85b91b0508d54dce5645ba0696d52621bcd9a1a9a79ecca635443926c5292a57685d3544187d20f1aa5558c1d5453dce8fd048ea9aaa9898291f59d6ba098531a28bfacf5954c2a6ab6a8a8b64256d7498283920aa6a078a6508328a9b738bea9eaadd47396ea7dac6354dbeaab676c89b156ef12a55c1d4fa4e0c5291fa68872954b42913638813b4a562d048623e6529ca494fc18871f54eed20a42942296928fa54f2bb))
(br 141
(k 7 11 0x14e654a55e969488a5116bd246aa2df471b35f8ed0c5a5422acaa9aeb76c8ab2dc31d0aa6a9462b56922ac8d24c8e91d1e9613148942995476eb690529868e2eb47a7d257b3329e79853d7c48e9ad75e85e89562d7e3b3111247d5611285535ce39c6ba958a234a51cf47156d72931d6394f5b95514aaa9544757d55512852d65cd6bc4d157b41)
(br 69
(k 8 13 0x38cd720c9f1c6a3246a714e29d066b8a71ed3e5364b4529a29d4fa38a791d0c2ac9f508851e54e09691de420d1d20a92ead4e611564fb64d229c29ef292a8a4d10615505495455398503310898e8a341afa1da8311241aac41a7c5563aa7d594f2ab1d1064755f49d16a3410a5aca8241883538bd0bda0eac51e62a0a86102bdc3a9e3a29331282ed28253d4ebd6bb142163a23aa3a35ce48c4b097a1a466324755102a0a0a21e4a50ca6d06aa9124e49d0210aa0d0d53a38b9a874749e471d1132985334829a27533194743b5d7a39d5508daaa44a68d92250b1d07694ea6d755afc225314989f0d9a6b5cae27ca2a62d7ba891a7cd7a486c85edfe8347053af68f432e6a2c9e3ab7)
(br 60
(k 8 12 0x2928f9eca7106585550d271ea4fa1f469caa3abd29251c76d664b4306ab14bf819550aade63b695e8b70b7769a424ea7bb4d22f45eb5c9f1a4a3950bf2f50253d7934e06933308ea92a7af6f2051ee691b5e9abd62cc45f9536284f9f4635554d5e8a398b4d18b5948e863149f2dc28f25bc8a6c758abd98e1c53989474a55e86268ebd0b65ea955917b23a182f4431d0bda6b1a10a944997a207832f54a5117a52a06661433894d92af66351)
(br 168
(k 8 14 0x76a5420b25409daab1b247d5673a34a08f61947b584a4c9512a514a26dce506aa28eef0a0de6676750c89a86e70d598a4f498e8ed0e2d56b87694b7f49c35a353ec711250913555b2112bf0ee3da9dce1af831aaa7a4adca38539c6b0d54a50714193e6bd164e5f54d189bcdd425c9312d4fb59cf050e2a6d16622d6d55541dd26a599989554626d6a6d1682bd125aa8498e9e627d6e4c4bea93275d8476a61eeb2ab10339cd98e93e50d77052067393363d7f5e24f451de6badc28666c7c18d723ebb2fa29525448b3c0d1abf11d2e8890bb38ee54a534a2c951ac7a0882d54a3d0c82ea4106932a88912821ce283a1a945f8aa94b7344cbf99a821764fac25fd7f47a1c7438871ba8a16aa4b310ee47ca3e454351947a997946844afd1f23e54e8f9150ca0a4a8dc384195465414b0a0a5d69a8d93d157a43)
(k 7 12 0x1311ec9111210b1d3cdda8d1ae7391d329553cc6cc74f648aac565496a8a4b56f239d1223b432933376b1c29c29dce916a852662d56bb14225ce1aeed16b76a269235db2b71064f8b0e569235c14f2328c832f96e20dc7479394753c4d102488409234d6bb1451e9a8eb6662554a9a3aaade418a91ca96b98d2666bd))))))
(br 152
(k 8 11 0x62d345f832afd5651091a6847afd57590915f96929a92d4d5613f45afd6e69091a8f4d2441fa871d5f82152223dae13346d3fb2a163abf5589f11644c8b24ceed75ba64246ea2e85d636914289a91713106a30bb475461176589a1462845c4ca33891b22c2a94545a8d0ba12889fa7c738839f92e20c634fd16bf1ae718ee4fe961ce9fa457e8712f13348a39468335ca39466b99448d168da145f9c6938d78dd34b1a8f350ee48c2dece3f2eb435fc7532bd)
(br 168
(br 94
(k 8 12 0x6b99410c7b22d7f1d035cca99a2a3449c25c963a2d525a2a2412e7b5968a3b4a309297d7f45a3889a9a92d14a2a247d5d9352667d515ae5fdc123ebf87d3dde4514b54153292d240939addf525dc8dbc89928725a4dcc0fab52263583f1ed7e6592a263a8126a0aa8314710507350651465541c168a23e7752c9aa67134163a474993e9c42eb13419a55d57e06ba8f759aa043b8964a26b7517e991470f50325828a78a335cee155b0a9a775fcd4aa91)
(k 8 12 0x718e8719aa641ec7d475025151d28e6ba3a81468a2a34810654c825994554688d0ca9940c749fa4e23aaaa1e6a917388d05932c744d4ca37b5c1ec739963a0c7830990e66a656ba04103250e89924f2524e53432de51b35288469ec6faaa4556bf11e4d9231072ec154d4987741c8707791c151a08da6c7c47d4343943a6c8c46a9e8fc9dce10e8f01fa44cabf17e928bf93bb42246540a870517e6b94d93a3e8d0938f65541492ea5122248d093a064a655fc7556bb0870f6bf8e84fd1227e7743c4d76093a2a3419532710659a935c1913aba05aeb7))
(k 8 12 0x21af45e9f49f1455e94b9ab5c20aa2c8e7ebb2864593550e364167f1d17a48c5eb5d322fd25535351f4769759ad1503611024c9354141766a81265562658a1033f5d899dd48b08514d0221dae214fe18c8955c6c42905408a6c7f2248d27b0cfd7a911279fa0aa10abcfe3a9a86bafc9faed5635d6e27ea2a9b274942adae48ec7350bb58c4cd566a71b093549cc52969392755afc5fa2c644a6a4f6120a42b22b0aad7e10276935475565f23f675dcfd2220b232d6b0a92a693b2716e76c954359))))))
(br 80
(br 108
(k 8 13 0x26d33294f9dab52424ca0a0794d8da77d65313aadcb3a7e10f293b89fa1d5621c9924e43aac91a422665a99959484da28d2a75aa8751168313247edb4d20e10eb541bb68e21c71a9a9908525a996690f2913f82adc4390649d1eab4f88d24f050ba3a907458eea348b0c3890a2425c66271214a8836e56b3253a92123c93c1c40890a6c8f4fd0e9a0cf6709533cfc8f55921246939594a8a2d46434d46861cfca8c944cc41cfd8727125498aca4699d156f132aa28a26d07aca171a99883918aca049f92d0e0a10729a868d2860e74383a7ca58abd2c8d14b3fa674f8987524a3ea055510b714dadc3e88120814d02775193f20f4382b0ca185ba0521a7aae52bb)
(br 144
(br 148
(k 7 10 0xa8a5a3cb1c2165ac30a7a0e973094d294f2bd077ad88b558972243e946795ea0c13f3bc7d86f302873383aad8e12d42dc457e5b5561838d84498fe8a9511c6c6d860a456e2534a525a88a9a7daa9e57a9f2863f943b88a529e639e6a214136907208b6c7c415cea5d0f66530ef528da0de33b1d0aab9f88350c83a971f18a204ab52cfe5abb)
(br 164
(k 8 15 0x9271916792444ce0e4fdc6c722a2eead8d52969ea72dd8a244a310a48d348711219d4a2267eab6189b0d2acc45051124d94ea50e71133f5588929d4a911c653a7d8e156618fe4b91f38d8e61098a4d8e7901fd166930887204e327ea33ca0c112a741ce33ca7cb99335de0e5358d719418fa457b470a893f07222895584da7cd55b91135488d451528250525828ab88a25862a28aa2279222895ed542cea3d848923c554a544c7d8613f730ee1747944a9c44c7d7af30c54552a17b4f769450a5838f38d145a7bb45e885a6b167e3b4a2c1459e8e19ca79e54e8faf6a221452d065abb)
(br 172
(k 8 14 0x126d509383aac1bd4710dc6214ea0ee7524d4a27e7551b0cb722a1dc3aaa3079f848c1d8ebb0a7a9473892a454a8b4b53fa38829b4a6a152d5db1427e7545556122751da3aa95865b9a4106a50a56692548d44aa852d568a5568612355122a5a3a2c79aaa2163e5554b88cfc8894b2d61841d5f42c44558ab83853d1c88d56bea56389f86724a9152d1c82a5abb62a24096a954e5bd1c3aa0abb6284168eb707510e3ae34859f88796a958e79)
(k 8 13 0x286bd153a28c32f6877105ed16a254e5a282532ac51682a8ac39b9faecaf91f57e862c2a8a94859fbcc63866a045d95f4299aa5a08c5768a514a41977450a5a89e57b471476a88b8a95645423a5d861d58e14a26d073aa2aab07552b0c27dda3571a50c83a2e2abd4899a624850bedfd4b252e22168e62bb4674ba9292548af44b54a18e752baa54887514aab156c342c45121d46a885a6b142de222ddaac70b8b169a496a22e355092d44aacfd22b6e947a294629c56127e47d4b112aad5c69253562a27f11147caaab7196af4f369))))
(br 102
(k 5 8 0x20eab20e719464a49352b0cac84b7436930849a66a20a7a595b9f9869f3ce52b5)
(br 150
(k 7 11 0x51d33081a3883a1c4da8d06b528e28e9348c4fd335d89b4fc4c4a4dae35b883a5556c727e3b93f51d4b4493f51d591329528e0e51c94d2dc6c32c65867ecc9472543aa8ed209f55696a59488341ca320e99226206a5b4a24adca56abd)
(k 8 13 0x4c498883949dc811299f92549d3125498a8ece4c494d8c98a533fa5af48f93f49d5923f4b4391b2752a0e34b4fcf351b0c49e3e4a88fcfeb24a4c34fc81907499e4488b73aa769652d3f1ab3389b1c1c74703aa636989aed6e20e95558aa89192a1c48d274a6aa2464aa32b22ec34a4692956189344c9192927c9fd5626b714b94883cfed22b23918d9f93f3208fd664698a1ca3a08a49128752ca788744d6522c3131ac881a494944a52d55ad745198e5d82f5aa30d4ba54492724e92893d571a266956398d5557361d9c30e4e53d0799d2e922ec49512c3ac848ab3252542b3254683ca66b72aceac74e894d54a4a538d24e31e968705363c4c9fa666a8b3a2691cfc5551f9fa67694496727f4ba482fa79a7d2d13949f4227279f94b44e6624e92d2d1344893a674ba4a44a7a8253cada4656d4f93a3f859fd656b51)))))
(br 108
(br 94
(br 79
(br 68
(k 6 10 0x515c43c8e335c7d24f458291d08b82d14e247428c95235107d4fc96a56ce4fd2da5c4428f4f2591a1074728a5d2aa5b65b110ae9383851e4743296a3cb448d173f71879088ae23f3cccca8cb5af21)
(br 65
(k 8 12 0x132a3095d08f2254d21dd271cce34cd9c948d24c94f1dc51dde5728ee33cd2c22c821a4939464a8770ae472525542904f3210730752aa148d5190738d2a08b2bc1c24b314d696e3071a56da24a7738e622114f9094b7793328e4595e0e26b4b2634771904f241c1e696e303cb8e96254e31cece414cc44265274969e51c777183b9c6791c6a398839d9c2654641c5726ae33cd2e2207241ce33e9e6425110751851ad65a20e870aea304b20f115a8778af0738cfe7d09e828571d546852a82d697312da4d63a58439d3e636707d14b5a9069e0aa26ad4ef5104a60e7d5a87323a5742c944d69641e7e10b115a591057989668ee33c8e339cd728e287211dc1d1671)
(k 8 13 0x28b054841ae46245274b2525ce4249d231274b0c64725c4a60a0e67922e434f2083cc8488a4251244ee24b6710455e967777845a4a91087b39332c2b8cb6971104b4feadd24a2126d756c82104d21e4d7046a86a330e8e4738c860e414872625ba7e41521a38a296796d1ebe470a225305494f24884fd2d90c1c3b16e43a0e6b058b70c74703cdd66296c448f4b01fcd6b72ae770f287a59754fca1afea7d1e4323719f424c732a9310e7333c84c4f3510e6490aa4c4f34f2095159c1d55198891d46c2417792d2461cd23b9d4449d5c26691d44e74f24612457a5bbcee2661d44996c442a8ce25cd21d4f32183855c843c9572d2ae24c87a3c8dc695)))
(br 85
(br 68
(k 6 9 0x9fd54a5cb4889332232db69650e305a293f52c38c14bf8e84feaa951d43ac9523510a297416b518ec95020a2b89749348d244fe8a106aa3a91f5d888cb5ae35ce32ab11126aa93fa4a163b21)
(br 74
(k 7 12 0x39c50e62bb12d545de4863e5328e738a397c5dd9cce5350e0e26313138aec4cd2748927a287398905ae4b448d444445d996cf3177d842b9ce08d90d843088f313381c6a233aec20d55ae5e54935c4fe6a516a29094da497e3e12f3177d3c4446617c7551848e8b214c4908a198e637108298c44694589fa142169288d5522bf1111351a4ce632a21274299e433fa382e3211171133986aa48caac9d22e3)
(k 8 13 0x474d70613a88895475206673f8d745a346b9ce1cf4f11d9acfc9aa4a53e23bd0e8a8a924d39d3f289614954927f11aaa4424b1d0c6d74586ba2d0a5147510a88c7431a5242b5d1a650672d40ef59e876125a2ab8d0ea31ae39cbe1542e8cb210ab0533a2d021633f9546b92935e0a931292a85d348e28b428811c42c30528d0238d4421cbf2c893b8c388c2870fe42902bf8ec4488945408853488738c851a05520d84e30ae2865538d0ea3143b0925a79c655433a1693050213bc5d3d893cd42ec94ce494aac142e9546b93f33a16920bae728e9acfe620b3c766a4d4fc1566a1867f5588afd2283)))
(br 81
(br 65
(k 8 12 0x1f44b8ee812867309f88e553b85532877398fc839ce39c7e51c38e8f072f8fe0810fd0c94a5b5f0813cc0d2e4b12708f472f8ee1dcca0309552d7393c30a5c0b25149a3f2a9dd027b071a888ecfc77d1e2225a9fc44a2a3e516c64fe2247652813b87724f6703f58d033f2dea5a7eb3865a3bbc3bc73298b39df6351ccb43b08a3c84a3c444a5272a9272232db3a4a4b529484ea818389496798a6a2ce8196d2c554ef272a2aa9454b5de47d3181d1dc68726251c7f29eaba8f7ba8a5a26375514989548fa621031d55547a19e60623e89d5c4d4f22ed57c7d2cee4a45866b132ca94d0c1c76b40a6a88c749a95749d0788d54535c7479f89fa871d20f550f247ed62434da1d1d1657)
(k 8 15 0x1310aab893194d2d232349f91aa58778f8410413bc8c21eeb4b898438eee70a6a1d2e0e7d12d839072e241e234b48cbe1ce5344cee95083d2ca639c32c8cee2a25525425b119f951a19f6aa1275f8bfa8db4928e32aabf968e353642102bfa89f415d7e2fdc731a39d441e4210b4b9891112751d0e2dd47258a3a1ebe0a61fc868724c4fd6e4392c75a5b8cb893f8881df0ea2cfe43073e82aa859fc440ab4b4fd0b31015c8d22eab3f17946cd622171a5a16622ea8d216427913f4d62228e4b98a6414d033c88b619112a92711a4b358ee1ac753ea057f1d075155272566a1798fdd55517f359f92725c771759a87791a4e950ee3a89fa6ae749cd649dc64d5252bafea2091afe2b3549c40aa22fc9591a4f3fa489553c772960f62ba56c31328e3eb8c3d8a5a869f9ac5a475472bafe6291))
(k 8 14 0xa5c4d233c8fe246a59dc7f215264c4899fcaba0b23398bf45b5c3883e86b05194228ca719c6a22aa850cb3588832dd4b2aea8598c742093359c44627578e88ba3a5c989114c6ce0f2631334c4f24124e3b845134f24ba884d6221066126a6b98d9c339452971d3293588a635143844531b3877262a299ea2a5a0c328ee065a3afcce4453110233a3ea1d4506876191348c40c74871230f31d899cc935b81f6220cb67988a2a654d13331446a28307d88a620e699a8b0c4b6ce1c44925a7d888b8d9e620ce2f2a499115a042a9c4ee0e27743dcc445261dcf74fa8aed2a0896bc4c4a64a1f62298afc3da544c68a29f11263630fb5199943263454388acc488ccd2a67147a8a6252ca9d1d3188cb52eb5))))
(br 91
(br 76
(k 8 18 0x96d644d59b510773e93520c442ad02225164fc9fa05c622d3624dde13640cb42048b5fc44409365552377d4426cda2fc9b45cc4eb471364cce61bc98d2c8892798cccabc8c99a5a9381166a99d44e24cd358894f98838a235753e467306f0433cd2e669b1139987fa58651333cd5e46933b83eca443a663366b110d65247324cee1cc934dcc4da22644ea34516b24f13b2951a5cd4a883cd4623332962d2a5d466729408a3cb516d708bab9354a4e25cc073abcd476ccee6719dc9a9368b13650f1230cd7328636ca650fe6bc141cdaeb5b689b0f245b5eae81a893f1135b4769dea3332aa379555b4a8a96655f95355c6bdb4a9aa37355438d2d3735888a5a676706d99d1ca18772ce8bb4a973f98c74718ef44835a05314cc999cd361274d9cc414ee0829dce75735c8dae9f)
(br 78
(k 7 12 0x2cc44459367112d46499ca41a51b61048d26753b917513894f49c53e4a29f759a9d43ba9eed9880af5982c9d3309b5b4a5d5e672913310f652e34bab8939aca9a6c773dcd502d70bf9f89fb8c7b409115b49b4594d22246a1dde1268b1339aa05ae0da40db46508b3883d9b6629b05745957409f4eb470931e4e21ec9320a73408e320a49b5cfa415129f)
(k 8 13 0x8d22d12476621cc934cc55e3a449d452cf2968c6d0d4f9faed02079909211c4eb1d28e20a3ac863a892424747145a354610279157a1a2c54d0245d1d2ec509b9a8968f335ac94f9489b27c4f87727c26e3a45389d6a227c1e6968da7f1d12e2084fd367727ce25344ba9a55c944392e719a9512a34f10b3f949d4215364f84390aa6a6ceeed98844a8c5d88234a6c2a699b5c4a4493c90ebb4d9b444d768e8519d43b4d7289e4694d9dc6b8399e5369f888949de4468e127a8a7e892fe3aa30ea338bfa3a5c1ccf2252cd3ea7d02b5)))
(br 85
(br 93
(k 6 8 0x24e8f09328649c6502071a8a041d4e21c46540c651e2051144a1c2a34f6b91e44429f35ac94fa2d450295)
(br 95
(k 8 12 0x4d45e5359fd64a9a0a3f9113ad448c9198e9259a9b41ec811b49a444ca50c73975153fa2c6b8216ca811d68e051d1cb3119aa541d52a1d49136931061409315c5168311194876a8747989d491738a354c5463a37938810ca4a84ac453685102369fc34875444fe07e5f46a2c3a8ca0ca8d4588d27f2736a44ce2042cf333389893e36850da910c68b6ba644084a535b6a05ce16db4a050e0ea4d6db11aa81652b110ea4d67f310693362226b3f98994458752c9121d4999892d5953505f339512c835036da38c0a53311334a6da816b85c66ae735c99a4a565515c4d79a925125238e74fd1636cd77a1d1113aa4a194b8b9ca3cfe6a5112a29a8fcfc469323acd5164954936d55229d)
(k 7 11 0x2a3351235569ed70ea4c4144f7111bc49e6224e22674ca6c8883693f113a888a5488a7d3227f35087264e3594452940a0c4b52e439213a9222d49944871d549123a2fa263e21c33495aac9c9a93fb692229e57c78912da48d56e74728e117472b98155444a333f43c7c90a7e5fc9fe1c465619fd9d0e56521a3d0d061029506d3a8814188ed9e86870ba4aa651ec3)))
(br 97
(br 81
(k 7 12 0xa192f472865c49fe2ecf1d0de9392e4fcee9115b96862c74254ee9f2442553eb189f0fd7cc5afe7e4b68e0972fd03294b6870703bcfc8b8e8379d52209f889443794f50d3e41d438ea048385fd464e755a8511d498a4e49cea914ea3c2d499279514868e0ed1d4ee252592a223e7e4f111c1a526540ad4c513f888652ab6da8a663a28e955d92728e314993b88f43cfd231f)
(k 8 12 0x1324f89f3b82291555427c74ee831024a4fa9f143338771029f96a5d9a083a8f6d40a0c33a2241c67b8a8a1028898cee28a36c751e9911d51e62888770cf1d11531d1d02975f86d2da5368e811113688f98d1d25a30a234740a5c3288fa0e7711bb3aa28f0815f8bf4799e3a11459cc69fd1c2788a544cb1d25a41e367741a642a288c9ccd83a7d0e092ed2c6aa9475549247c4454535408a3a331f8898c22261189314d431c4636990e248d2d10e4cd450209f0788a7c438630ee20d1e8740aed2ab5))
(k 8 14 0x1112047513f45a44378ae1dc811586f4d8813e8651dc82a8a81151408ee3d8e95112da3c448ea8f313a93f49c8b1dd229911d4d83689f99d331d43947107a884c9dd365fc75464a4ad8ea4c439c45329b4fad4b48ce3b875a78671434a50285439291679fc851a24c9f09b4993e7510e26a874a94b4fa056abb08114793a46411027d28f310aac9ea251e62750650ea9aa06a24fe224d6631d4c91d2ce476221aed492458d068e9af67096209d427563b38ac1d4f21b495b1a6e620f3310653c8567707ba284127e4b21e3a81a8a656a20e952869b087479111c5369f09b146752cf4da788789a4d76ed)))))
(br 76
(br 140
(br 90
(k 8 14 0xbf2a298b54ab22247827a560e4b9072fc8addcee3344799a611075752d8892449911a6d450ec326252e6626c79296876a9561de1cc3ca6cef335bb5c3c89aa634b4cc9a90398cfed24453126659d319fda43a959769e6ea20655d8c66acf3fa29335249f85267e8148d8648d571f05fa93239f8b3afe671104da1c956399a2668fd9d0761a4ea31d0f21ac88aa2ab66871a6c8f6388144498a236925a88d45869f12d4d479aca3a59cb7388c3135a7afe2217e5b24c9fa88a2aba49167a29844fd4682f31590ee47a1d8e0933ba0c4467e47a0e3b9ac2060e4b91e1ac9a87e1d3bafc8e8a8cfd4391911988b198a4eda5159aa1d860c69b55888afc5fcd5e691)
(k 8 13 0x489458e91d2b8914e89d475da7983ba1c96a5c668974f9230761a8c1e63a1dced2448fa0621c913b91f35946f34e98e4d523079d151530d0439d1d9f8e73ce9e638a7a151d4acc43c8969af314750a4ea0448dce24d9a26af38aa458aa70d729d3a4a89aa4651a75860fae707636bcc45b5c828ea915f849b5c950764f8854887b1cc564a4fea72224a4fe244d749a6c539594d571489ae5a4828ea9123e37a4688d463abf12a26a88c1d06c366aac39d2d9893124896cc6d24b4f24b45451139a9c889113c895456a371098a6b11a78a8ccd23abb5c246a1d44b3c467e544545af1113f779336b9c6af1d668770eebf186335de111919cd4e9f01dccd1e6e69317e3cd269e25a6b24c4fc8c5059b33abb5d3ab7))
(br 102
(br 91
(k 7 11 0x498ea770ee9493e7d25224c7da78499346f3bb5c4f8eea703b558fa28c429fcd627e6b28cee28c8ea9c519d52a1474fcd64a9147945afc55e2613f336b9131cc871e66ba144a6e335ad9314748ea6365226aed452a1cca353899819eb6ab9f8eef315189c743bb5d261130ee93338d64d12679a3a408931cc3ceb791088badb535988e25b06d5592a53e8e14f672af138e97cea9b)
(k 8 13 0x98cfc9f94b418e891a0ca70ea1d5161d52aa3a38753167f0fe7b0ce3fa6ca5935a886b9fa5aa379afc3591d27d2a27c9312d5468e54482389d5361ac24d074f129ad820a7cea49a6de6b520e2621d65b4701896cea931cca0a8ed741d360f6c722c51c9b1ed8e26d02a514e4fd8e2828131c6e1228122e0e75116cb8a393481a6d8e8508b3a92d544c2955f883a0c318b61ccce379269b5aaac8393e58d0a0ae1fe52775296a27c71a1418d0aa33e896984b6ac647d078e8e34fd452a0879fa9ef3165a587fa8c74358a5b6a821fd2a45d1d7ec3))
(br 90
(k 8 14 0x1330ee3c9bca389fabc8c4ccde9b0779390e2262673112ab09bac86b9dc339ae8926d0e26c4dade2618423b5133a4c8ea252ac7049ed2a8a263a0c69b3a87b26d221ec48e8e0d7778ecfca494752a3b330f2c689fe374aaecc5da4b4ba8872d848a3cb3a1cd63d825e67671587b25296d649ac74c681112957988123a919dc0ca674aa6c1dcea49d3f8ea8d6ebf1465f89f28c51a4e9aea4922fd6e26b1d12e5198449d035fa624d24c98bb4aa89fd05558ea26ce2fc8904cd353b97e4db3a443b92731ba8a3cc65a49d3324c20d5baaa248f8bccce264997e4fdb52e35527f7544c744fa9e0831f9357e91a8af48391e518815f8771470720620cd2bf3588f2b220e3ba1c3ba56ce8349821d7e47bccac892a8a0ca4aaad296eba8bf0ef41e7e3f1079fa6673a8c7512c3)
(k 8 14 0x408eebf0775fb0c0ff49564755f83b9fca361d741dc9f85fd2e4f5552af498845c9d3324e296674908bb2d068e09fd66cb314a5e623e93d2529aa84ce8e40d22ab44c876387d4c428e925d56998a44ac841e66eaaaa1440946a56187d2444a6da3cc9497f524fd33baaaa0fb552c9d4998a4aada53be8e4a6aaa51e63cca7de8ab48855d1cf352cd42fc899d54aac899aad22c707d1569117e27cfb353287f40ca352b0ea29d06720cab35d7e17f4735d8e28ebf6196730c5f96e619274a0d7556a23aafc26c653aadcf221c40a7e156ac8ab53cfc9fa5335aa841d9d3150452aa6b9db4106da1d663992eaaa8b6dd5554295552d668ebf0ca4fd4744a0e1162968e833cd7ec34e89f049aa9555b512949f49f8bfa3cc4a3aaa1874aa51553e87d2fd2a32852da49894b793089512b6d34a5e6aaa5a887d1aea5949e57b2d))))
(br 90
(br 140
(k 6 9 0x1e55115f3c90f671a4f31331a58e79a7c05a874cd314a8f312a6314b13b3fb393fa8a1d02124a5a6299a6b67334d2c309acce0e4fc6963810647cfecec331d0e26aa70674f9d59aab)
(br 68
(k 7 11 0x2f4bf2a2b4d2c4ad6459ed25d6b25f4938d5296ba49a485fb0d5344c255565ea2679c7c5fa9e53eb22569323a8cfc44c6197a950bdba84ae8efa5c64b69a885eafc5ea5693332666749d9297d17a31d4f25556a2566bb41)
(k 8 15 0x53d2c3ce962f4a7b3cfc5fc6c999352fe37a1274a5ab221c9a10e40b0ca54ed745e90e21c5ea569630ca52f57f510bf1ca6a1364a97f4d19a26d05a52cead86241cce254bf8dcd6f217d6350a269da6727430f2a5593b359889b1341ad3675274e239c6727438d043883add64e58d752a8bf4ecc423ebad34bac76f226ce257e633fac8a70d453a544397e4d0c6e967e4d6366112a6197e9da49a453d53b983f29e961da5ed9c2fd4e4d9d69aaa821cf3bacd59a54c44d5393a473f14e17e53937b32994bb8ab6176bd4acd453d3e13f4f2fd7a6accea22aaa68aad4d1393cfc2f5ae4aa9b331aa5f8951c8f32f49a2fc4fa6ceb350951346a89b515d93a7101d3a8a3a96c7768772557b31b488305fd46f238cfd31ac89b2e7674944d09b8d2746a8fa4a89a56c7d1371a4eda4354bda58bd5fd469279)))
(br 102
(k 6 11 0x41ca73485e54f3f2544acd632ab1164189a9164e95d9f83acfeb26912a52e6b19559474d53f274790a3e567f5952afc20d56106632ad4a6553113b3f27e294bfa09a6b24cd3f0d2954d632c3)
(br 78
(k 7 12 0xa70e7266739a52aab04d24a892ed0e2ed2a3bd0724e52a3d46c327e46947565552c298ab24ce92692244fd33594eb195595510246a8d8622444d64438339646955d254abf0d6418835d919468acbcd4a14b492244ac65560938faec1e54eed1199990e41cac944754aaad8e28c23e4a254a544d644cd2b192663292a40a6a146ab52d258751)
(br 168
(k 8 14 0x4fc55a9c21e7e22546c30a33caec3ca9a3a89f87b254871333dd25592a949566ba895582674b44d1252e92ac954a484acfd3313f55d649f94755d25135d5d8953cc559e6ac964819464a82b9544a9475d559e689618439e61e7331565dcfd554d4b34907b30cce1dcc7133b69279293faad25592a8aacfc92cccc0a4b5907b55d26ba890c6d967e9a9e6795fa94998bf9a85f9671a127334fc9fd541ed7f352a94f0755fcfca797f3551835e663be6a7738d3e0febf2669fe342fe7e9aa8c999de71a7ed2494528b6a96662967fa52662fe7e079a79d44ccf633a553f750bf998753567e2676d52852a4ba51334add53f6944852afc4f947751aeb097352e9e5fcd422525528ab27d2a112a55fcccba8bfaacfe92bd)
(k 7 11 0x29c30946c30f2bb2d25e67e2555512b694f9414fc8da7f692664292a4feaa216821d48535c71eaed29f44895214a307d256f2255129fa4af428d8d3c8c7458bf061d1d12c708924d8663a2ca38c717e2c88b44d26ab1ba0850549c694730cbf526ba6ac6e661a5565db4d0591e6f22f2c3075bc9868da142ad8e61955135517e2fc61a2cb23ce367ea5)))))))))))))
(br 99
(br 128
(br 91
(br 137
(k 8 13 0x52942771215b6a2aa8a1a0a4c9a85ad4569a089a8953ad4622b09ac1332d484ef530b4d84d7430a0d4e521ad5d1163153622daf3783e98a9b738a11166fb985f22c930fa8e8b6ca58a9b4bd4e5a1d50524cb8ab25552da0dcc47511414d69716a1529f378937383a9264da74a6a532d4bd76675704d91cc39de5a5d47325a1d487aba5ecf2f10a509753150e25a7722c5098a9b4c894a6b5b55c2a6993b9cc54cee8b0bead81797c77a9a6dce0d9d06e75725290a6b5b0be10f733baec730ee8b37c9c204c54d88b0a12e8c9504c54750a9b3a8b2a14a1828871028295252a3a28736771524aa3a254a1cd82ab1144a74a12aea9438abdfd3e6b13e732fe294993ba2cdf3f)
(br 77
(k 8 13 0x2a72724e90d1c5952d9f8c5cfeae4712d3c96a214b5ab9274868e12dbf8bf472aa4caa64b7173fc392f25a909275271747cd96c3169897e8e971214f454e3a479686b1cc486321d5299edfc18b211c83acf5213297dce10f6313a4a70614d0f7f5589aa1c992a6aca7b1d0a990a8166a7b29ab846d56b8e655725a4f63632244e66425f2920ab64e66437fa38a4a7aab0d62d2b5d248faf97d0c96929ab850a1d567399730e73dfc4feff53298265424b4fa4b7225d1454284d60d944bc954cad455f0e4725dc60ef2f0b654d573f149b983ca659b3b957273991b4fc2f27f7f1639fa5eab39d275b)
(k 8 13 0x7743aaa073a4a1eae0fb35adc9cabab628425a5ad2542732924b75a55c4c9f45a932a1aaa4ecf2f2ca5547d12da4a85274705d31765b3860ecf2f4fcee5950e264a139832aae95132a14984e8f26b040dd53a7723e1c2545955250a1c999385d24c7ba39470e61cd332719dcc4f89f238ee1427727a7354e4e12d4e9ac5f0d69f0c1a6a0a7ba389d2849f1ce7e6f0498763d92d10f7335d9c4858b0eb433597e8e97)))
(br 97
(br 143
(k 8 12 0xd6c5d5c35d1c35877458a11dd0f5b099284be284d615a50a1cee2b6a194226a5752a2c8f870a5458509ad2626444932ad2850e10eb52944597f1dd0ead12643a8467730ad2844a93149d5a509ac1e55a52542774388c889466e294ad4535295296a77498ad4644b541b886bc1e3c18d5a5d894932a105a1d1f4b12f3b91e1dc8f52a5c08e732424aa5eb661c9563e862438f182284ba48512871414b6e62fe87a1d2c3288b5955a2552144d1cbeab)
(k 8 13 0x15d25e96a7a9508faf869949334514b2654204ca86bf27129508ef4b4794b51d2e0e55f1d52912a97a6526b526aa2a422969f0f2c09ac4fcc43044da5a3e5a21c52d1e43c9d2150ab49383ca54448f28196893a5f5125e4ed14475293ccb6924a4b52766aa512156840a5ca4a9422c870d6fe9eab65a2be8b2972929321509210a52b6424855d9e864a82ad294d32d2362b642a12964a52d3494b50d5d1f43192a496552652253455354124c45d7cafa5c59c8eab968a4d7d5b15a525415cc94d7d426b129ad82b4a5a49a4b3a8259e7a1832926692a1afa3c488890a1afa3c9952814a4750d7c5096d5a8b0959689150850d6ca6ab938abade8f2ae97088d9d5655d2f8b16a6b16a2d5261427325cbe16a6f25cef7399895484264694a8cd0d295b48a514a4ab2464d745a94a29593679ecb4949290c24b67aa590a868707))
(br 85
(br 83
(k 8 13 0x1112846b9425d1023d90ab512d989ae9b102a490a4f54343149a3959526e62259725a8288528643470f645b163372f276b8a18388952440a92851af112866613f51d125b122244a14282948e954099c40a5c14a89286be8ba194c9091196866a7b3114b21b993d0a1aa85d2254b21a19470ad339473fa95558fc0c0dc4f5dc4b48b4aa435f25a45a0a90d4e4e2437349c3044f6235fb9d9c609551f4a4a86e707998a1445339f8a4942968ad2067f771494b4a19fa7c112a4c86a69e852cb42964349349435fa19cc44840d249906f1924289b9873118810913aa24a62628dd1d0709e9652244a364d63ea510747ca72931629cfc7241d3693)
(br 77
(k 8 17 0x153266aed7c9111bafa24444ca3a854d0364e9c8e27f5340eca596e73115188a5a4452d2fc95ae833dcc44cb64265d3324e964b58b0612752e18489278a946c9d43844cf55110ac3cb45554996e2c8d8cd96e5cc75324c2fc96e2c9693f7f31cce8e978184892795524349c592dcb92d65cc639d4c399424ecce4ed71ae93a521a69235e221cd42485534992d033dde9296b5c34aa2969f427e0aaa8b8cfd779ea8667070a149c9e0ca7d2850e19c10cfe7d1824a6ca5acc49799b5b4cda9b4113e5222642a14993f0a160a5a41521a9c9ce75b19a243474fd0e2951b4652913a5a871529213a87ed247429a1c50a06cd2928ccbc64947284e7a8852a863614b499fc84c223a9523a968a14b652cd18296844e6491a3a7e5260f21a995d0c966cfc3063aa3a5f031821413a8e2cd545932d08e54552e713352a867b43)
(br 95
(k 7 12 0xb395559e7e9792f8fe8c97a3e51e5a9fe2c42842e652a0d311488988a9aaa54a48c188a44f6244d72a45d4385d12247458891fd3f09d3f90a0ff2d49d55448851fc178b1a34594cc753091266aa245ae243730329fd3b1109d409332dc88a528e238ec0593fcb511c592d166e64344ccc446e6db844dcebe4b49d21d5fa58a525b1121e5e26369091b48c243cbe3f03)
(br 131
(k 8 12 0x4cc60a5b431ae9325aad1164990a48a846095210aa9528c90538da951247d5a0e4915087523a850e25448b29926a51454d58254885529f4a4949a1a3ead20c8427e924cc99aca850a6933e890953939cc9302e8e7732f89129ccd430504f5934396a3e47d2d3e8392b252a229150b34aa94208b349942151f664ca214a14894e8613f34942430d25550a5094e661774305c47c90a5b5f1be86470b6245425f33e53398d71bc299952695)
(k 8 12 0x13319a7324c399111529352976652d224aaa529494888554cf4152a4c9ca610b494b4264ca48a4ec24cc12551a4a5b2f8c9f41b490a2c39d9e5a24e96174959994b085a9d153314a24d2a2d49d43cb4a48a596c868e0e695938a1cb52105399961a1d265e89242a393322c73939330ba93222730bc24921a6a224bc392a50a539e84ce5e6f1cc2431b0db2d379164bd265d2228744a84369353e8932ec9a9f4ca30648d0e3250c9492b5d287214487317fb985349aaadce8f032429a895328cd10e3997673a563206129a1c30a55120914a99a352426156d0cbf1f)))))
(br 115
(br 143
(k 7 11 0x2fc29a7e87050512b514144ab50e0995694b5b45c4c730bfab50e39977430b5aeab62d5414b429aa15496b292ce244a73f0a6a844cd45522525d28294a656b5b3b844ae6b53584a70a77252892daa08ca4b5128cd6d1e93)
(br 161
(k 8 11 0x12d439334f8c9b09ac3265aae8bf8d68727ce75713e33b063294b4b42857654c86fe2b45aa7ca5238ad242a113d8e8a514aa990d467e4d4296a68eaa32d09ed15522656b29ab93d19952c868e9b0d213d2aab49ead53e27aad2de434389ead4e61532113e790a150486284a68712d28a59e5b1d5693d21d295a9ac529295a9cebe26b3d13e791354a52d29a1c12943cf56a27c96a1d5a6b04a50f3d5a92d529ceae8f)
(k 8 14 0x10313f132b594a4c4a5311d53645ace5253f59e96a3823d4a2a50e9b22c4c5361596289998a6c8b9fa8eb398ea627490a6e0611e6b15234643529ec5285d224ff7399afc20a94a6e9628a96aa29b22eb69085fd4194d2c9ad6eba11eb5019e9d0e4b53288ac21353aa3c7d132c5baa6c528992853156a2ea61dd4d0a99ac84132772256a56cb43255a12d44a3c9896a7749d2c12c3aa5d5a0c9a8ac2ad4f84fad4a539888ac28c89944a3c2553223d6b585527749ccece0b54f8e6414731ad273316da29459484f51e2253d39936b50994dab65b530c1a59292b33d09b4e917419389eca4ad968b52b44a4995a9cc358b52a51e9399d76af13)))
(br 100
(br 93
(k 7 10 0x24242a6c2165a21642a1113ab8f69d17e4d85dd3fa5a6e862fd0747ee26324e4e8baccd3f90899d257e4c53d0eeba93b512ea4e9531276742d162705063a98b3a266625a4852d49d2d3f838631fc31a6c8fa1d7ca997d99933838a2d5d35486262949d44c28696938f97d2868729)
(br 84
(k 8 13 0x23c282631bd2e4a51e6b17e1dd1e7b105498329fc8f9ed8218d5a2ae1dcf6972269311946c47c9e92515838f98c23a9ea170211e5fa168b29bd8c447831a5c408de1a4c68f358ad1dd0321536252136858da4ee32071f3d8631830509b42ca44d91e4aa652623c1e52e069af98c899bd1e6b11f4b87747d1e7b2063b879428f69b0d849a146088f11e81569314f4c104a1967b454298c2b52e44d2724e9fcc51e49c142be55e7f815150b2918d944a80aa77379ac718e33b8c6949ed2e14b490d2948c61a4de6b23e7b4786b0d638c3f3bd250310a3b90331a527b4d974319c638d0a38c18e962da6e060c1949ad421c418cf218c174b20a9496ca106f0f227d2e0a94a3d269f)
(k 8 13 0x1ac8b0ea1c4d6224e3459bc39905254d61b4949548544a7c358949568a14c9b2266b13e0a1544f25a8fd5d2a931474b89fa5a854787528e892be4723d362ce54d2196b34968b61d4d2791aeb38b222471d169290a14f6bf055e7a7513d54e5a734b8752151347d1610312d1cc4cea970fe8f0b64b9cc1051e6be2da1449ebea17187189a2c96237312bb2728a60a4260c9d3b847696c11433591d49d7f4515f44c850b4909b998486869ba3c0c4594b06944d7d1e11e892642b8733f94323d120db68a391335a5c216be2e8d68f0853589a9e4ea9b1c9355c498ea5490e221503992ca9a9244093b51a0cb451c30d0d2e50d1e44c4bd0d171f3181e42170721a1832a166212123a151639b8c57e5a4153d908a14b60e18ca1899ac1ac47af863a5a3c0e6792143c90aed2685b11cfe142668f33d35a6d3ead)))
(br 82
(k 8 13 0x24e99ace794742a57e0e2a943d0450459e828754a933d0f21d4854485357e2150f4113f93a373d54da43c93244636153338e82d9e4992ae266927793d442932747d7e49c4fd5244d0454cf50f4517e4e8b5a4842d9d513174d22247d0a3171fa6da4a6d24f218c87169429d48b448a4d4424d0e9d21439979545021ce92794ccb43483b90a2db1fa6da44fd24f214d8f9e522548870c68b042e267a173b6a14adac9d513212424a49fa5249a6721042d1567938accce437350862569c3cfc5d9269fccca2a663989d334a90a989d16a62a66b272c29e8a5ccece1533d9fc749e9025495b204a99fa6b29ab91d3122a63b511294091b508994e91d4a4719295fdec9f54d142ea69489075492f4fce612254a4c2560f334fc869305)
(k 8 15 0xc113d479514d9034888740ad41ad3a4d4656083cc86060e6812250aad10e9a897a7f21828e3428a8cf4a2c8606a9152818b546443c9e928880ece32592240d0eb52668392771a3ea924e1e606a73d93349d4728e79131a4cbc24f652d69281aa481ab48ea5e938a1d456a23d5a8716aa5893d4ca908f4c56b335f9ec134c62791107e9640c752da7d364583b92a24e99dcd313cd643b9c64dcbca892a82a9c8f89748ab4e69923612b3f12faf9331927f1b718476e2afd2c3acf60e224772642652a33132758f827697071354760e915d92129690a1499244448a59e4ea0673f08996a634bafad40e319d7e7e4863e242212c6485c73f1672635f8ea428f9e696c15393f4bc48a6a4d5af3320ab3a5f1b15518e7a2a34b6b98b0c6439aecf1d13f538a72153e44c844c89151431a6c7d5293)))))))
(br 140
(br 100
(br 85
(k 8 12 0x2551f2145f9344b5514aaec4fd366692a93092afc954e85452b2d5d951334779369549881a7493242d520e336af250fdfc458633f91524aa2c85120899090449551516425d1358fa0ecd3e91526631a14a1c0c3ea4d365148a92390921a28d34928699cec50e8b1f033d2d434d8ff035f9846b9354bd36275252ca44a4665e06855f8a8a5abb12d4eaa33f4ac444e91650d1f23eef3f86ba3e4f1864cd43839a715d2f8f9211b46122a916b975120e649d9c24d773126624cb21a490a1687070939fc7d2a0a68b2244fd2f8fc8c1fece299674ff17331122452d25f1f3f95f45d0d7e13e57d7f332a23d8abe050a44b5c4fec6998999cd27312ae2527f28a8996d0d373d)
(br 84
(br 79
(k 6 8 0x234818f66b89d2af03359f424ea2608ba244328624e9a4d68f0d6a5a669f9054942533f82a4a1fbf87b1c460a167a9b)
(br 145
(k 5 7 0xa4a3e8f11347aec55dc68f9ec1993147d2a57d571a4898d24f2551e93)
(br 46
(k 6 10 0x1dea28f1414a4912dcfe244a0922551231b4b877234829a48e8be4898c349226f479ac35a3e38d6e252308965546d2e10c16c639da671b479ec1de92819ce4cc634a4949f48da3cf69b)
(k 8 15 0x1054d455e6acd13d9884d6829d2773d66dd46a95a59f0a4beea5253f9e8a4ca64b512769293f4ed29ab83292b514a72a08f30b04bc8bf23d3a94d045f903514691f5253f9ed1424e6a4f50a296abcd59a2634b12a93093a5a7ec1ba86acf4819270520725a88949414b88f98d1e6b11fb19ec52d13479315452a93a288f23e2be631bd1e38d034b9ac23e4aa3ec67b2ec377b11d141b3cc47d9991d1f6962fca597f3d08fa5c170225e60d2497d04afd0c57efe4c51bb3a8607b26d0a739271b10540a7449b040b33105ab91a2068212946d647d60d2eba55c6091b9da53951614088dafd13a088f2fc9560a3426cc226e633da28bac74ca91b45103311361ac4f40925309f49107723419a28813063a30481989221b26223a48996ea0968da28c6a365))))
(br 86
(k 8 13 0xba4aa3c90839d7e810a218cc218cca40a1418532774e9434fd5f05b61cec8a92a9923e2991fa193f8998d1250c255331f3fa2c5260a4a8d7908972551241499907a198c96a3cfe730c2908e73f84a9a44aa053a9b26a1c839ea29d336ae8a899a5b4314ba494b96c1ca1c7ca08e72fe8a9acfc8992d54686085a5a872d839438f896cd67f71318e71ce4ce069f1a4135074f916167a1b9d363f20e243031034b91ebf99a7e39c4dc0c41d2e4591e8927b6528a8aa7e8663af9451025146914540cfd0b571338aaa290d2427c9ba5c0e0a1ce9f91f1435fa3e8d31a2c4696e738a2d051524250e2a8d31a5c3189fa6ba783a7c3998659c5f92f0747c1a57f4331a3e766b)
(br 91
(k 7 13 0x1332909926860de54394d5c2973b4e92604935a74854fcfc5454b414cd15182e2cfa52ece266b3a967b988cd06d0511224cfb294b8954c4545267d4cbbc9f9231f5260da55d154e9ad3e214546ae932560a25d35948164ee890ee8b1c61f4ee934cc4c448c2262314cd4942973286e70b9b2d2d3a1029d13a932668e861a4a160a18298a863bd2f331059fc7455d2fa1d265239c3507349cc4429f5329b)
(br 93
(k 7 9 0x3e90489a86952262977344d434aa3c24d29898a8a8a7d17e8f82898c443bc148f91fb9a873b4aa7457c5f92a812368650c42c4d3e4944ad448f14b89cc5264c493096afec73f20a215311f57f33042e3d5f5fd0cc69b)
(k 8 14 0x1de98818a14d61253126a96aa311035ea62aa89852e22622b5fb288508dabc946249485449ad1e4a49fa3e631111a4c650cdebf125b8a6acd27e2af2db8a53134591510a7b04ed152d9a8889032d42a2a972268f22a17d0a454308e23bcd59a25b3f89a2d324bc3dcec22c6566d0c32cc4484d2819f41c4c64ccf61a43191e861a4fb072063352f55e462664b6867f39834d0d16d7286516964a6ae4a65e1a67e4450326681ced4b12999d5d2f6b9352869f98d29899ac275251141a6bf1535a3d3e132266ae21545afd0c39cfc5dd2e4c4dbd9ebe57c9693a8f22331a58a8882a4dc49917796c1cb8844a145262a8fbfac75fa19214b473a5b3525a17693459f98c94a622bf3324b4bbf93320f4b4bec67b022cd68d24289669350ab0312590a7ee748a7d36b9))))))
(br 76
(br 86
(k 7 15 0x3ca3cab13eb288f7396548e3e23f233ba2c4ea825c62a1732d11f4c4f24edb43b9534113b15408a2a6acd236a8c54c244c7940d1f28699a06e738839d5948ea30520673c55227f047d026123556a7151388ba151ae9c447d2a2e986461656e21c399dcb922a6140a2447d224d4b52fc95ae84db9c26e6677a8933292bfd0e2aed)
(k 8 13 0x87040a1e8a891133b8ca10f350ca934daa451526a714e1cc19aa29b5a846c66a8a6d52ed28a216ba1f49b9a8a1927ad4a65e4d4855f8cd2469d82aac968a4a6a44afd8226d9a123a199c82b0460830b052ad53b54e20440cb43b9434d9decd067287574db056e44c9b10e8910e254874495f2548747b0c12ae344cee50c98d2d36b72ac4b8a1cd52d4093f4b6624cd492633fa8bb56a1fc76a46c58ed0c2591da4b1d9ec769336ba6c27f313b94e47c5923cd7c593f4ccd74d899a7f5789a4d531d16309b9a9e41cc91c7cee47a1d6a25f1b4fd5247c9326cb97386bc148f9aecd20aa716a8aa6a4c60a97a6c216864fe46544c127606bf558ab2e586910a97696e2a444aadae0a9a891663296e31ce5c8a1b3494cbd567f16e3e9ae894d89d2e4e70b65c952ed4787324639bb54e9f))
(br 84
(br 85
(k 7 10 0x871f49524630512bf05f8f88d225de22444ccd2312154683435faec6696a4cc73c85631cf512a8531bc9b24e7e3b44d98c4dccd2324c3f92f4d9de4d63f638da4439d3340cfe1f5129f0486a28d96e76102891125328b23112174c6978f83790e53112b1a36634296310f5126d26d7)
(br 91
(k 5 8 0xf649aec9189799c7449b8c1023cd2d5a55cad4281f4ef575d843c740d71d43a252713)
(br 115
(k 6 8 0xa1a1c2866343c7c4cece8f9ec47ac215199a3a8fab91d29a9123e3e930569762eeae871572d9673fa7e860634fd0e7e9b)
(br 106
(k 8 14 0x18ca706f18d1e53a342691e4be268710e9b2a2a68d214b1bc8381302204c1acda416eb35111a5467b45ab81834b1f9ad2153a4c409334fe6214b4fe6a8127a712e64fd035927f31b488731b3f10e52535b9d849fcc68a23e9323f3f082a068b49a894990aec1ad4e18d1e4d94520751438a1cec91c7c1564229ca8d5e8a6b46ab41333ca7f692c3454085acfe62224a726c23d4344c9baba1c48e3e7b167a5a7612a53976f61ac814491f91a4d82207571767b089256e29498298a4c4388f8286758dc793fbadfc195af69a5a06a31d)
(k 7 11 0x5643cab34b08fac951c0d043ca42a710e1e6ae52cb583aec4ceba90835976a22146309a31d8e3641cb1a9c91c7e7e91043d06ce4cc40cfed2256a31d1571768293b354087d215222669312b3fa883baeca895a511762155f414d28124610f235950a82a46ba09353a46912ee428d1029086338d0a18c3c9354bd3335a6c4867a9aa469fa9c99a3d269f)))))
(br 92
(k 8 12 0x9dc5429a9a9359fa6d2214d92d454556b9c455020b531d462238c732221e5034d163a5a669f93f989714d4e263968a8dc440d0d57151b8aae4957f26b71090a34d673a1a3ca2ae2a6945af929aba7e9b73a7c468d224a4d5da46a752202151b4b3588113590a34f28f08d2063e234f28b5689a9675fe76206926913596c44a189aa5b439e94990c1c1a4f213a3c9a6868f4fb0c408329e4d226b2d8889a857a6a526b898a4d345268671ca536505350bac4ece9894944e874d4ed5ab7)
(br 96
(k 8 13 0x7b26a3da6c486464150220a8116d26a71ce1370514f111368d55a44a185b52ca099e7e23c9f92247a1c89adc19e7e21c3ca4ca4a25aa9b5a8458d657013673afccece8f9ec2267a4aa0a935389b0fa50d02a7042afd122fd055396449911414414b33d539129155c74a18934794e0819488ed0d129b01567b432ea9d5611216d3149a6d6e9f20e0894fc1d1f8e852d1e6120e21e3e21e837f4084f90b0723c3591e26a6b43c7d1a18416496a07431131f2ec748193b14f032c89b29e630523e44a355602d9ad2a8727c89c142a23f9131d506fe30a048f916448aed6450d3340d3f8ea0450e773535a35cead)
(k 7 9 0x1252ba92a6a4d09a9e8694aa6b3f53aac4d52554576538951641a66b311234a93f9ac7d569d09fa1d2a4ee0e06943a563e1e447a049508f24e3f3f2be43887408874ad75da29c9799a8db5c4d8732054f310e60e73f4a86944c7d56b5))))))
(br 136
(br 72
(br 137
(k 8 12 0x2552113f90d5452cd46313527e928752766b510eb215c8aacfc97a6a274eb515ddc42e66a9924e47d679085c9825756b4b988b99374b49e6a2e497089b8a7c2651e4f9cc9399b9c9e84dc857627a9ae0d6ad50e60d63fcf435c95125084add4baabac4a24995a907504aacfd331164f4f257512a52663069641c899386b9fa7e4227c2fe7f1d2973312a389420e6954fb245a8a510eb5c1895294fe8909e8eb5505d1d6eb2513d35cd53eb914a5aa66a2bd)
(br 143
(br 144
(k 6 9 0x4f4e31925c9072a2aacf43c94e9338f7a5d0bb9da5e9f9cc9d9c6255072844beaaa395524a95861d4a11864eee6a51437d1952689)
(k 8 15 0x4f5693325e9719eb04aaa7b5127a4f5127188f11c35ad45d67b650d62f4c689619071b4b4aa24f6e289035dce8ea749d9c5553d1f94e6096329cb182d6de898eb06d25bd3b4f6a34917ea495944949b188932549a88a716329ae6ab0535cd56cd2462648949ad4ce13d303555b55944dd449c1c2fd6a9917f60f32556fb494e847b0c53a4c50b8d835d0529edc61dce361861d2e11379326e73d335260e3aad9c619276b0b54d55daad8e5e16a8929d6330ce3a3c6c9aace1134b066d053bae843a54ab9adcd862a3491554491eb997f5d71c9c11e2ff3d298891433d35d2d862ab3d1261128774ca611ec30b55094e9335d2ce7b1873149bab528906755916bf0abbdad661d7b2f63bd191d51c5c712a3ded6329849dac43d8c5392747c5cf6473f))
(br 131
(k 8 13 0xcd17522ecf1d4d459d2a2cf73618a7718254e773a98ab57c5e852d9d552a24155d4cbfa09210aaaad3648453b9d4c5552ac39ac9c479365555611f3b2ee2f5495753f251564795523ca6174b923d37533182e53e4798c9b718449926b0c19da6a7909ad46ab1d0c94f9124968214e9f9ac85274b151aaa9254d4b2a3559e8ab2ab5393855b0c9eaab5390cfc5e44c992aea43610cd566e325a8a9a575254848a8bfa894d90d846bac658eb36fa485eafca6c84ae8a8b5d719ad9ca894d90a2b6107954455b0642668ab2f57f25b4829afcbaa2a5756b9e8d75fecf21a0857692bb324575762848f64c9427caa60d8d5c4bb93f7fa8850b244d6cf7160c869733)
(br 158
(br 113
(k 6 9 0x1d4bf123afa8e27e763aae42e3515cbb44ed4a25c38a7d72c324a9092f8a92a2554a25ea524690d544bed622cb9aac5542bd)
(k 8 15 0x34a4c1ac5949bb48ea622c94724c279cd1232e5d29439cfe92ab1511555c6a38911e554935dc595d2babbd4563536e62ceb9c86762b264d743271ab8c841835d6489f5cdfca9867306bb970671e6ea5744fc858214a89a8d9e66207250bd8acceae117152a662e471b316b998ba98a6e2e462a681a24294c723ae8c5c8c8b17348eea79c0c868e151a0aaa14b415555613635ccebf6797b5c24d4e54497aeb5d0ab3515f4988f43d256a095a8a74a8ae4a564834976235729d276a5618892542542c9ae89a8a957a090d1ee614a87bc96490921b9b5c5e54aa487335d552ea9c6b82cdcef213a5ed459254515aca54256625451b6ba6d56ef0af94e6629646293474fc51ee65ccaaa9b5f4bd3f29c8c57d73b293f29ccc556be5565f035581fe46a51163fa921ed0344aad7abf))
(k 8 13 0x316aba3a97210894397e556433f052a26424863b3b0ab4d8e35f890acee30ab819c6bfaacbc8d91b306d246ea28acd4499da485564cd2717a5c921648a697b513cd84325569b6b88925c9dd645d6c2b9889112c3a3c845597a5cc9b9a96118c55b0e774b0a5bc8a5ac6aaaad360f22f4eea126c3594289b0cbdde4bcb929ca508e51ca8cbc9b62d726b151a58bd136b9978b92f6435523dc613b7111e52cec4ccaad1ee64cecee70678189d22491b26aa325aeab14a55af57f251aa1369927e955588ad843aa2a20639a56ce30515ac8c966dcc2ad2a66a5e9b6b82d6973f12ab493251d2f8ad8425d4b6a89555a6dde1558a99ab929c50af5c626a5262a11e9d5db241a422d3a31bd8a4e7d59b285ddccbaab2539992f8195591aac555565aaf57f31)))))
(br 76
(br 137
(k 7 9 0x12d4741a496ae5369f16a1ce9b4f8772628b22498a6e3ab7044cb5160a550cb5260932265b798e93ebd0a5cc66a4d53a297356089722c5c96e9b302b489511675608da8917e44a7412a7726d6e35c775ea4e5ac9)
(br 143
(k 6 12 0xd71562aeea7511a5c549b48bfae8bf29ca1c28a7baa1453a5419327b9cd45bd8bb49ae2242a38b8ea4cce3aad45f871d1c793a8aec8c7964a748e8a7147c5d367e51c286ca2fe46c9ae8e35ce6acd)
(k 8 16 0x14323474d72b2a59e44ea2abf1926bcbc254bf5053b4fc24f4f4b2eea0a76d70a13c8c34aa7e5a2844aa3c5cea6d713a4cf16a9a7e4e0955594a5916a8f8e8bf0959692d45496a553ea102fcabb3cce5ad7b0823cd799afc5aa2a95a489f8c39389fcb6b2952fc9389396d2eab070efc584fe2cd186732716ef0b2e8e5ad7b08bd12a651dc32903206ab147b2a4c3355673b3a9ee614733849d1ca3e04ea26a7ecd3b464bbc3b6be4bc1cc673a926cd55b5d364cc51ddf2324616531d4c4a8a0d9ecb3348d578b0b929e460c1b2ccd23558c951d177310304fee35f27f4755cceca0eaed5aa6d7e20693829e463ad2d27ba8bf52e6ac1064d957f1517261b35c731)))
(br 80
(br 79
(k 8 12 0x22427eab9e9cc4993629c9b98894b044592f39af49099aab9eb5c2a32f8a98b0a9ace795ed7c2f4922f475254f26d96a420bdaaabf2d25f1598b8c4fee26757a55c5ec9c1e5275ecb74208960d7426cea94992494b55ecb4da1ac97a7f3d06b49a249b99c4c938b94fca5ccc96d7ca244e520d6c19d81ae7f2926693d344aa7a1ad9b3b6183fd2422e5a8aae41fd3f227213ca957a4ecb3d4cc307f0ea734dccd5707)
(br 93
(k 8 13 0x898aa44c5599d8c89cfc52cce2936314992ccd273c8a4d344be93559fda44f4f21d5121e44bc533ca4c8989b4f65e89529724944acf6b35116e6184a483690ee524b694f31b4a56ba2524132479082ac8812aa56a29d0ef9796920e9d27aacd452b150592f4c98989988564c4ed24f42a71344ad44aa76a21deb7296226a54c67e44ea6bd3ccb423525528a3941525dea69479ea967e0a7aaa7aa516e559292254a112a533cb50a12a5b526c32dc51c8152af4f321)
(br 107
(k 7 14 0x12a6f21c9b1128b1332632db696912eae931024dad425439c8526a711644c954988b5cb2444d2e24296db496cc50e21d1627ab6a633316d1539491291a95313c92536cb498c543c88fd56da11251e467952c8526bd0e64988965ca4ca498d562a10a7519a36a4c5467a899695d335591233389ec8d0aa520e8fa7b290a55b4c21cd2342d5642ab)
(k 8 13 0x16a4ed45720bd9fc4d3d448f38b27671a635f0abac92d484ab52c1c3ba92596ce4ed294beae2cf2d52ebe10a4d9272f988a525e21442d552590d24136c1978774acc5de22a35cf41a4a596a4e952a2584afcf452d567e1bd4bbb852d453f93c841fd56cd83898a552f25f25262a8cf41d6824aa7455b341dc6b44955718a530527218f890adcc11331b65a909514857212c92a4d827506da9a432906d9684b9166190af626c91635cd039e8564a592a242dd269b778aaadc4aaf5c62d23558290a252338e3e4c462e5e49455d0642ef0bd4985f55c7d9206b49cf424d12ef16796a424b662e30e31052636c7ceb47))))
(br 92
(br 79
(k 8 14 0x949e4d6484e24bc0f26b97a436132a620c7470f26b2244cd5328f7196bb41947f62c819acf21fd334ec2ad1e422262abd9eb5c3c99a51c3ccbd8b359574beaa2aea715f97d9c4b5213c84bd1d214bece08b3c93b2d45521aa9648a99a0459d6cf2d2cf213c81d65b674e9ae7a25f15079a98a712f67a3cb662e30496c63f25cc618c96cedc6071cee5a79485862427933431986485c7672c9336b85d0e6619e51f071124e8c694844a669392d4ceae6b08224eabcb4da9b73839a6caaa6a224abdc4ea15d33a6a526b5b8650e64c4d74594d4fc3fcd4d6791ae35c857b13)
(br 93
(k 6 9 0x969bc79479714d5154686961a7473a6c9d89dd25353c89da88814d65a1fc9b1ae890eacc8a79f93b96a1642a5)
(br 107
(k 6 10 0x44916790f6174628511b1515542848cf74747d253cc857aa714e4b84f64644af50a17340cfe9724685909495a82c9e41e4a689c8516a5)
(br 58
(k 7 11 0x59059459e447d1647c84227414f5164f4da24a9ed46e223c47aa626767a891e6a9d2a24f62a2273341e6a57ca8abe6b23e429b11311345af50a5a87b46c20a2c4591279909514d53a035cf5164493d8a92547e42bd5395f25eb8b16afc853502d9e5155b9b537551234587b2428b5288d11a448d645af54e1c6324b79e9ac9a96e5acc53747)
(k 8 13 0x14b51c3ca42ef2ae4291a1ad1255e53131122c82ca2c891fcf211b47a144588b0fe8f42a2642a5045dd411496e24c498dd66a48c6d0b28c50a92dc483cd65a25e6b41c3591e4593546afe2a4d435a07490892adc45c67a4f6935f2268faab2923f3b0b8964891e4c61353cdeca4a26761106b2dcfe225161ac7947946a29d11534a060f24b496a433d429ac2672142a244d65aa8a746683c9ec694e946e226238e8eb188ad24a27b04f42759a719ee5a85b89071ae422a315a498ebe524274f68f2bea4d548acc6529b)))))
(br 96
(br 79
(k 6 11 0x3ad2cbd156731310853c949131328fe794a91d44cf57ad7016cd693a58854d549496422c73f04dd9d57331364789b23d274b9e8c32f52b07034a528906ba5a6d6e0d67908243a257b13)
(k 8 12 0x4d93d44d314aa74131318be7f22d3a0bf98a153627a92afcafc1c59e7a9297e83964459271f44aac2266b16919d0f1f4492110f1f2fd56113358f244b5453696b720e98aad36089b89d452e933b2635f0afcf6ce8fb544482267b5148692bd04c67e694290217f1f44aad4f1d043a2536524a4a04a4a54919264a4893acf498912908919167b24c2467b24cf3494a420a3a899eaf54ed70116694eb249997d562fc49c7c3bcbf35a3e9d4493138c5f91f339aeb54a8b9a965ac945bcf4d7010b335faaeca06b9ad0a691e56b314d852d319984f4f75f918894ecb549b5491ad25cd5f0939ec8e920939eb5d12bd23e4cd235f91f90aad4f47))
(br 78
(k 7 12 0x4c5de22c98aa27589835bbc45c4d122266b5553104b9ac4720899a5c47989d5294dadc83877a3ea5a888f0f351898694c53b0823487b45662754aaec169aecc424f6daac1c91ad2a8c7d2aab02c91228d751e2aa5751e634d93123d761312388191cce12b3137a1437a2447e468b0ca2c9491650a4cd23339fd56bf)
(br 82
(k 8 15 0xaaa6c5f847c55d9d85586a33d187c291755448944488926c44e1d168d9354f67e3d08b3b8ab4d889e1489917551572544954144593b91e0ab9e8f42c91c28f759eaaa28ed4aaca44ec55baa7e8dafc24aab2a83aa773d8d93d128517e0ef92a276927b5f2389193607fbad1d7b3d6b8a3aec9fa7a5e8a4d46527717a9e8ea9524a4969230e5289aa89528e929474a6aa898f9e49fa96113615f859276894bc2c9125d13629889998b99d6461edc6bf9e89b113210b2449743892144afe4a112bd898891fc4a93d448947326a27b3b2f2754a89aa6c61a249d84a1d4e69523d543193e3bd762ece30975ec4d074a97e590471fe7a3b89327a8b4489b5fb5cf32d0979e92a27a750fe1c73d44cea47b3848d339e9fc32230a6c939eaadae27655a563ecd)
(k 8 11 0xeae30eb13242485de52d551333ad9c99c862689066d962698912214cd08e4a879449040e697b3a63333a8a4aaa899487510a8aa348991c8f4c5769b2522ae894a6265544ecd28f253135d9131042a8e6154719ccf22a31323b3d909318aa557a9f08a9b42a8ce41ce68514b51e620ce499e88b1ce7e25b0720e49369d49085383838d55ae1cd36934a830aa25fcf4a8c1c12b07428db2d1338390749483917153089eb02d727b1f10747f2a47eda5505fa2c26d7f3f9ea0f1d42c8512ab))))))))
(br 144
(br 138
(br 92
(k 7 10 0xc32bea4a76c91221cd2e538411479e9ad3ebd1229293b569252b5865b88d13e7f09256a5c324ad4b9842b52e246e344d3e915ed440c647dd4286875f9d995a48a1276569426b6196e504a728435a7c15a8193a870710264a475f123538a75fd1d7a8b)
(br 80
(k 7 11 0x4bd4728ec51414a5564a57b07143989693267a83d7c2ac48af51215727649592082ae4f4150e0e1933d19331af864a449dc14b5adeb09ab29a4d445e8ad0ad64cf4ac86b64cc6be15a6baa22d6bda0a7b270bdaad0e0e57d6917b5548c62ad3470d5ac8bda0a53272524c68f6f20a584d594d44356b2324bda093b828ab94eae928b)
(k 8 12 0x4dab4839369f09b256d24ee7aab0b21dd3d4493d17d10a2549349a712a9f9889527aab488e3113449494dadc2f6aa2fc5569307a9aac4b92a4696b2be6344c3b90a21348a25253b44ab4ab7513613695224bd4f8895584b9d45b7222ca349da255a112ab13b46889c4847a24a1a765ea368a526daad309252be9dab59a39c495769f1124949a5d975496aaab48d442fc59e7a98af53b2ce9885fd4e4b49938558bd56d0cbaa92098af6866356afc9ba385faac8e97aad15656cc6be8b)))
(br 142
(br 84
(k 8 14 0x49cec1833d818afd0e764ef524120e11f07a9a0641e874902eb6799cecaf94752ece2cea3966d3039ee9c28e93c595f9893d27f49779514fca4aae8689c8c9d94521491ade92179a1aac267671d8b735842aae873b08fa1b9c5b9da124855854b4914e29442982936baf67a50ca9a4c298a5a1926bd8393320e9faf62689044d447910ac16b89b29c9110ac1a185389fcf66b4313653abed79889b1675ed0c938384fe966b39e269f)
(br 96
(k 7 10 0x16d50d31129a5d249ea0e5151341d1226d6e9f042a26860ea919883f913434d8a1cb4a288942d260eab12d4ec89af6a29e97517a9527b4527b8944931ac93d2545ed1692ad071af4690ab96d6462d26625a418b7f11f67b4a533b15659d7b499e8ab52444af60ea7)
(k 8 14 0x2f48297a952765ea2451d3173873abe732252610a894156e9b2762c2892fcbba494323646d3fbe8d2d7ece356a34928649af60e2f62660d2917e6b88f2ee873b145b0aea22c931af471dd0abd9ea9423d1312da192da5c1d762151310a82a6d6e25471a0e4a9129112a35ce344a157a9f0ed5f93608b42a2442a6c48845a252342afe7a26c294ba89027a86893088946c6bd267a851614f69250e7691778932cf430d5489694fd0b494b60eab0af9e43baa6af956899685295432d149692dafa0a79112768d71ac45d7cab9ea16920a0a25df432db3106bafb0630e85b6a833d9d869053586aa34a9dcf68a2546b348a2891311376279071cf5134594744d074b9857aad)))
(br 118
(br 84
(k 8 13 0x27ca4cfc9189fa6a6b470f2a8871af68e137511e65e1c6bd1372f49d3e0d6ad27627c915ed1d13250a9d1d5fba8c0923751576a57e8a32491103a3a9c49b5f4e06ba1d3b3490443b02d49c4a2d277a35c9fdc42f57e53d1e462369fa443ca36d7448a2d7c39e8a62cf2206a760d1c546672714953cfd3f3d28a7192628ad490429691b39256a6b6516b27128b49de94535c5363691c88bd2825e9ac29926d7126576369fa45131f)
(k 8 13 0x26c3e845c9512ab2da11625caa892768da2ab42ed3625489091a24fa4aafc0c72544a6d564f4afcc497a7ed39cca4a7a98c8c4588f3592a895692d22c449029b23c568895eb8d3e85143020a3686bb4d8bb0824a912225aebd4f8a4971c0cf4c09254d662bd105156922f6a265097b5d35989752167a8fdb55a7913d224a1a4a4492ae311ebb4f88947c57d5181a6d5691149a3848a242248da3afc3e8c61f543245129b55849a24918895e8894fd57475380c6aba1a6c9f9274fefe14998c0e8ea74f93b47c9ed7c2629b81a7623e3ec913d47eda23eb6922c2cf50a11b1fa2a4a891254494524e46a263f592daac93d5656dc2881085a0d664a47cafcf55366d8da2d255ac1))
(br 152
(k 7 13 0x126ab2f4ad0ab254adc69d4b68bd206b697aad3c85ea7c5f936ab48d4442891268ea29c4da7c29d7aad09b4fda4f22b5231369fac8ad15a752069d97b5164b042b56dafa6613f3052555522b69d49989bafd45924cca3ae7232a254d273aa7eb222cc515a494aaa2d4692a1156245de2932f2a347718a7126a49425eb8d3ea9)
(k 8 12 0x22c42ca41e55a17ea52ad235114a4890a51d16584852ec38eb6c59f96128aad1e42a8d5aea46a2a1147156a238e7e5443d96ee312293de8afa8f514fe46a90ba3049f506962a44fd9e662374111baaccca0941516b6b0879324a9aacfca89522aaa5d6682185acd4541192ac8793993f5599dcd4232438cc35091ca294525341ad89fb2494929b5aa6aa5d2f24cc50cfe529f5e84aaa69fd4529192a2a66324a2aee7e4cd1bbcaa2a10bb94aa24faa6930708dcee9240c246bb3bc6903091bacecea18b97c0c07748e2e5f490f2528bf48af6a209f64a44544754fd658241c6282054b51998a39225527699a7eb27910a62c3ad7448d571a1df33a8b2445a3622c79629472ef2fa8d25420918193340d425e8c5cbe9351292539c6244cd49d5912a7d5325)))))
(br 148
(br 138
(k 7 12 0x25f252b65fcc438e6215b50d36ab66828687570a8d153150af4bb8989d2b6a1aad7f53143469aa4c5333509d50aa29882f936ab2757f492a24bdae5d850d0292b244f8816159212ec91c69f5ec4c9da5a28698b257abfa984cb24bb9a88da5a4ea641868298a144caf692b9)
(br 142
(k 8 13 0x52489d0426d6e09b55a06a626285262999fb34a4a822874540cb4a097e9e93da28a597f3150c2fd56c9afa4e41c26e971325b43ab9590a7acdb4a58bed654b44d0c29f02468bdd48aba3f45073d0d1f3697b8144cf48f8a9a66bfbf8bda1cc67e5f52d25a7913fbe88957e8b3d08555afca98936b931718ab29e3e38c438c9ca9844970a5f9c696aa37fa1d2e92c1066d7e362bf33a887790b5f49c3192641ca641e2651551a1af44989ed16873b27a297254f5362c34b89a8757a995f49c24a936ba3e186874b2c650d5f52d834509dc1e0a54d435fd469213377cc49893b335271f16e4c59a5f54ba8d0e7ea9)
(k 8 14 0x9fa7a89a845ea5f311562de262043b97f3b988770ee4eeab515295d20eab50b34526a208583aad4254442ac2a10d7a494950e64722665d90a49bbd073d84d8b73bd446ba04a2a7a44c9b5b90726d56a1aba74103314d91e3bc24ea7130fe2a9332af3facc1d422e22461dae88b24d92a1145499314f54ebd6b898a9c6b9134795b53cf449d332b689d4c53893ceac214e939ecfd4266c3594f5f47c1c1fd42296b749a6d3ec128a5293a4c4a5478932043ba4a9d5087714a8511338d26a110a5086ef60bd98ccc2fc9b9989b49bbc49d6c9893142a4ae3296a2aa2266a713b28a1515512927f15b14355a8a7e0fb51a49acba236aba7ee315749c4e4654c92ccc498bf26e66ef12699c1c99aae1429dae89da2925a8c4d7629caba7e9792f1cf5789a6c52eae979319fb8c38e769389799867542934f4bfa7b499fc1d3ea9)))
(br 152
(br 92
(k 7 11 0x52c4fda4a697b515144b93649d3e9e83a96a995f89b16e9d125718e3ac8c19ea7cf32d0da9a85092d28502a9965a4b26be52414f359e97f47081b3cbe7626cb709f2f1734bd93132a68187f40a6a1169da487b10a8bbd8ad25f5551ddabf4c8bdacf474d40e32aa7c9735cbcb98a8cbd2f1306d4b8aaa2d4e22c3d917654cafd7b15)
(br 96
(br 142
(k 8 13 0x43ab456c4c1ecab998872ae86bf2868d8c350c5ab8e961ae53cf453ab455afc5a65a9b998a8aa4b28b3d965a2f6a2c912db0da6a62a3671aa62aa32d1326a8bf38d6f6284d97f7fa8d2e935f28650d67a89532be569364ecb512a54d957f67998bd38c4f92664aa77f2665397e4d89b2d5c767a58e3099a6ce3d3b17670bf566fea1d4cac8c55fd265b4709ec8ec60bfb3a9347968ad1533d08e27b695ad9c569c749a5c7c2f54e2548f0bdb2a3ea79e88b23d492caa9159bfa7b752b32d0c94d4aa5a871b26eb515695f2ac9328671d24b28b762cb536264c913353aad7f3f)
(k 7 11 0x29d5117ec915a27cad2492f156bf64d24293515689b4f89f539e413741558514b55fa645fa742fd4164a6c9188b264eaa7a383ca9c9b4fcb49782ad4e5fd1e6614f7b12f4da7e96324a8a969128f3d10abf28a97973a3b5e4614353266a3a9c4fe8e28aa3d4d3f648b2d1dcebf0d5a99422b6606e7535eb5e4e24e9f967b9a842b6cee727a2664cd452a56af62705))
(br 142
(k 8 11 0x9322624ae35ea7c4a87f5faac26c4da4d5609ba8a04955055acd09d97b4328749236a1d4ebe116ad103526869b28650d53b2afe8f152922cf155255a2ca850ab5fc557a2b43ca6c2f55a49dfcb0937692c22ad362f55b531dd2b2d09a2cf3346d3fb2a7a1944d4f70252c4aa671a2c22269b4fde4afa7e35cbf1fd94a5a362f67f3db48951e41652a0cb753c8c427ed2a1a044c8ad188264cb7515502bd11f29932128bf1f923a1a46a2a9)
(br 138
(k 8 12 0x2b4ea99c4ca4935526b617d4fdcece2f4cd292bf0ad5cc9d89dac5fc6ea72705eafc9ba197505fb8ecf3b05cf3eb3d4d7f1bb884dc9c9e8a8cf67693dd4719535fc6eaa35c3193e5da6c319ce5eafeff5f2ba49c5f8e344d3aa89dece2d6e350c19d22b4dd449c6c576aa2bb5548d457a56c4c95aaf97f672ee7615a5fd9d4381cbc5e866e0551568b4dcc49cd503524559329797149d5366855d0c37652b657caba1a7d3617a10a5e98c42aeecb432ea2a72d0bdbfa9375b2ccd7f47)
(k 7 11 0x17a915140927b4a847cf65ea550a1327b2f4f21655fd053b2d1334e96589a4e2a6a3ccc2753f4b29617f659fc4c606a72310250c9d9a24d03126819ec818752b6da1ec4f5b75a9ab3497a4623c9b49891cbe0649d4212c568813edd4555eaa45554b97a8e4bd5f2a747919352a4a127ebd8985faf64e91a884e9dd531529ecbca4a7aa9d7ca9d1c5e965b385fd867e4f56d27abd97c4c549425ec9e8b05)))))
(br 160
(br 96
(br 142
(br 164
(k 6 9 0x2ce48cf40d4db253144490e17a912267a2864cb9d7eb50b5938bf9f94354ccab0a58e7b992877da5a140a735d2c92883df70b3d112bf4288390f4b2fd3d5ada4428b54498b2d)
(k 8 13 0xc2cf42a6859eb2450d564f70b5914371a0e9920a5f88f21cb3afe3e15b675b6260eb85928ac9d4a5a6623e0615367c0a167a414b6c4c768a92aeed5468a62c7c54c94be8bd4699259c2eda57d0d68d54cf453a9053d9e3e1d4c5a1975544c5c497551446c95920ea2dd8a9924a59cb3c7d03cc8c55170a59ace4415367a2945c690750dda2a58a17a9a9a449459e0685ccaa45e8c554da67b610934fe0e8f8bd11b03a182d4ab236b25667e1526b38ecf1f4393b50c73c949fa071f5f858d2661d2c628a5b5cd65fccc29757c0d4c62c9bb3989566865a42af03575463f039e85ed2cb4cb439e97331231374babd4c16d4bb38bdb6cfe2689))
(k 7 10 0x8da4ea889b9794d20e4d98ce7a59acc08ad15ae78f89f225362eaa4ab51e87023cd645a345654544aad5a64afc136bf5592f21c53cf49ec1d3e15653c7c5cc944d94eac89f5ccf68f2d04ca46c209fb3dfe4e5fd2f51ca918659eba6ba8f279e92752ca9a8e6be14a99295749cb715a4caf62705))
(br 142
(k 7 11 0x8fa241fd5a8984bab55f4484491345ab4db1526a2b48936b345f91b9eaa44fd5208b62556524a8abe6b56c567a112bd15b1511a126593baa6262b56109b23e774ccd411299569b44daa59a6115221441e871529291aa57e214a922a54a6422d5a54af6262772515f4ecd64ed5340d2544d0c55c7d9a8108f8d8195529b2259a13255cd4bd1524788fa765e9549a9957f79226a22265ea7c4f5365faae2a91)
(k 8 14 0x12f1ad23510bf9d90a0e3754bcbb23d53451122f4552050a0692ad16448ab40afd3b2d2aaaf97e978ab147c5dc52f17a2b89da0448af6ea49e92bf928bd4ecc7aaa31f67a48ab5ecccc6aab43838afa8671a0e25a459a441cdb590da5ea46ce2248528454d168da46925d1420829b5b897b8d434cd3510b495c92d4cd351363093a6913e3697a186929aae49a95d4d492a8d655a6b056b5ce3b8856b8ea639e6acd06d26d7212ead66854e7627692b9308772aabd48afe7a4b499a4ead25e93b1249cb2a5b3356933ca849e2cb9ccee275044cb4b64bd2e4bc2e70b2d5682fa5d6e9912724499a884956d5196916bd06bd6d4397897e9c9339c0da6b56af6cf3515a5e8ad96a6a4d60e5fd712f45b972a89714c97b2d2e6266f2a1c8eae26535116bd0bdb9e355593d4e2715)))
(br 138
(k 7 11 0x48afc4d41a4ab50c6e765c491286665a446ee291122aca8456ada4e923514a953277335c48d88529a45515fc1c206ab13b71488b951491a8c945693a0d2358baad49442b55420a14eaa3531254eaa38b13b93923a3c6d233d)
(br 142
(k 8 12 0xed0ed42d1442cb441481236a9a2842bb65b6113d42a7e9115a4f8afaecc1ab4bda590220a99096a98d52971a2a9e495097c689b2a925154d641e0a094a59e9842a8a19569682a05520f22f64e7f40c8297eab0f22957e27f653552512e34829072771f2ff43a593548c818952973a5d4957e5548d44afa5a224afd45594a89f136a9136ad25a41eca2ddaa50e6a929e44492da8a569648cb6ab447d0a206a1a468992aad7e4ec15abf479456b98c6a89d956d523f4542e049a8aba285faaed2312488f73b1c6bda5951afd9e7ac1)
(k 8 12 0x12f206c34514517a409f5535117e1372f156bf3e8555cd4bac8979ac9d956bfa2b044e8d511fc4a145ec958241c5ec945c9571f40cb428424ea2a908b24d2f3baa69da286ba844e9ae50d145098948d467a54497aa22a55114a9fd154208554d755148cf63627491050a3681e4481d8455976814884f5231b54d745d828995573e85fc0c51528771e4a113a409427d08f4e83fa3ca2a55489ea5f4b0bfa9ccca394b9e8ab5c667632678b48d464b05))))))))))
(br 94
(br 136
(br 96
(br 83
(k 8 14 0x4c49ea627302acf4a5cc61e116654d498a7b2326a9ed3e8ee314f9885cecf313992513558a9731718b6c7c58cc637690a19e89adad3f27a509034d1f50e21c24ed7355893d12654d3339dac4f6a6bb4fd2a13f8da541548dd752b6d2a22d52b1d12a32a0e7d249312467326ab6a3a98b8c8e84ad456d13f5ac767a5466b1b3cd242acd546e7a496d24b454c6596953bc975a4cf44b46ade4aed267a9508da3ed59e91fb488fa545d9759eb569241b688f8d721e921d6435d4b42ee43253e91f1aa8dcf421e4a8fda44296a27eb5a8a43498ea243d9313982c66b31718a888796d62952a258cd63699135908a7a3e929f426b0f71cc69635c4b5aa9adb42974f9aa7eaecc67b29)
(k 8 14 0xd53faec4d5769304c5c694db471a9e44e53355ba6483877a3a9aac52224883c859241cc994aac19291081338a3cf471a7ac94891b2f048b25298fc844c51f6c88d94a1d5611a8741c6b93d98ca53e83043b557616cb549824c7196b2389add3227a92a44e305d418fe4fd0f071254896421dde1fc87839f49f84f929aa0efa3a0ebb4a4fe27a3563b3f43c7d5624a590b3074a53e8911d2450e8d93f5a93f23e83d249e86ba262677d4d7646c71a656e4f4ef4fa5427f49448d79481e69294e3456e9294d767a35d134c65a16ee327b1b27a4f692d54a89ea3694a1c3e93d98adc9ea529f5a88953d951ae6a841e42bb55a44a7cc64aa1))
(br 90
(br 148
(k 7 14 0x24a8fa2644ca60d7929518fa26a13b9252a31f44d1228c975f93516999d8d2d4fe0e071aecfd4f44d25c0847e9b3f4d549d49f492aaa1d4e207aaad7512107a9a7e7d102836c91f149aaa1e83106d74c9250afcf65b5329696a7b3f0815391223f2f1d289d3ea24bed35d50a944bdae10687a8e3e898970b725dd297b5cae96274a9e9e28c8da5c48e1e995f8b12867b31)
(br 141
(k 8 12 0x1d3412aa1335d56ec72f12a55526536a73b1125f893112ab589355565e12a791f424ea2a574d243c89a9c5b27484bcb1a4d546cd34a8963353e935156d91b34113fa6aba1326ce15559ada42652625f5544d254a05f9e438a66ab6901d5d551575125769e20d7f4948c7c15620d7e61186559c52a58cbaad3551635d7485ba5429f2f5ba840ef67508a7a7e755a53574a9cf230c48c979cdaeb71674187b5893335afd333109fd455d52855b5c41afd22474a117e558f248d1505f9272b5d0d7269ab7544a469224c97053d24f2226ba1075543c2ad12d7a8a9421cf2aecc5d33d)
(k 8 12 0x4d491d2435c5f9f5b22fd12284f32514629d27071ae3e8a13c8a8cfc50d05124cc4c4894f508934ccc49a8b3cb6762de462ec91ade7e096cc532b727a4f49edce469f25dae13d52a627923a4f662b12462a82aa95313cba54e1e49e9356c8d74ccb428cb72385b94c4c9d27791abf3f899cc508bb48854525293153e89348a84f20319ae3a9713d398f6a713fae92547ea2a10674ba4512d5083c752a41c7d4886bcc4a591f32898a569e836c88310e4c52a4c48fa635d0cb353eac411f41e6a7d4c52a27d06717487b0c2872465763e2c4e99e8b71de8721d4414c8fa0d0e23ee953cfc58cb512ab)))
(br 150
(br 152
(k 8 15 0x27e54e2aaada4718e3153b09c767b4a8454c49d06e30e3ae93d456a6b0e045f89528ce369429813693d07d4fb8d1b3cb24188b10812c52e106a304fe26c68b00e0420d0231368a727a32887ac7b149453cf462a31154f462332312ea5d0a27a2b73d6b84fd55c7471553aa2aef0e362e8eaf89f2c7724288b13fb93aa2a92d4c2fcea17e8b1d485aacfcf2b9058dd52a46cb9aaa2a992be38e8e51ee21f4bf586ce24e9515f49d4658b8eba49d472e2c6d9c7197e93abe2e68f551693ec96a62e67ed9)
(br 158
(br 92
(br 66
(k 7 11 0x529d47f106a71cc2dd4a0ba8353a2415d6e2247520d561fd462252e079459d4831063153d545587b1cd6e1cd235385718c538fe51cefaa9748790f779cc89c8d4620c189fd2e590772e8e6918ef20d2e11c81a0d4e6b07b0c51222d562ac894b831d4c5d1063b8fe1e54f230c611cab208ab2ea254ad7)
(k 8 13 0x22c459c41d56b9fa061ae6196e35c8353a24c4877142e3454aa142552aa6b9754a2a638c94ca29d0728c35d06511062aa84ea9f3f8a529c8394e9f14e58c8327caa05258c82a73ad544194e2ce654f9ac073b99ed4e51d3ed722a1f94aa1459151ac571ae7312f8993b8aa7c94a4a35daa5d1ae43d7935e4a650a13f8aa95d4ea54b9e427c144f2a71ac4fb5d1620c6b5185185d4b88b0324b1de58819289fd3e790ba25c0c8527f4fa841429f3f844a465187f4f9e4b9d8d1675aa897224c589759ec30318b539c6cc8b228db1aa943538a8a325ca986bd4f1238a7c35a24c48ea89a864a6d))
(k 7 12 0x753542acea1e6dabca24b6ca4b69211ab6d295c62c2bc8f2a5448afb5c2bf5504925ebf534fcf2a594a84256da156a11568912917ee3aea7e46c44aac13ee3418bf4491ece14791afc89aa8bf0b244aadae8523612f55a9a7e23694a4251ea69fd5471d9c8e25c1dea7296b9e54ac9))
(br 146
(k 7 10 0x28ee32eb53518c5a76e34f9420894293b28f953cb8c42aad927d0813c85f8f2e302c9848942aad921f441aac3eaaa14628f167d11355aeb8c718e335cee38c616cf5144d4db2a514b43c5f9af2f14dadaaaa8d1e422aac2ac21e6eb270d70da9f89d5c6baa2aad1ea6b9)
(br 137
(k 8 13 0x3eb651d31650bcc50aec528a15b88e859f234b41b649ab25464d4a12249ab253ee311d6c9414d5921ae50a649f9519ab249ab64e659ca140d4c029b533ca86c3a5529791b2a554caed5c4849952d36aa2aa116c9529321e53f279aca428d42d510a4c88b10a45b5ca108b42a656e077aaa0c4590a3a8d6c95193516731cccababf5326a42912c92669aa0d2e27f552c697cd420e7530b511293f91361528e31da44a9475aa89fdc563161b1ae367107559a9e53eb9)
(k 8 13 0xd715f9da9658e7e2c73fc891c4feea90a969f282a5852a867e891727194bb68a35ad630b951cfc64cec6cd2c8e0a371b64992e438c5192eb9a3974a5a3a16341ae68e47c88bf0d5a3b0c4b87f368b0afd0aab4495f2bf3b2ea52a6b4b1212da1d69a7952a2a163619aae422ab9224c6266839faad3f670a3649ae27f6341983051b267fa728e51f166b94735f7b6d2e8365c66a858ece50a0d734728ed7c893b0b3dd5c66ad1cb3d2c29ec73f448834ec3f94633d2c2db21419356183c94b911f4c596546b927eab4a53f5b0852bea39d97357d57a388ea8c4483fa25922d67f6ca7e960c3cd55dc1cee52276a11462e9154fb244fe3a8955889285ab55)))))
(br 138
(br 158
(br 92
(br 60
(k 8 13 0x48cf63a916bf1311157e1cc63236359edae3bd6e9724616481b5cfe28f23358831fc2b8f63fb5d120a9964830e6d7a79ed2e20ca39d454e4690d543a9066b28e9a94f29f35b1cc4a494f90b5d16a72be51d234beaa57d232bf67247552c8aad1c58ebeaacbd233593b15f87aab4f2bf472f620d5fa7d8e62a312fd3b32a98d62a6a39fd5b4bc495333fab697964539aece16f2314f77cbc91a5e45aa9234cc97bbd2115f91925173b1c8e8e97e641fec7616b8cc9d457f33792a657c9720c8b634ce629f0b20fe8b3549a22c9722835de44ccf61f9b448dc64847e550b6358e24b9153e1fc51a44eaa1)
(k 8 13 0x151155509fc2435553a0e8b0359629f3f91671155539072dc6b4f881c8d350d650c85161fc298fe39ac43d9e64f9ad2e8d16b25d1a2844f883a7d624325c21a8ec629ca11ae3bcd6978d86b98ca997753e4355459b44d5ae268a9d7cb3abe1d49b971532c3a92a77926d544f9476b12e1aeb1558249de719ad3e1dce341d47632f231923b5923486ab512a8d717e83cec5595f8384d5fd1d2345835e8eab1de3597e978da441228dcbc1d63645afd561ae3590491d8c187a7c86aa8b2aaa38d71b53835c8435a4498a4648c8763123aaa6287a2d4685))
(k 7 11 0x38c4bd4f71a8c718d538d2238e62a104b9ae35d16ab4888d93e2ce6bc6d5691c4a241c624c8d33508bf224c298530a563a142459672ff16254a1226c2ab2465451d48ebed51561e53e48d42e328f1b48d241e48b12a9f08b4fa62a1718a18d873224954c46b9352fc5fa0f8b20ee333871d54634585568ebf8da4556c9))
(br 152
(br 95
(k 7 11 0x59d03aa92a2aa9164aac4c98729085149aaa455636549146631b229251a45c65cd54ab75162538bea6b4f0b979a3ab3d4c5897349cc858d3c49d4653b8c10a470f340a074f518a494f8194cef4bae6ea790555b2851e52a2145b9e53210eb12a654eaaab488b3a9f731ac53a0cc34bc6cad9492e832549aad76f640c71dc69e17338e9f711c63c8babda1ece2bf3b206b8d3c1036f5cd1f228b)
(k 8 12 0x29cb192e2927912eb91b2956b95d4d54f4f2c27185c96f470bda2e4ee31493c8799a932a7a785c92f4f13e05f4ecf2534bb5c524ef135a794cf2a7588a7a643242edaed9a7aaca48efa7c6d2b75146509b24c8971c4a114955a5428d06ef0f228d722e66aa70a754ce626549409aa41a783c91b4c972a73b95f4ec57eeb27155938badc5559da1dc76705cd0547282a3b5ec22aaa3c0cc32366c91b4c95f12eab30d73630975c929354ab498972ac9f41b5e9e0b4d76ce2ceabadcecb58add9d6bb1813e7f4893367aad04122c95595593850b249f5bd3dc72f))
(br 146
(k 7 10 0xa31de276e34a53e1e45fced4751894984909695272a79509f4a8891a14a725c27cc62a347aac849d942428c694a8d162a73351c17f039da8f5517354e8f512aa5f95548d47493cae44bc871f4aa9756ca92bf156a11c69f338e32e4750c36a972a10b4d3e5e9da8cf21492aaa35fcec6b93e55542438d75557e1aca151d051691)
(k 8 13 0x539aeb9245622eb4751d042d26a6535113238d1b6c9512c4d926753553e89f13e7926471da46b91bbd96bb3d0471a375548818ec635e374115fb1a8f51075c2ace14cf613eb771d55732f25228c53afd2f146307512a7755fa5e7dbc85ca52b16b83ea641ccab48b6443dc6b9b3cd4a381e6a2b9948bf2c51b1ae5bd53b3d1e6b491673244f975b4d24648d7b9d3e6a38c2ad9255d675ad722accf750bf2c5124c8d75ca2e822e422556605728b08b6b973093b9dd6cf35a38ba95355d545d6a7490a32aeaaa4c745897f29167c38bc9e455b24c08f2b9bacd676292b914f54ec2324a3ae66a59e821569109f3ca82b9a4dd41224fd252e4ad8e6707))))
(br 144
(br 146
(br 69
(k 8 12 0x17d2ab61036d564f5b0ba9e4755c841d45921553cae4a56cd3c6ca26244b993d4ca98c955438eab13a78b953c5d6ab5393d04a99731aa0bddc4da54eea7910aa55cc3e9f3d16f5c9aa11a235464fd55c628cc3175aab8eb60bfaad3caab8c1c727aad6ea61126c9344889f3e87db3a3e509e43e89f488bad4573550a7ba96ea5b9d1c0fa4894aab15356cae27a7936ae742091325565ce8435d565fd27563643c92252d4c1b4fa17e894894aab28247c1d4f2a7b9ae6eb3b)
(k 8 13 0x4f9d285044a5cda2ad0a7d10ab0a941427510650cf5561444744a44295b21127d04744a44a7718c914ad91553ea4557750b8cf428e7a755c92214d3aae50a13db0ae44d6aa2e74a3d05c9ab79366aa51c2e53ed9b08b3ac2adae67a6d0e33e94a0ea9ea8c59d4b9ea9c44a7a975ca170e244a516152a04324fa48b8c3a889b08a9ab70f0a774a3f739e89da1eb9cf6920eb2faaae6ea7914a2ea972244f947519f4448671025557231ba881226baa56c851ef2caae4b89331ee94528a7a7aa52a662e8f730eb555cdd4f22e4ae96138d924499c5a6aa9a8c59d42e53e25d28a5ba9e52351))
(br 158
(br 72
(k 8 12 0xd714615542d51426a8ea27d2ae30ee0eaab4a80a6eaaea5482214a511b288f295b093f46c952baa550b246b8a514b75326364741d6bb510a8b5eeba90a8b5d1fbae242551641e7f7955a247191b4295146eba5848f8136ba896bc6c4fc8b12445a2557a5528891ae3c82eaad6144a9435cba2ac5d448e33ca56ea2375d2ea796ad2431a7e51846f0247e7eab0fe9f28cea53d415453f077ba8a3d3cbecbea454d4f6b903317754fe8e5d52f7917e2acae27cee29e9f2adae7527e55a16aa35c1dd3e7f1aea39464f9ac8394635d47558d74f9d66a25c4b95f839aeab0ee4ba8daab9)
(br 66
(k 8 18 0x23aa729e48c7639c6c559c4558ab8ea24558234f31b2af021474fd131b2ae3b5507348c8e418413b91b0aeab1478d91c20e367f4491f156bf38a94a5adab085594479ba8610bfc0924bad86aa1dc399568952b247990643c83a787520e4608e46d54aa8209d40e323904ea418cc95c299edaf4f029904eb233cdd415d073f4590335d1f20755448f323640d065d07b6b9074f224b74b81af3b47d169fdf42253fbad255629c7f14e0f3473aba46b28f1f21ed51d261d1638ccb94f2f9043a9c438a2c359d253c31bc9e6ea14ee99fd55462fc411dc51d46712462e8ea3b87b1cc921063995c818a67b1473d89fa0cae471aeb73ca9c7f28e1ec31a2d036b96b8fa254ab9)
(br 54
(k 7 14 0xb12242e2ccb62412ac1f8f69f458459074751ae48e99229c7f25c1d54e0f68319475519b91ace94f9e5724a41e4eab958cd43a7023a4c98e820d460a7de6ea7f22d3e2ea7f4b9e47990629c6b4fa3445a36a588b9fa84a5a7e450f28d89fa0d462aca30a327c8a302a727cf24114eb1459d57355)
(br 60
(k 8 15 0x4742c29fde68eb91238da5251c5391572a505cd1d1d9a8d722c35d06750ea8eba439a854a38d292f2caba4b0b222bf875453fbcae6aa5b52903ab572aa12aae90a5bcc8fc3e6a20d3f34ac3b1751aaae7aa5511f51d46588d75244592eb9508e90e6a12e48f9ae2f2d77483fae4735095429c51c9f0c9fd7395528b9129316e9529952be1cf42c8af3771473fe2d7255aae341554e1d40754e44947caa96360a76b832a9dc66ade54958871e55921e61af4faa8ca29f713a5791943d8238b67b26ac46d4a7a47b9b88b9d3d23cc8e966762413aa2c0d708e212a9ecc30ea79a263cd136badd16a51472a6aa9d34f3a82aa9cd73d95b35d135b86538853ef3551941c4aaa5162753fa7c718ee3591f3a44f8ea6b30c35a3f47458e91ac62f2a62ef34741a8c43ee20f74faa8ca2a2d76a83111f53cf6a752a5d7375)
(k 5 8 0x1cd290fe890fe58542c9528aba5055aa8732ad4b8d)))))
(br 137
(k 8 14 0x3643a69636825ec35353caaafcaa8c9a7adf0e1e75353eea792aa24f55ad8bf5cc3a63a4a4e9aac1ea65c4b98832fce9c3d569e8b0bf529555181dcf3734f95b8f85cdc5730bda8c9f41d569f510e914a89ba850abf7353ce6193351122449f2a2a164d55c62faa88719141fe4f7d45d542988b36cd5734129e5b561a6941536ea36452ca49aae6a33326a3a4a54d4438a15b88191abe73a98a515b3243adc5465c53f3516e2957e5885bd84d607741a8db3555c9552e5ab3f)
(br 143
(k 8 12 0x524237492ee7620c2c6374997848a2455b66ea4a5aa50497dbc24512a4c6c449b32952d743a5499d9499f8d946c51e7eb916f9da5212274da67fa5528c8a9edbacf3b2cf410d9c88b1a4cfeeb4d2f6baaba29a5a68f77079a8f755fceece16f2eeea684c8dd69b3b1c747b9947079c8ae73b15db9ddeb62eab9a835b2de2e6d9bad36da5ac2efa3b5b0c0539fcf2b941e0c5ad46e316b325c7410c95d92629cf373a7cd438c5fae75b9a889146e3112972fe5e224bf9f856d864d6e6ab297290a12e4eed52822eb7ba38bdd1e96e39385ce365e6835b52c5ac2e91277d1894daf1e1c63275144d26cf2fb689fdec6cdac41897e8ed64fe96c306ca829fae4d51172941e0c2e4d59a8b946e837315128e8b519072f61d683272f74755b8e9f55)
(k 7 12 0x1af4d21446d2b955d406153d06e629c9729430a52bda157f55282a58559c65cd042e68327122aea9b33282a3874aacd59999eea0b9baccc4a5d25545cd2f0e2c4a798153d69a3de6eb353c9551d26b8489e4e9aacd45c95571ad62aae3a9d045e555588d75c8baa24d92e683474594929ead8b91d25cde4b1b3cd452a6a5069ea48b90b9c5906abb3d3462e8e10a89619496ad567f07)))))
(br 108
(br 146
(k 8 15 0x1dc3ea1d0a21c41974fea512938d0a2e45d1ac873fa7c71a3a8397210e38d3f5d15640bbd06a32267497e4cd535c953448a50a59aae451d46e312e4cf6249d4eea4a5552444a52e408bb3a4a3a8d061c72f44a96ba2aca99cc28e891129a92697dd444d754a1f44bdc6894f9fca395d93a8c87512522661de5f295287d4a53e10699a06bf5599c4bc4a5d35107d4bc5b876d285133a983f976839add54a25e83ae4a5ca48183add481a149ade45ba8f31a5b8d3e28ee30e3bacd45c90a4eeeb5334a52c8eafea72708343821eaae3abc0d46792ae27e1e8b)
(br 152
(br 154
(k 7 9 0x21e4fa644b89faad22236ae99532bf0be93fba955561d29f4ca0c4f9b7488a327d061c61d4ee9f25cda52d13c088b25c51d06296e34f94b296a7c3d2e7913e0ea79a5a369fa46eab9045d748327f75559752ae3695)
(k 8 13 0x42d3421d279fd7427e968d8bf5584fd2c7197eab46cea38c5588571d2c4ac6c1328571c0e9a27e4fceabf266a58879fa5429e9f87a9619c8b42b8ebb75052dc69f3c839a8c2c74b71a7cfa59d232ce6ba2648d7e3f1567184727d72594889343c38d4638d3f4b0fb03091559733fba91b0a9a06915faac518ab2969f4882fa44519f562e31753e8afafd637d0b1aeca49f87738d3e40c5fcfd166357548ae4ea1ac2b9c6399dc399f49708191c93d3dc639a8c9490f0f34b20dc69f146458b3afa6748c6ba2ca31aee941aac45927175a7cfd464bae50a106428d7043afcb3b1ba8be9d4779ae22d7e71aeaad2b55))
(k 8 16 0x24d2323646cbf1dcc5a37bd1543e97e55972a5a3775a8cbc52aa3290e397852d453f94d746b93f91a534d2aa2e4e3a58bf4fd4b94cd42a251b8c77aa93ba684aa9445afc9d951a5a8c38ea25464eab2da4bd4b29ae8a5039a5d62b90f23a567a8c9c10673618955cc2448b41afd571b9a826a8352ca44d45f8833bd5546b90839382fd468322cae17e8333848d22bf2250eab9fc7c8e91d9f9535053f93a664fd4d15d9fa955594c1c5566a5045292a585062dd3335a897524e0b9aaca69f35a59510e6a7cd6662825066b6103aa448304191d0a48d05462eaa39aae67f13)))
(br 146
(k 7 10 0x892e48b206a4a669a9e4498b93a935458bc9358127ac0a268b1065c8719aeb94f9427912e9418d55a4887458ab0fae31c64d626b94f88b1723bdc679172755181350638b244f5c679153525c68952dd42fd56295c651ca9cf53317ec9625121c64d55455a94a3a2e935d)
(br 137
(k 6 9 0x12724f3526a4ca045dcc99e95328e4ee314617e4fcfc14f3ba8c9f9f9d6aa1d44f89f3add425d2751897dd5334f9566ab9)
(k 8 14 0x2e42b92e791925c954bbd2d1b27ea39af23246624294bf2555faaaeac92665f5d146649325de973511b97a3a25e9fd75aa23648ca55fcbeaa4751b9ad2425523a98b93592f46ece09555b2491abe48eeab9aa94b2ef2317230c3fa7e1f2f46dc64bc5554a1d4975cddc12eb92ae5e5cc43a5f558dd9d7e3175f1566ad3c87cbc3d883529672cf2f53d2e2b6b3cbc48ebb4f55c6daf3d29e5fa92142c9525c62845fd2636147751633f2464bdc7495c84489faac53ceea35cdd4ea2fc4bd3d41955a4aac20d492a861946b11d53fbaae66a2fc524aea324e438bed7471c9eaa10f239faac25e9250841992a4d55571b4a93f5bc5be9252d27aeb8c20c7725d864f4c92ea5ceba9ea25564bcb4aab495fc6d4a4d49ecfc53d3dae94f3cd249da929f858d3e6a2ac2baea979eae427eabba93d27f790fb49aea25ab1f)))))))))
(br 138
(br 100
(br 152
(k 8 13 0x568bb9eaac1e572949469709f5185d9fcb7a7c459464a95c9eb166755d1c499420f234ae497c6c56a4aa14b83c93d35ae497ca53e41412691509724bd2129d3c4aab4be9273d55b5ca294227b2f55841cbc5444faca8397a8cee4f4246cf2f2a21027f1deeaa3938a1264264b78707f50aad6ee310225c7722c1fc8b1890a48ae53246c1acda1726d458f29906d1e4c64c82ba0c8b8da5d5a097954995b8adaf77593b8c116792887910a470f34f3887548ae436922968952f21ac83929d4f21ce3c9fc2c9d4aa815185520c6c946950e20c6553a8813fa2c15cae9d47faaa4556bf145938b9af85d6b7270e30f2b9b1891596a32f9a85195a5464a13e77b5c9c27dce4bd7ea713)
(br 164
(k 8 12 0x55c908a3091a9aac28e4ee3071c86823cae6ea54c5cccc2e53329b1889286e34a65a15abf1225097e2452aab8dc1c428e33ca8a2e27948945143b9e242851741908972042292e909e422a428512e3650242d14738f255556915fc94b388562d7225c45aceab8d8a115a6d2168a215530a3d9ca155c6e0e2b4518a098d5ab90634588b488feab5f8254f2a092379302c50c2a112242841246ea4843f916612147956d9dc73d)
(br 148
(k 6 9 0x519734f276485735b28a14545d550a2c7551075cd6ca7aaf45a989f0c5a7a0e999ac4c5550a25d5741ea69ad0c2fd13a98bf1414bc4d7325)
(br 160
(k 8 12 0x25e51add5715a558ab0cf7590848c9d35485634b547071064f9462cf2f1574f5f8a28ab48afea6085236ab451ce5c923512e253d27aa9ce8b90c9425d7253ce3155a7b52b9458449434529eb9ae6a224ea329e971477d045d3d46e324e3169e2cf6397d166a11aa1adc56942a312251b8c25cf61579192e5524b2d518a118a3aa345fd0d16b915a25c12e8ba7adca613e23d9d550aaa13b9cea71315a50856a2d72063c4a2c48d4556312912f71b09f0938948b8eba27d1b2e48da448de242ae8b71a361738530ab66a1575ce26b924444855862714285fdcef37511d389739aaf21fd790d25c9d435308a3234691168dc750aad13e568892b4d20da8b0da892be57e26855c8571dd1b48e26a73d)
(k 7 13 0x53d5bc8aba244b9aa8b7286aaa7a9f155928739ed14aa95550aac5b8122471ae86894f8914f55775338afcf535204146419e85bd0eaae313e5184ba14a1a8f25aaa6ab93c859d5b2e34f9ac4c28691ae8410a128ee2c520e8b250b727c4f9af87a2893a8c9f71834dd5355c94328663555573d4588eb8d450c225e8a15592aad228902aa0d5fa292548a842eb139aae6a321)))))
(br 92
(br 148
(k 7 11 0x4bb5d0f25a48cb7389329f0976b92f4b5514fa1f8f21e5453f7b143b0aaa1aeaad0c35e87ab458b0c4ea3212464856e87921242b70b095627234fd4c4f86b9aa35f0640dad23589231024bb5c4ca4b0f5fa43490714f9134594f6a4d54b94355ec6545494c61f35)
(br 144
(br 160
(k 7 12 0xc6b5c1c6e4a3a9f2340eaa5e549b5cf45b8531fd4653d734b89723438a453f13029e93d555b3d09fb397fa78919229f25ee7132ad44569551c427cda488635ac29ea720d550b751812ea4da384b96f430c3d3e86a7a992771ab67a18caaadca796731975546ab479294314356967baa8a29f75b796b1433898b81d5d1e0e05bd56a7272fe13f2315ab7aad3c40d7e268b)
(k 8 15 0x10f21eb71af2308b358f21ae53d3d3d41f420f29729d0758d1cdcb5244da9b093d44c5192e488e3a12c6aa1536e5552add406b92cb79ed1d2e2a6a1a8f614f9a44f6f64f825d7e83d1c9613e53cf646b1147b0a04f254d7b5a5551aa92e1c54f521c6aab4dd4a196e50e460835a54f3d41c4f1126ba39a42c26a99998a9d07a38a394f3d91ac471ac22158d17f87a2a05162fca1c4c58cf49ead689a441f48d28e91b095f5d56355a8df414740a0d4629db96a4ad4b9b9227a94889e830f679e856dae6375a7c3c56840afca7b08b095aa79e8c583d1cf256d4f3cc0b198dbc98daeea167a1cf6a70f06b6b83c94cb0aeaad538baa057e06b539ae6917eb19e8a7dd44fd844f961caad77d2c25eeef6983d1d1614f6b2d73d1e6a7c4ea335))
(br 152
(br 154
(k 8 13 0x9f29c25c9f50cbfb3897adcbc5397f4f1621625fa052e2b4a1d3d160aa56a5cab0e29f48b5c27ece25c9ea7c5fa7a9106ba4497bd93e8dd04b58f3699786b92f7d0bf6b981b38c7e0458dae821e6e743a7d8c5192e18d6b489975ac5190ec62e651daea22c46b94f3d10253d670b4e45034331afd1617e531545193e710555397ead3cd1c45ac628d5113da1aea50c9a8bc08ad15a0aea1a9dc6a3b585898aa31c69f13e5b814517753aab4f30f)
(k 8 12 0x2c49f0b1205ae1323ccbc1547997a057e970aa0555193b505634f40a9c558975193d162976b8532b42995aa303142a833d53d1c4f5623c9462bf0f05069eb11e52ed74090f27d6e56c5325eb3d8459c5748932bf13e48cf68eef023a4ea325cc624e910c63da5cf238c971de2b54f5f1410e64fe255a77ac4af8246c37d11741a7815a6d3ce2579b2afece17e4fc9cafa5c93ade260ad4ee9eb70972dd4e67d7f479ed4ca795a16f437192d5942a8fe55d06ea13251dab4f0794b93e22c792054ead5894f12e40ab499175a7896e7f02aad043e8f24c8b49e551a3899228b70f28142d957f49))
(k 7 13 0x494998b716f632aa0bcb1a7ac7234ccaa2ae3644e5aef1224b82eb55a1a2d5a0ef91d8c8b1032d51907588ad12d4badc2de4696a8e27532c60d6205476338e862449704bd9ec6a389cd4116915589aa2ca0cb52e1e68126a91246409632468b48d05460911e53e4bcd44b93e24481a0c1d6349))))
(br 88
(br 148
(k 7 11 0x4cc554f245d0c3e89731840a5cab49897b5d2419db0a04938e93f5317625c9327daf35123a78b4d168611db0d0c6ae64f223a6b9fc8ea5e3628b5f264abd24aaa3b43a8bbc1de976b88124e3a12620f613fa857641c2ea46891cd3f130a16b89ab5499539352a69ad0d2f14313b084592e814d57f31)
(k 8 12 0x912ac6b25e48e8639a36ad1862449502fe6696dc4ba7d4086b0da8dab4409f5df492920f361525aa08b22479b49b36128a506eb4940848aac3482e9a55769145539415589112e839e5ab499e840b66272112e778810a6d51165d5394f3133d5a88d91b77a552205d4b85d538a739c6ca797eb0a04f22267304898527569de26a910e72ea6a50e8e8b5faadb251cd714e6ba4229c6bc6eea3bc4b9162ca9dab4f0d546d2e49c8121d564f840984692367953ab41e5025583faac8156afe9229c0fead539cc15a6d53b553331))
(br 108
(br 152
(k 8 10 0xa997e92b0e7922c5f8bf2dd3256c6c4b935b38428614ad15ae1474f09a906ce97d85de585451465bd4e267303e953438ee9f10ea3b3a4e28c56a649f5bb8c11d0e51d350a3a3a6a4d6e27148890850e8e5551a1439cb0d1cbacd57e5d48b51a450621c5190e8325e5193543b8c41846ee2289c51654cb0cd522bf56897955d587293ab42ee868316346e9eef1473b439d08519c446d0651916612aa91b8afd2aab)
(br 164
(k 7 10 0x4fc3ca292357242485268d8937184bafc49d2db389520e864a45522d2d3ea8d03072829481654681484faa2838d4638ca3085a3aad7f4148c94a0a6a2acc2122ad1f6a62831d1f49711b55a457e0fa81135ba9549aa527907d40cb546ef)
(k 8 13 0x16ea32c65fcd417eab38d1b488850a362d84afab68b2f0a338eba28ea70710224497d8c5dcb5562de3646e0e23aaaafc5592f4fa242dd555f946ad71d0c8d92f3492251d1b2aa5dd8e8a27cb3a5e671468b81856a8c28ead48afea725045ab6a6045d1506a340856adc5f906a371c4c558511c4b0aaa854f8ab27c55a5e4a27e0e43cb708ea05471341c20e23a7dc65599eea1c75514371903613c84fa1c569471341c28a81a39459d84f9566928e43d16832545c8424e0ead935554aaa659da794512e2c743519045b8bf558a1a2d467128b9133a606b7714089aea444e66a1e06c24bd1b4b4aaac35d54e8250c27ec27920e2ac5ae0e9fa1a2e4329)))
(k 7 10 0x12a2ea4471a24a1ca45c4aa32b490976acf43572b613488115ae3988a1d85554f4206c265448ae33d6ada4a1ca70e790fe6293b24a6a9a4813c8a3a3441a0e912c292a24b890279b4898c14ed0d3410f276931828e355683aba484f8a2d56870716b4fc4e528b0fa495715a52249441926d513d6adc4813c91394876a0a44944814a69351)))))
(br 142
(br 116
(br 144
(br 137
(k 5 7 0x1550975193f5352c458a311660a7e5228aa340d7c5b9461dc91adce616f5328e8b3f)
(br 161
(k 8 13 0x87073a9adc97129112c94f8a9c8c319fd763252355d7c12f1b55d1c5187f1d4f251db20949e546971888714b1b152528b751a04519163f8a3214eaab9187f25c54a2c45aad12bf09f13e974586bd161e14755d845f8a94b9571b1739ed16ce8313dba9024f4892068a073a98a5b3a1e3611210e8927cf2a511222e536b11654c46d61baa8a8b4088b55c8ebe59d5346ca993eaba3855454d1517232a642a9425adc39a5254e8b8f17f499fa9c54d4a12a61558309293ce0440e3d4608141a945694b812aa5292b49239552aaa9953c9941b38812aabb953afa9517812a7731164b94f8f4488b16ba288baaca464aad3f07)
(k 8 12 0x1574724ea3a76116baa3639d14abb9cf42539946d4a23773aa8c146e8b4911ba3a7654c732aee612949cf2a50ab46ee75524eafd169251d5f988a9a76b99cc30982ab1538d93d55cc420c8e4f89fa0d535cce749b3a9c619a3a98a359e7613f55dfc55dce4662ca3a524fd577f0c38d8a955d9c61cec8d88b55dcd1254c206a655e445195f45c8e6254c57d478d9169fc8e92bf0a32068a1472914a30ed745af855a249f2f63ca8c9e91ba0b0c5866b73a384f54a9aaac8d88b5293e2953555b0c9485f0c27555a8e7e5144d5829faae9629c3aebc559462ac9fa8c31c893d44e8c51941a38ab9fe2c44855dee6a2249f13f3549dcea707)))
(br 96
(k 8 11 0x254932dc39a7ca2c4c12943a042fa4d5707093b99835cca0d9e7a51e6227a9383945a1a9cb888989edad4f5324f61ba96129641ea7a5107a9dd6d22a69316293ad295a2cd4a289f29e822cb439491328b1f2eb315683250aa2ca45d5458fd051227ca74c423e85a2da67b3f135568d71cc41a7c29e7b25c0829c791ecd42054e8511b83a56d224c24e0e8fab455883a153e830839f529228932a96b2ca9ec8d0aa7061b2853c6c7358a568b49)
(br 162
(k 8 11 0xc512e559466507d29692492d2a48a49f4b4a9265c0ac424c8a3ead2589050f45195503712aa2e76322d3f89845d5c4d6ea51e7f678f8b1a24b1a0444ae65fd4e4b4113f4f5b15887d2367123e92a06e215f9fc8c91acb7113f46c8b9193eb1a48559022ad8ca19679ec6c4fa26a1cd491923b1893c8d658dd26c21df251239fc7c58ac69f93f55a36590aa28f258da9e82a90b9c9d230e657e471b2473fa4893366b5da446c9fa8d53a48d914ec5b4a06e212355c6c50e76812d64eeca22e4659449d4ec540d26c214633913752ce4950255d8d1b129aa98b5ce4a5d56389d4c47d13b3913aacfe8285)
(k 8 13 0x10621d16ad14152b0c9991f50c43a0c2fd462fd0b8b9f89ad0d31030a14814188556d2636ab2668d8b1d2d271571ba48b2a8c5193f6b286b711fa0a967f29143948d72ae9229281b88568fb495888dd548da0aaa8ab309028520e44d0744841204ee4957f750d72fe4a83da4839495f8ef8da0849aac5fcccb1d2c22d7f3f98d4c3b86bdd512a49331133f558b15945552591925bad0491cc46b88343aae362e3252cb4913fb2cc4a59136126620e892fc9aa0e7eab2a65594e4953d4489fd2425d7e539af31b2c6ed2a9))))
(br 100
(br 144
(br 137
(k 6 8 0x1451c64a6860f2a327ea707049a5c81a989ea7ce728640a5e8a586535f0a5a7dc620f53514ee55460a86bad4cb3d156f3f)
(k 8 12 0x26a9fa7c51adc2a663555560ae8b518b09f4952253f472a62b72251c55dce4609355d1ca9d7dae157230fe62b5c8d8a355a0e8627c4f9dc4fadc214832b53e59d4351d1dc73112ea888928a9fb38a9153a3a5257ce6970429ce8a94a7ca288b368954288b25526ab6b87f2ce98a8c51a8618e44629474fe3624557230da0d235e92ab428ab56a257e22cb71224aaac2468e938853c8ad4c67e51e7659e92a32ce12a41a1491a3a7dc73d153a39550a752b086d3049edd4ba84420c9725556364790f3432ea56cfd4647c8854cfa047b3a45064aaaca394952d473c8a49de7ea3bd84192ead0bf3f92e71905254beab448949242aeaa20caba39551124890aaba19351f49ad0c6ca7b55a5b8d3f07))
(br 164
(k 7 13 0x20b6527c3f8c54288da15914889fa8c448a3d8e46bfa082ac91266369fafd4b98b64264fe1fc73a9a365584bc950248cab2466120a81548b2e3414abf3fa6415625d2c952351059cd79ec14a3204778d79eaa6c22fd0520482a7aa9a8d14839514c439a8ece1b262912815f8e32c2a0aa2890a29fa5cb4949c6358851ae7a27d2ac1)
(br 152
(k 8 12 0x47cd711ba98a9a7ebf8291bbaa7b651ae9f04c9966a4a50a5b459d3365c6855b22b2afc5fe7f4bb481dcf29f27ea305fcfd46ab0ab9fc6eead91462a838d3e553c8bacd5323e8bf27b1b16e6b8faab0518fd43ba929828aa8154855dd44d6eb250abb38e32fe8f052367185193e35b082fe8eab389544f9569548d444f53e3e95a46d2ac113e12e55afece2ae0628cab9f88996744d2b652ce6cd5451b16a72d)
(k 8 13 0x5fd9eeb350915fccc5fd14a98a2a0cab7789fadc51d1dc743071568ad2ad455f8aba5c7c2de7e4d4ab96f3fa295750d354b53fa9c4c0bfa1cb6c22fd7ba894306baaf4396d845164aa1d443eb06a65149eb042fe87519fca4253434f9359e8a99cc811bd216a638c3be67452c69692dabd4ece52ca92b67eb72ec9484295271112c1a2a7e2604951240aad164bb6422556a28ab48d028524a27a7b22c7f8d9561acc540aa48d95224ad9057528ab5155a457e3652d514899c6ad2265172291afc6c8e3a891fa286d96cd451c978fc0c4f956aa8a2b14a2ab4772fe3e61d530772b6af4589cfd4741))))
(br 96
(br 148
(k 7 9 0x2ec4c47341a7c718839e87358a0a20b4390a9c4c94347d560b144d2c83a869fc152153a046b92144cfa4cce327a29644cf67f4353adc9f9133e85ad2d139893d5245394b41c82cf513536b9574f4a5cfe3e93)
(br 152
(k 7 10 0xa7544ab12153c6c2a2a9538d7a3d4c4caca1ae24d2353d4ebe35c558b2aa4a6a7a3d8410f1f5591b548b3a9c53a3eab28e51d4f53a4ab4428f246dae8f859d3f53c6cab54cf45895a1b219d634721d562656e1975ae8e8716e57ce62cb474387f459e4a889aa05622c4d22c492da491abf533cd2452d0e58a654ee3)
(k 8 13 0x1c72513552cb155c7c5696f13055ad5254493524d5a1f56254cab16ee3a5d249aa8a152b1226c251692103b49472de9241c6a94939a9cd7670a910b49539472de3657ce6d79e8d9102a989838d4e4f92ca2cf45593ed913d44aa458aa6544b16a953a2d26872123e4f9452a725c89524948f907c0a5b35a4907156206262ad1371d9ca98558ea5aa060e246ab2ddc7430752d5028db5c9fa8a2d48755c7d122b454aec9f20e27e938f843a0686ab4185910740d844f60a50d1f4393d35ca2c7ed28920e992c2449438daa49e88d962895a8a95a64a1533d2d6b19ad254f41)))
(br 88
(br 148
(k 7 10 0xa8aa471a26a1d4c47f4652dc641d5f52d45a1d24538bf16aa741e873f13f83a2613f07a1c8450cc5b08a289fa9d6b4d18b61b5a04538fa20ebb29d120ce8927ce235ca74c9214b6c225cbb35c44932b0a9c338894b91f53ddf662c223e972fe2c5193f1314b53b8ed693)
(br 152
(k 7 14 0x91a8648e8f214b4af95a2b5352d6a35313e518c54d6c22ea9ac852d56b8c4884a9c56a2ea0caa738c9fa392296d84f3692e61533ccb69a4841e6ab2d56d2471a6a6a88d9942b5aa6d968872556a990499464fd1c87718aaa451b12338922ab5f8e31c74748c1cd26a387910e9116871d1ceb5523625ca5e6430c84da28ca3b8d1bbacd55ad90533e8b55f9ae4b84cc6c5a88b91b554ea9)
(br 144
(k 8 14 0xa710e53c8c5694e9f0ea3c86721d228909fa383ea7c4fd1d0ed929a29e7e2244aa7e8f4913f26a9fa5b693c9b2292812d655549a3cfcaa854ec279b48a354cd6f638c28661a5c6538c974720a3a905a494354a049344831946490a3a5b8c9aaad3f070ad53891ae735554c571851dd5aa29cab27f45448194d53cdd6d22ac91b546b8d66524632b155212ac5246b5d16933d18a556c26a91228a716c8a298a813555313)
(k 8 12 0x919759aab428cab5696a59c51ef3759ab8c5f94709ade51a32dd55b4514713e877188151cb52eea3c8d7e27f5508d266474556d0c2657e38c264cb4556c4c103074892e48d3224f23a68a3a47431c71f0e31ceea1ac7f4894724cbfaa77536849dc68dd1c49f6b233ad5451d07bc855e471f32d14ab8a37196755e8a47e2627c99a5b79a1cd55b4106591a9a264fa11649e647193e79127cca44499163c9221166d1a8ab1fccb355155b49))))
(br 84
(br 148
(k 7 12 0x266a1a7b1b26244ac3511ae83a620ee5fd04b89c5316c88913d4993d5b903712ab41a29432bf312966aa4b61a8d4c458bf8d905a28b714a828a52494352e4a4496a81586a34928650692205412834950d46282a8d245fcc60a276a8c7c2d6a343a58b74c67b3f0ab17c49a2caac4ca2ac23146b42cf51214a49214899c53f21)
(k 8 12 0x1af2517f431792258b4111749025a65255f91f13343388186f3130bf2ce89986f31f2a245c968247c45c9489a3e44a348fa8659cb9d0c3ddd64b5112560ea282d2503450ca071a891f9fa1d122a3494c440a2492925a09255369298c8d7eab1568284d702aac94556a6286aac9513410449068214c92a0d0248d23491335b9539a8835aa47315fc6c5851b989474f5ae35ca38393f8988db14438ab49b5c9f88b18daa55d0c8d8a9a04abb988daa6812c2a9a4dae08b6a95f55de4afd2687310aaade7f13918a18524a75350d17412a65e549296873f27e4586292335afca7087a396e52b5e362fcb75e43690ad755cf445a7e51503134493f117070ad35cf441aad3f21))
(br 152
(k 7 11 0x27c4fc8c51a4ca58992b66b6708b569694f87b286c595caf967a584b41a1d47470931a68e28cb5a4e7eb710e5b843afc45947434968e15b5f39d4c10e4b27e48d16b75f848d0e4cafd5b1b1c6898a35f90f132a5cfd6e44d272914721dc62a6309c7554d4069a3b5ea68714771a3ea356891d4c91a1448d0aa30e39f9659a95391a457eab)
(br 144
(k 8 11 0x1fc438e28b2dc302aaa2e8eab2ce11ab79f8710474590a892aa7da3a7ca693e11c8727e8ea328620cbb25e8e225262052914394aec3b877949271de8ac3529470652054a38e8e38c71d9c40947a6d0c639114940a8f7b518aad2ca5d1c59d55a5a4c2ab4d214f224ce3294fc1c2be24cb7b3aaaa1d155a54ca9aec9fadd4a2b4a19c61e871cfca62b481a2904ba94542de4516be296e315fb3a87459f9c54713)
(br 168
(k 8 11 0x15315aa307d4c95abf14728f23519295dc5bd9d475f828e7eb70a5a8e7f7714b672a628d6796a774771d0c2acada487152dae0fb53071a2a8dde51ca3a4ea3091aaa874b71854e8e24755153a3d0d22ab0e24091638d22a30f2a294394a5d7f25246c58329c68a21c4395747718a5514e3147389734088928e9aab55649dc687b38871029724ea3881a293f94a8c9a82473f32dd68aad13fa3a6a4fe46ab5f8a548c5f852ad68751d4627f4755b8c9fca6971f0770e240a8e8a9a8b716a458ad51d167e2872d2e76f096a4b45b9d5d5f4fea713)
(br 160
(k 8 12 0x24a89122ad147778a52e6818f89314a8183d14514a1cb5de83d4c96a4ee316e4fa8a948ad20ea1d8ca9cb483cfd0f4b0ee409c61dc83175515868910694a7e0e2ea8920e8705099329451de3e1960e0ef4b71899204ef50c51502779dc40881a2c1c93a8e28f3f8389fa669222e4ae34188502aa1cea1550a4124e42871a6aa596823723072cf1fa298471a455aa3055c8d0a4a52e34897448b522422dc7232dd3209945ab471a8c91aaca226a6b20ca1adc4a65a5ba5c8f94347d16ab054e5b43258d8c7d4326b492aa8d0224692b8c51dc6a31912068e9a95549e46ab48afc2de7ea58abcb499d8d352aa2decf3fa2a5215faaacf630d7aba2cb1d2c3076756cb4aacfea713)
(k 7 10 0x31e28d4b9f98fa9d0c2d5320b75fd54b5945a1cfc41eaa17f6ba1d4ce3710fe5584ccd4a3146bf778b52369fd160e46ca58fe55d8e4a0559f92e7712d51d345f96e1f54699b894b11b429fc719de28e93c8d7eab2762ae7f912769a9239fdc52349))))))))))
(br 116
(br 146
(br 162
(br 96
(k 6 9 0xefb48ef29ea627ccb732521267d171a4a66a1a8d3c58c96a8a422a371504b8d76d25064e21ca10c69f13f130735da9ea689149349920e628e5da9d5685b88a713e53a145aa86533d)
(k 8 13 0x2d42d4853897240dc451d464a53f3116977a9e5fae229f8ba9d04aa8a542969106735a894e044f9025adc46ccc6ba24c8327a554c2972aa20d4a8590877d0494ae2a0a14504ca55ad6c62621679ed1e437d09f2ad0a5adc41ccc54296a51d4f6cd06ea671735d88328682a681ee82832e47d13e4b976896c841e24308f61eeea2c74748d074104a5cdc407b52a0e82b88c55208928e8330d05712e34921e4a571aba8e4a463535ad449e8d612343a0c2994741a5c3f9412d48541a957e25c2fe8e8361971085649af1f1af4f17e41d1d5655448e7ad72e294887a9c3ca9d1d4f1b18a419535c5413697552410e53a058a5c6930f14e9f11252a4683548aba0c44d5452975525a5a7840d06aed76c85f6a7212a654e5331112226aa89871206537129e818d7a9d050a8b))
(br 92
(k 8 12 0x25daf4912e28e835193f311168dd044192ed297f51d35506eb5126246cb1a968ddd68225cab1414c6eaa4a2c205494d6ca832e30f038d0531baa7ed26254126ba5051468b74d51628f23419035bd534fdd6a2a9075316e2555494f451dc50a5c43d153556e26d27a418a3a8ee285c3813f5ba3aa73d29e3a854efb479edc46493d14e4b93f73a3cd6ea2e3a515207a3adc4f375a895b2f6c943c5554dbea760649e4a59edf6b62fea7270aad04aacd6de18b715a429e7a21ea7629b375a9d3d1651c51e7a14e79a8dc435cc9a78a72eb49a3d063721)
(br 141
(k 8 12 0x7f29e9ea8414b5150ad45294735aa4988a3a468309643840a0d2f3108b6b826a05067d549212825aa428352afc15127b21a3a0d4a23e8350b0c5a94235dde364112a590a1443aa57e0a943d0c1ae8badc7c6090a08938aa490a154a1134331d1d06ab03ca53513e96912621d334a5435111254c89a8ad3415280ad26799894748c2145729e812592315c611068143cc4419f55216d232c68310e20d0249c3caeace546a7476095543c24ecea9d1e42a7)
(br 169
(k 7 10 0xd9142538bb55c84a089f10f39a9cab90ea4a48c15ceea42890a15561ae53b045769f2114f90cd547d49f414e4d50242c84f22846b88553c85161b2735748795694ad6a2a50f29394356d7e4855114f27b9839a53552665ada442c8449d1660d769f31)
(k 8 12 0x15713d5397f7513db1aae83262a08bf51d063387d286831122f8faa760d2c9e814b3da3a16ea3251629d83210a35756a1ae1f692283814c506a9106b5a883d8ff4b47c50e8e43a0d8221c0d9a1b5e9f2145dbc2f94e0c143d0cab852a1ca7a1a2429ec73d418556ced716760a9e6628e8335c35c30a9e9e106859e99c5d90651d4ec190e2c27d6eb284fa2481ab8b18a7163a7b5c9ed5e97a5a4829242d2efb312ae22cc10d7306975b29687d8d57a4e05b2077a7d8c8b0fb310a10e331b1ad453c893528d3033da5b06ba2ba7d07dd2846d2ebac114f99899d2c224e2a54c6ba28cc129ea1a4ad6a329)))))
(br 148
(br 144
(k 8 15 0x1167d0971164ba84816b8815d9e41554242cf422d0246c4723623a24539768142d74afb0e48d3f61eda15f87e1c87d6f4a0bfcf61e8b46eba43e9ac51435398f8393d63d3b428ab116a714e7d1169e8fe1175349a8453844a2d3e13e7f91830aad264508122444a5d562deaeb053e650fa22d02a56b857e9f534f4a185c6875f83941a7cfc57e9f515d854d2f1b14689dac216e25b4bf5b87f6bd0d920cbdad4f4f14fa9a46bf13bc39822b6a7a9e373d15b4995b545471f87d142ecc935e9e58413f13ada86d7083d6f360c2a2d6d5dd4b244eeb66086d544eb71be8b5a874fa5cd42ae362144fae420e773ca97562a34f0c244889a2c1f3a585332c2a7a2c4ccf22bb2745c1caf945838d741db25dd4f1071934f45d145beda2d6c9a2e8b99133a7d452f43c787928a1e54b070f212745a1f2342afe9355)
(br 90
(k 8 12 0x5fd54878b7b1d154103b97f454cd4420e93534fab10ee43a360613bd3ea2a10835092627aa720d3ec129a304770989c4ef556c9432fea229c52a5c5391b4b9cc46d12ab1829f17e56e7b0f157898afc4ea2bba2d4c528ea55883a1d3d13d1de3e28c50a960e2854f455d93d10620ed652c1c41a9d3f3f10627f315f843b5cbb14fb1cc4c10419c54771a291f0d78fafc4cad6526af4fa8cd4214d22fd3227ca89559a96e991515293ebb1074f9ac5b9555454a89388a72fc53a4c99933355895108926689d3ea2730ee3e87741d0e08733a95124950844a9c49a0c24d4242a7d835d)
(br 96
(k 8 11 0x8908b64883b251221d0741aac3bd0aa884fedb05216ba41c45b5c11e0f27093838ae995af3da28654144f4cb450ca24e0a9aa349ea4e1d60e8541a7c9e82a87f4f499c4ebb6d1070ab83cf482174a7a7b2334e060a55d432c6a1c1ca9d3c13f536b8ab83cf427cc3938aba99146d67a55a2a844fd850815d93e2ec9fb2d750a4cd3f02b11cda42d4c3c913510939ed760a4c47d0fb519a8a4a142934f91a67272e243d83a7a0f530aa55c8796babb9e2f29e9f9235da1f8142cf68aa7)
(k 8 13 0xab28c2bea7a4c3c29e7ebb1264fd990c54641d3e1175314f878c503711464f8cc8c36346c0be40e05924fe1d2e2fc9fa8c9f9388117e43cb99e8c45261e5d9854f310c28d84923781ae96346ea613e5dd3d1f9fd04116815287708143cfd4655845adca524c2a681a2aac296be1e6961f43b99c52a2e8a976b8ab12eb9132529dc29731ccaa29a8772978da99d422cb91cd4655a0eaa1dc830ee42a045895693071428a8d144391c793e8772876141d06a35d829e7724c8b5ba64a508b544b1a4a6297878830fa1cc711f5af4f2626b8e2771065c96210b4538c1d3ed9))))
(br 144
(br 162
(br 160
(k 7 11 0x17341926634855697556d5da3992a50a55c4c9518ad61cfc2b54f619515d6e6bb0ee5185d182a122c3ba4ee656cade4ca38b9adecc2b4aa1f9858608153a4ca311252d26d71269fa9c1c324835182fa8cb729eb8873aaa2eea2cf2757d4fa88ad10743aec44a7c5d646b79f85b9514fc9c5494256d4d8313)
(br 166
(k 6 9 0x131263754fca9b0420e1e2050f19f0e2554712abb9f98422d06184609ccfa083ea4faa54086908330aac51a052ad92ce3388b2a61e4fd76c52e65cec2baabe2fd615cf121f6e351)
(br 184
(k 8 12 0x2a435ca7a79cc428a98d9dc4a8816c93f628a9a8a8cc08bcd3d5f10ed72fee657cc5989072fc428456c98b819fa7753091afd5221442ae7555ad4e10a8910aad08544a9ea92b822d4e62a249fa8450b042cec12254e1c54620d3e8539820ce22aaa44ee8e648c956860a9c830d2891c6fa29c8349a15573d0a19e87b20c7d204419ad5220456a2db228c368d6a88419c5b28b2282a87227f475ac8251c45d7cd646cff3d102d9428a7a7a974fc87a2d8ab9)
(br 154
(k 6 10 0x161544c12e662c1cb9c7c20ea2c92ba4194fba8d4dcc2868345e1c4094f6ca47750951cb06f22b693e6c49eb6d4a0ea2d71672fe3e83a961b3751b2c1546e747)
(br 190
(br 66
(k 7 12 0xad95b98aaa472aa9f93f458a78ddecaa973a4c8c524a220ec120f3f5d85cc73892625255a4c75251205ae3531f4c68e4c439aab6441c938ee67c392720f53608a9aed472df559fde4a485f9c5d12891b18c29ca2c117e71c4853aec2eca553c3c8f8a55f8c3a7e60aad1b53d1cd20c14fb5d1f2f6bf64cf42f30f0b5ea53b5ce7a8fd1cd2156ad0c0d4e7a89ea71208f98c97c4831c0cf59289)
(k 8 13 0x989f456d9dc493f44f92890b91553fc6d4229d3f073c48d28b4488b4fd1b2841427f8da24da083c48b5e24971b54cf48d95a4f455a24c164d4413e49b267a30451984fa30428c8e28e46611169f826a2d3f3698379146d9408a1aa69eaaca1a0e4ee7a54c839af3d324da9f4481cee435d3e44e24458ba50e466a51281549940a3894489faed47348d71a98fd1d020a1a24fa4fc9ec6ce389236a5944919a944a0552a509fc484bd4d122ec4bd1cd22aca34083495f41f0e8b28e28d5a47d4341c91a86675dcfc5594e919263f840cc4894bc6c24ec6a8f89b9d44c2524a891256c4d0711639d4d8295))
(k 6 8 0x65093224cb3d3145851249d4714ad79e9028528613f2754ea22244fa167ac112e508448ca42cf55622d4661))))))
(br 154
(k 8 13 0x1071aea3a94a1b642e70729d765ce8ec518a3045d50745ea5ae14fa1a9531a38c52622eba9a7b5c0ea5553853d0cc549d1629e7f5539d4c32ea0a2dae649a14cc978a79fa0eaa1936d555510a341aa361de866d16d70eaa88a36cdc422c973c84146d54a8992106e225d2864a5ca327c3252e4fe1c53d6fb897b49eaa8b0a94f9462c2addc55545cfcda2a2cd9e466d16d703ca8d925449e8a541568104f2754fdc429d1a1fc54662834f93d54408481296fa3249f53ee6794bd1eeab90b9116bf20e8627e8d1aea3ae63e55428e8351cfc20d51b087bbd27e5d8b9aae94c2083a4c9f3aaec98cfd8224cbb27c4fa0d52ab0ea3094a18440cc55209383ab5865b498a5c91aa4a55f943152a51b264a8f3f1526cd55562bb3d544d72ee9fd549dd1d4f1b)
(br 170
(br 85
(k 7 10 0x1c445aa68903fd1e868302dd1651d0ceabf1724a8a10a1b68b450ae44588b9fd34aa611060f74134235c83a09c54aa90499c4b93a849b650714fa3cf6ce24c29f3d2254f23458511c4b914f31be8710e36d0d751e4649893b690444946236892a4719ea943890620c716b93d0aa6153ae68285)
(k 8 15 0x167bab0f41283270b756b0f3f09f12a973c89745b5c9f93d2833f44810e845108598df44b8aa4fe63713ca9c42b42215924fc156ea2970e0425546e869a08b54946d927e1c420a36875128e61d5122ee73d13f4f516509b228c8d22c4fcc08d729cdb3d45904a13c9d41233a92e419e48d53b1429d8a1c853943519d4539ae53ed60f29fa9c97a3cf48238a16e20754293d469047111a4bade59c87512f63270e075568be411c6ea35ede0d764d4ebe2275393a2c4f96ea4cfe82b90a9a7f4315242cf54a10e39952a7988c951c83b0c2e51a2468554afc5494724d12284793a93350eda10f9e8f3952a843cf4a99888d10a751479e9ed72a7b88449728513f83b0c4288b20d2e27ea9d1c6bc8d521128552afc10a49a38a1b68aa4f47f52841d1c7b5ca9e831b))
(br 166
(k 7 11 0x9f43d13246d7176ab1021d5722e47d1035d6c83eaac6ca05522a479141459565441a516b987a8e55055b670ea8d772aa50a72572a3e9b21f4956083b92ad921e609076c9d502294a9a544aa041f54e51e3ec10faa95593d1fc348f23eb645183229c98a7c22c8298dc481654f2755cdd45d87514fa1a04a4afcbaa7ebba98831711465be351603aadd4e79bac3d72c5)
(br 158
(k 8 15 0xd22aa9c1074734ad63c94f224ae1270f399415687b15cbf54c6c3252344838cc441c09310714993e675d898df67eab17b0f74fa38a9e0646a08a3a47711888ddacfe57c9dd1cc935ae45069e25d1253d3f53891dc4b6d041cd3f4288b28285449235f4f2a78d844aed3f01ca24713193119d765f51f9fa15561235ac8222db13685195422d4e5193e14f539af23d8904f3711461050b415c9d48d835d56894286bc6d7917254d1f51e36236510b7637511213e46d13a16c6eaa9047225565dd3f147418ee44e563651c4720c558c0d1e368908e41855d1d12d8dd46246c55abea9b637538a16fa06755973872bb1b038917530a37d5594f51e36041ab4ea415cdd446eba23689636eaa9a0a948d85ba2c13f2fd1d0aa30bac3cf2972a4a3d0572c5)
(k 6 9 0x20d56d908b5585598d6b8da24277a94c6fa4c6e2176ab46f2a950ab2044ed1650e368513b458898daa6fa28d5328654c6ca8855ab5b375a0a943248ba9a36c5))))))
(br 162
(k 8 13 0x5cc7f2fc4194954daf431063fc6c9f8fe51c9c24ea34182a665a8a5493aa220c89a0a94b095193a8d771311b1b281b8851841a2d572349c29e7f1b236918d91b35d93a06c24ec29ed72727e97a6713a0822d4653a04ab2c661c2b4c36322e464fe27650a31ccab91a4f3d98a142fc9ea9e989de462c53d41e4e146832ca18682a8ab4d4ae659662226a2bb899231543ba4e91cfc184899f916ad053d26464c64e831170f4085fa1d5610ead14940943a8a828320e43aac35926439492873b87850a1ca095c8141a9e36a9133135e096e6115b53898734d429f1e5466a9f9849fcf45384fbbcd729ea35391844d07589865ba542971348dae838d741d069f12a5b94e811765389f2555d54dae739388314341aac2cb3f9e93fa1a9e36c1)
(k 7 11 0x14a51e37492c313153938ab8dd04a78a7b091b3495d15d8dda6da0a7a8aac20d561075d085b6da43c9135153c6e7a54d27106558d72b54f1ba08a713e53d4c53aae62c12829888755850c8ba0a0c3f8ae43aac4b906438aea08aa3ea9e36a9)))))
(br 130
(br 144
(br 152
(k 8 12 0xa731a22c91baac415b3f51448dd563490b3c9d4e1ae21d5aa7589421343ccd753ac6d228499ad2c11425d93310eb156a0456982508b095ab1292a140b5ea60ad4fd1c27ce2292a356a1c21d5aa70aa568ada4a85c6791564b85daae8e1514fd4d4509a54d26ab6b854546812ad7e2a29f1514f9dc28753558ed123514f85f0aa2fc834895d474710ab771b244fa9e18a8b10a2c50345162ab5f927174bb292a8ab4a9ab62a25d48ee622d5a2b5255569ed50aa459821636b545aa10a45983795250345538b594747554aa8b1ba9e4a7858dd68e8b28e63492eb4f2324b394561da753c3c53ae6a4d1ed62d74f2cf2f192a4ad347aad446296255547a8cfdc6a9)
(br 146
(k 8 14 0x2ac81284283556c853cd4bb62aa446864d0d121c6894f823a254e20ca71ad522ad4251c54de44f9826cb5f5227c4faa4b0af2a1c09a42aae34f8a3b8ca397645a0471d5546292a88459850aab08b7188b42851f169db8cf29f6486d508bf38caaaa2790835594750dc68b14e4485fb2483a7c6d527d151a494327d8216138dda38cbfa89f4177357684da8a0c286c122c8e892baa1107558a88fb4771a7c5091609ac53ca8d9253ca8d5441aac38d07319031f489546aa8b54a4435ea2546a662454da6361473e9063495362e9e46ceed728307156188f23147704755a2522c90bf22d56286bf8daa6ea1dc8310720c77107616c9072fd12c90bf8daa50a106d72843987345d4c10283244a9a894321ca145aac2fd12429895088954c6ebaa5)
(br 131
(k 8 15 0x45ca4c328a3c9299faec4a4819f92938c8141a8c2969327f4771a7c3c91628e7e28a2ee7e812aaa4d1c585793ca5335bd8a70954bb5c35e92ad0d7a4a469e2ace30f21e4a794cd44ba4d3e46c339fcbb149a3a2c498fa7928e49a4512b12864d452935294fbb95aeaa448555432e8ab515133f5d83e93f22d474f225221a4912255a50c529f4718a551e879f4faa46c98a2aca1e1cce146812c3293c8ad1333d906bf044984c64a6a6ab8d8bb0d92269641841b8e529f106408a594a8c448429f652ab9fb244a451b267e4cc3267e99ca445dde922440e3613e9226d25238929b0956aa24ec3a2c2a6531bae86b977291495e55a890499485d0fec7a92ad449b44a4899faa68aa12822a428e6488f432855669ca8ab2c4a1aba89488a0e74409aca0b5c5ac53a06e343b68618a111d764d4934fa35270931264d4fd4e8ac1)
(k 7 10 0xad43c3fafcab27687b2e2ad359fa7caa95a11d674f8a327d230c3b5d9e1e8708936a925189f5094f2b50f15aa354a9c9f89fd155a1f53f28c6c9cd3eb71523175d4d6e21b375356aa153690b1bad252228c671429f0a14596142b242fca7ba9a45d6a22a6d2555b22acbaa7d927d10f48c6b22d3e2fd46324630cf5555a472b47))))
(br 96
(br 152
(k 7 13 0x14f0b791a54508a15d84cd15294fb5c5080cb454ca556e0d7a99cd294fc4c509861335113491a4e7327e9aca53e0e7b4a4694d0d5683296a9840d53a3d84a9a6b4f4c96b153a2a04d55487351cb3945a7845d9ee6f3073b5945a7ac241152ad28e2a4398879950699a297348c73a9957354fe4e49d53032a1d0254cf3691aaa9928a1cfd2713f54efe8793554daf4f10aa2953c0cf652a7)
(k 8 14 0x123250a2c1ca2bbd3e1273d53877a0e9f29d062649a91322d325b44f49a77907a9d15129f2a621e4a2ba54e8a899ea9dae4fd5120c9f89f99aa2a709f63d57b884590711aac45aa29f4198d2f29edc54f45a1923055a7a2614f99c4c89cf6bb6d27a4cc14e6d9ed4c0f236d860e0c955b0f079ecfc22c35a349336d748229c5ae7a5d1535767b2334e04093578995344e9e127798390735d812d7532cac0cfe7b4550ca41ae4f96e8da28b79989a96e225774554c6b9025fd57074f64e54cc0aac9192853a84d726aa9d0e361455ba7c4f5432dc9350aecc0a8a24eaba25071273dae8a757d4ba9b5e5341))
(br 108
(k 8 14 0x5169323146ab8b754d3f2906bcee824fd1b93899d8c8b1ae1f53f531869984cac68b49102102a3648519f4a2d25435d8b09627d4fcfe53072ce9faa67186ba6438dd46bd8493d4c45955519615dcfe8a51499d448b155a88b0b269f35146295ae545775394953089a2ac33f1c6224bfa2cbc5dccc458a52eea729a0c4c43dc62ae361571b0ab8de45221aeab52ec20fa42d2421e43b19175d163a5d865210763041a154b4b49c4889154947528add1e6a2aea71ba0881102831c623a24718e33c85faae369114615671a444ba5156548288f250cd76a45940a0c205c689a254a52499d4cfa5842fe86e346c5851b6bcd46b97f5348dd42a50228c54883519c451a04fa28ee30976b9c63b9122aca341a054a54c50d065faace348d76a325)
(br 84
(br 148
(k 8 13 0x2aa8531a1f50b810bba0a949aa969384ca056b4d67e265530833889f4ccff1a24f531925d8c92eed640cfd0b310e233aaa9c6e244d621925db1423645c951a23502a10d643ca72ed8a204a7c8d4269133928991772540913589491c445a3725509f70208522471aad054b5d2aaae913524b8d0f1257532284c5d764a27c92a843175d929f7020ef308ef38d545db0eabd0d4a39d2717da7954133659fe36635110e4b90f107634593d50cab8d8c92ee7e58cc92ecb10efaa977411aa49955a08677246c98947630a4a2e630f2ae1f45bd8d3f98942c90a1cfe0ebbb589943cbb17ea7b250213f43287492a69fcc498b122b697cc5434cafc3bd42a186ae3eaaa49274bd4398d3ea345)
(k 7 11 0xae8a5246a3250efa293f71aae27b455bc8c3fa0e244814b9075593d38d6f1b0c592a4e28e4d5494fd6ee324eaba89631169fd94918b3a87655ce2693d444fed65cea33da284c92349cfa53d442acbf3885f90c8b4cd156331))
(k 7 10 0x13f58c4be7b1b20455c81b8ca4a98952b6ca27ead76953948b5d4d7516e93a533fc093d49c9fca6d331123a482fd0ee3355322bb3d04d0f4bbd296138c6bd3c8de2eea28f1baec941af27c68bf4082853e4954747718aa917750ce6bc8d2755cc59291)))))
(br 144
(br 113
(k 8 13 0x930634fd12ab10e44a921f4a2d0e1e0fa7907d3ca1c89a3a9c13e6d14648b14f224495515122543051345a4ac4a48f21e58a31487d268aa10930fea15b841847174a9d3cbe570793f87f2b9511424a89ca8a2cf727097cc64e4985d10a4891cf67714b0ee358bebf428a19552ab751824a8333a4498a2d270fa48943baeb4123753a90b8128a9aaeb3f5588786ba59574312b3d27e979dc42949a5adc45892a2cf24c445d0ca1954929f50a27a951533ec9523474fb24a18aa48a9a09f34e5420e04919e83b90e8b0ba49e9ea3628c515a4fd0c4593e6924424448a9e4fa169a28f75a89f64a28662e0429d164f9a4879062a32544d3e7d9a9254f42ac41a8e4e3b96ec905196e711a489228459c4aa1ad1f42ab45187d53c3c3ea8651d160aa71a894363d499fa7e8aa9)
(br 85
(k 8 12 0x71524c949ca993f610a1338ad8dd3c19d33a78308a556d1cb791b30946b4d3e868311635e8a10a7d64952bf0a144a9c22c85a2a6a29e9aaed2a254a390e3a90a53d354ad0d062144fce248d0a58a2c9aa557e53c9ad1ca795ad6935c0b5c4a93f45902bf64cc429d4214f430d71968ab114ea294aa14498b117436b41d54544943811224289892347a1a0c2fafd9213ee721c41afc46cdad754cf42249ead2a1d1dce2da324d708948a8b47ae85064a9ab243eaa6d3c30a9baeb4c6524a1906d90fa224c646ce2a9528a529ec915a87064e9ece9e881448c9a797c44a9ca3962648f354afe7f1f)
(br 141
(k 6 11 0x9ed35253ca848909998d5ac90baa78838fa7aa90975083b8d2494871dd12a1043da5434341b0c50952b70955898218b4d25b252c44c4f21f64ac1b491f12540dfc3ca7a29e838f9ed52a7)
(br 162
(k 8 13 0x16e6b9c526ad0ee47d43458bb3e88b14420d168538a8c22dae2d6afd85252b62628e3ea512624c7dafa9244ac4349120d6894fb042c2cc9439fa15462d6a8c4cd74fb2436869588539a58213e4294f49e268fab44294a8323e0935dc4d1fc6877b89f5b247cb729cd744828c9f938a1d3d6e4bc4c4b93ed7649cc2edb2509514fd522ec48d1652afc6091254a9e4e17649506d9087d3e3e10fa7c7d4a4fc6b42aa4214772622ea0caac951854a9c968e745afc28cd764cc4568f32b57e2e6976b8d75dc4ea681)
(k 7 10 0x9ab2421e7e286a3af93f1e65494364a8e6b1305a6a2d79783069b69a7853dfca3a3c9453542648793266a52c97152bf0795087d60a9e4a2e741116bf1ae48ceebb0c94b8c95f9311527d284eea3898b7176448a31264badd925f09fcc592509dc3c96e57d3e24c98a5c92a7db22269727d6212da69e43ca541e61f2550b5c92898d34a7c94f25893524f2560a9ce753)))))
(br 146
(k 8 12 0x5343e9724be8abf0d7ba9134889128e899af755ccd428b5749e2643c3ea8b7525d7f531454b7121467da898220cbf28a2fd6196a8c4b546352143c841aec19d06ab4385d9dc39a0d46a5408409567d2e4a8840aaa8b548bf10361429834564d244185ca8b555f8b0a4458f0246eeab99a86b88355a942965ab9a484b94f4495735d5a4b4ef1311696a8abfa992d2e41dc836c8156b93add6a2912aa7384295313152bfa9d15922a7a911b509564fa454560d04518e34f969081b4d150a4889f25d1312ebf1cea39533a93ea322613ee3a5841a8c975f9e4a9a45721571f0a8d154655afc36cd44cd4b428795c92fa2d2449e2622c5468e975fd4db247cb4a92a71c620c71d250e14753b8cf34b28b2f44d8331)
(k 8 13 0x97883b3d14b957459efeab957a18b9d5f2255d5fb0d4c316b916a58983458f89f48d070e33497228485a2cf4509831f64d2451aca9a8a341d1f16aa9a268a46ca347c2eec3135293d524509a462a6ab92c25e63f4523ed911fa2a159216aa12364f752a71422cf6983853cfe3f4560d041c4a11d451ac2c5c09655e4628c51c68b8127aa2903694289f9dd3d204e346cf22ba2feab5317f4d02fed62fe8665a2a36992be9fd85b22be790e3aaa8b491c4a49b34d08997f556cd845a96139a36995895351ca38a3e267bb51c61532d4f2a72867b651c62654e44c509933d9f94ba4d15821d45194518b55459c49fd84116d7a2a6427cfad909f1d6aa0ee9f314e22fcb398b49a69e57331))))))))
(br 129
(br 97
(br 143
(br 75
(k 7 11 0xa7aae55ca74525a4c93a274fa3244eb64634aaacab91943c76466e6b914180a32076635c84e98c4c9163190e3b20229a96c04ca325d3772e24c92f4750f97a2afc2d4aa9695b29496ad4e6116a52d4ca4752116b196a81d932913cd72770c662d6b52f2e3a475076ab1561d4ab3795eae8f)
(br 67
(k 7 11 0x10d4b297414fc928b12b480c3e6b570acacf310e65acd60215a328b5a0a6b0114615b7558c66fa9d0a126aaa5f95713558eae43479190abbcf161da855f6c7691d216295c5cf476ab2aa5598b23b4d9f8a6d8d73a583b55abf2034bad8f3232485d2ad26a58e5f01bb85a93258c741dca32b5324fc87a3d6319047d8d6a23d3a97c06ae2e62244c91aad35c049a9b31da3d1427e9aa6632d5)
(k 8 11 0x2ac27f19519ac1d435a644a9bd4622c4a9bd565f09ac3e32146d93063a29451c3e028f23a358a58a5a24d6a30951fcdda2ee6ab2f94b27a6f2ac2fa2c17fa58a2c06b7a7359fc8f471d2368c98e880d34f35297329b4b5094b172b999ba5e9c7e0d68124c205465cafe5e4649aa5a4d53f4b435c8d462424ccd52d45ae428cc64c8a528de64844cc655a4d4adcb60345bb879b6491d453f232d51238cae452891a94e6147195ca2c4056a6aa4c8083cd2ca252c8cc8cae244809449a9aa7537a3eae77)))
(br 95
(br 75
(k 7 12 0x28b25bb94ee74b058a04c94f5014b6b62824065b5ba5a675f2c25148894a9d12287ae4772f16a23c32a828acc56224a98c55210aa3ca450f5c826b0f8aa6422b0f3c90fa8a8c2544eb250f8c84691f21808c5c3e62b1b09214c499c652526690c044974e46525bbc3e8b4f)
(k 8 11 0x588a5a2a0498931a586b97888cbd33c5a74568468caada293f0b11dced3a8b1193a55a5284eccf1e4842055b19afa3c8e9551c4476ee7631f4f23ac5d7d1e24a88d3c90a234bb9aac7492f4fc7d27ee951874d45011d2529514b53f51a068a0eb215251929f2507554479a79fca79199fa2d721e7734ec3f2677701ad031951919bbcfc408a52657212535a0435ae5472fb39dc4a95a1f55525e9fcc53a4fd7355887db435d852515a1ad2349297732be57e975bbb848ac488a7488aac365014453a6b165af9113bf762048f2229d3596f516b73b28a4eade4451e4f488cc4efb9ab74b2aa989e64f455cc63a1571d8ccfece87))
(br 71
(k 7 10 0xada969991c2ae760d68121f11a5a1c8e9113a64a2e45ca451d2970f8c84ee22749bc3cd2cef572664044c74f0f2babe4f456cc4159191daaca59dcb193d20b318783b80a5c8c9331d88ca02274be3c5846acf58b5ccc58398eee69790d7ece48c1e6966be469f2660a6914071e97156258cca97734f852e2262dd325aaa0248cb9b17258795eaf4f)
(k 8 13 0x1acaf95f9f8ad88f5f9da2c4586f5595b1726b4fd5c44889528e956915224ad03e2fad881274d64f858c546ac45162d68b14d3f94ca595f45899c8d3109f5ccf6fe6b28a5c94d4ee22090ae516758ad6c8e242144a6a503b52a2c52eb610f88ab6b935a7c0894d6434f0b9aa9d33db9aacaf471712232f4fd2256c29c8d5a514750d6991aa6f4985ca8b4f4ec8ccfd1628c88a32d509f749934522a8cae6ae772962b51d9f8912ace95567a244a112a50a74ab9882473f74ab4516f2a5c3c979659d973a5c94a283ba85221d25328c7756d26ee0d71d11155b76244d72f0ac90247af98155cec96887c46df4bb385e51311156e90a12de89889157482faac56b5643494c68e87))))
(br 95
(br 85
(br 67
(k 8 13 0x52d3b041ba64a90d0c64489a1e1c96931dd8445e65fb9854c75362ab1177844c8444aef1d2b240c6452bbe862c21350c2d9631da86ef9dd9c15260a26429696750ca1c84b3a872da595538c11c67439da475f27a58cf3a1877d646ca873512b11aa93d1d343528e9524406aae30a55664222a3374d0eee202b4a0559444b485dbeab288e5c7485daca235505b9090188a96cf2f13d9698b9888315a626233d2ea88cc63a1744045dc89135910a4752b118c91958ca4eec8ea6c17c563648eaa48683779312c61b3bd2e91319a1cfc041d56036332a46a7b4b0d93a4ba2ab413a51d44d0c5371620283a5a873fc38832c72f1d28c919b282b16d13432d214958cba5d6466741844c66873fbb9652034123b2514a239635157dc88a9b2d34a5963c58a91b2b299d073f202aa90152cbecf1f)
(br 83
(k 8 13 0xa182f88f43199430eda588cda7f0304da4fa1a0c1da2c2229112dbb9fc83a583f9078129686ef2022620dbccbe2449e919469b40e946ddf024054a8133892d8c0ac6da5e9ca88b633ddcfe03ab049e304ce6d13150d821823f33a05061034126a4d2435526b770b0d0ccf3b1063a5632689addeab2345d3c4050a47522122e72f8a19d23ec64304da57338c11b420a40d0e320a2d0e326d7393c466ee5741874e9c58c7641b9c26b4311a6716e337745cfc4651a2c52a2741d919a1cfca54083b0563cc764d2aa6d3f8c10b9bb93c26aaa3f0a54889d4fca533a0506595252874523a6b6c64d554d385c91b19bbcfd171f)
(br 115
(br 159
(k 7 9 0x1674f4419534d842dd46cd571731075988c19e83acc460cf6fe0a36ccc6871d08e5054d2e961ac8be912852b28ea56221133d332b6cb49dab331bf83ecd49a9355689ecd6c731a78b1cd4475064f20a475639aa468719)
(k 8 13 0x89a8dcc4965bb709ee8c7613ee68f1014c6eab094149492e44ba1f5251533d2a2204a9608a8dd71f31b296f44a0c16c1dac28bd1cec3689e3f9bb3768f1d89ed8c4c460c749e8fb996d24498c75374b1023060a3ce4217d98b6448ac22788147b063a09598d8c4eac2a0d642783117525171a8d95222e4a3a0a0633432669d8a8b46834ec506b213d415954540d0e322c25d561d1a0c4851147dcc054c74ffa3b3d2d3b24256633439ed7c245823069609158cc62a28258a05594ec2df7104697375c7d8e87350306eb8f33a865645c6873513ab69231141cce320912951e122b198c0480d56424d48b2045cbcc6bd1e50440c66862e4d998ab41da6d6c9515cd564b4f))
(k 8 13 0x516872517518756a5cc436971556eb3b1818ca8a22bb12cb75c5ccc6ae821b565a5c7c92a4252ce39d9736ac5291f4b8f9051f48506d1da4471a2c8e8da9b9fe9c1349291198a750622a92d0d1611531915ddcc525d693148422d926cc96aa445214953bd393135741125c0e9c7693b4b8f8fc0c2c9b2ab25d62a908245927d3a64a2b32d02c8fa5d8cc767e2c61b218e443b59153e9b8b41cfe3f7713da287f2329d8a9192c28ca873b119d3acb3d8e94b2669d9334ecc0d0c8f912977b28b4f908a2c6452d3b8ca7ba72020ad204c2c9446336596d7c318649b6aa2647d2054a234d926488a7a951622e9b53620460922b1b8c889012f711a7a7444532369fd072f))))
(br 82
(k 8 15 0x23f6723c8092d88a5c4b42ccbe02870de2a491439ce544c91358fc043264a23f358087390f2588dbd3a25b1123e97a7e4bece25a8f98d2ec9719415444ba8223e3ba5cad4c9732b51253d1f0a98ff04505536923503010ce3155225dc64eb2448e0ae9a2921099bce4a3cc4b98e7b115ca0c5ca7a27f2d486024fd5b082a74a6630aaae890c7dda484e98295c97a3e6f27e4e8c7672421934f928a92e67ae73b84be02a92445a952324a9908b9102418eea9246a255202404e924477a8a42792022e5932d4ba8c4084855242a3c14164c95114e99c5452d14f90a5a8111192a76a60d3013244eba68a20d7297318a19459eccce73782a5128125a92a744092154a3d0e9b)
(br 88
(br 69
(k 8 13 0x91204af931a7a7463e9e50ebe8f27e1212aa3b5fa18bbcfc5b482a3b41c7aef437198ca729e2821727923e2b3b2faa2c7eb60b9569135323e861347923ca62a69b29e35cec57c2060b67a09d243c8ea1f5331e8f8ad0c1c7875de871f31a5c12ece2c24ba7898a46461234895b615149f9671748ad3e77311355167701408b3a7f2d48d3ae71438c8d998a5a4063e1e455515052cea1c55024151f7191d13b3b09dadc7f4e47ce70e94c6e68fa064687)
(br 77
(k 8 15 0x1210ea6d0752e8a88f25ba7a041e4b629c5b5482da05ce3f10f12f98d3d3a0c24d55253d333ca041533319ebe8f6b8c927e4869f017393327a778b8a3c4795379a3b3db3a961d6875f032cc6ce1d232e3e870f13a5c8a4a870f4072f2f2424866615fa1c548aae498a759212475809355de1f4f4b98ca2a429684e91f43999ce6f1674053a124da2029d4a92d4c5874750125ef321ed74084f63b672233f4bf4e3b44a849404f331a748e81f16cc68f5a854a3c4065a97a051287)
(k 8 14 0x32c3c98c051d4088f3a92d3c88fd2cafcb42d6969095f96e642a93a96b0f410798e8794b61e65348ad5ca5c87841587878869d20a1e4ca97238a91346944a1c48848c435488cccd3b204de4cc548acc75f6b89112c4e98c9989625a9d31d7dce2960c73d11f4b27a4653da2ccebe5163ed728628733afb9cfe0b4c151548a0448b8c2d4c627eb554a3c979110a1c65ce4149a6d10f248da2198c8e11930a7a6d08625a02465e6635a95f2228ca3f7739e469d43809a3cae4454f29d3682aac28f275524b11125a37135c626a889353a87222172473c850c1168b1f4e92c1fd3a7191f167aca235f4795447e6a2775f4be2ab9188719354453a87268a94b4329727923e47911748ed21f1132a74d2634b89fb9c8d21e9fa1c43861235034512279ae54e6b)))
(br 100
(br 92
(k 8 12 0x4c98c968754ea0c5553a4c896a229931a2c4586322c124915cde6125110c6613aa0d3a10a6b2228a91f8ca0c7787e8b4c87513a3322a8c8d60464fcd6553a91f3a502571d29f93f8f98c1d47e4fcc767519dc4b6220ee9d267110814dd3e4a0c69d25a9907f1b4774ea0c4b4a28eb3fb387f1d6622826320686a326a988855068624448cfd029b8cb9c468894086b2746613a6927645a344b66a1fc8d8aa64963cc1ad3a4565a992b92128a5453b90899a64a19c73b8ad3c1518ac665a55545456435f28a4665a90c7cc697)
(br 81
(k 8 12 0x287514fc47519494d6a18ed989250fe50c593acc6a64ed5f2a2544c34f06b186333fa2a042776750e320c7430c61126b1fc1ae764740d9e4a9d27e968e9929218f88ca3f3f4b46e554e927e4fe8b1f2082b8c71f0a62bba44fdc627e5718d3a7525e4bf222e9bcaa1354e8ea4fce947d025723e23f3f189bd222755b125aaa634f73862d023f0754e8270cd02e70554088113b208aa9d3598ece771322866b254ea0b3d4e2b212a4418634d92215248dacab5103b9366312ea63a6c279036a26828acb50297)
(k 8 12 0x53cbbd0c409010d225a04ee38c6b92c12d02774c88138d1a6b0772595f47cc653c988c24551a5525a61e826971a5c4093a1fc81092e9e3e0fe4b978809544bbba74ee2348113f358a0c66869d7391f0961e501184e33aa752e830c2168aa205ae1ac7517c2c8be9d4b8e31c68d07e9d1025553ad70809d53a77106287533aa5c9624aaaa7417192ceece98a05ce8b08b5463a1361fc7945c74911365ac1551b454183f98d17414093513604d419168da0c653a24432d149d1028c88190a6c4093a8b7391f1354ceee979ac246434c82ba349140892ace3171882994a2a4a5bc858cd053a831c607e6939c8f9bd3a8b3b83498c9d1512aa44154c622c318f39aad6554089ac65254ed052ea9)))
(br 76
(k 8 14 0x889458f828e3f459693b0e3aacfca2c7e3b0111fd39112ab15978ce20d4545480ab50e2e4978b98f9941735597c552e47c4198ad3cfc8753cc405ab5ca290697afc74439934be8b1f8093f0aca7623612cf450ae13a979789f95e22b99888323c4ea1c5de764cd2daf935a793512f5f131b38a7cd61e830ae53ceea34e8ad47d842a6a29689aa0ca32ce539476b22a634e8a8d3c43d9d1f4528a0634e95e6ab98cbcc103454465a24699a3c9f888a0e669188295a429ac20c9b53b148e9f50210ead47d842b51e59d05106775a4a340d145068ab98c82871d276a1ab6c22d6a0c668a8114b4d85d2d50e8f25a51632b91110bb1940955465733f1114543163288d845063345408a91f49b15d1e2ab115cd3e62e7)
(k 7 13 0xa925d6c5392d4e9ac539551e7114b53a4dd2c274836091d54d0c5952d5142b6335b233434085691291c653b3f152a2a76908ad96d7c1c6476cea9439456c8c108fb3843c3c8153aa6420974d93a60ae53d88860d641a447c747225f4511f1da091f53aa60226711172121aaae6233d0489ac8b569522a68a3cc51a453a06b60ab4a947826e9f355cc6413bb0a04153334eece8f8e8a311ea990c05ce8d))))))
(br 83
(br 98
(k 8 15 0x11d5347508ca05821823a8a192c86a70508294f3c879b495319405025a4a9a2bcc3c8b0c751f808810a91e69f5351642ed0b0a452104d5027990c05ce485da8d25a24caca0a8148c4b52b458c84752b191228154d452e66228b1d0579a9264cd2d4084ec0481a2c64464791270f53dce22b4f47cae4568f3179839cb45c9833176a643d81e653a79ef1e24dce2fe9fad3310e99a94f98c5428eb5da6628cc8490916236b622cf74d067a78e652cf61ac7373cec4ce321cf0f51cb4a2b4f98bcd024743f263054ec4d94f3a50129a2ca7931b99367b053498f68f14f808794fe6274931c78e9bb8459e73107590c05ce73a9851e623dc5458677215c8a6c6496a43010a91443fa69193bd5b9d932930a9b18cd339314ed164f51f969ec1536322d2d8c88b2a662f3a2ac4149a6932a2cb6025245360249502793a4b951642a5)
(br 96
(br 85
(br 159
(k 7 10 0x40482c8c2053d98848cc4968b998cf5de4f44f4a9d94b1cd59a292b54d56331a7c444ee62a190506d2476182dfd5a38c88b0a8509eb50a1a7eea4c979274aca233d41cd6c680c6498a7a26ca4cf4a0b2319be847ad535262cd4f5c64f4818f8ad2924ccc42c69fbec66871d)
(br 71
(k 6 10 0x24227c148711d20c9e8122c21d0252e22ef1da246e28088cad4b1a03355883489144dc4ad8284fa05d34f2228288174a46105418be2dab4a1a47638c89da67194f49ea33438ed5c749a755f171f)
(br 115
(k 7 10 0x5067b59524328b95267a5053b8cdf4a4926486e75310e9095a13c87928b14ee328122c2659a4d5625642c4fb354ee322b28cc164a0833113d08b31b8a7c9ac0441d1e434f2aea9891be82ebcd53233574392155c1a45d2388c9749f7d4189093c90a143b48e4849e8313d8e841cd6335709f474f82790f2508e9cc83163b4a1efa20a61b0c650343)
(k 8 13 0x1753a96b314941d499c163251e3a414a3bbe4650c408814d9df6720b4f92df40b8c450523c8e9e41543476ae1db258fe2c2e6ca91898a87478ed4c16b1d4968628687238b2a0a59e6258e6b1915a4fc9523a7826d324f5733104ca06ce4cd41a1c7523a389f2b44f53188d1dde0b2933aca6b19a1d5c9a9059284d4e69f23292aef6799841d8e474f09ada471cb66225a99d9c4ce63438e88391d1f2e37054eff21223a71d24768757082c869e20d1da1d1d3e444d38a1d3d3e24282a268e47459112228926423e8990d654915a799578ec64da22c589d27321565494a1a624c5d3054082c91918959464da334e9b29d488ad4889d3252822055198881277618cc17021e6b181635d586b3318c93d4cd639188350cad58e4b4f09f4767a5645727e675713d829595263a19b312a73d88d1f2e4d))))
(br 88
(k 8 12 0x1230c2184b61f4a2932428e9314f6470529e2871dab9239fcd44845a6ea5fc6536cc51d8292d25bc121e4752a3eda66a8108e14f9894d2611d98cd50545829937313d82dd6c348f25322c53ee67b4789acc4a1a7f1d2ea8297339e9f2109f1264f93e9f2339d4c4ec8c9b63a4b4a5cec994a80b24ccc48f3c85b3ed2ca68674cc3e6a1cc952ae21e8ba3cd50e27a98896d9c7d16b31b9d1c4b4458879a96b31a3c3cf6e3)
(br 115
(k 8 13 0x50c34a326b246223494664a8727a08323d5b163bed0ceb358c879ae67309a975b8cf5213a93d79a0c8c83ab344d5713a9e73d41d6e224cae44f521768894d49d828414edaba3d0e3b4a5c15262a41849f8ca553212b1d0958ed94a190e9dcd4b48c30523a12b1db29219a89fc64486b28c9337f08e4652b6982cc452e0a53d3e474830fb6943c9503612464fc9dd9d0e23c4127e0b5cc808ca92d0d3e21d1640567090c16620ea2b13d1e5356d2753)
(k 8 13 0x2af2517254d21a3cc458553a3aaf432460badc67b23263253c9231ee424f521a69210b24fd693ccc60b4f26a2a6769f84c4f3792fb490fa5a662812a69606ba495443a42a910e82a26c21ccb383ac3d23a7c84154ea56e7653e9a7926305a9a4c4b6022973541452e6a828ac4768e9b98a644c6764d9061722e66387a185cd0d33476ae2eaa99e4951355c89ac16c319a78834d4a91e452e0a1e52b194988e935263058ca04b91313dd4d32f3))))
(br 102
(k 8 13 0x2456a50c8d264418f64f55b3a9351d51a4cc4572e7090a95d2465322456a111399352c7112ad3c3fd1c4654339cfc27b352629ec467e6d09fa366a234a7931a393420e9f3f88a2d72ab08d1b6320db41415120d73f549594842da1f0113322e9e9fcc49f931a9a7a48cda45d14e64fc87d0c087b3cf4b227f19a1c744468e9f9114fd172d08b3693d2b3438ec848e94b8789ac469e4844d4f24cc742666b11a3833d2e7f317184cd143d8794ec4591456932754fcd427e7a3689dcf49dcc66b1126a8892d4c8799d919444990f33b3dc557207d21c119ce7fa38739fd0c27e22319339ccfa1cc3999d223fd3c0dc8c934ce4644c87d4da86730fa679f9b49e9c63489f154514bae72873f8c828f35889353f5ca2d56b1)
(k 6 8 0x27b35ab93319266ab94a55ca59ec4521091c55474f81d49991aae9f3988aa044ee2a969b41e43c9b4ea4c9fcf6b1))))
(br 85
(br 96
(br 67
(k 8 13 0x9e92111f2544a444fc8f91ae2ad05a6cf11a5a461b88ca234b4784f52f4c507110838cdde7f630372b5361d33d4c5074725a98a4a17e764c51da38b3d1c40531a3e5c6e2222dd2c92d5d1ee323228e549029b20e3a1071d495470d94dd9cef24a26dc63a51d24ad941e5c6e0bb7d2a4810d590a5b5f2b2b1971928814d63b57738ad2249aa6caca6a4d5b24dc667e1031d46490a5a8329244952119b1a0239ac85a6336347503671b2768aca6b638c8d903acd6326cedc9f1b2838ed5d1f43125ab9aa1f492a048d465c60449071d92d0531b785f08d368ed5a844c749aacf19b79636aa0e7e24c594b541cfc7489a89f638c96324c102938c95a838ed5d1f1f)
(br 115
(k 7 10 0x5d8cb349a846a063a55e4b052faa0ab2c7901a7891a3c8432aae3632110a3193d398bc486de476ae47dd8810eb7d17da7b2e730ba8527a7c11b21769211c846df4ba274ed11b7d368234c24ec1502672022b325464b193e0a2d53512280c851958880d3c769035f159485da9a92558c8ed9c8ed5c9f052021f4918cac6868f)
(br 51
(k 8 12 0x1254848cae2ad2ba90a62414e952e4ac924a97d8cac9da909633ce3258c63e62f3889b4b89254855a1f602504a5cec80ccf1e20321afa3c4851d428ed174da23a852ee97c1497c95064655f4788d214769b43b50a5dd2f82a0c8fb0d0c90898e9c4f74eb2c767e0c6cbc465ee33163b57f2b33d22c9a107a70e941dde7e3b49363d1f1f0a0c748e86390a2ca10239ec91649327d7185953566cc52f27b1d08531c840da858e9ab1f23a476c3434193153c8290a8ed0c4c973a48d526721a7848a831da19b4216fe2163a26721a7a7d3747)
(k 8 12 0x4651d2229293e4947d64bbc64b8c8f882a5ec97789120a8eaa4416868b2f874cbc92a3b434fa0c8e9d28f0b4d8e6254e424744298c828853193d8ea0e8620dde2a63bd1fa1a2c318aa23461274ea485aa82a0c4893150d02105a1c7431c84da9b2f92308326c82aa75931844a0c4489e9b8ed0c23b635edc71f3782fa86ef0fa4486d224dee313a31818d1a44c851d5489091d82d0d163bd1f30343378a7cc431a3b434fa0caf47))))
(br 100
(br 75
(k 8 13 0x143119b3a9665c4aacb67a1cb4446624c4aa9693394145aa343908a1aef5512305152a8a8e4b4f0a8d0ca392d5c96a42544a0cb42b68248c86862e4909f663472961471da1aae121204662d934808958ed5492890d1e86632fc7c5dcb62ee5ba5a3e1552d135abc7ee648424643050b1309514b6a71da184ad8c256ae6f125ab95c55567a1cbcbe23ee30c9c76be496ae0e72f23b5fc3d0c8e0bf210e23a90a53d2f3fab428b4b8c8489d32546445c869e7d06e244132688ed0c4ea5bb731a2476ef19198890d0ebe4c43a51343a389aa631909d74c949a93a449438293158c5498aa21341d52242da51133c869e12dcb8dc2e9343a89d2082aa5b432e875275d263408554cf15131476d23514f988558e8559091596d4c4c5de555352a33313b31a7c452a4644ecc42a9f5529b)
(br 51
(k 7 12 0x242ad464496d34f06330ad345063204c2b4d84446329084893b33928b4a23714845a511b8e9e620c2bbd3cc9d7e865a498c45434aa6ca18b188943556420cdc88b4cc74ebbc767e5a4cb87daa92b1197b8c63d2f2f96929f2527f7f4bd071f17fb9a861852f15b7f16556915a794f476c343419615cc98d8c9aa3a9092a5a53e24461476c3434d8246d222c9130c846a97f36c7496a5e52d2d98c45c747)
(br 43
(k 8 12 0x4497c45d3c2df4f98c551d08b329125cc89378e94bc2434f2270e486e7432fc7c4c51f1518ed0cca2a311018a46a245c869e1f54f47c4be4296d0d12ef01b6aa9fa554648552554314fd2225a348fb87069a1d4c11254eeeab73459494c51f12f9688990d0cde1f477d5441cc424643434fb8c2263a8c84a9bc5f1122449d9adcc92d0dde4bc277161d29da5c944fe322b3518ec7c26aa32e6328a8898e8911d34114faa94b5192d0d062a446553514fc9fa2c9aa4a45a7dc757)
(k 7 12 0x850852d898b6489275074323a98822ea721a7848c8686e314f4188b47686ef1434582437d45d0e3e2a60fb5520a63a1a2dc6071a46a23bce34edec989de3be9e55e3f630a322c4c62a9d568b3cbd2d44d0d062044090c988b6914d97c584185128326c9696f61e42e3a187d38c3a4c2898f9bc419362041c46da1a0d1f048a250641686ef1de225062053781268bfaf71f14fbd97fa1bbca7a6eaa7f))))
(br 92
(k 8 12 0x3ac64f322a88d54489de20e9e20c45c86864c51528c88a428b2f94311fa19364d2a245d54fe4c477c543a93e38d0628c7fa8917212bd1c44428ea3254651e10228d219ac6686e7135baa8a15ae908cab66a8aac516970da4f68e4f506047a5cc615d17514882c6b29abcc163354bab63253c3a848bbcc0c54ff4715a22a2a98d229790b54204b18569d45f0ea409fe869b8a89eb8e224c45f26256535a1c641ccea232752f8b1cd68683739552634747caecd)
(k 8 14 0x43ac43a86348c44232670abc648e873e96a11da399c2f947a9a1c995683acc52526455caeb523a7489ac65ce0c2812948cb9cbed1cce3650e1b31d0c2464ea875ad0d064c4908da9e9314667e2668e670464da4758a1c52932749358c84d4993390f1d133152b2439592aeb1cd5cf195883a91958a1d6b432867486d1d41ce6290ac48c97dce4648ca64135889b66206d8acc5321b521135a1b9e32b133d3d3619c8726243ac51923a23b473391d4397c55cae13f8ec650e474e91fc4c8ba514435286140941404e9a399c80a7a369028756a0e3ecd))))
(br 81
(br 98
(k 8 13 0x354242d538d626f05cc85c64853d38c6a9725f8f935494246928cb8c9ea3229a46532a92fc7c4054a8fab95c8786a98e96ad85cb55de04bd9291a4a432526a9fc65c62936b121978d91014ed766b4f0aea0e6a4665b5b2aa5ad064657191cfe3e47c9291da4b6464ba44c8c948c64a7897a7f458fc06ae38c3f25a41a977707b41cbece770b15aa2a2334554854b2482a941367b36ac515908808f464a037510152b6413696428b129426a96552170e172a56cc8458c54f211f649194cae45ca02a50c94491e8f91f0ea9b36ac65a97)
(br 92
(k 8 12 0x1d5219ad0c8cbcc49686ed143a893ba09d290879c9622a50fe2228ca3dce515350ad8a9e52eb129e7988cb9d323bc739fd62cd13b97896c468e22a90911a3ced2e2772f0813bd5c97929674c6324954713e27e32971578c919af8ea26b194ca0e86232e717c7994331a5c1199f8feb61fc7b0f6a109d3dba69e774d8890ea770c61de5a53dd3250eb210abcd5453b8a19332d4bc663ec923e1ecf28a9672f6206ea21e79a04f29751e424d48aa43490e322a51e429120cf65288a96473a8f213acf44bc9755dc612f3aae351a7c962223c2868125a7547b9c408d63e90f3cc75478a895c96dde3e7726a5493b908812771512540aa6a243cf33c95f1331f0daad1434ca770f96a5e32d5)
(k 8 13 0x8911d3b83cc748f9dd06990ea4095226c12d028f968aba3c9b43ac447a8e4f63a53c96bbd431108fbce7e9688cb9c809d2a556871936d928a718fe89262a19194c48cd0cfee71194e91911696d15357195f4744655a2263aef299192d44b5c640a25368758b343f898a744c506e34f95f1fca5a869b73890c7c4f82be6a9d686634d9cc9686b276734fb8d2e1e6354ea3f0e7a498c238419d47f5b09d499254fcc6202309aa7505a811f83f24e5f1f3b9432246f13e50912970de18ce34bc7cada8611c8150dce1e42bf4340b9cfe544a1a62791e63acb46a90f399354c69e634ba6d62157a2a04d51313b8979dd196a83c84d184aa9729e7740a6cacaa2132b8d4455cef3fa2c7c82919ab91f13f47e33574192524a90892c153ba89544c53b9287b909e52e4649918b4c65e9fc153b3bb8d52c9)))
(br 79
(br 96
(br 71
(k 8 13 0x16e334b23a464ea0860f9ae7627ab52324a9be662428e90e9611982aeb3d91d7c16cb0d2e322c34b90905242399d59791d3c3996a564919a84ee22b0c6437ac33d8e8b0c664656491276a1c75234383aa3b43125a1a1ddb571713034d2e65cc867a2b64b35e4cf16552443cae632089ac95b0520a4166ab893dc59e64a03dae43dd2d213a9327916a9aac44890139a54bfad22c6c2a9c16621037d2d29dcd48cd7c5f5da27aad8e89ad64ad2e6335724a2628cc1521b793d2a4a1b088ccf5215ca0cb08ca406329293d47519af91dab9ce86e7)
(k 7 12 0x234a908edfd4d9890e9b02b6a191e8e43c1562ef0f32c44f1b8ad23a56ac4f2d70a1d5c37a4617399de13347663050f637b5c11d9acc562870de734dd4c458d65ac48ce6459124d6b821e3239e4b431e6d741a7426b3d57e322965246bcd67b19ab84dd1dda26a2c74fa0c65ceb9))
(br 92
(br 107
(k 8 11 0x12124a20cc64cd3d471218cd7ca584ee2b19af92546515ab8ad5268e6b090c56328904b9163dcee2a194731346b8ca744f63214b3d9093519a336629ec443cc669e135a59359ec66aef31574466a5f5358a82b68f311475162a1d6233d2c94b55c1e6621e6b7471f95f2a21fa42a392d4848f91dcc9a87e27a594b84e8f28f919acf613297075266e72313350e2a5468a51491c567b5f13513b159984c8eb1991d5ce6b1)
(k 8 12 0x1194943aa42565219283ac863249448cc498ac5214dd3c4d49ac86334309ba593526e322b8ef5706b319064d5c69709db8c9aae29b98a42099ac662afa6e2b4714357c9b26271c468e2e3352622b331a793126b4f2b25c66b438ca6dcecd0e6459253b95f1159293b90d3c8ca4b574b911a3957223471cea38a224319af8cd12f154cd0d0609d9793590a5b1126a4d6af197791157c3c9194943cc8522e727ea7891ab9dd36c9))
(br 100
(k 8 14 0x1fc32a9e5452da29cca293182a76811193ea746683ccec5a642a2aa7054091944431a553aef2a60999bdaf53398476c27487953d356bc15029b0b4cd4908b4cc63b054ec3e94f4c68a4742d2a9a46c3218291e8e05e952252ee3106414fe335160c67f42853cef3bd5c3584aa4c6b1a9233b91ad70ee157b9c8daf533991d4944b24a770b13c8e9a3c852d10a46d14738ee7791d49445c85af53408e707325a5c92a32ef0ee08192d5c45663473586b4589715753ea292c8ce6d74e810b438e90fa991a5fc90a34cf4725a0f263a986b46a5dc6ad28e2429b7390152cb1485ae51c831054ee4a770abc164a1234790a5dc613152c858ed94485af354943b92149537530774d892d5d47779815adaf45157418ee1dc834bb8d0248c2629782c943e89ab3505418d71319ab35053bc653aa9)
(k 7 11 0x12daf9cc3aa6c80d1439b9c242d77984ec65cead2a2969232847d11996d14e615a2b69f3140848ce649c648c9f53a19c54d448e96950e421f662811193ea75de1f43e9cea924289157379ce39cd7a29cc516025a51154ca998a05362029086ca7b438e93588896c052104dcc66b110ad9893da1c74cf4714777844662ad91da1d1d5723a1dc6b1))))
(br 77
(k 8 14 0x314c116a96a622d6329912dc0b2e21e57cdf4327aa190187d4c6d398455533ccc5024e85157d330639aa0a4c6a60c7352250e812329d087d4cc64c60a53d510b537c3e6a8f6086d2a490a662032d1593cc852e4b68a732a64c4f2233330e73137a0444919264de4d463e9f314096f57caccccc7933afd3cc68f62ac4485622b5024e89aa5b0108fa9a8b2162a941fd5a0c6772ca2e9bd521214b8634aac4908ee49ab450c6f1b2973189315f99897a198d5b45398999359095f4163a20b1da99635468ab1135516325963aa903f953511e4eead408f34c456cd456c548ccb4296935694a54c953ac91059289eb14c19085acf42beb59ecce221834f1d460d44ad0971aa7aa907558ad49698f324408e7320eab18a82a2b14b98e9e1626f21eaf4327a5a8b5438ad2aea949d2e32d5)
(br 92
(k 7 12 0x2c43c88d2c4d73b1aa58a229925a03c91f1558d3c2621e6328112d8883f3c9b5623b1aa589ae7612d64963194c9ec4f6222964222ae915f51cd652c85924651515190899d7c5d69ea1cee2a552424cc4469ea1cee2a7913b50e324568e8fcb56263121649624f44f66b570b1a184cd6431b242b3ab1b37da19cc4ca0e675f8c8afccc98d1e22f3)
(k 8 12 0x4c60b4f1314b4821b4a67b25a14e4273023e411d9ee9e9511599919969154092d0eb3339a248c80c26d58c662a1de420ee4b0ea8b0e924a98c146220a53a7a4d3a4c42428b25a909b496243152435322b4531d0c90aaebb919afccce6ad151a4a324847940858c653aa91452752d1491b65a895889e9432d88ad410290c644093ac95494f4748ed25011254f6a6a2c854a2a444a7aa9c8454e6363175909210c647c64a2cc62a6723a5353d29a9ed844f70ebad4e4227b214649ea3298d862a791123291f0ca484c944d0ce62d65289b5f478a99ccd53687b4acb562c5)))))))))
(br 84
(br 159
(br 142
(br 106
(k 7 12 0x20ca8c7cef2a3230e239f4e41d3b306839df49bd82dddf4991c84b48bb29c5d5471f3168a4d53d20569b88b741c4396f5729c9d949b4dc56228610b576067b0529aaca92b48a7184893170281608891263ba3ccc8b553855de64621c43aaea32aca7a1c7ea319062a2e7a23e924f5497783068aa8a24b5a193b1438ca97518fca4a18ef9da3e47f4e2fea75243cea31fbd8b10b1b3a276913b8cd456b31)
(br 85
(k 8 12 0x16b4343c64286878ca3c0f347874d8d2341a1e3e146418aba051e872de868914341d0650d36cd23e12341c7d43aba4e5b94328c5198341dec9da7e0ec910aa98e70835d91285a1824d0e8924e48e7a55143a2cd47490e858fb041a4d94ed1e1b3437482448f2ba8cf31b3438f9531766ca8cf3d39010cb31131a195c6c85f27bb4439de10f638f898a0c87a1aeeca045ade86d91762c4d228d276cd24bb93d43c7e4620228e570deb7a48a39da14468efa4a32a1b6450c388716ca0cf343c7c4186d2c852a0c8b15c878f9213eb9d12bf)
(br 148
(k 8 12 0x2c64496abcc645398a14f59b295314f595acc44c5cea4cf4c197b2a23257951e0d63a48c50c560d5d499ec1c2cac928e922de6254e7aef073a2c83b186b798abdf53b3cd7614b40a4cb15389eb145156564a0c64b9c4ef0a29acd9ed2c4c99252afd471f0a3628a539d7e29298df42957f515d8a75b82fd6e851369eb9cce982bca637d1cf5f29280d2eca2c48518a4696ee74485b88b2dd82850bb4d94ee713611ebb2a2c983b653e27b450a35fadc8c85bb6498b9d7f510834c951a6b356b43)
(br 141
(k 6 10 0x3cc79a1c5254a64898a46c527a8973a0c49c58b64de2c4f3438f327b4373a6c48d6273a2c0c543cf64250e6227ac17694924d62a72629994e24dde29c1957e53a2e86b7)
(br 71
(k 7 12 0x3b43786fafac436565265da528a0a1d2758afc2c63e778a3a1849ac54ec50bf358a49a55ab4a42a091f5246314e9358b04829134f8a1c154617f77247573b91f93b247988fd46264ed1a3cc935d89db154620c629834b1b29d880bced21ad1abfb38ed32413ec9a597f673b8c9113491762fd471f83dbc7785fb660e55e7a9885fb668753)
(k 8 13 0x2c42decea49f51f50c56913117435b88958b343cd3248489528539128b2026b5b962bf1323cd4a1d28958b149e9de59d3dba9130ef1fab951083a8b9c4cade86c91ce588e7668b1e65655f99247c8d18353732bf314abb263216e9d9cebf27673a9cb1c1c60c4c418c1906e7518835388328c80bcd7f1fb388729cb71762dd164f94e8d10e5b97e428bf73873afcc98fa8e861751f1625bba4919125391f246e9cc901b2afc9097e3b4b153b14b490793b0423ea3abb26921de839362dd7ed916e9dcc6a681))))))
(br 140
(br 115
(br 161
(k 7 12 0x11f2fcc68710eab03ea346f5f94ea30bf40866a9c6f469322eca3648ab05713f0613ca895d22bf040d44aea7a7853bb55d0bb4695690a53054484f09e9108d2e2bfa1efa17c8724571a8aec56afe544cdb8a9c438bb32571a899aa39189aae44494ec109d66946c94fa0c565454093d6485d93e6f101a2a0451a7ac99485da7c64a0a9105f40a9e6217e53d3c41a7c17ed2ae85f29e9e3353f714066a9b)
(k 8 12 0x28b5d46c89146ad1564291b4aafc6aa36a70d52acbe13a6aaecee26aab2671b5f8831069d3551b53d9c9193629f3310248c8c87081a791b22e46c94183b88144a4c43afc41902254299dd274f5d894a4c8d9729110ebb13d59d2691848c66990ee9324657a7a0d4ec510e4cd564f8bb2e5461935d1925d93c8d97255a457e1bd210cd32aae13e3bd3e6b63102a34d8a7c8c76821d0335b1a6691a0c4089166a8d4e7d29e53883145b0d3c2e283b3a9e66354b94a4ab17677161b3a7c507035b192828ad244ba5d4910b99ad069ebf09ddd6b64a69e4a53dbfa9ec73112a9a8a6d45aa1bc8128ac92ac40a9c808815694564a8f062b22e37b53e6b751125667b7f16f62ee36b1b2516ba244ba66cbeb064d1726adae9f4db193d57440982488a2afc60a555a5c57775129aedfc488c1334a3132bf568a8a35a35dd36471f))
(br 171
(k 8 14 0x49a3ccd80ac4438b556b540cd82a6b293784292346a0c8f1aa47d13bd9292e9bcae23e89c8c6a929145c3c7d13bd9452e9bceec915f47844e462597b37b2448d2628d1337b54ee5848d29ea194f50ea29db5429e8350efa514a1c16a2c92b847b64b0bb41c51247d6ad543aec1bc8758828d3d94c149dcd43591316c46947234790526a8d28d3d4195c28e0e8986b44cb64191338e467764a7c093afc0460a7d6221c8290e21ca340aec47ea25c843a056aad6aa9c71b36267133794f1c77914e71d0e46b70275d992af841e0c24d764d5938f2f82eaf6c93785b4f84fae43a66691a0e77951a1aec1f60a2868fa0c8f5195111f77ea67ac92b96e354c12449f23e1b28f1b2364bea31054d5b283a1aed0eab)
(br 157
(k 8 12 0x4a6fe97d6c62d2498890dfeb2324b4dfe9263499dfea37d2c657c649125dafcab99883aacd55182fcee5bb25c77523641d5b02fe0264e06674fb0883ab656471d6f52c91c7712ce8f8abadd8eeb3513358cc27193358f4e2b44d52abb18a59d6ec9ba8b7326362de41ce3bd8e34fcd4176a73a6cf5916799d06c34511f41c47e9655a4ec61ab1f53c41d566a88c3797e6b51853afcc12dc589569119a55a7dc74d)
(br 164
(k 8 12 0x11e32f4b71a3ec91831329164afc4c93e52c12d7f7710590a7c5fcbd9225ebb6ad9c8093e47d7623c5faad22a090111e55a46ee870c928f0613f677198da1983105c1b5e8f28aa6d0e5220c324de325069f08f58afc5760a4f52259e82ab998b132464a8c408bf58992bb1022ecc9aeaae3f070812e58a3145197e535830127d6216aad10ebb6aa9c0d243ab57e14671c8455ccc4cd7e6bb39232ec91afca73e89f15abf24634a9e86b7)
(k 8 12 0x5d9454fac42ee0a416833314fae94d515632926a515355c4c6515359490756c4fd9e0a324a32ec9f769dc26a8f5d847afc9f10747aed62083a1aed7755a1c919564588551a0222d5a2d54d19345778a0a870513a878987d4042e68291a7dc6b706f458993250624d76106c909aca5926f5188f101c89bce324caeab217437ad68623dc6070cd80851d75925755863264a31765ac418df0751b242e56751b54ee202b11aaa314659daabb182205d22fd224d60220c9ad8d075daad0e2e4c50a380ac4438b556820d46875db554f1f)))))
(br 128
(br 148
(br 102
(k 6 10 0x50d8d2865ad5f333655a6b74505bd6d4faea7a2ee24a798a9e829d4305316ca156a11429da3f691275fa2b056116e16f4fa298a0815fc7d4b4d)
(k 8 14 0xa514b492ba2bf4956e8a11b8fd154a41e6b3b11a4091f21e6a41535589074d5568b149358b512e62b70938fa85b2a7a4f64226c3bb8c73a3ebca0a9795f4152fce9c455d5fa4a622ae739167a484aba6305d889b2fc27aaee3cea1451862e9f572ae56f3a98a87658294397a668a41c9e96e57eaee329655e0b4f17e82a7a988fa28d4b4153365aeb241ce5da18a38f88714a60f46bb13549a9c4160e53e965fa8e7621c5314541c8731d8c535ce8309bc38a54197ea3121498a324d62a74585149d49b9c41c9351b2542c50a794f2ad760a59462d355d1f6d2535352c49a96531535aed2c16e6942a6b3d14224d8a23ca19e855d2669adc170226ca74d40ca53e06cb3d053d967b5d9893d11f5894397832a3441d967b692d649ce764d7c2869e143652776912781ad85096f65a1c168ac1))
(br 143
(k 7 12 0x1068741c648a55fa8cbb14f14a8d9a9415da7410ef314752a0c58a2eea5069a194cd3245054364a0ce71415c60e5069abf519351e7415d8a0a04409822ce8728d7eed146b153d1410e83798b153c6c53e9a988bf17f559a85fe2cb391666992830e7262875fbce82ab)
(br 141
(k 6 12 0x8750420e0ec90e30ee43aa271966924da94438879dac4ad9e627aa097e60d253b839271929dc1cae41c9b10a82b0452afd0eab1492763bd9cd69989371adc54d266282da4d622fd6ea7)
(br 144
(k 8 13 0x1434ed4d2ea326a23270260693050a794f3b5269a0a1b9f0ea5cd42fe9e53db34da99710baae3af279a9634a6e44ca53c146c8a754ee2a6d7e8a8104f6494b28b051da82d7c5295fb0d36922a6414ca2ab5306f3bd1706c96c94b29e3cd33b390e93afca7a9e768f16e0a4e0c838cb054fb25063043ba7614f6ca93054ed3ec9a59052dc5ba9b4929b3b5fb8c5b9ce26c64d0c2249f4196464a0e8f13b82a6baf328cd14983b2706295357494d2ab3516e083a3cbac916ecdc1923051494ed7e64a943e0ae5bb247190757ea6bf458831c73b52582ab)
(k 8 13 0x59cb396f4110e5bcd40ef6717eb7a28b771d94aa8835545bb8d61a084ed54a19ed5c9e8a52ddb2abccc50592439654bd534f426516bf5bcc4526ba41a7a2ca2fed75b20a66941bad3ca0ab653d5bb5a5e15b9dc1535d1a8c2bf2f6c9671675e51b7b5d6cb130c1b3767b283650673dae9ef3a28a0bccbdaaaaea6a216cb13b08b5d6cb28c1327034f2b656e7656d4f6ccd4aa8d9a7d04b28bf1055fd3ed731a98a5abf490c9af88f285576509eabe65b2cc4366ab351622ad465b841aac556f6c1b174928abfced7e2853b66d05c727)))))
(br 130
(br 148
(k 8 12 0x60a7c9d94213eaea873a4d722c90c14f82873a8328c50aad9210a50e0d5777d3c5b8c4df60e2dcb2b55422edce41cb4935b8d5cb8b9c16e9f71d973a0c983b64b1b9f0b43038cab24efeb710699a86bb77850ac633a5d30afebb1514c9aa30290a16fa286bac983d24938bf5b87190a3cd7eb717e4db9ca2a93c53294939f32073e3cb7bf8b7b5d9682304bb53cc42ad82085a2b5449942c164931304b7285762cac08a14db053f3d)
(k 8 13 0x145044d55356cd4471d042ecb70b7bad468a515d259e8333043d9cb7b2cc4245517482b5d2bf32464cf6922fca7b0549a0c6c189a2c4ea20d989d153d748555b2a9c4e8217ee70c54891360a8663272caab8b8a6b436c85169e55686d9a880eeb777b241dd7ee91472dd933da4c8c3142249f9989f13f71a189fa78ab356aae70a8885aaa8d920a8aab53c1b253e065a1d1576d915b2c551648a2a257f49838c54ec16e35556c92fea2176691aa93588d538d8b49779492cf3b39ca489f73826d3eb1292c5e299421e7651e922fdce2c4a4a9ebf314aa29351292b129ec545a4416e5fd26a22aad5628d51829f58a9e6321))
(k 7 10 0x2925344785f9415da068ad9898539937d29e306f3412b62e838ee341a7cd54d8f8c910ec53065f94746d4ee7296324bf29ed6326d31f145c18e32fb89306adbf8e3a3d267a2943666aa6a042ee8a9a889468439b2bb52aadd321)))))
(br 154
(br 142
(br 85
(k 7 11 0x24b530d9a9d1c21ce7479d21e69db9f4e4ccc12a699d1c6cc9ecb6732e9989edd6e6133b9cec92b664e27b1927b5124e8babb5c5957e2fcca4894b486825049f305331d345ab9495053313f21a3d0c8d8591f58240543202a19a67628c4788f3196a4fd0dce49c1c4b9265d49358e8e465672866317e8b5188cdd45448b5fa64a0a02c14695759cb3e0ca33ce4f1f)
(br 141
(k 6 9 0x54d2729249ee6d712e4c4a3d25361d298d94b55f8e90f6a9cc54f670b1cc61e3a549293652d68f43149a1926524a7bd96b07)
(br 106
(k 6 9 0xa2aa33b1332313d0c1abd2eea4cc24d834bb4841e77692c258a8e8b191e6b88f348d2650d7b9dc8451ed24eea218259ea30f27747a58f3246e7175b3a8651d67bdcee4331)
(br 71
(k 8 11 0x17550c73c1cba8a1d9c46a7d83571b2126c1b493117f1fa8c3cb9982a1a77211655f8c150eaf3324e908324ee73c9ea2183512a9013b5213680f258b053f5720f2127727bad846c97e16ab3a1ebf05fb9ece39d1fab90ec611ad91b23bb1eb3afc89a3ec9a89272644f9473b286b1b1449d62b292791afd164eca4992589a43b6ca9193e93087b28b3a1d4e21d3ee760d14226d924d320df651469f9d86ca6483a862344324ee73b768d91b249a1c319b249a6483883a4ee6a1ced6243de753)
(k 8 13 0xee46bcc90cec4edce5b941276c92fcab632922fece83a2611a5fb64c98fd449d8a1ba5134c91f49d3b2269964873cec1ad6e995f864cec91a6489bcd8a8b1ae838d741e4e3357520298d46ca2af513242ab044c6a258b353e119b9a87579191f16747d47431ae28ce247c7d2e8b7748134eebf276c9b19545f893b5ece4860e898baacebf17ed93263f511b2498652653b649613a4a5669671d2a1ef451a2628e861cf3b264cb65287235f94714f2762a2c8fad24651a1f4aa4654949c7d62b068a226d92922c4711dc4fa6db3832926cbcc5fa0e4950f3ccd724a87a9c4592707b990fa1ceea681)))))
(br 128
(br 96
(k 8 13 0x27c1f7734f14f3e86dc088da2c64abaca1568f22e9e41d5729d3f2914f99a9652ebaa28b9d845cec29d2c34504fcccf3cfd764e6554511a47edc47cce422ed6152c439577d21e4f69659c94d5cbeae761296bedd4b996755e969d93e0494856df456d2cc08b15ddce4f45a49a45893e17ec94591a2345f94e8b0a741a7e52058c6722310f74f106a1a7d3a0d28b08da79eca70f6266a741a7d1e262bf24e3491a831069890e194d23ea3d56e711a486525ccb9bcd132ce458b993d76558bb2aea28da2c7caea422533311f212a8e318b291330d72369f4b94a3e69c087189f4796c4fa0cab0e32d9064b12a466f62569e2acba610e99094b416535309f1a95a4a8ab27d1e8da2921243ab1c694cf4a3d4e6293)
(br 98
(k 7 12 0x4a45fccc39ece0b173d3d578c84790ea38f94d4ee534508fa3c55e9f29ae881584b2957a7ca64e093bad4cae8a9c16ea8f064d3ebb299086489b1a5621cf270b1a997502132b08a6c932afc2052658a9c1dd322b8a54784c82bd5ceec932a8e8a8b18711f75909e42fca2aed9252893029afe8aa5188bf0b0a54bf64d74294bb3b8c660d41b7a264ad169e9d)
(br 100
(br 79
(k 6 9 0x38c485c63e957364e3052ea569e49da269488f4a61e5764e2049339c73a0e428b0818296224c899dcd641441e526bae86b6ca741b29793c41d3a7928e4e4ec839ec9de0e4239e2751)
(br 178
(k 6 11 0x1573b96e47c9556aeb45099ae8959383ba3eb3a8cb0afc5c5331324f75a2a2c791ae59cd7939572b63e49c938f3752654a0995264e7747cfa1f49debe6351)
(k 8 14 0x7138c719dc8d1c694a5ca48bb2a34917e5d96f3b3b9ce0d6bf2adb29d073c9eea24e774c927a4a2cba91f56890a3e7739ea279106d88a2d2ca5c4ca49cf27ba832d155d2828128a8d0812368aa314198add5a55cab9574ea0473a2751127ae85bde6e755d3ba2ab7223114a2af45568a2c4eea23eab88cbcec256d155d15a585024153b71d441c60a35c93cc47d4090571dd4aa20a89e05751b22dd5aba8d947cba9ef4623e6ca677a157c0c9d1f76975584ba9ec8fd0557b7d148f8ad264ca584993d877abd741335f92a77938958f8366c35559d1f89d453a2de7188f1f6c3513c9435847394cba9ed4155c2b6924a571147574cc3c38eae23f81ae95daac9cb095a364e7bac85174f)))
(k 8 14 0x205290624fa744c9134e87996ca74092194a2c908b60ca7754e1e93126938faab127a991e47e8a23e1dc8745b189308740adc8faaea21624aaa23153d3a52c40a268fd1444c52c7e8a29e8988d8fd1487630ab5291a35c2ad071f40d45b2bb04e9c42e945a7d34b214f9095393d448b479214a4bac9e622a7272324a6c62eb2745927076916774c95b4f4ed14132b7156e793d46922c2a6a3458c4cd45c6117454088b4eadca594f9096729e9d93aadb20e393d74b08634529a83907318a693283a2d465152179e1c94d8c2cb6141e4f519d879a64a2a944a69e8792f25e9925ead163a7d368a8d252a7a1e5349929a7695443ec626541a8a968aa317555843887b2aa2b3dd68a94c9e3ebf))))
(br 140
(br 135
(k 8 14 0x9edec3b4b1538c951a2c499452ec71a8d0f671ae1b2a4d9c871634fd5dc72f0d952479b18b3d5d492ba4c7320dded650c971a7d3a0205e745b3a9cd760d2c58d498d9912d69a5644585da69591174d8fa4ee73b0c3adeabd1461d5745da67663c55d3258a2e3e63c58d9dce1ce631cf671825a4c516eb1a2a2c1ae73d8d8f318e7366ce2ae2fcd33b1631f36517bd2e8e70972baa293d1b8f13d2fdae4ecd95b959aba2c739b367b28354c6b10c71b1e56a13641b9c38ece55d1ed94fd0c4f8bcb076113eb1a28e720eba15469420f4b87b7c842dec54789ed8e535d3061aa8350d73c3ac7454583570f213c839c4da4cf25f9b44c652cd1ce419272110227dce23c27d1e8d49d1582334b10b0b34b1469734511a9ed753b4f)
(br 162
(br 177
(k 7 12 0x364c50a7366eabee9cad2777b0a7a1a7ccb976176a3d8859dcebf2c5856c58218f39ecf5b98c7c53a3ea48ccdd74215646a4c5af62e76086bf424172eccdd48f8cbdd6caa32ea5d732b9989a75bd65176d9246e71cf6ba08c795775113798a355b6549b0d3c4f8d74688dd09822eb4f053b9d3ed8ceca7c8ec253e8357)
(k 8 11 0xd536483ac48f847a352623e53dcdcec10c62dcee4fa74a7845ad74f47ccaa0871a3e8d28eae05511a9dbad3c58a8357d4b249da3e2351f22c9199a58a769e47c49dcd23ab93b0ab4582ad17439dc7c4194d9188b3668699d3c162c12869746d5f6e4ed1f2ce459334ed3c28283b9a4757d4b5c2e6ada9e7614f87a18a72fe6659d5948453b04559469d8a75044e8a78da3ecf5b50e3e3644f8bf469729d0bf35c828f6a7b396ec11465b9722e58241513299aa8ba788fa8c8f91a9d2776116b6b8bb8fd0410ed746b06aef3))
(br 153
(k 8 15 0xd52e4ba94f799e51b2ae39e9f6329e19b43739491745dd3e0e292d70934edae0c53dafdcf4f0ba0b14f479b8dd46bb069f07d198c16abb83862ae4b8ca69e15d2af81a7d8c35ca740907a0a751bdb8a4dbd2f0f24a4b9b18c54ed3f4677055b26fa08fca91ab12fb3d08f5588f738b93bb66e21b2b0d3de617ebb16a90bccf22ed7111a606836516f23502335634f0f3b0965beead3a27b5d0b5b4b03498d89316e24d4ef3608ab302d50d91cf6fcab1e172e73643673b61be89d13a5cb34c1c097d604655cf61aed3cab877b7a36b5b1d9c3348d4f556276d95c8772e4c922697aaf4113647ac4172d904dac556cdbaaba55b18f209335962c95a4c096e4bd72d91aea1962cd4e8d729c3353a5391ee71813353a1af5794a4d829f)
(k 8 13 0x3047b53bcc499e75b169596e343167a48e7ad975585699dc1c2b4f3b38c896a91b493d183671626cdd459de66bda6923037111618d22244c1b296b63a1977116a68b3da69363adc7c5f95612298d76caa08bf2ac488c6d9a6a932f0793cd3e5644fd0e7650e0e28650eb23ceb65d8f8559748db665e30491b0e162c560e6c325565cb0e364c51b262a0451aac62ae6eb710f245855a2db2286c1dd67661cc1cdd842ecf2276c935d16324d760b569f210b4ae36fa48e39d86b89fb193ad909d307024ec5c9e46ca76e20d9c0d9cb703ba75b29fb1dbc2dcb7ceeea90b5424d82275b2aeca69e35ce30e3b18e32e53ad91995beeab4d265e1713ccd5a7e64b385cb66e36f1e65a42eed2669c6e2589e45bece1923e9ae6286297769b8a04b7d04ee06b64976811b266d04b14fa7453ccd605692b2f349b06af4b))))
(br 116
(k 7 10 0x1532aa6295b1b0815d96e772468d98a931232ad22628a2c4d76d917e5d852d26d71164fae56e175a08a5a8b6447936931226b951a3c6c20d596c8a9b5d273355c94205b2296761771f24c45a36d90bb8f9260d740ae4bb6ca944fa355721)
(br 130
(k 8 14 0x28e8dc944f9553169e53c1bd629f83c8418aa714e9f32aa9c968e54453c8c5155353c869f3114305da3c1e369389f286bb0ba4fa86a7d1c8dd564254d4511e54c9f58c9ca19434f8a1dbd53a7c86622a298b3a5d0a7a0d7e7111ea1943bc94398b0652e70a1962556a3912aa554ee62862d3d5b50d827194d5ca7af23258a38e860c92eea3551832531223d7960cf490d0e524a50f11e558a8d1dc72198cec9193121e99107aaa6351949912369913d4884ec3e63251670eeb798d1428eabb8c47d3c4f929a7c1d2648d2914a13ea7d2ede58d31a99554c653253bd45934921e4f8c524420cc545a372109d246aa2fcbb47d4446e9341928a2a4e71116244e253ee35929f4112f24f2311f4fbc929aad4626d9)
(k 8 13 0x2c74b17527cfb6913a204fb511594eaa252d1f2b29360d045be922e733526c229eb9173632752746e821765fa3c48ab42fce29da8b64a5a7a1234d2ae9e11e17d51182488a281122d5a7dc434862907033d7388b2c25f9548f2a245a37256c9472e7672cf3d1ae5d98aa19699e97428f753054b929756d464b8cbcd4e7b4f9d8bf3148d975324a2b151660d749dd6451d6c6b8ab60974569ae3c89da34a7192ab60d3e3f21))))))
(br 164
(br 142
(br 168
(br 90
(k 6 9 0x50c4c52743d9ca187d23e4343d2cb115656a4a364775bb5c9d87712540b66a61330113258c668a4045b9ced98d85acb758a652594afc4f56f514a2a063252e52d5)
(br 162
(k 7 12 0x50d3b59d3d0f6626fa48529529628920a8c9612b6432324e82acf6504493f3b2bf238c8b3c9c8fa4a1f9edb260e5255d1f2de48eaf43157a1927c196f90ca486bb0ef50daa5bd2724f675f824d4f2112b3d6badc8c92e7392748d7e58a0a2ac5fa4a8fc9ece9082ea567ac92ce908d508f4991f73a567ac1)
(br 198
(k 6 10 0x4a49912355a542fd3249c326c33b17f2952849e7761116ab4ad9405fa455640b66a6b088fd2e53250d747e9650e46d5)
(k 8 13 0x2d6caa7b8906caad7e64c9455dae1dd6e4a444a3e7b242915f848a3d92a509915694c941ae0e9b649050ba55901b096959d4bced9494b3a55c957e652c259505a98bf0f6c95583bafcc912673967b2b0636951560c1919137d1139d6a99d928b3ae2b0c942ceb73263639d56952463252244b572a07749d6e64c6c2ea4aab4a6aa2c4589931b1ceab11b4a87b5585faac93052ce82961a5b3a9ec949291b56d577a551023e89949410794c6d7e649760a091ce9746757e990b75f92964c94ca4a49492955b3a5d25291a654a6a8a52c4910ad829292ad9d52a4a89594a3c8c156d9a994635c83ca4ab4f92946cd75aeca1aae71aad791b2492b044a23c9120456a7a9293b4f52923294c3d76365014a56e60a245d8ab649829f2e25ce629ec8caba5))))
(br 96
(k 8 14 0x12954c8d91f94cf479c9c21652264858d89493d8d836a7bd88544b144c6ce9e848f1a48cda59cb725dfd5309b2e9772ae5742cf69648c8f9b64ed50810dad54491b1574b9184ecab4a6fe1a67b4b49d3f251531331b62873c6d2a0bf98a7b1b18b252625bd31a5b574a13e8f2cb4bc68b08b390307a9925a0a622f6d59ed2c41d254c6a62c7479ec6ca5907318ab419e72742da4449434f9852468f4a829daf3d41c9ec8daa287290b16bdeca5c8c8962c844596b496a64953b3cc8305ba151249ecabfb384053d6493d59c815b891cf5aa851d21029f48eae936b84fcf441dcc17f4b46e7b630e9558c61568927d2753838b3abf1b2b463e9674963496ce1294971f4b12a92d9f8261167484e942959484d353a19275a45a5274089ec8c777b28624cb15388155a2c5590679d9e3f45)
(br 141
(k 8 14 0x82d4c58ca45acc57b077214fe5b8a9afd57630895f8c5324b3a0ab74292310555b2482adcdb8114757e460ab1ed0aa52dcc54487754cb7316de20e505aeab09348d4ec51de6badef721112a99e65b86ba6353648833cc0f6b12ea9cd762921167b9a0f7b594891933128f3d2ca4486bdec896295313d55ded65648974a106ab3ccc5105a993dbd92735ecac92dd0a0bf9da7a85153b3cc45897ed95ada474953939934954317349a0e73cec7990727b384056b48d8aa7129a996793afebf45)
(k 8 11 0xe90b56acf454e97312521d3614c6d29387750cd71de102e96badc58885558ab91afc6b923b08a748daa94b16424c5575a4b290142c9c50e522fcc9918e9938e9286c9b085857e2058a64c9e0247d3d16f2323f2758d17328b2a647e524ed53b4953262a9a524949f54d29c6954b3a3e54cd583864c1d61354f369a585bba45fca42257e48d8a7492364d848f852afe0eb09053a68652d0511699948b0cee7b010d53a451d8676949611674ee3244b567a2dc2ee77072193d0bf53ced2345ac68b63))))
(br 140
(br 162
(k 8 14 0x24aba9251deadabe39ea25dc8873d9d5fbd9254fcec1625b9933bb3860a4323a7864ced23af855cd7afc8c9296757cb3e5525bd8f344ceefad50bb206a22674b2d73d6095f4ec53f2b332d680cf59365296baa4257c90ae4559ae5dcf582102c52af3d6489d28cc14c97504b60ccc50d759da8cab95760cf5635909dc045bab4a7a76f35f94f59c9da66972d6a7add57648c793e91954b2ade91a75770519208564a8d162bf834163646c6289e8ef572dd92851054593a8da660246c1857e46d8a99143c88abe452e4f49ea8791c2b55620bf4c9aab1286264b54957e58e0c649ab05a89590bab297753f2a205734b045a25ae5d88f47cd7648abad7c12d7b158cf58329)
(br 153
(k 8 14 0x2e5615042d573510c5545326a8a7885b4c6c9d546fa5a551b296f14f8dafec931415453a76fa8d92c4e83eade3677bac145596e05fc6c9dc0a04c11235585ca056f519482e6d2810f721081b0d45da2e2909a49098223cd759cef25a4daa584c123660c843e96146d235164c948396e0aabb1aec53072a306d2287051daa0d8497a9f1b29e77ca49623c47a536318194d4482882ca60218a6b2fd029d18a738d75bc6cef5d32ac086baad7227c4f85656264b051f670306eb676ab5c2c582c5be86b98b4f17e2b5aa1a5012456259593678d96713f570b2b9ecebf1aa5a551b88bf829671ae9f55d3f173d)
(br 165
(k 7 12 0x2a32f2a3231516a951b296f48eeb051753058a324d56b864e656fa184e86bb05aa59593611da306caacdbe762d4102b92ea556cd8c5ca745595964b06820d7a7d8c6ab04a1965354c96bd4653252824bf32506c218a6b95462b5a829592dcee9d0b56bd44ab9ae4975a53f2ac194d742cb1f2fe5deeb23cc8c6b5460d76533d)
(k 8 15 0x1633d4945aab63cc9ed8e9e9dca4163695753a6085fbcc596cee327743a8cbc4283257e5bceeea41cb39cebf2dea21e6bf2dd2fb4855ded632fa2ce7939d6e59cd75f449ade5f690d72dd4f978bf1aeb79ddd69a16f0525282847c146bca5565d55164afe4a16253e0b291ae91cbeba16e62c145596e35d82d51261af69574d248cc548ac4504d24955148b267b1b246414348c11f469ca97383192326ee4b96e6511b4b83ca3697151649dd4f566ce325511e4c1bb9ec5ad92416a24163691978ce9ab9561497a9e1236fb3dd4498c93065e2eaa3a7c941c7671825dbd8baa8e9e4fd367641c719562ad926297223e9ddf49da9f6f45dd46b9931b2b22e69a3264ac1a0862d7d5593b8db2422d1b3492235c9162ac4af82eb6757efb3bbda462dc649af8ba7b567b21))))
(br 130
(br 98
(k 7 10 0x12f6494b2509d1314eccca0d2e4a59d4739ca78dda44053a48d29b18918bbd6e53631de53a76962536314291a529d999671a47739c7494f94a9e375d17e3554e29452d352529e361035328ee30ba448c9a7e743267629ed598d6c5f9aa8dcbeeb21)
(br 100
(k 8 14 0x54ce33bc52a7b9911624ea22ae36910aec05519497129e6cd464b5713b558a113d48c6d7112299953a3d464a11ba793f339095d153558b8aae67512a32194c1c5187f1f55646d2514329cc90738cd91073e91e46d366928c13b2541a7c6c91b2432534afcf606ac8525a8954349571b48824d326aca443ea325aba5c41897c9529ab9214a60e25e0f72f718528c68fa7ddc2468fa792f71d5d07518545634ee1e1f44e87b45a3e9e0d63ed449d97ddc908bbd4e4b675f8e315190a4b672669093394c1c5464a9189d58c2947d92d4653574f9dc499232a3214a8772964b5094528a9d0ef512aa45ab413a7714e66516467d7788b60c92b6445a7a852d6aa87d949dd7eb7)
(k 8 14 0x2c62cec2a0c43a6ea2189a2925a8ca60e484c294383ca5aabb123ae871a4b694e8b1252b745815592a9652b39dcd9a88529dd533642dd56a9c8c2035d4e8773cd25a8ca6663a4b3d4450c8793242e653a50ec62c66f2dca517473a0e99a8ca4252a53b94e214ad5bc8e8a156a55552f12f14b3db3d3c52885aaa24aa9aca7a768f09ea950a59ceee916e5ed7560473a468214f99adc83a2b6443cfa50434c06baa883ed3c5ac8f80e5ce741e8b298d94f48c3647744c945b94aa98ee851c6558d60d671cec56d151214b6723d25a7a471b0a54c6faa2901d79435f5221de4a56d44718ad1565be9494bbd122acb7a794791a2e42bf)))
(br 128
(br 148
(k 7 11 0x3153d0a7c6d4a236a59eaab212aaaf96b25f6557e361025b87b2054abf11b93881ab96ec94291b1635f0a54ed2caf93b2f4c837926b1324b713da78b787927afc6cb58b749e5f3160d1435e964f54d2a8895ec7711fbdac444a9f214f6361933d2c421e63b1a66bf4e84f50ac9242c50c918ec62054671afd1629e93d1462afd2118a9893da2d7c4f5265156564d2d835d)
(br 158
(k 7 10 0x9d316e30bf719562ad45505624cc28e9da0acabf52855dd581294afa76ae8a156d15932716e2ac8953d7e11e1a50b456082d34f5fdd458b069a54c5468b5f161479c73b08545982ab64c8417f75a6834afe8a2fd6a276a694155afd4a08b23d7e6056f3b0856b92715d1e50aad931b)
(k 8 15 0x15fcacec97a76aa93b049d1e69285825dcc12ed1555bd8ba8ad19583454fdf409db8cab954a98a25f7d0812b6fb5125e5f6a657493dcf2ac1a2bb48d8b1608bf97858c6c58b0446cc1b4ccd2fa78c14fd342de364bc26d837d2ea97d945f897b5d375518249d1bb292f2bead1cec117356e4e3cd5f6bece2ed6b97d968a652a6ca8b72e81fdd45464ec1be927237671772fb2824ec1b3927bad96ba5945d47c93b8eaa7b648ba95f0a583450bb5523646c9db48c146d1fa2dc4a9aaa2fca992f8dd3d8b4d58cc416138eba8b15daaa764e14a98dd4b4d344ceea24f75588b174d763741)))
(br 116
(k 5 7 0x51c9c6b8d78daac102835d94b2145b5f843a9a815056ea50b99296e5d4205ae2dd168dd054b21)
(br 144
(k 8 14 0x15d05cea671b14b72e91325192c1961216f651ed2aecf439d4155923505ae07b92a25e6568d55b891d346a91f409614ab5d8a306bea8325648beced255bc35ca5a9a0429f839eb5443853ab676e33c855912a38c543c941af7d938e32ae8f3d18b1f45dd4ac9595363e11f7d6145db5429c3542853d1d0f2ae567a38ca6d3c9f1aa23d0a43c4f9a44db24ab950aba79f4354aba791221cab4fd664a3cca98859ea3ec910e5bd2c5b976798f339cb711e0c7990271a9c87a3e43e7a7ba2b042d3830b72ec9f93d4d479286ba554521e3ca967b51)
(k 7 11 0x27cbb51c9d9574b0b73daae504ab2fb3b939272ac9396f3ba59273cc60a673b654204c6205567db483ccee7da88a34ec40aeb710bf4e88f508a340d8411fc8afe4e5bb04205465f957918bf5d92faad468ac91165d97e5149d22d423248b10e4593aa1296be8a5a1ec6515921476322d7228b3b2ad7e81b085fe0d53276ac94fb185fe053b4ba087d192514bf438bf5587d0f7ad79a06a2d9)))))))
(br 144
(br 96
(br 143
(k 7 11 0x2ec43956e31161567f11a7b22e8af329a9e8a2bcc40916935382ed1a2ed425cd15565d0939da5249d562e527a28ab9293b4a473a4eab156899c63bbd871afc49a9c24dceabb38e729c8092764aad174f094aad1a0ef46d1562514a724aa2aadda89)
(br 157
(k 8 11 0xd75ddccb9bcc53b8c498ab17733779012adc612a7b119799c6872b6a1856cc51979a2c414f21e52945a4d4e5d12aa2945ad8b7d645c91b458c88b10ebb29c42942b72fe80a3aaba188d2c442bb67a2dcad92a24558a714e3bc7398d7664ccc25602e33d8bf2dc80a9cd71015f9ae6314e5bd0d162dc8f35c2a705478ed3ca52a749d3c92a8a949473a44a4d733778e716235ccc39e866324d1e2622ba2c6b172409ec1ad0247a4d4e9f)
(k 8 13 0x515930115649545a09135b93d27a449164fe0c7b2b2a2d050e2dc9f53bb45d8f241c8729d1f0503c947458b4d2c8f4fa461ab05a7cc44fccc38c8f769626acf54e0ab4493f07266a99078dd7ca698a2ae4a82892a27532368b4fa0a4c4069e4a4a7a4cbe4f89321c474871948ed04beab27e0e24644d0ca188b50e9eab0839fc93a293325244d0e0a9f4194524d1d112498932c68a2868920e9382a7d1e29f4512a628abb9cf49488953e0a6515151d3d44a4626701324a6a4627aee9e7b0c54591921443b1513415f9672049f28691a1c3cece4f9ec79a468b1163d90e1da40d15054fa0c9e8894790228b311459e94480ca69e11f014749f83a4d4ee7)))
(br 141
(k 8 14 0xd929cab18c6b94e1dce729cf622c8f1cebf55bcc4b96253859e8e7b5bb8c1de3e142c945837b25361c649aaab10816a8e758931404a9af71d49b14b95381f4de478ae838ef2548f47d2ec91ae3fae5562ac8b26649bbc43ccd49a9c324b651d2ee35b9740baa2a0aa75888d073a0d02ab23e73ac4495e627aa0b9d06a55f88ea82d927aa1b9c79926cd15628e42a2e8679b5d6e5148d5c8b116220d4abf62a2426217ed6b13b4cd53887a9d6e18ad5324325aeab2dc49864b5d565bdcd421ae58afc54d7e204a0d1c3f116570e9507628f6baac38cf638e82b76c876d34a0aaca69569338c6ecc622d7e5385c93d64a2d57438f9410e34b8612c516bf1017191612ee349adc588f67183b501b9b1526a708f4b9416c474a82d8d4d336baae774f16e33443e9ec5539472c44394f6baac22e8698a32b76c8d52acb7509cf23)
(br 69
(br 186
(k 7 13 0x2042768146b9c82891a551e71ac4768f6748e31ae8948efa29f3b39cbeab156405022a6089a1a967649aac54db2816b8e71af3b6aadc15741468d95054a2acb71b28d35632b928251c48ccb431473dcc453e33416c92315f2b927131274f738478ef5888f359741f5ae49ce747a7d4f9db24326824d840b2423e768fac57e0eec947c499933b51840b9c40b543588180ac54ec5)
(br 168
(k 7 12 0x2042460e8eac421d3b47d5647d6223cc4a9b052028ed14b0d55cebf11f27ed6a186b92e9da844b983505aed92265857ee7af8e715635c773fb646c9ce9f1cf23418a1cece70ba56b663ac92767392915b456c9310a56bcec89b9c295556bb64ae48cef44c9d93b73a9c89a7b418eadc92925469aa295d2b9)
(br 213
(k 8 11 0xa738cab06ab154f3118b4106bd7d9251ced3258a0d7afb243b54ec5b9a841af83105ae994e9a1955474b19885ba0f4348c5556f4f17347a0b645f8ab3555d0c5589ab4da7894d3d539e92753e822fc1aac55397f311573d41e8ee71592b289a1a8e504e34a69f1f05fb16a624cf3dd85fd85bdd6553125acaa6890c52bf6120329518c7aee5dc46c557ea74fd198541452a525c95cb48d59e8bf326bb5f0b153b14505615bd1235ca74fc76873b)
(k 8 14 0x988d7326828398b4f1922ba3a1aaa762d1c4a4836486b912ed07b2eb258a3250714ec5b9a8415615d1d5bac2ae994e9a191d2c662056d7d074f8a52acb74485bdbe9f4329f2324b47a0b6432a7aa08a2843afebf1393a465ce8e41c948815f86564c045368a6ac669ee72b6a395515657057a2a0ecd1c694b14ba3b4a52c51219241d63711634d2ad29a7c7c575ae57529c29298294d17187d0e8a1ac56b34a2ae4ae1dcd71ce31a8a94afc50daa50d62518adaa70f53d26a762864d0ca1d1427e873d146a1afc54efe2c46a962a3a19e6a7af8bf2e6a9b5c4f9d23554e5fcc45385fd7d124fd0e3b3b))))
(br 60
(k 8 14 0x62a8409fb0d0e3a53cc53569a314b916ed59eb9c6a8ca7486ab143bb25461ece95f94f1f092a3b699883258b25ac8a531462b8cb916e51b567a29ebf314b93569b3b076b154e53d434c411361a1c745c933247436ad34315aa5ccf5ce2631d534474c5409047108953d7e25c9f718ef38d194c44790571d3f8a7b24e979875ce9f831762254f5f8b12ed8aa73a67638cb91465db563f7509f53e761728f2474373a3e10226c9e1465dcef06d52694351)
(br 168
(br 33
(br 116
(k 4 6 0x13eab5348fa766c8ab4ed6e2de9aa5)
(k 8 16 0x3370e7d48c38d23c5ad617f8b99d3ca7933559715ad67a59134a555c3e745aca7acf8b978ef41ca7afe6647663ab2aa92e3ca7ace48cafacf33d1b9c77a9f3b192326031f23a41d4330f754960a35cb729e779da3e2534513e2ad4a6ac746ac15ce29ed725e99d9d071625b91d2eac292c9c4960a768a2bb45dc16e6a124f3b2031f0ab93a9e53f1e53d1341ebe15733b3b9c9e32411b735f48ee1e4e476621054fc1e664ccb5b8e5ed91df3b47ca7913b9a469d8b0a52bf99b9cf7af0c9a28a6d16025160a2029290144f0f2720e252d72de9f4309492540b24b94f85cb5d5653d6f331274d9454a4ab6bcbdb249c4064f4f0834f957330c9afa0ea7cf44cece2028117683a7d0dce25e4f69ed73be77831b24ec8fe6cb59cf87a2892a9473b0e92d15da44ca1873aae7aa51b21c5cf558e8a2c1ca18d650b346cafe0b41))
(k 8 13 0x29b052b4554d74755648d4f5894f105a7a3c3da9e53ca33ba9676112a52c63e1628d2628fa0480a4644a3c3b491a787b2047144aadcebf1aa50849b5c44d1a41512bf6c8519dd299d8d544c3dafdceb71254684954e816a8ab295d2b917e4b90220e9539cf61c6bf2dc8fa5ea33b88112a770ee518f6b711f3e942ab2e85f9944989a514c21055fa0c6aa6cca811564b9367d1ce8fb3a28c39caebf2ddb27b082a068a2e6936aa5277a78a7a8649d292971f4547555156509277317ee7918948e3468a1dad2940b6494b9c52ced3ec9))
(k 8 14 0x1413543b6823b4d51752353b14998a7c6682c910223441a1cd7558a0b5d6228c5654582b8c504a9d15ae13f453ea046baad9228c51a958a24aab234a55c9431ae19d55d557e71d1c4154d80cbc38e0a1ee9a55d3d6ed9112919722465c9937d19847a24a392280d3c418408f68353b1450e9ab928257545409aac9b388d26c4da0a43a04b913148d268ea02a70ed2250648972ab2f8989ec3b8f649c4c6aa9d6ee70d71d2bfa189728ebf35e9e2acb93145c8a1a254f5f98f5a15a6bd3c6bb145591a6aae51e3143269e44afc51a9dce1d3431ae506fe2fcf664c9474842afe3b3d52cec28d02559c61ec52963451e611e3ddf49e31aace34496751497aace3a7858a8c24e81769634538c8cb558a1568d2b2a6a7ad53a5731f))))))
(br 142
(k 8 13 0xd925213149ceed2791639d9b28b17d9d93b6c96523c9db566294d44acae24f53b466c2049dce76bb14791a76bf276c9a085dcec9ed646cdc44edd36114791862992939dd049d850d02e9b893b276e9b092316749cee8243b193b17b9dc64439922fd5654c55de55550e465554360e76d917e2feab29a893b17e4ed6ee923e2dcc9546771928250ea21dcb791852aaa939db64bda7616f7113e44ac551a1ca517452c28c8772048fa0aae15f59e8b194c676171a2a048f6c8932ae232b59ddd4649199dd14d9091a4d6e43b185c65357131b4931bacecf2324b0ca4d7a8e324ef3b040adcd58c93b48d65648b0d5e529328e55e5248d31a9b66a333262193654984cea2173b7d4e83251373116222d6e2ce5bafd57436c86aa9c35c9764aac53858a9d162d5561675baac87432ce2dcf7330956485ab14d55386b5ba4e771b)
(br 140
(br 153
(k 8 13 0x27614166b65063346b498418ded913a35a4d36d715d6c89f9dc1c1ee762744ea7d269707d5851e215519483baec6688325cd69f4ed5c13b4bb794bab94e54452eae9d25d921729190d3e09d298b67713e6f5d8853644a4fa9d28a4e833a5aec218469f3d88289d46d322051b2ddcc94929aeade97c8c9749adcaf93282905ab9456c9294f424c9764a5241d77459dac4515aeab8973247b9d856ad456add26d5)
(k 8 12 0x534596c74f2521aa94a4e9f3d1aa94aae5469b3b14fa084a65f4f12fb2a3f41ae86a96e9dc3cd716eada68c91566a8b7648c949d9455c7c334c949cee7b1b2824e9291f4b9608a0ca52f0a338e5e77ab9312a3414a42ae832509d42aea205564c49558d35b24c45dac46baac596535d1622ae4664cf63e2dc3e91eab1569108f649569f9dd2c43a764ec91a7741468a0902d71470f94a0a16eb1aec5ca5246b5d5647c4796598ad45c88da1d6a5193d28d6f0f0932625d9e8a743a26d716a5bab5aa0b713acd49c3c274b749b5c94a768faed620a8dae9e53eaf291273b129b293148d5f29f296c9672beb293e939de5453cbc957a7e350f9496527c4a56ee39da346050a8f93b47c9da3fa15892353d1f989574ed1fa8cf59345))
(k 8 13 0x5d46b97745165ba906ab087905335653a5051b55a3437a82438fa27443945a0a04ee282a5aecbf55a942ac852fe469e842922a8a94ab929330a9aad8325a084e9ab51304a8a9ea196f33551918b1aa6a1c4c20ca16097b64c8e8a16f2516f2399d9417f3392cee622834b29e83d14a7ccc649560ee5da74c15b93322c4cd6ec3d45264c487a2ca7a7a5b90ec142d94a1850d3d43648bcd0ee214f50a746ad46aa0bb20d429d28650b06962c458abad5a7429cb750b045c64a2e34faad4666307714f61f570bb50c9309f99ead3a3254313e4c57733609434c424d92c48c94c9ab55a8cee5305)))))))
(br 79
(br 159
(br 97
(br 113
(k 7 10 0x12d558772dd43210abb344285ba8686d99487741c42ade430526213d55c8490d16924c676242850b759e43434c65a16f431565bcc5b31d0852660e15eae4c49a9c4838713ba04a4871aba656a0463ec1c3c922775c86b1dd9717f6ce1c4e8ef4b1573b8d9bfc8d6f19)
(br 131
(br 65
(k 8 14 0x4e8852b88895d0eab25a1e6321d642b9155acac610eab8c86b70cab4164e14a5c8d9d793ce92e36d90d843660a3a4d98e96310a558d95ac763223b495ac82d6c6cecc475125c4856cd0e43452febda66112e9b18d958e8616a66d5d2d15174d943bdfc3c96a0fc749df4e478749e4416e27496caed910a8927706484e9134b895c50905476ca564a5bf9d45a88f50a4c9e1d44999305222668a19ead4d64d45aa043a53d5ac450f29)
(k 8 13 0xaa2d486244c64593c50c96268ea68c60943435d82425092c4729c199c2ead67690528757cc8edb2a1c465215c8a513dc599badba4218e6799480ab2921d6c544752a23aebf16064ca50a49d7eb6a195d466f0c99483050a8888e3a475292842b90eb3c442d4c14a5212295b2dc58a30ea670854454657ad8a321c69214a1a1aac6083ead5b22d4d2105a2c85295088f04b6aad93253a2229d3e893242d94aa8c07d6cc768a3a47d28652b537811b9b2858211d4ac656b450b550ca4b66b0d62b729c19290b9508872cd6c6bcd80892d849219e573831ac5286b40853502d9a2a5224294e2c1f4875b5ca8cde77))
(k 7 10 0x88c6477252466660b5999171941a463bd5c94a46094c4505a5e8e6220d655267b270aa1d4e22e319a78a10b60d927aad29abdfc2ae425149d1cc39aae336743890eacd5a1c56464ca523302acdc451c763210a4d5b31943d5d1f43)))
(br 96
(br 137
(k 7 13 0x29aafd1483aa641caec9d1f05296464895bd3a4f4b516f355c89b24e8fa9c445a841ddb67262648438ed93a0e3f23d7c838ed93a0d23a294d2cf3526b6d085196ce21d5f83d06c210147c9ea72d28a7992d2e4749728323c0e623e2e5b072224bc9eac32d76a1ebe51488bb48884796d62872de4757)
(br 131
(k 8 14 0x36494de58b26c2ae524463ac59114da3c88a3a1ac37a3e536308cae422289c5aaece20a894d858aad1e59c4e9bcd733292b5a6a2acb9365499085cb9d493665226c8f2e256a9273aae3a3b47693cc5e0c9aa528edb65b4325a1629aa9c64cb54990905594c912182a6ab5993010aa359d22860b7194853b9c4f54e47ca49e936ab8e9273a4a12be15d575b2428ed0c285111bebe8f26ea614224294b0743316c19ad4ee72024daae667311911e74c7455c86fa2844b4854785d1bd42ab044889a7a7b0550b26524d4829932115606382aaee264ca41cdce3b4abaae8a2d420a40e0efa64aae531da19454744171e4454264ca6c61435c9921cf0533557191355cac3210a166a4250c2599258e86a182ca6668328a8e841a3e5218b0a1c5d9cd6e7136359bc4793a2048f2da0e6623ea693)
(br 161
(k 8 11 0xc658aac5091d969291b296cc70e1ac1f1626f39adcab9294c4b62c4895592931a1c12361d5a961359093cb1558e61cd0e1ceae8f27a8291d798e92326cc15561ad29105908ad8ecc407539aae4294c04328814d5565c8ac902ab2e7062e41d51d278e6ababc65ce3645091d6ceac475da5b1ab16db22aced96e1c8e847632d955d5c8e94213a73558ab0569d23823aaefee743a0c748e78c8949422c4ed9696c4656f2308cd5d49428814c65a25290d3c76a0b3d50aac406c24a494c069e5d43ca54859e85bc14bac042eb05bea537f28a94c7632e73991d4b42cabecf4ba91a1448e0aa123a5154990bb48ea5241529476624752980894a144f63b4517240a028ecd4204964d67b058cb9d06a7)
(br 167
(k 7 13 0x266ab52c3a647572fe52e02a9894965526ff3d91c9c479275597f45844662e756c2098b1dcccb5894a0a5d42d54247dc6233dc5c8ce60999cdce51482ca48f91e2d5b4982ea4685202a10aa9893327a98d8d9a90c449088cd14b2253015089ec6488cce62e7055c8d219ea62ed41a9c908908284e783c396d4b5b8e929226441aae233153901101c1bcc1e73155d4e4e9b)
(k 8 12 0x514e923a524ed4d6433d08edf50a23b7d27b4573c640b955cf6624c4becf5458e8851314d6fb110da27b353a8b25153598b9e3223d276334e0ea42cf7164f583161489021f35835b9ebe445562044648fd19375f4980eab988a3b3d1355cac24f583a2c642233d223192a8d20bb2133505368cd39aad07330b5905bfca67a2537f8c9594c49e9d32910a23e225e49acc5cf19b1876cf442c64b88ca568bf9565b9ed4ce64648f54d26404d9112871d2a710e21d121654d663110db1953d8c262a7a99cc93082ca54215782a867a51444736c3adc88911588d68798bcd375b)))))
(br 100
(br 137
(k 8 13 0x48416193d7e43450b0aee8a66c1449cbb2de6212b2724e5bb360228a5dd9cb78ed944860e93935242bb1724eadee213b314cc4440a0e41c44a02b70bfadd67c494b23d19568e732515530e39ac67065d56958415a27e658328c1c205451f9da88c9ebe2950749c5066219b898388f4c64eb129652cee52cb983a4ead3183ba4e26e9691adc4d53a8e89d8cab5332d119969458293225a572e506205052e442a5aad071e2e5b07af9512e48ca5aad25a4149d60ea27707709d3b9ad3282ade4757)
(br 161
(k 8 15 0x856caac20290976d188e8a25bab35721b0961a584898d568f1714151d568ada597f4f49ec8448afe9ec7556e30c1a2c86214d9518d92028b5450610a4889145aadc7570f2358ce215292e4c6122544f2bb2c4e62042b255336329d09d4d632b941b9c1950a2c4d93c84165279358bfca4ce1bc42b9ce62146b25a4b70e6f0d74b13a13d82a14e72371adca899ab58cd2e2859692d9a812b5f96c05511b2b154c96aae3a2e2810dea5905b08e7a9ac4b8a0a5c505a58aab66a6ad2e463e924d65aab908b2a6a81242335430520a1c4a558b665307)
(br 131
(k 8 14 0x4b51eb18e799d844788fc1873dc66641571b1ca49aa4e25a8f58c9dccec20546eb3b2e8e31d063414de0f23fa5c85c60e64dc9c828c62451e39c86a60fa479421f48f2848f5f0713e87d478791c526509bc13a7d6ca9424ce740cd652b10aecd6324ecd926abcab225692a0cb431a0a415065c505a5c85c61b31d1b321a9ab44854a4652d2421565a81242ad51e6ab91294292d4e841cd441a140aa48d762242e8d4613b35121489a4a12521748cb34a3968a3cf4a390a15c62bb1119b1d10a4eca482a2321a988910a4ea0c19c9d911c598c44a6c6693a838c91112244a6c8390d9e66ab)
(k 8 12 0xd91ce6c90510b2949d8c49d4c5594b3b82ad3d41e0d5305ae42a19ec8e4e4cc55ca523ab8473645c46ccd6324c49320e536310173873aece649d4c5bccd374f0639d88d4f51d5694941448af33b08590ab6960b31926b612324ddfc21643690e24752142cf556464ee08f55c648c9deae2c54909b55c849a8abb496751ad65464331090d252d55f165245849155c86ce414ad2aeff3da3833a6c3c93a6b13628cee48494d6d1925b3dbf8194ef314672e58441643550a33bcc496cf44ed3a42c670e6f1365184d99cbf88ee8ece6b05d2c828858cc8d6ee3))))
(br 102
(br 91
(k 7 12 0x6913a5cc44b09354b5734b223232223a52751874a74b91322052d5ca8c93a59dc969e64f51906724e229ea335b0466de433583aae4b139d0dce4c4889cc8e87373d0c8c86b1324d888ef133783b83c9dd731324e969b1294989e98b98ccc98d3c0f3194cd0cc5921a1c8ce6a7)
(br 88
(k 8 13 0x14b2232710e3186399943111afc4d16224465ce6ca227d519350814d4fa9d242378a1227320fa9d24280a048f450888ba63102a3238999cd42515132935c1c476024a494a42d9121568a308e8b448176d69ac64fb2d145535059490590a860e4b53b0fa50aac9da5b4b2764493b2383ecb4a15593b2332da5c1c1b507909314f4898ed1ccee3050a6662226421f437873aba84ab957509cf434c6522424f14d176535724c534f2514a594cb6020ce56b64bfa7a4d4d98390f2d29e1e44898cbf9ce8649b9e324c431c1c55aa74324e5a52735cb4938e94f0e65d1b46c932a9d7453c6d5595b57652b52942c6b9266abb38ab4a6633588a6c0acfa4d90548d2104b2ecb51656d33142e3242a793199a86e72b6998be97473a6335a1aac71a86439191cc8ce61053ca46670d6651c67393d919cd26a7)
(k 8 11 0x9893d27b0794c4488894a6e02f31351d29906798b653608194a0e0e13248c644a50301718444e69153aac7384dc05e64748c834d0e3ad9204989d24c6329906771a8556ad26a29e5226656d67b1cb5310249e4ea48c9a9251b3d090d6e7a4d55714134c9e26f309acc4ea4ce0e13d3691683133989cd4eab889450a69d4a32b686286830244ea6320ece9bb1cd40ea9b7381f4aa569d60e13d889b48b2627353aae32b9)))
(k 7 10 0x93aad4b02d947194382baaeaf431532348ebf8e93cce716279a1d024794b04f39cb63ba042c63274ca69e9b0ee12ab147850ebe8fa28a109baf8b6a50814d8a324d1eb194c1c50ca7a0f454d44595721748aaa6b271e65c535a7a6c4a4419474f59e9a161506c6a396c1e222ae76a232d07ea194390d34a1956b505dd0642117070fa4558d14136b7b1847d3c2decee308373845a6d6f43b8cd632b9)))))
(br 154
(br 96
(br 73
(k 8 14 0x1c48d2a7230abc8ea6956b8d741c6f4d84d8d673ccd23539cc25f1312b07358b54181468a592ae8794b83a226b0aa3ca0d4e0d73a4b6710d741d1a889ad36812ce83919255ae41a741d50599919898a2d2c4653a416faa8888a022f5a8b156b9c48c9d58b5c99a22466c68096276a9e9e23256b9c8caa60d37320e9ea78781cc4fb98b9ba4af4f252589254f488c64aaa720a2329d58b5eae2e2b6ccc4168aa9d2ca5cec94a8a0b6c4dce41e3ca2dce6608db3d16974f16154c82ca66651553a5d5e0e8f)
(br 136
(k 8 16 0x20e0ef9e9d4f21d59ab7ae47792a53d4c8995b539274d93d22679a6d726b20e107335396311b3318d364f489ae27f3644f54e7526693933aba978107536697215c8950da31a0ca74e88391989a5434a32a71338c9de49d368994bc089b4f642b9358832e44a93352d731324a5ca6ede13d79a9c5394b2ad3647a9d9c3793d30289add7224eab9aca7081486669b29e64a0e52d71de0835393763a784abbc8313d54ece1ee9e03cdae9ef341a9c41a6e9620cd72a6a71062524abcd4f4f25216266aad4ba9a6e4f31226358b187355e7a8c9d4f21acb193d41ee27530c4cc9dd5e7a8988ca452a439132773358a744cd621a493a0d0eabbe913614a5a671926c1067525439ac5ce2c5af4fb78bc96290ccc162e7a78a7d2e4f139490f27a43e9eb9ab6899942ae3b0710e5d87926213d226558a6ea68f)
(br 115
(br 71
(k 8 14 0x8eccc3ca0a8356c9ea4a5ac29d07638c9192353d8e88cdbc60545b588d2e6de838788c81d4ab1dd99712e487b990c368eaab23a7310f82a028ea0eaf43192173415694520b338c856c064f13121b88acccc565632116d246671980a3a474ab094954d73312996a76406667325a4066683abc1c1d4f29095936499ca441c3d63828b111a5c9131d4c7d9e6763079255070f8c87320c9d8f6d1a861e49541cccbed4c3a93358c4e034f)
(k 8 12 0x23446a54b949c4cd13b385caae8611b450e69535c1c46ae649e622cf195c890d1ca2956a3941b89471d46bbccce0e119469fc81087414969ea744868287ac676ae4b692da091d61e0e476ae2e48dc791d4b521a3aae868309da784670e6b04087cd7570d6a28811ee6623281908204f6ab8ed9d4f7990164d8f233454b4b09194768a4665a54c8cd152d9d84668ab0d0ca293b3cec26b99d9c5c51d23b57a1c1cb9a62406874f3992d3b44f5564f4ed5cab41d6d25ca0420b338c9194a4ed41481a1a7506a7))
(br 108
(k 8 13 0x9789138c64105919ce9e95054d632339ab420a524a95a11a48cea6b0d70e55738ab446a5632ef23221c829d243887c088cae4f21e6b1c66535729e2ad5b47a18a390eab77a0c4064e21f692348729ed7133a7905a19ae35c8d43d5e320e68d21ca7b5c458d639907570aba7c9d5a8f252203614a64e0d4279c499176910822acc61c4e6b1a9881245724647326447972949e56a0fe39ac42c487a9972711727956927232814a894a434310647957011562ad0e6b8430f24ce526b5bc651a9b)
(k 8 14 0x710ca9912a3b432c0532351432c633692e4b48ed5cd848793350d01abca4539de406ce55d1f530b95b8abab4761195bae4d64a4bb1ae0e2e463099d5cd7296b8731acab9aeb147832aad4f3b0418832e8d4b19968a534877684c48f55973b088fa984ddcd611577dc08a58c1e06e69908747a768b270993694b4e89da2ca60206ba0f53a5841ea76735e4e6d2d45596b691d254e863b4b183d163a49d21192a3c1c89c74329922cf27a489d0adbc967a4c9ec255c56e9727948652ba8f0ca35c8f4ca6c23e92ada9c065a514a39af21087237021acf2ad0655587b2526b43de6a70de21eb124e83962ab319272035703b438df0761a3e7669)))))
(br 97
(br 131
(k 7 12 0x1211e4a528a0ef194a92951ad41a52d466ce1a6869d15a669452a3295aba40fa23e77114e84b92d4eaadc64445593b3c94b2d3348c89dc464e1064aaac55e233b96a76c229449a229d94b244e8551e41c46b34a752a1bcab47a44404e9a2a5213a2dd155a51819b2d949d40c6e33e90541a7556991764e8799997338c9d9d8e3274bbcd83ccb490a5b4327a90ccee21d3154b496c868eb9)
(br 113
(k 7 12 0x6ca0a5be472f12e456474f12352e5ea79430b96c92652e234f4be5c2e5b22e65a10faf192889b36d25a2da9d88bbe962234b9d94b15a5cc869e10f0f0d943aae5f671b2649195c80d6d9b1d0ced1924c8a19e57319408ed0b94e8772656a21f61173716cc64e225b6725b55888a5cbd29296a2a772d80d5c6ca5a9092d7683aa4c55b663a13aab1327d12e18c993c93a9512f6ca5a90ae62347)
(k 8 12 0x22c3c9dab517208d5587951573578c919055c84af4717297a7b64b095a59e332d101969b24b4d93384ee32b8a026914652d72d9069809b287ab9052ad61514a59dc3b84aa76225cd6b151a59ddb32722a28c51ae5b249880cce22444d99388ca97733bd5e9e8f25256929129498779da059a2ad455a88f0ee5594a0d29523d3b114891158456d142229d297679da52b72525584a9ad6e4a4ef5714527676275574764853d3b11034c65114ed8443d6e1deaf294c91511f1912da5c442ae2a1ac55d6e2225b11454af47090a5aa2a2cda4552d3c88ccb4ea12f4f51935c453ab71732524567a8c9ac2463275ab9dd72ef)))
(br 100
(br 85
(k 8 13 0x3bc5892a274c0ac55a74c542b56220d9a4a89d256d21333992f4f06ba2d5a245374728757a98a3a0c8f518ad23ca8a6e4ed91de3bf0247890b35c623d762ec929f4ad4e848bbc8f1de47aecb63bce32b448a3db33b22a06d55d62cd3e836c5436b65322ed213344d9c647906d94a8998ec3e9b29b08b6b8674d9cc47a8d223bc32846e30fa779c6950cd2687da8a0d3b110aba8ee3a18a2a547195a6d1ae71a76021af2f14688d5e320d738d624a85c935466d026a0d46222694aa74445c655ec20fb5794b360f2d)
(br 93
(k 7 11 0x415290f63ea52286e7287875c8544fab0a741654674ae439cfb293bc1c25b113c8e913ab1242969e4fa20e5b1132da1e7713a474abbc9e84ad3cee2334f50eae4b4b98390749d4543c9385b83dcd439d92741e522875749ca5c1e0a8f1452e45cdc4c652449d1f535160a49ca1d2461ce73cc1e529b)
(br 92
(k 8 11 0x2823bc5450ece44e4f2d12d8c84ee04334fa4ed444ecb62224319233491678ccb40f2e32a296a7696276671131dc44e9075262a30298a7449d2f4ed4483c562246441d3b1114689a86a9c565a990e98a8a89ac9dab93352c988f31519a41d3b511162aa79a8c86224844ec65ce464ab91393c465b290b1c65de0aa9111625cc6ef23c1e62a456a296c1d620d747cc49891548c6459c8f83c453a54521097b3cb4a2a5a90c642b71153d574bc55c73b)
(br 86
(k 8 13 0x59c0d697a1c3d2712780aa28a9b34914528b3354ece93cb441d477191e15150d4b99d9ca488f73d3d474e8aba7461ece1c89dabc0490ba448d1e28e8a48dc71528dc4908a9c559a4553a2329d3344e9deae1196048fab95132d14c09453391623d312046b91e93107409dd3a4c4a8a62b79dcf315a4c144053a0e635a76920f222c7438d5351663156c9194752709580a334522a80d4e5a990d941ce639ca3334589e502232a9c1c35916d74e8518abc3ce679039c656298834cb6029d478359212a651cb4f246a5c18cf24e88d4bd2dc73b)
(k 8 13 0x7f0e69913191a264947b1cd9a26691d5c409332f35a7415652267296687f0ce969ad321dc91a4c204ee8ca22ef0a2a4f29b69053d8cb132ea4cb8d3a7d08b15743cd9949c6794ca6c518cd4042659aa9c55022426d13b90a5a7971871c44aaced054ea544b471b657131863039c46aa9d0e6919d84894aa49a44ea4cd982896ae263091499196cc142047f8387f0fe7999ca53612c1c65a38c9db898c5a44b13ad741d27051194e89d6b849d3b6119b5383841e5a8ca75c73b2423c911668d741c77c453b293e88e8fa790c639ca3116639d818cb73b3660a910c69d83cc050523235b092d4cc9241c83a4e6320eada332988a751eb1)))))
(br 102
(br 88
(k 8 12 0x2641cd2d6b93d06d4ba0f792973171c449e93d44e221639d9cf671af5743e326b1318e90735e3227696c849d9c7310a3a2c64b223b311732113a5cc64d6ad111222446e67b1ce88cc448e3a2b50e263114893450f3243e626b3988ccb452e3222c3c966f298c45c64c46b262e349a9c4768618ca99cca5aa71d9883ada4b98c92917598c5443e87197380ea4cd0d7319968790f2e3131a9a05261573344c368873cb8c465721e5c656c41dc719bc9ac9e9338cb5c38d0e21ee32e4ab4c851e9693a669a49d0f10e9994cc6229b22a41c992631594915908a288bb4ca45c9c6792c24c8e306b4e92c3aae4d32d20e50d3358d561ad435c84d98b9c6ba52175c64cd3a938c8b9d8496de4318e6d714e718e353e1e4b5af19099b39af1314fa58b494ee3a38e387cc6227d)
(br 92
(k 8 12 0x24a53c7726e52d90e651cec50d314a5b250e5a9dc5409d3ab66822ea511333b98c644cce62e70f538734d83dd2c1ee976349d2f89c4441ca5c4ee21ec41f534ba694711396dc453cea9ed8ef253cb8aeb4b49e621f42de511d6e3334ec1d5222428d29a569d6e2246c743020ec74353d213acc632e70ad6ca7624f310b99d6af3d296a78ba9a64f130d6ada6e22f3019889194cc98c55b20d98aa2347136e719988a664ed118a956c64ed1524a9ec46a22b4e328e8303ad0cc68394f3b28e90a4f11458b39af11485434665aab)
(k 7 12 0x94b644a622f3098a6c96c65321c68ca0c9b6c86cd445399dd2ab11a4e84ec95022632920536089a42691e51a0fe7726d4b29136528754aa05d22629b07748d025143ba063a44d3120652e925ea592e29c39a529b98c444c652223314ec6532b7262146ab8c9434c5451313aa86ab38e3a50c55cc42ae631d263194c85453345093a99133ba04a99064d8a79daadd2ad)))
(br 107
(k 8 13 0x242969b49181ce9f233bb646c879a04ad529328b0b12643da04366a2969ce8a20652b506b3b88e0ee458abc8cd7194c919232aacbc92a33056c9231ec732469358a7444e228a8a1cbc7f6c91124a9da5e420f635bcd131b2939118a87b4ee42634891152c1ad2210719a5b648cd14359621d5293f858a267b1b2269ad2315296a2931444da444a3b64fe43b18b1c4458a5c46843154fed91da1de2a4f497aae22b516a44444ee76f8a83bc541e67b31a27112aa46a22229116e1b3430d9a1aadd289c54488633ce76155a1d3d476cc85162524bcb3aae97ade321dcd9769ac0f639c65b2b14e820eb194c5458a2711145b38b1ab95716f6197c665ab9)
(k 8 14 0x55e861575749e9e465628f0795296211b4504374a052923e864a48f266a52a6498a9cc4e6b1a7a6c48477146ed3a64a29676b9c7993aa8c9e621454cce6518999e642e78c84b6a7273cc1d363a3a4e8312141879d9ce7478831e690c3c1ad5490a3e4a7483ac3d533cc3ca0e634f4d853d172311126319b8aaa73119baa92a309d14f45c8c388d6a35b83598d2eb1038a8e8e28d2eab77894a4238d3c5c5162c4ab8aab44654621e518a3b3a431973a3c3a55a242e7102978ca0c5d4ea31a5e909d20ea516ce90c65ce28a90d3c368d64743c454e92d8d6485e62674f59531399e56e9ba181eef2686aa5928eaac941713c93b990f375a5cc425d6f1512e1ad62075ba93b4b2872d25f635bc65c6b9))))))
(br 144
(br 96
(br 162
(br 157
(k 5 7 0x193d7d7d6709349d1e50e52d7147618d7a1bbc49ee64a93d16e6579926a7)
(br 164
(k 7 10 0x127464b3a4e4f447b5ce71d327af84dc9d56c915d328c91ac5d5090a0ca8120e8574ca453d1e21cb72a6adc9d364049307380aac59d06870bbb3a4ef353bb49ea4e52c22cb742c9dae54e8654cb3d2c59ea6b9c9e0f1d)
(k 8 15 0x2be478bb55b2420e735d891a24c947c14564e621d1eed22629ea653ca7c8ce61925894498c151e9308323c3508f6b923a7a0f2715f4da0f53429534a893c04ad464a0c1d1a41c35e9a82d3c55973471254c5aea788383c9f3a2ce54e9e9b24e8f3bc5c88118d05cb8b147a52d724e58c1f1e49c1469a8293477aeca79de21d076b085a590720e8310e7393a3ee6d92325097227a4f6524953d559734341839995190c93290143e334310a368324e6b1328b18cd3d1e20d4b1e62050611942902833cece20cf3afd0c949734f538083cce1e53432a74708f6c9734b83b9c44907428892c4ca3b4c9192952846a0a5d7f12c94a464bb67a14e325af5f1af47a99732d)))
(br 146
(k 8 14 0x5644197349c1448a62ed1925cc53eeb3b829da2b4ed35c3c89344b9ede8f1334d8a5a6e265343ca9d2641c41d26e714e93bb51e24ca741c6f14f41d4ee739d4c619362865741a4e5fd2726274a8699d1c939cd4e2860e1134312d3668693a0c25a6cd0c67a393193a6c0828920cb307319072cea7a4ea75d853e86a728e8394d5c547a1a0dce1b2348ab59244a7820ccac99393c49d8641a1ce947aac738d60eb3b365d21cf4d4682acf44ec659e9e4478ca891568113da6a7626c8f55a34a391353e9a20f4754d4fb8849cd7135b839d4e41559d622b9)
(br 130
(k 7 11 0x791075daac3260e26e628f1475a5534086b85553cc51e931365591e2676d8c84788f58d4ca1a672983b642528d558894645d54d99a3298d3d1e129a7ccc0ca79b094da7cc4b0a6719539875a45a65251ea7412fa46a525a567a9cce0ee728e3995628652079a2543296b88149c3992655d844487922457534a54e56c39cde35d9343161b3bbc5f4c93286356cc40db4f2e75fb08e7b7c651f3b)
(br 74
(k 6 9 0xe74ed271516c63b751ce8e89118c6b9ce93ced924f527589112234d476de8f23a83a2626c73a9ce61cc911499ea0eb113d49b9d1e26c4749383a3f2b53)
(k 8 12 0xded70889ce9ee72ce20e8e50d19468bb24699a3e221134727aad4be5a464a7a87b17388d27b112668391d4c686e70e91954f3bbe8ef1ce8fb7aac1ce8da69134b4d8afabc84d2444ccd7af9043c997333d88ae45e4e92f2b99e91149cb70ad39ac5ae44c889267394faecf46525a49ab51e13d88ac44467ae783d4c7688d18c76a1c52c88ced0f6f4789ea854314349d07d698c1cd4ebb28639a0e20ea1df506e714e73a4e475d230d0e8f55849a9c539e48750c4f457ce7012aa84b6a7a18e3ae9948872768e8877691d3b503610e7539361daad1d29b4093b3b4e747d4c29dce3b4874cd27478ef107319ce83098df5cea72fa7485690d0e8f3a84198ce723d16043439ce93a3c8ea22a79daaeea85)))))
(br 97
(br 131
(k 8 13 0x2a35b17294d0455895192ab2535ba4cf42ec51d6c5ddcea21128b0bbb9d454247529a4d14356554854191ea52e6521226cd44aaa2c30f45c0ca455571c3cf542117ab59e924a414b29193618ee0c94852b663b6d504364c98ed9c27aa594a32156c98ed7e5b430a0aaee60eab92b255682abb394d4a42ab25aca9b752e62e6b294d469f332662828da29c62a256d24223552eea2a12832d558e91563ac557347)
(k 8 12 0x14f4f41ca32464fe44ae48706ca5a7f214225426c8ae8b558e95cd1ca28ad558b6ab61e2850e4cd43514ab1de9e4a4665128b28a88dd42534950a220ee796cd464e8f1421128108144d144ed5a50a1ece4ed4d1424ed0345079528896483ca15432912d29f114ed16b95b8e945545091222576489122c8750aac3c8a588a2ab9a3bbc1f495648a1cbd0e25c23d555099ece284755554f0c6aa8e450d04225920cf5550a468e4a453cfe455253c87942a245260a9da54968f225279a4a856e43c2250b6d504b751cb6c045b91a324a3d267aa15693d091a3c9497c643f84a4f34f4bc5572e3))
(br 100
(br 150
(k 8 14 0x16194ac458838cff8310744aad5b1d4444a6d69793b18c97aac49c48a3b084ef136d5055a15b530e3a9a2c50d12a32822848954cb9458492aaad3f913519b4ab451565095a13b5ca2450c459a2e4ad3cc944085db8860e3aad2a6bb3186ba3c47b8e7610647a8c4b9466d2aacd55a544788f27aa88d2b911e23e03833188f9d89ea0f1194a9451c6d718e39d92f9493b20418d3689d4c2cf434bd36408394ed1f4520f295d85c67b4528ca52da4ec8f44c755a09544b5c4d8896b9df67044b5ca1b8c1a67a9bcca834727a51c1c508efb382aa8e0e1446b93ca3254a12068f490a38eab4888e351cbd5685)
(br 69
(k 8 13 0x8ea6c4150224c8544652891de445c63bc4a692e3508a3b8cfa20453dce939cc54d4349ce671d246ca231d4d87d244465451f4a5a7b9c3e8f32747ac4939436c81769ea3946e20f2892a647b64939023a51528a84778976ba4ebe2249324ea18294507940b5c93a3e76ad12757cc61d32950844e7ab898d29888a32c46b8d250cc651a2676b912e214a89112ad548898e8e51c551cc0da568e942ced126c98dae085319b34325c50cc62f767aad1dde1426c90a89143319152a341aad1c44c9d0602ed0cc6d749d1eab)
(br 168
(br 60
(k 6 10 0x650fae311171a548aa768d06cc9d6f47913a99055551594aec39d1132912252829951e174476c2932ab113eac454e0a47471db5b20ef8eec676ad2527391527ab898ca4a2b2988871c5676b9)
(br 72
(k 6 9 0x1530ca2eb3a11f3b88ac4222658aa4ab90e9508479941ceaa47a5622ab1c60c7550c69dc557212388d555655095739027187d2840fae388d5471a3d5667)
(k 8 14 0x12524c2855b4939c92c4449a767390788a8c1acad448774452a2b4b9468ad50a5c7182ea056211a41dc6635695612a469cc5895a4b29494a0e2b47d7199d2e2544692c56a944491a5290c51dc683955464955d14a4add48390c255de57d29839294d99d76d90ee3d95a20526414a5494ad6c85cc1dce49446cf6221f4b728699c1ce720e4992f88a7624cb173834414fa4a84ece70ac5505255023d398e728ee32be41a23131ce88c1d4624ad939c92c442ea2249572223075595a2056e7314771a0e2e5ce9d88d25622a3129738a59d92588a5caa2541ad728d22a4ed5a92a04929ce9d89588a8c2a8ab4a83b8d6b94692540a5c6239c6348c9315ae307d5895a559cc568e355a5ccecd)))
(br 60
(k 7 11 0x73ae4e31c6495722b48f204a3711434d9df5f29e9993316e8aadb436c85b65f6154c97834a62855692f5bb8e93050b96b87739d27126d74797328e5cece9771cec254b12b49ec3caa871e267b712886cab44f55ae30d27388aae33d88ae4c6085496aa50ec2d924a99859dc76d97d260a13644ade53990a1b660a27a98b8e7627688a265238c739b29b2c252aaa7d588b8b8c71ced5a0634a67b114ed7387)
(k 8 12 0x20a9da042552ee30e74089b5560a9dadc38e92b8abe29676ad0b8c44c6515159dae4a18a39b343928d79d84c50b4714131a226cc975a0e3a99466bb6471a4b11aaaac8888c9ce7656893ced7629ea1c1447ced0225f554ec4a8a3ced22b1306828979dab5c6276e31c67f13b47aec28767ca91a28ee3bdb6482a762beef44c89ded275d89e93b8ea549dba55a85a29434444a9113eb8c3e883b8d228f10a38c71c45229b5594506cc16aae328650c3ed3dc64dca40e69ba28a1c1c9b948891cc829124aa5c9da45c6b1043ce69ba290528e6309751cc73b71ab44a8fa4ee8e556ce2aaa3a84889f48e286478388508583b8c769ccd94daaf0e67)))))
(br 102
(k 8 13 0xa124c224d90e6a1a1c1c39a9c1ce6cd0c9394a6c9192924ca3a86d9b0863a684b4f68a24cd9aab8c276a726e8a53d4394adc2049da7a73a28aadfd3d7193d55ab44a5124950140915624328d920e8aca4436120a516334d0b294a2b1158889112a10898eb648a87352ced5a2c4d939ca2cec1e71310229d1ae792c4573510364d69b4088115c365131d5288c9b29b0ef4485517536812aca28d910955312ccd14ba889b4719124dc7436686939119ec1d62102892da8a9d238d12a1112528a0b8c8a9b562d90a1559027794f3b56851a04b748ca0d1c929d22c4f6a12527794f3b051d1b815ae7a0c63ce274192c45728b10226db223ad92855a26ccad4c2235f9ea0ecaca48c919253072531d3294b4502ea24752965214ead2263b5558840c45732d)
(br 93
(k 7 12 0x6a8f41c9b0772068aa5102948e75c86724c739494ce2a73a783aac543479331dc8f2e5298392922ab17788111eb122a41cea92ae6ea791339381725b18ecee751c49a862e52999d3d362325bd9c4493747779434a54528a94972e71720eae794927a2ac60f511ce5b9025c91e2ddde286b926614345a5ac60f2d)
(br 92
(k 8 13 0x2cf752da1d48da0d54998a0d9ca3cb54b0720e1ac8f2ce478e73241ca6a7655d3cf623c1d6a28929683252eaa4a865d4ea1d6aaa281b69e8b1cd3628c9755ba441d45286a2a369a59d430b7a1864b388fa8917255168319107588495073ac4483ac54616e9b0eaef41c99a7711287293c82dd373141d111562b89b5ba0e2c6322dc4f46d044d92e83ca517150793f89d9d529459561d4ad54413caa4893b54563411072853b0d9a1a77ab45aa3298a823d16d92444bd433ca76969515662a4b68ab18c8752dc5f62a970c62669198d6279a446c8554b95524a81226319e67548d44998b14bcb451d339ea260634a67b2327b133d818d2275399250753d9fd6e2669dcf527799e4a996e14b3b24b2779a2e22d7)
(k 6 10 0x54424cfe0eea510a998daa16c9e43cd1352a2c40513ba845a94ad9284da84a7c8ce7531b2968d90a56cd452d3f8a545d1453cfe3a4a8a4e7f5087f0b66ca2d4b29)))))))
(br 97
(br 136
(k 7 10 0x13d2622de7b4f18238cb99ed1c98ab255e7b3b27a27b23a793d171b0cc68e2ea94932b71324a4995bd5c5ad5bb0d1e5f1527a2b29edfc38eb29ed5c5ccabb0d9e7610751a7ab913a2850ae3a3843a24e3585192aa2ac83b3cf65f2d0891f4d64c85719c87489472cea3a76a22633d0654edf491a636f5a93d24a9784acf6637d08792dbc5baaf2960871d1c1e732506c3670ca4cd5e5b4b)
(k 8 12 0x4942af2548d45450655bcc44ea0e546af290952853b9888f55c47cec43a0e41eaea194b044c985147492665315091a8894a04a0a168a3349596c74979314be0a8e8b9149a1a865245430444a7a856488128449ad48552c9427681668712768142c74216ca1439945971a88429038d27b7160ca68a147558b3a8f6308564b068b250894ed496084296ec1abca696e912f968b8de4b6d7cb1d14bca9f33838acd84b1d153313a5a847d8474d155a672965167687b396352c61ec665e972f1265c676a4d3c514b92da97675b929514cd8b9b9ccc2393b1d89491c6f4cc87ced4b35adc4f4b99984f51e854b6964748ee15714f447ae676570e3c39062a27d969290d6b99996356d9b9d8911e52da59deaf19))
(br 100
(br 142
(k 6 9 0x129294a4ac450d0256962cd1621e439a544092ab148d44334b16c8929226ca0448a56a3331534089da52815b962292b16c84a5034142d14528546bebb2b626204b766951277114c52b2d)
(br 140
(k 8 12 0x2533d2af3b27666aa210671cbcca9c73124729ae821583299e86b44ce32ecad1d22eaae4b4b10a4a860a54852e67a0ad3ba7a1dede9d08560ca60a2522ce891f53ab72b64b3315613d559750a2962ce4cceecb612969daad2b2d1634493b2935f53d5a365625ed673a50f0b13692b99163491a93b0894293ab729e4a6aebb3b9574c466d442e7679d8d7254cd19b814c50ac19e8cd275724cc6315dabca4b08bb2e4479aec1c2ced1b45)
(k 8 12 0x1534f466aaaaed2c5c8a16088116240a4d3a1835742d142ecc62934f55e522bb294ec6093aaba588b0675da145f5029d1124e93d2244a6924529298df50ac1a2c94b493d91860d2d5192897956246a3252a22de8b23a497109d5b9762de66584c10eee90e94e98371a2d9492cec91976558774e891a768b499888b0ee2051258b341cd025d9450fa5dc952642a74838634486068b57428d72dcabc1d42c194c149484a9634f989314a67a4a53d92883254b72ec47ac4979294bd254ed4494a62083becc529aaa4ad912a2a7314a67a4a64ac1a589d1125953b2515654d295d82eaecf2850abca576a509da756e227535d94b0d33d1373155a565b11)))
(br 85
(k 7 12 0x1195152d2469489158c544b6224b5458c88b14791ac4a38ab642268ebb2522523da9d47918c64f5193a42e9430511e94a1d060b954c9d107378879190285b8ca450850aaf7194c1519a293d46413141d1d2f54d2988a1e5ac1)
(br 88
(k 8 11 0x51494a62616ab1128b1913341c97af82b4aa45d04ea2868b94c548388acbd334091941d1e1368155cafc1e52bb049a04f20fa7b4e8366334513a465b2091afc8e2315232a284f6be94c8e2a7b5cb5c3c9234cac2102e324eae15150a0449d7676265294ee622c2abca42c35794a4c368459b68212652504b0ca502d98a89b4c424eae9dca63a283155145aa8ae329aa2a743eaae949c62b53a930e32d6e21e5adc2cee32cd0bba98ca267298293d5144a494d166691b663248c91cf491891a3d6a5bd534ad2e22c1)
(k 8 15 0x145a48ea4bc1463ccb4eb318892d5163250448ca345a5b298a8811463989b94a9450c9394897ca62aa15d83d917130b61729d1312053b233d8b5274d6173434590c1b29d91a4c5ce66a19434cccdcbcde2664168b4f919cdae4644caba20b4f464b3291b24484bebb294c8949b572224d90358db1594a644a4dab928d048e89d6c97244c4ea8c455b29da5a734ccc4266829492950e3a2657229452d14a2c74948a3a589da968b2523a94c55d281668790ce8d12a7b13a515728b14b94850ca60a10444d7432913490955c4758888994a0a7b28a4a50544a2e46204224d64dca435937059990c2529b2ae6b222a781fab9ee9653e47130f28c973a284dae719998a126d2f379334bc82882dc68b4f919cd82b7))))))))
(br 119
(br 142
(br 88
(br 108
(k 7 13 0x1027906551836ad536cd14a4d93b5b87135c9755b2455817d26813e9292d5364cc83ddd5f0f226c99c66a2838ce8147aec4baa64c8488eb5511a4bd16761ec3a50297998a1d1c55a347495a910813a94532a5c4fdc68980ca4094d0e910f297a9e9c8e234455163fa6433a0e9126a8a86722e8a972e822d32b729222c4588b8aaa2aba1d1e462369b25d6abf)
(br 143
(k 6 9 0x21cbb32498a52cd08f27a9dc6423ce349cc6ea355194c6a2b50ab619921496acf43567b31146538a7a8987195a92966cfc8c9435365210f3f4ec4092b4d55d6b45)
(br 73
(k 7 13 0x95293452525d18664c8c9fa764a8fa4a4ba16e3fb2646324650d7a4c1495449b49d87138d290a37b2e93f5cd49918e323d127919221c816185d14f2318a8990a44949ae0f3335d840a5c40a2c94a627914e91629292048f61c54628a79d89186b449b4ca55d3140b349a9499d98646d512373b0f33d2929b988abcfcabccc4ecfa4eeea99da4a493f4cd03510a79daaf4505d5368ac333632b5)
(k 8 11 0x13f51494a6315047c1cbf9f856a268614aa2afcb791c849e8c94a5492e9491176114e79448bfd1d192863392ec927a2e93d5251321488872dc9726671a9d9a265492aea2a7f195a818e3627f458cad494b3457d7b2c2898d9319fc84d33b2769e8b3afe36226bf3241bc8755b0e7e15552682324ab192d59ed1ca4ceca4a260874892aab618d551cfe42262af9aa0b6c355d1c30e7b238a83f26a9ed446a951558a4cf64715043aad862a691aac18a8dab3f031d25aa5fc6d6b11))))
(br 100
(br 85
(k 8 12 0x38c57044c452b0746c22ca4d1e7ed903a4c2526d29ed854142d14368205324d4a489428854acb411b42820a265a5544bd7db2614f6862be8924c49a14a88a1a2cbbb3adcb0943a8ace5cc2451343afa5e761b496aaa226928514338e9291286b79f8a1994b99c67b0a5a1d041f4a54492abb1169e83e9854a4f543449fc9ea86069295173d2789561cf64fdd222c44a4cc348c44d0e828527622c88d4692445514fe0e117491731fc45412ba468f21)
(k 8 13 0x2533f28a9fa8e6709182921949dc429125152110a899488521e99a862349690a89abca4b6890db494d06de28381556ce1ac224e743abced2e2263d04292b5340840d5c8594a36cd0215ae73a98ccd9e361028594cb532b714390890b542250b4504a9bc37a4c839fc1c419452451e2532d514ef5710a458e3499320ce8b9dd1d86244515128526c1ec50e5a6371a5c4c8851de527f5f81dc61908256be671dce74528225b0755e9290ca576a51492268a968814644ee322051927b4942d149da932db091b2ae206777511b20b648f8d9afa77450b7a1a262936750d7f2da082649294532a0682cd04ccd4e2d9a88a4c14968bf6c8c349d7ca89b23a512514d928b51a483991e8912e939ecee42ad))
(br 76
(k 7 11 0x14b2927e267614093f94adc316925594323d292ad871527e4d53fa9a524a422d44224c34107a6ba06860670f503712b2d7a489b0ee5c5355f9a44db5e621319688b5bafd56d90a9cd4b55251325a44d6ad75b84a956b561c442dc5855a42b0e5a2dd9a29216f3f61b8c12687618ab90f3f51b544aaad6b19)
(br 108
(k 8 11 0x2048910244a8c4a4ea4a6329b2423a8754493f24291d0d1a1d4890f28d08da2a2ca4945928449ce86814bb1442902438bf0dee33a8369d53628a8799c9d955a9881a2cb52eb52a21a474a2661a0846d1642ad102116ada193f145a9945a3c9438e8e50ee63bd350e445411214bd0c4868b499d9491c67d27e37a1e7724aa4a6e52a524211aaad0d160be3fd1c6d5d845a328d13f50d16b708d28e42a8a4a24693475f830a248515a16ea348512bb5285ba8d6aab)
(k 8 13 0x4854525225502cd1499092147849a9a9d8cd214ee4fc5310b4351a068aad252a489fcec939089512e1e4814a51a4aa4d3b669452929099a8156adc58439de5531850226a818a85f830a1503494ee42ab1615057e2058621d29252c3149919125d888a939961a16421032911639cec1c44ecee81a288148652c366a94454a4c8490a3d8613b5293b61c855628c2ca925d93b05755cfd86524bb14755a76c390a9427e8da1c43aadaa254ab61ad62291)))))
(br 138
(br 85
(br 97
(k 6 10 0x4b45654294a5b5525297d5caf8605d36314258d5686185aac452d97a1c58a6a1422bae450ac66222c6ad264209dc595db09bcaa8bf2b9fc2853a28516870fe15c9521d3a830a1418de3faee2347)
(k 8 13 0x464918ea12e6348c4412949a7488ad42355ad9082a434942a85aeb715a16251cc40870321a38589236316248822e42b73ad541fc8ba786d5b8ae4d445ac55a1468b15d23476c96329f31085484eb3d0a1b66eaa4cd445ca4978e64a452517210e72fa193c3668646ca78a4cf6471148ac5aeb90a1c18c5a4c2fa0ec60e941d8c3a52696a4373a389d282854b4418e6a1a18a4cd5311479ad0ca1cbc254a349531a385f1be5e4bc418de4c53523d1cb72ad8c50d2a50e5f2d6caec50d5a14156cd4b10bb2a96f6324610381556862b56e8ba3845a34a1a46b1438991322645da3645a05734111b5c977294281734f5064621e5e29f23488235224ca7507552ec30f4fa9a46123235885d8a348d22b9a89234595b62c9adcc5a6629ad4cbaaf69ec8d3b478889a8604ad2ee834740ae498931aa9193650656a665abf))
(br 88
(br 136
(k 7 11 0x2c65658731149949314ccd4246a649c6c2644ee566a1865f833b549d5aa1c991262e6c75f98d1c5568e30e820994b897afd8cc3a78d7146751aa871735f9ecbc2665ea0941a4836ba5831725fd7e7b23)
(br 80
(k 7 10 0x17624c9dac98610247d8d1b6cccc4e959237416ccbc6a8828d53accd2f3c8875051617341526a32118644c525124ce9e932669b6b957153448c3a7d261e5444d9c4a893ae913b615dca4bd86d264a1d1ca1d7c8d972d90c3add24829326a9069e1734f0b7998bb4996b811326ad253731)
(k 8 13 0x2dc4da6225d720f69d5b89d5db5c12991a2d4ec509d439074784c6b29951c47ade9145b0c0df334d88120e4bae54611baa9d50f1f445ab4d70a326687a6ceab95b843a44970919996a1d69e9b236a39238791b205227b0b741cea48ebe50d0f949238d897245028b5f9352349b2669aa048f29e519353f91e17ca323c87631294d91e670814a5364d48148943479e576d928243c3caee52334afa52bb409334791950459cd7a78bb2045da3dd26ccd4b38d74f4a78c9b333133515026a91f21b982469d6badc2048f878a748840a45aec516e83a8ec328e0de8999aee92264d951c489b2524d93c9050de8f356c64f4e94eccc378813556e2652f2f2668783cd449d5dca6ae93)))
(br 97
(k 8 11 0x3192f28d0e9d09150d47519452c22068b3556ba49a91e948e31469143cad8c86710e48a8cb588a64245aa4b48517677408a0a524a60e85246773a8a8a42a09d447d7d5a4a5114e8569dc88a7488a0e3b91141c775192374a2c28e1e56cb532b913323e0a0f2a8aee5225f310ee878775dca57228b412dc51eb64a4d250f0e792861aa87a3a2c50d336a98751e837314745929a8d264253c2668220e9f2f0892049d438b94cd1e22a1)
(k 8 15 0x94a2c988a7cbd3110e4d93d53a4622b52be9487b1d44448b3aa5321539234c44a4ea4c8de53cf70f2b44c86fafd1d46b90814e887a042b503356684bcd46293b2914f9a82e281a2a669d949deae274692664cd26246d72ee5256a06920813aa76224cc672527528c87a5c4bb1425c819aa22b51c6506365048b46ab5b229246a74a98546934f91c3c2ba66444da29f119089b4b55713b119a88b26aaaa8c9d26f0643c9989b4464355949d5724bd2150449c44c3a1e5f47529e8d25e999dcd1ade812e53b290b93a8774391a12e429b48d21e1e52d5da0652d910243879828c3aec4169f0f94b144c547526222927990b5542246932229d0d92626d2559a4b498a82d94457e096afd2351ae68e75163988b18fa9b9a85ccc493a38c58d214645afee349918d914731a1c3c9a97e8c88d9dc8b6cab532b7))))
(br 130
(br 80
(br 144
(k 8 11 0x141162c94a43268e8b266792be246c22de9e2466253e522ff5b1223bdec5bd3eb33f0e35fc448b764984aca345b956568acaad1325a1945494a888f38e97892962ae8f59a0854592236b2d599dcc24f46a18ab2fe2ecc9b99cc46b0c53ccd82584316c256d3e7e4cea33b2b65b9862dcc33690a1476f48c62d1c2c59262ead1603eadd0a32577291465dac4bdab6c59f8a530c3264a552ab451e44596741d865da46a349)
(k 8 14 0x1dc64ba4526b2584924ec5b9565dcfc5dccf03290fa748d72ecc308b225592a88b355253eb265232662156c308ba489598b25235121e4a53b9883bb0d3164b342de464bc64c8dd22a6c998826d62d72ecc30933b865e92a7976771575374b2652252c31996069298827ed4ade93234c4524a4dc4c253c4fe9357c0ca72a4c6a6c942898986c966d149794f918a9a675d5464a496825449fead531aa558834f0ab36a6e6241cc0aaf4518655daa55b0a451235b85b92d536492544d775d0a2b5c61c3d6e41d5653c8911e2aec299c1d926d0c387a2e52c1))
(br 73
(k 8 16 0x2ed220795ba76a2274a5102b714ac3a2ba492899c95d22ae32254bb2ac4cdd21565dc942cba4fa5298456944879565db02466b22ecf681074a757655a46a21314e8892a29895740a6652b766861204ab03baa641a485d956b0d24c2227692d2bb2ad02e902c95535cee418cc51a895340ab491971389292535340a62851955a56ecda28a7cd5331125b8850d5a8a45562536149445a52855295156d245b44ba45562154f4954a1ae47db55b3b90b24749458c86ba3e52bd887b5cab8a9a549b74897d155ac92aec3a784f56f450b7a2c641f56f4991838d8751489191338c89994d5c26652615358cced9a1c74f505330ad30e5e9f8c912ec55cd3330e9e35c45ade4644d24546e635e322b51222c53a4497a7cee42b1)
(br 66
(k 8 12 0x91ab494aec5fa949194ac3a2ba41032913b316682de9297d84525194ea528121e748e95a6e2a4cc68a2948b15622d3f52ca41d45176a89ba85baae7f3b90b249ea4a16e5c68a99c8c4d93a30cb799c9662a099957492a5f4b04e986bbb394e2ed6f338c844936b716f0f08f9fa865396ebb949290bf988a2cce3223ca794929d6a048ca542ee535d0bcda5296a95a23557219d820523252671924b4113655a1e29c9b11e815dca6aec1)
(k 8 15 0x494e9464b49299eac448cc32b4bb5895725d9345064a2c649225dcfd63211257485dac6520b15d9931917729a284d5631966851e86b128e4cd633f9082b4a720eaba5c94539ae14eab5dca44795a558731ab3353c858204b98512ab2b44ba622534325e9e22c7944ac44653222c538d75552f5158b3464a3229319a894335c971c6618c38c85399261aae9e38c492b512b190a4408145d3c61a256223d5a0f619ccc735382c95ac354cb491aa2d0d56c12dcec4e99a29491a965faba123a497e81a2840aec49522c512548a76bf52a75d25dc9289d94a42a5242ad1320f6814c53ab724607b3eadc92aec25ea7c8d6ed741ea228ab798891adc35a8a5d9ed0226c5d92f41cd7a8a952211ea52a244ab64349054652995b9451134cd6e1bc795dd44133359af515156e51576814e892a321eca526ea2bb48d5d9277))))
(br 140
(br 85
(br 107
(k 7 11 0x9b23f4525f2d23e7310a4f4d94893a13ae94bec6123211224ecf6e65a976830b14f68a2252f08f9ddce422c5761d34515b214bd6e9316e2424f68a5d5c91b2ca23e4b5126ab9488b110eb74e8a7d1441d2d6b23)
(br 93
(k 6 11 0x498c1cfd1e27ba44b53d6491e9528a68c4b7160fc3a4c64a95d07839f97328e97071462b43a512274854ab2526b709fafd06a7)
(br 86
(k 7 12 0x51e044394620ec73f2a2ac935488d9304968df2e21ca3c093b25cc658d4d514d90a7b1cb5579f860a1ca3126a5eb497863a5e5c21d8621ec73fb39644993d28b41428a2a1c606e67324e76e9186b98b1a7e27562c31359fb050e06351ae449b252e10258b054f1f1210a39ab657210e8348d820859fc1c42a1d861749510b0709b30a5d928f)
(k 8 12 0x899f9d2c125abf11f11253cfc479359f84091b35bbb6582871d21173f4a8a2c7c27a83c1cfcde4b4748854acfc60d2d1e26458a3c49a9e4b6967f049d06422fc9596a143f97e2c4a8a54fa74a760e0ba8517c3ea422167e6f09d9d9ec2534f4fd1723276919cc485124a82ba553a42a4d6e2434f4ec2755112b2d9d92d274968be96e30e93ea4c96a3ea592653ccb8e9bbd2cc7634bb2412388a7a48e6b3f5f93552d071359fa1d863073552c4d6ba496a252643070938da5d920ba3acf4bf13a9f842a3c9e8a73666b3f6084d4fd7e8715164a5ec691))))
(br 91
(br 93
(k 6 10 0xb9cecaca634d27e9890a27f71536ba0fa98a56a2574aca634d4eec25c54d4eede9d1b2a08d9468d958824ede2556f52ecf739dd144cca760860a6c304cb455889fb5e6f3069dc3c3d8c93bd2d3b29)
(br 86
(k 6 9 0x649cca0a4cd50d558d1428b134585f16a5b25d262644c96c97398c31cc8f6714e4692d1dd320ee2d9655be97334d82666687a469d4993b45b5c27e874ee8ae9)
(br 135
(k 7 14 0x14d13d58e62931d2266f2132bccb48ddbcb78a77f68cc7aaf5b19a5dc5a937021aad73cdcc6a8b52689d354f3634992912a2af294cde53161cec1d4a70ea97267024d4f24f427cecbc88b275af350989e69a4c8d53349f634986aacba31319ad8d4651452652516f2c59f4ae963cccc5874f04c53b11253490e94ed5d474b)
(br 107
(k 7 12 0x1bc693094b2ae43409dca690e7314b898428ef4f919ec8b2929980eb7344c8c429133339a9c3b94b21e261de46459331bca7c8ce69900a273ab9bc9a86f3a933731291deae1dedf4b99a6c13a999983cac4b61321e47d4ed3e4693)
(k 8 13 0x10a9b1161c94b2e6a5d9eae254a5c4cf69d0d59995196839a5c9a246409674b488c8d169d2ea99a6e7e2669b25c9e95199a969d0814d8e3102734b8dc266854d888cd44d53188d752d4ecfee210a99a6c53e3697ca9d466860e2d335253617f494fd4516ddb8da2fc6aac6921bcbf27e334b1a7c8f167d10288926e9133b2cc53a1f48b2041b5aa42849d74eb8d0fa2764a4588540dc52f29066cd4372972914bba93396a8b3f4e87b28b4119b57263294bcec4ec93c08bac458208b42b041f6223a47d4c4ee9dae8304fa98d942e99a3e875176ea52eca851724a4fa1f6cb352565a99)))))
(br 97
(k 8 12 0x29697a1ed5222479265da74889114ed1647926b10811623ca3ec26a883534a597f3b1334b53bc6a1f5fa2ab4264915a9463a4a2c7c8f569dc9a856c86921927d0de41a3e5a2ecad0ad969839acfc5cd77459d8ad10a9d10620ece8f16a20d5a58a4e67070a8a4d354ca8a1452c2a2e0d633b2220d2b1478525c6b1bbd2e1e09571895ae891d866ab111ea34889aac4748b9cec9fa477747d84d513b21ea4c7d634556a1c418b0a44de25b5f0c9cd92dafcfc2c4df3347823c795da744984ed330f47ad447ce9499163a49a9327927a9547ab4ae1aa48972990b98f9d252d1ead0dea5a8cef57)
(br 88
(br 162
(k 6 9 0x57d494ec99a52a4a769705cafc47d9aa3b18d92be43d253bc6ab49d866a4d4e0875a99b1f51c3c998f63352624d4e0b537ccc934db5c3651fa6a7624d75636be4cc1fe9e936b89358e0ebb)
(k 8 16 0x4b9766b9b4a5a9e53d2e2fad7abccc43a534913635d722669721d7e5d8a71c795133654916ca3e8d1c711608b926c47d7271a9c8fa8d9a24c49c445da8d6b751ae87887334abe9c8e28cbf13653b04cd2e84db5cbb5ada4a5a9e21d2656e3e69cb0d3e7721222505718f93b1c6c123e66da48f95b53e77219a85cc84242592254ec16a87b276bf2ed2a26c545470f38c5f893878a4a6daf1b5acf43352638d7e13127b515ac7c8fb354644c8f2be3d926a71269b6b93b29c9b19a6ca8c935689ad8448526d741d774d14e6097646c2ed1ec127622267912624cede9d0975fb8db238c4e9c66d4cc23ee3668d74e8e310f4ec448f9114f230d74ed3e6a1c643c910c687a7622bf2ed2a21c8f11f87b8c4d94e5fc6d6b5d))
(k 8 13 0x1169d26a1ed3a296a492d9aa657e97027662634ba6c31874a752615f99a5e934d83b8c68b5fab43e8be23d2628b67339573b9494b48308e0fd067b083a7a4c4293f52eba256a2106bf2565b07023cde7711e4a4754195dd20ee7b11e107111dcea574ad5d3abb0995c83790e995a825e6f4d532b54d93348c458eb3d11f40c848701767e8343d8c43a96090a16be7b27a9095c88a1d070f10227e2da0d0eb50f648d3d43cd60fc4ee9a5665a7590ae54e5449ac3c4b5073125a25b4d516b6a7a961dc7556ae546d5)))))
(br 136
(br 150
(br 100
(k 8 14 0x1575509d55d9cbf055d6c952fd86b1cfc5fa420be4aaacbfb3d1caa8b6e6561b28afd85134b17515c25cae4fc4be0cda1dc9b2a697ba9d5291293e81ccee4da1572995b9292e49f9f4a9a962a69d9fd557e555611573ad4ca5ca577130ab4493a52c558ab5093a55ca84e844c8556e30b3533e875242ab2ba90ced4b2513a274c1a7695095369a56e27495095b69044a981b3842a55ae695585c53a7505d478ab4b9214d9714ea1572584b3a242acbb2fcb22feba2ec891555f9779724e42850c3b38586532118695aa9ae792ceaea754b3d0b92842ea6ca9a8ea59eca384eb05aa52eab6db884c9234eafeba2dc3995f9194bd79ec4f5aab085fd9d47a9db52b31)
(br 97
(k 6 10 0xa1142d529a439319d88938cb9a3c3c359475593251c3c87929513254c54283089052f074d3c89dc9513614a54211f3d4c572bb)
(k 8 14 0x4c48390a448954a4892b90212acbcf4accc4f626ca39473ab8c731639fa0d0ea7083439124d81dd135d08951a0542b50b88a590cf54e51c9e9553b9d546b91c66b9760875c513479293f51e62246295ae753049d224439533a8a59289d98b645293a224950f65da7582274975c8aeea2744592a1f5314eb04458850f28b5294743d3a4bae4ae1d4d72844b96a4eb645e5599283992a4a536d759e7a1368798b04da25ebf0de91b5c26cb9a393b51e1e26daf314cadc242b96a92f48453889c0a7e8760823d9c7d27e2e4992fcc57e172247314cafeaa04dcc53d439254f5312b24f512d50ace050e98e2e8ec1296c585cd4b83a66aabf418b502ea1417521429d4174da90a267ab96b854d82295b224251d1d6154d132517f3111e35d0a60cf576ab)))
(br 144
(br 170
(br 92
(k 7 12 0x2154d17c48a934757c2dcd761e9ea4cbca7cf4a794fd89d257ef22bf4f978a5cbc36cd45e6ea4a47536947afcf70e790bd87138eeb3d5069e05fbacf4c3adf41a3a2c53d5fa08bbd3e7a29c26ceab771855dd45bd055f1572f91c6c2acea5284b98c38cd7a4ca4af91e4d9d4f22c45d4d40b1bad3d353eb5461e9e978aba0855d07164bebe7548d4464a8e09b4283ba8eea755b8d51566aa445ba8d4f3f)
(k 8 11 0x46cf21363eaddb2524a4a7ebb11e52556c348a941ab495b871a1cab187a08872ae7f7910e55d44a7951a4ca586a12523a9ae52491ca429291a3aac4f6eaa4b8d7e3070f0954391e55a458627e8f2ad76b112915141e52c3529072844da3d764fd4f1d447d7c1552f295883684de0eea7529f295b88b2473f282091a0d1ea2307079fe2c4a93f50b0227e97e0cfa247412a28dcbc9352871c1c9702aa56a28dcbc6b92e9348d3c4594114fc3a972fa8db556c9))
(br 166
(k 7 10 0x304bf1825cd1c4b982d728ebb09fa0d823029ea15236b8c1cfca3b0576ab13f7489327a956b8b959c5cb5c126d7a78b9a395f4227a28e8eb9123a7b5c89a8f67ba850a14a5a4adcb3a9e2cf4fc18a1b68b91293ca85072dd7628450b8ca4aacb93a68ec3)
(br 158
(br 92
(k 8 13 0x20e539aeb11164d946b72bead8e348cb6ab27e59cd75b986324bb35d5630c56ceab715bbe97d2ce5da4aaeea85047a3eab0af9d54e51c3c51875bc8a38fd1c5592ed74289b2eaafa8ea33c93b10a3a94fb39518f8a7e7d516b8a49190725c55a9ece5463e48daf952461de9e2ad0a29d1a15d0729f5f3ade522d5182167a7a970f147473c8619745c4d7ad9cc749ae59cd76ad3d2335061ceeea25ca726cd221e6bca461cecee324bb0fe6b976630b3a24d72ee92ab13f46f2e3c9d50aa5)
(k 7 10 0x618c33c89faec55b0d22a50ba9e54903cceece975b89d98d41e52c32ed4a2fa92a14b689342a5459e924988b4fc9342a946b95b53e7e53c978d849b5d169155b2452471a46b75396d17d42a4a8923444947a4a4556c10d5a395f51cd657ca49566ad1c4a92661b26ce2ed1e19295113755263e1574f0abb9a465b9769344daeb1))
(br 174
(k 8 13 0xfaa39ae61976b1252508955588911250b0ab0929b6d3d4958b244796e49445a555622c28eaba8aec94add4a1771f136559c635edb4f58b649da82524d5a39475070e1126ca942a8a491647a254ac9ba9492fc4ee9e2aca5a4b26368509198ca5095528a4a3c635129e24d2f1b1265468e8b5581652f55a9491a26b15f84a94752aad76112a510eb116267141a4a2c928a36a92a123a3aad4b5161a449a94f9d844dc54e53d291291428942d249d9ae53d76539f4a7929a48a1525aa9a9a72a2dc5bb5c4eede94aeeda2c494adc9292abb19771d1eb217621d86a129c4ecd546e9ea4ac43191e5daad22c1)
(k 8 13 0xe30baceee75109328ec3b9d6c646960b9c8dc4646cf81a3c1c56e7e2ed71a5c4c58894aeba96459224468773751b5721237102e5576fb9d1c619aa5d5630f1723690fba9f6f22e6b92ef0f1815d45bdbee7470ab418b72acda5ceeac9b3841d4abb51c2455694b25d20ab418c925cd549dcdaf4f0ba2ce74dce9e5a6960c3606ce0c1c5a24608ff7bac87494373a795930696aba08a30c350d845b84da8582d50a13062aa96a238c632ed82ab97851d12c3156157735854b7528e22473508e353b067725)))))
(br 159
(br 96
(k 7 14 0x2ecada9e51c5bd533add44492ad5bcb0b5111b2ae3f410a5ca52f618c5afe4648ec62c6b5acd242dca7cb97e29cb7a7cc453d8644d7616f13b8a8e6154fb1cd447d5647d76a3d344bece4786d5d6622acba9aaa714e6b087558b153c7c58d4e8f918ab23c10ea7106b1aadab1f15617375b8cc529a58ab041d8d4e8f4bd292c6aecc6bf3d)
(br 108
(k 6 10 0x45845a451b43a8ebf20ebb0a9cc68e43aac74a365582cdc5355ca8e4a576b72c25f85bcc6caa7898d8d530b7a7c8eba1575ba748f28e5baaeaac9)
(k 8 14 0x1470a1418b15d8838ab3993d4bd1291a1c6748b0c5d96e1d5474c9472ed624bd53262a348c91a26b1262c348afc52865316a99bd565b93d358b74f5314a867246b7589071dc3ea5e98b0d5308b5bc8d7ec90e95f853a6450b0d0658553a392f2c4c1b0d7656d4f584b094a2474f1672c54b49c19d35d0bf9794f9185fc8dd247eaf552be5588b5ccf592091aacaac9354590bb94b8b91d2491891b0cf247d2364a5428ebf9191397a3f5d0c32fc87bb8bf5386adc4bbd565e156c910ec38fcf48fa373548d4454d2324667a39061128718c24d621a48fa250ea748898aec52d125f5499e8b3cf6622933d9789951c9ea1e46910994e850a1daa21d568361841a74a3adc26d3a8dac57eb5)))
(br 165
(br 96
(k 8 14 0x14108d55b03592522ae82142b730c43aaeb2284a760cab2ce64277755b98628ebf11ea3a1d5681131be8b72acd5ca86aacf3bd289d1e42ed5681156c9baaa349292b391e4d8b7538875594953e5e23d799482d7477190f59ca9d1ed243c6572f47c0e442e36751d36b52ce2dd86b1d3e63352f2156919282ae9229cab5ce663e09b5bb245594e5bae6622149d0c92e72ac1a52215252d75a6d1362c54ea389dcc6c7350ab4296a9a8bb30c9b2acc62ac3a9aa9aa74b371c09790a7bb953bcacf25087b3c7ea33d123a39764c4b7d1cbb5886308f4396fa3a0c5fa7abb5588751c8324b732533d61d3418d5661843aac5f4e343b0c4398611e8755a0ec641c4d9233dadd92262ab54c538b2de6af295d855c7d252d6d554e8f5d)
(br 90
(k 6 9 0x156bb0aac8edea98a9a5e91a7562bf0ee11e9d0891128343aaefa0f24ecc49d957251314eda492d46dec315d3a844a8e1e49551092a893b3bd75425c8830634789d43b0c2a85531aad22d5)
(k 8 13 0x524878eab10952b8e31314a98d2e1dc478ef532524aa0d764c492a62e30f7235bb24518a34c8aaa45534a463255564c4b9892e0cc655a0c94a635316ea3c8d9248cbb2aca7a466325562bf10e948b715c48a1cda318134a148a1f3e51c4186348a1ed610eb13552910e6d28e4398ccec30a387a8e18c7512929f3525275aaa655648d6243c756a8aaddc94c952307f4bd06570c64bc953da0e20e8ebb20e224592552eab1234a87b1d49961ceeb76482848343ddc92d9d47618a3c8c4093a97a46ab2465265e9ab545dcee4a9070954bd755641d475db245763e1c72f24a87bb855c96ce1aa874968ec348d4451c4c6ea48ea3555f97613a92d1c15e8e5453548ae4bb55894a5c47aec4eaa2ab84c52a9d4baad922745cdc427a6426e63472470f24a26c9da74abba92344d32c9055c95124daed6ed9)))
(br 141
(k 8 15 0x26c9e8ea4f5354589a9d52f278635894f20d2a155398b6954baac5386329c526aaab6bae4a7897a0ecebf02a69598a929eba47b13d3db06b76488b54ca794f23156835f85253d5bb249eacebfa8a742a73114f4ad555616297aad7259d7e54d4d2e259e6b551624ed2f2e297db541aad3d6ed914e5593d3992f544d95c81ae6348d249d8a7a465f5512229248a6d63351124d848a5d5629cb93bcf5aa5fad454d6217eb113d23d22ab43843cd4575063d97343c8343cf411e21ec73d48aac7185acf646b15393b53c9b08ba795da494f9ec8c9e891cc5351373d649cd6ec1)
(k 8 14 0x4e946e32dab394638d6357060b570a16a5da4ca3b0ee73b2ae29ca6d5d822d4e3ae85396a4edf4a6d5ea33d1aa5c8b7162a714f8160955112a9ad6ba2dd711aebae1c5c906a4d8c577062dee34f0d553d7ea323186192b3aab4f5f8c3518e9564b8a4430d4a186913253b510d548ad44d8a9add4ec19ec945fa762b2248499e81b383aad3e6a54c5baaec39d82c6ab4f4f70e4f491d27335d2a602fd0755c1d3e6a54e77514e89da92bf5653d60ca45c9d230d2226ab1246b76c85bc8c438b7a7b0d8230cd50b9a39362c54e30d6e29ab11733dc0b042e56ed9b18b12c6b717e1c7479ab06d21c6b1916b109729cb1a46b7a7a769d0b130d3a6aad6bb31))))))
(br 146
(br 85
(k 7 11 0xa0a046b889284a0ad48527576a523e40844e557d3e82ba24a4a6269102932853a51c4eb5c40a5d0ac926a64848b24a5a889db2516505690eb3d1228d60c84a8850a2c814e91f14931a145ce9e44a4d2e122a76094359c2469ea75fc6c6c941a4852b64a1a88d90eab5326ea364b1a141b35152ad4860fe831351068da395c4dadc3a85320d02a76095d25c448c941929ae8c9a4964ba8a7418c9a4a053b4b)
(k 8 14 0x2929dafca281d522774d8a399c909dd421719dd1440d5c8f8ea9dd1c516a20eb51ab9dd3abb28240855cf281508c943d9a2241b28199a6ca16085299b51304a8a667307950851d8c796686ca6d8281a9850b2448541328e6a5097648d9508bb276cd5285db64a760a068a43c60d64a894b296aad1676c92665368aa8a945269e2ecc918a51a9a812a2a5a28bb25c4088d16481bb859aee842ed024c6bac517648ca33e92f49a58bb0d740d9440ae2b7c8c286de1dee35599ca53ab714b55cee4395530652224409dca309322d9222d065356a5052942a968ac3))
(br 148
(br 170
(k 7 12 0x276296a344c4c8e258ec458a93994ed744ecab9359d9d5324ec935294214930b245b97693192324eaa14ed44525310daa129432526b14e8abb250b4510a2154217e83b1625e5092751bb9e54b21296878c54c81dc9b909427952850dc42fd4f9994b4ccc4a5e343c94f45c8455e664cd44ea26c43d6e2a2976bae42969d236a5e345cd44eabf0479d6a2bb58822c9b3aae441afc3aaed56d9)
(br 93
(k 7 12 0x30c5594a55d933f15d31ab8d1535a8a7e50d4524ca79425248152a6d6e284a54fd56d926a5145b8f2a5a88d9524a5ddca713644ade7f2120e204b75389aac4408a5a6681a4add361934550b042069aa88c52ac628c12850ac92c4a5ae887b14a521e8115340aac284935b85090277abb242848f23893a7ac68a9d)
(k 8 12 0x23e529825c44dae4a566d44668ab1260ff6b584ee4ba96433d1124850a29542589494ed7e1214293b0725d56315355bd7424d564bd6e2049eb26a9d7535ab81268555a5c609b74eadc50d124d89d28795a7d5ee22fc42849a155697143a4adc10a97558655bd5f1b4514b5ba7a14baeadcab32866aa290adc5bd7490cf54a16f90df4a89834b9a84eae4102932853a29ed95caac24d12509494cc654e84e954654088122d4ab718226d3d1274f4eac68ad71535f8b2aaf452ba576caa2cc43174552e4630460d16a7490a5a4a762249d49cf56e05fd753aa5292a982dd26c9304bf4ed15630f)))
(br 100
(k 7 11 0xb727aad1d430d5a26d775f1554d4c20a545a14919eaac5454311b3a95741aa8b70b755d068a514ab27e8d9d702a11476197614b41a149127a97ae6a1d1c9755c7c91a825149edf541af9552aa61085aae84aaa8b5114a5f48b42cf55749075ba91b5286ba448528ea55588f0a3a967aabae88f24c5da94498919eaae6a525430935688552cf68b3b)
(k 8 13 0x102b912e4589fa069225c568fa8ba1adc4ecc3a2b344d8ee628751a4c35c9e415b3b5c8aaa3c1d55ab9618d9305568d0ea2057156856dc5478f947296762ec234a7a6ceab914752d14a2a4cb9ad222c46a9ca55ca8b3b5b8aa9cd234c49f80974aaedbf425ceeb4f1769317248ad250ca2d1ee71f1823049111b48a9441d0846b042e6752d92691baced573529252666b39475c8a32968a2ea7509da2c4d9469d9434f3adbc5369e4ed4b455b86097248cc315aa3a28b99aa0430485baa6a4d68e366aa8d07fa38a1ae49728d6e107434fd7611691b5cbb2fcc342a955741)))))))))
(br 144
(br 74
(br 169
(br 116
(k 6 8 0x56a8c478790eb133baec9d81dd473f131288a124cea7907949b0502b71356ca7635d6e276912228919a23d0a93648d714f474fd76ab)
(br 108
(k 7 12 0x182b115a58a5c454c67680876bc4cf67f25c8389741d1e71a2d62bf1ce0ee9b648d75286bbb44db248aac66224c573cc8789aec4b6021851e1c6408e32059a20536c95f8ed45476afccd568bf09b64cc479a4f135da8c649612955538c9b08b34a3c555ae4db3453d1ebb161248694295a5559abf80961554bb1153492735d768f26c8da6a50e2a35c9b76afe62ab)
(br 164
(k 8 14 0x2c43cc0450b544057514218922404a13cd44175349b56250cb5aebb1759e85d69f4d1459889147ab6025dc56a24166ea8aa0f111225d90145b9c458ad368a7a474d24625d4a559371b11e8b489a562bf1ce14d9ec3d1639d221763b8bb29ad7a7cc53d508b70b990529a9e9e1034f5f96420a4dab27352975409e602c50bf98aeaa88970e3dcad6a3286475459e97338d6fd59010ab479af3dbaa2c799562febf2d17e3f83cee67b4bc6cda5545cce3bdad24f7320b734cf6ea8b2461556ba8eab38d132d107286aaa2556569555bc6d0a10a8117ea5098a0536bb0a3169e6b720ad887f15c692dddaad3c8112ab99c1c8daa33112e3c8d751d161571d8dcf522c927a28559a28cacb449d155926224d356214db98bcac5225d5ab3d888b1322918a5cf78ad5192588b7428a70732c912b149e54324b74290749d163ac1)
(br 68
(k 7 12 0x55b5d895e48a93d2b26d26689a456260860d0d5580b9c4754518271d0c8eabaa2b5e02314d762447563799ecec558c918aaacfe2644d3d0d73267a89ac5da1ed13156d728a5d7428e8aaaea85cae648e943ca8a3c76ab6913fc5855b5cedaf995296eb8980cb4589820e7baaa2c4a6d922c4c9aa88b192ab182a72c94f29448d54296eb890c14dde5ae1773d2ab3f8989faac18ca355afc53b060f11)
(br 60
(k 7 11 0x2c2a6afcbb2b4ba8a5a6935bc975216b2c50776297e1ccbb2fdce14abb88a442b28d902a7528d55b87314a415ae815da840e7051d4a1739aa4b51148d4f5bb04938ee05f1ff23430632f8ef4f738753cc73a223ad3c45a5d6e13b3dafcbb5281d4a6812dc98a86bb17e71cec262bb39a472d11d5b897aa91f11518b6cb55ac9)
(k 8 13 0x14a5da445f898cb57614f8d916bf48ac466a8439e0e39d354fe264ee6244d3191831562315428b091405ce88cfcae8d582b069e33488a4445856a7e45a457e4b576b1176a134d645b97638c8f41d56414ab2be3a88555cf49ea0f6d4552622c9f9168511e50b045d9465c55f288913abb4156a22fd17157389739c559cf4315b53ece628972dc45946e79885bc3c73d7c2451e60a374f9eafca1821aac934794ad727ee39d95556cc5ab73114a76cf4afb5c9fabf132ee879822ec4b956d716e4f556e3d39744d8bb898ab43dae7307b66455a15db239696b0a7a46aa9b29eaa89147afc47891aab8c5b8b7114c895fc4d74ea2c29158842aad26d7097588a35f95127aa3cfd570704b9d4f39aa7e284d70a1a7dcc58916979ec4e22c9))))))
(br 159
(br 85
(k 8 13 0x1124d522171b6bb5b20e7999494be22915295b50c6cc8c9da3e4ccf3738f388a4562bf111329b211e931263aa848f8a28aa832064ed9518b718c6f1cc15dda1a49b6c91327444449263985ba25373d429112227522247e7b472220d2b108e89a4c1c83a76889118fc9d22c92b6222c9244e98f93108fad8af1f938e928c44a148895a23c57a4a460e17e8b1629d8e98f90788a450ec311f6c8c9dc8851b26140893a3c50d0f1f0d9a1a8e93afc58942126c9284da60d4f2250b07218298e7a1c1ca706d83a4c09f1eaf8912b92362e4e53a3c7388f23848c1cae8318838c641a562bf13d649b41cd928514f478a1db57e8fb64cebb13b0d31148942445b24d51d445d225a5727a17d88cf4d27522293b64444ce5ba4d92cd)
(br 113
(k 6 10 0x1224991647c8ea3e4eb112747ab449c576498609e3794993a2d62bf19228e464dec95fa8c49a9c8c83698a512469eb042259250a8e5a14280a153b08560d3692b7)
(br 106
(k 7 11 0x77145da1dd8aa3082a6d7623f83195467916e23a196633d131474a2c551a14968878c85f06583a1c8ca6cda29d16b10b73c8b729d0aa10c1a7b2d4457620e1ccb68724cb75894223b494654ec103bb9d3626d822b4738ee9b3c841ceea52b58647c8fb0ca10ed4f447cee795d88f9dd8ac9519590a282d245714939a1d4e91)
(br 162
(k 7 12 0x44c2dc739917651e0c27ac164ac428e5a0bb2d6ccd414e44c9c8daf86ca3eab592b34d1464046cd351a53423c8d4f5830111a236b223439e0eaf9869abb588a312673d7c51a3f3b64c64306b24648cd6e760bb5898661192770bf80a8e92286bb146286bb58c6414b435d987076cc1444893a7b496085d9834958873d0d1364c7452a3a5b95f4ecb8a76772be5c63e9da8d92e9)
(k 8 14 0x5fa1ce729c518b128db2888c1444a243911365e628ca79dcd48ca0236489c454a2fdaf29ddb2d1d23358d1956d10ea716ee9c292d9a94715929e5abb149a78d9a1c058b4d292738629929130451931246faa6f54aa232e71468cb671a284a7d0ca1c8d0b0506f5894a1e644522b107741d22a524ead619070ee83a4c76986ad1261a4d943ac5762272314abf17f67062b654a314d964c9c245923254b075188724cc15385d986186ad2957f770a5ac5765f861b06ee871594747317e915194a44cbb588c1a948e86bcddec52a0c6caf6bf61c1ede8f20e47c474df075885b60f490ee325071f5684186f47c1c1b248d563e4760e775282da1c9b2468b09161ab411f8898a8348a957e246a1a2c3069288a6d6e21ce710e305ce730b1398ae5bccc5891910e732ff49a1a9f23107738ad91a4d4f1b)))))
(br 69
(br 85
(k 7 14 0x3659a2c4d95fd0c1f51f19343a3b8ca78bf41e8638c64d0e8e830a117e0e418a10b349224d97188d66812692b111158a244684568e2f99c8758b657e5b91f11cb7444476228fcf48889ac463f2764d5428d7ee71b250c931b283648836196ea529e6b92e2474f9395f49c8e135ada362c4a1a1c1c214a12c8a12159234c9d860eac91ce8392393ac57e8f)
(k 8 14 0xa574adcc10499dc44afd4639d135bb24083c7a4f0714b1f61858b1458b054e730c9136c5528ad15a770489754a1dd5a831621dd4b076189194348c92b15f81251958b149192639d62c1073ac646bf5381e4692aa85a1ab70f2b6a18a1cee0347286222a791d3d6f1b1460a2c9ef651473b169f132223154d73c8c3d982a758836546c5529772ef5b53c1a4a18aa5c1a562a78a4d3c74c7e8b2712e12280d6d43379114b450c9f36285070761a3c828772b54631464afdda19243a14aaa4ca16194351c1a4a147c9c91a1c9729e3d863111366aa1a4c67ba39112934d9394f4b90ebf182a758b8c56882add0a0ad8e94b3d44cf214ac9488a730d42165190a736add622844dadc98a0e44473926928ca9d82d5))
(br 59
(br 141
(k 6 9 0x3b4a13a54ec5122534adbcc36623558f94d0a3554760e20a913a55ac30890f33d122474f244c054abf0853c8cd449551fc691e542b7)
(br 150
(k 6 9 0x12f41c97a0f8f2929794da5a776714b83a3c30d4d5288f11f0f1cd92276c98ed146196ee305f5b95a136bb276b7429233c80beb764a145b9e542d5)
(k 8 14 0x631e74914b3b1862958a8f04091285648a528db345192e315a538e35f8499fc38c512059244a156e14ec514abf1aa429456caec3f90ab7ba99c295127487529b056c81edaa38d7ec90575195a5d949284ad4788f3554ac34889dd1461b8d9a324204e32b59252afc23d42568811b28f52b0c71864a04e351adcaa15ac32dc5f94f61a0e445495ba8ca78a130aec38e9699861d14e3978bb438a4a8a8138d6f670bb3088966875083d8577056ce3c8614abf1262049399273d15b2bb0c23557666adccf5114a295012856e5f899c1d8629a749446314a5bc158a2771d20f05648829115d67624639a4c6fb0b241a4910de40d4586a119213b8fdbd86ad478c930c64addc62e279cd53b14a4ee3b3d146528a30c69daee22911865ba85aa79)))
(br 49
(br 189
(k 7 13 0x296206463489771afc1ae83d15b2498a2a04d533aec8382452f1b34b0c5d92e4785512e7946e922ee3e0793064e9ea76c3429262fcbb6cab4514795d9861e46197e8323c2fca3c1d869734926a5127648853658625ea229ebb24c6684f52685648bae317e51dc7233384889342cf448d06cd30e36ab04ed92d95f8d96198a41c93a88bf354f2a3)
(br 199
(k 8 13 0x24e4997c49d93450e72fb541cc89378c54b8339fc34912975f8444d2122698da5d8635ca1c1c4da4e3284dc9ce7450fe26cced55dac45d97e067589aabb2fcc33084bcec5dc7d1a2ec9b93ab4c19017988f9d861968c32fcbb88833a0c9b23c11f1b618e69734847b0c83867a2aedb22ed26a504ce0f112fc93b0c444e74b8c948d44aa0ae854ec51d3383c44bf1b24450abb03b4897e1cc615d89348c7366d4447c8fc45925fe1cce364b14465a20e23d2ec3222cd8daac41db20ab649b2bf30cc51452ad9249d44aa2242272315689429075b526c920e47a8a47d56d9968c3262bf354f2a3)
(br 179
(br 68
(k 6 10 0x444519545d99c52cb49da4ec1162498d76494a25b1d414ca23e6cc9ca340d145292e14a8341d871b192618bf58b8c286a396851cb49e2ece72f92eab)
(k 8 14 0x1223ca94ad17e50e8eab075528755592d5d9a43255a5288f518670cebf4bc8fa874755b6455946e70796193b7993339e0e10ec3176f328e3e89e9c47852a5cbb2ae3e2c4c93065a26ca32adce498bb11ea3176ab6c86caac528a3295b2c3314364ce96aec46ce356b07224b53b1571112d51a14e711f44d5a719114ce0ed915a518c955c645291b55ba74e5d12f4b8c925d5a38d0716c479a447ab447a95862870714358b5c33a6d763244795479518d71af4304bd7d929b559cc55855ccd268982acc146f52c99e8b12ac518a36a98655a145d947536ea0b14bb0e366926671a4e921119eddc4bcbc25d63478f86b849ac575b0a37a317747d0c5588da3d2ee39d8bf14679305cf4f))
(k 8 15 0x2946ca5ac3a5c306bee72de2fc6c8d686d727a5f96f558e751c7c438ab1a4d952e3e28dcf0725e99a76087c3c7c519070744e96444e747ede4451fb5e9c4b8a538c52c1d862ef455d85dddd5628cab7392650d6b1c7590ca55d7db22b4a5176ab156e71829314a5590751b672252c8539c8fa62d914a41d56e914655c674e5d0fe5694a39cbf286d75d888d7d57231b22a8bb338c5969276088fc9ca3192528c1589968a0978fa0ec38d843b0cb171828d7e6189125ea2550c2429464bcb51b55a243051e74a6628e265567a60c98a0f6b21ea8d7c127516bcbc9795199dde922fcc1ab4a320e6baac939ae2ac4fa72aabaae2cb9af2f1ae5446746c6693d879a4854bdde3e18ae317e1931b47ddca1b5e76176b117ea30b133aadcf4f))))
(br 39
(br 189
(k 8 15 0x23d4511e1a4f61a586910c348a944ed462945fa8e8a71956c91daa29c6c51925388527b1129c4f458823b267b1155afd22444a724649ac49da8a5154a3cc8d55b65766712f529055091e719aa192d514a71a9eea79162111b0aece620f61324bf30d46308e3102559c63d1cd9a47c5888355b5ca5a6b0717661a8428e76e74891112fb0b1aa2a34748a1a2984cd050b25562ace75fa44ce14ac3262478611928d4f68a719fc4057e23d1d6191339d92a31ce2aaab648a161a44aa0d9529428138c64942d53cd445d91e51461a3db21ac737391f23d262dc918d621c43cf4e6e71c6748e33c8d511e511e67a93538e7234c91928f0792de22e320ad550b044794741d62528479ec48cf627b1141a957e38d6e1cec10ae43b142ba466b08f1e58273a4693538aa9b47391e851861925fc7e221a4a123d559ea45571b)
(br 199
(k 8 14 0x5d52d143baa2a96d7c53cec2ec6cafcc9a888394e9339d83051b28c94339912f3276a5a4e50d3b3995f918a3444aad7c1b335a8c14a5cee9e8f1518292352d1e47435cbbc9d44c2294c943c8ecb457cafcecada0f05c9d454647d0720e8f26ca115f144366c223c83aed8305c9d444ecc9276f38c91987dd51a28c64a1441d875111e4d96e53b064f450c9aa8a7478c929cf2058b66aa47d460a30419311aacb4793a88f9db8c42922214b12865a28abb1862eca326d9233a46a229452a445ba84f22dc49a4e1d622b116ea10f3a4a32a760b54738c34794208f83b0c2228348afd4a1ac7b24c4994a3ca6d6f1b19232464a44bb338339738894530aec938c239d9a2dc47c9c8611faab24aaa31aa52d355562215cd739ce24d8ce11eaac7ca139caa91a882e8a15b8e2bb215110495f96e73a8e5a0c29123c5fb9e36ab)
(br 68
(k 6 9 0x36482d449da2230cb493b04438bb4992728d0228c53a1c9339d14438419e6a55f893538f324d6f1b1620f6bf5bb8c08348a957e10d2d5d8a51ae5b88522d5592ab)
(br 167
(k 8 12 0x29ad538c30daa192e30f2d5b88793a861b64619e491828b08c2bb041b9e86a5a4ea32928f9ce3a622338c3324aa9155d44b98e3c595f20442d141767b338f2d52887938cea286a315f62e2273a446194a64954294d25550a5d99d56123731e4e31919ad8677750d5508bb39d62586764d48129b453545894b88b8ca214ee33a93b39c5888f9d9cf6111a93d160ac116e324a129cf229c55ddd1e47cd927b11aa8791865b9fc5590761a454b1b)
(br 57
(k 6 11 0x15f13da193d9db9d8224c8ca1d8aa728c589922857f234a34084d94ec16a82353da1a5f93a2aecafa4e21e8f21eaaa850ec313d26eaa54436cb576ab)
(k 8 15 0x3cca3176518c94467a1e62ed06ab29ca38cc7c478e73d840a948f6195b51afc20d861454707147132760c2e74453b0c352c9c76294e7c595f39c61a1d1e294e71466526a28d4a64a3e8a29c4dade36304c920ea16a893a441edb2a30ce2865abb558a31c67b0c374849d251114699b9ebe52c60d748add676464e91dac9b89446094229cb7719196a9d4354bb246a229d83050f28d982f30a13086cd446ccb54649d22ab18e44a88d99688cac4e9324d93f8c91926cd44509926adb32d5185d956c910ec34889313da2aed1314ee7608bb3246c96e46d92609941933d4cd8651c1c5b9136cb8c30cc54793b73a2719d389b16e7f19232461992d9a88d996a8c4ed1f20ebb6485546d869117673b07225d))))))
(br 29
(br 189
(k 8 13 0x29c2fd4a5b87353c6c53d629a8c39da3ca7a0e8cb549db8c8f9615094b47e6a47e5e30c53b8e776917e5b8e75585b9ac8312ec38d850b0cf21d2a1a8984558ab619c62ace3a590729b4f8994721c5f976a50e3a7aae3e97855c7e77110835296e2dd4e3241d5935539d56192bb0ab64a143a98a2ad7e910e93250a294e3192ab48956ea17e649868138cd53c8ad11e315aa71a8583270552457e5d86f6191b3554a24461976892eaa8b25562ec918c179a9cab07920cbb2dd93110a7a9ce6304b3afd1f79a47497386aa1c44992b72b433aad0a214528ab5fa4453957870e314aab30d225510a106bf14ac348c6c618ad649e4d216e55aa230cb78d8bb60b2491afab58c92eea21771160d24619e5433d)
(br 136
(k 7 12 0x21c975894a1e67b27620e36a55f85fbcd4e2aa670e3aa92f5155c7c61855974730ab998c3589333f95571d3d9230c719574fa488710ebf2dc5fb0c4898664aad133d18630d4a1933338c47b0d57070a7cd56f13)
(k 8 14 0xc92944ba9e30c9b2fd4a538f35bc6c2957e2960e8f19289a0e1a47b8cb544b96e538e6292b7a7b8c3c85f96e4733879e3d7d2f8c120e8cd851e30c50a1423ebf648a52c5869114e5bb06361ce52942796a89dd3dc7690c52fcbb12d5d97e3373852a3c16d4a97618739435111e2f9062eccab694f2d5592d39c6929247513010e3a4a84e95b9849da3e51d1f23f3b618a541e6618276d2448983190f65d86746d221ed82c91222ac38d2e7516e7b0ce836496b1868f266e78ce9cba186b152425d625d91960df48f9cf350c380a94739e69db24e60754bb0cb7514618c98cb543c91faab8c176b1326eaa8aae9e192730a72fe763248a18660ac45bb26e31b14a5892d64aad133d2ea3cd823a57534860a3c4887934a96761d26aa9480aae3e1766191e18751a2a9419ea2ab6c87316e44c834f0e6a7cf43cb8d4327)))
(br 167
(k 8 11 0xa324ce70e3809aeb70918d98216c4324cf2c314639c8f6292625c8f7191b187430f647b8c373b1ce5198616e6713629dc65b29a73a263291e5f49944499ce2dc938d8c530451addaa354b124c26cce2daddc675186498a529ce6244797193b39c85192791cec1b480918d96d2ec324cc22c4a13645f936c146a4f051193657e6199218639d225b1465f143669cc244b638ca33d8c9399545190ea22fc8f13649a66222c9365c7553382da5c4f4b6911868f2e699d5636ab)
(br 57
(k 7 12 0x97126ad26617e4e52aac14eaaaad5acd058cb47907b245631b53b141624447979d7c1273d79b9d4ec10c943c53864dcd0f39cbe81b08674b426d1a9ea4ec1a292d25a3c8cec913653b05aa053dce66a1d44a1a672d55aec5cc5f1ae3e10eb12b5c625aab0bb55ccc8f0bb55a1e0ec3)
(br 46
(k 7 12 0x12719427a9164a32d525aba91919d2d6aa3ca8a5a30d2e30d2251aac6c8c347a26142c9aab8c6188e8e33db24e91d2614b92239d831b0be338bb35ca716f1338cf630cd630c6c97c38d926c8c9a8955477b16e55864aac43998b716f1b176c17982ad0f07618d91b3511b32d5187b18a8f1935571e4441d8623e839c7552944bc4c2165a8f648c147c146c942a3d138c8c3748bb1c6c31c6a314a5daadb3a7)
(k 8 14 0xf28f1362c8c3289fc38cf63053638c9b3f8bf26c9ab8d2e24ce35396c55821aae66091aaaadc623c5da6de62ac8f38c3ccb655a6d26670f3218c9288b773864b56aa304c3479ac82956304bb102479573349848c6c6a893b59cec11927979855c1d8620eab5197c44c2ad7ee33d88f156d7498a30aaa63474bde661e2c2c4ab29cf647ca7499877308fa5c4cbe2dca30f4329141c6b73d95473ced050f22f86d2c9d438d6e618e751944d6058dcd7e898bf719ec0f2f33d97c28d2e739ac377b2361aac13d98623c73a8e97d44479aa79518a38988f23410e812ad7e2ee0e478d6c32364789b55ccc4b92246cd523cf229c9b60bcc35888a6daa4787b55a8f222ada310f1f28f07276a32225395b1ae3ef34cc3657651c4f4e47)))))))))))
(br 69
(br 91
(br 137
(k 7 11 0x1d59279a6c4d8ee0e6b3bcd550aaa6ea74188c9c365726289b115409726a9d47488926c8aa5f4262ca5924a5450a53b95c1d59252dd4a1a52a2b16021dc3ab655b4f1e62fd3558545409553cd723cc32a829b0b96ca9423a65505af4d9bca9c8c53546bf9685f572554c179993752aa6ac76233f)
(br 77
(k 8 14 0x1290b956e7e4725a6b974890c58094d4c440c05b228b0f2034da494d684949b54988d3c2795551d0f239120ea6d0fcb893e9e14a408d39125289a48791a46c9825ce442389e89969290a9e1e7e47172187424a4750eb536285c9d5054a4db4f20a89102189122525d224d3491725c6a6173538785d11da991cbf9fcb4a7430c1a482a6d910373a3b5c609723065a43ca38b98791db343c88304d2968812e5b34308ed744bcc889b250d4a205721e62048d64cfc649b25cd1c8e2e85fa04b911c43eb6530858793d1228643cef6f22273875648e75260252464c461f53a7a8c187a9d6c1932d4299715ad76cd0e1e0df430df5b9f8d72235b938948ce9743c4154dba846cead96287736a93731922e2c5808530533a4eac52523a9b5b23573d0ea6d8889ec3c569af4da4d4e9e73)
(br 107
(k 8 12 0x64d1d0f28f550215e747238930b93c8cee617269094ae4d35304f622755c9cca7894b06a69387a9c10e7a8eb0a0fa85a28698a873364e956911104399e66cdd46ad2572364e90eab927a7495a5ca26aa2e652ab04f559739388729eab27b73a3880a7b732224edb34f878b90d29682ea9fa56c9947483e2e43a676699ea2474972224b92e61d557471d23a4ae2247d2e6ea4058b4f6c8404ba890ab9dd3d0f3494e86524b92021016c994a7ba89ea24a7a4d1de6a5)
(k 8 12 0xa6ae51d2861dd873b1554fc4fd55a3d6c8e18439c8e75a78aab648953caad1c3667e0cebba8ed9a794e86115a1d1c98a22a4d3d2917350e8e4469f5517504777bfa873f91aaca382228144c54a4a8741a79471293094758d3c2e68e2c43a6a6d9a7d0ca6970712063a0a1d16769499455902896493f5344688d32ca58a214892522161e810ee969b21e53d889d572a304650a7306b42a4d8a44898a868111d34c8c474e6cd1232488129e7348dce08c964f28149b14474c215b4927e1cf4f87c64dad55885594a44b3440b15d21ab11223470ee39a5a0dad5a4ab4519432232328cd5314ea4f6530f3cd7227ea78d24150a73173a7a4c206a653d43919732a75b49c3ca488762a62a1953057738f37349a474717f91855a2473b38a49a455a4685a1c7451c98cedce43c43d1285a1bcd82a7))))
(br 97
(br 131
(k 8 14 0x1358fac4a3222a0a864167ea125a53505ac8284b23cd64ba2c54a16d262e6a14b4a0a6a29f358cc7ee2ad25a9e929a28a48b7df68b29129a2cd63e2bf494d53da78b9d1474a7aa112952d264e28b290a5a2cd48298a5185169f5f5293c294588fe3e6cdb491a1c04ad82ad43414d431aa8a868b5f15fa2dae4e156285c7414d68614ad9524b9a7a88a9327bd95f38d4f2b71f199ac9d2a4c9ece1b2d988f358ab71decb6b32222e915741d99c75b1b274d0e7f55060d7e920ab888e9304aba4dec244e358874d154b6b9f851912589832d14552812e8b5f51b66871d1422e54620d4a4749a8d5aaae71148893286c13641554955c4682224aadbd5b15743055a867a9adee2b47)
(br 143
(k 8 13 0xab156b8a7f4118a448fe9108d9fd22a091c3f8a12b4d614d56d3d7e2eec186fadd245294d4a542c513d38d42569b51e56cad95bd38fe3f51c14289ad9bc8e4f444a7a8f10643c8547ab435a8c4f5064046d4f51eab2bc9c348238ba6f5184a5d2c92e65ceef67101534f3a295b20e53275294f0dba70755c8fc32632325d37711a5cc9d5a771424ec71d1c76a8f5bd387198aa134ead2e862a843bab4e68715650885b8aaa53f965c455d5487b38ab3cceda383aa52a52ac52c05d297)
(br 95
(k 7 11 0x1119ed1c6ca23150c52e443c6c699da22912225252227f7b29288d3d622442c8fab11c6ad8be9d496a2355b391e8e0fa47dcc3490b494464e3a49108e28f7350e46b143aac3a4ce438ee51c8749c40a4423ce93390e8511a779d8775065aad05cd6e226c911938b91bceea3)
(k 8 14 0x23636ad27a4095f8da942353d52830b667eab236558ab2b86c9fc214a55599ecf4714a97119119569cc3255b9127a2848e89af92e444a52b4afa0aa12866c91c5295a831b29d9062869252519b4885284a54d67a88aac919dc5550f58955a09d29731eaf98f2d75fb998f0c4d16c2a6d7e924962327a7a3c888874989ed1d2e12f0510e82b148282ed14aa21d0562d24a4949a288742b0494ae54225c4f74e246ef3f29e13daaa02835086aaab67131c7a034fa4c9c0ed73418929ab49488892aaa1afaa495475a0d1d5651c23d06a10553383ccf50e19c874288749d249f90ea3cb55ae3))))
(br 95
(br 85
(br 145
(k 5 9 0xe91735527f2d25a4fd0f771b21db7542a0a63d6faa94f5cc88d55439e863556634713142a2327)
(br 68
(k 7 12 0x10139d3f0a247cde0aac96b8d78387d192b906f11d0a17d5a5cb5c5c9030731d0c6b89a326aa7384a572d729e86832b63788e9d488841badc42872d47e82489b68e2aa9fcb51153b8c8fab62e431b2686938b9839cea3)
(br 167
(k 7 11 0x101409924f623730a7bb88898c88aeb55a382699baa84d11b55c3d1ca3c9ca7b9826d1eb6e31ce53911222e7bf9010fa80a7b750e76c9b48aa0b49a38889d4a495ad90ad444ea636bd4c648d9b889faab35538b7ddd5f2ef1f0834095ad96b86cc568f43)
(k 8 12 0x105232750c91926bcd502b925a1843ab5db2ad14e3a8fe91222609112457256a345268e68ca3d6d4633e4460f7f20fa32be93a0e444d9a394751d6c30ecfd6e8ee3a98409732d0d7b7c7c6b85c8b931e0555a3b668616311187aad6c56a4a444a3b26ab7f05cdfca663061298a9c9ca9d1eb6a32aa51eb6e3d391c8f83267b5f938bedd5a74468e29cd72230718ea62ef3f11fbaa234722213c9ca77188fa230739d4641d5b080b65112835ba393f223478fb8c4050a83885081a4b668e73871a44ad268ad3fa8c8e47c889472fb3f8fdd44895a21d0a2ad24a484d8f82691e4e47c8fc9d07ada8c377b))))
(k 8 15 0x2146cab4c124e4b8972049da344b8d947d1a63568428896ca046c8e3bd9bc7b25214d6756e764a63e48e23270915ee4e38d133d9dd46c90d94088f20447cca1ad1f40a3447a459248c8d53b9c4fd4703ca46230725a41e229dd6ca63651147dc657c8f843d5622918985c4a3a1eeb1f4448298b49101ad9073d8d9238c6445c75312e2bf5547ce748c4ef620283a6c11e6725cc7430474eaa725e5a8883aa44978fb8c8f93d88832491a9d05cf13448366c223e0b3127628a24459bca628123dcf010a6445366314988b8c51c5052e639da3f4323e7391f628d927b11afc4e9e22ad901e4eb554562210e810a4d369e8f73a444f4699683fd562211940a454773a9e46b1))
(br 85
(br 92
(k 8 13 0x15541c56cb3973a9c9e829dc94214896bcf471a0e9e8c92353daa93d328235233d6a88d1ae9698c8f2a3559297c171a6ab7351c7558f9414ee4a4fcafcee7b7d1ae35cc9112a5147a7b567a29f3d2264a38eab491435294f40856d3ca1d7c833a97350d111fe0e50cad4b841c8d1130450e9e204e6418a1d3d5f23b5d4ee907353daeaa9e629ed79da462aacd22247b243cc42a0c9ed7938b7d0c3a8cc81223a520e6b9c4a1a349e94f4f6863cccd53a0e4d149106d9a198c445ae53d568f1527e3e91e8f8f3206ce2b4a1bcd2e102ad838a684d20ee74f1922049a224c647d0daf19)
(br 96
(k 8 14 0x4d43f95a4f48da2995250b26c8ae164d92248e2264e143448fa53ca4d0f874749cc6143279487d293272928faa6add1e7ee31da4c4bd98c526b73fa39119385edc74728e2b86ce0ce333cfd29147bd94fc1851cca5fb9b9e3e0b211d12364c747a1a0c49505489d22a6a1f0d11141a1cb4c614107fa0a0e8f7354dce5255b54c5653580ae28ed0e7e1f4893a4224de9a994a1c76530723ed391147e4e071d0d53a49643ea268e47d4f7391f14544cb51128ea29476ad267e4fd111e71f29ee723f27948a3cb51f44403fb9d1d06e723a79ca4fea70da09c575694f49c938df01123224ea2247142c74d2284e70e73aac493a0239cea4f0eae94888eb54406be83a3a75246a9ba4fa8f)
(br 100
(k 8 12 0x27aa527e610be378d92b93d15caa984cf4703097497b391b02ed0cc28325c2250a1067f50a2327a7a3c645a75de7e4b96750ca7ace4c5432ad542c35b23cfca7ace28248a268663a38479a4a14464ee30e3368e3a4977222186b67f419730c6aad0c88b8c446824889138d4323941244ce83a397f2fe23e4aed2e626b4f2e74771c464e24a445c674a24bba3d2f1f14fa980d249d2444c469f5329815e3f4f418ad1b25d1cc2b55f3aa3f4f1150a42f90cba04541c7dd21b25d2b48289a183e9134320c50d5a47d4344eb44194244a944884298493508fa24e4b94c5f5691f44d5453c898fca4aa47c8fd3d5f013e3f7ba3bccb7afea78c8eac6c9ab44f1ebe4549105d4498c48a968e2246c8e944d7cc1abf4fd1d0c27a89a1825b3d44d0d5ba3a4e1b257a7d4c8ed7)
(k 6 9 0x15f203071c64a519839f438cba888d24051d949018ca9c508454e306133a0e871d6c824c7f48a94750c63fa05d212d83ac632ad))))
(br 81
(k 8 12 0xe940a943d91d4397b378e708e73c1c23a46871bd02b123e415c60f24d922119a7d7cea52a3dce38c89222525429b11373a3e4e23e5703a94a8f4284b0da3f89d43270d53a91f499dd5ac90594a5aa47c37c1ca710e21e1e23f7b37b8c4987950b541bd428f588438653bca4d506f3b9b28f52b1442a222b88aa141857d378e33da84a0a6aa3c464e2b5273cc93a626f06f48e26989ecee4443cec24d51f88c9c3d98aa712256c1d6220d5f085afa474914f3b07b1d4ef191671ac9d8eb479ea27116a847e8e1fdaa6cc454ab9)
(br 83
(br 92
(k 6 9 0x3f11942bccaf88196a227515f9da228d08d2925091d024442324d23a048d2b9ac2be4779a949da524b5073a8912b59a21f19629472be36c3cf646549285e6b1)
(k 8 13 0x14320e44a864764644507094889569d65a88c75c62be1275f4bc04949131d28a36a3a4726ce6b104090e204934927b290a221f2d39d03196a84c63a7510fa38a651e465b123a7b9d1f08e9d4d59ec456226247a8650de64b488d3e46b1069408589ed1e7387d28652d53f9314b496a22b10ba874db0424e3a24c834688110353488206e67348c0f27539902936089325243a0494a35422322044fd4d40c6cf2931428d76907464a4898a8b0f8ca04a4a44a7a0ea4a52a16a81aa91aca52248814a4f2a13a54a56c262e748851502e7286034f29f4310e8f93b1491e6e61d537537382ad345d27b0f509cc50a9f232528c92946414f8094ea6438918da531ad22794088739a4d62c5))
(k 6 11 0x161298fa47a52d90c249a26a0a841dca649a26a0b246a94ab904b18c412a612d0b5f3a873498a566972ad0225b26321d4a0ba4b857ce6d931b255a9b)))))))
(br 159
(br 83
(k 8 13 0x1054893321d0a23a8574aac35adc5b848a0d56b9133808f21d2438775d936534293321c57dd2a1a4643aac80a0d22a50d24393348cd64dac4509764b41d577195cb545c873a9450adced3c8a13682edce531aa4056e7314fa9a4d0a23ea52928fa1c99873a996126c7358972e7135a99da4cd2358a4d22c529e5660e9da228f853ed25cc651f11939a7676cc42ace783a3e4b5534ce63710e621daa1ce14d0b752629dc15561ce29d0d6f7f5d84992d23936ab2a654f1abfac55a145839d34925a569335f93b71cc63a29307126999c73147e8ec1)
(br 81
(k 8 13 0xc938c57db2324d550c4c5d9c71f0b971a3f47172173914d9198fb9c8e8d9286f65c8ab0e79aae5921ad870726280a2671a7652cab8f8b9091474635591d37b0c24e6a4749b2460ac983a3c226656c95a418894d8891125326c74ab59a4749114256a3d868720e18d36106c92959a2268fa94d5083488a14db25760ea9dc64a51511d632d55c9232971f2f707619dc6c8da32692324a4c04c2c7686202e729277a78d528250ca137a9655b25c648c799b43654a64dd43657737a963e8b3d15131d89adc0d7438e9d221602489051ce653a414373d84e99a8b0b9c4d8aa85a2a34416a291648f322242dd424675bacb48f9b23663247e23351762ee33455c823cd4a08cb454b411d2335a14169721c5867756842ae447cea44ba49683791f7b53d0a20a79d251f1132d3b91f73c054abf)
(br 85
(k 8 14 0x284ad0d94d9273509b58927450e74d81cac475839cc8f92713c87478b11b275222939a8f3324648895691465a293123e0a15ab11d458a348295a53d2347a4cce41d1f24c9aa0a9b39b04478829a43aa4c3ea34ce3988f11f418654797e676c88f2b441d1f2d15a1cd1a29ab12b4b932d1423d6256c14a53090747c4ed1f350c147843a3e6a6503947841d728f9a9d423e862860f0536aec6488fa22b9a6a3a2e45cac4c123ec90e747d62325265506497c932e60e19d7e2e51147936759a843afc71a3c12676a0d82e70239855a54593498290110e3aba54a910a55f9e617f2741c60a1d1e1728f2e8e61458faa628b5b61afc478eaa9c1c8e91dbaa0ae3bd9492ee50d6f4d054d4abf80949568a124f7564c142e686618b7a9d169e232bf38e4685)
(br 91
(k 7 13 0x20289a84246771ce26a5119468ae2fa969191d314569432389a4c5d911364628899d54a791e664b045369611abfd2c218a6208bae7a1aef2205f1746b3048ea824796e1c3046996942889bc828bb33472e73981bce6c11ce2a72d5154b89aed12293050b0c154d3c850c150b012b4a59ce39e8aa6aee9e9b)
(k 8 14 0x48c91a1c43818cd242b24b147ab4a519214373d3d6252a6c4388986d4497c8991343a0e8f498ed033a4d1e23d0eb1061479722e522d556823c8d3690b4520f0512676905515cec550882a5224929bf99c791aa911121db133b8911dad941a1d4a0df130be52c8f49c1c999261ab4b898d55de9e770b1295128720e2a745a7858ad25caa61744152273138b92c43517164b14c65f0825f8412c4e6449bc87a1b9d36bb1119a98a23d0e41c83a1d261a43390a632829311e3b91f9da342fe76429aa91568629ab4d2232d08f429272e5d3455082ecef1f089a38918ec1c8e8e948a3d4ac3)))))
(br 169
(br 150
(k 7 10 0x58a8cbb0b1b8a6b01143929452b73b1361cd4f4380c3c29d7664864b163a07f55afc5d68a89808c5354e717e9789d7c6a88ee6541c89125c59120289ad8ed1628ecc4c8913015f8b93b458a3b3118b015393126292dc49a943ba89731935c0aadc747)
(br 96
(k 8 12 0x13b44c47a26bb16e9311d5356e324b929eb114f5da1e44e3ab76c93541c6a9335bc9622315452e4a79ae43aec24dd25163ab7a4a6c23c939d92512745a4ab4939761fdce4692710a53e4e634a53623b2739d1e111a391f257188f39c8ed240eb254d68e8ec460eab039ac4ed8ea4a2acf31e67f2e673a28ed42847aac7b112730e65269a99a1676354ab10e1e4bb5b8a7aed5725888871e6ab29e8391273738828ad2c97f51d5626c4dc15353ccc413dda3a4a22b473d1d561ccf325111998739d68e2c55a8ec1d26a7)
(br 60
(br 95
(k 8 13 0x26a38e767b1318a8ad9a8e752a8c444d926a92b9d3629cb7294f639d252954624a6d23a2964a24b3b9add46391262258529dca714a538c4a661d275fc89a932914452bcc94b8cf62769720ec5a26a531885172d939c49f168998c7751dec12cfe2b4a53b840676b1252a53d8514a46cadcafa52e74d8445629715f76a2207ebb73a6cc629c637184ee4a9ab24429ce3ba95474f0a53d8a53193150c73c4d4723)
(k 8 12 0x22a48a8c45535738936ba6c4ed46ad14a6aa4a2954e226f30774ee2ac914725c778ab5546b9032a4d625294d24c6ca953639c429ec2eb01739cc2eb3580898a1549285da14c7321e4f58a4d4ec529a6aa0a1e74953561929050d9a1a27351aa73c94da17192d3d4326b138a8539a46a8a773dc498bb448d4a6ab5d0a0e7999739ac0439c73d3d36539af2544eea1ce4794f4344c494d51e86ae447348eead7a8aec5393624ad7878ada6c5f35e4e1369ac04ad1c61d5294db2492b5e9e126a72c2a79513a64a38e2aa114251cd9c88a1c3ce61af4d29a94c3e9e9b2789ac4c1273b6bc3c5382992539a8439a6dae8990171c9c9d9359484a5aee910f5cd8b01a6d3ceeb7))
(br 141
(k 7 11 0x2e6b11424457273142364c5222cd5895a9b15a365115c88516747a5ca486325e9ed726a50905496930764aac1cd47559aa26c4890a730e948a4d8aa70a6c3d7529aa3a1f4580adc1074892eb1222a4a94a629eb129498c8c4c6bef3b98202a5438e741d1e8529e23c3e29d5f51c9e9120eb990e3f8cc98bcd561b2c92dc82d3c73848aac622c45152523dae2168eaba794c6497244bcd36bf)
(br 168
(k 8 12 0x4043cdce6c949489492252eb111358942b7135be91351d464d43ac95224ec79a8ed58aae42e53616249509251ec5597f154b87391c225b3434c48aa85464ec9339d22c90936b942112592027d1628aa4aa1518d72845d24a894b84d9af5f1aea1a670739b3450972285922fc98942c94b93545545224b92da354aa172978a8ad44c73d0d25a2b24c224c4bafc92b249a8f392ae492925ae8a514b2544eeabb6c844e6a9293b2acd58aae473a7635525a4b25222e42c4a54b922d72524ed722c5b27d1564b9075152551a859a310a35c871a8d924ece7354898b12e5aebb308b90a124daeb7142259365ca8ca195f89aedb220e5326c449dc2c8d7918b7449fc41d565b9cd9a43)
(k 7 11 0xb9d24e9292910d9298c680834d2522445494bac426c7f6c962b714744e6a1d48935c28d4a51d56d9928f316255b64a4b562a0913aaadd2b90d939e867493b3a49b5c875276a18e7b3a8c975b849c044993573c1d620fa42d24d91da499b21369741f866355b24499ce8a84badc809d2a7428a529d22c5))))))
(br 59
(br 179
(br 141
(k 6 9 0x13610e731229353b14222d553ae41228352afc748d5489420e644c7c8e94d80da4286032d52b0c5f8664a73992773a79ceb7)
(br 150
(k 6 11 0x35430ea3354b98f97e26ca171cbc295b2314e70d55dc1ee23150718a83e469b4b2e25cccc202a55f9cf3b)
(br 60
(k 7 11 0x53462a0b4b53c82a9e3b51f172d9a6cbcbe9e682971a5892adb71a7ccc5bd7e0e397c14becee922638b44d334153ba7856b0c62ae4d5a6dd44c64e1731f97864b55313072fa78a6b146acd69623ed538e778724e6a95a245925c5155c8ad284b9988529045cc451f18960e4a2de0b499796b26b832e66751)
(k 8 15 0x9130cb709153b14112f30eb0f276c95183f8ead52dd362dce753ae45c8e948897adcc36ca943a54e186912c2d9529015849156861a9420d8aa70a542adf0e67105515420a6904b67b30c32a8ab7529755157229428aa356b248aae4c23248aae5222dc56a2456a3a71b248aae59a202a51421c4a4a3d4ac30a129546284a53fadcb89e63ce6a49d41a69415154d8c8f38aae4aa30f4f0d952cbc3654a539432722229583416922e66196ea56cd8453b8c2ed92d53385c992294c92e576611922958620c44d4b615d9115cb645b8b73988326b4b296e751b348751))))
(br 189
(k 8 13 0x47eb6f31d2c95ca8c739aa2458aa717274874b0d2230db2a50bf30d4a2dd5a538a71d21d2c3489616ca9480ac230d22adba99c6497225e2a29428d5ac922ab9a28928b9a2a845c96e61a95b20eac922ab9488b9276a793c6196e730a35ca442957e9766880a9422ac9518d553ae411e50dde9e83b0c53d464c4a13fadcaa0bb30db2a50a7aedb266a84499458096166922ad33d449888fcbd312a9314282ef8392a0b2fa492f0d797e3498a5e85a693518c4d4c78331a42d34a6ca69e10597a9b5b171416c24bdab4f071dfeb2a6a9f3bba8ada2683a625b65f4b29a4c6c24bdaa2dd0f4be534f129a7929accef0e20b854d45c9425529a6a8c9828b0cbe4b8d29e0c9bbd6d4f978b99ddd42b5924ed721865d974ad50c56a27905f8c553c7e7617e53c7c61c1c6b97f2fad849adc2960256b0e9f1b)
(br 219
(k 8 12 0xd714b1f23ea49e51b0b7a4dac35c82a5307a49075bd2d46e9b3307949ee614546edb4d5745246b61dbc576363a4acae6eb738f95d10144d65c73b2528fa5e23f6fa685396f2717f1f24e2e429d725729ac59d9e70e2e5274c52f0b997d2440452b663f4508f2948a98a795c8a364ceeea29cbb96f2f4ee5a60c53a0e97e9c2dd115ce44509b25cd1429e3e83d0488d26375b0b7314c9a29aa1d45bd34b99873b5c8c3246296e7451922eb542156e6add4ce30c15a6bade9a9dae49194d9a91f30d739db546190144d6e4ef0f293c8bf14eed172d514a99933246999cd0a2669b24cf2b7074dc55a80b0e374f)
(br 199
(br 167
(k 7 12 0xa541c29586c52e294a0c649b24897f173711aa75266b74ecab7517e73986c1a4618c28d6f054a64e192d50a1c1b9c80a9529c38d5104b08916aa528320b49a5873dc5354a6675126ab8a762977116f054eec25c505051b8cd4a5cedaa3250519335949e414156dc5861365b2fd6f1b)
(k 8 13 0x62c8fe0c71dac41e9241ea33311fa88e3b791fb9cec5ad611e70e968b9b5c6ab8d1fa8d2ca2a969d8ad40531979878f91b83d6c41d2fb5a762b2b5b8d13a583cd2d3b1af2f41eb62849aa5ab4d2c509725ae0e8fd444065e8f92fcb8629e49dc3f0e83d6f2210b6920e296a329e3f5125e28b8746e0f5bd397460e3eb59515251399852536b741c35e932f0b979a531fad8518c553c7e767312e2e54628a96aec444e95da949729647e5ea36c8a32e4c502d9fc8aad0bb2785151a94c21e6832dc529fc9710747ea2a366a2435ce344e9723))
(br 167
(k 8 13 0x61a94ad1d262adc5ba9c0d548a9d8a26c6493b87a8d7228c5f96ed70855bc054a5c429d233b3546cd14cf75087a8d7225ca350811fa2a8d5ac92e4c2186a10d75b986a50eab96c8c320256a8c61a5d9a32498dbc186a364b54b88ea9dae523510ad28a0a31488dc4c6b0e364c561d6f4d2eb3b19224d6f05b081fadd3b0c26298d721731f3148fcbc5d63f3b6a8a114a62d353518a978e9316778722b51949e420b3348d4a2e5aa5b852943012b5871b)
(br 145
(k 3 5 0x2628993187d2d2f)
(br 68
(k 6 10 0x12d19ca115a5288fa965a6112fa28b99d9451c617f778fcbc71a328fceea22d72f25283a5f4b4ee5aa30c34be8a0bfbbcbe922941aeb72ee0b5124a52cb6967f06330cb95194e97)
(k 8 12 0x535275bca491fa8949b5cbc5b6a223f517195111fa8ddca6945a8e1ee73b1734bc4bf07af19b6fa8a5a252a1354b9945b6d34aedc70f4b29661e762639711bbaadf7735e5e2770193901296832845f972a3172a78f8a6ae2c33260f5b2b656e4e1294b6976b26293d6f2e253452db4d1c73b0c4d3583b6907b8d2f0e47c23f51a2cbd33252c3929a8d2ede35d335ac8f8a34296116e67c38b92fc20e3ec32dea22fcc396d2c15b270a12b64f1f41d8624497419073cc8351d6f4e472762da5561d2da597330f4b089add73695ae9a61c9dddc97dbea2146314f2a113b64ab44b9b23ca22b9ad96d4b442da42b4e341d865bd345c8c92e55a47d0750d445b9073cc835194f5bd3820d46364fe2e47f2ad446705561e96a8a924c501ad9e42777761eb70f14946eb65fd87a5c1c28dc66bcbf7a5d))))))))
(br 179
(br 29
(br 136
(k 6 10 0xbfa38e65c4a39aeab998b7122a88f2b979852afd872514a30473182f3538e3175a08c19abcd5614287091a3a1e9761c7c35d6230d4a25a4cd7e61d1c61935a5a4f1d162d755c1c53d6f13)
(br 147
(k 6 10 0x354a529b750a776b044d94e52941536ea3b582851135456e1828f558ab1e45368a416c35152b645389ac05571f1561e54e354795d54b3b0d752a262eca6b0cf216d50576d9334619e6a2a1)
(k 8 13 0x5894e30d5a8f05da24ad648bb1b273d3c6c9ce7358a6ca88bf2b4a78da4429a6288582d260226c8f6ca945d8af885284ce8f6195f23a80b9c8307320d833338d4e4b0c39d9353163e0b6c308571a26b74b8e74b46090a3565a2c5cebb11b73a5ab74d833912c908f9da3ea8a5ab10ea23d0a2443ec1558e31c6752dc41842ab71b584e6c512d47ce7418873989d9cf3147de671b054e08547e5e10b1b9d8a3c74bad365b010c38f90ae952861a9452c6d2d115a8a5acd1767950da41ae73aaca74788fc1c55a9d221766cdc496a9c60adc3294ea0879a7b9d3647c4b6be2de7655b250f1b2d74b97d0eaa2983411566ca773516e305874d749355253b544584ad588bb6a9e62ab9)))
(br 39
(br 150
(k 7 12 0x8f0d947c049aa22b914e1fd36c10f280a8460885528e320d4e1aae341d4251d834eca3e4c5cd2d46585012e45390f156834db0430e1e80a87224717228ca78c88323ca7718a1296a3838a29aa8f26c24d4e4db04b92877a10649a9c9b2e46aa87225d1721aa9b2e4b15d89b28d9288858a8d334ee3a146b1284a5809cc6497629ca3e2d82444ed3264a16ec92e68a1769b2858a2ec5d946613354a89)
(br 141
(k 7 11 0x1ec47b0c5cd6e9316ea107f1ec835f83dafd6ea50a1c3d62528833cd7e2fd6e9b1925c94f26ce626cfe29e9b4289b2e5222444899c8747879906bf11e304b941d0dce2e442922bf52aac314a6a22b9428a50e7399734cd26c51119aae52252511083239434ee62e710639ce629f6926b51499e4559c649a3d82a7)
(br 168
(k 8 13 0x2fcd729c92a4e246668f24a4c68e2fccd99b9c80a9461499e945eeef8d33473c664a4462a0a3ccee61e775a0c454d22315c5ae48aa0a1933528693a978f21d1e2de26e3146324b930851b2423e22b94888f232a726d822229b136a5284f2d5266a494d5254262493d3423e0289cd5b26251d2673573861a94cd29a51ee6a5ae48e9af0744e23610a13245f99a0f8c483a4aa1a5e8fa34b9c98499736c92541dcf47175566331fbd8928a347a26d947e4f45)
(br 96
(k 7 11 0x47aecbf0d647a4c418892fc091b9d1e3ea1a0dce4748f911a799c871b242a0a8ec9d1eab16e0bb5ba34a0a9644e8b272e5b252c3152642da45b957272e6921572588a6ca18d626cf221c9b5d95f2ac047a1bce3244b9ce644460e9e2ac893ce8e2d3aba1b9d0616e7923dc6292225ce478e33cda57f44526a7)
(k 8 13 0x22a8ee345894a50df44569f595343ce92ac86a8b726f0679d662a3cca595485a6ae498b8c5b97241542538471cc97a8f251055096315c6911564c495facc551d28705c298d36511a6d840fce75c9922e4c98a8b9325b239cc922643dceb91aea53f82fc8f518735394f4dae41cd4ec51d25b98629b115ca950a2c2a508f52b0c8c9d2c514655b2422a30c9b110968547a26495ceb94885f9068d069469b42fd4a85186325565386952a44ce06b47b0c619c6bf11e931921b28d5d8732c271d3d622dd729b135628e7136b75ca9ca6a6a20c9b6a86ca9e39a6c83b0a94f375)))))
(br 49
(br 85
(k 7 12 0x1f60e5f35c5452d999336090761a3c11f26618c7a3e66bf02468ecd25c4bcb4a5097bbabe8f99a6c3385da448f17667c185d8bb4897c8f18224d766799a0cb0a82978bbb039112e89a3861c6cc114635d72d921692236bb91b14a8a9afabafa3e7619c47a5c51c1e5a334b91064691ec173d0c326ea12e752165a2449ab04939865d29e23e2793afd1ee3)
(k 8 13 0x62a3cbb07541c8397ca08c548a3d8650c61ccea8889968f2e35fa5ca8976930974790e53d7e32444bcd7253c30a2452e0e5a439b26b97397c2c512875da6c6090e10e9b20d764b485304b12357e0d242a3d86ad1724d841c045252d4dccc5cd0d7e0febf083ac6868f0f248a0d8610e8326d76a528625d7211eb94d839d92b92957e0b94da5c444e7669b2bf0e7a28c92e5b2325228f14a39e8625c874d8c31e6b9479544490e1ce6cb24839ceb94790ea21ac5c90e9b0d65694a26d72bf3c8b10bf4ba0ea50d952826d4acd14ac35888964d14d519288ae65aa3))
(br 167
(k 8 14 0x14eab0c155a4c29ce6a30a4c069a55b0c5f94e5bc5f9ae52c6d5621847b5c304bea7498ab35c5c8b9a88f2304609f46e2b50143cbea7398498868f14d4b86755afd87730c95ba36325694452609a9e5938351888893a3a44558e6d705b498e6c999a6c4d8bf51823ee34d6184da9421a3d5620f5107328d6e619e54210139a9c8f9d84d901539cdcf4306d5d66a4ee2a8284bafd1b1718aa0a79c088ab06750d9bad343651b05b58932964b0962acce29cf7a708625e3d1ee31264d8d538ceaa69013254713)
(br 57
(k 8 13 0x50b5c5d58aa70d689899a4cab25dae10ac50d242ae4415e642926c153c64899ae10b434ec9dc7d4ead0a335943294a3156872380e47f509cebb05caeee62ee4e28686ab2fc1c23887c08f211d6e43c975194ee311d7395f38c3c9837d33ac6d8756cf8d923aa539d5b8d82329353d7e6661cd725a9797892913a2aa2d91574993847483a3b5146c8e905476c3ab73d0d3330e1e4a54bcbc5cd6e55c9fa62be32505475cf43151afccc6b96b2952f2f1b21f8fe2fc9f229b)
(br 189
(k 7 12 0x1c6330c347a4c0fae35f9ec61851a3e264b0489427b14e4463e9330ee68997c3048d53a267198614e8f39c289e5466b11e0ccc32267b2f851c4c9611ec328cd65d11e2f8bf2848997cf644c9638c3ca8c23cce1473b3cb0cd61b22611b1e6767b7198639c52dcf510e39d9e54647)
(br 46
(k 8 12 0x29c23d563cd4f7314e11eb955853ae5471911e23e929688f50ab45088f14247cccc355864a3d470711a5c8ab16e4399a262e4c139ca1445e62e479942c951a6c5c8c153986137275b88f55b8c2c4c1738c1969421b29abcce95c8bb0d6a324f8b2ea2e65a8fa2853aec4db9c1b27f21a3d5623c9b13621ccc39d4e4dbccc38d92d156d922a82a84284a73c91f3b71ef44051f79a26172f3b9847aaca31e651a9e3210f1f284c328d13568ab10ec328e0e28c439474b96e471868f29dc7a7)
(k 8 14 0x19a3c83abcd7e9b1c65f8ab1728dbcd36971c62fd2e24cc3096bf1e51e670b9508651c57e1865192c6190d1e538268e25b10d367f086498a714abf7988f898a72848f14e3f2ac50c15c60e72a8fd367b0b749893b0d1e0f2b74d942325251d45bb554611ec11a479ae4629e54e6b17f56849a9c79926ab488ad4783329a55a4c304da39d222e4f2f34d92d0c9499fccd1e5425f060bcd4e2dcf614af31ceb711139de671a9d361fd0723c1fd360c12e5ce7f0493fa6c673312256e3660bcce3558971567f1428723d863247106cd2dcf511aa21cc214255354da364d5359e42b6964bd4719a871ef572d51821cb6c328c23d0761d6c3cd4e51853bccc323283a8f026b28ea594752f021eed64ed1ee344f4e47))))))))
(br 189
(br 29
(k 8 15 0x30c2b51e0b129e36692152211ed918689c054a610c30cd4195701186e95294e29c47d92ab30d422b464a4452a922ad9274a143a54a55ba89dab45d97e61a9438d86a13c8854ec9da3e47aac6a90a9da3ea760c9c46d4a305565cc71d3c3054e5594b4914b1f348a7079a9c8f60aac47c735391e74a950a1ccf344dce57cc51871b18655b3438d8623d15545767950da430556215223ccb1182ab538e729cab4b847cec5592e66d4425e762c4d5509e62a182ab2dc244975fa0ec374ae4619075d83dafcc32dd2e25c79a3cb111f5899c245735120e5c51d47b05560e247a14b09869116e6189dd8458b56ea6719a489071771f6cd442fe3f1b0bb1d50679528c308366d451b1865d9e54311)
(br 39
(br 168
(k 8 11 0xd741c28d9ab90a53c8a3a8cab5ca4460a262e529838ab4d5450b1325235d8f93435d1e41c2ee3f4716ea3a0e5551894c1c55c7c44b5c519868f52b64a3a9e20ea329cd657c44d474f479731065a50151883b9d1c9aa7628aab14e73b9a274f113aed2e3ee711e19260c7c8923d5647d62051e6375b491f51efec153a4c8399224ac93f892d7420f454151a67141bf91a5c9fc32501a28aaa36c8b11c66baacc3668550d5a68bb82a4b8d454f2a1)
(k 8 14 0x3245c934931271516264839d07475cb64224e723d6223d7223d4a7f08f192a314639a9d7262874afca69d2b952a14b081649a349ed6223c53d0747a958628cab648a7628b10ab889345388f55a14e75ca4423e8f24d6214c83528b13685fa950a0d6bf17ea529c5f992ab4899c369262c4b9538d939c552154a30ce34a52f2c271cc54235c8f30ca6afc930e75ca9c9d9aa21572a5ba9e44d4739fd7e4983d906bf2dd4a41cb7508a7b5c4954f56e8ebf0c094b47adb0656d4f39ee71f558bf0e649b14b90e35c97e7f14a1cc8329e9362873cd5729153c6c3cce35f91f498739e651e46bf049cc68ee30bba392923e4e1277328e8373c7d5635455a1471855b8d0b3b10679c7c3cc5ce8e83b4841d3d3b5cb9c47e3271a9e53c8f4a7920fb5d16e55a16d20d5a39c74fd5a4d4ec1))
(k 8 12 0x1728991f44ca7a7647e8ee35f91141c3a98ae361a5c5da4c1aac34888f4282157e8f9d88d2ee3e49ab46297247d2323f130f2835f8835d893a3c830a3b651141c1d86a51135c879ae51e11ea5262c95f88f0bfbbc7c8fd1c2357e2fcb947b9c9aa530720e1e6b94791136447b9d7e55a88298d6b91b2186b92950abf3ca8c97b2635e4641d93346551476ba3e9314983b0c6bc8ca652c73d3c48c7c8891183b0c4c5476bc8d0647c2eb1f93cec1349313aef4f0c1a48fa53e625d5518fd1dc6ab)))
(br 49
(br 199
(br 85
(k 7 11 0xc247d2683033a3e9253c2369e53d1e67718e319e3f27047ccd83a79838f8cd11ac12e686e711e23e86404c928650e9f477186497c64a2464a3e3e97292111b88673324e99e0e9eaf83e9d3330fa74e4c71a678ba38e951ca3a024063e8d17e47a8e870729e4991b5457f0d9afa36a8ae6861734944646d7)
(k 8 13 0x1070f241e2a3eaec448af94e0e315c6224268d34f4798b50dae2e46952471c7d112257e97176932864989753d7e3ccc95c858d0cd71ae4f1ae6f147a1943a7a4e28f438397d769b0d547d221768d4188329647d072720ebf4792623d36ad29e4d8878f65326c339223ca0d76112a7a0ca79d241c9e8f619011fc112d73f94f4b9848f9d22d8e953d23349e4808ce3ca46855fa9425d135c84bae53615fccb0d1e22464ae4a55f873a3d4312e235cebf0a5a288f1ae231f15fc18b8ca68707a8823d625cb9c2248f8fa5c57c7328a8915b87a1c1e5a2e46b20e2e52e9b17208564a5ce7a78e791afcf2a3))
(br 167
(k 7 12 0xab4d454bb8d797dd51b1dac11364b94660d774beea4be362b4ab60a146ba4c6195a4a583518c5b06b5c9cd7d3851c04d79782fd46975a443e6b19bbc7c519724d61e47d075d9a75dd5f60d236bc4471871c057e19287afc8da3eee11b42ddd5f25c9308dae52f436bcec0f22faed362e4334b998a6c8f1511e592bf518a8b34498bf5db0556e7)
(br 68
(k 7 10 0x2e5365695633b0452887968d741d8226d2d368a514b2d308a533aec125a1b9d563652d25297907a5c7d4a7f09dc551a888f335d7222ab932556972862fe76294610c24bb3450dce50e0e4328689936479115f956a217224955250b9929d483a965aa3)
(k 8 14 0x324b797e0e6baec26c8f64922324d55ca8c649454557241d82ab11e489269da5aad0bf8f90f405131015fc7d2e52d1d25a8fc060e365112a2612767b6ba946493b4b55a2e4d94b4af99c2e53b4b9e4915298730f4b1ce97dbc6ba0f5f5588099293a0ed919a5cb9c739b2431b2569732d1ce2e47e2e5b2795196d36551515330e793a662fe775f5ac719864d4d523a56cb45f9e54623ee725a60c1d574bd391c1cf07126875d8b95192f277772968fda48f94383d446ba0f5f558934b55a0d0ddea24beb3432876b21e938e783d2c465ce50d496b85ca8e2649d4383d7f7a0c14b6d6306d34b1862968993b8cdb48ccc5622bed72bf0755d342adc6838ad11ea32ae3f51d39745285694b435d8a4d7d5723))))
(br 68
(k 7 13 0x4ed451b48290520e43398a5338c3510965c883a9622314da314c32d1726486516e5ca94611724317e64956a21c6bf14252ade36193252965a7f1921926116e509925cb66a22e4514dac90b97396ed996a8c2dd36399434065a1367f1ce5f8bfd58b793a8ea2cd0d706924cdab74d84963ee7558b938c5cd1487c948cc154ec1)
(br 145
(k 6 10 0x4d6528de057551439e9ea1ae351262898a78cd746494e5091982943948bb35d2f49c98d1d57610ce525315f91393858d24e94654f5f)
(br 167
(k 8 13 0x3aa52a10eb25297352be94db4a1a02648c962e4e44ca53f88f202a512680993330c955c650a2e4648755cac3250d7b0ceca3a76a0a0ae348849ac4a51b42fd4a850e35894a3255691338bf24c39d72a720a9b1aaa53cdd430d1e498e32fc24dce8323d5635c64976b74d893855a4686730ea55a0ce328e9353b04c59c6c18a0d1c8cb9e8611a51ed2e326ab8a777360c2eaaba3d0f3e38c9aa8e20ce3ac8a2a0e0a30ebf7310764a0383938739af252e244507351cb3070638d6148d7696415251569aae45d88f39c9348b552999d445f9562fcae57e0e0b955d0dae14abf19280a6d6f1b)
(br 57
(k 6 10 0xd55d94f0714e71cec6b93b23471e0c5b9af7f87853c64e38f9710a38e961546e37783d0c44536136d729e1e8fa0f5b12750e0e5849b46493c1d4f5f)
(k 8 15 0x54420d4a6717261093508a114247936a56c8b9294c27f2be2baa5b64a12e65a57cafc9d4b17261356cda8a8c6a9475451a2e54e1e694a6d4a1d5427909d91a0c9a4d1eff5d2869dd8450dce9dd7eea20aab8d855b24b9a8a44838a2194d579865414479d55623c49a443a9fd4ec111360a9226d0738c9d8d750efa20f4351dc62c4c53668b751ae5fe6224d8ac1142356632dac8e714e4dd1ce30e7a1c1ea226c65d4f0f1ae3054f4741eb60ca4d841b9e32ada9c5c6863a543a0c1ebe4ed4b20e20f43b6d449784dade1e29ce328a9b20a315dbcd5068e3260f5b1753055b538649874183d7f224648cb0432a327194783d455f11953a5eaf8a732e6538e8e83d6f4e5d)))))))))))))
(br 136
(br 90
(k 7 12 0x2ed22a8d2441e9ea58c39fba453c9b98b64244795445dda6924c5b29d11958982ca8c3488bf2dc6cac662187512ab671ae6313683cfd561564fd62bb13358afc27f6798a9e4fe3e4760ec347dbc9e8911e6c10b19eafece4c458cf5ae464a4cf46bcc6b63cd3f04198d3f55b34bf21e28e69335312749341922c38fc6c4786ca1dce29c264f6bf11343aed62133130f24ccc51b2756e2ec35e6283b355753)
(br 96
(k 7 12 0x21c8798c4ea662644c53a47a2c21d1e7ba988b21dc6bf1c647a0ec308ca1c31cedaa53d13a99311cc43b553644d4927f1f24e49cc53abb10e3a85c6ce989318cc4d3a38d32325191c6991e64fe661e5c65b1321e67954d3fb294b43e9e934dadc5b9c6267674fe362ec879773b6a8e74ec4eda4b4c644c6a65463659a485b2a65b9e6933c87991d9fc6c9896e79d4d32a7)
(br 102
(k 8 13 0xe31c77b27aa793c4ea5b5325a51c8e3983a99c9d13a915469e630673aa3e9ea941d9194f5062760e20e9e99d373f0754ed6747c93a3e47c93cc4ea9d6491f2053253864a3f1b23ee3528a338c378d29d1478f87598b646c9169923e34a320d92cdec8ea63651934f9f8c952a4556bf13a0d29d38cc64c51f1929d9f88faac8fa0e9d518e346d0723e48cf54ac30754d913227332261e6eb314e8d704f3a9373f5584fe62ab7493113f98aac4fc7998c6d32b7)
(br 108
(k 8 12 0x1ae47b2a14d4a24f6153c19e9e8f13241a6e6253c970692451f578c9192ce97ded4f8faacb7893aac8cd871ebb88f11ea5157197188d9c6a528cab1c62a36756e362a38fde9cc2ad3ab79c74f8fb0c18d3a4789d7389d6192722c8f919aea4419d169915547c93cc6ba23e98aab7b1174f2ca755653c46edae321f192ab1313a5aeea4ccc562bf12789953408831194391999ac51e35c939ae464a9cc57f4f1759fc7d56bb)
(br 138
(k 7 10 0x9b989c6b70bf5bd1e71a8c499760ea45a3cbb11e5d93134924da26d0727a2364595cd28f0aabb48aacb6869478bb26c3c8eebf98834b0c98b25229d176246d254c990938eb0c2aec2bb0693a9539d88f2a66924d56c983810712911569da1f499e8d72fb4f08f6497fa715d18775a7cee62b1)
(k 8 14 0x53c3a9e45255602caacab495888f9e5aabb0a69fc8faed4a20ee958b0c1d54613d8fb548f5d826cb6632a64f636755882a9bc518e675107ae8e6bb26641ce65b55b24131559629102fd0e839a522c38c88f9a41d4b22adb5714c48fe641a7222acfa989555b455f2a465abb6e4531d891fcc9245b43eadb918f88398da4b088da7f1f8c87749e62916481647d5891f15658afcc348d245595746eaa2cf498f87b16e18cf2773e84ecab8fd2522c9a8a745d8b6de438ef399075558559cd6249648c94c8991711cdc62ee2628cbb83b24f22c4ca907b68bb20eab399190abb39a56db2b253b2d))))))
(br 140
(br 59
(k 7 13 0x2368a8c35aa64e916ab6b648f8cd365924c9d271062cb4f21253a28aa36c8ad1865f98a3162a66a645bba4c21b2c923ce36123e5b91513b8a93b4eec5924ec8db34a28c32de36b54c8c3176ed13aa2b25b3311862fa53ec28aa74478755f56122a494ea8d92911c6324692d6ba167abc7464b8e5a654916c851b242dd8a64a744ed8625ac34cad42edce2b59247cb561b668b01)
(br 108
(k 8 13 0x2b47191eb11222457e66976ab08f588bb33556e716230ccd55a5c0c70f2ed620e758523633cc33aed563cc98ac4ab0439ceb13068a162ab98aec1369080d150223d0f5884795a18c47a1e1eb15f843887aba3c1ce3050f4958d15761e680ad4266e717473d8cad48afc1d8c614399907459f858d165abb33556610e7a290f2ec9d9335dd15624fc58d1420d1ebf56880843a3d62bb335568d03268b014594f50ce31c7614067e3343a840dd6764689155afc2ad7ebb738c323e5842060345b3cb52ea3)
(br 73
(k 8 15 0x8a8c34e96ab119a469014c546c90ab6696ae9157b9a0e1ce264793352d361c6876191338d6e2d20e62b23e5a612366acf54ec10b12dd8266858b04cdb48b133441562c1468b5354cd236a5847a26993cca7c168a47ca5de65ac1308b519b6919a6105bd845bc6d32749e41cc8f1aa39a6d762369b0792da96e35b880a3d5b3cc8dcf54ec1b3843ad45aaec66aaca319a23d692373d60a9ef64f1ce192838f8b3cce0e19a6139d07559075198c559464d94e16ee341ca716b6914f459d866aac51956e713a2ad6b0729e3e324588c951d14b5334b0871add1a9e91db4b06ae40569574b5334d2332ae99ac916a990ea80979404bce54c2186ad46b07723042ed1d60da44c96235489d1439d85826106f17ca74ca8e5b3f15628cd630e0e28e26192ab718c53a49e91b5bb054e8b)
(br 115
(k 7 12 0x2749127a46881031a7f694f50e9d5d9135b822d0ef30a29cde622c6b5b839a468b4fd0e610b78d89d0a3756acf54ec128a274c19e84dadcad468cd274336e20ce644d9765b9244e9769151b2443d4e22d6e5d922177694e9673162a2ba9d454d25a44ccc9b389162c540c345177699da9ac1a489d10fa29865ab1)
(k 8 13 0x2c4e31c73d16e8d2d4cd071c750f5891d43d4e2fce31e71b5a99b69149588bf568b75393f1e65dda56a66d148d94f2e3073185fa3cbbb38bf1e48f45c54b7ad26683cd6b6927aa1d76362b4a76e48d9c6b59f847976870c246ab458a9c4c96218281156992c4c2b50c6cda2c7c809016083aadc388a76086a990ea205453548e5aac6d210e569aa35451136815bb04a2860d15618e8ab66a64515762cf45878a2dad572af618eac4c32d0916693f2ec99336d22ec2ecad58984cd176b5a29071e4628a2a36b161a3cb193aa2aee2a10f58e36ae91b23699b4ad4cd0c2669694ed163e2c56904cd145dda562b51434798a4c99315a4858da44e91d32aad588b119b614c9865a69)))))
(br 128
(br 150
(k 8 13 0x51b24b38e0d9e3ed9156306ad2498230461982732b6938a3498eeb54c92f4fc2ce995ac7c56ed7276cde4528bcad447d86d94c83bd9c7359593512e222c30571ca8992aeeaded9ce60b22495a812c4978872acb7b38d9939463ba656b490ad619826c85d6f32728a1e54aa313b9394673648c11cc306c331956b5a4b8c9d8b78993b8e852cbd133096b6442eca74ecabb396b9f9cc18679305322ec6d30592177450abb3a95b36593824d86790a53cb249914ad951d84349ce3cd3b2ace61e69d9e4c1b28c1182734c8ab156bb1135da95b21336156ea2304c18c4ef6ce73060dd64e8ead69353)
(br 108
(k 8 12 0xa5274e32aa2ec528a364df68a27ec9988a599c4c5293a5567e5d4a1e64559325e54a133795c4c214ac32ecee2b2a52ad1b730c33242ece6a53b8c9102a551864ab4a7de55146df68b1f0a32951e718a321e61a977a2b4ab3682ab24454e8b59824ed4ce327e4e88148d86ba2ac488bb30d4b6114ae31929995d2d53353a89612a22af325270b732b7055f44c94a619675f5e7a31562649db98abd38b0e9c60d3e0a371866b05ddcec2abcee8b27)
(k 8 12 0x749339924438d534c9e4176c9738e34f55349b041c6b0b253a2b29d306762769d565ce14ba9b9e261929d2ab3f5f63f5d14e8f88f23ae34988f7383cafc47d5623c1e502ad3bb0c61b0522305593b4a9861926923ca043b91d71893a9a656a204931867912747d0349057188bb177574082bd5d754c47d3c91347d2673b253b511d2a48612363e16349162c97388d14e4fcd64dc745dc4c59e3ae315a16d4e8f4994917e20e56926928129239c933a460d26a6b123e304c3498c33ba656a1a41cf272fb1f4085954d2758d24898772aea38f89d9dcb0a76e793b253b45)))
(br 116
(k 8 11 0x619dc46d26c12462ad23a18bb2c626d915650cbb6b94e2ad1e4c46297393898b26a749348bb11ec30a399d2711f535dac5b215cbb176b0891a3e9ec32261af4944d02b73b8d71af470b654d574f1ae59d5bab9731af23a7d24628a895479648b11dc8b61c1c588815bc4d27152623a8abb48336d293609490c948e92690c9a49dca4a260de55ac60e938a862d843494944d26b11131a489a06c2cd1622c6763144387323e76b149b068b1d)
(k 8 16 0x91a8c14544f241d2228a516a33b60c74489694f562a889eac551569514cc54546a68f923176091b9946bf083b0aeea3138296111eb150d498ab64a494948949a28525269d58853e469da4c3cb9d8213279314bb35c8f15635d1e6916fa79dc2b4d253d4554cef490f22aca2ab5ae898bad4479a7a4c14546de69b5b975519532e3450835fc6d5ae704cafcbb5691b2656a1e48b175388eb7d519591067515a488a338b2493ad23191e9955b6424d321856912264b9c5d94f4794f3b3491b54ca9ad2692a6e72d293a491b23d8730c46eea4cda52711b5f977536cac62a27655b3450d4624d5a4c89355c542d5755467616eb5292a77383353d5954e4f56b691361ce8fcaa775149b048f94347e925a4a4c54d228f15132b549ac63b31)))))))))))))

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, true), (132, false), (104, false), (139, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2.result
