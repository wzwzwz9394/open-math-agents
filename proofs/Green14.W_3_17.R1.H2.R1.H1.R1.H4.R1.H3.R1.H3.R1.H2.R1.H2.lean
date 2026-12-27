-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.lean (via LTS Wiki)
import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificate has 108446 leaves before up to 9 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 202 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
-- Each lane has 279 usable bits and 281 padding bits. For red triples
-- it suffices to mask once after gathering all differences. To use
-- an unmasked shift we check the padding on the source, including
-- the previous lane when a left shift crosses a lane boundary.
lemma right_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma left_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let near := Nat.shiftRight r d
  let far := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land near far)
                   (Nat.shiftLeft (Nat.land r far) d))
          (Nat.shiftLeft (Nat.land r near) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rw [show Nat.add d d = 2 * d from (two_mul d).symm] at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := right_bit hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := right_bit hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := left_bit hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := right_bit hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := left_bit hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := right_bit hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
def forceBlue17 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def twoBlue17At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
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
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
/-- Keep the higher-priority candidates in each lane that has any.
Else retain the other candidates in that lane. The outer intersection
makes the subset property independent of how the priorities are computed. -/
private def favor (g M pool priority : Nat) : Nat :=
  let flags := Nat.land (diffuse 9 (Nat.land pool priority)) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft flags 279) flags
  Nat.land pool (Nat.lor priority (Nat.xor M full))

/-- Prefer the central interval [85,194) when breaking ties. -/
private def band (g : Nat) : Nat := tiles g 0x3ffffffffffffffffffffffffffe000000000000000000000

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x43a1a0c8a0221415892881a0f81848221083bddf6fd8307c1cff820502e21828603225810802cef84069f2fe7c06e0027783e838f57288c50291d079f826153cdce22768b5d23219b74582b17baddcf17a0b9ece3793b048e118ba88a376db8872411c0d47a3f4e2799eda18249be5869b9876556411068e86610da278252e9c8516c1017c3c6a990903625a31ac4d2731898dc2d13d7e5d65218be5e2b3808c476f220d4d73a350c0a460a95925344925b2a15a19570b01f310d2cd4d940f2622e2f5a0724cad96e762130972ae6915d40c7569a180b33d148b27b629f586a9559c4f88f589b90e9f38150cc973616cc6ac67185788b65a8cdaaf3fac94eb5531d4cebb

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 120 i then Nat.add i (Nat.mul 8 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 120 (indexOf a) then 12 else 8)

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x20200500000000000000000000000000000000, 0x59440a00000000000000000000000000000000) :=
  (br 162
(br 105
(br 139
(br 87
(br 112
(k 8 10 0x4dba8249b512f56415aa85d82090111abb2b1a256cf2fd0136625744ad9e8a17fa240b2884202cf7a760a80433c5806f40b04a2916e300c88cb0f72ad1233b2d4cec1f2993a9b598f38c59092f7513509e217b72dc7cda20023e67e3385de84f9090a8a909010136e165fa06dbace7797f82e16858127f6e8a0605ca91503ff8f93599d02f2609c89bc040f50557e4084035226f95657c4ffc0fb5981f6b3cb13510e9176fb07c3ba12997980d26c0476be3780e05642fd0025fae93ff0516f01146accf3b3f9a9094b)
(k 7 12 0x7ec070fd25809ef030fe52a4a8e8a20b6542c94d41443e890dbfaf791a45b3156cb4bcf144029dbd0075317b9fc8a62f70114c5ef1205c1cdb3b0e4e942893f11c0192de8750bcaa28588b95034c98b252ac4a2d54f2f8d444b14d44542f7164a92ca38a9b5512fd0a24a0fd14ca95f3f907cc252db5872283f9cb4b09353b))
(br 112
(k 8 12 0x3141842c94c1c5182b3771e07e66678ac2c943d2ab44bd8dc502a168fb36cd7a74b452a5776766081ea952304709330f45f223d7dd52114ee6e542c944a8bf51d7a16a8dd9a85f233c9c07ac689f0c104fcc9cbcf14073c3548bcdbc26844f7696004dbe8b984c06edf642647950121301059a28ece1a1a28f7a345cc8e8a7e2cd7b764b270b33a3f38c2c2171a0867b702cbf48a0bcd7dc2f3d14b09a103)
(br 97
(k 7 11 0x31b10b89f86a2440c2ffcc8be4061617c80cfdc47cc19e4acb3b3506c4211e163301f0b0434379868848f411157a0ea6e32a2ec1c6a0328c06dd31576039545314060580e6453bb3b27)
(br 77
(k 7 10 0x33868174104d0a34ec5b8180d87d819f80e351d82db703950663e23b8d7108a20ded18820e05821c8af68f163403e286a1c46c1c7e4210da0853dd2f48e1ee019089960d180c6c04fc00e182fd18d85807eecd18470fb2d032f4c391259462d031a81c0901330d69)
(k 8 14 0xb3b0063e619c1cec34070181b07369d9f8771a7a2c876d70b0ecfc0733c53073b9535c873b8d71025070b5d80c9c22a1c1c6a02cce6a7602f73301a5b4806c53d1d9860766f751330f500c04038d8ec2c7ccc307a8154e81a38ee038d8ec2e5434008ee641a8ee64cd8a1ddd8021d8587677530048e42238ce1603e7af6e99011b033f002548bcda7140efb45f173510bde443d1d8d85c687a3b00b929d849040b0d35a12b)))))
(br 135
(br 169
(br 171
(k 6 8 0x18146ca101c0633c6cefaf04eb0ec02422a77e840f7014993beb1b2b00a42028db08990500b6a937ff0e40f30fb9da13931b0702693c107cc0c93390153)
(br 187
(k 6 10 0x60e2853d909819961ea03e6de12ddaae6f231f130493570ffa0f7b549b7e2836162de37260fe704b125b7da87aa7807e92f1406bfe098da27a9e4f1469031f339)
(k 8 12 0x5306c2654352566ce429803d19b1f70a73625495399b1f70b15c1d07a9a92a299c8a69f207864627946359516a9e06ed5232b321bcae9e1309ebea6fa441b933f92cca803e8b48bc8f2ba78c25305c51f3284a13781fec331cad3af40518c9e0e50a7b877da360484c09098ae3e61a1a8a74f2a1799f4e35a10e33bb125a7da8ed4f50c887aa180a03d77c0f504c14359cdf1be3a050d07605df1bd5d4e540b314b599024361eb96036dfa05efdaf688f6d0e30f53b1663ed5bd3c5f9bcbcc533166c2c8f1d3951)))
(br 181
(br 103
(k 7 10 0x5abf861a18d9c99951f7344d103cc93c31f30d18e5fa870c30d87a75d0111e8b0da54bac605b1f7a3448e9cd14c8d8694f422e077328e0bc384753bd21e9c68e080f980f5969a2992b1b3f)
(k 8 12 0x15d0ca207a817d1538f98e3321a538ee8401288774eba0046c1705cde03620043f41f3a30bf362993b514f0047ebb1183f770f51442fd010c40d009ad38592fca89dae898170ec6cfc3883a8c6a06c6b32772a0d545622c4fcbf1bf0d44ed742cd7dd44ef0f51bd2a46518eec4144ee543b3f994f1d00db12f14d1e9e0023e65e0baa43e0bf4051d3c3f40fc43e6362fd58a7d1845a7a845c01438f8de992a5325fa8e4ade9a8164f02e5427cb91d0c23b997a1f23e69322fb7eaa46c97573f0de3e6b10104f873f109b874f9906c97bd1f312ac14fb1173b25))
(br 187
(br 178
(k 7 12 0x2ec99fc842b61e92f1c392047cda432f9439c70f30e42e0e42cffd7c458872b15f0b879bff87226ce42e041ca58776202fb5963e7264a058a7310f30bea3e60f50e42e4c519b07dda0843786cb76c9ab8f88b72f158b60b5d1306aba28a78933f391d)
(k 8 12 0x32c396f2f02c2b8da3dbd3cd23e2439dad2258e449ab8de58ba23cbce5bc9431b38161db7ae85e17bb9c8982f1aae86fb128a784a723a09964570bc0a4b1a0184c03098f986115b882fc787e97929cad80657378df1851d7c53609b18df2b3081ee5ee6fa9b7da8475f14d826c6638a6560a6c6261f1676f5f1849e390ebc100d4c6c03613f1964a2d8e41b4f1f15707c258d01eb6203d6c47c53c25396f9321))
(k 7 10 0x3f1c80e9ca88a27e4207544161a07a98c1286858076303a0e720e7141ea1aa21a4c242073f0990d3105d8c2d31c211d349580ec27e07021a4de071a435447e01c1aa201f04fc7406c840b6dc15a2d21d3f0318cae0d884bb0d3f2559))))
(br 143
(br 121
(br 102
(k 7 10 0x1f15ae8615c623ee4a07dd4c36410380e31215106c820c255931b071540607204c484fc530b792ee29ee8b61ee0199ae9d71b0c5625e985d4615f06253b703f6c6d4d75521011a41b10b4c10afb74361efca5888aa6588c56cb4009292675d75515)
(br 75
(k 7 11 0x420d08604827e20437afac8ea880341ebc5dc4980d0747773f305b4ae3264ab37a230ca2c25b5d1508455dd184a65f1d407f837757cff5fdcdb1688e1b6133c5abe53e30d217eaaa785fd5f7154bf5dc94df3085fd6fd6f9bd7d442ab95dc155d1325515d19b01)
(k 8 13 0x2b8aa7713838d4c7310ab3225a305f7990fc624aee0aa6744039f9442a279a3c0fd1a81f8405759c15665dda22885574209442b322e929f9cd88243074baa23859ed951cc97404d12e8a9b212974d4289042a019912d19f98012500ddcc5d106a02bacea64c894011884b4603773640a97de668c3f03d1004a228a184ac52a9f8e80e511de063515374934d9880c6a02bac21f8060aaeafc97fc00d4c62feee3288f98551500c6bc607e83b462981bfb81da31aa8cc81a188081a5b770e845355d252d)))
(br 109
(br 187
(k 7 12 0x16edcb5821f1259dc5604296560aedc075bb2cbfe965e07e92d3f14692a9bc553496efc4676097c86a033f0b6ee34954035b2f1848f0b4f312503f42f31d0b40fd712b03f4215f30bcd7e42b3acb7b407274f991841e69b0552b3087e9081fac53242c270ff0717cdda1a0380f6201d559c1f32fcaf4254d8ad6edc1aa9e5979bacfa75d)
(k 8 12 0x45a3c2c1a4c4fca242063323f618e280c18a6d4410af9f9286805e2a19d68b109f89b250aa5e69c5510700e83e2a88310b2559047513108e2985874d42985988684fd0376d1c17e2aac1b3254c342c0a68732250b38c4a7e278a88e838fb87e03eebee5e60b01c76640b0e91a089b1799f998a9947e8fcd1c0798380cc512a666c2c12f7c1b815103cf0c03184b6628e06b0c1b30a886a0fd0b9b5d15))
(k 7 10 0x162f8840e7e26c56622f89f82f89f9583ff3f2f05a6aba4a35d446ba39f8560b724943cd263a02136460117e281f71f85f44ed01030a6c33f0b996ed5105fd993f1bdf5c0475040075c9425e28022d252f0d74717c526024a562095e29320819460395d115)))
(br 159
(br 103
(br 163
(k 7 12 0x1324511424c1e602c345d90244c9b0b63e452bed0d10e3e4cac43d1dc3a3a9c1f539bb4811da3a29f8455316c8a5a4e14d3e40dc3006808bb0e1d84a7238ff211d3e42e168acc3870e3eb6c70ec5fa2989c5fa8e4b995d)
(br 187
(k 8 15 0x9c78b8385b29e4a3c1ee1d8843b10afc8fa90e694c9320f5457303dc23c3ced52207fc9b7b94c0ff9bed12d32261684234af8ec891812f64c590f3730b4a607f88a91812bed1f30d0be1a059023991c26bf62038e6135f99670565f91f57688ae63e67e6088aa64ccd938c30d02e6185c361d840f3498a6730bf1e1b0e160982d5f309fc83e1714ebe9b0d875b0af1c049ecc9ca1ec37744cb0e4cf64217e82b930798f99362b0f509455d)
(k 8 14 0x11eb216186058c5c2ca4c228bc0a9a2cfc618fb8b26b8acc3027e42319656c618757f730ceb369f23b4be5a2f9598434cbba8135f11533bb862e4588a0b2b308b50b22a99fc08691bdd6c9107ab5c2c5c6914c2cfd6402c095c5b7504c5ba510a870c40c5902a6a10b1f70d00d2d0298696cb5fdc7a9f2460b61ea0b0d508fb88b29b183b16a99840b2395c0902ab068995d3b5f3f09)))
(br 91
(br 181
(k 7 12 0x18c0400b699a17636a06301994f2e8f863012ea883b4f4c83f78227974551c2882d9c0b49ab8a22a6f0a2172a02e54ac108025fa3e0ad89453ca91bd4401b15d7b14427470a21628808b13f139565b1dcaa3978161b59a153b470a2a623c780a783e126025fa8e11c56a42facd93c49ba9515d3d)
(br 163
(k 7 12 0x1843fd3c0524c7cc052705d3c5d09e872e26c3fc1e603636a0ffb43b64d0c975753a914c0261ace169391e9f2e8602ba86f2aa679427cce4847a7974bf71c047c75138c29e4da043464cda9a8837a8912b2535d09f6c9532708477614f0d3d6264057cc2533f47)
(k 8 13 0x3f108a2430d02ca2086a21a5fa0681a5f22e18d9c4f0860b072d851050d67c99937c08de0596c1a2eb21bc420d2d8f8b60dbd0633a8fd86a8bd85b3b224b7d6d50e6473d16cc22e6f8f042de1f1bcb675a3cb6cec63f138429e32cbf42ec14c86f28271f93c84990bebe248bffa4cf4371c2645c2cd247b78276f2117aba1693ad8a60997e85d823ff83ebd933d24c2713990dc901)))
(br 99
(k 8 12 0x4c50fb82694008259c7ed7dc4753bfb83f6008bcd81a18484338b57cc21b02319bc042d095113095777f51740a2b9bd7dd9dae2d92a1a5af614f3c3f299b60f72986bfa87e6190c34dd0851e9e3f0f4a21abe0853c2f91386cd82f010fc8a2270d14efee9b1e92a5f151c553670fc9fae0f828c7808518fc54f1f812610a21fe021f926caf13d254baa38aa624f0c3096c7c8afee49a54f536510d2d15)
(k 7 12 0xf981eb2a86254ba12a2012216f3952b9fbd80f54ca18fc8117e41ea12a2263d84c53b7c8bc8a1ea0164cf614cbf02090ec57261ea3e604e3c47a3b314acfc02545ec04e5a644d7416828ce264e238a63782575442f30bcdd5020ed4e4c5347459515))))
(br 163
(br 103
(br 87
(k 7 12 0xb7539689dc329c2c4b53b09fc8049ea5e389732158578e09e646c0dba8011f2f305f8f1f056be0fcd86e184f10798f982b04e6d3c42b36cbe189d8f17595b1d41f27c85c043d94c043d3fa91ed56a7c36118e750b65a3b0fd1f30d4c0b8d8d35aaf94cc3861a1202716a3af9840ba386e6c34d70db2e5a1d95ac84f11b0f6a54e3b530b87)
(k 8 13 0x3b4383b470ec6e64c511ced1430d17642d114afb4262648bae6fd472648a0146c8bb230c34da85968dfad72bed36ceea315898f9932451868a015bf45f237b21143e168dc98362e4edaf68d29906c2c4c539dc5a2d82f7c0f716b7eaff8dfa17c2c5fc3df231a48a2fe1964b52f85eba3b38683aa4c146c158ee651d4eb104da206c5ca60a2651ceb1b2b872dc0ff0d9685a3ea004765ae6003862f32ded035563b1af6e9906cb43ec0d0b4ee551d14fcef0ec4709afa6d9c459d0da074721c4c35ed2d27))
(br 95
(k 8 13 0x9b5488e3f61085b1dafc7e182647e9ac52e55591552eb18d32c8f4de38568a19f2c67c722a789a25d184be9b0bb10ae864726e54ba2fe18be9b0b0900a3b1b5892e5c34550db161d8d9698ea36b8554f30d43dd46ce0ec6cb57c3b4c954239d81514ac1b028af8611f8c5fc30488e3752c27e688141792a54267e609a54179284d2a7e7360996938f6050143b028585e3ba9c7e584fe403a38bea230c271fb051d8dcc8f6aa128338293e28cf3b954512c7ba307e67a33bc9c140d2892d4e6a06d1213b6d9b3c2d353bcb53)
(br 167
(k 7 11 0x14e4db5cb12dc9138510ff09c5880904b62cb52d6c4df408025ae9cda8c79ae62904b4a36baf894662904b4ff46d3c8b1c62f1e430b68f17ed015ae08e0b3e65887f9be09512d5f34c7169eb836512d9b26ca58b12e5ae113e8c6c05d0236df6436f81fb1b9b8f610d0b52d46cb41c7b3493e8c0d209a8262511f23ee3f995196dd53b38dea3f92dc5052349e95d753)
(k 7 10 0x5713e8c27cb8973f2785b1a0b538a0f8a541ea1303d6c42787a827a58d47c65c95053f909f4669a5c67519a25aa60b8b860d87ed524b09d4e3094f2c0d2d969a85363b08612666e3c9be1186de54b0a9b3986510b83628b796f8413972d055d))))
(br 167
(br 103
(br 171
(k 7 10 0x15a743ccb3124e94ebf1624c9ddf012c8d80217c43ccde64f1591ce054c2d3085ae65e9162c164b7ac01611b01e6025e91c36b21157b92eb1dc0a9839162f8ed4c0bc5876360762c0d008daf81a2700477d6a65a3356aa66e8ee2c73a13ac5fcd1b2b09)
(br 178
(k 8 12 0x92c881c30485fbd22cd91a7c85f2012be532d37d853a14c68af88db3a566c8c28437c23984d4d9d2a06f0cb23e7ae3ee2c9bf407ab397c8df0f43d56469cd84ae804af81336ce2543e649efc0826824d8496a748c17f0e04821eaceb8b89d354761bd905cb25315a77b4263e66f9bf45f2114d2be29309eb85a97d7c41b9b7326c248f17d36372646ce0261e6930b4257c1b30912be1657c54f7c0bf69be0dc9f3ce8bd224777fedfe0b8243f453cd9b5d01)
(k 6 12 0x208b8123ee3a5d4126f824042f63c43c783867158b41e2c1eb7e848b8530be3be6fd170726c2405657404ae97fc3b990be4ba4a0d49f200a98485a0e464e0b81f7230825a2b1709a1)))
(br 181
(k 6 9 0x1a4f0054cb417ba789b2d0d1f802a6bee0e34e3cbe06d3cb44f2f704f2fd17ca547ecaea7460357c5ee2d35)
(k 8 13 0x35028684ac5070994a968283f298e916530d86838fb82ba6c614de983f6a746184a69b1fb384734da98fb828680d1fc98ea3f1fb077b05ff728b12d17be4a7866b08d9f9c65e86cbfe22af724945ee489a9839c6731273a6124e6c1fe9864d7d3d41d15dec9913b111ece47b0a748947cde99261d0f88c99913170742f92bbd8515ee4a9c4d4c340405c140da1a849e28d8955bdcb403fc36860d8b868a31b4f6103676b35453ce3a12f712a3ee13c4c041fb6f95f140d86a849e1eb3601f7428da85d0245a1b4817a70051ea2265a83f65fd17e35341)))
(br 181
(k 6 10 0x635484a3d1daf9428b0bcc6ca105e2c3b31c5e0237d637daa41b2f3138ea2feb532d05e61fb45c107b52318fdb0932bd5881f37b1ec38023b177940df58011b6fd2d452b)
(br 169
(k 6 10 0x348a68a14c146c1d14edd613354c142d1585305675f91f5074d24512786591bed114051ba102b059913)
(k 8 13 0x368e1f7069535f2677604b108e1be15894e64045f2980f317d64d7c0429ee8895f55f81c309cdd0d97c76402876047b1380b98956ee1853990103ff29ccca895bb02ba0a60332263f60d836d21d59264a929899e107476a726f615b040d690eac8d2451853c4d74e873992b30f088b7695986c44534932ffea9115cd4e041f5122631f5450ad8234a987989d2ff093b62c103cc711daf64d4c6cc317d1ca37094c6d84048410bd8ed622f485a407feeb54472161056613bc76a70207f94c05142f35485d633a8fd87dc49d881e629c9cc96a93a9011a36e1d591b07)))))))))
(br 140
(br 127
(br 110
(br 179
(k 7 10 0x10c165a849540d6110c0720aa81ac22781fb25272e8488215aa85ee2b0901c1ac39fe5fa309560e11a083a0b3086afa8c24c87427554102cc21b5e0598455558041c07f94c2c53bf4105a166eb0868ba0e6020d7b255d8b320d196641494b0967)
(k 8 13 0x18c9e2f9382509a1004375b0461d1741124242d0d01a462aae8a882069caa1414319c564c968485ab60370c8601186ba2ac21050c41c30085554bf47c05d8d6c12126c6b62b868496709034ed5738c0d4f715fb6842b634143024b619e34baaa2081ab62659c243dc0267cc7c574f7610820d632355ed40419d0e34614f19c5a610d024aa33b0a98aa58550105c02823085a161b221563cc21b9b42d30802aa1fe00c7838532dc992de12302cc3461a184a7460bce65ae561aeaa614b0b21776925a8ed29cdb8dbfcc30bf48aac6468276834da30cc6012b615b39))
(br 112
(k 8 13 0x1197bf78abc133889d32ac3df1db7643ea489ea24db05b4453971caa3f6623f4dca04d0bbf3c032a845670508209e510c9204a8ec9570401f2bbc2bc343dc07ba3c374f64ab8f6e5999ae33046c51069b5128fd3d9024e1678d81645d3e50145b0d9181fe1b27ef13aba339180ff47b3e0aa839b246b74aace09e96465892e373c77b19de1f0d27e3b08450731c092db7c87b80717b83ff6e365302473b6ade9882092d87bec91ac204d08268f97f99c3125db966db07552b)
(br 117
(k 7 11 0x43b2fa5d0744c2182f64992d32d8634610fa8db705afa8de330a081f6119c0b2287feb1af2c47cb6dc3467308365a0fba3681fb30d0cf3692f28b56c07f86fbc5a0e4e1f5b3a60087d0f31d2d3094242086af1a27061df2b98b1ad8a63b57ec3dcc23e968996310e376443a1412b)
(br 109
(k 7 11 0xa20e46dd2a938162cd2f2cab4632f043041cb77416839384c84b98c20901024c41b699321d2d375841cad3cdd0ce9633b6edcdb07550b6094b38dda4ce98b61ee612a808165b02cb7a607eb09541cac0b0c20207cb31415b355a349)
(k 8 13 0x96039185163955084bdb0436e6cb0e3842145cc1e8ce415f5ce428f2ae8d90d154e4bb463bc3542460252c3a28474ac01fbc6c4ca0a18994b09c103482209442a4bcc8d9c2a31d10443070b234fab01b0913dde1a2fc82501189f881a2d5d508fd988f2d50b34ed3963f4f3ce5508b42d2a9f61c07bf28b4aaa1b36d0629e1885a068a5633ced4d233b49f2890dcf144f2ed828bca16f351222851c14ff0ff2ad824eb04ff46fbc3e967829e5a144748723129242345550727)))))
(br 123
(br 163
(k 8 13 0x2039b4bcc3f303746ec07368587a049a955742a86a55595d1f6349e13c1a1604df40d4707aac9fbeb8aa1d834d4cf5185507273f30ab6e6d0bc4e07faa839120d35675f08eba4f91c0c89478551f1541c6d648f0d876d30fc3eaadb873a138e36e519559e2adb8f99e2a81e6e36fc61cd5459b9b894676da388ecaa1547c3cc39aa8ed9cd54c259a81a537707c7e532f02d3c0192cbc553d21ca24b355d6101261530fd5b40ed9cfd5ce36071bc7a098a6de3dcf16f70aa9615656ec95031f71c47604b087e84f0047ca6c20fb891a5d55212b)
(br 169
(k 8 13 0x19655a313006fa3907c7d0e78edcdb1ae23691e1b07271da1ee8f299a87683938011db6802c2058c2720e26ee0c1391f135061776e838d44d3c0700dc45dca8a1309c8f880cd416c36720e4eb5c1ca5872b11f1b303e2724e87c6c63cc044cac592740103959c92a03d4e4163e24601f14c507a9ce091e16ce4160e01130dc37979a88af8601c7ecb216c50171e1b82c1e56ec010bdc2c0cbc114040c8d2c52d76b201ea4613b108a478a24f16ec30e39140f0c11ca8810bf19640cd7130b05)
(br 181
(k 8 13 0x3bc305966ecbc28dd976966a1a92c9c5d9a8964e19eed55ec228b87b1e9da88e96322808c606cecfcef0c7d23d5501a911ccd2986c3b4706c7ec3ba93fbb2ed520f575447b1e867b14b015908fd22a9c4766e14d55ec2c943b03ecd0bb18081fb18ced744f0a2c6ba025e606e0362076ffefe1be04c602bab25891e19cacec02bb863d9d2fe3d8dc7c42c4cc3009a27f1fd86c72a0025fac660879f484e5d1bed8c1423f67f65726138bac602960ff86a5ee617b03)
(br 187
(k 8 11 0x6c3d85e9836760f83f128f05c6d84672f8ac61158d93b1eaa0d44e3e23096472489ec2c94993092216262442c8a71b0818681f5c634563e203055673f700e4ebe3897b8e22b8dd54ac2a9cb092912b501c632b1b154612b1f1c89ad85617f28c71b2d91a2b6f3b1631a03710bf6230d539a9ea28f847bb11f0fd4a31f536107aba390186d929cbd8633906f6f58107e742f107ec376e1f635d135521)
(k 8 12 0xac500a1b762547e7262be8803caa8a38dce4750c20ec606e181a16309221a073f0aa5b4b592441a5b345fe7c0c5930c5530a88a2c32cd98fd85530e18aa61518118ca2c33b01b812ca888630e985155813912302160e038b28661cc8a3c361244b2161a318733e4e82c6eb2b62615604553b04e36610e44e1606d9c4e138e5dc391fe8aa8384ec495c9d6c02c4e8c3082ee96687273846153350d7b)))))
(br 143
(k 8 11 0x949d0300f040092810764052c0cac018380311a680fba82018a9383a08d352a008ea084625928ab886a16c1d9c0d095642341c108f0df78393836a27656c3a147144aaa560741c072650704411085a61072b01a4135264410b274741c8d3c0b3089b9d1b6772b8930ad8ee1a80474344c976230f59b2663c0282e22635d2cb70cfa2c2aa698a66a3787f177611304c61150a2e60e30adc85568c572650435368a8be154966c552d07277b)
(br 155
(br 121
(k 7 10 0xe4e37414090685a5507275901404bb6a40d470d9385835154fc1b4619f7414d9c34d416ec186571c06cc32a5fb46012966a1683938184f152d54219edd54550068d84840280edc5182b08682a93c4f538abb0fc4e063b6a401854351c3f1b0b0723)
(br 109
(k 8 11 0x1af62378dc1506a1b5c2c1858c1c420091c16126218ab101c300e1a151bc042c612d802426246144120c4254df5420241c9c3b03ab20b070286dd86361284617d211d27ee25dbee3e40b310912e16598d56eb69943868180c5858c1c5137f0c84c3058680e2d93a366f2116c161ab21bd44289a8ef0c540f300d32c63703b308f90b784e5599cacf404351881fa2f7069e80e310c2552b012f2cc668583ecd0fd2b3b095d)
(k 8 11 0x8439d08484e7d0d710591f49613760495602ba3a0344f76165878a026a4b2c3955d1504e0204ae83f77607c04c46be38ce0396939741dc1592531c36024fc1f5d872845580825752cef1db6a4f70ac6e1c711845d092b1f7d033d02c21311bc7aba0682c2d14c1ac2ba144be56217b8b5740d5781c273eabddac8e83f1858c1c63210bdc7e632dcc38630858683f1d1098e0b2c474342558add6d6431f48f47d1d010305)))
(br 159
(k 8 13 0x159382b2723150c2421858d6c6f13e0e861856d8c04141384e5f611dff4ea0fecac4e5d93950025f6005becea21aec8b278a462a2d8da972e8da8e2a6b889271fa18081fa2f6384929e8094302544271500447a250cc21645dbe160e2891c4337808a88927224c2c6b62784731a787e89e3ee3051cbc16124a308c60b002c6c20e219846d28b78a807635b23131c430908c22a2258d6c63258489801611841c30b1ad82801d7056ecf431838843d010f4243d154503)
(br 163
(k 8 12 0xcb2a89c0d66c7fd32e22680e352733c3b6d30e383f2fb0d6558a567a2accb130b3539555a37b03b95710bc343b3f0560e4e8a5d8a6160ac0e9a352f06a4b8385a79462ed595407277b09a0fc8becbcec4434e93ad7c325d1e238387e8d01a9c509b2626afb80d29c987a91e262c9cbdd89d012581a5b350b4aa61075d3d1c47a038ac9d148c13bd8e2c7159e87e1593a28e22b0568a4e25dc44e01c6a9a5a2295ef8b985306b89ec06cfcacf41e9fa2ec87a1d8f67e1e9143654184acf5f445274709d872752dec9d0019d6d30e38c2567aba3e86c890aedd6c2b13cc9542ddc5f4ba27871303)
(br 167
(k 8 10 0x2784f176fc08386f31d0165d36038d4954b828fb868a302868ae811541b271fb077b192e90e9bc4c2b838ae1af6021388121ca94253dd2d47f3c60a0689d14036d5f40d10d4d4406f293621a6c2e0f923626820368209713a52e3e86d040d91131646bac91216dbc0868d759174463f8107102466c82e76acbeeba082827b10351c27274fc6dec11804123a9109d04277b4503)
(k 7 10 0xad045d8798e8023185752823618c0454eca0b08560d038c20d1841e04076a75c219d0107d3fb2b093d0146104a380a36068e63e01d54c209a909c6e1dec0ecac2d0d0ac1e041d488f4217b010158d81c9c74f63d0900a2e0043dc009fb8f85ced0f31b4145))))))))
(br 161
(br 139
(br 113
(k 8 13 0x608038fae31f5c0eebac97c81d7f12ff8778e2a57fc21068ff1c043b238dc3a2043b8e02b3621d87f31e07f8f02021ae3aa201d17269f431f8214f138fc06a40fc050c4fe09fc914bcf1446d48c51d124949911e9e4d256f581228c98d1f93c2b0dd70b08a0eebe38a14502c3f01d72b033341d3513c4d9b1a87e068f8b074842890e342b22c365a9e0e558bc73039592a211d0d33)
(br 109
(k 8 12 0x5926c6c61a11451aa127c7881032043aab73284ab599b09d424f8f8b1863e247ce8748405c69024e4e83c8f0b4f0860bce8eaad641c9d06f625d5935f0c2b30c2f461e4580e3623a6c9d178f0b30d02d70dc7c4171621eb20d85ce81868065d1bc071a271ffc1e69b0d27932c10bdcbe9307987ff3606609249b03d78f10bdc0b079aebbca07e48bcc2b0be4ba3e215eb81c0864e0d8a1824f06c564490b3045e495d264921e2385c2ec78847c4d1387e0d591b039d01)
(br 123
(k 8 12 0x4507f562714576a437288782fb372186a7e6613c4f161da3c342c2b0cc1e5d352c42b4ee28019d5d274b09e006a4bf1427d58253f330c3d5a26a660053e2fbab0342f354cf9ba026abb820cc169a059741e4e1342c04b1656760d330057441174043cd46b8fe42c6640b65ae2a8ffcd5740ffd74d43eae34e908a9d0d38e87445d68c687dd106cfd1ae205cbdc7e68c689fd1a102c8b0bdc345c02ba6a274046138c0239e197b82f3a1a6e8669d1b3f1c666a94ed0978964511d3e019d2703)
(br 125
(k 7 10 0x1e0ac342cba0aaba6a079872a08654fdc42e886c3b19501c5a2f74e97c8010f619c24d2f399271d0864e13979841009fa84c55893e189a2ce8c024e009aaee08ee2b06e01210ac6cfc50e387f824a87574bca130c7ea12ee09a98237d8bcc7ee62685a57da61d09664a97f81e212fb5d2703)
(k 8 11 0x608ac10744fc518b74435a416744341b3f71059955f70f987e50e19160d59d12f22d1e23d16ba23d165a017164a56766a06c1c1a27cb23a42e245a7dc64d08947cfae9a98a1bcad824a76167040d2d00d17035667d740cbe3401e749c6185e3d2a4e93b884fa31589c0b9f88a201995d350661aa12e8a31686b480d509582eba6a1082f70faec92a17bbef686b883e24e0628c9c4aa692c065e0bdc0c56018071f2109799327ef46d213fc2170d518ac4e2fc80c01995d358d0f)))))
(br 169
(k 8 11 0xd8262e138082b30b18c62610a84c31b453f00447b8cc9c9324c8e81a4e6647d54206c7d42bed06e84fc0cccc304c0a204c787324780a130dd717264266f8fdc564797b8e8a99b264fde3544138e4751ad72282f31fb8f997fdaf5237b85e6563f763010f02f1a87a84e55c500256550f4b0bcc21afa8586a050f5204c61f1a02c6dae0597b8ac8f611308a562f736426c2060bb0cc34310c5e5e61c8cc2fc53f305e6721706a6686c30f531463c301813633901c149)
(br 172
(br 127
(k 7 11 0x30c4a30f84d75504aea623ee0fb805c73085d032052d570d2440c68748a01acebe9b01462577e4d80e892b1b027099559d7c5ee08abb122788c4ab9a563f618d3e06a7bb389e1886e6b0a889b8b09fbce206dc6e5b526c5716714f5114c4098bd751a35d24132b390ad3c2f839365ea2b275501)
(k 8 12 0xa207dbc044c3f06f63c105e702632b013908d234154405591d330c2550700a30d4aea881cd3eba139747ed548b5204fcade0be3f66f6340b5d54e40401102a206d8c04bcc18c1c7dc37b1809c8c200aae189a4869332643b6bac932756198826723ee1365f0d451a4e4046e93a373e1559d3b0209d5d1f31aa8ba27450149076c6304690e9599805c70e83cc37ae3495e373ab206d8dae03cc3b822b0cfb2732eafa288a3ffa4c5e6373a026b8d207aba5fe0f5452b0e2d33a07aa75d2ff17774310f561813f03))
(br 178
(br 127
(br 187
(k 7 11 0x147a60af4d3d44ea70be3a450f709d1a66f74351593a7a863cdee9623117c5cb44527c90be9d1d175143de2c5fa7a8c4256b8b946c70d44e5abe0fce816459b8f31c711321e69ea38afc990f3d317d40f381171d007a60be6045da4bdc1fba6c7c48a1c924070201ce966073485fe272b4f52bc562f72bcd2be9b171b)
(k 8 14 0x4d8d858c402e18c664fdc5092943a61c8e20b61cc81b0bd7e127cc47dc23f1f0cc30b490455dc308aba0198b1822aee193e0284d8cc40e9a93e0a673223c7ee160f883e30234b19880d4d25b161b37264d2c626c7fc309fdb7ecf99928562f718c1f96e99b0a48711a928140523dc40f3351d29c2d35285c40c0ee182c4f5c5cbf0af754e270be0a348388b36099896862a71744567dd13c4873a3114c26a228297b834b9d19929d0707e46389051b51))
(br 103
(k 8 13 0xb05d1bdd1e1bd7810b18d3e22c09888e01e63a1bd7590143a25014bb333e662e027ae04f5c6c2c13509881761eb8d24a11e7e64cc7dc30cf98e45c32758616920bfae2f9985883e63b17af1b9d5901ee3b2b4e86f70f50ac2c591d17d3abb17027e03a1bd70be3f68a1646e74fc691a434afb9a298876a3f5dbdc02eb9268abe04f5c5d459b11d1e40a6ce7171b9d0b38c9d0b0ac93c1454901)
(k 7 10 0x7211a2e0a6607eec60a620be3f70b49012508d00abebae2517015c6695134c38eb8b8f417f5c5c1564cc74613490216008c38606d1f02169203eee3320be4bb024991cbac64a3082d24c907ba2c0b8f05702631b013913)))
(br 127
(k 7 11 0x2a93e01dd1549c0b8e8d202558a2491fb144396498c5f4c2280fac4d8be480ee822a88e845eb1bc8b92024f1602cc63ee1718c0e96e481d599d5103fc9b6307ca33a02360c6b3d3186acd71d1703bbe308b8c33e275747ed44eb0144ebe9d114de559b018f)
(k 8 11 0x27430111e1863d8e7c141db193c4327448c9174f8de031e2610c3d41f79905f25d814f83eec64a3262ceb0dc48252d60a6e3c04e46e83b438d050a2896fc68a29e3902f168939c36a2b23a661144530d4ae886663908f4f0b2251e1b3901004179cf88f814323c3602722189e39810b134909f33002ebc5ac858b816188b216398b1f702d248f06c8a921383af5c586d642c1b390103))))))
(br 112
(br 123
(br 89
(br 79
(k 6 11 0x19e4e2cf6d9e13b3cfcd4cc767b09b6cf1425d036ee399e4f3a5d99e4e5ee1ff8cfcb93c11422f719285558e50b341fa21448325ee2a8397d89429b7c8658e55b72b)
(br 92
(k 4 7 0x39966103bf884ec74fd598cb13cf)
(br 222
(k 6 9 0x33d8ec22c48c3e9771c0cdb559d33cc773a7e81ca1b7c100d50edb3c4e3209c0d1409086bb0919024a40f513fb2f7)
(br 53
(k 8 13 0xac2b16e56df2de0ae040f434e80f97fadcaeec64950a62b0221a08c643548252b5bdd849fd9820bfc7d6e578e3a6240e30942565feb75515582364bdd8377962ed845d31c0e743ff49e081900ae8946d0d83b708df38071208201631b0fe4309a110526b500d7c847cbfcdd03485436e56027447fe2501ab22920863d109b517632cb6fb06597265ef5ee15856b615809bba904f76869d19086639310d04430ad6f76127f64eb04008195e38215097f81ca1b7558ff)
(k 8 12 0x10a85842cb0c02073a31d3cca1dbc10ba7616e249c06db9866f8084100b1b7d8c300aec98f90841b7a12b0612a809041595786cc8437809049c41a1064aa76a6144fec8a035cc09a9008c97b850a3f04069095db8428f3844e360e2558c29390685209a1890a204949fd86329450561a208268464bdc1093a53a1b7076a62107084761482686241906e29a84241a32451f510402c230cb563cd5b2f78ff7fb)))))
(br 93
(br 217
(k 8 14 0x18643032faae0a6c6741315c3c673e85fa455d1c8080e3b1a9483e6550e5dc078a4063614a28e7441d8d40f8d81b3b2df4ffd8c1b3e83e62fb6cd8914720788a06ff2154fa3e3e807a23601a284525078a4e4ffcdc5930c24391f98612c63e807623937950a4005f4655cb101ea32008999aecfc2d9620266250026632284cc8a23e84fe4a424f458adc6c17bbe914720bddf56e37b2130d47631ab96f1f421f4b1335706c1cb13bcb41)
(br 203
(k 7 12 0x4b1228485d9d2b944471421fa1207a8ca80d10e8424afd33e0d9140195cfe5f414e893e4d10f1965dd1013ff27c1e1140c26540f0053e1f1293f163033090cc044c00998c83ff9d1f94212527a1284c060f1548a0e079656ca1275647d2381e36450d19006fa0380ec48a126e21859b10100f62033706a7200d887a8b13f10f41)
(br 182
(k 6 9 0xe22b8040fd619c0d960fd0f71c2062af84d9cb5714c5520f0838d859b70ddcc67578521484b99ad08b631948c602418f07cc1ba8ac654db2c76456ba7d3b)
(br 224
(k 7 12 0xae0c986b1013f076b213c04fdc2bbe9798667e121440157190fca4199453a02261fc8ffc3f30083d46400998989424f42901e603ddbdea47eebe2029503c1ff97e8fc4047c459154b60226688bee4a094bf48a1d95c06fbd21140e544f91a2ce7d010785fa65beae9ff84b18c60f9ac4cc8a27c916cd299798cb13011f43dff40f500c72020f3ff41)
(k 8 13 0x15c099f8080da859c1bd9331d83b5307be84800ab8c87e520cd3a5101130fe47fe1f98041ea320d402662625093d01e3ff00c1fa33a03cc3567a96181db3d08f876362c9747f95470901e3607beab81e338046abaa33e0387dc1d91e0eaab2238a21f3e0f88aa262280eaa7fe0203cb27fe52688941b229f7a4ab1dca8ee22e8835008ed9d96fa7fe12c61a8031a8cb2c4c4d1a9187d1f17a80f6e47a84d794e100c6aceaa1f43c0e0091e011951d90fa55353b37)))))
(br 102
(k 8 12 0x1f47d67588036eba2613744057d1423e24d35233444503f2b72ee8bfc9b9041147c4bba27d0648b6f2a061f892aaa17e8fcc7e211794aa3fb95b706c724506c8a39630dc39633f3057399f3f1016ce272e82101396f0bf5623922cae89283fb6889a351f1284bedbc6289744055bc3c820a2689a0e351d8f89f983fb1f13f10dce6549a85fab13b0ec421b1fd9ca8a550795bb1629abb00226ba0c2551557039627d01c53d)
(br 156
(k 8 12 0x9a05130143ebbd6e5f63b1c3de6b56689caee1c534bd41dd89f73c9c943badcbf4775bd88635d0c6b60b3f902cfec411b8cbe86e414503134135dc1cd177bfe8d8eea21426b9e37da4fbcd14d01d9eee5fa135fc49fad967d88091f1268d96117a81814535a81a1eea1309abe9183206c3c3fb59411d21acaac86c5307090643ef4974240d0386a12ce03c13664ebe0c8a33e07965041bcc63e27e63d00c763506c8e630795096fbbb)
(br 174
(k 7 10 0x94ef1a918ef07255d2060bf63cd5742847e4fb7602bbb881fa776e81af09dcbf5627d23cf0dd1f4f509420da87655c5891aec1474ae8aabb3bca942fa078e07d4c358901d1203a9bb83ea7594c7c842a4e6065709a101c0307c1c7fc039cc0f8405019760307531b009bb57375760a5d9a8637d3bc6a1f1fb030f767)
(br 165
(k 6 9 0x2905714b16e83b5d771305f6351f12080e353f10d6540bf534a4f48c3eac48a7fe18cbf562459503)
(br 192
(k 8 11 0x4604b14ef2b3e119b77682138abb611e79e835039189c039186a07bbdb1960723cf6f00a2689c4ddc039a39e4e6daa928b3270760fb7767e63bc9acf1f0d72c55679c6dc2aa6b3c25ef5b84e3b8ff072de77a2957140fd46fbd6e11e7bb838ff80283eaf776607c14779e3741474aa81db8010690774766a072df166e87a4e208ff46fbc773b0024200fa47fa019fd8c60f9fc7a4947a363b550767)
(k 8 14 0x3bb773c026ceec4d07f7a2b1cf2527034da20803b703dcd436840f872eea1eb138eedd4988a6a008f5b43de24092ab3472956dc7c550721284aa0f72cc0ffeedb8f84f9a2a83ddb4b51578474cf9063dc63778efac4e0e361d2076e509a81c03855b71f210d40f161b0841f1b8f70dd1b15485436e35eb1ff33c0e35e10ee44805394047febc01068feedb81f2891624518b350f71fc566cf275f67))))))))
(br 127
(br 99
(br 89
(k 8 13 0xa7cf6136f04a12b18776024838601a90832a865ee09ea17f56110cdb70b1e09c2dd18c84ac1b80414d084d494295432f70854ea10a75227a850cbde3fdfec00b78a2c3bb0044f508489e6e4107c45d509fcc9d483fb092a504c300b7c08612847de544f1fba85041b1fb9ccaba1930a6fa4f1ca55bd0ccf1684fd2d15ad902218487d09016f36d558cbf403ee3f3db66de087d26ec80db8c26873cbdc749b25f64fd3f963954b6bc410689a2b67c685a720b4bdd3cdb608ac13c6c1d4ecb2d6369)
(br 65
(k 7 11 0xa218f44e40be7d38aa2892a2f4e1ce88a2299c85feab1b1bc5de2f5a7d95702e821ccd8363928cf82bc5c6c04a2c61a202171b289a2725f6288e47d3a4b46f641c510351a27a9458f84151f404a2a63e8b8288918dbed6a9ea550c74e51090549f28868c628a9d7c57b50105f6cb2d41530ce5a17b8b5f42d3916c2de781a5b671f132cd25b2da71735)
(br 81
(k 6 7 0x1a2bb77839de2689aeb760fec7f44bf43132d9e034ccbee5a6b4e14c6c6f5f717dcc4191fd8182d5b357d)
(k 8 14 0xba4d8d6083e626c686a037d06a52723e20f9826c11fddd94e5d98ce74403d6340de585ef43a23e89a683fb7d00f97a382ff2826889b76508b4d4bb19e4d2fdd11b2843fb5da723c41571a8551f15d81f763d10739083a2608356f91f119f46bcc0b6ceba2619e8856671f13649b82ff2fade2186a55c30d15decab81420a683820a6c689ba2bb7fd2ec4d16aa97e8d8aa0ffa829b1a26c831e203badda88d95719636a147a680ce1154b4422ac78385a6a72177b2ae03028d69c0b378658e158d5b2b6cb7d95))))
(br 91
(k 8 14 0x10c0dc6998063e2508e5143e946348a115f47d8d155cba382c660817e808d94472c600996a17d057a1431f0029a051b1c8e65d9fb975467cfcc39b2d5c3686d6c1b0d0b01c18c086a886606a18c41f95588a5d0d519f0b6863101d965d51630863e018d944726f2a176365fa65be86e00b1a2f493e630bd56e4d8dcc60e572fb08a564795c5501c10fd09c5646e0a6827d7fcba8a566a7e201c1286012ec04a18047df44d2ec146c01d8f04e40b1f4ba3901456f03fb16dd87f66903710c72a10d5e348fd390865fac5a12b4b)
(br 139
(k 8 12 0x6a56ba1f5623edb9584dc5136c4b4155d8d25495378b12d0fd26c78d48d09c672b9557bb164b607df49c28ddac40fd891441510fd8f1f421d0d88665f614243b1a92891237b2ae176ec20a8c68da1b7d4dc108dd91fba85041b4f8bb1f3728506542ffd88129d152129d9f06d041f377de90312a1a5d034ba06228137623f6ecfdc45286ecbcc62c694376865d2b0ae4117144fe4289fcd48ba8a1f4bcc515dbb254fa1fca780f5418d43c14b)
(br 163
(k 7 11 0x552b1d36e16a59b38e039d9454b2b139740c53168738e3a4961a086549672565d00d093bd4c1c9eec4d07c1b072d0367f60852da41b552b8d1842eee80c432edda980619d4eec3419d4eec9c204fc66c6930cf886bb412040f5434b8d05)
(br 179
(k 8 11 0x2b2e8aa262547cc3f327cfc52abf202d349c55349583f16907cc1eb960a03ff9f5f9615d8d12c0ad2ce415b1c7ccc72eafccac7885d3f325856c72ecabfe93e0497e52c072fccabadd807950b20e6e05d7c426c6063622f3e0be6d4b1174109e6e2c8066c5f109b19762f9414b00e7e218a3c0ec64781d040d1f8a7c2f90fc4ffd8c07375f06c418f6d5ff08a093f101cdc3103b18ae07412ec8a4d9050c8901d1f6a17634b0f5c1)
(k 8 13 0x1584c450c4bac6068d07c40920a2845b746863a231dfed5e694b63c11425613072573f31f472960390412de15cadd81b5095c68728d2346f0fd8f02446daa0ab8360e589887206906549e8d4bc143056261cc69d2063781fa7d00ec4dc2d0e554d13ee2b182287fb0c27ce90c4fa91b41037c62b0be57dcc57d63b516d920f708b371e2082daf01f166c6db4155747d3ff632c49e6e1978ac6454137c9e082dc96de265605b8e18e3f51f25d2b4b0317ec1b99d8a9c2b4b8d1f301))))))
(br 117
(br 103
(k 8 11 0x2546e171f51a1f3010666e52748f49563310bbe90cfde2d3d25058b7a9ec091858165b9dc5ad2158365a0d9a59c1701d4d85f461a70f47f21eba43b77620e8427a03d4f43a0211d027a5241453f0013ff37284a17d12626c097e9de7feba7a01a3fe165b2c42fb19e05f71fa418d6d649b31c0ca87d0b21a21ef2f7158693ff29f84a65a3afe1fe6c3f9e906c45d909a08457307ece954705a1a3f06c8aa7b237a9fc613f95d3d15)
(br 135
(k 7 10 0x3f0875f21ea07f8a5ddd0fe3406d9f2c4dc7bb293744aaebb997762606c045206e367c01a86ae319f3f32ec5fa0f98fb773fd22185c0da185d5c632a4a0f4fc2f716ae8b13f28c68a220d8ca93e106c65462aff8b2010f53d7d1d)
(br 99
(k 7 11 0xeae8081d37c082fb3d0981a3a0231604c5435da08587a10cf52b3e133108f6f67169840b0b87f2bb4d8d314827e26c2c20858b8c434618c43d44a0fe42e541fc8fc6a467bbc553150ff2820566d3e7e20d2a62a961d05ee2d8d19c312d0d04d1b2d3f10217421b72c2fb40858fe3a69533d29)
(br 95
(k 7 12 0x472fc8b67e633b1cf4516f099622b87e3eab83a98de26fe1b90475219447f288fd97c8822897cef8374306c6efe09604251d51116168da68458149a99f9e86e218c4941d0fcc95467ca40db39741e9059c3462b3938ba0ffc68fd3409e4d2c0861a3f2ce2c9a7cf4de621382d7d2e97e9dc1f9d98b43fb2bc507a6f251bc821ea188fc1e8fce4d0f146f13675315)
(k 7 11 0x610deb20a65fa1f36f010abb89829b78086f2f716ac8e80a9f88fe6340a9f8ba497ba1d2901e868087a2a162e87fe021307cc3d5d12cbe5623ab23792c0d0345428b380ee97a03968076f532713e7f31e892b6e4b2b3108d439f0a2867e617e8dc3ea19167fa423c1b262a963383b6716c68cfcb63939e85f203e65d7f2d3d1d2925)))))
(br 109
(br 99
(br 82
(k 6 10 0xb8d0cbbb090380b6f0cc087a025f60f41c076f34e2839070cc72de690e4020d83e5a08fa0ade816361581c9c31631fc323e4f9bc0741395b)
(k 8 14 0x6783a7267859de5ebb8c9de658b6357602cbdcbb2d8dbe82a05b67c137be998479e868092d604f4dea61631a7cde410e9cafb82f58ddcccb177867bd775d85869059bc3aee725f60e1f563d217dddc67bb16df5bcef589f5767a627789567770167482c04b67f2338cbe819de6e8bdc412dd3e783fe2f70e43ccd217cdfd57a5b5db3e580263c679b38bf54d7cc17ea98c4a7175f92df78020b16ce4fc42fb3386397765a02d4c00b78643abf2bd05b4e2f75b7d35))
(br 135
(br 87
(k 8 14 0x370c6f637f154071d3f0f4071d5100ede1a87e51071d2dac8621645b932107435fc6fb068366107519f05c23d8a9c367e0f86c89311bcec239643eb606539abf85f32789fc81a1d0f50d476b2a2125982e0b28c786e060e86e1a6a3205b8d1709f25fa1f30332caac67fe2a85fa6e2a83e395b144667cfcc3703ccbe4061557e67fa42dd54eebee0fd93e41e6df3684f99b079b7ed41912b7d97e8308b8243b53670d97d2fb05eefa776753853d9b7c12dcac7cc3ef48bfe538f9bfc93661c983ccfce35bc49db96ebee07ec68ff607e879d88e803a8afc8a27d53bf86a0fd01aff8cbb7159dc3a030f511adecb1f33d01)
(br 93
(k 8 14 0x1fd7dc3f3f86447250644b267e60257d07b11d0e45f76287e24a104fec59ce91ff714192fcd8895f41cad86406c1df5a47d6f1f3012dc720073c7cd2a32eecee0c9a4b76ece1f863590bcc2482011f30821db795023c42df202de008edb80e01cb392ec0fb16db92a2d8063c45f2eecf6a03b2c1041343b62db71977616db8821bfad1e02eeceda08201b75f7032cf76208fc3d37808f983a95b1930f5)
(k 7 10 0x751abb0c25f2ee01ea0efa00df51a3e20083a1ea3941c2f76e83f407141903b70e9675503f6dc0fd8d252b0fc0d02c3a7e515f90fcc5511631a02bfe0672fb35bb3a40c642b6e872ee1c8e803b7b2d9c6f0e9cdd87a80d91cbf562ce8d1a43afa004161d0739252d)))
(br 87
(k 8 15 0xbb310b610b7b19c81a510b847310906b5e7316cde622d8741d640799e85bdf6303cdbc37cffd8c6e4b32cf42f31d1645e6debe14c340e2e02fe145633a0bcc05fc351452eec64cf096331233c64bdcb367af72c3fe787258bfd9997de0e4e02c0c1f83a4b0215074dea1f11558c04e40105674640fd19c1fa55259d85b04b3a24c4551788677d1f06edc3b350705fa1fa552f45fb6e16e3e6ff2fa74876c47d3d0e507edbbfd85f65fac54b017f2b)
(k 8 13 0xea88fc6301c1004622ff839584eace0859c18f268009a4ac3709c0705652c6400bf8e947cbf8585a002de5b0e839387e6f52ff9583780b1e09c8b11c8696580bee0872563788e7a4b27312502f77d2f901d920f30c4fe4725a01cb4bd0b47e60fde1f98622fc97fc1cb6cc055bc5f7cb0c46d5322d7abed30b076727082a21bc3d4c4fe0b69b3628c78d46706ec038bddf44e8bdfa6dcb70ff8b67f2256dc6403edf6dda4b47492c649c50963d36e0e6dc7f7f95b07296d225401e9b72752c64ac312ecfc63238040d1f85cddfc2c674febb3719c103))))
(br 113
(br 139
(br 99
(k 7 11 0x82cbf4cfb15e8091b1fc059f8de8a7625f6ae0a424090b1b80bc50fc96d5c2fd06e0ba1b15ec78b1272c41eb1a029a0fc4b4472fd0ce5b7a17ab0df4d45097e86f581b10bfca12f733be818028107f38629430fe437292840dfc07a849260937bb4b)
(br 108
(k 6 9 0xcf3b0dd2ca433de8589a33c943a764bb119e76678ad2c894dc517a5f636842092fb570cbc70fcfbcbd57a2fdb34ad2c65de85a65a983f937c1b33bbb)
(k 8 12 0x1d1344db18d15c6a33a6dd801b70046ece060e894dd2a877149505ea6da14d0841fa15709a04a5d0c796677760b4370097b9b2169fb8bfe3347670d0fdc8e7e17b984b730d3ec204b6b3d081e385725d880219abe285ac53345fb66b9a58d407e87b8b461812863f42af7619c2bafc85efb2faa60d884012f70d3744219eec6cfc0f30fc8d4813fb3d0819589e144d47cc1d8cf1f30b59c8b7d352925004219fce181ea1d5901fa025733b10747e07a8755cdd34934571fc980e287e1f9ba7c1b9fc84d670f50906e7f20a4251a3f0f593bbc1)))
(br 151
(br 99
(br 217
(k 6 9 0xa10b054621380c48a10b0ac7829bf8082c43150d1b43621809f802218687f33e44e689a366e0191e530ad7a376a1990f345d310bdcbd533f909)
(k 8 14 0x27c3a05804bec3f9090dc0fd343d604011b97d874e914cfe4263c433ee80d2d690bec244f824fe4a12fb4d7fd002339faa680e01dd348673f5008497c8ef26f0b1ccb3bc1cb46f51fc9ff3c2a839a4cbbd32caa6ace4a00e171601e602d2150d08e0105a6c78692f91a46a4aa223f1ca14d19ef4d203d534ac8f509a84da83f943024cc1d05604bd2586c263c46932c242d13813429affa0a1813f54d34802125f20126686c2d9c0d8596c086a4b43256d0a28e10cdca2ffe0082e043718cf851470089e3f372ec3f810b2fb0a201531d0fc43a3f818a67f22853e43e63f2fb096fb))
(k 8 13 0x3a0f9e087a8073f11c3aa20fda49a038a01382049587a83b097f0ad8e11cfe49d441d8775e21218ee934fc3f1580c4fec7e7278a4e2b76008fc168a89d1b00900b38d9fb91cfd438e3742a1a0b46cfc3fa12b030c43f50818eca107e2453f67075f4438dc10b41d65838bd4659d8b73d7a4e4a074040dcfa88a21ff87405641d0ccfe7fe0f50fcff5e228866021abf9fc84812048121ea020257c0f581510253a3362ca7027e29942a78b1d25636fe9a19d3b8e07b89c36562a1f8a04510dbf809c145255d))
(br 163
(k 7 12 0x629582f505347433127250621a3f1287e661950251e21fdc9a545f09a315f7fd3a87f7278a5618894b11de0ea61128e935f731c527bb047af90d002363f7239f93a615d05acf53745b5f21a2ecfec8a7e1fdae958185880a1952ba1a8580b8104894c32042c5c068581b77261ea1347e40d5747d6e545b07e54c7e169fd3a1a062d54cb16c8380cbb310ac3f90714cbfc7d674dc523)
(br 103
(k 7 11 0x2034940213a670d81230b0068bcf8a11709232342aa680f511e18462e1f33f95d0133023537d034a5ec95817b97cec8fdf1cd9230d031c70d05f38e2309a101aea06ac81a219f1644a4d0c21b079af8c326420215e9b81a106c1e6cf517c86846a6778ec5a3e12bafe0fec3a56115cc3b4583861c71590c0962334e914043fb639fc2b4505afabd33093f)
(k 7 11 0x964e629187f2591647f21205ee5feb7539fc80aebf811849a8c55103d4242b16ac8382d4f4698a237d01fa7f2ba02663a2180f021a8fe41a9f8c08483abb01d741a8ed741b0b0909c270b0df071ad4ae80819cec672d07271770565fc5d2387e611859741fa1a384809b51bd58227bd0124e3f4712c5d517f013125)))))
(br 125
(br 103
(br 108
(k 6 9 0x732e87fe1d0c45296bfe2558c6e410e9f877ae8e82b2ff55a5bf92a4a8e8090097aaf40127402ff6569632004e6474b15)
(k 8 15 0x2685ffd9410101ea49a580988820e98c044a52285046186a84dc641d034ddfc238481ea02370ee542d1d05c0b8d9fba8504fc0ecbe4621a3902a3f854be4621a390ec1ee168d9f817b97c8c434dd169c8faec816868e41d4a9f8d8bdcfdc1fbe8373ff0e9c8bb6f52ff8fee551c369fc7f660cb0d092a4e8bdd2d771c3f0c8040e764393f750d7ca08023f0e4013f370c41040383a27ec67fe0b5f41feca847ccba3a728b40d1f98e7f4150c81b07fa09fec8334233833a2728b6dd7654048c9862a1c9740403dc5ee7ee310d364e4190bec05743b07cd9b7211fcbde3fdfec36869b22d39694b2b))
(k 8 13 0xef0f04134043b258ce0e281227cfc496524f8519f95191ba5230424359f00bf9ba95191d5d0e90ecf81da9195d0049b190b31c1f88015f9e9672b18c3a11cd4cb011f88d163e9671d23f1350ebee08c19f7487574a405a6a4d01c11426a108389a0fd2580959c9289b1fa08c425874821ea0e52c3aa2749043a7e74929492a2543f3c19b4b09cc760d0816515d8f18e0fcf1d83b2da0867c366fa7db427cdb31964f7a4fb04d1952b3b190e90725a989531c70c4953b2b077a9afb839d2953b1bcc42b4b2715bb))
(br 103
(br 97
(k 6 14 0xba8d236f45907f5306cf9657dd1a411fc2e6e1fc85ad26090809822b0376e072d3f1fc1ea689184be84123102010f53f39)
(k 8 12 0x7d5f7004bf43e68d0d252010a43f0087a84e880cae8bb260fd425a5d09d101aa11c91942fe3e20f983f19c0576342b16855010caee89ff9b8020f981f3015f707ae08021f8c75f20c8faec81b3f072035f27ee0cd0e8a081ea158b65ba2064ddcc7f1f5a24606df437bd19d931c1b0ddf46684c72d87f2fd090caeca87f0cdb831e8b3a34675dbd0fecd34e6c91c154057e4253fa3b1a5431a38b26f4227c867552303fe6755010c832feba5fa0c602049656cfe4233fb0046e3686f6437a10acceba32004ba5fa108bfe0f5095f7c70beebf2d9697de9))
(k 7 12 0x6c726e01d446297fd467c746f0bb3e0ec9abadebfe175bc7cc2b9bf649a4605e6babf22eaff8e9822d388ac393e9a85b3f3154fc4479cb7a685523cb4e43f4940465836aac63708c4b3e1d290fab101144518f27cde029a06a2c01bd17544d42eac674953f059825d513b003d26f4a9c600b7c98c5019f5719))))))))
(br 182
(br 84
(br 160
(br 108
(k 7 12 0x1a9ccbe06e1c6a0146c054fd26c4b0e0152cd59cfd41a90eb3734ff0770e028eecc6c87eb0144d8709ff3607929ab387d5f912cb260a7f8edcc391883dbc7d1312c6e8e9fa3e19c9b6a3b07d5e731ce3c03054146e1c25966d4766a7583fce6378862734fd1de495f683600c736489a380a7b1f3113e4a7b094f4a47202cf4640b9c89fe3e1b0f07)
(br 143
(k 6 10 0x96f60fa0e56260660eed1b01e941583e481b4807ad2a683e070625fa268c43cf24ad826a075143e81875821e4fab2c1b47db93225071371)
(k 8 13 0xa8c4f4ac008c8029f0b9481fa2a27c020e626a066027a2392d7a6a0ac14353d0330776b49dae203f24d40c0c9b866310dc641c1626fab227c14f601e7cb2010300be4be83898a41f094357d1f4af24c305dbccba1ab39143e388d5f6943d8c11cce060e2bedc030771176860f9fb9a8020097f8354fd1f39c3f6e11ec49638be83958625ecd8b27d5a86b7a0e0989faaf339a8fd280090cf429078cc290581b48660f71071b1c4072b00cd4ec3463836148547d54148641c588669b9202567a0a4230f0a958282a029486433a59f43cd4291f4647d33718d)))
(br 184
(br 166
(br 188
(k 6 9 0xcc17be430505933df0a302099997983913436f705e7c66f83d3f12e84cfc3ffac00a083f55a9bf5e1fea336069e7814d808fc28e4833be391f97983913439d)
(br 220
(k 7 10 0x144060e8a2166f2b2cc760ff9bc3b464c88e3ba89f47fcac4c28bb96a311448fce239447fcacf44fd598ee4d11c73663ea2684fb472b0e43d02bed98ff9381f57d086bea23907a3200b797e886512384a036f90531921a591c7d59c470a6166f390f3350ce4602b040d23350323307ca93cfa560680d3105918646639130010b86a5826fa099c82a39470369)
(k 7 11 0x9f3f50ff01a865e27301aa2395f04c1ca087202d21bce49fac0c98c7e4d86f38be1a81627cefe6158270fd676218862a138c829078b90c031504c65f49b05566d429198642f8f98f6eeb202cd2be1a21886590b0cefa886f350ee1d136939a5)))
(br 96
(k 7 10 0x3393c4f1589fd0d0351c0da42910c54d10a46f0f19e49585d7d238ba5f1ba28b20b868fc6c0c14d10480f4b39caa69511c916941bc9414511cbd8d26f0f0951724d4151798d20620848621510c2b6a29835446939a50e420819f8346c3d8ff882de1d066fa3969c90fa3fe1d3b13)
(k 8 12 0x3d0284d3daa86273029383ea52c3954d4a407fd78360ff9b4100369c910c6c041ee38013d14c730d509f414ac39958722603654c93908f5e737d03690deabfa229f4721ea069b83243579a52cd45500f3033d03cc14ac07958e606d2298e44534868ec6ff27d88a3eaafc9352ffe704c02a3f7300958185201313d0e606d201a3f0369054953e8789f63f529034c4ac147d258e427b8bc4bf4ceaf3489e10d3dc379c3dc410a53ec21869047b01e7c935b7)))
(br 188
(br 166
(k 8 13 0xa93c0591aec067e11c7ef64e1595406794ad3c05818ccec4c64d18d10a41f9346778d176524e08c2c5210f243c66560a7322a27887ef0216199f81828434e948cc1493b7f8064e948cdbdc11858a41505ba82a330fca43cc1919acf48ee1faa85951324049d3f2bb53d06639133043cb3031fdc9a07d8470311c7e3afee00a6bfaadc334d80507a19fb8060f9db3af0e4133377054bb018c8fa099f998fa1e079c879b8819829596a1fdd3c7e0f552310216158c8869d290e63a667a13c2c0b191cac97d333242691f29c898028107ee1f67d53017020085e74349d199c8669d3f0369)
(br 178
(k 7 10 0x56696c9be4e87b83ef3634afb98b315829c429e48982606019c4cb0e898e600dbdc09018fbcdb4c7dd1801e4938030f37104e8c0c8ce7dcec609fb8673f74f707c84eb7d8fdd3de7fc81278bf9b984ff432fb24e61c6743e6bc7cb103dc1e62e04c7dc7134808e215b4b9a58af711cda40c39403731f32bce62b6ecb050560305098063304c3dc68c274547e40858182b13333be7)
(br 151
(k 7 9 0x508fc3f1cd46561c802733f036908ae61d8779240a75cfb413f40c9a8a3b3f5270a26ff74a58673f54d02aa6a11cc027e06639da4e767a0f87ab25087d3481164fd4e634e4cb85619c6942229f818b80ab98181573c95305)
(br 163
(k 7 12 0x5da74570f40c690507aae2182e287c85323648eea30a61f3d0308c0bc905730b2530fb983e5906fb7303533f51c44f931f026487fc6019935e0a2cb8d5c171da06b31e822cb24578f76ae60f9027268c099c841e33f0bfa47079d88242f93ce00c5f0fc91f9647b099c9fa80a2f98273f24eaf8f49863904c0dbdc7c041e84c4f76166a746ed04dda5d1f033b)
(k 7 11 0x4ec08ec4f3249e1e9ff38e2c92c87a7e4f01f964e7ea0f427d2098fb8f8087639804333b5f02c7601e301ea20067eb3614e8c231798674f73f703730b810903e02167b42cd78f87f9370207c040fb9466e0459004fca62982e010fb9ccd87f807aca881fe1f2c80c79fa86295829462657b88723f69e307c3bed00c1ee207856660a05e3c330113c941)))))
(br 180
(k 8 12 0xd49e3b0e23d8d0fd49c134f01004e32f5165c62e218a2a1e79f15451450f4645f0147ab216e6520e79c1305cb2de3e2053ea207f97f49e02593f500b8e9c8798728a1442e72336f1642e16138ce4a084fe70261ea5f1f1c44100e053fc7113f286a4f1f91448a1f3b3f53b43f5164863e9fe08cd4ed2701627463fe01634ed27c704c8d71e7c91140f9a9557417ab88de0b1a389c846554f27ccbe4ee62a098c50e5dd44165bdd450c005c4e43cc742c9981317219c8c42a0fcb945ef3e480b784f015e89e3993a886a71390b0518d2d48c4fc13538876c939938c82a1e8fc8a21f902e042729735507)
(br 164
(k 7 11 0x171922e069b0320f3525859af07999c0dce04240f44535092f515fc62e18cf80798f9cf3f3a0b006e2229a84b812f9e84b99480be1992b205edf8ebc81065021f20fad78e6d04733242f85824e2e6578c9578486a861ee26c2c3509738fbb72bc15a198856139c61dcc1b8c8e6c95a849a8f8732b18c86e20c67c5fc304c120f4335e70d)
(br 124
(k 6 8 0x350ac6a4fd1f0e65215ed09c6b9601966e21f42c4e8c150586421a042c338a02c147a0589bb809311480a13330c87a13150f307)
(br 220
(k 8 12 0x5d3e52059a48a2a069044167349a82294454439f2911409d18e3969f65181e66bce1a6204838e5a7d868120b0ca0ab8288ea04241c91604540b1e9964e710ac06d2520fd14162fe87d5969f613dd479c35cc2f32c90c436f30521a8e1a806d27201e4f7694b054321e94a38d272e205e67eebe60147b0204c0a3d815f3151645e6ae07dd1c348a82e045f2ffd3ec3ee0263d4694f73f70f30d02c3ee348a85e65919dfb506bce1e91e60fb0369bd07)
(k 7 10 0x17ce60a9cc7c0ae59fa8219fa87abe1f62fe581514a78a75cc1c2087c83d13a7fb2c3f20e73eb0ae2f8a9fa8ae9f0b2be1a0e20b8c188d79c34348d3636a1044ce41f2c1513c245741082afc60d03215b513ec6321af9de8e41c7e40707c0fc60585c9d058c89fe2b02e74a3643e1a457b4edcb0f907e1e6291bc8a2aed730f7))))))))
(br 91
(br 108
(br 102
(k 7 12 0x70d8aa1b0f964805a483c551f10ab6776be026842484aac0b98120d156247b028df2839848f80e4d59a989a5581ecc6c14824863ebd10d1e24ec2cceeac21a3c480caf90d44178a7f88610d3ec7ff251c81218d83c58ed55da81882a380e371603bac36aa0a4628e598d82a12d24a407311f3b5b)
(br 93
(k 5 6 0x1c89e622612e866221949e8aa31a24b31f1710f)
(br 66
(k 7 11 0x5500b977a5e80bca361481e1b4223b94aab65581a55a7ff28bd89036872c2882e05cce52aad83d291443c5b295428663173601d5403e9af724058fe05cc14aae587ea4083c5a98149fa81d4413391cc075b1cc3dc1aa48520b16bf61966a1e1443ccb2905e50241a05824a6841503873090380e73158102c1e021cd243fdb2d34f4a475a4adaa82932c04ee9205bd5f)
(k 8 13 0x6e0415430b1ece4075089bca01d0c1f0128aa8789f0513f02134ed0cc69209a76867a5203686510f1c8bb3d29036524486c241b0d0771e1d8d839ca11fac36e21496a6276b611ca447311c89fea3163ff360d436fa22c3e4b214a586c8b2a83a6946048fa2413e15474ff550ec6c1ecc0494817024580e768614b1c3966a103cdc43d924bf58a77961c82a09037020e1602c13026313e769b4793e0798a83a1949f999238e580b3d1467c1a1f48e862a0d97c24ed1616796e28b21c1bb33b071ff53))))
(br 164
(k 7 10 0x4da18e67e398589b0be302e1e81565c60368fc681733f05c170dc087a055903617e39b0b29019172c8660f433710c1b9b0b18c1639ed49f1f43310d1c43894a58ce2b558817371030fa1f965b881a26c8d8252ce14a6c1f33b9959a8a6148cf04330fc161a998182fd9525a4959d89b02d64876a2f90c7c3d473109)
(br 124
(k 8 12 0x503ff8d29189ee386202999460ce371c355d1ff9b0b35509d192a8d01c3fe3f37d71532ac49db2ae8c8d21df5c42aae9f49e4797a515f507e60a3d8fd0147a1e71b8fae03f15d49590d4cc13310d47a538209e1fa5987e4bff9c472cc4c1c7707ed5a8cc92ac3e1ee7287e4e577e7518d9b619f3805f386ca80fd355d0a41601017446b1ab6198c4453f0a40b188682a7f2a2f48a6aba0cc71291f8d8903f30e4d09f39848553fc9e627d3fc1ecc13db532b)
(br 180
(k 6 9 0x3d0e6ce6a608e6a6e25272835a3bd0e6bec15507336c102d4dc41c0f5558aac7518e6e5675f09fa61cb9b099238955cc711f953150e15d33aa8e13bc689b2fb39715b)
(br 188
(k 8 12 0x9eab4623546fa0d01c1aa6e21555692148287d3af241bae03a9b8801c900b6eed55c7a80aed55bfd81ee279f3902a6e63948b0d64f3baca60e565989b2f84e580606af8060682aa61302e630a6c3900c357e2c6704c672b8b0adc7268ddc8b30954073ac044c7a5e80b078cc7dcac144d019160a0184cab4675af4aa0ed23e8e4008a8029b0da3034ea04834b63e6058e455cc1f737b88f7c9069fb85b59eb4d81581530771e1)
(br 92
(k 8 13 0x1c4e4319648a03de8d27139e102b0d3387aaacfbb6b62ac5f4d83b9f841ccd9840d0359cae8e2c0d448be0e035c72c1569834bd071f900e5e87a85b980767014274716a6238e2725318cab670041fe148058cae2fac298a824090541302e60068e349cc4869566708b1256559562489848f60747161ee1c4715b75eb85b675f0d21ee22b880abd1c2e6468e41dc56c03b4802348a23fe0e31131bc31932648a6f01058b2b1461ee3386913a306913a311c8a560f1634de86273034238a87a7e6329077153c9)
(k 7 10 0x48d2020257c09817328c05349586826030f43949ab1842f10353dcaf9c1fde8595d471cc4c58e2154a59c0be6b477a710d0357d715b08aaa01ca41ae2a606813da39824d3408a8ce0d7acbf920238867bd350d890f7cb)))))))
(br 77
(br 108
(k 7 12 0x520305006160498811a6a09c8023f10d363fb15982773252118a62bbb0562aaf59d2c0c5514159c88a06f61f63c429a50249a00612158f10a6959d7c0a868c65210c54ed4c2693e93952912d3e2b3a07c4547303966772a22d9c0e9a569238a2d42338a6c14e9fd8e260a74ce46fb1e217d9c2691e080b6191854873b4a1ca8b321172c2283a68e28b7d239b0f)
(br 117
(k 6 9 0x3df2d76104529ac501ece07b8e5918bb152c4537d35ca636521b2611ba30f8d03f2b771114531ff339868c0c5d8a846bb290d20aa2805dc76a1032b)
(br 114
(k 7 11 0x1bc9d008e8c80d508591e3b151461f68f07e8ec4104d0998182a0a91841008e9c83b47e182c3bbb1945056122d876a109030033f926be89f4d8d0de546400c6df42b37a7e540dcf9be345524392983dc2080c3a731e06956af349c8cb233b40f334f081be8d88f41a10f)
(k 8 16 0x13c7e0b6cf778e0a95833b1a58c715ca99eed24a319c39d70ed1e598dd197622b5c0cadec007eb4f301f854716ee5183f43dc45984aa9e61cc0c035703f08ab46364ed094a50f1c78a1470d9f4ed26ac23158658dd1c68608ac734fed1f08d8897681cac334fed1bb81b485b6114ed48a2dde9121248a1a51a9e587b8671557b461f62285293c31e0fa3ef09187812059822b090d1f4094b294930441230a4ad168422e085360eda48f65e9669692452b3b35))))
(br 63
(br 108
(br 165
(k 6 10 0x64521d8521900c5a6819450a5ec9326008233d2289a925219730e40700c052432262484cf62a8ec0c542f30090c1f70a90e943e91cd8368b510f)
(k 8 12 0x21c090a83f1c511e8eecc070ee8d34b322d42fa0a834cb29a525d441553464527ace4c8260f024b68b06d160e9a462284c233baecf464193f326422a68fa1e462ecf48a32cf362cd0efacb00e3a4b4d225da1c72438c0b9a2c1ddc4c9483c0714904129211475763238954762a7e61fec3e592cb13747165da8cec5507e9a7d715e9d7163b071ff0fabf645d0af4cb45aab3a98390c89852193d12652188a42514b3036077d7100f3251450fc1))
(br 114
(k 7 10 0x508bd48d0f516df4068e46c1491d0932193f30fa1a8d1c88343af3604ce445290fc64391d636a17d0fc111e2a092096d84731da0e1f600ee7c20fb8f024834201df4b36cd19d94603f04070d918723a8d0f3036072369cb0268251a58479fab25048f1d9cc546c8d0cc74cb13593b4e65be5866390c8fc7420a697a7f57f713077753)
(k 8 12 0x1e08b722c1ddc8da43493f04baaa1853aba284d3964626adf04d4350d4aa921dda4a15532cd48c3d32c4f076c20899a4105340681bed080f723cb350f4260da84ee92117421ec787d9dd96461e84c1f82aace509a4008e9a44d5506406767b8e0a40ae281ee1bcb7f1196ce32c3c521553c90519cc2690303dccb1b092159506cfc9ef6aa16aa7b22f62c208254f2c3dcc93987e63cd403de833698b072236916a612aa9e5d28b334c58b34907316d2ee0682a0953cb0f7154822a8ac7824e5b389366198e5a46c495d8331b0faa61655b33b13a3)))
(br 180
(k 8 12 0x17d3b92134b31a4f139fa81e05b98a21921813a8b98fd46e7c35dcc2c4da88dac94813510e23e3f22cc7d80b8dce851a373a9e48b21926c043889cfc49b2cb78de1b13513f541124ab5d19c2c9ee389ae31a392743b5f0666c9d6c05d189cab02a8ce2279b02c321d8b88e86a6092521917039811b5116c320983c6c067438a489a7a188e43b33131c43f041cbd2a9c429ba90cb27f6235245513bd91a0a139934626a26ba742ad1a99d87163c693c4e1394d3a615d3d15)
(br 164
(k 7 10 0x4d578be9d9b1364d3f51ce561f93b989b09236e73b3e124313d3f26c2d64a41339819370e62f3a2c8bf361606018169e20f8b833826a228260f43310d09c6a0db9ca676198666d040ccd83233078e6926a0c85692761f8260f99310ac1fb9a6e0424a5b183bc72255656275f0309)
(br 188
(br 108
(k 7 10 0x763e61da48a23b151ca710300c9e2b17c7d9d5d3bab1340a2762ce267031163e629a745493462486452767ea28ef4e251aa8c93f73984ccd5d3b1f0511d9fbe083f5178b262c76564c8666c55388ed4c2e948e4060f9d07)
(k 8 13 0x2a813c102bb9ce55e58090af39de380e4d14cec0fcb711ce0229ab8e255072acb52983bb83f014269fce04c1d4cecac2b0f4264d0281a1f739c1f23f5170c81cd83e2c83e21acc7b94cfd55c03dd93571ea55ec83e9a0211b6ee25539c3e5603d2c0756e602856032343cdc41f8409a59547104da6342a81d4c1ac904cc209de955cc01bd8141c8cc7cc4cab09a4c5bb82a695586f90f7308a233bd13389572c2ab480ac5524044c490e41a1e2384c0dc43ec5f298a40489998021754c549d3f0332d8e55493ba3))
(br 204
(k 7 13 0x450d0ec543e0c20a0186626ee28938ec01b48aa26049dc7dd1856638ac49a37700c9c22959dd5805a30010d4f72b0e6563193b920986d1bb87e4f3be78b06473218662c190901907ab82662860a57f4be593f0d0147a18c7a7ee1c95a6d64012430fd2b4d868e41586b1a59be8b0bc5bf927328c56270d5f0105f7b0f61fa9656028acba273d1589)
(br 124
(k 8 11 0xe13276c24b198e2b8de700f924e1581f8de102b1a15aef387e2e8ad18320ab9856c10557f249e2413caf9c5f31d183fe2ad7784ab03938496305d9a7e2facd1bf984687fcaf9c4695f098222959398e45a3c98b0b24eb99480b3f54137d3e1709886b20e10eec062a6580649a327c1c248909f2c0b228268c1902c33be1703ccee2a0f923242409570be12e61888a09290ccf8072b2ec065da3154ff53)
(k 7 10 0x14f4c5189de8072b04ff072b530e7730141caf8401b48560a0e866d22747161547d562a9cc1c7132c49a3550ace222aaaf41d4c4f558a249a307dc3f50ff0bccbc4e6229444d395f078b2f415f29c56c03b8af54c1fd80a137d8f12f4f4a303a8831ab448455b1144fb471ff072b8bc927))))))))))
(br 189
(br 84
(br 117
(br 151
(k 7 11 0x2e39b7c2e3a0abd8861797086170b2340b5d158f0864614d1c7bc31ed36362a4983cc348ffc0c2e3a00e4c4395977f0d0b21f734f81cdfc0d1c5b1f0d0341f71f1b371c6160fc78c907324970db5102463ee3605914d2a6a27185c4b87f85e2c6492e1fea93f7324070ff54f58d2be360b8547b03533f)
(k 8 13 0x5dac8ebf83e62d9191e2857ca61a2b8356c94c445c0964070101c5b298d2455f0d31164592b9841c2f72989ea733f70d29ea079b9e188a5b0799885ee5318808365b0eac86bf85901e7022e73530d84f5810b86c7f05d8702a61a7e06288863a288fd8042bf08ae9a2b98ad843170041743571143ff1b29a88866322988687817d819e81e2046c8a4f8b8fa5d0f9b5d3c40cffc0f868590fab8fc27aaf903361a3600ebe9b0d8b01ab523018b60b5d8fe107e368b10c4e05aec7a693e01bb801838d8b5070b309159c30d8416308dc08477645c508a4603695301b162297e3c45533115))
(br 113
(k 8 13 0x298360e0902fb81073140422928481f75c04232e8fe041c4509030b0b2011d007e84aed488b2a5cc361216038340e804be4ba12b24a0fc1c39b0e5d3e5917404342f91f92ae9230cf6a0fd5d09037f05e61038aa6164626dd8560b030a6463152a476a0187eae8a80ff0709cbdc5d9f984dbb0192a4dc55f701c01cbec8d3c032b09d1a9a162c8952a146344e0d9fa68eda801c2c949c03629587e85e63709fa9c5018092a22c1d1f0200e04021217d23205f7762a1f85401237b0345d9f0a9ae43035fc04288082ca9289fd742494010487f0d9700d097f5d0331)
(br 121
(k 8 15 0x3d762692aa92a459a59c0c6ba644aaa01528b48f9a643c0fbb01a1e4a5783e69912b39321512879ae9a8c60d02ba27238f44fcba07464c92c0fc747ccce9512aa2bb4e3482a0e14b181d1b3f5088b690fee871b074f55232f48a07cc0c155d07cc5b39250f3046250f33b92a39c55501a392f101a3e6398701f34b0f01f30f4b2501e96469ed25609e2f1ed3b47d43e56133baba0aa640c5b03c3494d403149324b230727)
(br 127
(br 118
(k 6 8 0x392b1a82b0d07d25eb95a78e8723186c340c3516d161acab18094b12c7cc35950d06b2ae90b68b554b3908b55957483e6e94b4f23)
(k 8 15 0x1583a0e15a291a0303a0ed7db88be1298278c8722cb7b2c2474e019660edb80d1d8f34f52ec3950818fd801068edaf03fc360eb606fae254ad423a7255440d4504e06284c716462fa851603ffb56efcebc632883e26f7492eec1b87fb0cae6303063af31f14b84a2a8fe47c4378fb8fe42928b197da58bf2319bcbefa40c86862b72a465fa0a41a3eadc6aec02ca41a3eadc69284b461147c52e07d86f52f917e92abcc37c97c8bf47c4090f89fc87f20696d8cbed2c2fd4c97e7a40d0956e548d9c74818737625f4418cbf43e75e63e21fc872bf2538e4befa48c4c8724a7e611a67a4633ff8d0f335))
(k 7 10 0x348688b810470212160df5c46522c8526e612845350c096c533b0929cd21afe094ac461b895a3d10fc740c950e806c5006123a474e4a80f33905fb2aba56030045d0d2d919a832bb00216254ac3a52004ace495c41f101a011f16291852268c8e80f32b5381a4d0346abdd167032745)))))
(br 91
(br 117
(br 151
(k 7 14 0x1ae15e693e7f2289f988e89068bf92fb03f65fb027e35d24dc10cdea4373fd20fe4bf407eff260594604bf77c81171fc7d0b0300fd4a19b83f743519f970fca20b01ba5dff59d7c28bfe95a181fdee88cbf4511b87e0b28cbc6eb936117521b0b977f9507f8703f69e2a25f26b9fe547405502953fb1b1124e3f86ad82f77169254752c1d27c519b9545)
(k 8 12 0x22a986c548083d458121204345dbd94422ae88a0602920bdc347481808365b0b61b030e86acbf82d59ae90307811f57a1d204f61d075908e1e69b09d6c042c23c420ddd2f40d9c0b18da54c0b1a4344221c964eb6566206d6c1a16d7d5c172b808f64b2182ec6622284eb616318c6425d914860fdb186a8878bb81086bb319300b7f959b16451319f26c0b349154cc7611649b3b57c42f5c276b85f7764524d0c1d85bf8064785c0b39e886bb7b15))
(br 113
(k 8 12 0x2d55341d85bbb3b3c55db1fc1fbb8192e27809892a01ddcfd1aa11d3ba03bba785918fa8d11b76312342ddc0cdd82c75c43103b673f50a353419058e83b0b18a7e381d7f03200875fea714074b876ec3b002299dd9e6af422e1c8e514d35155362f706d7aa60e163f8017f1ff0135200425fd4cc49c4501383808248c2c06cb20b0381150ec351daf802c904a986ac20eeacc755d7490bea7e204d48abae622a81f873b142aa35230135228876133600f0e76a62f7277f5d)
(br 121
(k 8 14 0x1a37b46230e4629ce884aa88791662394b2b19c17bd98a66117b8fc874390786d185ee3b0bdc2882d74ed42bea02a0b3fb5d0f98e43cc228696c03144c4ed9cacd40b0a7b62301fa771dd9d19438e07942160840f52bd25944c4ae540b0a862c605d08071fb40856764588404fd9c288782fb95a5944c53c0c2024235f456f1c47d98868c03dddd6c35d140484ace5540a80e16361d8315fb774c87e202c1dff55544490fc0c3506c1c2c031541c04a2ea4a26a1e688fc404d4a98d17fd02d167e256630e0a89700b38aa56629619c892b5b3927)
(br 123
(br 108
(k 8 14 0x2c555ebb86e0b4d0ab2ae90f0ffcaa1a87d6c09a903c37294331e88428b00c96ee1f883fe9b8fc43703afbaaf4829374b4d10f2a50f4878de16d5c02077f13a52a659bd2c7e3c2728ec358b4d31c29cb0e5bcffc148da251621224420eaa0a5bd46f258f8aec27457c95258094795c025ea1f88aa3be93510f8a43bb838ff9764f102c6f0181002090f30267ea4296367530bbd10f8b786f013f105fa5980d9c5ba9350dc034f50dda25d6fd06f67527607c890dc39d81f0dd9aa83ca867bf0c652ee034b2b)
(br 110
(k 7 12 0x7e2008efa47fceb284229b9bd7dd6bea114b6193703dbcbf405b7ba43cf5c2842f448f508788fe15d61224549b82e2c1dc481b427ee03df2dba3b0bbba3b8b22c1b42be50b080dcb177745498d74ed4d9c18e57745d80c172a1f8ae9d86329a12b)
(k 7 12 0x2548d5191bd6079a9eb81caa80c8f10d1e89dd848d1c2777303809bb3b952b2cc3bcf17a8d118d746c1c1de78420ebe28c07e11b508de1caa9092a43f480f1cf0b7af91e37ab8721c809bf5eb8ee0183f0300f5a798423fe2e80e037707f52012b8360fa3c213c868c953bc01f0c3ae99e9f1ec211744d1630e51ade0dcbb3e10809f88708d83887d13b952bab)))
(br 125
(k 7 11 0x19c73465181855290343c061192caa7256079743a2e8094b027a43d9c0d0ef08ef1f98ca43a378a7961e0e82f7ef2a94aed185d14d9f740d2e97b8060fc7845fe1fd87eae9d8390d37ce90f33394d0959a92a152842c02e54ac2f94a8e948639506a5eefa1e309c2cb3beb8a3772b3971)
(k 8 13 0x2c04c7c8be404e8aebf939a42fdb748ccf15916550727235460ce96aa464692cada4cb17ece90125fa97ba224a4b796ce254deb02430a58c7d1cebf08e9dd1763cef2f7a3117ba2f7012520da12b15c0fa81e2c4591b95f6a41557cbf4fa3e3900e0955512735144724b12a962d9c81b25ca89c5b398f34f500b1b28ca89c65b1aece47ec951c8c34227ab2547e665a875c1b9bcbf4bea0f32f77d710f))))))
(br 70
(br 103
(br 102
(k 7 11 0xff12070fd4c2cd038d84f567264457789518fa85d876ee365fa390ee7f63b451a52cbc425afc87a728ec9d74aba1870ed420c88a4b0f2f7351c23627064fe5ee298123f1b0fe24ec3f86862491f9920d7f09a11f)
(k 8 12 0x1c2a31b0f48489109d84e1dc4a84cd1543fc841ff23df84551dd189c6d9c1e8ef1d461df1c77050f6ee3ba31ed2a2f5ddccbf2a127675f04e95c704efe19a312a7b275d1a5463f828bf2a127670a1db0f43dc3d8fc7255c47ba3d79b022b3bb828e11debb8876710fe151b228285f2123e5ae36d346007ef5d0f307f143bd75461e6c53bc7c942ce4ea651873a3770e61a070af0816158f1c449ab03f05d9015768c841cdfc2685840f808025206c242e010b0246e323884e8a148b2690d057f2f7))
(br 123
(k 7 11 0x2aaac6c5555908555589c6c275590b386a51aa8a370aed5877ab097c20f7550d4ab460a41e1f18d03eec9d9d7c3141f764e0d44ecf1a28ddc07a58f59d554c3508f50a587aa8ee5dab6122c1ee459381f533b00a7eaab07d68c09014763ee14b18f8ee613154c1c6c09a11466283978946ab1f5212b)
(br 127
(k 7 12 0x1562b0bdca3551af475605ee1b510a8f98afae569651954779541c9c271845eed7ab7102a960a9c85ee275135bb01f32f735037a58f9a65a42f7509a958d7a17107cc7d28a98071b3e914a25ee6295938e817ba58994b2b0614b1f3a36909c566b1a07d2897b8eaecd417b9a8511f3a38d1ae5ee212b1df965d2705)
(k 7 10 0x7a00256f6720adec3d19c500727293d8167a0599003de0c9a82a0a9582a0a9cd588a0aa88021539277b02f727290509a3f91d3d5d1340f9bc654ac3a0c855463b18938591d0241095a68c818e29597454f40fcfe5ca1fa6948339581b22a993e28a82833aae385eecb056ac4aebaad184a94825444a949f8761b152b7bbb))))
(br 123
(k 8 13 0x5501b426a4a9763e203514aa1aad819380ea101c6c435601954a11d9a835e151d5804c4884bd46a0f880ef41fb1fc5fdc7f63b07275f154061b886ac0315c0337abeb146e1ab5fd70d426bb90f8a4e06a3e2030f300c76ee01c9f147fc03d7096bb550025eabd0161b3fd3bd7a3f63b07270ecd59d4c55389426a0197603eb08c07c227c2a3621a3035424f0042a3f1f56c20c9ec29152f6ba5583277772a09ca4725d2ac77763e21ec9c0b8a3841231914ffcdc7f184dcc72a0875b0a5159c9d2c877b032b)
(br 117
(k 6 9 0x3a4becf7762a468fed7dd0fc9f3d8add87f95232912b1a6bee88c3c4b97d815e99f016151feb9d2fe7fe05514297f952ec3fd77b03)
(br 121
(k 6 9 0x15eb9c86ba5d19324e1e1a8990a948e6ac011f8549d744a92aceaa35cef99ab1a839990a8fd568c1c9f8aa2a577611454459907f6725dd70544599270fc2ad72b03)
(k 8 12 0x16c166b9480d04939a40684b8bf8e214c562a4e6282a021276f31011f12313efe1909ca474671c267094b1f474673495815d90d929950fc75a68c51a98fe5ee2b0097f0428f93154b4ab39381a288da71af4e2643e71a036903e6d71d35a3007c56ec3a8a0e35270c2d7ab0bddae0607ccd25eed71d7105ee86636b99e03e2de1d4507271ae61af1840b0097b97e84e7d0f3711850e0b6de3e2abcf0bdcced73742fd33a5c7981f1cf19d2ed4575fb7a70349e2b9c8ae296369295c63fb438cb616b8125ee57997dc7f6ce962d834134e2d8343a8a16d5ca10d7d35230f)))))))
(br 91
(br 210
(br 108
(br 110
(k 8 12 0x3b6751002cf1e0798762f42c059e24540ed7a1eaa80c481611d9efe3ca4092528e5e87c063c28b9a040f1d2f404493b531ca92659cd5473a10a25ee4392ca2927624dec48481dab876c65e892033b09530cba555124ec05bd892f4aa2cd74ee3c1c728191f65969977b66448bdc8917be5c3805a4e88475e85828871f0b5443d9c34509f8dea2058fc4bb46669441519dcc7e25dbd890241c87985851190482940b385816bf2e61ec2c1e7e22a824323fd87abea1c87985ae801396f078b)
(br 134
(k 7 11 0xd8a82a26089c72261ceca4058c996523a5d3d2cc0d672cc14e789f07b33f3029cf02ecc24bdc1502e2c1a058c652120258cde02cfa2438025ee18c036603c39f9ae81d8da2d9c1db1c495a48890b1fcb34392ece161a02e2c2b00d97bb671b1505)
(br 158
(k 7 10 0x555315406251e2a1454c7295406251e52142925097ba98096c60293a7120aa9202298f0900bca3971d9672cfdb38fa07ba847c2f744a3912a36632dca5ee50b96261c3431804034258c2483c24de036bca025fc7f4221f143a248920f51b30037b1ebf9120fe47e2cf52920f015521)
(br 102
(k 7 12 0x428b0ecbe6369e458763616c7636ae2a8ec847d40ec254c012d8d8761f50d4f56700c01c39d8769f567283f44d1f512c0a149d91606c857ce7d4bc402b983f403149dc3c49128b0a98b2f1055521fe2aa2c493b89870709a4b0183955077b01a5b573945b03f485540459aa83a49ca2d508289224e2821c0745257459a4dd8360da2524a4b307eb1cd187033b1f)
(br 166
(k 7 10 0x7fe2caa2274c89551d75205924e62c7d45515428cfac5a68398b1de7847d4a2555163bb32f10534ff2d1d28fcf0537d5db33b1122113fe3c07fc3e4851efe29a448741da4e883ecd547c47a2453448fae991e4794d3fcb48f03f6012147d480b3d0ce9a2dbba4c4aa8633907cd12a21f89743f12e9ed4c5849d10a41429a394421478c6a63e895d3b87)
(k 7 13 0xaa8b0fa8428b0dc4d2ea89d97888b050a4ed3c0fd3ea8c4d02afd8052687bf281a21a101b05e500a1a8f5b2d03e4b62a52485541a25d01214907a13217f0c85189478a6378086c84540511d425d3d293b1fb309f1644944294f3b2258ecb0c60189458fa85ee0048e7f263898723d169fa60360921a1042fe1905feba92027447a05293b1fcf))))))
(br 117
(br 102
(k 7 14 0x211f55f911436e6130994b03f4b72d5f93f71c36ee6130d0532e00bd876099bc858c2f43dc3f4875baf5dc4721c6a72dbafcee90e761ace0da2c4fa7f4fdc059462c51430db98520b470d0660f18868858cbd19d0e762d53950ec5a728ec1b1d81e42bf27ee07e8a21be1169ddccdf1a1d86c7309c586631214f0c41b3f0620d85db80fd1ff02f859c34448580f31b3f29a1)
(br 96
(k 6 10 0x696789f31ca89567730ffc3ff7d2cc1a291dcaa38bd0b63915740c0d035cc01149de1b3fa058748aba1480f717b8f997b121b966a01b9669672cc6aba1982c2f710cb8ec69157d13)
(br 100
(k 7 11 0x3bcd1871cb1a72aedb876509f7973c23234fcc6902a0d1f87d70358477eb9ca7e76f8e06a1f292ff1a46b96008dee31290a23fe971ec5436dc8f072d0a33e28c08ec6901003123b070a61b8110d0247a274f14760c417024324d3f5245011508f4750db8453506c8b6e9ea11c54760e0783647151448a03121436f8e45308f8688969005165114d1e8e16479d2a68a1b2967)
(k 7 10 0x8b12bca36531a0523e71c3af634875e819d90e5ea340dde81b387f13cf234cf134f7717bc22f6371c09a373ddc1325406cc8368b1be53fa1b6ece33be8196b482914c5ee1b9650e782a658691e8b5094f08022cccb67c9728691e8b292d35))))
(br 113
(k 8 12 0x355d007e8ed5534efd2558021a8ec2555759c5ff2adba139e548feb227812ab0255574c4284d5343a0767fb67550b30945355d29c109eeedd154628a53f742fb7767155ba0a534295d02c74d7845d0189a6581dbfd6a27f48589a32d749a6a522d8041a625a461d814634eca4627e62b8ec7408554767ea1044de949dc6a681fdfec6703e12f43f5541c7c2551f870fca37a76ba2b9bb1e2a774c4b33b4fc7)
(br 109
(k 8 11 0x1dc8d8201c775621d6e92aa2fb87cc3b2fd355d1dc18a7e089a77231f45e9dbb83b7d659a80fd01f8524355e9daaaeb383bab395422f7658ecd42324bbe783b351f4724f692d1f434bea681a248ed9c3b34be8aa59af43f37f16939770e474bd598d5768c002ceaabf613cf968403154d21ca490a87840696c690189144612a8f8026339210343109a10fd01ffb74f2d096020719cba084041a5b397b00f0ed24f770b11bd75fd6433cc81804b3aa8028933c39990e4f0aa991f2243f3094707e6aa6f5167313b2b)
(br 110
(br 123
(k 7 12 0x1dee50fd65b74d12e9d9ba2a87e9679746059a129d122445a86ac0229a90f11429630fc161f8b440412bea5494472ff60ffe347b1f98fff447e21e60799bc472c88a026e1483b0901632fd5de101fae5dd224ed42562f62c0a6243df2c0d03dc040d530e4a317ba23cf2461730372cbdc2927cc6090da10a4032b012664494e88de2fb952512fd095d3b67)
(k 8 14 0xce56762e8b4990c95a5c0c2ed98742d10e1a1ddd0ce8b44989d8620b0e43684adec3e8c6014b2d01f707f872164387fc377596ce508721614c6867dd0d18409a12f7e1096020482ca44bc3869691828c596873ba1483684ac732eb2e8c3c3843eac0214f75962d07e21fc21a0e7847419018e43387e8bdc3f1427fe9563d1255743a53823bc7e63290e474cb0f03f5de14b388b0f727c125ef66bb460a4725d034a6cfba0547e06293b0340f86b380b0d89a12b45))
(br 118
(k 7 9 0x338ce4f2d2cc72345141ece4fa321c9e1c8eefe24481e1ca34f7b01a1e069480e7f111296078739452b134971a19f74972d0b4c71592e5abf27ee0bd57b4643958535707f81a365ae619ef467550041a5b2d4703)
(k 8 13 0x2ce8cd1c7284b603e28b3bb03f6687313b2b9500fd0217f101d7d126e3a8c00ad83a01212b39057469e01b508fdd4a5c248f1507e5121c506c0e478a98e2b0a82b5f9a921012f4bdc72488b1098959d91e084ac056d9c4b01fa56a30f0aa6e10b78de0ff0aa423e1fa6e8bddc203c73c3ae2d9ca55210fd572dc5dc703f73e3c0ff8bdd9c07cdd3e10a2c452aafbb1d4f0838562eb190e7de910e6e709dc87676395031a215c52cd541f8d4f7d1966cf0d11b4fa8f958cf33e8831f0e899d74d12b873b49ab)))))))
(br 113
(br 151
(k 7 10 0x9c7107c0f307270a31a491c42c7fd4c024ec0a366eb1c4f36374142a83af49d4d9c0385942126391ae24092e864ea25ee24cfc4322a89422707cc74ba138210c1c2e8a8865d0b8f0050b06a4e2a8600bf8683f7ed4d8bb1e50a18489e2a94091402b380a6a86a201e2c03bfaa47ee19dfdbdc6c03b381b070f3533f2d)
(k 8 15 0xb3a483206dbdcae3f04bf97c809510df92c7048085404be86c3704d4bfae8a10020a1a5d7f234050d2e8a9020d8a824fc0c0b48cfe0e0314cb603cc9e2a60eb217ba6c458b7ac64c7b7cbdcc26f9033e60f3531fe6c1ced27cd4cc29b0d0111623e5bec1c9c6117ba48a68f71a2cb64d86918c8458dee1bda37bc796984068da3e6c71138610c3020e3f227a54bec8d4c54285fe6c3f1229161b7f2d05a3b4f5097b848581a1863cb6087832e050d9f11630c7a789164fc7d480a47431517d40c2fb6a1f0d7f0131))
(br 117
(br 151
(k 6 8 0x4b89b0b8f136970b24c49a1cba6c54341b06c3a1e64585649c68dcb9f9361143f743959f13e95430ac9f8dd79751)
(k 8 13 0x18b1c087e44b010fc590b1d23c8f0de620b2fb8106f8beb1bcbdc6f8f0108b7f0b1f43c663a9fa23eccb38112c0f23cc5bc0422dfc2c1e3a3e60fc8a20b81973b405aba997a490dea6439585c58620b8f0fc6f0b1b3b01d7f59097631bbf86e7e0635c977f59008581b0eac8308d9bcf83a348752c04cc973192e4b13008a60fb0cf9885ee3f73748b2ded509d24f8dc616395114a23a3759d2efc1b998168a1865496c63e61e1a08b7f970b0618f8123c1a86620588b3e30f48c205c5a3c0d1b970315))
(br 109
(k 8 11 0x4eb32d87fee95d01aa6617718c0700b78720b3f10246e3b80a59591e2fb10f1f6647ad9425625835561c97d856004e5856ddc331c8eb884d3e8e4b4073243430d18b457163e8c272b6ee11a57c215bb8725a36d20644b495904e1b073263c2c2d0a83605c798c1ce43082e3c8f150167e24b144972e1a629e0bafeb235cbafe3f031fc2c510580b3f14b869888b4787e360e15869621f309333b)
(br 123
(br 108
(k 7 10 0x246eb6068240e3618e5496038ff8011d838a41acea603e6eb631802ae5107c0b2df683fcdc1c219b98c344ad89526321e885296125ee68814e8b19ff8d1013f11665eb39a9a205b39d86e6307950a419034b2b)
(br 110
(k 8 13 0x2096f01a090097b9b85b0f16c76121c87feba02284ac5ee52c6508a163c10ecaca10a4ed6683dc258c1a5ee1da84570a58c5b069b88650d498c24bde3fdfec229b91ad163347a46884852c637950053e1cb188a39373f15f50378fc11471ea16133d465ef5e0e48a7fe68f483705804e4fc43cc5b6581a1f892e2f7403dcadd71603a99d83b09148c61b424798120d30b9b2c0d30ad9da0d3b2f767)
(k 8 12 0xeaa2b391d24b037d0c67fe268ecfc4971a5180c5b1d97d42f7afd128476561d8c652ef2a02c73a202c73a39e646845032e8e744018efb54210e063bd15d630fa3eae8e745bcffc3e872eebee058c61f3204b5c39c1285841b3e914bfb872f7d1e927c2fb83953463b3448a06c601807a204afb9bca8ae01005bc0722c0e3201370562f703f584058c512b95254878c26639379f3f1ab)))
(br 125
(k 7 12 0x1f8e410e961a1e06948b672562583f6395030fa16868780d0f0e9c80ffd8f443a5239c100d0f17a1a53a20f98e4768c0f1f82a3f05ee1a520f05ca83b53034bdd9c72560266c296318e7c1d95f482b1f31d192a23f05824fc574d40e8683a7d07654a431ca81afa1e0356c011dc1c6c5511837731d8f3971)
(br 127
(k 8 12 0x2bdd0d8c21561f063c4ba10c20e097297b88f0fd18a8c2d2a8a93f18b072728417b839382f77d35ce48f508bde3f57d48f1f4bdd42ff6308b47d2f7026842f70de36687c127af1d2fa18c246c721e6e25098ca11fb558c22b3fd8c24783b3c584e2f7034c71e04d08f85eea10b6ae22d6cdc2d17b84d482d17b848325b0eabdabe9422f706e092f77fb01a092daf00406a31586f048096c870c8691b3a580d37059c8094b024fc423578520d1762d9e343f11d513532c0340e2c2d8187b80d530d62f24b406969540d610fa8da93b5447317ba2d6c406ab8252c4f46a897b84f55468727d710720d37031b69)
(k 6 9 0xd92c03a2ea4963e87fecec1174b456766a1d86e9a00bbb44009b8fc75c42b3a5741de8b88374b3a497a2d2158120bbd154153fad82cd44b2540d7d2d699703))))))))
(br 118
(br 103
(k 8 15 0x3616c026f163080ff5e80ab916822b916832aa6198b6fe290c4fe2906d1666ce07a8b6fefac65b867a20dce88cd13517c17ba581b8b1f5d90361f6e518d3eb67ee0bdd2c094e8db9863188c69db54b295157aa707d46fb47cc07de489fad943ee807fdbe483dd4ab621cfe4b7d11ac58ed3041e1cc117cdb8dbe8957492cccc106d32672e2282f7d976a5878e9b76f9bf476db97c82b38680dc903483ba3b5154f1601f63b0e0a4820a3e8edb8d12920de8d9f80f752868820fa87fc354c0f19c587e411ae3a956fd254415f9eb1b39)
(k 7 11 0xfc1d0d3d1c80b589e96226320e93219003ae3a7a133312a3e6991580f57ddd000a7bfeaae084f990e40095cad3f5c0d23e5ae563e63a1e03d04458b60da0ca87b18188a828961e188cc1e3e60142c623329c3e5434412c44cfc2081c3fc1607bb24342c724bfc05f583dfb40ff63836962c0f2f7041050b1980ee95ba8c3c6d3c410e80d209f88989607083165b350f3923))
(br 66
(br 109
(k 7 11 0x2998c10f50f0e46e9557e4555ff331ff41fa0b28d821afe195d0a7612d9fc8bf22daff83d61caa19030410fc113cc91e094588f150171e1206c2c1cbec610c20e3639b240f1e039862c043903fd1a1e01d1f02430b411974e5387da5610ca65962947d40f0e6a1a3e8c235a75b23)
(k 8 14 0x7f91f10a65574d41e174414d05f3a25d1f13508b2fb2db2c6c9f892c7e69c1f8ba40d20a5ee9d24bcb0fc43f1afb16f3c2dcb81a5b4b0bf6df23fe87d9f897c8f88a32a6a1e460a69c30d383e6990b63e22d9072c8cd43e34324e6d1bd4500f983d7045b2081a9647a25d45087e90b6fa31afba59181b8ca599879a81f9611fd807b0c5c38097f0a8c2660f5b3947630ada2d38180fc4bed2a462a08bbaba5207cd331a1a918114be43f2961ea034fc4af34b23dd0f015bd02b320e36036f47f070b12a1a41451cc8ba72c4fa20c3eeb0818282fb23148e9dd3b8469a3222d544aae9a86105dd033d))
(br 92
(k 7 11 0x158469a1f107a461e998e97a5887f201bd6b92a4ba545664460a03adcf42e9350f7a4a976de9c0c39518878b2dd3843c5d397a81f5ed519585ea0e5cc731b2dd7db81d80ae80c5d1907a83f858c80e644f230713)
(br 209
(br 103
(k 8 13 0x265aaf4725b8ffd14d414ddbd29701fd297b57d03b1a97bd074e42b235de0ebd0069ff99e8876dc6dc429817162de2ed5f48fbd1857a71db882319f838d83f4145050a6a50dc3fc355bd0807adb958d6d5f43b61cacef0347f0e0e03db8d8ba8a35e34bb7a7a06a3f2e50d3241f3c60ec3f21a05eaba13931e2c8ec7fc938c3e54cb7234bb7a361147d44105f187f1d2f50265d87618b034a547a2c0ff0dc7d7b4d43503ea1b0ec2bd5ba7)
(k 8 13 0x37ae3a03e26a46138ea284c998e8a4142302b1f96ecc974a446a68c8520075ccc74f41b539625d17454b50d69c2c8c5ad880e363211a36a7d717e4324680d8998e44c13014351f1133d2261d01f886919a874ed5ba8c0e276afa1ae0e266083e63ae21b83e68d41051b0659f891a34d4e40348cd42f505f6cb233527450740cc047ce3419b081a8b2f50fc4012b8ef180ff868fab63e2cb3523a70f))
(br 222
(br 14
(k 8 12 0xa7290c8741747c49a46138ea284fdd06534330648c74f42908c741453c691a16cd54e463e202ee80a1ca85c45ba71d0f104539a868463f908e1caa9914496331e13f47d4e77d1841dd07447d2a30703cbb6e361988c11d387ad89809ed3086a72d3869da1c46afa39538686aa7e3a101363610d54e1a034d7b56ca71154e63950037a008d7b4271a39bb49c2da686e410f3929e8419048a79f1bca8523b9729d2c7abb1e518a787e31cd843d026731f04fbdc41c715394e4f7a028b74e27eacc5b0fb71b71b03)
(k 8 15 0x3a7a5202474ce640023a4e8a05074f400998647226ba09d140a0c9e8356ea9e1cdd1d2d899180e45047ba0a2642f51f31d71234474e065331a2d86482466a064be41ea0e86aa7872301c9fab799130f013da610a4a7330edcafe1a8c868ed29d8c340d20f1d080104d8d844d808273e630d06e6bdab65091c0fd866ffe1e98d7d4344731df9cc7c1885466e2004cc0f63354b06aba27bd066127687d6e9c7693832295d45184b61aa29cc79de38b65846c93f7bc1c1c5bc5de0e3e947de3f663894fc62094e1ac21e9544e0f0e0fc731f0ff25c41504d382a052293de94e688663ae205b71b03))
(k 7 13 0x1e8e81fccb874031a2639d70a41d33990147a29c73160c8e63c4d7415055742d8b61a26623914e26664635c4c6b8eb88141303fc5ee0d2312aa2398d350740d2d9183e71b4e1e30992121e992731dbe9143ba70d184710bdcd4262384e9c3407ed5b024388d5f472a70da10f48e4b8f47c051ede8e4c91d96e9e3c3d0f40f357d09d147205b8c5ea61a78b03)))))))))))))
(br 156
(br 127
(br 112
(br 99
(br 89
(br 122
(k 7 11 0xefcd0bf4eec2105842f51ca3669074d3eecb6c6c9fc80d2f5038092fb61873a40d03812c25f6d25a1427f6121090422de690812fb558494a22048ae17db7f28098682c39e394cb9e691ca425ea07a841c3008457d4115161c7)
(br 164
(k 7 9 0x678560be782f0e1203b7815a1a085ea12111938c0908a98deea3880e20f1ec87f65686067646507f6861a56fe6bf6088877110a5eae3d9044539e127ea0866e310d0de4f1c302edea86121886c2fac9b98935f5171161)
(br 178
(k 7 10 0x710442d432b0441728a1ec9b22b888872d044adb37eb3f215f0c75510aee6474314c4418c090c3ac988cfc862086054418ba94c4415bea34d995437f35fb1021f19b1b9a2ef0476e4c04366547e4e16cf781f34a95ed8d2872d0fe25f62ff1b61f1172b8f99741fe796ac112fb95c761)
(k 8 13 0x950dc61112fb065572b15c4341d910e5a20b04ae952b0ae4108dfa8042f560b0e78fc68e2209580e4108e7842110388683b2045767e4211bc4429573f50420732d05f47101c2241d9955fb32c08b7ae9b21fd0c882defa02a6036170bd5bc05042f537908008be5808f4b525f602de0e1442e121bc86040fe3b62ff6c97de38172897de7c28e1efab102bf20bf39e2e17db797f808011b61801e9174161ad))))
(br 80
(k 7 10 0xf8de69d2951f8b28620503fa5b1f1030d2b1040a1b904220b03e3031a10938cdc4e8181434032104baf84a9884430d572f50b6ca089078c1bad869a84a9076411289fd8d8434106848822f90185c29cbab8832a162d4361ab60250c298d8881bad2d54ce51f016f07)
(br 116
(k 6 9 0x33c6a8d1b23f23496b3d4c4ae38bd474a547e2c30e01b48349be59cb4d434187647e438c7fcd46171c39686235cfa1)
(br 179
(k 6 9 0x5d4681206b0cf8850fb838344301c6c21619f950841f07370fc41f8bb8d5772a09a9e13951f8c6a084d770071b05a6c680d1f13597)
(br 188
(k 7 12 0xe9070bec7fa33c1eb4388bf41d4c438386bb834f0bb8b41fd839a5340f897d9424f4dcf1a437aa57bc3350445341d7ec2d3671c21882220e9a17de7bfe89ea106c3e88c22b134748fff7b2c1eeccf10e5a208055f642b05104a1951c7b207a8827f656bf60b47c07a1874d8d)
(k 7 11 0xd25acf15c229ba2284c39e77a85341934969a8111ba6dd83f1ef0fc5dc4a9a8161107bb0340d3087c93ce937a541f44269d26bde0380ea617da78010730d680e690d771bf443710dbeecbf51c039de35614f01c9f0886a12c2088278e841ad092ad11a8680d35022c20dd14f471342fb26e884b96869a82bb992a22a14d8d1f87))))))
(br 91
(k 7 16 0x5881bc873e09671c44fa2cd27cde020ebee2bbbc563e9383fb570fec1eecbec01f449ca1bb0ae91330bd40e4f1a9a56a54d121df49c08c8a563408b78d7d3760a0bed1ad10f88fec1f13ff91044375b0dcbecefab952efa4c7970301f92b3fb1d29205ef2ec2f94a922671a22a1cacb4d40507f6061fdddb880d950d63e65aba5bd6851a36d7ec6a01ad2b4b)
(br 123
(k 8 13 0x5131599e0dea60d1f32e87e20f98f8db8a1db3797d94250e2d895a583eecab9a2b1072692f041f12086e5b87c42e5441e909d424e8cc364420b7a8d90d508f8a58184b9b37828828d63e27e6951bc82962083fb414bcf77fd09cffa4a8dc82a207c52a6e6ca0d88e9030dc820a577d11fa323594212413fb009a1d9cb4b8f10840e4fab9d250965bc9613a21f8a54096f1f436822841a12658d6433fb414b6fbbb)
(br 139
(k 7 10 0x5be083f76347044377dd8021101eb82831a9a5d9a92a21844650d6deb9ae98d1beecac17c888fe5562c50c22560881ea831a044126ca0a1dde0a588d1fb91bb2a1410ff2bb2227e740d911b942832a4e8dead950a0a44bb37e92ece3668d7b6e92b0d62f90d246b43f95dc74b03)
(br 179
(k 7 10 0x954b0ac4c2297d8fec111ba7cfcc113f12b4ba960fecac4e26e397656ec1a80b97072d03fa69d919958164e03e65ac20b1047f4d20b1a01e552e039b80e119f11a5f203d8aed04210684421c6a0a58414d25cc4d917c8124527075ff0347e2372365c4f087b31a822e843d98d4b0f5c1)
(k 8 12 0x111144508a589657824086e41451052215b1d2c440c113a4ac11058d0ac338fedc456c7bb3a6341b53895bb1057dc1c9731011adbb36635340af36b49e1b86e224195366352f050c1303fb3e6b014be634366c46525c826f1ba90711cc417cd4a6e08ba25f051b6204e5c0d911f12c45b0feb1df51bd2061586f271bcac4c19e887c4c71678eba960625cb443b2c934f9fc96828b64e1b296d2872b8d1f301))))))
(br 161
(br 178
(br 159
(k 5 7 0xac145fcc8981d666947dc61229a405389a6fc5c690103)
(br 187
(k 8 12 0x17c8e3321399226923482247710306adfa2647c4999d1fb19a220dcecf86a2fe889333a0f9a675c0c9d490560a4680da4348ac7c5eae362348d4691a8b4ff41f66da9c62f5158d43dc6917a8d456e3c29ea0566a1ac7cdc474a31ac6849190ea644c35348190fb71031320eafaeb8364fdf8882e99ae2f92e9da5d030744cb58f880663a9c1f3031dd75f51271a05003d717f4be5bf41feafeb58e8883a4b16b9adf634c711a9fec7b7e8d71d758117)
(br 203
(k 7 12 0x4505fb96d8ae957e661a76c12dc8aefc44470dc492e9d3af866b1ad3e47330317e8a4fa4ccc16bcab139569628e9c2b19b4818ea6d8acdcd415a293c41d4999869db1db277e220ae622926660d2074a3e336095321aeb8e95e08bb818af1a8c844dcb9538871d712e49c30d1b56ae948d06e3ea73881aacb927bf8f)
(k 7 12 0x4fa7c9284e9ffac40c3a81b982627cac40e6c644f92a641f700d1dcc5fa3858ef84d1c663c4422a7c924349c6957f3203ef4a3e647a7c8114726d1e05a599d36b014d30306a07e4261de158829fbcc8718f1a86b1a6b89847b8eb86a660632478e903098175cab0199a4e18499b0d26173a31149e20a1591a139b0d26173a31be224505a551))))
(br 172
(k 8 12 0x12d189296468284a4902d865919031d4220cac83249c323ce3308c39b464682a896a7113e3fa079aa44c898fb7dc808ea112c83249c311bbe518929605cd514f13ff03a25ab19a01029595b4626002fab238d68181ee13c68d863784c300fedc8fe1a4866e1b8e8c278f30ced59031904c2489a59c609e6d183fa6118734154413778266681dc9c409dc85eae29ea03621844c010331)
(br 175
(k 8 13 0xba32256b84e6d9ab986a713349e3c74610c8990f109e8dcc0cd3c789a2b358d1bc954fa886a4fc78c8518f18cc898d23506c8569f18fb8d2159a8313fb11e1e2355d9911e1e2350f50d52a0789c7475c5c0c20959a2068d03a0317d730cbf9f0fb9c676b8d7c49fd323e148f4119a5e63a2f322347e41ff818d614ed5b17fd8e3a4a38c37322278cc24fb7f369476ef85a88299a03e65f1cd1b04fb53c1b0035c828bf1d684e2b02ee2271d1bc3a136e45732264f856fa0bcc5d7e341fe8bfbdb7e66ad87f4271b031f01)
(k 8 13 0x1ac74136f37e30a571e38f0a14d2374cbccb22b40c6ac205e6e746355106b5a59370351fb9026e35a61d086b1b1e66bb5c62b78cdc04ee51a271f56c797263c689e24046419b1a270b8f00b808f86b010d45d67b4dc69c689d9b1230cd71a05dac051ae1d6b0ad8edc3359866b4909fed2f3007db86320db0ca96b38d4abf1c61e216114740624c68cc78b8dfed102df1d2a6373471c788a0b4a04f4b6f7ed04c3a54c6f1979a89da46f188f2cdcab75c35c691ad703a90141))))
(br 140
(br 110
(k 8 11 0x46824c8fed842e76c5a46d20fd8954a2b5b04e4a1c61661a1230b57208a7c2e1686918fc38bee119f88c25b0249a530bbb02d272505d3e0d23871ecbee35c224a046548ea423c3184b7765fa8e09c0a4a049847b4a85dd87e205c2c0d61970833206905a40d612b482172a4607ce8c0a779383e63f121c417fd99231d51104298348da406d095c6550838564905c1a468286528aea64ca78b9412ee85242ba66b4ed328d7c74256121445701071ac47df00c5c446b0ba086695d693c242d5180f9a3db0d6109a2b8d0aeb4db0d5b4b)
(br 108
(k 8 11 0xb6188bf6e54dd315a3eb98fbb3a664852017307d43eb65aa12b0a12b092bd8ecf5c81b992295a099e2b8371256b6ca13f1ca1af26493721a265dc5b07cb7a8fa5122ac8a6362ba796669ec8575b652b0b6163d888365b57cf016f7739a1da16659910e17520686e011d2d8f83fb43aa4940b2324a38cdef1dd947b3bcca3a860bf4efa6295dd94244f337bc2d441127c82922ae644d7d7b1f5b23eb28b5de11f2a78d86577a888209089dea33227c440ba7fbccaa228a382c4d37234507)
(k 8 13 0x1196b1c34c7b905700d88ae014bc70ae96471a1c6614bb9097da610b41d3c6cd88ae971a56038617b0e888fa8206b481b07309620071d2da634111ae3a537d15c1f880ad81c821188c69da073b43dce376ec9c62296c17da5a2b9da82ca2084402c35a0dc1c0b22a084684ac145ce38870d2301c56264a94325d476407e9c13659e0220dcd03dbf080df783d199aed0681df48d3eac28db984059452430a891838510711d58db43288820d23065cb0cbb3328293720581f351118280e65a0a4d18412d8fe80a3a208227681f2c2020499aa21b074f01c821105992b13)))
(br 175
(br 91
(br 121
(k 6 8 0x4aa7a92a8e96d2308ac6111c2ee42386ae5a40c37a993c5627db4414d4071631e69ea0d4bf4b35cd882d07875f0bf43e4351a3807e141cb407e57d27)
(k 8 11 0xdc961d0749c5c81ab96f304a589606ca818462be3c6b486700834b7c8d3673f2a060b41d724e0de2b725c79a7a86e1ea1fc41fe54b472b050467e22b8a60e2118486632a1f88ce1f911ca9b88a568d8ae3ede37aac3fb4781ea5f20656a841a46960688701ddc3405539501c9c75c413c6814453f103243a506486a72a0291429a7ea48e438bca9b8571f22b78874707cd3e13b79a89142377be8e87116d28a1234d278e1169183ae203d1a985f533a7a83d4a3472b4b35))
(br 84
(br 118
(k 6 8 0x10a0620918e6071d0d43e61004c141e3b912a460e95a783a0fc6e43a608c6548c4c83d43e62e074963e66185d332a4601030d)
(k 8 12 0x95b92301cc21861c43b08fdc819ae990349507a8f9dc5fa465638c051fb95186f6f90e8860fb992b1301a5615ae4b915868f83e9dc7446f646933824a9348c0ff76614753c1c9c5186839dcf69b6870d1f03ae6118fcf180da53bc331fbf0e61aeec34e065ae99131332a31c3d5329606144851fb913843c29dd7c7cc75c415f08c49a2981fe512bf68e6df611078ce11894c34bf45b1cd84412d838a61ace11d84470d2878dac258ffc5c62092940ee34d07d41f50d1078c0b07538535))
(br 70
(br 174
(k 6 9 0x2ac6a38aac6b0e5688e1aee0cc7efc09d69466194403723e4210e1c43518fa87f4a107f9a9323a9ad8e34f28020696351f2b)
(br 166
(k 6 10 0x7cddc9c07f86c3ec1f21b99585e24f5aec84e0f9581f2bb5e50421aa9d199a06f374c0fc294c27c29dc6cff49fbc14e649c532ba103e421fe9f54c1f2b71)
(k 8 13 0x2e6fcb91f00095ab8d82713a60756dcc8e9edcd1e10dcd1e6e16a6abe61895c7d457145cf4d4c312bb4c6381b480199e39c47c3110d5caefc5b15cb63a07e41f3a607c8fcf8dcef69ae5ec04340303e4f4b2b1a870cc9589834958f8d49e4689c2b1fd1a93f4d7ec3506d3c0d9585e2a64fd30ac9e0086aa2a76bb20214b2b1f2780d1fd27e981593f7cbf591b1042795a586daf28210fae835a35314c34ab4f224361086d3fc592786cff49fbc195f80b518f0de3ea1f2112c561892c0a355189b9cd)))
(br 56
(br 99
(k 8 14 0xd485070b57d07547b4c29e07d4ac6a0d83835b938f1836c35a42856c21050ae2a7e3a134c7107d6e49f0bc436e627c90c02afa7da23942de66f4f882a117e302f6a0745d3e8e1b07530f61bcab7e84f11d3d8dc0c4ca3b798de60fb818d8f614cbcc4f1434114d86278a88eab902389a64c27a85729e22fa8bce4c74617b255721fd3707f5045c0c5fe49eb7e1b0423a41e3075ce430d838a22b619f07dc24c05070c5cf694d5dbc7c17e99cd230c8e06578fdd300c693fd8ea543f3c20dcac9e768966f4a2ba3efc5c34c99ecbf9f3134c1a9feb4fbc0edbb886257b9530d)
(k 8 14 0x172565d012b86931f90f54c8295a584e0c944d6ec37a652c271add8ba0ca58df20287dccdc8020f51bf5c6f258cd18981ea194c81ea34ccc982e6e0f9a64333e158d38e2703d5320a831a06a821aa5b5c5c0ba08e2964781dee64298ff23e824cbd85634e3a652c040c2694c7d430d45f5c016e415caae44ee2e68f09c277107990e3c607308e31fa3991c21f19869442bea15cd6148d1ab4a8871a309ce31e38838270f9158c2715cd29c60753351900d2993f674c2709f4fbcc20bfe5dc32bda8bfe8e20a7d4467cc9744f52f97c8d285b11fb91c60d2985f23f722771011d))
(br 63
(br 97
(k 7 13 0x9442e1a9dae366dc80217af77fb348de6d646ae49eee4489a4f01d4c5c4d2794c6c075115c2e5115d121798b944a70dd7bbfd802176b34dfbec94e510d451b929ebddfecee146e51ad29ea098a728dcb88a7b913f41c9f044b22a9ca210c03625cd38170087ec496a728c7fbfd80fd1f0d946144f4694e51b96909c07713094e51b9775f)
(k 8 12 0xfc91a3406035444c035a48c698d07e402539a48c0c1906c044e4c0d058026b0ff0641f723008d91a0d43d40c5b06804014781e148c5cdc1aa9c8c1b0589b78261f496020625a9c0700ee5f48dec518987d01014d2a31a03c4e21ea27a836fa02060d94c0fea895cbcc0fe980f71b2a735341b2fe8bcd4c0429858ae9f237995d450c37e8bcf34530fe8a27db9134a79abe614d9cd31e61a9a6d41a81df6145c8c0fe57246e232c1b28a683938a20113c141))
(k 8 13 0x38d8e2274500c03608e83b323ee0c67c0dafda1c8a5e614e579a594f3f83562091e059f03d700b1a02819bc52d580d2c3d45c37e0a3413d2f04711dd704f821d46cca189627eaf040f9a0c68f60604ee2bfe13ee75c7404a3349c4508789c6ac29d19a8c842afcdc8575f9ab2ae5413d5c242dca80c1a87da1c9f57269624d3e025b1861b4fab6f10c3fa5487ee401218bcd522f88be68c126e68faa7b95f319ab92fd19a964f03b39a63cccb2a436268fe687f41fb98509c0a5cd394a5335034a6d36a820971fe6aa729ddc711f4d6144f691d23))))))
(br 91
(br 210
(k 8 12 0x12a4b31da40d2ce8c0d46ae5a40c3b97e9f47488f861c3e83f73c61a34fab1464287035dc05caba496064a8035a3a21f443f1b732d469635c8a3f10d77114ee4d0361c511bc0485f48dc4210684227f2e68092d885942d95c512165cdcf03e5fa08596c6e4091448421d88defaae5ea0f6a21f2fd285ca2d38d88437b0bd4fe2e2fa0e016e41a0355c425ea07f87fa5a21aa6841e1c9c15ccb42d084834518b52c0115e15bfc42becfd83a980b2914c70a7f87fd9742121c4caa137004242751074d0fa4b0906a780b2928424c2e30270fc29694a1b87cd0838a17d06209852d0d8735)
(br 196
(k 8 13 0x12cc7690310db90351ab9690307f51a6da8d3eac2d3b81f31db13a496568e89a465fe268b421a310e46fa3ee21421acdb3134ca108fb373c2ff034cb621fb90244247aa40d43572f52cc2f54d4393ced67b2807eab8dd0e844f6789f664d1bd47e30e5a10f45767707df5c41c9c430f88fc4964501c1eaab8702cae2b8ddf426a1cdfe5a962b82c271683a8c68ae10d5ced529942df43eabda8ed17aab8ed32be85d49140706e0e5e2650860e61a514cbd544328581737288389ec28e5fe309ac2383a8817072d9b8d25b571f35)
(br 203
(br 166
(k 7 11 0x114ac13cb4ad1ad22fd91b0e3263cc3f10e92dfec2be54fab0bf687229fd88a87285f48c50f08c3469614f844f0354e8fbc06857931e6cb2d969a82ff2323ccb67f619efa462fd9fdb295243a123c2f52a4869e5490e1f4c7d079966eecbca074cc354315cfc47d1f12d2701dad0fc49d34ad2b0b61aee2b845e9375371)
(k 7 11 0x2c815483538f1836c2160e6c352ae020e2271ac7858caed03b624bbf572901b2723d3c2c4f5707d652700c96e23e92cd684246b00a3c35430a2dfa4f0052cc41a8488ed6219bd091e0d65c1fb3725a1ab86809ed0364f1e328351f0d4692b38a586ab8351a4d30b6bcd5643fda0adc401691a869b83725ab5c42b35615b))
(br 106
(k 5 9 0xa16103807211580eb9774f51deddc46a12c3105ca91866d71d4f)
(k 8 12 0x2781c6b0dc0e020097e8f8168a1086a9e3703a88572b0a256d2146944f15809a8d60128b8a5966693fe86a109ddc52c8a1a89d44710dcd471348d8421b0d4dc06804ac1d4450b88372b35450ae56278acd43797e97e215f5114decee2769bda52e3cd3d41ab0816a1e30b6d64300e7ee16360439a0727075c461718340e6aa2255c4a12842cd5147ec6b4ca544acc89eb94b69254f669033a4934b0e8530b18cab88d14ca1aec9c010681ab64c80cde10caca72a0e6a8e3344f072707dc6298841dc4d3718b61a76b8d340e83a781a0753357d)))))
(br 84
(br 203
(br 110
(k 7 11 0x43914ac0a01d4c9e07e5acad2c3dba61c1f3a73e9145d50819330d4b030513f94903482288596c7cc419902c1f341198d0242b8dca20e2784c281bc3ec7c5960e020dc7d6c9505f6408243ed2d2a062b93fc324a8fc5be47c45721c1f6c3721a25a544d65da89acbe92343ea1e880fb1f3f1b94123)
(k 8 12 0x37a8f981bae1d01a4f4b23083720dac4118f88ae669620a286818c2070c46e570d1f572a14101c5720aa4fa104be4411f351b98d18452308d76be3410cc1c20c08695828662287a8051986eb86402c82023e605904663409284a6825b0d33fa07cda76c5b770ae61730b66e310fc55ebe1c348e9c3a496dea20893527f21f125499e9d7030b92f9190fc57ea28dca5664ad5ceb8e315c0f9f29ea144fe5a20f335c057c1f886a84bd47cc75c44cb281a3ea2d8025bed0ae3ea2d95ebc34ac5733d042647407664cdc868f82357086a6825ea3e9bd44386e414d8d2a40c431d3f908c331d3f11f41d511f10727))
(br 196
(br 110
(k 7 11 0xdca20388a510d3100e161443584b72e1b8961240d640d5087d8470f5e032062591d0892192886d28b921c7c48d3c24451942c2f541087234f508496c5b05816a20e9a284248204851af412f502428b58bd5078c511467469570d06e320b0753)
(k 8 11 0x16614d46e407308310d1f506e420dc83ee2330c6435a40c0738c59bbb084fd066cddc9a0f4606101b119284244e8c47c9d472886962329da02fa5141b9132e41f64d01d72ee2665487ad146e4439457c512f51f31d1f474a9b7f819bb259f43ec014d2b41a2a407b449a18703711942bf68347d4cf0149d2b8c6cc347c1886813420683e6232484ab8b22ba7a097a8322bd4801571b8f85e21f068dd1c571b087b126c6b044d1d510727))
(k 7 11 0x3986fb401e1a3c021a06a46124c8624618a186d085b0d425945b008037309ed2b45153049bc096be30b00200f69480fb8047d956c5f12f8627c9891804a20af5c9723430d570a21a0116c2897e86ae1bc2004a21b2e10e8425842b13c0d03691ec234f2700c771d710370097e8f8018f30057d2c118f880df44a9180d768e02ca4020d513507)))
(br 189
(br 70
(k 8 13 0x9f20b13f1b5202c2e3e2330560ebe8f8837aba599da81bc7c55c5c7c5d468f63e2049bd2ea47cc0409f14742b8e9eeec955d23438caddafc815decad2c4f9b856f7761b83fa619f8d0240d57184652be69082f91f15d9141c747cd443fb2ec27bfb8fec663a6a3842e3abbab0ae43bb042d654ab80e0d4301c2b8e8aef61a2e152aef61d014b2b1861a11c6e1a2e0103d70a21606c2c2b30d0848278930ad81895d08684e30b367e4d24206c2c450d848e22b18a3a4ea20f3201dc495353a4bb4a8363e24537030bb4f1a30853216511ca21bc7c4874e022883c437289a8274571071d19)
(k 7 10 0x3a0e92c6f8f119aa47cc57074d41dab07dc1d058081eb813858c51ca101c121636138c516640901e2711d0b190844f90912a10d3100453f18e20f1e61004842c10e7e5c1f15d8cc9f4395002171f10350c74068fb8052d5c075086aa7972ec8bd2538168a3a10dbca1174b0923))
(br 108
(k 6 10 0x2090e3c310d06c266443dc8bd40e21d5c43074f012fa6a038841a41086be128a46058deae1beec25240b07c36ae0f86d04cd17a87c840dec995de710701)
(k 8 12 0x20804c711ab8ae41051840b1f506e46cd1b4861a10ca32ac87c841700a08655909b90f1030e30fdb900fbb9e91f9037b3463a42ce9197d2546171d684e8c8041f43b125dc8e80da33b8ae718bd4241afa46e204110dcac8ae09a10f100243a505c32437f90bd4a56121c43c786e20595c7fe2be08bb5909492a53a4e808c111a08250d3eac470c20db932c8e1ca311a28ae0d0a15f279184be824d084806df19a462e820270c3ee4916c122e19808412343574b35)))))))))
(br 167
(br 166
(br 192
(br 175
(k 8 12 0x233f85c1413a284dbcc0300c5cdc05c8d1402e5e607320d96a2e460a00c6c4d042f2283fc096a2e460a009fc5fd1fe048c4dbc1f505c7efde5d14ab5793bc6d7a660fb85c430b8fa9745710c3ee3606c8e3ee0d9fbe685fbc8c71348cc18bb17fc5f24afe17985f62b8fa827cdef3f72e8183ea3b9f53cb534de9422bb342f6af22a55ccf1b0b81b4ffcdef237b294816f83fc2e8a07de96f4cd08c7dc8605f12369149fe9ffc5d1c7f0c829730b95d9a47526f881179c7ab343eebe21fa8ff44f1179e9d49d46c0db348c11979c4be46f9fa9482f3233f8042eae3884f232d69b53d)
(k 8 11 0x438f1b857a90d8083d2b928ae4649090243ee048c8ba0215c042366952ae1206c063cbed42d77c040cac9be031e06452e66e03b46ca69ad42f004ef1fb7965cd0903a120bea57a5abc80abaf8cd8f0321f721b99b8166a47d56a02af0a0482181049281d90ac8a42046c0c24fdc5912e063d097f335be17de45fbd1eea55c040e8dd1421831e8cba82c8188a13bc8075ee3e24307fa36b5a30bd3fd732cb8ca63c01a080ff451937104b21fed45fbd20c7a7ba9015717))
(br 164
(k 8 12 0x2b237b08857970be2f1114d850326e4d9d43997af84b285e61798cc5c23ba85c441d48f2643732bc47a51761e30797300f1af7917e314a737922a1819df079295f1717d49ee24ea90c3d8f5345e52e68f1e2c84941c98870a82032b31e549648683be10de485b5094464921a16a55ca55a90643819eea435119ed1c1df587629a50a4776a0f92a5c70af22fda07888108bc8280f113c3d78af050788110f9216bc9c42a7babdc534491c2f23949cb48d3c3de28875e831da12611710212ea3a8bcc8622560a4114d984fdc3ee432502411617f02524612063c8310c5e67a22205d5362f309232f1b)
(br 136
(br 188
(k 7 8 0x47856c20989c6917790243d193dba87b099180a7b3481ea80a13086172341056061fe91bd84e13bb8acf44409814cc4d80819021d10d36024126d1e3b9f5857c4012082f33d113fd232f)
(k 8 13 0xcf48fa8221180e06d5d44717d3d4810bf4c8609fe3fd732d5ea39788bd3c8b85e865e84ea33fd38a3d2c788617c5c044f13c8d01c3d485e28e3d8192d129ea88277734cad15d43fcb52f46a795f043922c8ae036a13cb43fcd32f1750121fe2216cb5a60140f7cafaa03fcbd38d283e5a63f204964320f9095aba63a16ad4e2b65a96a1fe028f4237ba50117ed184515e987147503e4447e4431b8eaa2611c424743a8448dbc02b497a6a30958c25e01b88bf18420246e56ed2fbc83d773c8a23718404945c399383d19048a3021ecb6fdcac7b4f064191fb4080485d404804cc7f008181217232f65))
(br 122
(br 99
(k 8 15 0x28e680449fe9a5e30a2887f9682f13543fd474ccd1cc7d4510ff610e6a2409ce73a9796502441d48c3023088bb811cd2a66d04cd30b4e3c6c0919c56ea0bf663c17398ca3c8b7946d849b26c3ee3614825cc1117ed0bc14806a45104c0bc9ca0911cdb521461328ea091cc2fdb6afa32a3c9bb525cf63dcd512141f56121404f28f608a044f6736d415bd88626caf29f211f0aed2d0274c335e5059404cd812ea8f7686f90ff9a5448309cdb5c9000b0dae682e51238732db5ed1dd1e324bc544d91342e5b6b0a548ee8e40a8b28ee54a3c22bfe20a0594112f31b3fd)
(k 7 11 0x1443d1101226feba08fda4e131e99a75768287a1eb7c4c177b310b4761b86e220a524a04474168e9e9261d128511d118d1441b2888851c9093141ea0d9280c1998521f1354cd26cde02f2260027e336149b85a133d2549))
(br 108
(br 199
(k 6 10 0x7f1feec0e9edfc0c033785e21b3285f2311f520d74143101bd9287705d760c640f75213595e4957c04934b5a7aa16aff47717e98655f23a6c291a1f11a2f6411b818de37251749)
(k 8 14 0x24c6573251cd2a28898a24a3984ccd257f1d31cd2a5e928b851133d9888505b0fdb4a1a70b1eed2f11da75808dde48a51654d3b41fe17dcc4517651443db2bc8068b9a1202574091d0af1d090fb04c8f0ec98eae60b95f9a3360c17af1d09db17cea42668f3da0486e0917025d594ac4293fe9466f79da5a5e21b84579092882b752ff283c59537240300c228ea68178b4d9a223626f68931f2b26144a4325893445cc75008239e94864031e02e527aa20cd295d24cbe4867a224a02b17e99346c4410c02ee2fb11e5363c116aa889875193b4eacd110634a650121df))
(br 101
(k 8 11 0x334ca02065d433017d3b402768061c2080bed48290cba9520c846d7b430d28ed8504dcb9b6a20b280bc82220866222e4310524750f4446461184138fbf900c92820236044cc3d291042d3d418ca885628c56036a268acedb57d0dfecd3b19a028f04dcd010066fb6d41b9580242caf23a9060c8f5d7340cbaef852348c8ba8e484a5125c2e4b80818648f1c50f52208d9440bb28de41b5794959)
(k 7 12 0x3bc149437898fe179282dd80d994bcac3fbd8789c43d8dc95ae0a060660c5d874bd060a6f9bc4c013a8440dba8655abc9023645cd090f602191ec7b6f34b92f262f1e1145cdc0c478247e336048f31ef604e3dbc8537845031737495d)))))))
(br 190
(br 136
(k 8 12 0x3d08cbc710fd0e226388acf75c7b07b7395359bc4e8c094768cba4c8f4331737922d56b2b05e26451e8130108b787a4517233505e79db5182f97710247b11064466e56389aa112b31c465e3607afeea1e8882fc726c8cdfa4f13ab087a7117c78b817e3c287a7b1748832548083d0900bfbab5818820b86c040b8888f088b922d6408446c040c0ba081b0bc082e1ba901254ea3abd9bc853720889186e510d81125172905)
(br 164
(k 7 11 0x44a3d0a198671e611706ac20760c5f1f263a81b178f29124438f0d81921c2b58030dcca3c5d0419cda3c852f33a892438185e6a0a48d357c3fba91faad600dd45e620de47f41a3cc83b8333170bc388bc8d340bc78bcc0c6c248f0ec179af893c4820a1068e1b9919c78b88e099ec433d41b799067b0a4f53c413019ec17918acf43b83937311)
(br 192
(br 94
(k 7 11 0x3a849d5412a444014293600c86a40301756a88e3b11e3c020f606eb52239a3a83ea0faba97daa1200d3d42f3238fa83f71d2788de9445cc049069419756ab588f2909eaa25920d7f5049d0bf1e1fe9ffc0d1c5fd411117)
(k 8 14 0x1a81444a306923d9519fe811a94d885a38fd31a4852a4468ef4a33a9de680168cdca4288fde14a91fb87edd44f5178af8483a8eb799bc133711731044720888b852110c852198703ea193b790ec3b8f2085e6e2a2669ac2f4f1a05e06209a91822d514829aa2d5e958d51bc444c41041cd031105a30234a1f51d5ac11208bb8be83788d1b54089aa8c1ad1e982f07d5e765467fbde14837888a5bdcff4b4350f88a43d88d1de82e6688819750b8f890a3d9bc468c3d293b5d))
(k 7 14 0x24f36e4ca1ac3cc01bccd947220bc98c828b7fd2afc512b291248548e6922d601856922e820c858bc89aec2125490cd1711294840c1904d2408886a425ea4847d424527ae4211a5066240c1124b78052524822062f7206436170305c21a92890a36931a1229a9703378056f126911703110bcd1e20e6c839311407239a478b8c80a490a5a38f17295d59))))
(br 174
(br 175
(k 7 11 0x3d19091d327885c140bae8be4f40c3d1ae2505038d01483008d4730b829990a0ff1a60269c7e68025f11b10ad22e23e4d46549453e5cc8d3c8f23c0a360d926ea4373a12141fe01ef91e008188540d8828d8751ec053d447218de03620f51c369e2e60f4cca31a92a7b05231ec0f53d0317ad)
(k 7 12 0x20c838d1ec322d4ca7a1e8d81b816f03d250e9ee045c8c4bd48735fd08e2e735f0dc0818263d33ad11e31810a275237b0f2be2a47d734238fa95247650bc814791dab9808026bad0831fb42874648300ea4038115283035f04dfc077c84358040c9200924331a04d24768de1701a919417857917c46c8d3c03ff550a178d88a1b1723ad41))
(br 198
(br 192
(br 172
(k 7 12 0x28c45270bedc236900a571f54ff152220fdaf88100ba8a93fd110ff07508d195e5411b70128100ba8015f398fdc8100d488918fadc8a9115523eb0a2ca044f07c87fba80c9677c7fa91fb8fa9465e2227640840938fac28d24f1418572301bd81f27a237a1253c7b0053dd4164643eebe22c9d4a30181341a7fd9848fd8098f5095074702015f65)
(k 8 12 0x4d859570055f59890027ea730f24eb31e520a2271e825e851593b0b27f3f500c037b17cf74ea47f5709ffdebd04ffef5e9fa9461e81e9d48b51bf4e04d3df0108cfe6f80ab8d9a61bef4d0a2602f3514ffef5c9fa94ae620c65663c44bd1d81159205fcbe7ea4084411593f85ebfa613cb51174d7c8cbd206d4043d419643d5f19215aa13bc8f25e931e05ecabd3f517a4e41d19061f62be587e457329ded98f2fd31b09))
(br 199
(k 8 13 0x136a20a7b04dfc1308414099086f37b0931028cdca89e23a0a524a04851052904dfeec09a4e351d5d0915d2f926d232a262ecfdc5f2d735c953502e092f902654ed760c644da5c41a5dd43a8cc8c48831925c5e3d6c5480a0848929fc91498bf682e7f1b112f54e0ca5636fa0be5fc7b250c9394e4508f19836f320e6c7f975d09002139a56e9ffde1788ad6e761d4123ea44dbdc89522eb8bc6f40108af22f41c9b29081849c48f71e5247a548fe95b214842f00f546fde9354bb40aebd8488d930b806bb2f4149)
(br 122
(k 7 12 0x10a4988e0d228207f8f228c1b5724240ff03fdcc54ba8dfa5f11fec9b7c54bab7c14776a221e48c4d146548325073b9b50be2a3a6462208c92c94719449b579098f005d31104a0a3d29005d31120c249202805e5b5328ae05d3295f108c2254a0422527fa3611869233fd0ae31951f4f246238113fd510ffb9083933f9285183333b024020462726f233c8e0c2f891924bc01756521)
(br 213
(k 8 12 0x32135b12a3d0eb9a4c052f4f494a42489a080658b98bd3d252545eb1130747a9a221149ffde0bc6cc79cf3b05f9e4b8039ebeca0c656f484c509802130ac5e14904890d88a6e9ec80209a08015f216501f23f51110403da009063c01888a74c2100905979420c0482bfa0f4a482111097f84979539443d4ee340105121caa096a2b8fe0b2a3496b262e22015e48528928515a9e8894f6882094f4067f11890950b8cad8794d09a09b626db802bbe987a9b2a498b8887a531e0941428a08754d190a3621ea688ca819750fe9ea22065d4ca015fb721b9)
(k 8 12 0x24e3c854490a26b9c7948734d69893d30b99e9bda34f3c26b9afc7888067b1ee4c9718ca92e913e928622604e345e247c0912fe5a8bc4b539b2e7a6ad91e0bd061123128295b1163c23116fdcf1a6bd892d4bdd38f5f05e2d5ed44bf848067b2054a2f1329fc1ede5973d340101cb801133d9888308822dfb9e08bf8e6eb5f0921012fe208244104a8b57b4410485ebfa1496a12bf1e0bc49ffde14402095f651e41fe3a8fa8beca3c91dc8ea91bd210bf17c79492226c985fd938f41082d624d07b43ca45363d6c3a88d6f7265218dc9)))))
(br 186
(br 134
(br 136
(k 6 9 0x29008f60585004291ec7a022e0149c3d0f40412070a5a1e90a42029ec7a024a3dbc8f63d0dc37230511)
(k 8 13 0x912561504019ff8263db12fc732bd30f4062e221e94852046544b261302e221294b997e0e8beef0a14b9848ae4207a4a524124c260a6c5cc4408806c52e43be39812212f137e49381901925cc05248421103df124062e00643be171dc292b10b9be86f6fdd80a4a4921c0c9c831063203110923e22f913d52fbe422494aeac812210257c39948b84104d295243b51788d61708412ae3eb0a1a9be69050b3be173b0d3be023793c48602b487a52e60f49405032157e3f56983f74f57323571153))
(br 118
(br 94
(k 8 12 0x1ce2423852a2910536cd43fc730fe93eef235a51cc11208a4147957b51cc9ea39c48be27d8a9c1482a8807221fe0520a2980ef80a049be22022e27802030f5731e55ed57cc0ba1694851654e5117106443fc208077cb2016542e231fd166dc014f08d06030a415e6d6bc64a7a8ea911cc462435a51642b118fe883dbb70153ed74c830cd5c23311a8872b08ddc0c292097db2008a51cdb35f65e42591051f5)
(k 7 10 0x1050a1cc44ff4b41dcbc48dc46cda84619d306406e31a43806f200cbc43ea0065ae52b79b53544ba6014bc5c6b415ca485398883685412309400c19984105c07940b808820a5a476a024821123d34f))
(br 110
(k 8 12 0x491277c2e1465ca507c93c5c389788aedfa54d8537c917303d25a9239bea2520fa8a3a75a0209b92f2285e4d351d50b3bf225495ad654a477e150405e94168b87f87c8523b731bf4a178a985e2a5178504f0ff170765e29a388ed4d7cc52876a61f2851f513c035915cb2178b9a9e98882f3850fb5207d54de54eae14b427ea2b6974ca1284b35e4f851708ff2f98761d4fb5327e5972710a74ba70ee6121920ffdf1f5ccac0b87f8bc4e617fe987c84722c2b54192cc8812df5684e8f5917af5b)
(br 102
(br 214
(k 6 10 0xa520100c24029482413ea424b62e4a20806130620c88a50df28941b2983fae6be65286e3cc051d83fae65fe13d3e41739ef94c0359b5111242614844ad2ca0828faad71d5)
(br 238
(k 7 11 0x152ae24815640a4ddcd6c510119476004b327060c95202ea2cc89082313065270603ff7e441304c9a099355b6a5a2bd09c7550432a0e4c27e4965d471d50b2a1031b3555cb52695c07fd696542062e120eed414828ecbc49305baa0a57008ec3fcdf028041b5aab8a62287fa2457b53bbf23d4b62d4b4e2526f8ff4dfb501164a64f3b7311)
(k 7 14 0x24e6212d8665ab24e6208dbcc98bf2901ff7e0209c943d1396ad8b8bf2ca08e6170191002abdf9496c5b64a0ea8170dac853b9388fc8b915ed446b448a0824ec2cb7d6a0248a09be2840c5ca404dc813423f2014a4570b82f6a035a24504122b889ddf8570100baa823555c27240751f16a81ac8d87581d6806b22e00d6526296aefad9221137e4c3e20897e53b557211f5)))
(br 94
(br 230
(k 7 11 0x121215043b1100c2089884a9098548b5882010881103932181dac90922821d888117ff086dc04be44101444a77c028ec44498a40c245c088185f7714c42fb6a0215f17e16bcd1d9870024a1113e15f6a424d589d06057957)
(k 8 16 0xb6211cc24235491c0131f792ca025ced5e64c292d857230f4df6e0221c109ced6dc04b7062c8245237c2373b501795f1440ff2545223b50dfa92887fa844d2a65c136b3e30e4f2d47f4239447fcb6ca026a439c3d29940110c577f7b004e602ab91a76d5e6140120c8879ad2b4b2b60961ca213815e4a47b1e80c0383091704f233d08c147327a8e712a5126020f53ca64627bdda97c849273888229088281243adc3fa234fa237d04221991194192cad8d61709f52ae121cdbe172f92187aae2213ea405044f77c05004f45ca4945b87d87a655bed80a037700c11058700266234f83d3))
(k 7 10 0x1dc1d38ca50c3d582f35356b88d11297d812623b34449d50f63d872392a6938eeab35506089293a78823c8e76a023ce480a248163465168ed75642d1d846057153046824184a78d54105d9213421d8a291716487d7159509aa11532ac26834fd3b7))))))
(br 194
(br 134
(k 7 11 0x2083d4d0147a4a135b04c936fd3f9085a02bc80a4a23c0c33067d08f7b2902f1eb624f7c85756429208735f1cdd42442a604cb2821a223778f23d65922fa9848ea1d7ac3193df164feae424e018f60523cb6145d1feec460a41201d1037500438c79ad6c424a79ad)
(br 110
(k 6 11 0x1785c4d858f2911f2615f92d38f17017798f854114c4294c535f3ab98ead60bdf4af79538bd08856b1140cee6bde45e3c242b0d6097f2703d427cf3fef88a79ad11f0a17595b)
(br 102
(k 7 11 0x496c53211ac422b8015902402a6be66f94f4c6c2900412ae1bb7cae0fb8daf98125b0de9b7d97812370d802098316c021387d6246e15e6c25e64c23aa42408ea486821aea502123635ad8b8733595d6c1921224238fa9080802510b83e2a369b5853031b0975)
(k 8 13 0x9e1744291c5562384d5f2fd17ec44f7d270909a4eb64a2082727d184c1847acad9044995c94eb2b9184846525e0082427e38a6e24a2993e0cd96795ae227a855b8e5e0bee24a013277e078e48d95f2179104a1278496c532183afb714e126d8e6ef1235b6c2cb89af9e2bafbbad8a620cf202be118cf2f9180865d4847b028020923e17440291e7a521e87b8e0f5349ebe71090be9a0257ddd6c94090251ca307a62d8fa512100157210131e4790c9bc8b62890c1842df0094f75abcab8b6d70a0cdce122c8f28220ec54e19bc84c78499651e3c59095b17afb9))))
(br 146
(k 7 11 0x5294ef6240916c1709b9044092710a24adbbac812a77b1e0027fe37c06c4120af6b5e0077ce60882402ae3eaa772420225f37d1cf37214c46f6242d1d826a7488b68e0487fdc85b08ae8bedb04f3ee42fb3c44118e8493dec787535959a40cba9ac3b358b2ae12014ae3b1f5216bd4ee41d77ee4af20f3c56a60499ea64f7a437e17a4e004477c01065d564115389d3)
(k 7 12 0x624420b9d45b1b20c063c0b80117a58f17caf124487a43044528e0980883d120c26034a898fdfb90be026b00cb236098524a67873015f4f917f4095fc90649225598f1d4755fd37f3cb2424e3580a2513406f21ec0c0a22361e814052708c230081b8c7d68854121412abaf848e23d13948024a8280257b55c88819751cc7f57112153))))))))
(br 139
(br 112
(br 187
(k 8 13 0x423508534608751b621a4355a8d0849f140452c3308a690919e84d2302b274bb105f98d4d244d43795891110a92fb7f158851db7f99dc14b5d130915d3502e221385f21850ea4235b8a10a741311304616fa904c121f3548122ed6ba970630496fa04d72d895a593833c1098c617d952273a96ba920132ec186c88fe632db0891830dc130bd4252d8c748f4cdfc843334496c682719c66e07edddee317ac799a779c47cca4209863b548afb9fd62167955a69170d9d03)
(br 172
(k 8 12 0x8a512f90f847de4684cef03dddf3665c5235040fb2ada6846cd1ad6cc335a09866b0d14c61851a435cc1fef780da517a87d863c2f32cb0c5d618bcdfe43def0a2632f31e427862cc34b61d592f9654b17f4095f024c6963717f46323a58ddac24d7dc41d10ea581fbb09d140d6337c32446e336ce141303eba4707cdecc341f5b0dd3a3ab235863c50e8fd8c6b61971c4f0a0f8d2e60dc7d9435fc0c65158068318fac531633bbf27c61fe64cb72f9106ba27efcd19b6663db8ced104734ac83cf1f3b)
(br 177
(k 7 12 0x121d5d1ac94c1166773f7606a1b427a2685627275752c17caef04ba61aec8cd44c32a684e6191a3c617305282ca966097576767191e230d354903e3620b288f9f91482661c8d7813af14959422f9778a4d44eac9229d131f3486831e1c8f18c345285fc0d636103)
(br 197
(k 8 12 0x1acfe068f0d017636101a76164363c456c1e88824e18452c6a3b18c66c32c8186c8809d959ab6e3893342caef1c783b20e3f348fe3110135d351d892134b0b2bee2cd883afe2b4752a2e061b3a1265fd3090295f0bfa6a60bcc0c6b0a13b1d945f398527eb1e125ea07d7e738f0e6960cf4d0a6a19a3c0c25840fe6463cab1d85d26179a4e1424231a866760fdc788f182e6fb09dcc6b024a66c319189c3d4898ccc0c21959d887230ffc59c105d6a5f0933350d56e358449f917ef05f092f529022b54b4324422b51f8f0da1)
(k 6 10 0x350cced1e2224f4c3be30becfd300c6b0a1180ca4bd4268428f188f1de6877c622688764b4f90273f2ef14ae95a131d0d9d11a9a11aecd4e33b20c93494b037a21d0341)))))
(br 172
(br 87
(k 7 11 0x3c8b322164d607061dec1334260cec1d92c9af2914905feb311488764d793bd82098345270de9a030ea9103450f2cf5304c1d382f318d5203220052c16d2dcc0e8f37c04440f96736443c4378089b2216696eeb783a713)
(br 97
(k 7 10 0x1153957118abb7930563226699a0e224e8a2e5c54e288063b53267049e0c05fe3e91b1b9002234e03f1e010388b88984523cce44138077c274488c17cdc817ce3d893808f8460153113d)
(k 8 11 0xe4e4946879691a2c61e206138072213929e8b6015986e51088e2a311c29280630b356c038530c340d0473406442f928ec406f22603ee140f5412d946030d0663e2b929c0e060306628260628ba58e35b78d26661801cd0307a0267270600d1469831eba89e2cd00226b21ee284b49418f4cc68a58dc372f31dacd5b1c43476b203dd4a1f0d668081c88499863eb6e6070d3064c9be1fb11308fd626b164cd25c9358a3e7a023b112b)))
(br 177
(k 8 12 0x71803c11195a4d12ae9a8b2e201eb43503a69392a4d17c95a4d2d00c23226395ae21a81c9c94f42ec889d8f11c1c6a01111329ce223ef47907270b20dab01c9d240300c1bd641c957c179962b20f0a11c1c4461045861b22260380e5a0224e0e4a06c89ebb861b986c0cb1115741a8f4d25a79031707a0eea00964455d073ed0dad8c373e30b2179d30c2ec61a072218dcc1707162023783898b12d0d402072ff3d112b)
(k 7 10 0x124073d1040309d245de407752b40b86ce8661d35a12063a43c5741cc52e40d060ce300d0424e2974e3569cecd13348186c88ad03d48d56e2b4c19264d09ad7e53fd685e60ff28395a0d913d03d330f50debee33d705e6bef325d0de3de5b11311))))
(br 123
(br 112
(br 151
(k 7 11 0x44834329b8341c24c3466a9ab838590340e8f3a27d26595357209fd8d8d60711e74828a01a07253a496b202375b066b180831e6e5a9ab9821ba5a0835471d28eca01806234b2f5a109)
(br 169
(k 7 12 0x21c50095310b58b5489084585336d54f0c5310a7c87a866908de4553c39330cd625964844553050656314564840701c24de2580d154c58849bd3cbccc330c4b59b107dcb20fb966152b760b813a5a2e1819b80638e1c23cb7d08c58e09bc4d3c4b2701)
(br 181
(k 8 13 0x7f25d5885100ae800b7e8999186f532e8b20d476be5903a997981f7c32c9bdd82bb10b26f76960cc8d8203d883e9a918ff256775d0ba3facb4b130868e0a2c674ac87e63d74d4ae8085323a185c2bb7ba552b1013301e637e923c4e7a13a5b5928422a7440423bfca88e238361840edef5202c7d22c8c28e15d3c54c2ba788cd2130c9e19ac2a47f50ec6029606a841b618a1c35f035422e3e201d6543d61170ca17f933703)
(k 8 13 0x2b842a210b58c33587f9307f4c3c73e2747f43745590d00de5c3358d63fcf8e3d916a1aabe51dac8fe984841e67c84668ac846eb2b6062447f443309bc1c18dfc81068ef0ca23fa28b7908c335908b26eb62600c258fe40c273a00f943325571fd15d84288d984c51cb1e615d6f073041f2b9d213a58183e261f4964633138f88fe84a288f8b7908b2268180d30be85632839380d350383ec2ba4a2eb84074d0c20d7dc100e4e0db1135b01))))
(br 117
(k 8 13 0x28c8544216b15c6e910381bbca447f491452118d22375b031872228838a2289ade522420935937c3355ad6c4c0d108b2ae10a8879216b7b00b9992ab8bea6391031ac92b78381396eb95f2504cd73181bc8a91301c88fe84ade423cb54a9911e457c21e4341592c68560727b12246e4881842892a55ca937254d5b011865100d885ea9a22a987f20317042135300c276200df41ea9a1ae26b1c31988a07261140c5de48d629866b1308a1ea1b03911640335cc627867184dac4c9858c07550457102f28203e58828a2c4cd4d0ad737eae2c87c0e0d375b29)
(br 122
(k 7 12 0x571a81c6b21164590710922308384e612125012ac3a47a02ba558f44ed611cd4cc9424005e5aa3e20f89aaad0441038833215c0e4eab1b07a4b570254735a109290d4121a85ea61014103803c2a8842d64a1070c379848482070833203b780d886f30909040107c57906a9d0d30cd63080a08cd5932c36092f307d5034820bd43e0d1fd019113)
(br 172
(k 7 11 0xab138b90900927bd16c3fb72ee065586f04809449c4cac409a90107f412a2ee0488e09c26a40fa7cac42704d4ae80801a909d75457c94270be427628be52c61a31318572066189d8a032b0241bc040193e1608f6318f884d5837808f881fd3780928125135bd93aebc8260c6ee5d1307f48a078607c341fcd05e626271fd0a95d136f0191)
(k 7 11 0x2f901558166c52c249c7c4d529052e20a434b3560393928b9db07882d968b80f0a91270300c03004957c5b03c28c207d548898413f818a40261cab13a2818b8134114eaa441bcb6ba6a106c4b18d131758a4c87f42d1d9956ec49c7b0187c42647c49de40ce1cdeae13a645d6f07251703589a0cc9bc3d2e44d12b29389a0937cb2449847ec44d6f544ca081fd030d91012b)))))
(br 135
(br 117
(br 187
(k 8 14 0x10601eaaf8e03d52da44b2ea356ca42b0463415c7cd060f14418d25b2f9df35e7c8508b5898ae569046c0bd68ee31a9c8e3f85c7ee4fe4e310ab71d8421208fe8ad04534f482209fc212cabcbad87ae969030d21f5b0b6690d0707c3fa692112e0618c0d3e27d261aad34496c62e620bb5b093e631102a4ffd6e5d7c458c185b3ff971840f98fe4deabe39f62d87f4ffd2e4c1fb1ffba4a90fdcdfa3e6b13f39f57250b6c224c34a20e28908be20185e4c6bc68fc5633e2209e27dfb1411d)
(br 91
(k 8 11 0x6b01fb2118b1885216b8101c6b05e4497570d01dbb3f71adfc8564210b6f25d9fbab807ede4355c5c244fdc3cdfa5c5c3461034fdc84c4216b9f07f0d44ba9ac9f3f89f2176909f4f95b9702e3fcdca92e4b930f21b3f79fbf572918d3e4fd881fe1f3194c9348a7efe6423a444d29b1cc8fb83097e93e4b41876651c8d6892c8d6892dff4470fa84e19199bf4f90f24b690d8364187496c28e4184f5918d12b061d993952c91d1bf1711)
(k 8 14 0x38548a089f25f700c7b86220429f6b1221a211f7031061ea428190a916b10b2a48b58fba0859b44ac4783c50c67f9910becf506061353e44d01d4f7c7420e18a63626836a6c72a2fca631a7c365e72a50ac4894d01d4c741f0c6fcbf2f5a4071b53033f71199122990381801dfab9492a1e81835475f8e8ff217f9ea0c530c69f31bf9511c0624c1cbcc7664445c0fe90841b7be286cc22262813211fd14c6d041b291048e0b3ce1b4153224752fda247f4c2423aa23586b25d8c97750d108634b868630e9790ac818077918cd65e2603a24d65100395bf57297f)))
(br 137
(br 105
(k 7 9 0xb66b2c8d610a88980998b095c0f88955d6c8d278381a570bc9ec21453c58c98f884c4ade420208417074f28c993b1f11bc4c172ba8c6a5d8ae86012f45cec942c9fb9423ee0385ea7a1170357227010309)
(k 8 15 0x42a2259f29cd91d934bcd71d1280821b5d081b51072902d990aeb6688492938d1230a10910c3b0806984b45c23755ba71421a0da841c0680815f04058c473c86a861d848d1383f915c956442238486ad827012540d30be89dfc1081aa1097d231d1e45b8ac346c86a8585f71cbc0c254340c572900e3a01c3542061200251071d1fc025091819ca4d28424a4bcf40082494012a62b07209dbc87f009441c1d2b082c61441df5420eb2c3704cd270ac6a1ab08c6068dec6025107232f13))
(br 122
(br 105
(k 8 11 0x85bdc9907ac986a289081c742185ec4360ec6b428e4a12035561ea23126474317dc8c0fe98484314751c50a21ea038427732231d06c965893e484489d81ea977e0c47762334c6651c94444cc99326291e882194656647424cb28676145655a090368726a61bd44843d5045cb7b2c0d8f988f62349bd4414469b16fa31263e60f54b41c50b10934a08b258849a41c288496258d487eea9516f211f1037e187ae897dc6f5128c77623a12d84092118362026c4962e0e7687c364b572501)
(k 8 12 0x1081790a88967c512b94851c50995f79308f44514c88cbce54910573f79f21c993ebad12535c4d10cc87635251d11058945bc471411f26de0e0bdbc847c449affb5c747901b579f3f10e92c9404488840e038b4243a838bc04742b81e1457039794932268b4072f23052ba11c98465e72a05e63e686334bcd44b1288ae072d1448e5fe462386c6137a880e286a085442ff238f0244216979838a23343e6121c7011d113d))
(br 172
(br 112
(k 7 13 0x63238988e2cc8818b1131740c2387eb4a758ae806fa1ea238c683a920ec494573282603a9069c11341a34074e07f4c26f13018f8f9809060ec681de6b787f4c26913510ca311446f01071d89830bee0a55d23d0e81bf81f288387a6237a342887f14267a9a21ddca7ef03e652b038c61f617d0323)
(k 7 12 0x68a440c2600c46229101ea022383a70b312b46540da4833d132061300622910f10c5992888c02227a20c3dc088fb0801114884b0183b9692b00306005bc4c08a440c3c40044c0623110c2093780c1d39220bfc8c615108e1fcd0fe83ec26f01113d5d0337bd9f07327f044024a4e00809009d42291b903146343c401d68009ff45320772d22881f23008c2a25fe913d1d))
(br 112
(br 187
(k 8 12 0xebee3b03e64a6a2e81a5d07a8bec8c34ab81cad118363e63798544471406ca35a0e3a7a4481ac2308621ab60883fa690e86ce81ea3791a0837be8def2c60356c4fbe8eb28126134a88a2608f9aa407abb9f4675be0afb82187c5f56f8279d91b07130c7b7185f705a2688b2137d026fad127410c2ba5f720830beafb82309d163e905def2fd03d744438fa9c411b1f383012ad7d1f744743e86ab47787cbf40fb0beae9e8181f11308655b0fe876746280c7cc268f89181d9f9cfa0cde4aae1bd8c03118c26f255704c0604c7cf646c6151078d)
(k 8 12 0x15c07f4031d7f28ce852ae1a1fd5d421206c8ca2a10a39a6207a9064a6691ab8881ea8303d43a83510d4ae147357f4031b23411061303626830f543052ae3787436220187dc86124a1bd8c5ab4ab886123650c11171b2300d83cc753dca93bc6f4c25fc1c0d494242218823351d06a3123293d2740ed08481ab62c494312311131d2bb689281a30c5f17a1093443a07a85feba7a22461d2688ece8686309617f0347))
(k 7 10 0x57252701a0c01c45bc3a261a231a5889e40c1d130f106f4b111e4b9046b52c0c0f53c98a031280f986ae493ad110f54b83691ca261d03d5ae060a20e3a0d3ae3a2e71b1cad3143794d703112d03e60f503833d))))))
(br 151
(br 117
(br 91
(br 173
(k 7 11 0x2a404ed3b6a411768f83b06994ad9af37e336a49f1124c53957f1b0fdc0d371941fdd57c4113fc9a7c36fc4b99a7febe29f03dc0f71f3281c97cd93015b0a908a98fea9373ff1fd525886cf4ed0fe4dc3f735c5d4c6be7d80a5c98eda913e47a233e0d822a9ed1fcdc1153956905cb113c6375c8d2cafc3f753bb037d8f980c985c358f98798df66b597f11b2653254c78dbf111d)
(k 7 10 0x79a4dbefe02009883f86ba80d476ba10177f7501d930743cdfc051e0d9a4954551071a4358361f5fb164d61fe5480f683fd9a386ad9b8188be45e4c0b82f2b263a28afc025fc080fad80e3603263356c623376c1d1cf4450d81b5b013345313e77c22a885b6fb4f9cd074711c363150dfcf80d27c9f011f5b3711))
(br 99
(k 8 11 0x412b80d50889c6820ac9a959357bf09a952b2b5c682a11fca22543ee7f531114f2c1c6c53268bcd709eaeffaa719344d2999b632a223a0229a1b85ae5115d0225793b91f2543f97ee55fcc3d01044ea01730d0d41a06b3446b56c23a8a24ad2c4344f107370bced14c6c1baa8205e3f1a1e4312ded4f0013f15f5278893017f0d0a29e2254fc6a54d5c668fe534cdb906eb42fd5fb42d0f6d41d3c4103952c30099a9f251575311c0123d8802477f15f0c47510d1169)
(k 7 12 0x220389f1ead888083d29a2a880e255e56c2697c89a7a088de5475fc410897eae01f2c57c70b29ab6166c46b2ba98116b2ba68ebf856a0a986c089e89f41534551bb082222086e06dfab83a22036a61a5c6377e820feefd5c34a98f61dbf1117d700eb4ab8d2ad5bd715ab61eb48d23a22020eb421a3ac48dc03c98a67a2dbd8dc444a8d96c0d69577f03)))
(br 137
(k 8 11 0xd51add8a2ba12b56277901cae27d52315c0e17002375b026840d91ab8460faa00fb23515c0ea14d232f027010041a6eb623c2684230718e233f15dab929e817c8d8d5c17918e2277fa10c74238a087a3602ee3421332334bc71a08f2ae23d8ce3410955e86fc26b88f417ad09784e38ae0085c25760af7ee3ae1ac4612077f1d0090ac07547f00bac4809568089417b191ab8ea2f375b03)
(br 113
(br 112
(k 8 12 0x1d00ea28e049b8227f3a4058e0601d44377f16c1202ba7488b1ecd03a5ea0086c015b0e8393823cbd6851c6e00c34071c945708824088d822d2508487a9749d038faae3a4e94409f2be5eb4212478b631cd14c1a1b0711471a6a61b328bf0d9f906a1a2f5034a60ebf66e5086c691a868288dd34532d69074f224ae06c44298dabe68093515d3ad21a0a6feae5ea0cab61b9305a9e0d69070123)
(k 8 11 0x4c97472ae83a6734918398861a1bc5349196888229d2b81f540af72463a039fc0616c3602ba03874068d23e3a5fe01a3a3eeb92d231100e3a254ac27568af723a462d81d7754298348c4e0ff3e015704e860e111d253713b320482bb7ab4b1d348c072e8073706d5c8f541b04827079900957ed062d21a16a5ad20e4622007352d69036aea11442dcb0d8741c9c214dc1b0157c7254f))
(k 6 8 0x1ff0403a8dd81106bf8180e1ad7edbf424a0e81ea0750546ec410243afe060441c954c2bba869031109c2893ae817ca68eaac7969234f7b))))
(br 155
(br 103
(br 137
(br 181
(k 7 12 0x8e170d3716c4714a1f115f6aa59f923172d48e5ea1ac2178f203584bc8c1797a938f285cd213a4e2cd14dd4793a8473a8694cbc8c1c0e8f42f971750ac2f2f5270bc991f91e45f560bc7ec748c26b88f43297ab8c65612fc7a1)
(k 8 12 0x1d54205f66b224c5c0674340eb320f98c6e2cbae3d0868791e4bf1c86fc158e3012cce868599d3a838d8498347ed8c0281fb05996318c84188b8466fb1fb3a84386579cdac360410b183cf284e4dc63eb98470f97908680b0832ad73404ea0b91f01d503e02eb1217d9a0242013d53a85d8e041736dcc13df05d8c6a899cc421a02c21841b0b82e751f0d010751f0d9f375b))
(br 117
(br 175
(k 7 12 0xa6b90be49c471080477539306bb91f0edb91f13c5261a3ad0df82f924d747c34af88c21b930d0100e362f8857268aa67a2c86ff69aee5437e4989c07b9864c3434e8a677c04e32846cd68e01c6d4dec0fa9e25fa7f617d4fec4d2997ecc8692f90a6df63f78f918e88b617268c2622105c66ada685f537e97c4bf4c6fca72ac6184d63e01edcf684f1b961731f067731f0d5b1a61761a137)
(k 7 12 0xd21f010023e63610c602ae0e63e026e0c602ae0e3a95c18ca859ed7b6301caea606907e128469071763471b9aa250aee6e334af8853d51a45ce334cf9bd831e96303ebe750b9b87b1e8741c34875bed5c7b1e98c980868c60fe9a4046b1b98c990118c3701005ef46141b8081fb95165ed8c3715dec4d63850046e14e558e4de431c083a63593a47a1d012f21))
(br 172
(k 7 10 0x4e5d09cba13809277bd1851a42b1308d8e1d08cadede40f11ecac3d3de383d5d0deb4c60fe9143d1d53233b40e4e05d45934b002d12b7b03eba7a2c84fa4d75147c7734444aba48c4e11b1cf40c434895dc70bd43e6527452f)
(k 7 11 0x24dd20d25a11bc8b8d18f96b8f24622f60d89907a91975ae3e6cbb4ba03dca64622752d05fee95d044af5baa7a0447f4231d0ac03a58749d14048452c3a25ba44d1c74b187dc70fa1aad230c2463944a1b8eba7a025e09d6c023af170d5b0be84242750888568e8080d5b50848942e808c7a1092f03e008b86a8444f4850d22b5b110343fa6913e010d5b2f1337))))
(br 91
(br 117
(br 175
(k 8 13 0xaedf5f102f95f1df7b264df2fd25874610d8e23e7b2609f7dbc68bd8fcc930bb7d2d8c3364ced35c08f8deb216dec7a00945bf7c71f0838b7c7dbd358c840755c75071b03a3d934507cae5a9e4760edea618cbf4d52bafa856ce691be7531afae7c853811bf7d260ac267e67b4ab18fd83aafa8bf48c26be278a4c9525b187adf9321165533261d26437dc0b58d6994b19a0fdb098cab18278b08479a3f6171ae5fa99df034c2d6f68e0ea3e35a3868c607ddbcd63e4211cd61761a137)
(k 7 10 0x31205446e18c3466c290b58a21261ac66208f021a216b7b06ba12b868a2570737c856f3195cd642b20ae0e8683884be42681b62b614d630a42d61afa43a6f2a4f57431b08be7507e4c5f07c5c0bda87e4d84340f5a434079a4c344c899e77d841c4bef85f2991ec98f63d0f3213101))
(br 109
(k 7 11 0x85376b18d08486ba10612f011865cc4341189c0418974058442b59bad8624f978379784a98a2093788e5c5d1bd644986b345130ef8b6439f3101071326214cca1f2711979462316676b95e93c2827bb04f52ba27c8cc57c844c95932a30dc7a1dc1db16c311fd0e9384f7b0dc3b82108dc9f06e4c04f48c03e0e5602370df01510a60e3b20526df011f216f11)
(k 8 12 0x22211ac10b5cf8ba121bc1c44bc971b8d631211f4976fb08427376b1880393d4ae84897230120e0125f24e42ba04e3aae216b0436a278847c0951310106a378741c8c07cc355a4603938081d5301d231f18544053c27e380ecd2727c8107e4c048c843b1a83e026e227a13c8c6a0d6763a0881109070ec853c31972712a2fd3112e0131170846913edf37b4a7a87e647ce88fd808016947112b7b)))
(br 99
(br 175
(k 8 11 0x3701c2f34f0bfc0730979085f627dfe53e44d5d01c50d453108389eae3489e2e4bfc7d345321011d3d0f4cd29b78dc792113e009e9889f690e8531f6f074f0c40d9e85e73e29b78397898f23b84e2f91d2111c3a1081c1361014f7b2645331b785f51ff0c20d2d2c5e5dc4f2645f3737ef607f21a1fca9be84d2f9b92c45f29e1e83e536f5d1d1d45b6314c31a3884a63ff6a16cdc438611d845b6688e0e61630de0ea616d1c35dc1d4f57c4de109b89ea12989ea571886c98dfa1798b96a611fb63bf9505)
(k 7 12 0xbe70c6f5d03e7861084b2f6ae1ae9e80824050340e9e0c53c63008280b0a1bc1fb07acad8b164de40d0de7c1e8dcc2b60727cc407540d0fd83d43783e280d310a38a0f3e0dea95d5d9a81c3d310904207c51bc3e9a934f574289e9880978983d970284b86804c45c57084ae024be2aec0358c142106cb8cd15b261a5fa9f0b8098bc98abbd57b))
(br 95
(k 7 11 0xd531c4e5e120e8531d210d4766e22085ac2997ab8e310a981f2bdca853444141ac15e427029780a18cd60af202ea8050d038b242138497c788070500e2c9082bc80705d517e402868fb84207591bc0727092f6fb0ba1d210df8214c1c9cbc4cb18dc319094dbc14444c113565c0b44e15aa1acde991311057b)
(k 8 11 0x22424e089a89f3b25978e817886ac5655862572a220ec966b0913407ad0fe55a5ed5010ec0e1080888e9e82d9adca8c3737bc80e2101c6f179080871c9ca8079317085ac356f32c214997f8436e7a223a0a27814008280a3a0fe874de562c8de02274c2021f6378f8e09780e03ac86f2f01d3c246b04ecd2b3d3780ea83fa0779f6c49a7c8734cd16c3d16e7c74049c133bf2ac6370e828ed308083b5306c30b7cac7c041c6fb0763ece077663f9a37d44df1f01216f1113)))))
(br 103
(br 187
(k 8 10 0xd27b1e83d5b0f585746920c2106c8cc8897503fcc622088c6c22ef64ea0c17e83e6d77f95d113d2b2444f961a5ac441869e978f60945c97dcc9ea444408cc8910d6908ebe2b617c604ad06c9b0c181ee110362447ad8382e12c185e17e961630500e1ab72e71209c7cb9cd210434e18c7c6d45f0b9d47c356c2056c7c5f5418c3b50fc0869064cc0d680f99792932265e82e9947ad636197)
(k 8 13 0x22866b1888121f70b9288d1c6327d1d12164955c0e2284fccafe93e22918c64abe31ac891c30b22ec61eb7e1a4884fd88f7761eb445efc941ea7cac469309145c8c31838c6c21e8079569530c72a158dea9525830bec23c9a7dbd45fd4f91e54f6fe644414d120c2219b2a56af107ab448304654147de64d12e8d63096e7c1404507322ddd828fb9282241e1802cacc81ea4bc32fecaec31f31f71145d830f4453e48c84231e4949f990949f99210179f266058c9f2113e449cf84a9381170d611870261cf80bc1d8e053e430b1a64fdc2c8383423cfb08639f2cab8b865752b8eac327cd775570d1f75b97))
(br 91
(br 117
(k 8 11 0x1a08605445b6b08131df868ae2bdfad8d651217b0c68e31afd5c61298bb3f70f2c62f7e1a24c5087e04510bb1a3b08385ba9264d21fb945bd604612ddd90cf8852100d17035453ed4c2be687c8eb628842c798d3e2e07ed8c6307ec9e23edf9f5147612a46b01fe3f65f9f3f71daae471f71073218c34bd8f17c910f5edc717c9606a7b08bdf889327b2581e609e5e65ff458944bf4b16b11c3ff0f32c64cf440b08b86106c981e6108357c606660c9f00f3e3e613e5fa3f6a20be5845c2db082e890fdd27221a3083ccb1830cf97e8f49123d889f61510f4d224d2c7ac22e0deb8f063d991101)
(br 121
(k 6 9 0x897e81fd1109c1a3b09076225880f593170dbf0a2be568b81c0bb183f6a222029e0ecee07a95c98273f728ae8b16b1e809080d1ee386ac2158574b275b97)
(br 109
(k 8 15 0x6924cba123083fa691104886b68e18c44bf5d0c61a50848ed0ff4898c4353119318461264241c1bf9b62994319a0e6db0a888a3a7804a3e68124e0264c2c84a38fb8c269512105e4f245740697ea7d82c6bee027a397eb060c08a79ec9996699b11e7c6991b109e319fcb08df634f8fe8834f695109c272b044c637a896c7069f3202004873208e7c37d44fe53202c20351f3e165bf6299015b97)
(k 7 11 0x5cbc18c7ec87258bb0a789e21142865f984840e06adcb8420a62e434f931425e1189cde6e523f1d3d1c4428ae821d0a3978515d2ac433b474f090c20fad90612ba01b0772279709128c18685ea07272f0426111ca2130603a183fa611446147c7114f013d))))
(br 99
(br 121
(k 7 10 0x31c262734a7814511587a9e308297f8691702e029e038021a349857e220a184340d18c1aaeb72e5a13eba420b974029e0858415b192d6e5c1460401630d002c6b634afc4415e400a781a0fd8894c42010583)
(k 8 12 0x84120ae0b061428e5e269a41453212a49f511a493734fa3a79e8299793d1c0f9093d743182ea60eed0696c05d8d3e8ec20c6beb529908e7a0fdb1a7c853934f98c5efc1654444f8285606805329e068043f19f05184b72ef23084bcfb0ad8979f0c2c63d1867c041f5404302a2010500412068241847ed4406653e0c5b0a23f6288fb8682f9834a8f424c10a20d9d3d010b13e944fe5842106b4807635b9f2f0144c82ca84c80a79320a0c2a20b2b3e4a8514f02ccc185114d1cbc0087f94401474f3d1113))
(k 5 7 0x28898140f33f32272e0466427c458413b344c837b095121)))))))))))
(br 164
(br 174
(br 127
(br 102
(br 117
(k 7 9 0x2208b54fdc941118d3e1131230b78692739a63e07067111f0d1704417a47ac810ce968f260443d42d5f17d0211471f0fb2b8a82dad09eeb7122b86e1a150dd3e223e0556c2d0ded36dca2d0743)
(br 110
(k 7 13 0x36d2c4b1f31f707ea340d1d56c94398490e1a21b0ceab7d22042d1f91503f37e07e4974c2472bc8e93953ce1ce5678ec96869b62383d4b56fb46b0ea863ab5ad85624251780f7279b84947e42fdb0cab61b869d213675a0b90c8e2191c316504363a536d1e3f57d44310e94a674a397e85f6118cc940a85c7c41505ea90fa43cc1c072cce70217d81207b3d31ca4a2f0d03f44bdb5b67)
(br 103
(k 6 9 0x1d21fe43e2e259878cc8118fd35977d2179182d8b845c41e2660b4088fd9b88bc0ad9878baa58709d21f61f96da5b943c4892f79)
(k 8 13 0x7543150751f67111ce223a8f88ea3e156ea3e87ca75811472add47c17b782a17751f113c4eb75430905b323c89aac890b5c40648c7c15892f00f1393dd9d5a5b2896098269e3d2099982a096f1ab3217bc85e9646621d5ed56168094b25712240541246963e5eae0223f3e3a8f2468e089d5261ba4f3dd0ce33993dce30bcf6e64f7870b53c9f219d47c6d898bde5bcc4987d1c5f08cf9d217918ccea87ca27b8e60bd1d3de1c9e2ccbde408a3a7cea13c52d0c7c24119785b06aae3f57d40886812470464d6c11ab2fd0465f8a099c4bb2f0f36507))))
(br 114
(br 91
(k 7 10 0x1a09024258495c7dce406b181b3e09311560b8e838342c368fba041a1b8974a12216b2c48e4b15635bf17869b62f070d411b389e2dea96128621839a959e4c2d0fc8fbfa93e60f52f9066057ffef11)
(k 8 13 0xb3ab4b00d4b05024a5d79d285bc63313b91b6aa6d8931e750877f5992499968967181a66259fde885b3372295b40a927443ec99db178fc8186d17f4932d70bd0c931e6fc103f633b3154084da1fa12556dd5e886a748182a265a2483f22a5f763a4ea019accc7508a181f9168681c222fae2542d1f310d2a168f9bfbd2803f796a442f91100e5a1143e31229f20bfd3e6e52a67323a17c956db67b2c03ed7e1d9edb65dce88cf0874f3cf4ff4b2f23))
(br 120
(k 8 12 0x7e415dd054d70c857769c13f40e5bba0cf5c1159a5816e44c8705a1f615e07852d87dd0b44b6894e5b0e3a4670edbb31f90854f3a50842a42889fd8aeefe30842267722d88407108329e63f616cb4111096dfdc1d0ca79d28e90fb0151f0e3aedf18d60fc9d3a22e66f20607dd6c2243acc1c31479660f3223d6c0e922b9131e59838aaa8093c94a23ce03f480e576f03e43650382aaeea044f37e4881f6f34a6d8fab)
(br 84
(br 117
(k 7 12 0x33c09021d2345f0a220703f68149c38e587a55f8bc344313f0a22155310cb62188621c9a7c5c3425110d454ffc06e182c374305c46c40345c3d479991e45435250c6b63186854229f2331)
(k 8 12 0x4a581c4600de41921cf2469e01e14870d00ee43347aa9ae4b0181de5244c0640ccc16cbee2d99b8e1ebccf2b92fae0cdc70e064bbf18b9608b8c7e50aa6474e1291e323a9bd1e9217d91aae3103966ef43819990a072fd9de552fd07e39eefa703e32ee901cfc61c048bf45785194b232f18c12219c7b23d92d3cdd51e034b62e532ec27a42aadb78221784815049fab8c3ec1104c29d24b397841725887d212310d06e7492d3cc7ec0489813cb4a21f94956c8c48c282e2240a14240bc28387f6870c4121ba44314b4f38507d9c85218397e2fa70d3335))
(br 78
(k 8 14 0x79230420e1e694913cdfc7a482324bc8986bbce08abd138de48e9c3780e6601c122e2501d240fd258cc7e08225721cf20e3c98857e33a9d212c318cea03f199587d617d87c76c0474cbeccb538fc85eb0aa661aa4bea02604b75f1e96465e0542f21694a60e69879bf175b1d24abb32d769612921d50ba217d96c3baa6594b56f22ac875be56590fc24a1290a2fb0dd6c7c40ffadf49ca299b70b9638fadb68f2154c3ed2cbc8cd423446e423790541d1129431bf5b350841185c442bce5fc78221553dd0c5dd250fc44a1f902a11814b232f05)
(k 7 12 0x262e3c84d4e0c97e081127e9d52c063a28e6cbca7d58f2260cde69c1d41c97a20ea9797aa3a41c06f49b92de4d41a86a3e5fa870de9c03b64fc41b81fa4d5e41f904576f2044bed966a965e461a80352c44d6e40f86f0a2212ad89e6a70d0f6cb4b151fc4e935077905))))))
(br 117
(br 163
(br 79
(k 7 10 0x54856925fcb45121ea4499834b8fc818d720d0d3c42f0adfc54c4f137a7c3d11e0e4cc4689587f1c7224acbe5eec3d2ee0c6d0a95dbf8e3c1e98de169861fb2f3d30d5306a637986433d10c1ec9e1c19883f6a99723)
(br 88
(k 7 12 0x791ac17312524869a9e18fe217a98887b41bf892a7b534b8584736e38bcc48c751782c17d8976efc436d044dba60be4c4a7b0bdfc54c2f14c25479311c44474f90db4c483179e65eec6d8ad1c2bbf11c166d08e9f11489b4fff4c3d888f6fe812660c5c9f3691cc4179e822f6136475f14085c1a985e4fc986b816d205527f1727cc747119703)
(k 7 12 0x48dc8564a2482de4930f8f3df8e0ce27760625f2a058bc4c8c670300cef448d494d30b816a631232fb8107b49e1818bf30c228e0bbb4f121c9e2b11c7ffb7a608c44061ec0ced2fe91858b8c30f7762543bf3111c17dda19ac4711970d09227c1f475fdc819ff93e3ce198e8e35b0db74cc309325434fb0efc434fb68460310d264a8e621b51d3e5da188e9f11975b)))
(br 175
(br 155
(k 7 10 0x374261d0746b6fbddd81686b1dec588c434631b8b92618b1efca82f91fb1d4f4931b8b8e918751f152ea5f2388d84bc9ba91c340d94dfecce5fc28b9267b1d4f44aa3b1ef817376b250ea0fc99e4cf4c608c3f3ce17e81a7367358f88e17853719c75d138c4a3f32e0f3b62b0d0acdf21c77b03)
(k 8 12 0xdf09e3027ee39b7d0c5fd17f53c46e2e408942fe9fb9187b5f14b8dc5c23d88ebbf0750ada2e0a90f90fd83f0326e617533f03063df3f34532318c7be173f0318c2e4acf863174f9784393318c7be21cfe289f20f8b8691858cacf88e31ef9f8c631aa67cfdc2fb0bcbfc71f91262788fdf868b825afea7b8cb56afea16d45fcf8fa444f107e58b268e864a620187475319ac23c98ea3e23b99ad3e49411c7d26e66b3f07a6b0f5095b11fb359283b32861284ba20343a4a6a17fc0c4a8eeb84bc9cacc9260b06cdca64887efc3547251f91733))
(k 8 14 0xd1087e660b66a4a108d54f961ad8c61a46620697623792ec6187a9197b546305842d64afe0470b83b19881a037ded53f70b838585e7502eea16359d56c632382c7535cb86986631aa1e6d642fe0b91c931e45d4c29879909f81806e1bf8c321ad986430d3107e0185c430d109185835bc8d7ab766a80b85838d61a6db1c85e40c068582f8a386885ac95fc0d0ba0c0fc861eb76068848c0d1081bc80d633581a864a63021adfc0537903637f1886d81bc85bba3a9585838490b858e763359aa16fe1a3f6f62fcb6210334dac0358a2603230d55b069fb8bf0d1701fbf36ad81fbf0d4325319f)))
(br 137
(br 103
(k 8 13 0x132e23e88cbc1bc3d3848b8a7178b88827f1cbd327ee0353e48c03836040d14c1e7c8f1985e7bc711173102321046ea0f021c78e2e221603f6c646c70bcea0bd8c7175071da0bf3b18e6d635ba8686323388e2319acbf1c8604179194e2f0bcccb411979581f42834850fa945fe2e0cf5e65e96b2fc70665e7482e1aeae2121c76c71750ca5e32bde388bf8560ac5f2db71e70bce31e62847170d15336164189b57049533e3e2169fc97918db43b884f8f8228fb6354223e567a0da7c1b7185aca7fa11d3f2a2a5028fd2dfa25a7dc61b8f2fc715)
(k 7 11 0x2041dec0f1179122601caf627d3d0adec25dd8ba6b84f16a44307bd99b0726c8681d70b231504c11bda58220889846f60efe02e9e4a178fee9b2312c474f251510c239288808e2a388c1f31d1c9454f41c6ec2b256744806a191c540d17cf91898556382a5776159285525157b62b790c69f5b0a8261a5a46f6623583a251e84c248f0384b060e9e88f67131133))
(br 122
(k 8 13 0x162260d44cf631e4c1608a38ce351331decc4940d92c441b2598a8e2a0a8ba621885a0e16f61a8220e2e91c54110f2cbae38481535896839da47350b099478724c1662a3d880d0b7931132319d3a03918db5d118acd417a5a44476b04ab140a386c2c350b52d23070868e62c9c7889e8c82f489e8250d4760c2435094470d886e66bc50d4760cc50e8ad470df783a0de2c984749e28750cf444cc038982752cae0ccb4d6140babe306a5a1a05838c87fa96186a4b6b0d4cc2408cb58e1a1a8fc8263dc5314165dab1549)
(br 112
(br 103
(br 90
(k 7 13 0x4a221fa7c42b7987c5c248f07a902ba2a0fcfe12110a8110ad2822153fb2adfd64c04b282a0ce04b6135e0fc24231e3e1fc7e12112b5122baa17fa248f07ba1512478fb3ab7bd1c0c82e6616c7d12857f09089b82e0d0883d55150b21485156be653543e30a9e71ee2bcca9e7d6196b4b51f0af5fb279c7bc2ed8b6ab19f741bb3aad7ec930f885b091f4f30f721)
(k 8 11 0xb33bccc7e43f098cdf4eb298eb2ac3dca6fa460431ee3ef58482a8903a9ba87deb04409471087b8111f38d020ea67e1f6b45307009eb4f32cd0e0fd0f70ff81211531f332b064ea0cc7856c100e3f3067e01d114ebe9e91821810942e22038dce90ebf848fe371933db12432238a81b84a4ba805c18a867831924c780fff79d30e2629b0485090fe6c4648c408a8a622409265785091627d43a99de8e0e7e01e0453190c4a6238dc5c440faa4dc06c9bac3fb2daec7c0def4709332d))
(br 123
(k 6 9 0x74f833c10d5749623f0cd60dcbec1fa663e21a22e6623c968e376b250933c0b571839e338470a5a6a158b409c74b1911f7fa1a88e96aa238484b1f95315)
(br 135
(k 6 9 0x588e87a86a4a3e9e8311ac187e0f50c48cf444cf08d1aae1f48d768d01a5acf8335190b59e0fd0fca63714c2e160e048342e04b79880e1106e472fb59874242d0d3513)
(k 8 12 0xde7f2110de0e5626045142631e4c16218451c37c982ce947133125027d1f1c94f43f13035db3889bf82b071bd0662027446f470ad8f269616831c52b05f4731c73d098add82988e160e2558a8e62222d81ea3f2038c714540888e2fb0b070a95d5d8486e22238a8a5170442aa6166a3e94e1ea0dea6faba068585f6c50553eb68e62264619e4605e39e99e67c187e80bbb5702a6bc70ac12a12df7778e37d8ae8fc323c448cf4cf15898db73328a6089ad1e3e0d2c12e0eec27d9f042b1311f9e2d6dc1ae99e16d9c5ba70de14b47d3d02fbd3ae92f3c092d83233519))))
(br 102
(br 172
(k 8 12 0x58e96e4d023d8f6b556057543d3d888f815936a8d6151f0114706622a63ee601273867f1d454eb5587bc71187a663e22ca96314f4231307c526688da115d31cde3f11c98fbd988711ed69020e83503263c87d8750f11f116c3d81d5ed12446751fc93d63287d8923e3560789560f11aa7adfb8e27f547b1e889187a35878998f61fb03c4f63a08826ac6b3994e04fc7c0ce3528751f1732947b738707f817b79102220fb06623111ec3ee4c790def2be751f16ab2807ed3d5d612ca9f0446c830747bc511531f07)
(br 167
(k 7 11 0x558320b84726f61a408e91f16a819daad449a87a3abdab8a87a568e7ce0635113b42d05ed48123d2f1843408d8b581e308622a69ee07889eef70e1aba7dae30454cd400dcced71f2bd84de4813ac5c1fb40af844a5758223da78f39ceeb73936507)
(br 177
(k 6 10 0x733e1adccae3987a2e060b9a87a130d05c1c641e8c8e492198e41c491c8ccd45f5481f75f5481f5b548b998ea548ce3e2efe06120d51426399ac73673d11)
(k 8 12 0xad6501f356620650187cc9f393e5583e51c9f08d1dfe47dcc07296ca31bf06639351bcc74c1f8c4ab117f90c47c5cc240788f604d3579a81f2ca10cbfa6768431f91f10eac3e4c4812ad023e2e62a39c442a024e4d644811d50222e1593e76503e2d608f27ce198f88b9a589207a9ca96726a0cc122e04e1866d61979c66221979c737515031d6be7313e43238a93f6a0f44b35d3056ffafb42189e28e2b1204c030911c54f46f7b1f315b))))
(br 97
(k 8 12 0x48441a80c24350188bf8113d1900c1fc0c24730388b881239889e998f63330cd6321c46a720b8d4cc24388be5cc42998337139650e64fde702f2625098e2e63eab8f116d0fe110e4390ce193e3911d76501e2713f03c4e2220e53b1c3371064fe0f7523e7e1e2064203842070840e04c71081e20ef620e9c2d3d0843c464131e87eac541c781e20be387a16bd9181883db389a8e2078e2866238507dc2e438307110b)
(k 7 10 0x2480393177b0ea2385e4c0311c0bd8380bc1c983435078838c86f3566d24ab0389b83031abd8db36c99e8a8260d6049e2538d64e0ceb00fb7267a038d4238a8e79317037b112ac7aa70037955bd972ab3d53ed8f60552c7b31a70c4db2aaac0cf71c393d82a08855952c1f899ecc40e07cc5933f1028555c9ba89e6ab274727b2ffc7030f121))))))))
(br 186
(br 102
(br 161
(k 8 13 0x368108504378980cc45b109c85b02d9b8beb8058b251d5913c0621843320a8266084d6060143d405c501a0a48436b618435239103321b03e242b6369a2428a062a1a81c150668606ebd641db41703a2c1a0035baf171ce061ab26e61876b2d10ec3f179aa40c3cc01acce908c89258935a617af0325b8d2488352208e53ff3945c36bcd435a485ca9228a828450d3105c2f32c85cd4172c9c837170f3070f)
(br 140
(br 151
(k 7 10 0x38835a593e5723350f07f7699129324e8a3749c07cc954166a92087627d970627d258f91c8ada7a17fbf0e35ad89f2ce4817165b083be56abdfe3847219f85d3e079afd5c74df4505)
(k 8 12 0x160e0e4ec8439042fe109f81c080b1ad6c215fb1fc108e9f92a1d0bdf030390b070fe496f210e4fe1b82d256c4d640856c0c3d7f1c8421b8856d267c2e8f5fc1b64a7626720fd7ec3d991fc162606094061c89ad8e2133b4909021829148c2c27099c80f51b8140307a85c788067fe3acaf8601858267326928201c458b2d93843071b6b6922601c858798e8383a122488d0411c2f7c4c848dc5c16f489dad6cd4071081649a1a08166b5b050f))
(br 105
(br 139
(k 5 9 0x1e83c406cf40c6f85c3c47a0e3b1a858c93387e4f42f31f8788ec45356d)
(k 8 12 0xd7e9638bcc7dc45ac932122e20812da1537e45df0d90893210ec242cfc1f9bd87e0860413320616c166f1307dec0b238492988260384a1615c948101e4cfc85ece416c176b1f81c0823815ac94038e9fac802da87a821a7816d4278fb8b10f54393990141b9307c36da7e8200dc49e4c932b1253b094d424cc051320a3ea922c5faccac50d1c45558772a224146a4a036bf64b3d02e283bc72a915eeec751d42c97028245f5485c380adfc7005935fb6fa28755b1b49702c9c08051f4587c4050fb5f99030eaf622b68037b0b3915))
(br 98
(br 217
(br 79
(k 5 7 0x46039f81f6030f13941e49085ec9c21ce9045b379882c1d9083b43073f13)
(br 209
(k 6 9 0x3c4728f884a5f62da687b253b2723437f29284a0f57b350cc3f19818825b0f15ca4141f34c806391987a80605124eec420878cc6f0bd713)
(k 8 16 0x24dd82a3f030ec061606aa4591050c1c3c0a8fc8ec07cc84d6c9d3190c34c4312b84e425f882b60a084b6fa2d968de207bec8fc81a81664051f39500c0a7f60f50fb034825be55f313c41068783239370c42f4c079a84c5b0508416f60e0640515c31ec261280c14c4133d8583f24102c346f6f8556c3cbf41d1d8762a291ceca315b0f6ea8d24838317b210585b0716e24ae0d0f15c7e0a8c4841a0b1fabea0a48c4a3d866061e21ec847be51ecec9c41048126e71b25ce1636f255a6d87d8963f243f2879a81e210c4343307a097622818a81f9c70e914a4142fb0e812760792472820e463320b0d13af)))
(br 182
(k 8 13 0x3cc3eec32ca0876090ec857c0f2c8841235a0b18d6066fd3f86590d40f271f70240f3d84d7d45d6c0f10c4762617da34f66a00c3c407ad824d418b18cc4fac3ec75e19373a078647f0215e6a05811515f021de4848273b4e86b0f903e6be0484153ff85933024e4374e8ccd89f0f9027acc56c7c0cc0c3c420f289a423649fa0eb63b270642a7b2483a1f903ccd6b61e6a20892b63b131f10f6761d8498a078e815d3056063ec078e8ec7fc6f318c8381e23943cd4357b03d1a2c859244c0f0ab0c156d0c189ca0e3b2705c15af27c2e1e6648661f2d66a079646b150529)
(br 203
(k 8 11 0xe05078de7b0b16c09d304c660e6e0fefc571501937d3408387b0fb1eeb40f11f9394ec2407dbe8050fb2d0fc80f63064126e97e50daf0a40302cd424050d04cf60515c3c16bea1eca42957053caad0f64e761203edf4e7e504f6c4e1b5f1fa2d8b257164dc1c35249ec3b1303c42606121d8e50f350ec4c29050d0f30f61d898fe3303090dc16b606e0b35d30ec7c0289ed41f20dcd40bcf5e1a378bcc03972981a3b0be36b)
(k 8 12 0x3f4d72dd8764a26b148c5dbd866061e2108425f603cf65f60e108c5493df2a58217b4d1ec92764e0c83433090b55ae50b05b92ad07db943cd43f03c2431359027e420b074350d2d81f89c909d8f81a5b1da181eab16292e0b8f10c406350ccedff46f1f8ccffc3ec5b0d434493b1f11303f812102cd6b63595c131283d0c347fd16c6b0d1f30c1a8657152fc162b9adff46b2fb15f0c4a96b9434a4141d92aec2101cff147b03c4209030f10072906f28071f12b908e7075b0e5257b3b270b2090b03e6b2169ff8de5be50f3527c3d818a8a406ac854570694d78e3290f30575))))
(br 91
(br 182
(k 8 13 0xac082a631f93ac3f058387212408a9d8720b188cd6c0ed7cb2813f27d92816b15f022a1d8760bc4ef257cc94dabe042426ce4242a04a7cc56c7c0b18876120d9141c7387eb845a188cc1edfa1d8c46a3fe5a81531470dc98656d0c35c080f566d8d642188cc5f39093b1bc406351ac8a07dc24d672ca198e4160e06c2c673605d3e3e39315b1f101fa3b49092764e3a9243a8fe651466e225892724ca29a8d60b03b26813f0529)
(br 210
(k 8 11 0x421d0c56ce113c3f421278ff9d8e507ea4d58392d02c1fc2e200cec1c8dcec960349076aa1c80f446b1ca5bd9380d370c43b3f3590816866b8168616c3b6f211f7f502c550ea1ea4971b8f86e97160dc16b6199d8f88985272a58528e15c12520d0f1ac8b1d0e4321c8cc24ec1922869b88a458e88a1a2294859a87e5d8c4540a9027e40b5908626b0d1f18a2a5b1ac620a8586a180b15570c4436b016b36a2d8fe6b58a1c76a42c9adbcb63e2c9ac168b164492a1627cfccbf67f6749632f8e3595c74df452905)
(br 203
(k 8 14 0x1a207e81e1c3739394350dafd85b233d87e61c3739af2fc1604a58a60ba922cf635471c88e3d85afa8219d8a926525708e2a573188e161a1ab74975b1ec7276135f1fa06a1aee87e40347bad4ec274c3acec244b9f94df8ae29294a6860e03c24360b01e0bb5430d02c33375b03eb4a148c6fc5f8fab4ea402dfcf4d1c026957e0be111d7e0beb087a61f52729da804d29388ebf7f30654c7e2d9c2b878051d3d85812049b8d86e721e60494c69848b6430d47035c6079962f716162a62ca909376b)
(k 7 12 0x154f90c4371f0dc1e3e23ee17e12213b0423e2430fad81b8fac90c34bf0361216529ea108242a0e4377e527e07859149ff825248b561fc1f3e4b8dc7c188f8371f5921aa52c37078df590b458b02c0b0f0621e3ee1fe2d642bc2e2c4985a18a80bebd75f7e2bfaf8cfc3f70d2947))))
(br 84
(br 182
(k 8 12 0xca0a66c637e20424054378659af0e59504024d40b5e04b282a6253922c845292180b022a3285336630547e6b00cffc0aeb986463f9381410f903d0fb1d27c2a5214b18323906ca6040e7143e439813141e65f52943072bc1adff58df0257cebcca1c83f38590fbd78b21f75ff58b2095fda80baf9d7994170e48ebe60fce1c9144501ce67cc09838c40afa08629075f307de3d41b6f9ac2b5e8f92de23d82a038c8a4f4150505405bfca1c8c3227ca148e46205e4c15810c4720f0a8fb966bc21878e42a312fd086317b1e817140fbce8ca31c96b0f95b)
(k 8 14 0x7b87025f44d02cc514029486e025fe5c0c234c87801c9bd897035916c1a1e26a5ca422988a8494c8793206137e75e01454054092e1a1b81216b6060dd6c051a868797e80b7b27d020584818095b10c621a1e4b932d70f2ec3f0305290f30aaf6059e8310d2b8527e0b8a0b7521f50387e1c3705be86e72026045f9f824a41b04c0b0e5681e1f2fa390d25c0b07848dd6ebc310fc5b0b0310c3c4c85948b605869be992900a4f2907a27bd8586d8da80daf0a41e0e363d84ce43cc0586f5eb612d6a3dd48fa9023f1600bb2351f50f90213816d4430f9014408f81f3d7868a60be36b17))
(k 8 12 0x6e8a3fad8b6163fcf8187e497b074927b1fc493fafda640e9ba5ccc0c2449176420185bd8450362828a97e0d91d3c7b02cb8924a8287e1524bd859488220892195b5927c4959114663ee420e5140fb85c0ccc2401a08327b5b0cc921158c0c49228cbfcc98820ec243f0ec24857c61a0ce8320299859af1513e067b0a98ad8f845311c80f103330c8420cd6c76129262aac22b288a62b62a3e2065643dc99656c4909124c5053d8aa184c93a28b20192c242a922c8b643157b086451505296d)))))))
(br 182
(br 120
(k 7 12 0x663a3e8cc3c0a3798e595361fc7806052dc3c490c9e89a9702cd806269faa4c478eac84c3c93f5356e1e66b60653439650661e0b03188487d19c38726bb90289201934666c1905a7c72ca214b63ee3f31212ad1a07818140302c78806057d00b0202a197ec98fa503f3260fb219e8a803790a82b1e202c0c322187be8333626adcf434476dc03793307)
(br 84
(br 166
(k 7 11 0x4c03054be40f4310206520af207e36477b1eaa86705268e752e59ceb61364cb20f8509e467b0f9d901e60b0e4e018060a0f00b030787ca680a0f0edbb887223a453c0b148280b293ad6c43850f35)
(k 8 13 0x3c7302188730218a1c280f3143f20b022a03cfa6a2043e481851c724529f43cd48105af1241e0782dbcc0b07a28a50f39651643f179892b27f6179d2c7817368247a6c1887c8630a4e05c2b2e0f7105c8ad89f4372e478e93cf43900f95faf812974a0ba7cd64a1e25a79a87e1f90a162e40b5a7c1b32d0c16018d5145414a47b1e88a6a22836453d4d1ec7a1cb28198f1128f63c7429054c429189ecb86a3881231357d1c4df2fcaf59eb359a928785fa6d0449590b1487fe128f5345daccb8a85f1531055b))
(br 108
(br 165
(k 5 7 0x1e13d341f0a4b8ca3b1d07a081d9309846194d07ad803248d632763121)
(br 93
(k 5 8 0x64410f4a65c3b104135f6370a466229c838e812330ca780e27872229e50c1e9466250f)
(br 66
(k 6 9 0x274c14dcdf8299b1894a5307cb0535e3109e133603d1ee7ee5787d54c1e145f01d37024206a4a1e2485435a383f7855a887d3eb7d09b0eb95f25055b)
(k 8 12 0x10a1d80f0afa148ec07854d20412411488103d0c3e41f2c02bc8425b4d32c9bb24d8c61c4103e454595b356b194620cc4a9a0e105946208c72350f907cb0c40f07850fd50a0a87c9b60e76328b6622689bb20e936e4ec65e983e50a07ad9ab5862c9918941ed6e4cb22d848464922464857418ad8a65cc5208a53e6c7fc07cb281581219d90203c2a1f2860e086ffe0a21852190ac09d8b6cad626ae45b0a8a4140aadc7842090a81fa4db93b076126a0d50efacb0a4b60a4d4721f29a0ebe1487229250524a13108252435199b3f3))))
(k 8 11 0x3972783a208553e0c2eeab449356076018eee485740906ca42b2e1d8e8121514a79e93e590d60642058fc496b41172ce01eb886d62a3382e150540f5c01bcb5948285b13082468a20c543123198a405cc8520b1f70a45c8f408a81cb824ad898b6061f9250417cdd8b6061acbe45b43251502a5f20fcc54d64a520a02406160769a82090ec4a26722c8b24214edc1c231fa0824cc3597c8126b25291d0031048df42f8481c834a2099e88b90d72c3f34a330b6062f8124103a991be97c90a212141c2f91f47c493435b0eb3e6b29250f71))))
(br 110
(br 84
(br 122
(k 6 11 0x12441149183f20294928621048c3c0905efca4433780f124a6942917090d70a068b8cda82091878a442a48cd4a588b8502c1e1a014943d23294703c0f1991)
(br 127
(k 8 11 0xaa17af0342a27d8bdf90aa607c81f623c3d781a150bdf8825f90aa64d8b3fd3fb031858702e09870c4121f75e0bec820fb85537d1ac35ad8621a09af085070f90a4b75e9a23d6c570b9481a7ee21ca57efc1f953250825e62f8580fb082469a3fe02c5c0b4d22d6a8509870a482ab5e02e1257290fdd06fc0655e14436a8af0a82a7c605cd60fb090247e422c795c0f30b3a496125246855059191693aa8207e76c170fb384623a97c2419048bc3868de23652c72459fd1bc5343ea7e9bc76c170dc82096b2a997c62a8387d9c60715e57e317c1c55188aea9094fb9f5134a9558d8785a5)
(k 7 11 0x171904c282e048e70fb17af025274a2fdf86831214249317af05c2b7eb63d8f4a4019388d34069881a5b13124620b7b08553494116ca60b858b6058be621a41bf151145b22df89a170b2905)))
(br 108
(k 8 13 0x662c8a63f3090a93a52128872593049ad3a17c254c74d51ec46f21e9ec95342c1514c05949f981a5fad81652ce4a0a1e694428342c0b29253540d5282947bf2509b5e034872925bf0529a034524b0f4abece0850b238169a4a1f20b6097d22cb69a4b5e0357c54c3c29e5ab4ad61e5ab4b3a1ab163a410ae0e19c7e64a124185530f08b1d1492826b3e2c3f3339492a38149f9852ce4a962e80f1925914f)
(k 7 10 0x8c920ec1858bf670174abfd7052957e7083ecbf52f294a55dfeeafa743c45a383f2960cc8a7872330a5cb8720dabb604a9814afa1495aa9a160989282151480a6ff2e1c9a53250517c5f08e74415385076442941f2fa2fca72e1c3f7215ac1d32ca57d340953250f71)))
(br 166
(br 120
(k 8 13 0x5d2d6a1243c07521485d1c0261ebc9e1f908d89a8721ebc0cc5c7d54c190d908aa9f0a02f142f15b8aa0387af1543a9e338a61e61486eb64680c7e6bc5c870bc40f0fc9ee1ebc05e1c7d54c5503c270e9f0a5a02c0c0d858cc181e07892329e0c90c88420b02d5c211b2fd9ba06f76bc9326817c60f0f9108063fb3e8320be300ccefe4210595c211bc9d10142af18cc3c8738c1edd53014840c3cc4f234160a3f205c2c26dc70e175e028be170b5306c030b217b79)
(br 84
(k 8 15 0x2aba0383792a89a26c393bd8274d3d38858f226a1d542691954f45b81b8cb8872321caa791321c877b2719453b7710f1943f93d83ce1c655bb885b8d84284ab2e3b50b0827ee9b1b87af1bc470b08e170f4a0d9956e1c6176b0ea7ba0dc0314a3843852f320c0f850b0f903fb4d96bc6170f5e49a6c432d42f8d4c07a181a21c285d2bc828028dee83f2aa01774aa9a138311483c9c07c2a4556940541cd8230c8a774f764831961d0541eedb852879ec9c270a77414853d83cc0e8b85e60b852313082163183874f)
(k 8 12 0xab04dd7057908426bf88fa8fa0e15f4287c92a6b28d7030780f94d074bea64d83febe424a298860c0f10c8dbb889a0ed0aba424f0a4327b1c80a0294a1f0e1ec2c250f4d1ec79269c90af9f982f1252945e20174a4b0e0a109ab4a528bc410a94961d7c3c14aac3f05c292847369ece0e4391d2104d23d5129e43c0f064660f0f31e48d3f040f4393c1d13ca47602d3439cf0393f3cf652a61d7c548e4a9871f50dfa9874f852510f96cf832047620914a91050cfcc2783c3e47fe4c22ecb2c9a8701e6393f3cf5f13ec210787c8393f3cf85795327)))
(br 190
(br 84
(k 8 12 0x2dc7b87030b73f54cd78f209c3afc0d0bd7c782301bdab8e8f61789e882269a214242f34101f6790fadc81f76e06904750987af05323a71d5c55c539c61c712a8e30f4a539c4170f1bf8f0f0645209a6883a9570821620a4826325bae40f3872a87c7a781535a28d6de215050c03d3504bcc218a4fc0aa186a380aa29bcdd49a1a0a98c52ba04540b9f83aae52148fc01c88aa0df8136be2ea171f905c34542309e47aa21c2a08ae26c1e6a95703cc5cfd4794f290b05)
(br 120
(k 7 10 0x58245501814a402e1c0c0a0ce1c9eaf0a0653c1e21910e433061253d2e4d0929e0b4b8db550f5713c4114858aa1f1e0c9b65f824af19870f26423e3c5527ea99870b0305215bf2182a290b0579)
(k 8 11 0x29de4a78713a160f02d28520b29c3c5f2e4f3ae0b7e0ede449078bf7f561f94f1ec0612a0cf2760fc32763a0fce3c793b0af4e3d1d26858797b0524a7b2e6d815bb198a4fccdd2e494039136c42f3ae0a1bbae0a23833227a0d68267069f8e19876030524ad54d0b07f16b6e1607aa024cc2b072e21d6f5e10ebe532557478781f96b0750602c54524a7e60f9723ea31efc410bb7224292387d70571)))
(br 94
(br 222
(br 84
(k 8 13 0xc9e8298f024c48314c2e097b1e818178f2b8a63e8f4240c742709dec26429ea6858520a8a49aca2085452ae3d84cc43eb890e43cdd38c7db3d039710e066b815c7d6161c03c63ef9c3ec0df44a01a850fb030fa862458ae8b850387a50f04736830628e913d4f07f18ac899310f0d03c92820e88e1fdbc858d68a52638188690666fc0d20a288b2920843170d0b150549a148565c0d315b05)
(k 8 12 0xf2160f0297e8b4f01407e5c9e7a6d829280305910f467050cd3e0f1c1507424208240c21c8df453330f850060a0f9101efa0283f6c942c9042515050242b2f06e21289aa60c88cf6499342c23979b10c0f5f1d5220c8a457095f0f303cfef61083ce4fcc1c8327f1d214b83f04418767b25970cd2201928785b1f0b7a2de200c1fa22587056727012b62b824a40648683be1710c9219578503c6e0c8548644150c833363d8315c0b1520c19878182a0a822142c0acddf9087b554187f6330309790f1))
(br 206
(k 8 13 0x1e266499d5221e648b580d164d66e1f221d28521509c919b6702aeb8f6deb8521e2124527fe0a8a534151f95c171fb869896df8bf155305054310a97e7e1f89bbf298ac1c985b16c530e1f204d294d7c16c0c4ace6b0ce0c5c0d0069681bf80666125281257bf2975972fc0f1134b5d4bf910190f90f116be871029483494270821e21f25309c20bc878df9980a71012f21e2028f29a4e09d3441068180d45052da50f1c44383f4fcc4d1ff0ed9c9c050fc0abe16c3e44d5f277901519e3ed94a0c87c9383c4051dda8339d9383c57e0c03e6a4625a83e66c9c190f19121)
(br 230
(k 8 13 0x3894ace7ee27987fc268ffb889d7c970242e6c198e824215b294fa39290f10520a0cc16824b848a6410687b88590d09a16520584857a51987803930f895c849c18a6e7c37048b8921f6a4733f24f0243266ae1e30a2788a0a149b653050343dc43b07e763524b1c93928761d0ec3b1d0b012150eed6c4154b9702a9645050cd3e0c22c14621e028821e29e0c4764e1887890c887a1eec89e418f764c44f0595c4f65d736c97297661c0c0b06887a55f9ff80da55f988faa79708a5210e15054c14411480b031180b7e7363440d1a7f6469288a913d4d2d)
(k 7 11 0xf34a1ae0af37e4f36c4d6525c4f317882c383d2548867069f8e104134a024bc54c0130a9a5e207fd359405872525c0b0623c0b0e02ed80f3f36285f3f30ff85a6bc938330ce1efc4104d293c0f0653e44150cc192e41a788f13d2812661e05790f1))))
(br 86
(br 222
(k 7 11 0x4f024b74e36c2c7b0f474843d53cb8dd87126eb4f3210d53b03db051ca913d0ce0d3f1c2abd8f416c0e5c1e4798ed38b63941f68207d86bc81f614904970b8c4361f7414e504a0a068a4f7753cb4d50cc29208242c07d99908e87601607aa432e1081d0d59093aa91411484c81e887e4462a0a03ecb43e81c88db5b1f484943dc40a4b62e5a06476440a82bc87219830f1)
(k 8 14 0x1a0b4bcc3c2c83ee1e5fa48b59b85a7fb014e20f100cb63d49a3a82b07b72e1f20cc3ccc720dc420c0c5471290f4c4b4330f19704a5a3a878878ebd71c58f3639441dd8702af2dd0fb2d0a43c416fc208052d150f91541e316a63d87a7b1dae8763a3544ace6deb9aad60a7083b0607c88fe31d5711240f02afa0c31910f12102cf2174887aa702af8761f94f127b60ec3a169711fbadb05bf0cfba3957d227a19c1a7e381e054188f4f910f1d3))
(k 8 12 0x263d23c623b0ec741627a4a79274d0b1aa7a048560e5cab1e69c3126938780f1c7057748907884d4392b39381e07a0846521579050410ac1e3826f203c16498fab35506459ac048799f98095f21e2d9c940649282090f311a75e49d3c0c9e832260560c6a949e86631139712c8b2da68c42738ab8e229e2ebc150b84f174a245bdc17eb05c3c6fe3c3c0f94f8eb7e2043e5a6478fefc5429e99221f254a0d237e820798d61545379be168a85efe2c89106bc055e64cea91bf5b051c435a24727e6028ed9c9c050157de4310c8540c49d6ed4090a8657e0c0a82c880a71d5211f))))))))
(br 180
(br 182
(br 90
(br 163
(k 7 11 0xf4230182aace70bc7c27e1964fd41783e0ab7d65a1e9343d6496c772e4f0b7261656c7c3f51f9948283d29558b414aacfd4055b672f5f2049a4f07ea8a3ffa7d027a5e1eeec38c7c3cc1bdc7c673f5811b039708281698f93e4bc09482b592e050f1)
(k 8 12 0x1d2781f8107cecbc814f83d1d0fd5265e321c9240f978cacad80b829f8e435829c65e924985fc6328202e3eb203a7a332627e4ca56f72943c4be2adcf2659ebbf04619930656402b592e989f2fa919cebf07c6cfc327ea0fd48cb74497c8332655a1836390bc647f8c44bf34e2435c0afc738d7a65f9f26cbf7e9fe4a17e7c73cfe982e1106cbf3eb62f85c377f26248890555afd80b075acf6cd642f0b619596b0667c2c9f8d9fa89771074f43f505e329))
(br 114
(k 8 13 0x2f88ed640e474fc030b8103c058fc807176a8461f63abe21cf7e0b1717e3a7e5fa1c08061782c94ec4422979261638c3eac3d178531f9050ab7603970968fb3fb7187c088a35859d8a8221e8a8260cc63264a2f8a9789212a18be2a0a044b2663a204b23e25f967ac73bfeb0d0c2d0c57d3a0f1930f5b02c079c8b83586c74ccfc2ca3ecfec760376e7ea8914cd63fc62a2dcbc1f0f49410d63a07a643f1dbf0961e07cc8d63a8612c14630f5b0581e2f0d6863f1d4529)
(br 84
(br 66
(k 7 14 0x3f513e593f51500c2a19070e6bfad064fd417d69923e06cb20d87894c1f6b9ff01b9ffe55f3f51502ade550c82f11b0b078100b171f8641c1bc9154367ea47ddfa084e02c3cd4138d5141419228731f2bce60e1e8fc2a7ea365e5226a5c295543c44e350f1268607a97c54142f8381b1906c5f59153f513cc432f11f2f5b)
(br 210
(k 7 10 0x887eb21f8657c41c1f0e5b7569fa888d507d9fa87c2f02d68a81e60ab7864390b07810aa35c906b6e1e42c1dcc05ad17e0d9fadbab40e5e5203a05b90f97f805b9ad052ea08cf892b20e0289f65e0f1b75b)
(br 222
(k 7 11 0x164431faab4191f163864329f3c08a8458101b731f0bc7b5a0586cfd56402dbab78ca40de480b0ddb8d617ade34101e94a3b986b471ad0e04ad1fa86e151f595b0b6b2430528e40a183f031986565bdc718b90c0b0c86cb6b3d61547e411ea7f26378ac8d97a99920c8fc926595b0f107)
(k 7 12 0xe61a82a731f5b0b91f5b2ff01ac9f38fc93ea55b6480cbfcad8a5cc1c79016e6b414b9817af9d287a2f73ad09b5b73e70bc493e70bc7a27ba9832299b7307064531501ec9c08a87d88211249368117996464a5718a97c8824930c5e659191c7022a3e21cae65fa17e29aca4fd4038e87eac90bf8d04e73985f8a6b29137ce10e4d3e1faacd286a3d735b4fbd9))))
(k 8 12 0x1b672bc8962ffb90734d8914c1c52838f2b93f50525b890398356e69f7b2738fd45fe21964a60f5e172e7ce2fc2973111cc762a016e44f747fbad356e24b9ab1caf23acbc5573016529fe0b8656d341d7c4f04b57b6104525b05b9052e60a5ce240cc0854820d949fa8297308cbdca0e0bc47d12b69ace5c87ea209076e7955c7df2819bc81f6aaab0707b022a338e7795b956bd07248303aac71adc0f3ffb20f41ebcab02c0d06ce3f200c266619878263904ccc330f432482bcf534af131d2acaa1e32029571f65caacf34a3d155b0f1))))
(br 166
(br 192
(br 112
(k 7 10 0xaba43e23ffde9f689154b793157bdc46f1072de35fa0be17625783f6be723fe07e7eaaf6f11b0ce4a13f641fab788721f4f36723314148fd90ebd2554330667e1503204524a05ccc1d13230135e930e5a055741e02e436f3114928123f0a81507b787e151bbf51bc17be208744c8c0b2c90c6f0e426bc45c549cf)
(k 8 14 0x7a68a0cef4fe81ff5f32fad61c941ff7905dd092830b054920a6e879a85987daa8cf0fb790f206831f905f4d5bb3c0c8fb388a0c3fb2abcee87884d0e87d82fbe1731d80dba8281bef0b1f97109edb5980a4fef37476f29f6134cfbb1245b743c4268742c292485267250505ea35253c87e7938c51fb0149f02389483f0ac981b8faa8d57cea0583cc0c852aa0b3fd67178b13c0a0f534159708d8a9e0582c081b9307c443fd578ba081e3d8f42caf11c36160a521045c231ce28ea1c8b87983239831ddd10e791a858e20f82e367b2e06cf53c0b33f9c019fe82f5ecf1b2bd9e6787051f92d))
(br 120
(k 7 11 0x10c7c9705f18c53a83f68e1e0bcb81e1937086752387a5c6e17de42d3dd340c9b88691055d420836b65a912643a5579170f0cc2b2e0d88e1b75418150cc5f8de42ebc05c74f43a8450c2f16983b5e2e1e579d522578ba495e1e888492f391194f)
(br 84
(br 122
(k 7 11 0x1367ea02f34f58b39a1815c59b2f1294360cc173621c5832365e2ce1b836162950c19476f703617367fa0fc328e0cac81ed549a450c5911dcc36e31701d2f0fcc3f5d795e064871fb1f906474330ca0d28321d38c8621a38fd886470d734fb)
(br 112
(k 7 12 0xdc5c29470528e86e616d2487170d40f8743a503c3306c0cfc1798d8a9c604e041309148451c8c04d1c2f1398591855439187a1b7b8521501fae6178b8ed42e6c10c7d6c5ba51bc175b2bc6e5c0b6867fb4a08287165e20ce3f6863e6e0bc47fb1671d89c672204bc46c2fac5b27e940905d6e5c3f27ce4dce358881e3390b0536a5b475f)
(k 7 12 0xb0f310cbc42947055730be30aace711f00a5e206e5c6e3e3a8b72e2d9b8b68ebe1d686470f0fe5c10cea1e62db38f8b6be6e26cbc49b7301e7c6475f0b4f74d07a0b97c747b06cf5342c719704c4e2fb8878367106de406c5c2dbdc238596d7c16bc0c51c140161f8c86499bdcbe8e162a9e4e32e06a1f7ce1aad8716f703ed7d543c828ce5f35870fa5)))
(k 8 12 0x2f47023128788e169a7797b38a50b02cbc3334c5e2169f36178329e278bc3f0407e0811d7c2cd40acd8f2276eaf82a680a0157f744f5e02cd55602d1c059f11d9c474f9f9af92e0b9b03f06949f1251c3aa7c8e4a2da1c8d9c290a84a5a9184a5a91b385cd84a231f8dc29025251c37846b62e75a187e097e781f907e43ee949bdb017362a96d7d3477add9c1505f0b250ab3cd892971251c550fc12f71))))
(br 190
(br 78
(br 112
(k 7 13 0x2603a1ea86058bf112082474fc0e8882494cc43024943c0b02616218785a661219936168220c2c448c3b0fceacb755a0a480b9b169ac08f147ec2381208ed4c5407e082fb2301f835609914747ec0b29e99062996a5a9d238120c33234107425833b19)
(k 8 12 0x249563b830a4f483130330631444f479294a622263a04c7b121e84e9d340b81692334105c05dbdc1e37e662252823c540906fc37916ec450fd42c8d4c549314e9aa5112998e3a87e23110b8edf9360a9fa85948288202a0c6b85918a8bf11330160a08b54f4a65c14edf74b96e9e44c5bab475c407dafc6e9ca9db94abfad350329a43d781545058654c16c5b742d1f9bfa707937c87d8923c878c3d2811c11e43c6feac3c04dfec1f63b0fcdb8261ea0ccc350f0d466b410c3382230f095227949ab4f))
(br 90
(k 7 11 0x2489ddf2d4227e691190a403c77c4441150b47e60b90ebfbe537e0a05ebe111536d5ebf299714f0e4d094327e65c9570e03c6fede642fd78833c937640587a51d445c3afdf8199d16979fa85802858642f49b74f)
(br 114
(k 7 11 0xd42d870b50f724381e37e1ea9db8d589538d513b74d04426dc85b0e0ddb85807edc9336fae208a4b6fc1f90bfc5b720a474176ea60a2a8229a20f647e411c38120b53053aa11bfb79703c44d5b85fe3f2226d87e494490ac894e43d681f6532b6fedcb43c07848544d16c389a225547e76407a187f24a074cc0920819f80b03078a8125549b72f)
(k 8 12 0x17d68174f0e278825f6e2786a05178bfc050161eb53edbfc0293c2f02c3d68830ec3d383a0f21ca60a21ee487dd4f07e3a192f14e1e09a78149045c2c14412f7f5b7af05e3e27d684db901ee605c58be1e9c43858521d078520fb05bf074dd07d878520aa62b604190586a783a0a866041a5f6ebe1a8a64da7087af22d4e9c3c2390ea60ba70328e5305db97ec8a755c38ea1110fbaa655a7db82097fa240f27d5a7db7f802bca46debc44a9d570e05fe9a6ec38793c13776254eab0bb901e4d2261efc17f85b0fbaa6375161e60ffe4a7dbaf866190f5342919cb8aa21ebca74eab0fd90f1))))
(br 158
(k 8 13 0x21ca76e0694c9e5881a5b4bafe70ce0696ebc3c0a3e01a0de1d6ebc3e9c1f1ce358fa3d786b4b2386e6b1fa50ce96474f0271f8b5303e8e1ba681a5ba52794d7c9404843af5294c565c154f83052150502e4329970553dd40f09224f050cd61eb62988e533105c23430f0be53c311c963d6b490913f4a318461235a1cb845631f8afc14d846495f0909409496b4707e8a218fc9212a65205b4a1e44aac5b162175ab5c5e781a0fc5e385fa7116599d22dac1799ad7c4247cb51c33f4c2453e7c5a98c85a0b43cbcc4d8485ab61ac7d0e5c2d678cf1f7353152f)
(br 178
(br 110
(k 6 10 0x5399c5f2749ea05c3d6fce0290e1e03c326ebf2fa7af2bd7e5b97cce5e0485d3a6b043e5bf672f878f968bf050872daf0f71)
(br 206
(k 7 11 0x1917e4e710f31c16c5c87b75e05dbdd377f2e05492238c968150324e3978190cc5cbfa9d3731ce20b9ac5f543db97019cb8e21e0a8296b7b80b377e2d86e32064dc8ebe0556c32ce0cc0c7f61d7100a52150c86e938e5f6e1c4cc2d1902e8e0b899159bbf0529cbf052bd4a33b06fc9cbf710fb9)
(k 7 11 0x49370d69ddf0b02d3c2f37b836635f4ddf8a7971ac143d4f09382124328ed60cce9780fb5f0bc1617cbb582f3ae20280587dd36cad8707db88e5db04c7f71981c3d3906131ac2a0b0cc621efba9e21872330c8ba5c43012d64a490ca382e4305432dee2feafdf9796d797e36c2c9f8e07a160f27814e36e1c43c9d370f22e17ce2f80b96828332d0f87a7afb9)))
(br 110
(k 7 10 0x3c9e35d781e3e8916e9c578495f020782ca4458dff7e9f639d3f56f5e8202c170faf5b2d02c5b050b43dc42d878c129df96cbcbf16c54e0df97c488e17a581e2f39b713cc12fab1345b0522cb61e065745b232fa7cf)
(br 206
(br 78
(k 7 10 0x8998644117e662235916a60885efca49b374458b531505017092082e22660442e7a520f40b7617ea42e462b2e1561f6ddd303c40f1e510423bb7e138d622d50bc580f1bf52ad878662d87896321522c191f987fd4c8b6b0a4820b84e0852199de908a07ef053a33165b01e39c1bf0fd2f)
(k 7 11 0x66190880b96df85b2d078d788b2d96af9c408a681e21885cb6ff1c14e5395b61e202a17bfaf2d00f193bf710f0e2661909a4e55b889a0adfe3cb8b93caac3c426ad93992bf710f0dfe5a710327a4b819271cbecc2d8dcdb0f02a0788496f6e5ebcc73883397028e21e1e37e3743c4e2a60663ae21b91c196f712e06493f90543249e9c72fb7))
(br 214
(k 7 11 0xbe578e7535f0f109a164fc70dd4f5f1b77e41a78311c92864925f8f6e14c9ef200af211bf3754e2407893e0c27899cadd08c3ec15e6dcbf6d81f61dbc86d3eac4d0152f065f876a6234e11f7521ae3ec6c736e3c81e9645ab01e861911d389219892fcf)
(k 7 12 0x54ea5f8b917aa24c2c0b878e480aba8522e1e37e13f562cbff9c7102c1e052796d68525b0537ef22d8240f1575a70644f1501e37e21a085a0f10903c455e45b45af80a4b4290f1090b41e28392048a60f14114c1e2537e4b83d6c5c532d8a607894efc545303c9e5a4c9243c425d41d2d832067056f3c5d84872291d0556cb48b25dacbb2487f239032d127045b9dc72fb7)))))))))
(br 192
(br 102
(br 166
(br 105
(k 6 9 0x7dc2e09837327e1f90c2e02495bcc40b095bc0b9f8e8dd4110c36220d84cc998821104482813f39024de390ec1ffc5bb02205c0cc9140c547499c3c47a3519)
(br 112
(br 104
(k 5 7 0x5d8feba02fbdbdf452537cdf3d230bf55e670bec82b3c549)
(br 62
(k 6 8 0xe31f6983e9ee5f08a4a23114130b048181609492fb0722631474cc09490be120645930462649228164503dd)
(br 48
(k 7 10 0x9f0a8e457b4dbc40fabc541e1f2363f83666391d152b2548fda04e3b52dc3910c6f7cf4c392cde57c2c699a35ef257b4ce404998e47c1a9e6d4436d4f716e720ef3d66f2bede7487c59e4d0eecc356745)
(k 8 11 0x3c82105bc491e849fd8227f33d7cb716b6c3708825f4cce9431d0765fa0f9b6bcb112879a28018798e8be816f0330f31d10467628f9b78ce8b26229027f6f2fb6f91a63b208481e4101f66413fb0bed8adf2de67acc3ddb0e58a0280c3cdf474db598cedf28a9fe03ec5ff9e3e9665fe20844230f114543ec1d00c4a150443cfed7ec3e40cc7e3a3fb0f3102be621a7b8427fae62043f933fdb52d4c6199bc7df4c219fd9147f1daf6f11b))))
(br 175
(k 7 10 0xec092a9147dcea2195c2cb3114063f221c45cf09ecc94ec0b0fba0d7b849da8fc852e60586d4a14b99fe8434ff10c363ee8d07dc2f4cb3374a476be03c46c6f300c7a3ee750907dcea8a379a34647d9cdd39954730f8f6fe1504c7a3ee361cca4ae163d8147a8619c5)
(br 182
(k 8 12 0xaf13fc1f23e75852e61cc290f33f737d643317af9ff37c0a8fbd785e61f71f0a5cd3dc1f85da64f94c59a6059668a52e61f88e22cf8a87c89f11454136676be024c42f31908ae61729630e452048c80194b982f16160b8be61487c8529eee67e39d5e3f20a7a5cc228187c8ac08760ec9c6a131907e40903e43f22b667a34ecc6f33287c9a71669829af69cff839d38f51f91e4db2511febeafb33b9343)
(br 189
(k 7 13 0x38c2f99916fe3a4f86f0de28a87c805929247e6513debea40a87987e198fcd79d2030fed7178c3f0f6f38a129247e15b35f1fb124fe153c8f603b318caf0fd496a1fe319c31e15f253b0f6030902b763302c0ecc7b0140de47f0a8fc3e058f88173f27dfe2c96042b87981e6aa1b228e3570e69eeb58b0b29)
(k 8 12 0x6e5a8e4361e610c52365718cdc339fe9946f1f8b012698a58dcc4084e3f63e420d40bc23d8d4b4a933c3f1b87c8f93c581ab7c86f9fbb71becf84ec050ecd7757c9410452c637af0aee60480cab83ee6e1e1f21f6709d80fd848f82622938f882a1957215f01f63b14b18921203cfcc3ee208ed24bf47f2190221b2867c6079f9b798ca3ee04ecc63b520c68798433f2b80799ff5b4c42c622832066e409fc3beb0fdd5243d31fc7e42135e043af3f1b4483f21cc8647b5563c59379))))))
(br 190
(br 176
(k 6 9 0xa4233e2f8a9d839431f87605157ff0fc763a8467c2288ef8d51103cd7c56a41ca085e62b361f846751fafd88655df02c11553357)
(br 206
(k 8 13 0x15c0a04c0cae054f50e94b2f02b98cf2f099d811048fb8199784f49a80a62ab81d02d498b363a97ec05df198665eae9a13657410f3359a807a9fdba3fe9a17e79aa079928bf6cec6d9d8121e6148ea111d6b1b4050fb88e2b9a7e87e053147b6b6f0a4220e41e96aa0ab7ef83a2086a39096f1310422085bd44108a5aa9bc7f09330220a0543cd8affe108266c5f88825ce66dc07982866ae0741d05a9024db3603c327e62a87433be33574d1d53608828ea3f319aba7a817848447e4111d024056b29732ff)
(k 7 11 0xaebe43da8b59b0aa6fdf0bccd5f6441049bc19c79ab81d3303104520b5e0fb83ee22090f40a52e60fc872826a21c7e4335491c2fe4c7dce56bb61087e331f702e3ea248ce1ed784ec154a55c2cb785e09ea8fd8070204dbcaa763f87dc7e3a4203ff6a162a40fb39c5bf112643f60581e63f63a0e4d499038103cca47b03edc2db133b094f5)))
(br 182
(k 8 13 0x221502e154b02b5e1d978a38af8f31ddac583b090921252e62bc7e4153b0331c898ca1e8211194543e43b1aa6c2187dcbc6bc0f9054224f74b04407ca7da1a385e20f945658b204493b07dc4411408a881090a84f78136cec443152c9c7a05294fd0e481030a9aa2240c580f318ebc0ca4bfdcf9c9b188ec079373a03c0e0504221dabc622a1f2148553a0bc081231110fc3b15056bc09315f8b0a53a07cc0827e8bff9c1219b9188363ee22e63e20844122f8a8656b4f8b23f410628622229944331150f989)
(br 176
(k 7 9 0xa8154521a083e218e8d68a220a42b260485754830571446fc24a089227f97848fe2210247112fcc914574c239143cc228ffafafc091022a8a3e08272160bce4742fda6accd5db451f521)
(br 206
(br 56
(k 6 9 0x22359482e11410f6234b01848d30901302426aa0b7882078848416b418880908c090486640f1166964d2f1900f1705e4d04d53a8bc240fb8e4f6d6221fb0c1fafb543cd0611211d)
(k 8 11 0x22cb421db1aa118b10be862f0d981121db354117310beefa8221ee1781887984845ccd517c59aa1121cf0ae2a114bc0bc59af5504420fb837320283f6b90fbb58e9664cb5a28887c81d84905bc411a666120fd7c84390981e266223a108be123747fc21e107d88ccdb82a598ec24d54105f9e138becc17d97be8c8fadb2e4fcdbe1a8e94b2fb3450331607a081f77307888e63b1fcbc24193f8fe39d51fc1fb3f5f04639c511211d4f3))
(k 8 11 0x1cc82110b62c048db3b1488b98730b888fbab163ea1aa821f23ec5d7829730110b8ed4c58410f945d781204afb541c89f6de6d623a65fe0a8762f8e908432f8e8a424058198b7e2204a2c6f3204e41ff17f83ec6c86bc111082fc52902452723ea2a62c8baf024be1c86c4ff6f311d3e70fc9e2788bc5208a47fc2c3b20b7876290ede411399922c823a90886751f472be120e7141f76b111d4fbb7))))))
(br 114
(br 166
(br 97
(k 7 11 0x79de163fa0c3f3f87986d43025fc3f025fc3cd7ec6c778584411170cc1e867f07e48323024336d0f33fb110c5729044ccfe962644a520884a861e8a208bfa22091b83ee088250c7e8a10c242321888fc4c6d548120b5f1b50c7fb0de6bfa9f85110f39)
(k 7 11 0x23411308125b302281031f9044a4f4bb1182d0d83fefa1612c3ed540e5c24a372c7f0a906223600c4afa08a3902361645051d41387c512be75250aada5208a088a1048c2cc1259a24626967b64aab0a1e5d88c0fff78183f0887c8d91a2304906231bcb2ec7d672ec065a0fa86d97de4696f763fe160183c032cd2d25542505f63f23387ebf69a0547d5f43f076121115efbb452f))
(br 190
(k 7 12 0x208982225149e86624a595cbb3b02616065e2b976760488725dbaa875b9266dc2c0e5c1184841550482c0c0908904d40b09647960cd2d555c3c10e144423090126607d0a2209730130aa70fc676f5e063680b5f3f8487e33548cb857311350e404846dcccec3a87ab8e8111045396861acae525490c4474110a8a51442888540f92ca08893f5290b05)
(br 182
(k 7 12 0xcb12b21f8cc9a0589964650f411ce764682c146244b9d9444cb39c0baf32db8763132c48a81df387c4413eedced021222addce1f297301e85c08a87332c0816522203d14590b26c6d04408a902b239af87636127ea0788a0baf4d82f314d86b0baff80ebc0b732901e6a2c9d88a6207dd1416e62210cbc53e1143e7ee3f730985)
(k 8 11 0x89bf22454d5410ec3b0eb98481d65a59154e22168bfc04885d69c058a85e82178494e07d8d90dbd78161cc74240f29c7365a7d97cc74440885c3e407a7d8720f5f3cb41351662a1116ecf2f410bc2409028221e219903c5e8a01e2e82398bc24394182f3f506e5fd0f967b9b5888fe11211d1f15c114be16242a1785e5787c2a08ea2f07e25a49784912af87c28485e1fc743cc0f450fc627f09212f5))))
(br 108
(br 166
(br 78
(k 6 12 0x1e9248b0887cd66e9229342c599e914740e44c9413231e496925e04c3ac5bb248226722cb43e62f502c7e7d24a0a1b8248a2b8246f52458246e863e932197922b183a41110f)
(br 66
(k 7 11 0xf109f64a04846c4629188629254703c46c14f48525ea414b4f0929602c4c432245716ec23e586d316f11c2c364a0a31966ea1172cfada14904375486e8663852d0330a4111073658857eccb3d30aa9e63ea7d83243898518ca4943c6581f5bb1288df53cc1cb78efbb1fc50e4a16451de873e858257d6f00a8faf7dda2cfda7d8451f54387245cb892f)
(br 210
(k 8 13 0x4a3adfefacb06ffcb7f10088eef915f765e4053444a3a2f029451d178172c2f10a2f3f96e8e96c383b2100c14044bee1452c50f02ffdd9fb32c8417db7cb742344e5b7f8e81ff7f14385fe2d4387fc0f94488f2f64cb7f52fef02fd30e85e5217e2816059fb9fccb02c7fd0e1624030780f6f2286422918942cbec2f0f42ca40ffbf8a1c45d9c50b40ff9ab7f8217b22ec8e87c803870f14d0324527ec1f2078a68842d74399f8326e0b41e2b2090f71f22d730b1141e2423a02d4fb73108324912c2cfd9c2078bfd87fd3465dd87d990c8e895bfc3c330cc067e01bf86f6587e61ff45bb1503fecbbb492fb3)
(br 222
(k 8 13 0x17b7764b402be90add0663a2187be87f71d62edecbc83c80f6f33fb7fa7e855db2c5a23fefea17a886da22bcec87c9b21e29a1e41d2f4fd017a1c585e1217b1a7d8471d45f53163703d8c211b0f9d92140581eab0a5a8317bfaf7817be85e5a9e64799fec092f0147d1697cfda7d9de17be85e5a3c81f59ff85015b45e9a1f26e9343a1e30e22cda212783a5e0bcba458ef78c6f221b6cfda7d86ff1d0793c03049789e0497d7fa798f63927d81e395ff0dc6d8103d8c0c217f0c61fa21f2064fe3a790f1b3)
(br 54
(k 7 11 0x8132d0d7cf9c05278450f9730de607d497ac28fa82f2fd4182f872785e6da22bce29fa8868313c4468a6b68dd42a6bc8867f2fd3084834286e5e0a9fdd408c6d94443e4853a8443c42f0bcc450b127fa448240c85624933a84d481e779790b120901fcea56d430f69e05024525e3e9e43d8c3eb68571d650423a0517996db0e4f2cd8a1c81ef63af24183fd0f851642a21c5ef114fb)
(k 8 13 0x5f2293181df38134a3a8601e1d4fd790111d4fd65a940fe7ef0fa3a6a1163bcf66ca178de64722b18120fc75d6a44515cc5ef1d113f502f7f10223a25874bd3f7bc3e8e9a89e129787e04812da867f11444761cbb03f044f0792843391f6a476cc7d46eb2fbc9a0b4bb1197f7a7e81e1d350256e96a7837853a88a223a0bd494be1c2d05a5f761f4fcc0f2d2506e867f0e43f677a386afa223a428bc4511c1b31fdc209ba13852d870bec452920a68226597a0ce920816064585ef10a110f278cbbb2fb37f53fd))))))
(br 182
(k 8 14 0xeb985262352151227e59d8821122c151fa83e72c1508b9f389acb89062733f0a412861da6ce6330a07c81f25fe8903c5fe0664ce6094b2789b18a1acc28598524cb20f0a87c8291173cb4fbd90e63ec5803e4b6e567165ffce0a90c0f9811f1f459059480c81c088ac6820b2e70213dcbc50c2616bc3b026bc59b987cbfc04854ee240a9a83215149d9941d848544fb2973cb5f0c45e1f06205296581b292f3f50be121912c6e5f1f8b0443e8108a1b3f50f94b983129208445fe018c4b91282ac86a050440cdc9e0ca5c29054b8567)
(br 158
(k 8 11 0x3cc0fa0b3c59162b8540f2484837048aed63e42be4a049041d054338a43060a824098b29c85d4208252c3108412969f63eacc018fea965ffde4d0bff3c7c2f8c9521f2f908326c84e98bf7f125e0781798c4832ae523ff95d361ad0c4563af4101933b3ea4bc454b58f801b5d4832aebe2a4ce7b6b1bc8a1963af2103c0792d78320f3f30fcfeea0d43d244b1deb35f21c7fb3af030fc9219570fc867f312f0985)
(k 8 12 0x840dc7535bfcff44104a2c435e458857c448a84d5f6a9125e1232de45ed54132d4e17c4888812ba24540f1784832450e8881e2f4113b2607d437d2b35f2cc1fbbf11211fcf0cbdbd307dbfc0a845154e02c474c05078847f3c3bd172c21890469c7788815894dd31143a8b07fc0fda7f97f908faf80945f38128b108f8434f5f721ac0b89150cbb30f1aa2274d7cfcc742405e989f663b0ff71fe83115a6678f81e9f6d63a2201e9f6078fa7e879dd89539a64fbcb4135))))
(br 166
(k 7 11 0x1689a0c2d46816168281833063f2166875f03c3f8fc663b26078cec81bc8ce2080cbe5a221e1433411329e1d3d074111b0502c196743819687f66c81bca0f740303ecc4d03c5a0fbb3af2dd0e07dd9af97603003e379216cc3f640fb03efe63aa7a81f0a5a4181e4f2ddd6755)
(k 8 13 0x3a17c85e4a7cf22c420262c42be024be11d30441208908f97f8cfdd10c48dd10bc82aea11a7b920c1f241c58f2832103a3e2fc474c7f7104bfdb35fbb6e19e2c1d2a8541221754197a92e09a690a1f8e819d906675d9af0f2bc3f5d90b030672e0ebbe33550f0f30a9eae21811431f8e9bc3f0a45c3f5448a8582f181e1502c12199b0063f285313287387da08063f23382b6f161ce06820985af6d)))))
(br 120
(br 222
(br 182
(k 7 13 0x4104a48672b268c8125b02e1e490c8e61408266194b6f30551c736eca2082e430f0a828490a848120cad9b8551f70b924718b8cce8b6e7084335b4fcc2819811641b0fc9064847dac0c2c83d6c07cc84854c41905c1618c662e326e1242c2aea248bb2f31904c59048e999a6850ad6c371d0f4301e2e1500b760f433107)
(k 8 12 0x91b885d62c210dc030993064093108412bf0616e82d63712ed6699b848b807abad854490c4548403c7cbfd4eb709750121e0c9b86e424e8e54f9e024c53a1248412ea0243c09970241f78b0b6b0fe12688c9bdcc2b280c908269a419d5940a8a5ac147941852eaaf6e084640588506be058ba45ac20c2c55d69c6b10c5219570061e4f090e43ee490c90c2f1832330581b4f012f21e0b4302a438b311242ae31261426c2e162f31b0901e7f2488e2a1716248362a42ea1252316198861e19853707))
(br 210
(br 166
(k 8 11 0x3c111ff180f370eb521716099752f30f0fc55759703a662187864dce3458ea44b8de53dc2d344702c24473242dd40c97e83ccdc048ae16ea4b82cff8c751d487ba5b8902d668348c59580931064dc0fb2b8d167e0f2067e05a48162aea421888e7e054ac1e86064dc379598e98320aba8567f024b86f7d0f39c19872bab0cc327500fbc9330fb924f87c87a187d031f4f2667e3a08666490c9b8660b7501e8617315b6d)
(br 182
(k 7 9 0x7e063590c3c049981216cac0d240322534666c5b03e48b2df3db82a214596e24791c859be9581874a19bc3c0f194bab65013a63d84c061587d5803078fb81e2e198f613bb07a187a2b155b31)
(k 8 12 0x62d852786e830e5d484224bcc3c11971b83785558097908dba7e980a03c4412370fb16d579e088191d371fc09330f4a65cb703e4b7661e9a1f8d185370226e04988891d3fcf20c3f11b70c4193706cfecc847c2100c2444ad886cc890df4c191096c10afa8438ba21b886cc7c4410c48b61f8dc847de405818e433065607fa283212f5084167510a3d8e909f86b0b1ac866ca50ac215c445365c20ead125642a6859569e02c3209a680cfc8594ab0aabf750f0cc750f97032d60aba9083f03dd4fcc664f0b570fc3f110a82a6b2fc3a0b3f2905e3)))
(br 204
(k 7 13 0x8421b7166ea3c907566ec4af981b84e481eb6211f2b0490aba9097a81d4236f7e9e0791748979b582405112b8782a29066ae232e13a3f622538ae65ab7501957d98521e30861e1508266491c6212b199b0e12101ede6471c87cdb8111cc980f4b430e47c6acd98565086222ad0c541509316d)
(br 182
(k 7 12 0x10c5419066545b16c3f44c133607c81eb600f1c3f40901454030fd93109d851f62ee42ae4c86b62764e14ab8bd91561e1d710821100f964c122196c571cd306b4b1ca0e4822150f91ae07824891c8aa5a1ad8154b8b2b6504ef2ab062e593048541e1f8633607a1cffec87d0f7102e6e0aba822813f064133301f25bb30f432b07)
(k 7 12 0x6b13c0aea838b2149e13f1c044c41137bf27e7e982225c1e221f208b3e94370b9d41711bf1f012ea5ea0dde404b58120b831700612ea1fe5c6b0f1b8c737d3112b650dc3f1b0dc161687c58370dc3e5940793dcde176c1bc286c3fd8b4f05e2178d9a440b838b012ea079a0cfc6c17088110f044113ff278a5e4c0b0975652b07)))))
(br 114
(br 210
(br 127
(br 182
(k 7 12 0x148d60a0b9342ad69a816d68363e1a5b03af16c3a8696c490fb855fe64c0b855d4d65f216e36061b9ad2c7c4050252cd69d2973043110f94084b43ab10d6c094e9aca5945b0861f2ab10d6c5921869b8430bad8861a0b82c4b1529750708c1f0585b32450d1bc11c9a5ad85625ab31)
(k 8 13 0xbe24359084a312950c26142d528851ff16c9cb91a96a68092f52f0444a2296cbcb75695ab65a5617a87c859418e24c455875941f721c29b8210843cd942f0b534ef2185046434d03f4ae25d41c42848233a03f4ac0b1f98af8429044ae211d1ff0864a5f82f5c3544abc5fa57d608824421ee08824b5d403cc723509a505885af8c5700b99818172d05af187261f121b984aae4f90c1cdc21158353302d7b5807c5d2e10848182e4f9849ad79c62dd2cac2b35731ae3aae114bcb72b0775114b9158ff97fce15f0813b92649f3aa161c0c052b2d310d))
(br 117
(k 8 12 0x69886b12bf86e6b331d07416095fc7e421b9ad6c3f925ac43310d1300e6d5b4f8427f042fed61083e1a6202c84fe040c0986a3a660e9184ca6887621a8b9986e6b7f2fc6d5b312505c1d4bba9ac1d3f188188806018626b252fb12e21650878c436d3b0ac5ea2691262dab60192ed66190cc434540d095b42d05db4fcbf09446224bc480b92a386b7e1a0a8c5b5d43284a1a8e2196c8a1d6d6b29)
(br 137
(k 7 12 0x1f459b545a2a1b5f4a43a8303a7e1b455bc4eec0fe34a43b038e86f0edd83d411d7133300e06988981a2a292302c0d7f046740d0150f3c72a82db4c4088163efae1371c4e10824ce6404b28e6af0d71bf9062f902c13d2271345e03cdbf5cedb8e2ad602c2207987dca6640b254a48c71888ad1d0d0742f94b6885a2be9097f7503)
(br 112
(k 7 10 0xfc2adb4c41ff13838a82d4b0acec1ff07250e4621f8e33683b7dd8275b058185b7d23130531a2dcec623682c6e0e260486c3a71a386b25118527eda2c8446d0387c24dc0ccc5d9d82716928382a294b13a3f95016d7d235a58595b04d663309370349)
(br 102
(k 7 13 0x48e8a5cc2d5b65156e601d6f18621a0cf24e6111ce1d8ffb2838460fabebce0e824b4cc34dc488cbaafa114543a491981609030fd04a921f8184a47c2422545446119481575118167e061c83f2900eab7d168add88c26f08b495140fe64e4063e91898075b1d8ea3f294939caa13cd6c52fa098a489038e87e96e1f16c1c03ad2d336d)
(k 7 12 0x552511a2846152cc5a0609ecc075b25149e8078501eccb6260135e9a0d0114d8f7274d7d60196f18ea0e01ce40977603097f3d0984d091cd5e1a2683999b8111ac95fc0965954072733210061601d345a16899c932250fcf4a46b0123e00d3cc5b6eadaf03f5962d7302209396503fe9a2d07336d1d))))))
(br 204
(br 182
(k 8 11 0x1f852170a535acad0286b291c8e81fa048fb9243cd42b4cc45291d1542b090f03c6b1fa08862a290506e1e61b0fc240ebc6b1f8d61a1c8fc240db590a6e019f8881a159ae045404958593f717f4470f52c959f81e6d69d2973104091ad04cc09179c8124517a5c0a533610d1c8a044528e392287c806a18a51c8a158263a721ea10c2439110e504dc1107d5ce8abf049bc0ac086639078686b3ff29434b65)
(br 190
(k 6 10 0x7e0ea5a2f090bc4421f2ed4ad2d21cbe9475bf0f00f852144744158300f543312c3c3fb58197cb84d00caeaa3f6bf1ac3cc6b6f21)
(k 8 12 0x3a9b25c1eae1d43c75970d666752f031ac140dd5c27e969b21ff4397d7db9585e210b41f202ed81be381814bc436e2189daf0306c86ae3590c14ac7c04812be61f2b0666e0a026bc3cd44d078bc422681ff1d6397822423a81681e38723a0ff8d69e62d5b2fafb70242205422294d0536c754d0f3506c5fe497e1b735688664ab4503e9ab31ab5a21db1cc421fa569685a0fd2f1d03cd607885d56cad9404ad61a370510a521510c365c095ae143c359d4941583212f5)))
(br 182
(br 102
(k 7 11 0x720b00f4b0901eb60f94083a18070f1480f4b02c1c240180f094b733281c55d4018482c7204998175b16c1a861e1c889b826ad186e6831101f730d818487603150546523b9948811f148294fb43073f15e654ff26cca078545b038126ccb3e1f257997240150dffc1aa1d795b36650d054634f8888e395b736b)
(k 7 11 0x98a4328edac56ec133335c8c291b82215312b40dc08ab581833371f80e1f819687f82088075a130a495ac74151b822293f0a42a089b82a29430a52e7e5d87e15030867ee4a625a058a66c13044524a094c455ac143701dd403a1f585fa218798ea3281d0cfdcb4089b87d3143c10075e0447c52e600df44a62305f42d4b656b0f))
(k 8 14 0x2bdac3c2614137b66f0a1b0701f734d88603c287f6cdc215aceb2e00f2d1742b7ba6c856b37af10a0283cfdd366e0f81e6a2f56ba50d0666e1b844d60a970bd40e1b8d60a0faf0fb1ac2d05dacdc1beb86e5a0bb5828ea371d417372d02212176b0f1acb92d97db6505a1e26c246f5e088dc7c9b329376e3503cea10ebcdc7c36fc0f8d8160a41f2eea0af1bb71ac99223e208a1886111f370d04104b59666e2e4b8df541ab5888521505784149283d3c40d1b8b81f2e058dcb30f0975652b))))
(br 108
(br 210
(br 166
(k 8 11 0x548417160c82c193183a0f092042cab15436d0eb652131872450bc57520481f2559218b354398b127d61cc59021cc987ca18458b2ac2b1deb115cd641df38152b0f90a5cd1db4fc7d225e522224bc1ce24ac3d1c1104807caba6c282e1ee1ea48b161e48a9a07eba4ae242c158a812661158c4515290a4864788ac543c253a5e4e9450b6d0127e228a8924708df44979124468a1642ea08ce402928595b05c240ccc19814b30e9a9282fb01979148c3c058184c6d1085a672f04a1f15f52280cac2443338ac0d15614b43d241d0066a450f0861a2c81a86da2c90e2cb3652b1937)
(br 182
(br 106
(k 6 9 0xac64190ace594150c90e2b297326c45248fa1147c51766ca5990e677d732b0312e2f27d9a1c3f360ec8e5c700c921fa116ec5fb99b32b3b)
(br 176
(k 7 10 0x562a7e21ce8158107565ac0a9f8228a94b58d61d9fac80a0a42a1f27686ffe26bac1f90ef85411c574dad940b02c8c8604a485e3336024527ee49032b617e99c24dc1484416464911c667415c087408c9a2cec592fd1ca4fc0af382a166593464051582a194d5b6b73)
(k 8 13 0xc812533614b983f93218a41413dcca4d40ffe861b6a0a4442a1f235a75ccec0ccd877d6054ed365f20666c7c4149ac0d949fd781e1f82b98b6299b673f50871606453173607cb281d14959721157d40d2fd3595818520ae643acc1502876e4b9344f76656760a5cc110a8a41427d9b650e76359cc73290687e6126b97ce01f2567e10b58d6359597f881149f81f245b39a807ca799f9dbff85b04959628a00dfdd7201c38150f9b33b0a487150503e4d410b588a3a84958420a5990e07cd9959d97f8422902f09750d01215755b22cd4218682ab60acf5e048e4094905cd69d290064d1a8ecac4d2f199b1f)))
(br 158
(k 7 10 0xb609775295713c7f971ac3c261415216940151c6e4a9abf1ac6b5b0a936125f120780a15c0a532eea00c6a2d90c151dac01bf8ae1e6e1a1b8fc15750bc9a1290a892f030289219576b21)
(br 194
(k 8 12 0x25c5b0f08e049be3978c13f033826e26ce9089a02615165b2f0127e26ce9093a225ad3a5e1ae254e9ba79e0281ff016d637d30dc163eb120cd3a683a8fe5c750ecfc24fcc371fe09061d88819111f9d21b914e07e5a693cd40f906e123588e98cf971b83f092103222210f903245110326f1604ad87e371666f821f8490a798f8860b1a6d62a06e3eae6094df4c24049cdd40b6b5b1d41243120d8e445084e4ec190a8beac32288a5899c707e9f4993e87e37d1b303ab2b)
(k 7 12 0x6f5e21178180a0147d46f7e0996baf2b878772e0dcffc259705871fd3a7507dac86e43b3381d8fac393eac115223eb0e7989114211b8f6750fe5fe6737af0308433079bab8254f3338292e10b5849d1373b1f2b06b0e8581453d787c38b38907d12ce564f35)))))
(br 182
(k 8 12 0x5015bd4ab65a781d4fd1e50f96ab4b1cc9bcb26e2418968627ee39ce809170250e6e1418a193adea4f09fb0aab13a52428350f2d2d3ef640d035cc09fa1f21a863e21887821881287360ca0486d70b5e196852d051961a5587c8841919c2b280d4296b053a621650418c9886490cac8685e0bc28483243378e0782214a182abc17e985e1a21164970a621f61556029eb9892178c81a7313e14a66d9c12ca5cc0229e7ca1f2211f03418df97896420274d020d14b9c48e617884ca24915cc0c4b31ab2b)
(k 8 12 0x9a1e2f06f829d2102a0a09ad67fa215aebc3c9e6a0443e4b60dd044fd1103f6224211c4412215b1f0bc11731d4628fd88908d66f90bc0fdd54b3fadc4822375f8841788822b6211f02422be7565605e066e189086710ed75e1e4f350094bbad786ace0bf4c3a90cc57ce242f2f9d586706326ca2d80a875f2e4e90d1c9d210333a4300dfc6511371f2b0d0376b0dd4a4f2d0d09e1a165ac860c4b9ac34310a9ac85d4bf0a4bf0d97034d61e2088e1a9e188638218cd8029359c7baf256b21852f5)))
(br 182
(br 159
(k 7 9 0x12e6520485e861a046fc0d430a41a131f6068540d0f3054590d430861a123e04813a605f7e2391724544573292fc1545164241a8fc8bd0c36243de381ea4f08d0e9963a5848bb2f45ab)
(br 194
(k 7 13 0xa41735a08296f31c802bc8e496869ee1b9214b981a0f901a871f606f3815358f881a8605f8e9652de60098fb0d4317e9f6528e1a8bce6dc2085413920688a52e621890e48a1c9140c22b1f94097d08629e76387ea5d587e21cc821be878cc43390fcd6523a0fdbcc43471907c4110aea90c6b2945ad)
(k 8 13 0xd6218dce76bdb0a42bd240904bf293f086296b1aa06293f0538c14978c86e120dc64131f6e701e61f206ce8121ff73e48f82d6a9e83f090a464365f5a20824218ff9563ec0a87c812593a98209430d1f0379c0ca09a6290903282d60490c54e7228641204a186d69a8416b1f8543f2901e151486a182d7912ab05c1b1b8881904c09f81b111b9d47efeb261b82ae719b58170d07dc24ab15751f111445150fc2754248488e1b9d18cea330f69635e702b581b3d0328e45350748a0a7e52e6105ac4305f8e82093910412667389db70d6b4cc6471ce8430d6b299b)))
(br 190
(k 7 12 0x15ac6b2f31ba2f4d3945eca00cbd3ce5c571f9ac8404ba90c7e16a1a863a84d7832ce888247917b55ac7e5e60482feb24c86292ba7d9fdf8751f11d55c3f358f90db8014ae7f7e9e04412ea0280f5352f36b0f0bc037f148fe5c5781814ca0cab90d68420bcdac0f754b1332e6090818215fb0677c4b4f57ab)
(br 178
(br 206
(k 7 10 0x32b58590fb81fabeb6ea1940fba7abaad83a9956cc64c6b0150c019e8065e2c82bad7cb8d63a818eaca199acea3a879a8155b21886d60a8e188055f6b210032d3d01e6b4b0447f750b62f84a7989d2db733032f08cea2b464cc3305c3fa4d421878b643330537)
(br 222
(k 8 12 0x430866e2e91015d4311788866ace329d4633aab875199794847173a87287afe92e136a8605a7a0d65a065e66358b55fd430502b8ebf2d8628609754fb0b543bf0528f3a218b2439304c662e6e0271c3637885e3fee5bf23cc5eb6ea9ea1fcdc351f103c134b1a8150f9edc291986c7f0cc322e6e2fd8cc41794b58fe1500903189781e6a3e25708a5e05297507565d71887a0e61cbd2c04a38660f37351ca4a2f03c62292d0543ad)
(k 7 10 0xde6c375718805370877e629ea18c110ba19b8e902a1a3b9848b1df886633704f5ad434735d30238dd3d50c1475012eb260bea174775292fc6e86ca108214badba8dd5c5b0434b5b970ea1242088ff3e27cb18c627aafba849b28fb8245f8943bf315f3)))
(br 206
(k 6 10 0x413701737410926e1bea875370d61737e70f09c90976b05cdd04371886e1fa1f7110f92240f3a93e6222095b03f5f0903f6125b1121)
(k 8 11 0x5b88211ad053cee656adefc0487ad8752ad5a221f22d8ad1b2288b9886d535724822adcc44dc0fb8dc62220e48b5aeb7e178375f0c42aea3e23a8752f3957211f502e02eaa08b6120482f410f9012eb7e04ad8ae436e0a502178784837410f9052137e35ad9260aba90d6d78110486e6437190840fbb9884443f091d0241110ce92607ab88412eab60336fca1bbe87e0ae96eab61fa1bedd582319848b622888840f097500947108ff88e366db96fcfc19104fc1187849bd685b6aedb741fdf847755b0fd895f3))))))))))))
(br 160
(br 174
(br 143
(br 127
(k 8 14 0x69354d48ca729eaca505c12466b9e024aad20032387a5a7154a52a8e91bd4bee0fb4ba50923352d010a3cbfc2ffb5c0d7c870447cf296aaf61b4ed213b81b485723a7c705fe428f37e210930e79a54b5515ca510a5d58cf77478b37716a58985ff1f735c5c9b1e45b4a2a2f92c040c3c4db3b83f69b1dc940491244fed364792df91eda5381f7961ae3a5f2d115c95dc131d3ae3a34818d4b695c4250350f88cad3ce03f40603d4bfc9fa96d2351f02ec6011a4241e94b40325803b4928b403ed2e240ef34aee18cea0f809952c0f107da40c842b81c0607b8472696d21185bd2db35d52b)
(k 8 12 0x3bc8ae69251ec27061979c1732838357b1ec260381b48f96d28110f52f8ae961a49409a5c187e817e72d0f700fd2501b492462edb34de27aa0065ad263bd8d54797f8661ea19a5b8809802be3987ac4aac00994652ffe70240230da46a1ea5f1f2da50064b69248063524c029627aa56da34b3d8e1c356f6a70545f71980878ae80347bd91f9e19f06f7b641863618052c4ca7030f17704413124f7ae023a83eec624f0c1f70965009cd6d0663e1b43f279b863ff91413e165014b0016913005ecc4196b465ed3841fa3ed21d45475017b032b21))
(br 136
(br 127
(k 7 10 0x43a5e3aabd8426d83199df2b9af54143548f6c1f900f7af54bdb2b3510e652d10f5e6d851b63c47488ca6d4b2171091bf109df3c8d11e3806bf03fce610f5e1fe737f300cef2385772da7)
(br 135
(k 6 10 0x692d0f71c416b8c7b68ee0eb885a2b0b5dcf40196d39b8012b0da1b4047c01652b69538ca008eb89083693e44494d3188fb811bf1b9b50ca7189062bb10105)
(k 8 13 0x23819e81e81ea808354f4ac0c841e8d48c53968d38e1a754ac0e5c770acee27ea5869e27fe29d1cdba630e0cda11c0c465c141687bb54db2e8837b2b210054e023b677c7354ad4e0612a9c4c2b05c4a46f72e09854110fb8471115022fa2b010320c9f1f44f5410803269f653193e8e2246318bf3e15c986a6a95df93e422c46f973ccb29aac6020f90c210addda4114f96203aa8e4a0a621c63ca73b9b94e71210013d212b19)))
(br 178
(br 172
(k 7 11 0xbfbd727d14b866507b94f1eee52994b50c43fca7651963dc7fc5287c04ed0f8183e63c2768f22d404bc7c3dc0a8669cc30bc047e3f1c189c23e356385e43ebda03e71c913301f2b5e10042a1fa1ee3e560f4f2710e37e0ff674f518647b5ed2443e2004cc793193ab002660091f862a17bf8c383311fdb)
(br 127
(k 8 12 0x36eac3ced83811489e53f43ced83f381f2371c4d296195a46512c5cd4bfc21d3ccbc33818ada4233a90e9e667351f08e2239c46c62e0b91c041cb45583525488bc7cac489e79dda6db1eaddc18b180408a5b2bb46d9a8354f30153f4ac21d78960f9650086a0500b3978f9687b81a9e4bff9c19cb4d45999cb4bc7c23d285e3e7714bb6f20e07f1c2ff03edd5c785e351a40721c7cd4b42fc7d51dcb570865771790f4bce3bafcb52f1dd0f4b1f8e1cc5f8f1702e65af10ee60b9979c370ff7f339cbf1eee0d43fd1e5e0d43fc008f895ed4738fc7df89fa351781ea5f0063517378706f0e6977a52da7)
(br 137
(br 163
(k 7 9 0xa00d2a3cc4941ee381f47a188e2247e182dd88f53814b40287b9585a07c05da1ee0fc7b571c0c294b5aa5d1fb11c170110237dfc5c05bec0c0fa1804c4738ca1f5396d2a3c1fd5c323)
(k 8 11 0x10c2954e06122e3291c8f4329c2d8f171105e2bfc1f23ed25a0d23e5a1ee8f1ce8f04cd34a5b4e0205c23c31304996918945dec53afd262f3e14a4a03171107953899185387cb44c16d283dda40c07c3d40ec64a02620bf6c08edbb83534a5af41111c041c0295806d20041cbc2ff339a8f96819c5c0c240f9285e6633818088e2b00c7b8e3b6048e0a221ee098220a0d25a0e07aa2bc3982201bfb507fbf980904c048c6903a52da77f))
(br 177
(k 7 10 0x2227a08e6a8f92888280a05d74044c04475091f2d07c0fd808b83e221ee1cc1304d296d3818c30906b176196808916b0f76aa480a2f00e220d23e2e0207c0c24b42b0d20085ebc7cb40517e587b8262fa7330e245afad282da553b981f0f70ac1f2da51319)
(k 8 14 0xe26fe4791e263208cd407b8fa9c0c5409b58d66632b0c441313d445fc2b87b97c10c95ec27263187c44c44f123d4fa624d94aec3311503ea7111ec5fd0fdb7cc6255bf5bf261ec0d3c445fc7687c3dd4e2a8e0a3f80f349bfd88be14bcec62203dc2d2fad29181fa52593310b465e76a8e7b50242a3f1e32f9c53f3a3f1cd565ed804cd382094f31f04c1f333b4d38653107d7a660e5b4a04849e5b2f3866c70df60611198fece5a3e1ee5e36eac0e089e79c1706a79172ff0ebca0f907a66314fd05c121e98a798f8620c48c662e0e5a196adda768cbce0883e6663e1fa32bb40885d3cc114fd1f2d0f72b01)))))
(br 185
(br 127
(br 66
(k 8 12 0xc40a29fac4b91969a81f2f8f0ac1ea193541ee2a968e3c29211eaae207bb84ac9418ea99a109534ade1a94a3fbe22463b8ac0ff0447c840fbb590d220f8d754252a4e6466f8088d282beb0433f5a52d47b6efba594e0fbb5875df8fda4c7583dd5c7df0c051aa3f61f71ce4d2d0c0b82e4b5208c7dc3ee6224482e8a0b6969c116a81ee0fd94abe3d62e3e026e0563faa0025e3f1e00a6c2d1721801cd08a022e433fda507)
(br 101
(k 7 10 0x1ed43ea1786e0717a523c556095e2e5a3e0185a6a0579093866b01c5e440be950c020b53ccde9c297346a0b80877e74785fc2479e23c0a020b954d4465a218ee6dcd1182e038e3550c896b03d4e195232b4b)
(br 87
(k 7 12 0x326a85c0417e1891c3490c9aa021dd2d4e2e3f60bd3e46fc313e4bea2224497869219354cf2f0106aab4b00c6a6e16838bd28aa6582e3e5e351227fa1fab7f719e5e352500b919bc7c1ee5a770048425979d22335d52b)
(k 7 12 0x1242597a9d1fa4607dcfdc65a5a482bbc87c8bf0f8fda4c571f73708f932f369c20faaba85d2c8f0c190d40a4a7080eaa056bea3f74bc101c5c8c4408a4c9401c2f4ba505e977f521b45e96528ad36f2474f9230f21ea07a8ed0fafa91a581791d2838b9882e5fa08bfb52951e2e53a95d40fdfea8fd80a2955dd47dc094c51c3102bca9c66a3e3fc2b336943ec1ccf3d65f5a53fd4b9343))))
(br 123
(k 6 10 0x6130d74ad500317193701ee2a44f5574688bb540c04acc31b8060240df41330d5212ba025e13e4a136b04f0c14619ad2c27d770cd65585e3e02060521)
(k 8 12 0x9a56a8cd030b5aa460212c2511a38044cbc3d97e256fc95474f911232a48608a393eda4a2644c06127be9f1f34c928082803d5a426020612af2f6539ff4a70ff29f1453be9789918c708e0e5e061f4bc4c6781e7c2207c7cc04146d0bbd92cb9821e71c09232f538012b354232e18aece903005d207c05bd740103801df0045c0c4731232f13042560c48c6ae381cbbd86fc9989ec016a8993193130017dd53a81847d337c1fbf04c1fb07ef7e551cc4379280e5c4415fc29c85dc1304c84ac8334c0317132f19)))
(br 206
(br 87
(br 172
(k 8 13 0x3fb9b34253e62150daed4782acd658101e2e6093281ea7c918663d1c0518cf888116fd02f4b0280c3c62461b825240173445fc17ed87bc711b7e8629e20512c1fb49e7c78ae182feb1c3567903f4be3c669980f9df1fed5bc709189e6e107ee685e6623b7f5811cd0f72b13d43d0f90bc2fe107e87b99a18ef81ee2b1e0bd3cc1fa1e8965fc3d78e03f4f4f2555581e37cdfd6fe5fb631db4df4f889c22b790f101)
(br 116
(k 6 9 0x153fcb8dc0f01870310100454147f0acb87916c387d280f01005fc3f828661e220b41456fc7799c193f856ccb4013f8642a0d49646330fcf2f)
(br 140
(k 6 9 0x120982404009e814c404804f40a0dc025626fe6180197958083548e18443101df0bcdb16b3cd45c3c18806027a0d4f65c16b6cd43c158188ecf6d9a8064b012f15)
(k 8 14 0x9581201003d2332b2f1d65ec70d47f2fdb1543c614051546a1e0120215cf2f03c2a0081e2e1e21a81e152fcf0fb0db5603f0c221503c4bc703f4979e025fc31e05c2415750dc04098bc6a5f61a9297e8eac300e28004c416e419c19581583352ff1943fef85c041c00b0cea6a0041c15352f6700f157502a3387d2815816dc3019df110bc1e2e8e0286a1e2cd3cc8337b39780c78579a8ac00d997a7986a1b91c025ece1ee1e9b41284cc4ff2e27c02620a05cd43c4906444fe07824042337a3ccf33172f852d))))
(br 101
(k 7 12 0x1864603970032d97050152410958565e32064970288ca82d05002050196979280096cb8032d2f158986e61a7c44cf63986560242660fc9e4af03ee94a7bf108465f9e00bc7a161c3f43c54e07ea9c171c0112c0a42258d40baa5604280c381878a9c1f509844bc0a61804178b352d0f)
(k 8 11 0x310801878908c8032d47817f818789099862019b8033d0100a80819e92754618440c9f6191cc4355f53cc330fd0100cfe3301f2da1eea98ed824a580cbfc4b1b87d87890958233571c0c07babb629c8cb40dfc2342823db0789082d00f6cf7541691d3988690336c1e24201d399cb836c7811edcb908a83a806140ca725c8445fc04c4a867f08404ffc00c28854f2e663c894215f0051e4f80485b4df53a3c9f2640484444c88c4c00bf8181fa2d25853105)))
(br 94
(k 7 11 0x44b9c5b4a1279f543d098e716d2862e7d52b6d00430c9ea067fe47e98a82a111ac237e017f0e7471104c9f25294042392dfc291e856d310501334818080523356ecd553818a8237b04fd02b861fe5a462642a9c0c9f009298cb8a96180808e190a03620e9770464b14b9f4973b41494ed2b151acc32159405fc8f07f88501652170c856d3121)
(k 7 15 0x72e2a4bb01e1cb8286b6180602421280c15241ce5b4a8547b688464790ee2f01196fc32a5814842152d22a74f31d40bd602246960505cd79c7953c783c6973c1b63d4a1e258a44965e00c974b4e1552e466a052d087032952c3c4d22952e9c21a78b4c171c21016c40579016446b1adbd46b3f108c44d5434b2b0f)))))))
(br 180
(br 120
(br 143
(k 6 9 0x669b448e69b42a09a4ae8ca4182683bfbd05cb701ea262eee4dcd00d0603d5dc9a26da16166b7651f2449108d99e7340302dd90338d2826039b6d0f)
(br 108
(k 8 14 0x12f948a0f3c89b3cd054025ea0170b00978968380b06e0f770dd36cf340f002660f248be2aee5ea064926e3aa446e471227fa021e1e5342c1d3dc070660f0102d2744650dc7c249b854bd41b0f83f0a06c871f0f17072d0321706006326e6681c2c67e68bd40e1f235e0379b66194f3a60283c7f3c0b05416e6fc07b9245cc88c9973448a483a0f268c8f82a5ea420361e2a1903d240f02c27e81cb43d2419c4ddcbb0f199b09a8319248fe8588e8c9e8078bcc80b0f9da808137713556b11d0b43c640f49336d)
(br 101
(k 7 11 0x6d0b805031502a0a520591d3705a5f5c05076650c2aa5f1417031dc0a971f303ab24b8983e6d21d70133084130b4f2b20985885dd24cf5b83ec2f55f92217a8866080e2e023e5b5f0e0f9085a550b47cc1ea151660692ee07db6433bbe98f2ca2c58217032d05a360ac88b3994b556d0f)
(k 8 13 0x1902f907ebbaec4c368c81f17a9b52c5c0c3c19249323c80f3286490497713017072d63818c87ca81e00caa1e020bfc0d5692098841301c0c3c640f0dc17ae0f42c52018f4cc032a878083d32de8bd4da2a1b40c0b1b6f44c0b83190bd17aaa97f807d2ab4959006550f07a5e819985a4caa87808263720c84032a878c8875510a48fae87a07c4cb26600c2f505db43d05c0c7c74cc926e01997f8be474f40f9b5237a2683190bfc07d2c0d3cc8577492120ccd368982607aa69e8922699a6d033d590b04c52330cc368063e669a1b40cc40441dd83d59031505b9))))
(br 84
(br 182
(br 210
(k 8 15 0xaa2f0ceb72f1f2f4ed8ff0bd9c75ad7b43fa088041c7ea1f62cddc014b3c80107bd5901c71e501c1fdb35bbb80107bdc91e4aa0025e30e33de978fc683d4d165dc3d098e859150a42a0a8fa682c8f8a9882dc8771302e3ae227c020e00856dcbce44d1367d43b4faec8e59f123d6d61c47ada82ae521ddcfd4b91f670b1b943bb8fe84fbe71d4b392eb27cb29fe0e4e09a0b721eaa82a5c97881e05e52700b72bd71ad)
(br 199
(k 8 13 0x3dbed5c374914b3e528223eae862947f4ad5fd1be2f3b5648be241af8510c2a4112432ae7ead652abc528175e061ea1c81ea668619866820b010a4af64808dc1e87aab926221e85928c9ed17a906050f5152bc161e97ae23a32614571f2f196f717f4571f019872269a554f94fba50e6c64112432ae07a859fa8736312504490cab9b20f50bb59b039ed011da062a19248734b2297a8320c88a3866038083a0f05f21f111b95c5c024a078c927041ab386a2f3917a6aba1769a3105b90f5eb)
(br 136
(k 5 7 0x7a2682dc85ecb8663a7aaa2bcdc73f28bc41c9c358665e8cb7b8e82a0a0f71)
(br 143
(k 6 9 0x39cd83877130f509a2571098e807aa69a81ea75e0b88790a01f76fce1f6fd2dc3e854b0d8010f14ace1f13072f)
(br 185
(k 5 8 0x358079f026250701310c85e521b8192f32185ceb01070f)
(br 206
(k 6 10 0x6a2f0145eff2022ce5f8203201088559cbc9d1b89f62215355d0ae154b0114fd4b0446c338c844dcaf072f10ae5215029361fca4e1e84c15052150f54d10c025fd3105b9)
(k 8 13 0x912291c758bc614e66e13f67cc12c393f51db29617882fce23b98380b35a6a5c2e25af43585d2c150085c6c010b856f67cdfe44d0e83c4fb2fd901cb54b30c87225ea1783f0415008bd48e1ab64410aa7ea59da3603cc2f0a179f69b88e430b8393e49da01e6a714b8ff12c36c70642ae20082b8643edc90365e19865c59ce74299c079f881e155d09d786bda0eb887d932250112f13bc287f415ed4b3b43fa36738e6e7e5178839384d1d3b5361d0018576b984c2b3e21ea05f202e6155fdb9df)))))))
(br 112
(br 166
(k 7 11 0x1e01e1a390f543044160e44c1e05998b8164743250850b0351ed4218586239472f1072c601e2e1a8f4a0b8d866239c8a4223e4609c5f0d0304e8e620f5344a520686ccc3390e7fb1a21cbc49ca52f868674f321cce5e246e78f87831e08943c250c65e233d286c2f1678faff899c808862f32943e6e0957404390b49)
(k 7 10 0x11d3edce23da86c250ab2852d7d380ad3d793ed94d4164cc32158d23472ca2d4bee70553eedc090ad386de808e7c682aba1242b66b75e8ba0a898448f9eca01ef7eece08e1ee9e61ab3d984767bd08601c101ee02be23e382212a38660ce089b3db868f80f9b948139d0bb3a8e320f8591907c06741fed3886011f372dc1f3a70d0f0022614b4e1f015d152f5))
(br 127
(k 8 11 0x340d77a70261ae22fc9c0ba6efe9ca7b70af23136369c4f9e3e468cfa5131ed542382e474f708f0a17af2f110f5e3e4e52addc41c11823af5d1dc3417529dc190aa6c6d3813af04c35c42c97c47071ba7b8a75d0983f63312a3d79397a8bee3fb0bc40e2f53283397887c1d3dd346b0b8852f5328fd8ca4591fb4feced4392d7813a7db280b86b7ba6c7efc1f17a94e1f0d023671707a535)
(br 137
(k 7 14 0x38097a2e034d40480436f4850085c1c8c65034d427d97c36f412888f8ad010f45c1cc411d384ef60370391a7c804870a170623e227a0aebea4608e6a4a860180829487a036f40d1fa713998653515aca0dbd17cbda503d5177e3e2f515)
(br 117
(k 7 11 0x432901f03bf1503e2a372342d24bd0397b7e0682a5ea0777e10660894a186617a94808258d01c9d26c45691886038bd404cc2f51a86e0583e229f24617a81d0c0d83809486abd17a8852f9b8f8020b07490bd4165e822911fbf154d03eae148453e408a3a18ca2a0be175e06de87c47070131)
(k 8 14 0x7d0a1798aeb217af1905eae2049541f35ebc5cf4cc038c85ea039385eab26617a8c60e92ee0129f64d651743906bb8164f61d6e239bf0a0ff64c5cbc7b42c8249a7aa705c4c7f427c45c3d439cf05d647710a7a9abecb7205c9bda29c5c854d6535af059b91cab5941e966e55b7e538e2091d1c5dc36f40bc55421cbc49d76bc07fa2e6abb4a09d2464c6ab42f1273d4d04ef6139e8bf72f11c6966ca507fa4ff272f15f77070b))))))
(br 108
(br 165
(k 8 11 0xf2297083cf226cf342c6685a5c790f01e024900e1f220f81c011192735e534074b8461901d9a926eee9ee30c4400e1c28b31924c8822ca126cc0ab2e78190a92576e47c840573c7c224ca1f23cfcd12458a38c97a86e45a3804920e5e0cc1f6a1483fa3d019912c7f63b1e8a81ea697c88ba23dbc85aa6ec8eee25e463b84d3b1d26c3c5e3200149ef81fd5fc9b155bb9361e468aa5f62e57db362ab5d496d)
(br 93
(k 7 10 0xdb26978198eb68dc339734532250f170cc6e1b4ccbc1e94cb80e991287a180e0bc227a5217914e43690a5c5e6601cbc03978e2db363309ae24a1e020dddc590220eda371d0785ea6d2f19)
(br 183
(k 7 13 0x5f1fd328d6bc32858cf65bfd30937e0113dd5e0ddf8780b8983efc0983006445f67928590a4219d5689cf2fcd0892f0114ebe0cc29097a899128ff89215c31e892155d2c42e44e995aaa0298eb32255b72ba5c912aaee3ad9312ad4d6f55f03a0f6fd1e864490885447895d5909b5aab1b0e2ee27e87f5129a0cc4b0a1fd04a3b12fea5895489d31243fa328bfa7129a7e6674b6d)
(br 201
(k 8 12 0x5ea070d4178dce6df85fb9197342ca48642a5ea4217a83b2f1072f164bed917dca5aece98b2ca0140b5dc70be4a9a761a64d0b5f2c8dee5b49733425070b0177203c164a6a0aa5c910f1f085490c8585e2039b7e6190a166501e022f8a8f8330780854bd484678f8039a248642a5ea0e24a020e5e499860b490dc37c3058c956474309a7626b881eaa37c2ed405b4fcc178e685e20e0091cbd40d8bc7340f1fbf064160c854bd41541a447c840583e6429154e21e49859284d0b1a29a1e46078cb680e6d2f67)
(k 8 12 0x19424ea160db9a658107dd48e221b70c3c8485a480f2ecdcbcc37c30db121083c5f9a223a91db20f5dcbec03d999b221b6244707254d0b1902ccf598f83e084bc6ccb517887f3f3403c663e42892f505e244a7ba682f10b77224bc1c26b88ec0f301f92ffeaa0feaaed5b404b90bc423e2f50ef3eaad5598712da2a0cc1e07c57fc0c0f99010bd43fb6d1508aee48878bc647b07814cf8f92ec36bfe8892e0f6fd5ff03c0a2f0bc0aee5f2178b2110082999289a68a0c573d92bb90eef2f2367)))))
(br 114
(br 112
(k 6 10 0x3f04199d09452191b43d9cc105e2b5b76b26d82066dc0f3b2a2d42f40c3ecee9eb6ece1a0c870dea699c68cad35e90a89094036f9a0591cc101070ceee3b802150fbb76d39)
(br 127
(k 7 9 0x4b829d0da25af1b5d59c1a8fc8420fbb704b6e04e44bd5dc34329a8e1250358f239a26838e14d386dc9b1f96dad0ca096fedf4c653507f6a511489c27725cd134ee0e31d6fc208e6d3a3f2776d39)
(br 117
(k 6 9 0x369644d8d386b4010a92426c6ab4e5b9d7029254f90a404b93b8ab3af8063323524523b884196e74d7b7e2b3604ccc520a40c04089b6ec1103152480f71ec69c35a0d256b)
(k 8 13 0x672ff2c9621b53a44b31a4680c2672044da70929ed68130d0cc3249b91a22549164915f198d0263233234be9d493735cd759134950f4975cd74eacc681324c88d75f2508cd719830d2350677a744ce42ddc230ad6d3d290aa772e7af5c155b6b46d00c6b581675cdcda2e4680ce99842951db3a5f36884210d305aeb37209a77d75f4e9ac3bebb688634c14e93a6b0b3357a424e836d6db5a32095ad3a60826d69d6d391d))))
(br 90
(k 8 11 0x8d10f1a1e4eb5d7421059725e9c2774b5dab0721eaaf60852f064587f659a585ebb31a3c9187d392e4bca803870da169a4a80ddc6b8c8ec68b21db9016108a8fce6c2490b5892488a8764bae188a492159d5d3d0771ab90540311b38924680c047915d75f10c920f1e4a4911760cf22b362e40c439dc156dd326c6b582821e0a743c325b8aadace09704b717ab582f5ab2ce9c9db7952dd9c34670edde67918fcccf36698895906e69b4538697ab58963d0785feab499d5d00c1f892f7c8cc149392f)
(br 112
(k 8 12 0x1fe912be0249070d69d1b44e6832492f52740fc16519c290c846830108d062b362481f6a713497c2473a076660f01248bd4f31d8ce08f832047b3821e1288d9c11878d6922760c65758c07d9183207d91e9816cd0641e5ea00854323f16538239d609fe8961f604704239d1f650a4322684ab2268f99dec680252ff898fde681e130701c11de65258301626459943c8c0bff340ef22303c0701c14939)
(k 8 11 0x10cc684c2744404f43503c4c253dc10f4db13a1e1f66a6897e213bbcd39181ad22ef721c9dc1ef2260f27207dc6879a81f2107d5a483b53ae8763ddcbb829d74656435539c858661597830d4f210936e435e35e4490042a23671242baf72be2350623a729425bf3501e258d790927fe1642d4a059be590f8adfe98661514a6dccd8c617af29b1aad0a417890acb7fa631b96b05)))))))
(br 186
(br 102
(br 140
(br 143
(k 7 10 0x1607b8b4aa02009383a250580b250171046e2107a4c9db3b06d9fb929d9084a23389b67616328221ee1281732e207eb6c74cc9798220bcd379d808993a098261ea8204d0404049288226161d90a4849271b6964d130742d4d1941c328faa4c1ee966c8b40da4d92a8e90f52d350f)
(br 123
(k 7 9 0x210a4dc13010de26028ce26fab23e80f5135d12855eb154e3b604cdc3dd9d8c07a681f2a1f10521bb582c14941bec4044d0f08c2c4e34449057e1e448b4ca556d224b14101162262aa2c94dcd34589a5a550b27)
(br 127
(k 7 10 0x19348c128794c92e548d8c4d13cc1ee971ad207e764aa0ab2bbe1735969a86e0b0ddbf4d916cc85a0618c8c08cc9fb8416fd106650c6c310229e205e98c6633270b640f34113284f1604417324a91ec81190e2c2c2664d0d0426918896ef9ae48cc9162d256b05)
(k 7 10 0x1bf5a0a0b823be266b9744e014b4e35a0601ea318389918ad138982208938421123d6829282e005f5642c845b58c4bb49c49f05ad1149c0cc400c475a711302202045948400ae9b9e8036305a4a4e0afe09427990584e028a0881ea0891811ad0fccb680e892b4440400919b9e84a9193e6b258d05a4a4e0f53e2237ad0529))))
(br 172
(br 206
(br 161
(k 6 8 0x61805240509382021efca248920fb0f107fae624806d49ee4330642a0a925cd2c3d0784e92390155002c349345126605e6024913393b)
(k 8 13 0xcade0515477d67080a330fd0f71fc6e151fc3e2024e0144fca18aa80a1c8549cec273843dc1302f2872491ecc5540f7385ca4e7726f21ae027200998390136c1ee2a620a847eb0cc3dc057c1bc04cc013902439378098dac1872139881887c8620136dcb3efd69e61861518caf587e887d127b9187362483c660203c5744e62aa2d4390f9db0621f24e1c8044f11518f59db69c2028626fa7c043df941feb993d401018c40bd60bffac3ec198660631114043105eb0fd13dc8eb078f089c07c926df4b1be1808c5541e43e56bb624f340fd9f0f713cc1f61e207d93b28394689814c56886e7b25273b11))
(br 118
(k 6 8 0x16a2a8beb5b91fd1061ee3ea2abc8ee0fd5a802315517d5ee2da03c52c7207ee88730607dbc8db7723473c20fd2565)
(br 85
(k 7 12 0xe2453d8093300a484e24d596a0ec7d6243b1b3844ecabe4a09326260f11940c4fd4e13fd65930c4ca3b1f512c76be64ef20d8336a35dece60c61806b2321c40c54068c83c133901910f24ee526c0231b90621e2aa318063100acb896a13a282607d87889ce594391e4e125273b6d)
(k 8 12 0x19a002beda0a8da035e36e6c8876b515476da135546d3bcd7907dc322380876f20f6720219830763eab5318be73890d888249c80c884e39a7dc4e4a87edc8312755385c4735c89cedb40e4035ecd910e36f061d8779af20c45f0155388f6cd1c9db687df5836106721f247ae4b28391d20c4c65b90cc62099c92af9863b50d8398365af2b46da799dc588e6543f6e5b435dec04836b90602660174418bdbc918f2920f426961ea68ec65fe42d6de0c551dbc8057936e0d941b06c190a8e5960ebc24bc83bb70ede46c830721f2c97965cd04c190084e77222a994273b790646639836d0fb93))))
(br 124
(br 182
(k 7 11 0x31114a4192486ab224a24223eba07959cdeb04c3ec2d0b52c3609bce4829372086622558a8fc681f6480bd61fa38aaf6c148296dc812b8a2956927b05bb20ff93a5bd23c894cc2d12ed899c81547394899f55f346acc707e896b12d4f30b14d72bc9321924968528925811cb8e7583ed341fa2f96c681fa72962310f92d0727)
(k 8 13 0x824c83621c4912671f2511052158906a3802f264a3e223c8262207cd19311253303e22522257c2e5d80c44565c89089591f5b90236a046d52c08b2a25e5231a1696a4b2392a4424b2a25e49c4887f95e07b51223e216c58fa86891411ec0ff24d944c443c938131f1148fac49c80a818e6441cc8a0839912fc492602a69d62feb7c5f9f5f51164c94330de1facd3913111f0112209bc8590fb8042e3e4a661907d2209c6c0f31f7949371947120c26075d591076a0c9664405798d0d9798d039381b112dc6b220dad5e43412a2924114889811077b390b))
(br 188
(br 84
(k 7 13 0x2c8e42c0fa8584e6e2d49db4972bc2d9534114b80f88b9b684e0c8a5ccdd2c1b8090b3906af98c63906d7871396d06e7a3e1b95e1a0bff1db2fa059b4e5a458a481f6f64e06022ff2e0348c0de91949c2c0fcac87db5390ea3ee2f323d5648792da0e2480311bea348d4f1e109c110db12353408bf8a429239705)
(k 8 12 0x15c43fe2a8788791a65c6e961bb940c72b48a4143dc32c1871071c40c7fc8301c0a0281ed48371e52af587d8cd0b07bca7132a681e371c5b40789c5b5ccca962451c5e634cb80d0f7389b8651f507df4c329ce6858b2736cb4ce2da061e4cb2e328d2036ddc5fcc2c1d63eee20f1d36d071a4521f0448e0b652d40b369fcf4c290f7d903c7f031e48c8d5692f28060f0da864ae20bc21b9b40f72ab7f826a481764aa0292797447b053ca0a4a2a994374b0166cb6e99941ce5057927))
(br 108
(br 228
(k 7 13 0x1ca00aa96b167289aaa8b6ff0031221e2c2c03ece06926e910028a7b028884d5513ccde4ab942b0f72dba21b40d47cdc3dc1a88daf28f605b90d554269bc50e3ea245bfd6a6b164a01f69aaa2243dc1b8f9b4498903e98220bb5e57906e1106e111f41e7c61c3fa27e9a87f843d785da916268d42c378a6abc4fd35371f50e60bd783ccdc7c119b81c6f1b56d2d)
(br 204
(k 7 10 0x1122e248e015be4051ab7a8784a7907c465c14da882891480ff0d448f8af989189088fa872bcd7f8be1fa329341fa5a728b48205d3edfbf105d3edf5f110f91f010f3120ff1ac0087a2c5c7d43500c043380e68233e171f37)
(k 8 12 0x58526e05848540522d14440283ea088f80dc912249baa86a1b8fc5c885f328008f88daf286e7b02dc837495508e1ac881737088fb7f8176b164a4b81a8e3708e37d32a83744e9ad796bfc26ec954d35af287dbc8163703802490a9bd1a076d02c1f3711ea1c925fe4394304672451f16502c4b9db56d2d112374b06e3ebe11ec4073901d2db4940140eea6dd3104176a07c070105af82f9b340504070b9313a0b3143ee3d4071f10d49607436d6579c9)))
(br 204
(k 8 12 0x224a34bc80d311a40c694b971cc39b7cb940cdc32e6896449c8357cc173a872223ea021488711f84948d3eb95e5a40d8b050357e044965c5ae6832888bf12720d5f317c820d1bebea7ff0e55f34b2fc98880e60f9434254984c443e47c041f03e33221a43fc49028f929b87e80dcd43fcca9f608822370ff00222cabe6069ad0111122d6008b9b8fa8110442b272e471228217e7c0787c9ff7c445f3014310fd1a87c868080117371f2d)
(br 92
(k 7 12 0x3901002bfa070e5642c12988cc7202807b52d01e960565799300f6a89224790b655f07f43ea650560c051952c2905a28e49402f2bc8371f53296ba8d22d417940f10c416e4455538866151c4e60c07e8ff80a71e111473b64a36e3d55fa0fb0cad205e5790348081ed4e3620b36a0e1482d953c40a818720e12550d27139312d6d)
(k 7 13 0x7227d81c2c2080e176a0282594311c9ca1707260be616ca1b8faf83937e2c2c010047c1fe6eea27c04099cb28dc19078546539410024339071f472028310aa5812317d6f3238077b39650640e77c8e741a4077c69730b0045973072199334ef83da9c7941b81de48a390148a399f3007b53d38815f407476f16d))))))))
(br 84
(br 182
(br 124
(k 6 9 0x325242eac8e44d270b024609349c6413391d20c1b948549e5c193720fcb818a9624d4903ec98d0549ca4073105)
(br 220
(k 7 10 0x2350f12e2a0a0f4a47297006fa1f3a0787a35029cca4326e1c46421be8864a1e3186ca4593998838be8024a1e720e1a5cc6a1e80814620f764beaa2c90c622f8bc45f6b0fa87be0217c94693d7301e2055907b537cdf5f1a4de6fa3ebc8275f2ca28692539650b)
(br 188
(k 6 12 0x11838321f703028580a1e017369a050193f405d9044160e4e4d95e08cf8818147c26c2c0c0b0501e61e058c9241d642c859cc09d342e6c710739)
(k 8 14 0x140f939a6ae411164be161640c03733703c389a095361c6ae23981e3e028e70ebe1aa3d4e6b203ee1c9fa976a0b8dc82112bc9f613bba291c3e0382ce403c386aca1cb8f383f72c9ba7462111c5f4ad13f49d143e059cb9813f40f0e4f3e20c415c7af540b2583229370ab22470703c221cd36015fd2d44e0e17be03e7429372d44432a2ad42eb41043d2c6e148c40fbcd9be177d0f076302ec60b809040f0c888170f24864dc0517985ac8e24b02d641d26c717d0f073985))))
(br 222
(br 167
(k 8 14 0x711f536c42a7ebbb3c42aa89d34bc40e61436aa1bf163ea22e14bc49f11b278705e21fd0d21ccb5a08e1cca72d20d61fe01dac385e21fd1bc43fa657f33b2d4be0bc50e4e2e13e30e1fe1fd2fc7d5d7ac37dd47d47565c907a9a05e7c61cdf012d6171ac2edf9f1870ff0fe8591fe8b8fa82eca0c49a4e27cb7cb3ce4b8b22280a69fe8620a5e30b7221cc91ddcef876eb6a9bf921b5936cb50dbb9c9922f1356d4051b0db71537e3ab551d0a428b8178565325be6f85d6409079c87f876134e7541fe89d644d39852f135)
(k 7 10 0x410360e07f2435d51a40e361a0d8d64300ea8350ff3286e15043c01e29b5470f86c34832e0240fae8081b7506c5cb985037f1ac063213e0a429ea383fc75ba89f05d51f0d9480fb9ac8365201245ac1a8c8b23fd01170f37))
(br 202
(k 7 9 0x4b92e31051d6c937003d63fce485a6822498eb45ef85d642cec07a08eb05110ec051ddb82e111d726e4dc7c0d0ddd625c442cb99b9be6b0b4fb0ff01e82017ac441482992eb0f371f03c45878620a220c43d2e1a134146b0b879b84d18bfc81a1ea06a38dfeb8b0b1f535)
(br 232
(k 7 11 0x82039d63e22021acd40d6906c1c3c05cd4548206c1c6a06e1c7c465c24537240d64e1ee26e48fa9a8172f11dc3fc1c00818365200c6afa1ed21fc520a0f01701031483da47cdc0bc564ec35a6e48c91f5351ddd61b194657726e4b481707ff581b920882e9b0d1b070b)
(k 8 14 0x185649b8633703c97110c70a35e49b8fa9a86e1c8fab489b0091c3d2e0b8c65e26e0e0b217cec908e0a538142ce485b28c9374d25c090a81fec945ac859dbf980ff371942c395f30149a651f50072e0e4441a021cf543611e485dfbb4811c165e21f5e5979c010587fea81c978808012f10bc911c1fa87f8113fd7364858d83fd4d91c3c313fcb8ca1c85c0f1c9789361a1fe020a43fcdc8f11fe9ae030292906d73d1d8391ffc621f72f10ff39b256b365a85e30ac95f0b7f30777)))))
(br 120
(br 182
(k 7 10 0x8769803875513cc5e24d8f44d3387b9154e2248f4d117c9e4cee4029247a1b99dc93e488d21c9d541cbbb88b243b6d2c6e0166c7a009cccf2c332387a330f577b98509c0503e991a0393aa9c46c9b07c735e4d8f43933731221f9b1e922b7339f70c47a33124324886c3f3ef36aa5cb88110a9e5bcc8e396521)
(k 8 13 0x4481e44f23ca3878f20d88cb87948e480803aa8d88b073492279b9c90b0270f41a4504cd18c271f970b9271f01110c9778d1c89aa7b91160e4e160cc0311d1124275c8cc884e0f72a86772f26e1f207212162480cdc712a86e09a4e5e2650bb98504e390b83027012083ea42978c5858010f29c4e326f235e1e40dc380af3a6758234e1b1fcf20c1b6987c46dc419e49c0280b362099bc81f4f511a702c0b1f585b9bf00e43e64c111f65cf19439cd022ca551fb723455396900af2029f9a652200d067906644bc4ca1f9b07d0601c89e8658500273328f8885e21f9133b921))
(br 108
(br 182
(br 93
(k 6 9 0x3238bb8350b232775f60c9b8b22919876720e3a0dca41b949dcb9b22a89bb33601da33625710f)
(br 165
(k 6 10 0xd8466e1255449d9124977208936322f8085ae84fd5ccc89fa4638ae525dc0397067320e47dc1b0b2311417cefb24ec64746500e926624a641fe534be407d1239b0f)
(k 8 13 0x19914330c8c469ec8ec75c38b25f2f1b90b5d394e2b9770a4b50d85cb8e56ce99aaca08cbe423d112b88782907cc8722937c72164a078c9567d491341d8171ccb46a6ec8df1ce99c407558709a05eb0df2408ca91486e57cfcc09564364bb5007c97586f444725d30cc0a5f41495c47109ae30e269a60bb2008660b72be038dce5016e7ac2c86c2c05dcb6486d421c95dc4914829a20de1c943dc66d9c0885414064ec740a02efcac8b91dae8015d07a910120a68590ed91a87825d3056f50d9d305134ec6c14864fcc6f9f988904248574c620a17c90a58d54900f3871ab886ba63b25376b)))
(br 110
(k 7 10 0xcf0387a5c8903c925e22483c7d4dc6587b8dfe79eb04522833ced84a48b7f8236a35b05e5343e44101f36c1245aad66e128d11f999ee4256aa6cd82692c2a45aad6175e06e4a8e03e246e27a85cd80a19e8e4a1ed6c1bf)
(br 166
(k 6 10 0x470f02e3ea2f1371e465195e5350e1f21542f107fc5c3d78ce21e2ce2154bc59d829d0f0ce4a19c3fd24dc1973d0e675f154e2659b0b77)
(br 94
(k 8 12 0x18494b1229206ee4e82bc7fc0e1d7433988871ff3381bb80faafa161c24e880ffd7af929e4bc5342c0c495ec3053494f4990a89a4a772e2082cd36b2244d0b08af81bc2844bfa291418875f2567051ccf21821f326ca13726f22a536170a5e20fe822cd895061626b0644bc460c9b2d7982008c67479eb0cb3ad910ab5011d9957c87c12f90ec7c47d449a466c24c8846743fdae0808bff967ac650f927c9159194440fb07e81fb3fe9f101b55f1f21)
(k 7 11 0x84095342f4c1953e424094b9366c3710807cad4ec857c7c02d940b9b4d02cec410885f0f95fc482e99f989a3b0ecbc43fa21efc4392a6802b7c9284a9aefa65f8847d9c17ca45061f21d994651f219dcf)))))
(br 114
(br 127
(k 7 11 0x36098746b8cedc2107d9a43e2fa062ff910061d6b1f7041d14e217d039118201f5be8391b10873d736da5f256806723b9b6ebd74e8e127988e09fe8368d90f4e2103134ee2107fdc2da46fa1b6b401db869981a21042072220886141cab46c421cf5b6cde889a03b68354d0d6fc1ac2b6e5803b3b18d707392dc35dc6d03dcc60d692125)
(br 117
(k 8 14 0x495d8164a568e1b70d5f3546aedd781ea47bf2dc846aedbadb4370261b82c95fcddcdbaf122d5b71adf87f0adb90816296d9b0342cdbae7ac1ee01f0afb383ff26ed821368a8fae707b817c3bf1a084da06134ee210f770c69b772b2148426d153554e1b0bad036be6b56a922d59b007d81dbf0af86eb8695f17e0c07f86efc42221292407222349407aa468366dc291baa1f63573d7a6316d6b)
(k 8 12 0x39237842142873abb6128671a35c0c03b946acab48d0184ce7acdb66866d270973b6da14812d649634cc12dc81c596d49371347607fdc3af1a6b87a4a6ba4ac80e3b0d041498d418624d0be4ec4ce42ddc1919825338d0641b330d064675a385ce6aa176c4d0cddd7c2fa6b6faf5c773ad34856aedce8398348a15ac2c6ddb8ca6adbe6866d2421982ff2c8c8ccec1905f2256b4e9c3ae671a06c641b33ad0271e20584c94db099d8ee3b33396d1d)))
(k 8 12 0x3b7906c6aac8e48594419e69f4c26d38ec419d908fe78d5ab2a8760763eba4248bb9e8ca3ba708483a71ae06760b6e07a05af0fd07a05db3b2fc9b4e18c7f4912f13290a083db0f99365cd2d40288f58f90dc83b2e47756557b1ae08554763eba00d547d3b8d0b21fa07e909b677727a329ae762c8b21fa3b07c86e415b41988cf405830144b1b4ca9a1f1a6a9aa9a0fbca1cb2eab68088f87b9c260872bf7b6ca0dbd6db0fdb9211226d2f939754e579770369))))))
(br 120
(br 198
(br 143
(k 6 10 0x6db4030fb812652ba48beea5344ccba0f958090802572680c2c03084048d2f91551a03d104296770fd8067f61de14db3612eac3e892bb30db362b790f)
(br 108
(k 7 11 0x8d3307808033300411070f990910b134181d01c89e43c644885922420d92db524790282b790f0f39216225e50a112102f726507f41b25c2aab6b580f010123288998a4cf1581c3e640182bf81d3d01e0cbb13366791d0f1903c00a5909221692ea0c92403002910349d103c0f3f8657492162a777192481d981e497937)
(br 101
(k 7 11 0x17014a46d088841103ab26e01844875c0581d5937d717015328615c6eb2130063e629c3f66d1d72101331ac00dac3d45c9943304aa368ac43320dc5c7cc043c04cdc338190bb826560aadb66d112c0722790f49)
(k 8 13 0x3203248039114a220186e932285215b52c3c190dd24018c9a279430da9691490f950a41e07b581c07ba888921587ce8060aecc49790f033221113371b4222490b7a421b624050ad7a061624908360eea02c64922448406740780891130ef45d9c8af40c64794937590ff124b804441136832125340602433a00c3c2f40ccc1e020997a06fe2f40c642a90a49b8fae80a0b23a32496d066db0a0932279896486e0b0dc171207ab6c2bb8030b07f4d0305a70041924ce832ea17aa701333f826832140c6442a59e52564110cc04010c9267401bf8063249371f21b9))))
(br 210
(br 143
(k 6 8 0x1ed061620e24221d55c221e268ac2c15ba90b28a57726c3496d2878365604cc43165216d)
(br 108
(k 7 11 0x490107ab8444207d5ceb070649336da03f9e0592a4372689e4ad940a9097a82b0119455890f22479650b0700b03cc87812210583d24758395c64051e8ac3fa2adaea0ad94212f507f5120a8853e48910ac95600554cb1392dad607ab1018063e6660f013f81e16818c81b0e60607abe4b68da8b074937)
(k 8 12 0x45884075ec494a216d0da058910b584210b68df39b681c5eb12ea03c17330117a063254af524dc009b4451221001df0dc483622ea0f42602053bcaabd16819b8f842b58750b1ac055d9432bac48098572e95b431358896d02c62caea420ea425ea0c65c16004c4859416e4889cba51ac1924ba8c485b5641bb25b4891bd380237004016d31211fb90220888404cc05f5c1110cc8e510eb809982e1082c23321e2443d248b0af92da2a908aba8da3690802030b0a42a0a0166c3a2266d2c2ab6c887b580187cc0436ac86d59170842603ae662183e6021e0184c25a44f3921f0f49378d)))
(br 204
(k 7 10 0x1127fac91120a448780c83d8c4fa60b46c7cdc7f4911d55c12565d40087c89b877750d6010f918900137910ba2aea425ea0443c421082b11108fae80f771dc1fa56259bcea431a1a43c5672108bd4792b2765)
(br 222
(br 182
(k 8 14 0x33b662d7a3f246e39543605816d60cc7c733a124323399ac8663e6e5c833a587b18ceb23901f3a0c9b8fd2807c68e47c6c072180a5705b581607750741e00634ce743324864df24b4b90fe8593f5670e46c631c83746ac86ec6396712c0b59032335937b9850dc192443d8c1bc2dc8d73303d43cb300d9d2417158d0576e7392ee008b29b310cd362586cbce745cc2b5956ea422486442ac81e0e86055649607310323e0d8588448e481e49134646c1dd4e72fe9562bc2ac842960ae5b0a1fd558db582c8183d240983c33032d193727)
(k 7 11 0x5eaeb7e1882c0705da82ba7ad3824ac9b97a81f270775029564043cdc1b9383c8c58087269c3eea2b9226e3fa04e16ea0e363592e0b0c4860c05a5c8d1387ab8a7955b90bab281637036ea4203e5a6e3fa25ccf2344f661eae1d4696bb90b0033a75216504eea02e340b278b31847270a4910f63033032d1f370785))
(k 8 11 0xe24f707d7f12037770fdedf81e1b8186e0a5ea057920bc73c564eee0f1633c9c6b33d4e9ea44e4a16fc0b08d297a08ce9ac0f630220a0bb9011cf0f05c68cfb917a99e0e4eee112eb9213fc440783bc9395b2832e397ab92b01dc4310cb1b8e712dc92e4b92d01e0118b1856721fa5c98c72cb4a2fe92c3281f263407d87b18e6144b0865a0e25b276405188dc978e5c8e507c92b276d)))))
(br 114
(br 198
(br 127
(k 8 14 0xf983d4d1d72ad96920840d564a15c6e3fe2185e464912e085f3a1b6e125772b04b963681ddd4ece5390ada3b839c20f70ac0eb7eb1b7d6301c36c489fbce3283d2867b70f71231236a46dc854e1a001dba68acdbc2361b46ccf1ad2e58ea25889b5224202f9b7039168ace9eb4075b857ab56a240fc22748c4c895ac7452888bcdb8396a71c29a36a585b91e88465e2557024369d0777391663a2fb39766891cd9760ccbe499b31d6b1323a368ee7d2f239d3447d2f09b3367824a8fc47e64d9d291751bb380e37c12cd9e356b2527)
(br 117
(k 8 14 0xb3366e00c521aad6b0275f10402299b3704e16330e8ae0609d7c445f4d94ba8ad0a63784addb0531aad0f76b00b0e80c045f14998c449b29751642c8ff89d7c59008a66c3b2b3705913250235e23ff099040c37296bdfb4d1fc520449437030dca59c1d1fc161103044da0d2903324acf59beb8fe490186e66292b4f10590f4442dd4ad068b213890c6228e0b6b2b50a134efaebe249fe6c1b2b0445f08a1495acdf4c2644eec066dbac36a393928ce568347fd7c2644eec7f4c8195a0d11d8c7d239392b58add52b31)
(br 112
(k 7 10 0x6948d6724a8a08c0082df494c41bd348c0598816016b25390c898721384d230c494e44c39138181f6dc94ec33db8183237a548c6f0fcdac9137254d8d330ec966c818960124cb2133763115221a33c564a133919cd69d2749)
(br 102
(k 7 11 0x16e7ea073aeb4568e55c19d69b872160ce347201af51b5a03c203b44330cc18a50d2941cd70d8580e6e6d84957676d2577022ca1c83834110360c2c5b929b8e1892cdb756385b64b6eda760891216249b86331149129212924894e899cb6ea8da1f6ad12b20c9129244adcce3444862db6e1a18865e1190c96de133ad21)
(k 8 12 0x3840cdbb946ac806133908ce904cfcc3f33d252703fedbb90024a70a489a331a0c8c434198ce929a312700e57dc944cc446f08039e9293a6826833b08c7a70c683307ae1604c524a1e84c8c129e84c6435c70bf8a592c6999a2d504e3f36bcd972276b2549377705989294367435e0c0125396b0116b7f1d48308ce9ac6475eb9233a08a15accc8405ebb0409cf4a40d2f4375a58ac8c84d70c69c35a273304ce5ac03148ada51d8c8e41ff2b7844e673ada08c4a520d63e61aad7f114098f9a54342f9129386b6b9ed68c91a2739cadebd709c258d6b04e22919d33371d)))))
(br 210
(br 178
(br 159
(k 6 8 0xedb41352826025e5385825771da9c3b00edb921280694b4142292ddd4e1e225a4456d21)
(br 177
(k 7 12 0x292304c6406138b4cc132480909beaf48e1b032f033b73b00e6486edcccb4ac09bf87a131901d25dc08dcc2f5014b1cc06edd4e5b5e0d80818b71b53ab86d27070f35c7f24806494f53ff06dce0d87b8ce4fa6118fe06492dc3f843f8057c410dbdf93e592181e33011f3b105)
(k 8 11 0xb0bc1e8e4d8071d9f15e730303866768e0a41e4e86da0183d8e05c7dc0e9b2300eda4e0b99809ce3301f36178ac1e029609c423a4887818560263bceda765e8bd4111492202004940629bfdb111cdba60ad60a42d33108e84273b84b75681cb5b4ac19ab81c152100d1c49018097853db9f40c198a4947f0ff6e9ea067fe0d82a29470a42adba63f924063694f082807ef0ac7d41b06c86dc39bb80e5a276d0f75)))
(br 182
(br 108
(k 7 9 0x293426c3bb80f98773842c94fbcb0fa5e0f3bd58b926ea8ea6b2109b5fb923988635ac8b3369bd7120280a0f4dad04d7f50e6cd3fc011b8331d0283d0c0f75c91f42fdbfa8e5257f14deb07)
(k 8 12 0x164fb0ec3a77ab13cc18908ec7fe241101646498011deb339d002664885ba83a003d63a660185415ac01274056b152741d6b19014a43b739221b1ff0dc433a839699e4c683324a58072dbd037d7129986644eb32c76771ff2dcb6e43b2ac84c90fd556fe7c21fa81c2babeb1936e5281f920e5afab20bc7d2bd5066564e8e9d83126857ab4481dfcc7fcab4489d21d283f087607e77719c571893b5e650adcc45099ddb86275b783969c82687d8e600cac160f02cfbf08d80baa1f47fc05818641fc242014ca4fa8bfd346f07a5005af399b8660f07c92dad))
(k 8 12 0xae721bd682b02d6c4817922ee031a05925374d004bc9c09c3dc040cd6404dcdf35d65d48d0bc8925276b212f51d475112b472179384876ad1dc9cdc5e8e4041c808884e6f0a008772775890702b120c6b44427224e4bc9d046b408824b4e407270f04e390905e2b8d01c9c0f395704e0a77179c2772b890575a159c88808271144812622277c1184a26b49574a0ce5d4b910a5b5a02474e44ed6162e44f3a569883fe05b26355a27752165)))
(br 204
(k 8 11 0x2b5121ae346bad210ee4e214046e6b0d75eea425ea1ae3472ad09c1cb584f3a025e0895ad60a15c22fa395689c3c31ce9d4859423af9b4c8932a7d815148288e1e22564866c198bc0433212443e7469912b13574d1c1416d291c3c02de8bd491af012f56a75216b1157a1b6a836ea125ac06168bc16db959984a2f39cb43c5c5ed297a1fe1b110352505c043c0780a48031f11991370d)
(br 182
(k 8 12 0x28d40e7acb4560e001630f03ce41e6c630584e390703f041c83407eb2d03f050c13072265e1387cd989120b034bfc6f858621abfa0ae252c11c0f7d2dc90621a763e9dc7e659969383ba85a1480e07e093e481e19cf9362e42b55ceb4291cc179b0f6326c078a4fdf24618a66e94330c9d869b80a00b26355a1d86805b90740b1a1d8683b1d079c97f81a472b6f41e8584432b79a0be81e1d899c87a8cb3bdc81e7227031b913ef8131d079c81e1892b188839130a83d043484c1f4a37998d23921a960e64a14c6e4873c91d868323e87b180605ad376b)
(k 8 12 0x375f808a6c0408bb839090b58cbcc42d15ba8633b18ddc56d2b2417af2d1dc1f52f27370ff18c0fa9382ec66f0a0e088d589089882b891aa5622ea05c041e01756242388fa60a5287804442752a142dad94078bcfdc0081f265f3652994a50f0ca7ee9b01750911f501058488fa8082e910b0bd43e95ac005dc562ebf00e3b2d29c44c33580644039d9787f8b2c30ec0e48809fb922008bb580f198b80f01919ba5370d)))))
(br 108
(br 198
(br 165
(k 8 12 0x1e8620b0304c7a6601878080cd2c75b52e189082c20e0874f6350f9904d0600cacba10876da0b1d4504c6c8ad2c0c26ae80e34bc1100e44357900cbc3c640b079a2794d19e1e3c9b84dcf0b770f6f207ea9585f42bc9121b0f83eca22426897c4d1b0d4dc7b4b6d3bcff667b2801133bc3c1c131f43f6458898f49617ef84aff42ecc683637678786501195de1e0e9a5e462680e916a958074d2f013913cbb803916a958464b09979b8562f12312854d0b016019317a1417887c0644843b02c0fc34f10b8135d07aa81fd6587c97c1f1b3243e6e2086452014b4d6d49)
(br 183
(br 127
(k 6 9 0x2a86f821ba447ccb3179e4645d97a44f29220a444148922deabfa5992256be028d8651110e7cc82be98c7141cb299e358b0d57ecfec4d34c146a73ab512f7ca26806f6355525)
(br 172
(k 6 10 0xfe490c89403fd7c574ffb915c561ee07d45e3560fa85e5e312761219822fe228ec670436809fc3b5c9298856cb0324959094929f31222d6892458555)
(k 8 12 0x892502925891fc44224a4893125113a6937e0a27d3e55a1925eca1785e792b1b410f2252b0244a5eae0b91d221a0200c0413990c89a923d928ca12934ecbc3b194393b0ec5cab5f6209552c74291882b68052505e0525332ec135d0180a4afe05e962603191aa912e4aa4aee2244c125e0fe82625892b493707f548c5370240872f6bea4a1fc4af62a80865cc1912504e7549cd361ec94fe6302208035fd914d808981b99355fc7917a486e1b27c8347b3925090b)))
(br 177
(br 201
(k 6 10 0x3330780129026033b0023fe0a664a098a41700878672f332300a4afe1e8ba8a5db043c64bb02c945504ae8910f04ddc5ece1b43f723b244da178b6982625552b49)
(k 8 13 0xf4117f05e5d451901c3c129e9fc2f1901c3fac030781e86009aafe228cae83e6251fc32255d0f2763d5ff3301faa1f49bb25e463c8362e0780e444ff1db6b552424e881fae5250440d87c449449916ff093a21d92b6b5436c58ecbc3b2b40fcaf3d65607a0225330f5fc01c4a9a7a322b8781e2f3b9120f83a6a487a01bf8451d3b8bc64010387e081e1b49414032488c19829121f49254d16606450941400aa40e2692ee1dbbcbd9c06c1fd3fc7e2c0ea4ad12625cc890fab972551923f16021547f409c59547c1c2e80c4a3e793b2b5f))
(br 159
(k 7 12 0xfe0283e6423c48090b0707c84da4a11816012500b00b7a92afe80f1b43ee16012559012160e10bf87b10bb8f72e0f08cbd9e6c00ae896b30ca020e5e0048512119701c3f042108992eb071ec0375808f99aa08e792c79007541e642f6a8067b4b01faa2f072307b11d11ede5aafe0db3270bc8bc4c1e3a52a8eb10edcaf2267852c1408a247ec4b8b7b252b)
(br 102
(k 7 11 0x19424041c21965b48f1203e5c391481e1903d242533596d03f923f77580ab82fd254c8377e399aaca32838073287d3fd7c11d49cfad1c97011106632804e4240fb111129a555721194019fc47d4da2b82596ac651fd07329088361fbe17e05a69f224acc48551fd225e4c965070b)
(k 8 12 0x4900c9a162f016112b81cb806044ae6674a5c96524a0a095659e0f838780181c2ddc012f1ec01039715c0e1e084da4ad34b8912592a68281be9a4a0a520166425c44149402928099825057f00b3d4d19004ae070f3f35f0db1207a5d5c192103c121942e13921b64c6d32908fe129f20c8be3f72e92ac8586d8903d2eae210845989165b42d9c5d03c53321480e3900926094f90b2502c64057f3f39b))))))
(br 210
(br 177
(br 166
(k 7 10 0x6018f9999521f30f010e9052911658968280676660b4143c940f878527a05a29180b495dcf43a9b4346d1745191b4010ff428438936e4801910d0ee9ee36bc8010ff0acef1352455906d4396878bc032b1f49)
(k 8 12 0xf90dc89f1f449ca00f947c6cac07b97884050b40ebc5397895621c0e9c7d4af108fdc845d58fa8870153fee457a7fc580fd012b84a0a19e1c0c3dcab339d8f958680f7bf29ddc5e27dfc0ff154269287b8f809081224ac85e1343dd72552501892f5124290c82cf5c4ab5366c0f968ad4d9cc65141f112ba139b39a48182191253ca8b0a6e4399fc99cb49426dc9624d2d49050b23fa1e5662459078fab83d2ad12664a018c95689493b6d))
(br 183
(k 8 12 0x4d0b01abfd31dc9a029374c025dc9acb5e1600a3fa3ea437215e020b5689e605e9c4b28021b0544b120fa908fe9591244808d389050021a48c4878ae0302a0c050f88aaae4a2f212f50c5012b17802268ee25749b37a443c44e98283fa1dd580b5a363d81eae0f4bc892b06474ec14929242a0b5f62a81eae162eef606159d811251bd3e7b1544828eecb0f6b4911ec4a6b7a80a649b27ea648853ef2c210040a2a34c553e401591fd306ac1d609363d4d01fa567665075540557c41d02b79e488e9bebd3894b6d)
(br 165
(k 8 12 0x890691606a3878230f112ca0d15971724495b28580d8fb28070f2560a83cbc7d955d160f9dc072f00fd0f71f2b0d0119444b29585c8680859e0a5c05947c849b2ac3eae0feab55606314875dab3b1242324ab8ab651266c7b010305f6687159dd7d8920f624ad0107a47369a1129a46ae0c924ec9f74a5c777b036f50cc3d17932232b2905e463d8772e062a24c2f39b2f1910d8601494b0cc3209924bc14ea8e6398b852399f4ff11c294337c2e0392564d8468e430f076d)
(br 189
(br 102
(k 7 12 0x3120552c0a572115a56b4d0c47008f8883fa03dd92023eae5690902058483e5711012be61f01896503b1f5ab449e413d414768e0483caf07e87b876b94f5011f0d01faf3980454592b4042a4256aac734fb0b016331fd25ead5c00868921d95405cc03c95641f1c80abc4b68ca890451c0fec483fc03f494ed163e0453d412ca021e62457650b06f430f2441f093314922450b6d07)
(k 8 11 0x12e0b19486e4890642a425ea1d602420e5655c170d85b680a0f0583857650684bb2ab95e1a3e2f50092f0107d48b1f21c3fc09650f03fc09650b072b4136e6b42ccb0feab83da7f8ef936604c39d61ee4a683b69681a4482f651fcf1952e328f6451f5210cc16e40cc062415212f5017321482c9433078089a321783c0a2ada0cc19929780866296d15dbe161342c436d134aa021e0e7e607d43fb721f032028a9097a8228fabb8257726828894d08e451f5770f00416472f0703985a4bba5c6c8195c45070f36457039697800929983cbb2906c2cd315056d67))
(k 6 11 0x4ac056d02b0165032b206c0f0cb39faaac093ad647d0db55c07c0cc947c49078ce143dc04bd41ca3f6a02da420093b0ff32a2c0459008b2390e4660fc90ada68beb436d07)))))
(br 158
(k 5 7 0x75135ac75971bd489590f122020c855d426bab59081a751240f99242d25010f9137)
(k 8 13 0xa6f5e19cdcbc31210bc9d216515e9a03f5f0e33abf6c34d4010037f0c8cc7cdc6a8bf4e246b05e02371f21029375f3578890daf983b57d5a253de1c89792b5126a17862be648802372f05c02475a86cb6bc7f447006b21b0cd2c043cc98843f88809883f9e4237e2021d87f01bf14da3ba80780c88ce2e03f6025fa6711371f0d01f1107c85fc890b8bc89d535421008f88a580b8f80844bfa044840feaf99be171f014b11c1f011b9d0440d8780755ac1f35447008f8888e03f4d696031207a5c02ae2175652b))))
(br 204
(br 178
(br 84
(k 8 12 0x4afa50226e1fe00a5d9404812ae01202ca52e75f315c576573d78370ff25d953eedc2baf985701238054fdb7af3644705c06be9402deb643fc34815d4690298b2d6805c3f4dc0f5315f305437d97a46c475090dc690117004c6bc7f431989d4333a95a0f9ab64d5e632e05c0d366505465e10ba5dd51c1705ccc053107d791fc449747bf103f55ebeea0213e40404bf8a40f91d53dc043cc7d07eb48335f489d43317af371f)
(br 124
(k 6 9 0x4a93561d24a1fadb3506633ed929e44c1e53f47ce17283f62479254311f325b716e06045fc624ace0a07e80f97cd3cc3f62425aec4a1fb560fa1d1a3567026be6af0f81f03dbb72f)
(br 68
(k 7 12 0x44475471f03fa0fed9a7b859a7b808ea1f3371f156962ad2dd44b250d29706cb5ea028ab650fed986a69196cc4407c5c884204d7cd0e3532adc060c009946b12ab0339a62d78fe84703d4046ebe62393dd6a65afb72fd9033910660cf4836920d222c4443e6952505e504af6419e84a0a108332a028a88a052519c87b7132fbd)
(k 7 12 0x7fa2475652445e3e3ab7f405d300402c7a82f09818220a9ea6e3e4487513ee4cc59418c7a9947c8784af0fe826196cd067a0884625ed9280f1fd007b75af2d20fe83669c4b99a603d5c523ca1af9a7a831cd2f9b282b7c8833d0060f79692cc22834883faf2238227957458a49417941d44602f60a844573105bd77))))
(br 194
(k 8 12 0x3f734624fb35d4441e989082907ab8442907ce8226207c4442ba05e6010f570d61e011110beb18011e41f34b0f5709f971f1115c2208cb822420a41e1799ab8339f11019d02e1e2247d44144e480b5c687d02ed60452dd43f45a1e08831e10ea963aaf87ec480822750bcf6624272014057d0f40a58a9764056f9dbd503c3d0c5cad202355cb125725cd637c92cc44415dc1e8155c69028d20082989ac44b400c193e220f64cae697521ad)
(br 198
(k 8 12 0x1f47d55d6437022ee3eac60119d01244491982e015d2f089b87e8293f9bea8f80e5ac05041f028ec237847c2f57c53bc35a02225687917f08fbaa1e972b4ad18dbe933f50fce80ab83d02967c207ead68572a43f61fe83e64c0784763e6e361c95a470515c489d5cddcb31787e81fa708d5be44f71fe91f67543c37f888bc31d59701e5694892b2ea910a456a187ea9bc48bd5b87f8488f895eac75ad1f507ee17a49c9c35b120a93711c3048919d011f21)
(k 7 10 0x1b8d818dad59c35a421ac63c20fd8917e1f5701f55f5931867171f37002ae590ae37d36304d57969b8f8d9aa3bb574c1ac3c2a078cc06357e242bba802015ac5775595f06602371f211fd))))
(br 124
(br 216
(k 7 10 0x370f5628747b0e55e2060f8a4848065d468e7943fcb833148e675b48b368b2ea160282f4b5ea49bca8331c848fe36b5c488d1c9781444390e5ac2c229785d453511af20a6e4a3f932920696672bcc699811358083e29d6d3913)
(br 72
(k 5 7 0x1c5d82aaee40327d97b56070c47c341ac94bcab491b44af61783e07251339)
(k 8 14 0x3e3290817fd59c87c6c6a89c48072265f6e1f62ac94abd50fd0d46db74180ef3ca05e13bf1b3693ec6dab03821ab022427fa3e5fe0d9b436d58fd40ec6368da7ea36d581ce408898210fd2f1f4f3eb17a65ab194360e1c81a39433fc492e6486c0419199b8f8993bd5872bcda966ca0e0e50cff12fe603f6ac0e1b802370706e1fada0c57c847fac7fc291e40cbd3ac7d9c09db8ab0fd3cca825638fadd9c34065144b3ca4979ecb10cd2c4d74790c88b251784ccc25558f226931a085ec1bc9514925e0586b25249083e070122499b76d1339e1)))
(br 140
(k 8 13 0x3a88801310907022090736e274c00a22fbce39df51a14d68e784099c80a13addb03f403c479df4ad00c21137de100ec6449c826c5addbd91cf9eb31121c88f387e80283c479df4491751aad3d2b417847d01d127244d6edd7ab287d59014260f6307eab2630047c1f0f902c1f55f9ac86d3f5630225e66d014dc7d3fc29078fa6caeac85e0509b1bf9f08220b64802111f12437058040b00ecae86e0b7d590a437006743d8f9e2c03c21494b1255c3d09988260fc203c1c73b6aa0dc37e744a491201fbd63e9e60c4063fb6e76903f4ad01fbd63e9e62746e53ce062da211f568fe4989db3db9)
(br 172
(k 8 13 0x156db720333631930bd5ef417ab9a5941f594c41f611472da0f6632657bd32c7b8ff8aa2f5b4315e8619fe889b4b95faf51f0fd0da08a1fabe3f723ab042f31bd4f3eb072ca15c7b31bd0e596ac312c8167f1e57a621a1fb8ae9273120637a1a5e954e417f889b6e47c36dc87a05bd03e227518b2d6ed815ce62401188f8025718d6aa82ccd804620fbeb064664d0286dad011ecc64c7b178f8839568d87b11178fa80aeb648fd5b55c198080191089b8da623f7a0057c331cb688f7ad0f88816390cc7326068e5b41f119d2b4114f104ba8890f868267b391d48f711ad3165e1)
(br 188
(k 8 14 0x5516e5e3fe3185f7a338b14b6b93cedc9aaa0f40b228301de797ac2aac8e40e7940c63051ff7704512178397a651f15c116f04441019d01e0b00ce80a2080b5ac86e5703e4805bd328fc680132d58023e892741ce433088aeea4481e740299cfd4d9ab4493a17ae83ac80f7b00e5203879781e0ac60be240e7215c0eaa00816f6b5fcc6d00205ad0ffe0f9011f110da3e36d6ab8c95a80838ae115f8b2da55a240e16ea01de52e44859220f88808819b2b405b6746931813029a62d7a551f1a40b5a6f3ee5e801816dcf3ca557fb17b56319fa97b5b1ea07f58c02dbab79404c8cbc0b7a9a07ebe1)
(k 8 10 0xbd6d1287e8ca02b68ca02b6928caf3ca5c805251940f0679e51ff22c3ea2dc3fa7907b50cc52470670679010342d94ab03f62c4525aa80b7a0c47f55a24d5b2b6f08ab0341c57ad6519439b72e57b56014a6b5b76c4487e826ce06d4f30fdb901a1fb7a01ed57a02894ad7965e5e719432c68ca1a3fa891943fa8906ff79e52a83bf98038d222c63c86b2f3f083933b7c9137215a22cb1e60feaf4089283306ca3283da87b02e887306568d21eaab256d03469ad5e869ade579dba5))))))))))))
(br 158
(br 180
(br 112
(br 108
(k 7 10 0x1e0083c64588485fe8a0793f5122ff19d903c2a1d12c243f24a28c77797faac65741d12514079181e4a0e30e4b25490904d3d3f1df0a4212cbfd573a89194708c2fb250e8010779d0a9fa12fbd9e5fe00c48c8980f1f84819008f8e30a07d5908299298877010f076f)
(br 84
(k 8 15 0xaa982a293f0a634c703f73c8d05f69f3f70e01aed1b660f9a541514c6a7e8f81e078fc246e9f948136e9f87c009fe4834572cb7496a60983cb207aba78c84f6100fb4717d4c0cfc22824fca423804fc011f15c2cd3fd7cfcc2a6098273a6103d5d3c6430a9892308c8c27e8e1a9e64680207d848a4fd3f6141506634155d02fb1f01204022a11e04021211cfd4e6527e07ccba8a1907e8e1f3c70db703c07b0b9832185cc0cfc1907ca81e198d0fc2a0042a0ac5c18c9660ce7b0aed389203d3e1c3a1b2465d151484a71118781fb953653cba92aa1884f010f6f07)
(br 90
(k 7 11 0x6137861005acfc434108c81206704850fb0909f80f3f1064033f470d9505fe322ab75242ae090e4b230f4f0f41e064842a0a9f9cd80914804fc6d0fc804540f80896a73f9210ab92d3896b0040f8084854c31ac7e8e13cc7c0434ab03c3215008f90b08ab151069603199d5d)
(k 8 13 0x15891f917f49f56184df0629115063209d198dc10f064150ca98851ff4eb040110b09f8331a0662c2152c3d853c8c30a980114e09f861c11848d569e92124240f80aac54130252407096a701610f6f0e8528a6084c8a0fc4c69d2fd58914969222e9c0f8087e81221072d38fb080966a6970632bb9e0336f825304dacc23598477c12ecb7030fb3f1240706878262a2f9646654198d71))))
(br 182
(br 151
(k 5 7 0x1387871a39f8e81eaa8a6e20e8611cf464150852d1d3f45)
(br 163
(k 6 10 0x619709c3c0751a7902756181e2861904bbe53614b1840a0ca7832610f9101e3246974a639a7b0a88270f45)
(br 172
(k 7 12 0x3fa1ea21ac9c64498c8aa5f1593f1452603d467c3f03d4566ac28cf8453f1cd4564711384f82165366b275519851ac0f510c3261848a07467f023949c55e389c1fda30f72143fa0f107f68c0fedae3dc823e39143cc3307b7865c4850382f1512140ff3f5470fd6d5bc35928f5c641a381e49910f31acbe3fa13a2aa9726311cfcb54f6101)
(k 7 12 0x3882cdca347ee23a4f09c0f53f11564274e9843c09ce9853c0409d18be228659ca313ece989217c746462288598f8a89387aa80f0c8e8a231145644328878431f936a2594f1985051b53307a134f198103fb5e5506a1f607b395e9f6a025a0980c13a34cc7426938a2473f190cec6270f7107))))
(br 161
(br 127
(k 7 12 0x4e4694a4e24a7ce8089f0658c5c4fd283f65e6a22a95e156bd758c0f18d278e20c9be2c5112aa9380839869f13d1a27a52348d638799140454205841319c30c3862a3383fb36258788ce0fe6b0a887113af84e4f509d566c18e39bc0f307c47ed543c4048411c670c2a0651c7383cc5f5079cd986dee5a6135d28b8d66b87c71c7113a28479d1c44ebe09cd8c8132d1fd010d)
(k 7 12 0x228432531248085414490a82e8949cc12ed5a485e61862f8806a70715628e7a13194f00f10cebac27e060c266a33e0788de03310de2607ed548a1fd0349010078ae8fdaa914c2035840c544918633473d0987a134f085cd00939074e19c7eca901135d144bf6010075cc3610667e516188a3d01c11d1921))
(br 105
(k 8 13 0x6103810a30381533f003cc0e054cfc620e308cc539b63ec20a64ade0e62020c41f17611843aa4dcd154c5409404c401332c40930a581ed78e2a646038715970a2a9618098a5e6048a628808a8628a8241aa6470731f2384809298802669e0788c20a30915740f11d20440b7898813f28bd8612313c3d2a49574fc2407c59d7c6f5307ec7ac20f5840c0f313c24052eb784f1f23b0928098851131bd6433b05bca7679c58404cc03ea75dc70f32280297716046b6186aacc31747c0584542386acca75d1c453a71d1921)
(br 91
(br 210
(k 8 13 0xb4c2ce0bba7103d2e4e015054b96e4805dd87a505215050d4e2270f1541527974d07e1597074120d370fc1a11c243fa6f070a80bb80149198a43109cf65c2711ce6e21e039c08f99f8041c2a0aa60d631610628e00a16a4fc243747cb435a30d03ea35307d46022a9e187740eee9e84c3bf74145513f74f71c018284e8c0ef081a1d777101ed61544cde7e3781eaa02098b26b04cde023f0e5187e6b0cc047c5d054853f024044ea6c41bc04cc32154b0fc6b154047c3f0cd1a38326f512721)
(br 196
(k 8 12 0x148c41496984fc21ab852093f0fd86bc3f0a414610f05484b5b08121e8c9fa7a384f6109e5a37f589f360e020fcf4184b4d4072701c1ae21e086623191c1f0f33f0705032ae15232092d013190496da832aa7e04b0a7a9838ab8246462669ec1c59d9a7b0f4f908aa96fb668cb58ba6f3583e22a9c44e3e1e3311c3e62025e9d6614711413ae84ea4be4178a38e353de079aa4b51788c33ea09816c51c8b466084e7153165acdd611f3f00462668c8d69b0f5121)
(k 8 12 0x29534b802288554c290aae8528e0a002be23e0a8151f8728ae80a556787a5a19b0b991d3c591442b360a9441887980a982ac2004013f54712575ac844919a5c531c5fcc7173378710d6105a6a3785a8b472709c1ae20e1e0dd533f062bfadd610d1848a2a11c0200f5968df360cf46278b5e86f672d38a9838295633ad449a909c7d7c4ab09c7c27b12543a7b515d33cab2ad18b5cc1507f4c262261561f0d610620f2d07474f17)))
(br 84
(br 196
(k 7 11 0x88a521840e662183f3d0929971c40da703e0e9a08e333a5711a27012883a7b8318cce81ac23883d78351457c0f35919012538c9f88aae66f573093a0fb183a98780089826129211c3457a8838781e0a20e1e4e4a8615323ac774f428ce9840e01d644e022e89da9b14713194f)
(k 7 11 0xc8a419611252e19802929e1482838c25318a5d3d4f150029211ae6072e01a6258896ba3211c34070149134f00e261f83fa0e061140c54520a07e2ce70fe8e23e2597e9c34290e63e299ce9c355c0d5b95fce57826ce3e25d38a8511d0a263552903fc9272b24872aeed780cc38f92c19518d0101296139c47c09470d070f17))
(k 7 13 0xf1019ec150c9e8030083d015d2127a48027b018a401b08a8280103198120069f204d49080a480a52190c20a2a14866299700d47770ae9d2f32751c30dca340727014f7182c6574e986bc1ae793a2a839380e0d71530f064ab01c9c3d3c0493e4c492388c81fb0f1744e922a524ab2a9c44e1e3899b786662020240c327b3f2185d1)))))))
(br 192
(br 108
(br 112
(br 54
(k 7 10 0xf41c0a3a29012520df60e26fe0fe9df962b760242a7a07f4de6226460fe970e1d1fc73a58aa29de3fa06049bc03dda28787d033047aae3bc341fd44e995b160695b169ea269961fd44f7e4857d315e2e1485214b19)
(k 8 13 0x315dd1601df6f40a4ff42901af83813230bec074b029281fd1303af2d0bf6ca4281cad03bbc580e0cbbde8ad15e140f5e0197a77075f2db300e1fd01c075f0643fb9ba62b40f5e0ce6c5afd822d681c3fb5e1dc7fd0ebe5a9a65887250952c070952dbe62c2313a96337a658576f143d695b16004fc8237b2d5e140a494930e0e5b9e02a8a13bb118bd05516ec22bf8e83807bb03c8cbec17d97cdfecd234d02fb7f566dd82817f8ebf80389bf9122b762304d06325888c628addb75252c099745d8f901c3fa5adfe0c8bb1f39a2284b1922afb87f5fd40fbc01c38063a5da287d03268c89a4bcb71))
(br 105
(k 6 12 0x3fa07f02423d86824c50189ebd0fa240e3783e1fe424a02622e8c5234f0365c2380d141454071083ab23787404054133003211d19)
(br 91
(k 8 11 0x294834125e99227c28497a1a97ca8c3102a18687aa31880c0a527e068a41910a1e127e21553c090fcb18c0f0103c25bd5c0372c3dc92d1ed54438b154132e03e467c91fd0515052921d19c42b38ff4b45999dde2c310c44c42d4a4aaa789f49988663a328b47f4de0a00a14430dc135362218de3e65d4be8296303a6e0943470f070663f601318b30e8fd86603520c42a96bd8101ff43a6806a303d9aa832438eb88b3650355c1fd19d0e3e0372be15c9aa3b903fe9a2c4a2bf6601caebf0e26a8d9d5405bd0be1219718521)
(br 182
(k 8 12 0x5f2c93c1fd0c819850fedabe82943248121fd150ca5882048557c199d1641286a209a32291d1343d1404988cc2bda8668e45290668e26a280efa1e115f445a50fe8ae8851570691617ee5964fdc9e7067c90d1fd0821505ad0196f34b0be1a290f7251c1c412b882962bac8d94d4f13a8e0f0a5a0deb457f38662fa8d68555f074ff09e2ffaf014af5a890648e4507c90648b2ff0323a0f03dbd57f4435915d3c450785b3)
(k 8 12 0x13d2e0e828008e99924451e8c85f03c7c99c1e206420a55c4f02838021987eca4127e028a8451505402920099908923dcb9baad05061b1aa40524378099845033dbf90821a2cc91a0395f141d22869181292589f45fa731514043e1744030cc741189867dd01c4d253c039708a060a00429bf458355c813186a0543412c4dd45be83878292b856fc0fabc58ae81004aebe1a2487a6ea4a783a0a0eea6e9342b949ba327a19f745fb4d490982603970527e07208283502843519b1443ebf5780a08288e9b2327e22fe5846496f5703f160d070f852d)))))
(br 114
(br 112
(k 7 11 0xfa8d0d20e20b2c1ff37883eedf24b4b711e2409a680f234bcb03d1a7d1241f4a0eee36c7ee6078657e47e21fa7e81e491f8388d4fd1241e0eee0c9247d0fcb851f4890741f84b711e241d077708c920fcb21)
(br 84
(k 7 11 0x198aa9201c64033f12a03c69b998e81f89dd8071d01c4ccc0383ddcce73a5b63307c90a4170099c281cb841030e807068b807c96d42f38065c8e807e70353c6176c2081c0701d3c413e70d1701a0eda2081a0f0bd201c5c076d034820785330f00f4a038fc8099f868d22a41006d20f920a826030785434468e94b985f0d2080369078505)
(k 8 11 0x2308a32331d0fa461d0fcb32c0e05c860e150cc1ede69664a1545dc02bb8331d2103a1e03d2c1d47776d12441330c8fa23bb87e60da709247961f0ba20740eaff090852954689525918743f2c15014340d0ccdc1c4919892423487415d4079be4340f0f426425f64aa34757c289128e52648682947076d0925498ccc84470c44c1425918743e15dc9465cb9c2a7050c466197783)))
(br 96
(br 105
(k 7 11 0x166198e83369970670d19c860469308086ec09fe87edc68201a7e067b0c2062501310067e0126504cc29c8b8a460fe916ec068fe8bedd45031505314c5189181d0108601b13147c6f5141334f)
(br 182
(k 7 10 0x1319d2c294722c961844d44350944f2c150d2fa05415140c6a1983afab5288996d282955098063daa882151377006130d124af334108a0a525a1ee124d42609955dc1301c8229052d85)
(k 8 12 0x54169c53c680f17d22a9c0c843500c0aee114d40aa2984177422aa8697d0020a8a0642064664214854169c19d38037b970d53c30818a4161744105244c331d0333e81b4cb93c119244c82151481e60562c7f4414501dbad23fb0818283a4f002072e06e7f0d03818466922948c24515057505729104cc0c9e1844c34839840c3f2b9486f49132d266820b0a5a108148fa672e06d2279a8ee155dc3a24c2908980301ace612f87b86103852d1840d2f8c30a26ee184be26423bd9e67452e5a4de01b0a621561dd0525)))
(br 120
(k 7 10 0x5505729330aa96050f8d01c2bcce961e82262087418d2d4e821e2081c140c24aa805298d0073324bb80753bb803a242348436603968281ba8265500c1fd03807674b10544be42095e2a459541f26cddc1520827b9952c8eb5c9072d6d0038281d77213f0383)
(br 84
(br 196
(k 7 12 0x3c343261a087e1a5a29e66020135f86029f82e0fc0c34126302136414b0f03cc42587a788fc0f0503c622b80457414b03cd40d208299a1862190ccdd079a29e3202064920f4b064920fdd0234b1a87a784d48e60286302261913c35188ba2f4aea523d9032f097f)
(k 8 14 0x102408486682054820a4f01fdd17a08bd1f18eb407ac1ee0283c07e797d3df8a51f90e87e31812a4751fb39c3ea781150be6bf1feb3854baf58193fda51f0149e0faf7ac1ef5a03c5cea03d5c7fa5f333fad4a5f4e02e63389e0b828f81892d3c5e1885416b4e70fe82e870151c751cc5d2eb5dfac1f2bc3fada07f47d4691f170f712c1727bf3812d9d3c0bbab900502d22f1f3647f6940a828021e08f3c621504696324a975fcbe9e2c4f0fe2ecb32c5fce278bc7f6944f00acb4f50fe80369ad170f701509bf8283c872fa70d))
(k 7 13 0xbc6a0f71545e419ac2e581a75055b44f8304a4627c187f0d05857720c21dfcd0a3f211be97d38005fc16e4aa02ba83bafe866310f9b983046fa5e4202a0aea538d407e88424a0b0a0c812028a9528121318306418d2c6415059d3b2e0d2c66a574418c9270c29cd4005bec846fb0bd385104d490e152c8c776e8287800c19294aa72d484098523312fcf))))))
(br 174
(br 172
(br 96
(k 7 11 0xf12ff1d1ed7440d8828554bdd81aa925e040106af818a881549f922c64f04c513ea46ad7400d882a494e7109a0c64030287e051300403091ec26358292c2bf8f61f87e015f6d488060149f8a47063d84742b58f6a29f0080fcf8057c518581052531)
(br 159
(k 7 14 0x6e8e10043dc7f1c0d71014f60f4051ff07be38eee207ee00f5dc8fab47e2886ed92c287eda1443e44559861a2a5583424095acfdcc315014baa204b0cfe040313ed4c53841747ec7c3df1c1abe030615a4a10203d6479e5695a0d13d5b1ee3fe56f0e390a558690a81addb2f)
(br 103
(k 7 12 0x2f7d0145e17ec85e17afc9fb87f851fab4831784a2f4f3eb05f5bc21fab43dd1c2f07b9562f4f32accfc2bb8e004cc2a7f0042a7f5d054190ad4d682a1ac543fc6fb42bf868327f6305d17d48ab2aaec097f986093189e209810f53f9fed8fe011274e7e1f0f1)
(k 8 12 0x3f87f521f9983c6d41e186d178785e9229c9e670615a3f6d810da253307af8ea278fc950753ae02358ba322470cea2a7f064cc119b44991c304a4640a1735443c19846cd0f51730660f510bc13710c7d6079fb82abb8e17a0c27b63a878e1b281760ea46463279745d2f493f8636d05f4f3cf6381fcf63f0b6cbc3c41d2ab41a418f98ccc052c30e443c5100999fc07a89fcbb118aa7885e7163882013313ea940a88043c2f7fb12ecfe339705))))
(br 196
(br 178
(k 7 12 0xd4b418ed87e25d06a62265a0a1aa8c191a87f1cc5f3fd79f9687e7fdb032f02e6613c44cf6fe0a8e3b8278bf7447778f72fc3dc0fde7c712c9d0f927ed8664f115c62146c4123181218519b2b8a262bf7e48a6c96378ee86a9e288a262bf4a5a1e1983c470c72c4777c70cc43311f812ffb62182e2ba1998439f07988fc23b484c03097f2d97)
(k 8 12 0x3f2f0781699b99a4260b4cca96f0f4f2a42f5e9ecc46d8b4bc64053d95c3c4f1520aae675a0787cc75186a349e84cb53c97008da01332fc020b82e43bf00e38571721804b43c1aea51cda15ea40466b62c0fc149e922b4bc9e320fc152e0060c0a9e66009b62da50fe87c012187e3433ad152ae169a952029e1e821fc052e0b5743c008c82fc70465e5a1f5a03d03472a404bd2e7e0d65d2d4931c2fdb013c4bec8cbc2696352d0f4f09))
(br 184
(br 116
(k 6 9 0x15a6605c026604cb5fc1701aee06d2a39537e2a0a07c1a63bf03694152fd4a2f221e064230fe701f5bd601f5bd78e0635a8e56df8bfadeb07f870da52d2f)
(br 204
(k 6 9 0x5150c4660206805ad13dc35dc238040d4f70ff464f51f2d4f1706215050dd05c70146a5a1e07864330786a325a9f2200432c60642a012dad6d)
(k 8 12 0x1720fe83fb8e2d1068f469e245bfc41009688eda6397b198e41a45bfcc72f0dc40c8df806050e8461981470096d68377703a968f80a79c20f1014ad0059d3cb6fc7702d05adbf00287e7b1eb4bcad17e73ad2d1060547a34febdd01a0a488789141d1a78bc1907ae41b47f43c483a34f07f05a30d77064910f0a905150146a1f724887fbce02d18626c831d95f11f510417013fd1fd4f054471fb04fc30bd4a081e51814629f02179522e75011f05c0287c8a8c03f660417ec9fe84184d3c5fb23ea3fa30e079c278145e9e61ac020298c080a2f7fe51f0d2da5)))
(k 7 11 0xea8e639dc5b7e278bca923bb84907ac19b6831bf18c8e9e0b9b82d319718f2215e2f4e5a1e1a3bafc1e1a4b65c056d152bc09b9bb93c31d3ceebe4a374ee0a4f830032bb996b68087b922bf27c3d2e52978d30f76d05f4e179b58c17d3d6848a52f489b50407b475f39bbf5839f597d381e0adc8ea2f1fa50ad4b6d0f70189))))
(br 120
(k 8 12 0x1d4a03decc127583bbba8030502a01775287c880b3a79673eb00ebf92ee270543ddb4411b84913c3d043dd062b89e0e124a4ddd4199b8cd0105a834a009b87c8859af0638e3386e4e39e746e5b5e0cddf372410c021e20a493a2aee10c021e07a48549fac28998a21e2c8a87bb6c58662a40524008e92424ac98c7e07660a8ca3787b9f82a2fcdfbe5f9bd653dd2c310ccfc331f97c0f1987bd9a38de66c08ba1bc74cc1ebe37b8ccd810de020083c757cbe545b4074fc0e0c0f1245d3f03006920f0f3006660f690189544c0f71d010f6f9121)
(br 114
(br 172
(k 8 13 0x2c8191d50a2cb6b7b39fb81fa091a27012f3682c9fd4c2e088a07895bc75368b30b720cc680931279b0661903f02a92585325b48d0649cbdac07b7b5c0a865d468804cc1edf3603dbf0433078640693702016d1361494330cc1b587b83f4881e4a139797d8a20cba81e196b0a31f2cdc988327f0a1b803597d083eb4f308d063fea3b90cc331a20c5e3225019f8d633018de1e4e0200806337500cfc9b0bc040ad622906131ff08c07c2a3310d0fe6e752e51a28cfe47f0cc493b58062c46407820799c2a319d73f1d5f)
(br 196
(k 7 10 0x1ad3a324e99822cf887a9640e7e468fcd9270fc3f07e700e7e1441c070b40cfd7d1c8d1f89c270b4fd7c04bc1985a620e19a087e074fd1c3f6d29050260e8385a82661f8bc0717cfcb4a65c41039126d2fb9ee42f3341ef1216b35ce0e1043ddcedac64e820ace697e241457e741c9c270634a5a1b6743dcaf4888a9131e70d0f)
(k 7 11 0x6b0f91182ee3593978a564bb9364eda104b22cd2bb9234e03f2c410f91040e5e4f9a01a1f2213803927310cd60f511486b239dac86961ada1ee138024dcc907c809293a694e2725c1f974a0c9010687be5800a6e4b94148cc741f964eda048744689c945f613a347404973683c35dc00835dc29294346b01272f5f)))
(br 108
(br 204
(br 172
(k 8 11 0xea3f0921fb5d0dc256f33078081517465d45109abe02de6c88a6faf0c5257bc731032ea0cc05bcfce6c3f03dbc3680494c40c9fc1ede0cba97e45095bcc66c511b82aea0140cfc34525643f030780afb38193f883330780b780619809f93e0f0fede450131c11f4a20ca59144f00c3aeb661883a5480aa80140aab6827d48f6feab0a1379451d986e014d555f25082013300a4a6219836b)
(k 8 12 0x199d1f8081e334113adea4b1527405a4a9e7e5239d023295d8dac00a7cea0c28331d0fc43011b8bf7e0a418be4b2e128d631910f0743207a2b689b4f0c49e0fbf2fc872e20486d62783e75b61434150683f9aaa687f7e0283035d420804140d1ac043e4447008029a4b8be029ee4d9ac3f5fbf851146480946912286af922456f51b8d98556b95962fd0a521500a6a5b6c48ad370ae62489bb7b8573103cdf045703c82de4493c6d4887989226f360920f2d4117e0141324bfa95785152aeea0093c6e5487c8b580ca7c2819064043e444b1b801194f6d9d8b))
(br 210
(br 172
(k 8 11 0x7f2889233078080e92bf81e2f2e40f2a525549404dc338089a551508a835d13d9c26804bccfcc64075346428aa8099ba83a024a2ab0a42aa4ce065c828751d615541cc13067dc49018cd542cb6855a30ff0fda8092e5d8481d59048660382ca7e1781e61fd6d0ba06570281fe6d0de4a0fe978f80f28330cc18034ff2fef2cd0625b92040200806eb660cc18598768ea4a39b10e3aae07e1d624b0125556b)
(k 7 10 0x1488dc7e1a0fc040f372cdb41c02d881f82972fee40fc15ffc0292fde7f5e4baba7f92f7a1787e288fcbc040d155443c1e142b4045234dac54141f868245215970556b910f01a45006469401c900392aa238d793a6da038096b4ee985219bd2f89))
(k 8 11 0x178387e9d0fd3b724e82431b5845019d415509d512a8083c28da09244da821b8bc1c2774c3c090f85f7b2e6d85890bc21c495fac0f1ffacdc5701f120483988490943f1c9155229bcd80c9f8ab9920c83cfc44913416b09f0a004ee1e4f9105101192f00264a88780266316d9d8b0cc0503002855504988320c99ba8197503cca940df8264f078488a0f3206fc7f091ff319b009070088a067e22824c704bd0662c288623f0204f97ff2555a98500219a91246302ea2284581556d6b21)))
(k 7 10 0xb120280a4f6ff052c6596d8b13cee89a50052ad3dde2c3dd4e039065595506029e278de6a95ebbcb8824090cfd3adb0a07eea91a7126ac5f1bdb419911300a4f31198660c2ea49ec834f5521)))))))
(br 146
(br 180
(br 159
(k 8 13 0x13bb9744c277b08348bb8984a3c9182ebaf61a0fe0c17cfc94f4237b0911cab0349491239471444008024723c508e1204ea7261d90c2e8e2211d0c22024a7a4189c16838022246f61699e072709cc500834b48c4d3c270473f814f818761199c4e4f811305c86517b1ba27250e9635d03c49c0c04591642c9101358133dc0805842c818948530e4c2e26a61a0a169843193d850c31b08085329cf63eba53dc826679b59a61ab4f110ab0a42aac132ab3b18030f10284c0f1ab5d04d569e0e05af2dd052e4011e48d869c10c2e0e218049917612d130d0f)
(br 166
(br 127
(k 8 11 0x3653cb401f6ba8d49cf13e8eac234041b460770142c6a488b42bb983ba9e5a2601bca8507d9684d2ddd086016103ec4d8b6e96d18282e110a2aaab00c5155676312259088c83aab1715556a200cb453614584d7f55baa80ae98219b67820c8d9d70107c54475549122dba64c29689a7808cc956922e0b61482861b8ee5e615725b544913685a555f30b5babf21477c2d1759018d0f1)
(br 167
(k 8 12 0x11bd8f40a016343d029f8057953cf04d24575244c0054c4c40a99848348b38182d184a801498d770ed744c11a6b74ee7a00c274626ee8260680259530379053640a08f74f5060438bd4ee9189a79697a550159ccd2f8327e613c8d9e6c4ff11cf2aa3c9d8920082dea984323d28aa1fe2a9342f19b75c282ebe1fe9e48ebd532d270011d3d09817c8eef8ba2e2ec189e7a321dc4d24bd05de4bd3ca9879488bc685abd271e4da833f030f1)
(k 8 13 0x262eee6e1e908630111c079bca985e04bb0365b6223876da531759051ec0282d855d59131643686e5ab22627849f807881c68bd212718a0327050940bb348b5fa91328c4e0a678274629a749c8574214b44d8a9e02921743c44d2704e7a09d24473d04f22138b8344ddcdc0ed749d1d075cc9c8427164273743c444f4113bc9c8517982eb2112d134f19027bd0f11564e08517bd03098068b09ef4743c405cb474f4dc1def49c273d210da7e28cf82e369f945643f4128c0996938da0b9687882db55e985e40414418223fd27ef20c1e316610dd7f5237649cdd00491171d3d024dd11832d4f33)))
(br 161
(br 127
(k 7 9 0x14651b1c0d1a9228c0c0b9371c0107a9c66119a38da71840d2d0342106a4d18980205ee4798d411ac0238cb4dd61170d050062200d058c064755430bb9544d3c0107c4fe3170044f17118d0f1)
(k 8 12 0x50d1700a1a020cd7711370587a423750414fc018061e2084fcf4369387e7a6299aa32592c1a788835a8a780c511f82a0998429f0144a4e8999e0302c26035f19e273a4202920e67e1e23353a224e4582d130d116e33f138261a3a6e098da4e1e8474fce938e8a30033a4e9226d3ae9087a5187bbf1a0be3a77bd3699f9a4e23881cd8b334040f1137378cfc098f43d46e1a161b49c12d5a48022f30fe5af861fcb5c2c2711cb41e26611d276a35f1d7c1d0f131d8444f4c100dc945a1524b45d0882c3c46d27134f19))
(k 8 12 0x514f29c433745c146088eac2d134f0f14c5f17d4ee43f35d64a353e3004f2516d03c4f2980b084f0f09c7196a791a0867bd8be373d5304d52514f07aa628a79989e1e22163d8f63d0102f94d3d0a64f2fb19a9e9af62218e7a421ec04010eef62e1a1ec042e9e8b2f62e22160627884820588d1d0f1278215d1b5dc9e004be4475ef787fd62af6c7c74f444cc098593c1381813aebcbd8f226429204c3c436c2834131d3729c261da9e0c841ba480d2d1303e6771c62ebb4f06162ad24069620b852d03c44e2d11134f199d))))
(br 174
(br 192
(br 163
(k 8 14 0x3554e519099ea303e4131ebf8f63d070b7701e2a3130364ba306c0fcbca591d3878233d0b44ca362c1a781e8fc83e4a90fd834020f78b2d14a7f0d93c5c0fc3e50c73816d0fcde2240babb81ec0889d484109eea9590603d87230721d669643acc0c03fc6c0d0f71c73b4a47b25a078c421070b5aa0603e43ec5a5990967aa96565e1e483a3cb047462f30cf22f93205d4847917d382e751b4c5934305f2617a913dd12010bed8a4702ee0359c0d7b05e8bc5144930ff0d2324cea17012d05)
(br 166
(k 8 14 0x2544a0f053143a264397946791790227b8080af205c18263d1117bb8810b498158fc9e88800d8c5b2c3d1f91716204deb38ee01def7831058448c923b9991a070e5e5b4a20c269e0accc140887d82200844943f00844b32961ddc4cb4bc01aee262f110f1b0bc3d0280513cf064fe730988db33c87878bb817bfc98017f05898111706602ae2b85f18f20bea486ae08a38796c283a82d18fe8310216017507b1b3f506ce6ca3d8f47c44ac3f045fcdf010111f4f32b2f21)
(k 8 13 0x7dca3812a4041e84c0546220e60612018887a0040a214b40f8c85730ca012d51898687b03110b0f45e002f242dc818287905cf07a11804bd2c069781801d5052b00089ea82d190bf82f1305ca78517f1842858065fc60bc0c660b130d0263225998e61704c040d979f81888110102232334b0fe8ca71f4bd4608b54d52f2b03219d1027f7724cb44f05c1407969787b8260fa70bc1e0144c1e5b0a1272a2514a5a265e04dddaa9e0bcf61f2668f6cddf37a580d776aa78788837a5878461182d03337f2f01aeed54f0931)))
(br 172
(br 96
(k 6 8 0x78f2915d1bc464941a78078f98dbc7e2600ecc588c80c747f0052226ba0340d4f1910fa702c0ff2f803522a7f1fc4f1d434553c43f20402167fb105)
(br 72
(k 7 10 0xc4b001630f07054fe039fd8c330d0e666359cd14fc0cbc019747cc61fc0c35ec013f8543f8fdc82a7f0d01c3fe38ac095d033f3d054fe3f8547cc60a9aafe1a1fc7c7f0d1f83e00dfc353c4ffc1edfc34413fb105)
(br 102
(k 8 14 0xfe1a01fe652f0d1f10269faa355941f50febc3fc038d606c60283f681031aa8e027ebe044665f707e838f63d174bc0c3fd8828f80ff0d8f71ff07f1f3188e7e061fc2a9e21fd88293e0e01f6ef9e6a8bdf43f8543cc05d10fd65eb0cc37898f473528de7f31f0fd0107c63068d60f5f2d40aae88c0f6f104ce7dc7e6c1573054fe4e99b2a581b3fd03e231c59feb997c088cd8c7e41a7b281e249f88c2f331f07e10fc0697bf823028f8018b3f1507e0605910f7)
(k 7 11 0x1405b9014fc02dcaad3c652ac1c4f1376c417ac4f009560e278ac4147fcdd3c84b5d27d5f08fe1501ebe06d282a2e83e7dc7f84913f81a2a1ee3f8543743a9e7baeca3f8545507e8ff87a2f07ef094e3d1787b8087715574f432ea81fea50d03fcca0d3f98ff87f6307d5e653feb0fec63f854347f0a9f87b97818167f1fc07b868aa7883f0b03e44017fb105c7))))
(br 122
(br 196
(k 6 10 0x5480878dd339d016441111a3d0987e8095c0a162a81f56249ba6655878788b12a8583cdd3bb39fdc17376c43307e0c38550fd92d07)
(br 188
(k 6 9 0xce7408b9a8c0b22044642f330b4d92f28eac3c1c051463fe08c443fa97761a39861dd8b526a8bf0c8c04130f15)
(k 8 13 0x3322488c402c880a21aa404541ea0c541e8092823ec91898261e6208fb2078ce1cbc15912c419a7b8ff61c5c1e94b49105a2e66d49f4ed910b245b43147057221ee08d326217bf8473103d88430941e13013130c8e2a9624826320987c8d2bb8fe0c40f6aa9488582a31472443dc7f05c040cc882262119dc551c5a8b9f40d6fa388e188145e442d3d4078cc1c4720b0c542f0082e114731064518b8543e469774518a8260904c54c41060587dd2d5185123b7883e4ac1c3f869043dcc7158072b0022b8fce1887b82a0098a0c314c48c4c31052d8bd5)))
(br 178
(k 8 14 0x619ccc39b30c140e1684481088d85faa2a08a6c2f538b9b60896c2988131504c1c1505adb910ff0a1b9d0b12d1b150303f0a96b6c0c2d0f072f0170f911fc2e618d8a82a382a1dc56110c74a5e621790c562c0057f03088032b33930443c1c088982d032f9d0ac018b978a8d80817429989b01fe2e0a1e19910112d850700dfcdc051780ff2b5385faa1fc27b94e3ebce0229cb7b45c0296a9c3fc27a8040e5a02d1a3d2c58770c4be3dc328b81e63ce00b4a03815dc652f41cbc5c09bb8ae1983978828105b100a260287989680f2f20c173f81bd8f40f05db850b)
(br 171
(k 7 11 0x906c5462070281ee0a8925e05d50110704e745f152b02081ce83318d52065a0f825e36020639a738b005008a80263161ee1881f208f8e065e2baa015040b8180405cb40cbc0a2a36da0b)
(br 185
(k 7 12 0x98392231044dc06c0c3c4317b06316088db544c04ac3100309311241d1c1137019f3819c0f04ccb46c1c1331012f0cc6241050220a90302d28bc5c88528b8062cc4179222f004b62e94158982e310517ea8ba0bb4e94af1780a2f8d011b070f)
(br 206
(k 8 12 0xb4543e94da162022a310043d02d2eeb54ae2c18878161441014546e0be744286ccc1c0515010442f05a360a2a05e5b0a0446c048b0b46e941c3e34070ea54e1c5986362a1142262288441c2a0505485072f4701185073710a4288988051b6a8ab68851105e85199d35417ee9b6179687c286a959c2199697d485e22360e0bdfc3d0fec78b2fd500afe9d07a562fa91b15015d)
(k 7 11 0x1454018a808226a9aada2ac0221a0c5d28a90a1b082861101406941c3c038a22b126eb5417eeb56c4d5087634b526a8051721d2c88430bd2d3c58a702e383c46e8b80b6255004ea0e5b0a1635431050122c0ac5d2b550ada016447b310da02e825b4b16d5150f0a50553c587a05850bb9))))))))
(br 172
(br 186
(br 108
(k 7 13 0xa9d85f0b17c54fe33b0644651949d01930cb3a1500644be43e23cab8fa8be0e8882480ae816447ee400afebe4a0147fd9b5054fe1ee24aabc8020fb03e02ae222e40c3d018031f4901912b16a16249923217dcc0644004f4cc3b192047626954052674652a90401ce8081ee652ac093a762ada2486449011ac812b1501422fe08a3233245252cae3b9dbd)
(k 8 12 0x13d0603df8c83bd5cd3801628ed748b3283ff723b4f172fe0025f2673a3a7a054fe7e65eae59c6abf8f24d150fc2a0191d705046410b253b5238f2d5a9010b07a020087a7e06348c9aa920f444ce740518a07067500402a7895605b4651b40fd1f0f7196041f43dde4a9229280af844540287b954118cda4e105250ca571d408a6298f808880a3287a06058100eabf8499d0666c36ee5a40c0f3050f4590681ee7e06028780f7134901912b))
(br 192
(br 102
(br 166
(k 7 12 0x5e15ebff840887c87d8734f515ed42a5d53d56a7ea2baf84f32f1f8b02f4d3b8896f3226a48f667ea3cd783db35f0f3be0ff37d3e8e4aabda808edacc3e47d541be5df84772fde7acc010049566ea0a8660c7f02b8a3f61f856044f3012f1ec1ee28fd83f65707c231f71b08c1f2e63a4e9ec470203ef6a1f1b011165)
(k 8 12 0xca5a80afd78111fb19604023ea0881d098f4fc0c329e8bccc2f6aa48695f04c4406b4c18576509a023e5e333a2f9941a2ba04733155ca92280af83411044ea9640902226a80d49aa8e06acd15947d45f17ee45f17dd48100eab2d786f4b029aa112f8116545966aa1f38a045960400c945ebe4599754047c547b028037b2f414555f790ca0f80bd8f4440f9e8ca0baa15d941a0081aae26add947d417ec0c7c4b5570745fbc59319756bc01e2a047d1d01eebd7d011f2f7f))
(k 8 14 0x41ce9fc0a829aa83b9af054fe0ce2283a702d99060789e78f83ca0f659f4e355743a0f131aafe20d7c54178c11064673a03dd42283156923411031d414df4f81d82afbc85d3b111307e5d8a8293e0c1c1d24a797f3b1949dcf339de675f1d4be2c8eebe2a3cbfd78020c8e8055f151e41d117f1fb90bc22001051f85089de672f7fbd0ea111fb33c2387c1fefeabe3a3fc28190ac18fe152f0fe19772285e06227fa0114fd045fd4ff4bfde11445062fd90473d9408d88ce9679551e40c8eba84433cceee7fa31d7c28ef3319ddefe5f7a174676792bf906323ca482fef033b0727))
(br 204
(k 8 11 0xbed62a12c9f8e87092960ca7ecce87e358a86b2f7f244da0c97cede80a6d0144ebe4980f36b00af802558057d02da7e0ae511fb00af9760f817500ad6008fc13b5afbc81a0057c1d6fb6b01a067e5efe03c02ea24814c3318e7160601809fc88018f808276b0fc4e02be831625d19175244d2b998ca5797cc342083403ca3e065e19864490191064151bd4c30f53f03104471907da22f01336d9d2b)
(k 8 12 0x1947635da8761dae8147cc6b4ef48761ac544f806d4cb3bb2da18a9296338182a379ac7fc3b0ed547f093f36090a01328ca011f0ec02db3aba1fcfcd826c87cdb3a3a3382dc8008f880a3f808f93aafca0067ff2201814492280e880a4b7207e4afe150be759400a598aaeaa5607fa1400ce9d4ff42b550222f9d0bc4a5619eee7e63e9dcac24ef15e0b28191d028fe151d47e7e6c10053e159d5d3b07))))
(br 166
(br 192
(br 108
(br 103
(k 6 10 0x59854903f4d6d1d12408bebd8583b253be0c216bcbf0ed917b0ace5a0a03ecb4ac6cbe8470884cb61c3a6f5f4bd2d67315343eb7fb342dd93fa8137767ef2f)
(br 92
(k 7 11 0x2f9298a5f0e1fec94ac2b67b281f61fe8fe194ff8502324e699d3f4fea5fde0c801c942ab8161a21cbc4415e48bd940fd87d81f63a0d02cfe0695c645f11854ff2d20c8e338ad2d5445248cf2159c941412c3bbc25672fbd)
(k 8 12 0x5957368a527be981636a7b9dbc844844bf14191d0925e775204c146704fbcbef41e8485ebb1502f133d9185e05bd80b433d09f6d430525310164a02c95ec05928ba5e26074764a0afe418567a321e5346d42a782625050b4bbef2f49e90192fb4d01a2a3d88ca8cb0d0340b6d13c5e225f604574ec4cbd0cabd0d6f90bc0b3d2485abd052fb0bf0e0c4159d9e764a004bd11331b4ae1ea0c4464777c5d8284d191d02b76492f45)))
(br 102
(br 84
(k 8 11 0x3d87d81a02e041a018b13cc034036b62de25e07ea4fb8bdf0de22e6de9018046c4f5bc6d47e69405414d2028fef69fe1f60127a69b51f91d6629fab2811033fd00266113f98a033fb5044009f844ff403650047e4188da87c978d8171d1162f022fad47ec7923868b13d03ec15bc4932f80f09879a0c0fb69170139333188861e2191c55b43e400b17c2df20687d6dc51f4bed3f4330f5bc00c983416cc053480d057b0fb77c9)
(k 7 11 0x780f2f20c0f2fd9d31cc5eca08934d20f0bc0797ece990625adcfa5eca1f6026db92029d4430ab687a223662a0cc536dbe4943a845cc19816bf49fe0fbc9b36500a1f8cc4db41a725b744e14388e0a62acc4c950716588ce9619c946fb3c95577))
(br 120
(k 8 13 0x1d2b3759663f6048de6da2a17fa40507da8da0eaf81ab81d57017020c8eb6ef80fe92f4ce83b30021e00828790f3348e818b859a5aa8330c83fa46d2bda80f572bdb77c0882db46d9f0dcda2e02802190f57032d8504d0609a0f2c279b724650236a7fb961f92d1b11633deb6b4506790746d0f90762cb40340874bd010f4b355752bc37fd9af80b854b60415d3676d0ce0619832f5e72433d98b37f50114ffb3cd67b2af433e4968d9a2830aebe2ba7b819571f519e3ea5f8b1b400abd7da8ae7fa5a2cec466d981ece96aa04c066e6dbd8577)
(k 7 11 0x30f2d03c6c3cc692a088e81bbb48360598a3686ecd25dc02e7e6f0b770e9d89867c58790f4184c47164037a6cbc81e49682d7f5678cf7a0e91703d61be6cd9a5e80613b3670268e4b006256759debfae4bb8667f1061a69b68a8174989841c9e498c0cfc6c5d9244c313f8fc2a365f5deb31ff1defead92d1dc4a8367033b05))))
(br 120
(k 8 15 0x17f25ba1586f9a5f369380ed9af80bb303f0309d9b7f80ad9b6958ce1b866153197a7e596db35f2cc372342e45079a20d2216166441faf969b8c50eafb6f5bb99e419593c0b648ad7f762c57ba8511d24826320f4f03d1c4f044ad5e01e9e239a021f81ff0c59585b5eda3602c1e1b938668199a1e6ec6ee0782c1a6aeb2becd374f702c18ddd7d9a6e1f26d00a4e0c5b4330cc0cdef44d01eceeeaa1442c6f98b681733078198bac819b96d785a089fe80f550dc0f7f56c96d79b219677b30f55cd4f85)
(br 198
(k 8 11 0x4e2ddc3b899a42c0db48783b8ffcd836d51db3829d63b20f54831b4f0925e2fa6c126746c09e98ee14bc04026033b0a198da793642b38581927566241658e6c77979deeebe24cec29b938b317c945885c18833ea442fae2c0b194bc9c0268dcc8904c730fd9d30046e890628e1f4c43dcd94490781ee6aa07816318787efe7c20021e6e0784c2f9e2f54190bcc3c11024227e8e1983c0f11022665498c2206329fb9f8d21309c2f13d30bd94498474ce1b5e59d011b2b)
(k 6 9 0x1fb68da0b004fc6e1fe1b40ec959cbc6985804add459378902509978082c228e8920a249782d2a928929f13773785))))
(br 178
(br 192
(br 102
(k 8 13 0x57126260a649dc05270b04e06178661781c984ee72a1dcc92d036902d334b05a93460fddc4e07d968189ce91645805b365c91d42788152db43dc6c8faabc274bebc4e87cb687b84722f644b2291d947d43f8b9d6bcaf1861f2cadb925a274b43993dd5e1eeda028ae0575d31b00c16d79d42227cebda7263e81f68eda964e2a57af425764265d2f0f70dbb2751f87a6909998260f0a82e48ea054e846227f0e6869d0f70132d231fc1725dc229ef44f26483ecb47b252547a4b2f2731)
(k 8 12 0x1d82e05c280b03188ec499882e2a0a3eb724e8542b816d42f8c05bd00c279182e0a2a2783c0a62d212a060a0dc3a16260160c4f8289988d2044bd0b770cc744e74098793c9b17603d933c1828ad186713ad3772bcb4770e0980a4f310149e2bb2da028051d0b164273a00c4a5e19c9414c6f412859030985a67253101feb27f15052bddad91fc743d81bb8177f050bb927))
(br 186
(k 7 13 0x1dbb9069f6e4280585db00b0a9f72016f41b8d69d0b85b9271fc2cbf8698b152fcc41415015fc629e0f9a4362e4d20b2222ee411c5b4988781da79a62c5aa1805db2780302d78eddc7d5c62bc15a42c82dec2859680f713bc9d45ed2888fe6385fcc4880f3ee82e18baa443dc4f5000c88c766944748a7a8fa80453d4064407b80988f96c5922730dc0c375701e2a91051b2b)
(k 8 11 0xc4149e0aa74630e00c673a358145463b20c42a0a4e8c4154e93edbfc9d18857641518b397de86e0080ff596d1b5ac7f03c6dd4543f0c60a1fa04c6031722055b400ac8da3c8bc04cc0ab6827e56e84e5e0206373a0be65e0203d56496da1223e0204fbd90f902b1eb925a0f93ec10d2f253dc3f5b62cc4ac0b0edb44d8910f76b778b01f229dd50740a1890a1339ceec816188d6170b7a4e0932cb69887b8da18979380043f6440c643936d0fd310f78b2bcd)))
(k 8 11 0x3b4a608d882234d4c25e42c0fdb5041d87e66138cb68399180c9c230ca98588ce8004ad8c6d270f702f2b6302c9f3423139ac1da149f354c13e98a6021583d25e693978669583c58c3c44c4014685f011cc02416d3f0d3d5179588e15ac82b474b6d05f7a015adb402e28d60256be4e03c0abe830884e1f89c3ddb43c40287884e561582e0c0f1a64e0a09f4c0256be0ec2c440507883f19725dcac3583c4d35f0503ecac9db7b4111ddb434878835f0edb4168c2f8174cd31db693817ea8fa81f2da07d8da5f77139b2c9d5d32b5315))))))
(br 166
(br 140
(br 174
(br 102
(br 172
(k 7 10 0x28a2288788e2a1e8889e399f0c61e110c4233e3f78a3342cfe3f04ce4740998812920289e63137f08cc60ad699a7e07022f8379a668fabe2f83cfad94eb3adc2db9f71f0beeb6513d413eb04c3e47cbfc75b2f689e6f8288f765cda501)
(k 8 12 0x10c8e568e4057c6dd6b28394705e68311c8551c3903e413eb2ff011f062328826a1ec6059f8693741f66a1e720564c8739d466a8e1c9b8e3030bad0c69f931b8060f1c99a150e67cfec9f0bc26ed1c7c6dbfd83ec1c96d6807f487e99c2c61f8cb16f12ddd0147e53c3fc17e78b4150bc3e5cad1c805113f03c729e8e2b41405873c8de69e16078267217ab7340f5747c2f630bfeb4134f2300c1e0a12744ca033f011b01e0bad004fc9e0bfc047c1f3a83e463fe10026327bf847008f93c547e568fc9e17ce1e83f05870fcd437238465783e4bfd4a023e05846620f4f2d8b))
(br 96
(k 7 10 0x2c56bb98a1d2155072162a878210f0161a5282cb321397749130852143e40da50fdb3502c622b42c25099881aad0fdb03e40ffcb016598786c28075aee3f87f6201cb8029f312105063ba07f73387a58f6721fe249de1f0a6a02c8cc539834f)
(br 84
(k 8 12 0xf350ff0d45503fcd61c3e477828b11882c387b87550e3050fb10e0a36f201e360ffef03de5a6bc24858d32e348119ca080fb4391869a8781b1f02e62c602fba690b05c3c3416941ded35a1fe2b472f608c4da62ddc1a8fc80bb513e1e60077c2a8e1dc7d48100a7b8bf3862098d43c0b89a0ce69411c8da4fee20c0bbb0e03e1cd47e2c41817740782c8da46c18ee8438fc91b74f4163b28723dd130e60c833bd8277d891b4831232483c2339350ff4f)
(k 8 13 0xb13e4a625687ee8280511bbb487203d8c11879cd29a80053e0a624a15a227a18d3e1131052302aba9218a410091b183bf952c8eb4436088e343cbc088c472264b8183ca8978789fa27bc80ac38fc9e8951cab49eeed23d872d2aa1d4cb0ff058343cd41888e22153d1f44c5513de43cbc8c018a8632f279889e723d8347b391dd3c2e0c210f20611e144222fe2c52e463c818580d790f102a26318c0403078045c40b180603be9f3105db))))
(br 180
(br 84
(k 8 10 0x394f0820d130f01e4e09c3d2e1c83d3e646c1a8781e09a4a784879050ee0a5213c4ce46283cc2fa7f9cd16ee4e1e3a1c93c3cc68ada33c81828493b518764f56bc898dee26af81a392787989f06488e50ece6a3b8be9fe17d3ff955a0fd88e578fd8dabe9fe3fd7309ee60ff528bc427dd282e9eebf164e16124dc13a69dc770e423ad4d7b0b00bad230c4527b2e1388e5f09dcd1608d36b5ec5f398674d8b350f55)
(k 8 13 0x1566091605f2a68391d0e42e94d4451159c4911cd88b3a078243a2383d1704bc4d278264f04c9f6bb227856ed9dc9fce1b3fd02c0a41a785f0ff214ffef09f564d8284cec0e4ec390ed75244c07d681e7219ddc3907feb5357c07d6cebdaad18aa28854028a078487b3907827bc2a6a48588b0b03d559c13c2f0b4ffef01e1245334d90bf347fc2f4c07849162c529b43d566c459781d394f051d9d3459543f0428bbf9c1253ce50fd31b0925e0a38a461e8a08c1fb490f559d27))
(br 186
(br 84
(br 188
(k 7 13 0x11c07fbb0f2e0b9540289ca48210dcc361c0289ca4829a175e1361a270b00d05792a90e4e06b487d28410f0d2523f970d252411d859582927006413f551db6809390787a69290ec6f13fddf08c920f410fcb70b04602a4ee883b10495b7890620c2c296923e5b54f)
(br 208
(k 7 10 0x247b0b0e423288781f70487f8f60f1709c0ab2163a218252e074e5b604049b8220f304d289ba51a5dc27acf882f6a9e161a15cc76a6d13c4f65195b79c07f9b9b43cc860e9233513879242a93bd8a21f5e49b4fb5050b29)
(br 200
(k 7 13 0x4302ed421a1d3c00c393cfea44303c25444303c240105abc1ed0617629f6a0482c0580d68125885ac90e7f520583e44e71398c293f1dd6a9e07d6a88b87e0f303d542907b488208f629e5286244a23a3b11ca25248916c951410bdf1a4510b3f9812489442e945101ed20901506176a9e1a07413bd9a5dc2c492b1a4a5159a8784e8302c1269134f39)
(k 7 13 0x78394f1443c1dd5ea3be9f0396f77717e700a522450e4e1e279c8798e86e3dcb86a1789387aa81e24a78480081bf8c4720e40428918687b48a5df2945c0093ed1cbc410694392f14337ca50d47107beb213c9ea1f5e70029e5e206d28bb7b96e0e4d694528b8fa8b5012f15f0b))))
(br 102
(k 8 13 0x1084f1b34f0b6c1be71b4450dbce270bd93accf2700bc23e80a3f3ce27d91bd301d22be89dcc1c8491409211ff36c1fa2281fa3ae7ce6d8721cc080fde7297301e609390c473021883cc120242d21384f9e2187dc5e6471fc7feb217d1b650921237c8263fe161241339e70ff0052ffb76787e46cec108ff827c24385d1c89db8293d1f9e71921f63b0e4876c3bb993aa83f090050c07fef8be2ecd0b1a4329fbf9f086cae8cafab20782eb4005f43c520b84f117b503f4bc42d3c00b296a2f10b3fe701f8a5503c3cc0107a18510f0901eca8a27922452f10b278b)
(k 7 10 0x4d6d6c89e0b135b5cc4f1b6746f4c1b067d28d87cc84d6787a28391343e75823aca05e30bb619dcae69a00fa503eb1fee76d851b5ce1ddd5421df49dcfa502f1af156943c33d285a683937058bc4cf652bd4a0782c7d61ddc0f4d80f1d9d4f8b)))
(br 198
(br 102
(k 8 15 0x5a88253dcdb0ff024171203e746c69049cc0f903e67429049f8d8078d824fec568d826640107a2e9ec81e3e8920fb31b004120141efa373203c7d230f341823a88079ccf598de2821db0421e63fe0fc3ccb3c51b5fb01e390f327715be47417a38046e1c8fc8514210bc1f79e0fd042060f7d07e0e9c90edb4b286777314261fa0986c1369026051ff2746c650fb4bf9f088e010021e293713c25049f85f39321481fa1e3a0083d144f0b278b04c49029fd8030502c4e64031d0fcba129c87e0a8a760744a8a3d09cfe391304d246cdb99c0fb10ed86a27b30f55)
(k 7 11 0x25c0a2a8550f3507416263382ed807d5872aaf61255416263382bb80a03756f61302b295605099d83f7b552100b230febded90fab3bcd439834f016ee04978553703c2ce9858450f059884625371ff9b09ffde016eebf16556708a1e079be08452f0263a9e1443732458431dd453ffbc743b91a28ef77550f9d27))
(k 7 12 0x569222948082a2294b683a36aa8246d15516028a1e28a1428ba5543fd123ea448b16160081d390748a52da448a28916995163a36aa81a8915516da8a1f3a0581d736d01d736d551cc0eb9b6805942a8723a456d1144d7b0b8b3f0a414859548a920e6138b0b2b4ee3a5503e24d23450f37)))))
(br 136
(br 180
(br 84
(br 112
(k 7 11 0x18070e778fe40a81c38870f0a8fb080f3004ccc5398d03f4079af8ff8fe6ec0d008181fe1caf43cccfc51fc9185815c502b762511c0846820789407a5af48c05bc5f9059e08780c057fc0125083b2288e57ace46aa1c92251331d)
(k 8 12 0x621f64d23559703a0bf562469aaa270b09a0bf5348d546d3c93878119385ef491aaa680b0f3628e81601aacb9e819879a0c740a81cb80f3578f802da1ee207c1f6a66d268b32503dbc4392858663a4e0fa941f532685e21f52c3ee8de6d9b6643f4183cc75c4143a83fc1605ec91805918cf74142c4648c191d42267ba7a0021e12822027219c10820d0e8b9e48c4c62894c46f30874cc6f30954171d39834f))
(br 114
(k 7 11 0x1e86d488c84c10c893ada66065b60c742302216088a81cb80b0eaf817364c82c331d530a63f2c20a058342770af8531f7503444264aa0206308033a3b220ab1220f2a68aa05f083f6dcd32093a0346da1e0943b9e4d03a1f76e552f)
(br 108
(k 7 11 0x8cf608c94f44080514368fce6c3d530b5d00266228cb046d9d064663685a98e829b64af52f2bc9b2e56dd3053352548c59662254d3a1aafa6aa8786f05b38e50f0acd9debd53050f24603de7940f8bc5341f43e7c599f7a17ccf760a8187a1323ef2f)
(k 8 12 0x1e916ef3082ee97a0bc62c05bd4d01f7ce87a50ce46374941506a66a1c801c10f01f6ddd345802c2665e984d177ee81ff0b07c36de1de10ef5ea9b05bc3a01e96fe2ef07cd5843ec8cbf3c0be1f61180e5c3a11a79a225599e43d55ec263d8da3a9714d4a6d0f04af6834f3517a77af42d9c152f42e6c6d0be4a06cff447bd1600c4a637aa60454c422993c6c678799eb3311f6105a3))))
(br 108
(br 192
(br 112
(k 7 11 0x779c4716cb280f431f8776515195de71cb1b03c0f20f2c8c2413314133f19b1b9040add8bdc523129e858233fd0829fe5a0db65dfa60551c008fa9b4e43f161feec4633c0496f5bc393f966ef439e4cc74075fd7415bb0789aef0345)
(br 117
(k 6 8 0x2058c4208790606233220c0cfc451140c0d92c8b8b762a28d160aa1a38221d0c5bc7c67b88d86f31bd25)
(k 8 11 0x1e48d14257b05a4617d8478a4a7a1de227a0c98a2201b140514129e9de2d7b0b5d1662659e2966059fe1c94010725a7931431b3250b7b0056608e28dc1e7148c2d15dc39198323f3c84a795f08a32ea4237ea4f223e4945a2e1e83f63d45750b045230b0e34a720168b4a21aecf46459b65c4cdb474b307cda5a0b574061681f10b792302c3a0098b26aa4af609adba2b3194aaf28a56095dc119905a4607d6cc955477b674c99652abc802112384a7217fbde4d4033448c59cce0aec19b68e81a1d25710056600b23d14d59b687fa652a888ca77b66946ce098a47362b79450f)))
(br 210
(br 172
(k 7 10 0x56aa60b28052507865631be2c4d2abae28fd87e32a2dbc26ba8582b6520c5f16123b8ac3fa2aeaac081f36b899e0bc47fc3ea9aef8b03f6122695859049fe0b28797f16c8ac3a8c83ecd54740fb885615848321fa29bf0594268ff8efb1609d69a3eb160adec7a11856795d455501)
(k 8 12 0x32af5dc651d40237bd0fc3337ef2f194ac3bcdc74bd01eb0094301034bd2a80f693e590697a550137a50125e3a87812750b1fdcce054fc0f75b36d14432b333d662b1d166da7715869ba7f8da00886510087855771dd9c5624c943bbe16ea078642187865cc453937890dc1632bb85a5613eecc2b01faba27db7a68ff82a22858021eaada0564d3bddc74dc0bc5d60467958e8580fae7bb87f11f54d244ac6f229780f58750b19e32bb9b84d2d0ea5e256160fc32334d032be366da3a2cc3fbbbaccadb4353fc0b07cd360205f53ffa4c04942fb4430bc04010f9d10c1fb170682e550137a58b))
(k 8 12 0xa5368ef2d2f01f82360c4bc65978ac2f8b0ad3a36024db045615805d40dbc91722119d0f03256651ddd69b1587f8a21989372449d2cd54bc44ec593ae226acd547cf200223820648a220cba95b290e686d9b1b7045633ddc560399f15e8bd2c387215e4b69680110e560741a7580c396d28b80beb758b0f21e1e4ac2c0f03e4ad7a710ac439dd36d1b0043a19515e400cd8ca56ea00a04440f95e9c42b656d21ed)))
(br 114
(br 172
(k 7 11 0xc80a4a5d87826029280a1f97922830fb03810642f09878fa4d107c36e28d6fa22f2fb0d22291064976925d5745061f60629a8db6afd0a79244af8a75fa0985e5f63eb7cf5f08de694f30141f964a021da06167f1227a83191b49d910f0e12b4ee6984cb51af8cb1b53331d)
(k 8 12 0x1fdcdfe1bc67efb4751bc5cadaed2b00b060491d7aea12d7aae1c9b8b8320f12ccc1d396d5305ebeeb01f83ce36b34bf46890d283b103d2c0f395308201430bcc44105c045f30fa869b87787d9b8621a028cc626f015f2f4561cb6f680fbe71bc57bb61b4bfddebd378f481e0a1b4bfdde6f133532da51b45e4b8140f30f094465ea666abc11418bfac050443cc34626db45e01acc5e0fcc195f380fd10cc1eda25c0cd222028ae0c07e781e33b72f530fb03dda238c2020b2b04b0f61006c3ce5e0af4c9b1d47eed2be76d01f99703098060e894cc146d3a85e1e61e028bc332b8353e11b))
(br 174
(br 172
(k 7 10 0x32ed8ca1f0cc1f57781ff7a08b847c8f3cbcaa07f81ff0e5a83fd3c3ba9b6c2f1f116bb6d20bdf4efd6ca0044417f0e79c217a9d985e2d5d6026287c88ed8f958036908c1ef14440c1405c08040111488996a0fa87f81fa3e03f5a566ca4f83a3)
(br 188
(k 7 13 0xa60bba3bc2c66609de461e5e33f742f05e03ba2042c02efd63e801831787d8b30b008029ee00c161c2ce4cd222ca2bd4dffca9eefce0a89e278bf9d1c690887b39018ce0c2ff2b97808d22f0be103f30667979062fe119d9fba0feed275251a469d1196cc4401c39949f06eea65604506f61dc2da4110581617aceef7711030acef59bb878280a834fa3)
(k 8 13 0x679780b00968b8fa8170b334813197c5c06d46697cca562f890fc310ac981c968e822826e0be2dda2447ec0332c0ba8587f8161f90e8c6025881fe8d27ea58d272bd2d0f5d45a8ac147a05a9ee1fe16b2b488807fc3994ac9f0643877a5af48f3cbd4c7706f16c87fa79683e87f8ffb8423b7887c4f2c5bc43fcb4ac3d4196a0a1284506561e82a0fba82807fd8b78a796a9817330c8e42202f1f54305b6a2f16519a256194ac9e77a1cbcb43fc2c4317c5d120212a0c3d4183eb50517a465f9e014942225c18bcac02b7880a5e97f789e199e8665e05872d53ebdd)))
(br 102
(br 192
(br 84
(k 8 14 0x17841f76e6f1e70321d1f1ff2d41bed472de2ca0e8647c378cc0b6b0e21c059feb7c87a1f669b50fed32696577eb055b705d3c2a9bc16f60cc32aed2f36a074750b87fdbc331cb487c8051eb79a5dd943f0de66348c8552c1f855ecd2f21a4642a8e349cb6e481d130281937888331cb786504190d05e72791d4ff00a066c4f67d46f12c72da4f7703fb781e61619b5b10bce5bc4f3ce748b17b1e9182fb7b1eb7aa85e01bd81798fc8c8111f9333d02c3811188f216461e42c0d1503046260d3936427e8f97f9060d790061ccc00899ae7a831969a5)
(k 8 13 0x5fa62dcbd945d88dec07db97aa82f20c5fb3a6179076e0bc19830f9b3651a4f62f55e103ec1fcbc7e2ca31a45e41db82605b3e10338a049d4740fafd8ff8f2d3b6ca2687b660ff0862bdbc87daa9086d1b2cc016cc6d7ec62acc229be4c9414db59899c2253cb4b7cb2822828cad24a0cc19b62c1fdf143f22fb250da3d8f46dbecd55dc0bed7640ff978c50bf65bc6dceeca19c0a4a0cc183fe872f8bdd))
(br 186
(k 7 13 0x1a49506036aee006d4b432bb8009f994238ba91c84f378a1c06d4b43fcdd19427806d45aa7995d4395ab687f96e481525f01e741c5bb8476f16c8df0e1445c511136cf8802696517c00c38bc40f4f178b2da51b4708e8472b80a696de101b507a3fe7083a8100edb4b29081e43ef97ac1b47e469790fb04a7957af2bbf380882e880a692511c426d83e11b)
(k 8 11 0x59d187f800f39a62fac55a522d5ea419e794279d9805253c88e379a406bd7979ccf1be59c05b3a309e2f5522c9700f2f585e0464e5c3f471e4038303c065e03ce3481e0b461f63f862a7888bcbcc07c9f8b59d11470fd1a3e964fe6eb2f01e11b02f9fcc7c5e3c20f8bc68c3a8ea7e37d7160046e0098c98a36f90bc7fc4d695f03669811bc3669011103c69331a464453498bab28790fb708267ba35521)))
(br 96
(br 192
(k 8 13 0x2d6f65e2874cc4f134d9a52d43ea6d52bb8ce4b83c3ec67771b18a25010e90aabd8aa0de4aee1626778bdd103a1e4bba6a2a89e1d09eaa03ee5c9ef34a5a4b8aa9e36334beca07daa908190b48c62bfbb3c944cd1129e47f72d0377693bc7f520cdace20c236bd64186f96725a577345067792ee8378df9a1fb6511419083f75365b4338300c019fef7af47f52cf3594446c1fde87e01258163f0aa381631bdc907c6f1b12582231bda52d05)
(k 6 9 0x13c5e26504f5567016cc3fc099a62fac55155de9403ed3566130f029069e360983e1c866dc9f060d22226008d2b7c50eace0d940eb48225baf9e5ec834f5521))
(k 7 11 0x9e7717a2e3c846d2ca208043d02eedaa98058721d4c9e00a062369770ff16a754f18c34afb284f831a5e6d4151c83969250642a7adaa61b5a40e60f653c3ff24870e764461cc185e87d9355506f64b89a87550453cf404b3c8a81cb93e0c1e858623908a791b486f0581f0fba0c48c0b036905a5)))))))
(br 192
(br 112
(k 8 14 0x20c5239250f426460040c058a48cf400c942c140920c2c011d11a86016f332d0231fb0090800bcabb88828f4c43b8f4440140898591e7805253f80931194fe3d11230224604414018f3101246057f102113d3f03074d91ac19b31a12828171f8057e48734ec9741b0b88819996b08198e43d41b3f3fdd829451061d11050744c940fb7080a17d8744ddc8c0d87d837c23f814665a06e204eec6601806bfe0203f9e70d19c6cdf76059140cfc1f47514bb133a4ce06fe018521d3d0ce163e8e89918f21fd85fe3b9e1dc167f23fb670de0b0518aee02e2c86fa260128662293d872527)
(br 117
(br 155
(k 6 10 0x7b09861a3138b2d1750c3c630c981a1d592d0741b30d19321d2d790303db38184e8c1d71204b20127250ee267101fbd1858eec2f630cb8ee3a06018776f252711)
(br 135
(k 6 11 0x94441280638a8c7e65446646c04c3c4e2ee0187f235252d61094df0b89858427710682250fc1f301032d690042e00a0802163880fb99a30fe43f2012d043322527111d)
(k 8 14 0x882c9045e8d1405e14b5a441c981fb1dc187f926208bb181fb1f0fb97607f8bce641f91d8bc9888d83b8fdbd82d10928f28313011f4a35d0427ee1fc8b8e2a31f7951128c418b9683f5900c788f750fb9aeb24180af84e0763fe61790fe0c4b460ffac231fd181a3f692d811a47d710788975d128f60fbca91d189c440c2c5d018b2bb1140cfc13164828103004e981250b49016b4ca919ec034b507024a8858441d1a28113196b48186971067032ce0ddc77461a8de3fb046668c01c2b49693e0b03b67116f272531)))
(br 137
(k 7 11 0x3b9079e01f72af60c452aa0fe3f74f4030020666d25a095fc00822cede66052311f8761b7f95557b0cc7d3a45f2d7291dcc407db39981b4d180047e5a7a52099987884609874cce11f43ec3f97c8527fe90740169332d0371)
(br 97
(k 8 11 0x11888e427044f426320864f90fb8887f8275f3a8024311650d25a6e89c76ca2e66388b33d2709cf6721a68c77710f4d207ab89692a09118949ccc1e87882d3bcab88334e81e2232a1312938cb68270109ce457193f819198789c47f37cae324e22420d5079e3d92a5d3d2d08641da843392ef4bd84e8c08c321f62d3bca8e5c43d09a5a41eeae87880788cc181e226374423223450be419b3168e2b3253d270b)
(k 8 12 0x3743d2d06c5f6693744e8c3e81878846030985a7ae2027bb9e0ec6af63d2d0dd7b350ec4e8c831340c261ec0d07ba1e22556483dd0f494b313270f2dd37c06aa1e21f804f200865d43bc0c8a3ea1f850ec7a451127215d09c3b06636391c6d4060c3f0c8ae02ea1f98c19578533c134187888a4e711100b8c8789a40c138ca283f064cc0ce20652cb30327491666679064444cdc2709d2413ca8183f0f128c1197d96aabd88611046cca3790049fcd1bd82fb81008edbc944c0c87c41f925710ec4c2528ce4169f8185aa3237b830b77)))))
(br 180
(br 112
(k 7 12 0x3f02c2a015d03f8314929827226cc306005bc30a88c2023aba1f884392ea340704cc1bc16bece1c8a7053a3190a013f6123cf0de6608ddc34614eb04fc338d1cb88de45048eece0a4942a6708c7fe6c2919e088b3a4e03a0b0d468197629018aa1d0121a629fc3919e815bb01a2a463082c0c14008481a3f00b080d1cc18584607f23e31a02de2ff83d446251d332d)
(br 172
(k 6 9 0x1555604de43dddcf0fc3bb086635c4190640b20c6564610c8fae82b1a0f8bc4192ac29f87880f119228418c87893a9201a2bb8160a0ca7419c11d27)
(br 137
(k 7 11 0xde29254cc1a969c4340b02c8c3d8c206622c844cc0b291702666295102d07885ac8aae89f088b836615103c4c23883c5bc045200c5c22324b2366f6d158d38c148f97c6f854d1da1b171060292c987f8c230a7bc2bb9265f0a45c6137c2d781619e8c5a366f6d3f)
(br 117
(k 7 9 0x431d18492018c24a628e0c24a6218575244689c74cc451dd840c047703c44537b3d183f1b0c5bc3a5a07880317189693b685a0f102d33d1d28612957e8ce2ee1a04e04810798080f103593f015bbc50e84c33bb8b40c2d25270b)
(k 8 11 0x2c81e22d8d1a60788bb04cc078ed8e2ee2d1927026e2722ace227491bcb3191310c09938c80f15d073ac8bebc693a0f127331c8e9b80b60dece272168da1e24e0f4b41e23893dcdabe0ab46f671394d04c8309b8807881bd807881bdc181e2267e41861a31301a26e2722280fd9b49166261e24eee14a6b9e308c2f619db4d4036489d1807dbcb74a5369abd8f4b4474d87a5a4e0982e7e09a0c553d590f15d0b)))))
(br 174
(br 172
(k 6 10 0x15e477dd03fee12327cccbc1f0cd8c0ff0d80ff32a163df7cfdc41780805110c8cd8c0ff08100dab28221ffbe7e39db0795d1f01fe1f1100b183e853f0f1)
(br 196
(k 7 11 0x4a6a5a374b4348287dd78970292e050fba301d0d0b0d21b2e10469110d052da50620104e5c030c81b0bc9bd9be17130b3f017a31328dec6e7202f9c692d0226e17dce339fed285d186bb8013f0661a739fb8800998f8050b0d22597330d00c03013f2d2f)
(k 7 11 0xbc19978be05da83fe8dde2fac396e85e02e66c639770c602c887306ef47174a07eee220894a31bb8b808110b8e868d48b8e622ee0b9f81a4b45e940b53c694e640f3bb868581e2af0e2692d1c4d2794180a221f74a05c0208bfb18340ce4c3fc2e7eef2e02c8c631f9981a739fb880b2325c4b868a82c013f031261a3f0587e8d01332d2f1b)))
(br 186
(br 172
(k 6 9 0x36198d318fc2ad0a6480bbcd88a771fc770405402da115d1fc5919088ece938220486e04650dbbf921777c0619bb9788087f0c938fe19591d00cce7b008fe190f3850f1)
(k 8 12 0x3feb64bb80a19c1e2160959c15dc9c0b9f85aaf01a5b4a6b89c1e2044141f81bd96bb858ee0a47933770f12bc1708d280503772d970ceee1f878829c91756472029f9681e968e8ab73394fee870f977276d1b09ce30149405692d00182b49680b49404149c1384eba16348287dd780877d6592b38293813ae858d32e07d8310d69052da500cf2f04749c1bc4eb2691d1647f2e058866931052d6d09e61ffeb07ff9c229b8ce160df24ace0a4e3d92a0ed9cfee87250507d0503692d002260fc0da43705d783f03248ce79336d0f17785))
(br 120
(k 8 12 0x169fe89c6c05b9ed827cf07f2e0b1b07f2e0b0198bac87f98cde15dc1f9cc270a13ec9c5b401d75590658c833feb07e1633b6e4bb84f1218c0b3f4d25c3d83e4fc2c33248b24a9f819bbbc2af8da36a0d641341b18da46bae4b746d1b8ee598eba938163102dd4248646905c74cd640c81b19bc284e9d25c16ea361b67419370648102c330a138aaba02061440266191d7521af)
(k 8 11 0xcb59b68e814374e978139d0b3497737012b3a4bb8581285b3828877d1bc0429199b976770b2f8b04a021f83f92b780979623baa8580a228e832594a84ddc290184cbcde14016eaee035d47eda0cc3f032d2f1b0b41682875b4c100cb4bc1ff1fdc6f4fd2d0926f82066546d2509cdbbc282f270b4054b87d99605814b534008342c198e864266eee007adce658068991bb8ff82602d9c949c032d2f855f71))))))))
(br 174
(br 163
(br 127
(k 7 11 0x3fb0307d2ce4d947d6e3856a5d9d18d7390e71732e5d2e348d2b0fc403e93d81a8d4b236902987c01ad4bcf230971aad2b15a9603c72f05aea8f1d4ac53278834eb52d4dd46d93c7e63e8c974a95a69a9a58a67492f4cbece924d369602518687265bc83f9434d85d2d048cd4e947812e6a3f0ecb2d233a499232b0e753cba313)
(br 137
(k 7 12 0x98470fc89e239f80c19892826338fa1e60dc487e46a7a15aab46f77605123b0e8f153c7107d3c4c0d0c47e4d70027e4f31c53d155ec8c73dc88b1f43e41587c8565e5ffce8951a98347101a9e3b63c977a4792ec782f7d316e4ba169c4348c472ee38f862e3978f4ba408882be91185e7bc747ad03)
(k 8 12 0x38a7a9b653cb0f6b413a31ec7aba00dec0314c1b46260dea66a018a639357b5d0b09423128024103690fcde1f9aa49160f928c37a7983e47c841c818583e3754c73ce1254c3ede0226408076607e2d5b8a0fab47e40fab71484629198aba1fab40c04f4ac0f4c494311e84d07760084c8c0027a7e0d006b71c05ffce748fbea987a7ead2b030d42ff0111c027e0d12c06a6925e28ca3209ae02730631c94010c49fbce11c44ba31c0447c5311f044bb5a467a06201e711cc318808f918981f519a8ba11e29e88702c02decb2d13494f)))
(br 159
(br 175
(br 127
(k 5 10 0x463530415b2663176fa5919784626244999fad0470219c3dc1fe3f2016305)
(k 8 13 0xad710bd145d8672b1781f288091d3cba478a0ac052e5d03174239f97a5c00e388e05e4d3e02469e4a7a569746f3148cac71972b4bc62ae8024f802df8a469e260987e146b44eec6f09f2fb8127e1458e38fcca93e6fa7e5417da577d3e7a318c75231b7d45bf148c4aa9823956308e7a913f25d235a06638c57d0bed6628e2caa98a34594df43f567046350fcf39a6bf17d43e47c0f7299facab19226318f7c851720402de7e31c048f0ac23c7bf1f937d3e130a3be9fdd15e2a781fe3283fc84851bf154c15e28563f37e2547edbe6b12c5d3e8e145bc969701ad2505))
(k 8 12 0x2380581030470208e04ac4c130af4c2511c0a143c173b4dea4fa18de2ff2fcb18476f11dacb1258bc18285e1582878ba106be29fbfb5f911445052ff1c48105ed030942b274c77f6bf2288e42d158f97f8e7028ba7cdfda2602518a26b1fb1c45e0585136df51215ac3c2507a050fd8fb81e0551c512e260f02c2cf88e510bc3f050308c232f028784a7f4e8fe196b43ea39a61a7ca24627020ffa7f41828fe7a4a028785656979c483050fc5d1f3d03102a62f8cb035a4ea046f7fdf0578a15d789e3ee3e3913012105e0613c94f42b1793c2f01131825e130f09))
(br 155
(k 8 12 0x160142c4c298286a2151c3ee42abe04142dec12e46267b3b4142c0453090022651bd8e7172a48e1fe8506d0a1a3788e9ea128debb52a60a4b817319ed2e8e24c34ca12d4a9829f8881e8882296ca075ec53124baca27460a35d6f1bd46462603e96ba7a02037020106f683d3f0f67fd61f8ca1bb70a1f5c438ed874ba0353ccbf1c13074027a563e3dd1818063d8453c415a8d3c7e3b43e021b620980e5c26c2e04df3284617aed48880b06807be465d01530521)
(br 161
(k 7 9 0x4f717051101484068fb80882868b8fc2c4f39040e18fc840cc31c91e050d13014130185a0a480be381849032f28c4c45958a30d49350440b88c682ec60fb94442888bd685e27aeeb6c3506a2e7fe6ed89688a11a30d050f)
(br 165
(k 7 11 0xfb8684402260841b46f60cd2101530440dcb9ec06b4298fb83647c28b9da56cd808681e88b682c036575a7a02179ec81009e909f81803690069a91a7899c8261b8050401a3f0c033f04c06024292018c7ad2310402570238e1f702c22460103690792b97d9180cbc2d00cac06a4d1898820d15924110e504a30d23350f)
(k 7 12 0xd47c53c3f2982e183a09958248089a79c801130222a90d1bd807f020af642279027e40aa54c8122d68080113162098bd682e012047dd4c1504130084f138f1a81477ec485174f0dfbf40d881fe1b428bd6840d48df514fb7f12ffb454c14448c22a043e27b0980805531c8131f14f41490b))))))
(br 180
(k 8 12 0x9d98776e09dc8b983558de26df271ad46d3b2cd947fc24899ec7be3016f6daaa028132e51456ec5c9881ea0aaf8591855310a891d74e858193a6f00db75f2c85a4b889d650aa711df6db8316f0ec15710d13acb6637854150db91f13cb207c8800a7a876010ff5caf802d66209ea3f6b94503c3cc232485cee683f4ff0fc3cc28df8021e66207c3cd7e2a2c94472161e87a7b24aa87aab65305c5bdb71c0b328316f054156f651f049156f09f06ab179c42f8c310483d316f0f706ab03c925e710bcdcf)
(br 186
(k 8 13 0x557b0ec14ab0c5c3161eaad94313b01516550c4eedc7c55b2956762a862776f9a18956aa189db681cce802620740dfd940188f862da402ccbdbce818583482928d21fdb81988b71338c7d6912efb6e06fe00c14cd36bba4b8826051a40b378980aac1a43c933a3141b113d028d26f137f0140997db15a445ab13e396922826de0262ca1e84c4f0c47f74132487e8a51f50c4fe3e07e9e63ea004c4057f1f7f3e106f7f812086f1f0fc1f6f1f501538b0041c8983da41d3d551fc620fc17b60fd3e81803414971000b7899c837928286f39133100b6f13493b2b)
(br 192
(br 102
(k 8 11 0x391242c44c08ae822a9c4043789914ec54379e85e600b7898de1d057f0041ddba8c4c390043c452aa4ce806250a3161eaae287ee0f8fb8fe045107f8e217faa8f80825052644cecc401874f4030e8281f8b389547083eedcec4dff3424a2872d200cfc6c1eafe641fc0805148107dc048100d68c51fb4080625a4c41104805098dcc81b3d1d7f0f43d0f46e645d894965e3d4508d5a07d4bcc7f12d22a00a3d0f9073b67d4f30f40a492ff1f00a3ddb02662ef5a0ba394913a36f65)
(k 7 12 0x76b900b9eb9650760a1fc361fdbecced722603b5d3bb6edd66925cbdaae683f89b781decae44c2c1fee5ed578c18b281506dfedccb5e59ae59e3e178472e5f92e1d0b7fe31243e81988063b8995ab91d7fcd71))
(br 198
(br 96
(k 6 10 0x266b91826921543c5549911ec0d2c8fc0c723d84c3c076ba267b55499d172557b00c141d2a81dacaeae55ade26fe006d62b0500ade0b1331)
(k 8 14 0x4bce81858039700c14ad36ee475fc145bc4c460292834d6cb8140cc413092394f5010aa1e1c4fc0e44392647fd08918aa021e04f85b6933a074067a0187e3a0a1bd9437d8824aa023787c994f3b137f15ad211805142ac76eece2ff08b56fa3487e8ab1d805147d388fb72d29e7d638916715f11944f0fc58fd8e22787e2c45658115404453b1ff026de692283d3f07d6b43f07d6b5fce2cad712b554133be10776e206e6240f944954e23b0f40145b91f00a04e0402d2ca71addb312b))
(k 6 10 0x14053104c621beac314f30fcde3fea315bb075bb1503f6d0680858d26d31230ac00db8ac7fc0a82db43fc215d1a484d4b80afed60aa44fc690376e690d0fc16db3a1f5a4016d3103)))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x20200500000000000000000000000000000000, 0x59440a00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2.result
