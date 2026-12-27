import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The masks use all three pairs of opposite colors and the prescribed cells.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 138382 leaves before up to 9 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 204 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
def choices : Nat := 0x2201278839f3040e8942cf6853d5de2b0d8a40108834004e18108503c2f1c8c4402419b9df8e1168686eeb76899d2fe1ab91b6e578071f03f7938c823011124ba34743b0a82822b7df4dd1db65802a7734c58e26a8f5d43c23adc6c571712c86c9279559e8d6c334b2886bb7870ce60b1898426930c74cc68b71b4633d960a64e289e512321f2e17ac8203418ec45f940dad4592f1325c42959cc663a314d0d65a910ca7c3b935967d2d23d58be58a311c8b2fa5d565b2518984b0651c50c69439a9529859a694cb949290fca0551e8c26452ab4eabb291c13e7357a78d6b6489bcbc9b3b284cea3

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

private lemma addFixed {c : ℕ → Bool} {p : ℕ} {b : Bool} {xs : List (ℕ × Bool)}
    (hp : c p = b) (hs : prescribed c xs) : prescribed c ((p, b) :: xs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact hp
  · exact hs q h

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x40000000010000300000000000000000000000000000000, 0x1040041069001c01040001000000000000000000000000) :=
  (br 84
(br 177
(br 126
(br 160
(br 112
(k 8 12 0x2e9d8b21341118e23601fe1fa1b59024153f0f90f03fd128d031c435288ba1e3c6231c50471148d8711f8253e4591b2c51a150f90fcb00c51af468060f1103c540f2bd1a15e30544daf04ec40f748d09b820d1f707cd522a3481a0b78712b07e1e1f9d82a83821300f151a94482de197683e6209fc90c015971035718213751ec711304cf606e60b3c67b031c40626724d31d5235151f)
(br 102
(k 7 14 0x2a033d8060a05407767e07c90436122d8027205274b2bb0a57c248cbb028fc120d8421f8784af8380d9857e142938c06de9d18403da0a14a6ce36126d94245f4e8fb963e80ec49d3eb788f5f1f3f0d03f5f8f02382211c85c361cad8fc02ed07d7c0d34594d82ce313c8646520fe3d363e0f872525f0313)
(k 7 11 0x1c8248c219180c4c06c020923af4f03c1b2e8048c031311046dec60b6095f2317c345f1d66c4c7caf088011f889581b07af8f81f010d851572f81b1838260988ec42300c4cdc031185f03131117c1b0be0763364d87ebe32c6098759b07997c644d17c647dc0104c6dc458af89ade06821041261844fc0e235f00c9b7110c06be26019c5da06d047e095f4d1f0b)))
(br 140
(k 7 10 0x52b236148486a016ecec5f2c8d9764b96a24266c9a04f6a4208c77360494cb9361d86ca50c56267684f6a0486d64271d86ca425c8c2444de98c6e6c272b0d023960eebc5e60da7aa80a1b9119)
(br 100
(br 155
(k 6 10 0x3e1a5dcd9765a1d46c1e1f0ba725129a378c741687fa1f636e325c7c4c5f075b5078b6bf2e212e8265f433723)
(k 8 11 0x7e761c9a8c201ae8c2e20680c3913171d401a89d69d1a01cec4672320a0785c75710fc752fb88be2ebee0bd381e710145e3413064bdca39f04cc3c20cb881184cbdcbe5fe060fc0cc2130ca79c8d84d80cf67e1e1704c191197b80e611f77081f1187e83e4131b4f176132ff033904c13018c61a1e615a34eb36bd71011740faba9ec341c47d5d5c63203064c11fef8617517f8e21e7ae0388c3216be0047c3fd1b0191e2bdf05cbe218d80c2c4f929475c4c5d27c3c169f9d9121d168d9121d03bb27))
(br 90
(br 115
(k 7 12 0x22af2bc22560889861e307c47fa03dc035e5fe0f307c4b147e97fab8181386f8c0c3c7400888062700a8b18ed1fe8f884f11d07c41c3cc0ff0443ce9c0fa938140204a3f0ffc10197c3c3f1b0f791274ae2b0bfc9a69030983e23ff03ce9c690997c3de442ec9c021ee5e97f2cc702805a5545f0b41)
(br 155
(k 6 9 0xae09641f2caf839345a96a44070f8eb7a07d5d7b4b3121a01f5750d2cc485de3208ba436d30843750a87e08e96a5913)
(k 8 15 0xacd5b4028eb08bb0983cc0cc236098ae151a43cc0c1a021357c01174da0e4d1744129b68ee086d1187e3a3ea1c4f64d01df0a7913183802460bfc7fb624d0aa3476ec4d0b030742ff5d818ac2b01858980995a09f43e033041e6131fef801253884115b9805b40f8e083cc567e3ea0e6db8213095840ab983fa732501d703ea3abd0ff41e607761a4e1760636018085628856241c1f875436dc11c5c65ea3eec0c743c1b654727a388044438c748f23c101e646e30d0983a1336a94460088818281dc12f80e1d0316cb201158691e2b131517)))
(br 80
(k 8 13 0x6c2a3081405a088c040b1b712d4bb04d76ab36098967b0b69d961a562ed7c1c3d80f36d2b0d12baf82130ba57763a0943a4d11e08ba615f1845626164e2ca6c890702e9bcda08580e4f004863d95308e8482b5f2248c0aeb20f96d2b0ad2acb2be08e81b5f0fe6840f91f5218ae6c3c30e0815079e595cac07958395eb12bc88639b1057c0f32f9e8639b1c43ccbf961603c2623114882795415519)
(br 60
(k 8 13 0x3ab8d222b005ec341f5030f63ead7c102fb8d842821b125501c3b821209984034d8ac0fbe6084cc3aebb0ec22038a8b813b52241c2d20cd84af87b156ec0c5d984bb0989012be03559b0045d81ca85339b6bf8590047b2a7f6d2b0458474048fcdb822b2ec0c21c48ad7c1c3c2b87c0c564daa89131818ac1c0f9761f5570307d96f613804ac75c42b8182665ba8711f5572b18c5f3895838b603caec42b57910ecd21303cac2baf0021b511da781e2215a55046907b8574e07915519)
(br 50
(k 8 10 0x26c6109a061d625221a4e26c3e4b23aa443427b403158562a19e690303eab2563aae0040c3180ac8ac0900c04131b0b2acdb885618cc22b38cd858825d04c0f2b1d5066d545791191642ff031582661158347c03cbfcac04cfe4bfc0c2303cb49b0c80d074c1309f2c3360d1f551743f1b0489b2738898365b04918ba0b9c46c129a0acbcc2263208c858560307b8717d17f858260d1f915f)
(k 7 13 0xaf823a9b0040b2726c3a4d0684f68c21580c9c392880b89168d13427961580d22ae2454482aa32104064f8975c3f9c50423510b2712c8276be0e8b21b30cd8360fa82c9c2a8fa91255c90584f69a66496c223e26da6044826e1e64f31366e610ff0fb0826efa162a89e20abe8f83af8369842c9c61050741f0b1b71a9))))))))
(br 117
(br 151
(k 8 16 0x378280f52cef84ddf31cb20ade2a07c0e0a2976b5c4d2f93d4444d3d8f6be16134f6523d935bc2b07aafac82f883d77c1484292fad97801b69be0a1ec7d4074aeb8f64d2f85cfe08379f2100938590b2de9a5f1505382592f811c12cefa14c70557cc9ea0a9377cb26f90829b8010b01ff82598903d40f55f07b33106bb1f1cf80e5103d403060a3782caa549425e48988041ecc640e82c540f55094417558a82a620e1441db40b02d64449a4a40e0b05112620ba10620e1be623ef36104fec311f729ab3709)
(br 155
(k 8 13 0x20c0e329b0a42f9487852863683e5a65613f821fe0f916c310ff5f9b370be0e170745286010009a49d54be960a6ccbe0e320a82f79d8910cb6315f2b01d1244b28e6254887dc8543095763fa6f361a054b4150b0ac2a2f890c40f90505d6c0f50d070970b25d43121e0382c2f89210be0e0b216250cdd6409f72523d2e4b75427aa9066484f76aa6e016bcb5a4648c4de2418af85b18af879765f6d070340d6084f7c068fba7c9f925b074aa83bb1cc7a48dd87a695b5f4bb5)
(br 163
(k 7 11 0xe10192a111641a2a29172d42b01bd82a253686939762512c4c072cd984bd306828c8b27b099b43c31818c101c16063ea01bff08034b3180b03157b054030700cf651635912c6f14b186b88f60d038f60881e238b7e8d44147b396331)
(br 143
(k 6 12 0xb54781ea427f0ff8221ed051fc0307350b83bb515b2872112d4f63603a24f66a3b0f04236e21580c00e8cdc4fc78ac061a7bc102c06260ac0ff0fa9fc0cdc2b2240e061a7b7327)
(br 159
(k 7 13 0x3cc711c4843907ad8181a4f909363d8180339b55b5f11e9b5f0dcbe31ce8c47b0f03d1f5029edc2167083b881dd87fa05b84f61e7086fa7361886f37d305f84f6060dcde1e31b51312c0e055bc0fc217dbc0e17ea75543437a0d2cc76a32225da191be9d947b0dce6262fc28784d2fc2988e60517007192f506463461711376130f3959)
(k 8 12 0x50d980fc2b5270785220d8c2ade550594239070725fa9d02c2a3941b4a58287b130f42a9f0d07839d992cf72a31c139f39869ec549c08a7a91fbe47cf93e425903d4890bd8c9615c97323c4c6501c544b6fb98de4bd301cdeb2320a2e0c42e1a01d640ab781caa1a3201eb1e1a068b9462118946211887a8627212dbc5c0c23dd5761a2a81c3fc0ff0319050763d033d8188f43d1fd03395f006729f130f5b))))))
(br 171
(br 118
(k 8 14 0x1b70406305362b090124dc106807d7a645340cc43d4029340c030f00a92958684ce8ea2b0e3b507fe0966242ee09653425188242e1a17454448e4149a623a4e40a6d268b91a1e06de01382591701231591b369661d5be246d2b0d1c657468e9c64d891581a480f04cf83b71e09645c365d076ea1a5d839e363136240ca43ad5a6c0d2513d3e03cf8c0c028186c4a2ac62b0021be107a3e26f8d1d43407f92acc88c81217b09b41e0ab18129f02462863c89456cc5d03cc340f307dd6d42ff598926c065d26c3407cd862071a048c6d40dcd8bfd66441280c3c256d2b5f)
(br 122
(k 7 10 0x5aa6c141b008769f06d3ca4e4088d8ec6f649bf52a515171a46a528a82b05af8ba52765e5a92eb2350d8ed94129580d69b509717e93f5c956417c94826f3612076b2567b1646dbf02d7d24bb0243fc1f8d8257e6c691d86f3e1ba19123b4f130f)
(br 112
(k 8 13 0xa40336a48de2f70121b3e032f04f1b01a48ba03290520db7888b827a882b4801828067f8607f1a072a01a89880ff0680c14bd8c0b15d120b46835241201a241279c5da93b0bbcea9410b31034049371c7eba0c94aa95d06a08190ff23c021a4a048262e365db8c170097784058f04fa40dbc5407892d227ce8a6340b088122a1a6fc1e6158d6f3d13e1e0903c01c694ca81efe348765e29831a45e090d4b)
(br 115
(k 6 9 0x4891a1124455bc1617cac7093ecc26009740f5f2b3b5503bab12d99063a97caa83b51348a585f6f32da68d194622f5704a1eedf0606d3d3e03290526f39178065f310b63)
(k 8 12 0x52059586f3fb749ec0c0a85816897b08f3189597900307fc4a481e07c4ce91a52078318d2aafbccd8832f8985f553d08f293789a5818b7924315f8363072520f048069207e0d7e26d4294687a156f0a52c2f04acc3fd4da3cb22f81898179bafc8858169b234a4be3a46e8d310a4e4469481fe8d6f170c51abe30b846e9207129a0fa343d0bd8dbc4b17c8d652f43e036f638308d41371052cbb07dec3734ba8821b0fafb19483d690a52c5f329daa82a0fcec2a7293ccbe4937310a4b22b651bc5207dbc53ca2ca6c529e61b40d2459174ad7cbcb302a36e69f0de298f4d828b84a9b09890d)))))
(br 189
(br 163
(k 8 14 0x24e21d878c6079dd8832368780e06c48480ee20c8da1e25854246371b1cf0ba0385434242e3881c5d0bd40d3ce4191121a070901dc73c2d319863500c1f2a1f9c4daa60f8b3a2094c2a3181c2b9e38a8c3f03368787b5a819b4ba722e912150d0914c5dbc318183c2586974242e1068c2e1ed8c0c9503ae9c948150d0786424e18e72d41017d624d281a4f5c9153f0f65d01f25fa5da5648a8ba5ab09c504e5a40b0892c192d43c1c1f87864051846103069fa49d83fe0e8e416d238bf86f19389253c56a40f07273a51083f3986a0b18420f0731)
(br 155
(k 7 14 0xa8211d4883a240f2d092129823ea598907082c207caca682f0f92f85c439f298be2f4112cd9b807590c8073535c425e1f221cf85e01c754c5f84611b484140a8e862212983ae8621a4b42b4b2cc1f5f0701cfa0acbc7e24842443e0e5e15531853635112425e26c212f8931410322b213081915d7250d)
(br 151
(k 7 9 0x1811610442da9830441cec07694a60feaf8a8b8073914cf203152a4a61492c1615aa81ce4ec646388848a24fd0a1a6e2147e1a1917d4df428ff9c3c85d48e8a85f0fe8063221b311a39b33f0731)
(k 8 13 0x8903050320a1a8ec3e7c2106e623b0ec643c3934807ca2102fd9b1c40f9438818ca31ed210d18c0d0d25fa07ca1a52cc6072119053f0a61a1129bbe951cf483c5c07e5f4f8792504ec06934dcb3268fe24c4249d9cc424d83a074938f5936891c43e40c9d87fd183209bdb12621d5bd24347107464733e0fceb51a88626917c18dd52988bdcc9b39631a49f109ccbc720e1cc48182b08910e9e8690310843da65084731081a48291216489212f07356d))))
(br 198
(br 90
(br 159
(k 7 14 0x384349ab54089a4f9cc365e241302e310d26c48f8110589a449505844058d1d3d13c169604c2c1f84f841a591d150e4591d054ca028b8c4345a964e4658c2ca687444aca496a265a96434b42d022072207995c74e105c121a598907)
(br 161
(k 7 12 0x6c795aba09b08c25d18c642fc7574c2308fc136a0e98c66978c07e832ba6d064b207456945d3d417a9525941ef8b83a076d7307473288e58c39035351b12c2056941f1c89e8c0e91f4a2ad208839f8191e52938073545a783a1903c89c40707512077307634894d18e0c0c8401816295d4d006c25d1d02a620563cba4e71048681a4b0a8e639631941)
(k 8 13 0x188fc3204dec5cc20e83b7e190fc351eb087b1517130f00c372598c690f8ac780e5987ead41a32019ec1e81f087e9f0fbf1ec01d9868b807e117ed485124fc35849c0b9e8a3329123f8f00d2e7f730d272240e6ada134dc07e12445f2d0845fa189b51222d4490913c6108c407a13b4e22e3d1f1124297508f50434248907de8486104e42e8f13429e080db4749c0fa680fc4a4534dc0e6207e3c170d0c94a4351816a63f1d155d)))
(br 99
(br 160
(k 6 9 0x483aba1c8540d2b87cbe242094a44918d01a523e1092e820f0fc49b96601f730d173082b18ba0907)
(k 8 13 0x1e104e4a13f28938da3683cfcec05f680ee20382c644101a48280f1b85ea692d03938d27f1b81c1416b4812711f150fcbe0f249dd48348ea583e5a03e1bda0347d7e245d028ba05a92452c3a048783803afae9ec2cbc0352c0693968e81a2b00c0f9b37890bafe710b9d0299e84a18211e8483cd40f2e9d882049b83789e127c7e09b503dd2e4b0e8684d8f0bae9382d31d280d035743c47c27279c4847f0fb85a399f1fd462171410c37ea93b2248939289346383468182949228d3180a3b2d1e40d3b8965))
(br 45
(k 8 13 0x3a0773274527e5a8e2425a884fd7c0e81e172d03b981e7eb21480e6217acc0a9f210a4fd741c4842f731d0b25e249a2073a0eda031638317e26d4894d1760dafcd8a9294d2d2a45e13aa41e520e01524e2018ae5d59291d61032afdac196a924d0bb762085a36b220afcd848f2148f92c04dac481e1b06f84188aac858050486d64090dda836f65a26074a414abb190602974a52c0a8282aba162e8acc6910719)
(br 54
(br 160
(k 6 9 0xeae8ba83370141f1487416c21b6303b1a04da8c230a6acc611082936121b122e8ba093707)
(k 8 16 0x74b41604cda3f0ffb41f5f270486e1f12448b40e01c241e711f501eec71110b42c071b809430d8ecb524016245b2e418545a3e0b224eec6a4209b8f42107906c4092e8a882153b033bebb0c70689b10586e05a26c52415a407e0cb4284240b2203d7c925a0e0415f9b01ae8586e35c22be49b501c1f5f0ecf20707b97e3fda1b125e1c45d2b1d03a034d868090d2b1bc485d2b4480c09d72245776369123609490700613e10b9d0b49b3c8b10dbd896518c5a258b4771a0892d13c2448bb612d03da83a0fb18978d4b0ec3e0f97c489a5f070d05e2e17c781644dd8280a2f115d29))
(br 94
(k 6 9 0x765a1685a76056917c1d0f04866c43df683d426ae9ed7c05192f09a137f03ce81b2e8250cfe1e8b5840e5203832c60145cba091531)
(br 118
(k 6 10 0x1d816a40f50c81219df0d4ba09c9226ec225e2f99206f44440c09899d024325d03c37920d824ba3ea2b8b6ec052e82e711b112906e365d07c0f890931)
(k 8 15 0x3a5226ee4178c47e0c03d44c0289c3506e4046d44c9a0d1f29371623a830836252148623aae1881a523ec62745e3a58809a0d8dc8261d57294b07d2e3b09c0ad201a3e175f0483a1f6207a97cbd3a0983522ca5d84e1b02b180f0de4836092e90eeebd1a525a4d87ebf3083c1203cb5a43f5f984120fb103dc5a0183c61419dd889a831f2f09ac226df824c7b40ae4aec221db48561f01d8856033c811b52fc347cbc0f86ad4c57c0dcd81af2ca5a81b360681962571d9d09bc28d2c8138d89826d4204dc9c5e3b0189a5f1f0d2989)))))))
(br 99
(br 207
(br 160
(k 7 11 0x51f8e43dcd8747b2fda9961f0d2f005032083c741d014123f0d890011fbd8e8642c5403e266c44879043e79131042f888547c030fc4869b8df1ecfc713db9808031d0ff49e6ed3d8682b187e0784803630507)
(br 170
(k 7 11 0x6107e1e2a184b49606c481cd4599345dd29c9d85574211fdb4213c80c5c211c43eef2448740d8452f2806fe1d80ca4018882fb57414150fa3a0e8901e0e37df1120783d085f249bbb1654214c345c2573d712c0e37490ac860fa83ff840a1366d64208fb83fca9b5d0b09)
(k 8 13 0xda00ea67a123283c0ea983c24092503c710754c1e122e2a1f84a321701c133d8a87896072e8345d5a8ea1bda03cd81a4a1202c549648838f61486b1b88081d03e24540f3d8352c092d0fa123907839a8415d153be0ae482a030b09a061cbc88806522e0681c370398e6dc45a909744d9b81c7d46925e4883760e81c0112cd8584861413c8fee518c3ad2390b81a482d69448540d63650500a309c8dad29209404c2b3191840e1e128147e028a6ba72c5094222e9c80ea74a05cb4975252168c20d550acc20d89653b)))
(br 252
(br 160
(k 7 15 0x1a74ac8e82e078ef140f1d83f0541e703c779e17c4bf6df01a50dfa3638ff159e0bd287885ddf04eb83f921079d920b8247f4ae6162043f1f1120ee4918d0f22602505342cdcb313d40f1df3981da300dcd843d868745c1461b7c141d06b9808a3068282a8346809fb18e20e8281e7e0907)
(br 170
(k 8 14 0x8861290a60c0f1518fcf60f553b0cba51d07cb454015222d0d0cb78320d2900f32f8f868056f198300a3bb92d4b2ae1397479056f1d6318c76408ec2263290ec0fcb2b81a83d11d4b0540a07ac880a5d7f71b4125d7d18c3c8f897cba7d2d3a5c322de2e8ba560469543229670813221e01e213c204ac8deba0d1d071422f935fd3ee11b7a4f63d935749c0727d84ec0b9fc07a3791cca24d2127cec060a1f85cba2a01d36ba4dac83e4150f083e4137090b)
(br 140
(k 5 7 0x110c997056320c5406968519ca7d843f0d553b)
(br 100
(k 6 12 0x28d0606346e106049e97059681c1d01b460b41071213f87346820a14d2a7a025aa341a6a960ba3706a093b18170b4e4042ea8ce42e0a221f87ea60f0b8612d393b)
(k 8 12 0x92d01e220ca58320f3b5500a8b014db9e4e389b449051703a2b0a9287c2409368fc6d048573c3c1c2d15e7a048824e5a16002720f0b9e88808828b8190ea0873a500a8d449d8cd30140216961441711010c61d512704ea211050ae3a2b35070ba2e809c8a33f0a50d7301270041d3f0f35c865d09324098fab43c41d0f2443aa6488b413028ed28b8ab78636f174c606a58e81c83c44f496aa0a9684b1e8086e3d9e938092ea080c140185dc40f0bbf85a1337150b9d)))))
(br 234
(br 160
(k 7 12 0xd21f60641078e891279063f726e1e44c04a087d229a5481ea59104da95d41164f63a2a161a942222c9ec1a2a05fa4b27b174136a07b8d23b2f1658680f7b068f9789d9b00c1f6a018a534411cc7c34de2401006cc0ed189ea20ef87e8110d17044041430c2a1a0a3d83404fc1f81a824e0c9121f0d0503a0a7b0543405cd8c39828ba6e0f00a025de907)
(br 170
(k 8 13 0x389cc0a029661c828c87e8370f1656a3228c3ea4780eec9c8f508450c34fc748140c1a0346a41c95487e80e81a94a91f705a301c2fda8349c448182b9b085a47964062b0d04eed0d3d8e81a351d8141db40ea6c4dd0aa4447b4da48bf1f74880c2a710b0c63e4481912f3920a2e10b940a0ac340b07c97c4b448690b98b55f3691217ee4937764492f5c36840f103c7843fb38a6d64448fa868b848da509f832418dca4893187dbc0e0a0b89689a10937d2bae0e8134248854060a075bc531f7617c410fb7a692232275bc56611d0741c2c3b115d)
(br 140
(k 5 6 0x111a46f121e624545a8349c613685c158c2d20cc20d893b)
(br 100
(k 7 12 0x3f1747f1e7489607b525c35cc2e1c81b2a7a4e0d3c65a31a08414b3d03c4a71110116a0486a581a0e6a18c7c0898c7c4a2ea08fb92a318684d5d0b9b97b9c61f4f04b31d1a087dc40ea581c269b81e2408c6a0ca2c6060a18e0a5327078026101422ba721858e1105173b)
(br 80
(k 6 9 0x636f16807889e92c5aaa0ec120f9b0150d5d93818ae2489054765a3181a2ade3a17454561e872760182b087a63714a8092ecd84e1513370b)
(br 90
(k 7 15 0x4a1a4d89319ae1698e8ce6a216816961f9cd8d04952d4e4f451a88f40b4481c250c05968e2c61cd8d041d209e80d710b83c440416c683e2d890b42c0b4b05d41288bdd2203273885d8c0e00400879d1b88610f13c8b888289603e243a2b073503c728285186c79390c1e7e0c83f42b448740c270d0103424ba5281d05030754c1d0f1715)
(k 8 13 0x24b41b88aa8be1b87826243505c5d0b828a86d028b9c4010f110701c14f1cbd4c9518292a7a1042a026101db5cc9c028ed843b6d2e807490c9c404e401084142a3b172242a0ea584a1f07098b0e107c4938220a139680f730b8140296388141c0f74b81e094f086125d071500f02cb93d2c8913cb454731c45c0a0088838f8d483d251f87a7216a88513d010c607191840e9231b882841259c8924a038b4fcec89034b40e2a0485a562f8644b090d1545ac2028fc0515071f169)))))))
(br 160
(k 7 10 0x1222ea08ba3f1d0b1343a1f868153f1462a72a93b0f69a1d5a83e1a5f120bb222ea0858034d147be20b98827e1b126e51b7c0281a882f8e108a5050320b9b180271174e45d1ccc6020a090e7ba0f3f07)
(br 170
(br 94
(k 5 8 0xdbd27b2081fa3f3685cec17150ec5fcfa8c84060a082de3a105bc3b20afa687641195d)
(k 8 15 0x90d024a13f5d075b405048778e39298b8092185d4c4b29d2cf83507c86a1a427f0545dcc612e80edb46017096972e39ca733f2a50c073183a2d3b5300e7f73729a8ba03b68320b47be0390414212155307344ae963a038d237836318c0e039a67c2a5a016fc9f02b0946a15d1cd4213129f61420f1f03e06249603e841d16c0838051d16905a46539814065320b180e03e29122d6915c91756a2b01cc6a6158123a2d424ba0e420e8c65282038f63a1e0797c8916949d85244875bc0eec4112c0e3a3085cdac62d49))
(br 140
(k 5 5 0x3d1e40ac63c8f3122a07d544d06c48560d2d3b)
(br 100
(k 7 14 0x244a2e96a5de3184941e3181a88ba0d1a4dc5a2eb1a08821cc3494379f0961b2a1ba99e8093d430749663174b473318b50495288944b533d0112cc63193d3e0e8b4c61ea318f909121a5458c0c0930804946313e712131e5cfe63b489b4696035cc3938d1c0a08291a2d0396a0d4b3501ea63503f4940112d742e723485c01d193ce44ba9050962d053f3b)
(br 90
(k 7 14 0x128693624252d3180e16b481fa1c9c68c0f3f2f5204c6408c65f7aee6a2058b496035cd8d041d209e8c6091ea183a2482cb49639b18736341074827a0200e244f859691a249684937836302c89072580151b4b1a883a7a0b5a496248658c710c85a0828961b4120f89073501e1fa39414860f3f03c320e964f6050fd3a40a060c86809740d2e84886a50743c1d531715)
(k 8 14 0xe47e1c87b3e3f4102d557907a887e390979e3d51011920b04f686e4b3181dc463258c84a7901905241471024490125208025d79004123f0f15054c7252243a2d259c81616a49f9d8410b44841690096879271c49202050703b2e01904140296249740f090b45c54df0597c1e16a49dd485f07c481aaa0b81476351e8383f1d01c4b1d0901c3c077101caa323ea12d5406ba8242a5f07c48125a1e83e4801c9c7536127101c4b1d0fbb0da615f0b80e55191b43c077112c2a0a81dcc2e0e9e84eb84b1daa8da630e838126d2d491f1)))))))))
(br 90
(br 207
(br 118
(k 6 11 0x5d8790da48ad12b20541e6e20c404c3663ea35b4e92ea6805311c9c4710e7947e1fb76062e8c8310ddaaf83eae93a8eade605ecc7e091fd03cc1704c497df409250d)
(br 158
(k 7 13 0xac0dac856265a17402069a03f13c20bc784a56389668917030d244c60b1900c008184fa4192ec0c191c47e06130ffe10ba028ff14de63d0c5440e340de3af47a0d974dfabda9071012e818941e078de287b4a004ba061b515900a71030050401250d1d)
(k 8 14 0x3a02826d43c8960479690eade67d098f8680569059222b06c622622036310f70c40b2e1fb503dc3197024623e1a07fa1a520d81a6c49b8124f0242e0f8109eb22b1041f7a7904ca6240b83e040f4f0f888c92482805a45f0047dc059f0250c2cb4028e83a1300b480a0997ed4028b86888321d0b3d05f8906c02276a104a4561a13c3c53e0ff06c036a0d10574642ea68642d2c00ed46d072b21885e340c743fd769ec921a0a5a8623a191b00c920b8a2e21a190163)))
(br 234
(br 111
(k 8 15 0x3d168a22d690623e0096805173d110c41ee09a062527048e6632e094a14127049ba623e5e9e4b41e43de0418e282e3f04d0a947c7915ba4792089406c226c7b497c485600e269da6448d28252960885307f420522dcc849cd453129e43e3a8b41f5f6f31d4bc49144be97811b33107073410d2a50fd51884a152b99794a01d19cd44211440c03413f270fcc410b6984115d31c222498662e62e088c4fc1438a08fc2738a8844058c1d0c812012b1c63aa648827075ec484e05388fc740c090ac04941891ed27e18ae8d231014115)
(br 123
(k 6 10 0x76341d0b03c2e227a34802052185968060183cc40a05968b23480a3f6a0fbd97c480389488d2829615864067483f42e748140cba3a2a0c81c8185fa56a5d1d63)
(br 75
(k 6 11 0x962602610142b0eb08414b0a9660e0cb1808189a095f09a0619014f6262e098b2b51d6d02a0e07e2a0671958e96605195d)
(k 8 16 0x3518b0803b8f086371e95a9ec040c0c6d58412be1ec0a26190f602062e00d0613b50036a051d17dd205076d01fa69881807315f00a7f632ba007e13dad4040c095f04c1d09f08260a2e0e81c5fb56d09abe1904edab3035d8ff5f317c5a2eb1859808183912090c2179f81aec1f595d4d164010fd740c74032c8165a1d224976a260540fc2055a8c67909cc615415d194f91646d2f80c8931c1da8b22f96624b3308beba060e2d6ec6d38ac8c6070140e3d8d0a818e856590e8038925da898110150522960703a41e1105740a2a21427395d12452830563190fd))))
(br 118
(k 8 15 0xb2190711fac809b4315d031757c5f0b2b50103165b4bb1febe62f8646105462ba59814e202069f207512b25f0c87215075231a48a25f4be061fa02a31910f8180ff46818e87a81881c8806591d1b3a5da488b47d4253cba81f1446a5f6422443d43ea679064024b3fe719551a659a51279751d44abede609e943f1a909e41f93824947f41b47e565f911682a2f0245e176f5897d07431911b0d)
(br 142
(k 7 13 0x1646c023686c031386e0ed45d2d6fc0081ea1b058d031e431178540c2f18a086236b23a0425e1cde54473412701ea59df1cc5e41c95d82e920a0b8a90a053100aa20a905cc04410a9942e311b0d014360111a0a5da51740a010dc18021b5919)
(br 158
(k 6 10 0x1581b224040d341f2f42f0485c7e243465c88c80d2b04c2cb452ae8bb462e94aa30d3f01fe3fe106a34b2360181eb20d469e9d25d2c8351a0b531d)
(k 8 12 0x1225781aaf2b01474f4090253c490687604b41e49c0a319111a1a4d4100a014122ca2029463474f4028044d7e0d014031a5ad20829a1916474f45f0047dc139f2d0b0060a3107c2901a7ca681e4102806637e0965c3e4302f2e0a2087cc4341303efc1a06964140f20808526a5a0257f42c56e83abf6e858a3528183eabb2482c844a5a8743e041d024050fdb51742e05bf1bcc2641c786b497c48069482c069482c4c0d2baf1a41a0c8121a069e81a0682805a4a41682911344101df996290d894b))))))
(br 207
(br 54
(br 160
(k 6 10 0x5038d1d5a9061f4686b185f85cd8341f833703fc3a0497ed41d525da0a20849da7e1b125a806195d054ea5f0d07)
(br 94
(k 7 12 0x234b4088d814dc0ddc41476d20141b029ba48c23709074d3130f0059b37319ce09e28ab88155d19b104dd25d864063ea3880621899b87f8065f0cc6ce84d1df0ba4bb04ae9a68d052909b269b8489b1304c9a03615f8289a195d2f)
(br 105
(k 7 10 0x1b4acc27f26c31b88185ba60a4481f8401014021b83082aa630be25840182bf8dabb2f83da8356d0fc4276b08fe9b768b8283f69388085a07109124b410ac320125090d086121526c89030526c06071b37)
(br 182
(k 7 11 0x194c303c5f032a4485f061945e1a179960cbf432c1bf80a1b1ecad282d44c580a2e22604898b2fa106139291b436ca0358c6e557103601632a8c85a891b87e282d1ff0b46e3e0c97e017f106aa0fbc4b08322d8b3ba9)
(k 8 15 0xea6c3e48303e26fc3181dc40c710540e12c4848680e320483ce23883432c73f8dda406af8647c45f068aa325e01864be46a0cbe4d0d2903e4419c66c712bbf2fd7c02df8e2020607fad5a6262e8c8433f3680a2e5d0c9363d105a42436c406f36121f244a0efc2938818e22e85c243407191f5df0562080e3736120ed540e322ab885a896501c38a5a081ac606c48bab52d29bb02a2e0657c37130f0d42aa12d49b12869e85c2573090321e2f50b94a151ab980e891dd09785a6344b280e03f48dc010d71d7)))))
(br 160
(k 7 10 0xc8f63a0981a528326c2cdc1906872190b034330610404363ac61ee6c3a0484cbf6a1facc9d25cf7da0a208486c4871012e8241b6887c388d824df740fd9d487e09388fe81a1b018e8125f0f07)
(br 94
(k 6 10 0xb27b1b0ec02008740a9b89d883a1b89ce8783a4d091857e0f2f83a4d092f0862189968742e8d80a2e2e97825340e520249bb35d19)
(br 182
(k 7 10 0x28c6c529dae8360d8060a522e369841dc4df97c1c93574a4bc149b80a1480b192c9b55014da010d83b88c26d1133636ca16a242d06cde6c6d00838b5550dcb43789130f052d14b06c023d8d0f5a20e1a81a021b0734aa1006a4ecb35d5519)
(br 83
(k 6 8 0x13636029794861050b512da18e6c6d944302804074d8db883ea595a8710f52b090e23fb47a5802c60ad66413b55004761b0719)
(k 8 13 0x5b1a150a43202805c58c293283c0d0989064e2029483a0f2f0700e1e0901dc40500b480daf83a247c40357c060e899d12c5a072fcba09892f12c0e63448b4631f2902459016fc0336078244b711d025342c8d8ec2a079c4044c10b29c415028b856121a20d2c20a581a76aa00b18cd886d0f503fcf64d38ac8e2020a4b5137e038342455004360f07191f5df0dc5a168045ed2150529e410046a2f1d4b0a4ca0e97b1841128486e1e651744a033c86e1e5f121cc54092f07c9))))))
(br 160
(k 7 10 0xd15c1528c68eb18914d0758c4d104643f0097474542c9b0e8f69a09824bf6a07c54398fd04dc6fa1574125e1b1203645120db18060d8247f420082436e7ba48a26a41e06d64060d1d07)
(br 94
(k 6 10 0x1341d0b44c2cafe6c3d1d85476c43c168d85a762684c2d3b690363b9b0c22e9b62be588c826bf1357fda038415d4d5f006415d2c8c978132d1ec263a190064e051d86e369a0729)
(br 83
(k 7 12 0xe9b0072b0f50905a260ed540e899b1122d1f11d0f136aa1d03b88c6071a40e48a58431f13b5519136075f3893607224743c072a8c978aa2d164561dcdc4b283a631685a6353024055d00f180e890f0641a028d67c4b44f089663714103a9663038d8724f10ca7e394f227843f433b29)
(br 204
(k 7 12 0x16a243a0398c071518c2b638a02e5a2b520b6a47a1682d0d8903432aa821e8085a89050090d89038ab484a258d8244b0658c144b3507c3a7a5201a2b12636505ad2152583ac61281a5f410196a1f120754cb50f072f)
(br 61
(k 8 13 0x1d4ac0d0740e0050624241d269121a5fda1ec75361e2a81517b192c7403077113404c486b28120ea240c0726ac8f64d38df80104ba869487107fb1906964883841754887766aa323d8121f21c4749a1483ac8020641874712694df88965149c4890384868716303966aa33be1581a0720c0e20c48483a0680e2403072fed0f63a9b0f01517b192c74aa0183b880e59aa8c8c606c4b281d4b0741c5a718140171632fc120d89294fb)
(k 8 13 0x448760e0ac1c0baf83c13123e20ea2405076901e1d0703fda0b9cd7e24bc2ba581cd10f8dd8c4d8929029b9469b832068660c0d0c9481500b88eb181306948560d018ea5841690276a3aa0c56320d3b056320d4b5501e209e6e5a4010db180f4f3b0ac54b41f9d9e406208ecbc122c9e406be2089406099d9480d3b3cb286e9b0e87c4804ed4320d3b550021569075060d3b2d20c1a1d0a50632c608232aa0641a566329034563a960bfdfc9b37418ac2f2f8a4ca090d89dfb1))))))))))))))
(br 171
(br 137
(br 118
(k 8 12 0x2c848124d9887a856de0177f93b07ab8c170491ac948173b3bd84da92042560918ce80ff3e978a9caa1295b787625490437523128d14d3b290d0231526cfeab3b171642109556561a3f8423b855d2f01a8d61159382ae9c1eaba460ba2babdd07f546438509b569e761208d6455aedba343b29c560f51f0d315f0c42f32726de408a85370a179939ba110e5529f5676034bf5617a7c9c8449d382f5f48cd8be528313e5f0d55230abde0ff04e3fad727c84343b5f2519)
(br 122
(k 7 10 0x81a564e07416de1596536be3182c76925e157367612158123b59650bef22c9188428f9d4a5e50a9674ca0aa7c8752762e30876b260846b2de61185e4f90ce42e7609ef0257c2314a72172155643a93b5d29)
(br 134
(k 6 10 0x11a0c230b02e0d1ffbd247477974740b9bfbcba9a20894173b0d2913dae0523f20ba32709f0d272109c8327d59d80d5541918522aa0f849f012519)
(br 158
(k 7 13 0x52978c4318d0c55c746583164192e8ac529ff1c5dab1642713a34120c8c279a928eb78c106b79240d11ac8428bd9676411fc943e1a5624cd85949798909a135f185242b190c22b490829a235f0ac64bc0671cac2724bf89219619d1bea31d3ac1d0997a83273b0c7614ec5d2f91819eb285920f50cae956be0997c334682620c89409236f0b)
(k 8 13 0x9446790ac42799f4882b0d0a48c6f1db713411ac8622f2b5f13dc29216fde5d4d13634be0c6345d07fbd3434a408fbc1a525932cad94194ac83290d01a861c9946a83e115752559ca78caa9d852794d82e9d9485c512716e7b3928978daa31b63451210bd2a76623a02bee44ca7bded6e5d33472172fac91892650bc4e2b2cb7846469d904832f8f94868836f0590641e6852729e05a0e7c25911963)))))
(br 152
(br 100
(br 134
(k 6 9 0x4a750eb0a0092d484d2ff081a26ae8265f19b70867c9c2165ed41d5d0ea9e32121d4be321e2547472f797534d304c4f756f1939)
(br 142
(k 7 11 0x2f956725b84f1a0bddc22be2d08ce7016945ee0155db9a23f558378e9e7298f4a68a7819cafc8721c9ccc427178c455f3a94e6dc2746862be18fcbce18d29c8187331006c201394f1f3)
(k 8 14 0x134be0f006e67755f489f04c69569518af9c29a0192422ab679c808c2746ab1faf83272bf217c819e73935553b1342254819392f9daa89a190b001c29dec707e92d48c82b1900c743e34f40bb56760bb70ec971085cf830d59d85f0f8d4f2d03f128d0593c4f1e89ed5b946855869dc7c72b9cbc485d70842e509e8c0d34032e9182703770be735c079fb8c68c04eeb665cb946a7ca80ffd189a77210165e240d8d156e101a692e5d23175dc2c0b468ef0b5c91834f6a4731dea4ab03c92c773006e67702c589b5584e1b3e24399882404afdc81217b2015cc1e11a6d564f09d5ad37)))
(br 90
(br 115
(k 6 9 0xf11058097538cea720ad557c12a7dd4555f0f3310a25138e84a0b611509576e30987fa01752f8a7a52c804e58c2baf4a75f552dcbe010b4b)
(k 8 13 0x2b058058cc2a565a261ec0f130b01e26b23d9584e0ccc64ee61509c734f87af831011b5fc0b0f390323073630a818098dc7c4cc2a3f8058cac6319854c4890a8f2c65e090d010b46162a620542cbd84058cc2a6207e24a30b2f0547f02e8cdc9c0d3403c231a7a1cc4e2f750076e004ff761359390c6358c1c8187215ba9351a4e0905775c10187998c68d03ccc165a469642ed280b61a12f0ac4284e8cfe064e18e0a39428fd8485059523e613a331151d))
(br 160
(k 7 10 0x1b206c685e15076b2ae8d6300c034ef48061e6604cdb6e91018062466c3dc151d9d15c6e9232ed46d10ad446b20572c3a868f9584d1f035f8926cee19268379b5f17cc611934dedc269bc88328d1dc32e611864e4494d1cc273fbb83e7483ec4cd56be060c8ee020e9dfa43da8c740519274925f4d61150b)
(br 170
(k 7 12 0x7d79682766eddc203019cd42f3a84d4f276aa0980c794f30ec1ee1d9d14e560dc3dc0c0f708f2d64370eb6a3a95868faf8a9739d83dc6e93120b4121ea00c1efe0184cee5693308a956919dcde742b135846e92124b49328d5a6e461b942ab614d00c56eebe190b)
(br 80
(k 8 14 0x191376372241d0b611843d6d2b0060b46f4e57121c27736030ecad540185a3d2b034631e95e787b535e16ca8e84f108e2c5feaf7f05a774f1578da133bc595a4c2d951161de2c7ff249b01d49b85938573346897220f5842c3b25aa8c80ed0bbed444f78de6c1bcd874370b5d12c64059b8f4ac2452aa4a94a93ccc034b1d04c032309e662f9d8caa81e6b70dc56199b08c3b1e8caf858062b0e82c11959dc483b278e93eb70b2d0f)
(br 200
(k 8 12 0x89b506e3d0d099587f330a8f43d519b818aa379b0ad36226d4561bcdaf8482b550ec6f1215805365a1e92c4d9fc2cdc2b4d96bfd8062787f4c20100c1b5f7f12c5f23b16f29c81dcd8fe84d8a486d1d1b66c6d1326c26030f51cd1a2d4926c371306e1646be0660b46afcd96a2d491b4063a1692c0b3713b10339b00c8c3b135506f361b91c48663a1d8cd125a3e21e15ccc3334c7e1d53cbfd2d54330ccbb06847a696aa28d2a96610bb119)
(k 7 10 0x712550aa2d39492d5362b0902ff4b551911256034d912371543b893949075121219896aa320643a960be32aa1d33169ce37890f00d362257c242d2a8b2e11bc4a484b55190664b5504cbe37890fb1cf)))))))
(br 142
(br 160
(br 166
(k 6 10 0xb6d1ba8530c18d707f6157cc830ee3b6ca826c702c8941d0b1614540723e7cea52939d4a638e47ce24392f859420bd71e94a355e2c1978be29284745f0a8594217d289f2ac3833f)
(br 187
(k 7 9 0x2f9c3112ca00d5c291f83d9365866280365c937852241906956065f25f18e85b72d43274acc88525703832f0638194805dc5700746d23d88d6403890535dca6ca96adb483007ce5f55f98551)
(br 159
(k 6 10 0x1cc3fbbb282375eb8befeda419cd1a01b28772f932877594d80e0c5181b99bc282f5d91dc46196500c46071ce6cdce417ac7a6c724df2942fe4d8652217d41bca064f853f)
(k 8 15 0x680e29b701c54070cc88529e2180bcaab355420fe49c8288ebea783f4305c1f364f29c89e3f639b2c3c905eb06457314dc51afab4c1815c707f6ac27a35f913dcaa3c98512a86ab04f1c04f943faa3c755b9886ab6d0071cda4ac264e7e1ccade563a8c3cc17cb947cd07d61389828298303e3fa14f28c227a35f985dd1d29ea2b07ec90508fc31f3649cf583e274a061dcbe0339428270b869dc321c8641ea060a3681402028e41fd51c28187228b0c2f5d905430153c3243414577c00eac03c76d1b35a6fa18ca0c80e0e8c177455b684fa3366ac145f3b80a066d39a523))))
(br 140
(k 7 10 0x6846132d4f22b0ff40c521a4e14846861115a9f23064946f44bc97c984181da889791302e431306f123d9482ff1f83032308c6f44bc891079b7a24270799ee340c342b94a0c64143cb781aa556c88771215c7b1f59118b21a19831d685950bcd4a1dc7c7fa5c911291b)
(br 170
(br 158
(k 7 11 0x6398e4662bc99e0ee0f1c41efa7dd08a3856e9427f2531c8c2f8671d4677ce1ca7c2fd09cebe517ae687317aaf9bdfcfc09b7bae8c02b78735f248060d6f4f51360306af924de192f5c7a51a4467935c9211b780bd63d80e0d6f2f5a5c9)
(br 166
(k 6 8 0x148642485a2442f38069fa529391ce5200f9e257ce727e94b4c500f9c03a12dc069fa583)
(k 8 14 0x52112b58e56a8e7c8c6f792b49402e4621890d046b2b5132b4177303b6e324bc41ea1e706519a4ddad3358e75d1d2a8992a53903137221c81a4823c90b80323a35282da317d94451c505f346c7a521290720601aba6c253c946464190db8c828423da0c525ee0e8644a7917d41fa46069ec265f21b723c8fad1cd4baea323c867c190649439a16854af20660cbe432234a8c63b7946a204f34a56904e8cbe452d09c8c7a151b997a883a185294be2ada46f0642064e028947273285ca20c85bbb273ab083b70f6a2830305399cea59fa327cf214adce79f231cc953903c901)))
(br 100
(k 7 14 0x949ce7034064e06a0d2a2e0a094172309e49690d527efa950ce4c717030505c11a19c8089f2f92886460fc0a5ea2317e14c71b898193a8800918940dd3f246c05a5390b8883152ce654a5113b)
(br 115
(k 7 11 0x574880d15070ad220147f361646c1d880e028d30b15b1cf0cd28d3c1402935115d622ad202872020e42cec0b038ace83f2978c260113d222b8721e6060184edc154425094040e40c3cc39b705112ac7227073c65f2141426061641a0a462f84c6c06dd4bf1a5925156f)
(k 8 15 0x6c13068a363a8818510323050f6131b04cf6462a12203111b1d8f67f11984731ece46c557c0aa8d37620ae782a0381b483981828fc4a1583a13250561af20067c86460b9cc0a2edc63a5ea719580a462ada5470a518044c0d441d068264a2143452f184c7452f183818f60d23156f03b0197981d6f03d28ace9387f11008e62a1e44203e91e407ca0a14a060a3c80c04b101359b1cf296742d03b78cf7f13f254210cfedf4a22360f88979e9d3b3901c25019e6c41e407622b9e1bce84a109470a06de4e0180413d45e428dbd440c141ca154a06251d60a8579156949))))))
(br 182
(br 140
(k 6 10 0x290a47d1a07c6c6d1484c567a156f036460d89a44cc1a8f8ecb4293c87e41ee0d8bc2b15cb06636199a8c22a3e03e7c7f85085cb9a5f54aa942da93b89)
(br 145
(k 8 12 0x26c6cde00dfd2a4f4b304060e1c9ec6d8d3d0064b1d8065e3a7583cc2f36bacd86d7516e6abe0f122dd7c3a07f9657e10c6d7cdb362f9b524b41906d07c9558085f2d0db6e36c6839a96e1557dc62766db634b27b3d2b3bc360dc76aa2f033d84b2a8892a9a818aa3672064d4431084243a71c8dcfaf93e1b9ec0c3dbfaaeddb48c2f95e4f893b07f73bb2d64cde9602ec53a2c948b2de7a0f82c4fdd96e592b3b2253cb45e88486791b274de293d3713)
(br 115
(k 6 8 0xa72c2b072a812d2b7806253302d1a7a0978c9b12af95b089e12caa0c25008984a390089e8305234b)
(br 170
(k 7 14 0x424880c14890109bde2b2e803ba00794565d2312812d4b258a02f220c9a0209a0f8a6a420e439350281806be202908024b423080b8909eef20e0a93a56f0bb1213118940509ac36c9fb9a90956932e9d806e1a5292144481a845d02fd89c5e5509d8da426a224ec462b935f)
(k 8 13 0x14020f3891b4ac1e81d28024a04c89bd7f1fcbf489a10741d2f916a18d86ef2368b46136c49062636959d8ba02806242623006024a0744613b708c26064f0466e09a5a18d80f4a3092ceca4309c9360a308f22105e51120e3715f481589168ac26fe1e8da76749fd36361e4b42b01aa8b20315c48da4b071f11e4038906c4c6d230ec7a576205954074d9680e03891b48c151e95ceaf80a3fb3d802fee91740e1e9580e94071687426360adec0382f49087a1682bc80e02b691b784606cdc7d4a3b2917)))))
(br 187
(br 122
(k 7 11 0x6929398e272486e832932828ca7613e16520702636098087994d2a234869130f07c7642b24c99f69653500f5a6a9a8778e2b764d96a80b461de3f3aa53c4429398e6a0581c16dc070580e0b0101c164463d2ab40201eb49cd5359f2f)
(br 102
(k 8 14 0x194c41402b79941e02607d20f315100d2b14b29a80a0781e2969350526f1707a8a58271883cd40b83dbc52a20e2149cbe0f014a4078da89c6133684d119481c140688ca40e3281c2989b861189a80fe56da61c5739ab29d8be591dc5eef63f9ec4e8f014ad272f70d00a1a55b684d3a035342652069dd946d0f00edabf6e1e5a41607912b4526501b5a4e011941e6b3e1d25209c356ee96f24a680a2924a88d23b0fb28ba275f032f)
(br 112
(k 7 10 0xa2d51442cd93483c24b4b6c680a6d0620a139a97c86a9a18a89986c988284e0f351a5441c079060d2725064924b948284969134a4d40f214ba5729514b01aea51419347f0681c5d834b2f)
(k 8 12 0x650033697da5540536859e85d4d006aad24185f1f29b9052a24d07d22be166e12814a203d7c0365550946e65288a2251baf948be6528c899817afc281f3e250280b81afb68384e0f145063217993d22be9609a3e6909e1f29b937019069eb48ca76aa0147b2ca89e9c2512683e915f370b0ca1ba89495c4d329389f128f93d221b36af998920f20c64516f3bc51dd03d3c9309cd26a139297994816912f4b13))))
(br 192
(br 117
(k 8 15 0xda06d444b056f2e562448da0e3e20392c011503426134cc0e151a4dc0dffdbc4b1bce9389b552c42c2b5f074162b9d18203fc7c16d3132cc7912152b6f0901c0b0ed563c950681c0b6f4b1904b1aafcf87a7b4e86a3b9507a3b5f4b3912c3d371327c00af9a89126ada0e8265f0b284563989090f0a226e33bcba0d751a626592d024727a28f085f0909879482b1b8b5a40a4240b2e10ca4d4cc378911e2b891565)
(br 112
(k 8 13 0xf45a1ea79878ae2d490266d12c266d4f30f18426173680d2432d232c25078ed5d2c07b48ecb40f071f1025018a84a034b0966da94a9da48643b254cc961f622581c4b4681e0e7a5895c6d1289e135216ca9d80327048129e07159d0a35e8d03ec43334968511b027260d0fb6ea581b079a838968d1446c510f3d17d44b09128d415d352e54eca405a35a41440c1f5e0b469e8391351a4e061a9283ccc079a838ba8f23c920fc8fdf52f1934264e062142632091b0c2bf23525156f)
(k 8 16 0xf2aad22885809d55e5a4978900cee4d3c859b8190141345fe1eed3dd5293b78016ed89481897290c9299827049282e1910dde19291b07a5803890324a0c8da74196f0b1502425a94a93a2a064e4790caf8be191f14eaa812394a8d42b120cc240ad7c5fb17e9c934244b52086724d4b95096724d35293b006b78f81d36010020e0085a491e9b093280709fbad26a04cb949289b090b9940b25e240e52361a4144e003529203b7994a369517906a9517cfcdb361f824da924482c4c3c124d5a4153c82a173a05d7c1e091e526a4279a4120f35293b2d)))
(br 197
(br 117
(k 8 12 0x7ad1c782974be4492cda1580c6d5d6f00c56432e942773a4e1dc066e2e9131e5e3b80c3672520a4cc1514c49b421946060a3bae9b4366e622a8520dc0d547c339125cd23b2d23c6d2b28cfe691d818cd137197cee2b06ce56625941bc4344f8b7883cd7c3d1fdb501e61fd133b852b31e47d185a3b4893c2aba12eec372c9fd8cb263b9663d0c24489986a5117838130b2ac799413d7c1a1201828b29d1b4b19)
(br 122
(k 7 12 0xc24e09024612fa10c24e09d7055fc6113cd447bb8345f61e302b52a11a8fb488629049946c26c135250b49425ebe026a44fa19d1b51e9217b9c5d2ad86a4a447f3aa594ec0d0989b6d30af80ab0af97836923480da93b6579)
(k 8 14 0x2f188389a8d03d4c45219330152c05369e82687f9645e5190c9dbc3201c596f4d49150663d191bc0e3d1464350b78a938976f0380f5b1333117ee806138c8240e138252c0918464f43083a24bc611781a92308c81a122a4a728f686219484f51198162ca8dbc54a91ca34f464071e80d194da3c54246d0a20666623607b0b46b08abc862cf278520a4270c311512cbf9c73b4986622fa10da6209c7296522597ca8432e9492506259b67cc092f930c126d24dce0bd4fdc3f32a55e1a59c93a0d80c1a921915a93b)))
(br 202
(k 8 11 0x1cd494361a9d802050ece5218dc6ce52409cd80d2fcd928ee1b1dc7848f69b07e12b20ec74937e07e36099b025257c1aeaae45914c491ea13b130f07b1e199126e620e77c2619876ab1e1c8720201955060a96321d8545a890aa8909b78a4cc2fcd8ba0e2f958563bc7866890389bba86526e2f80e868f155065f17ce4652c240d57e7c0ec0d5403953d8351daa8772a4b5f390e66a44a885a4b391306c1be084cb21fe19a242619ca832594b5f090f23)
(k 7 14 0x8629095290500ede478bdcd56ca194a891e2a2e02937979b478483eca0e4861210c246e522247e43e1ab4a5d948c050040a5e5f0040a921a41595e4369792eca5081607d709009293a05ce9a12f5f2a46d2f70a95286922187ec2521e47906ca6df9d4aa9653b03f1784acafc9b24b683f1b04936493b26c0e6abe2dc245bc9804bc69352dc869f3b130f)))))))))
(br 159
(br 117
(br 160
(k 7 11 0x254721aabe146d110865185112a21e14b966f110f8bee7700ce62594cc08af80d116d0702e439505c86a64285c86225b9656a7b3963026166310a5c10848124eac9c812034f652261c93566150c1668ce41cc4a78263b8e5661443224160785215137)
(br 140
(k 7 12 0x36e46e5c968f627ac84f43109bc48d785176a242218e4034d866ed3ccc6f214434f89150f706896308903227bc4c325904fa913e544c89590c8fc89e211f5015c720e142d279cf384f39a52149f2bae12a9f1ca7aa9520e53e5626ecec10ca4dc3e02121d28d72c21898f949980d7904ca4b2de4d8be132c949681f0307d56e0d290ede47b3b826e339598911)
(br 100
(k 7 10 0x3528998723b890b45916424ce3c3b02276073517cf616aca25443c051049c2e16e26190512e6f137197d642197d65ece58c091c802d49ccc72e4e02824722789b0a393d08a18866b938240f97780c7f21ac9c928072d0e2391f54f07d624449085886218ee421e39115137)
(br 80
(k 7 12 0x39121e0fc8efbb0985896070a979884c64e06942120b2f61e22860190c025ab5c024e0912cc6324a0387faef4d80eec2a9c8c85ea44d099a19110f087760b093b0242a0652c03631117)
(br 90
(k 8 12 0x2106e061e6072a20606a1dd84c3c8184c1a020142ca59ca1896a2014ea5fa792c928c826594b83d88cf82b0a2f964267b3943022372c818be5989165ec05c4816b226a21e064b20a079120b21510b2328f2517c1a595d8261686121fc140909afb80e6f9cc56847f219c82a0225c146a420e54415618e542870a0c80401039891b81dd84dfd04251c904373d8ab193807259798e609029087b2c8ab181a19098265f591117)
(br 60
(k 7 11 0xc420f309aec03ac8baf9124d9644daaa240f92bb5f090034b1d2a8bb03077107404af80c1c33038dc76110ec2352aa03b59933fd7926bb4f038595137890f0be0e1049e97331d83c2ff4b5519)
(k 8 14 0x98220bed0b3763465459931ecb376d310cdc2c430b88af9760e9e444d11ecf47d3304cdc2dc405a246e2604f68062126c062601a6eec1dac8065544dd86e261e0692ab22e0de6d6a59095f0ccaa0480601bb1ec4c2dc44d97c261625aa8c91204f684f0fedd8842609aec9c59171641612be24c595bca858c808c89987b15198266e16e38a34c6e2604f689e2104d0c7609806efbb27096b22e4dad4b212be17c26160142276335519a9b1)))))))
(br 142
(br 160
(k 7 10 0x5f96a26722989e7f6194ce433113b04c4f5951be5be2227a844d5077ad4db406b68440d3b9bc289d5f3d9dc1d5ab6866267286088238e1ecdc22e6749ece45c42869ec852849c036e26dda177b931ec0208b0ca677d647a6c4f510bd85f2700db8029e0849c9b03c282e013903333f)
(br 140
(k 6 10 0x5d834570fc19d6d5893783bc99bdec9b331fc293fbd8b93619251101f29449989b8941a05ba51a6f17aceb5793c7706c483f074a05a72950870a3d9ca9948ae1f83e73b)
(br 175
(k 7 10 0xa8c80d1f2caf80691027ce2b9e24912075f1f117cf63f81f5526339d1d72a0329eaeb95391f86e00d07d72b2e0f84a8612818894883731c894c33f0321341f5ca83a0d0984a134304d43223d8a162f584c940c44c50640e0986e48070c834145913e7156f)
(k 8 16 0x452e3f0cd6a4a0f8a743b4eea8264a80ea3168a87ba5114316a1e6012c84c95bc37cb89b4e85a0cec4a32074c5112504fc56ad2a183f5c90965fa20ac8ee6fce0643f9fbb9d8a0bd72b2e05a660de3caa3e762a945716c09029e0b2a53089d949c815e70ff54662df9c679e198f886e076a8ce74411b94a0265fe0a37e7b71075466522487e1a1302619051fe18010d09864130c9281a137f4100c32076dda6267b1cd0a50b254ad53f0d156f27))))
(br 122
(br 140
(k 7 12 0x210fc8a321c288f21949649f4890e6fac59134a492430212634bd2dc3ea522cbcc4852669e26dae21810f829894f350277a06bc8f227de90e6cbd408fe423b8b27b13432911021f587e9eab3673bc827cda7c8cc5544dbde89e5bde82224844ff0bde2147fcea92102666eb43293b)
(br 100
(k 8 14 0x51eb026aa2fc27d68551b70ee7c198eef4511df7a789feb0ef132c99a7cb81860547ac13330267b61114304b2e51218a24361164671e121cc7e4247906433e1eeecbe13b72150c9c6fcb8ba8f5124cbcc47a890842112f707225184265951eb108450c5c131522f327a14ec247e44826857f2240e3b3f35066098581c84134681c93892eccd3c02c867cef47a7859d54385510f613ef0eef47f429090a1343110f)
(k 8 13 0x1361b41eb36130f2f43e098c23710e4e6c2d7c3702f552405cd86d1ecaa1eb3675b556e931ec3d44c3cb50ce6ca32c867361247964119b1706e0fb154cd27361bb4d6e93130f5f34ca9d549b1136aa1b66c0ebbbd8761144898784dbd24c67360bbbc1e0ebe491f13bd4e13c774f36593c8923a0245f0feb6aa4c1c1d848664e10e6c261e6aa485ce802b51e52e75a150d64368b27e920a8443da885898780f728854485431640e4a8f0901c0b41174870a00ae72e17ca0cfc849c2ca49ec333d9644c0b0397987e0581d4484bd0e9e4160711176f)))
(br 152
(br 178
(k 6 10 0xba91529652310541c8eb6e52960be722489cf064e202dc416a40dc137f39235c52ca463d6448c437073ce3f9c6a52ca7548939ce219156f)
(k 8 12 0x26723899802210980994a5f38150d0e84dbc24a7a8a6392f518e392f50a43d1d4f5bb01484149b89ea8bb2f517c3cc77269093a6f13332720429d5064de1c948040b4e9aab72902dbc9d2ce111ebeed0c8584e199d0031d270164e32de47989980ca3c9dbc54fc1d126245f0caa8aa8917c32679e1343216758a8e2194b1c43267521c42cf2191c404cd9bf5a4c590266c5519339d3ac7f1c7acd338836dd269673ab4dca40182ac28f4d006661240c2659151d0042580938243401aea520b4b02c541333196f25))
(br 112
(br 182
(k 8 11 0x4b2240e1e13a298d3d0a4e207db8381e7107d8e229b74beb09dd14b0a43e0e548f62e7baa0531a7a071ec10805ec1ae20e72d625297261281ea20b9c4722e9641a5ee512685381879c6838710bea81300c27d6e3d20f156f0f73a3d988713d97b8dd1fb4eba81f1a52136f6910a33616e21841f2217b0187872711c5841e5362086f63e262d88437b0f188ea523e148511fe28fe6a065b82e710f3136f33)
(br 187
(k 8 11 0x6aa4ea44594c8b510b144db1a7a0ba5c716d02f997a9050c552533f2747113b78a65231350a4e2079c6c4191bc52e20fbb0a4de16389d30a62a2660b9b40a214da717f350c4fc71214b77129214e262a20e20fb49728b8924079c54451cf034d58349d4d88978b0672f52249c5447c4171d8fe6b3a0ba5c548b85f5a93b20e5c14973f07fc58d269ccd4389980f3719351294b)
(br 197
(k 8 13 0xa5fc0f8aa4d54994a196eeba3510a4de21988bb4310dbcb70190cc5441c58f384a03ce38aa94328f593baa11f8a273f1fc94e1298350c43516f150f68d0c9280ab7f09ed0c0f0c8865246b7a89e8321f948c47f18f5852148275c290b18db8623f8fea7540f0c886132676024da6fb5c550c7109e7a324a5492aa19d1627275293b2747f6f1fca4d4190679414d88526f0b43162e26f10ca4596f82c668d44431a8fc01d88070357513133)
(k 7 11 0x3d05ddbab948e27fb14b0a41c0703f0f3bb058b292069644c55bc25624ec710fc265d04d640ade2a07adcfebb2ddc52c079c4dade26a34a41fac0a4d429514b1441c259c8a989093b93))))
(br 107
(br 182
(k 7 13 0xf8906e1eaa0a8f4963883c14bd8b9b81c41e166e1feb50fb2241b8ec3d56dfac10dde5296388161e05fbc420fa1949bc9862831481883d0ca47c9607cde240abd85ea87b290580799486ad4f4bd0f84a62a19c4a4166e0586455bc10c0d36ca26c2dc49b01806710b3115464711369e3f819c4c425389bc649bef05c0f53bb28c27139432933)
(k 8 12 0x76aa01737b10f0c8a42c1b85b7912379442c7a01e196f0b15032aa6f064516f0b2d4f652960542c1955449df587a0588652962aa24050b3b932e42905dbc14dda88de1487edcc62437cb8299337a8859723d859e83f064cbd6935506224d4eaa4e24ec498581689b1006aa3e2139fdd61aea8f671932905c6a5d8b2923d85a8b7a5875190f8320cddb5e440198c484e0f31453c4b85c87921beb8c47c273ac494922890b3321))
(br 187
(k 7 14 0x6482cb87c3113db82e27d5498696e14eabb8067590baa93294d03eca914ea89b2628934cb0d6f4b194851f9887f7726f586a385246353aa26c99d9da028fc9c7b171d5da121f9893a05af85f70fa8798ff4112890dd4a5dc09dbc31ed2f81a69985f9d17ca252288243728c296eda5b9f9887f3505c44e9516f07)
(k 7 12 0x3fa6d94070f05f37310dd94070f1dc1fe8d26cdc31b50fb194073101c3edfac650a52c432787cdc0faa078a4294b03cec0f079301c9b0b9483e29d1481d361e06902439b650037f77275c6722890e1417c0dfd0a7e62661fc623a8b868008b9fdc3f85031766e529a07851e917076f))))))))
(br 153
(br 166
(br 170
(br 142
(k 7 12 0xe45a1efb4325f0b0ee0d5fafc483456513032a5183c50aebc50be2d298ee5ea3bc297fa248551946be6895d4d679c68b1ca65ee0e8641b6e4305b02539fa5291c67bed07d362bacaf82da516714a4571983)
(k 8 12 0x89afc3d8b8f60aa12d4f60dab610b5122ad84023ee2ad84036e40aae7c449569f2d6107404bd6cc1f10612071d0257e618901a12bf0a1df058fb9533e50a1b096c286129058f60d2c8c25ee068fba7c2f1b7890121a0697b853a99f1de267706dbaaa08a115604290cd1808226067c043c268585a0e4a93b8aa120ea55452aa4a43926f68254fda9647f55869ed6ebf12c20e95252834b11))
(br 160
(k 6 8 0x110b0247404d98380fd3510ea4b3950399b068529ac22312234be0bc1ca80fd2f94188946044643f42e725363)
(br 100
(br 182
(k 7 14 0x51df9de25e0862a967c7bdfef3954a1fa2677011340ec218bca812f32cdcb520b60c0f4aba04d857e4f84c9f77010f04dc502d1a5503979e688d2a81cbcd4a723bd540e59e8d48c98e09c094663cfe299e7087e8308fcef87dd02cf064269d448beb225a6e2f781cbcc299a22d819f70826874a22c0b2aa9a8c09868671f84a3638fb8212543a917)
(k 8 12 0x18c17993c1f277390110816c28420ec2b7e85b56128604def06ef8be9f0b611d7de758fa82f31d208b77c851798842c24941d1dc320ee19e785a34107285e713e1e392f38b0b4428490a73ce39c3f267c59c9799a81e318c81a0fabb82433be20875126303cb6ec632e90c32172a599665e62d318ee82a61fa12bae0e4a7de19e11767ecc02d6429e2cea26558c532245a16a277c2d4485d4908258fb9c80b819f1349fa30c6de204c5b163ee45cfc090e5413794334643a901b3e5984ec40992acc7e409df026079f0b532f317))
(br 80
(k 7 9 0xae630252c2b8d024b416af8120b4275c19112b072cc0cd99798130f04d66322209834099b38465049b5983cb554186a52a4e00984261e4a8942f3172184c48c62d174c2133b93889770987882890e96e5a1217c7dc86b7190b)
(k 8 11 0x4b27c5f25214281d8b2f30325f0b4117ebe20a14261e5a1682c0b07d41613da3ba6cf68902c4c3cbb0bcd122d20858430fb8b88afd48c2bf136164daa8aa0683f48713da121566c3a8902caa21c48987882251843cb3034264a25b3c44f087dea4445c892275c20cd8b226890b095f0131f75b90c2c0f158052f308898e15f4118a0bd4f0d9aa8cd88f60b47434cdaa873121205b36c24487424208446b12ee0b423125aaa898789b550441c411a8242312be0223ee2543f4229e4355191f1)))))
(br 170
(br 182
(br 208
(k 7 11 0x8deca5061f8f7063e068723a0697c235d836f0bf3b9c97dec2c2917e4d2fbd85a590214b19063e3d85968c2b50e3c6235d1ccc2129f868380d1727d84ba008172230db9ca5d9fa30f6565d3f027abd8345c023f1f703c5a6f9f810c24a0f4389)
(k 8 13 0xe61a2e191cc32ba3d8087b5a809ae7f4889a737121aeaf88325cc34f62e31d039a735d01f86959645c295d0cf180d2e988bb2aa905f24c7648e6c91701bda2e835bca32eb89fd08f87883f13004133fb50fc0ec4b0850aa5f4ea2d89017b0f2a592315527e01bbe0697ed4b0a182fd64b14fdfc639dd64320c868323f869f85fb53d8358684941b8595440afa94752204045f3fa18941))
(br 152
(k 7 11 0x2e4bf5c8c2010b7b0684fb083a773f08c2d1d3b80bd852b916813732f94a5ade1ac60484cee18412bfb16b87e62be1fafc5f612744ded3780bd8ed2fb081f8fafc788f6f012017529137b48f5f0f70d890bf364d137ca34a8cfc34b92a8ad4094c48be4d0b770a11f89bf37)
(br 197
(k 7 10 0x1a0e175c48603c86123e034b213224626834218491c480d092e8255906838f63c89436247403c248961b501e7e05a25857ef63c88d741d0f9a46107225e434b45935d46322986414a9869f8863dbc8b20d0c87884b831cca4f6a6ba3d8f64ac2298260d79bf63)
(br 142
(br 207
(k 6 11 0xf61a770981a133bad60c3bc184eb42c9ed456a0697e3f00bd8fa9828835645913170c8e6195d026b20d3d80918919b06a248905898def6f23d96aee1925)
(k 8 13 0x643aba0772ced891f86856f639a8d3eb21fcfca364808e2ba3bafc64868080d6f5d1f0f10276a07ca47d070d02c830fca47ded4c3d8b9746b9fd74025ee072b22e0c965745901712187b2c8b9740d14d64067c8c27ce6f6c219250745d9b4497e260085cbaf603a2489159edbc35e40684dbc77ab07e1a777b0343b9f805ecb5004ab3f0d0047ef61eaa63b8b21931ca79a735d034132fac8b2f62e068e2b22ca25ec048c610986407449767b6f0d792f5))
(k 6 11 0x22479696517cee13184b94482c4dec3c3d85848cd8a4251d59184323f0d070752c2c91894592ebcc485d0b0beba2fac8341c960048c5d79892f5b3)))))
(br 160
(k 8 13 0x16a17ca58d4130db242530d064ee3bbd91aa50788d983212986809f806908ee0f86a99fa180a3901a221e2186d90d3f064d9365cc341484230fc354c5c910b8041d148a56f44869083a771bc378c01448b216d1005bc8d4404c441d1f0f103f77890e8784337a885f43852799a011123004af949183e0b130d42e83e4260d733f034696107a88e81f22f9193485048147e1a0f89c4908130683eeb7892dc2cfd04cc110510900ac82e1c4be42a214c42b22987c9fae82e3f0db301400f1802a60690a880d0f117c5f0d212d41f0d533f6307)
(br 164
(br 122
(k 7 10 0x12b0804ba7683e076f1fc86526907c0e03b7912526921270d24223da41e2149a484fc86120997cee5ca351234bb8d207cc480bd8789f212187e3f203d0c1f934a4860443108447c14c4a78420953d0a06afc84fd43f1f6965)
(k 8 12 0x688a3407e835a40d110641f1a3a179833b26906445540d1a442091dc3e2404d885d270782674740e878940d2681a5d1d21022264d1eddc213f9a43504a52c1f0329b2f30f91844090ca086b8f8128f232f3021131f0e4ca4622522082b0d21084242310948220ac348596240cb4861270c826742312827730fd586c55121291121a5d174bfdbc74cc0d0483c6f2583c8c9d035bc2107948e8259d035bc5d0694d98e20f1107))
(br 169
(k 8 15 0x174b01642660f2264d0681c862404c845dde0d03d2c2937838e821890584204a7d0a21810053c3b97ec4526f0b330260d174b0340d6f1483918776502e523bb2919e41304d7ebe42bb8796826c2ec5c40e835c406ac81c5dbc0f5002e23884c5c8ca40b898171f94bbb2b18020b8344a3a4290a32cf81a4a42267a1288cbf0083f07e81a4226108048ea5c4026e27ea63d9c4849f2304c7b5f0c8c2192940e1ade03c5521a037143f23e75a980e4ba52925170ee3b88ca58c1901ea5226665f8b53d8f899697e7789651857e17ccc64011ecfddc378a52c5a37130f11)
(br 163
(k 8 14 0xd3ba087bb31703a0b9d1341ad26f1dc1a0fd2909d8ca918ca41dc3dec1ad25a0789c0f0cb4832de667e1c5563d9be4710b5ef14be43c2d1ece15f112c7b4a460c652f61981f854c7b0f171101c2d08c9fb4330396269637101c29d89a58c64630881d06b89082eef068baef06412710fd03cc3e21b02ad230b43f63790445aa6de026222d31a98712105cee6f9f94d8c16d28e2a623c602667c23d8725ee711c54d8c8ca41ee04b40e1987b812d4f0273e421681c2612c0e56131682627bb8273e738981110f51)
(br 165
(k 8 13 0xe63c88e54139f0dd4c5cbcd0a013911705029ef1589cf8912b074563d858983ac2708346494843ca044b04ccc0ea60787ef2d2026f223c7d72f313e1ead04c3203bc88ca7af0a58936ca03a95bc2314c5ca4230bcd0af2d2c6a215b6a1219069372586ad432427f02b0d3b84c326605a581690c098c190b9d03463196f1ddaa81043aa812d01a429606b19485f193b8aa8f0d1dc2b0d4b11a48af86b1864af869b8138f5f91eee0d2d693f41)
(k 8 12 0xf21975813790648cbcc1c42c4c46388e81b224214864a91841a136f0c792a5291bc1f75294f187883246066444d71211100589908c21dc7d4a527111170d229b54d84817112341642332cc1c116319250240fd1937dd6c23c88d747902ecc1681c94812301de4bcc098649473668dee2461ef7c16f2c6078a940f152e3a04445c2948869059681c2406b18b459896512266072456ec6322581c13148d2290d63712151))))))))
(br 165
(br 187
(br 160
(k 7 12 0x16e7f5200d11ec8b8286c9cc14656a14d1b8229b66acc36f0d3f6302e0a5bad42694ecc34fc1c09a73b73881fa0746ad051a81a4109826773643624a96c8e9f9999209a24835200e24264173113923ba1c28ee17530b701c4bb8c96307c5207890d2e4de0b1cc071233133f37)
(br 170
(br 94
(k 6 11 0xc9dcc204dd45a4d00cef6e0a0e9378413269dfa41d1dcbe71231bc0e6f9cdfce29aba1184c775fa69b85f710a6babf0b5ddfc20a25dcdc1d617b)
(br 105
(k 6 11 0x16852075ac485a630381a7b89ab12caa418acb42d07c101cb5052a500c09aa0e01b4869ee24b53d8132f96f8270a730d636f)
(br 193
(k 7 10 0x70ba0d0703502d9893f716a7b0a45ea1b12558b506efa7f3c1eb40e838f60d89c530c073788e1403e0aac4603eaef831a247cc4702e74227cee16e1b02e60e1bf60586328890d4ddfcda5)
(br 83
(k 7 11 0x1d95da23a961bc0c32378e83e6691b86f8a37d294b1876aa0ecac631d8e87663292d16e0d59c8852831bc0d8c6f5aadc1a3a749741a5a0e01cdc2901db89f2a4eca43eb799452061a7b89)
(br 61
(k 7 11 0x20c1581a5d831d4b01a526080c3f0d0fc660d8caa0a406c60d382ea3a0658c3b060e0bb82bf3bc18eef61587455070d2d0090711877057e030ac0e831bbb89f284246f76c5ba9db06039682fb3b45303ce34d4a846f518fe95cc29650d89)
(k 8 12 0x2094dc846aa07d03aa0eb4cb7af691d9683a96098babf7b20c52bec60257e775f5b8c229ddcadec21948dea3a8ff43ddbc734890eac628d47f5446b70d8901b126300cee3191e912180e2436ac22c7d021a4b1ce1ac6de3181497b86c491830bd834b4314a4c51f0d3dc4ea8c606c481a0e02ad4617b01c9e244a7cafc36ac2d0521b125a8341f543181c0c7bbf03e50a960624d5073186b78ee1340d74017b00e1ea0f30d234fddf))))))
(br 164
(k 7 11 0x340d69550821a27434763434a083f70fc9bce82521dcac290d891fc2934868ea5869230993a13291fce10d03ea3fefb5c35862469073618b9d14c618d29185bc74cc3f0792efe198f84d8d448c266520fc3f428fbb0b49696a378a53a1a07512c24a398e6ba44bbbf8190f92f80c2d772cc3a2d0d3f07)
(br 152
(k 8 13 0xd29e739d4c388181b9bd3456b55f090ec66cd0cdc4644b0f696332b38bb8a9ab568e70212c6e5f212c6f02e62d1f56f85a609bd2f2425b7a486928e15a9ed2c663b96864b4aa4de96631bd52662d055291a5bd2c5db7998b79c3429019760b131a4036f34552521a6e7e1992cc6098660629592a93f134e2e61a021c5cc731d09633df39dcd357414a68b42d2685a4b1342e8d935212d34a92d3f1cea54b7304d1b85d4896372953777f)
(br 166
(k 7 10 0xca44a1a8442b283d85179a862c953e0925a1694e188551c48b595427e194520905a52653fe701a07252f35306fa68bf50c2497077a3037f05026069f70957be064ac190704d842c924a0cc162603a0c7424b2a0e240d41a7c2f5432d3fa9)
(br 178
(br 179
(k 7 11 0x2d0dc7cc0a4358d3cc2d0e2034fb61b1c18c333ad1cc033b8341694e08cc318ce8ce6df865e61aade290d3b816260994673c36c9981d692243a5296148529f634e1b64b79c48a581f39133a9)
(k 8 13 0x1122d0e6778903426772d11e4844c5e7986de01eaba6ec3290c238c5d19798890988cdd8792458119b81e4c28920c8f884683292dce20dd8ccb06149948f244494d6ec88b2685a346e4b04c4d1d3300e26a4141ba2724518a624294b0e3465e608d2c8937c9730f42d6903e1d3d409485a891c48f255bb21e91233a30f6443719b8913c352123d8b55f090d226708eb08c6331908b6caa627848d3d2a4731f52482fd73c9690d1a4661c5a4cd294b7725))
(k 7 10 0x3d89d268386803954d7910d250286cb7d0c34248c179adcdcf62bdbc61478ad54341799480a370b3313034c10980dc230bd8d925ba94c694ec68692817751840d173fb9934193093a61038d051d)))))))
(br 152
(br 179
(br 90
(k 6 10 0x2b82031d268338f0ccac06261b41e6132b0cc2a4680f38d0ad1b18185f2f5158560f30a89c7896153183cc2638c7d462492b010d02963050bec61a1587d40f309dd946620b3319)
(br 160
(k 6 8 0x1822fdb8541d068be50a981ae78206d5b1801bb8599205f3817ba3b8be730d818937034062fc48ee030b33)
(br 100
(k 6 9 0xd1ceab553b0f72a7f064be772b00256194786a591e23d573eb72b2d3187f34bb85fa30d37)
(k 8 14 0x5817af3a9aa9bad527c0fb73b2d22451ee859b80caa9d89a190b4b0271ebd04c2c07ec416be565882c64cc24b680cee1900b5f33032be960c9dc54ed04d7c925bce0b7545f24d583eabb33124338e448195f5516f3868320317c32132b0261e5f0cdd8ab892a8b5242b018642f343b837b4c149056ee0ae245a550d5f7f2ed92491dc2cdda42d1a4ab0ac1a19e73b5511e1a0357cae24749ecacfe1628624166e5e01864b7748cd6a3680c2d77c72b03ff2b8916954661a075b4258cc5a56ee3c85a55199586bf81d9582cb42b0599ca82b01d09a4770b379d))))
(br 181
(br 163
(k 7 11 0x7114ca41e9cca47736b7cdb82d31d08c64b1697a87214ef9e81ae7822684c6d325cc35bc25a98a61caa97a85a4b770b4c742035bcf425a278431a9b2435cc8cad299980d26896eee60358c662d6dab)
(k 8 12 0x2b09ebaa3303cc8f348f15e085603130b496119b8cdcc17aa9a8cc72991f469ea779bc46f19d1898069b0685a3a19835361dc101b1e1d274cc4c7f4548e48c3913568d41b8cdbf4030e97aa98060dabcd0c90d2d1833623099b83a0d0999b9b681dcac47be17a81426e39535a3b9354f7c4d07c88e8d3d46fa68157cf0405136a40b36a983a19bb88c234ddf177824d39cd134352313464ea8cc342f859187980d0f32ac3e41d2bbb735d))
(br 170
(k 8 12 0x1b723a0bb463d83404d3ce522bcacaf18f34a4b45d3a4ba7b2b175c42c11aacec098656e3d91aacecac299d86aa8ba026d4f6561b413ca8f519465de6946e6ba51aacc6021b123d8160e4758ccd0e9362574008a834b9ae80624192e8bb461cf24058c35bc551742d521741217923788f5c69053130213574ee164489a130bb02ee179204613732685d4d1804b4aa89b0f70247e24a313446ba090ba137)
(k 8 13 0x14a993a294fa140bd4a79d4aa79a27452a61a348193b95834a45f50ee1929e7678035505c59798534b8e5183dd502e94e58b9d02de7e512ca74a532a428ee131cea50b19c729988609587a3c035a52cc62a9d8561f5330cc2c64d735c4ce50af5c330fcd0340f0de6f042b068dc6907b7898feb68be492dca4132fb796e5b96e1bca0cc461a3fb361d8cc1a3217cace50fe86da8331fd5bad75c240caa82c63291ec672a168cc7b5a87a8339f3b8c924b75a8672b3a07cbbcee52563d81666e200ccc037b6f0b4550562784559cc7d42bc94b0d0125))))
(br 192
(br 117
(k 8 14 0x1d8de3c1be69cc3c70ad4953b39158c8054f87f43d5820f43d5cccd39bb8037b13e521a261cc14645c0735cd20394ccd07aefd1a882606e687f4c9739731d46533b6d14c97df1475cdf058352b730f30d46303a887f43181cd2a297730f51b40a28cfe086574b74f837e517e87f66c33068c81fd17e8683f53f6a1dae9120b6f81640efa88ee8c52cfa8cbbcd06a18480a605472aa92ccdaa676035bcd24890cb47128dbd8c01835bc1d44335b8e2f60d1501)
(br 126
(k 8 12 0x1ec1fec10eeec3b5f9b268761a0de149bf7d440c19251d94d8cc10c8f762078940b65704f6773a6f0af75c10777632002ea4a58a986948bb71a7c2e325d1edc61a0873a760f6d2b04d0fd93c55c4daf6f1c4f6bb1b4c23f8515d8818e83e0081ea7e1f929853be063085c024a2aa2461298c20900ca949d89d15a3ede0b949282a77ae03d4de1f948de290fd030a4eeec51804fc3e4b929525305e54869f3b0fa2ff2f866c4526f030b13)
(br 90
(k 7 10 0x2ea68da9203804a603bc86832028385629018a625070db30320a3f128320d1501e621c2ee89458868ae92f2a2c6468f4b506a341c1be1e71a06c617f1a06003c6bb1f81f093a3f6fa944a530d151d16a059b8186d07e85da463184547c6329009284bb50f13)
(br 99
(k 7 12 0x145e41d1584c943f098798e761a4b40e25cb85a0715074f42d03924eea40dc3e243b55032ab660141d8c15319760d4b0541c7449299e401c7d7b407493b2d1f1077121daa8961d968e85a099b8f416ca9d85ce8633c87e2594034941e961755c1cc601c94b43d258b44d09accb32d950240db3533b29)
(br 81
(k 8 14 0xc201033b8c6321300206770eca6ba6d4f117c010301c1e1d7718c64bb134f96fd064c62e9dcda5a3b80cc23a130f52cd4a03bc8123f53185ae012507f412014f9d869123098c19b30021a770c84ec47e40303b2a533b0b43eec3903e175c5f019dcb3190b0fd03b5513318ee0d890ec1e5a018632919154347d4528185a1483a985a1e2aa240902949ddd8520ec4b9a6d2d1ecd206948e9466d07e89eb8c2770c8336230864a42f9c890382d4a18c16a2f22598c2a07531dc6d2d0987832091f8770b1df5f3417e9f824076173009290ac72140bc78b13a3a5196ca93a29533b1f3)
(k 7 11 0xf891a632900c321687e091d0c8f880d8965234c62d291f503b55134480d4b1d0745329630137b0f3c8ecb6c40b4c652a60e81fa3f4f968791255014a4eeec1f9684c13a904c77ed1dc26be19b118c9f2d290b))))))
(br 197
(br 117
(k 7 9 0xaedeec3c07318e45631d08c8e65b8273e1e5bcd806f2e683797730dc1a3b1fd036d02c56771c4970b7300c694bb687f41ba886f2ee61ea318cae80d5187f66c33068c976914fda9920b5d0bf40dbb4309)
(br 142
(k 7 15 0x740e3d8692e5183545b40740ede5eba50ab5477e03e66ab3f4b87e2a146696f4482f9cbc46cd81c2ecb90ca41b9066d0f9b7c6b4a8ee8379faa855b2e03f4bade5fb7caacbc069519fa8f9c0b15bcc5ab6a9ae6501c496fd1b79aed3cea2f2034fc036d0a1e72f5d5326c0fd0cd7c0b036103f464941928cda5d006526bcd97e612f500e8c3f79c9d178c33f31a13b)
(br 122
(k 7 9 0x6ba8cba43136da07aae84c218543426c2f21b66c09b5142691f70347b5f15612504cabbf0cd56c21f825563499d087e32ea8166630d5d48125d35d4605b09747dc6115e73b1ec2621af93f7e248cc76da0ad7e1fa36b982fd7b02cdc43073f0672e43cd770f)
(k 8 12 0x6d5f97f46060980c030d431122515712761ac23c94ce5251575e7632178162a1dc3c760e21832432e9da58127a039e45d531ec3c2f1b6546d1fd49dea80d15184f45d068381e9610c24ba77561dc070d3f12c4b3b5d01676136e068f4176340c252986839d2b700e34a3218fdbe6b9294c3455bc19368daa603584324a0c9b43c611b47e09b0d880f507eb09b6ec6e83d840f3f3103331d))))
(br 142
(br 222
(br 179
(k 7 12 0xe29008de43009a5e46f1480e19e6a18048d03cdbda40c8f03594675a01303bb05b7d28d26fa101c320f8ac340e8ab0cec1f285be41ec4e8ce661d0b79b23746e08561333055b3560637ca843f723f147286a8e8704a1ab5331)
(br 173
(k 6 10 0x394760194a4fb358ed2072b04e6db4a16c83f4c76c943bf9a34b9d4aa173610a3026cd5829e75301)
(k 8 15 0xe7a3175fcd90fd1cc02e39cc3f4022a2e8041fa559943881734ab73691741fa010021adadef20a4e61fa36d5800b78a4d2e256b695a0a0a5bc4f340c01b69b2c701734e6ba398091a8956365b5bec7d715b8252b7aac37da2de0b03e71ae7f6d2e8048f342fd4481ea01030048c0cb780cc323ad194c7004be5bc2f963c1d2d18d20f811e6c08da5dc70340346df4a08e8f9dccbc0cce6a273978080587dec11858e6a107373120cbdb54c1cc0437a328da4bc31c8c6691c1906bb05f397d280b08dbc19832fad023d79b03a94a52f01c79a56f328ba5231dcd1ed20df02e63301519f)))
(br 227
(br 166
(k 5 8 0x3216a78a30ce44a3ca982fda32fe719462118641a52118642c06978e8ca2f83a5)
(k 8 14 0x3ee91389cf3f82034bdc0d2ec89c42e8051fcf3ede0edb9781f317403124fb4f39843f2ee381faa31f98a8851869f83f0d0c8b95633010f63a076d194372905d0083e5a747e5e368da6e03add567e63c600547ce310340f961b4c4dcad1561a627e3ea604dec051f868891f41c1d0c85e08733f7126b41d2483695bc61368055b565e0e78239a8eacbc6a9faa9492d206b28326bb7c3405496f51790e427c64145c28cfb685615b993ea2ba04c1ea0f97b1c4519f0d01231ec0c94a886d511b525a40579d4ac21bd45b75c04def9c299cf9cc2a20205c64d761ad25))
(br 194
(k 7 11 0x9866cc5c731cae829511780f9f397b984618a88f65f663d97466720217cc027366978f66217b3de403989b8621d03ceb699a06989be42903a1a7b2f2d41a7b31c11b432030bc52310a86d58a2ad333f)
(br 166
(k 5 7 0x2519fa80386720479b4a335465f2c7e72f30c558cf369431a13f)
(br 208
(k 7 11 0x2a1c9bec75d0c43f4021757fc01e703f4babe6c7730a4d268918ca6f79cd51072d70fd35c0436e185a8347cdbc5d23df0031f30d2ee3e687b61008008f9b79edb43891872debae65e1881adf20681a63825a8736f90e65e151f30d6f02a1b56333f)
(k 7 11 0x2b4fc051bc345450ab7043fab2f0a33f5ff28cdca3c70661481ade3e786d5cd511cc72398e57c428818de2a314734e67eada0e6060a2e1ccbcc739a8ae87b2f1cd12a20246064147e02832bfc739dcc7e2a5585f2733f728c7e2eaf88de2355efd08dadf1fd6979aaa31843213c7398d7c7194934634b98d724d19026951b9b79fa8e6a31bf0ccd35c2b478ad5df5179))))))
(k 8 13 0x68a80a0d55b541c0a868746107034640d1441c7a224040d171503a500c07e9055ede407075ec1701cfc354ca13682619171ec048c1e68d84bf0e47b95610fd2540a8b7555623a92fd4c5cb7077047f23011121a0683872531d3042b0d2d3f3b0076d0299886839f9126d01cfe8c0c036ac7b3e0e81db451a7cec24609d83407033f43224f2018af0444819e5bc0d01c0cfc4b1682bcd1f83b6bf85503e0629890d00ff46835bc547a3a2d11a060d076109a13b71343b3d8c47704150a2060ee100dedbc01bd918093ea312c0e55e132c7a51a59543f070d02caa1d3b19dd))))))
(br 163
(br 142
(k 7 12 0x94251bd3acd6788833b1148f20f99e5479ade28c14e6d2a2e22998249095bc4401806a6521283c5bd445c0185f6455818aa5421112cd4ca301e206c08f7460a7109818b709d1f18e61338a9a898855bbcde7dc114d562efacfb82127acdea2559081838abc5289667bc19b09f290fdbcb44c07ca53e4c53a886ac29c10c99f1fd289ea734f8fc261e21f87ee69f216f0d2f)
(br 122
(k 7 11 0x1444a3fc10c1292f30fc1a416def2a3d60af04409294c079e087e1af2de222e6080eed00e0b251241af2deab111bc520382c0b49149282a3047dc2a920fb949d81a01f0525e7ac60839829227c93f82ab2907d12693947e0f50704c2dbc84bc7b5f87e08b78116feb130f)
(k 8 13 0x9a0276a0d7304a1aea83182069a222686904e05bc690fa7452edc15586908262ad241f127609a2216125341b12188e2310b144513114c5e81b88263f0f116f1d151c4765107e1fa9a8862068076ec10ea4d811fb784d0306d597c490871b701e3e25483cbc710298e08560f26d125e38934c6acc12dc1e6061d49a5e128b83e24713ab8cadbc44178c40c1881a7c80331b716414c445c2108979025351036fb307031894d93444251f806e23a948037112a4a711f878c44401b88c48474018888421311333)))
(br 161
(br 175
(k 7 11 0x525a6301e6420a43cc340d1c43e5848916df97e9f3d6124761289277d65a24831071d0a4975280ee663124227624441d04a07981a8a0ddc0f30d63c10357e03d98692d2fc970be04d21b120e8625989072101c3cf580fd5120592e6421ac6318f20b1e564a11f5296982086247e0f30d018388b7803631343a9b018880e1d2133)
(k 8 13 0x1c44d1e1c49226cd4311e1a7e0df122d43bf1ca220774622626501dcd0351813eb43496d0630351218ec4bc484c3321a5c74c401e68fd464b9e44d3b0740fad24032080f901b181c03331d0940626e227dd60e378693e3c83ee76a5eb1127c79eb2d2f610760607e84481bb8cc0ea219cb86cbbb18cc7707433105226068a2eec6019dccc77077104c0379d5277120696b2807cb2df121a2d1241c0d0989fb72d00c030d8961053137e02d06c614c48ab292d772f21))
(br 164
(k 7 11 0xfe01b8ae8fc74133b8ca1aaa0e48606250ee7e1e0ef6e1fa19eab29395d0ee1e653f3b1422b251cc72ba2ed98309d80d0c1e225f121484471410295d710feba623a663f81ec20a57e1fa17b0a1865149d8a1219fcbc4969251d6260e84f3b4494bb879f882199cf5676769bc3b292f5d2d)
(br 166
(k 7 12 0x17885dc1d1822312da368be29612508f058457c214921979940ebb982eb130f3f18366429f91226c2c0e2fa76244419c287e988423f3b453d61139a7221044fedcb32cccd11391fe097ae9126096966115f182726310acc7e520179ce0c4888831cbbb18bfabb33117)
(k 8 13 0x2104d6f2cf041fa089c88624bc0cddc099cb09124483b68880f507b305363b30bc2f0be277c448cc44be5dc068ac3a89076d21430da0d758386f0065f831209a06de2240cf253c10700ccc441dc294d2f89198717359956da0e42289cc72145cc721e237d44e64203b7fd63b83b7f5601d575fef9cabf7377c15363173108504facb439d69664175e38c6a60b5cc3f4411054b9231a99c80b37a09fae9786265075c4089f8ee0d0e84c7d4c1d5f83aee27d46222d130f0e217bbb180f3711d23d4626b303433ac262f90d1e0e84c3c8f21869f8166315a6962a85be14070e8780fd1d71612515))))))))))
(br 102
(br 192
(br 140
(br 158
(k 7 10 0xc2184975c5ba307e566101e7e9e8601a8b4a13c8c7c2b0351674cb1426e4f0ad5c7c1286a2bee4836269dc4686119dc9b3f9a43494cb0fc4a1b1f40d146f30846772b1f27ad1f4ae26df72c0da79a4749b0e8f83a3b81b7f0d7d4535)
(k 8 15 0x10c056306f231283c9ca30b8841436094370f272fc1436af0201b024e1b24c372204c1a0a5193b1bc88a331b83605631221bce8fa83908c433e4e1b0481a0b760cc9c0a924286e120de941e21270d89a230e82abc080693cf88a45b0cdc245b5f86fd26e93e17a50dc870c16b5ac4088122bebc8dc6c4434bc9142049e4f3590f701f1600e843fe81e724d3d15f427821e706d3d15f4a44d8f9148d4e8ee3e52084a53603142431081a6c7c0f1127ce6f21457d3335))
(br 100
(br 164
(k 8 13 0x1d0459f0200f8b2f103f3c22fa8a1dc3acfdd4f08e77252dd0406d24680acf08c081e1dc3df514dd4f34968613903ac24e1f5bcae8e11444ee1e0e2d91c21a7c3c8d47770d332e70510299b12055c74e517c3c49b0836010f23c0a64443ea3abc393a89ee9e2e91f9d5c114e6bc473cecaf00e344c9d88c8b3a138e5d2398e4ef5f13c6341fb044269e2ea8e3e1ffa40f112b082425109383f90c7c3c44a099d8771f21477d33)
(br 134
(k 7 11 0x13172504cee1e0844ad6123f82e1a1288482b620c98292a2111c2b770ac34941d098cd51770f2d45d4792434ee824e136ec1a0b82e0fb5bbfaefac170e5fd760d5b11a591fe1eed1c069362c02a79d79ea24103c0d171fce445bc0ea88a30b90c7e4438111c2e394511931b)
(br 184
(k 5 9 0xd9733b85c240a0296c6f27411b2c3050709c7e0533)
(br 94
(k 7 11 0x11904ae10422b6fab2b70aeb21cdbb18e93e8281be9079f5440102974441c2540997b1014447c019d04a210902b652e0940444cb37a8be9985a25048c207050864a092bcae0b522bc1504050b80a0eceafc83b5e12e3e65e21d5716ca81ec725604770e8b4611fef0056117239dc72865d113b)
(k 7 12 0x8a8d0faa20e0165c25405271a49bea89989522d781d958d3b0ee1702a7e882512dc173c8d4e926fa665a008020b8d9689e246af48b5e953b1100bf782f7e97953b00285efc050bcbca9d81cbc40289d440e2ce54ec74254eddc3b1712a76970510493002057f31f89f41d473c513192a763b02ae007640fb64cc24613183e7d6c99828123493cfe0a959701c0a1b11c9)))))
(br 80
(br 164
(k 8 11 0x4d83c9e1580c3ad20849c120f4503eea01ede8a9234836120f9a49c610489e361e3a2a07b80fe95b6984124d83ea774d95a38f83e8a66309a46b0ad36b6120ee3e569b2bd2a3a1dcab7a26a64723a5f6018d656124ab7a1f9b0adff3d1c112485dccd793c743924cff32ee1e761c82aafa2cdd736d0cc4ffa11cb09383a3e888ccae4387f2663e0eccc750d55470da8a1d1bc8a920f8da8aea770f07)
(br 184
(k 6 9 0x9c8f9e11ddc4b178b05a16e1897164e0a0919e126e0e6028e16cdc242b05892c607968de05c59993a086103a390c4e308286713b78868e9200e4a8e273315)
(br 134
(k 7 9 0xf028fe0b83e04160681f261cbfa28d809250fe3f2b6069fc8134cd97a562687f2b770b274114acd3f8588e0f4f16da4a34da94fe0f451527c72399286c31f0dcc240862c21c33b938240f139056b)
(br 94
(k 8 12 0x11cc24e0b8d92a020918c147704814dc16878018b9b8d80649050668e168780888052d00a4677370ee472e8139ba30acfcb1812711c04cd042d1281719b0848fe3db0828172505c245705a90120a5bbb85a66820664911c7534beae0288e660e51c76c45b2a05ac21e5b87c8a8e22760080e8e0d82602bf004868e3086c37090dc0e8f42ea3f98414612fc3c61091d0dc1f63db797e2fb088a06b6474915)
(k 8 12 0x5071680a6e138663e82128148205c67de268bec7654ec45028cc0d8ec9c1e3a2a025395507014249382554dc248396817168d85a02223bc279b0f709b2737bd410b4aa4111c1e222a87654ec03bb924ef37829543a41005360f0e9042af782e3fa1d953b578101c1f04814dc2185c03ad8780e8e3611c941e3a83808881e248143dc02a95423e6e0099a09460f3493c308281e663e0cd1c21895843d142851dd407d293c52433570715c9)))))
(br 90
(br 68
(br 175
(k 7 11 0x36231280e030508a0272138067c092f48a0705c31ec1a438ccf60d3f0d836124581a7fa1b8f86eb20b2e2580e022280616071e47c1422a581c6c4409d2d14f2164679a19c98dc2c570751)
(k 8 14 0x35184146d011140e361152c21a3c028a4790c0216479188a1a8f868a89343008d4cc1abf8b24a230220200974862a3575074717e2208c0e8e2a0e454790e50c4445218f68d492ca88d96a23168220e0599808b2490397e0745350f05682350ac0e5f86a1a8a2a098164503ae8261170c3fda10d6107c1603c0afc0c14bd0582a8a30834da0e92079968105103862b3f00d05c36b21c630f86a096a05c388a1f0d158f021454b1ac5d412887e0216038428a6a664e01ead1a8a92d6456029251e0689646b22599de8b533056b46a3e0338b61b5a5a290e4508d641f7144033e43330b09))
(br 88
(k 8 17 0x1d6b46a7902093e18b4230138f029382434bb115d41fe3f62b920361a4d370098693c781a921849c1456b42484454d475164aa70ba919352c2d791f1046ea4d03c4423551043ac6078ea7e226a0a581a06ba81a260fa68461db109e60ff135d846410f83dd47ec572c010967e236138195a3505c1296460b44c04ac8cc8c3a1e0fd83a8fdd68d4348f4d41af0b5ef5b898150dbb08c0789da81fb1a8a86ba80a47db914750d4d0fb)
(br 92
(k 6 9 0x150706e064503807d4fc5441d5e041f102a11b5cb2941e0788872d68a96068ebc2b503dc0c138aa281eb40040a22570779)
(br 60
(br 175
(k 5 9 0x569e70cae8d07cdc06bc9680ac34a8757911071640611a1a4d0fb454b)
(k 8 14 0xf26a30806b60a39414ad3cf384ab6021e482035b1b406021ec0477adbf85a0f3431b39006aa9a801791fcd4441c128699c4503a488a43838d4442510e3e86ad8f15470f21e6670573c114f2a2360101cd473128fc262a920ac78450fc38b2462d0eb0e3abd83888743c452a8452511ac81b12c9434460fba142b25492ab981fb522828456b07d0c0f1187d6e3c3a123dad485005447e1a0e404dbce5b06a8a071586a0601bcb99c236818f2035bcf01a825a914131f868a92a978116a0d15ad3b48a96798f0340d1f07ed4f2258c22a8a618e41c1ca3604450ff03053b45607f8181d54151d27))
(k 6 10 0x3ab8097186c4b058d43f2f74cb2282c0e1f60020f138a85a09e497088ae0f999a81b078581e6a2a08822239a8fabc51570275157631d40f0ff5787c0f03c7cd40f57151fb1d)))))
(br 190
(br 135
(k 6 11 0x820fbbd4695a3e0eab82788f8e9a81d159383a0eab83a55bd354b144512703e23e6a0e0395779a937c25c713ce4bd99353b0eeae3b8fa1c079108c56138955a350dbd15)
(k 8 13 0x1b42e3690ebb0d308286d1f86c784607552fc236d1d244cc19a081a461a9d84846332d86a9e0a8d5fc0b899dc3b1d9303866199fcaf42701c06443b0a87c0936ab8ef6815cf0263c2d038b92607770ec2a3a3e21e038793f98d05433351f05cee0a8f8eeae168d42a2cab876350a8fe780e3b551f10548f3b8cc333b8393c8af80706984142d0a808ec3cdc83b1a910f21b7a57270c20a1d80f592265de83a91573307f200d2c6a3e31a058d4f3724680eb23cc38c2031d572ec1b2200cf3763b9586a790dbd5b49))
(br 200
(br 135
(k 7 11 0x10ccc0e198a8ae10ccc765706cddf413be84e6e3e8a84f1875e826877d3bb10b12e27370380e04d0d2e3e10d2e1b7a1b8431f0d03be8ae484506c7634270564e1b970a906f41d574b0a202272f4fa1284634039282e1d39573b79)
(br 105
(k 7 11 0x1751828f202048a8ec0eefc02610b104429679270fc021305c772abb15d8417370140b012ecc2371b0fbeb0610b7d1f4763e8eec4913f1573306efa0fe63437bd5ca583082a6f62fa160eee5e43703896799709454823b575b)
(k 8 14 0xc14988c1b36984141f7087e6d30d1c7846075501d2e3b0a8e8cc5185c86462125d04eb4981721ac8348c6c7612115f43e0f81ddc0f81c7c55405be9984310e3c6c0b2192886423b0909412128f22551270dce53fad88d26363b175f01c911fc85a071bbe8265e9f5dec42c2d86f3c2e11054752c271b81f2407792c4218ec02228f08dd4677a9102a3bb10ed5c77b401d5e443301f243b2b8366e0a8eec42cf2fabe01ddc3a1b81f241103bc8933f8fca5c154f4b1f10f)))
(br 210
(br 60
(k 8 12 0x18402018021a4600434c3265990eda0faa1c141f7b174c20139c108b721f07c06aa0387ddc25288a2251c8d8ec5d7c3095a024e1d8b87f1b04a391b028bf59c65738c2ae1b9055c203bd488a23ca44060a2e2080c962780cd41b01bc9cada486e1513c0d9722a58ec2477308547656808d40101c6e37d61449c023b1a86a2b820d53c397f0ecac0e37231242227a5835452d1b81d6c0da58220846c02a302ad09f457735930f)
(br 50
(k 8 14 0x17e288d42a3a1e79c41930348ef40d5fc883a1d88ef522123c82a351f0f24e09911dc378f094761b171271e35964ac25f57c1d8e95c799101a128ef9c3ec791141a1f63cdcadde8120106e37d60a835259ca78dd6c37337d4902a3e1d856e4ae0547d72571d0b32637126b2335bdd80b370ceed24bb2dc465b2b498166ebefa16c157fbb1582ac225c98778137bd0677693026166f221e0d47cae0cc763f9571d033895d49a9ee1caa9a86a4107da58dc24a69dc1a2b7a0ac883b199feec1dcd4ec2a562586a7726258ec2a1a0d887150b377d47)
(k 7 11 0x1442aae2e5eceabb2b496123a8157f2de4c6e9e61e398967225a889637750aa38790ae58332597b8dc2a1f6937a1b92c5c83bc85f250286e135a12cbfd263703abc8825c593e4c6e070ae0e37471e43e5a8ad5c8a2b838ae6ebe038dc3701de437ad25ad8cc3747497d)))
(br 220
(br 60
(k 7 14 0x2d82a3b472a82b470546e070f7718c2fda5e54ec0e2e0a8e8760383ddcbd0025600868de345c3b550e876011100e8e0f0e8375110e55953b17578106f1603ddc0347d1c1f1e2a004368e008788e480b96a887622f20551c075446c2a1e034746b8f0901a238f3b872771d2704625270346e360dc98b8451b114b)
(k 8 13 0x3b23c3a360a87e2e11c79546628854749c3c9fc80b1b019e6441b1d82a1f9445cb78f12ddc0333270acb28f097d5f07e360d9c837308d8481b8592df4f24e048045ea346fac3ec7d1d9980b2b83ec6c761b81b370b05724154b7d3cada48330ec58ec1d1507612250dd4401112dc462a6e844b7153f0b066978b0cc773209c0266a224c6c0223020ce2c225e8ae49e424ddef4118746c4e157d4b0f))
(k 7 12 0xa20ff82a3c372581d54151d03e0303aa85112938eb251c80e22362ebe3088415129cc04721706c1b83ec6c5fac413c80c009288aef1b209e4e40392c6cf22eb6920a86ebf6dd2b65c4d978936aa961d0908a5e2551260d7d1d23cd664a049c9b1b370128688d65cd1e22bb844254388d1e15bb8447c546b249dc2e5508823ba1d0747)))))))))
(br 204
(br 135
(br 170
(br 152
(k 7 11 0x1f48cee1c9d47447a68731cba83e6f07fa68eae84d1f0229a9d3e859b82b7723d3407202eac2311d7b0550eb483b720a9d47c7c40fba9342b5fa72042b1f9d01280566c60596095643a8f1f7d0d1840ba107c611d05f787d613fbc84e098f87)
(k 8 16 0xd02402462e92a02f200928861c97cd74272e9f96e155b21c9a1f5648c04bd40f1128ba277908627791fc864a1c9cc3c74430f6b2ba0575d460ad0ad8072ca187d59a309238501cba1e5063a895f41cc70ddd45d04be918625d1d5907c5727d4e8a72be32740cd7251f5e43f03c542a5c31f0d03c6a2e8ac9c0b0f8abd942791764f1e0a8247e870e0e93a1d310aa2b3825c10984ac21843c2fd2520695cc30f78ac865d350868f2511e6e1e21203c73252fd0e64ac202d62187f5d0f1284867f0f10e45309c806fe1c878037fa521c7f4abd9021f0d0e49a7d45250111))
(br 158
(br 182
(k 8 13 0x15212e2a0c0086c584a438fc5f1c21894341f14d01e25c587610a56554a741342b7c4a129fe2a19b8f8fa142017d876f10ec210e1cde742c09a3e3e243be89b3ac2528024a1a8a1d4871f1f11463f706c4b8aa51f15384625095d5f5bcc72944ade60f9147ec251b8c2011f759d0707922e28f8a34651c2018b1ec010fc51f11f14a007146a3e3e28301e9dbc0786c4a7e25381a1fb45a5056ea651f9d4f)
(br 177
(k 7 11 0x1588af2709ec6f0dcdefa37de8de2b188dc7c5648c032742c189bcfd4837a328cc7b8f1f18e3e0f98a2a688f63b78de1c228f883e31ab905796457d00625459d07ea7d23019e4012519ed2837a0831e3e23d8fc8f4fb3f10f625330b87e8871747e38f8681fe0d4385c574e88afa920f88462521dd59efab22155c573a8fa9ca507c47e74757d3307)
(k 7 10 0x1967c728623e7c8f395b10d1e012505f09ac91e03a8564250c8f14286d759251944333c63aeb2068751f1598f5b8500cf20b6173159230b6b2450710c2e250db300dab13988b200868a534c781ab2c24a51a8461cf28ea40f82eac73d728d365985315b41)))
(br 146
(k 8 12 0x4651a090c8f1bd3acf410cd1e1e224886b28f251171e6ce79cc85ac244e859424a2e8844a4d89a7729038ee4eb7eabc2d0c4417aa84e6ce21971b01fd39c79559c128fe3caa772123c1ee1de760426c781f12b771f2742d0442e28a59e094350f1e1493e731095bbb59383b9956e140f82d6d04268871665853980e7e4233d561229d36544103c7dc06e60688c0e2da6806e70a00c421a073f6731)
(br 118
(k 8 14 0x2150ca96716c438533ca821334a87321d93f052ae27887c5bc559d03e22957053b399ab8211f1556f15674bec29052aea76f1427f0cc85bcab3a7ea5389e33a0ea426606aa8f88f86710ac8341890d9c730962c84cdf4d43643c48b61887b2366c9170a421215dbd3a0cdbdf41f14e8f9a857992162c7d0f9176495ac3e8181f430e5743c42ace83a8f86b8cfade29210bf0e1e3c88c750f3955626bf9089a2caddf5062a87c0ff5b96407992a3ebca1adeea4a0211872629f8bedafe109acb6431fc290e45251b11)
(br 134
(k 7 12 0x349ed60df7b2a1a4749a777f274fa1a4584a9ed6419562595115fc134a5bd3a9e220211906423fb580d1d412708a2208822236f4f25c015188ca88a6f1074536e08a78454d1181bfa0c6c13e747458959bef426b78ac0f019f5fc030d2935)
(k 8 13 0x862c256127b5848ee4d0985207f9d4063a4780c42d1ca8229e098fdfd35bc03279aeec215ac242210c9ea11125611b36412868e68b1cda472fe67a765504614a89a394f1044d217f0eac20d0ea1a4d6f25110115c031f118456082069adf4e3a83e31a529d2c4de2909adf4e308ac873a0a536030d26d849b3b958f88f897174863e1a0966d849b0e8ee13297f7d350fc019a8241b078ae067ece1fdcc438510c241f40d34e67e420d80626809f91e9b075364d1f704c1f4d036709a85035b4131))))))
(br 159
(br 117
(k 8 15 0x1339cb8420f8dd8aa3ea0ec43e2be4780c05210751f760109b78963703ce86e524e0136f030512844070042663acb78a8b86a110a8be6d0444c1a8547c53b769e16ce5fc6d0710a39432d9b8791e50a5c42175941825b7ac88f595d99a78972a0d04f29971dd42866e08666be0d2c838487f3303e4f3310cdc440f9b8350621a78ab28ce328cec74d3b8b6db2a369a8216ca550c244f16c0c0943850dc132ec0ccc01b38c6371f1593931)
(br 126
(br 160
(k 6 9 0x3f75904423da3d9c3fb71046735104ce720e7aced47b3884fc0fd7bdacf0a060496c679512ace72274fd48f953f4f07737852142672109ae8f850943)
(k 8 14 0xef6fa71bdf4ef21804c33a3845b1f81bf8fe4f51a549527b3808ce4f970450c7c47f19c9f2e3f8029e431129094250d308cf2a01895ac250a4e96f031100e2203b38a8b89e851c3ae172192f36ce211bdae2151a08cf07e2c7c47d0f948e576a3c47a7fa7cc9ca42a1a3e2dbdac244f338842a4584dc2b093c25ac151ae7ca7005f4071f1031b4ee5f4305a5f1f15387e3e0fd9e3e22937bea753c443c0f8a49b06de9422fb2787c7ec44149085201be8fa29217f3565))
(br 81
(k 7 15 0x10cdc7f4b11006ee10c79548f2a877b401842c20a03504d6218f2a875bc05a080ed60390ce8108682874a49c1c888221a844b5fc1d13a225a154f07d6f4e8a4441c1dd0c44dc3c06b594621370a88f6f4e8a4b4240fe84e617d6e15643f0247e5b1e0834e20beaf85a079d770e988222d90c5406a2a74310d53ef40f72286a9e525a0750c1d5b6365)
(br 90
(br 158
(k 6 11 0x28dae610450a4f4313c041f9cdaa92308280d678f270489e399651ece1ec2686221e11e1a0723f1d9c63a687b73638fc340ec61281f871fc7888b8450c28a3e9a13ef47d450d65)
(k 8 15 0x479fd48db2a1f8e4eba94acb9ac8f09c0d041ff2782e2c7b2c934091c9953d2a2d654c4790d810e40f730280a3f078263c2e65d5087023ca78294f3f9c80681058b8161f84d3c3c440587d9c0284ae681017559c0521971421682219941e226e14af40f451cc12272123c0a0f30c4a2e5a83425ac823f90e1e1fd141fd15341a062e229623c3a823f27c060a0e8b2c30a6346f2e721342dcc806e61a130500cfc5c4103e29221ac9b80d5947874fcc4374695d958c07cfb16c3090ceae2d310d63109c85cd4218ac89a3a5535086da018f6be1e171107))
(br 171
(k 7 15 0x86e5086238a3875c027f1ae016fd7282b7a9f9e70ce8117fa901c4f2188948c7151c81a6105148e5155f17086be22510c2fca850de6d1e123f87e6127968032f888382111370f05cee494790a0e00ddc2905a49b883853992ad939148cf952d406723f5f63312f4520850a628a0f9b8831f338a87233a16540d156365)
(k 7 12 0x357f0443a860de5c2521889490661038f67f5f1840e522e419846e0709184114f6233a29071b8786e28c44ce2aca338e4133d8e43f368e5fcbdc3f1ca787e851c8187286620e50b160788870cb9fc9c0508a18e183309fc5ea47f044120e039bce87f1bcb80e6a2188672038b8894835070e6ce3ba19b9885a3765d5))))))
(br 165
(br 117
(br 60
(k 7 10 0x1b81c772b5d81201b697443958dddd7cc0bb98ee422e90c43210900868da5d3b8ba6d3baf98ee5f5b23cee1d2a86ecb82479dc2f1d2a99436e46d1cc42ba0a4dc6b109581c242f03854053e415054060a188ac13371d4be1b1e086ea1a70dd80c74158067c8603550346eee0257c47277650fd)
(br 78
(k 6 10 0x31deb2887092e9b41bda1742dda0253e41fe0f32b01c772b32be8153f123cc69d7cbb0685e152b188166e079d01c773729)
(br 33
(k 7 11 0x1b4021b848beba049b4ba0b9dc7b6d2ebfb8da033be88da5d00dddbfd7cc77369742976808ba37094f91dc42bb0dc4c133b8096a5d090fd0be291f013da29bd19496379d29d7a7d4f902ee62110c24023ea9cbc5bc028953e772110c247701d10d)
(k 8 12 0x4f815741208574121c8087e81cd0874aa6517757041f5dbb437445d00db4857717aca2904d76031dcae74655f5b0ca29bd0f8433a1a328d1bd53f68078fd38092e8fbeaf8ba0900948623703cea7c9da538eefabe290742b1bbbce8aed165d56ff063bd6500c260980d6ca705df70457dea9c657d0d174131f40d6c2e85df7047d5386ea8afbd014ab4e1747d7a2b01be87eb78ba030dc4cee77adcea1a52174565e4b0a8771f379d2f1))))
(br 187
(k 8 14 0x5c8d6690d2e486c239904433f02bf8137342904493b9a5b27e0182988fa79830624f8dee61a82098b6b74f86862060a308cad9313f6321cee1d1bcfa3ef39727d8b0d0774173034ee7e057f1f60d2c5f899da1569cac0607e136f0fd7e3caa3e00c14ca521a0f82d2f0e32bb4162e948055b034d07c0f88f9580c18afa742c9729773727cd925048ee7e2e93b4239a2c740d01a483e29d5513e56ec1773507)
(br 152
(k 8 14 0x1698801ab05704b63e223cab4e1f10bc748f0eea8030104afc091f86d580209b71d4750d4382f751dc1ed0ac870a93eaac7cfc363c188586e066aaac09b72d95bb80600cde9d557c189a4fcda090bc046d04ea831035a4fcd70918c06ac9b018ad7a630c42d6d241dcadfc1f0d26c6d03154ee3bde95877b70b2d0b66200868a81a069ddfd2c2b0196a030f71d492553bc08ea553b8f82cde740d0ad7b4218cba09adafc0c14369583f869f90ab60618c3405244d438736d2ec560f3099f86c780069cad7a1aaa11eea1a2b80da78d631d6f)
(br 145
(k 7 11 0x8a873d9f8f6da5fcf8da07c8981d329fdf84543b684c0e9fa7eff9dbc1b984fc45439edb754251f90e03bdb6e08e69f1293e30b9978ab9f376b1aaab3f2dc26169f86ee6da4389fc76f2acdefc0ff5a8870e87fad4f6de39ea81feb5ab6185)
(br 124
(k 7 12 0xb707eb08fc025b2f16c262a9907f529907e1a06828a8b6ab074012d8fce61ade074833e86b7a7a97b1865150545e479557c068ab2e0807346c251df946e65e3e6de0a942732f0348acbaace0995617b7df828c7ea5e251f703fc0c86de1fa8ead840d0197c034935c86a3655b85)
(br 173
(k 7 13 0x1a2a04852c2010240607e80a6539b9c340d036100b789b093680c9701b0807059c090062fda16102470b7b096f94612debc28c2010f98124c80f162f610bc05bc47cf8c20173264078b17c10042f61ab6b)
(k 8 11 0x6b98b8a80edb9787e2a1943ee0ecf83a65b72f4f563028f9daac23ee9f2f05c022ace174b67255cf82d9bcfe189fc11840273b727f54bdac2d1141c150d1fc0d15990dcbd01c7c454035bdf43a5e0a65e658c035bd84ba2e9b65c860565c612799b6844a97aa185f32b1d1adc280a550e826479f8041dbf23c0a550ef3b791e550e8a30547874aa3e7820fc151e178eeab381a0b8a83e23e874bd8c608be4d39b797802068145c559c029b8e6d52f6ba503)))))))
(br 171
(br 145
(k 7 11 0x5e17c80eeb3e0393c4f03ba929cc05ea225ec207096229e720200dfc14915bd3c08f791401d0806fe692b2f04c45032d304da16818920f8aa8fa22be0e6a05a82da7300d6e4f208ab5f1cc0d9cfcb7018bf0196f599c374f393110d6e18942568225cdc0e316708c5623dccddac330d5d47d8b4c80715b388d7c07199c856592d4f09)
(br 155
(k 7 11 0x16a5d2ad0c652b670be5ca9e1779486a3850bae56728e14e52ea8c7d14c7a79fa856b50fed7465432142eb7a7c7af88072b1c36a9b384ad9cd78535d1e9e4a3857431b525462499b1ae6b372b41)
(br 140
(k 7 10 0x428457d2d7911879850310843231b28543211cb0a4288c840c3ebc89f67036163c2e28e140cbc1434b090afe219181b77dfc440c9d3e8a4692d2135044ce07d4a220635c34ee4a2303566617915)
(br 160
(k 8 14 0x2dc2a1cc56cc16ca8e53c4f179d22ace36a3c0a4f01339292fb180b9cf4a3c07f935bd3a0ace169340e1d0767495459497e14390293c1f13eb194e492fa752a2f67a50311e052d0c30a77d9a487b74ac96692bef25991e176d00601df0bd5d62e0a36b9403164577e14130196eda725982e0a019c9482d1cb6ce8dabe4603dc7fc15198fc866030a8f86616146e5030502a39235900b7d5e819985e3ade5a846b200fa5dc03335f0dcc61b872c6de22f58c162a3ad0a3f2630581a4a08660b77c33c7350e50196a2f1d520b85b3a55a4ec8281b904da031ff6c96829378b8521)
(br 170
(k 8 13 0x111281a464798c0c72cf8230d8f044ce17e8734af221794958406bc88c5c16a798e4e9118b81b7872f59cace8503491fd42691748c1f125145f24a7684d2066a128a4923908c11ef8e639a56f24b187f032f898aa12500e94255294839034911010696711ecf4a0634a84948f230ce0630bca48ce8574acc2528615857c54752a82a0ab798029e66b9fce5643a164aac215bfaf8c60b4941)
(k 7 11 0xa1fc4a420144a42066a19c0c5aab8c372bd79150962211828662d0388cb330929a82a00928e5050562267318081803308abc80230f5802610fd2f9b47f18c040d0524e4018880606948e50363c84f24790c8c8f1181b7828f20308d66615f0448f032cc0305236f1517))))))
(br 177
(br 155
(br 117
(k 7 14 0x5505c024307998570e07ea7ed4330eaad748703d36677614ad44c07c576aaa1f41c1629335f03bda2b26c565abb536011f71ac029e43e506b371f14e1af4340700852218870cdc9f0b97c18d7af43f43d6402b7a9d9b0d05c42435965)
(br 145
(k 6 8 0x134d956c10701f84e71b5bdaa2a96704c12fd5c3942eb28754132f965bd836a0dc9ed61517d0c6083eeb21fa0a87c83f075f3133)
(k 8 13 0x6d01b436a0140717e5c105c6e2f01f047c03964c4d650af4ba45854c40d431f3305c660d463ce32ea803babe87dbc25bae086526b8fb46d21ba998fb8ca35804cc06b7882f289a87038560701df4331f0dab21042e60bda402e1a12843bce0c45f43aa1fd83bda0280d9da19bc121d7a59034adc21d6f03431371a4b4692fab0049fb54d8010de1334118456e100803d602994e100f396a0a80f5b783a052c9970400b7c3e4da5f056de00e086d588b6b0093dc2153325)))
(br 163
(k 7 13 0x2a1288c0719818da630a82bce36d58066692721c8662311006236f151704d1180ea41423952acfc721f83803731f8e4ccc15588d3a0e5642e06ad4460ade331cd2454c4110ccfc0199928220392ba8033300c1dcc2b2d4f60e36aec0666722ac667e1678cf619a1eece44a13150f)
(br 160
(k 8 15 0xa00c14841db1e210d26dda8f5f818296a01d5879f839978e7a42313d704423cb98731513056fcbf0981828b80f3da491f7a3087ac213c8b8eb9d1c85a4ded275240c143f42a1819afc28be13392ac667e1ec2077057e47acc7b2f01f7c12cafc065a13d70576bf1508406238b05c705f82118cf1c0ff93e64f5812d458285b672a2c9861402a661e3c62766c3a8205705e460a7a9857e4a8fe819c80a82874158f6f0143a5d934bf1f82254b40e15ab23c9e1f70e4be0615333f5d)
(k 8 17 0x8a0788f91e9f213c88c459872e529ad3d704e62109afc0c5dae834060185c2d41aee0984174748b4a308ba1e23e251748c0d072bb82349fefcc106b0bc82d175bc704262945dcce50b9fefcc206de5e00c46ba309c85fd2f188409b78340c0d2317290841081b69466900cbd84213c8bf6f0317490944679650503792b08064301cac8ada5e118613321650d560af8d573033567c43aff5b090e309bc568a115f41db43cd406e7e15886df3e1f7e0f2230d05078b9be52829657e60af8be0283e238f6f2f5d15))))
(k 8 14 0x850fd740bc7709ef9c818c24f17f3e13f14fc443d0c3283cfc2cafa14110f61251503903430e46d650fe7e50b097928bf3b9f879a85e10a1803b3108b988bf0fd1e473036d194fc358467dd675f6886620bc0c4a52518f3d692c20199445b650cc4843ac1f2c2030d611611f808bcbaac884341116dfb7817a8b5bc44c61890e082510b0998b8282a0850cc412b58256f19888b82e2697a9821e5bc52b27500d258c2492b58795281adf3ace62e4ade01aad2444bc095d43f15182fa75071d64a3f4f110f01))))))
(br 216
(br 60
(br 124
(k 8 13 0x81125a4251c8fe5c81125a5044901194920a2a924130f13d94d4248142e3fe00d446a05cf01a7e00d145cb6ca622f80d7501aea8d6f2f938130500a49958c6c9f8311cac8c24749028ce2d1caa9a83952028c272069f9386999168b67292478b6921f8b9557ca90d5525f29930c2ecb6b2ab52728e1b4267216a6416d4a149e0fbd1a7b9f826610b42d68c686828d75935d0a23a7bf80d3f9b35653b092025d00409816cc8d55c2b0938bb2b8c372bd4903426cab62485c0d439522d894cee6b21050adee2b8f2485c7fc07f9cc2eb24908e3c4686a1dd53f40d654715)
(br 184
(br 117
(k 7 11 0x264f8156c4313a3852bd0f8486a050a86e1509a70bc2f32ad821050a8b85e399a8551c21c28e6ce219084e183518ad86543194d4628e5d05c158f14554ca13d609cb62ec2af82f477b1281f59479942f55092b12c04ccc0ade2a154e6425e026598d7a0302b7a561b94837290182a2f2b1f77)
(k 8 13 0x541709c340e060bc34470725033471f866a21385c142701c1a8e1715030262a30c2831331541cfc07090f184274703c8e020a81c152b0925670bc2d85c14612d84c9c0c3297d84b632bb92b184e0917d85133291860a04a8e78aa3703e6a1713998fa0f16069dd941ba890a733181d3dc0fc7ccc3f269cc1c432d9bec87d2147cdc051b83c5988d945944e61a05c7d340e0fbb9028b1f48b1fd9cf01c07459cc7d541f0ac341f77652f21))
(br 164
(br 187
(k 8 14 0x1f2f124ee761dc7c1c1181df4291781a766c9b45e0eea1785eb2e6178ec7d0713457072f50bc0ee6920eca40e0a01d1ddd3f4771241e5a439b40a1cd1d6457493b838ff85a03d7c5a05ee7fa75dd6f07156be2d205ccbd54291c21a6103b38c42910c06c22f8be736fe1271d5de03ab87b21dd49a3fa131f0a41f077d47333848a3b8f8452fb40978092b38434ee761149efe0f2d65)
(br 152
(k 6 10 0x660c4ccbec7f35c0feb940cc4cc7c7f168ff8333f049736701066cfaf020fc12119cd59c22d81c285ea2e948c4e1cfcd3875cec5d049640a14a480fcf5597)
(br 166
(k 6 9 0xfecc01674a81e65cd194cf32d98dacfae1844309930ca1fd07b09b59c772acee5230b8486034938406cab70a028850f17ed564fb395500915854c846739e1b59c2347654f)
(k 8 14 0x5a07b31b43f90ccd1c0c47f5cc9e02ce07f0d0393d98aa21b94cc73271780a429998b3ee802613284e3f80524734713d96cc476b89272a380b39290a0ccee8601e519d0afe33eb8096797334016bb381f6328f97fc2623bef58fe0bc0e8e0943855f108efed700928ce3bad9ca0201f341945ea8f9a038485eab70a86188e68efe23936132fba37424098e564aa774732a7918122da786d492a80117ac9199e55871541d9c4093d9409cf80d544f772d0f))))
(br 134
(k 7 10 0x430bc140217ee85e00a38975f16e849184e13804a43b93a48ce1210ab2867f19c051c940ee737d014701f614be93cb84d3988afa9fa40e781a3a5e421782421271762cb7908bc04115bcfece2a1e12e120a03a8e7e378359c040d5a9da492acd877c686b3ca40f927c2b763a4e0a4bec0328fbcba3f26316a1d09975b41)
(br 214
(br 74
(k 7 10 0xa01510242e5d009782f630023151074bd9e940513c2402970050a672f25002a209ead9e5532874bc84198742497050662d6701084020eb385a7e4e0c201b50a61eac5d1d2f410cd3f00dc30a9f61deac77850be50a3a5e2085e6585953b)
(k 8 14 0x1e5e18a5403ec4cc09550021e5a35c9c626ea210e43c64fa14e61e032fdd19e0227364c463063c6036709c84be940901a42158359c7e4e2a98c5a020e50a23b9b38667e620240293cf0e8012b49aa97a08aa8d4a82b06aa979d821930345a3703c4b0a632718c5a49908281e2103cb4c602254d91f909384921059710a4633878ce0662046256f6303e1413edf4a2507e78060f55671df22137a4495d868936a4543b788a877d212f1f52a76148ce620b59c04010a43ace189f938ec912f410fb))
(br 74
(br 166
(k 6 9 0x1c21527db0d2a348c4cc2f0d3869514685592f390fc0b32027b4547418514b4ee232ec592b1d65)
(k 8 14 0x85271a52e0a16c869e28b3988c6692f05dc203ad4ee9fa01d9cccca4299c745402cbb5c6717015ae970245eac634b8be8c008120e2a31a14bd0c4f31a5c02b789c59092380aca2a28c863a5ebe2460a98c55ada785e158ab3832adb185e1981c3a2ace063488e651502a3a5e474a0b80463431780e239bd3f403b7998eeca2a0acb928021b8480b2e0b90c335109a9fa1d198283a7689cccfcc45a8fab23a5e421383f272dd182a630102a3a5e0a87fc151d2a5466587cfcccc431318565c7721d5431014027e253305e72151d6941))
(k 8 14 0xdd2e16a0854510ae28a216a09622ade19a4f39a7d9b8547327a89ba41a934764c4189b843872f589bc439dc54771a9fa16883621b81ee3b2dbd01f9601886c45a01a4ed201418d163baa500462251fa0b7841189b80a3b18906c4418d1f330546f21c7cbc151dd88e89e690844f43331b8128259c3f212702cb80ff93908052e00856032d694101c41108bdd22036905ee43871f2f55)))))))
(br 36
(br 100
(k 8 15 0x168166e048165c05988ca07258280544af5399e655720744bc29fa4b74f939785f6627cbd9e9447085dc26028240204cb87727048049f853397f18ee5f5b8d12fef304265f3bab87d928c6bb0382f2e038080e6319c3f21972729c371697d1ba22049fa0a3f32ab98818ee2897c1cd15396e1f65a5684204b3c09783a961e1955c0500a5c3731004ba5e166ca1407168dd452e1740216572f810b4d15c9b9725f5a4618d5c1b9285ace9719eae5f020e814025b4b4112a1dc13762b2fd85955c57e892b1aa7005653f5194bc6595578115f622f95eeba21785f9eae2d0b3b)
(br 90
(k 8 14 0x2805d51e409a43feb3339291e178d5d43505b3878aef24102cf203fc2fd157858fd8e8210b0e85f2cda85e3a4a0142c2f1d233cc18467909a06168788cf3a20995423bb00113250543dd43eef47915d1a06118b7034d8f08d64ef0b43fc01da8b6343cf48076aae920bed4462481e410ff2d0120181178ce6a0eaa4681c16c0e35062a2df8c825e3b4e23cb5490925a2359a712cb515cb09ace2301e31594784a7907ba96de805214380a464b014625a014030e2d119790e23150b17e4d10dd56e5e1545009369fe83fd769208c4acee959077d)
(br 140
(k 6 9 0x5d9d85415b968bc82a2f03b722cab8bf688e9de34ee0c0b4d43dc810745477960d4ecad1653e77019a96a28614508a625a4d84c492d3b797d)
(br 170
(k 8 13 0x2a9fc817a2570b176d78231dd881fda49d10b1d1a2422497c945f16b73da46688595768af8ab54ab83b73da77060c42ace03a3ee9fed0c57c92422497c945a8beb233f19da3eaae2fe896e5a553b1962fe8954843707744aace058ecb43c1d1a9a3022f9255caa834e2ed644d8add51e5881cd15891ac9060fba7c25108eec42c751c158568aea08c2c8b1e1061c0e0391acaf88a01c84829fa138c2096723d088e3a5999c822a3bcb2bb2143497d)
(br 160
(k 8 12 0x2cf21b9fc8d157858e8af058f31b9676924370aaf806874d9de37445ca357c155b80fb42080e3524b4070569410af85bda06124d552761dd7c2d0fb85406928201fb42d4904c0ebef2af4e3b85ab21d0542c8ae59143b859b88a1a9d81c6e9e60ee162b628e1672c230b2289a773b00c1ee0b3703af94a0f208ce11764511fab90838358d0838e390126d358554ab9d8826e10802096714eb20b01ad96a4be80ffed1088e461da490b15124d4ec0b6b42d358538c09851244c153f670fbd)
(k 8 12 0xf224824ee0c6d01824233c86a768e2ec0c353b055e524011a8ec30c28a87de8bd059152c6e618d4ec2383eec6e2afa10476da61048033cd39f57c1d859e43c371e454768e538823b3cdc9f401d3906f2ae9225c252143c541d3b0b08e3a0543ef52c319280fb3ea497cee0c2f92439473b03ac22af36352056e4151dde83ce7d39695411af9250e092f22a2f924ee0d5c0ad0874a72d0ed55ff4058e8f22f97292770616854833bbdb169))))))
(br 48
(br 140
(k 8 11 0x2d863ad2703f5a0a3503efa17c083e0e97c181a7716d68ce184a4b4d494052625b5a0a4b4d43c1495c0a5e028fa198b4a4c4e9078560d270a43e0a5f5a0f8160c0f978d14694969a9083e18aec092d958e8fa10b2a3aaf0226c3dc3e068840d672dda22dc696949a81dd165ae42c8e83ed5c1d3b8fc19d80d051b47e3913814391f89e6afa5a228348e3188b66b63d9141ace2a16e23ac8eab88ab12b8b66d2d7d3b79)
(br 100
(br 166
(k 6 10 0xb11985a2f810fa0a134be7e3b93416c4688ed78595b8e978b42c028ee05218d0144721338b47fc2d3335)
(k 8 14 0x27e8ce66161440acf5a4b00167333501d5b3107e622f0107e66770e93ee8198b42c2d19d68283b9b859f840ab49c2403189a4124f32c82cb802168280a01335109a75d10f87d0b258e9791a1f2bcfa2d1ff38c1381c680e2d58be8ee3e666a420080216ad02e4e0504302123aa3404cc670ac77cd21084ce12109a421090b82cb87756a07443e058e9785e1ff0eade23c687cccd4940702f75870382f75774fd0041213bb9981635004ccb42d1a8be03baa7e83f31008be1266ce0e459752f1d0f))
(br 90
(br 112
(k 5 8 0x660a3104e010b0c44ec6821381a0b25078a8bb1043eea2ef18584a41571a23e25832f)
(br 126
(k 6 11 0x58780b1ae5909061c311a8940ba68b4350ff41fe4e3167030784db11f04e350d0ba01034d41a700cb21a83914339a8f80a20944c441010b7d)
(br 196
(k 7 9 0x6a6306a6227dd0ce6af2034541f2f0058c1f9382402ce4a1a8bc3c21c2cdc0f0af0e7d07351154e87418870b03915f445be91eb5831f2f2105e4b1a9e4341a818fa169a0b6012f0b8741)
(k 8 13 0x1e400c38581c07f4807f480895cd644300e421201df40417b0804416d1040d51909f803b32085e251f82486ac12d998c013fa087e971d3025e42e64e921e6ccc604908b816790381f543858f2b23e83f4828338b8c71e338840307a8a49380731a485c042510e2e42790420e63510500efaa70faa242059443cf26253a0d5a23a14ce1617e16ce1e2a062b34e43859e5047fc0b80e0a5925244070d4170e1e00892597302a3c94f2ce01c94f2c618826a4d381cd443af90ee602e1c4947d3a68b51f832f214fd))))
(br 170
(br 112
(k 6 12 0x770b04d3dbe9d42c3b01aba0c20e58392685a0f44ae9e60ec7cc5907d76ef7b0bb1472e41605e8882e301aba497207e888ee3018721541572c4ae3d8584721831fed)
(k 8 13 0x38dda21c5a1eeb4e114841e3b20dc90eae3f85cbe01a4843aca380e00a2a490905f4085dec44381b060681d0ee64d2109b1e83da07d9c43a9cefa223cef063e572123c0b77415f017a221cb2424157494fd0ae1657c92fa762492883249db180d5f268b64724be8be49831248e4a0f670e63f3df180c1e2c69c0bd12b87d89a76c19d84ded0168f3b5f0348f5f23c18f80726a1d1c5a83e0eea43c7887472dacaf81ee0b038ae8a92fa4265ac43fdaf8f95c588b203d1a712596af0215cec1eecb1dc7cd44917ddc0b6ea59615f870b41a1))
(br 160
(k 8 13 0x345d42db90b6343b20ab83721079041aaa55cee84b146882ae137b47ccced2f8974103eb411d04cc4d3b9d9ac69c61f17c0c7741574fd15c66370a216670f01e33344542d061ced17c07ed23818a7058540ece2d0f03fe6e65ab92f023b85a0c88ee208847692078ec372102d057c1db380e420dc2d051c059081ee1f11c2d9c458d4841c2a1a854ee841f40842415703dc0e2f8f9a83f670fc8467008fd042ccdf4d11655c3b08567d11655c54492f968ff823e887c5415574fd790763b4e42a8219d06055c3f07e8e631da081e2a1612457ed15791d)
(k 8 14 0xcc3a090ec3327076ce28908baf835030546a4a18455e47d1aa54ed2419c2cf22a2147fc66a2169a8780b3b1b504061d84815251424e823b5f03e4a0f92eae0085a08ed1ca70eee4fa1290476ae920f8b41b8b49c023b0b258783a1f0823fe2d25ccc4115a7041270a8ed7c25208fa7692439dc3b330e87866970a8951f8e9da3858493b8300c3311c75041d0f4bb1a9083222d03a8203284471d79570741d85477b4be3e0543c0a85a08ec5a0e87615ed2f8fbfe8590b81457494fd04779151e449833ba110402051d8560b8748998791d80c9c150050457059da482a1e07e16793b471db169))))))
(br 24
(br 100
(br 164
(k 7 11 0x23846075d0bc340bdf53f41d81df42d1ffab0bc5a099de7ac82513d9a779e688eaae1dbea7e82825bea7e8762dcf7708afa5713f442fb409799616e1b62fa17dcb440323ab9db2810d88fa9c0190d9c651dc9c7747217d33)
(k 8 13 0x372705a0a373106e4e0bafc14872e438ba776ae8b3c65ac61cb721ae8e97805b11782f1d57169d86e00c146e430ccfcc4a5108ba59439dd3f4431d2f1a25dab8e83fb116999dafc80f8500c5c3f545b38dd030b43cfc07e43b295270124a05cdc84165c1387e970537344b5044a9955c952d3b1f4ae104424e011064c779e2bb28b1a71d2f810741d2701a4e06b38283ab60849c370682cb807d1974024090e78ae3a5e96364246711873371686e2d8b16c87b2420a03f64fc09012172305c8b3121059709a77d106cf4828044e439e115f572d1652fad))
(br 90
(br 68
(k 7 14 0x2a2d07cbc61019385c790033e1528cce86160083ef4569b8f9424b09c121700d985e1567451e42f810ce2a2fad1a83ba86241258a705989681231024d41c11859aadd1f659020e2dc84ce8a5eb22092c5398968418b6e8cf025e1748c2385c383e1a2b1e409e5961a8551594511381402431460404b389d2c0c40d6a3e10a284767073533)
(k 8 17 0x16e4e4301ff9657579aba25e5795c250787f8a9e4d10bc2b96344548f34474bc7e0c56a295c033c81e0ac79951746441aba874470480409821270280536b4963503004751fe83fc7507fb7bb3802092ff2303a1609d692c6a1f5e268341d0f0f8965d84c1fe2a4679cb07c060f00a2a4b233ce881a4d0941ece4b01ace2a098621500bab187dde89a1348807bf7c889a2daf2bc78572308c5a26b204c9b5e002069a0f89d88270303c888f3031288c82ae661d0353cb3c7985a0e97d883ca8808824e1981cd75c039fe8f3de575b55a7))
(br 140
(k 8 13 0x3b572e4af063449e64a1182a4f3d108d542307dd89d86e311dc08632708c060a2c8ee1e169186e0fb033108c56b406828b44de5963a27608ef60dcb0374455e4238359c1fd1c840d3681a8ece76078031dcd876fe228ec3ebc30a78ef44b4d6f40bc8a77af1140dedd1ad00dd115799115c16818ad361d8763fa796de937960064f0f2d0efc659210841ebe8a6a1b8b42796deb2c2d45ad32c8a114d4b409d881f64f32d3b797d)
(br 95
(k 8 13 0x3c1221c1f753bd381f337d272ecb62a0ee4e159108cf2ab0545cb201905dcab4e1fe87c1e1708482ee5904e1635337db1087479dcab4e2bc89385bab0b94f1e771569114214310f4e2083e440fda8865d0708515f684151709446538b6237d3508e4ca741590130a06e16bb43939090e15671f49330c3a05063c10617a2579118c834eee41a9d54bc5968835331f0bc23432dc23151e44687563c8b86e11e890e791f1695e3c5b85bb83e791180d669c0b3c91421b3886420e034465e1099c1d64410545ecf1e20bb83f20858424135337d31)
(br 85
(k 8 12 0x14e23858770653bc882011e4a20b69d22824e09c87178f3a874542d2b9d9225112c142d2703f1e750e8a855833b7fd691067606bc9043686918aa1d03104833b091ec350ac9db4121e06a4241330a82a4d3b47b11a2571d05415b16883315268664f014da8615751f1684d3b01abd380a3f5b90c23150ec0f2d810fc168188c16b46b7a623442c075d92d5c211a216571d3f903b672858c0e8799096a7f23f0621d640d8f1350e0706ba8aeb11d0740e8755a70ae49e8ac9a2ea5d8363c0755912f)
(br 135
(k 8 12 0x1fca9c419e47df47d5703b0ad38777b961d8547caed20ee2a750ec82af4e0d534a215bd0a2b23b10b5a0b37104ccb3428abe9887f20fc18ea1d2ad387b4385a3c04806042e68a7e84110cf80f3c42a180e8565f4bc3e8fe4f2831f2a906ae008ec2a0fbfeb487d59104030390e787dcb10617a21b8d55a831fa120d54688595c573f953a0c74bc6586e151f1655e9c151bde8d165ba80eee5985ece65a0ac8cdf4c53cc132ec347b870ec5e4608ef5220366c56fa04a6dbd3e9dbcba8793b00cbd5420d3a4435062ce410b7d330848a1f4848256ee2592a393b20c430b2f1db1)
(k 6 9 0x1692cf23a854a72d691dc1dbb09cdc133bc9d886710e79221bd387c0f4255086163f9538e978b91d4663f4e1b8543b826b46a5b7a0ec5ab203ab416ee337d31)))))))
(br 100
(br 164
(k 7 11 0x492d7d124fba217f99676028f892ae2e8340739ac81a47490bc764b0508a96eefa9fa1283c3b80604bc13df5a23fe3ec09688e42e1abc3923ab8bcef3c7f313c13457d1141a0690979725fab972571fb16c5a6711c85f4ed948d03dc4f31fb1f2369c4f80c86ce328924e47217d33)
(br 134
(k 6 9 0x288a039e3e84396571d0251f909380921059715c5a9141a42fa3b842ba01cf15c74bc06b381d6701162fa576781a3a4e779d4ae4be78aecb1d5b41)
(br 184
(k 6 10 0x1f8944b9099c143f459b20073f45441c2147e1e429190a3f213114e4205c865c14dc098244a3f013454e7d0529cfa4e5a1a2cb666882c367a414026c93e780d2765212f)
(br 94
(k 7 12 0x218e44299c0c57a9c337d0321908287d333f07e4e12862099dcdc84165cd11f49fa6e2d410cf46211a2063adbafc8c2172e96e021dc9c0243022fcef0e26afcefa29fa1de1cba3a5e098571d4104c941d0b4ccfc3aaeec55e5bab8b414b72f3b)
(k 7 12 0x1d9f43b7f318c772f1fcc3f676ca06e0a3f214b9045e03a6f70b97fd883ed96769fa2c4ae762f07fe6e0284ec41f988ecb4ce9c41344bc00a5c823b8d7f35e8a22f1dacc2f210bd043b208be4c8d0ceed9df44117876208ee5e3bab0bc823bef4b875fcc10cb86e8233884825e17e5045e76faae0b5446e1d805042d1b8296ed12f06e02c68b54516d933014762f1da781)))))
(br 68
(br 90
(k 8 15 0x1d4427029788a2b1504e2fb50687e271a814029a40ab46a0e06124b36a0f82a010b8707e09ad1a83878c2875a96415a5184120ac3878b609309641c0d2581c353301251140e0681c0c2b0d4028a408d4b20e4b6603d641fb3fd8188325bd0381fe7b2c8cc2cb419838ac138f024024768ac8ca8f00412b25fe460667e4e018242e0a0380722998080e0aa220c7cd1005ec01870b2041c68d692c168a5e038ccae288beb43f178598866cb0f8924b19a28454911ccc1cd48426861008ac384e01330b41)
(br 140
(k 6 9 0xbc7605514154f1842d2b3b0bc7702ae2787c0f918a845212f16d682d030b4ad362366c3dc9bcb26c7c0193cb4ce06856592d214535)
(br 95
(k 7 12 0x161f2b866410fe666a03d9c2b059190454104d73d52776208eb4233521c461601eeb34e1f07ece410b370b659048fd9c3f0587f5a2b9a908386a150fcb541573b082ae1f858c26a666202d9cb510c432107228825b909581f439583f6a03485146720476420f421088a2b67177500c4515b38f6b501c1a2b452102d05242d50e0d2721204870b412d4460d678f2f)
(k 8 13 0x586e2cc983b776247874bc3ba069c6d10c7eee162c9deb477353115c1532e9c3f1dc542c415700eb233353119c50858ad720f9754781f23a5e2b8bb418363c3a5e1787e6e3b8aa9c37ad1a8661d57314f32edde5d8ac23594f92ec3159d117618ba8584131591dcadbfc3b858763b7200d350e770ed3e031d0f9b1470165a05ab833350ce1e2a3b06a3b4f018573c1dc1876150ba9b10b42da70cfc6039090454ac9dab83f67598842d68a08582d0f10d685aa73441d96453531042412d41a45670fb21482211c60e452fc2d9d3e40b0181645915b21c1a7b472f49))))
(br 88
(k 7 11 0x24c09ed02a3e8e4924c151da387e510081477da5d95525a4370c64e0182d69e41f118ce6891d69a2f22a06136b388f460ccb03df45e4ed94371686e079686e1f7020148e49670dc5a42049444715230851fb39b854d11fca9cb43eb43f0721e6e248a85988795fd07bb2d5e08c54010035a0b030788ebc634b96a0d150fb1fb1342a0ac18675e1183cf25a16846795155a76f)
(br 64
(br 90
(k 8 13 0x34d03834070844b6a790dc5e172949c0c073c80ff4d2dc4c0dfd414184b6069a5a8985e310d8f04c1a3d8bfc8d6406b8c1f64a5991ace2d030b43c0096bc82f0d00cb505242308cdc0d2f02403271a96802811781ee0fd83df74d41d54188184c1a039351c030990a410d134269f24e1340907c79b387c807fb38185a1e13804012b9f8d505241301c9a138c44dbdfa4cc468cc141399a082763012018d2b99a89a25e0b6071a83151d)
(br 160
(k 7 12 0xb2333b95e26ab83e574f3344dfe3b87cd8a38e33d9c83767c895c66a2039221a23752dc0d9101968ea334780d37b40d3d96a071e40e23ab034462eea118363c0d0bd48246b20587c4157775f344912d1a2820b564ec41335749)
(br 170
(k 6 11 0x6e4781c41770696e3a8e00c144d5aafc1aea06c79541f036c5a23bda0340eea06c79621580d6cb73d85bb9557c0fb13e41f603b513e48ef60d49)
(k 8 13 0x6e07d4164e09ed02c570fadaf8151f0dc663b57470061dbcaba48492d07633470ed7c0301476f292ae03a771a151f02a161f16876aaffad23698421208683b7e029340c2302e43933b0908c772a938437080cec2a2ebe04e4c6d04f68eebe1e0585fe1c82f456c0f01ad2827925552cf20c1679693b4f9034c2663abb5de0543c823092c2a062180cee343ed2406a08dc104422b6ff0593998562a498ee56793b06a66370a8f2339a9de782880998543f03b1a82150fc2a16793b6947b1))))
(br 52
(k 7 10 0xaaa4338ab4837b96885f569b85f67151f2b98835b90f810afc78595cbc0ca76328ac6bc8bb5cd88542c3b0ed248e2f0ecc42f0c2f22a3b65571d03e2f91a9277622b82a3ed21547cbc3b074b3a21dab89abf1f6583)
(br 92
(k 7 11 0x32da4270557c0abc905243c8aa38bb150fb10072702807b5de03e5b78454b56976070b1140119c421e179e552f02c1f603ab8590187b91407978466217a2062ce07d93e487b46525062ce070f097da4796fe601c79b1570c445059795a0bb137d7817d692c3dc8a0abc8ed249785e882112c8c825e178c52411904bc573c98af8410b3cd8896796fcb4fd)
(k 7 9 0xbc2cba83fc542c2f0a9e47c5d859945d859785edfa258824b72f2ed622f490ec331dd888ab72f471440b2f02c55bc2f0a8ed955c0bc2f441df685eb16885dc865378a80ae79557cca762e874c6129da5f3b68b38ed2f87996a9e6d1212f1f83)))))))))))
(br 60
(br 228
(br 164
(br 202
(k 8 13 0xd6c4b1b0767910adb48f2231687236974369b113b3102bdd230b79eab3b091b409369cc11ab92c2b9eb21b6ac67af9cc5ab69208cec390706c065aaa27e4c026d0d803cfe2b3d6c4403c9bb8780e358e4071d87fdd6ac071d87fd24ee02f539c526472d27606d7cea39075501e2a06f14720e0eebe151dd371a4397ece7144dc69dcc4ec451c3f0486c5a238121b233b65)
(br 118
(k 7 10 0x36690d91f1119d54bc5b36989321b11848e6109ac3ff5610bb85f3a90999a24e8eaf2236f0ccbb2fac9dc078b581e23fa2150d3e42ea3e2206d7c5d0ac8486ea1d564e5551c493b873672d4f642aa076219f5f0b6be75450545b9f7b110f)
(br 160
(k 7 12 0x31133c0842d26ca2811c50428f562889976430974023ee2d84c0f3c7cc71dcbe472650b6cf9e24c7dc0f036b839810f1113b0459e07c099ed25a108610088904423ee428850c450477f1120846423e066616cbd42239b380623348035b08d747c470f8515)
(br 90
(k 7 10 0xa8cd9e11ccc23152fbcb03c1f679453159e1cd64cbba0424385c51101a874733044110f328a8f81e239981ee451687d8061687856668091ee80239092025af3020681b56051e524019e4bc032d550b73c03118061f213369)
(br 153
(k 6 10 0xf6c25f02f814111866423bb3d5676123b81a87551ac426603e1a560f8ee6c451c092c8219f5510c2d9f110ac8aee1e07c444207dec8a0d2f0d37a452d65)
(k 8 13 0xee2d1181826237916c46339b0cc3680d24236507ad81cac91a380f6d2e95623090113b2347c72b116b6229a476122287cbc19e6f95ae34b8485940ecd23fb621de89541984714d22f044679a10e3867163e8e1a07994088785e6949135956c06b28f69b10e14451c0fb58218fa38888e6921336118acf17842d23355a4966851087601968fe856f608884cc463b9b6ad94230b56c3c6c8f9a40470d339a1c9943c4ec570340d2b1f33477f))))))
(br 184
(k 8 13 0x20aadec304293160a0086d445c0fc4f253301104a2071b8da384f0947e6607010d8791616e4c810d410cf6b8103d3cdc0e120fc0e03f1a7e67528b006c6a220836c620a160467cf03c469e6e62458377568885cc6f03d28025b04a2c6b1098dcc3b949bc1e0311a8978802029088202908680a01c1006ac03c8acccb0fa050412a7d7c4173639308b450f81c8473635bcf0d207090be736b599028326aa5e528629e0cede69a5062096f07839b3b7d78a2d3c248262e09670d863efb3a14828f523fe0ba1704b3d584a4103c2e09676f03c12465e23315)
(br 124
(k 8 13 0x83ad480838886599194474f03d49d8ce11172b6920f0568d5b6500d03d48ff81aca22a3427aa7147c451c542b86773168e42d0107e3ee40cfc989fdd08a1b7d28ae23dcc012d6fa92f15211671940ab600a41570ca7e058da92c4478d113b0fc218fdbc3e220e21822be47814225a1789020311732059433c09a4e41044267c7194fcbdce3195ecea0b9757c7dc65152d91132afa18f8abcf32ab97801ab10acab627a143fe650023e8d11471531)
(br 134
(k 7 12 0x7812462388c6c078a80a096b4f02f0307ad8022507c38029a008248dbc2f05c8e2a0d64a8e021088c2423046d612361a0d9b9666311c3d80879088e2793e4f0121878881e232f9309fd710ad8668fc80d484084868dc1b6c80d4781cd6b41)
(br 214
(br 74
(k 7 13 0x12808d933094770f37090241f55db29241404cbe472103cca5a639306cdd44050082307b5c9978364f06e141d67310625e0e8a46127b2cc9d8023b01dbbcd309c326376b0dcbc2f3141)
(k 8 15 0x90ed1c5e13cec23d88084f3b092b05a5108808220a0697b782241318770987968279c88a64ec5f260288e0f0117838852d45b6401e797800e797a08da118b8da7e1cc3c460226ced3c1f8786c46865884677d10311310071bb584866110109d99af3b06e1e1d04a0b8bc0c15bc07638dc8c011da385e17b08778e07014dead9c19b58ec650248c34c207136bd51371b1761a20c6a1c0b8280408dad0a116f2d40f3a5e3b1f71441120978ee7c3be10d9256b0caa22f851458a17079945e2287260d9040da1c282e3f00876232146d0c06220ba01005cc13579e1d00486031167310fb))
(br 74
(k 8 13 0x2d318378e108d25a63931b84a128086c990dc66653f101c3ec24378b986d206e6586ca0ad60386910d4a9414024280e5581c46b2b56b932f0078141d9c0dd18c2d30b5210acd2fb431846e07179903cca0d8564b529e3286d662da780ecf4a2a264bec31908c603522f410cb324c8381fb2cca79d8031d86d8ca30743c41532d294a1f0ca1faa3238787e05030dd4b383339398542d59c7fc67630fd481fe517eca085e17946940398eadd22199d48e92f10e812052acfccf64841b1080a396ca18720511c36cace0b41e1b10d481e2210dec9f87e4f73b4f31)
(k 8 17 0x48028e63169327607d3c5165e03c9e692d09e227615295525ec203c511c8fd1c5263168225e0209295324f3b07ff3a4f152b0831ab111c9eaa0887e770f1f3184f0f2d2644f113b03e9e20fa197c98d62a4bec05268f8880282631523fe4f349698a034aad352a52f314d218524b50eadd281fa496e953c55bc2fb0a8ec1097d280a10808460f1504405212fa90702b4a16d4b64154f1bc3e00cbc3b2d0ace978851210fd04cc0701c7fc3a77c5c431fd1f902fd9de3e680e01854ee8c070cc7ea715b20783e866717c2a2d06cc26d393b4f1131)))))))
(br 252
(br 184
(br 210
(k 7 12 0x1442aa888a1fd96b1160a6c8040a3151210c4770f413658c090704f010f049b2a308d166f06cf8839a4e9600eb612288d9b84a2322c7dc07030f28a1f03d984fc989e043e820de374fb45c087c5b16e2cde314505fbb23dc583908b627034171f709f6df3e9193632f)
(br 202
(k 6 10 0xa86a156f0d4a4288d8046a128ac586a150f0dc156f00e4223dbc3e551b91c58480a1b014ccc608c94233b8250c55942190a462a2148cdc516331)
(br 208
(k 6 11 0xb8a8274118d440f9398c55bc521b82e13b18ab285b450823e27bb1927026e1949f73e731084d8f32817742a2eb1b780a15072f)
(br 214
(k 7 14 0x330cc3c2e1ab780e359b948c46300ad66eca12d2e42094373e1386c1b119dc2614250db9b58e60492a5d062c308841356084256100826ad1e008297c8856f8b0d685030048c820390a6837410021a3721748c6230dd064dcc074580ebe01c84419373550250d3bb584e0521652f)
(k 8 15 0x1141e1701c6e521347c01356052f9085cc9a3e6e1ccbf5be5a87883cf217a8aa5f23d97e9083996450fabc0e7ee249dc771f57ee9783e1507c7fec616c7cdc7918cffc1f371f30c293451e47c45afdd651ae19412abba1b6b16c4e2511c121e232eed98ee2700a6e122f03e8e66822d584450d11d269622825470b9947ccc171782b0d2688cee126e0485c7b2a978390c582e0d886014721415cd2701c243307861053363c9c2e5f6de199483fd98a98d94270480d1503d981f331b8132e0721025331f4b99a4e09418b99)))))
(br 164
(br 212
(k 8 13 0xa82d89c1242663e03c44428a2287f112081a149388aca426603c4454bec210b49422498345a870202954213303c092b22c34477f30a4cb86603f34440508949360d65022115df3c3c06de9159407bb81466078894d79d8b61b16d240d96cb45b2324ddc3c14be87c7612044ee2a17ec4452768e11ced953c5d1987f110661f88b795484347708954ec23108ec242107622f6450f07)
(br 220
(br 182
(k 7 11 0xaf279d86c010046d243f06dfc0e07c0faecd2780988769327d6cbc1f0380fbe218048c013fbc8852f03f0a6624cfabe0f9f5341c844dc289efe361273fca3f8e7341caacbf43ee1cafda79da38773f0853e335dc72020a9fa3839610080716b08067c2d3f0047eef266b8458503004215fb4f17edaf3e366690e239f2789f5f075b0f)
(k 8 12 0xe46c168db783b039093d6c2681c851c2f11d1a5f13ce4ec0e1383cb554b306236012d89e12461d8bc5aaa2da4e7821d91147d1ca7a582347049671a1ac3446be119c9d812012d966217d0425e0682476aabe4d07024025b562783f0ffac011fa7879688a2d07cbc034f93cec0ed6114348b2f1d88e0f072177036e696c12470a31dae8509daf3e36429d89f1ca38243c5ac7f0b65f2518508d0a1227ba2cc4384065f30a9f272133))
(br 188
(k 7 12 0x1040747104241135a5c471c948762389c0d3fc4be683641e5078c58239c9d97e186b088d8940d8897d823f288863d617c29d82d8b25c225225f9402628302218ec6b1d89a8697cd0e6d697272052e12468ccb308838b4c44283ee6fe1ac7c2d3b2f521604bf74358b47fc00a0c086ee69382416f58dcbe78360da48761d91848520d88c1c768e0091f8f98fdf94475fb3b314f)
(br 232
(br 202
(k 6 8 0x1ad86c521de2c5bcf091dcab06c45bc522d8365b112d48a5b9e1e0a80d8fc443cecc4075580eee37c0e3e3b1147)
(br 210
(k 7 12 0x447dc0107cf8540a938b61e4b9ac24ffc228483f919dc5b7a08a28785e199c88a332d29af0cc5b4901f336b2704a8a6bc08069f1f2f07c262c81258b42a008e685209388a126608a361e22de35f7c204bd0566e60ac283607df35aeab011131)
(k 8 13 0x27044e5439310c239a0f914110ab7842b350c8539bfa38424e0e9fe258222133039486b1081f77f470842472e61c8243c407084cc239b16109ae2103c762143156fe2103eb3343b43334b607ca0da22fe2101c0dccbc024cc7c8a088aa19954ee3e420797d838666883948fee510433212707c243310433212703c41f2109af38b0ab0d3b9347d5e8b08a3e0e5fb2154220e0b4679a19c981e0e520b7343955214426b731ccdfcd429f4cc431c80e1e22de1bf5d6e65ff00e8e08b7e680a1d83c44ab265e0bc84821f48482661788c5897078b5c2f734117e6143f0080c0f143113181)))
(k 7 11 0x5ea211ff05eb9edd9701fb8e178422207ee38788c70862eec45b1c3f45fa233e014ef7607ea481e6101e5fa42230a0781a074706776492749b980e0243c40721430840209c8614390f109c0ee607861144539c59bc0c3be1cf6b)))))
(br 124
(br 208
(k 7 13 0x7fe0063622de0da782d8fd3d44226232b1817028c4441ca3218c42f9398b41c09c86040871c7e3ee0319a4e59c9cf96687ba748358c1f8fcb145a22de5e1f844ca328b643474f10c7e270fec65b95b3108e3e570715)
(k 8 11 0x1ba5a598a98c150da7863cd18e4ca3310c41e9e7ee10a4e1bc706cc62483c114715cd06d3c63931662107e3ee0321c2978a3b316e147e2a37aac4151f0b47ede1d8fe3444c7140d6082ac21fc0e363087e4fe4ebe0baac088145c3b395b49044114f044118b150aa8b11074706c864f0391e171f8459e2a1e12e2e0a07859051f8b8d822024b81a8d63276f07f1f9278a81b4f3b6599))
(br 134
(k 8 13 0x1641f9a8607bf81e9e0de7e025b4102e3606ca43bc987a184f0f1149e5202220488e277f09c1b2084868412937979912f32499463f297cf084861b06f1c378d89c039a370847d4393c50a31b1bc051c0e88c9311e79bc6c2167846de021e9ea2199bc111062c346e2189c7f1bc30253c4fa15b2818b0bc418b22f67341386f0dfcfdc0f1089408e693c0437068484a05dbd447f13e8b9a4f111bc56b06b27048de024a23818022725c248cab519ac40a3808fe0fcd1803024e8215caad65aa5c4e820e612d61708b78fe973582e22523f85c4197cf1b95)
(br 214
(br 74
(k 8 12 0x2f09c462510d2e3632a7c65631953c2f32c29d814eb928632e832a0bd8c271283f0f0e97a081dcdc9cbc86940526e360513cb83a4b87654050ea78c2930253f1416876544fb4f653b991da120486d642c885dcc2278488249984bced2a93c253ec7d41cc7ee9e25ab797b0d1606e94761c9cd06547e417c983b95175d25e0cddc3b6d9f08c3a77412712aca411b00e6e0ef080eb20e81ccc240193824230eb282dd8210504cb519b0938211da38490a0501c94822396a596f951b496b)
(br 64
(k 8 11 0xef0c371d8886e0780dbcbcd91b8925e0864c93010d8885e0b90c1b079f82f90f11872060222638a01c1e86068a43d879681e0e02034b41381774de5c011fa5d04088a53cee6493138246f238081880744bc0c270b4223731230442d31844c46c3589c626e0fc9c625a82077d18d16988aa2d2f3b9504e5616c985b2a0d838866b939b86e0fc423601116f06e2d4100522030fd0c44c40789f04071ba3877069343ba22d9317c9a2d6f2fa5)
(k 8 14 0x228b10a09b993814126e0cc8b16072f4ddf42d0393e43709bce85e0102e4a030513f86111b6f0bcd916a456f2fcd0bc1c22be9bc0f167ee0246f8606e14014fa14962c251bec80e7d27c420680b797836221783f0f00c0444c7140382b649f029b8ec3741184de0d9b888073719a020188c7301eec92d613e5facd2ff86914849dbcbc2f0532214b78898d288605009040f14cb8856119734ee642718c0443028044e060089c8c17026616b27048496b08809290a9705c86220b5bdac6c06d89541496c69d827cf05b1a522ac3a7e97314195)))
(br 74
(k 8 12 0x5e0f860bc1f644f51215be179ac3c46b1b0fc4351978b6ca7641036d641d9097230912e124ba39946c62048c4ca769f2a0370a258b0a916151d9786265915f54714950e414274118d4459ca9d82e2fb13f140727b78a827631b52a056b13c54187bd561d953b650427e0ecfd3dc39ad803393b410ec559dd98ab3b419516c413f1501e9eb3108ee0363513102107d90dc5b5fb0e8badec615254ecbe940da798c8218c0e2e08c3ab20707a18a827630241e2b2e0e81c054f07f9a070248f199fa7e281b4f653b99)
(k 8 14 0x1e1b4f06d8e931b8ec1145a7b5836178f904761d82da325dcc9c3b090dc3b2d3107c5f169d97ee80fb20ed1c3b0905a76629f2a10c1c1998c8504111f90431b4710c3ca29e0df74c6119062e5c77320361684c2b0dac620dc3ec4f13cdc5bbaa21dc3c3f1681c041f168dc0e01d1c430f4f1b0dfa3170429ea3430b4fcc4440704d21311f2f0393111146625e047340788a7cc9de29b2950cc6ea21ba08ec0eec67227b9944dc278ee54a21da09698842c7334421d85ea210f13f18e8c7dd22038ec0c0feeb64c63b432fa5)))))))
(br 240
(br 164
(br 212
(k 8 15 0x16a032d41a5207a28ca9700c1e8a4f80da4b424cfee7be37a48fa4104376429cf7c0932eb8fa788ba611284a5fa17e908042112b4a5c32b08378e93d79f0044da39944e3e13a288f2e2384292d206661970477470ee23264da7c0666118ca0f4533c66078894d79d88eab3b88a9203fac69abcf11ccc1875cfe5f6ca1143c445402aac66123b95445110f154ba084443400f959ce53f889be1121334707)
(br 220
(k 8 13 0x851b00437d62681d1c471c926498790e8f3e1191c0d544388c0f55024020b5bc6d27ac6b2ac9e78234991dac03a390bb8ba091b47e218480ebb660e574256d0bc724d016b1b412016711cc76c9782f6c9557c9a0e42007a4b6ac06c12470a11c3c4473b35d0a6bcf8db58c23906c9c230788486f81c286261039fc61009fe7d44d2f50f1476715612313649c2fd619449a8e42660850c855581842032f174023fb5c6ce47f4280fca0e41f7c6fa18048c55a7fac2e90d7c012f90a93e73ca76429fc6c2197c9340daf93e9a0e428e0087716c29f884038b40c3f15cd31c01cd35c0221939f0f11)
(br 210
(k 7 11 0x9008021fa2e8251da483c040f03c2431010ed859c611ad2ede95188df58123f93822623486202a24bca8652ec9c0c6fe16b33062329cdfc0c3593ae8d767091ac9518b380d58d635e140f119f0d6663be193)
(br 214
(k 7 11 0x6724c84cc2118a4cb41083e4c6222124b467070439a930841d5407116ce2389c85842389c864c10a1a5f34032198998c249978c4011082185078a1a387e21043273e49b9b343c44fdc32878a7c6103a4dcc30b2aff803550ed941694936075700dbcceec6f2390ac70de552b81b999a4802238181e479f214610f143116b)
(br 206
(k 6 13 0xd218cb831119535c620477f1f3317a5d04070ff956cc2aaac7c8a3b8143b9b4737f128be7deacaa0e3849c10cc47c7f1283a3999080e0f1888a072f113f7)
(br 218
(k 8 14 0x4297085a43907f441e51ff0248f2f2a09c1356331fd1d2611ddc4110d58272133cd072fe06ce41fae0292e24bf8840c1099f08213343cdeb00e8e5533442218ffbb8090db39044266248a4146ed98390104b385a820390d58011fb34428e10b343c479400a49c21221854e13b4b8ce21084441d1c49d5842221e1e2138bc2717c58d707cbe681e10842664e0cc0dc28efe70c99ae369ba8e0f7f0445e420ee67ee5581e1b08437ae49885a7ac6e86d2c4a81b84ec476e86c420fca0ed74d71b1a406e121c7174361ca38ca121e27080c218b06f1cfe9306ce12107736b)
(k 6 10 0x2d0ba6dab01ddc0a3324955ac7304703737f09c4713ae8c447432f510c3b218485a33311fd08fd6739795)))))))
(br 124
(k 8 14 0x1b25f22d1c9787e47150312d410ca62338040a06c9b780102b7818a334a064c0f3e038c63281775bd0cbc639567ece3180ace0e0951d3c56942489e8e653b09c1b0f18436ca2343e1a070ec9eca8e2b3209cb4378d89c0b2e1f80c93431248e0e23a79d8731683802034b64dbcbc010d80e0090c351c56a401ede3615c73055623238021b6fcd00f6f1b4f102ce0059c6f1b2d03c8e2a6209834409a67c865e639351)
(br 134
(k 8 14 0xb8285eba00d036f171147bbb0f01002820e9192e4fa904a230d094469ed61288e542404adfa4db9b5848542300c332ce68469f7620bf811031187e8221bbc9434051c370687f670ddac3c3726eec8c34bf8d20091dfea4373f8ab40b987d4921ad633c7e655049c0bcaaec6e4aaec6e1f625c97a928a559c171fc3c4495410340fbb6b331da59090dc3c8c1492a4f1dbb044dd1c4f0869f524118f024f13c8d445913514288b81a1266556b01a0606948867f00826014d06a288b78d81b21918c6319173c3a5e05c6c27d443c045e008fd0c4428cfc9c3f014193)
(br 214
(br 74
(k 8 12 0x42ec8bc0f024941093cf812e61271ce124c2833af1ba7da085f203aa9263a02a4d940701cdd26e65e428bc0a39a153e42588e64f1f501402924a2153e25330940a0e3716049bc0e21b864f0dac6b00ad786d90b427af0424e6e17e59cc5049301cdeaa650e97d2833250cc2409370cb760188436920a970cc6e8211cfc12198ca1dafcd0cd84559311c1211b2a79dcc877370c423370de4f3caa06dbc6e6bc98066266498c45e18a4d8c29376f5045af37c9819b381988dc3ec370639645337d51)
(br 64
(k 8 13 0x1799a17c5a1e7e01808885a16e782d37b2e34cc3711002564f93e4c6eaa06805c76f1be4c0331154226e1f606dbc2a8bdbe4c3308988aa9e154844e2f2180fd0dc29ccc4311137dd51037dd330de5c1b81c6c079688e0f07011108e2ac9a79dcc81f62c9180c04ce84c370dc25543705178fa9862f1f90b40d5517a480d010d8010f7090c5f2622d661b64931265ade218380662220c526de5e178c40fc422e360dcf8423f431137a5)
(k 8 15 0x5e4d87e1e011106e8249842ca55084cede5e30a4c2297b78de9101989c26e234a168049c8ab2704cf81405734fb3701c0700c356a456f2f27c5e06836df8e01484360e932f4df0c85178148509e7c5e00eec920a42588e63ea00a49286ee1410670a1980dc2e6239967c6e2ce11598526238bc34456f1b88b585a450b43adeaa9987706de9b904199bcb86e052188a02220e994aa2ac99dcc8fa0df78bc1293842030511e663603c464e560db7e3821168be7c8d195bd0dc3260786c199cc7f0a19b38440cc44d87b8671dc8642123b90a4a4e310cc42111bbd3751)))
(br 74
(br 202
(k 7 10 0x3381e86329280f43a90ba4767a50141e549bc1e36114cccafaa2028461d159703cca092fc86595288ff9a409028ca051b014962dacab3652a860061f3395674b80f3319445337d51310df2acfd3ee941f8786612128fd1e643123ca83f4fb358c33295653b)
(k 8 15 0x18c1b2163a4c2f4583942ebc98122124b5f1dac970863fe1e24b8d90455f5a1472a8ecc826b428190cee5431a8ec84b8090f16b1ff1ac2704c29dca8765e3186222be99a890a2b8a19e5455814876419cab58328be65036b953b01d6f4a8c4cc138f9b8b4768203d656a05269ccaa218e994bc417583f639ccc59c56940bc4ad24986d0d2f0a0020e2a97670c20a3093a4ce9228092e36c6498dd2e0397908c6008bc7c27015bd260a8bd85a43082cba0d48634104e1732b1a2dad2e0bef34454bb08dc4319c5c1c54438cc870ea3e6a4c8502838ca1d4b8e50bf78752e0643953b99))
(br 208
(k 6 10 0x5a373451a2d3b039433700a86198b4ff64c413a4c626f1f01cab220ea1876065e06d8d66218fd3c2e8ad3c0e316715)
(br 166
(k 6 8 0x9e220c2729e2f61b585a1110a862381e18115f468b7748d1c8b53e54346741c08a18222f5047940e54331de1d0aded1c3f0f114f99)
(br 82
(k 6 11 0x43528e0f152863613d528e0f010279998ea52a360cea49e5c111bb58010190ea4bc7280c9e221ecde5f119531)
(br 54
(k 6 15 0x1364a090286c346317c99bc9737314c40e0cfbc0ff6f1d6f46b9d06e6f1b07c6a18662f038c40c37e11a58a01cbec3f2694bd498a979915)
(k 8 14 0x4f11c54c85e0841c434f11a904a239180c39af98bd43c1537c6266111b0c6540796b5a786b2aa345b2a19a88bc01989ca4f0113c6c441115c507e4434f3183a23971789e2a0a81c5f600794863f202804369e23520442a5f603c442a9e0acbcc9f8893091dc9c430a82a9e074702a6b0924cbc2915ad4424e4a8120110a898f186235887863590e4c24272181c071547231a49e4bcc8431ff34a5c434f510bdac1131db2733b93d44c43c03a18040a4a81c9cd1310325d529503fe429711c1e9ea231b58119507e52e4f51311bdd))))))))))
(br 184
(br 200
(k 8 15 0x1388a0263a4c1b4f3306cdc27630147e45838330f99fb18c62da783fe210cd3c1b631f308643166e620349c025b06c158ffad9b84ec613e8e3f2709c6c031581e3eb6668210f7c051f710c0b8621424230508c6e2c96630424e3193c6cce5c09c02091f30fcd58146351399ba4101c849363cf01d54bc1705c82de06d24098f3b85fac0104d58121b8d918068dd9f7c12ac9251f0a414701704d5812012c87d6600a0a3869dc0e0021a7b1ba38b212465e20698c1f2308a2b4704b3b2813171fc9e36613315)
(br 208
(k 6 7 0x34a784ec6a23705cde178b484e0bd999d9454dd24c055b6307e43e602abf75ac2d8299a0727212f)
(br 212
(k 8 14 0x10dc2a3601c6c021547015856127f1d9a4e0902ae60cc2ae61e334149c371bc545cbec4ba584e1733290462e01dbc075b118481a872287c960f9b90e0e8e238dc0eaa008d44a084c30a4e0788b99c58466301b5623238a81c930681d54851067c7e208082e0a459a99b480225c145c250d8d43c5b6b8c79a228ccc73e4e228dc0e139e01408cac423e453533024dc06d98690d670345637231565)
(br 232
(k 7 10 0x19b78c5445e00e8eaa338b0c79a0a81cc603aa978b3cd0be8c2f59812ce21730bd2f0b1786047856f9ccc4541984ae68e0ff8be6e613169e3370c27929673f164581c094b084bdcc211999a4f4b51cf)
(br 210
(k 6 10 0x49ada08b6213289741730518d2f3e3393c666a2581316372503d6606cdd9c1b2590a881fdd32c3e824f974b6c616dbc45b8b212f)
(k 8 12 0x72c5aa9949663144011f8828503310940a9f42c59981c150543c1201ee66e0040c460f15054ccc4331a83f22ad212edfa5f30923823091cd1cbc40384aa86267169e0243f39989b8a2730281e6e071260104d581420c9b997aa8623704a05678b04f1631413306ed60db1805371790b2c080aa098dbc67108670a1cd9c732142a38ce11c28e642b7e9084c59ba33b748c010544d333f0059d04853387b4846559cd046303908734107c0e42aa5e16c12460f18c6c2f2165c3))))))
(br 164
(br 220
(br 182
(k 7 11 0x43633a4c4f1b00fcacd278098843612ea7c7f3f2d804425e0ff9ba03919e4394a92a939f3b384879400f28842e9c9d876ff9a03b7443231fde47f1b03ee5f2430a05f2772a008027670908fba7a3835e7d7c0fac8ace447158716c42cd3367c8c2b7713c93452d13c15871b4ee8ae1070f)
(br 126
(k 7 10 0x72cfb5c004e51c121e2d6004da09ab10e7dae004da434701c8a121e2ce0487c31138ae8e0618824ec6bcf8543918818d8b609238502f947048789870a01d8e17cc2a389c625ea0138e23c98c47cc99ddab0472b851ff21)
(k 8 13 0x12e360086fac1b01db406b64390e0e8e08c3c87472581e5a0fccebe2d1c83aa8474f16c460f01d1cbc40303aa831039093c31138461e03a3978895499d8b40eaa5ea10b949503e7fac2d851ff7705bba1b484210f10b53da4174e5d2ae3b8c41b1a76035a406949152c2f2b8388e0104887472e9dce423b3ace34ec093b969788eb429c8ceb38d0cf860e0480292772d1ff08c1a2f0120f8d00c472b499c81a3583cad7cec0f2d0b4722f8025d394f17b872060eab560942f03d540136a4b3846169bd24ee37d6048ce03562f90e724b1a4b49f2f9301eea14924e4be4b214bc49155bcf)))
(br 212
(k 8 15 0x11cee03aa82f12903855cc0a1085207e51148d29270a4e4cc0f8de0e8e03878884b93c14e612470396b08a4e477f7307886b1f03f284e420f8e413ae6603803c794cc7c0e8e23161d8cc1b00985240aeb8d7336b06cc32e4e1da5c1b1da78482a3b24c3b5b4f0fcf07c8a046563e01a28771f2290861d716dfc54bec9b3b83416c36f45b45af3b6500c293c80cb447499d8544d8f8a41f14cf855468f819993a571788cc21550700c5a9182a1e3281de8492d96bc86655070ff12661331d8540f96329dc9216d959e76118a95623aa8384104ebe61f77590a7b842418b332b69)
(br 188
(k 6 12 0x1262ccc6ac0b406623fb0a0b4c4121e20b4c45fd60c47f401988bdfd2ee6198444bee87fca40243c403b3f299a5c20f28ff8462c04794fdcbf0c1d9c824629ecf)
(k 8 12 0x1114822299301c220387fca73402e6839330f10668e20ada5c07677303f8788f81e20e8e231603f433340c479400c45fdae0390b99781f7399dc3c734710bba01d55cc03a38076bef87dc3c45bc1ff290770f1ff1d90a7703dcc540fbb7c3cdf16808898849730280747118b4f0bc977285faf166b8e63945f588b089c99b08761b09eac3b5bcd01fd603d64ee495b199be07b9d5bf85d04822023ee0e4cc23c20475e7e4c45b9844851ce2c169cc04447dc1142822e606658e6851f15310b6014919c0262118ec2415114b65a110f4fcf))))
(br 124
(br 200
(k 7 11 0xbb78d8de5b24938f6195b434559f84514c423249628d0d27b18ca61a3839194fc0b1a0fcab9885b490942239474f3b08a10d7c7cae621cc7c8a2187c8a2224c358c1d1d4be1a0696b4b7978021b2ed7a5f345956c313d862613d89914519382686010d471505a7e2a88e5f573b1cc5a5e10d1c0a2180888b6471507)
(k 8 13 0x1160be4c6302054c59a93cf11c1e9e08a5c5f60d8040db78b89c0d8a87e782e238381708a38ac58492d0085b49052acb6471508f8e3f3b6903e6d11565990aa76c3459561c8eb3cbc3f0086d822310ab3495b05d1c54239d81f8fa38a872a1afd887ae3385c023ee2151c541546bac01ab3f3111c50698d3f0d39a93278658d00c26ae6232b1a881b6f27836620b8e40a310711073213185a7f110423e601ad8290e06b18ca7321276f01f36f05070840f90f95d9c471131032eecfd98cac7265e0e8440d693283916f1c5b04d1dcc47559fb388e22621f8159e11070c41e4384c7e11474f15a5))
(br 134
(br 188
(k 6 11 0x80bb5938d61218c22de024a1781a8e0600302972725c248c2051c0467c093a08395ae052e663b9544093e2d5266dfa4b916d6e6315ac5c11cbe784517111b)
(br 200
(k 7 11 0x11318010d00222fe1bb197d92608a18c649888b81520ad80441470446dfc7e40bb1d161a00855fc3f288be4da41b03c041b03c0444218491c1e2a9e0280a4307f85c242310938fe5b1991c46411b97)
(k 8 14 0x528b17c999a086064f3c14a383d3c45e6b5802431c8861e170863f2004460427048dcb522e6b581e09024053c4510c11010f10c027206ad48a4e0280145110a8b97db787219a88de37410de5ca43f81eab0d8b8fc80f5b03c053c4f97cf09c366693c04138248405048db583f27f278a902821383623091543a8f2f16156029ecd0040a1183c55fc0a8188c821a0027e8326d3321393e361fc9c1b5b23c3a8617151ae4f1b13c04442f1c81a4a1dc466e095bf42e1a12047349e021299a4f111b6bc5)))
(br 214
(br 74
(k 8 13 0x1781b1283c5b5801674288e00818788661e1b3130c8506dac49258b28c421191c247601498c4bf146719c044e0289c02462149c0a3393dd6024a33944239bd25ad2e36198eed6148bc8c17b5a14be4ca00524523132969d862832a1986636011b88a1b650dc854a99848090b82e36de1086636920db2828378b51066d2829703c2e2908d26550fccf146107ce5594ee6431ca84263931b8499509cdc332286c4505656b1d806ccd459cc449b58841d672fa5)
(br 54
(k 8 14 0x2f93017c894e79a034964dbcbc7591c948517814848316d60780cc41249485318b001ab556797821930083ba3086c23f0f00c04c44714188626ea20d7279e06915940704e42deaa5e005846e679945f260ee6c432b019888d284309092d2378b824ca0a669bd1607010ca5a4f8fc01b5f1c035ff07ce2c34c266329b9385206b29d8823b02202149dcf83a07889950e4e64051385e02338ce6b271bd5613ee828d62d1788e2202064288726309d62e0a0919c2deb11c44049405c35c25d270280e127080919629d468d6aa0ae746518c6969d85acf0053662294195)
(k 8 14 0x2f0052e823b0075525ccc22de162553b9d0390b8d8140222de5f603a232702b7827330d66a4c0ed201c44373f10dc068317322149c376b22cc41b81c6c070101c461f8780cc4440f063564749f1862065e124b455996185a5e0688e569328cc444ef1437c680eaa499ac76312d0c4dc10f441c173703601390bb79279e1f80f22008fd0c06622203facde358840111471ac9f11932fa5)))
(br 74
(br 200
(k 7 14 0xd9880f12443c360ccfc5e0503314bb392f0a34a5c5e728d356e9310bc1c07910bc33310141c0c8428c425a3fe16c4231331f07de5c1899b4a084bb08922e0a115b4c24e1b008a20d852422e0086d9cc58c318421b0799b381b0841e626600b1a8a5d3cb52d4625a9b984772ba70041e61214ad145b008243642b08e89e8528c2e01670715)
(k 8 12 0xff8ccc53c329da5c311da7ca807893cd6720dc28962c17559543a5e00494331b19cc45e9717ed564f428ab39b317ec3fab2d3b95c50ee05310633f31376196600e0756ce2fd8a4076f1ca6645656b2cc9e13cb4c43bb5acd94ee546308a5a2281e9e663bb19889e00cccc5a5440eb196ad2329d97817a93d56c651b6301ecc269887e2f0767014ab0e83cfd3c56942f101c27634bb78660b8a82e293b2fb0252e4a99a0725e540f4f2f113c95279f999d8ee0700eb22e1f9980f0b9f8e8ae282a1392e0a028ae38279981dac1d150565c6e2c451b83bae2298dac61668d7ef953b6599))
(br 208
(k 7 10 0x86669e631265ad26b051210fd8cdc1b8ff93a5e2332d3112a5a76318c63e3b0762e051f74881e1f1da180a1f038216f18b485a76065e0b5a26216b441c6e0bbc61b63598d24f2d6f15)
(br 200
(k 8 12 0x2d8272d8ff908c60209ccc2b0096b48d24f126d24f330869e6e63510948e3084c3c0fc8b8281f03d3c3f28636078420f070111044c6274213a8fd8998c6670843fa5ee0b8fb8426301c450c198d886463987a79b8ee170891f6a373d89e665a6247814875508c05411ff3181b0d012058d610143ee43370153c62672e20886269cc840321888f8316707c441ca310b1802e3b789e20361038ab2617898b49782b011068c2b1f928c02c697185a4009188e061b0ac3d3cd10715)
(k 8 13 0x4ac30a8ce211565f21dc29263bc76b2f06c764997842170e404da1d9f83bcd1ff004018f87e0e3ba30ef357ec198bc7c0fae62221ac7fc0e13cc4b40fee9783124969d82f010024662038d8ba4372a34472f9169d88cae2876330360918c05ae08a18fc93c37318565dbc1100e2203d3ec4ec2a29066aa8d1b872171b81c441b2389c2e2ade5f602e3e1385cdc2a218541cbec0d8551c129e08ec50e13aa8565e2c374b807838080e03e681e9e36220ccb51a03d3c44ec09076146103eb88e0f4f0443b9a01c6e1e2cd1715c599))))))))))))
(br 228
(br 36
(br 80
(br 164
(k 7 13 0x1270245279a44f228a8d2453303dc8a5e1164c0fb2b26dc20791dfc0f238eeca566133e4cffc0f74f10eed60ea38bc7f30877452b65af043aa338473cc424b481d4716d273c3908989953cec493b84dd11d05f5721330e499279d88834a649e76be13cec1267395507)
(br 184
(k 7 10 0x24a186e603cc8b828234b1b8488b051cc2321c29b8660d9b9f9881e3b88c5a409b8485a631998a08cea1028ce33a3a48ce2e2281ccc54210a4561f6295ac00c581c878c169cdac07210f11caa77231270263412f)
(br 134
(k 5 8 0x49d2854690841e23a1023274a5e708129e04b78ac6ed63388e092507e56c376b41)
(br 94
(k 8 13 0xf01737a1528d85a025286c4a370dc25ac2d3a942123594a2207bb8110f11bac99783a4845cce3ee00db81143046dc6c2f4299c168e50c443c671ec7737431dedc8c339b86e2206620e82e1bd48c63e4e10c61ca1370fb044cf4a2a1d6bc1f82534335f5713c4a9af0e4c6c455a8467525a338a8eecf08a072133d097857a2a383c8152a84bc16b0a4ea403fdd34752cf31113b)
(k 8 13 0x1525a2f09e3b2d2b0d25a2f930b45e0e1585e110ae896e5493ed4665a623580e22310a80e5ede284b5149788288a0aed4bc4370bc823bb522d0a486e1b9581ddc1098904cc2f0bc1d543f113c6e3393cc4a41d95a2b2ab8529b8d8140200a082d610ab3211933b19cb503d09781d16b08771f51dc0b765a88c981205070146509376b1050a01888461bd58759cc41881f44094981d542d43e4c0e3398968198088866622f6fa724c42c999e8427d086165993b06eee70915943b03aa88ab5496b0c2933b198dc372f4105ec61da7a148267315781)))))
(br 100
(br 184
(k 6 9 0x344dcd12d1bd2637038128b6a9a4b48b34979788258080e36a2250b4960a10904bf3c3ae5abd4e8d33)
(k 8 13 0x3b11152225e5b856ea5a16822416f8d1a42f18b180504b5806620e4c93c6276188dc050db18ec772f65570677a0b64c22411d83fd0799698c681117c981c088b78c115f4698e883103e5b44312d235be9c16a081b00838dd4449b0804bc050b4c4313b17b2abc08366f18e4c010d838366e498664a19848ddac0f01c6e36198088867090b25a3331a88c6333f0870a67370fc1f61bd288989d2872e80181cf14b26012e889790e548495e4a548c4fca505ea45d1ac435681cf2f062eab968abc44ec2c378dc146b088229e02178224a0f930449e08c98dc6c252d8de376b414b))
(br 88
(k 7 12 0x91e406b6921b8786a3b1ba386e790dc5b5a833f120c2098c1b371da486e1e1da3d8d480b5ae4c3cb11986a768e1da4b4867810b6b46a0d634663747144822684d358d3b198419b269b801d588d9cb7b41120882c609e11358d3b0060f20e880f672087d9ba49882320a58c62688d2c5ba226a0caa03c3fcb69c2a9357622ad5d52c4d370fb6f)
(br 64
(br 90
(k 7 11 0xf3c906af2af681e2489a6206798d09b5e0bde60c1a838bc5d0496aa8151d0b5241881a6c69fe85e118a84c334d2fabc1d0242df1824d41d5431854748f4d8def1651e1db70bc4238248d640a919363c1681fa47901daa483507550b42381a681246413357)
(k 8 14 0x8e0f16821279daa81149c6a0cb92d15a663b5503b5b5f2390692ae0ee345a508cd5c3b55692bc071daa80e0abca0d5f3cfc42fb08ad0607092ede31d926070f0b20c20ed40ebe7e2ae24e2d5e8303aa9788357835333cc685b88f188c2f2c5f7682cadafdc85b498d2d1c60b4938c1fe278baf6811b50382a110b5f0ee766316c6e8866770eeb2334706cce3b806cf567782dc68d05a9e430aac80d6c8e0d48482669216ba4ef60c385ab21b4376b42038545a4dcf0124d210fd04cfb43bacba41b078672f3b1dd0407423385bb541cf5f5731))
(k 8 15 0x5e05a049e621ff02ccc3442cc44505b44bc3503c2cf2de222b85637b10922aa3ab86e07b92f34458859e6e4353cc6842ae627f20ea77620627763da18862f24b0ecca1db49ac68d231328bbb1790592ee41d9e4975265022168d31d115e160a9a96e750543fd5ed11fb6f1d1526517815311785e888e1881c3a0b1596bdbc601d1c47a901c3a62651b0d10b15af994e102cdd1c8c3132bcdc865250c46cf31a00e6331328d8ca4623994073116a4211d659cbde55c478580f73fd65da8a5cb1d0b36a1d253b43a0b230aecb2f796f83)))))
(br 24
(br 135
(br 166
(k 7 11 0xbc26978d67215cf0e4740ee9a15a73110e3eb122ce888224e95822089cbf85e110bc229a39930c72f284fd344310d34444e888a98afc814c38523a721493a222f044c5340eabb2c08b90f862ae3a17857623b98d384f19f3ec43bd793d94213398de807110629a391d0addcaa15b2ce9a9722ad38b14fbd79)
(k 8 15 0x831b008d411a90d5a6c4870691674278894852592ab78d6378c55a835103702833c8881d07c44c40e8453c54ede1de1e74d41c11104653bb58480b204a4446c8520850c29cdd4415932b38430b4188989b857210750bd15cd08078042f442085dc8883e5724e3c07553f913607090340e773a808750b3cc9c883149c3834499861c1ab2004869330c383487077502c0eee438340eab4e21c2c1f07115dcaa659d02c0e7924ca15d044047e0cbc23708dc237b06802438719c5c251ec1b662d895045b21c2d086e10cc61d06353c888252dd093c254110f9ece439e506231e3cb280b117715))
(br 140
(k 7 13 0x13abd06237bd0de746c178ec62521d5702a4a1591857631b830ae761d8fda0c1fa85b69ddaf688230698e5611bf986bc113108d3ceef4348a862bd07b9d91674d40a8ec8b7227a0c626fd179)
(br 100
(k 8 12 0x251c9d8b42ec78862e16d650e3bf4d58772cc9877579e5e06f3cdc17444bc39089d81bcf06c44dd7e40fb0396b18a08764fb7c82e01ab1ad0a41932fcf0020f178be63560786e463617c271e5929c01d17593110220e2b9d8ec084a5b014121b03475ac936797802539024f22cec98b61cc98d88a58d1370313717b9817104c4dc06d58e5c38b10442e65eea016740718e89697884a05043826f0040721ab00e42b6094e6d641932fcfad)
(br 90
(br 175
(k 7 11 0x1785532119e44a119e4bd532c60290e26a0d6c125e354bcc484258bc040f1288c241080c46b60ad621854251182a3f06078a51f70bc3c4b26238103c46965381de44401806795b00cb2460a090f2832f089883a4b418232f1ad1567)
(k 8 14 0x462b6454e0641bc83e070194ef25e23c81c68bcc183e7187d140e009742e740722c8ba8798353ac8823c86d0549942ba3f062283de442da68369e3c070f20f4eaa07e0c8f0b5669c37bd15c0b4106a3e2111cec394ef26219e842291086812580e6a225692e86741336de82dbd53aca3c01d6d3abd35550d42a3a1e23dac4214484d61e17a08376b1791e86462a8742f59252d4b2359663c5625079056cb501cbda11157b56ea0788d642b03aa80f151d6709))
(br 80
(k 8 15 0x308c45e206c54611864c931b81d7cbc3b2dc1b119b9142c03e8914d4450384267184da1b008885c3989362b5a81c250d8ed140388c2cdc24bf07c97cda108b8822f0beb4974255a4cb66096d0c93118d862375f93044643c9c092c872281cd4443dd416e23261e1b8488a0ff5b8230e620482288c987a58123108b265f5a1581e8a0735772c407750a8354f13d2c0e150901c2a0a85a04c4741d80e6a1e1d8dc0e122f55)
(br 95
(k 7 12 0x1b8d854088d8545ca72b8486e9306e3615171dcb25509b102e2a35691747e20e0823aa088dd07560d413561760c8d9c41a45d409772aad81f8301e230b2bc889e207a7932f1e403c442f441f2c9fc8238f6895c5908e3cee3f06218bc308259c075bab18c5e15170c2ce1b49888236308d9c4388c2c463c3a90e3e2ddb8595ddc01ada4cc62d59a731)
(k 8 14 0x24c0e1b81d5a793f12ec6e099de4ec43bc98dc6d2a9dc1cbc0b1fc8ae3a0f616ee1d8b5669c3b96de9886a150b42a7e25d9b6c4550b55a833f108c2a9dc9d8848d10b2b9a20a8f87615571d0227215344ae3a7f22b87e0c16ac89a2d8f0872643e088dd69c28b191e5b7a621757e22b71d50e83c1084eb561857edeec11bdc83c1a10da41d080d03d3a0f3f046d01b7bd588d9c1ca0d640d8f20cd191759301d2683552fed)))))))
(br 135
(br 112
(k 6 11 0x40825750b0c55c570c47c250fb79a836188f8385d9d6c6bc05d8dc8626514e88bb0b0c4d47c18c083f4f0847eca69358d2a4ca1faa4c55cec294b)
(br 182
(k 7 14 0x378623e1507cbc29189d8de1f0700322290c4de2fa7811d4333d85f2229114673a9a18a44379d0dca5dc8f90f8ec1c01002621e009293a3619cc50418e59dc38580f1089404291b20a58012501c6e0c032766c6f070c407fbba6c33079d418f9a8b1b90f90e076f79)
(k 8 14 0xb782b3a056147e620fc3c443852f04a016f054c422909780e3f988425eb2e61b8558a208e6d606a1c84bc0bf5484814131ab13ad6188ec845c9d1881c5610a2bb86710a88d418a09b84a47aa4493ca7b3904543b9a90552763fe09437220f9487643b785b6aa069cc41d8c42e75041f135bc4db12c4df22039dca46f01c16af0e2080e6b3a42661780c2f79129524f3b0bc2f3b670761f024023b2f920e2c129fc0412e65e4207c770b9d04b3b1625854775243988761f5694f023d9dc613f8061c2c68c3bc97a0d08ae0f9a83f067965)))
(br 153
(br 140
(k 4 9 0x288c4a6353a116743aae350be0c2f79)
(br 100
(k 6 10 0x1681e222f1d83a68888234f021d85ec60bcc40f5185066a242288dc5ed6188a23b8110c423ba9110b01f927d488822a29603cdc5eb301a133321ad)
(k 8 14 0x2f911dc1d099dd655c1d8d0243b0ec3ea409691341f4695c740b0ed5e1cc426acc834241a4444bfb43b0f83c08a18eea4d22b88342106443e225e1045a11a7315f04cb2229e6447904c18590fd1e434111787024ba04868e86b090445c358480e2e421ac249461098783a82418f85a43834bde4bc48f2c8f322830222e2f870e87c8d621088f20a079e5d487590edfb78c617b5876072100e6a4b17d7e16220bc4240fbfa8bc4c4140f70ec1e0e044d47cb70461c2dd406d7c3c079f9046a6202c848212661885625a28f61f50b0f779d)))
(br 171
(br 90
(k 7 12 0x10a178e404ad05074d41798829bf23c5c4b0b8195a831f0500c622f329a908c250ab4147297924040eb493cd4124a28896222f09ec772a3dac2421279890e070e9a8784d0ac2d0349a748a1c09188ea0811070cbca50e3942e65e2d79)
(k 8 14 0x17637074c4833c8764f3520c411dab8ae278ee9c1763522b6343b5700cf2439dd8b4856ac80e44bc209e6e4590e8b30e0a8b5e55c0ec74d634c5241d9e45c120f05c1e1d8941e13526904205a0d0844bc3a96415104420b5697d0d398af83a354ecd45748bc8f23b97c7e0d94493b84241333281ee079947cd10f839a83f90322a5837310483c39d097d68453d8430e2e2681d0eea04882626618bb80f7333d914033b8faa485ce80e2f188ec05cdd4451178086e1208423527633a14426216278346e961b8961f814b45e5e233ad29))
(br 159
(k 8 12 0x88d449a901cfe038b86e070f01c2674ad258744b112920cae79650420e630d4ecc435076a420d0816233a08949421d08988ae9d0748b1aca1f6548ea779d274241c828743f0ec967222521d8d4a21447f9a3e6768a4119d6f9310d4f241aec22d718906790a477347cc571aa0cf2df2cb6e4082c6a2f8421f524381feda7313295ea712d5b1a1f2915c4514a5817112087e43310b05eb41f359d33)
(br 177
(br 189
(br 90
(k 6 10 0x45d0501c241a978f81097828d40faeca4c40c6100856124a568c46a1f9b40407438748759090f0621a4d438750408838b4369a8c4a1052f79)
(k 8 13 0x48a343e049845e33a0bc63da0c68431115f328011d8592ca4019052c16039acea7f800985d577a2a706b8a6918994531a00824da035707ffda451482c073a920740c095f174da013082418ae8043132b08ca1d094ff0f901e220503c62ea1d1e596fc02df80ac21ab680a019f806726d0103ea1f25f0ac3fc1a12921f6038c439a84bc439e4e4037331ed00eea8f5f0440a15bace90e08c092ca47965c1006c20900db4590257ee40936a7c82f21cc7b42f18af8eb3a0ed74110129074f2cb8234a7452310bca3311b43c441b9882e092fa11a41531148e9067965bf6f7))
(k 8 15 0x291882f52014125e4398d08a1549785c7b311b5463f0d462e61e2215cc4523a1d83c3a7965004da13c3c12317313ca310d483e7969188280a1f98c78060f0bc7cf22e288128f003bea3050bd48ff8a327808bc413c988f22e1a804733127878880384978c6843a95c1c41078a8e83e309283cf2cade04213051705e6535214e61cc3ce4c42900d24212087206de0ac224806210500e1e65356d0ad37828545c3cb7845425e569e4c57465196140532f2884a14105f42650f09d5))
(br 126
(k 5 8 0x1e02de310ec822098ab80f01144c42c008785c5131ad194413135)
(br 189
(k 7 13 0x613485c2080a4211ed10422be5e2eddc3c522e85c0205909887ebf650051c98887752fed1d57c759d0623b0b016b4a47907cd597042e804c4770f32db836a18422e621f97454369083e033cb08282a358da425e07888080d1f03c3e2a2d356f)
(k 8 13 0x174457c521098994770f0c40283408620107e1abf050845eb407e42b3a108808c5e4650a8b47907889ab78208ea02b790d08ea831e46ade2eaf88978220f2de220a149d8b83e031d904427931094ee17044fc3c790fcd5940aa743c52029cc6b1a88822419bc1e4241a12f00b66411cca2422042c3b353c88988f235656fbc10d43c8d4bd7408884bc1e36884c50c1db68fc490bdbc52c25690828f22107c06569082821c13b17d5))))))))))
(br 48
(br 252
(br 140
(k 8 14 0x8afa9d6b04429953108a5a63359326b1d03b1d95075ae055c1f26c1ee0cf147df42100b6211036bd1a761dc1b8a5e68a34b4a4810f83e4f1530c9e278da2d90bfcc9d8e9a82b4d928c6361a2cb9934656344c8eab9d876084bc763f56b0ee1d3b990ee547e0c0d0a8b476214425e113105b1f9279684e05635105b7f278a8ee65e40253c05813703c0f129ce04bc2517d98290d07d342977014272fd07f741f8b09e04bc9d33210f225932640d8d1593932d91b6305b3093824368a10a4a0f3c938d5eb1b810fa9d1b4f2dad)
(br 100
(br 184
(k 6 10 0x4b199a84e4d39ec867321dcdc351299c581f32f939a2d025e09c37092681e0973d91785e3719c5b585f6609c9401138ee6a1e42b55b2990243f314f1b2d)
(br 164
(k 8 14 0x3a9f4038d0380f993b2587ee5e1787c2f031025e4a1ca64922d9745dc5ab029dd9812a38384a4f9cc3cbcc3179d95e22dbd62fa6c8f99b59b2c322e3e48161a7f80e55978be8d33c5047079f747655e5c9bc8116d3e352c1f409783e0fc6962fa667ee03c1c7612924b64b8499a4e6732422dc49048bc5b0f5919be96e07bae88c53b03e5c314f8d2d02d0f810768e2f950ec029d9c8761f320d8bc1b07ced1c3b038b43f141f51c84391b0b40e1e0268e39331f3f711)
(k 8 12 0x5c3a6682c69d84664d9129160a2f08b585e1392822362fa34ee544ff0dc222fc50c63797044ee64178192e4a1b1dca80d814453fd8a1d8171b02804d13b11994ac0d381f8d80a7f1bcb86109066c27f3f05ac27f05089dcc82f1f09c0c6305c446c2689a409c8ed998c0fb4534445a772a1d9b26630db2426c8d8309ce19d828090f0240e13bb93484dc5d47c8fdcbdac2c0b8d84e1b970940b888dca895278084a4e028944093ce60a253f56c82e22951b6b4b)))
(br 80
(br 184
(k 7 13 0x9904828cc0f0489d2402d04ccee249dc6e15091dc661e172fb0dc5a208a9884a1cc4a36010956c07474916cba21188285a3777104431290998256b014845e2c0297ca2c5a49ba5cc069240a5f22d105cd3f43ea28bc4071dc7c370b4fdd900103c0e425f2738100e0db32058e73218ba12f)
(br 164
(k 6 12 0x19ab9fc83dc3a869dc2a158c42221331f01790d08147783cc84d6923306c1e22de19ab8d63b41e69277210b61e23a207814ea770246211331f07)
(k 8 14 0x17b18ffc38444d66e018acb4fe46b18863361d4dfb42f030f7092d60e4a81b07cc8a83e5e06d2445770e415ac991ff87d04038186c1e0383cbc7706d25ac6b17a0c0ab80f0102801470792a2e360442e360f508a8450301f039fb90d0978088dc08111b01eea8415124ee5e018bf3ba18047e1e008d88e2988b62d8bd345a138bddd04029380a090f10ee012f09c1412421dc023bc9978243c04828446c17a686eee82d61601e021b1102d040082e361dc043c445b4100c1e212fa107311816e93c068de18125b1f41e2520938fe0d1b3f71dcea04af84e9a0789c4509733f56b4b)))
(br 90
(br 112
(k 6 11 0x5885882ae10316d60fa80c27e32120875b11f3506aae0e208c58c05c1332161746c1e6a2a1d6854e1342b7643bab8c2c03f46043e6a5aa1d5c6b71885a179284d6211f832f)
(br 104
(k 6 9 0x2149270090b868df6817868b4942d318dac842168d8582f59054a12f8f5f81531421a12f8f4d1420f11097da8f82847c16812118a1ac6112f79)
(br 68
(k 7 14 0x124b42f6379027054792e35330881fe92062b04d669c35a055c05f15441b1179124d62d539a82a8b17d68385e113c851359fea58961517d6a286617bc86e1517d680933351f116376b01c6ea24387b7517114f6924cab4148703acd7a81b3f70367eea20de2802478dcc8880141201212097a684217a0c38220f42208c5116b104041b51330b)
(k 8 13 0x4f371adc49ef0cc927b0b53fd77a4af81f5ef0cc7d6e264786e07f9981a6d89c61651fde2606266060b4daf13418836925a34466069a19839fa85a073f12080ef2ae318065a0c4228f2c8d8b282138c40c340081a6c682487da817d687b80ff0d0cc5e9a2da7030229600486b5140d22bc822028cc992888d3866ae0f2203996145424a008243c368a960236a0faac81e579607350c2250781e6591b075701412010240a2700908a21fa64a22200825ac3c0aa799d5621add6bcae360025f424bcca0858ae1114411c508b3f721088010b41a12f7987))))
(br 160
(br 95
(k 7 10 0x208410b045e6e51a0390450a055c114085ab43c061d38a22b92bbcc886e07f03425e018ec0f660dc42ad97d086e28cd5ab5b2fc52112b02c52ad3cb407c1e5e3b03d08360fc9dca8f21f8780e363bc511a7)
(br 85
(k 7 12 0x5883719cd8346d008241dd424da822355686c683e574d0d4f21ac6872512684e170090dd42a160678aa12120abc385e3758882ae06c1e2217a5d04630387d882af0226afc2c1f88822a2f21780e4203d98061b63ad91163721ac685e8dd12c42a17ac42a0ac69a9e47c852782a2fc50766a151790684d5214061b20c08863f4f95571d)
(k 8 12 0x13ca1411091a3142e443a8b51b8b4e220ea155957468e875b910ab210a6854a2ae6293c074fd050a11818d0fdd5a08216ad1ac5d08953b4f05e82178e84606c45700111c5508584d0b1655c038da723c7b5909a167911912e4ae0ecd634753cd1c3c82d9616d3c88dee0b4d42d795b1d4a21547b9022cb16d394ecb3500c2da7ad8d0832aa122c5e510ecd4391fbce28ab8531acc139fa0c08761b1443c51794f5749)))
(br 170
(br 135
(br 112
(k 7 12 0x853981f21d90e643026c89a3981076210789cf0c8b21546cd2f91c882e7029fed64283e816aa2c8401078894814590b5e283e45934e60fc19088b7d0fc28fa7907cd4d1810faf61f71d6dc2d06840395)
(br 182
(k 6 9 0x51e184a2f9429ce04d910a737d8103fb281353f70ee540d77d8f1603e4c823f26880e0b22be8fa831fc3127460709404070f81a10eca3010f60d1f35c5)
(k 8 12 0xe8cff56002b3d62e01c174e06e881a077d01ab2751fa107c56ec893024a114730b870f01e2a3c528f0c0d3b8ab0b4d813b6b06a0b0ee1702d6134e7035a5c81eefa0fc86f034e539e47c1b9ed34ee24e3c027f1ed861c2e850455ec90ee639a2c8513fdce048741ec89a7d43a0c875593fdcf0dac8b22dcc731ed57068bd9ad288ea494780f064095616354d4594714816384d06c780eb206a498600c0c397c822be87f0dcc830dc0e0ba702c0e457d214e67bb91f4f6831f8ba121)))
(k 8 13 0x5b1b8ea095f85917130a216ef26088841c3e83c3e5debb10c7e35104d61dd5c849f54211f984022b82d224f563c90420d08a80cc5106855b22b69205bef49345d456ada4d65f4590581c8b721ded48a595710405d8d3817a235ab8d923cec43063e9fa019e45b0701c3e3b1aa3ee45b9861a30383e049c843b6587e42cc9c08fa3e3b8c209870b41a1007ad8f9a8478fc18a161a712816a107cd43c0b4193115f00e1a86eaadc1702906035607e0d0f8202a3c4131486ac244350e8220e043ee7321a115c79418f8e938831f1344d06c19d966f20f2841a4d4134420dfab882b31f1d93ed))
(k 7 10 0x8c6111b0947e088fc0479150a2111f8d8557c5c5b558cc288d5ac1b9f8d4857c6b0eecc3b0dc281fcee646a7e43da4e1ac6c4a358a266420434e0b40a0e64ec3b0ccbe3e6a121d9442a1d8023b1128d382a098886e93510b1ac538d80446041579022762d350f)))))))
(br 124
(br 140
(k 6 9 0x23845a3b303fbace2287d0242338a82dc8eb23aae7624e842a2b9d84ea2c624d44627d2d)
(k 8 13 0x124175f0b42f91ec6e41d0780ad5186ad243b5f0ed1d5c3ed203a0da49c97d5c2ba88141c8503febc56ab398a8e2a249698893087ab0be1806d5a3d3cf151c3da3a4978857811b275418e51f14598f9248f2a3a49821271aa7273670e4e727da55b55243990902cebe558742f90af5a148139b39028b3990a3d097824908aece6a6195d44010285d8c0f014c431172d03f7d50d70c368c52601ab21c5d1f8a5e230c3f32a498049300c18c66739c51d08481670e64202338287e735996a0d6393a12f6f))
(br 164
(br 82
(k 8 11 0x1354214bb88e31148e87707ce877c54c948bec5311108f32c306d343fccb0ddd94328de3ace06d1c770f111505f590d28449af83c46d49d77062b1470843ea06a18c4d9089cd42bbda3aad4bade3a5e03bda5f2f3b4be620debc6751d08b782fa13b81e06a388ce838472fb498ed958bb4be623aa9c097d6f328472b01c849b03b383f9dcac0e9b47119d17d3a0870dbd5b20359e340d9c8ee1347112933)
(br 100
(k 7 11 0x1b0791a3a11003670899697218d06c1b2ef180dbc589be5df4cc3eb782390acf64139083f0c59af11c1e23a20e658ba2b1bffbc6511c447d41f5b919422fa1971432c28fc9305998db1275c64e9d4bf623ad780286ccc681dc1bca8f8a1fd1e644744ecaf02205b72052e66fa34892314acb819c0a5c3ecfa7ef1a0c4ec2ef18b30a0507d12d)
(k 8 15 0x1af956334901da48248e3b622d284921db921c9211cec8203b15769057960705401a390276158d11c0e3b0aab8e81e03a71a22d3f95383dc4915d7c1df4c487158d23b078e87643878380e0181e840f08f86813b1d570471d3b17c3dc2ca79924be0efa5e1d8471fda31a0248f32ae763a7d6500f0faac8110f2b41e583dc0d168060a19ed45a9200e0444033e99d3809e3018d282285a425812f06c1e2a3a2b9c60f0db440f578715e9c3353be83b7811329d84919ab9fc936030f7066ae2481424908c20967a111cce662383c45bc67364840088524ee3fe0ad083b4718442010f11d1079d)))
(br 134
(k 8 13 0x8f6f4e83bdb2619cbc171c9cdac248f052ad421d010a417398fd7ede0751c040c08a84d73a1ac25bc2704804a43310c0d01290e80d1c94048059c3a9459a37a780888261fd398ef9a0900b58782907d853aa2eca53a660ea382299a8b7b398cb70e8cc479d11e12618b8251708a1a1266ded6058870b244fa8ade059526b459d0bb0a253f8be510f2045ca93929111b1bcfa1386d466900a64116b9d0052e691d41)
(br 104
(k 8 13 0x379941402338dec65e00809ed00342de5e3e328244932828044e0380e5f66909c7ca26881d0b03be8e601048fd097908770481f25901ab1564e17c9af82a0343ab25e8e2ca6c2f1f6511d260596414b50e8b424b50e80b7928c611074120fa9f47e27687d8862131a5f55242d08af91ea41d014b21d478491c16858630d16ac8745dbc630fa841f11651b01a6da9042b3a909045522b98a3f425e15c8d0fba9348bc1b46c7f522fd50ce27a9ab49254221f9b5666716846a45705685a433d097af996b90741f6ae3b70477ab1f653b)
(br 214
(br 196
(k 7 12 0x7e5fa5fb03dccdc678b264ec0f094df1f8b8d8ce62050cc04654e9d88800818eecc63eb01e7e0903c3f032fd6b894e70a758028e12c98883f3989c121e049285f276ce024025f265459461f373212f)
(br 176
(k 7 14 0x6e16522c8720900a48876b170422e0ade008ba17008186c1e62348938d06e93b116d3926165209424090b828044901d5c7d0b1b6f00206149aa14b9b38d98998011261e471b2906388a078521398785c6c518b8288e278780b782e0084791731b00423c8b98781fa0129dcc0cc4441bcd82d8d29115f47d5765)
(br 172
(k 8 12 0x2614a33905f33e0149c130a1d80a1e27202905cf0c418b06e7ea14e6eaf2900a09576f990fa522495c1b39894fd4fadf16662fcb0c078b03b1f362b455c499d8c25d4111df42cbc74b10e45e0682dd8fa9d49134ee1d576500a0d1bc88ca297d00436de0ee05030f714ce824cb43c37479d24c0a372904a020b8db782d1df5803561cc051d265e1624c0a37291f46e0796b7802932fa711)
(k 7 10 0x3383f2fda5eae141b2781e1b85d91bf46010cf46011b19c020ccbe45a7e1e519d8881b938372905332080b2bce9a202ec45a6652148b4298d26c3aaeca7608e279ca185ea07171b093293340ede2e0a1284a2e470b43c0411ec5a252653b1199))))
(br 94
(br 254
(k 8 14 0x82f6e116e2d3bce9d9622f87106541480a779d3b99082370dc16745ed6005210d81269416b085470db23ac1e1b208ad48ff87ee0e72a63ba18947642f524cfdc5a3f85c540864c87473f73ba9054371b0873ba3ce8a4ee644449812fa30d1d344299f0ce6a4692ec3ed129990c58c0848786d610dd422a3adc869a73a92f0df522a3a2883e008240a1b9902775ac410616f1709dccce8a2de288a24e3f85c144988a183bcea9cfb6258a755c9d2d3ba9189980dd1c6c6222238870eb78d8a82fd1fb873a363c590894bc438669243af92a8e93a902fd614d1a4030e779d3ba1)
(br 234
(br 153
(k 7 10 0xfc442f0d894b311cbe22761da0ca85f4202f9470b43d0c447b5188f7b695097d48222f04455f5b1cbf74110942f90f16397e286e1103c4bc77086ae140f13902e1b58422504d7e42bb878226b23c846c337d51)
(br 159
(k 7 9 0x61044dc056c5848737a90b52a08b081c2188444dca4334a96e3361044d6a10718a22a1379d04a056b21c3a8223c0c071ba1888011ec5d2f32a915134527d43a8b79aed5254a207e5f3d6c711c55082251d931)
(k 8 15 0x610c20a01390060a15170141d5d2f0995480b08782d17b0b1ca10ff9b8e5509bc8b84549443d0c2515091af2ad5508013904b1cc123dbd56333fc5310628ae12e87709a7cbd97e6d0830e4570b7f806771f502882ba06f3a9f2f7560e9dc7b2eaf8151d0161fb4e1168dca41bba9dc0b3b823b6c4622c45afa524c90674cc01828431e3680cbe661d0c4be1090675dedc9c11f0e5e121b84ad6108dcba10bd9780ff886a4dd049c9504a220e085430e7b2f0105e6f88e2b64c43344715420e986d6410869a232a3352a119d044a664ec1f8ec4443b7a766441a91547)))
(br 189
(k 7 14 0x512f50772a511fd0fc85d04a885e092cc972d2795dd04e06410474d168e67463293b084670f51c302402074bda42f55184e094d0457c9d2d3b17c2a11cc2094d16d18e4411ff1b4423697eb4e183b21c282a2f6324c0f01111f9a907637094765b2a1aadd872f10e97810a199c766236b94044714088081469150566133168d22a372799)
(br 126
(k 6 12 0x17116eb141f10e2d8a022439d149da5f0c09dd95022020288220f693e387d2905d2ede08ce8dcc92e270da09a33b0ed2e364b83f22287522b86200b7be8de311b51)
(br 153
(k 6 7 0x1ac8263978d6511ff0b13ba937ce6c721978e86217ea8a38651946df43a93ac3617d185e25c7c511)
(k 8 12 0x875210c2e01a90c714443b0a8c474311d8bc0a1105c12314314401a9a30bc2e3105c42138ece03ea42d1b94a74624392a0bd48ff89917078c41712e288976751d6f0d6110f18db8d818ae9b412ce18412174f9608d617cd270143167144419527a30c206308243c1d3b02431668290a19522894a7451310c5da18a8db822973582a2e08a8b78dea83b17c786e2f170bc3b0a8b85e3b8f870d6e612accda2e0e12876fe01264842f6b77041a93b0e7525e3a10c01218ec7e6a43b0087ee37320a8053a2f1d6865f35182e67c731c51147))))))
(br 74
(k 8 14 0x2f01dbc3f2179bf5c37da8056f1f89985e7692508b51d8cd9c5121c53940f1dd5a6d3cc42c9164cde26d643387906d40f45310c41e44062eeb21dda862674e126d4667f22f8f8de17a84c41c50988d6a965457d1c27e25bad4667f25a8cc7cd70cd241c2575c2b493b459d02a7fb490823b49690ec93ed23d88a13b2f124752dd342bda6206c545e3b650ea8f1b0545e1e416f1d08631590416f6b1d104ac6e128c41c508397986c55084d27b5ace549d993b87)
(br 90
(k 6 10 0x940201c44c42a0023103004621e124240a01253fd0c47d9c01188bc37178f822312104c3c04d0c44964c1d0b5ac33511c63a2a310663f212a787ca107111b)
(k 8 12 0x89dc68150f8ec243b0a93f682a115f06f2e278a81e0aa38884f2d0fbfd89e084ce5c3f63520f8b43bb16918faac303d442697c7e54249788749311c500e421f934d4916730457c3388493eb2f918c22e753425e0b46e3b2f12c449d88b6440286d4634cc0f02804279b81c6c27cc9d88949b203c36be29e07c445a169dca867319b8bc873b88d081c9459cdc1db3978545a1859a3f369d85f2422789fbec71b07e5f23b8ff7c3fc70f11c531))))))))))
(br 164
(br 80
(k 7 14 0x104ad2637978566f338124c661530d425ed2158fe611940ff46a395a4cffc66985266b1dcaf0c2f90ee567265810fe4579e119dc471ff447666bc018af0e54ec7f35884360f0183361158fe013583dbdf407b081e5607c99da281099ccd5c6b15f86993b172befa8a0e8cc0fb114f6fa92de3647421773642a920ecba8e008788e88ba61084225ee0499c993b5f5507)
(br 68
(k 7 12 0x5f32d1c1d055640722bb88a061981c0556745bcc0aacd8a380722ec88e33cf0ce05240f70acb3964520411d9075f3105d8eae9ec11d8aca38457508c0eb2be03914c36ca050d24bc4d8c29318ac8af2c58c087b819bfc59ad15940ce5e9c5915e589ab71acbf0f75451644733076f)
(k 7 14 0xaadccf7502b9e1feaf68b78b1571a4631a05474cf0cb323a7667bcdc9fc8ca588762cbc988425e65571a4653b8d01c1d3b0ec0ef37232ed43a796f833b48e5f248aa5e3383edaa00742336708c0b6401b38473cc44d0a81c0cc8cac691546702b70ada82a3a4296e420e25cd29231033f512403c0b8406aa1f6796fa7)))
(br 124
(k 8 14 0x47154a87d2b8392e4f1551146c483308bf30a0c9d7c1506c87aa05586ad244f0a878724f20c551ea42389e9276308a82b42a508e4983498ae0ea2d241823d4aad7f06ae0c293ed2fcf8568303abd38075480ea203a2e851c075f0c22a5da1a4be9782d1ff1788ae2ad5e0c2d156beaf4e15c1c2afb9e17b64a7cf27ca83f31c7ece2a20d5c5f24be97d29883b5c95c3bd1830ad260ac58769e2898beb28a2028a236011896802bea88380060417a3060fca055219e04c74a5f974bf05084c60342fa10c7cda22da72f6f)
(br 104
(br 166
(k 7 11 0x4cb48db5254848a527ca988a1ab046db525e30804da0e6a462364690c2ae10fb0e11b1f90ea45faa5f9dead245b8596e565b8383a957b55cfa186ad7f736a09f2ff2aed117e5efab2be076e4ae368577e778d65)
(k 8 13 0x6f32828a26731008ce5e054022f110ba2a0a97b3d284e0113cc423cf97812272dc864f3100e8e5efa421deac77650136a178eb7809b53b81d7cbd3b8740e8e4a0622f5dc1368ba6d6f328da0909c622f5d5f04e43370547b2f5d472302e2884f5a4c0e8fa0e7e28e3e8fc45ade9371a1f60b8848697d576816be1ba3d485ab50e83a8e28848e17503fef5da590e8bb782a636501c9708422a36e52b650c2d4f311b))
(br 134
(br 90
(k 6 9 0x111b450020967012ce1483c441104b58dda80a0102475010f0120129250522214b58dc38358da281b028045c0c011251e09ba8d94a6802470482c85be83fd59a70ea7d59bd1b23)
(k 8 15 0x24d76288551c7d490fa4ebe1f57c510a8824e0147b124d7606e9d7c0d9ba4897a7346f411906f6c51ea41249c025693690370fa70d633d0c5abc0b377d2f24d5e4f044dc09dfc0243bb09c02561a50423263727d487f4110c46642f15a4c11889bd085d0280afe4fbb01e41129389e12566193cddae74010040c04958126e93250d64e13dd4043c4a8dc9cb12b80a08a233d5eec573715c4d9d468864f75af1b29))
(br 94
(br 68
(k 7 12 0xd63aa1854153128532198dea440b5cf80c37188ad886e1bd8942119b81cbc08d28462a559440cc57c1bd886e152f2942a288198a485e15578665a0562c6ff27cd7a282a0ad081511a507fc220788870c05a567b59bce86b051446c33010464d16ba8462d03aca3c920ea3911a554944cd0c0b828045131030b45923144170099e961c5907156f)
(br 80
(k 8 11 0x3c018b82942169426e1f610cde946c2d0100339630240a017a43ecb40eebe7527a5376b0221bc0916941f52943c7b23431dc3ea2ef188e46185d43edcbc2d0c2dfe268b43fc43b0a4d3e44d3a8b47d4ffc50968382688c08eb4a2dc8a9a2da921d6e4599af0ea4d2f12de84661151c4408e1a643e65b2a760142e5f60fb01cec7f03ec76c237a900fa8db78dc3ec774211c36676f038171137a515)
(k 8 12 0xa87f835f6d89bebc6fd12bcb11a25e15ed3457e1cfe42d036be6e0572cae2d6906eea268f61ee3ed249c60f5f2f1d4269d50c2bda3a85406920788c234306dc623b715c0d7cc4136debc1500f511b204c40709964462a7ea19d2abb7d381d50c2bda493108c0fabaa481fe151ba3d88d1bb08c150fb7500c3fdbef40197c2d2fdb85a5b9bbad382337b90ec22289b80e589baf8088fdac4ddd744b7318a26b27e9b8a20e1765e32a4a839dab857169d4ec219dc380e3be902333c227c9dc437537af29)))
(br 214
(br 64
(k 8 12 0x5a022704f5516ce85a52762f076ae274ed5435ce8a4b452946bcbe4c0114a854a2b802222d155a452a25b944572ad2978382203c6d4a43845ae740d8894821a550844bcdc0501309024147d402824b525ac2185c07a10de94d6362681c0f4ca84b404440241d245706cfd4fa6606c8c010755512dc2543075ac93a52897b7801b39fa8cf162f13c8603110bdd667004860311a513c036070a5a4fcf0369e27a140ccc2d115131)
(k 8 13 0x318d12e3b52833935118c680e31d1290a5628b2c4dc269bb780f0088944c6f42281cbc4f306e2f075f19c860349310748aca0bd157adefa178226e0b494ce111dcc8072f07486014dc0dc223422bec42b49aa98c5e01926522b2d0925a02825545e0e3b81409490924e2484aa994226ed73a188625e0ca9e760aa0e5e41a500e5f42136b561498b5492b3f924d147700a06250da48beaa0ed73a4b805af3b0de940162dac278c5265a0d9ba8e789e310250a056b0dd4594a418e58568a178c4336f077d57))
(br 64
(k 8 14 0x318b487089b89e2788a5c2a7e2008ec5f0ec2a92c20efb4bf26076905408a7a54ec2709e952d3b2b04427969dc9804ccab92a5a152852a220e13dacde74011d9842d930390e6e0086e364c9d889492a9301f6e432b1b821a5072f06727d486f32951b08c1434812054f2d1bb58aa6f813ae661698d25441b00e360fc81d0c5c4ca84514f1b2842d4f010f110120f4f05c9e979905c4f0134d48c767a51501e86152f6f0d3b226d5c333f5046defa9e0ed3e5403c585f317ab38ed3e84d913cdc21339785d6715a531)
(k 7 12 0x5e310628a18e584c9f8b783be8760dcde5ee5f0a867c27e201a4c2481ad584329d959fc876930ecad145993e5409990a9425e249dc5f556b079d0dc03ca988773797264b327ca9d84f370ee6ec60240ad60e4ca54ecbc40db182b953b6529))))))))))))))
(br 90
(br 192
(br 158
(br 165
(br 112
(k 7 13 0x28c0f7ce11b078365b218d263218acfe94010ad6c612d8e6020fddfc6197df026b74a060040c8c0d469c2064e9351426360f3d0368f04c3e1c60edf081e4eb6e95142c03d0c07cceb97d9a4639cdbf160f81f74450fccd09a8cd0feb94040feb346c1fd0fd14bcf3e66a7d0a3f0d4301a716711f8a7f46308042b3f7f53)
(br 122
(k 5 8 0x3d8561a308c25b5f818295a66147a6271e16c0269df818ac0e06c1e6e7b0b49)
(k 8 15 0x64d303159ea5c23298275a3e014dd7072c657a82230328fd30140f34c7de898414900396660fc34271e5623cac308a361531ac7898fc38ca3331cfea652a5812010c9e8120123959461840ccd738d9e87a0216c0c36fe2fcf4ca8f0f0cac21fe3c66a6328ceb430ce97e5b9923934f4654781e1ba1351f130644a2944ddf3d029240ecca5094375a294fe3696c68a3181e0283f4c057d130c63e89a294a410519002c61f20a680fc78991e830e1ecf51e05230b032013d07a025601646cc33029184b00eb4141b496307)))
(br 171
(k 8 14 0x7b17c8262be547e4812470b04c611fd8e9e813390280a7f6075840a029fdc280b1e7f0744713074d497ba017942d09e483a133d04c2e940c03864f44f4b2d4ca3a8cb18925a5db8cea0593485e30d416ea320f40d948f091d075de590080d6a7083a3d02f2a1464657f131b0920e2382469008c85869008980e19b31a4b7247f08f9e9e3291e844947875a4d4b30658d2c940b2cdc6051d3287b1585a38161e82c741d1e9584918161342d1c3d0047a590b1941)
(br 135
(k 7 10 0x26339a84613794877b11856e2ce3f01026090ceb8461184c790e0d0cc1f8f10435a106ac89b0805c3a08cd8f1cd9ab2249d4b232261e5988c04941f8183f670c834ac4506d983d0f8b28f19450cc0f14c7e3c27929423eb30e12868990e0d2343)
(br 159
(br 117
(k 4 7 0xa5932818ea6502d644c657b0e205031d)
(k 8 13 0x190658c5a81c7b0b492d0d4010c8136a4a08814ca18a8ae27a86009647aa2260ea2686252881cd2b155238b3413328638a89e838b3694a93f7435308b4245a79a8e80153d2c7a8a0720886128c9958c028472d2e1461e22650fae2cd3d45032c202e687b3d02b8858996a0911ef61e5a1f81421848147e279c9fd8391325c1794051fc79ae03834c51ee6a1c28a3510059c07229c20d3d2b82d0d2ee23a3e624994194119425196307c651ea28052c8c83c2c4c23f4c0e0b492d0e20670898e209878580f5126552229651b0a867a128721cc388a0d7119a392f51343531de7))
(k 7 11 0xf069518c8283c3f4a30252be73891e1d4f03ae37e1e7e105ca278bf41a4a018348c644119ea61fa2283bc2630306b88f61ec0c1c12ef9cd3c3d9643a1fa1ecccb206e21e022094c05235d03d198f8789caa60989e8a1d0f03243874ac3e4595f2b4c9d700869281a19058ac00efa1c560b1d2309)))))
(br 118
(br 164
(k 8 14 0x1a4721e9549c3e99866928e368928e09db45919a38921ece07c7f7d470fc7b011ed6c3c44ac1b0564eda0a564110d47079180167064b79a0c9740103390641a24adb4814acad812809fc429255870a57443085cd42219fc44351c728c9cac24311c2b0d211240a064f6608924d20a1d3551be060ac24e24879681b129258449691b5c43ab08752b46b693807999d5d3c410d433f250802432ef2888aa8ddd2fb03f23f9fbca9c50f161cc85422b69db01f6923a95cea3836a48ac6dc1870f1d)
(br 154
(k 7 12 0x365b0013d836549c1c88cf32a06a9a1d984a87d2b0ea9b38092a0ea9aa50cb6da0e59cb3174a8172191d48281b7d0b66b7d2b08e570054c96fa463895c7d530a6e31a0b8290ecc2ed1d0c11a38088edf5d8d91a36ab9556e4455007b71a1f8b6d5c7544171662e0a02eda0506ca6e21e60188aa76602238642b5f02e3fa010cd9a180f5f0e8b71f13e9187f6d2b5b11)
(br 182
(k 8 14 0xc219057527e3e88c3f0f0f6728d3a9f4941f9ec3c720f8b8967260fb88c1f171034946d7f472cc43489c59c3a94b048a3a9c4ad1e3c54c4907b99722248927b754f11bcc7b6d6087167751f11ecb2752cd25f5e49d0941fb62e8fd0efa16021280c172308c062e865f42c191845c11a446423175b790502e7e3f90db4473f872253f8090c12a88ba982e0b9688c3da7c95645e417488aa59234b1ec461d0b1b)
(br 176
(k 8 15 0x1dc30140d172d2a82e2a85c92020c85c144707447be0b804941e4e4880324ed806493f11d1b5705d1ddb003052dd33e858050d9480563db023270d8b803b300d8c460afa9615ecc270d9540b22186cf409386c5c752b98c5a1b0b49d242480ecc01e782032f18d2bb188c13bd924b4142355d304e23318b87113d9a484901d988c46819ed8c15f5e41707e0eb68781fe7b2cb88231738c99662ac888c1b7944bb63a8e0269a442b3300256921ec1b66069ec8c6dbd834b45c0fb6588e6d2e8376c749c2ba4955222d1648c65c88da4ddb1d1b53)
(k 7 11 0x5300c3d80a993811dc50e02a67204b95a5270d8e2037951c3607466171f32393a9b6819074a673610a61a2e4e2d5cc73171b033572ae4924160b42e542fd40b74e53945f14238bf7241623a4e7a9809284a1286e0401d985ab42daf88361f21c91a58010dc082e54398b94a1b109cc9c0f139c305)))))
(br 142
(br 165
(k 8 13 0x24d29c8e6dd27ce74a210d82e18f204d0b06c2ef2e7861342c2139bcd486381ad85c423f85ea42731b99050521ddf2341306e1908523603414ca1d793f0d229995492cb8320684ca30302c0b2919050363c0c85998fe2d9ff1c69009fcb7922d9feb52504a31243a010077e044d017742c4305c03024b0142e1646008c38e4a2180d468eb4892020f6036524e1804055f1a37951)
(br 159
(k 7 11 0x253597c97c254d09664011113207e97ccb8044b52014a4013fa487b013f90c44e47f3c894866b650fc4a6b1fc294b1ede444051f8f64a1ce55adbc4131c8950c4c9d6e59539828e47e0471437bd250317)
(k 8 14 0x9f130baa21f88b887e25170a2ba61016a23207446b261016294d0e88f0438e08c846213c8681607888898b822925b4496165006c27227d85c41d023829a231e442730d084e6062e15d3451d485dcc6b391e416a232ce0195a7965184862b9a47206921fa8d5a28b48e46439664847b7912a06462eb60a03c4e52a01acee23c87e1632494102f02248fa32172bdc42c190b8f692f2a21189426b89267f39c90f65baf891a944d41128583249791101)))
(br 134
(br 152
(k 7 11 0x244069fe9647c72c1a49c0a1fe01bcb0f8ba92acde8caa80faadcba4e33adcb20a568b28d4f5b191a44f349a8fe21250f48d3a87ee6d24e1fcf49eb61a0281a5d270f49eb69a520c8364a1f452324e0b2fa29195b0b)
(br 172
(k 8 15 0x4506a396c11ad825294716c3cd40f104c3c732112866475302c8c249530ce4130322e8fc323ce4454395816438349a521f53a566d89a45143d54c1b91f164d9f0dc37c345b9908c12b5a8646d4f88ee617130f0320d8f11dcc15898644515868b9285655059193825450181eac31913ce2109387ca441905918292a5309b9a0d38c2b0c194702f0e128c937ac1141a4a2e39544f4aa2614ca445ba9cca63d459117aaa0b231b)
(br 117
(k 5 7 0x5548e58a20d85c442ccfdaade87baf0ea51afdb4e80a0d814441b517d0b)
(br 107
(k 8 12 0xf04805c44941f260183cf50c0c9c872861c8b81605c43750f0942e06a1aca28452c834f62e3aea47286522206794191252a730fa31cc842f508a1845711cf943d834a481592517511b036520f03d4092b1c9e9380f3e959640fbd0750f1e87d8b20bc4643df5143e878423ea28f475115f6b40f8ee9f53c3a93495a4bc403cf466595123c1b591997b81e1b7511466597daf2935)
(k 7 10 0xcd1a320d3d291fd02a5508e40a03cc341c87997c64f51422834245fc98880907b39a88a34a88b519069e939582b0685b0d4509cb633c621819055101a523ea29a9081710ca43559158680ba88285214b49a8c9281a3508a0b190503b3)))))
(br 126
(br 164
(br 112
(k 7 11 0x9ce2421c89d4c711392816edabc9c2757030c30e5d0a4d61204c3f4ba0d4f89a8d032703f47e5b13839eda349c0da63c0859c8612710a6561a40e349db469109fc86009028621928267117883e4843d414e3c4226822a6862626886eb823e07c2187aadc4c2ff079dded87213af36e34691253c4691fb570347)
(k 7 13 0x2b0244efa0d21a192b1040626049b4ca69230244e0184e263e13c0806d25ba60da4e5604e3c34a08c872691a49caf4c1fc8609139a44da71e1840ff13272b1f8702f1531303e273a29884e219049024efa8a1cc844a0491d4c0d3881af60cf1958b439048651f27f8c0f37d932d8693bd9b32422d819381eacb042430f5af6987cfa8e2609d6cba07c8484309652329))
(br 165
(k 8 14 0x18ea56b28c3f69410130e80125493f13ec581ea5952f43aa302028947e168132d7d810b4258b0262bc71f604ddac25079b7ba7d5111cb65d16dfc032684e8c4d0c9fa08583f0f1025211878b8230e8ff85a1d61a36068c0b22a04040082452e6803461fd1f32ff07c130b37174029a0ca1c571d05fe1ea391302cad1daca3528fc098583e0b2b7f41530130330c8c147e11c2e521f33d8f164a05c024a6d53009c587ef4c0c8727c4a349f8684cac348998b3ffd31572c645f299345a16835a00226a6230e51a6105009ad8186457226e0b6069a03cc0c561a19413d)
(br 161
(k 7 11 0x1846b40ab47a1a779151e260988c823211844d641046410f35e9e887130648c835a4f90c06160e8ca17030cabad857130049404da83a45610757433c60684d5a3d04c2c7c1cda8051e5d0c918aebd0c9c42686e425b5f7008af1a2e058d6ae5e9e9c8180b194167)
(br 163
(k 7 11 0x8e54a60c96d0f3911c9412c0ca8260359dc4388183487472503ee71590748a5fa476d536b07d81570e26d233d1b7ba7d0b39487368fc3c7d7108a7b0f930ac3a8ea6a203c0f2392e480f1143ee2ce3f88a1f1d07cad1d4c7103cfc47250b1105d5eb38181a07c39583938b395a4a320643c4d470b41)
(k 8 13 0x4a845c0b3cfb1cc96392a14510164b17d604b1792810584a8e1ea01f02a20bb4b032a0cad4c90f8b3911c0fcc9f588f2ed287f45f52fd09f6cf021742f0223f281d4fb2fd8b39530742320e4882e14f8582309033226e0743c0f2351209ead812b5e480f1d11ab85a23288581f1d33a9895298499aeb07e9284a0f04e04130acfd4c16220450ea609ab82616a326298a6da1b484061b4743c0923513d43)))))
(br 146
(k 8 15 0x13cbbc92203c9cb6063412d6b24119ead81311aab2424a8892109cf2546249fa0bc90a119c9e939920988cf42320d68490ca08b41923790569134298945c4c922489a69919ead92e26867b5a99a4d36dc0898b89a117a682271e0188c324d3d0065a2da0a49384611818288196a48b21734cb67a51131b05d0496d3449194109c121fc2e06925a3d83206460c84e7100c5c32ffe0c84d0377a3c33a620de87b8982858262348817811e817911684a46f208c0ca10c8fe0fbd130b1b0a367710c80605968bd0b13170511)
(br 122
(br 182
(k 7 10 0x2e3610c2e360780a98360780bc8023f872860fc0c5c6c078dbc81b6516c7e1e6a3f20781e6a1e45c140f01002720fdec3c0d3d8b8dc081e0781a3cbd8b8d81e79010287b0fdd42261e6a3e1640f7b1b01ef6020617d7b17050b)
(k 8 14 0x16f5a62602e5659d305ef417790d34c1b794901a210786c3ed2a0da982e091383d445d2c83cd47479194d406d94d53c24814cba6290b64ef32e03c6c0fc0c3a79a3254a41e4e26856292ba4893db1d51194fa1d2c8365d290083cd60634010481747a68123aba0783f1b1704a3f172493bd8510b2c26b8b1704c2413374618103272482858b60fde43f0b40ab404568261612288b92414391ec1a4ac31e4308285cb8dd0b334c22ee3bca88f60d412703492068e97a2903f4060d1daf124db1d8d3569))
(br 182
(k 8 11 0xc5668f6069edc45c6c08ece4c0d0b8e59c389fd146d0d3da38080eb09c9662e0a05c368a0d0040f5470d8da010dbd87111a38697e81e598b952231b04c9a0d4795002130be4351dfc8501e273f2686068f20f1b4727f601c283946b6935fc745a864fe3623f34bf26bf8193ecd3f8f78e1e2623d0a7f031b5e4133d879589a194110a863daf4be06911cb8e0788e6d397f0148229cdb7235b)
(br 190
(k 7 11 0x2d8b7522daa4e482185cece0b846b75206d216ff3b383a1311ad85f1213c88c5e6414118b842ce1ec84067911c8c046fa14ac369fda14740f1300a85cd4993ccd49c891ada881a392f9341d2fac686f808c70d0377c864d4429098993986adc0f8d1d5b35)
(k 8 13 0x2e01017391d1b0da720bb29188a1e01402cef217c2339673506d028e4746c0113802721184b381a09874460a2f3206c741306c8c1b45026363b5e0981e2591d3cab84611812171c8e8d9e5554438a4acc465a834931b47d4928ad65a966090d910da09433ac72362ec3d4564ea2ad49c754c19068da05910a64e288c934270db31b6a211d9cd40f0db2a36a99446d0c10b385f8bcc8daa2360a1a8242105271d8d16d522181d11d8abe64140500d6c322da6a0846b106c32118483ebd440250c710151530b))))))))))
(br 60
(br 142
(br 124
(k 8 12 0x4e1b09c020cabe32f19d49c75010d2b0348609aba5b2f1d4751d268b8758d088c8282e1d4343a5e02034ba288bba8ea1903fd755d4d0511a2b0d6500d3fde34e9d4410ff1d41fe5e3a4f820ae0ff1d329380d1d0bd64040b888d84e17184025b9fd09dfe408ce96e59570225b9fd0b5fe43fc742d9655c119d16c3fd7646084025e1109cb61fe009645dfdc74dd839119d01e343cc140c01a5ec25b270060d610345c4f2180f30ff035b0502230a8f489a3928ac8340485104e459250eb2e11051b49)
(br 184
(k 7 13 0x5a8acc3468181ba7190e21905138c4592f0c452f48acbc2bc6178547c46ba41415178422d8fe970c15e915a349c0c1524cbc4e4d0c928170c8a8da281351a060b8600df40d752f8c29a5e095842e1b1507)
(br 134
(k 7 9 0xa4625c106d2413ea5ce5b0505c6c0c164eaba1b4d0b60a1460a824e2c814d62c888d8c992510040c5b009563f274109c6c34a4010b60a0b964040ca92da4c2f011390926270ea59088c80928a9150069a548c8fea939111b45)
(br 204
(br 152
(k 5 9 0x4c1382819241c9a47101034570331670b413019cad8ae1a434b49c005d45a1a5d2f1d)
(br 159
(k 7 10 0x13114e41656e55b42937114be5a9644c47ca803520ea3c2f86067e6b0061300c264e19050062e01939f8131d0dca4e65c3f90d940117c268672749fc861f818b8882e2684c0b869347ed14170715)
(br 187
(k 6 9 0x4d3e018340980d9401a905c2773c3313f30c16e183e60b96ccb59862905cb51b2e0a3880197a8b8284d710111)
(k 8 15 0x12ab600655867e0170dac01110a4011fad49a8a18414ba011d2f001672da28a817310a81a61098ce320a0bc3432178e8080145f05342f0bc7e0517015c434068b8044c7c3c436ad80709ad8a8268b89a594f53986469519fb381feb60a38808b3a6f4808151797e8029a5a834b6673f4c9380b51a4f5c1398fcc219670502a2fe9010f10025e014c43082978022ace0fcc339310a82f248643fd2a0ab60a80e1d2f27a503014271643213051714a4eda1ccbc2a1793ae80a1c85c440d2c97854045f09c022605c32262b818280305254c401111a53e032f1a40e2bbe4a8442a1487405032fa55b23))))
(br 214
(br 74
(k 6 11 0x2944a4e6084c950312a06920a4a808650b86414170100c610c8049413009184b0a4ea2118920281838ba3a5e309b402a5254855110aa21e20159e940cc433ca92a656b1b)
(k 8 15 0x1708c4a5e148755f746e08421713184230d0ba5e710be0864734a872a25d984bc2206ce0684c1703e9050212d992970c251080305329269423128879cbc1d28d8e61738181d610b928c1098b91a8938523691842a893ba40cc42f0bca203118945c1288ca48a2692ace060a1782d03510bc95241089514440406ca9ac5b834746b45034a4446c0c9382619010340d0986414620c8841da52700f181305164040ea8939182199dbee54d6052df72a04a339a392445e6431a5111ba7))
(br 74
(k 7 13 0xb95898314caa4fe24fd0fb00a92548b9f88196802918665925c1004151b4900b321faa4c452aa4620f1050b8a859672976cbc0c1c130992883c43f414640602ae80cccaa4146c193a51a0659098b9485e05008842fa500ff1528f4964420862a51e90f111eb627a50305e515d16404035b23062ce1f938bc138e69532b682029645205c14da19964fc0c59131b1d)
(k 7 13 0x8d1386c6400227e311904ac34920faaf49313814376a12904ac4cb412e08991b490702c9197b89aec8f2482f71933e3022263f62e932360d99c88a9118d2913251050082e01138bc842e8a8be9454888548c670096c4e2f4102a11990579c151482e2713a91b1d)))))))
(br 118
(br 122
(k 8 15 0x4a09c7fc86a4851283c43ce0841694490e8a80f010d82f3209442035222088f69205311d22e74a4827031d0478216dac62060aae0682127031182a111b0c4679503c0618a7b9783622088f62e2b4a3a76c751fb1f01a7b1706c441b049b525f724125324a1b6d124152a3101e31a7111d34a7d03e9c492e84a1a057487d97c081b009280d276d034240d2e96a1586848f60d127a40455932f02e36223698a987e0501a7b172a8029205b7b61a5052f0c416cbc6217a50511791742f078887b0f4900c1381b083d5409dec2703610535)
(br 112
(br 194
(k 7 14 0x138364a688db3a863a41a3d18a8e390b83f24748188ea40421d28421721e48d88823b685d0371011c4da3603494756d2710a55c9034bae1cf096b0ac391593842025e00db41201d984211598bdc9a7e621f86c1b04c2acc43024ac095d6715)
(k 8 14 0x1b028e49a269784310e8c268fc3fd9c0c544c82a5423392a4c44d5287e2a5232943cbc518025b1fb3818aab93a17846ec1881ab954128255caa31178108188c4a0f011b45d711c8d8897b855088bc8c110f0865e008892ba8122b988bc2e88c4a21010d88a6e481b1249409994aabb0c620865ee3604a5ee4d1b02d3888da2f715dd49a5f023a93402c0cc843521b46c4b1607d456ea218ace55443834bdc0f7526888862b153d))
(br 172
(br 82
(k 6 8 0x44932e804125e05c0a5f5a1a4bc06a3889a8da471c4932f04ac88bd7171c4da66429b401711153)
(k 8 15 0x59452f924f60686494577489abb27238021e60609c020902a49ec385243ec00865d47d4940244a05493d97b9f49a5f1b0e44908aecbdcbb175edf4495d836229a061f206914f602402028c8fa802224a2697cf6551b1f49a12c16ec0b8e4156c4b1ecf4440e444284802092f368276d1d4fa0270849285b2f709d7c0cac2d9a9740a1b0a425260d91cba0906c355d23824bc57c4088a4aa7b1b498bada0b829825509eb16d261b1549c1b1705c24270b82475398c96c170c05014db823e80a9a061385dec0cbaaa808060140fbc4704a19c205193901a7b6d2b23))
(br 182
(k 8 13 0x3cc5f1fb1241a0a8c852492fbe9285b5f2a80a5b1c405242d879bdbc92a0ff0b82502878a542e1f2008f253e90f3031649a1a8686a5386af8212f1887959177b14c6a063e0d8c5020da58321b00a98060f03c64f6442dac8cc2960ae96631174025e10ecc5c5d218051c345b0082e961885db45b0087bd9183a8be490c1c4847b3a878fa1f25c92ac7e4688eeb923a9ec7f52f2469d4751f1b59e1f9bef1664b336d4a980867218fde43f53310011fc90fc02a62a084328659894f6022655212b9695b56cf42fa34ea33beb683c36bc88c1e5e23d97cc1751f352b)
(br 92
(k 7 12 0xb617199540a02834f611ea532b67a2d89401823317553170295401a18324a7b66024025d1146454813110e2a3101e2a317517054ae73a5a055a0a00d5c1fd287fcea6ad332a88e5314eb4a52989e0d90e953fe541f55da1cb643a341a2da2bfa90e0c8ae34250d22f28025b7b993d67)
(k 7 11 0x1f4389b55e34024db821e797510c4a10c2e062a114690d25350944906886062a368348e7d3c9aa7d99164b2b8293dba872aa6a028865b03159ec544b2b8f617b9d554d405608acf62b32463d97c5960ba833029a86adea198c54c052c9787b71178b30a051523184228a81fb2f18a99e415055ccd5643d80c0412299887b2f3894c545c0bcd42af60305b31f))))))
(br 134
(br 152
(k 7 13 0x7e7fe0551a9213a719059469e9ced21f91ab69e3ade823099d5a46b1d56d3f4c0503e446139f0e5755b4f48e58caa8251b1d49c34939b822ba5bb4c678d32dd4147d4683db727baad84e07994c4e5509d880a1b2d8d24e5ee27be84a272d89e69358d0021b2549dac1909c239600b4b38024a00afea32b6ea1a1644c108d8ef0d01045744f5b754d29)
(br 92
(k 7 11 0x6ad4779ff87a112ae58d60a899569c641f8d8041ca34231533a7030193db312a7ace0ea660cc6eea3ea07894376e323a9f435acb706e1c2f73a9f43444a4094f6cc549cead33150320d990ea032a7ace03eaea1a3a8c839193d254fa53336b0d63d1d404341c8d8147501191145)
(br 117
(k 6 9 0x474f59578440cb4832514f07559bd11027a6ed2caf417030f42769024b61b4f0369e6eb4e981fe75bd196b55)
(br 107
(k 8 13 0x426908514108d88a2a03c8652592aa3cd53c19e04d24f293bc0f10baa2d7881005a404c785d176c27094060206b2c0117ea160472a8a78171380a28d9981e032d43236aad6051291d5161c3c03d0ca40f459307f0bf7864862dc648796518842e43810353ca47f05d64750f10c4359079fce5146c4304a1b0207a780c13c961c6427c966dc2f726f78952790c941e7175450111)
(k 7 11 0x2be3f4fa3edd83ea2feabf8c4f7d7506d54641f46ca4349a1478c4f752f8024f66da81b00f189501034d0244e618d86a28212684a1a521d434027bc7fa1bc6268b21a4a8a148ea8a1e93c05008881e2536b0141e229afe31ac778ff4b28a3a964a6bc94644326886051903b3)))))
(br 158
(br 112
(br 194
(k 7 12 0x431ffa31f3011e50107cd0c2e3f799002309fd8e36234a1849d6600ba447140bd04090d8bb8e00bfb3d2b7d8172fb0447f67a9002221f802092ece98e3e6cf4a0025d0fb6708e2afa867c532c7a05f14621290cc567026ce2e3f61ef1ee04c02ce02f0e263e3d0fbe7)
(k 8 13 0x66105c7cec552e580656c0243030d8ff87b80fe719e9400f3a0b493220f3cb8861748c1e036700d6c028fc0cc528ad44c6d3ca91cfc32e0788c8200d9c03852087db4846410786c669eae0785c710101b320ff388a0683e4ae942403029142b0d007cea567186144383405049c610af8c464100ff856103fc2e0a06b607d5841f55a8c8821a03fe156442f3a951403675c49a24844b7c6388150a0fdbb031b3d))
(br 122
(k 7 10 0x265a8ce9c5e898b6430085c0c3dc1301e674e9e4792403576903ca50f70b6620904c3d3c03c40e8c1f2e01867b5158ba5b03a517505a405cac34054781e6606088110f78f05ccc4c7f244917a8921e479253c4d0b71e11131f0271e496935)
(br 106
(k 8 12 0x1a87a4f2b0075a2c9a80f35004127a575e15e3fe30d0cc6509436663f65305cca33ad0123133329a898f8663f8cbcea616c1201990b609c7a53d91034320ca9805c027fc6250d2b0374601061171f0087ee941e03c5ca903cff8aa5430cd32315480a987f1b079a8988811a504a2e0982f5e9a3e2bd2206308278c3e0047d340114b5e0625193d0940f1268f9a8220cc88134d1f53b3)
(k 7 11 0x8cf41911904ffc1040d341ea08c8560fa9ec1fe06474e3047a531901e9e33906b4a63bd04f40c3dc62818ac233d08c275a3e2bd643d27abcac0f72c65da2b9116456460981e078095889923ff07ab21d70426323096c0257961581319004acffc1f6004acf74d0407e1b8f417b02e2704869588f088fd8675a18a1f71e3303f0be2c78ac454c11d9e3c0f1135131f87))))
(br 126
(br 152
(br 164
(k 5 8 0xd07dd3e263ee121c27348681f8716899585a06658f4c96919)
(br 154
(k 6 10 0x388252a15b98e40a008750197c646c94018646dac1d1588e010317d822b03f524649c07af442062383a1e5648b8425c11340cbe2b195b)
(k 8 16 0x5a314f1a403a312946b628c9c2151adafad4a9445b593e640315864025191ad205008c59c10818ac324bce074567e548ff804c7bb58324aaa5323ab69e03a4f521f8979da55c3481806348c82832018646c941d0c9340ca39287fc109864561b472132b0c8fb9c40f0370b38081111c7316021b0be62fd1ff0bf43e6d2398338e9ee9923c32e18b096b03c264911c62561283c2511cf8c873c20c8028e0f1345a6206b79233c0c8e678c81f8b090bec07818ac7c04a5548079ffde8747e41ff0f71dec11d0181a872b1f275311c62234a6564e2f9193403eda4e5b04eda02570e338024a12ad8d2cb2719ad)))
(br 182
(br 164
(k 6 9 0x8a0644c0d0c914af8c2d0644c6c228983f25a061888e1a002268a9a148e2570e3e0d8e4da6523)
(br 194
(k 6 8 0x567e15b0864158f89843358fc98b021487e0621898f8e91c8e94ac31cba44d146c14c08e223a7a85c8709958f89d1d2687217134501)
(k 8 14 0x17d952991f9033221303c8c4d2fa8e81b47188321d0f8f94f0269fe26e28060102cc80b5209988f8628da9fed603446130ca7fa8926066443a2309e3d28d81d018b94a37190519a060f118080fc6c0cb4c6069c778681a1d610c8171f130753e431ac1d09a1c08268a07994729e1f84c7c0e97d9140f3284a729e2f80c0321898f8fd81d2fb08c3a13810b4391d0644d3c131fa71b092c20303ac2e207406138104d140323c4c7c5c3908e9c6414230f8062517046da72108951c1911872751d0f01c9)))
(br 172
(br 194
(br 214
(k 7 10 0x1c8243f28b1fb9681b00b6e281213807143693824025a24a7dc5f66abea005b41c48f5a9529229a8da428fc84e0900dd8360900a496b7d86e47368da12f48d82513389b404122e824027310a52456fb354fb)
(k 8 13 0xb8e4124fb5d9259e1f9007143687e4924e091b4057d4012159e13922e8241fbe792adf7d604c7c8a021e95ee8121c8093ec39af981217eb0f774d7cf3f70da4e1b49c2fd2395b404a3008025fa8539c507c8a1f907f435eb6e86b9e7ee0086a575a3a735ae368090a451fd24f1c09c859a9f2b008fbe2b7d83697f8dc8e4e519cb2672a39c83e451af488a11db47c057d41b008039e009c8da2e1a9b51c2691cffc17e899c50a3f23d07201131f09c98b))
(br 164
(k 6 10 0x2fe8691358c580fc589d780f9086e2d141900cac03130e4ca0864cdad281024da65dd235501329690070201b49f8902fa0244c0506c2dccb24845626958b1f2d)
(br 154
(k 6 8 0x332223158378109fe127593fc177664a5628934f71bee8af02a248874461f17f5034b2a028da09029088a36c88496d1d1b17f4191581a19911f3250126e6d238b)
(k 8 13 0x4f098f79901b851ce281b12aaa78b11f998b0998f702427fc2a546c4b169e69571269fe5f5528020905c3e64ff1b014134b3208ec62c9109847766e1b40a1280819051b99124030cdda8aa80a145a6aa324d07d5762600cb40481664a34e920d8494ff254ca54bb24a88eabc09020514e129ee0d82fd1702e4a21690504c467d0f84cc8121cc1f85091c499398b8290817051f4131f0911c454fb248092817250e62e0a0bf5d4be7d04c7c246e2f241b8166455510012327d0a36a211828d7271ca26191b35c477301258bad))))
(br 122
(k 7 11 0x10cd203f867e07cfea4c44a9453cd2ae06e64621183c1d1b01e36271881a880601875455e0405c7c14093e8123e360294a0f0d9f8210516e142180c7cff0c0d8ff9f40d9f8fd483f2a63920523601815301a0074c4c9269b504242a1869098f131f08c13898f9587f906cbfc1b109f842d226521841b308f9889c108db28c227690335)
(br 112
(k 7 13 0x2a5860f83e95af07f0e5f2413cc80b8601bbb09d8c0a8d38250280a252dcc8e4bdc0289473822b75268360f70a5d44a9288052749665520788c06a3ba018fd89e9021d4fc4f4118379e0f00c370b02a2ae33815cea1b68cee1251d2361147b161e84f03cece13946e91b855153)
(br 117
(k 6 11 0xad970a4d402774a67d29019e8aa574f03dc28d684a3902824f4dd4c9a94d78351315837049e94c1335291f03dc5227ab42781a72649981016b65c173686c120114532375b3d91)
(k 8 12 0xa7970fa52453515d3c14b8c075a570fa523ea6514d6bc0f37796f4e572055b2f2230d175a5313213b9996bc092389d0ea66a3e0d4a406452788a1a9480ebc139e8d43d4f06bc603af2b0be1a0f46abf0e0c6b4a621ebc2100ab48623c3a99a898f80ca8d38268669d4604450488a362280a984e970561922a8b7dd68059928aec05c111424030100b3229ca88ea2320191432639af1637dd4a88a1f991144595a54ff3d9167)))))))
(br 182
(br 154
(k 8 12 0x7286a1db4199308a08d7cc15ef9086a38b34719430c22e2445c17671905064461edb41a3093ce423298474a2ece134da1a599c49a8a7b470108a320681a22b58cc890e358ca08aa7b1ec0caf034b27bb929230ea3900a28ca1a3bc330e07f802ea8a1f6194348b7200d641a0653402529ca2d78e8d89a27d6eea32438069a208946644790c8aa061eee4a48c6d129cca20788e024175328ca474d13a755cabd647502e7f03e3452be1ce4741903432ea1ca1e178711835b40d43f18250d03c657c0d7b2b5b)
(k 8 13 0x24c022d8561f84c3c47f219283e4c251cc734a4d01c93c82e878886cc10869581e2113352a43e0da98860f704c1a4d438fe481911d3c09922dd287b1b2315bc9b879e9002f21a0eadc1de91e4347e41d1b83bd214876dc2b3c8623a1b020680231034d76c7c09f3c61a09bd9581af203c4c790dbd0ba0d811e53c7436fa56e7b130566204cacf22e1a3f7207c1e262481e3d8f89c79820dadc4cc90054c3474c10ea1f7b03edc4ca47b073920a0781a069ee9e040d5305c5d39c91b0bcca0f3503124067b0025e31014022e1af21ee14e1a560d43dc0f1889eb6248dd3818354d298d2d))
(br 190
(br 154
(k 8 10 0x1f0561951134250d0cccc883e0184e561a4d04b22af19b310e371f14532014a6e64416c136f7a8709c0a02ad80459068494d791826b0807ea7e379c64141ca659c040c82b8d0dc9134254f868679c9d048721c0403051c35216e1e64a2ae21cb75221c04b64396c16645b00a8aa93251264a2ae16ea4051b56e645b5155b9013a0e480a25e78b16a0d0361c9c73268e56ea46721c9c0f3680f2b095b1b416641c9c656b60151af1d)
(k 7 13 0x190fb6b1ac9941ad1ac15865550724064140d0c93a0bc82f1f07504ae0180a1f13069a82ad38d4050bbc868538b958b53dd38d63c4c07da8ac0086bca4827cbca2276ab707d4821a20ab9820c4ac921af23b721052431082aa4e062093441035700a060b86bc80600c14340349358d2d))
(k 8 12 0x2be30d6b0e88a0c8340d2b6b036440c8360959550b27b29af0a253224610c0a462b9546c5a964e4946d048459d629289fe3910c2e3e6c5059918aaa575139c6b9d1b7154c74f41554f6a5395815a8b285de43453de94e56260374f6a2b035e524270486b53898d982130dadc14098df4856ba092d61f67909c374e1a3a5a032f28243a647d290a252079a2c89e8654f00d4c47a68fe0f14cb85209079953cd44bb280a274d7909c360900c04609480a069a00e9c028b851a365790d812d8d))))))))
(br 48
(br 216
(br 152
(br 112
(k 7 13 0xbf54b70b3a4270569072692a4720231671280b315b2bcb7571a4b41f38d2717b18ae138d2aece014021b2bb38364a2b9f8587e4580a99981299802050b8b05b2b7526d786669572992f1a7a2d89c5b13ab89e6db70adc5b0dac8c2010dc3858729a4659cb60dcb9e8ce2f5315)
(k 8 15 0x3487c0f958659c06e9c64947cc5f04a01332cbe8250099e987fab70f64a3f1796f4c331e8badeefa9a16348f40c828ea06a493b1bc80b0c45ec697d323c1cdbc58ece5b078245eb202ab34e790042d247fc319a74c490bdb0270309cae9ca61fc7e4d41b0085999682bc9da51a7a1a4a616c02567ba604c272b3dcb1506a3236804ac159ae59991e09828ea00342ea05c10020547966844c562a13814360133004365b0365b13273d0b87))
(br 142
(br 159
(k 7 10 0x291b40bc3390a9084ff324e034f2e60a43ccaf322e0a0b8649449255863a0bd41464c31339972fc135916cce251900173492d4320a26c7805098f98e9382506ac8134d4507cc759407fa6872253df18b2190e7061a0a009fc3e59131715)
(br 173
(k 6 10 0x24b685e1733b08645a81cbc69728cad856a843f42e321a665523481d44ad3497b08d2076d2709a1d03b08172db481c64540c8285c661342c3e639c0978831f32583a190b1501)
(k 8 14 0xbf5b01e6b628d5ace2e0a2896cce0203a8d7e0bafc02ce00cc938b61759cb60a178080139a889a161a5445f5a03ff6c0ff1f8327dd0e62df189a3ecb09b522e0cb2c7354b0c378e4ab43e7322f2e0a749b412ca434264d0c8d24de3018287105248cc054401749022d269949c6d0343240818321301adba414c50ff91e07ab0c154250b98f99384d39a48087d80f5659467374c08285a65269cc9c4b4080ee82605a696e388ea264d2700c181c7cbc8416c2e9265510a373490b8080330c349c39868b92ac3190178632968194957510579)))
(br 122
(br 112
(k 6 10 0xb6059a59f0c0ba9298409082e4a790500a3f213c93816372e1075ed264a04a60e0b2f1a4b20b20c16360f15)
(br 126
(k 6 10 0xd47e4e42004d24e4a048054c538194eb20b2dc3553879948d80dd694c5935d3085031593d38680ff0a6236060b4d1b41207808a75907fa603ccfe9c0c520b1b49)
(k 8 14 0xa76982b2cd3b4cd3b98106cf2d3d50a8dda71240ba6161269c2fd3070c25d2704804090bc040906cc40f2f735901ee90546fac1b3cb38620917908b827dd02fca8105e5c94031481c2f138062e164200c5c12291b00e2ef20a138243602cbc2a9a0489c2a271e05c2f212705c420a078484a1ecfc3c39a8d45e4040fc0c531a2c80c2c0e77a3c546d247fc1a41e563481e982a3e2923c7b170024a1b0503662173bc1534009282a010f0fc0a151b01a4858622f05eb3560186c1e6d490427e33884bc5c250d8361707f818283ed8166074c1ee1fb907e590d4374c35298d65)))
(br 112
(br 158
(k 7 12 0xd25916e14ce06402ce7a06614ce16428090bb39e80b89b3858784e0ff8fe598bc510c4fc22d90c7cc0c92832b63bc4d0cf42513858265703221ae47d4b22626a29e88a4f4b87e0c452c85b38d80d27354ca6ae28bcc52503c3fa06a1b5c3fa327850711702e271f3d72fb0b23607a8b974023a4025da33fc56753)
(k 8 13 0x20ee44187a83c01e30b198c905e18123f530840b3f50f84e13b5502420349c130a67532f070750f3439980a03d5d4942c3cca8144a4f7b90ce0a09c240b05212144e5b0f09a697ff1d6e4942f711cb223964a416ea19f55949a375e0148409328d833349fa8d21f64a79570ce0a25c8b0fb052116c3c16e15a2970919d0a2640c3ec146c8b34b44b397258d0dab3026150c210d928250b0381266002da25c58d67533d))
(br 137
(k 6 9 0x1341a52453d04e7a0611454193d250545314cf2ea0c40c141e4426834f405d15344a2a3a82f7b02a2fa17d590d41753db071f)
(k 8 13 0xa166e4b01b0d0f35f97e7d452fc2c0d949140f05ca236029385c39e83d1a8eaef25e649ca41e8d4a61ccc349b92c0106e5cce44059b837690142cf43d06cd4cc7c1d5727a3aae4cca4478f43d43db94505415170563c0a2c84e3a87c39e858133d1f514161b4127a1984e093d250cc6d2c9e87c3958150d17c1c059b8d202859e8be66298f4168315131f0d26e4b0645614d9514541536812015082a2eea1e7043218818283834ab40c190f2706414ad2ba9c6c0228c0e0c878f983e6283a98a815ad97339167))))))
(br 228
(br 152
(k 8 12 0xcc3fd5bd38b200a9ccc642b018332ca48586359058bc4188346d492b03c0cce9cb41249c26d097b1bc85393959342b87b8b66ba71909ac6f3220cf2c1ff0884f422d804cc15ad9e85b619886115ad88e03422a170e1382baf5b16c445b0b09c2b08adc6827d505968b616a349c5b571e88b1f8b49d4c3f0085da92bad8538b6b0fcc42c1cb0c7e516728846dd7085afaa532fb189a998e2388080199005467fa92719cb6570598b18624f1e94c010c432b65d0b151d)
(br 124
(k 7 13 0x2b8edc9e8451f48922ce0e188dc5b0ea927b0102806622d8da623a8095a441c17239222b5b3d110650d18dc89218924141c0e988584f5b2e8140f0109eba62225a0e7270239e18570fc19972403069744d4187edf0d930340d1719d7406c19cd6c147317c80d0899170f60d17011163)
(br 145
(k 8 11 0x4393d22960a82a9e0561c993a839588a071f10e7a1506d872d9e83c8b382a038083d8798b6be0e1f9843dbf36c395845bf02ab9452e4a401188f42a170e26222283d45b512c7a09d260104c8998cb5853b915ca61621d0c875b110da2b019ac6804c5812a6d6008c444cc1f9886775469a860c39a8c4441c350264f0a0587cc014f9a8c59c54740084eda2d84a49c68500cfc2718b68e853aca3c3b723d9642c1d1524c355b11132d)
(br 173
(br 142
(k 6 10 0x1be1161075b451192855ab6134bc17130bc664ca1066d2a22d5842b196b270b60b6103ad2322a00d24811399d343a248ccce5b1901)
(br 122
(k 6 10 0x1a42d925a414691505ec32601d6981610d2c24235c78521b4cc16d6074661a6d692b27066d6778851e2b6909035690593c85de1984604088687403492b01)
(k 8 14 0x1c2876921c2cf43994c9b5217d6e64a2353309a7a4f48a582a478f6bc0ca3c553c21ebcf4692780454ac008a8f82a0116c026d3d916709e9608b5e0b8701707e94a1c175e439164464f40fa287f45158684faf488c8ad9992491e9a41261f2326e3d0b004120ac340fd14c5c649c8e9629b5c920b064ac4b11d4c33604a64e05498247ce44cdac158b9fc0b89a18e2098b828545b3d08a5e171151c04441ac688533d78990fb5746b49265b36858b622116536b0885916694094c23c099a7369211351a5385353309eb6308241906adc28440167151d)))
(br 103
(br 165
(k 7 12 0x146a3934820484147634167a298351d210143528ee857910ea9b59989d0f91587c6b1ec88358d1d0705dd5671026219a1c2807349aab4070921dd56700e570b021985ee885335300e6935194bc32868ccfc64926041484b48502c07ad41a88ca015690b425e288332d0b6453b5a4e85a0f742fea417c33f10a73812f2163)
(br 161
(k 7 13 0x2b90602418bb18ccad070bc72248445c07312cc216d3255a215d1cc2f211cae23918878b0872713f074b219147bee62581c7a422faa28c2e2216c692c1118838920b888c58c54b88bc63038b8c4840c9f9b43134ae80441b1833221d1712eff7c7ccb32eb7c0bf665a4722f18c08977f56ce5b82d4f3248643cc2d0745a1e7be3388f7487995c845c2d4682e224bbf5b)
(k 7 12 0xe566679117cac391d09a3810c8875b56c1c83a11474300e4205888b836eeb24424f2d0fd0ac6b61358c5d2d0b43a110767310491d337483aba2583a6d0767065612d01e65733038ead9a9660842111711d06d117f37442f6b614db4189f9b473da1885dec6d7f144221a9457fcfe2890b740725a9b8b3851178165311070bd8c3533e901)))
(br 82
(k 8 15 0x2cccc316839f86607051c4418b8288e0204c9a1662220029a162841eb40f98025d4d5ab18225b065e0882389c4c74cc5f26866117b0e839a83489d783a34898669a0a068470ba6a2889e8173888847a90b9f8130b18e0c0ba84445d5fb1e4ab4bc175c48e86338b8a80e05c460c16888540445c358f24358bd6828b33258cbc0408e5e3f4d0544c3a1600a328be1b18ce2b92178545b5a620083a0a7a0ba3a2a33194b47b07350f103a7a1e8587a35008887a1b5ac9c110104e3a6a660749c05b68bc22020e9a838010b888473098b9a861700d982e47075744701671553)
(br 194
(k 8 13 0x2a01c0715b30f419158a8059e4403a44263a45c8e56022202e7f15270ce2a020540ece6a3a23c072b2704404b42288a960e8da920e0b8f43a16184325d397488e56664e05c2c672604d143a03e1896333901c1656121240d1d07044b41708a580b580b8ab387b661a80e1315808880e1482c3d450387c832560f4665219845141626d60d66643834f4a41eb38022208b5a287a1ed99ac220f22025ac40b59a8239c444046d2719cd41c38a180936a18e202ce5b8349cf42728c025d0bb38a8e807351740b8f07e660b03959386611012d0f5)
(br 187
(br 75
(br 122
(k 5 8 0x1a808948297805672ccda8502ad988d667090a4051a8fc74160707e3a072b27)
(k 8 13 0x9611450380285cbc4225243827290d3d05222149ecbc41ecc28a590e33228f6bc0717d15ac0724c7a0187112b044af15a520b6b02c44cc47d7866d60088a58960b279ac87af1150e227a2615d5a66044a411454b0242f75198441c870ac3423a1804b6a22d8882d844349a5226a2829ec8811812b82c2e51c4f021f96da4d44335814d5348b6668d3505cb6227a0d47111750d4229a8d071d04ce21f8b81717a28672dc18c87416cbc349a2d8c948281128b88bc0423d34ca732f2700d07c9f8bc229a651867e11179b5cc0b513163))
(k 8 16 0x220e94906ba857490287c8adac0697ecc752b111d40a119115c6218889826a3a0e0144e261d15a0a096b09a8d1d3533019b30cc4ebd2211e732f2723c66120124415ac050088a581a2735802a2034ae2dc68e9a826039325119910e828b617113d0ca61944222e0cba4b65e0a1cd52a12f27074522685988ea28845243a02c60086aca00978132b014025d2919c7e3a620c41469039a8928f329797e5f074332b0d3f272d))
(k 8 12 0x35b086aba359062231170b43117b1808021100e02d68e17e1311171887a2d1458c042d1fc44d45f97432016300e2e0bbf889787a6935c1c1cc5c025e05630d4cc2f0b0c25d3911cbb9a098b88b5c98021b8b42262028052c0918d683a0735024da7a184320a1ab687a391a8482e050eaeea832610322b0d184561fa4882a3a2e125a8adb41d0c45f27083795d4f60201422ea0a8eae8f98322b4767)))))))))
(br 204
(br 142
(br 152
(k 6 9 0x49012d89c7524978138d804275d4d0026b052c8c8588f27178365b492d072691c4045f96198b380d3f04c1e6fe4e09dcc5a5d2f1cc7f3917e5324e2f5b1d)
(br 159
(k 7 12 0xfe1e6921905124545fa19fc02219fca444e407ccd60b3202876a42a4e01b529503f21e65799358ba0684c3cc44141337892a0d08819f80c8284d843f0d0bd4b38e071517254733730ce6069ec5cc31d479f988451170ce41f9504c8a0f819f8134317aa8c5bafc7fd86fe221565)
(br 124
(k 7 13 0x74fc722483a060b89c3483190507202220bf56dd2068060d2e97a81c730fdcbf68cfe4e1fb83e57f262cba4f6022d864c1308657f262e96c9c1d089d4057c41907e1a195fc98754f5010f12f)
(k 8 13 0x6d5b0da5d09b82190bf5cc5d9c20c3fc3cd6c142f0e222ce5b0105231c30a664c7314ad1f328d427ee5fa5e4e5f974321505cc45d19d846b338c8282a2f0107d1f47cd9c142f01030c46518826acae88b7e5f260cec25d4d0c4730aaa5860f988a645c3414014c70c2a1d4349a072f011f0f100f9d4a65867e4e0109cc56505ccb863483e62e1385fa2f2f320ea0ea4143f01705314fc7fc3e75202efa168f828e67f86620b9c407cb49a2e0a011121))))
(br 122
(br 118
(k 6 10 0x123105ec209368620959ab06c12138c5b524068c2f6e92f036f6e93f368b8a6079a8536d3136c3e5e3a3682a2e3d8780d932f11)
(br 158
(k 5 7 0x124ad1e4a126d51e3604e3d04170897e09490f)
(br 182
(k 6 8 0xf04a0f11f2f0ca3e1f96c3cd43cc085d0f13c9c82cbe859e410e28f8b829460ffbf82943174f2fe721b47e927789e4243130f07c0509a180a3f03171b)
(k 8 14 0x3606ca0d90564272e84e0921078ba36526d8f8360f03c7c823a0753c1d1f34cf23c8ec0dc813a08fc93c270d40a420e8dcb821270d8d475a146cc606340b8d8ba7b27048820a126f6e92e9fb80a5dc52f09c61054a9ac0b9cd0a249f8170d2a621380679052eba4be0413a485c2719cbe3c4105083d23b161607880a352109eb60ec9928ce1a9086a109857e5b050149c0c212792892178e879fa883af0ff883af5ced81a5c83dc1435e91d1f1a65ef24782603052481ae91d4169))))
(br 152
(k 7 13 0x9c3892320ffa7e53405f1e270e09e3d34252d9acb2331616c5e9a22163589c2b5c83b1ab60296c1d164643686c02ce5b878b0b0490c82b38020d27d8e99673f93b48010db88b68e21d6c3c44f40174c652c1296d84320ffd96321a47ba6cb2b0338217898b6012b0b8715)
(br 112
(k 8 12 0x15e2222d4c2c272d88b05210d43c6d1b09427bcca2c848b676916ae15729dc819cfd756bc029faab8ae03d0c4a7ea1f8b04312f0c5a98588a5a8341fe159176ee445438580f23ba8e4d1228fd788802029145b4b84e5b35e321184d211250720a4280a424e029b56c0c4b894fd46dd5047431085cbec446c3506c454e34f40ff17b85e113a4ba0d5314c5e0d8897bf185d4f33a4ba1fe9a0fa8a79614e1c3e1754f447ec2f09c02e109c34ba18f4a9edba8537183cac251b4bbc63a87e085ee4d0357024432db68a6620b606021c85c6c4436f185236139746d5b03358d07)
(br 172
(br 118
(k 7 13 0x92733512424171105e097d00412ea1e2249647d2f8798921786ba928e95902402922e85c4e09124043cce30325d290f5755312cae1113a22573f1024139a916c309210246c4b05e2c945e1286c45f40d80412921727e8123fe368348a7a1c85c454c3e4010483d399a82e223984908da3a808241705c2202097d251742e0b8440412a6560beac2e978b8e22f111f)
(k 7 12 0x29858011317f26011f1110a1b07c591732b910e450f94e2c2c0d17efa8a0781e170e227a07da41294c6453130b00f931311370019908b0c3d02c59088b19250324e0900a9811290368b06034a4374385be86e0f4a427450d530f90164522d8653db174784e090d43c3639934947205a99e8021b1113022092107802090349c940921c450d27532b4b))
(br 182
(k 8 13 0x4a02014025d2909a028a9605e1c430d3d04a8a2a084865d350942e2a12ad8173c885ec2c928c259794905c454705fa40c041c07c98040f82d0c1482d0c6c0a6e2d4bf03e1ebca4251f6e438908e2360f03c724b5e8a0861f0e167a2d43c07adc980f293503c7f1085ca46c779482c7d6da280a583e0785838a18d894069c47c5c023887a28a898160103c6a3e81aea02961f90cb6368a60690a383cd44e97b9c67b7d096347905c9436c39ec3dd4041c034857e8621d4cf225012fc0f870f9e56cf41705c02a605c0494870f152b)
(k 8 14 0x2b9e8380e871512c049283c553c438a8bf450fa4a0f873daf01a2a2f838f8870b16c5716c030ece354b0a82a10e590b1b21c8a1e34929e82a0a8b8162e4a4fd41285515f4f4fdc04a171643a04450680a0987d517e528769993d01a451340999873d4b21af01abf43d785b21c94f52c07c38ca8a22d78aa787a69058ca3d47964165a8b6178f83151f13354d2032ce2280c5cf52c219e83854070d52c1f46494553c1511642030344b87253d01a873d4faf0167a17e2e0105c021e22545151141a034065fb606ba85331094545b049b60697a806ce2e33834122d97402093f7a12f59071fb3)))))))
(br 240
(br 152
(k 8 13 0xcc058d4cc0e9a82cb496394440483dcd8f167a25916113ddd087113d25a782d0b25e1b587a791a6036eba6663d19096331ee9a68583331016921e5a1c82c5a2bd1a3f257059980a4f3d1d950b666198547400a48337d0bc467a69a1b8cc6433870b6662d16454742c0c85a5897479ca324a39412471d11cac1087f5ca4a32b67b521fc152e00ac6f20b74d0e165e20147f358d83287010b3302c692b8021b2b85998b601630a8e8f20a8750f35b856bcae8d1d1ac0d8042c2a00b4b38320c8581e092b5b873d99)
(br 159
(br 142
(k 7 13 0xfe015f8965bafe64a4a140a0d94098e81c133d8680d03bdae8ff7e2e0289454a6414e517a9f95299251713c1d248be4be62f5a9093538604dfc195f94cc9ccb8963287b0b179925c960c85816011f3a9150c300c260d39cc8281399251702302cad6134266d1ecb74d3f0b31)
(br 122
(k 7 13 0x1d4183e1d350ae9e00c52a3020765cd63425288c41d570858b12665ac2901a88061d57811ac030e8b71329810c59b2e018f9a9981f7b03de3c078c47cd50614801253d8931f4f02222c81e3a1f15074e949015ec1c03c4fa43fb05c9417e947ac82610cdc51e902a4e989a1db704ae91324998921af4c131f17022261e0cd447d11317b0b)
(br 112
(k 7 14 0x99054a8a921d6f335e570b0155215e659e34268e5fc0d2a515c45782d1a81ef21928883ac38ea1e76204cd47c079d88724d11a715243ade64f43bc32012cba8980cd6bc358d1ac6a0799644c3d204d40d5ccc268881a8c40d355c5700cd6341c1f302f521604dfcd4e54b94e571fc9e260b9907cc1752ce1fd4306508598a23f15fc09a0f2c3e07a1358515)
(k 8 14 0x2044443c688a227a1485fa945114f52c19097528a2a149142ba6818964e95cf464cc2588814664c9e838ae2bc081c269981c6eb15028a227a115f46594ba822be960882c3d6195c171107014128b8151e5e238894f422e688a587cb58d33d1985407d61da67a150b0553c2c8a8439642e64f4675e0a8ce443302c547c549e802cc944f42c016647fa9289e83e6a66424ca54510b0993505a7b86a818b2b998035a86416453d02519cd0485ccd2dac1ea0d64060e26a663d1d4755ba181ab7ef4b29086508ac385859058a9de7d4b1bf52c71fd8b79d713d451113))))
(br 124
(k 8 12 0x7406c8acc3b727a0c40a3d910bc7c1f30c5f22ce0e0621a49b9014020e98858ba012c92431170c4920a0e5a0b9021fc6539d1eeca82e2cd1e29be2e8371c06e387e5f16fd1e290b03425e0cb8e17ed18b65d1f91cc2e5d812f05cfea316c2f2f2a1a56e642ea6806320bc43cd6e1a518c2430b8c3461e634d855d254414731ee8c51ef8a3dfc540d087b3886414c3408b807982f4894f67149510163)
(br 173
(br 154
(k 7 12 0x16423221c0a426b08b08320f0cb5234cc8e8219903c4c5622b6368261e0130812018124684395ae049ea11a4120f99210b203308ecba3c610741a05774159987090990ac3849c404ac73278b61ea4cb1487813498add4faf10e1f20d2f82f9870fde51967)
(br 164
(k 6 9 0x6d126cc1c33af01c7c438accc49076b1025e15ab88f1a15d1ad239264578147330b70a00b38a8e897996280f24ccb48078e99466c201812d)
(k 8 14 0x169020b6b0591317238260b41a05844434d481d31f58c78f4202fac63c7c5074172d734af7736b812f040d097b38a25a0382c960741c57059992e05ac24349681929631ac1c1496e0f53eac8b6170305c658e0c6b0e86b19630d332c52d0b0672e03d08690bb1812172d511cd9a17b35b4330382c24733afa45dae0408d082ea26b4b050b4c608822660cb18667b2d0b0f617acb1c182d8b1789e0bb9932c5cd1c59c8e230231866d601ea4474f4088a58080e1241e9c278c8434f31ac82d31ac8c6324b8e8b63f520ed0c1952a14b0592d3180e221da96289d4d0ca1c871d990b15)))
(br 145
(k 8 13 0x356136804b70e0d56cab1a80838570f802220e1e87a9e0a8cc7b5e30804461c150bc0231810552c0ca181903ccad9ec8b38bf450f400998676d049e95c38960499809913d196b0110b370d4d61a804452c3502d444fcc9449f28a18d59cb91442c174f9cc8e2d6649eb696d607f68f5b87113d0088f6642d9c544c008c4cc2f1d51a6a0e27a640901e6da22b60255c22d60d30eae1cc730e2221d9e34d4f407ce643f07ca7cd59c54748f05402f600412921d09ab8d693188f603021d2b2261d3a5241500bd8588f0b7d23a1f6045b1f1113024be9203352d)
(br 187
(br 154
(k 7 12 0x16604c387f604c78985be547b684519c66443545fb57323a13050a91d43008d7261a9444300816659dc42bc3a123587423266a4f83adab6066448f1301697991d052a402b3cc9442203c6051074451dc4260eb6a181d6d5b1c4044c85d9c140c21d480332358486ad78e9a81a1c664025b45111f)
(br 164
(k 7 10 0x21c079a1ebc23948887c4c732e5d49a8d034ba6de315d1a0604ce2ea4d1f1d0922487c8b3ab3995b587b2480ecc472b110cc223e15dd4574d468e838061a40e0a1119b0902ca2d8bc12698f2d)
(k 8 16 0x1d630040cc8874146266178920a094285e317b0263cb40147fc7ba1629783851265accc490eb186b31874bc1d5c6b09a2b0044df4443a015421888899b8d62b0f8ea57088e998090280a1f22b6b0f803b3004ac442f268e83932188bd3449a6865458c007322e0a010487dc5312d0b012860e21951631682804a16282463012f8302ea203a0e2d19b58483397073630e97d080e03f5878a1f305b19265aa231ce68f76864925e17048060f5712fc656d30c5fa44cb0dbc4e326d60a4f866a250978e247110181)))
(br 103
(br 222
(k 7 10 0x39857e0a198bc040d4a2a901710fc0b190fd245101691fd46352f01c5108c080751268ba5a5f0b01cd4c59c16876dc435187983a2dbf0fe5e0214669a896859880e729a4b4d4653d5b)
(k 8 12 0x25413111459c4788ad80e1358c5a2681c442c431459e04c4038886733038e8b4d40f32fdd23a0bd989e992d064ba2e9cca33f812645c2797a9fc7b7ece0a18c8ef67108e22fe0bca2c7d2258cc729fe6431817351aa44718a7b3808da0e40e3a2d00e3a1316a188e03b6b39a82e4302251811ab398826b30e98c0f5cc5c176d2e83781258f6fc47bb4e4e551b894662c272863467ece0a1eecc3905cc3317b3fb38c633e9010f1))
(k 8 12 0xb8042212c05ac1ad840897ed7022e0a1446b2f81010025a6bd20445c62318085a3f889a8073f88946171cd747f3f03bba02c65e318ccae51b1c2c2e85c148f2f00c085a33351eb5c981d19c08bc2a02604c40d769daba01c3aed81611020b41b192c64141506414f40c8ac242b6d35146ea0b42bca7f490e8f4059c63004626607012010fc5e11310aa68113316854742c05c8e228618e4c125e018300200b38e823888126d23b38e998c2198097433092d166567b073502a114519d62110a8e886014d3d1f))))))))
(br 220
(br 142
(k 7 13 0xbc3f17844c40a8bc74151f4bc1c2f81570c4a21794774310a82e6d2e8fc025e510f10221897a694484391f86222151b0b09c0f30103f932f0a8a22f010f10a21fa1c989c2f088090817b08664c51270a8a2024a05a63868b888dc180bb340444211394726012f00f374d1829464e1f82249a3015179)
(br 122
(k 8 12 0xa6cd171b0f25317078083f2702c6e5c07858a85e138043c11250940b41a04446c1b4ba1607271b46c179b41c223301536b0cc1b49066676103c44a7e3f8db2822072f12e7f8d10a363f330a81c9c115f811131b04c04088992449b5125ecfc3cd4089aa0ca6070580b8d99a0222f2a20ce9c110703c41e088d9a8ce009a8bca7110bc220f02178442c070f63622f207e0f0a115331)
(br 158
(k 7 12 0x29a282c3d0594c0baf2b02d063e064027a539114c41ac81b3d0e27f1712a9a281e162621c2c4a0681c1fd01532b1101c351f20c941101c7c079153b309409879388f139f89406cca18d84b661e87e07893c04971b35002fec753671d)
(br 118
(k 8 12 0xf800998147aa20298c884735278311714414013d9106a5e531fb301299d355c2392862ce078c4fe34d45e2cc4a108059cd4272e804bc0b806cc7e62a63a0c704313f1e4a60211cd4212f02f9a0b908fcc47496524537b03cd3a06036603cba6a368fcc417cbe81e25754694417388da1e599c51d4c04ac440fa5f269083c4d4051443c42cbc008d4844a1b1104935029086c2b2557175263091c9d6d270d84a074bce287b307f447e56d01536b)
(k 8 12 0x206e4791100ad609888a63a165abb4061f148161490e16222601444270285b59b8873514c06d0c2f3235a9eadc9661d8d06e599ac162c1bb5a981b6b510b1341a2fd0c069c57e26368a005c41e1701626370e227a2982389d0e535e1f3514c35af2bcac35298f8053d0027aa322ce0d43500a98986a012b11002352107886a51088d86a229382f261b00a986a510d444a656d6264147e3387526a38f84d4695d9c0c2b83cd9cc346c28d80fc5ba934978d213508ed63f002d63fc29c61f6735531d33)))))
(br 212
(br 152
(k 7 12 0x9d8c960008f999854fc9c2c150553dd3f35a2b4cc02cfc9d8c963f20d87c670b0010b67129e8963f210a4e175b160050061d9c2cf40f98fe3f0b27085ae6a05a1c04cc014b15a4ec6334041e8e8fe164e2a5f60242cc61597)
(br 182
(k 8 12 0x6693dae363c81e0e6a0d8261e15a383d03a38421f160f51f94278d9ca180e93668e4071685a261e228ad1c041b008f43e60f7962c1b1e97e1b1f35f10f42ffc580c08bf9300814631b1f91704c5a151023d3c8b8282a3d1681e0e6a0547a1b6507a1a1ea281d1c071e8b83672098b43d0c1cb949f36f917e8a65f103d7fc7e4796683f74bec1681cd40796c088e7b16031ea03e60baf88086a1e7288fae7a5f60051c131687a781b712385a1e171f951)
(br 142
(k 5 9 0x4012705c398fde4731f9287e424e1f8e40d171b9715a0b1b15)
(br 122
(k 6 8 0x9f1a409981c19a7a88164f1506c1b0a4d6342709eb46a6603c9c330b8123f490e8d8582e0f1597)
(k 8 14 0x43d7ea80528c5859e83d050084a3fcb9392e1f1721e75e6a662194433354b0518b0b0a61e6872b998bf07995d0e7a9614d14162a0f4a41503cd0e7a8a0a8872cc590fba7a175e198090bd682c547c00998120e36824864f8249cdd0fabc091c8962c04f4e30249487038788a0baf01217ad0382c7c54ac2b81abe87024a2860485c144e013d01e8485d140f5a971591670ce6a050d8af728d0af166d02858ce254b8cd21428677529879adcae6a6615cd41c0f10c6c97219382e972780f3d29c7ab38a8e80fc58590e08a423f88a0217e3019e978a58013d11c1f0935070042e0ba980e1d2515b3)))))
(br 196
(br 142
(k 7 11 0x12802e20d9c824bc82d042a4e2cc61008283672ce02986721517037021f3054dd4d0b3f311bef20058e3f51bcce8022ee38067e1064c4f4616108ba01411f30733f2528c4af25187cc5d0b411f924c4e01812f)
(br 152
(k 6 12 0x3f27dd19c5e278b0b37421c9c87010b8b3d2580130c9c2c540b6187e873501fd3997cc581273dd6199a737f0bd58600c2f74fc9c870e87a324a4386a531d186ce3f0b0133)
(k 8 14 0x96094ce44331f072098b18866071f1ba128041f3098b3d01cbc6322ce054750a8f4620f22134543d80cd4178c5654c1c7ecc00b341fba09ea214707a1803d9b88e28e0f0100a0e15178b0420fc76f81f07c30041f025e0d8042e9a842533c8086dc43d03807b314cac04034af7d0c4a8e0084b011a9584c3c151707d07352f3f710e164094c1cc44402403c61607c5307cc6148b29a34aece6a661f8ae8d350429a1f2f167161f988165ea60e2984e2f85151d)))
(br 184
(br 202
(k 6 11 0x510262c1b23824620f1500e6a1501c9212312b116661aa58622287f7c544c0725b58156518b18350fc55244947848121998c6d94151447e851b312d)
(k 8 13 0x661e92c2d336b04e66820cc65916701c66d619a08da19c4e171e651996ee8960b824299e5bf0a4e5a2584e5a8209c7e731518c3c9396a887a15138c43fa2f5533f705b0adf14c247e2897d8d62d31b282a6331dd0d41502cac330a86a152b1f09c1215916700a962983866261a80e1256d636974121b54dac369382614b40563c7a429993815062f5417916ce269102c6e004be4e68b29a581c4b0371653331312416059252c35299991653072b6b01e6a1a8947e3612814360299429079993c2801139287342c58d80e0085a9b5862090c4d4a6078262d9cb4328b71c213a7941e25f2736381))
(br 188
(br 202
(k 6 9 0xd43c00c0844c41d333181e090dae51a024fd43e66113d06c011286d1c25090012b870c87a11130f4b)
(br 222
(k 7 11 0x1360506089c63a160441389b589a82166e1a84441888f86731810c44e079acb8021759cc4012f2dcf64e165a4087c851acfee64be68d6970910a3667007a4c4d400878d641091ac824e16844022e86c1f0367310b330366207e36622f0b0be0d8c015998c8206c12921349c36098f01b008993824cdac2f114b)
(br 214
(k 8 12 0x67311a9d2169a83a7a860cc7ace4e318ce222d01016336b0cc743518804b54c870f44c3d19c88338707c8014b0589b5801910030e561cd9c2e3f008988831331d12627130f67e13012d0f00167911247a439252c87004accdac3a009698c3d00889287a1ec88621487a8ab5131102296299991e111e87cb5870c29e8e82e2500a1447874c59c3305b581629112d0391ef1c5c866731631b)
(k 8 12 0xe62d1e81f78b330121b00898ad2dac1cc9c026b3325a082f50fea98bec1042ccc1b2d1ff0432f50feb38362229b58d6827a0b41b4b6b0898c7f0b5ad047e4310963d130f4745a1e12ce53d274108621b68ff940b64cbc625ea188fea99d20e865043f519fc1c8b45cbf7ac0ba7a8a3d628c287ace3fa367efaa0058b2d0b03e0b2d1105a110fd042ca61047e4188e8fa5cd4cc188d83706c61241b176b2083641114bc3))))
(br 232
(br 164
(k 8 12 0x11070d7166f88998660777d0e110443a620fba0741d1f1525845a4b58b4210ad1c009b4ad9c36220d8ae8d671d07104111f94b8671d0713485338477429ef038f99e183e8999839a483916531599b580d948accc7a174863d80d98ac1c4412c683167429980dc3a985d2ca99355c3f33c6838e8851d4781e1b1137d0a665b0207d0e03e2c745459844a52c09598448b1d0701c0f112d4f)
(k 8 13 0xfba5a01e4403c8d980de6a4c2c0e5a630f2621b11d500f662d318363111c31e49625888cc7a9e036e696510369607dcdb3e7b162ac2d064b2f06c44251b99a39354be48f85124120149b9978cd398086c440fbcf8130a00825cc93111d73e85002262d730f0446c0cc7e49211cd046140900bacbfee64b1702088cc1b04ea81b04a4f57ac4b082362724cbf54bd43304e9ebaa3fa13b4717ba0480e0205c98332d02c852d1ff39c5c0a980b9b81b04a496858821b630bca60e20c043622146121b490884e1b174bc36b))
(k 8 15 0x3ae2ccc2b4b0bf4531e80a079a824b42b4b1f9d51164b9f12dcc5e13824ca8b17a9ee8e52501c170b2f0e4f4171089410978e59a17e9050cc0e0b10a7321298951c240e94c532d330ad2c0e4e0a62666072586d4299ae40e0b2d1b8100e1c824ce2c094b4f12c31d3e7335028247dc0254c7dd8e3f3aa3981be501c9c07cd1787147b97ace52b0953dd05e16298380a97871ea03e6a0b331e92c4bc34102c7a01ecc331eb3c880702caf7586d601f0c3cea8fc968963303906792d4f51)))))))))))
(br 204
(br 24
(br 142
(br 159
(k 7 11 0xfc260090c4441cb8043ab3826755b39190ce82219b8e6278ed670333007863a8f3f310290d20c64b53f898731f87f818280d0c8280a9a3f8f104749c068642713218321308dccd6060a06914266f109c0cfc00afc9a074504d460103bd82651828fc34545c3d80c452c899c8866700d6e5409ac87fa067e3fadd3e3d8b8ef1343110340d451565)
(br 152
(k 6 8 0x9c029a13898640985ed8b20305ef21a1789c029a09cb6162602866590b197d0ce0207ecc56c5d2f1742d0d271d)
(br 124
(k 6 9 0xe9f8dc0680df4cb83051060d170c87d7b0c9c4044401a5af65fa70ca7503cc1ab3264189b820798680c75190513e4b275017d2f)
(br 187
(k 7 11 0x9d3e5a83413b2865273f51cd8a5f503d5d63fe01a902e5a13b9e1989f87e399b81301c7b9fa80d0cc182e434da916e434d10c7d0f8196e198e7331ce69f61349c06969345f0c06a7c06711704c5f5618680c9e65ac0c9480c270b8989e715bc1cb8282e06b8871170500d83710111)
(br 117
(k 7 15 0x19c143717c4149c0e65e1b262701fe5f327aa7ce782591644c8319051700c15869ec6e4eda1064d0b564327317050a852750e864b26fa95ccbc398280a3ab9874bc9d744f978034aa1472da621c8064f54297938ba2a1071e430b86843391645c4c5bc18c8399505e1ea270c87f8f62bac8b8182ad86d950e5ac369c93e2e2203cdecb25b2f006f60d1501)
(k 8 13 0x2ea7c1fa478fe227f265e07e9ac5d308659c140e4641427adb93cc42f527832ce2ab6029867e0170dac0c93414b56513e324d8f0e45ea671d2f16cce2a4e0faea32044ceea9a0bd4bc7404172e91e171905cc42a309741d0684c5c17338c82839c983a9ea2f52f0a80820d657445bf0b22e265e1505cc42ea684c5d0453267748b8682805310a89a148681cbc047c3c4295b56c17151ac5e1705c268be09cc76989f9842b9f60c659c3d8b83a190ff03a190ff064732b4ab60a0e5524193654c4190b8a9b67d2f0100d2d97eb1cfc6e0fc151e1d672fc9a37854c8730e9783ace6ba52703))))))
(br 122
(br 118
(k 6 8 0x3571d4aa572903dc1881e8ce8f6112d41a3a06aad38121b0da06ba2e86dec2f29ecc316d0d06fa76c3d8345c7b06ba86209597d)
(br 158
(k 6 9 0x260b8180b1b2084e1703a30b630978242e174a36c0c1601ce81703a75eb496a1104e06b505198c22e17d7a9a2c69cfa2668b6e0e3c7c10c451e17130f)
(br 182
(k 6 9 0x4c251704c3cb5034ba3e21a3cba165e309745d309163e27f8597852790a4f3025f94b3e430b22c3fe3e2e0a1785b130f35087024f081294339102210853c86261e0347fc0543171b)
(br 126
(k 7 11 0x1e171b03e17a3f32d62e0a03c474e538f826fa411341a22c7ecfa47d396e5226d6122e897296529c3a2dc4ca424d407c140c1e10c4c3f031b014c33f2101a1b4307ca70f81adc297a1f03a120d1f70fd0c7d204d20f5703670727ea03cfe553c0fb8ba06ce5b4131)
(k 7 12 0x260b86aca064ea0db63e0b83c0365bd09c1e41178e81f830312d89c140cab4e07de8210183cd4ef189790475a40f89a0c4f1d03a0da702f3f5528e9e43de04832f4f21a0bed4a73c868eb4dc80a0b6060b6e02bd8121b5900ac2090ba8f2f9f0151f6e4785c0a3097a183627184140d3405017a4178285e3f177b014123159130d73e4327c86b21390fa42bb71d0b)))))
(br 152
(k 8 17 0xf8890ed21376c13d084f1e09864162c2f110b0757201d2baf276921c0a06e2c9404c5b58d21ba1dc27b8b270464d0cc5ad858b6a9388025b4703ab61e227a02c644da700c9a018cbe809158f80a5b00858048f82e3c32fb0e15ce49a0ff87e46b2d8031ee112fb002ce2510a251ca383cc1096b8b22da4035b98ed84fc113ce2565d9d32cdb65abe1c39269d5741157db8a6b10add55c7ec74cc003332c8c8e2274d7d0b4b174f623e9d34320263f1e1911ec20ce08328f7d0b09c025b2b8715)
(br 182
(br 158
(k 7 11 0x2281a0e0b94c4506928c81f00c181e1606839182e1856a191ba3094430345c6cf427985141f833ea9e9422b8864041b859c6a3388022506df53d143c4c1902e3e0f035f5140107c394e7d072b)
(br 154
(k 8 11 0x4310efc0f35895847101a433e431705c04308e6da1e1e45c1407b680db3368ba18da0d1c4e43cb88b80b382f84d14532697c350c1e6cd14051c0f1ec191ec9ab252462a8711287a804728a3a0fe724a0788aca279ca188a22b88f60d4317131b10a3943278536e05d7c54a0b994847f3bca56a191b1290e4331e7c29b7278789863898790eb7392dd94740d07f88ef62fd0e1e260b93e4f4787b681a675f2b5b)
(br 118
(k 7 11 0x25b30e8ba4615a18369748cbc5d390ba1e22e90d4c269494e7d0d21470da5b2b0e879a81e79345b6a6118acbdcd12cc3a871fb114f73a05c8ea61fdb7536d4e9a1eecc36bd918f60791dd4adf404171548c4d1d1b)
(br 134
(k 7 11 0x13190bb660086c4ca41f5fd404ac03cd419011301a87012b2fb064560064c377a01b133f1cb6d826fa53024181b19bd01e0d9ce59f4a53c2304c6c230508c711315808580c8078c0125b307d0f351b652591d56e1e3607a89e71752f6bc3887aed84a7f7d01130ea07ceb6c477d012b45)
(k 8 12 0x9300929e6cc0124c3c49300928b63ec98b2021e2609572af1f3c81fb0e29f605a7bed9d75f2620c9a9ee034a3a094be56231944c149184d45148e8d6171950c4c6c388e24211a197a8098ac7d1c2e8fb8bf8366d8a5c423396b350134d170363a13119c8283e099b4e425118b8251d15a38565d9d474461e026613e26160c852148f8b616260595a18711c8648c710c89828195b064520b431c41e1918a520b43131b37)))))
(br 172
(br 118
(k 7 11 0x6d87afa9600c742e9ca04a4faae3988e7242848733507c7342be8490812362bb6d3a1e85c66fa4b16026943516425f70c1288d640f91747c5d23170864a2ed28e97996d12b83e36824af6c2b9d1643e069ec8aea3a9647a36824cc3e43d0345c66461651c6d170495be843c5813a23691c12ae3f60b91c3913c284fc60930456036d174bf6c74818da092b9d1d53)
(br 134
(k 7 10 0x29371153c6d9f4a4348f00824171b294360b06174a40636ca464618e4272f100bea2d980190906321619de918bd0368bb62e13c781c948489e026601ea8afa15cfc447e5b6d4c0f57d290d44a079c812a77a7a2609472021e85d1e120685ca5119e8260d8f272b)
(k 8 14 0x1267d14e2c2ca529ea8090246c090f8b0266436a9dc8054390e457d024daa716167a0460a10e04918f94cf40b1616138878f090845d0c82c8c15a4dc1a715033ee3497c9a9ee2b8693500494118b828461f094f7990123fe04c26049ee99370eb961d6d8391326d380623bd2bcae09d883619652124a0f752f802091283a1e727e2388460a04c382b87af013b6a7371f06c324d0686a090d4124202e4700a7da282c944c1482c242e391b43c8df62c0902fd6d0102fd478994848ff812a39a8732636ba46c39129b404238e8481f471b5d236368081fd1c50a012fd1d094fb8b5333)))
(br 112
(br 118
(k 7 11 0x5545b0c5ece459545f0a06c123f21c289d471f9081eed100c57b6cea60d43153212f722c2511c1a86a610d4cc453128aab62a8db8b53673501a871fb3041bb65eea0ba6a315310a5d59ba40d5c872f4d)
(k 8 12 0x941e19c1ea5afd501f0a29a0516ce161c842678b0842502b3cc8ce3500acf322186a05678b03c372baa2cd6eaa5ab855c5729ea8422b8f2ab32d37236cae1290cfd4051f8b043851099e2d4c2cf413cd34ea0f3db36d4edea098e65d4387ecbdc350248e0f1fb753a536bc030d99c1aba9089d0c44dcc3502895d43cc230d83c1b07c2916971a90c3d884339048140f25188260e46269db1f88d23f6066aae0250c4a218845767355333))
(br 202
(k 6 10 0x690c4a73e87c6521130ae7204cca2cca46662b87a5535070724a1f44d6c9d5788afa6a960381f0e195143ea2a1cbc433478f898654503d988e070335605328091f8f832315)
(br 82
(k 8 15 0x10e370b0e209b704a097d5f05c130e6605514330121a2b0e2f83821c39e8372995f327baa00a012f74f90e1ccc0d43814873d1982f1e2a26ce0281205349e8e11721cf40a2a17cbbb60e1b8121e660b2131b2e80412664e8138f830052f0e2a0bf6c1dbec04815aa43b49e84a050a424cc0e426a8b6096a9e843128d96c2909330bc120e0996c0f47848ac28db3e95faa43b49e80f0b8e46c02108532e12663ea7469db05d2e698715992307d2310e1c10abe2ca699d521da4f44d05c0b0602899078dfbe81e22519c174f7a59d45151f4069ec576c06be82a2297edba82fdb006452f7d5907b3)
(k 7 12 0x5994edb238b0b0040325df445eda74b7a725df4844c34a2d9cb6351f65c8ccc1359a0d3a0a4f48afa964b90e5623598a83e9e8561c094f42b3a2fcf5f5141500b228780cfd4bd3f108a1e257d3d13a01dea9c7e267825f4f4844c116174e1fa8fc6f44585be9e8050b1523af)))))))))
(br 0
(br 68
(br 142
(k 8 14 0x2a2f0389a0d0184c09988bf4c02e181a6e0048cbc0b898894826078baadcbe2fda85e9a054222f75bf450440f12f17c541c7ec0d8545c4e2f02e2a2f070445e5296204144e748b8048f0060419cb0b91808828b89c3f312100798f9868ba4619748282e1917808176b0090cb52c864be4c3c4218886447e59387e6210c147e0fc34b22a2e37063a8177b1996475bf131742e805d5ec171899817ae86dec17132fac91801710040a2e219891e052717402bf2f4d0d66ed32280a01331c42ab232161f86c190b8280a274100d0517110ca4e1857eea599301e6b23d835d4041903cc342f103052f79)
(br 122
(k 7 12 0x3330fdaf41a8bd65a28d088625d408bb2e1fb332900b81a3d7f4540684c5401afbadccc7ec7c117907e6213974bc5d2c844926a1bce3cc495f71fb070069a132487f17547925ec09afb9bccaf91fb04c9363a6268636621879afc49098aac8030f300d7dccc3fe9fc6c40983fe3cd7a09df83cd7f460a69242ff030444dbd40f37fbdb0b)
(br 152
(k 6 9 0x153d23c152b1f3c8497101806222686406e2dc61cf45d4b0e2320081998f61905e262b87150b)
(br 172
(k 8 13 0x22c59e823949e8885f888225e8b720440226b3056ed11457671643889e811191585d1123370b10e1382434a4710b03d279482c64139788e4028b66059189e0a57b0e7a0b11e4e088d805144c0102c24870584a8a4e569609fc6320048b0929870649a160123f6352900a2e39048042c8c2984497659a812014b290441b0b8054d1419008589998e2090e44e2f048fa89233068c8a62f08ae85d6d25918061ea181a323d80d7417ac83cc320145b3042258b0d70c274b0921725004121e25e0045c4547112b07)
(br 182
(k 8 12 0xa325d29014028a9606816322a4392687028c9e806548c8b6018090d1c012f00c8615170703f06793040f7b0701c473d2921c012ebd8026616460392c164303f60b0704aea9602039a8a50083d140e0b8042c54239b50c4701006477b2f846876d5b3d2b002161487c0500859986a078d875450580a580f4509e8a831f058a80f0a45e1c171ed1f2650bf8b635c7453d13)
(k 7 11 0x11998b33d4b0a82a23598386659845b3354b21c0f1301ecc462a9e07b7e8a094f61c6a9e88a0b152588a662cb54453325908981a99948593d0b230590b1506a15453db3af045024aebcf45091821c3898db2cc5919e8580d870bfa8a27c382c4c2b23e0c7b2ca142c8c0f42f7e8b662a1e82ace25c621646660bc8c07ed64bc1fb15b3071f))))))
(br 76
(br 142
(k 7 11 0x5b16c2e2a0b45c144d0109a92014545c9c150641402028040c0102854098b9744d012f1f0f10434d05cb4142d1b8160f969f9890837270080305c4cb458899d49a160a16cb45d174b67ea165e461c8171396a34140b969f8166e4b09c1306b1c0e2e2a361f87e360bdc9a2d7b3a8071a0a184065ae309d34be752f79)
(br 122
(k 7 11 0x691fb0d1a44c79491240601978807b71a1880a14dac24627fe22c09536b07cc47ec3098824d253353305e6d028185b034d07e2e8f2c81231331161ee0a2601e6bf0503490b1b4120f6c20d9304978a66a0e0692423c7ec7c494785c3c4c490b82e0f3316c07b82899242c0c5d0715)
(k 8 16 0xf42a0a642664b0a898530b0d4a6664b039180e1a9a52c2b6603823095c623b3354b0aa787a36c8c13e25f78b13b13d0b0dca621c4d9c531b9199875b30701b0e4791447d883ea3f6162607ed728a1147ec1ecc547c370a67a014a7166e164582335550f43f60f859b809d50e412178b533314c4629d985317d9a682f2a9183e43ebe1781fb235375070ac26154be4613824ac4f1e899f88734fb07a9f69f6393e9a1597c87ee40a7db99a80ba684613730f5027ac108949c12571603cd421270d826121182cc80504918124a04879c97d8398481473860297d28121c46e1f21305c8c9c073881246131b534b6b)))
(br 56
(br 142
(k 8 12 0xa412d0a92c008180246410b07f8604c147e5a0db0d2a6e119782d050087236223287e052d4680f15282872362217b9945a752f3ff0b423750dc1b114d0b00a3a934078c061b4b2903cc3685d9cb6270087a8320302e1a0bc349aba06808f878801cb8287e62008890862054060a019f8b8292c87a8b2ea1882a2e028dc2a4e3e9a0f9691e0b8149c9f0aba8c8d83606c0206f603d40c321794868da1b370bc2f115d2383)
(br 122
(k 7 12 0xd4184c3d41e098ac8c150ffcccd2077a018ac7fe1fb02a060ac7c18f81e1f118315b0d81fe4e06162480c1c110380e1ea09878121b2e9185fad8291a4e0c42fd60f51ca346c0c0b06c0a22331f29)
(br 152
(k 6 11 0x4b348c81e87e016915bd08f1519bd84c152b1f8700c330a8c82a9a015a4052dc58270096e2cd27a0c8accc5e0bd85822b15870b)
(br 82
(k 7 10 0x172221ac6b8b0b05f060d8142c44dc295c9a48711812051ba6858528721c2c44f406c390e221582c088180a11026163e0c8c00c349b06276fc9a8b662a0570ed64399c3729b58444c329d4a4048798591998088a9585f2f0887ff1fb15b307)
(br 172
(k 7 13 0xfca581c111e84f7350890f166604ce506034a5d52c12ba839f881a9584c4666148fec73503c72220d88e2d2c2f9588c1cbec0e52f0ccf096521b859140eea5f07a01470f45d34051e9c888161d42c8a96072fa506e161b81201b300436260591a5816450988ccc230753)
(k 7 12 0x21c0e14c2c290599898530b038548c0b03856cc19068963320c844c1ea5856cc4d418548c439e82c34b54f44c059e8548e66bc1487a88a070142a2f1c52a930119e302c8a07030665200dfc520f0cc5e028a028520f1b0cc042c57a28a40f38859e898061e948360645c141b2e91d0ca55b0547a3301178581c8c1481cfc42282c047a15a52b11))))))
(br 80
(br 44
(k 6 8 0x1dac821d49a2ea983882b7331d0b2030f70ac060dac838030ff0b2d114370b198560b17f668a2a071f)
(br 28
(k 6 11 0x5781fcb57888f23c978abc229e83d4515038fd995e0cc2c44330a8f918160594d2c0f7076b02c08d782c2b03cd5ed107b81c69e801a987b8385335331d015030f73c962af0b2d)
(k 8 13 0x745a3588a0baf87054c69e8e9043d0567b62116cc3a230f7110221eeb12d7905b7a0071a7a331d0663a6b4507a3a2d0b0f42a4b035031d1683e88033d0227a1e9faa286e2cce49a7a151685d78d60542ca6220a81ecc088581c8c17bdc8cc0e589551a08d281e6b97199c12a67a3a02d4cb41d16a087bbf883d1f07d147f50b2f40e4501c7f44af07a792b0985e24622258162211a9b582f10b1f0324d0b41cb1ac223cd9822461e854663e1342d043c8684c79492d0f77fd)))
(br 88
(k 7 12 0xa8267b2d31d8811aa99817f8ca0a58822a63cb06b234b0a8b41d1e6c58f44208a98c132d054832d31820c39145483631fb11ac2b05466462208c547c3304d2c2a820f849b108bcb1e58234b0a8b41f3cb1e88631b0788c450acf47cc12a82d06bdff4026225ee348f622735e5799811b59072da21d44c4641af4b106224b6308f2331c1813af87153f1)
(br 44
(br 104
(k 7 10 0x5415110b51b119fe83d58c1d16e8816daf68236329058c68b7202d8c0d8c58c452c8a9fa80f75bb180659153f1af0d23445c5e225a06c0a226e279abc012e8dc8c0b88908620697414021e23a964ca36c60363c6316ac81b6316da822178ad57f728a01964462dd1151f)
(k 8 13 0x4899750e660b0471c9756e226614d340f77507105622f194b7751163cb02fbb3ab185a24ba9541f44135a5aa113d21d6e661978c2620ba8822f4d6338c27348183d4a05a08663e5b5e08b376b3301eeea0e134b7756b4b0ff4332f73296a0d035665d0f7034276eea2208dd45a4d18c4d08dd5743dc0188d644d7b0f4348b6632896634d16df80fb5846725ee25a6896ea3a88c3d783daf168ea14dd5ac5a0e17b994ea2d1112a6e1340cbc07abd9d4458f442321d666303d48f1f13044c6465ee0898d941f14c0e43add2c8b299b8bdac0d1743dd0e11db88836236375b929))
(br 100
(k 8 14 0x4f0e8ea556b05fd4b05d285d228082636a62396318b4754b04c40cca2c8d661105f8faf78990e46973f53d07fa9a2c9686e258465eb27b43ba85d785a16ea82c2d0702c533d1123416c7a24183ff7508a225ee12cbdd544b8307b66110f476372c110398f441ca340938f2c092ff04d0e8eea6601311cc8e75423691ec8a225ee0066a11b38d3d0ef132f7468135f75981e1b87754b0222f6383af3f1)
(k 7 10 0xfa83cc2c1d1698c3dc2dd10443a1185ef2c79605803b31192c0f70596816138b2372ec67ea02d8cbeebc110443e6e11a5801d988ebc47918f8465a8f888a9720e8648a7f10bde72c0b82e2a2f08e28361597af633f1))))))))
(br 36
(br 142
(br 159
(k 7 12 0xacb8040668c02ce099d4013fa48fe52b61b42602a14265222860fe0a92046b2030c8294cb9c821a49b83a67411cc03332dc063a8f3f31082678aa48da019fc78823a30906321306b731f87f8182938590986411ac84d0c35e381828be1323c4e067e01426c22ce381c545c450e8a4450ee8813590187411292d65)
(br 152
(k 5 8 0x28c93492088bc278d0044e5b17e88e81856459035b3100c03490e938921d2f2d)
(br 124
(k 6 9 0x10a3f254a91240786c20eb68fa07ec18c828321700888c14d005242da70643a9670535f46d2ea4ca327008b4cb0b832f)
(k 8 13 0xf63d8b97cda627e0e9342d1326506320a0b82e0a011109a130c82804052709a190503e752c33f317d07e10b6ad81352ad8a84d04474d33e8fb0632ce0e8656c140aab82215db2a415317d01c3ba22684d317d0b01074171f96c1dbfa3148040e1062e0a076fcfc843e82f0c2b4a4e06138ce41cb8285985864145c031ec9db40524c5a732f0e65e4e178aae84a8e5b4c439074bc9c5d1502e26418c81928c9c3fc399531d062e060ab60a8fa22529f4bc293de8859390a8225f6088bc2b4a1ec54222f7d0b0123))))
(br 122
(br 118
(k 6 10 0x368172705cc236f61286c11211543a3682436b27ea79165f56c1be9017bebd85e52b22986227031d5d)
(br 158
(k 6 9 0x20c821eeb2026494fa709e27a76a418d20f13bd02e5ea1385e8c1b0ba5c9e1e02e5eb4d6c14fd482d2061656c460f11286c0d897ac2e86e3d9c1b2f5079fa806a304d64130f7d0b)
(br 190
(k 6 12 0x1a83c4090260399051a908136b2781235212509c1085e64146a2f2302db38bf996390818280305310123a4916c4a26033509feb0f0a48cbcfd42f79124e91d41)
(k 8 14 0x4e06291f524353c8e82e86ed69c49d35e8ba3a79b90a40d9069c52921069c74b513f4cf283165a607de8989e3b72098ca060d9481b97208ed7ea8951b138951704829ac19ce47e21c28ce0b8633ca988e92e9fa8617b2ebe9e4bc04d49ac0f3c97ea81d0ba98c2090143b3e0edb94205432f8b0b046030510c3903278d8120b825f404c2c254dac13c742504093509ef4e03d9c3ee0da18ce2dc28140c9e7ea2484c3506c1e7e05037d13d04c4cc0f08f7d2e85978d41e42cbc0ff858030b7d3c8b8284381278fe14a19c843811e53c6b21858780b03171b11))))
(br 152
(k 7 13 0x6900ace6b0756c07406468c82b395e43c693b4802064e46c4721c3d6c44f43aa9c755706d7c75bd190ac1915dec380f58a372d5e0af2c7a690047a691f30a62d895d43cf876c1296d7a7b3a0deaaf0f32e97b9351b4e3a665e83aad816f470e584e0569014755b4fd3194b0613d0053c0169bd15)
(br 112
(br 118
(k 7 11 0x13a0086eec6de31117996a768aa80f5079ae76d962ee8a986b551780f1c46e1c018df49744443edb2d3a2e8e2096b07efe423635817110118f4a997b817b7ad380dc3ba4baa6238e2ba23b601cea6812250d153818082e3622310622703358d)
(br 126
(k 7 10 0x6d9bd43f51f887b720d61cbb3a879ed87b3b624589b4e1fb0bdc873903dc5f9459f8ba9ad78311af1852365380a350f3038d36c3f6135769c218e2025f626d2858712fb351101e67a1a87bae43d1a8858b09db53)
(k 8 12 0x2e467299e413ba87926838101e01533cc58587181402174a79112a40182b846b16048e4213392814213569035696ad79325bb4aa94ee419c148610cfd6c62c0276e2d4c2c2db68991b2a40c140335086258b09c86028d8364b321280cd60436f18da4a7919cb606d31a53847751c89a3932d284745539d36c0d9c87265a529cedc8452f705c8e0f75037a2720b8e4ca32e8d2d79621ced81e17268e694db43a9858f20338e4c8e1950c4a03cdc45c6c1297d88f4a795b8d113d)))
(br 172
(br 118
(k 7 10 0x3e9094c4a3a5f40c252997c10a4be802061e62f9342f72f865553a2e91ca417881be919a22f892afa600d4c490197b97e742cbd872270b8186d12824843292fa1f24e81e60f529ed93a5ee5f08e093d2c80209497d2b)
(br 134
(k 7 11 0x1929370041217c649a369e00d3421128cd996a008261c090788121e13824842725192b03c5b350841e25299f424020e45352959e8ff1e55273848a1383c2e55c7155fc0908a78d8984fbd1580d818be2f719d309c121b29deaa94a0d8254c037d0b23)
(k 8 12 0x45be8592612be888358b5c825768052112d986d2322a1d4e2c2c1b2d8a67d8b11f9411ad9c82326bd80a19269c5150e2e227a08d2647924240ad20a4f444046a7167a0524859b8752f9f4645305811250d94ca61c0104a6825190d42501872b0146a0901413c6028d40c3a9485ee752f9374c9417264246c22c220216fa004e42e0953130241484a7d8d4050080a360929dbd4fb322e8241ee10241e5f385cc0f393f13ec582e0f1f42c440105c6c2909532333)))
(br 182
(br 97
(k 6 9 0x7da101c174a04ccc164503a197e6d2380e0bc38cb4a795b3d01e8a3d01e477d073505ee8da712c49077d10e66439f52c79439e91a43be839788a53ea28f43d0baf01)
(br 107
(k 7 11 0x7d192c83dd4e1e8e217078ade80a0110296360b643b95797d94cf4a4835c9075e19abd73b62941eaf15178bf134bc43dc031262f4b5e7b3a0642e2f593f8933f8b8bc04150f03c8e055d41eab9173d7d451c4374305c86360bcdc143a9652c660253b6c0ba68e6940136d0d4c0bcf80c86fa7a2754f4a7d150b)
(k 8 11 0x7900a0180a280a1092a4f2501194b02ee312a28a88619274498cbe9e51417873d0040339004b6254717803010a8b8177b148b6014908e02061e60a8f2533a494043e41c21c98142e02b682e2f5d01cba190dae2191b45c7b3687b380843151a80b7b014705f19c11657a0785bd84f190542e0c472e9482a0b8281e390b9e81ad82f8581eb2f6328025b0f28cfe01a900546433f9c8f60517030174a01258320b37832e47e2531981c1937291b23)))
(br 62
(k 7 16 0x1edf866320da4a07e879f4f61c06c4a52a70a41645219fa832453f1086590b7d3d0a8591509502d50a9e8527d333f710e7a19514553c0946ae64d1953c097bca54e09cb6252194a9c430b3f521cfc4439642df664f4844c6a9e83d451510e7a19514553ecc36cfa7a16024a4cc3e858a800a17168101412d2527d3d0597d0b159900997332586583154f23)
(k 7 13 0xc86d3d8707afa0e0433f521c862ca61615ca67a4390998aed33e8d52c2a26369a445b3806b6971a998573e9ea58ae7d0701c548c69019670145cf52c19c044a433d070648a0715b3062664b0389606c64470d83d14330315130ae8b330d41c3e9aa590e01464a7038315232340e033a67d354b1147d0715b34f))))))))
(br 68
(br 142
(br 170
(k 6 11 0x115940d26864144d0cc79462d8144e5207008278f19c1fa012d82d28180517369742ff1bad8048c0504d7e0b8cc98043c48f41)
(br 152
(k 4 5 0x138711309d3459190b)
(br 158
(k 6 11 0x1f8f87e172fc26b7460bac8042e8059c195b13d283c41311e2e1a0284c646c5b098361707c7fab65ea2dd296402461c5647b1707)
(k 8 13 0x1b990060d215286f0c9c11b9871210d8e21f70f131c0e645c140083c66401016941e38672388260d170c8292f10060a46034260341828320d3f212700c13068b8b7a91905cfc184147e9a230980a3272372e00c725a10e04dc229f8366d16c147e6e9ee37c1b853904c0108d6c0c1a0a0ce074a0f1006e6424791e06367f86368866e0cc8400818d9f8324d0643c4170091819268b8182d4988020090c6c35aa4144f54808c826218db2813108864603050098e431b1711))))
(br 122
(k 7 13 0x1660c5e212e062ba75eb283e81b900c04836093549818d12413290ba62189256c170782e1a328e53c6c0ccc018a57b024f0342609dc8f8885615b4c0fbd970241e9e0682233131f1500c095910c069a23dedd259198982a035fa485803171ec1aea048c5641b04862276d4907)
(br 152
(k 6 9 0x32660c84e5b00958a8461326866320cc4e7c4b0f6498b3d19b8833192cd340c7b00417b089c38ba5919150b)
(br 182
(k 7 11 0x16371e92c5e00d1c5e0e4382f0d02a2e2fbf4500c5d00c04868e0a90c5c012f0706a0e13c052c23a29e8a6251519b300f077b174360b0302e011525c180a018648e7a02b8ccc0e52461a84393008581ffc09491e431f07ed140500859987f1b08a1f26499fc052cb743817933f9267f63d797f728a16c033e0321859e82383c2e8a0b611513)
(br 172
(k 8 12 0x985623459b80f507c88c56ed0645645b38b3d0b0e20319268121a1c54d24052b8d46e5306e52038b2315c6a0d41236028021242079914164b160d8d4120153133309e324901a0c290d0643900a2d9806462288bb604804cc1cbf9e8980b090090e0b2dce28a4e5696024333557124010d8921332961a89213862586a248342484091b0ccae4b258b04e1704ea8496d048ff823959e846664f8da5971178b5303201048b81201492f07)
(k 8 13 0x543d0a8384b90998673d4b0a8989733258540e4625856cc4b0541c072580e2a4625856cd3c5fa280f129ec38960d42a9945439e88a660588a66164f52c844c0f46a66521ecf415590b2307a4f4b11456cebc0570e59a2d79e8a1230871317c8c43b38b3d0b0a40600a09971a908be8767133301b0e4391e1a261591f062c858365d0491eb70a4f2305fdbf45b315164460545c1559b3071f))))))
(br 76
(br 142
(k 8 12 0x5e2db0265ee5f0bd355d1a06c1c542fd8892afa22b892f204ce46c574680a4979270acb94e026ae9a2b86454bc45f0ae5f235f898c25d0083e57e0ab5496369b62054be3204ce43117af918430b84e7e01314ddb0b020ad8863692721241a132540cd60a0d8a8b8920980c142a00d25049c0f717881a1386d3401ad89c4ec417889ab82a1f006b683b66236882c23f0342f16d81ad81e241132f2d)
(br 122
(k 7 10 0xf6550d2043569130f2d2921788350206924209381b4c6806308b6069a09e3cb205d5c138187b82898124316c0d242c029b40c0fc5c6d34310d1b4591f8d8252417048310f76daf8136e0b8c55c4ccc30a4cba092f024ba1a555841e6a0e02ec29a1385c0e061646c12bf493a42b3ff1a8686902c3c2ff23e3cc7ec49703da4bc40f4291ece410f71315)
(br 152
(k 7 10 0x50b6c02a86c48f02edc5858676905e2b1130be064630804b69a167a09826323696c0256118e12b8d5d465543596c02264d0b3303470e58e1276916d3c64132c4be06192685a58d2159ff91e2d959e84789a680ff05190b15)
(br 172
(k 8 16 0x6e056538b3d14b020294e2cdc2c570d2bfa570e4391311aa9a881051a53dd326e1183626048460a098d82623352fb027623f161c8261204ea802e904cb24d1b8b533305e535fd2b85e3db69185e3d22c5f553512406ae0f62d4ecc1c4fb27f8063a97c5eeaa1480ecc272b0aad23d133f10e40a7327b8b60d83d3ec717caf84e9a4f83f4b6721fb9029f6e66a2d8241e2138141309210b66a090f014120f90244c6e64cb0262b7fbdb01e721a958aa1eb6211ac4ea4d2f18b2fb00a5f4a0342612024f4138f035549c71118fe71131b534b)
(k 7 13 0x21c1a7a068a8752b806ce6615d9c4d354b03cd253151300936c5858031b0096c1b2dc265c6a660719cb6354b231a496348ad98664b0a8661aa5918350709a19354b0ad9a7866068a83d0b17ccc0e461e8298df6c430240a422fa1c37bf67b13d0b1b617bd89082f7876733066172b479140f723c7b62162a260871616070bfa8a0715b31f)))))
(br 56
(br 112
(br 142
(k 6 10 0x51fe182542eb2060a1b9702e0a10ce42e360b836720222034020a5d07886905138040c2ec19197803310060b670113e03395b0b51a4e2f41)
(br 118
(k 6 10 0x1de1aaa1dec3c60daa6d6389a8446cbb0f491661a3aa382f10d4dd45a8d6d2b2ccbb2b954e45a19822bae94d0f427358d03)
(k 8 13 0x2283b903c0f7e30b0347517fb8d1429eaa04194344c8a237210d4c0121b848a058b002719ca2888585677b8d1434f79de1ea10845940e34f40f20c7c810f8159290435a6e497105a6345d06c83d2165a18873169a84a239ac594c844594d0cb69708e3e29f088e7a23bf9a8ae2d31850058b11d4cf4c3310a68d0f32b9ab388100da55c5a0d8261205c6c142d258b08e11c4c262d4daccb00c5b2b3d0fd48d16a7ba2da400b48c46b00c585a084d1f06b9606d1c7c4c1ae5a0524354501486010b1133)))
(br 122
(k 8 13 0x3111bd834631324ac89f21899242c1187c821a02505240f2e47c82265606838350f0145c5d2f07ed2810398807349a85417051a40e62b605da42a0f85a340e4e40a5c16068f81c6c0c0f776869af09c3dc0c23018581b05c9c0c7e0c1646c695b0306cba8f02a3ec20c56c4e0b8c46c0d3463036415905044270d9058c3f0b7b09fa44c1513824036507ec6153102a5603690dbd)
(br 142
(k 7 11 0x110a92c17bd836920e0be264619022151705c0262274d0b38c452c8d81517138c45e3e07c3d41f0ff06c4e1e606184025d1f0c417010042e4e061d20615171881f8b81938da68b60553e0a4e0f101402270300f30305089082e0b938d8c81b1f014172709c72171b2f42ff3487b80a3eb601031bcc020287b80b4e320281e6f6370b2383)
(br 152
(k 6 9 0x153dbd0cc2b15cb0f4bd695504c390a97c0c150dc273d1789c383717cf9c45f03248c96e713bc1fe06154d0b)
(br 182
(k 7 11 0x1f00c2c8a07c1ce31907d140b2282e2f0703b30014b1907b87c7a0d67c064338a280202804360d8043e7c061e8bd0ce2162607e0cbd418c81f830303c9603c6cdc033d10cb617008a8bc2c7b0723)
(k 8 13 0x870388b0b198988b0a8581c8c15b30ea15871350626a0c844c15b313506152302b0e02c0b213d130167a152399af0348261cf42c04c3998128142cf466070cc0900616835b1503c29187a6900b16268d53489c39e8580095c399802c18180b824361cac540ece0878b0b3d09a5fa2c18a82a0f663e07da421ca7167a14e2cdc2c114bec3f320570e3f1643a99980495e581e256194ef4530b036a68a967183d43e0c804126d2b076b))))))
(br 64
(br 158
(k 7 11 0x8836c6309750534411908205030980af6465988c9e02eb236b500a8f0b8d8c83246c60587d6a528c82e012311830165911bd84e1716c8c0c01c79660c748b76a7b8f16e06b50514212175905ccc4c07acad4562d81a49682d033d85a634907)
(br 118
(k 6 10 0x990f8ae5517b85e9a3684a1b11c4e066b1a3a1e4bd8c49719ecaa5d9ecaa5ee0b8bd341b40c4a8e630046b671a1a98c46be223d836221584e063a1b49c3609490243627552d)
(br 142
(k 8 13 0x172111892f2118c80a3d925e40cadc140fbadc34fc849c431336e4e2de64652a139f8b217adb8da1343279c8d80b9083c4360ac300a4e6ed6174921913e46791705013436509eb6149242686720284c5c6c108c808883fc30fcdda217c8c9a1605cb7c6369180a3e166544f391f8d96988020096c64622491a3a4e820e87e011f7076dd3e3464c02098f87881906c79243a822496e1a064023ee2d806dc863e6d1792f)
(br 126
(k 7 11 0x134562dcae421f0e49ad65b888982b978cc93c45b99342acc8266d8b396b05c1e6511230aa8d1926a082f7572dc031584d5ce407faeadc35574d094618286e5c85352dc441fa4a0c68e809924e4ca0980c5c14368fc3c01828947e2e36349a8b713248480d81a68349213312d)
(k 8 14 0x82aa4d6a80f734aadc858f0c585813119e4551d0f71ec2c440c8883282094340b90c431695050ac5b3281ea8da109e4060a02a0b496e223b1a02c4c46058f84d0b410aad2268642dac410aa832fdc80a0ffa046c3dc4d4197c2c8c5b9481ee320b13113705c2f10504c35036505feb709cb65e2061a8c5640d556916a59132483a550d20c59130eea8131d3cc0dc81301adc1fe7b8f01fe0607f89828360918ac874e93da4858348193824036a8d8d413b4a0c6826059785b2f0b61ee2c84e04161f17051a89e431748672170261ee0b0f1b112d)))))
(br 88
(k 8 12 0x54c62d0446b0881955413304482960f8440b411531e58234b0a8b4c7a21683e23209e89a962085d7869af0275e220bdf2d5e0ac063aae6608c441311b59052c0460a1183af2d466aec60830f96d10111345af15e46638318d5c54fc40e9ac82660e88c823d1104c46410360113114b0458c08899145411208227a08dac82960c20f1311208a81f11888462ac613e43427c9f9a44f959132db90031d00d048b29935accc1184c9ad69619968132d1509a3a65134cd8d5c0f6181e2205434ac692583e2a1e854444c111992c2a460349a06195346c5923630262a198f9681a0341af1fb)
(br 44
(br 104
(k 6 9 0x2d0585e26502e0a010d88b18179682c4411168a92f443194846163196a07fc79b8f8c68b7218ca43e0885811153187b80fd98a82f1052c9958c0b91c5e1abf1145af)
(br 112
(k 7 13 0xb04c7507fae81ff0e662c8b27a43ad5d227c8b6e91f559072ec21a7c93cc3eab20d475016d2b1bcc1ee3890c7d44c589c87e239aa68b40ccc1f8d86659034b85a825a97b1ab87a10f16113d0b00ff87b105d5ba383dd443ba83d56e72226607f81fe5ee4d01a6d8707bba839861117b1e585a0b086a604b58da6216ea97675110703fd76014b62f035763d1)
(k 8 14 0xb34b0470e6602cf4af1d45b04c29182f78767331f0664625d9a78731c998ea4d4b134dd86259784a0387c896262bae48c0379666261295972465f61e86e663f161a21f2230123ff660e024170489dc9981ea159d56613b94b536b01c665a1886c7e04cb4574d050021e2188188c3672345340d2f12f15c3e6d14b81a5ecac6068370ebf07a1a345d41ecc0dbdb8d8c0b80d6c022c8d86e8e0ddd5748c2ff086714f33bcbdee4875fd78020dd4cb7753290a3c8a299947287962606cbabfd12d11)))
(k 8 13 0x222ff75022660444d2cbdf2c3a8898f442e5ac751f089992cc7620467223ba99871879a1c8c07a97b8d6720dc3cc6987752fd0e22263490e4511b33d0265ee1ac2226b3754baf001d79ed9871e59e8e87a11cf6cc44c71a04ee51a579acdc1d3a5ac1c1304dad2cd11ba358d5c111ac0f70f889b823af4b2bc47918f8231f11152d41103a0f12f174020b8d88d8dc82207c9ee0789783ff5211c50665c16bc1ba3464490061e61305b511b2e2f1d576383))))))))))
(br 216
(br 36
(br 142
(br 159
(k 7 12 0x867f050992c130159c750981494644284d251e3f8280a3f898e9381f383650160c9660c14453d816b2262e31039ed948747cc6989f4e92f2820b223177b02d057949014f20b1d003270b946320a0ccac181cc0c5c8319052997)
(br 152
(k 4 5 0xdb2916c5e3a2da583224808921d2779)
(k 8 14 0x10a6d11e1d2f270bc04608e9340b94a0c645b0b89828b62d988a36700e195b0ff05ba367170502e525f99e8c0e4e19e8c860205d2e0a2041449015121083155b04d05290ea8d28182e6d0bd7405c4c8319064721703055b1420a1711e26035b0f67eaa56d00a1d51074bd749c051d5ecb202460bc2e67610c8260327c0632b630805190bd856c540185c4c5087e80a2e32014643a0b8983a0607612940eda4e05e042485c7cca507d858a9d60587694490fb2f0125085493291a3aa21cc5cda5d0ca49d30e818641707417496136906332e0a064147102a481fe8d1d0179)))
(br 122
(br 158
(k 6 12 0x31050b6d31e490313c0520cbacd38a12ca3c4c4903d320c1fc785c0a061286c1e7d13bd014b20b918c2012511e2e3604d243c2c4969892fa0e2e836162d4b24a1b831d)
(k 8 14 0x94490e93806390b2062e0a1767d6e5e01ba7591314e791f70f2a29e92178e81e1b06c2105030a41b314d0c4763414c7b0f6700c4a0f850ba5e424e1e4fd44a1790828ce21010fd52a31164921d511b0b810823f217c085200e9d243a0ed7cb865051aa796e030d8420a17aa0a22f02859088c0042c849e8525072855b0953e6d074bc03852703c461204c3d4132502c8c290c4b74e1d1242c0c14fd43f428920a24808c5e446d39e505a418e895c048bd646d01a481b13bc8d5574c188189e03492ccbe1aaeaad38175ecbd644f01a4be8422e8fba7d6e188620a07b6062538da88be0431531d07))
(br 152
(k 6 9 0x19c141d439fc9c870ead9e8bf23464020ca1c9f12ba90f1a4e7ad22ec2613c68ce5b16e5cf4a63a2a234be2e814b7a6320ba0567384b205250af4f755b1909cb65d4d294b)
(br 112
(k 8 13 0x7801dbe30b14c050940b5e530b01baf0529ea80512c580a2599004b6a2d21290c4e109e41751050060baa1447cc3c828965da634f409b4e5e3e623544049769cbe0468c69e83f6749776d4c1c38c1ff0a3619f8f04bb19f8c5b2890a4f1a060d89817aeb3834adc281f6a56703024025b0bcb6ba4638614ce4a1149e976703ee146e0c184941e10cbec0ff0987d8dc284a098781e36ce1636d4e10c6cb61f70a1183201250d88a0d85c4c3ce14681b39e8cd048945e03e8486d75193c2982130d80d1e6da2af42f5d675315)
(k 7 12 0x24da7a1e258705434b54a54e1642c8afa7a0f7542a0a82528be9e859fb802894a4f53c0a754d22680afa510b3d17e873d4b21131aa7a150527a9f6604a3681664f42c01412527a4f6907d3d0b4b08f32a7c18429ebea0c133d8b34edb990b1523)))))
(br 24
(br 142
(br 159
(k 6 11 0x4b09464018593813051141b1e0982c748301ef06ad91538c9467f56b28068284e0d5a2e2a56865829386e0d2c8bc1cb8813931)
(br 171
(k 6 11 0xfd84313a704cea52bd0a3b72f0d2a2509a4bc9c559780996578261f6db032f41901ed918c2192515830d2a12f20a589f129397a0b5a138320a6579)
(br 165
(k 8 13 0x13401db1344ddb290641521898025d4da700c7b23bd0d211d38477a0080c170092c8a8816910969cbe040c82a3d2c11bd84c34818da4625bd1a2060c92c8d683e0dc7d43ec12eb86e3ea1ee07c0c4b6207b82c0bb90c31e3e0e884b5009280247963f603ec1ee293487c02062e8048c0125bd01e61a130958413068085e2132c8c4a32084e65137b85c1fe3ea0043ff7c1f008581edc18d1910141d00a8de80a1da779)
(k 7 13 0x514b9065e0a178c50c3117016311e45d44399480659830597808df00b032f0bb682cc182cbc72ba4182d84914195c641401465742e2a0b984c4510a8a2160a8c85c62229ec4159390167))))
(br 152
(br 134
(k 6 8 0xd0e4be32ab4e0096c324d16c671296c64272da6be858db0f6dc5b59191b65ee09d89f47d16f6dd4341744a5bdb754d29)
(k 8 12 0x1fc9cb67a064026d8a49cf5a40144f42016862c2b1648c5b4d0c8ffbe8365b438649a2684c320bb60169ca17d00a2613a6ed96e3a5a0c8320a1a59c04b73d8750e4d21c649c0f438749a5ba9cfa32b67a162b83f27128076cb109cb4b74da7094130c9387e02fa3e80085eda9c870cbeb394e01865f494f40bec2f6c0c85be83f6db03216fa02a60a6262b1f3e81a4d0cd39a9987b0290e198f7d134c187db087c1db007e5c3899747ec741f0583f27178ea981e03e1f6c7ba705619877d3d15))
(br 122
(br 158
(k 6 11 0x1da701e7eb7a268776c6dbdbe8130504e3c0b89998560ce9c3e0607911b63e0b05c1df427078136717bdad04d4e13e3ef40e6a0121b1f85e3c7c17bd0587e691d83)
(k 8 13 0xe8790f7bd034261da70dba7130e88f830d6f401edd3876bf540d419b63a005ad03a70e81f1fb5ec1d7b481889c1ea34e04e1b00d7de8a427144c69eb4a61880c03cc4f6c07989be948121580c9e9cd4cc04c473e03170081e129445c6c130cc0d6e5b87ecf2a24e26874338283fca77b1ec0ff05db29c81db590fa7e51330306cda0506d343b6e62749740108d767c3eb6dec7d5903076dcbc2c2b8e81f657911ec7b3fa82874791aaad38033fa829d42f597d102a21097421ad2985d293ec0978810535db07))
(br 112
(br 158
(k 7 11 0x250dc282e5d0db38176bc7ec0feeedd98dd5b118942dd19fdc2370a6d88a9acb00412d2cf060150ece184b6092b85012270789d380f67024c30b7a0261eceb31145b0495c28fd9e9b635c941ce2a181e1fd21b5c3fa327851b74a0c804bf0c8041fb13cb06dd25d00a688543175d201a33fc50aecb1fb21d0a3fdb2fb6753)
(k 8 11 0xb902700f1ed8582a8da89b6a610e54a64582ea8579281664011556d45a422dd49a4a26829166951094a2a6167a2c4aea203627a708c420c40c6d5d4604008274e1e60af6e1c0fdba9344751af08c252881ab9e81eab8fd84a13805476d4ccc2f02ed769d54a76daba880d2e9369cbe0406d74863f60d80487b615daa3f606ed979aa21c280766218fcb3d51fb3153134a211d455436c3856431fb533d07))
(br 92
(k 7 10 0x9eb65ccc96015a4664b29cae2f0703dc8f198f80a0e0f94e96ad4f152302997ba9540a0e03dc3e06192292c32a281d4c56cc09c0ad26e25eb4cc29349152c5395cccaa2b8287d812997838030f723c7c8a0669c0e454b05c130becfccccad10242f2f5a0263f8f1f0bfafad1450fa661707531567)
(br 82
(k 8 13 0xa8680b3d1981a2b0e3e86a53db070f4db06f7e1381ecf0e7a165e9d40a4390efaa73d21cb63f0bc78a89e623c022b870c229c78ae1d9f6c00854f46a0a8854df54e662606c1b2e82859a42d9b4272505c142c00928520ad27a3a853138f0f4754785be80b4e2d5d44f8f830ad1e20e3c570bb62a165f45902ed8385febd02ea1009e8d5f4850d40b8263cfac720115b3ed8130ba7332306aa702ea7b60e01d4c130b5382e05831500a464d4384e05d521da445153db3)
(k 8 13 0x228049ebe81ebeb68781f6db0f5f4961c1280b07dba87dea9c3312c661503f54f5f41947a8a09cf42df54e3295403079edeee819a2be8077aa74f07baa06a8afaa733009079ede81ea8a9601f6ea5126b6d4e028f64d2ca8be9e85908980a8f6f61c015f5b66e0289467513d0b0560c154f6f54e0a90e7b164f74e0aed91e0ba2d9df4f42e641e956f54e194560d3c8c1e8587a8a1e9569ca74fb3)))))))
(br 142
(br 159
(k 8 11 0x2182937390194915d1a3a721245200bd9cb38022931c64940ec8a7c0600929fc9d047f338fe4a076142686010267202b38024a32519fcd32d69d7a9222834bb0ca6c789a218f982c749c228ff7a1f2bd660d944d072736717af1892a75682c0d0c9660c14a76997ab2262e2a4180af209afca43ca0c720a2c928c826099c8264a0686426099462f5730ff28f2c149c098a8f61339054ae0b56946f21642752d537e8cd513af5ce0c141912bd6b213251797)
(br 165
(k 8 16 0x3ed96d116b061d1fb0921d2f0cc3aa20e8ad38028cc182a2f1ddb10d46ad5f8e6bf00b385201991445e0921f7a6db0fdd6801db0b009add185e5b69db83dd03e61f6d120c3a3f61348a178e87c1707b74a062b4ad41cb828160eb2c7cc0cc19b81d83692fd34bc841d32ef40ff2bed93e15a70cd1fa61b63cca05ed82a2f1d0f90661da7698f60cc186e17b772465695a568b8980e95eb85db46920ed4691d03b0856cfad942ad0fd0920a2e32558e62f8101250742d8ed392c098669db60c9374c2d040c9b4940316ce61a190537c2d818289fa926502b571fb5e8574e3aa2248aea71d4179)
(br 171
(k 7 12 0x1d0983a135705c5e163086474ed8188c6125832589224b0852490d146ad2f03cd7a9241ab4f2231703003a321c182e16ad1302649a76985983db190505c3ca485d44729ceac0555d197808052301f60703570bc72150b016b4c4192c8f2922ad8e722f1d41)
(k 8 15 0x81db031265c9f2509426db90978285e251883a0d05430e6425e834145c2b82f063485e046f8bbca882d814189a165e020172cc19ec170300d25b4059085c72ba2ee0c2f030588203496111a830f3235076624ab8c8297e5d01419231715019051701482c2620d3a91f32589a16824182cbd73128a825191bea35ff1cdbe3fae2a228c5439c08f223a351146dfa6d41390167))))
(br 152
(br 134
(k 6 10 0x1904e561591966572f8caad380d03605139f89eb632aba60672d9ebeb4c64b153875671296cf4345b06c025b3d4d290f6025b004b69a0cec413804cdf433d30040a5bdb190b)
(br 158
(k 7 10 0xba596d8e8660096c5e34938ed394c6de585b0095e98e14b92f1b4edb1d3d10e265709219a11e8769c3d918a11e8044e1c59197d10e07b8c84ea742269ee9807fa68183113a6bd832921ddb0b)
(k 8 13 0x334ed53481904f43161ff7d0649b4e09c0a324d09c0b1669db0b03dcfadb09e9c290eea93e3eb4c27db0336c3b6e1600d278da734de4248769da6138076c2da4b413874270096d3413814b6fa320280447008649c5f4393432b7161619c14290642cfe4e1342c133aa349a521d5bd5092c21900efc024281a199f00494fe4ed27a04c2c018aa491915938561900ab94c130c84e02167e07b81eecb0564ed34e531b63a7a5d84c3215da67d033106414570783cc042d9c0ce9836012c8ac1b19a71e8191b03cc042c9404f2c011f86d2b7f1f91ee985619a73533)))
(br 122
(br 158
(k 7 12 0x1a40c27a6bd038363a0b8ffcd20ea783a0f4e0c45e1703bd81767138188f0f707d8674e7d286f44c5883dc7fe4b87de98061ba749ad04c0e1644c934e01f422609cb93c0fa66a11f4e065902edb8f1f29db63a0bdec18ba0505d645d00918cf4a009849424f4802f61e23c9c130e60a3feb171b0b)
(br 164
(k 7 11 0x2cd391e24ace99b6291269c9e6d87b806c420f3fa749818d29da629d500c0d099242703d30b7b52c89924272b09c0e9c035b974a4cc2fe83dc0d87baae9807beeaad3806fa018aac20fdb07)
(br 160
(k 7 10 0x3ce985f4e0eadc249f8bca76d82818a62f810b00c7209006ce0a53a894a1589c841e5b8ce850323d3c6cfccc5e8742cf2198661efa609806b209c79241f8183f10a140c9cce9c231455e0b03db690a4571d0f6934e02924b2fa5b9025703db07)
(k 8 12 0x1e49e330791b02a7ea812108b8721707809b6074921e17a71b1e40127ce7ae299e68d9c791e75d470a4f022b801925e43dc40a487de98aa495684901049e4270d83cfe069c029647f03b60e078813ce78cc2e021278c4a23019e414159fa830c2959283c2b04c3c830ceb40f741d24bc93b4819843aa2e09204f2d20a6d81d818d198251f8b858d8065691695816701a4a35664a3c3549f9093cb94ed520c132496e3b4e23e0ebda485528941e3eadc847d03c4921a78136cfaa6092424f5a0e249ec1d5d1740403599757eb7050b2f))))
(br 112
(br 158
(k 8 12 0x15c1f605b2ef46725cf41607cc170a05b387d843519388a136710a267a03fd857e5d03fc6c07f83d44d9c2f2c2e803d2062140c26362c9e80ea60b571fb12f063d2982c2c8f9a4218364a21a8cff154c5b3d1a47a2d9194c071e8d8f984a0f09c1e36170a3a40c978308a071f32fc02519fe2a98b2e31580cf4bf2c85b3ed8031187a4b663749c460c82494130f03dc9ee1058195b2890c7cc7a370a1742c0f04c6c2ff3a534b20789cfc0c7cc133d67a7)
(k 8 13 0x1db0b01b13836278151a70581b3a40367278370a3e6a2ae6da9998426d89b4e5e17858db0fc3f1b0fc14134ea20869cbe04688bc431fb54c47ec01218863f3117eda98380940aea1287f83d42c075501b250b530b20e02858473f511d4ccd5c7ec4d1355caa04814dab31b40a6710e1567cb1b4e21ccd7245858a22b0cc0d5caa6a81c660085a98d545159de599b40a1ea65038ddb3d))
(br 137
(k 7 11 0x14cf20fd83edd403052a8380a961940c3ea9a28175307150355902c152c17e3ea1ee06190d514162a00625dd291349f4e21ca4050a85847210189515f4f6bc4393405a1c9c0baa02b49e853014d5f54e1a94f6c1c3d8077d6da2a98264d0b164db4583151f)
(br 117
(k 8 15 0x3533418150bdb0cd961e90e7b2c8a85be895289e8161ec28ade81597055a40240baa69293d04a0c8042e0a7a1edf5b62a1732348da139281409264146d028259c0d8259c8604adc2ea84a0582b49e806b94281205828d443851b0265236974021604c061fa148db7b86b72ce660666a2f7d1166a2fdb0707a0700c2616fa29de8274e32a3e0c3d6d87a0704c2df43d8b226174e1fcd31f070a2a3e348408dd395b2e6619814aa0e02a581eecb11f063e0711e3e070c91e330315b38ac8835d534819050a424022a8d9981c962b4034b910731e6583154f)
(br 177
(br 92
(k 7 12 0x4bc68f2d26e0fd832ae10c0c562b8cd395b2e6601e69490902a585753998a6aa3c828550902978ea15c0c14c41c0c8567b07330640eae0c9143f060380e9fa11c023f270643c2e6665ad00653b2c653cd219a281d2c158f98a3332a286617075315)
(k 8 11 0x5fee94817b6258541f61e83ec944b1e8781fe077a4b8f4150b0f4aa33dda708a0b152586a6603d4028a0b439ebe80b1904a521a07b7efa8a0127afa13804124a098eb7e05b687c39582a1e8cc2a1a058c20133034561c7d17c1ea59db07018ed859b90eb93497e21c3859e97214e3c57b658e987a357d539991e41de8873d1aa0c1ec385be86a03e1cf42cd883dc1f617a6a715131f))
(k 7 10 0x1deb91f53d12c665f87b7a83dd1fb32c1ee4504a2f750bdb0f466199620b3d99a7087d50142cf4439ea5887292299be806c7ce9c5693cb9992e4406205db0b3708612051a843139b8940a162d8945b99693d0140b3106c4e7a1f4a4db8735331f))))))))))
(br 228
(br 24
(br 142
(br 171
(k 7 15 0x7b2cafc4c59230a464510a8e819af658a21117908478f87d8051f9880a2e2f32d795c0c2d0bc4f6a2ca8402324a074caa10168c86dee3d8b857030f8ca11bd0ff034265f0ce591c18a2031288c128ad09052c0bc4aea18ac85a0b3a0140c4a23bd1425f235a0ca063dd38cb22832f79)
(br 153
(k 7 13 0x1128852978469d3bc64eaf4572923052324a1341f657294b05f3a0735e46b422ba96411bdd38477a3a948a23a1607a80425118040b0ff4fc43d6bc230ff40212ac87ae596a595707e62009847e5e3f060349c0d01e6599d53bd80f3cb832f79)
(br 165
(k 7 14 0x41884f20c928032d44c3362098b41927dc18fa8ba6ddf00706620f2073a7b1020722291961eae950c1bfa8f258806191f500cc60cbc41460ae8f2c23c8f6462e3da457a2595ca4610bc4a021983ab04cf6450bd022e866b6442e97c1d0ba845910641a52095840dc300fa42f128fe860e3c290369c0186ad60cf2ca0c4162a2ba0c230b511d)
(k 7 13 0x5203418647127ce632175ff0fe650bb69745119df0a250c18c85c441420c64142f2b45d745420c06c2418c829882e05dec170d2c918313f39844311142ea6ac0404584145120cf22202028220b01014813c80b7c80a1e4340603565e129e41e44434145c33c190c810360c04029cc8405031731e9))))
(br 118
(br 112
(k 7 11 0x510885421618ce620c4b4aa026455d442302042aaa2368841e22153d08e420f274ea29db61bc65618bba8134908ba460f55062ce5db8c9ab6066a0ad9c8611d446d38b58081a0911c12ce6a150bfc159d21d1c9a3f2753)
(k 8 12 0x15a706b66a719c3529d9ed8f814baf19e4a71f155b605decab4e299491855a706a3fb656222cc12a61197b934576dba85e1a82564091794c5c0a08cd4a6233ad60fa9547a0516e145b4f1d4aa152882e513db301f5570348a1f6ea55054143dd39eb3896009794c2e25828f5ac1e87a1ef72028f69c46440fb2b85b829640c0f70d9d044ae521883c7b01828a2795681a6aab4e0d4a61a02818ba0329db2d))
(br 158
(br 112
(k 7 12 0x384e301a2932530d0fd043f08c24b506b0c28222e8fd3c1288c190a21804454c4309d84025d0be913d4a4f9cd4653db4e81f60f79116a02090242e1a29ae91869188081a12036945c535dab10c430781e321fa3493cfc0594d150e2e5dd56713c2b230d30a4f0302e224f1759c349b7bb0a34b3819426927928224f4291c184a230c5042c613d5b)
(k 8 14 0x244432e96c7c47ada788a2742c8a53978cc832a3c8e0d3c26d38138f83057b70e3e064d24f0f70472dc1c78f9a2238f83daf067447d43db10f61c3d5b459167115321160d3c0176e0c7c0f6bc3d1f4591b30563e1a8d19153450645300495141723ad4118bc78fc1832439582507cea9c4c012d9748c2c444d0ca741f298b67a0028e2db0bd87b82170e82538315a8b71f063e0bb1f4e830b2d))
(br 134
(k 8 14 0x27423a70872b672754f664391821cf6f48e66bc9e538db00f1a28a42849e1eb621c98d43887894044c07c98d4294380959060085a9c6d03d6c037a46220444c1788443e4573a0245c225e9e8580f54508c2c3f6bd83034ea5a8343e40d2b01e253d13296b344178ab83eca43faacc227fe1fb0bc4223daf1ac221f68aa7910340349cb74e3216c641396cbdd621acb7b6ea1a4d290645b4d0b41)
(br 122
(k 8 12 0x369c3c86802477a138c47406ab34e028d6f44c2849c7e0c271d02703a723c5e3e1dafd517b065a8acf21a188b22d869a8e82b0d1028f2a938183e01dec180327188ed7b48791ff0ba5302078c47c04c3cd43d87808791f2798dc85e0bb425e0a1e4bc1e0203e049e6a419e4c43dc444d10e843d808c44404a184d5d270456e3c07808b612118214281ad98ac82893f484e315d1d0b)
(br 146
(k 7 9 0x2187ab63e0c47d9c3d41d50a23d270f56c1e8f85b3d916703e0291c1b5b48270f56c7c188f47d9c19118f5ac2861c6b2d8c8ba5b4d0f54317b682160c47ca607cc5e4118ad0c433102c081f9101ab6527a27c4c463d2dcc4498988e5d23430b11)
(br 154
(k 8 14 0x119ac1a8140936919e44b325136d4c740978664a6519103aae36d154c54807320a1199ce411c748446033520d7ea87251146442bae64487af0144a354f2300a5287b302d82aa8ae55b9096be643926894855b352bc0616ebcac5b1099d554475a40f3080f190fd0b8041cb689e020280b4a2ece1228a599c4da1a863d80a38796521c3c2e50aa50a863290a8e4ca9546730fb711c1e9e1b5944c89878f68f22b6225996c5729b3836826648ebc0976e1c7c10cb6722599298b6a23a3d857c594ef515ac3d938324d43ada090eb711dc4b623a4c477143110b)
(k 5 8 0x244d505b586a3cd9810828060c0f35132bd02799111))))))))
(br 152
(k 8 14 0xb61f9279680a0491c9c0ed78521d8d5b3d0025088f6e468188e0f4f5b3d110014fbd07b8db65ded681d2703dc054c3576d5e3a0f71823b966a05b0f3db1d5e9e83a0d4645b1e916045af3cd474bdc07981866345d4d27c0618ab53cb69ccc0307a4fbd04e5bcd27d38c85b1916cba9a529613ca62d9e8e8a88d0a938c45e00ca55c03092574e13ded683296049a927bd0924e2fa77963)
(br 142
(br 124
(k 4 5 0x289a00a489a2da732c5a0b832f)
(br 117
(k 7 10 0xbe4c83051ec0a2e20c3a28cfd41ea063d9593b68ad418285429419781d51275d04c06b72e9eca333ac8a26602288442a14ab8510a8b8a2622f0b02d2c4c82a2fa5508f982e0c2520c14832fad5b)
(k 8 11 0x619f85a05ea586620a05c6286051c404655b11032710500873518f982c17519b6a54a62a22283213269485b065e05474050aa684e170bc4eb62613b680a4182e524e14a0e4c640ba68163a2d8c8092841b8906321767194ad418bad84a34b398ead1720d6c54170159c6d20c147e855b310b63357258e2368fcc42d060269af40e29014ca31288a2bd4e8a55e0419924b57a24ced681fe8f198586557832703)))
(br 122
(br 124
(k 5 8 0x5db96a81c49690aa490741a9cbc67075a40e6207d95231a711)
(br 194
(k 6 10 0x22092d666111ff0d6120ae66d64e078bd7e092e9a8d3149980c081747403496b270498b6b0880849d308f6cbc2c0e93824492f07)
(br 54
(k 6 10 0x106d53547fc1d3681db909008522349c0c146e1180d76041d23c0f49370b1243a2aae831030507)
(br 236
(k 7 12 0x483c553cb70193c2a0aab8ba0b6075e62338ac182b5e8992410cf83f47421428926107ad819a82b250784e36a4818ba5f12bf0c6d049591d6b480a01938ce622f09d2605bf03a14ed666064e316d1ac5e250cc8c1e121785e42032e48d76042f0155c0269d445f0203a42c25d350240290add68382f06d03855b1759cc4199648c130f090125d67150b)
(k 8 14 0xd46211102078527024022784502ba4080e2db4a061423be462e88c061e20d5a409089445f021a8222fa707144122f0b2113c09caeb46a8369024030202402d2150240302110b251a411188553c0e00a42258b088bc04e3a4d4411318135466150a927330a9180615490fc5e0900c142a0f5a0992425078e8420f0700e10b49385b8d0f0335172330a8985f099b43d2402838548142884b66606ae00d4e225adc80369af833f1)))))
(br 112
(br 158
(k 7 12 0x13e0fd0b96c2d9778c461149c0cbd42513e877e3f146a550878081a81b8ae8351ea940ca950a948c4ab6221a846b69e09c831a4d47ab60f10311813270f184120c8d23d035b251464ea70a2983c430ccf8c10f03c643f40cd288c1e09a98b80f190c40445188487c94a059194d7446edabc47f0ba48f8d2ed3845279a88a5d539d0367)
(k 8 12 0x4447ce9c6b14a022216016226b011ac9d4c232bd1a0657b58462217d84f0261a35a48422eda99a9721c9164a510b027db330044736a185a984299339c25bb4dcaa86a084d4cc109ab486baa129442ebc0087e90e2e09e027217670048a8e006e601e6cc80752a50e53d6c4400d9c024300c9c0f3680d6c7cc07949245b03d138c1e796d8b6139a76c0cd634f40c604851099cd70c3d0da15884be412d26aaa1743c54a0f02c31079aa887a0851c620f352f705da76f552a688868819e81e19f6c0cd634430cea24eb580885511353ad64e09c87678b355307))
(br 172
(k 8 13 0x371e85896114507a16d552c019499898bd134ea2da83d05a89d401028186e5102cbc3d110e4a21103a50a71315998a2113d2cc27048044c5696421c82437199585508a58dc7a261e0f4444523a58d3538980fd932b330dc66164a32258cce30040c2c4bb32bc161f29a0894e0656f4c0504dea58051f3299026a13826f41c938320a091b4125d35a7045021bd68b6093d2994998299385212660262d9ea5299e85918be0f504e050f303093c6030bdcaa5207987d453039d0f9274ac033d8195b5511ca4559d2307)
(br 182
(k 8 14 0x61ca48a00894652c1294d145414a685232873d124325f07a80bf4d3819e41ca3014a4710111cf41e8a50c02a61fc02db14e7514008a858b65282804a78c418285417011c42e7a4a1e8535e1eeda741519d38186e1aa58875b3d02d4e2a1e2604c19254301c96023c9888a073500487529e56cf40fb07a323c83d3cfd8010b1a90e7b5e56149642f2185c644b010dd74028b80ada2586d819b5ecb20e020dcc42e2f5d6702a1e17128293743a18f6020aaea398611c1efe1e8b8357f10e6cc8150b006527b522383d3c02a58f684f20aa0cf23da55b23)
(k 8 11 0x348ae873310c355b13a58696a9e87a961174d4e2a0650e7a1a8395b3819439e86921018388a0715b31b4d200d6c1ec59a484cc6909c2d2c008159cb300d5d6c1ca7152306a0e2d823d3539aa58060383d670312d990e5d20d6c8c553c87064151e81896151e928353317e52873d0d49e9642260a812c18a8f53ecc288d50a662a54a162a0d27a520ae5813b48126d8b3d36d1e2a17322585b83154f23af))))))))
(br 152
(k 7 12 0x4914b185400e988cd3132f4650e660d79e4c97d822c36a8fc9a4ccd40bd640a1d005258de41a46b1d56d3f4c6b348b69f7a32004670509eeab6320280534a52c00cb22918406e20913c33e5192512c66d63618f16d6198573c9d69d28012921f5466187ad3e01690accb3815873c822151d09e220c81e3904eacc9ca7f11c44194ba9295b3d)
(br 142
(br 159
(k 7 12 0x874e831fc02a120d3b4a2a4c9b483959712c439912e9499972904b4212cc84a7212d489ecd4c84b42a9150293560ea4165c0520445ac6441cb9ac37c5ea23524bcca193241ca8fc0b418884ad6061ab064b0047cea405ac8010b03bdcc8a8b902830a811816b651b46d1142a5440d085283a53f31)
(br 124
(k 6 9 0x1f5ec2bacc19785da103e707521b4bb074a06655532e06461494f0daf60324e182ea332c0a88296e7120e555241d2881052045c81495101)
(k 8 12 0x4d3d84cbe14ab8022f811c42c6d2dce20a4300952a52f8309a00b885871052054a5e529d46d5931064060df4050b80a0289ad9b405a0c1452c18aae96e3aae9ec1128998710b25ac809180b15e0d6c01f7d4ab62a35a5c2e1494a160b8fd2ccf02e960c6b184d23151816701c52118642c234b0d332a14a8334b06b60a00eb2335734d7a9d3e8592c3887ec1808181701b0864036d18426191940d6c4ca956c8305b08a8431710ca95297b081683178cc98327105c07d25b0125)))
(br 122
(br 124
(k 5 7 0x28dc824a8c08586baa0e925a401829a6aa4907)
(br 164
(k 6 11 0xa73e8030dd3888360fd51f54e17a83c55ab2e062b209926d419899581e074e098313303d30121b07d38ec08132481e074ed303c063ad2154934e2a9274c497d07)
(br 104
(k 6 9 0x5178a302161786f54b907406290587d8030b7d112852e12a781e21b2f513c04540285cfd401a8878803a70bee42f18d7908a2090089e2a932569)
(br 214
(k 7 14 0x2f164aa1d248fa66d60497fc164918e73170302e4a3690f48920b1865c2332a131c9ea20a17544172dc25ac07d090ad609a8a18d6512f9327c4ac3088bc0788d080f119913c0f9351010025d2307801049185e1e17402065e87a8b3988290fb03e5c1262c499904c92ae66070242c028b88b582a87d94af419ad4b20b130cb8e4f214c40c19a353d245507a7511b)
(k 8 13 0x33f100df53ccc2a018a5a4048152462150702b522a445aa3f21f444174e412d65118998620f154f14462156913c2fa14c83d39a6218869c2169023523f25b8620615044d6379e0b85402090dcc82f05048d63626876dc17097d5511b30cc40c54a862c0487eaa180fbd265434e2a7ea0a8dc9d0ff0a43b6e248310503d30fb04c4d04466265fa4a18591316524540d8045c1e31037d0b)))))
(br 112
(br 158
(k 7 11 0x12f9e6592e1f60d85816c3ee173cd684694b8369e2bc0c5b2325c944f4b92e1f6af1b831d24a3f8fe22671b0b04f111b3da91a47a03ee742c694b8434f4b8f980a133d05d3cc8c7670bab64f0b6174fb1116a9f657f098e3e6cf060bf49ec7673d0390785c6cb622354bf4fec7670ba5)
(k 8 14 0x2e60ca50b3c838486a48b990b264b7b95507eb321ac085ba910e426799691520dcc828d756bc0324501b38284a05017550c695b9901e2516c0e64d6340d837164f05c8e17c8946e05ac0300d6c7127928be62f51977d0ea423dca3421da9150e1f7322aa345fa1f447ecb72180a7f60096eb75606e4cb75b250368a05719da5113d0446b8113b6253a94442c02a1e64d635d881e71a7a01ee1e73a26a369cd4cc29c445f7653f18d11117ce87a35550d61117c0899113d07eee3110bcaa11734c9a97b835c30bb4e222f4d07cc2d90e64f403358d07))
(br 172
(br 134
(k 7 12 0xba01024034a028040500d2818be1907c8b609008511ca7ce6ce39b549eb67a261e048129e008260419c0a3928b62d9e8175b050ccaa022a849185e8caa8120b8265447cc80a8512c091fab9a2383c129e2e865c43e4117342e2227c4a5ee4f20544f4a769832457d3304fd31913ccd81bd55131b)
(k 8 14 0x24df604028460409c992423050b3729ca508622377d0b043117d08c0f313a72bc0823a73e9a9984921124940515c6a921e61f42c7d811253a00921c340a4be9a87c8520cdf42c3308955866a2ac09181aa4be95838195505317aa06dc4063aac438eb9ccfd665aa1634d7f56243d795ccc15ab856aa0e134e65ea0d97cb1c1aa73130f11ad93a8e019c4465782c4c6e649e07e85c8e118e626370208fca019c45c5b399da5113d))
(br 182
(br 117
(k 7 13 0x14e29811748621c787f99508b74a0a161a8037d0b331424f3f80419a5830ff523f83e65421ec6c175ba50b1529c0107e45181278dde87d52808a91fdaf325f681509f45f5bd28d85a58359d0beab4e12d65f41c5b9ec2caa5b90c9e952bcb921ebcbec870fb9900d91d0cbeebd724387dd49481e6dbd3d)
(k 8 14 0x2943806250a90e7a320963da519108fa068a688073a1089418f481d3803497d0701efa29c530214806fe0f1c4874a166e1f42d4e661fc1b59116960c4535036027f078751b218fe942c5403eef421d283ec75af293e8334e36350fe711b1c43ca527a0494052c10ea4ef99af5ea9caf5ea9c26516be74fc4094a6d48a1283e1c3ec0b1ece28aa7a53d13204254302cc419858870f12a58088a3e839a96a8716c07a7a53d2b))
(k 8 13 0x87719b4060180806867a039a8d2350ae874b00cccd27a228a8d5349e90e6642262b9a42b9e8d4cc3d4b1f56e1eab8387b4ea9c2c548c1f4d41c1088c17030501cd20201a180e4a7a0640f4e2b660380e8d3d29c7a4191907662a10d0ea53d114545610c0cef1590c3d1925b3106a71514ed31951234b4f07b7e0a4f464351ec382a058590b22ce83625293d05466149e9fb82a4b0a54a7a9e17e5234c39e8873d1a999089815149e896439ea7d98353320c54198569c01412d27a520a8f42e641a4a4f447c18a88f834b4f23af)))))))))))))
(br 192
(br 100
(br 164
(br 117
(k 3 4 0x16c4310848b6098f)
(k 8 16 0x14dba7f77784a1c8253e7772048ef6203e5be8c25d008248e3e1081ebc619f74967b251325e2af19f4c38ba8e40cb0afdc9d8ea5f21cee0d7f71dfbc473b85fe270d7b1f2b1ba3bcb2282f1b7551143baf9d01921928ecb721cb22be80f92f9f494e93bb91d47210af81a298fe91fba1ee23c8782b97d09e61f20f55bae5ec5b0849fbc7c4c3ed7ae4478d1769d3fb4684a04ba4eee6c407c91c947d21cb175d22e976132704c78e2130eb835e12804fe38ae88413438b471f1d04cee01eac2012ebfc83c45d2ff1f9c83fc127049a400c9c123f22788f9a63413bfa4c9b0991585f4026dc4c0649d32d))
(br 154
(k 6 10 0x126431396c47026420f11ad8957b3884c0544228641b22036459c38879adc539b132424aa9938e8955f1c84e422549ccea62623091529d04da413992119c3c45b2305)
(br 166
(k 7 12 0x5a550b42455184b4144e9f43b6255024b62c4ed8826aa4e96ca92647110019545d88437555004c25a0732b6258c5846aa2d0912a8bb12a8c28b4a9682819c7008c20a22160ea5c9cd88e85cae9c95893114c70bcc84be89a585d499c89f610648e77cd05c8e424f9ca2e4c91c849c2713ec0e3ea1124a1c210c9240e16024a2e5a6548f8988c5a1d0953)
(br 161
(k 7 13 0x788842d07c84c0600918857ec4ea36c45a3a4acb842d92652b2e0b8e4442510b64078cacb80f139111fbc905a7dd90862cb965916cb7d5103c52a0cc781e225611101e32b2e161081e23b85d7ec6539bdeca5eb435c8803b101a4a21cb1d4b)
(k 8 14 0x773884c0fd250770fc53f1104c134b1f51a1f85ee54c1301f72ee16a21194c11c985a5c0365c9446b613e420f8b6c81f2a1c43db392126710f8b03e1f2a160862d2a963ac2e7fa733899c1f47536b0901207eab5024bb20592e54cd33694251dc24bfc1f4753013df078e25686909f98e4b266040dad259707e6109ef93e172507812464b064c20f0188c2c04c5cbfc01c09022ea33f23a9a89393ed903d032a23a985a1ceb4710b8b0ea2d0b953a48ea64a1c43ce552807e5528594d024a220fc73767708dc47d1303ec3187dc69f4632a916e54c0743c4655b96587ecb7d0b5101)))))
(br 80
(br 164
(k 7 11 0x2b1f0381906958761f131181f1d9583e26239503aa8761c89d9c65084763fa13bd89a28c1090849c3b470024a11d3fd3223a7b9de78151cb887621472fb04a536fb094769ff2a138568e0e04a6761004cedae2190c24a3fa98849ccb0ba43c11f478b1d)
(br 154
(k 7 10 0x15450ac321f0e295190f91032ce0cad85b00cd8b667190b4103e561905327370b0c2121536a28985b091fc2fb170516c0bb22d89c0f43024da7752078a8da0e0420f43a90aa784e07a18daa93b951d)
(br 166
(k 8 13 0x99b4382d0f4522c4345ca8e8aa2652a8a1190554951d5781007958fc380f98249576d8b1d1723ea278ae41215df0b43a920342a09df13c4447ec62c5c78a2952118f656d308c1db41211cad36194155530462b552295e57a2856ae3a9604c5623805c41361251841423db9c5042ecd8641129b18772f92904ac04cd914925a9e223b7461a90785a1216a2c63a90512432e92c4ae554726c921e83a60e839265d00807ea084464ee090f04c5ac2065d49b2b0253e71218989fe091d47950b)
(k 8 13 0xac261eaa60c91c2e4a0996c3246308643c5501f1d2507e485a3b9228e4a1611c1e8a03c2f1455070e2ce473943f23f74092c5a9808237102e4a05c021646320a13d55220653746160266c33858c8285791032095d66d1d54710ce321e0c96e719b470b010af8215e043f2209834132b4961a5601a12131f711cbb6e40ab67e6c4b195500795bba49345d96e9fc15d012950f560a3cd8714fcd8981fca87a8376ff178e082b0fd4926c1e011fdb8c8593a080e450e80f45c901a870e8f85633e9a288a5707530940f03d1d9c0fc593d6867454b15))))
(br 140
(k 7 11 0x6f3e32c8986a5a5702aa6351f102ad0254dac2a358ac0f11fc847f4d74c08c9eb4ae374254c0d3381a032d07c062607bb748cd5541ac0c71452711463938240ad615010a4b593816055c128fc9c030c8288e2b5a0c84c2a0649306a2b58481a0f8183e561ac3d4920d45275391)
(br 190
(br 92
(k 7 12 0x8b174124e05014054128d18511441228abe38554105682ae7e4e051f304927015ad5d2c8b1c4320a0780715aba3808b1d304c92b12a87dae41cc5b641f87a881fd39128fd055c9e043f0947e020c82d68ce078337a0788d7c210788d5d6c019529921051c842123fa09387251013d)
(br 112
(k 7 13 0x3b1fb1fc93c44593f2c019f8807ce1da7abde87528ab8b4184123f90b40b246b161e8d53c6c6e40b00d5c059703c067a1288e1093819ac681c4253c42c069c49e1205c91b212053d0018fdc593c51c2171351f)
(k 8 13 0xd6410fde489220bfdab84a0fc9d06b47fb11c923ee23db846e203355502d11902ad132700928fc9b268925a38b844c461204dc49219050ba7fd0643dc030caa93812472ea8c7a761d66c9a0f01410b047a613814023b09c0282160012bd3418d061049c4fe5fec05c903f2b27ad0248e71351f8703e5741004ac008ecac2722cec0f01410139620ab918580a010481925108047656064141ca38081906ba892564e8238812be3680412721f8a891aa85f2703424030f2dbd)))
(br 200
(br 50
(k 8 11 0xf05e27f60f9471f03d492ae0f6342c87aab80b0f51f14c16369edca788e80f4fed1ced2fc38f861574509c4313815fc2704815841f814833610d7c8e1913930064e6e16fa17c563e01276a6aa298f514118482e47fe8c9d040489904f419238ba1ea3a08320a7090c822d11849d85e99262195820d18bf27e4e0534c5693430b0261504a183f0f5187e4fe4ea611d0c21078fe82b61188e2641273d91)
(br 30
(k 8 14 0x2a7a3a8f53c47c3d8d1823e1d8580b3b4f1571d03a2a3d2089a2d228750e76218ec23208483a8e9e3190524152092c238e9ed788a105542c3ff0f8f983b2fb0ec8316a61d51a3a7a1f77a0798bfc1553027531f0fb5780f930b6562a17d8b69e82af220b49eae0f4750e3e0f476340f81d4e443704c827a0f52ee249050415f2392ee2edc125c7a1ea16a49385a099ea189ee2087c092d5f9104f4ec2df415107241192414122d9fc551ff410415f924ab9d8580485914ed4c16d045b218a6762616453dd3)
(k 7 10 0x86a30153c13d6e8d0403a1883462a074142b9215914571d1152f22960982417519049c09a18a845a2be8711f508926f41684d540f145d33b531a68a08d0c2ff239382ff230343282b72216e5e35ebd09d925b1f09c0f5bb916c432da3ab809478d1d3d)))
(br 210
(br 50
(k 8 13 0x136be7b0546ab23883cac1f2dc0f0187c8ac35029fde9a280a096d801250280201dd88e9f70c98516b718b0b4716b019bbe84a24877be1238864920a124320a079280e9858476d8f8760525c94a64108efeeef35d3550a2259309412e2094253b0b5706a8e11c3e5ec2387c83d4fab20b1741e090246a8e7f63e2e9b5961c42a1e8d4a67f256048597e8a60242f6cfb32128012eb8824ec010a878011ab8beacdc8e812048168c4a81ea241270288ad31452a16288832aae03020a881a33f812476b2701ace0f748ae1f47015304e822082d683e1043cc2ab7af14cd3151b87d81a078e85b3719b93d91)
(k 8 10 0x2995c0c91cc62d7d09c1e090d4bf48fa68a09c125fa591b8069296d051c091a83509591b91f4d5423d787b963e8fa153d0f46a15cb16dc8530f14d1c7c2fd064925fe07825648eae3a0fabc535717c9219b90da1e2daf81f636806e5242ba48ce8a125fe0a8ad0f0124c25640c8141302066e4f419073707c15af082512993872530101c543ec00a4c640e005b44a091d574791))
(k 8 12 0x2753118530aa78802270a9fc87dc8050081ea4e060a8044e1f1a1b5c46d0f02c247c118127616026090b0554cfe40485b241553db1f8707a7f61eac83a3e13c5647f61fd8347d14273f84e090284e013f6107ebe3b8783ee431903aa21326264145345848fc0908c144e5c80a8b880a11939b85be8098b115442a146a23f27008320a0dc84462487848580a0183c0421118da3f0f278104e060a8b66e13ca9185b510a8332a1e7a0b99c1fc98250c2a7487e1e0205cdc7e15275391)))))))
(br 204
(br 60
(br 98
(k 8 17 0x7cd4af27842971f13064b60907c991ca78d95e06d947cd48c1f0d82461248611f65086211f09349a9681e2d1184c430b886171305cb46c61249c41f170c8281e0b8e44c3923807531c9d43cac041f07c218847cad1c4308c56fe726a22025613924da4d4710c8962e0a0788c3e07b981eea0785d4c61499c8081e028b8d81c40eb2c10c835d4375f0992e0f0f93f1529b28b038f83e0753096b1a424da4d4b626cac051c3994c72752b0f124bd9b1ae3c2406b3872d6008fb86e0f03f3d52699f1a40c6b072960f5b4f1941)
(br 106
(k 8 15 0x57b18743525e98d6635783f6237201e56d663063163aae2bcbdcea6318f4c1d318fe60d8fd8d446e41d31ab9f8817dc62215b93ff1e85a0501e5b2ac30aabd2801218e8b400c5af445a18d48b01b91101ccfd30da2e3915d1e2dad4c4f164be29111c5ac15f7a2236088083271052b8a6a9459e8c47429329ac2b9f98b18921ab282a1e06cc20fe35e9896be8172d8ce72621c8d8086c53dd8633836c6ae3086c1e5a3188643b2627e008f49471116426265050b4e2109884267653504c0f2d15026098d8262a0980814ffc5baf84c775b834250f91b11c04c51941e9e2a051fb184e26535111f)
(br 100
(br 82
(k 7 11 0x30c6e8b2993238b58625a1b813b2319fb094170508c531089848372d318b04c0987a8e46c390501e7e02227fe027646e0e41453034844613169707e8b1f34b8092131ec8123f2d3102e391b01e7e0206c1e2720a223f60e84a050dc248c04c5b59e839110e3360d6b062099b2d0538b6b2e59c8f3218fa7b77dc9087222262335)
(k 8 14 0x2feac5ac75bd09e719b0384b090d06ed60788918128862dac0da788899b23ff1e81f2e30d61205bb4b13c963ff111d7dcb0bdd627186e46eabd07ec6a4b08cdced0d43e6c4233d7daf1bd41183c1b078fdba836be2201413318d888230984b59b8d912d4dacaf3e94c74f46b3184b02b58391b008897d8136b0898d4c1d0dc62c6fb63720ddc6c71a0c412fa07c8fd8d44b8c41269358d2d))
(br 112
(k 8 13 0x18220959ed781b5971b04566ca2cf406e0875012b4105682639610462e3490c70419d040486209895ab85b818ac4707e09e93a4d0ac929d7503c8e06843d931c1063b28b258862292fb977a2bc6271570f43138abaf4279c46cb631e3491d4070b77682ae2d1d47221a99e8415731c12c45a11e64473910d4cf462f6104e4299ea1857390ae82ea1c506c4042da09895dc89721848c41b0787e62094ef111b008c51dec1f8d8040a0fc6c028e0f10a67109f814c40c128fc04010f075470d19d840e1222d869567028427e0e68e0f22c7dc06ce5b4131c11f)
(k 6 10 0x20dc8623e20a343e1a0c434ac090141e2212098e081b6507bd81e0823f1b0283c7cc40c1f08862c60e0b601412b11e415f164120d63d7c4c0f2b1f87)))))
(br 24
(br 100
(br 78
(k 7 12 0x2308d3c310946a27ad918be2b2a47e7b13671f1bd4a64a80fc5b3884d4428862cc6c4745b0c8747507d7cac1f131a82e390508e3e23074393a95878081e65102e243278983eb11d1b11024fa1c8ea5f5d84c286a0f83efa130e1b87456963e81aeabb1b82836028b92637298482329c99c89b580a18be802311f18a22371b63)
(br 82
(k 8 14 0xc3cc9b2f9fe87fa3b80d3cc3a9788799fd804a98dc5a1e61ba7987c8aa11cd4d6a631812d66e1b8c4b53e409908625a6308e2b8b1bb5dbed81bb588cbdc1bb589e646be11954188988cddd72c0ff41e646019c53cc3e41190d3e4092ea798c2bb08dc43ccfec4311846ce2d318a638c58ddacbfc631c40ad62382462276f622dc8404a9813b129c58ddac1b98b186a093056e625a1a824053106cb64b9ac24dc8df4770988e6a174c2720a07877b887c81f6fd6772dc864f391b09f0f9608b8e41e470111)
(k 7 12 0x1586b08ba91808edce46b31845d4b72d0b2ad382dc6c4cb16591888046dc1f25ee08bae58e8362dc2cc4b67406ee3261625814e207024372c2281f223826df2dac5be59149e22260dc221627809376b0939f0053c3e45b0097fadc472c8c1b85b1812219892631452d7d)))
(br 80
(k 8 11 0x8d3c3fb6083445108988c7c0af1845010a8784f4505898b117885832aa46185c48e11878f888091b10c3c19079288e090248ece0483e8e426a2383c0fb113c1e8a0051c1e3e220280f670fc85cc9a2781ece72623a06c3c4515037361d18286b70b084360f45312d0fe8e09028cb2b958084219159289eb615d9cb6620c8948b2dd172a025b11c7e1fd88f82e2b7310b035de2b06f3e4f195541)
(k 8 14 0x34858210ddaf140480505a47c188623f63f1570470f91c4fec3891c3e471239fd8fdd88e27e223bb49e60ae1f23fb5bb88828e3f6623e1c41e5603c2d213f50e45a3e23a098dc8e80267f6184426a010abda3c38f8410ddac5ad210cfec030f911c336f6200d045a6216065045a044827201a828e19753f121ec4caab4e17cfc420afd896265188036be3e7e62c62d451045a0de7c09dca180c22c3e5ac82e36201f27ec62d03207ccdb880c7e5b41310b7d18c5795c74c631d49f886b09072256b0102b483e8286cb59401b5f453f6332c4f3af09a7eae3a2b9f40f4f32bcfbda0247e3f6575f2d31bd)))
(br 36
(br 100
(k 8 12 0xce263396d2e4609837751ca648ebc0109872650e4cb5e469e58a340a3f0b64309042c20a5c8071a4a7a03d6365c743106c1216cdc0a2193c24c4fd4a65a086366e01828367e976303213231dcbe130f513c4a388b8230e84ee4130f5431b07f392fb52828390797d91a39a52e54c044405c6c024a2e5a42e3905116d93f1154bd03e74f2c0f9af12cd90fb92fb528483902c274c1b12caa1309b9536b)
(br 80
(k 7 11 0x8c9e056ce8b5e04c5e21611aa8568a220988c471d4266c0f716d3c6504b922c9f1a1fd81ea5615984ff835e0d26b72128442c3daf07e16636209484ce350e21e6b907b88abc9e1f98a28e80a3283d0c2a2280f430b312d)
(k 8 14 0x18b6b710464c6e16fa1c409536b18cd68a35905574c7d588ae8a1ac83a61ac22413910422eb4eaa6595ef4fc431ab8c7a618c5a174e07634631685be863105546345d3049a18885bed88415518d14184f63474fc6a40fc69c1f891e9b58b41588e197fda701403a68221d06346b0b126d66300401554116de9722080e3475a42d2ab284d81e06ae03c3737737a07f7ac603df4b5145b00c141b3f0867ea21be9685820818066b1a1f4d6e40850df4230501e217d3f0b1d31)))
(br 78
(br 0
(k 8 14 0x3fb6168fc4ca0b42cc6f4b1548556b16b480fd96a284909968598e9831588e8c6650b46a628a0086f3e43388c62d162e2826216fa016222d05b370b417fd01ee3a072285a410b7d02b4116859147ee741f0bc674af17883df4c8d01e56131d51a3a358448c3f960e8aa4604c2c7c3dc872e92c7a35af7f31965fd0f5bd57c352feba9541d31c687a329ad79f883e4f01e097503e12be0788ce4171c8254dac1183cbeca60fdc6c0a011f110458c7ec632286e310881ee163e3b85e23a5793c4c37233d7d29)
(br 100
(k 8 13 0x351f07c3d8f89b386a128d45b85034be13671f19cb6339acc93c8c084d47afe6a71626a239ebe8e81b3763003c580928141b129a4d48b6c9b20d8941f16ea2144b16d95f0dc238b7312c3e7d0988e6424d90dc8c0149928018b6c879c81b23928d46e25954931b8984a9b58772303d44c1c9dc3913431ae7c394f07edc46c710b83213309c82859393157a2e1f8791c0413118ca471f3511)
(k 7 13 0xead3551fccae3a1269f38be85841d3550e9160938b1bb586e2216fb8b62049410bd308616fa0e9f8d481242caa02821a6aa1d09124142485812aa1d416b01690e9aa874d5a418df515941047ebf362f8680fae2ce5b9b41124b42c6301fa67d2d4515cb11685a6a20abed81062c2ec5b22d041710b577d1d31)))
(br 42
(br 0
(k 8 13 0x588fb6c1d0065a05b1ed8630f560d783f621d3cc1e6c15b87a310f5db1f290a4ca310831665188a72c3f118994231e94d7de81567318b435858d6aa2d691ac466308cc6538fd0240504b58466aea8d0d4b4a4058f93c0b6303d4a5a63a60e87d7a5ea281f507987cb046cb5b0423960c43e40887cbfb823823e45022261d118625a6a5795e3a0fabc9e261b919e87127d795e3a134b297d07c0a8f888b72102c444c55059192a094847d678b12c7d8d4f0fb5e6a3a2d18227be87ec74aa0b419d)
(br 100
(k 7 15 0x1e093491e2c6e31022ea03d47ec7c1d8dcb0757787c8feef6bc4c99c4c75230562339588cb0f9756b318310b1a96e98750b5887f60f5af2ad382fb84a3f23a7a8ea07778963d5f70f10f45ebc351ec685f70f10c4fc6e08bbd1c7c23088e24584b5e587c81223318b4371f91c7c8a7f67784c46631685a638d0742623cb04d143d41318e34134504c479607b77d)
(k 7 12 0x1f539f4411043a8e0e879a60ebeb897aa73e8c7a6921569cfa11c32490b01682aba7622a84131abde9f8d4882072a82d20882d616358ea822d55d315d1a1f1d03a8e2ab8882320481482937ad22ab287f6168fa3e8a1255c0f52d0b516f4132f5b63a268fd8c0f52d07f64967410b31)))
(br 0
(k 8 12 0x304388c43e6c47c0f4c11fb1faf290032d8ddb104c62d0d656630e87c6918a0e581f6ff5b8821f0f4fc43e4291f897fd7de8131f03dd96b10fd8e8b40fd8e9545b094b66e16833a5782a3e0432e3e260595e2b01eaaaaf658987ca41f696b0a4b10b63d332d7a1680d4b096d61113176963b965216c6818bd80c3e582870091bb58c4221f208e0948359487cb04f47c00cf86e0743105c4413127c061b81d0ce216904c5bfc18a08b5246586b8b18d88e8628218b180937498c4b43d40124c0f3e12652d6e2008186320b885a4103310f90b7d)
(br 87
(k 8 13 0x7993cc2b38ab81f887ec7ebd96522087c7e203d426989c40c7ec1d3f1571fd47fe0b0fc55f2ef4658713681abde9551a00282d2310bdb03ece00362168215cc58c1628216d20bdec475af296bd32f42c51c323b1a0836202050ce822d310b0ea2daf588071a534e0c662aecb15203cfcc4747c0532c689b2d46ac43ff0447ec7c110ffc13a717bb5e5948066b0e2920a011046320b885a4103310b7d)
(br 81
(k 6 9 0x866b0243242219ac3c820c82494108e8310b2aa0a382913318525a234a4746c1b2a452e20087826ca31e9)
(br 75
(k 7 13 0x31044046a251d09504350445c4a4302652d726168754a238646265210b43c2d2520ad86a088b82263430be1204a99041ed61684c940f8987326908e9051c85214841e2520adb7f88d1d318b48292022161f130a58c18de8a4b45393e717d0b05a637a6dc68e8d80eb883c2f9e079c42f5269328056b1a948c64131e9)
(k 7 11 0x5eb4cfa3ea9c7c8d3e87dbfca70741d15deab8c7a616be8aed30bb01ab8e98c18ab95506f42b8e8b469418d7f74901eae0e8b5f4151a8c7a4131f464c2090091f3e8e9051c159283c82b66995cfa92dee15c0c1e00ad2310b2aa0819149c441169885be8c25d0197cee131f6ff3fb))))))))))
(br 216
(br 60
(br 152
(k 7 12 0xd4261abd8b20c4d57e6c3f0095800b88315749590f5ec19c7e4f7631c10ba3f3b11c7e4e2514c04ac67085de7a11cec23837049d4c7c74c11b402571a07cd2013f0dc695714c7d9c6907fea7574b15e049644011a59c692513c2569571af1615804fc00a7d8f71600b4b3c08b2031d66c25338ca59021f00867cf549da98093b3555)
(br 142
(k 6 10 0x5204f221880515455c0a49c621a644054e006448aaea30222d68525ea34524e5e8a4042a4941fd646d95143a293b53)
(br 122
(k 8 11 0x49093c27690a8c4760541fb29d87e628aae2aa34019119c853397f8a27e52459728d0fc01695500436523151a70c476af020846c025185c4e1480c082133a2954522a8ab5229990c201672ff1777a2aaf7146f124d480187ddd924a4fced4c1fd7dc7a6b9042ca084fcc47c21248242b1875cfe1f90b2aa8dee2b0613904f5b35fe4309c8250a04b397f821731fc430acd3f2935)
(br 177
(br 92
(k 6 13 0x781f91ca41ea38107e561f86b49389e068dca71caa95e048a360d35aaa5705069ad29aa914ae0203ac407570ca5f60b8af155a3e0692514541f4088a96ad97)
(k 8 13 0x15d145694f7402351d806261a8ec53568d7748d541aaa8b237291a6b92900776aa26056b445351e95d7862128e404553b0ae8a1daa898ad57aa91a780f960cd8a63507438e3471742561368fd7c34ad1a8a635d718865355515435ad1ec76a6522f8a61c4c29ab46aaa15c386a090f4dca48c7ccb1144bcbbd1969622a98a225cc854a67b7222c2a7a0fcec2aa63e5d893c624ac87e2511b8cac24ac893c68a0c43147c11f571d))
(br 117
(k 7 12 0x3706b9669094dc7ca4a714c6b321ad7865351f552f4cbb914c7cae3a0d873128249e5e443b12812860edba1dd7aa84a43288e4a4149d894863e148e80c83e0546446c218f8740de04d2a3224f0a128ae21aaa881f2bc89b2511b948992f902732e196b4968151551b4f)
(k 8 14 0x2b497962e41f3635e0fd4c991f91cd47ca4258d74c18d7dc9324f571aea6189a8fa294e971d83ea033f90d6bc2397cca6a3eaa4983729228d814020295a8127979107eae8125d2c1390c2449148289a4a7a65a4465abcf6f46c9e871014bb92448aaea20087115a18044e7a0a4244a3f3b530093d29a187a4a12c06d252ef41b29cb228bd148d9e8451b13a9818ac8daba88531edc9143d0a54c7c2b06c126d59573b851d))))))
(br 24
(br 100
(k 7 12 0x2e44c014134e7d679100a3fad1e94c47350f40091cacd40d43a9b39b6b12b46b966904c02092ff2b47a6e463e0f41ca59327a0fced4ec6e43a9e83f3b531f1d00997f896c4174b9b859721f536305fe251b8fc3f53016b47f91f8bfcd47c17f87f6e1635a70051f8583ee043f5305fe3f1f357d2d)
(br 140
(k 5 8 0x1386d8c06ee6b4a60d9f47653572dbd114ae18c9c451b0aa981b13856bc19b9ad91)
(br 160
(k 7 9 0x1055c210ad044fad0e8f91407f72be5a15cb606f431a18c672098ae3a6316a89da318c8283e06e14423a2d3f31c471d805fcb9004323ee0086dc400be81b389a5f17c7dc7d0331c4ec1813f410b)
(k 8 15 0x5b7a29c883f0e2455c168783b4147a724460938ed045afa161066c712b08e3db154c3e47f62788fecf61e82aa60edc42bb6c52bb91d1f5141f20828b8b1414c4a76e27f24f1b91d0828e31904669c230e2463e4116be8583fb0650e1f34eaa03d448206c270f00a884a830206c6301c520822b3e28aa9867510089c0b5b23620c1a741168742c0e9e8f828e587cae3a2d31de8b1a70f95e441688c8302ad1edc8422a849221d7118c3a05a08c8282dbd15d5b2216858211d3d1541ca39c467190b4101026a3a0858b4066c45a16571d3b69))))
(br 48
(br 100
(k 8 12 0x25e440f50f46b735e1e9726a3e2bcac0d04a53c15c898f881b12282c2502896121b9791670b1469f858bb0b14c17721f3b12c0b2590cb82e43428a6ce3a90a678d250843646b0829e8e83b288943e1286cdc2ca6c60ce5fe3f3641b51a781014012dc6d440086d440a2dc6cb724909f988bb3f3b0b0420a010144a3f0940a189fdb9246eb407c167e76a61823e2649352d)
(br 140
(k 5 7 0x4ebaf8c4b74c450554c0f8ad6856155791)
(br 160
(k 7 11 0x4159104ac3e20c0ab8e83a6356a280d99c4d46909f8e8495102842428d9240f5f3f2d0c33b01829458c0c9df1c1b2388e76017f01e8e5d0e40436ce1cc5f3861cd471ee9ee3b84c925f2d17c8e1b28ce551878040c47008fbafc80f008187dcc13f5813f410b)
(k 8 14 0x288a60f679122c2a531d244510b2d3181fd250eaf220e8b6341f55d8f8250d8ec7451982497f33938420dd0928ae7682630ecb42c07a3e6978d0f6e47416e9a283ea707882a7220b4c6338427e24bfa093882511b08292208c8284d0ca0832c6249688e191d3b0bb1a905a1e0743e9167319287e0e9e9088d0f8e8ae4b15e06446736974323f0b410038d058e84a03910f81219c2c65041415e454443c6a44251f8e2b924b385a08084d0ca08b4b15c8163e571d3b69))))
(br 78
(k 8 15 0x5a5540ab44d9380476163d035d35518c49385f424e9b4a0859a61f05c88ae0b03b2b5701559055ef3cd27a1d80282167f21f88f9e05b4ed8473fb3d87ab20955276410b7d1db100dcd834b6f438d2456ae3a0b6f5b67d568d514339c8191d00486262d051fc00b8b3a083a41169f859885a114b6f522ca079a1c0fb910f46a3e1a8dc359906b96691b8fa44370d5c3320dc6c123e0dc8c28a29e4612c1762cb0561e6cb07d9e83b07e164362239ebe81b8d00b1a7b4e3a2ec00824343259232ec4ebc0d0257c561ec7ecfa263e2587ea6588f5f44ba71d07ec1f722ce0580151536329)
(br 54
(k 8 14 0x7caa168fb324d1b8582a99268de4407e062b53c682c7453a8856471438c893f43ea09e46ed0e0743c6320b8858826316a491a5507ca7220743cd31934d242ec6a405cc80f906b38fa448d28851271dc283d8d0f95d9c74c60e95401910924e010b41690c7a60e8f83a63bd2142d050be5a7e338fd042cc406d8ef4450ac8b295e4b8f80f90dcc91807ce58fdf406849960a3f8d32c0d824f636147411cc8fd221d0020934b2c7e1f21f9fd8fb38a222bfc9a58c2edf40902e9bfc8b5108fec93a617c843b18c287a97613b73f2d29)
(br 152
(k 6 9 0x2a401695729cdb698fe41fa4d3b4c6825b4e9aa87e0f524867190516257d33b0336e0f9248080a29edc924e1269da623975f4eea41c43e59cb73f310b)
(br 142
(k 5 8 0x5694c01914937a910eab8533b62aa4520e45a4d05310b)
(k 8 14 0x26487148f8ae2049e5e44158f89e1349174da133fb052059fccc93c310087d29131f0f907ca73ea48ae0f018aefa1f2028322a7f722ce0377d3d1a9480504ab46a52551a42e6415c3954a73e8c42c7d0d72cd20fd9b948f8fa56d79634e57910af2257949553c8c25af72c1fd83e69cb1539ec681fb538a4f47c26b2c148b2c6a4944d469f819251f4ee14028c4fec1f816c4968d0f9670b0a23b12c2862512111c32711887c8636e128ec250940a6d03671443f0282cc485255c7407e637a9129ca6b4a61f4a4d42ec561ea31bd0eab80a34aa47d293b014b73f310b2d))))))))
(br 228
(br 48
(br 152
(k 8 12 0xa63e8d0a63e09c7eb6445316cf4588ec681e47388f80d158f9fc3d01e3e63e4a00c322b3d0568e0f1f5b910dc5624bf8943fb24ae56c871269cec2ea416d655c8135081351d8d0d47c61b98e4049c9d809a9124bf0a2f9c80d6c392f9bc40626a345a1d43d485a1f2be184f027e16622b81a3e0c8325084ad8264d0568e092ecd81e324e04f35267f010125d9b26864ec4d098ba093b26c9ab60c9353611e6edc011f73f310b9d)
(br 142
(k 7 11 0xf80dc8b2aa4a90e986a90e9f98893915157037229d0b4a252a70c4a2af022751413d4c8d680089e453b8a1143a51c8a749ea44e8d83722ca2e4651f6b06c3f3ba92894a98a2a902724866a4ee741d5ad524a3f08944a410e146ca21d80cb71b3f310b)
(br 122
(k 7 14 0x3bd8526315f03c6256328b61e4918f1ab829b5b2aa463a604262ae5356ce80fb90f807a9a98c68e8a234995ac24879969c05692ae3287db5946040945a74228d8259552a634d6c8831578a2310fb810d6111f0924e1b0fb5309c05084fcc6b4a413826a4091db48222109f8c2704c2849213f0994892119d0fc5b048360f1109f8062069c6d46143f11310b)
(br 112
(k 7 11 0x16533207cae1752028524a10c240a0589bb24b527a0931ad26a058147e0fa34d4c425012861cad896a42d896a45400e343ed26a0367e1600e340f5768f9a98c285729dc87c1cc5b645715c2409b153c5364d90512916d93907d4ca41c4d47c9105abb4b5802dc41f638a0f82ea405d88a63e5208e3e6a0b3111)
(br 172
(k 8 13 0x34c3d1954c53576995962651f0bb1bb90264bb92b14c7ca40244da40ddc87ca42c5715a4a3e128255a4bdd06e4e748d804124b530a2ae811441fd93d1146e03d14254c51088e21353b1c50735e25b64a7720941f726e04ee6c44b0bfa1eaa6af364a7a6364a7a61f68a01ea326ea704ee42c1b6c82c6e051f29042ab0b2580f048040aaf021bd6b482287dc082b228f9ab8068b91c9c1f035146c4509536591)
(k 7 10 0x4ea28b9af0f94825993480a2f93496a43d03d514aea3220a4942924e45446216275143f805142a50c02a63f222581f1b00a99482185e7443291b0081f4301988580052e75143100948032203fa94300a981f147351f0033a310b2b11))))))
(br 36
(br 152
(k 7 12 0x7ab111cace39e1ed48c45315e7f65795d8ce80ad5cc61c310c406ae5b7a548c4311d2a43531878d24c6eb10062b57e6a4c6e25a78960f11adcca6158647dc25e69fc0c0ca5a7c58f884f1d5721ee3e20ec03c322b5b1f34f1f1a7a90dc1b12d6c4b3b4f9d55)
(br 142
(k 6 8 0x62006ae637a0c604a63a298a7a618dea744eb2aa40d9f98aba280c4b43ee04b91ff8131f9386c3ed4ca40fea74c1f87f53a6379d07fa606ec4dca42196e142301a8836033f310b)
(br 122
(k 8 14 0x754c07a282f3c29e988129e9a2b28a700f4d54adbd05b48533640a1f7a603ed5f034e6985948251754c9c0a1b0741e124f80c0a1b21a88ca69350a8430f0d97a451442c0cc6149d02ca65206c030210c6c76010b0f3281662221840a3f1a9392609b084803d3274a9d34514ca59415a48430b1d1a6d68a1e5687e166242469522d8fcc57aae0a5ac07aa9d8c4329d8c55e0431ad4f)
(br 172
(k 8 13 0x1639e690acca01c3e4652b570acd929ac73c298d43e456cba68a01c8c4506c120e1f203c8a577207a8532716cba24b4994d4ac07e786a4b690d5948f4c35077163e213d26462495b4827c98c8ac3b0d8992606c66ec5646cb4eaa10902762aa985355046aa7e39e01412461d69bd071091be98370fb1d839048df4ec5a42c0d824ba1f217f91805259c72c1b55154ac477a07a872252b0bfa8a25e5896d9af27ce203b10f932d625523d315496024369e0dcf87c874050dd548c1b5d836be13c6c3e446277207c88c371317621bac5d39621bac44c3723d30b29)
(br 182
(k 7 10 0xc43ed720b0621eeaf9d0c453960d6347b14ce82ec49d0377252550e252930080f54301988589829116757a0b3b07e430b3112ca618858081c4ed16751a55352b0a652bd0149d1b1aaa8219b9486f3a310b23)
(k 8 14 0x14a8852b73216c2521d49e8d20d9e80500d0c365202b4c6af41b0b512353a6a234d4510b311d274aa29118d269a74ec9d4534cd29d0b1a61e6870f6bca4349524b3b03aa83daf29094a216473218863961a8c43d1aba8963d512987a311ad8dc828b88a377621f98858a6af22d5e6a310955e3518d8ce8d20b0c72c12944a4f6347484550a98d3d1d0aa727f2a4728625154ad295b234f))))))
(br 152
(k 8 15 0x18a04a66595eb112f2e7415a787e8131570ae5f60ac939a04a79c73c15ab84a5b3da9204a71613d02ae637254916a6239e8c47c741c41e317b0d48f778c66d7c7107958f982009b4ae361c03f5a4a1c8dc0f1bd6ad9621f36502ae04a9b5e7827239289ab15c83d47678473dd909c7372a3a98fb5c58239ebf81fad032367a4a2792c078fd683223bf88e190d08e72567ab753221a81e5f63716c769e03c138e5592c1f9a048664d5e1ae04dcad4fcf02704b5c094c06e049ed696214a64f5b1608e0f0c8acae9e0477a9e96ad5b0ad1ff0f72b47c9c533ba955)
(br 142
(k 7 12 0xf82acfcc41098a883f31a945014a3221f944755c990882501c6e45ac00644524ea214988312d58d383728c88a28a0c544755e04651485265129b40cc8af48a29512705c656b1b144041467fa94514e99da983145ad)
(br 182
(k 8 16 0x2139b35ae5f6328fc8ee640f32a783ba342b340e4fc501c0daa81e3e9f520f9880a22af4521c5ac520f91244746c29011883a2d588071b11c1f26ab4f02528131f0fc81ea4c5074c8b5a28176b1f28c38c8b5c0c58431f37038d8638faf4c5a98b07c1cec0e8f81c8a2a038a31602a622801132912646aa13d548b2296328c45319462532b9d0c29324cad941315988712b871f4682b0ce683207390867f2b475535)
(br 172
(br 92
(k 8 14 0x8b3480a094f550147c3ba284c2549958098b7107cdc0907570ac1a1545b321c5257607d904e01251453e24c28946e2c2b370fb056370241c7d43f2388dd255e0405288dc1b1b8851b510e2366b93804962eb4853986d16cdf3e6423d78b66ea235d450a3935c962c1be789a512941e2738a108962f64f43934b64117742472258b0321e0c9288cdd2c5d00893450901b00a881a00b8a4c271409cf02594ffc0c8b9742909371aecf090700997f9346e2e5d28ce6038e4213995eba39390a65205ae4a1ae8aca4b7709ae207e91b1c467b89292c04034e28a07dd1c40e3a03d4d70d454b098b53)
(br 98
(k 8 13 0x1a765321086e2c094f03fb1669032462b65570ac2bbd084121b024761b1fd5581b0f91587ab805048129f7632811cfdd938685136939581a2787cc9d3c080d92816640509c962c8b34a8d681203d472324e1b06c4c712787ca58071966430864ac1f132ff271964c3d92e2c2d74b28d89612a60f9960f13ff03c6bc0e248243269b8e780601908068607ca28642db695b28561907dc0d9f3ff1845619334c207a6076935)
(k 8 13 0x298c20fe776ae2dc115c26b2298f5ec11d4c7ada5616de8d93d08edaa63e3a5794caf0f9168d916916a61a0711c1e652bb906abe1af19de4b0d4a64be31314c6a23c586aca1f21e94c65352bd301fc61c564745f2c8981b02bf81d261f22d91c020a6760f596d2b570155a3d08f1601ce3aeda0db2a986d06f3ca6d965351f452c4b116a9e048b2bd446f5a458461f37288051fd93d1d2478b288241f3753004361d0dc37b9134b29)))
(br 187
(k 7 12 0xd5729d135324f570626a3e8a0f948a6511a47f2af194f63e6aaa1143445710ad0f5452bc9c8825048aea32212944a4531a5440fb283ed26aaa4600f3aa62987ce64029b24b3210c240a2db6496a4f43f3108e7a29abc1b364a603168a22c62af4565de902532595e7b720ae2c62aea23a18893518109d1fd49da98311f0feca6955352d)
(k 7 12 0x81990fd0e50c4a2b81e293d1552d5ab61d83f310fd321d3b574096806f2346311b51064124a122a2311b04a18219aaa87b22295b097522d81b5b06c126d4312d49e8c4159e836a611cf6bc812594c613db914c1b2d9ede9261390cac62aea23a037309381436315181298fe01b48627f45352d85))))))))
(br 240
(br 48
(br 94
(br 160
(k 7 12 0x1f3880c562208e865b852559c0a109f8447430df4147e1106e543b9080d458c3b07b6467218147fba007ba0dc0d3a881e00c3d4934e00525f714b44736586de2b706c024d9341fd035b37586ce3fd341)
(br 80
(k 7 9 0xa259907c9991672a5322dc64759b392a52a9ac63088a49a9114932a5a26d8c3b1d404ac1b00898a9171243cb4442d099342b31d766c159299c6413268472b3188e275d9b28dae012c47a76332a1749c4d0ce6a549b0c832cee211e6c01137f9941)
(br 100
(k 7 11 0x21c0e588fab937190659c1f589961f750b2bbb17d0221eab78d1d03d00cc944841024b73620da583e6ed607a8430f51b02804444c06c4f32fa128ba1b377516e0a278d172b7b11b87ce4b14989c02a2c609c3d47f61d07f765f9b07c270087a8987d37492d)
(k 8 13 0x7a82cc844a24213818d611318b49114422fa92b71b1d8d32b9f5c441ed0b482be15cfae27f60ec36e2ed2fdb83a0f88842a31f4ed04c63ea44b43d47d6982d3b20aba48412713622128ed051c20cd84c2463208c863208c82241473fb066dc9b098411d8951c74337215c74270db18125a3fc88421386dfd0526c6a4012883e0dd46459c2d89532429707caea14c9d8e80ee67352c048ec4a03b18b1ba04c0c89b86e3ed60797c925a1b5fc7e1f828fe76239b49455e987e76051fc06641cec774ab990b4d38b816b4169))))
(br 92
(br 154
(k 7 13 0x144e8992cc80a25a917252a22b8dc1f8b0378b622ec098154425390f5af0941f721b8f94b58060f8dd990e21ea295c51f100a259928b489ee8b04e010d9c836972500c16640dea93c5c9ba371654b92e43d44a425094190f9506c4a1f1248a1f333ace339ac47128fee5108640f2b5ba941)
(k 7 12 0x525a16c68d36201e362212845ac7c1b06cbd4279bd188a670f3480e2a07886c5127a647c4d20486d95ac33946b7526b41570a4011120867270d80544b1034b4d3376b144d60a43ecb4008189437634e06d94008e2121b82a4a1e64090786c00a492c581e01038926ea24157810c306e64a6bc6b3705ba9411028b4cb4b5ab81b008881b296b454b))
(br 100
(k 8 15 0x11ac62d1ac11130e89db1632dda612546353a5a65ac48d2da7810b9659d88811cb132c41d4eec6e401d8837971a3a2397c57ba93abe1a0fc7199398e6edc657b8c0d71752de34746f50cd2190e0843735e0864c021b11131f2dda6af07e4cd9734c69363081825c106edc4c7cb4d42e8040bc997402226b2b003eb337677637219cd634752caf0f8ea1284b32358d1d0942609572352e65634740e84e652a3ece04ee4131f6b3d)
(k 8 14 0x7a1e1107a3567070da56826316c687a6900fbb71964410a95ab86710dd96449e3054acf47c438f0423a484d64411f95ab98820dd95869351eac86a3d3fbb10f6361e818ae4ba58427b5202904a9629e8822b8b40cd5a45706c07aab819a98c68a93f0484119c823f31c1570b14738b4874e080c3d5da13704f68e626a2340c07c6ed1f04473fb3d1f1d07c266b3643f99548faa2c6076be3e228aa59427a64ee741f699f4c4b4358f8aa405165da7e623a03f2d0ecc8cad65157812752c1cce83e2d61318aa9571d3d45))))
(br 36
(br 94
(k 8 12 0x128fcec7101808529d00cfe4d3274fe4844c38d88a4559d13f3a7f246008c438a1cbf3a7d1327493038dca43e97d0c0662462200504e3cc88b0fb1fac0b486e072c5c4061b919a6b913296b0cb8d290228b3a26552fa4c8fb527fe0e342990867175b93b2a4226b7d8bb1188e854946c4a4950147f4a620ef4cfaa9022b12b9dce800918eec4a423145f4c5c4b10a2fa62290363274694e86e52149aca3031fe359471c4925674d329284c50c539f4be3ea49883bd329032d)
(br 154
(k 7 13 0x94a42bc84a44c473246846529e0eb965d84c9b0988dd74c25ba84ee4a5ac58cc95eb121275977a2a53db235825049487c665535eb109ece2b7200e654a0140325990244b5235218d1d13a8d08f5e4fb91d41)
(br 134
(k 7 14 0x1a69d1c53a7f24613a725f4b836a2469e4e8889e03c7732008253da5ac4a83e3537a2380c5f1303d47f633a61740256118b6329f3a82aa15a28264f0042622024021b0f9004adaca465de88b3a0fec3b29004aec6e4b18d1d)
(br 164
(k 7 11 0x2ed65242310bd8ea2e9b55f3a57622db91ac5a0f89327d0e9d862437233dac032dd303b2b110431660d78ecea28034e9a4745b1a19e816b20a3411cf9c41ee45b91f105a3e211876cf24e05ac4dcf80cb5969c0c80dac67b58986b65230cb3e032d2559a4724cfed283a611826231113ee1d3419d55)
(br 214
(k 8 11 0x2aa088a551117a23420067dc200888aa69949da5e640898c312d2918ef5444507c554b1579542dd3290270095aa8def5ac0e813110e9aca72c1aebca57ab9144631a5a1955e4608ced4211a8a780223098884f499da844f512d01e1913d247c49724cb4a40924c6d95ad569c20803d440cc4b6f44e9966432a7a886e4ecca0843924fc5a41fd5583c7c423656b5513e6713cfe64656b4557)
(k 7 13 0x172bd0864f3713f2c5a520e8b63408d453c0da78880f1c824ca9ed61a40c6b4f2d550d618a082f824fc4d20782674079057cc66c0f349da5f07988196de8234f009516932b58d24ea7a0aa827ca98e3f990a942625a0fcc58c656b4557))))))
(br 154
(br 152
(k 7 9 0x3046d0e56cac0a958560791f06bef4238124213f7e08f8efbb11dec15490728e1cb695dc85615c6c3847a900449018646c94ce158dc21728321a2383dfc729c95d4ad82d9cafc92a734f71b89a1f8b6b91)
(br 172
(k 7 12 0x22d7a4cdc8e8034f87c86d572b22c7d14af2bd63a60ee5497720d82404ddb8b8c7ca49f3981c8783c4378a1bd281235dcc9a379f2a0d85245091b6c41484dd813ae2ba4872055b990dc0491c34324daf1155d44090db2a9f288d8736d2103ec3e4a4f9446d25dd8b91)
(k 8 15 0x24452360bf22322894ad812d484b3249a8c895216cde64a2520144a02895cc9b52028da4b323a4207ca4bd1c75e524ca28019522a1c7cac57ac42a09f820dafbd22c2a3e22ab80a251c856e6641f1cc73732a3a1cc47df1ca7b1c5b028da4a128082b3f9c40e2d9be086e1509e7c0a388649435ffc3713cbf4070153e947107c3494031c46e07c1004da46368dc35cd3e4237181a3f733211c578e4f1b91a455cb8a881ff4be7b141b0087d3c5f9a5959167)))
(br 164
(br 98
(k 8 14 0xaf03c52a3e0cb324613212558e0db980923bb2d925ac65669a4b473728561993639fc19cd4aa08361ac43261211904424e06dac2b216504d1c0f6e32842478adac9c8e0ca3c5d1395e38ce1947c22263296b08690096844194103c5324b84605bad79a0ecd25a410888e65219309c8f2a1183cf842158bc55e158fb387f008844c012b112042bd30b20f1cf2edae11991f6b710ab3db5844ac264109cb42c919045a608b6270f51f7ff0b4628cbba1ee971f4f903)
(k 8 11 0x3bc8736be20bd85b1faf89ce256208b63411d7846b11106f5b93ee5838be80c3e44762d60681a2206b58dea1c9df335e238e4444c463e0d824cde92341f13612d2907c5b990032b9907ef860ae298e07991f670013b10dc9de7b1f071cf3b1c6744cb14ec1e2211f2b1115d725c95c3e4389d958711083c664710d83c73c7dac5738c064c9de980f1cf09c138a24d96647c21b92d45))
(br 134
(k 8 11 0x4b91497a94a972452aa444548954444c2bc8897254ee65224ca5c01514f06445548c4f4b8578507eae9e76228896208af53a8a0ed3d5ea448a2a5c573b951d1c40f92bb4d141b0e8361f2521b8090f078916368a115c46eaf220d824194f909c36260486c3e41386d02e6390641a1b75915501f2aa1bc880fbb1db96b15cb1b907f2549ffabc885b4f1d475d308c1f24d8254f1975bda903601671f8bd4f5b9913c27696b5541)
(br 214
(br 74
(k 6 10 0x338fc23550ecc83a1ba4cfcce1a64eaa1d99411891601c412b1f50fc882711ba4c882113ecee2d148b08205bb004369332aad60fc023791244234f07f376496b550ac2d934551)
(k 8 15 0x671882b55411555e371888b142c4ac27b91d5e82b3f909c037aaa028459101111c46e148286e5c451a7622d2922d54ee6408b4d142d2c62c22521bde85a110565b16039bc88930f91588aea0520a010dcc8446907bc581c0cde9bc88c21395a4ee555acaf46af463578625a52578442b0aee5ac5aaa004121b292a8368a00c1e4e050de3825270d810a2b880c58de454400c5722292d0a6c596074445b7208a44c628806625b1a0dc440b8288e0f0113e5c3283d3cee644586a4c6e08c6c470780a7a886d2734c228bcd19434011946c129e177224e093701e094f936b55a7))
(k 8 12 0xfcc88a4b56214e58151d13cc66e0e96dc8c613d44b6344f0089e76975283697a907412c584645ac87311f13c4f990d29791004231b4f510020614419a91b144053c44c74c80a1b159161a0c814126e4cc9c880c3906414651b0462507e3a14253dad5407cdce21ac824e16d3c54ac01b583c88234f2554a558361e9e0286e65ac691acb69e82aa2883e916707f3203d3e54611528956650035f3f0f312d00feaae94fcc4a2c622c953b4f528120555ccb5a283f99188a527caaa5324ab389eb6820fc2f320bd48a8398b05b8b2a996b1d57)))))))
(br 252
(br 48
(br 100
(br 184
(k 7 11 0x6e8ca9e353942e27d90d44b16239959a173349e64a617c947e2783f16017942e2799298989e6ecca2ca722ce398d41b12c581f65d907d4c01a47531f3509c024a56d6128fc3105124311f352d)
(br 232
(k 7 9 0x2c4b1109e53673d03a63374b42cc42d07c5a16458e4567a0d8ad2c16be82c13b91c5c604898fa9b59722b0a6672c4a643720199cb95b90c68e8220d14c5385234a6423a61b64731c888b96711c8422a6263e25e340f11f2d35)
(br 220
(k 7 11 0xfb81044116b0b00ace6cb59e82d3b02c0d8044ee4078848dc7dad4c1132c4c29dc8fe6732c86347401068b921004ce2153088980f17d3a8e4b78d10d4c711391c84747c0788ac7c7f8d2d35)
(k 8 14 0x45823f28e42e3f2a65c874561b8595e028596c0812394f0128e7ace617027347e41fdd5303e6a4b35c392f507f754f663d40684c7d2201f72566e8fb58a60b1a96816c61e86a3e02c530f98fb598c23b20cd1f6b31a98fc86b861698c1b1d88c0c7a85a07d9c222d35074dd409683f8d8ff758c2cc6544b2983e3a63168960d85cb88191094a6211312e0a251d3d07c1f130423eb90425f6978d1d25cb4d44b028dd81298082d812594cec1089972cb1d19c710684c447c668f969a8171284a3a426e85f598b673d8f599))))
(br 160
(k 8 12 0x3844826316c6828a7968a2c628d6a283dd88b4d432d044203358d021c12c87abb47346a38f87e20d08824f95104038d810ba472b01eb1a06c135571d006261f00f95670e51b0a05043867e3a518fc02670fd0a6728e186795812147e51c52d0a1c33f037861dc080a609feeca9458c40b7655420982d1b07cea1f14441fd638fc2da328c67c70b4ff0c3f8da8f54009f9360f00b3c0946c731c7f86dd31c61b3b98e4c33f1f30a327009f8ba0900b3c0d08e63fad410b)
(br 140
(k 6 9 0xa2630a286812b5703e76950561f3f507f15aca2a618c562dd34e87eb418c8aa6a21146c19018286303159149c1915ad91)
(br 80
(k 7 13 0x12d0a646a0583e561c84e0f2502e0fad1591671321635111683e0c8140f244656c15a98e6d751b95032a40cc93619a1270b4104a350a60235098881605c546a560081e171506c1e013d91673187f0141990e46a05888048e4f59e441ec887a8a004442c4c19c042d068405c347c00a0858ce1545ad2fb0361602c042aa603e44567a35c5)
(k 8 12 0x35c562d53288d42b87a562d0fa29721f1d12c413d919515c968103f221d209e8d66404c7d140105c532767027d91f4191ad04c5a28958a6288a23ff2ba98f516e41ff95d4c7a0f42aa63a3e0040da2a8a98570fae4a2ce7b2200cf43d1a844acc62d8d0d4a61f0b23fb159455d141e84e09351d8d074c62d01d6d536b088c62d510b07cd020360307ccb39e822a609c3601535191b1c5)))))
(br 184
(k 8 14 0x478b01594328f8539d672b0536be31c48e14dad9463729d14c2a1b54c673889cd42b16311f13364a6c68a03c2e2a1149e361199c144e3759c5594d91b94c451188a37675107d073c0107c8c0049c940113a880e1f11d3c559c5b0132b1f27418b9112e35802cee208d4451010f084536b264a6824f9e09c8c0db88a253276b10a0fa993a0c583605138365b2313c4e05374d59c1b2d8361f20289c7b1b1313e4e56d6caaa1328b1f3503fdd990d62ca6ce1a86abe1ab980a0b92c58561f1a8dd4dac0506cb631372329)
(br 220
(br 194
(k 7 15 0x1d90c420eb1cfece5e87caad61db1811ca48a556b090a8aa0491c7cd4554898d44550f9f83e0fae5142dbd146443d9a80556becffc2707c4551210f48a1c48a871f169ab38239499a8a6a2207c741f58948569324c1fe23958fb92636869c75d14011382555ae2c0450ca32202572d6526e03f00958f82b221d6731876351115c3e556b07)
(br 164
(k 7 12 0x92c40789cd794872aa2f8d63889c842231450221f8b03e735e5207ca20789cd7aa89871238f9ac08aa81857452bca4752f8471139553b04e8a11c7ca47525d7ca2aa8d212b15e525781d548c3b078812aa6f86c610f113824e9cd292d)
(k 8 13 0x7316991969727aaa880703d3c044f1b1d8c4440fcc70c858b4c85a91146ce85278e8a9822b4689f2227aa86115c58c6628aa2ae19c042797114ae088b554ec9f27c2add812210da4c2c585202dc95cabb22a88b59868b0898c08a24b94402805448474912a9183623110a239b922826752f8e4a427556b4b16c1b2bae5445b0b722a216e44530a4663801278287601279c8b609850765fa1f752cfcc91a004ac01711bc8a8b383e1455d14d9296b3d)))
(br 212
(br 230
(k 7 12 0x13c1f9154ec3b28a78a241c74b374f60d8051ea4f912f4190b89c1322292304b0a06e744f728f9b380a2ba889484740f8ea09e81d8885f61395908b5142307d9c0538888b4a4d412b5c02ce008885a6a08d54570f98e8aa292d3b1c41d254181)
(k 8 16 0x53259040ba992c545b20841e50b8e59cf46a0e92e4f5513d2f8e0563703eec880f8fe46e07dd0fcc89185f1212788504af881f742dc28fc8e83a827a01ced4c970b514d73c589d802054b89e76254b405114b87dc082d4a81ced4c004444c3a9606c02170496c8c278f9b39e808898b4475e0735290ecae4b857450b554ee040b52a8a553b5305a7fe4b8f8562d0ec42971f453565))
(br 208
(k 7 12 0x6b55650c606d44765a27c88956b556506707968a2c68a62ae0dc00c888e78aaca3592a2252312e4411b8625b1a0ddac038788aad3835cae799462af0219c544a848dc76112918c6b9247cc098d8247e5ac22044de4404b58ed559448a280191551155c65138247c1f01d5d645709c7d34159d01c526f9ea60c2a6ce410d627bb3ca86791510cf221d150cf221f53cf3d)
(br 232
(k 8 14 0x16844a64b19cf4169d83a824b07682a62989e462794d9c9d48a09ec581d9f5144b558106d04b7c8966d04f5b75143937425554c73088f40d804126d4503ce23884aaa9e782d95458442703c48e7fe0953364a67a4a94c091389a594b58a34f245ba4f3d0f435eca2a989ea30741c59e2e44f419c226b458b53cf510568d09cce2e54dac221396a2c58560f81f8b29b58445a8a1c6bd573c58b2c26230467372d63ab0442220721e35e33846546194c1e272098b0218b13471f3ad9a0489cbfc090f12d293530d02084ac08e7a2821088b47ca4418d3531)
(k 8 15 0x339460f14814128feb741e02221481eaad62a85a52760762d04169498876416c82d0e98a782d2a874ec8302ae6ea348a1ac228b160623e8a4b905573c6b468dd67118f8621fe1863ba8d2d293503f39e278521d86dbaaad62aa0c5a586f8f9a78d6416c8761f4f8b09c3e4f0391b00c89163ece0fb5872511d002ce1380475073cf4350dd0fcb5a28d6aaca1afbad68119c1fd6b06dfc6b170c68a1f1ac82aa20c8808ffe78169d946143d8747fd02ce00825622add887ae2e51452bd2aa48092e8fb8fcb581f1d488d63b55418b53)))))))
(br 200
(br 154
(k 6 12 0x6e93ebca41b948f8291b0071f321270340e2b5b910191b048128e388e5b4c2309b4ae14091298207278af742b1ff0962d2e258f9908e8e6211d8420c8d9283a06c888d0f2b5b41)
(br 134
(k 6 8 0x2bc9e1104f11552308a232200ff276924d2a760641eb69eaa825c821acce9c4fe8a3f89ea0ff4f571d)
(br 194
(k 7 10 0x18f9548a251154407eb5461f90e63f2fe824e1698ca50fc8260f9583f2ab26228601e447f038e80f9e287e45cc50fca1889045413dd9c7c458867474456307c8b4522d544449aaa088a27d87e576111f03f211610842326aa572d3b)
(k 8 12 0x7013958e96dc85b1a13e445a03819078da7889460ac9da40c83d6d3d05541305c9e360509ea2b27410749f2e37a8570e623e31914054f009a881e7e5a02b1a280f01b393c051f9448474c40b8e83a9e2a13d54672d8f80f98b396c75055c1f13854278d8320f8681c564427a2954450ac882a374c44e423e2613d54151f231868ac600f9959396c7e440664c5b10a4c1f2b8b275541ad))))
(br 220
(br 164
(k 7 12 0xfa9abc8a1c9c412aa6e88b32189c48e3e2281390af94c3db09caab58298851d5444ac5f158af024026711c854c7ca45310843322b812a6d61888a28139c485d4215f1ac22031ac3c4e4a6aa262bca42f94c2407e96c43324e39552308462090424e095527c423f184e41269292d)
(br 194
(k 7 10 0x59c01c7ecf3222b18493f04969d8038f8177f1b81e447f3881c759c541fc883e4515218ec072a808880b97252bd273711c3e0aee4ae8a16916f4010ac0e4eaada074131f03c883f7a12cb195b91c40d951f2901cd70d09d2638a4c1baeee8a0ef261e4b55096b)
(br 154
(k 7 11 0x246e142948cfc582a06e7c1b009c8060a00774477b078ac88850906c149f450e49f428481645ac42848960dc59c8968b050b70a2a3a002ce42ad85e442d9b9491cc81ff45c88ae2900977024643c8b258dc8b58520d8242e01912395)
(k 8 12 0x2ac2b0c054b8ee642d150aa8e1553c3c62220fcc4390ec370b160288a773207c030703d5409456b9509f2203d14b451b393d0a3a2aae2149c0a3b0b4c409028ab2a1d80a431602644ddac2aaf4ec8b0118888d6c30049d90a42aad71602105556b00f4f553b990631a2383d54469c3b00b3206c3ff0a058b1140f55956b5781122461fc9e2a3a22954444513c051cc58dd2a523aaa802a2a2c22377d04445957515d7c0f139916b4b))))
(br 208
(k 8 13 0x12216c687c34a78cad6aa2445a25515acc6ca12a3f2ad44b402a8b1a29881d516957122aa2d0b4ec14968dc65556b0039e65111885a16c68376b08aad38c62d0e8ec24d2a8acad631578100aaa372451a04ecacf6b1a53d55442b5a1b8541b8e412d63b2915c3e1698c0d8247cdac228a12a36096b1ac5a76aaca088c611c318c2aa4b58ff88a550247c025347caa7fe1daba7b82dd30242a0e7ef9ea6014071501d4d9c35a289e4a94dac0ac029ef2acf22298ee786e1d693d)
(br 212
(br 190
(k 7 13 0x4287e82aa1288c4f4101082aa0a00a01754109d26461314a443a9648825079057fc20aa8df749c39aff84241eb234611b81d5774140b554532627daff883160302034272d91c884f127a7b8af163a7a07c563ff03fc19933084e610822327c71044621932bd303aa8552b07c4c462d2935)
(br 230
(br 164
(k 5 8 0x9d73b12812272103faca090f1450ac1f131183b392d29)
(k 8 14 0x5b8540e139947cbec1f3b06c0d8fa383e129e2141bd76b18e8a1d3b1f425048fe8123a9eae104d6aa910e8a42aa78f988214b58428a078a14ec2d99c253d7cc118a8421b6b0723a7641c74b08a7f200c88740943ec04442717cc736fd2ff90a3e64a0f99081f3551b6b004556b08eaa1d25411149f0093d42e429383223429caa81311905548a2b8ece8ae3e60a43ecae5a77022441f156700a4213804941f1b6b154050a8f918275541ad04fba7b07c6d9d03ec8a1f1f3911143e1ae8509211283e3722d64107c171382644524604a0fb912b9fc80a339c80a2e2536ce88a1f1f31d3d))
(br 140
(k 7 11 0x3ea6056b4108249c1f33b0aa983b2d4e8562db903c4932d958f9a8c61a81412d6ae8a036aed605c36096b5314c361b82856b44286ee6050d86e12d703225682ea630c09020a0ca046c81204165c35885152e158c32e09908f9a85fad71c85661e54081ea6953b55)
(br 210
(k 7 17 0x570b6010e4ed3d2eaa0ea2882911043a918f107c1f913f9074833a368240e279d9264f4b0a9fb83a48919047e425c425b736ba7c125fa1383dfc45d3039ae6fba7a12caa020dca437912a8d80a9f1706c27aa808793e4f5a1af74129b412d617a86d170497e9da7b825aa8574c110a8241cfdd4c4b87c9c369740256004ad2e3ee204a28b12ae9872711f04c475e2d2935)
(k 8 15 0x67004944f5b1a83f07e9d8946d0d8da0d0167122ce1a889043b1d47e511c0393d9c049f5b09e3a761e0284f670119cf46a13c744f03aa9d9c8a6050d84b0f14f80ea676128076d02b39e82b03b38a8b83e69724d2a5a0765c0fb2d162372ab5a5c761c824769e3e74e1440bca1713d681f742b94819f50b848ed4c050482e3622c883b090a3ca390b8d8043b1093899963a961c8561d0248e5c04b5d7f562359587c4b05cdccf2207cdc8c3a3e67a03c4240f13909c67392b07c048e47ebc4c462d3529)))))
(br 232
(br 210
(k 7 12 0x10a429ec584491708b438b862f5c0711532bc3157062010f115d645218a2dc89eaa1c4f4459ec993e454420b993f1613e454451128d641012749d4eb49b184da560f849536b088625a8a22ca6d6078969492e931ae6b93090a6d611715535)
(k 8 16 0x89a93c1e92d3c4b8f4962d81956194c1394c5bba0847c5b866a5208ab41fd04ee6be61c85fadacad022208857fc41108fbf28520701d7cc67108fbb983e11c7c84822deb05a52450f135c300daffbae459c222aa08571d0ce021b13c8a88835a15d140fbcfaaa8070fb81a07eb47910af221286c4e3984a2f0b5827952d810ce7a20a587aa20fb8828f5a9e016b46a568d4128fe6b46bca8e51a14071ea99381f1ea981f293509dd8b07c3d8ad1a0847c5a52453501b10c2882e63f5b86146b53c578131))
(k 8 12 0x4eaa1f15eaa1a854a63e9167dd122a21506c4a1f8b01b00aaa88548d3c2a8dca70234ee90a250d836694f09d4c0293e7ca7bb16d601e563e678dc69678fc884293c5b3c0113b4aaa0834b3cdc3f2229a2b18ca0d4b482118b1d62918968312d208f989111003228317020dbae8a20c092c413d18c8212292d6a6209e8ff86b450398c1b5162f5c35e459cd6413d4f7cf95)))))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x40000000010000300000001000000000000000000000000, 0x1040041069001c01040000000000000000000000000000) :=
  (br 177
(br 170
(br 152
(k 6 11 0x1b4ae6f49e7092ae6fa107cdf92c60f8a492148422b355903faa06d59cec950ad852467e712065240ca4f387f73558472401c4d08586106da9caa114cbebb3614ced12061955)
(br 155
(k 8 11 0x2a9146952858c90700a0e9602843566aa95922e16229a4055585eed78ab50a29a42a0d5bc21508ea57560e2188617c952a842c7c49348c929be8a6de0e3988e9238a7c146f6088c5c2dac228a81e50d58a17d05c43570618bab56a60e00e43ce6901c4945a50fa0e1f52516852e44055585c118bae914d52381739e39180e0dab2108c10839cad5c5ab431cc21035a6ac06ba8b9582b30b4821ab070435f070fa189)
(br 158
(k 7 11 0x518c7c36916c218b8deba51a38e5a35b2fd00aba5b7f0a3b35b238b637d76de0abb8f4a1c42c0e15974b32e91e9407ac8140f173f71f16c17050bf58ebac6118bab60ac0e5fac74789c916cd53256c5c630c8280bbf3245c3ca30b8ca4f8ba1a3852e494c5c1918c3e0b6f055de7)
(br 161
(k 8 15 0x8576130e3bac226c06922938df85d30c497e130ccf9c45d5f8664401909bac219053120b22df842961f7aa01a03631c4061f21cc4b0946216dab01c1628516cc260c8c91f2b8e217860bafb82e1cead87ac4fb083e5705f387a8ba171fce2077d1342e858c9b26c32c60725c8e0821ed0b9740b038c9188a118642c071142dac0c9184c44792281c7c0701d2e44c9043da108196421b56d084b2b51198ea23908535740d174ae9ac26489a73a1185ce1ea0b83f4e4658dbc0686536c68901eb4607a908c6333e2ca6c07199102ede19098972251b2451c76313abb4989035b)
(k 8 13 0x5ac95416c5c225fa5ff0b62e11c7a50f62e55e701c3e11864bec64197c8f134230afc03e251dcc2397c88ee6420847f1210a85cc070598c3d9f416c74382056dae6467e62284d4d8561b8223631e48a231e51e2594284e77e3987e8211fd086c484b9118442c6de00d84db829207d238248a380cb59d8d60e4626c068f12aa4e7390622084c38ae7508f8dad603cec6ab6b581e3fb688a28a1158da8a229611cdb56238bedb42238e6dad610d1c5f6d110708a071143e07d51142107ab00c56019091b68750f19543aac2368433e3083c0d6ca10e7422b7f1847e86559cc07a121478935)))))
(br 140
(br 158
(br 208
(k 6 10 0x3626c6d5c16c658c3d2b8d0accc2b345e62438cd88f06131f0e2ae0d91cb6f2159e982473756c09ab834503f1e2cb180d099e9580d3d02e1ab583456f)
(br 192
(k 6 9 0x2c8de2306c782625dbc36d43325d1e6c32048972721a3958a66b9fcc14f3531cfee73d45)
(k 8 14 0xb6fe4f0f483450f22fb45911342b9b1c514791e94c6a263e5f80ab60fe9ec9bbf378db19362b5e97e131f228260d798910c430fd1e41e7e6fa387a3507bbe86120f30a9f39e7b94791a8f2356fd6a8f77c198c9c8da7f38171101b238fa24c6860263f0644868bf1f7117083131f4497e5b37b1d18ff88e1b898b6c72e3183e0d11cae25a40500a321fa3f03fbbe8e448564a4fb7d0c24199bc4c9b04c32be2eb1c918da7e480491c369e4b88e1b4f1f357034862dbf8360f3b0265c0344656121b4f35086171f1da98362d92e8e8a3f81bce4f897999)))
(br 154
(k 7 10 0x9a232909e277a31d2ad691450a5536b48dc823b904c1a192daab483e21a7cac52b58851c91a7aa9d82610c4ee409bf8b61a2b4509eda5fa18263648adb78884f1901fe3208869581a19918d)
(br 166
(k 8 12 0x9ee739de5071a06e0c7c8520d3641d29f86d394fe1ab94a0ff3a982b61845ce7e60d796261866c7c6d2b35056ae4d934263ea666045e4a6036cc27ef8dbae112d8980f6d2b351825b7f74baae0d1479298e701e47326b5e1f99e4130848cd53c08e6a83139b1765b3541918f95e06cc29fec34ce993cab530734b06d6aa13dce7e6184fe4f990179de45f91cdafe2857f364d610c3da594d8688e11b6959a9aaab2d9362b238389)
(k 7 12 0x6b2189c26d0c1f79111b03ec96aa365c146b0d814051386cfcc4d8646c190982e4822b7b588a1f1b08e564ea603736197105e66b0fa6c4ca1896108c4dbd8db2e26fe36959a99857c3032af4206867246d184b64f7836b0c20d3f3035e5449b369377e298f2de2894c7f82230d271870675a981a4dc18dafe4f111b63))))
(br 190
(br 158
(k 8 13 0xb1c17eade48010051c1ce4a8d6f3d240cad8855b1f90a3f195d1372ee515864df5d0913d3213cfcc927e0bb9227ad1f385f21f992f9c2fda54f3901ab0018358c05c401ad805240713f92a36f15c8364ab5bd8c6414d518e8d4ac903f579e700f1273b1e4cf823c49bec7ce4480ac79248a26971c03817242582c8d4a02bce3cc8b863cf938260c828b97413868051909c35bc1bc9f1c3c8ff393d1cfc378c9248eb71e31f254a52c88c7c90c7274700f3a08fe23e382bdf0261409c7e72f316c17e958642419014f3d)
(br 166
(k 7 10 0x449547a4ca58660c91824f3c49af0c3cee9ec97320a061e73d8b2520c0f9579f7401f3c4889550585b558323c66554b993f18ecf2f3186c271638c2718ba118e97322a95c853d15caa96118e29a190be741)
(br 163
(k 6 11 0x6f3a0b7d324a0f71a667e024abb279d8c01b8a5a08f4e438998c62b4171a56aa95c96663de712c4b3337c42193d4f51)
(br 161
(k 7 12 0xf161182ceb3303cc86ead2b82d344cf5c182e0f139184210493679913ac1ea2604919b9cec9184b786c62dafc9b094b9713e9a3928475f3a8774230cab53e2cf40697536b50912c6f7e318c89a2926dc49201a7cf41924b1b0a080c8683206b60c607ca8f3f518e20392c345fa48c6071903213ac6607006dec6c21be32de4b0960b6f075d51)
(k 7 16 0x1c84f1313cac0317c069f22a21990a9f9713c464d86644512b3d136aa0b0b892550b83827bcc80f398bc9336b092448f4107251b1d933e3f8f0ba391e17d500c09cfc7918821f8e4a3aa0b91b189b554785d2c55046aaa20e2948b159079e7c47309c9e812264a18b0fd25132823d9f083023d3042696720af9cfc01b09222b47513327)))))
(br 100
(br 142
(k 7 10 0x61050a21102b3c0c1a0201a6b73051fc05c911170a6c213584112b8c828a6110453c6c03135362681b0807ce01b88229e02722882528a489b1e035cca22ea682e088205b170c1747a9853d105a8ea86e0b6486ea6460586e3f533327)
(br 118
(k 7 12 0xe2091c8ea5f47174dcad1a812394f0f42e1ea396cbcc8b6188eab536b07a17d5006433d472d8095100cd6aebc378b96c350f4ea028e236645b0c6b530d47b5e21974dc432e8891847270fc4739388083d4f09e433daf35848eaba5645b0c751f9d783547110fa163f33789)
(br 126
(k 7 13 0x2f9c66c320d86e12018700487cbacd817f8d88612bf0f123091cba1744fc613dd8c958360107a860ff4ebd65f71b470e60a2e0d664a24fa997dc170d4a28f8623958049c4f12e439b751ad4c4327af9ca2121a88042417bb84d30f81ca80a01710d6de13804763fac200958873d10e7b161125a79c898720997e3c5f0f17c24138e46c97109745f43093723)
(br 134
(k 7 13 0x10e1c751c89c2e9a238244e170d0e3363888e166f4d0244e1d51ee4de1a8210d2401078a65f27848e48e7a8f0e5322f31702e861c85c6c3ab78088898170106f33d0fd07c85c24ba138ea121a1d4351cac972fc970fbd505c13561c85d6c1b048110d754789)
(br 146
(k 7 12 0x82e63921c9b2a1f9805731c83643953d1f08c9aae05c8e2385dbcf444208265f233d0142f919e88dc82709cac34034d8d09d5656ad81175026b4ae8e014095957568127e6471211d123a8984e090f910c461c4701a2447134d08eb609872b2365d174424309230b)
(k 8 14 0x1f989a7f0b0567221d64928e6a3f847354f1107e055704556a61c83cd514384240a398b023471cc59a80923ba82e724d950866b1a81473161c936551462b9e2ca67603c8f5e0b91c17087668f5ede22146bcae0aede26415304c1704d668ede2372478648f0cb08a6057f1ac6b21a98820cb584709438b9508efe23ca8885895d508f2b020781a8fce03484ab378c81a87665f8641a472b8d3d))))))
(br 90
(br 142
(k 8 14 0x7c0d9ec20a00c540d248cd4403ff7d7fc3fa5f85888c91502d8a2f31b48226efe488e780830a493e5d07e8c8296a5928cb232361640cc5288c80538819b52404e45a851a8e0ae83f0ff03035840ae495a5741dd82c641461009b46117e1915208d80eda2880f3882390a94755244f86864c73fa68fe3c28d683216664e4f8e41c40ee6c731f3f255a2a0febe6592d98e320a0ff93be020060ef67f1b1117)
(br 118
(br 92
(k 6 10 0x13c43e28e0ad68ad1703cd760be09395a4b11c72a625888086b531149b5a12ea5692c145155019b3368b8951f34e84832092d8780953234aaa25694443009798a82ab611473d)
(k 8 13 0x1a80b16bfa13804e13884a983e2aa073426a239e83fd079864b26a23a649e2a5e20a90c7501005c45d00c04e415008b88916c31d5540f5024ba7201536bb30faa21383c726a0a93cbc4350582e091cc580b861385c12011ca9966aad6164b60147078ba431738cbe322246284666a3d38c1fe71be83d0ff8d09c7a3691cd44715752f114ca214db5f4c3174020953756b01e6a152e8176d1f8064a369c8eae20222560170c38808254c5f142a6ea6a1d4040a351101fe865d0d6cc752b151f))
(br 158
(br 82
(k 7 11 0x438f678b60110c4c8c19818263f2dc7a6a1c1b00b882b4700814013321c9f0368c4c26dd8d8fe3c9c2b0d5060b591996a4385fe25132b3d090050e45016b28f0257e7a261e39d4a38a1c261f6a645b1d4a0284d0fce7a0ad1e261601427923884e960c02918e25637d4c2b7313ad17)
(br 152
(k 5 9 0x11eb41906979b4c3d03f8f2707d6e58c91ff064f55a1ee56cb82687268a3c7190b)
(br 92
(k 7 10 0x64ad9713a327a0643c09ad25a5c05c12561a4d3dd32b50603426567b9611e1bda478f472270785c0c1fec194c179a79e8c87b80d5fa5833270498e0517ad1d60c0b82754a20491cbea5e6a53d45)
(br 182
(k 6 9 0x2313c4c643503cf4ac4f05cf6f41707872170e42e336603c2eb207a81af44c3dc390b88e17078981e712b450e23203dc4fe260c8021e31e945c8c0f2b0b)
(k 8 12 0x23cc71903cac5915c8c0cafc3c12572e389fc13719c4ad668a0783eab20be381e098bbf85859711b9fc1ea287a33664795b2e450580f238981a127a565e60f424594723c7a1e15d640f70332c6457bd2301239450f466cc00a38023f0f124d35e9e8495a787a0ce58028f6ec0c57590f70d55a2385c0239049ede89d016ec0c32160f43d0f70309e7a23cf72c8f0f75911f060485eb46a3d4523c57591fc6e4f3dbd014b22385e3c2c4c05c3dc0c160d5641613c1a1ee27e582cf46417034f516cc9725c133dbd21c6a3d84cf72c17568d40486afcf5147508c327a8f0b2baf)))))
(br 134
(k 7 10 0x1e170376802248489cac034ac0d913d06a56914fd300222136bc4d413d0048e3904a7de804e1c430191934f6bc1b0281e71011100c9a82161fe8eb7e4d11e6a1799e81e222604e1a1e61c6742775bf2b0be1a2fc6c0a01119145)
(br 126
(k 8 12 0x32f8ad2414c3ccae5f09138983e098582e431a9824e03fc3c4e390e4a62e02570e04804721e82ce21e8078e1e6821280b1e711386b3909d04025fe2671802e20089c4cac27048040f7570024a5102d681fe12bfca748e7b223217606191b00802721446c6d010f01f2bdd976160613056da012ee093802051702c248c07d64464576983e42ff1f0865fe26060d9744e6e218d4721704cdfc1278f4d)
(br 146
(k 6 11 0x1c9347d7a7a08cf6e51a0f22e0a006b61e470ac5cf44413824ac9a13c486ea04e3ea6f3750184e577e47965344c1b0287a4e09230b)
(k 8 15 0x24a9b58399511d46bc288cc880fa47154c239aa54439c246238697e8aeb16384241922bac572a03fac566a09c343282e609d041704caa689e4113cd4179539afd500c821e40c3fd768cc8922792b8d14409530720b825365409209ad4f54390489443510941251dd08d0e4d1f01e26872cd34b3094ac643e95c0c8dac0300d350e018ca0c5858da0ca78018ac4c32861fecc04132fada3827b9b6a7c4f89a1826360b2262b4f5b0f02d95c388db443b31711)))))))
(br 80
(br 135
(br 154
(k 7 11 0xfe0fa915424313158110a89bc82bb914c22458aa2954b301914092295a58571a1a0e6117f10e542c614aa2a689a17fa6c4e2606d98c8226b3a801110a9fc81a2c81d78061500602226b0f90e4152792a4f6ed79ac24ac07db2d7c9a27ab4cba5159107)
(k 8 14 0x114b1b807b3158a856150ec9e71058ad2c2185c23362b0447c870b370541144e885f06d583c7c1dd4068ae248b278a9360b228ad2c44cd82c566e008541504959a3120e921282b71058a8166e568d11579023a21f350583ac80de049f36454b1126a0e20936074b04a3f9908bc85f2044bee6499df6789f8a4d81c32726a12e2c0ea676aa07c16454d254fe38d08fe3ea5d186247d3d86a3893e7c684411c83f423ea0aa29d6a143139b0d5220e1844e26911903fc2600bd83eea2b4546a0e192b33))
(br 155
(k 8 13 0xa6168d95d53548711859b9865317c531b87dea85391224d6ac3530c6faa1eeead81653284c5ab2a9a9183810c366c0d2b3d05914910718223114579e6a9e961b819951b81e44594d91446308f8456103c49a9423726dc504cc1701fc94ca94a5cfab2956c1c330b84b298b8f43464a956c1723072fd0e599569234a2b17c72b4dc3515d24ad529f989666324fcc960c85bdf2b3d4ff26c322580e7a565dcf4f15)
(br 165
(k 8 13 0x729f3d0b02c050ba28a87e6058282a37496326c16450f4ad2c1c8d9b421358fcdcc07a117f3610afc0c320a0a8b826190dc577e7a2e9b43d030142b3dbf0f41f37136f708a96015c4fec605e54f4630f47cdf075407042366d0080f427e601884ba190512c0d1581c545c5d9d92c0eaa461b4bb765aa6c8a6d2e9857c63488ac6403f7743fac2371312a020943f42e5f613684d415dc133)
(br 145
(k 8 13 0x2549e224b00c1c0401d6c450c998f21923111b13c56451d4752ac485b5f2307350fc199fcc89e7f111fd043549e72bea2f3046233206ce6842322846aa16cac460f8a6a09b042b5b1990a9f1c40e7247167626c32820fe22075b9121cc2195f8e6390667c06b6560ec17821bea873375b133d0667e0e48c39a79ff546c2b4cd3c0459198020e7f12c1fc93c8f53c6e9fe2b47a56bf0cc19231b8b1c471131715)
(k 8 14 0x7356d032663607b11632585704153a9548c0d36d58da0984b826d0ff330100cc2bf6a80661ab1844b3180e0836660a041ab610512c10818648c19331b14c961502253630ad2c2bd600d2c8c318540c1a6dab3ac150fd0d9b4cc073c1b0cd56c200c8c6dc1011463601ed546da02b0466ab17c06b6c22ac0c05245f8d9741b09f560a2780b18b7662d8cc3bab6119390da761c44401a59c8d8e2389ca543052dc444046326cbdc631f70dc1b2260818463218df4f6bf2fd2dc41412dc4910fe98325b07a503ee20f8388907cf2243f1792388714503a581900b888a1a1194ab6ab07b3991517)))))
(br 210
(br 40
(k 8 14 0x3696a61198d956023697cbb035b0044880d6d823305014262a27cec391b0dc0e03e4a94557c5c4b03896508e57c8c490dcc2be664e11914c61196c029cd5838d32b9c998c8954381b00ca91a58fe0d80654cc758cc51088e48c6cdc0d805441b5f004913d3907037038d85c024600d5832662a1e26c565596d152ce114c19229ec88387a01cf44b17230f40eb62798e4ca7838deac545aa6c325fe6114c1c6e66120887f00332394f350894cec130c83f0e66056f28319a787a6e2a2f66c8a2b4b20d5a531e8372aa88447f43b09472035664ab47a1e0f6452c5307f247a4b150747)
(br 50
(br 126
(k 7 12 0x19841b36984375d9849d7c6d1b40261390ba48c2120365b008191812619b056b30e1e3a8ea1f5c82ba6262b07c170e34e54fe9a8e13564286ec42360106c029a062b228091d46c022616404ae6dc45d9184cd34148836272443dc413611c401132b19)
(k 8 11 0x6d3080a5f1705464008ab88e14b02c54243f9d889e71502cdc3c6d1b402e20a8c82a2e0a8e26d010f13696738dc9e2a1356088562a0d9b406724d9844b088545d7c0b1912c9b158a848220bf126a764b0f5b032710e26a1eaa3d17c7f0f0360939c05c42c5404859b81fc6c0c5601710b601030e37ad30589878569b094b2302c16cd716167a04443ac9ac48a657af43ed335553b02b798921c260995802e2162a5cb4c3738de97ad3031d47a490b228460d2b4b47))
(br 126
(k 8 13 0x2abe2e2f938c215d6405c45f01878be0f9098488a552455c64030545d3093af8da6100cdacb2295c05c413b69846d010f165821327c9e1548af8482b09e595465ffc1a89db439610657403e18be5d01c3e4e42135a0848c20183fdc45307011f725cf61b81c39175f0042e2b9ca48596d0ad84610184cb202e20d984021e5a81c8a38cd8487dcb229a6aa09905222b57190fd)
(k 8 14 0xb864258d8c20a2580b880e4b0912c19008886e2a070f12e0f05c727107aa9d8544daa95c8a96045158c0ab18ea560281e021e84c883e08014b035763703896038a8baf8076d0aa06361ec1c2b81a580b887d071901c074b090009a9daa8bb032b9552c7f1bc4822648f4541c3c8c01076c212c0e6303368961a02e22e8046436808780115170979b22a581c890acba0e2a13562f9b407030e422038a87a038aaf8b8c61c838c827a7d54ec378900c8a96070f08a960f8a84b1507095b))))
(br 220
(br 50
(k 8 11 0x5c4e0890e6a230f035c329eaaacb68a07aac0f5b09ce20f23551845604ea8d513488ac3ec07824ad6c079d81e220b233d092163883c44138147c1e8147c3ef5405ab07292088267a1e1242c256c0446c3c4e09233704c56172ecbb09a486e615f270dc07d7c4d842430cf836013904201236d0acfc9b118487826bb308ac649b0c801030c91806590cc886b0903e069b1b008980ff012b7133)
(br 126
(k 7 11 0xae34114501402aa029b80111c900f81951d82780aa8262bcb51036e21907e021e227e620654218b014ec09078022707c0a8ab83915dc404038dd7edba7b2704a98091cc589a0f9b95d1a8b95064469103cad446d374254cf4611580461009c8c26d273848961092ec268f8980f122b4735)
(k 8 12 0x190648e012b3d0341f60cd781a2b45034320791cae3415c69b8882e0913c48320f95838cd866cc472d898e208873761ee1cd791aa85b08d7a28aac311c2aa3d59a81e27a388c49d9565507d82eab53156a6760e5540a084241e3a9551eacd4118d8141c83cfccf223a98087f13c051c3a9588c3cd444470120147b313c2f8c81918fa7516c8f1a5603c2700a3ca88e5b8b03c8e22024028ea7227a0e55802c10505b4908c641429d5809c81196f0ce42255a98b87e372894c37232763)))
(k 8 13 0xcd84199ab689b0c998d8076d308da035b066c2e21747f52e32720a6aa3d3b0a92c0e1c496aa89038648c210184c076d2ecbb5f5d308829103f7753232664e0d854130509c0a15c10561371248721104c557c3266028543d0aaf96632b61e854f69725918b8171e8a8171ecda58d60f6470442b977c4ab63e87f496460e7081c10e48ff9927a1c2bf61fdc96b0fcd923d25a7998489b8d15d5b123b03f1245153255a356e95a0f9a87b8a6c91abe936f66607b95a357d07114aa01a6c326600d3403158686634488feb74fa0e7a3f8f4730b8f66c8a074b47)))))))))
(br 171
(br 142
(br 140
(k 8 13 0x148a03b524c3642acc146402819192600c8cd319068280f81d78a3271a54a0aa203433225186ca3050332c3e2bce0286ccb0f8a979afc9f982b5a80cbc10b7c4c11cf97c996a19018019b918365c1419069fc6c1f0dd5c57240503757015bc0c8c0140d5d1a320a8fe0da8cff4b26e890862b2f967837463e26056e4de3484e7fa7f8d0d7907c132f8d6da13cd9e09d189e60f5469bc7ba30f30503b50138f1f1b4bf6a2b34db65f12e0a9e625c149e65f570ae1ee3fd36c7dbc0c8cd3196deb2031d47fa59450d00ffb7af698056f32acff4d7720d810e4a665c155c3fd8d1983)
(br 170
(k 8 14 0x139b01803134d81cfccad7517655f192215b9059061739aad5cfcc152e956029359324a1648a9bae65682caea239084235fb086adbb060a32304260d0540ffb71903423a3394020988e8dfd42303ed8462e060a11aec930a8984b06b2126276a070acd2372c86bab780281b98ab0bf3a942301e49c82ee483835d417034c703055129054a17380381d09396e0ca6e464c030fa6c0e2a7e60541c93b50466dd4174c3430a2520dfcd3419d85fe7511a6e4d657c0ff0690ade62b294a5c72fb0c9075f867bcbe72334ff46260cafc2c573789b05371cc88510515776725f0349)
(br 100
(k 7 11 0x148d7e72028b828828b80a111d89e82720dc9c4f1d8bcd4a720dc9d457e4fcc3485c1472014367223924d8511700ce48c9f00d3e7227f8c26a28d190b1240e10d3e4e0880a2151170d4b)
(br 190
(k 7 11 0x260320c8f1311e0a1a08c140c04c9e7c72006f68f0d00c8c145dbc7f13e2e33275f0663f35100812aad5d651e2755cfcc5455a8d92ae2ba8956722b996df06192ad6f6ea5c3ce341464390836f14632af662a1c894041310a2a913bd3c64b90ff57b1a46b78691a57030549)
(br 90
(k 7 13 0x81683152ec2641e58461fe0a02a3c04d7efe36358283209df9e40524e40d5096a0348309d1e587fa6b0ff191b60d2f53582623a303051868dad331d4560c8ae443943019060b154927c4a3f1c832098187e1a2b1e4e00d11b5cc828e403bdaac4e213c8050323510727f0123dbe7900c8c1439028d8880d05098ab3f868640fbe04c2d064b015cec7c9231517)
(k 8 12 0x9f1c8b82528938f207394900b1ac900b1af21c8057951571907201f24545c6880e3e22a01c545c03bca0c963c92c7c4e524ad06f730617c1c8a3e2339e0397eae0b01d2c03a8455e459c697c052ac05a550bc82cd13f3152fc508a845e459009ac2c9b2bb44fcce4643ff1b886b7018062a1612455e4494b6280c8a8581f038abc936074b56e79384b1fde444231fde40e01c07cf79a115179d))))))
(br 137
(br 158
(k 8 15 0x890f83279451240a75138393624c48f268e4819c91f10712432179e68914161ae7fef1fd7d24e40115856c701f45642b754703f39b2c86936ab2b03eb2d13a8384877a4bf81ac2249582f3071927055ef8ec2c074b1fc0ef33231c278bdfc908a1f07a5179d28c7f0668f9cd70f20b2f5c751d2849238642c68c4bc88a894ba100d45890f83e0f925e2245f0ca8b056401ead749b03d081a56ea0501915979858f22b894969164560fe1a6a094660c7f79456508c4d0b12c6a4d3d9241c50d580217270d5fd4a3f92a283487cd4340e5602c14ab12a48462559196f)
(br 134
(k 7 11 0x11af9bc920b03d4559d1557c9210c9a7fa0f310d6413ba927bdbc1c06ac92607ef07a9de1da1a38ae21ba83f94f4f90d557c06f7a4cd9367f0b9740d4f93c84050b8450ca45d3f85c86011fc024a1385c844e8a50c2faccf849394f3b45)
(br 118
(k 8 13 0xbabe558c822f204e480a09ad0aa111f9e4822f2ad1240a0478455a38253f14d47c4790e416ad6b0047e60c8582e3979110ea55470aa8e722850c244327359d0a2b205084214f4911cbe3e568214f124325fe1355569086163f309c120682d68d902a1892051f9a79a81637ce4d444a411045e4110b124430507e846b5533472226ade086b42687a9bcb75f1f0b2be1497e7e245f042a135e14f8885f7911c325fad912f)
(k 7 12 0x3742c791a88852453c8ac0d2288456799f11646241a9485f06949f98525f590ac354684429574f4908486792c8ad94158326a7905a0d64ea1aa4819434fb2a284510e6c1ca790c64d421a7c660c5f274ca8641a567c694f79553b))))
(br 152
(br 170
(k 6 10 0x1aa111f37810abe0c9cf3a84d4ed5456f79643f39b01857961f98d55a52284fcca1350dcc22bc90ee738bad1f8902392ad21cee01a6c48fea36481961a1150b)
(br 100
(k 7 11 0xfcebccf0e4fcf9c11951128d3f30e604ecdc83e6acbc4a36b46dc58eeabdd0155aabd908859b8392685e622de0acee0d37b91cdb2ad364bcc45ba832e64de70b06e47b703c0c12a14653c0d00d347c0d753bc8e0d2b8d3d0470b4d0681602cbc481bab9bef477ef09c840f97130ba9a27bb9c24f0d754b)
(br 90
(k 7 10 0x308120f59034274d0393d0f07a661527230301aaf08a34f466238a9581e9c81854048e4f42b0e4d0b02312888724d0b3d08c0f7570fa5fe13504f975a15c3dd7a7a01a7c2ccc1c89c391387b84e13979827437a7a0b1519)
(br 80
(k 8 13 0x9b01807ca1b4c36abfef1b4ac185342c23030f4ea2581a7a7f2308368423ef1d5766c231d5dcad1c06a586e0d0f6840d1bf79766c2ecd8586e0632c3e661502cdc0d3d2b270bf2f9b8ea1a498368406a586ba79ba4ccfbc355ccdd766ca3278ec7a699caa12786a5da8894682cdc06c69e9584806ef0986e19d0833931bf7866573601a848905f78ac8c3c3d03dd5c9b1383cc93078dc8c57962f8be222f9daa80d3d15c68613d0e51a6e150b19)
(k 7 11 0x5500c924e0aa963db50cc97362b09154159a8575a661566d2c3992f0b362b3d47095e10f55a9f965500691159ec68c9361591244de8c3ca2b394906689b50de6c561213d2aae279b954644a80646960c8079a1c958326e95330de243c3aaa81e151bc48320ce981e5635b5c4da1950067a6e66036d447046261e0625f4c6e0d9b4bb1cf)))))
(br 117
(br 182
(k 8 13 0xd90cdd1e24d2c5201d2dbc5c6d2e8a442aeaf9786a07334731e0946c0a2f06c86726e323f8390b819e8521f19a393b1bc481a8f8197632660a99a171c9eb78d83e10cd4cc35891ec9b28070abc81f378ac189e1798ee5279dc48393b551b49a39073507276150b0020e0b4b0aa26838ab163e26514885a11b40452e585ce456de7a8e00456060f6443b1ea780c371eb98986e4b00dec9301cd57e7c27e4873c97f284e6351d8f71c3980d5b68c9010fe4fc93c9920b3c92d7c44f50b98d801b9b05bc52b25bc5500c1f147c4527a0985f1201aa92c01dd85e555f0735390f)
(br 172
(k 8 13 0x7824051c825bc0906415942784e485236b78580b5a1fc77e6b7557a62b6511e1915cf90c690f81b85bcd43295a52016b405c969b902909c9569989d328f992ad2989039333b938240a166e14412019caf8640f9b94809852882be293e2ce5bc149bb546514ecdc8198b0a23937290e4a2de167a0d4caae618ab951aaba0e24160721e6535032036583553b03d273709c2eda050645561a18ac24ab41b246a45853b27a553907)
(br 202
(br 145
(k 7 10 0xa2288d5cc00a880e2aa3d2cd67c3b1e8077501c76aa6ada026360c87faf88e7d6a11598eab2558e73eb254e742be1219886962552cec2f80d2aaa2a838aa8f4b351b42600da5542ab48a7643f34b3d39)
(k 8 12 0x6a1b81cf41bc286f3d559281485128155f10082b486f3d478553d3739190ae662918213156f0f40eda10d56979b4e906ad07f5567a32224a27e6ad01d727a526e274df6a07155725710e766d2c242265c24285d4aa6a0e2b81c559ecd554ec0d5079e9d10b56d3123a838392ba0e3dbc549b06c02062c4df42219c805652c0aec812e6511922a513b82b420a95c297234aa813156f1541c034b393d47))
(br 187
(k 7 13 0x1932b24f53e2acec653d250646a9a4f5941436b28c74ca7d955469379e8290c8abbb3f9bc0c56ca6623a5821baa383c1cd4019bda416349b99a9306cdccc474b07d2f348b790ae3029483a8807ad00d2c4bdd09a1aaf838f827028392e4407148ac07148ee576e17c1e440f008ca573e2f82b356503892f)
(br 197
(br 115
(k 7 10 0x2aac2d064be48721511d44f41e8387a662885869354182c2b3dafdd054694b998aa760283cc832cab358e660725cdc2b3781c6eb4a5cdcf4bcc15199060e1b9bc0e3781c56a2a13d91)
(k 8 11 0x10c561dae86e062e8ac3d0317b78da2f5f10c560696456de1647b6a9b5f090bd1e2e8162797288067a6e5206a831f150577200da42a3e6e03e0676aa1de276a0d50d6457648d40c566621a3c1aa19e5640d1b818126d2b896517456053132e69059b886284d564592ec0d541c1acd80d2c9b0ad94d72180b689bf9cd7c7a15920cc937058831f6f8f150166f268a63c4314ac8733650818067b2b3d47))
(k 8 13 0x10e54242f8a8e54140b5100652508ac867f650fe3f22180c7cd2de6a0ccd32e6e11c1e6a0e2dc06d2239bcd2a22389c0a09974b0d2726f8cc0e4b351baaa330a4de16239bd2c0ea21b81c3e2024728e1906e721ed25cb280e53b27a10c244707e38c7099519e7711e871c940ccabca6a4b9f0ae6a2bca86a078b1ed54572aa59c9d80f82c0f9e0df24393d694701607cf01da464349bce9123f8ac7d944b2f4567a0e5bec73d0b0062b3d9111e6a0b13426053d1f6f15))))))
(br 172
(br 97
(k 7 13 0x9b902624249dc9c12162b49c56a88e404238647765213533056d2b69384721352b592120e1a86ade655c80f9f0d5cc4f9cd0a8e0f5110e1e7266048e4a21636824a239070cada0e6948521471bc8ab90587889e87a0927d8e23864125f2079139e0788cc9a8491481c7724c4914d44f1cb8acf279a89e227a7224c1806a281b126a8314aee0d3d653b)
(br 102
(k 7 11 0xa28b3499461c956852161946c29213507c77290a72409ad4193a269dca42cdc5f64ab4ad1a8f8842d2085d445008e52437772b46aab3a429d4c23729070caab9505a0c0f03c132a9c8f88ab3a2fa8bcf3c4381eaa7285690bcc85994a948ee0d65353b)
(br 92
(k 7 10 0x65851b194036f053301e0c690240a0e1a4dea20533ad06e0df3ec4d911433163e228b7998320262c7c405048e674de0e032aa06a281c7c452a383e74499561a8aca2382e4223f146c190f03c470cf285c8f39a56f113d)
(k 8 13 0x4f8cbb2350e66ade274aa4fd9b9034aa07a3ccd0b91c1ebee428e71e1ea27a94e5bc44111c94428e6cf80c2c03caa6283edbcf444652b47a5203cf4444fd6b4dc80a9310c9c4d3bafa8063ba1a8859b80a3fb1d2a4e23c243d3909c1cb78281812328295a4f3e14422de6543a506537668290a9f274980484091fd1c7f651b3303e6a27c9f019c9aab8113d03c0d653541a28ca03d7c0f25464e47f6535032cb06aa0b3b))))
(br 182
(br 97
(k 7 11 0x1947e078bf264c1fcbc00c1c3c5e4b92ab010167947150bc43108457f6d6513666004217f77890a45e6f074711436ba83879a819004ee52720fededa2e0c8340d22a35b59414838efde22f9421853fee9bd567b4710ee339129ec1ce766c9d37c3b68ca290f914162bcfb0ebf6f130f3d)
(br 102
(k 8 14 0x933a8fecf6259b5fc1152dfcda051b4043f8d8040181b3607e50517490fe6a3c8fe3a839ae28429d4420e6a0a8042e740b9c85476351d4252101cf47037135f1468d47906abe0e3e28b1360b2281c6c023b03f35f07359d1ecfe04dfce40235cf0f0e4020503cfcc931d81c0e4a286ee6e1624c7e41d5dec42c394f0343993454b0ba433f8fe428e04cec0e1e6a521757c470d43e7c7903916444a808147f10a84d40cbc499f98b30607843290ffc3e0606a2bf9a9060d7965)
(k 8 13 0x7bca0f2c0f4f0333a3caf5940f28949e8fe291787b1b65238791b1e878f85e03d3c171ca194a587e6370327e61964cfe6b96239947e6351f330d4962383c012ff7f0ca0f179a8af2903ed72af653d15e5297261fd945e470d126cb068a0d92437190f51c931b879ba7b24c3cbd54470dd9e1e3fa4c21ba9b86e2b3a07b84065e24c6f3e0324c513743290b02c6a3f815260112a86033505998430b3713c4306c8e0f4f290d40f1b0940514430b4b07f450fc18fe6a23858a81b294788601bfa3d948e149ecfe2e658ef2905c3afc3c0a8e63c0ff25193d6f)))
(br 187
(br 102
(k 7 12 0x1b94828075f01e743301f142b9d47078075f154667747014c2920f690147e63b1dc0a0e1399948d5094abc7186171542128c30a3dafdfe643fb6f39db29a800e2b3d1c1581f159e1e2383da49324ccc0e372932a88c3159dd4a42d093e77ad2704d2720c96b44dab011940381a48a228936b4a4143b97a814b701d588a2b0340d2bc507c0d45e76531d6e03a1352f)
(k 7 15 0x15594651aa148b9fd5144498354555a426929442c2944a852885e61f67a51b2415a4290644abe4285e73eca51b927d064d0a5442cdc139b4cb3e0b89cca0a139280a1b008cb26a2239951e11cbcd32526a6609c940f4981e36015108ade2293ca49f27b49aa587fc719614659f31c47351558f324a762a83ed50d4ed14164b2f))
(br 166
(k 7 10 0x51f090d3e384fe0fc7250f28a550592ce425059e49f1ca5cc857890a42caa0780d451f102eae45294b950535e5711e590f4515e245722a58695f1fd3a6939553519a2b068489c128e734560d4715)
(k 8 12 0x1953a551442f6465448a2163249c0a289bb0a7ad26e00814ad1e8d49c134dc93513d0ca2937819aefa9413cb8d494cc930482ea3489384e09dd09c940b114de3db50f1140ba88f714470b83f3c0ba2b781751094ff2e39544f4a46d2c892288a964da8cbe478ac1692058c8ae1f05a3e78323a8f51e74a3008164b25032492385d2b48250907a326e4b07a322b471de124728d3e3f93f47be1e8693c7b781f3f31fcd4018adbc7f453d6515)))))))))
(br 159
(br 142
(br 140
(k 8 13 0x17e5ea99d53788dfc37a6864d7232517f6e5fb791eb923433ad3275d08df922e078b5c7b390fc26fe37c8e5be85368933f8f914de26861653450ac91906324a2207d4c4d08c9b9a11a797efeae0fc184f3f308d5e4f57046eb3ff5335447074a13d5cf2530fcf707421ec7bc70503e62b0a1fdb46fa1c2a980c9660d76bf63fdf826f673ce76378920c92a7d5c9324cae1fc324fad4c190643dc19118fe9ec0d6f836b)
(br 175
(k 7 14 0x19a4c461fd7c1ba6998191523cf0fe92038264d7fd50664c660a91ce80647d457496482e64e60a251c833033f00e0d430dc0c44a4149ae64722504c8f0d3f15a1644c2f9c8f67e48074b568322ff3d342e64540981839418290c2a46028fe3c192582d0679251e42a917f116f)
(k 8 12 0x9f428fc46ccb0c2226a0dac141bc471405c7274df6a4a198972f8648c252094c6e679e2ec147301cfe0baa2ecfe0a461f9055a673a134147300ce69925cfe9a0baa17dc820a4629999480a1cc7f4d05c301fa219930dcc4a199fcb852c91feb401a685a089751826fe0a0c834a33fa68fe3c7312a1426d549156f27044921984a971924e78113b128a1d506e7f3f3230a676664e1d877aa2b99a4ce84a026fe0a332704c5f88a18b213251665d25bc2504f05572594cec25f38230c9be48193712d3c135fbfcccb9267f278fe4a04d7efe0743112939)))
(br 152
(br 100
(k 6 10 0x97af0884d56b9c94d6970b096340902ce43d4695b121e858fe224a4482d024e6e13c027e07a26fe4e07e5fc4dd7006044737a79296e47974b)
(k 8 14 0x851ce24b0720b2e0cc96124da39c4469e8c9281906734b54d86424cc09896b12c034d8649538b599a1314c85fccc9c890e2479712a58e16993c1907e819ef0fed8ca8034dd8b8b593623e98dce2192533cf023035aa59364b09672027e23823998f66c07ca2d4cc034ba111c47de2d4cc333d192535881059b87fb505a587f9b07f47e32664f3a069844d0481a4f1e0e412274d0b04a46094cccf6682b8846721760b233307c162a4e06058227a03dd7a2b8d41f953d305b58a1355682c5f26a34f494cc272b41622d9f42e73d2515196f))
(br 172
(br 118
(k 7 12 0x23b6894123fa7b0ee557104a242fb6c888c1fd779f51c7c4551e8ee558908aee239e926aa1f2239d15e7d08a380a3ea387c88ca48b29b0c225506a5902afe8b2a61f51c442f72faa87c8aa3d916f)
(br 126
(br 140
(k 6 9 0x2ec195f7115dc24e284a2a93e140c91ca9447cd5c4d899329507dc7ac48a28f63eeea60de1f032100d37de4da28d30f91935)
(br 90
(k 6 11 0x8c9a0484c0b8248c9a1443e464b50c89a7fafb8712f8c9340f0b8645509231149a19910a2e2170496a195f713eb0649a0c93644b50c8987a86a6d04e26192501)
(k 8 13 0x176778993612195f71c4199305c12711fd3df589a19066440c87b9f4f6ef130f5024194702785dc45847248b289e88a1f579a809388fa985ee4f004d4456d029455c270b885510f0a25393308163529ca8480a951a844a25371b1c5064267f699842ff17ea65c49a2447f41907a807bc717b07afa826012eda6ee1fa2b87d727f00584c9028946a53d33f113432028d74c01610d422537f11c1eb904c32bee7084c57910f51b40654233bc3e40fd1f0ae061922c8b8d8e78334e316531f31f7641697251b3920b298481f473500338d787c88d120b5129)))
(k 8 12 0x162d2a650e7163293655bc5337955222a918a7aa32ecdc807bc8c98340feb28261e1de451ebcaa04d7f8a4704226730f0fdc4f096053fc4547867173422866445dbc44933783e44608ca4dea21612a531a9b75c163283c8e2233db46a4f93d94164991c444d140c9946513eb011139d930d506418d6c43e207ce9a227d9a1e7b356523551262232ca9861dd96555c950885823cf1dcbe2a9de643c491fc451c3b8353c477af27b29a88f6583893b)))
(br 117
(br 182
(br 175
(k 6 8 0x1981c251fd3d8727304dc43c032982c033d0381f833254a7a47858ab780e2f8bf3a6f034b)
(k 8 14 0x4a086144a10805fc1481c847601129ff35c466eb9fc25c293e853fefa187bd7009fc951c14a187b431f10c6e3f8847fcd3b890fe765112842388ca19984a2c84d0dbd94071087f4f8fe804653b9762671cd3b1dc520cb368c021c58677c74290a88711163fa015f19f17cc51fd0978a430a861e04cb3de2f9b3684f2071038ddce040779a3511fc94b51fce2be635cffde4b265dea10fcd3b0069b3fa39027913c71cf3b0f14808388189a5f595f31c44c711480a186e070866ebf610cddbc2aaf84cb7710f1939))
(br 202
(k 8 11 0x4aa584d09024cb2a0262ccb0a1981c9672238241cd0ce8a1852e41272de04b28aa18961bc52121c8c994f419097433a2383fa339e2c864098f6f1de595ec49bd9454940fcca6246f151ec1e1e949bc1c57394424315ce47d465bb3300e8e0f88068fb13787a5a880294c4823e7c491e056f1507e61e11ce39eae554b12d9e6f07d5e52672e005034b712553e8e1fcd49f428a8789602b1e5c9912e150c2427d0a95035706a95b10d6bc7f578912a864fa543f555941f1e81eae0f62c9d15071955e4aab8f2831525cd6241ae786b3a079ed95542a8f8ac4039d4b393b)
(br 187
(k 7 10 0xca125322e150c2e03c1c966a1798f64b9935d8e7f350717f6d04a9806713f8990943854f9d8292739b1c1fe64cd126a3985c1271050167e5c1ba453266239c52c378906ee212ebdbc37290b03c526f0751)
(k 8 13 0x1bd45b23f859e85895e5624091c86a391fd4f3c6d9d553b03e970681e657f1bc480a373f8027f710de742c971e87a8f0b0f40a590163c7dbc54050e4deb2029b46f149c9e93a6f550715c572a8f89da5903c2e06769c407b8bb73c2ec450bf8942e439d1023dbd038a216de960a8b2cd4b0eefe0ceb8094b0647f684942700907a19d284cd04c7b79942937809e7334138aa10a4de7ee3e9101c96152f33d4303322224a4df5a03832be2eb0730389064b32273464489633c50cc7ade1981d1252654351194f64b334324f84878e22c84c3dfc9912f140550ce8a48965433b85))))
(br 107
(br 182
(k 8 13 0x32678b82f7e6e14a58430a92dc43c10cff12456511576370f12c2887a2b8db8451bce88aca1fce2963729d50963b02dc4451f108a773a1e1df6238a2a58431737290774345659309b149b8b8ef9b1492dc451219c4fe7b086a336ca66087273621c28941710b889b93419fdf42194a58a29b428f2fe1e05e6c06f68e218432901ad5ec148b90c020f7101e714300671bd170540f45357f0865271238062e19256f)
(k 8 13 0x5417370f46e1e1d8565c455a96a529610ca3b2370f43e32a28a871553b0ec6f122ec3ce21e94a5db814c4954ecef2c87c4288b8f4a52e4c0f514162a0d42b124ba2954ec03124b2171e94a5a385e82d241f05142cf253fac994433f89c4328af89cc2707df39e8a8aa590b8e7430e4e62e7a96de05816a21cdbc75b28a5020beadc9b2299347c5e6510b3d05c7f351c4297b511c4fe398fc9e5ccc14a185d2e0bd4e6526a00d1c1e14b8a8a589f61853320a4fb0c2f35309653321238a5c477f3511cfc550f95e8389653b21))
(k 8 16 0x4cc4308afe96522ffac6647af8454b29170dc37274520f6e3faece628e6804293f3303e29d05fe755929772fafe4c3c3f83ddc7fbf6a8457700d36dd261fc0c3f81a6a6ccd947b02c21af94c3829bb1f8ea029a22a3ddc7f1f5de4a21946141d1c3508813d6b711e13261f57c926600711288789c3703849988f0993003114d3b81d1c19848ee07478b1f10242884f582203a89982203a8a3e780e038cdfc1a838861e171101732111a9dce81bcb8286e3b3f2dd264709cccd443134ee8e171106e6604c980e8ea2521fc3f81a6998fe10a9eec313c45ff140d41d081a83993b6521))))))
(br 165
(br 152
(br 170
(k 7 11 0x2855617e6ee40d1f03f926e00c3dc3e102e7ce53121cd4246192685855ae4af36c614c484736d588e6d2ed085ba82747cac06298932512752993419158a85bb83695ead8d1260858c60b6f492043379d430224e8419e7533b00d961f8955)
(br 90
(k 7 12 0x248580d26d787d268c859e82b133a6326a45a64a6166661b2416c601e15130b1b4ac030f4048c034d052961a02c541a4161fb5a666313e661528592e76927c2cf46494730cdb4735d154733d01066db0e478048f19aea68294b3185435fc0b1352c05a48130d8f1501632324363d8c2b268268265f38e7083f36b4130b19333f)
(br 100
(k 7 11 0xae3f315d5e160379c0d253f84d0cca873777f0b3d08efe3b81a472504c92770ad1e1a7e3b83426ff621fc4c3f0e626feeeae9623d4c0c859cea7a2014657eaec60e509e7696b832992114c892582c09b9a38960b5d957f1ba81a323c772134f39f8231dd4ee5121dd57b63d0b6b37)
(br 190
(k 8 14 0x39d3e9926477068679f1c710691e2107b1a552b4cc3d1b858c87e86673b24dc0d4b091dc019987bce0addc07579a3bb8834041938834558591f926e8e4a0dd67a7f83e23e9cc9a91645a7f8ae7eb0245d6999925763092ae40a642c4edc95617926ed65a80c331923c770c91e26660cb1c98328f2480b157711cee66560a98c961a40832018657c193905f39728d0f82f24dcfc632584f5d963992e604c0c567e1f9cc85dcab1dc77ed249f8e425e4b98087255b9ae88d00d7c334d3f11e7e725087a4bc973477f)
(br 80
(k 8 12 0xb032162a1242c7e6c640875230c8eaee166e1fed5362b1dc2d2c4da5aa9020c8af5c81012048421518a39332cac6f027e0fd32950b1abf99860e4928c9011cd1dfc2685b59e806190663d7f730166e336d096feba1e803269cdddfc0ca392909961f1e85dc10566626bf9b0ec7a0619876aa321187d2b01bb87a37190b0fd8b116a65a8f425e9a540447368066c331f2522449636bcf)
(k 7 12 0xbb475881e61315e586e239ec681eecb8903f9472e9b66c321d8f40d543b0a8a67f73d93687ef331f0572a87f9d4cad26c3e259e84936da064f41e42224ace225ca83404948917435708ac13249374f345771174da0fd9514cdccdac4b22dcea635d1cda1b878664b010ccf415998f928d31faa54239fc9eab447531c456cd35336bb1cf))))))
(br 142
(br 105
(k 8 14 0x841302b08a20517275b4029c41a5d81b0851b3128b87225012fca52986b68020c8b82b570313a0edafe356028fee6288bd7c06179085613066cc4a050fd1cc5e511280809bf9ec547b51128260a2e15857361783b6e08b31281426322105e09a88170c2fa14699abf07e9c82656c237c1409efa88945c3a8ac1db4128a8f60d2f09a16833ca880b786e1286e6f51570da72510b1446e6d531444a6dad33)
(br 126
(k 6 10 0xc36cb2cbb289b8ca0fc8cb76d6328324d6f515714665348a544fcc4d1fa744d4e8f93aae3697636eb9bb588a22b28a5454c12e79a4df5a298261f4dc64a44d1f44d57516f0b)
(br 140
(k 8 13 0x1064625c7c0307e982aba39b07ebe9b418390fd13b56107c609595614ced4782e33600d37060ae07779a508e5fc66ddb04ac8db45087d85f2614637047bab19706796f0bcd66f0bf1c79a31ac7e6833cd585f92536d145067964871b953171421f617c982b8dc10841ea64c6a84575646a8456de7e1a49a24931f325bc2343eeac3f30bee51b2617b24f2de1a4d07e6dab15f049f939bbf)
(br 133
(k 7 10 0x11934230fc357c28ab8c81a4d0556e235f0ce783f0d07e1abe086342510ab8cb4851028fc34132ec14133f19290c9c305128e4210349bbe41b98e44a26834fe5c0d04f569231704c2b0d3f156f)
(br 84
(k 8 12 0x390954a231507d576a2028335615c64175f690e4a637064573c7c407158bb23031af829355cd87d9b0b2ac0dc11181a018341c7d417da1c8735dae8fc4342be7197d76ab0e726375a48d57722857ed7e01d5ab82c64bc0b0c26dd71857e3ea0b9b05f720aab82c6405d78dc8c019783ce80e48c165c0c9c8461181e942b1c8079dcc610083fdf29e4d5978ba1fe093e1f809a64c0123046ba3f0507d416231703ec0d85ab5129)
(br 77
(k 7 11 0x420f5136eca3134859b82ba4d835842530851070158246ba33ce260cecdb682f450bd3b377e4d8dacf348c22113404bfb42b0bde5bc2f0bd4c96521b5629a5c4a03584735d08c1a022fd761406b084605a6aeafc84be842f853820e1befc269a348a6523cb7868a2099820d019f2186f01152317)
(br 161
(k 8 12 0x1bcfc21c95d80d2107a84fb7c1a349b822681eed74574186f832ba37249b14858761d9f9421fa21bb190de9fa018fa8a18346e483376c21bc346f7903edf06035beb4235beb46f79064036f831f501c07468c96a9615cde3307762e98442348bc64a515c8ca43f525f0c2a064c38a5edf920c82a8d17536742ea6948151917535bc2cbc42319a9b764db698403d5adcde10918182e2603cdbc7681fe06df921bc0eec34ad3c8df060be94439246b255a07b99a0fd295715cdf0776518bd4d69b076728d290b19db)
(k 6 10 0x85a45129274250641a2b9e12b48a24d29ab0165326288322a4601bbe2a2582c0702ca77d4414efb5c3ea0b256f))))))))
(br 172
(br 126
(br 97
(k 7 11 0x128d438c09b4811e929626ae6086153e56b68ee6d250ee426aea2ed1c4a1cd1c71172ea7cdc248f8ac4876f6d53294a6019dc9423a99a962573782c1fd536d392c4ae3691cd445589beb447531bc2d4447368da475311c236d3565)
(k 7 12 0x2e8be126d5f700b036d391a610dd8186e52ee368088a4906426ca8fc96a1949571dc3709239e80cc59288a6f51ad0244521c1d1c03039b847456553910ee923bdd95c290b0c24a51ad0947721358916b3e01a391e2e3685cc71ea04173e9fe5a80c32ee28d3e121ce4c6e51a7e551c499bc6ea6ad173682e47368587a97624ab88e7a18494d4510b1b48ea6720113))
(br 118
(k 8 13 0x3988412a3808bb399bae90ab3128ba72c20a6020f59d44b686d232cc5129b6958a6c914e1cef159742dd45c06443875a830595a831743216bee409c8286e2b4983994e75b75415ee89d2b7d2743e229ef4705f5a8329843125a80221ed08403de3e87d4643e4084e65e8e109b95d5bb89d37a2457aa308640617c48aead2407c43e70477398a7ae871061f393260f89125e568d4a73a418d592d356066ec399d231a21f10f92b645bd54158e464123b846126e00ce40f500d26ab390f9610e49f1cf186b958484673b2851bdae0b95473d)
(br 166
(k 7 12 0x4ea9a0c1c4ad67aa07c9de4c7726d5d892a36926261c51cda56a683d7248190687c84c39066ec8c32a7654f42317f8cb329d531ba1fd231a6ae0d5432e1954bb249785e197bc61ab95570ca5517f69260e24b75588f9e11ddcbd3a1241205c311c0a493b97c494a296288ec511e762c30e2832529d533d0b)
(br 154
(k 7 9 0x504ce81a4abba95940ae2cd52ade4a8c29d23a98727755095474ea9ea89d238466e52244561a4911b2ecdc92a0acee6ed5532cc0f53b8e4a764232551c1911935bc771c8ac25b39d8b0b)
(k 8 12 0x1dcca3548e262488eca57722488e1fd1c3e49d03d568e56ee1658853764aaad241f55d9255c23b98af240fb28922287d962cbf069debc39eeca9a8ee3bd788f175a0288eee490b092570712124aa1dc7e0c3ec158ca47961f07e0c1fc90ee3923032465595c1b4dc877bb248292355e48651f838917f3623268712b0e2264d7517047da07c88eac149203c730c885ffdda8e2983e4c736690a9f399093a295f50a545da4627c2e5621ab770b37)))))
(br 137
(br 154
(k 8 11 0x398a8e72a239c8870a4fa2c4e91e349bb242004011925055fc854fa189f42a19fc0d252bdd02b3a349e44c03231fd3407aa34420602ade26561a1842c570e3e01b9a8624814422e032de2a0cc699611c56741e840491f64259d0a60f9e69ad00e0204c32a65f398ba165644e763a54cf14a989529a4cdf7e1ca540421477f12a1ac11472ad942a7f9c0fd069189fe73f8972a8e860474f56fa99344b7395172f3)
(br 158
(k 7 10 0x6b08a6a3010350c06b0d58027f1fd563e20ca84bc0b03ce9f98062b1341a8aca1fc03cd034a14681d1b08280fd611aa1fafe179d1805240b1bc130b1f37c93220681b564711c48564b11d140c88da44711ce8588a1f0339e1f0b6f9917)
(k 8 13 0x329bb720b01a860121c1ac25d87ea10d03092650d2b0bec22b0928a03158690c480bf788486520b80514490345cad2c052a8dd7f218050d211f0492aeebf90c0d0190c480d9311942de2aa3979853a3218536107e8ab610adb7347e298097a806ba934be3e1f9956440312434bf12425e14632518fc0c1429a1c165e62e559bd25441c8508a0a6520d57742ac187e632a288a035553058f8d54f9bea62e0505924054b07faf24517621009181802e11955990ac5307014928a12a7c81994a886726280e0c81c073d4d54bcc118340c560340c2306948ae045fba9242c491257ccaf283893b)))
(br 187
(br 102
(k 8 11 0x419fa84509fe184992c08fee7419fcc87729324c956ec992e6120466e520a30834ee2b250be770697c86e9e6833f973848a23a4ca4ab2488aee563085f2e37f1dcac233b94998493b957145569115a2559d0fcc66493b94839a80aa1329dcb526a1cefce0efcee6528298a22d2b28ca0fa1d50c2be770184515be8dca1d51d5621f56baedbdc36ac77018ca1a46508ac7915b29542b77472f)
(br 117
(k 7 11 0x6eca14240a03784af0306457224a13286124c828818b29a6494ec811deac4bc9097320cafbb0c29770500b37b73883322258f4ac24771592cb86fb90ba3e2f31fe64cc7715a5976238f88e5e60e6a2e4269cddd4a166e56847752a8f80f3f311dd4535591070142b774b2f)
(k 8 12 0x6511ee4162393447b9155a42692859e83d1f05e67ac907a3fab5e3742ba5648bccf6e44d64a945e620ceadf2e2f0b3703f4cea82502cc8ff0526128fc5e8e8a0bcc251fcce0a4c8eaa76348bc691347e372917e083d2934c98aa17134f5bc45058ad1d2c3f29a845e60954c25811fcc84d250fe477a51799b9e881251f8bcd5a40ab6665c691151efe478f8531f11cbcccd99293533)))
(br 192
(br 117
(k 8 14 0x3d1e370953e2e1db686eba478ee2e1bae856da9ea36a7c0ad0806ee219c8ee9ea1fa028953e25a7a8b898a29f1c8fe37130b9740781d4653516d1fd28c4a0f4968e5d006ee639587ecb87a2ee60781e71e7783ccacb15d93a16064f8940a2e0de061aab4accc2b4b1558ea31554cec508aeec1db43b0392e6ebb9a00a12d08ac7266072a85639370fd072aa8e128b8c88fc729a8c5356929444b058f59225d692271a39729476331e81a9686120386d533b1e8664e858f44e8f8f41c3d6f1501)
(br 126
(k 7 15 0xcd07e83d4fcd5a3db10d47a3ea568f41f65378a6ec510b07e2b4a334d401150b942153f02e1c43d4ef4601815100fd812068d44a3090a87715949fcbef8013365e0423c3f5a4d43f0b984035a4a0f6c53a1ee98196f0f7274ef37a76c43f23a747d514162748e5e25210c2e2b1fd0dd3bde8b1f530530228e062c40ce88e532a1533cd211e54a52c4d34c3e3f1cf22e744729533b)
(k 8 12 0x32a28f4692265c7a6e01e8aee96154ec65349e92e691e9b88a294be702c3c94d1453553b0ca8a2a03f8f151f0567969b9059b8451f1348ae2f105ebca52f04349e861739e9241f0187e8a2b6528ca34f848fe3c548f1e85d2dbc6902cf4731e88129348f45d2c3cd8a244d4585954a607e85d2cee4c0b06e167a11407d86b7c78a6ca22bb8f48f3b858a8ee3d0542c15892547253553b07a17291566c172b4b47)))
(k 6 10 0x5d368036dcd16e1e01c7a062b4701fd97030ccadb6ec0de6c3d034707606da261b897370787e91c64a15a92eba4b8c97677328f4ac2f8364c3dbb4309)))))))
(br 153
(br 170
(br 182
(br 204
(k 7 10 0xaee72c432e97e3f2e958f92c131d4ee565f864ba6e16064024600d98fa3b9ca0c7300ba958383f00d983f0f112afc964f8e2433f0e4043c4c130057eea419d5dcad147f5181a2e1c8fc3ab8a7dcd740fd0b8c87f519fa7c7b3a8ffbe2f7e13f064fa69cc734a412fc324ddf0163)
(br 164
(k 6 11 0x4d8ac520066c431955023c0cd87b9365a95e581ab511cac7c008ff14a6241fb34e6d56ca057d44f808ff14cd37c047f420e07ea7c9fdf1ae433fafaa55421e20e404a13f0f45)
(br 94
(k 7 12 0x39a8c63e693d49573173154a023f0ee4d6f3608ba5580badb8418c87e92aa107e8e574b30a44c195fb044dba89c0832bfa317134a13908eeac17318aa539418469b46ab0109b427ee22fcd101007058e00afe8c833fa50262ee52eaacbf00d184d398b9064d0181959f1d4753bc19be3f4d43)
(k 8 13 0xc503229636f2d4d1298902736aa32954ee09afc02ea8a0290c9ffd283fa5508fb1954b51594a53120781f02398fe941cfcc1fa289b2c898ad125583a38322b3141c1f03d29b8d95f5007143928c5c021741a1e2df3fa10de02609fd2b1c18c19f63826860e5668c638ba8c4351cfdf868c0cf83926cdad4521c935168c045f269f8d19f345c47ec708e8dcc07bcd8ac522f934a540b9a2ca83ffb910737a26f00d7d6db7838e64890c5c711c68c86023f45a14b))))
(br 152
(k 6 10 0x772bb91d55626bb85832bf0695ac905ac802ea06d58022c9fd0b186aad081a3e70bf6b5a7e61482c0d59075290d3f3ab0e7de2b771642face58b23f31f11c2e862477cd8bf6a1955)
(br 142
(br 94
(k 6 12 0x9a118d13ebb42f12937aca6ae8594d610c901050a45c4c4d3985d71a10bdf80b83f5c4172e8fb81fb6e0a2889e2fa7e607e8e6a15d15d7e2e2eb7884d5d2fc5c7dc0f9b75919)
(br 83
(k 6 8 0x1cd56320694956ea135841a1ac52570fd19651340226b08021c8043f46414378beae9a231741fa32174867feb0a67f42010d59)
(k 8 12 0xa486010de57c56909a0d0cafd941905a500a17292fd9433ce0681ade0b8fd7c1f7488cd08022f8e2b27e005c4713f3005d5cc0130866ac610c82851cfdf851bdafc7c796f616500f575730ca7e1a1d4340437dd5bd8457688af566f1926c7e617329364575bf4fdc90e27b01004eb42ab2fc1a388c8b80fd190641ac24fdfb2eb8e61c48d364d59023712680e087b074d9d69ac227d840205dec9a136ea02e2e6329f868719b228eb593aa6df9726f2b83fe3268fb81fa3fb70fc730fd0bb880fd1fb297257592e5a2573f391191f5)))
(br 172
(k 8 12 0x7cc969b90d2321766c83298c9daa99265194757736cab923bacc7d6e41714f5ced14013082e770be4e653abd7073a5ad0042ea70e006ac14dd53f45cee59aae48380f88f915d4477697d6415c7c47c8aee2b803c0b9d6a0d3f43b9a8758b2894ae75a832f10e61eaa1855c0fd3541b2c4832452e826a6dd51eac132682609ac813393989412ea3ee0998213750266e45597117184711708d7414173ffaaca2779ed1c009c94489730f770b)
(k 7 12 0x65742b5090c240b01c510b0526c7545184320f56550510b568eb5665452aee8539b06a768a2697c7b024c3562f575071f075454b1f4725f16754092b405d40bd6a883c889a3901a523bd857fda0b942028eea0ba8859a15f01a7e0ac35842bbf6589b3)))))
(br 166
(br 190
(k 7 12 0x264352ec1642262642e1227a64e44a460641425cc8b84c8be3aac0910864d5547b66013573300b62578905f2be07866649b099dc62b0c3c5c23272aa6a2aa660c16d609b626a57265423f3265ceaf12284470941fa33326aaa03634135726d552c11c3273cea10b41)
(br 100
(br 182
(k 7 11 0xfd08c0d7503f44c0426e28a64b992102677012e86734146ab2f94fbb80878d751df8269f064460f53c4fbc2789897821f22792ddc04b325ae9c80c87ea8cba9ea0ebcb667103f4ffbe07cacc4f2b390106b12131dcaf342694f143884cd49732428e689144503a9902a54a9f998a68c094c2c2f327c19218581f14f409d885613454b17)
(k 8 11 0x7e64f9ac482c12b59051c9612c6b53090fcc164b08e3ea64a08e265e611a2484392c51dacd4cc63204427f4109423e29a99aa61ab0c0153396bab1c44b091de0b6b1deae0b63259c828d60f04cb3954708e1187e9798ef6123b59c9e85325cc8a62992e6484119c84b8199113020b1e87a4089a5ca84b43832ef0b1308aea211ed9a9979866571e94c2062d8672530b6b09732536317))
(br 80
(br 155
(k 6 10 0x228ef1225624fcc2331403d0936c533990fd359a821cc919052c6b208c5391dd36542c0bcc9ac6bc553)
(br 175
(k 7 12 0x2f9343585e71638ca896165c60666cce48b12c31b8c0cc8285e63598d4c0fb87d5be5985979816d716156048753992500f8a449548b023353f8aa55190c26a2c08588a75a8d9b8a09d29e82166e2a98462b4b11)
(k 8 12 0x6b0289422410944f1163166ba29b84b370f787a771fd0fd390b222053b8211cd9ae86a5314dac992694c2309e688846b33bc4ce405c45092884d61543f4fe07ecaa7c279acf5567225b30df9b0c999544d0c9dc2d04a32e946320f5476659e28f6d7519ff7c4d87c902a3b3064ee56720202e24262addcaf34a100e6a4b9914cbe1326e29088a3882192249f064e4ac9f134710584146ab772f911026233e13227a7f14d556a31139010f)))
(br 60
(k 8 12 0x951c359a8485725ca8131f358ef126abe0285c86790aa4b0204a589e19956ec198483ec4d6644f176aad62255c2359aa846972a11245815709e6a35c0aa846134b9918c009ab5e19c84b2f31c41246229544721c5c7ecc38aa81dacc6a6258021e1080426e20d624562289a3813452a8c88966110940a1663fa1fa72598b8c8ee14ecc09979a58bb889621358594f8b81a193db303e6629aaa087b5307c0e6a3d11471147e6038d68a6a05dac212082ed63faa62c91f3625218a32f3174b098b)
(k 6 10 0x944b1109456230944c70aad98c823cbcd4c4c460bd9895638588a55351554dac242b046242184918992508898784b231360b88422b2962606536aa15e0b175945b371)))))
(br 169
(br 142
(k 5 9 0x17e2237ce23f0982616520527e1a17ca44c29bf11170514d610171113bf65)
(br 182
(k 7 11 0x9193e26025c53f1348624008fddcac9f0978a7e1fccc963fef9089a38130cafc8405256ee139f0117ebe3b9584cfc3c09afe7c130fd11c841099845772b449fb28eb251dd8219007aaffd2cf852f6269ea09df80997c34948f9f210357e4aa3c1a078834b27b291301a4a7b2b3f17)
(k 7 12 0x3309328be4717c170d2932a888705a8814914162ea2961941f3e7a05d2c8721c167794a89984a42895bc851294994f4844c3b87806a58260d2151170cd942782ceb353317d2c0e12462886f8a650785133710ee71cd00f9a0f110a399a210f0cd9614653081333473b92877890581c43c2944a5956c90ad935367246f0b0ee460feb5d920b135333096b)))
(br 163
(br 190
(k 7 11 0x473f4106ae6028249bb209954c9d9396b08c42a22cd4439a7b80b8610ec955ac1c099fc844d9341a3b949fa0838b990a8a58367241481419b39272d61985c731985cfd458c0a4336621513d)
(br 100
(k 8 12 0xb8fe512108e393f41046a24a816a23929b5998174488d44511cb0ca6d60e28b343bc1f3be33398fd44e46f8fca6a22ec60234f39510b9e823098d4a6a21ddc7341307c89607770f0fc4f379152cb33a9c41cb33d4726403efe28c929b181dac27c4773810f204351ea7efa9544e41f878eb3d5181ff629c93724133967e077c1f5152e944d88cb3e59f708461371531711)
(k 8 13 0x1a872515729b581e22660d472536b0a68e0f11070849b0388a58260d15c658c0c8221e66026221e976244acc4490acc0b11c32668205b143d9be49fec52f90f11319f8e2299c8aa530902253711cb1b58392998dac1ed298213014677c4b0f29888bce8220484d45b305c8c8204c2c3889a288a58324d0242e2666122a3660170caa1c8254dac710b8568e0f110700d66888fc331fa8b8826288c9c8a217f92a3df1117636f)))
(br 164
(br 118
(k 7 11 0x24014aa1fa349f8c83fac8fa87f5987471ae4390a884d9812461c824309c8428e1084e484209d70246f47876b11c320d03f7f10a381fa211f8cce83206443662b476f0e41e35856fe3a83e5122b21472911)
(k 8 11 0x8ebc2355691764206866cc461083f48ed7722382112a78cc68423f8130d2690a3888460f4568e42568416fa116a8f41690be12470561ad2427e2392889098ad1dfc21078ba72084a51c452c691f894477f0248c1f6b81fb7614c38124604c49082109084fe8e11ed27e328219684477f0328e42220ca2ab48c87e81939610e574731043f45708904a6720c9282987214709bef3911e264da088c3f407c8c934468721096b33))
(br 161
(k 8 12 0x1fa1943f4690d2119084664da5849ca0a734135a0651e7e0afbec6c20337614efb1aeb485d174a41ae209034663d652151334a3390179a0e61f28981649761164d29cae8069140ebae26521192d289058efc933042160e12d6408840e59a58520c8fa819290b6300d912103426232f33d18677ad408f43db101c078101cf61c63c918c631f718dc42dac64946963e26482d7e26a5ce83f31e8f8863710fba4674642c93e421fd8cfc357e5988d22322963c4dbc4b1e8c60ff142c0c84d8e05924b7137d4acd5f8fc7dc996497fbe5f92e94c9219f291117)
(k 7 12 0xd6502f5a1cee725a4830a6b624298b85809f79c884870fd35c5c415285c4220a94e68c0987e8262e770a4df46164c89a108981f20fd238b026d3b210b144d3bc4da45a89b7ab9b28b0bc91de3e6ba281fd171ce28551f90f9228aca099c4a40cbbc3e0b13268168adea6661094d0610858a6c9551de21c90e54cccee64a1c6f0b1707)))))))
(br 163
(br 117
(k 8 10 0x1c9ce7f02e54bc0d15a0c17f3a0c2c596f150030b113b80d9b7500d759b1677606b2960092f79d024737614f1ac84a12b985f42058b85317b5d5956cd07c47c9d10ca7440d6f117507086bd4da59762f0bfda2751128838359912b3a2f53064bb03393b550e4220e4445c4a87b26dba7eb815b79540e9e72a2268294f3943029b35337d34279aa54823d8a445cc08b789a967b397f3d)
(br 137
(k 8 14 0x1c7b07fb880e06150e5120b439341781e22e0f8bc466c1dd4570bc2ccf17a29e50e19083d71cb884eb6b44a3ae345d4d19d399b0bc4b6911674526f25022357d12ce4a6837f0759224453b0f6162a13c5315b8eb875ef165c4e43a87883fc7dc750ebde3ea277bcfa6f0ffe513ab2335f43fc0ff752506a1a94c474442fe0e921dabd061fd12ce50e1909e62ff689c892ea0eaa1bc6405caa68863a8fb8399d9b01fe925bf693b37ca0e1cc91530062229b64bcc494f390702ec56f8889637c445e6be625b643c4e445954d7f3d)
(br 172
(k 7 11 0x2b3913c447726ca8c28309a172a5e449928311055b895a99da28563674c6d2b0adc44d6fcd30839129455d3c136c73c5226b7ca998ee1113d2a1c4ad4f5c71042e65e00d4db6ac279a82f750f10ea1f262b049b6d3a95a99c9d6210441f2f750a70e119114c5387364a62fc91bc2c53110f92507)
(k 8 13 0xf67f2b418344d3a9f41cd43e83a8855ba838f70626bf97821ab0d4e4c9250ea21250d0944306559064b9a04a1a960a41cd5069e0eeac8325950e49a7b134f66deb03eaee4d3d87c89a7b217f0fc773d9364dc094dc75c4db685f2ee149dc4b058523fb36e2863b89e7f56035b48312cbe5dc8d41b8889777b7f26d567b1d41eae24d9c734714d9ec350f0f6943d3b4f2ecf6259edddfce4ac440c9c895d7558e4443df289272279bc520ad3da6acfc15bb8429a6f0f4a4269f89ae6d2269cbf81a67a0554160c8339e38b4832de66568de162a0a5341a964a124ee16551fc1a2b892f41))))
(br 155
(br 172
(k 7 12 0x24a9ab41fc9325a6e476bb858ee3b451941f83568523b8fe482c159a9d84212b9924ee5f121c75c4a39072a612d6e78212195a48d7769090c432b770710a3bd3ce68c866f10c2c10c291e9b39219a872a5086261e24b9bc94132681c87244d4d83e0e25535bd4ccc06dc92a764d9984621a6858563be6c567224457ae852114d2214e74de562343073d)
(br 170
(k 6 12 0xeb594351d58b21dd4286470a2266c166b95a080e4492c16448383e83a0e268423735901d54894912dde12e14addc231060b07890340e892bab21)
(k 8 14 0x13c2e8bb56392397104fc3325889ab1f839084d8799d48f13034ad0442231ae3281a7bcb361e95d984a91d582b23399726d1e2b0bb57662245756427e760a666d79b308ad059bc563c47aac30b4d085a086f1dc7918165321251941a8788e2dd37a999855352842cc5533b258953b0acdea60d3d0aa0b3b258564d069e9062b0a434290789211542581e74deb22a88a6f62ac8077529ab328954d0bfc2b7503eed71fd9b0d3db302997890589b893782c540b3b2583942cd8ac520b3d284293d072343)))
(br 169
(br 154
(k 8 12 0x74a84222da3a8867c4d0c81ce4770c81e1406885b4cd0890a42ee561de142caf92a4d06556ece48c0887caa35846e594751fd82f3959b0a6dadf1cbf8fe9566c2ce8a21982c4225979cf84b2f3279c8664b05c28373fa56e43e0b112913f1e19b0a5fe323a868cd851fce48dbc4c37822af29070440a41c7f4e53e4f94a3fa21514f01c9a231653e9ea07ea7c641911872195d83d41c7f6542f34f85e6729501d76d751cd04ccd0737c72460988535fc05dbe229528a7d7cc5314e3453e50b81ea08c6ef8fe9be422894d2a9fcd0db3)
(br 158
(k 7 10 0x27407d82ceac18f6f328ca4e91ede654f28402f35be3ccb0a46038dc9e20d3d9405918e2564481e3e450589c5845058982656de22668a30ac3735d427ce93ea36f274de722f0340da1cd00deb2f33674de2eb20ae8345c165b3)
(k 8 13 0x389589a0cac83faea62b04eaab6608a7c8c0e6745e220c87e1fd9bb313d0e4fdd84442460347ccd03485d4aa1966f496b0ea7d2f149bc44ac0be85641cac88444aa460e5089ea1592a84c13eacd1a1592a85642461088c262b114b0526f6b12b3a6f1497985295085fc443b84dac753b84c44accc042aa27889d8cc1099c58f88553b198ea08e88ee3955079d0ac21088fe9b4f3b6500eee2caeeac3f09b284f4a9d81c4415bb84ccca466ac81b0a3b995ac9500eb2be6131f888772b044aaa107212f8935)))
(k 8 15 0x561301caa15bbc49a83209c3856ee1fc3e4260a95889d8b39f1c9672a038651f72b07888263f15170619b551555c164b0ea39299244c46b308c1c0f10a590e411423961133300c4201965fc1e4b9ccaa6500e43421099b0c49a86f130e4c905d095a478eb421682c22a4a26473751cdae39336ad6437f18b2e23f111701aaa448a8448adfc349a961ace441d997c72fe1ac2272ea5d87f9511550707f3619112fe9a666a118473e39684bb55b304aebb1c467c069c54cab9f264e53888e3a56cc5c15d58ab667e23d34320c8fecc07064ac444d44914112983966ab0b6b393b5d)))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have self1 : c 129 = true := hq (129, true) (by decide)
    have opp1 : c 149 = false := by
      have he : c 149 = !(c 129) := opposite (ho 1 (by decide))
      rw [self1] at he
      exact he
    have self2 : c 130 = false := hq (130, false) (by decide)
    have opp2 : c 148 = true := by
      have he : c 148 = !(c 130) := opposite (ho 2 (by decide))
      rw [self2] at he
      exact he
    let fixed : List (Nat × Bool) := [(131, false), (147, false), (128, true), (150, false), (149, false), (148, true), (129, true), (130, false), (162, false), (174, false), (156, false), (144, false), (180, false), (132, false), (120, false), (114, false), (186, true), (96, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40000000010000300000000000000000000000000000000, 0x1040041069001c01040001000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 (addFixed opp1 (addFixed opp2 hq)))))) (not_goal ha) (by rw [hbits]; exact closed0)
  · have self1 : c 129 = true := hq (129, true) (by decide)
    have opp1 : c 149 = false := by
      have he : c 149 = !(c 129) := opposite (ho 1 (by decide))
      rw [self1] at he
      exact he
    have self2 : c 130 = false := hq (130, false) (by decide)
    have opp2 : c 148 = true := by
      have he : c 148 = !(c 130) := opposite (ho 2 (by decide))
      rw [self2] at he
      exact he
    let fixed : List (Nat × Bool) := [(131, false), (147, false), (128, true), (150, false), (149, false), (148, true), (129, true), (130, false), (162, false), (174, false), (156, false), (144, false), (180, false), (132, false), (120, false), (114, false), (186, true), (96, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40000000010000300000001000000000000000000000000, 0x1040041069001c01040000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 (addFixed opp1 (addFixed opp2 hq)))))) (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.result
