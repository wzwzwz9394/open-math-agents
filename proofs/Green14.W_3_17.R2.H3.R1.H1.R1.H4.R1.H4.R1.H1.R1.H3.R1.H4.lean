import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 121553 leaves before the five automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 128 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4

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
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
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
private lemma low_aux {N W : Nat} (h : N < W) : low N < 2 ^ W := by
  change (1 <<< N) - 1 < 2 ^ W
  rw [Nat.shiftLeft_eq, one_mul]
  exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) h)
private lemma le_shift (a k : Nat) : a ≤ Nat.shiftLeft a k := by
  rw [shl_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
lemma low_lt_560 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := low_aux (by omega)
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_560 hN) hj hhi).mp h)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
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
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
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
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_560 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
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
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (by decide +kernel)
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; decide +kernel)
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
    tiles_bound n (by rw [shl_eq, one_mul]; decide +kernel)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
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
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; decide +kernel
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
lemma tiles_one_shl279_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    decide +kernel
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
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
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢; omega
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
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (by decide +kernel)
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
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := le_shift _ _
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := le_shift _ _
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl279_lt n)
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_560 hN)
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
    have hmy : AtBit j M y := (tile_bit g (low_lt_560 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_560 hN) hj (by omega)).mpr (bit_low.mpr hz)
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
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (by decide +kernel) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
  exact (tile_bit g (by decide +kernel) hj (by decide : 0 < 560)).mpr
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
  have hM := tiles_bound g (low_lt_560 (by decide : 279 ≤ 279))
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
    trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x428000500000000000000000000000000000000, 0x1054001a00000000000000000000000000000000) :=
  (br 121
(br 108
(br 78
(br 110
(br 192
(k 7 11 0xd4b8a41a608ca830c99bd2608b58b586549f5cc27d0b59c996742662282cd85264132b5b8a624266228998e232a4cc59932ceab21662665acc116b29613eabb129e85b84f98613272c3c98a0af2640f24cb0e059ccb30dab0cb29d952cc53c5986193e7dac20518e653cc30c332457c2dc2bc991732be539963dcb3038b52548b995f033ae6316315376f409ba967f95f675a127d5d)
(br 174
(k 7 11 0x1111950c5b9266499675410c31026842ccd7999342342f69323042cec1850afeceab21a92f653cc31920538be65c7db7a32e3eda127c32ed49521ee0b7186de8b7b424f84f56f32cb362415ed78c39a10af6bc0af6a5af1ab764696540af6a56724427c7d86849f17f32cb351561)
(k 7 10 0x13326e1c1714c499d5bc30413eb398630e598649f6b082be7a93209988a6086289f16b2cc995643046198b065b961323c98a032ddf6556f19561cb31953ed616641821664cb3a0af13e5983424f986324fb16f061ade3424f9663ed9d58545)))
(br 124
(br 198
(k 6 7 0x1862b2bc829cb72142a618aecaf24c85ad811535e455c508b59791c415f29cb7215596741862d5591535e589)
(k 7 11 0x2bd6b59ca087a9990a5b8ac0af20368c4b16d795f0e8af2a3b023ca0cada82bcc594e1865992aa2ac22c20955bd590af9ea5e4b0899941565990af829d6f51c32a53aaeb085bd6b0a15e4a98654c505d285575658101ac7d94eab8655c109f5cd671732a6bc81864a94e23c59ab20fb16f164a716f15e5985b85793626815e619660ae2bca7255615159d06556f5641952cd6f0fb5ed610186508b35bd591410aa295616653d))
(br 117
(br 89
(k 7 9 0x2dc7929c2825bade14e39cb78be057cc3664b7153061b322556f02fb3a196b0abe538fe1ce14e528629323325b8658b509eac23c99730c8f15318752c54cb08aa2a63f854d730d098b52d7915361d8f04198715d5cc950ae9615cd995bc2a6684282ccb0ace8c398113d6656157c9f)
(br 71
(k 5 10 0xb09722765398614e2d403394eb3b3a0d359d6119d65cc316e4f8ae8af8c499d574930a765ca9)
(br 98
(k 5 8 0x13b29c5b8de16e64c604aeac23f85645d056581181574a759c5b8564a764cff)
(br 53
(k 6 10 0x1bc931863fc5b85b8b39864f97216e4d85e430da54dc18f6956752c3fc20c9f66c12ac08a7a262283f8ff72c02191a4f84686ec085ccbd44c5f059c9f30c5a81735849f664b71e4a7)
(k 7 9 0x19d4f5810c0b3ab881066193e16127cb90aeb0228ab885cc9f584a776427c704b9b025758905b9720cc9025b936027d4b20d670ff13ec985045489f664b729d8b19904aac2d2827ccb15f26c2264a84a8f265ca76741ea1eacb8ce93734af2bb20f565da157579)))))
(br 96
(br 174
(k 6 9 0x9b25cc30c32f42dc1bce72cc1ce378990a117b2ccc331c3127a8c507ab12bc84894558412a164629fe0c32556f01bdcf12631d811835655f675a1)
(k 7 12 0xc296a1852d5590c28a79ea66429e639a130ac0af229e254cc8c984cb0ac0945585ad099aae2ae5a8b380b57368cb5ab230eb08b38a994b6fc54ca5959342298a9854c2d564a15e42f2a59570a12d65e559694133565e9062ac24c8a59535e5990b3b421662664aab22b2b08c9856453685795159d1613321571ac508bf9935ac52d336053d))
(br 89
(br 201
(k 7 10 0x5ad3d0ac95e33a12b8a312584590b093e26c27ca516704fade604a2ac257b5633a4f433a4f4af71418723ca516730e4884b94b2bdab1533d499167145584fb05054559c28aa08515416749eac213d6242dd41564504c58a154ca7)
(k 7 11 0x6342f2cea8a19d5e46757157c1815e4a0b3aac8a286bdab30eceac21791eac485c85cbfa1220ba5c98ab0859cd795e0c3a82c593757c35ea2adeceaba0acb02b58af8ac95e2b2cc8acafe4c8b88acbda1862b2d589a0af9eaa0b321590a154ca71532b2d5b1a2b26ac4d8b89591536acc30a9af22a6ac94e3882becca8229654d790a994e2f2d5ab24cb3a2a652d890bcb022b228e565811bf6659d58585))
(k 7 12 0x2d4bcb1a2ce2bebc8af8f55c4285590c58d2c687ab320b532ab882d53318165559057c691c9565815e471674564cc87162432c302348f50c6882ac94e4c81931a5816756113d0c715927de90b090227c5ccc765414b6fd8d5e421418eca979584fb13d2d418e5385b8a923e658c098d314990ac97931430ccb0564b727c6394e2b25e58d1596641a5674c6af218a2a653ab24c8564bc8990992b2c099967561614a5))))))
(br 94
(br 96
(br 192
(k 7 13 0xa78f758454c6f0574b74dc9f1cc2dcab1533fc18eab89ba9675418eab96e19ec9827ca98a99fe2ac638e20ab3444da1613d5753762c6b0a9b7e16ed282c29d92aae8c9adabc85849904fac22ac830359862bc9505b8e60b71acff06b106559a210a1563d8758a59fe4f85849909b82d1cc9530c5e4b6aa653ace0ee1fc0fe30c912acb3)
(k 7 12 0x2c20a559cc70a513d564ab0da87354f744a51b55e42ae68859bca33a2d69e94ab089b8ff0639d259d4f18918639d6b14b0955bcceaf2acb4a19d234b880dab083782dc9b8b36bc1fe5bcb38e2d09a2e8b124883fc4888d0b33ad891896f42162cea5b12296bcb42b683283fd894ec18e4f96e027c731d6c4a6e3fd675655d))
(br 87
(br 138
(k 6 9 0x44427c628a71c407162462499564b89e21d1172166c4aba2220d231c715c4222a7af2c58c09592f22e25e5111592641a527aefab22ba11c8faaec4ade13d1475bc16a38aaef085b84faced5839d4f61d61)
(br 103
(k 6 9 0x2ba312d2b7a17216c858c6af2a082e48d07b11a39d5d179166a08de0713c4b5018e749062cd6730c2822f8388505ab04ab889559ca7)
(br 110
(k 6 9 0x3255d0c488e1321322d9d23eda51810d2b123255d0a0ace2ba30841986b78574a0861186b38fb584ab07d86332eac818dd10ec8c665da557463c0771254b2767d85753d18952d67604ff)
(k 7 12 0xb5604564a5957634132c09bd12214e5c8624ff2c2acb4a0bc986b382b2585a5159634e918d314730b0a7659dab02c24caced28c6af2538c6899044ac218d224b509510b23cc6932748c507b29d93294186504f1147276b7861da50f7575610b504a2760b0b4aa0aced580b969567504a76141c4b7830e478816ad611613ec1413c5ab264504a764cb3))))
(br 105
(k 7 10 0x634b903ec2f63cbc93618a11210a254c716e5c86945857939c584d297927c9b45425c5b842d6109b2ac9f3740c325c30c952e412464c6104930c9b33c33a2d9710b95e413eb3ac206b5bc5c8c618f62c628b08b95e4e709b04f936b084d9e20b753cb9604eb)
(br 123
(k 7 10 0x3121fe1b8ac96119d312c694a2963966c451aa60de27c73604738a78ff0c4a9e282ac95d5bc26c5056f30e09139c4fb02575612dc1ac13e4988f0a994a2446b344282b58625372c2a79366785756b28e0fe1ab3c48529416d3c5810b0b022c8b08b714159dab24428e4d8564a990a584a52d423c6c49f054d8723dab2ba4c8a98eb29cb3)
(k 7 9 0x738b732628e15f316b0b026e82c2a796e8a827c3b9860b953c6496e16d5e4b38bc9372942a653d7965ca73ac2822e49f08f15327c5b0a994e27ca30a58593c45b87894e3f9661222e4584a394a1862445288e0b09cea38759930e72dd4f73429e248ae94f59c5753b6cc31254d811ce28e54c59c5e53b574b325467)))))
(br 158
(br 176
(br 90
(k 6 9 0x8134c608624caaceec86986999e0c491a6885c96660b5e0b9141564bd82949b8b9625576946244fb02c98738b893e1895bcc08b3b565785998217220457c9f34d15)
(k 7 13 0x27cc12441f21824f8559663688a8ba4c869830d151f24c88a97205cace689824686059d0d4b326046d1670c7ab21ee2ceefb2ab78a096b5ec6bd8102456f65434eb797b5643ad810f42bc538c097b30ca08dad283e4c34543b27591518b1661669d8bdb5259daf5749506d06be051b58105b0af2cd1516b0f93b21f6d7abe3460cb77c55b2a1eeb5ade2d61cea3b020fb2bc6546087d95ed5831cfb66557694a5))
(br 172
(br 82
(k 5 8 0x18ece84cc676643122656f3dc2ac7480a116e8a986b793257860d6f0ca2e42ac64a6616f694285815acc1)
(br 90
(k 5 9 0x598d583d0d317464c1fec68ba408f167427ce909513713711464ba22e589024a6e2e4c1)
(k 7 12 0xe90264b33dc1864cb3213e60a6e0af264ff0698ccb8a4c8508656242ccc12ac2dc4c8b91c507c85a26464b3a0b70eb2cd9d6ac7902ad6f2dc0f1344912ccf70ab0ab2e4d307cad613e9984f84fb1216673aba6090a0b30b32144cb8a0c329c31cb36743da4c87c83d132ce86766469464899167624192538ab674d30cf1860f90f59d0ff0fb124166638e2c485993257827d5d01b4c32842ba61ace63826e508b3174b930495)))
(br 192
(k 7 10 0x7d8c4a66336d8b2637e1af6fd891931b531ac4b1eb3a960b5b16de94b0ff3963ac8ab362fe22a3ad9d5cc4dc15e679fe2f659d890c49b337431c9b982bfb5eae85bc16a67892608579e221530430427c6b2ce285892e40b3b4a8a8c499e1426092a19b0a1624c12146545acc10992bca531d57)
(k 7 12 0x19957c6356d0dd1d6ae831c3dd8d0fb6656d07a98eab83dc558ff1d6e581a48d0f50d24a832e7b8d35bceb16733a55ccf6f459c34c57b368a86adbf0d14eccb81a2dfba2ce827657b165bd7b0d31ba0c76fc55cb73057f0142de9eae087bb1ab3b5eaeb120bfb260f16c41ead8b1ab3a961156c41663d5ab63437e52b321954556b08ab32bfabe1892e43d49b9730b96bccf04a8c11a5150f516f624eb57571))))
(br 110
(br 176
(br 89
(k 6 9 0x9f26426430e3dd5d18729c9503c93e09127d870993dd3715c3ec2455d05294e57427c488a519d990685452a64fb0e1a20fe27ca72ba7b90213e0915bd991ee13e06d27c91304ab)
(br 98
(k 5 7 0x5ac0f96c49f6046d0a70af2ac2dc8118127d150b713729c1a448864b024a8245a127d5d)
(br 125
(k 3 5 0x14a27c61cd130c2bcc9)
(br 179
(k 7 11 0x2bc950f70b734c30c9f1dc5acae827cc31e43051520c774ca8b9b3a60464c53dcb1956ac6549bb42d28b9aba454a70b70c32bc30a6193e74861c69826e4a98627cc1192538608d32ac24445450461cf913ea291234a29ca7941564af11c30e574c10a716e1872ba4f982e98294b73dc6b)
(k 6 9 0x1d434cf919930e4f8a28cc86126455c1e545294b70ff12a11539a4c8abb4257c9f30461c104a29322941452dcd115d27cc162c2943040e63fda50ff63caf254145264b718230a454c327ce9)))))
(br 172
(br 96
(k 6 9 0x4ec1143fcaf59c3fca11920b3986538af2641427f8731674cc30255a9e07fb3a4a91509b8ead0aba4f82441fd6b2acb30c4aba166298a2aae0ab1d43fc95694d1)
(k 7 14 0x14530caf25430ca11950d4ae65fcc28504b719d9917f3dc2dcd306557f514af15d0fb145352ae8a2b9a18633b322fe7b8d29a628a57b8a4c826eb9aae34c5acb997f3323fcaf3a4282508e90a10f735638b0239a50474850b02de82bd67057966bf8bf97314c1325b8af55d450cc932069afe4098a3522aeb38579424aaba1ee28a578579d23c6102cd90b265a56743fc1325ba6e16616e559ee1a5282b78ff2bc16f264ab34d89))
(br 160
(k 6 8 0x598f519505d2845537a0dc99334223499675451892da67433ab9b32059a8a5b4993dc16e4084c9566987a8b32bd5d)
(br 192
(br 162
(k 7 11 0x2a44a812aae86988f8fb2356d714326b58166f9bd22d6d48a57043426a4490a22942eadaf69320265ed175c105d0c9a3e59c6891ab69820952bc32c47cb70c325499061c9f2cc4a8a91742feb58ab987296b684f8b5b82b38e613712aae9532ce7f8b98a98a669428ebf8b3a3e5bd8b2ad9d)
(k 6 11 0x30454ca59fe050b36a786997354c1326c5ed52cab15f0a762ca78a594f33229ea995622212414b6848885af68c59472a6704b6876459dbf6745b74454cf53fc0b73fc39b56157675a14dd5d))
(k 6 11 0x14b31e31e4f8b309157419354d990cd9a962c2bccca962ce2fe59d4b3fc14f35e3d45bdd1244c11ee9b82859b2d65bd5357589)))))
(br 174
(br 70
(br 103
(k 6 10 0xc1030c954dc624ff604182584ff0a71066185b85b9824d8b38ce84fac28f95ea2857827c40ac2a28bc8791a62c257ae213e6086acd0ac22e2625790b0bb22e2624c10c13ac8a88a4dc952e46646984f95e30491)
(br 96
(k 7 10 0x17105b8e24dd89145172bc8515790b6972c4b4226e3fc11f2bc9d936a284b859c9734c18922a22af2579724a81fe2fada312604b692233aa2831425c2f5e4315372e428a18a558125d905f12e298a12e5790ab1c51505c88a1961cc713ac9f)
(k 7 9 0x352c3ac2153624b08585871611e469b762d8514b08b0bce578e20cb18a348255c52c2a2825d870952fe584790a716e698c49612bcb95e42542e49f0c512a37a6849f61c5bc2e5a505c96e2d8584b928abc9a618a2dc2dd893dceb)))
(br 54
(k 7 12 0x31d890c52dab083d4a11660a15c41eadf93b625cd1815843d417b624f52b2e681422cd9f31d6d2c2d09820955645cd6d1412ae0de14253b127a848827cc13d4584585a9255a1059d895642f61843792a4882cd893d5af33c186c38b082a6b0b52c39991e4698389610711664a8b79612d4af454166b6860aae0b527c548b36240c529c5992a30e5b4b5584eb)
(br 46
(br 117
(k 6 9 0x18a18a4a8604c5b3a12ab0b0e095584dd8f534c25428a2b220b7a2e2ec96a16e628764b50b3255613dc186518c094e0951c47a93e2ccc1)
(k 7 11 0x186ce96133218a3c8f7031cab54c2fecc816aaf966c08348b95e4e7059c5098e3fc564e7254c3027c4c8e60a127cb93140e64f85b5812b2488b92140c72445c93e063a8ace96130c95684c1034c570c31812e4835cc0c12445c90a0d114e488b91671a66192ad0834c9517b244a98508d30952d4c36bccf1530ab39c304690950c50a298d34c955e41e4609666183049524515))
(br 117
(k 5 7 0x950b705a99e4a85a93e698629f504c96a2542cc857640952d5d9584f7)
(k 7 10 0x2546189b67424427c9558413e7d82559d04f92ab08f2c38102b098a1321724f92a57857d7b16a16a16ad595e0b3a9e11e5a92a698579ee0378c32cc5c92a06189f6ac952bc1864a9a6d099e12a16a2042dcb92cc1725a82cc9b2549f0ac9795bc23c5c82cd4527cb51891664a8b79610b093e4a81d44a91e2e4b56acaf0b709527c39c39db313e1664a8ce2c217227cb50c48675e427cb3254af61c254dd8c499218a09b51430cb92557934d15)))))
(br 182
(br 54
(br 204
(k 7 9 0x2a6854b8861ca558422a628b34442ae888ab94b6241863eca5585cd0c51932bc192538a1624b08c98a9b7a608c22a655c30c30d890c91eab8a96d88858850c398b23c7d861d811821660517041d624a12942aef69893d499)
(k 7 10 0x16618a698c2b0e2b26c40d32ad6f30ec4b7a2e26ac324d318961c34c5858772515053c9f2ac7f8de862b9214b64d8931c53c3fd4b2bc5bcab823cc954c3055f2e652cd307cac214258478a9e1e2a5b0ec0855ccb29e10455dbd0a59fed58e49710f92acd314f2961532cd413dc53c6254b61d8d))
(br 70
(br 124
(k 6 9 0xce86e5bb216c68c69990a9a2ad8af205b9321cd450a2b3a15e2dc9923c16e4c8a58a7a1660956c0855953624216c088ab3211e216c58fb51561)
(br 79
(k 7 10 0xb38cf1990c315e678a5999157296a2982d0852d871ee16a578664b71962e4eb0af2e61455e54b33c54ca5852d790a5af249a8a14526599305931810c166466455c556f415e52d812d42e2d88a0a22c6b0a312584285bb05a8a309e578c49826ec7114f0c11672bc2f1891c58f1933622a6889895e515)
(k 6 10 0x57ca59450ff28ac998206b304cf0c2abe0cc96e2ab0e2fe52ccc9a614a2c26785e5112c28a95e40864ca51894546782e5bf1895c4508338d36ec29eb898963c5b0a5145684284c4a2abc82dceb3d4a9)))
(br 96
(k 7 13 0xe62ac16f54c2954b5e4c70598a53426e5711a1326bca8a2f228a6f54f19f55caf973067d5730e5cc6855f7a455db90a29f530ea795f5e57f1792ae08f93e7a97953cb9853de90b3724bcabe3d854c7c9ea30e598d0af2a5b0208aaf20aa1535e515284a5052a2a628858c9af20c7196998bc94e4f8b321599)
(k 6 9 0x30c33d6b0bc98a1865c5a130aaf8b09990b30a09d64287596a1f26743325ca22332b094a2ab0e1721d61328a98a0b93ac85023ce6b1e7596a69814164c75966428514eb2d43e40c6af2c9a96ce961294f7))))
(br 198
(br 188
(k 7 10 0x22a0af3e57f326e28c7b3a172af83fd89069b3ecd8579450dfb527bb1e1853fd5f52c2e4a28b59ee28a4c8b7833cb934cc39d20d316b3dd816c45bd8953c0ecacece9d63b22be315bf316c28c5b26316352cc9871eecb834c7bb02d88514df85cb166998745553)
(k 6 11 0x1d63d4da8b38fb15368c1ee7cad6ce82445cb0aa083c55729e5143a46ad670b3b7ab58a583ddaf53d8933c29e5b8a78c4986b39d604dca5ae6ab8255bd53ccf05ba9e75b9a0f126eabb3a29637a6ad5761571))
(k 7 9 0x16a6f4cc8afb4a29616aa9854d8107cabeeab320faabea5b4abc81e2b3a96061b329b8665813c5575c4352cc860b021f2155d50295532aec096a06894a352c398151c3325298155da55842deab8c9ad616b33c7590b0c5b0eb9ace1933caa9832d0b0b599b6957359d790344cf0d1305af08918733252868982c98d5860b0ed08698664791a65b8c10a72bcf958545))))))))
(br 120
(br 103
(br 172
(br 118
(k 7 12 0x87326674ba8b38a116764c32eed9a30f2ce8ce9cd29ebab1e09b284c98b787967426eed94f5d5a70b508b28428465c3cb3a17a024b2e5e942baba26181728f85c9962f5755045ac2dac8985304142b79990c11e426cc96740c11e464b3a3b214668b5ebaaa601f5ab5d42966bc8b2d421cc128422c6bd750508ea609722ae16755c3308f866378750a733234cba8ae0b922c7b32589)
(br 182
(k 6 9 0xb5326e49710abaea282deb3a0bd28442c853042845a8285df2e25e80ba5a942608920508ba608b0ae25c852d8914b54cc9)
(br 158
(k 6 8 0x674e70858e7674d10b7b3a55cc30b50b542d950658a130432ec795e0b57d4c317b3523025eca139d6b0e72e667541)
(k 7 12 0x14f14f39ca99412d61716a4c2aea12a17b6940fc63cc0982d7a9e2f6b583f85092acab1216f6542eac7a9e5cc37aa794b0c7b4a7556f0c12e2ba91616b5ec5c5756a43dc0b5af6c28e2608b88c15d4a1734142738b5aa65042d6505753a454cc9674674e29ab0a09020c250aea11630c40853c95184af015e1fb7a5d54f17159c54ca0b0a248e29ab1d15c4b9634bd))))
(br 196
(br 171
(k 6 10 0x34a0891d246b3a15e34c34cbd634304699da33a5f5610c105ab26615711da16a6340da43871744c7952076ba263ca91a24485e8af08534cc95b403e9523a4a12ce5f4bd01f4a92845b5673b575)
(k 7 13 0x6645acb99610d32e65056f31a0b69825e847ca71360fa508285af2e46148907d324ed5d5530614ed5d46bc3b4b8b6233aa0ace182196688b386087d3441fcb8a82167142539da54821ced2e419676992b6a960d4ae2305750614c15d428431ed88c72a43022b8c08f6648b95c5bd1811a60c9644c288fb9aba9da02e5b56f5712eac687247d2c2be8c68ed99339c2e25c9a60c96054b5b54f))
(br 100
(k 6 9 0xb08b381a66056b1a2c9aae18139aba86584595e1b42ea418d32f57d2daa7a162da03e97aba8294bd0da1a9674ba8fa2156d6040971f4cb0c9b025d4bd58553)
(br 92
(k 7 12 0x2da609412e209e8ed3058116d3321991992356d0d289bb7e4f8c33b4c11d2b8aae28a5041d953dbd5c450422cc282f54f6f5713a46e427a46ae260ad616b60414f3c673827c53a9e85ae20a0b72a2ada3e8e48a797d6a4c286346a5c514ea7957734bd14b3465ac30aa78e68a7ba261ae217a665413b5750952e212a182f09994f408b6e5451825c56d1ab0be8a55d5712f561)
(br 84
(k 7 11 0xa7b420b6c32b590214f332d08b68c28d487694259d6d5d5b96045d442d6b28e2da5d46346756d344332539daa5863cc309b4327381913a460afadea16352734216d497a3b57553c1a6428c09453042d6b3aea05eaeaa78c686ac7d5f4c33a40fa50b32abae20855b4614b6ad60c691a748afae214b59c2f442b52b6b3a08a59c768bd5d541)
(k 6 10 0x3b445ada2ea14a08432aabb42b08a58508c717aabae22ea15328adcac205e9ce42c7d14530d715ac05794a3eafa08d15e305bd2c2182584284ef8c15c5752f54f18d0b0b5608b0fab89612bc1f459c815d4bd504e9))))))
(br 104
(br 96
(k 7 9 0xcb47c971713122ceac98e76814a4b8c31ceac97a0e75653d16d059c59adadc9720b38b352d6d62418e30c2149f3b42153d0c483f9864c97aacb4213d3725c85982cd6d2f45b4ed624214ba82156718a7685997a21627d3d56593)
(k 7 11 0xc383f88f5d42eab698e30211a5d5610ce91a0a08ba235a95b4a90baac25c98909e90a1f45d4bd13d17acaab20b0b522a6c691a2a62ea675611530b7b4aa08b7ad6ac97a19233a296c08a9ac2296b8b52296c48baab2b686486ad415653d64cb3))
(br 105
(br 96
(k 7 10 0x5c8a71ce17a26614e2e56b17d6f0c715318653abe0be89555ca705eb026384389d0b92ace753c11ab682349726d1f06253359c7482b2768f21da63c2289d604a71332623a4564c50999960629dac0aae5390e30c1da3c83c8c08748f217b1e0ed29c8726c9f)
(br 152
(k 6 10 0xc4aea3eafa1560c71f44e95e2ea1960c36ac9eace4c94e6481464294e0fa1895b48d13a5482d6349451f4c70b9a8210b2bc5f4e75ac952e43a43325f47d09f0ba4eaea6285d5d114f2a68582144c95e4e8264af324bd)
(k 7 11 0x31a4689d2e426c62cb39725e85f57105193a6481d2a78b6a96b89612b262811aa28a32bc28c5494e14f12630c7d31cb90635755646583254f2a631a4cd5926c2c2254c72e4bd45429eba8bd04da9e5c823c9914f0e723ca931c31424cb929c11a748132c0ace26cbd27ceb)))
(br 115
(br 99
(k 7 10 0x2bcb53a42d653d752a45d4b91f57d0c10c988b142628920598da609523260851ac2d4c530429e218af1f4b95b4564584304304e9564b50af2c24ccb59729e857dab1d2052ae25c8a793728453c53c5b2162188b5d4069285591d26084188f2bcbd)
(br 98
(k 7 10 0x5042f5610b314a305710d497a5b4182dc8142b6b72bab0217a17aba96d50417a1f4e906513a33a3eaea305712a45c4184b69825842841d6b896d1f42d65993a15e352cb85c47d356be97aba97226616b5d5970b31642cc790710b35d58d057961053c8b125754542d6de98d1d237a6359d16b356186efaeacb97a33a58422c50aea1421b4c15b559)
(k 7 11 0x1f409d21c8b1866082754109d0fa548275412664f97204795225c5707b9523f82748f09d2963f9860570a11fc3ac4f93aac852c7f13a549165e85985145847d22ce90508ae10249840832ece93a5e85edbd5b4590bd3a559025d6164c5ac8f18557cb902eab8afa3e8759155b4235852a4b5)))
(br 101
(br 117
(br 79
(k 7 10 0x4c44c44c4996241da428674591324eab23a42ce3a8312228b31547d0b085b22c15c4992e468e986709961423c551312349d2e4356af84eb861575d4b88b38a58c6acb2e13a0635d4992b2c097a1713a457c605574c42e2a58348a5ae22e5a91713a430418f1dd4b5c58959ca9)
(k 6 9 0xb90a95046184d8b30baabe548fe099166204b521c24ca595f23c1672d41c459abe4982e4cc9161da2a45a8bd5d42ccc1264c7063c7f1593fc18aac842cb83486093218211a4589d2a58109e9823c82a4b523ca7))
(br 118
(k 7 10 0x2b22f45c8628ac97a11627422c63b125ca620bdab2538971592a614b1fc2cea590e7f8c487b2a6539160b94c41325cace63855cc7b022ae31d71131724264b8b322ea29e55d6d62459c59d8516764c64c5edbd17b066d284217b284630990c564c314c9967615810bd94259c5ed311e55927cc1)
(k 6 11 0x5a8a5ae25846746545cae2c682e430d7131228e515311f57d0614690b35c4b90b09866080b9235712c2564af18e0c1564b09165aa7a2ea084478c384c8392aebaa622cc4c4ac893304bd)))
(k 6 8 0xf2ab8d29312bc7d5f43042e22cc6095e5aa7a356047ba23895e14f3ac98aea2d66097a0bd31c4c40b3564b54f4312c9853d754c4bd2bc23c2e64585e8aa5c8b33acc9))))))
(br 96
(br 186
(br 110
(br 172
(k 7 11 0x19730209d574b31a211f29c274e70c7aa64dc9f1452bc2dac7844b0a2661fe225850ff65d9d1372f60122c4dc4e97b26615d2ae9bbd61fe35655d371ab54e012842bc5090b133099b370c9150a11e49f0890f27396e29e0fe2bd6b04f9421425e9da34593)
(k 7 13 0x5f4c28e89455b46c4b082bed5857b06398de8ed2ac1965493ac0898b9214514f28a55b02585b9324514989d20b3192b68a2ac218632c508af1662162ae4e85f5532aed18ababa4f8599920859962bc9910b324a960455cb5a62cc8c18cfade262be8c29312749b83adbd1675b4c08b68b69223aa5f59f1b12fa75b56302c1aa61425f4b38b69973067597b52c302b78c0a6e32e32e68cb5b024c49d55d89))
(br 86
(br 118
(k 7 12 0x21654c51455d811131a2ac854d797ac7515317956455c5ccbcab254dd50ef7ac8b026677ab2658564ff33ca10a797931d670698d63963a81e4c73b2458dc8cbb120f2bcace758ac8ac9961fe32ca10e90e90cb5e475142f58b68bcb02b3b0a2f22f22f21fec4adaa58604b6b12a78302bc8f62dac48bc94f3366249f216ac8564c097a23e314cb025cff33ca154d93)
(br 190
(k 6 9 0x3a41f2c48658c4b0e4cca50e93725cba20c321639db95141f25085c85cb263e4e70c33266983242cccb0b939cb50c91f2d89d6c0830cc933262531)
(br 182
(k 6 11 0xc7166738d373467c39cc75e434e030a12ce0cbb12b39d619e1ab39cd13e5cb069af229c514c34c459c678284e09317ac7c9ce3d659cd361416f32c7385157966d5305158f61d4f0604871929983025ab3660d7952d93)
(br 214
(k 7 12 0x3e5810e71f2bc83e45c8c28f9605795842f231d5f3162f22f2c0ade065b26694179755af63c67cbd9d557dd10c9a8e60cd295f6056153c3e46247facea5853c59cea832dd52e57974461459c7916723e5c859c5999664b02a98c0853daf58545)
(br 206
(k 7 11 0x52cab80e94cc75aa6bcba252854ce48a39531a5790619d66482ad533e5811574c42a6bc8cc8b38d799354d7974460c11659daf0391533241e4b520729d935e5b9514184196b08ff0c9274b50c99fe688738b79d618f74431c75a6ea582d5af0533ad5303a48b6bc6cc77868baa366ec9b964d455e44dc275571795156b052d532d42ae54ccfba2665cd04e8c7ba2d783a4b7b5ea28348e952d794cd59)
(k 4 5 0x1d21426494a18e3fd310248c922c3a4598c928559))))))
(br 94
(k 7 13 0x4c454d790d31ce2f2a983a434942225d12c20ed32c26cd3275590a9992153745791611563fd590d59d0b58a53627b5bd050b12192584bc82f2e8aa652c1bd57624a50639cb6e43ac2f250828579805af625590c71fe98b9a3282f2509d205cd535648b0bcaa609f54c8b7ac1cea7872ceb18ea9b261d23b56732c142638a99fe1522253733c09d27ccb16b26cd36146e452c284b399354d890ff1922cd590a9a964c43fda15e56d)
(br 78
(k 7 10 0x52cb9624b0a0d0a15f42f26991f6b41120a13b55932c2641f2348cb0f926c590b5ab2449a6ce82e5ad01a5796746241a5790bc906ce9d613e2b28f87f85c9de509da658262bc8d214b5e5810ac8d2604ed0cb0f92d64d83accb1362085ad592259d34d851530b09992e42aece9613e41a4aeab20695742e434b5abc9ce0f904210e558930691062fa3b89127d8107715627c3bc5e54f21ce714f0873bd6b34cc5)
(br 118
(br 98
(k 6 9 0x264cb027c6919e5cb7213e32c54865932cc831c3d89b93ecd89ba1610b32c50aa6ac86589f216b88c08a105597209b2e4790b926427ca132d79)
(k 7 14 0x54dd15e4285996044dca98e69c9216142a9850bda168a9b320c313e50ba2112284284448285d93820ec1213e32c50ba25a885875aa642ab2ce8b382e5891673adbd02858921c32c50af21455e43d90b215a10b399647c50847ccb1425a8bc95928a296cc90ac9ada02e49f24c5099e0ab29cd309995713e508558a12e4cb02e4c724c2b2624b92842e4264ff02297954cef18e6596a3020cb285591b585))
(br 54
(k 6 10 0x738cb1421ce4c4294989d23e4c50142e0ab262aba18f192b9864a9614b59c4d8c5167166658c93ac18a329450b5159314ab059952639ce2627ac29ec495964cb3832d6723e5a848831c872a4c534d6d)
(k 7 14 0x199034ab23280eb1642d564b505c80e7285d167559734c505e4cb39c2e45499e1c962cb38a59a15e4d1039cb9604684152c0a661ceb5b323ea29e52d9326221639da15e43ac3485c912ac90a1790c2c080876e5cd0c25c84cce75e4a513304cca7ba2dc99960498862ce75e4a90ab877ad6698499a24c8152998639167394262859cb0b720e72e4e49613e453ca5af23720ab8b2ceb92125592d56d)))))))
(br 174
(br 208
(br 196
(br 172
(k 5 8 0xbd855cd2937804ea86986eb2e3453b5bc336ab85ca763fc6cc3459b4dd67)
(k 7 14 0x4e8738d131c3fd3b06997a3742cecf93764413aeaaf2a784dd6760453c53d910b398e2ce7fa96b685589d14f2f613ab38b3afa32c69826e2f8ca6893e18b5ecb38cb1ec10a284652c215731c7fb361fea5ada27a5b58126474859c9f1672544285089e999296332618284cb1ec753b4124618510599ea4f4cb1a64e86f4157645bd7f4650bca663ac950c0ace9e8998b3869d977f5572f22cd6d234b9))
(k 7 13 0x33d916ec950b327439ac58296ddb16b6b321810d11a6b693210a19e4a88d13a1ced3972bc8b88b6b023a42dac0b3226e142b8833650b2eb786456f28abd9815655704ec33d4b3fc9bb023a2b68738688ff1560499a21c9521a64c91a275451d22e659cc199106ea6e2dea2832ecd93e30cff00b476ba2c0861b063c84dc9f09d30c32eb7a164cc122e660dc91ed3a5596742e408d06891a4cb3abca8a5b561))
(br 215
(br 196
(k 7 15 0x1364dc630a10a1194e90195b132e6e9cd08315ece9521420d12f4ce9327449102f2e88691423a8cf1941ac888a125434c738a78d32549d1da0a12ceab93b4f4b90659de2767f86898e2fa59c32c678c644c7b1790ff19ebeaa62fa5fcbc82f4a922c2a4d139cf50bdb5667433cbd97f55c5b865c264d15bc3fd7b4ec1fe9d84e9d16756756433c738b39ba0a7b16f28dd58459cb093767433c5b826ebf867b16a59576fc9d9674f581)
(br 172
(k 7 11 0xc565c9eb021922e2ec8b797b3a5910d109bb02e887f9972264e857a8a1ba1fecb9131ec59c4dd5f16f6445144eaf228ac19862e60ff66cc1af2a98b89790c70c7356bcae673b3a19d19d26459cd11a4336d596f0d160cc309b9421ab57cb739d7f)
(br 188
(k 7 11 0x3ac9984446992a3149d1da05a8cf1a24aa22e884a8235cd5fc1131cee6bd274419b1a5d11324687393acea8a19b52c9d80d246b5a39d4719b1ce362fa82855f74466c39c2a48d675c505a8eb2e44eb5a4a81a41a4a3ba2ce860da733639dc50b90b091a1ce4e84ed47744690779964cb5a62b0219e6c418ea9b4e28a26c3d8a29ce0c77455367466c7389b5fcf5)
(k 7 11 0xbe85a12a4e84e8cdaaec08abae2031d8b18a7393ab0812a2fa6eb0261953061b02e49920b928af48644d2972515713a439c2fab9aa62442fec888d0254c311ac88bfb9a2e9723361736755f0c8aaebeb0235a54d6101d65cb7e468ab9470a922ce715f302514c35c599))))
(br 138
(k 7 12 0x1720a28abab2638ba1793125c91a7482f64e8b590e998cf0ac9562b24e98a1790d2ac85e55927a748b6952639ce0ab39c2f2b6aa618a4f93d0731564685186b1593149d08f8e925423e4e94e618275810ab1e42756b26c0872f29986796a4684a93d08d3149d2e4d30cc88fb12a986256d0c8ab2a2874ac2398c08a2b32122c48c49915649d060499624312c0992302625592acdd)
(br 117
(br 229
(k 5 8 0x624c08888c497a32c63053ace14e0c64d8b962c39cc533c1cec596753c13778c2cdc962426e584b318d6f)
(br 236
(k 7 10 0x2741672758134c638c58b71975f462567074a8a08d20c62972df8314c71812ce5cb3e6784ed9726e18b2cec0a961ab6043025659d65d733fc302c18e90f51722226042d073916222605bf1a45e5d162c60d6753c5e45e58119934e5c8c5aae2f21321d113a348995e464b020e76ad596755f)
(k 6 9 0x60455d7172419255d7105c86b62c59a22cc8645973022de60465d836755902e59132e7487f9e309bade419661fe4cd670beb2e2fac08e70b38beb92cb98110c70c73af60b933d1362d89)))
(br 222
(br 103
(k 7 10 0x2e5990f4911088aaecc9723258105c8c97640ba5cb922da3d447cc5a8a19155cb96657105edb364426e50863a1639ca9ad618a2bc7fb3aac8cb8beb162facf855dab0d15bc52d8319f724172418af7f44307498e2e5131671fe3163d4b95ed89)
(k 7 11 0xcc854c47dc911f664c96040da5589513a0b394b5b40db04865645b10a309d55d972fa548329d2c48674a9862a6e133674ff2540998eac08629336745919213317c315971a49d19126e0c55bc9d05793317c6044cd9d65cab28559))
(k 7 10 0x4e8a58ab13aecb023a40af1cc64b0209128a4c9662fa324a96643162bc2a6c88da5485ad5714f28c9908f854946d88df96767cabada14f2ac7f8beb6e62d810690af2f4598e92458907f9976746758316b183675910b9b8a0d32ac66cff675810b393b67c4dd5762559))))))
(br 162
(br 176
(k 7 13 0xc8bd2748690c33243e4cc93a1673445584cb32083132688689fe1a255af21ce192c58bc8738b515930c68b5e15927c73b2641831ce91ce5795a0ef12a1ac8f9a64eb3a0c3b162ccb90c3b162ccf916b14761d995b459c564b314f05ac7f2bcc33a4dd)
(br 172
(k 7 13 0x136104449a61a11794ccd32545bc34421626cb509b30c830e72bd791531d55bcb3a66030daf20d791674cceb0d59f35e41ce6dc6ade35e4830539af5e4b595e1ab5e421d674cd932b447c3689d02accb2e4368558c993e4286a1a36442f2db95717932c8fb6a2f2e68ca322326419332b4ed0735b95cc69459cf6b6ac08274254d16f4e6b222662fe5bd6b674dd)
(br 184
(k 6 11 0xd295a34afe87ab7a37abface5ac3421d2e68daab9da055cc33a46512a0f55e49d1a52ce326b58418af2ceab95abe864839dc52e41da648b95ac55d991a12d61b159d935e56d)
(br 188
(br 182
(k 6 9 0x1de659ce0992d44c4d08d089964c8534c326348eb19e18b24c6589b34c37e62c9319d152d09a2468306a98f99532cecd8a7b0e19b362c0a96c99da1ce2d6fa83254b2fe5ad311811522d6136e88d20ab54cc964cad)
(k 7 13 0x4cc34c689326c5530b99a2b381fe4396b0d796b2de638ab20c64cb5a66a9820c57ae642d672b436e5bcb5aa617334d6727434c73853d6f2ce5acad5f411f66ca9ade0d5b3654c830cb2643d468441b6a695dd59c342b3afe19b21654d935aced))
(k 7 11 0xa39835ac2aeb58b90b5839172dc83759d265995b42fab386e97d0dd6756b0769ad59c18e2e56d55c1a656830d313b46e8c99521312b44c4679da5cad6dc8a985980ff5f4dd2659d5b41dea9ad6cc82ac0ef1acd32759d0059c957a459674d32757d05a9a61b4674b38b32356d3e581)))))
(br 192
(br 172
(br 206
(k 7 15 0x322b78a9ace1831a43ac31c3d6941ce3c8284750ba3e42bcc974439c648f9584b50558c998eda90a03dc6910a56baa2c212a3242d2d4615a52f42d418a324b5744da9da0758b5266628f90c71864cc6939c57c3ad6f29654cd3275790dd2c22f25bd530e71ba58447c5ccef54c2b56f2742dea99fed181ce5aac231c214d295605b9f264cd317f0d264c7c9ce1666e93a34a1ba5587393a7b8768dd1853263e49d6640b5274c516f16f645336f56b)
(k 6 9 0x1b51676149996b09b90b13739ca9ad6ee86488f93a6941b4d28a993ac282a6b5b0af69da0b36d42665ab0a382344dd05cace13a322509ba16776469db76142a65098a76b7a2ce68c216b38b35ad3d))
(br 188
(br 182
(k 6 7 0x296296336a9b260b952da114b0c754c52d930b96861d0c93360cdb8aa9a9e38a264a998352cb5039cad31c35a6995f54d15)
(br 214
(k 7 12 0x584a98850991f25a82d4b907cb4a1923e4b5584694584ab0b510a10a348758d3324c711f2622c30e972a78b3a960af98e42888961172c282e4d31ce8aaa65682a64cb3a5846485a91109d9d1614691613e4e70b518e1f2b08b5839daf2d6b0a9e2cea58b5931069132c2aa66993a2be5ac2cea583249d09d61553674ed)
(k 7 13 0xa986385a8ff1560f92d4ad0e72f439c9d58466c3ac999d5214266558c74543244447c8c90b4b50ab3aa3a22647c96a468da96113311557dd12f418e4286496a768758e70b3abe18edf88704c98e4ccef34c9d54c1f50a12f4c757c54d6752d9d)))
(br 176
(k 7 11 0x2a63756b15361c61c68d5716723ea7b121892d4326b5839daf04ab5ec4a9e4e8c48739672b57d06e58518964cb522ab681ada32d69e9720d68925a82b45b48d2e4cf0ab19d2b4b69a22da2ae2fe6285a8ab6748d14f0c55f431434b3a4e9a67c813a4d96723e69833c65ace2cceb1a50abb12238b3374c9)
(br 184
(k 7 12 0x1bd2da16b1b41cedeadabe81336749d09d18476aae16d4cc76a96cc89996d37a09998eb6a9637a5b54f624a906154f0c4a9e18aabb7a76829e629b57244c4ad5f41da14f2aec4999235bd0c491a5a88585d1932b4855b426659d4b4f4b90758d20768f6ab85b47b53d890d342c23e698eb30cc9)
(br 158
(k 6 10 0xd10d131c3749d6242665acc716b274c903442d16b1ac19e35ace1af39ca11a54c5892e5570648ab05a9da4ccb95b40d10c71925e9c16fd8959d4b)
(br 92
(k 7 11 0x6881cea5bda294550345bd54c296689ce266cc90a19e39c30abfb720f652dc92d429ebf8a9ad6068b7a85aae37a4542d6e296a7e42d4b59576e4f90ab9861a6998454d32659914f087166a5b12468262dc868a1d624850cf10a39cb387ca3e5a95a0468aadc852c830aa10e46b1210b19edc9892d4ed)
(k 7 11 0x2497d0d36641a627c30ce71b4429520a734cf90dd06d16a698f71de64864ca5b120c9b322e6c4aa610a362dea96549fe0ef14767c2a47c877992d885488f99299aa61a21fe1f2cfb0e19299a963062cec88c48f95bc31434d675f54f2ac2cc3b5990d0bda3a2de8215332d6cc87a85ad7d54c26642876b7aa58b3a9ec49520ad34c2cceb324c7)))))))
(k 7 12 0x15918e16d234569720b918e9e855cc72b4e90bc8678bc99646830d6d2b411a2f4cb1cd531591792b26293a09f4cc2d45b4aca66629562a62be5b54b1d20b69422f4491d532634ab217a5e429ebc86195ab6952639ce0ab5b447ca586711121c678a72e430c32d6f31c13a5c94b28c2f2624638b5956b695916b2e53334c16b6246247319914b4c4c4956b68c48ab0b59bd55cc4899b32a9ab20b3a9e5ad59584dd)))))
(br 138
(br 110
(br 87
(k 7 13 0x5182f5a555c1867482fe3c891735590d30b330c9915205ac8b2b4c3324132b6865461932ac84cac23282a4cb05844508b21c9930c30cc91cd450449860c31e40fa6191211f262658658fb30c9927c264b31524e84481b4a117a6486189509d02513a6593e4c8a29892a4ab)
(br 105
(k 6 11 0x152628c308105b2acbd027d8712a1cd530bd20418a9d85bc9f32c9d3ac16d2659909d604604b5ab2998274950b58fa21cab28c2cecd8c30c34ec15a2a429ec09532649f32d45)
(k 7 11 0x3f95a6180e761d450e72754f061ac2af8152658bd23453cc35bcb70a784eadecb827499604166618a79963c94e28a14e4cc6656f29e4e80f2a293207929c35832c994c432e4c9664e9862f49f1531532c216f54ca761c175625531895846247388fb36acad60ab12432c9d3321d66496104e9962a65488f8eb3258917504e932c4ab2ae8658bd15232454d5953cf7)))
(br 105
(br 94
(br 192
(k 6 9 0x2ad530c71cc65828c638cf54c2faba986a784789f14f2b22fa5845b6945f45cb1e04a972c68a9961575790cb1723163bcc5274990638cf54cc9)
(br 84
(k 6 10 0xd48c294b19d575891bf0e762c30ea994b0dfaa6ce8df98b29e52d8d0b95746902e4f987262d5329655af2073aeaa78274e752d71)
(k 7 10 0x31c40932312648648648ac91212a274b9724311871536242fa4caf23242642647d1791a4584634368c99dea9ab22c218c30ca991e17954cc4ad65cb922486742e5a55bc6255d0b8ade172ae8b084a972ec8c6161564449ce153564172c6af22b254d895ac132bc8c96c41531a559159264564c499216b1ccb978461)))
(br 98
(br 169
(k 7 12 0x2b4c685e5752c2b685e4a58c922c9daba09f6043ac44533146bc96177c192c0847cc7932b0827456882063932274410991f43d0ad0ad1e42b4a918119252c9d1a5796743a263d610b5073b5e99862c439ce75af2c38c09591522c28f80fabcb3a9d92a04391e9994704fa6651c5e56f444152369962e60cc6bc8b2ce2ea5857d47cab)
(k 7 10 0x5e4ac82c2ae91a18104cb02be861d8f5b5613e54716116f11a27c27d8f32c30cc9827dc35851f0a9074ae22babcb1615d3a4baafa30e5756139c5745685f4996c462c392e08b5b52beaea099172beac2c0a9e26209f32c444be89abc8674c695e3c82d58f1964448f1333160e92b2408a931c6a49885e4a95b57d39d4b))
(br 100
(k 7 9 0x6049503286192aae82d4cb5b46d0851f230d3d1752ba296ce8ac847a96c4826c853e42648898618e13253aa64e85654b13314518e7d8a58cea8a5385b54b624690df98b5e45e44db3a14eb6aa613b29c53cb7023c7531caf30cad)
(br 116
(br 86
(k 6 9 0x2a65c95916b51454dad034b2a2ce19e4cd535159d15304ca8ace832bc8bc85e55305aaa6585456742ce565450ac8cf26c33cb954d8d1594f45b)
(k 7 12 0x2a65cc9daf24a93d191111276dd8a786255323c0c22684ab9ae1af216b16b664490f2be93d1f412453cb095d1e48d0a292a1b409d92ac4b7628abc8a285b17128a43839d7163c0b5b62645457345c60d5e57d1f42e4b88dd9795748d2a44f42bab08a6152b88b085756115d37a1f25c5955f48f18e3e9590bcafa37605f1e454af2aea8a1864f43e88d2e4b5))
(k 6 10 0xa7ad61894cca28a323c13aa784cd4f2bd8119105156b2bc895cc28a428a28a32bd3b0514264b95e58d00af132c0ac2a2b3a4e8b08b09362ce04ab02a3ac2498b095ebe81744c8c0ac2498af5b4b5)))))
(br 103
(br 116
(k 6 9 0x2bacc81f55d186ba82a4cb29e5e411e548444952e55d22c0ad39c7d0aa07d2e41ceae98a4598e1522b429e568ae2d613eae815a2face0f95f47d53c81056b221864f94f31c31c53c1f23eb92ab8574912542b5452e4af)
(k 7 11 0x2f2499721722a41727c92662822cb529e1720dac4953574c9064aea15954c811725e85848102856d2c25acf7116478ac82b25a902a982c27c9592d457414a27d7954ca923c22c5498e628b08c70a9af25c4a92f4e70bd1721723e423c7c8b605d3e42e452c8f05caae52cc56ac8b2d4ef))
(br 115
(br 98
(k 7 11 0x4eaea1d62bc5f44096ab08b08ae98d157584af05984895a4583e8b095a574af31ce90585d70c727d4f063afe2daeb86397d27d4b0102568f23164e9d60f25a8ba89d04f9167498ea9af2048aea13a09d244ccaea2481224595a574e931c3a4714d595a07f3ac2acc75d5531572dab0ab217d2da9885e8be93a29e55853ccc93a63ae20b6afa4f84fa9e13ea993b5e4a9)
(k 7 11 0x2ba124598a995216161c790998e60f22dc5291e45816ac49b12245745589d050af2a99525e80fa358a1122d585082855d27a1261447d1844895e17d1f42fa3e95e548674a114f64c644645751330d6d59160a7a66bc851d9115c3f95e568a998d2ba116274a10611222ea5082849d0508fa0b656aea24ab215e274a92f4c7))
(br 116
(br 99
(k 7 10 0x911355d1791a55f47d1572b41f455061a962baa98628b532c28ab78b59deb9813ed589a186192baad6ab91626251410aca8b999d18421c5992217321c32cb319236aba17319b7f4871735e42aecb8c30a914b5e59b312be8fa10a2b2132b09712d53d0b53221891844c8d21323d83244c9160ce8aeb7942618a783089a44c9f2b4af)
(k 7 9 0x2b45a96e28a29e514ce95a5742b22056f1729e95e0b608b5bc9701e48b2940fa3c8469165493e15208f16161cef1e454c234ef08f1925b9165a85a86198914f2b2b796123c16a3e8690b561c234c52e416aae8be99b1f5452bccb))
(k 7 10 0x1530692e21fd6f1710a70fc2ea988c08a95e47f53c0d2548c70b315329e9893a4f854c9d15323c11c5b8c711eb78b79590c72645c8bc952a798a0b517a1532d45491eb794f08f2cc2b42b57513a638ab8ab9f229e57cc32dcc9))))))
(br 174
(br 117
(br 84
(br 186
(k 7 10 0x33a33a1a8754e68c56a46d0e73025f4cb9ba16d1816a46d073b121fec09bae583a5911716a4bc8d4b3ad08c88324324c72dcbeb920fa3742aecbb9a2ceb6b121ce6246bc51d4f605a96f431468579055d973758901a4e717d54cc50d89971a4dd605d9)
(br 196
(k 7 12 0x9f1973fca799632433c3fcdd02e5bf2ae65b4226e665d91a11263165bd7d15718368433cc8b6e62d970b79962083fccb20dbd22c32c64859ccb3749d04e99626e1813fccb37411e659927b8678b3bb20bc90a5e9ce19e316a7b0218153c53d872ce1ea4ed6f23cd3)
(k 7 12 0x74b22192cc864823cc91d269b620c9644b6b4e0f55e46fcb8b320d4e58e5872c99604dd0b89d22e2d48b88dfb06ccb7a14165431c2be3fc9d28ac09716a41366ecb897a31474af2d083248519126ed88b8b7a18157cb9b322a62149d0a993e2ce6785e55357cd30c894b604f77659d0e93321ce04f916ccb2eb884dc62c6f13e33d9960557)))
(br 72
(k 7 10 0x1ba17a06d5d4c50bd1ce6eab208f157564c516a7480d3625088a22c2fa92a3b4b902ccbd18a375590478baab2628b53a434c4a9870cf0cf34c34c67c22288698cf7d4b972c31417a30cdd264314e907398e33c30cd9847b0e254d32e5a1)
(br 90
(br 222
(k 6 9 0x2cc5f0cb23d6f1570b718ec0a9e2a624c54cc533cc90613a4444312ab91139224861034ccf3241f4c5604b9)
(br 236
(k 6 10 0xa293228a6485e84c89a306625e1362192312f093a3dc315751241d2564254b934c324f7184314314d30ba98a5c8254cf0cf62432cc332581)
(k 7 13 0xb90b9624ac8e906492a20418aba8b6b0e3dc3a462bc2248ac8ac84ab13168c216626433cc9604510599923a46d03eb125e42f412a5c862e49b10c960411e64834c951025c86793d0c91f462833c1ac4e98e4a8648fa315e11245645c8625590e72e62d18418a34c9907b8f664b02288564e689526433cc91b5af)))
(k 7 12 0x1812e40d32f4124c5564166658bc874cba9fec0840b3211e6998a04fb325b830d8129608132d992ccdd26429e29eb098a0ed1ec5e54b0c49fed98598b098a18a7b4e9862e481fe628f61fed984188d18aa5b0208f3d462b32658b7816ec092a37a7646153c16f584c523cd32e411e638c0847ade30cb73249d))))
(br 103
(br 123
(k 5 7 0x7b2a664839d59189325af2d43123e854ce714b2a6c4b5617b3322047d6743fc28d37604a9)
(br 105
(k 7 10 0xa93220a999218a5c96a3922ae2aeb99676aca38b38a711eb7952de8314186439452e4910b91366ec31c5c862ba26ec870628d629c59c8f42c28e639455e4a9684153214b902cea7b12514b9244314314b92d43024385caf208b2be7391e1925e49b2a5af)
(br 222
(k 6 9 0x429922e42e41811f4c9076b025c9162bc1f4b8862d710c511165d812e418aba8c18e8b02ceab23c96a33a0c5675990769720b339c7d0d48fa3c85c5cd1a96746256d155750e72bca9)
(k 7 11 0x15752cb50635bf20d7b1912f60e211e2682f0791922581da248852e46b2d48b028c4769c45b321d22e43243145c8c922c1ce498a11e4b502a8b97643146d2a5750a908e186bd94f045b165cc57d7b39caf0ac8e90af1753b4a29724883b43eb3a6641da4887697217b39c7d074b3a2a86057907d674795d43a4af2a5a1))))
(k 7 12 0xaf98a18a2a4e90e718658488839c9122c0fa54aea6886284689b952689ee1323241755ed591813322feac9331595ec9902cd816a45d4ceab2628579924e8b582744cb3acb865b3219b2a64c999192c08b599f1460ff6c46057d5ed892a41812dc5793214e2bc18a4f8af684d79222b20ccafa1e5a10b7102d79324e8e5816ea289d0b7664996045bc3424c95609955c9d624a934cdd)))
(br 162
(br 99
(br 117
(k 6 13 0x29e479672ae568b985c8569527a80a9a62ecaf23c8b51726582e456ae615a13a5c996ba8ac8548b9605573b41522d57d0a7aae569d215753c5e4ab8f55bcc9)
(k 7 12 0x15e569d21795d41ceba95a68868b425982b40c4a793a64810a648992b40ae20c791322e4cb3b42e4548b98e72ae569d29883242a4e90dabe81a221c850da64ada1ab0b393117364d752147a8f22f22142e4f534c05f2cea08c329e7495e5682a5412a655c16d5d4b5a821724f9261922e4f53b4cf))
(br 123
(k 6 9 0x53c738b5a761265384699e053ab22944c8c08b0b3223e22c5acb35649d32cdd06e966091375591a15e41227384696a08d39cb33e4d105d49d37432c2b24e9ba3d84e84e95e15e9d9f218f2de2de37467aea5accb54cc9)
(br 105
(br 110
(k 7 12 0x5393e04f8ae3b8cb131134b701dc9f15caf2641865ad611812c2cc827c5b216ac95a0ab09942c439862bc9102bc9966447d5913b09f47c579861613e42b2448995ac584ac9025b93a2ea5b43c96b0871a26ecbaa821b909f3e46e47cace13aa796e13327c42c3994e274cb604a9)
(br 103
(k 7 11 0xac92210215964c9f1e41da2488909887e186d58f214f1da4092274853c504f52b423429e5048112a569221f2764b684095a429721121b4768a995a03eaa65690a64815e3eafa2f2186c6861afa5681861c9311f21865f4ad3a4b905e58b08faf2ba95a7688580ae4d90aa99925484783e88d2e42141f4af29c29c56430d792b4ed057a160ad21553324b5)
(br 117
(k 6 9 0x26616a53864ca754ca585847a9722ae0be4993328e5b83e4b50ab9ea5c94ea786584a8be29e32c9d91e0f523c3e44ab0253ade05bc7916ec98619d25682e88513612676815a42ade24ce92d49f)
(br 152
(k 7 10 0x59dab1f57d09904f8c316e3caf22161222a4b73a4ad09d2ea31a428d587915231a2d61e454afa569d25c8df9ab2f21b4768448a98951165395a0af2b48504c94e1b40c32bc5706d29cad2a42fa568b5b3a3565e575274c9)
(k 7 12 0x852f258414eb385bd8b2662e899057acebc815eb78f20f226581584b51b50b396ace82dcd115212a674b55e58d07d16b19d2d5795f42ea5c8a905784c85385d5d5810b79736056172c2bc675792c231a2fe2bdab605932d56d04c9756042e67a581332b08bc9d91325d58d1755f45d41811f4af584be85e4852c2ce9921812540912545d1322de2def0851cb78f2265815859d2d49d)))))
(k 7 13 0x4ec7387393a13255c2f245813ebc8f24285e53127413e4e97211e204b53b40b51532a47d5f4e90a516716e27c990b7ac24b8599990b35649d14f28214f69cb9b02549ba658ab96d13a0b3152b787730cc901527694eb385e5672b2ce8b8aae5841923a5712b21675c4acb2667410a5c8bc8ed2a423cc596a1722d4830b51b5ab22c172458ab952076ae6ab9611e5990b915a28227c7c8e708b32cb514119639ca90ad0a90a909f1e4ad3b4855d4cf))))
(br 90
(br 192
(br 117
(br 100
(k 6 9 0x8f10a12623cb90499165981bd1f49d53c32cc31f25b8166498a997132c8f3dc29e45860dc50b21ed8908f172214f90cb54ccf)
(k 7 11 0x1595846b116122ba85b85b8dea781864aaa6186a585ba9e4798a0e754c2a46288897205e92aa9b564580fa314a9172458568ed1e5750c53dccf04e97156431c990c72e426430d712a42a647853cd69531e4c73b42a4bd32c0b23e55918d0513b413ea984a8c7315590be91e16f35a5f561274f91e431c3789f07c8822448f26427c52c132628ed54c8f1bb10e5e4c72a4126478cf14e17d2daba8be96d584c52e4d3))
(br 105
(k 7 12 0x6157517906492aa3ac2023d471e44cac21535d40fa2885784228e5bc79132b093ace85c89d19d5658d1a91576742547385395e1ce2bca9b56b0afa08f6740c9296e599323c67cb961c2bca994b2ad6d0f907cafa54885953324111314a9192438739861f24881dabc8f20a9b56628a72a42163e9926385789eb660f95f45693d254325712e4cf)
(k 7 11 0x2bc22cba9a22941726ac5e9cec2839cad1da172564b685c94e085325910bca96192a99596ac8b16d0b907d3248b0bc8a7674be8499da3caea2bccf0cb1370a954cb30b33e407d23d371fe2a6658bd33c1221f48f17a32c3e42da7cac209e916478b34dcd10af04faa62d6ac96607c9591f48f33cc539cf7)))
(br 117
(br 118
(k 5 8 0x2cea581acad2146242b48555c5e8132205793c22484cb621fe14ea98a09022a6504c71e4cb)
(k 7 11 0x504cf0cf55c2f2628e932c88831ea795f314e70beabe0c931ccf1613fc584584ad157634be8a6d985e4c90b6932d88748f924418a4e87395a3c85e4c916d04791218b6205eb4a55d592440e754cc5a825e4a90f41f4654b6834c910c91f23cab25682b23c9963e45e43c9924e8a6ce82a6bc96123c39c4f80a95e4c539c8f34c21c2826291e6584448f325870cb189186648152619961522e4e7314614325b1073b3a614a92f571))
(k 7 12 0x1d215a688a50e71d2c285c8769520fa6485c8c922c578be8345ab14e568ab9da3c99e0ce9ce0e772c268dab68184ac98a122ce93a15a6b45e4e787d5ac1f476aa62e2b082a4c531c30c17a1e8ed24437a628bd1f48f0738ad5c4b933cd30478b32f42a4cb0658b32a426cf931439c0fa5eb7a0a919e56854d9d1921224497ac98569f26884d8cf34cf7)))
(br 99
(br 169
(k 6 9 0x1fe29439c748ed1662958505e98d14f14c3247f7245e45e4bd1d23259d053b0223c649da75839c29cbd07d14d9d0fe2ae0b923cbd3b4cf)
(k 7 10 0x769c9332142bc85c4b71421335f4e751c1ab2f27fb662f2cd81426a5a75fc344ff5b466c345d1073af61d265b321716a439ca169c5fd7d57d4b03ad7d2da888744c30ad2dac4b0215a2f42e2629d60e6644a518133ce753c3a4768a506486f57ca784e93e758a78c31376248588594e678c48192cbb12c59994c557))
(br 123
(k 7 13 0x374688bca6e30e4cd8b2fa0d13fd6d52c2d6c481ba4eb121a25ace762c9b8c0adea7868839cc517ad88658375330e71bc4cda7146628d119219d0e41926e94214ec597ac08658569a216732cc911f18d59c2ad8b2f5890bd1850e73acad5e553)
(br 105
(k 7 12 0x30ab785e56f1ce2fa7ca8e1d61d6738cf039c9d3ac302c8ad659d8b0c59b359cb5839c5c99e3ad715f41f21d65bb02b7a9e26633ccc84ccc6ace2feb6b1618d266b38738f957d7d52c0e762451c675336040f9675812d6b78ceafa4e85689d0ad6cc3ac7c8d2053c3596e59cad634beae25caae0ad2f4047a6651cc539c15a5e93e75814f274c539cf90a70c0b56302b793e6e8bc826cbd23c1365e82f579204ed33d53)
(k 7 11 0xa79062cc31216c29d372f4dd0a785b31e3e854c7711e29e7382fab9898b1a3c94e6285381ce45aa63f8b889d0e954c9f1533fcbd0c78b354c29ca09fe0ff13127c99274dd32c3063e461a9e648368738c90b8a9ebe8fa0478a61fc6514116c648738f2568bc94136603922c7f0c908b4dd712f42b4ab8ab89f2824984d84319722cbd3b4cf)))))))))))
(br 136
(br 117
(br 174
(br 188
(br 167
(k 6 8 0xcb54c5c8b68b6bc610ac09ca2da75454cb6b02ba854d891836ec1f47abaa3066bcd0b02c38af85b8c3ac269d830c734e0c4b8269c7518722ccb54dab)
(br 163
(k 7 11 0xccb061812fc172c09a633c19e698b314da702743eb02385d50384d9664604ddb0edf83fd831a69d9461fe5bc61ce89816bcbb8c38b78eaea85bd130cdb3261d530899320fa5a8921a7604739131d5bf0bdb023945a85bcf52da609161fe35a604d34eccb0cd84e870972d797e18eaf85899e5bcb7)
(br 157
(k 7 11 0x2e4b50b91324e98670830261cb522c61c3c6cfb324e8479826484a83041b49d255810235a76642549d1825c8bdada6c81465bcbf16f18dc302e46706ed385f85f93e5186656f2ddad09316129d810a996129c18277ab601f5778046109f32478d995bc8f34c2de2b6f99a618158426553181274e50d0b662be649cd61c324e68ad9776842ee17e5d866362269321b2408e9664cb)
(br 169
(k 7 11 0x1a61773bc705d51d46bc8b1b15f434c2fc6c8b79a64f8d899d3842ee65c9f78ca30d797703eb821875dca37547506097a13e78c5f0ea32e2dab7b6230eb0b7e1fe57cb787a860b66d79162c26c57d32c3bcf1827d6f1dc24c73b5e35e2df0091609f04e91e4999205d91e499b287830ec08bb3bc3bc638bf21c302698c39461771924c88b32c9f6fda7)
(k 5 8 0x1750ea5f45d4fb94609d1a3312c3860aea7f8d8afa6586fc63abe1cec58af9d5069aee57de35f5bb)))))
(br 204
(br 116
(k 6 7 0x16e5f42fadd8c96f412a6483e9527086e8ab93b5859504589a116174950b32341626784f8be99e228c91f4b9)
(br 89
(k 7 13 0x192c88be93e2be316d7b822fac694115f3e667d3b15f13e2ee4ece12dc1c2cf8b71fe13b67c3e8ad9324f9462fa21ea08b70e103e8cb932a993e51bee15f18d6bd730549fe43dd30e11523648132c2bea58be95f4ec5d5476ec2beb982e4e752c6fd471b317760c13e518b738a3ce67dd35cd3b08b0b995f27d3b0bf6fc60d0f54da7)
(br 197
(k 6 8 0x609523242a62a647bc6296dd8679b317332e5bc9555d0f0f51533243e84a8c133afb85bc3ea2660c51b76df82985c829c9f2746ec6b0c91f5470cda1e19b5cc9508f15f804c155cb7)
(k 7 12 0xb91922762dcb786ec99192bebca0fae683d49d09d1824c87949d18264b221723641f4c95b42c41c23d5912a45c82dc9d32416e276b797d794192beb9a19215f19e6492a0b9274ec9b10c969de50a99527ab2217213a6c854c9d3256123daf0274bf1866e84e98205b93ad39bb3642344e9521ba1c25481965d8b72ea4e9923e86086095213a6c81047093a1f4c923d9d))))
(br 196
(br 169
(k 6 9 0x2b6ba8ceade0c8b16ba96f1d45d4b791635e2dae69b74ec33a69d832de8787389f1a60c12241f5c1324324db975316197325e328c0deb2ed7b2235665d8b55c1820fa3d5af23c598e932d7d)
(k 7 11 0xb68c718318e21e73b163161ce0c70c12e57733dc15f459c4e8c5967744d29fe18b52c3063dade0ff32c5bacea08704c5899b4e73830eddac218269c638a596723ccf047b4e584c596ec1a9e036647b82be96d023cc36bd610bb62d7707a8b95f407ab66be91ed78998d09ab34d8b39d5716d07482da6191e36bc66856f1cd2ce0fa3d42de5edbd1ea4e85bcd32e5915f42ce6c861cb332cff05bb5e1863a46c9ca2ce5bcd35853b))
(br 116
(k 6 8 0xb92dd8b2ce0fa0fa38436454972e699d5c42e416ac39c20e1674d08f0b2af483859d1a16947a41226ebc2cabf2b085c81baca9627287f83247d654184e11bd3925c96a04a972b797d0a99c2438b32a591)
(br 108
(k 7 10 0x5c5e51ba734172d098158409d24541674604329cd33a181394684ceb0eb091e1cd0a9b02ceb161a608f244e515361d612cc1873ca48b3a166b6809f62c9d3743fc5cd536743047f859972b6b020a5b3a4e82cda72e5717a465413a6e87f953674b0b0235639a698c12e5d9)
(br 100
(k 7 11 0x5c8a9030dbb644b085bb163025859d274274c599d0f539ab8834ecdb0655c306b7a760fa22c548c117533a4eaa6c88184c093ab091e1811165a83e9520c7604c12cc15362d811711612a6c0b560b76044782dc8f2ced593a15b2e6c88bbae20a393aceb026987a97117d08f16663823cb354d81305d9)
(k 6 10 0x738ea244f517434c254e12745e81a6186ddb22584c593a3e81f4b51910d3b225847d12a4e8c102a6d39576449d3d48f07ab1634e51d7103055369d910bd584b3)))))))
(br 186
(br 96
(k 7 12 0x8a0d34349d0bd1ba648192d8859dcb2656d30a0b38bab690d1722da374c9644435716e460c4345ab4639ac38c287b0b97345b4c94cc73430d6d52c54cd184e813a479a6c78c94cd570738c363c30c324cf60c2ce64aa6a7b122a62a6d88ce90d05985d5b44e8dd54c62c3750d55c1fec997d52d336642141967f8c70522646494a0f226433c8543429654c69a1a0d21659d274296cd8b6aa616d54cc92f579)
(br 84
(k 6 10 0xff29e54c678d31f419e428d4867b223ea1a061aa63fc67423cdeb9abe8fa33a4e9ca18e1862e2a794133c28e26c5cb026982dab39311b42bea59532ec52ca7ae26597a019ed391ebe8fa17e31cbd07d274c9)
(br 90
(k 6 10 0x1f416f34c7d0c31162e23c85885c8bf54ca59962a669a1a74813ea986048b1811536e47923c33c4b83d93e5c8fa17954cb09fd2fa3525e427c778face93a648868c08249815e49901f44932c639d20c0aa6ce87d324bd)
(k 7 10 0x29e63cb91f4166b6830d9d274c903a47354c664811920ccb02a985f9020b3604c726414f32595053d816a4655992649d37417954cbb0c496f30ca3b2e1922e5812f4166141664b72640c356cc3ada27417674874b32624dd2c417930c0f2bcb3a4e8d69cd13219932c664c31f56d030cb71e430c2dc619d2cc844b126e94a01fec3a9653d81049302bc93214a0f08fa4d8926c4e92f4e5))))
(br 108
(br 182
(k 7 11 0x14f2a6bc8a99613622a65c5bd45434c53cce9ca0c23242a6999661bf53c3954b0c1a96c9af26086487f99352d8760430ea5953052d535e49914b179132a99862be326a9a82c68a99571576fc6eda91572dc3fc5305b9361925f8c221a1bb52ca98b60a527cb3046a9611aa9af25382cc2cd5b18f6753314b61c2342150d5e49906782cd9f19ed48bba1ea595730d99)
(br 184
(k 6 9 0xce98b2b60c34356708696a29d4718d09d181055654b50c09992dd33435571cd0b70bdb5632ade93a15f2e4c11a761c61c6082dda7275814354f)
(br 188
(br 94
(k 5 7 0x18732a29e5c86094b2a6c083fca5172e68a999514a29615f6fc5daa6c0b3a2b614e294c08b954d8d)
(br 78
(k 6 10 0x5842cea792a2b61475bd6166403ada8609a1255811872c252c5bc60d5f53c2be1823d8738c32554f296c0858547296cca1a15376454c530c0bb22a629b322c2504a5b4ace86755f0618656d464d0d33aa986749356d8d)
(k 7 10 0x18d2045b8cf29c09f53d813043849904f8851025c8c3b1a13e30c3054b0c153d812d430417e30ce10556a5871871a53058114b2b6cc92a0c3a9e2b6cc9721821a46b45ccd3c3a5cb02054c996645505bb32528a385a8e554d8167456c294408f187727d536348d)))
(k 6 10 0x17a2bec69990bd19537453c5056f0dd06cd956ad0d55c2bea7859873a1aa3b0ed28435772a6086aee54d8729c55cc30dd5059919519d19d51d870d59874354f60561))))
(br 114
(br 188
(br 76
(k 6 8 0x15368c54d3b0b715328e3dade658196a990e1de23c931472dcd306ecff52ca78478cb54c69467599302b09862da1d25e89d16d1a615323d6f2b4c7)
(br 52
(k 5 9 0xa51812fa04daa657c32b6ac68598a56749d0ff28e54ca78c6a8229e196a995b30cad)
(k 7 12 0x588c694ab687d0a9b62604c68619622946091a0c3664c08588ca2a629454c698c36047d1533322342a6618d296a26b3a332be854c32b6a1c954d9d6349d1c93821963d2dd876302b98ad95369c4c42a69890215f32c5eddb17b0cf32d7334e52b3a5f454ca7854da766429ed3b02b6830d5b0b3b7664d4b0d31a731c294cb54d8d2b4162d49950c68f20c31e599294e9)))
(k 7 11 0x54db115315ac6b2260460433aa9952d486186191a26630cad0cb061b3a62dbb15363c52ca99664cb320cf23c7f854db1153634896256d15319d036962be9d22aec4855ce9312d29810ab9d232a50428ece96d61c9966561))
(br 138
(br 188
(k 7 11 0x18d664be8c6835a6993230d995bc14a658c709d1723022e4d32f41723e8c097d1810cb1863c8664c089a4cb3a4e9c217d6646c43a5995bc27457c5e8af93ace96d604196275ad0bd13ace97d61cc954c6742f4c58726055f40d2d8aa669854dc961c2b433a4e9c22fa5b4c96654b0275ad2dad5839aa99962a630cc961d4f)
(k 6 10 0x153664990b31ba30215322d893325699218154c55d951a70d364c31ee69960675816fc2dd772654761c1723a5ab0b91d2c3a9eb0812a4e95209d2a4bd18d2fa74829e4598e0c35f49d32571))
(br 96
(k 7 10 0x19226454d990a7992c4864d3330e13352ca7847992c4c0a1720da64899b3213352cab94f625bd05c8c49a619354cc94cc33c64864b12a790a061ada59d4b0c308696734c64a66ab839c275c92ae5c8b68a9624186be992a7ae22a659c69c9d09995f06914e2fcd354ca7a1a187274a584d8868af95a3244c96a2be2be64899275536748244c8c90a5b422a6c98d09bb34e29654d93874855b579)
(k 6 9 0x2745c85f4b95c434c1f4b90a9aee4e8e78c31a60b315a4e932ce8a9b1abc8bc8a92f434e4e87445e8b795f2755367428e4e8d5afa3062be64d7907d51d9d5842aebe99d5c4c9)))))))
(br 119
(br 96
(br 188
(k 7 11 0x43c5f4d296a56c2ac4c830d776656d17d2daa786c4d109914631c5c96d34d531ad0c767498864d4f07308d265995b4e50c2a9e2ee6155305aaa61727393a199306a584e85abc613a4c8c554d9d14b2a6296d08a7872aa6c985682b59b54d155b5810bd1a12b62a6c9867c879722e8bd5b5750174d119e4a84e828c5e9a233c9560415667c7f1533425dcc70cb29e54ca33d458ca999f05cb7e5182c6dfb425dcc75b55d)
(k 7 12 0xd16048d15a15a0b512ac891f13aaeb9215a0c315a4556d7a4e682086790a2544e88d5741862356d058c8a91ab685c9812da15b2ee4f9eaae9a64cb321155b43443448513aba89d8a105d9ce33d8b030d9139c9d08f15747c5791aae86c56d062d536c4e5029669b167a86b433c6d3d5910f50c59a648b3a37e4ed6d5740b91742a68797ab6aea44b1216d5d455c30d1f0b68da47aba2da09f2f5750ab10e2f55d33cc9))
(br 114
(br 116
(k 6 7 0xad0fea099e2820ad20463962698124d897a294cb1610b50492f5a915d15a458ada760c8912bb85699e16a2b55b5f4c3)
(br 76
(k 7 10 0x698cb18d16160431a604cb64ca516d0ab186a78618274c343c5f58d16d30263aa68a813ac68634c3185f90cab1ae4ab60c353c16d6c57916d0cb1ecd9b02a9831c21cd301fcbd21ccb08930d535dc31ae489156da90b117703856b0ab5e553454c70b695a0e12b47b056893092a9a2a1d31ccc894a61818e635534542b55b05e55331ca532d99)
(k 7 12 0x2a6c682f56d574ba852ac20b6aea2a60bd575617e4c30b6aea15d54df934c910674910faae8feaeae48a982dabbaa6ba8c88c8adaaeb62c4810a738b118d504cf04ec7f16a68854d772626397616219e5a9a614a1cc7082b56f53c2946796a61856856a1e2b6504a5861aa6c685298e18d4c45bccf14a5a99618131c658a98b106198e52aee1a20a5734c307082ed8d1e5f90a57254b0cb186a7a2a1622846749d4c436e0ad30c6d6355b1a579)))
(br 90
(br 138
(k 7 10 0x4eaa6ce874870870b0e172c0aa6356abafa056b926c4e95c4584c88385711bb644e90d117214b58ce96255d0d30c507d12413a708c5604b909d131172699320a532c20c4c8be8da708604ad0b90ba1f55d3447901f44097207d2e449724d883767e4c33841f4d11e54b05c89d6b4196c3afa3022e43a4c08679724a833cb91f55d53d79)
(k 6 10 0x1a217a274c70ce8fa17d33a3e86d56c1925e97d4c42f4cf34c1ce4b85e94a14a15a6798e2ae54c172ab94b33cd36040915846247d189674d30579a213a6392e1321f45d59d0daad85e47901f48f324d333d5d))
(br 174
(k 7 11 0x5e8b934c0b969cd325c276224b9044b125eab61d22e419956cb934ccf0488b9189324d30ab8c734c970308912f55b27411e4e87d16313a13a1f4b96642a6cc83e97233254c578cb0b91326393abc8c087d0b96241f42a63e97215e4aaf26881a65cb12172bc97a18e18e5884a8ab8cb19e2bc698fa234b93a515)
(br 105
(k 6 10 0x2d663856830c9909d2e413a5c830c492657931403d2b6bc9325e85c9613121812b4b6818b1a1817cca318ebc9a2a985b58d05cada14ea99460264c55e56d31d4b)
(k 7 10 0x5e84316d15a4582e42fa67579264e12741a25182745b4d11cebc81963eafa74a9e0ab1370cb5f4c358cb6a961a22fa624c355caf0ea946065aeebcb1a14617930d7717166432d7d56cb68688be96b3a43a4678d1625570619d213213abe83e862843c996746657d275793841791f45eaea1875e5bf0bd6a4d154cbb))))))
(br 115
(br 108
(br 174
(br 91
(k 5 8 0x5c89d5dc6e8304d303793a5984f8e16642d42cc6f1ab09d34c895854718b53c27557)
(br 135
(k 6 9 0xc358cbc9360c30479864b9720b530c5d936bb8b194b2ae678dd067ac605cb9e6647b0c5a6624c8f52c1265dc8f54cb3)
(k 7 11 0x4e82e48d0b90b97949d1941664e9ba1a52c65d833d412ae698b18e50b5b16999470254b916339e5fd8b1ed4b2cc33c4d8bc85ca660e952d632ec1d2bf8d7a9e55cc316d09d2e409d332dd8f617731c5cafea585fd8b2c2225472cc496fc2c62748f05c9a622a172ad956bc85fc684b9282cc9610cc8daa996631626c19e304b934c35e61d8b1122d63783da962c20924ccb9504b36fc194244dd75475)))
(br 182
(br 204
(k 6 10 0x5cc2cc11e558b3175d31576f41b46e8b91664f852cbb1532cc6f05c8b31ec21e5991e55d1708d35243c11e87aa655cc3)
(k 7 11 0x30eb0bc21532cc54d79061d6362430579395b11630a55e4294b30c9af25c84685990a23cd11a921e6188698955c296bcaa6055972598c51632942c6528529663146d5058d05e46d0bc8ba5c8dd1662e62bca58de99823cd3b42166c9869cab53caba2e30e54cab82f2d4b42a598629633c1664285994a2e8599ba0bcb266088698b3748d34581))
(br 184
(k 5 7 0x2c2a385c981062972abb1a199302a58c99576349d0ada961a22b65a8bb55c0b5352b199e1ab33d8153d0d)
(k 7 11 0x28e332604177505a56749d14f2ae664c0a1a35265455da51413522aecab3235651d813756104d834cb1b4a4b9a20c9a964098a10a29ed292a14f081634b90c989754ca7b025a834a5c92e0a99820b58105ab02694a5674326ad8c9aa6c691a3422a6bb836ab60c114f43c956942a6bbb023026950d052d77326d2b3a29654c52ca9b2656d8d27579))))
(br 84
(br 174
(br 204
(k 6 11 0x186174e125437e609ea055ae659859ab61c261887996172678fa17206d34c6f4cf22a3e86788a9c24a8ad9eac88a5867cc128e8f831c9988b3058b5b422a6f47d1d20cf2b6de84e8a98fa8a9c21ea1ea3f8c73059d)
(k 7 13 0x598c32742b6698fac880faab9e706795b34dbb166c89d20b92542e41a675454c5b6ec21ecbac6153124be8a99a259b7a3e86fc6d3d43a22746502ccc12e49518b05cb764389d1663e8ad9eac88a98a9a3e1a12acb88a5982c5ada15b3fc1a2d0a090e511ae889d62c0fa68a8218d43d5367589))
(br 186
(k 7 12 0x598c499914a608c29813520c12f632d3322e30d9931428464d990a998e2b6ccb520a1186cc9893040bbac654ca7b5262afa3686282ad991a26987f8688cb186a99ca15315e628a98999532ae629a60a9b52197625bd734e55f47d18d2b631a3025aa9619e1a2d58b5ab6ab868853da914f604cc98a63a1a0185813159d054d9d1f4454c56a49d)
(br 182
(k 7 11 0xbe8fa37a1b5a90cd95651c32c34d6b186a9b323226a4296a9b126884cc61b32234568f684686d6f454c19321533186f4b3213352cab94f625813046046c4c0b522a678455ca9b622a6c0b1219e166618a9996cc8cd9473163fc0cb454c6931296c4861b32a991a04988f54c7fb120c354d992b4e5)
(k 6 12 0x63426262afa33a2ae53d7d30581002c94a30470b32a593ace98d19d352664748a79571f13921698a33214f315a90d192a614e11b414f315a92757d45571))))
(br 92
(br 96
(k 7 10 0x54d0f0a9aee6849d6b4be8468344a5059bd23448d6f44cc6890ab6818a148c366410ae68d162431c688a518abc85e4c5275750689561562cc9f0c72842848516a37e3162cd7d0cf66423e618b36441fc5a8d11a733d7925416b21c59b220b36fd6d0cb66434e99869b3e2d5792341bc186638ca1665e4952755d)
(k 7 12 0x1a60b334c5d0d33a41bc2cce127453c988599a62d653c5e4a995734d0d0489664e82687d37a0f2144ec87257131207572579794166698fa09d31c955dc1663eab6ae8262be8fa2b429e55d0d15a0c55dc9d31c15654ca396633cd3604b5))
(br 116
(k 7 11 0x15a061aae9b8d49892c25e5532ec2ae53d37157584af0a798a091142ba9ba2e25698e0478fabe80f26c47d5f5790e49e15f561059a1a11f16632aada1a69aea5a838406187e14ce1374c492263818ec4837561654912c423c2444b98e2faad8709530a998632c1f4d323c122458af31d152d55d)
(br 188
(br 60
(br 96
(k 6 8 0x214f50a505098e42ada0a55d4be87aaba36854cd303faa62a61a9962a6574b69a246866553031c8b199674a52da72830a87aa60b554d9d13114b64d6d604ad)
(br 114
(br 105
(k 5 6 0x27416d2cc732c4262ce8988fa5a869c658b526c0bacc9b115333a5b5811f4ad)
(k 7 12 0x19c9d10f2d44d8ad15d2625dcc716b33c2b45a9a2067274568878b726c4c454c54d1f15343cb331c6342b4c709b2accf0b69366885b89898e23e618a990f17d2a6a79960ab284528d895a6786e0b727429e9995a26c5dc54d0f14747cc703e9420b362cad33c2d45b4ad11a688d6eb816a4d8ad30c09747c47aa665b460732cc21e5599e15d2cc2b4aeb6609b33cab31c85))
(k 6 9 0x2cce10a98af2842ec2ccd32742bcd14545f4a998105dcad91e69915574508674bbb022ba43ccf031aa9b025681f55357515344b5)))
(br 96
(k 7 11 0x1a20342945d4f3ada1a7674ae8d3bcec0a6619d2dac0a1e2c609d674b6b0233a5b5752ba6381816749d0cc19664d330cb43cbd8ce16d454c08beabacf93752c2d68788a93a57443c6d45699331d6d15d5f54f04689d6745d56d19f57547)
(k 6 11 0x1812746c42be43cbb09d06059d2748b31d530af53cc505698e29e579a28a830d150569a25284c44c4d28c25681894a0da14a18962e48568b11421422b498a9e262a3b6215a22a23468c214d1b6a529a21932b4b1604e5)))
(k 7 10 0xb50d134d5d0c589d124488af03e96a68a2a2ea1535d45d41fedfabafc9222ba2baa983757553dc90ab2ae262a9b62728a99570a9ada8a8614489ba5b5750a9b82674674374cebca488ab97f17d53c54d9133a7a854cff5b55d30589))))))
(br 127
(br 114
(br 97
(k 7 11 0xb75bcb38575670dd5bd6117b08f33c2dcdd0c6b7631a4797f056b4a2ecc396ebbac62ee5d46bc3b8a762468cde82b67496aba82b67496a2da44b1215b2da45b9e478b68bdace2ce56cb691edd8878ae91215a26cb519b31ebd86655d2dadeafea5817ebba1e22c2b6458459764784b85505d4a96442fc5696a378de8d7b22c68891bd11215a5a85308b2ec8f6ed53)
(br 93
(k 6 10 0x31a68811ae6af25b4d956c2ea61d6d02ad6d33cbbac658433d5d5045dc68411ebcaeeb18bbaba2622e6bbada0d923c1b24189333d5b52c1b231c3842b5c902b58d3845d2c2dd8f61c24c43655b23d53)
(k 7 11 0x448a93447082955f2c62c6c980f64cb66bf83f96e2c2074b7ebfabaa38304265bb17717964d8d2e63daa66382a47f0b108b23c5e4ae8f6a399e16656c585410a915b365471611891622663da960f236437459932a098e3122c42c6b785a9b22a54133cab)))
(br 108
(k 7 12 0xb1996528528294bd5c54b0b0a1acc8af811a5c8ad8c3061ac65e94aa5852aa6bc9716342442dc9704aaf258d5b0bd12267aba02ab2a604d2ac211a40a36830d536f42a62d9636656d0b39415fc5b89d9a71675fc5b9562da3a4132b1ace658c596d0cf06b1d49d92251aba6e8196ccab60a998d33abb99631aad82eea58a732d71274196ad8cf574e1)
(k 6 10 0x17a1532eca9030cb50b725d7719eae89d84c89d31c2da09f4ccd1b02ba8a3865aa6ae832d4b0cb54d89304dd05e49d31c33c051b5e59a8e2c62743a4dd54cc7574e1)))
(br 105
(br 135
(k 7 12 0xc985e96d5e55302dca962409f54d772cc624dd19eae8c485e49d16f2ad151ba2cc0568f2bc8a958c59858cb595667a8211e0a75ac17e438ce08930c5591e8a84796637553067823d895d5b355ce50bc9862035e49f0c5976225771ba0dd5745757155c2fa19d29c9d0e49815f5611610bf0bb9765bc8f0ceb5e5dca35e55d454574dd54ce1)
(br 137
(k 6 11 0x45c13ebb98f30c2ee658574e127d5f0618ab28c17d5757713e2fa63cc323ccf15d02fc67833d992dd7715b1525e49f574e1059979574e905591a19ebb857431d6d5e4b13954715d1993d541)
(br 112
(k 6 8 0x9f1663741ba578bf03e8b32749f5dc09d1bab0859863b02ae93ea386e86eaba0aeaee67ae2ab8cc8c58beaceb8833acc93a13e598cf5e54b)
(k 7 10 0x14b0b535a28eb5aea091172469b22d6177342205955841baca98e1cd1345a82d51523425c678fa5caba179179575472ae2ba1a4375875040d93754128e0bcaba588678dd504815842bc2c456867b6629830d4b67415a588d2638a581a43e92ebb81f4b7374505312742822824c57f1bc52c1f4b39ba4c4af04d8ad504cf2ace5))))
(br 103
(k 7 11 0x14b29e5e8b505e47938425453c913a55d182189186a782e57b2c6a08a0b1a66417a5caba1992c6ae9c26c8ae97926e060aee4798e19733e11eb1979624c795609b0f6bb855962a3852cab1370912acb10d594b376478c79965acc353ce50ae87f0b68ad58c1f55d2ace503025a8d95e42f2518d39722ad5d38431c5e4b38b19835b40a762cd3b06ae95672a9614630cb58810574c3384b955d0f)
(k 6 12 0x5bc558bbac20b7a62b597716f57cae859ac2a0824d931672c22f268d6f30c24d5f0ab02bade61ad6a7811e61afa16745cab52ce519109d5e413abc8895dc6e8b88d98dd574af86fcc35ad4f0aeb321795757d52ce1)))))))
(br 116
(br 176
(br 174
(br 212
(br 108
(k 7 12 0x2fe6243564ed77189685cd18975c1862a6bc81464cb5ab19fe2ee34c6244c9ca758b88bd3ec684c482bcb31a658d7139daf0795896bc6541b58956c17ad5837ec4ac668d3b5dda516b2e22ee62c6bd953429d84089954d730a993e3127383ac6542dc917e4db9320810d2ca98aad8c49530a9b1273b5e33a6ac3665990b51c1fe19aa6bb842d4768587)
(br 138
(k 6 9 0x2d6514a38678679d62ee7782d587674cb14703157d54cef47c1d604c88d2e41e4b55e4ef54d730b99220a2922578244dd0fa5d82447d31cb117926e8a454c32d630a28f269b4e2d61c22c5535cc32c892d4e7)
(k 7 13 0x6e869863ab62e64eceb21410b15b5146513b23e5cc730b31ba684812c454c2cd3b29e6282b6f4c220b3755a12e41ba154374d0b4e7383155b47c13756d535ccc70bb9a65cceb2442cc368368d58790b12444f45991e449a604d1663c86d039c791224486d34d5b04a8997244ec910c39621fe189b11b4362658479a6449d65a8674b506189a214b904889d863068e693d214b108907d112e481ba2a9622e4492f4e5)))
(br 112
(k 7 11 0x1ba11633c39cd31ab0e685dd3b12a36962cc9d6428698eb0b988b664c384a87d31c17e1664f8e60ab8da4a87d31cd32c439c23c23c8b3acc524415e39cd30368f258c69ab61ab34cc39d65a88982a6cc99655ceb06c57d11662822c5195e5a9de09f2ec5783e9620e4b3a3c8b99a7244b539d15)
(br 202
(br 204
(k 6 10 0xc5162488e522a07d1ba488c50c41631f46e9150dd394b10dd3a627c8a98af883e93d1924282645f0dd18a5b8449a14ecd9)
(br 196
(k 6 9 0x1ce4ecb57e42fcab8af04547d187375d52c41d5224d318e5a92215b2f44888d04d11ad6861d772b6ea8489ba454d9)
(br 252
(k 7 10 0x19d244674e50c1b5e8a81b76755b61c3a6e28adb66b98e19531ced7bd2056cdd244b104c88956c8a96ac88365af075b5e35e6957722413b2446cade60cdd0ceb5e645156c41ca04d314674bd3644103749936409aee8e18bb17339c2ec99754c5059c9d89aee89e8c398a063ab6268fa23439cdd754b1245a1)
(k 6 9 0x9a3146e9320b5714386d7b5a3c8be8af1ca0d59bac886eafae582457d68454c5fce76bdb1062ab635ad7835039c691621d64c922132729ba18378c60d53455e1))))
(br 162
(k 7 14 0xe78bbb56d285786bcaf60c4558b6743eac18454b55c5910c19b108a84d1f46ebaa734d6b220adb0eb58608dd192c1b3af4807912a6e9321325ab3a0ce9cac1b22fc8316e6b5e05bb0e62d776945dc182f4b06ceaf2306804134ce8e51af38a2aee699d254192ce9573742ae588fa1fe4c8324dd0fa0dd2c464986248b5916df84a85c5f11922c47d05fcbb1cebb8cead660cdd2dc60c1a65881f485325774ed99)
(br 92
(br 252
(k 7 11 0x16a15b1f59105ab12d2812af48b51cac8872b321ca664d286b088306e59d611f276c489db32bb8f293d56df505b88f6bc5cd9915764515079010a9db8a9e9ca12a21426e62839c511371347d0d3235d52442342045e88d31417a715670eb4ec95365a1)
(k 7 12 0xbc9a502545124460856c34ceb1ca3eb92c88ab8ab8ab916df8ab96e075b9afa8c14ed990324c4879132e496a18e2d40fac8b92488f48c896a332728264e51b21ac222b633c625c706c9661995dcc19d69dbea04ab127545d1891893648d304754cc991455e5))
(k 6 10 0xb528e0c331c5dcd31262ee57aae18e34c644cc89533c31c6996a187674be98a31260a3e18a20405d31cb56244544682fabb862ab66989a589ce31226411a4c9892dcd9))))))
(br 162
(br 110
(k 7 12 0xe595e282a382bcb75ac1a6a78c32d62826c8cb33c1865289d84c9b26983e8609860570fe7293265a162ee53c14a6ca820bb16f1f57716f11527d8f0bf0b33658330ceb04c98f306618728a08c3364a53fc1a69d8529b205daeed58bb863946176598c960caf3ec30c58827c65162578186d58f2638618b30c32bc3ec6194a6c8ad94f09d922254c3304e7)
(br 86
(br 206
(k 7 13 0x1a618e30813e759f6cc83096a07d966bb82bd7731c910cf0f619e859ca09f2b60e71e42dc912cc504cf34c02bd771e4e72cc057b923ca826798e27675c5a19e2d4276648f20ad87fb3217559072264c33942442d6bb9f6192778e19d6699120448910f2619ca52839caf19e13e31e6185ad7339cd345439c39d6b06493e39cb51af16b56c565771e522a2d64ecb3aee578564f58ea59d7530cc1)
(k 7 9 0x33c0790d42cc5139cc707d11618261913097166739a62767589d867daf326ca8a795b0d5b26d89e114f34a18653d91305b918f1d562c47c5cdab2eec98699ab1ab62c2ee69b1ed2b92072912295950a3869a76bb9f617356d6b665ad))
(k 7 12 0x5d45796229430c528a78a52bc4298236430ccb063daf1161821b4579864a81a4790679e2244b11f4d30678930cf3655b0a799ec9a2615b2d42ee4c84496a6c832cb50a530cc13fc14f214b10b3059aea34c510b995b1e4f92d4529ce0659624c8638a790a3e834c850c3304182619b24a830ccb2942f29d8c70c307f90a58996112304d92d4eb)))
(br 186
(br 94
(k 6 10 0x2e4d88ce857889172898bb1243086482959d196728ac8368fa6396a2162cc6781a5952b252865830c30d5b25c2e4658c333c7d0b9294e73c42dee68a9af239afc810abcb3a1162ddcd564c1)
(br 110
(k 5 7 0x1962ec8982b4c739c2941767d8ff2bc2dc5299672853ce70ad564c1)
(br 134
(k 6 9 0x3ac42b52588c10134d32c40bc9ce69aa60eb31d476a4091676111f216f2b669912ca8122699ce15b654abae61ce55d5f564b5)
(k 7 10 0xd3b2ab98caa3e15b654b50a3831cea9b939d4f744c10e528e1473ec3946094ae887e5a732217969c14aabb22728448f92d595045cdcb32728dc9e316a45c3269baf260ab2ce8608a539a18ad4853d15075a2a3edc91153aa7842d41ce618cf294f165447c684e717351c39c356d8996a9b523e851db9052ba2e48b514f061ce756c53d47744c12b57d))))
(br 138
(br 190
(k 7 10 0x4f454dc915315328dd508f8e753c32c73aa6e188f85a82a6a3b9a6cceb32c0bb314304dd24456ca3878aa61a73853d2d4e761c18756ce70e753d7b07d8fa16a2942946d74422eb19c2072b6216af0b723621932c63e8dd785e965557)
(br 110
(k 6 8 0x1b218eb58196a799e8982dc55c9f53c16e32dc3176619d613e55c55caf3ec2cc4a8c71571635ac19e459865d812aab8e631caf14f05d8e631d59304e7)
(br 206
(k 7 9 0x428c102e9ce18e6a47d1220c33bc739c25a86787d851ccb3bc5eca39ce39832cef1573ac364e723c33c8129419e30c3122888139c3ec61ba24887586098a22e6794a2ae1577e4910c88a316369d5778461c326578e555db1654ad)
(k 7 10 0x624e706cabe3bc58caf95739cc31571a62ae73a2e18e122588a53ec45c18273af61d638432c5c8d92b6d4b0ee2831c6792216a788d916f0e758c16a65b0ef08ab9876c445cb186cb0eccb2a0af0b5ab665861872a2eab9de17b0cb5dcc33ac31c294d93ec30c2f6ac95a182364a517318f316b18b1af661cb539da5))))
(br 204
(br 108
(k 6 9 0x3eca996f0fb55d591592f2528244ac932868394c29a5264265a91a50ab94a72b2a1f654c14a8b8ce9f6abab26e8bb83745296e13b294eb0a539cc304cb5a61c698529ce8b82b244aee1866e8a53ed3d)
(k 7 11 0x2aee688222e5ac6130422e6794a28e1a6aba1a10b32c39c2c4eb0b9234c34f415b3723ebca16f56d95042d6b22e32c2ae0b2fcb12564c329455c16f23d5719e5285dcb7aaeac95ace8ce8ab95e14a659ba1961a68b82c4c73ec2ae4485dd5774c13b3ac7dbaa14aceaf62ae3bc294eb32cc34f4e5))
(br 210
(br 114
(br 171
(k 6 10 0x658eb36261832d0b45c7da7a1b93daac8adb2a6e832c7d8f90ca9965ecc36e429e609d16257d09107db8617768cbb5640af364fb2959d)
(k 7 12 0x1fe5a8d927a1376740b55dd8f4f559063d772fe9ea821826b42b57d1ab3754f14f14f1825e8a79ba31206cb92a0ba20c1625594f435e0c70c72bcc11b2f195f16b3c5596756f0619f622ead863ceb35a216081295c90cb6cd3d5043ac609ad1a9374bea9e0cf18f3667d8eb4f5595ec36445df916b6a41a17e4d4986af81d6658d97e4364a50cb6a54110b10b37442d7d53d87))
(br 108
(br 158
(k 6 9 0xb5ade1862bc50463cc358c176adb0e7f861832abb96ab182dcc31635dcadaf615f5dc3c55b61ce70bdb5e0ff58cd58d49672ed770bf64cfb061ade5ec698c115f61ceb)
(k 7 13 0x33d632954103edc31ceac87d8b52955719504a8b56541864a922a78caaae8682c6a79576541feb781a4a555c0952e5a130a0c98d2268ab94f6143fc95295630eb61c0490eb1fe9d92aac982e6858ce882ce579f6ab94a0fb185099225d30449ce3fcb534eb1ab2ce97a32a58c22eb78811fe07db12b1a6eac81ce8b8579f6ac865b2aab8366c38caac6858cf0cb12a26d5b09f1020b742c7711325465430ccb26dab19522e5ad6f53cdd))
(k 7 11 0x5bc30c6116a608619590fa504a51630e753c16acaaae8681a11f4e70d31ce8fa9e0294cf58c6994f79414a3eb2aabafa30e1876847d065b526848d19216b564c1008930d5b32cef044996324eb1ce5aa7a057af6b18614af0a358c611cd14f294c114f1de187294eb3243acc705a98207d28c30cef1fe19e26ce758c5ad8732cbd)))
(k 7 9 0xb10bd1ce21af68d090a1d61962f486b0a5ab2a073966c99771932eebd8e187f8a39ce3ad930a0b3a7557761da906859d0ce9b95f5d124417a2d59d19d3265dd7b17d2ee64d876a45f41b95f5576cc216a79531535f5870b50a661c685470f4b56644b797755d9d654e5)))))))
(br 196
(br 174
(br 92
(br 158
(k 6 9 0x5b9673ac17b6949bab67380af2cdbf2841b27f8eb0c139cb709b952365a96ac3bc758508b739d570c122a55cbd82f47f89f20ceb075ba627c34cb516f32df10cb3521feb397b6853b)
(br 74
(k 6 11 0xbe99e29e284d9060a9e8f83046c87599e9b85b9bf69464aae1a1364c5a761596ac9daf211518415e6782884d10a699221bd214a90a111a60b220d36849d89d9522a60599ce33ca16ac6853b365a9)
(br 62
(k 6 11 0x65b5655cc70cb34c1ce6381ce55d916f42a5a90d31caf292ead858c7f1a617530c39cab9a65499e0a932c54d57276758d489bb22276bc833d57276e68b187e4611222a5d579515)
(k 7 10 0x65c8f9570429b24ecd0966085364cf06c91a8a8364728915dc2344889956c1b246a2af289a22a13215245ccf17472834c910eb2a41ac754cf1376f4c11b24686c86c99e1b27597a050982768454a9191304266659421712a4d92342e2548d92f5e502dc4d3947688d0d933c1b2469d610a3b41376f591234c17f465))))
(br 190
(k 7 10 0xb10d7b2217742dc155c5dc2b6a99ba8f8728d88a97542a4a10e49b12d4734509cae0815263942c88142e69ca0a12f4142369ba608d2de85087791f2642d47287f5ab245b1070de10eb794fe83113b0eb56cbd0c72847d2a5a9)
(br 204
(k 7 10 0x9baae0d954c365370ef31ca105dd3d2dc382ad8e0aee50c0239a7042e254b3a285bd0dd04cdaf34662d77075b16b7856d575fd3d6541b26e9cd16f02bca116e6caeece86ad370bb32eb7a7a0e731c7f83746098e1ce9b9420c14dcb75fd59)
(br 50
(br 169
(k 6 10 0x47c458394cf28409db9a60af2182c8ab213b1ba488d90e51d52a59165439423e4ecb124431c5e4458a132c15b754d315b31ce723e30e5e53b2a461cb5979365a9)
(br 127
(k 5 6 0x608608619b29b86091f27613b39452cd96a56313b04a9b23aa254c156579)
(k 7 10 0x1570698cf2a439a4f4c11b234b7a10b704325916543644ec2f2d0b360c9216de86ec8d75591305590e70e72bc4eceb0a137a1920c355ccf564c1057b5207dac62bc4ab524881f6d995e1d66082ee738ab99e5792aac9b29b8678ab8d345c5e4b19ce2260c955ceb1deb78b1854839cc11b234b7a17952c8f8bbb56d48d79572823569eb2ac586c95708b386116898bd94f58ce74dcc7)))
(br 246
(br 8
(k 6 9 0x12a0d34ed9d27a35235247aa61d61826482bd5936433c758d915c182678d923d3708b8ca95939dbf04dcaf0e73055906d0ba4894259c073a6e2a952364684916a4c7)
(k 7 9 0x3362c6d395307398e9b9522b60cf1ba5486e8d91059d65442c2cd370bf8dd7344dd3d16716739652e0116f6859d3055902d4b71a135e50b9a16a33a60b82137454ad81ce60a6ed78e08305376bcad942f28d7b2a012a579b29bb5e13b2a44dc67567365a11531754dd5b6a491))
(br 127
(k 5 6 0x1530c12cc1c3564c14dc6740c3254d94dc35259d9d52d63)
(k 7 11 0x10b55cce877942056d576450b0d93acb702a47d34c3bdaf0ac982cda761de3229d8bbb520c892a1f53b0ad8fa255a923d530c10c1324356738c11592bcd90679b25d432439cd92bc570c10c13242349e8d492a6c91e9b82bc6987d8509ce0d32c6738fad482142bc9515434c2f4af1f5952a4099b3a0e22f4b72ce4a82cce7285593041a9254690b392aac9b21b219eb382d59d1b25b8778578c139ca1244c7)))))))
(br 186
(br 171
(k 7 12 0x60b9a5e8ed31a1523c41bade9827385dceb0c739c2ec738769721d6b78e6a6e1952a460a1b1696e0cbb3631ab9a6231a3469b8c68dea1ab9b8216f62c4c5730de982cbb9a32a1955dc98b9a0ad9732a460a1adeb22ea86e86982bc7585c9ce6996a3050d3e41821e2658e085cb0a2b62dedeb2269a1618d54ceb1f6b381b353d912b42d4e0a1a1912e6b79977340d31723050d0c1375c10b5a1ac88b785adb365dcd6f57d)
(br 165
(k 7 13 0x39a1dac283048f08f1767f82a4c73ec1823c4a11b15f4ef03e9853bc634bc9853fccb6ac5dc3e8ad1a629e29e6995209b9862ccbd3c43b41e23e8d8b0a3b4152639bade97d08a95ac6b560ff69c56d87078b6618556da753db939c31a3ac69ce79ce18e8b99e30654cef0dd052b5e61c58da728472d931a75f42f265ace7fae619926e0bcb26609fe3c559078b621977358d58c45c3accf06599e7face0ed2e46ac635797445e55954d8f)
(br 169
(k 7 12 0x60a1a182768bd00b1af232982e697a374a503c50d7143b486b821827547cb9aac8734b50b5784cc8e69823c41d42668f85a9ce568788a92f4304ed2e40304e753d7d2b46e8e69da488c68e69875f46e94ae884346e8c8b566582f46e9ca17a78a3e14235eb38869f2b981f26996a454434f139d951150e50c416a739732445f4768e897d31ad98c69871dae69520e7434634634e69ce5acbd3c5a9)
(br 167
(k 7 10 0x44ccf0fb45c16e67a1605cade60842d7d2a4788789176accb02f4a33c43c4cb05f4a9182479a618e2d6729f68f8cb834ccf0d362cbe9721a686835625c5899e60a6e0679461d66197a1d634d0d3c58f1a71ab4c42e43089156c1635f5b316369c4dcbead65487c8be89156c15b1f456afa2b686952698c996317262c56d7d0c34dcc115b0b595b16a6182a4c734d0d05acc730cbd3c4e7)
(k 5 9 0x5ac3495b2f4f11cd3043c42e65e45bd311a65485c8989ed724d887f952728f158d41)))))
(br 184
(br 120
(k 7 13 0x16352cd29990b90b3a9653dbd14f36acab1a0e7694528635177446345ab2a15b0479976bccf42c2b661833cb934ce71d6a7a1a17739c7786086bc9b9866780cf58c609420cb7449b916619ce033942619de18f30ceb53c1ce1865cba21a558d9555c0c33bc4ccff06193356ce76f41de3fc56ce76f58d52cbd)
(k 7 11 0x4cca58c6aae8a81f657a6e6643ac2dc39c7d95e14f735bd4dc53cde852cabb9a4186795e5cb1a0b565431ae693316a5c8d48691332e41d6e68af6354f43453c868da90d33af188699d4cc172a58999d53522dd4f1633262dd577341f61b464dcd58c2aebb87db2657b1a5e84cd5b4f4d9))
(br 188
(k 7 13 0xceb6a1726a57d0a7861563564da99d2f432aa7a1a6cb4a0a98a57459d0d8b52bea2a0564e72b5531952b2115745f93926c46a4528b92a4e519d0611d91a4951d90ad976fe84dcb7a9e565cd1940610624ab4a5c826ebb87db26ac864d6352ca9b6a0ff1594ddcd1d914afe8326ac8a53fc2b6a79594dc30cfe99d54dd109ba9654c2942bc95565b503485109534c830cf22a5797246839d630c3acea98ad8eb53d0d3658d)
(br 172
(br 138
(k 6 9 0xd299904c9b2f69bd31cdd08bb5e1d65c85cc348af77c5cc73ab608539cc131d3d1cd0b96d41de5ca7a0c724452d992b58d)
(br 198
(br 108
(k 7 10 0xaf25427c6a45092ae685c85c92ada819e578b52541375dcaf27c54c7f9cace81764ab522ceda8b3b3a36a3a2ce9ca1a52545dcc9b6a7346959d58cbd0af0678bd16a57853c6192a2d4d36bccda1a1664dc2de7f9ca1835dcc995e08696ace95b34d3d)
(k 7 10 0x3fc2f5533c231e55c9103fb6a6759901426194a122214b933c15e1164297233a5a99612a69856c3fca31d6638ad83ac8b25450425461142ce99e0996742cece95b58c39c8b32cbd0af1ce3ac63859c8b0cf1ce578d36bc34d9b434f1))
(br 204
(k 7 10 0x8b93e02e8528e6619424a8d2900b3a22e2f67dbda6f4dd09d98645d0d1952661660ff63d730e76951717b3ed3d06194a099ba2e68613045ac8ba1a788ca9bd0c118f3642946c87d942de842d7371468cadb4a9e85bdaf03fdbf5dd4b09d9fe133754c70ff3c573674e5)
(br 210
(k 7 11 0x19d36a3fc4f5e113d0ff6749114f1722d6638ff3040a15cc739413fc33c4fa6e36a1fec283f8951a130ab18c2982e685bc9bba2ce97a1f61f62b82dee6ba26d4c716309a39cff37426eab97b0999d6b7a7a6c8489331b21776ad5716b5bc254da8a7b0a18216f744d0ae60c16fd85734356ab899ba25059d2f4f1)
(k 6 9 0x6cac60eb30c9bade0c62c6478b1824cb532c64c5796328cef17b0cf1b2b180dab19b25983057b0cf58ccb39c14a459d65e875857af658d0d)))))
(k 5 9 0x53c15e5e9e20b96940b5244638b9395d1072acea5845c78cd0b4a6a4e556d7d))))))
(br 186
(br 188
(br 174
(k 5 9 0x3aa33c8aa3e0a154d7306098a694cc9e107d6460d115115382d68d3937685a90674a130559)
(br 94
(k 7 10 0x264ff17e868c901f43d8927255b0493acc7010ce756c54c39c3f03e8b744dab33c0bb0fcd599e1533e61c86d176659d6548fa9d90c719e568294ec9d616f32c67b26e6854c8114b01a4eb6bcc9aa6e8b3a72819354db9069675d102a6c2b9a18e14234871675d11af15361465564c1)
(br 118
(k 7 11 0x7395a3c81967f8e71e4b50e72a55b039c792b45c88f8619ce5499e0739523321e428a739524bab60f232415b514e72a4cf34c0d26840cb56cc530a2a6e69dd7447510d0c9b9a56a8a34a6141d4c50e8b0ae680ea568898658e71c4b57459d564c1)
(br 134
(k 7 11 0x739a63acad0ac8f933c33cad0cc8c739c7596242813e4c8cd9531f4cb099056da175439db91f41627390a6382e4810514cf2b6dc8fa19e29ed484082bdb13e439cb15148534ca90c31621dc1e45890e2fc5b816265ab6033a28ba23cab67384f8850b132ceb31c15939daf226226172739f21ce598eb34cb50eb015e4599e858eb2142a61c59d0648f21c5b90b1214b5034c692b433c852e4c1)
(br 86
(br 206
(k 7 9 0x51c3940e63c8208ea60ba21ca2a41333945a8a954dd16541a70a118465c75744c15640eaba260839deb3aaa98b9aced78638d3356644191765b90738ea0e71d4b5266e8982c986099107f982285d10619de8f8645d91a63363a2ac9b9304e756d45)
(k 7 11 0xa3853c7c98234e31ee0947282fc9720792d43e4e50f9153754349821ca13351ca998252ba21f22d4724a9a2aca8514d314214b2a65c8a9b2a077ab63acc70b31d6698cf51573029ea29ca6782a65dab633c7d8ef31c061a8a67a1669a3e15905bab664d4531c5645c82a593514d339d8d))
(k 0 0 0x0))))))
(br 184
(br 96
(k 7 11 0x3fc73829ee694a4c4c55f429e2ced8a8a1910eb6e5452d50d0aba8a0b910b1d6a2aae0b53a25c9451994c4e75f44c40c755c751332145ac448852d559674ad0ad08a2842aee68216abb9b06853dcd073a6655d85392de8ea10b1fe868e68dcc3a56a8a08518ae6818e739574dd9d0ff615593b4186ab873a9e30a29eecb6257453c5a853dcd744a51cd16a988614ed2ba18e3fc5b89bbd6755cd564bd)
(br 120
(k 7 10 0x29e3ac52b9a0a537ae6b92664735028d58a7a3e0ad996d5b82735fd6a41cd164cc839ccf1d6d496216b33c25c5accf39c7597228a6a40739a667a9e5c90a1660b332ce71d65aa1a0d4ac628c734cea8219eb58fa14f714216b1875a82d59160ad8eb32c7d2d41ce021cc739ccf28439ca51941d6a797f1bd704ce80c739ccf1d6a794b6a47d30cbd)
(br 138
(k 5 9 0x1a905893718e6182ed370b10d32a4c739ccd8fa04dda92a47d1a93155d04dd95674ad)
(br 84
(br 105
(k 6 10 0x29e62afa3520cf0cb5ac5da160a2957644cf15718ead9cebe8fa031673ac63e98e0cf735453b42de073902b198e988738abade31d950635576442625fd570eb262a7b9aa284c57d2e4ad)
(k 7 10 0x3788b1865e863c7d07fb1e5e9960c32f4196ec8a2b2e2965d9fe30a1632b4176e89632f5311667d86584dcbb2260b62197a7586a47d16317630c7b0768e21864383e8ed1852e56325c17a3886190e3565dd634c42d624d1304dad66199e0852b4b339cc7))
(k 7 12 0xd32ee3ac0cf34ced664172294cb05f47d2e41d64c54f1c159cad34c3325c821d1f064986ab95a638f214f17286821ac2972dc83fc69ab63b453d0d6a45f45e82dd0d10d17a3387f9162ba2f41c50d0c44347932c352389310fa2e41f41f4988e26e45c86235239a23ed48c5c52269b91e4c707510d3525f44c429e8697d6a6291345f5d517d11f6a44c447da98a4615b91e4d372458c59886864966699850bb9a6126618bd16732ceb6c4b5)))))
(br 172
(br 96
(k 7 13 0x5ac8b8b5839d3322ed388b93ee6830d6b22e4cc610a290a4c4dc8a2b8203a98699ba25a95a0ea2b431c1870b9fe50831c36942ae9ba1fe15339c7f9161fe54cb79862dc2f667bd614a7045699d7546140c7614a115ae68284ef1cece8c20ff32c284c71530a131d852d46755d2f431c05121465c757b4ad1b93147545fd7701ce5bb5edc98a1426eb9a1fe3365cd530b510b55c63a6ece83a873b4e31c2ecc99fe1fe0e74cdeb1af64d53614ed)
(br 120
(k 7 10 0xa787d1920b307132ce71d65aa1a0c365c7f8eb0ecb2629ed48fe0b18d4b2e618b339c65ceb6cc0a33bc5ab52614314285856340c730cc294286ab61423a26859316b6a434250993352bb8508a0b26282e88c9b426a5ab674bd)
(br 72
(k 7 13 0x1d16743695a04f8a2509ba0ada1a7345dd9d2b4d30154971663ac988ce8ed04b9ce3ad0d614c702dd9d2b4614ed0ce9f22cc758674516346756f0e756d0d34cb50b30c533c0ac26450b526e8bf9a6113176b99d6ae80a139cdd2ba6396f0c295b31c75aa68a81f55d0d3b826a4dd033c890cf69c114b52b469cdd674e5)
(k 7 11 0x17a10d56c7698e1f41da56cc70c934c852d47283a20e73e50d34cb50ad45428a0ad33d37674e5030a2a92e17a988d32d418e56a2a31e72bc23081b4c70ad34c18d6a4c998e2b6a9a2a050b826a4dd04c9ba1171f619e30dd32243e5a72b59d39599))))
(br 160
(br 120
(k 5 8 0x8b1cd0b239a615ab64cb38d59a53aa1d6c9b9230a1d61fdcd15f16758d9d764bd)
(br 114
(k 7 12 0xbd08f973724c695a34217ad89ba15d1f40639f68fa9e16f53d8d2b46c42ba3985eb4e309bae081f55d15a1fe54c294a7b7a32aae9bac883226e4c769cc587faa61733723c9e11d16c5df01f4bd15a2485688597a32b920c73ec758ff06195a5743fcdd6cc2b43e9bd07f95a988a5724530ef1d62e41bab195d3fc1935ccaf0ef2f537053d957256f1fc2d6196a99ba0a154cad515cd)
(br 84
(k 7 11 0x568931ba2f459c4587932c62ce6985185684366b981ba7f47d21d1f0aebbe6cca295ec88de8ca8a7a8a6e85682a8e890e2ccdd6442ceef9916743b5856e465454d450b595d32a3e9456441636f47d28ace8af8b798b58d31724c718b1310b5b22615875bc4c43d1da06e47d0da6e8ad73431aa99676442b59d514d3)
(k 6 11 0xd32b4027d5329e439371672ccc71312162ce599a6568f217a30a19d2b45ea6203c9ce5696617a7598e2ba1722623086158d1da2a65159d1e4ad34cb5))))
(br 94
(k 6 9 0x5f54f0810f1325c90a796e2deb3bf20ff0ff17275853c578fe56cc72a467464dc93c5a1056c5f54f07dac6a598e54830dab1ce2faa384c873ac662d4b3c5a9)
(br 86
(k 7 9 0x28a3ec7f8a394b67451c59d4547c3fcb596339c5dcd396f0e72961cecda8aab8be8f92b6099654b5a8a1f6a58ca9ed3ba1022642dd450a29f63ace563422ee8b3aabb3232a2147396707cb3a16a3057d0851ceada8e0d339d4f03eccaa8ae68745450c331d9d19b0cf21d8d55d91)
(k 7 10 0x6ae0541ad48a50c116a52ca798a22e5ecaf83ec1a6ef9ce8fa9e3361cebba9611f1cefe99d2d61a65cd675142d6ad87da96515991f455c182a59fe13627c488991ca3042aebb85aca799d204e72a4c704095230434c759322ae59c5f54f64431e3ed572d6cc832c991950c366d670e75ada9514dd)))))))
(br 181
(br 184
(br 138
(k 7 14 0x609de67863d131373bc31cfb0ef6fcb10af15f30469869855d452bc639f61a626e16372cad8aef78bcbae29e2c6ab99e35266455ccf63c804d4863942fa847cc726e515bf3bcc3030c6998e7d82b66398677b361370564af332638698a7b8aa295ac68c695b195352564f10d32f663a7a166166a2860833d952bca28de99d55d375740ab95e34ddf2ba1a6c88fa2c666434cccbe20d634cd49457246d1633626353d5f4e7)
(br 120
(k 7 12 0x15e6986354506097e34d4f16356455c2e6458de8faacb2634a63585034cb96355b33d0b0c6ab258c32aab86458d565930b1b7a392d28acb1ac28172c69a614f1a6c6b7a2aeccab6738c6834d8d56470c6398d58c39c5287399ec983158d27a1825eb0a1bd3242f5a556cef)
(k 7 11 0x28e738b995734c34d5b07399e33298855d31042d731cee295d33cd35141ce639370e72e45f44cc62972ad85cd5d21a3b43b4bea622fa43442c739dac9a8a60846853c6fd5d39c5750b1bc2e659c8314f07542c53ce7734294639452bcc30e745c10b5bcbd21a1576f443559635850bd0e7304528cf64c332574c110b13339cd356cd9)))
(br 188
(br 138
(k 6 10 0xe753ca98a9854ce75159d09b8899631a65ca9e0d33bc34ce754c28a7d82b6458a130c53ccf3bc56434d4539cad63458cd4945077ade0e734d451f57d)
(br 162
(k 7 10 0x86818b434be9a6738fb79c15e698a51660d33e467486966e28434d30ad2cc528e6073b3a56832d134343bc694ee9cd39ced305930609966744dc5fae62e68989d83e5b75ccef0d91a62665f47698273ab60c333c1962bcd367433d8f1673ec2fa6357331e08315e56b3a778578be8ed30463c31ac7ab256cd339d77)
(k 6 10 0x5cb5a674beb4a1f2674beb3207799d54c3c2c7ab2bb8a98ceab2c98568acb3aadb1a728d28a9857b0a1cec985c97714122ec999e1a6adb1a34a6650d058cbb9937342c6a0b3ad28ac8a7b9e2b6728c997758d8d2f4d9)))
(br 172
(br 204
(k 7 14 0xd342c8f15d2e4639ca31a78b2218231c78842c5baee64db50f9326cbae6039da531c869b23c5850ef0f139d3b19b2fe022d9733d0b065d7f2bcfb0bf0bf2feda8bfab60e12bd9739c34c8a8c119263cef5cd450ef2ae57431a778c79cecd8608779cac8aa61823642ae4582ba609422bcc342c2ae182a2b2e56c3c46cb1a738c68678c6ab6458c6ac61e2304a302bcc33945dcab9825d9de02ec892bcd90c717730ce53ed37)
(br 198
(br 105
(k 6 8 0xb51ca1ce3945a8739577846115d28a28a578e724443439c8d0e7314f10cf21a4f439c868ad91adc8515a56a4d9)
(k 7 11 0x3bc1665e832ca12d4529ce78833c4dcef045b6606791a45b3a739e232e5fcc28454c9b2e674c2b7234a19e9bb526cac6145077ade514914545144dd631376f42ee9bb520b799e5e88d784d909b99e3bc33c598459867387785a9ce9e82f6cb9663bcbd3c4af15f02bd372c62c6528514af2b4cf42c17e6c8264c331cfb0cf1a915722cc33bce5))
(br 174
(k 5 8 0xdd60c0cfb526c8d28a2b8260b2ebb84dd0b0de9b26e91565415e608609ba45591)
(k 7 10 0x2dec893d0d396f37466c58c6e57b614c886456f674f16f41823266e4ad8441835cd9f0cbae6c98c9bf2f98294609bade83959f0699ce0d3382daa16c9872a6e0e75fd9b655451370d92041ba578d351419e56d3d3c418e6e8ed64427a6d42f4d39b263839c8d02ccc15ecbd3c5850182daaee63877818e57b6a60ade26e5bcd90699b23043066095aa286148d191052f1834c8d244f1675a5))))
(k 7 10 0x455b131a0cf15eb98b791315b33a7799632e1a65dc664c156c6a4dca9e73a8abe8639450d31cac881a663b7a12a514d90a9644dd0d4ae628a102514248a296ee482c6316de95263b52ceaee1bd63433c30e5e9ce3bcf161541))))
(br 191
(br 188
(br 138
(k 6 9 0x18629e8b8a289b91a33a5686199d23eae9f60cb18f53c60cc7a8a619de069aee63d4b0d353c52c3ec61a9e9b852caf05f59b52cd331c56c2e215ecda2606d0fa548c115b23e674b534d5d514e7)
(br 108
(k 7 10 0x34a14acc8658564a55dcadb1a2c62ec30ce714534c16a7396628a608ca999073a9ec687f8e75155b43432a29653dcd33ad281b34dd5916352d772b6c697a28a5642e43569bab21fe39d455dc0ff4cc629722662654556d5d)
(k 7 12 0xe72bc548599a607395269ab60e756c1ceadb321ce57873839d772ccad8869f269a8a2e235eac80869b739a369da659fe1da33aae9de2b236ead8adaba73a8a60826e569f25dc5dcc78ad94147c2f6a597a7f8564d09773044ed5b3bc3041825eb3a47cc70b90c118d28a528609867799616633a4ecf934ce5)))
(br 184
(br 120
(k 7 10 0xd2aae3c8618a795e2fc15b27c790c323cd342c15b65c3c98e0bd2d42ccc332cff0adafa1865e93d3bc1872d48b96607d5f4a086ad5745cd30abb4215724c55c7f6fc55c55c7f0bea2a304598d6d58ab8abb46cb95b30ce7)
(br 108
(k 7 13 0x26e1fe39c0b3254690e718553cab97251416a5cb7229ed4b4a0ac95b254c36650d07f94a29ec38c11bd6e453da92f409b8a539cc318f45d994f43fc28e599ce0a29ce59937454654ac82bc4913756431659972d489b84aa8a0e704ab9ad59665cb32bb8314b956d5d)
(k 7 10 0x42966cc87395e0b331cd31a915266469ab60652faec8d295b1917641ce9eb325c8249911bf39acc89b8ce9cd66577564c11a936266439c5f5312bc2fa988ae8ef15d39d7734c32e32cff0ad3bc2542557d15a39a62ced39cc151432c57c6195e45c15a578d304795e639f60d32ee4389eba263c8b8639867782b6a595d2d4ab8aea8a1993153715d3520c427c4295203e952aeb322ba15d2c5990ae966549a6304c739d15)))
(br 172
(br 204
(br 174
(k 6 10 0x16339dbf19b0c19f63fcc321608d67437e73942394306b999b365bd113058cc16fce76bcdd063982515150a59c56741667c54b3c2e68b198317c0c17349e9724dc39cc728431cc694510b55cb70ce9b267c58d8d6a577)
(k 7 12 0xf11ca1ceef8374869df364951631e20fe72b3a1fea281ce7f9ba1633bc73a7a6083c4e712a1b228c9dab6183374bda8aca87383c5577d44ed5b052aae2ae6c831cad14a72b3a2ae2b46e86396f4f4c145c1ba728d90d918d395f50698c31bd0c777cdd3649506395e31aaf82c69b9ba6cb3a072aee634ad04c834c9173577375453ec1b50a1734c1514ed))
(br 198
(k 7 12 0x3e4c32be569ca06395e2de69a2a1574f418657b6a728c20ae873a2a5798e0e7514d319d2ae2ae638d33949107398e0ad96a28cc332c1ce6386199657817ad496730ce50469ce0618927398a699e20869372d417e508b730ce705d85d912bb95b3fc166638ff0c34dcfb05746f09315d2ccb5050b666f4d1986738bb9fe0ff6743fc952ba234fb2bc1f6da830cff1773ed9d3941764f8ad96e1776fc0b36fc951452d45f3262dce734cd9)
(k 7 11 0xcb1ce6143942b673ac6ca828c6cac66142b6b78adac6ca98633a8b94f02de77b2a9e85bc305bd31cdd4541da1dadfb7a0c1375cd0375bd30ca086e8d93ed9d01ce5998f364dd1ca1ce69b2aa28a286a4911451456a4d9374137204a287f8d5a6ed49b205142ed376ac6f5976a4d93741bf39d3728a137124a2c022be7b4a2b8260b3a192244244dd073b5e26eaf8468dd2bcc16455d)))
(k 7 10 0x1de2b658c639ce8a82a45e9862c62c6d49b12d4f101ce44da961d5b032cc33fd675157d16f0bd2e457d8d1671672be1544f4af2d4d298d3c41a6d48d90e5069952d4b2a0728d36a4a9644395af0b536219d6c595104b621a6548e56a57757541))))
(br 201
(br 184
(br 108
(k 6 9 0x3ed3711716a78839cb50658d32e5170739727db1a1721a52e48d05c9ce33c952660b324c5dc7396e0eb2e46555927cb54341592cce70ff1591372163fd63634fb2f44cc5a899858d8d2d4ff0ac9a68b8564ff3ed3d)
(k 7 12 0x1333b4c1075b9a68c054b226986990b1b5cd3b439c859f6ab80fa62cd30cb37a2b4c13b418e21662cd32b58d075b62322099b72c8b7a694c1435675142aece80a96acc71a656b1a17331d3d0a5ac60e73ed575f51510b05e99673803e91e589967f85f8af42c2b658ccb39cb50cf02bd8d234c51461ce6994708683eafa1cec69a6aba2e1ab52c27a2f5b10295bd32ae699d63563504f1))
(br 188
(br 138
(k 6 9 0x52c39cb3a8a3b628d53039caf1ca638cf15338614526ce734c0d345ca59724dc33c33ccb0cb3bc34ce754c8d6342a454c3a2cd8cb56ce116f0d30c61a6cd92aa2832c75aa616ab1839ccb1a61ce1cc3adab3155b1f57d)
(br 114
(k 6 10 0xd283e4a56646c4bd0565772a6638d32b59d1d119965421653d6f065b6eada8abe844c6a5f515b76454c3fb9a0feda8acb3a5e854c32b9a6d414aa9b3a46821629a8245c17a7598e11f764d32b58d)
(br 108
(k 7 11 0x504a52b2d28ad8a78126d5a6e5bd592bc3ec4a833d590cb2946d06594a0a5504b92a56306797269b1a11719e5c899053cb96948d0e70ac9ce53c53da545c99899254166ce9950609262998b09f0b19fe4cb1a28a6e41fea2932d296a868ac86786e5591b42558b58c1b56acceab22b6c38c10b930a34eda8d48a7972e699d19543563694bd)
(br 162
(br 96
(k 6 9 0x1ce418af0d30af324b52662b61425a94f15b0dbab65a94f2b57d0cb0ff30659c32d5322c32c266ceab6085926ceace5a94f4341fe2966649b7741ce898564e77e4830ccab622642d671676d5b7316734ed)
(k 7 11 0x3253b03c8548da3e8a98cd8cdaa64599930e869961c93620be9ce1cea9ab6196b38f22bdab02c4e7073c1a5f4ce8f2adb326382bd6704cab6cc8b795b14f10b59db12d423e32ca7ade0e7132fcab60ad6347659d0af6c5671e429eb78be8738ce932fcab60ce932fc885bc62bd672a4d3))
(k 0 0 0x0)))))
(br 172
(br 198
(k 7 11 0x4f433cad0c8aee5bc33ce5073a2a11e44ce57e4610af0c71a6a2811ace95e32eab9ca488c188b885b06b3842c8f0c899e52854db965d6f0e7073b7a578e55ec505773c42de1f65eb3a2ee9e830a4f47311abd8ceade0a09a9675975dcaf17734c67419e89b061373eca0aee22e3ed8558cd9)
(br 204
(k 6 12 0x5cc3fda33da0c118e738739fede9ba0ff17e17ec8aee5bd9d0ff4f40869b23c4e70f142d730e893e42d6f09e982bd8b994b5dd170639ca04f98e6e863a7a6c8bb818e7fae66ea8a7d86d46d46d57b1975ddbd304ed)
(br 162
(k 6 9 0xe72666090d01ce41873a66609dade85ecc1ace3b221ad486cb82b9b2a3225041f66c8c121a1ca2446095ab982dc56a66b78a090d069922304ad5dd9d)
(k 7 12 0x2e6da832ee8b7259cb996361416acaa7a0e7654a7869a2e8685bda30bba968b8bb8bbac6a0873a66ce8ca86087fbf24cd9d1850cf1a60bb852f18a0b5e5eb3a2665045058508d6553d3c4304b18788ff4f43fcdd0dd07f8f12353d65414a268dd1770bb886f18a0b5e2de8997a0c19f958c999fe1412bcf108b9337456f2359d365a50b7878b0a9e822e4f9771ce6395337515))))
(k 5 7 0x16705eace78833265ab614f5bc0c16e4b50e753d5b5157d))))
(br 184
(br 133
(k 6 9 0xc895b5bc35630c23eb9aba67a8a1a612ebb869ab61a60fa1a65ca2e31a5f45e986679e21722e6bb845cb956c19906991ac69728b82e48d17a6199e6c85749b8f15642bccc8869e25c8ae84354f1dad7977514c1)
(br 115
(br 105
(k 5 6 0xd2aba0b5434d90a921a0cf6fd8d07d5f4f10d599b64435e635a55cd45)
(br 97
(k 7 12 0x9b9451452845148b2fa0ed3055907514522c2f57d7240face878878af6c8b3214526e548c717a07d4dca28ceb32508a283688a8fa639162be0fa2f5b30bd7457d00c22c19eb989bb82060aba9bb2250865d451e20e232eb198e4ddbf0cf1e21916f5150b918e60afaf18304c714526e3642f4c728428a31d1505698e608f175432e182cc98e32ea28c69e208b645376fc3c48a82e4c7304454788c15cc305635f43f0af18226e5489514f31cb7)
(k 7 10 0x8a9732c663811a5095e6c81155cc8b2c6638674c6a663665a9e22c60875ccb1899b9628a2e45287692601c021e251452876972d39826585ccd913313358c346b197318dcb1330ae8ed5cc998c6d989995f0beab6d9858cc72be63de316e3561b2cc9630ed305a724cbb)))
(br 125
(k 4 6 0x1865798e8a82dc15e61b22bba8a16730cd9)
(br 119
(k 6 8 0x5745749f0789a68b83c51715d22e744b10f11da5757733c3b43041dac7c0245815ed8a2a17a78810667b1e2de2bc78aee6094219b45c22a70d9b14f78d8f5f4c3)
(k 7 12 0x15d2e40cf6348d3c4172868c299d1a55f4f12ba2ba17278bb23c82fa679a130a7895d70c116b98d30608d357da30d59a6a78d19731a6ae8a385885faee5ba660bea9e23c23c658d917a67866ca297d23c5c85f4c11a67893ec784ddbf0cb1b25b8b9afaaf8df85cc772dd7730ceb)))))
(br 172
(br 189
(k 6 10 0x28a0bb30cc70614d91e204b9865cc9f304cb0789865cccf42c0cf24da32e606388a728a28f119e2dc63982619d61e219957cd79970ed615630664bf57c1f6ccb5eb98116c8a8a14f3043896331c2f4f130ce7)
(br 187
(k 7 11 0x789cecc81e2e89a1634324b183c4e76bc3c5a56659d08b9337bc2c66c8f11f22dce7031da52845b976b9831cc6885863b4acc9b24540659ce998cca2e508c68ccb5e030ca16bce7695bf3c585039c911f66fcd18f134c45468cf12bc2b46e839dcd3b4c10788cc95ace8dd033d0b2b58d39591)
(br 183
(k 6 10 0x61abe4ec575536440d321d5363432265c1a6d1953654c3266c79d606f55d1da4ab2227a322c6867c3652863cc3061aa667b2e09bb1e61976778608182d0b225ccbb0d798f304cb0c32a61976557333d0b)
(k 7 12 0xdfb1a31ac783c599054d8f39c6fd97635af00e76fd9d2345e9e2d288a845d8d3c5670da9ca28a8a82a6e0aba514575f9244434a9833d0b284514b736469433ca13c44c44a86c95d6cc76945664454514ae9220cdb7a72b321453747688a99734e66c18e9bb42ae9823c59106389e8bd3c5a504350b284304b70a13c59961573))))
(k 0 0 0x0)))))))))
(br 101
(br 176
(br 108
(br 123
(k 7 11 0xa289e8dd29456c23e72a761baa7b1212e2acd19930869672d42dcd1276b18d35dc19351c9919345c68c698b18d34ec146ae88695d2d4574d151d7715d29ec4b5e29e0c98b52ac5ba8e5157709310d14a7faa6c38ae878ada3142b2514b72742da166a286e93d34a515592dc374ff264059d635dc2ac2fb2659a7a1baa286e864cb34f59929541)
(br 117
(br 97
(k 7 8 0x674ae84e88e2ba14a17e4e88eb38878af96e2ba4f56723c30e3048d13230217e3193a86843c9d0ae91a33a6149d5e4674ae86cc9d23c34257c9d11d670605b30836649d4349f1f317716f4ecafb7628a28ace84e9ba2be9e95d59cb3)
(k 7 10 0x314728b3060824c8f394cf03d902394b72d427c62828accaf22a6c3a1a05746eb32a096e21a37413b28edd8a36649d27cb326433cbc8ce9791642dc8f0275791642d48f18a4082c86991e4f809f275952f2d286057957c27d87434093504b706cdbb2ce4e84e8dd08115f274792949f2cca7))
(br 120
(k 6 9 0x186ad93e4682cc9909f1666193a2e60bf2ad630cf0cf58c33d7309d2ccaf02d4b34f4b90868c513a4f84f4b51411416649d2ccc343c2244f862ada4f4ff)
(k 7 12 0x1450c33045149914518226458c34a4cab223ace0712c6ae98a09e8c9956302af8ae9675cccf44c302ae84715d0cf18623ace0a52dc6784e9868f8b5814acea7a186abaee478575770538f6177574c34ec30c6795934ea0966878618650c10af186344a50c31324eb3a14a14a599ba0dd264c08618c11872654557402bdd32646d2cc30e61a3eb6a167281e3276b793e5982ad770a533d130674a52746748a8cf5750f15b17231423ca53fce1))))
(br 120
(br 92
(br 179
(k 4 7 0x1810c7a825acc3b4a9e8b58da9a153d7d)
(k 7 15 0x1ce71c4f57f0bf8bd694a2a821455b4604cc9cd4f58718a1ce10f0f26e45a8994f5870cf1ceb58e68b98a2685410665d70c3be65c5731876443badae3861cc8a7a0e6a7a21e21ee6adac38a290b5addf23c5b422ab68ba8bd7348f315d302825987387fba619c678fad286e593352ba97a0c50d2b526047d53d7d6bc0850ff09718e738fad28c3aea5e8878c0ad619353ca2b0e5056d05eda116a739871a51156056b5f51f))
(br 100
(k 7 10 0x514578bb9453dc7781f50b15321643c2144d85596a4b89e912bb87bab668825cb501b4b520c4b9ee17a4d82d53d2bc28a13caf068aae5150f0599561532d4973dc7d33c54c3bc11e6548b33cb516753c3143e8628be91627c9d30ceb)
(br 172
(k 7 12 0xb311a0c3274c51950a299e39c491a2264b5030c144cf0b2388992d46846284c84cb02302c296a0c568c5156b3048d0690eb1e45a8c12759d0234c09664c84e96708d0e75acb330408d654cf182264b54f46643046283e8992d5755b43ac2da5a9822ea6882148b0fa1565a8b58e69862d4c112427a8a829dcd6941b42ae4f4e74547d0eb2ea454bf8304d11fc3aca721430c9d1a435e47cef1fe386604eb264bd)
(k 7 12 0x16716621a2fa28a86b661eceb089086a8a2742a9d65a8858651a6386758758d20f734c604eb1f4bd0879452cc08e43df31816fc11c5390e22a2bd9d5b41ee59a1a0b30fa5197a6882a66196623e22823e42ada58816b224555b41f418774d6d21a759624cb3232a0b16656d0435a5332ca819458b32b6823edfaae53d8126589))))
(br 114
(br 92
(br 89
(k 7 12 0x61c793caae89a199504b58bd06851f39c7589da1eae83c9815f47d10b15f2de418b58ae8be13207d1322487923dcd77c3045759910f7ad7f02bd875cc24c4cb222ee61c61cd4bbe2de5ac302c396b77d9123dd315f2163ad674f421e3a84d1993721d642d811f45e843c9313217a073b326047d6448f0af71dd30878c0a163e8bd47d6d)
(k 7 12 0x1243ac724ccab614f56c9d6b443c274eb57414f6942d4490f2e482aca522ac0afa0af574e68d68ababa39228ec0afa3e91e17a0853caae89a23c2b62b5ad0eb3424555d0795f47d5e40856a4dc8f222a16e75b022ba1815f5b51641815f45dd5d1f46245f8609069e91eb385b858d771826182ba1864b8fe5157714f2f6514688c31b92d55b182738738739a658c12e4caa621e0891fce730cef0bb95b15b275ad0c35f456c2f49909730d6d42d1f))
(br 76
(br 188
(k 6 12 0x8f604e697a2340d096645442981574d114a0b6604bd1f417a6055d06097abe8ca1b9177605ad0c0aa61020322e82eb021de3c94a1de8ab3a5f4ad)
(br 196
(k 6 8 0x7d2da0dd1f4acb4a34a17a4556d72433ad296d14a6082d6ceab210f74c8f86eb3ab6887887b5e1876748f0b58025994acc8b78b7b5e2ee6bc8f0aea7a54cb313d0ceb5eb7ace10f30c55ca547d81)
(br 212
(k 6 11 0x13a1fcdd15615d344af17a2be2bc4f50f6745f4e685e8fa2b654c288a99a6ce91e1b91e44f58105e9ba4544719d3424f48f59c10b34c8f15e14e24d0f2cc2ba688b507d2f51f)
(k 7 11 0x7b8bb8be0618ee449a771c2be75861a1e5380fe5b9d61415bd0f1413ddaf0234c10c3a7a52b3a478d78c3b3a10b43c43c3374c14542ca9b0e1baa0b721eeb596605986d5b4c11772b630ece842cc35b4ad47c694694175952cc3a6302b3b4a9e82bcccba6b688b8b5b262ea3c8c89452ea6085dc47a2e5ad990df8d196b5dd6f1a36ad8167559))))
(br 68
(k 7 11 0x6746746547b694675750ceaeb0885d409257b1eceb920bd23c599822da15e6bc4791f0c411ed296d3058903e95d07d674e114538e1dc5387387398614545dad6bc15e43cc32cc28a61843d6b28ace861ada8f95a02a98659861a3e15d685452b26082ac3c94e35ad781863eb3a4784f4b6b0e654b329599)
(k 7 11 0x8530214a654c095a0eb0fa5281867089a4e851410b720a723e5290256b3a07d3855d2fa0a29996747d19d17a4781795159d234c10811c2304b68b20ad30c52828ac0b2a598605a519974c31ed2ace9e8cc9e55b42eed7841ae6326d282b57932aba8ca86bc6bcb32b5790ba9de57db317945d810568a290f2947d6659d1e559))))
(br 138
(br 112
(k 7 11 0x2fa75430e4f8d36741a6c3b622f621eae9f90be8d228e54d9d724790bea9e0eb5dd470ceafaa9b020759176bdc908b91f7249d27a34213ac883c83ac7d18ac0b52ae9722ce2ce18159c9918a6eab20c31e4605532fa33a53c61d535757903e9122a64c8314599326e86bd4705e4eb6bd5357599)
(br 117
(k 6 9 0x5393e4c9af2ce04fa8e54c992cc5e4d8854c5caf22f2d88920bcaa651c3d9320fa2ccb9604bd1532b228e30e7c4d18d354c990e49812ce5e57d2da30e6655d2e4c5)
(k 7 11 0x51cbb9530b3664992b26242ac4f84c8c09592d4bd028d531164c8af0b10b52acb93142f2468b50b218a3c8629451762d4b933c087a7ac4b3a1895751f15319d2f433aa9ababc9a277860841b1233a574514c10a28d114f315a72e63caf20dd22455c52851487062b9a5e4a522c314b50678abb1268c8b30cc1564e7)))
(br 162
(br 110
(k 7 10 0x2d6d299d5645bcc90a50b11a4ae9670cc9595dc73b3a3e8654a51922ee4ca1a18642ccc8ad885b2a2deb5ab21d66496619218167559199199574b38ac8cc9591343242d6747d0790b5b324c8c943413ecc88b94116f5ad592cc9d022da313e3250d0c915b2de5ad592ccc1)
(br 112
(k 6 8 0xcc98e3ac2c43ac992ba2f247c8695a42814ec994a17228cad8b331c45cad84f8e72ccd31990cc966d68528bcb42ce8c39590995e50d3ac9d)
(k 7 11 0x6d0bb8fa33a604b557403c912ce8fa0c31e45a9665685dc32aba6749d0c3af229c3a2575792c4665ad1871362b2276bc94e04cb3abc96abb8366b3b1e17959d7709f16f43d3b30cc115d33a0ac95a68a3e02d62bd7717747cad3059d5e4ef0568d09666985698e056cb9af2564b334c1e4ac8b931c850b90b95d4b51b916b5641041863485ac832eaac95a57579304e7)))
(br 96
(br 174
(k 6 8 0x1d61ba3ad8919d0990c39d63498abc87785988f3acc90eb17330ecc84ed916256d055d892da8f8c511f2f22e6629ce166199234c53acb9)
(br 186
(k 6 10 0xac854c61b4661c172e88b9b0233aac84599351d7903024eb5abca9e758c299d19d3148f8325811722b2ce86158133a4e8bd5e4ef05689d2e453d590b91470eb5659d19d2741a4bd5e4e7)
(k 7 11 0x1462b27f88f97915911f2e42b2ceaf24188f8614ad33abc95957c274564274b92d4c539c2b22bc4cb3a30a09951ca9b3abc82b26dc5795a2759d2da8f82da4696a1b45ccce97d274c53bc2de21a61b460ce992a98af8c551d8716718aa785cd4729e2be6bc2be348996149d21a30a16730aafaa60d23242f49951d9d5e4eb)))
(br 90
(br 192
(k 6 9 0xcf18a079345591750ac9666297215639cc284f44f577344a519e7785e42659d1ec2e4a38b987fa7635aa3af2d982cc992f45e43bc3bc3d6cc2743bc4789d144274a567451c087314ef54d87324eb)
(k 7 11 0x3caa6ad85e9a211e294cf02244916d18a3cab208fada62972738bc82de5c4adb3a3cab22da5c8bc8b895b3c2ac8312f42f2289d914f0ceb525b5870ad5e5c916d3b219d5b4196c42a6dc8850a38812b44eb3a3c9927588f89703c9a6ad8cf0ba8c52e4e70b9054cbb144ec9920ce992b68c39720c5c9076595325b13ad5d))
(k 7 11 0x4b95b0b9031cb32e4c539c34c43c8f0519a65985c8ef1a6ad9c233243c738f73745e4314b90648648d21923eb52192708c397206e9d9654c918930e5cbc22485e47b47b2643563d862b665c83bd7728e64b020ce91e2cce107d0879666e83e8e13149907d0ef314b91530c35dcc9664eb))))))))
(br 186
(br 172
(br 120
(br 118
(k 7 12 0x13e17756c3158525c754c99823260fc53ccd8a7b4ed59771931530fc30ca99456acc28c984f942bb92e16a05d21c3e9421631f4b90b91e4cf0a291e3145ec13ed58d7b2eab945284c139c047b564596a314514c10bd0c31af54c8b33cff18f13a1325e84c96a21a47845822cb51d422c79314eb)
(br 94
(k 6 10 0x39c39cc0aa611615739ca130c2a6c988b344624186249ce0d166cb68ab8eb5cd536541ce1ce30d0f55d6b0afa3e0c339ca9b5ea78e6875b3a098ac6879de0ce985634738eb64c0cf634f71d64590e69541)
(k 7 12 0x3443445c8710592044c8608b90c133ca12d42d4c988b06196a16a73942628b98b7b2605a9ce50aae3363dc7f8e719369cccaf63eada0a5b52629850758e72d4b599504598aa0b3a4e873875822c24c81124e72d416a679a219227462867842ccf3240508ae31e49902738408af8fa67892264b56542cc57ccf5ad0d)))
(br 96
(br 169
(k 7 10 0x3b4c486f4ceb46c987358953c18f73589067b6613364cdbb1eceaf2063d3339ca102d4769ce99b26c281ab63d3361464c36eceb1ebca9635661468cb5ab619d64c33ac99d633aa286e5cd2ba1da1360f65a95acebaabcb362f22f219d5e45f7542f2758599ce45828abc9ce1ce33c4c8ab9da30cef28573)
(br 162
(k 6 10 0x4496a264768449cd23e5e415b7345a9ce2d65991f0a58cdaded78758e764c336eaab6bcb3a568264b30349ce264a11b90adb3250b9a1d11541a42845d2b468899674dd)
(k 7 9 0xeb15d1da73887887abe6383ad5d07398a7689990f2ac57c7695d10f45cc76640dd1cebd94219b18f7457964c061bbe73af2879fe13e0ed284e70e70999ce5084cce7754c70a139a0a13b56d073bd6ae8ea98ecc866d6d2fe22e42d735bd5704e8ad0615332844cd933b4e70b58dc9af64ce731c30cb590b5bd4f)))
(br 192
(k 7 12 0xcb9450e719731ca996f1933565bd7f0454729ba508568a29ba5988a83b4eb2d4c507596a86ae6e08758744744ee93a6ea8a0c93acb50269ba33c574b59661ce509ca2ae346a2afece834262aba1d63263acb543419ed08d7b2629654ceb6757903ac9d6748684c97a0a9b26759da45585)
(br 204
(k 7 12 0x1a917f6742b4674c90dc8a1734133009d16742823ba4cb3a4e9baa2839cc504c98e6e8628c7266635534543ba3b43755d704375a90ed1ed6ecc78a596615d7b4eeb824c56d0599320879310c31ce248fa448599320289ce30cdc887b923e8f25682da009121866e4e48e4ada3c8b587b18642ca9932528428a28920ab52d7717354ca1674e5)
(br 60
(br 114
(k 7 11 0x15f2ae2f25742b5c153ccd82b5c12f215f2cd6d50470443d9d2aebb85ad412ee15a3267256d39cb9076b820dc95ac6af22f22b65cdc9675451790b99563b56d29e11e4c5571c117963c5b5b978431abc85289895ab68634ceaf2a294f7256f053daf6a452c376d7ab65cd9d0284ad634ae8c9ada0d7b2677822cad3ad9d5e553)
(k 7 13 0x54da917f674dd054cd30a531cef02e47b26232622cb3043b3a6998a0932cc679a27384e8c6c526ccad9711b315356cb8b7216f3fc434cf2b65c59d061ade19ea99921fe073b3647aa618a2a64798e1ce52c33d53434ed3acb507f8d31d66e83759d0d49da868382ca9ba59ae618d3bc758759dabc8cd81de6898e34daf0674e0b2a6eae60ef344634ed5e5f9012ead98e3aced1a90d35fcdd7854516f0e704598a374eb54d15))
(br 36
(br 240
(k 6 9 0x8f979087b525e54527418a738c79d618e19755c4358f3aced2d42b674cb69424c42b42b4a17540a9942678eb5e498b1e55ce5)
(k 7 12 0xa7821e6e8eb65d9d19d3b2bc83acc90cbb3a06990e2ed9d56cdd5141125e8a288733c15315c7d1122a61cc5c98a738b6854d9d2b43525c5f13aa1fe0b4204532b6ce98a21a21aad9712f4eb031c8f18a1773e24ca1a759da5a85c8132629d6a9a2a33a4c40face96a19e1f49895a0dd1f4b783eaa65e867553056b3aa29121535b4d787541dea997b08af206bd6f845450ef54d9d2642ba2bafe8fa2b45cd6d2e4e5))
(k 6 9 0xdd0769722e8ce9152b49d0d11ce3b415a649d65a814a0cc2950f5bc688d214a10f6749895a4487695d3fa2a6b68ad2e4e5)))))))
(br 188
(br 114
(br 169
(br 201
(k 6 8 0x75b3a04c9dee682ad915b5a70871da5b50b0ca8e8b3a5b5330c11723023025c9de42cc70548c12942e4549ce33ac09d65e82e4b319e0ef2e42643bcb9125c90b68a78e67382b4810a5264ef1e432a568a12a58d)
(k 7 10 0x32a2e645b1e18f655670c79677642fcd390e352778a2a2d3040ad7645095267b5e16d69c1a4bd0bd18734e2f4e74cc2e62e4ef1ce638c38c3b4e5cc734ce97a7580ab6bd952b4b6b1a8a866c754d4b5e8f87d4ca932ce8ca99d2dadc859ddd3b202ecbd2a5a96e43dc654ea82f47d2dad49de4cc220c6932778f7195754b3b220ad0eb0fa548b69724085b4b96243ae779a717a42c998055b))
(br 183
(k 5 7 0x2e675885ac6216216c7885b360a516b21d0b56d450ada165ad4f0eb29e57547)
(k 7 12 0x988f21d6af88594110b26464c6951c0af8f273b566054f043ce74c475854ac6057c936acc0899b1e7390b53c0f67590b51cb904d030467a16ad95a33a069b36b3842cb9b2a66d5b2b58d1b115b2b4132adb9a76852c53ca5bba675a10c7a82085b8acdace52d9319b56d6d514342cd8b98b9b3603b2e6409a139c85a8e0b6b4218f6748139c264c352c0fe3b44c4ea8a131d5f0399ab2b56350599)))
(br 117
(br 96
(k 7 12 0x18121eaf859c5b59377c14ec9ba27f8c7b322b659c7398f51428ac795f53c57c27cb928a336b78588e715d7ac8b0d68ecb3a4355f0e728a2955b2baea866c73ab6c9a8e31e33a2e4c0b9e15a6740b31a4ce93a3b5851450569725155b7547516d0e71fe5991633608c618b69663dd6707454b1a6c782f4a567431ea599b30ec085e9ce3025b4f71453025b4b364d53)
(br 100
(k 6 11 0x19905ccc98f666d475bc186c78ad96d51d4501b5a9302498b6a8a2de53c25c64c1f18f17c64c2f90e0ea619de11e2be458bd0ce8921e48133cb505db3a5b47655d2a427c116568bd6e44d8cf45553)
(br 98
(k 7 11 0xc09321325c85189d09d12419e288812b4104ed17333a6e55b17210d7d4734c08822e40f2269814c4992d40d22e421c61932a9a2a0fe2ba2b4691532de57c2a6e4a9e17215f5bc5caa6678a615333df30c08d3172a9bb22eca9)
(k 7 11 0x13a16766cc79a11cd1b47909d1671162da634350b3aa6ec8f25682b49d2e5450c095a5b416d54c81282ce8c093a0a2a1a588a38f61811767faa64c81e4491325c96a0a9a1a2da249812d413aa98a99728a82cec0aa61cd54c54df30e43522dac996754c51ca99d93fc1fd6f1b42ce7f94116754cbb2a4bd))))
(br 119
(k 7 10 0x11534419e5a8a9a2a628b68cea8a3361b5a105287f8c9aa6c0ba2288ae8852c4c1024aa631426cc10c13b4352a98c134499076a8a13114a6396a0c754d150428a15b44e8ad0a99d52d4639453b4c12e41930d356d532d42b62759d18f3b62a6d3adaa28514ad15b15364d6d304c9)
(br 118
(k 7 13 0x73ab619905c82e4e725c36a8a1ce42c3696a3cab6638a981a5d528c43467486b26614b50ceb2626451cc28a395364c6931c5ec3fca7b422962966397b64d6d02a6754ff22cb50b99fe53c64d475ec54c18a3a9ce42cc72e439a05fc5364ceaab654cb3c3a8683fc85c3a734ad1b91c1332336c8b266856d514c1)
(br 92
(k 6 10 0x344b515316a0a53444316d21a1f45a8d11e41a156c4917a4e98e152514c285489d2cc989a60c316a508ea85a942ae8a98c72b64c4b695a274c1)
(br 84
(k 6 10 0x20c6794f063c67aa67bb4627c0da25c9b14f1ccd3050a9e4347f8c08a50ad18ead8cf0a51860923ea2aa997a14a4542ba8f97f10d0e5f30a295aec9a228a3fc5b62d1a72ba27422cbd1ccc1)
(k 7 11 0x2b627418a345534545b4c296b19328e7f864c618c9ada0e617a3289d2953319314a326b698ea9864d6d514c10879a30439666996a18e12656c6796a6885141460122c685931763421a4a10a51b91425a8da2daae8294c72a63fc1fe28b3a5b4ad30479)))))))
(br 196
(br 171
(br 115
(k 7 10 0x1826bc8f142a98988654a15b4f118f1850beb223e84e98f285af05e9e298833c1c4bd2d433c4d9a286952054b7ae683c45d0f116a305c91cd30ad791e04e9822e858c305fd174bdba61911f421dcd30ad79421da5ad0d0d390d2d4a796b4c4b9)
(k 7 10 0x59c728172b398221a366325672fa7884785b97d47c5f454cbeb22336b6ace72a1616b366304b90c797730c2da619a20b18fa6499e78a1e1a343c366b393e13e478d199e17d1856bc8f21abb86bc8f17d4346356754ceb0304c32fa4e850aa62da788c789f22e2de16d3055316d262789864c8c784e93e07f2962fd770cba96c79860b53c458cc133cb90c896d142e081e2e6ab62bac8b5e0f15b531324ef))
(br 169
(br 198
(k 6 12 0xf115a2e6868c381992e4e51e22a5af47c6bc3c5876e41528fa9e1661e286ae6e68788788ef52ccc8728689e24c88a8559ca142344142738ef5acf12e42ce5d816a789ce394a12a56d)
(br 153
(k 7 9 0x608e50ab3dc31e699871d32846ac2959130ad784b8d31856bd1f3bc434598b699235ed5821c8f14a2ce5db1e2dac09d623e6c4608c2a962dacc85f51f15d2fad795219347c142609af23ed588f8e6b5ead830a76b7a5b5d32e4e7)
(br 117
(k 6 10 0x598a7baa167654a781de3b99535e64b0edc873daf0c961d731a90e730e1911f4c2b5e47874cd7b1e30e6bcff2cc35e3da1ad585cc7b332078966cc91216659cc908f3bc5ccbe9672ed6f)
(k 7 10 0xed04eb5e34e8f9de0c139c2b6498a517a728609da5c834e8f9ce54864d910c9b22b787047d15a0b9b2a678ff4355b072ccdb22b7847cef56ca30c9ade352d58caab614f64c5755b2e41fe6e95263baa3aa5f459cb6874dbd644c2ade2ee53c1ca33dbd35ec88d7b0a2da644c296a1af30ab79770dd2a4c76adb1))))
(br 165
(k 7 11 0x5b5810a1305c10c696a989ce0ae9ce8794f31c63c3b4cf0ed16d704989ce21e2b6d29560a939c8b98ecc8618b69810b397a3b58f33c1da5083bca7ab65b45b4897042f4186bbada989ce7880c114273a9e2ee77ab614f56d310cf19763d675f408533cf11821e2c684c56d6ac1d6608b19e2ad85b4c131a2dad58788c6b565cd5b2643742e6c396d4c41baadb5e0b99ba2e675b42635672a4ff)
(k 7 12 0xb7ada05bdbd326548c9b9ab69671a72ce1ceb9a62b183042666094215b1f4394a16bc18299a3e16a989ce0872dac99631632a48b98e030454b72c9a2e5ad6f1810c92d458c4e86e9ce3aca90a12ce4c4c10605a93746bc2a51f734e55f4186ad96316369c34c5f4988cbaceb1a160c6a62b196d63c56c2b63eafa5bd6b3c54f))))
(br 204
(br 160
(k 6 8 0x3747885cd9528a7286e8f12241da4e83b5cd1312b4e50ed3c4b90284dd5cc28a6eafe15a5742a6e695d3759130a0b1a62514dd674a9)
(br 184
(k 6 8 0xeb0ed64c3b4d31af131674574ceb52a58e6898b3aabab622e3c430ce715b01d5cd2e4c13b57f16b0999ceaf85caba5143045483b5453244ccae8434c13b4b955d91)
(br 192
(k 7 10 0xabb422c454ced0e70dc9a1304ed4cc6143b4b15ac68458aba3b2614b68b68296c9adad087215d3ac3041f4eb3145acf107586a304dd2c4a90eb076a663ad5d28a2be35e26ce9abaa58758614ef1473ad9b0ef087ad6c89855dc16e7686551f3950b55c454c987f8628b33ac8aae62da84c74da32ba19d5dcc9ad6c88ab9a315f4cd8554c991451e23bc21a16d3bca1304ed05f476adea999519118f5b53304e97254d5d3acc9)
(k 6 8 0x7257336655c1ca1ba3954556c1732a4e755d170c10d5abe0dd685b152c1825889955cc31450e755c514779622656b))))
(br 212
(br 192
(br 84
(k 7 11 0x26654da73dc2a65993131c33c3e65c47d2ccd1053d3131cbd0691173fc69854ca30a14ccf737428a3dcd30b892e2d6599ce16d53cea8b5a8a2160a6589716c4cf3c42fa6743756d514e50aea8e1872ba51cff07faba67899abea58c38cf2be51c99aa62be2627395353ceb)
(br 100
(k 6 8 0x22a15f3acb5075a8ae9843cf129e336a28a795f1773bd536ac0f159d77167514a7b2e0cd98a75875afa0ef2d5530a79d6a28be8d88eb3143ad6d3c547)
(k 7 11 0xbe8758f157c1d62d4ff0dd0629d65a8e55f41d6c39a33c54b0f106eb5abea9e36616a1dee9a6616642c64de751c33ad999b16d714dc8e5afad5aa60589d6b68698a99d614e68ce517d274dd51415f1ecbfb4e0eb3157d0eb0cf3c4728b88c721ed58bbb2e1ce99a960eb69cf393351c3cea38a79876ac1d6789152c418a6b57d0eb296b6932a98868162fab266856d514b9)))
(br 184
(k 7 9 0x13a75afa2ce6e5450ed07d2f43b41f4bd0d4428878eb10adc99d3c43b43b4b50b528afc83ac2e9452741f4ea85d2d5c914b061dcd53cbd16b0c899e3ad4f5f43aca39453b4f12e43fc69c85afa3443fc30d7d2f442c39a249ce27430c69830d4f2966797a788a79cd0b38fa29e62afa18aae87f97d13352d9d3aca9)
(k 7 9 0xb50f113e34d5f0dd08b96b375675143462c4b50eb15f39cc352c6ac37468c0b669bbe6457d39d4f03f2a2b3aad8be86e9675144343c82f5d923cf16acc917d1e20d6a8ead86b54757ceb03ac7951429e28ad5947764a937499)))
(br 220
(br 184
(k 7 11 0xc50fa28a568be8ff2f40fa744c097a7881f57d15a3a22cec797a7583bc75a8e66c29e7598610d28a60853ccf2b678a166485a85e952304304ef02b6c99671e44485bd851c973475304ed059cc28f230ac096a2a43b4c13ac39a0f2225853b40a96f414f6bc7d215cd30a5e8a394b1a355d0d3c4b9)
(br 192
(br 100
(k 6 8 0x1d6a997f06eaa6b381d6b7afa3b54f7042ce75874cb39d6de878a2ab68be86ad6753c4346bd470b599b6f56f55c37459ceb54d91)
(k 7 15 0x14f5b416d174b51ca0ed11f2b486b820eb54cab88695ac881d67754f2d6788e50eb2d476adb04847cad21a18221a56b2216ac28521c859ce50ad322be8759853b44544560911f7256d2642da688609ce0b395a1063a855da728a738ff304ed16d3942a652d870c14cc30451c7b296a79d634868567157072336e5852deb18666da15b43ac15c5287593e6e85b4f10f13ac3916d2fa4cb220e991f5b4869ce1675b454d0d3ac264dd614a9))
(k 6 11 0x224a28e696d39410a5e8758b1a1e0d1685675b4f10b38c7878b426785d9d61d62e86d5b42da758e52b43ac1d6a9976284bd0c899d29e54c395637cc11659d532ec39c7283fc5d3dca1374a9)))
(br 228
(br 92
(br 184
(k 6 11 0x6883e8ad34ca910d0753145696a15a6080cf55ca798a5486142e98a5a830d0d2ba609d60569ce30cb50ad304ef09d0629d65a8435910c9b02c298276843da3060b5ee6817adeb9aad83e8ad957435910ed614f1)
(k 7 12 0x5e8b130e17aa78c3839d575aca7b221ad15a0ef1da4c98a1e22b42cc3bc7698a4c8778629d664ae6e08b594f4c42b4162325532ae86b220eb1d439c2a4eb1ca5b8b5a1e2a6c9ada0569ce5a853c5696d3ac990c9aa62aed78aba1a0b78ea64cc1314ed61581))
(k 7 11 0x1875b428e186b79d63bc274f16444cca28be8a78a655c2f455ccf43c07d33c873dcf1069a2610d3050b3b419ece8ce96d23c1e26798a28e2dab7a6277853c9d0b689d55ca7ade0ed55c30d4f3c41735bca3aaea28598b698a1ab2dec88beae6ceaa675b0210b6bc705970f10be9de2fa75b56ad85f54f10d10d15f78cb12165144c54f6ac5f4778ed10d3c55764571))
(k 7 10 0x28ad58b5878ab610b0dd66d456ad9106eb82514435d30eb0ceb22a986e8b5b3aa28f151c434a287587794264c5ccafacea9b5608589955d7d02e6caacecea8a2ae86b2ec0828e75afa042cc1434ed5141a251ca797a18a42ced14721e3dd0d3c571))))))))
(br 171
(br 196
(br 174
(k 7 11 0x6445dcd791e1ce28c9994247c15b66dc123e0e75dc5dd7f6bd990d30d7a6611f6fc47cb734d9931c2fc2650f0e5060b4a324ef70c4ec8b96b08fa1637445cc170cd316b4cd6f0e69ca0e756cd30c091e39a5c8bf9af23e342b39a6d9813a134b97946047d0c13d447c39daf734744305bd0c13d5914cd7d05f4b58cdadede9af64553)
(br 184
(k 7 12 0x3ad331333048a88b96709d17219e869d66c859c4f8bb9a23bc23c23d8f3acc3058d0d23e6886bda363c664b1ad608f304eb0b698258cef33c19125d7709f56c2f429cd30b93b4c10b69822bc5cd6333d0b04f91e0fa27ca10ccb3a23c13a6187d284a908f17b18d6bca1185434b939cf1)
(br 182
(br 202
(k 5 8 0x1da634ccaa6332639ca392322768b9b1a15b66c4c573664f10e519258d15)
(k 7 12 0x31c304769e2d886c82ce69b365cca59e2c6836439d154cc3b41ead8873b021dacc9821da182d89810991dac69a615b5f4b9ac67882d4c104c4d33c58d7f45d0ed1d64cc1325a9823646340a94c4711121f4b53c431c758ef054ac678a2a1da16a608d90c74542fa5cd630b53041b4c69a6788ba37a36431d150f698d2f40e758d151f4f110dc9056cf108f2ce72a161e2878788296239916748f2627789d877876ade63d533ac77))
(br 172
(k 7 13 0x19e39c7684e8649a67580b936e4cd673b5b51674f43ac3b48f2a61673b4c7674c101a49d3ac54ce74542ce4790d364142cc9811b21c330c6993323c3046c89eb020ed3056f13d1313b5992e40c169ccc9ce2de8598e35e2c642d9554ce51852c6050b0a60b4a39a30a4b8285af0b9b4a989ce2ce759da1736d43b59943410b6bcc119e3ac2ce2e6b7b9e392b18739d76ada50c11b2325996745fc64cce99b0eb6bd67634f1)
(k 6 7 0x13134e0e75fc7798e26619b45d735bc3047382666cb4a75a1a05ab3a59cc119d2ce8a8744c0b3a1a1605673957d)))))
(br 172
(br 96
(br 115
(k 7 12 0xf118513d6043329995f7044ccaf8f1674574a28f17f45d0619e2bd87883f8a997e998a506797a19ea295330c5cb5e38228ace82944eb3ae48bb8ae94f5c4bf82d4bd1dac2b5e478cc9150a11861265a9e29881533b5bd0b567581153574c5)
(k 7 12 0x2ee1721ca186689e28784f95303148731d9d15357431c6849f5141a65cc25d930bdb4ac29da06290e7698e13d694d13c464421867af61bd644ceb5e1335bc3b5af0a55eca10ed35e479ca8588b85c87b09b54ccf13b3365dc4ccaeaa64f84e83bb3a30ad786796f4c443d1f0a588333ca130cef0788f22ec31e6197702d59d3b41864e886e4822d532763b831ced2bad791e27654d670cf314eb))
(br 206
(br 120
(k 6 9 0x1af39d330ed16a18a1ce5a8e2265850ef0b539d311951775ac0e5605951635ad0b097061ac65a9ce0b51f4619de678d1933073baad28d19956044cc539f334c32e4e8cb94e2d5ab0c5664eb)
(k 7 10 0x39cc7374664eb0bbb920cf3bc54ce71a30c96f43b44c8c934ceb604b50274dd0ae93abba1e09d16abb9de1ba738c09732ce75a8a11e31ca98a99457e442c264a9875ade4e86856f23c126528a10eb0eb21439cad1e41ba858eb264c760423caf83bc47aee4c4770b7b221311426386ac99aee4eae62debfb5ecc9ca05285294211a5dc6791e859ca2a60c35bc59d5323c6290d3acd9))
(br 86
(k 6 9 0x628629a67581531e5ab3ac73a2a0c68f20fe3b4e2b329882a6c68f20cf42d8159c21663842d9554ca13941d68683ad6739a6458d18d3921cd654c68f21a363581764654508c0afe1ca3b5677b545)
(br 76
(k 7 12 0x2ee78a1e42c5dcef0ef3ac5b48f90d7243647881f49d39485854da713e5dcef1fc3948585dda513a77834c9f15330ceb1a41d6434216b997f375c10dd64545075a8a163455c906158d54c2feca98d51479072aee0ef5dcc715d54ca2b0221e27a2eec69de10d10d6ac9d0bd34ceb3c5d907f0ef1d67894504c47f43c3b4eb6fc7243c47f0dd5142ce9d95f3ac4ecef66c2e6768b6876b0a77aa630a0a1394dd42ded)
(k 7 11 0x364364a10eb2d418a0f2d58ef07f39cb522c3741716158d27a434eb1856f428a3c88ab923c413e759b2d593a06893e7890b1de5785782e65799e858859ca068aee879c235e0b523c394a14542ec5a99e1722d53139c2ba4585e94e2da5a9d61533943ad4502d4ed63421ac6c221ca2e6a2bf23c81cab3b1a28a7693d0af0eb2d50d6042d433cd109e99e8585e8b51312e4e70769ab2742e4d33acf176485)))))
(br 184
(br 108
(k 6 9 0x4e90d1ea0274c31759d0cf214f143c0bace85c90a2e6344f542c27c2dd770cf33619e765772d457c57c4fb7e66c1a65baee53859c9f30ceb)
(br 204
(k 6 11 0xbb8c9674384738ce9d65484c4c99b53220ed3add9362428c6832479152e68af2b54503ad3314e3b4853c4186738ae9d60af5148904344fa16768769de3acc9073a662da618274f128a76873873b7e5f55d2e4c1)
(k 7 12 0x304454c728a384182388a2b1e758758b690a2da609e204c4e69a6418af5144341ce18a57ced0ea5a83b50d2fa4eb0207393a62aba60885831a78a1aec8a295a1bd2fa17d2da5ac2a715810769ce04f9e276a16a2982dc9721d63048a95d07795e1d618276b9aa285a85e8ed2141676758110d514c13c40eb22c57b8a057875b9a69a8a454ad07ab5e302b790d087a1a78982e48758869824545b43bc75b9a1de57a8a21621a6044556d304f16e4c9)))
(br 192
(br 108
(k 6 9 0xcc9e20cf3c53d2ba878d797329e0c9be6326ddb365cd6d2ba8584c8e535e2dace8c518f2a6b385a933434eb)
(br 204
(k 7 11 0x15d6cca283b4e52b457419eaeba26e42ba5ecd79423148fb42608608ceada2d66554506eb3a0c52c4c1574a901f4a913aa28698eb2b40ed23ceb2145ac7a476a7a0ed6756d0778eb23d5d304c91ed1776741caceada17d7645ad9d51407aaee7798217743c47d0b3740c55cdd30e50c13d4304c926ceb57499)
(br 100
(k 7 12 0x59d7d16b04289d6559d10f4c442d673c43c50d16b32a322a386556765d451452a6ae833ae795e26269826460b22ae88682c6db91e5bc8685acef0c33ac37ebba1678b3a9e8ce842cf11de57887ac61533acd302d5313c42a652cbe9de2a67591e434c15b5c90868b38993c5d90eb1e245442c778479d660ada1de2fa1de3ad6d3043acd3515b9)
(k 7 10 0x85ace21e1821826290d39c31e609d6b686e8758758e21ba85be6086b2ada9912dae7a8a21a15a265310997b47147681dadea16266266824b51a30a982b684c87295a2fa5b4c15140e12bd4511f18a1d6f68b6b8a4c82d41325ab8ab688f8c5574c1724b9))))
(k 6 10 0x78b222e431e1536c43b4c16454510f3c418d1e4ad0a2b2260972dc86e8ce8408a9172569ca0b9264f10990738996756b1bf30cc16656d)))))
(br 119
(br 162
(k 7 10 0x609725645045dc67864d7356c47ab2ce8304b919206095ae0864cd29335cc6955b675592841825c856d7d3253118d22a0d30d320ce764c664bb873d775cc2debb8305b964d7d54c05095ac6860b3abb8b99a564d591b91ea332ec99d19930434cbb8c369469c1b45f5b75dd7356d79)
(br 174
(k 5 8 0x325b11472a68a8564c4915028483394cf634d8aee08f8d4b3aa993b6255b)
(br 120
(k 6 11 0x6355304c4990c13255329ec0816347d9718d63d5329ec4ada28e53d7113105cb1a67a8227a1325e8609cd2da6750f0c14cc6944c4990274b917a8f863d9b4c58905aa6233d9d63559)
(br 114
(k 7 12 0x17d064d53634302a9b760509936355363c505635b42de33c98858d8d5dc2da4c98d18d7342dac08b69816359118d5f59354c0c6b22c9b02a78998bb94f0b68da9db1aadaf21936045bd0f19322a9986656d0a98a994256af24c41935bc8f27654d9d63559)
(k 7 10 0xbc9a6a994f14a33c31e51c6145b4a137e18a2dac8b26bcaa618a5e54f19321e4cd593044c4ac9470ac98a1ad5bc638c697263c18ec696d6057953c604c4834d8d2e6ac8b699d18a33a6b56f0f705cb2669b1a3626357d18d5cd7954d15)))))
(br 123
(br 115
(k 7 12 0x29ebe8ae8395336655314f0d1504f162418f332a994f6e453d7115305ddb11f4f150456ca785a98d18f4cd53624a90bfab60bb9ca3051f31ea98368c553c28abb8a2ab618d54ca2a2a348a78c08674c494ac6aa654af20f160465c5f878b1e9985dcc794f54c8682d4b33c41a6789361ca2d4a56341666244d9e2bd8c797f51559)
(br 105
(k 6 14 0x10e1b478828a34e1b2448a2982ce9815dcad9562dc1e23e8b70c11e243ade28a0c12ac6cab210ea9b1e478bc9670479561824398aa78bf)
(br 95
(k 5 7 0x17933a47d333942fe998a094f58c9b039447c734cc374992acaf)
(br 85
(k 7 12 0xb78b3675590a96247d0214b31821415dc6923c67829d1f0a10da22e468b1a7a478cf29423e998a0ac64d826454ac6579b21894cc58cc0aee22a26c2cc8714508754c8f1632bd8f0564b364c0c65aac62f257ade31e22ac0a9e085284224b50b1af62d4a905729458c9b15e679ca33629e33c0af304c9153565bd2762a6b7b0219d6f46156f50458c264a31531533641f4a36c458d7b624dd)
(k 6 7 0xad9ca1466e90ea98a9831ac9aa67288e22a192438dd0a9b12312529ca2a63664cd171632dc5b08f9b231e47ce50cd87)))))
(br 115
(br 172
(br 96
(k 6 9 0x13d604ae88a9810c0b7e53da731ccc8998b197b30c4f4b93c470c63d3354c15b704a116631e5fd9d1a518118f64d9d5e545)
(br 196
(k 6 10 0x1537245cd810674493944484cce52e5990b18b19a531a729420bd88d07f2149b08b28450438885274bd1a423e599312e4f1)
(br 86
(k 5 10 0x17b19d634c09b531c284c0aa615b28459931664e5047d8d2e6a9a2a0e533c5dd8f10d2f28786646d5fd45)
(k 7 12 0xa13c43144d96a1e21e2de93a28a22a36a728f222a4f42d50d604142c6898b2a16a558344bd16a4d8274b32625c9e216a16d2d45e9e21e24e82d49313a6985982cc79302302da98e29ea98f13942e599714850bb8b18d3604b50d351428ae483c89d66457d8119921484457c5e89d7242cc6e8c8942cc8927285fce53321632d53105148b28458cb533c2be999450156b196ac68afa6643822ccf30cb33c59d))))
(br 92
(k 7 11 0x2b68f95f2cc678c0872af2665310b18adb522baccae228a3957976415b47c20ccc9814c4e510d07290698a8a56853c599310a7b1aad8a995b20c56d333942fabb88f883266adaba18f142a994f153504f16245e45e4690a79456046041da41933515796e4302575470275c96054f28ab883c54f13354c4cd5d624c1)
(br 84
(br 196
(k 5 8 0x1315b4f113b56cae83c4608c6b9e678999bb1335dd1f0a138ec7aa61066345f5811313c54f)
(k 7 11 0x14723e322c79b354c47d4f0304c553d710f128aa084c470b0230aa08c08b8a3e102505311852e237ac0b8a388262dd8e16046f4a3ae21e21e21b8989a6a0b3a1772baa08ae856dbd3c4a2ae20e1366678b8a62c090ad4851c33a70aba5158106743c4b31f45145149d22d475c40dd6755d50599019ea9b1a2fa18f4cd53664e50304851a6a994f60453c0d36e470b1aa9a2a0d363c10669a9e29e5fd5b51579))
(k 7 11 0x3c57128215d29ebe831e72b32504aeaa6060b32a994f0d1504f162415a274d30d34542cc988569890ad125c90316c45146dd53604e50a9a2a29e14f31c99aa6c0820d4f514c11530ad9a6a2853cd34543b42d450831ca1215c5070885285b114518f54d9d1151452a6dc822ca520419e43d932eea095a728558c718154c0ed20d4f514c11e579))))
(br 135
(k 7 11 0x1890e530a374c30e12ee3755d033d5d36430a5295d3840cf565b90b7a6233d8f3944c4674c995f065d9d5b56333cf1504604634a0870ae231ac0b720cf3c44c4e56a40b92bc699c232672af22823020c72759d5dc15ac68b39ba1775cc64d9b674e50674c6ace679e2ac8ac91519e33a604dd575451310578d93845e4e547c1baa28618d928a708f16e43c41868a931394708dd6054f)
(br 133
(br 114
(k 6 8 0x1065b8fe47c32253dc30bb5cccf1450b9aa6bc833d5362466c33d73565770ceb1a33ab7834d8d62417370c69b1abcab60af61c06755968d4533d730af34d93)
(k 7 12 0x57453c5fa8a16f514c706397330ea985fa9e18eae85f85fa1a2de63a8a6082bcd30b78ada9e69a8a0d353c664c4aba1ba18e69a8a6085785148f15e2b6a796e1535cccf364f50b50da14718cc11632b65e88104ea62304a700a31d4b92fcb9982638d90ac9822b2bb95b3442b65e847ade29e5384c4872fc4c45895e698514a3366282b18c888fa9e1862c65aa6215e58c61b0a56dc3030cb558cbf0ac8b364d7333cf1))
(k 7 10 0xa795d1311baa28af94f2ba29ea289b3044c4cd8a7b125dce51452de326a38ae9622f2574acaee708c095f18153c53c5f85e9ca16270a2e29e29e478624e52bcab0768f529c2ccaf94f51cb7046857a825ccaf8e13640da6445f9732be769822c60da5f8c9ae657ce533d13)))))))))
(br 96
(br 176
(br 115
(br 188
(br 174
(k 6 9 0x2d441234f48a22c42bcba9e909d19f3d24698a348342ce8d919d1a48d13aa2810a4ab1239ad08364950eb452276d39733148d0c4bca3126dcc59a125434d1489db4e5ccc5274b9)
(br 190
(k 0 0 0x0)
(br 206
(k 7 14 0x3445ccb51933a216a6ecf954c34eb98c2abe1862be1666296a9b953565810d10821a20d43649520c2ccaf5141443485a8c31d67c834a8e18e18e348f929469c7a45102f9a234a8a06890a15f1e4e50af9c54127247915f15e2496ac08878c9a6eba827c5ab26a2ab25682be51c6960409f20c2ee9b95e57d812eaac97a1f251c314a505acd369c5d5735140d920caf85282c90e62b0216b0c378cdb906685450d38d2125755649d)
(k 6 10 0x1b222a30abaab22ea053c69745752e42e65a8af98554c34ac28b1b5ea7b02018634ba25caea06996ac59a52e61a76bd4f17354d81275ad))))
(br 98
(k 7 11 0x2ea05595abaada0f482d2d428e124b55b48d0d10af1d65a95a16a53c9d60416ab68dd13a3425c55d3640f25a8cc9a15743426655d23445ca797d02fa34b5a22ed0b923425c5995749d2e42d45d4ad16b22e4e8a79ba5b559)
(br 89
(k 7 12 0x5b454c5756d6242d42b4c30604b55b4a29a27c85e8c322e312ae9e50c5aa616aa382dc9db129eb020930a3b164885e95e6884497b30c57c5796ab686e8d093aa29b208921416b2d56d0ea8a21a462d8904aa3ed0aba2e82d55d16d2ba6891a0c35ac4f5170c331668416ac5a7aae93a5c82fe5dd3d6043754513b27a8b8a28d109e926274f10c0a7a5795f5ad59)
(br 143
(k 7 10 0xf916b1811b95d54f2e40d32e54f2741e2c09870a3b02b587c9592b44eb3a175564bd14f1631a65a816a2e9721592d461d4f2b4c35b43ca5b58918b17e6c8684c30b5986438d0ac63321a22c661b124681864198b2549d2e55d)
(br 197
(br 71
(k 6 9 0x69aa661c2f4859a20eb13a5caba1891f21852e49d6b4aea9e0b513a344d91f215a0b534c9d2e5470699a20d3364bd08b22e4eb421a2604528b19991af60410e58c8d0d32755d2e53d)
(k 7 11 0x2da2ba794b6b1209f29e2d4bf09315634cd136453c2acd13e40ef274d315d0ad51c175274be95d34c6f53c13e7583e49334c2da5c5b90d33e5471894f4b515d11a2b461cc095d4f4d12e42243425b49e8c093a6c97e0aeaee8b858d5d17406f2549316e13e6c93a5c86255d0a51e22ac5ca7a0ab364bd34459))
(br 71
(k 7 10 0xbaab20ccaeaad9470625a553c9d6b414f5d430e16aa79a64e972be83646509d8d093a5c92aae830e55ac62b216a09d1bc5aaba5c9a602d4ad18180da35646048b9872ba5c9869e84682d4cf30c16a4385655b28e4e9a60b519e4689d2fc2c65285285a1561566985b98646864cd90ad956ac97a6882ea5a85155b45c5156b564344f92b59d)
(k 6 8 0x5647c85b58905b97e6caba0b5ab25696a2b22b2448c49593740cedd868d3755c71c3b8c0a6eb595a618579a137215720c578896246045d5a32d6ac8468ab3e4d1)))))))
(br 117
(br 108
(br 174
(k 6 8 0x13e33c3fc166a38ff6fc5f1a51a75cc2fdaf4ec16d264e504fb3216664862daf30ec4b025b8c19a12f20f29125c98162567)
(br 167
(k 6 8 0xb39860c32dcc3abe51da518b0bc986c78d698760d450c521a0b769c518a39a506f34eaf93a3126eb5a5b581)
(k 7 10 0x14513a1665e849811434179675810a5302332b6a8e13e3e4045775158704f89908a7949d1812f45143e44fa8e09f64d5361ca705c9596946745bd57047b56a9b0233a5b43067ca1aa28565a50649536b4234a3953675810b884a93286a8abc8295a50bb8f951c192ceaa6c08c58bc9b92654561cb505b8bd94e23d9d21a2a6515870b317213a2f5e50f2bc8a99576c4c3)))
(br 94
(k 6 9 0xb53ca5b55d0a79832dec093206195a265815e46045a94f0618490d226581064d9d54d755e559064c5bb024d85749b18111d792ce2ccc9)
(br 157
(k 6 11 0x33211e2ccc905691e435a330c16aaf8af93a5f463cce82dca993a28a8683144795a4343142dd5f2759d604d303d95a72af21de0d26e859c631796045bccf91e698598306cfb025b48f3255d)
(br 171
(k 6 10 0x57c314a98ee145302698ec98133c8501121ecad6748f2ce08791e6059d68cc30d092630d4f0d78852dca385b5ab54d5d)
(k 7 12 0x8682f21bdd114453d892e42a65a94f14628e379f20d5af24693d5642be479a72b27284e816d54c8f1b4b30b30afaf24f5591465699229e32618769cac91e21a61d7954c11ea9abe07c8d6c586798a193674aeaf2a39a614e43433c868c52d40a52b486aea2a608d675476042b486a8abc827cc91a6c385f4d3aa6ae8868a3953192c3854d8101ecc72b44eb3a1a686af21772dd5d21573)))))
(br 119
(br 105
(k 7 12 0x33a31409d0d6ce986348186ae8aeb3a28abc91e1796042e55d314145674ae8bc9452b45e4ae93a4785f49d2ba628d29d8574ab86b674274192ae91e13ab9833d6d55d8b0cea8a5cd792145e44e84f8c31792345e49d674b68ab9470d78eaa9847a76aea3e17d3ca5b55d05b58b33ac09320b523c23e4dada6481a5472babc8ba9812e62764f4276c0975675a5564bd)
(k 7 11 0x112578bd0af17a046912578bd23d9d14516a53d791530c38875b48916a2dac8a3e6188b89f0ff13b2f4276b98a308d17aa993e5d8ae8a28ba8bab3a5695d47c57818164ca35e41a5675812eaac97a5585e8890af6442bc5e8568aea762bc5e91ece85eaf20bd7a4c8a3e619a215d644558aeb5e2bab987c889089234ae86208b47c55c22d732ec850f296d5742ec58cc0b7e16a2f22cb26ac8c92f4cf))
(br 114
(br 123
(k 5 8 0x15910a08a489b22c6374b70d915e67815ec1a8a5d815e4c9b2344b3)
(br 127
(k 6 9 0x469b2398931932c624ccf09328e638574c72cc0b32354505ccd9514365535dc5eca284c9b2ad9761816745e4684374993641ba2b59d565451e910f23c2f5bb54cc3)
(k 7 12 0x2147904723e06547c9b0bd23c5b48f89315e5993215a5c85e85d059932d3859af66c857830d1f17a1125795a10a2bc5e94e0d969c2c86c8bd15e14f58d8b14f5e46b0bd23c54c55cc30f120d1f26c29c458bc85b55347c9b0a71262ce0892b46b2bc8f9862f236457956878106b598e2d65585e91e09e9b26885594e1643648f62c2345eaf22ba1592f4a71592b56744ccf)))
(br 110
(k 7 11 0xac9a62ec574770b33620b3b0e6982ac2598745cb327c2dc61c9f26cd907f1462b24d82658117606893e4c9664897a17613e5184f966578a298903c98145c2ccd156457410d6947318eb9963062aba518a28a2a1a07906b08d4559cc3364ff)
(br 120
(k 7 10 0x9e89d88d17a7f817aac9667b8234af11f15e5585c8af30c214368ac96d2345e9fe027c83434af1567b8468b90620a9936ab8b5ae64283250d0b9234af0a78a7294bd42ccf18916d5646184689d2e428e6494505e89d675591728b82f4a328a1465149b3dcd3)
(k 7 11 0x14e10d6049b2160a72ac13a539862be53c6196e898578428a294f2349b33c27a7c8cf058d0d13e4289d2fc1452550d27a2742f42944e9f20bf61c9f2dc2945f82f47b26ccf28c09d61c9f0498cf09d2acf913e4d9a60b75dca9855ad629c18a4f9a228a4f51709f09f3445142fc633024c93609f51caf2ccf7)))))))
(br 181
(br 119
(br 105
(br 188
(k 6 11 0xbd54c1a71ee18ac9b3634eb987a8c797739d9154c5b54f6041727384e97aba87c9930f533ad282383d42c93aceae613a4ec53ce75f545)
(k 7 12 0xf91530f155d890559ce3265eab21f219d2ea7c93a2f42eeaeb1229eb88156739f22aec485cae235b162da30a27ac8aae57456c2fabaaae276aeb12073aaec4ae209d39c694bd56410e5bc9e9925c455caeb12276266738cd97aacb3a17232419eab9f22aec497162c8f0f91721ceb8821ce72e6ac98a13d19e42856c872c673843c992b2324bd1453d531))
(br 97
(br 103
(k 6 9 0x2ac16a45845b3a478ba97d4c42eaa98c0a9e29ea2af20f92e6a9a3e2f417622c8f1452ac6385655d0b69f2c08da31217a5b5593c42622e5891735642aeb98b7c063185e5730ad4ddcf14f2de5e5815d4a1)
(k 7 10 0xa28a994f1e42c687823c7b2b64585685e8d633a1a49d2855904e8a121c2665a91e5c8c49590225892b2ce91e15716d54d8947c53c645771750cc9cea2ab6bc815ef58ea2c68783d8abab645a627282deadab23e43e4c882daceb125648923c5bc322baaa68f853d152ee0bd5d55b5e4d1))
(br 93
(k 6 9 0x2b21752945c8ba1562a6564a569c7285dc234f90f954cab34455c514318a354c28a5096309b1daa987694636855d630bd28c2f2768f92faa9aea2ae112a28551911592249108f8ca4d8a520ccf)
(k 7 10 0x1795140f933c8b0a2916116aeae621e67c6754510f1795143d8628a6a7b264185f5450a621e1123dc8f0f6e187a86897a1da18a688830418fe4785339d9354c54c3e49114f1ca878c705bd0f54c8f0579c32d453d0f08faa61cea798e29ac602f50f0bd64c6911a14511cf92ac2347c854d7321c1f25683b4892349b0831560c755c5e5535cd1f026e2ad5d624891f27a8bd33ca3))))
(br 123
(br 105
(k 6 9 0x9d8dd0bc95931464cc797f2cce70a2ab213339c51463c4f49d66c27a4cb4a6cb024884ecf109319e2762b253cf92acd926c514624691892f27384c8c93123025157954cf5)
(br 93
(k 5 8 0x4aa8a6485193d2b654d890ab26eac82eec0a8a728bd94514545ce7)
(br 89
(k 6 9 0x54854dbd2de64823e43aa6c482fc8f956ac9ba16e0ae91ec581b48f264ab153153624b8b0e4dcd908f15e3225f44522e087314b50499e212239854d931f22dc8f344e7)
(k 7 11 0x6307e579ba06d5640f6234e51f257811a509ca2c67c9366c8514f909b2f429eb19ca15958c999ba5b857858d170af16361d332844ccdd133314e7039d4f64c2955306cade1e2a7ac6678324559b237417e2c4c914f624ac82f48d1593e4d92dc23c558bf08d2a62c537052a6e2bcd933ca3))))
(br 115
(br 172
(br 162
(k 7 11 0xad816acb95b1751a5c128415b2fc65caf374ae96639a5d57905d8d35dc5fd5b0490b3844234dd15d275bd0bfab6336bb88798f74c5fc5fd733326e50884eb82de8ba2fe398156688b32340bf5cd332ea4e8c99e9175124ad2d59d)
(br 169
(k 7 11 0x1570bd36ab9861599644336ba95d30219747d332aef58e19330baaf239867865d1f4ccab9161792ec6451f0c0b226794f85c332cb9790ba892b98aeb230094219908fb025d4ad1752759d2da7c831c6c9562cc31e998d366c6059164c604336c2867581645330c0a3e675b51810438b969d755e50f)
(k 7 13 0xf69da4f5812ea57453c5ece506293d5ecaba2a33a37e9e94f60433c458ab1812ccab8604d353da731c18a99861b2e32e6382cd972b60e565cab4ed9905098634c26261a9e2b69d8618c09664c430ac0b3a9e9e2056d7522cc98ceac615b2cdc32d413d2eaf98e61975d4c091632eb18df94f64c0855e49eb025d5f9056ca130c5fcb370cc715f33204e96abc8cea7ac08bbaba6c867411647b2e618578cf19d614bb55d37)))
(br 188
(k 7 11 0x6786e4ed33acf97f69c5fc6759f2d5450be973262316c29660b9604ba9a605296aa2ab6a3842da70baae677ccf0ba8c366c1f25dd8116d5d59147c1812ac5da3e05ab72644ab05cb726991e322bba1e2ea23e5cc9bb4e1ad6043e5752d435ac09756458f54c694ba86e5452ea28afe9da0d331ca98ba9722ea768ba8c28f96049d6b45143145088d0d32b5152b6322c9ada5f54f)
(br 196
(k 7 12 0xb711615e498cb9311371ac3446c8f90f13824c4b923cc30be9313165c8c58ba9429b97613d19f4ccad91e69aae2fa6442a4f11334541632e4f10f9455cd1814c41b1225e90bba1ee98b997d15b66dbd664614336b6b2231e3225dd1f72467d5b5d5531811815b462c5f467cb156c5f5975d54f067b164cc8f85989bb1626e9d9576fc7a45a99106791f54c9d867aaedeb2e1bd2da2da5cb82266ce91f56d5d)
(br 184
(k 7 11 0x2f65d4c08ada8e1753155728a26208f34cc528a2162cd470f11a651c896642741dade8254ad2d427ac293ac08568f89813b57503149d56d5d1450c706047511ade952768ba95adc813a62aae1daa3b325c8ae856cb6aba6748d13a2f42cc302478b32dc604a14f4d9)
(k 7 11 0xdd0cf23c51cb31473142daa994747c5d43b451dbd30ab6b722da0ad5b49e9c5724348b68bab262eac2b725c81472bd9d57454c61d450a9a66f6824cb37156d1374f4574326a2857b8a6c56d13b4f46902bca9b8a2a6d8adadc9b20bf93ace97d0a395a1473149d5d4031447724ccaa68f9475b4f903466e8892c59905145a8ed5b5b92e531)))))
(br 105
(br 139
(k 6 9 0xab8428935c4bc862ab20bca9e51d812b2ba833dbd1675dd5d0b3aae2f29da8a16610a24ca71471625f8b913326cf1)
(br 135
(k 6 10 0x869591795b41851916748f2ceac8a9af2047aaeb78a7959326bcaea1936e4cc9712b22765dd79514ed17114f1bd26610abcaa6c0808f54da729ec09710c998153d79514f5)
(k 7 13 0x1592442b65bc8f0a2a9e538479732142ae478bf24c2dcbd3b429e5385c97321417f31c8f17e498bd3c41536440de64aae3264997f14563c8f0788bea7824cc917a5fc1660de479922f56f31c1795156f1452b6a796e047916518ad1452f24f4a733cf50694ce96d5157914556416e33d4517a7684c88714f2ac29e5598e2be53cb70514a73e4cf3d513)))
(br 103
(br 133
(k 7 12 0x1b55d16d3e42ea648dc8b904588329c5f89b3258107a99261459d452ae172adae226e2ea136224434b95b55705e95b32eb6aa6c482848b1735b42bc50a7aac9e21f226e2da295530d951579054dbd08f20dc305e49b54d0f1535cd891670c75cc6c8234b6af25785b48d0af2b4a1564e5)
(br 137
(k 7 11 0x21a4f42d56d0d10da312ae93d3d421e1892e57b1465cc931452e6192c086d0a2ae62be5cd812a4a11ea0a31ec28cc32f4ed06517331c312508b69b2294578515590c726ea7936c9823c6393614236457956b189b81371acc3364c75ece5)
(k 7 11 0x78817a61b3a7282f4c33b45cc089152c48ac91a2c4f128c3b45c817a98b2e78986ab8b885e5931761f25e4c359c2b45dced565450f11ca0f10d3b92b987c878b92c8b020ed625750f15651f00c960575285915bc2ea7682f45a99130ce55e553)))
(k 6 10 0x15921a30c5642e642b022a6ba87aaee26e2fd5b3b4274d9061a3e15d624bd026645992c0816e37abac49ea6e85649b97315315324d0f64c2b25786185995ec095710f1595fd735dc23eb993756ce5))))))
(br 117
(br 184
(br 115
(k 6 9 0xad0c72fc2b44ccaeb3a0a7b5656cd30ad30daf23c5153105683493a13a5c98e2fa5749506f58117d5d5b9033da7575992a4c5)
(k 7 12 0x664514a92b22e429c6298f08689b18a438a7b1ef78f20c613eaf834827d8f10e3b986478b69672ee2e6af85ca8ec08bb8d7abe28a989673244cc3329985babaaf9470b394e619b23120ba4f8b12be17abb849852c23cd363c34cafb7e4f82e4f114b1a64fb1211e28d773b409f24da353c23d5d08f2be18e5e8d930ccf))
(br 172
(br 98
(k 5 9 0x37a07396a66454dbd4cd9d60424c1da53c54d3322ce75d45ec1974dd9d6055d)
(k 7 12 0x1de3987793a3c45dc7393d2de5a8788bab561e2d09da16f2741ce6ed8131c3aa699e29982fce71912ec31c9e85cd37685815742669e86e5755b40bf27c5a8da181794322b7a7a4eaba16f16f2d45dd334f45dc18ec2aea768b7977575af05bcad16f2d42dc6048b1ca76b4618f2da1866e56f66437ab7b022dabaa661915bcbb97519111ab6abace91e2de66433cbd9730639dacc9e22de53d754c41b326661b1e4ec6046053354d67))
(br 196
(br 174
(k 6 11 0x2f65bc1ceea8bb96e17629e738d6c5867ce717d54c0b79164ecf51b44f4364f5275c10a9adece834cb707a93abeb5e47967)
(k 7 11 0x30c5dced0b996e39d3360423c31c871971ce78811e4353336472b3210d3643e4870cd90a2a6de9ea0b3a66a993b324262266cfb36c7b02b684e8ad35e2de988d9ace34668421ad1b2e16f34c850c32f4cf09996e056b5e3b986bb8d1859ced5bc16d10e3225bc9d23cc09a616d23cb399299aa61da53c9987689997e2fa5b4ad23c53d3139d75))
(br 192
(br 174
(k 6 9 0xb72ce27a4784ecb3be66f462c479671c581429ecdb7af49b209d1eaea89e8a9b2e4789b89daa66c85f46b09e93a478c52e5c918b0cba765f48f16d31599)
(k 7 11 0x33a33ad18ed29e02e48f5dcd898619276816e47aee99a7a29e4cc10d66c2d5c9064b7adca66e28d1933674214e79bd0e7847899aa6deb72648a990d36453c2b4c33e5b15b41ce698c916f32e618cc8f9086aa6dc83e58f65c675a168ca7817e5485b9f26284348710d63c21ac79b92e416e869f208a3b4674b6932cc9a63742cebe8dd1675b4c94cd75))
(k 5 8 0x618bb1e264b7209921cc7863c8790e61b32b6830db10a7861b6264b9266575)))))
(br 119
(br 105
(br 192
(k 7 11 0x22e27d8915d0a9b465759d564674f90ae94f33c19e2a6cf9923e49f3d445c6788f8a9a620613248f27c9b09d05b5a35bc9983e49d2c63259d0c7a665bdaf23c988325771162a687a3e61823e6193a26647c6795a27a29eb695d234b9)
(k 7 8 0x42adac4861b3219d565a5064ae21da6755951417a13e73ab215333c54c9f26c5c84e8768ad1dc13a479ce2fa5e986ba87a8b906191e648342b7b225fd590ce8739eaea85bc8f4ec5fc644bfb5e3560e73d5a162d7d6255d))
(br 93
(k 6 10 0x9bab20a993eae97231e4ec6757d39445c276a993e23e619a23161865081ea518c35142ead88d11da1752855d54c6505f076aa64885f55326c112509864783b5752e4cf)
(k 7 14 0xa9a6650ab21332ba4797203896323c58c9918f2c65cb121120b7baa4590f23c2da228d7ac698ab27282c6d09893c46382dec095b2fe3988907695d4dd9109d97ae08b68991450e258d591f2ce91e0f95dd1f34411206d22cb523c5e91f07106b302c79631591726389b97d17d45c2dae78368c61dac0b1e459426784f85e83e4af23c8f9861750c31eab88244a11eac491217a19726c5cca593730ca156430cf933ca3)))
(br 115
(br 93
(k 6 11 0x4dccf2849983425c5991971166755926654ca157417c4ccaeb2e14231461a6e4185c867aba28a2745157f0ad0cf15e50a6e6182745f4cc6b05c9da17d1da22d732a6ae8b18be8ca2e43149d4ccbf)
(br 105
(k 7 10 0x499724c417a6885cb1229e98819ed3b5e2da5f54f31483030c9d2b40cf574a79721a22b45745754f2e58962c29e5ca622b218e5c98a35842c2f4b508d2a48709890b2a4564913142f428aac986568998891f21331f2c0833c9f05f59f4cca9575893d42243445485a9334f411443aba4682d54f0c0a669e85aaba4e82fa5a9754cc26656d7d53cad2e48f)
(br 97
(br 71
(k 7 11 0x11a2f4a505e89d56408b624890459636bc3b4915647c99e15d1b40e64a91a2ba4e9b25083958916d3027c8116d193354c1f2cba6e515592b40ce5685686311a43818e768ad6bd6313a0bfab21cac0a7a18e568274550ad5649509996d2b5c106790e1e2b1a623d8ad85d54f6aca586388d13a398bb87287f63d331acb9)
(k 7 9 0x2e217d1bc57a6609e31c930b931e54c22d370ae8c4afad7a9e678638b912656c56c4707895368d9729e98826e4a95e2740e2529af2fe6884e95a0c72bc2bc31de56bc1166789e95e9b831c31dbf2bd7f1912fe66c3658f53ca1063ab22fe53cb94c46b))
(k 6 8 0x18e4cc31caf0a9ab2358a986257d58c8f0628d62c615a5f53323c23c2665c8d65b8578bf91e639261725cc5755315d05ca9e345630b94ccaf1332dc83))))
(br 105
(br 135
(k 6 11 0x18608f64410d26c6d5c40c2b565bdbd2dac485bca791eacaea0c9434136648b6b1268ca791ec09da0a791e2e581199514f5)
(br 139
(k 6 10 0x29cb88c0aea17e10d6045d94e4e8c70988baa1a538bf51460459c62ab26249113137e3364593b26c0965f8b93862e2564791593440b95bd0d0a711a13e0d853a1630c4db3a21a3157d604f1)
(k 7 12 0x1333325bca2827c18a3c8ba9a210a4798eac8ac831cd117729d5d1cd2dabab124883264f90d04291e639a23143128694e439da2b219327cd10ac9da24c4294e30c5c9e20f15b409f67c9d18e0cf8cf5bc2257d684bb91eae813e99a7a1da1bd27d330c2b36a7ada18b67cc8847d77342b997d575811450bd34411e649891b2a781b5cd3423155d5c4f5)))
(br 103
(k 7 12 0x5fadea99da0acaa6688ac99116f5cd1705646d5142a64da1a0549422f49b3c4ed28c11f194e50508ca15f47c509727682625389b24c57808d2e4ac8863125657b27c548bd284f130c2e6ae8b69f20d129eb19530baaf654c23c6254f0af3456320c2c68b8c4a9e518b693d0a9234578bd30cf10f915d2da6c86384b88323d8902b56711e428af15d285593950b)
(k 7 10 0x2e608f6bc6f2ba2b210a2fe498deba8b68b6b720ed2e57116d624214b693d564f115d3640d156413e4d8b3986c08d23025e862426cc9604f53745745c8ae9b214a60417311d9116ab68d90c0a7a5cb1214a14a364d116f59c508d7899b222d48f564e5))))))))
(br 91
(br 171
(br 117
(br 153
(k 7 11 0xc50c569c57cc7062abe19b675775bc53cb7849abe33232462d5d0478c5324b53b433634eb9abe1591b2de83daea6656f67415934cb50649a66655d2558105d456d7d53c5f9ce11e29c73cb797ebbb121a63242fa648648ac8c934cbab025a86486494f33a548ce93aae85bcbe9928a82756f18109d6650d36571)
(br 185
(k 6 10 0x2fc2fd9b06059b2e27681756056f66d9551c33c2bac097ebb8575cb05c4b56547695d66c78c21c5bcbf66cd306483c8bb78cb11d9302cd817d3739c930931610a95c4d930d5f)
(br 201
(k 7 11 0xbe899316c69470bf0bf18c1ced297d72c29ed0b361f69da8a28a2fae5873b364ece519b0a72d4a79b20a711e7c830253a1e9d94706b13e11e3b50f0b91a636462a9e7392607914a1472fd8127433c6cb321775142eeec8d91e417e4e8d91475158134ca3)
(br 209
(k 7 11 0x57c394d908b314234cf0b513a13e39c5c55f36457ccf1ac26e538b121c2ec2de6bd770729754dd8f1dc26ec785dabe498274a717e13a2ee7291e314d90478ad97e9b857c4995b23c5fac27398619e3647644dd8118a6648b06059d10f0fb2fd995dc9d0bd1921f25dccf5d4a305bcc363c5c43d56f57c09f574364b518c364c35dc57c2c2afaea15b2fc29c790ad8c60c9364c323d7776414e2de61b1e064aeab7aeec0862d4f0c312656c8f39cd3)
(k 7 12 0x2b65fa6e1af5ec4dd9b0575af624564c0b36b7a7616f6ec5bd9b0bf0d8b02b7b5ebb8b79371f62c2a7b1e18f336c58615591f6192d894f05bd9b6c4a7952ba8264c71bf1776c59d2b6728d918b0b7a762b63325659b5dc8f0c5b36c0aba1815bc3ec28ab08b7bae47b560a3886adec0853853bae2fc8f6444342dec0a8a14e6ad715b59b0a318129c17ea38c094ecd86056f17733c262604bf51c630a324d8b78cd3)))))
(br 115
(br 105
(k 7 11 0x13311256c514f91f453c29e5c86686856cad172988d782ea98ab6a7856d4f6ec8304ba164cc5fc5d53156c28a7c8ad89995b6ec14f0ec9d216f99721f2574f50cc12e8581b24197553d5b75c8f0b90b51b2448a285c9ca08d10a584b93649702bcb096a28e5645b561514d105ac85514b93e46b)
(br 97
(k 7 12 0x3760ec4d8cd8711ab1ab57c6ad9b274d182bc1fd5f6acadb86358be89984f1452bd8f0932b6b5a9e09d172728b09b25f86382b5590972e4e50e5145364711c30931cc4583957d4cc9d05c9ca18e6cac64785f817166caf8d6d7868ce58d6c78459636fc7f022cbdba658d1524c31e3586f0728d65797656d37)
(k 6 9 0x1631593140933e4d10a79f26295e26624c6e837559344e50b190608f57c2c63d8b8b36a7a66638628172529a272824d7f31c2c64cc830b1ab6499b28581ad731732c69b8b99635fcbb)))
(br 125
(br 114
(k 7 11 0x26e6884198e16b47c23c930a90dd3e4af30c1f2564c31812ba3756106e93263bea06e932cc80dd5849d17731c996245f49b8274d302d47d274c3584f9030cf923c9b82d6dfa622ee5fc790dd264c75659d0aca62768988a9061af6385990d0aea31ac08a3ac27c88586eb7e2eebf8bf56545)
(k 7 10 0xa28c292e4c4d30a32e60c95749d1332165dc988aeb12548a784c8872bc5749d0b12ba23ea282f55f29e438ae9452bca934c4cc618b5831d1f30cbb0aca9e2b24495e8a9ba02c2cc842ab244854959375770a72d617ea39f2a28b08dd574e1))
(br 133
(k 7 10 0x1450bab12ad8c495b3d4172728ae9ea4b8c489d28a2b2132274c314f21ce50d93127a9ba0a913aa283256b3d42742744794529c5c9ca1ba16f564b09a26c9f212e13a1955d4c09526e85494515d364f50998479865286c8d09751b22658956c2643f86983b986b78c4a3e6e9ca638234579b215d31211ab89b27a863847840ae64181e45495a29cd3394cf)
(k 7 12 0x4c461819e4c545664b11450c49ba4c4b10dd27ced0588ac986a285899e33a2ea2e5454c4e504344386b47c9bae607c97e29ce11da5187285ac6c95d0c4aba7a8a29dabb91204517ebb87a91a2c4cf0ac8acaba4e8a29ca302624a91b26e8434d903445a9b2868e5868aee5ac8f16b2759d12a0a7186c78584d1186bb8c58c09596356b514f934d0f)))))
(br 108
(br 162
(br 110
(k 7 10 0x10618e06a3c94a2ba14c9d03dc7922a29834da71eed29321eec5862c1345d0d3234990992941d645463af63dc6b59c34c64861861b3a15e31c76479117186248716549d0eb1ee4ca1a1d630c1c4c58758c32649d099294b3)
(br 134
(k 6 9 0x61d993ac60cf726439c3ac992345dc738e687b3ac30e75815e3c9362fce70af1367b9f25a87c8eb07596a30c9b0f71d61d6c394e2f222ed79873161d63dc992cc9d)
(br 182
(k 5 8 0x5a85c861c4c8daa825994a07129cb51742ec4791f0eb3321ce42cf962c8d)
(k 7 13 0x990e7112264224a526c14a1124c9d65381a67c9ce688b98618b50eb1664c86579414c5041d6d46648b89b0eb1ee5384f86fddd38afc91734262c1322259922e5f85a93626b3a4e86a58b0e79c334c899876942e22249d6641995c43ac997648a8488850e5235a1734352c587bb320729722e87291ae69fd19411a4c8332bb9ee16a274eb2242d51508d08d26430edf98b275a16755d))))
(br 174
(br 112
(k 5 7 0x2cc5d2642e4ce90a14e5a82253d14e075912c59a12cc9d0b31d61662e859b42454c5)
(k 7 11 0x18669c3fce506acb1936d394f39c2b6375631a6132599ee18b6bcc38c907b9ba3ac13a7599219d6bcc3b1220b02166163625a10758bb3169d93d5cc14729e6e8a79d6e58a3aee18aadb0eb6817b684b342c23c619fe1412f451c970d0a3e3155b22a0ccb42a0966738cc8e50b334c6649d3ac910ff14708f9121a6d388faf6bb8d08cc9063155b39c18acc85cc8115b214e5046b9a11acc9a60c566418a3f9711ec9d3acb9))
(br 192
(k 7 12 0x6e8265dd09f0e72f44e873ad60bd23c274c568d9d4dc19359c598d19f56945cc30daf6547f16b32a5585ada509911e2cdf50eb0d1aeed2839d631362cdaf2959d4f5590dd26e1d614c374fab4a3f86bcc2b161bad295630621ad298b61d4f16d06eb5a4f4192d693d7d423eb99af7247f0e12ac3142cccaa7a18a2be1d6d3b16b6b0e09f3dc274eb08f13a7c8759920c5274e167547)
(br 204
(k 7 11 0x2cd0d2daada7621a1ee8b8e990d30d3d0a52d62f25387ba2ea38628c58d68758f7294b34f418e529baa089d8739174f431613a1ee394a52cd3d1baa0af627a27aac81f23859d274294c58bb91e10a27439ca52cd3d0274ab654dd50563021afc9fe4c8ceabe195374674469931e532ad7a7aa088986e9ce0529f22d663d77264375413dc674374628b69bf2ee8693229ceb51d87)
(br 138
(k 6 8 0x738dd07598ab6a9e05e8c5166738eb61d470bf2be30ec5875ace1d60d339c75b0e58c8f04f9a63ac30ce72cd3d)
(br 210
(br 195
(k 6 9 0x3a2528e10a50eb43432a869baa78c28d488d0b32759d1ba1663dc75a1aa38c58af1636bc2d6c5b260c7b267b82bd7739c62ceb51caf82ee7b8ff2646a55f56d3d)
(br 177
(k 6 10 0xa081c2a7b0a6749d0a504cab66845289a6141cea0b3a5e81ee59ab253cdd0b5b1e1a25ad9332a0e719ed787f96b64c39a599670e6b92ceaeea082cd9556d3d)
(k 7 12 0x1f237443428273a7a29e6e85c8a79ba5780c726c599867385cc7b1927593ad581662697a2b26e862ceb4f4ce9ca0a72ac374830ab0a525ca309d946d18b33dc2bc3fc30c5989d3adab0619fe2f227a374c31cd2cceb3941baa78f922e13d1ba72a1e33a1bad584ed5b6b4eb34c14e122384bf16b68ca308b86e90d17e25de32d613d504ab64cb304e922384d33dd6f)))
(k 4 6 0x7c91eb684c9ba4f433aca8d0ada244bd)))))))
(br 114
(br 92
(br 99
(k 7 11 0xeb0eb5cc578ae8eb14f64ce70c30c33ac0758bab992647cb3059a8e53dc90758a793ad68c0a7a2e6aebea3f8758708b9b926a49d0d09663ad5d0d08812825ccdc8991f456adaa282cc3fd795cc53c478be95d5e457cb339c30c7f90b47d5b)
(k 7 10 0x8560414a28ab685fcb3574fb04194a0bf8e6b681697f574b339cd111f16606047d2acf90ab2cd0f03189361c24c9dab67587589d17714f21c56ada1d60ba604b35754534c1d6a79450f90af8f275ae60bc9d31cc66426581384bd9d69d8a2a3e13d61c0fb57ceb1fc342ae96d51411e5e4599d65ed5b39cc3))
(br 76
(k 7 12 0xbd8eb0454d892223e2bd7b177514fb0931762ccf7344282558499661062ccfb0933ac05d95a23e4d94a3747312612647cb342cc707f87f8ee8f828a7c9153ec7f8b99d64988a81f49734407f0d6bd9f66e95e618674c716a16637545047d9915ea285998e8586ea2e1f23740e63b8852cd0f08f056a76cc81ac4795a29c613acd3)
(br 124
(k 6 9 0x1b105799e408678739863c82ec618af3742cc39c5387130ce127409d0e647c7930ca502bccf1a640813a738ad30c792d451c4f5f514761c6655b0dd514b1)
(k 7 12 0x60410a6394a10a6049d030ca55140a5204ad11aa3b3a16a0e128a26962ae8ceafa04d8c32b452856cc31a2599ce10f36ec09c5085302d2a7a1752cd6d02745a9864983989d4ec30c2946116b664e767436ec09c51a115609ae495b69468443c4e8bd0b513a2f5ed0e7234a5674b68b20b31731a633cad6942cc19e1a85988b99e2895ace856ada0fb27627426cbd204dd12559))))
(br 138
(k 7 10 0x4f90f34c3e4f723e28e172c089d27a57828a7d9121590c3514fb2640c24c97a6e86284f8be9f2708a7869a8e5195903093233c3024689f34cbd3ac374488e105f9c216d53ca398a1450248fac0ada2f69e9a27c82da688c51bc34469b4e29e28a37af20c5375591e46641a6d8975332a394f0695634f559224e7)
(br 162
(br 110
(k 6 8 0x27c1dd5934c1866384edaf18760cf707d8b6132439a657830c3ecad0c73455939c0ee64861ab20f23e4e704c98e3dc5acd32bc9d)
(br 112
(k 7 11 0xa5122069ab23e4d1214126758c585399e192449a618133a6496a0d36744c834cdb8af2244c8224d343559244ad0c318e1f20f2d28b5b2a6984c81664c85791261b3230215e39cc33e43acc96b4224254f90b3089794c318e11264b3a4e83222549d2e4172174850eb166254ce93acc83024e9cd7d4275a15e55d)
(k 6 11 0x9309333c0bf27456b320f660cbbb0207d8b52b44e8a351c13ac7ae64982cc4f8c32653b3240d356c3786396621a1663cab20ad31c0e6599a65c846834d0d2146ac7b828ec58af1f4d32d4f9344e7)))
(br 174
(k 7 11 0x448698ad98e5c8e107d17a062b327093209534c62972758324cf0892b673818322c9b18a649d65a81f45c98a18634cad863966708254d318a1a62764c825431302132254f28d098acc972708b9853d812f43153b324eb075992132c48192639f6578e73749d)
(k 7 13 0x2b229451cf90a50d5a9e16d34d473e4e70c90af8c50d31921e8af8c514d590c916f19e29a8ece8648c29c90379924e83e55919d34e5cddf3923cb563dc324c58990bc8c751d5f34c950a392a28e64b0e75828e1e4c90a3992c09262825e818a3c889564674bc94f0d351cf939d75)))))))
(br 114
(br 172
(br 206
(br 204
(k 6 9 0x2d610430c992ea4cc31c2ee5d8d3175a704398e16b4c4c319e07d30cf90c71864cb2201f56145c7699e2ee0fa0fa24a6e07d8fa7c91e0f92ee7382295e4e9864481844797e1da6784c49d10f0913e48f30ce1)
(k 7 11 0xc8aeeb0858da726ec69750679752eed5861b1aa2816f7453363443c7caea0c34dca2831d8d69df91e42eeb08c48c8aee63899899c52b7831d3317739c6882dee8a670889bbf2c683eddb3826e5751a32ea1775d611514910244f930c30c6dc790759864ca8a1d60879867593219e3c86783c9867c91e1a61f26193a0c364469c5a8f20dd42c9931d81))
(br 118
(k 5 7 0xc312e0c315caf97533c5dcba84785c97e7d8a9899266b39d633257d31)
(k 7 11 0x2fc6887785f8e71dea98b3a6e6189988318d2ce6198e0f923c988bb1de0c331d0b0c498e26e1ce30cc763416730d3718e6e9f6191063922c4b4a2ee6d5810e7059cc34dc639f66e830c30ccf4dc0c37159154c322738cf16730cc7635f51fc604509310912ce2845d55326eee85ed990b5b02665b508f2ce2ce4c4b926ed2a7a19110f0cf42c7f142d78cc9534c58d6cc654326b38bb868d817659163545)))
(br 196
(br 176
(k 6 9 0x33a489e10a513215b4f4b905f4612e5e1021663bf24c88a97248b4a37e5bc7c89e9b32e5810d397b2645c89e96d07d91723d9d22599)
(k 7 11 0x99b3211e3e4528b97441864e8639322d62d6d98ed2e5811910872161861fc3e59d1daa9833a44b326057d23c58c2d50b31c216638c0853d8d302218d22627695b2e56d0d5b22087266618859a6322a9865db314a6057d23c2fa618c697d34c9d0be98645c56cb3a166387388598e1ce31ad995b34c2da4497b16d54c3b56f1815f4c32e575))
(br 204
(k 7 10 0xa2830c8bab6f68a9833c812a4102698c32259d1d11621867caea19d5b409d2c4d30f91ba3acc30dd2ee3acc72641da2e8e12e41da6783e5911315ecc31c254b0206989967517023ce108f2641ce3ada33e59d23e6186e9f528a186186448224c33e59d3ed61)
(k 6 9 0x4dca29930fb19127afa8a288f764eb0698ae6e87158d0d19d645430d316046cca295b584b90c30a9b3ad88619b15d40c32759d19d5b58107d9811ba5f82ecb529e67832aba8cab4a3c8674e113711e3eb62604c3584f9))))
(br 162
(br 172
(k 6 10 0x33cd31671f6758678679ce6887582ee5799e19e698eb67415e678d31d6c69c20b9aea6784c9753aced045411257922585952eaf684ecaf23e09731ca173439c3eceb0d32443ac9d674dd)
(br 204
(k 7 11 0x1ce076b025499e0c9054c571e4ba99e768fb0c90cf2a424c7393a619d60cf3b40fb5cceb3242fa4e8759322a4dd31c5d4374654da9bf47c0dd5ad9d51d810325cd7643244284c58d2a5911315fcb6ae233a3ac708dd584d3)
(br 100
(k 7 12 0xd364432e186d89d6ba8ce887885bc25783bcc71970b9b2aa39d6ba82dafa8778da678eb0eb4c4d360406d6acba9d6322262b69a6b882eece9de3845dca39d6b0866ceb05dceb6742eece885bc25783bc75a8eba85dd1f17d51cd3604434beae2585d90eb075ac25c4790dd2bc18654ceb5d44c4778ad9c20a923c186b88f22da5f427d47604eb34db9)
(k 6 10 0xc79a633c31a7cceb384216699753745d470ae209d1323845b4f6bd21c2beb02584186738ba9d609d0cf2bce11ea69ae20428a934ce16e4b9))))
(br 138
(k 7 11 0x30d6116d16d584b91750c32bc30d636242ecba83e4bb58ccf064850986639ba024cd118a9b849ac2578c703e5892bc3e45aac20ac98a5aaa6152639860dd62418aa984e98eac8584c53e4bb39c30264830cb8992ce84c55937418d54cb7ab21bab097106498608f324c722c3246e93ad582c27c98a186678b699d32459cdd5d4eb)
(br 90
(br 186
(k 7 10 0xad8d10d333c02e58527d0f33ced0c304c42ed7758c53186638c4887ab2699ce1593141b329e409f22e430c2b67c90a3c99e0896240934350f564564c534c08b3bc4f98609f27467856c8f34c93054ccf1e42a66789f34c85324eb)
(k 7 11 0x1263bc4f8c538427c6399275873830cef1cee78c72bc3bc7380a630ce75dcc758c63c2658909309993e3c849932ac839d593141ce6e4b90b791eac9c208f18e6184cc8f27cc9028e6493e30ceb1ce9881e5590e1312548b90478933ac13e3e8b93bcc933cd3))
(k 7 11 0x59c624fb37420c54c9b17d1425d8be986738ad98511233c17a7d9ba053d8956c98baa1892f57d39cd305bcc96443e4adb323321927c87cba613e26cc2b9213e372324c319eb7864431da74cc6459551c39c6789165d810ed0b96e43159909893e5dc61992b8837464aa61a6374e71711da1db168c78c934ccf624eb)))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x128000500000000000000000000000000000000, 0x1454001a00000000000000000000000000000000) :=
  (br 171
(br 169
(br 121
(br 105
(br 79
(k 6 9 0x748b2b1218130465c9915f1e5790cd0ccaf21795a5852ca60a220335857bc790b4b0a63431a668c69e2e88caa4231abcb2e39d59)
(br 103
(k 7 13 0xb495919232e19a17c6049b324ac86482156d31ac88c5aca53af224221cca86698d5e4c318b31a224314c5aca14e34665cd38892b25196733eb9837ab4b0a0870f5225bd34ec68634c58ba14e64acacd83c5bf6456b1592ca2245682f22e9651bc51460916112669460c96fc0d66388159c3048b29ced)
(k 7 12 0xb385f0a2aca172c6bb22d232c66d651e41521bd670b91623248b6045c41d764c7932ebc8316de8cb4cc2da6494e30d690631952eec09976442ce70c605ef15d9b25c30239d6d0c0b16b2abe1f22da5a429d4564c1864cc4cccb2ca4d84cd6b28c3b4618ce0b13b497334ef)))
(br 96
(br 178
(k 5 7 0x2cec7831c4c8c339d790778cf66d6b15f0e619663945191604ed)
(k 7 13 0xaf8179116d58cd734734bcb7a8a999039d796f43a5815c45e42b4668355e92f24eb3a18f4cc6e43558f0cd21db11b95e5bd5a5850dd0c339c15f4cc8994732c1e27699e0a95e432cc90cf4861d21435430c57d7939c6ea2a18f6145e571030b1e31e619795a42e5810c79ce90b7a06a8f127c779860f13b41e2509866799ab68745991b9604b888f8ef19118e19a6e58b1063c4cf5e545))
(br 78
(k 5 9 0x13327c1136ac9f2d27887787693e6699605651f27c20c6a9de669862f219ac88cb2be27cc7)
(k 7 10 0x2e219ea28f1076a8a638634788c730ccd0bd0d7af28a94514527c27c18d3b59703b58d5cd6b33ccd03249097a3b45accd33cc703257933ca2814e5e99e15f594b6a42514c708f8568d530c9f0ed1975e4cf05c93e6399ad591633a5c41da67a8a0bc9af2e676a8a28a4598e0c51aab68793c413e33ced05299727c7798618528a768a29863c823e6193e1aa6783b49f31c8b33599))))
(br 117
(br 188
(br 96
(k 7 11 0x31ea38afa22b48638d31ce52c1327691157c445695b457cc08c7ad2b2839c9907698e3c4c584f8b797e4ca8e19e49a8a06999e868664b89dae684cb3a066b72b4b0a19e28a5a4e718b57d65065ccf52c19e3348f57d6d13410d17adcad23025a56509913a04d8d2729713b433d0d51424c5a457deb22c57ca10c797665dbf5b46f)
(br 86
(k 7 9 0x39cb791e14e14e2f8d391eaf8186cbae60f128cd30e7296c786388a8861bf5a48ab2aaf93e0d3b026185888f0769a6c093e0c32661caa391673888876876886c684f8e731c394b18a45bcc9bca5f818ab995f076a8a335991e41860ed52c576dc6458b16d57ce5024ca737e2f9670515c565ccd34ccf)
(br 101
(k 7 13 0x728f25a830c7933464839c8119254862862c520c92e68a8c68b9a8a3cb563021dac68c98f1514d3054b6e5b4e51730bf19edb8b7872b1e9982a4d39a67895f67463cb6863d457141ca24c79192dcb62388c6833479152ce8b89b1079152ceada3d439419ece9b10e5804210ed33a6c5a707785893e698e57142b10d31a6741cab2b6217134ccc8e57144d2141526c4e51e2c48c29990d7b32458655452743c42fd4534c99)
(k 5 8 0x5a4d30cf5cc5cc990e521a2d2668b8ada22a0793b4349ca13e1725f99ac688a8e515f1da5c4cd61511))))
(br 118
(k 6 8 0x6458f5b45142dae4b02648336c7ada0c12257166433cb786059b63c64860ae218231e72acac4839466d8f09d615990c7ada5bc34c6bd672de7886586449f444cd63559)
(br 97
(k 7 12 0xcd2ceb484388893ab8b1a066dbd63d691115c5850cd9975c4302648afb1e60ada05a5bf714af8b7a22438182c4aca30ab4b1e1890dd605650a91f2b6992d881a6275912d218ab8b1a0deb1eb48ac9115c58517151465cf380cc982c8adeac91121c11e7395f63c2e24f8699de64adad18b89e70877141ca79c8705f95a4eab21ce2daafb1e0b8a2a15ade9162da6989d32595)
(br 153
(k 7 9 0x1850cb89f6356f086b2a1ea63d8d0e713a3d43a665b1ec2ad21156545a4c0b0a33e0ac95a66ba21bf5a4d983349f4449d635710e70e72b474439d8f1d131e56b3a19a3266586695ab88332cf95f0d328e5656f21c57c73b1e2d21897046f571604c93056d)
(k 7 13 0xc522d690b993e302e687498ab8b1a15f4446f58f2e22e65a55961439ab8a8a0678ad634f3ab21ab22c7287395f3058f08b197302698498cf304c95b434c4c843863cef24c126478bf39c394cf32c15f5c4a2b3a1715658d3a433c27c394cf6341926990a13e4d8ac84e8cf324c72b45cc4c866547126176ac8c89436fcc9824d5f18a4583944e878bceac98f17350d67024ccf394f92b46cc57c5315f5c424c4f8122be24c4f8cf0accb29d95)))))
(br 115
(br 105
(k 6 10 0x35e6546f02b4cf0e965c6f3b43bcaf824daf33d170ed0ef6353305e8ae7542662f865d717549f0c118d3a4cf076aca2422dab4c02af9163e42d6cb8cb93e34611e1da4b88b926d59470cfb465ad973bd93)
(br 93
(br 124
(k 2 2 0x594ad)
(br 80
(k 7 10 0xdd0b290a72a2219733c5f95a35e45431217eca9cabc85cdaf17e908dd8bf58ccb1151652da328a28394ed5b4b93040b9a42458e50bf58ccb08b1ca63c7a85fac65682e565179514c17542c6179214e54444843569091618f2eebc842b2a7283bdbb17eb199622a16d5e54530601)
(k 7 10 0x608b50e5165304ed0b18e563439460b0a99810c9f15f17c0c120c196bc8be6785945f57daf06a8c133c26c9f65c2223b58b0608ad5e5732fc0fe09b62ccf6bc39432c5e4cf2bed78be0833046ab2e16962cb996b18931690860af258cbf8048b)))
(br 97
(k 6 10 0xc1063982ce8dd0bca8a7682b48f111089152569ca0cf1942f45691e608c705e91e39463857c67b5e65c47983009160ad356459630b19962b4f118e2be3bc28a4195f33cc12842be6756d0b9594f9)
(br 101
(br 201
(k 6 9 0x1de0ed6bc5b411620daf5e58f18f078af2d7926d581af5e4e563418d6bd792e25a5850bcbbe3126459f31eb6a6633e0ed3bd8f0394bd1853c5796bd47)
(br 80
(k 7 10 0x18a6ac8b2c63322dab19e20ef85c3bdab15f22c57d6331c24cd58bca8e3125e5950634ce8e22b5795142d63b5890d7b4ebcaca0ed1630ad22c7f6dc07f634b50bf3b4f1031aceaf2d7a66ac9ca19922a5c5850ce8ad5e5450ef0a5926768c79ab12611e67af2047b467696b2f2a382e45d18a99ada594c1)
(k 7 11 0x18eb185a917056af25dd3339424cb183c4568ed61533304191076982cc8d5b1ebca8a18f77c63c8f15f2fd6d17959421a5c5850b9af2a29657547504997e042952bc82b4bf564e51af31c17e6382c6529da0693a2c297a4798217a152728af98e0bf31c6145e91e60baa19e1265f8af9af17e6381e4b5085312549ca17e17e6388f08f81cc18048b)))
(k 4 6 0x3560bcb5e45a8e1732c6d795f24cbf)))))
(br 119
(br 97
(k 6 11 0x5c472b9a3b42745d8c70a29aa7882da789aa2960672f48333cc12847c83941e45e4716c4266a581749d0ce41b3a658b58c7a9630a699aa2663c431e998b69e2a582a4a50cb8890a51e5852da5955914532483304cd)
(br 101
(br 102
(k 6 8 0x1da30a99812e698ae1696145a58d4cc62a2e322266f7825d8f2ec31e17ebc99b23413aeb8b197e34d915ac9305c95918a76863d694cc9f)
(k 7 12 0x27d854cc5dd1711763409f4cc8bb0a31ebc97a1ca2ca368992667685149d1da17173476baa3a8394ed16f1331823d85745c22e6984b8bf16b34d9108bae214a7bc1da17ace89a315d95e5af16b66c930769a616528a769824fb2612e2ca5c5850e513a2f4c68498cf25c614bf5e42ca5c5850e50ed3056d66c33c3049f52c1ca768608e55b43958d644a1))
(k 7 14 0xf158c19ace96d16d3142f46690660833d6313a0a133c2d65099a6097e0c133c274b192663844445d652f413e4eb1a182182a29da28a7c84b8a70ae2f211718c1812d5a323cb5b222d6cd8b6ad24981d25a8c123c3b59716560428a7697952c2dac0b3616a5943056d31ab493ec9824c8f19d2e22d6a29aa0c614e6783b59727cc1334d30275952d499872860a8a19ed794b3b419e609423e40c92fc3d8cf05fad21694cd4b27cc1334bb)))
(br 137
(k 0 0 0x0)
(br 103
(k 6 10 0x28c1cab59aa0515c36fc5f14559cad0ed3045b43a4675b715c1ca568c11d24182edaf33ec58a296d3c4850b49aa2b46097a18b04dbb23c8bb6bc93)
(k 7 11 0x6ad671dc9714e18509a18cc092e33619666c631d733677d6b302538be16518570c1f24b86594ec08beaf81c2b4b1a1cab28bca8a37e4cca3b8613328e28e4e9bb67d6b13328e1da2f288b7ec082ca6a9ca3b4132d78bc92609932c3351121ce12ecbf0bbb7e57c31ab495f1691951696159f0c299aafbde3c8608f11d2c08c0866b2231a132a2868d715a4e12ec9f)))))))
(br 163
(br 125
(br 105
(br 91
(k 7 10 0xc58358a372cb5829dcb0776bd5f0c8b021461ac790b918c1acbd5fc19b605f3044b4a274152a299a1775cccd97235828ac0aee1aab98e198162ca347c126c596b0770a6f985c8d631668c1445e8d1926bf90e4785958b0b170c10e2449d16d2e58107c8c624c18c998bfb86cd91e18b72c6fd775acbf)
(k 6 9 0x2d65f817e6a9ca0b92f46e8d0971275750b916a1d25fa8a7c83199b10e23e3bcf311f18b3bc5f9264585dc5dda317762c4992e0b59aa4d83549319c539de0b89aa7788723c3965dd6b2fccd))
(br 99
(k 7 12 0x6a96b0d51ec1cc518f1896072aee3550d0d51cc39c62c39da30cc4196a0e76142f85fb7e3345bb9632217f6ec65dab5d5e31ed3303550d0e70a65a8f616b354a30d503b4c12fce71cd7303a9d235408b5c43f9426681ac5b9ce1ce6a8668a73bc39c7f5fc2fe738d557cf3)
(k 7 12 0x304a701336655928a6a9ca03793a649d61726641ca2f25d59947d450ba99957c47ae210d5d42ea6eb320b924ce51fccd03289b11e2ca5c9ca3ac2d28689d374334759921ba39cd5304b70c90a511a1cabb99a0b5182739aa1825ac0e722c5e493394e10759826485c5453861263847694a5accd5ccbf)))
(br 121
(br 118
(k 6 8 0x698a296e0c760490814e69a3e1a677a8a588484c711f16d33cf102657904c98ec0b3239ab8a8abb82e4182bc959484c71910c15e41b57151565)
(br 181
(k 6 9 0x33cd308b39ce199918b37e3e4354678b2906e1831cef39c64c6fcaf0cd0c722c3e4a733cd36443545b8cb8e194e1753551f33d730ef9ce0f9332ba9690ccb3a5b5713555f)
(k 7 11 0x9d34cc95143ac6998e3c45a42e657caf44cd5171169674332b49716143e4334b90c597f5dcc718b0304bd19a778af65cd55d42eec587398e1ce788578779ce15ecb9aab6a660a29f228ab29160c70feba81a6a291666b9a1453ac162459a61722ca6397a0b297231c8b335bd04e9822ca668bb8bdaca63b3a1a63345c45c5993042e22ea5e982334c7034c34d4b2a4c9056b22664b8982335450bd0cd664f15b579)))
(br 117
(br 188
(br 217
(k 7 10 0xdf831e4fa2608b434264ed39c6841ce42b1617e4c96e08697e20d713041ce5f8cf2b5450cb98e22665d4b086886b2ee89620b12dc19e5c90d2b4f919d18b2f432c2fc67ae6869ceba86987eddb0cb8b533476b4e372c597210644c3b4db97134cc719343565)
(k 7 12 0x5f85885f8835c4c798214632669cd32b469c50d8f5d415b44cb110d3e463ce75b434c34cc721ab28c58ad8654bf62d131bb316999430d313328634d6d073b1e68575069a8a4356578c63143051b2635e37ad3ae6a2828c8993369d75072b26b2835e5bb162fe62d330e72d2a1bf63d85386f0c9b1e4f8cf1113bc4342654510d16d1af51486c4e588c9bca18f27c67a9715833cad06399a4347c8e71c534258aea32634d6518b26634d6d78c93))
(br 118
(k 6 10 0x3021713042b4e56e42e2a28594bd1655c5813245bc182c29e2ac83a2898b70e50609328986089934dbf19ab697105c9ce182788cd56599)
(k 7 12 0x19957c5f873886b36b4834edeb02b8b0a0c133a5690d0c92b26686457134221ae896214e2e25b9f221a65cc0b360bf31ce75d415a58863b3a332b885a4638f127c31d971bf60463c6382fca13c4e73056d15f17e2d258865d6927c5c5d105697e3c4e70ba9811ce5f84a96ecd826c9f1620d318e2c5c93a4dc85bc5cccda1aba8f15643c46f56f0e7435692d42d2b283c5592d2ec83c5592d2cb8df8b4aca89866d990f15a58129d95)))
(br 115
(br 105
(k 7 11 0x65c28a5aafe578cb85e5135fc9f1f219d2645141c1514af13e568bd2d41455fc23d9f27ced64c19615e35afe0d196a3b57f0850b535463abe4796e17a2eaac85ead22dac5860b320b55a45b4b5b326a87c8568e48de5cd795148b)
(br 101
(k 7 13 0x3b46a8ac8295db2b22b2499735e50d0bca262f2b9a8a728768998670e6df9930b9af2a29821165a45cd750bc926728304b511664c02d9792fe47b465aa263265ad336d4382c985fae6a28b68ed0b9a42b582fd735e59931c2a430417a1e575182bc93206c4e53a231e17edfb3250ada998ac8b91435d45b4c12d415a3e8728c28e5304b93b4f1)
(k 6 9 0x17f0be1d4304c50999825b8b68609322f25a97e16d5e4c70d506a97e7283325a5332d66a9822b25a43057931c8b0d50d5394694b597931c9b)))
(br 119
(br 105
(k 7 10 0xba8a293d3a45ac908b89172d6a29aa19b126d7869d6b13ead81aa3e8f95b420d3d0c53b4cf22c2d62bc6b0c91623185159d17f4f493062d453b432e6a8f11b334aa2afe5bc9f64c23c23c61499b2e19233c192c896924d6b3545ac3545892627ccb0588c60a92345899e1920c9515d913365c9f304cd)
(k 6 9 0x52cd505b10652ccd0cd0d54ccbf18e0508cd20cc1286678326b285aaee193594bbb5e4182664fb662663da960a53025ad932fc13e24da30a3126c994366ccb))
(br 137
(br 79
(k 7 11 0x1a333ebb82e2a29da4b8a297f33ec986959f087045dd15ccb493abf95f17f0c92d21e25a47cb4acf8c5abe19b962ea31c7885e59f1735fd45065d7567c3c4695455fc4b1770b8b4abf8bab3e17535478abe19b660e15bca28c299317517a614cd3c463)
(k 6 10 0x22c3e46cc7c8de11a28a588c65f82c4632bc0c65acbf15e2fe2fe5bc694d7b7e5f8af64c04b394a29aa7c8316d796b076aca3266a8c178c384632fc8b21c5a45d4b49455fc3543b4d987c8c6bf91e1da384bf0e92bcb7))
(k 7 10 0xb719e0ee5785c45e4e50b2af276a8a3c42e2a285c8bca8ab2b863187c8cf1932bc664c58f11752f2a2bb20bc94e678a295ee18f216e14e051593334a75bcaf07c87caf25399e1cb57c3266a89d2f2cf97eb58648e5027c9d172cd9652dc27a5159b2cac9813ad7b3616579cbcb260f164caf1451d23c49f6fc2e46e8e93e581)))))))
(br 162
(br 181
(br 185
(k 7 9 0xfb0305792ece79ce5f83d58d0669f25dd7917967c22c7a8cbaf232ecf9ce678bb866ca7634ad8cb9860a72f20e12fd5b2dccb0cc98d0cb1a6bc85698d0d356c4777c34c908f52f2cb9ce0749a621c7ab1a1ea325971770bf3e57933d0f)
(br 205
(br 121
(k 6 9 0x39c34ca753c12629d8f0f99670cd2945f16d64dbf2bc2ea668f10f120c73817dc70324f933ec594e59c6354f34ccf)
(k 7 13 0xaf1933f6a782f8a795eb78604b3971324cf04394e1f22fccb860ace61849872986658384a70c0ab606e9326655b2fc5396e0a365c1ad67059d75316458b52fc3243e4f529ccf05b9ca384c334d0f033e5f8af29cd30a7b261936fc68d6f34cb718d17e5bca79867d829e4999611608f22c39b6629e63dc330c07ab1aa7b0266465d7134ce7))
(k 6 11 0x3346a9863262265b87298665835465a2618f5b463d7932e619ce05c9163e4c333c0c962c6658d5b43a43892103a4f92dc618ad9cedd8c9604635710569ca59c305715e4d3)))
(br 178
(br 188
(k 7 11 0x2b5b322e0c36cd770e50b70ba548c91711ca7f4ed0c99260d345de30ba9ced9a1a0db9ab7f4c1362b68d997f3261756cd8f675910c936663c38469c5b8c13943263cd8f2b59d070a2e33c3665b9ce86879863dcd3bafa8362bab1ed38bb98f28ccd02d4d313218132ae6890b7a56bb218b734c887658b6d462dbd30465cc78deb26d89dad7834c609da18b6ccd39ce0d373c64dab5dc6acbd9932ee342d39b33cda5)
(br 124
(k 7 12 0x39cbb86986791728c63c63cc30c7a1e3bccf35433c316f39bb34cc79770d31ba7396e0dd34c16e7d99a79b5e0d328c30c45cd31f66a809364ce53ec758bb870c29c8779cdda2e39cd32dc090972374b7192698cd3cd9b0d50334d522dab0cd2bc1723cc1226e96d355a10539e6648868dd06eb2a45dcf0dd6f4b734da5)
(k 7 11 0x1d61de1a628674cc33ed770cd14f0ef14e19ba60fe24cd285c462d817ccbab3612a2a59126c2b45c54f1da679e61a145c0c1395812ee738738b630231acd8204d30e7395910e51773ec684769cedd8c6848876982c8bfa43866a421aa6cc22ee79bd2dc304ed6940d31867d8ef5dc5dcc08c99915c4f3325b9)))
(br 184
(k 6 10 0x2f22f25d834c34c8571456a1a06990ae286995ac69c21821921962b457734d09da2ea3561ab1c5c52ea6586496d3543b4c13bc3321daec90a5d42e4ad1aa304e7)
(k 7 10 0x34d911f20e4b4ad0b320e550c324c30768c92ecd36e43427c83d4264dd31ad0b320699021ce52b32cd8549d9332c8aea0394a51dacc8c932d81069b660a30a31a631bc6196181674cc9a6d9864986c883e5a310d754714d0b32d28768d587298d19a528c930c19ed98d9b3205db66ce8ed68cd36bd79))))
(br 158
(br 178
(k 7 10 0x30a06196eb78378d31f66a9f21721aa214e78dd63d89064d7731c2b4f90c10c143463b120c13b41f2568c11de34d172e5a508698210a1ce568b56e41a6b79c10b90c770486982395896041c28685782dc9534d6f16b0fb0fb154b731c05bbbe6756f1852b66a9a622e2de62d6b31cb50c7a2e1de316798e75ac2d62dc6498e354fb30569)
(br 172
(br 120
(k 7 11 0x37e30a7587598619727cf30cdaee0d2b325fae619b5b4bb8bb892df863d6d061b3a1fd770c313e2ee5fae6509ce1d613e7982ee478c7284e70cf17f19d284e72d418227c39d8517a50986d181a656873839dbf27cc16140cb284e739434a674ad0a10b21ca5c872b3a60b3276830c9d0b9b925783aa5692ad285690d19b2f58d0e91aaccb2a30a30ae484359d1bf615690f30698be284e76356b)
(br 114
(br 204
(k 7 10 0x3bc7383125b8c33ac778625b31821e9304c70b992a304d539d330c3061972d98748b795a19650b3a06197231c61305170c30af9aa4a81865698e0bb57cd56742c6638d5304fb05cb120b9624b70c70c74cc694c48868c76755f2b42e457cc7304ed)
(k 7 9 0x704f4982c2839cc16f40c15bd9130af08614609961826185ed5f0e911318660aee1860c15cce7133186bbb4e6382b4afb3a16e489e10b93056f6942d6f08214b71d20bf77c5ad9d69cc70e10bbb2266ccb066c831e44896e8683a43acb72443a5e15bd8d))
(br 180
(k 7 11 0x748d52de58c18e34cf31de3ac2de75831db533279a661e6b582dece8e934c1d2b79de8b93a1891aada82f4ef5bc2c61e64ea6645d99030c5e9a6b7839d8509d2f40e94cd770e76fd990e95bcc704f9ce1f63cd5f0f30953bcaf3546130437e7381e8c10bf98957c6156b0ce97a193325c15dcc76d41c2ea83ad9d0dae08778eb2f56f0eb434b5)
(k 6 11 0x3bc758c116b3560f36247493a1d257839d853047245cdab1c927415f3a444ce7614c169cc70386c2b923483bc284e7614c135437a1a5df07596e4a8c15bd15))))
(br 181
(br 180
(k 7 11 0x1b531c614614c72bc39c6145495e1e64eb7a05a9923d5b530a1a36fcc2b9e31e434b7879b7e054b1ec596f21a5bb7a6086790d2de1b53cc73b7e0e49b157d8b2de5b8fe9851c18159334c0d533ac295e30a0c92bcb198e2de316dd96310d14c39d5b34cb5073ac634cf16e4614316c78c973c0b734d6f0b70c596f2dcd331ca90c99a6788162c8b82039d917045ec0a428548c596f615bd305c5)
(k 6 8 0x3bec486486498e1de5ca2a0c49ca63b1a0e5192dc9e219f33c16ec587d8ef5bc3ec73a1a1bf39c2bc4a9e678b360569ca325b964581))
(k 7 13 0x354af0ed3946745cd891990c931c6e56f3a463cc1604332c79b90cc8612a460b8ab482bc60b121d162431276863d893059939468464835487b42cc9e21e6354385e116f3321a6664b719932ca90d3186788695e9063bd2588c93040eb2d4c90d504ccb768cc721e0eb30c31cf327463c648c596e60b9e19b1171f6c596e05e96a2a59d062cb52dc95044cb72d4c1324d306ab3a26643c34a66cb76fcc1665895a55f))))
(br 165
(br 175
(br 182
(k 7 11 0x1d60c73acbb179065b7ebf88f39c18e0bb3049f3ac17c31c24ccb23ce74cc09f334a707b126658c584cc7b126659ce898738759131cedf85e5133347c9a6196346d38738a121e33419e878a10eb334c10182d19263b4a132cf1073b7e2b4c70fb354c305795a29c2485e4cb0bc94e6794213e66833c69b0239cb90fb35432c578c597f39c62d810bf9ce3b4a531cf3)
(k 7 10 0x579710c104ccc7664f69ba346ce83ad33434674cc839c0c36cd8f7459d3c427c196c79ce86af2ba83348fb6a33221ac79690d19cf63c76ae219a1aa3c59d0ccaee76ab2998ce8668cc9963a4ed2ea1aab8b4209334c6186987b1131a384c93070d9d3c4c33041ec4983b4f130ccb0cf99931c2ee386eab3a186669e262cf35e585))
(br 172
(br 121
(k 7 10 0xb698299829e658c527c53ccf69c5d4cc86989d3263344cd995dc1855d54f69cc70675752da31e53b2e1de7d8baa9e6a84f8c2818f27dcd6658d3b430a19a5eaeaa7832e5eaea3aac687558d30abb8c68334bd5d58f5e4f1)
(br 115
(k 7 11 0x2f25a95a6983957932c0c52d4cb0659ca03bd3366d6d3059918d1975b427c32ce516d3057569cb918d2ea2f21a66fcc9b6a266ccaee17553da731c65c32c5799711e3bd3317553c4cc5d9f66a83b4bc9a30729da4cd995b430c5dda70c363c3b4bb96966d850394c30ea9ab1c4d32b46641dabc9ca15a69996c6863d4f0658c363d795d4f1)
(k 6 9 0x7786a9f6072b1acc839a675973bc5d4fb3540cd614ce98d3bc614185335975d4eb3c58f0cb9865dc31a3466cd8f5e41973559b1a31aac7b6a664ef0ba9e21a33c59b3accf)))
(k 6 8 0x768e71e619a33269c7398e4358d17f10d53c39da35d434ed582e4ed6643cc739795a4ba8394ed06698e354c35b577)))
(br 161
(br 178
(k 7 12 0x14e2ec3045d8729961592d23c8c597669a2e0acb1a62c791760e545d0f14f1da7599e0fb5a417f2b4baab23622ea54b12729ce1861763961696ecc33ed775bc0e52ee5b9f63ac394e70c69e63b463d790609a68bb162eeb783051502dcc120cc59cad39723122daac8d999d16d17a60a2a3f20609f6daab20dd21a60b12ba8334f332a2ee7d86097118b2dd175a4d5)
(br 184
(k 6 9 0x1171d62d439d2103ad112e46a839cb94856d05aa1a1d63bc23ccbb4e13e11475a1a5bccd63466ce68cd133346ce8266ce9aacc831e6d4b499b2d4e743417639cd545d75)
(br 187
(k 7 10 0x3663243c4f0999066d9d63c769ca1e239c5d9a6b683358d0f1685750b790d6343cc304e75b5110305990c135486833cef1e626633ce73c56d0cd1171f6d08739994cd750e50e519acc87986593318f332679ce7881cadf9931da738334b73ed0d63559)
(br 120
(k 6 9 0x294c3077b1e45ccf1e63265fc64da331e266cc9ceb6839cd2b1e19e3cc66ce768cbc80e72f49b30d175d410f3bc8b9861af21ec7877b3667817a67b367986782b5bf3266982eac799b13c20434cbd21ccb39d8d)
(k 7 9 0x1ca1cabd8728ed3923056d0739c90c7a6660ada1ca3358d6641766986343959543c5d4eb33c2da908c7973336ba818a5a8995d597076ada5d45d4b496ac69ce8682ecfb17517563c7799e2da0cd332bab2e79818f4cce55b46746083959d0bb3058f0bb6cd7539cd5)))))
(br 178
(br 134
(k 6 7 0x182182498eb0ed18e39d6314631a604d28ac8609da8b8c98fb19b45d6b0b89723945b8ac86cd692a4ad39cd3)
(br 106
(k 6 11 0x1a65a86c490b12366ac9ca0c1242d7890b3616a0e722c878af2ea60ad21890e53e4acb5e22acdb9a5e8798c788f5c4ad83ccf5169614c1079ab23e5cd0f32b6ee99a0bd304dd)
(br 99
(k 6 9 0x619ca1866e83b4790ed604d305e8dd05bbaac5b663125642b2489956446ccc59932c6d7b4e738c5873b2e31ac9864d856456b0cd06690e5ac3059369c65cb582f4e70c134db362cf3)
(k 7 11 0xc92d669993066ce1a2e5acd320434c1a65698d25415a738669e6d987387996733c6f4cd304394ed0ba9ce19b30ce50e50ef9cade99b2f43bc1b365cb5aea7999a0e5604ed06996a1c28a85ac5641ce5a9f26195a7285c4851915d43ac7995a66b1ad38386604d345c34d6b5bcb9))))
(br 184
(k 7 13 0x1aa6bc354ad0c90b55a490a1a2425bc3cc99981242d386a8b7ad2604bd079b8618ab599a19a605cd0c7060972c09da0e75a439d81435850cd18519a6bda72de1af69c63c8897a05bcc33b2648f9644cd73405b9a65a9ce86aea16a15a6682dc4e8cd322b58322b1a2e37eb5b4e638302d1a2e0fb34661866de30ef68cd35ad6f07396a3340e734cb50eb334b74358d)
(br 172
(k 7 11 0xb7bc2728d59bd2f45bcdd121034d97625694341e6c996b16b1932d6d398e1ca0af2d21e666b7a609aa0c13342f25eda53b4f1073a425a50d61418ed98bd9e645c39c182739aa3c486b1e1976d439d0d5a41aa668729bad2aea31e32266d6b2ea16b39c5acb71b33cc5ada731c0c3295171a35ad6f0739a605c95a698d7aea5e8699cf2ea6d4d3b0a15a13339ccb394f1073b2628c16968cc29ce698c98a30e734cb74358d)
(k 7 9 0x19b62dc90b7b722dec4982de90d068dc96f41aa39cd34359510d15a316748fe90d6540ad614e095e1b32b6e082b5c9614d37146d43c5c10e716e86b12c6831a738d51976258b0cfb8a625b5016e699cec4a1a0729623e4d0b1a0d50a93e5c50d51f2d099a0e731c6a83e4d35bcdd64575))))))))))
(br 121
(br 102
(br 118
(br 172
(k 6 10 0x13e69409d165bd6758509f865a96cea4216d76cc985cd857b452c32ea5afa17251c0456945dc872e53f61511065855942a5b3acc836a664c28f218e0f2c28e4ae22f4b94443565dd852e209d2f4896758d)
(k 7 9 0x1713042fab88a9adace82d6a2b322222bece965614196a5860a8a33a4458d5c579031d472a6b284783d5530484653056526d4532430ac38c296d66454c2f218e40abec2833d4b5b452c31d5363511029688adacc8445992cac28a996d0cb51571304b9))
(br 119
(br 178
(k 7 13 0x37222c7db0e16b5d5430af1922f6ac827c578c26c4e18d8afa62d693541412d66982bc8b61c7da8e1695c460a861756346d4be862b16b4a9e5c8054962ba9f6a394f31c23c2c45c8ce952a08548c73ec2bc15ebf8bf926a0a7e0af3ec70cd3af2a18c38518af09ae185185c8c38c6498c96b46cc2a4c94fd4f0a395e06fd7b24cc195e7d864d7d1935a4d31b92fe1262bd8b61d6b5143041a6c38fa30d53)
(br 169
(k 6 12 0x18d2d25e96b054b0e1875a4ac86164c61c61cd35accb09d31d330612b230e196184d35ad4119d3320b595265a8a3e85e832d3352c182b582958d18231ae68698c14cd9d20cc3)
(br 172
(k 6 10 0x2e23e9cd0890faceaea19d5d4b4ada196638bd8c10a0aea5e847cd32e463b4e0af3ec675410674875056b66431ec999d06097a2ee579f633abc833acb9aa5e45dc639f6a381aa60b1e2f24cd9d50c18266d8f53d7d)
(k 7 10 0x2f5ad0cb35428ad6840971354611450674a90892bd451854101d8a08d523d8722c7d8d685f5ad0cb15e6aa663ec0a9675475046740a932d9d51d6d52c28a5f4f50d563ca0861d7f04eb5a63d75282b88578c90c75a451465b7228a5d58f5ad4f))))
(br 106
(br 92
(k 7 9 0x2ea1969982cd752ca7d8ac97305d48b53d65133063c8123c8b32cf702349322c19c19c518fa5993e1022ccb8822ca5862d6534d7553c5045147d1651455cc8b5accf14728651450c156b2a8e2caa29160b628c595690185653e440a8aa082aca302047728c8753c5ac03090247996d58a2a3e08126c56453c9b65c2be4d8c62b232ca791e5ad8f4ccaf)
(br 100
(k 6 10 0x7b850d7b16551450ca38485655148b29e0f729e4785157b29e4da6608b13a568a130caf04fc2be4590ab596611614f22cf502be23902458485451d44e95e56859521284c7)
(br 172
(k 7 11 0x2665ac15e569021562b4910609362cc6142daf890223e594912b431c27cc31412cc615c91852426085784f84f88ac29212ac2da32ebeb1eb894224817a6783054f27c9b166057ccf22d6b05d4c36154f1753ec31d33284590619226642f5690678409a65685a5412cc5319905eaea30ae230489)
(k 7 9 0xb30b322c7d82d629b0a1b357ca299d5d54116b30c20419e4d87d96609f4cccb7a4308b88b8afa2044cc2cd4124c7b817ab5a8230ccf225690ab15e0bd30c5584095e4d82824095e5682eaa08fb20433c4f8a309f514892ccf9))))
(br 105
(br 79
(k 7 11 0x2bea588895954c18d1e55915f156c58ac9e22b2a985d56703d57559da108b24c1795d5672dd4550407ab66bfa820cb24c17f5a57d4454b1675646742f48f1e2af84095918d1972beb4a22a9a662fe2e22faaf9533d42b2baa3e1261263e9530cf32e5645b89323c55acaa788f88f8bd11f09d5916e047a96be953444c3)
(br 87
(k 7 12 0x14b3eca085d4c6a8230cab02ea449655dd8714f1215957105a59d2ea4494f274594a7956c58356baa662ca2c461a8619d1f630c89196a5818655b8a2b42d655aeaa7afa08929e1f48117a788618a781e575035a3eb6224879215653e453c2ea5ad6729e3e8fb2041654fc5956b0a7ad61aaea0b2a8232440b620478c928222acace8e212650424c39049aca64823c45204ad2a545)
(br 91
(k 7 10 0x5d4a18c693f564266baabe056b1ab2a9e23e282ac8c393f282af827eba96b564ab66450ca388f8608d9aea1695d4ab5954f62c2ca33c8f8bb96523d4711f18718223c2d6ba956b2a9ebe85ac8b05fd7119318d6e56b3d48fa9e02da40a3ebf8bcaeaa08b9ad6b38bc8b48bca422eab891601f5b1214b93e453c3381f47a8934fd6b09333ca959545)
(br 103
(k 7 12 0x2caba9111112c45497214662851d732be32e17aceaa64d8ba8b2a8a18a2c4548a28a9b2e23c9b22d6b056b3a0bd2e5710a3aea2cab5a8aa085885156b15a7a85a58b18b31ab582d2c59720a962d455d56553c2a4888789532f4c3)
(k 7 10 0x5059b59c0fa30c67436bde2baa62b2186a9aee3163c4a9abe1522f4316a28909455e48b18b18b5d45957f3ed470a997f23e998548549655fc5953f093017523d77204ab5651f50447c09315647a8e175116558a921d6553cf7)))))
(br 110
(br 85
(k 6 9 0x4cde9053c812dc6115316b16eb29f21211f29994f0f754c4fc6354111f1822bd6b6655908f93f29e5b8908a29f25799209f32c504b384fd6b594a796e28259453c51ca7b7a4856b2bca9)
(k 7 10 0x50433c57ad609f2a4214f95940a0952b4a8e0853e451ca7952b285953f29e116214cf0469f22e65495eb58ae05a53f19654a8229e33d6b2043dc13e618ca09f50429e7b83c93e65822d6b33c8154c5146355916b16b62d7516b0cc8b5b5254853d5f3e575111081192f48888c2b4815e7ca6653d595f49d))
(br 117
(br 97
(k 6 9 0x5c48f284514b71531691f22a57d050b2e09d5916e0b71e44e8c793354d1127c14b1e5111660790a95d571284c7)
(br 167
(k 7 11 0x13eba8638a61654fc594c118466c19e31d7557c8b0638c55a463457d7578c5f5110638be9bf6ecd2ad228a6b4beaf2b28b48afaea1f218eb4b8e1415d5110baabec78bc8548b717131d695960d0b414732c54d850444a917a60afab48b383e4b718eafaea18261c326d799b0b761d45595ef0baa222fa3e4a9b1e59559)
(br 153
(k 6 9 0x2a647859cac95315357c79046b0e2be58854d4b2be5491e4f851c13ebaa96bf813ea59415d55f31c51cbf86394157cb7)
(k 7 12 0x18eaf8145594796bc2cabab2e67a8e0cb99eb998750c57c0c126c50b3a67aa603d57f59c675655141996cc3c8a95e57502dd73196a2819ea382d96ea2aca2a65fc444cf18e2dd8d1841452dc63a7e16733641828eb89456bc970b9041b5e17cb38f24fd7333c2d2ce8b88c70b88b931d990bd3c57557c8b09f96607f4442e69f8278d591eaf9266385cd3f17537eaf96e16e0a15d457c9316e56573159594142af8b9444cf14d41))))
(k 7 10 0x5b45658f051553186bc9415cc166285530af1426194167413eaf94718653c0afa3e598af2045ea82ba8518a0b3a63c304504a9b3a63dc30a98af23e4585c97a0af22c5e8b6cd8a099d31eaf86444305b70c30ca314532219954c5d0a12248b5cd6b)))))))
(br 120
(br 172
(br 94
(br 80
(k 7 10 0x89b561758d1822740a727d133ac0d24589987f30422cc50c127e29e484bcaea639ce18213ade97505ece6b0a8a8bd85edcd614b6b7a2d653d751a40552da67469182ba9326a86f57b0b9356c68c11154fc2d653c695d4cf)
(br 106
(k 7 11 0x408615a4ba83087ace8408612d24a86756914f5d42ea3e83043329d930c3069ad2998de97553d7d03057b6f464d6959c5917b02bc9d6558507d5d4116c2853c2fb522d653c8b5d5cd33a2f62f6c28daad29e81b47d16b326baada3486086744aafa908305cd0c7674c496d5d499)
(br 158
(k 4 7 0x17b05dd9d4cc34d411a95ad691ab09934d8d)
(br 54
(k 5 8 0xc48312d99cd1dadeb0a3aa5a4312648e96f57d1ab13a34d8d)
(k 7 12 0x15a7341896f57b0a79a66f5695f4102628ad0209d522c5cda973464c64ddd67463cca8c4a9ebeaea2d659c74865c8f9a64c80e2348b933c67cb39961ce5ac5c89934d43074b7a5d434cdc98f7f4336388cdb12eaa9ec68312bea2a14b64c6257b6f4182be899b3ab485ad21166312bcaea066cc48a79ceef8eab6a458cd99d64d750d303b4cf66c8b0ed59c6ac69aa61563b54f63431a699bd14f5d57d76439)))))
(br 194
(br 86
(k 7 9 0x14229e9989999113e4b8e48609d2629ce0c35cc8f8ce8ce922748578bd96b2cc619326a8674af099afa13630c8b39c8f9a61da18c3b5130a15ac4844e8751e91a51248109f0fe1a6558da4c8b903ad756943b4491a50da205c91e4cb)
(k 6 9 0x9935418264d330f737aa7afa0993041322682442d15432a5045ec7b5935acaf0f4d54f4304304e908f9826985a58f16b5cc196c98e90c12657d0c116b2cc32cc3674d527431267813e34a4c8da274c132ced))
(br 204
(k 7 13 0x2a62a64f461b2a23e0ad5a415a1fc62afa0c36753d5dc33abe9935b4e715f05c93ebb8ce8f2156479969982645c8675a52b53d0bd95ac6a820cb3ba2b59d0509672b58d1672a64fd6d5ac312678568226d5afa4f4c132ced)
(k 7 11 0x739734f437aa58d59150cf226deaf632ab4afa19e04995a739a6c680d5226bdb7a04e9aabdb4a5a57d16b2f69ebd24a865430d335f426613276afa14a1da42ada6481f56d2e40bc8fe3c86348b13a769962fa6a82e51f19d2bc13e3c96b32cd32b521))))
(br 175
(br 186
(k 7 13 0xa399614732ce909f08113e299a534c2d6a394b35416b30a5e48b3aaa3830229af2a5813e314e7196f5967504ad0d9ace4fca386a5472966a97a1df5ac1d40cb6cd0095a2f48b5042f4a09870393aa6a450af2a5b3a14133c664b49f314c5a4d5189804356a094b59c60c6646aa8e1796c54b2856d16b30e2fe61d4b0ad3e231218a4e8ad2a41fc1ce75b0e304bd53d7d)
(br 182
(k 7 11 0xb49a71bb32c9e941187179332d58f6b02a58df8b92f23023429fb32b589f8a5916296bc8d686497a27e5048b2fab484c89fba2ccb3a0bea66b4828533604a086583bed0916df87b4475f45099d0999871b474cc38ed2158152c16b39cc0b7e59c7b4a14fd89)
(k 7 11 0x3aa06a93aceb3203b5bf2b59d694282282bf989614192bc83257954c2b45e86593a2f2a593f0568bd4cc2b5795058567453c39ca7ad60c95e4192bca96ce836a6098753d895f569013a4c8ad675990d496b5ec4cc1961964ca66ceb32be8c796b0bd36217a998648c89a64fd6b0af065912568bd5059d5a53d)))
(br 169
(br 182
(k 7 13 0xc4a66be8624cb3b4196738204769961895a4d527d8f0c092e1ee30463c21d6b22c629ce35419245864afa2fac485397d05e49f62ced64cd347c30252c8b14530408b6b428e6088b604cb3ac6b4c485ead209930599354ff1791735a4c681a6304c960437e699c56356b0c11962f447c5a4354b314ecb98f05989f2f465b7e18f5a60122c0fa8a8bca8abe854942ce8c68a5a01284304634ed59c5e57d624cf)
(br 180
(br 94
(k 6 10 0x30ece8304cb09d7ccc381fec3996ce8c78d48a08a917245ad61fe754b3b12deb0a1d218933a6789d6f433cd30b387f9166fccb1a6c3b1a0e753c27c558c119669839d4f61c192b59896f57d)
(k 7 10 0xa50c52043558939c152629960c137ac28624b918ac691a0649a68f8192be98a1aa5acc4b0a1923559d32c9d0d30649a68f8ce99909f61c614c109f2740c322c8935414ea789f34ccb19d14f5ac625d50c68c218f674c6916c9853c39177286408cb98d6257d39cad))
(k 6 11 0xcf5e418d5e4cb64c3b433d790c91ab5f40a7356658e71a656af2ceae605e57d53ce718714731abe833ca95e4cb5ac0a92b4312152cead6c6af21895cc61c53c33d1f6356b61541)))
(br 181
(k 7 11 0x30adf8da9752f414eb998117528a568ba97ad68578d3073b6a4585cccf1a653a7a1aa37273afa18d33c33cc092611260435444b1e578548c70c11aa7f8af0a933ccb59c31ea297d17d0be867b1a8f98f7f4a90be9ce2fa32cc71750ba9cebe9020c995ac688f8c4b02be952e085edbd31a1bf62c2b4749bd634372deafab497561437a5e58d1a9116039d8b22dbd034b72604d363434c36a609c108fbaec2b7abead211f316b48605895f5752f54f)
(k 7 11 0xbd1ad325b9076afacc8c0af25d45d42fac9834dad17a32d7f4cc0af3541825e864dc5286409cebea9e08d6b4698cf1130af2fe5d58f354a75a40b92f45f1790ff0bd6fd8922c0ff6ad892f2c9827c9f86659f27e49b660ad0ad674cb2e67f94f0bd15a35a2f41a6bfa7a5b4e7069afe1a6c9a3e1995d46a57f06985ea16d6b26b9a8eb48ba86f56d30a30a5d5ab32c5d57316d16d64cbaa8a1853b54f59d41)))))
(br 96
(br 162
(br 178
(br 188
(k 6 10 0x17116b04c99654971034c6913290b3a4685487398b2ea19e419d605ac694845497120cba9a656877827c9932cbf81de65b26b58c59c35c4ed)
(k 7 11 0x2ea3acad0428a72a4dd1da03692ad286e93f2a5910a960415a76ae20569a55f4b68da15a908568b38c5af6694ed0b398b3b5935c415a90876876b26b8972dc83b57112a1aa13ecd8696012eac59ad04fcd34f40391b5d5374952645acbe8a3829c9b53c21629d9b0b15f56b374a96a43722c408a6c4d36b46d0c595a15a428f49624a8116f49ba08514e6e82bceab62569922c4a913d5c569))
(br 169
(k 7 11 0xbc8c1867af27a85c5ab0679062da4caf265829ec19795f4e70418995e4133665b90a718664ad2063c9966533121332bcadace8644a7029d476b54f07693eb3876ae20c90cd93e769a68f8ee855b5a5e429c375335a45e455ada1336ac4cd795c4cb16d30e5e45f54f39d930bc8c71fe0b893a5f4d33bc2b4cf3d41736dc4ca8e0cf20c4caf24cccb05f4c33bc5e54f39d6b)
(br 181
(k 6 9 0xd6b0267433a99afe199675790bf94e22d730dd17966c35a33eb8b7210b1cea39836057d53c3fc3026e4dd2bc19322d8f66c0ccb065e5b93d442d815f4604c19795cd67)
(k 7 11 0x4cc2b46d4a793359d7502659d037499675bf664332ceaf21da33ebe85697d5d54f05395e35a156c78705ad3d5330a70e71067d8dca66ce80c90d32c57d22d4f06e8d56dca7039cad6b439c2bc77996cc8658ad33a196be8be9bac3a66c98d68bc9623626b4c917d5c5755a547))))
(br 186
(br 167
(br 190
(k 7 11 0x34c4449d062aca39cd50cb1813a4192b2ad6638d48649115a4c48c48b2d68b5863aca18e075acac486498e568b593ae08c4888ad2ea95213a1aa1116d49d15a22863d47073b82cb873ab23086a4acb2e1a96f583735710549ba133224489a615a3d433c3a47b324c70d3274122b486d58922462499354bd)
(k 7 10 0x6e863c4889d564624de9125e8af96b15f15f0a38d2c296b32cbd31c60cb5863abe0a96f42bea396b1932962e2d2b7a6395a32657c5654b1aa5e8dd69c0c961ca5ae25ac0c72a565050b9ab887389f16531dad2b45a4d88b2af22ca52c595876b442cb5863987595cd2f41aab296b3758b))
(br 165
(k 7 12 0xbe9672da9998716730eb88675b53325f45f4c79731ce7d9790bc9eb30669c8b1772856d51c3fc3097b05e88a638b997b7343bc17a3a5971936158f4cc2f57956418ed58beb060997b4748356f68e9665670c95b46747a98f13ac2a6617a15e76c6b4beb62bf8664a15b4fb0b91890e74cc6757b3542bc618cb3fd870ff5e55f)
(br 161
(k 7 10 0x6d4cc85ad9d0c2b88738d89922c57d0e71a908922cbd1730ad5c44ccb48b5b362d6b997a7f8658ad0999421560da6abd6b6819cb59427ac1b4993759918318f65c6f43557b3ec63c63c73b0619f67439c6ab1ebba66beab20bd3fc2fa3557b0649fed89f60c597d7045f5ad5a466c6257d5ed6b0bd5e565)
(br 163
(br 178
(k 5 6 0xb90bd6c42643fcbead2c385f5b117d5a42f66e828d732f5a95ac2f579)
(k 7 12 0x6a86a510b5a2283ecbc911192d69c506116b6746743097ab8b6a1332d65e5ad06ea668885ac56b3ab8b321f607aaf62286165d7d05ec421aa3086e86a97a4c8309af03549b63d7d4ccbcab21790659c118ad696d0995f4b13fc0e72b57d0ad5b4b91790b597932c32d6d2fa58853a163222d6659ce6386385eb6215e39d3305e95e2f659b0e3d60c2932d6b525f56b3555f))
(k 5 7 0x18e42cc1ad60c735e859653ec5b423eb699d68c146bb85b4dd5edcd16d5ad59)))))
(br 192
(br 169
(br 178
(k 7 10 0x5f5a9185186192a7ad25e428dbb17969c3bc4c9790dd34e31e372be97aa78d49793b5930679460c39fe09939cab1fc33ca36c4638c98c7b76644315ad5a56b1bd0ed42c32e3b8ab3243b4b583d2de9d55f54f6ec3245c4ed60c34c638eb59d89)
(k 7 11 0x13ad699d0518e72541ce85baa14f42dad1b52ce09d2a4f50c48da73b820daa9ed6832d331111b56254f754bd5f41720e92759d0b59d2e684e8b93b5850ed167382b58cbb26beae213242c6484cad6376324624c30c95ac0cb625331915ae051b42a4648b4b6a2e42be99b320dd164324b58da2a61d0c90c95aded21417a165691792a417ac59330bd1546d4850da6482a4ad13323476972de818ecc859264648b94556d))
(br 167
(k 7 10 0x63b161dad3ae22d21bd69c7697219334a14739d8b6f42d6da97a1720dada8f185c926c59da63aca0e09cea381ced1a8eb58488548629a65182f5bb1936b5691893063120c92f5b964c6256b31c2b4b95946a41ce2e436a6993af98e097b6f56b5c57d)
(k 7 12 0xb28b296d2e45b434cfb16d3b4c716d0589b56b4b69fe2d6be810b27476b0a0e76757d5c4316196538d38cb5fcc70d38cb5fc88972b6abe16b5a4bc86e8539da1ccbe83edbd1da2499217b62c1deb5afa558648fb2f20e0b16c8ad6638b88b5ad20bd8a3445ad5e4b9595471690c95b43fcbe82840ed69db96fd7f1ad13318e73b3ab6a8e2fa1a53741b4324bc90a2f2d298e10a1855fda52e56d57d4b)))
(br 180
(br 190
(br 78
(k 6 9 0x156449aa0d551c3bd4b7a43257b0558893558f041b6e1861ba53abe2b29984ccdd63ccb08b08599754d8916b0d5185713d45acda834d3318acb8c1c421a6308a98c95e511)
(br 210
(k 5 7 0x14b6c42caa19475e428eb2851cc71aa739f61472ca63825565354254558b38a39966395a3754f)
(br 222
(k 7 10 0x4a56818e2c97a154950ea2960b5b3663d6553c60c31565064a2299aa60da2f418f4cd7f325476c41525e8568bd0940e92545c432952224bd0f46e4dd8448b29116ec870e71aac78a38b296b54d0b1b4610588a31ce1721295a0c7254648a92f579)
(br 234
(k 7 11 0xaf99220c0a953cb939c74864d4713354c07b39cc71aaa784cd7f0cb2caa98c593350de10ff1921226ab0e5e8998739f69e86e8aca7a53c4f46e9f61ba33a61c6e93d7a42543ece7226d8bda2a8294730dd2ac638449aa1b526c32454c896e450e2111416554d892220d1afea3992d883548913614f564e91846d)
(k 7 12 0xce86e852152d88ce87a8521112a5b11bc12a5e8dd1153303556b4f4354bd0549fe354dd29c18e738254bd594fb1651b918344466d656c44cc5fc2ad4f51c242b895909f0791125585c54f31c6ab727386fccbb120d551d9363c324738d33ba1a6cba222426b5658146d)))))
(br 182
(k 7 10 0x26663833a63b6a1ad6d4458c39b52eedf9fe18e1116b5bf665470c29210ccc0a228614cc0c7c0a998af114309f6ac86589f9ba3125c88899d31c17ace9aaaf8b3993064b6231264e051b4664d88d8c3a16762433245b3a1966659381485189090b2eceb7a32e6dc33a4459706163d331972ce444a18da6185e8b3b5a874675bd5e553)
(br 178
(k 7 9 0x57d3d0f492a6e818f6b54f17cbd16b18a192d889e87a97a30821436ad614f29c6597a63b6a1f62d61ba538fb51c15e5e837ab5b6a6ea867f80dae088b2f2a1831c6a4bcb765e86a9baa7b1618616b71c21436bb667417c3a82d6a79a645b7a56829c5f16b0428d2325ad16b3625e5bd22cbd09b07f95f61cc318935aa784286298b6f56b37553)
(k 7 12 0x53c5ad530c4aa6d89790b5b6a52c16b31db5316a78c59471891892245ad8b54db12f25e84454729629e52dc30c491f275b505e4bd6f43a4c9989275536b42a6cc8d50638aa354bd051da5664ad02d6a998b34c1ea999aaf49792759d0b595e26630d5f0999ea1b157d9d0b58e27547a875462464bd24a8184955c4564625bb21632432c9d2f59d31db515f02dcc7b12af8738ce8c2aca660d539cfb6640cf71c644a70e73ed5f62d3d))))
(br 144
(k 7 14 0x52d850b5a8e2bea58ce96b0659fec9aa6be852c568639dac285dd4315364c0cb2746aa86bd82658518f65c19e5cca10678c665c5297a04e94ad5996768739f634a1ce625bd5e54b5f55915f056972a18326638b96ac1ce63899956ce83fcfb5cc0a731cbfb56afa9633a31e644cdb261bd38a5086f4bd5f4b99930ff6754b54d6d0658ab3b4354dc8be8d35e58709f0cb1aa7f95f54c3b4dc831ced57c3b5594fd65)
(br 178
(k 5 6 0x1f669414f2659369c54c48b0e0b951c62c5c8d550d7b)
(br 182
(k 6 10 0x63ae21995fc7d85cb0ea3a96099932266559ba1332ac4cc558ba228628ad61431c184d55c55904fa661225c82a46995a63abe31e37463d9b0bcbd2af86e99b64c32457c77a660c739d7952d53)
(k 7 10 0x6644cd8952c2f57b57c6444cd990fb0dd08a9984449d2540cb5e4dea96063226deaf65eafa19617b734bc8952b45ac254994f454c3267398e39a19375499354bd615590a58c3aa6bc9ad063abe7a4332ac8c29e833263abe0bc95a2be4ea66a9b3a0a9b0e30a255bd2f4222998649aa3a49d5f571))))))))
(br 138
(br 99
(br 94
(k 7 12 0x29e16cbcaea2be29ede853ccb27403d2bec0a9eba9d613214f5a4ac98b14b2a45f4992bc08515a1164cab2d3a7e2f229653ca914b3162b2be932ba9ce13a15a284de848a7a3482bcba8d2b481215d4ef93d56469189674993540cf22d5309f4cc22cef856856aeab889553c4cc254fb1325785d4c495217d53c5f54b5e47d0ad30c52ca79592ca18b5d451c51ddf5946907329e18918463485594952e4d3)
(br 98
(k 6 9 0x6042c57553ce9088a662eaa79522b25ad6d0ccb261d2b88acaea2ea3542a4995b47d053c5992229e6acb98924085d453d8d3a46d17515363451d6d2a4ad054ae25645a452ca7aead68658bca9653c5ad535f49d)
(br 106
(k 7 10 0x199122ac8125992641c15d451599264488da0695c448821424b324c864829cab28a4c8dab685a55f0ac9427385389f8af2cd7309932d3d081099484564204e71962e2b28921590e2909220c911c388265590af3256d1b4ad05653316b674cb061b2a3ec32d6b5cc9d)
(k 7 12 0x5acba9bb604488fa2d62be3ea7a14f5d4a28b5a7a1815aca7afa4e8a2842a7a14f5d42d6c0a8a4f45ad7d274b90af0a28cb34c514af1f45ac2ee54d6b5f49d2a41a51f430cb315921ce70ccb1a13a34d692e2888998511322d6a28a7b165795a2ea1595fc5ed5f0beb226054f27415e9e85795a169444b9857d7b29ec093a7484f4950b9053aee30c4441b644a793a0a710ab2854a2214f1a4595452bcad34cc9))))
(br 87
(br 106
(k 7 10 0x4cca78658a28409922e4a70beb1ea7ad228a28ec38c30c917d5a54f59452c296c492213e53d3314717f53d6957c6545a54f18f0cc956c482f48b3325f575052d8f5c463cab64d3356414f14f245c3266c98a78a3a424cd7514761c1995cc3259d2caa38ac96550c2fa55a9eb48c794f2ca3325c5695156b)
(br 162
(k 6 8 0x16914f19e06194ab884e95265ad60b15a433a5a4a9594264909990b29962ca194cf2a56b37417d1b42c461ae2b5820459ca92b4152b593a6985945945cd695aca9374c9)
(k 7 12 0x4a9873a404aab24c9ba55851c9084a946698314dd0a7a66484519a64e81525e85ac6d17a14f5aca9324dd147051ad6a79a655b16054a9ed182a4bd34c186a786c54b29e3e93d3a41626982ca5e9a6c39721920c229e2d85a5ed0a7b0e675754cc264264bd48453ca334c4f428ec38a3b3ab484aab26e93a14f2a41725e8888a394f5d4c534c27428e53d6b2a45644f8d3264dd2ad7d)))
(br 105
(br 92
(k 7 12 0xb5a8a23433cad27a16b2d2778548952dc9d03c88b1ad1790836f56527a4a8812b45d44f45d52122c5cc8f92a4e9920aca42be8514815b42b25acef0ef22ccb067916b982b521594d5054ada23412abe93a628a985188f0a32662f84a8a91692757d3bc2d6b28b4a9e6781c98b05197d14762d6525453cab2dcbd)
(br 106
(k 7 10 0x2f42c4e90bd2242f432cb3b320cb5f4b3a4212499053cc929c558b580fabeaa6738b5ae62d2b29624385e8850991d2368156ac832cc85584cd597244cc565d510acc8921920da0bd1b48b02b236956be8924ca422d61d31125eb3a39c5ad730c95956926c2424c8c914547c274484992f4c3)
(br 169
(k 7 11 0x11a30c264c682a4b88fa29e25c4f93abe9622b41112b24f99623e204a396b09f444b111130cdd15917929e1715f42ad5932c8fb261de53c67877996b585491f2be2be538b697d3bc2f2558999935c4c393e8898a1873125e4a916b0c395217961c47932beaca29e2660cf5ad4f26c2cabe986b486346917d17163489132ac97a1863dc1b45688f93a53822cbd33cc9)
(k 7 13 0xa91b429e738998a35dc7d31426461cb88da2a4bd09f16e3023ac519692c447c27ccb3745dc53cb118664847cc304cd87444a194f27cc5053cef26c152378970a930a4f9865e86054f0604eb2dd5f62c9d05ac9956404fa664cab262847c32d4f37452c47d47073ad6a798a1122f25481c54f26c224c32f57d14b28e0b4b02b58b4acaa7b165585dd692d62d229e5acb4952b280b16054f2ceb59d20cb5ac1b414e4d8c32b56532545))))
(k 7 12 0xb49024584c8a128a0a127c53c4f9162755330c39cc50ac93a0b9aa653b1e05b172514b714ea7854cc523c2b20bd565532745c93e6589e8ba9872e4595450af8afa66588c3274c91990ac97254c53ca9b0229ebd945023d5330c515796ac3159922c29e5caea678196a99ba3542a6b281aac7aa653b0e2a6325790cb15339c5f4c9165065b26a99ba0cb22cd553cf7))))
(br 162
(br 99
(br 106
(k 6 9 0x18327ab993a0699672b4910b5b5a27ab999d274690ba82c4e715ebe9221962d6b993a7484f4850bdae64e99209099334cccad65d410accada59499)
(k 7 14 0xba83c95a10a13a16b1a5595210cb5c4792b40e2b026646d32c09d16b6652132cad264264b93b410a3e8ed10b16b33a578bb84285495aa99ea08564423ae604a8ad1c46c4bfb4a484b88f216b19e5695206795af3867b5642aca6983d5530851b919e56aca759922d259c0648b1604b993a1412bc7395ab4a8e2e60c68c334d810ad39d4f181183196b9aceb583563e8b595a7381624ea8e4cccb54ce9))
(br 105
(br 178
(br 84
(k 6 10 0x7d2e402194eb589b19e3e842ada2d615e498b589b29c15e5399e56992057ad633cb716217551cbe86796e14f27e5b8af19eb5b52057ad6a08b15a4dd)
(k 7 12 0x3e8d52e41f476992056bb21a52b5b93246d01cc5796e7c8b89692b41f26e9623720a71b415adca421752b57122c7c85386d27a2f25692a64812ad295a5c8f20b71de6481622bcef3246d05d48b3257103b26758b2b4c91ba4a85ad3d0605c134a4c9ba7c90a03e85aca716b2bcc3354589f205792a6aad22425a415e27a132b6b620991262bd7d10b5b4d51f4f92e491))
(br 169
(k 7 10 0x1861eac6979067ae676833dab32411f30d7d067ca719eb996d3259d05e57d04c94e19b6049f3b51f05396209f5e4ad1795f41de5e57151ccb065afa5c81da4b8a397729d1f3259306499639c32c73a9e1ce266659de17369c1724582e4857e4831790bc8952b4f50ad39d8b33d6b)
(br 181
(k 6 9 0x64c9997506757f4cc5395e1925a45f4e70c917d15a738635710b8b1a42996dc86b4bc8d19796359b07cb462ead0902b1abeb02a783245f5a90c915adc9ea15e29ebeb02067c428a96f58d1bd5e4cf5cd67)
(k 7 10 0x61cbc8754e3b662fa1ead9b1629e36666d870ad655675d41ced08ed2d22fe35a3756953c2f26b4ad2da16e4fcdd11f16d6845b49305e49f2c4ed0bb9a12f28f96ec984f85696d16d3745e4ed47c2b46e9eabfacea08ce8be8f95fc07cb5ec08ad0d3952beb16302bfa9e0c93665b85f4af61cb98199375955cd750af1ad6a42a46ccb99025b814e57b46beafe1061ad53d750af17d1c16b57529d935a547))))
(k 7 13 0x1536642824ead2658a9965324dd02ca488852e4af14f33c5945385c86495e428a982c48b5a49d32cd50e706acba9fe07f912d5afeb394f07fad21525c54f51c3fc29d8f0152b99fe63cdd6740dd21d8f0b69ba7fb26a981e4b495a2ea214b11721ba54aca6585d4b11752e43a4a933c1815d54f0b15a41933fc67996a981622ccff0932dc2c4cf0ff19e4b87a9463c8bc8ed03796ea790a1862dc53ccf2a565324eb)))
(br 144
(br 99
(k 7 11 0xb58694ad17a768698594ad3b45b4c1ad6af82f2568bc97a5f5750ed2fa32e654bcaeaac8354cb0d52b42fa6597ab485685d5791695acbd0c9069af2c09dab2a8e0d5ada1ed5c4c296d5fd5f1851922f4264699f631a5f5790cb3b55952c3b40ed5b4850264e72f435e659dac68354ad01e4ad32ced6642e42b4790711aa1aa3e8589da2ab7a4586f43d076afa19e27dbd1543b417a7693e0ad2f4cf634d30c49932d66587685e89f34d8d27553)
(br 105
(br 169
(k 7 10 0xf523e13a558afb0e11f2759d076b3e47d59067ad623ec982f455030d9747c9d675711892d60cf5ac133624893b5710b904cbb20cf1c5712f55963419230cb584cc8f956f68da19d3268f85a4bd33dbd0bd0cf5ac6fced6356d0ed2d60ed57d8916b5a4c383b51f05ead63b4cf63565)
(k 7 11 0x6a85acd557c3542e6cd82f4e75dd7d50c1815ad7d07c9aa30ebeaea02fa539aaca9795d55906eb3217f17f675a30cb5ac19eb591616b6f4354cb29d7d5a417f5ac769922f43b4779730649deb5815aec992c59561325e42eabead65c81f253b0e2d2b59aab2a8e17d0b49026142e56d5fd5f05cb3219d23c5cd9717939d7d5654b))
(k 7 12 0x32d3356411f32ca754cdd0a70af065ad2a39534ccd50c30b917d3121332755952c2c45c8b28b11652f4ff51c3fcb48bcab20ad3b4624cead233ab8afa03f97a30276916b681fec397a30e76acaa99961532f42a65e85eaf2538c313f0892f4ed33c5941651fd5328e33c5b9da16e9984e9892962dcc3324eb)))
(br 84
(br 180
(br 99
(k 7 10 0x39a9e29e698c91d2192b680ea5f4e73142fa6999214f21c644b33a4ad0222c697d314649a61110fb2c58d2fa282ce9d24e8ba8b5b1a2a6ce82b59d066c9829ec6ae2b385c54718b53cb70a595e19333a44456ae2698595c10fe2acb894b19d51d755f4bd)
(br 123
(k 5 7 0x2fa33aa99962da1c439cad073a8e3165f5655d4c516502b44e91629ccb54cc9)
(br 105
(k 7 11 0x14152cab065d41172a185ad752ca2b46e8b28c0ad6c6a9e2bea5b160889165e85eb3a15a37410adab3ab2899941010da93267782cacb91667ad6c68ce864956b6aa630e5ac2ea55aca2d6b88b2a861566745dcb29922c412e2f436a1615a73ae2a38af94752c1b4196ce98127430c2caea99213a5892a222374136998c31b41964f93a558a78a799f5acc983249d6757154d7d)
(k 6 9 0x2f26789d62c17a678b293f57c2f2af865a82a5832d4106e94eb2a8e7f832ec3a9e1cea3afa19d1043258b18a2e20ceb1a568dd1e5990314ad0e70aa5e9962fa64817a32c555f42666fccb634dd61c0dd29ccb27553))))
(br 99
(k 7 9 0x284da97a0bd674b6a7e0a15b442c73afa17a17ad485eaf2b2a8e1922825099314159c142b683a8a1674beabea58c096514b69c2cad78c98b7171296d385585bae2c5b9a5e8b5965634594748438b28fa2743a2b897ad4819eb2b662ad895f54f)
(br 123
(k 5 6 0x2ce53c2e40e73e57d53d4717917951c1722ad7d53d65)
(k 7 13 0x15f52c192c397153c0c4b469998328e52d5f2757d0a0833db35cc5e54759450411e29ccb52c9fabe7f817d57d3328e658298594bd1a463d7133cb901d6b8b9a5e85954f634b6852cab66451c51c5056752c0b742cbc97a1652d65e8dd2ac31ab896b2754f62c05cb96c39f26a45fcb597357ca18b287a87a96b2caec8b5b121e83ad5f0b95958707a8ad7641e36049d6a57117118d136b28c9ad655a9e0664ce902998eb57d4b5f4d3))))
(br 105
(br 190
(k 6 8 0x1933120ab62553053b26a38b89893d452c17927d8708faf255aa688853d9314f5ac52ca9b12c08a982f4d50af3242f4538f5225e90890f20892f48b0dd29ccb0c93dd9d)
(k 7 12 0xde8579472bece8675596142240a76fd5f11664c14151d935d59d06aa8e17752c4f55f27c57c2bc1a48f51c5dc5fd412f2a599617a6054f31db51730579aace8635112b2a58ce98527aaf82ac6e82d6659aaceaea33ac2a8ecc847d411855aca581c95ad9d4f55f62c56433a77ad633e14e659910b8a2217aceab21813bd6b63553))
(k 7 11 0x4a98615f37e16622c53a8e7f8c48314a7266c6aa626629d7d32c0be916588c32dcc90c903248b1bd17568c8132cdd0c906308f22ccb354f70c50b92f464863454d735041474f58113d5cc6149e99d7e4590fb099b3abd8cb5dc635913a46f49e8458911643223a46495e1d229c4f97a32d9d09f13f2a6665471475d42d65798b4f573354c7)))))))))
(br 116
(br 186
(br 94
(br 96
(k 7 11 0x589fe39c2deac9f633a089ab2ce98e5a859cc306d2e2638f106d1765c57d022afa2fa2fa779712d415a7f839c6b31cfb0ff4cd5952c06a5cd2144e832ee6b12569fe0e745cb59e2aca860c357c5ad8b039ca5ab2e69e230eb78cb98306513665c32d6f0c1bb2568dd6045c4ac847b2ec7afaa786398b2de0b89feb484cd9d56433a5ab2619d2d5a917c216565170c73ec31c5659d2d57d09d0e75642d5712dd47)
(br 120
(br 173
(k 5 9 0x45ca789f94f76421e658e71476ac13a4098a0e7624408992b4ce9aa1815f4a593f0a351cef)
(br 195
(k 4 7 0x31e2fb5a5f4a58c694753c4fca38a7afa6755f)
(br 63
(k 6 10 0x39d4327e674af8c997d51c30d4f0a7b121893ce388b3564186a194729eec8723566749f8c990f0c5366a18b5a7eac94729e438c98a0a96186a786186186198a1ce65a860e750c758c36cc52d9d564ef)
(k 7 13 0x1470b59412a42826593ade8a58b5a9e5658d065a8653d7d1d93420cb30a87abe0cf1546b43d58c564af8ac95f5dd3f0c315f18f5a4ac83bd590f54152d9d0a51aa13210a4f89d21cc5850429e45902265b13022d657d8915f28ed48878619d61ce62430ca7bb21c8be8a7b9a6a8619412e60fa1697d1a93fa2e6eab9a102196a194f63487565df0ecab24fca5b3a035aec9022954158c51c5059d57c1464383aca362d4f72469))))
(br 114
(k 7 10 0x53c3ac2dee08d214a1d64e8e2a0857d3f15f52c5bd4f62451ca78a394f2b42bec3851cb91fc9316313f29eaf92ed88316d6bf21f6e48c798d06ab3afcab209d6f43fc7f0ff61c53ca584ea82e4b1205cd895056313f57c0c31a4c39f6a7b6230830cff061b0e1d63bc7f2b6b795215f52ca785b8f951d81)
(br 90
(k 7 10 0x52db10bf1846482756f025c611f4d51433fccb09f13a1473fccb3ac0e21fe4e8a0959635850cb1131867385ac4999630cef1fcad8274711b50c68e2c2ad20e24fc624596040e2c28b18fa54ae22be22639c44d7751c2741ce4d8f60c33ec1ace723c39c99996a58b19a716362d41674c7)
(k 7 11 0xa097617d654659d60ff3143bc7d8ff47cb986d547099941165df21e266bbb3a638176b78ff32c2825c99e3522d2c99672fa0c352ca0b3a077ac6a094704ea662ce69d4152ca78fe17d2bea38af9630b19f64cc5f2cea5839daf2d216ee698d1d11cebea9eb8839d7d2964fc2ee2757d51d5b31ca9)))))
(br 110
(br 162
(k 6 11 0xc087594f56c3256901957b5d52a569075b365dcc7acea083983fd6729e5780992d2beab659dc119d16210f56c9966472996054996ad94f39d6b)
(br 78
(k 7 11 0x6385f9fe063a8e8b94127c2822dc4c8a331c3fc14f2dce557c2fd473ac28e1ccb713e69a221fe0a096e27cc714b2ecfb05493e29e56cb712269a3e1472d643c28e4f94f45cd3063a8229eb586985b98eaf9f65784f8b784f9330a793e63827c81162b4a8e8b85b91743c29e3e8990a096e1324fabe7585f41f4a934c60a1614131c548c13fccb)
(k 7 11 0xcf23e1d665952196196679ca1962822fc2b452ca530ce50cca8652ca39827f87d94328e2042ec53c5a54734c2c869902d68ad83e89916447c810ad1625d8af664d50c327e51c1cea39172042bea78568c09322042ca8ed684f839c812b429630932cc86189f192164c116b16e30c609ca29e10e678a096e0cb27c2d60c55b1932144cca0b3a7390218a15f15d9d09f0b739d5b06d0b658c44c871fc992a4c7)))
(br 86
(br 115
(br 99
(k 7 10 0xac8833ec2b2258a7ad6698a58d6a9e618564b88c1674beb4a0bf8b712c53d6b34c282a396b44c5b13f28a06f30d4f21c182ac8af8608b75642faaf899ab223b4e14756d9109915f2b2c281d4992a41e5712d4b30a91591835ad3f15952c5ac60d7d53d63)
(k 7 10 0x53cc11fe152204f11150bf0a288b204b33c4d50514a9304cf08114f1b45a8b91d5040b1a102b4b26788a08a78a796ea382d55b29eb5a8a1821810c33048f28a3682e4c15c4122e08f120452c5c94516914f6243914526427c5159d204a95f4d3))
(br 143
(k 7 10 0x14f57c6785b85144509d1c15146d27c17d53d452041024f8a79412dca90a0952304cf42c0a39932fc29e299452dce535413e2a57d14f28e514b734c16eaf8be8b75ac13ebe8b751cc73ec59cac945028cc72754b0a351cff)
(br 87
(k 7 10 0x15f28e1fe51c51d6b1df0e530a60ab2de98d0a394b304a2afa0bea96618fb1412d642c304ff14143ccf63c2165154f1476f4216a787fa8ebeb020c5ac6a09450c705f4d344c7fad2a3864c87a8258cafa960fb1fea587f8b79f69f82de8b9a63fd475659d)
(k 6 10 0xac93e1fe28e3985049d34a4f98e1456b435ae09023e4c90b38f9504cf0d505d9aa7f82dcc93ac43c28e57dad0beafe43d9727c634bf34c1fe6191707f9caa099e2d62be5ad4f0d59a75f54b06996252d4760493))))
(br 78
(br 198
(k 6 10 0x47cb588f97342c2e6b194329e8b9a60ad8f6548b114122e4f88891f2dcc701e4b88bb29489ad62d62b2a09fe07898a1e2c2a9e858a194f45ccb)
(br 190
(k 7 10 0x5acc098e17734c2d6ce98e5785cd6b0d68d531d1732c1f66387d9a68f83e55f15f15f2d5871f6a5834c57ae62d628ec788bb5665a8616951c604196adb3ab5a8a0c7085a3e6986b5a90a9624cb0658c714734d1f07599688bfa3e828cc70a295e2168f9a618e34c23e699722de6589a152564c48fae681f2d4b0244442d1f3154f)
(br 206
(k 7 12 0x3fd6b0af2d6ac83fd110ff1f657abe1aa724354b70d33e434c638b5182d482d4d311731ccc8305a9117117744ccb267fab61c114a382244b518299860a2eac8204705713541f6bb89f0c71a9326699aacc8355a904f98ec99feb4a8e1631e26982dcb18196bb96eb495263878828e65ae2615693554113302a4b734c63a823240d69a64cb0e12632c32dad5ad5b51421e6a8c38fb27c3ac778fb51c32413e4198e159504cb3fd4b)
(k 7 10 0x7fad615eaf85a4c70d33c432c63ac6a09430a096b6d4ada8a32634c6158f0c530ab9865db544418ad4834c638fab5831cc545d5b11f06098abf8c08c1614196758c75cd5f51c28e8f98f1813825adcd0d328a2be63851cd347c888b19a335206996e728fa3146ad8532da70c38c395ec085acc71a68f91162d4f))))
(br 62
(k 7 11 0x6aad2b88e08c566461cf10d316b0d36a55b0e732634d692a431c54869ae25a8738b8abe2fe2e2ac87397f57cd8986312c38b88ac9712d434ca93ed4b0639ce204704c0ae23c439c34c9f1aa31c65cc0ae25a86555b32e21615b68c1cdc10b198eb89ced48ea8ea9112de222adbfac4952a78ac9730b58fe6cc51d8f1596accb05a4a93c4e750c32e699670c1a9e1955c47d8c9a9eb4a8e058b8218e54b521526ed995ad45)
(k 6 9 0x14332c6386ada814f304a5194664304a517114f352565c12d44d73457cc387f8d530c1aa6386396aa382d4ff1aaa18216658c09a60d325c2d4549967391e2d234cd50b11aa1812d2564d339cc753cc5))))))
(br 162
(br 181
(br 192
(br 101
(k 7 12 0x18d1ba5f4374be9622fa1ce814d318d73cc3b720ff03e962324ef274182528990ff1663bcc90ed063b46e798709d0fa6996236b5a2fa0d35f5e90be9a661cf49325481da1f46eab65883742a59d56c996642943bdb93945f4a9857873da37354f1b559d71)
(k 7 10 0x6997e0c93fcc710b34e6786388799e05f4592d4ef21e0618da13a7c97e859a64983fcc68638cf0cf1de69b16a98d49c70be2fc1f22fe2fe479326996aad830cc10be90e42c1e2adb7669a9e738bd8b50ff59c336c68739ba1ba1f2f08d199334d7d53caf))
(br 184
(k 6 9 0x53c30567056aa6197316cf98d53c32c5990b71ce71bd35a0e765c5f8ff54c19e8590f1feb3ae60c115e678c699653d8f)
(br 190
(k 7 10 0x5a861c6d18d0d34f5ad026460b82adb321ad1526655b674cb02d59754c64cc6860b5a3e54f03c58782cc98d69993055b060ab66c4635a91ad0b37056971c2bc3ae3c587332ad8cbaa6ce9ce0d49b1814d306e58d59dbd10b0b32167386757f35a659530dd30665d6766573)
(k 6 8 0x63cce8de81ce569a61c241a2b5412a59d70463cdc8ca98f37237256b7a0a92b47081f42295adcb3acc8192638fa18732c384e756c31eb98709ce5681c2ec9c1214c781c241840a66658a08c92bd9d275ad))))
(br 191
(k 6 11 0xd68c0b0e5f57106660f2646a4f10d69e326478b02ad80c927c63a3e166739f63c453caf0589ba5c416238858b821aa56b5a99ad2031c6990a5686b4ad674674dd5a541)
(br 201
(br 184
(k 6 8 0x5f4b50ad4cd470654a08ed62c65a16b383b4d30ff31c31c3b47343b58b42cd347c1f41fe1523eb22e69961875f431c504d32b434ced39d53)
(k 7 12 0x858f16546557b0f1061d817a43e5b92d432c32cef1cea78638d33b57d56c1c12c4648ad6b4384c89b932a6e80e7704d35f43adad53c069b460d36e454b0ebeb825aad21c12b434c34c9d6b40af51cd3375410698cb15ace842ccb1ce6e838224cb52166983c4d30c58f153d6939c68c2a56f14f0f161d5b32d7d0ed0e71a6a783c4cb61c6b45f4d696235a64ad20ed30e698eb0ed3fd6760553))
(k 5 7 0xe530cff16f19e1827f80bb1f56f5f4ef32c3b45f5690cbafa3b43b4c15c4e7))))
(br 180
(br 190
(br 161
(k 6 10 0x61c15334d712d42e42e56f3046b43fc87ad67885782ec9d0b599654a1e16a61cd31d68882e4d305c92a1aa2e5712d41867f86993d2e4c10d32b262466465d8975430418232643bce6ecb1b5e20db93c4e7)
(br 167
(br 201
(k 6 10 0x45cb794714760473832c9d784c116f32e1ce1ad32ceb51d870d6b1ab188b860a8e06298228ec3b8216b56ccb15ec091f0608af060ab2628439e223858865cad90e5a87d1632b5af39cd3)
(k 7 12 0x878eb6ec06e9a63bda351c8b91103aca3186de96363c58c2c6ad99730c28e2bc628f111cd339d7f095032d0f28c2a478986de86b58d58c28c0b5162dc88e738649a30d1ab6d68315a331631668cf9b3eb8b026980b52c5b939c0c968de515b6b462cd1818af2b4666ccf96ab8b0260ad619739c1ce788c16f416f32d5361c2d454d1f05782a47d3c4470dd9176e5af39c15a30e36b826b58134c56c3c58d58d89))
(br 163
(k 7 13 0x146659823aa30439d7134c19639da361c34c6095f3ec8b856c609963c40cb1ce1cef0b466085785dd0b47c738e10a90a9704cb15b6548b9a610b34c3ca755812eedb8704c93c45dc5b87055b714c561cb564c13a6387385784e9de659a606995f17a2bc9d6745c58145c304699f60c70ceafee2831cbd5dcaf0c282f5b9704b10de8c9b826587398ab88604dab82649820bbb3a578549850ef5c4cb04739cd32d56b)
(br 165
(k 6 9 0xde834c19623982ac9ce32e58d530c157c0cb57d890698c156460d5f5fc1bf6255f222d89861820915fcaf17f57cfb)
(k 7 13 0x1a3674af2ce1f6b18b58b58304b5674bd1171875accb060ad673ab616a1a634a61afe624c78698c316a18770c16a6086098619669b46c482e26096ab5b3aaf8196548c530c2e2699872d458c32d871992c66c432d8730c6dc5bcdb9968bb120e73c4c58639a30c598565462c2de65dd50c55c60568cd32c62222f47387055b32d872d5930c10d3069a225489d3843043158730a65834cf08738bd61dc10cb98a19767d8b5c418ab7997614b55ad53)))))
(br 198
(br 90
(k 7 11 0x549e2568778eb38454c2b27f83fd8754ceb08d18637a126c39632f4f132c1ceb58a088896b5c49d15b030d6b5c5595bc2d63726288f0e72e57109322236a2e56b6142ccb195a0ef2c44449f2755334c5dc5acb108fab270412aacb0a5c4ad088aee1715ac615732225893a1832d6388af27e16e3bc6d4fb58c3ac7f83fc835dc9d2f4c7)
(br 202
(k 5 7 0xa18519431a95ac2e6548d491f274e10b3b121a6c994332d530a095364c1597f4f16245bcc58f15ad4f)
(br 160
(k 7 9 0x62c7f817ace8b8b1663ac653c2226385689534d530286c3aa6758b194f2de0eb27d5334c3fc58d7309f44427c3acbd0ff16b43c32d773859d31c9d14f33a25432ca984aa9ee78b58738b9b12a586156b53dbd0a199631ea7b0e31e19d7f4bd1730cb63dad58cf1)
(k 7 12 0x53d6b19d1d62f46eaa61673261d6a7aa60ff54c38453c7d9132dcd321eb593a05eb12b58624bd564f114b1b90b727ead8dc98b0b197a624f153d6b0b993a13327422e4cc9d77430e54b8a88858cad0b195a78b7232e4cca7899878b0e53c8b065b0eb38638d314f58d936255303ecc7963664ad019934c5b2c67395a1ce2bc32d632f4f106296e0d30c729650d3322ecc8ceb0a7082a6ceab6117674c72f49d56461))))
(br 194
(br 158
(k 7 11 0x57d1736214b1b557d710d49b568d592d4266658386ceb9e5782d4cb34c57d875040c759cb1ab20af1996dd171b52de5aa8ec980579965ab720d196adcb021412bd6f51c1827c45eb1e16aceabe19328206a8f1674b317a35264cc72d5c35656b06996a2741962f49fb1e16b5bccc99f0d362d9d57c2f46659d56589)
(br 206
(k 7 12 0x117067952a08608a3952de9a51531fe0d354c7fbda3c422439c39cd3164d52d41410f5bd0a5982d28e294b19951d150e118e3c41cc469aa5a95a05b9a60ff27c43ce131d1f051c9f1c269839845c81234878ff1de6a8c72bc32ab788b8b509b14a99aa6266a581e246aa6a09964e831c409522822b2ea870d596f4f101e8b791a08b37e1e89531cf108d354b50a39fe1e21892d4c154c54d6f0ef21e6a82a6c48a59532b23098243cc7274bd)
(k 7 10 0xd5152133564dc9116241e2e19473622de5aafe19951c5bd4f5ac2662dc4cd710c10c170c1827896aacafe1b3182acb122b216ea3865d8b2dea7ad65e853dc30c39b132a8aaa62826f46f4c12f41413c451ca98ff31cc78a9ae65e853ca9ad65c581275ad)))
(br 158
(br 206
(br 196
(k 6 10 0x698a51964eabe0c72742be56c9d0c7305cf06aabec397a0d51feafb5a0dfb9eafae22b2054996af868d5f45d0f0a91592bc2a4cb6fd99)
(br 201
(k 6 9 0xbf14727cd30d513e638565993162e2c0926051dad274811412a422eb78cca66b899629618e42c778ff51c08acc85bde35c5592bc1d65a8d517b31c504b89872c61595bcc132cbd)
(k 7 11 0xf12145049d0acb522dcb5078a821e232d59152ea8acb3228e22a2822347093aafb5a16a5043fc34dc30c36655f15f62c0ff73cccabe99ae213a1596a43fc8b3c42b24e86097a2a5c10f10f1454352e185ed5f6d49d6b45ec2be2bcc797b70cd51fe1a62f451caf5bc57d8b5c56b)))
(br 196
(k 5 8 0xd315227437a998e196f5ad5b0ff0e70e745c7d9f16645eab235a694454d29ad63d5f)
(br 201
(k 5 9 0x3325c4504b59e22d40ff5ac5dd472c6d68bbb4ab98778565a532d8f1471476b581)
(k 7 12 0x1e2a3b0e30661cc59ce15938acc9ad0ccab2d2ae605ab72605b51593ba71454baa0548fa588a3b720c145d596640c734c4696a0c5baa5990b39c2bca5b020cc9523e9417141332747d18f0d539cda8a3b025ab7ab88af8c30c71828b82f4f1505ad5fc07f2d432c62cc722ab8b72346c08e08b798b19f31c3165a982b8b7a1b931ed4b8a0e73a631e605bd0ad9462bc1927f93a659e237e372605a970c454dc832da3605b56b56b))))
(k 7 11 0xfe9522861116cc624a3ab6eeb32057a8e6a834d8754c664789531535c4ad1930af50ca78758c09dea993ad685dc9d0bb89f275990b98e734c5c4af0b893ada8b88b895acc9aa2d6372cdade09f28c658eb1331e262cef0cb22639c759ba1a60c3444eb1d50b564ce72b553054b8a62434c54cd89861a69986a9f65681a649a663ec9d52d9d)))))
(br 184
(br 138
(br 190
(k 6 11 0xa99a65a8da2a64ebb22d66a42d6a7947275bd13d32ac6832c9d30419f57d6b29606098ab5aa64f5990b52a609e89d7644f5e91c409d6a54f0e70fa275533156b1470cb98a62d5364d81)
(k 7 12 0xa78638d52d41811cebf96b53d9506054f0c4b02a98a78c9aa656b2ad684cd5b2b230e1ceccabe1ce1cef1831c608d231eccabec4832caca2e51d930b99820b50e7124d518ee49815ad3d03248515f2d4c71aa2be4fc07db221d6dfb32afa8e2bea585cd99302316778c09333ad5327457c9f8afa8e0c3664354b552c26654999302a995ace8c085488f15aa98c715929e31264c30e438b32b5536558d))
(br 96
(k 7 12 0xed2665bd5b0b7a9e29653d5f0ce9cd0f4b9276aa6c984cc5ccc72746f4ce93d2d56b61416a5ccada8e1b933ed18b181cedcb46f399f2d46a50293a0af09d315e533662dbd53c67c4e836a62b3e5aaa6032c7396a3b4c551ca586585e8a3b8219639cc52d55364d7d)
(br 99
(k 6 10 0xa385e89d09e8ea5c8b5b9213d2a413a5e857ded3b47105dc6d3b4796a42e5b96141c41e42d1932d65884e8b5ac65eb1a29e54c0e71c4d31bd2c624ad615b51c6ad5364d7d)
(k 7 13 0x1332962faa79961935f42dcde8a38beaa6d58beb0e659d60beb26338c28c532c51cc693d18d54c1ce2165bcada9e33ea393d5ac52c67d5364d7d23c4f46349eb160cdad6724c4b1aa98628b110b09e3c8588e2164d5afa4e80a9b3e52c8d39c61b1a4f4126325930f95ad7d2e4d3))))
(br 172
(br 138
(br 198
(k 6 10 0xe72b40eb444ad32a72854cad0a992202b5b939c8fad678b66c2858cad059734ca8638628f12042c9327d419e568739f5264950b195a2865ac9932ad985c8b195a073b12999172d64c99556d99)
(k 7 10 0x3c41ce7887391113f7a5996cc31c789820e728e788c9943665950adb326e87d8878639f63ad730305176642d67885a982c299616b4fcb19ce9e8628a19ab694274d28a7baa09d6cd853c409a275d530af08275853043acb19950c12c65ed170a1b66304fb6657d))
(br 114
(k 7 10 0x30c1965b85bcc1625a50fb0d50ad30c3ecbb14a49861861b1e30430c4cc73112ce95e0eb2dc61852a2e65b3207797ad982b4bd16a608b588b9c358d9d11127a13a0cb58c0d08d13a11158cad1859d6644449e85689d27e4f59d6958502d4ff30c16b3fcad33c18633c610619225ab3a2b663c1fdf90cf3c4bd05698e54c17a13a568c2f08ca86196a488754ca95a295994442d413a998af3f230843ccf3c42959932d8d)
(br 120
(br 198
(k 7 11 0xd30d32b44e856c4aaa65fc39c65a860b3b36a9ad6cc8b18a594f5fc39cc89f50b18569a6dc8cb23ed9856b3ab5b0a2d61ce64cb5a9e52c5ad4317b2ced587f93a19e0c331c29eb58a797b50ccf77c5ac67b3a5784a8b796b8142821467799e31e73bfa14b6758558cbd)
(k 7 12 0x13a1a453d5b0ad30453c951432265bca58a594332a45c39d4f255d55f418e5683bc7598e2d66797a0b5a9e4f57b2c61ce1ce2c66194f5fc53d8952cc10e71635fcb5835656baa0cf4fc30d4b2f5896cc2660e710f12cb570d63675850a792a33a3725f49e99d64d8569416b39db30a5030b7a694ad04f9a632c9d674166739931869e8674a318265439d175f599))
(k 0 0 0x0))))
(br 160
(k 6 9 0x18733a27aea8c38afb3a5a8b5b7a18927a6755f6941835ad4f061dc13720cb61da95ad536345ac54c4eb5a634694c6bea04455f5edb134a635b305eb5a27ad28b5b7a16b54d8d61ce5)
(k 7 11 0x6dc1de658e751c56d6b07d95e332186c49630d561ce757d1501ced898658c16a38661b3ac3abe073abed88adb1ab59e23325fc68432cd0b26be82f4e50c6b3635a1fe67d9561cf10e50659fe30e739e2e185eade18d32c30ee096abead60f10cd9fe5ec2d45e86ac60b7e65afac982d4f10ca9e2e197d5ad5b51d81)))))))
(br 161
(br 178
(br 180
(br 96
(br 110
(k 6 10 0x3c95edc83c9367f8e70579ee2b27386945998617351c539967fa2e02aca7674c88578cbaea619fe0bd12a619ceb5832cf71d615673a9e09f2ec20cb706d2f420ce70c906496e8685489b2ac2dcff2bcfb)
(k 7 11 0x8b8698bb045c7734d4f1f67b9aa06d0af2f4ab0af30c5d46289e8558952f5c707b96f21ccb34c2f43165eb8e18a6599e19221415e649715dc322b58d52f25899a7785482689518abe8db8af3169e8a98ff28a12a2a57d06992a2a4b92b42a63fdb518b2eabe8ba9aa0d56dc1ea698b362c59065b6a0cb2c57d2a4bd39c5d43163255353c6943fcc93ec0c92b49504dafa548bd5e4eb))
(br 102
(k 7 12 0x62c514af0cf1a60bcb2e58ccf0b995e62ccd862cab5acd33850f0ce8a2b365785794e0a92bcdd3ec2e247856853c81162659ba0e208f2a4ad38432c5c94f2823ecd53dc2e48682ea5ba8a5c58318b0bc95a62aa67585157504f95e17a2f22c8a923d9d1530bbafa54cb791e2ea5c9961861eaa28408bd67462d71354ef)
(br 138
(k 6 9 0x1950da5f4ce8254b919e32c0af2f59d354ef15335a2ea5e9d60f73163e88d3842a42d669a1e06d152659ee2a6758b78b797a0a9514af3ecdd)
(br 90
(br 117
(k 6 10 0x3ddd53822a6298a985d4c90f59d056992a295227e51c1927b8d37a454dd52540ff2b58d27ab8834d531713fcbd)
(k 7 11 0x629960a932c1525698a7383259d3122dc1522ec6f2b4e10be85328a6748113d5c4d505cae20da7d82b49309eae26a851c53d5323cf53dc2bc17aceb6a0c69568885696ec58c9aa60ad2dd4517f31a2c41222fe53cab62c53d7511c5dc2bd1706e5d52aca2a9ed7afa738548d531a0b895e6aa7a12a4f4382884ab28a36afa1750da1aa449565c4bd3bcd3))
(br 84
(k 7 13 0xad3843fcdd0e710d15a708659ba57833d7d0e7435630e70cf3842ec2ecb71462e61fcd98a0b3a659ba7b815e5b9f61111e454cbb0a2a9e33d6b0db9c15ad0f0b79062bcfb0569267b9c21ee7a8be81f64797a2fa629460ab5accb3bc10a32c30d1109517d1955ad452b4e117a31a5c4658ad314e734c2a6ce9450659ee4fc410cb0cb18339ca39023064d9061ee34d8b0ad3141c13aab99fe3665f42050d51c5c5835d4eb)
(k 6 9 0x33a1baba9921ba5683746a86e992578649d622e7a41792b4e11bab589e9926990a04095a6e853c5d9ee19b22ebe83d5ad5acd335491))))))
(br 186
(br 188
(k 6 10 0xc79ca1cace8c88674e55cccd0eb01976f49b1625099e72872872ae65e9fe19e34c305ad0b99cd2a466cc12f46f4d6875bf60eb63dcf3358b)
(br 196
(k 7 13 0x5acc10869823957b0549fe10f1ce568f51b16bc62d9b0e70fb3fc1ca7fae60e53fd9b734bd1b10bd9ca3aca90879ca1fe694eb3050d0589cebebf61ca2d62f6ef875b66075bea3f875b667f817632ce51a6d897b2aca90fb1ce1972f42f4c90be94245cb59527f8d50eb0c217a2d63d845c5d27db116b0fb06d285b13243ac63c4f2650d304dd1b113f31e31ecd8d998f6bca907299b0e56bca93fc63cd7ade07a8559baef85acdd6cca95f58d)
(br 212
(br 198
(k 5 7 0x19a2d66983accd2dc5bc3fdaf3223966acd9afa6595907399634c99)
(br 187
(k 5 7 0x19a33a5f4b50d79ee2fa778d79cabd85e99d21a19b1f2704ef0d3182704e75f5b1)
(k 7 12 0x75b9a7f97a1ca0e5654eb4341827d8cbad6be8a281d6549fe5e834ac19d63950d01cee5b36bf822e34dcb674c8873b36d78514e707f9f675b2ebe9361aa3365e8b599a0c90eb2a4ff0649ad1af6754533443c1fecbb4a1cecd864b5e8681f653cf73547583e4b50cb2a4e75f49b07fb9a22e66862c51dab21c64a1a1823166683edab435730d50ff2f43250d66c3ecb5afa58bf61d63941d6a38aca2e1deb599a1fe3168b8b5ae616b62d9b2f5cf)))
(br 172
(k 6 8 0x1f619d2446097a37431a6e8eb1f938272a1a19e30c33c6196e3542b45e96a17a609fe0c139c304dd19705a8eb2f4c13ec64c6e98d53d7d)
(br 124
(br 252
(k 6 7 0xd2956c58d2ae21412a4504cd68433463c31e6eb36a283ad8f5bdb10674cd1bab78668dd62c6c43aca943591)
(k 7 9 0xcd1b324454b165c418f3aca9684694435b30b50b56cde10bebaa54b221d633439aef8c78c7b9a55ade0d35dc6e8b50dd3357d0778bb96e668cd97d375456c40a2b43149220cd62c335a110d17d125917843ac37451855873aee5aafa1770ef28ccd0a10a128c4c9baa2b620e75dc5881a6cd9a1514dd02fabb99a7786558f3aca303757d34c992a5d9))
(k 6 10 0x8693228a5cd952a42a46099b5c421a6083acdd2a5910335773bc5f4eb06084d0da32d0d07f8daf88a28549fe4f885375b1))))))
(br 198
(k 7 12 0x568ed22a10a12280458db12b4e505aa8a1cd1eae090d10d39417a428997640e543c7599a888c797f10d0d319a7d8a994521a8bb5e5059d2a5a9015a7d8dd1d68699a21a32c43465b3a0af33c658cd16a888e886942e6296e4910c3191435f90ed2222f6f69f90b321a57bc2569caac8374a9063d532fa54b820cb284d282b4ff0ad434891a52e42e43fc5cbf2488124ad21a15a5b4b96c436e60cd799b20c0ad30cff2bca939589)
(br 138
(k 7 11 0x51416f29c514dd33c28a549961a6354b79ca878b78bd9aa51416f2dd7b394fb1530d31452dc5f46e9467083688135406696e5caf6729ee0ac86d35a6a8d890f060b72bd9cab681523e9c20da6aafa070ccf5f5630d55ec152d48b5b12b797a1622f2bb99a778d586e8a935ac1827c99326a982a6ceb5219d23d895bc0a960d455eceb)
(br 162
(br 188
(k 7 13 0x2a6698395b133a6585499537267426cdc863c7718f32ef1baad895a17d7541fe3947395a0da394ed0ff18b2e45d7f45b4ce83bca95f419e72b36f1839c66cc7ba626ca91833c60ef30c739062bd710690ed6e4589ca3b9820e532c2e67299a0ad33a548684f96c4d30e50ad0d31ca768728699ce2ebfa2da6f43bca91ca55982c98c78708589b93959b5ec1925a8c13aa0ad1da804c15c419a34db13e5a5)
(br 212
(k 7 10 0x3359d0b5106d88669460b59a67785d9ee6a8674790758ed26c42b620ed5c44a90d304c90758609ce6587047c96a2fa6b44f495304d3026cf72441b4c1354990850850669e564c9b6c45ec4c8b5c026c431e75a1a39a66866afa608254c12fa73c3248507598273c60de52f664c9b674a9)
(br 124
(k 7 10 0x16ace82d59d784192ce82d59d132f08f206e99d34c9905acd343c34cef0b73dcd52443557107db4a32a5187b8b5ade11734d930f716b5bcc9946ce8374ce9a64c81f4cd0d29a60bb45cf708b9a63de29244d56843842a4dd18f326e69b70d30d364c8319d0da6841a15dcd369422e69b265182d41772dc85374d3265b1)
(k 7 10 0xd68cd0f2356548305cf0c15ec1dad699564d71086b4a0769561da2ab262ee3b4a7b4a6084fcfb07d9bad5952c885f5d50cd6b40f75dcc19ba868538d327ec983757310d35a265836adb105b46d6b45a87b8ce886bc20f734c2b4369d6d8b5a5c47903b57d1b41911a51b4a13750d0569f60ef20cc59dab89821f9402568610e52442142150d1cad88435a5076ae24348710d2ccc12e5b9))))
(br 210
(k 7 13 0x1a67694f0b96c43fceb0ff19d0ab32ab69aa5a83b4e70d345c0f720c9121ad8820cc59721826a96a061922304d543d630ab1413546581725b9ee07912e619fe4d862cff21a0579fe434c115a618cb0cebc2244609aadc81f660ab26e85b476982354354608304d56e4b91f2bbaf631605096ee68cab167c8dc8dd6256f)
(k 7 10 0x698322db87b9222d48308bae6122bb9894356302e58943405e4ad2ccaf33c2f25685796e618368624a9172579827faf605cb72375891891b473c6bd770bb9962b820cdd62463c2acb70da7cb9a0bb8fe245a90b5b72375892bd6f)))))))
(br 169
(br 198
(br 101
(br 123
(k 6 11 0x33c19ebc96d14f0a2916679ba39c1ea5a8993bca505699d0e724c3747794ab4877ae2d98778e719eac8c4839d4f19e5685bd452657d029cdd1ce548b528a3c4ff)
(k 7 11 0x15929e3b49f16f03fae6c78b99861761762e6f18da1735149927c0f2788c503c9e23157333ceb0a792633c24c67853c930284e563c7f19f0789e18f3ac1e4f11a6439ce05e49d5cd45079116274f13fc34c27d6f19e1a61ca768cd1113564e89e09d3c41c35bd873ac24ccd06bcdfb2616b6fd8724c5f4b5ade6990e2b233ab485acd33ce336c7adacf8788618ce19a24c3c56f176c3870d870cd1fc498bb27424cd328cef))
(br 76
(k 4 5 0x7083dd153741cea78a293e3bcd3)
(br 81
(k 6 10 0x19e76867cc790e1ba34c34c570b4b3ec593e2e61423d5990f52e66999e7585cceb3fc1b163c1064eb3a6685bd1105a99e7a9a6778be8be8ff5ccf7)
(k 7 13 0x38411e459fe39c3941867285e85498a6456934cef0cd023c9f3342bb9a1ce3fdb704f9a63358b3ac17a6789f0870cf9a607915215d977343342d2cf9a6c593e0791cab987a9a6679d60b388b394c30a10cf11c33c973acff0d32de3fc1265a99e067a2e2d4b30cf2ec699ea7b829e69ad229e18a5a834d7951434cf15f431453cd364c0f190662ccf394a139cad))))
(br 162
(br 115
(k 6 9 0xcf2da1cf2a464c830a79aac5ae20d55c41e2be81e2be9a66a86e878afa60ad2cb8b686aae20c12d461ad2c181975f4d30729062fac599e5685f4779a60ba664b499e6085b5a71693c433d7332d79)
(br 101
(k 7 11 0xf18f10ca9feb985f4c7b7222eccada1fe0ff3aca93c61de41ae2d58dc8908b9054962d4afa07f8f73246d0ff1ee41ae21062d678ad2b781921731dc6d0b98ee6549927c679d62de17d3c4cf3dc1c23ac76ae67f8d38519e31b483c63ca316d0c1295a720c2a4f13bd79)
(br 122
(k 7 10 0xf907bb2e61cd58548f15bda916b6645f40eb2a4ccafa19e5aca7b5acb85d8b560d6907b8ff0ad15dcd0ad0ef3048303b4cf3ac1a6a79ee0ab60cef62d710c90eb1de6683c59d1821d65699e0cf5f427c2b4cf3ac304ef34d79)
(k 7 10 0x2649f61c3c4b3afa5b4106678788eb30cff0c10f95f4664665915b4ef05989f5bc32421445af26781924c86649963c9f19e06e4bb32419abcb1e4f82b5791da6790a7585983c4a30b32144999e1e20cf65ceb0e524cc33fd73))))
(br 180
(br 182
(k 5 9 0x30c3bd793043bcdb8f105e5a35bc3dc69aeedc9960c13bd1107f96f7ac3dccd5cc64ce7)
(br 190
(br 197
(k 6 9 0x1d6cb827ceb0d30bc9a65d9de88834c34c8f1667b8a79d633ec18152568dc982eaaf27a834df332661c33c88833cb529e60af260ce7)
(k 7 12 0xcb1fe29e7387b865d4f39c6d10d16f2f216b5bc1debbaf2ce9960ab0b532cef0d519a2f4cf3d453c29e6ab2e102bc98339cf10b59e22d429c5a9e70e22cc79c59ade5e4c1030e16a27c61b46b797934cef4441527b86a8d186f53c5a9de0609a6679d67a834c65cf10dd0de60a9e1e2618608290c16bcb539cc5))
(k 5 6 0x33ccb3dc62ceb0bd0c397a7898b3bc2f4658d499339c32c3dd7345595)))
(k 6 11 0x7357d3ad215c40c50c13c4cf70c394bb05d88565411e438b999e659ee02f4cf196e1b7a66417a598c3394ff11514a2ec2f26c4f122ae19deb6818a4857d5c587))))
(br 172
(br 190
(br 115
(br 120
(k 7 10 0x28e5586cd8d2d25d57f14b5cc266c987bb1a5d57706298615e0af5fcad34c2f207f2d5215fc5a57732da30305bd64cc6848467860a66de9a51896356306accb06597a434c368c1d65ea9ebab1e0c51aa244698dc9ed305330c145d99)
(br 96
(k 7 11 0x1aa368dd065b1e3bd930c797a3545c9930c78c31f636b3215626457b4aa5816adeb1e1aa2e5ab1d55e5630af1634cc4cc578c51142bc5dcdea66314610d31934cc578c52d56903385e96ac78fb05eb1ea7831e5aa66bb8705ab0568c51fe3546d17a5a8cf68c2f42f49937575)
(k 6 9 0xea8355c1844910f90ab2f5e1058d71354628eb1710ad17a2e26a88e17f2ee704ab1635c5af34d690990132bf9a65e8dd32c1de69863caf2ec4cc68cb90ab264b535521)))
(br 136
(k 5 9 0x61a1e3ad8d0ec8c691e1862ac698cf2ecef0cc98660ceb45409d43c7f9c217783c629de3ad69)
(br 101
(k 7 13 0x678355470b529e679ee1756242eaec98651ceb05ab125d4764591ab1d6a5852c558d518a3de764f12eac799e17b68d471791dabb9de1c23b45fc5edbf186332635890c133a63d773bd170b505d5ab23ccc9e21565ccd5979304ff)
(br 94
(k 7 11 0xc68758c9a2a60833d8d58c2b43c4c107f9e26a80c33c4c13bc8f075a421d6454c12edbd07f99e2421fe609ba19e11e6a9de186624784deb2e2eceb5d43743ac7895a1de1a668cf13540d247875a420bb3bd150735a33bc758dd5d4c16ac4543ad2105d9d60cb9fe264c1375755cc3ac58ded1771a658d6909086e9821deff93e0c1b465dcef1d65a832e619d63c50d5d59d)
(k 7 13 0x67bf60f1355b90cf1fea582ea7d8eb5fc5e47599e1e27f861813e559ba5d80d5254cf3c4ff0c506f29619c266a58ba98d764a330c558668991825d9de17533c19e908c119a182df98927c7c8bd86cd751a533260a961fe6e98675b1e50817f2ac7f9f66e8e11772f278819e789fe04d9566e9f6033982668ba89991e6a9dec786acb1a421ba3c466b322fe0d19ee909930d528e1c29983edcb65d995dd690f10d198f52cbb9de37575674af)))))
(br 198
(br 120
(k 7 12 0x1775d4b18d2678d32f41863145a8af16b15e58cba8592f4cf63c34c43c628ea8ea8be3aac99a67395a0e72f4990ef2ee3fc06d1d67797730c1753ac5e4ef63cbb99e17a7fbb231e17a7fb8631e33a63cab19d0a72cec799e19e778ff5ac31e5fc3b4184b93948514f34c31eb197f0cf2f24cd7725c394768729d52acb539ccb)
(br 127
(k 6 9 0xdd444eb0b89d61ceba96a0234892d45e85c96e10f44421edd96765c52c1e50f16e7395a61811256a222f42b45eaea1562ccaf33ce5)
(br 134
(k 7 10 0xaf67432d0f1ee3ac2dc7b8ed0274c363ceb05d9ba31465835e5d98a4c9ce9087583aa284c539d752d43ec30c19661a1e061b3a579f670863cc33accd06795e1562ea67852d772c62d687986738c78244c30bb34ce72dc5dcc8815e5a9a633c244c339c112619d68886e56b1d63dc274c7a2e16b6dc5ac830b55d4e732ce5)
(k 7 12 0x444445c95c45e99a1e132c196e4b121961ce1ce41b6e1792c673a66569ca1961a64c8ad4842bc2bc69830d8f22e0a72856b32c33c1ca3358f32ce143c3340a12ecdd19ac79f611131414a659ca77833c6583c8b7196528214e1122175184ca91232a3c95a729ce1ca6242d630ce51755c422e728ef2accb02ea1856308a569ca739112e599))))
(br 186
(br 204
(br 206
(k 6 11 0x14127c86863dfb18352c3347c87f9aa428678bb36e60c505b32d650ae604498672827cab099434dd0ef1ee1de3dc99354af0d521a0fa184788e6845304ad0d51ca304dd39c0c139c394d54cccb)
(k 7 11 0x2ec5ac45c5d96b43445cb599a0868f2265f11f132c3e4b498938a182e690a0fe16b354354993046947f956509bab98e687f83fca165c1827fbba6e81d6cbb9a868db89986ab2ad28196daad6cdadac78628628b595a788568659422d65c9ca18f394186788659c93947f1332ac7341aa3693260ada156354156509ca0a1264c1374e7))
(br 127
(k 7 11 0x1ba7b8eb0f71713acb50738b58d22ac32c5dccf1aace97a788b684c9ba0e72b57105099e3bc30ceb19d19d264dd0c30cb1337449939cbd30409b63cb586eb2e22cc302cd9743c2e6504b3284cf0cf19d30cb705e445b3a2f4b6986374c10b9a1a31eb685ccc31a46085982d49130d9d354e5)
(br 120
(k 7 12 0x2b45e56d48417943ce71797440cf43da51b5774cd0b9bba3465e5a567416a2d6509960cb43ccd0879ce21ee895ab69ca18f39c1ce65b661d66ac739823b26859d0bc91704db1eb599e0c96d4d09ab067996ce9de28e758cb8b90cb264e777c2dada84c86967439d4f075b1e0eb63ccf1cebc8bda2ee897a063d6b33d0f0cf3dc7584c8cb39d0d)
(br 134
(k 7 10 0xcb2e61960b73ed210b7196669ba0fb66cc7845dab32c32eca96b5cce50b9b063460cb30daf2e6c79d61961426e84c98a2d66a853ca114f3365c8a796b43c759ca14b24c655470c513232643cd565c17165c6f0c1b9e4d94b7b468cca9a90d56743144c9ab28e3f8a3956fd829e4d9121a364cb916e32db52d4e7)
(k 6 11 0x778cb06e9f617a734b69dec7829c28eb48c127e5ac893bc3bcaf0f709991e5acef32d9d12118273418244b3a18221e72ada374e7)))))
(br 182
(br 180
(k 5 8 0x75860bda5dcbf8c19c739c073a66cc9828887f90d147665730bb97f51d9d)
(br 204
(k 7 10 0x5dcfb52c1323fcdd15e186b9855947356304b9bda0684ef5ac182509f6c79aa1ca88af61d61ce2e5210c30c12e42f6c78c784684ece830845304d50e721e3fccf8644449ce2d639ccb63cab3940f735469ae60b35dc30d8f39c5ac0fe3058f39ccb3c533)
(k 7 10 0xbf99f073b921ce55b261e56457b02918918917c69065b122b4b92f48680c32b433c7b8ef304f1195354e54546841836754b43439c64cbdb36312b99e29086dce50e72f2908678739867f81de3fd7b0c16dc386bd95e1ce17639db5386999ca6a8bd86593f0cb5ece53c5a5)))
(br 202
(k 5 7 0x3557b06aaf6664e506ab7a11137430ceb27415e314e71d65aad21ba1f63dc4f4ef35515)
(br 158
(br 180
(k 7 12 0x6a4ccaee0d56a4ccafe0c1664e2878b4ab986a85c95a1a3644c48322125bf16e6a4d56d4d296a1563542d4f1304e704cc579de112738579ee6a85784cc579aa778eb0af3849d0579aa6081b735273ad6bf82f5d521a665773c59d)
(k 7 12 0x7f81963550f065b1e578ff5cc1aa1ce5c95e16630cff5dc1f6c797f0ce95ebbac618963cb9af6cc8644d50ef0ab32c3ed736651505cd631a35edbd1730e70c13957769421e5cd631736959d0bda8219730c21eb997739d33664f1))
(k 0 0 0x0)))))))
(br 177
(br 181
(br 115
(k 7 11 0x21a16eda886b3a2a462cc1065d7f30ed68d6b5278ad22e23322e46a487a1a19678ad2c6869cc798748463ca082f267b4ec88cc857966c39ca10f63c32c2f86345f61c508d198f43c93087b4e21ec799e78ada18718d0bd11c419a61a311cb51790b896ada982b481822e46a9dedf90f2fe908bf837243afedf877a6629e679e2be862d692fa32ece853d9771c0f965d8b0cb6646d59163d75)
(br 125
(k 5 7 0x2dc5bcef0e11ba070956dfafa1892dc374c35bcaf05d4ab3bc5d4b717a1c23745c96f2bd8f)
(br 119
(k 7 11 0xd51a62ee5d86a8c79e22ec28c6590608f28c2fa519ea2da5f51134ccf06696963434eb8afa5d433cbb8af18d2fa889a619d5a58730c5b42fab790e28c06fd9969d155b43958d4441115a58d2ea7a837e6a8cf5b45b4c8aeac784f4f517a2da2dafd90a1694f45a5156e41bf665eb16961d7708899e32d8d674ab)
(k 6 9 0x5a4bfb3a16d39415e6eb3a2ea2ea5785bdcb2dcf518f13631e2f81e251b1a33a1466458f5d59733c2ded38af0e11332de728af30c1ca279d72dc31e78828cf111ccf32d0f))))
(br 160
(k 7 10 0x2eeb481ca888888f139da72ee199675712d2c68678b91aa342788394394ab62c6a8f145c1aa2e4c69ca0879de21e73872b1ac49e2c7ada3323661993c5a145c6757703bc73b165bcf9032c61972728729e2c4839cf11ad0cb634e507299e3ec33cef3359963d75)
(k 7 11 0xb49ce2fa061afab49debb86e8354ef454362c48d68c39cecc9e21ab59c39c1ce69b56352d9afe18d6646ac6e98d6258f5d40d53bc3bd872f43bd110d519e3bcf517f30e73ad23326340bd6e4f10609116fcaf5f45f439cf50cb9ce3be678be8f73bd9d17b18d5f43ec4cce76458f5d57716d2d20d317d2a45a9c215a444cd6340d563cef0559de7a82b4c139d755c517)))
(br 167
(br 184
(k 7 11 0x75a2211765c1a65787598aa39ea15a0ad34cb51a51972b45e98273afa07a9eebd81ee649ea1a62f2609ced2834cad0e73162bcc11cd0cd68463caf32dab17b1975a56b51432c3923e4cd07ca8e75b1e0c4996778b59a63acf50d3152304d69450c1069956c597a0d1b2eb4afa0d52d50d39d7518b0659ee2fa32cd318f1ea66a2e19a090b727385f4e73d4d35ad8d)
(k 7 12 0x684cb2ea5040bc9eabaa8eb7833c558cb3d4326568305d55e433c5e4d30d33541a56d5b93059739c1ce57a2231aa084359503acc16b43dc35a659de3acf5034cab1b9305930dd9561563d4bcbaac39cebea8eb48c78dc834c1f277b7a7a8e75f54503158d3bc3bd1106b4dc8b734d0f0698d6b7abe867855996c69de7a83866082f2f99e76f4e19a6be8372569a6c69ceb4869839ccb19716e3bc2facb9ce69834ce771cf50fb1ce6458f5d56b))
(br 179
(k 7 12 0x356619fe0dd02557d1af5c4d52ecf708b2f611e5d887966679ea1ea1c51aa878d338476843d3334235a21876b1a33230c6a8ccb366eafa19b3dc698f531ebb996056b725cc386cd85686b3d432e6986a976b999e08b8bc99ecf9876e4b98558c309995630ca708b17667b1e65a1e1165ec598c30608f129c3c46099e659feb5863571015e3c4cb3fd691771feb6866c3ad8f33c394d09ab3fd755054b)
(br 165
(k 7 10 0x1ca778e75dc1feba8738b91aa1aa7f9ca0d897a395b90d6b3abc86ec196d3bfa5487697a15272b1278a8231a1ba0ff5e4ef02d57d304e75dc60c222778fb5dc1e2bb9ce1aa5e4b685dcb999e2e26a81e2cdafe1eebb9969e8444c517333c5dccb634ff50569)
(br 115
(k 7 11 0xcb0bf8835f4d30609fe5b40b5966609fe15ed78699debea661fe1aa5d4b69e2a08354c13ec182658b69aa2da788678d51753150d0c130e0ab6bcd306ab3a1962b5b920434c1bdb90d326c32c5acd368d710698de7083fc55982354b15f4b5)
(br 122
(k 6 10 0xf72bd6f085182788789aa02c4cb334ef08f3dc02ac5973cbbbbed69e20789966a8dd3fd750ff0dd0d532c4cc5a9a67b827c6a9a61870b52662cb462c4bb996778588f13ad7d)
(br 185
(k 6 8 0x9e96d33cf13fc34cfb1b90dd0cab5e6786e9665781fe6e8d56b4cb3dc1991e541078afe33c1964e85896d304ff6b4eb)
(k 7 12 0x17a2ee788b505e9e216ad88e216d3bc6b4eb2143dc30ed69d6568df86e89f162d6877aee3de266d6ada608504518171164b523cd53dc2eeb79b717d1aa998c385f4b55dd753bc30e505d91876b4eb06085d57d34c5bc5d4d5334ef0ff07fb5a2683fdad282319d65e823c708e08a3374f714114e1962d6699b90a75dc430519962ac354d3214ef2bd9d05e9de17a34c75b2a1de0ff6b4eb5b511)))))))))))
(br 136
(br 167
(br 117
(br 186
(k 7 11 0xdd16f35662c2b61ce60bc616961dcb0c724d9351c6ac478f1962302c48e71891ce312312f78e724da357c64c2be5b8e74cc346be8b8a1a61b1e0c34346e839d590bca1a179435a51ad2b2beaca0c4b02868739595f55f304594594508c35bd87067a1a38219a275a95f55b0e719206398664b525642f5895c583)
(k 7 10 0x2f2b2834eacb0a16f60cc9acad28bd8b7b2a5f42fac3861d7d5fd7103c97961d6545417d30431e609522fa64b520e53b43050d5e47041ea548c930472b1218f13a5c8d68c38c15f4c90b9192bf821a60acac4ae2c081866ea1a086982c9864d8708687257cc5982a9aca0c72f454ccd0c12f22fe64d8f4358515313a0e754c68d5f0e713363c316c4aa6de84345515f2a5e13046dcc586553357d875f569))
(br 115
(k 7 11 0xc5086876b025d4b531c1591526282bcc51f57d13f2ea2bcdd4545f42f2b2b020892b2bead21baba98217562410d1653b4c71e579175564e50182394c7595810c091569c6048a8e50c72d2b2aa6568608e53740e118ab48c72a42c65d4c722a5a8b4831c9319e19331d3321c5c982be99605d4dd1812b5a731c454c39812d20e8b7a458ed6155307298e8681f42a45798a37515181063bc631299ad25d4c15f4c3)
(k 7 11 0x275691aa16f16330ebead2708ac8d502ea61ad6deade72828eb48e55d45a45a4304cf1cac286186399e0c1172c49592d26aaea5e831d65072acac09da0b935458ccf0b5ad22e47095e09d30cb485d4b53550f0cf067ad25d56b16354cc705ac6d4c35d445c54cab15b2ea61ad26a831cbd33cc15f4ef)))
(br 169
(br 119
(br 114
(k 7 12 0xf29650665590d35e5bf0bcb22c9ada060ada1e57905082856d1e57916d2a45773416b0795e55963418d2ad91594244196df99731e55ada18e6343c8b6952e680f265c2d6449e1332c8ab2c68635915940a1564c75b5e320c6140c75e5bf326b68c49795958b)
(br 180
(k 7 12 0xa92758d38417ab88c134c6345b44906994e2d5930cb0d30699525ab760549ce5ab261822a42d4c95ad7d31445c0c68be69ad6df817a6982acb56ed8d016a5d892e785d8d35ac5f870906ceb5232e1a6c696d64c61c354b5065ca32d5933762e26156b5f58b)
(k 7 15 0x1bd332754cfb760c12d59368cbcafa19923434cbd6341c2bc9f9069152628ce97d0bd6358b5c45f5650be833ecc9b15f4d331431cd55b51505cb0a17219f1d65a992be82e4c131a18235ad4865cc5baac4afab2834c3b5930ed5f4c15b581)))
(br 117
(br 201
(k 7 12 0x31c875bc15918d5e4c739461cbc8e516ac085983859931c30e5386087230e43b6e1921ce63b16b49fe073987305812d22666344ccb6b025a59f11532eb78b68e696d71c2cca7048a66b3b1e4f83fc7387214716a29d7928243821daf0b69ca192608c68ce3b21f8c6192c0821c3f07332ce74cc35e9994735a16a1694cc3f39c51c325336058b021c631ce8a981264bf)
(br 211
(k 6 9 0x5e46184799727d6f0bcacac3a2a30a0c35bd6d6640e55e41cabcb7eb6830db130e2be6a41965fb7ebcacac085c427c5f9c22da6ea2a18b2fce503c8c59722a49f3358d)
(br 196
(k 7 11 0x635d518d6a4ff0999924f83b5651696142858d0c119257cc58c69b730d67181089152c6b520a1634635a906099231665cb79a6bebc6478f1816a64b024546d169302c59460b3ada5945ab0230e5942fa5aabe18f61435ec6ace31e6bd7d4cd690c78c78dae6861cbf6dc27459cbd19299a2a16d2a4448db8b396f4cd59394cb)
(br 206
(br 101
(k 6 11 0xcf8b2b1e1fe0ff5ccc798721c1fe5a8ed2ec3fc576dc61c19127d692dac7831c5e90e17e61861dd30c09a6d193eb7a661872da8a9323320b51e45483b0b513a44861cbb2f56916d6055f)
(k 7 11 0xbf0e11927f86085e51538457cc599a3249f0325152842b23b486b0a0cdae2458a1635d50e52ca4542858d6a463c0a9634b4a6657c6358b27ccd04e8729da6383057d0bcabeb88cbb1669821ce114b1c157c9f33464bc6478334b8b9a18d302e6bc61fe1fe19727dcf15d8b115264a3))
(k 7 11 0x27c5c99abc8b699215f316b498d0b4b2e30ebcaca04f979186598c93056d0305db5e4c696516f166324bc85bd793b56d78c8f0ff11526430eb296d1652da2b87fb6e22a4c8b6b16e78698b2982f19461ca30ab48b489b18e635650e51da2d25e4c15b4cb)))))
(br 115
(br 114
(k 7 9 0xa92b5850c99d16641b122593624142305b13021421fec98f2bcada31a1876c4362dbb1a1222d461cdb88b906c6952c4834ed8875326c0af2b28b683b5850c7a667ac63d935b59905a9962d663822cc302853323ccb63c30cff0b6b3e1962cd770a520cbf63559)
(br 96
(k 7 11 0x5c5852ca56857ccf9631892f2c9867c730cb29461b3299ada0b95f4266cc9791991995e48b0dd96b6657d1c119b69d935b45f45485f4b962431d79595810b51992b41165686b56b3756518f1865e4c9ada0891baea80d26385488f094ad6f4196c78910de9667f8c98cb2d65e48b15f45c618da30a2b4b55f569)
(k 7 12 0x18d2244cc6d32c57cb33845b45ac6bddb5f447d8d3145f45698e15a065d7d23d9f19d19315ac68478cb5f51f044b3a196beabe698458afac61795942e57105cae2cf8b28b9afaaf9a6c096a0509762d58d0698fabe809922cbb09934c1692a48b2b58d0698d20b55a4a916916b2ec5a8fabe822cbb0b5afa64cd35b4c50489762d457c5acbb18e2d56902443eafa1a6b6a665ad5935416d664990cc98f5acbb37515)))
(br 127
(k 7 10 0x13a2cc5d9820c516628c5e4cb2fa4e9c21996346359d0c30afab66584ccc35b41d9352b58da10a86aca21a1895ac1b4c35b45a417e29d6b18664acac09826e8998635330b516c458f623c31a31a3caf2564c7165159354274dd8b9ad66397611e16d23c8b0bf11659c59c8f6ec63461dbf19b30e458635b759d6b30ce5)
(k 6 11 0xb298203cb1aac99a2be0cb5c49f05c58d234bf15f17e19d332152c6ae24f99a2be15f67c6e8c732628c9f0b32f25fad270830265abe19f5ac57c5e4224874cccb2fce5)))))
(br 165
(br 186
(br 115
(k 7 11 0x99314266664b498a5485496a1aa0304494cd5906996a66432e99ad25498a36afa0c30cb4cc759ca0892c4508c505e44d31c314659fe608665333546d0c1022982cc8624c12a45d5b42b25c4bc85c8af952698448b930e6a96a0e096aac9870658f22c5793950d0d69994cc618810d69994cc619820664a150559394dd)
(br 119
(k 5 7 0x678b6a8261c18b2f4b6a8ebc8b684e97731c5645b48b171284ff0bc93a5b59919717f5c4d89875f4c3)
(br 117
(k 7 13 0x599721965385fc5b5413465e4b131c56c19a86af219a199744c493a19a5c8bf98e0c7a26e899b4353327c62c58817f29ccd06098f6b4cb4341595fca7192132659724f85889f09f5e44fc4fcbd17f27d4131d470c905b533324504dd31c3042f4b532cff05cb366242f453af219aa099e0ff59c0868721fd8f2ec19ec7b2eac866d7f0d7ab6d19875c4c3)
(k 6 7 0x14131c274658999812b26198219e1821826a9fe7a8558c319e1aa2ac618bc99e878ac8cf0a12ec564c33fce5))))
(br 182
(br 114
(k 6 9 0x2be5dd9931221a2f66ec304305bb8a46f039d0d695db086aeec68609811a5790c99a71413542b4609fed28769830ed69c39d0d03c95a2f4ff63433437664c732f62be65a660ef31ced66559)
(k 7 12 0x18d18d504618ef1d60999692a41b4549563265e4c73140a15659935461c5dd790bb9866a9de19275a2a06595f21c624cc966998558c75e431cc31791aa186469de0c33ac7683b454b32624e70cc9796fd470ed1331dac497957d8105dc870afb32599ce0cc90aaf9d60a73ac73af22ee61ad260830667844c31d7f27c67a8e30e5a427cc38ed6655f3accd))
(br 198
(k 7 9 0x3fc664e70beac6665790738dd5a5410b90e14542e45499a1fe3ac738d798f31264da35a57106e8e130c11c778bd1c25a81ceccb2e19e18e73b465e51501724199e7599a1ce60c332cb90d1febb87f867b2e5fd7b02bce74342b4678c33fd7939559)
(k 7 13 0x73abe1cebb81126a9ce3ac31c39cd568c665795c43b45dc7586ed9902cda731eccae60598ab69d9965ce70bf98619930ceb0c11862d4e768cbca2a21e0b93b4678c33ac3bc30ceb0d50cc952628548628d56647d39d150b90c39d664839d930eb1ce6a4a90eb324c1605710e717f5c458d5f0ce8c15fc0c56fc665835fd713626185dce11a61ba18e709fe0dfafe4f8c30c13fceb19931665ce74cc39c21e3fce10cf186778e75dd795a57d))))
(br 160
(br 114
(k 7 12 0xad63439a5b55f033d8d2b42daba833cdcad65dd8d43c664199634ad31ce70b6b1a77ac63c85d42debaac6c4866985664a90c68920ad092c6b920cd1259916d3d22ea6344903758d125c901ce6e98563449664a117531a1ba3b4b68778614ab3fd8d1245d43ac30cff09d15a63b1a34922199614614bab7a2f64227856f0cd0a12ad755b42da0d2569b53326385acad19e30cff0d30cd30c5b48316d32e999755bd8d1e559)
(k 7 10 0xd51d66245e4992f454817a778f51d6448790c68d33741026e8bd31a7593a33218eb68ef0eb2f4a95a418d2e4ed0b7ad2332332b4816f14d75664a906ccc3824c813b585664b957c30a3c8142c28f2cc96f05bb665bcc68298634ed115992e5593accd))
(br 163
(br 180
(br 117
(k 7 10 0xbd5d409b3fc274c76748696a18357c27c7faea1fe434b561c2ea7f8254cf4344341623c98e66818331dad5d49d04e8868d21e4c10868f26694e2d57905f97a336234b70708dd66c3743043c99ad693e17e57c32436a665ad27c58afe6386e8d696d324ff05b9bf1996959b5bd33)
(k 7 11 0x2ee177655750b596628c2665ad0d2fc116598a332cc13fcdd0549850d2b3a274638d545cd309d3fce10ff0374c122d6b02bcdd31c548ba86edbf5b4c14cc1aa2b59d0a91aa8696a7386a8c10664d35d40b5b32c983559934d756749d0d535a17cbd1bf5b4ef))
(br 178
(k 6 9 0xb785ed6b5d4192b58ed605a919522a1ba655755641e42ccc105698e15f31c15a639fe3cb62362c381ad2e435a3c98e7599aba876834cd383acd328dad3046d4e560579)
(br 172
(k 7 11 0x34c75abe2bc6ed3317734ebd8d385696d3fd85032cdda661bb39cb7063cbdb7699b7eb68c99772da266bdb0a1853accd664334b687599b1aa26673b2a8a8394ff19733675866d9904f8cb664dd39c8b87785a9ce0d314e7288696acdb2a060886b2e758ef66c434e75e575)
(k 7 12 0x3328a8d2872b020549ca5b88a8e88a9395bf0eb30e66b32b68324dd17939461c0dd69d730dd6cd13086af24fc604bcbc65884c99909f5e4196e78dd5bc21abc9724fc3fd8166ceb0dd0bc96a869ceba80b93ac6ed7b66433accb02b687790d0eb3fc5c816ac3835a4cb0e5acc13fda90ef0e53fc18219a3c9d639d0d5e41ce3345b4e55e5995d55b))))
(br 172
(k 7 10 0x675696143bc758ad9ceba8434e70e56743fc434e756d8d06e9d64541aa488c68afb9219e489121e4e506a84939431a728f222a0e74357578439c75ad25ab2a30a66420c33db719ac69da17a33a1a61a64eb36644ab0e53fc5d4c28116dd9a6cd83958d64421a698568dd3056939d6b)
(k 7 11 0x354ad0634ff2d5871da1fe3b5710d30a30b4b32352e186359164cd32ac2ecff17118d5d44346a8c15a4e75ac2d47682d4708ed13e478b734c5d45acc7072b3a5d9fe0c72b46e8ed0b50264dd5d56b2cc3b43b4b71755acd339c16a16ac2ad20ed6042d5695946242f46e8869693125ab2a069a1a5b9a761d753ad5f)))))))
(br 181
(br 101
(br 167
(br 115
(br 105
(k 7 10 0x2d2be8635a71695f5930485b92e4106be8beb1ab48ba9b93020c2b26dc9816357979c1822b424ca917c0a28ee499c92e42a56979d0b0be868d7d23de704d88f67d9351c5d415241ad22fa5143c45c5bd3c2c6b7205a4ad70d8d2ea64d650d1afa32667d536055b)
(br 177
(k 6 10 0x31a6d4372c6b4e1712d45e4c15f469c2e25a88a982beb7e2d254c6fc76afa15a634608da97d5c42e2beaead18a9b1e8f8788b88f12d42f4c142c18d69cb50b516c71cc79a722ccf)
(k 7 12 0x8b02fa63b66ba8789ca2ea6085f5a30877055b0ba98e18e2fcc151c18eba85d4a099b69ca29ca1da1ea5e57d3049364c2b624cc70a10bd2a456c4195a7883121b47891623e56d93634e50beb025a42fab491623e51c2f2a2ab6c9982a98304498e63ce1e2515f322cc3)))
(br 119
(br 103
(k 5 7 0x8105e94217a519e241831ab199f1fc58ca32ac0c10d5b50c1614bf)
(k 7 11 0x5f8b1867c5fb26419563966186a831d631a6558b1867c6d19b64cd354c930c99062fc64cd304e90604eb022f99334d170b2b0a0fe518c984334c34c2b8728fea9831ae1b4eb195605fac6e58595a710cc35bc5d413231a4986386290e559a6dc854cdb869b86c68c8b26b28644e504c86098a2ac8734d8156c68c0ab5941fc6392684cbf0bead2cdb260c128c2fc5a59b64d530c0ab615617d28adc8d3b0237e6dd6521d9334d47))
(br 135
(k 6 11 0x64d7d58d69063b1a2e28a85c4d3515b90152be96f5a46b54534c5a48aac6b2858db93c416e30d751892f2b280dd5159b684c4b027283c458d691926a85b9ba07e29c578af92634e5585156f16556cb734cf5)
(k 7 10 0x2f25f4b298d1456042e28a8635715142f2a2aca708c999b189604e5063545145604d30bd3045a46082f8a28514a956cb715e699ea054afaa283557d31a0d32bd45334e118d0bead2e0876b0a18d33ca9034d7d5a457c6a8d35d4bd3c50b))))
(br 160
(br 162
(k 6 10 0x6995ece9790bf9ce19331cff5cc072b1a5cada0e563431ecc8c78ef395c53b26757954c1deb68c797f5a463c35a698e55fda90e55e56516d2e26a45d5990ccb7a5b4664ed5e567)
(br 186
(k 7 9 0x1cecfaf2332c2ad20cd3d434cf104cd6d63ce50cf98e312674b519939422c879e273abe0c7b32c881de3c59d69cb7af2b182f4e718517a1aa669de2da19d265fd33233a5dcc786750f2f6d3b0a7882da53b1e0ab63cef1731a75b4e739559)
(br 180
(k 7 10 0x2e41ba7f93a33a5498e38217ace85cb5a788ce8788e75cc3125599d17aac8c48a9866b320a93fa5e9993c59d58d8d0cd19d2c654aca18d0ce9a633a6393a21e669c217a2d4e7017cd32d419d665470d354ccd3bc0ad635870d1b622b46aa8e11f61d5f0ccafe63d593c585)
(k 7 11 0x6e4ce8ed1ea3bc172858639c20b954cef63431e31263d63634b28624b933234e66431cccab20b6b1e478bf1c90ba8faa6c69ce30a594cc854db116d2a656589634ef3942f661c372c38c4b1eb1858c72b722c6c4b62b6863cce8996a4c4861d5318f2f6acb7a1476e4354cd0ad3b457cacb3accb0a0b51322b469d9d6143bc17e569ce7286757f6641a63956d0e5312332ceaf21de31489b0aa9833accafe312b686659d5e563634f1))))
(br 169
(br 119
(br 200
(k 6 10 0xe696d1e230a266b6b321ca5f439437ebc8649da1323246d3056d604b4820c395331e20a91712d48d13a334496745c4b28714bbaf2b690a2658d)
(k 7 12 0xd316f28c5b5b116d67d810e50e564c518ad96f34d8d19f0c9b1ab7863dad17a2ca635bf0f131ac9821c61879152418bf335791a319d64c64d6f0668a358c334c163d855a438ec983047ab0a3aebc81326ec8734da317966d6f193169784304b18dd9a334db15dc266dd8c967d7d1811810bd17e605a906a9ea19278b3ab496517102f9931333c49b0c11aa1aa304c52c56961587))
(br 127
(k 7 13 0x17e5cced1ce17229c28e5394619230c28ccf20c2b2644be9da354bf14739c3549d18908b634635590e71aab4b321ce3025a54561cf1067ca72ceb98cf84182b4f1664bf22c5a45f83b4709761b751ca35cc9d31c2de22c3c45199105dcc96057d2fc6645e5815cc5c4b2b0e768b9861c6d18ab28db8c55a4165152648da2b65bc99514dd1471472b62b6f991608b166a3859ab6c9830e3689922cbb39cc1)
(br 115
(k 7 13 0x4cc5d83c4c69ca3042ec45b9e6785d8e38be1995f4182459a9326674182b49a96055b0acb1a5f46056d6448f04988356c18e60a163521995b57d6ec0bb22c564e5635212fd9f1a330264c6343323958d644312c997d5b59f0bcb260e564d8d05b5813059169c5f4305695dd1f02edd36a41e23044cce511ddf0e98be64cda8608bb595c7058d6571ccf19307256d2cab19816442c6d4860b26b4a3e08b30e2c64cd913944cc764508fe22cc123d8f)
(k 7 11 0xed29c0ac9ca439bb67cbf16344c23e538c712119a24233431cc15f4595870d333eb997e06748d2fc4ccc72a40a71325497e2de63a8a18e1690cec38568a934cb197e669c20b79a6478cf3d41635b4ac8d317d16961458d6d18e2f4d52fc58ccf3c50b))))
(br 163
(br 178
(k 7 13 0x3fc779820909de6987f8ef3043227283bc8b0e119115e72b624283bcd326439c7295a1ca132739825cb720bab22548ba8beb02d897b069afe5f4b9a8ad487f8a29916040d373cb9b6eba97b5e40b99827f9ba18e3342bcd3384182458b539c2de6ccd317d0609061855f4b79a64481857ad7d2de6997a17d4845f57928d933bd69)
(br 180
(br 115
(k 7 9 0x2cc810ad08fb26ba98e2fa2faaf815223afabf8c997d3bcd30ef4cc33e429150a51629080fa4495a788779a607f962398548d2294c122c22c998d30b8aea0a522cc10beafe69bc617d17d2c432639ae260c060933c464c2948b3045f4d368cb5)
(k 7 11 0x4e8a904596628cc102f4538b715e69a16045966608d53fcf50c91aa0c915669a262e61a91ad64d73354ff3c42ee13a8598e33a614152ceafa668cd91305395e1525fa16699c20334c099d28d9b68c6fc10e6690630e2d4d699b28d930354870d524d870d52fd330304b10ab3622d5776e4192d889e90a0b121c55982c082ad770c93559d34cef))
(k 7 10 0x67cb68ff0cfadacc890afac083fcfc98e1fe19330ed697d3bd2133eba80ff6059f64c69838ec99feb98ba8b98e7b26c0b0e0ff5cc34c3bd9968cc9afaa280cd5f599302b88cc80b939cc11e2998be9a6c0ada0d33d434cf11ca3b618231d3317d34ce75d55f)))
(br 162
(br 179
(k 7 11 0x21c4980614ee18732fc1ca67a2617316e23d8f19319534cc097317373cbf0f133d0b0cc86c4de95abcae610d6c437415ebb8e63c8cd6e430218631eb6b725c82b45c8568e6dc9735e4e51b91b930c6a8b999e788355330cf5cc19b7bcbb956699ea87833ce186ab0e5980cf22db93c4c30e11653741bac69790c70f170c39bf65383044333c3b4bb5ccff)
(br 178
(k 7 10 0x3b5ad2fe2fed09810c12421a61a61de60aee1c23bd876b43bc3bd6d2e65cb721821a6418af10f1de5d55b195073a1e3fd8719d0e76b58f5cc6dc3bc1528059d704d695ebfad231e56c17ec9835460b8e1da394a763d730ff2e62e65d8605a11823955b2debfb520fe9821de72b262e6ba872aee5fc5fd7b1751ca21ab486f5df0e529d7363d79)
(br 115
(k 7 11 0x3267f85c97907fafa1332e469a1eccaee11e3d4498dc97334c3026e4698c36ec7a9de3fd870bc9161796e4372d98bcb8669880c931a611626c3049317c3bae68783b4439a630e998374bf5cda905c9ca1725a5c10b92d2d6b26cf8304479660c170cc309934d7f)
(k 7 12 0x30219eb985c9796e4146679e21775f4bc84cd692f2ce85e4bf19eb99c21aa2ac5fcb719e7aa1e0bf3546786056f17d0c7604b997e768668c71a6708b78cf3d50b19b03049937470831dcd1e27684c9872ee318d69a72ee41ae61c23747896608b3c4c33fc2f21c2cc8d499961c5fd696740ff6b4bbb0ec0834d770f51721a669c78992d6861dad2ee30c2f04cd876b5e96e4ef))))
(br 175
(k 6 10 0x39c996a4624e5010a549a6305bb1a31b5645630c49ce312e796305f4a939dc73d418e698274c73842143226996a304e717f2fa18e216d1ac661cf16740e76a4f163d69)
(br 173
(k 7 13 0x30eb686ecce9de8a861ccf97a17d7645f59d2a41e2395d90c1724b90304ed0ff3c43c4ef7640ff352768ef2d59d3240ef3245c8e09321de518c770ccf830ebe9de39d33625810d30dd9de8a8c38cf0e734cf10bf9ce326779cac683c5ad1331e2de8c10ef34c1a62d4459e2cf87f8674f13bd6f0d69de1dedb8634be9b939cf161d69)
(k 6 10 0x1ce05cb22778e73945ed850265b93bc73a2a0ef39415ac28bd1ca788728ce9e2c8b1a02bcd36749d1ba0bd2d4609ce22a0a51566a4e731c7f8326b895e4cd6f3bc15a738ce8ff1ce5e8df839dc363d853c569))))))))
(br 96
(br 167
(br 190
(br 115
(k 6 9 0x624b8b020a96a4bca8a1622642a42c4da97ac4aea1de16231cbf0ab0a91226998a0d323c6f45a889254bd0c71f630c1e2618639ea0933d4b1858af2419a6568558c337569)
(k 7 11 0xc48ee2f4638c495e3b451418ed49895d458c698cd15e18e354bd5a4ef0bd0cd97a7782f4c93123c40991924a97a779a60bd0c32dc5bcaf3ecdd6041a32f46a99e0bc906678ab3bc2b42a4a715b2dc2de65c6d5b90c55956930206397ac4aea87829ccf09d2acef34cf5))
(br 178
(k 7 11 0x6b58134c778c09ce0d35146256f1c30dd21ad88a290d7941a970cc30bd0ed704869a6dd81cabcb62d6b02cd835a879a60d56a4878a98d56b430a6a8b90d51722c464b5a669de11e15e4a85159715366cad0b16b4e7054d897a486834d7f2ead69bab48728ba872b5a668c09da1751cae69ad37591)
(k 7 13 0x4341ba435c535acd81a67a8e766d710e70c09710e70e773db97359b5e41cede834cf519739dad5a470c8a96f3025641721a6789ce0859ea69868cd31861a630dd706988e20c8739cbd0699ea668355b50e70e7315536b486ad2c2817a19f2f4c77346241925e98ed6b6a18f6b5a719f31e8686e8de87387398e515ad0e771cf506eb163c51f31eb48c596f0734f55c4cd0738c72a45bc908e5624dd64575)))
(br 169
(br 115
(br 190
(k 6 7 0x2f5690dcb0e18730c5dbbe77851c3748b19731cb309918a5d9fe1995b46446656d51c0bb3fd6928acb82d5696d59f)
(k 7 13 0x19333230e605710b51932b418f6f5a93265ead2c28674d69320ad9ba6b4996a4dc82c4dc9bab48568ed5e43b5715142f256461c6b435a568dd124a2ad30091630e1bb66cc8b0250870cc8b0217a375696a41265f8c795616947c316459fe598d364d651792c60996e4b8b322c631ecca0122c03951f65c6658f58c63c69e176059118166ca119733e31e34d9b64d6d))
(br 119
(k 7 12 0xb497a31433e63d6920c2ca6042f56920d9b17e678678b184e8ed10cc706d16a2643d4cf28cab0336c29656a43a8cd47c27420ccf19a50833d7d19a5e9860c7b862fc831ca023dd730c8317e6697622a5a469c324b56040b55a57d0cf0ed2ad453d431c326322beb8610a2f25eb62c09450cd31631569594d3)
(k 7 10 0x3d46e823e518539062fc28a45ae67883945e9da8999e2e62f42fced0378875bc2b4cf3d45cc5e8538bf04d97a679da8b9a62e62fc0a12fca33c42e6638be8a2b0e2ce5f5732ec2fc2fcb3186789aa18e187354bb0b397a619ca1462ca1cc594a35cc22c47ca32fc63c238db9331bcc3374ff)))
(br 162
(br 178
(k 7 13 0xfb37472872af20c33756903eca93743943ecdd6a4395797a45ecc983d5cd5d47a4e08164e76b5690435936a4394868cd5d5792c41f66e8769a6059b5a25434ca921c619ce5e4990d682a4ad43cd30619fe02bcb714e2ede92a45bd0d3ecdd1a92f27681422bccd30c242e582ac6d6b4d33bcc90bead20c93bc3b2649da0e75a41fe768699de648dad68bca421690a1324dd4345ec43c790af1ce3bcb9395b9)
(k 7 12 0xff1bab98858ff1de7a86753d09e8e6e98cb8fb0af0ba27a39916de85f5712d4e7072b721ca498878678639da8584c8ccafa6e4374853fd7305a4d531c16e879a612a67833ca31a6779ea0b4b32dc87a5791b91792c5691b9175bd03b42e932cc8675995b41326e9995d4394ccaf2d38588992d4e756c374c386eafa06e95e618cd99ec786790f0679e28583759917165cbc9feb98638b999e09533c2ee558cf43cd33d567))
(br 163
(br 178
(k 7 10 0x1f66e8e516930e7387f8fb08b18770ce76ccb3073ad21ba3945e44c9cebaae60374b3146b9828cdd2fcff1de0211211da2d4b11325582fab49622d45f4992cce764c5fcb78ed22e3ec192c09752422de2de5f4770ab71d693bc2d2488b939cd3)
(br 180
(k 7 10 0x10086a9621e23bcc90458d6b7af48f4962e280b531db539d710dc9e219a3542f4d33bc6b4b889eb6a664e76140e75e4b10bc9ea0c73c57332416a58b8a1ceb8aea13315e7786eb0205a9bd34d0b1fe0d534cef3d47a4112cb87a9852f20ff6e59722c7db7a0951124f45e9620b31b41a6588af87931c7118a2162cdc15c4b539d7d)
(k 7 10 0x2da2f22f25886e932ba81cabc84cb32b6839d79073af258839c6eb524c87a992bab5a0454e7162ccada1a9645755f4302768c09750ceb22cc9ceb8816ae1afa3029e8665870cfb32332ce839cb32fae2b02b685e45c44cb3210d6b4af8ceb22fc98e1de908cd87a90d264264ccb8a5c59f5d55b)))
(br 158
(k 7 12 0x132d49e23128a863cf10f18dd19e3c669a167a8ce9171f619131c6d0c5b226b43c59d030edfb3ae98ceb22da90a05298e2e5890b9063afa3b9c95c4b539d69073a2a07787899eec9920ef18770d7d6a45bc0ef1cec3b86beb12c0818e33d0b3c4604b29de1e21a93825aafa73ad2ad839ce517b61430a66c5bc1deb7b36deb1e5cd150ef055b7e2dce70d30214ab6d45b9ce308b782bc2f4c76d4e71853c4b55a559)
(k 7 12 0x73971063cc8ac61ea39cd342cc18c4885b22b7aea059b12738c4b6a0ff0bf39d8960d6d0668ed33ac296d19d2daba8ce9152ea1c339c6ead2b2ab205e98e18e7a8ff1de18e37469cbd39c3bc2f4e7264624ce90d2d5750f10b30bb5ccff1de0ba8996459f04cb22638ba96a73ada21a2ead38b98738b52ccff5955b))))))
(br 115
(br 92
(k 6 11 0x35a2dd692da17715abe8664815b49134c19117d3d3265f45c54510d2faba90f2d42ca2ea5e8a9afa698bb48429eba8ba85baca568b2843d895d4bd16528a9e8ac9c928a2c62a6c484fd5f2a6e4b622a6515995b4e5)
(br 76
(k 6 10 0xbe91528a1e222aa786ea8aba88a9211932821e2a7aeac48434cea4233653ca0aeaac81b426659a1d2156d0ad5d49084cd531475d427eb6ab28a83855b51599)
(br 172
(k 7 14 0x15a22a10a484f11c424c22a4d98a1a7454789992ca1ca3c59d2b42147292a4085d50d1995b45a4ba94119954d9d24424259999031c934fd9316558c16d395415d4a10b6b7e0f14fd9908a9214fd930ce9912a6c288aa7ab189e82d58567410a4a8b52044342c64fcb5674915a4590b6b7e27ec98c293d58c3d26749e9e2b4831ccd94264c5a54f5d46909e97637a64cb1813670d3d15f6741b4afa1a69ad214f43d752d458ccc97539489)
(br 68
(k 7 11 0x9f9532ca1531ca2a6deada78857d3f047cb364d5345450439478a9eba8368ad1532ec15a5f8b33c454cba9cacc83e842a7a1365e8ad17605590e245631660de5dc4895a08f2ccb193627a22c2be599a60ef54ca7ac68a96a1662b45f41365999d04d966298ab614b53c569)
(k 7 11 0x1623826b4910a78ad33a5f4d31532ec166a3869a9e57a2a08698e34d470cf18e2ed530af53d2117d27a1e91cc2faa38beaa6de813669afaa797a788588b193f24424414f5f49b2c4d3026d152c42faa29225d82cc7d01b57d27a4d9620bd2fa4349b244b50be9a62fa2fa5e96617a14f2f5b92825582cd9d3265f4b53c459)))))
(br 119
(br 178
(k 7 12 0xe561c18ea2af61ca2bc086d393f31c28e5791ec98454b50c8ab272ac618e31672aa65581725595e14516a55a1e06d27a2f56931c54c6799a5188a85e8a2a1e5a82acaf2c617aba98e2d253ca9857a8a668458baab21165c9ca618784d8a2a14f6c5750b90beb6264a8a15e15edd8850bd2c68a8be9851631125e96a05790219236b5a61456cbd3356909909319e30ccd0c9b7251d7d484d3)
(k 7 12 0x264ac8ac93a1462ea1461dd6956ca9850575565bb0b48bbaeaa088a865d335a55358c03347d644d33242ea4cac61832ac1a630a78ad29e8b1a82ac95e2b2030ccd6ed7550430e51a8e1632ad5347c2bc43cc701a4bd192788b18591926395604e97a2bd690bd54c2d25e8af06694e2f55324c28c5399e04ead229eba9e248431c64a8a559a67a85dc7d8ab5d4674c2830655aeab6857a7aac8614ba97a3354f0519861e23942da274f128cab54d8f))
(br 125
(k 7 11 0xa28ac97d28a18b595693345145b8b28a296e69859451d9913f2f51528a639ba0baabe538186baa3e5cc1631b4bab62b297e14729ed88a796a16628e2d8bb5ec142b2a8a5b8332a394f5d45954522428e53d752ca2caa297216e31ccc8284b6a8253d75564e5)
(br 127
(k 7 12 0x2b25788b05649d15e8f81cc9d1472bd732fc2e6ac8505592fce515903849d5a4f51695945642ea4ca3e1cab297e13d306788e504ead27a91f57c1e29f878aea0af14e789322eaac83c49b0e1275695ccc7054c9eab217323ea985bccc975675592fcf11731ea3849083d56951422c564af3c4c728c31e28a57861d532f4f109e92228a44845972729862b654c54d21169192a28b98af16a514e10af9731c22255908b17b59cb9394bb)
(br 103
(k 7 12 0x2a6b9828a579c21453e4e559428a2d2669c22d202bd7d3e4b49a6488a28ba85f54566489054cbd22569334f502ccf513d2bc27a4597d0cd2fa2c97ab48614cd2da4f5593c50b058d1538451ca98b9a8a2ea514892b272a2633a5b4ba863ce51e2ac85fac62d232eb987a8b98bab1e7c8b959c5a5655150f)
(br 105
(br 139
(k 5 8 0xa395302d270abea395e06457557d472a6b982fc91057ad2057b627c969514e10ba9bb2c67c8b939565)
(br 135
(k 6 9 0x5d4f56745a565037466afab48669695d4454c296f2d21cabaacaa7856d730911c2395650ad15e2fa0539f248aca5d8b897d2095a41f231c9119ab2956091594b73d545)
(k 7 11 0x17e48acaa2819ab2857ae6b48b9815e7cb625a565514e10644645594fca295e026487214bf1452bd733c429c2c878cb996e448112324a715eb485a54729eba9e206489e538af3342ce9f94f04e8a75a4c71652d25bca796e0b4b16a795ea29ea1e214128a788ac9ca5785d451c852fc57caf5cc384514e559513)))
(k 6 9 0x28a13a2ca1a491192b485942fa1452bd9d087b7ab993a34ad2708166afa7e5141531a5692f45d457d693d45d4aca3e21e664578af864969515755ccf1)))))))))
(br 186
(br 101
(br 167
(br 115
(br 190
(k 7 10 0xa38d6856b82864810d9b1e51c3055f2c458cd185e8c695aec8c78c6b46e0ae235a2f471d71061b664cc42da30d1ae2b19520a90dae0860b5a3023048f9472f4996a40992d4594c12f431e61ccfbb228464d171631d564d652a5890bd17117a5a82acad97a788d18c72e22b633cbd30559)
(k 7 13 0x2b26342be5957906a85496e2e2c6b661aa3c58f6243824ccd5b265fc1e2d5b1e15b3c58d565a70b2af21716ccd6ad2a295a26616964d470b49121ca5c9aa1522643044cab22b26a8b2890ab25cb4e2be51c28ed796919318a69856da330d593c4bd16531256451c57d332c6da8d5169514dd))
(br 133
(k 5 7 0x2c65598235417961d451895bc2e217ad6ad26257d34c2f40992f48f35468c242ec8f217a4798134cf1)
(br 139
(k 5 7 0xad96f43cef68c2d26a8514933941566a9ee17d43cef64c6b41e4325ad6ac17d59593604d3)
(k 7 12 0xb2b0ed986aa660479aa58866b9e2de6eb2626616e2ca09f514be8c6ec8b28515655a5ad063acac0b2675818127d874cc16f78dab0cd30ed99a617e19a5f4d316539e2de2acb161d933bc4cc3759316333c16961d9319e15968cc33ac2c459458cbd33c266418ab296619dec7831d7d1ba2d26a85b8d51ad1862dda73947881ad69cc7023c5bb76c78d48f1b12c0afa998788c498f5f5a33ad5f))))
(br 165
(br 160
(br 172
(k 6 8 0x6e82d2c29aa1de31cbd2d41decc99a050ada6a8afb663c2049b4e7398e348c7833da739cab3942e6cc8356898e72b5850569ce728878990e721c39cef2f4f1)
(k 7 11 0x6b45dd9d30a18d63c0cf6358f5cd63078899112d6acecc83c41fe758f16f58f2da58c2f439c15ad6bb21d6439e2afaf22c619e39c356b6abe498548308a969c15272b32528375670a95b4ff6241bd5e41ce408ef6358f05cdad63d471c515f6cc66cc9a8eda85dd930d6a8ecd86b46b57351cbcb1ea28738af97771457db319d0779e2c6b1e1ba1bac983bd793354766429c22c3c4c6a1ed18c69675cc2e6738d50c7375933fd69))
(br 175
(br 188
(k 6 11 0x17a6642f430c21c9f63cc0a1a3467f9d621a72886886bb621aac87f90d2f4e70d19ce039c816b4ad19a0628b50997544717f0c50e5eb39d0d7643520992d463bd673861db33467590e1a33a26656d1d93427459d284f1)
(k 7 11 0xf168439dab0e504bab22dae49ce1ced587399b0e0afac48d356c0e539d1f10f6ac2d27385f59d3ad5b30da306686a8625ab15e29cc33950f1a30664c09265898e0478c930cd9b1e4f9d6356081664c2b663120bd6cd8568cc79ce9987584cce70b694275875992e48434e71fe1d66482fa5a93339c1e2d09d64cb5217d39c7f889ace1d63fd6d62587))
(k 7 10 0x1623243426b5931ad5cc996a443428dd10ef1ce265a117b0f1265ad5e45cc3ac77afe17331e3329985fcc79d653b5abcad22fe61c684cdaf2b682d460ae651c1ce61873839da73558563c3dc2b64798f39d7702b66a99e1ab63ce72d40eb39da7073a3e6ad8f30da304347fafecd87387597b66d4707397a394226618e76d439439cbd7441ce5e9fe18639443ce74358f5e559)))
(br 160
(br 177
(k 7 11 0x69c2f873ae21ce528332d5aee35657c1e2675a333273b4eac8754ccb4e17f6641deb78fee4833273b4e5dcab179675a10f71de1e2af85c82f4b969c3759906eb325482e2568bd69cb51e27382fe739e285b660b69ce729590f71ca2b2d39aa0ef334634e56643dc77ade31a31ace85e8cf10f394690c6bb630cab3c58f)
(br 172
(k 7 10 0x1a7063ce5615770f105eb6a66585072af26157b0993ba5b43745a8cd6757f03cb4e19acc85b48505ea2617a7398e78ae6a386e831c789cab686eb660b698e728f11a41d6668728729e2b68dd1fc39c19a639d630a10e354bd3c59d57c2942045a88b9ca5d878478852b92728d21ca346478729763f864c8f0b6973394a52ad6f)
(br 175
(k 7 14 0x5c96f334334298899422eca93ac2a4e70b69ce0b69ced398e2dab79ca0ad1871d16cca38ff2e42f4996b463c392d1b56b682f499152ce9e2bc8bc8b6a8e17968cff0b50dd2742745e9e2daad2063da73942f47f9e2d68548eb0b939478ada05298e549bac484c84c9023941727293a21e3559d05d84b942549ba10f39443cf1089854ae63f9710932c431cb796e30ceb33599)
(k 7 10 0x18f36a16d3957903d5a1334d6b32b38728728d6b4e668bd0b69aa3741d63bdad33435ab686b57f0c75cddf3c41bab9837475b3a0a9375ed64cff0c296d61c3365b81e2d697a1526eb26bfb6a0a93740eb6b57317314e5dd9d335995a547))))
(br 162
(br 178
(k 6 9 0x1ba0eb2b46eb0e15a1526eb2a2e631ab3831ac8b261ce1026e9328b82a4dd655a90899d62e25a99503bd7f64d171950b145d5b5a4152728728784ecb6e1d676473a8ece8176758e51ce54b7a568204e533579)
(k 7 11 0x739665490d117266d68bb9c121a6b43542f2c9a3e35ab9c324081ba5490d6544cc1d699ae6266b6b5a648de96d32a5f4266b996d6b4b1187322b881ce54b52192b48132d393e68d990be9b309968d995dc6a4654325a90eb17d1bad4932c38b98b11a139c3ac73b361ce3245897b2d4336758869ce4caf20ef64d1751d5b0b4869b326e81ca60473664b4aee5c567))
(br 188
(br 178
(k 5 8 0x5ec2b4284728ef2f435a758ef0bd394c769c39c34e7597a7f8668c10c126444ca70a939c1d6e78c73950d)
(k 7 13 0x72873d7305eb0239eb9844c9b0cf73c6966c0f22266b48573c2e65c9360b9b66d698e4f8d68d3181376998d6ae6589d60f121a08b7645097ad999b11310d2fd7339c5b418239d0d078ae6804810429e26485cd992c5ad0e7073a1a3c5df332caad21d639c434d38ceb32c9839e35a4c93e1d935a3c9812c4eb1ca16a16a589fb1af31ce75cc7442e6d6b4e1ce2da4cb3269ab6086bb21cf3ad1366c85877c5e96d3c47f8fd89b17331d0d39d59))
(br 153
(k 7 12 0xc91bb2e631e0dd69d7344c66464b5a4f83249f0b99d90c76b47f0ccb5a4f8f22fa6b5812c4eb05cd7d6a45f4c78be98f356b9b32738729992be35e1ceafb0a1aa18f3746bc6eafa73ae6ac85c59d19d3543542fe5ccc793e75a1a1ad3ac77863d7339d991bb5f569)
(br 195
(k 6 11 0x699130f16455f17322ead85c43acc957dc90738d36cc30acda261a764c17b35a4c9feb9ab6d487a8ef0ff374594594852ee47c5f6010d52fa2fab29922fa588c9ae25a87a8f107f8f244ceb29d69)
(k 7 11 0x518d35a41b88f0cd3d431c1fe20d735ec1ee3e8615a4dd0b48b4962c99de0c7564e506eae618e34ca90ef4547286995f0898898e75cd5f07397aadb522165946a831e4dae6136319ceac864cff0eb1ce868755f15f5692d4063226b9b521b30feb9b3206e952d4aca2fe10b3c472844d9b3ad73564366c886a473d933fc375995cd6929d95))))))))
(br 160
(br 180
(k 5 8 0x30a6645b4274dd0779e25e8b20c295a1ea6d4bd6f41ce568cd1b52f59d1850e72f56d224334b9)
(br 172
(k 7 11 0x1f21123e57319a374224668f90a13956d0cd1ba0d318639dbd0f5b30173614f7335cd18502b59705eb4ec2bc230850839da75cdc91e2de834e48b1e5cc1eec79730b934e7396a1ee6685e9e2b6956073bd6695c107797a1ee7cb9205dc892f47bb920a13bd9933413a2b585027c29264bd3c59d)
(k 7 11 0x34257c1eab1b660cf1a67aa8a31e57d9d15f0ff374991b11e25b4704558f12658904e8a3922104922b29ee6e96d01756d3dcb516305baee6982245949126c539ee09316551c910930b29a6a391215e17e519027799a17a15a73461456922204cd0a2bf234221e61d5f050b1e2ad637256d394f90156b19b1122c497a0c794b30e72b12b68b69d916d0215b1184290931221652e26441d214497e473599334b9)))
(br 167
(br 115
(k 7 13 0x734204dd21a2be58c8f8b1acabe8608ad0b543417a608f15f41a6b2821ad3abe499322be15f434be96a304b962464c5f48bae236a2b6beabe1934cc2fac99a6a38da8ad21a16a1ea60826daf0d9afe28ec988e69afa44886860afa5cad20b297a5f4c29712ac1ba16a3057d3ec32652cb48305af69ce697a3745c4304bd5f4ab4cc1932d42ace543421e5a8c15f4930da94734e734bd064cb96ccd38ad8bfb56afa1a2e216a3c5c521e3057d34d59)
(br 178
(k 6 10 0xd9afed68d98e523d5f43c858568b518e18e136609ba7d8b1823db30a30a36b59351c64c5a56345c1451ccb18fb10d28cb719ec19ee36a1f4588c70f92b21696b45c4c3b2e4fdb51ea668564c130e1476d5692f4ef)
(k 7 9 0x3c5a157c2be699a951c2be7dab210b1f6af9470f75651f1b13825c42be699f22e21a6afb1217d45c34d5f0cb95b32669a8eb49ea1593c425c5f48b9472ac2b25199e7b860d5911e2bed68c33ec36aac83eccd02f4c15657d65c51dad3bd8f)))
(br 165
(br 175
(k 6 10 0x43c2f47286085e9e2394c33fc1ec4782645c96ac383d82fa59bfe4780935f48f34c5985eb0ad3a667385d8bf94e31c176bf9ba1822ec1a71a5590c1264c739cfb)
(k 7 10 0xe7514bd87c96ad481ce99b423246c4f90d69a15cc99b32b687b8ef0304b3156c79ce2e639cfb5a40cbb1e619de11e2ecff0ccb2e1febb847b1e1a630643c11e60b1e558c18b998347c30660b1e59b4e7385d8c79ce0e52ec22647847cef28ccf0cf1a60f65d9ce5a876463d973bc3c439447bb22ecff30da30b99a623e5ccc71fe31e28465cbd0c13747298616a2ec2d41ca29922304136488c11a43049931ce73ed59))
(br 162
(k 7 10 0x3bd8f0f1195375730811f62e4e7027466a661b5ad1175c4f50f904cbbacc8ccaee1327381f2d48375a92658722ea3ab62ee1eab8ace15a3741b16747a99a192244d09ba7c81f46d19a0913e4dd6a4117205c10cd15ad69715a565)
(br 163
(br 180
(k 7 10 0x2163fc7787b8d30f128c435832d416534c63ca33bc19d594ef1ee2fa2e4c19ce5ab0e1ee17a63cef1b50ddb5a1fe3bd975f4f50c116d6d4cc8c9afa73a661933245e83bcbd63c3dd730ef5942ccf545c63c34d650cb93f375730b50ac9222e4c139cfb)
(br 172
(k 7 11 0x1b323ccb9a617d17a664c298e33434c7b8e72d5cd0d795f2dace869a261ca34c77b2e0be9822fabbb2e3361422dd5f5b41993759317d2dd7339d3305b8ccb267382dce55b469d97050b32199284392b6922729f61213bc2e6de97b3c45b434a559127294e10d1c4b688910d26464d3f17f65c156b78909c15f43dd0d60c3c4a32d595)
(k 7 11 0x698f11ce33a1ce6083d42f4e73042f4be9e2d49321a66642d4cc9ce5c8788699ea648678b98f534cf90d481ba6b45f4bd3042f65e9e2d4932c3831d991421de3e4bd1ea8bab60ef0f7265870c13ec3bc4c8778f77e46c47282b5f92d5170cd1ca7d9f216a16a17a609326541ced8823c99304fb6a565)))
(k 6 10 0x30eb2856d8905d9fe2d25ab2a1fe172264e761c37424ce73ed5f01ceb6982c785b5a547c2bee0b3a21a5b428c8987f8b2ef83c55b19d5b4730b6a3ee28cd95f29d9515f31e47c42c7f97f594326598c997f58ce73ed59)))))))
(br 162
(br 178
(k 7 13 0x4842d4b89820ad2044a9216c42440fa66826cd324490b425c45f4579b708b8ef1f6c9b422fa3486e9921ee2bc17734d93686090c1b6e0f751caf0f7265e96c4f91b118210207d9366092a4c828c778d3244f96a422e6985188b9a67b89f8be8645b37044fdad1b5b716f62c53c204c90ef14f39cb92bd69)
(k 7 12 0x789a116a53d5b073b5a305710729721a67c81debea661ce2e47c9f6ccada1f61cea784987b8ef32c1ded69ea998754205c15f40ef3d5336b4f107b8ef4cca787b8ef1ce5c81de40b5a5c4c92bd6905c99d07cb521f2265993d46645c9cead8658659eab383d59929eb896d099b1e0b32eed687899912abe9713d473ad28b831e65c22457a8ecead20d299d51d695b541))
(br 180
(br 178
(k 7 13 0x57c1c2af96a1de2be5a869869abe8b866cd32be7da8e1f69f83043bdc330c76ce78a38af18ab798b15f1470e72bc6286b54757d9b316e1829d0b36e62c2fa6098a19139d5f6ccd30d315e31477869a2e316316314d339d93085885abebe86295f6cc1ce608f763d6353c1de698f707b8b22259d19d33541)
(br 182
(k 6 9 0x18f296185304618fb039cdab0a5599d505590a09ceaf80c5304b70d6a163dccd5cc1413c4ab13315f3ecc163c3bc7b86495e0b539d5f67547)
(br 194
(k 7 13 0x739e20e722ea7ae21fe53d410d69963dc5f41a6beb2e36ad69ea26617d63cb92bc1a40b51c4488b218f2f48104eafa34bd218f4f5413c41ad3d5330e753c2f4b93154714131e33a32ce114f0ff31ed699d3d41871641a6d1a8e52cb50c10c152cfb14753ca09ceaf8868c7afa2be51d9d077a96618fb05f4d339c061b7acbafac7a9e13a28e63d9d50559)
(br 190
(k 7 10 0xea93a7a9b745c15e30d6356417a658e1078996c7845c3093a7a81a6305a330e5a9ceaf860ce70ff30c7d8738c30ff4cc7dabea5819634d5f3d465d8f193055a2eb18869c711711cd339d4f070abe0ef1ee9995e0498ab2bcef0999de09364c999ee65b1e33a33ac3834a239a6a78fb39c3bc34671c3dde334d4f22e0d3254268dd8ce1de34c224f726d333d547)
(k 7 12 0x18f02f4ef4cc39d5f51c2be8b8c318915f5c4266b8b7a28e07fa6645cf557dad0891333bc224e118b15e4ccf76749d0c315f4ccc105c5d539c43428e564af5c5bd0579ee2662bcef059069abe449cece96a0c7a6630c325c557cac8e2866439cbd16466489675413c53d)))))
(br 120
(k 7 10 0xcc8615a9013a658aa99861c61c4d154996655f06755f66430e694c4999674995041822146854b57c57d4703fd4b57c30ebe95f51c9903fc6649957d4b62451ce0992b685b515073865892c289eb3ade8bd87fa96618a38738a74fd950c2b3aa08c297d53d59)
(br 144
(k 6 9 0x17d0a5b6ece85393f654a78296d19952d49982b2deb0aa7ae214e61c0f73e58751c58c39d870c9042c9117a699f2d682c6558d339d0d53d65)
(br 114
(k 6 10 0x6c45c851de10b515f28e6985d9eed89f2b28684a5abe2bea39890d0b6252c266cca8e3564f4a5989187182ccabe5c8a394b15f19b126a39a63dcf95b46549e865434b923056d05b4cea966186754b3ec2ad4166559)
(k 7 12 0x282ac97d1471473bd6d099b3251c33273abe01f6cc9cea5abe03057d0c16fc992becca8eb68af8c10afa8ecc8c95c4352a38dc9a953d6516d0d351c2e6b68afafaa585c4b6a96df8614c4ada199304304b78b551d7d0ef1ce30d3d68c19b51c73a7eca830a2d4c16f54f56515)))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x50040028000500100000000000000000000000000000, 0x11554001a00000000000000000000000000000000) :=
  (br 191
(br 142
(k 7 10 0xc975591051ce7305a901822f8a11341e66c8990991949d0b498e34c3ccd91f5c17941691692747049134c2e4618142e0899274b3364e704c93a75a1a075b7e37a4e8215c107592a648d5455990c71a64882dc61826966e085b9e63fc2642649d3acd9065dc10aa6383ec9f21416e378509867743ecc90710d624c7d8c334c95305cd)
(br 87
(br 187
(k 7 11 0xd59f65bb02302cd86fc878d9b8ac08bcb7acb878dab1816bc1af785b37358d0f8bba0c310e238599961928688681f4c932ddd0d5ae670b9a0e734c798435ab2cc5cde71ab4ddc16646f437ee6b3221a34665b020b54ddf11e72f23aa7c5810699af2d42745aad2244374c17647106eb0213a1bae69c5664e11377059d)
(br 115
(k 6 9 0x5a83698227e332645153544fc4fdbb16669813a5b8c3284142619826e86fd9931a0e44fca597b31c2e44fcb534ddd0cdaf21696ccb5b2e22adf85b8699bb2f21425f4b31bc34dbf51dc113f0b333618634d81454e1)
(k 7 11 0x6980a3325690a3374ff09f98e79859cf31a418368cf309f9e67d87fb823849f66c244c88779c16643cd3d0675673cd3f046cb5192cead21fe3cc31c7d1326e9aa16f2d44a89e8951b428412a7996e8a85bcc19f61660d91c4953cc0c11c5a90c91f4ff3741ba608224c92dc60d675a4c3)))
(br 76
(br 108
(k 6 11 0xb7735991998047358109f89fc02d49811c42cc4f82ccab9ba4e8e507d33a374b39a633a9f8758bbbca322714ca9bb0789f8b9aeedb8cc93f13f2841ce9f86e9a6274b7735c1)
(k 7 13 0x55cbb84ea2a4fc1a68f8698ce98d4fce7069a3e18d4fc699cef09221e17340e7734b39a9214ce8e6bc264455034cd59ce5cdcd33a7086e839c2fb5259c85142675c16642d61bf27dcd66c4547598609d1a68a8798d34fce705cdd967437e65e111ba675c11c183cdb85b86996a05d96e6999609d32c34ce7385cd5dd81))
(br 219
(k 7 11 0x1e62e62cc2ccb70b729679aee0913040c12d4551c24e9ce0ce93a374ff1833cc2e67f8f35dc394c30d90c8b066fc5985d9ba16a8a93a3069f9ce2b8664d506f43547d1da4e9762d41ba18c87304e705a9cd0509cb31c950c7374c130c6d)
(br 230
(k 7 11 0x6988d892df90f0499ce46c39d3f2858102ec91354274384853240e12ece718650b3205a9fe4f84fdc11260952d48739c3525f4174649424a8126639425a9866081ce378bb0cdb026f4b527430c79a3616a274d318d0d360432599034d4732ed198325c60460d732cd7705d86f4bb1bc9d02dc6f274d337416e6c8cd82ccb760ce74fc57)
(k 7 11 0x31c645cf27e0e76a439d9134c1a6c89a924471410d3846e93ae0b0238a6f47089ebba039c6f1da6e93a0eb43430cdd285c16641cec89a9037a73b220a139da91540cbb36dd93727c1862286198e26b82f28cca7a0e76443882144e8c70c379c6053727dc1374c1))))))
(br 181
(k 7 11 0x55c9d8ca8b48dfb36e0b0250da30bbb3616a7056906fc598f34fd8d1991bf336c0aee9bb3a19d66c5a4bbb4a16939c9da861c1087a66ccaee9bb2e13b2ae31a60d9d6946759b59c17767ddd33a0ef4559507fba633a34cccb0233ecaa660d96f46a569051a1e21ee6859dc16941827787face37a6650f6757765c34a9e821e8ab32e681977c5bd3759d60d73)
(br 161
(br 193
(k 6 9 0x30caf1a50af6453b2e619e1d69dace1de36433c77ae65d93f0598c33fc7d833d733ad970cc9ba2bc3746796635e322b493f364644cc82cc65c9f375a5304e7)
(k 7 13 0x1ab31a1d62d2304e75f4bc81ce6e8eb09133c3ad990e730597075b2eb888a8eb5e5570d59ba6346fccdaf2b381dc48b560cdbce18264b9a695970c898235ecc8455cd1ba0ff374c165d7d0b71762cc2549e8e0869d97644dd694644b4999325950cb9d632e66d155e5730c11b239c35ecb8f31ced38618d516918273a760c31963ed9706789f304e766d7b))
(br 141
(k 7 9 0x604bbaae0a126ebbb3a17d2a64fd830cdaaebdb22060a3e35ec0b0614223e31a24bc233a608df8a1605775e43acbb8c1818257b06ce9fe04fc60b3a57b0618634d1f3cd6705dcb523e798be86553d183675673fc3046a85d8bb982db85717d47455caf33d73)
(br 171
(br 187
(k 5 8 0x336c08d299b67479cce833cf396e43d9905f5cd1e72ed996ad73073d9f33ac08e79ab33a1e16cda563579)
(br 138
(k 7 11 0xc8af26389105e45e5f931c616f41e6c88c89952d42f2f0b563221975e5e16f49d0cdb22197336c8afa366bc866d912e65e5f91912e65f491065db337ebc9b213b65ccd8b999b73d812bc474b999b06eb2ebe8382cbafade813a73b821ce2a839d790c9374af644c1)
(br 117
(k 6 8 0xf30c133c4ec1cd65dbd66c9f0f347411e4a86e9a34ec7998616f6bc1825d8d58cf1ab6bd975e4332cb96f1911b2665ab5cd53)
(k 7 13 0x3255315304896a1136acb792a799860c72fc7782546acb531caf39c176a985e5533bc12ae18cdb027985c830cc12845ccbd95e738cc85cca13945cc6185792a3cc739b204ab6e2e8191754509864a851885936db8da47410a7395e60b7a67859d7d17d085b2ec0ae60bb35444c7998617d5cd53069597356b99ced786c9bf336336655731bf0d96557b1991910d209f1b4a13057d6f4dd))))
(k 7 10 0xb30912d25785789d32415e6f56927e5a84e8d593f2d4eb0c904c9ba12e374af27415e6e9221d65a9a627e1835bcbb95e2e6d484c89d0cf2d2374950c193e42cbb9660af27cb559c3746549d16a5b9b205b89f1344896a0bb95e7f89e84f89a6390a0aa1ce2dd330578e66e867832257b4a6389a4a827c649061262dd33274c1))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x10040028000500500000000000000000000000000000, 0x40011554001a00000000000000000000000000000000) :=
  (br 184
(k 7 13 0x19665c8934c63aee4fc1922b4d3069451324c72145dc9f81b4c92144fcb560439c37a4fdb50428ca1ab37ac9996e09a527c26cc701355705099ea1b5e4fc0b26941cedf90f1c57717f4fc9f0b5087274c773427c695432d60d5b824f8f28ad39c19639dc15f41ce56b4ac984f8d7827c9b17730d7b34aa187393f5adcd20c0e731d934cc5fcda8ad5d4c1)
(br 204
(br 96
(k 7 13 0x4f9bb04e9ce08778c1cef1b4a4fb2636a7356b032dc177439dbd1b539ab5a6604d1bae6aea043b826385cdc11737356b0268ad73575114196e58529ce54c065794e6942294c305d49fb9a7e41d15b21e09d28cd37041ce6f55702fd7b2e6f1b2636ab5b4a458274a331c073af6d2b260cbaee5ec65cdaae6c986d5c15fc0e75f5c10abaf6d2b7e2fa17f5f4daa9634c55da568de32ea2ea6f49f8b98356d2ae6ab975034dab7057f5ddcd27c6d)
(k 6 8 0x33c3749d03249f3fc1b4cf46c13e648ad09f8448e1434ad2445ac4b856ab62ee9f85f8b73749d34c0fa434fa9722b42b4850ab97f39c6f436ab64fc264dd274c7))
(br 134
(k 6 8 0x56c9d13f2d419631c9f96a05193a6386587398e5abf230818eec95a29414639cc706d1ba6993a0710e71b4c71a65ab021862e61867398e0830b75d47095a175224b534c91)
(k 7 13 0x9108d89d1ba294bb06e93a6386984f49913d1c4c72d5810a314221c4f4a504e90e69852826865284cf0e710e1862d614ac99ce658274871266984f43fc32a9643ca103d9225183294a679161935ecbb9812f21931946d5913460cabc86049f873b26329a60cb5f45f465181274dd78c2f2d38bb97d2f2a186eafee68da85082105a13768c730bf3024e9baba93e13624410e8f94608727c9d04989a4f4b531cc1))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x40028000500100000000000000000000000000000, 0x10011554001a00000000000000000000000000000000) :=
  (br 184
(br 169
(br 186
(br 200
(k 6 9 0x2d23046a87699e31c4743050d07685f5dc6347693364d1f05bcf372c53cc3b5e0ed3cd936accb0366e6aee76aae193634be8678c13b4e7)
(k 7 11 0x17719b55c3bc654cf16f5f4c99960e761c32665aded485bcc3b821963e5cd1871963e4b4b5230631a61ccb18339daf53c6ac1fe33dab71c2745a47d0b4a3e55cad7041810cb2a51d2fa7f47d033ccb1550d6a435ec38c3b5647cab8c3b02daace0f321c093304d32741da698cf42c21a508869f234e73433d0d64d8114f0569e26a86d43e5cd2d46cc3e5cd53c3b4b5a1a6985f4870899824e82b4b52ccc739d8b))
(br 201
(br 118
(k 6 10 0xb398b199644c3869912294152698568c59526399e13610d32c5c89b20c6b5330bc8a92b486b1609a5dcb78e72ae09b6446444378c06b27c4993619e5c8ba10619ea18678e762daf734c1)
(br 90
(k 7 13 0x6c84ac1a6acc08644e71c256868ccb1a373434c39dab18220c37246cd5b9215723e36b62e686598718278af2069b72548d5b9220532da364418e11f35ee090b34ce762d7d181181254d591b1cf236302e688f98118e364952741ce384d518e34cad6343643fc7399618d1061d6305cd0bf62c9334d0d)
(k 6 11 0x434e72ce372bc8638d303fd1d0ff435b90d799e3fc79b5665827d7d39a474858f355c32c61c9f11f34c15a69b1a434e71812ae32e5e4e75ac8b0cb16765432d0d1c13161c2c8b5a0cb0ff22dab63533)))
(br 181
(k 7 8 0x1de8e90aafa15a4742b58d6d4332be8ccb1abc86a4be9ce0e75f5b90f11b562d810cab2e21adaae6b486487717e31a6785f8ef060a1a67b021795f48e867867af2e6aae0cfb2e6982d4d305cc9334c9d6341a6bc87d0e12757d39cf9)
(br 171
(br 120
(k 3 5 0x2f26345e4608d35f4c3)
(k 7 11 0x6bccbb66c68664e1322be834cd1b1a5a865dc102d57d6345dd995e4182d7b22ae85e4cf0bcb1abb9da1af5f45f44586647d33c8a97757431c1795f4f934cb520c32ebe8bc8392cbaf2beaba10e14a32a664cbafabc9868e85757318d32a5bccbaf21d132ebc9823666accd877b2e10f5cdcb061ae631a654b7867b2ebcb5e758d186357330c664c696f08699ecbaf27c80ed39ed7b32bc8c6876876952ccae60ed665915ddcd))
(br 161
(k 7 12 0xae9921a61836accc99e608698f1032e64aba5f4d362d691991a6bb824cd30b51867f8176879d64f8498649761e2619de1970e6992d7aba182182e68f130c324bb9da67ae60ff1de6085f4f15a41fe5a8ed5dc30c5a8c38fa19eb9867b567599613e33c30c789fe6c876999053c6d5f4769a60c35f42755d1da608c58c3b062facbad214f0cb9a65aafa7c8618ed5dce7)
(k 6 9 0x1365d9dab9833d733ac47cf308f9e64180ff575736c51d1771872ee659811870f95dc30461ca96bd730bbb5647c2fc3b4ae99eb9b4e0ff5dcdc8bba3e30ea785a8f90cf1febb82faae8ed33c3b4ff6bd736c5cd))))))
(br 181
(br 171
(k 7 11 0xd9b9abc96743c59c31ee68af5e4c11990cbafa3b4cf0665cd65c2bc1dabe9620cb16a3ed7d1da73af260b2637a2fa61873830dbd77d1d18d16f17377c60a3adaa2a32e0beb2ef2834caf23a3e85ccd3435c118d0cf0cf18634d4f65c19ecb887b1ab9b9a1cd15e69864833ede9e7326be9a6ef82e45f47d34c326be95e878794b113a434c15e4f9)
(br 199
(k 7 13 0x6c464cc385ab6247464d0d7341b17a4d4a7aca832cbb17334c454c313f2d58d1541b547439ad889fb6ac6ae623ac38c306c573634b5384435a50c68ba34aca82bcd344c15e698cf3e41c5182499331332dc679e68a8364b71332bc42cd3133216658458ed33d9359c1e65b8c3076982678de8698699ce9fb4a27e6f59b1975a54f)
(br 192
(k 7 13 0x3822b57f2fa3465f4705ad4f45cc4f4c3b16039c2cdc1795a951c1662a5a935a9eafe0d1b2ae4815ee796ad88e4b5a35a71426e588c9064b7e1cbcad4a2a31a60cbf8735bf042cd34f4a3b52c5a7eae8236be8579f2e08435b93b2e685790d39abf83e5cd015e859a67cb82c58e08ed018b1463c4957ccd3236b4afa435a953c38a3047707985f5a934cb123a8a8c18705b96359310d18d23a435b53e567)
(br 185
(k 7 13 0x3822b5ad1934f442c73a1a30632e70434acb92a4342dd3d5a465c9ea2a0cfa7a7358d05bb9ac1a7eae80c14359927e27ac983e53d7145e5950e4b3ec68aa0255157a416a7cb9ad88da8dabe218d825c50274d33e5cd66431ac9b927083923c59f30ec6b4ab082fcf90bf21e3fd9302bcf360d3f0c10d344c32c34c6090687832c7d2bc42c5f4868cb1f4619e233e1f2224f321643d8b33d67)
(br 220
(k 6 10 0x19f18d3e463515183336d482b4f3067af269b1618222a5a4d365d4f13d21ab085e4cdace0c14349e86093d5859322a19753d6932c0c9ace9b8739669e8c9969434d9)
(k 7 10 0xcbafe16965c4dc8a8dfa7e5a58b18311379c12a435692cc73da55fd5d1831431a6cb8734c10c77245f48ea2ad4a9e32609fb92c6b4a32622ad4b0eb08326de95e1936a4c11934fc3529f8c6a9e31ab3b361b559c35ab3bb227ed4b0e326326d4b4a36a18e39c2fef596e36af393a1a9574b317f1a953da55a4d9))))))
(br 163
(br 174
(br 171
(k 6 8 0x3220c717dbf1132845e57d0cbaf21af65c68d7b644830d98cc9972c4bb9d61921f42ee3e90667b9a18233c3228a8cf1f43043cd152d4af)
(br 176
(k 5 10 0x44c30e9fa3e06090a1824a8fb16a5986093a738aa0d339ce1)
(k 7 14 0x2bc31c7f8678bc8c5b62579e68f834e58b160fb62cb31a7325810f2879a7ac091f069b52226f38638fb16a5997939c1aa6c865d696053300c7284c3962e0b020d37051f0d30b318e2f269b821a6709ce1b21a62cce74f486b162d21e61a606993a256292ccbc9ce378f38c91695dc34d3f0c71961cef3a2a3e8bb8e71c20f347c2cd810fae08e79c935671d3d21a5a95e0e733261c16673b229f8998d90c9604eb7357f)))
(br 167
(k 7 12 0x3cc2fa69b1e1d615dcd15e31e31ec0839a499a63cccb9b369c182beb62c58734d6b5635a3ad912fa0ad6b4be90d5a57f028daf435611cd0d7b9ae083e5cd067b9a798cfaf60eb735835f47683acb4b820cf39ca92b42265a4cf43575)
(k 7 12 0x63d7f0bfb822e656b5a2fe8686b4be9335fc39d753ec195434c887883bcb9982d197d4f5930c3a1aba86fc8503e9b570479cad6b43462b5c15f41b55dc6095e61d3d0eb1ce86afe5a8322e4b2a182bc87345cd953ac73a1a02b4c164d795f439ab9839cbf106734bab2218e34c2fce6ae6be9f60c728c5f4da9a61a629467b9a195645753b5570e70d493a6c9ad07393d154654e12d561)))
(br 133
(br 171
(k 7 11 0xc98d7b66366b08d9b220af5ccc891215a32c2bc7d83b57534c8b039cd35f48e92a4342fa5a832dcd3b43245b9f6c985e4a90c9255773042a4c890f1821ab1ab6f4d353c6441768fae62e6bbaba1822b4c6860860b5ebe98667853c2bc63dcd5e4d305a89d34cc7b1a3ca0af34c7d034d4f65c21ee4ae6e685a82a4d31f5795f4f9)
(br 176
(k 6 11 0x4f47c9930b91b240b6606192a608d92dc0d96354f17730d8f1952ba648aa09f99922c6649d09d057912648f2699c22ba0cb2e66484186095e5bb8a2f65cc20dcd14f2bc324f16cc15a6198d63da5)
(k 7 11 0x34c13d43ccb4cc0b9b2ac59a621a6596a18b34c6c9f60b9b16699da2d217d1f4cf21e0c962c5a419e73b16d98b49ab1ab7344fcb4b22c79a609d1dae6833ca93227045f5d92b4869820f934c2dc618c988e6645ddb31aa33d1f06a6151f44cc76b6a1a609f3b4c1434cb59d75)))
(br 127
(k 7 10 0x3058f30d7f063b263ec1796add9054b2aba8364eb2d2bf986b380c16bcc3155610638658bf98e4e9621960955fcc72a417e2dd7f1526c82cd0d26604d21a378be2c24582862fb2e6940debfb9a2fe8693a26e0d4952bf96131c953055d)
(br 199
(br 97
(k 7 10 0x578d977c32c59cd90d986ca505293e2ce2cc4795e15e304cb70c1b2b3b0215233c15eb095745455c584ab99e5a4f13bc1a63047c8d5afe1826457553c2a4e697f1c9052b92d3b2e11535ed5af2ab85c8c1584e70659cf2ea5fd670a5196b08285cb15a1a62f24a80580c34c3849579424c698549963647d55ceb)
(k 7 12 0x1960c99a6beaae0eb33d67014a2a4b70b71152bccb3cd674cc0a18de568679b31021430fa678549f24997202546f24cb930424c2fecd8c8860aead98d65b85a4d3182659ce05c8af33c33ccb3c4162ef9910549727c8a199133c47d3f34c2e44f83e9526c847c99b7e60cc13cd4f))
(br 190
(k 7 9 0x15730c304778eb0eb33d8318115e3562e65fdcd0cf18ebcaae0cf3c429e679a68f8d591f1aa2940c133ca530c2bad59791f4cb3cc0c1ad2a5860a86ae8608cb98318371d7f031db365cc1aeaa78d581825c8d37cd970b9b1a1823e5977340fb2e6798c369c07d6ad151f21976accf6cd7955ce7)
(br 217
(br 91
(k 7 11 0x868950fa4cc47cfb5dc1ab31a4eaea5fc6fca1aba22a095154c1584186d78a7b5617f30dbf55ce700ad39d4f0cf29eab9a614f39c39d5731c294332ab8fa6c8d629e0c11556103eaba30ca7aaeeb80b9152998fa6c8bf89331c53ccf59cf3)
(br 82
(k 5 7 0x30cf314f39c1674ccf3099982739960b3916bc822cc31de0af1f45e5670e722cf353ccf)
(k 7 15 0x548ad08a9de2fe758cf60c1822cc19e3046a92a274af05d2e41a65c867a9615e33d6718c47bb20c118735631ace16213a608e2695ad0bfabac09e60c59823563e4b4afe19e31c60aeaa7813a608aa22a70ac207c9a631a79a9e0bc87d6bccf1792e68aaba0c117945423c3e9f2f1986ab9ce2ba14f34c5da2a5a45753f086895574b303e88b1726986c95731c2a42987d16922ccb3cc81)))
(br 91
(br 244
(k 7 10 0x1735744cd4f0a7a3e4cc53c7b78c0faae94f72c6184555766ce715d29e2c2316a7860aae69853ce70e7302ab98e19327453ca536432a64cccaf20e72555d0738aab08608bfb461cec5a9ed386097f0c1286ae8bf99359c2b4bf87584a982e68454c36d55766cf3)
(k 6 10 0x34d1f3ed770b9b9629e3d8bd9860f6bb8abb367386c8b102d39a548305cd1b207d2a4d2b321b231caf2740f22a4d318e568458cb0a9364a50c111f29e58439d5734c55cc7254f3))
(k 5 6 0x619ce0c126624cf332c2ce2c245af208b30c7783048b19b59cf353ccf))))))))))
(br 180
(br 181
(br 220
(br 134
(k 7 10 0x1f222ccf0cb91333c0c91f2879a6c0926053db33325b85499e858619fe6c82d4bf16e19e89830cc13fc8799608b1ba2f26d4ca8deaea3e9521763c4a501e43931c0f22a4cf1666995a32631e65d730d311c2ea3d8a508424cf92d4e7)
(br 86
(k 7 12 0xaf585a50af10a7081cd5b36a30221e6dc43caf385611b414f34ce715e29e3c831c612f242829e7398e34cf1038573197276f38c78678d516c611732762ea738f629e57b5a1e724c9d8588d330e5d4e75f46d7046d4e087f9b51f61223e83e88aceb320e5ab653ce702ea73ab654d9d13b17539d7d7040e756d9d664a9)
(br 110
(k 7 11 0x39c7d6a41827385a8340fa588608b11b42f65f47d0da9a92eaee85d47d5f46d13328f06952e0817673a1e15e2c41622dcaf2a4d33e456c62cadaea10f56c73afa6d462cdaac214a18237a548d915e168998f90a93860d67599)
(k 7 12 0x34cc399639dc12d45e4650f92f219631c32cd3064d0b34aad8d29931cecb869af30a81a6c99ce33230ec9996feb822b6ce8fa16a5f461c61d7d02a4cb1f41a6be8369525aa8ee082686590a2941c12c4f10e73647d05790a0c70e734c7d2c451cb0828cc9057b26b0aee50cb514a3682fc44ba61220d35dcffa8e584b51d96f4596b403e95e398c3b7a384d33e53d))))
(br 190
(k 7 10 0xc3ab6e082ccd2b83068e08ae8cbb8258872c6f3827cbe20cc962e0834ce105e599704b113416218b2c55d15b665a90cb0ccb7a32665962e0be29d834ce10699c29d85a95e15222c648e132d9d15d061cb556c68d4f316e08ae9922ba23661c46ca92bae09c2316085952a7b523ca62c34c61ce756dc13e581)
(br 202
(br 124
(k 5 9 0x1b50c90af0e26a839c5b9a670b3a0a79612f24a99d34d1d10f0af34cdd02a50f3026982d4d339d0d)
(br 112
(k 6 9 0x10f65ccfae62c2c78804878d6b26b998f21418e26669a1ac082b45849d0429a615e4e91d255ad0ff0dd8043fcb70a913a87aba09d32c34ce74359d)
(br 88
(k 5 7 0x1ba18f3742b4f8a3acc84e9610ad6d5ad1b70cb16ae28b7b6216a1c89d97306e9875cdf16a55d)
(k 7 10 0x6a8be64c3ccb71931876a4e71bd2ba6b419635273be23650d5cc6642b5ad0b7b52aea761fd57413aeeb5a0dd6a50d67435ab08b083e8dd6a5f10ad1ba428ae8951a93742dd0d3641b237a834a957432dad0d34359d80421631e65a1a2ba36ad698f15d4ec850af1960fa2741869d86e8448fa5785a13ad6aba0b532d0d674584ce95d0d30d332d0d604c9))))
(br 214
(br 112
(k 7 11 0x27636a7057303f21ec789d8ecae61c95858f05fcee9995858f1d95ce2913434c9f8e09b55cc1ce69a7663c850aeab60454af2d5a32b6f2832657bca16215ef2c12095825c95842b45282b4d89a63a89e8ad13d31cb570419f32702ac2dab02043c9d16a302f19a6418648ad474173274c730e0ad43cd34cc5bc09d9662696a0e7454448b32755d2bd9d)
(br 124
(k 6 8 0x67442ae6302674af1e50b56749e9aa0c1434cf053dc127453c9e90d6c427ade90d18f302a78fa1b533a16226b8269439d0d2d4d3)
(br 88
(k 7 11 0xbf98f70427ad49730cb13a4f58f0bf98f7060d1346a46c4276aeb5213d069b0eaeb52fc87215b38a7841f5fd2013c29eb526d47113d0638fa5689e8ad20430e9eabae090a2fe10f1f467d5d6a4da868de513d6a44f5b5056de56a48e82c8658ff1ce36a7aee8721731874f5a913d6d471031c7d2749e8a795a0cb09d31c7d13d2d44f4717e44f4568722fe6d48e93d16456c67cb98f39e31f92bda34f55d70581)
(br 100
(k 7 10 0x1d3805a92c26d45858f10d07d3ae21a69bba21a3880fa1cddd74c2fe6385d9de5a90a1021872d4bd85a87d1c55d2bc3c230f0883a07d0741f48507d34ddd07d21a38996ce87e4b514f11b5ec3f2784c168c61c418f12e41de5a90d29e69926352584a7868d3d034cb9bf25ab3aae95e0c9879b529e8da3ba33a38aba18234d0d32d81)
(k 6 8 0xe81cd9d0ce93a6c83e94aee8b0b4a16e19d39cc719e0699ce33c852e41f46594a13a12a3082dc9d57413a5b8cf19d2947d36601)))))
(br 226
(br 174
(br 112
(k 6 8 0x276704316215610b99bae0b4a3ca1bae0b0216a16a2a42a4dd254354858089ce4e843c43caf5fc5bd8b83431c1a6409ce42c1ecb51359d)
(k 7 11 0x15e352599b20556a41559d19d0cb3746cb4a4e8c598733a352d89520bb16e0b7834d92742765cc36b5213d21433c7d0c590b06b3a54c02173042c8513a9e96f2bd9d0adb52675811a91a95cc26633eadb52c08da648c38e0839c659bad4ae63ca6eccf8cf80e47d06490a196698da19626bca375a9604b1))
(br 124
(k 6 13 0x1f5a907995e39c8517b1c2c0a3a1a92153d0b50af35434ce10d880de578e7302674955e4d3474184d89ba0c29ec1a0738e653c709a64f40e12ec6993a304384b56744d)
(k 7 11 0x13b17963c56c5e5089c2ce86a4d2a3a4f42b42b4610face85cc32cbd8a96051d27a5883024ea3a13d6941859d2046041845ab3a549c2e081a62c464996384de8b0b1e6e8d48ad1614ec2f26583848b0e18356163d1d0ad8c21f415a4584e8fab0865bc23820fa54a0d0adb7a5ecad8042b4c90bfab60e72742a4ad5e4e167599)))
(k 6 9 0x19d39d0d052a0d67599054b52ae8d48d91996f4435a50a56760118109d90acc90d324214d2854b3a173302e0aba7082e6e0aea3022e6605a9574b1))))))
(br 157
(br 201
(k 6 8 0x30e658c79a518f654d30c913a19934cad6741a6708b7861dc156ccb5f435ac19b33ec34c1a63684f4712c434ce16b45e43844d0d365434dad3e4b5)
(br 191
(k 6 10 0x306a38c1b660d347434d67068d1d51d770eb60dc50d31f2385ad0e15f42c438426857b5a7c96a31e31e11d2544998f38415e7c88eb3264b8a1d61c27d95b5f4c3)
(br 176
(k 7 13 0x33a0d327a6759916a3326185b8274b73843466759919f604c95743e4f08c8b9e05f9d68e8648e15759960c0f916aceaf20af3e4c363dc50304cea3a374f918318330d996e460cce98f18f6940b5714b730663ce16b423a758204d93c25784742749f16a7c9ad0d9a012746cc1c96223a62cc9574d30bb9830c97f55d66595)
(k 7 10 0xdd3ecd31960ad59ce0840b5a186ccb720c316a699f20c366413abb813a57aee66c2d09d6555d3241875e57d04193e2de0c96fcb79f65787d832d7d5e4ff59c0bb324d297960c1c2c1b5a0af3fcd987f9623862ecc916f6a5951832de3065bc6d1871955bcaf18362d7d57543))))
(br 169
(br 186
(k 7 11 0x322ce90d16a21a21a5a88688698731e324a3286619260c753c19e3a8a50698c753c8106998629e67872dc83e8ad056b826d5ad1c15f46e9628f8a78ce853dad33a568a79ba1861a6f1a1adc8568d4afa374b110d1ba7c9ce0a967414a549ba19e868a79332041c13fa3ea3a15b1f4d4afa1866e96210d15443471324cb)
(br 201
(k 7 11 0x86863863d1d2fa3ccd347c1c2be90d39c332674caa3a14637213af2b82be8305b932a869960ceaf26585e4cb30435ac8847d7732d990d91ce0e72fc474ef32d874cc0dcb82bc9963526e862cdd0bf435950c7b0e322266e0b02d681ce568c20c58f134ce71f4382658e08e09e273af2bea9e07d7046484a9c22b43e42a4ad6741f2ce8bc98b1821a632d1b0db8b132d877057d069b7209732cc9434b5)
(k 7 12 0x1164cc3742a4ad6e439cf90b50c347c574cb32416a3cd1f05a9fe659bb0cb16a53c6655d71457432cc30cf2e618f73cc399657434c2a4cb1b2619d63cd1d08f9e61961161965daba1b27e4c31ad19d574fc96a7f9068d8304db986332304cf062d5d32433ec5afa6983fc12ad4992ae86b46555d3251f034d0f574935cc2fab797701f4f15f5b910d1ba116aeae6658d91c51796cc30cff061dc165c1e2cb9875e57d39d43)))
(br 163
(br 90
(br 220
(k 6 9 0x1a646cc3b82c98699751f42fac9858577187165ad11b2a53d0bb8e75f4705ad0bb9a65495a1ce1ce6382bcb70b7084cb0cb3250d)
(k 7 14 0x3462b486b265d464cce83a181574868c099d075dd015e61cd4b26c08da33aae90d1c40c9674fc9c1274f915d0c70c764c1335fc0af34d8164de5134ae8c9a7ae08ae8bf82cb269e8e2588384f901a6c981ce2cbca26b8258b5a33a5683068f84cd9b2c2c0962aeb8a0dbb3aae85855d2c4574e16541a6588e1036b82384182579f238306832c32ca970407d704af3e5f163c1a6574708ad7051f0f38f1b460f92bd87705810e10e707d2bcf96757d))
(br 125
(k 6 10 0x294bf16e609921ad5fcd30bf18e1ad325a91f20ef17f2fcd324d7304f8b70b738427c5b992698474b717511d20434c419924f98e8f85fc2664e93f67416ebab72639ce2c21332fc5f0ea6e4d9)
(br 153
(br 191
(k 6 10 0xde5f8649fe3bc1dec78cea1906059134c659623e47d0b71f21d6708c2e285eda936a14a3e59d0d514a3e4604c97742b47c80fa4eb022b4b1705ad)
(k 7 10 0x2b42dd910b998e2f21922dc6130432c354dc9b21ad1143246130439cb998e578ce9ad19d5e433ae28435d76543aeeeb5ab9b321b232cca853dc532a6e90d06caf26459d04999618f7054f181196705916b58764c1de2fccb0528b132c35ab9992608c385bb1e16e17e65ae66986e4e7032d936bd7331d75))
(br 167
(k 7 11 0x2bc30eca98f5841ce34d8f5fc1a673aea0c739c7586e9961ce236d999b3461d6c99263361ded1877b26518654c795e6bc1f2578b761c5fcbd8beb26739e6308638eb0971ce6586c99b0c76ccd1875b264986c8638cb2c45d5b928c6c46b56105f4b138e739811e763d7f1951ba0e715ee0afa1912bdad64c31ed98e09ad64d7534c7d)
(k 7 10 0x60cc39c739c60d1f0ca99216e70b020bc9623526c4c96051b0638d339c39c1949d11f1ce4a90d4743cc5e4599ce57afe1c20af3542bc4e992d683249d15e30e3cdb76559d0d50ce93a5b8ce95216e33a54c023020af6541cac223a2fa57afe5882dcd33247d)))))
(br 190
(k 6 10 0x33a59c18e7388face7d88f85499639c56c37e352c1b62bfa960a91f62de7995e47c654bc996b39860951cebfaba23e32e2fed497963c1c2bf81a63e8ad7059339d4f)
(k 7 11 0x39c5fcff05b85b95e79ace23e17e47c1062ecb70c73fcaf59c1fe73a967d81ce3fd0d5fc5bd615741c564d6717f1e639c18e79ace9987f87f87fb7218e3cc1f420470b6273b8aa5831d1f59cfb0b393e2ce578d9073ab6ba8609ad0490e73e4b3b8abf8648655dd0e43323e5c50b16545503cb8a70ac26181263fcb10739267087557310d12ac0992b0873873b7e59d7f57583))))))
(br 188
(br 181
(br 190
(br 224
(k 6 9 0xf0996167664666013d22ce1fe2fc7cccc9dead95a735730ccab69d83bd990cb2942c44e85895a60832c7d0ad3041c2568d38729963eaee67872832bca0e5195cd0348a934c7d3e557)
(k 7 10 0x67ccea2a56d570bbaae13a304ad9156759919d2ee0cf2947d3ba7281ca3e87093aab9f21e118223654bd236e2ae69c42ccb5dc55ca9b267286dccbb922b6dd85dd3b0dbaeeab94209d834384ad6759980434c8d854c2c4c11bd19667aee2a6c99ca0b130419e5099d1322c4a9193036952679153859903fabb92aab91d02a4e533c39c2a55734c7d3e5b1))
(br 220
(br 118
(k 6 8 0x39c58982c99770ad56c304305770c110215a54ab6e080cb66c85982c9869869acebb8738bab021a61a63195217518cc156d0d)
(br 134
(k 7 12 0x43c2c471432cc130d670e753c21e548c11ce0cf2142d4548c16f416a499130b506790f54ca795273bce699f20d90d971422cc133c1b2304cf44c34cba9c539c5d45d4c13fc06596aca8f95d4728d31830cb66cc143d5b0729fe0cf42c1a6a79ce1ca7fb8a0f604996a699f214667a1e19616e698ff10b1fe4587fa6660b2619e43c7f8878ff30439c0cf39cad23c33c1e2239ce4d9a646d77)
(k 6 10 0x699e21e2368608c70e743c59db10e7102f48d89d922a37a084c10c110f18308bd2ce867857b7a5d433c39cb334d8d2a42aead8679520cf18254b3a0c32a5bd394ad)))
(br 202
(br 210
(k 6 10 0x1610ad1bd435671992c21feb3a7606dc63bba648e10e15dd0d10d3e581086aee45442c87886aee6782d50d3e557)
(k 7 13 0xf91c26182ed9921a3e4c911531c1ce8680e4548fa30cad1da6782fd0b1ce11d37a6a5672cc394394b51e231e67cb35dc69c37a7f8bb9de2fd9f02fd9f3fc7794a19f3fcb356c37a30cad1930d909a30d774342a4ed33c6344c88ec020678992a4ad6651502a4d31920e136a0932bc9534d8d27419f604634a934d1d0cf434f95cc36a0cf64dc159c67d5b0f922a0cf3e55311d0f919f7650d56d810c9ace16f34c5bc3e50f5d55b6759b))
(br 226
(br 185
(k 7 12 0x79c3bd1511b30210f2ec399a7196ccaee1f607fd9976d7719764cff0ff0e7b32c79151dc1da67a2615e2fc679f2b38332efb6e18d6dc69c675b7666010878ff26e868ad7055b10f17e33c23acc8679f28a831aefb6ead834a384ad6641a6cca3a18f6650d5dd61)
(br 210
(k 6 10 0x664b087face2b66644a8708c90d3192bba1a0e7434f96042fe868609f268c8341a6384e712a568bfa1acc842cad3323265dd0d10d31a7cace1774342d46641893a1f4f95859d)
(k 7 10 0x3c2ccab61e6b38454b3b323268698d6040cf6f433d9353c10d6c4d499eb3b1e3323e41c2ccaee3326dc64dd70799f2e1ace1ca3324ec3fcd91cee18665ff2def0ab6ce88a87690d64c2fc608cf22a1ce7caa63321a68e8dbb1a2165d40e731cbb91edda1aad867915067bbec9833d9353c1e6c98c9aeeb3b1e18176477d9318d3c2b3859cd31813955b6759b)))
(k 6 9 0xb99661b22ce2ceb98ceb4a59aee1a543466dc156c2e6398a508d94a1736f5df0e6ad8578ef0af11439c3bd730fb1cecd92a1a633a4c8ce9b519d08a4c8e1804a945434a5d85f873b36694d33e5e9)))))
(br 169
(br 201
(br 186
(k 7 10 0x43c3b4ef34c3b4cf0ed31c1da678c70cf63ca10dc93e25c24cc11d91916046098e10d3fca78ed33d1f0c118e0fa63c6348692651c769a67387682a58d054b826651d0c13b43a26e46d3e608f1ced7bb28692621a32a6e5c104fa1a3b5d11e46348e8ed31ccb)
(br 179
(k 7 10 0xd90459fe638cdb2a18e22db50cf0b51166988599619676c34d0b6d423ecdb2a868f19b70c71a663cc084090d32dc50abb5eca9da031c99474999d60d32b48ea160a92b43ad0d3c59d0ca9d609f32c679d729413222cd319633d8f1ab1ca7f8638d33b58d)
(br 183
(k 7 10 0x4349f19e18e8f865a9e07c992758f30699ab6450b08a8c147c19269a7622a21a609970291e23e32433ce502fcff1e6cdb9e2763643ccd7996c3b8617e1873ac6c886982394cb08b33ca51c51c51873fdb90e510b75475472b221e2384754a974461dc15f597)
(br 171
(k 7 10 0x1d66593a0bf3ac6c8c766472843c5f9d617e7c9a62fa21a21a6085f9f221a1f2bebe66981ce65a1a0d30d32a5c10d33e57d6ac294e52d417ebe8434cf6bc19133cd342c33cf3060b1e73916152304734ca97d6ac0ad33cd305499e638c1664ed)
(k 7 12 0x3024abd2302e08f9093302182364c08e09811e433cad6e50d0c3b32302ee90d3b46accd834d9b0f99a6d7a1a15236ecd9daca821eca9b90cc94642e010edb72c885a8cc9324cdd16bc60c19308b72c3b3a1ab1ce1d13f223634db347d9169c78cd599d0eca1a1ce56b72d7b1a14f33c21633daf34c34c34d874ec394609990c3bb2f28c886e5c37047d1af674cb066460bc619678b5e61c61db739d7d)))))
(br 186
(br 173
(k 7 10 0x704768fa078b721b46e4a9634ad19130211f644c6ba2051bb236643b360ad1c52d59b8343fcd9b1adc833d1f1ce19b59ccb6550d039ed79bb66c51da70d3ae635ecdb66e886dcd3b3636ec88d98c96bd95042982182728f96e59d)
(k 7 11 0xce82059d2b42841967f8cf59d1d03fd6732d0d073a1a23a1a639c67a1af39f20c918eb98324c711d30d5718d0d196f3fd0d18f0bf26461a3a65821aab824d0d39cd311d324f90f915a061976588c90659fe60db90cb1a6e8a1a21a324332e6865a1ae89da6086cc7f8c943414a64465a3a0ad24c7fa1a6186cc2b58f6354f02a50d744ed33daf))
(br 161
(k 7 10 0x19755c4eafa1868e8e28d1afaae80cf55c65ce770433d731577657d3e433c19e529e60a55ccef0498b9992e2aba0c39ded984a86795ac7b1a0cb1a6778a78a50cb1f4cf0ae8657341a6c6999255d9066dcd18d3ac7993e2ae47c528cc8fa67c06bea2a0cbb1e3cc9f1fe1962d459cc3634204549da30e0dd9de5d8e70304ef2ec73b2268db111f1fe30d995f577)
(br 171
(br 187
(k 7 12 0x5f9325cc26456832c5a8ad63d8d07599619634cb5434322db8ccb1a0a9665cd3b5d10ed076b6e635bb1471dab9876b22ca8c68548971f26991b0c739413b32c69a1a5a8c36e433a744e0b56366cc8d59b133a65430599065b564783bccb19e52bde0e52b46cc8f33a1ca1caceb6e35ec686ddb3665d90cf1990cb6aceb0385ab27c678c33bc33d0b2ec3e4dd9f304abc2db8c798d34c1af2ecdbb66cc85a8e11af32dab39d7d)
(br 138
(k 6 11 0x32a17d152f49c117d574654dc86585499e38218b2d5b1152d7afa458ca8f3afa4eb56067b5e19eb99d619e79a3609d5f4c1)
(k 7 11 0x52cef65c21edc8dbafac5830cbe9de2fa87ae615d324be84e82c48734d0f0634d596a49823c34c931f4c33bc0c92ec5290e30cbf0c7b9a1e2ce83242fcb5435b918b056b82c88ae96a18f18f135cd33a65afa6081f57d15d0a91c232d7d22c23ac783c5915f4c30c8afa152ca9da67b5e067a3ab98c59975f43242fa878ef34c618cb8c333de7033d8b31edc99523a36e1528eb3a086b2ac7834c7321ed9b1a1a63840d31f5b12d57d6bcf9)))
(br 141
(k 7 11 0x1da2ba7345700cb2eced6bd731b41cd61c5dd8f27c085136cbae63363366585f5af5cd5d33c56c56ccb1b2302295732fceb067a3e364f30b3ae6063ae60cb1b4c13b42fab9b46d785f4cb2ce18e18e5a8c3b2217633ccb0638cf2841f4cb6c4ceae6bb8c68604c71a332cfc9061ab30ebe865aba3cac69321963651d17d31add84f84ebf24759d56cff)
(k 6 11 0x67867b7e0eb1f2b987caceec86786790e18e2d4ef0cf59c0d9294294e9991754950be94a754a91f2b795d6bc14a2a5d51f20c36647cae61f2196ccace57577))))))
(br 163
(br 174
(k 6 9 0x13b19769cc18306c09d6c399b0c09d66446f5af336f4865c2859d5dc27660d5b1a31a36757761c2768e88eb0633abbb5e0eb3cac099d0c12ee6751b66dc511f069aee8d8d89bd3860d3b82c59e61d656d1355d7d)
(br 176
(k 7 10 0x73b5e0519736555b0c7073b5eca8e61961d6f786599339d7726463c7f8659ce5a831d0d1f232acc94f05dcd3664fb0eb19934d870659d61f2698699f6b9a3a0ad6bc2e64e8ad5dc1962fc728d92947c9321f22b439d0d2d59d)
(br 173
(br 118
(k 5 8 0xa327c6d21a6598217332c5198e0fe97d1b4990ad5d4d3)
(k 7 12 0x7cb728e873a1a0e09cec9afa1b33466997f2363faba8568a912aca864ccb0c8b26638738c90dcb3665aea1920e717c5b98e3b2294cb6550d0cb1ca0e72dc5f9b208509d27ceb175144c7056b3269b3a039ca91e269b261523c5870cb1ca073b825686d31c39cd36657d26427c858699ce0e13e41a6548e52b59d07398e10b1cec98b732d0d1930f18f164da30609c11bd6459319355db75f4b5))
(k 7 14 0x364c083cc08f34ce71e64baee0728a95f4d33e434c6396f06ccd35fc9f0c99a609d67581173294bf3ac6541d5664c899537232a6e59d5dcad0c59a334cb9a3a07c9c162cd302fcd33e4758c5982b9afa7d8728f90c10c1674ad0c105889f31ceb0cb39d0d0798d35dc394c10e51f2db8c980fa589d6c88b99935dc60b82be96a073952698a5039ca934ccf06d2ea0e716254b725f4c13b557))))
(br 157
(br 176
(k 7 11 0x3323ece885b8a575c6642e621ad2b325d981069cd1b32fa8869825b83ad0d1bb2ce34accb3a52b8a1de2945b8619c20bb3bc2bad78ccae6759922ba6cb060d79d6cc8f90d4ba22ee43c6adaf6e4356d7b8a8685cd77060b72c98f08609ca665af6758f0ad0274c93e51d0528c99262b5730a50ff0b73ac9315ad786c8568b534da543595)
(br 179
(k 7 11 0xaf05756f5cc859960ad3c62647893e0b527c7c95e6981734758f1f61bd5bcf327c5bcbb8fb2bc7fa860af3cc2c42bcf35f43ac2bcf3655570c18c347478850cb13fc2fa265e319d2fa5791d3ec4741a64f9e223a2b4af3cd7f)
(br 174
(k 5 7 0x22a09d325770cdb8a16f3cd7d16f23a32ec19d6a181e68a82c5973ac39a254b1095324c15f557)
(br 173
(k 7 11 0xd30ef67cbe8d1aee3c635e78ced23a0b7475a50f1132ce8758d91913a2ccb061993ac6c84348b1ca664cb0f10475b96cdc133269b2a0759920c16bc645a732de323a07d1a6e09e2beb2617d2641a6be8c33c42fa3b59317d1dad9b82039d8378c996657f)
(br 190
(k 6 9 0x1968a869865dab30c3cc61836962e8832e69b82162cca3a3266ad773ac1e224dd53320b12a426c704704f1b32588da6982bd9915265870cc3394c1)
(k 7 11 0x346e8868c434434c9645d10bf1932bc1a362daf2dc64b72eb862cc13b430c6743e4c33bad7823a5b9d62ee26c216478bb75c39a58b76d788a85690d3ad917443e40d32a5bd0e5674ad0d31d6868ed6e58f07db461b2c991502a51d21a699f234a19343456845a3a2f83e478b3a1a686834cb74747d3ad95))))))
(br 190
(k 7 13 0x10b152f48bb8bb1d67c8d8850dbd3a22a5e90af13a1a6549f2c780ad0da18b924e8f10ad37215a1f4a12a5c1063b262ee18e549f60f92a4c309d13412a3e452952ceb32ab842c54bd23e4d181b430b9215a204f105694254b82ad8454951f2382788cea013825482b60d0a96759959c4541ce70834ce11e45492a02edb355cd316618e34d5b1573ac39d152755d)
(br 193
(k 7 11 0x18e9bb321d67c8dc8ceba20d9322678e74347c839c33d9343433c739f2db8868f968d5b19d13e326675bd0c3b3b0881866c9d6868679f20eb3246788f98e085b3a434993659959c0d95cc93181324364ff1430817ac22a8f9816fc605677155d)
(k 7 13 0x3e4b734c7987cae6085baeccb4a216324c7b2a1e6382d9879b1edc8fb1c532a43434cf90648649c2cc9f6b087f87387cb460d35fc8db824cab60c73cc42c326eb85cceb1664f9fe19679932046d992ecc918e7dace1ce1b2254584eb93a5b86789d3242544e9fe2e61676646658158465c6c8e723e6057f7155d)))))))
(br 176
(br 181
(br 210
(br 214
(k 6 10 0x27a18b34cc7bc218b31a7393b068d3d63d7713d31e3a66357364c64cbfab6e481a69f8814ecad8795810c15bd0d13f13f164a18604a195e3c4dd8b7b16bba7adc8dd870de55fd99)
(k 7 11 0xc5b622de316b98634c59baceb922b6d48ad9773528684e97b21a27a635b120d31a4f416a69a1afc84f5cd21ad49f20e167417f3749daba37686821adf9c95dcc3b3aadb3222a11456cda84c856d772059d3747c87f8529ce0eeb46c098756c2ee65ade86b7221a3e41f2fc87cb52c68bb80af34dcb4ecf92bab7861db91813e43c2d4aba1fe5fd9956d95))
(br 195
(br 220
(k 6 7 0xe50a50a56d42959d19d3e53d070b9a39a15e36bba1c27c81f6528aa729ba1b210f5dccb0d31956cc3e5cd39d0d)
(br 202
(k 7 12 0x7d48e9150c09b37342de8eb62362604e13e5cb11d36e36eceab6078c22da83750f6c5931cd18b0d32146cbba3161a6429c23966d464d8363c7343e2e69c239a6d5dd605990f90ce8e633a87b2633aadb5231e6044345285bcd31aa7cb2627a3622dd471b15bd7719d56df9)
(k 7 10 0x18f06e91563d8d1bf352c08855cb2b60dd34c60b26ce830486b3a33afc8adb520c164cbb8c08384c69cec7a2accbba1cb19f4fd8f09fb4e30656d9f6045cc1f28eb9656d9d0aeb4e34ec68c0977077b6eadb3afc89f88eab61ce56d9d6a4192608d30859326c831a699ce1326cb1e0c93046c8e697236a216a38fc9dd56cd36042e646cbb0c930417e4c9b22e672dd71f939636abb95b34d9d665c5)))
(br 185
(br 112
(k 7 10 0x64dc71937e421e73cd3236d8b2a13f7148a49111539646c9fb6213f5744fdad7258d10b2fe10b0e74546b4c72bc3ec2bc5fa1669b9e38a6b53f236c0845873a2a2b62644591b07c8c791673a2a5d845867822c852fd0b0618995fce70bf3ecd315b2ce2dc13a739161ce4c8c331d99)
(br 42
(k 7 11 0x60cc6b3215b67433e69b1af4864ca50f93748683e58321acc8728265994359d6e4574306cf88e8c1aba3959d6042148e83bc67b4e8a8e9b961baa3869c951ba6755b6643026c5e93923a613265b32c6b8a21a18d34e6cdcd18171439472cf90b11f28a9936c5e90e7b1a64da90e5181435b9070d8f72c435472b619f11274c659ba4358d66595)
(br 238
(br 28
(k 5 9 0x22a3051d016a36b723266a51d604c6b5a0bfab660d8118f2364fd8d4342b6ca82cd0d6355d)
(br 0
(k 7 12 0x1930c15742950d11b0dd34c9510b0c6a7e64dad14437413ac098d04ab26f49a96b46a50d0bf23634c6353f57437434c354c72143741ba4289d3559d0b73266cb324c828ed6b3a35ac09c9193302d48638c11830dd23a3684eb5a42b3264816a36b020a566429581435b9)
(k 6 10 0x18111d63433aad82d53d4fc0c9604605b94f59331ad68d899d0878ff3258109f932c6a1a1b1654c6aba19223a374fb0d9264c18bf87784e98e305b70d318e21e4e932ad856c9963599)))
(k 7 9 0x734c68bb90d17721a0f94f593675b9023ad3b06cc8ceb0223a19e7cb1ae2843de71a74dc352c6b1eca834d8d063d9d07cb1ed8b1a1676758171410b64db50354892b59d19d435b915d03e58d63cd30cf46c31a568c6a1a574e565439))))
(br 155
(br 112
(k 4 7 0x1a33265793f236c082ccbb0e731d99)
(br 42
(k 6 10 0x64cc966473431d8d199675e911d068de963d8d0605e717b12a395e17a59d0c08e68bae987393b1b2d397b665c519d0ccb9a674dd6e43e44f4d49b913ae7857a360dd2bce518d66595)
(k 7 12 0x18131c675b908e82953d0e72748e9661ca56b3a0e731c6cb1ae282d4c70e5355950c098e07cb1ec682d55d1f20af2b4e5675c519d6e419d29e678c71aa57b2a1c856d1d1ba0dd2bd8d15b15e19e8d82759d31a9fb5a31a302caaba0739bac18c198156c364ceb1a04a9b24c860caf32401665dd)))
(k 4 7 0xcc99d0bb9a632cad873b068687281dce7664dd)))))
(br 157
(br 97
(k 7 12 0x332728ad90b68dc51911b1372cc8c8827a4cafeccb8a5b8665b919115d372c082b4c1665c53245fc332d2842d771ceeb859936528bf872b5e1ab04cb52d7ade758b797f56c6e426c990e575d772dc1126982bcd32d478992ca81ca7d9d729439c7596e0ae98277815a3b8b713e609d664b0617334c1ba6086e8f934cf31771f277837860cad3bc5cc9f3ac1f26983e4d33cc778c186993e3bceb654356798eb0bb8f94f4ef68d8f)
(br 125
(k 7 10 0xb797f07cb32b98304365815cdad0e505fc9f34cd79d603025793a649a67c86d43956f5ccbfb26ca85f860b8a0c118134dc52dc34c664c13240b7304699e668c665911a30eb1a6ccae6a3aee0ae95e374c10c99662fcd90b706c96628cbf3ad83)
(k 7 12 0x3843cc60ceb6745683045906ab3a72a7a0bb1967f84c8cb3ad0d069864bba7c9ad15a4f40993ac739b20738f252996126324598e71d669a1aca8c89810a3b326b409937464b920dd7259d1f96042b61b756cc95cc2641a642992d2b32e2aee0859ad665a70c95dcc88e29ad3221926b59d6bd8318b3025cc2c473b5e0e52c460c9317372ceb016e4c9ca66573306ad8a38a38c9665776555d)))
(br 163
(br 90
(k 7 12 0x21a6542ee86ba22889e865a1a57499015ec3ba26990d3e434661cf91a332a6bdad0b73266bd3d0c932aae860d870c96550d06ab2a6e46b4ae90d2642ea10d2dcd4ae6d699233a434f9005dd1b90da57486839d0d02cd81575c50ceaba435957e4390dc99d4f43ac7c8638cb39d0d0b133a6555d1543e46543acb7574e1)
(br 125
(br 112
(k 3 4 0x2fc2443e49d2dcd3)
(k 7 13 0x15a638a78bba3e5b87384c9b22de5cc69c5f77c1827fb5e598c09b918129e15d605a77141ca5bb2a1c83bcd305fc9f364b306049d34cb704e9662e4c7052a7a6746e98235e0d92cc2fe598496fc1b5a909f2dd990c957405cb024e9a6304f90042e45b8738d92cc397742dc264e89aa05bae6cca3a3027c86e59d07cb023726fc7c889665d311d0b7375915dc0f928cbf0d90aeb22739661ce5bb061772fc364df873b525983324e98e394b765455))
(br 167
(k 6 10 0x3cd8311f19332c1f2c59ceba88599331e60c3e43e8e17b4d6862c9d192aeb0210d6e4306e29b92bac0837486b260e7754c0834cdd1d6fc9b92dc434aeb52cab0e0e72543d24a8e53740dd7e47e5b1352caaba6b591)
(br 174
(k 7 10 0x306302758c098e3226086451b724674c886c8b113acabf21920e72ccbf0fa30e32abf96f2ee0c89e6638fa16644c2bc644c73cc9917dbf18b35a32a35e61ddd5fc3656f6a43022c4bb9a660c2c4f309d0698de599ce1d51156c45bdf9352ca9ad64418367442d8171434c6a5ab1836746bccc9f96059561cb7)
(k 7 12 0x63c63d810d3675990d30eb33ac7bd210d644ba8155a90d3196385f9675d103750d6440d342c79aee2eec1b321ba19686aea10b3ba1e6dfaee60c868f90d319672b3adc86cc499d63cc1ba69a161f211f34d3f1756bd8f0799aac1815a385d16741ca5b8f96e41e64e8b331e0d9b0239cd342d995ddc50729961fe5fcb30b310d2fc21a59b5219839cbf05bc732eec99962f87987593e12a394d32dd95)))))
(k 7 13 0x33c3041f69b9461d656cb3b9e0e127d1b30c1927f8cf03c4ef30c7f87595d33c935cc14f2ba6798215b3fcc747c14a7c8ef19e0c724c5283054f186c79e642c18230e575676bc3ed933fcaf052b4e09f1c2a5861a9e578f114f2ba15b2e4e29263fcc71b91f2609ce21a1a67c8788699f2dc8739376641c2d685982646490a089324c105293210a11442c6d324017740ff3549911f2162dcc915423e5b9c2cc81a65796e39cf93ec16e59d9957577))))
(br 181
(br 220
(br 179
(k 7 11 0x1950ee8ed1a636b5a1a63fd0d03bb5a7287287f833d0b71c42d8b435d90d6867dd91ca1b58d2b4099715330af1da34d8d37430c64dad0d342c2bc8d93b1da19e17c579b334d774f5c10c6a1a3be9e8635531f22b6132579a61fe9d82c50d3b4dd6a46342c42c4a935a9e8226678fa1965aa1a06785697e85a1a1ba1ba2c9774f478c7885a95ec69a60bf19e44c87a1a4f4b927633221e17e85a1a2764347089f8dd2c4a93b5b5)
(br 167
(k 6 11 0x34cd198b09f9ba1931b5ad0dd3e472cc1a1a1ba6b48687cbf221a21a374f973d8b7341e69f94719310d3e58b0ad02a4ed79468cd698d15256873a1a3d8878e779d5b704152768588f93741cec198d435a9)
(br 173
(br 212
(k 4 5 0x9e96a32c3e4c904f53f71c31a6e93d6ddb3)
(k 7 12 0xcf9a53be479370eeb4a655a31b727664c6b47390b71c65472bb21ca4340dad28f1b5af2b461ce1ca7f8729dedda7a18642c1b47cb4a0d93fc0b339cc72d4708608859ca658b78cdbbe1ce5bdc710b0c33fc73a6e868f617e44c32c24c16eba9330b4d343c64c2fc305a517543d9f39c67c4dda33fde7064d3f71c1def99756dc66d7713d06eb8aee887b1acfb6638a6946560d0dd2eaee8265e50dd32d7d665c1))
(k 6 11 0x548e51e63bc1dee698d039e549bae090d0dd3953d19938232631864cef21ee5b6ab988a99317d0ddb9ac69f2c58be85f9ba0bf375b5085b3ec686e8ccc060dd0cf434f976433c77b9630e43d9362d53))))
(br 190
(br 212
(k 6 9 0xc59530f319eb38b386e899192ae9990a398d2a4d29f2ec8ee9a50a792ad68e6aba66459c59ccb34e1caa79ba2ce53cf972c1750c12c4c7093324b50ef12639d4f0991472c4574c932d5b)
(br 206
(k 7 11 0x3749515b39415b34c9327612ad69993241967f90f15b2cc32ca51994541a6e099910f1fe729ba4c81a6ad8a522a1a66e9ad0c71a6cc92a1772cc678a50859a60d3175c1099664dd2a4e10b9a8e60cad8b78df96f54cb383bc931ceadbd230656d991770d337454cad95217756dc1724f9)
(br 224
(k 7 11 0x5746dce556cc98b39930d3196ad82b6d18e53fc56d0f15b5bcdd26469c182d18d1bcead8c695b64c0cb3755b72410f3755b664b1167067b16c986981de3b5991b5e511b1a6724cc90a86d2a4ad56c30e7241b77955b6646d19913aae81b77955b66421e69b0e46ca9374e10d318d0d331ac584e8698faadbca0fa5cc7258b73433c8796f374f9)
(k 6 8 0x729ad7a60911b11b67cc18db95751d730cf98d7742ba8a8f92d44547c872bbaa78d688aaba0e734cd99f270b162b6392d684c8b13953d))))
(br 202
(br 124
(k 6 10 0x648da85cdcd36ac68778fc9d961ccdb3a6993a15b34d1d059dd93926d58d14f7342def49a72f617b76443de92a434ce39c2ce9ba13b1a50bf42c9317f17556ce734d0d)
(br 138
(k 5 6 0x5898e4e8c38b9c12764266d3864ae6ceaba0e16d599)
(br 173
(k 7 10 0x14a23a708dd867b4664819e738ef34c8da7a0e52942369e8548e52b431c31c2eba610f31ccb374990b533215a1521abea19e528dd2c466433e86bb229446dc729e70b823460c926c32c648e15dc66da329466c6dd871730d366dc93759d)
(k 6 12 0x69cb30a9a1ef38c90c91537a4ccb0e2ced28ce8cf8cf0658c976434e9e933724dd0bf10f29467aae54d730cd9babf8b9899b4ab3aee29e17e32c4f4b3085bb26eace19e067a165ddb11d36b4332648e16d5675cd93))))
(br 214
(br 210
(k 5 8 0x6089fbf22441c244c7cbf221a0cf434f97a5c11c73d22f621af4c12705670f492a2b49f82655b7054f)
(br 195
(k 7 11 0x32cb31621962ba59992a38ada2633a1c2435673e473438e649bb674fa8df98318359d3f1bf2cec985fdc11c71c726c1c2dbbcaceab6f4865865bba7d451c3cd674fc39eb3b2621e3fc3e4ae93d2d465ab6d482b6608991f2ce8434d319634e33a659320af34c6741d325dd0ce9b52ec6d4d338599)
(br 205
(k 6 10 0x16e578cf21e19e43d770a396e3a651da94fc21ec599354c27eb78d196f326e08b7b52a783860916f28e44c42c708ad7240cb394a5182f48739f2e08bf96f67439c39c7fbca6743bebf99f21c39d3d6a55b)
(k 7 14 0x1b22f66657722a19e7c89f81de5aa7a675155746a54f0dbb3a126d1ab62ee09d6743858b3468a8b783cd3f326c1a9ee683bc6796729e8a83cd4f64c39d5b70c674d484f58d3069f82ddc95dc13f7a5f10f4a7ae099d064c648f9434658e78b5385f90e9992385996d44fccf98b13f2eda959c33c51cb390f5dd531c71477a423670b92070b92cf99382468cc982fd0b67dc135233e5fd9d56d73))))
(br 226
(br 210
(k 6 9 0xc19bf67599177434635c110d01324e9a6ceb1a7c8704e10ed19221ef4a1a13f7a4cc9c10a421a6489944c09d1bac6b3a07d33c73a1a7cab639a63415ac6b820d339c648e14354f)
(br 205
(k 7 10 0xceb1a33abb8fc887bd25fcb98172dfc06d485cde91a6cea2a067a2ac5aa63b20699f2ecb162de7747690d6a54f0f92fe1bf6ccf28cc91d67c4cc1a673a260d339cf96edc10e527e13f6dcdd8bf85fb0e4fdf32147056f0f99c96fc23c5fb7669b3a1ba4743744cc64836932f2aba1f20b59d6a55b)
(br 195
(k 6 10 0xbf1dec58da86a46d13f4344fced7746a49da3a18316a32cf31bf3066eb3ab383966edc167c1f28eb520ef6dc44c7ca661f28eb3aad859c772263521ce89ab60e7216ceb06073b165990b51d5d)
(k 7 12 0x89a2adf98d674a7836ab395b6644347c8cc8f92149d95d1b356d9d7843526755d1a90f359cf9079acec985bd9d56dc3021a7cb3ee081de1de7c9137cc1ce3593b725b767433e6e91d33ad4856cc6b3e0b31921ce5dd150c91c26eb3ae48ceb06ae8ce977077a8ed3817e33cf96343827c8e1b52adb3ea9833ee08dbb3ac68d4b0621a44cd483e8ed6646a4cc9923327085f8cf3e5b559d73))))
(k 7 13 0xdd2fe4fc2c84286e9a6ef8c69c95dca91cd08abf22cebbb3acc8e68d957466cd490d09f95b6a55d0c1b9a6d5992c40ff254e6b521577359921a64866cd28ef31c2b6428af0ad93a738fb34ce110d1931f20dfbbac5973664d4b9a15b34ef08b39a7396b98216adbe61152547cb920ff56dbb66c1363755b079b7eb3b0ece859cdd0b3b96b982b6e084ab3ae48c5b3ecdb1a048ab686869869bf2304f9695e9))))))
(br 169
(br 186
(br 124
(k 5 9 0x28e32453c53c9d5f48e843ca7887b6663c679263250d06998653cdd)
(br 201
(k 6 10 0x34c6585f5b935224430ee096765456da32d461cb38c3b1630e5f4664c3ba2c89da1962ce69cc74cc434325871b964464456dc15f54f)
(br 187
(k 6 9 0xcb33ad1afa61c5f5671a332a2668e8cc8e89089f96e50d073942266879bae6861dd1674072ade618ed2a4725c15f591)
(k 7 12 0x698608c73322a47450d3b43fd330b7ace61872a9e0dd734645b919d2ce2dec88b7b4621a2fadcb0e5a83b8649de644b39861fe998c190f30ea78b98b996721c5987f8b30ff29ef39320619ca1fe868d230e6ac72999265d1192ec9d6382332be86b4be84c86557d6e4a9332e095a17d32c0e56e5ed2fac88f68f6b7229ebeb526e8325b91877046e430eec8dd6559143415a294394dd26461cc96755b))))
(br 201
(k 6 10 0x1bf32e768ccb0e18779446c698788698da304a92b54f0df9da1e208db82dcb2e6dd4f64443c61cb5674bb89994f13352c4cc6b54f6443cc6987f87fb2a658858871833fcbf61d67)
(k 7 11 0x17307cae630e30eca97d59dd90c3ae60eebd24a8a91f2b3b9611f1deb98698ca9864cd675dc0cf1fecb98756c30eadaee32a322a78bb9da1d62fc56cff61d670ff07f9661fe64aba0ff5dced5cd1b16f2ee0f95cc2642fcb39f26987c9caca8376beaee1d104dbcecaafa1f2664c95cc5f45cd9559cc31732fa33221a665915dced03257365436ec68cbb8231a7058b1976457d57557)))
(br 157
(br 171
(k 7 13 0xe55dc1f2578e50990c7a1a7c9a6ca8be9672ee2eed1863df917d5dc6641d6b78ad992f498f03bd5b70d7d1f4374ad936ca98616e2fa6185b9e60c35f5670d1a8e5f5773ec0a9374d30735991b4c13b40d33ac147704c896215b2dc7693215e649baca8ad86e8ccb866cd975f55d)
(k 6 8 0x61c23a30e78ae66cd951871da66c2d476b2a0e568c768cc99d382c3afac9834c9908ab2a64aba0dd34cd88b7b0e5dc15e648c39961ba3e4d36540fb1a6cab6616f654f35fd67))
(br 163
(br 174
(k 7 11 0xbb8ad866c2c5a95f58b0c8afad3824cb11f62f65dc62e29264b317718b14669d7d3251b0cd857b22ca81af375c162c6bcad9131e6c8afaab866452cf286e91528da934ee28c893d6541823ec34ed58c13ad33052cc726429663962798705ad32a89bce13e0d31bcb119538427a79d95032c336a45b9e76b4992cc7346a42b6d4b0e07b53d39a3689e982d48e2d6834c374e1645953257f)
(br 173
(k 7 11 0x42c35e85b2a19b7057d64c396d6afe07393e644d30d49ba1cace996ba8be97f0ad33aba88597b10b5f4abb4633a1529eb2a5a80c3aeae095ad683cee0b26079d93704ad1babaafaa7819e32cc10be9325d4d30d33bc326be99906597f4f5ad31c6d1753da0d3296c99755f41a6beb222fad481ce52d930d35d4c8afa5693d2a4ed)
(k 6 11 0x382d6861dcb18b6bd7519d0e56545dc31cf319b0b75bc16ed1aee6985f85f9f20e731c0d36bc871265fafa0699ba23a60a3e1f25f96eb99f60f30b13a25f46d31c3221995dcdd17733cd317d304a93b557)))
(k 7 10 0x39c32c7fafe2163cd674cc0ff21418e324324ff6549f59cfb1c11731d938a3fc3fcc95fdcd57439c7f8352d1aea61819e49b8a3fc08513e7f9f68d89998764d670e6992aeb060e756c42c31cf30e117527c60d6f59cfb0931873fc32cca9875d43e427d1b1875d56701f3168e63322b669bbe3e89b55cc30678ff25422a62c42d97735575757d)))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0x31000900000000000000000000000000000000, 0x4c009640000000000000000000000000000000) :=
  (br 122
(br 105
(br 178
(br 164
(k 6 11 0xbd15a1e41165a93208b16e3353719319a9195f15f1775ad7d6bc0688d52345eb4a5b85e863d6d48cb9b2618961d7d0be95a66af22fa2fa2fb088ae27e4585a97d5d4b3)
(br 162
(k 7 12 0x33a0deb1e4699d1a22725c82e4990ba4e4b55b45d46a8c796a9e8ce81b4b91752d53d05aaf20810ba5ab8a6756d6442d64c85ac99272688b59aa16b2ec39c6198a3459d1390c56756d0779861b6c98619765686a80894e45696e5a9e614e6d85acaf1873bcc3335730235b1264ba84695a0c32b4790893626883e4991753629e8191224996c48d1572ce2ecc08204df15712a22d8130c7995a5a811ad88d12242e82d4890895b4ad3357d)
(br 159
(k 6 9 0x2d62c61916ccb1ad26d8df86294e1876ccdb0bb63ce70b3b662f2604b69e60b19465a4d136d5b1631815ac37c688635852b6b5ad2ac86f829cf963c59c930334df6ccb696336c2ce5e56d3021755e5632dd5f)
(br 158
(k 7 11 0xdf63c1426d837cb563d8706698716ac7831661b02b5a6e30e1be6d82f59d06199d20c9530eb5ad22ea2f41be618cf2d466afa1872bc604df0bd0bd2859d06c5815f56756c48c60466a6e189734c88c499ec78302b5a6e6faa60cd23c5089c85591e17d5ecb1957284d898602ddc12ce7385b9865a8264bd18b2d5a519ac3837830c33cb32d466afa1aa334db37d5f)
(br 155
(k 7 13 0x67406748f68cc3b165e8ad05accf58ccd061989322e08afb16c0818b2b5ab1a761cdb0df98161d6b37d5317318b2e6302b59ee32a1862bdaf58d5916316318eda9c117d382c88be8691951fcc39912841be25d1d17a0c326ccd1e556cc516b19506799ad1b6661d8b0265a50a12b41b473da5234c516b1865e82842cb4614e1a539e56c4b942619363cccd67557)
(br 171
(k 7 12 0x61b4a0aa6882be33d232d4030d235e5bd2e4688204afb1e2f259d232d48d5b42d248d7905aa466185a5bd36cad05e450a4618934461ad2de836cd10a10a1154c36942f262d8f1235b4b52f42da5a85e5dd31eaf82f58132a0c79b6bcb7a18f65d9d5a4cd)
(k 7 11 0x5e4b51791a219e628bc96a19e3459d23437c6d8c30b4a3e5c85e448d6d30cb52b41422d22a98611a5a4d105dda523430ca12d2bc858cd696d5e4b52f4142c08665675b45a59d1811775cc63d695e4cd56c30e6f8785230ceb16b48cf03166d95ab49bec78c3866af20bd0e2c3b160cd5e56357d53)))))))
(br 182
(br 156
(br 175
(k 7 10 0xc3334316c79f231adf9be0c6a8647cc5b9a11f2dc156a185aa3e315dd66419955cb198a2ae8fb66d188b451068d576cc6cc517d418431eabb66b4af217a634668789a51be18a538332a1b8e346d585e86293a3355730c810569b60f9314a71321a52ae0cd55db304eb52335c536c314c08cbaae919864d82ac50cb73e42ac498b3b1e2ee5b9ce1261f2918468f92dcc32d587)
(br 172
(k 5 9 0x11a628bd39c67877a4611a0d12344e8bd39c55cb398618f4cd775a463c2f5770c7a6623e6190261573)
(br 187
(k 6 10 0xc883bc8f98639c67830e4095e336478f317933d8f0bd91e07391e57b1e91aae1e218a47d730c39792bc5e4ef48d5b)
(k 7 12 0x15edf9cec396311f2ce5e42ce5e430eeeb362f2d69e619b5e4cf23459cf956c09b1022b5b333c3cc678678d2cd8919f22ce44cb18359df2bc44cb184795e2c84796304398ad9b4615e798bc8bd046b0e5a4c506b2d49b39d5707383759b36c64473cd18f319e36d69026dcb2d46d8f361d8f19b0af63c67a46ab833d8f1871693159d1875e448c6f879b1e33d670df0db30d1f56d89))))
(br 186
(br 94
(k 6 9 0x998d10998cac886185e54927ede8bcb4278830e9197b27a618d1266b48bb9530e8912c08658af8ab23ca90af92648c5dd6b2ecb5)
(k 7 11 0xd98b48c20b3b8a0f5911335a45d04cd691a42e93a0b91741ce2e93a68859d91143133175691e25682ac9d1b633c6b433c619e2694811a52d27c98a0af926a18a28498b74fc61c2dd3f173514213e414533c870e70cf1841f21849160433cbb24c39cab0164bb244b71740c2c98ca82b5c532ac89892a457cdf204b5))
(br 196
(k 7 14 0xc78c337c1a20c361cdd18f2d5570c3b1eb1823e33d8f58c37e5aabe0c348c33cf755c18763d630f723eab88e18748c7b8604992d42d7342642044e9ba39a69c61d23314274468be9326881cd810c0abe5d8204dd37cb56640c35f5bd0cf186919632bd430810df2a42fa644c32f461cc08b58c39b55f5572d53d04c97a06649eb0e4cb6a5a8af9662be15f1fddf15618f4ccd5b0ea186886f57d2f4264b55e549)
(br 206
(k 7 11 0x31e1672eeb48564c30d148c19e5986897a2e86d8cf089116081334f330cad0f105dd9f2757d17d6949955c0c2cd9730df5a55350c15a7985a58f39c17375d6b56c63d594fc37430cf10e763c3424686ebbabb87a4dd17933468afa19e19eb5878aee19961c345790dd47d7d56c0e763d87073b1ec881bef49ba3457d59c30cc897354d45)
(br 86
(br 226
(k 6 10 0x145292679be4cc57c57d3f055cb55f54347433eb38336c3afa5c5570ab30e30e38847d877755f29206459b55c19a79acebea8a61863d231335a4302ab94957d53)
(k 7 13 0x19e3cc2aca2b3615f156a1a3a28605dace1795ad575f54530c5e4a193328aa982d6c38af9665e5491730bcb4e64c1debbad6bea8a16b2be8ea7e2f216e1124c86e8ea0c3634bc97a1281e2c69122fab488a332628b1861a662bec3b6a33203d2d43a8bd0f116a4c84a16a6281e23b8c569c5a88afa861d49061ad20f10ae1be38986c3abe15f47457cc358e051731675f54550e01))
(k 7 11 0x23e6182e8753444cc1d4d12a419ecf861d4330c1e24e9a21869997a09d09d73457a8615f39d3f31419e3445d0bb0618de5497a047ce71866fb522beb89025a82fa4e86d1941e25f49d0b3851644788da688af89e93f6442757d1532fa22c286c6ace7897a13f694c50a9b222ae525231710c09f20e62ec9d514a4afa1cd60455d4927eaf96a03f8bcab6afa7e17d1665a8af8ab5e5490558b32d4b3a7a0e70b554d9116b5cc191234b55f5457b499))))))
(br 162
(br 190
(br 86
(k 7 11 0xcf056cb396a6f8f32342ec66855cb53cd7715b078aeeab8b18ceaae2c655d432f6f48b187983c5b32f6bbaae31816b224af3c4668ad85a8bd8b526c22cdd0b547d5737d9b0f10f2356229b1050ab60df12c6daae4cb0211b33a6156b1c11e6c386f88f8df6143759d08950c61c5d98b06cdbf1bd57705b116b4026645786fa8619a37d971db6cd7959cc3)
(k 7 11 0x7344a89d16a619ba13a11a6884e86f91a5ab6208d30c177234c36c42a46c4891be29cf90df0469120cf734a113a619ba3441be29ccd1759d06f91a27437c30d9d00e6f6a3e37da12a464c9d3442a42e85d8a91be1cd64455cb3b62f691a0186c3b62c08e62ec9d2d4990e68d107cb022ecb527575))
(br 185
(k 7 12 0x64c5dcbb30215361c3c45d9865686a86a9426446643e4c50b5b321e2579aa14232c628dcacec28628bc9aaac91a08d1e26185d8619e26a95ace854cd505ad672a66a95a31e59ca996b2358d05696b1a215a5a9e636c2dc2349c8ad2bc5ac5193915a7798616b0b90ab2857929c08d3bca130cd53346aca985d0689e616e142579864682dc8d14e08d2bcc3354dd)
(k 7 10 0x37c564bc98d27a73867c598995ac374df33c0790991b4a1146678ab9be0a3aae6fc1acabad64483456b5ecaf30c28ebc851cd50cd5e4cf02f2ad9756cd771670dd55d4730c54c0a11a2d9acece86fa7a2f24e9cec880ef4f56b2a655840856caf366bb8634ad17131a4695327ab598605d604046acee0ad6c282a6e28e211a5681bee68f1284d55c4dd063d6763458cbb95327437c54c59d812e25c85d58f2d53d39d87)))
(br 158
(br 90
(br 76
(k 6 8 0x5b8b30b3b0e16e62c694a14dc69459d9548d811931632b657db10a995b605895c417a286d18f32243cc7385096730ded057cadb4a4484e8bbb0e605f56257d)
(k 7 10 0x16b24610211246afa1762a4468815c430c2e8c597731eb4a72102176468af8bb2f415733db308d664351694e46042ddbd32a36a16933c5eb02488811758916b1222841e633d9302186f39c6195232a9c9020a16bca18a98c0ad6654f306f8bb68c3022b9535ac2a6ed8a3654cf05f543142d189fb2a2a657d8739c5d0a906d3264e423ca961c1522548f036b0266ca168c11e5484d9772ed6b2f575))
(br 111
(k 6 8 0x51cc32845c41b65d9220db30c57cb49752cca13541562e846a720c68dab8834a468aabe932142050b222aae21221e569354b90be9f24e415f2857104694224569354cd)
(br 97
(br 175
(k 7 10 0x132be9710bd28659d750ab2fa5c42ac2ec5c58b2548f1751565c54305eaea2acb885d99e0beb1a4a97113ca168c5d462c4aaae2cebd831ac6b585e8cd8ad92e2725f5c12840b935649b52272cba860e2a72b497d62c175284479e233423d8b59d87)
(k 7 12 0x20cbb8c0ad61b91e6f382e45eb024aacea385e9c12c6a485386690212aa3aae06b176ab8ba96909555d47147147312508918bbb0e3d22b69197b5acbd1320a4aee91866a8e6ab3e3025a451cb485e8995f5570d50be92ab38302b3ad650ab6df95e05caae478346a3aaea19de181292b595b1812b6b385d86682ec8962c2548f0d513250b224e5571672922cead8b5866afaabaf60baaeed19950ba8996056b58ccf))
(k 7 11 0x15ebbb022beb882b69195e1e2afafa5e8c086c45508d2757d2e45d4ab8c5ac606697d57ca11666740a12e459abec5b0e5382ad9f06056951d3f0c59df51cc485d8668b9176508ab67ccf0b93bc19ac58355e9302478675e919d604a10b90a1354b329c1e2b882fa5c48f11a5489195f0af5f4bb17d3c4bd04eafa604b92656b))))
(br 190
(br 164
(k 7 13 0xc39df37c77ad634661d5f05eccf8ba99e4a88e8baa8e2eabb95661d6b0c39360cf5acc70c3b12bbaae2d668d5f6bc0c367cc7af62eabb819f254c34cc5d59505dcbd5d58755c68c0df65cd5b12c3abe33e17730d330ef2eebd8bab0eb5a860abb7a5e83502893a30e0f3145572d45e93230e19f624bbaae56af21ce1775accf04daae6f861c61c5726455cad57cb3)
(br 172
(k 6 12 0x2f4991c5059b3636c619be4cc7d5792b466cbb8618db46c374668d16659d0d49722665e84e9a2ba82f49909d2b42762902f59d13219a569868d9e11955d5470e094238a5d58b0cd67537)
(k 7 11 0x38231c2d4a12b617a6d42d62d6e4b12e0b1618633c3e4cd17ace832ada8cab3acd8cfa463825e4ceaee2ea5ad630c3061dc11712a47147130cad0918b5735891cd5d55f50c50cde8d289d1a21a567cbd0bbbc266817ad599a2eb3a0a913a15267cbd7345dcd10a119f1cc6f8a92d5890b50c496a37c5dd336ac30c4e8b546c5e467dcd1c5184234af6f4ad19d5d547)))
(br 186
(br 94
(k 7 13 0x18727eaf8af899aeead8a18cf18716a3455f54c15f48d43272326688a1862dcd4e4b51b71233c49b9391a21cd2a49c96ac38a193f054b661a53264d861a3ecfa8ebc89f82eea395232678b360f94fccb5ac28ec7a66b482be91a864e4326b49a233a1e2a393f5e4674c093f26eb5822d6913f285335642a4d2823cc305e523196122d68a9b1aec8a9867ad6de9167882cc6135a18750c712d549)
(br 86
(k 6 11 0xac8ba2a6635c517706f99ea98789490804a116e61a72408696b48e8a38378bb326b58a394e0a38e2789864cc28e558b38de6f822cc98f218d39a389e233a13775c67b0a19d18437dcd5a4a156431a48879524d5)
(k 7 12 0x1b5a52e40b74fc2dd4724425ca106f9912f29f81b57951cb91470b705d51d792d56906b42d3e464c690326738f9315ad23a2e82bea18afa7e5d853b2614e14222cc33c4d519d06245d1532be4096ad6a7205d3441e24083c881674c505a4c33265081a4a708b30cf13555900e24598d3c4d55249d)))
(br 180
(k 7 10 0xdf6740df3dd6b564354e08c5b2a1be564c78d285eb02b5b3aab82be538df3541b62dd6b2b414e6d9592b6cea7e0b9ad62aebc9aa1a324d8918906049d714c4ad6c286944e9aa2e6c4b2a1520a930cea8aa1be2d6309791b40548ea234c50c32f4490cb87928437c91355a567547)
(k 7 10 0xb5b0e16b61da50b50dd6958115f63434ab58b5b0e05b96ac09850b76355f23c4fc2dd5f2cc0b5a7eb9816a355b36955f2dc1634fc77ae6c9af22e25dc634694c6bd22a6705815ac37cc085e8d50a12658d0bd03c972284d515730232cbd932d2abe28e1aad28315a515e6059d5cd59))))))))
(br 110
(br 182
(br 179
(br 86
(k 6 9 0x146a199e035b3657d4330c24655ca28498558df1ad4330d870618f35f4c38afa7e27e27e3598131e15f312715817045f4c3b3aa1ad614330d33)
(br 196
(k 7 10 0xb785ab0e1231236cccd9a233e2d58755c63430e618df81455d950c39a9814a99572be5aa7a1be0c337c4509d65437cca86f9950dfbaa2f86f9951adbb1956d49c96a0df32a2482a8ba16378c6fd8f1bf55c710dfaaece858de318763c66cca98755c58cea98f6ec17d6fd576746b34543)
(br 206
(k 7 12 0x2740cd96930ea193f8148d17428c5593330e27454a7219e42837c999622f430e9f8cf8438d6a19a216918f55c5a55950c39d3f033246986bea8a2486789d1524286f8c8a6633ec3a724482349c98617d27e588a937c30c3f8a94cc77)
(br 156
(k 6 11 0xc896906194aaf857d991570aa246cf8ab9862d257c7111c2be3885932c5a4af8ab855ccf19f80da93bec88d6688ac9914cc19f05b9125a986af839cd163d87)
(k 7 14 0x19f1ab18161cc30d0b3e18161cd59862f8d09811a13022fb6a0df67c2a89718730c30ecf85512e30e618bee091f0679be302704a2879a7e5a9330c38605876d54330c4706056b32a5a8788bb30c2d4df0e72fa61d331ac6d44fc99b3e30c7715f27e6544fd6b2666585a53f28a0cd95ed08d085a5a111dc150cd10f30a196a6784ccbb39c85)))))
(br 161
(br 86
(k 7 11 0x6785d8c71c419e5d8c720c48c9b05b99a31d8706790219e7c8408e21f22be66c8120c1747c93608130d872d431c5d8c793f16361c8b16ab582bcc34cc2ac5d8b59692be678cd9870d58796645bcd5b0e0812acb898746d5f30cdf)
(br 196
(k 7 13 0x7c8e2e6838b2a618df04b85d2042d6678c315e3cc712d461c11a4e98637c61c3e4c30c337c4509d6541beab9630da902cc8ca8f62bc37c0a917c4588aca8d61be654655b517d62c4705eb0e9c96a4482be5d8c737c6f44f9230ca91248c4909d4e4c305d0589861565e8e25a9362be58c0aa4485ab3616a588ba13a09193a5890617a2c4891242361bec3abe0c3056e58c70d5b0ebeaae187655631c4d1)
(br 206
(k 6 10 0x17d0ca9a237c6191218631ec38bba662e2ca9061864d85dd6908a1331be66bd26541622299520c2c45a6051691142759526c266468588ba214174429061be19a2e885224d156416f345730df5a553)
(k 7 11 0xc3986704c08c39a163c186c3ae216f48cb4aa60df6ac37d3f1810b55a58757c55c30c57ccf9a24e866d573dc09d2c5694fd590df266181294b513316a4189987396a4d81d56905b8f62bda13448506187c94acc8c3b1e58c2acc3830d872d417446cab3442ac529beaf863d331be2ee63c7b89fb4a0cf744e4b1a0cf2942ac8d664d156539))))
(br 143
(k 5 8 0xb730e618df0df56457c6d86fab2ab82356b2ae5653f0be9862fa6f85f4c361d45)
(k 7 13 0x1995bc6f93318f08d67c4db0e16f3445cd335642a46f8c7a660bd63d8755d390b5ae62d6c383cd8f1735ad572b29f84697d1be3560f3186beaaec386f9ed19e19b26c30c6791aab9535ad4514515315257c54c5f55726c514d10afa7e0c366ca9a8a568668cf215c515928a54d9d17d2a657d890c7aae30eaf899ab29c854d9d31211a2d467a7234262464d391c4334249890619a29c854d9d3121a22d5391fc2c45d8cd2a4891658b))))
(br 162
(br 189
(k 6 8 0x18618639d910ad5f4564be9a215966c51d730ad33abeb46186332292292e295a19959d9d5f56b04685b9aac29710ad9862b459d9d5f587)
(br 161
(k 7 12 0x1861593443dd6b5cc58c30c18e6a836cc355c7d5637342ae59dc56d57102ebba18f2dea9b8ac0b0e0c3b82b3805d98618635b5eb3bfa07cb460cf69d8b58c2ec33c2d4c32242ec3488d07891a239a2b3b820b898b4bcc31ce55dcd6c430c2247b8668df6645ad8159cac839cdf1759d0204cf2d466cdf037c8d22c798ab81e48d18e27dc11c4c32b57d)
(k 5 8 0x344db030c8d0b598e6aae615a6757d0a996b28428c334c359d87030d7d17d47d5b07b91a5f559694b7)))
(br 190
(br 164
(k 6 9 0x4e8927d4d28fa9a555c38627599236af8c3868c4eb3246cc3abe1a523467ad61597343344516a0df57dd50aba665ac5adaf15968dc52b543)
(br 158
(k 6 8 0x588a530cdf0ab8638529beaf986c38b394314337d990b198757c57d6705aac606796ab1b162c616ada85a9b52556750db10c39a515430c186b39c56c49d0c0b0e30eda8c5b4a0fe2cead861b0e1a85d2d589)
(k 7 13 0x3e8a10db2a58916357c57cde82a59706ada51257b67432c5b850af657cad030d1b1eeb5837d1b1eed1b12a383466b457d872d5b505de0111431700bca7147b437ed18234b135b00bca715cd18731a0cf1e47c96ada95a2d668c62c2f4b5754e28c08b1b462bec5b9a1e237c30e3896adab1226637c3459f32a186186cf99522c798738db1163cd57675430275c150c1330baa1b32ce850c17b50d9930cdf0578f350d332b559)))
(br 158
(br 192
(k 6 10 0x50c618c79be0c350d870c3ace31e55d436c430eb3837c30d5761d431670b550cb11870ad96a5b837c2f4b5272174290924d9420b4ad661cbd2a589)
(k 7 10 0x15f10a2be6a857cb562454c5ac6fabed781aa788e2ade30e4fcdf57d8b0b78df61c63d6316316a061b0ec59beafa862462a6c395f59d710758a198e14227abe1761766a99e0af9a5624a12865a856cafb1e0c498659c186c4a86cfa8e6f836d572b6189316538b51890b198e37d3930d5f61c33ed28cf90a35434a2499b0b52c589054b121beafb162be58d435ad69))
(k 6 9 0x31a0775876956b2bec48b99951a56040c32dd5f6354309fb4a2d6b986f85acbb0d131c59cdf664b1abeac86542d654b3aab9530b72f61855ad5f4fc2d459cdf51d69)))))
(br 115
(br 93
(br 111
(k 6 8 0x32257c2d57d1491ab2924fd5f3fc0f2644be98f55c2da19d9913d5d49fabe6d8234b118a18a23a1b43f6d457c4193367c2e4234c530d59)
(br 153
(k 4 6 0x1570ef5642f430aac8acae6b698a2d2314d5)
(k 7 13 0x4dd5731427aab94935432c50ccf0b695728662850d8933da32d4292515632ae2f623e175564cf58c15f36cef19eabb4623e26eac9491231b6abb2a61804598a33c7f0d2918db5b433e68cb99df2e2afa7e2fa0b933c48cc55b40b757d6d19e5a857cb8ac61b6ab986a182ee628b29593548d31a0c316ab6b220b1ada50c995f5450264cb234312264cb1f42bed98db09933cbd024d5f1fc6796a11a22c0b71f49129cd552579)))
(br 111
(br 182
(k 7 11 0x169674c491a2d23124699e0a28996743fd89234c30b30234815e4b39960a9a3e598ff1895f4c32d461c2bcf693230e2862f8a1857d8730c750cb18730d674e4102bc8cf1861675a454d912143224096aba9721491fc2d54323a15f72ccb8a18de0991ac4b90a2862d5a331a36857cab30e1669f8624b322c8d34422cb381e53f16750c63d57167266a9ad21b331e186d1aaec38d19591cb00ea4da722d5b31e5430c396660d3f57cc5)
(br 158
(k 7 11 0x2ea22c9b1521323a85154723422c2cc8533c55cb38abad257ccb06ad5f0b395f1dc61cba952be84c8a951cc30a91666596a27218f55c59d475ec186c3867ca15d55f13f0aa51c678ba986a197205093650cb908d0db16951c9b2ccd5)
(k 7 12 0xc898559cac85649f8aca6e514c559457c32aba96530c32aba9653442ccd50a1ace0d13fcacaca46b1a15f4fc1aa0a95e5752e42ea6196a16630cc551cb2811a9f972069d9d1e4853155908d1aa2d549474165524b501c47950c1c44593611254815240aea5a82eaab95257c5d4b532c16aa1851d692a4d11f4664d88a28a19a2ce8a3965165525892357d)))
(br 117
(br 98
(k 6 10 0x2b22a65156519d2d230ea293a0998fea9825ca11e2ac8565971792e2b1ad22b225d652f40855e5472ca2f2aca3a2be30616e61c61ca71a2afa7e18758c34469c9c986afa865142be7896954d6d)
(k 7 11 0x15f1cc9d13d0da0ba4e84e93230cb91491652642a45b8b2932bc8284a930cbd0a9b3a2665e8af9952665984e8be8df84d90e4e8264f11452a44291a58827e2493922c13a4696634a634152b4aea3e97abc99613956454c54d9d14562c58ca9af22a646ada2da14919c9fb4a2da9cabe0be8f1274c317d1692fa3391d0274975f4630752fa469660ea2d20de4bafa57a862922faa28b6aa62daaf8b685d5475f5692a4d1))
(br 153
(k 5 6 0x1561fe618b309cab254cc513f2e6644cb14914932d7d)
(k 7 12 0xaf8a1945314524a29a2598a194514928a6898625e27a5f55f32c0a73146896602f46f34413a3f96acb94717f17d57ca732c2faaf986ab8be861d4559c28eca8b6af2ac829cc519e1aa2da59cc517d344b316d1773441452045e91a67986ab8628628cf26c2866a8a298a36661ca29a25982f48d1a22da62986b195e30e5e451c15f24d6d2d4514ca98729cc50314bd5d4b69a218a16d654b516d34415f2f57515f5b57932d3f)))))
(br 145
(br 93
(k 7 11 0x55862ab652415e61a86057986a1afa18d136b69370bcadaa482c661abe9e81acb1068adac48b785797d2eaab986a199e06555730c30d5950c6245b861a86a48ca95900af8fad7986c6af6a4aca1430d613ac4ad62b62ceaf8afac62be50d6f30d3d3542faa48a497929c56ca19491392925a5651435f4d1057c8f13eab856d3927a50d6f30cdb)
(br 123
(k 7 11 0x5b44c96b14729226419f5248b5acb1010a46966b69a228629250d6d2d4292488689467799e1721425e8508bd61c54cbc8a993727a5c94e1435b40a92c49d5f452451ca4afa59497344db0b72862a6a48a4ad629c52565022ccf16f2dd6b4f4d5)
(br 102
(k 7 10 0x619b65f418736d395942920f6ca8d10afa72619b6b192e159654d88a9868b324585f4d127454d8705dd3934450d7d2caab8186ca99e36d6328c21468879856d390a12b4c30b114715b4e4284ad30d6f3bc27a52565354af)
(k 7 9 0x1772b215eab8b7a86524c31ab0ab986a18c4a92be825c51c51ca49de2d2a195e6183bcaf4f4d50b685aa7a6ac5e57517555c26c62ac6518b197b09c98a2ce5bcaba86162b697a1715ec132a1afa29265455d6b5b48d2bccf))))
(br 155
(br 98
(br 178
(k 6 11 0x34a03c98633c7fb7e369be0df0aade830d572b2d28b54742d4354bb06f4bab3a509be568688c70912ecbd169156102468678a70af30ca10810df0db29ca11740a116a409861426da7216a1e937ca12b4cd)
(k 7 10 0x36d3f3323989f6941566a8db0c31aa5d8eb03d10a2be51c9716a6fad21aa30aac82f6b49aace8284df0cf0df2c41e24f97b3556903122ddcd355696f406f962b4b5a078b2e5ed693559d2b427c19e7899d4e43c4de8758ab0cf15364cf17343c4d297b675692f575))
(br 80
(br 111
(k 7 9 0x33a15f564c599106a9dece95a1aa0ac9aa46b1a18d644316564d5674ad15f05ad572b2619de66aca38233a18644d6555c19a6d95f5657d05516218730cb516b0c351d7b0db1752f6624c32a40c319d9927e5d418619d9927edf96b57d3d)
(k 7 11 0x30c15b30d6915a1e62ae2b49c986b29de0cd22c2ae5d83355731cc31753c4cf0c394e0a93dc0b12dc4f55f1f4c709fb062aeb996318929c2dc992ed6b05c96e2a42dc548d784f5635ad5f31c3bc56c58d6b57cbb0ef334c336c3bc15e4f4c33c42ae54caf936165564ef16f16330cb731c0c33bd65334d5))
(br 197
(k 7 11 0xc337c6daae54c17537d530db1653555702b4c337c68952c497b04e8ad0cf061adeb297d2345bc970d11ee1861863c9be55ab203359d5a57d02ed6b30c79aca3c41766d92eab9de0c325c354664ab0acac64fd712ec2c6619d60cd0f2cc93f37d5f)
(br 206
(k 7 12 0x35417631c6199e08d56cab84bafa594cd0df28e55c5d55906f9562c86192a6a9de17a0df4f4b296213d5a4b29aac4837cab1bd1566186a9872661fe6fab60c333d575ec04695a6196236c28eb48b4830cef2356518715630e1995945d2357d33459459451d7b26c1566387898677815e558a75a45896e6a8fa0c337c2d636c679620c3234be99a0ad162ba9aa2d65bab254c5d44b837ca998633c8d55c8f)
(br 71
(br 224
(k 6 9 0x18d2b21476156905ad87624624a99572c6c08c38c3b2e0c337caf8c7aaed1ad29e8ab855d895a416acc8679322ee2f45ab12a49595f434458c9716a19a5bcac9534bc3346a9530db55d8715317b17b68d492ad65)
(br 203
(k 5 8 0xd525c4f4f119a17b5c455ca9b0e6f9860af30ceb0b898758cdb)
(k 7 13 0x30d572a60ba986cf8b8ac6af8999cf0b5a3a5f4668b29aa0bb5acb769416e4f58d2ca356beabe0a9b1a6f8f70b5ade5942d6c097737abebea1d6978ab86faa6c3b120b55f466830c8d356688ba96535444c22cc333d7b52462436c6256b31eab8ba96554c3442c6b2b620a3986cf855cc358da30b1a7ab5abec880ad5acaf98636c0df234b116a6788e9aaa494704c8b71aad295f56585)))
(br 203
(k 7 11 0xb29950b75a4970f32d41d66191a0f3186688619aa4a811a6f98636cad02aea4afa548b70798c33446a92a18637c6d95a4183cc970459864686d80ce458af234c320cef05a93330c6d82b5652fa6686686faca1864b8f13549b)
(k 7 13 0x19a030cef734d525436c5ec5a5653549b00bdad6c196f61c2b4ab30cdf06f9566d8468b71652b437c4b93d17b5d437c4b8c68a52356526cd517d0c3ad65bcc496e1652357b0d8b1a362b297d57c30eb596f17d16ec4830c8d5ec5f55f20c1e2ca8be91a779a2a4836cad05b9aa1e637c6d95a16e5ec54cb1abe6888e1b60df23a595892be5ecd526d7f)))))))
(br 120
(br 103
(br 190
(k 7 13 0x16215730d7b3621ee2f2d58d16748d19a038b125a822cb302e8c659cbb18d099514b10fa969624b523458caf8b195f5b4344bcab25e8ce99aa18c485797a3354717500f4d10892d48d0ba94a17b5adbd2f5895242545d45d56b2f466858c2be50da3265b105ad9b50d752d53d)
(br 182
(k 7 13 0x832b65649e94313d1795140cd63d451451bdc30c78c7a8a4f55b2a655b2228615328cf70b30af0b310dc3057986d583dd430922862f96728d571a309b19930d535bc16f22c3c8a4b46312a994628a15726cbbb260df26d532cc5b1572b64f45acad859aa6a28625795242f6bb95750c830df0f214966418ab396f31c344df22c30c2d6bda86578f72ad9b0c50618a1af29c8796640ab2d45ea8616a9eaea0bc986334bb58d5f)
(k 6 9 0x2f6578f75e4c887b97b322c6830caf17b644cd14918a15720c5e4b5ad2a195f5d40c355c8f16b16b5a5430d79062ac5ad69057ad6cdaf61be0c32ed6305eb622d57557d3d)))
(br 106
(br 158
(k 6 8 0x19d3bc1536858750c76430eb39b16855f5d42a6b599106faa6c3831d6b09330c284df57d710df057d8724ca39862861636355f5ad69)
(br 186
(k 7 11 0x77a922922d2c4830d532d238a8617933a3c8550e22be2d61cd1c4c350c2eedea8eb48a18778d0a86ce87116b1be30c2a6ceae63565fca9b0e62a8a2862a6c6a9256830cce98a5ccaf86b5470ef0b1b7a5ecc350d691430a9916c6a924e8a387ba860e2d0830d4352451c30d435a4bd)
(k 6 10 0x54d8f2d60ef5acb3b0a2e6ac82ac61a863bc34e1ccc32f63bc8d63432c37c61b2e1be30d7b0c350c1595e59d31ab9856cef64454cc785c4ceb0a6356b0c324d872b403095e5098626ca18b58c33bccd)))
(br 97
(br 104
(k 7 12 0x1cd625432b228614a2f41bc9d09628c2a42a89d09d1c48d625490be9521431f4990b7b562fac384cac646a8a09d09d2f41332de559bd16f69d436247102e710aee156af8ce0ff2b24684694acfa7208d4e41fe46a8a06d724558beaf6a1932b68514b4afa03bc4d0d549139634a509c9124e81c4c5057aee1bd432f575)
(br 111
(k 7 11 0x5140ef23c4d85486aba8c69452647d0c3a8a6242fa9e89eb1a0ff61d452648d18709c94a2f262457d392356d31428a5257509923459c6243fd392356d09c91a2be5aca3846afa4ca7a5a8a38734cc956a48d6856d495f451c61d492c42be6f53917d524a55d459c59cd995715f5653919b30e16aafa8615f2ad495b40de578beaea1c115b2356b08154d87514ad)
(k 6 10 0x4c81bd7d2a41471f4ef27428e4c91a0a395257c7d1665e85b44914722cc50aca720b595ea28aca7216b61c08a40ada0a484b22c890ea11e50c815f4ad3bccd)))
(k 7 12 0x5ac9997628c2ec9f02feb58c3abec4a922fa1562949d17aba863835af259c234cd98b2ceac84fa7e5256d0548751f4468469560b691a5d932a29a20b323459c9904fd6d28a2ac8d051d7d1f45983face4f95a3120a92ccab1475a45b40fe59956cd889846966af96213e0b3ada4f95a2ce57c4f4a92c4c718d1492be2925148d5f42942e8459a31496348d5b4d10ad95f5b4a38599871872c545314df))))
(br 97
(k 7 11 0x27a9c84f5b116d4e55b0beb12156a48d596f50c366b6a722722924f55b17b139234389563cb3216950c54cad97b524066af2adada9ca36052adaa19470a54f451c2a53d0f42ce388a399f2f6d99561675b4a38b3a7aad867d3d5c5750abada1892eabe8b791b0c4afad5adaa18c49751750d58e2c48de0b36acff0993125d56b15b0f252a7a18919ab5850c4c8ad6257d52587)
(k 6 9 0x5d89e9472ac26451cab20c898b689928e1329e9662da4fca38b289cada669f21661135245ed3d0bb50c4e450c4f5b31fcad8259563cb320598fe9e9435d4cf))))))))
(br 162
(br 120
(br 98
(br 195
(br 127
(k 5 8 0x29c8f8af1426682349323e186294af34427c588618ea59c2b4a69426f837d670c314d2bc534eb58ce7)
(br 97
(k 7 11 0x5dcaf2ae0534a12fc534af5cc535570a112f2ee5794a1cf2a65f92f1de49b6613629a528a690213e6049312f0ce8b1aba3a8cd5dcaf011e1cc932bc8d39da102a65f8bb9de69827d5737ca10ad32a32a574b68aeaae5cc8d2bd6b)
(k 7 10 0x16ad59531260f394e69855c9b15e6fb1e09b37c2bcd35ac15e699560af0a126c519be5284985751f06fa1627d5726c4bcc785dc7313e4982b44b0699de46ad6578a694a6a809b0af24cd557411a578b3926a6b4208d5b42bd4d63ce7)))
(br 185
(k 7 12 0xaf29cd305a95e558a50b514e11a294d13fc564688a99595e43454d2da17758c2725791f0af5dd59574e706994e2f64589f05ac4f22c1dcf497b196538a69a2578a53541fe5d8759160b38faa685d95aba85ed570ad1265f9a631616d1464997e32a6a4b69feb18146a68fa16d204cd09c99a1445b5851b15348d0cd1391d6a68a6833595564b5886dc89c84e5952d6a69621d616a14a9caae58d7714711627cdd2bcc3)
(br 87
(k 6 11 0x1aa11a73867839dcd23452845967355c32cc162234df16f42c5ecd51ce898354738cf37c689a617933c5e53916aa18302a39be3ac51c284dc86bccf675675ec2d62ce898ab12e65ade1774e46044b99616b5b57b55cc3)
(k 7 11 0xc302e2d8936c98c70c33ac30c638619d6d59161be1be7f832cdf30c1a2638df35417455ca55b42f68048b15759c1bee6942a6aea1aa196c99430ff1ce59a7e19e0cf99e4d9be34455cc30c316b2c4ca8659aa0eb22c6f8ba2e25b432d6b0b5cd0cd2d605099e2da739366f8d117b30db30d1254d3))))
(br 106
(br 195
(br 82
(k 6 11 0x1667985398629255c9b05acc79bac28c2b422ce5d42bc37d57535910a9b1abca1602add7356308a68ee54cc70569566f8b78af18d524ab986a18ab855d91534ef)
(br 181
(k 7 11 0x3bd3d5d40ef1549b336c2a920ef31c1865089334d731950dd32ad49a10d0a7a535752e2ab8c289e89e9322ba46b422ea615490ab0b342c31ea184fbe6459630c314e3dc85af617731e859a62585d55b29a1a62342f66990b6855d05aa16ab842c6995ac78aea92378a18c79161431ee459631a6d496724caf)
(k 7 10 0x2b54d2bc21634caf61412a5f8458458ae599361a617e2865a93607996aa18d32bc3345a8bac782c67384598e156a18ef09934caf12f08b2bc4bd431a617755cef30c15d6acb195e03ab423e94d31c1625386393230cd326c93)))
(br 185
(k 7 12 0xf3186528618e75643dc57a8e14a0552b4a6aea05295930c970c32ec11f654a51850ee6555931d6315d14d30aca84595724cb585ad8d179334a52bd0b1590c7b1a2b266af215e2f29fad6a185ecaf06895e5585acaf32c31c294b797b2bcc33bc1475e44fd6b3342d6579321530cb5aca399a0ad32a258770cb234af29c1425f85acabaee51cef30cd3)
(br 200
(k 7 10 0x56815aab9be4d8348cb30c2e2345bf2f2095235952bc34c2fc2b44b96a4d8e58a18d325c5e4ad2bc2b46f826ca11225a8bac7855cc305dd5730da30284dd58c254578c334c77b2a0d11421359d18d0d311ace95abc9262f229a598cd186186778bc85e4af1de619a6a386f885943374668de83bcaf5358f04d86fa163bd4d55ca5)
(k 7 13 0x29431c2cc6391637c5d05acb32bc5acae98e658b89750b32bc5bc8b2d437c22c898c30a517956437e37ad65995e19f4fc7b82b4e38de29432d130ad19e33a4586793e61839c61ab251c59ccf2ccaf2341be0ad3dc6791316657ad615d3cc37cb3186ab936bd831eb5b1a15768c63ca4ad6ba8b5ae20f763437cbd8f76757950c0ce92abd95e196056ad6c793645855c9b057ad615abc9960abad64d8b59792bd7b2640e722c5ecb326c579be30cd3))))
(br 102
(br 97
(k 7 10 0x2945f43bca528eb98b7a9232c28c28c7706757d1dd490c7075a5ea18758a33bca1014a7798e3aca122d871ab06399e2fd5729211a15a1c1284e942d7358c2c42ee778cf1dc56434a920dd2046054d2722b433a348d991a1a942698408ad0e096d534b108107d0dd1654d2345a858846a720faa68ad1d43bc408890a19ba5b54d16d4e4224ad294af)
(br 103
(k 6 11 0x15e12abe869817491163204578e699d2859105086a2957d5e45ec524d30a695ebead618e1793221576ad7d4e4af2c65a8468a504a9a62ba535635f4a7)
(k 7 10 0xc38579161732bca73bc08f8af5f44b29cd308127e32c29cd32ac27e5388f91615e29a539de52857857ad60ab50c2353f0568952acd334421428631e5ad6d2153f15e5a8638234eb18ec38524b30a691a5b4cb4fc162bd8529d25782b46596b2c4d322cf30bb08b3ac29c688538429a246ada15e2fd0b05193f0b12bd733bcff)))
(br 110
(br 97
(br 82
(k 6 9 0xc8afaab9491571d559d6d0b1aae5b49b037d8755c5cc1bec396355d4d027d5761cb18a491674827c6f94256a160e955c1e4644810df22ca11261a20ad5ac8b2bd43)
(br 90
(k 2 3 0x196388b1)
(br 88
(k 7 11 0x11a56815ae088d2846586a1960cb1bd6f19e16b50caf15415abd856a1615a2722b4a134c1bcac8d30458971bc34d5928e4686a1392bc458971365b425d0b0ab99e142579a62a8ee0a108b32c8d08a32a1a6be8196ce9856c54d15481)
(k 7 11 0x1962fa1a64e44508b29a50c534a186a3e84b84b8c70df22d0b063aae0ee6f851c772bcd309b18b13645a862a8534a18fa2861b44506faae5240e2458d30b4534698be99150dcd0cf04b98755cdf6cc5520421c56435045afa51c2bd595343226a57d057b365cd594e48d2845b41423888a05d9422485788b15412435234ad))))
(k 7 10 0x1671360af2a56d2fc2bc2d65791a2fa4d85891f2ceb699616214e4d82865894e579a6156055d7d34cc39be58816a9f9560a132cb126c2fc18d764851672e6286c0a9a14e187224df2b4c72950b069b3a50c12a50d7d2c4214a1028d573dc1366391614d3446fb220a1aae7b8abac6be94a05ad7b2ad430df34c1a64a84a9390d3534b116b1be1392855d2342a4156cfa8652afa0a937c6886f91a1be0852a595295912bccf))
(k 6 10 0x61859d952ba738a982ae2bd6b30d870f70e716742d75015eb3b0252442c2bd6b55cc361d7d37c60458c102beaea6185f49909c8992cc8d2bccf)))))
(br 115
(br 195
(br 117
(k 6 8 0x15d254d11912a65742fa688c33262f6aeac66e8ae8e989797f1cc5745d54c5ec5349715210a1759317b575630b9a7e15d734dcaa632657563594c5)
(br 111
(k 7 10 0x136ab9670c31829e826c8d10b05f2260b55949b1758f06984888526ca136cd50af13613689850d7d0a116a409866e83723a8d9942ab861ace54c2daab95307f59c1106eaa608b42c4746e90236d570dd59db11b32861feb381ba40b4236d5365cc5)
(br 105
(k 7 11 0xef15eae8c08be963574950c08a955cb195d15d09318631e4d8af3a53d2d429a29a4baae23a1324bb2623e3bc24c5b95eae9aa1654745d56d05e4c998155d1d1755b49311f37216555da516512230c4c9426d8b89b914d2bad28c993917b1822bd5d235a1058c8f13912e4c8b18b1b66594a72e416347c6f05496a479362ca3445498114d4e4af63cc5)
(k 7 10 0x8b2262dc15d5c4c50a9b526a9661a26d86e98617e09329d1d1862265b4598db1864baae0674dd5f5670be8de1166ac930c5061afa6ea722faaeaae0932cc6186ea722ee5fd5d58caf0c9ae21bab38b98970971e61aa47573694475935953f))))
(br 200
(k 6 9 0x1a6b18953445a82359d34a25c13d24c5b96a165675792ec2ae468e58970b91758f0a136c09e936ab8a6ace69a8e6f9aa1862da688142b18b50b513a61b2a5d8749530a95b42a49f8468a92bd6737cdd)
(br 190
(k 7 12 0xd0af634d5d30450c172369a6152574c13440e934cb917b286132699a21a215765c79c4aaf6ae9824e8594992ea3441be3e81e6d4aba4a9821672ae6f86f9829e96a019ccf91aaeaae0c5ac6a1850d572c62f6274c304eaae58cb5654186bdaba5d82c6ca9862b258cd10c12c6ae9d616226ca1885885ace30c5ed4330444c619472ce28657821646a2630ca385ec8d186b38186ab91aa1982de8a18b896d55c2f66194359d9937cdd)
(br 110
(k 5 8 0x16d3443555d0af0ca97b4bc4e44bcacaf6579865d829ae499358c47cce9b130c564b69a2574eb)
(br 106
(k 6 8 0x2345a82aed295e2c6c6af217b1b6ababa11d5e45e5a508e9422346957925c254778bd8b72bd5d34c2d42b24698d04c8f20b71f4b547579177574bb)
(br 98
(k 7 12 0x159362057aae4fc8d5e423e2ee57ac60852eeacaaeae8234af14d47c234ba8b6b7e688604ce93a30258cb2a3a11f284468274a111a538d1535951b11811bcdc8c08a95dc5644e8c99392359d5e41868f8db574d30ca9ed34a675791575741862d595034c8d675796e457432ab19868f8cf864d792bab185755955d772ec081274a109d23413a5088d1630ceaee46b6261822c215652da469a22c62a6ceaf2574eb)
(k 5 7 0x3045740d644cc1734d10609421a2305cd27413232aba8af34c608574c1344b5)))))))
(br 110
(br 195
(br 121
(k 7 11 0x23e04593e618bf55c2d63989b4fc0fe12d6b0b529417d5ed5b16d5bcb72bc47c57463d5b0b75bcaf0a48ad95eb5a7e17b286b8811a57af615ea1afa17e162578c35b55730415d3042944d97ebd82d63b95e3442944d97eb682fd131265245744f95e5b9ee30254c30d5b0beaf6ae9d60cd08130ca48932fc19a3acd116a9f858836cd116a6686848103baae59c5dc3791a2ba40afa61a3e06f04e8de2dd5b30c28cb515723e50ca72bcd3)
(br 124
(k 6 9 0x57ae65b8b697e7b86684d8af29c2844985b95e5a9a618124c604ab96a334534c08628b733412656cd35dcaf30c2d6618af03663b8d99993025c4a142cc355cdf)
(br 111
(br 97
(k 7 11 0x1671dd7d1672e22ce56d7d47c654b880a51846f22c80459dc575c1cc3044589774c2854327d7d55c043142b8aaea98286379162b64f822c628d31dc27caf60434c5bd4352415a2948b15b1bceb8224bd8de0de528698b8b7a0aebd94209eb86094308d64d8af6fc56c62c39a1608b314bdba654c9f55d6b)
(k 6 10 0x34ca995610215b5f4b11672945f4528b58ab19f295811132a6226b3b1e50826c6f08991628c27c0a312d8f25c3146f26cb10628aa16d2b423e568a1102638c522ca555d0b))
(br 117
(k 6 8 0x2deb18b78a18c5605530cbaa629a63c524674a6ae6a994e162689b615b47ccd85b46696f58d2f15d0c52863e98b14d5b57714954cc3)
(k 7 13 0x57aba6a8c085b8286558d32bc16e3e936b59aa6382925b98e136ae9b602bc692dc11615c690a315e4494a12a2e2528c5204cd0be8d2608284d510216f5ad970b71531f44d85bc302348c2508cd16aca8ab50cc70498db0c5204bf15e699862ce29c694b79815ac0d295d5ad130b5b4a5596e34cd505b94a14329c9b36cf7)))))
(br 190
(br 111
(br 97
(br 163
(k 5 6 0x11b2ae32c15ece840aae468f18ce95e47c2842848b19934a5ec8155cd3)
(k 7 11 0x2deab91a10226d6d057aaea18b380ae368ee1424580ae5091628c5a902ab9a60ad0ad15452aae08d04591adeaae60819e8f97b59c05af382d59b7342b45ec5a9cd32a50b66ab9a611f2f6b382a8a530269405195acd8ee39a654a134c60aaecca161431a61a62a885996ce819e509a6c0857ade0b6b865684d9810a56959915e04f87241885821b663798206cc6f22cad1360cf22c1c85a88914d15481284d355d6b))
(k 7 11 0x19627c34d470bf18e1432acc10a11cd366ab91d0bdace12e3624696d55c5ede13342f6b39566981952848fb3eb3830410e669a6588a555d9942c19615b2d64d95e8984d9991ee2bca314905594a2ae4d94247c2acb58518b3956cd95ea182cec7859d9f16762d1f29239a6cc272588ad66557334154c794905488d23a568c587359b50c50962ab9363362ceb5866c5890e0de469520ceb3eb39573e4af34ccf))
(br 174
(k 7 11 0x19e08906a568a39d66183dccf0af0369422b4cf0eb2dcc365c1c4e08eb0cd1133dccf5ec07116f704c32ec12a619a68581d2d4af60713a597042ce92843a585292d290213928430abb9d60d370462da51c13525257b3cc8d)
(br 181
(br 116
(k 6 9 0xc70d318e4586098621630c64d7307d524c096a1a516f50cc71842ae7c867a1604e94a6d8fa2d433c50caf1565cc55c579a6619761576a455db111b0699861cbba2f60d355d9923658dc11490d7aaecc91b694cd)
(k 7 10 0x34d570c31a6d88578b19760cd362ab857ae6604d353446c534af11b1570bacc97615e152679a6ce8a1844cb7286c08699632ce1a67c8db1cc26c34d1d2ecf70c103357b2de6095e16e19e4496f16d0af50c733dc186c0867cccb025785795219e2bccd34cf3))
(br 104
(k 6 12 0x2bc528a19b61a615e15ebba8615b47cdb3ac67433433425c7584b986d98aba865ecb105b9ee52a3e2b61ee55c7d2ce658758d324cf3)
(br 97
(k 7 11 0x2ded5999182ab847ce958d0b163067db32bc20479a3eb385dd8b10b59c19acd8c8aee74847ce088d0de579e6ab9a62ce58c15e1bdaf1020b12bcf31f2aba860b79d6ac82f67499e5bc5bd1f56c25e6bc74ae625e5dd1f58da30eb157025cf355dc51c40d33cd570970cd34d672c6a68b18b192a04088a50834d572c669495157044b82b194a668b195711b0f355c1c563294b53a595)
(k 5 7 0x1a63dc2e9596745ec1e642d7355c3e5635341f2748858cf58c59cd88382b39633e4e9654b5))))))
(br 174
(k 6 9 0x6190b0c332e42d6b16b2dc6a45fd590c3614810f30a9186cb97b0669d28580eb54d9736c58c628d330c8165430c32a408b3bae1eeb59e64685f85b93e1a63ccc302fe5bb4a65d6b2bcd5)
(br 181
(k 7 10 0x4fccd0cb1865d824c6597e19f30c5a95e6982a450ccd4fc16a5f8af0af2a4d33cc39ab884fc5ab26c28314bfa7e46c30c668772a6654d3604e91432da1af33a50cb72da14d2dc7369429415eceada50c474d36040e65b427d4329418f2fee19b72dcaf2ecf7)
(br 104
(k 6 8 0x2862dc6d8234c33ac3ac2dcf703499a699e628634c63d672c6286a4b1a069b46ce8ce8d2a9a0b73dcd5655591990528b7214618db6fd6d)
(k 7 11 0x2dea989790b0d50d26dac610b5343ac57b3a3555906d9713e479aae28e32636667ded59c42d632a6326216f6885ac6c2851ce960454c5c51d07496e6688f8e9295a32d41aa3ad1f25e1633565dd8506697eb89022de5b8605532e26d85f8af2de15753415727497044a9a669a679847d4d3ac6cccc8ab95e2ae2bc5f9a60cd2944bdb31b6b19d2ca8b69472b2126314bf0c74bc1632ecc5051d576a4d30ac99f34cf30c53ad1f68cc3))))))
(br 190
(br 102
(br 111
(k 7 13 0xa1196b385784b07e3ce6642f262c8d2db02b1e19f6648755d0b010e63d9f59d0b2ac23eb382045895a16250aae302594292366b28ee2bd870b1136abad615e47c2f6ccaaea39862d62d618d2bc2dacda3eb3b3e2b6665931470af31ab38b38cda8e8faf619f234352b696208d1949b0569473364082346526c2b44696d2c59955ccf0525875ac2848f8df828cc369cc7b0ead8684cfada10b75c79cd99656fc26d8f61c2c4284450b11959955cdb)
(br 117
(k 4 5 0x2c4d13cc16363ca736c61c5f85dd8747cc3)
(br 119
(k 6 8 0x32c8d3cc55c1a95d2d6678d104d87510e6d8508bbaae6794e15e2b6bb85ed6b67c2eead8a48bb98b366b2ad6c38678eb8cf5ac6ad471ab09508f234af1ab11a3561e8ee332114644952857755cc3)
(k 7 10 0xad2bc2a44e48113926c56a3e023c9b1dccf08d18b5e42b4c347c8b06184b87f2c433aa691a8f9a20c3ace0812bd574e4102b685b9525696a7988f88f9560d28ca4096b1572ca2555d33c5a8224d78cf23e04a9423483524492a40bba1c82841d48912c1d4b77043e43a852495205a530ce9))))
(k 6 11 0x6f8d28bf15e37c9930ce90c98bd997574c10ef1e66882886194215d142748ae9e60c319eab86191a6f98208f3ccd12b45d4116264b90e27485f9821d6196799a24e863c931962bc5ac30c20ccf55cdf2d51d))
(br 106
(k 7 12 0xa15acbf22c15e0ee3cb4a19d5e5910af15d1e4a12642dc2841e451ca112c51c772bc25cae8cd2fcc30ad2d4e9047cb95348e8970db2ec2545faba7b84c85794e30c1b65f8af57451c458b5334f307994722c32a489910cd23436ca129c5dca3861cb2ad6ae8468b5947284cd30cef)
(br 98
(k 6 8 0xb524cbf03c902579861562b25ac142bda8e619de0af1265657728e75823e618923e43e424c8f8ca1de47cc36e429a4749323ed28778b294615a61899284db)
(k 7 13 0xc12a4284550e9195cd0c10e9734c8b0a0f33046881c8c13a4950f30f33442e4508619932ba2a830ca1704e92b45745496a19d2da272e6847ca691ad285bb2203fb168f93f22c2bc6442bc8f91a5f98605796e15ec7a721712dcad2d4f316b08f8ca5b85b96a16e1a52545aca39422d4af0812fcc33a42a6538f308f94e6d853851d1f147284bf30ceb0f305894e6d851d911392864683059d15a2d632ea38ad0d451c95284c33bccd)))))))
(br 158
(br 90
(br 127
(k 6 12 0x2165b58131e17a02c65e976b2abe6682f4b70b1acaaf98e748b68187122c0a165b55b2ba789370b38b332c6ac5b4c7166b2abe6f85793f05caba4fcbb13f32c44c5986ac2a58757cc337ce7)
(br 142
(br 115
(k 6 10 0x27e2141a53758725c2be60818637ac212aba8b497ac08b085097a549a60bea86285a31612ae0c7ac6a1b225f5952ec34c50c5d06989f16660afa0b08b0b6260966a38a196713e19626ca9324df)
(k 7 15 0x285a52f459cb70a3b122dc2ecd33541aa143584cd34c302508305a5050d57585955f4b49ba7985683355f064afad791e2cc30c21669afa4dc63cb5ad21af23c0eaba830e61b566cd7d50c59abe0529866083048f2ce64aca030da30c36bc9b23c30cb352477067b4a65457d49064abeb290a2be2cccb0a1ad633c8585f54327c33cb32bcdf))
(br 102
(k 7 10 0xbea726182daca90a678da9912e209b216caaba6a81aabd95e091969354af0578ad272409a6bb8ca9611652b56d3cc33c30c8d8d3072b5861d5f2941a64798b324294294cf19216216557ca54e4324ad5b4df08d87885ba6e5798616e6382fa47842d8f2bc2ae648b757c7734c2dc0af1dcb734c2caaf852942165224bd0d316e61c2357d2bcc358ce9)
(br 137
(br 197
(k 6 8 0x1e6216788578590af0b232a508aa294dd085aae13e5784f8a9284df1630ae88b12e60aae1666f83545e8aa0b21471d4be966284b934ce7)
(br 89
(k 5 8 0x1e63c425c304af0d996361c6795f34ce70e70fe304df)
(br 80
(k 7 14 0xd30d56241a6ba8ba9aa488a50ab8a937c3749503dcd51ce4787397e1ce6fb0e0e76941866f83e8b939d75305a30df0b4b4a1ce37d753046543e8911950fa2445f25437c2bc9b0b715f1261f4e717d8765c33c6f839c97302c3b2203e9866a8f305cafa1a6b58a537d5b0ca9aa0ad9aac49813520c3b126ab2a2a8b294ae086f839cbd13914a6e8fe1ba4a83c4d51ba1866f863cb195326c3547d17273b0e07392e1f5a50df0b939d75305af)
(k 6 10 0x13e4d9ee15e7984d9ce106186568be9366f83da649be30e304e70f72b639c15e3a9930c13026557d37c7d0df07d35435439cc129c354ad1540c157cdf29417ac48f31e210a2bcdf07d0752e4e76bc8f))))
(br 97
(k 7 11 0x15e2b49c8509950a195e5bcaf8fa2be48cb59226a81964c9756044899e2ae286b785b9872fa5786997e2ae18e18e50830e47b463baca14a5eabe74824c679a62be3e857c679a62ecb939c17a0bd5d4cf3c42faaf9531675ac2cd490528c957d6515f0b12a4599960dd60c1bac3ad6579be12e34c578b38b31571bcdf0cb1f41beb08990b3304b939d6d)
(k 5 8 0x50c12334cd50d309331cc93a41aa2a8810b89613255d0a103f92e20595123574bb15d304e7))))))
(br 106
(br 177
(k 7 10 0x5dcd32f617b62ca1b2214d392335c1316918b28af9650f139d8b0e750c1a6ca8685d50d3654b90e74749961c1a66d8bd9433dc48c334638669a6458993a46a45258510b654524b899a78ad62f615f48c21691b56788699ce1ee15f34ce72e457c32aa49e266aba1762fcb785d9ba0e09a617634d7b4dc19aa48b7aca9182ed7b0bb19ab2abe74812648cbd6ac2f69b8bdb0e1a96155f5245a42d63495b5d5573c4c3)
(br 142
(k 7 11 0x55c55cc315737c2bc5858f0c2af6a49575ad371492ae3bc34c77ad61662eaab82cd47192739beaf81a663d470c1172738755bd19a312df857cc491ed1aae6f8798f7069a8e534df17a1426581a6ce975534ad95f63c62c3165d4d3674142e2975625575ad6905b89b31c264d31492ae14e30ccd09315e524d33bc2de538993dc2de5acafa9215f584ba834d0b0d336c27c57986b4aae6f84b85c8a136e264d30a187d3044c8cf8972e4df39d87)
(br 137
(br 175
(k 7 11 0x15d0a11660c335e5098b2441422ccc594e669e2698ae9760cb99155cb30b2af6322ab9420e22aed780e774d8752461d572cc574e78b129a50b521ce2b42948b13e6bc1a6678c30a522c1064d93e50b3e3320cd61d650ae982216c3aae18736ce762cdf)
(br 105
(k 7 10 0x28e789421ce67855c2855b15d51c6fcc58a1166b59e2157574e72bc0b9574f71570cd704292b595b09142c2d6a495730d7b3c41426545caba7391e0c3a1630e22c738db63d571870db63d5b0335575a433d370509b630d875acdf)
(br 91
(k 4 7 0x2f6ae8c99972f6b5a465a4f7)
(br 133
(k 6 8 0x172b2942c39be14931e788c398e16561cdf5ac078b3ac39bead8ba8e70ba9e21be73b0e0e72bc3125099f3162d663c6e8e76f4df5a557)
(br 77
(k 7 11 0x9bad66f95e1231be5098e0f748c2ec6f85d8b59becea6e4882aede8478ae9427ba6e29291982192186788e70bb18637c73839d690cd10a794f106f99a64b3a3e861d490e755c1e2348c115761c61d5b7041cec8873ad231e15e91857ad67886f89f3259d23c073a46ae95e2ae19e0bf67523574f70e711616b20c9f37ca115d0df5acb782eab59e239d572cd7b)
(k 5 8 0xdf1695ac48c6485ad5d2b6b4aca07b96f48c6756b574adb0a29202bcf16756b57439cc898755d95))))))
(k 6 10 0x3c47983ccaf3bc0f32bcef09b9925a47898eb5826cc70a49661dcd3091936123674a19a67794e19224650859434d575a4f30192bda6e5a4af3bc5342744696b246ae8bd18d5241876855d0c95a5573c4c3))))
(br 94
(br 178
(k 6 10 0x34c8e86683356b163574b7066ad62f661a460bb1a52fa669865755f3a416f17e6d8ff1775a40608fa64aee2e26258b57d5d0509a6619d618215e2e4d306082845534d390d325c5d9860c5abe758c58d32e434d81574e7)
(k 7 11 0x2ba0c3284c09ba05caba699ce898ff01823e9920a3af6d49ceae8a18509a6619d60c91bac386e80853fcbb19a748619bab58758619bac3b4a5287387b815f50d9139ceb36c2da2c4858a733c6d86d84298e22ce95ac50c3c49b0c39b13acdb0a10bf3c43c4610f16c4d312a1d6529862da1ce1ce7f89b95f1371ab57c7d3acc9073a261a51895bc624bf4dc6a55f3aca10e7057922698b698119434ad4981254f157575))
(br 102
(br 178
(br 111
(k 7 10 0xa315b2bc6088597e0b3ada608216c393f182528c92fd5f0b68753241b689831e6da262bc755a4162ab8748c957c18636d572be898c59675b57d34c5ac0a52cc89b6613966460b16af8474c33bc186b5815a618cf5ad1334d37)
(k 7 12 0x1e65ba6e748918919812d2649de056a4634ce91231a6779161de1d636c79a6e15f3a4c90e91de1fe75916ae869869834d1d1235dd9d3bc3fc6d9d65382bc7582eed295e7491a136508234ef1d291861d6b17d5dc204cf0e957c3ccaf0811d63cca134c2345f94902dceb234146609920e957cd31dc1121f42346491e7795e3a8bd80d31dc2fcaf5dd9d3bc1a63b83055f1a6509d64a819cbf0579de3a5230e913615e5b82bce93bd37294c3))
(br 82
(k 7 10 0x1962921ba578a194ec3842d571575f40dd192b6aae5255f1574dcdf0749ba1de142c394e0dd534604e930c29229a50abe4dcdf0c09d22be20454a9af48b096d16116b604e97340af987284dd18748d4d02858729c3029b9be428c2d2830c538d591b37d4d0ab98637ce9042cdf214a6855ca498674b0e1d20e9524659861de53a461717649c82dcc33a44fc57837ce93bd614dd95)
(k 7 11 0x57c3bc75ac20f12bc4586e8ef29d6b1492aeae8375772921ba1baa68c12bc3ac6094261813e649be2d61635ac8b0ef29d230ef0ef2164586794e788ae8679362ba37cef0a715e5ba6e0dd14958416e6e90a4582dc3a88d22d5d1490dd2bc28423455da530e6e9235341a6aba72618778eb0af2aec58758dd50ca725595)))
(br 110
(br 82
(k 7 10 0xc7694898c58a6885694c383026db0e7594e2ae2bc60c30b0a16b2be7494369451ceb0535952851337c534285391d229a1e858581292c68c68a68e9695cd0c4b02292c2855cdf0f415f3aca10a10f5a50758df6042b549634610b7a9231c55ca4937181292c681dce9142d29be2a875985274c3)
(br 74
(k 6 9 0x181069b022c81a6c0986b381a41a5813ac30c30c61474a1018646a26508324c3605a50c0b1a44c28475aba1ce3ac5f475a865381a62ae38b1212ea69420d2a9a578c21433ac9d30d95)
(k 7 10 0xaf61c1bec39522843245f8a144c1cec382a4509ce6f85094e75830c9d15e19237c609ce0e730d670608ad30ce902dcaf1542bc6905b98615f182738aa0ca8c0aba5b986349d62de39cc086094e8e9420f363c2b5810a698b284a706488360c51ca337c8983042c9ce3a40cb39c55284eb21585)))
(br 100
(k 7 10 0x5d44e8ca89916516715f5942be228af8c2c29be5690a1752ca1d664c8f05958337c619d2778284c30749beb586fb0ebd81495acbb3a475861c77182196b39beaf94a09334c24c304a13ac1a609b34d8729c18234ca90c132a4b857da32ecc339c95)
(k 6 10 0xdf04c8509864a9a60185751d41866f8bd96534d5f0550c31bebaa6e56810ab29be0619de2aeaf9be9b94a7486f8362be9be6985a5652ea3a8b490a2ea4e8176619ce4a81866d8618b289923c30c7d37d37294c1)))))))
(br 166
(br 106
(br 172
(br 180
(br 206
(k 6 10 0xbb81eed2b1e2365741f4898cd0cfb6a19adf8aa22662b92caae627e2361ce9fbd20cd50c4cc8d9de4f92302acef2bcf762c37c1eeae8df6d57f)
(k 7 12 0x68d7f0c595aea8bfb5a18f5cc31eb998b2ac97b4a0deb425d57f01be2f8ab916095366abb86eab42157116ea8a169455d9562c316d097518b08d9963dd8f69430c7548986e8c530cf118f2ec68c34ca104d755a5655737341be1be2ce5d97216e28622c5b9676e4ea95e7381eed9b16ab8bf839ed29953442ed330ab574af14315d34c59c7b9765c89999a17718e4886295a1a6798578d33bcc35cdb5))
(br 185
(k 7 12 0x33ad38cb26646c172699ee01eee0b4ac597f67417f32d0b0ef0f71c91a5b312a2ba216e4b3acf83ddcd077b524ab4acaaae15d6142ec788f704a9a65759f0a19ee1a6314f17259558c6940dd7255d61431ea48695b92542845fcc7ac665c50d497241863dd636cc0c53c4af1763dd2f6557b0bd9a614330c694ae9a6778ae8bd9560ab574999767380ab2e5a5324f70c51952bc654c33c575)
(k 7 12 0x1750b3b926cd7b0dcb2a2f66f8ab89f2f66fcb3ad615634a2ced0b3aae95e0caaf65dd4933a2f6ab98615d6d455caeb3a668574d317b0c91672e4bb39c57468c5fc55abada9853c41ced382845595b5242ace72aebd9beaf8ba8f71491ceb185795f0d795ebf84a9cebd8654b3af6033a579e2858c56557f55d23)))
(br 177
(br 120
(k 6 10 0x2d663c574caa462665ac57c53724ad8b985fa9219630a61d492e612648c2bca494b0091637a25eca8b994929461d231495aca1057b2a6ac30ecaaae25e0a54bd955cd6730c31a645b503e93614a858d3654cd)
(k 7 11 0xc39a61952ecdd0af8afae66185cc91986db85955f05baee0b72555f5cd5d09795f36e6195d31c25e6186d86196e6985b9921ba3247256b2baaf9232ec64409565497986648649872d65755f1870abb2a5956b48ccd3a461c29c5a4c3a665c8614c912325423e5cb0eae85b95d09987a266d49672e4bb39c12317e5b8d30d314dc915d2e65a49506e96e2ba69a3a0972dc6985dad215d34d232e4f7))
(br 142
(br 180
(k 6 9 0x1663142ec66b160cd6dd9d0cd61c1a622ccd0d319a7982dcbb3dd6b16b0254a1334ef30c18ad2839d95584342c59a57355d0d3069a8e19ab5b3a38218a62cbfb3aab8648b39720c534c9139cdf)
(k 7 11 0xb3b6e4b8ad82bd9d2ae2156b69455cdf1572ba0db2f659d4337ce761c5742ba6496e3343dc30c7b9ba39cbb0d2866b0e53834a4599a2ed6b0b58ee3cc5f8284cd3bcc31772f639c798342d2b0e5f86285ada9284ef574d35cc1865d827d492ae638c88ae95715d2857b34c12e186668b9aba699de1767385ecab30e55c324e737d5f))
(br 137
(br 180
(k 7 14 0xf10f134462d332d63662ae6d96b37c1be1cee48a616739c59cf16743dcab0f10df3922985d85f8e737c5acb39e22ca2ba5ec9b05fafe2750b0f72dc3d0c79a61be738a6ce8858bb96734cab245bd0ae9a62ec14c5ac6937cb90f3057af60cb22cd33c40695acd337ccd18f35e33e23631e57bb65759d0bbb3ab081be50ba63662adaf05519aceb2216b09f65daf1be5dc2e669b1ec5822d9f0f117233c579a204fb3e789860c5324df59d95)
(br 175
(k 6 9 0x1beba832cd30574b934c6faeacf85d8594b9b465ac2555d34c6ccdf5ec142699650f11beba832278a363120cd6c59134c1bed9aea348574d325557)
(br 185
(k 6 14 0x6559d2b619631c55cc497b2ecc50c70429ba176649ee5b93e2462ba59474bf233aca80a507e21c692b6788e755d0b1671922ba5ecdd1ce5b8ca8bb18e6285ad5728e2d6c79a65782dc3c4d32843c4488a5314bf)
(k 7 10 0x5ad5d0c51a6ba85fd6b0d9b722feceacebd834d7710b1572ce69aea0c35dc42d671b156c6cccead6bd855cdf39d911670c35d41a6ae9ee1765746cc32a699672542d6cfab6ba81eec4ababfaae0d363cad82ed650574cf34c37aae9952bd9d59c0e92ec66b3a6cc6fcc797f655575ed23))))
(k 6 10 0x2f615e7795f18728657c266b49e61692bc8d9de648254ad95e2fcaf9330c9147192b49333cc28e15e12a50992619de698d898d19528e07d2bcc95a42b6649732ae2f615ec386998755ca7644f1)))))
(br 98
(br 145
(k 7 11 0x19d1de39d8b5a430d7515918f6fc39ca10cf1ceb3830cef1ba6686e8e91ce5d85e8e919d39cac96d34d7b02bcd167c30d950d339c5ace90bab6a1fc5fd9d1730bb5fce75641a530caf0ba986b38344af3343440bb624bdb3a619ceb6aae0cfaceab8ab8e71de6983c4af3341d2639fec38654b5830d956cc3358715d30aad9e218f34c5747f050952574574bb25459c2bcd361ce70334c361c5956b3a563)
(br 180
(br 120
(br 102
(k 5 8 0x16b65431c409563fc61c1622059d2846acb19961422c44095e6182c4a70af30ccf)
(br 179
(k 6 10 0x1be57439c39cdf2ba89811b6d4b32ba61c39c57b2a68828d8f37cff0deb6a17738aceaba19d5b58716d0ac9162fd9d654c3)
(br 80
(k 6 9 0xb11a50ff18662c6fc3fd73675951542743fc7f25e2660e71fcdf0b41861865eb4a654550dfafe2e625e65d00b16d28b9b2aceab2061aea5e8738c58575976f45fde52343fc574eb2f42359567491)
(k 7 10 0x6f4c083d2b9b3aac85ccff1a62bd6d05e85e8af30eb69862e60fa739d6da839ceb1fe10ac582157b5b5950c09955cc15e6189784bcaf30c316de98132a739d60e762c6d4caae67fb7e3a839cb32865cc576010999ce89824d6d2b214765c97b7e75851cab16d61c58d2f30c8b))))
(br 110
(br 202
(k 7 10 0x61a3e40827e45b3a5086f9921ce5485d8d31ce27e4bceb1be06f9d64286f99a2eba62ae2a4588bb11d39c22631c850af334df27c54c7596304eb12b3859c8513f2c64cc6fb1e6256d09f96325e668e70c7b3a75ae6658284cd089ace1592f07593a15e32c5099acb8668548b199242b6a02a67437c855b57b)
(k 7 14 0xdf09d2feac86f83c8522756d040952284ae99a13a335ad069ab25b5a100df44c758ea3c90a2742280eb0ba3c8524289d19af49cd0bd192aeb020998df3da7590a2baac827d1f2ae13627c5599633a54845829057852ce96266b6a19a4cc3356b11d186738af84fce71869995d3ac3342f6618e71e432463c5654767430db314c39c7f37da5))
(br 115
(br 93
(k 6 9 0x2862f69782dcf958c5dc2b24a8ab57c5d42ac9793aca98637e60cab8ce833ada32ab9b1e0bf74c2ddb95dd330215e50f2ce87f37c1b62289989533a3c85b96724d5d)
(br 111
(k 6 11 0x8b6f463dab65c5746fc238a10c92a42b1671a616734c45b7a6ad971533025fc6958f1e4186368284dfb4a2b2ae8857946945fdbf14259c7909d9d17511322c7f0c3030c6f3246d8ff65c2ce7f91d1e587)
(br 105
(k 6 11 0x998acaba3c851d7315f2a6c59c1057116ce85c91d19d5660128462c5dc2b05493930e619332ba3c812a61cc31cc565391c912a61ca965dbf1330af9b651cc33e43445746547130d67)
(k 7 10 0x15d244148c39331e432acb97312f62ce08a98caae650d9d09533a61c34aaca662b2aec025089f98712f34618325d8730c694198d28d28f231e42b729985fc9332eae96e046916d286543a857b4a6885f8c3ba632d332144ccbf8ceae69c815e649a217e32d3300aa8e3fc6498654822997575bf))))
(br 95
(k 6 10 0x18724cc30254c334caf02044bd7330ca1334ef0db1164cc36ca70428ea6fc669a225e2ca2685195938212a61d732844e43a88b1425784bd3913a2a4bd30ceb08519236c59cc302d6df84e61b0e1fcdf)
(br 100
(k 7 9 0x619421422dcbb0ca96d34425e70caf30c63c2a442870d97575bf1d40ff14d3315d17370c2757530ca10970cb1bc17ade8cb1f45fc1f49332eae8674b292e0bb1f4790b99024e9865b9d62ae1868f8c798707914caf0578c311cd79eb1d465c5c842ab2508c797559cdf)
(k 7 11 0x16515f30c16529c689b61bf2bc51d1f0b2b0e3021264792aaf98675816562c589426d85c8cd33c0810e2bb8f919a57861cb69f2498af97728628e5dd73284c33bc17514d590cd0afa26509b60cd2044686695a1e423428597057b663c8a61fccf00c9220da568b39812f63c8a38b3b662ce15850b2e0a16cc7914c5b58730cdf))))))
(br 195
(br 120
(k 6 11 0x2ceca86fd815b417a17adf85789322c50986181324bf8d098f0eadf8498dfb1e458a139ceb1853620e7615810c0b3a5b4ca837caf614574756fc2eadc8b998eb38186c09be509fe3025b4cd)
(br 110
(k 7 11 0x14e698739bed2828c7913a3a41811e56d37cc31810c0c0a3026549d0ce9815b5a515f5740e72fd7374c731952da6046145b5958745b4724c0b2a302c293a16e22c2daad95f11da50c0abeaeb4e053b067386f87913a574c35eceb0b6a3e1b65486746558147c57962284cd)
(br 115
(br 111
(k 5 8 0xc902a49b15e6982a4c930d1d0b32be2bea18285950c962d533ac3065985096730cff)
(k 7 12 0x3c8db18113264829c6d13a11f3255d0fd99232ad0986b18128549812745b40aa39897595a515f5751d05b45b45d69c6056515d3362c2c1af6428325a90dcbb25b857da928458cb98605eb15d6a5a717f6f45d1970a160d7b1810b71fd6525c1427f84c9921922845d2a410a275c91656dc2846488d694ae8d28bf8c91b61dcb7142128302b69614fca19536f416d1a5604792dc8b1cceb))
(k 7 10 0x1834742bc24cb71f49982a66db5268847ca307312e5b98615e30cd48a10af08e9531f4852dc251a50ba8e6e997b8040af4742ee61ac67486d8b58648cd5dcc33bc0779863442842569cc79b6759a619a23e23e1cda72f6153604aeaca758df1c91a9694ae8b28c2aba0b724c50986c08ab8a137cc9037d6d30c30c1264b9d237d1d036c655948f8a133415369cb29b60e65ec3356530ceb34d5f))))
(br 185
(br 120
(br 202
(k 6 8 0x5587794a668998a7085344ff05659d44c2b2ce9d61a22ce468758ab1d4ff39c17e758ff08d10a10a574756fc3456732458c3bd5709d59c3bc7fb663860dd2bc59c9d09d9d0bdb62558ac87047d16762d634bcc3)
(k 7 11 0xa522c50b020cd25e7bc75b02e08c48b5b025659d07fa661a6618d10c322c15e6199ab68345571d16241ce30c8b0c33356d05fd596755d6d430c89a01069986508acb6a5b5750738eb0a13fd3316d0dd146c084e85514a5b5c1097b025b5ab30d85))
(br 105
(br 115
(k 6 9 0x3022743257515969447d5d147133126ac95613a34e9989c9a234e5949519f2adf50ae8564b9614a10aeb0a13aca9922ba1424c8508a93245ec6d0c92f5a572461430264985274564235c1356d2867d595759d)
(k 7 10 0x8985b47930c4e84099a1866d8132499920d28ea334d12ba6d85f867d7747c17ead85e8a11324aabe619d60c95743253311f1472d6579867480e657c931566483ac931426d84e5570abaee57833e55c7756c67cab92a498bd8eb15f10c334b11575dca130cef))
(br 110
(k 6 10 0xd291a9995d16b47489855cbd95e5746549d30c6941c9302659621b654b2a3a4cd18e19a0a939c8b0c096e1952144e89fb4a73a663561546688f85db0a4e9862f61c933acab2e1857255f574eb)
(br 115
(k 7 10 0x25c579922ba614a113f6945dc32cd3a660c95d4d11331a5575c91fc1cc574af9a569c694b0aca13f74c1a93fd8169cb2bea09d324614a1724950bd8bdbc257869499b025ecaeb56046b4a68a7ece855c758ab0eb2c6e499d57432a468508350b0a7e469fe0af5dc6758f3ac2ae50972998264790ca8b93fc4bcdb0bd564a11ab1721dcc91ab2ba1633fcac8da2748d30cbb)
(k 7 12 0x334e905eb4a30cae9d60c32842bcd116313f5ac4c9330b38da619d211a51c2c4bb96e05890a2ea24b521523a9a215e0976549d15b2bebd8255028da12a6149d58c57d7530c65cd28b2abe1772a68d8bbac62be66c34ad3aee54c7f0a9a3658c95724ce86957756d5d3acc9)))))
(br 175
(br 174
(k 6 10 0x58d1f0b19923758161423e1bac0b0a0d3604d29652ce18e35675afeef8fe1d66a4b3839cc09d6bf8c097f03758b605a90dd14247cb285ecd339d8582c23e19237581615c92541a6bd87896746cab)
(br 181
(k 6 9 0x1ba3c49f83685093a142669a6c085b41be4fab6c081cc6597b604d305cb029fb4a09f33c5c9c327e196bd865ac6c286983c4c333c39a508c92e575)
(br 111
(k 7 13 0xab98165c638c29816c4186b6965165214192c097b16d6acba8d332c30ac08bab461a5604bab9a50b6617b0cd604d30a9836d9b34c50dab6045646783a8a136c7faeafa8595750ee09cb9ac09422ea34ccb6cc7f01a6ff99b32e6e9a5352614272d28e9aeae6b02085142c0aca066b0261819ac0986d58618b3992ba8d332d5b)
(k 7 12 0x55cef06492a2ace734c0d392a6487f91a738dd2ec36c5b89517e12a698d481b5811d413a4b96e648d595337430abd91a758615813c41d6ba8d582ace72ec594d35ec196c2847cb2b0ad9847ceb4bc176c292ab18b689555da3078aea2ea19a6985948d4fda50bdbc21923bc7885ecd339da56fc6a48e8cd6c4d1))))
(k 7 10 0xcf14cad8b39a213eb58ceaba0abc06518574a12ce6785ed676545ec4583755759d6d30c2f6578ad8b5b7e3a8738c32841b16ad7519d5ed6744c6fc2f6ac96d2ba7382b650aee619d6065ab2558a50cb055af62b6ab95e6182bcc333ccd))))))
(br 102
(br 178
(br 145
(k 4 6 0x1a668832262d6d61cef0b195722c18758ca130ce9)
(br 105
(k 7 9 0x3023165dc61d916d460437c619d23bcad1a316761d6d06498616e758ef25430eb5847cf33441b6758ef29c5b45683bd9d2da322568aa07491a5b96b11f3249530d730d98ab31a56836c5534ada8bb86f8eb54c61d6b6740ea1e64ab3a58c56ae633a2b42b4750cabc23bc61db515a3287782dcc33ac9564569)
(k 6 10 0x2cc528b73fc618e91de14a6f815ec58619427787f8b73ac30cdf5a46045387591b2c6618618604851812851b1814fcdf077b0e1636c55d14e0eb15ec3875ac661ae60c33ac3ac9f86195e778df5a4c9)))
(br 82
(br 202
(br 145
(k 5 7 0x16310b61c5ecab9633441d2ab827cdd2846587795e61855c33d7b0b35b4f11873bca7)
(k 7 12 0x7484a877ada618a715727e061a86e4861b6675825eb19867485cd7b0d126637c4cc9d10b1d62f6b6916d582acdf46c25e618116e098674ac6be85791f2ce62c2ae85869d1f30cdf0af062caf4ccf35dc2bc46ac614358430d63040a3eb69d6c39ba0b1aae858b18b32ce0e8a49e50cf26c33cef0a10d12bd0b19415e4bcc30c333c186509362e618631d5742cdd1570abb8259832242aae1a5644af62c55d675b4f1))
(br 210
(br 104
(k 5 7 0x27e3bc6f9230ac85eabeda8c583396b2cc5ed435b4f10af18710a2bd4315947cdd)
(br 48
(k 6 8 0x778df08d93f37c27eb6ae664861cef48c5643287054905997ac8ada7885785b4b990a0df14eb695ea1830eb69be8f81bead94910b6a58113f17f61d91284dd)
(k 7 9 0x112a48afb526e8b59590dd6042b2e489555c0dd6a55f61d7d1770604bb9bac3ad60df4fc0dd29c6f872c3abec886f84cc6f9122a4dd18748c1be57992b686f822c9116d204f118748c6444284695219e37c61cc309fa16999026e8214dd1220dd4cc81061d6b2bec89d20df374a97a445)))
(k 7 12 0x166448c90b1afa16d80ca99ab61cc30c90b6b0e6e9be1d21d26e8f14cc2c43c48d878ac61522c4a9b0e61861cdd37c3a45fc488b69027a4f14cc45078ac611f5f4c888fc0611f375ab2a60c91546a56d29d870be987374df0779e2375331842ce2be10b61d911875f51f37402bcb331c61aae858ef3c4d1)))
(br 74
(br 210
(k 7 12 0x5ccc30a10af191284c30b7191234d15dcd306488555c03588f5dcc334c565232bc159102619a61861f4c9284ef028d7730caf93f15f02dcaf0b757c2bac3afa61aee6985ea4674861969016e4f8535cd33186648102508bd30cd33ac28423417b2dd6b3e4af0579a615e61814261850a665785782bc89142618d134cf3047cc334c0c35ac4ccb7234af3a5770142619026993f56404f8fa999920d3284c33acdd)
(br 110
(k 7 12 0x2d25cc23e5bb2e5ec2c2a4a8630e15ebd8d4b1a0af4cc53ad2322634645696dc3ac33c457b415e5b97b216ae8b4833cd3575f90e42bc0f32bc8f9a60af3cc2bc8b50c2850b30c3ac2ba408748d2a487495e2c68f96e2a8575ab236352b18508af17b6dcae8349d9057bc20f30addb675915a49185ecaf1a211f2ac810c30bd8ab2bcf3284450d8853b6e349611771d2a48ca468a392319e2dc15ebb913234648eb0b73e4a9)
(k 7 13 0x1bf2e6186c8942778c791f1de26630c23ea19d210a77ae6648bb851d7711417b2357711f8645f11f0c332250b2e23e75831ec894255cef022cc33a40b72fc7798611a689e616e11f344f319430c28e619e622ae61f242c19e5786191322c2bc11257986344f30c32b277879879a3e7591a0c33bc2bc458324a130cf31542bc2bcc31a2192778eb2a57d34c2ae6884583fc46942619d23bd23)))
(k 7 12 0x11a16e758df07fb16284ef0ef0b69de3e85b5871562bcdf15d18718717677a66b999216e2ba344f304bcb7224f90b70649d6266d593a1f20ab33cdf2bc564324eb0db192b6a7e1b63e5635a427c6d8c90df2ee5b4ab053872694b761cdd0af0a77946e855db11735a59d0cf26c1a2798cf0bf0d13cc7f0cf26d6d0cf3bc5cc558cf0d156430ece96d5ad0b3c41a278831d873bd23))))
(br 110
(br 194
(br 82
(k 7 13 0x33c61ca71be4cc216c68458af9426d42be5098725ec68f2093162d5856cdf33c5508d274c311b07898623ed19be0c30ee33d815ac13a61b0f1088e8649d614252462c8f9d611a26cdf30c610c09871811a161c557541868f8e92745642544746acc36cc3a250ab6c082851d0a13ad87695cd0f115230e1d6b18aa16e1427591321429c47cc327595)
(br 74
(k 7 10 0x588e71630c70e722d5d0e70d30b2c58579d20e762d7d4cd1318131a1870b2c58ea98d284a747458c3cd870565a52dc69a660a139c2f657c6f3255d3ac11a694790348c228c9d08e9423cc2462a91d15a749a605558c8e98e2e639c30e508e917e30e9796e27267c5f8a3a3e6995f3acc3)
(br 66
(k 6 8 0xb68b75cc5752317b08b0cf2b58b039c8b57439cdf59d130a1062ca91ac5094e167324549be8e8bd836c9d1761be26cc962c1be648a947c57c57c5755932a2a91d284eb)
(k 7 9 0x6f95e0df5b48986fa3a0ce95eacaba5682bc648c596713947cc3154b10574690aa15d34cb1ab2618565a50615742b2d28c49591892bed4aba2a9d61860c38c261b4a8e94206388b57439d3344c5b423e5f8c729c31c57cc9574eb02c6caab2788c70d33162ba8f8408c7284eb30c9d))))
(br 82
(br 202
(k 6 10 0x469921e26785cd7b05499236c27c6fa16aba260292c3b4ab6823ed2b0e2a9be2ae524b68c385fac6858275570a15249b3c4c305f9a217e15361ca736c50c694d11be64811f25c6f8508c22758750c4bcb730ceb)
(k 7 11 0x2ceb68b185488f8c2c3b121be61cb39611613cabe86f83c46f986c3b122abaa342644850759523c463c8f9be23e5cda30c79734758718f2e699b1a18737c2acbd8d5b0ea18788df62c1be1be2a885067a867895eac811ac786fa363dc56dab5ec6a46cd6d0d49d2285910df6255744c0c322cdf0f75cc1815acf70c337d874745ec4591b09fb46688df06ad7d3cc61a6617b3a45ed5f1910df67c5ec6fa8662d6d030d816ac7498b585873ada5))
(br 202
(br 74
(k 7 11 0x588e70c709d2ec2f639c9d564c30cf1670c7ae6498af2dc30cbb05ccb73a4c70af0cf284d344c2a46045a4a71541840e70ca5dae60a134c63b0e54b1a0c39525390a8e85089f8b11a22fcf313311f2fc2bcd139c65ca18bdaba152689920d20d2508634d292e23eae8aa23e67c9d30ceb)
(k 7 13 0x2842344f8e73242dc0af1f4b73242bc192ce8fa176c5868ace4e82f6b4857ae61812bab987cad23eb3a15d6fc7cb161612d2ae83cc738d2688739beb39520df15415ece8fa50a26055b0e6f8b38f91161432ecb498729c4fd08826cc961cdf2a42eca14740692fc738db27431650ce71b62865b95217614e5b9422661524cc316284a966d7314305fbbe3f8c5b661a22a66fb3ab487386f8aa4742dc7d0f32ee54c4717b66d87324eb))
(k 6 9 0xe91422ba5ec7d0192b4b5699830cd35ad810a3ac2152ae8574186c5abe508186afb163eb5201f5693253305e8c261b027583acd30bd2bd59))))
(br 115
(k 7 10 0x1926140c9194d3176ba8ae8a1b0e15d11c329a62ec0a161c9710a30eae8142c392e2beae9a60ab574bb594bd0a915d1a213a619920afaba1751e44e986649760990469d2619722f41951cc4d94e17557cc332416361d95152574d134c95)
(br 105
(k 6 10 0x3a40c96146507496e191344752b42ba7597aba837c28465324192ae8aeae6748574eb2f5650575752f4648f30a13bc30c28477aba748508d104c942648284c91652f4eb1811752d65d86a4c9574e957c30c648bd5a495)
(k 7 10 0x17a574d13ac294df0df17ab485745e86055d25412aae8c32ece90b71a20c09264a9860c09d262c95574eb1652ce6f82d6529b6095574619d22d60ef2555d1b67b85b8528953442be1dc152c39424a98617b2be4aaba75ae61b612a0ba9424a9867580a3215bf594df5a4c9)))))))
(br 142
(br 161
(br 115
(br 182
(k 7 10 0xc93743225eaea0df27c58da70b1b2ab98b195f13e0d357cb1b4e34abdb0e628156c38e62bc2e42e5c93064b81876d4c0abe39811cf90c91b4a934c16e6283129fabed18b08abae6645952ec0bb6ad5f2ae19b34c5db1e2be648bd857830d6134c60aae0c337430d6161d7d37cb5)
(br 172
(k 4 5 0xb18abb4a2f2ba81aabaaf2b997d)
(k 7 11 0x2d45db2ab986246096abe81bac08cc9875f4b557c2ec63cc3b2ab18ea8c786fbae6ad871572c62ae58dd51633265b830cdf1ab17269b0e1bd356ab97b0619bec3b8a5a86ad8706fb22c69aa1a60344d32d57d55c4bcc7863cb536e605911930979765aafab18c99810c910a326629d61aa1ab30cb537d8765419163db71910eb64cd10645b73024a986187324c89be193095604d3063d73654bc9a32ec61c2cc350ab19461c7d37cb55d561)))
(br 110
(br 182
(k 5 8 0x6483acc6b0e15e6f860471694a50d31612f40cf24c579a6798579be5a85e9730df61cc5)
(k 7 13 0x34a0df5ad950b5b2ab98b999f57c2d627eb9b2a0e916aafb4ac08b18748d557d8d0748b56945ad955f41bec3861d8d354356628c3b1a0df2bd7d71419a355870df1871be52b1a1860cf2bcdf0af2d57d6d41d6b18d30f318d10a7595e0b71aa2d4354695243ac6f90a25e4982dceb1be19a7995ec38c685799a0cf1e64986f95e5aafacaac20df694b98694a55f559))
(br 105
(k 7 12 0xa48ee5a86fb1a1493545ab4a3222d5750344b50f325595036d871aace8324c531ada8644ef0b52bd950c91956445aaeab08694baaf25ad5905eb2217b3bc7598a2d56d5cc1861e66895915715e1d2a4b2a4a82bd570a39562923b833d612bcdf2d57d)
(k 6 11 0x14a63c186d9afa18a3056d10a30234a3456d19a0c11dd7d5240c39862d6c094931c5ac68976778618d13ac5b44280ee5aafaa49be05d86295eb09861b630c344ca96b2ecef0508af30c2ea5e8af344eb5ccc9))))
(br 163
(br 180
(br 111
(k 7 11 0x32a58af2699aa16642837485054ace18634cb32d432659c9f99234cc532c0b326c699aa1ba5a8304b31a6114304305ab09b1fd971850fe30434a214b367479314e705f83d862b3673817b22cb398a73b665985a8ef15219a34a2985eca374c244458536ccc530c1566757b0ab5acd30629ce0d518a738e25d439d8f60caf)
(br 174
(k 6 9 0x157354192ab8f7062b0215b3155734cef056cb098a5e8312b098ac09d62ae1820d2afe614b0982629d61856245dd6134ce7)
(br 181
(k 5 8 0x698698f736c6143543e816ed29952d4a13dcdd06199a17b29c5ecc334cef)
(k 7 12 0x1aa3343541ce398ceaf6629a600b721c4d9ee508c537473b4a5a8354ef0e734c2ea3746692a17330ac485bc4967432d61314eb0c519d18a77817b674d33bccd042b3a334584ce98a7594e14214259cdd0c539cb565434c19319a6a9a67786282fc85334eb0675a5326628136c99aa19d6944e98a699ce0629ce2f6354ef34c1611fc5ecb7b3a629d65383bc739a605ecb78de2c59d185584c53acc30e72d579))))
(br 174
(br 175
(k 6 8 0x2f62f6d18c597b26cd30c117b34ce902555734cef069b921831a6a48e72ac2d465861aae39cc137c3064288998326ceb)
(k 7 12 0x5ecf70c498a192ba9d630a1d24a8060956c99367b83257b34cd50bc9be5aa920d2afe189166bfb8664c5fcc9af6758624c9afe326bd9be05ab26bb8654c99897045eaf6699ce0cd2845a818a69869b26778758df65cbd992c085a85ab020ad5d469c6fccfaf62eac48eb061aae7792a1962bcb534c067d8b5ecd325412a15e688c134cb539d7d))
(br 172
(k 6 10 0x18a355a50d319a18134cc368c5d43025ed852eaaf8196af94abe9be1be1be1d637d7507bb4ab7a6e07597aba8ce870467b02778df314694334c984c9ee509aa6985ecc50675a531433ad29aa698df39d79)
(br 176
(k 7 11 0x648dd2e61892d57d01be629de9b88dabec2834dbf034c95324668c53bc16a6fc2d57337589654030daf3bcd36540df0bc9ceda96ac4afaab830d3704bd954dd892beb7863d730d11be0c89a64ab2a5e4ef0b798637c2f40e76ccdf2d57957d75)
(k 7 9 0x655c30d364c6956f07b87f9bed28d28dd6157b5ac5e40dd4fd6b095366abb2a069a7eb5b0ab983ad9f1af2b6c49810df0df34abd97f0df33d8557c694ad95f15f19530ab5af634a30aafade1d265c528304df0c139cb555d7d)))))
(br 164
(br 175
(br 116
(k 7 10 0x648cd0df17ec686f8bb0bb1be188668df04dafa648334c33757b0374cd176618649be4fb4a0dcb6a0c32edc56342ec638cd694d50be88569434d5d1be1a617634add9861a608b254c15746f99e34e166bdafec28698372b199abc8d28294c917a31a5099a618d28d2b62182c482345096e325631b15dd5d0634a55f4192ec8c118d294cd37d65)
(br 111
(k 6 11 0x182c1b4ad485a9655f41a66a8490d10b514a60afa1561aa594c133417d116528be96a608b299a355c123c33e5a8459aa18161c2b46a95666af20b53542d42d4c15f43548b0b5334b3)
(k 7 10 0xc930c5d85946a98666817b2847719e6a9a6778648e08e29896ac61d7f6945fd850cd179382166bf9532fc1425e9a615d6bc575c1325653ac1aac68dd0a917f25d570b512e2a53f15d1655fceb15d2f23da468304b515d355c10d50c92d4cf34c192374b5179354468142d186aaee1aa4d8dd2d5c115d1665e4cf2ece7)))
(br 185
(br 188
(k 6 9 0x5e8d11aa074b4a5b97b0a13bccd05e8284ad335650d12d427e3997b1ee32657422ccd3cc0c317ca13bcd534c2f4166698d12d4654654bb354e7)
(br 116
(k 6 9 0x2dc759920b7324d30db1aa39c2ee5b87593232a5947d3242546c56534d5d0cd16e0bb3bc34a7b96e648694b73740a13549911322cd35ac3348582846499a77858cc11893ac5bcbb2dc2fc354ef34cc3)
(k 7 11 0xa51aa7782d4cb0eb344e705ab122b25ada53742f6624c6aca3b2355a501f55d354c4b2a1aa0ef5dcc91a61d91ab625a5165615870798c39bad2ad60dd132ec9890cd15d34cd5655d306a9de3ac16561cae9827385e85ad5d3546182bce72d4d31a50c4b2a5a8c48d530cdd6bca106d9522dc0952a4eb32469858d9539c16e758d30b29bf3442d5952ba73b5e1e632a758324b515d354e7704b3)))
(br 190
(br 110
(k 5 7 0x34a3a45bc5394216b6549505ac669d2d294a05fcd29953cd6b284b5)
(k 7 10 0x1d2b78638eb06fad61e6ab952cb814a6d8528b537cc10b73458905bccd5942cab781e674b4aab94a7780ad30d653340a5594c93ac34a382478b329430c6796a6f84a819ab2b0e34ab594a74af61d20ae942c383bd5b0ef5ad7b0c3ab6056b82c3ad666aca039aca334a115b3ac56cb59d24a855daf0bdab655d8f085aae186b59be5a9a63260b55757b02c2699a21be0cf34d5d304b555ce7))
(br 195
(br 115
(k 5 6 0x3262f434cb50699aa19563cb555c30c614b29d60bbabacf98f34d63)
(br 110
(k 6 8 0xcab12b5b4a085654c285b86f9a66a82dda51f59d01eec4ad6d2834ac4ad6312b1b2a0f75ad852840cd6542dd8522c14ad2833495654c298637ce9)
(br 116
(k 6 8 0x694c30a516b35619aca9aa0c72b41426199ab29de1862ee33a5095a19d284ca92a1866a9a61a529434cd508d18619ad28568668ca2555d0c32ee58d6f594b7)
(k 7 11 0x654d48d2b460c90c49363bcd51f43ac3547d16b3bc3246a9360c48d56d49b68c6518906ab2e3e942e08694a916e2b437c37cd526c2ba6a9de1aa2ca35419ab28ca4d9530b59aa19a1ee6a93616e2d4334468d2306579a2ca91e3120d33dc2d6ae9de6a942d78654850bd0ef0ef10a6483bdd110a5099ab2819ab29d64a8b59613559d0db0ce85095ab299a06f91a2d565344574c29a535579))))
(br 105
(k 7 9 0xdd0c7ad60f758da70c90b75ad7b3542babd8b5b0a17774c31eb59ee2ee5ada70b59ba6e57b6549506bd5d1763356316b06199a648d28eb1ce5baf6b2826ccb8ca16ed78b29891a5604a10e72cc5ac2ca73b660df5acab5e4b5)
(br 119
(k 5 7 0xb58df334c28508d119217b30c4fd83335650df1655e45eccc9850cd6956b29460c498639e630cd5)
(br 189
(k 6 12 0xc90cd37c2ece70dd6142c66eb2a1a219a748e71bad2819327c7f8c35ac0cd27c7fad6c19be0b1b065d9ce0c939ceb26c694142648dd6143246eb2a5482de619d20c32ece70c93acb7)
(k 7 12 0x7b942b29b61b616a6f9822f22ba508b58651424f86096a6a8b58ca8fa2d6509ba12a06ead6d294a32a5a8050ac65add333a4a86f8dd2d59516b33a5e58565ca916b0374bb3a4d982d55d305630b52cab789f89f99a0b7aca7498e30a0a158d9516f594eb65c0933ccc9ad616b3cd6f694b7))))))))
(br 159
(br 172
(k 7 11 0x2feb297568c0d2ae2629ce6f86146056518ad986e9e1062de934dcb694382c086a8669dd0d5695d70d57059d3bd6b0ab9dd382778468798db285970d506aad66982ca77ad65b8ab8cf8ef15b3063b8a3674c5695790dd0779a60c2942799ba458316699ee1a67794e0e70629ced99660e768c315cd60c18a7397b065b0a62d6b34cdf5a41573bc758e734434c604eb06a97673af20a50e6658739660c539cd337d5f)
(br 182
(k 7 10 0x674594374c55ccb485a8ce9791be1ce5ab1e0df63c1a6858db1e66e83ccc10c534ce761c3cc1bad29955ad7355c192698649d61d66e8c498b1a230634d870d298a1632f468cc52ec63cd35e4e705599639c5e4830e72cc192102324c539cd337d5f)
(br 178
(k 7 12 0x3a4c88799a60669425e4b55a40669562ece91b61a5264d35ac19a5096a1893142d4b1af268a6e1a616336c6cce70604f2b66699e69b8bf837d7f70437d9d0af2c6bcad2ab85d874874bb633431ec18c79a6c0af20738eb6058304d8c8b66c09a6c380cd234bd192758e73443ac18e7f9561ced98d99661926ccd337d5f)
(k 7 10 0x698dd06eb4a3ead6062ad66e96a0db37c1bec7866ad6e2836c599be37a1de66866bcab59aa10b5acbcaea0db37cbc85ccdb0bc9aa2f25a9e6b5b4a18962c31e5aca71a337d9d1a531ebcb2aab82ece71be1db67cc8aea1ce5ac644df1815e5a51790cb1ce538df6155f))))
(br 172
(br 98
(k 7 10 0xa130d570af0db55cbb0a331c574c98de96555cd33bc55c5d8688b19815e469c69d93574d339c2dece985073153585811a21c533ac096f5e45c4255c50d3ae6594c1574eb046af227c2feab96f0b798242aca09f32613e5948b55ce709f04f96660cc12bcdf)
(k 7 11 0xab94a17955cb7aca0af694beaea2ca0a13ac950af142529920c33322bd653342ae638df0ab3dcd50142ae9793ad6316516565c595a55bcb70ab9de1790d555cbb39c17967da73ac18b44c9f1ce6fabe09d0f72f5750af8ae8d11740f339d5d69d7525467c5e4c799755c142bc8a71be0a15e453ba62e8c996369c63cb98b58bb18b5746faae7b9aa18f2b62bab99d60d9b0219abcb2e0df54c6bd6b62c674bc8bc9a2c7aae1ce6bd63594d3))
(br 171
(br 178
(br 119
(k 6 8 0x16b16b0c5abe63de334c146c584585dad657cc368c31c30ccd3cc050916669861d75e4c383b0578a1335c134db3)
(k 7 12 0x6f98219e18626cb59be31e26ce75ec18ebc8c31ce039db322d992ea186609beaf836c36630da52fc468c93a42a64d8c398603c8ea334db214579be08b37c63cbb39cc50605cd82461c6aca9b6ad795b18f58431ec3af219e32e6f85f59757c17d1b6bcb2e1dbea0a10eace86504c86a0bf3cc652d4132748ce8af37c63ce7315c10c5aa615a3344bb1e518574e72f4d3))
(br 180
(k 7 12 0x312063d8b704d32bebe857c778e7714624a998f1530a71be2e89f37ae2b3a628d08e2b1237a1bd37cc5037c476f437cf734c37a7156b3bd9d35430c7385ac476f41866656b27c3144298916b06e926e69825a8af98f0779ee0c60a13bde96f56b355a5062b123166a863cf298a366d7ac23be38a355b35e461c3346abd23dc65c6ab7aceb2a0d30d53bd9d0a15e575)
(k 7 10 0x1d5624bd95f0cd9665e431e6995f714b50a998f34c324ef18f2a662b3a2f631e5e46a5a357d7517d2e61ce6f4c5068b1e778d9b12ca86985ab120468c96859754c1a536d710679e63bcbdafa2fe68416a79afa36d8966c34c34cef17519e39d7d17d175604c957c312605c50bd1aa2d5a50cd16a3126a8694e90c33bcc570416a18b26cd51f4063aea654c33bc3bcf3255a95ad5d)))
(k 7 11 0x2e667437c5cd955a40a133430d813ac61c429beb285e833a50b2ab48334bf19e30e6faca2e619d355691870c51262f4bf19e37d65704d30b297a3442dd5d1be0619a60d3bce538aeb5675acab1abe19d3545cd951731a10b57158157431e3acd30aeb02d586f8b71a6c38758cf0eb5fd6359597)))))))
(br 174
(br 106
(br 164
(br 137
(br 202
(k 5 8 0x4c82a87d19a5086682dd871f44ab4a2b216348c2856b19d30ebd93642c2342fc9534cf1)
(k 7 13 0x1a531242c5b85bb560625872b6e08cfb3a4d8b71dc4682dc284cf11ad787885dcb59e2cfb3a488d2837d5f26c30eb59a658c3c5773341be508af9ed0ce942e08ee2be17ad281be48bb2304a133c4dc33ad28ce9ed614f10af0af30457cd339c57cdf2355908d0e76945acf103c58508d255af03cb4a12a1e4489e2ce91e15f08d304e716b2be6f82359d0c291a4a9e25983c411ae6b5e4a8694694397659d285a9))
(k 7 12 0x17b17717b51c182bdaae918594d34dc195285c90ef0dd284bc9562fe1de46982b9811abb95e0c95d4c70c911a0ab2b4a134c34c34d733cc0cf3055f37c30a2cc57daf2f25585dcd3674f11af2b632ac384a97308d61ce958cc30c906928457c2849b3042e6699e603e982af9be1de2f65e4d33c45ccaf8f31952be0648ee6184a94e699e2055d87324508f130c284c71b50a12b4324a734cef5dc13612a69b2a0c92dce958ccd))
(br 163
(k 7 12 0xe90ab9a678855caf3bc48c15e699e20d31a4b89961223045b82d5233560b564ccf15e57cd339c39c668608b73dc3dc48c678af39cd367434c2bc4d8d36243142fcd35a462d5f55d1306f86f97534cb915e7542bec586085fcc157d7955c8f8778668f70e0aee69b4a07bb1657a6e0bfb9e779a506f93e32c5fdbd65d6967559)
(br 155
(br 172
(br 175
(k 4 6 0x2c65bd731230bc9f31975d4c127d57)
(k 7 11 0xe76858b165614c11562d6614b99776741a6bb8c5aae17734c668999862ee57ae62ae1a62ca609720c58c7674a13345dc5dd6b2bdc13bc0fa508cd0df1653dcb91232bc0df30c5caea1be2ca5c9820abb365ac8b1425798a064de91a74cd9d5ac64d770b29722fc57ae6698b78e72dda50db0ab93e594c30594c304a9425c9de2ca186ab99e18b2d6ab9be2bcd31a70df1722e82bcc70a13049f095182b298a2dd97))
(k 6 11 0xd5aca6f8f744c3341a65c9ce19a39c7bacab180df65d5319348c266cead65ec9b027c6fb2ea986fc60b8232acead662837d6b34c30462d9f06992a375a957d57))
(k 0 0 0x0))))
(br 98
(k 7 12 0x19a177584c35a418158d130df15f0afb0223b4e302399d63340711d46548d30c5eaae057bb2428116cab7a2159d182aca6e0a130c738508db1cf0681f5a530a07d050986acb4b0691a2da564748a9159284bd4e4050b12618605372be748e744c2bc4299d182ac818657a6e3122fe49865460b3a32ac4b2eb48af8af862d385fc204c3192b495f32c2b6674c30c48e930de50c365d7b3ad47)
(br 90
(k 6 13 0xe71892bea9a6e16d2f5390624bd32a0a936a5eb022a8738faa38c4828475069aae4e434d472f451c5eb02654550c0b6a6547d153195525631495b4c30699e622436a56885204cd)
(br 194
(k 7 11 0x182508b1814261aeed496d057861942b991f565390af0e744c1c447cc13ad4708f8a130c304eb5245b439c4596e28e89823e285594e41423a8b6b2aa48bd86557b5a4afa8e7590a29218151d130624bdb2aa48468690c49ed33abdb2a605473ac39c23e698e730c3923057b2bc234182619a658ceb56495)
(k 7 11 0x28e898748a109c942be8b593928e5e81ab2f58b142a38c58fa75b520c328e89847d475dccd0e715f3c2758f08ce96e5782353934d5903ac5bb2e5ed371970eb5ed4705599d3243cc3cc9b2da2dccd0c3aee51c66cdb1873cceb5240cf65c30c73aae33aaca6e055da93a57b07b8d3625130d35642bc23e699863242f6d59ce75a8e074af61d2cb99a0851d2cb8a3b1233a3a57b3ad4925595)))))
(k 0 0 0x0)))))))

set_option maxHeartbeats 1600000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++
      [(129, false), (130, true), (131, false), (156, false), (154, true)]
    have hm : (mask true l, mask false l) = (0x428000500000000000000000000000000000000, 0x1054001a00000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed0)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, true)]
    have hm : (mask true l, mask false l) = (0x128000500000000000000000000000000000000, 0x1454001a00000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed1)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, true)]
    have hm : (mask true l, mask false l) = (0x50040028000500100000000000000000000000000000, 0x11554001a00000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed2)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, true)]
    have hm : (mask true l, mask false l) = (0x10040028000500500000000000000000000000000000, 0x40011554001a00000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed3)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, false)]
    have hm : (mask true l, mask false l) = (0x40028000500100000000000000000000000000000, 0x10011554001a00000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed4)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = false := hq (130, false) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, true), (147, false)] ++
      [(129, false), (130, false), (131, true), (135, false), (126, false), (144, true)]
    have hm : (mask true l, mask false l) = (0x31000900000000000000000000000000000000, 0x4c009640000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed5)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4.result
