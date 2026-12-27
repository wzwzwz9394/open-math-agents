import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 123011 leaves before the five automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 128 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2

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
theorem closed0 : ClosedState 279 (0x50028000500100000000000000000000000000000, 0x1554001a00000000000000000000000000000000) :=
  (br 174
(br 206
(br 110
(k 7 11 0x2ec1849914207d142e09b21d63b25846107585b98e3082ee5b9a618b921aa2dc18462c51dc5205c106396e354710890e270ad21672641022f8c72dcd927416e6c8b393f34c33d1b13f2ee27e05b93a6c88998ea385791b3fde70b70d93fd375fc27e46cc70b70af33cd35aca9)
(br 78
(k 7 10 0x4b82dcfb0d93fcca912e4825c59b920ff724b506f533704d97640b71e4549a60af6f43c8a931c764549b29f832c70b921125484f85fc5f1265b9b27582dd7732a18e16e6cb7e51c1aa2fe698bfc4a57863b6e62d970f3044b9e34d7f4cd69)
(k 7 10 0xa105a5a5364950970b7224ac869bb22362ee699d60d934d3f0bf19616e6c85798b08f4ccd35a4b51c10d9284224b49521b26a82d269952364951bd0d37644b8de9d91d9134eb0135d9264db8ecb169f8bd89fb6e62c34d335a4b51742d257867867b7a5a4508991e41124c8e49426c830c890c71b29f86c8de8ba7587f85d0d36fca38d6b2e4cd692d41e931d3f0813ac6784fc67bd24486185799e7b5692a47d)))
(br 176
(k 7 11 0x1732763926c86a58d1b1352ca9ba1b21b2f283658d734364394b11472e4cf18d18d69c3c2ea9b1352ca9bad781b2e698d30e0d596e73afed383642dc19e9bb52b9b1ab5862db106a8e1275c91b2b8a7e02dd8b725a506eb62caaee35a16f62da50b11a52d42d5fd0a393a6e82d56f11f51c9565569)
(br 191
(br 230
(k 6 8 0x764d28b58b74fc2743647d3ac5cc0a25ba7e5dc1fe35e5bb926a4ac9bac68a385cdcb3ac113166509a951c1b2798d998339cb74fd91)
(k 7 11 0xd32d218339c5791d64447c2d447d696b42d45a47d694c68738a393f47da902ddab36430634ce70b73653f645e5027461013499274d9764654f4b1a1c55ec2745499634ec6839c65b960a97b42a4cb6bd956a42e6548d48754c6b826c86c899b4e60cc6847d47655e7274394d8873952147274549b2598b783659551dbb644dd))
(k 6 8 0x5ec6451f0cf19719b6c4d3b5219e50ae61cd1cd34d8b18d39a6c83a669b529d87357103753f6a43a616e70a7e3922dd777358d5cd6b))))
(br 110
(br 180
(k 7 13 0xd499d2746c84e85285d8b736437ad48cb85fc63d8b77c4cc14aef0682fc5d8cd96eef9777742f69998b7159d2748170415e0b72bc9d34cf90a3b721f13daee8b38c58b38daeeb72655b505addd37a6985ace731c654de8deb72168196898e764c1b163dc55fded6a46cc176c785ac7caa6c597f085b663fcc7aceef84cc8fb165fc2fe59dc10b456b8a1f13720c7056017047c8758f93fb0686e5c12b577674a9)
(br 176
(k 5 9 0x34c428835f932a674d90249a61a631c857a4950d33e4364c685dcc99753daca86cb1a1c8528b1154e5)
(k 7 11 0xca82eed9b7a3da6d57f17f67434d9519d193644951950b98a607d6f4c69425fd91394d9059c40b62e08f900cb1ce4098e30b823e49d0b39b9050b7a54df9184e48284eeace142a9b627286e56b031d8b0a11f2d88ea8ea98e2ee64dcd31ac8bf21ce7acc98c89ca07b0ff31ee6b22ea8739f2dcaa60c799570432ade8cd98f1d5655ed645f91ed1ab7743aa395ab37ac899d0c895e32db56e5672a575)))
(br 118
(k 7 9 0x2ceb88b98e75d4d30e731d3f0698c7069aea40b820a55e4a90644c6b924e97908f8cb7f5675c577034cad2040d32b48135aba831cd295a0c72b5b15c418b0bcb82ba9025690a36a0a78fa36b9a26e52d8b069b261ceb5af208523e39cc71b515a73459d4b34d752a4cf)
(br 86
(br 214
(k 7 12 0x2ce2d61d629ec9aa61d61d63c4d319e36236833cdcb1e72acee085cc731676ac64cb39e23840d359cf16e43840d59ce3cb82a7b92b884fcc98678e70699b94fd1f725a55843262fef381d64090a6749d1732cdc10e7694166428598f22742fe8f973166b8863cc9ace31ea797f1b453df917f2c2d29a610f2bc7381f90f214cf05799e12a114d316a1722249d38569)
(br 206
(k 7 10 0x19354c6e5672b21a531eef8678d55dc7c4428f10851e2bbb72193316e997b715690c716134c6792a064db90eb19ee88758cf7a57959c59c59ccf2240cf63d4b3161772dc31cff31eb38c7831c758041c2438b37140b734c67c02714791470c9aee43d976e5c15a4a9)
(br 198
(k 7 9 0x778c3085a7e698ac94f2c26786a83945aca95e4cf2842e2564b0a7e17554cac89fac267a3e15964c64c33c810815adc116b2a41616947916b14f204a91770c5a9e9f8a9b26698585933c57139c3263945c4e15842365aca154d73)
(br 222
(k 7 12 0xcf5e4615647056905dccf2e61ca34d8f59c31e695ab3b26440cf34ca91e2bcae204e98e18e18ebc8dae08bc9ca3c55964c2e6b880e6699662cebb8e0ad217b63c5a57333d795ac19e2ceb991f0654c7af2b39590e4e505e47959c18e224855a4ac859c79744654d582bc851a63558f03cd9559cacae6408789c918f5a5710b9863d6747c690599aa1675cccf284e57045a40cf1d51f06189731c699cea7872844ccf63c5e434c7547d672a575)
(k 6 12 0x19104e8b490a698b491f31c2662eecbad20b5c1ad29b55e42d2fa9ed13aba8dae085a432a4098f2d6354639e2e08e1034d3f2d2a7967695711791b92f22cedaaea224078b8ac9b723265d5c15a4a9)))))
(br 78
(br 206
(k 7 13 0x724b08704751c136452ad20529bd5dd5905fcd317765e0d16709f15e5987397e41a0f22696e6c8834cb2956906c94ad69020af3643657727e03848934c6c89a1c2d6ad24a813e57828e4f8992bc5a4bb03c9ce5b9c22d20e71472bd691e4b534cf907c9731bd835670b39a6ba83e45f8b334c2cefe98e1f134c1bd59df13920b734c6392afe8c58e7a660cb63c057060d5a4a9)
(br 198
(k 7 11 0xeb16b322bb99635647cc70a93641843c86c8188a50b59a636b92b88529ca0e48921663c9a67c82c4e509fb92b88cae685dc2e6a99d6658708850d2638d96d41ce698d9044ac25653f1595dc16e42c2a4e71615ccd33e495)
(br 214
(k 7 10 0x59ceb1a631df91e473464d537241a97f43adcd2a6e4854dc13b26cae20364a57344ab4a032d931e4d2b9270ac217331c2c2658c79a631e5860d1932c26cbfa18e1a64a814a3e996384850658a51c4254e1754704d96d569)
(k 7 9 0x1d934dc91b218e2ea7345d4365697f4a90e69b22d24fcc75c4650612d21b21aa3fad2ad240834c1b4c7724b48ca8551fd39ad29b2b88b89791792d2d48b4b2a548fa09f8caad27398e32204f8b496ec9a3e2d27392e0af42c5846556939cb334c95))))
(br 142
(br 84
(k 7 10 0x13f352daafeb38b39935ac1f436832d9329433d4f0a50da36a254b599d6f5675e43fa5e47d0b3b720cb54c37265ace3eb6a2a659d9d5d46f45e4a51b11d516b7f41cefe91b655a91c5063b8a365fd5e47d04edfd10a18f715d56a495073aee7142fc24c6796700833e011f431c678c3167255fd0ca8fa1471f5df7b40cb7c58f0cb29434c34c5d2560d67569)
(br 74
(k 7 9 0x584b49ce47cc71710598cf384b934c1aa47c1666a8579727398e19e1f65d8b48fb2cc19e248791ad5a4b91b113b2f2585692c4d3214097154b101c5932bc774b902bd61154b133c0d3074e7162638578578ff07139cb3354f1)
(k 7 13 0x47dc52f2b48bc9e20b48fa588a5058ad218e3299d21459c29436ac997f64437a5087394aceab20cbb3a52ad26c90216139a2d23e9720dcb82b48585690e0ad24090a588678d9295ad00cf63c4095e11627c69996e08e68aa3e847cc7bca362e690a0f21cd214694dc8d2af23e9b2508d28d916b0f21697045a5a53647d0c796b79463cb5b9a4297216117764cf1196326694408bf9d639cd929571)))
(k 0 0 0x0)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x4028000500000000000000000000000000000000, 0x41554001a00000000000000000000000000000000) :=
  (br 180
(br 121
(br 96
(br 174
(br 197
(k 7 11 0x2ca14e2bd3b1571a2af819ed797f0f7685650af4ec2cc5c82ccd544c1665c9a2af92617f30234268aca13a0b334473972af96e0b33d4b6997165604c90ab93b0d51bc1aab795e16f1ac2dc5933c352c8abe538d486a9650ab2ca57b7ecb839dbd1ea2dcd4857b020598c92acb72016a5655fd6b)
(br 176
(k 5 7 0x5dc67d83605ad3422ee0b92bd890cc972d0a76302172604af1a96856b)
(br 183
(k 7 11 0x5b8c18a751c6747484ed8959d590b10f53244ec749675646d0b31b2312748a182d46c92e5ccb335459c748cb0fb29c354b389451c565670379aa5985c9d2f195e0578acb763d59d5ad330d18d68d4ad67d85c89d96b0d5675bb2cca71852ae3525659d6bd5f)
(br 204
(k 6 10 0x5941ea49859ab24fabe2860a770cb32bc16e59c74aae1ea2445cd59674c701a6a1ab2b980b24289d5659d177594ab0cf1062e65947ab421d257a362fe3d45649d0c4a761b2acace13a7489d85dd3f15e57d652ccb9)
(k 7 9 0x5e87a9651dc33cc196b39cb984fa66159192b38594a71ce59abe09b06aa185a8d908512a539665783444fa7e33c2ca2dc4fa7e418594344b713e9f87499ed080b57249314e598386604b9ad6599ba0b15ac2d44f8c3564e92bd1b)))))
(br 104
(br 89
(k 7 13 0x2ca1e23e41724185c9e2b888d88d8638febf85b9d54fda151c18e7a96d0498b7624b957c0b72e4316c7a96b2862c6392618e5babe1ea11a5c8bf8b6b1e0c7214d2b5a594691f22362f69f95f0c75fda10469722fec0ae2a3b7e11226c31c913ec1b357ca732e2c21e2ac95f5fd6b)
(br 125
(k 5 9 0xa523631c3558f0c323616f564a39612ac12a6183494a638619aa38827cab08531d0b)
(br 179
(k 6 7 0x31d893d43d44757c06993eaba760e22768582dc62c9331cf557dbf063abe0788ab63d5906390a2d55f27d33)
(br 161
(k 6 12 0x2c2558d51e2388b28bfb1613e2dd6f16f2ac6a9ea2da2de11a2b5a50b8b165a85fc15b424ccb798b214b90c5aca69439c6d1592d4ab133354684b89593c487)
(k 7 12 0x17151c31da3063b6a5856b02b4b08d23bcc70ac9893325fcc7105b70850f215970cd518f1ea8d96168418f2d6ac8f535442c7a98eaf81a5593c45bca58bb96f5641ea63abe9980b9594cf5ac17267a960a542c26cf516110b66426d7f68c6956b57c5bc2dd3b0354a75bd6506a8c733d4b0d19720d32e58f0c7ada38869a1606994e5c8c73d55f1ad8b)))))
(br 90
(br 153
(k 6 8 0x18b05c59d5fd7d0c498b1d2b5aae2fa63c073b36abafa778364f492a33ab88605b51bb31ece97ab7ab21aa31c192639d218e1aabe863d9d2aeb79f60bdb6a70d9d59d5f)
(br 181
(br 184
(k 5 7 0x1aa598e92bc5ccc09e218f6a41e255b3a614daab20e7274648f531e28e36a4fd7b6755f)
(k 7 11 0x3d4b120c78a8e0a72cd5f0b29622ae57d892b20f532447431ca52c5ad1b42c43123ecaf18b595570b10b93f2c4abe36a15e8dab2c28588e585645d2c22f9a61e262ca199e3642cc7d85ca86d68ac8b315f62c364fb614950f51b20c08b74fd61044922ab82c2d6a3a3d55f6243d429ca187ab6a14ee08b23a4b1052a16648d299d0e71aac28da8675a9355c1564bd))
(k 7 13 0x15f15f2e23785c84b18f2c4b8afa2dc57cbe8584beabec48144950a71b2224bd56451d7104d88994e11d0c72f4e084ab0ac48ceae235abec5831c64a8e57c14a5895f5f418e2e55f6243bc2e55f5c45f418e3889d020d971de4eb825e85f4dabc2605851931c167571564e904ecb10c913b2c57d19d5c54705c4f15f55950da30b70af31c564568b339c09327d1b09327427c4298e698584730b32ac2949d36414eaf829d5f09b27d1d354fb)))
(br 216
(br 125
(k 6 13 0xc70d563c1476b4b10d53e41472c4d08da1aa4297a1aa4a8be8d31aa2fad4851cc7156c08a3b7af385e8b71a63645584291d37a6ab1e09546c558a39a92da63b4a3886382d653abe6aa160af3645586c98e354b3)
(k 7 11 0xaf833c9b15a3bd9d0dd19ea18af85caae748b319119b1a6b783e59157c3e4a395f6742ca43a8618e2e4558dd0af0c890aaf9aa5994e1d2077b3a37a74ad6ab83d5c73521ea18e23ace17274abe998236b8b1e1d2be86bcc7966b28d096705ca7617a3e56b3a5571a918f0d90b74ec6b59c2e4e90b906ab766bd6f16531cb357c5f4b296b50cc3))
(br 48
(br 125
(k 6 11 0x5ea3631c26c6ab1e1aa0a56958905e8d946c10a5e87392a638d5564355711c40529ce4a98e3550b07495e1564d8a532408330d81031d6b1ceafa3a2949d)
(k 7 10 0x2de18f4755711d57c564e903c5992faaca861aa18e6998b0b750c2b25e8f93a42de3bcaf9a60de2bc112f48b8b22afb162ca2945c95950ca70ef0f1564af87c95f2b27494330d6b18b2fa1de62c74ad606ab1ede89d52c1aaa18e9059d9d664beb1e3bc31eb382f49d3a56f5641aa15aac8f57541f27a93a31223aceace0b9274e957d33))
(br 20
(br 244
(k 6 11 0x2860cf1864d83e42d28e57ca702c94e09d71c1b26445929d5f62c3d5435ac316b58bea9618f3126756757d330dd1aa17a31da506a9c938a754550bd694354851c41566ea161361a68e8a5274fb)
(k 7 12 0x679911363a55f15f0f92bec58789610b9595430679361a6594a70f90a70b2afb1609157ce917d2c2316b2a864587494330d6b0c70af1aac7836818e42b122c4bd0d53e4355711c431c29cd542c5c427cfc90662c2945ada957c35469a3a4e9f63325f433ae0ad60c7b3ab88c7afaa582d6539aa31279c858f531c1ac294fb0c73a49d57d33))
(k 7 11 0x55c2b4acabe2b2a187a8af9b233c1ac1a6c8abec5820caf0b91baaf966172a1826cd319e2bec5815e6e8e751caf9661ea2e54322c3c4af833d6f5642745c9662b2a1986b583d4be96f34c5bcd916b09f52d8b1570ceb1eac8c798933aaface50d33)))))))
(br 90
(br 184
(br 172
(k 7 11 0x1732862e650cc9bb60c797a3645bc2958f78c5bcab6745bc7bb26998748beb26372a1831a7adb52dc18f6e56f64c51ca1afaceb461a95fc2de5b9a90710713a49d01c5d5634d56755d0618bd1c43526c8bd1546a4c98615c12b5c90c0b7a6d57b0e71a918f64cd52ad6b)
(br 175
(k 6 10 0x2947a9891675fce4863d9d2fea38b3885afe386ceb5e18b17cc7874afe1ea6bd890d914a3d59d2745bc5f6050c59b28e8362d791e7a859d891897ccb934c5745ed8919d05bda9675c75ad3f)
(k 7 12 0x15e7f8c92e431217b63d9d034d9d63d7f4cc7d8172f39020d92747a9fea081ead79fe1f66486758b3621aa7db1eb2a960438f56c41663a59328613f31e8d8d1ade5f59d20de30f511b3265c85fccbb3a33aa185f4e72cc74ad63261aad785bb3a1a6a185e8c73a5a32bc3a43a581015e5991a428ad08d18e7497278a8e19d3a4154e18b5b16c086489d3d4316a197f0f5302316b288d9911335fc5958b17dbf11b2de2ca7558b22c595a92e55d)))
(br 85
(br 105
(k 6 10 0x50d6b2bc8e8ac91d1b44cc8e8778578be5ca2a05844723ca185e9c116f50caf0b7acac5ad60bfac2db8b7b1617a11c5bd4316f59caf50416b5bd594cc89)
(k 7 10 0x23cf713f31c5ac7885acac9e29f8a08528b72f451cf546cd113f13605e8e2b59e24cc09b1644497a2bc9111b2e405911b225592f51d3545ac408c902cd6b675590af066c986a91b0b09ce9f84a85e86ab7a4fd431f6578be0af1fea08c48d505b1661c89995d1c55959c58453852852996408d12dcd9))
(br 74
(br 108
(k 6 10 0x5858960436a2756f2367a858541085624b913f13f6d41f66a4c996766cc7ade0cf3c45dcaf46c27459d1b62559)
(k 7 10 0x5889f9e22f42764793313f16e3dd5d3241622bc9f98e11b1644497a0b0972ae8ef3245642b2b999d5040856751b15e53834a3190a282b09727899e0678815646b4cea3a2c846d59224172225410b909d23644b127a89d868c99baa5755918b165276478b2a865c82cad7b127a9926982e58902f972ac831cc91724b83d4c90f215959c59c8f0739e2a1972678ac8b9224d1))
(br 63
(br 217
(k 6 9 0x9f8da852c8f364f72fa0b74fc4744e8ff0529b23448f3dd6105654306c8be59b8615e4787544edc3565bd0cf4fcf10cf0b30be2dcd90f13451b)
(br 228
(k 6 8 0xe931c3a47f9613641b2b58cd9896d42bc3a5571e21d21d2579b2b7b7a0b20b378c789a219e0cf2cc5f16e6c8529d28d8658e71b51593c48d82f49114ab09a21433fc52d1b16d16b29561364f7)
(br 250
(k 7 14 0x2363c4cf05b5613dc8d9a218e27e14b674a18b32c27b91b34479036e3c59d174b09a26482048f0813c44fd6f11d46c205b1050caf89fbc62e9473fc23a538f546c17a2f8b75bcd88e26245acd48c4b0219151cc7adab09b22c218e575bd0d898e9f8648c746ce9)
(k 7 11 0xc90489d2638408ff2c26c813ab786fcd16d4c70c2ab278b7a16e0af17c344b75bc6a5610cf3c439c688ac9d215f1e26883c4d1324574e9214d898e9f8da8a585b91e6c82d6e18324d117adaab27897d0c08a5364294d1584f715905e95e15e639d213e2042b247419b262dcbd3642b2324b31592c2fc8f13451b))))
(br 206
(br 41
(k 7 10 0x4cca50c96047a8b0a3a0916a43651d0599963244cc8e9b2ac82966a8d9475ad20427456426c590cb204165f91cc354788afade1a63558b2342b227c599b253b0a09db12c089111b0ba274f50ff1921b21927493a12227499869abe6aab2ae8c48f1844a6657c2cc2e8d919278ab20459265987911248846c46c8d1b92822eb6a7a89f91b294d1)
(br 30
(k 7 10 0x2bec49f9294325810d51b28e83655908d0c41aa504b318e2cb0a048b1211b355593a42ce4e9b21ea13aac992ae82ccd50d6a3a11b2dc59ab26c85795d3248106498e1e20ff2dcd94fc126ac83555926c16622493244529ee2962b27898b46cd1)
(br 174
(k 6 9 0x57c998af9332043fc9995f0f562d410c59aab288d848ac226826cdd8b3564b082ee59ab24097a1921eaa083a49162426c598cd8cdb867f8c48578ef23c59ade0e92bd1b5649d)
(br 122
(k 5 6 0x15f13a18b704504505c16d4d108d9a208f2748d912324bd)
(k 7 12 0x2f4916a42d6c4b022365f457c99adeac8408dd90b2f51d0ac86105bd5934c891925e8648ad34457c3823443558524489ab210623c23c4f9360451265e9a23bda30b7ab257d33165f9077b464cc32c564ad0b0a3ad690228e55c382b7ab228e11c51d7f0be936d78ef68c51d4106993632d332f4082da84cd9316eb78788c48825bcb0b0212e2cc3c88924446ca5345771331ad2042942beb58b7b464cd5934591)))))
(br 217
(br 30
(k 7 12 0xcf0f10c96b46d015e48ab20af244b93558511b05c99e3258b1815855d0c90a531210a64ad65042943c5c11b43226c8234b93558506a8c962c605611592ca3d51b574b30af3bc0b31643727b91b2e4d50b93242bc2c257a761ad354d896159c5846596e6c9020f14fc62433cd50a5302b09ee0b99667898b46cd1)
(k 7 11 0x1610ff236166e19612343d46c93a2c2474364a51ea2fa3fc78845a36e08da3163bc57cb30a395e8d8355eb2cebf85f559625850c49b21668d82ccd5236e186786485c9aa458678d519259b1618910662cb9302b0aba0b90b911d055f1372172429aa32446c2e5b10c59726a96136481078a7e34c21c5844193316562cb9093244f718b46cd1))
(k 7 12 0xbeb1205b9b239cf70f507aade7e48316f4ccd317d35a1895bcb0aba57a860d96242b48115f6143d419245b12ae837adf869a76c49a2c58af9b105c8af51c5cd592beb584086cb5a23668a822d65642bcafb5a0ea1b4c8b12ae9660e735446cd1057a766c9f60274b9165ad0afb12c2860589574e9)))))))
(br 120
(br 104
(k 7 12 0x1165c85e93e04a9ee488c328c66462d1b29c30c5b4ab0679b1214b922450c3659d2be15a2be51cf591628ec993b68c286a382e4d357db10acb3a28ec986cace08734d3b5049707b9a627c2141ced0ac25c85c8c72b45acab4fc1aa17245b322e68d84888d3dc1724ed6105fc875b417ab092210a5ca8e57dbf019735e468d2c096d0852e5472bed88b095f1973264ed595acb3)
(br 153
(k 6 8 0xc7865b260cb27469afe0d95fd410bb9fe33a5ad8f05eb3ab7ab22fe0bd30d9d05eb3a698ceb32af84f827c530448de27c9534c2b427db366557)
(br 97
(k 6 11 0x1725e813a369967f859d850d32365eab214e2b40bd6749dab21cf6755f23c1a6af9573a422d4368c5c43686991b2f5b108919e31c08f22ccf2f4276ac95f2cd6b)
(br 181
(k 7 12 0x1a64a85c85c8af1bccf13b0de5982bec58698cf50c31c579a91722e2ac8368bd584e971c1a69d8acb1e1ce1a62e55f18151e271c50d338a2385913f1cdf723c5cc05e99ecf8ff6d46756f5659722c50c448c79732cc2be598af8336a42b259b266c8a185c9126981aa6f4b32bc5cd1b05c485644d333ca7)
(k 7 11 0x33a39ccd8578936cc25439c32c932c423a7497a12a5cb421b22ee1eebf9967f87f86647f96212a5c846c6f2f5a15841b2cc86c8cb0cb3524e99920934d7f02b599474d4b3aaf82f4b91b23065846a57f39c3265c96d5cd4702042c96624416616471254d50952e42e431c65b0a664ad0c1b6a1af6d4b7b261eebf91b0f4b6a46d9d2f559)))))
(br 108
(br 153
(br 204
(k 6 8 0x1591aac483fcaea821aa34ac7ab257db30bba821ea6a55f09505a6ec644bbb1e09523c7493aacb3a18971cce8c90ceab21b36755f63d71)
(br 123
(k 4 8 0xe18674b595d2964785ba867f98b)
(br 105
(k 6 8 0x6bd5f15f61457d8f15f5fc0cb6255f15f5fc172af85c55f25cc76d42fea096b62c19d5ad570b71a92542e57157c156c484a8bd0af2759d5656f)
(k 7 12 0x30cfa82dcff316d98312afb8e63d710d4abe1fe0cb1ec4aadeacb3a2b22dea082dcff02dd596756f575bd0950a531c7f812ae48acae20955659d5bcc58e22de224659d219232c4f84f8cb1ec7c9aa12a6747a86d5590b399d57dbb0d5325150d57543547493af08ce96b2ae04e9aada8ff04a8e22ce6a8e95bd596f4af))))
(br 104
(br 197
(k 6 10 0xb33d4214b097217133c2e45296617b326d98ab0a55c4b719c5051b09118e156244b708f1652c24b972698172aead6594f7)
(k 7 13 0x2ba4ec171665435942943d48d674294171664b746c7f85998e08f1fed9865cc4966b8972428ac8811c4196dc8f90f74ec5b54158446c50c5c56729c584a50b3b12584389561562365e8a52cc6d064cb727e7f8b69811a64fd6105c8b396e050467214b915659b660f52344a8a5675996dc2e42c2d98ce16e18e23c5b9672cd3f05c92a1672e57134d5f))
(br 125
(k 7 11 0xb08ff09f27e3fcc70b308f13e3fcc30ff31c830539661fe63b6e16f34c6759909d1991a6538cc966d496d57c14a59829cff14a63b161120bd29ca508dab236ac092a0892f414e3094a13a06ac209116d2b24097a2e2604f48c0aba4e85bc5ad810ce847b8ab7ab25e8b59862d66392a3885bc2de2f9675c4bd3a4af)
(br 97
(k 7 11 0x5984796e05847923d6f4ec13aac8aca82b386e86716746c254d308f276574a093a1f2282b384ea763686745654159c3e4b7023dc95bd3b2bde30ceace33ad185bad652c59d574740e23547918e159064acee19aa3fc1cd6f0a71d21aa4ecb32cef095e0b923cb382e5b52deb89a61a967413a2a88d2fe625716655f)
(br 160
(br 83
(k 6 10 0x5c8d6ac85b56109511b11485694254f500ceb891b214b90af2f415eac8f5254b3016e2aab21667a96117459c1722ddb30f55c5c517b156c482ccf515f5659d2144742ccf53549d)
(k 7 10 0x2ce3a4bd02bd896ccb911d0e956445046cb09362e4bd12ad28254b93d45843a416ed98ab2e5bb04297217274b4a16e2ce5c9ea057ab24a82a8b70b24e85bc9d0b2972ccaba0af2541749d3d4b31bc18b0d52bcb325415e32c6396623a5b93a1d21022cea5a3a1d22ce4a95e13a2cc585672762dd8b2e453))
(br 174
(br 83
(k 7 13 0xc5a861ad6dcc595f6740c959435b160b9595430af2962ac33accabe598362b2a862b216f37aa38b7ab24eb3a585d501ea324476748f16118b1617ad9d2cc5642bc1926ab16b2a86d48be0b795ea182de4795ec58b34ec2cc5847fb6e332af827453156172b8b165b8d983d59d57c189665b30bbb325bd9d56567)
(k 7 13 0x5649d2cd9d0b90d617274831c9d1812bcb30b7b5e3a4c58ac8ac9aace96175416f2cdaf1d262cb08bd9712b20952cd6517b2feafb3a18b5956b6a45f02cd890b36cdaf0b323d3b0b89721af57c57ade312b085fcaf93b6246ccceacac596e0af6fc366c4ab257d67))
(k 6 11 0xff5648e95f069abe19e57c5962c6dc8e9470d357c1f28e87cbd214a309470d357dc10d362c8f06a95e17310657a8e17b2bd5f2cc3fcc5834d3b2bd43)))))))
(br 78
(br 99
(k 7 10 0x18908b2c423c5c84793e172738cb2f411ec88eb3243ec29c204ad1968a8348ad14e0f23583259d23c7b08f25c1546a45cd591c4b3354504bb84faba0c960457557064aba5047f7240c95ad8112215a2cc2b5bd13e32d596744cce284f9771142e54119d2e619615e8d98b6055d5c4e9)
(br 105
(br 85
(k 5 7 0x6e8a707aabac585883dc9b0ef224bd1ac2ba505992fa2e648822cbd3d543)
(br 184
(k 6 10 0x57c2865388d8ceadeac862d8f33aafad61772d6c78ceade52c2fec782f5596755f4cc604fb050caf51c62cce8f557d411811ea1921d25c8748c90e92e5a90f5302df8be0c9172c59162de1ea2e58b2dd5d)
(br 74
(k 7 10 0x2be16e20c53aba17220c53a8216b1bd5fc6f0a757c2f49f62c0913e43d4892f45745bd4159c644b7853abec58d617a2c22c22a87b991624b9181159302c4992478b585656b184172c4862d7333ab59472b2ae862c2f48f67cbf87a9c95bd4150c2442f51d0c9604fb)
(k 6 12 0xc33546487a47a91e1ee2bc6493611e6597a31616b4ec7a91e0b9116ae9411574cce913b15e7d81922e53b2ae3d5430af62c172ae9413a4192579f6e486a80af25d5d564c967453))))
(k 6 9 0x448cb0c33740b314eacaba30c32d3335439c266b78b7b7a0e91fcce971664cb0c305886f186ae9332dcc93ac2cc7389999203c966659ba1590bd23ccb354f7)))
(br 138
(br 105
(k 6 10 0x50c51cac85cabe458be82dec7b125ad590478b963c2f59d57d3305897a1624385e93617a2b26495e7d8a582b4af1ce2f55909534a3243246a8b963d5f30c1812c45e8b96ec254ce8c88b92dab99813255d)
(br 123
(k 4 5 0x5bd472b2458648648d52e55d)
(br 87
(k 7 13 0xcf18e26631c4f9aa32c196748dd16b0b9574d50dd7f4870dd0f48ceb2232c8f2866a82b4c71121864f8cb3a5bb065ad63ec2e55d2cc2946e8c8881085574d532431e998d4b3a16b56571065ad615f6ec64a6617156439d5f31db506abd22240c9574d56458b0192568a53a4474d567414a324e91a92b26aae2b7b9e13e0b35acdd0ceaba6aa361aa1f657463d336cc294648ac9aab888e8a567599)
(k 5 6 0x64aba19639cc3664192ce8214e905999e27cd546cc7))))
(k 7 10 0x2f4cf0e90c48ea254429a2057879674cf12e11e9f9aa638558ef08f2dc1362ac674d092a5e87a9722e8d086aab21562c46a8f23a41ba688b1181162354791d30a93e0853446a8a198b2e5910c5b661aace826c4a9aa3c8354950972acb9594d3)))))))
(br 116
(br 90
(br 184
(br 175
(k 6 12 0xfb31213abf84cc6993a18b23462cc158cc497f39c234352b597f304c697d63c11734c8d2ba18e294ac9820e135e6c4d3068c7735eac8e13e26c410d154c130a0ff52c5fbcad4b9ebf82bce16259d)
(br 197
(k 6 9 0x11a579430639fe11b31c69a2ea5839c366bdb3a0dfbc60ff6fdc95ad8179419d6f4d896e33a2d6c0b7efa8a190b7555d)
(br 120
(k 7 10 0x39cc78738c7c0ab58a38c11473265ac8d6145ad9d06c91a1632a5b5065952be85495b296ce851d430d4865b0ea3afe1a951cadad6de8fa051b46a3993077a8eb5b020a3996bf8304cb5ac4f82a4cb1631f446986324b901ced4b7a67455073873972658d923559)
(br 87
(k 7 14 0x1732ccc70b599677850daf1432d6a39ce2865645656b3ec858ae94b085aba52c2916f10b43431cff1dc1ce63af69986055d2962862ee304a18294890a2e08e156428631ec4a2ea584358107d1c2ceaba3b87d86355d3fc39cb9a862babf859d172bac4b5e1822d66391b5ec1a95045f45bb46bf8cba8630265c2fae19bd6756b51e2515d2b221a21a3b9122d65984ccb30ac96631db50499a686860afa7384695d1828582b28b8c346c50d7d3ede3)
(k 6 10 0x4345f86598e0ac93e6c97d18e7d90b16b069b7e17f6f4dab52868a1afa738b78a39d60ac9b24f97d09f31cfb21641842c5d0699de2fe63b6a1d642d0d0c30d345d6f05e98e1866c9fd16372431c1b24eb7a58c773fd33)))))
(br 172
(br 174
(k 6 11 0x6f49f91b10d236fa8274698eb4348db6617f3e2738fb0d913a1732664eb7a4fcff17f312b78324458af6f42cd3f0af39e4fcd78910e714cd34346fcf1868cff1f657a36ce860c8315e17f6a42e5895bcc1)
(br 94
(k 7 13 0x2c93a14a65cb793377c266eaaee0fb0b20e24d8c4bf2398998af2c64fc8daee1b2468ee044976d19330998e65dcfb1de163364639ced78af8af27e46d4709717758c9f86c8cb18eef8639ce3bc7f06188f10663823663b4a1896942577c4cc758c49de3988d88d9aa1d66c91aad8d29e11a51f96758104f89d31d850eb23618eda97d704c1)
(br 194
(k 7 12 0x16b236d986cab62fa236fcb3a17d3f2ce899ab64d85f59d2b6638674af37e1e2b5858c9b15b31da343418e388890e70d31bdb314756c6d0fcb3a1cead873878873bf2ce8224e756cd50e717d3f2ce98e2c868c1eb3a1963655b15b46c1e21b42b6698d94346f1360d3276738b2e1821a378596cdb52341a6368789362362c824c5798627c174e731cc1)
(k 7 11 0x1fe15b3fdbd11b18931c46df536618e60b6a346be82bc7398e15f2e63b8b334c3fc31ce71b531afa8364699ce3adb318956c2163d8eb14a1d634c3248b0eb31daf0c751c34c91675a31813521fe39cfa86a4e76cdb51b50ee2458d07f8f6294069882738ff6dcaf8ee2459d5ad0d))))
(br 160
(k 7 13 0x61cceb7a6982d638b3a638e08a1863963165ad0d50b12755d04ec738e6d686582c6bb98f32dd52a41fcbd0638d36755d6a47d0c70c70af08739cd32cc759c21ce25c75813e2cb0a11b614a91735745308d9523f8738ff12e1613fca39d6c39721870a91d68d9961632a4274eb0b0a762dce7364a5)
(br 196
(br 175
(k 6 9 0x609a6ab8608609925283b8bf1576bcc295d1bf15d4ec852e421a30e21a609965285753b0aea7642972fc81924e8d5574e1)
(k 7 12 0x3bc6998f11b32659cff18b0a933a708db98b6057d0bd21a1b21a534c599ce0e16741c2ce8325e5605bf22c1c2ce8868d6ac2c096eae85ccff1ce32e4fc858584cb7e4831c30ef5bd3356c274608c71aa2e4364a517d2ba4358118122a294e10434e76fc2946096edeaaeb5837ac2aae060b5a30afc906ad8708b90cf96f3ec17ec59ce3bd6b0ce9a55846bd8b6cc364ff5753b))
(br 220
(br 163
(k 7 9 0x9d8a656cd3065afa0b73653f0759526987d85f8c74fc698daf18be93f05dd935f4b0b0edb89f8758c905d236154cb61cf119d0ef1fc674be93b0e72dda31c93820da2de1b48d6141923f97ab585e8c28bd5ac39cb761caf)
(k 7 11 0x3f99333aa58d9aae18762c0feab95ebe833a50dad0e7435610890d923652aae31a0e778c2fb0a8bebcaef83bc931cefc8b20b08913c4ff2163988d85d12217a1a6d6ac246ab6b58b184685acd31655b069afa0d35f5fd2a4172355576153b))
(br 190
(k 6 9 0x2bc8d97a10d69446dc1294434b905842ca8ed683e8a52f41a68ba1ac080da2a4cb2941f5a90c9a8e15b7056b604b1055dc1147276ea8c39ad2eec08da0b1aae3b89301b48f34ce72a4e1)
(k 7 12 0x4ec16132d9351c11e638b0878a2a304cb5ac754428ad8c718f1ce658ad97a575a90d318ec08fa056cc75ad81161236469220853023694a31e6f42be32657d777e45858f14737ab994a2e65c81dead95d5ac2bc7882bd6f0ef3c56b061d77182dab263bab0a8ec09922e675456d8113b2bec28115674af16139d6b19d57c5853b574e1)))))))
(br 174
(br 192
(br 172
(k 5 8 0x598c942c2e46c9ce3ac9d0b59710c96749d3fc33a7e4831bd0c1674af0bd1678247559d6851b)
(k 7 11 0x16b16b46c6a561031c8a93ab59c22c22f62bc2bd7f2c2a382f657a365856b32434c19d6fcd4a8e8d87758b11b1fe21a5b93b85446cc5beab5b421923fc13a62ce719210d34d0b1e522a4582750d19d58439cdfb165bad63466b43259d0b59a6c58ff4ed890850999c31b2b593a1bd3cabf831c6993a3056b4342fe3cad4885b7eb5b162d628e5ac6fe292cc2d615e70989274c946d71))
(br 172
(br 96
(k 5 9 0x39c6490a11a5c827c830b397755cb9b422bd1b0674cb93e1896755f266758429f63bd6f)
(br 184
(k 5 7 0xbf88d9995cc0d35ad8d07d0e19a6afafece93a1c1274d9)
(k 7 11 0x1992e44885793f3642e663846d8d754189715994549d0c49721b2468c48d0a1a46c9d7d43ec858c483d1891e555cb96641963ac634b99a64e85c85b8e7274d94348db6611b2ec0c2578598af14cd31bb040b7a32cb331c31c46ccb08d98e3f97a17639e46c75839c812ccc70890578e2204b311b14cd33845fc0a669b126486986388795e10d34d0b1d52762bdbb354910bd1d50e73549d3659d)))
(br 92
(k 7 12 0x2be3ac505a505b97f2d61d646ae22d66f58927407b12e5484520cd28638c117612e304d327424c58541754e708798732e46cbfae20eb2741a1274b72cd4107396eb5ae62d62be51cb5b42ab86858703049f665830e762c0c16858b15b182c1ac22de316738ef1feb595706c8b7996cc8d1abe08d614d195e1a6c585ec6590afc8e16253b)
(br 112
(br 78
(k 7 11 0xc28d4b8a5c44edad0c59a616b3dae0ae655c4ecd086397f6b434cb99576360d1340b0b42c397134c2823f97131c55c55dc90a098e3f8d68a196168587062da95fd718646b455c55d471614eda17e5d5022cb3192758102419f90f26585ad73324bb0738999963d8eb0af2e63ac37a409ce5998e0b73ac16142c739762de1dc658e72dc0de2f8a31225791216e27c27d3b05ba1a5845845b18e4cce70518de1461e4812bcb334d9d)
(k 5 7 0x1d52c42ae4eca319d312234af09dbaa589220d08da18e4347d11aea88588d674a9))
(br 72
(k 4 6 0x6c80b774d6b55d890bd962685a9)
(k 7 12 0x25caf1891a17c4675712ec6483130290a754755e53e25883acb10d331c332589961960c3674c779c276429d50b59a630d9d6ec859521896ec2dc2825c4b72049d36462c5c57f2c20832bcd28a18589a61f65793ae385acd5152152a08f3860a16b88b085ed8b715a16743545483a66993aa09a14ec5ac61dc509d5c45c4b0862d715fc376c397f71ce7010265976102578d90af3249d1bb21654b3a2f616f1feb5b0e1763246c8d362d3b1f5a9))))))
(br 160
(br 108
(k 7 12 0x33ab8ac61024e88d869abe30aa38634ff58c62c7597a02dc8932cff0bd16e7585c4b339c9d47408db3ae090211b74c46c7f2f55901524e96332c196b1bca1ad1712a5636f4ff0af30eb7861cbd5841d65659346ca50294816b446d8504f8816b4236a5947614530c9a361feb18fe28e58c3fc52a3a6f5870f898971cb98b996623657ca3b1e35a07fb46a196b6f5635c4b9)
(br 84
(k 7 11 0xff32c6393a07f996788c72bc62c0bfb1e73b16b89a60c7065b1e5d9fe8d8dd8c2a7663c34c9d8214d363d6b0d32761a6c7afe1c23fc34cc71a93c59d57c16e294cb06f439dd56847d19e7885ccf12de073b5278ae2698b982bd1b674c751c62c3c42e273b16b5863cff46c172c3830ea197f39c9db5218b50cb5ae2da8dc98f0ff50cbf83fccb64d8d07f91b754634cb98f11a316c9832cff46d7167563)
(br 78
(br 206
(k 7 12 0xb88f90f92b446ca50739020af5c47c8fa2f5a90e70c295a6982b58517a6385288d85314ac28789632362363f97a65ab2057dc317b62dc50c415e63846cc581d34c890c71762dc7385995e0741772ccd30b331dc10eb18b34c114c76a4795c4316584d33e4e1)
(k 7 11 0x5e9e21fe1a678afe30eb082c45c9e231c2d65fd7134dc71610cb19f2be29b660eb32c7f0d31ad58d874ec0b30b093e858459ce659e20ff32d099d61631fc6245c85fdd53857131c16142cb1b0e2feb89a6b9817f3c4e735416143cbb05c92e2ccf132c2ec658af0d6ac246db316f23658587065b52382236d4b0a11b3858d1896f57134d8f))
(k 7 12 0x2f673839d716f4c28658ef0369964687f91b2d60e6d688118f5c4854746b41c16b5ed171755a90cb1ce46c1736b4b8a8eb5b7a3e8b19870fe2d619640ae22c661c3f83e9020555c4c3962d488d87f564bd0b1ae20d293e6f4d318e8e81a640b0aac95a10a11ac2819e27c2144532c8d5c40c2428c38fe196155712f4b9))))
(br 216
(br 97
(k 7 12 0xbea7630eb5861d6b58c3fc304c299d63c30ab88d2982c1871cefb1e1cebfafa03046ca36c7ae25f51752c31eef8c10bfb662fed0a2e0c11e2c78588e15f4584304b90a917a78b429d8c28debbe17a6148d0c29a11f2d28c28f96f4c15ad571711826142a4b08858549963857f7143641283657f71417d5fd1d3526082c2609c52fa8e82c5c50bd5f5a91c3028da10e63c1283ed8f71446a2a1a658c3e4c16955f)
(br 125
(k 6 11 0x10a24430a3a122c095a0ab8e68e89db52604b1013e2997109f23d6f09f46cd30872c67142d6a38e66395204093e548b88b8b025e9b234213e3648f09f46c1ce588b70a38911c49f31cc1)
(br 153
(k 6 9 0x73845d7152c304858ef1b531673aae2e26247383547fb120f132d7f63c2f6428794d490aef8789822f623a658e15fd9d18955d5f)
(br 181
(k 7 11 0x1a69d9e721c15e2fcd32cc85a8e0d92bc674d305bda5216c487cb4260aae0b32bc17273982112172658e134d5f05e87c9821dea1ac21fe42c152658608556a4709ceaf88a842c73a3a2445c982ab91618e16337a659e217632cd908a95a04733ca39522c6b88116589e21a658ca932c16e4d9151432a4bb39c434b88658659ce2ae679e2858a39573bc7d)
(k 7 11 0xcf0a3962658c7147031a8e57d8715f5c45686582be4696663d872e4d302be5c9968788d95f0214b951caf8a60c0a968d82a86790a5cae269843843d4b2be5998e5485484697205ea3a1665cb8a1472e5b920457d8901ce429665cae26c8b8857c8f19e18e0931e49b14b0b151c7334c166639ce8e85c4bea960da17ad097151d8103bc678dac48b11f2488364eaae22b40b89523e49339c196c790b33c852e4c1)))))
(br 48
(br 97
(k 7 12 0x11b74cd318e3695a1d65c85c85c87217210d58c2295a1d61fcad97aac81b4ad324f11590868fa5c861c9f15e4ecbd36416b2e42e5e320c998bea3a37a1726587211b6e446dc52fa7082f4b93e42765aca595f6ec17d45d4b11557d8f216c49520bec02d28f902fa7d8da5699210d6f4d28c96045c8754c08bd234324ad564c1)
(br 125
(k 7 13 0x5790a64809f2bcc91b41928e8d9ab24095a0c72dc5d86495e1760d32dc5ccbb14db30e10e15f41c27c8bd62407caaeb5b121c2be8e60f9385c567415f324eb09f1264ec57caf34d8727409d13e5b82bcb714cd30c49ce1ce3f88e8deb726259d31ca904f9522b25e9b209f27413e698c76242e64f84f8e61f22f49b09f16e31caf3246b452cd6b12c0815e2f4c92b417a8d834c9f31c85564c1)
(br 153
(k 7 10 0xc5b1e73aae1a60579a6c7aae8baee35a1de1de39db910b18b39d8955c39c7fab6b58665a519d0cb1c2bfb8a33a1c2bfb5a0e71fe8e8bd8cb2e4234e12eec4abe3323c465c2f434dc30cdae6ccb1264d5b0cb1b21ce70c42c50ce7664d50bd0bf274569e2d985e8d90c70c72f4708858d79ce6a93ace82f473873b32638f10cb1a62dd6f30559)
(br 181
(k 7 10 0x1de39cc10a31ce6382dce115a0af0af09d4719d57d8715f1de0a91f2a395e29824ce719216f6f4b7304d307c95e42c1b2658be9767f831ccb17615a22a54820c5f09b4fc15270d7f23d5b34ce7078b821b93c5ad1f2778fa17e17e85817a659e27f86982dead9a69d8639fe7781824e8a932c304bb0b7182136384ad10d2a4d339c8b)
(k 7 11 0x18e42c31ca3017d4721e8a81fe43d5b274c7025cb943c1264e98e548d908e8b95f439c93057a3a64811e4f8e730a3684d97aac98265815aac8224af3849d07789f36e11a584a195e1932865784ea386597f57d8704f9592b4192c39723640973e4c913b2b457cb706b0ae0c91b41ccf951caf27428e31c9f1812dca914c27c06493e4e906192c0832c17ede8cb0c49d564870c087924c9b07c9262dcb9304d3)))))
(br 62
(br 181
(br 108
(k 6 9 0x19e09d2dd711a509d35a6950d0bb186de8de98715f58c2949d32cff0b90869525b82a4b730c1525b93b2ece70c31712f4fb)
(br 120
(k 7 10 0x5499614615e2f85e91e2aecb99e06195ede85c5bd2c60a92258732cff0cf0891c12e2de9a637a5ecc30abb925ec1924ea8e659de0b12b66b4b88e08d4ae2de85ca1a6984584598e1722ae549a661819ec0a0109d6ccbf96209d0d31b5c117d43436ae78855c4a932ce7)
(k 7 13 0x578b76b48691215e2dcf906d0ac8b116e738af3e42bc2dce72257103e53b3bc5f43e56139d5b34c0589cead8da0e70fcbb8f66386f4678bea8e13aaf8c3a1a0b727418f625576f4f90e756c39c578cb5c4d317d1c50cf674850b710e56cdd9636f4162368418f64e98e548698604ac95f15f0ac9a673bce58db5073bce63dc55c515)))
(br 125
(k 6 10 0x2c4638638af9766a824c5d99210a0892dd3b0c92bc2be57ae269839d7b0af1ce4f98e4e816ece8b7a762145785bae269875457ca3b3a29839c4b1863f97131ca90a917613b29457ca930c51caf857d8f2c6c39712f4d9)
(br 97
(k 7 13 0x34c34da531e0b72e2698c72a456417ac485eab2d2846d6716e39c69b1e6c82c5bb0d363c2fa77ac60e758c8d84f873a1a3a8698d2ac646d7d073abe46ca19161162bd3b3c408dafa8ea9655c2f4ceabe548b0857c7395e1d6699632dc2c673a766cb461712bccc8af9522b659cd9042c7fb3a1fec7abebf83fd5950c1fcbb86643fb3aafaae9980cb1ce8eafa2fa684bfa76ad8549c517f1b439d1557d87)
(br 153
(k 7 10 0x1ce1ceceaae1a61a6aba2ebb819259c64d8f45d4b06f443c3257b664cb45d5b5c45ecc18639b355c22e42ccb64c0e7665b30ff56d890d318e3c43fc739b2ceab235a5c43843c4cb6741ad43c85996c78c7814a65a1e3ac7f82dcbb09d32ce771d891a517f1996259d55d5f)
(k 7 13 0x2e2658c70659722b41cee28ad5c4d305c547051a16879963265dcb794329657c32c50caf51c2e427cb10cb2dc51c10e648b766c9d8632bc5334c0b132c930ff28c12625d7134cc727443c1e727420c51b1e42d0f32c6045f48d8a3b263425f5c911b675e715f067a36a3b1e2be8582bd472beb89a61a614b2b6c9bce6395214609363c354564a527414ac786a88114a4e9fe65812e5c85b952c789d09d0b963d7134cd9)))))
(br 34
(br 258
(br 153
(k 6 11 0x52cafae2181274fa86049d6ccb8ab21fe0e163d4b07caaeb5807093ad4afeb898957c024489355d308132c31ce12755967418b63ce0aae56caf85ed99302091275c1565a5034d6b56c0e18058f0234e12759d57dad)
(br 125
(k 6 9 0x4d84489f2bc85324588374eb0e134c3ac5acbb14b28e698e60d318e8e851dad2e2c08b21c2a193a1473124889d8e738410a095df0e6ce817a63af6be952171122d48b8b02564d9)
(br 97
(k 5 9 0x31e458c7a7634abe856856b4ab582b4588dac3815e4697a6c82a8b58c08bd5f46d2a43545c4d29ad23515)
(br 139
(k 7 13 0x5c8624d69622e4244d52bc2e22b6d699d214c70e705650b32d0f1591c261c604d299d18134a675592fa2bed68a62d65cc6258135a5f456470b3ab89a60b93f2374d30869a62c85c873ab28798e4e839c5c9815c4c4818e59843c9d11a658a39a6b890b1a91c2c7b3a13e5ec474cb5f4a90286b885cb125649d0b943ccb04e95e2445c9a60d513e69850caf09f2e4e72ccd9)
(k 6 9 0xe1162d99ce698698648b2638214d32a41762c4549ce8a856571064a3a2c25c81fe64ab6c0b5a196be83f83249d0d32b55b694f1)))))
(br 97
(k 6 9 0x1ad0bd6d42a82f49f15e2b6c385e9b22e267423a368bd5f4a97542b43d82f48695ab5815e4697a6cb4a1223743ac2e4a923515)
(br 125
(k 6 12 0x214c90709a60b8992c086cda54744882bcd3385770b597615774c2bce134c730ea9ad385432740af34ce103849d34c17a5ec4faee13e2f47331d9d039cc75ed7d2a4122d485eb02564d9)
(k 7 13 0x6995ad2805b214cb3c407310ad99ce6986983dbf26393a1523bd1504d9721726382444288d2e4af065ccb43c5647086841161c122598b716f28e578a62fe60415e44b3a5f40b332da11432bd4714352d7134c15734d7719d43cc72741a631c910699c914cc3842c8513ab89723aa6e4e1065a1e306638d35f40cb34d1d3020b893a699c2ce95204e9720acae650c9d3fccb0a90dd274d305b89f34c2c2578b939cb336517))))
(br 125
(k 7 11 0x1575acac94703059d31a8e9591892e2c08ba1a628e54851cb114a608d90d318e18e548d91473044718115970436571175bd15f15f62c50dff14731250dbd06c8fe0c72746cae22be23a2944893a42cc168c57d8727c2bc738d514707395eb598e2b26caf60408b12bc204b734c2de46cd32a4e1)
(br 97
(k 7 10 0xc139d4b0c7a9642d71086922ac87390b4ec6946988718f2c6738364cb3fc5fd0b57c42c2455917f57d3309dab60cea3a3857f57d8707911a2c2c783c88d58c5f4868f11c40d53e4bea2a30432cf13bc1e2be8b73fc17d33cc142d6b)
(k 7 11 0x2c4cf32cf10ff36604e996788f62bcef0c118f18f5ccb197616180477cc5b66699ce05198267877db334d0b073863ccb9ceabad615e0b90e134ce72163fc9d5643fc75abe0e7216ac863ce71feb5831a73b3a624624d1aaeaf8a60ff564316738ff5ac1fece98918955d5f22d33))))))))))
(br 141
(br 117
(br 163
(k 7 12 0x10d1b93c40a1b72604cb3c46cca18609a6375a129c5dcbd98317b306fc861ccba864342cac39772cc38a192ce98e5847d13f1873067f89f8ae306419161fe33ca76855d04f8a916a5982dcb3364b2817f2ccd9474d0b3aa08598d33061a63c6a198320c2f6648ceb02182b2957684fb)
(k 7 11 0x2f59d2d4a08f15bcae8ac96555c0d329d3f07d8ab9a6d19930648f523c9fb16b7814678ab22ca5bd410b2b16ae99e16f78c78867c679962ce5eb4261aee3162ba504cf0b39b223ab2986c1861d5b16f173575410574c95cc1924e8b532c0b5574c92f4614b882d59d2045e9b2ac818656dbb02eaba6495223a62cb515b23a62cd9594ff))
(br 123
(br 108
(br 91
(k 7 11 0xbf51c664d10cda8e56463d6545c1a22e868ac2a085bd932d61465a86bd712ca14668cc396a2deb5ab618d0de8b8b7ad6ac82cd9d1aa1aaac8ce8d558d4147451c06326da32d4b586245714727cd11610cb1366aa825798b)
(br 179
(k 5 8 0x59b1e56c2e6ce8c137e1936358956432cac9fe2e6173564b31636fd77)
(br 47
(k 6 11 0xce91e50cff0b7bc62bd170ff28e5f80af18c499922942b6d98c90435649f45c2943d81f45a992294931871f62fc9f51cb3093146173474c586e8592865dc712c2598c99b137e688bb8d55045cc62cbf5accf)
(k 7 12 0x14b2863edb10585172d6598fa0d191e658b197e2d619e65833c4d94b674b08fa5996a13e13e6082cd4b0b52accf059989564a38d5147304bf0a599e18212667a1a50c33cb332c1a24989b00ab245171c4cf13e35e3ec67c931af0d16058f23cb306893624c34661cb51a218f4751723ccb0ff14122e3fd6b0b351cbf0cd93))))
(br 110
(k 7 11 0x15a30228e8e97a0a1a2ebb96b28e578a38b59472f49114b0a18dab2819ecb96b50450d651c422e3fc2cccf52c45cb5ab630205bb7aa1acaaeb122d6196a38ea8d8b7ab295a54851c2cd6b0d531ea095e2860c49fe2bd17282599964e82ccbd05d8c2574c917d2ee166b595616f2f45796e15d1f6344b351cc1)
(br 106
(k 7 11 0x16b0ff68d631631632ec26ccf63c7a859cb513a6585ad5b0cf52c16ad19410ce97ab5ab2b9832c2e45c45519d1564897a8a824c0de4986e1598235e29c5d8cb17e4eb420cf52c2e6b59655758b05ac9b2f45ccbf05a99e19ea196732cf10c799e10d26cc1026d5d304730d116b5640791ad9d5056306306332c45cbb50c28eae83e94350463c3e98b5ac9315d0b5b3aa38b59595cc5aca0ac62e666d4328caf)
(br 112
(k 7 11 0xb71922b23fcb597e166684c591d33c2ba3451513a0cf52ca96042965a82b4cf2a56524c166166c496a18923c5d85496e689ea15a2ec19d2e6b096a5981468b8c624c2b49f17622a294b73440b528c5c8ad1ac0d7ac2388ad5cc1ed4b2cccf05a9fe11e2cd472fcaf)
(k 6 9 0x196bb82d6bb9665e9fe03d59351cb327c0a3474bb9960d266cd182ee388c16fd593442eea582f5770b563d6305dd4b17758d9d1c417abb8ce85eb5ec7ac2a085cc5f97a3162ccaf5accf)))))
(br 125
(br 108
(k 7 12 0x31c51c9f8a3b1e4f8ff0c1a8e5f86985f83ac982ecff1561476c4585bf27c5f1c52e20c33055959c27c5d8229b131c1fe2ac4f98e2f83fcc764c5c41836fc9f064d9d29cff5656720c5acf18c1027c7118e2fd1713f17e2ecab17c304714a5aee0dfbc616ac48e218e5dcc1565672bc0c193e31e57a9655d171670a32c6638bf3fd8b)
(k 7 11 0x1120504ad2245995e4e82b5650950d6578932a4274294087102578c7926448b32b4a92ec1fe2c5650bf316474b295724c1863c85682f2962d6b09925796a1fe1fe5b86385b90a2de214c15942dc1865383051d10a5badeab82dcc11fe1fe5aca3a7e5e8b582ac8316634c192558558d32dcbb2a426c55d7d05baaeb585d82dcbb63d412744742dcaead68a86485d95616b2ca63c752ce618449652dcc12bcdd))
(br 127
(br 120
(k 7 12 0x17a3546c8b985e9810b35ccd118b18723cb39b25f8b38a08504812ce50cd50b1a8651cd122461c61cac85dc8331e674b9a826896665850c5dd63674d8850c2e2538bf28cb508f05eb3aac986d18344a90d11935cc354d92242cc63c930ab1461712146a8ab64cd905cc492ccaf2d463cb1858d9d23c2c6152ceaee5cd431732cccb5040b356c085345910579665aab2ce98b5accf)
(br 110
(k 5 9 0x59414e2e63f8aeb922ba55868ab6599522d6312c08b59415cc9d0b70b72bc5dd670a362cd9)
(br 112
(k 7 11 0x7a81668b94132c9d08d06593a2ceae8be86ac48a08cb174504ad2a42cc2e45aca087a85dd9d1aab9aba5993a04e85a1759d059a2e1a2a584eabac49526382fc6d065ace5798b2d6054b165c8bf504d90ac96524c7a8d90d9056c930e25998e0b356cbf0a096524c624f57e4830c705f9766c8b89412ca49b161636bc584c9ae60419731ecb331c2ccbf2bcb5)
(k 5 10 0x5acbb0b5aba16b574c727432e2bc478b28af50c5c5672245c4a394a22e33a59d5b2ec56c6896b31cd9))))
(k 7 12 0x2d46582d5933642ba2ec936845ac5d8b51413658b0569522d423d5718b3641a2d0996059a82a3855ad615e619e21a30a761c0ab17f27d9d1d45babaa382bcab16eb59ea17e37415a54aca19e0a333c62cd98f18c64f96616b2ccbf36417f2ec5c56f27c5f99617e13e448358bf33c931430a3b6631eb59661476fc2cc30cb5b3a0d6d9b1e298354568d615a33d430a594718c51d6b2cd71049a864341c4568d51ac2de51c631475acb3254af45cd3)))))
(br 161
(br 96
(br 172
(k 7 11 0x39cef4cc1ceb895e05995e73b8604ea66308b18b334417f2e6739663124eaba1f62ee7787d87dbf60a516e68aee738739ba5587395d0e74cc39c7795e6ab3216b58cd28739330e75ac610bd0b58e76d43ac124e7675712d41a45b4d2972689e234a0f1266758e71841e23ac9b09986d705770b197a4ec1bc2e45939da32d57d)
(br 178
(k 7 10 0x16b5bc6a8345770eb62cb187b8eb2cc9105aafa1f22ba75a1a3162bcd506a8eb2c47c9223622de4346aaba34b520ef5ac28eae96b5bc2fa778be8cc9a20cf62cb539cab0579a2068b428b857ad6de839d8b0ef2bd5d354f50d50ef116b581d46a8aa688b798b1cf2963a8579aaae82e96a0c58af354f71a115e778618930b55f45dd6b39c870c59ce6c434c3e4e71deb5ac60c5aba17f62cd10a395e5a9ce0b7574eb2ccb9)
(br 181
(k 7 12 0xe770c86833a779062bd6f1731ee39cf11911c72e6d68b9b6a67571039cb93c5a10b90e76a41ce5a9eabe857839cf57d48687bade1890f540a6a9ee3521aa2fe559ea3465c4d097273b16ae83bcd0b3a09d39c34a684e77e4a50e71913bcb987c93a2ccb917d0ef1b213a73b8e0ef18c65b3ad4ac217f19e698cb8cf27e08716abeafe7389f9f603f9567393b05dcf53c461d611775f59d3bd63)
(br 163
(k 7 12 0x4341834ecfb5bc5ecc196f78c8306a9dedb816a599ce578354d196a344f10fb0e72bc0e761cb53c57d0e705c99e5bc434b7bf2418689e21aa3bc16a599ce57ae222e3ec1ea34d171f6d88bd8b099960c1eaceb0eae8528778b32e458421c59b32b68f5345a1)
(k 7 12 0x6487a87d94ad08c981ea295b55cc6859d6bc674d08c95dc09339cb9061caf342cc98b3d55d5c40d53d59d0d49ceb0839cf555d7d0a50b79625b85a95d0ccada1ad172b78b7aae2dab096ef483dd8b2c2d9b1215d34c5b4ae9a215d3bc739561cec58f116d16d6c45b4d4aba15d2e4b69a2b0b4219f2f41ea8b8fb55c3ed635f53b)))))
(br 101
(br 120
(br 172
(k 7 9 0x1aa0bd1242cc345631926a834cbd04e97ace82f49d354015dc1aa6782e4d10691725ea824cc166bfad62185e843d6316b3259d0e7354204344b90ff324ad26c0649a2598a38ab33cff1413ac1a443c34dd90d1714b939c85)
(k 7 11 0x3667385fce724c0f766d7f09d5dc5dd610ceafe32eb8819d6e59965c5cc5599ebbac67f83bcf70d1986345610d09a2aba760f719733ce71331ee454679de32e7f8634c38c92f461c68972b0ad60fe1ceb88172cc9975dc3dc2e5995ec34ccb88f0f739d7f50410ad68428438b3714585a52e42bc15edf9a34ec45ada6882bc45b7a1a237acd9913bc3aede8d339c2fed18d9aee584f75ac21c758dc8c9ae6778e761d47))
(br 108
(k 7 13 0x16f43c38a6249d0bbb2eb19fe16a07f274c33ac16e7f96f0a50fe14a5a99e7b88785641a2559eacc8cbac67f85a8a90f5324529ee36824cf70b59173dd7f075a768782a4f534a14a312549920528f567455a2e1ea68b322ba0c96746aab216b575892742d4594bb9a2b19fedb8878cb8bf993312388d50cba2e13a539c22c20d1694c48e26e9fe1fe5842d459ccf1612dc7107709719e409aa7b95e16e564b887baee5ad33)
(br 84
(k 7 11 0x2662e458cbd02b563664d139c2de9d9653748a8b1873a8e2de14739d7d5c421e738b79de559a617d3bc2e4434be91e17a2c62c6528b3344ff1a133ce702bc22c2e9476cc33c1b86d7246916d1fcff374f707faba504618a383fcf7595b707faba504618b2b6e2b816f3fd3b28eae859a82192619064cceb)
(br 90
(k 6 8 0x6a8a39a21561568a9a6778db8ef39c141584ef01fdb73fc679ce0ef4cc2e4c3868d59172b895e6a9ee192266c38a39335c4eb)
(br 78
(k 7 11 0xe23543750f025cf18a0b664ece743cbb0bd03eaba11e8b83e87f856d09330649de12e4095e6a859852959204dd3dc1ea2f4709123243242ccb90e119221e3bcb909d870ef16b3d45f4e70ef1ce4b80fa73b961ceb5966b8843ce706a8c91f4ef2acd307f95928eae86181c2b08ff4ec5ed475742e5416843fc3e8c30ff2dea09064cceb)
(k 5 7 0x67b421a21a25195e6a9ee0be17abe8bbab20ab34c1166895ea38d49730d169461cceac6b59de27651ceb))))))
(br 91
(br 108
(br 197
(k 7 12 0x9d634e11561ce1ba29873956c4ad630e30e2987f8709ce55a821663ac5c81666ab1a7087f96b22e7aae21774ec1febb98350439c28cf71feb5ac20e74ed570c389f9ce3fd6b58c22eb8845cd32ac0e72ed710e72acd5059b7a3d46a48507fafe4d83fd410f75ad7767565)
(k 7 13 0x878ff0c195743c7f93f39c5ec699ee2d618323ce705fd6b39d3f0689ce8783f9fe0698eb61c5d0e72ac39c3dc344e723c1f47b8eb4fc87a1a5846743f8b19567f88221e1467f906db87590f2de1ee5bc1a2ccab22feb19fe9983d43d48f3446e96109b2de1c2b084cce714630cff1c41ce244518ab2e439c9b354af))
(br 138
(k 4 6 0xfb0d52de7b8eb09d9d61ee3ac579c2ce957)
(br 90
(k 6 9 0x379611ecc919e7084fc24d8b2ec15e4d85e93329ca33543d41ea2c26895e7381eac5ad62fe1dc2f9ce9f8cf34c62ceb)
(br 84
(k 6 10 0x599a2738324f515e0ff11e599ce13a6e9ee057afa15ec5a2e2de3e4fb1ba0b7ad67b9ea1662e44ccab0d113b28e5cb322d686861afa739a621a3fc3fdb73160ff574a087fb6e62c570e74cceb)
(k 7 12 0x3ece10cf1c27581ba5d9ce27609fad62bc2d62b8af124bb09f8af26c539466a82ed3b1ce3d4dd3dc10a27c4a8c337455c9d992758105470aba2e16f2bc39d8b4ec2bd4705d8f74ec2bd477b44d09fb320dd43c9f8826dc9987d8e7147134af74c1ad51d730aebde2ed57070b5a2ed3b0999667390207c8b339d7f2de1ea0771f4e74fd6b34c9d)))))
(br 86
(br 120
(k 6 8 0x5dcf709d95630cef0b339cd1091081192b68204b3192ac9aa2762d651c5ac4ba76778eb1471525b4112b597d2e42823884ec972e55939cd3)
(br 90
(k 6 9 0x5841592ccd339c15656433cb934c2ca4293b3acc90b89a628e5b426d59040ac65c9ce09d92639d8b2662bcf73541525d85f4e734c3fc32eb2afaa586889517327613b27c619a63acc9584e1)
(k 7 11 0x9db162bc2bc7b9ba16b34417a34c6195e6a9de276758384812b20af374c30eb32439c7791517616b13b62c45caf2ecf735424439c6e85f4ef1d664ab209db127797219213b254b88abc52268738d697d135d508696632439c5ac8b8e72bc89674e134c9d0dd03fc868d268b7a11e1d61a4ff5b43ac578d30cf1ce68972039cff344b309d2de5f4bb0cf1927585c4ea8b8aca368beb1a2e27542cd9d274d3384a9)))
(br 106
(br 120
(k 7 12 0x1162d65985e8d916b5ccc33fc0acb1a6897a2d4699ee0b5ac6678679a619e0b52254130e2c66a4634daab233658cf55acab04e8a71ec6789d912619de1620892d44a84d97a15e689561a9644059274364956f4564b986f5ec2748950413a7fa6634437e4ec224c8b523e96d04913f09d1cc59564b52cce7)
(br 87
(k 7 13 0x594cf3d4778d300fa40966738ef0ef0f50f50ef11dbd0b327c708f2324d306e9767b93a0a393b0b95acb339c778f72d41767b8688558b5986348b19572e4ef4543fc3fcf51ee1761142d62fac626c266ac9470a38936bdbf051cac8fa2b25ab5ed484995943c5acac9474ecb339cd9)
(br 153
(k 5 8 0x39cabafa3660f71ce4eb421b27fa8210f39c364ff5641ee3bc73b7e1ced49590ef58d6b)
(k 7 13 0x2cce7043c1161c21e4fc599ce2ba0a39125e8f917f70cb0ad6779566987d8f710f39cbb0d30ab8f50bd166739a616b2ecf72740e134c7bae655d1503bd732ae8a839c2f4588c33bcd307a8e72f44fcbb3dc9d0ada100bb4ecf543cd31fe2d62d41b25c8244122679462756b2f4172b896a6988b82d4cf5ac23c4fa765d9ee0b334c4fc879760d496619ebe9a65a8558452c62c64d8b28a085624c6a56b2ccd939d8b))))
(br 176
(k 7 10 0x57b42688344af3846c97d1770bbae6d086c9fea083445dce12bc1f6bbaae3065b4326a09875dd730689e22bcc19b2a3868833cf71a6708698f12f42ba7b9a91f26c87b8779161de7cae6b587b87b9993ac30c3dc9f0e16743ac7b86197209f3dc759c24a8ab34d3b)
(br 196
(k 7 11 0x6c9fe1b23fcbea2e2d607fb7eb59ea0ff50434c3fdbf5ad9d03dcc58af3256f1fe9daba0d35f407d992b79a69daae0ef2ac3650d13b266be85cceb13b364ff564172698e39bd0ff6dc0f73fd5d2d6c58374f708b956698da1922d6699065483fceb0b91566996a1fe2762763895e2d63fd8b36565)
(br 206
(br 46
(k 6 9 0x7f87f90607a9a6324274e15f5a103bd6b34c3dc7f9b2998594f71d6c581deb587faeeb19570d919221e2ccd1564f1)
(k 7 12 0x599c25a83c5591222a4bd01e4709ea5a8548b59e25e99e0f15642d4f50134b52cce13243d47085accf3c4d10a39a633c19ed48679ea5e82d4d314733cc906ca662b2789860bd34c1e25e99e0c32d4c91470f1564d98041866c8c58af1e2678f61c20b319270a2a0d32f4a90619fe6c82f468ab278b8a0ef3446c8778f733c4ec38ec599e3ec8b83d56f2fa779a6b58e2066cbba825acf133c3ac2acf51e2698758ff36485))
(br 216
(k 7 11 0xde9d9a60dd4ec1a65e93b79c1ba9db764389d9652cc1fe9d89d9655ad631a10d13c43fcd917d2d4f50789de3646e83c5471175acd30f516b77c558b18c58d26a42d4f55c4cf2142d63bcd105957d4ec3c54703d4ab3bc8bad6698364ff17d6845ad8b16b2827899e1b26844ecf130c71)
(k 7 10 0x1b27f82d4ff0d30f533cef1413acf116f1560b5b165f4d3274352b797d0dd3fca916b1ee4ccc58619fe6c8678c90f73642b2778f7344f118b07a99e34cab13b0d95ac3ad5917f51ddf0eb1593c47a8759b2b882ccd30d957587215c5))))))))))
(br 171
(br 96
(br 125
(k 7 10 0xbeb42618619a23542dc2dc2dc31cc3694711810c308f2dd1d2742fc2fc9d13b17e17e5b91e186639927581ec618b75bc4cc2f46198e2b25b4b757c30c2dc324c331caf3740bd1bd3b0af14a8b8b08d513a4985846395e57cc33641a1344a50c32fa4789d04a95f42c4e97317d197274c317d1af2be2fdbf58cc70bf354e7)
(br 179
(k 4 7 0x42cf11d6ac80f127c479a6858d08c33ad3b)
(br 134
(k 4 5 0x538b292233c5f4f10afa66574eb)
(br 71
(br 197
(k 6 12 0xcf1330b757416a678b75ac8990f34cf50d116b226698b599e7883456304cd6b24d1305baba4cc10b19e17214b12685c92263e56b34ce71770d35941132dd5d57ceb)
(br 224
(k 7 12 0x3aa1dec98cd9171922dcc985755961464d776641de64c274f9624565850f56d41a633cf51de1a673b326a8698879ea38a2bc5ad333bc4ec998d1abe75ade196266f48cb917362ea8266778e72f4b50999971331849d04ccef1ce5e96af080e7274cb4ccd8b32be8b68b59a12fa7a89996b1a139c5f4eb474f1)
(br 215
(k 7 12 0x2d41cec7aca57c2dd3b0f934216ec49a20eb57c3ac73a760e71cc5bd910e71de30ab215f33e33c57ccf9a6738ac9de68836a738b79853ac5bcef564b568c067b42619de09330ce745c39c8b85f4e722ebb8b786a8e664445c8586388b2fa3e4e71842944d9a21173bc7586988b2fa7396aac86980f91845aab2c297d39c17d254b53ad5f4cc2b2b78738b79d69d857ceb2dd5d)
(k 7 11 0x19e19232c6784ccd52fa09f0b51321e699ea3322266a88b8cfad60cb63d335f42d452981584e70ac98645c326b7ad605aad6beb6e2fad0830cd51ce57839d590e75ad333bc2de2beb089d9d530a5ab4617d57c7aa662de5855d3ac17d834f50d096139c4cceb4744ec42c2f9932fa9996b564f1))))
(br 197
(k 7 10 0x10f3d442cf134c08bb5e65c9b3d47899e15f24c8584cc830c734424c24c9996b42cb934c2e45f85c8f91841ea4e8b9574bb39c4cc44c34d65574eb08785acf131c063ad66994e3c4cf42c4cc8985ac87bbe2bed797f34c4ccbb39c266bb965044cb75755f3ac6b)
(k 7 11 0x11d34c6c81594ccb55f46c93a2260a342c5ac8990f34cf50bf093344e716b0c32bcef35444c0cf6bcbf9a21a66ecad17e738ae853b7613629cf53ac5ac33c619062bcef31c3024746916b16b3d48eb4218609d4ccb5991184254614592d41a4d1564f1))))))
(br 91
(br 105
(br 173
(k 3 4 0xb2aba4cc5bd6b)
(br 74
(k 7 12 0x3023841aa2c8b93d439c44c738b588f3ece11332ba3d4970579f639c7a912047a3a2fcaf9f618b5dcac886abe9984487a8852c25c8478fb3255d3ac3ecdd2743acbe82e8891c24e84787a8e162cb39721ea1ba2e83ad6f5947098e05759d174569c28695219e0f22f4648f53acb5)
(k 7 15 0x16a16a0913e4d93441d64796732c3ac3849d2b42dec487395a18e2de5c8ad05f71c276c8afe14e2c842d7f14e3585a82ba548fa2d44eb122bab08ad23d8b07715e7d8548d90eb2d41b2c493a1ce56a1a08bafab3833c899c22be758e74340b91bc6e8716c4152364b90d916a8688593ac487395a3465756162db30738c90638fa2b4e12a41d67093a0f53acb50d111a08f3acb5133274d967453)))
(br 177
(k 5 10 0x858ce834461b5e3e8bf8c7113664be96131616130c42c42dc96c5af23ce70af8e731cfb)
(br 204
(k 6 8 0x15e639ce0c92544cd5b0c91e4eb2a41ba1864cce731c2b26e8479331595747d9927593a21e09994714d9d2b67589985c88a0bf4cc9d39cd9)
(k 7 12 0x5bceb0b798e5a87d82ed8b21a2b21864cc2767412630cc7254e70b7ab22c2618bb8b790d57d330c495f17e4a9f6758266bf98e1a3070b3a2091d5642d6b99336250d1335bc4cc9d96b62dbd27442c18e6e9f61a3093266ef861a1e47861b5e186bf9ce10d39c7d85842ed8b21a738738a6d98708d78619135fc30c9991e73b3a1ce0c339d0f0fb13339cc7255cf07d8529ce638266388d539cd96f4af))))
(br 86
(br 120
(k 6 7 0x1de39c5649d07598634599023cc33bc2b2434cb18673ac61862b612e2248f3bc2664b88939c27659cc33acd3)
(br 78
(k 6 10 0x3027d87d821a2549f2251738422edb8b5a660bb45daf021e579866a8b58d534c8f0d33ecef0d521e113354c7047912354d339c0cc91eac98610d33aafa6619228e778bf3eceb)
(k 7 11 0x3bc31c6a8e232410e73bc20e7354354bb58c1f66e8e10c91d63843241f6699c2be91e22e16b17a344d339c2f4eb4341631f4ef0d10b5a1a699ce3acb906985f4e72bdbb073ad6b1830cef324c72a418e18ed78224679a6478498c33ecef0c70cf112699ce0acb7619e2a433c95324d33acb5)))
(br 101
(br 179
(k 4 6 0x2160d96751756407893e69a163ad3b)
(br 134
(k 5 8 0x312638294c72a50b068a1643cf10bb17a17a1a643cd12a458c6996a1a22d4f139c57c2746caba4cceb)
(br 71
(k 7 12 0xf10bd1a55915943c5753b15d152de93a21e0d130cef2bc2ba3445e99122428eae9332d6ad9a615939c688879861a2d88ea869afa9987897d5ad630a90d13c422e879b2cc832eef8ac90f276ce8b7ab62dede93a21e0d530cef2bc17a644890f12fa5bd5b34c6c43647887f6cc3124e8574c90f51fca96742955b665c1)
(k 6 9 0x1c20d9584810b53542d429439dbb21617d39d632a4c70ac9991470eb3256f2c2ae8648d915d384810c7102364649524e8344af0649522d6ad9a62d616b7a4bd159345630d1664f1))))
(br 173
(k 5 7 0x13ade8638d91e2cc8b2ac62ba4cc16a7787797d2dece90d5acd3)
(br 74
(k 6 11 0x3848582d6c5999684f534c1c45645643e87aaba3883bc73ab23d5890579f2224589c2698738619de0fb77cdd03c9a630c9731c9d08b9f233c43c9d9ce0c5ade3e8afab2384fb36439cb5832559344f1)
(br 52
(k 6 8 0x2ec64423ce131c10225c6e98ede93a05ca267381f4c33bc33c172899ce11530cef784365bd2bc176738778c290d39d6b1a20f13bcc30d93ed63)
(k 7 12 0xbf2ece7043c8f2bcef0bd0f12d413a5e8698c997d4cc7896a1f234c5195e09f18e33cbb034c89274bd3d48f058cf128c18eb196a028ccf17c28cef1f43e48f2bcd10f10b18b54742c65e84b96aac9ce0d316558cbd0aca66474b515e7786788f0d92ec3c4bd3d49b0af11a0f20689862765f946b18678ef2bc910c90c91b257886985159345632d41f228caf1ea0b531c4b91526c1867794e2fc9d0f59d))))))))
(br 176
(br 96
(br 142
(k 7 12 0xa704e9ce13a7598608f16673a2e17a0f97150e90a0c79f6a38d6abe5f5d506a8e23322f47cb8a5f49d0e714e1ce618588f93ee050a4069bbace81f6d1b32e285cc699f6d681f6ccb8b0e90a17a15a214c91f2ea83ac3e4716b43541f6b99d61f673b8a4e8c210a68458857c8519e39cf96c410d17a6a9ee09d2c42545b4ce97a649d60b99660b30a2d692a2f58939cb5)
(br 175
(k 7 11 0x34663d6d3ec6e82e50b0c31a2879e21861b16a59d1a31a33ed3b3ac3e43485e85a8cb1cc6389d018ec49a1344591f2f294a1a516ac58fb5b416ad1917024cd33442d46891e1a53445a8b2c58618b50bfb1620c6c5af344b32e4e7)
(br 181
(k 7 11 0xce9de3646743ec7c9b21f67381f268b3a0693447c9cefc94a3ca0af1e3028d20dd3ecb10af0fb7241e302bd21a61a60ebba694c90d2b661ced18b72b60fb6b437e738ef6755d62435aa3afac082bcf90f96c45a8604c938a33ad0abad482747baba1ee1065cce72ccb9)
(k 7 13 0xc099232621a658739a156d7d0e70beb02d1835b3a2cc324715831b316f2dc674b6992c483ed6d18b6a5a15753b0e70c1aba5990d1f61f23746d077a2e306ae8c19f61835742e63d8b73ec410fb1b5b70778e71776748f21a15d39cb32bc0d2689e20fb5b4674344b30a53ecf90c79733ecb1714434ce886864b0e5a87c86e95e8b8c786d1a3073b46c1b6e7dafa0b92dad88c19875741f25285997231e79463cfb5b4d168547))))
(br 101
(br 134
(k 5 7 0x3c8599a63ace10c92d428e5acbd05a99e344c93c428edc8b5b02384d9)
(br 179
(k 6 9 0x1a61c2d08385b31734ed77574354758e116a1c22bcd9008d344ff2e5a10234d29a25cb1e78a820c39e21a26c98606c9c2ce98734d5f)
(br 89
(br 206
(k 7 13 0x5a9921a447423a5a88b17c710a51c2688ae8bd1041eea395d6445741c2349a21c21c2794770464485e8820d91a4831b328e575916ec1c24e8344bd3c4344790f13242d436eae93a294d90f10e11e43c4c90c093a294d911c1b25295d1022f423a17ad49121785e8821b216a2f8ae8bd6a45742f5a91c4192ae8bd104384d111c324344d920c366a38b5abac891eef82048593a3dc2ba4e8af9b209d1a4bd3ac1fe324bd3c4a7)
(br 233
(k 7 11 0xc7863db31a43f8344690d9294344e16d42ba6cc6915f1fcc3b2210f39c7b8a39d618f504b59e203dd171163493a364dd06ca2e0f751c3c55f3444ed5d644624625810f763c16a6c8bd104384409990f70c93c43643dc1a4f12e45f344aeb224781c28b8c3274344f106193a2d4790d10eb2d4c90eb1413dcd911ddf)
(br 191
(k 6 8 0x3c53b0f163c3847913b3643843c4c90408826c88e2163fc30e6890f0d30893450b3c42826885b9b27b8d99873adeb)
(br 83
(k 5 7 0xd907b93b22428e6c88ed487893b0f20f763c9d9b2dd86c83dc789b22087b87bb522eedc93b225eb)
(k 7 12 0x1b21d63847f20c1b25287f0f70f216a2095606c8fe1a61e4ab1f41b23f85a95620b520c79e231e6ca822eeae96b0bb9722d63f86c956da86c85585755b0fe179723322f45dd5d1041026c89ad486655d16b22c3acb510b1ee1ee3f8ab3441ce294709a20f76fcb59411fc55b6a0e745ca08bbabad48be418708ad0d910416a6c8274e1135a911ddf)))))
(k 7 13 0x5e86a8d93dc324eb0ae93a70828c6497a788384d10e12741ee5e9e21c208117a7596a3c4c9070aba344791472be6c88e0b197a788688f21e2648af9b219964c0e72ecb78a62ac57cb5ab66996317c08d2d4810e116a3255d06496a3c4bd1ddc70e11e253814a474b520430e708d916a302384c95741b2c48e10d9294d103dc69912738474b5089274ef11d187324f12f48f))))
(br 91
(br 108
(br 175
(k 5 6 0x7587f50413a7c9c56a4b68b584e9894340e2598a53e4e1)
(br 197
(k 5 8 0x70956bb8664ab6253b18d38a1c234a1c2ceb12aead61631992947c8eb7942acc3ada38541)
(k 7 12 0x1ce17b39c67070a82b1821a73ad69f8ce9a62760a5344ae8b551c2c6f2a827b89d88b9e507393627e59b3a15d1f42d49b4356b0eb1a663c3e4cf51c2942945e972384b6a820bf9ee0b339d3f5ac5ac39d8f51c1ee5c81ced2ac65296d1c2a08ae1a63fc13f67486ad6504e705757751c6bcb3a827b906db8186529813445b45c9aa15d16a4d8d11c4af)))
(br 90
(k 6 9 0x62c934ec474316b68449d5474592f45784ec3ecaf3444fc3ed732762bcc9384276648698c92f4eb0c596d14a6885b48e9aa06995eb69a2448434569aa2da384d11e4e7)
(k 7 10 0x28e6981669d9a60fb34c793843843741e47b9c257863c6e9ee3acbd0699a217d51c2be5d8af5ac30d1d2243542d6699a23c9ce8a8224c7973474294c09ba27621a579130af3ec2de2687c8d51924987d95e7b9c207da8eb98a395f1925e87d9810ae9a6708dd0fb2ba64a767586185c8c72f40fa43c89089474d50a53026e8618868ae96669831c69966374790759867c83e8c706391e2ccc32e4e139c9d)))
(br 108
(k 7 11 0x1410bf3dc62cfb0505af2cc1872ccaf316f285798b3dcb915d15d2bc2d55f08115d1a45c83a1f2468ae8910b315f3ec7d1c42ba4083e98b3e464b8a6e5a902f48f0bd794e71991f2c585389db1657cfb5b41f2a094704e9f21a9714715895758b18f1661472cc28e59a76738f71fe578e283ec9d0b34fc0fa4e8b534dad57ce1)
(br 115
(k 7 11 0x18b16b2ec5790f18e588d497a11217a6a56b18b344f105fb1607934cb305fb163ec34cb30dc638235ad2ba1e45ac4285d8ce1662ec5b21e44b5205ad5d73cc71ad19d574790ae976449c24e82cc8107db5ab6834cbd08d2cc5745515f1e262d6d0499ee8e91235a0c6b3a599c235ab6869a765f4575a91e462c574d32e4b5)
(br 157
(k 6 10 0x23a7782bd17384d305d87b12e8e98b0bb146579ee4e87782f51d31617e3d85192e7b96a14133a778558d33dcf1)
(br 185
(k 6 8 0x2ce62cf707c9933ed6d14707b8ef4541ee358b32742e4b52bce107b97a664146224f72742823196b3c44343ddad2d51d)
(k 7 10 0x1771de1de3c51d0519ee16a254479ded483dc9d1f20b51fe5984548f3bc79384634688c91990f73441ee5c8ad3e51508b92a3247c8ef1ee4e8778f71721ee6496ac787b82822f9de2c8b584496a2c664cef0b51412d6488693c51d0d3050471244f70f71e2348f96a419d1f677a2a09351c1362ac592d46a42251d274f71410b312a8e96d0f71a4f163cbd))))))))
(br 181
(br 96
(br 125
(k 6 9 0xda90d0ef5f49b058b5a1babe9a124439c6c94a16f4ec489810cf93f62cb7b52ae89d82958b1a95f4e7064b8a19d155713655f02bcd13742dcd49ce35264cd908eb866a85786389d8c757cd90c098e6e8d55bd59)
(br 134
(k 5 8 0x3462d51d05b972ae833d931332dd5b0deab6172ae9aa7b8698cf2263dcf1)
(br 89
(k 7 13 0x1220b73d51305ccaf9aa32c2ba6a8c718f2dcd33d43d4b98d10cb17e196639a678a1633a16ad4857cacb7e6a404989d2d5596fcd498eda857cadb5a159645c50c8b026a5b53862b25dc24cc76743445a8d4abe56dc13c43d43487a9aa16e5c82e45ea7e2fc5d17f44c0d25f9561163443d4428c72d55f62c1173d55f19d28ed88af857cc75c4b55f4e70f10d31b24d8ac8d10b92deaeaee374f7)
(br 197
(k 7 12 0x5ccd519e04796e859a605f90ec0833c833d42665b97202ac4777c6fdc74fc2ec5597e1a644d7f1ac0f5172e49a616a2dc45a2617f3d4ab23ce70679ea0d5254b907a9aa05d71cbf87a9a12e2688a92e4558d626617a1565b8cfa766991e7b83d43d4cf44c0a734cf542c0932e4d317617e1a6688699132d46b10b09334c8f39d5f)
(br 206
(br 53
(k 7 12 0x344ab0ee57ca3b7e738d29473267781de518920af94e698c366c56463a660f52bc2bcbfab210b3d473abeda9aa0af3dc34cac86a95e4ccef5bc2be3bcd30f71de6a8a387a8c757ce75f46a46a4e7226067b864d9a31a10d263ab60d10e717a1a424b9244da30559ce44cc7564f1)
(k 6 10 0x10a6a4c9b361f29983d4af2be326acb6a6a819e7aa261a62bcf70618d52bc999deb783dcd51ce11d2d4d30ef56c2166984747ab4673abebe85e889ae2614688be8d4b9218e724e7226af85f49b3461ce44cc756cf1))
(k 6 9 0xb29f264c3bc73a762cada9aa1ee346276ac8618d52bc999deb7834cef0ef56cafafa2de2fac093b05f5d96055b0f557cf1))))))
(br 101
(br 134
(k 7 11 0xff6041e434b3a63823cb303fc9d624c72a411e33d1309d3fcd90679a90dab12354a382ac8f19eadb2615d28ebb89b2dcd93dc2be3447917f17f15caf8d52e4069624c70c49725e93a18e0d36fcd115b2f4a939c1a62be67a1619e56ca39ee0de8fa2e5b115a3522e55f17d56c33a2b5bf19d6a55939cf1)
(br 89
(br 206
(k 7 11 0x1bd1b20ff56cac9e245457ce18ff07fb123d47bade0695645bd5b16357cf10afb6a3fc3dd6f02f559504f110d8d05bc579a63654716f17a1933c4d15641eeb7ababb87387f8648bd1135c559044d636355f0ff56cf121421637a7f93a2c634cf51e21635fcaf8ff39cc7)
(br 224
(k 6 11 0x15e2245a873b865f45c489ade0f50b99c21733fcdd07fb9e738d24e83fcdd15e1ce699526387382b49d374f709d2263dcd91b3276604c29972e657c6343fc730c09fe1f59156cf1)
(k 7 12 0x1a63dc5f47f9ce0859a67a8699c21fe7388e1fe1fe7a8f77ac1fc578ff3741fe6e86ab521a61fe6eafead8ae95b03fcf556c2b547171565b90e715d2a46caca63d970ff0899c23dd6f0b55f58510b1ce2be2be63b6a3860af42c6cce777cf10558cf44c2bcf75bdd3)))
(br 71
(k 7 12 0xe15fc39d5f0b522a9d99318d17e1ee4553b326e19aa0b196e6c9fe0a395e4ccef1eeb787b85e88934c0bd4544eb8aad95f5f48245f87b19e17a05596ab188b33d590d188591233d6330eaf8468b7b22ad9e21ce136274d516f1c30ef5bc57d7d224d301aa3d8f24e8699526387f87f9ea1fe5bcf73643540d56453b224678e78ceb0eaf8c08d51916755b3c5c1)
(k 7 11 0x6c8ad9e24545bc364d51fe2b657cf168c36a688365c10f713ad6a8e1b22f43265a9a2ac81a6579335bd5d5dc2d48a86788a9dee1833cf52b219e5655f0af14e11556cef70cf10ad9e2364ff0d30699eaad833cf157d7d26c3bc3bdc30699deb78c39633fc2ee67867ab22c661d5f18756cf12144cc458af0ff58c8a857d63294c7))))
(br 120
(br 197
(k 5 7 0xf5352738599fe17139c5f45f5c13d463cce8634e2ba6e09856a55f)
(k 7 10 0x15e2f4d3276276af83243da76ad86e4c78c7b5215f6453b39c57c5cd5b1735650b0d33224ec3fd732be37a6a55b704b30599ea16664cd91712241632cce70af17a276599ea17b58c2044a8e99fb31a59b0ed4abe16a1cc70cb7b2237e4edbd08d6a42f465c689667aab607b97a0b515446ae26147b18f35264c5c4688fa23ccf1910bd1742f5c90af42c7a42fcab3524ece70e744cb35659d))
(br 108
(br 125
(k 6 8 0x7fb7a6a40fa3841c2675c52cad4abac58d1830cf90b51669db1a276ac860d870a717e14e7c8b334c645636a55f)
(k 7 12 0x16e5994704e96eaf8598d4abe7c8af85f3263165b85b9ea2be0c316eafa1a1592bd6f3167c8b185babe3262dcf518b0af254f933d130b917e0bf14e408c72ec7a9fe17f26c5383799e11e2ba649632fc2f47c84e8c92c65f8c599e558ce90d23a16e3e53313f19ec59a67b84d88695633a13a3784e96a09d2d42747d644b309b016316c88254af13a166b197e016316c88bf0cda910d3162fc5c85e8af8aeb164e9665b8c58af85f95f62cb34ece7))
(br 138
(k 6 9 0x9d9c244c57ce1870997386f29ce0e747458c578b79ee39da90ef0b32d42cc9d3859d0ef2de574ac873abe7d80b339c690b3674e1030a598d1384e757d8b)
(br 90
(k 7 13 0x9d8aeaee08d22e578de598322408de0bd2249b15d077434b90af15915978c470bfb86c88428da88e645a92765f4b339c5942c62747d11e56c9982bdbf4fc67b3a3ecef01663cb7e6a47d02a8f28e8598591a209b1ec6747d9662dc2cda91e5590594b99663c9c219e7798e05eb3a8e98b0bd1441de3ec8e98b4ec13662cd31264cce70bb922266ac899893474bd22428c39d330fb21a505631ec15a2acaf33cf7)
(br 78
(br 99
(k 6 11 0x3747d83758b15d03eae25742c9621e4b30ff1bae39ea1ce58c0f27a8e71ec3fc352348349c21f63c9ce3d4b36740853fcb30e12dc2b2c88e164d73)
(br 123
(k 6 10 0x69a76112c789985bd592bc2ec7b015b4217a9991238e136bf8a719215e5d8fa15b28e7c87b1a12664491ece84ecb9a8e574fb0bd1a93127d5e305d8f61c23d48917417e448dd2ad8b)
(k 7 11 0x895c4c793b02f5a12667785f4b739c39d3f07aa2645c6f4c89de7cb3a06f384224f52260ae95e70a2e0af51c6455f15f266382a08b88faac8d4b865f4e72cc2be9d9f631e6743d47047cb221661ea4485b9f270abe1ce166674449c20b89ce4482dc897d4f55758b)))
(k 5 6 0x3ec4ecb79de42c67422c2dc5ea16c59ea33a0f562dcf0f51ba69862cf54fcc7))))))))
(br 197
(k 6 10 0x39c7f81836a434c63cb36fce75054b0f50789667f8282c190b2cc21a5a82c659b7e689261b245c5a976738858b528210b39d1734d5f0f70579c2ce83846edb31feaf9ce07fb3aa09713d46a43fd6f5955d)
(br 134
(k 6 9 0xaf91322e15f22e3fcd938422e4ccd90698bb5dcc11170d35dc17e8e8b252cb53dc15f1a921e4a8fa599170d1ab205993f575592bc31c2b4599a6af8225a30d361d1d2d4e7)
(br 179
(k 6 9 0x15f08b8619e265a1e1e22f4574f50ae9ea638ae8e116a2be224f132d0b16317630c2d4274578a0ac6789667f86982b2da999504ae9562c62ecff15d45cf7)
(br 206
(br 89
(k 7 11 0x6c84cd772be78810aaf9e202c90a608e115f3c4c742c56457c4cd132167a8a395f22e0892750b384789a6057479274e115f2b62be505633c4ff00f23e95e3662d55f5742246c8224f50e117b1c2d7863ae63e93a2c65aa821b357d170b503495e6087a858c69564f1344e7)
(br 53
(k 7 12 0xf72ac618266cd9cb2dc558c334c1a47c8c11ee1c357ca39a6438a38c315f57457cd48e150457d3327430c186778f75dcaf85d8c33fd630e709d9de618778e770c1e444877ac622e4ccf75f40c12bcef0af3dc5cce76642ec4b9fec782b2608d33c41a6448c139d0b)
(br 71
(br 122
(k 5 8 0xaf44c31d3366c4cdb30c395e0ff5054b64c1e26893305d93aa085795f266aeb5e22e57591)
(k 7 13 0x1471e228e7b8e71540d2d48d1ab24688a9c213334c3fcc31c42beae933039c891f2d48af9c2a093a13f2bc7883c4d78e2d48574af1e22bad48d216a624aeab20ef61c8ba3a648698e10565a357cf142c0d347468caf51c73cccabe1336a54b63c17aac83850b57cc3843cbd1c22b67798630e2b2d19a24cc2f4688788791b24b81ce5bb464ec7b50563))
(k 7 14 0xff3d40f919caf10b0ae95e4ccef05b912738408f9384d30348c91ec1e4af93325cc71173424cc1f24d95e7b93a13315f39c8904b9ce3bcc70559121ec2c65ea3a17a998af3dcb507b94e0f72dc7c9361c23dccb364574d08afafa1a2a38afac62be196be99963d151a131e1ce1fe1ce344895054b13b56c1ce8e8539ea35a39da957c1971b24ba821712d4618b78f725da3564f1))))
(br 215
(br 89
(k 6 11 0x5cc274689333d44cc1b270a2e6986fcd122e30e58d410a0b1a63c3a8c787b6fc56461d476a5c314122e18268b320ccabe8bafa7385782e270ae6638b50af04ec9d1cc4ec9715e478a33c4ff)
(k 7 11 0x2665046655d17c45c34d5d1dc16e7b85d84096a739720f71ce2f8738f71acd105e8af3dc2745dcb539cad02ec698de1b21a25a95e73851caf3dc1764483d4a31864b9fe4d83d88a84b8ce6988a8578ce1ecc30a39e7274b19651c92e22ad8f0ff3d4a33bc58c56cd0858d4116f574af2beb282ecff058cf130c699de9d8664ef0d1a8e45cf707b92e7fb1e1ee0f12acef15f1de63851d5d34cf50b190b24c0f7505632ac574d339c8f))
(k 6 11 0xbb861abe7882bcf10689ea63a1602d5b351d4126615f3d50f13342c57d1734c2d430e2fd3b31e789fe04291236458c238bf2d54103c95f30437e2c851d3b224f134431e2055f45ce7)))))))))))))
(br 192
(br 116
(br 163
(br 174
(k 7 12 0xbb8bba3639a69c3adbf5fc3164e91b2aed0834d7f0bfae278cb1069afe738bf9615dc1de60ca317f3cde7069d8b2ee8d9610ad9321e6e78cab66bf96616a1ad1cc5a962236664b0aee64b5e19242c4ec324638b73ec7790b28c5fc8585b9926998366c68434d9516142c1d65189d8b734cc9063216316d9870d8b0e72e56b0d6b868d9612cd87)
(br 176
(k 6 9 0xd92940e4c10648c9b72ee85a834d176a48d1b40b2ca860a2e1a631c6084c9b27db32039c992ccc79b204ebd27d9820a5264ac86099613a6382ee578c1774c92d4bd08585a962564391d1154e5)
(br 171
(k 7 11 0x304ef06397d3043365f4c15bcd30ef18534c1ca34db90bb9de3cc73ab2d18578d3654b50c70cc91b68d7705b9a618e79ade17d2fc2fcc75ccfb0548be8beb6e3698b304ed0ef1c11ca6742365eb2a37ec2b360b570434ce55f56b)
(k 7 12 0x18e7d8f368c36417d68d772d40e56bd6f0d91dabba36ce86f45bd9d66c18e798a31a6d78c28235af5c59506091d216b9a2e18276afe177216b981dee0982be8b8b2a10b37e609da10b5cd1764d5907f97d0ef09d3fc5f595042db95f5872d41962ccff45c05aafadb98276b261c316ac38ed0b98b33fd175fc146658990e72d4de9951fe1ca0b32d41665ab7a1a6ca9e2e191b03bcb570d7d5ad5b))))
(br 172
(br 174
(br 205
(k 7 11 0x9b8d3863a6e4eaee0c14dd7331226e8d8664c11993b4d188691b67446d7b09b982137304cf0e77ac19ed799f28419ed796e26e87ae6ab8cf9a71ce3fc2fc33a67c2e50855c4fd9d2e69b9a72dc7044549fb9a6844fd9d1a7615bf5ac32ede8debc610f65c5adbf7357f)
(br 185
(k 6 11 0x3fd6b2fe1b34ddf5063937304654dd0d39e7274b193781cfa9ce11b75433c3ac67a1707dff079a6e5a83fc679e633eb5ace19d4dc5fd991bd30a2c617f31cc1755a72dc87aee0cf4dd0b)
(k 7 12 0x6ac275b35dc37e9f846dbf58c0c137ab59892dd7768c5dcabb2e10f6cc1cebb8eb6fd7f06e8c12c6060b125b86f53f0eb6fca15dda31bf21e55d970598576dc6ccaf5fde106ccf199537467b7a060b46b5967685c30cf2ae5fc55c59d7f0d9afefa8b39572fedf98609d4dc59d1b1ab37ebf87986fda3324ddaaebb8ab8709e73560b324cab9376fd7f39c4cc43c6ad9d3469b864af63566fd7f060dc13b2ca87847647132465dbb6f567625af)))
(br 114
(br 181
(k 6 12 0x1f615e0b52bc6c9fe3bcc30cf42c0ff244b087f9e2fc8c103fc917e460b1226e8581fe5b87db666183fdcb3b2b18ad9a6bbb4a0bb0b32f4ff16e33c1fed2b120b73fcc30cf42d730c31f60b730cff0cf42d9b)
(br 139
(k 7 13 0xb99962e67d860c32c832f4678d217a33c570639f632c69aee17332c698cf42c182c785bcef21c23d0b067a16b98e098d0bbb1257afa16156c2bcf1ade0c12e46391b55c2942c23988d9990ff585f90dd78c99063b12584af1bf685d31ed7840b51b49910b2958d694c3)
(br 125
(k 7 13 0xc3584cbbbe6cc2f6b095e0c996a2bcc681f4b5675af0bbb3a1fe2dc2dcaf19d26561695f905dda52d42f6d2b761632f6ef9b3182da8c497b37ab387fb2e2c65dd9d78c2f64cb420a5264265b30c7186348528b70ab96e4ecc31fc16e418af05b9062bcb5305a317b17b7e427eef9b30bdb560c7375df78c0c2e8bf24c88596116f2765f5892bde9)
(k 6 10 0xbd860b4e32cc497f060a76ab84dc6114a15a2948334275869c8d8ad9162dcad06e86eba63986eb4e4c9fe196624bfa160478b92942943a98261824c4785f9f920cc33ac1766c8758c4ab6619fe42cb5))))
(br 108
(br 94
(k 7 12 0x79b4630c30c4fcf31ceb58bba2e177694e08dd13f382528d222e4cce08dd11b38252830cf121a46d85033d6b3cc758fed984e96327e1fc3487885d0c22c64fc7105a8e23f8d288b93a34b0ace81325d8c33fc4fce71333ad5b05adb51b42d58516b31a61446ca51a45cae209d67445c61858424b7e4ecfb7340e64689b18413a5988f09d16623d6f01c8738820851059d845612d4c1)
(br 134
(k 5 7 0x33c59ae60b317267b5e8b837a368b9234c304b8b30da61827c7104fb0a3688a13e1b4388b9234b5)
(k 7 12 0x182b99af03494a1865a96626e15e5a9171f64f8d28a11722140b96ccad93e468d28a13740d48aae21ba117337069ed2742e66949f235851146d45a8c99f60fb5acb791b2cc13a3f95b0879a5734c131c4ec2844c9b31827d8608b34cc3040b356ca10b7973734c16f4454ad8529661a64e8d9852982f7834c73196dbb4a8bb3239a14a3e83464fb265a8b5b6a2d6c6ae209f079a36d987fab64c8b56146d)))
(br 96
(br 94
(k 7 13 0x17d32d9d08d2d62368bb4a08b4cc32c4ec8d0cf1d62fa739426185f4e709d3bd1704292626e6e8c73edcd0ef0d295a214fb09b19d0da1ce4e84744d09f0d236b4a50809f37e7d96b1b5a50f3214ad31c21e8b93332c6106d0cb5bc3cd1b18e7687987593e0e73c439d6132c1c48b8f31ce0833ec284f327c2ae23c9f136284c331cb5)
(br 184
(k 7 12 0xad26645c336dead62fa1e24dc68d7f069dd9382cdad6de8b5b6a06185931c31d330c73c5e30ee15ed7b3a5a85c88d8c71b418ecda6613e31c0eb427684dd771af2ee14232d9b5bc274e184e98e3ad1b0ed22ebf870d9d0e1b3acd9735adcd)
(br 194
(k 6 9 0xc218e5a827c9d04f93a308639da1330b5b827e5b531c7896a188678c704e98e3082d6da85cdd169cc72d46d)
(br 204
(k 7 11 0x699924cc22e4ccc92146104d89d93e294fb0beae65bc09f274d34ed170deb121a6cea66e684ec3ab4a474468d28585a56fc4288d3ec69434c8d07390e26c9d45c35ef28795896d533026ee993e46823da52942f6ab9613ec2e6de8df90f62533157043cc7236b9b121735dcd7ac2087b6ab9afe8bb9a336122be81226993e8d8c73b46d)
(k 6 9 0x6bcb98b5a3616b16b62417dd166d6f0b996b7345aa6e0529f6ab89d6942b44cc9d11b3b4294b56d43b4e683b51b68d7d)))))
(br 90
(br 184
(k 6 9 0xb79d64fdab0d317326ef19af5dc68c68dbd0d327ee68f115ebf842cb71170f322e4189b95ef18325a33c466c32c9d15e2e6d5a66c984546153f66c39c5909f98e455df0d32356b)
(br 194
(k 6 10 0x21e868ff17b0f3654f132c5acd313f0b59220b1ba2bbb5e16b30cbb8bb9d6b984cd7766d9d16b56c1164b93f3b4c7)
(k 7 12 0x7f8698af31ce68c9b46de856cd1863ad6de93a2d62d6fa9b30713b5b50c98e65dcd5afa0e719543c7599608315e7f82cc7139c0e4eb02cc3939c6dc25c599062bcff1d6de8d78e70e709d45cb5ab627e768da6389f84683a99227cb31773acd343427e27ead9d60ff56c32a56ceb27443d6332c35e9f89f8fe27e7683881ec990eb1c48b0832755b0ed16b2fa1177558d56c6d31cbd)))
(k 7 13 0xc72364cc6ccfb189065932b0830b6a5f40eb214c91642842144e9922284ccb932646c695616cc46cca93322eadb3232646c13a2b51b6cd850fb0c35fc18e7d863a2ec9819263b36b5ae21a637a434b88fa3240da8a8eb2b42b6458b198e1160a346ca133cbd0c68d0b4a5e84c8912b5950ccaae196c9a660698c313f15a459ce868654764b915433c8d5c4655855acf1))))))
(br 181
(br 174
(br 195
(k 6 8 0x2bc77a2a0af30c4ec579a648856cd30af1de609460bf9666ec6fd6339c1966e9fe6c856c9fbf22c2e6886b4262d9f)
(br 205
(br 212
(k 5 8 0x31639a7746d28cd38ad85fdbd5ec56d9f81469c8a93f2b637a4fc4fcadafe2b6cfb1219f774adb5af2985)
(k 7 12 0x8a93f13f674c287fab62fe6543cc2fe2e53721a73bd6508caa250adafe4fc7f85fd3734e2e30b8d6de833d0d34c19e798609ce19e7f9725b8e68772f62f6d0b7e079afeb882fc3fc8b4dc8dbd627e216bf9a73162fe364729fe5b8d188ab160dea6ece98b685bf7244fc56c9f8346ab97f4de2d2dc1826189f9e60d339c79b7615e33c9f8ef1fe64833d370cf4350b6fd89))
(br 185
(k 7 10 0x17239c858db9b342af18ce8c2bbafc87f93f236ec89b87fbd64edc91a704fc7739d0b9c928469cb75c43924c8d995e0ff2666849d15ede8d3236ca85889f99211b854ca9c269c67471da16dc7058d19f34e33e9d8db9a11956f49f96e37a0ff2753f59de9059877a6e9d8738ff072b4e658b509d384b7725ad)
(k 7 12 0xde93b13f1336f5bf13b13f2dda318d1bd81437adfbcad49710b51a35dc27e7386fda33bd156b46ccbd83a6e49898546f5f568c37efab16d0863605099b7ef28305bb0c16cd9d0678dd31c608738ef455a30adbca1ca13f31cb57d413a7384e8b53bd156b436e63877a2aca87782f6efb9a59cad85eddf34ecec2a33afa8d1b2ad0bc20bf966738ef0ef1893746fcb399ede86fda72ce18214267b463eac5b4256dc3))))
(br 173
(k 7 11 0x5993a4fc19e598c30cfb0e659e21761322d4b30c70c71cc5a9867285cccb11b30cd93fc1825f83c4bf34c22c30c4587b22e728392abbd26099e858bf8ef91608b17659a7e2fec385853f19e2c2bf9a613f4dcbe85eac2609ce0a30c32b5371c21610c71a64c8d68e562470b4a18634dbb0c3324b5069b3661c2ee7885e9826485e8e19ca6542f4264e5585a532cef)
(br 171
(k 7 11 0x33a0af30c779ca0af2fa3bc659ca1e615e739b25281ce5483f97a392c29b2030ddf1fcfb216729ba30a189674394588a96cc614d9c262c86e4435893647891a0f12fc3bd9b072aface9852e6bb99e10d32431e5ccd28cd962c2bd216222af4afa17d794167695e92f43d2d2b0a1f630c26e67a1672b4237a1a5684bd17336a5f43264e8c999b2e6de9523265eb8219e19e85a1a08f42ce5624c1)
(k 6 10 0x26c30e42ce569434a868b99cac487286c5f5366674b505ab12f09b918d06cace2dcbb19eb981bf7857b3042d5b9695ad))))
(br 157
(br 174
(k 7 11 0x275950ff6841a73365c830d7b4dda155c5dc7d46eb2ab08d78b32160f33653705edd3306d7859cbdb5ed996e26e34e3366bd0d04e8b7375378540b7375377d5a10851b30af7ec9d06521a388428429822d40778b24d9821826984f8699de7593a589923fd89)
(br 173
(k 7 12 0xff3642fa2e8beac26583fccb1a50c15f4bd3241611ca5f9d639c2c2be8c93bcc30ff0b79161613fc4357d58ccb19217d6dcd30d08bf16e758bf9ce16a77986ca83fc99065932cc85a992192027d7d32d0f06c9967f932c9843c738ff2640f16857330d7f61c0419725f8b70b3060b4664ca323d0f17d39c24c619de0b99b2659fe8b81a6868b9304ed)
(k 7 10 0x614728614cb22a1867283ed8f3666c94a0698a6ca8348d1b3a6185b8bf3eceb061a6e0d345c9d3746241e6c784dd636845bccd877ac6be8bb96168cc30c309f34c3f864cb39a649863cbe9a6b7a2e17e06997e4e8ba31217af49a116f34ebe8e62fa5a9f60da6847a4d098b10d1b57d3b4c1)))
(br 139
(br 190
(k 7 10 0x34d9719ec483959358416a1967291d09d1da173694e5685890659ca47439db758419e19677b6ec9ab61ca2ce56cc11a61770cf6746dd5b39424c85977049b6ee58678b798e5dc5bcdd66cc15cc42c66442ce532c332608e530c0cb42cc134db306250d04eb12785c10ad93acc98212634ce564d57)
(br 184
(k 6 10 0x6c867b120cf78d93064862cc96254b5740c13b4d986d0e71de3fd331b31fe8eb12332146cd9af06387f942ea818ef1b328787f96eb9afe23a1fe999a164d5b)
(k 7 13 0x3fcd9182ad83fd8907fbeec983b411b69461cb99966c8e53fd890ea90f32ab99335fc16a6488d9feb0ab613332c618f19b321643c6648d94ad08304879a60c134c618ba0cf28c2365098652b1e18906246d66431cbd04eba26250d734c106397a1a68696a64818e18e518b79a636869a66609daab84e8639661991c2ca9893b42e6bf96103ec69b5e61c585f56cc7fb120d3274434b096aca9921991a76bcc3b1205799e698ff46da157577)))
(k 7 10 0xc9878b2a30c342609da1824349baba0c31f61f6b396152c5fcb790b1e639c18f342e69827d8152609f6beaae0c93c43067f9b216f1ce3fd774cc11b6cc7fb125fc584ca8e1b0ebe83fd1b11b6541fea583ac933258760cc356d1d))))))
(br 121
(br 172
(br 96
(br 125
(k 7 11 0x2bcbe9a51c46497a1ce6883bcb79861ce24a6e16f2dc29c09327c952bcd903656f27cd346c30a57429cbd37409f1b4b3057ace64cbd3643bc5b85b9ce6895613f2844fc6b0ea8e22b44fca11fc06b29485344214d305ed3f3aa5082bd7759c27d93364c7)
(br 89
(k 6 9 0x1834fc1bc619912e62e60da265b34dd7f05b93a2f6558326c8b860f74fcb7a6e5ccd91c313b1c363d372e66889f8af39d6b)
(br 179
(k 6 9 0xad2ee63cb78ce875b12be857b5e19e18e2bc186418d326e67b4a1372c267ae6b58bb91b2e60dd1b24f8cf4dd5d)
(br 80
(k 7 11 0x538cf55c2bd7f0c999e364614c9ba6704b51af1a35bc5dd934cc4dcbf85fcc946d5d15d069dc761418ec89737056b7b434ad193312a266cc8d197f574266cc8d1abae985bd332ba35e4dc266bbafad1973705890998ab27c5bc3c8ae992758619332d617f2d69ba173aaae8cb39c16a5ac39d5d31c3921dad7b465acf133c57427c4cc428389d5574c7236274953659d)
(k 7 13 0x15a15d3263494e6385ac9b3c4cf04994e19e30c9b0f21de4c9a616e64c266c99366c8ea85bc558f15cc39c8eb5e14a0a23c8c99b23aa348bb96f66c68caeae6e88b78b7b9a2ded7b760c323a5bb4a3882b46921c10a1a4c713f16b5fcf142cd1)))))
(br 108
(br 196
(k 7 13 0x133664177665af16b2ee9baba1af133704bd02145b29432ad78fa27e478b334468c5fcceb3626ed7aba33a33ae085287d16f2ee4785cd6b2ccd10bf99d66c4ddaf5762d2dc3fc3fdbd05792ad78ae9d60b32e5154ec1cb37a675e90efb7a5dd996943fc70478dbd5746cd951774cdaf16b32ab9ace1a235e5cdb51731a2ca86f53309992a3459566593)
(br 176
(k 6 9 0xb365416ed28c9b3a32a1b5d52f43744fca505dda55ac735958244fe2513f3461b5d53442eed187396565599)
(k 7 13 0xff35e2d65753f3262ae5746956b16b4cd8517f2e613f66d6f09b89bba2ae8cda66bb8598c288a26e10a274c75746643253f06194646ccf09f16b33c30cc97ac072de8bbb0aea92a508678a50cf29c2149b0c70bd1a25293f0c723a678fa0a72f425c678cd8714fcd123c13a4b8cf14a1375c4ae93e5082ee5cd375742de8dad65996e2e60cf0d1645a35dc4fcbb91d5ad931332ba15d6ccc19e330c60c4fd6b4743fc33d6b34a6bd7759d9d)))
(br 120
(k 7 11 0xeb0b35ac2cc9917717f1915acb3033cd1186ca833d0b1855dd6b59dd90c33ca5ac34a68833cd123c3448589d986cab5e10b6556758430a678990952b4664b89920c9b464cdd50cf1671a44c8599671335ddd50c95c5d9133132324b8b4216a18d33c6915a1a64cb0a5e89987532659c31d3f04294e1ee4fcbd0cda7e324b533c42c7399110b5cc64446d735acb33459d)
(br 90
(k 7 10 0x2ac33c9534c624a105087f13f254c7058515254d326432c32cc70b88f2312b797d34ced04a8ae93359c15c3127baba599d610b33c32a67afa0beaeece9895bcb09a6648214214d5b26458214930b739d3f16f06d584d30b31672de0b58fedb8835848f0cf057106599fe3665c4b93dcd1)
(k 6 10 0x69932266264e0b122d63ed6106193a0992bc699566e82663ed99624c9059cc9336c4831c578d32f40b31f4930b327e4289f9a668830ceb1a66e92214232c698ce98918946c13759d893acc91d9137624dd2755d)))))
(br 174
(br 108
(k 7 12 0xb389b83ac5cb665b8304c7325571370c713f3369b84dd3f7ecc903d5af0c5b5e5b97237a2ce3dcbfb5e4fd376cc1836bd673fd890af16e32459cff4ec7c44285fcb36fc5dc5ddad2c2316316d6afed487459d2843065dd612ae0ff39a62c7109d2357f6bc2fed6965645470598d21614fc991922ee5c427ef4b5ab986747d9fe0af454c2b16cd86e8c11fe0a3304cf0df9b70cf20c2cc9928d3f4dd6b)
(br 100
(k 6 12 0x19d3123b21d66ac3ad3f15e3dd8919d13b625d10990b32ce27ed496b0eb4ed892e451cb5ac25a82659d085132e083ad3b2d6c493a14e33c33c23ace3ec15e6e89f86399e759422362ac31ceb2ccc1)
(br 92
(k 7 10 0x14716b6840c35acc15c45513b2d6b6818b39d6b3042cc5ad677641824c826e508b3305716c4305616a41657649905798b5fcab982585990850ed31c6984fced2d459c4fc33daf167684930b3b5e2ce9b96e3b4c10d30c13453b0609a218b304cf02f4cf62d9b5ad89)
(k 6 11 0x688dd38627ecd85a80d14ddaf7b426e1da63b5ee8982b282dc7fb5e9d89f8a117a32c584d30304b327451c28e5b4c1814c4ac26eb520c7352d79910699823453b0e19573056566499))))
(br 171
(br 108
(k 6 9 0x2de32459db30ca93a0c1344b963d3b0d102e4d16ccb7063b2a6483ed1b172c7aca16a0cf1f4d11f6a383169d8624c131c2f4b75bc1151f424cb79f65e95e16e2ca64d8b1421376256733d6b)
(k 7 12 0x739de2bc5956704aaface8b2ac2068a762fa8e98278834c15e8d9ba077b5e698d29ba4a84e8be8dae084cc6d0dd2559908509b8c7594b5b4a68982c483124a96a1373ee6785e85eb2e65867b5e508b585bcc134c5accf05ad8909db123598268b162162d49d96b59cb9059d6b6244cc1de9d9651b59909d9650dd5ade92542ceec84e84eb82c497a1670fa2bccf03e92a2e4d306992a1a65e9820b75bc679d65a875a2a19e19e3e9673c4c9))
(br 165
(k 7 11 0xdd2fab093213f60c1893fd77266b39b218b5fc316df86c9f6b0a8e06f624584e1859db1624d119905c942c49da07698e16137469b522f61da63b124c8c93ec2e462cec9920fb325610734c59a25c87d992c496a316372b089f98f1fec48c98c7ace1af14259d8f30db1063a7e30c1896fcc931e578624af3fcfb36565)
(br 163
(k 7 12 0x16b18b2e44c8be8c29a92e5b11a9332608b587d85588f1f64cbb21f65acc107db226bdb136425412a304d31ba5e81a56fcb298268b3204ecb35dcd118217a1a6368a5015ed68a51c5777241f66984992a2f5a92d4c90952d60b33046e4b5344b901f6ea8bbb32ca8cc9a51996bd6507d995664d4b5a4c8b79a30b9bba332d2aee0bd3ed653241b43ed990fb1a56b4bd0b30520b31b4d293213f75469345b936561)
(k 6 8 0x1890c93ec182cc8bd063dd56bc3fc6d344d90bd96659c365b10625af365950d90d1324fb2d416a5cd0897a0bd324608f10c4c4a6c9a219234a60834cc93c42d4c8859cf75ccd96b56b))))))
(br 171
(br 96
(br 196
(br 172
(k 7 12 0xe731c1ce6391b21c2667393a17768cb5b4a0c7344768e542c15a73a6e326276bf8aeb2e2ee575a30e70eb8b43ad3b21e1cabeb3a2ee65cd1b8247842ce51a3033da36bc4cd735dc9d9d618e2ba9b8b98e533ad08beaee1ca34e639371991cabeb5e7394217342c1af31d0b3b475ace1a5344326b08c9afa4786986996e1ca1b2388c930d1b05a9ce16e1c5a50b7a2e6490b31c0af37473b864ccd19934dcfb)
(br 181
(k 7 12 0x1a30ef87433a7396a1f63bc33a619cee18674e71def0856c678d1b1e5bc31edec2e5b8738d19f6df99366c3bd730e71ba2a439c7797a16ae090d1cabe8b387d8ef17b39c39c6e877992364bd059cd98245c9a2f480da649da8686d4869b218f42cb9395a5)
(br 178
(k 7 12 0x13b0c97040b96bce7284b383253b18f59cfb15b18f18f6bd7b0ae8ca2e59b74c382509676ccc303b50b27645d8b02fa76b5e478c79f64359b03428bb16d294b0fb21a37ac5b36e985f4f1a2e63cad8bea760fb324beb36e18435b110d37aaeb666982fad7c0a6fc2e46388339421620ce543593)
(k 7 13 0xc96846958f032c5f2846950d1f67687399921a1867282742a9a61ba4a9c106d66421c5bd8f394990dd1ca5487787d9ba64afa1d63322a4e70999d61335f4e70e73ed77474192758684eb28c5f593059daf5ec5bd9b0729f63bc73b8619d1f6b0b46618778479ce1b23bcfb34d3b))))
(br 172
(br 206
(br 125
(k 6 8 0x57864d773449b8326bbac21cabe866daf1a35dd6f23c23ab78bf15e8d85b85bd7730c85842d7316b58c65cc339cc7)
(br 179
(k 4 6 0x2fa46c6bcc706bcd142cf1065a16728eb)
(br 80
(k 6 9 0xc742ce5030d7768c99899aba7584cc4eaee04292a394d90b533d3705dccb2f4729e22fa66445cb5899aba168ad31ce7)
(k 7 10 0x10b33c698639da19e7286c85a8ed2ba679d607899ecd867aee2d613abb98677861822c5fcb731cd10c726e1a42d45e892568bf39c1a65e84c9a20b59a2859e20658d22650b39434c1a69d8b5bea618d790f5dc27c6784cc9b30d9b3bc2ba0d25f4879862665baee2ba9d9d633622c5b89d90f3c45ad372c21335dd7d39c8f))))
(br 176
(k 6 8 0x1de39c1a2d38235d52d45dda568c45d670e70dfb461d639dd56943aada8738dd0b75dda5344412d29ca31e322df8c9aca37e132e586fc9b5dda5664fb)
(br 266
(k 7 12 0x6139a1a62c6779a20cf39c33c5baee5bcb50ef1ce8b8758e73265f53313711a1c55d07386895ec89332ba3262dc8d96f68dc10cf0cf16a11aae9333ac7343c4b508598e8b82d5854ccae9ce2ba2bacb878da51e3735a305759931c8d8f1615d306d15e1e30daae9333ac4dc14acc97d31ce7704a117d0af21639c1a4648739b2478738929b872830ca13651b0c316e10b295e910b1928b81cedf95e1ce778bbade5e98e7d826678a1645d67)
(k 6 11 0x30c498cf39c998d1aee59465d5d17d04cbd22ba68c693945f4e715d3adc10c783958f2bc39cef4dc3951b17d0be9ce1cedf95e1ce5f8739de639f617d2367686189b97d42ce50345b534a859e23ad67))))
(br 204
(br 178
(k 6 8 0x28e77861b1e0bf18f2bcfb6fc31ee98b39a611a2a59345c16730c6bcd365d5d0649e93ec7a4589a145c794186d9bbaaec2a0c79321ba649e93ec19363c9945d61)
(k 7 10 0x18f1da1de3b4c90a11f6d083ecc93428e83acc919b7a476469476aee1f67658f7441e2648b90d2aceecb429d81d67dbd209d3641067d9921f6ec8579a7675d10649f61f6ecb42a38c89c111743445d6703b5d52c45ecc893213b23a705d534a649f60c93ec09d2a5a10dd325178541176944e99209d34c254e70c3394996757d))
(br 108
(k 6 8 0x3246ccbb826e619f6c7a760e723c1cef49421ce7da8e1773ac31ce747431e7d8c78d20fb124990fb3243ec3ed1b0eb4341f62bd911171f6d2c2a0d2265b17a565)
(k 7 12 0x1da0de985155af316a38b6a7618b7a45490d5f439c575b10cf0698a91cc8f6bc7558b684266574d313b3ac5acea8a90348853b4bd2bace8be8f10169a6778ae9d6e0830ced1d6b381732a4ae85b97a579ba13b28e778a397e759f60cf17d0b4ed4342d6ce878bba2ba1d69d8868ce8e2bbba233a75433a168b59eaaeb4216b7041a6e09f64347044e91511711731c1da8baeeeab3a5857d724c9)))))
(br 86
(br 120
(k 6 9 0x172664e705adb92a42c269992368192caa7651c1a6a3b0a2760859a664b2a4cd7725c3bc73a2a069ab273830d991a69d862ced51ceb)
(br 90
(k 6 10 0x369a6be8b198e1da07d0e4e54345ac6cc7696518b51c4556b6e4b90e51a32ca22ab59721ca4cb122ee4543948e87395e6781e4d31c236e729d6ac8678e1047ab633cef09d09d15934c4ede925434ca93acc9)
(br 114
(br 172
(k 6 9 0xc7bf21a45788a8dd26434c2089916f17e09931caf3ec1f6c98dd0878d2679a2df84dcfb1774346d47087db4ab0834899039ca5264af10d1a2dbb3a33a2c2d2b12d187d867a1a59c33c6ebda2e6c48c98cf6756b)
(k 7 9 0x2ce366594a39a23627688aad61a34ec3ed470dd5ac3743edbf14768c3bc678dd5add911b3be1d6375b30cf1d676b625484c854852932df87454768d9909906bdb531a689720b96fc3ac6eb62b286e86385dda52749908594a454b95ad89))
(k 4 5 0xb72bc778ac9ce0bd324eb))))
(br 91
(br 108
(k 7 12 0x226063d0d2c2c996332c698f543c1890e518657499b3aacaee36656d3b0c5abaa39d611e147574b58a91a2c590d1372fe2fed98a608f30c0dd4dca12ec7f0998a530a17e75ab25ac62cb0a8ece89b961068b665ad0d56ce7)
(br 114
(br 196
(k 6 9 0x15c37442ccf20c08332c3acd321425c2166194a3ac5d2e40b934c6188307f2bd0b0d304a9a630caf0dd20d8f2a44ecbb856cc32943ecc987d9868a8ac8a537499)
(k 7 11 0x16b3d26c48502e8cb25c1cef694a4c8d995b5843740836cc7f0d156c76823d7d265d91f50d315e37475b661d633ced6c4a91610cf1671f6d099d2a442cbb8ceb0a1ce31c20ccb18652859dd9165584dd26599079172172f48708418f21c2824274796840d1435b73423423c90ace8c99151ba0f2fc88b9a36dc57ac210619d614c317730a4b915063bda584dd26559))
(k 7 13 0x294ec834ceb6c4265890d306894a614e71c221a3844e830a4359d1e45e8e134ceb5641c267823c9508f34c2549d3acc90679da3842e4eb0ce83ed1b26e435d93244dcb28c91676844c99d6644ecb59cd15b2765ad9b13b6bd892a4192758af0c916133cd32d41ce4b85fcc70fb34cdd064a8e1332fcbfab27593aae8578e10b913b2542e4624950bd73c9d17728e8d9d61762745855939d15)))
(br 101
(br 179
(k 4 6 0x1d611763d0f0374d369434d7d0cf5cd0b)
(br 134
(k 6 8 0x1da2162ece730a1853267294a04fafe858e70e743d5b16b1733942ca564e543c1cab981266ccb55656339ccf1652ee07696aac9ce1a32d4ae8ed4eceb)
(br 80
(k 6 9 0x1852b61c2d885a846ceb3645cc23c8da2672b121652d6ad87294a3741ca2d654b72365b10728c766443d6f236c4ba616b3641e25e8a39caac8ae8e5624364264e56659d)
(k 7 12 0x1e21e9654d917d66443cb5872afa0c92753b6240a2ea90f087b66c88b7b365f4394395932943427899eac851c6c8beb32ad832634b226ccad843da330a2948a8664ef21ead932ec84cb620fe68c5959716f099b66beab6c48665471771776445bd9b5641e25e873b2266d3b19b64c0f13253b0f15650f02d6789925e8a91593957d6748f))))
(k 6 10 0x1ba27c5f4c30364136df90a7299e2ce6ea2e698374d328e02fdbf254d90dd59c4557d30cfb030c5f86c94eceab2366b28b796507693623c284a733d7705fa260ea5f4d351ceb)))))
(br 176
(br 101
(br 179
(k 5 9 0x5dc38464cb99bf3951719f33a0b9aee6887b90b395a55ac72cc991565422ec9a962765ad5d)
(br 134
(k 5 9 0x1d91a4bd1a214a7283c96aac843d5b1a633c7099216a2d64e83ac9d0eb2d46d0c9304d9)
(br 206
(k 7 12 0x1590eb14452aee64c8a8758678eb144394c994a4545f05645645156c75bea087ab664ce529451d1571c0e5295930758a22957722a5387882d49939425d5b0c91ca2d4cf0c93ac5dc2b27397a132728a396b2b2689821b22f464c43cd9394a505ad893324c8d94548f18718711c3645ad5964464cbbb760d916b564aeaee2b2c991503fc992ba22e5ad595dc2e6acb264544705ace730ebb99322a47bbe14764c39445cb5ab25757729cb3)
(br 242
(br 83
(k 4 5 0x3861d6395930b58be1923f8394992ac7d)
(k 7 14 0x56452cc3882182574a5b762b22961e2558fa1922962ac564b5982dd8394d96a441177326326da8b595d6a48305ad8756c8a99315d0fe61c8a8c10990fe61c8a8648da3e85e8e52ba2685e8e52ba20b52e68bb9931936d464cb595d6a433ead9153260bd45cb595d6a5cd17c64c2ca6249919228e6cba62b2192568c99a2da8648a39b21b21b22a8729c226b5223bbe2b616b56da50adad6326a3b0e52d7f))
(br 239
(br 71
(k 6 7 0x14b14b1042b6d294b073ad6595877345645647114b10464d6d14b30e29661c7114b30e26b52238bb96b0b59a6a381b268a2e5ad5916b57591)
(k 7 12 0xa58a59876a4594b5ada1923643048a8d945c458a588aada2bad49326e834ecaab230ea38ae98722ebb96b5cc594b585bd7351c19f56cbb8b5b2668ab22d6aeb220e745c43c8b1871161b28b8ac96ada8ae87899228e6c864cd1565911472b233e5dc75a7643c56593072ab2da8728c91b9364acb22208b28b5b121e2648a39b2b683c45a9920c92d4d915d1ca3262f8728738e517c410dd1c2268d29871c4996a447))
(k 5 8 0x1a529634a574a5b9a33251ca58ac85660314b17c711872962088eda8b58c3a8e57591))))))
(br 91
(br 108
(br 172
(k 6 10 0x3745946186348f09b0fa34a47b3ad187259d5ace508b98211732a59873b3b0888b8d2ad67297a10f08f3fce51af0575dc366d7aca322166b993e7b84789f87d15b23d9d03890610a724c499513f5ac992cce73447450d)
(k 7 11 0x1891c22ce6e8bb9733dc6246b58b21a1ee77cb339c132624d12d61ce3fd875945ac07bb2ad7a761176bd65070b3a1ce86ad64183448f068ad6ce86548bb661ceb59664cab6039c57b5ed98758dd3fd3b1a932a30ec4ad6ae8384a505330e6742645c864936d78fa04f9a67b82e4d339c8f027cb2a2e3442e62b869aca0b9bc63186549d6cc9f264f70dc94e7587081ccc395d6ac1f4d3264e72cd47))
(br 172
(br 114
(k 7 12 0x14a3842cc214a53440c7214d116a608738b51a55ec1ced2b1a19d45d0f1e40932ccd19176bc5ad672e42f47086890a0853443ecb53046d4dc821ed7b3a6341d1c237e0cf71ce8852d28f2fc8c8873b4a1821e439cd168c8b8698e72e6b5b6e2ce578ce83e8dd69431c5bdbf1ba64cfb0ad9860f4b5e60aca8b8cead60d7baac88dcafa21ecec1a17d6241f4454fb0c72f6b59a3694ad1a516b1f6738d2857b22858599151a5374c363499)
(k 6 8 0x950dd2f411d0f2689ce19222a3ade90e71062bcd1384b505e9f612a1f65e86388f16618e5dcfb344e711d3acc1))
(br 100
(k 5 6 0x17b1d67083dd3f19e15a13f51c9b3acb509d96507da8ec591d3acc1)
(k 7 13 0x2f4689ce38443c47887b3a2d6599ca19d634bd9654fc0d33663fd3b6bcc3aba0c72f42f46255d374574e119d1663125953f2ba72b5203ed4731cc11152ba6e8595472f62ba879cacc93218b3040c71a2c58ae8d12ccc139c14425457a2a708879b713218e578618ee1a62f89d96520c5941a663a8e4781ceefad639aa386c4d130e575af08b0c30ba6dc5707f9221fe6390f265d32cc31cae842c7398e3ad4762c1ee34d6b18957567394b9))))
(br 96
(br 172
(br 125
(k 7 13 0x14a0a5364374b293205dda56fddd7346d0dfaf663c0dd2bc1ba4d9322485dc9f325a30e705dda5745a311d72d9d04f84c9de69817726daf2e6ce8368851cd1c42646fc9b135a536431ce7754675e92f4234b28c327e09b93edf8b5acebb827d9d2cac98694368992f430c64c9f2bcef08f27e1636fd7739c1162d6b3b4a6e9a2216276618d79911bf0528b2c4b4a14a35e6947913f365e320c294af17d0d167442c4ecc3059625a5264e5)
(k 7 13 0x758e70b1afa618c99a5344216728e745c156dd9930f128c8d8c990b6443662bc4caeed286c860c8b326638276758f60d32f4689465a81cedd877b4e3d87594661b461a52f4694d11ca4ecc9ad61d639c39de90699de39cbd1ca1162c6be93b30c4ed1089d9366881ca64daf56c43d770ef5bd171935ac8f6743dc34e338d7afe73815e5e9b217f56ce745c0d939cbd05a8d939cd109d9ce72ad65982f46e8e545c674395a55ad67))
(br 100
(k 6 10 0x16b28c6387d9de698bb9d916b199352a3b5a276c485eaca0b32d4529ee6c8574b3057b521476b4b2b3211d214bd16d13b6255d3ecdd061aca05f85fb5ec4aba9d818e59aba09d6640c2cc8da18e5e862dad574fb51ceb)
(br 108
(k 7 12 0x5754714776431e7654716d04ecfb51d9916b0b69661f6c7a8ed4b5a0aa1f64d8690950e700d48f2cc63d373ecbd18f2d672b520b351c26e1258763d99594990a50c993f5949db1e2e62e67b8e70e71eead81ee39da961d5d5ad89)
(br 92
(k 6 12 0x45c951cabe834c9951c0c496a264951a2738639ca35a132cc84fce7624590eb1ce47b161d6b38758a396b2ca1a451c34ba20d32d4878a38b58b58ba4989d31c99072afa13f2d44fcc75ad8939cb3)
(k 7 11 0x17a1664a85e8478fb3bc23c16b254872cce734c2f42ba599ce28e28e5e9f66e8b58c796b594be9ca0c58739661ca8b8f3aba0d36fcfb51dad0698a30fb31d475959916b16b34c2d6598fb3745f42d4bd8695a92fa63ad673856d7d07bb3e5ec694c75ace562499)))))
(br 108
(k 7 13 0x51c306a39175dc1a68b84fc993ed6503fcd11f645d590ada2e3ed65075966a3833cb318934486ad60ff05f97aa39f605993e4c9a216652ca395b45c344869ad5ac496fc19d56d6b0ee98f6b5470c590d5ac56d1709f9322f4fb595a901ee678ff3443fcfb22eac863d4b5940bf1b52ccce9ca43559067966adad60c96742ca649d162c1652145c8665171a24f9ee3acb351d9307f864c7ba2e3fddf09f8da2948a9560952cc7585dcf72959d56567)
(k 7 11 0x6e8ac8ac8af7a4689c21151772bc624649bab585c8c951d5d059cbd1c23442ca428931e559016b24c95156b390628e5958b2e434c56431d65214166638c31a649830c910b356c3dc7f2f4993940c934547059db92e41a633d9f2f664ad619e19eb5833cbd30c6342e659830daf634ff1773dcd1564f1)))))
(br 141
(br 172
(br 196
(br 114
(k 7 12 0xeb0d191e166429fe2ce5f4cd87fae614a28468c6956b364351672e666c33adfb4a4289f8f71d6608ce967038660ded6fd676bc3fd737e4831af19b2e6b58b5acedb82f491167336ae8d10d7b7e2e6b386bcb9ace41972d086fc6fcb5aced28cfafa1e5724cd97d0b5ace68da563499)
(k 7 12 0xe10bd3ac2ce64859ceb3849d0619922ba70a2a1a61a27d857469aee2ee6182f4ed2ba679d6608b39c10c31a68682741665cd170b35adbd4342e6305171935acbd0b996e2e6b38b9859b86c99a27b8418d19867586bd7716b68cc9835ec1b4a35ef18d788ab4a4c8d29af2bd673ecd9))
(br 206
(br 108
(k 7 9 0x3ac3aca132a6187f866db7346728cd82dda35dcf734416333cff05994e344f75ac3942eed79730bd13e042966b9aee648598bbae6d29ee8b82cc2cc496fc5086bdbf042b22346d2aee13e3fc9fbc608509f3042cc496fc4fc58d77285cd20c1a6bb85e89f2cc17abb84fa7e38830c4f92a2f4c12bcfb)
(k 7 10 0x1da0eb284e10e09920c70ba124b33849d0d31f60d33ec5c4214bd3b418610446b4220d5d3acc102fc9109f3dcd1042922324146325a72f433631abb9a27b99e34c0bd33ced0bd192619d67886585e8b21fe1fefc8ff867ae66bdb71e2348e1827ed2ad6c6b361d67e4d08f10788d25e8cb30ce5))
(br 236
(k 7 11 0xc95747681a4649da19e27ccd87f8cf5dcd13c433c33ccb1a566c2ba5caca72831a09f2ccf7344699e20c33fc2f4fb394990ca97a16b0be348d182ccff5ac1a2348daf1859d6b6dc3fc186499f64c9ca0c34343fc459950d35acb316b59cf12b42ce17a31e689f67682ca638c33ece505996757451cfb3acc1)
(k 7 9 0xb39170c2932d39930bd0c993e689ee1a27881323487b3dc3263d831c991a4619f672851cfb1a11676ecbfaba758b58659862d6f187589f95b3443dc69ad67884e8ed063aca1fe619ca1da5acf10ada2e0b33dd6b0b31674fcfb364990d304756b364f7060dbb2feae9d60c334c126619ca3ac5944f8c3364fb305ed))))
(br 174
(k 7 12 0x1733aa638624ff634ad96706255b385710651321a15dcc10eb2966443fdb16a43043ace1b4ecc81a6d0a2e1d6c1859d4b3fd8959415e608699321d9362165172758759a7149663425945c8699327ab5205c9d659b320b376430675982075b1660afe177352708cd8c393e36660d773ad9d325470699820d0b3ae197b17b764c90cf386264374c39917645dcb88bd992ce866d656c5a90f70f73743fd870d319233cd0867a2a4fd9b6256b)
(br 163
(k 7 11 0x2e46c97f7b4352788615a9365b101ee4cb0e45cb31a53266bc61c8b88e8b15acb37b423a7459335e11764c67c6cad659bb20eb0ed304c908e8ff45c3d4d13659d56c6c45c8ecb3216e1932ccf71f61663ec16e45c7b9663ec997640eb74ca10eb3ec296f485eb721c464c992cdb13641b24c8fb1d61f6d9875b2616b3ecd330565)
(br 165
(k 6 9 0x18667823cb39a230cd93fc7d867833abb9b27f86098d18f3641fe326c79b2b88b9afab386cada8b84fcdd1da19e1fe639ca0c98d345c30a619f6c78186ad87db26c489f9856c4ff36565)
(k 7 13 0x64b12c1833cc31a219d3442cec19866c9fe0ff32a618624ff18276aca0bd30c31224ca131cc6859dd90d786e9c3704a1070cdd30d67624ce9b21c22e6728d98832ca052966d9aee6c9ee8b8694e50b70d933cd30b984cc2659816663972d28679e208360c285730a12ca324c3364ff0bf0cf18c1a2bf8e18b98f52459f099172c680b9a3ae1afe5bd1716e33cd92cc0cf67d730cf68ca33dd6b)))))
(br 101
(br 172
(k 7 11 0x1c1346142132304b3614216788ff59c36a3c5770ab56c30434c788c15dcbd0b7aee7287f8dfb4ec2b3a11e30a2b6615c116f0e570d9d2841fe3687294a10b394cf4359b0674f10bd3fca10cf0f13fcb3067cf73fd6719f0bfb8614acfb3a6250d5cc69c69c69dd92cc16f265ed07f966ecb820f10f1764ad434364da8f10d91e2868c68c998e1e24c87b9b27295d67591)
(br 174
(k 5 7 0x1661de63839c639667f81653dde93641ca60b5207f966305876250d)
(br 163
(k 4 6 0x3eb821667f97d05bcc134c508608d92cd65)
(k 7 14 0x7f860b5a6146d0f51873a659cf10c733e6097a1de5f4b79ca2de2ccb387895a0da0e6614b32ce2fa60b525481ca598b3982d49c92e42ce7f8c1365ed0ff2fa2fa1e27f9660d330ebeace1ca1fe56833cf115a5c83dcc132419e7b8ff3650d76417d70cbd17d3945f4a90f12de1ee5183fc779365dcb53240f15bcf70f730e7f9b2ce87387387b8e723d7f0f733c31c5ccd93fc34c588a32ce4ccc6afa1861de699335bd89))))
(br 172
(br 206
(k 7 12 0x1bd0bfb7ab986fdc164419e5b83d2738ef694c8b7ed3816e2c6322fc933386df98e738639b539405d16a509ce3ec39c679ee6ca6e171346ad877a7e0e568c6fdc15dd6f0b526621439c725c333ed1873872b3e4cd770264e52e2858ef0898ab0932cc44ca16fce731cf1)
(k 7 15 0x2ceb98598df9f62e5a70e70639ce5996707798e0e763dc33ed370f71bf39c2ee7bace788d396f0e74ecc980c79ce42da5394aeb2234ec283dc66c615a739d372dee09421a63dc63c31dc11a5794e72cc3f2685370365cf4dc64cc7644b99f61e218f3ed3759ded1671675cc3447d8dd0d09663867d9c139c77a6e5bd89))
(br 173
(k 7 11 0xe716608e9ee39de93645c46c8be93213226e5bdd32845bc2fa4c8d97045f5e52cc23a7baced482def49b219e39c63877a6e2e26b56f0f7266beb52ce879418e9b97d17d2659d0f759da907a98e44c7b8ef10d33e2cee199e6485c4e70f7434d97641336fce71de16770d7d04cd9d3bc7bade19e394364f743589)
(k 7 12 0xc5bd26c82c434c996c5a906cae62e44541727ba7e073b36dfae25941ce4c97106ea1664868c6382ccc76c4e72e5c91850bfb86ce9b110b0d939cceb0e645a913f6258b067b526247284fcfb0679367b9b2868ec866db16a462c4ccb286e9321ce5cb521ba64b4206a58b2e4e70fb1ce6cae21ee1ee6e8ef17b3464cc3dcbdc3a13362cce8bdb465a8bd93366c5fc99bc20b36fdc339d894dd5d)))))))))
(br 184
(br 174
(br 108
(br 91
(br 176
(k 6 9 0x1723e83893a7641af4547d143039312235af2e42d4e120c1025a8fc9892742c65a8bd0d435e758a3aee35e5ad3f2242e4c1059b2261d1562c172678cc99d0e751d7716d1c28a8d596b4fcaf)
(br 181
(k 6 10 0xd38699061ee37e336b7b3a22ee397362c5bc9b95e07fb2266c3cc7ab626359d18b5cd3f0e70f31c2cea2a1a75fcb7839cc120d5b)
(br 161
(k 6 10 0x1e65783cc23d8b08f20da71915bc1e63e85db161e62d41727b9a245c830d11e626caf6bccf10d1fe0b339c5db1616f505333ac35ec197f16f0f320c3ccaf5953f)
(k 7 12 0x3fc3fce102cdaf57c4dcaf13f13a27e57cb30bb4dd8b39c27ec58af2667b84e93717227e13f2749b91aac89b82cdab2e5893a42de5ec5bd8b7a42359932a15f62cbdb5227e2be738c316f31a6657756421415e4096a13f27ca093a7a827ed48af9af0c162cf515f15eac8e204e9d64fc609724696d5fc1eabb8d78664f56743aebb93f0f56bdab57c57c37a648b94fd65624f3))))
(br 80
(br 181
(k 6 9 0x2c6738579e60e1172c589b95e7b81ce6a9872c63e8659c28a86a862cd53dc2be2bcd50d55ccf31c317606ab4e2bc3eb3ab19ce9f8304e71333dd5b)
(k 7 14 0x63b1657c204af384b339c39cc49d216f2f60af44d8b7a4235990a38c97a59506bde751c64b521824fc3245dd476a4cc9ea06a8e24e83055f0952bc2d0c1a7e332bb8faac827ed4813ece9827243ac9f84f982d49ea32a27e2bcafb3aac8e20c12e48d2dabf89f9c503eaca64b12798ac8499592de51c2b22cce70579aa0af2ccb93cdaf33c324ac84d8679e6a39d610232460d594fd43))
(br 135
(k 5 8 0x24cac9663d42c27599609b9721371f4624b96cc930cf1763ac348e39732e4ff17f564e9)
(br 212
(br 36
(k 7 11 0x16d51c3ec73ad619d5accb0f70274e12cce71155acd50e703fc7396a45daf33c3ec3ecc14fc18726c61d6151ceb50c3ac3ec33ceb2341ceb58b92a4e90468f57545fcc8846b5e0d7b8ac4abe15f2dabfab2d58c585a88d5fc5ec4fcff07d32589594f3)
(br 25
(k 6 9 0x66cbd85bcc928ec5827eb797b325893cc61c6ad8b0d7b3a2b6e3a2eb082f622ec5b5e678c59872de758aca7ea183a4ad91571c3169f879b8627ecd95f6756b)
(k 7 13 0x478b59661aaa1862cd51d228e3fd43027c6951d611af2867abaa2c232c19e868fb3541ce699332c67482f6d799e0e75ad3f1913ad4371c0c5b7e795bd3ae1ce3cdc35ac2fe62cf317745d4b17f2f62863a47990617751c8b95ed78649590738f33629f879862cbd9e6648bd9eadead6cd8b58ca9d21995dc665af27e79abece87395b2ee1ce1fe4d8c5a96a18cc97b0d7b3aa387b93f3fc254254f50d51f4c93cd65)))
(br 223
(br 47
(br 206
(k 7 11 0x3362d6c197f7a434ec1857afeec85ad370ff7443ccc962421aec83ccc9625950eb18b0c9664325893cc196548b53a4ca8fa16b137166c49aa2d613ac49967087f8cb09d3542ee4e9e60ff50c306f184eb9a799060a596679abe332579ea03a4e74fd6b0eb0eb26c6bd8d50d59)
(k 6 10 0x2d6598d7a863160f36bcc58e95fc51caca8607fb2ea19eaea8b58cb0ada1a1ee39d8b3544fc1cea39d6a1858ce71fe37a13aca9d674b8e32e37ac58765af3160c4966d798b3cd7f03fdaf33c1ce7b8d31827593f50d65))
(k 7 12 0x9b1ee678eb026caf33c15f15e599ce3dd7f0ff1ee0e1674e75acd502bccf1562d6599ee0b92ac5b4b339c19ea19d660875875a1a1d65994332c33c658e705993e33ceb3a42865781f5471eaea8c587708ab16bf86389f95ed7b56195644bf8c583e9920af6bc7593f3fd89594f3))
(k 7 12 0x2743b24eb2a1bd7a47d03493a3a2f49ea1bd1826a86f428b823063893aac815f5649d19d0ded798b1c4172f491a37a3d4f485795f564564bb869abe26e57b5e62cd51170fa6545c9593a57f062c659c2e4836659972ecac21ce3ec8b82e4b50d345c6543fce88c58af3559d322de99e0b793aa3865c739ee7f9d61fe1a75fd594fd43))))))
(br 96
(br 172
(k 7 11 0x50c2bebf8c1b425e8c183ed915ac4dc137755af644734e3b32bf9ce11b60c74c598fb1a750d91143665730cf9ab16f28415e284d48aacc9e63a239c39de33421aa386518c72bc4fc19257ade46ca1b360ef1e66a91b5cd83075a365ac0590e72849d704f36441e65dcc71d616f16f754e196a0e71d22deea9c31543bc7131caf5fd9d)
(br 92
(k 7 13 0x13ea3816a31dc91d2b582d4d3024d6b1a4c7274b18a183b57f57c18e3445a966a3b561a150cafbaa738d08b59061aa578a1839cb32865482a5e56c5a91432becc87695f18b38e56d6b624f51d51d56c4d08b59523d6b6850cafbd6cc8664a109d2dcde9d2b983ad431432fe2fed8b520e71e6bd862cf33ac1bf352deb1657ced073af63acb762565)
(br 182
(k 5 6 0x1612862a59916b38e6ac54b120c71f5354f50c72c21426a9995ccc9)
(br 122
(k 6 9 0x50c551430c5a867683557b1af6c4b71372b6b5b121a61a6a18699895aca9020cef33c14263943031daf30ea3a367584f90b34c1e6624a31c1095624c7354c9)
(k 7 11 0x1aaec8434435d92344e9d22de16b39c5ae01284594e2859463324b5b7ec482be1db02b3a1d650d650b58ed0e77959d0ed595892242be51c42c249da6589b8b09d521c1426395e73818eaf99615f32c58cc72f59d3a40922759d0619ce748b29a62ca67846c9332ca90eb09baf6678d5074abee2839cc71962a54709bb8a38a1bd42d9b2becead61d62163acbd03add52f59d0d5594c91a5a9)))))
(br 84
(br 116
(br 185
(k 6 12 0x2bcc58ceb623ea755a1392664634635d916b6846c4ccb7a5c846ccf0a131c16326e678c72041d66393a2d6237049f1724cc8fa11b32c63882ca852c6394218e2d44e96e0eb18e46ca1724e1)
(k 7 12 0x17f27e26e6781a6c593a0c35ad3745428661c578d33626557f75417f172c59a609d1c330659afe63858da932a5e83fc5bb121a93fd1b0e11330ff79c76c4496642da95fccb6ac19e578cb10b624cc82bc65a2a11b33c274508b18fa2f417a3997b2bcc71633325bc8d9962ab522c61a61687388d17a1a620834cd0b523e90216658c57ccb1772c66993aca86997f069afed498908d08a8f218e5dda93124e99622a234af3859d))
(k 7 10 0x8f1420c498ece87f9ce0ff56cf52cc4fc1b4cf05e9fe7589f8cf02c56528e2b9333acb70ff19e1733fceb32d430274e683e89d0b42eb3a33a2d65dcf507fab61fe9facac49c20c73447d89f9a62e61b4cf3b4674b9865c89996674674f551c12a336d49991991759d064bb242816e64b06195324ff625653ad1b))
(br 90
(br 216
(k 6 8 0x16546c39caf9aa1e646c2cac4b7a3161a9595894fc26e7685b45d3127a9d65c83888d87126e3e8739c237a46c699d60d36a45c81724f8a139ce14fce9)
(br 228
(k 7 11 0x19531a2e664864615142286ea9721c20e11ceea972b086a8b9075a860cb2253245c892f19ea0ed5b47a87a9922e5ab6242c2698490e12b6e386995b0a39c28a8bb8afb2a31217f755a932a3e8b932c654bd6ac16e708454e163416b0c5c115b1d62a85b8a1385955cce9)
(k 7 10 0x7a8b90b907d0f30fa384c967467407d124c91727595b5958907982bcd54fc1bf20d1b3ad9d56417209a1f470b5264839cd508d8f32cc39d3f0cb1061c25795f33d9d564137675bd055172ec82b6ca9ab39c26657d95675a93a40ed0d50fa385a9674c90d503548d8f36bccf0234d52bd3f675597e479)))
(br 78
(br 204
(k 6 11 0x17218931c04590f5cc556545ccc48fa6585ccd303ad73154cb2e4e919d19d624c91610c68ca9a92c431ca13a41ea699122a85fd59234356ca8f5624d5)
(br 228
(k 7 14 0xc70d30c4e91611aa0d534cad8654b192634c34ce1454e971c3541de09f8d2ca959704d53241a12ccb59c25c821e349a16f41ceea831d8d2843ac3c96e708758a121e0d5154708921c23cb2a74ae61d21fc2c25d82bcd51c27baf605fdc56a4ca9d217f3a47105cac2709890e72b61ce9f8c22c23c98e31235246c24c5e8af996249d275b560b9624f5)
(k 7 12 0x33a1c22e417a384b70e110a0ef2bcd53259d6242e66a815e6aa7e19275b3aac8598cb1d21de39c13321e699727491a33a18e5086396e28658416145434ca19616ace939c18e59915192ceb521aa08db4259b3aac9c2059b3a1955cc39c7993f0f35dd9d3555901f4d5674c97e479)))
(k 6 11 0xc58cb1892b26a82bcb194274874baa05b4f8b32588a1354284e08c39d2658236acb925eb563121aa7483c9993259d0cc8355951c9384a13a4654b68e13241aabf91b56573))))))
(br 138
(br 176
(br 108
(br 175
(k 7 11 0x1f659c878564fb2f416a16dd10b394ec7859cb50529f631acab56664b33cc392529d22b20b52cd6d30434c654ce88f2ce06886b634d31e6f38e20c339c75a6e0d339c3cca70f318674b1e07d2f41cc2a88107d1e4a52ccb7)
(k 7 13 0x196599c50c5966d988d869870bf24187088db3ac58738b5196384af63cad833cc89e63525b4da8c3b6216ec69ce56d6b0cab5e33a32a3edaf05aa962dba21ce07091efc868c8f2bd9d0e70d31e653b163a4294fb63c30e5e8a51a2061c7d2f44ab52385b10708a57e4744d495e296c5b3a19952c1f2c5b0eb682f5b1332ca966a38294fb1d63a4658f319119533216ac6b5e2ce32ad7bf24185a9e20b79632d5953922c6cc83ec724b56bd8d2bd59))
(br 116
(k 7 12 0xcf2d61826247097629416aca90a31a5644dcc3963654362779c21e60f12c44f83c96a698cf0a32d63bce163c182224553123859d2bc0c72c5b10e49b16348b0c71a68b82c46098e7d8bd8e118e618c4831ae48f27096a7383326a8a51470e714acc96215e3620e9828b8609861b131a469892d4cb)
(k 7 11 0x2c4608738cb35419677834cb7196304e734421e0d518259ada635c90c79aaccb12038b6269810f2bc43cd3344e70688616c4bd2dc0ad28caf17a6a87d8610e723a5b4d1073a3aea87397d0d21ce8e96d6c4c13e41aa738654e72b46345a8738c7986ca91723c0f1634ccb2a598356c6999654b5ace06097a69811a724c12f418d57cb539cd53ed59)))
(br 181
(k 7 12 0xc13a461c1426aac66c97307ad9f73cd18f363c38e738f313f5ec4dc1a63cd8b63c1e69fb3ab786158f61db1073b120b322e738fb3642ccc786ca7e7982e6ca9f631e4fcf30d8a3a1aa708c5973654e73a58d57c3865ecb7b1e1df63cb30e71b27d8324d93720e99e6bd96f63d9b2e62f62cc31c2f6af9aa7db92336346645630725b535459c7d8e966d8f0fb0fb1d2cdb72c6ab21ce724c983dccb5bc27e73874874bce4387ba6e1ce3dcb36355b)
(br 121
(k 7 12 0x1893546c8fb0b328eb6a961733ec654364fb69c2ce1e216f2bcd52d59505e9a60c12bcd93ec31eb7a66c982d461b2abfab20d51827c863d1d0ec9aaca9b202858f4745ed9536432a6a9f2d886c8a56340aa8e8364fb26652b3218f36431e30db152c186cc899982bdafe0c7294274b70cab560d92959932415e33c498c93558f6255f)
(k 7 12 0x4cd5b1870c3917364e757c15f2d461b2aac83dc7096d45cad8364f18f156d470d51c23ac61861b2a45c3ac182418af364fb5651b15906c9c5564fb06cab2758af85ed5b2b257d1707081a6739c2e4abe564b51590bd9ce3ad5f30d7f067a2e1e31de8bab619e0c7365175640af1b23c5592d54764c0b71928bab617b6547089b94a1d1364b717332416e7d82dd370b7354e763d5f624e9))))
(br 120
(br 198
(br 172
(k 7 11 0xcf0da364852f4214b5032cb38a130c792b40bd1a4d10b51d93aa42b3a1a22f45aac20e81a23accf46c196598c9b461a71a22d5af0e91a132d5f6556106a85c90a6783acc317739d330c799ed1a861ce1ee2be739660e939c3a5b91432c228659cb09aa3a58f08dac22ad9d33d6b2345ac794b316b59c19ecd99150d6d)
(br 116
(k 6 10 0x15b32a0caad6ad95f474196754764bd1d91a59502d6458c332cb10679161b26197a8e819ec78de16a1b22c86197a4986f4cf5acb92340cf58cc98adad68e833d630b564c56d6b2e4a9)
(k 7 11 0x1eaad833cce8598cf21456ac6a18a188da960cb1e646d4b2b6428ad95a2862a42b56d724b907a91d23457d6d021456ac6a180d1215d5074764755a11124696d584b91672c654b320ca9fead80c31a2679feb1a86067b2636223acea86b19615046641965c96d5855f1931432c257ccf0c31963555b5acd9)))
(br 204
(br 176
(k 7 10 0x355730c932c5dcd903548921415a35489192ea8196af9126cb2a1aa1126c83ac1d532c8d6a5d91125ca820c11664683048d0b6972f68aa15a0c39d2608ad32c6c8da0b91b24685c8449b22a93a618564304449ad2e48d0b91b212af68aa2da192224cb1b2368468ca8aa0c71ed684ad91664d6d214d1)
(br 161
(k 6 7 0x2143ac2cc7586a99ea0ace1333fc5f4e70364ff5dc3fc6a99ea0ac617b17b68cd10878739fe598878ef3043bceb4cd59)
(k 7 12 0x688790ada662be879120e72cc224a1364147274891b24686e5e5068bda428acb7ab6842c7fabe64c2b22b2de86d23457cac8aa619d214159c27eca8ed5645dc758196bbb563a53302f8a13ad7b57c2825b54b085b2a31e99ab2c981b2dfa3a03b4c11d2364556a4266365d54755f00e457c55305335659d3cc3446183fccf504a386f4ca98619d364675a332a6885ccc10a3674ed5651b)))
(br 216
(br 108
(k 7 9 0xa38679ea28e59863ccf59d4b0504cf46c0d1085504cf3fd4318b32627ea1ad6b1864ccf1d637e6a4655930d4b2ac7a8e1ed0d51ce5aa7eb5ac22fe16b614cb1851fe43c30ebf9d6748d798517b0b308d5acb518f3453f3cd5f)
(br 116
(k 6 10 0x166b3864c7f8dead66794b0b332634c0bdb7ac7a825accf50d6305c82d5a9674ca8aa32a6e475432cb56a48d58409fb1ee297d6a41f46146a59d155ed0b99d64cc1f4d0ad64285ad9d32a1f432cb92d55f)
(k 7 11 0xb199e30452d1b14b04299e27eb5ac6a1819ea5858d6d2b51b14b13f11d0a091d28c8533d6350db9033d1b58c2ce58cb59963cc851632b41e55b4895841421425e9963042f5610b0abeea8af9612d5c9027eb08aa798608f50afad646c2345857b3cd8f33c7543d5bd0c79e6429a614b63c1876acb31ea7585ad6338a5b5930b5614cb6a4b9)))
(br 172
(br 189
(k 5 9 0x1932d643471c6fdab0f363d431c71436ac5ac11ad4860adaa197f63d9b0ed6bc4cc3a5a30e965573)
(k 7 11 0x8d8f3654b5832a63cb52bc6541aa79ad66c83a5730b5ae66582ccf704f8aa2349d3653364c0ff2d43fc618d13651b019edfb46d79931a3645430d3b3a0a1352c7b22b5ac60ce9e646c66d6b33c7545ac678c91d25a83a4798aa6385accf16b2d58f2bc16b17cb1b3a0598aa0aa42b3a798166508aa234d513327e5ace936403059d63c550b5b1e46b360cf166b590d07f8769a35dd1b1e62b633d6b6759132d6f))
(k 7 12 0x18719d07a9fe6ad935046e4d4adaa5833d0f06a86c97b11a7499eb583266c83659d3dccf46c0f72d51b52c5dc19d316c7b7e7380d92d4cf68c999fe04cd8f6a4ceaee19d3267f83b2d79d21d2d48d48df9b93b26cb3ac799ea089f86a58f18f644cf5ad4358c4cc3a57f0364d13fc3b54746c1b26a8e906c9aa3a499b260c8b3a6c831d9d3d56f5ad5b)))))
(br 198
(br 176
(br 175
(k 7 11 0xd33ecb3a7e21ead822eb59a613a7d9f21cd0b574559061ba2186cc91a32ac49d21991d6d783665adb56fc16ad5ace9f8b685989d17aac86194a7c9e621a59cec887ab66582d42ccc33b209d2d5af3ac069b7eac8738eb14e7093a2b25e8688eb1e6529f204eb46d588bb322d669ab61e61873aca7059dab3ccd14fcb7)
(br 197
(k 5 6 0x73d6b1e62825b81c2d7ae61cf64c9fb8ee48e587fb5e45d99)
(br 87
(k 6 9 0x3a54363c598172c7ac62c6caa821837d463c345636fd591172d62b2798b73e463c1eec7a965ac38e35ec79d572435ee6b12a087559135eacb261f616aca8c78c7ae661c675915ad3f)
(br 65
(k 7 10 0x18f402665af1993263e46bd5b45c1ceb99915ac56c1f2715f16bd590f8b2614ae48655af6643e41f2c48a1bb2c98d7ab68b8c9a013b2326e4ad60fb4fc56c7ca6e0f97c4e4b5eacb9a3260b73843fc8d83dc590f25b94ad787c82dcf70a546d931af56d1708dab62e66453f5ac68c3edcd1cd1bf755910e70b730daf565f9)
(k 7 10 0x4b89f93a2d6ec8878b71d60d3ad65ba7e02dd8f6fda3065b1ed387f9176bd932945645656b04eab27985ecb5ab25b9f219621471de53a2196708c98c79663ed6d0d7b7e3e55916b3561f619e7bb1e1ee3accb061ab2748f378c6d)))))
(br 161
(k 7 10 0x1ea7f863d773261173fd1d59c1a230cff07fb4e1cec783a4ff6bc0e933cff64c1976e4e90549fe6659d5dd410f73224fd6b58c23a18f33c9f95e34630c7d9d227e2743447dba22eec7b3acd86fcd3977674474579aac883887d9aa05cb2e8b87f82bcbd63cfb0da95e734b53a40b33dcd19a22ee1062bd8f3ec1ce794b345d9d6bd59)
(br 181
(br 173
(k 4 7 0x3dc738619fe0ff3d419e7b9963a46d0e920c34d5f)
(k 7 12 0x6a8e90c5b721d2fab263e40b3384fb1d216a2de6997b3cc046a3a74bd222658dd90c58cd942e7874b8e19b2dd8f725850b7a7e0c322e698fb05995e799aa7cabe26e6e43e2b38b399e0fb57cf902bd9b0e4b6aaf94ec7857b726a89f84fc8d63c2ce615c77c4615b93a41f21f241b9a39a8e86a95e30a1a69f863cf1b7a27ee6be239a26e57b72cd85789b8d140a6e4e2b263e43553f64458c3ec748f34fd5f67559))
(br 121
(k 6 9 0x13f3125b43a4e28d199564c39a4185bc712bc64c7cb46ceab216a344332d18749f6528112cc871344f51ab19931e615a35641ea67c3d5956bc6ac59cdfb8a356714b71ab3fd77031ca53ec33a5b9673453f6255f)
(k 7 10 0xcf6c43841aa70b726659d0ff19e0ff64d6d064d8f057b1e5984294a8bacea58284ff32a1ea0a52cc3685985bbf6419ee8bab60fb3542eed7875867ac656da30d79ee8b873458de320c4fc4fc712bcfb6755907fac656c30a59c7f9f645d5911d05c91d45d5b1171171f6e882b6d1b560fb2745ddd15cd9557d890cf1fe1fe5a8fb0d32b65651764ce9)))))
(br 78
(br 176
(k 6 9 0x3aa0b90b252b8a22e38a794da8538c3196ca94a0a09d63cc9f2e48d0ca889294294f2972c48d495900c5a9734ec8a52e46a4608a567457c5288110682bc9f235d515f7648965455)
(k 7 12 0x1171173e47387a91a0e757d8907fa822662662aab232a35e46814abba662346bc6fd7727e2ab3a1673ac9f8638c914a7147faee1953edaf6255f3cc5640ff56d7f0e89955dcadb12af8bb899ab60ff56d891591fe34d9345c1956255f3ece917728211a3fc75a3a1b5505c533a04db3a645331170739aa3fd3315430c43d33235591770599aa1fecea823ec304c358d43))
(br 66
(br 153
(k 5 7 0x7fab21feb1a861ce74866c648e28608c76753756433a7c97757cf3)
(br 104
(k 6 10 0xc59d914a7b8529ce1ee14a73982172294cb0166528da0b31ea5b85994a4198b3dd1b020cb71fe3d451c3682e4a520cb33dc08f1065996e73a860469721b46558b594ac832ad7b120c73d59d57cf3)
(k 7 10 0x2ec658739720cf2e4609d208e972294f714315f61ce72cc0a52ccf932408356d1b2867a87c8f5012675a8ec591d075ac2afb0e14363c61c3cd5f2cd9529c1ce2cd4332a28662cb903d5771aa3cd4b59c0672ccf357c3ca624449721ce3e49b8165892cc2ccc98f97b4a55842941967fa860a55dd1b58d41)))
(br 54
(k 7 10 0x1ea8d84a9e60eb5940cf3dd4b2b68d857c353cd8909514a14a3d84a82ccfb0fb7b4a53cc19350cb39ed294cb5843aab29cd10a9c51a22aab210d0fb46c9b11d2b29b8acac646815450a2e7a863d1b16350ce68ad9a215f3249b8d17b43ec3448b9ea19e08f67c61052648af91b2c29bc0a5298218f1528e8734e2942ac8619890de902548fa0c32a41636d4a91f4564565ed1596f5cd294e9)
(br 42
(br 234
(k 7 11 0xa0a361f21e62259d1747482e8e92a46f4b915b1120f97b42cc188f93da3e84d284d50c105919d1aa448765612e43ec3cd373049f0679e65841f69b8a3136609a20fb46c2e8ad9d9137224e92a41e66a9613e48d0ff05d2c28d857c2259d1743e444ac2798b29ed09a1a230c998ba1e62be565370e758c8d30495)
(br 246
(k 7 10 0x2e8e96f426e3cc5d2243a4a905109215f13f674f31747494213f63c20456ce71e65982cc893044fc7c89f8799f2c784fd4b2b65645fd5f2cca13545643ac18659982a187da360acc0ace83042d0c3175c52ca7992a1d21333cc748dc99d38ab0864c7cac23a45b63c3a42844a8ba112688b0a82598734a0b3a2c23a42544d141175c54dca5)
(k 7 11 0x7da7e0ff344f5166079b166a87da7e5bd8f07d87995e62d8f0951aa59a8eb28734e2b3a2362666a879b3a133204e90fb0f36744fce916d8f095133354b30f30529e6608999d29bab21d21d299ab60fb46c3ec2e4304d539c294d1830d335dcff50d63)))
(br 222
(k 7 12 0x3125b43164cd6d174344504538d12e45943a42666a87d9d217ab2c781f674ab29b80c1564e750c8dac6468c48c49460324fb1259d3128d8625652b27985658f2c6748fa2c628c7985045b3868d989030ab246c58d43304564ad9633a4a508d83e84fd8f16c1aa3e9663d5435943ec34673852867b467f839c8d152bba86b182345d09511b234c103e533234d507705c8fa409d2ac83a53356c3d)
(k 6 10 0x3b23042b2608724abf22a412a1ea2eb3a0f32e56111d3a4117674f51611aa1527a4b70b0aee4fc3cd6563cb97645846a9f20d1474344b93048d))))))))))
(br 176
(br 174
(br 181
(br 206
(k 7 11 0x7293205b96a748bb9125783ccb7365890455c51152dcd917709d6840ef7249d3428a9d210b39432c9d16a0c42ee579220e7454d9624e10c38685877e4e919130ec4b2a31a5ec33ebba820df865c0a6081127486c92260bca112305e16241e367d0297b31660b8ad2838a6c99f5dc32a69a7e0e19821b2e286cbf24c9b756c70da161da9)
(k 7 11 0x44c4fcff1ee070d89644c3a7e1b28686c85bb12c58c3a0118765416a70b7e22a30ead96e15b6944fcadb0ed49d2738698b70f316e378ff0e72fc1d25f8cf87f9ca598c89a92da60b42074b3e635a5322ad8364599e16249b867dbb1a93cc3eda319f654c5b4abba7630e31a61d4331605e982385c93242ee2dc1fe4c8af59d9519109fb165bb926c8685f90d9b1661c7158d06849d16ae4b4a708d88fc9b17a5953a573))
(br 163
(br 193
(k 5 7 0x4ecb932a6c87099d13b30eca861c9db2a11b30ecab3afc9d230e4ed99)
(br 187
(k 7 12 0x32a665ab1996741a33646ada96540709cebf96e1c26489d9720d96749d83657f1e6304e76a58b19d0a33f26c86c99d276758caaaeccb4a06acd97549d83cce76a4d0b163a668d950caa7633ed4b32d7834da91d534232aec8755b36a5ab0c92161b2899a367587)
(k 7 10 0xd29ad07289a2f464b42e48cab3261c332d29af1990d7a76d4b22352364a086cb5a61da718719919d30e74861d9919d6a4d962d955bc3a418b34dc739c62dab062cf36ada7034da9364ab8ab95e079cd96a4e39ce55d8b6557f)))
(br 157
(br 208
(k 6 9 0x3ac332b987488796ebb9a6172384188d48699d23c8176bb9a648834c64972cc93a10f1fe4c8758b32e4664c49961a57e4d49d272834da533a1de4c8bb8e2af6d48834d117734c3cc759262dcb90ef5b4c1)
(br 187
(k 7 10 0x364bb1f63cc364f70993163063ec7bb5e5f8364598dd18279ade1d232c17660daf39d0f0d90d31e64dc34cf1b4ab786c89b8f2878d499d0e91b2ca82e4c10e1365896bdc51a51a9674352385af07087d986d1b4ac48624bb16a2e66cb2a33a1b21b2ec999655d703691e1d642c665891c25d85d826457b2aec9b23165b4c1714c9)
(k 7 12 0x364c92ce079926d485cbcabd9830698d99b2ca8182648ff5bc1d362da559d8903fc70ccface5ed896a42bc489c219224416f3cc950b72ac48869365956bcdd0e6ade5cc5cc192c4af616e305837645ecca870cf18e19066496705d992bdb12182c1b5e758352c8ade1b232c748748d90ec9b2cc932b9834d6f624332d3877b22195364305891893a5af60d5b)))
(br 160
(k 7 10 0x2e66c8b99fe18367460d732dc6a42ce6c9fe0d93fc1b2ca8e12ddaf37469c69cc196e2fe1962dce70b760db30394d92d41732cda72e4ff3ac664d4830e658d96ac1ce5a83cd372c66cb3a332b99fe0d96546644dd871996cdab1995cc3644c9cd0cf2bc364d9ac60d966567674b75dc1d2665951992e46ac3322ccb95cce50b90c497ace973245a1)
(k 5 10 0x6fd576cc0ff36473878cc95bc60d676746cd576bc0c1684b7b3ac383fc764c975432caba1e59d73)))))
(br 138
(br 181
(br 94
(br 206
(k 6 9 0x61cd51a534e110c10f11f4489ca3925ec4758d060b924c8528910c107b922f29a9264e56243524c8695a91a96e46a589394d918d0a378428cd29820a36548eb62079bcac486247d6a469d95364f9)
(k 7 10 0x7cb1659cd919518705aadee59a369461ce70c3a8665b7207bb4a5c99530e1932cefc8f919536459c3dcb32865cb1ab981f2c3b2a312e489b8c3bca1592acfb079abeb38364fb2e6a1b1a3161f27d8684ca9f2af815e6c9f61a6798265a90d33e4ef50c50c3641b28dc165581b2559f6e483cd4306c91e7d967305596958f))
(br 104
(k 6 9 0x23a32cb98b98a1996dc8c68850a331a578214d30ce8fe609ce7c8c6850cb6b1ac781ca489c963573077a86658305bf16e17b304991f273b120c322e69830caf18e7d830e58c59ada11e62c1ccb3294b739cd9)
(br 124
(k 7 9 0x1aa1fc1aa9f9460a36c4354309b16358f0c1067a7ecf831e6987099e51b620d50c2fc81e6698cf4fdb1635730cf0304e933c7f0c15ece70b71e616e22e3ec7994e22e3ec738f32cc99052b12564c10ac9820b3564f3254d9)
(k 7 11 0xa19bac6b1e5cc31ac495939c1d26258d18d2141d2c68d8842b1ac783546358926474b3a578898a197b2ee156c49ee18d1162ee4c82e47f30d430b914a749de658598c109fb3aad8bd860932c48bd9e50b73ed5939c18645cd302acc7354619f61a930417f264b32dce7364e5))))
(br 175
(br 121
(k 7 9 0xdd3220d90d37a4950d314e5e81fcbd654b518f11e3a42748e87cba2ce82dda519963c1f26085bb3259b621b205bc8b6ac692f4ccb2a6181826c9f21b20b39b2578d21ce0af1c47318e274c12f439c31caf0b314a304d9664fb)
(br 91
(k 7 11 0x22633a19561cd90ce8e1365130c39b2879a61862f461c2f4b50e51f2619b27586358f07cb3a5e85bcbd8304bb1f2345a330d573ec5b402546b1143e49d6acc355c0e134cd11ab1663a4c315b5b4366d5afa39e1f6728674a52b2cc83859d6ad836342f43321f474b46618599a2159394176d9b3214a609f6bd833a8797b2642f42f6cc932c486198b11e3ec5b4ca9667c8708c5b2a6c8e961ce7)
(br 96
(k 6 11 0x44c43cd30f90c330e5282959d23c34c5db163a456461d6d2cce70186d59b24f8af0c339c5cca58b9ade186dd8f61593645bdd50f930ebe91e2e62cc1a23f86c93e31cc369c0b69f2d198634a2757355cfb)
(k 7 10 0xf933a619ce186758619f60f96741f2cea1e16a3645fd170c39ca879a63125646740892cc8145c11d264b33459939c55c31cdd0d9ab2738565d5159147264f907b59cd93ecd506197619e578739a618645c244ac8a53ece5018ed3863af67398645c23c5edbb17369cfb664e9))))
(br 163
(br 195
(k 7 11 0x4744a8e902e4ab3bc2e47496ae180e7265953443dc739960ab3bc9108e97a2e47496ad887b8d30a19ee6585a9cecf839cd3196758c78c7b3a0e763c2dc65aeed28ce85b99133a7084a8ce97a0b32dc39c7d91e354f96a5c50d3839c996a4dc97a1ce764d102dce726599654d9)
(br 183
(k 7 10 0x1956c415e8e82b2599b27cb321836741b13aaf397a344ccb2ad78ac8f90609f2ab8344b91f2578a199d32c0fb16dbb0d31e63ed8f0fb199354344f92ccd96440fb63cbd0d9664564bf87786c9f6c79d127c1a2d18ccb2a1b26ec365a33ed770d31a20c1364fb3e5a5)
(k 7 12 0x34ac583667d9b264ccc8674bd0d339da55dc3166bcd19a235ecaafe0d53447d8ccb2ab984a8bd062d8f5cc6757d3068b834ec58ceb1eb98d38c5b42bf98334462c63d730cf8ef31d833ed4b07cb1632a392c8818b6e5a3344ca81f2c8b467db4abb8ca88719132a322e493a3261b27387d9933167cb4ab987988f1d21e6c5afe0609aa31cfb5f557)))
(br 172
(br 125
(k 7 11 0x6c9827c81b2bb9562dc24c6c8305912bcc302dc992b41632bc611a5264c139ce5061830d8f0c4af65ddaf26463cc136418e7997717b58ce70364a55bc39d635cd991e103ccaf365a50d29b2d98c497d72412216a6a8dd1b2c7815ec7ac6b99562e61577344c8af5f41cac483cc9964c0b55dcb791e16a2bcab63da5304bd)
(br 202
(k 6 11 0x7e4f08d93e41ce5bd8316f0e758d732fa1b22b65fcb79860e72acad96a1e2beb1a306306b197d78428659d7d1635cc63c45c6915656d6f694bd060d632de618559b329d99)
(k 7 11 0x2c674c58c2eeab96f06c9ceb191e063da555ce71f5af05db5e34c7585edd93cd4317d31a50c3647387d0d950dd50be9de2b63049b1a51f41a64a85dda5305432f4b50678708cf6bc749de39c1ee0bd33c304cb3bd430cc94a39ce92cebd8ad834d8f59c39d576340cb8148f0e51ee1d27794a1ee34dc35bd17)))
(br 139
(k 7 12 0x2d5872bcad9de11e56ce707c9996741b2bda86392ab86e5a533205d8e769557295b30725d534aabb4233e5ec39ee48a18a309d30da555d8f5dc33c6a4bd0bd32c0e52258f17a15e2f4cb61c6243a4c4b1ec68312578e72540d563caf0d5060926c499639ce50608af5cc739f21723861f25d81663498273b525ea960e73a43bc61dcd0f96dd9d56c64c1f2f098246c1f67c8e91e1624e555d7d)
(k 6 9 0xb9312f492a0c139cf90bd0d132c665731e10d12fae4aae0ce97a5a8d156d770cf0f31de33cbd0332c7986778f32bc0af3ecf31990c730431e7d9e618e749cea58304e756d83))))))
(br 120
(br 198
(br 173
(k 7 11 0x196af873ab24593b0695596bd7d17d086bb270c21a659ceac96a2be18367486ab268857c9db321b22b2364b31d25e8564ad43436474878cbd21aac96a026daf2cc86ab268b2a1a12faafb0e13b1b286846d596742346b5a53a56b)
(br 117
(k 6 9 0x2be564c3846ccaab25a89d82e434bd21d258874b42af87397d27617acaab26181963648d66468439d592f541)
(br 103
(k 7 10 0xf48b157c5f4ca8be873b2a5a839c8796760c3548d9a35ecd156435219d2d55960c38eac83dca3236c7af60ff7557350450474819d2344a8f26885ac7f12a5eab20d1754344851412d65e8952e5a10d4a8214e17aa0847879b86282b596a0b58d26845bcb5b92c78b5b3a55cd156593)
(k 7 10 0x34c910b6912cc8468913a417a2825ace532c254c70a1973276b59a60a088923599344b90e519935439cbd32a1632f56b0bd03a69439c6591a17ae49a2ac8724754d6832cb9395a95041915bcbf9fe1a62f47286749db9268a822c66ac3453b654216d293b1c96756b56593))))
(br 210
(br 172
(br 104
(k 7 12 0x6086585593e5994127e19e33a4f8c36456f0b31ce42d73058cb36fc6bca18ea43cb38fa8c135e2aea1b220b36bca196728214355da36640b50b332ccc8a27d460b3a1fe2ad432cec9aee1a33cc2fc63de535e598bb85988a2f419ea0873b7ec7a8659d7b)
(k 7 14 0x6caee2f673995067af6a085f4e718f3265f57717b30c0cf63d7b5045bd950beaee39c63cc31930678d491abb8c313f39d8f5ac0d32cc254cf63d4107bb5e3a5958441ceb586859530c63d417f4bd17b2ee65411eb781660cf64dc3226369b2bda82cc81ce608738cf0993057717b56cc3067ade5dc39c3266596633d7b5046442decfb1e0e963d7b5ace5))
(br 212
(k 7 12 0xb586ca1a05ead69f851d8717b0d90fa868e55ad770675875dcadafa10d3640a39b259aee1d2ad93f2f59526457c21abbad630e2ee86afa12a1b286875486aee42cbd654c906c8bf61c32d6b18716b4fd0d03a55b5ace56e419e4a8bb9ca099394b50e5065b0eec8395772645ace92f541)
(br 202
(k 7 9 0x344852f44e85e8823161ee33d0d18f10d32d6b276dc8434350c99673448691221a59cb18a08cb61dd93645ac61c208692f4435b93a41a64c81484291268815b154992240aa4cbb26c8214d0b721935dccf2760853a55f32599)
(k 7 11 0x3b20688ad724ccaee4c81d6c3999765410b99af3165e85ad870c3394e90a3b0eccb420d106195a15a4c9ca4481ca9fad619f5ad87685b904c9b257c1e66ca822be09daf6d0b623723422fd5f61c126bd86cd7b1fc2f6678225995dcab0cb1ee6acd3850cd112e21e59aee1472f4eb61d412e5e5062cbd2643165eb421a30a1b1eb5b5a6485e9c518b6b4d918f30e74c27ec798750c27ed68e562db9050dbf276dc9a16656d))))
(br 204
(br 160
(k 7 11 0xca93268843cbdab26a82c661db57a4214215b5224b908d23a6a42259d05cb52da832c6cb0ecab2609d2341a2c7b3a3aaca8365432ce26e17b50d8f71461d9503458f2259d25c09d2348918f06c8dab798771477cc3b2a13a2259d2cd770b90c799558d770e706d3645bcbd8fe0912142eeb98d946c2e4cb2addf3921b2ce99e0cb214568d91b330e0cb61c452e4eb)
(br 104
(br 114
(k 5 5 0x39177154b90bbb8a33ad1ab22b26846844ec896e56d)
(k 7 11 0x5108d0654991f446b4259828c578b923a4c9121ad2646b4b90bdb5e674d1ab26082655915901f5c9684b97142640b37a4996842ae36499225950798a39964c8af172255ed154177474acb722b26c89d90b0cf475ed0859bf564304ab93b061cd6aee4c9968ebaa36864cb92da18762c2ccdf885b2622daf6541925c96d15b6553b0638c10b9136659323255f0f498235ef682e4c175433c35e60bd22da64b461d56859556485))
(k 7 9 0x1595ccc590d04689f3647f15608b2ceb9b6606caee372b6863c9d0911b2eab2aa38364e717732d5f050ccb2e61dec7a8e17732d5f29d870b3b420e722ccaab235e2b2ce82da60b42d899518f33ac3abe0c1684192bb8274eb2eebd8bbac6d182a855d5b275954ecc3)))
(k 7 11 0x31e5f4c38a099564c9f8d096d1a12f46849f9ca0728be966c993f2640aaea88d8c1395a17242f4504e56a4b905acb116a868265a10997b46a46d02e44cb42a08caad6428b52f41f9684b9352729d20688b5655472d619551c1aaca8869ad5ac32a79abe9f93216d19e3acbd504d9))))
(br 108
(br 198
(br 181
(br 124
(k 6 10 0x2bc2bcbd0ab18614e8b9a60ab29c1c24c97e7d82bcbf3dc029c4f2751334c26c5f88f0e562c868699667389f8c3b1e1c2b98cf3dcb71c733a1673c2e999134c7b8528af4fcf3)
(k 7 14 0x2b2e98ac8acc4a688c49a9099282196c4ab2729ad03a5a916e738c89aa0b3394868d11aa3221d9645e726e6741cec3b1edfb8a16e355950f70b319d61cb99ca3523fc264e14358919135259cc783165b9c2b9b5a9f8d68dbb3a30e1ce748db90d1d2b98dbb3a5b8658b34ed5b0ca9aa1955ccadb5a14e1ecad9370caa7eb9b1236a3443fc294fb394385ad50593))
(br 157
(k 7 12 0xc31463cc3eca1b926cc30c738344a50d1564af14616617a579e61565bb5e12a2be0a5505c517f17b6bd597246bdb33ac3ec7b8599f50cc966d99e67c8758d51e60ff32cab1bf0f763c7f8698d51e64a8ac9b735a0fb58d8f2adf518916f2f62f6c4868b7eac83eca50f31f659b1ee48565bf0f75ec3ad836cd931170d12dc1365b8bf996868659172cd5b)
(br 175
(br 91
(k 7 13 0xe735e3ac5ec2ec798eb60cf91952f69f8ac9410c1ab268917068a7e1e1294f90f59d03ac499b32e6e582e6a09d6d79ca1af5cc6bc4eb4635e5cdb36641e6d79b31f204ebda3663398675b56079af62ecd14fc7f0c4b960b369d3f61c39c1c26b4acb665a824ceb0e71fef69861ce30c3a4b565433ac4b0e45d5b)
(k 7 11 0x18737e59d3f117117066d490f56c22e698fb04a87d8de61b1e0a733c30d0f1f6ac9f23a669c3ec564b51867586984905e91a6ada92ced7869cfb4fc2b25a8c38ac96a655a956ce90c78ca94a1f6ac9d93e42d43ecf90565a5784d316717b77cceb5616669c56591665af0b3095356644b50625b56fc7c85986392a675673453f3cc59c434b39d93ac1fed482d4e91172cd0f56ccb))
(br 172
(br 215
(k 7 12 0x64c37ece8d29633fc79ade0ea8af6cc6a8ad9d2738689fe366798739bb16663d175fc26455dcd1c72aed9855db33cc0f7695c745c1f6e6833d43504143725f9077ce57e4ccb6adfb1ebd868d9d3561a33561123e5d520c68c2de7cbaa57bc219d754286eab7e68d9111b19d3ec7d47c87c9c2435956a583)
(k 7 11 0x19333269d832feb181f6c9b1eb78b7874afe0b71e672cf932656d834dc31ec988b9a70f903ccd17e43a5e364d8f5bc5bcadada0fb2ce7995b0abb7e3cc50d8f64d7b6942aec98ff17f6cc56c6756f2fed38b18b7b9619d754286eab7ec995b60d91))
(k 7 10 0x31e3cc2de63dd3316674b70ff21e065b1edf9ba3e5cb0ff21e3165b87f8c18ca892df90f0c78fe1ee234ab2dccf17b31e2dc6fc286cc96eca9ba3f2384ca9f2d783cdb331e0e52943665b9f2fc8c59f50d31ee1967f834afc94a2865bcbd9c25b4cf63dc90b99fe17339414a729c25b58f62593)))))
(br 204
(br 160
(br 202
(k 7 11 0x7547cb965dc19363dd50529896b49d1591d5225a577c2440dd5ccff19307cbaa275730f75fd8f07bb1e1737e4d286ebaa7faeeef8d79836cd6317338e63c5cce3c3a055265d50b19ce3acc493a1d6d28c5865b4a1965ccc793a1687c8eb23587)
(br 172
(k 7 11 0x579cb2ee1963cc35eb981f657b6a1f62cc79b4ac9956255df0e2b121f66bda57245dc23464cd78da3e4eeaca1b32dc798d1aee28659d93079bde0739667992a31e734ab1bf3ca735c90eb2363cdb36bda55ec7740bf2acfb2345ec6fc51864d8f46c2245288d39a5b8b38e532d7769408539c8914a1d52dc6a9f23aab998367563)
(k 7 11 0xbd8d28798da34a6d5d90d5225771d61635dc19655858e0161d8f0cb6cc63c52db36242642eebdb6661dc503b6daaeedc8bbb8a0ff64c61d77625a503dcf928c8d87c84d867966d782ccda9ca316624e688d695772dc366d28e504196675996f294a3be79413a2288d08511af289208d344f2b121af3dad99ad2de046b4abb8eb794890c396e46c32c32d91394688d29120b279589294b9)))
(br 139
(br 195
(k 5 8 0x56c9f6e5951f22b6af867cc90bb63c1327fab657d7707f8b628ed28655472cc19c6548163d65)
(br 189
(k 6 11 0x15f16d3e4648352d2aeee283b2d289d31e5cb1205c982c7aca0fb3041ce44cd39a31676cda55dc3ec3ecc789d366fcb260f71566d5b3074b4a3244e982d78868e956d59)
(k 7 11 0x193565772fe0cf564a3ae61772ec89865b262fe69b1e099172d2832c8d9935dd8f1142ee654b69f6648695770d2aeee28adb2a0e76fcadb124e8595731935b464c2cd5b60d4b06b4c4b265dc64c7f72435eb983edf964c64d472ac326448f90f96a41935dc7cab252b3a1f234a57dad1a91f2b285cb1219235e1667cb9a1ca4c8599a2ac9820d7b12b987ba76346bb95f56d6f)))
(br 125
(br 172
(br 96
(k 6 8 0x214294e508511a09f2be4d94a368b284fc9f6fc64430c6d0e7374e52642f660dbf04dc9f31ed4aee14a2f6644853e5cd0dd10a13727c8d0af11e31c34ac4a6e0e769563294d1)
(k 7 11 0xe91893cd6f15f1a73cd7b1935cc1aaf19bf03749914abbb9a37e0e5295891fdc91770579ce30d630d52363cd7b6cc306df80a6bb932186234af34613f264f195f6fc891f21770f97b4850638c95dc39d630f35bda51ca52b3a1664fc64ca50c30f932a5da8606d294f3099354ab))
(k 7 11 0xc3655630b6b9216d624c155c2943e56d0c709903e4992cc7d6a5c50c196f6a41663e464982b6b5a1566cc6a46e5bf61d9551c5ec33a798e298f3058904c8aa091775ad6a418f2646498234ec4ada30ecaabe06a966d98c90136d8b1e51c991541b31f461c5526464b2a04db1e324c15b565))
(br 104
(br 172
(k 7 12 0x3e42b65dccb1f28786e9fe0468852240852cd63294b7042966609ce2f61af6947f8e758cfd85edaf17b64c930c14ec5dc2cd7b6ccf70450bb91e9b84783943047cbaabbb3ab183cc2285f88f58d7707caeeb78b784daee02f10626cb71f41ee3e57723daf03fd635dcbda86d2b462b6874154468f97541ce1e67cae615b5bd8969595)
(k 7 11 0xf910aca85dce755c32ad7ab620d2e42cc7f98f5b41124c8f908d09911a2545569416e7b85b9ce3fc85655650368578c169432ce56240f3694304e5624b90c15b43e44fcc39ce32c6ccf36555f0316c994a1085b9932045b40dd755876549916d3e40e76fc61d776e429439cb78c9b0e5b87395e4c8f963c01f499225a565445039ca50846548104f9ee3cc276529ce4c8f92cd47))
(br 97
(k 7 10 0x1770739ca5b8758609ce35e2dee59e67c856c39daf2745ccb196f695950609f231e4c82a877d6f6959530eb28325772f658c63db107c93a2545595b6553b034a73b5eab85659d71433a528d797b564b6b1218f2da7cb626542b65dc991920eb2dcf961d5f)
(k 7 10 0xcb177794286df85b9f2b682a8a57141eec787baee17e2dce76542eed49890ff10d39d9557c1ce794c5ada1473dc4346a9cecaaca0eb5dc6a5c50b6b12af8624f29721471fec5adab281e6b9ace43413b5cd671a54347f0c9ae639664da527e558b993f6cc1d6a385b8cb57d87654a7))))))
(br 210
(br 201
(br 197
(k 6 10 0x2de698f75940f32dd415dc5ecb7a762ca0d394a728e4b5aa09fe1875949d9416cc65461d7f33e70c654d10caadee585fd7768c372412e4aded6a8e0b2b966b56f0e15056b)
(br 230
(k 7 12 0x55c0f955d8f35a31ec4863d576553b1572ee4ec6481e65a8cf32461cb76cc3dc55ccf1e60f355cb7192c78ec9feb284ec6757729437ebdb660e933c33c930678559ee528f92dd8f1893b205bb4e7294a7fa821a35dcb98e4ade32ac3a8e35a56c1f27096d5056b)
(br 241
(br 76
(k 6 11 0xd30e532c294a09e66bc31eb7879879aded791e1fe1967ba1a0e134c51c282a3baa33ac79ee32a35ea09e61eeb1879af6598ac8d30869967f8a09e6748b194b0f355cfb)
(br 87
(k 6 10 0xacaae0e9564b5ade0504b37454714752dad1772fe1d12eea38bbab2b7baa0f32cc748d8a8e5045dc3ec74a82b194b0fb1e6abb1e1961667b8a09e63ed7b)
(k 7 14 0x32228eb9867433aa0ac6bb8caae6ea85dd57046ab26bc86aded185ad632ae1173a4ceadec78ce88b96b434504b59d213e7daf60d31770e119f2956f2f67b8eb2cc3850d1b31567d8868689660b59362945a8d1564fb3046a4bf845ddf74c3850d32c37e504b309f1fe7d9e6052ab28b833ca55043fd6b3a46d)))
(br 252
(br 76
(k 7 12 0x2ee52855b1e22eac9ca0dd1f22b251c9f17e8b8bb95931e879a613b2dc5ddb305596f45c2ad775641a2b78bbb46a38b3ad62361962bc4f9560cb2bc9d0691a62ce8d8d796e1a26591ec79ee0b382ccc12f472ab28b8ac8a54ec5056b3ec1ab18c294970fa07daee52bfa060ab2b7baa5e82556f04aade4789f3445b42cc1fcb71f42d65794a7c9e637e624ad834e68a825282acf730e0bf3456f5dcff)
(br 87
(k 7 11 0xf32765ac6ccbb96b59c2dc276df977564282d78abb7ed996b5ec6cc5dcff1732eea385dd6f1775ed597543dc6985047d87e2b2505890d10f945ca096e5581a61f8b75dc594a0b12d986588b9412dd3b0f91675056b0b58fb2f43ecf93cd8f)
(k 7 11 0xc487993b5dcb580daa0b4e2b251c8983ecf33442263455958d771955cdd516b2eeb3811ebb96d55c1ee36667aeeb1834cd59632f419658cab2d66890d5bd8f13b177089a2eb296e1a22943dcb76cc594a0b1e1177cc7b879a361172fc679caac87d9415ad7b)))
(k 7 10 0xd98d498963c2d43fcd10294bd0a53e4f33ed590df9b35dc59cf35043cc5bc8f0ff434a1a8e1e659c394e95ac0a53fc7096d5041f65585dd633fc3ed088d1060adeea9e6ac85e87f9ca1f2a095b5ac2de4785dda91fe8694351c99)))))
(br 173
(br 116
(k 5 9 0xbd96ac481fe57d0d0ff2f4b5654c3861cacae62cc61cff1ce8b96b)
(br 206
(k 5 8 0x58c6fc37eacb46b7b220b2bf22ca608709964c8d4abec38d98352e29d12dc65abe5957b)
(k 7 11 0xa3828c990c4ab257c6b0b7b2a418b91a32ae58cc39365b8655a32c60b76556f0b191b6557f16561c8f05bcc396eca815f61cb76549b05a8eb654264e132d0d1170eb6fc3acea8e56a42d65ecb1b222f6c48d49892cac398216b6442beb9b2a58cbd85acb18b59a6195594e72641cee9abec396e1651ad11c2cac391e32a868c3bcaef8ca8e11cd7957f32cb3)))
(br 215
(br 195
(k 5 8 0x1651630dfa86738f71f23ad4107c8a09b30d3654b77641a35dd4172463c755956a547)
(br 189
(k 7 11 0x2e4c10e16745dc3cd5f312528af9e51c264bae1a30ce94a744d4a86bb85c9a91d21863acb703ecbd6acf357dc51651a93e609db92e89a97855f0b2aee1ee46ceb505b30b2b6235257cfb0cf2363dd171431f216e46ccf5058f03ecd99d2346374b71a30fb2ccc13940fb1846898222e4e8689567c8df87d879a827c85b85a899304e517737e0f36cca1b8e2c6ab9ab3459107db9a1ce1ee688624af3edbf07da8646d4163d59)
(br 183
(k 7 10 0x1e67c8caace31228257dc5189322ac8ca8b297f3166081952cdab754f351dc30ca9f208b9927dbae2821f6afb8a2826443e5955643a4ff2ec2eee89951417243fcb3b120e515f6acb3b120b71e6e596308f0f33e5a3645593441411c2c5b92625ad)
(k 7 12 0x6fd8f14336662cca8a1b6e2361e6c59ab366c785a8df8f908db7e72b2243470b46bb8d18868f957c8b8e5b160f968cb3b2ab98655a310f1ce3cd8f5fc282c78c48e128eb9879947282bfa9632a0ca9fe6cc356ec8f28e10e1804416fcba2e4b1ebba821ee6d478c678f19ee6ac3dc3ddd11cedfb1e3466557356563))))
(br 187
(br 195
(k 6 9 0x674394e93161ce31e8b839d8f5ad430ecb2a38450ce29b96fc0eb50d0d0ab366eab521a92ca609f218f7e4372ca9a910d385d52dd4707dcb7196d18d59656cd5f)
(br 177
(k 6 9 0x63cb583461867dbbe0ce9a2dfacec783edb519d5bd9156433ac88344ff65423c37e7f8f70af11e7dbbe1963dc74afe20b7e56763d41)
(br 189
(k 7 13 0x16b0e919615f3ac7b96ea08af86fcb739c46cfb30c4340f9295d11c2ce87d946d1857d0d15f6745058b44c08d96e565411f60fb68cd98b798246c7b88eef877057c7d674c5846c5f0c10816acf93eca71bf0cf2bed9ace7984b8ab063c790beef9ce0f727c63caf3ed43)
(k 7 11 0x2dd8b344b58c5a261cb5ac6b4c79956ac28228247b56282e5b167982d6698305cd3edcb50c7441961ac7db7eac8dcb2a1df6e58b1131a616b34cf70608d326ed48b746c62dab63da30df93b3ec6cd173161bb264c5b2a2862b20539a6dfb668b8c58624a5304ce9f63c650d956dc33a69822669a2ec5889b5622ed9b1e1ab39c744c49a20e7226868728c7a86ac873a8e5b90f1ab1ca9d8608709ca0609f6c8bc26acf968d57))))
(br 124
(br 236
(k 6 11 0x16319114336ac7af661c3045ac2dd5f30c2d6bd8afb0e4c8aa2f616e3055f28e0a18a09f6bdb1e61c5ad897e42fec798914161de52942cc28259871274e10d589e58c2ceaf94361d95)
(k 7 11 0xc5821e498a530c990ce87f55cb183adb92bec396e2ae2b21f652ade0a53ec6c4eb2c6c88b187d8a55bd8f16f62cc398218f55c3e6608304996ad6f3cc2823057f18b19115f6557318f372bfaae31e62c62c5590f1d65b828d8b18b0c5946f99a6798d198f2fe352c5982b7813a60860bf23855f0fb5643665acfc94a565e10e88e157cb58a182acc13ed596442be7d82fcc145da95ede7))
(k 7 13 0xc58395593166557318b5b42e6c7a962d6b186e4990d68e54ecb5872b4e6ad890ef87294e7d853a86c88748624564c31fe36b9a14a1a24ec345652d6619321f6afb1e0e551cb587d94a2c67fb16b78b699561c6245958b2961cd2bec48a3860b9a57d910d68b7352a3b16b786e54718957d8704357f55c282e28a08c8abed9af628e0e1434608cb57d87764eb))))))
(k 7 11 0x35e5bcc9809957c13f1f2e6adeb2b522a82541667c932e285b8c5a8257dad10d2860b739ac3b666a565385910155d124419335ebdacad48758595932240b71ccb31b91744a9f270b3a18216b58c3e58772c35a6e56b18757cb2a7e2ca2cc7f96b64d6d))))
(br 114
(br 204
(br 182
(k 7 11 0x32209932c4777c5f9b13440879a2dbacac388b8b28d122ee58b2b2634645cc3aeea18c982ca678698b6a195613b17b37eb29561a1214b29826898762c5ecb9829456ab23262eedc932e48dc87c899595870f91a55643d21e5590a70da1ce6e9324287c8f49ed26565304fb)
(br 212
(k 7 10 0xe969dc51d5594b9031ebd9872e5c518f1b331ebdaca1c90685c99d5641628b9410609f661c850b10c59f25c81b577265d533ae281f6d986bcb963d7b05d982b785ecc13c2ceaca2a831eb78ea9bf31ebdab21593045cb8a0ea932608b9595a5)
(br 172
(br 125
(k 7 10 0x3540ab224d1042b4246c31cd52cc7146e5a5374990bb8c6bbe558c6b662eece8b9857ade3267241cc8db661ce55af6d284c8f9091225892b41ce46c568428ce9325b9a21a56e45dc75b3a6182ccb72366394a0c31061a55ed5f0c72bc61039ca5214244790618ea354893440af14ef698e3745946d264c1)
(br 160
(k 7 11 0xbb87393b794684bbace2eea188d83ad7b19332d6713b236172659661932eebda8613b7e4c482947c9a15eda52ac4ec7387a4b2b6a1aaeab5e59c1cebda864abbe1d5634c4832d6f2f6d2b920eab4a2ceb2af635e1a175583635b3)
(br 139
(k 7 11 0x6d58919d64d732fe1861860c36d43d6cc112624d295a38a4345694ace8c9982bb82ca4398f15433aafb121822ca2ee578cb31c3266fccb43da55bc0a5344b38e942c1d2d98c1060872eab6a0b39433dc858e72142b4305430c159c74baad28a19732b6305655ec3e4ad856c556443125595b6bd8d)
(k 7 11 0x36a3726d4e2aae07390ada9c55ec5dc7393b60df90bdbaa1af2beb7b3a6345ddc51546741663d2b299d6d5af62414355d7710f35e2ccafade1ce18f6bcb317750cb3af6d28a18dcb6a09a3f2eab1a0d7af6286bbbaa6e5a5032c4c8af2beabaee2bec185dcaf5bd9d1891d5694478ad87555b6350d1a550c186b79830755630cb695575dd9d345a3))))
(br 92
(br 252
(br 210
(k 6 8 0x8baaebb855d175cc1a24285dcd17142ee4ed1768468432c850f9342eaa8222eb2af60b739c5dccb14175432d6515f43c32c57cc33ad87)
(k 7 10 0x2e675459da11832eedc807921424966a0b1a2b60f91f4290f93aa24832d1713b30ce97142cd0682cc2d6d56503e8b390ad085dc896e41412cc59de505ad0b1a2b631659c290cb0ad15f1f5d5125c5024d7b13462d171673162b58705dce750db514318b39ded5943903fd7745c3ad410896e4182684ad9a21f2dcb8a0ada76429f163431e61ded59589))
(k 7 10 0x2822ce19162dc91d2e28c58609364dc2cee386bd7b6ccc5bdab28aa02f6d9987505a10cb1410bbb1ec390a3423e5b97145506e50f0f92b6af8c78ff5dd170daaee3ad416243e43a5a11776e41febbb1231e624dcb0e0bd96e7393b0528b334ebb8eb32d41695e5))
(br 82
(br 252
(k 7 11 0x2ae8157731a2b62ee149e9714304f90345770ad6d5b922419613268a7651cc6844b6a2b60b9b1ebb8522b6f48f90f90cb2f6bb9d2e283a1774123e47483a5771f2ceb8a0891d242b4207ca8eb981d28baaebbb72d2842c4e8fb30c15b674993442eece867499344216609f633ac3abe1a231c659b950589)
(k 6 10 0xa388baeece8735770da216186265773a47cb8a2a89d84ed7b3e23e5171470aba2ebbb7217b45cc3b423723e54169455caf8c78ad977675871b950589))
(k 4 6 0x598869820d3434e90c49824499d0bbb4262557))))))
(br 216
(br 116
(k 5 9 0xafba2d292219d1542fa9d87c94163da56a40e669859832df92143e8658c393625c79122d08684c3304b9)
(br 124
(k 7 11 0x594b12dc6a8be86aaca6087d14304095a2c41aa568fa558186568b117a5b8879aac3816e619622b42c44c8aa60ada1aa0fb55c2bccf06787d8a72ec811621895a708698ad03ad4122e5acd30635e91ccb28c3184b7157089062878f73542863acc3304b9)
(k 7 12 0xb7aca57c5f49105ad3b31e5954164c3ec489ba31e57c18f694695915ad654fc61c225931b30c59b751d873ac64c5b58728e1662ce44ad69f8af87d0d088f57cb58eb0993058b0759ce30d430b996f0e761d470c1073af61af6acc6986316c3b42af8dc9931bb2766e4e9863b16d0ad659b9227e1655047593f7642ca1935945d264c16a4b9)))
(br 198
(br 228
(br 116
(k 6 9 0x186186c38a09a127e1863f89fb0e57861ca532c30c30d7b0c494ab5b3a05b8c4ad6505f929422eaf96b2e573)
(k 7 14 0x4882a89d922ea99d1430342d7ac64fd7b0991c2bfbaa05a8d17545e96e10d14e599962b66aa761435ec1636fc58d410bd5acb3684196598a199e15e0f2599aa19685b260e750cdd06bd4339d3f63c0aa27eaf8e5b4ab5b3aac82dcce86aa764886749d922248b585286a9225e8df8aca1e4ed9d22419652870892244564308599225e85ed5b27ece932c482be5ad73276c589f8eb50c4ec63d870d10b9c1a268188912f56b2ccb9))
(br 72
(k 7 12 0x4ec67457cbd0d54ec0bd2dc6ab42fc93205996e9d8759430265d30cf5ecbd46c3acb730c33c21a5796e8582d6ce99e2d6ad9aaac85f457cb7294d086e89215f3548908b96b2241aafab425c8d28ab8920c32ae579120b34ecab972f08d785e8852dc6a85a9411245acab91b0bd354891430688852dcb32e44ec4fc30c7f2f42f46e90a27ece932fcb1215756415e61867a16d286944fd5f1735adf9624e9)
(br 240
(k 7 12 0x3e4b68c58d51d20891f2418af0e957d892e42ac5edb31af56c17a44bf21862541d27c93f6cc3a55b57c1aa7c93f2bd5905045a833c69abe27e57b4a4083087396a44ab25b4166ad93f0c896e7c9722481ac59a760c32b6af99d17d55ce902dcc3294f91a50bdb5e695f904ecc310a5b84a9aa32d5f56479)
(br 252
(k 7 10 0xa0839cd096b2825b8d53e4126618a09962e4e91a51b57a4695a101a2d7b4242af60b76bc2b66a83fdaf08533aaf96e73b061432acaf9a55b5590f916b2be19610a2f4dd26430cf92941d2354f90b5ace27ea18e9624b90ab98e28265834d8f17a0b75ece74fc30c3ec891833a4eb0d53e460c60da319d5ad5b56461)
(k 6 9 0x3a23425c80b339c9d1aa7096d3e43ec42da31af214ce8d194334aec8d284fd5f34aceba20b39e5214ce849265a156419d56cd506ad8357c50d6b2dc30eaf861d8f33ab59960c32dc2645c9962b63e4d54eda9)))))
(br 96
(br 172
(br 104
(k 6 9 0xcb057c9315e638cf0b332d0b0c4aae19ebd8b283a91257823d571675eccb30c116ab9630b306322ec88286df96b2ad8f5ece7)
(br 76
(k 6 9 0x3741864dc552f422e63831cfb37408f164c30b588211e1a8aa1ce4297af68e886a4fb2141d168c599f65eada0bb45c5582c8951ec8587d8ab87dadeb28bd30c6d)
(k 7 10 0xa1aae5ecad9932d610b58c42d1709fb1264d6b31c18e3787d95608f55c63d6318f2c65bc5dc748fb5ede320c3ec11e7dade18ebdabe0895dcaf30c50c7d96b0bd16b32c5ad650b599633d891ec5ac5789fabe7385bc8f0bd31c63c63d630932b61d6b7bc6418748b58e95dcaf0c717219eab8758fb5bd5f30cb5)))
(br 124
(k 4 7 0x21e1fc2f655ca508f5b4fb15f3ac5b4cf)
(br 196
(k 7 11 0x10d0c31d47486584a98e4c85acab0598b51d4e908595637431cbd2649107d8e623c17a8598e4ec27ece8bd5ac44c9d87399d0352f56b7941ced18ce8bd3edd10c30b593b30dcd16a7494a0498b71d452abe5ac23c7493b30e1ce1bc31cb745df10166af96b344e7214684c3863ad61ce11e50d177445ada9594b9)
(k 6 11 0x1170b77542beea87944d735a10d09ad754990c30bd98f0e72dd5f17705c9262dd5f0e717a6756b7140c306a2a97abe8a199317b18e39ab69f618f5ec5edcd5ad65265a9085a2e684e9))))
(br 72
(br 116
(k 5 7 0x42cd30ab8af2dcc719e33a2b255c930eb0fb2fc14a398b93bd3b0c387d21a5ed772bcc3)
(k 7 11 0x1173463ed590cf11218e4c8b96243cab58b90b50921e40bebb93f0daf1869b6e19e30caf5641562ccd10879566983f8bd17b2bc2bcdd30c9950c0adbda27e166ec8a52b5f90b36a49906889a1a65e8344a517a428688ad1e40cf1f4595412b43eca097a1d633cb51242ccb682882ccd31861a82cdf50a23e95a4cab2075aca698c30b38b3764564c49c9684c72e4b7))
(br 228
(k 7 12 0x504ce832c7d2f43c832c56856bca1963094a3846e4ce81a97a7445ecad8c7196f2849265891890ce9965cc11215a4caee43d8f2fab1832d7702bd9d5dd8f0bd6256f032d8f1e464c1965591b63dd50891325eaf6ac830cbd0638eb0c2ea8bd18f23cb70344492dc61cb58b5ba66596610f1d62d66396ec582cce70759ce69823c1849915ebb99616a3acc350cb90990fa1020b5625f913b05a9de658f25282d65b81894a65832c9dab63acc32e4e9)
(br 240
(k 7 12 0xcb29434c50cb39e50228bd2b4890ad295892e415e294b905e95a1572b4c316b32c895642e4f907c97231217a78c57b26ac9d207d1d2d496d03ad416a42ca5b9f228646c2ae6982cdd931cb704496665b125c82e42245c8c21025ab2215734c658196bdad63ec896241725b8ab3f213f2045ac8916b0e978cb92bd93564491a91f2065af678d9356430cbd8beaae172294cb3a479)
(br 60
(k 7 11 0x1d4c98ab993594ce9a156407dbc6c98abb1eacbb217217d674265652d5a907c865aee15933d7b64c2ca5b4bb96a1af1fc4a82655910d6e59d2daab86789d1d12ac2dcf91d26a57b63c1a633cf905c96ed48698cf33a74b160529d2658d0af62be594eb61df9)
(k 7 12 0x1961965682aebb95b30c5acc708f21a6593216e7c94a16eb683165285ad8f30e59cc5912dc85b88f11b62c2f65b8cb13f134294ad59c3e45284d16b14a56a86c487c9d25c82c655cad30c2f6b5996065912bb95b05a9a69f9320659935dcbdba217ac49d214a0a532c8934559)))))))))
(k 0 0 0x0))))))
(br 196
(br 174
(br 178
(br 121
(br 108
(br 159
(k 6 10 0x7fb5e1923fcb58be1a75fcb582bcc91fe38666d6b5bda903a2e1afe60d5907d324336b78cda6eb59421b16bc0ff4ddb166c66cb58ff03e966744c970d6705bdaf16f644afc16322fc81f4b31ab3c66cd376c4b7)
(k 7 11 0xff0f70b5ade558bf96f3adcb16f17f3040ee60b8615e2142499905bdcd62c2359d2fee8b4a2de4dc7f83fc9f3ac2dc7f85a8a1704d899ecdb7a0b33dc2e4d316f26e1a27f9ba0af3fc306db8af56434c3fcaf6cccf0c90af0b933db30bf9ce2ce688b7b822dec8ab260b5e2be1136bc7116b6ec2fe2dc5fd5916f19eb59820c591a5c9ee9b8244bd0264912f5ed059daf5646d2cd85))
(br 96
(br 92
(k 7 11 0x5ac76b861a124cb58ed27617b39cb716427e758d503b90e3d4d307ab5e6886a84a85a134768b2b3857867b622d415e33daf55c1d4268758950b4769eaa18428cb1ce13e0af5ac8b35426811667a6e21c8d04693e32ced28439c126bd9aa10a10a2688d344b3)
(br 100
(k 6 10 0x1d606d28442b7a06a96f17c33dcb0b38b22cc4d70c19ee18b3aaecb8d0ad67a8355970775ac18ecb93f3ac2bc2be070c740e439a719ee18cd9af5ed59)
(k 7 11 0x1af59de313f35e0e1aded793f78c830a1b3659c3bc830ef105b717b2ced0865875073af62d47d92a2f612a4189b89b1b4354af284142678d085095e6a922248374830d52bc32c6a90a1d11b4579423484dcd10dd137345b3167684375e506aad60cb744ed0ed0ca355b11af342bdb520ed6bc236bdb427a8d09850b7a6ed7859d3f167352bf89f9af5bdc305bcb36bd7b56499)))
(k 7 11 0xbd11b08d8b3a7e768852e4cf02f4ed2e430aac9aa27e6898e1aa0d14fc27cdd26409533cd52e4d30d319731c2e4eb0ed0ab1da5c82bc8d8f733c3563dc950fa759920b3972e185c9d630bc20851aa5c85c8d513f1d669bf24882458501da6788520c57b7a614b96c4b5)))
(br 161
(k 7 14 0x37a6793f66c4fc3d4c16bc1fe6487f8378d16f41fe7396a5980d325434ced2dceb077a7639cc12c41d6c193627e1721fee98b53ac1fe7593f26da50739b14fd9b7ec1627a8d8a7e0c596e758768ff06c9061a25796e6781ce7a95643439c3b44d9ea1d639cb32e4c16bde51a107f99ecd86aaf60cf1d6df875a1ec1a9622e33c15e878eb12239437a658a3364ff0a30f5146245b12f61ce0a32dcff364ab0d317b1576f4c1354dd)
(br 141
(k 6 10 0x44d6f2f61e338669a2e32e5bc16ed88305a51668b9a63ec7bad63366947d8b78cf1b73165b9d6c18695830214c934ac19d62d66cc59d836c42b65acb30d2966d48694649862cd6770cff)
(br 171
(k 7 13 0x758cb0c91594dc16b194ccab2638b93041dee783bcc119e638dd35415e394d50ed1222e439d59305c3073c6eab2608739721de6ab666181b2738eb2dc3accb44c19ef18679b32e4cc86e8eb3c6b78324a90c93650d02a4eb434cb0eb15f316216cc8c599978ce198e43439c438f52e4c119d057b6608594b12a489123659d33c6e8336ccb422655b07a93257cc1354d3)
(k 7 11 0xb50dd2446cdb107396656c9f9b20364e76ccb70859ea64873ab2608644c701853f70c185f909b956d896a19e34c264c72446c4352c88c2b62e7856cc2b36644c736434ac8860d6f1b34ddb10678b36cc8696f5ec069afed4a160559172bd6f3ec3ca31d9d1f6778598599aa62ce770cc10cf1fe30ab78304c30e51826443fd872cc3648696f34dc332d6b)))))
(br 157
(br 181
(k 7 11 0x2fc7788a95e57c1e6af86c4e197b1e6609de9b8738f70d48b930439cb32fcafa1a15e1ce33e7b97e0bb39c1a6d09853cd5f62c1d257860ca317e2be3865798632e182e194334cfb0d898d19178ca19a67b834d5b3bc2bc364dd0af0b70dee59852ee608c2867c7d966c8a2a79ade0b356c634548e50f314332cd9374ff)
(br 121
(k 7 12 0x304b968433662de1332c2abe0d7ab23242b2d98689825cb320b367d370d0abe1922cd9f62c19266ccb9d67face2be26e649a15dc3243dc3458b2e4324d55ec3dc264c108f04fb2ee69d61b215e6084f9d6de868b5e13e3224786bdbb65d150d906cb5e0c12e5c56b4564d12dc386d788a8cb9823a83bdc332ef48695cb22a22a67460868ba2182e0b5efd86bc8ab863443ac8a8c178436460b82e29920dd36465ceb3fd6f)
(br 116
(k 7 13 0xaf0cb3fc33e8585b9f63fc3fc3fceb7ecb108a9f6e786a9371833fcdd0c30e99c365cc11af6741a6378b10eb37a56c1f4e78dd715ad1765b88a81a642a2a375e139222acc83ada90ef1d6ac982648c19feb785990b0630c913e26e5b97675826e4e97626e609de0c15646ac859832dce75ec5ec4550f15f3ac34c34de1068c312edc905c93acc8c1034cc193af0b8a648434c30abb166987590f2dc304c968577)
(br 171
(k 7 10 0x1370d32e4c1042cc13541d66186a9a6b386a90d5ec1f66087db860fb304d35bd5907d8eb59c3ad7b24c1d65187d8ef3541d64e87795e1de3acbb9a66585bd590eb1aab68758d33d4c13241d626ed198635e1f6b7a8605db1635ee9aee1a22ed6f34cb7)
(k 7 11 0x3ddaf066d9927d9f07b9ba3acff59c454d79a11a168c1ded39aa15e86873b16bd81c22645cb5ed68bb01a27948531ad7a2a2da6eb8a39a645019cb0dd38a16a62c578e19ed704162e9ba2fdb5e648658cb8950ab6f416e4a8ab6bcdd3fd6f)))))
(br 171
(br 181
(k 7 12 0x7399d19707998e4e9d29b8af87995f33d8b06995f33d0d18513765c1a618b33cf36f59b5bc1ce2367999e0c10c162da110d316c2abe1f619733cf35bc6142bd6f05bdbd3cccf85ca115b10b1e66786799b21a26e3d41c2c2b4ac5abe1a63967981e6c5b7a56d9b5bcb703cda533c434c59a567d670ce93721a8586756f0693665dcaf0e91222cebd99e7982746f4c14dc34d0d39dbf)
(br 175
(br 91
(k 7 13 0xec8bb226396158fb0999d61dcc76646656d19d35e0af655370609a63a275a1abf835e798d7937133434eb5fc19d6bcd31e6b78d18d19ce3467d8b79e6bbb5607d982b68758f33321d686afecd87597f0d5aee19e694d58d5ada5fda30bb74cd30bb9a27985d9d344d8b0eb1f61af6ace7186316798434c144d7b)
(br 135
(k 4 4 0xb79a60c9434cb0618d3674d5)
(k 7 13 0x3b21dac28851a1674b786486a9f662d6d1131d22265bcb69822fe6e8d5839d991aa435a30bb32577073b4616d304ed61456469cc5aee3ea18263adad08304799d60305a35ecbfb5e346c283cdab1131ced1aeeac844ce513721a1ea5c9827680c14cceb23c1827597664c2e50879831cb79821ea6a81926aaee3eb3a1a13cc3ad1305dcce8898c36bcc1564769ce50867844ceb32c60a1a38619d17b305590c13b4e73a5bf)))
(br 172
(br 205
(k 6 11 0x59c21c22ab7c0259d9706a9ba688d79910649a6cb820cc15b4bd83cd672f6db81dae89221e6b397b6845799e2fe17b33dbd0d52ce5eda101d260b7e43dc36150b04eb4e4341824390b5b46bc43de30665af6fdcd5fce7)
(k 7 11 0x6cd7f0608ef5fc3257b0e89376fc30d7b39c19eb38b7b4e798665a310f06c92e5b85fdb31bf68c877447642dcbb10f1336fce72745fc1765bb4664aeed786fc1cedfb32d186bd770dfa36c2af65bc6cd676941ba3cd6f0dfb561bad9afe1e645c4350b5ed91))
(k 5 6 0x43c33a61b42176d999221e7d443c33a73b7ed28879bf6bced))))
(br 213
(br 175
(br 121
(k 7 10 0x2f60639ceac8b6b422da9f873813e639cebbc2e5086bcd092626e27e3b8b313f2bc5dca73240f5304c73b5bf16f3b20915b5a11910479d65a96f2f6d793f0cb1a636434c15bca3ec2e51518b0ee6bcbf84fa6e63aee5b8d88699b12445dc9f89fbbe674d902f663b5e685c30b739c5bd3f305a9)
(k 6 9 0x10b038659b5eac9ce12a374d49fe1fe1cedd8bb99617732c304e75fc32c4fd6f22c16f6a4fb0d198327ceb05fcc1564769ce5086bce71d63a6137305a318362d770699836756f05e9d61b23b4ff18339d7f2dce9))
(br 172
(k 7 12 0x15e7986446391b3cda909915e5b846cccb5e3361b73ac1ce508b7365af74466c1ee644d96bcc950d7f1a331a35e3a53307385ba667490b8304e71b2d484f8639ce364b73cd375dc1aa46c86a86bd80d52ccf33045dccb01f4f32845b9b237e2ee4c85dcf320c27ee48284f33041e6508da1422dc832f409f402799421065b9b2f187997b2bd6f)
(k 6 10 0xc6a362de1ce509d218750c3fc1fe7a9ba1baa5afe0d537446ceb10b4dd7b0c59b11d66bcc296e1661e62dcd90f33d4ff5bc1e612219654b527f879879b7e152d49da1d20b33a431c274d93cd3717b5bcb75dd41)))
(br 206
(br 181
(br 134
(k 5 9 0x3a4f08749520bb9912be598cf2a41d22ee34b52609962ce30ad499508330a5dc26e4da7eac8275bd384d9)
(br 106
(br 212
(k 5 8 0x3c2488ad98508ab0ef89b238a0ef70c4cd3726cbb8f09c305ab865ed9b0f0b0aaf98e3862f6cd95f3ccc1)
(k 7 12 0xad96f2be2ee2f66f56f2be678306639ce37a79a7e36e1d2998b78e95ec5658d0de9ce62cb78639fe6c85bd7b15963461c9b83fd77504c89b30b96e3225dcd08e1b0a1b20b336472cc7644d0b7a0e50b50b3274309ce0e513a599152bdc91223761ee9b9b27086c8ad8a09875de053d5bf0ca8e178456431d029ea608635c318d4dc3d4385377c45dd4136567))
(br 78
(k 7 9 0x998739b20c127e6c9e60609ce638799b2748394b30d94fcff11507d9b2608778699ee1b27f9960d345c364649fe7486088a8c13a40af614b31c33369f9b279ade22a1ce1b242885946748f31a91223d4c162c3941927495e3d51b)
(br 246
(k 7 11 0x39cbd982678e113f1826c89ba160609523655b3d419e454a911527e30cd91826482bcf30f50c13ccc709f9153256f0d915939c3dc39cc13cd370679c32a430433d7b3251b04419e2ccff07a98e5bc39d3730431c2ccff32c49)
(k 7 10 0x1770e531cc162c2b6614bb99618e60ade1ea3951b0c90bd2441ea3fccb13f1a67495212a3a42ee16edeade698bb95b3dc1e6b78c926e9f9b21ea0428d2de98e2ee0f566c2347db4a5589f85eda56f4c75bc1b2998de97b70d373045bc33cff08a9775bccb1770f51136f4c702f46931d6f1334dcc10e530644d1b12609)))))
(br 175
(br 121
(k 7 11 0x1d64ebb21928a8c218e34c34c991ea1aa0c72d4e92bc911156641963249d04e869932325a91ea0b3b86e78b7a7e306ccab2638498c919f0e74cd59354c10ca9922ee18b5dc3fd8573c9f89f866d48306bbab2324a10bdb1a2b23247fb06b389f8c11a97b42f627c910712d446ba20e730460d3f2743d5992dcd9)
(k 7 10 0x3522dce71c2e28306c29ceac8c19853fc0d316f3059b0b72fed186c8c10e190d7059960d590a90a932c59c639152bce111508a90a3863866a8bba1ae795e2eec385dd0d2de69b2a34252cbd8684e50c7304e998616f17f62dc334c61432c7395239e6c886937305336a4e9))
(br 172
(k 7 11 0x694d79e60af1833cdd14fc0eb2cc99833cd93cc8db6633ed1a6e3460af3cc66e0119b6a43acc696e9f830673a7e3ad435fc0eb6958326e2363cc91060dc346c9b9820f35dc9f8748f324439599133304af0c132c1af6354310d26e694e90cd9926343fcccb06799b2b383cc67867b5e02dcedbc66c8af3cd3f66c0d12dcb39e611b744bb8799f14fcbd0c6879b869f9771d16bcaf60d6f)
(k 6 10 0x3d4648d9a361fe34a768698bd10f2bcc93a41d21fea19d61aa11b33c75a8623619e74a6ebd8364f306c9e6152d09660af3427f87f9e61527499e0ff3a4799d6b383d4ff05b9b27991b01b29b9fe2ce4dcb7274e95dd41))))
(br 227
(br 122
(k 6 10 0x16a36416e6c9ba3ad432be2be316d282e4d31c334a60834c7b9b214259cf29a5305bd33c15e608a187f8f65486483d96e33cd90678992443fc3d952d085bc6f19e1467fb966e83fd6756d6b)
(br 115
(k 7 11 0x30eaf8d395950d7b035e6e93a4fd591831833a55f5fc50c86857cb762c3642b6d4b8616ec5b4a15b6a47f90d0284e132a6a8349d23058b2741bf3558b0cf19631c2a4d34350b0bb26644c4cc619d20fb1d2d4830ce92e470c7d8e9564c14dd6b)
(k 7 10 0x1fe3847b86e99b2f65fc3ed8305b93a33c75a82a185d86b45d9d65b84cda526e7f83483ac9d6540c675972a087f8186ddace7dab274859d8b0d31a5395130519d2143375a51927f8608fd98359c27e7489b861ade60b527d833c33da530e7b50d05b9a6b78c89a562c305373dd6b)))
(k 7 11 0x11b034c759721672dcd93cc1b26782bc5b9b26e82dcb93ad435040c10c1324304ed1febb834c2745c9825ab5e79abe06c96e6e81ba699221ee2bcbb95b364d50de8cd9ee7f85dcad96650d6f32c3367fa361c3286804a10b7b625b8858f759c37aeb9c30b399e56d9b2bef2866dc33e2316c8c0a28619f6f4d097762da53056b)))))))
(br 138
(br 172
(br 204
(k 7 12 0x738fc8b9bdad0873839cf34cc3040f35ecc9ae64ecc93ec1928d8a20c1075af6649f6059cd363cf3073ab63041cead8c1804e94cc312140c315a7287387b88a394d5063485004dd26431a8b85cccb4ccb9056d955bc2e665a6664be21926343243e4a765439d1715f16763464cb3af617377c294c15bcfb0759721f65583ac73ab6304e915f15f6ac35e74d6763cf34ccd9)
(br 194
(k 7 9 0xb58739ab16b63d3f11b1222e61323488d97a608638b5a366c8184c11ed11b234d96f44ec2366c9ab2e67db92bd8b3816ed298e18f3651b3ec6bc3548d9f6e48de8308b53926f5d10fb061079a366cb7ac7815ada98e2ce3ed7d0fb46da530557)
(br 114
(k 7 10 0x11b6957b18f6343a48d8364e9236c6834ce95bc11e6585f48f3bc23ce755d170ef1aa0ef63d7d1730eb364e905f5173bc23ce755d330638d53a40c3694c71aaab82dd8f061b1efc9a105eb1a4ca367d8738182ab98eda8b987b8cf63d1b0fb5bd6b)
(br 224
(k 6 8 0x6a9b22fa0f34ec55c6c992b78325570304f32ae64ade5ebc207d9aa7c8648621221b4d90bb97355c46d7b2f5c9)
(br 124
(k 7 11 0x3a5172660c11b27257b0ab6340a75ac999e63dc304fb70c4cc37a609f6d39aa1d23543dcd29222761aa48bc21a52f40cf3a5bd214c115707d92a79829c599e6558798fb354d95bc7841cef08c7b92f88609c93e216755de12f57d)
(k 7 12 0xab8fb3466081f68daf62ae56d6f3641ba4fc375572de60856d1b0b3a36ab8182b39e6b79b3008e88c782d659c7146da50b3b1ef88b3ba26cb1a1736bc5accb9733edc906955759c1af65d6f7342d634ab79b2d4bc20798e146d670374bd3057d03ccc76ac3a263b7a1673651b5ec1e66397d045d673651b63406390a6e9820c69f68d82f67db5215e4cd673ccd95bc95))))))
(br 190
(br 175
(k 7 10 0xc3474b69ce5acc10e12d633c7d86647292616a1caab872ad6449ce6a85cc619d613e1a42a59d39c0c36acc38c399d34ce71d670839cbd98d68dd13a41f26082e448b9209d1665c8f9305f10cc9aace86141ce609f31483ec951825e86a8cc94a1aa48b3ae885bcc10665850fee482e431305f15b4f3)
(k 7 11 0x63c1a6a191b17a1566583a470996ce870ae68b8b982ccf339c5cc8da2eb68798e70e71821e631673b56998354f30b9982739f61853a25b4fb4ec18e374e896d3ec16d23c5d9ca16d23c5db56778b99ce8b8c28b798246c394e12dab5aae1962ae3a4e71874ec2367b8675570cb23a749de0a923a749ce8b8c696f1571573a4ef5ad5b))
(k 6 9 0x192c1a3a27607db92578c13242d6236e4b2208dad660b36c7aae2d6ad82bc7283f96e1f660aae0c12e43326498e79818279879bf664855cc16846640a73ec999e6e4b1e38662d6b3555f)))
(br 114
(br 198
(br 182
(k 6 11 0x3be39257cad8adb8ae18afb6a29615661d675fcd50c71771a442d5b55c2fe3fd41059ae655d6b19b5651b15719b56543)
(br 190
(k 7 10 0x2eec797311b1d24ec4ec3542a4cb3841d254b52b5ab63660899228b8d9ad6ad844c91276e886e4f919e152ad8d8a7632e1deadad670aae1a356c6847c8d0ad66a8b9aae34674463da93a55f0c795779470c46da97c42aeefba23d22d455c4ecb524415626650bca13a2943a4f971468da5185e111b7243464cca166559)
(br 175
(k 5 7 0x1a10ceb422b63e57f3545fc5ac4cd77675571a30c33467d47f1ab56c1fe4884fdd136474599674e9)
(br 210
(k 6 9 0x1571d219d5dda706d4e8b3abb8745f91b2785670ceaee31eb39d27f84ccceaae19d364e95bc2746fdb528219d59dd1157784e48ad856d7b17b19359df920c3a2bbb6e2ee56c993651b)
(k 7 14 0x4ec85b461576fc675335dc6756f05edf96fd6718f2f6236b386fcab352674911171662cec7863cfb22ede8c78c7a2ed49b21b21a32bc5bd33674266308d16f59979477cb38abadefa8132665f745c665331573323ec99ade0c9b6aedacef88e29e3074a2e1d27d95e2ae99bc223611b794910e7664236489a2d08d793b2ee5bc4ec6d4d19c363d6b5046742764e90b5ec37e7dace1972aef08c799d72433add86f60163cd95ad9b)))))
(br 204
(br 172
(br 171
(br 209
(k 5 7 0x5dc33d175cccd8c29c51c36745b46bd737f4870bb9736749d0ef9bf32cb98778c98afb5e6391b5eda5)
(k 7 11 0x16f65cb9b5e6141da0c742c43982d78b999d1dac286185c8ad3b45cdb30cf1d235656b3a0b932c3265ccc742c31c87305f70dd37a2e6c98d286391b5cd778151711319d366304e708598f304ce9f633a66c674b285dd8f6d5af19d694d10d310a336e7861aee186639dadf8304c71aa1ce1ce5d8c769c5bccd8b78ef5cc5dccd8ceae6de85dce769c5d06193a2e4304d52242eece8675773b40af8765c8c742cc132d33))
(k 6 12 0x1670d799f6741fedbb1ebb8638674c7b5e33ad2aee0f9354714599a556c60ae6748d18bf8264d918f77c2ccc16bc68d932eea187d87d90a1f66c9d21172fc67a36bd833ef1a3619d3ec5cc608d29af675333a56f))
(k 7 11 0x5ed570869b9142ab9721d61f6aba760e92e455ca11331d22ae48b3aaf819650844b722440c145cb94ed570304b932c1821829997250832d331d22f648b3aafba2be87f98f0d38cb55d7d0608cb1aaaba7618261c316448cb55d5f5b43fc63867b861fead860863b7e6c463dbd0b3b6218256d172e464cad8c111b18e2e4ed5b5570b30ff1725b463ce8b7a1e36f5b13446ec2e5a50dea963758f45c5b4fb50d65))
(br 216
(k 7 11 0x1fe352d28d28b598f2bc37a37afd962396dc8b69baf185adcb38263dcd5bc1ce352d7863d736f5fb1babd8bd8614d0afab585bcc38b7ba2be9d2af86849d82be11ee19b53550b5acc11852165aced0d9831cc3304d521a17f32270b4a1cd35edeb1e0d933c3b4eb0b398650cc1745650c705c9828586085948f226488758f91650b2a16639825cba21f219f138d9b7231ce15f557)
(br 190
(br 96
(k 6 11 0xf915f26463c31d5724450c0ea8baae0ea50972296172af815a739262dc31c910b92ca768fb55dd103c2bd9cb5ad5f17b56c57cb2a96d4863d1b2de236226638fb06393257ced55d59)
(k 7 14 0xc7067a2e47ba22662665296b2dc2cae895916e077aee618d3265430890e20aca8606aab912568ac9d202298633c890349864e8c71721f22e4b70f915718b72cc995aa1830d3b0b595aab9d248831c8717a33c64c3e5332dc5dc6e8ac99e1ba5ba86166564266a19126591b125e105ade556c3863863edd13a55f11b565c9))
(br 178
(k 7 11 0x19d5bc6595b06991373cdc86bcb3ade16b34d8b2e459ce18b385bbc670cd32262cec998e0c12e4364e14355707696b784434ab93f26c78464c9f922365b90ff3743fd4b50c5acc78ff0ff4fc2e4342508679121fe5c892f08618f71d660855cc999e374ad87f9f661c56d6b3651b)
(k 7 13 0xcea7e6089f9d214a384748bd99116e3a4910e936439c39c8715f42cc155c1d63bce917355c356bd97317355cc769c2ce3a53f3fc1f659cb597a3565cc33d8f5ec63c5f8cf55d1b19133a33a658644b719d16e6c88996778431cc155c3646bccebc68d85cc8055b33a6c830d17304e95bd59))))))
(br 108
(br 198
(br 182
(k 6 10 0x15f3cc5651b2860d508d9a2cdab22ce3e411b66d67344b71c42ce4ed9b2b652c1f2ac8e2dd868864ddf16b0e255b3655cafb1e2ae157704a128615661c34d5b59cf5046d8f344a58798c39aaaf85ad1b56cb3)
(br 204
(k 6 8 0x33a33ad795b19733a56d6f0df9973ec8b863c9bb3aa0aee35e68cadaf60a1bbe1bd60d9d3ec8b8af9af65567)
(br 124
(k 5 8 0x4e96f26e0f75ac65409f97a5595e7dade7987b87bbe22beca832e579e66184fd5f3ecd5)
(br 104
(k 6 8 0x2ccf732c2ce16b00859d3f66d0d09face5dcff50c13f2bc6bc9959c2b65b96705796a7f5933dd1b0bbb3a5fc9d99306d4d2c02b599559cf3)
(br 134
(k 6 11 0x2367d87d8f75ac23616765c5ece73a5170bba3650cfb0caace3767157b78459df16bc59c68d7b0cea7e27e6755b5ad9b0cb0fb03ec952b6699126a8759ab1772bc6993f3a55f)
(k 7 10 0x15f1ba39e34c8d87d9d60d33ccdd6bc07130cf30d317b2ce5799e13a3eceb6f41d68dab62be6dc3dcdd16736e5ec59ccf1e135634c7b9bad78ca8cd8cea6eb58b38225a92ce559f69f88d8e889fb3a6ace956c0fb3cc7495b5bc56d7b15b1df29c46cbda2e2f6236ef8ab3ed677f4bd))))))
(br 204
(br 178
(k 7 12 0x27e7d8b387db26a588b89956c5ec5eddb32a0ff18f1fed89a23ed4b09f92a31e6087db3aaf9e635e166de8bd87f88507f8da215ed11d6f5b13444fc5647f8c377c5cdb365464cc78a58dd5ed1707fb4a17b26d8f1927da860c136663cf31ce31e16763cd16c41b362da565418b3043e59d63d171370c163c1f4c93ed57)
(br 182
(k 7 11 0x1592cc7a855d9363c1fe9d8295335641fea18e48e48c131c559e63268dc0a368564b30b3abe07ba6645df11b45499222e27e688ab07d8b22be6898261cadc0a1a22b6af8ada76f690a1574ec2b6cd899856d3366dc1565bd)
(br 172
(br 189
(k 7 11 0x6d491079a366883a4c709f98e46db51b42542944a8da2e6598c99922661336bc85173705b50d39ab27659b0af6863c5b13b09318e31e7dae65983edaf0c71f6b9992de81e6429a20933cc9508a18f3ccab0f31323a43a4c131c22ed798f09a0b39e63ac95294898b38a19673dc31ec99f668a36d287988bbca22e2f87b89a0f71e6368f92949f8a087d10d2643ccc339c9d)
(br 183
(k 7 12 0x19d1ab15638aad99d2cc4ccc908509114a254608282d7bf255c30533215b5042b6a1a2724adb56e2bda133282e2865d33282da89fb2a4e864c4cd5b6bc1331f61532ab987983cd5731d9b17333a0dd09531dcd855d1068a660c7ae6509e5734cab821973cd416f40f37f5af1af74477c45c60b26276d7ace56c1f6688bb91a2743ec9506bdbb86601675a5)
(k 7 14 0x7442dce68e94dc3a5a50508da137274d29d2d586ad9763c0e71d67faee08a18ead83698274ae618f5dc6748b8c73a41af0b59d1771a564d8f3cd670eb30a6bc19e6386388a2669b8d788bb2622ede992057cc139d3322e4eae60c20fb4dcd133a0eb6d4e99976cce88cab821174cc31dbf32ad784e99d61445d9359c099ae6de9920639ce999172743a41f6dfa3606d8045b9bf32663b4abbaae1673441e6675673ed3f)))
(k 2 2 0x7995f))))
(br 178
(br 124
(k 5 8 0x55c6e54307dab27983ecf305acf334d432ad6f1570a598279a6e0c155c6a44d9b950d0d)
(k 7 11 0xdd1320ff3acada361861575adbd1ba32a759e61863244c8dd0c30b40f315430d372e48d304159234734850c3b6e75b962962dea1860aaed7859d1b56c0bb59d1b05dacea1856d1b16755c374ca8fb50e017f4bd16f2860850b42e48d55c1e6608a19ee0af55dbd33c1674745bd59234429ba56c6fca19870d7a86b786bcc155e2517b0fb55c5bcc599150dfd344372a187d8eb55d0d))
(br 172
(br 183
(k 6 10 0x2ce2151b0b3b7a099acee19136bcf303cc55dc311b2ed676bc1d674ab62ce3260f36bd732b7009417f4bd0b58c9a367d8b59ee19d0c25b90089992ab39e66887d83ec429773055716b0b58b3644d796772c2bcfb3ccf9)
(k 7 11 0x31eb39731f218f5ad850e9059cb99826adb531c6bcad859c89bfa5e8ad9fd1e63ecd116b3565cd8546d7b07a4bd07d9670e2609a26143ec4eb4e638d185781d2679e630a7386458f3ecc15ac3ac7dace9b8678eb0b3b5e5dcbd1671f668868e0116e3a6b38e19136fd8546d57))
(k 3 5 0x7483a4e795e34d5f)))))
(k 0 0 0x0)))))
(br 172
(br 174
(br 191
(br 175
(br 116
(k 6 8 0x33a3043563566cdcd634cabc230a6ac30a30a3ac8d36460b3ad486e99d1da0e72aef09821d6674768c1234454768758b90e731cc177599)
(k 7 13 0x1ba1ce69cc106459930430a608394eb0738c33acc14dd9d0d30d91a67587599686aae19959c364698c8bb22f669dc5199305af0f39ab36469ccc98e1d67fb3a798d986ad8d332bb8665ab59c069a163fdd115410b724cc8c11541664dc665d11e474563234e70d3166356609e60d3224d49c21ce13e34cb30f31a64b831c5a9ce1a679982c2b3a0e11ba7f8578931760c12145c85bc4e23cb31a916e699ce1a72f62a8bd9a71c4f36bcd5))
(br 87
(br 96
(k 7 11 0x336b283a51b0e74dd8511b26e35616f66dd50f31cee1b520124bd354717240f3355c91775cc39d378040b5354f31de3862ae70dcd1541aa7391ae8b3a26e3dc7981e6f48e61d24f98e1bf074bd227cc739dc31af37e2e6bbaaecc88d8798df99926e73b5e1e60aa235af67591)
(br 138
(k 5 8 0x1c90a389f3cc07ad79ced9859c698e93cd1b2de33672599)
(br 110
(k 5 7 0x1e43fcd91b32141993cd672864c8a1967079ace489aa3be6cce9)
(k 7 12 0x5944ddab6cc1e60e25a83c93a6ac4a0d52545cdc918d1e6d983a4711b33846fcd9b6ece96611b67433ad49993a42e60f32446cbaa1d287b3a6641ceb1937183366d7b1a598d59370ccaaecd8ee8688e2d78d59371c9366d7c1e0abb561d1365bd67426ed9b1a2aeccb9a4baee1a63bc3546bc7498e386594d306756f1c4595af3226c9e60469aa6c874b520e90559d560cd53643a47998e50860c5f3324dcb739d3f))))
(br 219
(br 76
(k 6 8 0x9f8595f16144fdcd0c2b3a30610d55d77665731832ee332e8b5e1b233a664665852cc364cc9baa083653f1ba18e3aa3748d30591)
(k 7 12 0x1bd38ac2874b2a079b66434d79aac8bc21776bc3523dcb69aae883fcd5644d90b98d51d2ef846b3acc8332e8b5e19d1aa7990b031cb56a4e74dc50cce88d644c106c82e6ccbbe42b8a1af72431c4686c8c7384950b31654fc6e9566a8332ef8fe3b4e9141173173614b31914fd9d15c30a665c51993a435ee89a920166450d913046d))
(br 230
(br 76
(k 7 11 0xcd96d16f26e1e639c39c8d7443644dd9f3921b21b2cf9c92cc60aee0e770c1b2798e74dc1aa798d49ced7a7ece833ab1aee2ee9b86cca0b5237ee4b5ec681cea186cb3a9fb220d92cc3686ca7e1d2724dd1733a2725151af28635ece8ce87bb5ee899130599)
(k 6 10 0x74b1a3be3a435edf86bca1744c1664c883becc8c6bb24289f8cc9ba0e74fd0d0abb1a665af354664e90f319655c6bc1c92d46cb7ab996617a16a73816e144713cc2cc16ede9367b8e73653f67457))
(br 76
(br 263
(k 6 10 0x7993f079acec28cc9651995dc6cc59dc3615411950c2b4eccae60d986a9c568dc96142aee4b1a654305996bc2cc39d3f2860d53643cc7543495739cc16bd91)
(k 7 11 0x1aa1aa46ba2211675a93321de0e7355cf18e3cd910364ff1c5665431a959c664e91913321ce3cc74b52d79ba1af1e61823cdab7445cccdb923921376ad9b35ed48b19a735ec68b999b0abbcad7b32bb8798ca8ea879b86ceb3628e1aa352b29e60c16a4cc9ced7a7e1a72deca8365ab35e38a7257366515))
(k 5 9 0x6096d31a3be13a3b4e901a64facecd9731d16bcc166430591))))))
(br 141
(br 185
(k 6 10 0x2bc6dc322ea8da2ae5dcaf73ccf0f70d33cc5f83ccaf0c296a32a2c62bd9d2441e63a4af305d533daf0689a73cc8b875b06b780d1245d50d3b0ae196605d922ea99e3acff)
(br 206
(k 7 12 0x7343ccaf05799e4fc3362bd3f5ad8d0cd9961c25789b9af7e41c2578d7bf248844d9b0e11cab1b921b739415e6bd57305995dc694d78d78ff0bd4fc2085acbf0cb3fc836dc2841aa394708921e49d0ab9423921d6448758e5124bd2440b397a9fb366bcc168428c2ce6a9e603c9664e8913842ee66c911827495ec282ce759061d62444fcd78910eb0eb734c120c38660b425e80f2508305673a4f32bd83)
(k 7 10 0x615a53369faee5bc78460c6fce2b0a60ace2ee2ee66d670eb2f6b79961151f6608b78cd8cf5ad8d1951af66c3541d664982c8af619e6bc5adbf6141bf305a330a66cd7aeeab8c1875b221ca13f615ed26459c2ac2d5b361460cc2b226a860d671771c337e1e69fb36c28b596f0eb60d9130565)))
(br 181
(br 96
(k 7 13 0xce9e639c685730b3aae5943ed9d66d8519f6445ccce9771865944fcd095f3ec33adf9de13a21ce718534230acd95f3226a8614af973684c8972d38695a1077b3abb86fd5f0db9aa33a34e695c13226c8739651a3674b998ef38b981e6af8ef6dcdeb3a99833d9d2ce09d167765cf6943bc998af6f5570c71da1667386393f19e798fb70d854dc6947044cda9306ce87b8b313f1657b5c10af3ec4fd9d6456f)
(br 108
(k 7 10 0x2da6142cca18cb9857b49916d32a614d50d28679bf65d770ff6159d0df96713f60d9d0dd27eca89b8cb89bb36f68ce93b19d59dc30d536637aceb4ec2b821a56745dd7b13734ac687482c6af99e6a83fdbf4ecb28cdb3ac2b5227e35230ae083dccf27e19e2cce09432bdbd3543dc4189b8df9aa578288df99b306de8799837053f67591)
(br 72
(k 6 9 0x2ac5d8af3542dc30c9f9151730bd674cf354186ab9730cf674e939433c4fcaf02bccf1ba6aaca1d2386578e55cc374724355e12bc33ce555cc70679e63ec4fd0d1775bcd3)
(br 228
(k 6 9 0x708638b32866e93a18538a508b32864c8454fb2f66143864dd854ec7047daae0b522aca8e1b0ab99aa0c2838b1a6aa7e1aa30a0c732d77384b303ccb35dc15e635771c3614cf2d41426a8d0b1a1ed355853959d)
(br 240
(k 6 10 0x18331a1ba3240ff274dd19242b8a31a32a32ec6b6625426e6793f0c296ab293b2acd509d9ee0cf31cb506858d3b2658e902bcd0aca55ccf191276599aa728920644d55953f0e71915bc645a745461)
(k 7 11 0xd48c6886932ec84e83748a89a4c83cc9515642b8a05dcc732cb31920f733c9f96a19672b3a276594394951e92761a92d5652ac15e57ccf15f3b29f839cb327431acd8e0abe72b3a6a8d28d2b8230a16ab2815ec89aa06a9ce1ecc72743226a9cacea7e0de9cd35591454394688ce99210d6142bf08b3a6a84fcbbb3a0d393a6ab0ae087f9370b99b333a382229cb7ac635bf355a11e5f9))))))
(br 161
(br 193
(k 6 10 0x6442cc64b3a0d53946445589fb3a6cba20634af364cf0ce9b275a1a04c8d5182c88deb3ab286bd9d322133305a15cc1aa60adad38cd81e6c8a7e43c75aca03750f2ec75b6667467cc15cd99)
(k 7 13 0xd566d6719b0ccb6666d9f0305a1366e199965c1de7983fd97375a706bc7b8de9af1d26c9ba3422bccf0f70e7274eb3fc0af3cd1519e13a24469dc91a13966bd99374d507593686b2ab9843da10991d2c685787999e43c27c678c69a172460b4e6a87585a8635af364cf4357b))
(br 171
(br 187
(br 204
(k 7 10 0x142e9982cd84786bc5ba66738d79a56ad85074dd16bc6bc744d79aad9b3a075a2639dbf0fb0c31f65d913063b4a0f20cb204c7274e728422639c9d0fb3241a2b7b36382675a5074b4e1eb7459d6bcb768c0658f2af8bf1df17e0bb2bc2ecbf6be170c717e33e012843ecef8a70fb0e773cbf19e176d796e1d22e4674d543d73)
(k 6 8 0xd08b99d90ed1aae48ce8cd996355d103659d27435e9986a89d30ce50e70e92e439cd5305a76143ec69d851ab0e53541a2cdade1d134d0d6758d))
(br 189
(k 6 10 0x3746bc615ab724645b30dfb2e38ac2991304185304285af0c29827d8768c13a4c70d0b5e3a4182af9f66ab4e0c132e37ec89956f4645af5bc3227586a8ed6150d)
(br 194
(k 7 10 0x1f6d39826387047d9826a83426fdaf21ee19ab0354d370c6747789bb5e79b36b284cdbb079b5ed58e18d319f3cd9b59c0e52840e52859d4dc868305c53a236e85b32af8254ce9aa0ef4dcc10c133a35e3ec74b32434e766c1d319ee88f22ec674174685af304e769d73)
(k 7 10 0x704ce8fb304ca8ceb7e1aa0dfa6e696150f498ece982d783ecc145465c758cd83cda33366e8799a333daf22a38a3556d63469c13e608ce90d6cdbd1c11f68a820174cce9423ecc168469cb783ec66567714664e91c9354dd0ce9ce758858ccb422de6655f10b21a4dcb79992bccf65573))))
(br 183
(k 7 11 0x18373460caf1833ac306e695f0e91832ccaf1653ac071285131a234ac8982d78386e0b360e89b2cdb1a37a3ac06a9426397a0b3354af304754b39b2c1a7e18317c0b336475b8219b4fc1026ca26e88365d131aea8cc87259b65e0128429cd79c11c9634182d19ab664b703653366c65dab6a577)
(br 185
(k 6 7 0x332244344f719915f614d90699221422dcb39b2678678cc98e1671eecb9fe75855866c57d851675dd3731c3bc678af0699b23866acb516731d5f354c1)
(br 187
(k 7 11 0xd48d2b1a68c1a23ac9119b1a26cba213f13a6383f2e998532e9f86f457274d90ec82d354685d10d09420d56ada965cc14dc6a4e09d10c198ed283563acd93fd331ab30aaf86f46ad853646ac6a5973053769c1af6146493a35e15f355c102d694d904dc275d109d7049f57cd7813ed598e3ada530599)
(k 6 10 0x1a919b704d918204882d304d519b36537070ded3566c9fe0d782d355b3665670d53321aaf58b70e09b230438627ee89b27f813a6cb0a6f59959d83)))))))))
(br 138
(br 181
(br 194
(k 7 13 0x2d4e71d218d57cfb1731ee3ed670738c13a4354bb99b1eeb39e20d2aae5cce91c91827d8b98b99f6b398e1bf74cb38156c6855b26578c6b663dc2cc749ce3ecd5047ba6336b38f717f0a111ee99ce78b8634a1d2dc9572e6156067aaed29823a615e7db92c7a360f31eec684ed8d3ca598695b31e10c2157784b5304e90609b3354304c73eda7)
(br 94
(k 6 10 0xec88d9a10b392a56e012643c43c43c601264764612b42ce798d557c0eed19970c723665cfb28659d9b07cb4a372cd85ecd297339c2f6618789cef18f91a517f784e4b36e28724d523619b59cf176595)
(k 7 11 0x1f6618e715ad2819e78bb213b21c599a57158d06099e1f626c6458f2765cc33c778f769c1a6538af1f63ddc3354346ab93b3522ae6a5950f31660a715e6c9f6c8ade7c85ec558c1132d0818f5ee012b42f628601305a507899646c6e850850d976e4ad0fb3a43ec748d09aaaf831f00b722cef08c7bd216d6e446c43c222ced0932cdb1a1733dc196789ce0d51f4b30ef50c2b42c630982354fb644e5)))
(br 171
(br 125
(k 6 8 0x18232415e6486c91eb78568c119217e0c3284b395e6ca360e55bc3946446977c2144c84895a4a84c8ad72439c388c9304c71910bb7241e17057d32207b58d85304d5)
(k 7 13 0x1d2af8cd9de2da31a6456f06ab5630a374c15f4f3027c7499650835ecdaee142b998e30a6a86088f0c16bd7d39c18d5bcf317734e0c1614d505f942789ce1922c612a30425460b5e508e96147646a8739c10616bca1982c88354452c6c69860a1baa705910bd6343041ce60b5e1ce74b0a5ab4619e1d21d23057d06594ab79de1d21961826198e73a2e2de3e41ce5e8f905fde12f4354f91a5df07ca86e48be8799a72fa7c88d859e011a4bd6cd95))
(br 191
(k 7 11 0x18d57de5064af65bcb1b5e31aa18ea8608724c135474b0a5a88d82ccb90c73a48db1a0b986991acc9d2b7a2e0f919917b6cc530d25386654330c1866a8e488bb32408e497a3e4ad0a195b16708d9e246baa5e8b3b0a0e114e6a9f2ec8a187cb662863f86922e28661b8a1f211b30d990d21636147c857cc36655b3a595)
(br 141
(k 7 10 0x7596e1733dc7599e17b4fc35f008e95bcf30569d63ccc30cf1c22de69a2e31a27ec28b785faf6322c182fd7b199322b7b560ab5bcb1b726c86984fca13541e630c9f0cc9853a41864a982579b2c7879ae67d8354d91c51731736ccad9d2059264d566458cde9c92b61b2df99b6141867587259b71434c75bb214e2e6ef9c909f15e2ce7895656cd52f595)
(br 161
(br 190
(k 7 11 0xbb9822ce5dcd563c2ee60ae62eec987887d9820e0bbe19e60b860e6b8260976ea818f806053941aab99ee6adc9033ca15cc2ac609963469db32bd81867785ecc33ed8f064d8f3ed7758c32c67d3b1631d21ca664d563d8d)
(k 7 11 0x1f63cc5dcb397326413a3ec999ca5681b2b19f60fb1e6c79734ccc1177177634b687787586c9e6998778bbb1a182bda2ecc97217b2da15ed79e6067af6798659ded18bd8ea84ccf9724ccae6ca8bd80c163d7b27c9fb361b2c89733ecd50779863cc5dc33d7b68cf1))
(k 6 10 0xbb86abf21a68eade38218f5bcfb68c2f43edc51677642de539f20fb1a463cb99566ab2a18f5bc63cd7ace998c286bccd9e69983326149f2ee6585bcbe996778d345c1923056f1aa13e5ccc73ece9))))))
(br 198
(br 120
(br 103
(br 206
(k 6 9 0x50c5bd1b0b51c31a2b7b461630b33cc74839c68baa665435dd410b518623418525446cbd1c42545ab4ae481427fa3616a658254710d1234d52ac2c646cd11ca11b2d5852456b)
(k 7 10 0x254d104a9e632cbd0ca94e504372ef8bdb666885384356b2d450c1ce63d6b77cad9a2ec90a03456350c9116b2845ac5acb31576bc55c3dd6b59c2824a8bd0bdb2e59cd150c710b59432acadada1675ac39c5ec344558957658f50cab91a6a832a65b720fec7839a654bd234c307f504e9))
(br 117
(k 6 10 0x3cc748e28d591b6744cc619d21416148695a0c356cb505e90a2b4b932c2d4ca874a826c817d2ce56aae50d3319d5042f4274ad30cd3)
(br 89
(br 181
(k 7 11 0x56c3a5850bb9e639cd907f96f6943dc69985644cb1a515f56cc99a10f71a61e66c87f8d32be65b960b539468ace34a3fc5797f2bec2b3a0f34dc196d48d10f719672b4a0d91962262acd52d47245593219d22cd4a82c283cca70cb3fc34caf64c3a415e7299634c674d10ab355a163c3cd3b)
(k 7 12 0xcb64cd085bcff46c5dd43074afe0e96a543087b4a344345d5332ce83457f0ea97a3459d6843cc6755f61446c0bf9a2659fea18e916f3cd935041fe2f65dce750d3307391a3a431e6ab422ce56d1b1d52363a416d354bd167344f364d95))
(k 7 10 0x7991b67439cd499350c748b38a13260e763d43069baa142ccaae99819959d9d3cc664b1aae17f57c254d993319d30d6368c2bece8af9d2a0b0a2ce2fe74832cff32a8d81feb39960cb1cedc9d21851ee394394cb236ce8778e73a47b5ad5b))))
(br 108
(br 116
(br 206
(k 7 11 0x5041c45dc58d8527e3b85bcadc2223628244baaf197a43415478c0e8bb89ad29ca13f5bc8d9089122d68688b86aa015ace50e18b5b4e6a90d141745856e42f47298508dace5bd170e52be2eed2ad6d4814a2a88d3ec2344e8a545d99)
(k 7 12 0x6155f5fc61450d175dc1861867d9ca28211ae1b0ab5845d9307399750431cfb5ecbb8d49e921a0c33ece55ac3cc4fce703adcd4343acbd1c43ac8d5fc0cf394264bd5046185acff1ce8b8d2ef8d7985185306b18729850f365c65d171851850f4fb5dc68c57d7f5ec64c695a92ae32e2fec2b72b5b66046cbd2d595073afe64d170619fe39c695a90619fe39db95ad5b))
(br 206
(br 181
(br 200
(k 6 7 0x1b31426fc7c87f91b1e6ef8868f90d13c64c87ca3a57dcb0ad86a9f2e68b18dfbbe1ca9b8dfc0ade8b787c93a4dc3e5a5715a3)
(br 212
(k 5 9 0x7b81ee3894e2343ddf13541b37a4632ce3d22a9e62c632c79abe26e5bc29cbba3626e5bc5dd1b805a5)
(k 7 12 0x30c6a88d86ac22df8e6aee0e72045bc615bf805a50d988f28627e6ec9ba1a5b9930d2b6e78d670efb6e34af19cd8044fc6dccf0bd13f6cd3713f6ec33c52b1ef8b362ee64c5e86ab0aa081cacd8cdbd21a227ef48c99cae2866cafbe2c28aa1bb0f963d9b2be7087c89fb8a0f71a37a43cc7bb369bb0a38832d630fb46c30a8d85dd1b8447105e8a513a7b863d7758c99695c9)))
(br 191
(k 6 11 0x39c7b912295771f21e673446c345d5332a181a2469ee384385931f2b18708f90d596e356509e6afa82073aeea187f89909923438ba22bec7a2e1ce734b783cca5072dd12dceb0f30f3354f957da3)
(k 7 13 0x3cc8b9630fb0f322e1d61d6a1b7eb3b062361ee39d4306bcf758c664e68cc8d5b4aaf9e61ce2f468839c556654350430630676c2c655bc6306e69062bd1b0ed87f9db7e49913f13f27c30cff73421a3fc992bd430a70c9b2e2b8665cd60cf33ec0cb3fd430d30c99062bcfb46d175dc19b33c7f8d1186d1870a2e1833b6bb8c313f18320dcd0712bcfb0678c3336d1aae0f9306e68c98688579f67c8cc8f9285a33cd6f)))
(br 106
(br 256
(k 6 8 0xbb8af8afb321576cd915ec55d6f07c9e62d457cbd865cf35bd951770b3aee4c95f3ec711773562cec786797750c1f64aaae0b31f2a0afe7085bc3e57f65450d4115f3ec8d)
(k 7 12 0x2ae50c5a88d8bba86a089f8f91f530a4c95f3ec1a912a0650d0ad8aa72bea191435bd0d398f3723366e47b4fc2bccf13b31e59b0a39a1f6e49a93e56b1b3046cb35b4ab0b307ba1a59ca70b313f26e2cd0d644a1ad60b5a7e4c8614952aeaf9f6f68de8f90cf1f21f2ca98613733c7c8b307c9e661810d4ddb94fc59932b584c85ecb36cc166728f92ac1667088d2554102de5ad3f166fa859b0a4c95f3edc5))
(br 226
(br 56
(k 5 8 0x7f1960f75ac2ce6198e2ce06192a13f254bd2bcfb5bcf30b58b599e5dd9b1776bd43)
(br 76
(k 7 9 0x2ccf70cb55c14a1772acd59667d85dcd59667ba361773fc16b6453f1b95dc5b0d31963749d10d23659a8616713a1565983a15e26e528344690d598e4a9662a8d58c2b7615659ada16b3fcb79af0c89a2755930e89a275577694f3)
(k 7 13 0x7c93b2ac4fcabbbe0a1bd25e90d1f21d57c5f90a093a2cc5bda578c830d2b8e45ca0a3a1e6af846dd3068ace6590d0bbace17a3456d69436eb5a6e23a5045048ebd2141344692cdb905287232e73466cabbca23650ce692a6ccad8aa2862749b91acc83ed1b1b350c50c4e9372341a259ada11b6bc7d94369591)))
(k 5 8 0x869ee196ab8c99410b39ba30a5384fcfb6456b3cc167744e494a2d639252b261f69f87b96b56d1b)))))
(br 116
(k 7 11 0xa12f4ab86584ddb355c61033c7f366674af0374c30b57d47f3662d62942d611675572442eeab8abb6656c13252b3acc8504bd2ae0bdb56658619b355c61050b1e0c31844c8858c32d557245a505adb90ceb5eec8c219d0a09965a8a11842959907455c3c24e9b519d7446107fb1e55c91695f9)
(br 106
(br 182
(k 5 9 0xf95043ecbfabe1a5c914316b286738166b5943504cdb1e1f29d95613b5ad5b)
(br 112
(k 7 12 0x2ae44b2227627655855c95185e10998b52e42824a8b20b5ab63d8999123e46116b2fe0cf50c2242bca12ad8f16b4ec4cc15e6856b66cafb3a24b921f26845fdf11417e4172134b513a284558950957c5e11c321a2eea184c8614c7966afafe2be1665aa7609956c274ab32cabc223c86787c99d2bc9d8b589555c91)
(k 7 11 0x63d9d23660c504266ceaae0688ccc22df9976bd435dc784d095f282bd865c1859d6e4d09e11431f22cd410ceb42afad61323ec342488265a17256b2661322445ede1332132e287d91b17b50c21aafafee48af9a10ba0d0b925089ace8a60c30b336699bc219d346689332d6e48d20991222be2cc675a17256b56c55)))
(br 141
(k 6 11 0xcf5dd57032c611a2bbbb218f322df96b16b1162dcc318f5042f42fccb2ae17a22e659571b5e30b5aee505b72b40c3244c797a1a6ab8cb2642ee6585ad670c9a0545c3fdbf0d35ad777e40d345cb5aeedb8e48d16859d)
(br 161
(k 7 10 0x3c84919619125455848895156ec834577674434cc996428bb8d79413fc8687146106122433c49384068b3abb9fe346beb4a3922e41ba0f2599fe664ab5b4ad0dc9c9384b682da1ad8f7244ec916942ac0dd30ddf244186d299121afc816b63da51a41cebbbaae4bb217d6e4435f90e7276e48bbb32e281ce30c65a1a3fd7767499)
(k 7 13 0xb30b31b933a63b4e0bb9a37259d5bc57cf08c8bf28681e4cc9320f217757c5dd916659d048bb26cc344435d92541863f89507d8fe4b8cc9ba4c8434435f91e42947c886a163ac9104cca515599674b706e8f916f7d4435b31fc1913ecb3b4a384951f906189714a326ef9b3185e1332e2808531c2d66397d1fcfb1371335f56769424424495385d906e5774345dcc716b17731cb7b4a3859d2b557)))))))
(br 120
(br 204
(br 171
(k 7 9 0x5099368c42c5f4509ce9989982b5336742b4ed6141e615a73a6633a618569da758654c30d533a688ed33c1af5fd3b09f28459c2bc9d8d2b92d19a203699e394a10eb59c164638bb9a218668ce5674ed04f9d609f3ac7798615f31d0b0c70a12ce4f9e62e62eedf8395772da0c76bd85284614645af5f4e74ccc1)
(br 161
(k 6 9 0x2ee1825dd630739365dd7b1630cf0cf72460af60274e73057b30da317f2ee1a50cf17327659b8aef86a8ad7257b50463c3fc21ed09ce598618e73ac1de618f306f1de2e62e6d097763ce730533)
(br 141
(k 6 10 0x59cd136417734d130af15b15a459a20cf344508bb996cf8898a088f226659d61a21441a2428428a2d28748da0d117dbd3656f0cf0679fe5181a27f99e6cac619e1673cc65b560cf34e59cf35cc0c1344f763d7b)
(k 7 11 0x5cc8583b5a305cdbd30acd90b6546bc7146aadea085bccb4cc1d6305670689862be658eb09f3057727e2ee326306142bbb7a15e60b461963ac60a66b7b3a7981822a96d5bc182d79675ec35ede9a119d2ce60818268b3ad18c29af15b59d950d09852cd4135411a609953a57f))))
(br 210
(br 171
(br 96
(k 7 12 0x50cb3814339ccb0ad30ce51771861967397a33a286c89a210f345cd05f50f50cb38b3c020bd1ca5a9130ee644615c9675bf3b419e5bd8f0c9a86b68ce8bba862de37ebbb5ec881ce3ccb53a41963b431cc339ca1615a31911d22f6b38615c96756b)
(k 7 9 0x1db674755330c9b3a2de50cd7b22d186581a6c7b561de42c284e758d330a168d850bb9850a7186d593a1868d84a8a71861920c92f44a95a769a67582f4f31a61916ccec90a3b216ac2846cb51243cc9108d96ad7b3a0578e56ccc33a4cf))
(br 161
(k 6 10 0x167344d95dc4cd7d58c06896a3ad9d5dc19e39de733e3ad834fc784305a10ad1563b45ac67983088149c90c1684d10bb9322b4346e88c7c02609ca0e533c998778cf68d7d0b319e3b421e7a43cd8f344c16457b)
(br 181
(k 7 10 0x7142f6f698231e17b714f30b791e2decb99617b63cc12cc30a33c1b267a3618538663982b18e49830c16443aebb8bb9821c93aebb99ec7ade063956608614c708f2ac344913cd3f6741229f97b59c052804489ca0b52443057b614e9)
(k 7 12 0x18532a17a674c2a822ee42d331770d126614231e645d5089ba26bd7d68d6f1771da654998bda8213366ca0bfa0bbb3ad18765676542cdfd3444cc4cd7d32a13f33c6992a2ce2b4c88b7b3a68baa34650499b0ac99e60ed5dc1a25a8659d63221d7009821736bcb3b8a3a41667f85e85eb9a7685697d0bd3b461863c8b32668b46ceade1fe05e99e7f9460688f733d9d365630304cf3dc30cb99d631e0d1132e28e9364f35ed1b))))
(br 189
(k 6 8 0x3b4a13527285fc3a4d971c24c658d1afed58bf9b3079ba2d3ae6c28749c94221aad088da823463b443476bb27259b65446cb58b59660ad46d0d17f236d78738cf073aee3ccab1da1ca1721a42b5d5344c150d91)
(br 183
(k 7 14 0x12a1544348d03cd7363dc90568c92140cb7d439a38bf26496a192868e56e463cb58d1886b1e38846b521a35fc3cc8db1e0ad46c74a1a395b980410f66cb9b1e6a407d2b50288532460cc7bd21d25ad0d1cadcbe212a39415e3651b0cb276799a2e8b3a2d66bc868325a30f363d12830d1b43430ce511b1e6eab3ac88236c888d8d57a4950e943415a8d8569e62b610a16af4b3a173675c919d644d534595)
(k 7 13 0x17f2d67386896b3642d66385ab1e1a230ab59b216b1915dccb0b5b0a6c8609431853a5734cd9308db0618f33c8d9773061a321550c8db5e5cd7f3441d2d79734345ccc190d1b916b60cb98721332842fe1d2faba25a8aa7285ad9d16b2b44ccd18509c319d31c99ad67288d8bba861e7674675b55acd164423616a74a1a12e1fe39cb32d61b28d9a2ca81826a99519530c76afe0e19fe44cb546c6456b61563)))))
(br 204
(br 108
(br 116
(k 7 11 0x3ad576945bd3719d1ceb18435b315f236adb2a1e614c7295b0e530439c3fd930294b7204f36753305ecdf93e0ceb26cbaee658ff17f32e69830461aae73a2e0c75ec64d7302fc9917b0bb5dcaf46db3060c1f4114535dc8930a50808a39577224c29322959d0468c211a295cd304fb)
(br 106
(k 7 10 0xf91fe1920f91540aa7cb9a4e9e630a3dc57cf90274f93ccc36543e40e44692a0aae49b311b2feb7839d7707b9f2bf91b58d4116f18f5dc336bb96f64c35e608799f21973cc7f8448c139d7750c2ee7982857739d574cc0ceaee449850e5304990bb0c13ccaba660c12143055757cfb)
(br 206
(br 171
(k 6 8 0x10d37a64c1f27998f326b78d187ca2ebf8af8af9f62be9984ea2ec28d999307d98eb1818e7d90a6482dc3edbf46c3ec738e69e663b4a07998e9991727577)
(k 7 11 0x7fae60af39c1a25b9febb87da7e37226c3fd7f0ab07286a0c368c890b7196de9febbac61f62ee1ee688688e545c1a35dc8539a0955dc6095e7dade0a086bcb75dcd13dc2bc7f8c33ed6346c0e690abb9f612a2945dc850f91771f27d81f4b71f268b46b78c78afb0a0c131e428e08af9af1549d057cb718e428c10b427431c8509d305cd5dc2eed182946889bb7a7c8d1aeec186957764d6f4ccf3))
(br 96
(k 7 13 0x1f613e9997f0bb9c122e5088bace26e7d8689172662ee346b7b8222e4cca111759c4dc2645298e7dc021631425c873873ac61f66498e05fce71e6309423445bcb9a66186614fb4de1555c2846885bcf745c142528b1936186688618b9aeee6813edf97734413e68bc618627e4f86189a235cd20c3cc488a508f13e6193213e0bbace6192a12a4695e7da361d61867d88b827c9f8da58cfb1630d7af65dcb9b6a5b5332ac0e758cd12e543)
(k 7 11 0x2e66ccbf89f81f655af6ef9b350c1733c6475df0bb9a2adade15b14122e36bc615b29456c6d7348eaf68d83e4fb0f32541a2bd864aeed9aae0b7a66c98694dd30aab8a085953f3ed1b1670fb0998da5582cc9f1df74cb392ac98ad83ec254c92945ccb35ec2f65dcfb4fd1b0374ff2f6bb9930b73229fa8613a1fcc281e66489d5dc3ed9329431c4e9373755771499)))))
(br 171
(br 209
(k 7 10 0x5dc778bd9f6e28e904c8d295ae28d52547683a41244ab8abb86f5c51aa3a57b6cc3e43a43b4a121c5cd370af9f62ee778638a19721724de010fb354e758cc1034ec29ce3e5732de0d7abedfafe0e70923a42bed98b6275d10e70af2be61ac61ce3b44499107395a30431ced32da55dd9d)
(br 153
(k 7 10 0xe71ba4c96e1325683ecc73041823b58507498e3557704c8f92b42166389bbc260b221ce0d539cbb0ef0c103cafa569ce61b4e2383acc32161a63ac850b1b0a18e69d7d24c33a1916bda75f42fc14a2a9c123d7739c5d06e85dcc3674ad1d2172608609aa44850ce706091e2bd0b19315f6142fc6448f5dc3b460bfa2e8182ce91e05faee7394289842d771dccb)
(br 223
(k 7 10 0xe73661f233c33ca10bb99633c6394ace8639821ba186354950af2bece80a530cc71aa3086a86198e4c9827d8bb8639ba6cc0992942bc895dd9d0d53aa5bcbf85fdaf7a42e489304d1061857d85694ad0c72be0c33ecb3c0260858c31c996dc5dc9b82956331d5f674ed)
(k 7 10 0x1ba1ba4a8ed0429f22e657d8567442ca19730beb5e615633046cc64cbb93210a2ee4cb3a31e1728582e50b1f30485c91260834d9318633a7c9d21ce30c42cc705cd0b6bccf0c713a6e85cd9d11310b5ccc1614374f97a431c5dcc30ad3b42eeb9b6636e18632d5f08695a30a5dccb2bd9d14306197331d0b0e721cc17dd17))))
(br 161
(k 7 11 0xc1ace09d45cc183bcc306eb5e73b1e1ba7fae60619ce7f83ed9d1ce0f76741aae78d2b3a73b5e0d539cce9fe57836ece9cf39c30cff63d770678dd0e768c594c7aee13211b694ad1aa4a838a73aee55bbe37a5dc2e5330b92bc714990f9355c901ce999aa0bd8f0e726659982bd8678a0a1e18f6bc3c6d38a0b1ede863de35dd7b07cb1e31ebd837273b5ebe835e7386bce7674af0c33fd774cd63)
(k 6 8 0x32d7b085ae617342ccb4cc23c529f62ee18e598ce967304d19410c105545ce95fc5dc5dc30ceb78c33c1732eeb29fe63ac60cb63cb98e19133266ed655ed1b))))
(br 108
(br 116
(k 6 10 0xaf0a52745bded0430448ab96a69d771dc5dcb78c718f326ea8b7b52d797a016e4eb820612d5d15dc4d39446c56c5293a2b611b56c8d0af236e0902ca8638b19fe16b284b396306794a5ad7b46d85)
(br 206
(br 183
(k 7 10 0x1ee055b267ba2e1a27a437ebb95e2eee69f60d10d61d64796e1913aa4a8e528434d9368c2ee618c7b36ab8c18dd997326bb8e49c13060f92043fc9d645a31cd1f223a38242b2637e392705e319775d7763d6b1651f21f2e68bb86bc7c93a2ee69b9e09d3e442b7a9987c9930c9baebb87b86888e9333e5bd63d6b023d773445087cce898f1e47d9cd3e42eee884758f0b59368cf3)
(k 6 10 0x344ff5dcb59e60c73041ca3a233c4b9a2bba860e53fc1ca1916bcd15dcc29ee2ee3fc619f68dac616b3e4c9868dd113a1365b8f36143be6bc395915dc2d4469ed6151b0df9935dc099304bbba27b58531d57))
(br 96
(k 7 13 0xa185956b31c1672868b8d10b35acf71d63cc31e4f8bf1672bcfb46c1f68d8c89855ad630d19651a30d13ed9146c3e45987cb821f24ec3826fd773dac79f61ed7047041e67c9937b5975956b5bc326bd85c91b63c5bc64d7b5942f6d794316f34e236c79f6c8831d170af2be7d8b561463ccb83687c97723c22e50b5e50c68c8d864d6b31c30d373ed9107d8b507dba24ca3626e46c8d6160116f32e64c1176bc1b5c128431c8d9373ed9171557)
(k 7 11 0x2de9985959316f32d6b15b1852b6bda361ba12ac2aae1fe5bc11b705932b611b5ec282e0b265590a1975dc282409a91a317a23672ba215b1564086e8bd16f295d1705932641e6b787f83e4f35bc9d0ad8e71f2e098306f4f35bc6f51b5ec8515b04f9412044eb264cb2a1af2e6bd87991b5bc236ef9b355c5ec0f764cf3236b7846d7755c99645c5))))
(br 116
(k 6 9 0x11b05ab263f21b52d4d3aeeb59220c31842de6196a6082ae608ce861982d398e3267f8619e11828db0a34e6a43ec5a99d7444ecb795778405795a618c20479f61b4af8af30cb53057d)
(br 161
(k 7 12 0x992e65b4304305776442e66885dcd10af33d3f0dd1335dd633fc1ee608bd93f07f93f2b430cc17e4830d30f7305b718f1fe64c9f87b9824ca3619607f9f66fcd1aee34636855d773265784880d35dd63675c9157785332b41de266e483bc9130c58cab9a6bb8489ba4c876868d8f8045dcab96378c2e4af3057d)
(br 141
(k 7 11 0xe48284698cb5ddf936e1a233a6dcd08bdbf23c85dccd991715e12140c3224610b709fb3ab29411243fc9f8f21121f6125e116d024aeeceb922da5f419708b3a3c87d8659424223c8daf189f863d9d594a08abbc22c6166bd93f1e5b72b4165764e2ba227432c429651857e4790493b2715c926419edb8678f611719e34aee1d63ed650c796f3ec5bceb30cc1)
(br 171
(br 96
(k 6 9 0x1da678b1858cd1b6a6181d643986b78bb8fb19345d7d23c5f4bb917346284b397221616e39c830af97d42c930e744c1162dcbe91e0af6fc2bdb516f36a5b8b1afa7d96730cc7)
(k 7 10 0x5bc850792641e417a2d5d9244674850791221224b8dd264b70744c36142844c98e19d34ee8937030d9d61463d6f117266bec223c81dac2ba27045ad910beace2fa7dbb20992d4b28bbb2232230a63bf22de19e26661a6f08b3a4881f433ced2246143ed9112457c79063b4e4dc3ecb3afaec83e86cceb185c5784ad))
(k 6 10 0x19d0b32b4d38ceade0c19ce5ec67563060d6533a9f8b299d58db531c31c60dc3165386b1a6e1863e465d6507bb8667d9d5bcc1)))))))))))
(br 174
(br 116
(br 212
(k 6 9 0x2ee7f8a39d68d8bb9b12fe50cbd16b0d3b0abf9ce1d61c31cac2ad69d86a86abb2185354790638f31a6bb8eb7242d63c82d6599aad88385c95dc724d89d65a8c282d46798eb58684cb0c72bd1b2a59d)
(k 7 11 0x274152678693b2ce81e49d19d2a45ccc2bf2708b991b19d0f21a5d965446cb585adb31daf28c287596a708b58c182a4cf5ad9d6f4236c2bf21a72365c85ab2aecb6233a3acfc83f265834cb31e49d16b37a173854614eabe2fc9525c8ce9f90f223654b2ad086782a4cf09d1522d5770d2ce8448b513a0eb2d42e6bb93ac69c21d61d6b981549d5dc5cc374e5adea18df833d7322d1b0ec9d604e9fe51d9d5dd7f655c9))
(br 204
(k 7 10 0x614688c186aaee08d7949105baee7a9b21730911eace9b233a1c90f5674ff28ebb8dd3557f0d507a9b2122548d50d90d324416e6c9ea4c9ba0ab33a4283065787ab166bcd9354cf1b317f3663b2c390a674eb50c1bab28798eb402b982cd730d559459499394075966b990a2643b59d2a51b)
(br 108
(k 7 10 0xceaee0c8b5e59dd91af7243821a5bd1ea1c159c13a7a8912ddd907faee3a2d2b92ce9e6099374678b786788f2ce7f9961c27641c5675c95dc1677059d30a33aec8c599d2eee499e6aad61d921462cca991354316704c89d921433a579aad785b47ab627641fed89af3b24c9ba1fe09d3fd9d07fb62764853ad43)
(k 7 13 0x33a1aa7991b1d919d3cc8d8895dc1aa1aa4e8e506a96a394797244881e4d516523672b420e11b3395b1122c296611b6c446c913741652d4d507e4b316a6a8f201e659b666ab0a30a72b620698cf215d908db0ad88679aa489721fe1665956f06987f9967587399d33d430d899616b6156501970c8927082f64299e2f4ed6751b2a5a9))))
(br 178
(br 108
(k 7 12 0x32d6b0dc96658d1b1930b92dec8a8614337a654ce8b69956c485040b7211b7657705b5ed3ccf9265a51b31d11ea2bebdb3a07ab1e4c83e58f35436e5c8b196f0855edb10ab26433c63ca39566abbe1322ee6a87f9910ff5cd636cc0ff214e89221772f6de9a53d59d50c12a6a8c396367430a5b84294213209533cd574491185316ca84285798b354b946d99)
(k 6 8 0x8da090d0b7a40858cb32e45ec375636a407b932b7a867c826456850dd9132d49720ad5bcf9694132bd85bdb121e0912ac3bcb95eddf0eb17758db3018e7f9663acb946d99))
(br 194
(k 7 12 0x3cc3651b078b1e1996746c9e634a2eeccafeb3a9618d3a41664c8ad6641a6d884a84f97b2ee4e88d23acc9b21ca30e6bc78b1a2ce675991991b13326c9e62f661c61ce50f169430e5c8e51e268433a78b52c69d2bf85a8c39ca0e9365a501665c8e1714e09a13a4366748f97e463c33cf16a58d5ad5f)
(k 7 10 0x37a684f2ac6d88558a5aee3acb90d51b12a4326684b31ba4cb5215a2c6d88d53e4067b62a191b02b48db7aa59632e5b90d09ca064ccb50c8db625483946394b64cbb932d49e218d3221a552db91c93263e43e4afb1a4cb8a163634d50c38b59ba1aa7cb960354f95ad636f41fe35a3e56b58d936c4d9))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x28000500000000000000000000000000000000, 0x55554001a00000000000000000000000000000000) :=
  (br 172
(br 142
(br 161
(br 117
(br 174
(k 7 12 0xff17d322c18c1afe0990c6e18bb0cf1fecb8304ff2a63063068db4a5e84359734a1fed79b21af3fc3157d0619febd8beb0673b561970c139c79afa54d570911831224c83fcc91b2c4886aea30654c5fd1b05989a0bd10a6492a314ff305651af2fe1fea58a98664ba8c165cff3cd73)
(br 188
(k 6 11 0xff012ad59c90e96f57d4543c5a555c1b91716acf11c92e28db4abd85e9211611d2b8b1a05e9e23fda5065d9d3c42f5215cd75)
(br 153
(k 6 10 0xa58a12eeab8bb9960c163ce701826593ecf87385b8609ce4787381ce569826593ec78ef27417a73832ce723c779e21865d41b2b885aaeac186c85b9cebb80c127cd9664335755ccff)
(k 7 11 0x5d4a117a17a55cbd85db5e418478bab2e69831ab8820aeac7a963063067f8ab97563c1fe23c6b0f12ea3fafe738be82f65b4bd2e278b4a12a8a8324bfb1e23233c5e8e760c2b486b2eba83644536618f4345323225469419ed798317552d8f5c58d2d411ebe96102ecc95d4b505e8c93fcc108f18617f2dc5fcc539d210c798611e5b82f4c30bd2dcff334fb))))
(br 119
(br 102
(br 86
(k 7 9 0x5c419e3fae623e68cbcb360cd9b36d5750b08feccaca19e1e45286197719e5dafa0862ca2ca21aee0af6cc3547f8d22eab887f3cc6645c9cd1c9704b98cdaf28fb4a22e0f14847f1335c40abb32479f227f0184627e27e8f86a9e635eb0b8e26645c4fd6b17d9d)
(k 7 11 0x16a2f422c27e498b911e5a99e0a123c4549d30c6745f5750b5b1a5dd612bc15e1e2fa8fe1736a4754224e48fe5c5b55d41f6d78ccae631a348beb922eab8ac22a617554c6657d23c664ff04799e78b3a518a985c8694542d468aee658ae82e4538536cc6346913f5c5b505e8d20a133c9fae2e685ad3f674d5))
(br 120
(k 6 8 0x1a61a632668af20c316b2acd506191e5acd345406913255b26324a501aac1a9e06aaf68fad655a7e02848b30cd50285711565a9960cb171284c303445958cb519d2e22e2338b9ac634cbd28ccf)
(k 7 11 0xc8aba8f83c96b5ccab06a9ab22c35455ac64fccf05cc6183d6cc2c2798d22e6559aa578172748bd33c33c68a425d85f59d19d28c9f8b88e717a6782e408f30d5728cf906a9ce9f823c931ce67a421e639ccc8be9632e667aba07918a8f832cd51a454c47c5eb1a594be92a0bd5945745d96b5ccab454d3)))
(br 115
(br 120
(br 201
(k 6 11 0x4cb0616a4995e0cc36467a2e1831a27fa6619ebc815e4c83f98208f30433344678998dc826c970952bdd553cd52ac45c5e4a79562f2cd9a61661332f4689820ab0fe25cb533ccb)
(br 190
(k 5 6 0x5990d0b525425453c8b99ed789983049d34c4cccb11733d77)
(br 80
(k 5 8 0x15623e242578c68c6a3e25d332ccd505a8ff2cc17b6942d5752f4c132c16abc82eab8b2e25c57a9e45ccf)
(k 7 12 0xbd8bdb1a5d46851717b18231a1a6ceaee9982bc6a8cb33c0ad2f5a530422ecc84cd996743425982ee59a2e67b1a15a29e33c609a629e33ccb0bdaf23424fd6b2cda517dbf00c30de4db2e5e8b533c5d4c10d92d62d53f05ca6626634c6a8998cca3e2bcd9133684b317b3049f8a791733c5f18d2ea17231a5d4b3182d08364b30b533d770b30992d53f0cda9))))
(br 108
(br 204
(k 7 11 0xd12dc1652bad986e885674b32646240cf1f57131a574e91b518a5b4c12e4374ff189033abba3e9996e1665b4ae87c9862c627459a2e0cebaa468a5344c10aeb8a0d7b7ec68d7b4ace8c99331af45dd5264ab13f13f2644fc4fc995ac2ec4f8264b98bdb5e2f85dd1f2dcb34ccd5)
(k 7 13 0xab16e0aeac65bb121635c45c58d058c7d4fd5d3a42cc6882d56d48413ad78c52daae9820996740b76253f5741712cd1718608b966c997716b1562d65da7e4c8dd84fc6b376cd849b225bb1a8682cd332d61af11269c1975c5a10af64cb34cc5ec5c45e99ea78bbad6d2827e4cad61a633d4f6340b89663e8c16bc16347c57834cb32c6678fad082fee696d6245b58d1a76453f574d50991ba2d660868868932c68314c15740b7634dd30cff))
(br 96
(br 174
(k 7 12 0x58cb90bdb126a92a2fa6284e9991fe5f45f5cd0cbb52644cc8a788f19ebe8ff0beb126a92a1a3734d299917b2fed498ad78b68cd82557b6445b589189306645a7354cc83553302fb7e0c5275a916ebd9fed086ad7f05fcc1972d38ff2d53f)
(k 7 11 0x1992e453cb59aa1d52343ec8508f5840d7b3257a662c6b59aace8306665a52e56d1770b36bc3544e86591ec786bcc3023cd32e46596ad18fb5f422e32ea7aae1f69082666ab3a5b60506a8be99332db511729eab82b5b50d5675331844845e8cc93f13364d6d19917a6e9321a364c5b85ba6615a1aace81226a96e266c9ada6a59902b5af68ca7ac26883e57d2c20f95f4ce9612b4b687c8558d32b45ac699661935844857d32db52d575))
(k 7 9 0x10d2c21421e4dd13f26433ccb03745995e9982d4cf574b59aa1f20f92443e4536745f4488bc98d6dc4cdd52ac19e3447c8f2b88bc8f914f1a21a2c6a7e1332acb59661aa67a422d60cd9aa2f812a6ab5ebe99e3361aa3686a8c696e48866d8d2d53f574d3))))
(br 121
(br 105
(br 181
(k 4 8 0x23ca780f923d8f2fecc9612dc63c6e8c69994fcaf)
(br 187
(k 6 8 0x17d32e5aaea55da3067b1abc86886896e25c2fa3c8d127c5f4cc8cc8f25788f8be89563c7c832c7db961d363c6651f66c9723d33)
(k 7 14 0x2f26784f8cf5cc242cb83055d17927d1f5fc2bc65ccf1a709f95e43855d7d1576644396ebf833d5d5cd9b17305e4cf5743745e4cf6359754c29e538af1a32f26785e49f17925c5c4d185caf26786e1ba3e46786795e27c2bc4ccab93e2f267c2e16e0d93544e93e2f267b4e2f2a981f2d297f2f25f5570cf635c31e41727c8dd3443643485f58d2545d4f904aa9e5d4a599e4785d463571354789a34fd8f)))
(br 108
(br 87
(k 6 9 0xabb4a13f53cb5b1a13f5ac67859b1e27dc30b597a204a585acbc97ac689faba7f85ac3466aae24085ac694496a42f6b594f59c674cd2f4f105dc810a527d331730ab2e6408b35ac36660c9f57599)
(k 7 13 0x342ae98d71433cd518d6742ee6bd9d03fc9730c5b88f956d285581668f956c89735ac1712e455966ae82ccd5133674796642e45ecb506aaba5985c8ae9fe5ba7e0b74fc5dd8d09f1cf332bb8f96949d1210b32ca0ff4cd9d6640ff2ad6b2ae52da504e9e5134684cc8bfb52628345a11ab4fd6d574c1))
(br 102
(k 7 10 0x8b2f5790c69752f54f0679161863ecae92e2ba126b5819ec7a962ad4f0bea2a13660a66579aa0ab30c11e35e2eab98fe25cb33fc1f2618b327c11f2ad990b3133304ff18d2eab096e6885683449f1662dc810c69a22d6cc9fe15e08b1fc5b8af5aca79332acdd)
(br 96
(br 104
(k 7 12 0x55d992da032c751a122c7f5ecabb4a0bd3545586ab4a1562e56d4841612f49905a9aa448584991222d43507fad6f68448a51aa268558f59162dcdd02ddcb1f65e86a5cb32c189294224bd684935b425c585d51613e44fc8b2b57505a82f5d11c432c870972ccff0c50c5594b99562e447c22cbd3555d)
(k 7 11 0x8b1864cc2e41165a819b5eda50b55d4bd12aa79e26782f48f8508bd23ecb92e2cc2ae4a808765d735748b33c1bc454baa9e0e1b1e6752104d5d5331c33325ec5cd755ac0e22aec492a27eb68998913155d2bcd50bd2a63544cc5e9560af3545acab4845f410a36b320b73fcbd5d4dd))
(k 7 11 0x22c7d0aea3e7245313f2ac1992acdd090b1e14f63c4f8b315d166166408bd0f5b315d16b634b6890b6a584691732acd52bc2f42d65797716b09b1325aa7e2e6599aa27e1165e4b33441fc5eccd85d58f52c8b07f16a0a7136c797a1e90c4b1edeb1a4a95e16a12a578bd8bdb3645b461ab38666d8d1bd5ec1425e8d15d57933cf1)))))
(br 125
(k 6 7 0xb72ec1862acaf4542bc3fcad0ab0d12bcb733430c5d4ff1aa17a1a215e5e96e068b5e579765598202e58f664af2ba0b95f4ba95d304e9)
(br 127
(br 110
(k 7 10 0x17d30ccc8bd0cb3440c162565060bea21418268b7ace832ecc96b099099304d132c2f42641acc12ce2f65b9a261b4a16b1a265868986c69b20364a718c2ad970a70a72dd6b0a706091a5586c93e689960cb34463412268aea0c115a68b32e382ac448ad3442330ccd)
(br 116
(k 6 8 0xbd19730c2ea18cbd5e4cf01865e99e186fa8fe0bd33d7136417328d5d17529622ccb1330ba95d6842bc4bb5ecb96b30cc1)
(k 7 12 0xab5d4368156d28febd8b505b57b1af6342eab9af22e6b59a2598658d502f5cd6844cc2dabd933684d1304c30b50d9664b686585a982355a508b08b3558d0b30e216633a764630f2428c791e0e6ae6bd8618ab2d4c1063cb9b862f85a94e0b516325c41b1e479468b80af20cd132c29c1472f44a91e5a94631e66c17552d8f684d7986d185a97108f3445c45e946058cab2d4d11712f4cb5e4cf)))
(k 5 7 0xce93ecc84fb4a6c83644b8b32bc304cb99e7883649f0425ace9)))))))
(br 159
(br 181
(br 121
(br 206
(br 90
(k 6 10 0x6346458134423e2c8599b2b88b79834842f4668608af354304d306396f6943c889344911d315e4dc2dc69ade7c8166c69ee1aa8f8d29371c3312bfade0d91ce9b8e69c133e5bcb3b4ac19561b2302da8c6969204c5)
(k 7 11 0x6e8639aa0d51d2639e2181332429b21ba18e6a874860c644932ccd51a6788b486aa422d21a63552169434c6a8615d4c105bb1a31c34a66da7332c29671690f9635913348b10b30618eb386f5810c759d9b18d2ceaf8608cd0528ba304d9644d10d10c71666a8428c8b1a6c8638e18870c7242d2b322de6a98206c9662bc644c760c6956f3c499))
(br 178
(k 7 10 0xf495d132c28634c2966e683dc739661ce638b796ee18574705815fc62447cc11c1265851890c530431a5b9ba18231cd159d9b0d4afe6156905b8c70bd9826eace1560d3484c15b5a50cd0e09b24c859ccd2b41b2ae9696241cee986c8d10e7156e0873ba65985ca3e1933656730591)
(br 192
(k 5 8 0x1badab4ab38688345b30dd2de6d4c169434c68b1ac88d3831ce71ba332699160628e92758d26585)
(br 199
(k 6 10 0x2f47b87897706cae2c8822db5304e72cc1ee2d5770d96445dc3647f7244a8698cd3f21d2c8ae20ba97ada96f304b717717f0c553cc10355710b3305a5644af)
(k 7 12 0x7e16615eb38e96458d1d31ee34a5d50b1cd1751f4322599a2d085984ddc531474b1a738bf98501673546f2bc5bb8616e738665670b39aab69852ada50d919a0304d51bcaf16f2ddc30b91aa2dce702dcb3364304d119a1de6a956c88c89851de31a1b21b255b32322b796e1b20b638624cab354af66d1f)))))
(br 116
(k 7 10 0x5996e0be64c648b72bd0b03659d0a32bec098e1832c66c8598ceac6af9767f8364830bf0d94dc3986d44cb0a0c722c4cb22b19760e398e30a182c8b6a18ec09162b673c7f856c9d1e2c09325985759130a0993658d1c3086b866658d36a858b48d3b225d86943659d69d5b34ce7)
(br 96
(br 115
(k 7 13 0x1422bcb18e620c26e5b864c6b31c93063ab618e49818e35b3a18a6ec3889d47c33a35822c9d47c8311f09bb2629926c18172dab2231447d9d58cab13709b98ac1847d85322b19761562b42e46a81f98e629a618331c6c8c88ad95f15d645e92321e23262dcc760456cff26409e5b831c9917b24c2dc917246c9a20d3066d485f95b26e302c8b2633a1726c8c7284b50ad8ccb0a1e213a63b22c0847cb50910f21a4c76d42ecff22cb3)
(k 5 9 0x498d51a60b3374ff05d829c26c8f674629a61b25995606a95634cbd0dd1a6264b32dcf7))
(br 106
(br 115
(k 7 10 0x8b31c3228f9563225d8c89830bb0f160d9d1cc2dc6d4bf99158c3c46cb261bf58cc995633a0de3b91f11617c5b97649819326c568be868c534c644614c88c299122dbf15b28456cc8b2616d30ad28264d903e9b2508b76451f0f117f5dc2d2465a56458f1371a62ec326638c892678824cf12425a4b50428b51f4d9674b3)
(k 6 12 0x4dc7d36a598d96748f82cd9d34c7f9e20bf23e0bf2f59d2ac28c0a329c224699026c8909a50b7afeb497ace869b1e5b9ee2c6047c8f0f67888f8892d4ab674ef))
(k 0 0 0x0)))))
(br 174
(br 141
(k 6 8 0x18109b1663a43345a9a2594142638d30bd345813cc5b433c66b0a17f6cc59cbf982b28314314c927439ac885dcd3614c1604eb)
(br 186
(k 5 8 0x1de0b7185754c70615d560d9f39c60cb28c2b0230a6951f3cc31c0ccb663058531ce7185604e9)
(br 191
(br 116
(k 6 10 0x18339c28c1476ccc19ce5985b9a61ab3041825096760c03598ed5a6ed99e637816f2bc5b9e66c80b71adab3027998e0e71b2d48b734c7d0d90f31fc4a8354d96cc99)
(br 106
(k 6 9 0x2dc2bc6cd9104d95e0c714b27cd92cdab3cc34e51cc8a3e7781a760daf2cc8f8c6859b06868624c89820c73cc174b3364a10d9b1a0c72cdab2dce7)
(k 7 11 0x304c08bd3441892842dd9b5942ee4f85998e07f7cc182359425bb566c83159b31a06cc6b1666394218a2cc18a358b3304b76ace71970628d60509b24e966d58365890d59ce386b291f304b9059942594605970608d631459b5663b4e0e70c10da5c4d96ac59d8166435ec18d49835940d62ccd96ad6f)))
(k 7 9 0x1a23066c82bed5aee185755837042dcd4b5e3aa5dc0c1645835bd1f0609b370c1426c8609a2b298159c5a4c09150e71aa4883026385bc7f364f319158ddf0c2aee216b1879aced98b786445bdcd1346658511f1ce604951bc3cc73839c9d1741ce34c9d2448b304e9))))
(br 167
(k 7 14 0x1a6738c780e2dc95630642c9311f21a699ceba91b0a30bf8c7aea858b88d3aea739a6748e68322b7aca2fe2f60c7b06788c1b8669c9964d85454614b296f3122ca8dad218f2ca3c593033d1f31ebd969625a518f06c9d2bf8b298f19a0d5644d964cc4b1a0c760c60ca11833a41826d5af060b06e0aca16e26e16e2cbf23058f0af34e15e7896f2d20cfb66c7983033db53c57b6951f5d4f3)
(k 7 12 0x3067059d1c10c16755b073a1a36ae0ada0b73dc778142638af24c699cebf8ba8c70cf2be0a360c694c0b56bb8284d90d96056f67416f3e59d6440c16bdb51af6343364dd7518318166ce7ade5a59d5fc39c47c629822d22f4908f96756d3cc17a364eb0cf17f0f9674af0679425e86758d364f346c1461de39d7523618d01ce2ab3acd88f85b9ced7aeabf8c087391f6945ed8d64431416e638f117a3659d5b4f368cd1))))
(br 163
(br 141
(br 117
(k 6 10 0x2d2604e6992335b33060f2185254cd9b304f92610af4982c09a634a0f21e252aea30a365815e460c2feb2b860c164431434c69ccc96615331dd1305856055d)
(k 7 12 0xb33ca0a71f5a310ace86786c96619ebc9e217f55ce186c85799219e17d7446493e60b02748599a32f21791b2345812fc5e4cb0ce91e09533a614c11b2c09790be89160430ac0982ae9d27f86382f4c7027d8124cd3304fb0c0859b1e8b94f2f22b6181614c10b6b4ae2832c59ad26059d0b6b4a051ad2ceb465a9790c153cd90ae8674a32dc79354f7))
(br 176
(br 192
(k 7 12 0x3225a9ce064dd539cc116ace8314c11e23bc30a7882ccff013ec293a31c6134cc13a5170c797f6bc3e46bcb55f40d31ceea9820c11967396aceb460dd2dc34ce916a0c797f6ccb9bd21a62fed9b7e30a5f5a3304fb04c97a34464c275853c41f2569650b70d132d9d2d579)
(k 7 10 0x306638614c167cfb0fb55cb78688196738ef5e5570b9b3ab7a421d52ca3c4594cd344614b78ab98516f594cd3ed990d99a6182674cc86bcd996ec7ae61e2196294e90c719955df70d398f5cc3a593815170c79a6073b06c28d58d3146c78294f70d539d936bc1cecfafaa78db8c9b0a3bec7863c33ac79a6d998357c426c987592163d735e575))
(br 171
(br 188
(k 6 9 0x1de1a63c4e7067b6619a364ba8d23025d59d3ac0a531ce71812ba0a6ba9d65b817d6f4cd1a6908f10668e733c7c87c83499a3c4eb5d4ad0c09d63c40eb6bd5d364e9)
(br 194
(k 7 12 0x31c27411ebe9821827899619b23cd339c3343346399634cef07492a1e91325f89f30431d9d3ac31c1e2748790f1604d30cd1a677a2e0609a6858334cb1a677832e63a6632ea99d609535435ecd982336cc9a339d5d0c71a60baa6663a2a0b72b46a99a1a521663817e9997339cd5304fb)
(k 7 12 0xcc8dfaee06a9ce3acb70eb1cedfb1e5f43bc75aa60a35ec6758f68c0f93057707d9821a33559d63cbe9a60af1a617e659ce1e214a6056f3ac0e92e5b90d526cef0d52da6742d4608d79a673b460674beb02749a61931d25186699677a2e0d32d42fc5b8d533439c5c9827dae619606097e7d8e61de19a304fb3260c7304778fb68c930609f664c15e19acc9ded194634605b8eb185bd2ca3345a9f61ba1d260a2e1ce5dc39cc11b33ad5d34d7f)))
(br 116
(br 186
(k 6 9 0x1aa075b665a4c715d2b66993a0b49a63ac3726058531db32b68a8678c71a60bd6a4c2a9e1921df1fcad97a18e715855e4f1031d1729f108698639f633a09d31d854cc2f454d8553c610e088a18e54cbd574c1)
(k 7 11 0x6096f1e202b461305c15a436668d8129e0638c2609f6c2831d810c70615a517069a2e6cb3a0b31b33647593a3665781812744896e4a9a61176a4192c1b221ce18331c69b224a839d7d0b70fb39da931431c5c9992fac2982ae83d2de860b32bd8699995a40ff305730ef5ed3329e031c9d365815e445434d5b0f908a1a632c610e753cc15f4196185692661810c2b7e355994cc34cc099945cd967593))
(br 186
(br 106
(k 7 10 0x608b7146b98cb9a61ce2d25a87b868868b32739820da87db32738c232e1d533acc9ce4cb0a0689826e8ce81fe59b262dcc139d734cc47c1bad987b982c786ed1f19324c6bcbea6611e2fa8f9a673a9e0c2a3e778615331a61d526624cab16d2cd8339d5d)
(k 7 11 0x2f6099304ff1b915326cef0ab1720c20e73049961465ccc9535b533042cf1031db564c0ab64db51f4509ced791f53c10d6ad970c16042a63f8699567786993339d5d17b242294678868d139c0c72844349948421aad96a324669d60e72cc214cf19367c326738c99a13457b0c916a29c48486985264eb3c579))
(k 6 9 0xf711230569674688bd8738314d363d6953c614b797b063982335990850c7b3a5e816a5998273ad27d822a8f9de19175430433255b06498be9b30a10c15f5832cc366e18cc96e156091314c15f4d339d5d))))))
(br 165
(br 121
(br 174
(br 191
(k 7 11 0x6a59b1a707395ecda2a1376a43a8beb3e2fac49995dc2fa665770cb18629d9b090ae618ae191969d850f71156ad8d0ccae61865f46ac5f4e770d9b1c33020ab1fc7b8315c127d7369d970ba8f769c1a26c827da71855f4e76ac34ec29995cd83)
(br 196
(k 5 8 0xbb82facb965304594cf53c684c18739a117d65d570d48a12f565073aee60dab61434e508354a16ad6d)
(k 7 12 0x2fa03a5b306398a60b82bea9ecb8d085f4cf65d730c6942b686a86a84f87d9ce36465cd78fb354c128419e254d51371ab32ebe8950e722c39c9f304c5027c9d304e9614302c296d0ff1af2ae35e17c2d4b369ccf5cd1b09b97d65cd4855d9707d5cdfd1c11973ed6d0508e93043925089d0c72442e6509826a86049d0a12446a4c12f46accd61575)))
(br 167
(br 199
(k 7 12 0x7b8748b4b826783c46697a1b55d4b50a30d327c23650834c8f2364f9861e24dcad064d151f24795e1fbf21754cc374579ee0f75f41a2d79c15d4cf77c1a52ea678af6bc39c579f615e704392b0b0a34e64da52d2628c18bab2e749822c2704a7)
(br 178
(k 5 8 0x33cb918e6089bb6634acd87d9af1d366c30acb86099ed3b262ea35e6158d1c169583)
(k 7 12 0x2dac98c6afe0c29b513a60b0618d31561197306bf87b99b30634e6cc34a60932c288a869cc15d4b4b82c98ba85a4bab82c99a70b4b265fd9b1331756355f17506cb0afc8585151e2e2b06ea9ce17b060932c2b26326d399b0d2a2a3c434aba982c183047b99713e33d93336326d399618d5fc182bdb266cb721af6345f59307049d5d59703a660b825b59769c0beba28a8cbb4a2da6bd8d2845a4c68da8c2ba60fecbb4a628c685f4c165ce966d57)))
(br 125
(br 244
(k 6 9 0x6e9a60dd2bc14ec79a68a85a4d51730851612bcf934cb50c2abe048b0a6ab1e1373746bc31d9334431cd34840d563d975a4193674c2b5618ecb83fd8f595813042bccd)
(br 230
(k 6 10 0x374d31812d4374126d49a218e698c288d9422367c85aafac09820c299f0be982bf98e738dd016663c9f614c13540af5cc7911e31e5fd9734d150bd18e2bccd)
(k 7 12 0x63a2a1aa31eba9824cb0a19f57d6d02c25e92e374d305e93e0e757c39d7f31c11e698dd2bd1500f223d155c4d51a215e12611e579f26996a0b331c1722449f35434c17ad49a29087f814e619aa06b6ecc711431cb317f31e9baea0c71aacb8355970d51c4610d52d56930408f34caf335db)))
(k 7 12 0x34271d8f066b1eba863aee13e5d59706758f18f5c4332ce98957c6257b0ceb1e31eb88c48ccb3aaf97b11408f35474b261a536466b3a22ac4852f4827c57aee1aa1a774cc50c73a55f18f0d919abb866abece81f2d28f122abb97b625cd0cc97d0664d96959d0d2b4e5f4ccb12bb8cc9895ec6bc1ce3746a94260aea4cb0a18519d60cbbabe3823140d3484d2aee64d9d67d6d))))
(br 116
(br 125
(k 7 12 0x1a62fe22cc502edb3614d5069869b1e4f91706395757cc184f8af63cc3055d612ec166458618b32bcc739d150236b994f6942f469aea0ff5cc4557d0b8b02ce97581431e618639ce185695817a4450ccafa075372284c30c739d851af18517d095bd19921446da5605cd0664c317664823c9f34c0ea2845f49530c10acc98512a4f830cc1933604bd31c6118540220131ca10c55f46ac5fd1f11b5cda9574c1)
(br 117
(k 5 8 0x24cad34c30655dbd189694ba9820c73fd3305f4c1614bf8bf9856042fe4f8cf5cd5d)
(br 127
(k 7 11 0xc287b56c3025e99e0b1ab68d9b215b1815fdbd15b185625a52ea60823c930890be23ca3023cbd33c23cc118130a624d930c56c24c3655b304cb06bd9d2c21af7546bd936158131d1706097530c304ba9769983125d4c161418325cc70255bf30cc15fd5d)
(br 115
(br 174
(k 6 8 0x1972e617d3058517716953c34c754d5b662fa60b0ac485cdc10c16a4122305a7332c2aea0c1966638d917134c1832cc6f06a4c7254c33057f)
(br 167
(k 6 9 0x1e22666081715d48b15e788d90b4afa2fa625a52ea609860c134a1141824993a5c8358c519723c5a49517f5c4af05d4c11143049d2b4d3)
(k 7 11 0xc70ad9152b452823c8b15e5e9e21426c82f4a114a063b0a5089b95a30831cabb7a30a26eabb4ae68ba8ad15e2298206392660823c639e236417d2c2c791e609860b99b2f48579320d92e6e686c932c4863aea19f31d612cc126e38c797365cd345c0f919630c8f61412a1825eb3a0d4b4a664d90bdb7a664f12d2c2b12196c982ec63a2a0c7184c15d533)))
(k 5 8 0x19ec7833cc11961e2244af614b98356c9b0a5858104fb4e196ba84f8af64d97)))))
(br 141
(k 7 10 0x1c314f33c33c7d95d2ec13e59824c5cc4999617733c5cc57b5e1896158f2cd170cf53cf73646742be5382f58133cb306099d30c30ad786f4d382848f2d5170a316331e61b46ce99e7f863c26c23c63cb9b5e5999e8b94f3dcf1)
(br 106
(br 123
(k 6 10 0x608cf03048f34c39ccb4cc7d8608b50b9996bdaba32660c32d8f19ea7819eadaea21ac68fb0d316a33d4f58429e21aae8fb39d7f)
(br 115
(br 191
(k 6 9 0x608ce98d346c99a20609a662a9e0b31ac614931831a95a42ad8543434e598532e23040d9284996151f5740e6608398b331cfb)
(k 7 13 0xcb2e616a2ec7d9261335b4575970678c13154f34c31c0cb98e2ed1f4545c46996a18f3ec30aaf8c9b1ece8688491428f982998ce8b890d2d4688fb68c1561827da66182498d353c5b469c50b0a059982b68284c1614fb21aaeaea0c9b065b43c58d346688ba864cab24c67c5d58f32669a9e2ae31c2c68a96a1225d4c13ed61))
(k 5 9 0x19e19e344cb17501a2bab4667850982ce98617530cdd08f8bd1fe0a16145e9690d15d4c3304fb)))
(br 101
(br 176
(k 6 9 0x688f71ba1e230456cb50c096a16623cc145c1ba868ef8d085aab664dc7675a30909323048fa9e7388686350d2d4eb)
(k 7 11 0x19e30c1825b45093e99857c5090d27c67aba7585c97d05cc99982be9d3284182638609e2ce869a1a1a645434cb505a5d92b49d08b0be92663982629ce0434af19e8b95654c7f8344cf1ee53cf10c717a36a4349d0c70c7344b50b496a4546794f3c461455d6d1336743fce9899b3a50818699abe598bd8dd08e7ac4cca117b0c289f072d3a66d4a3e609ce19a6745084ca1a19e4344348f2d418eafa661826bc54ca11664355d3ad75))
(br 96
(br 176
(k 7 11 0x16a4799e7f8f702ec29cc745c2ae57c730c195e2f4c730c163604c73fcfb374186d185f469b4647831ebaa9e8f853cab18134cc50b50ba96a31d172cc2f42ccc511e31c2d46ac6288f0b331d154842cac99856042ae6886196316663aea7d9ce33a2ea5a8c988f18e326b2863d650ff3359903fd8f595810639a168d753eceb)
(k 7 11 0x30cfb0509862f457cc7019ac2a662a6e091e1e254ca127c2d431c65c8f574cf3ac2ec0c75f426626a6e619d317f17f3c49bb3a09331c5d8d33146b15d0a14cc26e508f90cf5f45f59d30c2e4ce8132beb3615d5f493314d323c2e430cc73ece7))
(k 5 8 0x639867d830d971f608f1424fa667581a23e5812d25a9150d33c4e7)))))))
(br 155
(br 116
(br 108
(k 7 15 0x5ac6f4628b1b5e9997a0c12c699ae2c081ce598814cc6f56b664236368c717a0bb18a2359d1661ceb185c43e8c564c9d0c99ce3267f95e998ab84e8da0e72bcbd057b262ae61ae2bc8798609bf2be15ec79ce2c62c65e9feb5833c4e8c13cd4f6941fe8699907f8eb4357905fce758c7342bcdd2b6b5846d715e4c30e71e6a7b1a0f35ac39c4b85acbf9ce3ccb35dc6782dc9d3ac2eee099108502ddaf1bc9d734704c53055d)
(br 96
(br 174
(k 6 10 0x1ce55c1724288d07598e4eb9a1fe0beaaecb8d5afe6382aecbb126782fe639ce5cda90cf0cf5ccc0b224a86657d1972fec0865d7d05b88b39c9d704c5)
(k 7 14 0x99899b320ab95a6396b0abae2a7b4a12a18e1e8568abb8ede818e61b7ab58de817ae6b7a6e817ab79e610a7598e9985bc25d773260951143087aea802dc5f12495155cd095185bd0dd09f31c853ec27c2b4c70b78ee6e82f4dd0b713e639f60b79f663ad6d28de8ceb4a12a6f436869d9d694fb5f58104f94f31c15acc81f6ce9612b4bd18575))
(k 7 10 0x1770ab8ccae618ac099275817539ccf31c759223aa14acc83ccc72d618e0f4c305e96331d336f41425285788b5e417a458af53c15e5e98e19d2f42f4710f492ac49aac685e85eaf253c14f1a4ad97a29e2d6c89775c4d50599ce1ceb18af31da50e714a1c51f4cf0993ac32433c33cd5b3a356ad97abc863ad610d33d4f5d4f1)))
(br 106
(br 174
(k 7 11 0x19e3bc1822cc631a2798197614c730417565dc1197614cf063b0a77aae0af8ff0a327cb31852ce314cf30433cf70cf3bd7305993a1676146298218233cf73641855d4cf0bf8bf8f26382bd6b18930abf9b259815605a799421336acb99661ab2cdaf04992213e5c9f6c2830a488bfb5ec492a066c9316665d855fcc5304e7)
(br 186
(br 181
(k 6 8 0x2cdc50c29663ecc10dd55c19acb98563c182e08908998738f3485c12cc3dd0d5cc1baef8a70ef1331e6cd870521695770e09321841845aae20f75bc7f97a0f33fd213059d)
(k 7 12 0x59839d772d41ee5e95716339cc10e703e8d3966739761ba7b81eeceab65a8798f73346741665c45eb3a0c20b369c99614e70e717a7b85e8d1374c14cc55c33c3ecc163c64c0c1942558fb30533060b06182c99e673a9e0ef0ef5cc2ece756c1e6668f10fa19a3cc789863442b4868e085eb920a16bc77cd5b8e105d9674b533c3dcdd0a105fcd137418469c7b932c29f60fb135108e38a71842f43265e921134991210a11ce0142d2d59d305a3))
(br 198
(k 6 10 0x99966738739760c79bab59ee0cf33a6acbd2ae1f632e5ad9d3bc0cf24457b3a19ec79ee6684b823c6745c4b5285a329e6789981ceb191b6756b2ccf10798b896a67867a9e1121e639cb35acd9)
(k 7 13 0xc70b35ac5ad630b8ad6b798505bcc13cc16f33c3ccc12d43ccc368c3040ef1fe45b7a3dd932de58d6b0b585d9ce3bd570e721a3dd6361414239cf316f68d7d4845ac0f72f4f35bc3047784ccbb39d57019337a3059d2f4f35bc5ad630d194f33c185284f31ce60aae788b5819ed194f0b35acf35bc0c16756b58c19e7985d8cf39d57365a5))))
(br 141
(br 117
(k 6 10 0x24d5f2dc2845f9861861e60a7132c69812dc2cc538bf30d793642be5b85bd8f30cc902eaf7ade798ba98d28c5d4c795b2de618294538c33346c83658d2ea5aaf22be5bcbb973574cf)
(k 7 13 0xae96a334574c124c0916d57509f33412aae9825e816abc94f0a129e09528455c935e4f333cf10990bf2cc31abc94f33c18529c31e7c9852dc638bc99ed299905e5ef1793440ce9f2d18ceb265bad6d2ade17f059b3ab7ad65e581061430ac09792cc997147340d4abb6ac481f2528c30a52e25aaf216f29d6b6758d3ccd9))
(br 121
(br 108
(br 96
(k 7 12 0x4f8ceaae16b6756f16516b0dd2ce315336759917109f3e42be4d9672f41f25389b18a285a30f91932ce2ccbd5ac625650cea6637a6756b6158116f16a2de2d4a10d131416e7f95f0558c76756f5ac2de62a9ed28274625e51342fe5081bccbafe5985997ac28bf85fcb77345fc5982dd5727d853155d)
(k 7 12 0xc28615792bad9b8a15f4cd9d0f693218a264315330c510a1664cad6ce8c498505296e3159d059b1215f2165bcb716f2cd9d5ac6255d19d990bc816675ababf96b7145bc9982f58131a5bd790b7966b5b3a059b6667430aae8aec4e3685e49b14e2d659b4a5e8678ae9665cb127b82f2614ae9df15d2ad7f0bcb1a0c3285856cc1f48506156b2ba59932e28cc84d31a1a109a59aba15d6cd856249d))
(br 102
(k 7 10 0x18d5fc2d61a2bcaea2fe30abaabab981ab24d6133ac68ae8d15d5650a10d130a3acc7052abe14f5ac528304fb214dd1a25b85d4b515d3de18e52825c439423159722ccf55c116bc94f19d09a29430cae96619e4d9d63bc2eeba8c1344bd)
(br 110
(k 6 10 0x619d6061b4a2fe39aae1a32d6d2ade2ae1a567cabbd20a130da318508537acea6616628c5bcc2a6616eabad6c082cc6d0598da266f697a1ce2ccd15d4c1)
(br 104
(k 6 11 0x4faea529ce19e49a422ea19e22c932d46ac24d99059b566658d0d1b5e0cf1fd795d4f10cf08b112041abe638ab1fc628b339c2dc1912555d59c598ae98a4985b85d56b2ba598c08b5b4a575672f4c1)
(br 103
(k 7 12 0x2ea3094260862439c50afa07bb36b78bbb56ceb020eb1e2458f7634704d785eb3aba96a0f72f41eec09752d42425c4a117a0f7634ba97278af20bab5e2aebc9e2a7816a244eb2ea3dcbd055c951752ae6394231412ad78b9883314e73055d)
(k 7 12 0x17229e0a7b4ac98f229e4595a13a3acbd0beabe5fc09f5742be358af8fec092a2fa08b1845aaea569f615d2d6bf8c0975035b5e5dc4fb5660d5f055d85574baa9e5085ac2fabe5998208f3acae8b585ac7dafe3f95f0fb15f4cc9f1851732dcb5827d7d1661661ccb72ca0b35f5975fd5d304c5))))))
(br 96
(br 181
(br 115
(k 7 12 0x1a20a52e4c31561ba594ba80a79866393ac28dd704a10af97f31c156998c097530c1144c9426eb3a1612d44482be2ed9d2ea999213742ca675632ba1261ba595d30dd675813642fcaf8c0afe639660932d4255212ae34a484ab9ba306326358bf8fe639f60d166433ab19574841f2d2857da51857843e6251ac31e675a568c594c29c50b52fe71d9d6f58106050088abb82dc4593a2e585574c5)
(k 6 11 0xab0d3956599ee6c86c80a169491266365812ea6182f4a7039aae5781bc5595e5d89082f4a355cb70c28b755cba86956517a7a58131cfb0599fe0bf2ccab3dcdd))
(br 171
(br 115
(k 7 11 0x568ba9ba998639931d61f2254e08ce95a344c323c17e998999c15741af6158129e5750b17615e2bad09650ae99e16433cc720c59429e67b2e18e9991e6194208f4cc326118c991e498b990605fb029984ccc7574eb09f2ba5d98a0933146e864c9307305ab4664c9331466cdd2bc5d86898613307f30d9b0998c0ba61865ab5e6155f31cfb)
(k 6 8 0x2be5b8538c715e619f611e31e31c574cf97ea98ba8d1b0a19d4cd730c724c23cc357c284302d285eaea5a8d189b0c292a47865d5331d5d33ceb))
(k 6 10 0xfb0614fb6ace72de0fb674b7b3201867396aceb462ca04887a2d4c51a273868c6d10a6e9f6c08758689ce1d639c5ab3a53c3447586e85fdd92e268863d9353ce73ed75)))
(br 91
(k 7 10 0x16b2ec0ad2bc428fe0c357c428af96b2bd9d334fb0429ba0c3374c705d8c329430cdd364e71752ba0ba926bc8c363c5fc3369997e738d583346cb3a17568d854cc634365992ea6185d59d2de2bad58baaf2b9abe7585ad6f1760c32ca08d30c2aeb7946579f63fccd05983c9ba2d4c739c2ca0c72cdab1a35d4fb2f20d1abe499790ba9266199a03e4936ad810bd5d4b53ad61)
(k 5 7 0x778274ba9d65a815e619f60f930c679de16a5e4cc9d666839d850c93acf1)))))))
(br 167
(br 186
(k 7 13 0x34cf31ce8a8dd6940c139d851baaf87387983059339cbd0dd345af01e62fd936bce70609e6c18346c29ceaf98e31e5a4d7aa61a52be0d36ccb718e798d29de0f915b354d30d102f4ab6bcaf9aa608352285830ab1d560c43b26d78615936946155f31ce769c35e799575bc2bad787cb6a0dd1963551f6a465c65c7b9aa3bc2d26a831cad304e77057d)
(br 171
(k 7 12 0x1a616d63c2f263dbd64c169625a5078af2c68e19af1a6beb6618e27431c5b98205bad23e46e8be6bcd3065d8d5bc37469afa57b36798da96f2fa1a61a64f9e28583057119b17969cc70c10c15b42d2c6812ecd98ac2ae26a8b896d2f27886a8cb98e09d31dbd0f934c2e28a86fd9b0e0b72cbad237e1e631d97574c15f4e7)
(k 7 11 0xaf2ac2dc1aad2b726c8c68f118d306b69690beaf65a5b917d0f766c1a56bdb52fac1969754e706ab7a1ce7b85f5693058f063cf31ce8a9690579e60cb3c4e76941ce78b1a748d287d8bd96971ce716915d3051f060ad23c58f0d2b0a1e2d396f3a589)))
(br 186
(k 7 11 0xef1ee6a8d39d233e1933bc30ceb6bccb18f19a5a41de2ae1326591e295ef1a71aa1de3ad570eb32cbb6bc30423e699e611f3cc34e638d33bc63cf735431c44877b4e74b36c2863d691a90d547c55cc7b3acdada0eb08ab1e3accb0d31a2798e96bc34c688e966d79)
(br 181
(k 6 11 0xc7b0ab486c85fac634c70c558d33cc1ee3cd1f0f92d237acc96d30a1a76155d364c103759f2ee5f8d302cd1f3dc7995665b220e930c1864e8ad9a6778698c13dc18579cc30ef34c5bcc73cd9b)
(br 171
(k 7 11 0xbe93e14e27cc30d7ade639e60be93e4b819f27cc15f4bf3ac0eb0d33cc3c4e9635af0ad1a619d32c569d6beaf20eb22c35431ab4b3acc823e4b8be98631cf305d97e759820c10c69962d59d5a4d35b40d30d329d1f05f461b3e63dc319f31e6993e7984f8304a518633e4f97e7586a85686a93a58ccd09d09f3c46684f9d63e4d33bd85)
(k 7 13 0x39e6accc832d996746ad8d1770a13ac908de85f59718f18f32c5ec3630823ecb8c8ade608f71ec2f4955a4644cd9ab1ee0b532c3344c8f92f4d36347accd8364c318e22dab06590e1bd70ccdb7642cc11ee2de69b020ad24211f31e4f982658c79af171644d966409d2f423cd931c23c304eb8e1b1e4f83349d3bccb64cf3))))))))))
(br 138
(br 157
(br 121
(br 174
(br 106
(k 6 8 0xafadec495e0af70c5b5a70b9b3e2f6c48cf99934eb58a6e4857859b4e31215f664d3ad6298598c486eb22614af0f5b309f15e0af95ec299155c6456b059b0a1664e827c53abe12257851891264dd624c1)
(k 7 11 0x2be4f9824fcd915f34c1d64eb322ae2ce1cebc99767c6251f0d5b12af857cd32e4192c48c4ace47afa2d61ba365890d93ea3f85b86e8624af365df0d91bafa92a3223a469818a4f9b234cb93056f01a6a19895f59705e49765daf0758d30d36a46258565cb9b3e2e6336625795bd53))
(br 188
(k 6 10 0x55d531e2594c28a996f33454c17a17a3fbbe4656f6f43c4bd87cadeb6834cad0e71573642ded29a65e8a999ac68738668e91a6b78698cd6357d)
(br 181
(k 6 8 0x1892cacc82545e8f76246346656d39cf10c69f25fd6f06cc8f34c18f23cd30c69a6af94e05bd1963cd3059d8d2d45bd9157caf0579ee11e2bd9739cd5)
(br 202
(k 7 10 0x3646991eb78699aa16d48415e6a9f21575f58518d1e230abe87897d0f5b30af1d2196738fe09f16f2bcd5464b504589d27c17ab795e2de0e72f5bd16f6642deccbea3f8578d33562f6cb82ae324af354691991fdc90698b495e6aa326184799b03746977c8cade0b98d327d9f1895bc7658f54c63caf8bf95f7641024f8ab96f2bd971690ad6348f354a7)
(k 7 10 0x2fe33616d3646991eb7818264cc49662bcd91930bd6245f45bd8d76c2ca5e81ccbd625cd34cb9069869a323049f057cd323ca71ce1995b42f58d18af485bc4993e182538e7734d50d51bd153060b0a6aada0cb3c4a98d9857a326ab1a30230263424b663057d2d42f6e69bd0bf9822bcb497b5b465cd5afa33231e57c8b0d52bd8d30da3)))))
(br 115
(br 171
(k 5 8 0xc30619ba4e858ccb030579394182bc97a619e23542ec8799f2da05db5e64cbf5e553)
(k 7 12 0x2fa598c28a630aad9a30b70b69b2304b33ec3745e46aaba1961768f9a30c13757d06650f1a35a57d5fc3745e43e8304cb68c6eafac99d21ca2da574c105cce697a17ac696d32cf115f32e6446657f15f3220e92ed7f191176c1860d5d5cc7305fc8f15e629a60c2b4a644574bda3e2fe478c299131aafb4e1691f61565ab0ada83226c9695743ed8d664b33556b))
(br 117
(br 116
(k 5 7 0x37413ad18dd5f427c7d47f06993e2de68c6e96e4a8625991895f427d536cd5d)
(k 7 10 0xbcb1a2e6ae86255d6642d268cbcb1a2e6aeaa62a63462dce6b122f612a374629cd634995f4788254b70dd2b418aa9817ea995a2de5bb56458be86e96e2b45bc6257d6f46cdcf27417e6582fd532b41865c96e72aae09d2842748f09d2d42b6b7b2a31a072932c6aa61bd5b41caadb1ab797d5e43226e88f0b9a1e17367c9f17ea985f8d909d1b2cc8d32e42556f57511))
(br 123
(k 7 12 0x34c1ba6585ec972e60d506aae643aba6e8e12ec5cc609a68f8698b98d365c0b9aba304d52ed9f27c17332c574bb6bcaf0f10d33041ca558d332c58c47cbb0c51672bcb72d26447d857ae60cf9361e24858d1855a43c59123cd33556b)
(br 125
(k 6 10 0x1992de1ca15e364b90af1babea8603048916f594c32e46c8dd55c182698574be91eb78c496f02b8c2abec4b4e5f4b93a41023944394e0dd5fc7493e11f0b323ca7060afe4f9860c11cabf8e92fc1caaf8c52dcd5)
(br 105
(k 7 10 0xcd6145f4e52863a4179444a19ca3a595058cb9b662de2de729568881d24aae6a1aba047b4e6a8708559cacc97915d3a56b02bcab5e4b38e117917f2faf78a98f176429c4f8be8f10f257b2e1c25da862de1c25bc78b123e56b05792616f574be92a09f574c13a517)
(k 7 12 0xdd5f458c56d7d2de32e654be96350cb595615d2d6c4865c5ba86619720af2645386158d5741972ad435acd50beaf22f231a3f8c289f2ad5d38413e2de3f86ab66ae8ae8728c15e57d3a403055730ce55e4197394af5acf1)))))))
(br 159
(br 174
(br 183
(k 7 10 0x57c17f704d5167624f36bc1893cc0dd2bcf3305a911b0c95fdc10f36ac31279a22cd82d6559aa2d61e6d087995e6080c495e6a9e6c18c48558b73556b47c2d67d8b582ccd5be6355893ccd90af8306b299b6ec305892bcf344591)
(br 204
(br 198
(k 6 9 0x254d90a11326e8c52ac26412a70839d7f2226e942314c716d11a1566e8614ab2641c26c98a6a86c87492a3143dc3f8d9234b9)
(k 7 12 0x264e71f63225587986a9f65c83ec10f0a9822ced9b0a2daaf8bfb5e2fe1bf5acbfb9a306afb22638888c28ab2e26a8d996d06aad6c88364f359cc77e45c43cc9f171182598b58af1c2558312599e65c8594f328c13e624888c2aca7986456b0d5b52bf9ce63b863220ab26c27cb905cb56799b21673cd8116719b3d66fcef44417f2ce0119116d6246456b6fc3cda939d9f))
(br 211
(br 92
(k 5 8 0x13e6a9b23a4354f716b28e33cef0d905b9b218e4386a9663e86c8c91665e85dcd3274f3)
(k 7 11 0x9b28c594b534cf30bfb1a2fee085fce70e757d6d073abe336558af8799461662be5a8d926c24c518679e648982c28b19df0bf1223646d073afedb85956b68435673abec89aa13e28c2acb30c192623e26c629a619160c38ec8ad6322bf966738146c18bf9a6cd83689d342c89de1b21ab6ec711812742ca6c9660e722c2ea509561b235471011650b066ace727439cb3244594738cdaee5ac873ccc7))
(k 7 11 0x2fe625910638509672bd7f6ac0cdb0ab3b121913057f2d6b29e616d6246456b183060caf3cca103e9912ccb75fce71650604a13947499e0c7394fb0cf0b3b026380b525caf5fc2fe59caf6441672bd9117ad5830a50b3636630591594d50b502e5d5604c70cf634d33cd1b))))
(br 125
(br 182
(k 7 10 0x5ac3546982ccd51a6c89e60f3354354dd0bb2843946e95ec782f6a19f5199644ab0bb9e6644326b59470dd3cda5305650d30a397731c579e60354f32ccab2e233260b220c71ab2bcf357cd9059849b26b0857ca38af9476acc73cc64c798364365992842fe50b8664cb3354e7)
(br 198
(k 7 11 0x50c1dea18778c73556b1610579b26986986c9aa49abe1ba166638558df88b2ec64c930c716a16b58cc9936599aa7383567398e11f2ac639aa0c527c6a9a60c735409b336559aa09b585713642365bc951611612bd7134cbd0af3742ca778354d931c31e595612ea2b4af334f3)
(br 110
(k 6 8 0x2be4f8609ce13e39cf6902b08d986049f1ceba8146b093e6098e1850639ce29b9217631db3039d85244c135432673866464cc76156b06396628cd517750c39c5accb9611935bcaf3ccab)
(k 7 11 0x594d50b29aab585d4d51d2a386a859d1f09f604b29a6798314ba9aa7383662deb89a6364f30d90d90c2c29a106130aba9aa0c71617244a8c13cc2ac2fea39de182799aa3123124a86a8ab6543cc0c15845f6fd8536428e6385fd630d930a5fcb3354e7734bd06aad6175355470ad1aa18eba9e60614bf9751a4d551c5585ecd50bd34c165584d931c5785dc57a3e18eb29de79b9a06ca36a38b28d92ac5d4bb8c28ad594f3774cd))))
(br 181
(br 115
(br 116
(k 5 7 0x4598e1e25ab0a03057b22c2cc99614dd0990e61b256c56d992e26a8264b30871912ccad31d8d)
(br 98
(k 7 11 0x1850b09e617b614d50c29aade97a2c212122c4cb0a6e88885b9111cc34c5a9560ad584c71b52c22c24c869a9e6ab1a05b8fab08ccc521715843e4c11aa348664f31aa50adad282da798b685ee386381f2c6b8e18f34de50d37dd611dd5f0614f32f430a79b7a18e0d353cd56359b)
(k 7 12 0xbd6f4c68b2ada639e630a6440b68fa2d4d56943059160c332585632ec2f426c4599e2dcf347c3541aab68799161e25ab4a31a5b5910644d5374b2818e509aab6830561121354354608b695f1c76444931c8b0c118e18d57c634182b8adad29aa5abca1213866a85a8f10dd31c3555b0c70b50b56f42ecd33556d090834c996343056d71c8fac2d28ad8e389916ac28c7adaaf83556d17b11f31c8b0ad8c1614635712d59174cb3)))
(br 121
(br 205
(k 7 10 0xd92ad1f0678af355430b7956354dd0c50d2b0a8f8da8f150cbd734088b6aca9651f434e9085b8c71658157b22c5c4c296f2ca5ab7a0b8b6a5e863cdaa9e59c18e399c539ac299122c50c332d9b0a4c85c4d5171334614bd2d58d)
(k 7 11 0x47c47cc7b123e45943665798f2ca6a8b2906e182ee5798f16d594d50665652dc5bcaf374ab0a195e1f2c09112ca69863cf91890c795e7c86eaca1991bab28f920dc305b8af3743bc59caf354ab18d19950c604342c99b35956734d911810cf31e6a860d676255f))
(k 6 9 0x16534c2f4cd85e9a65b86286456504797a2ed1f3541326e8b2ada609562de31c5d83a46158d18168cc766c31a889a60c8ac66a8c08614d544447d9b3140bd5858d1655b4cd83558d645432acef)))
(br 167
(br 115
(k 7 10 0xb70a116e399111af049ac262b2631a64cbf9a7062956c786f4b68af3142ea628a12da679e21160c15d4136c1b2655831ec9b06579aa021da764ccf0285bd2f42b58d2dac198e7985b8634f316e5d58f1752dac98cd8e95fcd3)
(k 7 10 0x17a519aa3060e546cb08519d2c78a19ee28618e286444ab60cef33c4446358f0cf0bd34c5bcdd6945b5910ca863cd3635af06cb1ac89f21a631a1c4649b217a23e24c9f14b33c2ea3e8478c508b50db52bd8f3545fc0b76bd6f60c64c302d7ac21428db1e34a6bca58779561822fed99a6d3aca0bfb2a5bc5bd657345ece68b516f2e2ca9656f469c5ecc0b8a50c6446cd8564d8d66cf3))
(br 202
(br 83
(k 4 6 0x28c699aa77a8e11b33d5f)
(br 198
(k 6 9 0x3656106cac21b26ab9a0e72cc7781d6d4bd0738c79a52be79ac246c1e62b87995e57cd53e446c18ad782b462b5efc8d958571)
(k 7 14 0x3c878878862c287782bcd53cc1e2bf9ceb886a9f20b8afe59daf0bf136cd8db88d95e1710a166cd53c58500e26a8d31b24d86c9661aa508fa0a13546c8b09ce2686a8354911192651f0d507122c39dbf2cc50b0ae697a16117134c3265bcaf0ab734d53cc2ca799de66861490bc208d943804ad11b2866a9616956d)))
(k 6 9 0x2ee35e1aa2bd1f056cd547ccd73439c26cbd07998a6696308db66465776f423e64d8537a1ced2ada2be1de67833cf90b79f2fa847c5b8c75edb306997a4a9e615e1cc1421acf331c56cd539d8d))))))
(br 161
(br 190
(br 93
(br 169
(k 6 10 0x2555d095634132ca834d8d5e467cc187bb2eaebc61ab3bc758c182e6cf9ee13e33ceb65d5d0d50e9624708668ca2542844a9bac6b9a11f3dc758de869b1a5a4ae9de628c78eb0c36548b8cf98357575)
(br 187
(k 6 11 0x888cb0fb2dc678304ef0659ded987d96e33c630cf14b45c7b0c10ab91e27c3a4af3ec1ca4784f93a7585d59f1cd22e2c6d1834c7d0993957923c5d4b9023ed1b6a6fcbcb3e2d49d3bcc302bcdd3ec28c33cc13bcab)
(br 193
(k 6 10 0x182669de0579bab28d78bfaca7b8b29d65b82bce51ba0a591e608909c9133304e50338af0a6d98ab384ef03bc4f88f1a5b30e52548c9d66185e8778779564188d9991b43dcaf19516545c5955d5d4cf)
(k 7 12 0xc16ad790d368c3047083a5793940b79c23c2ad9516368daf3bc07291e778af0af02de704a86d3a46e92e11e1a6778374892ca57b5e7d81caab8728cd52c8f0bd0954449d3ac1d65a858c559de2bcba9866782bcc31653dc2acd308113a0c13ecab37430cd99c20cf36655868de719e61833cc33561f2625b355c2c24988898609d30cc1156bd818269b4e29619e51b1eb186cd8d17568d7f3bd17))))
(br 203
(br 117
(k 7 10 0x19619634c9f02f5b32326594e15d0dd2642e6cf98d2aee693ea98658659df0fe1a64a93ea38c185c84a91e06e9668888c867d731fccb2749f0f69b963c2e5771ab54c5d43749946443c172c7bf631e479536cca730c2224785caea1d26285d4bd3c4cf)
(br 123
(k 5 7 0xd319611f2cc304d354c1825782bd5d29e6e82e519182699e60d55cc5786a8c12f42f2788d532ccf)
(br 125
(k 4 5 0xdd0579ca14e6a98608f2bcd3)
(br 121
(k 7 11 0x66da306097abc81821825e8cb33c8b13309d2d4788679824b84844859b65432c5dd1f0b5196c7a660c12f54f055a151f41563eb9a3155d2bcd5013ee1b66254af182748598ab1331660ab1fc9998631e5fca794e608489c9232136608748b312a4e82ba4f89a5595e6e8579110bd254634b28c6b921726e45ea425a5190a794e2e65dc4cd8f29e2ba5dd9f27c266d794f0b51994cd8f2bcab02f55d2d427d33304d3)
(k 6 8 0x2a6196445c90f1304132728f12ac3947081565788f395170618ab45cd302ad8383c355cd15d5d45e4f133d0f)))))
(br 82
(k 7 11 0x27cbd1867583e8952da17a156579f63ace50eb1927082da1c2e69061de578c558411e618508bd3ac72aea08f15e779826683c4b529e17a22ebb82f579624570758a75e466d4f17745c690c108f28c708eb1d24f85c83c4a31e62e82f4ef3043c43e9d26199e0eb2f45b4e5033d213ad19061b1e3847985b4e53bcab09d11e33c748e5304cb)
(br 71
(br 225
(k 5 6 0x14b0e145c3dd470f7067b1e75aa608c9aaf686adb359c13a2bd4b0254bd34d8d63cf3)
(br 236
(k 7 11 0xd55d4ae8608608f133c634558c1354bd0b50e51f26682ae6086d3bc354f1091394bd6d43541ca5099a0ef55c19f30ce51f2c793a11133455c8893ada819aab9f2e68ca06aafe55d5d0f70d53c4bd0c117a47c3ad573e4c50e509a0cf3acb18b29a63946d0889d60a9baa8f9a64e83c4d32f495)
(br 247
(k 7 12 0xd30d51a67d86a867c3eb6a31467ccb6ac5a56523e7b810639660d4b33ca30519b32f433c7f0bd304cb0932a6304d30a5b1e58c11667b062f2bb956778538254d327c4cc595832dc2d4444cd2ba679d61b563ccf8c4ad25740eaaf2c7b560d36ad9f2ba2223dd6912463c67d690d5575ed17f16560c4cd8f5d4f3)
(k 7 12 0x29e51c67d5364cb38d983bd0f1f68b8594d351d7f0679de1ee51d7f1330fb55c4cd1167c1de75c69b468faee0cf1ab12e5d5d70cf0cf32c68c146cfaf261a962f25584cdc9133304d33bc1ab5e54b090b6aba9e63f611179ccf35617930c69a66758182618d51a6778eb1b90c367ce53ed8f))))
(br 225
(br 49
(k 6 9 0x395473ec32ca99473dc27c2f5473ac2ce7b825474b1e3dc63ceb7342a618253af253c8b9e2678788eb33214e1962d46696e4e8bc8b2a9e7b8658cf30437419e4f9d21955fc13ebfb3663cd52bcf3)
(k 7 10 0xdd625172bccf1f617a2cc8b9530b314616a45ccb33cf70b2a8e0b533d533ac2dc4f8bf98f17f31e1aaf39af6acaf0cf3c219e26652cae95ed59821952d45954f3dcf302acaf1e2678304305531568b9a62a62ca8b9ee28e0cf635533ac16a2744cccd3ac182a99ba2221824f8f915d594d314f2660cd95e50965574d53cc79))
(br 236
(br 60
(k 6 9 0x6988105b9ba1ba36b8216a3e21a4b299a0c509af886a8d22849d3e45d4142558da3824e8dc9116d44a832cc3374e503149d1ba6a59f08c9baca8728dd6355d)
(k 7 10 0x99922ca9793342e67c8e52741925a87257b3e45ec24478b1a5e8274f9195cd0c11121aa4086d07c9aa1f270832c9b3949d01ca6097a4482326a97a4086a0813341ca4d93a32b6a1c21d66485e8af058d792f4f133c9503348912a2756905599a2ba394c30eb1ee5e9220cb53c9990f304dd))
(k 7 12 0x6a8789561e25188b99615630419e72a1e6982f6cd9935942a6908bd9ca659ee0c133c264888c134c304cb17b33e1aa1825086a95ec786aa3e19e88845ce532cab3bc2ea4f94710f2dc2d4444cd33ceb0dd19501964f8c795e6ab5299979484374374810b519b4ccd18dae085ec36ac7aeaa788f8a14ccf90b29a61ba0fa315a919f734d5574f3)))))))
(br 198
(br 203
(br 169
(k 4 5 0x4a9a66a4d78458e49a61a61962d4cf3dd9b)
(br 120
(k 6 13 0x1d62ac1ca8798645c1aa798729865686786c8624bab1e67830c8bb6a0d516b33c4d0d531430c8b872295cd1a44abbe19e30c296d49e6d9834cf32acbd)
(k 7 9 0x312312678b59a61895ace143c364fb0d31b27988789f08d17a17afe834d792b4991111d26283a48d19a0b5bd2468cd6d41332acbbb66c8b325c81ca69869986b58ae822d990e56d56b33c27cfb0b299e7b8bd86cbfa31ee187bb4e1336d45ada7484352d3aba16b6cc15e629892ad993ccd5)))
(br 93
(k 7 14 0x1b27d830ce51c2778645172d60e12648d0619ca568cd03ad1119a2da034ad7a44c85ad6d1112355d664b90bd9a50708b9156bca96618b1863cd29af7243bcab5ec63d6745c3ec0cf3bd8f45c6ac485891175940ab3958f07d9b290986d7859b22c183643dd21061b1e1c72cec7aca72b4a2cac8ad6b080b723cc31d20ab2bc17abb93e6c9f63dd1b0ab1d22ee5acf705b91e2ee4f9f66a817ac7af20ddb3e68d6d10f386d4ad21d60b563cef6bd53)
(br 225
(k 7 10 0xa739414e729a63ec15e15e72853b1e7d85fd6523e7b96e1f61967b8b59a68b82ac8b9a613e7588f869b367baa61655ac254748b395e2ba3a5a10af14e1962d56b22e78a1e0a994e05e92e8d8d32d58f3ac16a32dab0b5594f733c57433462b3217f5ac27c2da5ad333558f2bc5fc34a17a8cb1e4782ca4a94e18f2ca4a99eb59a60d514e9099911916b6ccbd3dcf3)
(br 181
(br 205
(k 7 10 0x8f9e63bc3bddf2ce64437a6ecab0616d421d910f711131499b4e5c863cc89ca077bbe59cc8956cc8e491969cd50b69910ab5e46cb7208b33d1f05199e0cf77cef0cf15e79b1e78863ca31a60d333cf30a31a67788f9653dd53)
(k 7 11 0xad1aad385b4ab0af1c231e729860d22da6d4ab32c54c54d8f33e6782da728e12acd343c04a9a6a9888b32d48889e9055a22ccb6ab483ddbf2ca16534dfd073cd363d211112ca1de43c7db1e728354d18c79a6df9770bd1aaf4831230b1e3c443c7d9aa72b6a0fb2e472cd316d5dc5b56569da51650889aa2cab09a73943555d034d9f2ac67db366591))
(br 236
(br 82
(k 5 9 0xe9754f133c9524209530c659ca1ca0c51a43c49533cbd0ab0e546ccd)
(k 7 13 0x2ce1f633d8f07d956c182bd8f3cc2ea0e55ec48472aead783957b6958f0d1b1e0cf46433c950fb2adaf0e56458358466c758394c33ed1b066d7922e678c3043c53d9b33c79bbe2acbd3c45e4b4833c77b0618f1565eaead78ba9cd0cb17abcb36a98708dd0d50d5375210cd9b53346e9ca17f17f6bda72a6ae8f20e1254186628d5484728a98e51533555d06aa4236a7299a1ca21e348268c52ac3cd1905fcf334c952f48f))
(k 6 12 0x22e1e279831e45db533c665f51fc1ca56b921e64a8172334c315333c65a2e878578cd0c3364fb0bc9c969c33cf107baf2a9b3619e3ec79832ce53bcab))))))
(br 182
(br 96
(k 7 12 0x1de3640ef6a4b5ae61de64da5584a982d67799a1566e89985ec2358f2aca9b9a1b24ca4207b8ba6a85d96b3744566416a17b5acf33546943b85e43499e3551f1531aa509de106314469b27c85d4bc99e05db1e2bcc30668dd63cb73ec19ebd9ee0bb95e6183c57b2ac15e6199a1535e4ad3bce518315304f9e6e196b66c66573070da115e6a91b6455d)
(br 85
(k 7 12 0x3c45756b17616b16533c2f2b598f0c79aa266575996f46fc67b26659ca05ad8f394cb3c50f0d51860af2ecdd17b18f15e5d9b27d815e6a8c79a64786c8d30d32dc664ae95eb585794a798578aead60c7a423c85a916678c998f17723c5756b0c798a5d9a61962e6908888df996cf85acd509732d7b394ef)
(br 228
(k 7 12 0x5ed9917722e3cd4b078aea1ca1865dd9958460c1f6bd9b22ea21e3ed7b63cd56946243c51f08db126cad2195133664f695a18631ea9aea0b5b3261ac219335669df1193365890cf0cf1e6e18aead61ee5d9aab9808daf6d2b1e153665730a9ae6655ed2b43948d8b9aa61ca78aea072ae6f8846d692e66cb120df9775eca5b322ee5d4e55847f00c32bcbdb1ed2ac21e2c48c4aba16b32a6a9f231e21eba9890c30b333cd539469)
(k 7 11 0x51ceb1b21892bacc8f719b2f2baaa61f2665610d946c31e678c7b32788728b9861b36ba870c87b4a061b6a72ae652d610e50cf3bc63cb99d65c85cceb46c33c1866c8b599ecc819687986729e20f133c35445c5ecdc9652e6679ca7b81532b4e532c52c394a52d66185a5532c25d9de2c25d4364f90af574f31a5df))))
(br 174
(br 169
(k 5 9 0x3826e823ecbb526286bd73336ba83add903dcbab3eb9b8232eccb0632e6a589067ae666d79)
(br 204
(k 6 9 0x1e666c65573173055ad221eb9b2ec183f8c15fc16565d751751aa356ef86c982bfb520d3ae61e628c6c9826a8b9956e68774deb66266336cf982182bf8156618e91aad98c160d91)
(k 7 11 0x7d86cd911915fc27460af616b0de578dd1a9735893cc182e68b9b062e6ca837a3dd8373589073460acabd8b2afe0c5655736a40d96843646d73439ad0982c8866d790b2b525e4c1b422f23524a8bd8e0932f2b122e6754f28306febaa2fef2b6e077ae61b24a982d0b225cb4e1f6176394709ee2fe19e23d833ad1b)))
(br 202
(br 110
(k 6 10 0x7996707d8f20a73dd21048b9a122da87bb4e5e821eb9b9a6cc55b326a8b98c4ac60e57641656bd832ed755840c1bc66dc5cddd6d5691931ca07bae6459990ab2f5cd05dae6e082f5d910f2ed615d553)
(br 102
(k 7 10 0xe09a90559368d8baaa62c660c6657558415a5d51b0bcaeaa98322508ca2ea644ad03bd734cc1e6b995eda9aade81aa34ae61333557b02b56554c1e5615d41de6a8b1ac29085845d42bddf156464d51f454c5d561090942364d5134bd1112ea1fc5d4ab665cd)
(k 7 11 0xc21e63c9aa382cc88d83c8bb17b3dcd53e470430c30df90d36dc5e57546ca985eda315734626dc13226a9ca1732d67841e640a421566cb6a3c21736d4d946c5ccbc97554c364a9854d75354364a983bccf0af3cc2bc2bcc319e1c9aaef82a646d753ac6c8fe464364ab734bd)))
(br 186
(br 110
(k 5 7 0x2427047342ec6d4e6b2e55b321d918f6d54f1bd1af336e6b46a9818f2f5cd76410f665172ed61)
(br 102
(k 6 10 0x117346585990810479992a67285e9de3083957716b54c7d6d43927285e85e982784611790c28d8729a90c25e5536f43bc3dc77a3e55cb29c10529820916a44d0fa5e8508758fe2ac284c1665cd)
(k 7 11 0xf70eb54c5e4f1484354bc9f203499655de1312704624e08c21830c363d1b2a6bc9ca14a29e19e1a99714a2e6b5b6a0d26cc394ab38216b3c42d678bbed48fa2a6bc865c9918f3240c363cf133c2d67990f0619e275853cb59e20af3cc39354690619e219e4ccd49d61213cc3c4eb0908af3cc7b9aa34b661970ef5acf11a65585ac6993a29414278826c991426a89a2b4c1734bd)))
(k 7 10 0x17b70470589332312bc8365890d31b24a8bc95a2c235460dab1a12fe5e557060860ad66aaf60779f66aac6e697a352644665611990ab1993f2418b095ec88bcb7a5685e42b5a517955c46d7b3e41a13544d2f5cd3342ec8b9912a634a2d6ccac2011a6097a6ab4ae681cd304bd3326a9536f4dd)))))))
(br 163
(br 174
(br 191
(br 190
(k 7 10 0x3cc3048f2266a83cd970eb44ccb0f355c37415e5c4d53cc34c6a9de8f8c899b5941e6dd9210f32cc18a4c832d130c13cdbb0c1484171182d59d25998e1e61960c5464f32641e6489820c1166f3859b767493a0cdb8215e2cc69724315710599ba314c1354e7)
(k 7 12 0xb499f0e766c5b5950af39ac88df8cb98166c44434cf35940d33a5bf11166c5d5652e42caca9851ab3c65948f0f365cd569c5a4508cdb520c13a5bf03cd115dc3027491127c2cc19b70dab2dc5c48fb521bb16674b7e7398e33e70c5b57108898e364c1355991851cd644614355911a711366c5f75406049f57cb318a75b7e3361a3605851bf6643cc3a46ab9a2bd912841d66591f191336b2b528d868cf791e0af645c30cd93e0ea698f344d6f))
(br 186
(k 6 9 0xb2b2e57c3d65f5fd0e7314e69a96bc65caf8304c50e73ed9b5b42f68f8665776bc2266a8e757c266d78fb1992a6d98745811810e74cccfb3254cc166d85)
(k 7 10 0x66c57d99614306cc96f644604b68afb0a1e660c1e647adec8b4e2f617b7645ed816141aa7985ddab191594eb6ec64461479191605a746c54c8d8beb7a6843841cee29328c82642bcd55f43851b7241e6d38bbaa61f654c65cf3226be9820d395f33660b0ab682745c91b2de8884f99b1ce748438c90e7274c10325973cc2be5bcf344cd564557)))
(br 182
(br 125
(k 7 12 0x60c31ebdb861ca364a50d52ca1826cb76182073af6609e61822d2332e191e132cb87299939c5cc2ddc31a311f70c8f16965c332bd96939e01072a32132609717b4d55fc1921ce6395a073b0a39519031c5ab926f48b236b89aa0e570c738b98f4863b4641863d852e299c2a0c739c668dd804c155c1ca52839472460b4e23ecc9aacb8394d50558c13559939d750ccafe60c67c5cc30a5a8e6b22d1b4aab8c78365a5394365995bc332614e75d561)
(br 98
(k 6 10 0x34ab08665df1752acb88b56543e4bd9690a118f1421ce5b9022a613273b0a2d27caeaa78304e707985937ac2863dbd5c557039d5361477c63c73956305995d533054ccb3bd17)
(br 143
(k 5 8 0x11b37abd9695fc35477aae31e354b28669de0ef55cb56542f6ba83e57539d4f)
(k 7 11 0x999851336651134e1a55c4c28c88c89ca0798e76f5536153322eab8c295f0a719b6659501ce658fe18f39cab0e7305994cd751170eb6ec1ba60aae17b724ccafe0d5694395e112215656d9918288839da50a76548b80cb63d9939d335d455c4cded0ef1ce888b499522e1de18273a66ba91ee08bf9610ba9651750b51746e9aa798a99d65385d4cb9a68b8332156305c139d754ccb3))))
(br 190
(br 125
(k 7 10 0x605910729aa30439cf30305ab3cd911ab1ca0c769464982b9aae0739e6bd8725c50e7305830c71d21ce6a84c982b9aea19731ccf88f8e76643a439cd55a418a5eade2e6ab86ac8f32e0c739ad59e6182b98b88c160d755fc31c2e668d8f69447c73b3e06696e31dab2e6ab85e97119f63d750304d31ba5e8e560561)
(br 139
(k 6 7 0x2ca394609752c21563a419ae89651612aea99967788d832d533825988d98a0f90cb54d7105858124cc13a4d3)
(br 153
(k 6 9 0x53dc135e0ef614182508c50c10c131573322e0832ce7099073a326a8de982c2873b22d7aae0cbb0263dc10f30c995631e609ced78156d79960cb39cd55cd75)
(br 167
(k 7 12 0x2a60c164cba9ce1756d4b0b020d534c73818a6aad2bf8c087291e30262a361935a42f6e6942153372c79810c9997714ef8c139cc55d5c10d51820b4a32698c17ccde8c0a360d2be67388d9f2b081f2e6832ce7314eb1935a439d9f5d5af17b2c22f6ba82f4638d35d4e747c1a63055317547c182bab1e2d207d5c57539c66ce89a71c15d436ead81a6368c1315c164c7541a6c89f239561604e9)
(k 7 10 0xc530432c63ce715e3046d46fcd7b0a4e9d22b68d86a8e0ae275432cb9ade0d33a46aad2bf81f27483ccf902d39a73b5ec0ac20e732c5fca99e617a7b499062ae26056103024e9ceb89d217a1975ed8515b734d50b996154ccd8cc9cd3543bd1f1c52ea1de23c55d13355c129d95)))))
(br 110
(br 202
(k 7 12 0xba8c0913157332738ba999594c705588d6043ed651751853327d9ceb085d5af1755a42ea53ae6a981bf2743ec4e862b0b022ae444da87dac22c25581e6739226a97a0c55843557526629d2105849d1131ce638fe2c25595b665cd0cd97b07db36222b2b4e222cc98e2f6242e187db4e664d50b9aeaa985d4bfbbe4656f6f41ceba82ace74cc8b839d1122e1e6539663321ce3f95b3a48f8639c907398e3f8ab3eded)
(k 7 12 0x3027dac21f6f68cc9611992c2df86293354c54c31c6aaf6de87d83a5932ae99bdaf4844455b321813ed6118154c4cc8b8b09f6f6932045922354d395355c34cd39991aabf85b8e9069b028b8c09f6b0b9a0304eeb2632d9939c35ea9839cb37b42a6d98ab7358508996954c3dcd503e9aa0e963d611932d2a99cea7834d5345c166738ab0609ce05eb526385e9a6cb9aa7daea2ea1756bca123e0b334d170e69aa199775613ed65))
(br 102
(br 230
(k 7 9 0x2f655c52c3bd5723c17b354fb7643566657b65c16f584fb59432e3e83557b1615bc4d08daf6c28778f34845ed996542441f632e5dc49725fd0a78f73543f95b3e43bc6954f22e23e3367dbb20fb354d3b2ec287d91766575)
(k 7 11 0x222b797b1af336bf84cc7911166ca9ae6da86ab225940cb9aad7a9e0e565c7d1716a5750fb1331bf2ca5cb4e66419eab97554c2663ed571175d48f055cfb6d4d39e911b655d908f9a7332bd97565d8511b1612a65dcec91e222cb81f6479976141067d95ab285ecbf93e2c215e56aca2c2a9b2a0f953c3327dac222e3ec3ec65cef185855d5dd))
(br 94
(br 230
(br 186
(k 7 12 0xa7ac269cf30a9b5e7ac614d39422f6485a932c1f6488f13c26a4d5053ccb3ac18e798cb39c1e2ec9a90c719e39c39355df0648cf1a6798fe850b0a65831cfb2666ab9229e4cc648a991733c738fe0ef3547395f1976bc8bab62663ec1e6458b734c2443ec6939cab)
(k 7 13 0xb086c87386c92a2c234b920e75dd1955c54c66cbba3615331433ed9a2e17f6bda30d286cb1ed99a33ed616045fcd38c0a36bd86f454c7f5cc5cc54c0e722e2498a2fe598699f6dfac2c083549d3563dc3ac6a875b368daf60eb46c584bf8d22ac5fd195bd9518508daf615a3556f5fcab85fd5718f5bc0c7b66d7b2a6958158565))
(k 7 12 0x9998106ab4a568bf847ce70c99ce3e5af53db517305c4e76bd4f1330e734aa7b820e70e76bd4f6a47d1751753ec8baca0364d53141aa5cc6130256b8235e66c66d7f1935cdb56545ec0eb22da74cc595170c0a22148bd975054d7155c888739a72853318145c3028d9f630855c8d9822ae65c739133543cc75a225a85ed9b19315355d7365585))
(br 202
(k 6 10 0x724cc8e91e23222341d2789ce0f16bcb9aa61e226c664af0a144cd50e90b9a665d4d51e218ae23220889aa16f088f20f30f26ab92e081e275af6392abb0a17f704c2b3240855caf0e93c41ce889574cc35e5ccd55d4e5)
(k 7 11 0x8daf606aae2aba662a68b846c5b3ec2aed28c9899aaeb98c99572e6266cdaf6f4855cfb1575cc3ad7b73455c3c8ab9ce6042a6abaee19b64ca98242d1b02d3ae61aa2e475af65a8614c122e0b71aa69ca9b0a99847cd51ce1e631e6a8e76bd4f1212e210a6944cd817047d0f106ab92266c09f20eb4cd21735751751811065d4fb0e545d65))))))))
(br 165
(br 174
(br 141
(k 6 7 0xb98e91733940cb44ce134c30655cc30ab986729f6033cb52ecd51c27b85fd57067aeeb98615572ca169664d0ae66a83c88f34cf3)
(br 211
(br 191
(k 7 10 0x6987593e05098e15f31cd53ec306889d6618888244bb16a304e90609d2478b983048f23e30659a220d3274599d26382cc2ec60cb31a5c918237e5b571354e70cba2213e65d73039cc70c723c3546393e508e49850c17057d6acf3)
(k 7 11 0x39c79b8257d7d17560c3822fa09d7f5c16651119710f664665cd0deb2ed4aeab986adbb0d7aca6acf3119033d973cc53ce73055708f0624f355d970a999621e6a97618e35435413a349a90d48d23a4a131cc111f2ace75d5850c48b89aa05098e73982ab831ce70e73cc53c8791f32c10f28434b9223e5587388f9ba609aaba814247c871732cd994456d))
(br 204
(k 6 9 0x88adac48804c70bbba62ee65a6632e614b9a1eba83ac9f03a5975ccaf8305cd382c19860c13a460c8f060b82166748cb31c314b88c1354e71832e633e635ab3cd7f)
(br 190
(k 7 11 0x38270b9ae48c15e40bbb7abc8d5b0acf83cc29ee09ce60b361e66fc704182deaf2615530e9073982e0b36cbaae14f65d751ab32e15f3ecf31d20ab972748f31111e6e49211571651d232eab9112542aecb99b33ee6982bcb1207593ed18d5867cbb1c165c89aee1d23ec75b066182d2748d5182d18b197319f78c2e663986bb8e08609d230a6ab061d25e59b39c6ac382b9b2e57c67d830e91113060c5305ab70418a2bdab5e59b3cd7f)
(k 7 10 0xc2aae19b19b305850b1b92c6afe182392305cd0fb3521ce87b0a1f6b6b1219739a5b58d0889eb6ccdf8bb860b36c28364a11163958d55c60c55d9b5d475432e798e96a4878356d98c13a46a4ea9e621eabb0a21e6a56d62553)))))
(br 182
(br 188
(k 6 10 0x8d8b297f0e546c57c2666d59354d571652fe0cd5f4a9aae46e013041b2594e51e60c10c1365210d93e437a609caabb122361ce408f90cd9b932c54d573957501ce60b7a23664d8d5c456c54c3c8d92ac3bcc139511)
(br 125
(k 7 11 0x18669cc70619ceb08186639ce33e2cc30a2942ccc369ce707c9b234673abeb098218605d93ecf95f1866ca36166324bb813e6c976af8c1859b320bb614691822be55cbfae2739aa08f67cbf8a78305975fda706e9827a43bd650638dd304d90af3820c7614692e2304e760c2e2d59570cc9716ace757cf3)
(br 139
(k 6 8 0x64c6591b18344446c33265aea15b6651111b199445d32841b288831ce732cb301decc9c132d750f2996b082844c8d966434cef444c5)
(br 209
(k 6 9 0x27caf8ab8b533c30a608d52225d4e70a991b5d43051103058955c18273a2247b822a63dc34a889ce8f82aecd99e17544c5d4b09a67382a6ab8ccaea73a660e70659cee9ac25a8af9c108daea58460c45694908c930cc5)
(k 7 11 0x33622239d933060af354b88cd8abb4ac29e61d6182738b91115f48d864da70d2a22c191ee08698b097560d1f0cb870d7f0beb82c99ced382ae7998215733c5c4e71578a4d5222cd88899b1ab5fd5f1611a54458331418a739ab3122f60cb18a2cce71e6c98305990af96672b1288830a609e233e635530cdafa32647b8247c326b88285710452e2484c18048898aab88f88f9aa39464dc12a62ee57d995d533)))))
(br 198
(br 188
(br 86
(k 7 13 0x44439d571573125c8739e13a455ccf8f31110658e564d5745c19a30d571ab3cd5f03cbf20f919a348e97841ab185f90658c2f0ba20d32f4cf9ab734395c963d611711573941c419672b121e5e10728394b90c589079315c9242a987487b9ca8d83a4c50e915e394c71970f339cd30f33861e6cb8394790bd264e732cf1)
(br 102
(k 5 8 0x3cc0c2b1ea999631e2035c4d9b5679ac20e532c6acf35d41c21e5f90f336511)
(k 7 13 0x3a4a50952d43c4c50e50e53c431464d5322e1ca7f58f58416a308699631ca6c82d4610e536553022ccf1a64a81b931481142c9ae2394f13a439430c628790e53655344415e1bc618b563c0c799e6ca2669830cd93ec33cf746c8d0b18789ee7940ab63d5361431ea98e731561161055b1ea984c9e2ba8d583c4af55cbf863cf715f0cb1eec7b56b08ab8699dec48264ef18f1e250aea7981de39449724394d9444bd)))
(br 167
(br 116
(k 6 10 0x2c246c8d0af3742d419e56bf21542e26791a0e558466d1b69445c79b762d8374e686133c5c4cb05fcf10b8b0a8d8898e75848d1ba1786e833dab2b41963c0af3c48d91a37471)
(k 7 11 0x33c113186d598e7380c797aba9ce8f830c34ce75842e273aea629961f623e679832be0d33147d9ce19e2e273aae2f664cd3873b0634eaf830cfb63d750fb5fcd507da2e1a6af863d131ee67a3631e5942ead4831859471744d2b0a34e46daf2841eeb09750de8baba6738ab8f29ce05b8a0f71ba739f50dd9aacd8e602f4d563de529cc511b0baa6615e1fbbe34e57c73031caf39dc53ecf3))
(br 125
(br 191
(k 5 7 0xdd07cb9a5688d8e71a357c798fe06198e74818edab9a7986c8e546c9506a9863cd19)
(k 7 12 0x46cd193e2ae8b868d5f02ea4f976146e19aa1ca8db1e1a73548db066186c81bac795eec814e57b1ee19e605db3235479877cddb1e29b6615a3f856856b46b89ce1e61d20e75d4f331c0dd39cb89d21ba70c739e6b08b0873873aea64c39c1325eaea64c3d6cc57c79a3215730c798508c993673ae26a867c2c2f49a363cc32be0f363cafbb21ab63dc346d85))
(br 139
(k 6 10 0xc18888cb2cc19939d110ba8f75c4cb31470c30cbd9711ba0babce64db512e569ce74816665a1e0b0996628659d277ab60d346c5dc5dcc51752cccb1c332e0b5584e70578cf18e30c699ce5681667398e54cdd3a585)
(k 7 12 0x738bb9963a41d6cc9a944435679847ce70c78b339c6e9d231e79847da72ee2a6c7996ba839d771c95d463c57975356b8aaec286a4e70ab97539d850cf1530cf30a1d26157f63c23e2fed7a223a4bb18f65cef1570cb222d78e93ac32cf291f06c8f117f1242b57558ce939cc30c18b18f75c4c511b2c67481963a56139d5b08d8bd0ef3e58f2be0957547c9cebf8b08d5aae46c39c6c839c5b0e758cad3a5852d5a3)))))
(br 190
(br 188
(br 210
(k 7 10 0x58413a4c8c2b1232667d610b91421572e46ccaf274e90992c23cbc20f3584888615612223c8889610584c5135d5189614497240d32f4669e690818e4cb0a1932ae584e725467c1e6ab9d230a264af8b0865aae629ce4e818aab9de157614e5334c1)
(br 222
(k 6 10 0x5cb124441e65c8729713c4e9018aab9ce609890af0c53c4284c13a41cae48c14449d02bce71ca60835616b2609564cab9c53041ceab8254c13bd893cc422248c1444bd111061462aae778e5304cd)
(br 228
(k 7 12 0x73b3e64d610b562439511062ac218a888da0c52ae73845d9f03ad531ab39d9363c30412673b56ab99646c09f314e71a67980927398a38472a224e87282cce71c433ef4b120cf39d570c118515318539c710f13146d4e6b12b099602a8c564dc51530c7aa6388c558432c32cef624f3067cd33bc758e5444bd)
(k 7 13 0x2a663cab818e2bc6997a335ab3cc1b42e4e69d91d13a5b53720356dac2ae88da735893c40a99826cd576dc55c32eab961312d987491b56c1ce1cc63ac20f163c6159755c157614e71d24e88799a60b561d21d2ea8ab80e71c5e9304614cb584bd0bd6e4585a90304ea93a065b1e6097ae6b12cf86acab92a2aec28608c5062982668748fadc853c3058f80c314feb66e08304bd012a739825e85a17a0f3304cb335b564de1))))
(br 125
(k 7 11 0x30ce51ba18e7386986199a2ae57c17a4c9ce31cdd58457c18e5e95730d1b0a50c2a365a8bdb320e705cc2f694c331c1692eccb986698fa05d9861827398e6e9d21de2fe5386ac8f1771685c4a316a8f88f8638d26ccb886e975305831975dc39a23ec2860ac25dabe26617f47c18314da70935fc9f2ec58460d7f2cce735430c31ce90c109f2cc182cb88f31cd51ba0d597a18f6cd6523c1825e84795ecb9a615e0c55d43147d1332f4c739cf3)
(br 224
(k 7 11 0x1770af9ce8883bcc115f31e79b0a2ae11f0cb156c79ce88ae607497732d0f030d1165cef0e90e943c64cab9de1a7326888e9236c7ae607391e314c12361a6326738509ba74b0a8b82ea60b1e1113bc1a688abead860afed18445a50b923e3157507291f18aba9221f23943e4af888ab64e832d7522266bc20f90cb39d750cb9861e633d9b0c539d117240c53cd750e70c56fc43d973a569088831445284e70e53341cec2855ce723cbd3054f)
(br 116
(k 7 11 0x1cd30acc8c2ad21613762d239d1f11439d631f418e738eb37430c3c458d691827396a06cd975dccb0cb3bc698735730af1ba18e374b31a6b085a8638d31964e8579bac29ce0c15cc0c139dbf306b0c1203eb4a678182dab26df873b06062ae2788b88dd30573197073926374c107396ab8b0a1ce3bd5b86d1703058539c0e5785a539a089982c7b52df818e4e8d9922f087391f3c460b061ca7347458565d4f)
(k 6 10 0x3e4cf1ce22246cc315f1573bd330cc8c1196738b09de8b83367991755c888c28e4ae237a754b898571464ddf0d4ae26146e98273a9e1a72e632c6a4b9a227385fcd50bf9861862d4e74448db46065aea444e753d1f)))))
(br 178
(k 7 11 0x39c704e51cd06ab9ac29f60c9a36c2a9e1971b764d5722231e64d750e546d79060aae0c29f66ca363063566958f5845e4f08c7917244354584ad30575079829e56b9abab4e1930ef3cc64c2b58f5d57954c3951b6f4bd1992f20a9aae418ab95ec28585a91612b446c6087dac2c2bba33608d9f6b994f11b2c2bcb1e1c15d5971572c2c2b9a6682accb0ab98e508b09663066154f0e69aa34a66431e60985735613ecdd)
(br 186
(br 110
(br 230
(k 6 11 0x1f64895306a8f20f31d23546914248855c5d8285e1355a7050976a98b20e758454dc10790e927413e878cd24450bc218b0a1421421f64c8da18965c284bb1659904cb9215631c4cc7d9aa4884cc27cfb35421cc7304bd)
(k 7 10 0x266ccb8216915b6653329ef6832c74a2e0ab39c6655b4cc2c25ea9e0a16642adb52c2ee8124bd6f47d039cd4b321a939d5b0af98e664a9b0a998c2873ac2a78cc9530e758517060b0a54c22639d8558426689830c6d39c1ce50b0a5859977499))
(br 102
(k 7 10 0x9d30502832ce08a11f67283ed612a6778c2153382728fa0a99ca3c81f6728ef6140fb354c11850d553df96d4610c9839445bde0e51e460976c7aa6bcb7a0d7a663ec699e630a30a63817a61b1eb08196bcb1ea9845d7b664ef07c865b0a3c87c8f3222489993adcd)
(br 94
(br 230
(k 7 13 0xa78fb1a6798f1048b0a1242f655d85264e707d9aa0609aa3c57b0c155ce77ac1cee086a86a831cf1264e703c597176678cb9aa2a673bd632e2ec0d51e2d38c7aa6349cf00b0a50832c53cd539c5e4eb43c65ccd83ec678608f339d83336fe9c16a4236678d3063d85352a78fb354f9)
(k 6 9 0x1a93945c429ef6b5224835ef1a9e29ed49e229e64c7c8e891302851f32c6a9cec289988dbf2304266c98a12b5c11846ccc18799e232655c182568f932643d8f54d79))
(k 6 10 0x3e2784b89c101ce608f10c58517f0d51e2c2ae2065a66c984cccb19e19e274c7284e51842a622deb142074982d3a1e11733c1e4d53e5cd0a98a9862c287891b087b1ea99ca060b1eab91b3e579))))
(br 110
(k 7 10 0x3ed610d522e53ded0fb1d2624182638d555c39cbd9ed585e91e133254c17a45853ce764d610b0a9e2ae3a517073ac2354fb7b4990609b50c1354a9aae0fb3557f074a2e19a7dac207d9aabf8d3839cc1354a9aae0cd314748fb5844b063839cc13555707d9aabf9610e5cd)
(br 102
(k 7 10 0x11b2d446cc1062b463ed610b52f25fc2f25da360ad1aab88f483bd535e4c155dbd1c50d52ec385d90c155c0f3304fb5fc0f098a7ca9e1a53e4a9af218f30cfb04daf23ec4b14f1f61f64783ccf9764186bc8fb2ec93585cd)
(br 94
(k 7 11 0x182d5aae1b28d87387b9793e5610e78bbb56ab97f0a104a9b27ca361ce2f700ac2e48ab9633d60e7304bc91b2fe5081aa7daee18f585793e42f2aba1ef088d8ad08caae232bf9aa0a9af23ecf30d91168db1231e45c7d95307d9e6132659ce0fb3542441849939c8b08d9b27cac2ea87d87d9ce1e23951b0a78fb2d4625cd078b12bc9e60d55c4f088d86a892e480a11a4c739c5e4e507d9732ee998af354c155dbd)
(k 7 10 0x1177558904d9cec99d218e8d8394739821aab8aae1571577dd170f33120c15dc3926aae2aba660f3266ab8abaf6a7839d7f0315535c5570f146da32d43aac48d3860aee1aabdaae29e3927dafee6831ea99e61d53cd890304e539a18262aa6ab8c78c791e1cae18bb46d79))))))))))
(br 169
(br 121
(br 190
(k 6 10 0x60827cc139c27cd30cb9111aa4e82cec793e3bdab0ef3362cecf8658e763cc155c35ec1868dc163d750cfb0a30a2eaa7b821ce615af0304c719673af2c988f863daf23ec28182659ce2de634d35e40c132cd359d89)
(br 215
(k 7 11 0x1963b2698e18c4b2ec2831e608d35d466415d22c5e982ba85d51f17563d776145d4142ba8305752b5bd0cb29eae85585e99634d8d5e4e70c6b2e59c614635930d499339d7553cc719902b4c139d751750668bd5d5bd06586098e738d357434d8d5e4ef)
(k 7 11 0x31d852742da739821815bcb59a630a3746156d6e457432e68d8934c31e5597166463cc294f5d5690ba9c114f0d318216a635713bcc51d206095629d6b066b9aba8698bd31ab8a3ec28352334c1116618d30cd23e38247c8b1850c2aea8f864ce7704c1284444698ae98237a1cee9aea62ada18f34eba96d16f5745d439a255f534d8d5e59b)))
(br 119
(k 7 12 0x3260699cec6830cc296d47c30a4797a10e739aa14a5b40c7b8262a9ebe9690bd3326e4d58724ad8c12f4aeaf219318673b0ad7996ba863c15adeb2a57418a1ce3f996196844ad635af078b1232e64cc15f417d30ce70739aa2ea1ceb1b921860c730ce7305af0a308f93a61b36c28728be98f2f260adaab8b685b4c11d287863d855a42da5e439d5b30c56cd366d6b)
(br 117
(k 7 10 0x39c8f0c290e39cbf6bc5b462b360e723c39c9f0d19935e4275712fc334be8c7ad20c32fc2fca79ced7aea658698b319311e2ccb38e4af2be8665c11935e59b0ab852b2617955cc32fc0d95e4bf0ba942a78568d923ce76bd11055cc32fce9)
(br 115
(br 171
(k 6 10 0x8113e19f5dcbf0c697d0569f25f5852da1425f4b6b3e478cf9792da5f9860be9ca17721d856bc0bd3042fa615af3958f23c182c793e2da0c6aee2fa635936bd792fccb)
(br 181
(k 6 9 0x15b1852ad9b2ee2d2cb8c980dd285b9615a743c5d4c682cd1f5b59f18d0b49762ac175734bd19b6348719b3522847c90f30d850ccb721a630d9b5b58f)
(br 186
(k 7 11 0x23ca115d13a608dd04916d30a1a62ec81264c5069b1a374e919f35273418e55a9e326b6823dfb0638b329ec982cc11b0a53da724c870a10a7b5ec988f176489aa1930c9b1ebc85096331e64c61b0a18d366c9a9ed78c9ad218f1c164d4f5f4cb)
(k 7 10 0xc12f2634c98be9cf060afa65822d690b55f46bc6656909f5f4b30b50b321c619a60c7b32b486ac60b2e182c7afa65b760285bd5e4cdaba072af2d799b635a70bf18d3142f2608c50871425e4bf0fc13e628a613e2fc69c4f8a65982fc3954f5f4cb64d11))))
(k 5 8 0x8882ad1117c4f8bf0871d228c1cac698569c39474b121a729e74aea074b72bc9675ad0f)))))
(br 186
(br 211
(k 7 13 0x2be06391e2ba304e8b2e799aa0c7abe5b9f22be0ef6ccd5b1e1de3ad8330c0f360c1ba43ca110ec9b5e1d239a5e8dd6946355f05097a10e458ae93a2baf092107d8f36ccad856956488658b715672863c7d10e698ae8dd304d51713522bae68304cb1420b73ac698c1315c15f4e7)
(k 7 12 0xaf8c1986185372c98d1abe0c13cd8339c31ac98c99e60e718a3ec39d1f69432673b5ec1866839cfb69415e64ce76bd8f011e57b1e798578ad3d643c3ecb739d5f3546045b8c35bc19abd9930b89c10c1744d50d51a61a6e89f235e61b1e0dd1aa79b0605798f354e8823ce8b1e604f93cd5f19f32e64c68ccfabe0c73146e8c10dd18a888dc9aac183146a95e3941cad79c13058f39d7d))
(br 201
(k 7 11 0xf1634beaf21aa66d6d0dd2da2da6a81ca27cc71ba55872996bea221ba634e939c39c5b4d52de1ce3557d0cdada608c68c2adae785e8be9f218f2acd518530669c614f10c15f42fa52af65b4e70365d529418f5f4c11811ce4eaf65b59b6f4f3)
(k 7 12 0x16e30ceb05f8479860e55ecc7996be9ce0aeb36b78304e75f4f30619d62de30c3045b89f66cf300c1284c75e58330273b4e1e23bc63c2fa20dc30af6bdb30d518131c0cb98e668dd20c9d0322deae2b786aafa57831cfb0dd20cc166cf305f47b19630da70deafad98275b30e50be982659e20f32bc394cb3558f0c6ae25b46f5a71711e66a8b69e20d56f460837a5098ee08deb5e0c1354fb5f59b39d57)))))))))
(br 144
(br 161
(br 190
(br 115
(br 106
(k 6 9 0xb48b485c99e305a30a11af1deb4869d1f17b16a2ee57b5e598d798f1de608244bb13e0916e4af375330cb9a933c1822a98d060860aa6cbb1219e1ba60b820b5305a96bc1826e86357f15e4cda95a55d)
(br 101
(k 7 10 0xdd07697a33c6eb120e51da32e5a99e1863b4dd5d411ec78dd0ab2da5d4cf0cf30c5a98215d43c3947682e5752d4cf0c31da4ccdd0ba96a132ae8d18dd3b413a77a6660b5e1e21e25d4b50f10cd9b376cd1aea76814b304ab366c7a66c98304c31751e25a8d99474cd69)
(k 7 10 0x3c8ba9720ef5dc9903b43533a255af09996abb982186264598575750eb1124c9720ed5dc4cc6757516e7c8b32d42744ccb30b505a91e7685a93a779826981d62bc6997a61823cbd1e25a81a63697523c17530c8f156508b9304cf026650879133274bb05989b274c32dc28e31e6bd332ac3b49d304dd)))
(br 203
(br 117
(k 6 9 0xbb97f27c21a2e4c30cd29c32a6bd7533d8f10f09d0994345c93e1536ac32abab1e6797a17b73478a762666fc7449d8e5b1e6186786bca13cc9db1235e5a433e6f4d7abae68f154ccb)
(br 125
(k 4 5 0x17723cd33cc3745c8768e523cc3)
(k 7 12 0x3e58f34cc31952f20d547d830ae8ed5d478b3667868cd51790d79167699e13a13a6e833c971af346574af354c10354c31664f83546d1e26786e8b48c1354af3341aa8c8ed0f95c41ba464b89aa2ee68c7695a1885a5191da2d2b897a09f7445a5530c15ddb90bbaea7342d2ab9670af336bba6635e2a6b4b2a5e59d34cf316918232c32c2ba579aa6e869d7f09f17abb9a62ba2bacfaa6057aba6ea762ba196674b533cf7)))
(br 93
(k 7 16 0x19e778eb30c3bcb986797ac195307d9ba3ac0c130c304ab2ea778eb33c43c6188799e0374ab3da619825d46ab1e1aa1d661ae6c18352cf97f189734eb4ec3dc5d4eb54dbd07d85d4cf3bc7598619e1de2f43bcaf30d830ef1d60c13dcd53129d833ceb54daf18d2a660d690c31da3745e4f71332e62665e9d6066af2618cf3bd77)
(br 225
(k 7 13 0x4ec65847c5e9da2bc7899e3ec67c34d472a6196679ee1893b417a4fa8e076b1ec695d54c0cfb7ae693e9d9d623e060aba15dcd0b393e9985757f09f63caf1332a6266c49d62667cb9617309993ec7878afe75839ad58c7a664f866a3e1aa579ba1aa2f6788c795e67b7a0fb5fd691333a254c4ccf90aeb564cd896bcf3)
(br 82
(br 258
(k 6 8 0x66439443c7b9ba14b63c5d5733adcb06e8bc99ec484cceb19e60b7a0bfb46da96d5a42fe798ef0cfb6ab98618679e62f27785d4bd3ad8f0f747d77)
(k 7 11 0x18d078b12df8182deadae6875875b9a0eb6d5670eb0d297a734dd9e6b6a660cd3bc374f71733ad950cb03c56d3bc52ceb334156c497732667af21de2bc6485b8619de2bccd09f0ab2bcdd3ec1462ea488e50f71d6649ba0e509f1424d9d63bccd07b9e60eb3cd890609e64f8758f754ccb02ad892ee64d790c11e25d4ed33def))
(br 71
(k 7 11 0x7799a0b33ccd50779825a4cb03cd335dc5984ecef3044ccc78bab5655cf934c23e698ba8f128c6582d2789160b51165e9a6798659ee6786793b052d8f624a99967584cc6186aca16258f0ba8cc9752ce99b1e1cb36ac7bce7c8b6867b1235463c678c79d660b7a14768c51d9f5a40698699f63adcb63d3305787b97a698ce8c133467af233e2bcc7879811277b3a3b4d347da35de05)
(k 6 9 0x47c9d8cb179056a3e7699e0933e41aa60a765dc2d43c487172679de0cf1ba2ba6a9821561770cb67cc16e45a4266da9ab5d59d34cf30cf033ca31bdaf0cf14632d9b1771964ecd33dc2f26793b15332ceb)))))))
(br 198
(br 106
(br 119
(k 5 9 0x5dcb5b3acc873b6a0e76d4975a439d3f0e50c33c4ae86995a334cf)
(br 121
(k 6 10 0xcf68cb582e45699e15d2feb48dd19e579ee2fe2cebb93f065ace6e82f56b167574cf34c0b3274c32ba6c8284569864cccd)
(k 7 12 0x950af19a2f59d5accf0b599e72819ed79692ec5a4d305d4972e415e6795632c15e2d65c99e37a9e16b4fc694ae9664c81a6bb92e0be2dcdd05d8d347c579669982ac599e2312234e5344e70bb2761a25b8ae88b0738d26899e015ece8d26899e0cf674a305ad9d2e24589934d9b05b8e74fc2d6458518cb344cf05856b6742c8678d26eb4a0378d16a4e72762665741223485d8910cb2b4793459d5a4f7)))
(br 169
(k 7 11 0x3260dd3aca30eb2b419e13b2b4659ba7b89d8699967588f85adc367cf30cb39d69055b3a33a5c4b6b9a314ba8ce862ada59cba8bab966e834c344cf3dc29e659cec98196689ee33e798e75a59b0bab1e2b432e619962ba39a1a2ba99e798618d318f15a67a1e075942618d10c9aea5c4cb0c9aea5dc9939daf)
(br 176
(k 7 10 0xcf17a37589064cc52647d9ce1d607db1ebda7e069de51837d49939d9352c63c312b3887ad6e5823e77ad627c31e47d6b62437ebd84c88c8e52dd6b39d3f0c49e24ec1eea78cb1e2264e764da50d5b063660cb6fd7b0ec8f2c18375833ec156bd83745c4eb2dd8353ce706fde515a688fb18f59c1b27d8d59a2c1b121834ec364bb0c7af673832ceb1de60c654f31ce6781cedfaf619e1f6578e760cdd30daf)
(br 120
(br 121
(k 6 9 0x739d617f39d690ce85eaea618d39791a23b42942f59d2ea61b3609117b2ced28ba849284bd624cf069a6634eb587b8675bd1eeda9a75e577)
(k 7 13 0xb914f25ce70e72cc0a763cc305d5972f45c9ce7585e59d0778eb234ba9860ef285891bf312b58156469a20af344f70b93bd9b02e4d125ce733c3ac5583dce290a2f258cc1887ad6ce8768d11ee3bd9b0af0768eb1ee3497a1d66cb121a23b57733c0bd63ccf0cb3bc2ea3c85d58f2eecb9d6619462d6344768344ef2ac3acc32b417f39c39d932cc18625c2f26c96673aee0698b932ce70ad1b234cc33ac99))
(br 134
(br 115
(k 7 12 0x3263c8930bbb3a5d4f285f0629da37e688f21ca18a7b8629767db5e0c33749f97766c2d6176ba98a1d615edf8bb37434cd15a42942eca11862fe394699a2658c986ad6d072af65ddd90aeafe5b4394edaeecea962eecd85fc7b82cd7f17f78cbb3142fe728af3441b29f8315753adcd0edaea5dd9d6bc99)
(k 7 10 0x16b1a633c2dc28ccf3b41ca2b4b48579ba61834c669ba2ee15ecd9ca5b9f62761f6bb85dcb75a41772d60f59d2e25b8ce8e5059c6932cd133d9b3dc276df859cc196e31e679696240ad2ed830b397b6bc5ed4b63cc30ed5dceb))
(k 7 11 0xd49d512a1a2f2866b6a1a24ccd0b8a0bb9d6628b59777942eed2af21d65e4f296d714990a52f22ee2656d16d7b46f4394a5714ad04c8313da5d56d037e2e9a21a6658ce96d264e704c84cada19e33ab595a689de1ba364669e6177073b3a6eb5e5a4fb2ad99))))))
(br 174
(br 169
(k 6 9 0xc49ce039dc75d59b039d835d5af33c0e75cc6bd7560c0f721eecae6ca8c1b126e867462b2e32ec4839d8960d69039c5f396c18b497365ceb)
(br 134
(k 7 11 0x33c1860bb60cb7374fb02d59b33c0c1b3acd99e6a83065bb121832fece9aa5a40bfb3a5b9aab9833caf0d107a5bb366e9ee23e52c15e1a287b2ed785d8cb0d93425cc33a6c840976d796e6e8c197b17b32c34c65b36678c48c496e0b92ec2ecaf1a66aad2738b99b327651c5cc39cb49732dc3649960ceb)
(k 7 12 0x684684991a50618ea9cec1b42608598dd1695fc684655c105799e5a42ccc16a57b16317f65d890af019e35ef6b3acbace5ad891af5ec5a46eafe7985ace71d316a0f71cec1b426085ad830c51ab6857b33c2fec48c4843d73685c1087ae61ee5ad830f736e3157f674dd69cd5)))
(br 186
(br 134
(br 117
(k 6 10 0x29e65418667869830d8f33cbd1960314ed1e4374629f65b83b4c5264e76bc6546587d9ceb485fc9f09f05eb5e73b9a1ce7d8728cb65573)
(k 7 12 0x3746583364db5e65465d6b33c336679530b70af33cb529e19e51c66cb9aa6ca8b9ad67b82d23e96668c6880f2d79692ad4f0bb3420cf6a487b2eb5833cb51860cf2d461b460bb33ced033c2750f5a5975accb0c1a7e1976bcb59664c89f8c1ad22d629e1ba76c322f8a7947062976c19ab1e44fc31468ad24996e738314e71ca05fcbb60c63c63ddf6acb7374fb))
(br 169
(k 7 11 0x1ce624c7b463b463c73433673b267687b8b99d6caa8e0879a96bccf1733ac1ced7a9e1e63ac2ece768c39c1767395631e67c374e5b5ece83749d3b59560c64c33c7598f7341ced7a9e064c7939daf68c19332ce71e60ed6bcb99d63264985cceb1733dc87b96cab5631e64c64cbd0eb5cc16ac799366d79)
(br 204
(k 6 8 0x2d26aa660d15dda307c9aab5835e5a4d54cc5a56b27436ac78685a3266b4839c7cb1e5dda50e53ea1a22b4c11e234255b36b683bad9b2a073b9a608344f70e768c65d6b674d50b59a613358ce70578e72ecfb2acdd)
(br 176
(k 6 10 0x1a332ad7b060fb6d43ac7cb2a1d6b982b4f96958f0d5b4ab6839a654d29b963dab01cea78fb6bdcd0e72e6ca843dcd6e58337460c60da31a90dd6e5951935e59d)
(br 120
(k 7 11 0x1790c48b5b36678619d6e697a0b319ecb9a305e9ce66d796745acd58cdaf2b687383accb045b367999e7681ce8f8678eb734bd2da1ce1ce5a83ac8b16d6a4c368c62464d9b5e433c7590f1ce76b6a04897a678eb1ce0bd33c39ceb7340c7b9a5e8739dad78738c197a2b5a553dd1)
(k 6 9 0x3e40c165cbd6f41e639d9737431e60cf30b7326738798ad3bd9d08f826ccb9ce5eb7a1ce6ea9e0a73043e4dd0f31ba0c13cc7397ade87383e4f31ce2f43ccad2d43bcc3675a3))))))
(br 182
(br 180
(k 5 8 0x998344c12e45dc5dcc1b12868bb8cab06a98c194f02b5c9714725891a1675a30ef4ccf1)
(br 210
(k 7 11 0x31e4fcfb2d660b420deaeecea66068bda18f3427dc2a6082f4990eb1326dcad1d119a20c744991a17b42f2334a1804c169cb917b13f63cca8bd99319529e23c186a7972c7b56b081cec9833da75dd570e2b4233613273b2638abbaf619d31ebb8e74fcf1)
(k 7 11 0x342196f1b56bf8d5b263cc32673873a3e27e64d9d08f1de33c304e70679e2584f36ad831991e24341ca6f4f1332ceaee18932aab97b0e764c55c3c5a10999cec9bda19367464d896f41826acfb32a2ee0dd1a9326609ce0c31a90ba739825c8f163d33665730a5b962ae5ec86b421b71e2d59a1266c98624cf19531233d0d2a6f08435570674cf3c486a96182bdb7a0e54cc6086883425caf60e763c5ca6660bda1332ad896659b)))
(k 6 9 0x1aabd81a139d635fc1ce35563332b8b5e06a99e0ab39d3f326bdb360cb39c64cb302ece732c15e7d8f728c1eede9aa6e8eb5cc0e732c6bcb75cc39c75b122e61a22d4e735569))))))
(br 121
(br 165
(br 188
(br 105
(k 6 9 0xea9851d617a2b4cf0d109d39cc1056b1a33cf118f0ad33d530ceb1e6145fcc7b1ab08608de8f93de478304cb04e9825c9ce3126e45dd9f0d5aaec797f65d7d)
(br 96
(k 7 11 0x2b41fe659da2c2668668508b099d2f4674cd1b53b5a518f32667412a284bd1971a256b12deaca0cdb6ec986acd13fc10667aa6b6831ec299613364ccd0264cdb0a658658cf2d5c916515f7cc36e77cef1fe57dab69464cbf839d937140b2658cf625bd5f454c67d7d1531975f45f5650a9b5230a5dd7d6ad891370cf54c3fc9d6746ac2759d5fd5d)
(k 7 10 0xd11a133c674c49e20508b2ce99a0285af2c26798e3642cc684af99e1660b92f4cf3c42cc674b099e66916d5815a75996059674cd06c96633a33429c7f9b532d8573c0cd5f423d8d2942be5389f06c8e273966d593a0f133c14a7799a18d132bf8c08679fe19ed5b3a18d3c47fb1231a61561364af)))
(br 174
(k 7 12 0x1975f4c13ec302cb86a86bda726e5f4c1614a117d2ee0ff6ad6d0304cb942ab8bd9835942facd8d3aee60dab615890684e79ab27465cc15dc60c050a664e8999829b86bccf1fed3aeec28cf8cb88f1b733d531feb68d58e79a10ff34ed5b0a0af5dd970e69821fe2bdbd356c1ae6ce870d9d31a34e0ce95ecdb865cd971730af675830579f618e2bca10c4b0a34ebb96626e354dd6ad7f)
(br 125
(br 230
(k 6 9 0x1835843e5730cfb1207cb4ed5afe342c1ada17b0cd3e46eac20f96ac356d398f70cc1afec682e4d31babe86e86e9b20dd584be9a62ca1971a4c333585)
(k 7 11 0x668d30cd31d851931776742be63b12b681865a99a37431ced1771ab69c69cb92c2b68ce8374a51ced5834d331772fe63caf65d7d0ff069bde2c2615e163d650374d9161334af049afe2feb09a6c6bb6183674768cd07c96533465cd35f40c795e66ac20cd2bd7f63469c32e5781cec998e1b2334b9305835b5e9))
(k 7 11 0xccaee18f5dd7d67431eb887faee0d915a2ee66b3a478b88beaee64c5f5891bd39e31ecd81aa4e8cd2d577674a16141853120be989304e77055728432608f34d7767d9d5b42da2e630aea8cd2faed85cc8b19a5f5cd09f9335b47d67419a618cb0bbafe16d0a55f4c162413a6084fccb9064cccd0cb99e78b3aed8614c11ba33c30a1a59d335cd284ed))))
(br 159
(br 181
(br 198
(k 6 10 0x1a25b83dd671672bf169a62ce15a1aa5e8a58b4c70578cd87e6686a96516766caf98eef86e868457b3a6a8508f933431c669f60bd1666a9320c0b4a57d612da68b8a18566cd285d4c74dd77)
(k 7 9 0x354c19a118f3060e763c665770e760c3e473b42d2ada0c12eecc8668ed68431e674d531239d836141aaba8335851b330670d9d664199335855a4332668609aa1da306ceace1cd33463cc4b3ab082e4d0b4e1d363d990c7bc2b0adad28ba85ec2bc344b75bdcd5fc0ad664ed33ab382d4d51da1a75ecc99993358566d65))
(br 118
(k 6 10 0x479921ba23e59cd130426e4499a5b80c1285852ce7f85a9e205dd9d5d4bd060b3ab2a6e6782fecda3e24c2b4f134c0992ea5b4ad2f403590e2dad296e2fe59c933441935dcbfbb611608f5fcb7734ad594c7)
(br 125
(k 7 10 0x2ea5e82e4b35b4d113708fb6a5bcab3745ec1724dce718d16157c9f2cc2de2858916f6746346355f584af3642ee177594ff2cc5bcbf85dcef1bab095e668b284c9a215f2f4e70b299a2f4b69b2638d295f0b29773bc5797215a19559d9731cd3)
(k 7 10 0x5fd9d2f42fe6748f23ec686959d5b4304de81ce9bb0626eb7b3a3060d5674ad0bbb3a66b0a2be3043a2c19696756d2d42d2ce8d91a62c2668674674f11a65eaea0850d52446c8d32f45fcb099ac68ce95f1656956d0b49aa1c135469aea33a16f674398ceb56b297a0890fada8d5b3a0a1165853345845c55f19d5a56d2d595))))
(br 163
(br 194
(k 7 9 0x6a97d19a302ce86e8858d5165334b565439c17d5dd9d23c3c4375990c11f2d38c999d5f4a14cc3347897d18e1752aeed86659d68d770bdb9ab29da1973545fdd108fb56356bfafa11e595a757431c37a668ed64cba9610b9acad381ce778cf2e6ab95d5f579)
(br 188
(k 7 10 0x5dd7f0bbb4a0335976f5536bd9d06f5c31bd5cd57067bc234cde87bade19a99b26be82ee63b6631ea981de4198234d93054cc133acb97f5746ccc99a52c2c087faf6b28153304d301a5af344d2b3a568764eb0d33e433c54cd315339dbd0e71532647cb3a5e85bda51536bd5d0c11b51feb28c998331e5cd533b575)
(k 7 11 0x33a177674b28638eb2a6735753b467433ac9aca11f3743b453b521d614e6eb8216637475b3abab2a0f967437433ac994e14a3342eaceb265ab2ab0867569063b5e7343757d17d5dc1cb674675c15d4e6aca768ba8dd1ce1663750b2caca85a51f0d4b3e655af0182beb2e655e539a17d354dd7043860e71bd831a76ccd1b5e5a59d5757f)))
(br 155
(br 186
(br 99
(k 6 9 0xb281725a85985a9424e98219d3045c97a738b2985030aaeb3a509821bd5ccb29666a83b4a50ad0ad5e4c10ad2ccd103366a942ce8284c11852d44d1573b4284ad05caf223c2b4154608c9674a12f4cf)
(k 7 13 0x27cbd3741fc1bab9a32689662f219d2f56f19519d32a5a8915accf033ab59aa0bd1fcd12cc2f2192ce97a679e20ae96633a5097a0a12dc1baae9666481772dece9422debc97a679d616b14e6a84f8bf96f734ae9ba04497a2b4d10e7374fb065cd196b092768ceaba678c285a8bd1855759d3542dc6ac5ccd499d5bd5d374a1033a5e8af9ced5865cdd30a74c1fed3b3ab9aba2be5bd6b2cc3b45e85e9932b4214768ad0492f4cf5e4c1))
(br 198
(k 7 11 0x1f20d5255930998d0b36bbb3a19d3346c8b59770c5a70cd22431e64d791330f16242843c4bd64d670cf18e38a66ad618e0e263c9d99a2f22d65e4a73649d6f43642b4c70b38b933c1672f4cf3c419d3fcb316e66833d532be63916069cb3574d909996e668bb8bfb7a27cc7275ab06e8b299ab0866b3a38a2d6b08bb8bbad6cebba18e365896642e42842848b167344344ae9722b4cf0d90dd33c36a5e8ad091374d12ccf7)
(br 174
(br 96
(k 7 13 0x34233e0a16f5975f459c39cef19e2f2afb0a1970d09fe3bd656156b09d0e707598ecb836597275790254d93fc334ef08333d8567457c09f6ace75dc5956b0bb9de5bc5ddd316f6bc5dcb79f61653fc4ed6f2cd97077ad6342bb870da15bd9d15f0b789a39c2859736409b6bc831ab57ccf1a2bc819e26b862ca6896b59d89059b5665cbc830a625ab189594b31b42f2254e6b123562746ab3a0d96accbb0a4c80e75dc2d5af625ab57d7f)
(k 7 13 0x33c266ce99a2e6624eb01aa26d9d2ccd915f1663345ccb78b7b1275916d58d38bb96a177674ee80eb1c59d1c3624d919abc8638eb6843747587f8dbafe59b2ede85b8a706696e6e8b39772de2eebf827cd9624b36ac9d0eb0625a92ce2e4d90dd324374d12cc5bc6056b33cf7))
(br 178
(k 6 9 0x1f20cd22ccf0bf9f632e0ed33d855ac18e33db70cd20c4caf26086885acde9ee5e97d6043046686656b674be875875b3219d284c13b56f)
(k 7 13 0x39c1cebbb2619e13a5286798e1f62ce998668af99ebc982ab82d86788f05fdef704bc94a1952f2f193365ca102cc618cd27c529822f27b97ab78d39bd0c931c33cf760427c0c12558f5ac36599019e619da608cc85e58f6acff93e179326754e78c98ed784c13565a8618d596e2f267b4e2ce1deb587db2e6ac1b2c48e75e5bd55c26631c3fcc33645680c3255cd364dd60585)))))
(br 157
(br 174
(k 7 10 0x354b48b78851aa6e809d6bd975e465c1cee28cbb4e5c8af96735585304182b28e7047dc30b3182d3b0a6aad61ba6cc3547f9820eb254d983fd972de60b521d654c3acb49feb681ce4e9a130433e5e9d6bc8698dd0d93fc5acb29ab16b65cd561589060aca0c93ac68ace5ac5ac615671855ccd5197075b2eb9aa608f2bc6ac304d11ab65daf18d2d6205a15bd9d)
(br 198
(k 7 12 0x624d917f6f43659917f12647cd316f3dc1ba6c8cf97f16b784d316b16b2a6b397f6f42debc96b3de2d05e9a615f34ccd0d30bd364990d50d539c4cad617b68c5bc65c569f2615790f119a34d6b30c34c5a4f734417a5785799a0dd5845c9a67db8a33a09f2f45c8c3166a98ec9af1796255f066af26257b0594cd1a67d8ed5fdab0dd0830d125cf71993560bd3dcd5b4a6c870d8f19d312cf95306ab1e67d6b17d5fc6ccc497f1995ad5f34ca7)
(br 194
(k 6 10 0x5e4182204fb0cd5e561056ada334b905ab2a5acd50d19956d419ab59955956911f0ff0cd355950aface1fe59873a3eb58334ff3b43b42e4cd5e57b0ed1ab37581)
(br 190
(k 6 10 0x356bc97b0ed5bc1eed797b195604eb0af0af5bc1da4eb021f63b5af02bd9755dbd3741aa608d31571795bc368304cb1aa34c9978cdb8bc9e2c986681ce57afeed9a316d65569)
(k 7 13 0xde85cb421dec98312579b237476857b2a32a2f240b421f63323dd951a55e5935bc11971419a5c982d0859860af2c9af62de0cc9d3345a168c31e5bd9d655690d5069ad65e59d02f2c99fe2e57b2deb68047b2ab08d53e4af19d3dc5fcd59a61fe1a11b27f8739aab5979304bd0578c15fcbd8bdaf2668b785fc6857b3fcc13b565)))))
(k 7 10 0xc98ce847c9f37463c2ad1f1d6de87388f18f6759366c64cab91f0669995dc665936757d1750e70bd23d9d0e715734d1f5a464c47c6a58f5a431ece9af63447c19f34cdd27c67cb48d5aee6bd9d1af1af67c67cd7b860c13541966a9a6ddb12beace0e71a6be863d9366c2ee698c697517d63ce706c982638ff6bd79))))))
(br 106
(br 186
(br 159
(k 7 11 0xf72dcbb146085a3e2f5bd15b43456cb7851b06ce96a12e34a558c78ef33c31e69a160d7b26558c69260c564cd339d4f0e71c10ef47d5b0c9bf230434ec1873b269bb3a1fe15ec78ce9a10435c733a39977634e70b747d855ac0c1956868518d373439dc153c2161422dce7734435c15fc434c6ac233658432e5bcb5bbe29d3767595)
(br 163
(k 7 11 0x7b8374e72ac374c10b31f209939c39cbd30431e739bace8598d7b3269c65c35e7648f32ece95a1ee6eb0a1970b49ce5eb7a1693dd0d0e73754f039d9d17d5dc6eafe1de3dc73b0aae8ce8970e51733425a4e72cc2f48696133c4cc344f737595)
(br 155
(k 7 11 0x78832a166b5b3a618344bf02f533704266ceb4a5d8304ce97a0b5b3a348c12bcc3394ff0adaa62d65585956b0af0af63c58c30583594a333c56c678adaa619d6a56b2ecf705099e0b594616b67563594b99560a133c13a50982619de0a7a6663831c5aaa62bab199e1835acae86285e91e9998205ca1a678a996b0bb8fa999ba5d84c8b508f13e2eede85dd932d433a458c104fb3a5db4e9985dcd3ac65cca9aba1851a9326cb9fe57d6b2cce7)
(k 4 7 0x32cf70f71de18d5a40ab6bd5d3042acdd39d4f))))
(br 181
(br 159
(br 198
(k 7 12 0x15f31c584d33942be599fe12658c24cb197613b2ec18a458d133c23e2b8cd98a5b94621a2ced299b34cf705db0a5fc2ac6e8394ab176469770bb1cd6305d8b21763986293a14246926067936629a610d26410d0d464cddbb24cac2132c297f2cce719308f58c18ab291f28c2bc67469da51a766cc534cef)
(k 7 12 0xf70f717f39d830e768415b705ed0e5654332694ad6f4695cd0bf9776f4b799b0e1afeb4864d77069b7ec48b38dc8c74dd836959d5941de578b90539ee3c5cd0ef1725a847cef334132d2860da5154264e5193189694b496a326664b493a1321dc4587f9e21a6778d29ca5687799ace8326cd9693dc394cd8cdb3a336559ce8688f8e737585))
(br 157
(k 7 11 0x56c6e8d305997e1a204c966c2976729fe1a728c58cbb09305bd932fca31a6d2847cdd5cc30a628b7b3ab49ee18630a0d331430c7b6355b0674c33340d32759d19ac28698a70d319a61b1a7c8628cd09d19ac283fd85574c13bc30639847c7317634cc10bb1831ccdd05fb262feb48af85fd0384e204990cb84e0bb32c812d5852cce7)
(br 155
(br 115
(k 6 9 0x13331c33ab199e099b3aae9820fa09b33d0d0116ceaba6098a5d82fe6756505a97f67486b0ab18c28bfb721df22c4cb3a30ab2b1a21a30a352cbb820c117e33dbf1635fd9d574b3)
(k 7 10 0x519e20af2ce434c339405799e618b36340615c32cd9d58c0af30ccf0674af594b3634e53fc16558c1cd6748d6340c56fd9d574cf1650de69c163594b91362bccf2ac5cc24c59553634b785796558cbb3dc16355c2ba62942678704a118a1633e455c7296333c32eab965057aeeae982ce98631a574304498629422bd9d2acef))
(k 2 3 0x1ee59d8d))))
(br 191
(br 174
(k 7 13 0x608930ceb5e5ec2bc5a5c36cc16e31d9d32a5f5832cc5a468d7d34ce70518d3304ef0931a328c699ee19d1a20598d3435a9069b7ecead20b9a1ad482cc69a1a0a1315a7675770c19a747c15e878cd9c334e50b3ac29ce0c728cbe9dea582c66e8b18b1b1a2eecb818ed98d6366498674d48925f4bb6acb339d37)
(k 7 12 0x23ede89f87b92e8683e5bd392356db84b9e2ce89d8970ef3e44ece08a133a60afa1ce4dca386f4e70f11ce9b97b14726ec996626e7c864cdeb3a61416673a1a9f8598f91ba4dca393f29d951690e70e717a60b3a51c9b89b94b0f73744fc6eb46c685cce526e51c3dcdd0ef01cd632ac2dc930b726e599ce9fb2a688c28de834ce72161ce42de5634c50a39ee12634ce74354f))
(br 176
(k 7 13 0x10d33a17b52c14b395932cc6e83957b0b35bd3f6344ec312694304668ad72439c6b67427e7b84b9ce8696a29613b2966959d14b3c28696abe89b90b1d93bc276ad8dd13b5ecb79a2c6b4603ddd5435850e70f731432673a960d339c85a7ec6a9e0e730a5982de53b1a7c87b9ba33a5f43345e9930f73e439cdd635370dd0dd5bd4702ccb1b1ab7864ca75c42c6ce90d3c2665854fd95)
(k 7 11 0x6b30ca58d313b32c3c44cca79ca858be95d0679862bac291e19d574d114b0999426082843358f18e28d3733c3365186285747c926479a65cd470d1b0a9db2e77819d574c105da666eae626e0f4b88a399d68c34cb9aba53c2ec172698bb3042faae92e37533614e7)))))
(br 101
(br 165
(br 176
(k 7 11 0x17b33d8d2b61661ce86b260ce8a3a1ac29ce10d634d1075a1a0ef635af30da318f0eaa1a6759303ac77bde70c73b26be843c728b19de3adaf2b61fe54c3564c9cec9b1a2be63c63d650c7afac48c798d0b543418a3048b1864e9cec2af22be17964c47d8539d4f)
(k 7 10 0xc31e20f127c5f4c30be9e2679de05f58f5e5530c11535b4be9ba33643c315bf2ba595a109333633ea9829431e99982bcafa16a17260acac983f8b698216a3365fc8f674868bf9930c122cc55a40d1abe998f666c1c42949905298e16a264b93049308f1723c4c3614e7))
(br 163
(br 176
(k 6 9 0x3bc5f45f5930305932645ab0a738c28caafac0864d655bc0e71f4dd1cb06eae654daf0d79ba2e27650d0e5ae6ceb26ca8764eb2b6073b2654daf1935cd0d063d935cc31e739db6bd9d5e575)
(br 186
(br 115
(k 7 9 0x19b366699931336140ed315930d33c40c70c73b46eb5ec9aa6a785ec69933086b7231d936d414263860b1e060b3ac9b36a9af20eb6ac314c10508c53adcd0629d6374374868b33445a4b565464cd086eb3205998e375af5f5330398264bd03c93676bbe75831cff2cc54cc15e573)
(br 133
(k 6 9 0x4c98525c2b4689ba09f1e464c99294c705f48f27c27c4c84e8c521c18ac997d294c73045f46884b9da788304ab14a2de29d931955f42946e8b32dce5)
(br 169
(k 6 10 0x21453cdd1af17966cc786782e6c793e33667bb23c8b9b022e635ea7831ced5e4a53ac0eb655731930c99da3ad9b5e4ff)
(k 7 12 0x2e6608d30ed3fc18e998b321a7583bc18e399d61d6ca83b4eb5e57315d2f20bd13218e76af2758304ed3267f8d20c13b41465e4ae9822f2224609a67781725e8c15e4182bc9321974345cc518d35e4ed3ac9f66c3045ccf70d31795cc5e5933bc0bcb268681fe33cad5e4a787f9daf78f20b91fe428c99362fa64cc765c64d813ad65))))
(k 6 9 0x34c52b0a37411e4f823c8714a63982076b0a4b9e21822dc182478af294e515d0aeb0acd817d3057964d653bc16a4d8729c521430a529321ba2e6728d30face823c5e4c75f4574b9304e7)))
(br 157
(br 181
(k 7 11 0xd32d27b8699de0ef146c98b495d30ab18d343c5cc788ff0d32d25ccf71a52e677b1230a3c42c2c2845ab65a4ef30c3dc5bc65cd3ab617207f16ad39563fcc13bd6506642bab19fe6083fcbb2cda10811662c26e83fcb0c0e0ab0e6b18d316130c45305850f70ccb4a5cd9764c5fc789995a4e7)
(br 171
(k 6 10 0x295950a5182bc8f115f16e7681866eb2a182bc8f143c1535e4c137e1792f60e6bfac618269a160bc97eb197613e41e2f2dda1e5fd9739c58432ec294a2deb480c310cb965c5d96f304ef)
(k 7 11 0x18d57c6045ed9907b9bac6b5e2b60e71de62857ceb1ce86871447b5e68b1ad18b7859d8d2de764a706bcd114ec696f3741995bdaf059adeb98b796a31a5bca764c57cb1b0aca8bd98d16f07f264618c16bc1af5fc6cd9f2a62bed1b1aad8b984357b59414a39c6886cc56baa4cb5e2de1cabdb4ac68bf853b1abeb261b26741caaf9676341ca8687bb1abd8d1885b2659d6361579)))
(k 6 9 0x18e3c4e70614e757c1af64c1d65e8afaba5c9ced396f5d43b45389f063b262d2b69ce1ba39cb4ad61ca3dc356d786cdaf64cb6818ec9b5ebc9ce19f0e76bd930bf35eb78b697963ceb5d553))))
(br 96
(br 181
(br 157
(k 7 12 0xcd1ba5589b8ff3b431e6fcfb0cd3bcc30dd6241de669f22c21fe4e87f9da2c26e9ce0b91fe3e473b4a55c0e72e4364739fed2af6b6826ed08b6b4a5e83265597e2dc2bc58cbb17a15e5b9fe3dce50559a234c34c7287fb7a5696d021cd391e6199a77860d9940e0bd999235a55b42cc9b9612f4e716f1733fc58cb7a6e76aca073b42c1839c3dcdd4dd89077a6e19a364ff6155d)
(br 159
(k 7 11 0xff39caf82eed198347c60d9d0b91fec7b4a0664e760cd0b3a19d39cd0b1e18308acc96147d851830c296d664b7a3e0dd614b6b1e30a56c39d37675750cd0ff2c20d31ced2b3219e2c27295a059a6e584e72f43ec7799ace8c18c19de1a664cc19ceb685d86659d58c34d9b1d907f877675ed16d665a53b565)
(br 155
(br 174
(k 6 10 0x628ceb423740d93fc69c1467fb7a2487793aceaee0739422cc7db2e0e72ee6c870da133c5bcdd675891775fc3dc778d38dfb3a7386c86c8e769c39cf76841fe6c9571b32c6ceb2e1de39c382d99736f439dc359585)
(br 186
(k 6 10 0x31c1a55e433d9d394ad19d0678b3674e72f42ac14233a5e976142619fe0cf284ef05e5850c76746295618a5d9ce1a230a314e73eced015ecc9867d853cab04eb7ae68d139cdd)
(k 7 10 0x3fc63c599ce0ed34e3dd731bf675990769ce6e43743744e9b22ee3bc39ade84cdbd89dbf1995fce7675630ed0579861ba5b9f619e778498768b919d274c30bcb7a5d9ceab8664c31a119d7b41da2fe73b3ae185e43b58565c1caf6b3ade83eced177386ceb32b186859d5bd65)))
(k 3 4 0x64d9b2ba19b5e575))))
(br 176
(br 190
(k 6 9 0x39cb56740e76ad6319319359439cc1ac69d87f86e9ce11e3fc73aca08f30c729c917f326f6b06a59f628e1f64eca39ca39c39c3953b58c19a4f96509f0e72d5c907396a595a552d79)
(br 182
(k 6 11 0xd301ce4cb7e7d94f64c2dec7b46d28d1abe02e6c4b962e6ccade1a664d573ec1a53a6ab9833eda34ec3141ce62a9e0e736460d9d68c0f923d9f19318a326c19ce306af8c2839cc564cff3ed4b)
(k 7 14 0x3da69d890e70fb63da51790d2af27783ada5734cd0c4b4a18a2b466b3232631e27e7e58969478c6286895a18a66b327d9796740490bb1a4ef5e43ec47c5d9863adcd0738ad13a5a85dc7fb562ee60da31831a6e68c515a334fb1470e54ec3dc9dac652d796741f661839d4f1833edcd375850e714719339a68d3f13a1ce4fc3ac73a6e5eb3a0e73ec9f818639d373ecd137575)))
(br 115
(br 155
(k 7 10 0x17d4cd9b05f5331264884194a5b80dd5d4beb36999632bc1a135ecbaf231eb285086e96eba818f33d796f408f4cd976bd7d15d0cf3bc33c274c728418eae9721426eb0a618be97507258f5e4cf17f1632feb28374c32a6ba8dc8674a13757d6bc2dcb295d68468c3bd730c363c68c6eabe17958d3b614bb)
(k 7 10 0x5a9a61861426e93a0fb37a4693b33218552c6153b5745745e49d5f4b905b58566c5d5a7057d331ec2ee30acc9421773bc47afa6182e4beaf223c22cc534d4b057b0a5cc574930c517269a8e6381a647b1e2fc2ee67418acf9a647a964ecb9831e5c9a617e52c9d97617d23c1f247a964ecc35e553))
(k 7 12 0xed4dc1793b48f34c09f19aa9861411ece9791a442a8e639da18e72a16063986a5813669afa3645b46c9729d837430ab1abe5b8794af18557c1ca2e4a705d4dd124af63cc34dcfb0bea961da15a23d9d2fa344346c299a9b80e55e4bb5f5770be97731c30c1b441b1e17530c30d8f2853733c34467823c9f34d470be9a62f2334398be91e1a64e834c992e4c34ecef))))
(br 91
(br 171
(k 6 10 0x67828c7287c9a6a393b42c25c5283e5370a54ece50518578508af5bcc34dc15e668d34ecdd3ec31c186c28f9133063d335acbb05797617e999866ea6e10b6bcbf8c994a5a4186d59ba9d8b98bf8224b923cd351ce7)
(br 163
(k 6 9 0x15eb99a209f8af674be9ca698688869b2374f70d117d6041ba688c9a9e21abcaea73817aba8c094e0568bd595752657919353ceb)
(br 159
(k 6 10 0x2ca53cd30d36bce51631762ccff06885ac558812f4dd6945947fb5e7b8b7869abe53ceb1633462c6166bd9652da2feca9a33440b33742ecc50d9063966629320bd694d16340d32345eb4ab2ad632634a2e4d353ce7)
(br 155
(k 7 11 0x2cce51752fa2cac69fe30a3e4604595a55f430d9d07297a0bb0fe61863946579ba7d8b297d2de08d1cd364990b2b32628d1abec6824cc35d4eb1851ab5f41babeac60eb2f4176c19baba81d65d98a0d5b4a5c48f0a5314d906297564cbd0498b331429ec29864e81b26198a2ccdd634e7)
(k 7 10 0x2caad87d8a518914a1326dcaf966c287f8f756ce50d316b3643146c94a15f30c434d904eb9262b0a7387b868cc32d6738579832de15f21d8d19d2042bcab3ecdd18f2be1b22deb28b7986ca8af9832ca2bec696f3ec36420430c69b0aaf8b285e9a6364990c689d39cc55e4eb)))))
(k 7 10 0x359ca3b426e76a9634c25c6e81ca5284f9baa398e33d0b0d301da6194ac297709b9867c9ca057a6e2be52cc730cdd3ec1691f22f2bba9619a3e53730c5a40c3674cd1a6c2a7613e34469a8e18634c2f269a8e2c624c62831cc32853733cef)))))))
(br 174
(br 96
(br 115
(br 155
(k 7 12 0x5e45e55f04fb56bb865cc515f6bc275795d413abc867ae619ebb8285790b3177245ab57d9d03acb76ac09331ca165d7f08f18a0e518ece942067451274c703792a22cc507f4ce9423159733c116629bade88984e8e52842759d04799e2be63af2066cf31764fb9262b0a3461862bcdf8bab560a13cd6566c1e6d5afe08f5f466cdf863afa2eaf08cdb0250b2ed7aae2ae1ba172629774cd6b)
(br 169
(k 6 11 0x17d2c65dccb0659425f48f04e91e32d7519d1796245e431c9d60cbb9e619b2fc142cb9de19721c65c9d67d57065d1f6156b0c2850b3a888177614911724eaaea382fac18beb2e758d497d5a543)
(k 7 10 0x1791834fc5d418ad7a8637e286d58758c760d3f2e40b35ad830b351c2f6312f696b0bedf8658c48ce17b6fc65bda5ada90eb2dd433fc5d4f6813a798dd65c670ba9576bd9f09d1a52f21222e49d55d4719719717f625af2d209b0382f4dd7b42accf50d7d)))
(br 117
(br 161
(k 6 9 0x1a72e46440cf30d115f433d1b60c2142cc368b993233467a220b2b2eb99967f85e4d304a99d18a375975cd53)
(br 159
(k 4 7 0xc1857c235830d35bcb719e16665c34d6f27d11)
(k 7 10 0xaf827c18a63b4ec09e61e60bcade4fa220ef13ecd84f84f91e698674bc93e5faaea984a8d599e24c31cbf861aeab98508b3175126678bf8853756506312619e24dab1775cc33d6546c30c65c93030ca133cf30bcb4666c33c8d186af85f86289333d5355d371531fe19e06191e5098e13ea98bc9fe8886fcc726e0cd3bc37acb865dbd67c9f17936e5d46299ea9aae16632e5cc65d656a41a91359730219e5c867a6e54ca13cd4b)))
(br 114
(k 6 9 0x46c639c32f61ab16acf855af61375ad333dc286558a196e30cfb02f4ab0479565a99f2f68889fad622e33c18ebc8479794dcc355cef)
(br 110
(k 7 11 0x28c60cd39660bf9868fa964fc4fc65aea5ac19b1acaf0af6f42ea8f8bd67c0e22ccaf5a42fa32e518b98fecf8315bf15e11a2f5bd5ec6942adb708d2bc62ad265a8602f4cb17b2e6599fe54d4315326eb59ee0b332c0cfb2e4fa86888a19565bc186cf8618c4aca0bd5f5bd5ec336cb9832cab485ed6551c22cd4a967f83fd9d143166c8860d692ae31233ec2c02458cb947266d4835e4d8c8b3ea1afaa9855d6510a2ce2ccbd4dcf3)
(br 119
(k 7 11 0x3354c4f815e269861372d22693e4a8674b19794448d04f88d17cbd0b916b13317c23e9985d5336bcbb8eaa98a994727eb78658bd15751d7d34c55c9f9370ff27e4dc6d0468b597a9b8a393711a36b6e13e26e2489b972ba99e17d19728e2d208f93e30d976153354c17530d534dd571375accd)
(k 7 12 0x2e40b35edaf2d217aa59473fc19e5ea6e0cb6a419e32e8fb5219aa612a0c521c59ad21a952c9baee1375dc4d1331664dcd289baae5e93e13347c4dc4589bace5e9860c714b0cd650c908728eb794f19ea9853c8f92a618dd84daf229650c8727c2acb38c506293e488a9936368688c30cf26cbd0a797711447cc314330218c9f274d3))))))
(br 72
(br 121
(k 6 9 0x7642ca9bb0a07133c2f4b33442365089b972059aea7398a13a0e75d4c5374eb0bd09d099314e70baaee5a4d131c05c8ae2fad297a4b81c4bd18a6783564f8cf22c2f5a92de28651d7d374d3)
(br 161
(k 6 8 0xa98dd2d20dd334ff1f627e27e699ce2fe17f6cd7d09d1110e75d57d0cf46d83066a2218ab28629ce7f8356beb2e2e639d8354ceb)
(br 141
(k 7 8 0x4fc4fcff3344fcd305e96a2ec30a388873fccf1110b334c2cca593f3fc1664fd893ece114702859d57c2f650aea6789f9f67286985fd9d1ab306c299a177614cf0698cf6dc2cdab306c085ccb718619a30d7703959d284cf4dceb)
(k 7 11 0x19d51c072942af8394a118a739d69b830c5b9752de0c3285a73ac1ba34c729ce2ae69ceb54c674b680cd5d4c73ada70ce99a1ba3357f3fd4b0374b36ac668738ef3945fcd351c1665b85dca13bc284e70eb1ce5c81a65b8cf3ad6f0cd11e1ba3acb30eb59cff4fd11))))
(br 102
(br 136
(k 6 10 0xdd3845c82488d13f1664e830c790c68f2469ba7f833a3893a30a27ee489f96f23654c615e113f724612846140c5c92e4eb)
(k 7 12 0x6e86e93e236bb86e83ad572dc3acb586ea866586355713f1ba3c9e12d242b8a051d772d2778cb8a9a96758b755c6346582e62493e1d661b922fe70d6906598aa9a8638631cab82bd7730a50c9b93f63413f3ac4913a0e5124797e47443ac9d02cce11d64e8e20c6966708e513f3ac497251b6741d6a983ad572dc5dc7f8e51d68d83fc65df93c2a585ecff1533ad4332d75))
(br 114
(br 192
(k 5 7 0x1bf54cbe84dd572dc31c284cf13f3ec7b867867a7e75a362a66fc236ce98528446c5e55751ccb)
(br 228
(k 7 10 0xaf892ce83ad77296b9827e4c9ce132b9a862862866242a699aead58a18a1aeab9846d4b28e50d9d32c4fc254eb1a213a1d45b96a04d13a758c717d33ca10a105aa2e6989f9de2a65f4e71e45f427e509ce19e4fcef09d14b2865a84a86518513431c9d284eb12454c2f2b79536fc5b97d0c511)
(br 240
(k 7 11 0x1d603ea22408c293a5a83ac6156546c50ccb13f04eb127596e5c85b88899e1ce0ca67899aee614cb28409b9d6ab96e19e19eab86789530ab2a36165614266c287598574ca12f228e5986ea86658508b306798328675a36322a9859da55bd1112455cec839cb70c2aae594cb5d44fc1ce5b9ba4c82d4d31ce153284ef44479)
(k 7 10 0x4fc32c598dd4cc236ce91157c16e7386597227e1de44ccf2d5750b715f30a5993f0618f713739cb73749901ce4796e285110c899d3aca18c29911bd5e4cb54c9b81322488888d204b50ba99e50860ceb2751b077a2216eab86146157932d5326e0ba942678ba9f63dd1b1e5f9))))
(br 78
(br 117
(br 192
(k 6 8 0x3065b8b91110c55d57d0a78ee2ee658cf9e6a987083bd531fe658598a10c9754f352c1422646e85b8c7324f31773563851b4dc3fc192d598346d3f)
(br 180
(k 5 8 0xc8aae4449530a0ff50d9d1332ce2cc54d433742dc70850ce1124c5)
(k 7 13 0x18571450d9d3842ae4fca1b3a648a18635d9264c50bda860c51536ad4339c26ec2991032ede9d9254c91c23758955c1bac8a2217b50c614428c2b8a30ac4aae0b950ce722230bc20a1c22ce832ce11c4286ea8628764c530ae289a286ce93219d385110659c2374624ba8c2a116745d0ce9c233a6ea22188049b567396eab86582f2dfb7a88a962229f8ce9892f20798dd39d7d1733fc5f55365c19d314e760d43125c9)))
(k 7 11 0x614222a393f1de70818aa985ea8e4b8709664fce706fd4727e88861830d1f166888cb39cdd31c614b4824975185264c50ce98a7085d8649e60993142bcb30a722e22c2657d2a6a19966e9ee17a314598be8df9a952c0e731c39d5725c59a8ebb83bd6f2369f84fd9d17d4440f327cbbade222be8c297d54c791531475f5813740e73159d05bc8db3a708e20dd3848519d17a375115a4d3))
(br 117
(k 7 11 0x1112e42364f89b9165088d88b32c698698598b91fe5bd3f2ae2ee30a184b4a7e8d8a9a867084086059d08d8d355cceb0a0bf91e3fccb764990a10813e2784cb302ba98a11b55c46c76543594236ab8ce99619d32c3172410a624ceaca55c658c20b9126798cb604c9)
(k 7 12 0x889c93025a46a4a39370a99ee46d692cc24c2e51b18e678578c5172698284628c309f12a5c8314a112a2f51311f1962545e9fe1261721e4f331ccf08913f302e89a676823ccf13f34c0c322cba8d333cf30cf32cef0778ff1a68882ccff2a62a669a860c36949f82483dd851e459488ad2598c48628899422bd9d15f0a18f615cff444cf46ce1)))))))
(br 180
(br 102
(k 7 13 0x3dd6f09fa22166a18a1ae27f8ce8244ff444654b58fb355851110fa2ae7cafa70850c2accb3dc2d6c281b523511286c68a1aea689fe6e85782a623d4b32d750c11aab58cd9770a39f62d6479aa026d9d23c8fa66266b6831e33663d9d615335d55318f31ab78a787a5854cd7d55cef0beaae031e60a66a9aae27e31e99a22c281fe5cd4332c286da9850a9a66ce8229c2888b78baaa65f5575c4eb)
(br 96
(br 190
(k 6 8 0x4a8286738e236e4cc592f433a2f49d70455c9d8baa8613a6944ccd2b82f48c0c0a2287c8951aa0999a64e9d60c5143254c293a30a7046d39c61)
(k 7 13 0xd54cc079a66a99a6354b5034c6a96a5e88d839c799934cd530999a618581039c73d8f54d337049d6741aa36a3889d0ce93a22bd26e834c6a96a12a688a786dd97624705a52b43440af7b4d12b4354344da84495ee09a12f59d0d508a0a58d56959d1d3136de9a26eaca30a0f91666899d2b454c10ee09fe28654c751aa6eaea1f61341aad1b3a09a073aa699a22c28685a50d31aa5a97a05e9f659c3559d68422255de70b32bd913456d))
(br 90
(br 182
(k 5 8 0x799a606948f3ccd32f42765fc6754b3ccd1057a8e1a26380af70d8f23c59d9734c17ace8c73bcd5)
(br 198
(k 7 11 0x46dd50ef11b3842e4595e911433c2ccf31de4f8498f318e6a9a21021de27cd102ee57a868d9c21fe3bc33a578cb3ccd55c446cf90a59fe1c27b88d9d64683e4d3088ade3fc27e50da318f53d1b38411e778a193b3ccd52742363542de449a67981e64898e3fc4cd6f3bcbd)
(k 7 9 0x19b32ec48e0b4a1f2765951710b73441a2da9f2ba8c48d50224f334c112799aac297a11b34c46ce1079a666a846ce11aa468112799aa5e87793332e1a63549d5d452c33c6aa861aa7c8286a99ee6888d0ca96b3ccbd5959d)))
(br 190
(k 7 11 0x67ceb1a6a18a1a2e1a618abf86aa36018a3087d20464c9b39cd31d6a1a9e2ea1aa7786a9e62ae50cba9d60599ce628568dd3cc2ea738bd1ba659ee33a1aa47c6e8fa2b62aea78314610e09ce3ea86408c795b19b50c9b0355e955d8534d33)
(br 198
(k 7 12 0xeb23e4ec46d430a19a63dd6b14345c1aaea8f89753b2b8a9e171314c4862b3a17a0ceae2659c23748517117a8885c4ea9a629e754c735433a3141e639cc5355710699aa7c8738d52f4298142deab8798ff2363554b27e4ec2deab87b9e646c29e4ccd313331cd50a418a70cb7869a7eb586d5891aaa78c494b4cc457a459c1867586756f34c4fcc738439c698eb31413339c314f32361ce29e4ccf370c4cd6f34c53cc735461)
(k 6 8 0x1aa171354610a9a662666ab3a2661b43e8f93743547a4dd11b0c50f31ba1a66aa66a9846cc51333546167585))))))
(br 186
(br 96
(br 104
(k 6 10 0x5e53705c8998be73b260c3326798a993739c8b0a1aa67c811664d4b27edab3a2a63523bc6a87d8da31256a961ce9fada09b98627cef3344cc54c4ddb51aa598a794b27e8f8cf95350cdd)
(br 114
(k 7 12 0x3826d42ac598fb14b5e56d16d0558c311409994a63b3ab18d78b5b3a9b8c203104908a174916741661c8455b4b5073a6e14b54ccb28602e8f224b3a296b6af25682b57d2da1961fcbd865a66186778579730b71862e46aaae7d8c21862ae0ca296479d6a9af2668998b596650cdd)
(br 194
(k 7 11 0xeb3521a6cd8bc81d622aa6698d552c9f8508ef08939d3706ab362cc66d1f1331f6a58b586a9f69fada0cb09f47c58455d5352c9f8998114a130d373bc2663ec4cdc973452c9baf27599a0dc8da7ac8b19a33a4e8a99370a9a6647c6d264dd)
(k 7 11 0x1922942f226677aa6354cd0a1a663da166b59326e839c508184e73141973ac9f50d4f0778e70ef0043bc4dce71e4374569a6e686113299afa08faa65854316b4fc33a6795a0e71a63554f039c9d1843ac2b4e7735435f42846753f5b40c347c2e4af3bc5e429e29e4e8b973454d7955ceb334f9))))
(br 102
(br 72
(k 6 9 0x3ac72819e7fa968f97346c47c54c5f4f95cd4307c93a177394fb1771f277814f704f916a568a196e75aae0d389f0ed4fceb614142654eb39511)
(br 60
(br 240
(k 5 8 0x6a830c5b9d63bccb0ca9d6888f90af054ceb52ccb23e44585)
(br 252
(k 6 11 0x32d530a7aae0a1aee8d9da7d8658689ba7f82dcbb88d93730c32c53d7954ce50ab98a17763c0c31a58d55dcd0a9a864dd9d5c415352ccb6141432b5573e4eb137056857b3a698142eca9619e9b9866a83fd4b32cef)
(k 7 11 0x614976bccb3bc30a888cb3ad530a99d63e4688659caa1888877b1a222bd8eb4fc3bc30aab9d69b85e5531711ba7f85dd1b0b09a755ce53ec33c2a6a59963521ca6160d0e57c41f2568c28f92d59d354ef0679370b886930c6795a26e5baae0ff2a6a5846c7f9772a6b88e550ccb04faa6382a58769774fd113ae11)))
(br 48
(k 7 10 0x16b26e4fcd5196778294d1137614ed069b1a5ec3bc7d8f74cce50286bb9f61967f9da0a10d5224fb065b3e5ecf73940f93241868f91233a394c29426a8a9818ea994aa599677bf20591115dced11f196778f9029467942c7911395e1)
(k 7 10 0x35ead9963dc32c5d9d6a98284e5089142c28779a29b83551f2229f8508759f23442dc2bcfb1d672a8614327eea85e50089d1c465489674176d793f0891429bb0a1961965c867876aee0ed16d531aa509ca17219554cbb8d52848883bd1f3e41aa5088908906a9422c823e8d942bbb1e4458578449))))
(br 114
(br 161
(k 7 10 0xad39c1d6618674569d667a361b95e47244eb3a1ce31e5cceb3b43acdd54c1a3724bcb3a1862ca193392568dd39daf635610c69ce29e3b4eb06a54f39c31ea79a615a67853ce71d62ca382a79a633e112445dca781326e9cec7832a73b1e53c1aa7399ebd82b46e9cec6829e618d319e738bb98f32ceb7257d)
(br 159
(k 6 9 0x1ce3028d85accf075b3acd989031d831762cd372c273a2203ece72b58d07d9ceb68654c70ef1f61e4b5674d5)
(br 155
(k 7 13 0x2a6639ce30ceb0509d66785a85a91e18605995e619323440b33748b05998ec994a284e70cf0cf2ec56cd497d30cef4440ad0bc8ab44d9b2ee5099e8d86e86eb1a1ba63853cc7584375570c3068cc339d61133186ab9d65b8c68b58679867786345dab633c07d6f4d3a665acb339cd5)
(k 7 12 0x1d660c196354d2b4e09134e63ddf38abe9ce1aaaf80c311ec794f09d14a5f9ce14f31c5f4c33ad110599ce6a82f2674ad0e70b1b0a479da375af2fa65aa634e1f2b085e4cf54c326528dd0619d6d39610bb9dea9a2222e69c30d6104cca10eb5e4ef0759575e4cf54ccb0ce94f33c674ef0569867d9aa0931652f2509d518e0a13b468cad634cf1f618d33cf746d4b))))
(br 118
(k 6 9 0x628448796d43ac11664cc752c2268d93f079aae28488a6e678674d79d611f32d4b05dc9f46d3f34d85032d9d764d48674736091244e85dca99963cbf214b196196649d6326324d360571)
(k 7 12 0x44c5c4c7030a360c27b9a219e699e604b8cf354c713f34cef00e21b4c9605710310b960424ccf3e4eb03bc613246a83ccd50678ef354790c96057109f99e354f907c90227e778d534423c604bc9921922867c9a626627e31cef3549d6740c98ef354795c452c6a9f207c8f2422489e612222c32d931f2779a20f934c24c25cc70f930a799aa4eb1a1e62e43ccd50b089a2849f9f204fcc73bcd56156d)))))
(br 198
(br 102
(br 72
(k 7 11 0x5132a344c303ed9155cf90ab96e36a8d82ee308d10ef11b3ecf955cad7644dc5b82f4fb1ca3ac2ae75a6e1fe38472a968d9436741d68d8b713e05ba76728bd30d6109f0b5a7e374ff1330a19064ccc302e4ed4fd853ad11)
(br 228
(k 7 11 0x55cf92b4710674bc9f238845c768ba5c93a33a30a394d52841aa2d413a5e9dace86a8b55848902ae569f23887687693b0ef4dd850fb394a108d97a1da5a995224490d50569d62e49d06aac215ece91233a5dc6a9420ef1d69b8768fb4fd851a204e9de6a9f230865850ceb4440ef274c31aa9d88d82d4569de6a9f20888ba1861fe4f8a2569a20fb3540639426a9f69f87b85dd9d3bd3761479)
(br 240
(k 7 11 0x7788883ec47d6b3bcd56141421aa44b2a3b4e50d50a59f68d9f228617952ca186a942c78afa761333ad11011f30cad3bcd52367c832d610b088fad6779aa0ed0769729d9d688b0a3c85686a9116f46544ccad1431f6dabb211b2b43556122427eb0850a221333bcd56140af3bcd53e461)
(br 252
(k 7 13 0x28633a39afaa361de0ef0c59d2bc1fe46d4b03dd9d5dc3fceb50ccb05b8ad3ad5709f84e8d275a2239a2dc15e779aa1d68d9f21aa1de9b89f8fb1ee8d87c8d51af2be3ec32cef30d613944445a88504f8d2569a211b6743e561057ad6112284fb35585033d433fc674ed1573bc022bb2225bf58411166dd5274eb1a20b599b2ee779aac282b4284d53bc1aa9f9f626e27e8d82b444986b09d67288d85ac2bd613bcd53e461)
(k 7 12 0x1de1dece83fc8da9607bb3abb8bb9d6a199619e26e6ac2e4d323675aae04fc832be4cde93ad111a90b5b3a166b6bd20d295a675d91842364dd9d3b4745793944dc55cb70eb46c1362bc15e6195a779aa7c8444b906ea221baa19fe4dc2bc7f8f746cd111b1aa0d547c3b5114fc5846aa761612dc7b8ef4dd85)))))
(br 114
(br 192
(k 7 10 0x39c2cc57db51952d6b08b3ade888284cf0cf3ac7da360778eb4456f2fa1720c33ac77a221793ac7d8bc8fb39cb707588e2cccb5853b0ef0d1986758244c32ae18657c68d573acb70619d63dd1b0b38b51e4488244ad0dd2642ccd139c67430d793bd114dc33c17923c59ac265819ebcb7e0af33c8bb261de45a2218617957ccf46d4b)
(br 72
(k 7 12 0xc33ad3b0679a731cb0a9611e3bc23c6ea2619e30ceb4dc0fb3acc30e734c16673a6e1ce9f89baae5b82b4d30dd15a6257d05ad891ce698c30579ce2cccf09f9a633cb70e70e730c04db5e739866e932b0a8615a0ed15a57ccf0c73ec7b97a19e52c33d435943ec758cf55d1b1a31675ac9f8284ed52c33c9f8a1a2e698a184e8c76fc50da3061a86ca9333ac1ba34c67861ac2a1819e478b5966568a14dce704cbf22964fcce91e0cf2aca13bd11)
(br 228
(br 48
(k 7 11 0x1f6284b68da28658430c6a8a163c50ccb08daf22842853f0a10c33bd370619d6a1a220bba22355370fb4fc0bcb1ebbafa27eb0a867395a17726463d891b567423ca18758cf285113b4444354a10af11e7c423d6167446c39c61a6e2229daf217d27e73839cd308f30ceb50c9d)
(br 60
(k 7 10 0x1424dcbf9aa58419e6a96150c1611aaf8a8617952c2eef8a8665826c4e9aa50b1e0d504cac2a19ce2c22ee5fd4332d9d00fb57cc3584b701324e9ceb099606d3bcd54ec57c9f8bca9619e4fc8b9a62ee2964ecc33ac0c34dd790d5284ef06187e5dc374730a14fc132b084cd8f5f54339d11)
(k 7 12 0x27450c8d85d6241ce46cbea865682f48909d972224c30cb0812dce758415e4fca599e0a1674ef1ce17a39c9d9f66a8286538bc97a04d5e49d05b95a5a9021660cf3ad43225110d52c2142a181aa9fa86ea82dd6105699e3dd1b0b31f66a84fcfb07c5895f42656104e9326a9cea1b1e0e72dc2c27399605a8da7d9aa9d815a3e4b52045088d89d0af2b446ced224584274d52864cb3a2ee0a133d130991e533a509ce2f227e478bc8ed284ef44449)))
(br 60
(br 252
(k 7 10 0xda93f0daa96ab84eca19ce1432b4fb061a767781f25687dabef08a1ba2da9aa2be2ee5e47b99e4fc30c67a868d85e4ef07d9ce9f864c9f95a3754305d9de1ce5ed4327ed7873889a7eaf832c6a91a374166bd9832f256a96b0855c584c31d65b8166438b5936738ef354186758f746c14259cad16119d5acbb867af2738c18bb0cf30cef44537)
(br 240
(k 7 13 0x9f89f89fb8666d43077986a5856817b6bc3dd671a4ad7643b44eb0a18650c599ba15a08d8d256bb21666ebc64c81372b55771455cd516f4453308d93213a6ab420ad44455c27661ac218e889d611117f6bca12f213b5acb339c0e72b4d53ed5f)
(br 208
(k 4 5 0x19d1aa3b455c6591b09d35499)
(br 212
(k 4 5 0x8d88d90aec88db3a1de26e5fc33d4339cd5)
(br 232
(k 7 10 0x4cc8d3544ccad2ce2ce50e290a1932143265c5143354690eb2ee6142feec8c9ac2f18a1b6eb288d94314326450d3306889d96a4689d57d9d09f8739ba4c86e93a1435dc3aca5875a86f182ce67a6e4ec3ad436dc5bd332b42f25698513f26657d9d2d511)
(k 6 10 0xb309d166f38cea6e1116f5790d7c0e2cad288d88db065dcbe8be9a51b4166568dd0ad1bad299d265e317d0b3b2e1baa1b8a16659c3754369444cd38a1a360c319eb5a6eceb6e29e2d6d3888a6e2ae4457d4cdd9))))))
(br 48
(br 252
(k 7 11 0xce9430ad3ec296ab98e05099d286738509de0bb2d6468ad3ecd569c322ce86aaae0a12ce5685dd9d2f273860cab0cf30cef445370285112be678619430bba229f9d62ca7da3609d2d456c9f83ece73acad03540291a5a89d06d2be08a354192b4890d513a11a27417939ceb2b40526561)
(k 7 14 0x11b52c2dc8d9f659c5dc9fa861c534a568275fd12a1373ac34d3f2b5d904e84ec73972569a615a6587795b2ee6191226e1da9fb0a15a2c24484e89507da9634a2c22da7e56bb2f19320b70fb39d3f11333c1f678d612de4687c93a578584bc8fb6d4306c2b8aaf81cebb91216e34e5bc9b95a50c889d63e533))
(k 7 13 0x2967e417e39c8957c50c50cb09117e408995a679022224495e57c50d332d4113284cf08db12142889127681ba5e8354f91ba26ef895a408b08ad0e735446c39cd57c48891222213339c7d9aa50b2a0f92b43e561033dbd624a15e432c59c4dd7722439c39cc70e734d3f16d1432b446cfb1ee598738f737499))))))
(k 6 9 0x3564fccf3b47084dc244bd3ccf713b2ae4442ae3cc932226781eea5ae2659d61f22b45dc37e64d4b27ed398e0f94ec3ad3f5bc3e43ccbd584d3)))
(br 192
(br 114
(k 7 11 0x13b132569b516b2ce6e860859dd929e5e4ad0ad46c1666d4e08e8af2568dd445bd09fa3614746ded0993da8885accabda6e9bd051cc726e4448dba21a146c2a6659324e8bc82648d15f51cd5bf213a375c95859d6141f6c88255c553c7246747d98e1f6cfac20c145d5708db2a36a0cf44c61b5ea7a6e1d633e8143eda332ab09574ed7d)
(br 96
(br 190
(k 7 12 0x2667584c84ccc894f31d5713313753cf339c1d639c6139a568998d31ce4e8314a99ce1ce6f5571673cc3ac778ab9bd39d4f073aae7db823aa15753c9d84ba6ee681acef1a53aa12a798c9aae7382cce0b4a6e9325e839d532ae0c32741e8e7075a9e67a6e15734c39c6151cf9)
(k 7 11 0x758e714b26613b3ac47c758418e2315c934c22e5adc939c9d17913773416b5e55317933ab08618cb13b26cf334c16b7b42757909baaede8ab96b2c2e6b927397a0b589da2e0f74dca9a6624839c6d37a22e26eb593ae4b9a2d611f196249c92742d624b4a4c9ba18925433c739f214f624d10d307cac22f234537276778ab8c717b16155d3b39c4dc53d891ce0af53cbc9e6de97a34a34aee9bd37565))
(k 7 12 0xa797f3da32a53d8904a9a63ad570d14441893dc584679a67997a1116f4e08bd3b41f2698b09c21111967591a0991e66997a2964fce682845e996f6834cd393f31c34d534442dc7f87593318a2844c96b0eb44434cf354d9d3b585)))
(br 190
(br 96
(k 6 8 0x658e751c17955d6d2f439cdd147030ce755d430a1af61f61ba4c863af2abc4a5782bca393b3ec5bcabaf228ea7bc614f55db7)
(k 7 12 0x528dd55c29e5e55778c17939c9d8bca8eabb6e0ec95a3499d0e733aa18758a79ce88a661b93b229ee88e88a7ac25baae2c23564ccdc8675e9744b095a1ba1bae8932a1839d372761d61ba73a86888264bb96307d8b64ec9bb561d61c253cfb2dd57029eab95e3829995a18629e69932a18a194f0704ad39d334461124450c22550d7b2bc5bc29ea1af6f18a7837273b1e14f39d7b07593635439ccb64d434cdc9))
(br 194
(k 6 10 0x4fcd50b51aa9b84c8c118e0dd3053706096a1f666866b3a1333ed6d3555713334e4fc4ccd502c647b6e2f4ef4dd1114b11351c2f53f46c5ac27e51cd09f6b6839cbbaf214b5e5b767561)
(br 182
(k 7 10 0x28e3762eec99a752c5dc4cd933541dea393b5bc0e74fcd55ac2b43ec910569a6f088f0609f6182b7972067aee19ed3a960c16841a6b7aeea398e0ce9a11e5f93c218644cc1355571572f605dd473ecbd4fc60d4b46c654644645a32f60d54fd8f3ec2764fd8f67561)
(k 7 12 0xdb855dc10bcb7e63ca78f2fc850d7b0d3286ab8a18b397955c8309b99e19e50c492bde1029edb8721a22890626e579822de6dc2aeb59220a20a25798217955c63d4b7e59d0bc8af2b46082d4891ed2644eca1922ce97a16a36e264ad04904195ada82b4cf1e5f91d904ddd92b47905699e15a758922221a650c50c832b5bd3daf087589916e50c31d11244ed018e568f2305bd16b674dd))))))))))))
(br 174
(br 144
(br 161
(br 169
(br 117
(k 7 12 0x4c86a4cf0738d4b566749f61c32e6c83054f39d9107398ab4a8e0c565466865b2217365cb786786994609d5c4c12a5a91870e76bd8906ad4f19edeaf27681693046682659711e69865d872e66593ecf8c48cd04b9323da67dcd05ccb16a4c4aea65ade2ea2650f0cb9ce316047b2ec5b125d4f533d7d065b0e2e61bc47ade53c4ec60c9943c5cce18630d32e6cb89d91e19f6251517519721eb9bb25a49f0d933cc9)
(br 115
(k 6 8 0x5d4b88ed0ab1daa786259b14732ec88312e6b2ebe8305711835d434c1864a982beb5e678608d90d798d1af65d7d2d6c49ba0cf34c17d184d30b52eccb0f719734cdb85d983067976cbb16176629aa1a951cb597d30569)
(br 123
(k 6 10 0xd33d59b04a8c92e40c92e5a919d0fac49aa8a81663e9bd6441f4b597d624dd0cb1720beb3e304b90c113e33cf534c51c36e51862996ca96d0bd06490e658fa09f304f53743d42ec3d4cf62c192698bb0cf32cc535569)
(k 7 11 0xd7a3e2f2ab85acd33d434cba9aa678c59830d332432e69afa0cb34cb48b98dd0d35a51f061cd9454b4ade53832ecf96934c204dd1da4f813625c4198245826cc10c11b241b5608e92e60b860c112e45b3605c8d397a3521ea45bb24785c85c97a3d5ad62c10eb897905a9eabeb2e5acd333cf3))))
(br 163
(br 117
(k 7 11 0x61cb0867b160c118b2c26993e33c19233c4198209d93e5bb0e31b862ea0fa3d4f718b13b60d61061cc12fa585690bd3249d04f8634ec2fa4ed793527a972d681822641327aafe4fafa09f3650d0cf0b127cb965c1835854f0b9099172be85b8cb4357f0b933ce7)
(br 119
(k 7 12 0x34d1f2e5a91a917119218b5c40672c57d1d35c4a90cb15e64b52d78648be8c90d522a30e3c97d2e5a917d3a6bcb426085581ea47d8b6a4b90ab0b9684c90ab18b2e42ae5cb42bc99e15e2ac5189d91534c13b30461c4e8ab675ad0ab3556f0cab0e0e765583584182354af073b46355a15f569)
(br 115
(k 7 11 0x6786799615e33cb311f1ba1aa679b23160bf9665f4d52c2b485f4d533cd3034ce0b525c85c9b218a5ecc39a10f55c56905c4952fe698352d7afe5986982e5a10846a4f299d1ba448d097a55b160d5b06d7969584374d7862cc1b5e6788c81661acd31bda92d23757f5f4c1)
(br 123
(k 7 10 0xb10cf3640b132d951a13220d9655612041b2598648b71612c4cb274dd012e3c93623d8719e33a33ca306797d0b6cd8478b515e3758718701d95e2e5ad18723c6a4b49a24b9966a8678126609aa27ca7b0e09f5f57f08b0b58ea6c82e4d53d427d3b62cd3)
(k 7 10 0x1826e8698bf9611875bcb70dd1a6578374c10b933462cd36b48d02acdd304374cd0970dd2bc679a65886e8cb0685c35ecb304b96623e23cd329c03ea2ad497222a374c90c19873228a85e9826c8ab8f50b790e2deddb3ab495e0971a65786bc6995eb48d933cd5)))))
(br 181
(br 180
(k 7 11 0x33c698304af16e7d8be8b78cf1612de5b9ba2de2de5b86999e6a9ee3163166e8cf8c58609a23556f4ec62d7317f0af33eb085599b04e8ab6fd8919f0df95ebf9aac58655890c13440c12bd873556f674f30a319a0c3354c10d50ab3123561f10c0cb6fd9f19a0ab304d517c2e64ecd51ec47c3d56f33cef0dfb422c2c191f1891aa0cf0d52bdbf21ec586a4d50cf3057d65c312868c1b160d562c354355c72bd7d5fce7)
(br 208
(br 196
(k 5 6 0x62d912fa2fa2de8f86a57d3d5e319b1f618233cef17d17d61ce771c0d51eab790d61d9d)
(br 212
(k 7 11 0x2e65c9aa79835418a6aae65c9de0af3ccd913b06ab0e8f87399f0d51ee17273a3e5bc2ac1aa4299d32418a3d4d52e4ef81433ebe8c3adeba9820b90af3546c9e60d38f60a924db347ce72cc39c354878e70e771d9119d66ccf)
(k 7 9 0x5b4c10609ce26839c4c9825b4f506ab3a10a3340ef674d56548ebb26483dc73a1a1e613273b1623ab782cc608cf3cc304679ce6a8738678b969c19e5ca1a1e617273b16ec839d870879aad38798cf0b90b965cc39cec58675870d56456f724d9)))
(k 7 12 0x1a70d9312c186b4beb522fac4b2e1b23d2087986355953259119d0b798b2eac88e3b4aca96d0e6afa7ab1208697d316df86a862d95435971fb316c1b12de9ba312364624b082c423e438b7325a93126a9ee1893642ac352f8b0e6a86a9892fa0d547c6fcaf0579b2b7b229d86182ac34c9d62c30e6cac2c48325a9336644d567435a65cbf95eb99e601aab99625cb521aa0b7956688d5675893bd15)))
(br 157
(br 180
(k 7 10 0x31a62419a366cab5e67d8358430eca9890354c50ef0f3354af6540ceb5e57b2ac49921ba1eecf8816856f0ef0f3126d985ccd51a63bc2deca8b6b12799920e730439c689e6d0b161a15bc60c6858768c61d8b0cf96f3046ab5219f04f99b00982bc8c18b395e0f767d8b5857d)
(br 117
(k 7 10 0xc382dd7960c27c1a96857305bb0ebda1e86864417616e47992d7b06b0860c72c6244c8324b1305a127d9f18743c32cb99833bd7d08e8f61a92744799235e342312be85bb5e4e82dcfb02dd7d3edcb35e60b5616e3642dccb0bb324f70c4b5e1c5475a161d6f)
(br 110
(k 6 9 0x608d50c1684b082146a961655d904f9922c25b9b210d2a432c39c6f1971ce1bc2ad912a57d055857a1a0e7434890bb1ce6c8ce21e3649b2dc1e60fa0b0b5e2695e7bb2a0ab6856d32589)
(k 7 12 0xc3ade6c9e61321b286816d364812658b04c9a6be9ce0c9644cd8324b78325ed65da95f4364d983656f23a6486a857b2e1e6b7afac487b827cb78d31b25c9e60ed62cbe91d39c2fa624b695232434e3797274c5bc35258afacf9ded09820be8af172d4864b127b818261da15bc08f67d7d34c33a6485c8c96442fa498c9624d53cd15))))
(k 7 9 0x7596e10d3161aa16e60b4e73819e5cb4e0b933d8b0c135a69d6f3cda102e59717955c1825c9795cc6a433ceb067982699ea7985a82e4cf35458468454b523422fed7b12609cebe8364679d60d917d33cf50758ef5e5733cc126d98eab421825e57d39d83)))))
(br 121
(br 165
(br 176
(k 5 9 0x1856ad7d18960c19e64862cc130e7faa61af3e6699e11856ac62d7f0d3b56c18d48c2b561d6c099d61d47)
(br 191
(k 7 9 0xd5aee1d6c19fe0738d33046ab12060972d59736a57d0c0b4e053b56c5992060b16639da182754c09ab3fc60c5a4f19ea55c352bbb56beabe0b4ae2ce8bc83adad2eece9fe1817145e4c0b5a37a22a5a95f1155ed7162c0eb274608c0962354c769c039cc1705ab6a455d795f547)
(br 196
(br 169
(k 5 8 0x67b165e5d50cf28457c3047599e64837acfb165e57d0d79775e433c344c762cff)
(k 7 11 0x33cc11aabe833d8b0679823557d24c59cea86cb0218b305ab3fc24c768c904f8abbc2091684d7b56c598e126324d50605a11a1352d5b165e4c2afa179304ea98106a57931660b567fabe033d7d0c13fdc11370cf3fd9d59c0c13fcbeb7abc873d671837445f47fb7ac286bc6bdab31c65c688688344997449117d0d13fd1d0d51da5f437e59cd13fcf53041926a8c09b25786bcc70a70c923cd51bf2acd362d65))
(k 7 11 0xc58c9167365a11bd0cf0d91c44c9a6c083545f4d0982c5ad232e1a157c0cd685d95958b073b6233e65c4e8cd0992e25c982be9535e45dcc2819e39ddf6840af325ad3a20bd192365a96857708cb7a1de81dab5c58b06986594e6489f0768c920c1a621460992c599e0d599e3aca71967faa63d25c4d087abda0cd32462c7a8c599ab49aa232685d15959d))))
(br 163
(br 188
(br 186
(k 5 6 0x18571433a33daf0c11322ca5c9d6d68bd885b4e5bda1)
(br 176
(k 5 8 0x1870c16bcb4860862cc1834182c5a7630aab9721ee0d925c75b0e2d23ddad6043042ae5c9a661ccd)
(k 7 12 0xaf62d77074cd362d8525c2bc2ca5c857cb91ac389a66786f43984a85f58b1ac5098e1a639c9d3d416e4e99a0631651ce1cb420ef23e698b29a24c8cbae25c9820e28b36958b2fa5a41ee34c993ac2644d86689a0c59a6264b92545dc0d32d4e75f41d62c473bc6d68c5aca7a982bf8d08af0d13dc3dc5d0692e2156d09822e21f41712a4bd0d08fa6cb5235a7a8578d330e1a62e88533481019a46b5a5dcff1775bc264265ad1bd5c5532759d)))
(br 176
(br 89
(k 6 11 0x604c28aa356d28579cd0fa1aa4ab525c82a85cb4a09db162a6c3b5e16abbb52181375d93240e7694d7b56177694d79ee34a15e2dc66bb2171455a961cd902dcb90fa6c8579ba8c861db718730628c2d5c32bd69)
(br 197
(k 6 10 0x61400bba132d287588f98205e9a68f981455a92e461c61db30c3aeeee83047baee2eed49d9694c91850e219ad285c8cd76429c6886791523c3747d6a4d9017a4b8c134c17a4599e4d8739a537e5c82bc7d37519)
(k 7 12 0x30ed49aa5c85c5911a961cd9061c3eb525aaee2ee5fcc3861da9322328d292ab4819ac39b2c28614b5057982784ba9ab5fc18237866916c18354af18530432cc192ec38fa86d0d51b28a86c8b93ac0d4b2a579926e8fa068cf75dc6058525c2ee698d505eb566ca2a0b16ac3697533c8f6bc1876a4c902bd876a4d909106eba2c082f5f96551918135a1876dd955a59d)))
(br 191
(br 180
(k 5 7 0x1aa4b8c1b5e57c3447043d4b333a6ab8633a67d6f0c11c13557d)
(br 212
(k 7 13 0x34d7722a33a6e823473ba22c4c106686e9560e76bcc895f31d8b0eb0eb2c4bb9fe216b782c40c11bc5a9ced798b6ac1a6d897547d7d2a45f45e8374d51828f8759ad604187354af1b35d461d8b674c903ea2a69c3acff19d5bc1566e86aa2a1ce7597762cd90759421d65980e75f5db17ad783addb1152f58b058afae0b560c59d6b89ad6045c42fa5aaee3a25f51547cb9)
(k 7 12 0x6b58b0ec9b2ce91915f1852e43acff0705c91873648cbaa1b20f72acdd0f73adbf62d8118b1ba1bad783046985c9eed3815e5985f6fc3d45c9423358b0b919a64bb22fa1aa3245cb4a1ce54b9222a3743744c8b91653d4c146591)))
(br 194
(k 6 11 0x302316ab85acc0b160ceb42b5ade06699d61cc0b161651bc3d49969dd93648c86086a9720d529cd90668c12a462c579b28f9810ca9a13a280d8734ace832d8716f68439dd1172bab520cead6b788f9575f569)
(br 200
(k 7 13 0x1724edad1c139c62d652a61b24c88ab621b227437470d152bc0fa8a8dd4ec33c8a969594d5073966316b286e9650b49723d5710ff0cd3526ab428f9820b89aa54cbea3e0d5362e49d92840d57b4350cd3025edd962d5706a8a9654d08745810c591666bb206a8fa8a8ca85acd53d461ccd6845bdaf1950a9685c90274a13d466bb26c86e8b7a2a8c830e5ecd570ca9868d955bd696743746746eb022e434a5c828cd3aa642ca96a575)
(k 7 12 0x33a08abfe4edc90e492aab81ce9d9b23b20f5305c955dc10d53b219a6cb3ad08674594af8ceb0eec9921d961cab99d36433a6c85adb133a678dd465810c3a2a3044545dd7d1c50e7305a14ec1bae29b16046f45dce8b4a3b26f439c5bcd90bd9aa64b421a13a2e98e8c06bbb0ece83b4609625ec5dd9717d3b6744a99770b8b7a19e7b9ced7815e4d88f34c68b0e1d973409d5c5bd0be8a95c4c13d4b919d17d604c95d5a9))))))
(br 157
(br 196
(br 100
(k 7 12 0xaf374e689b8ff0dd5ad9109d1aace85acb7b962d65edbd0d28cb8d17156f6bc65c688c3ad6bb829cd52be1863ad6f0598afad66a95e2ab520dd5ac09d2bcdd0b415e2489a0579ba1686989a2a88a82bc9d374416545dcce83acff59c34d8b0bbb56b0b021660b70d52bcf737432e2ccff3ac7d036475ade5848f0eb3fd6d)
(br 108
(k 6 9 0x304b7830d6f0866bd370684585b327d9f1a157c9306a99562c9b82cd955bc375615ac2740c15bdaf4dc6bd612dc196608608cb3acff)
(k 7 11 0x688ff0d507a9aa588d107fb4212ab788eaca6085bc1a66ab16182b0ad61a27f8d2b481670fa7f97a1fe609d61820c12757d2a66980af2c57d0de2de5b93a15f13e60a6e6e8374f70d9a6e3fcc1344a905e87f9827583acbd09d304d303d45ad1d305850f52d6bb86556b0afb0a49a2a6a83fc2dc7fb5e5dcc134499)))
(br 176
(k 7 11 0x5c8c917737e1375ad6f17d5e4192bb9bf03ecaf192b5ade5e5e13041ba67459de16345dc758be982bc9a60beaee4b85ad773041ce60b7e30a33eb4b1a169654bbade2fabc9ee1ce2f22cd850c93745bceb05eb5e35eeb817ad787658b695c53245e41825c8c97257d5ddab)
(br 206
(br 100
(k 6 9 0x4cb022de30413aca96d0fa4cb423422ca684cd07f82a932e8b02ec8bb86a95e22a1a61aa57aeec585dcaf17762dd105790a0dd2bcd56545bc42c85182d0b522de6dc335a10d362c2bc8518235569)
(k 7 10 0x34c810c593a1ba40b8a7443fc32c68ade4dda10304668d2f49a10eb1a6334810d319a132d68b78d319ad093abc87f85bcaf0cd32ac593a35417ad496d08f3346fcb7b2a19a355ad20435440854c2e99a654a90668578b314e6ab1634bd237e1a27f819a7d9521e56f68569))
(br 181
(k 7 12 0xd90f48c96442c464b526a85bcb715e26e5bc850579926a9ba0b49aa578355693345ec6a4790d5274579b25982e5d908e9b209939cb97240e723ad0b92c88d087faf60f511d6cc57b425486b46191d18539c30a46bb230ee2b425c868577325a90b7b220af1a6538539de47d8b5a4c1)
(k 6 10 0x22a342608c59810c1644605d93246cc2bd810af0af34e5c93705c9820fb305c95bda136434c34d7722a0be9ea3349d0be93213e3ec39c6b0b73d4b6b425c982bc8698851aa1915bc6157d0539a62bd8b30569)))))
(br 155
(br 171
(k 7 12 0x16f2eaaf8bc8d916b2ca6844185ca3a2a657dab1bd3348b03594e2e4324a15d4cf05b93a334dd073833d970cf39c6f1da3242bed58bcb665bb5e17957c3b5652d6c28c595f0d113216e6c9ea1677643edc91655e4b90d9475a103faca2fe4f83663fb2e342b59de16b22c2f24585097928c5d065d7d54c316458a3595af07a8b5972e785f5530ed595af10ccf6f4c1)
(k 7 11 0xf5624c71fe0ff6745e45187fb565987f982bb86482f4674c4aca5982cace966668d93fc18ed597557ceb07693e6e839d970bc860589083675976f4f70deb161bd6241eac48c5b3a50b2e33abc9821af62cbcaea35e106675971751bf6f409b305756bd8b0c707ab12674c117d5d5776accf))
(k 6 10 0x11f1821895dd5f0ceb966f59b2d206257d34d1f17d27c35e639fec58325752fa1723241fe2fad7b56c499d3ac1828c8d90a7324dd0c499211f3056b5a5910d91d6034cc13d5895f579)))))
(br 106
(br 119
(k 7 12 0x38e47c9d8a3afe28e182b8834d47276c8aae04992e3053b0d323e1851a58b51d61069a8e039cd3305475fc25462ac21ea47c9dad6d49721a619a3b223e4eda91b41835853b25d5b0cd304c914b069ab61ea60a7606d3522766a47d13b4755b18264b120bbaae30a5841468e9335fdaf1a9116628314579460cb5fd33064ac269b3aa3830c8f0c36ec65830c7b0629a630cc15ac2b669834d5b30d574ed69)
(br 123
(br 163
(k 7 10 0x5f417ed4b161b20beb8e5cb525a58502fda324ca9833a5fb465185f8cf34d911650f535633a64b52ba833ac3aa619d54cab1af0b597e60d3b1a9674a30c29873142d2cab3a13b2e4648d962cd35845a45a53305a59d4ccab183346518408f51ce0d969c1b2d4b163a8479612dc68c15647b5e62d7d34d7f)
(k 7 12 0x33cab02d6e68956a4b9192624bb0b4b1617ead8d49895d53315353c195374655d93246c80b72bcb11825c816f5dd953742bcb7a2a2faad992d488a95b15b3d4ca834d5b3641a6ad869aee64b122fa5bc24c518d362d6905799217226468982172c2817e518d3324d29731ab5f57711d0c4992365a90c51825cab612a61462863469192d483fdcf33e5bcc6b2a30a6b4c68c12e5695853b))
(br 115
(br 180
(k 7 13 0x33a61434cc2aae12621a60c0792bcc70af23a3445a982e19662e23223a85996e5f4d35fc2bc638589820c5153452378bd6bcce9a6b0a8e1476145f460d5f19d51d7f1475854b18301627fb0660860d8b2ecb305797669957069b1a15e305835853b)
(br 108
(k 7 13 0x1a92660c3b42df861d9d6a46a58502bc2bc9b16e3781f5c330a8596631669b22a38608644bb8fa59a760d30d290b1e97059105dd8b6cc2e28ab86d4966a38a3a96bf84543eb521156a40fa614b34ed951712e56104ccaf0b9304bb05b9895dc608cf34d57)
(k 7 13 0x1f4b34ec276609ea0b34dc614d0a96378608b33fc11d52d851372968a926c485a8cf1825fc18525cd3182ab851d7730ab08b0985025d4726612e3e89987d1e45a9a62765d9662d66780de69a8e28eba8a397758406f2cda15acc16a4b9)))
(k 5 10 0xbaaa652c6981bab5a766585dcad9764cc31c65a8e060ad25da7619613a4cc65a8ebf9753fcf5))))
(br 101
(br 165
(k 5 9 0x18205c982be9535e454c5e57d6244343057d5a4e702f24996939c37ec39d6a98302758ef18539d8751d61)
(br 163
(br 176
(k 6 10 0xeb2d61d6099694e75fc3ac47ce761c3ac23e6bd9107396e335b35fc077b4ec08b497139db361c3bd6b34c2fab5833a87cd3b02758b89cec3aa615337419ebc9de2fe1795f58739da3)
(br 186
(k 6 11 0x19161d53075a1a3fc060b56bfafa6987790d2de5f53307358756c1ba40971645530cb9d63bc54cdd17f6745f58132435605d3143eb02758699332a673972d4869ceb067473b7675a661162dcd30d9b0e1fe6bd9b54d79)
(k 7 10 0xbc8be96f3bc5f45a4bcaa673834d970ff2fac083fd5361c39c3fd7b0a368c3bd3317d34d7f034da76cc5f41de3fd9b28c69b4621639d3361430e7f84cda72a67b83dc698d999f7b55b264455b10c3b4e54c39c8e89d84c9667abda192d898213369cb784c93354d9d6456b)))
(k 7 12 0x6e8eb0eb2e55f0e706bcd3ac673839c6246bcd3b56cfabe5bceb5d417e7b8e75ad5305d8c130a738ef0ad8dd3dc73a1a08f9ba7b8b4865d91624e71debe87b8b19deb786755b0b28e611f2cac88d4989615631466085d9667f86990b0609a632ea99ce1820b134d7d2de77aae18956c5bcdd17b17b2d6df8264bb1a6c68c2af27385ccb7ad216b305850499a218ab585e4cd5f55b3bc54c654beae617d5cc5f5792de60856d7334ceb5853b)))
(br 96
(br 176
(br 163
(k 7 10 0x5dc6f1712e46e8518559570bbb169d9a67784745e9532ac3524891d0892e4b30132e8a325a4910993ea2e252c23c59afe0d2358de2e20d24c9125c9a67389d9c31a61b23069d89d86c932e189a1834ec6c8c61832dc172474b31792657f39ceb)
(k 7 11 0x1b25cceb17d0b95e4e754c18960ce70be9ce34e5e4eb54d4b0bbada2e4624fb06486696eb782dd891922d6348b7ada7b9ba2d60c92ec13a64986668bb95b0955e4b5834a5f5776acad992699de1775ac186b5b7e1772dc6bc6eafad58348d91af6245b56960c0bec1a4c972bc9ce2fa2de1f6c199218332460cff0b79923067fbc6518bb95b3063862ee60c8f325bb16f047992f485e57d189324b1051b067fb4e2b60e760cff1835bcb73ad3b))
(br 171
(br 115
(k 7 11 0xa5834d3b2e428e754d30bb0a3baa18a23d3b34c9d13b2e58b0bf84cd9b6bc4658b2f26982e46bcbb91e69a76185624b4811e699ea04cb825ccd32e57952d7d0afa6619f57c316b5a6618b57cb5ae65d82ca2d6265e5624910cb9856251d0a11f62bebc97261a6e0cf09116b0c8afaa39ea0765c91e69833cf505f85f99d1ac50b12488b597d2e4bb09b99e2da2e48f30d53)
(k 6 10 0x17918e19d19d764cd09b99abc8244d1624276b48b6b126e82fd3b13b5b44ecb9364fb0d31860624a130ccf5ac17d31c5c89f34d471370b93442f2f18588b493e13e5e47d8bb91ebe93a2e4d34ecef))
(br 157
(k 7 11 0x19223e34c5bcb716f0644c35bcab2bcdd0b79862bc1725597e6c83ecd93fc2ac688578b1ade378b70559365f8648319560bd28cb73642fcd33dc2c65589b986192186b499a0ab62c3ed7d34cef08f9562ec57cb313730c47c4dcdd047d8b2745c9370bde90c8b42322625370bb05c976598d362dcf06993a15634d7d26e58818a558bb1cc2e4b485cd69314b33fce7)
(k 7 15 0x17e34cf71910b4b16645c911f1fecb9ce0cf39c2e65d8d91ce7fa6e0669a93b4ff0beafe33c1567a9ba18b6842e25cb4a61c0d497e2ad0d1422cdc70d35943d59d644d93dc2ca518172678b29567a9a677830a628b498e598c8831c6e966e0afa37aa986981a65cb7e6c91908c9a647c714715e92e26859d6a58b39d47))))
(br 171
(k 5 7 0x8581a69d9ba7d834d3b05849734d471330579a22c26c98618930cdd4dce7)
(k 7 12 0xc49d92e61a6d2aee1b25a458c2c6dd9a35e4d585a5c560d7739c0c489518d2acaf6bc32a3e97318958d6f3dc2bc60d691af364e73745bc4e85cda735e5bcf715b21e699d69d85e8af0d1869b4a61d770d327cd903648917ac185fcc705fdab60ce19b25984544baee17725cb901bc4fb66bf966699ce061d810c739d7f073b0ee196606c9665e57f34c32a7cc390e75c5833ad47)))))))
(br 140
(br 161
(br 117
(br 169
(br 127
(k 6 10 0x6ad8b04446c91eec9ad1cec1823d8367c196d6ade066a223649705f2fa1ad3047bb5209a314b11913757308139d97)
(br 103
(k 6 10 0x658739732ca438609ea0872e6508e7062895304f51bc1eaba902be87a85cdc90921ce54af2768594a11ea19670c970609ea364d30a108b32c2ec9b5ccc9)
(k 7 12 0x30653811e6194e18625c4d9cea78e58b98f35f41b2478b991121ca75bc0e761d831ab17d0c90ae47b9a2f24cb2e62c322de8991cd2ea2ea40866866b7a8eafa0b534c60c375756f4ed0b996611e6982d4b31968a992b78598ec9922d27a84d8c303742bafacb8b4ade6589a18361c65c1bc79ade6991e3862ea5a587032c3ebfa3d5139622fa6e9615ccbb67c9f)))
(br 178
(br 127
(k 7 11 0x1af0c10c118dc319d182d68d7b2e2fe7381d96a41ba60afacbae62fa5d4cc9891896f4d7ace32e0fb23ca70b519629cf75fdb30e38d4b2eb98c4af61eebf8624f70b3305af06090e0e7304b36f5a70474c164439d89060966182365796f4364bf8c1312b4833c6642d9b2d28b3030972654c976583)
(k 7 11 0x61afe2fed983d8c30cf1a51eabfb665c80a934d6f69c13e3123d46499ec58e1ade18b17508b62daf33cbfb660c93dc698678b72fa60b4e5c9e61695fc33c1822ec4b8fb2dc176d799e47ade19e8d8b794b34a1b2b8860ad22ce5bd99111166325912e583))
(k 7 10 0x16e65d8935a2fed984e8cb972df8d38b91521332e4d939c7342cd8b3fc192335ad05b99233d890a79064ccc301f4b9364e760c16f3ccb704e9b27f8274c506593a60827447982738315731ce7fafa1fe28433cf504fca73fcd9060afa3fce760d1d)))
(br 180
(br 115
(k 7 12 0x584c516132c674a911109fad651cb70a990a444a90c48ba04a2d62d90a04096b2cce14449d34c5843a8598bb0eadf8664b0b7e171215a93cc27eb59650ab0852e5991fe584b73640b59612ac7fb7e1895acb70558ff37462afa18ad49221532ca13a2d6764dd5f5111532ca5f4b103fd6b2a63782acdd45d893d4644d6809d5ade525419e379173d5892e4c1)
(br 121
(k 7 11 0x59b2a2e42cc58952165172c498232a32a7b82acb313a2ca17d22cb102bd6b22d893d4c137433616ec48cc986b5862d711891d553062ccc9563fc624b917c3d45c9a91d41825589719916cb7594d9062ccd972156888304b915766d7d5943d40d498241b2e182628b288f0b91eacbb16beaa62de2f2588f18c517d65cc3aa6a38bf817d9d18b5956f19d1ba578cb857ade67ccf5acd3)
(br 112
(k 7 11 0xa32ccb52045c815e658b7374444579664e8678b28b993a0cf5aca396a31a584d928c2d65ccaf1ea2c26c82d589594b73dc0b75ccb302cca30629262bd1b2d45cc8899a364cf09d14e14767c1ad2a6ceb32b599a659fe0c328c3343347b2dcfb)
(k 7 10 0x16eb5860aa60578b532cff04f8b58af33ca302e4752bccb0b8b3607a9a6b5b12594b73dc0af3fcc31827d9b20cb060aa6be845cbd19eb5819d654bd20458a8e1611f4584b116b624b73dc1c44e86583d5652dcd902bc459967a9820b591a658579860af30c5f4b5996348b08c103696b32d112c4cd3fcdd))))
(br 159
(k 6 11 0x63589364e7005c966d59831f4689b273a22b88518b996e16608891655853946679fe3ec2c2d88d90689b2df9830d49321612ec5fcd32dd8d39d6b)
(br 138
(k 7 9 0xc696e1362ca5cc7f33c28ede8a382fa3e946a9b2a6e833cb5ae618d2f6ce989594e116b16b364fb054c976546086556b2bc1563125caca30e325531871820cab12b78c4ac257ad66c85a8d92fa51c28e6c8b5594192ca86caca5cd6b34cf3)
(br 110
(br 222
(k 6 11 0x4cc6081962487096e3357f2faa38c18c19875bcbeaa6088b066c95759416f65433460b5a5f5471951955bcba8ba8c15f55364465c2f660858c3e8f53fcd95941973057d54d89)
(br 215
(k 7 12 0x1cec181b2cab061cebea8e06cb2ad58364cf60d5302bc9d4443fcc10ca8cd5fcbea8e2ea1825d57d54c63459d732fa5d56566455c7386542bc88b5ab781a2668e17441b264b2abf860afaa387396f2ea1fe39d7d54c674675d11c3111365951c2b2b2212265cd58364f317d39c0f55ecc10b7364ff5943943d4c154d89)
(br 200
(k 6 9 0x16b304699e6057ad6609ce0a39b27987b4c139dd103049d2367b8c58bf95374462cbaafa7f99a0519fe669c21331461535acd32a44cce50b599f12228cff33460cbf9331612bc6fc668f99632dd8b36595)
(k 7 9 0x18d0c10b5966669fe0af0b59a66cb2a79816eca9b2304e705ad7f16b60dbf17f16f594594708b0b2ab596e1733fc5fd470655733fd6b33433465575073ba21fe3dccd1752667a982beb32356122cb865d7d54c46c1b27986c9ce55aca16f3d4ca8304f51c2be8738594f334dc35ad89))))
(br 103
(br 222
(k 7 12 0x7684a817ab899a7682cc9315e222668d9384ff0b50b98b718924c624a10a32bcb53841fc384b5394304d189b364f70624d9aca5a865d570b92d4d308e9fe2e4c10b98c18255a5624710b8ae6bc8f53fc0af20cb32e42f2d48c88a151d53364f305eccb394172ab97b3041e659979364e7)
(k 7 12 0x1da1020af28c9502f571334ed0af19a15e6c9c27f811ec49b2312be83658351c23c7f8364c12e5653dc189474a98b930426c136a99020458be26c254792441162f96a5c82f4910bd1ea24cb523cd301fec4a3ab894702dc6b2de1a2c49fe069b162bd891825caca09730469aa66c9e60579720d32ccab19c34c8f017abe9226981f4b3364f31960c31a21522f8cb2e45581a6abafa60c8f304e7))
(k 7 11 0x196b295321c5999908882cd7b3fd652a6c480d1244b73ccd308ea8e54c1e6c8aca0f30c91ea7faca54d8936428e7d9ca165744594be962172b082fabdaca2faa9b1231213a312e89726a47a8674911472a612abe9bd64454d8919e0705ed89322b285945f5a91ea48aa62fa5fd477b417f51dd10beac24c85b8ff30609992a5fcd35f589474e7)))))))
(br 159
(br 136
(br 184
(k 7 12 0xe11da0e151c2f4668c59da09d62ce15dcd306c8cd05c8d612a5998e163624bb384ff0e119e3125dcd33bc3165cc9f05999230619a59b4e7f83062a48b183152508b099a4782e45096a19d2a4cd46c14624d8369ccf0c8b061fe2debb85f8b317f44c17e3d88d6bd8362c1c133a648cd60d75066a26644b9abe5b9d60b31a670831ced1a25483328f8c1b16b1827419c316b0862dbf5ac7b0812dcb91f4b3364e7)
(br 181
(k 6 10 0x166708624e12ec1425586885199e6080ab6fd8b22cd33bc2cc3048b04186c9265d8c59a61993226c86083e9b2f49890c10d317c45b5a59b7e284e7)
(br 187
(br 196
(k 6 10 0x11333ceb059857d8b3ad832de6345fc6ac17e75b06c5c5a5b88f87395f6141b1794e699e57c2cd6962dbf057d833ad67)
(br 176
(k 5 7 0x39c316d18668b70ff1ce59b66a3834a5a4d362d6f07396616661c2dd733adab)
(k 7 12 0x59cb73ad1b047b3a0c696eb99661d6b39fe19d62c5bdad1671bb0656c40cad8bb216a2059d62d955a462cb38c1973614356d98615b37fce983accd6f59d34e14734c75afe065c9f3accd0759fe13e63b021fe3644e9c2e28ce97f20137e17f166758ed3358b0384b73ac7faced681a64f9a72c4324324698fa3b4a907d37e59cd903564fa3631ceb0eb3fccd65599)))
(br 175
(k 7 12 0xb9b1a3a26ed830e12e4b78312599ba0c1966c49c27f866c5bae6033d9b0cf62d1b44c33a605b32cc356638cf1d13365bae6c683365fb1608f62ccf2e6b78064b122c4c746c9319f05390616247b760a744c49a36678df8a10ddb5ec58598645d166c8d195332644b10b530a6441c2d7b16c496ec19d62e605f17e5bb0617363417e6ec5bb16c197608b063b16dd8f617e3fc364b909d31cb72cce7)
(k 5 8 0x2fe0b75fd8b27c15e35a66d8b5bccf0b10b331cff01ecc77540a15bcc198e518d33bc30e60d690d35fce7)))))
(br 141
(k 7 12 0x5dc5bc5b8c5b3a0ea3357f27cf50755d1604cf0bd0e131cff0d3181394709f61da1c2c081c2c6926b985d8599ba1260b538ab9966709fe3ec44c19ee88679921c250b061b32cc18e4f8324932dd833d418a3366392633c35a31acd92619b28466c9371426eeb85c4a766d9d6ac322cdade0ceacecc99160d733ad5f0b98b99c25d8768e13ed6b)
(br 96
(k 7 12 0x3020ef47c6cba20e7694316df98119ae2aee0365f532270c39cb719ab6b161725b466afe3223221baf39322ee64b02d683224c9ce1ce0b5604991921de5cc73962e287788d05c93a738488073244b339cdd0e734c9907a8ef1ec8e9920ef3d413a5849139cb16b43fc56ce70679de1161721cde90ab2c2c89ce2c2694b49ee8f847dbf1c35bc39d8316f6a41fec1adace87786fd693dd816256b)
(k 5 8 0x4f9b27b861ce196618b2ccd339c604b986c9fe23e5cc2c6629760e19631f4d92cc2ccd339d6b))))
(br 163
(br 121
(br 96
(br 88
(k 5 7 0x46ce8a3e59418e738dd3d418e628cf0539666e823ee893a699221ce1461bad38bd6b430ab09797156d)
(br 100
(k 6 9 0xb3374b686e9ea3022f27a81fdad2fa4d83d4d90b33747b5dc0374336f58b0d35e42ded7b227aaca0d30bbb5ace8dd604b68bb8675af17d5dd79067a3e2cd913d553)
(br 76
(k 7 10 0x2cc2e4a996132c2e48a859bda67c17a705e10af6ad8531c1665c8b2af20c562c196e88b923473b020b28aabcaee6885f5af11f6143d4c29811855e5650b90ef30a489ce1a916e61d1f5dcd3055c6f16569cf50d116648961043b4e2f42ac4389d24427469dd12ca5f4f5604dd)
(br 136
(k 7 13 0x6986b56d3fca9a3e1535b4b30156764898e76fd8574416ebb8c2b7e5c80d12cdbf2356d664254678b29a60dd62c6b0e72cc6bc6bd1f1852ccb908506896646adac887384e9a606891ab4865aeeb6af20e2b6e8f82bcb92cc1a67051f0a99ba39cb322c13618e39c6b62c3164ea3e0af364698e75e42bc316378af14e6e8d11ce59b7e1ea30a599790b31ba1143748d74467439daf08d3749d7541562e46c84e9ba468e72dd81)
(k 7 12 0x33c8d54c161274b939c3d57d0cf2a613a02458b2dc9d1bc5e9ce09d2445c91ad684883757d3d411ac8972b282f2644bb8bc99154d572c24a83d926068b16115652dc322c584eb3213ace8c5afe19f1bd6139c1a22a8172d79a2d38a3235d1)))))
(br 138
(k 7 11 0x4893a6382cc2449d31c53caf314e717d10e2c22649d0c0afa5e8bf8c0b6226418ebb965674c934c2f44386793610e698296489c328c2c56916555c2cc9d16b0fa314ab2bcdd0b71612cc17216dbb0a32cd991610b716c4a811ec5b3a584b31e4324d30ceade0712dd612bcd9)
(br 110
(k 6 9 0x2dd990b71e41d45595e18a32439c4696e4e810242b3a0fab083da5f5812642cc458b7674a90d4b3a07d32581274f704a95607ab224c9520af744d29222ee0af47cb1274d3)
(br 103
(k 7 11 0xc88b2b0a4585948b6642f468a362bc2e4588c534c18a3c8af0e73dc2f42f5771ce18ace8368af1c42dd1134ca9050b3a172888589a216e2ca61454c77b7a4591b15e6385a59d3dc33ab286743896122d530812c4d32d411e3a82f4478c71022e257c11e59b162eb3ad48d8854c8118ece94219d5942e48d2dcd9)
(br 89
(k 6 9 0x704b098a63823c2f4b53dc638888c71eeb49a214615e6a45845f16e5e855875111664b7888ac2b4809d3d4488bace8e8ac20b92d511614d9)
(k 7 11 0x5498a1613145e98e3323323dc578be1d4d90c70bd34c5843a8b2875171675a91652dcd904690e0b15b47134423c7382dcf718e6882e48509996eed847cb728c0d15bcb72f4d9028c756a42a57d16e146192be87504097a5b91e0c917abe8b72bcd35dc17a3b4cb0a317a54c16e378bd39c6645e511594d90589da09d2dcbd0b7364d361497))))))
(br 136
(br 115
(br 105
(k 5 8 0x77859ac20b32acc5859ac2df8ab98b2c2ea88f8c39bf664b0867b16458598274c1166c58274b3584b7)
(k 7 11 0x2449983026e956c5865aa65842c2578b096e2c24d8998d12ac16ec59530420b916e3e9123160af3165c85bb06b09531bcb33641324d88b05492e374cb054c2176c13a6eb82558116dd8da2742142108f16e379666382a9530c762c54c60cc722c3aa112458a154ccb060c2458b22c998217044cc4e969224ab0b90368639ea2448b01c33ec599926608b23cb5aa6378892ccc1))
(br 119
(k 5 8 0x2a6658c70ab05c9a2519820b130433d852ee0ab3d6e19d556c31605a8c123d8b754cf22cd3)
(br 127
(k 6 11 0x18e558604cb54c1612443ebaa09131c3965f823e4f91663b46df817c6391666946196116518264a31966086596531cb337419e6c85985989d32c6799a0d62ca5dcb331ce1)
(k 7 11 0x7696a2bc608608ea0b53845dc59579394a10b29c23b4b700a11b4a346c1464fb32768142478a327ce1177394cd0ed1622ac13a7093e13e09f385610cd91eb7bd60c593ecd9657540d2bb8b10cf162558b7847b160c591e679da122274e127ccd16f16227c8b0d797f62c166c585717f5944f9c20cf62ced2dc2f2678274dd0b933c3164f96670816ec59ba33ce545cd3))))
(br 141
(k 7 13 0x1623a8589655f42bcab0ceaca2c4b70c29695bc18a4b85f4993057f04baee56ced0891667093e0812d42842d55f394394b28a11967099e0314a32d4cf03145e99e5198e1460912cc264a32fc1965197b334196594a31651770648cf675656cca9966639ba16a0b29466e8cf0b2b6654cb331ce13fc18e34d7709315f3865985b9a6728e13ec68c314f52ca08d1922cca313ac083858105198a1876ccb35a4306518c3966bd9ba1913625a97b394f7)
(br 176
(br 91
(k 6 10 0x16239427c67a2609f674385811a30d30bd604d5aee1a64f9b27b8fb0384812745c813e6acd918e598599a6378608399b21666991232a1a61b25990207d365711570d3244992f4e7)
(k 7 11 0xa98334bd6b45b4e70dd19e1571bce77441224f8e505eb02244dd02a9a62242ccbd39c990b69a60d347c23d573346e81bc44ba25b4e72c40cd34cef1ba64861d530e734c1cea98739a632873b0a302384ea8c391630a66b3a0d99a654cef0c11a673a3e19f56cbb8738ca1bf19abbb3a17760473b0abc828c324d93dc3045e9ce628385131fe14639419a5a9b27b8e72cccb))
(br 171
(br 91
(k 6 7 0x3747d0d61772d6be8bb8bbb5ec5a262ee1a6728e13ec3046bc34d7f31c4cc18249a2608f6bcd362c1828982657f112304d35f4e7)
(k 7 9 0x4790e2fa4fa2609368c998449a622a33d533bc22c698bc9ca0a131d9905e4e509734c995f4e705f49f44c7d809f4cd5332c122678e884e9626694616211e20c54c58b16678398be93a2fa19a648ad9324793e699de1d51912f2a98bba0137eccba22fa24c6442e5130b91793d55332c54c458bcafa6993209d2441335f4cb3d4b139cc1))
(br 96
(k 7 10 0x1ce5c8cd17d3d42e4594b70598de73b321f634c11a4799e09d1bcb29cec883749d0e519d3167396606f2cc5f4cb0ef34c5f4b29ba7a8b283fccf9661fe8fab61652cc8fb0ac89320f53bc1652ccff3742fa5989d0595bb245a92da2667a9ce588b288a88fab6c881f6d68f6aca6c8ef05197e3dcdd604c9)
(k 6 8 0x508375912cc3fd1f02cd810ff47c8571418ae38508c5166c0873a3ed88c298734e3fcbe811f395852b659b224c867d9119154c6156f028d993342ccf73fd9d)))))))
(br 165
(br 136
(br 187
(br 102
(k 7 11 0x3163fc19ec58ff6b41da8d88d9a63ac3acff744384ce8d3033c8f29c619d61a27f80ee479973ac7f82364f99e89b8a03851b33d130cf3ac1966e8e11d67fb5acc870862c60d9923ceb0c19fed6ad223622e698ff0ff15319e898bfb5a18633c332bc95b27c8f3ad71)
(br 179
(k 6 9 0x13e2d4f308b9a63ac35667dff2ca15e2ea678678cf93e63ba679b320c705a9b2579e60f36641996fcf331ccf62c06e95e3aca70b294e679e61652365fcdd30cff)
(br 80
(k 6 8 0x639c218e728f306798e7782da5c9976245e55304f98e33d8b0648cb54c32c304cf2e409a608e50c3274c7664eb)
(k 7 13 0x1a6e898215334c7d06089f172658d323c15e7996607fafece81e63598e1e669869831ca315e7999ec5833e7996d1ea608cc91b0a33fccf5e434c3166c9e65986797f0d398e3fc3fd7f67405d31d6d2cc2bc26c3ac798d1226358b331c11b28d8319909f3442bd973cc1468da2667b1613a3042263567998ec5816a639dea991b0d90d9604689febc89233a2da5987782d4f346c27c304d13fd7906987999e688578cf65d8b1d5bf))))
(br 184
(k 7 13 0x709fe0b0baa1a6df96a37e0af1a6df9c26c86199a1da0b93cc8d822d8b34cb50e1335bd0e107ab9a3687f9061eabaab66787a8ad860db162de517f675690e119a2a46fd810b9064830c7d16670b7e1c25087f95f3349d6642f24e95f316c386787a96133a64833c674c360ccd5d43cc6fd5334ceb)
(br 178
(br 180
(k 5 6 0x17965c66d8b18b6245ec54d971d537ec5b7618b6fd9d)
(k 7 13 0x60b3ae895b03c8e57e460b7a1bd2842c45c9220b93ac32e1fe5d9ea3165cb7e0d33d5673040b938462dd16fcb39b2c4811b1da4a88d8fa6786bcd33ac364dd7540cf0f331c3ccab1c169cc4b5e3ca3b2d3b7ac59796fc6b567604136e18df87998d2aeb38e19576f4cf18b0ff59cdd0634ab0c11b25c99e1b27fab61fe19d62c675796fc3167783d4c11ca6386097250866ccf2be3fd673ad99))
(k 7 11 0x2f20f327c19a32c63b5660cff37465c14637e799fe3bd830cb9426fc7f832cff6bd793ac306312c5b5e67c316d88669836b4c4b2eb481723446e9e617944c0b918131dbf2cec49e667b5e0e13fc17973cb69b279ad204f89b31d990df967665810b90a12ce724df98ec483a2bf9676658d063b16316798538cc98ebfb06332199153394c76bd793ad5f))))
(br 121
(br 175
(k 7 11 0x15706c8d131d9d01f4614b966427463b166c865831d9d364236b49a2d992617930433ed598337460cd5859dd90af62cb8b3a17930e1825ddab6a46bcc697959d89364306c0862579594eb3fc07fb0260b5e13a30260aee344304dd06098e33ceb3242e461c3fc2a4b95d432c9d3ac3ac1c45d4b51672a4cf31ced)
(br 178
(br 100
(k 6 9 0x67867b4e181332ecaae0f5664665c1032b7abc818e678b56cc19ec59fed4aea060af2e883eb32ce87582bdcb07d1a62bdaf3640b3b86318329e165cf50eb1ba167764d4b663fd813040b96cccf45589)
(k 7 13 0x3166c95e22a316b4a9e19d74434863871079c5cb5ec5aeab886c83449116a15e6c86a1b23885082344186b59c509721a26391b3058933c2e2ba8665e908b352b88b8ba2ce8bc985033da775430ad383043447b8af364cf6bda906c8dd0c7345af6fd8b0eb1ba0a75eccf0d166c23a2bdaf6fd67624ff0b1075932c08678679a617275b1219e2ea758cc88b34ca9067575181624cf2d4ed))
(k 7 12 0x1615c4c182c2c699e16133ce2b064983126caee0b3b12bbb1a1711bf624d960cff0624d93046e84dc6c8f562c1890925e9736a57733c302608cf0cb34437e1d59d3126caf20d97541eaceb7ec18488bd04599e6383d4cf34c2ea679d67683743057903e98e30d833fc778758b90d336419d62c629757141c43159d2eab8952116087624a13040e211624baa19d604146ceaf2585bf0675bd5e407d6adaf625a92d4cf32553)))
(br 101
(k 7 11 0xcf1ee0cf3ad57075aa65c455c75b32ba861d535841ca19733ceb54c3325d4eb57c46c33d170cb99ea982f2ba9d6afb66498cc8c70ef0cf3ad531772e26242be75af269c2e4728cd665750cf46ced01424f9d618277aa63322e61de2be75af2a9aea46cb099219e2ca2ca629ba38461c3ad71584071152678dd1793add50b286b4b2b02629ba15f2cabc9d6d4857cbb9625c4cd5d4ff)
(k 7 11 0xcb977059b667b99e1c20c497a2a4c7374ff0e50cb9c2498bb9973b419224ccf3dc33c33ce10c7374ff54c1c2498499da1c27d8334cf0cf38430cdd3fd5f075aa646c0669bf54ccf2be75aae0679d6a9831c31d793ad5f71418557cb296730c0d96fc2e65899aa9ac27f83fcdd0fb066aa6778af827c6794216d3d6508cd23d533ad5705e4eb54d61324c1))))
(br 155
(br 171
(br 121
(br 117
(k 6 9 0x6796e5f465c65dbf54c6cc1813059b53cb781991748b6745f575028435b5ed982849518abe98267aca05bb3619ec5b0216e16ef09ce0b739cc0b0a14e18e16a2ca4d99ec5831c5f0d9aca67942165604c57655f)
(k 7 12 0x185624a12e46885f4ef16517c595850791ab30a2a6de91646cb50b897d5d4a931c16e518b2b566c99e0594b719d9913a6e8b58f5064aa63d26243d4c91bab2b7a067afaa98344c709b33c5e4b796eaf866cd996e2ce664c8833db3604c90a10c539c6eafab2b5e1a32f25bc336e1aca5b83325084599e132629ce3757d0cf3326056b614c1))
(br 91
(k 6 12 0x394d991e2ec66d814cc66cd19860c32ed7318b18968d1357ceb0c12e215b386cd8c5a26b2868cc309998618a5d982189604dd1ab1760c11ac2f88f24c5ccd1a6675abe062d814555f5ace7)
(k 7 11 0x49986af9d6165068ccf08f31c9357c1971bc5099e0513126792604594223ccf325533ac06f33c19e75992a9851850986b59de0af6248e81ba3c97630d5306244c98e75813a63942618ba3023024755f05889530d6504cb020996055371406f2e66392a0c72645898abe9261812ed6b39cc1)))
(br 167
(k 6 9 0xb766c619d6af8608bcaa6b082dcd918b2be738c0831daf57c364182638b7325653ac3125d5651970baacac5bb21753d4c09656bc1895958b1655bdbd33c5941b2b28beb02c58c5374f3)
(k 7 12 0xe733c0b291ed49b27f8674c30c2b82675c30c4942d89de07f9af2cc3027398aad8d385c98119a47b561920eb325d119abcac22c2374214c90be8e72a45f4ce85d5652445a91667813a6e9661bacf8758b533cf705d4b517a678af8b317515267afa0ed10c4589d324c70b332e594688cf06f16131418b32e37b126782f4ff3757d0cf5ac3ac679926081727b8c49826786787593a177604c132433d6b364f3)))
(br 169
(br 121
(br 190
(k 6 10 0x2be759960314c17045e9963161345d4810ef2bec298e73818a4eaae5d4608ba9ee6e8ba8325572ea4b8ba9ba17a0b962462d753ac264dd27453c375912446251507a92a26c1af3d4ef1ac27cc50275893d579304d3)
(k 7 13 0xd925c058b324f9a66e86982d48f32c6e8d93ac5bc2e413e699ea1a2438c08c0b224ea3e1d50d36fc9f62c27c8f8638bd15f605d505bcd33d48b5e429e32ce7284c1042b3213a4b8c70479a632c639d6768608a70eb31c5e4c8845445af2e2875ae2ab86088f8d945475b123021ead483acc722c50aea6480ef6ed9d34c3dcb79ba07a95610e619ce5bc614ef3056b))
(br 101
(br 181
(k 5 9 0x47cab17e7b8ad82cce516d3042da609860a1304b947c2b6cf97e73865ce71151a62b67391e284ef)
(k 7 11 0x57c5384797e24c618af8afb3a2be34eb7af218250834d9f2cc9f3ac1745e4bbb5e23e698cb9a731c5483a82abaa5f437444ada16d47c4e9721661771b48f3d4c10a1177384b69ca73823c1924397e1b364457d9d1422debc93e758be8be93e08f92e1d66993ecb9de3662facf8768bcafabb8cf8be9decb9ceab82f2e2860b12c28e099d2f2758e28f59ad32acc81dad8b52c4b5e34611f69cafb3e0ed2ec68adec88b7868d6f56c47d915f575))
(br 96
(k 7 12 0x2e4c4981754508599d514233b4e33e2ac1728f8beb3e69850986479ce10e33e738cf93e1422be0872848f31c1423348f27da73ac13e394668c93bc14262c57d7927c2f2618bc93ebe8af92617e17ebc85f94209f21c1a64fb3e2da5f91e649d618b2f2ea8c5916284346af92605c8f537ad7b0a316cfafa73aae0d3055b3e5f9ee2ee34e0d111ec895634e67ccb9661a9644c347c2b6cf97e738674d319d0e747cc33bd6b)
(k 7 11 0xdd0e127c28cbf0b588f2cc23cc70b89d52ccd90b31770b917d2cd9f23c166cf93e699ce32e35ecf8cfaea33e65c324488e55f58905a98e36466b3a0b7b7a0cd3d5851990be9cec8b5e478a104fb3ec58cc85db460e72fdaf1975bd7955c75450814249a9e5bcab8394a119a4798e06693a34c8f0d319c9f69ceb))))
(k 6 9 0x364334648fa4e9ab2ea7585f4cb0f35a42ae739833051d0284d79793ad110c09827988a8305112ea759721d60bc982658739751ca75a221ce2e434660ceb5d4f35f55f)))))))
(br 176
(br 157
(br 96
(br 117
(k 6 10 0x1663243a4f28951696149d0bb434192ad98323d9f0b70c92540e65b8c191e59859cc96fc306be8c08e751c18323c953259f2fc6b43188f19a0b32ec03790ac492a5b48f3256f)
(br 115
(k 6 10 0x2fa60cd094737e578c18b98c616931483062ad22d25a9665f85ecb70689b12445a97b6446857304ab42b4a3e12e1763dc2fdab306be8314870c52742445a966b5811e4e9a60c5244b351d9f)
(k 7 9 0x17e2b66981ccbf2f61625b44aad236835ec4a1a2d2b696a13e1263248f16f17347cbb0b9ade5b86bc6312e5f94609f2cc578bb86859f27c2e42e4b72d6b79a6177095684b9344f308513a09d625e50bf1863cccb0254911463122c451ade5b84342746d2c4bf04a8da1664882350b4345bc7d91e1891b42de8b90e095624912749f34ce9)))
(br 102
(k 6 9 0x9b875b661963bc2dceb1fc3bc798bb8b3664b90d50eb2dcc90f30c93ad790ef0693ac0fb2dce10caf2862ccf9e134c0b72c5d517a7b8d9b32c28758b70eb0eb6ccf331569)
(br 117
(k 7 10 0x7398acc82cc629d26982fc6048d34c2e65f9670691326997a2e614c6183a49f0b75bcd33845a4664c29321de2fce93142de698b998366416ed599918c6648f05b9e10c2d5842b325d85f8629962dd813249d0c90778bf32cf70629320b7604c934cb5)
(k 7 11 0x5a425cc50c53842f612a51aee18928d5b16f12a0fb82c519bb6143244b98ab49aa0be9566a83557d25c2da6aad207251f21a3183251f21a519aaad96a1d20c947c2d4cb0234b1274e93bc1365a85a9967b8bb8648f315b39c1927786eab86587997a12a1f4d51b43542dce70beaee799224b828caf1222d4858fb1810b997d0be89a5193ecf8708b111609f255171f6b4823c27cb118a858629f6489d20b72442d26a8cb2d4e72ccd3))))
(br 163
(br 115
(k 7 12 0x1821827d4bc99618285806f3149d3058317f31616e7583a57f0eb62d912962ee5fd69018e3788914cc598206f31cd560c18e748b70d49912d2b68b498a60b86598c182cc912aed086798330e75a860608b23a43a49908b7d42dc7585c92e18a608de2f49d0c59430bb97f5a5b30e97d46f17a5982dc6f17a17a5aaf215718e16e4892e169244c142cd3)
(br 192
(k 7 10 0xd18c523e5e40c519f32a5e962b48bc8366c3af26593217e3141a66596a0fb0c72cd6d304c93ac2fc2fe4e9262bc126758498af72432457b225b80d3265af0d99d6bc93a659c2216216628778599a610a2fa2dcd30658b316e7093e7593a1a60e12745f4b33140b734c31de7274599628a862813ad985bb8ac288598a588c9304e9)
(k 7 11 0x12e304d342c060b165b9a67d83546595e0b49126599a2a660cc71870e193a8a87497733cd33bc3ec698ef0bbb5a344cb021460992759c31a252c182648d10324eb65460da170d872f5ab0be9ef23c2fa69b862163ece106799a19ab48c5afa778cc97f1790953258b3ad57)))
(br 161
(br 117
(k 6 10 0x1871833862ec54d872f419ea9833cd5aa609f19e42b060cf60c33ccb0ddad17d0cf60cbb5cc35e5cd5355c33ce7)
(k 7 12 0x4a972be9a60c934cb50ef33435a7f80d16acb33fc3a4b72fa798bd85ab7e6acbe87498960ce73041566982e4f33341e666966062b5a5acff0ab97213a749e60c4afa6c4910c1b561a7315d535212a183754c53a43aa4ab12bd86257d55ce7305a10fb0d98b9b064985e5730c516a2e669aa61795cd835f461cb9ad6778304cf0ba9572bc314c13545ac2f46d16b2d4d33cd15))
(br 165
(br 193
(k 6 9 0x3a41823ece947c35a685690598c9335991d2b987983ac9d17d312324c13a5810b498e34e4597d02cda717d5fcc73a434231c75b326fc3a4b4afa60813e23cc52745fcb33cce7)
(br 190
(k 7 9 0xeb0e945c32c304e91d67f86058d18b2e6d085c85cb1230274b567985c9690b498a658d4848b120b334d6935415e6282ecd51c216331c6998a4882bcd50c70bf966699c20f3166638599a66293a748684c0867d856ad891ab0e95c42b6d49323165a47c4e9684c5304e7)
(k 6 10 0xc5b5a0c13fc33ce11691c27b80ff5cccb634eb6cc3ac18273b122e42b6739d21d24080c58de609ce093304f32e41c93324e862dcd126609ce18b70c62ce73cce96846ac5c8cd0d495b5cc3a51f19f6acc13fd71)))
(k 6 10 0x17f6cc930bd9825b874b8e0c1314c48314c13a434eb1b8ebe9ce0c13a4182bb9e60c71820e12ec75a2a7487497ac08798c52f20cf3ac609d2b9aa634e75c42c79b4206fcad96e619ce3cdb31731b32e679afa54d57)))))
(br 196
(br 161
(br 117
(k 6 9 0x4ec304cf0739867085bcf3021cd35bd3b2dc59c35e72c8f79433d8332434cec9af31a68c19e4784e9c219e274c139c304749e6be8658d78d7b566c8e717919636460c794a5b666481f652cc9254c1594ff)
(br 138
(k 6 11 0x30e2544ece90af2ae7d82665c8c597a304d30166f296d2dc499722acd917d0b3644d4859865734b69aa798c18cc92630e5956b0f30e1254355cd5f4ef)
(br 159
(k 6 8 0x16b3bc23e688d50b5aca6982dcc1b560ca16f2ddbb166b29b27985ac9116a04a9721fdb11832d4c106bcb360c1aad59652dc7f847dc730e66d6b364e7)
(br 103
(k 7 11 0xc10f3364e283a4c10b7b5259cc887a8af66cd93fc1a67996e0d32d419752ce70b93ccc15f434c366799b21e66082e4d301d2e6965254d32a412a738799ea60afa19b304b3b06d082e2ab96f34c1673fcaf1a66c81a26c9fe05eb4a324ff3a425412e689fe354f31a10955f4e7305af)
(k 7 13 0xd781f49d15e799b216b39cd30d49670cb3a4ff04a9927d85f4af0d90125656a4b39a27f80fb594ff344b73cc2ca5b8658658be0dfbe6bdb522f65b9fe0952fe2bcf3346be9ce0659d27f8fb05f54f1fea58196a7b962fad7b4612a1a25585b8d91967f8d547ce703aa661a2489a904e9224cc4cda925452d6d013e2e4753d44a9a22666995212a7484e81b4d13d48156d364f3684c1)))))
(br 165
(br 190
(br 194
(k 6 11 0x1ce4a9e60e1afe73b561e63ac0cf3cc69b163ece755cc104ea36708e68bfb5655c8f8ab869a3e2ae182cfb564e9d20e71ab23ef883a439d6927417673922ea8da069922738738f31f63a5570e709d3a51f734d5)
(k 7 12 0x7388fad21ce2feabaee195e504e865a36708dd937049bfa4dc64aae2eed58b4b02748fa0d339c5fcb397532c8d84c839c4e952264c10c71a65c9e67a87583d4b56c42d5810f30c08fa3024a9d25482153a5810699e6b292a0993cc6a9ea60b5205d3841ce3a86787d95739c9530423e6a85dd8b3049911f00f534d8b304e755c3041ea1ac7d98269855c7ab166a9e65c8122c5b4217f275151973fa4dd570cf316c091f3a5cd))
(br 100
(k 5 9 0x7fbfa4e9d2328b28759963a47d0cb2367a81ea6093f1d6af86a9e311b60434dab5dda91570f73556d)
(br 127
(k 7 10 0x26e74831ce962c56c75856da77057f0bd1d23658503ac679e6c596d03443456562cf31632fe704e917dbf0e7073b166a831d8b30a7491623611f30439cd93544cc9b860b4a748595851ab5fc0d13047598e0b56ac3656533d8b3cda901826883e8f50c16a430585365653cd67)
(k 7 14 0x62cd48614d959c2f45c8d49b2d38de9c118b735bf3cc46c3024cc699ce74869aaebb84e8c5b9a04eb4e748f3236c2b062361ce46d5b11b1af3cd8b11b1ce06f4cf66d6723666453c2cc2e45ab8211e5e8c28665bf6bc6b05c8de2f49533d8b3cd6506bca7b1679833d8b30a8db061a63567999911f356c58236c2baa0b33cccc91b6fd8371439c6591b0689520c1344b9187332182c59b27998368493))))
(br 159
(br 121
(br 91
(k 7 11 0x2845985fdab3a447c5bce934c23e7499e17123c1ab4dc4e8de22a3e97226e26e4f93612e1854dceb13727c594c72840756149d10a13a4c85c8c8b423e9666c81344a982095304990c719e2cc6095202ac5b59c8d16a0b36fc7d364d1)
(k 6 10 0x1b306ecd35bd3b19706cb866056760c068afe1b2b3acad98345810a16ad1b13b1b359d9924c060b86c88182c8b86ff9aa0b3172cc96f4ec4dd810639a2322156665c12ce6cacab58598d90d11b2b28b396d604ff))
(br 116
(k 7 11 0xe71a6d99a305bc9f34d3b0e721659c1ce6ca76c181912ed6309db9e21ac096635222c11a86b022b69d9a673ad60af182698ef04ea76759921811a11855bc5bd5b4ecd309b9762b615b31c34e3b9224a85c9066988595b11618e4c96673834d8115b2de9d9d65b86c8322eaac609931cb339c13a64963604ff)
(k 7 10 0x5994616e26cd3058c69b4260d8b0689e96443459947c18e1789bb023fcb339c0d3366192c1aca1a61c92d2679821261a32a4b73843166bdcd325813ad1b01265098eb593b0b59ab3645ad1f0c59a69d9ee16b19e8f869a76778434245857545b860dd538a063966d98b4aee5bafe0bb2c621a698b36fc31c176498b36fc5ba3e2c634c62cb34ed6b39cd5)))
(br 157
(br 121
(br 91
(k 6 9 0x2fa18b2742ee59cc12e51f060829cc11b2c593a22a0b3364c12e41826ca6eaf859859b9261c18cd68bd166608748a7051891304b904bb0e479a619108d2e4c13456f)
(k 7 11 0x61cc31661820c11d43048d2e49f1371875bcbd03a45c982b79a6046972609a20fb1d22e4c102749932c0b3182bb9326a896be8698d50d50b90e5bb0d31ee39c579820579aa6085ece7364b35ac2be27cb30609aa2ce15e45459ad65cb322be13e59b160c11726985a49f1ab57cd55f493))
(br 116
(k 7 11 0x9d0599aa2bce7061858cb35ac58c5996e739b209d12a7d8275cd30a32ce73042a45f85d9ce152778bb96f1f61692746a9ce8a873d6f0b597656ce715b2ee8585a49d3ecb310d0b7a1a4685c85bc5ba1639c8f2540911bc8b8614913ec9f0614913ec8b96e11a13e4a88fb0a7393a609a603e91e6490d1de17a11e4a82757d18c16e698fa04f91e4dcc9215e51835dc2fc5b85ba1a0a32757d68ceb)
(k 7 11 0x34651ab630ab48ad96a16669826e5e9ee0ad8fa599ce6c847c579ee23e34423e3e96673a2a0bf1b234cf70d339c7799602fcab4345e858c68ca32fcd516f34cf702cdbf2fc56c5fb3e57c62c6159947ce73040c1434eb1461de31a758305cf0ef26dc30758759829b8d568cc30779aa1ce1ce5b862d7730a1cead9aa4b85bcb73ac0b762c8f10d3ac2b6479ce3ecc134d57)))
(br 167
(k 7 10 0x3a4910e92a4e731c6c8cd97d56c3165b95f04b9a6bead20c590d5a4b706cb423a4cd879b5ec195f18b0f33d41e67a9aa02e58b3cdd50c59e613a3d4c755ce75f4c101b2749cead81d2738ba9e6638799ee1ee6c99e216067926cb87d9a279818619e798debe8254e90c355c4ccf324c186ab8e908b05f4ccf32dce730537)
(br 121
(k 6 10 0x2d4c71b2678d396516b0d7b1659cb73d43a40cf5f5af16f6858b7342ca27cb916513e508cf1aa16513e509673658530416e6c8be8b70c11b2b28b533ceb)
(k 7 10 0x3bc2dc609f60bb3ae182e2abe7580bb68cb73acb590b0af96e2fa3167a82bd97316e68b5b0a609ce9981b2c2a1668ca311b11b15b5d4c715b68c3643649d0d19d633ead8fafe85e83649d1343acad9151f5e50ef35e1f62fa74b2e22a3ad7f7343ac5f43acb739c85af20509827382cecdad6e19a3614c3)))))))
(br 192
(br 171
(br 157
(k 6 8 0x1a659c3ad0d06497d3ad530e715f3acb713706283149f365c5274f3057a2a0f3274186778956645e4d33ace909b8c28d9274f309d26e7384f95f1a32fceb09f10a2f4185274d32c4734c90cfb16615a13a4c1)
(br 163
(k 7 12 0x3166983ac4541a6589d65b81af2dcd3614c162c9d03a4c137a66409f304eb52c3ac74aea9983d4c10cc982458274e91d633c5b4c118b2be66d752dc62d7d34cc705e4eb0c59d65b97d34d1b01d2609a685834ccb3bc1bf65d692fa19e3bd9b3ad53)
(br 165
(k 6 13 0x2ee1e71b26655f02b65a49d3a43ac73a1a1714dcc57044dc4dce9735b3342498748cc833d0a98a74b820cf0cf5cc6f433da162ce97357d019e7a8c53adc11535b4c9)
(k 7 13 0x346b4877893192cd97d0e70e91b2758608990a99d6648758f30e298a3d4c13642faad8bea2a0b73ad0d16b16b6542dd710debb26657d314e97040a9982e49d61c53059901e639c3a98a60b7e1e61827596e6c873818abeb42608af9d61975c413ecbafa679d2e68608758f30b296e68439d6b304d96141d6d98c908a8eb69cb71b12eab29535e537))))
(br 141
(br 159
(k 7 12 0xb331c1fe306b598e344314749a679851c7093a66428e2dcf50b296edd8cf1b138439233cc118a384fcb32548d88bb94709f16e538cf305690ff28e748264c515f0995dda91c50d192ad8b9a0b73d4644458499324a9821423224a8bfb9a3149d324eb)
(k 7 13 0x1265f4f334c0cf13254b620af96626433c852a5c538417cbe86355f3ec2e260c930af2bebe9e60a317f24cc72c6324ff3a54b06484e859b422c4648598de264c704f8bd31cfb0b114631c6597d34ce90e919e15e598fb064867952d89ee70818c1925897709331db32cc61c67861ccb3625d4ff54c57c5f830454abe4f8cf0c509930475069cc76457d0cf060962af96e698c88c59915f5833ad47))
(br 181
(br 157
(k 6 9 0x738e15f48684e9373cc06f3149d15e1376844c8f336456c56c51d8b274869a67485e828e699f67489b9e626e5f430a4e88f84791f084ab26ed083153709d2fa4dda919f6649939cc1)
(br 163
(k 7 10 0x2dc324c708f3dc34c2ccf736413a628b69856840c52758b2fa3642fa5990b6649939c68cbb8b10c16b4364ad87a84c9ce6087a8e10ff39cb37040d9615a70ef6647fba647ccb0629821fe6c85b8c8afa6983ec30a368589830993a0708de2fa4c9ce1627d96612a734c931ce9)
(k 7 13 0x17d67c1153bce94dc34c6883fc16e59a6e518d3364264cc8324c71ee3ccd30ff0b32c634cf70ff0c52ca638d33ccd907fb3e1a767ca9047c9958c1916fc9967d990d8ac62ecd908f98a2ac638ff5a4e73043bc3046c8166378b76fcd3070b2204c93a59b16322cc98e0c8ac65d8629669b816e698d968413a699c2869ce322306cc9373cc0c89667398e364ff3a53f)))
(br 186
(br 116
(k 7 9 0x5f49b8588a3952352bb91554c342548a986a4c13fcb88c18589a952da121418e16e699622163fcc92750d1530a998e7f851c9f09f31c51cd37141a6e2869827dc531ca926434ea3b422f2274608a398e18ec584f9dd09d265532f585)
(k 7 10 0x2fa5c4345a152c1a27fa7e17d34c304d12641ea608d1664bc8be87f8c3aa65f4cc8be8be9622fad09992a418754cbd1a2bc8b685e5533d4c951c54cbe8738eb3fc1ce3acc16642fa4984e8f53fc0f524d331d6cc95216d3acc952ccb))
(k 7 12 0x365711ab0b2971365373325b8c586acb88629715dcd91a27fa961661e6c590d1672ee18e7346a43adcd6fc0493149d755713fc7143fd77324132e28c9069b661bd714fc454324699d623e1245b98a3225e413a2cda92f26286ac698a327459b0a095182d486acd19261d6cdb7ecc87593f0699d61c28a92a1ad092d48b73158b31c734c28608eb13317dbf04eb6668c325336a4ff51ce9)))))
(br 188
(br 161
(br 117
(k 7 10 0x33cc92ca60c13a7484c8648cf3a6035f41b2784c510a10ad887aaea0ff5c41425486293abe9d2de85bd871832142a46c8856c460d75065842b324e85cd971765487f9b274b4228e0699524c83a5572e64eafa19e8d8df82e64e99277aa61b2694b28335fd18d1dc3324e91b315733fdd9)
(k 7 10 0xe93222deb99b2798e71a60ccae254c59d835cc1d2c197164419a1c5b11d2be828cd30ef1c26681e6428e92e45582f4e93fcd9684cf02e4956c44ece909d95e34cfb0998b534c24c594b7364f3061d5324c3840d325455cc52e434c9d3a57d3bd15))
(br 186
(k 6 9 0xd19962b6454d59573a5531572ca1573a5534dc2a4698685a916e65828caf89d1a674a3e066ca956c678cb8e73accb59436632ef58cd6bc6cda555d47)
(br 171
(br 116
(k 6 11 0x1530d99d61d622a3ac933423325bae20eb6cd530254a12a41e67593abea6e0fb4541de13a4ab3265ceb4ec33c214d31d60d325c0933bc4fb2e7593a3d21d65a5a136547)
(br 216
(k 6 10 0x8aafa0bb32e758f354c0bb3ac7396e04298e3346c99e1b2759e69b82e5a10cd5f41af34c970e70beb1a57a2a3661a64a9d65b8ef869b922fa454b4b6665a760e725c678eb19915e34ccb0eb46d47)
(k 7 10 0x19e79839d712dd371a119932c664c596e9d834acb99932c1ce3ad9909562cb751c51c725850e756c2fa73a2a2fa1929b8365991a69d82559951ceb26411e75865ceb19711e19733469aa6779960cb93a9d86ca6e798bb89baa61a62a665ccc9960eb334684d93cd3b0699c232e658cc96ea390a1ce0d972585039da76155b0bb97d39d1508d8ccafa54d370cb9a66653b19751ceb265c5)))
(k 4 7 0x6c82dc7d92e69a8e0132708eb6c56551d1b))))
(br 184
(br 161
(br 117
(k 6 11 0x2ea6683d4cf19660832e356c5bb26f5b12ea0e75f45b8ff304214ba8628f50c51ead487fada60b325485b8ff05b9a64fdb10e70ff2dcc136454c3fc6797a0ff32c314a903fda533cc15cc2faa9aae0c33fc3fcb7364e9)
(br 159
(k 6 10 0x608779462ea5a85181ce7f96ad4972051952d886ab1acc828cd31827485b9991a12d66a85ad915bc2c65b9990e90b73058b0386c89992cc7d16a6a9ce06695e2dcf33fcd9)
(br 103
(k 7 12 0x1b255c5ec3a4b999b62c5cd832de7f83a4ff0bd9727996e35619969d832debe82ecb19b23bc52cf30c10799822f60cd3ccb56a4b90a96640da698b18c5304e95f40689b25c9e65b805eb4a379d26080752acc13442a4f31633a4d93fdaf0ab9721572e42e6bd9fe748cd0ab88d8ff79c870d32ccb19520b1b16664e71e61e65b8d28bd85eb4a16eb19d23d4ff365a1)
(k 7 12 0x3340d39aa8f9af39c6bc6456f3ccd90e70c181fca93ccd19cebe847ce70d90689b2558b93ccb702e4d13cc1ab2d4bd8a96a4cc9ce3a43a4798e7364ff0fb0d304ea665c8e90c30c529c689b27982757b052c755b41eabdb525c8314b91fe7499907f93a3142cd6d364e7684c1))))
(br 159
(br 181
(k 7 12 0x384c71ee6c9aa1ee306739820c59ceb483227098e3fc7b862dbf142739b20ff3d4684e73041c3116598d488b34ce73a5c70ef1631991d239e60b06738c38c3afe0559466cb2279a3e0d93cc1a626e6c9e6d88335c10cd664314c896d17a0fa3ccb3364d5039d8768467cd2b066085b85b8fa13739c8b3a573)
(k 7 11 0x2e4f52ca2da19e6845bae61e63a4ff0d59650bb99e34d732a4eb6c469c70d0b0deb4e356cd9e60a11a642cd50699ce748c88cd1ab6a4f30739aa3cc9307b9b25a42cc699d23ccb76cd7f0e91650e947c332c8839ce96a47d7f42a4704cc86ccf36a4b93d575))
(br 165
(k 7 11 0xb282a45eb16d583527fb5eb98688b90d8ae6cc81fe51ae674b4e046c9d26e749cd6341371c724dcd2dac6b421995cd7d55c57c2d26a88a862982749ce0c53a43a4eb0c1b82b49e6060b567986384cc79b56bb95b2d26a8304c30d595b6a40c76a47d79c9d26e1ab1ab6fda90c1735a53a4ff5fc34274999062cd33cc304e703e90d274275d93a5c10e90b2b161aa0a939ce91f5fd0b90c13a50d07989d15b304b915b2a4f56a575)
(k 7 14 0x2fa1d2c8a3e322ba9570f71b36ac32274aea0cb96d4545f4c13cc5f4e755d4f05c8639d2ba8364608e922ab5aa61ce1b2758738ba99e1e6133314e73042fe609b20e73ce236d9ab6366182beb2e5fc0cf2a46c86089af290d0c1315d910d033ca946c7d7a4e970417f39cc10c1364364758bf8beb2e609d21d233c5fcc1665cd55d37))))
(br 191
(br 159
(k 6 9 0x3d4738b787d3a48d83d4d366c6ccd688fb8abb8708c908dae6d98d9b5a19ae2b065943dc79839c34c7d3a43dc739823cda919a1ee1c2738f32dd6b)
(br 165
(k 6 10 0x34a3ccd1b1631a7f8df9921333fd770b106a9ad3fcc90cd7158319b0cd60c66de90749fe46c6fd997140f56a4d56b5470699d61827991f0c11aa7a8167009aa1d20d371cd52040fb614d50d33a4e139d7d)
(k 7 12 0x1e60f3704f55f466ccc8869c51a31a6d88ccaae65834c3ecd89927586147138a70a361b22ca55ceb06939cc104d9ee16634cf48224b338439e5ecb30e1b4a69b8e738c18639822cc1a6f184e86492e304c50d90e7304b3704644e08b10c15f45f5e96bcf519932e17d34ce7073982b68d1b0aab9aa0b31a61a6709ce55c31c3eca330634d1f3a547)))
(br 171
(br 194
(k 6 8 0xf31ce60b3619b5ac1a6e4875982beaa60c593aaf8cf87999f66d7d52c62c1e66bd6f2dc6645bd8b5ac1de588ad9a654c79afa9d8cc8cb8ccb36998cd834cef65d530fb0e735439dc568d47)
(k 7 12 0x192859d228e758699ce01aa3a4d30eb1ce60b36ad9671530a93143cc9d28e0f09bd6cd4f28e6a818a79873a66a7982cbafa1a61e639cc11990c15f553023ebe9d2e483d4f30bb19e14ce96cc6841cea795f5f4c152c1a6d98478b904f98ad09829db16e08349c908db1a62dc50e709db2ae495b3541d6648e9b421a14ed8b3056d))
(br 181
(br 159
(br 194
(k 6 10 0x46db10d318e3642f42c47093a365c53a4346df97335439cf486a96260874839cd3069a764e8cd3541cef487996260916173354a7)
(k 7 13 0x1c733ee0874b5261c13b70c8db82c1810d0ff77ce1b426658702dcd531486b1a0ff3358370465421ad0b0e1d2c6b52b98694314f29e906a8e9315c563437e6a89d9d20e1315c5685c10739821bd38ad09d2d4b160d93ccd883d43cdd32cc32a7ab160e75cd0d35418b34cf71e60ff2cce73043547088f96213b2e6698c7274324c11b20652743043846089122c9516f28e2446c8fad68c58c711b35a274774d985413b2747d695a13a591))
(br 157
(k 7 10 0x30ebe97306c8b79a67483a6caade6a839e7b9920f573da10d52c4c162c30e3066859f6643bcbeab61833547485888f95f3d4342e78b1314c162dc119930e31a1a67d8659ceaf8e18708b160c16e81cd2b1679adec28c387db3e11535a748c1064982558d566430412a614fb3541c2f28698d965434c79b4274ade0f30f534c7398232a1a12de69bfa748d562d91)
(k 6 11 0x3d465d1f0e0b3665cc39830739820739fe86877aa6346be8d1adee38608e947d850305e52cc1827b87b9ea21a73b8e1a916e74a3e0e73056564547)))
(k 6 8 0x1d627e19130a9f9d6608d289f9d6385b10a39d61a6608799aa0b33ac698316649d69f8488e11a6a5b627a8352cbaee16a1d660b06346634c1b8a06cda965d770cf60c60dc552d73)))))))))))
(br 176
(br 142
(br 161
(br 186
(br 120
(k 7 13 0x3447506885f5ddd518764ddd2da1fd15a68831ec99a2b6b920659a27f82d4cf3bc61ceb0eb21a6d5d9032d93345c93241546b5dd1dd724e90689321a2648674bd1323883bc6ab065dd6d6a45c4334d11830bb9962ee739a2d185ecc89de34c60ce745d990d099351cc18758d30eb2f4454d161d79)
(br 96
(k 7 11 0x2bc17a5b827d772ecc90368d117a618d68d132cff06c4c33fc374fb3a41baec8d89a30b51aa375192dad68a51990ee96d2acf908fbba5b4b9344f305e9fe09932c5e84f87311e17a7f9f6d88a58cb0ff18352cbd68c2dc2dcbd06499f27ccb61ceb023ebb93e16e3e4d11bc37431eb287592160c3b12105a9f2688defa822e1849f166b89210dd3448907c9860b560cd118345c1a2c1b0eb9851d6d01fc8f344f909d0fe55ce92f4e7)
(br 102
(k 7 11 0x1b4c93ec64461cee97232461c6a8cb0897745e4716d43e4658d56745e47c87cbba2f23895a7783fcb70c39f21968c94e0c9594658bd30c2145e8c92325a86b5b107f232cc85eb0ebc9d6195172cc85a9d909316e688a53e4344c3af20bd3b2d89790ca912cc86c4f9005dd0ab89f1ba7c979154f3)
(k 7 12 0x8b3bcd102f4cf05c88b2b4d13bcbb0be85f4ef1e6559870d128d9f0bb3323458d34c2f25e9d61e6147344ef1831de2ee73976067a8e5dcef07c97963cf307ca8e5dce734c32417963d730c961cbd3ad210679ce46c1923cc7399e1722645945e9e62da6d4e73e4d30851ce33c244bd1ad0f917a11e2e6d68bb6c4e48921e4c93acb5))))
(br 198
(br 138
(br 121
(k 6 9 0x63c1215f58f70cb5863dc32d66985e4efbb215ee1b560cb54c3065e8c4baaec82f463d2110d6b61c2caec9c30cd09319669870d8f32261caf5ad99)
(k 7 12 0x1d50af34461d9916b3a45ccf1033ccf874baa4857d63c33c30ec792130d83067d736645f4d30bc97a17665b0ea981a2558b91d2c8833ec7b32b9832cab06a95610e0361d6b3bc2bc668d30b59a64c8b59aa0b59325781a257932c49ba3a4fb1830d994a0ccb2a5e573027ca532d8763c32d7d54ceb))
(k 7 11 0x374d3039cbc932628c49792f4eb01dc659862767d9d61fe32c429ba0b70b723c7f9d68c8b90beb26bc99a09536a5c85c45f4b89668b85c4e753ce90a78be6a4b397d6243a42e474ac61d2c781d2b8b1ec197d0d10e75ac2e6678e71a68b966d0834463d1724c16ac4afa17345c32cd13fc0d10cf45d8f39c5cc658e73fcb30d111b08da2e7499e52b261322fa6c4c30cb1cec39793acf1))
(br 144
(br 190
(k 7 10 0xbcaae1af6ad7b17735e32d8718706495e6e9f60c99af61ccb3ac312d783549d0cb2d58f0c48f92d4cf39c1935e4d30668ad1327c865b26d5845436261b5ed5af60fb0f930dab1775e5630d50cd31ebb8e714735e64ccb61cef)
(br 202
(k 6 7 0x28e779630f31993ad6f0b8b5658c3bc798eb5bdaf07995e1ce35677ac6c8832cef057b5e18f2bd773cc73816e3197a28e658e73ad87)
(k 7 14 0x1b5664b58b7b62b98d58c7ac61772bc9dadec88c997761c0c92bcc30b5ade5b86084099a1a2375890b58d3454455992645dd791f2798648a5b4617a4ecfb2f2196c39d61c763c678a3b5e738578cc8af5ec5bd6300af34499664bc86ab128a8669f23ad730f90af71c618649a21927db5e18351c32d6b16b7d4d799304c88912e578e75dd873bd9d)))
(br 138
(br 117
(k 5 7 0xd319e19a1ba42aca12a19e7caae0fe16763cb699d61ccb0a5176176b28318bb654bd)
(br 121
(k 5 9 0x6989a1a6ce9650d3754950d33e43e43e5b116b78434d650d8b0eca97a1d20cd1fd9f1655ed99)
(k 7 14 0x30e5a80992bc3aa4c97ac482ed6515ecc9ba7d814732d872e66885599117b61d990c7b120d3265b117b6641a67c8bdb32625af0d10334a3345991f2c883c49933e334488bc8f92d460c32d6b5ed876742d62bc6599f2ae6884897a1a21a2fc89175430e7c8e96c415651b32ca8312688cd2ae5781a27c861972d886c56b2d4d305acb93aa5197b665650618cf1a60d314a2ece9754951e11876c4f95f4ef)))
(br 120
(k 7 10 0x1a132416a64b920d1187324324c1774b8b5215a5b43a50d0b95c41a61a4c90304d3324552557d06898217a3440759822a92ae48fa83ac95305a93247d4d0af2ce832452875982192f690a3125c435431ebb9a24c8bb98910a0eb29455325d501e668912b88c93347c4a5987034464bea2abda19361c855b599)
(k 7 11 0xc3870a3202bcfb2042d677ae2308204f31c2689121f6186758ef089384c9077b226bc8f8345af55c0a727c679d63bd733e43ec63d7b03fc77b7e688bb96f18f2eebd9f6d786896b6440933ccd10ff3ed4b5943260ef6c4e1ac62e2abae61635cc5c45dd63163192b79f62e23e4d16bc29c1ba69c44ae67d83e475ae647dd561d95))))))
(br 165
(br 125
(br 96
(br 186
(k 7 10 0x35a34c24cd13cc27c6486158131ce90d0ad228e6a49906395e1652bc5b48566417f60c4f95e8685d97a649ba31e0c760d5f0324bd60cb29fe2e619a18c5cdad0c7605b130ea39d60c189924c3e4c3166688b8868bea0b30fe5cb4e09d3a4bd31ce7)
(br 192
(k 6 10 0xdd60caf8c1b3a5f4b286e95f2fa5945f4375658146d0b4a8e30651d9d0e71bab290a05e8b1126649d62d218a7c9ce5a8a38314f95f49d)
(k 7 14 0x2e22e2e59931476141fe75aca1575f42da739a233a5e855d8f06ad5763caf99f5f439d476141ce7c823c59b0a74b622da2f45f5710b93261ba2bc73afac2b920dd13713a738fe0af3cca314714a63b328a80ff5959334409f57c7faca758649ba1762fadf8beb561723fcb9985099674beb0618ab29ce90839da10d1ae616a73866b0a1cebeb060cfb5a173215a1306b697d046db32758551d69)))
(k 7 14 0x73b46c1868d8319f18f6cd476143ac5298f18f6ccc1b1a185724604354e76cd7d0dd0c346c55c0976354f2bc2ecdd027d5f2ecd3030d1f2ae478bb0569667398e748a78dd0132cc98a2f4e731c699e61d934c30c73873abe5d8619570b339c39d69147264c735515029c2f468926699e690830ce70af46c31c6885791534cf30c48b945455c434e71192f569354b5069a8e1f2332648cc9c28d8d50c7023c9334caf3cccd))
(br 139
(br 115
(k 7 10 0x33a618d31832e268416a59b1e29e0cf34c2d4b377c2e4b4b8abe9aa0af1a68a829eb198f30c5a44885698e599e27483449314a2d24e85c9692d4cb024cd309d32ce90558ee604c517d3262ac5d46a4beb3a6191e1260f75f432c932d424cc72ccc1)
(k 7 10 0x5d4b39862d259c6299630a3121b442b0208f30c65aea7486a8d118131c23658c3a58124c16a54cc30b528cbd1672bccf3c431e5984d98219e2ec6585d85a4af2ccc137415e5d9c21760c654ccb354f7032cd53dc2cc5a4b509315e35465a2a70833cc13a455c55c7918f06099eb9b5a166304d1057966635813c4d3))
(br 195
(br 115
(k 7 13 0x1a64c98a7986649932c19630cbb3a414725c7c9a63ad210d50eb32cf10758758f919d7ac8f3cc21a624991726596a2fa66417d2d4f91d20f95f59f0c3196bda2a0c796a7c8c2b3e18a75b020f93152103e4b533e5ed1f0b2b3211e7c8b931430ce97ac62cce97511f595730c793262c628e9374c1)
(k 7 12 0xbd98217a56cd51a12b66586185d4cb304e90cb19a6e823c7faa634c51ca99967b8698ba96a060cad1dc9f30c23c17ac09ba334a705e98674828ea993e1827f854c479fe5a86144389f54c23c9329c3664f95b1bf29cc332ceb0be9ba30269807c91eec8d159431eb2b026992618614e34cd10d11a6c097a3b2604528242b39ba53814ec78973546991e5784782bee98f723d9d1813146343459918d165664635892645cace185604e932cf3))
(br 167
(br 115
(k 7 11 0x30a2a85a4b56343cca501166aaeac68bab0ad98699850e95d58f05d490b0a3123e58d6cc3c45d4c16844843a47cb1a0c13a47caeac7ae209330412231ce930c634ba9e6c18242c9926175305a11151753058f594614354614e919611f2d4536ccb884548f9aa32cab0d31752d447cc58e9454434f177c18ac6847c3158d5a4b50d523e62c74a2a183614f171422a5d4e90b29a62ad8b3057d)
(k 6 11 0xd33060bab4218b33cd38749676fd7d55c62cda9830b491b3c28ab0a34231630c57b06ba8658af1690c195e3ddaf3143c2e18d302bca533cf13a40f72bdc3326b3b1ac78c6863daf18f62d75594f3))
(br 104
(k 7 13 0x24d1b18e17a2bcc30af019cb924c24d932d42a651d9334260823da356ccb0cd3740b508b3c4b33541a6788b532c19959581059ada17b665654540ab3e5812d4c10c0856aea6080f1156cc9aa32d150c196d18f595150f95d4c12643c460972d8860828e479826986259d32da339c0ff3044cb121a63c4166b28cb335990609323e5810664c596733c664b33c41267c99ac685d424d9930430463c335a12ccb905d58f2d418d2cc93334f96c4f3)
(br 209
(k 7 10 0x1756b45a4cf6745c414ababde30ac08ba982748f6836b022faba86599a6e83042ea609d249814e868ba9d26097a19a15f56cc113a659d621a18232d9d0679762bc29422cbd3c414a8a852aea609d273832c8f18b0cb23ccf0e1033c33c8f674869966a9ee0be9810be95abaab660857c8f18d0beb1a7b8be9827f8cf32ceb1751571a66a8c58126479a66298215b081112b4b3a434cb39cb5)
(k 7 11 0x5e99e2ea609d217d5d432ccd37437e609653060d629c182678a732c1aa34cbd11b2bc6f63c67474afa0996746282bccf182749fe7984f864aca0569e27482ecc0b06192b2982498668d30f95d4bd0c104c93eba996758314568c13e41827c860b1e182498ff2643046291f2e424424c990bd3c42fa34d150755d4c13a4e7)))))))
(br 163
(br 186
(br 182
(k 6 9 0xc383edcb0d498285b5662c3ecc898b78c63c6559154c3e46c4caad20eb6a4e598f61d830d11a93c46a431ed6ad23e4b50599ce0bf9a27381aa5bb1eed9f634e63d8730573)
(br 56
(br 188
(k 5 8 0x334cb05a9a673832c9d0bd2d46b43c8d69f62d41e4a7334eb0c095746c1d66a4c99923b26149932cf1)
(k 7 12 0x5a8f10cf1aa18421adc96a19a3743548f0d519673866866962196dcb5aca8374c119a684588f21a13c47787d9d62c83dc73a9e1e23751710d0caae660cbd3ec695a462c8685399a10d6c4c10b51821ad2f422cd121a78b721822042d4788c12f468b5207dae633a65b5a1ba868478a50ce96a36260b5a5ead264875861ceb46c1a673866864b0e7596e1b13ec344e7304f9))
(br 42
(k 7 12 0x3441d25e93a0c9132d485e9a27883e43ecc92f46899a4840e732d210e73441e23a48f09939c264739a2fe8fa05399a7582f4669d6355d90d51d2478d107d97a34432cb539d0d0608bc94a7585e8d108f1a26a9de182664b49ce0bd1f6609d2ce86ccc9bde6041a6d99833ec6c4dc8f901a6dcb66c7ad2a78265930cb54c3b27c96934d870b10f12f40cb22c7db8a0f25399abcb0a0d12c45e8a7a420af2dc6599a1f617a308d1304dd)
(br 238
(br 28
(br 124
(k 4 4 0x68842a420eb2b4b50698e62e4c1)
(k 7 12 0x5e87518236648445992dc8c282f46e982d08908ce91664ad20cab6678837517305991ad342366485b907d8cf17939db91d46e43543ac9717332d69032ab49a15cccb236bc916f58608192c3ab662c62de30485151ee379a70990f7325d511511f7cc3acbf1d93ddeb6ccd30eb0eb2d4354c15ccb70c2873b5edc86855b366b48cc9732d2ca83a4c716a182182d7860b3ab4a2e1d5242dc8485b922e33a5aad2c3831c730bd16e908b55e593))
(br 14
(k 7 11 0x6541a278837517304990cd1aa3043347887d98234853c205956b4528a79ce44ad20d1265790678d33c430e8f8fb3bc5e45b88f9872f2c99ce5c80c70ea4cbaa0c7265933c418e7ac5b9f6609d21a20dd2dd210d32d42dccd0b9304f9)
(k 7 13 0x19d2f22e47484491b16e3a4216e418274889061dfd2f4c2972d081ba60b321d25e5eb0c395b31629e62de30bd1d637474b666982f4659d6375732dc664748788d15e5932640fb2b4eb1ba0f763c29ec795f19d5a4bd1b33266586e8334fb13421cc586eb9b5a0c39d6458cd1213161b59329460c32678ae6242c3b0203eb26789a26486e8ed82d4c95e40bf3ec5a992c39d61a21823a4d339cf9)))
(br 28
(k 7 10 0x17a3741a6738244bd3acb71aa33a39cca88f8e953c56c3bd9d1d28b8ef8c1b3a0b9b62332ca966d99f68a8344f91a92643326eaca18545c7d8eb14f30e73839cc7375b91870e740a2287cb62345a13040ad32cef0bd3ac31ee29b939cb5)
(k 7 10 0xbc8f90e910e11763d570e93bdb91d5182d086886ea42ca8bc80ad1e5793ac5e4ef3343b67d873a9e0c73a5173060d0c38c39ce8f8688609ce7d86555f32211761cc13a42d466af2fe814a8b98214a6047490e0c13ac73aae3541a2568bd2422d4344cd3bd9d))))))
(br 192
(br 96
(br 116
(k 6 9 0xc90b319269847a1609507a1b48a8c3861274d3614be8324f909d042dd51e9274d36cc1917a49d68d850c55f4fb)
(k 7 11 0xb696919218562c8734c324cf00fe59a2e55809931d171695acb33fc17a3481b4850ff6a4991927d9ba0c28bd3ec3edb95a42d65a85991e1a64e9f216b2d430ec293a17a27478b1e0b596618a5acc38b235a154d16650b264e702f5ab09362cd30bd6cc1a762db30c907318e428b50d9b0a4e9a60bf324324ff13ab9bd20f934c3e42b4bd325b11d131e0bf3ecc961ceb))
(br 90
(k 6 8 0xeb34c34413abe87db227c83e4d339c3e45e8325692fa4e8c73acb70629624642f4990f11791792f4eb324cb)
(br 120
(k 6 8 0x1a20a70c945cd317933c68a361a21925a56b0649a2d78344990d13251f0ad0c927417a2b4996157932c0cf0c99a6c29622fa64a2e0c70bd32d85264e9)
(k 7 12 0xe13aa6b49503acc9314bd062b5a38a18ad49f2be82c4d318a1627480d36cdc57a4ca9c2c28674d117a1d660ce489d0519c92dde719563d9919d0e733e374314519c2c2860cf49852c4bd5a40b30bf3dc759c28d812a5989d38434c68b225b9f21a61f6599d108bbd20b10a333e629a67cafa6541d6c381465899133e69a2e09334cfb614e94540f908a9a24c9ce0c513ac384eaf27596e0eb1a21d6bc9320c53acc932d21))))
(br 180
(br 202
(br 90
(k 6 9 0x64b5a7597a1d6aba360f231e4ecb9b5a0c5204e707592a7096e08919e778648bb8c67584088939ccb02ee7bb3a165ad064b3a9081ee40b3a5e8324f7434d5)
(br 102
(k 6 9 0x7788f85b83bdad32d79023e589de6583dd9d3556b22c3fc1e4eb1de53817eb98ab9ba2e655ce12dc34c708f7354fb)
(br 78
(k 7 10 0x1a6aba360eb19262847c22bb2434e132c2ccec92107d9ce31eecb0a1f61f6388c56b4d50709fd0e12b5990d54841d66483a4c9154388e1254850d30e932c8f8699ce0b338434ce945c192165990709cec2870a1a7d8384630699c24794eea85b822ce70c719229ceb32c1f6c28c50b2224d50c73a4bd)
(k 7 11 0x658e92f412a5887497a3543543d75416d3242cb321aa2b4950e90cb045996f99a61963ad870cb46cbd21416e32c53baa0778e72bcc71d642a42034c8d2c41aa448f10dd1aa4095a14e1bc5addb14662b0a07920410a4095a102164b16640f262a420dd46c0c522cf73546588d8b21d62bc892f515))))
(br 206
(br 90
(k 6 10 0x6991b5e419252b0e1ad14a5e8cb6fcab818edc8f93046581f2bc9a6ab9ce047875bd26492a0af46c31e699bb3225b85b8f27c9c20cb22408923ccb3241661e444902738e13540f233c449aa08920434cc932cef)
(k 7 10 0x684e914e37e7d83a5171f60e945c68cab8d53ec3d75429c30e74a2e19221a3558f30e644fb2145ac3aca74841961c2354f70bd34d170cb1ce31c354659ee15a2f43145ebd232cd35ac1466a8eb18e17a699f68a8354f7090996778294eb07099677af20ef6643bd790eb1dec394e0708d321cab96e3043dcd53eccd))
(br 194
(br 102
(k 5 9 0x77847d4f01a4ef1d6658b75e48b0ff1de06594a1e5793aca71830abb3ed185b8698759822dd3b6ccfb)
(k 7 13 0x3ece90eb76452863d4f39c9083b2c78e753cf10f70af1e41661f622bd21f618c6e4b96c5d92d60c79a6a78759f673a2a3320fb39c3bc7d881354724cc9c2059b1e6a8792d61b329e458639a33ece70598f934c63cd56b42911f0f74ec47cc78c7916a787594e16643517035e903ac0c153cd339de91a418a34868dc535a5e90203058f3c2d699934cf91841d6658bd1a37141a6c7b5a1c5835995e49d))
(br 190
(br 208
(k 5 8 0x3e5b90305b93e5ed35a0cd64c6b5837941f26999309d93ad689db4702864cc1afe22ee389d9eb68dd5)
(k 7 11 0x2d48f87b8e19a69db3e1174ed930c10c13145a9c90c99537a4f723610d68de163c13b60cd1b3e0b55dc3143e5af21a60b261a30c16ecc19f240a868668b56b44346ec8f0f939c435ad7558f6c416b029d51f229ed79ad0c1a1a08b982c99836bc3062dcc16b58f0c3aa6086a2e60b2630ec1b3e2760d32dc3ecc139c484bc8668b5434cb68db9054e051cb8342d669bbe27660b3e61c30ec1819660b3e61da363da9))
(k 6 10 0x53c3ac39d4f1b917a1b40bd324eb0c9374853ecc10d098a30ecca2a073b3e645b1073b721ce7c8739c52f5a9039da360c2c464b220c93040d5304fb3ca232e297a6e58f6b4b5)))))
(br 195
(br 144
(k 6 9 0x1ce8a8b91920d33dc7582e64c9560b923cd339cc10f7045499172699ce0c9264539d65b818ab299f10d18aca93211e1ee8685ab3a1d6629922e425c528eb5e4cb)
(k 7 11 0xcf8970cb37475b2a12206590e62cdd1de518eb674344d8851b860d31267d84994e75aca0e75f4b681966496d2fabb98525c32c739d612e1ce75839dd56147b56d664f10f905585c8f934cb570c5cce8865b1e1d24885c821cc79a67c96ad88738cb05eb1e1f25a9a6cf8674bd065932cc8698bd16e7c8e93ad15))
(k 7 11 0x7599529c24c70cd32e67d8779a20b9bb23a59530a182be8c284a9b3655993c439c7587d9721f674a2a1961791aa51833d7932cef0ca85dc991559916a0d332d7939d210b2b2207795e68b5e1f6345730c19733ec5cca703bd9d2bcd17e406090a7d9ba2e675abe3421d2ca866b0a1df156ca96d664f1185173172d487b8ef1d67c8ab8af3a42d61dd6507b868baa518c72bd994543fc17328cd53dc778eb4856f)))))
(br 157
(br 173
(br 198
(k 6 12 0x11712622ebe86985ccbb14634cf75ac066b5634d793ac16ad788b9d530ab79ee5b86bc329cd18a77838ad6af27585a838a498b740ad69855e4b59a60bcafe2f2d39deb18be85e48b9a32d5af05ade52d59f3dccb)
(br 192
(k 6 9 0x32abc873ad669832cef1d6908758192ca9a33acb702f49939c17e5e9d66596a17d34c2d6699d21772da1a2ca9921eeb58b5afa659e219f0d12fda30bf1ee2fa73a2e065ad218634cb539c34cf75acc1)
(k 7 10 0xcb1ee196779570eb5bc0cf9a6c293a16e19567ccb3341a6738196cab3e7bad607b9aa7885f8f717f39cc145c1ce60813a788cd3bd6319f0cd5e4b59a66181823dda3624b6835e8bb261636bda35f40649962de5b9d66985e87cb8a0c96bd913dd952d569)))
(br 171
(br 120
(k 5 11 0x39c25c0d3324970f32959d2be5f5770d316a0fe2422f59d30d69079ade684b697d30417a698b50bd30ceb)
(br 102
(k 7 12 0x2f2798c2861b5e5f4ef19d1cf6541f62ed9568432ae79635e5690fb2f21d63ed190684fb3acc10326b7b1e14abb9f63441de52864bba2d25ddc55e59d0bb9f6366bcaca0893bcd9b2acc85a48c9d6053b327585d9de658d501867794a345993cd8d)
(k 7 10 0x654f30c797d0e2b5ec2af21796cd9525c31ebc97d0ccaf2c68f48cb654eb067cb787c94e699d60b792a12a5e8499f269ad25a830ce71790933e46e9a690859c34cfb3cc6245297d17d594e70325af376c98dfb321d60e92dc649a613a79adec08c789d2da0eb324478d567418b7541f63ac73baa47b3a5f5a15a4c1)))
(br 198
(k 6 10 0xd106199a11f0eb1f2bc92a1a2ce9a6c78e4afa1720f71862d59522eb49aa078932cc80c53ad211e24caf214a614b90c51b36541621a4eb1c2bc9175a4cb)
(k 7 15 0x2fabb8344cd6649081a6c7b2a05f9aa5d8ef1d6c1816a5f4d33cc0f718629ccd077902324b5674077902324bb2f4d683243249763dc33261623259965464c3ac618a73358532d795a40c7b0abc9210649653acb505a493169324ceaf2789960b513a3c58f0d35f4f3029ceb30c6891730581))))
(br 171
(br 169
(k 6 8 0x3c42f27898e18527c63c5e99e31cf302ec79af26885d858c9333cc30bb16333cb53bc1812ead196a14e346498bd30c664335750e11e2748f35e4eb)
(br 175
(k 7 10 0xe9454609f60cf22c668c69f32ea5b9d6195067833cad16eec926bc9d6b98b98d7867cdd68cfb06092a0cf294bd3ac1f28a8e91750bb4843e4b52dc6fcb2982739860cd5e46cc31a62866af2ec9f218f2dc678665796cc1d65b8304b531da36bc2decc975614f3)
(k 7 11 0x304c3060bd25b830cc16846642b45bb2a16ec68609d6d98d38635996ccf31a11996cd0b0a7b5e70c1a2cc86659531a61b6633e0758cf635c946cbab460cd6559363c18f5ec2ce7590b0c139db330c1d66558f1f319959db33cd650b18b198663c18261b667390b0c09825ccd58ec86794a604930b5175304e73cd7d)))
(br 167
(k 6 10 0x10b08db1a5d40cd635872ea6187996e1460e930cfb0c19467b8ef2bd8f07792161c3757503227c99a79b1ab287882d6608b76152108ab0abd81633565796e15e74a2a0c33a4f16344644648f1f65e4304e95d4e7)
(k 7 11 0xc3192758384eb0c93c430cc13a4604c696b07f8679d6749460adb3aba98d1822f25ace92157305acc33341ee214dd064b0e75982b28374c30c713a3dc3358763431c788b56041debcaea2ea4645c9aa0cf69c61c9f3a416b675810e90c961d75304bd)))))))
(br 163
(br 190
(br 181
(k 7 10 0x19d077a7639c1de538b5784c11951121ce5a82d4ef17f1de7399669821a78b3e1a6196738fa19f6dc5783059f33ad49952d4f71a907799af8842ccb17f17f2f46a4cb1ba73b72362695650c12d23541def299a2d2ca8dbb52ceb0e19e61c3e4e59930c90af3e59d34c394ce91f2dc3943951f08a9323259d32d81)
(br 188
(k 6 9 0x1ce608334cab8639cd31951de1a629d0b3940bd33cf71a3326698608659a6538304e70669f23bc739a65aad234a34ac29930334c17859f05a8c7ad256cc16a54b17719638639c39ccb6a416a29cef0b570c63ca533587)
(br 195
(k 7 11 0x5c4335b91816a41967b8d30609a677992023da92bc35e5789b34cf303ccaf3342bcd33bc302f4811e79b5ed49ce7c83ccaf1960ef63cd50e19813cc70cc09de698778cb1aa2fce75a41151f2699e61f27785a4cb2943fc50cef1d6f781692bcd31ba7983ccaf2ca778eb70c3745b88f99d32d8129c6046a8d88c59a3604f4a32073922295e53023ca604b9181325c90f3079a32e18e73020e7394604b932c3acc96e499)
(k 5 8 0x7396915b3162d2ceb02232085bd232cd32eab48d4833c7785e9ce6985dcc93dd692d595))))
(br 194
(br 110
(k 5 7 0x3e5810394e7465950146ca8f95a4c553c3cc35ab483cd870b7654d93aca7)
(br 102
(k 7 10 0x3ac11f32cef1650b93fc588b49967983ad6953c182172659de1ad32ceb05c8c38d2d38348b135a658c3aca79af24583541f2699ca85847cd5182047cd524d93306519de2961262cca527e7594e02e4a3354224cb3bc6e46c85ad870c3b3a449f25e43e43e59d19d6b5693ccb5)
(k 7 12 0x3e581075ad2a785a5815ac2e434c72b02bc85a4e894a2f21798344d0d22e26c9722d2ca8e886cb92c093a3a21aa364364b51b9395950e518a365810394991f2c095a0b58f374cd99ad1f230ee8b022d2ca93ace839c7294a1d63943ac7284136461cd18bc86cb0e5a59332c5a4d56550d)))
(br 186
(br 110
(k 5 7 0x162b48c9032d693aca710d0f22c42b4c90579e63aca761c286738759923e54f)
(br 134
(k 6 10 0x16ab49962d26a83ac39d6932c5a4d522c19234a765790eb5a4cb169355930f716939c3145e9d65bb2a0cb32432cf1179112738305793ada9)
(br 206
(k 5 5 0x1796045a4655871955e49d1793022f237232569654bd)
(k 7 12 0xa50c9b02758e2ab64c82dd4f19316ec39791710a9b728ab525c80ca798eb6540eb61d8132adc87990b6a4c90d89a657c172678d35e41923cd811ab0d571434db96a5873e41b9744c0a9e3163aa2dc6795b1f2c0af21a507c9ce308e530219339da953c69456c7cb026a5790315b93526497917318ab4b2a5e80e7315a96bcb48d48afb3218ab4b2a18f05e9d6ca99632a698cabba0f934c3e4e731579275ad))))
(br 178
(br 102
(k 6 11 0xf934c638ff39420cb98688629725e47c85c8f92f2b99460a71726082d4f9354d33bc53c4fca73ac3e433ac39b234c39ac3823cf95e48b018b3cac8bba316ceb0e7c9792d45e41a4d9344f3)
(br 134
(k 5 8 0x61c9117905996e6c81f4d919332c694d53dc0fa6c8cb3ac364658d539595)
(k 7 16 0xf69991992f2745a52e43ac1b4cb0679a279b0201a5a57e4b901f2df9cb6d408ab0e758e532c3146bdf30d9b5e8a85c8993e4b707fb0e7cca59e6dcb260f95e4dab1e0e7464bc8ec9920ec9e6c38dfaf27cb4ac08728cf2f22323641d64c84ab4a104c97643541ce4c89a365156541195bd950288f92dc2d43e5a50da79b02d697a3a22f22321e61b28ab725e4bd6559d)))
(br 202
(br 134
(k 7 10 0x1932cce71d60a73aca30764d939c5a42764b8cf28cf73541664c85a4c704c85526c09961cb31f4d939c1b26a8b98bbb0e1aab49560d139c17761c7d364b33dc1b2a781f4d929c31c11a298e50fa6c9327596e0b9b5e1af5c4ceb26b78289d914a37475b0e02bcb5354f70c70792d4e70c518729ceb5a4cb)
(k 7 11 0x1e6034c4d18ac393273a321873ac264e73643642d4464ef1d6ee99a1ce3642e6599431121e68c83cc81365dd0cb1d639c162539e6f69ba06a9e615e1aab59ce11629cdd19a8c854db905397a2d5a9061cb774c6e9ce3acd90bb9a63dc7a439da317363caf0f73726042bd876dc204c55a59d))
(k 6 9 0x34c9f8499de669811691de39cd1040bca15369cc1b021f2d483cccd1a52d2d4b7231e60cc08f49a93140f32bd7762dd161c2324c86c8b73e43e5a90b50579f27799a0d91bad4816a6caee34a7c8ef335b90cd5c56b))))))
(br 157
(br 171
(br 190
(k 6 9 0xb93046eb56356ca8728bb873982b28324698e51ce608dd6acfb1a732a182193294ca9ca658c2a0d182654d30e50d3aee594ef33579)
(k 7 11 0x73839cb75dc1f6b79ba1e63bc4087395b0cd304b70669e60609f6669de64aca0669c93a2bb87daca654b70f30778e768c7994a0c31ba7d8e70dd3ccb771464c186b7979784b186083bcfb7748687d9bad5b1ec2839cf32b61e639cad8ceb626186657715b64468ce2ad2688695431431437d47f169675951a70529e62fc63cc30c99ca5bade0624c15dd5f068d777243e5d132ad29916ac30434c364c1325653ed6d))
(br 173
(br 188
(k 7 12 0x1d61de6199ac297d0344bb0b10c0966859a63dce50594b11a6af8c50c52be61859581264eb2dc1b3664eb1ca2e6a9843df55ac17f604997141b2d4b1259421e4342951f17e7282dc23c991865f9d634e77b0a2fe34e5fd631a713230d8d5f4cb)
(k 7 12 0x3fc65ada064cb7394cb031a69ccfae660cbb394ff0354bb19636e31ae63061a72fd9328c32669d3f33e699ee17330c3c45b49967430c304d3314ef5ac33a1aa7b8ef2ec674cb0b719602e4ff3dcbb0519ee5b83dc8f32d8d34416e3dc779760e543c2fcf71de6596a0bf3ac314ef30da3))
(br 169
(k 7 11 0x5b430cbcafa0f3196ca81aac1b2a18f38664cd35e57d5a42d4b2869afa2d216a344bcb2665b021b20ff35434cf30bd1763fdf525432cab05d9aa0c55a4cb6cc0f72fa699e61af64ccb1c935e3e4196cab264c834cf319332ca75e41ca7f8c494a1b26e8654691b3065b66ca9623661eed1b12b49a207c8d38de7983c8c1b621bc499d6c78758b1ad2be84a9c91ce32c0fe725993cca530d8d)
(br 161
(br 198
(k 7 11 0x6657363c31eb983958f5bdcb1a3095232ca8518b73edaf1951b2057b2a5b5cb0fb6bd893742cebe85eb2a0d51baca8d20d529c27c739f62fa1ceca8a22da18639c6ab2a34bd20778f76fd9f3060d133ed9b2a33ebe9620dd1af2bcdbb2a5b5895a45bcd78778dd05b9f675b1e0fb60db30fb5f593)
(k 7 12 0x7b9ab0bb9ee3ec06cbea2559963ceb5bc2eebd863dcb03acb70ef75cc7b2ac98cc9c531e64c1f6e482bcfb305cb6441ad1de7358f3ec6a42ad99655a55bc3bc34d1f0c91c53ec665955bd695b4392bb868c7d8dd6bc3ed936ac64d791ab2ee1d130cc1b465ad7b034d9f5e467d835a57d))
(br 91
(k 7 11 0x634664dcaca3560ceb124db1a2d5a3026cd93dc798629ce079ae6cc9690e71892da7996a1ee6ac394ce8cd595b9039d77674559366887f86986e89918ab99ee2be2cab98d33aca765439c39d850f35bc59c2c4265893dc1a6365893cc3126887b8bb264e76341b75cc699ee0bb5cc698b339c39c31a5cae6694f35956b)
(br 96
(k 7 10 0x63c5ddbf1a50e51cee4ad61fe0b5624c931e0b5624d15bc064aeed29912be7d8d16ac31e31edf87f98f5bc625ab3ec5b466866b921723356f5ad8505c99a19a7f8cc87799a6487b8f31993127f9a20669896dcc9b32066bf2c984c8af665910324fb335a55ad65)
(br 106
(k 6 12 0x17a1ee11a53bca5958d2e415f1a6579e63bccd5ac2e4c69a219932217f312d9b4ab285d8e29ee0c497a2747310d7145948d2658d0e71892d2c28ceaca5a87f85d85cd8d34cf71de5383dd0d049b125a58d34595)
(k 7 10 0x1a20b933a7d98547c2f45c8778f7324b5aca05c926d98c79a21eeb5b1a6985c85fd0b034ae6499a608d634635910ff19d325653341726c8d30c6b221a6b287d11666ad61a60c9674cd2d4af0d99b20e738a32464db3364fb05cc571ce6cad616d2e41727f99a17a27cf1344b3))))))))
(br 161
(br 181
(br 198
(k 7 12 0x2da3d26259502b45ebca5c85899a11978ca9874c65bc654dcb06c8c52345e86c9bafab2a1aa5cd7d03dcbd694694a50d96a40dd1b2fab0eb68b9b2ac4a2a0b996e7b88f9733bc6b4588d50b99ee365893cc1322f9a9047d95264a796e73a7e0b753c312778c39ce8f8cf98919f6557318967569)
(k 7 12 0x2645e86a86a95e2743ccbd6242247c86982e6c48fa6c9e60af364fb13ad482f46c9f2668365b931e0f972c3ccbd0d9375cd0e19ed362c79a36746757906e9cd33ac3b061ee3ecc1a1aca83323c58f199675870b8b32177304b8af631e2e2bdb4a0e74fcbbb0e0644cf3bc73a7e34a5ecc3aeee4a3e60d6d18717b0e761d7719f30eb4861d9d16930e8fb7e19f5a57918760d7d))
(br 115
(k 6 10 0x14f32c6349916918d6cc9305e8dd2da1ba2f5c519317a375b35d46cd8d29419360c1ba435af07899624d936acbcaea3065cc6a5af326c6b1e1af61c55c6bd872d45dcb48c7b1a2f2ab98730d7d)
(br 121
(k 6 10 0x23ec68688d799eba9d7067aea64811e1745297a32c9f0c316a32ccf0bb9a68fafa05f5af6accf19d2fac3816a5e91f1965386acd31d64f86adaf0bd34ccf5d436432ca72e619529cbe84c832dd929d87454655af6358f)
(k 7 11 0x16d36424c24c8f394394395571b267832d870b49a269d1f0d919332d4f0c39961661966aa3e196a790e0b30d934d9f27c32c6c99e7b86486493e0c3654186c785289f2658d36453c30c2958729e0a561d8f27c35eba8bcad26797a1872e6618618294a761c294fa85cc29d875d5d918764d8f0a753c9f0c7b1a5e4cf32ceb))))
(br 165
(br 178
(br 121
(k 7 11 0xcd6fd7933c33a688579f69f8c58bd05c9f6c68bc99aaf86c8364af18e9f8665851a219abc99e1935b45e4cd30461c37ec3986759fe1f65e42459d1810fb2e434cad63435a5c89fb025e82b4c31963165e49f19e1a22e46c86898b5e4ff0fb1a24999ac783bd871811f63266e5873e41811aae599361d890cd5e57d0166579f23ac68b623261de7c82bc7f1269f9f63b266464d7d33a13f2d56d61cc9)
(k 7 11 0xb930cef0beb121cef285c5990fb30ec48c4afa0ad3acc95b42e2b697d2e43ec7f847830d8f33c2f2518bc8c930cff3bc1725387c8c930ceb334c10334c3066986c1856cc33fcef09117d2e4e73542f2c780ff604a761ca783fd791ca17d2e4669822b630253b0e619d630e0cd30d8f3bc5b41264cb0217964cb939ccb))
(br 169
(k 7 11 0x1b30df9796a43cccd63c39c182c1860d9d21ad19861923fcd15b4454356cfb9621a0cb39cb568c3520cb63de745430463cd35a40c7b6665bcac9af21961e6e58758e70cb3fd9361d7d0d11fe39c3526058f30e26429c6798614a26424c529a21d6619ce0689161a2b1ad239c30c352ecb0e759fe6583e5ab33218f6fcd10be98132d7907f9b214e6583ac8f39d873cd8d)
(br 190
(k 6 9 0x7f8e73541d61f657b1e55c3067d97939cc11792d22f2c29960e73ecbc814a2f26797a1a6739f2f38698c7af2b4833579614f3)
(br 198
(k 7 9 0x63ce71fe061b1e758618bcb0a1a6b49ce30e1ce1ced99867f9962f219a7d85e5ab0c0af21a6334fb24db30d92f261ceb8599871ab5e4604fb6cca5015e6ca7ed59813fc0d170cc3ace2e232cbdaf20d919a5783e5ab34cfb63cf3)
(k 7 12 0x7582e45d39c07597ad6b063066194a0dd3ec759921867f98218756ccb06ca2a798304fb1e61d51f63cdd311f60c39da30758e730468ccb1e652b8a1e63024346e9ced980cd32db330cc18f33fc0f93348fb6a35abc8e88d52fe3cd8363d85)))))
(br 159
(br 178
(br 121
(br 181
(k 7 10 0x6c8e3ada0cd3e46cb3a2da0d52f40bd674d31b2b6bf24c85b8cf0d305bd93264c73ec6241f4669b25983e4cd1876559d7340cd6cd950d9b1acc8ca8cc9bf37266b3a06cb0eb686cb1a30e63434c458698facc99ac8830ee992647d730fb1ce19a6a8604fb1bf19eb39a6d295e12639a615bf0c3bca19219acc8669810fa6cba6598d2999195635670439bf2e66956d05b8f961d950d2b721121f23e8d1664cd675b7)
(k 7 11 0xd985c8ce9aa3658f0b323e674b6992166322694325cd334b68364ff18963d9d0cd063d9d23eb99ab26c324b3654b502bcb934c18e6c9fe0af36469b1e32223c7f8c70bd1666c85ccaf18e699927d85c8b9b3a312c686c99a132132df95f0b91956746258d19ad996e3122f433adc8ce98d2dac49b27f819a588b6932cc8635812dac4b1e0b333a16e1ccce9a65e96d324d1))
(br 91
(k 7 12 0xc70d91f20bd15a4cb126981952ed73364ff3940c96542f4b935417326d0d05cae65e87c8fa6c9ee2d621a5588310d1ee2d68f8b5976b9816d26444b123e8b934c34c6c8654b693207d265891720a63049f0d92f4d1031460932cc8654996241f4d95acb339c31eb98b99c36cc24c1fc49b6636653b0e53ceb)
(k 7 11 0x6386ecc9b1e172b59a63fce505acbb5cc5cca305c8cf5acd33dc5ac7f9de05ad8965499026c3eb26ca9b22e4e706fd9d6245c8326d8ad60c9ad6d8bd21e164d890c90e71fe325871a21a61923dc7c9b218a2e66fc2c42cc9964c8d39d6b6656d07d9f23bc53ceb334c1)))
(br 175
(k 7 12 0x3ece51d639c598c79a607fb567d96b5cc63d851735d434c2e6599fe07f966d3822d8d5ace73541b22f4346d59261a624d873ac5cc698499667396e0d906c932b583656f3565a86ad6d0d9634d1068b021a273bca3560d9634d16bcb30dd0b9ad60cd2f461cd93458d59c1b33649f0d939c6985b42cebdb1a6c8df98d2166995e05c58d6acd916b39cc73ecf3)
(br 181
(br 198
(br 121
(k 6 10 0xd30698588c79f2669f61aa31c6687c9a93021a6d99f61a636499894af0d10d92646048f0669a28f8624d10d51b24c9660d95c48586c9ce19a7c9893edcd0d51b20d92cc1b2c4ace6886b5d318f0d3605bf3edb7)
(k 7 8 0x1890ad0c52f4f282f4a75c4b90ef3343dc57847d8964c5cd670ef335950674d3394364538993fc2e6c4853b6e1b2628993dc604b68418b99328f82ec8306cb2a4ca1a19316958cab091173264bb314314106c49a218960469595264b339cb7))
(br 194
(k 6 10 0x1a55b42d2d699a0c09e65782dcc89e66c8b69ce0e71e6c08464cf0b316e3ccd95b43eccd47dbf0d50ef1e666833a728dd58c42c7d8a368c3742e4cd3ccaf0669aa1ee5b86e8cd3ccd95bc1de8f87b8ff3655b)
(k 7 12 0x1ce1ce6e89d034d876fcf30f30c3b7e7396ed483e4f302d5876fc1ced29872dd896040c395e5bcf93cccd0ce8dd3cc1ee5ba1aca8778e70cf19a798728629ce5b8c78e70599e66c8c88ceb0ec48739630599cec982cce72dc16a604d919e33433a6c8e761c33da53cd1f6fc47c3fd730c39ca3fc2e67c9893dcb756d6d)))
(k 5 6 0x1e20d32dce714e1ce08317b2bcd90c697264cd33ccfb))))
(br 169
(k 7 10 0x17d55c6c83658d0d9394ff0cf15617256cbb3dc18a33c6e9562d6599ce6a8738335875945e4ce8dd5d41ba7b8eb17939d7d3040eb61cbd1ce0eb61cc0aca17d39c0688aa64b726a433d792f5750bc89d2ea1d6c38344cf3dcbd0f11d631ce7068b266accc8db8f161cd9634f3)
(k 7 9 0x635832dc75831ad98c160cfb07396e302794bc839cb73ed8518f064cc539c394c79f65bb1ab5818d63d6b36661839cbd19a0f93143ecb7635835941de39cc305b9851f20d159ccf6acf30c30ba86eb46619f60d7b567d86697d5e4f357d57))))))))
(br 121
(br 165
(br 196
(br 118
(k 6 12 0x2443d4488929b8284539d918c9f8549a27f99e0c63446f5531566584dcc10cf324659d619e27e559a60cf34c65c214d130419e568d14fcc7)
(br 188
(k 5 10 0x2fad281a224d8f0d13fcad033d5326ec78931fe5e83e47d5f5bd0deafa3fd6d)
(k 7 13 0x17330ae08c2b5e16d30267864b2eb38558c7053956c786a8c727e0c759caf8cf6842ad8f24c6484fcc70128d959cc13fc5b41825e8deb8219b2ad6d59db134434c186688d94dc14e5e97d19223a325af31c2da6c9fe7d84f86c9bd67409f1fe49b7e13ecb86855f1b337ec78759fe53ace0ff4746343fcf50689fe8eba218f24c2bc5e9923fdbd5cc1d62acff5b587)))
(br 201
(br 188
(k 6 10 0x1471da2fa478bb866b7e51c10676b5e6382fa2a8bd24cb933c334304559da3620991da7a9465cd7d3bc03b4cf14e41b7aa984cafac783725c4cf1742da669bd0cd1c59d0eb1165681a266b420cd7658b304ff)
(k 7 9 0x1fe764dcb420deae6ce87fadacc85987786499e1561f4ff62dbf029cc7192dc869833d8b6fd1902659d1f4334a118b6fd993b4126324b91fe1821827f8605b94fc3067fb5e639f634e5b4c287fa3a1bf6b58b1cd11d7658119d0ff59cc5b420ed18b51cef0cb3fc6d462d9d6e43fd1d0a39323b58566587))
(br 206
(br 188
(k 6 8 0x5f5772d20ff6bc664be8ff5dda50c115e31c344ab17117d685773342bcd0834857ae2685b5332de87f87f97d6856d)
(k 7 13 0x578c11cf63cd906a95e64834d1918b324ed0d90d93fc324c73ec3b26483451d16737eb686899a6c86a8635bf5b5196840c15c423ab8b1e6c8990db8af334c91eb19a59c62dbf34413f5dcc91711920c1284335f90c96dddb20c284668de9776fd8b0559820fa639327682bcff04ca7e2eed798e7d89b86fd8b23ae88578d96e43b4be8a3c5615e4993219a2da335d30cd4dcc961d990f509333447431ccd3ed69))
(k 7 10 0x1852842bc67ace0c099eb39b134419e9b8b398b31ced0ef029d8f3bc31e498c92bcb90af2be639f60b92ee5b4334bb811a334b96856d804c10b928e0f92e58f1da39a4dc6399aec80f96cd8f5f463d53076b2e0a133d8f4dc1d36657714765cc76c579))))
(br 163
(br 118
(k 7 11 0x284c899a0a13346d4c5b020720fae0b22066ba21ea335b55c434cc28eb0c733c3d4c1644a96e412e33cd346432412e4fcab34c608604851966385b8da850b3a6499acc8698698cd61415631c658d13d46698206082c48b1e4cb3fc639d60c13fc2f4c70ba9fe31de70bab5e57c7f33d79)
(br 102
(k 7 12 0xbe8d50af0b31f2c5b32ce86a99919d1aa9f8ce8d9199354af0ab1aa62cd3644bc831d730cb15e2ac31677ae66a86798b34c61c65cce9d615623cd35e48b19d1cd61c33a17203abf26ab3ac39f233a0af61db16e59105acb3354192578dbb2a0c92bd87675690c3b622faceaf25a8568c10bcb6e62c62d6b7744fdcd020c7f0c5b0e4b9661122cc2dc9723c2cc2cc6096e3164b9561a14fcc7674d1)
(br 190
(k 6 9 0x19d1692acb99aa0c71f45fcbd39c674644c0b1669829d930e5b26dc96b1bd5a4c28464d5302c5b0e0b49a6182d29bd3d430ed88c12e579)
(br 94
(br 188
(k 6 8 0x608678d10c1364ff0c39ad6043ac698d90ba8ca3fccf6f5530cf0d311eb48de867b2aba834c6b146c098e3020f71a76ddd96942ac7caea18b5d5ad1b10679d634d756f4b9)
(k 7 12 0x61cb91ea1aaca97106cade3fd810b72760d561c47b5e055ade3fc6ab82598caa3ed685a8e6ad6de8ca8ca9ee32a51b3a0c734c688de8508b3654f70b5b7a1aa5c41aacead2ca946b98c3833aca9a22deb58ec81fe4db265adad37a37aceb0ed08075b6a64aeac38694debb25d56b6058b))
(k 7 13 0x2642d4951526c8cc8d2ba26881a2d0ad2364d51bf05a9aa344344302dbb5e1a68f8688d50ef34d8b64c62d7561c34462cd30f5302baaf20c13443d4d51a718162cbc9a6b582fe69b160c12e46a96a0b533c2e25c85d4b9304d35e43545e4d35adbd0c11aa1aa3e8345193a24886a86ab0e5e4f5674ad)))))
(br 159
(k 6 9 0x1da6d5995cc344c6b2206c9fe32259d872d42cc63c7fb225b45b56734418eb69f616733c6985b4ad16d344c73b589)
(br 155
(br 171
(k 7 11 0x19a7c82e4d5a3a14633a2b476b566387685096b3348b0b5b7a2d6d0aea6781fc0a310d972de77822c51b1e1a2378ed27cc30ed068a3ad0876876b86c298e0b5a3a2f4d90bf8bd31ce716735e6896e06b31c5e4b581523595a29c509da218bc96b16b2ce5e4590e716704362d6b1ac2eab58ed2848b062d6b1ac0f96f56b284a333cc1)
(k 6 8 0x3e419a624ff3ac0cf6f589604674d781ee67ad67c8c78ed0ff1dac49d6c68738b89790bc982219950c49da5e415a7698ed799e17d0ad17a7699e0cf3b4c93ad75))
(k 7 11 0x3e4d98669b121416d3e4d32643441f64b9a656859c7db421a2668344334fb2f2d096b5b42be3bcd35f4c1066992386be96b3542f4c982e657cd130430e539d6658c98c5989326608d51d6598cc9892f21aa5e4c987fb3ac3afa32a2de7b82d2c4abe538344b33fcc907fb2619329ceb3b553)))))
(br 171
(br 165
(k 7 13 0x332c59467683b4c30ca9b82f2625533b4ad1aa32c0395372bdc330cfb0d3018ede982664a30c70259b35e4a795a354d333c05d8cf1bd11e60a6e2e46ab86172355b363c5e45e5b35dcc33bc54c33c63c76a6e31c5f4b90b96cca998608f54c23c6298e29e5f4b6972698d50a7b4e1da3263822f58f5e55301327a8b95e4c134c54cc332ce7)
(br 163
(k 7 9 0x30472828ced31c12e3e4e51792a62be304c73b4d30639060d53341ec6798e17e1aa458c76640d55ac7b13e609461df5ac19a60af20ad33cb905acad33cc70498628ccb1667ad66a9a6778c78608c705c982419960c11af644cb54c23c4b85f48f05c91e3596e15317931cf516b2445c9820cf5acd534ce7)
(br 155
(k 7 12 0x136312569da28c15a354e51da6186783d4349825186698f05e5a75ad5b1f21426785f5791222e4136bc86491e6698215a2d6be8cd354c33bc2dc1de37e45ad63b4c1076982a9830ac494214248823d1d2e45f47c88e8b9304b730ce705c9ce13b2d672820c7f1767396e0e51ce5b85c8668b22c46384787395e19a77b861a737e3f8b59760ef5ad9758cc130cfb)
(k 7 15 0x304a98d506640f56bd7d2a6bc91e609da394354f90d50d5394cb05b9ca04891e609da2b6304769968584b835e5bccd23cc105ba1a061b5e25c334c12dcb93942e4d93ec1325c8bf85c87126c54d1517d5a4cb076aa631616eb697d2e4c116b354e70ad9923b4224cd06199a09956c244a70c32ecd33041da2f2cbb266581923b4c130d6f1b106991e1a67d95a16d5ac30d7d304b9163049ad6698be8645a75acc3354ef))))
(br 106
(br 181
(br 163
(k 7 10 0x18703e9ee0fa73bd26c80b934cbd3dc34cef3e418739cbd2fa8c8434669d93648c834cef0b93dcf964418e598a985698a19528d0d0d30be9a64d869aeece9ee0a30af2fa69b3a314ef0628be95e8648116217a434beb4273ad21323e43e4be83e4ad675bd1bd19115abe8738519ee8697230aca831633ab994634cef33599)
(k 7 14 0x3d4658ff0ff3dc3cae687b9322ee6dc344c50699de4cb320993d589634b48172699ca1667f821a1ccbb5cc26e5cc665936f4a30625a53262d44cb8669c59d9934cf70d336614618a69b7a77a7e1f20bb3dc73b12a98458435a11ad645630ef28c6186c8b71a61912d2c693718d5bc19ecaa1a558ef05fd0d24c699ce0d339d0b4fd4f))
(k 7 11 0x1893dc738a98d0ac61de518c353c42c644e70ef56c60c778c99830b7326699ce18339d0b53d3f0ad1de29e7c85cd956642fa7a9bd0da97a4354f32ab4a8e0ff61c9f827e698a33bc21ae88ceb224c85c5e90bab7ab496a0738b37a4d9232ca88c82cdbf5a4d151c18a5590b03264995634d0d39c39d370b48ef28c3145d58b34d4753d7f))
(br 101
(br 186
(br 188
(k 7 11 0x2c454a1aca866d536043ac69cc721a1ce31e75aa603ad0d5cca9b2b008a981d6b9a1aca8a9b7aea9161995cc39c61c3c8e7187604eb54ca104f9d616618e75ae634e664d32dc302db97b21a31c74ce699111f5ecc7b4e1fe3dc2f47685f9321461fe33def1e423adcb027582646397a73aa623a1daca98166593)
(k 6 13 0x53c778ed14f068afe53cc89ce23a5f4ef0604a761c2a65ea9e758c885c5932b65ccc8b0e322b5864cbd23aa79720ed05eaa6a79d62e634cef325b910d37a19139d6b0c9aa6a7831c75a1acaad223a3b4474c0ad665599))
(k 7 11 0x1567285cced3fc47c7f9ee1a61fecb9a73bc0c5304ed0599ca858a7867859a3a0fa869b214f166c986048554cb99ca7b818ecc8ceafa0c730483055bae1ee37a60b36182c3946c983fd875cc13b08764cab6645e57d34cef17d322182cc87f9935ec2fa59b020d12032d59d11d3056939d47))
(k 7 12 0xbe90d0b33fc34cf70ef5a431c3326c9ee1667f85184ed9934cef4fc0f71cebcb4e1fecb873aea1eec3aa61bd073d856f58965cc88bf8c5b961dac2b420e5396d09830c29f63bcc35bc394474e75d458c0cd3ed9169c3ec85ade1ee86a7ea786387281772fccd28ced3fc54cbe8e50bd03d4b5644cca3a6c9ee2e62e65186787a98e2e42fa7a956699de17d2cc5f4d30698b32f434c76afa7a8b91690c51a20c74fc996651d39d47))))))))

set_option maxHeartbeats 1600000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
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
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, true)]
    have hm : (mask true l, mask false l) = (0x50028000500100000000000000000000000000000, 0x1554001a00000000000000000000000000000000) := by unfold l; decide +kernel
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
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, true)]
    have hm : (mask true l, mask false l) = (0x4028000500000000000000000000000000000000, 0x41554001a00000000000000000000000000000000) := by unfold l; decide +kernel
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
      [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, false)]
    have hm : (mask true l, mask false l) = (0x28000500000000000000000000000000000000, 0x55554001a00000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed2)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2.result
