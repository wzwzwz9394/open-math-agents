import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 134256 leaves before the five automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 128 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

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
theorem closed0 : ClosedState 279 (0x40002010400b00000000000000000000000000000000, 0x100005806d001400000000000000000000000000000000) :=
  (br 175
(br 179
(br 196
(k 5 7 0x3045fafa0d7b3ee797755431eea9650c6b5e1ee765a37143b2e2afa1c36bce7977554b5)
(k 7 10 0x3520c79996acb51791fa30abd90af28cc98f316e78614c902fdab5e4b563418b2d59905a8c598579599214665a30d50fa9a9302da96ac6ad60b72843057d17d2fc3043f83fb3e30a334594c2982bd861599236304fd324634ec85baee3022ca715793b25dde10cc9816bc304ccbb2be8c68b6b320c6b56dab0209d1eee78e284cb6ad58d5b3e0b9715c35e5f52d5a7))
(br 137
(br 170
(k 6 9 0x1820e31776c49117716b2159f2ac67c0cd6c48d55c4897e0c5baad88beb32060b5e0cdb92d7c06468cf62455cc48cd8850f72f5b15e4b5)
(k 7 11 0x6a9b12746085948d19e5f8e286f8665a3794b307b35c2fa6248d05b9ee3048d99ed796a0509aa3624e8912fc2443461daa98b9714172d28768e1136da9aaab8e29a508b13acc8b2a360b9274a987196e7bb6218719462b125aaf22ae11a0cf305a52fc2f2d18c491a18f55d531a91c5624166768b764ccf2d56d))
(br 123
(br 182
(k 6 10 0x6498d0ad026d556bcc59be182718609ae1aa38c5c95516b312304d70b59aa714c4b16e48625551ae35e62de76b4b5)
(k 7 12 0xc36bd7b0a16341fde5060942cf868d8d2fc3546a4ad070b8a19e19e70b5e5087099904d8e22fdaf0d8b46e2af20950e434ed58f66b96a08b2ac26ccf84daae5f8668bd9aa0ab9ae5e8a99aa5f837c85177354c92745ecab98218f0bd625790c48852ee3586b9060625ab7958f38c3267245f5e56ac182d88be9c96248d26daf0e10c138c356c49120a12dc708d595338cbd05ddab6c4ab9aec581ae4dbca5dd972d555))
(k 7 10 0xed5e4b507696a6782d58909f0df2d5b155469c7586647144b2a62e5a73125aada11e11af59a30bbba6aab3e05f5796ac1c26648b33cb50f2942312bcb3e3620916c41c6bb9d61d770d7b2ac2e2c99b13125a86258b071b9e42874de55dd9f554cd))))
(br 170
(br 90
(br 112
(k 7 11 0x16d3f2245a11672922d65eb320a3122d08ab9672d6cc90a05116b6f5993542ae5f435cea88560da13f231615e7e58332e5e49158428c046b1e24bc22442f5993e46ac48859dcf1e6ccb42c48bc97b3320c7b5a254bd2744586b8092d09895dcbebaa19e428d68952f4f70b08d50cbb425ecbc90acd82ee42b424c449335b1)
(br 182
(k 7 11 0x9168418ad090a32a35ab882bd772ae226c983cd8f71454c62cc999f00b420c7bda55cf7664c10bba2659c2e26648917a4d8664c11992e24496e6a837d130df1c67b8c19a11e50bf146d6b1ee7851d131ee4b83dc5d1e60f751cc7bcacd870d8b037c8d19ee1b762922f5af59d89)
(br 189
(k 6 9 0x6f57d5843dc5f5136c42fa63daf62432e1ee61daf2bc09f6b4c19c6c78334890c928cdf26c3242f4d51cf1611aada99a0e363d130c5ac2625672dc58444c5860f1bc625db01e4df71c37d8b28cc5)
(br 196
(k 7 12 0x15e37d7751cbe837cbf63c0d72f449aee0bd1bc51817abbb7646b1e1ee2bc6f97951cbec062fa51c2f4899bb63d9b14731e4b86097130625c37c7386b9e6b3879873b9e25c39c79acf06828de10a730448baa1823ac274e7284c50669e63dc51c9706ed9f6543cccf59cb7)
(k 6 9 0x5190a0ab90abcb8a15e664b898217163c5ad871792e231e655b15dcb70eb2fa39c5dd9f079b6a668224d53dc342b5817ad0b16b0ace2ce3342fcca8b091aed81ed671ce3acd731597)))))
(br 95
(k 7 12 0x1571ce3ac224db1a50d8961234ef2da6483321d5bd3bcd119f077b2aab9aa1d60eb65c1e4cc88ede8b08790856647308d1464f98a0eb1613159705846d67c75850837b2a362469a532e362e0aae77834465cb196b0d15f449724d886888966589334354518e98e98e608d1245193e6283dcd29465b87589f1eeb69822da18a2dc63cdf0c4ace77b9e39e2cec4863ceb65d610c50c12dc2dceb1892da6f813e5e93a2bcef5dc91)
(br 85
(k 7 10 0x1de28c15ed79d61613859f03ad8521465d615ac3dc3a67bb7e362cf866b9ebd837d6b17b26ce7b0e19919a245890c4af617b625cf1bc37c342cfad642862451b8632e1eec4b3e14635e67d85312bdac2b387b99f0d50e2578354f73bc324df11302f4ef1c2b088db12b39220df59c354f730414e678df05399e37c5733577)
(k 7 10 0xaf1471c215c2bd5b60c15eb0ace136584db0ad9c21993849505797a1a155cc544c5ec1c2cf8d69af5ed890df55d6719f1be6d93a13e2fabd81b6ab93e0f32c24aaf66285845789f67cb73041e4d88b3ac216e36cb39aa1b659c17ab08d5025c30ef56c584fc82d642b8a355990a71b6d8b1e1c9362b085b9aa10a16e6a846362ad8b09f933210ad8b1e668c19b12c226c1144289b5b459cb7304c9))))
(br 195
(k 6 12 0x3145e42fd974c433ccfab61c965489ada32e08b2d45d895146678bf1beb38ad96515b2542dcb697e2f65b4ad9b6d38ab8db0af16d37d8364c1422ce5bb8a0b396ae29a568456c179315c5179595675f589)
(k 7 11 0xc936c33258d850b959458c5798ab385b859cfd59419eb38cf855d67654fd17b14e33ec29652dc9516716155cc530436cbb8c4ace1de1dee08779770c4b3eb3b0a4a82fc6dac256c0921957b0cab7aabace6293a0304cf1ab3526faee1beaba26312161315572fc1be35eb09570af1bef59fa070cc1764c5ac217e332304cf55d970df2ae176b0af61bb37ab28de8c17158959cb5))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x1020000d00000000000000000000000000000000, 0x5d201200000000000000000000000000000000) :=
  (br 138
(br 153
(br 169
(br 112
(br 79
(k 6 9 0x32c43cc3016a1f57d59c676646cc5a4c304d9961c16049a986bbb0e0d9b1e186c395b18155d7906bcbf3ad6722c196bb824cb530c9d)
(k 7 12 0x34df9055af2bb86194e055b2e658c30559966990e0439726982cc7290e6582fa24c2cc87444d3196bf8fe0c09566385c84d9561360956048724c739a62de2f2b4986878518c387917d2f226a565812842f241aae0a110e5a9ce618518bca6a30e498adab2659de0bfac6be829abc8aa0eb2eec7b1a32a6355973c5e435a334a6af2102b4836b02c78ccab2e08c38445792b246859d8f2b21773957d4f424c394a55358918729a1675f4dd4d4bf))
(br 119
(k 7 10 0x2de6989105f5632b269936988658658316c7ab21ab5f5632f4d32e4564163314b518273861cc52922c665c29c47b0e738be85bd7d58c316c7997564bd34cc30cb0d318e32c93081069b024997a27c17a6998675827c6341423286991edc9862058f04f9961753ac30d632f423cc0bba0bd5a4b7b2ebe82eac293e38232ee6858d97614bd564cd)
(br 196
(k 6 9 0x18f2f42f4b91674c46c8628628d36bc3158f022cc50c51b25fb1e43cc339c1366585bc8734c0d363d592c65c9ca09e9726585c9a6055c8f63ce707f32cc500de5fb1ea685bcd34f4d90e7394eb)
(br 203
(k 6 10 0x3ac0599d6116619ce628bb86684a8bd30d690eb17a39d7d34c262738549d64fb1e1a60c334d590d30d930ce901566690e699ca1a633634cc30a918a19b674ad9a6439d6b78b19311d21a60de6189f3ad7f)
(k 7 10 0x21e619ce1ce25439c4394e5fceb010eb79d68882d21ce54986a28b499d2b675b1e2ee2d25d58f05eab659d6f56439c1723347591ec7830e5d47f3941d64987290e588c35fdb334c3a46e8394b9186ac812a35ebeace5f834cbf3360bf59d7d63c116658d305e9a6438bc97d30d6f3ad35)))))
(br 172
(br 115
(k 7 13 0x1a69e8315d11662cec7b1a18618f5cc395770e159caf3741820bd942e6981375351021351a6608e10b997b22c59c9f37599514182cc815ec7ae635e1c2988b996931577034ccb18a5ecb9aee15e798384af375672ac34c59c1425a4af17ac298a4781c21ba3147095e50ba60c52bc70b5e352644c28f30e1375672757d)
(br 121
(k 7 11 0x3026e8d959c39e5785ec9f63c634ea8bd97a1729a8438f6b7b362ae0d32744380cd22c5eb82c88156e6b36c5b1eb79860d3ade17a17d2f4c363cd305c92a614a686396f2f4d962418f734cd1d20c52f6c0818ac795e275973745bc608b795e6c81996044517ed784e85eba2b78478690314c32bc9518b2f58f34d77)
(br 97
(k 7 12 0x17d23c4e97ac78b982c98d63ccd066866a8a1b25cb1e0d32e463aee758604af1972e62dec198f0698af62c2eec597d5cdd5254534c6a6a13a0c0973734a1514c680954453165c12ae69a95cd7d664e11732ae18d644b9ade1735bd8316f17e1452546395ebb816f4d4cc916254364570569a647a8a1b25c8ab63ce9)
(k 7 11 0x13ec7ace312b78b7859cb995e5bcd31733bc3bc9f031c5b8ab2bc11ee48b718f2acb93944f465cc713a70b128b8708bb0e132c0af17e319c26985f45fae611a0cb17623caf34d8f0534b918a578c73a42bc32e604af5cc302234af34c6646649f17d394cb384ab0af196102102229a61a62fc5f56f16f15e32d8f39413a234af04f46988a578a69b2639d2074ade6981fcbe98b2e4a287288891e6056f2fceb2dd77))))
(br 166
(br 177
(k 5 7 0x7796e3222a4c31170b930d8b17731e1cd63cd6b22a2873830c950bb98639ca93842ee5b8e73957d)
(k 7 12 0x17f030e548c3986c7a8a17563c8bb16b986c81e6409a61ad674e163c1c2ce9912f25b823cd901e666902c79110c79565b95ec5825466baa0cd674bc9cabeaee30204e97963cc31e6c58728674c33841c2618f362d7755c0c33842fceb5dc13e5fd7769c0bb95269b821d239c1d2c7af61a6bbb2235a1e93a495604187634a926a3cc69c26a70b1e738709355dd795155b))
(br 154
(k 7 11 0x1ab6cd135f40ab38475afabb834a6eb021ba31abcaee065b3a708bf9873561ced4875b226eafaa2831e73a2617507093a6b4c6af2cc8698e10e12dc66cc35bd770284e10c12b41ce56b1abca8aad839d7d0e706acc32759d38557)
(k 7 10 0xd3384e7515670c30c31cea2ac60e758d570b4a921c219b5bceb56c31c55cad9c2618b38578dd1672b66999a16f52c2fa57ace55c31211e69adead9d679855d7d39c6bc2f269ade52432c66818caf0af14a658658d339d4559c1cea48578c30a917634ce75156318b03959d0e55e4e15f55745d77)))))
(br 188
(br 76
(br 166
(k 7 12 0x638ca5289d031c652944eb5a3683e80d42697229418e5993ad69020c70c7444a50cb0cb106f28c08cfb6a3285ccc71f49d4d417436c8d0d20bf0d6d890a0d416e618c715332c7d2a40c0aa6184249d60c205dd87444c7274e14d41d652834c569d634952628a283688d15e34ceb081152709b20c093b2262e89d67418e708b91942e4c093b2b4e5)
(br 198
(k 6 9 0x528514d30a926a6d8a29b21b50a97f46517735ac29c211132acc85926a6291a1813ac4c4a92b42fa294c70f71b615365c6046110a699722fa2e53b06383bcd32e5534c4bd)
(br 190
(br 94
(k 7 12 0x638fae88b29727591312f0e757d3111315f32e624eb0c52e4314a511330e5bcb1b520b299d34cef1ce16f34cb19d6988c98724eb366b1b2aa983ac3ad9d0eb0de25cc536c58c65ceb34d430728629ce3120c70de6d98a5c86294ae883143ad97286a98b1abe1ca0e557c57d4336d3b65557)
(k 7 11 0x1521e6698cc8ab9cd2a4e70638a9996549c218e14b2ae658384a131dcd3941574ecf70f334c44ce709a85ca7608a27cf31de6d8a29ce608638639853142a6b095f065ace57de11ab0cb045e94d40aa3e8208d2549c207d3840d3384b9070b0a658d218e889ca4e8da89d0fa054ca1665732ca30aab98e28a0ca5297e0af29426a2ae6389a4e9960559c26582e6a9957384c73946d))
(br 214
(k 7 11 0xa9b0a1642766da6a172728408598cb1069a86586390f654651a709a99626b3a0c71b16744d58154cadb0a7093a0b715b36c172698c769ceb2765684c40eb34c8d2e44d03ac8d1ca5c95a0698db13a5c84c5897944d06909256b2a312ce84e84ea620e53bc61cd329634a274694e556cb9614bd)
(br 206
(br 86
(k 5 7 0x73a761a6102fa8a99d169c655733ac31c1a4a90528c240830c759b60d33ac7d124bd0d318e4ece5)
(br 78
(k 7 10 0x59032c9a882708fa18634c73898b0a1ce164c111331432ac28cc8698c74d47d08126a629c30682f4c30a9831c45394cc9c23e82a673a2630a7098ae68276529b6226628c11a717334ec28810b318a0835dc698af32d353844d)
(k 7 12 0x26ceb31c9bb9a3e80aa62b9a0d34c48989a226b782bc72a2618a1543147d0e515ceb4dc0e51f5132620eb1f4a918a63ba20e898a18a2b83947d0c5294c73ac34c9aa26b08a98bb32e4ec55ca985144c18e548124eb2266285b8a91a631c2dcc50e51a68993b6547d09797712f58e0d0579b22689aa264eca50d988b54c6d8c74c481)))
(br 194
(k 6 7 0x4ddc909aac2348b089d0d2c08b29f913a988a98379ee2a6b18274c736c2caad812593116a99a60c4aa684455394b9)
(k 7 12 0xad9720c726c9b8810af9261fc4ec4986c902c3b4226e24c40b1e13756cb70a996109316e1842a972698898553024c431cb936c4d0639d66049887297256aca0a983d9b6364813ac32c44cdb26a3484089d4c454c1e6a99a61ee0f71fd5304e91ead9b65c8638cb08f18e6c8a982e4eb226ad9a63e8b0858d5f276ab83dcb19b639c26c6047f34d530a991334c302759ee1a54bc9dac6ad98a13713131dd1031d5b3ac9890207d394b92b595)))))))
(br 90
(br 190
(br 112
(k 7 13 0xc7187296c2861c45aa662861cc717e05cd4b2cc2bceb6ccc38cc95662ace3562a6b1b6a222102578a118b069aa6cd854cc559d970509ad16454854cc5205430a5942152da869aceaf99a1862046745859b0d359d352742767f42763b8699ceea8c3942548758cf18618ec3854d111ce69a6a1776cc9a829db31872de9a84228c6c5730a10d317733d110a9ae6116678d339d4b1650c3aa6e18a50a165d436647d)
(k 6 11 0x409450a31722c6618594a585eaa69894534c0a313e508388699525e902669de1110710bd2a462902669d60ca9023e8408cc8eb2c61f5534c46082c66a4529312a5890d3204bd39c744e9))
(br 198
(k 6 10 0xe10da2a444435038599135cd0af9537444459926a6284ecbb9ad385850e70a28a27495a0369d688834c8f1561991b5110792dc674a5384cd16119d744bd)
(br 214
(k 6 9 0x738e91810c29426184083ca6a699c24e8ad02059d294bd03887944427c2b4b72041851c446a220d367434d85204f305b98b0790af73d770b758c813bc1e43883c8712dc368590cb8c3b1e6ccad94b61481384cd)
(br 206
(k 7 11 0x16e4081e5110509523a2629027981465082bd8f27c2bcb7204ef03c8628b28724089d9651659909d9952ca40b0a1574c4ca8204d9744a93844ec60816e4099a7785485b98a7584d5d13a4ad065481059304e71d20f220432a40b0a18634c31c698529a9c24e8898d3040ba213ac482bd134dc10289ac2738204cd189152989de18e19a34c813acbd)
(k 7 10 0xf31653843ccaf0579e66c82cabb9613841b2ca9e6c78a483cc81654385854440a91c436457d4920595077902b296e2ca0e715e15b57ca99a61ceb1b2a1421a61a6738669de40aca3e81d640a620d3069b2a798ef204cd614bd)))))
(br 97
(br 112
(br 78
(k 6 8 0x67431cad863aae157674d688ac285358f06931c6d0d31730508d2ce98e9a826aa68c287d0cb1957d1a40c71f54d284136878c713518e3e82e97f0c754ca1674a9)
(k 7 10 0x1b4a1031d534d431ca10c385d54cab9521a62842e455c8b0c761c69952a68fa11615b61456d9944418e2c8ab8abb2e50c1a44b0ba36afa0ab22c2857d0899066d89b96e5499a30a1ad73456d85444194615bd0c2aa6d69b619a2ae579ad060cb913728ad08de36c68c932a54d0538adb9a152fe82a4a76fc28454926328a98adb326285dd5b15b6b5856348d))
(br 116
(k 6 12 0x149029a898a6a8a585732769a834c3c8312b5490514ad524517a41a623452a9215e52456d3b4d40610f256a922fa2b46d145d1026e3c8ab524ad18b15744c2ad3b535a1)
(br 117
(k 7 12 0x1117045283988891e46834952222294a10c7142030b0aa98db15b34cb92f429ad084dca90a94d467cc2869972126548624c44dc5e84ed8d32a5f58580423c5c8bd049a6e54ba23489b85347d11a14a5e972c498a02947d2a54d09b9521856f4578c29a6c691a0a51cc4789bb7a29228454aea17e23d633340c523418c595bd1f4b92f4d9)
(br 121
(k 6 9 0xabb421cafa1525b99a39c5ec5156f14d05e972c791114d0cd145534a917a52aae6c82a6c3a621d3136c396f514d3)
(k 7 11 0x1521a6b18ab8578be9a6b198a15a13528c8d11117a698ab856ca358c2b54536cc10508a20cb15e3c8a29820ab8511757d285a10a9054ba2bb854850896be8568a48f22a4db1a4cd06910f34c5789b8af2842ac9b814e9da1ea9952069aa615715eb1a6e5497a0bd58c13b22d571a658d530bd58408d1a4a9514d907789b9532a5570a9b6a33a4e856d352b545304e7)))))
(br 83
(br 112
(br 166
(k 7 10 0x12f31a60465cbba960c74d4674e561c214d68e50b306a11362c478ca10e1b24ed8b1f4a95a431c6cceb18734c3ac61cd35dc1a69a8ce9cac0abe07d2e4394a1594276de8a9b6a0a9b7af2850b3a7284299d06594232832c6f0c72047d2a557)
(br 102
(k 6 11 0x5284448d142222222508634be98a0eb1e59d294596641b23662c9b64445f4a113a14236d4b09d55d8508d14230a284528b22962dc52cab1e4e509dafa1b22a6659b62dca9)
(k 7 11 0x222698ab98e314196758ab98e528639420c7196349521720930cb36ca9194628d6b0a46854cb31112ae1f45098e1532ae3e8a132c2a6c28a9a6a6284d59d1573d2c28658c51351a4395110b42de5dc63ae658431d5f7342a431c54cc54d418f6cd536160d5f419619631d6954c34d5f6b49d)))
(br 117
(k 7 11 0xa50dabe8cea9a1026742947f2b40933125498523411a295b533a0b72a47d534d90e714a081674348fa0d24684089d8d256836ca91752be9aa9a628af8a90234c51bd1f4d90691851fcdb2e454c2c2ca8b29536f4d68af953674d90a50b2b26ba83f9ca6d90217536cc72f40469b62dc7f2e4638364db0bd2dc510479650c51a6d9847a861a65d55f36c08d67c9f29469036dd3136a985c9a608d36c4f82e543166cf85c936af8b7444cd)
(br 157
(k 5 6 0x2bd570c79ee6d8af8a9aae2a6658c79ee7283650f15f28a1533157d55ce7)
(k 7 13 0x6915f0698f2889ca17a0ba172353009b6348b494b2ae2ae2a455c79025a13bc59415f314d33cc2ac2f4cf1b62ae31c2343c8a1144cd3bc54ce70ceabe59461461461431cc995ade846b5a152ce90237a6b4ceb12a99ca988534c508d1532f4d9030e34aa6628b082ae52cc522d5336413aa998273855d4d15329a408b28c796f54d8939513036c693bc19a778e7304534534e736545))))
(br 69
(br 112
(br 166
(k 7 10 0x1eec69870bf55d531872aebe8624cb8abb1ea98cb8abb1ebea262be0a50dad68c79ca0c56ccb9a6aa9b020a519418e34c652042944e831ca50d3275672b69a81745299a2742e5b50a999634c652a5450c397e33c15297ad20e52e461ca159419ea9aae0c72cc61cd357d8b)
(br 102
(k 7 13 0x17356c226adb1e0e5152ce8528a9634364166c289d163285110c70a10b2c694ad68ab8b994a1736ccccb1ecaaa60c6a8a758f74ec136758c735a09d8a113675b4e1a6b9b3a0c72cc69b1aaf82cdcd22228a06399e59867956d98559a363c62c32999444a15942caa29570cf04fb1eefaa62de0d323c5599ea1852d172761a315731ca32e61422a58d54d97031c81136758d357d7d)
(k 7 12 0x2cc54ccb18e0a99526588998ece8a595b11303ad1363c930cc98a5291154c31e5f8a29969d834d8b57d8d018e2cb320c754d350692ca7297215731c7294a19631ca109a99e32ca91571d61ce5783144d0a2996059664c5754a5052d853942ae638fa3360933ad53314a11b4157394cb065aa628a739a62be54cc72757d)))
(br 117
(br 102
(k 6 8 0x9d8f315b4bc812f4286888af8c72049f0af88f08121cb30c51426394a2762c231c9b82b95b26d5f08129a2be4dd5b4bcb7)
(k 7 12 0xa984d5532f42dc548ad1530adabe31e5bc2be43ac662c5bd3154c812f4d305347d14216e569d20d31f42a669902284bd31c065c8154cbd34c55ca68b792f54ccb0a6a6e5841663485eb1215a32e598bf2055339cc505498523418ac085ed2f62c0811f4a95154d195195674b78ca9bd35aa986055f0409662fd534dc16554dbd35a14a18a46885634b92f4d9))
(br 137
(k 6 9 0xb72b653418a4faa634c4ece50a695331415eab92f0b759462553364f304e98208d30415723d7d26e5798a153634584a997a6c856d8f34ce7)
(k 7 13 0xc762cb9136af85945f4d3abe669de031d952ea5e9ad33aaf831eca8c4b0a5e8cb989187594cab7a2cad684d867b66ceaa6728be821cd354ce7165079aca2e6979de1362ca778579ce6081523eafa14aa68b289b34c204c585695e19e4d98e7485942a54d3cc29a4d8af39cd951415332ce50c1153314e70f3065aaea9873a8a6ca760cd57c5b8cb0a999a6785f4cf3a45f46ccbe99a25e5b9de15754c9d82fa549823654539d63))))
(br 112
(k 7 10 0xcb15334c6381575bcaf32c2a6599a619f0fc6d852aee63b3a13b2bc6141263295269b1a1b52942046398a1961ca638d31f415732caf054ca3674b9852aae6382cc658d22e62b8e734c9d5f41b65985954b14532caf0a5966638a595716f2c62c6a28315772c6a5b2e2c6bd867a8651854ca291a0af26c9d34ccd)
(br 116
(k 3 4 0x2ae6b4be93b)
(br 115
(k 4 5 0x69aa62a69d84d4a515e36545)
(br 114
(k 6 10 0x658518cf3bcaf82faa5888aa6b49a619e36c2d2a58a531e5d8b49a6a182a65e9a615a1465e9b6067aeebe8b48a352c0a35dd7d55ca999ab185c8594bd37a675570cb08134c678b79560c7674a554d3115715732d3b)
(k 7 9 0xd6851afa33c28c595432ae6d8568569362bd45017d28cb954cd31532ae6282ae6d93a13a5e9829881b62c85f5632f42f5d114413ebe82ec518c7c02bb9b63482f57d032c795dcdb16ed08b28ab95368c54c9b0d30abb3e51a8a0b71b6b2ac61a623c34d9706dac62fc55d8f2ed77204cd))))))))))
(br 97
(br 195
(br 112
(br 87
(k 5 7 0x1263689aac258c11e9a8bb93b58d430a2ac6a689d827447b561355dc7329c6047388f24d57)
(k 7 12 0x2b6c78c6849afa5a8ad99a11a5342846d8d6850b322aec293e6685082746d24c274950930ce2749f17d17d2748b2d407393aafafa04986f6749d5a40fa0d59d534a943c0fa539971535bc6043648f1cc44d7b01f97308f55ca112644444450b86222bd93a25e0ab91ec58a68912c256d8157c8b31c302af86691e15329c5f85f91e88823c8d15f4f43164aa9a6c82a49b39c58c3c88795f0fa62c254e960473830216ab1b1e15b6055f2548f24cd3))
(br 116
(br 177
(k 6 9 0x17e6c86e8b51831ad0b7525a71126c92e1454bc1266d9de0c536c8f2ec50c5282a4d92dcaf08f2fa14d364be9b62fa3645f4a9ad231e534a9a8a4985154d0b903b92aa2aca0d92e55f2dcd3)
(k 7 13 0xb796556cab95304f4d354c2a54d16125e0a90a90bcd3166a985f4d29ad254a4aca1c86656529a29a049b4a4aacae88a22fa154d694917d29a9a8d21352bc2ca27aa9b1e534d30a914d4d4c72c5450d29a60ad2ccc74c463c5786e82f17d63c36d4d2ed3b))
(br 115
(k 6 9 0x302ce88f55d7d18332e0db57c32eaf916ab8c49351ab3069da1e34d530ada6a2cc54d6358425c5850f0b336c15b54c8f34c04e8f25d87d4d4509ba0dd5245a4a936545)
(k 7 11 0xb295f34a05eafaa993a5146a454d7d0bd70c2ed7b05dafa3156928ab183b8cb0bead2047b1ebe8b72ed6336c2b6458d303ba6e292a29762de29c18e50811ece8fa5e8babe82f4d3023d7714e2b47717a5d9b613718ea48cb0a4aca534af2dccd0c70970a2ade578528a696e639b213a22c51429d572bcdd0b515f2a69883b8b79b22bd4534cf3))))
(br 202
(br 112
(k 7 10 0xba055c8b1a69a83182ac9aaa673952be8fa073559045b9a2c942cc854d7d1630ab195590a9b56146b1922c2816ecb9135a42a6cbafa5499a30a0698af11599152c68c282ad8556434cdb3348d036d5313d5642faa982ae63942ac862c285bc5195f0c0b9e116d5ae6b09ad0b7aa637a6ad575f53506143eb3ab48ab8211572e63185159d39d7d2a49d)
(br 116
(k 7 11 0xa905a528af85ab32153665812b218a1641242c4b54d42a6fd8a9957744d08b1855bc26c4d087215e16a7396254afa3e8ac834d990af4d454b1a4685642dd754d428434c6916a18e4885d53714558c6152428a684392a4ad)
(br 115
(k 6 10 0x564ab8b18b35843ac23cd354c2bc6da6e26e5845f55902659d2749b81d64597ab0aae1572c65a831ed59161222a5750ad17a5f5633ac43cd354cc5058cbd23c55cba8d30ceabeb1aa61522d43e88d514d9)
(br 121
(k 6 10 0xaf9452b2b79573342e662831d5f197047b1e11e59ade458a18c55d4cd3ac57c2b6c7b6e0ad8c713a5eabebd823c4e97ab79a60aca7a2be67c31d7b0bda5034cbd2e415f2f56f23d8f047ade31cba8af2ccd9)
(br 119
(k 7 11 0x9123cbb58ccf04e9766d8b18acade05cb52b183188f5bc5f02755f4c411e5cab28782c6c58b7b3aa99435f4d30ac972087285530bb36c678a995b09d132ac9a66284487708f1a411e2a6b194510c275772840c754c58d5728430a5088912d7d028d631dc5e84e8a19760a49a63491e448a936c18ea48cb15e5b85e98504e97a48889564cd)
(k 7 10 0x2a46d857c9734cb918e2ea0b92f56302b65e92e5c8b997f25ea999617a6998a11a07d0b9115a51661522b2d295f58d3d16303eb1e58ca305292e2bea9852ac23397a6c8314a111211e0a92c5370a910c23c628ceba857dab15f0aecb865cbdb1e18eafab614354c26ecba5e26eafade458af8468a95144bc5bd5f4dc314a18a4abe47ac60bd22454ca934ccd))))))
(br 216
(br 105
(k 7 10 0x5daf6bbaca31e5fc18b12eb4b1ed585a5453022c2bf823dab19ebba1ea9823d8b2ee2c2c082fab4a621ab54ca6aee292c0a1e177316a6af6af86749a8db0bd5f5530950db6755f1812261652bd4515f18154c450b91532aca2832c782ca47a860bd23c4d4ab5241bc30aa4aee0ee26a6f4ab605530cd1352ca3b8b295ea290e2be17a5a9852756f)
(br 78
(k 6 10 0x15e0db334ef13b28a5ec2f462aae7382eea9ad22d2af8c28c2b5633accac20c757d7b09a8cb181445535bc3145144a8675692a49a98573c2fab78c2ae6de854821c47ade24c8b04996a5185f58f2bdab55ce1)
(br 87
(k 6 12 0x31c23c639ab59450d610b9a9a173514a1aca2e650d6143c0b75142acb9a86b2866d355856f0c88c8afa322e79e163c17d37470a6a4394d26e2fa7243b96126e398b08cd1b214e0da499c2478cd9731812e6a693731d57)
(k 7 15 0x22687844d7d5bc18e5dc9dafaaf8a497710f4ec5cc87a8ab289e84c9ba3356100df98b73c4bad2a9b1e0c0926e789757ceb0c7873926a98534e12e418b5a4c0abe47a1e2d25f46cca28b494503792a5c832c78398b921c08f3858b28aa6aae1356043984f4be92a17d54d2f2e43340bd8f06c9d65991e0e163cbe8b717d4d5455bc30aab80e12554d55d7309a8c0b1e286beaa622228a5bacab7b7a2e62be1453757343c57d7b0afa6244d6f6648b))))
(br 209
(br 177
(br 93
(k 6 8 0x5c869a8a15f67caba6e39e5b9de2be2be6d812e69b1e2faaf9d21774dcaf8af99a09e699de4781a623d8f3a44dce70d33bcaf)
(br 183
(k 5 6 0xa98e116550c63cbb95365c364698cc9751a117abe9593ad5f)
(k 7 13 0xc78458ef3ac5191e25c57854c8f0ef1371a5c903a48f364950ef5145765c5d425c57afa61463d8114a2a615e9b8614c51424e9ce1a60d325463cef17a5791e1ce2bf0b829a6985297ec785289d57d8b04babea980ef5f51725ecf89dafe12eaf8e60e72bc2bcaf9a647b560d323c2bc31eb99c2e787788f17d2bdb301de69afac7a86f39262ee2c2c78bb8a299d63cbf0b0b1e1a6bb9de04baca9b9614bd5b)))
(br 78
(k 7 11 0x5d90f0bd34c2f42f4db16e157615593342b2b7827c668af55cdd05eade699e62a655c5a4bd9574ec55d5939c19d66561045b9e35a444ceb56b4815b664a131d7b15305096a518ac973222638af5bc604284348b515e4a8a905ccaf60535026469142e495b1616758555c57cbd96f34ce1)
(br 166
(k 6 11 0x43c5d85c8dc8e954c6e474a8a75837eabae615b31e57ceb0e143c62ca2aaed5916135564878e085687d3a44dc54935314c59d6ba8bb97321e2e64dc32e548e131d572bc0c5b1ea995f6ac5dcafa1e5ecd3)
(br 155
(k 6 10 0x126a99c2878af8142519c22be6daca758b282a6c098b3ad9922c514c110f2de524b09572bc0cfaeead9533ad75)
(br 199
(br 34
(k 7 10 0xb791e2de558cf96f15723c5bcab78417223d570ac8afaae45ade2de55de130420c4b8cfa1e0773ac60843c9f22d5307091a4f46082f4d91c2459720af8af916669d631a2be66aae47b563164bc2e59f15343c25e75adeba862d5315b51454d0f022c7715edd8479b61c16042a4db226df83a4b51436ac565cf4f45658b5bcd3)
(k 7 11 0x4585f94630269ade06093e2fc8b55c29cc2a1e0a4ade6982ec831570bf5bcde91626a6083656f34c6551430a9e8ad08b2f4b9070a1e1c228c10caf0ef34d6f2ac30aa985e9722fa1166691e2eacf8b095f0d59a65d55343c36462cac9a615e30269850c8b284c59d62b26142e447b562864f4c59a60612acaf38411631631b5a14518ae0866a62cb89898b604ef5bc2f))
(br 210
(k 7 11 0x57d6115f2e457c8f17f6dc5d59f3ac5844c470abe878cf90f17619f1cd450afb561f434d3d0d32f4b910f2ac1425655b31d7b0c73c20e62f431cdd304584a2b56ab82fab08b915f23c5fdb70beaeacf9d6143594b085cabe878cc8739820afab25e8dd5d457cd35ec2f)
(k 7 12 0x54cab8beab2c2815eb7b362b2c88acabe0ca1f49e91e315c10384c71565082dea495b6e456d9f1f42f43bccd13d3848f67457cab86ad570c505797a778ce9c2b7b720b2aae88873afa5a8a9860aaec2a622ae21e17d514bbadedc8514eb14519a778e12d45642e55f67d4303049f1592bcdd1594f454caf9595f4e9)))))))
(br 112
(k 6 10 0x58c316515ab2c65a85cd6f33409d5cc9bade0cf5cc19a508932fd6328c19f5f55928a5bc1cc4e85f91eab95e13a2bc142ccaf613aab98e09317e2bc67ac612a6742bd455bcd3)
(k 7 12 0x609461572344dcbd2ec15f58cbb36c176ac9772be17d54cac9455bc13a5e82eebe9462d4c558cd304eade0d633c29d571375bca309d1634dcbb1372bc2922bd450af274d33342ca4ecaf8d35ec3644dc5159d2849889b98a18a23caf92e18a578629a6b18ce88f2a6163315610c15155739c0afb3aa4ade10eab93b02be4998218e57aae0af2ac2fa4a86ea6a60adeac85c9ab19e0dd3645a92e1b25184795e17d54c364604932e4d358ce9))))))
(br 90
(br 202
(br 112
(k 7 10 0xe71461cd665730b199e34d431872c6ab8c28b09020d30babe9529e80c566459152c691a1570ab3bd7d05990215730eb09ad1535f53531c2040e75859d1535f53534c9d0b72226642acbe8a516407d445690478fabe9521692c2ce84446c9662847d18a142364ad889aae4fd85204cd)
(br 116
(k 5 7 0xb10390a20fa274b131c28a9e9b211a16e1c8a284d48b18e5b8a21351494f47d11a15f5249d2c4d3)
(br 115
(k 5 8 0x16333c1f4989a62c20eb33a4089d0548faabafa62858d131652c634ceb081226b0854d3d514d9)
(k 7 14 0xa985bc8757cbd0c517267823c25e259531170bd33cd317640b1e16217634ccf13ebe86cd632dccd0579773342a423c8128a6985782dd652a68993b0af1a6a29b279854cc505852f2be9e8bd0a19025789e8bd58cd90a508d27c122165851522bea48b90a496e27c8f03cd6f2dc8105958f51497862ab6cc91617e4bc2948715f2dd633342f4498b184b33608f3355f2dc2a6c784d55b5bc08f56d6f57cf334ceb))))
(br 195
(br 112
(k 7 11 0x4982fc8b39c5f45f8c18398b29422bd1715324cc72cc54c5f4e719a14b4bcbb8b988b13aa998e558b198f05711a31658cc0b9a2fd5f09b31615ebb9562ca09e94ee68bf57cb704d8fe2fc5f4d98de132316468962dc2bc59c5958b2c6d689eb0249a2e0a926c13d1f59d15f2a69894e15e65c2042e88f29cb339cd3)
(k 7 10 0x54cbd24c54ca295616e6682dd652ee1456345e85b8a195e669b231a37e3bc5b08891edd98f066acaa29a679824c524b70b2a5e5dc4d55351424c524b74c4c70234af2dc26a57962699d22ca1815949aac25f431553087aa6196bea760afa96be85f4c517d34d534c42a64d4609a61534f4d9514e7))
(br 209
(br 112
(k 7 9 0x18d0ab14b39c22c369d6be82dc8b15e39cd909f07715f22cb70b73bccd13f15e0a12de276664b1ab6759165f8af89d15e4fcc70b18ae21ec784fd8b2c6af85943316557cb70adaca18b43d532ac2de3787497e286578988fe8b82be458a926c4f457c8f1534c4a739cd3)
(br 115
(k 5 8 0x34d650c554c15e1a6a99613645f4c53ac14aa997d4ec296be82c6be98a14b26cd354d31)
(k 7 11 0x2dcc515f09f54c9d82be5b916b189d95e6c85b8c793e16e0b64fb3213b2dc16ec793e26ecc91617e4bc2be4596eb199a04b0cd57cb734c0bd24c54ca295669834c4b16215e4f8658af2dccd3bc15e628458ef33455c2dd6f1824fc58423d652bcd917d0e22fadd98f0af11e2a6c5863d53604eb18f0beaca4d56f514d33cc1265b96315e16522c594af3cc2be594b70b2b32be98e0255653ac234af2dc0e4ab0931352bcb134ce9)))
(k 7 12 0x1720bd10224c16f1365eaa6bea62514d3028c8163c2041a64097a27d7d1632dccd069aa626a365451574ece70144589a616263a624ece916302bd8b0b299a15ebeac667a9614b6645798e19a09358cbf019d7766414acd95e16533415d7d58ccf28c2a6be858d4b05f902a989a8739021eb3a040ac6a5858c8154c7f024cb913aa18b29630d95dd4b0c09265f55325426abb873afa5954534ce1))))
(br 139
(br 112
(br 105
(k 7 10 0x5f45bcb48b3afa18e1666cb162d2b1a96057afa5c8e1ac2a1859d611815bc62473b921ce17246b662ca06cb1a5c91a4aab20b95942a56905a47f57c67b6604e9663f83658d255590b32de16631d5f0b933c5fafaa982c659c7f5fc14ebb97b17752c2e56333c18762cbbace58cbf066d7717d61d671771772fab3a961df316c7ac6578d68851b22ee6582cc5649abc6318be93566caf5bd45)
(br 81
(k 7 10 0x27a162678ab97e13a6580bf5dce54f4d9159065aee5654b09d35617d674e555c2e60a16753733c6d84597eb199a02843cafa4e98a2b21b423c8133414a9e85099a678c195709d5bccb2bc2b2a595706689b22c302ab84aab24eb7a2a612a0bbade4eb3aab95939456454d45664c7)
(k 7 11 0x930936641269e8cd39424c9d31c0b794aa9843ae6ab8b78a5b0616f55d732bc60c142b790624c22c5dc9d54cc732c08f1964599a18a066acac5866ac615965d6f08d2e4cf14b32caf09b1421bc081284cd66452cc396f0e62964d9160378a162c4b1364e85656f15952caf31cb3)))
(br 115
(k 6 8 0x31a628d35842ae628d35f417f2c62fa58c9b34d534c42ae2ec2ae6295ebea760a126c5785eca91a66c8698910a92944d4af30545)
(br 116
(k 7 11 0x35a0db0d24eafa1b60b73645a49334d4d028cdb19e608d904e9462ccc716532e2cac09a60ab33c698678c727c18e678d30beb2e63cc0956bb8be8ad1bab295eac8157294609461565799e2ae2ae519b60a992621d730ad59427456a92292564af34c2caac82bec3926a9857cad524ab98e9893b)
(br 119
(br 102
(k 7 13 0x8f0a32f455c50823d9d30a17223c4b2f44fafa15e33c65cbd0cb88b2bc55ca99772c65e89f17717d58ccf28c57cab827d6551450d770a28cf18d632ec81017e409465081eca994611e3e8c58cbaa6c297a0a58fa5193eac818d63031ac65196e0f62b2468478d304691e5185e976bb8988304a30bb34d7731614611563594db)
(k 7 11 0x28458c2eea985eac62a665cb198b5bcd30cf2441a6a982c6a99a65e8ab84eac660936988988156ac97a6995e05196934d5316555c26a348b2b42a285d8cf0ab9427283159705a59754d931450c56056f02f44529a55af669ab214d18a1531265197a698b48bb33c146698be8c52ecdb58cb9))
(br 157
(k 2 2 0x55c55ccb)
(br 152
(k 5 9 0x2d2595430c5aee59557165058c936b409b34c639b32759d5a553165054c9b55cc7a7a2ca54c31d896f559)
(k 7 12 0x29ab3943069ace50cdb1850a1b2a568a18d32a61a560434d8f0a19b6abb129e80083e86997a2a83520b53d30abbb4a17a7b5895f427abe98b08f6254d0ab06395633c69069afa1734d4a18f60c72ac455dc3746157d5940d35bdbd29a4695eac852ca319615728d7b2be2d253428c2facead2a99a615723c2accf05d9975f431e55aca69a8617b2865185954336c54c5197b34d6318502acad704c2aca2fa17d6a47d5dc50d53564cd)))))))
(br 83
(br 202
(br 102
(br 112
(k 6 10 0x2a655c2ad59011e489b6a9855ab222b0a14a284e5065032acad682be564a17359906d97d54c2faa9aae122acb0a2c815723d5f5f411336d535a4a9)
(k 7 10 0x27e5bd4315315f2a655c16e5884ea22a1aee15332c6da760ab1f45082b4db2255939429415f50ca51454ec870b9a8654c1612a6a1aeaaf93e1375945653b09b26eaf96e1a617223d430234bb2e46389b8348ce47abe6d9d60bd54c2f433d8f1742f4b702f48f1a423c34d7757c17234aca6d82f4db050b0265d53564ef))
(br 94
(br 117
(k 6 10 0x15307ad983155914a34827cb31fcd90429751a42862d8af9663f9b65c8a985285259b12eba8a19ca6d82862a66285ec78ba96f2c238857ca9aea2bcb3364810a99962623dc2a57536cc7)
(k 7 12 0x39c286b2863abe0a33caab8c754ce50a99b22ae738ab8b795754ce544c39454cd90beaae4fc4fcf736d3b04ecb098a4f4db0b336415f364f31de2c2738d206295eab87baa61ca364b917d2be21ea991e15736c9d0f327e57c2755331db317f2e62e66384f58962c39d7d10f1eea9b920c736c5f4e52ad59))
(k 7 12 0x2acc7054957674cb19e23457ca98a9a264ec2a632d3b1a55657d35a4e84c42ad4359428644ab213154dad0638fa0a954d132761a62a531674ad057c1ca6399e0eb18ea999615269afa3e8ac854b1a4682a6558db31c22239d5f2a669817331d534c454cb3159284cb274e115305ca6a332408c213b54cab95226a46830ab09c209d9ee6d8ac9ce30a1530f4f6a6a70afa4e8a9854ca906963569034902ac95a628468585530eb57c615594f4d9)))
(br 112
(k 7 12 0xbf18e014248aa65f9ee16e6685358b226226bb844424c4359426a4e8c5a9ab9aa6639560a5953334f70a11262ca54cab31cb30b30cd52c1664e84898a276669ee2be10c54d1311324cc736c53430ab296152c4ed5703fa9613a113274a6ae6116c698ea9996113316b28e70594db156b7aee1362c29e85fb16a98b286c8b71652fa49b166043641b24096e39d7757cd3)
(k 7 12 0x16e2866d8a182ad692f6699ca16e0d22f452c7f17634cdb3bc1e669854cc539c0b734d5f16954c55ca9aca72a6205b8349b67799a0b75342bc529ce6c8a18bb92f2a662c34ab29533163e94326c3ccaf3754512f13536c15e4682dd652a65e8314c736cf314b2ae2ae1733150f54ce744c54c5d8a995631e6d8578db1b279854ccb15331650c599b67283654505ccc543d5339d3b)))
(br 112
(br 105
(k 6 9 0x10f2e4588d597e1812e45f8c0962af8c58198ada1ebb9562ca5345942c5d3102af96e17259413adf86ca7a09323d8b54c348478b30852fc8d36c43c4d8579972cce7)
(k 7 10 0x1266382a45144995e5f844d2f1812e644d770b98e62ca8797754cc72ac2bc7b85342ca5e54c0ae5b89357cc72cc43c2764e83949d2e4f70349261722fd6705d0da2748f0abafa0c0aa69aa9a6298e6d8458534a943c166368be8fa22c177674a6ae64e98e0ab0e6b985bd2f16eb18b32bccb))
(k 7 12 0x34c5d8cf8a9aae7b9b62ae7283dd531531ce0cb604e55341ba5582ecdb2e5651571ce1a9294143274f71765c9b63757d4ec1661423f95626c24c31cab32c69831cd30c74d4db055caf3742ca5e8dd364f31652fa17b595610674a962462aa673a262be2ac57c2a65eaca798608a998a73a6209526a17d274f336c2a4e70a91e66c8578c09361360e62cec095e15e899e632e5ece737545))))))))
(br 135
(br 174
(br 157
(br 195
(br 101
(k 6 8 0xbb314e70a938419ab28738ad9c2bb9561ba08e1935e4b994270a8a197166c282e42e4bd39c32eab9c2bcafa2fa4d4057c8b2ed230c56849f364f1)
(br 109
(k 7 14 0x56d770bb07baeebc87b956c58384d915b0e15e4a919aa98548cd5143165f4c526a57c3146c86e9792fa548b99794d45e5890a9af2afbd211e3062d84d83851316c9d0bc95b306478e719c54c62c9d3646681d25cb3211e3a58b2ec6246b4e13ddcf1241c2335773162ae57d7d1350cd3854518c2f2b98b98e19ad5e4644bca6a1eec4aa60cd5e45e535173695451795f54d)
(br 97
(k 7 13 0x1970a72a423cbd0af0b515e5985795217d65c8b39c13ac59531ce32e2f26849305d95e919e26c8cb97d2a6122a29ba19717e2dcb50c1956578a28930af65c8b1ad04e8ab4449a89314e33a5e5831e426a29c49b7e60c8f1732f6172458a365c9f0a707059f16abcb062f6cb8a283c824c2b19cb906b2ac3509330665c6d2a4e1)
(k 6 11 0xa297615215e4584584596a33254850d992fa5795615e282c18be85c9d9665972cc0d49412ccb96641362e9e20af50d7d2ecc50b736427466819a55b5a5f82fca305ba8a5d9ba364f7))))
(br 159
(k 5 9 0x36d8b2cac1836ce70cd66c3dc13e6db7e66c1b6df99b2e58b18d32a685610ed3c573)
(br 203
(br 204
(k 6 9 0x2ac2a4b908b07d28c9d08d179141764c29721461865f49d051aee558c29727098a08d31470c2d5931765c8234b93ac173314af0a106d1f4a9384cb0b99de3065cc1d630d790ef27457774342dfb8656ccd)
(k 7 10 0x66af60e2af6ef82ad7b7257d28a1dec58c186689a8bdbbe659e2065b26bb8619135cd451a12ee3bd8b17b28a0bb30d8b2bdcf1453161af5dcabaf2051986c5ae61ba1c232ca31856557d17d2b6316196a28654e73c57322c0dd5cd4517707098651866b2abe828ce11dec595ede8bc97d2b62f267cc9aee3165f5831fb1fb5f4d398b5ccf7))
(br 175
(k 7 10 0x5db160e73c41b65db16c682f661b7e0db54c9318b2ed790b9b1a0ed67c3b5a35e43346582e5730e79726d8cb19a5dbf619f63433eb9afa1ad6a41a95cd9f3165d81ce628cd2e43346593a53af2f3836c32c7705a9721c266b920e17241865c86daa67699d315796fd99)
(br 187
(br 123
(k 6 9 0x60c60cdb0c996e2c26d8a616e1b2478364b70b732dad0dd2ec7d16104d88f364b90dd2f43d41466d8f21531466d91e628c187935a658de16e0d90bd172f79b647831651b2605f9c2d79a560ca9b5a2ec99)
(br 204
(k 6 12 0x2dbb62f2c98eb1c935a32662c6b6fc5cc352bcb824d43bc319cf196076b9eb98dfb4a1b69aaf219f5cd8d274334af2ec1563b5dd061b9e5f836c769c2a0b061733bc19b3bd797046246702edcf36c2eccb2755b)
(k 7 10 0x64d790bf07330c326bc8fedf854cedb1a6255b0cb161255830cd34e0ed0ceb7ebcb2660d610749b6c597618b1965d85d8df8bb7357918928a54d5b18b12ac1b7a1d62c231635b7e102584c5830da118b595e10c36f4bb018670b9eb098b60caf)))
(k 6 10 0x1915f46146357d1a513e332738a985d9cebe8a9aca3bec4af2c982bccc9860d930cbb0bb3dd8b0d79790ed2c262da12ec3165d83847f392675e12bd7b))))))
(br 187
(br 87
(br 171
(k 4 5 0x8f1ce28a5ec5d9860713261d8fb8d962ccf)
(br 179
(k 6 10 0x183385651ea0699652ad8b0e10ab704a0b32585f51350eb067a6a445410559c219e69ab2c5831d1103344a95613a639c2acb325859d00c34cd9d564e101a565cab19eacb26698326bc9ea31619ec9b3a17933d734d545)
(k 7 10 0xe131c384d30d90d331c4a8e130c2b23a44d465d593859d2ac39c16ea09c218b38431cdd565990314e11cee4afa1ad0bf284e11d20a1384282639d25b866cc59c26181667759b34ce751439e5046f1332e65957d0364bb30c266d1830dc92fab9a9a1c2266d18678eb64d412dc3bc186cb9c226631665d7306c9220e1674ab64cb756537)))
(br 123
(br 112
(k 7 11 0x9a9566385b9cf594ab8519232a61932ac2dc559a61f86d8558b2246ad95316cab810269868c6f0b918a3e846ff891891ab654c5b0bf55e0523c0a9942639560bf10e5585f89d17211bfe316674a496516c09b2747d09d2845f8b971dad05bca30478666996e13331c564d30a31a6b29492ad97)
(k 7 13 0x13306cab25c82ed3518a095214548cf16e26a2a44e8cf31448c4cd531532a4bd34c1975bcb73642ec2ddc90c76bcdd3d427c3643782f45cb5a2ec9936c1ba2a4624cb9b2b796e758ac8ac95b2dc2dcef15965c2dc2dd974cccd))
(br 186
(br 102
(k 6 9 0xd79871d61331332dc7b15b7341da9bacabd8678c50cf34c34c5a8c31d618a7696ecb95f16516f32eac8ad8c3684ef)
(k 7 12 0x71c3b5110c2b821b2c583bc6995f2f59d30c18e5b86c98a2ca69830cd93c433ab395b2a673a26054c5d9da684c539c314314b51ce3c4cf09d0509362dcc737433c564c31932dcd90ad97254c2d4ab055b2e56c9d02f55317251854d5b274550b9088b9a222bf93ade8679a11490bd16a55a4619b5bcb7244d33d42bec196f16f524be834cb717d39c5bcc365ceb))
(br 195
(br 102
(k 7 9 0xb996e2d45cc55cbb2de618778509c239e2ecb79862be444477341566985b9c23bc364778c19c26182dcd31de1115e4e12d42bebc8ad99b704ed5945942dc55c8f15344c56dad1533bdcf05183ec0a4785a8c344c48cef0b70b72d4619a6e08c59a957d99)
(br 112
(k 7 12 0x1a67bc8f15744c594af8e897331aa985849bb265cc34c34d8d54c7f6fc32c5a816528dc12f6638f21ce1466d8cb0a9b5a1468998e4e86b4db11117948d992c219d48d5334d5b05b8c3444b2830cc70b90ee6980e6698ee07d34c5b7bc8f0b2b8257c33817c619464e8d90c32d46fc9198b34dad1233124d5135bc0a3675990a9b3ab981cf6755b6657919958583)
(k 6 11 0x141141694db3a41a6ad9ce0d32d434cdd0dd30c1a6ab9732e5450558a98ad8bb664c539c1865d86198e6e8658c316e6c8b79491452a67381531dc7d196919352ac2ac31c7d29a2ecb798631628aad8478bb5bcb734cf5)))
(br 105
(br 204
(k 7 13 0x5faf2708918db19e2bea48384b50ab16a66aca3b8618dd04e9362666743f8ce87afb8bf19b56ce14442dc0fa709566585c85a84e8cf2a4e11652822b67598a7382d4638a90ad93277b9e2e6684bca6a2821868895965caf8a08738fe1ce33d450c30c331d9d2b6e386283e9522d43841ce409324eb4a05d96f48c275596a4ad85ca824a862dcf0cd0dd31664c7d1961c17bcd6b36b795b2dcf5)
(br 74
(k 7 10 0x15705c99e2ac5ba265141725e9453bc08f264db15b2dc619d632e16ab2830d1315b23d5705b923674534e95242fc59c479726c9c209d674614b30b399e2ce5c96f69c2d4678c316ea289aaa615934234217aacbee388679b20c70b7274c288e30a685cd5042cef197317372411ee884d5bf0c36849d675a962cf5)
(br 178
(k 5 7 0x2bee8b3ab785bdd12b663830ccd17d2d5450e117d65cad86758b0f566cbd9975bcab)
(br 191
(k 6 9 0x1b6aba8a0d955dfb15315377431c55b1a2a617d54dfb5e4cf0e93163e6316e7b1a2a62a6ce8d199355d796fc1c2618628e12fa558b74cc5f597091aa65855b)
(br 230
(br 48
(k 5 8 0x5f46945658d1d1675d904c86931c1a49d09d1b22fd9d0b0b3aad9ba16f3847a9591612def98b095373d85)
(br 35
(k 6 12 0x2a60bd28c1f4146c289b30c9d0dd2645bc385531fc62c9981ea5198633d6f14dc90c704cc8f54c0f2f098ee88a9ac231658430a91ade1233d42d4e154c9d67418b0e2548bf374668b55140e148d6f2c254d5b)
(br 22
(k 6 10 0x3364cc9b0186639364e8b50cd93326d8b1ac1963645e8b96f433a549ba3e8c595b1af52439c61aae1ce3ac5f8ef06c8b27ab3a478d09fd376534684cbb7a3427f4dd94d73ce9)
(k 7 10 0xe717a3345a8428cd0c590a5e82e5112d49b03787d214668bd0b7be65a9460ceaa6ad8ab0cba9a2faa9941514a90ac9562825b83e88f30c2f4ef0a997a364e705a9361ba3e8ad99d292479c20b7156898739c27493a09d09d3843d4d908f1665eb421b2a6865c7d37499))))
(k 7 11 0x16f2a62de0e15e5530629460fa19728cc32743d470932348c59331a30c59ea3159b5bc53724584a9ab60cb9526e8cd1352d5450bd14128c3d4448dd2641c2774572824e8a98a308f2647f0991461c22f49d1a417d0f5dd282524ab16156c61))))))
(br 204
(br 78
(k 7 11 0x4d44d51339c2266299618a6d87a8c30f52a43d4c73741a91b42849513e6181ccc30e68dd0da3e889942659522b620c91848d5b36e67c1f45259b196b79460ab28430c524ab44c445ad03e91114261828ccb2ad974cc11e5b8a495630615644dbf27d9331ce101e454996708ef0e10e128a2addd07aab2d48bf30c6743bcf53b4cd)
(br 51
(k 7 11 0x1ea3142fc3b4c33ac314488f128c1720fa0fa488558da509c205199e7a98a6389a81ce7a9da62850818e36b8e1ddad0cf07a93e61b2e39ce12d4326246899cf32e70830c9f352af99a1b61eaec82924a8ab33a70a260b333c28a518ed30d9705b3b60ab32c504c34cc4cd9339ca9)
(k 7 12 0x18a679ea18631ce1030c8f3b41fca1156668778e1077b8257c8702aced33459432d57385790a14dc13528ccf09f156659ea0889726384cda12a43d7dc7441ba7a93206eba26b4f51ce708142639ba1ea5c8cb8c31da66ab2d486d8cb0b2b5a638919de0438e2af2b9937385c132ead8444b916a0ed3d4c50cb84db16564769ea1ea5a8a938541)))
(br 222
(k 7 11 0xa49c25582ace12dc658708cb1b6a0818a3982dce1364db0b31461c29998e37807b2dca3091a92559c205bade709960ab196709de099afa6585f57f3146c9ce3e87a8dd19d1ea18e6eafe065d9d292639c24a9da1730b99b754d830cb5bc7307a8b7942708dd1e232e669461da39c0d96943658b0ab15326ca131ce14cc0c536c2bbba2b2d49412ecc3)
(k 7 13 0x5ccad9970669b632d8315b0db5cc196ada46ed8b62e62ae62cb98b98fedf8226548cd18582cdb196ad86b4739c23342be67cd2b3a0e730d7382d831cc26ecb9231972b6898b0b06bd815636d536fc2ad9715360d930b31492ac73839d4532c3b4708e705fb8e1ceb98e61b22f41c2e693e1ce548ce050b3a142e3973384c730d330769720db3a5130c59ba7a830cef0ef0ef5fced334bb))))))))
(br 162
(br 169
(k 7 11 0x32a1916357d17d5e42f27086393a35a7b82e4ac9ea1d630d57143594d35bc36c6e836ccd3bc3d4173284c32743d5ad1ce7082ace90db73c2e639cdb7042cc5e4e11ba9a9a6bf8334cd9b60ceaf26d8cd8ed704e10638cd17930ced05cc9d2f2e7861a9a6d97d3bc34c5f4c350c2e6c69794d587)
(k 7 12 0x1655cc0e15f4a69592cab99ce2de6742e6708b7869aae0d30d331d975ccb9069b2e66ab21c22e6186ab9a6a682e6cbab216e6e830ce11a66687696ab28618594a0b3a2e62caabb9e7087b844d5b2dc2ca3749918669b4a2e61862e5574d4db1670cb05c9c269ae60d365c34d5b0d355c1c2de85c9a6b9a9a2ae5fc1a6cbae6ac832c5f4d32d56539d9b))
(br 172
(br 102
(br 118
(k 5 7 0x4449d64413a5c82dceb19e17526cc3224f51731975fcde93f08d04d2442be7a912cc8a195f5d59d)
(br 97
(k 7 10 0x59ae6614a18274e162c2843a86397a1a63bc7093a197145997043bcde8af2ea28634c634ef7246907093a17665da905d95e6c870870b9e32e306afb3234dc30ef15f26c6e87798eba8ba98309113a058cb8db37433234c5d392c687098e1382fee78af3bc698d2ce82842bc9f384ab)
(k 7 10 0x7241ac226f454c3f8ab66432eccb9a1535942be4f8b299e348a9b922ca55b520f165c1deb2a4657c70d5315f1c2c1b3a3e86783858b27c3855309f19e348b784fabe13ea98fe0f1306678b7a4613e1d634d9b57c23d536742ca27ce12aca7)))
(br 92
(br 118
(k 4 6 0x55d352ecdb19e1223d41865b8e15ccc7)
(br 85
(k 5 7 0x60d670f102e9a64282ce2bc8534de33d41a6488738e121511)
(br 74
(k 7 11 0x1b23060db2749fb7e4f83849d15f286699862be60d410b7a6aa982bccf09f91a384d977c3643649f07a94334cc30f54d450c50cf51435cc2e6c5b9a11e0c3274a1614e1724286708709a516f0b35fdc70d915334de33d45bd111855cdf5)
(k 7 11 0x23cb3ade33663466d6f5fc5bd7301d2c88ca18b5fcf52662becb93619e13e31a6a45f19531acb9b246813e739b2246658578e70b32a650dc70af444cf1fddf09d0e713a214bd13f32e1ee6398d17f2f64d8739a66c86c87d05794239ca990a11e0a20c4a12864e9c22fe13a1d6cd8f62f65cc9f0bf97369ce71730b35fd531fc2141ce6993a1a61ce4297a09d15e6982f4b326cd91a5c9))))
(br 94
(k 7 12 0x26e5d8c7017322ca1674ba99e7881231a58b34c9d0bd9bd2749f89a89f96eba8d344c2be2ea659e20f766d370b7aea34d533ac2e69a8bea861b63643645f4e76f49d055855ba248823ca19364e9a616573462c62c697247686995626e3ac6385bd7f7446c84d4351a91f4509e21124eb3aba9860f126e6783c56748c286ef833c9fa86c597d60caf)
(br 108
(br 74
(k 5 8 0x1c41c431ca1384c309b99e5781864e8af385bd27e1861b630c30c9d62c2ecdeade54cd3)
(k 7 11 0xf717f0dd10ac699506258b5fcb78a6e485b8af1fc1ee4fc490638fa11e72c8d7441363e88d3c59d054d7f2f64d89b96f2dc31cbd97f3844dc639ed15326e248f104787098e7b42d08511a248f114d9d0cf26e5bca98fe5081baa188d0b326cc30e705b9ea0c196e30d8b2a6708a6e484d85ba262bc7f0c589b2dc2dd1309b96f2dce113317573454c65d732ce6f4ba8f6166bf9863164dcaf6749d))
(br 110
(k 7 10 0x1862dd370b993e30c7c43a89110ace8690910921c21c2368917b42449a8b76649531c4dc1641993859d1f46647b9426393207397613e24c6396e7a813e6396e708509110af97b1e4899ea05b92a7a9a611a2dc519766185f523061b165f5832bc9d)
(k 7 10 0x5f8c31ee1671b42ce67b164dcaf17f0c35cc2441ee2490ace8c18bfaa61651b47d0ce892204852ac2147b44dd992447b45cc5cdcd0c334a65d856646d254c71411ce093254254af30c65862d532be12a1f450b8e39a88830ca11a930a3a4951dab98b79a7246061b86b396f60c34d5f16f54d9d31c9d))))))
(br 137
(k 7 12 0x594c4ade3c415730d7d15b2dec49c229a5941d63165bcd3594618ada826d84dcb7aca2f65f54d33c3c4c39672de91b3615b5049193509a8708ab595992fa5bdbd0c39232caad93f6541b6a093f62d8305cd95664c38c39b615713a61cdb73c6741ceccb1a60c0ce9c2b9b7ab781bf674c72e6708e761d35015b315bd5fcc588b6645bd7507098636c74cd4bae39d8762553)
(br 197
(br 112
(k 7 11 0x2865ba82165504db66c59430a7a99d0b7b32b2a82c18c48beb0e9183d44798617333a09d30c9528428270cc33d59901e5c72ae61b0e16e6b42e4a09571e45a5970950527348f34c3066d8d34fd5f061dc95ccab93330618e0c7664ed2fab28ab87697d594c18ab9792cb0291e1c1312bf95f16504db7e71ca71653dd876b553)
(br 117
(k 6 8 0x13534e2ea2de4fcb713536d830668b71b65c8668db66432e5c8438c308f36d6f34d5f0afb5a2be1a63dd5723d53)
(k 7 11 0x618b70af8112399331e55330ced09198607b96630c3d2dcd905b98e13510cbd9866e8c4967023d65312b7a8609b16f48c5bd3530c2d45958705aa8216a6192a5babe023d8714edf93330c3dc4d44d5d95fcab54cd31651ad62435a1dacbaca2ce5bd4166c50d830ed0f61da30c670b918e69abe35a624af8af9da3065e53554ccf)))
(br 202
(br 117
(k 7 9 0x16f1732deb293566c738b79352cac18a48698db1832ae47ade27e1431ecbfaea3462aebf8769a95cd992e419acc9753c55f16f1830f50db39d7f116cc8336ab91e0bd36dad3dc60cb286dadeba8186b7a6a19a08f7459b36c6357d34d53)
(k 7 10 0x5bc5bc5bd975942cad39ce2de5949ab060b9972cc8ab9e231259426a5d88f30d6f48c186698b993f1a65c8b9823cc3b8263b3219e4d45cda13c467c5d4684d330d6f57c33c0c6b79a60d19a643b8e1ad11e698bf99e4d84798602d445aca71d7526c1ce5498676839c34dc71d9382306ce986bf8438698e730d734d553))
(k 7 10 0x16f29a0b99725049ab4e7383b4c51c25342de67a6ac1836426ab399e7881bab3b12cc81ded686e976c4ade918ba93512a1cec3861d2326ae18678c39722e663b4e5bc384668cf0c35bc0ba6198e1e21732ec1da4fb8663b3a3064a9876655f))))))))
(br 160
(br 166
(br 162
(k 6 10 0x2046745dc589c2548ce94b0e14ed7f5a433a5e577070a76bfaca065a6654c69b820699d2e0b220d35fcc3aca38218f33a70952bcab61d20c39975a42a57930ce10b909d04995e549d218f32eb48c39ab5e4e134d67)
(k 7 14 0x18a5a4b38bc8ba9a731c14ad68813c55f0c50f12a6b48c194b59454cb2ab60d33d42a4e70c19c269cc70e154c67cf159d131ad2fe61c314f10e130e5fd692ca9d81853858717530eb2a6e06cd8f5e569070434dd73859d1cf6a438217eeb9c234dab0a95a4afb1a1913e4c2b0e3221723066acf56157554c1b33d58517518eb28d599f0d5b8234d7559c5d4698e10d33ad5f69d77))
(br 198
(br 118
(k 5 7 0x2c29d8c71450b91529d85485c8b298a3c9d66d8a299e2c22b6bc8628c70638ee24cb5594e1)
(br 86
(k 7 11 0x38430a509110bd0bb9d6514e75d431e5c8e15a55302e470aeec28654c3aa65bd690698625ab654eb1b31966740b7704e763d450db08b3853b5e55b01a663d792e5952760d34d44ec6d0a995234d693855f19528a1560daa29c2b2861439c852f43e43689d11630a309d20f92144e9c23c559)
(br 78
(k 7 11 0x6acb493554c0d363d7956cb08528cb15f15f286b09b2189332ad9611531f2af9b69d81ce699d2a280d3114cb9ce5e8699d204cb9a2eace97a1972dc699f215334d8536559145185584186538c298a284a19b216130c614d31612ee18336d8b364284cb6ac226bc8ac865cd962d691452d257c31c2665098632d595dd9d0749a5584585451990e754d77054d772de508e9286acb1e1ce1612a6364c50951525c9b6047926af95930c284cb4ece1)
(br 94
(k 7 11 0x18b18f65454d37057d75294f1063cc5bbe6cd531792eaaf839d792eead97226a314b295b44c18757cf102e5693646daa69d80aa329a979415319631ca1195cd06193528585036c6573415e24b3a428a184d12a2dec881d65ba6e31d9d30a6c87b9753c559)
(k 7 12 0x2e4792ec899b60cc93516a5c9967598a166314679e215e594e9097972294295770bc952ca8ad96144c1791a59514a30a2a4788f72e53b0b91e21427c869b0aac9b21692e430c57ca11b22e8af857d796cc1992a6ad9721614ecab28ac792614634c12a5c9b21852f2ad95f08f422b49526d862cb786fd8f60d612942bc4286594a2e41862e4950b9614d9564e1)))))
(br 118
(k 7 10 0x18e7aabe58419f6745dda537a4e9995642eecc96105a99e1722a4679ce0a936cb0a76bca8a054dab30675aee31c18e176bbabe17219d31cbd56415a9aa8a6785c9450b92220c52e4bd3acdb5d40c5922629b618a70857c5bcbd13b314db07917a679761ea30c5dc28cb1384c70c70afb32286c594533c704186c3b5a0c33d43b893664e12d565)
(br 94
(br 178
(k 4 5 0x7a83d4c762c5d4ada6e1ea3ad6f)
(k 7 12 0x5bdbd062d935dd9d56439c7a8eb2d232661c3ac9dad22eeb7aa626e30ea981a6c49d6b7ab633e32634d6718b5a5596145dcb483565bd771ab62cd318f35660c36d6f0e715abb8c1b16758674c544d5316f1cd33aa98ce97f3c4bb863d791d97343c59d0cf67c54ce6aee7aabe1831536cd850e9aee1a6c5862dc70678d22ad8f65c62d6f7341a6bb8286489e24dda10eb2860e931cb760c1a633d8b0ef4dc1431a44899e364f165d9d56575))
(br 86
(br 206
(k 7 10 0x1c21c2b3952bc8709ad18f045372e0851847b8270952b4834c514d69d216a16acc9c24a89b9f2b2854cf95d41770e1515792eab38cc99518e5d55f0275995dd594d41d69b89d83d470b66bbb320bbace5959916562d4b04e9c23c55903167aace5a8738db1a61a67093a0d33d57554d85)
(br 222
(k 7 12 0x61cc5b82b4863ce91e21b4cc86993b31e27632ec79c254af20479a62de24c6d8a716f22ce154c1ea8993b0d30d33848b56c11166461aee59d596142a6d58a9b1e1b459cbc86d6b41eaa99596147caea0f90d311a3c9d20f912a488618b39372bc6d38565)
(k 6 10 0x2ce4289d18b31e70830ec596f07093ab4aa6167226cf995276adb0a2260d354c35663d9557cf55d419e099654c59a67a8e905a9564dce159462cb38205c10953a4254369c2b2834c8513a3c4369b55a545)))
(br 78
(br 206
(k 7 12 0x15f032d773856118b32e5fc2bc618cb60d590584e72d41362bcd33a40a166431d5b0cb186cbaee58409b30c951c12a5690a95e4e15143d415f364f5704cc9350a28f52d462824d532c26c9f2ba86d9690d5a2606f5b35e58f5a43d57554c66454c2a6629ce89854cc50c534c32c639c2364f5276ad837ebb98b26a694e15841772dc62ca99a66c82ee5598e3325b83baccaeecb865833e16aee59cc760ce156585)
(k 6 9 0x57cc79c258454c34c1a6a98cfabe6c9eaba86985e4b39b21613658b3842f2ad830ce11a6a99ea2b65853b614384b781c163d672a669aea0d32e45fce15a545))
(k 7 10 0x15907596732d610f12d21ea2ee9b8679e2ad86cab21a65a4665d50d96f461cbb8384699eab396aa98ac85a86cb4a70ac2c284a86c8e123c1c2cca6e10a1d2384b52ad6502f27a9a65a8bb9610ac8db30eccaca08f2a5690ad9692a57938545)))))))
(br 153
(br 169
(br 112
(k 7 10 0x638be8bf18b16901f93eb38a69491eabbb6630e0ae292bb93a4d98e5582f21c93639c59cec8b49361ce16aec9bf5dc2d253b16558b38634b50812fc5cb820932c45a859d7d2e5b30b496f2ce4582e45d2a58921cd306059d2fe13563d795bc3023e83c98162c15233824d8726d795a41816e424d6951411119d691596e58d0c3b0233231c2d49f6cc1b589043b024982d48739d7d59cc3)
(br 172
(k 7 11 0x5d4c300ba244c130cdd4d4062d75604c3334ef06147918b60430ce75a4386e39b30ab62d750634f534e6cc87043b1e6182adb531ac5ace1562f459cc35bc09d23cbd03046691e099645813d4ab0479ea618172ccbb61561672f4c36cce75dcd3)
(br 162
(k 7 13 0x5d4c130cdd01da7a8a1334c33bc1b33a49b1860c7926748dd19a30d49062c5381f4598f20fa24d8121d8f26a09b1722c8604b51f459c8f6ccab03785c85d26a438c587d29d8f17f2d20b521d6724cc33d42ac4397716710e5dcb517715b1b35dcb390e5c8bb82b4b559cc339cd3)
(k 7 13 0x1a60871755dce70b39ce14d5a424d75364c30619ba9a859c871772ac59cc30c78ba94a619b2c48669de1792ce498ab0bd06b2ac9b0d9afe26a6cd670bd1721912ceed8b3b6655b1e43863d7518f26ab786e48759cc31751755fcb78bc8b485eaea4985e4c32b58f6540ad63d6905e86cc7963cc318f2ad7562c156ba8d99890b339c31cc34440f216930c55b66624870b315673b1e4d57734cf5))))
(br 187
(br 172
(br 91
(k 7 11 0x18b1372de7c80fa5784e942618674c293a69828cc73dcdd1da31a29ae09311990c7372b98ccab615e31d376740528a12bd9d5144458d2fac59c20bb5cc608af0275990950d623d8b2bcd33a4166698698274569a655b320699f27488151434c4e8c15f4e7)
(br 97
(k 7 11 0x5346658d19961411e62cd90f117e1ba1e26c98ebd9361ce18e2342840af675992eac59466ea6a08f62cb78514af11e4a83163c87d26c1c4d48d92542f41f8af23cc70c593623c579f239cd3057a6a17213a50b3226a1422bd9927c09b275690af28cf906c93a34c156cb82b59d604af254e1)
(k 6 10 0x254c0826c9d1427a98e0beace579967086348d0952145e862dcd04e88f7340d30419b1e5cd0c5c16228408fa668e905c95e17b59cad996709a6332060b3265a6a38420409d694ab6642cc40a8a1852757d34ce7)))
(k 7 11 0x3b6d99973857d2961cead80cb30470afa73865823db334c172658658bf3845d4c59a65586acbcafa31e5d4c5b220e15e57330d454d439c2ad370659c234c34ce70a11ce2f26596ea2830c366698e12ad8f02f2228b998e7495e32c6e4e72dc18a30cdd1491975e4e10a939d7d5a54d))
(br 115
(k 7 12 0xc115e89afa69c75c37430461996d58569721a6d38e09792fa184374374ce9915d4bc85cafad986995ec7a8a306061854bf6c7a8ab982f2c7a8aada9a1a70789a12d261a86bd8ba99b56c262898570beb32c18698dc986d3ae62fa15ebd84d4b90bb18218226a569a6a284d4cb3c5730f1332adb1e1853c434d451b91babe86c8cc9130bd30c5f5b334da71350d93845f46359934d8f1992863858359d59)
(br 193
(k 6 9 0x18b15ecbae65bc5ccf716f32d5900b73e49d0b731cdd14316e6c84dc790b793731c9d1370f22cec0862d351995f5972bce1564c3)
(k 7 11 0xbe8c8857604dd0af0af6d4be97938415d4d05d9976842e478bb21a63843846c870a26378709451e2dc83327a9a6385350c58ca1c29b82864f8f9664664889692549d375730ab199336cb97b098b2ec682dd972f66e80cb6649d1e2ce8ceb220bd34d8b4d56f0be9ba1ba9a813a5595e7082745595e2fcd359d59)))))
(br 118
(br 112
(br 117
(k 7 10 0x498a30a73341466d98a0b944411ea99266186285f8c32d448817954c5927c4099a03b94e66854d7d0b71b6b298a2a63ee6a454c9bb1e499863cb321614ec079302a9926538b984bc7b15b27d532fc2a6b78358cb854adede8d23560dc3c926619161730c511ec6ac22e53f)
(br 99
(br 159
(k 3 3 0x1262ac594a3)
(br 78
(k 6 9 0x14d1995641671569a811ec68f2ccab233abc9ea1721594d4a309330c30d9714ab9854d4515b16f2b6cb8a519315b28c8f5dd49)
(k 7 11 0x2f218324d6516517954caca220c35dcaf8244549562f26bca354cf50bcabe1935dd655242ac518b28c0aa656511056c21af2c09260adaf2c68ac95b514b29ea3c8c0828d815946054d070553595451231862cae086f05dd6f54ca35245f4179664e0b02b28c0a9a2caad8156a98936045e57305ab82b2a8a3cb0e1862ce91861a5e2e659cb7aa61532ac2f225854cf562c4d94616724cc366425e54ca316f0b924cc361c8b)))
(br 102
(k 6 8 0xc519cab664cf019cc389d2ac9b1651022fa146b2b32629b607927c136be9520538a327c5248f61c29c9d1a4c3)
(k 7 12 0x27e55824ca32fc15b0c559452ca98ce22cab664cf1490590da03caf26b55351435a5258704a8f2ccaca7a8274c391e17d57c7903389d23c1b47927c2743c92a2be59ccb85cb021723c916499860b3afa88823d534ec2f2a98bca8a0f223d8124c19c4593f0478e619c9f9b65f8498a31561721775f5991e42ac8b33c28c57cab89b15f29c6714d22c27459d7b0cf22c370ebaae59c6309114509161c6707d22d811810f509b24d7917b5f47930ca9))))
(br 102
(br 119
(k 7 11 0x5b92e05dd5b54c8f0d64d81fdab0bbaa6ad93e6d86d84e8b71b615f1cc9f5cc27c9da865d826cc5aa624611ea985d88f704cbaee5184e8b51820acb3acc8ac8da5248914d2a4594a289db5a0bf55ca904483c91ec3a923485dd8717d274565752f4c3)
(br 189
(k 7 9 0x2acbb85dcab12c2b21543caea2866093615620c57c16e48aca5984dab210615b13a4da4609b19c3d49d2cd7731c29c2fc59a5e1660a72cd5f27c4dc2ccb92dceb0a697e2b24d8ac9660b3524274a91a41564dc9f09b31c549ea15209d55cac93615929d432f4c3)
(br 161
(k 6 8 0x2e66090e1752965c863ca754c9f0b2b0613f634baabe5b81765c854956608a9826d53514acaea6787a84d9ad1b42c5491110da5249f17d2a43ac29ca30a709d26cbb2f4c3)
(br 175
(k 7 12 0x810244bd2e45dc815d4b30b92ec0832dcbb0b72ccc704b8c191e5984ecb321c1831cc4194e32e0a9b563f831976ed8a72cc9f1731665b9d62a62045dc152ce86a15316c1021b92e2691e33a4e84f8b711a2a4b90bb98b0d62b62048f54c5993605486511a88aee0b35953b314db063b42564524274a91a408f19c4e94e2a42a65dcb11755649b2f4c3)
(k 7 12 0x5d430248aca2ea1775d4c3aca4085e4c0a9a1ab30eabafa54854c276bcaaebe81027aaa6ba8ab95b059aee3b831c910cf204f5276b2b3200fa2eee69662cab256d990224b3594ada920cf564ad97a0ba922a682cd6520404099e7aaca0c75955b2aecc98a2fa2b659d4d2a597)))))
(br 103
(br 162
(k 6 8 0x6ad4d054b2e5b86083c8a91793049b0b31ea24cc30408fa2ea1ea459665ca6a16763c2ea9aab21752d460aca0bab1e4d85187a89322cc354d43)
(k 7 12 0x3c8b2b3618aa984585949b18a3cb320bd1724d8b70910f262818aa9922ca8314795e57505e9160c72b4790a18f25c9762ca0890c520565664143205d905e92218a40b2a0c5205795d4b513513522c136a98a995b28cc705e58954c18accaca559820ad31c26a5598215a07d3c41e2489955d4bd04d98e609862ea22c1664d98e2ce22cba9761434d4c12e559))
(br 109
(br 162
(k 7 12 0x4ed991520812e426c59454c596b426c1944e8b2cc98229a17230d532a4ef016770cba8f25d95a2ce5e42a6d58bb2de16739c0970c2b4478ab9365f85ccad5d4c116f024cad30d672a42ae1656704d13b2ae5691e06a134b32e535)
(br 157
(k 7 11 0xa98b90910295533145c8f2cc93f0b2a7e05e48f18ac69723c811e5c9de33e5f55f0acb3e9a93a5d84e818677af2ab8a9ab60d5aa60a5275955f55f2a430255d61173306ac855c2e49a897191605535e417957d995858d15336669454d5f5f457c57cbe8695995848f05fcef244ab594c1)
(br 172
(k 6 9 0x2fcad17a0ad8b72becc8b09cd4d48f3047349e85b88a1733bc2755f254274bd062cb3aae478609669a9721221263c85e9955d411e1e45c9764e82e4479762be11e5d823cbd5bdcd0b091e62dbf304c3)
(k 7 11 0x5f4a9abe1351e5990a9b1a5944d5610bc9722ae47b36176172bcace608d483c8ad244314b9346ba8628bc828cc13145d47354c034aa6628f24fc18a368a926a6091e09b24454855d3515247827ec697557c5d535175534c52e5810c5062856aa648aea2be9fb2a13f57c5bc4b89f52c0c157d8354c2be5d96f55d8b))))
(br 110
(k 7 10 0x58426ab984d8a950d4505b8548fa5184d4a3514c70c50608c529c5f87354c2dc3029a93e143304549762fd451534dceb01ccb122c28a4f89b9163c89b92213a2f62744f8a29163c813eac93a4dca29225d81a48b0b250cb381ac890b20c64f93a6082dc4dab217a1364d4609eac582f42f4714d56731cc3)
(k 7 13 0x15b0baabe2eacc9720618ce22d79182332594205752d55314d014ccc85e4a755d5322c9f8ad9530b29025a8704811532f4915d5950304a917a5c96108b0c117a22ca70b391e59aa6c0861860d532cd773ac2b6c68ab95b14d15b0c3916304a7635535e41ab54d5f0bc986abafa08b0afb325a8c154d650408450b372d995853b05949b514c7))))))
(br 188
(br 97
(br 112
(br 84
(k 7 12 0x9da8a5f431e97ace0e731a5c995292af8be85c9454ec2e4274caafaafaae0e75f433a9a97d093515d106689d635131451234bc21cce8634e70cd6046928a698246c691a2b48b0899261ec9d6544d491956a98ab8d90a2afa738a292628a78411656b02188a2a6218e4dc22c66a8afe89b84e88b54d130c726ebd82859d31e15348d692ad4d)
(br 69
(k 7 10 0x29a6f47d0b92340596348d048d5361435a5f5a352457cb3a6a5696a18d23454d4d364126398ab15328a04caa6c696a2bcad0c71355154d0ad0a292630e738b39572bcb55f46d0525875a4365610e757c26426cd31cd365ab15f2ae12355caf8aecb857dbf32e39c8992619928a5f46d2922a6c28c697d0f6665355bc9d)
(br 99
(k 5 7 0x19a1135cc9d09d09d7dd450b50af3345bc1a6a9ad257c9d5241f4668a48c29970a144d732754d)
(br 79
(k 6 11 0x11a2c8992d466826a5f44991e5a84448f33423411a4796a0a123ccd1558703e84991a5a85a8cc8db284cd1e41e408ec29b21ea3641848987924cb527415ac08678c61e4af)
(k 7 12 0x8d54d991e42bec697d1720da11a2c8368f2cc85f48f0499722a639c28429abe478ce111634be8f2c38b0949021942228c2855caf9ea2858d2fa3693a5a8be8b73340931b5652c218f24d572bc015c8f1e4a13342b4d3050b0a047aee34a920e62dcd9056b0a26cd3274db)))))
(br 115
(br 94
(k 4 6 0x3c43acb28275695241729daaebe85386db0633d53)
(br 109
(k 5 8 0x30a49972c68a29c92b44ec1611a5355149d06153b274d917d16155c2744998354cc5)
(k 7 12 0xa98990450b25c84e98216a304cb1570b554c9885d82dcbb27457a76628608cf16526a04c8ce1e4b513aa984e8af534c509d364b31531e22ce13aab95330455c3ac13a9a96109d2c249b5633d5331419e24d533648b0ab98a2ac5f413ab397d534ab9721560cf4d4ab982a28312a698a15a2c5950ba0538c48de9d98abe8538cf4d413aca8a688b44c9354ca9)))
(br 117
(k 7 11 0xaf8ab94d1bc499e206f126ab97213574c5f4b55143048883c8c12dccd024d8d1a454d2f0548d22a697b7a14d4dcaf0bd3043345eaea6c818554c693143359906299a2b45eaea0ef2aee482e48d584c136c63c24d5f04995a6d88b17a0bf0ae29a5cb1e2debbba615e24c2b48b0932a45e96a036c8f5dd570bd15a6ccce82b48f30553614d3)
(br 119
(k 7 13 0x1572744c8a904444caa65684c97a535811570a754d8b0b7aae2dea9aee0b7aaebb84985c89d2f55f4c429a5c8c15144ec4ecbd145304db05e9d114429a4eb4209d1e46902a42a5d15dc3563ca7634865d7712d7d0af2dc142288a99451ab4ec6936ccd)
(k 7 11 0x27423c990872e429a55d230a2936172678b763c26c26ab791e17267aa6458534b9028a9a95a27553304c7053a4624c29ca30692f6568c68b38c68ce615351261a855982548a698b18e2ae57d6f09f14963c23cc0926a99b20c5312a699515362c2faaf94d4c463cbeaee514113624d08de04693e0dd9717618d61d3b0c544d2315f32a18a8985e94d4ec93364f1)))))
(br 76
(br 166
(k 7 12 0x34c1ce659e20ad94638661d7304eb561572a5875f4cb0a906d9524682a4f715e4297e0c0aa69a8db08513a408a98352a4d30988ca1a63027b86a1741ee2bc651b41462bca11352e44d17730230234dd51f426ab98cfa924e98e7086055307a95a54838535274c51810a9aee708a9a763d4d9)
(br 190
(k 7 10 0xad0c11ee5e8af8bd0b93041825c8609d6182898a5a62629ce145226738568305532f4eb34c26a5c89891315a62844d5332a1d6348b92625e9b6032d492755f14508899d4d454834d5f5249d68404d2621f49d32c13455c22d532b4bf1b4e1)
(br 198
(k 7 11 0x36c289310759a62be6d9821ea1eae88f135a2c8385cd0e16d47a8da1d63647086c9ea54854cd31b69a8135304db2e4a29310498b23142d4d31b27a82a53102693132c6d3849d0385771d632a605730e159cafa6a2625487a8a2822d532fce11b4ad0b918126e3c45c9d613b55d310b79962de54cd33d4bd)
(k 6 10 0x60aa60db3ad375941c29d8698e154c3641c25a8c115acc89b97ab282a6758a99ea6985e9b607e4d889a4eb4270a6ace86082bed086d274e107096a1c256863c6daa64dcbd595ad))))
(br 83
(br 112
(br 166
(k 6 11 0x26e63cc382a5452fa0c08c21a633c62b66c7834db361d535a44dc30e4998f222a99455944dc4ed7d089b665fc34d87181226c7aa6ab830e69cc71875f53103663e9a6315536055f)
(k 7 11 0x26a26a5c8524b2a625a8658d3063aa6de8739535a4a9054ca951447834cb52ac0b21e5991536140cf54c9324654b1a4682a628cef08b1567398a173584af83b97354cc70aba46316af81c44096a31d5334c52cb095f12355ccb274204678bf09a9166983481961a5ad594811730d357d3521439c348d31964e82faaf819e349456555334c1f4cb2a4ad0cf1de0b15242c82a5531757d0a99561964fa2203c93eb295f2dccd))
(br 115
(k 7 15 0xab82cc87136a985c8a594d2cc55a6205c96150cbb15f0b954c54d4d2cd3b0d5abe55c08116e3c8c157cb9040abe7896107918f22c60aa6758a589daae1875cc1d622d8f07f116c3b6618722c60b12a9a2602fa49a62af9e22aea284eac26582a5530af91e5c86cd570ad3023ad53314274c134c3c421c4daa615f2e457cf14c42d4788c15140c163d5344ccf0a997a0bd54d8104098954d131614ecd9)
(k 7 13 0x31ed99351353042ccb9062cad63c8154cab0c71821532ccb904c4792b48133c0c727c204cf3d4d906593e1970f2628204c526c204ab94d01e4872cd5f4c42054533cf114502e4609eaa995609f5f428cb7334ef0d311108512669aa619a9d83026caa64ecbd054d5f444182af83043055723d533646593e32e5fc50d8309b0d32055f2dceb)))
(br 69
(br 112
(br 190
(k 7 10 0x57863838956588da2a633c1622697e30e162cc98a5a818e3696226a5c818e33daf1b4525312d41ce758cf196548fa15e28a658a997e17e0ae39cd32d42fc514cb2a4ad01ce589362ae444b934c136a491131c0d2698a932c9d)
(br 166
(k 6 9 0x19e57c59caf8afb4e6385f863a2631e6f42b4638c51941b4548ad7442b42a49a90a5cb02a982b493056b2e40869869ace9a856c771532fc698cf2a545)
(k 7 12 0x658a28e618a2fcab04ecab1740ab63d5b2ae2261a6d9aa657c930699561536b43c9728883145f95691b1a29232c54cd315b0d318ea9b0a2a60c74bc9d863aa6c28226638d22a53567416e7b8d909ab3a226b998e18b54caf826d534d4d306d1232a49a996c693a15e2d44e82bca309aaa67597e0978b28a14ed73514cb0ab15324c3dc730a99ce4d854ce73ac2ad8b34cad)))
(br 108
(k 6 9 0x54c788b715339c16e32cf70b739d3b01724f8b76348d1531536054d12f276172af824cb354cbd3ac31c658ad94d2dc2342854d33cf5)
(br 105
(k 6 9 0xaf8e70126d9aa619e4d9d2a28594b105eaca18aa69ce898568ca96124c234204bd0c517a49aa62a63045e9ce758b299b1ce18b624b2a461361fc4995b06093667859817d8f30ed998b2ac2de549810cf62cbd54cf5)
(k 7 10 0x15b1e2166a9859a7614d2cd310a9966758534f11575f430ead849966a9a26246034926a998a15b4bcb728a638535132de56c55cb9a7616616e1264fae6af859826aa29613ad7314513b0ece18788ae3662ae9d8fe1656cc1f5fb0ae1cc9344ce732c09b5f55f0c55342ace702a4a68fa74a8a25e312a9862a9a2e654ce73d4cf))))
(br 190
(br 195
(k 5 7 0x669de165514699d22622626985155732c4c4a2b5e738558cd17e39c524c7157292594638a934ce1)
(k 7 11 0x126758668569c22a6a2bb228a608afa62326292b78548bd55c594b3832d3b246ab95e17a60bc204f99a7785b85b99616e699d63a41668983e9d64c427c44c9333c514cb113262514d339c33c3343695e27439c549a670b560b733416e15e4f99a778679e23a433c698ca8a9a262ae9d8afa62629ce0c51e456857cc72741a6afa6232e1e45686393ac284ec2a6bb99b14dc90cf6cca281e5652ac6d38599))
(br 198
(k 7 13 0x2b62ec51454cab1626986987a9ce658578bf3843846c87099e4f8988cb0a99566987899e59832c32d8719c3c8af8478599cea99a65484d44d5d11443ac1b4f54444d454b1217e61c578d3384ad0e130a0f539c590e70ef18e708da0b998e70a6a4e870854d850e11b51109dab6286af96e6683ac55078aae9887899a1a62a433ca13d4bd)
(br 214
(k 7 11 0x4bd5b19f57c444ca86991132ad9869b16a9817a69aa618f6555f3ac4bca9a261491a615334cad38535030ec0ace1a66249aade0668f56ad8b302baaa60c4a46b782e58154c1c24e8cd5855b614384384ef16606990208134d5318e7a8699c25681c297b820ab69d8f0eb0ab13e31ce144434cb73342c423458ba21d63340ce34d533d4812f565)
(br 206
(k 7 10 0x22b0a4d43846c8cf27c444609660cb30e3387913534ca90a10a1332c2870a921d638535079024d53384d32a4ad0e1028cef2c4292b29c25b8a4a226681c2ca87a9316258505141498e70a6a4e8ba8ba863c4a2483645126226e4d48d744312469753c44c434cf5274bd)
(k 7 11 0xc2a760d369c3847b59413e898699760e134c5d63c3ac102c29c2888af83322f5652be69ab65b8a997530a30e654d89c1187362c2aca2a64bc54d7515332ac285d5a725eb283c4779021a6614e11758f15b2be0ef1c21de9b8c7524c2aca5b8408a99d62922a6c29c28880c13d5530409eaafaea1d64c426854c813d56514b13b246ab8b7ab60409a67a8cd54d852f5cd)))))))))
(br 195
(br 83
(br 112
(br 178
(k 6 10 0x4c418e5aafa3e84dc9331e4445154d06991e30a11e2ac9524c88b1a468578479a606934c850d32d4ad050a8a0c769424d45244284853741c45a82ae6193e88829a7cad20b14c5492dccd)
(k 7 12 0x33986302c18a6b1aa985f45f54530d6f050d3b5144ed7d2ae111634be86352322209f1946eafa4e8635232227a831ac298ac7aa617d28acea9ab480f530c23cd362d69131302a68274668c730c4c4cb0a48a4b9a9898b34d7d57c5f455ca98d2b025159d28610a30a6c8af62d61))
(br 115
(k 7 10 0x7882d4c5061b56698618ce8ceaae4f4d36555316502d49318a788a68d32e55f4c4165093116b998aa9a260a526aa98176595cd314274dd5f53b01f25a8c15955706ccb53d460aa6165276b98b2aae6585d86b1652842ed4337545)
(br 110
(k 6 9 0x54c2d29d869869869986186c58fa186508a993b50cf95140c354d8113551454c5955f62c276a29530ba93a31d7f05b9869b8ba85bacac58fa18e15f2dcc3284f5)
(k 7 11 0x27c57cb701e4ca98154d2316e14d17d2f450abe9894530c12630d5f061aa6a28918314930b2b16558c587d066b72316c291e1f23025498a61aa618b2dc1f22a4638ce292e985c8c726cc357cf534c186b283398954c54cf10f74ec276ab8a48cb18b34c30cc757c09b62418e3389b57cc30c098669aa60294c357d9f0314c354c0c530c69aa6e88b96054d3d4d9))))
(br 90
(br 115
(k 7 13 0xa293a5089b15a0a11ac2a6d587324cef17d2a415c358514a124c8b02faa2ace55cc6a6a09e8b94c57d2c26455f17d2c210231eb38c7ab6a2aca31a11e26c1fd776ac5dd5b54cd31532ea58454cba96163454cab844d576bd7d31408b166a9a264ecd9056d493c455d7d2c22ce4bc9d863cf51de2dd65514cb)
(br 112
(k 7 11 0x2a6558cd17e12615b48c9b17b1162bc54c932acc7057ac228a31eb295a30a5948d1450a99492b5656b42c2c296533422255c63d4559424d616341571b48f11631e0a35953715f2ce4e9262ce09d24d572bd7d30c5140b7204f516763d65185274594594595452b45849d67417ec799a09519a2b56563463c1312b54930a388af8ab97709354daf15311c9d5f4d3)
(br 108
(k 5 10 0x9327d535d454d6513d52411e66854d75274f90c4a9278827474a4612611e618b73d4d30f52c23c4cb)
(k 7 12 0x23c2eafa0a115e3596f48c1762058f1535f49193e15b15e4fd65143186af96e06189357d31049aa6a28ad848c62ab6bb89185155b5dd650c316e1262de2debb98b2dc126478c730dcd322af85e85e92618e057dab5d4b3926479860c0a46bb85ddbf0dec785949b24cab54cf534c59424d5f22609354d450ab12632a584ad96e4c454d4531ce9))))
(br 97
(br 112
(br 183
(k 5 9 0x17331c156c797e23c594e0811e4eaee6059d1654c5490b096e23d4319d2fa31e7a8b294232d45)
(br 193
(k 5 8 0x2e659ca189b8585771734edf316170c13e33b560635ccb094328d53)
(br 73
(k 7 13 0x2bed9873ae639859d3529a366af9a62c25186cd691b357c585736fc2ce9a8b3a9a2faafba615f66ca98b3b5a15f59c8f0a939c898a288f15333e57ce70b0aa689ba61535a4b0b7ec68604638af1cc518d284aaae6981b2ceaa65cdbf0af0dd31c604d974d6515f0e717e27d530d923dab08f16748c9d8be8c757d97)
(k 6 9 0x50c5356914d57c1ad54d691535844ed5f634292b98316c0a22a9aca11627c2a457a8a15e13e2bc6715361439c5b9364e8b38b496750c5946c84a9a6a991ed5855d232760ab97231c8b57c59c36673aae17231d5f10d97))))
(br 115
(k 6 10 0x5c8b38a698a788ca84585499524dab306a9819c60d8926aa9a261822ac57cb90a698a78a6202ed7d50d5f0a1afaab8a198354d3b1970c124c126609b617209d23c2ae59d352b4c134c0b093a9a9162bc2dcbb37545)
(br 119
(k 6 9 0x15308f27423ca197229a2a44e98a2a6316ab94330403789326c9d57d310a997231e2a67a982a282ca509826d81eac68a9aca08f57c1eae696554dab1ac31eb286d8b757cbb0a99462a65948f5bccd)
(br 120
(k 5 8 0x2be4db5a614a48a9a2613614d614c514919aafaee17a5353b)
(br 122
(k 7 12 0x8b06b13a08d1e4cd09aa8a0b7595372ec9f09aa8a57857c38a6a1425b85d854c6b71c499366385c937052aa62a69b84e8a111a5c93e2bc0ba9b317239aa64984694a2be534a496e47859d4d2a638e09d6549357cc73643342745189e1123346149d2f455c0ad1adab54c8b05cabe0ad3046cba61b2dc8a9b0a4a8b78e9abe5b8a295e16f126a98e3854d9524d5f31cd3)
(k 6 9 0x12633424cb7050a8a3349f0a28e628a4ec9d2bc3141761574d469926479820d323c6599a6d84dd7b15344c09323d534ecd9))))))
(br 162
(k 6 10 0x54c304e734c1a613a3dd35304db0af182584ad8638305652dd970b796760459d7d2c29a9430db34cdd054ca31b65f81fcaf32c24c4bca314d13aa998e16736c10256aca2cea68df849aae62d5334ce1)
(br 112
(k 7 12 0xc50664579ed6749d34a6e8a9b1ab089880c536c9d54d770bbaa6c6854d730ceaa6afb02a685f9a510a2b42142dc9b8a498ed29ba1812926395353431c7b4b09f26b41b5996356504a831c953758d0afb4a29ac69520af2fc54cc71b4292638c582e41974c409a629a55ccb2757d)
(k 7 10 0x1a6a98478b326a605490b3b1a1370d354d8d5dc08534d536054d0bd3161b4d2856d7715762d8d5942a66e854d4d2ca2aebe9ce0c11cea9818aa9aca488be94a2e4db4ec5bc9a9812c232a2f46e8699b63d434c579ceb28304db1e20d355ce75f5130f117d31457c2acf502e55f5f4e734d31))))))
(br 202
(br 90
(br 178
(br 199
(k 6 9 0xf92ea286694b9b321c227e2ba6e19e3e42a6699c22a60fa44c34cf56b4bd145091bae382bab9a1de1de9b8ccb5e57dad3341b234cf54f481153091116778e90cf4dc524ec8bd13f6344fd3d6941a6a993f6bcab)
(br 136
(k 5 7 0xcf0b7902698d94f433c2b6409a631429255937384ad0409c23accd)
(k 7 11 0x27a4089eb3228a50caf0d94fc34a7381227a98eaf9a60afbce0e157c8734ab0834d5f2b6638bba8a2ee60d3775c2b6638d2a8a3069b85d46991e5145fcab18e1c233d3724c19e31c671c117c4c4dc8bab8226ed697a3521f2d8854da318ee08f09b9175705cd0639ea1d69bb5a668758699ea3653d205b3023d43099102abade302a9854cf53645bc5bc57d533d43d4cd3bc1a68993b3a523)))
(br 176
(k 6 10 0xd3384510af294384f93060d34d44d58506287092aea87c9b2c691a0e15f43a40e730dab0bbb565bcd33859d0164f9634d92743ad3d13f2a648c67448cc6b9e7789d8b313b63d430f92fa0813ad7557ccd)
(br 173
(k 6 9 0x1a67459d3d454ceb0ccb0aa481a6c0aa6a285683d4f973429239cad05e8fa19a56942e088887cb9a634c50ad31a7489189d15352428a4e9f21e23ac1a691a263d4bd67575)
(br 175
(k 6 10 0x18152427a9887093a143262b997f0a4b4615ab99161c24eb3208332239c24ce94c452424c831ab5cce1029b666742a64992a759a6be8674bf9913d42dee099d3ac65d3f17d16f3d414ceb50d75)
(k 7 10 0x31a26e28a5f5776ac34ca297d5bc4d49b8a4850dcd6458f0c4935524c5aee246302699353121d6a1ade05ebb21427cb9a2e663c63c977058d14360d7501a6cda8a738bea461915f4c6aa60a1afaa99235bc37e888a2b1a14534d6f01a6e7aa6625491a5173316e48c5a8a09d6c59d5f5ab5dd57)))))
(br 83
(br 108
(k 7 12 0x1d63dd5318e5e85e93f15e668564f11590ac9e2ce9d50b7b2e625bd2f42aecb8af27e6685853b16f54c32e668b0b3aac93ac2854c89b5a0a513a7c94933454c18aa9a2639a0f11f59d564bd5d436a548286d4ad218b255590789ad2547cac2468548584c53e40f9584ac98627c952743142eaa98ac92ad482864aab2e697ac6854c73aca2ca7a816e6993f57ceb0cf16e2dee08b795f674166d98bd96f14c57c690614c319e6992ac59435653d)
(br 112
(br 102
(k 6 10 0x57c63c4e8c354c2bc274a313691826e4fc59664142a9b0a16528457d9d524c7032a92292514a11111a425e5293f1649f15f04fd8f594af96e29455cc68348595f523143122165593e42d25f42852354c08f34d7d57ca9)
(k 7 11 0xceaae29239d5308f054d692a58d23411e26e20450c25595bd34a069ae6a188f5141436355318d57ca9028ad28b14c4bf1961ad20454c5146925454ca934c852b41575ec39c731612b231eab95e6183e47396e1ce18c1576fc6925417ca930cd30988a12a4cb091ab21864fca4abe2925cd5331c9d))
(br 115
(k 6 9 0xa99665c8588274baabe13abe97a6585482f48b15e7899e2c22fa594b0a862c22261852753b5f55702c2c69e22a48b0eb34c44c9d54cc5)
(k 7 11 0xaf1361595d4564af0ac95e2beba86ecb8262458ac95e5e8ba9452b2668c615e15e42862861abe3394a0514b74ecbb065d5916e91946034a765141a450ab24e8514a15d4142ac95e619de13e0a513ea9850d574ecf70ac9860c0b1e7794354c2865eabeba81723f8b757c5853b4fc4ec19abaabe659d60ac8af30ccd0c3054986669d608f302a9854caf91e2a6599720b957c1569195954ccd3d4d3))))
(br 78
(br 112
(k 6 8 0xc696f0bb8ceadebeaae0e75f55f15717d57c5245246713618363cb7b0aa9ad20c29b2c58314364956ad9d5842dec68be8c5861634f91570abb3a298ab6143d4578b91b24a85bd9d4d559)
(k 7 11 0x1612a657d8f15f2dc5bccb8af97727647a4611e1425d855c8f18528597564126af84c4bd26c5658515f0a91592e49b1492b2c29ea69857cac8a91765e823ca13342faab831557292669f26d8bb93b16119726d590525535d462cb7863aa6b486344d9f2255593d42b2c2949047936314bd3c4d915f0d354c54d130afafa1ab5f56906159d3146cac29d9450b90bb2f42f4d9564e7))
(br 186
(k 6 9 0x16204599ea982be4d99eac86282e4eb1f4d9024cc554c98839c7d564912f42b25e84d55331439cf12b41a6a99430e69421159916f42259434d530ab50cbd0568e2244f915332e1375ed65524cd)
(br 105
(k 6 11 0x6cca2aae1ea3143d4631ab39d5301a57d2e463abe08b14333a2287118a5693d021c73972ac8eb2f491015962ca192ac691a1d65e8ce82b21e98d3d4954f4d9021c7354c2bd451560bd09b55c9123ccd)
(k 7 11 0x6789718e28a4f49117d2de28aab8be92f57ca90911d632c7a831c549c23ac7794266855c31ea99b2b2863d530e1244564f118d365730cf03d5532a4e10c7aa6564d95bc0499c2a9824ce12e4a918d0b7a7a2f48f05eb1a4f4b936457c31e57ce754cf16ac2ae57ca905f55f4bc559e2cc9161456ac4dca18254ad19aa2aca0cd514a1ac21b2334385371450ab63d435645143348f0c50c526a4f8669de7893755caf))))))
(br 97
(br 209
(br 161
(k 6 9 0x594356a2831a9db06b096563c62c5957b55c62c67d831990c11694c4c5b5609d1829db3ebe86ad315d55f05a4dcaca1a15a42d56557d8b0baabe1a6384384ab595311650c8b1e5f5535156f)
(br 152
(k 6 8 0x2f6bea76b481c234d6f5241c22fa63d975bd4559416a73965073ba609d34c9b5a42f666423c78b56bea921a61f2baa9aaf857c4eade29a5c8738cd3c434a66d6551557)
(br 197
(k 6 11 0xcf8479653d44ec694bb96f595450ed834c398c7595c72760b2869bae378c490ec795f6aca71cf15f6ad8354c1535843ae15d8f59474d5f29c2ca9d8a29ab27a595771691692cad5abe5d8c789aaee2d25955f5bd57)
(br 98
(k 6 10 0x175594af8b28634ceac29d9810b097630ab7aeeab89a8b79e52e62eabfb52116d98306b0b562c2cca762ca2ded58d596f22c6986cc6ccb1312758d99eabab02175356c196f5dd53)
(br 80
(k 7 10 0x634372c0ade16f3bd7554c6245bd8155c5d55f0a9bda5144f5991530e15149b0c70e1514b51bd3da1c2cc8abb02332535770ef1c2a2a6eb286aca2975070a6ab7aa613728ab989aadeab855d990e16f45bcccaee4ec19a7783c9c2a2aca2ea26c9d8b7b3eafb3a0a4a6a16f3bd7554c2debbaae2de16e9e8b79536143bc70a6eb285d57757dd3)
(k 7 10 0x15f15f29c57cbb0e70e144c2ae5ed1329c2aebb93b28a5daca15f26ccf8a99261ba5d8458ef3c5ab14d2a6c18ba83bd77594bd8c09570cb58535043aeeafade29a55c2aebb854cd35bc5dd5f4f4664b49753122ae5bd815242dea98b4aae2ee4ed5f644302ab81b2ab97660d770b29a63841c26ad5317755d355bc1575bc585ab5dc1496ad7d4ed5f6748f))))))
(br 105
(br 162
(k 6 9 0xc5aee0e12742dec79773756106e9776043757d59c18f63426ac6aee1356ad7d59d4d14315a2c41f26e9221b666863caf0f939c1f2738b9b1e4996ab284a9c91221ba7c9491ce2fe0f96ad6724d53)
(k 7 10 0x17d534ab855d6506397d59d4d0be93617b3d4c757d310254f557cc28a985391305794e33ce155d7d1351352bc54cd95858b14905859b316478b955c5346ad6713d30a334254b524412ad5ac21bb6746ad8b16f05c90ed5ace70aa6c082caceade2faa68316d58bb0875bc9d0bd12a2fad99722de5845f58b23d570cf047b3a25467b561bb6756f54d77))
(br 204
(k 6 11 0x157615490bb89312f35660c50d6739d5313b2ee2cea2aae18e5dc6ad3b57d7d0674e12749e866b0a07093a3353b6345dd45584093385530b3b66ab87085599a9d83bccd2aebb8cb8b3b1e1b63bc5baee18f50d7d51565)
(br 87
(k 7 12 0xa285cd3b5340cb985445772929b87cd73515650788c19bd0f111ed5afaa68356378be96524ce12860c886eb52d5afa9aa8ab38254e11de4d45ec59a922ca4d4f09ab2cea1ac21e24dc12ab29355845dcc789d9262ee9aa8a15213527c4d4bd3c42765dc1ac5abf61d8b48a2afaef8bb83857d4ed8b2742d29d8be9ce5dc8f6ac36623d7d26e17d385456f42fa4e8be9773161a5b31610bd3c42ee6c98f14c32e4e8d2ce8bb92a1355f54578557)
(br 78
(br 213
(k 7 9 0x1671e22ee2765dd8d54d4d073af62624ed5f1672ee5bd530ceaee33a5dd3b070af689aaebe84c55f0bbaa6a685e8548ce67c5fc2ed8b26d7d08993b54d855a426a898be8beb0abb83853530a9dac21b61352ecdd1612d208b6757d38545)
(k 7 11 0x1771cc6fc8b14526265d575ccaf8b98c18ce624c8873977262c2acea68a98c5a7a6142a5455a414517f4ed8d3e4c29355845dcbe9451455bc5f428aa9ae617d3425d8c2adebbaae1d33126454d16f2e628aabafab3854d852fa2a6a287093b28a5dd4d5a5bd))
(br 69
(k 7 10 0xcbaaeb28514e7aca31aa986fd5355d730a994514583ccf0d9a4654ccdba628a2e6a6b2eb38ab8a28a2b36b2863ce1226142a2aa6b783858512214d384a918d36414d2a4e15142be758c08f53641b24a8c689b2a4e12e43842f4d923c1263c85e93539c5247a94533c524d93c5ab)
(k 6 10 0x19a29a548538e23be5bc59d7d2d2c78c097d70c38436cc515230a444614a1335530b31de1143849501f54d384a92e41f25a8469c20ad3145d9b61b62ae778778623e4615493348f06688a26a524b30cd27cf1)))))))
(br 105
(k 7 11 0x1615941615955b1ce0c7b3aad956bb80875bd3150cb0819abbac2ab819accaeeada461435d413ae69910e91ce9e8cc8832e6a4afa2fa1ea0bb5ec5f56f5245855b2dc1ea385cd48d770e11ea12c91b16af86281f59d1d2708439d60ab29d8b021c7d6ac5d55b06048f21c55adebb85889a97d3846b4c09570f39d2bf9260dfb1eb295b1775bcab51553)
(br 101
(k 6 9 0x518a517a9d8930b28cd514b73ac16eb7862ac26c8ab82c24eb3215f52d751cc3d455d1302e57d57d3124ce7)
(k 7 11 0x2bc4598d0af5f411656854c87234bf07aaca2cac6816e9baca302ba97a15327c584b74f4d917527e0a32043c93f2dc3d44385d8836ac2a64d8b75d456c97a7e4f99a13a59415615646acac6854d995f44fcbf05190e15f2ec48d7515e4f84fd6513f57cb7334ef0ba96509889d5d4b0b1a2be276a18898ab54d7d314584a98b083158f54d131766c9ce1532622a6a29d21492742ca498a99168985255b0cd594ab384c7)))))))))))
(br 133
(br 105
(br 112
(br 190
(br 78
(k 7 10 0x16a74aae1632ae2eeaca66d78ac9632ae18647b1e1734c47484f0b56bc574b182b4511d2ab8de15958cab95ebf891832d9721c2ba74aaeb78ab818634a9232c73bbe3162ba74b920ad1668b8408b12d461b3a19639c3a46561d5f)
(br 90
(k 6 12 0x16f44c2b57716f0538ad5e47485e4c495a47aae04a84d4f41c4ad08f1f46f07915744c47902b28ee05d29c57c8b0c7aa657c8f39c594a4847aae19aae95e35e2ae316b1b1e15358d7f0c727a11eab98757c93)
(k 7 10 0x5994d0b0bda179594811f42669e96208b1268b85c94e1632de3f8af4ccad08f29a15e23ca692a1ca1264a8fa0559f23e9623c89e85d0aeb2e32e0b53d047aae2e92a0ae94e348bb823c6f605491960ab21c479ce3e812a1f5572e42fc67aa60cf54d450ab94e4795a54822cad0af2a4cd)))
(br 172
(k 7 11 0x5347d2cc2fc57820418e408faae94d2cc9508bb0a266728282365852358d29a5c8988af96613129c65863cb7a660ea22d5d2cc8104084cc812bcb33a431618647b1e1d22cd7f15d4fd852742044a8408c5b0a4e84cc810989724a90a26617233a24b7e282c988b394ad02c98b09d4c4a70af2fc2346584e95e5984cc812b4cd)
(br 145
(k 7 10 0x2b6c096906193ab085ed5b16f55c55d8909915729c19ab4856af25aaa6c2861cbcab62f2ab831668d692d4c385a87a9952a40e65495abcaa6c68bc862d5f15ec3a9a08f226ca85f865af2b185bd130bf15f2fe3e9790b78ea334b36b4524ab91ebb8478d91931891d4f562d5d)
(br 109
(k 7 10 0x17e2cc2b4292b79575dc2fc59abe8b82145697e11e5c8479664c811e518ad594a6827456b0215a47abe618c38c0abe15f23d5715f4fca70b31521872542e4855340c591e6c9521b2534b92342e45993a05bd45595932b541)
(br 199
(k 7 11 0x1570569eb1d4274f951428aad96350411e28a32d8d2341ca1cab098b2e53d0750aba8a4595ab28b198b57c14eab8ce98d5041635048f17e15629c62d7933d532be2e85e54517927a30e6e58554caf82d4226429161575dd932b461c68cb54f417e5a99ab29022c62c62d44f4c597ea986348d0a2b4a55cc595a0c596a2c8c5b465853d59458c4f58b57c93)
(br 73
(k 6 9 0x9e97208b214ad1a728a27e6fc4fda962d4d0618c597317dbf063ac6458c38c5ac6d4abe15727ea68989811571a961d8b57dc515715731658427ab18a9b76172438fe31657afe1992d4a69414fdb3)
(k 7 11 0x55cb784e9f26a458ca28ab9bf1636a58b5342cc2cc990469165c85bc8b2b56504e98658ccc8478f51b2c58c685489d5756f18b5855f0cd30a16155d3d0cf0b35bd5d0428124e50a7215932b422ccd59458c58da728a1636a466b16a68a68b18f935233565066b16aeabe28a1852f267aa630a0cd5fd795344fc33c3357f5e42a6bf93f61d656cc81)))))))
(br 122
(br 183
(br 174
(br 98
(k 5 9 0xca85ddbd182e881bc8b624594458ada4635633c8168411ee7847b362b64b9b631219ec988b4d420559)
(k 7 11 0x5e9ad13530a2b2b9a262b29f86789a86255b0724897a2d47d0750972dc0cf075930af067946608ea27e5b8d60b51b2ce8acb523eb161562dc0a92045f2f417a919355e4cb15f0a2b56226abb22246c28099255952c65e98567436c91959048cbd1f5930ea2d22461787d12e2b22b2ea8d1acacd96ec58919355e48f15907536c5dcb71822d42ac22cb71b6668bb9352f4b3))
(br 198
(k 6 9 0x2a6c28c295a15319cc297abc93217754c37255ab29982bc5bb1e2ae2f2ada465a8568b297955c15abcab60b918a468cd1990c54d4ad564c3)
(k 7 11 0x2b208754caf9595d4c2861aca05aaf2505850b5594316c78db04796a56d235d4bd05955730c58d411653342aeb2858d79316a095ade89999130a11ed78af9532cc0bab1ea0ac657d8b05a8cd6142dc5e8cd5d5796b42a628a4caf20568cd2ad594cc19ab289a95f56c4d4b2aae18f7b4dc866b4613a33595564c305e48f062aeaad95748c11ea995f1bb5958f2d59d)))
(br 175
(k 7 10 0x2d56931a19aae8598635a919a5e9e211e1d423dbf14d0a693d58c8f1872cda919a5c83164786d94eca81322d4f3b5247ac618b29d8754c0ad30d591b61262ba6d8ea3160c536cc8b0e5ec30cac82e4c336d636a41b6538ab91e0c361c936fcc7)
(br 159
(k 6 7 0x16ebd8b197f57418eaea9a1876642bad385bb3263aca18e5a45d56307c98a15d2cdc10b497a1b62f4c76746858b5fd41)
(br 191
(k 7 12 0xbd21d5318e16ad78366c393354d311531722b429c6716a17a2d4328b90a9a62568a720579029c9990ea99660db0bed998b17956c5745d5534cc159062b526d98e518a09990b962cb758c29c18e6185f7545e5bf1f2ab8de28210e5a82f88729c5e55b19d2f2bd83c4282575c715a314c728d630a30b508d040ae64398a53aae67856425448ddf3c44c462b320852740b775c9531c30eeb876c5ac6030caeb3a5e4f13163e8b289a9590f4c555caf)
(br 199
(k 7 10 0x15abc889b26ad862d4158c3c4ca8204a75e557062dcf18b6dd590b4b1639e64d7754c54cb28ce98b18b18b54d33153316caaee1455dc5e864d7767448d8d5e557099b5e2b21d55dd9130ace827a378856a4504b762d6323c047b9e66419ace93d62d7756428278823d9d5145041f2ac9655158b58c30e5e4f11795143358b55caf)
(k 7 10 0xa6ac60bd90266419a55b16ac82dd4558d7718b16a30e1d47c932ab811e66418e61866956c5ab2bb830cf10c2aee5e599159515576fc17357461ac626a0cd29c57aba0f1674c5b2a0db29d790bb878b2a1735dd5d67432a2e6bbaba628a99775e5bf09188b5e5af55ccf))))))
(br 152
(k 7 13 0xb12b25c8be8579975656f04893a2e55f05190e245530514b1534a98b78b7ae6aca661450b92442de56a923b8af9261592445495e6185b8af92628a54c5bd495f4b53a45cca48a499e1592a6b99492ac2faaf8499230d689745c2fd335f5532f4f10a9aee4fc2f22b261af62fac3abe798b18cf05aac6bf93f1871a90b55f56357ce7)
(br 102
(k 7 13 0x4e94e1562dc2dd790cf2cc15eb985baf20af92ebc8558b71f4b904b85586e358428fa56a2e0b75e4568af9792cc8b0b71590a9ac61575f5775fc7f0bea9a156ac95e9989f9570abaee172ac90a2be658af29ce50599020ac83eade3f956658408c30a733d5706595614d20423455ab28b8a71865782e45f4bf58c1f45c8bf11732e59aee5e9e20af1f45c8bf05b8fa2e430cbf05790262aee0af4cc22d5d564f3)
(br 97
(br 121
(k 5 7 0xa912a748254e92bd570d915eb785c87704e92a5783e89d36559)
(br 120
(k 6 8 0x11a588b90af17d58cc515a04c95e5698e04995aa4811ab794608f6149d3648b011eabafa918918af9160b955d7d58cbd)
(k 7 11 0x5bc9d0b18a28b24eb1623c29ab181c585564b796131418b6149d182049b0a4e98a6d83b96f19e16f1dc5bcaf2ac31eab8b2ade4782acad0932e460818d2bab791e29a5c92a6cab20db2ee1645dd7d0c5182b091e0afafa0b212abbaca3b8d9058abe49972b186c8cf0cf5345a8152ab98f2bc31eb18588a955ccf0a90a95f56f1f42540baab82a55733c55d6f1dc498a08a92bcad514e9)))
(br 87
(br 172
(k 7 11 0x7d11a02cccf5747d07899e4692a2ba166408c5b0a0812dce9274099afa729022c655c55ca0902478b31572de0ab5dc468558be2de5ba66504e92e42665f41d4beaba3e84081ccf924c1d2b78bb83cd773e5332ac9d028c9565c558248ab3a47c8e7234c501ac3e941204e5047a662e428a3593216f4cce92dc102be85f4810ec55c8f39cad)
(br 162
(k 7 10 0x3642dd4d5dc0e96fd775740be9b3595af61c3be6785f4b529ad7aee0c89a56741f2ba96962d410c59ca16a74acac7ac60bc9ce4086b0e75f46fc3e4811bf24c0ad5e5bf35ebea9a3425f4204be99e0e92e45f47c96ac7aca0e939c3a43a43d7743a4f31912c2c7a6aab83e48131e5f41bcc78ae96ea0815a379ca63c5743a4ad2dcbeaca0e5274ab95d4d56f)
(k 7 10 0x3a4ae96529a5ed3f09a98f5256f02c57d534b2839cbd0be962a686f4e759481023cbc93272a46ab8b294d31e29abe86285f1f263c39d7d1bc2fa584e92dc3c5230bd0a096e478a09e218a23ce70be90207d2c4931412dce92e563)))
(br 92
(br 177
(k 7 10 0x5f2f44cd3d13f05f2f47d0b2a824cc8f62c0990fa3f88f2f57907d18a33c2be499231575f4bd3c41025a89991e11e16e5e8afafabc8478c2a9a19e23d7d314e7159165504102738bbaca2824eb5a16a9e85b88baee15f24cb15342c28b8b55f4e9)
(k 7 10 0x5fc9f965534029b0e74a820919e25e94d5e55b0729465bc5e4748bc8e95bc7f27e1ce47aae2b655c23c5dce92fc5dcad97b03a4a95e55733c3a45e4b29ad2b41652b4e96342f2abafab7a8a17d3940e733d930e915f39c67aae0364c13a58d0cb5f56f45c15b64c3a56f635410abaee2fc3a56f4cd59))
(br 115
(k 5 7 0x5f55917956c2b45a94158c5955716333c2c25b8b31872ad7f)
(k 7 13 0x5e8585412b24e8628a72826d82f56f0bf8fed785eaf227e53855d6f1320fe9984bb1627e3988f08f0ce93f266ac95b2ac45ccf1f4ad0aca7e26a0b517aaeaca5656f2cce50b50a68a68ee58aae27e2ca0fabeade15a2d45b04e96234a9208f2a45685699e26a5882de56aca0fe33d732ac8509d059aba6785755928a13f275612dcd93a429a1d23b88555c48d490a0902658ac8b79962de2b5492ac5f45f52316115d205412f4f1)))))))))
(br 108
(br 174
(br 172
(br 183
(br 200
(k 5 9 0x15e6782548f22665cc31bc2358d06085b93a58c2dd3f3d47298e22616e18644cc115ee785bb7a4fcf3)
(br 206
(k 7 12 0x68c146bb98908d19ec6b36067a26cdb261cf5dcdf8b1a4613f6fc2c63c47298e91b8637e15e9185793f2fd6913315e1332dc9713f28d9b0609422cc30cbb57d8b0c68bb70c386dfa6e5a40b728c4c8c331d9b5fc18e50831ccf2bc22663b8615e14263b2e0f5214394c72ed73)
(k 7 10 0x2eae4862982b983d4c162c336e487a9820f530597044d9b31d7f62466c66d7f04eb920e51f5455cd9519f2fe37a3059718b2fec68b9819e5796351419e5092a0c33a4c162da1734336b280c127e509eae08e95fc36c3045792a336b2b161bf2bc31dc30f999b2bd970e090a31cbb5cda9)))
(br 169
(k 4 4 0x15733c17eb1858d9731d7f)
(br 162
(k 5 8 0x15ee0b2a645575cc19eabaf634231632ed2b82073a66b98bf16333c65d9f67577)
(br 197
(k 7 12 0xb183949931c26658cc32741664e8f31ca2c617f28d3f13f4dc4fc9d14dc90728c77447889f87995e628314f13343cc17e5d5332c66193a1ca5d4b186da7e2985b89f9662fc628619bf0bf64c58c9f96e4e87ace833d3715713765c4798e0bf5a4bf93a0af31ce505dabe5fd6306a4e131d3f2540db194c9aae1132ea798744750930931b4a110a7a98e0bf9867a8f3274c1)
(k 6 9 0x675970cbb5208f1a12859767577073c8d2fc10230caf0e72fd774cc336bfa7e1935fc322cb8c9b42b9aae1856846345fda93221fddf05799e4a82ed5713a266de9751834fc60cef85fcc370d63674f1)))))
(br 109
(k 7 11 0xb789b1890b31d2b28598e71d2ca8d22446185bd532ca18e4d8c3514668548d68186b793a58c8f28c2cc51857cabb1663a7e7086384b9760a95bd750b792e2de518a2976b18af8b79460971bc6198e4e858cc716f26417633a61cb762d414fcf5)
(br 91
(k 6 8 0x28a2ded08a2a8233c27e8985956f5149d9e628a0284a333d452bce514539c17b4dd7f0c594d2ca63a7e18e316e68274c72bc1423e84099ab29235bcf5)
(br 145
(k 6 9 0x1130cf186b1826e3e99e72844c13e9b976618578348952ec9b85bc4d95e4099e7a833ca3054ca3166b78bf31c0b19026794606f5bc6785989a63b8617e5bc5782cc9516f05ed9d2044d284c76b4e1)
(br 208
(br 73
(k 5 8 0x58d870ab95edf8b195707aae658d41099ae628aab9635359f0b298e9f82c6639c2176163284c73d55f)
(br 55
(k 7 11 0x6fc30c6783c59d654a11f40a16f54113f3165bd652451318b13e0b198eaf819c7d13ab798615e21458c9533cf51770b1abe14219d2848d5956f2c216615e678c362ce10dfaf60c3316b7a8215733cb7aca0b1942b2aeea281e6c5b0e2c2ab8bf2be4fd3b)
(k 7 11 0x6689f0a30b31465084597e708b08afade28a4f9961ea32c2769f96617b30e5dc8d13f27c514a68a2a76458992bcf31610af44c15ec395b2c217e899223842fd4539c02bc955dce119a8b8b187298e28a5d81427a92a2ca5dd452bc7d0bda8a2de57d6322ccf)))
(k 5 8 0x15e15e55cc30b9b1658418765573504a9a260af98ec59c20ab95edf85357367d45))))))
(br 166
(br 153
(k 7 10 0x619630bb986ab8c589b33e4f85a45a58b5dcab87986457732c1e63a88b0b1b16514a131daf0c5ac63164dd5967caf01cec3ac6d08b71372eeac97e06715e17562c9f3d46cc316b1b4270878827db354ccb1570c58de2fd6330d7f)
(br 97
(k 7 11 0xad8bc98b57c5fc6b5690639eaaf9761451e29d937057cf308b3d4a531c57cac976bd8d589d0499236c4126b99235e4af16515f1797f4a91f227609d94af49523e57b05dd9f2bc4ed7f6158755c152748da8e131c64436949045d9f2fee1b0a78830eb999167430e4a9d2a282a52f2be152b48b91a30bf61ca30cf11e5d8d18788de5782546f0a928411e509c23c4c762d63)
(k 7 11 0x17654c659ea1960b18de2fda906d0d4b16f6836965204a131ce119d0e56846a58d0ceae6c0872b22a2857cbb2f60a554cb9aae0c72bc668614e718a1e2c58bb9d25cac68b8142709323025148b09daca57cbb13b0a2b3e62cc713b13b5a4af5ec3342bc515bf2764c8c093b0294cf3954522d575e42be2bec59ea32e2954513b2ec62c9da7e3122ea31474afe0f92dd8b17518b625cd0c5ad26259d1ad02ddcd12a5c9ca3e59158d41)))
(br 198
(br 78
(k 6 11 0xc3282de89198b5d4226b0b0e282564af5bc2b261889a820c35bc6d977061adede8b08c2b3a2eeb9b0e708ac9ea63844c9d87c82857f615595045aa7e0e71965a83e4e08b4b7a2c2d5b2a2bec39861b630c638cb45d57)
(br 102
(k 6 9 0x384a516e05fa8a30e639c215933cf145c564ab9ab0acade11a32c50aae578418a91220bf2456f5d429418e3392217615455caf2344ec5954522d8730c176c393f0dc9753c52315b2dc1c2398f1294b5)
(k 7 11 0xc756ca98a99610585ab22d6555c54c2ae458e72e42bcf14ec1e2618565130c36f4c10c31962fd870c115f61cbb032c9f28c2764f87f2ec13b27cbb15430cbc8748f945cc10cf13b1370932e49f19e61916ab85156107cadeac8186498b094a9d830c93246b2861517565572bc1c23cd414fc8d)))
(br 102
(br 194
(k 6 9 0x14aa98528285635645dc14a508f131d5745c26e2fc2e6ce93eaca662ca2caad82cc6293a26e50ab2618b193f04dd8f595570cf54cb5)
(br 186
(k 6 11 0xc357c1a5d515315226640b8216e1b44cc816b419e6b4810af8b51862e45fac617e735772f4f1056cacade6189f96a10254d333cc16f2745954530c2deac9534cc56ca98196ce8f5205452d4f9)
(k 7 10 0xdb5a4b086d8a9b0258413a784af0b9b3ab1ab27c89982243eb3ab497902d59d5a4f935a408a98a98409ea1b633a529c2bc836d533bab495219e3847982bdc135a1967ca2e15b6b42fc9b89b8caa8a449f22f4c307c8bb8cb2058f0f948c514b72d565)))
(br 94
(br 157
(k 5 8 0x2c24081221548135ab0b422c25b8a98c08738c32e4204102738c3295ad58585)
(br 177
(k 7 11 0x2ee91833ca554c33c6d81cea0ac219ea993611e5f81b61b6cab3aa098aba861d5359436c5d5610a1a015d4286bab5278862cbf3e4c3032bfa1ab5e45e5fd6b41a56cd417341ca23579054c7d5e5ad0adb4a5bcc5b9ab28ab953614b9)
(k 7 10 0x55c22ebb94158408b31d6f2aea988b93f28256ca9aea09baf65bd492b616f7ac7c8c596f64d57157057aae8b8ab98618ea0b7a16e6a41f4d48921ca39c8106dade478c76742de4fc4fc9b1532cc7d0408c39363e89524454cb96b565)))
(br 78
(br 214
(k 7 9 0x15b15b1777645bc5055b322298bbb4ab482f69d8b196f5dd17282b08ad8d7ac62de31e5bd535a454c618ca8e15056161456c5bd5315f13318ea99ea2b654c2de638a62a6c5a8a1ce23c2463eb3a10236ce903e54130d8b58d75)
(br 194
(k 6 8 0x1570b18c756caba462de1f2ca8f50c73855308998e56cb0a8215719758d170c197f4fd41163063ae60bf67d774dc5dc798c717ec59534cd59)
(k 7 11 0x30c18b655634bc4cccaaa60c7ac6c5863ae6a083e5a10c34bca0ac20b0a2ebb9536045dc2dc8bade2dede8b992a17719555c70470ade58cc33e418e999caac856c7718b5a454c7a8745535143169f91718b4cd591532a5c10c705f25e2dc599967282a628ba2a485b89f9b60bf18ab18315235bcc33e575)))
(br 194
(k 6 9 0x1c2564594ac9531cc5bc8f0f52b2894491571335645956f0bf0f52d55320405514a17639a26ca95904795e70ac20bb0d218652a262a6504f50af13f2c65d8c3564f1)
(k 7 10 0xd0b2ab1862d63504bb82fd3354c22e29261a5e2c6a0ac203e9962fc2a6342bbac6ea9522c64bca9a92067996a99cabc8b18ab82fd8f4cd73032caf17e99aee1911b632d17186b7ab20f52544fd490bb16e7285d8b71ea3842d4394bb5145703e8a132c58d4905d9b61766192a3981b6b1a923060af30c5aade4a88b8b53948f0bb17e3142dc70814270b1e2deac95e8b9410679ea384b520565))))))))
(br 114
(br 99
(br 112
(br 80
(br 102
(k 4 5 0x8b1622662e69195626627e5790208b614a5)
(br 78
(k 5 7 0x2461163796215d13429d5708b5cc810a308b1020c8ae90a558b99c51b61575fc44d7357493)
(k 7 11 0x15f0a362c2f62556518b55d172662ca62c578955745145e5331652be2d499a7a0b31e43a81bc2b2b2973204ab2145aaba2686142c46514522d792822ee5e5331490b5614b29814f4173734bca661360ac2047109323cb55f46d0ceab22b2c08acaca0a207948cacb7a0594ab1243cbda09240b42ae82ae3796f0a309e67a2622e2d5810a30d22b255855cef2be498f209e04f0e46705255f7f457d3d1c4a55f47d)))
(br 89
(k 6 10 0xa30a493a248658930bb9a9274af1d461c9996f5f415eb791617324c264cb1e41321a54919624cab15f2ca2ba578a995f24cb5)
(br 71
(k 6 8 0x9d15f16f2c657b021622d42be5a93629d490af8b62de3784d8af9265aaca0af24c5187691703e9da535792e424c274a329c22e16cb911729424cb526d57)
(br 188
(k 6 10 0x17d1bc5788e1c43e94a0528e624ced19a1262d4528d614a3e94e0ab99e0f2af8a49370f23894a0935f45f4af8fe126778af2d49b1650abb7e22cbea9a044c9355d7d1f4b9)
(k 7 10 0xc22c4148b2842ae62c94e14a266558b526c0b526d49049972ab85caca0b526c1dc57c932e4294cb5f41132ee4e837824c6f5f4a532c33c33cab0a52d49b0529020b5184390498afafa528b214a4c94ece8fa0b92142ae57c6f27e282779260af13f24ca716526c6b0850a527e14e37855d7d3bc931f58b)))))
(br 162
(br 87
(k 7 11 0x2b429ca520412a2b46b1666085396222616f564b194a15d5cc5756f11314ab1b5226aa4942102159284ab0518a7196408c11632b25094a148142ac9462cc16f44ca12ac11650962133564ab837ac6528d230223c28ca11625c84e8509560a360424c8f2dc1f4184ad35a1595dd3d0bcaae58d4d29499)
(k 7 13 0x36cad2ba5f56f06daca574cf0b9a5e0ab5742acad5bc730568575352856f05583892a204a133c7d0cb04588133c204b103499e1331fc59439204ab284cd1570b9ac69785e57329255ccf0be95a55c3b81591848bb3a5f4ad19a50812e50b3a11725d7925e0a12b46f32d6f2942cc498b794213225e49866942b98ee8bd8b9adee0aca0b13bc7056f55cb91570bb96e2a6559de0a75dcb195733c9b))
(br 102
(br 172
(k 6 11 0x6745995a30a13f302266d984288b65cab14ace94210215d614a17e4284156294a1005dd07d0b31e41665b97215d0d26788b93303c8bb5ccb2aba558a5285c1)
(k 7 10 0x48ca12f46782bd5745c54c2ca508be4bc579160a515ea6a66157294a7040b3a08126c56af215d0d267848ca32f4529420b15e4294a10b90b114a50802ee815f61c76936c581f4ad5e44cc2e662cbd57436c52af2508e2b18b18ed0a32f6538294af4cc2841dedc996142c097354c284136bc9daad8899230ed14e1f4a355d77))
(br 172
(k 7 11 0xab055ca16747f2babf81962849995ace97d0594a12ad5d5bc0d4aca5cca145c0fa5cca1574cf04f4a145c166499da15f45c99857d1736c5dc24c8f0dab1214a49b1676aae17d3163e8a69421da59ae62fa27e35ec483eb8276aca5c82c62d91e26e146d49412841136a46048b2825099e04cd136a4a08899411164a8b793f28ca12ac15a0a32044c8fa23c2ac5bc73285170b31560ab1ac2794299941294af)
(br 137
(br 82
(k 6 8 0xa6832d6f54c5e55b67456c58d4d5cc16aca9331bd2fa535795242a6ce93d0bf9a50e28bafa34218b5fd3302857f6757953557)
(br 92
(k 5 7 0x11eab85088f2645384f4a109d24cb98ee81bd3d15ac4aae5885e55b13f15e36656c8f55cbd)
(k 7 10 0x2c414255829c932c4156508292bc17a2d4d09892849b0ad09926c264af105810479362cc12f22cbd09aafa4e9422f20a693a0bd55d7d285176041325689a89ab3a5e845d5305097a2c5575f4201274a1575951a42b6568204caaba045a6ab7aa616f32aaeab650856c2e6408a4b2aae9426780a2be9261a455c9a85e45b16a388be84bc8b0e424b7a408654490a317c9909904ca464d58137a1262b46b0cf28ca12f47d)))
(k 7 11 0x1657742be5dd57282d28b284cd576948f09f8ef13d2145e8af9812ae4782dc930b71cc7d69417524c5eb9a2aec28ab91e03a2dc7d6258b1572ca30a5e857d650ed0afb12beaae47808124cde9da2f565052aaebe8fabc84f4be8b2b5e5e41f44bcd797a00bba29a2744cd3d0811b60fa5197ad285e823cbd2a6be94d624a1))))))
(br 103
(br 87
(br 85
(k 5 8 0x2ee22d5d2853715d0548a51f4cb0b99415641451346f28222d5d2856f)
(k 7 12 0x32e518b506f0bb5cc5659351428a5dd652c228a5dd5d5ec142acaae08b136b18738284c797d58c6f01f57d173575572de9a8468cd29a52a8a03a57b574c10be8b999a535170bdb522de45aba50ab27882f2a29611452eeaea6e15d56417920d730bc87662d43146a2aae09b39c22d730b9942789611af24600ddf0a3136c5ac632658cab89b855d9d2fab9ab22aebc8aca820a932c2f651428c8d1bc0b9906a289226a518fa28a458b52855d5bc81))
(br 93
(k 6 10 0xe70b1a2e575570a196345c4d458d7d29abc853563504a50246b78ae5082ca5086743e8a5285595bd170438a552426a3eaba5aa2609b0ceab250858ca113645aba16f1469b8ab45ccd)
(k 7 13 0x2d42f25648133429abc8c1050afa294b551432c21422e2d4ad06d1771f57d0b5574a10ab32ce115d17745ccd032d7d54c31e32cad5645942a42044797a3e8598a91bd5d1652fa5745145599610223cbd2d513026cb7b1e2f2658bc9416bc6f08b94163c5e8cb1b7117116cfbae1c25e4385416bc830e12f25752358c2fa605172ba26ebc82b465a2e52816a5093715c14545cad16a4084f4a11172b46648b962479c222e29ccd55ca3)))
(br 109
(k 7 13 0x2de60a8a1452847699a09b3048983f99aab82e4384ac9363f81233b57733e5c91e07689961c09d284b91bd7f017a76b1e5c91eb187082b45ea2e26417a479da5c85dcb322e66ade5182842fade16f1fc13221d5704dd452ae1cca10a12656f23d1315f0b329a4f47f057c93132c796f0c7906264538c58793b55723cb9053abe0af9428b8a71fccd2ec574538e105185093a5399a07f30e53828c6f165584ed15916558d412e53f)
(br 101
(br 89
(k 6 9 0x2be02e53b3b52f01bce114a9d95ebd821c6f0379c22f41592e4ed21c7f12f0bd1fcbb0e114a57ade0a990eb78564a98a9aeeb78fe0a55dc4e8b92bd33)
(br 80
(br 153
(k 6 8 0x2261535dc54d631fd7f0b9ab21c23345f4a6972b19de156156be85dd5d1af30e30e39ac6a295e2e655c5dd532c615d70463d9d0e18a5675915656f)
(k 7 12 0xb928a5e42de3f945574515410b90a51722784d90e5a8778b1abe226b7aae01724ca461bc7f5fc778a282e47f10e708be97ab180fa3f97a15906f574872ac66858cbd2e41323f82b43a8de439c2b79460cd0a52e57d0811722ba44c6697a78826c5b9de2c697a8a0fe1132f42c6408b92949716eb79760a5156be8bd80faae35e146c3863d8707c0dec38e6b1a8a2ba2740de708204a0aba559462b2226ae85e5451c4528aea82438cd5bcaf))
(br 188
(br 62
(k 7 11 0x1130e70b761c1a35f4b957c1b4a28b55bd630ef0c39235dc14a37afeb182e44d02e4871bc778ea13521c44c1b5cd5dc7f5bca30cd0b919a10e2dd6f17c0b758d45081334264b93bc514264b91fcbb0898a98febf81875f55358cef1631af30ebbade998ae9330aea8ab789d81325d8e60a92ec83514b7161294af)
(br 35
(k 6 9 0x44c57d630918fe3bcb186684b86f15c3347f5bca30669e20a55bd452ec14a8985f4ad38466a662820a5514304ab4cc204b508d05294d514ad264af)
(k 7 12 0x2a4538a32660da28c6f0970deb78334bb57c3846695f2de1632ae40b2226825d570ed2763846695f066b3eb78fe172378a285e97238416325ced3344d734514708cd076ac60b51fcf9aae0de998529451c211a668eed78538b78a74cd730ed0a53343501bca5204708668e120c102ab8a2866aa69993626b3a0ae97d44c668e15bd85)))
(br 215
(k 7 10 0x514708ce82aca2adebe9952d49983bc2e47f2ec0b5266a2b3a26666855ca55f4af5cc14158d7515719d11aacade0ba843aca3f946a980feab8bb94676855d3b057aae8996a2a699afabf85e8b903f972ab82e46f0b794108767cb91fca312f04c9723f9760be94a8b9412bd61)
(k 7 10 0x28a44c152ae88996ab187784bdcd2ca1e230ea9afeb183b4cd09d0991fd130ae95670ade518b08b094a12620452a2615d204cd0a5514bb17f1453bc5fc22eacae6b7a660106a29764096e15d4ec99821d452b2b79561595bc5654502d84e9468b88913d26561294af)))))
(k 6 10 0xab93b50c2c645942409621da16555ca19772764097a09b45c1424091629c13b2048b14e5889197a5785148b09993629c2764d8998a7675791640795156326629c6b05cab22762bd451f45945bc8b14e2b5432dccd)))))
(br 120
(br 103
(br 177
(br 87
(k 5 9 0xcd18a2d44bc5058f22c48cbd0bd2f26bc91bbe1361464a89197ac58a08be9595cc91ade15748cc7)
(br 81
(k 6 9 0xbe8c79ea32c5f5571416bc6f0b50b51bc31e5e91617a55d170cd1793d5d71416bc8303197a5246597e29219a2f40bd30c66b725ab2a0b52ea5e97d5e43346196f57523)
(k 7 12 0xf516222e2462ba408aeab26e4590a495d17445c815dc5e4919625082f5690a4ad222ef389e28217a1e460a2e17a61817aba9220ae0dc6d22d9f11755c9b050d7d20c17a2e85a8ceca8182beaae51579067504a52ec2be3b8af97d55c1ec186af92323cbb07a94a15d48c29a4bc5f4acadeb98aeabe298af81747914ab9986509160a08a62fa61abe15730d2326cc7)))
(br 171
(k 7 10 0x14530c17d2c54528c62c335770cd2baac8af829ccd5643142b6ae99a7a8cecc85f5450f528abc8519450c4a6a56428cc71767a8cb8bb3355d304060aba9a861a9a7a86695d0a33c2be845dab11a5753515d5354507397345c0f3284cc99a0e95ec234c53055d564af)
(k 7 13 0x5641752ee558bb9754dcf554c514acab628a2b6acae622e2b2458574f529232a2ba3c861b8665d735d42bab998205f0ac91661abe5d8af5ec196ac865a8a2b2988618a9af2504182ac860a6aae9ea0182acaba5185655d2cc2b2459867a845855b160ac94245986b98bea92638574f515f4c4182aea8a2ba19930ca1196ac9762c212326a7a89aa8aae819ab9a2e5042e6cb8bb575592bd6f)))
(br 102
(br 118
(k 6 8 0x9f97a5f813e4d8a717e5e98613629c16642ae6177664b193f55cc71790bd58c65c27d5705f97ab19462c6574a69594cc09f65c6709b58c27c7931c08d1fcb305190e234811572f45649f2eccb)
(k 7 11 0x62b4250850b3211215a3c9ad12d7d0cb15e2b6cb87948c55c55d8517f18b6147918b091142ce851b32246c2b2e15718c3689b94504594260848845942ceaba614bb5646b42bcb1a4626616a5dcbeb3222e2d4bbb0a409621765d46742ec7d01f4716b44b5f42bc638adac691854d792ea0c754c0a32ed6355d7d204bd0a98b9ab29985185d10218c2bc7955c4cc18abe82eac5abaac8ba1594cc812ec9f))
(br 101
(k 7 9 0x2e64f9ea44c61c7307a95955cbb8fe0a9b0e17d14c49abeb18af8b189b0b1a665c9de17244c9f55c9703153516324cf50126cf9de2fd6326c163614931574d4b92ec18a2f5630c51632f418ebca8a0c757c31c5eac69893618e2622cc3145966427659a6a2760bf25c21ca358cbd2e41e439858c1bb2e1e4970bf15727ca330ced)
(k 7 13 0x2762625389d96613e2cc2448997e15727c734cc2ba13eacae654c63c98ac62629f91609b4fc2c29f96613b4fcab25c6149a8c2ac6157564bb85349358c12677abe1369f8564a111621c2ae2e9364f9ea2be534205594c4102b193f17314122e2d4b327c15a5997e9d9760c1ad29f830e9daba5657b0ae96a18f18c1f0b51cc2d48f58c2c64d89315929c204b503d040a76564f3575572bce7))))
(br 112
(k 7 10 0xac9024594210253415a274f92ba205592bc5f43b85357d2b25085dd592bcc3040a9a564564564af6040bfaba40a9a1020af65d5d565730af14e2ba6285759d0c3afabc942ab98e055d7d53461d535fc2a6534811632957902eeb1afaa6873caf15d58d595cccb)
(k 7 12 0x5da8657426c61aae2ae2aed08b1afa173065b0e5dac65ba9a12e31c32c51b1e13e30e5bc605632f57d54c2e61852842fc272745ccc70cb99b0af62d6f0c75cd3730c65cbd8dc84dcaf68d730c5ad25cd5727c302b782349d30a0f95148163c5bccb2dd591571732ee196b18aeaaea685f8204ab02ea40936ce9812f425d5731c16361d7f0beac62cd9132d530b9aea16f3d41ea4e89f5cc3043059155d5d564ed))))))
(br 136
(br 108
(br 112
(br 174
(br 169
(k 7 11 0xbbb26c48274368bb89b6f47d31ae08c585c93b2c63aa6f5fd0837947d5e42fc13a63ade3ac1d16fce50c98c98b66393a34d770bf9661664eab232661d8b1872beb1b3a30e0b5125ed1c936237a2b2e49b165c34dc120425423c8d2e585)
(br 183
(k 6 11 0x3166ec614712f230a1864e862d3d15f2862759d74404ea7aceb3661c6755f6ecbc94e0bb93ace8acace5e4cb06f49d6246ec4eb823cabc85dc8d614b9)
(br 197
(k 7 9 0x2dc2dca71332fc26454859cb30afa7e2d84793f2fc9531c30c15ebb9a62be34c2546f31c2eee68638d22be7359d12a4d84a84cd772fee689fae65393a24627eb986c53d1797341f5c91a40678fa27e2cb42e689f84fda182ce4b0a4a84a865c956146157905dc8d615c161cb9)
(k 7 11 0x59c8b05396e3064ccbf13f2c65c9d62ee50c6957928c312b186bd636b48999618d3ac9f8c18bcb5aa68bf85caceac8a1abee182cec4a7a1871f45dd3d70430eb295f29ace861dbf5e5d11872d2286bdbda16e14622cbf09f35a09b2cd9716323c58d3f31c6f4ca9fd07d5e423c5985992a1796fc918fae684a88d6142ce745891636c53d2e5a7))))
(br 166
(k 7 11 0x2c6c289bb3a09534a6ccbdb0236647b160c0b66674a905c99d23585023d5722c4dcaf2c64ab622ca35a19d2cce56042caf68d29b120411ac6b6ac281f58112a0c767c9bb5a18b7b419ac5b6a11a5cb0a618614bbba6165614c50afb022a6694afaeece85a4d69852442cac298ac594ec38bb8ce8a992a1af58dd507fac6d6b021d508167465db562d694cc19a09a1f49d0c396722c5904e96636b5a33a2646749d3940a5335b5022c8d634b961579)
(br 158
(k 7 11 0x3e9952046f458d9d32a754950a51172558504594a1660c3aa658cb36b46d0a56141775bc9bab616a0b559ddd1673d2c4aa6548b18598b1866c985f0c5ade0c3366a9ac64582c82d4712fc30ea9966b392ac0830a5c91a0af45c2bcb19861a90f436b5a0dac292a1b130a06a1f5c120454c5c9ad30a4a86d2d565)
(k 7 11 0x2d42d4e50ad96ad680b322c57a2e18a5a85a8dae085a862c8b2c6a985aab6d699a2f20b5205532b213f2d4458595bd55c0a529cc70b558c366102eeaf20ca16a40aca45aa618608d2bcb1a2eac99ac28bc9ad091054c655e4a5614548d68a90ff2de2deab95915730e11e69aa6c291a18a0cad68a92758d))))
(br 115
(br 169
(k 6 10 0x304352af97f34c2fe6995f6042f2d48a1b6e286c99332967f859d5744c5fc50c450ff0d35fc93099ace1fec9b2eac82e4d3054ace12f6248b30c19d1d59713d2be4792f2cd63)
(k 7 11 0x5742ba608a6aeabb8a6b0213d56d1302ddc909d11a60abaac8322a695227a205ad0135917945e5cd0b72ce9eabab1857459d132dc6185649f96e0b760d5f0c11b630d4329c62459d7b2be5f850c9f059c8d16eae9020b1b5e4794315d0fe2bd672a4b905d58357ca18a1af60fa2f62e5434fc5e45da964d9fe0bdb3a5e4186bdaca57cff09d1ba4f5630811ca057a665b86e94d3158556537))
(br 114
(k 7 11 0x16e63b164dc1a632cb75bc2f64d8ba95d2a408f33d6f34d1305f9b617e33a5396e23c24c574db54ceb0c2aa69d815d1f4b73ac0d61f4b7286518574bd9521d62ed5f16e5f8ae867b2e08f564b7062ceb54d5f1792de16eb2a865385e55b17b11eac8a985bb3a1335dca997a375752ca0b74cc2be52af2a682ec2edbd1f42b613ace8faca857d9d34a5342dc9d5655d26cff)
(br 117
(br 169
(k 6 9 0x99b0a574266d485e4c164c55c979162ba31ed597515d58ca96244ecc59811790b9574c10c08daba814a47966b1abe030c8f6adb11792ba60a860b52645e89305ea82574db0bf30cd3)
(br 183
(k 7 12 0x2ba2b25e852d772825499715d2f2bd8304a718b60cb1abe12a2f44fca750c13f2dd7b17957c2ca5759d17b59c5757932c1796755f057d8b32aaea865390218611ac48c1abe18608d34caf96e5391e0fa15eb394305b85b8b216e47b1631265d670afabaa1862cbd1b6dd8b61432cec6b1e0af9855758b15f4f5631ad0c297ac695d5e4b9)
(br 92
(br 197
(k 6 10 0x30cd323c5789f9730af52c17a34aaeab2e48a60bda9a5486185793eae826d5d7242a45785ed4d23469b6634808f27c8d574c10a19860b326c30ca905b17b534b191aae92a17957d2f)
(k 7 11 0x11ac28b60b758daf23c1d45288d0b72be478b18df96e57c7d5e40b1ab6ae95228230cb759c5dc5658d2ca17957d5d50c2ba2296302dd3d58c8f06154d504998534b1afe1632a495575670ae88a0b9b22aeac6a181b6aeabe060afe5946f2dc27a2f46f26c2ba9f830d4d2ba29a9eac65486d9a6598535ad0baa9ac282f629ab65e8e68bbaca5fd5d5e5a7))
(k 7 10 0x56543574608ad94330c0faae857d5d22c15f74422559574bd2dc57c4f4a935e2962dcafaf215f2dc574a959ccb0c108b152c4861af657cbf0bbaba17e5b8bba861822f25d4609e6182c18574c150d5f29c13f60d5d0bbb12998ae93315d2be2cb1615f31e2baa6b3a29657d8b1f460c3885ba9a478bb8af96e2ba60a862ba2be4584698214a2f5755e49b))))
(br 121
(br 157
(k 4 5 0x15d3161fc2ce2bad39729f85785797254d57)
(br 172
(k 7 10 0x15704a98ab78ab84eade2de61b2a1362044a82bcb716f34cbd29a0628dae08ad8adb9a18ace97aba86983049f15e62b0a998254c29ba39a316ce82759d63467c9fb0a5ea822ae186b787f82dcb9304ba89a44c1a657d6f23c31c5bdbd18b2de578599822beba84085c97a69b2e2be2cac18b384db06d396f4fd5d)
(k 7 12 0xc70aeade57a6618e2bcc30a5aea2bcb50b2a9655cd283f8af16e2ea2a6ae952cb89b82bd572ba5c8ae98e17915d2a56f54d891890952ba31d6516f5dd7b44c2ee56c4fc408c75345dcad95302bd774cc9fa9a54b2e2ee56c5745757718b54ca915327e4db1215b5945e430d675357b15d14b27eb2a8619e17922ccb09e96e9f861d6717229cc757cff)))
(k 6 12 0xc72dc2bac48aeaf6518574b730c17a0c326c2babd8a695d17af996e299bf6747d06388b2dc26c22cb730c26c2f43e8d79892f62c96e51b1605fa9a6195f0264c732c31cc32dd67065c9730d43))))))
(br 105
(br 169
(br 95
(k 7 12 0x7098705a4a9385330c9ab2ad81d6b3a66186b78384871d630d5970c63167167382624e10b91221e6668102569222d42644d08518ce15dc61cb4839470a66b385a53318d316b40c361d312b239430ceb04996a0568d6459867091e1313cc59c2b5791667080ad385790708eb5e5df1fc1327089d67419a7986d9d660bc61334c44c4ef1333ac4d40c35346916756ca93849104cca917a988ef31581)
(br 175
(br 177
(k 6 9 0xbc84b8504db10e4785f5a308f62c930ddb3a2f2d38fed585c8b11c217c22ea685aacad48d38bd3359719d2ba2fabc91703acc7afa4c9b61223ac32cb521d6f)
(br 152
(k 6 10 0x60adebe8b28bbade8b816272aae5940cb8832d5ab0b56654b0e11d6b7afabc852472a9a3320e12d5cd5f587)
(br 187
(k 7 12 0x63b1abc8b485a95d6356f0d4b1ac38605bf55c0e765d7905e49b1667fc7f08f18d5e5cf6ac29d5708f08f21d6f3ac574c497d18d312132bea2e27a2fa5e54b30e55ce70a691e29cdb0ab9722b61663f96a439c217a1c28b8384870f323cb50db29ccd)
(k 7 9 0xab94ed58f50a73846ac798c38575696acf50ab95d1a424d873848f1ab0798ea7a8538c391e70bb230e26461cbd024d4b0f36ad793ac55cc39c2cb85e8ce9b3316c38172c697a19a219d61ab0eebe815ac6821cb5675355e42d58738581))))
(br 183
(br 192
(k 7 10 0x1793d42e4e118d1c29a98903853321dc70cc9ea33430ebc9c217d3bc728b11b698aee08f26445c6d9de6246159758c17a21d332f27584385f18723c334629e638463c488c53bc1ba2b56726212262b7218e1de5493517a5a86e8458c61351dc21cab17c7781c24595a0c57046d99a2f48f614c3)
(br 177
(k 6 8 0x8f0bcb5a09936c6191e77833a589de17d3bc4d1796b42fa6187087a8e130d230c31723148723d890bca462ca33a304bd1c2438638ef30d97)
(br 187
(k 7 10 0xbe87085a986238635791796754b05e47797ac697d4c435633830ca76e430cb51cc2864385f579131674a70be94e286438de2f214e16a4e8c76747f1430c511c5f5312961854f4ce82d4eb5f4510e50b93847323def0870bd3d42b4e10634b55e54b03f9c28b86bcbcb9e6245e543665ad062861a6252ca707793210e7083bca311e5e817a4796a614c31443145f53171d97)
(k 6 9 0xbea867046143ad7d0eb13430c1936f58921c6370c17d6e42f4b51490d59d6c2b860bd2d419a70b0af798647829ceb0c71c210e758be9de61b2e10e3123785d5c11e43ac6191e18a3ac6e4c365d59))))
(br 191
(br 119
(k 6 9 0x30e3a8c3afa1875944c5790beb0e30ec68ab8be9cf58d7924de705655d64c4c5876fcad87a83adcd16316579058c336a45dcbc96564cbea6216321c5f4c331597)
(br 63
(k 7 10 0xb19310a716526c15699855b2e669ca0a72d4266d995615613632e0cd6324c2b2ae9411b32626053321cbd05c93218a539b67a8334ab0e519a5685389d07d214b904c49b3942e44c4a72041364998e5a821d1708729c17243a66599c227a0b929cdb0ad27a2b2266c0b7e498538598e61972f48121ceb)
(k 6 10 0x61d972b626230cc11ca37e10e30c59cab4cc16762cbba6656d350ab9ce10e2ce618ab4ccadb120c70eaea8438c76fc2c6db9870c331da965cf513318b1336a414ec0b7e2f875031cc14ccadb120c14c45997965ceb)))
(br 199
(k 7 13 0x6183395715b15606b5dca761cf50b90b95e44382ae51972619d61e75a45e430cc155c1855e44f56730d871873844ccad8913ac182f39cf0ba94edb8b49751d69986d83d4c130d5762c18a308d58c3aae30eadb9a18d3d47087088e0c3764608c3902316dcb3217955cc3b670586ac308d59757346dc6355730ed99ea2ae0c32d587384515dc16619a2cd850cd204304558f32f472a66ac8a08ceb2e0b397a3acc305c90e1dd6cd6739d3358c8f)
(k 7 12 0x5a464d590d493616a26c5197230d630db073b2eb18cb8438f3246dfb2618619726c3aca752c23c3f84d88f0fecbac60eb0ea53b26e780b964cf3186cb98ebb88b8690fe2ee5f45f4c9bce5387a8798b19cec9875afad582b2ae8c37bc58c619cecbaae0e7126cb8cb9863863cc17c911a90c55f4c34c45dc0794c5124c3604c59776fc274634b90a913a5e85e9822b630adf85dddf37e1989e98d17cb56a41565a839c7329d933d587))))))
(br 183
(br 85
(k 7 11 0x28213530d5b2caca815e32a6459b5055d040a8624666d5d5958b1653022ba4d463d6562ce117d0e5117525654c452c63d351495942b69a96539430c15d33d9b31eb281722d55b625233851316532e6242341cacbaca1cac4a261ca23459d412bc0b933d5d15d05caba34b122d245c2f6e099d57565091aba45c8d18d5058b02e4e122c638629de044cdd065d30ce33d5d0dc9de3ccbd30d59)
(br 71
(br 121
(k 6 9 0x574e49870bbaba1fc2eeaeb0e11620454b3a5a8bb8c315e2b6675592f4296c685eab262830d590bd10214b2d4a95dccd)
(br 109
(k 6 11 0x2fc234b297218d09d5e4ae8ae8d2bb8aeaca012577635790b95748d2642cace87f0cd1a4724ceaba1132342ae9894b5dd7918b226c394e0c39ea5ca8213a334304669d60be182be9de15a15a6689d384c3)
(br 97
(k 7 10 0x1326741325ab0e132608182c4a4609916ecc8c6acac791605689d1445baee6386685698e7585f4aca4615b664b2b1e31ce11c315d2b62baaca462ae18275828c5958cacb1e16a0af2f456dbf1242e45e8c117c3057d5dcef)
(k 7 11 0x302384728b18eb1c23941ea22b963183589e9d639462c9e9c2cd8635771ca384244e58eb0eb3946302faee32a17ed19d6cdabe0f5282af8ae9415dc2ba505770c6e581ea53870846bb8b29891ca14e70a26cd99e0b55740812d56550cac84599e16e234bd16317a7782d4bf0b52b4e505b8870ad10e34b121692ae408c385b8fe56c450991a5771790bf5748d38523))))
(br 99
(k 7 14 0x9d0548ba1864e94e2fc2b2df93d2b428c458bf0dd8304cf3d4850cf0e24888b0db1864e94e06f28c2748b17e1ba274a71658b09193a2f45f87a95a0349d60c31e4f52b46b0b917a1ea4e8b2bc862c67b360f517ec59593cc09d624e12c65652359c264268850bb9ea394ad05b8c09b6bb8b11864e848cb115732e44d771865ea621ea3ccc5)
(br 92
(br 112
(k 5 7 0x13abe8bcaba31a5f4aeb92098902ef84f5317d47f12315d62c614aea7ac385749a95959d5b)
(k 7 13 0x668bd12357436d8d1630678a6c58c695d1415fc6354b5e4590afb1a2822bd5d15d08b77c60acaa1830d8d31422c186c695d5e4182b2a8608d634c50c50c51850ea22dc324436c619460314775dcc32d5630c698aac81869e97d3041fcc397a989de0fa50c2ba198198bf2055f14103f96e28c9903f99a539b634e2cac797730ceb13316a0af62c2eebc82ca4598261d8b164595430538bb8cac698a7a8e495b0a7304eb07d0c159c304c5564f3))
(br 78
(k 7 14 0x1323bc7985b9c21b60872243d4992f47087a8e1624570e10aeb625a4db1a42f5410ad1de3ccb10bf17a36c304629de6183bd3122616e2826d9ea3841ca9882dd770d2234a09ea386071311c2262588ae91a505ed134177334f306da264c42b4cd39416e5044697a7a8246bb9967090216330c7285dcb70bd30cf50a73842ba408bd3ccb5)
(k 7 10 0x5897a9885685faee2ee5e815aa097a6d9d613f1967585dccb18a669e605399e36d1319d0635dc14e569b67586785da465785e85497e1165699a728282678b72d42dc6148d2825e8b28bb965674c53d415c3488d0bb9526580faae8d208d1fcb529c1321a426828c348c6cb85f53144d7711a04599745d9d0db61d652b4e1))))))
(br 190
(br 85
(k 5 6 0x18f5654315930e5fd4b0aeb160cf52d1314b4c40af63d3356567)
(br 71
(br 175
(k 6 10 0x1871e65c8cd0539b63cceb0708f361c5708105d93229cdb19e348758ab98715c2ba708d2c481ca5a8708e52b429cd399abc872b0e2c6aeaca0b50b5304b90b51827582b45ab661722d493384e7)
(k 7 10 0x315670c315d0fe29cf35dc336ab97e2ae099aee798690c501e95a729ce57b5e1af58cb385e5770d99c2d7aae6782d4ae850def30d63039c5d8932e461ac6c3833c2b8618e2bbaae77819ad9a923661caff8d9b6eac9430738f3565670618d99ce998266d9aeea686645e986a1ac61b630c36c3bcc31ce19a34b92266654bc8b28c31ce1e8c68d2d98738bbaf260829cdb0e139d8755d8f))
(br 78
(k 7 11 0xd21b689858826d772a4cd0b104997a2ba5a89b30c13661ab22b230e2f22ecd5aeeb1858abe989de1862ce162afa62186ac9e60cb8febf8cbabe09357d8904d8810debf85989b1020811c4c7a4657821d231b6136c4abe348579867085485744d16a608c30e55640e537e65c7f5fc15a7295e89861c59c0c8febf84084c9665781fc4b07f24d5f384e7)
(k 7 10 0x14619e2b4628af8b38c555db3022cad385872a420455cafb660e72047f03b9320a95fcaf926c38c52d436c266d99873cccd0c519a09339cad3040c33bc2b4eb30415f4c41d6a5957604bd2a40bd4c4ef1e60571342ee2b8c34f4e12d433c564af04c9b6758e1394c7))))
(br 197
(br 85
(k 6 10 0x384a91caa68a08a086cc49b7e65d8753567067ace44c48ce157419eae94318752d650ef31e5fc2826797b09eb1e99ace4fd59)
(br 78
(br 90
(k 5 7 0x18648c892f4f5169061cb97d4b4aba70847881141574f3)
(br 77
(k 7 11 0x13f15c588c30619ea29a186ae9c226a575c91a452c29a2ed7755c22eab94b0af4cd590a709331d5f6cc57c2f4a695d5a4072a66bbab222eb188b94157da917764c2c65754d06d91a30d5915d57ccd6741b630cef15f3ccc1)
(k 7 12 0x18e18e2f93f0f32fc4d4598bd0691627295e1862b2df8a6b522eec99de26613555db30c72821c2aeb3a177574c102448f2ae12663abe15d57d3f17e29a29a988ae9ea77ba633a1de5883855d2343d5417b44d0cd1de19a798469ea3842b2ba95d0ef6cc3d0ef0a9234589410469ea384270ad16619a5f87ac38538384a757c9f8a61620af2cce11a481)))
(br 99
(br 96
(k 4 5 0x126af8af9ea19e30cef15917a4f4f3)
(br 195
(k 5 7 0x1b61de0b12bce54c4b1879877aee0a736c5b8a0926af9ea27e1652d53d29a374e1)
(k 7 12 0xe526c3d46191e3742f53d1890dd50461aba1596341163bc7ab1a5684d8ad3742a4708564ad3946ea9a06b19e4d87a91e1ea39462a9a1326e8a6d98bb93f06a4f574c122d4b2e0479311ea49a7edfabe0e61523a87084796a0ad594e5204126af85688f1bc3986e95d1d423c708cb97a409221ba1ca568f21e8b38cf0915fc9f8cb8cf0dd27e53abe29b3a0429727a8e518a0852e55d0678c33d42c44c9ca56859cad37469)))
(br 96
(k 5 7 0x679162a42ca234b7186758549e61650c323cad08d574ef)
(br 195
(k 6 7 0x2bc1225381bc912dd5f1630539b6116619ea778594a6a622ae2822ca4695e12629d5f3d4f305791a18553428d5d2a45945347355d74c2aeae902428bb9652d4e1)
(k 7 10 0x23c679891862c41b6538cf14d2ba7a80fabcaba15d5e4f51e40ae29c67a9a1eaae9521333cccd0ad10a102574cd7246905a816245aae6199e1ea2be758af96a0ef22c79aae498ab8ac95e99863c8f19e11e1ea29a7099eab819eac97a5793f14c2b4708a68a69c242859d4d2a43cccd1a5b3))))))
(br 99
(br 204
(k 6 12 0x10a2c65a858d652ee2680b7186bb9ea5aa7a0594a090267857cb52dc558c33d44c4ac9ca568798b184c85a95f2dd7715c1027aa822c43bcc32742741225689d0ae9c24cace314dd)
(k 7 11 0xbfa9a0cf302a5aca2feac86794d2b2b3815aac9862c44d5890de86227a408e55955717b0a09ea3842b46e8e6d98504f50a7282678375653849b01d4a736c5b86e92675abe2e65dc52d6517727eae822ecbafe0aeb422ba6cc61b2e5e57733d630dfafe16350432eb1aba67ace2ee2c40f27aa821ca5346e8b1abab28c09912cec684c43857761cb1af230252c24c16a49b5209375cb758d9757da7))
(br 204
(br 85
(k 6 8 0x14111318618f44d351135055b1731736555d18114b27e89aca1674fc518ae94b634998579330678ef164c35ed59)
(k 7 13 0xb5102bcaca081595bd2b41572b6bc8c2acabb830ad995b164614ad8c1115590bbab655c57c9b16a2beba8304455649d02aeea8b72cebbaf22ce6156506088aac95ac6859d772b20812d56504e8b22a4c14f45642ce2ea8216659d770b315f58c59d772d44e816e478b32cebb875ac613a1d646ab26081749d1592ee3e8bbaf217756dcd0bb91ac29c2ae8102b299e14e5b82055f1b6758458b53cccd))
(br 174
(k 6 8 0xcd2fe3ac2ce7a84cc7f30ea68bc8bcaca5fd5b5dc1865587a9cd0468bb99ab3b0a60ab2099bca59d7f17f2cabc819a6bd7f2cc5dd7973563)
(k 7 11 0x7a93518505dcb53d4c2aca1d66b4c2b7a5685658515917956c564314bcab6e68adb5aba97a177564266bbaea2f2204c2aca66832abc9410b3aea5e57756c2825e577302af8c2aca045304568cd0f51413cc6142f89d3bcbd5658d16730e18aad83848d12233431179322282ba8bcb5a19ac29021335dcaf9674d4282b38c8ac618d3155b2a54d))))))))
(br 114
(br 99
(br 112
(br 78
(k 7 11 0x14207419d15c316e699d1ed5d1345f4388a11946742541695dcff4cc284a75341b6146a98ae0e2166e18f6be82dc570c59ad70c388f62f20bcbee2b8b1b86ceaa6ae8f20209660e8478ca4c85189982844d08b2555d2ac2661f97701bc930ff2ac4d1332555d2cc69)
(k 7 12 0xbbb0a0f21664c92a1571575cc7b2a614e0a754cab0992cd653b41321a89518b3125dc5cd5317413f26c791355d0558ca2f2998b18b18b1ade62d650ab54c30ad89792040571e4951cd215995744cc2ca2bc810cabc8264950a3042a9845d851331164a8d21fe5e4998254b32d44ccab15d7d1b4a102f240b061575e47b19d30261553534a50579020bc89a458a72ac5e440865454d7929d85294cd))
(br 91
(k 7 10 0x5995a60457c2c6a0a9a5285358105057557c5dcb395f534a53ac0bd5d43b5655245dc0f256aca31658a9a9885dc11659962a48b29770ad20458a9a09f8f620458a9acb819ea6916af99a266204c48528c1132059b2e2b9755743fcb7a66bb82bcad19a09937466aba19a76aca0a12f4568ed0ad3fc284af50559)
(br 77
(k 7 12 0x24c1461a4ad33c2cabd9352ac1fe3d8bc86eaeaaf8afa6a5281062f8cd0a736c4c4ab2b45dc54d5f1850d623d592625e8565771792eaaf8bca6a529022ca0af866498ab17526a52aa622e2ac2b43290a1da528d26084994114112613f1fe298668fe2b97a0be8d2bd8abb120d24594133c2965ed172ac2a6505ed0cd1bacc84d5170afaf2459025294234e4fcca87f8d20bc8bca9a7fabe5285096507fb06af8594a10ff2cd7b56499)
(br 154
(k 6 9 0xa9b022ba0bb57cb3b520ad29abcb0234857cb30e215f2cc472942ee535672ba1795bc2f2398691792958754d1304c8569623482ccff0dd24c4bc7115f17954c7f294eb)
(k 7 11 0x529425d8529667f85986da2e1632ec3fcb322c2c4a73346cc19767c935cca984986f116b19d613f3020991a4529667f85385299614e29429ccf2cccd02f2be962264529fe04c57320ca736c4c4348a524ceb1c40d2498ab1310e60a15042bab79162646928c2f44c92f00d2afa9a588142cbabe5e92675824c558b19467f9232bcef)))))
(br 101
(br 169
(k 7 11 0x6bce1262bb85e53544c26cb48898731365a85bd891de51ac62822be4589896a26a1bc978ef28d4b0a915d284b38669811c2bc8132319424c457cb30e70bf2942905bd79625131cc65cce9310935e42d4384a12621c24d42972416f5e53544c25cb78af9971350d2b78ae2ba18c4bca31fc3bc3f926d79027581563fafe10eb784c5892fd33)
(k 7 11 0x18f565330acaea5954b15f0cd15ebd82dd594cc565630af97b38489a962ce4cc5654b2ad7d0ae96e1631355dd7d0ef2beba96552c266bb8e11d6ad8b299d19d1c2be83859d5755911315e226bc84bce10e165c29670b124d4872ac2dc5eccd17b44c4d4b385dd331463e852d7d0bcaee9a942709312756f))
(br 103
(br 85
(k 6 8 0x5f3347f82b2c797950caf0ed2821da504bb15e15e2b6518a0806bc8aca6eb787f9130e11433fc8b1412bc5cc0fa508ad5e47694128d4b)
(br 155
(k 6 10 0x14116a0febd826d7b3345ed132ec55c45c594a6af2bd95e2ae29c3065cc5ed9d594a695945c3bc2b4538be96a70af2504a3)
(br 71
(k 6 9 0x2ba524bcabe3f8419460b533e5d867d7728d4b19f14328c6dc28d7952c15a5185185dc1666aaebe81433344d5131c41de9190e1c265c63d4358ca30cd2ed6f)
(k 7 12 0x284cd0bcb3a3b5312265d8ad87d1352b41312847d15a2825dc035e450c594ae8af17930abb9c24c4898e22ca3bc2ee31876a46cb93521c2a4568ef17750d6328c2baaf866d432bc0adb2660c832ec5e4e18ac8bcaba418bc97e51ade016abb8ded79660ef20c0a92cd5d282af9760db8af2ded78de2f207b65cb71de1b6a190651ac6049976c596714d5040d4a6a5082f56926cbb1631652d2bb96f28d7952cff))))
(br 102
(k 7 11 0x26657c0525185bca31594cc8b5ec2bc4b84cd851852bca117e0b14cc5396e0a75dc58abe5d817e2b2be96e4785882cc8b5741c250cb317e2dd330a58530fe708a5a860aea863385dcb367d5f29cff0ed076916af84ccff13321cb30bf05f9c250caf9fe2be4394ea99d608f50c07f284bb57c234a183fabe0fe0feaf93676852c8f0fe14b2cc569460b7aa62de3dafa156b2a860234533ac2cc7f3fc1fc9d0468f22a4e499523d5f29cdb)
(br 109
(k 7 12 0x14e4d83fa7e14e25c1531854114e50823c950e1674a08a70c4aa6769527582a4a304d4a728c550469fe4c487058cb48da1fc54d5725c2967f93128c9b15f181102a98ae9fe7597a15725c2867f9460a30c196f3ac6f5655d015abe91e759da0555f40eb5f55f26ac08518ed15f57559264c10b794e0a0942b28568ae942af8568ae9420ad29c15abb9dabe91e7585bd3544c2ba8b8a71412d22ba46832a50ac63fabe15d1a5353fcbb)
(br 110
(k 6 10 0x5b8234b757416ebb853aba54c89844c2f6ae95eac9567385295904cab2ae9532f44dc759761332c42769a9121533ac2a6758b2c5822ceb59cbf)
(br 86
(k 6 12 0x2140953ac519fe38842865284664bc8a6873afa0758a37ec85346b2c1233a59c988134a35e569204146156b3822cbb8c21bc9a91e4083fcb31c40fe389421485191714d0a35f5331a4034afa4394d3ac204a30692cca9)
(k 7 11 0x1650478e22055d18518557415b575851248d0ed01d6cc91ac283513f2ce2cc2a67591e4aaba18506a14e4aaba3b45a439d7d4cd4d2a416a22d531560ff4cc2a699916a68bc875aca2ae0655e5330a929d4d045aa62ad5d234a10ed133534a5))))))))
(br 117
(br 99
(br 112
(br 177
(k 6 9 0x2dcbc9331861814f4a686053d29a1fbf23124bc61bbe054972768c336c1b62dced041ade5a8c31af2e699aee3860db5dc2eecb8db20daf2e614d23c70d9757d5d)
(k 7 13 0x55c6ecbcade16a1da2ee57d5d69425e619661da14a368cd5e412f59419abcaa613eab827ced565f703b57954c3b55970c5e4a51e4166af8b789996619a29caeaf2a9916cc85285a8a515d14a16a7a2665746192f1b426630ca1374af13d057ca73359505bb060c5ae660d5f24c2dcb33b429a4a83b58336c60cff0931652cd5f5753f))
(br 102
(k 7 11 0x186ac8f24fc4fc14d1e5750c358d772a65489f88b2e612f58c9713612f3b458cc32a57b0a909f1363382a4b917e2cd3f0530bd39a3685b976ba81362996eb185d47107915d4fca916e5a8e18a50ce2f236c4faea1669f94e37e0e22dd6f22d5f)
(br 110
(k 7 10 0xb795f1fc4d89a8a51e426c9984aaba608b18488ba8791c5350b197a1e4266499824d8564528f25b81e4b71658b0dfae61c4304295754d4133564528f206155957495304b759c58c58d410e20c1abea093326c0ea1e4266cc90aac8a52dca1)
(k 7 12 0x2945485b96a30215a3c8710afa624d8164a48f25b9da0529022a45642846715f22c6d5d42a42d454962b197a03f9e63fc4cc9f13504d9daaf926a584f8cbaba3bc4dab213222c2644cc9f1fc4d45e4b1abe49aa66085b817327ca0a7e2a6b1abe2c64fd892a414eaf89b16e1865484789b16e17526c5b8f211e549da5c8488b795219c2dec4837abeb18af8af8afadea0a7e5e8152c48548b1936af9da16e61826c910b75642842548f2e55d304db))))
(br 92
(br 102
(br 161
(k 6 7 0x22d9917a5646643b48159417a2a8af9772a654afa2ca25c60d5f2e6060b3258d5f5e429c25c664bc963195e56455d)
(k 7 13 0x5d46083f8539bf3164fae607914c9709f166177574b70a993e2dca72a4594ab94d0b7916ae89789f0972dced0ae91a5aaf617d0b7704811752f42340faba9651645d45f5992041f44897a3225d4be9527684d8ba96532a2c85f58b32a548285752f4a703c85511a2045493e5a8cc9671420831365988f0b329c5a9ea3923e81fc0fe9d98b22c60b325d4b1af213f0b18aa26bca33229c5a9eac88348458fe305cd5755f))
(br 109
(br 96
(k 6 9 0x9f0b791a3182765991a7f8174950450be12ae88229635648d2655d15d04f55d2244991a2f25698602beb291a22b321434f55d19f11a08f5f4ad2a4ed)
(k 7 12 0x614b18955744fc11e4db1213615d2353f2c65d55f16505d95d5bd6350ced03d88d574a08c2837abab18504f50c3615752f43b43022197a13b0bd29d5d0a6b3e7685ea829f8508952b650427a3f8b711e76837986b195213f74c16f1fc6329a4086714d17a17a37a822ba07ab227355d4fc3225e55d58c9907f2ea0bd6545cc166cdb92aea7e5390a15a5041525688d30c5647085d48112a2ec59ca957c58d433b479))
(k 7 12 0x8b29a13522d670c6953234b3026d5f22c0d7abe5ed9922c590baabe409da1661025744d9da5a85756707f15b6f434ab38a15d42963f898946b197a54826abc93d2341529895a0b27683a87796a0bf28454cb32355d30437aa6831a2c9167693314d1850faae95215d16c1fc5793f5341422d83b48b5e4b50695cd2f2ae845a9a4297e12a04792a2b89322c29c4999905712645849ac65483b83c873ac62b81bd7f24cb530ce1)))
(br 169
(br 102
(br 175
(k 7 12 0x2fc08723c7f8a65385f85986097e79823cb336c2ee6046d18162ca5853aae4f9da18d1e41e76acb7afacc9632ea05f9164d822cb53fc3864590214e21bc61996342f4b18408e16657d2eae482fc599020bd5f45d4810b323c9b07f37e5bc8b0d59665ab5ebc813618d7958c5dcc596323c3042cd6365d5d)
(k 7 12 0x5a58d25cb999903f8ca23cc114d2bab18599730769022ba248ae8b22ca2cae083fae616aa58f2cc8b7859b9e3560fecc81fd792ded78b7869d796bc5e42ca2a98d6ad6973cbf04fb9eb991658ce1029d6f13eb985bc8b25d43))
(br 101
(k 7 12 0x57c8b1c216a2a42d454ac615d2a4605351af57c8b2f42de438a1024d8d234614bd0af91629cad5e4ae9821161e4574a908b0f230217a2c982bc8768bd0ad0f24589995f3040c12ee58c774cca0952b38608549c2508ca1820e15bc8b15f2cc5bc2de458a962470a262de152c48e11de3b8e62be3bc2ea234b53b416a778aeabe1462d42ba2a952ba85bd130a557c8b2f422c574a938481)
(br 112
(k 6 12 0x2f2428ae8ed072124b505090a2ce3b4ae95209f0f6478b79cf2be3983d85a31a574850ff26cb50851422fa574a96f42f2428ae95210e29c7696acc91611e39c0c216973c73d6f1ac8b2fc1de3c8c685e58d664655ccc3)
(k 7 11 0xd69810a91fec495f09135a44cc0aea5e85e84c4ac94217d6e48912617a1ce56af261857c9b0e616f50c2455f23ced1bd16f5645659b574c10a709f2ba28c2be39857c9b62c5094329cc116f0b791630462d756e462cb3b0a1fe08b245b950cc3062d7515d30535043aea3055f2fcdd))))
(br 183
(br 71
(k 6 7 0x57c5f9522ba3b420cc330431e2bd83022cb566cc33842dc61861b9e65c52cbba8616e17e29ca907996e458db57ccd)
(br 64
(k 6 10 0x44d2f15e0ed4bd3f0bf15d38450c2ecba8a0a7eaf97a6d85b8af9da15d57c57c5a81f44312f154a95d457c8b2f42ba549c26581fcbb09996e56810e5bb2e0acb3245af616a3b4aeabe65857c76a7e2f657c8b2fccd)
(k 7 12 0x186b193f15d186608bc95d15f37a16a2b6654ae952ba8cb95f58c2be1e6a5af2574c12f4cb02fcb74cc1225e8a18ac90e2beb1982ae85b8ada6a50cc3374284c99331592bc5e4ae99670857ca71432be5e865d770a716aaf95216566c565cf28617ebd829cb10b55955f22ccd)))
(br 127
(br 102
(k 7 9 0x9f8aeb5e52c2b641853a96d98538b5266e789f8598b60b358c97083384186ad85dcb317729d5d2a59715b2ba2965a81acbf12e61af61832ee418b292e52d430598fe56c2cc45aba0509629f82f54319c2ea664ae9952cd9f29c57465cc187a14e2985f820da360d5b2d55f)
(br 112
(k 5 9 0x57ca695b2b48b0a694a3caf2152ae84a8b395b22c5649d9672bcbf)
(k 7 10 0x11aae8c315f37a2ba0ce52cb515d2a57515d15215f19cb558ccb0ad97930c136264619220bb1264696509b60d595740992f414ac68c695a14a5eab6bc8acaba659820b758ca18a6848a86d8859c8b13510a5f8c35042b256cb196e17a2fab196950d3305184fda52c624857c6327ee89220c310aac827ee897a30c9126433221cb19bd16715f50dd1244624af89f85962c1865bace2ce57d43564c1574dd)))
(k 6 9 0x574549da6082ce55dab1672aecc84aac65a8d58a92fce108329616e2ba55ca965c2ae5dd9f0ab9062ca4bb1ea183fa769525246fc32acf94e0b714c9796a2ae76b322ca5dd5d57ccd))))))
(k 7 12 0x6588f0a927c13e5fcb796e09d2c663952cb861a862b25dcbf863d590c318ebb93e15b5dcac97ebd82eec298a0a111a618508bf16e7f815d5dc5b9fe4f9e6bd8ae827c22cc33fd7d50cdd05995e2a64580ff274564af66c7b13e0578f614a1063d9fe1fe5b96615e51aee14609f274ab54cc7014b2749f5f5170b70b75bd7707f17e09d5dc9f54ccb1870559165f84e8c795322c9f1591375dcaf30ce1)))))
(br 139
(br 105
(br 112
(br 183
(br 87
(k 7 10 0x1413b6246378c78ceb16ac8a08575235dc63d59704375351350c5a6acd85dd4b48c0dea2874c525852746b09d2cc6314b17b26ac596306b1352cd451e5ad091aee246588c3031c9562cb38e93746681c43bba66142d4a71663a49d6042eed09591591597bc565774f40b7196318468965c829cf90d24090e28233a5155962d97)
(br 63
(k 6 10 0x2e60b3605490428d90d948c6db7e0db5942cd5978c5259b44c2e43642747d2622fa2fa389491b2bc94e15a2e4a30be8875244f4d92cd770ae96621d63)
(br 103
(k 6 8 0x29c234ad0a708d2b4270a931c17d2b48117234858c850378e2123574b33642ba598428792d42d4ad2042d42ccd92e49508b0a712c28c63c29d7917d770b3b1e11abc98658d45)
(br 55
(k 6 10 0x58ca31232cc25436c55d2367436c31e32c3e4d9675235dc0ea3e4850f93658b29c1666c83658b58cb70810a72742cc5c8d21492dc5992a09d09d1e42746370432d9751487)
(k 7 13 0x871f525416a53830c9d1025b84198ece81ccb761c2444e85891618651830cd90812ee13a618fa08d09d31e2e8274c31c4d90db2158b040aee62c2742b4817242fa8986caeece9455e45f43494517d274594beba2157674a2af29894e0d962cb706e8cb0a709c9d0b10ab9462aee49723482dc9d1022e4950cb35a1963c85a86513a2e5810dd4d429ca48cb65d4521c5f)))))
(br 175
(br 99
(k 5 7 0x6fc58c9306ed6852c2455729c55cb19263c8d0830d7d0b36349d0a937581177316043126c5b0e58d97)
(k 7 11 0x1570e730e55c1ce5a8b31fd7d05390a14e6c861c438792d46c92607f2ca5658d15757599027bce126c3839c9314eab81dd6509b074b52499ce3fafa5c85f861d81059b0ebb82dd590b917ebbb7e3f862d8129661c93062d8152c39cc0aae53ac20bbb56ae855d7718b2aec0b1a093635b31871895a46bd570c396a30e6ad6976cb983f8c0aae61d8d5f553))
(br 87
(br 199
(k 7 10 0xe7564b193abe8b1ac20abb36a1a8a2c21ac5f45f42599b205430ec55c55c55cb95f455cb1ac206f4cc67859d3319ea18b1864d672c61d8d609d172b39632cd4577c2c6358a290215a2ae9e9720c0ab25ec4ccd5ac63583e57d3a458cb32758b)
(br 215
(k 7 10 0x14515933d4b0813165f42fa31aba565330624bea86498bea66c38b09931f25f41c4126408a939d431450f228a73a62ab8b0867933514664be84199e2c230213a1da8a35bbe0bf24c7359c316d08316cd9b3205770b2a8659d7d0a2a9631c26d8b56597)
(k 7 10 0x11a108515676b459c9e8cd6042ae5c8e6961172c58c71652c616952cb1aee172b3bbe67891848d6918b5654b050d7d06362d594cc1260d6b0a9618b574b0a86c38a594365c39c1ceac849b02748a2a62ab83186b0bb9021d812abd9860c648c7f16124c7303b0ad1ad8b59dbf)))
(br 95
(k 7 12 0xcd97d2a62aec58a9ac61c154c085204214692b4524ab952a28548ad0874f4b90beaae0d956561061ab22aebea8a2c65f455d5954dc318c04390a2ee6c8cb515671451b218ea4ac610e58cbeaa6d68364a4ac614e19a11d790c74c55744c2c42cea29520e955c2ee316498cb515672a69e82454533581)
(br 103
(k 7 11 0x58c14e26d7b09b09b2b56373c29c2c6cb936f3826c39cad50c98aae039d7752c335632cc2ca70c630c7acacb84989b39cad05996ab082ee26d4b091b2eb1966177386318b28a2a92cb8c29592fa7395aa99022ee1265cc3657752c32e2d454aba37563029c4d9522c47909e9b30bcb7ece8fac0aae6384a8451660b524d7d1772f62f259c9186cb16b18bcaaeae863d5709b39c63c9308d0b30b3174953653d0930932a4634852b4b9)
(k 7 14 0x1c307d2623c8bb9ce055cb9059cb958d4539c9317d17739ca76ac2f249b2e16317d55db317d24d330bc866a62ab86c8bcb0e30eb3863839ddd38698826cb918e749670b11722b57955dbf15715d17d55cb913117d17d6ed792ae1722dc59acea2b5615d31c5e5450bbb262b248d6354d970b195352454c5e57d55d331fd7f))))))
(br 152
(br 115
(k 7 12 0x1b321d9315958c54c3febeac6c385f5652b261ca985dac6bb8ac8f1053aeea28c9972ab8bb8acb9e1e20bbb7e2f849ace5caae67828a408a2a9a595a105c8ab66559099aee58c6bd675f4af0a9b262d22e4a98be85d9a52b54558c19e3c4a28e20cf54c64cf105ab4aa2bba2b2e1aaebf84985aafa3320b561d7d2e42b2a697d3c55f)
(br 120
(k 7 11 0x9361557033557614af0ad52417d5ccb91820a308a54c81057ab24699a6781fc6785ecb7ab257ae61022b5492ac021d9d65c48dad135530b1b2eac83729197954c59c5d8b7b3aacb1a292565750b785bd135cd5916f2e616f21dab35a30e5ccd5b2ea98af8274695a5495f4bd)
(br 114
(br 166
(k 6 8 0x17f58d652e42cab39630d0b2208112658af2aba8a0c715f5ccab90a1572c455c9b02a8abb1258972498b3849aae57b162ae32c55d23057d572c42c49b0abb5e2acb924d53)
(k 7 12 0xa2819abcb0a515575dc32e32d8505e4d698109b65cbd615231811ad32e05c97a77af2c293d24d530b12eaaf865dbd058caf65d9d02f577675750115772a6568ce97a9eab215316e58822c450ab21c2dcb505789b1c42d4872c53d055ab25142fcb902c6f5afe57c5f1164d86384696e5795a10e54c204c71532ac69c61cbf16f22cb92f45bc61c5595954c704ce85896e36d4533565))
(br 116
(k 7 12 0x14d1692ce57d530cf1535fcaf8855cc54c54d6f15f17f64c2be5f55361c9314318d3625a4c0aa668444d5921565165056acace84eb1a0565c32e4630f2342c0a7a0c0b66a982743c98124d8b5355705dd8529a4e8be9520b1274be96a0c3aca6cd532de2be64cb7afa56a9215a2dc2ac40aee0ab858aced08b396ec5a9a1772745bd1319d65d591491650d230d435f4af)
(br 119
(br 94
(k 7 10 0xb29572b2c58a1963024d872755f5f457ccb8a4b021565dade16f48c21c4d9635f433c4997d0cf2fa1bb5a055aca9197d055a4630e498d48cd5f44d058c7d2663f9cf0a361c3765c2e4269c5035ab2ac6328b913a918b78b795f79c3565bd9158d7d60553)
(k 6 9 0x2aceb8a493abe82e49510a08b2548d2ae32cc10c2aca2ae4e832d5313abe857d812ca55d4d31409b524810af30c2e432c9d0af0aba9a0635156568432db3204b105bd6516f55c7736ccd))
(k 0 0 0x0))))))
(br 162
(br 119
(br 161
(k 6 9 0x594db0c385e5ef55c7916505755c2faab8d224cbb0418f12b4e730c2c6c78c7aee5942ee3c8619762ee73aae5c82c4931862acaf)
(k 7 11 0x2c40af0ba4e9f25a8c08af08518f17eabafe1b6a499a2fa5fc17d524ad3c4204678ab17d5fc579ca10218661cbeafe66839c5c8af3943c42ca33c81335490cd0334cf55c9b5fdaf1f436c18130c588b21863e86d90aab8186be98155c9309d19a15624c7d2bd8b07d0ab0abafa6795a0bba9a268592c457824c408ae9563e97215d1f4534b105f5491f4ad3c411cc1165034986be828c63026d7752428d6533c81177081594db33579))
(br 120
(k 7 10 0x1631671fd7f0ae97267861824cacaba5c9b20408bc9623fafe5bc2c4bf03e87299a5384a97219a1ac3e93667aae1352c45f4cd02fcc35f4ad5245742349514d0b32340ab1bc4299e3e97207d2cea69620b12042ba46ab2668408c32b4af)
(br 115
(k 6 10 0x26d572c6d599707293617d09ae687d04086d9761631dc936ad672e47f5fc2cc538c30ab95a4d8126ae9020de24ca90b18a950cc12e4cf0b303e93229c1ac9b01f0a08716fc59daf0ecad39429c204b3364af)
(br 114
(br 87
(k 7 12 0x24cb109333c19a5c84c88932cab0ad2ee3e4588534b164426a58ac22ee55c55c2b56f4d418c55af60acaeea59570a715ab7b82c5819a589362b5790bb0b7132c08bf15ab38d602ecad204cf07c8c6316b18cd89359cb702f2b2aeea58bc8c59ba31e5cade1322de658c7972b39563e8568b91651342cedf98f1565d8cd85958b24c5642eebeaca63cab65d43)
(k 7 10 0x52d672b4bd82c46955c1322d56536426a1bcab32c2865383f8cf2b419e568bf0cf1dd5708716e2fccb334167164266558fa0fa0bb55c6cace3fafe1961637342549eace62c590cb1652dc7d5bc16e2c97e5c80fe5699e05d8ae6784d4b10bb0bb50c3e99e34aae0c7b2eb19810beb02ab92632c9b))
(k 7 10 0x2de5599e2ca584af1772fa13ab08559ed16326d7f1652fa13ab08588b79562757f1f59d06788555c4985dcab065d6f2ac7d2bd8b0b7996126618705571966681c4468acaee5583784d09309a2d87f1ccaf59ca1865d630cf59c2645baca56429c678ab8604931571ad8b0b718124d672fcc30564954f4132c5a9a1261ba358b306322629ac08fa3985a87d0812cc9d2bcd9)))))
(br 172
(br 102
(k 7 10 0x9d0631225583165e8579864e83b8cf17a5c82f5810bd65d533bc2de5d82ac7d0ab26c2acad65c2b44e9532242b45b86787f2ac790575c12aca99652e4e50cf09b02b47909b19e5d8ee61aae0628c65dc8d09b04098abb9560ee6195e1660c326cbb2f4f1)
(br 87
(br 183
(k 6 10 0xe92743c4749721ba6281e267b124d43147f0c52adf503e461a2616e5d8574c795630c7d62c30c778f931459b9207899e78c6303c5a91b2468f948c2f41e4c52ac2742f4f130d9d)
(br 199
(k 7 11 0x17a2c61570e74cd775f49d062b665c82fac6aae7880c51d2bb9432757d0d9aae58d611573c43b17717208d6745c8469915a413ace9b2b1830dc9366bd8788c8ace186be81269e9a1274f955d8b1430bb32e73c65ce5316bd85ece505ed773957d0c5099375994ccab)
(br 203
(k 6 10 0x674d98629430ed4b2c62f60e54ccbd8ef35ebe82e6d7a6611a0dd695775ed992ac296df8b2899aeed798e266296e7875c156edae69982d2db99924c234635432ad4b6fc2e6998605b31652ad4b6bd8b)
(br 179
(k 6 12 0xab1ad8b0ceb165f82e455b1655c6cc2c2ee8b0aee684cc8dc9736a46060b02757d604b9b6655af6df8d986c8e604899e3525daf60e55f5332adaf)
(k 7 12 0x62c3167cb9e19e594366be9ce18b274f96bc30c39c61b920c5584c8b661261cc63b262c24cd736fc30c584c599e2fa29c3e4f7976778a595715718b52ccf07cb160ab39d7d4cdaf05f4e72ac18d39c5d956c9833ab2861a7ab0815a9eb4a18e0f5dd17ecc86196531abeaae1992fa55973055976c5a9606eb4a558738a19cabe83c8bb62d336fd77)))))
(br 97
(k 7 11 0x59cbb97e0e72c25dd430e7b1e59ccf0952fc31c538bb57d7b062d6965c17a4da663025f826cb918e6785d863b2eafac60e729c39c2d2c7a660f119cbb1811f209d31460afa539de04e9b213a34b3a254bf0c117a12a58cb918e67aae08713ace82b45f19e182b28ee12a13a7c9b22f56f)
(br 92
(k 7 12 0x1850bd5f455c428bd4f41563782f82ad3d2fa37b163e857db307f2ad672862ba55cb983f8cf2ac63c1fc5fa265e9e217a0872ac2f58b1f4a183b84392632c62cc097a629de2be13adf8932de05756558c9b09b12a5999e0b78ee19758c93594b70998855cc24c33c3f90ab29567483823a4b38febf85584987d07f1265681fc93274e905daeea1855d7709992eb198a77817dbf2fa32ea5829c3fb66bd96357c14b1dd4d1661b326d6333ce7)
(k 6 12 0xab9fb05e8fa3a45f4c52cedf9971fd7f05fd6331c0e75dd4b2accf0bd18a2ccbf0ab019ece8d235832cab1f4ad056b3a5e82ccdb1652ace90bb9892f4f106242f597374ab3e56f)))))
(br 177
(br 102
(k 7 9 0xa696e4e818a9185eafaa984085ea461866d93a10209b214cf051aca6d8135792865e9727785bcbe93a0a32f450d6505b8aa589720b3a465f4bd54ce50ab9de2bc2bd230af30c52428d570a32bccf06cd772a64084d8b348c13abb84d9ad54d7d2f4f1)
(br 92
(br 166
(k 7 13 0x1a533c15761c322afbce498ae858b92162d999ed083f82a8aeaf608d26da533dab0bfb42162c785896e9981266788b7ac39249baa10244c126548bad48594c71625bb2e74863d873660fe5ec77cbf867b1ed9b5631ecbace0cf15e748f12cc5f4778c09521ce174d287793ac28b9965574c5)
(k 7 13 0x1770bd0ef6cd530a09d204a91a157205a53a5bd05f10a39c62ca19ca5eaca1de18715c3149b18ec4833cd59333141ca348bd5e5770e959430a5e8bb8fa3a430a4e82989b2f4c52ce7387796f165316afa961773bc1fc30e739262ca30e73976af86a565266c7a860933bc678314ef1ca5e82fe6284cdcd322bc9de73aa6be83a4b3a0b25470d870254c72c27496e0e94164a8b7b0e6d82d46cabea186c9650999ce5957d54d5d))
(k 7 11 0x2ec0db5dcc733c36c5f5570c71e2a6afe0af2742bcf163c16548d975bc5bc17e14677a462be18a77afa0af926d58beade39aa60b78c5614af05fb0a6c85e85e90e246579de04dafaaf8af39c9d028cbe8d224ccf15e63815e3c845976918638cb98f0bf8048b15d6a42fd6724c3145683487d2f57d3c4c3)))
(br 137
(br 183
(k 7 11 0x2ca3a221c5982cd655dc2f2728f16240873942ace9595a126a0af26a65cab07c95e67819774cab336b397abea961f217c1d26d8fe18b77c48c6d8c767565029d23186bbaf618f2e45f4f1625570be9e22fa4d44884d59d2fa1b2de8ae922bb9813a549)
(k 7 11 0xab2bd8b63c62cbeaee5245dd5d1bf2c22fa5a5970ab2463bebe8bead21565f4b4aee67a9619e15e19ec9ac22464d4d782bcab33d4b1af0b933c15ed9af6a6ace0f92ee1772f57d04bb661e235b560a6902d08b0a4609b2e45d9b61b670cc48bb8f90b90e537e4d9ced9afa3fafe18f18c2fa3190235e0d5b66beb1e9195e2ca5f42face85888e2ee78af20c33c4c52fd57))
(k 7 12 0x579569182a4ab5f40af5a429d5706197a0a755cdb5f455d6f2742862deab8ee21416f55c77081214cf1432f4614919625c80fe5ea461812f57d54cef0a32ae16f2fa5e8db2742863f85f54b2865e8b12e40a319721cbd48c3025eafaa985bc7f19e2fa534a195e559ca0c30ab1e42f4524716b42eafa0ab2bc1764d97a918a497530a15726c5199e0b78fe33d4915e558578579362ecbd204f1)))))))
(br 108
(br 112
(br 87
(k 7 12 0x3588f14e26e629262dc2c2738b993765c18a2849d6055914b0aca66a2846891a96b782b299a8a07b27420452c8d3356f284302b798a6583159711e08109a5094316a2953d0c5142137284c31964e81fe5099e2de514629962b248cc323423c628468479025099a518919591591b42b26389196a16f18e61d612953d058d6130c0ea20c50ade658ac8a295d1d424d931426393a1372debb851481196a58408a517e284c7334b3)
(br 69
(br 81
(k 6 10 0x335630811fe14b334aeac6678499132763fccb0b7b1a15d58d6130c55c25e238b707d0ff275891530d2254a2b2eb789e85bcff274e50a0b8a1654f41feb299a2c8b7abac38164cd067b3e5bd5d58cc7)
(k 7 13 0x9997e163504b2832eb789329c0aeb792f2955331c39c998b7862d6f6f40a54f4aeb162de898b295333439b0e19a24607c57cb9173246679535756331cb307f87fb56394a715f15f29c3fcafb2e1feb798e145564a9a6606257913a9198f1a4a2aae658a285914512648c2c6a99456e413e498cf2dec682fd872c6b0aae04aab224ca131cc3))
(br 81
(br 177
(k 6 10 0xc7a8a624bd97e33a16f5e40ff5dcc76758527416a678c50a299e508514a118abd9433341b630c5cccf5dc6956106796f2f69186747b07b1863e87f93ad28b781f59d102514cf17e23ca131d5d)
(k 7 10 0xa18b08b7ab29b85a8b2942388ac814267a96ce94316d3d02fd7955c36c65ade2f2254508bb97b2af0298eae82a6c28abaca668594db07d32d3d0c319603eaba334a10b788e65cbd8b6638ce0bf1969e824cc7574e561c55c18abb8bbb12b783149f32c23c4f98615d1f4478979422a62fe998508525816240b650b2eb782844755dbd0b70ae98a2d823d5d2858731c9d))
(k 7 11 0x5983356301cd6f2cc9d36c2c6274c316f17e658658ce998618930498b63522ba508de5985082645291e2ca509b6073284cb09907d2855d394081284b30a106f246081675592cc09336c61942067b3aac966218e55756314108f17f0ca1bcc5141284db0830830835747d18a08120c49942658418af92f11e5098609316e3f82dc5b23c4bc2dc3705fd5d58c4b1bcb3274c7))))
(br 98
(br 115
(k 6 9 0xbf09723c4dc4dca52bc30aa695d2e42ba6085dac626e1672e4b32bc2fc4cc8f18d32a32ab09372bcc35642ccab85995e0fe2ba78857563584bb4ec33a14b2f57515763416367559574f10b1ab252d3714b54d13)
(k 7 11 0x15e9b83e82b2b795e3d84f9164e8585571595bc8f15332c0952f4a30af16658cb909309d0fa0de5c8af22c5ba262261465c9b616325c564575634dc27cb913314d55c12e6f4ce97a5756323cc33a407d22ca30b19465c8564a32bc4f88984585195eac829abbb0ab194a0deab22b258d752f45dc17ea6ac60af6cc16323469675596141260bb15ebbab2ce858c9361d5d30cf1))
(br 161
(k 7 12 0x58410629c5095ea285653d1792c6ae97215f27c4cc58d8f2bcb339c39c2c6458a28b90cd3c4af52c1e25785796551419a0af18c3da8aa5aee1ce2caa5ac65d8ac81e2a595ea28ff066a96b19466785a4bba8a14533c3c47395ebd83fd591595dd3303c4af4ec2c2608af0579ce4eab230e3c473a8aab8bb87faca19a2f45147f9baba8b087f9baaeac66181fea596325c3fc2c65c9ca5185c8e72ecdb)
(br 91
(br 114
(k 6 10 0x234234550fa2de5382f6625632fc5bca70b7ab218553563284a30a71464ec2c65d8a30dd14632d7b514a50bb1451426595e18e16f31cdb14532cb9)
(k 7 11 0x2ba5058958c45831645a661061f45095e163284c730c31ccb0af05796f514cb0ac9674cc56415eb3a8abd8274b0ab2b78508af17eb19867c89982baa0a6e1866e9610a0b0e282bf92f31d631630a330c0c35656f0578b950444d65186b198ecb837430cc758d5f0564cf28c266a6959159574c35ece9))
(br 175
(k 6 12 0x1ca18246831cdb58c31c4681e25f88f16f086d18dd25c23cbb0f115263ac6618564469861867c99a3463743a4db0cb52c09530ca118129c3f8a931c48cb18a685eb12504a9052a9a4685384c8931fcf12ecff)
(br 84
(br 189
(k 6 8 0x5d8c30c35dc4ecbbac60ba976bb89ead2a58c097955c1bc5153b05da767f9235741723fd630bb19e31ca30ff32c14ad086754514a738f930d4d)
(k 7 10 0x54c54ce70b92a67283e4c301fca99cea6972b18a9a760a5946678b194b36c5741722ea9a5d831ccb374ff028d6311331c27c578c730ce90af2de102b185bcb4857acea2996057ace58d452a6619f214e0b528c15e509766789d81792054b33d4532ce51450c34cc2cd4b1370618af59c69d63514bb39d97))
(k 7 13 0x26e304af17e0af2f22fc0acb2e7895e508898609fe7499e518c38af2c603e94e4c8a53940a29423e8a53947f820ca12bc28a5085dca13c47c8dd58ccf05c9022c6142578b1972ac819eb1906529ce5d832e3e8a12bc2d2a69594cc29c614ae9427887454d0a555c6cc2ba5c982ac9d21455641643694a7398607d1425782f253545294e51610a115959d453e4cb)))))))
(br 120
(br 103
(br 93
(k 7 11 0x18658d570ac963534ae9420a12b2ab82f4c30bd4c45cac615748c2faab8ab97ab182b2b19422c6ab982123186ab946bd9360e1ade55cc30ff64c56420db31490cd2f2ab8c615939c9b9861722d45e926b19de1495bc2ae618295771fe166304af64d450cea9631eb785dcb794259d575653505a577514675590452f2055b9a0bd5963d7b04504d9ce20d8f1775e5571570bd2aee185dd751de2fac79ce0e75f54b58d43)
(br 81
(br 177
(k 7 14 0x1822f22eecb9420a29422bd8f2ae0bd30c1ca5ea62c49361822c41ca5e8914c4534a480ce3e8911790ddad06f65c4797a7f82d4a108f2f4c30ab91e0b1285a117d5e4bd82786711ecb99a7785e8574a10b12f4c304797b32e5099a14a6242957b19d14a1bc2989b65caf3145dc08f72d891795dc5dcc35f543)
(k 7 11 0x18f1c5432bd7b0bead21695dcff28a0a1aee57865d770a137e57ae6aca9628a56419b2a666aee0a9b2e5e9fe1592845e9867789885d4bd0b9b2e57ab2628a28166468c35cc5cd8f565355bc23c528234c118606698a5295eac85e8cd05799ac68294e55353104d9ca2865785f58f17d5e4c151557))
(br 87
(k 7 13 0x1570b10b1b065e48d3de3c8b1b5a05dd4351403931628577674b9ab2a5851432e46ab29aade0aeb3e15d1a4b998e2d4c50bb98f7ec7f98b50d632cc2ba50833a2ba46942bda6a2c6142bda862b22b2bd873aae2ba11a5eac66298606199d2e6b38b083358f5646755d50d7b0b39493fc2f2a1a8a2e6aca962b231e9a80e263d73564c55bcab)
(k 6 8 0x668670cd5d4609560cd5dcb307f9560b1972ac9452cc8b02f56f2ae618668b331458ca48b18b188330d5726cc7))))
(br 102
(k 7 12 0x2f4524bb1492cd5f31c2bc5395f17e09b57cc739427cc682343d83194d2c44f95e518af8af8af18f1fea48a697755c9d90227c3961993b0aca863d97a5d80acb722c9421592848b4cc2de58cab8d203765c2665f8acae6318b195723ca1053b2e06b58cab91e5e9462ae11c5dc19b1e17a2eea49fe0bd5653717731e2aeac85e9feaf9761fe26e2fd5916f48caf30cef)
(br 99
(k 7 10 0x37eab811e5eab29a824cbd16607d1c40fab19492ae4d986af858c6915d195564af04fa2615d22c22c691725e82ac59b2e0a324d132bd7309b09f16251aae628515350c4ab21792c6c4aa613216365c692bc089b121eda11315e4bd15f2955726ce5)
(k 7 14 0x27c2264f95612616363c8f30c11317e999563f8558a985746958c2e65085cd952a65f88f564c314d1955651329645831eb3ab208f30d5708f25e1332be47966b192e2fa126cf8cfab215930c574aca26bd84d84985397a61aae0b360c14d235852ba49ac65783f87b15719c4e8c10bd9de618ab95e0499de2bc9798630a1daae972b186154d0cf93358d5914d55d311430a1abac385c8af186ab8bd9570ef6643bd5d58d3b2ecc5))))
(br 114
(br 101
(br 152
(k 6 11 0x1c2b2aae05ec77aae9e8ab0af8e15dcc7565990bb866d7b59557099af6b3a8a19e136af857c9314e4b8a315f193384c70ef4cd530af1572b2e08565c13bc5dc4e8c72a616eacb12113594ab9595ec67c2ed7757d6f)
(br 179
(k 7 10 0x5bc6785f8cf55c17b44d6f04d5135bd4b25c5bc09e67d772fd330a294a17e5c88988e2c2226226bda8a468899522765b9760aa073294678678a2a665595214a708ac8a505bc892ac16a4099e9a89d84d5130ab4cd452a40ab4cd5928a5b8fa1332ac27455afa13544c16e0f85ec7b1cc2a45b95699a8a16e28a708870e13356f284af)
(br 188
(br 80
(k 6 10 0xef20454c146d7b0e073aaebe828d975bc690cd604e10abafa5bc19e2a5890a33855344c0bb93abe8518a754d574ec2de2caab80e0e154c6743eaca2a8999531bc4d4bd8ae95317b5960b15317b5947328d45)
(br 62
(k 6 10 0x3b405c8de33ca306f31d7738433cb7857aae19ea9a260af55d3b05b8a50498d2594ad15d2a44ce291bc594aeb822f60cf5dcef28d45)
(k 7 11 0x27657cb78de2762f62a470aae5f89d86255d29aab89d90628ac889a13b1bc1c2bb93b2fc4ec708519533344d73431c33ca313b2f4384a28ee1c214666b9a2c25bc33ca75cc276528cd0f20a526cc11c2268528e10e13343567426c5b8669c2c287785f8a987313a51828ca531c2758138411628cad03bd7728ccd051b3a2ae5694a19e4da8a26612e1bd6f05daae2ae9997e17667a264ec47)))
(br 80
(br 206
(k 7 9 0x16e13a70852c2ee57a66ac95616e0fa7084cd592ac384b995f2b24eafa1813841c2aba26189274dd85589d63d595bc55c998ab93315631dbb1131593849d13b535530ae9655ec63c528ad1593424e9c22b22ae4cd4d0b2aaec7afe15d5bc234669de17755d7b64545)
(br 215
(k 7 11 0x1a155c998af95d664b78564cd145574534ae8439a515d15911c9d1f5e50b798e4ccdd6a42ec28aabb422aed58aea665bdcd0dd0dd574b7854cc09c22de54d13276e68b789d855ab23e8998c7375a95cc2fa54d5917b2ae9d855cb79531a4979c2c28a68a9a262de6cc0b918eababa6085dd332de55ab22a61776855705dd3521d6f51591)
(k 7 12 0x19a16e2ca574e131c4ccb295d2ac594cb861d575fc2eeabb22a284cc89ae62742ca89bce1452b25193317f15910ec8a26dd861557026a51ae6de93d5658f5bc2a45f454d81384594bda8a2f63845b95f5642ca5745f577302708aea8a2de57d5965c57431eacade16f386ae89d9bad4854cc09c24edcd5cc2ba89863d6f1536cc31cc1057a660a363d6f2ad5917718f10eb7a8ac885bca99813841564e8a59575f42755356455d3b615d3)))
(br 206
(k 7 12 0x54ca944c5745b8678be9522dd7b0a915e77a8a2de54c2be4bc9d31ce10999de4bc55c4cd5313321c26a898a99573bc9795f275d115d2aed2855d4563d7f1592ba1590af55c9d5f431e275595bc13a51aa616e13a7098eb980bb2bd3b226bd95f17b0af55cc1889ade9a86389d38561)
(k 7 11 0x2a655d1327608d2ac76ab22be1264cc4ccab18ecc8ac8c3a26b7b82133302708a9a264edcd031d773849d83bc2665f4b7b2e5795618e76ab2d48ae889ade2ae2aebd8999dea28a989d34a28a468a2b56da84cd5315d51421c2667792f275e50cd375a915d13354c3b4c3877a8aabb9abf8a2824cb938561))))))
(br 109
(br 99
(k 7 10 0x3fc33d6308f19eab82e5892dc2ca428b994b2ae498575731890cf2debbaae1ad57444c064950da9e8cd594a13841135cd6f070aee2eeb7aae9a8594abade3020e152d6560c32ab295758c58c53ae60e10ff1c2c1a960b90d2c49411955956324d5f)
(br 81
(k 7 9 0x63c67ac615733c5b8b28b2a9655cb90ab95a28252c23d572e5a53840ff2f56f0679ab1615bd7755d350b2a9614533d570bb99e31eb2ac6a18708286b194b304594ac96f2c65e8b78539525d9fe0bcac6bf85954b14358cff01fcbd0b7274a15bc1575dd8f1635bc8f2e589)
(k 7 11 0x2865e850cbd17e1432f59f1fca285f8af9432f40fe5e96eb48a28bd19aa58624bf17d2c25bcbd19aab92e052af21553514d13b4d48d1612be2c23fc50cb958c5056f1672be50c50d632decf8fe2de11e33d435145345b82f4ff19a2e55f165172a1ad210e33e5c82ee5299ea182465f96f2e5350508a1ab258cb91633355f55cbb)))
(br 99
(br 77
(br 171
(k 6 8 0x2fe49afac482a64997e708bc83db7e30e4985957b33d230cf2ca132c497605397a294570a515e3d8a996333ca3)
(k 7 11 0xc4ac6ac858ccf19a1595dc57c693fd4b0930b1a26c4aa61561323d82b299aee08f5dcaca9617d625631a4af0afaa65ec22c498a111e126284cf01a49d5a4b095e1262ed5f52c5344dc52ddf33c33ccbafe2b22f462ccb9262ed5f58d811131831832bdaf2fe57c0ff6255302f4ff26291abec38709771970ab35e3fc612bc24644d7b33c1267f8bb57d4b0bd1c226e12365ddf33c18b33d3730e2fd7f0bd0bd2ed5f58d65))
(br 91
(k 6 7 0x12a284af5bc2de579315cc142c082c639942335652ec162254af16f15e24cb91452e615d2bd6f0b125e50563284a3)
(k 7 11 0x1653fd231590cd2f5630b79732ac55cbb050b022941262b2508bf5cd1311c28a518e29a85f8b290a2461731322944b0aea99421875940bf2856515c5742aeae972348b124c214578930499721265297e11e19d57485126538b99630b611c5cc5cca715e16c2a658d651532c6c0857ae645b2e2ae0cc16245a460ff594594c08d6c183fcc1aca4bc4b5eca128ce1)))
(br 103
(br 93
(br 171
(k 5 8 0x9b50c5ed630c98668bb97d5ed6309b17920c3667057752d4351481024d4526c8f)
(br 183
(k 6 8 0xef21414a568dd2f415963cbc9fe15231e9aa260a59fec4ac650848cab04d48120cad09aa8a22648d7b284af)
(k 7 10 0x898fe24657aba0ff48c5151359c5142ca668ac844959284af2ad43089af61feb483fde713c3347f91319c1695e4d59fe39c226558509fec0b3e2c21fe156acaf61feb48bd89ab262caa1a8a57a961ce19a2f6578574dc594738a595e0669423f8af4dc2bd6120419726c50ccd1fc8f0bf052d89284a907f16214d214589425b80fe508c624cef3fd63)))
(br 81
(br 171
(k 6 9 0x14317919a17970cc093650854c9b0a99362bc28a4db863184d8f228a54ca5204312a98a298f2ee4d85858f58c8f)
(br 177
(k 7 13 0x3223a428ab2af215914b594a10bd99a5e8bd95ece857058b3a24c50c5f81f4493265f4ad2f420c5695e29a5142eec7b921792fa70a2632e312ac9412860ad2c54565433aa68bba8abd9427f85681367c8cd2b56512617b6dc3847922614b51426cb116e2d5970cd15d5bd73141177534a296f63ca10ff19a047136668419fecb9131972f650ca52f450c09e3d983226294831365790219716cc7865d831261b848dab1263f8709895bc8f)
(k 7 11 0x1561fe38a861af5753717704dd131fe27bce2ee6ac14565c9b2eeb28bbae6db85f4bd2b217ab0b3e1612f64dc5a41796b543595773fc2c2ce97311332eb29022861424695657a960ceae626a55ab20ad0e92bc3a4bd0cbaa6509fe262226748ae942408c791323c710898a99fe5e87f9892ba508ae95ebc82ba564a1152cb8c7af618f5ed771971455ecaf4dd6f)))
(k 7 11 0x2ae050c8d594ff0b2a86669564585a54b26e0a952c35eae87f93752cb1936898b98aca460ff594565a51590b7376b2b1e1652844daf2a185a45159750c33aac9791451235ed6523412ab49522ee5ec9b52c564b98a5a2648d6f2acaf)))
(br 102
(k 7 14 0x179142bd9462ac58c538ac94d2842c45396e14260c2856357cbb0af058ca12ae7081fcab8961ecbd08705947111629ca11ec4682587b2f411691962578468b10d629cb728c59426c0af52c28c9718c8116516552cff2c415c50c7b2f40ad594810f2163514478ad2c4b72ecef)
(k 7 11 0x478ab9594cd1313305288f0a291a50b3a16e5ed7958c15d2840ff2848d0ddad04cd632ae508c627ac09de518156bd95e17a9985f810aac95e0a12bcc117e558a18156a18d613a3e9122fa4dca10ab1435853b0bd97e26c2669a97b19d14a6bc2ad8f50caf514bb39cdd))))))
(br 112
(k 7 10 0x17907fb0ec098d2ba1672c6bc87fad20ff5e4b4b1a14632c768ff5757704dcf92bcc6865cb1ae6aeab204f8568bf1423d95e77827ca115e6384e84eaae1dc2fc27c4b2b25089b95e6181dacb9b36f459ca981024fa964eb562a62ae51854c8b6358732d7d)
(k 7 13 0x2ba55c16e58861cff30d630970bd0a330cff54c1ec5f8cb1762c62ba3d96e0ae9fe518cb27c524a695315718b11c58d3717e5cc591456344dc9b30d7d0cb16f1f25d8b989b9733e4b71570bf2ae0c65794628a54ccb27c58cb78bf2e661ab2153262314564b717d2b25d9de2f663865cc504d93ebd854d593bccb3b409d314af02eeb3a8abd8c532c0af50cc33fcdd))))))
(br 145
(br 105
(br 174
(br 177
(br 189
(k 5 8 0x2f21e2bf9673f618634efd97607a9ad176c497769d5b05c8f157c33a3e8e55ddab)
(br 175
(k 6 9 0x1ea1ea7087a9491ab2ee27ab7b62488668e50c4b9a16ed79ea2927096a1c219e5bcc331c05b9ea385890c6e18166d48b796e7a84a837385ad0f12ecd9)
(k 7 12 0x5957906d8c16bd7730e1955fcc38d8aee069d9d5bd531ab2b6187674615af5bd77385cf05f57f30cb286ad6133256434e7557f1deadaeed2844c5dade2926b45bd1331c5dc35644c5d972bf87c4d097218e375912fab7baa2fe5e4b38d59790c316733c6977ce4b620e11a71530b2e78dd1a71530b719e2cb9e374953d465ade29219e7a86ac5973c4d85bc9d3757f70d89)))
(br 172
(k 7 11 0xf218d1e4bb8b2acec981773c6d0833dcf634f1057b7ec59ea2fab2af62f670ccc8bf8c2b325f5651672fe664a997d635570625c721c3d58b1651ea1a93427aad255c55c30cf570c79068c5b5a4518b48a30c312a5e8af6740f56fd8b0b4b16f7aca322ab91e13a2f6598bd9e21667085e8cf31259462d7705c9b2336519867aa2608713a408c4b260cf3d57b2ed6f)
(br 187
(br 112
(k 7 11 0x31a7a9490bc97215e66aae1a13d42b6bcaae1533d4a48adaae47bde2b60beaf2abafe31256c17cad9b232c35e4797955d6f44c16f14e4e84eb56658c584085992a0b75bcad9532759d19316ed59b204eb3ab795b0b496aa99ea525ad)
(k 7 12 0x4c8ab17b2f56f05985f2f65e97f3c466456c2bc4c88a2ac619e262c64c635872fe57d530c4af235a615530336e0ba22f6c4b3a3120b523c382e89897fc451d11e58b4f466c176e68fa0ea6297956d6f3d417a3e8af89d08f3d4c305babe15e5ecafc021563ccb52040fa339d30b3ab633aab8a204797aab97b0ab08f3ccb5205d102f4ef56c538778af0ef2f4c3684cd))
(br 137
(k 6 9 0xb297b5fc2feadace165655570c599b0659c22ae389790548ae0b5154459867ab7ec486c5892f655c2cce55956f)
(k 7 10 0x16566457cf1021dc715ec481e64795eb286c8b519d13528c5a91e61ade16f3b6438ad9360b35fc16f6a54316f2fe644b3135ad055d7f070b86b79db21c6303355730c8f54c38616a47b1259c1ad2e56508f30d5f18718d2cab3a9a08f6246b56530e030de523cd6adeafa862fe1de2d247b0ea98b385bc34b120b523cc317f54cf50b7b1218c54c54c636b4d93858b)))))
(br 188
(br 97
(k 7 13 0x2d55f2f65bc2fa5e8b2ab6525630a68fa2ae5bc8d0a495ab19d217d2f4524524ab97a988beac67885c8534a31d416aa995b15b5ec56d6f6fc234a6b5215a16f6149d36c54cab856d873bc55ccf18518d1649aade4582b44eb1a172a69520c1152d08608ba9bd09d634a91a411e6a44911611ece847b1a4c97a7a8568614f51b24e81ea4793a2923d42fc932d42fcd922c1f4136af96f274c717d15f1675ec302a997d55d4d2a4e1)
(br 90
(k 7 11 0xbd1575f42c4e944c11e2bc32ea99365e82ca408b1674e54c4102a98b78204ab0992f55367417aa9823589102c282f481595ad0274995dcc4811e549562f553634f50ad16f0a9adee68a5b5e30256b0a15e2b4664b08a995a0af3a62a6d78c4b9ab793ac2b3a0af2cc11e7a95226a4e85495ac68162b197755c18757d311575dd495f4e1)
(br 83
(k 7 12 0x1651822ae524f1007954cab98ac691a2ae54c9d0bb87f2d228d532ae568c0861d5f62d4d3d45bc5bcf144c55c152a98ba1492ae5485f5570a990aafa9a3e854d4d0a96348d0c6b0e08b23c852b411a18b5342939a408bf8beabe4d8262ab9535bd85274e1)
(br 76
(k 7 12 0x1eaa9aca2ca44c9884e9eac285dd6f2a63422b4e107aab689889aca1ca34a394bd0e52b416f56cab86caa67a82cc2ee3f95ab79c24eb0ace844cbd0bd674b28d28e51132f458c262a9b624e9462a6594a498e04795a7282e5cd1e28985dcb130a70aaebe82be45aa60bf3658b05c98b214f505490a30a4ea6217d55d135341e2ab84d46c91a2745685bc32e469e2bb87888f54cbd3d416716654a9a18f275853858d)
(k 7 12 0xb28b72b455d7d16f1e25e855c5f16562c2ca5e8ef1e2b18ab854cbd1de3c5633164382ca5e8f11de3cd5f0cf1e6ab936988136ab99e05e99ea9981316c78c59635bcf50b793a0ab27462c576240faa68ab833c7d534a9059abe4e82fc9315656aa609d6b413ad6b12316c6855d53316a691a2ae62c2aebeac615f27456839a9ac09627082aebe846b12b78478bf63d13)))))
(br 97
(br 195
(br 87
(k 5 7 0x1310bb58d4d28606b0c708c1ac711b2df83c48f63d57)
(br 119
(k 7 10 0x17a0c0abe5e8a68498bd06691f15aa6b285f55f525310ada922b65e83c8be91e49ac609d04c4a7335530a762c534535e91f2152c4892b48a18ba82f8cbb7eb48c5977635530cd0fa3155b28c2e43384c4c5b020b7aeaa994923dcd2d4f5)
(br 175
(k 7 10 0xa685389b16a4e8254f50951c258cd965c56c56d8109b65c3718d0c7374790b905c9ea3287a8e96443d4cb81baae09d384d929c1b25c96e04e9b27098e2f812665c9b0c509d384d929c1ea0dcc8ad2364970931e258c13aa49c26389e0bd3c4748a48933843847a8708f574c2b46707897a4d8569d23282d42d5633a418ea49c209d0c11325e8b292a5a9eae683a5570f12f455cf56448f)
(k 6 8 0x55cb19d21771b358cbd3c456c3b834a9224ce119908b3c429c59dbf1c1286d5aa67a8ad9a715729c56cb75fc1ea2f45f065ca31852d4f523c2262ee2f9b20bb9e24797aad84796150d6f))))
(br 202
(br 177
(k 7 10 0x11a24d5b2fa0d25685dd8515b2ec1a9734bd19acb98a32e0d22a64a91ec58468bd13a18a03e93aba842cb86385689b0fa4eb021490ad2f4f12ec3342743bc9118f2de228668b2c284e8748f52d4950f109d3843bc5799aa484c8911ea13a116488993c4bd23d9d)
(br 171
(k 6 11 0x1ea3c40f513ac2b3a32e5858d0274956745858d047ade33a7897a2fb7e15a0ad634e106788f5bcf522c2f416f2c2ceb0a4e9f214e08f54cf51c211e7899a19d3c47085a8ad3a57d)
(k 7 11 0x1650f5172c783c57f0f163d5b056cc76043c4bb57c6745a809d4c4ac91e778ad99d31e7897a226226f398f1812264e9b218110e3024eab2578734b505596a5d8b493d57c0d967581076c3b9561431dc952d48f54c2545d47d0cbaea62ab60bd634316c6af617a27466946365593d56f)))
(br 209
(k 7 13 0xf51491ea3c8bb57c0dd2445a90e63c35ab29852f607788f21d532be07c91ea1953594b53d41bc5f813a7892231c5a91e5e8b29592bc6045d874a266cade09337e13a7cafe32e09d1a47a821604595135bc2c254d772be0f55945dd8515930244d8d5bc8f0748e123cbf0c70bb17e44d6f2bd57)
(br 177
(k 6 9 0x578c291e1575f42a54d33c2bc4784d88f33c3e45f4bd724530abafa15365cd9aca2920cf366cb952a68d218f1de15a638a99db1158509e93a7c85f5571651651a5532f463c18e678a629a594695259d)
(k 7 10 0x18f2fed98c28b2afe9887097d2c232eceb022a633a634b294e0696ccbb0beb9217aceb56bb85957702bccf53567131135534a4abe1777242bc67b661773c463b3aabaf6131316a18b297754c5f41855dd5714dc90c5a860c0b3613ad587e17d5dcc0932ab898aa6ce82f5532ad6f)))))
(br 90
(br 202
(br 169
(k 7 11 0xb2ba2275870bb90eb78e91ca9885e99a09504921c448c49721975fcc2975204cf03787c90e4e8ce9eb0fe1020f49523cbd1652fe5dc3bc51b0e1695dd6f2acf50cf1561ea4386ad491772c61bb5a2d25f59706153d58c5a4f5025585674c697d55c8f0b304d96324c5bc8716f2ad9d0ab1ab24ce9604e1)
(k 7 12 0x11e2e4f55940f92cad9b9a5ec31d6352439a1eab7abe1c2b085ecc582e455b2e2ec2bcc59971b15dc8f5bcf5031a479eab7a62b2a860709d2315990c78c5734b1ac21f21eac481f2e6aea585775bd5b0334c688985ebcaceacab78898c69c2b087085e85e90e8982de43857385775f557))
(br 209
(k 7 13 0x55c7f2de11ead85e9de0d6ac29e9852fa0ab96f3e4a98abaee4785f97d2ee74b0215e3658b3842a64785d4102a1acab78baaa6bb8b781bf2ad6f5954b16557c18723c930c08fa30e4794ea9b167a806f10eb2adea58c68c690eaba2603727a87a90eb7a86b28bb97f05f57721d6f54c0cb90eb7acaab8b293d054d872f65bd652ea17a3a470afae68625652ea5f5af57d31)
(br 215
(k 6 10 0x2ca54c5bade1ab5dc6cc898b2ac6bf8fe1653d42ee7a97a1575dcb1b1e4780b7aeea5953594f526232e24d633bc6fc7c98906f16eb2855d7d2c2bb83bcb11ac3164c4b1aca63c931435bcaf)
(k 7 11 0x5dc7f11e70862cf53cc27a70857ce162c624afa622cab192602bcf50aeb2b7e16f54da70adb02c78c6aee55831d5f2dc2de6348f08f3bc16f4f457d7d604e105999d54c54cb7aee0e098152ca9acac59ea0c58deb295b18f55c1775946f0f5156adade898c285baca2ee1d2b296f5f5630b19de2861815dd535bc16f08b54d9759424c748e15f55f4c5cd))))
(br 83
(br 202
(k 7 12 0xb298b1c1312fa819a7c9eae4844cf53260f944ccb9d50d97058b0578871ea409b968d9d0e113116135abb8b2b66262bda922f6acabe0c54c40cf2ccd90b32e423c63597314f508f08f21c3d4cf02e5690b79f2489ea5599a31e2eec9862c6d8c5926afb0e1855dd6f385530ac99a0af23ce150c3841131b2385852743c4ad6743144e8bf95ac68898a19c2be86d8548db21c3d4cf33557)
(k 7 11 0xab1523c41a4429b63bc17c578a9b3a15e5986753d292bb82deb2a961654f4a6abe2fe2d23e55f54d8b3d41362bd9d0af2cc15723d8f0b08f20b64798157c50cc29615bd7716f0b49ea3655f62ce10b29de2a6bf8a9ade18b5345953d57c5f43cd651657442bea495727435a0cd26d4957d4d0c119a7a8ca1de5bc29a5f4f317d3855f73457ca6b229881c247b1e5bd13))
(br 112
(k 6 9 0x1b2292604c70cb8ae162638b097d5bc2b67c8b15fc6f09b16144c2dd63098b9a3755f1772c22c6beade3f8c08c0b9a194b785cb1e47855d7d0b0b1a7bc8f1632ce1776c56f604af)
(k 7 11 0x63c8f0c53bc788535810eeb5eb29ca2a618554d490c597a3169e8c5b4a2a6c6aca10a2cac6a9a7a8ad8b70c72b6b782faab8b2ab6df8b71772b6b78fe18e56c1ab5f55763c8f05587e07f0d6df8de5240d6df8b386b1bd572bd1304e97a0a997abe9e22be7985f45f5a72eeb18beabe1632becb8a994d605653bd31)))))))
(br 108
(br 174
(br 93
(k 7 11 0x33cb7861c9f0c52bc314db0bd9362dccf4dc2dc2b6c495f1795ec9b04c9671b430c4f8579323e9527f9ea1791861794ec9f61cb18579630579632649b5ec1fec396309d9163f833d6326d5f04ed8718e4f84f8af30cc50ac986a19e22de4dc5c805b26ece8fa15f61c6a57b5e49b3fce5)
(br 214
(br 112
(k 7 11 0xe55dcbd84e95b09d5dcc6b121795dc2f26757762433d7b58c1c156ca10952a616f58cc389ac585ecc9aee13a1664a9ca0a17342849561c1664e830dcd2842fc28cb32556367407d60cbcac6a498e2de2c66784a88b14e5f8b0953059aeeb78c616617e378b7916269ee1772ceb09370142ceaeee0828d83326c4ade16f22c1a42747b0cb2346f1341964682cd6f29c5bc8b18caf)
(k 7 10 0x3167a9ee03e972728f70bb9027aac602e5774ecf702e57f33d630f71772b63fd6f1cf0b926ebf85dcb9186b786e8e53fd632dd8909d95e19eb1833c61ac6163534609872bc8d09d9ca3d42de579e61ea3cd130af18cb75ec0f5675cf030e3e96e0dcff0b90c30dd6331d5f))
(br 137
(k 7 11 0xbbac606195e7898a0395775bc58da528c30c0cf382b7b2aa984e84c9ca0de695635dcc73846c4628458e538433c6295e1b619e5186795eb1836c61ade2fc30caf55c2eeb181723eaf259c57b0e55c2bc6284584c9ca70ade63b12059430d776ad6f28c2ce2c2ab8dfade7983cc8d33c26e7a81bcc53c4c32bc2de61858c9916e2ae33c690dd30d890e559459c264bf0c35bd7731d7b)
(k 7 13 0xb2ac60f75dcc52be1febd8798cf1ee276ab94e1a10af93edf9654ec4dca9ac64583167a8c59431ea5e4ff62416e36c26c6e946c4ac60cf624ca959276ab8b18cd030ec48fa5b85b95357cff03d82cc9513a284e530e2de254348378bf1ed636240c4b3ab7ac6a99c263833a5e47ab127f82b660d7f2de25d8958c4ed5718dc3))))
(br 188
(br 166
(k 7 11 0x57d8b0c50cb2643144d98662cf118b54c0c34dc2ae4d8c354d8115f03d58132e548e55a58b38431aaf8708b2ace56c1497f45d392af98e18732c2ca638bb57c2bcba8e51672be0e52ec9967c31d8b6254b0bf0c7294cb826ca52ec1ca5d932176618afb161cac0af67f8152395893fc7882fc539727b9570789861652ecff5ed3b)
(br 198
(br 94
(k 5 8 0x1e29d826c8994ae882be749fe4ec3fc9d8f729c618d21e23fc99)
(k 7 12 0x3d47083d4f136ac487a8c50f57142a6898bb6d5d11b50a13d42a6458b2d687a8e103dd53385ad61430c39852dab0a114b32d873fc9b9521ea2642debb9c2031d536d4e11d20a9916628d2e883d59762474415326cf562430ce10a59ea2cb5a09b3d4ca83dc8b744186329c232e295890f50c5294990bf09f29c6185386398670852b12265e905dc773122aeca8ca315fd2a42aebb8cbaa6153385ad6149d))
(k 7 13 0x1422c6af8685812925b8b197b16f163524b70b7ab60c73fd530b794259d4b385851132c21a944d3705a9ca7f81ea384b520418a7a8a53c434a70ac2c28d0862855dbf2ce708a5b0654c32eb39a1625852759d1531fd39a1431a43e83e88177475455675009a13fc54c54cc358c18e6189b89b16e315130d6ac29d85c88d0bb1f4618b502ec9b1f45a9ca0513423e9e67faca15e6942dc5bc4f98acb81ca7faca4ed7b614bd)))
(br 97
(br 195
(k 7 12 0x6289f2be0ff14d1bd9716f0ff0f915f3c46f65c370b0a7a2b6a694ab192e0bb94a6049f12f1feb182dd8932e50d6f28c6ac534ab92613755ca72de578498b70ad9424d8548b71970a6916c096357ce904598916357c9b3c40b32ce4a8de1855242bec0a9a509c26384f86295e2e425eb19d23e409f2845391a1752f4c50458be2c69789d93e4d9e212a29a509671672be1424d9e229a18eaf8a907d2dce93fcbb)
(br 202
(k 7 12 0xff0ff5d45d4c71592bc0de584a30c68c754c384b4ab6565bd0acb1a6ac614565bd31c9d0548f93342867c8c727450cbd5d40e1255592bd6f0b907aaa61eab7b7a18e578628584c5674314a1b1a4eaae0bb1f25e8cd0bd97a18b6b418a7cb3a4e862d7b0cf65ccd61416ed68a483149d3e4cd03c47d26c5487c98a5eaea2be2ca56410b2e2b252826d9d0a93a4bb0b796e16e7485099d385814f563)
(k 7 12 0x1811a467497ade25e5bc22634aaed58638a6aae4e88989b9612ecb78b2834976605572bc18eaf8e10a306f25c274c71672d21c26ccceb0a10b2e09765c31ccf14d4bc29a5b87c9c2ceb0216e0a95346925e5dac61975d45dc9b95e1fe15927c7faea1fe6089b95e5d83849d1762bd6f065c692b64f96f0b96ac0b098a7c8ac8a1614a692e31c9d1430bb594c10b79422de2945d98a50caf55da3)))
(br 90
(k 7 11 0x1650b2af614eafa960a12dc59c788e927d5b089a962dc55ca195e798c689313d2642a4a50ff2dccb02858715f52c37274ab65d8143584b7aae579e615f6741fec489dabe508c698a65b46050cff33d530cf56c5780b72759d19a4f4cb15315e67ac61435bc634cb16333d570f10f133c13627a508744dc97a4f4e956cff2ed95)
(br 83
(k 7 11 0x1963c47b85b8a517615f28454cb36042dc798db62cf516135a29431d8b0b0a7a2bea6b0270854d2f1572bc1c2a5ade898534b94ec2ec1535d5a90b72ca1762dd3d5dc7d0548a69c21c226c7d31d8b1650c7176af9427f81e2a49430598af9c2a998ec38ac85d4c757d7b0385890cf65c2d27098ea9870a860e12bc2f5755656f16f0a1ac2a487a85f9c2a9865d6f564f70b097a33404fb0e6698a0f13342c26293aceb0a16150d8d55d95)
(k 6 10 0x59ade639c2a9859d8956c0ff57d89058cff2a6cab0aa4857cff08d06396632d3d31a70ac21966045d93b0c516e89aca1e24ec32c2cec498b15f604c73842be4d8b39962be58c234658a159cbb3fd4d))))))
(br 123
(br 174
(br 93
(k 5 7 0x18911619a728628b914e6d85bcf519a2bc156ac9160c72aeac93b29cdd)
(br 214
(k 6 10 0x13b2e40f64e8b91ba2ce679ea0a32fc6389d13b2e4e102f4f533c384c70ad9de2767099a3e805e946b796733c669ea4ec8b0cd05c90a2744eccd384a7)
(br 71
(k 7 12 0x4f94637854c9d1525e9ea1ea55c1debba765c9b6062946304f533c2b622c9b0b30b322c53a86668668c516f6a45f8c593b1ab1ec4ec8d66c55d531570af0712b64e98a16629ccd15731c5faee7082a45a49d0bb96f2a4bd3d43bc5a4abade5c85c9ca0a31827a99e286668b78bb94931c3d4a6b1a2ce61cb7ad227617ebbaae70c0a1ea30e778e50f533c33c8b0db29dd9)
(k 7 11 0x314286ab9ba2ae58cb90db4ec1de2de3784f8a72e4db0c5172304cf3d4166166458ac94ea199a2ae4ec1463d58b27613a334638f62ae4ec8d66c55d5304693a3346389db5256d7738437431caf05a4b936cef0f533c4ec15eb39575648b0cd29c2e45dcabab22ee55cf50a358c5fc3d4dd19a5383753b1675648b18dd9))))
(br 188
(br 83
(k 6 9 0x5083158f4ec2dea59572a62a65e8ab854a9a5c9ea14d2a46149d14d08d2bc2a655d8526a4e98a1525f83e8778c9a5e5bc9d31ce1)
(k 7 10 0x2fa1575f4304528a69729d8548c14c463454854ceeb1a4e8b909d33a11e2758d2f4f536c0ab1462cc9d31418ac2859b1a29255d7d1573162aec0a9a63831ca510a10a5497e7085b814aa69ca14d31a628518b93bcf533c2b6558b70af2cc5f4316558b9534cf0a6ae655cc584e8ad9575358131c56cb789d8b359c4ec2349b55cbf3848b))
(br 83
(k 7 11 0xbb2863d49d9ba2862d2634ef055d815dc54d8b3d49d9b615228c29a2e44794629a488535692c24e98a09dad25b8398b72cc2745bc8f36c29a4898d1495a4ab3341732ad2f2de639c20a99524ec55c564f5276628ab83498a0a993aac97a5c80a16045dc8f54cef16f50ccd36c2e61495f4c6ad2a98335495841f24d455adeac863c5dd6f36d5738595)
(k 6 10 0x26c2caa696e18a6cc316b2b4a6241676354d04786d594bd13d29a5c9ea1f25dcc78be8c11724fa766d85b93b3742a6518c6891161274c51732ae17723d490a489eb0a4e89e858afaf681ca51a7a5f5cd1735358131ce1))))
(br 114
(br 174
(br 99
(k 7 12 0x26a0fa2be598e695307d664a13840fa708a13341534d5131c1334bd01b91311e3487b2bc07f8d2b187fabec481c2bcac66fc57cbb05dabec18c49872f6adaeea482ed77089adea9ae60b79c2c481c24eadeac8668898ad91e70aeeab86685f8ff19e6243fd5f26c16f58cb919a10230e57cbd8f22ecff2dc3fc2e41bac609328c8f3bd65)
(br 171
(k 5 8 0x4ecaf97a1722fc1425f85fcb917e51b867083f88f0cd25c5d9b619a2bccf)
(br 93
(k 6 11 0xbb99f16aaf87f85e55f22c2e5b114619e5ab121b605aa76af996c38a18a18cb15f1962bd9d2e6cf8a187f9da264a30cf1961fe45ad22d56f0bf1661fe6b4525890599fe3756533d7b)
(k 7 10 0x19a67cdb03789b6c4cb1fc44cb51531772345dda508993637432ccfb0e5dd891831de1892cabf99ebd8668668ff226d58b18c493544c3342f2559c2ce99609a99e89ae61bab2ade51833da5312312cf8bb8c4b3e5187096a1890ff50db11ad67c624a1ad2b78708ef02359d2cad6826cff44ccf5ecaf))))
(br 90
(br 99
(k 7 12 0x17924c528ef09926c09b52ca985085297aadb0209b15e13616b0209b52ca99a932a3e8b9594ff02f57905e4a11bcb98bd61d5307d1c4594a9936898b28408ba93a16e56b3a1367682f661d5f5953d4c40a1292c2aee6b4768625490ad8adb1254c730a15dd814f427a2bcab84229255c6f057c9352ca4b4e2ae54d735f4e1)
(k 7 12 0x15e165604988be9c22a61535bd350568a12044c58917d3854b08d1312f4b15e40a997a2a6b19576e456caba6a5187f9762ae57b2a6784d8a50ab152046af219ea5aa69aa261da2de54d9d1532be9ea622be58c1895e4595975f5574eccb))
(br 118
(br 99
(br 112
(k 6 8 0xab9735342c465c58c8f53458c2de529962ce49a7ac085cca493a2e6524b115b0b157cb39575357915f2ce5cc2beb18a9aee65813a598a50932c55f52426cb78db17958c5bd7755d7d)
(k 7 11 0x1575e4598ef0b295723c599360fa5f42945f8a9936bc8b3859926c08b184db3a0691f45f85dd5f26d790294b157cb35241fc1f4519de0a597abb81f4bd61c9b594ff0312bc94a197604b95342c62fcb9594594528e214d2ca5c9de05cb12a686bcbd98757cabaca4da6219e166196162598fe1652049b57c26c33ca33bccd))
(br 171
(k 6 10 0x1312e47f01bd792b65c91e5186692e08f0beaee3f9725d89893507f0b78fe5c85197e7082eebe9656749887094d0b95957957ccb0c09c22a61365bd654c4cf)
(k 7 11 0x302678be9960cb52c9708d0ff30e56cb19365d83345c9960cd57cdb05c996cf836d5f2de1490b122c5258757d630cb1b65bc16217d535af32aafac6d89763f813667a9611a04daca7f99e5daf616552c09a99e7f97a2f26c4cb2b60ff50d655bc09354ccb15333c29a70b4a19616554ccf65c33c1fe679261c265b121de33d7b58ca3)))
(br 188
(br 76
(k 7 9 0xb92ec7f05c976ab82e47f28cdb14d16316367c7f11307091ace858d535f4a69462be0af5f4e155ccb1852263fc3fc4e9cd18130e14ac295ace82ecad13544c26c4d553187524ff0ce93a734524285571b4e15f42be69cb12a662c898ff534c7)
(br 101
(k 6 9 0x2a6af97a0a9a9a5955f06394ac4a620ab93abe8f14ec16f54d350af2951314b33a2b42a66749d15ac28c091353458c13ac48d22e63d9535f4e1)
(k 7 11 0x28c7784d8b715314d2bc32aafa9213554ca6b0230259c30e5b85d97aafaca7f8528ad96218161cb7aa626d1305b8af97ab282ac498bb6fc3bc5bb2ea6a6233a29255d7d1570ab942498b995765c2c55b534e131c2942ca51942069284294294b11b57d0bb2ce5ed4d15307d23418eb28a1afa34833aaf94337a349812c4bd054c63aca5e817631d5f2cebd957535310675d104694240a9a1422c57d384cf)))
(k 7 9 0x5182e4bb1fcdb05c97615e1fd9f0e11656bc44c2bce12845994615f1fc57aae6587785954d2dc624ab96526c26d1314b15e5341de9e8afa9ac082845dcb357d493fc1ed177735814f454c588af9857342a6c09492ae36afa2c62a6be9890d7ac657c62d736054d384c7)))))
(br 103
(br 177
(k 7 12 0x312a9b0a2a655d7d0668668dac28234b15254d0c514917b1dec299a0bb1f446823ca33bc13663abe17528c5798a5e819754ca33bc628b091a5ab2a18e2342aebe9751492aebd98926c17a5198a768a48af8afaa65e85a8c19532f5850af9896ac146d5aa6186abafabc83344dabe0be8f22ed7b04d98eaf98654c15e4d8c76255d)
(br 172
(k 6 9 0x2bcbd5bcab80bd5bd7528c65c6391608d294af29c5cc5cd7b0af0bb71c624638af176ce9735bc2bc6242ed8d0c35bcc155d5d)
(br 152
(k 6 9 0x57cb7857aae0cc85ab56af97b06097ab7afa76831d532aeca8b386ac284b55f42f57557c57d7b0c4a960a33fc31cc354d6f18d55d79)
(k 7 12 0xb398b05d814245b3e65822d9f674a4abebca960ae982186ba97a0afb32458caaeaa48ae9672bd7b19517626a2f2a198f2bc26a2ec870af2cc57d79054ca313430ca5176d58a98bb15ec797a14657ccf8578bb654cb5bc55c1896356f0305351365d8c6ade2be0c12ed8955d9f0af62d5d0c4a960c115e55c9b157634a5b3e0b7916a5b16bc81165d5530c356c5d8af5bc2bd57654f5))))
(br 102
(k 7 11 0x4f9961995f4bab2e17630c63af60baaee2c64589732c17a55c9730c23461827c7f0b926c18aae91a659762622eabb84dac663abe05d97a61a8617a2d45dc4faba1626389b05896a65865c8f14315b2b2cb88f5bc29cb795e2e61420a761d97524c730cef)
(k 7 12 0xc51f47f8b904f8c544c2f42f4514c4b50bd0931870ad942b1a920f2b99de4d40bb1f56309897761c57d635242c6afaae4d9860fa16f6bc599674d432a3f96f16f31ca5abe06292e61817a3798a5cac615f1fcb183f88155d3b0a698a0c553452c2ec33211c62a963fb3e04da5e5d96a30e58cc75f55f4c4cb)))))))
(br 105
(br 187
(br 103
(k 6 8 0xca8ad85f54b594a6af217d58c35ed097d26a0cbb36ce8cdb16acadeae8665cf3be0a9156ae8a614d73c564c70dd66411e4a8c70f52ad8b52c3326396158d41)
(br 95
(k 6 10 0x7f2b639e17d2cce55bc2c637a820fe10a10cad87f3847c93218a062b82b29355bca70e78beb563f9330b091ead96e2b21e2a4823d5936415b564f12f4c3)
(br 183
(k 7 12 0x2f27aab62925745757d31eb284f58108f06117c0956745f064dc8812f40ded19960bd6743d58b575590b307573c2ac5f4b339466cc5861dc15949a93230e292e095926a539b629217d55c5f46da92b28538c72ba2ba2b668d910bd5f46f19b0f51b22f58b18b5741d47c93568c8f564c3)
(k 7 10 0x32658c3162b2cca6658dcf18b1c11996ccc5ab258c31accab6db831accab6c38998a716572c5f4265656cc08130ab294d29cdb0d9afa62c5f56507cb1668d5930d5704ccb773c2b6618e755c2b62b6b196e0cb5342b2a0a965598e0e608155c56ddf0e64d8ac8ac98e2b2be850567584b702b2cca82a58cc8a6afa999561616ac2fab38c505e9363157926457437599504db1fd7f))))
(br 199
(br 103
(k 6 8 0x1bc9aade0b9ade56d6506c94eacb2a19156c39eadaca535790fb8514f573cdb95639e2bd670cba8a28a16ad68bd145534b958d41)
(br 109
(k 7 10 0x6c82ec8f55c17647a8a5e430eb78c397955ca70514b091ead80ccc285e91247aae056899515c1312b798617d55c68cb7986ac82248f3460214a723c5faaebca9a30e30eb08c6b320b086764c514b0b0e47ace15b694c4ac63161b22f5614fd41)
(br 97
(br 183
(k 6 11 0x1ab1dcaf0dd584a485eab60ccb3a3842bce92543042bc9d3e41f2644beba66e4bd1971690644d5b90af3a5a30f11613659556425415ecb9f20e91bd490b92faab87499556565)
(k 7 11 0x15ea298b53418b27413a6e95657ab205eaf226a0e9514b0acac391e1593645e97ead83747495e56c6642f2478bc95ea2a820b4b3a635cf0665732ac332ce97d62caf564356332adaca33aa0811a9aa8a57b0eb383e44a8c597e2e86f4c0afa15ec5854a8a3785c82ced9a8a584b497d05f5ab1ac0f961d452c2ad8a71bc8f5941f2c59670f91e2275950a2aca5a5a356557))
(k 6 10 0x9b55c2f29984cde719c29a4d5796dc2c2b2b0e0adaca1b36454161d6718716e62417d7ecc4a6631ac605ab9637659db35946cd5955c8f0b3b3632e2b22c659d452fa998a718c18aac9672acaf))))
(br 205
(br 103
(k 6 9 0x1612b239e28a638bc8a6a08a0a9608f29abc818e30d4d2b2bdaba0d2afec9a82b386d97d0d90e579c172429ea30c5cc2f59d0b28693d4a706c8bd09531cf530d5d5656f)
(k 7 14 0xbcaca09a96a102ae8568d6dface0b0ab6534ac9322fa296156ada6a5a861c359ab59caf5fc50416e2985e45e5bf64c4d587264186bc97ebf8308c99872656716515b61c5385cdbf18b18a538ccab6a0a7e13d3d43d44caba0f570474d8930c03155d6fcd38ae93211e619ea37e69dbb7045758959411edf88714e28a6fc2448730d355bcdb))
(k 7 9 0x35956b2829c810c35655714111e2ca564ab59c2b2b39576bc6782ad6501fdad6ad412b22fa77cacaae2ae2d4595790e18ab64d4156d7f016a55a82db812d411860c356d870b915667afe0d916f5156514d5e4173564514c3acab794e1c132a292515655bcc336da7))))
(br 108
(br 112
(br 174
(k 7 12 0x60d6331c9f9b63065b85dd3327e0a35dd633fc342bb82c6639b6c584fc31d832ee6dade0bf5bc0a31f4b931c9f9feb285fd3718a2c63369fb160cf5bc2ce5c9fe3f82de509ca0cf1fe5bd77306b1830d6f2759d13f3062debb85bc9d30c58ccf0679722fcff255592760bf5bc6f4b18ce8bf61cc7029c5b61cb18eb36c0b33956f19d3126a56356553)
(br 198
(k 6 9 0x63d533ac186a9ade1865e5571532962a6abb560c328c31c670ab94b2344ec3fd533348b61c5645958716a17ea0a7e05648f30c30ca355c39d4b1414fc25e6182dd692c230a2559d1855cd4131c9d)
(br 158
(k 6 11 0x2b616f2b6ce98b58431eb78b196f614142146c78db5bc2d56360465431ed3b3a1d6d9ac2a9858c9f85f8b768cb518605b8fa234a112a14631cc318f26430cb561d650459860c72743945997e1632fcff4cd59)
(k 7 9 0xeb0c314e1865a9161872544585a9ca5182dc7f96a0b74fca705f9fe2b65b916668728478c51418944907f85faa65a9021861b159469cd9aa65aac20b798e0c73fd4b54c1cea5a8218e18eca839d4b504505596749d0c394e2d46193b0a70ff2d56533585))))
(br 98
(br 174
(k 7 12 0xcd93b2a627e26e738c30578933cc73aca15e4fc408930c362d3b6842fc9b85bd652762fe2eeb7aa6c49b613f0af27e1ea824ec2eea0a6e5b8b79a12fe70427ecdb52172704bf85cb0ae486399b0bbb825fd370ca11a5c9820bba6ee8827e5e9e62c6738c33c59d13706fd774dcbf6942eec596f5ec39c58c6f2de3164dcb795e0b73cd3f65d59)
(br 198
(k 7 10 0x31e6cd5309794a0a554cbd6242a6b4863d5359417aac82eadcaa6b9b2a0b7b2e08b2f58954d7929c176ad85796f56423c5644b93a17e23c8b09b995564af55cc308d1262dcb516514b54c5e4638459e254d5b0a5aea18b2feba96931265d3f56541)
(br 178
(k 6 12 0x5a80af55d3730cdd0b715330ccd0244b90c49814dcb7bda1817b46d0458ac8aa9bb4a102245757346943b27b4e090224575674102d588d09baae08b61d5329c08b4dd571595bcc36f4bd)
(k 7 12 0xa363c6f46ccc4b3abcaa619569c65454cca91a2a66549d6746ea821bf13f62c4cd9708d6949d16334a0c325458d972b61ce9993a1572664fcb193ace82ee9b9a74cdbd2f426e2fd332826eab216f5e439c3e46e8ce97ab1a8218b504382a0b0a3e43e4dd016e3e5cd17f27eceb2ea08738c34ccbd56437452db354d75))))
(br 91
(br 196
(k 7 11 0x1e6058caf1f55d3742ba9d8b1a82548c39592ba4fc1eace97956c4fd670dd58c8b04ccbd56422c08b5e4bd69d5b07d0c162d5d2e42eeae89e8c397a2c6aeaca27e2bab1ab29b8ae9a518758c504284b2941574f5027eae8fa2f5653ccc7)
(br 203
(k 7 10 0x56c37415e998c5a7eae859cb90b3b0a7f8c3a8aad82bd8f18314563d752bab1a8230e56c61c5793f5753b07fb0e0c73fc3ad2f22c1372ed8709ba9219b59c9da8abd95e1371febb857b1e1fe56cc3b06b182d44582f4e92ecff058cff574c74fd6509993a4f416363d451334dcf904cc9d3a427e4e966c283fd330c70675753a459a6e33ac5a825e8304e919d59c5cc58d774dc2cc28437450b9229846982c583fd671635fd4557559)
(br 189
(k 7 13 0x30e4fd9d2d2a48bcab6030cbb61c550b39fe63c30c27a6b5b32046ccb9a9256d2f22c13d35a574810b53e54505e46b1d21a94f4a14dd492bc65431c3cd6132ac3a7eb283fc8b18229230eae95e4fd3b19516731e998b187f982316bb97f57559)
(k 7 11 0x2ba05e9065789b897275410ada8215b22d650aeace56c59d2f0aea8a9d85e8575672b64585e95eb2976c3859c8b0504b959caf3ac57431e4586393aad8b385f93a31eba8af5653319517956c2746b4674bd5d42664e983575410c787faee5e8f90ce97aa08bbabaac8a481fe45ba22e4bd0c3b065dd5d59563))))
(br 84
(br 196
(k 7 11 0xff1865e55b07fab61bab185dc2e4db4dc33ab19feaea820c3af64fd5d04fcff574b94ec3fc31e51aae2ba6385518f0d79feb78c7aae31e52cab87faded587f957296c39161792349e8ababa7286e87fababa822c0b91bca136d5d58d53)
(k 7 12 0x5bd5b058cff61c08d19aceaf208b5e58d744186b78a5b562964e8ae9ca2dec3b8a16f5e4498abb661d6c7839463ade18eb19fecaaa61fe4fc0e75157955d3b06188d067b3a6ead22b6c2851567032cdd3fd635d456d8d09f8b1aee362645953fc5dc33c79b165142c6bb8ceace7fb42aea822921fe2ea6197956c1795155701ce578dea2839d873fd5d4ed7b))
(br 189
(br 77
(k 7 11 0x27eb09630bf1ce5e55b0d392f51430d3705997a5c8618571794dc1165e972c782e4e719e4086e8a593f2340cab263eb3a296748a5af25e9feb280ff2bd455945e5610af0e92f21325d9feae8618bd31e2ba408bc94aaba761864cc17eab97f57559)
(br 172
(k 5 8 0x65c09565caf654c306e93d30d330ff1ce30c5dc3fc2bdcf13b395ff17c66c275cf0cf1fe72b2e58d5d)
(k 7 12 0x316b098d1632f2655450cf0489a94dc2fc61a8a17a5c815e5399e39c816841e630d450bd2e415c9b8b917439c8163c2f41e6c3837ec3a96bc94e0bb0be30ed8a961e6a295b2d42ec5bca295eae82ce4a9492bcc33fd6505e47f14e1865da8a16533549073862d871bcaf0cb074a92196cbb0e2ecff57406197a5c85fa8a0bf574816845298f55d3b)))
(br 188
(k 5 9 0x1cab298d0998c769cab96306dbe655d531a726e0fade99d594bd13b02c6fdafe6d8ff54d5d)
(br 89
(k 5 7 0x5d55918558c4dd652f418f1b6c3aca9e8565770bbab27882856354d5d)
(br 80
(k 5 7 0xa99412ca6e98d1590db1862d5654f45645dd370b1ab21635fcdb54d5d)
(k 7 12 0x5e96514957459430eb2a6e54c63a7a08b1862ec3982f499125370b2b52095595bf3fc2f4f10348751264a8a531c08b3fca98dfab2ae86388b08b18e04961cff6fc7caca3eb3a27a2b64f45b0998f156ca989e8e2c785953d0bbabac2a6e1654f42b23687d574f50bba7a2eeae8639531652baa48aeb0a388ae8aeaee2bab2a6ed783fc58d372342089b9692c62685a55d0f95947d6748f)))))))))
(br 120
(br 98
(br 115
(br 94
(k 6 8 0xbeaae5d42b2ab93a58c970ad97e1731676f5594cc2fd6318552c8b05f55d4ec58d411410ab1636755d564af)
(k 7 12 0x29a5742b275b1e478bf0505676144ed5d2bc31ea682758d1592a6beb3215b5042fca596354c266c7ab2057acecf9592c6a6b0a2a6ae9162b22b2ae857aae17f5054b02cec295d2745759950418f5a49d0c117eae8274b9665594cc9f0a98acb3212f05a6fc4391614b32ea0899899b2eac95a2b246b0ace8a983ad5365cbd8a9855d532b2cb97b6157d1572fe1575649d95e15e5657b57481))
(k 5 10 0xfe0fe5e92f0acade4bc579e6658a692f0ae8811a43e97a0a30a992f22cab15927cbd12f24d7315355ce9))
(k 6 11 0x4597a142ac8a592616322ce70aba76296738ab0ff0ff54cc73940ab9867498e14d35e29abc84f9830ae2ae3f94273852ce7394cb0e5334276284538eb334654a493b0409d63954d0b18ae982738e5564cb2357b))
(br 114
(br 154
(br 174
(k 7 10 0x2664ec2a65e82f2b7aa6658999ced58665c12f2322068579284cf1f5fd1530e90db5bd9b05097e33d777341cecd8b7aa619ebb9bab98ad9af0ff66c1425fae61fe33c4ec7f95eb38bb9332f6bf828a6d9762b617f2842fe4e8a2af2dfaa663b0e0db66c3ad832ee0a17ac33c6584e98e0bd21ceb6fd535bd9d)
(br 153
(k 5 9 0x62469162a498ead95916f0c756c0b7ab6a497331c5bccb5dcab0b987faeeac82f4af59ce7)
(br 188
(k 7 11 0x32a6a57554c6555b065ade196a5863ab6d686555b0eb18ea9854c54ccb22c4d07d7341f431dad0639162693a16f54c6d82cd4b14e6791ace8654196518c736217a75aeeb79610cea8a35640e6b59d52d675f456c196ce88b59d4d)
(k 7 10 0xa132d6f0b788132d61031c5e8e699d32d6f54c33c0fa5e98ead85bd450ce9735bd5305cccdb3ab7ab253b2a097953584cb15b36c67459d8102f59d59d7d17d0b36756131c2c2296b39961fe2929781365e9fe17a5584e926a998e5a8166b798e1536756129d87))))
(br 112
(br 174
(k 7 11 0x5dc2eeb9b160cf2557d1771ce7f82e433c815dc3357d0214b93ac1342144a972334c736c0c39266397218e5a9feb289fa7618e17331cdb17930a0c719e5197365d7d54c09a15633c7d31c2544f4ce88b134092ce91a5f8156b79964e81a92556531c6584782553d284bf2e559)
(br 153
(k 4 6 0xe70b19692fc639fe1961fe08b284e72fd59)
(br 188
(k 6 10 0x65b5a4e8cd07595776cb9833cb517319633c7d62418e33ca32e6cbafa4ec16a5f833c5f96a19e3eafa1fe1fe5399ab283fcc70a99d60ff5dd4b0bf55ca718f22d4d)
(k 7 10 0x4991e1654f4be94209354cc70abaa6157675590b7b2e2ae5bd595f43acab82fceb27e316675572b44fc234509b666aca0cf18e6b55306795ab297d2d595024d5325e6381fe9e97d13d4bc25ed097d594c709798e2ae3f9964c8b093b14b0b0a7a5f4c754c27e5f8a59960508950b41427f8fa9e8cd31d6529d87))))
(br 84
(k 6 8 0x5e8bb19a16f4bc294c7aa6658538a6af2574cf0b195b654c38738cf53439c14aa29969daf61570ff5753b18b0cf3fd4d13d32a61c2ea5e8aba9abc87f85bceb36d5d54d89)
(k 7 10 0x1790b957455d3b0b918e0c74fca59feb28998bb8ab97f6645fd7d5755918f18f6ac5fcc7ac652c63c31d7f55c049972658db55c5fc1655e4bd3fcc761d53056d6514a264c7055cbf32ce705dd37574cf05f8bb15e65a760ff5740fa284538bf3fccd05286f58414aa2a5e09d9425f92f1672f2b09ce6581feb296a29abc8cd8cd9fe53451559574cf2357b))))
(br 117
(br 160
(br 112
(k 6 8 0x15d594b990a16622cc508b17908b0db5948f21458c574b916354ca12fc2dc14d60d3f36c2c65b86e9b6b298e15a31c58c3687958431ed596354ccb)
(br 196
(k 6 10 0x1630bd2e42c65faa614d15a13f2b446922167244664a11b4c5031cd1afe5d5630b1a6e9f97a6d84bccc98e18f58d5332c22c3980925e8ac98a488b19529b82bc1632f59d26c6292227e2bca931cdd)
(k 7 12 0x2e4bd05e9653a4c719618d56406f60cbb96e29a7985fcad87aa9a9f9b6638ba98d054b1a152baa9a5c9530ccaee1b6b182f58d29a1fcad97216e17a6d98ed298a15363c5841ba2bac98cecc85eaeabb8ce8c2865b5645831e5cb425e44bc36c65bce1bad9b56ba86587992f31caf59d35)))
(br 174
(k 7 10 0x27ea682dd3f17d2bd6516f13f53427e5baca132ac8ac8b7aca3045bca736c15e56d7f0af59ce766c6745c97d26a16f16f754f516f5cc4fc2e64fb323123cd6f6755905bd897d42e69f98b2dece95b595831350ac97e2fe5b8db58c32ebf99f0db5bd7516f04cc991336fcbf1975fcb7ab260aee060b2eab8d595737e5f8c4858c609325f5975fc32c2fcb19c215262437e65a6a79812ee9985624db5bd53)
(br 188
(br 166
(k 6 9 0x5b8629320335b323d8f29c31431ea99961973cccd12f15225ecb9890b9aa670b7a458638c68738da6295e1d233426e458a731575)
(k 7 12 0xcb19a52431c66ab617d514b0831cbd56d350296628dabe86d8c52f42dc538ad8f322ccd5944d42d4e1070b32634665bd16f29c384b531431c0fecc98a3e8658204b196a628c10c10bf1c2126126de827c936accb22d8d23431c16a614cb1b61162e4638db26d8905bc8b1b631d750539962de639829a825e658e722c17332c8b2a4c52f414a25e62b2e13e29c17e55c9f22ce133553))
(br 153
(k 6 9 0xa93140b997e31e57a6e0bd2bcb9315590be94559d350bb95b039cb963d63534163182bb97e0cb1ba0ddcf36e2bd8f564b7)
(k 7 11 0xe15849a8628810c51c2be8628e163c1373344bcc7524a296eb286698926a031c6f32cb10bf39cc50cd0cd6ac2fccc91617eb19c2a98385610cd0a516e63ab618a1c239c810e163c19a9b9452b617326e584cd4fcb759418aada6a19a0875bccb0669c23145ccb7916cc86598918aba8cb97d58d5302b4e10b72d466aca0db2f470ab20cd63c0bf55cdbb1e5bc8b16f5d55329d95)))))
(k 4 5 0xc31fecb8618619febd82dc5f9863fce1))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x20040d00000000000000000000000000000000, 0x105d201200000000000000000000000000000000) :=
  (br 172
(br 174
(br 184
(br 182
(k 5 8 0x1bd3141866a81b26a8f12bc2ae99986468c588f9661aa9f9130c70c7354af214c1)
(br 188
(k 6 9 0x234534d5192135234c1057b7a37ab18a597a3e8468c117a644d4864866ca59353048d1942f47d7941d266d772fe326535730a997d52c5f54d55cc5)
(br 200
(k 7 10 0x474a394d1b214727e469821aa30cc90c119217b2be6091a2f416326a469823246579428435462cea9827382345798288a7a0de9d2325991b20cc9168988f8235bd4d4af046a8a619826e837acc861992364e90176deaf61bd384c73654d06cbaa8884d4af23a157514c330495)
(br 158
(k 6 10 0x468e10c30c3304e90d0b160c130da709f90ebf8af84d58b3366557f754e702859706a8e12845eb16e4830cbd65457d994440e1284e907395e30cc11971661668886087094274b365a581)
(k 7 11 0x374cd8c118e54c514e48a293f365950a58c572457c748c53057d11f0c575413f6bccd9b2ca8baafa0ca06090e325e517d714dd0af8652fa5098ac0b161823243e82bcbd18213579c87135324dd14d302654be98ab98a399717b6bce08e097b37e65c655d539c32e8e852da32bc5bcc347c684a383ca8e8b195e26a61b5e14d3156917b5f51f62c2ee1c2d397f52c3546e8c112aa283649517d3154d5cda9)))))
(br 96
(br 97
(br 153
(k 6 9 0x778b98cb13e2bd9f0af5dc28667c7893e1aa5783549d3bd570d326a2d6a182d674a8655d91034c9511a74ae68f8698f105b92a1b2469d23bd6f)
(k 7 12 0xa31b2a187783253b57c514d314531d7b09b0779164e8509920bb57c2bc2555f2353b022c9d3bd450dd0cdaa61baa28f121c6486e93a9a85ec518438dd22dd9067916cb85d55f2ed4355c1bf70c3a48b55c44437e21c64b22aba7a1972dc19b645572e69a88f9a62ca5ccef5156f01362e446b4e5dabe2f6644afa7a23e57d431993425e45fda90cbb4ec897d0698ef69d7351563))
(br 87
(br 119
(k 3 3 0xc71960992acd5)
(br 182
(k 6 8 0x326c18c5aee0e74449d8b798b55d9b16b1474445bc8fbc62d651dc709fb1a9d833d6f1e211a6aaaec882864689dbce438c913b2cd73)
(k 7 13 0x4fcc69c328a0e74cd9b060d932fe5ad992de515911475f432c7b8354dd13f4741b2cc91a4f98a15733c55d3d0599e69f8b18bcaae9d8798e70f74ec9e96e07b99b2353b29662b121ce12a3023284489918a1d4ab05dcab1a44f98e6e87397a0ab9d2678559ce46a6a04f9566e8a389d98327cd50e53dc2e4234f114b1766a8ab33d43)))
(br 92
(br 78
(k 6 10 0x27c59c7788b1262dcd3055c8d3bc27c2886918e2762de79b8623e2761ee8f8ee24545028daf65c1ee3a93b68c4ecb3b42ab8de08f98a2dc9f0c50195c13cc453dc55cef264db)
(br 70
(k 6 8 0xde2f65cc8b33c0a2b28594692ac34c2cc6f36c22ccf3a41a936c993dc34c19650ae6286286bd8c88509791bc45a8ab2836d7955cef)
(k 7 11 0x2545dca990a2224ec21d573542cc2cd9b0d21571544ec59b126a87a0b71d454c54c4c8aa1b613e1b622b761b633d63028c6f36cb36249516d0a18aab286a56d54c850bb8a11323483bc5089932c7baa606c88a4a8910f32649f3144d15f29650c4fcb2b760c53546990e1b6354b30d53dc0d351ca586f0cf22c95033c39254853a51d)))
(br 137
(k 7 10 0x7391a1ce7288a1ca14710e5f9ce3087396728e2fc3cd3f0f35bc14755ca59ce14739cd357c8b0cb0c736c31cd909f1366a82acc716f32ce504d9aa34cf105b89f5fc5f8ab94b57ce72642de6c8f10d539433c55d5f39ca7)
(br 142
(k 7 12 0x14b28a4d8a59572e66a84d869b3e09d314b2818acb90eb9a965144fcab84d9a6a19e609d34c33c69a8632e2be62c8f52c0a2a3e55cdb3fa4e85b8870d926cb3034c73254c91bc1566984d98e28a67916748558d506aaae4389109118b2ac2fe629aa9f86a97d15762c48a8e05991abd8d3514e7)
(k 7 11 0x1a49d0f11de7948d0779e52344d06bda117f645570a9966275814f410e58ccf15723e6d8d925450c798459d26e89f8cb0bf06aad69f9e60abb5e6d817eabaf258c3559b2fa4c86a94e7b89f8e91570ab4fc16522c8b91a5d9ce17e4fcf32453b))))))
(br 162
(br 106
(br 110
(k 6 9 0xa483c932342316332bfb9a0e92759105790e18e34dbb0a11d24eb8270822caf09d31c23e4e9a618e1365ac292cc9693a49d2dd9706189f2bc5da861690f22c64897631d7b)
(br 158
(k 6 9 0x17f17b684376ab93b634cc8b797f1a9382bd855d7b684cc8bd82445d3a2fe855c8d7358d66c08d2e5c53426656916f2fe0f713aab93b5ed91)
(k 7 13 0x17f6641de578d33aa5944c8a15f43bc14d65d435f459d7b1651723bc47d972f6bfb521b265cbd8e297d50c44c1de57a9a1160c25791a5087b8ef0d9844b95e4197784ca84cb32e08be8508f08488e2cabda392a6b5213237aa6af2fe8bf98b0df9a765c37e3c25cda765c2decbb36d4af205fde12845cb2e11f5fcbd9436a43362cacbbc2e0afa2ee0cf5ed8b03dc4899e1663bc8d0ef2e58b6bc5e41ee67af6cdb420f716ecb8b99de50d997347d)))
(br 92
(k 7 11 0xd33cc5e44e88d384ec834d790cf234352ee84f8eb234d9046b9a05993ac08deb224a9c2a68234d30c0b9a2549e89ec22709320cb8b9a6acc89ab522864d470b22268eea3a067a860d922cd34741549a8605cd3844d2144fc2c65d8af33c7043f8e096e6c8cc85793f2dc30cbd9653bcc70ab12e2e6179705811cc36430d815ecb29a63e85ecc70a9b026982e6c098e34ce1274e9)
(br 108
(k 7 12 0x4687095e4fc4fc8513f1636bc2c6d79ba5ec30d433a41c2268c885eda11972865ed917348d1791f54d0bf0409365981a6679661c2638bf1c419e30c30d9734c15e4fda90c3072c8a86748d485edf911a17b6f4e69c2c8a9a4a8a182cdf334c2dc39cb34fc664c081c4dd0bcb9a3eb8274862cf99a632e2fe70a7ef6811ae6b42a68708384b74fccc85b839cb34fc4f41bac593d704bd97e1e62dcb395e69b363320ea22cd352c302699995cc99)
(br 110
(k 7 12 0x2dc5f82ec79069224224e11531ceec90a0645972f6384ab0812dcc717e2ece905799631c50c70839d7b286ec90a0c335226a45976022ce160448b761562dc9d31ce92845941d65b84e9812bccb0e909d604734215c13841eec08915ec605352fc23e6984e858c7313a3c870922579860e110add8708e92741c2dd865ce0b8a38885070b8a1c27493ac089131c99)
(k 6 10 0x578cb0eb08b28cbf0559d263b9a268125cd27a468116618bf2bc0ba13d264748da215811226392a13d264181684c8b9a1124aa9a04ccaf5dca984aae655cc73a49d)))))
(br 85
(br 250
(br 106
(k 7 12 0x91704ef05e59b3225b8a488f0af284ef65c31a3c99950c12246b9a173664c48285bd5e41335cd9919552464c3c597342bcbfa0bab2e2e6a1b326841e218e249321e24e8a4922c4b9a3e82deb58c8b26cb9430492d2167444a4922c4a7a0e170c2489987098ecc8913741c23dc2487b90a5c8a488fa965cc990bb1e21c227caf2456d)
(br 100
(k 6 8 0x38431c57bca1e61a6748ca5b41c2e682bce9194312c0a7a4e83849d0e14fc3c430cf3165384d325418e708c31812bcdd)
(k 7 11 0x50caf03495e6386651315e6583dc490c72043dd531910a9a22c9ade18e734c8b3216f32c61824450b0227a2489e9326393a708a194b04912252c18e12599115bb0911c40c764ce119119164cbaa6a50ca10709221c26458118154cb78384e913237e50cb9b9a070a6674b22cc93a6e86786459934c3026644694d0a98fa429a608d214af3842a65cc9d96536c54c579732ca6984f44d1791f4cb3940fa2bc2351f34c47ccf0698fa234cb3c4b9)))
(br 228
(k 7 12 0x30c698f30a5a3a2965c9ee1a63cc1aab59ee0d315e62852cc53bc2bc5ad893951767c18634ce708e8a59726d8dd17b18e6a9ee0d32f42bcc50d314b314ef0af39517183072a76bd8664c4b5e66d6b43d97035e57a662da7bb0633e15e99b160e123a698f75ed470a496d60c0e19336149eb16c48222c5b12cdad69f84cd5309e8c0946292e79321c242b4e0e54cc3854b1495acd5072a664f4a5b1221e4cc8f98104eb32a4aea2e619f5cd7d53577)
(br 272
(br 180
(k 5 8 0x1d933227ad08b28d53422f6ca82a6ee9d2b58bea9ad483757d0d0b165f54d03897a3ca77581625c1)
(br 185
(k 6 9 0x32450c717059506ab42193088f204a9d2354bab522eed09e214d34d8108eb4e50c3826a4dd069b4ee69d21c2324638a1a666a8508b95d599)
(br 190
(k 6 12 0x728f72ea1852eae099509d9db23c738c6b2ed382bc998f747cb7b4634634ea1843dc30c5635971e5e10af17b39c5ed3b3c451c2f64cd472cee0b0216750d99)
(br 165
(k 5 7 0x5e45e4b68d3acac581e5a71e2bd8cc89f8d08beea857a1ec18ea9651a752577)
(k 7 15 0x1890276cbb866ec27511625c532a30ae0816f192e6b2e878b3a6616f735c31891335d43069fb86c28c2b2a16f7358d78444418559cb5b866a8c6ade31a3955318d0d5685f90e1b2e7042eacb8bab16d483844ed9726ad3943635e11e430a5c89f94762d8117b2261ce29abb95e2a65c8698a4aea619e20c0b9ab58bb8c2ad650cd50dd1d122630ca11cd30a5c83a250a3e604c55d43dae081c24ea1e4edcd62599)))))
(br 239
(br 87
(k 7 12 0x22e14365c322b296d4fd83023e659e21aa3259943c43d9f032549316c49433362dac8a7eb58a18738f34fc7b9330c1a7e50d9359c3dc664bea661e262ce396519f19f3c54952d770c499966cc88b585b9e69f82d6639de0c73bd9b5256f)
(k 7 11 0x6a8b698a898b90a196b43cb798627e2da16f32c67a6a898594cb2e43bc5f843ca133c2da878bc946659c27282dc629d227e7789f9650b75251309fb061aab584fd832d65dd812ca70847d6b2de6198e0c50c53a477a3a2e433d1316b2ee619761833948e84f58113b3546797231215324d810a30812dd3b384f7))
(br 97
(k 5 7 0x2de9986aa1e0ef43cbb0ef13619c3848b0e1274c708f90f65c43ca99335dcd3)
(br 112
(k 6 11 0x214cb08d2fc5bc8793a132534b904eda92f25b4c2a1e22cd506ab2654cb289d96b5ccf7044442972678b59432a6878b5a7e698a98192ccaeeb985ccbeaeec08cb93f594c7)
(br 92
(k 6 12 0x1f4930bc8fa8f8594b9b322cab49812144fcf305eaca14d5dd730f27789f89919e2ee698ef2ec17718aba99e11f5dc47d5334cf10c517633c534b996534c1a64ed0f14d5a4d53dc1366a834d776045dd731c1594e5)
(k 7 11 0xb71ba1766d85ecc99ee4d8698bb18e09d12a698f73241ce429751aa5e8738a6aee14d2868f8a69435ccc08e60fe1a6b487494643864cbe9a631c9b3151d08789f96e1962664fc9f315971671735dcb7a6a1671326a8c55b513))))))))
(br 74
(br 228
(br 169
(k 6 9 0xeb0c6bb24283bd850bfb1a1b2cc855ce1615ed0e5764990cc8cbb0a70a220e117f3ac69b9a11f68c4edaf61589)
(k 7 11 0x31a27e4f58914960423ec48c68d7b129e9a92e42642fe9e98562430a70a2223e19218659847d7f2e6f69321c28889eb1263b321fd332342d48615771c5c52220dd1c2325cd049192385856246a4ec8764493024c809a70b321c2c2a2209daf617e70b0a0eb1cc34d7b1c2e6b125c83946259952c1c25ba7e38a16ec48c49994453d31d8b06dd8b62458dd5066573715a908fb1251c6253b6157d))
(br 250
(br 200
(k 6 11 0x384604c9078cd96ec6054713519f0d96dd892443aa6c9816bcb914d0b74fcc705cdbd39a5c85fd812ca638708c705fcd9234b94459906048b66c2bc488b913b325893c457ccb82bd3f6256f)
(k 7 15 0x39ecf99737a0e162da105bafe3424ec52d6509d1b2244e162d8903a5651c2c58a5afec6888989008d1baafb76312d7bd2c597f1435cc7309fafe4f8bf89db122e628ebfa2270b323421d92658d0bfb5e222b78e29cd62d894f46ec598c90d7b12b783259909f122325893c549))
(br 239
(br 200
(k 6 11 0x26ac5815e638f31ce9f86485c9869d85ba8e74818e598c338415e3853f0e14edaf0b951c4ed7b4442c69d8d798b4f417a3845b92238638645b5e9fb121b227e63869ce89a97958b1e15f54d)
(br 212
(k 5 8 0x17b2861e21893c4a9baa7384fca19d214b3658959462417e78af619965d7d4ec3121e2bdb5e50d49)
(k 7 13 0x1af55dc56342143c49968426488b32199774de86bcd9222e29d906cb8af8b1219e54c57d7d1431110c9625af4f40e123c604b32263026247d6bc624a98ccafaa1b2e17b6bc3c468ce795e296b1831ce14fd890d3ac61ce9fb1a2862762e49e8b295ee7839ce14fda104ed893859962c11178589302302cc869d8931a2222dc87b32f28594cd99f34ec48b199f34ec68c0b32c5afee6878835e6ecb19b2324f162435eb7b422be3c457cc766549)))
(br 166
(k 6 10 0x9dad2d49912fa1bf1c21b2bdb426a44d5911733521b26059169c6f57d2e46341a661b223426a4c8b165f4c7)
(br 136
(k 6 9 0x3849f9810a9b0232e6157d6f44ec18e708b94fc998be8beb462bed39160e127450c6cac661b220a19ba364eb18613a2ec678c704fabe6c97237e37ede89fb0a17e1666c8a593f31dcd38599)
(br 116
(br 200
(k 5 8 0x34c4e88e9920e72746496e26a5fcb58b2a86599330b5a8616e9f93b22c15f62cbea864ecc3)
(k 7 12 0x65ce2b02166286b185ca7ec685bd7317b1c25945cca19461b2468cf62da109d9c25cc5f4b9a861a71c21ce4d40970c6cafecc80738debf9662e655cb2972a586c8b7073b2e5ecb309d2e5470b2b2e2caa5873abe9f82e55f2f69db0a1a76042f6b7b42061b4eaf9436654914313f1535fc54dd539c50d65065c65da169cbfa9615365d435cc2fa8793f4eda9))
(k 7 10 0x2e65f4384e793a23a9f8bb9530c9474d318d3321b2634c08c594b2e6ccb9a332a482f67c58b5a4ccb521ba44c17a5caca4746a553764850b92a61727897d0f14fc2e4e885d90e11a599ca0c0b261724290e1535ccb30708f234cc966427e638604d31cabe8d4aa619278bb21cd0c2abe67dd16341e2bd98d2fad486c8739e2d085fc6a5731cd352be8685a72d6d7b2e2fe3a22968f96769d5f1734d5997b499)))))))
(br 228
(br 52
(br 190
(k 7 11 0x17b05d57352ca693b65ca198a07bb2e1893dc493157906a9750e209d53466d753159717f2862fe50cd50c5534336cbaead48888d563409b65c619d60f73bc3a8778eb274b90f73024cb12e680d53bdbd55cbf837acf99b52c65d3b62585)
(br 197
(k 7 12 0x1aa508b906259f112f48655b708f93a58da3352e98e29950b32c6c48b493b1435cda93ddf10728ef18ac68c29221896bc625a743c47c69d116fcd489f8b49ee9dbc23ca06568c66da71d527662af25b45b4888bcb8ac68e98d7af6c28bab52e88276e298a13f0f74ed89734027464b5ef283ddaf7349b6253d17b61581)
(k 7 14 0x26d7518e196578b99a615e15e69834d7b314e7061455185624b69367287785cd5f3ac3bcc30bb05dabe4d8738488a133c5b500afe8e8698ef30cd502eab99e165ccdb521cac68432d487b8e56345b5958443129dba22482ea9a96d8444ede10c4136728629d66c818ae2a760bfb12d7a7ac0972d381895e48fafed18ab91123ecb8d19a95a434eca8c099514b6a5975cc286ab9471795fd9b1a90e291165d850889a63958d0bfa1e4ed896bd53)))
(br 41
(br 190
(k 7 10 0x3822f206aa86b997f050a3ec28e5943312bcb7acf86f4ba9ba29a628bf8e0b162ea382de888b32b9b9a11f50c3dc57d634ed7969c17b3826a8c515e30d1f0385a752c18acba9a11f65d435cc32e8f8354e68c550d9f4eda9)
(br 169
(k 5 9 0x5fc0eb6fd7f68c075b86628739c2bfb4e09d68d6919714b68c0eb6654b69d7305d5bd55c32e6254b5fd9b)
(br 197
(k 7 11 0x6c8fae68728ca0f721c64aee1e60892f4eb1ec2f4c323a0e52e434ce1049abe758708f75dc1927585d8879d66d8f61a62965d4429b68e850ceb30c9d055d9b2be9e82e51123e21ebb8df99b0f35dc7b11f4754b0b315f3363d91d4fcc709f9ce2ec6389d9ca17f39c8f91152c4449dad21ca0af21c384b30c49a6ea9ce0e168c30da74449db3610f57c5dd4b0e12f63dd3b5ccd5)
(br 204
(k 6 9 0x11103ad894ec88abe0ba98ac28c48c5382bfb3628666cbbae62ee5fc16d69d0f57c50d9b0b19b219750d0f266b99aa2be27e2fe5cd4b27423ea59921a71c2af9732ccc7)
(k 7 11 0xcdabe5b4b988f8afae6cb839463abe51c58d7f0f34fda313b21e51c7057f6a45ccbf82cce140a728bfa7e0e557d6367c13a1ed8909b27c275771773ac1d6af86ca968e85357317557cc305d9222be0e734d9b4741a631cb338434c29269b361a62ed7330cd506a875a766055f14318918a7057f13b5e59b0f71331d627d9b0c527650cc305db82684d514b5dd732e5a7)))))
(br 190
(k 7 12 0x62b9a0db4eda906251f73452dc15fc2ea6280b95d465d4d1242bc2eea69723c98a18a31cdd6a40993dcde97565c4eca1b3619b5d599735730708fa1922f5cd14d1bd1893dc49315791bd17f26488867c7391f52c32e4e8729992653b62585)
(br 169
(k 6 11 0x34ebb847d99346312d3afe3d66a45e5bf65c312cbad2052cef3123124cb0abb855cef3121f46fc9e9472657f11f2aecbb5e3323326543ad974d43ad43276b983dd5728e199312a583ad4b29c52c995fd9b)
(k 7 11 0x2c65e4b993d17352c5fccd94b0499d6afb122e61d652d8902cd3d3944cceb66c7b0ef05cca336cf71d64f91d02cc7b394778af9771731ec4f9c21775cceb0f3474c711104c8fa21e4eb120c498a2682226d9d64e8f61321f43847593a4f91d06ca922be9f85dda917f6fd4b31d99)))))
(br 239
(br 52
(br 212
(br 180
(k 4 6 0x85714654655d93aa286e29aa0f73154d)
(k 7 11 0x18a4e8b90315971663bcaf1ca6a83957529a2961b41ce57a661de879aaf08bd98938e0bb18e6786795e8f86481f45ecb7bcac497aa485b4dfb12073b2e8787b93ebd81ee62b2ebea767886385d8af3541ca638628c49353749d0b295e2ecd578439a4f4bd052d892ea7398a2da276629aa7892214371c50d65062b12276bd85ecf3276595436bc5dcb7863a7e18e2e4e50a1b8ebab360b191abd96d644d9))
(br 200
(k 7 11 0x1aa46862da334e7f4fa9ba3029e85c82e46cbcaa6827ec9bca33eeeb1211f68cbe85b5f5634d574434ec483bc8d26a312f28ca03dd7b1de469aa9ebaa1bf534c496f0b78d5235fd27a11a6e85e4d55b5bd0b5b3e31a3dc2de45bc26f42f6b58df8e923ec4b86d18f48cd9e606a922c491618926c17ac491a6cb6e0b192251db769dcd)
(br 202
(k 5 9 0x73a6a0af354ef784c087c5e109abc2eab3618e4fcb1abe1aa336312d79e2a496d)
(br 222
(k 6 8 0xcb8a9af217213d65cf10d39974f41ba5ea92c485bc4daf60a69723e9de27639ca598abcb5e03cbc262850da3039cc5785977357d)
(br 198
(k 6 9 0xf28d3ada1c769d5f2fa3165b4bcb3617a2e4604e78f73140af66dbb0679d92bc710f12d2438b34f5c50c49436bc5dccdb9e0f169c1de889436bd630eb1af3cc679ee0d398e798e74fdcd)
(k 7 10 0x17217b66de505cb5e15f7459b315790c5b5e32e316d7b361976bd9f73454cbe89fb361ee2eabdb3e2fa09f65dc315727e3ddbf68c5ecdf84ecc5122dbb4e1b7087aea4fd9f74433cbe8dfb16c0870d3b19743de16bc1af192f29e213b31418ae89b2bc8325af15f3646bcf8ad29e8cf8e89b20c968c43daf070cc568c4edaf3c5e11af605cd71589))))))
(br 169
(k 5 7 0x1435d4b19b20bd33c2fe5989daf2659ca1c27b82da5f8bc9968893b17f604eb)
(br 120
(k 6 10 0xf627c7389106597a0bf39cc50ba97a6ca261922ce5bc8b0c5664ba9d606493a19ecd879aee3d86791a13b59c3cd7727c13e629ce5788b8c919e19ebb8264bd1ec33c8d0599b207d604cf27cb9)
(br 183
(k 5 7 0x1d65e88722e19615f524eb2dc444a3857a9267851ca49d62ee2925959b2bcf3)
(k 7 10 0xe51221ca3ac3c8917845e427d3d17966caf89eb22c0816e729961ca5d4b19d66c8234d90e532c4f8234bf0bfa8e65874989314e10eb3242ca384af1631c26c99ecc82ccb91c2302758af8b595f5240af364f34fc0c95257718d37ebfa96cc98e0cf1f43847598a0e10e11d664b9a0af3245f9ba3021c27b839d4d1813a4af3149d07299e07389d8c2f0af26291e0c52d26054d31d7d)))))
(br 183
(k 6 9 0x5b8cb17e0b731cdd0af029c9931c2cccb3849d0cf0b73743ac3ad5f3642eee2865a22709420b31e25784c9d638a624e13242ca39a24aea2ea4289e93216d0d94f4e1444b9)
(k 7 13 0x234d90d919e5c8c90234993641b233c9f2e427cc970c222f284457f2e67f45fde51f422232b220678d351d1123e2d6c89737341113847d0e12156d04e85d5d41725dc1f57f734e916d264f10b6ad657c6fcc9a960c926457ca1524c766423e4c8a10dd324222bf8709422da6496617f66c5fcb99796bcbf0635af5dc33664d3528e23e2f23ea96bf8e289909d932c486bce1445972e553)))))))))
(br 188
(br 182
(br 114
(br 96
(k 5 8 0x42c69a522c13b264d51040abb6ac69bd26c650469164cccd0a70e722cad)
(br 86
(k 7 12 0x3346544ccab2b6296019720c73dc659652645946f4690c7265f91842e424b920cb8cd52dbd1bd6345bda506f5536ccad9e30ee13314b54cb7906043ccd5254b194ab7844442b6669aafc8a998f1ce525c91e404c97255996354f1)
(k 7 11 0xf25340ab1f4793540dcb3642aea2ae5ecbaa9a0ab1e431cd9444a507d18d08d1c91f58929a6c8634b30ca34abe852cabb662de3c4ab0a495656da509daf6e48fa156156d28c69a57f48d354990a5b7a724364de84cccab662ade109daf6e49aa31e55d751755342663c8abaea17b7254d334b9)))
(br 184
(k 6 9 0xc680f7694d55242fadea9aab86a94d2b61bd535575ec39ecf9930e19aa5f5a50f76340f32a66ab2622ecf8c9aee19f1957f6f54b)
(k 7 11 0xb78fe2acaf143296534d30738f2324e48d95d406a9b2c4bc21b2e48648d95d46d0ba95f2762ea185b93142a623eb7bc2296e499205d48554ce7073b1a468778e72b4c14d432c698186bd9331e41e46907bbc21ee125c9264d516f1c934c0e719b1fd935d4a53643547b85bc36acdaa6ba94a156784e482eaa99de3ac792b4cd0ab0f20eb185e11b20ab2b4f132549)))
(br 190
(br 96
(k 6 10 0x28434a22875142c28da852c75142c29ca1574cc55d3b0deaaea593a06193367d572de3dc57c634eaa86b1823c356d4326998aba7615f2654b614bd)
(br 120
(k 6 11 0xc4a663121aaaba760f755cb1a8613215f44c579aa2beb085c8e49321a66f47bbaac4a965e8528bd36a15732ea698ab889d89d8eab12da9ca1934cc264508cb95f1c9624bd15f1e16249d52d85)
(br 228
(k 7 10 0x1b5c107095f55c9982649d52d8514d070b6a29a6294a14d314a15c41721f4da98552c3845dda558ce50e50d217a394b918d2c24446508897ae683944e8f231264872972da817ab082e49d6254b61431032cbd52c1772ed730bd39c34a624cb3ad6321130a18a695716f42f42f4c50cb8eb2765eb12050cc53126aaae459ee2be50c1deb9a960b96253339449)
(k 7 13 0x1c10729aa6142c2b186a9ee62b4a1cac6818acfa9655c888394b90c2a664e9aade80fa335b92ca0314af3847b9921452bce91b5c10319a61634ec0c565cd552cf707136a276629d61a67397a19f52c52d5b6142643a47d1430d2286558a1933296d9b6a15b52d8539429a2ca648186578eb1ee648dae0852d5b6147043e84cb6a614e51e5e1))))
(br 198
(br 194
(k 6 10 0xc165c64c88ac61ce0ef1a734d8f6cc23e3266ccef0aed7b2e9980eb2b58f5d5351a52be30437a3947b9aabd857c458c3355634ec6e467cbaa3e2ea264568d19b92ee6097155d4b)
(br 184
(br 86
(k 6 9 0x14b18f514ef0778af186a29ce6083ddc91e223e63c3344d4c3764c112413530cc13a41a65585599a314534234a69a6788698d299a1886a855d4b2a6628da0c78e7514c14d479)
(k 7 13 0xa50e10e1284cd0afa964d48d0d50d9294608a597a14a1b21b2508c1234657940ef1111246c86c88a4d41b2229351943c45f8739660e91a6083bc30c491e23643509a86a4297a0e20d9234af86c9c24d465295b50182364cd52c3dd4d2943049993529a11764c4cccd044cd555c8b52c8d1350b7aaea594d284c5))
(br 114
(br 86
(k 6 10 0x18f1562dc2bce709b1722bc6f054c638d26089d8cd1e431ec49728b85c8698f219a2765c9560cd1e41e4b956c39cc122c2622762e88d1e4a7024c226241e48d0b90b932c638fe0cb2e4ab0b956c99)
(k 7 10 0x3845c8738789161b4a10709426684c86c8f12840cf26d4313b4d4c1234322528a10f10f12844ecc12341a45086c91a5e8694bd02acc17447891a8b85c8a10d5234182468a12f5330369421d137a5084edd137a6091a32bca0f117242860460a6a0692e4990d41131432bcc11948d01a4c12342e479335b5))
(br 154
(k 7 12 0x52b6a18e62815e308a68f262839c3a42a673b721d2c786ada8514e71944ec54ce7314c12341242e423c4c8c48af2e4356d4172308ba8926297a04909f30230972069aa63c98a31e1452bde13a40c334cf30c330263cef061aa61561a45fcc315ea29ce1332de5ed1f0d363ce9304ad)
(br 165
(k 7 10 0x2ae2c64183048b1a934a468b1832d573dc997341bf55c8b314222695bf14343cad0b099378c336ba8afac28f9b90d90d91a46fdc90d19975d47bb660f150c77982abbfa1ee2f6784b18f7734294294b90d91133042e4850b9264356d462bd21b214a5c87b82bcb091a1eec4bca2682bce18e71842481ee4c8b9624f12b439cfc8490b93c458cd9315d5)
(k 7 10 0x779825bc6cd6333607898a0e732cd3060c5a77b5e34e27d9b4cc3c41846c8d2075972308d90ba9b22ae679e2d98778699e255826c8d14a15615e6a8f17340af2cc33461bd21ab6a1b656982a186295f07895e2a67bb661aa3c4c10734d53047baf60eb2e43dcd50619aa624f158d3b))))))
(br 142
(k 7 10 0xc2830831656b8ac09715341a66c80d32b5813a46d06ab7a0ad35474b4ab8a8a1570d35ecba9b2175157784611b236858da50778c2365752f54316b2be2beda857c9b0cd3bd570abb4a6a9530c0a0328c2f65599eb7863863bc209934d8114a1a510a4c86956315e52850caf1a6e29b203cb4aec99a0cf694d551549)
(br 166
(br 186
(k 6 8 0x312312da818656a1e78833db535418166cc497262d351a7073956c58292778e71e4d57042e46e4348e73121b96f4d52b4e5)
(br 192
(k 5 8 0x28a75870839d5762caf066a8a698de8cb8bdb7a78a920b90fa15a6483dc69af662b8a9a8268739572b4e5)
(br 189
(k 7 12 0x6c9a63f23c4f71c5073a6a52457cbf8878d9b361e643d9f63cf98c4b9e6984ed8f3ddb57247e47884e8b9171292328385c91b23e81e5f91e2365cf0bfb4215f39d9f1c32261e2514e766df334c1e2d08d09fd19462c7895a7287899f13b66c1ca9db1e7bbaa0b99d13c54906fcf10d998644cd563c2b6bf8788409aac79a63dd710f11917943c4ad395bd)
(k 7 11 0x9a8f70b934c1eed4bfa2b4392e093573426619a38499bc2578788e13dc26af0839d732fe2d6cdb9269b6a2e60f134d716f413527dcf099172698d08698fafe8395e139e56826a57b9e26a69b9a1b97049a862dd373c74c659a6da872b7aa58e49491c93c2578779ee28a525cd1b53661ee31656b82384af98975428ae08709910e12bdcf0385b3754e56dc644c483bd71354385456f557))))
(br 222
(br 102
(k 6 9 0x1aa171364628b895ae286aa222f652c355b513b69c64c65d570cbb5eb18c9a96a9b0a2ae296888569112c6d3aca18615ab2863cdaa866a83ac296438d5704d30c7b5e2e66bd492967794354d75)
(br 94
(k 7 12 0xd92c664db36bc9885cdb50df95a15ae29893c46255352454c1aa444c5312b18c48619aabda760d52a66ca8603ad936bd3315717b69c11a714ad31278830cef312a9a92061af66aa761aa15355d930cb8e21823c49d0c12358952d85029d9321e7386c81c50f3c58919722e60d4b0b59972ae63cd550c3bc326d7a66326a58c7a86a9aea0ad5d4182bda762c6a183bcba9636bcb994b54d65)
(k 7 12 0xa5852cd354c1ce324b28b2bc230828a459aa3c865d310abb26a593b6148119519352c1d91e4d3081354186698778490c4c106181d304e95157106254b34a28acb96b31c0c765d45784266d396f6040a130cef0459363accb0204469cec99a67887843acf16245b878861b4a186b89a664a920c7a866a98918954c09b3553b0d550ca9b2a0bbb6aa584d8a74ec0692e58954d8513b1570c162553594e5)))
(br 102
(k 7 13 0x726012b4888a29333542a6a1aea15a15ab28a59435d46d70414aba83553b1e150cb281ee6aa8654c286a9c22ba89a1430926a8a185ecd55941b2a1aea798124d50495d4ef1f4bd1c91421cf63cdc838b423c965024b92ca81c5457648884523e9651e46c9aa15350c2f6569a61167b8b79d60f22a63f8b7ab677aeaa482ea604ef4cc2ea324ad34e2eaa9822c4cc9b1e46c9aaa48b1a760a758465d7552d85)
(br 186
(k 7 12 0x7b831cc33c4d50c139c3c4eb16e0611a4248b918216f31e6bcc29e63acd9054c49724354c12842decd9432de01098a920af39c15e738eb22c3c450c9d30c4d073af61aa29cf70afa964e8738eb285850738491724583ac6929c1b4349865683025c9de2a67386c8a5af63bca19e23ea1e0a722e5bcbfa961e237247d9f50da9)
(k 7 14 0x305c95ec182f0ade18252c78460aded282c2759e13926044d13b28662870cf0aae30215af0b22578b7857c5fdc37cca1af66989d83cca9a763c2a1aae5bcf70cb153524312788578f104d9327b9aa54d3b286b1b2a0af9cf34c7b87ba76bd878953276b1854d490f74ec1aa9d982ab85cd0f15f33eea83dd8910f3055719f116b0a96c2828660860baaab8609615ec312a58b1b4e296b0b4a60565)))))))))
(br 181
(br 76
(br 210
(br 204
(k 6 8 0x50c234caa8a18218e7087395e9f89fbda27e27e75ccaa8ae683bd7b1491aa316739654fd6d0c79815eca18a486a9ce16d594c74fc31eeb8b95151d)
(br 114
(k 7 11 0x5782ac3d8e72bded0abb0a60432c6d82acc7244364c08aec48c08604ab1b432c8987b2b5770bdac273a7a18e23430a1fdb32b62b4b90234b74fc34d430789ce9e95e1e23553b634166638b0aee13a7385ec5ec36a7ab092a2b54d0f0ace2f6a18ab93f62d6d)
(br 194
(k 6 8 0x1de4cc182abbc209d982ab9ee15f62ca493b58c354316639d747434cf495e11d3cc3557b0489aa7b9720d531c604d33853f)
(br 154
(k 5 9 0x3846085256f0b3a7ac08a4861859d3d2e4cab02f98a4981784d319b3125dcf7)
(k 7 13 0x14d13d0c7374c1059c8d634a194d27a69862d8d27ab18e48af23a0f16353b0595630d55ecc150c18e3c60132a31e2f673ac29e81a714db3182c595b0ad96573435478b1a9d84fdb3182a180b912431cc1634c4c0234e62d814f5e909511e27a5985ed6150e112f460427e6a8f31ee1ee2bcaf96f794b31811112bc23a6a8638a13753f0d51deb18234509ba0ef11e489aa7bb5e28aa18ab9933a549)))))
(br 175
(k 7 11 0x32a312e48cab020adb1eb6b32059a766a8c70699c25cb1a067de91cc4498222672aae0709865c8634c33c40d9615c931a69c634891c26aac613d6544f462d3f6356f18913d2feca8789b52c2c288e8585c5535810d30b33942c2d993b4fc35478ac6c688e98d6657b)
(br 185
(k 5 6 0x16d66426a5358155c60430c5fcaf108a1ee691d66545)
(br 205
(br 204
(k 6 9 0x1331854fc50c5bd3519528abdb9a1c2061982a1af6b682f6c2a7e0e6a7ebda8a8e834d3f2da50c4fde70cfa665bc62cc49b34fdbb0c298b4fcb31bb0b3b3e5ddb563d8d)
(k 7 12 0x3261896cc5b4c155c6556f19334217f5259551462c624cab3e1576159314d39a62423ef9823a599369fb0a27acaaf6e486e4e4b2a474a6845862d3f34c4f4a4b1217a18e34d4930abdb9ac08286da9cd7844c44fd430bd8bda7a50de713f63de913d2860db2e53f7f4bd01c2c79a6f08314e13dd350ef23e266f08f70f599318b6dc6ec35463966dfb669fb0a18e2cc2e88d0594b710f36cbd2e427e27ec794d2acaf3958d))
(br 215
(k 7 14 0x655631355bc13f5ed857244eca4b02064db56245ec1c2a9ac6c2b921891893949ab6a1f96d58503853f39cc4b2ac0a7a19f32628a6c8b2985305e11857244d415ea4aca14562d9513f615990c2b921ca614625956053d19506256f2aedb8cab3ef082c2bdb0ae487089eaf66258119517b32ea2b32e6864c625c909fbceccb0a156ca9457b4dd1810302bdb7e6d5995142c26a5995940e4afebda923029e86d4c5b9218e5fc5cb329fb0a8e94d)
(k 6 10 0x302a28665dd59424462ded654dd29a14d0f17f46eb522c612a2b450cdd6649a8a19352f5cd06193165c4d4385bb2c6c589aafedab1a1770cb63d990286dfb1e5fc1a66a8e762d994fc47d7b18d55d6d))))))
(br 62
(br 184
(br 222
(k 7 9 0x16d14d5fc5245153d0f10d339c34c639869a8524bf9ce2fedfaf6d784d5451931452bd575cc3a4ba8a993113327e9e9b56cc36a68cd4a9209b14e69afebd8ab863c8b1a6bdadacd8a285158f302b38b99676a41d2c787488d66c514e70da95a1e26d5751d261a921e2292568d55b5a5)
(k 7 12 0x6ca7e292ba94518127e5d469cd4811a9fb1eb0b4a2ea1c26ccbdad20e16cc5fd7b70c2920f23a5b93c42c2b1975365a50f10f62c66185ecc528a3c4e70c5355c96d54d06ca8a36aba84fda90d5306306185d711aa4b4a8e867c57d7b7cc724c0a7e1c916ed795f58c8149fb8a163336e4b2a9e82c20c571cda9aad2a7e1611b93553f6656d))
(br 94
(br 158
(k 6 9 0x1a10b48ce2cd8906bd7b326c48c49e95a45ec8887bb125a5816d42ae5bde72c62c62ae5ed9b7246242c259b36c0b2a2d22dec483c5c90c71ee3165bcd327e5595b2b45bc5dd630c097230d7b585a5)
(br 142
(k 4 7 0xa4b426a475c302525894fca1b4a27e50d75)
(br 222
(k 7 12 0xa996f024af678b121f13fa788c4aa63e217b3c5fd4c45fcc09892e61572f6e4b36da85c8490cdaf7008bf9c915656cd522228616f1253509f9ed15a124f1525897359509d96327e6a96f18954d6503128451f6943c4a99b366c31c0d621ce73c431c284f11a41c4b7839ce53c4a9956d7a9236a0c4b5eef9e254d430a9b922866d4988cba92d9ae62de3145251f56d75)
(k 7 13 0xa1aa6daaea13f35254cb095631c2d26a8c73921fcad8b4857922558d49495d5ed3741a51ce66d3f2c60f158ccb078ac61e26a4a197f4fd7b15b3923c2725e32a627ecd834c9d972c49eeca8c499b16f2864ec5853f6945849db02b282ad8b0a1b2a349c91436a42a6a1c220558af3dc911b20e26396f0284ef33553067af63dc30ccb3c549024922153724d29b92045c85ddc90fe2f6738d33c5355d5cd))))
(br 114
(br 182
(k 6 11 0x34a17218e32cad6641897255f32618b2b456cc798b355a54fc18b37a439a56cd571430b366c287008d52c2d2af61b566c3120cd956f09c92f6c7b6a60d430f762d75)
(k 7 10 0x655431433365ccbab6a33223431da51892a62deba8b797b18eb2c1219b68c6386983495ebab6aa48b28286a9b6aba8a4854cd2aead48d18c719b14354cbbaeadab7a66818e508348b71ce4e95e1495d4cd3742d2c4839c63d896bd8105ed696845a45985a4676ed897143c25694918f3643659b0cd9d2c0b7a1812b45ec2de19ebd9b2bb8bd9ceb085c9490910ad2e5810b9365896953d))
(br 204
(br 182
(k 6 8 0x29250c316698c7abe31631da54fc1aac798919613f34c639c2998cd8335610cd2b44ee0b17715a27eb08224ab355c9034ce74fdb36957b)
(br 142
(k 5 7 0xbda8627e3ae235496942e56505c8d515ad29dd05c9aa1bf5ece973545)
(k 7 11 0x5585ccab6d456dcd2ca5140cf18e408a13a54901e5353140493848990226a3c89a8428515f15cdb52c25248927417631cc306ab5e65ca19352bc18e6189a95e385a908882bcab3a5950619dd1352f6df9973a54506a95ebab9a509ba13f584ba85943cd455841537f4daa92babba2ee66c15b3559b4fc2ad432a605595b78cd517b29236aa1b3654d95046ac22f62e6a18f318f2e6779aaa2b9a2222862b488b9a222a49656f4cd)))
(br 154
(k 6 8 0xc48af2ea1262bc659a60af2e45d54d15a7486189d1ee302274d33842f6352352349b95d56d31415e489811752845d45d5bd274dd)
(br 164
(br 102
(k 6 9 0xa9aea1a547ca18b2b5e6d869973069956535af3542ac598598af2242f6a183c93618e6d84597b28a6995a15350caf942798685654025345bc30d535d45d4a696d354ef)
(k 7 13 0xc79161890c37ac8b057b5e4c49e96d64cd30cf05799e0d2156309a611d6941a6bd8db0d32dc9d175534c72b4e90c4a7a5342ea34a448922da0c7124713c4684792b428a578248f131ca10f715e1ce15e33c7884d9ce3dc8b0e936cbb06553d2742dd4d31c913540e72ec5793629c166b08b69e21755b48e8b0a9a798a685d9027494a0f15346053d284624508c4b5e534953641365d87b95e15e4a8c0975061922ca93a0d9302ca975284dd))
(k 5 6 0x14d2cad28316a6b9a34a9eb020b78af16f34cd94f589)))))))
(br 97
(br 202
(br 204
(k 6 8 0x668788638c218e6e87799a5082ec5795a37434ccd2242ec2245995e17b0ad43d8f10f57cb7916468112778e1334112458c73749d)
(br 184
(k 5 7 0x55c6456f15734a4d4af0788d923467c3656f224d31495d40d91b66ea8a1a62bc57c674f563)
(br 194
(k 4 5 0x17b34c55c5fd7b6f44f42764f55f72563)
(k 7 14 0x3025ecab87893a28a578c0874af6698355a715754c78aea0605b36bcaf8d2515630645573a43745784eb12de8568639baba83c48d13d274d34d4266338b2aae312de85785249e9aa78ac62861e2a4aea078bb2286f0aea13af383c5756ec3bc4f4f158c50c3d10f09d55c34d7b11f27a50d6314db315305791218e2bc4d50f244530c515a6241a6a4aea34b9217b2de4584495e10f5257508934cab16f56cbd))))
(br 230
(br 204
(k 7 11 0x14210f5bc375330e90cd2857b2ac17b6945ed85374952b618e2da4d50f16d16f66c375af4cd53012a87b1a31adaac60f13041c2878af2ad3318f5ed43078b1a21ebda7606ea1535443cbdac215a74b1e0cf21e6e832c708a11827799abb85edaf5fd45)
(br 194
(k 6 9 0x62cc1074b6a1c96d4e19aa0cb2f4f104aac6b0a920deb920c79169a982ab963063cd388ecd83bcc12c60c710e5589a8ef305756bd3354c58d3b)
(br 94
(k 6 11 0x668ba9422e42742f6a196526a4f46905da862498211613a4d4c70472ca5784a89d34cf3069aa6584e70679160b191ac697506a8c14f4305356441a64188d16f22d7b0c455c5d4d50ba8d21426099e34c4708b32cf1)
(br 154
(k 6 9 0xdd0a2aae13d3a456ade6f4af1a50cb6342e56d0691665b41663496d784ad0b7b226e98228a5bcbd9a60da0c132cad15337575)
(k 7 11 0x322dd8b7b4a2be1b2b79a61435146353316f2ae57831ac7a661b2b79a6f08d2821c59b36c68b7b12605bd0d31b23142862b58d27a314ef08d0d32b434d1d3a41b24689d385630c4b4a1de6596518918f06cadec4877b02458a296f2bdbd1810e95bc3bc988e95ecd30515a1302d795f09528ad2ac61aa33ca986795372454c31c9b1a63486986a9de5595b5d549)))))
(br 48
(br 99
(k 6 10 0xd32ea0d3255b533227a17a51417ab7a7a17b4a13d354668699e63849d074a9216e2853d3243840e155caf0254b8b6a5155722dbd05ec953a4d31495d54d)
(br 87
(k 6 10 0x21e6986985858d43d6319937a6344789d0f3355330c509e94d23cd909d384950a6a1e1262865b4a6a1e18223c384ab0d2ae22dacc9aa99b1e1355155706f0e126a418c786290e55ade458122799aa3c4bd)
(k 7 11 0x14a18a508514ef33439c514ef3040c12f4670305b72ae0b73646691ec791f0d919ab79169980a1634d522c095535632ea6c82621ac142dc89e11e21ac67799a17a0ab23428ac59312867782b4bd3c58d0a19deb6982878bd93317b266338332779630ab5ed8f2fedb8524e928627a182a1b7e29266b3e04597a3653d5bc12a6c84a92639c17a4485e972304ef43cd3)))
(br 244
(br 34
(br 204
(k 5 9 0xc1145234f68cd0a1b1e0c14cc1b270a865148d19ac685ed434745ed6d)
(k 7 11 0x28ac78b4a1e36a156d2ade31a29a355b90c5a8ad2aae0c7b1a9996f16d16d69416d31b009162da87b6aab82da43851459b1adabce36a5b5bb16f695f33045a4af8da811257ba6316e5b4ab78da850d7b2ded2c0a1452bc254afb3e2d2878635b5074a7ad2adef09a604a9856458d061591635a90a6ad2514182225710912f4314314ef1c24ab1ada85e98514d5c46242e4a2a9a4f49569563))
(br 6
(br 177
(k 7 11 0x6142ec1ce1895eb886a8cd52436627a164c161427a5084695a29a1429e83a13d284595c433415ac29a55c4695455248b0af97629a62c98a1e6d8748a287495ac686c8e14f45141a963d4578d4d2542e463408d6d4d2a7a15ec6bc6624f116139cbd)
(k 7 10 0x17b1a619cbb1b70559a6bd8608d35bc3bd0f22c0c691af08b7b7a34863533284af0c10921643a8788698920926091ad28bd8cba1e28aab81a49508d12a2841aaab8d2de95e11a1724a9a6a68614615e71456944f469459172f09820a2bc2c795f057b4ab79a623acc8305571316245159916f2f655d816f49d))
(k 7 11 0xa695f08d05e9562bc8713ab78b884e97b0285150f2f619a43c63ade18e21d570b2b1e0bd14e43ade6985146256f5245bc38477aaeb88bd2bc30ac093ade8b884689d1611e4614a1164176438b313a9ab321b36143023494552437a7789e8878a6e484f4f16ccbd055c879166c8d31452ec19c535a90bd43caf5c563)))
(br 34
(k 7 13 0xa2888af65bc292bda9a2dec08374b6a6a6084d557043db91490e768cd9b4aab96f2bc5bcd3784182da8255a55241122d246b6a695710c0a924ec9eb0ab18a193516d525751d319610f32c5b5a57845b5b90a2a3a1aa5d44ed692bec696d6d5991652ea16f694695631452623a4d316d5d5490b7b4a2da608c08b7b4a5b4d32ea9a8304b4b86604b697514d69571021eb2bba6e85ed432925151d046a665ed6d66605)
(k 6 10 0x334334af13a34ab186e96d5d46985d8c713a2daba86282dc93274d34d45944f46f5356248886eaea5e85e83a53d0a5534d2ac65d43145349e9aa2da888469d2deae21b518a8e82348b18e6e85857b5b599))))))
(br 69
(br 202
(br 169
(k 5 9 0xabb5e05598e99865aae58d1f0ab96333d8f15b16365d6f0639560b198b63cb934d0f)
(br 196
(k 7 11 0x1720d518a614bd6f46e8c09930bb55d3d13316f5ec5bc1aa9f96f2b5bd1335b46045bcd7b269e9661c962cb78b79814d42766e9ca524ccb4a1974ccbd8bd85ecf1524c28b698d6653f6ec66457c5246977c615c91976cd63)
(br 205
(k 7 12 0x7395f15f0ab1c4cf06dd3f2ac57dc315706696634a514c69a69fb8e0d33843941652ac8d13a699722922ae9f99aed90e1ee21e5bc50d3f2ac1ce9f96618a222594b91c2334d362c17a698b308f9665b85999e0f755c0fe5e86c9662dd3f3cc9b0dd8871a40ef16c2390e6a89f9ce0d53cccb13f0b918a79c873760d52e44fd7516f64da52ac2de678e72ccaf)
(br 178
(k 5 8 0x21e2c65ed431611a51a5584b797a10f6bd994fca285e8a299a28a488b09b218f2b432ccd66549)
(br 106
(br 250
(k 5 8 0x18d18f07bb1e9f89fa76515991751330ef55d7352427a898635972da5785b4d933571)
(k 7 13 0x57887976ab89eabe15b4ecab859a929f8a18b9b9213b1269fb6627ead831c579e62f673878478a7ed995b7f427a9894384418f2bd3b3943a64c427a98b86e495b61437ac78365c70cd15ec79574fc2b5455c607057b1e43c2665ed8f2de55887a7619743c2ec21e69956c796f17c16f2dcc71de2ae43ce777c30a62ca1b5e0d318c3844916d4cda54fc366c68b79120639669f9c264434d7b57de3))
(k 5 8 0x18a9f834d3f62cab0bd2da1969d85b4c54fc714568d94f4f10314af4fd6102eca13741226e8e92b545))))))
(br 230
(br 204
(k 7 13 0x3a57b0c4a7ec287482546109a6084edbf64462d9b13b57c3a42e4d31aa56b1a1b214a6286246a8c14fcbd91a0b934c6a95ab6834ce12260c71aa364a10a29aa3c95e6e86083048d66c27432ca11de2867b8b78b7b36799aa1eea999a0eb88d5ed492861b215646855bae2e53f0c596117b3a58f5151d)
(br 194
(k 7 11 0x2c69885d5af4cd530a98f711343d7515f5ec1aa54dc9366b1854dc955d490ab9aa1eec5a76098b3669c305b53542cd610bb16618d4c4d323431acd9a71c90af30418a698c21e246b6aeb8384d33760bd2bc66ac20ad1ba738ef3543ccc74441d21ee5996e066a222f4d32ac1a6e986aa663dcf32e53f)
(br 154
(k 6 9 0x6f57b6443a58d0baa6611330469af655ce70d4b1aa98bd96d0b7b7ac8831ce918f34d8d0b95d59b03dd8f5d4bd957057b366bc56da55bd89)
(br 94
(k 7 12 0xc68d231af494909fb22e18634c8a7ed386344fc6cb4ac8965060892feb1627eb095309faf6087af6cb8b1b1e5bd8d14342219e54d495d4f10c8a7e3020af39c3051d6953d099a862cc2cc4fda511363de90af9aa0af4fd9b2a6feb1a2a62870885ec2488e32d495d455c9faca79869855c4e8536cc314ab2b66a848849374f7)
(k 7 10 0xab89eade1977641ce5b8cf79d7b16f34c31a998a293d5bc4f457aaef08314e714d27a678b283858f2be739a6b1832ecdb1a2e6c08a193d625bd1310cf17571c55db326c342d296d06e8cd33d7565c5ecb685157b2ded08738d52da0dd16133545595a51530d210f2bc89956bab1e1e63dc6e8489d23c41d2528953658905b9b254c334cf60549)))))
(br 48
(br 101
(k 5 8 0x54cb7860b1e0e719e4686694d28a7794219e28a4ccaf59c5bc998b0a9a4ecc50e71713851f)
(br 105
(k 7 10 0x4fc9b06297a0999e6498bd274b90594b9254b705ba7e13a9889f98a0e719e62ae211d3cc474e7304a70124bd26c0ee498bd2e46695a0a6b025c8cd05cace19ac58be0c721e9f88898b5bc73060a6225427e9898a2ca1e25e9724388796f44cab)
(k 7 11 0x3bcc155c18a18a5e9b23343bc3dcc5354af047c9996f2bcd919a5b8af8af877b162f8af8e60d51bc2de8e96e5798e14530407162c5f31c7b8b78f716d594af33c3145b86a8c52bc2de579e616f3cc5b98e898354f309f8af314e70af0c795e5c8579821692bcc53bc2de5799e14a33429ce10b9ace1e6c58be16f5ecd986296e39831469062a3a7495e0e15bd1331cab)))
(br 34
(br 244
(br 210
(k 7 11 0x6a9969d813a698b298e7487798206093ac58e9ade31d890c13225c4d52dc2263b8930e52f414934cd53dc1c2c59130e11244f4e931c62c4fcb795e7795605c9d23051d0dd5944fcc69690d9b225c9aa7986084fd8b2ac29a898af3c411a60a8a048976182f6a7e5a472911354e7)
(br 218
(k 7 13 0xbd813f30593615e1055d894f4a6ad20a2bba6e91d0234c14ccbdadacc85c8892011aa584156c58af1361a643bce0e74fc2bd1f2cc13f2bdc763d9b0a194d65d690b918e3ce276c794d29c1e65c8c726c31cb196f0e74fcb357c2244f4390489aa709350d90ab2e48d6458d)
(k 7 11 0x27e2625b5b70c4b1ae183056513a1af21de7066b0a5b4b331edf82dac9bc211d6140af305332f6b6b320b790e535bf635a909eb0a13f6656d18f18533614379c4fcb32c6c8982185384b68c5354332fa82e5fd615110629ce3554d635b9)))
(br 258
(k 7 11 0x199644dd77409f935645dd23a6e85c9491891ce7288897a9eb4a5d41aa181394a493a1561a69a972302354888244e5624bd4f4199514bab360ef5157318131650c9e9496951d062ae2a6b6a1ca334664c11492ea2665ed996d415f6fce1b32ee8c7860b320b96653f0c155c335757856d)
(br 220
(k 6 9 0x16d62c1125bb1a34a5b58f05bb1af184f43154d74c55ccb17b27e55de339c1de34cab074972304b71a530a22627ea1b1a6a8a2889af60e134d3f14555ce76fc2eac696d59455cc796f0d343d53)
(br 218
(k 7 11 0x34614d47d9713d5bc31e5b8ab18f0d975c235c34742aed98c1156c484453f29a4ecd509e9d23643044f4e90bd224470bd20c47c8785da7e6e9ced2834cb90c70b91c24186388e24cb30b7b462ded38699c230abd94e06ca3a5c8c71573549b57c3c25a41894fd857b4dd29ad7870d0f14555d73)
(k 7 11 0x18531a2e65a48e989774cc86349eb0a31a888f10584e7684585810b0b0a388739e2ee858d1d16f624764615a713d625b70a498d1b2c78b7b12e38c598931ad9855c69b4650dbf785a510f10f2f6c796f1dd29ad78baae631e0ab1cebdb7e36623edf8df9892549eba628a58c9fbae27eec85bd8d28a366286dfa1ef084fd8b13f585dd695a9)))))
(br 244
(br 6
(br 177
(k 6 8 0xc795e15f33c1b2528f99d726c0e6d795e7397611719e4d8738b72741767387496e569a621e29ad78c2a6215e5bcc50e147ccb)
(br 166
(k 5 8 0xbb1a6678a296e18a3344a85a58f394ab0699c23644fcc539c284634e52926a8ab93f1815251d)
(br 78
(k 6 8 0x61444c708cd7743ae234182abaa627e5cb0ade82e53f0b9292d29454742f65bc3125cad2da855cc11e25a5c5039d816bdbd0508591d24d8e111d0bd234b96953d)
(br 56
(k 7 13 0x336c684fcc999713d6bcd3b0a0ab66d8d7140f166d810af635bd18b17b13d5a58505b8d326c57b1ada81e2c2b8a6a42bdb50c095e17b6145bd896bdbd6ec36a4eccd22618d6a4da8a2b7a57b1e19a28a17a789ce19a15e659131ec2de55860a8a3c48d145475a5)
(k 7 11 0xcc87b8e14f48e93b0d344c2846e8bd0d22261ee558d921e4683cc832e68e95e072a223d8d50444d314a3858b06a8f20f25d8cb2bc8991a0b9354234e9475a51671ee2de6993b1651ee26659c7b9562da6595e0c51562bce719634d130c096f34c9d85bcf32bc5b465d69199644afa26dd84fcd31b732e7986d5c97bc4cc204304d53cc204474792ac4fddb2bc9d84fc932864cc1c2559a6c581cecba1e19634d8f2be5bd136945b)))))
(br 204
(k 6 10 0x2da4c45bd350510ba1723648d16d18d0757110f06a8f25c866a22408668334ab11d3ccb91653f163079a2216629b660b36cc624b0ac63f84fdb313f62cab50c1aac696d09f9aa66a7618f6d545)
(br 114
(k 6 8 0x778bd8c6ac687834c31cb35ecb1abe2d25ec30a8786a9893be34ac6c7819634bbe2a662db355c6342264e9634f56f)
(br 123
(k 6 7 0xdd1b918d6d56129a2921ba5eb122ae21e9d8698f34fc50d491691692acad89f90f724bd0e10f110f1e4af5c4d5)
(br 177
(k 5 8 0xd2b02624316e49bd34a2c236ac8b1ab88594e72f4312fc90f0d537227aebae21ce71ccb95f6cd85)
(k 7 11 0xb497b43cb384c4b885251d1ced9af6af85151d31a3169eade18143cc98899b35ec5956f814624c084f5c536a16d6e4dab1a15ed2ae21b366cc989eb021e731e15a234b30c439c59634474c48778f3355a56141aa1aac4857a3a594f3069a7a7397a9f8c68bd95761427e1534cd932aec2be2078af6c283a4911e2c4a6213d1357c549153615810708920d52bc5d8f26045ec1aa2e88d3845ece93644f4f15c5bd))))))
(k 7 11 0x3354932207383a8e8b8a9ada80f114a23571535b51356a4c514517a3949a828a40b323949ab6a26ab084d51f05d9427486657b2ea62543524dd1910c49ca5c56905bce55a5c518116f26250d916f40e51ed8923ad2a7a15731c708a191f1362f64fcb336429a729722a63945d5993344449a9713156d))))))
(br 83
(br 202
(br 205
(k 6 11 0x2de998bda8613a72436c7f0d35c416650c7f111274ab4fc15a9aa8a2922bea1869d8b4fd7513f1bb17c1a6c5931286878394b90b3364b706aa7a374a12142bc2bccb21e335570e9a7e5bd93)
(br 196
(k 6 8 0x37a1c26e93d06cb9a5b49e9660f10b4b924eb0a0ad5b46eb32648af9756ec664635b33921912c2cf96f2ada5)
(br 178
(k 4 7 0xcc9df0a1b1e5bc6453f2ac5fcab8c8a7ed9945)
(k 7 13 0x2765242d2da8b9b4e0e557c394efb1ee18a48c9b0a34b9223e2e6524524b987ad089f926d989fae25142f60d357d3f1491a5c913f0d210e2dda11330d20f4936cc36d71099b1e5bc31ed2a7e55bc61a54fc63c3dd3f2765159903dd8f5b45fd732bea48c69cafa82669f9762da374e51a60c9a7e5d4bb1a630255c3995e348354989762bc699120e52da468dd27a15e5e9b273819ac795634c55d7319714337450d8d5a553))))
(br 230
(br 204
(k 7 12 0x8e97244499827442ac21422da409aabd86e8cd5d439c172b0af615a998a9aea1894cc9a84ed3f6342a6658f75d5f50c927e4eddf1fc4745842c8d96349505689d4cc67c9daf60e74cd3f0cd2222b4334888d5164334b919c4fc9a98d21437466aea5589988faf60853542bce74fc9d899aa66086e8ad0bb91d19c374855846a82cd6130545)
(br 194
(k 6 10 0x27ed289f97b7b447c98aea19b302172d2a7e1ee13b2e4bfa7ebd89f8f755c33466d3f19b70cc59535d5c907baf60b37b431af68e217b2ccd94fc47ca9866cb94fd756cc266a993b0989a609d39cb34fcc1)
(k 7 14 0x6e86e8b23644f4a29a61b20e72848795e1455bcd37842f6a18c0ae6de8ba98106cbca5985ed9b1751816cce4b4a57d1f1751455ed431751755b5315241729f8c88c0b6a0f762da54f42544ede90cb17b196f98a1b7a348d915e060b225ecef4fc30466c690cd2e4f763427e609db176182bdaca06e9823254342206916e56a92ba97a3360f1634c494d6f417a738dd30463ca2832d8f5bc52473af66985ed9114566cf705b95a15a5e8dd5d535)))
(br 48
(br 98
(k 6 10 0x999690cd5d42febb89fa3a2fea986999e17b19cc99576fdb305b57566cafbbe30a634b68a116e2c24fca999ab882acef18e254c1)
(br 161
(k 5 9 0x9f8445a52d2222f597334c4fc99b6631e19a3398d07b90acca8a2661de5589a89534cc1)
(br 152
(k 6 11 0xf098d03c58d66dbd0f0912da8878af0b9182698c88608692541aa1a45cb229e8608608d22e5850ab93f6e42aec8b7ab6bfa4384f5b509ab22de93a06795632d0f0cb2bd8f)
(k 7 13 0x6c92a29a1356f5fd0d91564ab2226632d850f31a60d92dc474c109b334790cd0cd13ac98d20f61024d82f4a5102438c99266486ccb8b7234a9e8d99716146e4650d2ada266c2ae60c12544cd6d13b4f5911644ec8786655f37228ad284fd6d09d29a2ace51b95c6090a427ec69811715a4cc84f4d36e4650f337266455c34d3f6cc2acc113f5c59123c1ce1ee5b8ef2ac1b24a85ba7a79942c587b8738f10db3dcab070a666584d4af3cd1f))))
(br 244
(br 34
(br 210
(k 6 9 0x4fcab85e8e212a0f32e463b665c5110b68672ac8e86c8c539d4d0449912aca2844ae26a8b686e9ce2dab28a18b9474c1)
(k 7 13 0x6058518b04d59b3056d04fd9b305850c11e2286f386153f2cca6b22c686158d13f5b46241ca24c274ab16444982eeb3209fb32b69850c131e5343329f870d3f2cca6b22c6b5213f614a282547911228627e8f8a191f11f21de714363c27e5b84899a59b363c22861b23d831dbf6cd3f57c3543591f28679c2554d0690c1224b36458d18516f34c534f71cab48234428812e447c63d4316d444474c11e435416ec797330489665b5))
(br 6
(br 166
(k 5 8 0x314d333c394b70e52ac3846c8c539c284634e52926a8668d90d95251d)
(br 78
(k 5 8 0x1dd09f8a9a3e2f655cb9a62c2b7a13f614a2a3a13b71432247b6a0b2d285a5854c53d)
(br 56
(k 6 10 0x1e25a4cdb1a161635c5069d1f614b9b7a0cd3043c8d96d46d46246f58166c6144f4d35a5bb0669a619a608789732d257b1e19a304286a28f11e5a5)
(k 7 11 0x1336151f13f2da628b497b50c2ec36d130b2ade2dacf9a6c58608cb1a62862f8b28254d312c3845f62c9d869a2608d12a698bb19657b1e08891a1824a8b20a244439cc11e5a50791c31645084fd852da6284d58b2f6a189d89dbee1762bd310e12762bd430abadac5b1e1423141766a9111822c8796942f))))
(br 204
(k 6 10 0x1a76cc3f971444204509aa0a116c334b30d52746713306aa665ed4306aaf69d836585079204374594fded0c59ba27eb6b2615a28a6e8bd93f5b485)
(k 7 10 0x60455ca296f2bc57c5c56f1352e3028a19316f4d319318f4cc3557b09d16613a5345987ad985ed431fc17b2d287b2e2ca6f58f18b5bcab39416667d1f11f15e5958f0a6a3e31ec5aae2cab79ee0989a6df9650739660f2286429932ac604c2848b1250cdb66c0e75858d0b0b1ae2831d8d6d55f0c2966244614e2b02c882e4d5185322488a28b96047885694d165444796953f))))
(br 34
(br 272
(k 7 12 0x7394526229a898c68b69aa595430c795634d5306658d2ead485fcbd87398d65d710a1b1a1aa9e9ca665b513d6156917514518f70c5b59f3dc534a297543c6d5575cc1a64fce12f62ea21e738f0b7e27e8eb4e2ea2eaec9dd68427e5edb56655f11129a4ec5cc4a8a118ae9843c34d3f6cc4fcc128a21e5bc34d3f2ad8b0bd8a694970cb314d5cc2de579e68f815669a1e0af394cca7e0b91922f4c10d32ad7b50da5)
(k 6 10 0x11d0395694c45a5434f45c54d0332c89baeeaca14d6d462aea23a1617748e9ba3169eb4a1712ea27e5ed996d4322ccbba182182cc8304e50c16653f1a555c335757856d))
(k 7 12 0x65cb09910b8a9ada8de8c48b89a7322e282f4ab6958b0b49ca2f5434f431c7085d4a1a925c4729b20f1534ba9921ca5c8cc8889ca66ada08126a394204bd0b22858b1351356a4b689a8b75251f13f0cd3945ea866e8a69311356a44449a9715b4c5))))))
(br 153
(br 48
(k 7 11 0x5dc831771ce5b86c9892ee0e66a86a9ce579e605798a73828a4d91313d2bce905b93a15ea69ca0a9a3e4d84e98a7098e5583349b0a992626cb90604932e4668799365685696e1362de898e10bd1ca384cd1730f12f4b92ac316bb8e70b90e72243547386958b332bbc16558354c73862da5259904d9c22258b6cc39c6aae2579a618f2dec88568bd19aa495307296e2e64c439c615536bcef2842bd670c296954cc50bd47ccb)
(br 34
(br 202
(k 6 11 0x1563c4a28ba88d0eb8f66384696e18e2bcf30c517a73b360b699abaaa6332048bc232cbd97ae6850ce697ac687859b4f4664334915b4d50729562da34ac6b6613d6944d89d56d89)
(br 230
(k 6 10 0x1894f4a686eb1a078972c69750c5888b22c6bd25e8335a707395634a5baf62622cccb5243c26986e9825d53501aa79a7e5c8634b919aa9b0a1c20e12356d1131c20c7444af37599)
(k 7 11 0x1914f45c54d0c898118b6253d694ba864599088b6a332f0b4ab683dad49dd6646042dac9b526658516d1111aac28cdb2218f5b4eeb3209530439d916a58d05359105b4c164d857843bcb78a6b2eb485cd6d6641aa214b91120ebbee3cd975a435439cb311315ec7b3633639d91635b519b18b31ac485597135463c2ace10d98ab62ca28d52bce7695e9)))
(br 55
(br 202
(k 6 10 0x16678865a8a18e2bc2bdf50579a615e63872bea558cb9f50a498e34da52d25b85b8b30628e6384af39cd50ccb5e31ad4831cab43c4fcb796ec481de509676bd53)
(br 230
(k 6 12 0xb91aa234b72a619673832c77862cb915c46b121a6bb817a57972444d50d31452bce76940af3759918580419631e1d4d32ac32c2cc4939dbf16f2ea665a96bc28a73ae605b9a6bb8c2b1239d91)
(k 7 12 0xa496edaa9a1997b4a49a93741436f5910c5b12d2a7a34ab686982f4d30e131c31d039e629a78c1cad497169463d692dcd50cb03488d2e45789d34c2ccc76241bad7aa616e2cc0b31ccd528a579ce1a61a52bc13a6395618f5a431c69b4a5b9aa0c79561c25b9a61aa694c79e6c4863cb954c14a6585296e1a617a6a9452bce7035e9)))
(br 41
(br 202
(k 6 10 0x870729a6c7863bea0d3694f3063d0f09d34da52d25b8578c70579aa798cb8c5ade5bb3617a58c39a5e93d69589063b36a986a89a98a14a2356d06a9429e8579ba0d321c898af2f4e7)
(br 230
(k 7 11 0x28a73877834c60892364e7234316c48c79ce0c14d41ce6097ac881aa738ef2bc2bc9f98e070a7e2bcab0952dcd366d3d0e115e0f30c11a673956c585e8e73543ccc74440c4638559e218e708ef0af057624bb8d53ccb9069cc766d53)
(br 244
(k 7 11 0x749a61d25b85e8cb1a731c798729e31852e2d28c7ad25b9aa10a2bc6fcd398e1d218e6a96e0af354f366c5b4604c7a7ac481bd274c766d530bd1661c25082ccd92941662f4d528a579ce1a761415ec2b6a17366466cf30d534c9d1530c6b2eb499158c0ab294e7044cab34c8f04e9a62ecb706591a17a6a8a29ce57b1e1692dc634d507294a12a579cea683a4b733605c91a698e162431c798b48b92dcd50a50792bce76940d)
(k 5 8 0x3146682dca49356d54d062ded6d4d49ba3025a4286deb2208d2ada54f46f428647dbd66c5dda51996456d))))
(k 7 9 0x708af19735ea98738ab0af34d890d30a4b522dd890ef54c3bc578778af6a4e77343bc514af1970ef6bd530728ef2e4708c29992bd896544c4708a295e32e6bd5305799634c5bcc762415e698ccaa61a62dcd4b121762bcf589ab5273b9a1e251465c3bdaf54c1a69a98d16f31d8965429)))))
(br 105
(k 7 11 0x28a5c99e14562caf63cbf95f0669672ec59c1a42ac8d0cd26d77167624cf19918b58c32d750e75159767c14565c65daf0ab63caf0b494565cef059a8a15e184950e11724999ec982ca5b92a1764e80fe77972334ab0594cf6a4514cd26d7b0b90a295e28a524ab23428a525a906164c594b725428ac79492756f)
(k 6 8 0x38657c5349d94539c33c47c47c7339c50cef5ec62c9d8514e7106c9873945316b1aae3863bc738514e7196ab82cccb5bcaf02bc788a99c259ade5ec15ed785dc8e95ecf8d782f8af2ad6f64cc7))))))))
(br 153
(br 115
(br 162
(k 7 11 0x708d504e9c29a8384699b24a8749a93821c15ec70b161c2365915c45cc0c134d0f59c16e4583050f34d8f1351b2528eb0304ad34c5dcb70c13bcc305f49d34c6c9c2d381675c4b995e4fc0bb3a460b32ee83e863c57ae6cab7a6e8b8b1a5f593)
(br 169
(k 7 10 0x58c8b3141de659ca17115a5b4c530469859cbb8ab9891674d5af2fc27c1750876f48b314bf63ceb0558d905f440916c79633acbf0728d92fcb338422c6c8be9a62da30415a4597d34d1f17708b63c788459b25f8699de06156962417a69aeac797743cc3)
(br 106
(k 7 12 0xc11de1826288793f34c2ea734bd05b9561165dada48845829a448c60ce559a6182166bd8d316e8786282f48d3049f02daa3916488bb8e65fa260a6956284bf0ab2dc5985b4b89666c8599a67082b48b1665c4364e51712045b4c4b321821e57d1471662042acb71de1de18a2cc77ae21b2728b6902de859db316d2cec1862d4d51de91cc2e25983148b2ace10a11661e6284599b21c23bc9927caf)
(br 190
(k 6 10 0x698a394d3140a5305891770af67c8791f52c2bc60834caf5d54705d5713154d2ac182698608992222eeb4834d1315ea384aa9a6291e0dd2dc5d4609a615e1c5182c997551ca698a18633e204d33849d)
(br 120
(k 6 10 0x635892f4d30bd31a5b4c50b389f31e6596d14d06088b27d8f14d2fcc50ab34d130d91a611e29a654b497e629d627a2dac48699350d35c54d0ef55cc3)
(k 7 10 0x61430cdd13f63426a60a7a1826342bcdd5d4060912264af37418a578c15b5930e918a3844f4c16243141ba62474a7a18a7349e8d2d981a6708b493531472a9a1ba3853d2544f46198227e30c16ec98408a3ba6628458c51867095e15e15e5e8578b3314c10a105b9752bcdd3942ee9e9a71a95d42bc568c5534d32ad8b))))))
(br 121
(br 106
(k 7 12 0x13e31e4582ee1a4a2902398204a10bd0c65c93e5781e4cc8d92e4578c7061ade4fc8b04798606c912479722bcbd34c0ca95a668af5244fc31c57b2eab8608668b934c2046589f2bd8f3bc304488699721163642f4d330c13f37aab8e606f22ccb0a10bd2e49f2bcc505784f93f6e4d90698bf5ec2bd8319535ea39775242e45f8af0d90af1c454c9d2f415e5c93e8f8292578e60cb2bc69057b2eb8827c452e22f4c155c9b)
(br 97
(k 7 11 0xaf04bb2ea995b0a68beb122fad3ab62da17d625690ab16d3057554d8f02fa37bae21c6bd5362c2942b8870dd1b24fb361821825c86096927478b1eab82f4d30d79063a42fceb19b0bf3ae05294314614c89a6c0818e6991e1562f46395e0c720c5593ecbaee0adb125d4d39a60cd66ca513d18f382ad86253d62c55d916042a629254dff34c54daf0b708747c31caf0a49a677b36cb82eac79a734c628b770d6f)
(br 196
(k 7 13 0x1491112e42ee399912bcc70a997726c254d285eb160498be4a8cb1532ee5eb1e17a8882f57b16732d812e432e605b31671a4af34c12a9e94d09f96e12a224d32f412a2f4b905e8d22dc534c531caf36455c59c1816cc45132bbb5e04f94aab8b3b02cf818acf92a17aadade0af1a40bd34c89196a989f63ceb)
(br 187
(k 7 13 0x2dc2bd431a734c1b234da52541b2a193e2863a46c831e31c4a88ede88911f69cd30a68d3aea69c0a47850cc919a3a46bc31c31caf66c2da534c552cd92945d462864d995ec2ded397534d8104495e31c12a27c4e95e6e86386399a09f2e46395e6c85b88f1af27c20c50d4b2bceb0b79a123c16e668b947c578a692a31c69c2de6697d5d4bd34d97)
(k 7 13 0xbd02288b3accd02bc9d5f45ecb3a8a6e8ba9991e22f6a28c736433427e4db7a27e0af4fc3f75c43863b4e16f6f42f69f89f8aeeb81c75ecd326c5ed1f2ded38668d321c0bd17c438eb0b792e669a60749126456f2bd8f1a43ac2bc558bda8a6e831e5b97231cd927d9b0eb0c7aea2ded385bda765cd30c99d659c31e75aea9a8699570c164c5bcc7aeab6817a6084d98b5d4cd3bd53)))))
(br 97
(br 112
(k 7 13 0x2ee28ae795e18e6985b4558c4ab6a98c7874b4ea2b3232e55c2f66049d53535028ce795e153605630af1b269b16302c88c08bb9bd5f57302bc8d634be860511057ac64ca7a0a32e45589d02bc9d58d83535e90605775353506258f634444c4afacc92a065d9b54da72ae2c61560af284d563c31d7753571)
(br 117
(k 7 12 0x65c13a5fb3619721cdf9a70c492a5c43124a971605835bc14358c699e209550c2c64aa9a5c85e82fa37ac677c690dd254ad93a1756bc12a56d892ea5f82546598a4d49717534e69aa61d250c1a673c9aae6a6a8ac784786997e19123c4e95e1a61d2192c895e6385797a1421455cd4327d77)
(br 116
(k 7 12 0x63d450c75245dcbd878ca997765d6f0adade5dda50bf1573bc5dc4495ecd86c9575a53d0699721a6788b98af31cc185d45ccd30d52bc6f08b17628a56cb99a68f85ecd34d58f0316479a62bc9518131d775343042f64698a2a623e458b7099534ad01658f22c599aa177534c763432463d6316e1a62dcc70a118e08b65cc096eb78bf0d51432ac2dcc72bcdd)
(k 7 9 0x29c5dc9f0b35b44d855d5331418d2f58f18f23d4318f2de6642f4a6ac66c82f58f17e2926256f34c13a2c6458c115eec822c2f4509822bd8f65c5cc605530629262bc50cdf8a1a1e2866357d2f58f34c2fcb98b7b0632e55d5308f30211e1426a85e85ebcee78b26358f334ef))))
(br 169
(br 117
(k 7 11 0x17e0bd34c2f42f85e8de65817ab7996778538cb0bd34d8f08b0e1664384e516f05e92a336adb1ec4856d6f5d463c524ecb5e1c24a97155cbf21c32c32d5704b99623d8f24c744d78b6b1e17d2ae605bd27432c5f8c717769c63d8966431ee09af5d49f)
(k 7 11 0x7084d8e112609d3849f05f9c224cb30e504eb1213a88981384ab31c26c6684705cb125d4891310604bd6f42f58d1125c85594917a3bccd69c5bc498604bf21c63423ec6b2e605a708fb2e17d25581624e134c30a6246c9720870fe4d465cd35bc294bf3941a65c89f05097217a27ccd65cc08988988c5334a53bc31ed996334e1aaab82746cb320bf21c2fcab395930beb320ef65c2aca539589384cb))
(br 163
(br 101
(k 6 9 0x1992e4b78f10a28b93bc7883acb91563c5bf27c1de5782e4629de2bdd90d30ab2da728699c28982acaf057942314ef65cd505595e3ac314f10f12f4182438b7050aea534ab39577)
(k 7 11 0xc52bc2de898a52fc5b4274cc8a295edf93e06290e2de5b91a15e2da5f8f62da4fb3613e1755b4bf0c90f61724f95e1752fcb75dc13e6685346085bb3627ccd28cef14917539a5f4bd12617b4fc2fa7295e5582f6c5a9a1562e649b4e1732f6a6b36468c58b69e52144d94b0d99ca5b8444a4a7e11363c8f15e5585d4b3a7e31e479266a82fc62caf18f2dc1ca57956a685e8558b7395755dcd3))
(br 139
(k 7 11 0x3345d815657ade6582ac31b862ce5d831857956cb9a60abafa77815e28cc73842e6cf8e13bdbf27c3a47284e9c22ec3a4ab0579364d4274ab8c1b26444e132c15e604e917a0bd2e429a2ecaf3942bcc09d2558e134d770639d239414d6446057b34c778644bd9a674831ecb88f2f4e52e4156644c708918e32ce50d33bcaf063ce54f434cbe93a2de7047285b59752cc738589)
(br 91
(k 7 12 0xb89aa2da72818d62d9b5c4b69c2386b3862c57956b7843c559ca6584f86697632cef16f3ac0ab14d65c89902698444528b3b025798e0d915ecb9130af2ec1728f8af25434c29ac094943c2ac292cb98134d6f31ce914d16f0ab0b98148f0a4a1e5bc33411e5595ec7b2e2ecd3065cab284b3996728c7830274ade6982785357d28a3f8a2b9e12a122529815bcbf3ad77)
(k 7 12 0x14d65cc095e708a482ea535d31369a8e12842da8984d94a98967394314624951131892e4bd14915e14d2bc953a4254e1015ed793a5354914d0ccb525dae611e11211c6588f0892ecaf63ce534c264a680e9535693266bc5295e2fd73050a6a53434cf10af17644ce95240c52bce90578e9534e1604c7))))))))
(br 139
(br 165
(br 112
(k 7 11 0x14e7289d31c153294c70a118a579960614b691a275972e416f28acb91a39caf34c31431c7d0c718a19f724ccae655c9d1113343358d18928615e62ada518cc832c9d2bc09939c9d34c2358d08b18e34c1724695eb6854d11334b3)
(br 87
(k 7 10 0x2ec176559a614a638bb860b3e7380ab1157705d956469a619f34ce72241975ccab0598b9a9a3e9e21973a4c705c94677818ac19972cce727c65c638d305599e0b4b2e2ecab34ce509f1a67782ad970ab5dce75942842842acc53bccb)
(br 102
(k 6 7 0xa6865865b7e4f834d730a118a65aee13e34c294cb54c28a2c66789f2b4614c15943bc31c8f06902daca558c133ce5)
(k 7 12 0x8f3041732acc133c16618257c8f26c28c6c957314c71a609d1565d82acc52be6087057b055b165f439b3e09b2ad970c51826782c2bd93aaf9a6738093294e73046e833cc10d9294f15140fe4d4bd86093e6785d8731895ecd302cc4689d1fcc10c11166783142b44e93647826ca3166cb98e17b05999eb2b2e699d20b29766d85d99e0bd881665111962f4d33bc1a6b795f0534a132cef394b9))))
(br 183
(k 7 13 0x16d5dcb18e199730c3125dca31811bd70cc34d40c355cc115f31c5785c58134c2bc31ecb8e911e609de0ab8cb37a4e98e1861861bcb8b5e578c08604f49b24a97134ce11831463ea698c798162435ebbaa672a7a1a623acf870cc09a6c581565299634c8e8c0aca57a8e15e18657c5b98e302698669de0ad6f4b69e2a4819a478a13042ae5f4cf1972fa2b4d33c415ed7830dc5181584d338545)
(br 177
(br 162
(k 5 8 0x1a6066b165f81b6c797662cd33bc584e106c8dd1365d8ef0c31b2304d30d3384e7)
(br 166
(k 6 9 0x7292a19a3943949d5f41b21a6ea8629de4a8e52e40e75f4b898a1721a6524b898639cd90bb97272ac21810ad6254905688b2fa284c35c4f1)
(k 7 14 0x1a630b1a2febe8708da9ca32a0748bd75472b6abe93a11d072b921ca60afada85eb421a623d8d58417b634be852baa4a86359766434c4986999e16534c6655f2ecef1c219762417677aca729721a602f472b6abe98d33d8917d0b999e5e98678a862fa5942ece70b92a61b22f4f130d3b1a52a60cf9736f4bd3c549)))
(br 189
(k 7 10 0x17309730c33c4eccb0cf30ca306798614333c514cd3bc36450ccf3c44ec4ed8313b28c15667a867297623e186bf851867986ab83749e94d30d5f31c1768882f4708c3274e7030cc57241866cb66a687285b9c23356705dc3997623ecb95611117a5d85d85eb2e67986a183bcab0c63023bd1d063d8b2ad6551cd3)
(br 171
(br 93
(k 6 8 0xa1982be80b6e6982678a299a09d37ac98a28778af274c339c3645d4cf3c44d44ec4ed9324c5dc4ed9328c2be6d8cf50ce5)
(br 81
(k 6 9 0xa999e2a6418334395bf604a997e064b2aa986489d2d2d1afe1af1af6ece1a861af1d4644f10ef1c2a2b46c781dea385799e4183bcc10e91dede8609ca5fb262fa54cba8e503957d50c2f53530573)
(k 7 11 0x5ccc708f9820e11d44798e1ce1ceb995e09b1c26385382e67094e33c432bdc3027cc124c538c70e704a97e25d8b1755ccaf1cc2bc73cafba61823851f19e1536f4305755cc15e498a699ec7916618182d7ae6153395930c32a64b8384c31615ccaf051581153294e131ccb)))
(k 7 11 0x2ce31e0ab62c66872972b3a9a51c5dc1892e4db1863a6644ab65c59cbb50c2eccb9471771ceb3a8a0c337aa19475d42cacb8bf27a23a594a9a8e1723bc2ca5595ea18bb95304e8ef475475d42cac585d99750c5f433daf54c2ca708e759d451452d21b35fd5b31d93))))))
(br 202
(br 97
(br 177
(k 7 13 0x50ca296105bc4e8bb19c5eca378ca9a7a2b62c2a288a074afe55d3d61405cd891a4c572431262ab611172421e21e1f5df3bc692b69e817677b66a197a03a4d973c51b4e5841d2c79572c2a2ae234a32426cf117b17b7243c4ef9813923495b37a5e8584ef33450c47c7586a9d2458bd3742cc748a28605a75c5af4f549)
(br 186
(k 5 8 0x1b343c0dd735bd196a9a6a0bdafead9575243ac43cab863d7b724531532922f46917b2ad43)
(br 105
(k 5 7 0x302bfaa61732feadb3ea28c79430d9292afaf602f4a32acb8a7a5156f)
(br 87
(k 6 10 0x28604eae65b5350d988a274bd16128ab882c2b6a6a0a1b66c89652f5e11452fadeaae0c49565c53d0b0b1e31e66d355156f)
(k 7 11 0x8d5a50f17f14363d7b063a7ab785150f15b1a7286c7af618f1565c53d5bc087a86c7af60ad5145c4d50a29535cc8755c2a6438b313d2aec7adede91617b2b4b08b7bda302392bd96f4f44f58503922ad7b4eca1b9a06aaf65bc694f4bd037ea9b0aab81aaa1b1e5fc5f4a2aaebd96f6f443c28687ad237e5fc56d5f5ec4f56f6649d)))))
(br 162
(k 7 12 0x1912869e84c9ba17f47ca195a2e252413f62d930509aa2b61939c5bc7384089eae2a38b4875af69db7e39a17f1b55cd99204375350dd2e6a4b360b9b16779431932de69aa6e2815ac8ae21ba9a85ecb99ba15a66a92f681aa19a3759b5ec50d735241babda6a142164334b4912b8bb223e3324d4b8b1650d61)
(br 184
(k 6 10 0x6647b8afa7e0dd3b2428ad0afa7eb091a15f5bca481c26991357d3f057aae16d2bc798669c26ca8e6a87893d2921a6161384db4fd9b07597b51c2c26f4af1315d55706c96634d3f39c4c4b98baafa5a553)
(br 85
(k 6 8 0xc787b90f5a55319f1931eeb4ae61e64fc19f16c67c7f34d470659ca17673a76bd87b889a7e51ca98a38b9997226a9c4213f66451ce57d56f)
(br 217
(br 52
(k 7 12 0x314276bda3e27e5d53117517d5a5431690f70b34fd7b7a42bc50cf70f75ecb48afa7eea86f57327e13f3c46caf615f734ec9a95d5fd2f42e6ab86a8648d53c57b054d435cc724789bd2dacdaea605490de839d4734d7b0e715f67c585810ce64d3f6145cc6056109e9e21cee29895ec1ce878c5b2e0f12f58d5d535)
(br 30
(k 7 12 0x27e5a417a6286357f2cd7b17b2b45ccbe93f0469651aa5e85f49939c4f4855ecb4bb213b5ec9e8b4ada6358915f0bb2e65f41b2d298d62c6286da3eabac214924415a6a83ad4754cb90a999a2a66e91228e24c374bd32575)
(k 7 13 0x73b021ce33659afe28e28eb995f17f54d7515f5a43cc39cf106da86b084f8e75f431c70cc99b60e665aa6ab8165665472e4638798e73c57b0c795f50ca38a19475a45d42be9d862a8e1b22a6b4a864f4bd07bada5cc2a687aea9a85cd532c23c54904e8ca19ab68a19ba72aae073ada1cebaaae1c32ccc7afe16139c39d812eaafa7e1e221457c990f123428eba82cd0f0f331c9f0679e246b361752e56513b6241ee9d94713b4fcd55ec53)))
(br 228
(br 52
(k 6 12 0x4c5730beb6a0e6b2ebd9738046ed897a44fdd52f454c2da489aa15f2f4f15246f42faa3ad218b73cdeaf617b57d3f6145cc36ac09d9312bd8c59535d535)
(k 7 13 0x1321de3acb91e231c57c4eda718e3c58909da3e1cd31aafbf60b33ad471991435f478b7e2be2e6d38c71e2c493e13217a6c89d8ab8bab4aa3afa738192deae615751d7518519351ccbad2a982fa1d6a98d19b5316e7ae64e8cd8e72bc7b8354c4ada9f827e5e98a19ab686a9baba855d3b02f51f55d47286b489d84e88509d26444d75078a1e31c9f66c17a7993b0f10f32747b04e9924fb1214957ca3832cf74ecd55ec53))
(k 7 11 0x1750baaa64882b58d1ba728af973067ceb51d750b097f51d6f073d9b5fcafa7ecc85ccc0aae075a8ea9aeaa489d9931473265984fca3ade0c539c66cdb57d130af93b6244f863aca2f61e2ab9ce7981d6b7b362de5d57d2d2a9839ccd989079a8e1ee9daf628e4fcef17527eaf97a17513f5ed9b2bea48cd85bd912be4e8af15f5d5351a5df)))))))
(br 177
(br 94
(k 6 9 0x15e17e5c8698af0b0a7a4e9ce1461315f53d04e976a19de2fa0995f4458a14f4285490cf05799ed98c150c7246095b4ecf1)
(br 74
(k 7 12 0x2e58f2be28a5ba3e143056b9a69a8a17634cb933c34cc58732bc176af8a285dd1f2c2a69a647857cbb0af84f5cd304bb33c28a6089315e699de06c91eb08b493b1ba3049d0d354ce70478a697e5185b811ec7926519a604c8da2764691e29a2249d2bce108f14533e57c778ae0e763c31e77bce498578af91e5d83158f56c5fc695615bceb)
(k 7 10 0x9716f1bc2765242b462ae2c795f171292b791e1d634cbf1450a34f42bea193d0b9aeea28da060a6218274a7ac2851867c57aeea6860a7a2e663d455c4ef15f157060aae9e85f5894ed851853025ccaf94518f56d4906c9610f11aaa6869a921572c2579b35158f14957c65d535c48b)))
(br 183
(k 7 11 0x18d65cb68458f108b2bc37e5186e9166082857554d351c10af3a40e162d61161115a50584af1a6e78abb7ac78ab9921c22f49a8b08d2aae18256c1974c2f51d0a167c9d4f41167584595e2342eaad87492a5b8694b6892192274a315b1716f4b6aea69a921aa1a67485dd6169430430411322c2fa4588a749a6d384d4d2b16b0b1e17d2d2e296127545)
(br 171
(br 186
(k 5 8 0x19e3bc63b6a286b09531c313562c50d5318d0f170c63553804a10cf0c53ac17aa194d3bccd)
(k 7 11 0x5154d14d28a14d384385e92541429e97a17b74c5cd9f4d40994f49ab92c28a286391f176bb8c2ae6de93a0cf3cc28ae1b3619e6fc5085a4b89aa458a299ac78316b496d24c354bb4ec5145a4b69164ede10b89aa2e2275456f4af078a6a1462ec459de26a4ec5b5e10af976116f0b1e1b557dbb1141462ec9b32408b4f4bd0dd4d41429e93b0dd4d585274c1))
(k 6 11 0xef2fe0bd3c4c58af143276cc8a1aea17d19a5d9970bea3eb48cbaea1775155b17557cd367c19ecf834cbf069a9a77ab61732ed7f13b15b664ba83648b13b27c5d59f14d276e797629a524d314d2e6524c757d7b))))))))))
(br 164
(br 117
(br 174
(br 162
(k 5 8 0x34dc5364342cb82866eb42c38548d796ebba7602dd97704509ba0e08391025a834dc1264b736565)
(br 183
(k 6 11 0xc31b616d6b46b4cd96d65c35a5b8749b68eaee30619d65c0871f5c134c2f4ef5dd6516322616536c1cabb8ce837477b3ac4ac6e89221928e8325e916ab6abe1a14745b5ad15f44d47)
(k 7 15 0x179181325770b51955955f14d0186deb42325774eca38bb864d7743c32a2ca4c874992bb8c9a8ebf96e27626c30e6bc8e94d5dcb7624324a389b0374c31975dd0f2fe5baf60a397a6d9de2e61736ad990e19665cce505b9323a4c486d86ad7b6859d58d5f4dc57c0479971bc5a95250d3b17b13e30c5aabe64835e739e61d2bba8e78835e5ecb6a22bb86247d17b2554d16d51d61)))
(br 188
(br 120
(k 7 12 0x3243259d0c90cabaac48988c4b2ad6869869992de95a189302c28bab2a189615ad030cad1931f575197312c2b7a17121432c55061dbf65ca19526259d2f41892d47d19537e43cad5b44c4ca84589f2f6274324ad6743245aadaaf824ccb1929d836440b1e0cb2b4930c33241766c8c92954d)
(br 183
(k 7 10 0xc7ae2197197154c4b3a5b416eada6a0b76ac16d2dcb55a51d5dc312d7823cd30d335e5b86bdab2d26196a0c097aceaf6af8334a516d19a6485dcc72f40cb274bd0549712cc5c53307b8cb67499324870ad0bd14e7b9b60d32d466c23c6db0e1de16a69b5a196ba8ee2c65d5af30d53)
(br 162
(k 7 11 0x5b8c707936d65069aa61b60c334c210619a65195ace85485b8bd9526985b84c95263a3a33a21454840885042902ce96a19d214a51772a60845cd1f59d382695652641bf265655b4d90a30e214e2a45b827cb98f25285a83cd3b22c812b4cd)
(br 155
(k 7 11 0x625955d418653477b1e15219a604ca9dea9aae0b55dc62415ac4b7a312ce865cc49863125a8c4af65ba76056b7a26d891dea9ac61925ec36cef06253b2eeb1865c5f97f4ecc7af65baca16a332694bf98919d17a3342f4c92d5630e50b1afe394bb06f0b32ddab5ed5f)
(br 99
(k 7 9 0x1debbaae19230e4f82f59d29613aab96a186294c0af6af8b28adaee0c92d4674c3aca2caa58ceaf6afb323124d44d45a5772ae5f8c3866986778c395716d5d45b54b5fc5342f59d0a6b92c385a9772daa5861c9f09d2d55757d53)
(br 78
(k 5 7 0x1967282d4d309930a6597a14217e32c9916a13e33a474a930cc9050a2213e4cc810c3324cd)
(br 71
(k 7 10 0x8eaca568b534c7285a8c311d2fcd919717e5342d51d0699c126461834c991861d861946569921695348886e58f5d40d36bd97087aee63d6d0c7ada50ddb1752220c91e4324a90bf204ad7043b08889f294550444b513ebb84faae0d35a58f28ccd)
(k 7 10 0x2ee69816d2957f32ce50c31b6196529b20b52d28e86647b8d326434cc32b4c90ab8972662d4c90a69de57ca533430c7282fd6d3641325488e94a0a930cad32415a6d8c90bf19629a2da8893e5299a3282a4bd02eacaa1e1162d5932f4d30bf05f96a0fab297a6c8d899926610f2ccb53241c4888ad09f4cc27c8b33481))))))))
(br 153
(br 169
(br 119
(k 6 8 0x24cc70604a12c4284e519309d284bd32c7541f472b5269813edc88163c17e3d8b113ea382e22e82a94223d9d294cd)
(k 7 11 0xc7b72ce99529a1c54c45fd9561427cb7ae20b78ad7559d29a35e2ee2c617dd51636a57f26d890c7b0e6bc61cbb8d797e0cb64d8f5d46bca29815bd3519d0cd4442ccc906590eb785ddbf2de63d690d899a32430c638ba8e52625fb3a16f3f26acbf13e59b36b6859856ade2fc5bcb6843aea2feb88bf8bfada3aac4bfe16f625e92245bcd78b7a622cccb021c4d11e5f8b885e90eb786bc8f6242fd7f2d4d3))
(k 7 11 0x61ade0b723ccc8698c706999a478cd9692dc2ea4e8c730d6f5dc0275bd2ea61adeab85685dcc33a45bc18f30d8716f66d776755b4d45dc30ebb8699ce31e1a6624b4aee1a6c0845ada619e24dd4d0cc85fccb34d6926e2ee66c0bb96e4eb3a5b5695bd47))
(br 97
(br 202
(br 162
(k 6 8 0x1570d356cb0837ea1b0e31ea98a9aeeb481d254aae31eb19350d354d710b50d32b409922cb71a66e81de449b60d3224b733565)
(k 7 13 0x15f56c1922f57b06693aabb6a02747d32d0f17556c2d254a762c62c6f48306c39630a56ad9d5ed5f3c4274275ab17731e3258705493a6643bca1b0e16a594d35a46bcad9b918321e3bc43d7718363dd3063ca13bccb18f595750669b631e3243a4651d3274a909334d6354c14327587035660cef63d53063dab7a55f5a42b69a9431af16e2cccb0bd595750658d354d635840ef5c5bd1875ec33a624675712a465cb758c1632dd655d537))
(br 195
(br 105
(k 7 10 0xc795a4794308f2f6af85958f0ef0ef59411ec7b56a98585ab57c9313117b57c2be2c24497b1e447a865384784317b29d971750bf1de1de3e87791ece824c750bda0163c8b1612dce956c23c0cd35a6048f5ddaf0478b508f5958f0990ad23d771dc2bee19815856f)
(br 91
(br 68
(k 5 7 0x8e8c919a2d24e84e8d9171335611ed0b8a3a1161e5b9374594b899aa282eee097f59537)
(k 7 11 0x12e2bc1d2ad8570548621ba248d645850d6126e5d45949e96d09ebdebbade1653a54506c8dd584192b798e0dd3a5450b1a7a5fd377d4550b51b614a15b5149b96a6c81e4950ad9424e9921420fa4e9ba29a36c29422cb536413ab799213a18e509bb07856cc70a508b2d4d903c92a64831ca1375f51bc3465a4a18c797f56d451352be2da17723cc70c7b46a2acab789d9774ddc1))
(br 84
(k 6 13 0x6148e8748b30a50f26485358915f32e5fcd8b0a5d4650c299a09f6bcc9275530a68a68de24d8f0b6b3a2cc98a6a18f62463c52ae26c859893324f1063d7155cb1a6e1b9342ce96d0e95c5450af976294c7)
(k 7 10 0xad0bd36c658274605af1f4749ba2ea2aed787709d5ecc90dd17a3244ece915436c60c5d8579af1f4514e93742bc5ec9d3246316d09d36c274dd19716960c1ba5149f2ec22c4b8af5bc630a694a3245d55328a2ea23c5d5ef32eb782ecdd0a533561155430b515a17a6d824c7d16a2b45e9962ee286b082b4348f26d82b453a8618e5085d4a123ca5334ef))))
(br 216
(br 186
(k 6 9 0xb112209baeeb28879812daa9863d5332e595b30bb962e48a60a9a6ac08d79a91a6142549435dc6910f29a0bb1f5bd14d6a434ccd15360571)
(br 105
(k 6 10 0x595ab57c31ed599754ca28afaf60bdb3a3e93117b0fa3a49889a1430c63bb5a2ca09890ef18862eed797b65c13202cb515f5ec18f02cb515f5edab37ac082cab4aee57c1dd5323d6f)
(k 7 11 0x515574d42f6af87888f63c6b1262a626aaf8b886ea8ac7ade13755c08f5958f18f54d6f6f45bcc28b785babec081ba23a6a286778b75841925b8a91ad29aecad22ae5bdbd27416163cbbaae26a18e23d655bc5a45dd5713506496eb2adef0831c47ade28a4dd576f4af16103e89d14d9d14325435a4e89b84e35a1776bd972556f0b289b8bb93a29b3a18e274955ec0bb6dd7751599)))
(br 105
(k 6 10 0x10f3c65ec21b2e2a65fcaf92621e57c63cafa8653823d8f2bead85a5772be08f1d2648b0b1e15f6ec50dad89c6d1652bed28181674a35dcafa7a0a9b02ce85b8b1916748afa6216a2b48f5c56f)
(br 91
(k 6 9 0xaf96358421ebd85dac69b858d8f0b69350af2c6b2b3a585770b2a7658d7f51417b254adaee2c632e5ed1d5c43026e95b4d434ac78a1bde2dad68b8b2eb2858ca157d6f)
(k 7 12 0x5789f274605af37447856a6230a664ba8af116748ab96f0c293ade857d7b08b5bd9908b0bbade87aea3185e88f13b3a45502749f15e6e85150f30613e2bcbb0af5bc63075d8f25c87887ad216f254a2b5e2de664b1abe2aa862de0cd5c4ad15b2de19a568ba8bb02e99a3c94ece85158f2ae5bc27c324af2b41111e4cd29d3102ea3c99a53a861115ec2de515ab2c6b88a6aea5082ea9ba9a13e6d8c73a4a9))))))
(br 90
(br 195
(br 91
(k 7 11 0x408390cead2548594afb3a50cd90c18cb5bcc90c70d34f4e90b2ab64dc60c0cd23c8b10279ade26e05891e79839b06b7876e082c657d9d27a26e8e9b226e648de2c24f45c49b96f4746482fd3b0ad5bc9b840ac26691213a2862756115f16f5dcc71634dcbd)
(k 7 11 0x3c4a932c11e549350ecb1e6982f4d30bd32cef0659529d86983246f31d5f24c13aa982a5b331e6c88899a2a66493e1921920cd18ee0abe19aa18e20cd1e432c8b2a43346493614e2fc5786489323cd33cc2f46982a469b6615234d8f364e7))
(br 202
(k 7 10 0x2a62a6b8b7a1924e8638e716151caf06599214354ccd3dc1a6af9991e219216e66a6ebd834d5f33233a33ab69e2077a8efe8c90ef1a6c7aa618f2daceac2b48ad8ce8c957c0b757cc94dc0cd445771ceb08699710cb0a96758f034c873dc32c57cd324db354d6315315334c788ce8b8a7a6c852834d771634ecb733545)
(k 7 11 0xaf0b727421e2fcbd32c286c78578a526c6cc5c4475ab63c39d632a46244087913b16f57c8b15e5b9b211d2dc27c9b0af9e25bca9a6250c2dcc093d13a7499215217e798a28649364f87b85ed5f22cb733415ea18d789923c5bc5bcd784a9d250c47aee08f5bd5f2dc2a6c78b1abe4985e96139cd3)))
(br 83
(br 202
(k 7 12 0x66ae21533348f10f3262da336b89520cd54cef0b093a2be9b8de8f71ac9b6741962f5531e2989430bb8e9a8eb08ce8cb3a610f1dece8c7a86d5aa614731ea993759575067459abe9b81a6ceabe78af6057cdb28efe81a64089d6758f54c2be4e847b1e2be598668bb50d610b318f17b57d9d3c5690ab8bb1692ca358a10c7976a19ba1321324293d0a1374d90a517136c4ecb733545)
(br 161
(k 6 8 0xd9065276222295533349f0d33cc0d93cd612dc2f4a28668bd177684166668bd6fd610bd0b62ccd28ef5bcdb)
(br 152
(k 3 4 0x16e728788c72f42dccd)
(br 89
(k 5 10 0xa988532c34c639ca2ca1b4b98a99375345c4c4a7a6c86d97a13e668698699b22f4668862a657dc3)
(k 7 13 0x34c7885bcb73642dccd09eae25d4444778375a32dd650a9b2e3bc5bba65082949305b9b2798c98d305ba8a7995337436c55caf9262ca57d1315f38655c2f42f42f29ad29e618e1964e94d0ef63d5373416e49a6e1a63cc2be8985e94d3cc5bd537342ae7997e0c09b627c73aa644c4ecf310c57c57c77aa6e18d612634c57c4118f2eeb684338618e3c46c85b99ae685ba6e47857cba9523bc57cb72859d)))))
(br 110
(k 7 13 0x698a296e2beec8ec8e7302d282fc9b55c2bc2f49b1a62a42ee8795f2dc126638b796edf84dcbd0772f6584b76942f454aae1352dc694cab120b7475810d316337e0f2d296eb2b5e3e827cc703193e5f8595c10b29a63796e7485bca296e508b681e4b758543)
(br 100
(k 5 8 0xaf8474b6a96cc8c29650c0aee5cd570ec95736d6354c26a6d8b74dc166df8b69e61656fc474a12dd6f)
(k 7 12 0x29a2b45f82749130229a23ac29521b62cae08798765ccad31c5ec0f256aca69865857c9ab02e0889032d5362434c638915944dd9530256812a52ac2a682c5610db31d6d3942c216e5bca993a69854c24c7d6742dcb31852ca4083dcb3274db02dc5b26ece854ccb4c45098e5e85949b96f2dc1425b981214528b286dade0cc82cdeb6747d595455b42fc9b9615345bc675611530fa2cd372f4d9)))))))))
(br 162
(br 116
(br 174
(k 6 8 0xbd8fa1b24c96e1b60bb932cb97b2dd3b0cc8b51c1374991797a42864c9b6b28a186e869d952a4348cc932cb8ca9815ed6b)
(br 110
(k 7 12 0x5796e16e6989aac260499809f96f1f4b734c5d86998e8e83029e82dda55fd3f0d343c58c4599e4d8bf8638d31cc30eee84cb4ab295eb582c41e5714d40a127cbb1692ca57a861761166383989f0cbade58d652bcb709503c8c7254b70369622648b34cc3)
(br 158
(k 6 9 0x1b32f6654264dcb4ab5832ec3834c58b725a97b5ad691530bd85a9a52f66993217b34cb15ad810d3ac630e30e778d354c5fcc3864d3f34c0e22a5b532abd86d5631b561d975ad71)
(br 78
(k 6 11 0x9d863823abcb4e1365a9a6a984c85d9aa0caaf25848105ba3a604b09320bfb665ed810b55a4b134c177062d38b51972f64282b97764cab0d336c69c4c8898af2c4b731d6b)
(br 86
(br 214
(k 5 6 0x5a85acd316b3bd8102d56b695710b518618631e2cd87704264124c30ef18e34cb569565)
(br 206
(k 7 12 0x13b0c316a34c65ca954c32afc8a91a632a6e5971b90d38057b1c5372d2ad618618e0a330cd356cb5a6a17b5ac58865ca90b5c02bd8b16541b63bc69aa64ec1935ecd3064cd35eddb5adb95a454c0d35ecd2b8a6556b60418e27e226e0b2e1762bc3ccb585ad3f66cc70b598eeb84fcc76eda52dc5ac5a8638af30cef1b11b12d20d21692ec79075f918f166e082d64599306f37675cb71e5a534d65)
(k 7 9 0x9b34c63816e638c98b734d792643262dc2a4990b113f26c39916698798549320b76948b31d6b0cf0cf2bc2dcc71711322dc0f25baf216217c5ac9b58cd330c3d20426c4d28eb8c6dcad60a9067952bd8e28549b6d2ad6b88408690720b130dc103916b205a5595bd)))
(k 7 10 0x1810694675c13325b9b2b2831cd51522943542a45b98e1530f363c49b262dcd32657905589364c1522c4d32dc36c699692ec2a45bcb727e2bc2f2549a66382ecd509f96f2c4d30b131c8b0bb1aa13f12a5b98e3022de4599316e69932b582dc4f9321325a46d5712a431cb10d317b0bdb6ab89524a81f571122264d50af0b791f1364c9810b75c4d9294c3))))))
(br 120
(br 86
(k 7 12 0x5a4b6b6617634469b1e0ab9636ccc7adab88688d305fd6d354688d30d37149314a1162da6a8549a234d8f54c2d20d691ac7ada6a8549a29d82cd870ef21eb185b4810639de6b4b6ae268850c77b3a6b415e77af25c418f18722dbf276dc9715b4d50c79c528623d9d2e260426c6182a59d35a372b69718048b0c79561de2b69f87991629c9b0e72bd9334d6b)
(k 7 12 0x13b05c4b0af630e5a5972cc2c236ab8af61aa7782ccb134daf0a90d89aa7781f4b134c162698588b53bd61069962c0b3ab5a7a0679025a86890a37209a8779025aba2248458dc99e3645d67433a2d56b06758f16b2ccb14d40da94a8ba3eb8ac22e21a6a98cda762fe4ec9301a645b72a9846a76c780c3b7ea199d24458b725c56b3556d033ad890217b2d5e95ad5d))
(br 119
(br 106
(br 181
(k 7 11 0x18726ccb1b92e26186e4b898618658d570ab4fc8b055cc322ccd0b70b51362a6669962acf70ab17109b0cd6e4b891219a4096a09b22cc984d88f1711864484d9026695a19a5dc19ab4826d871ad9d05399aa18b4a62589a626e332bc8508498a1244590b6861b62188bcad226e488d2638bc8cb1ee2da3dc659f5154594bfa7e2f25857302f2d8ae6b28cb1a44cc5bd3f2e63dc284cb1e4af)
(k 7 10 0x1a25a429c68af20d7b9ad0aba09b20457a2e0c39792b5a516965430c58ccd15e2f269a2eb8850c224248d2922ce95a048b427f47d1a10911759d5740ad674bcb621862bd991170d8a62326ceb0e48ada16e14e6d99ab2826d9319a0d488d58cbcb0e498699b606d99a4b8559ee2f23346e45e47930cd363d53))
(br 102
(br 176
(k 6 8 0x11a8eb6a73430e2ee47aca07769c16e408b122419e77d6d23d6b67429c688caaca3d216a40853b4218723c538690892bcb15ad43)
(br 86
(br 181
(k 7 12 0xdf86988117776d69181654d083cd3f13737675c895959d0b4b2e2a4d28d29875b421c549a56bc8f0674fc9a5594b8986508d2847197734b687bbb61864dc33c619a6d381f5cd5cd790698bb20461da10c33421a62bc813cc0eeb496d2c543)
(k 7 10 0x5386c5cd0a934ece8c78db5a434d6d45c2c6478a10b191e284d696d45d7106790227e1e650c39143224b708114b2ec9f8d1034d776748f2f231ea19b6b2809d28cc30d32058f0b68ce1e4a50ca9521a2b69b103c9863459d0c314e4794336d53))
(k 7 11 0x50c392c42bc5882d4d333c8102861cb9ab2879ad65b813ed08549b68b86daa619e36c2c4b759416e409a109fb424d8c09652da58ad60b197628d170205d13725482a58f5a431edcadaa984dda70a9054b7244ad22ee61d6d5ac1865085b8c3225651759d)))
(k 7 13 0x41b3a4286d0d0ad6ae87445ad812ca5a81623e96a0d35ddc51c430ece8ce94329561474362b886542d6feb62b8838aca8e8c38833022a6b48c39a55959d0d2ae2082d6854a3a16d58c2d2bb90ece91e1ce2da13ebb8c730c528146e7869b2ebb85498e8e8738459d31351f4de96d30c528146e7aee2a663a3a23815ebb8c730c5282a4c74748f5e45aca985aca9b3a4742089aadabc9691a51862bd6550cad)))
(br 115
(br 108
(br 182
(k 6 9 0xb28d0bca3e96647c1665785ad7126c07316b2ec7d26c991226a82d56b23eb086196b2a617f1f46e8b5826c7d1bac3922102174b55959d)
(k 7 10 0xc993318f2fe2c2fa899b4eb181022eb3a2d611abc9321a758cb765c1ed594990711713544c96a2ee1652659757417f2547302cc6f5ac63c8b16e5aa7a0af2d42d49b234d3058cbb5dc5a469d634ec33a8e8dd0b30d317e2cc81684c785fcd309b4fcb759406f34d7f0bb09b34ccf026daf2ec26c26d3d2cd3f5ad7b))
(br 104
(k 7 9 0x19d5b4368dd16d2b413e5b4a919d2f25b86e8ad4d4af17919d15a9a85a48b08b32c4fcab2dc5c4a92d42f209921d9d1f42feb2aba1521025a8694b715223e4a84996abfa3a1775c424d7f22608b47c43c22c195e45dd6330c594af2b4d3)
(k 7 12 0x16e61826a459865095a23a2c64d85b986ce97626a5b43e8a12bc244bd89b09f9165b84885e5b32d613b6cc49867ad6b69360e61e44d8569225b97616b4c4bc8b31651266845945aad64d81795ac8b13e3c96e57809b0deb8ad65985993a2e244c5ac9b15e5682cc9d1712260f2594af045aca4d95a4085781168b90224c2bc9fad64d9620b31363c8a9b2613f26c54c791d44581875949b47c5953f1249934cd5)))
(br 121
(br 106
(k 7 12 0x27e0f763d532762f2b589d95317f33661d6b26c19eb589d87bad646af608f1b6bb8498669b6b2830cb6b1ea98c9867af62cad288f16d0bf9bb595a50cf1ac2b48f674334bd96d4c45bc2b4b999abcad669836c4fd8f5949d9530cf1875bc2cd3f18f18f61c3da569022ccaf5ad43)
(br 108
(k 7 10 0x15d08116b574b515d2542f2a1847446ad6bd8bc8b5965684b8bb2428b28b59522cab6830ca7166a185acb2b4216d54c2d459ad64090ace816661b425c4684b8acab085e5c52762daa98639991432bc9f84d8c315e69ad60bc8b361c16e59872f98674d789f97b61cb76fc61cbfbb216b3da16f44cb5ada3e88d16b375a559499)
(k 7 10 0x558ad3dc9f826d6b33a040936b5ac21532046d84fc9b11e2de45ad6569a605acb734c990e4b1e0c3265a558434c584b115d2a4152b6961334067ad6b699a2d610e4d8c319a698d6ce830cd313b2ee15a328ab2bc66a3e1d92d661830c8b05495e5b9a618627e1fc678af5accd50cdd)))
(br 106
(k 6 10 0x11619a6d8b596326d6d024cb51a21a26dac65b82dd3b17305b95ec3ad613b2ec61cb736d43058d6b04096ebb82fed9ad616ebb8e614e43a3a14e20410eb591666833d6b26cd3)
(k 7 11 0xce9610ceb4a2cab695a15a0ba234a192216d1a4b89125381772dcad334d111f2862d244866430891594990c7aee1435a53b14354c5dca993b2658704f97616e668bb8a1a76579a22ee13216e57a76ae8498334ab16e698b682ecb758ca982c49b19a6985dc2651d34ca98d6ce85b94205796e33cbb18736d435acdd)))))))
(br 157
(br 120
(br 97
(k 6 8 0xb58274c95a419565d6b1921a2b4a1e35633261c5ac4365c25c3a46893e5daf60a50c626c5499232e04dabe479760748a61a4a92bd6b02b4d12a456c8d63d63)
(k 7 12 0xbd8bdaf20b52cc5dada27ea382ec8d0b31762bc9b5ac0b595d2049b2cc5b409b654b6902b58a52ecd909f9560a52a49a96668868816a468b59366a84d491344bb3dc1922bcd90136459669f89f95e6a9e605ad975ec2f6b495d2ed130d116a574b195e3122a443c1fcbb2f421e2c68fad6458b58d51b25a81a4c4ad63255d26ccb))
(br 106
(br 159
(k 7 11 0x1ce36c30ec482d4f36143641667396ab685adb315661d7b2341a369d651992c616ab5b0a0b5b621e6cc96a1b65ac910b5b0e6cb1217630e335c30599e639cb50e091f61cd95b428e05f6c56b39d7b26c3946c8688b517b0d160c8305a976b18b339c5ec2d5a53dcb7)
(k 7 11 0x5b9ce34632ada9c357ca187285b9ceae82bc4dc9b2d414e30e5d8c393e16e5dc16b6fd873ccaf50c51c5f85bb1eb6ad27b827ce90c393611ab58b739c2dc4f83cc9b2fcf75ec17e72822e5f8664e1a3eb59362dce706d8af96e7392e0d932c09b5ac5b9767395e0c631e4689b11f0d163cb705a92e2bc344bf32c67cdb3dd63))
(k 7 11 0x13f2a4579ce04c9766d9d205dc7d142658d143c1eeb6ad219abd9ca1ee2dc5ad892be18727c16b254d939c27c5f9eebd81465b95e17632e2beb29ca6d83643f86c8db0b73a5c90dd1b6ce97673809b2f4cfb126d9eeb1a6e1ce06899233ac7ada7b8c3979061a1e087b3a9b887b0e54b1231e5a56d0db18625d5f58d53)))
(br 102
(br 114
(br 104
(k 5 7 0x28e4384394a0b131c595630bb0c728d772dc152286588c7023af22cccb5b432c23cd35dcab)
(br 83
(k 7 9 0x5294702d9a66d9121b62dc54d331131615b56b1e454ca918116f177584791520ab16c508166b09563c812d081b6a98f22a6548b28b08b29561b6a98f22a56d07930e16e1571c461d7536c7f5dd11054cd321c2ca2c8b2ad6678a3833d6d4443c9562dcb1)
(br 153
(k 5 8 0x2da16d32c2c4d354c870a90509366382ea6856b5bca99a6558354355a116d2c56b02d23cade658c75dcb7)
(k 7 13 0xb48b6aeaa9c023623626aaca2ea5b428448aca09b99ebbb2a888bc96506a9a618ebda262d278c65d532cab18ba8ba8babba778b786659d5a59705d99e2dc55af6bb84788d11222248855d532a56d6e436a585770bdaeeca82ac8d15218e48ada2f628431cdd922b2b420449aadc98101cc390d5235b90d891ad0b0a5d41226aaca2f655d6d0ab44c2ca5b8bd99eb1858ccf08d0cf156bd9571e42daa98b58a51a4a95e48b))))
(br 123
(br 104
(k 6 8 0xb7032ca954cdb09f16e2c20a911e5986d4328d256aa66dada050c6eac25b97634c13e15234c8f2b416923ca75bc29d6136d77)
(br 83
(k 6 8 0x1a487192a98324d31561a65bad61662dc77863d6934c2aeb8a6208754c26d6b5b42ac6994b1432f2b9816d16d6934c0c95a56b50d875dcdb)
(br 90
(k 7 12 0x4096d0815dc2c423c0d323d6b2eccf13e2dcef0409a62f21712b5950b71a6ceb5609b674591472a630e382ceaca9881225e96eb185c4ad1d105ecab30ed8aca655cd1651b1615ad0890b4b720895a5f90e431e0d363d875a5c16757716b02dd875acb10bc8f2b88c95b4d5)
(k 7 11 0x4d9a61a65b8569b66a869aa60489aa2aea9b721565cda10b72e658ada16f2c2b285a5532c2ca8b08b0999594156a99616546642d300961656192043746a85a56f2c2665650a99dea69621a66bc33ab48bdb2ac39736845a454c34c63953774ef16f65c09b6bcd35ec47cbcadadcaee0439622ac590e62341665586a8b7156c39735b426c778b49952625b4d55e48b))))
(br 119
(br 182
(br 188
(k 6 8 0x1b60835c42b46923c67434cad17e408c98ceabe0f48d25685dd9d63d535bc2e25485dcb7204c703495a09b2d45c4ad1e4d5)
(br 161
(k 6 10 0x1b6688c39472ca4782dc3485b95e6882dc619a23985a8af0589a214d61cc31a41a40d2538c339adac1e47ac22ae2de69aa615e0539a6e485b15e29836c81162c382c43ccad72436d691a4d5)
(br 206
(br 71
(br 203
(k 5 8 0x30c5785b02e8b61d83486a0b516c5905a8b61484f827ddb09f28c5b1652bc83)
(br 221
(k 5 6 0x1622bc30e618f20d5204d3067aa60af1a4d516c1aab88af0d318e2cab78d51a483)
(k 7 12 0x2c4690af224d10b12d461c5a8d330c30c2d4d335463863d652be51d6f0af94b2c457843cc31e41a43548134c2046a8b717733c5b0a42c616abb9021862a4af0a537a27c52d651a483089342112b885b87233e1aab18c385a9a6bb9020c316458cb78d52b42b41aa568b61623c8521aa16230d612de238b485514b76c13e6893328c21d3f20c6908114a32a584b72bddf)))
(k 7 11 0x11c106cb93f2b468820c8154c15e138690af0d30489993f2d62385889120cd502d96e63844987089654295530698a33442bcb50bf54c34c4182dca33445fade4082bd4d0b663824416a3a912d696b3546b0db17e102a98c705385a8a65c48916210616c9135531))
(k 5 7 0x4394d06aae261dbb14d2bc68454d8f1a115363df70bbb0e5c5bb16c15f7242dc2c56b61c2257135531))))
(br 187
(br 104
(k 7 11 0xc70c716f17aa9b7a0db1fdcd5d454d4d16129a16e14d6f4b29865783e97a4781a56105183a408c702a94654c638fa1221e41a6c7bca15e16cad0d30d3146b78c71f48f674654d885185190211e79428c4f8faa98c7674a6af22d211e1cd5d4ca80eb3a40ac254d43)
(br 83
(k 6 8 0xaf1521a62bc790a32841e41e40968434cb106a88f2241a6479521a654cb08f2b8851820cc314608936cd36745a409d71d9d585430c786a10436c7d5e469)
(br 90
(k 6 9 0x5e4d52c2e686b5712b45a45c45a4392b4d8961654284d88284b10ad0d528481734354d8b5ac28204790811b11996142bd696e42a6354d30d52bdf90e42e22a6b4b1ee083c8d32a59d)
(k 7 13 0xcc9b11aa2d264c61cdeb62ca850cb29621dd6bdb95d43cc578bb05797b354d30cb0aa2d2594890879a6d389e342c0b3a34e18734c63aa64dd4d0b49a654c28d370d30ad19d68434d8f28d6f45c1710792b4b0b3a5d4184bc98f534a50c71962bcb70431760d2234a3169146699b61792d25689ba9a58433261cad95a2b6ba8579aa1522842117b0a1034d8857aae34b7215e2ec6984e98e58858d0f1a60d3674530bb61da15acc3))))
(br 177
(k 7 13 0x16b15e4d8589651f45aca16bc52c2849b16b80579058ad6ba8618b1366186b58619b6ce8b59650c3acaf6818656b7252c2a456962ce8b5aeab78528678c363c16f43cc30cb93669ad614b34428c2beb8936619b6a982e2999a131e8b85a99e10e13667ad632c164116468b726cc30568fa30cdb354186a985bb0e16ab5854d870c1bba6956b0618aa6948f67419e5bd6b50d61)
(br 152
(k 7 12 0x16ac2902a98c70e0b7252c66463d8713aa9830cb109993652c30c508cb2c55304e96e63892ce8b285956b31d750cb1750ba9221a6b48cb6cc53081069ad258858892122186508721a6448408b59222d65d4b291229815e4d9020cb5acb10f59d08116e15e2c430c9d0af63d6b61c0492c4162698b5225695c4d5)
(k 7 12 0x698c3ac20bd9dd345612041875848915726d370f3186638588911126a8518438bd0a32bcd116a0bb2a6176ab96f61cc30655575c42a656ad2e081a6b595361c59467d6b4fc28c61aae16b67d6f6748f0b5b0a4dc61d5327e18635418f61cc34dd7b02bd6b30d6f2840c35ed6150c54c1b64d8a30619369b8458af354153534a52d663aae1761e61426198e32e5acd55ec33aed99f5bd79)))))
(br 90
(k 6 10 0x8122c17122ca9675532c20c761c9f859a862da15eb58c926c102b691a6a85496b05795a408478192445532de479520af23c5f902bb8324a9023d7716c5782bc8f2fc815b4d3)
(k 7 12 0x16e39826d7b34c364ab95e1426388e8b0b422a6b88578abada6e850d1d15f2f6988ab93f5b4d516909b5ecd30a69132da408a996f5c426cd3033d5f089abe535a10af63c811572deb59aabc9161530c715eb59aa08b1a6a996f0ad0af13e22c9b3556d0c716f37431c579aa0cb8478fa448cb54c1846e8bf17a2a56f34d774cc266a98c71330c715eb58c93542ac2ac2ad6d22cdd08917a0e62aca934cc3)))))
(br 152
(br 94
(br 120
(br 206
(k 7 10 0x3125a89f2c61de27c324b55a4624b78744a15d535063b0e14364d790c930a116c49815bc63d6318f192b4aa616933c698175691955d46902a9020e40bac09691a5e9179058d7b775696e434cc90d78cfb0e338548c97b41a464b02c4ad60c32ec19ed59430cf18edf91610250858ccf43d5f)
(k 7 10 0x15ab5b12c0b2a1d16c4c48c48bd8d2784e49aa1475ec648a92b5850a394258c32a3be61d895ec15ac4996b5aea0c486995ac2aa61a619ebd9810cb8c3b6a15256b12ca8ca8b7b8a17f5ed890d32b5850691920ad65431c739ca21e67b12baad6de857db131218932c4f9aa196324ad034ccb5acaf96965418932d6b5d5ad))
(br 114
(k 7 10 0x17922c2a4cb02c56b31c6aaf60d511648aca0ab18eda8489aa18e18e4e8489aa065aa654af24580b75a4d55ac0b15a4d551c0a13bcc4996a9a661521aa4494ece859436c21c658489b6558bc98e0876249d5ad6f06397922c2ae4389b29c6153354dbd)
(k 7 13 0x6186184c8a736cc716918e2bcd5061ad657c186b595f69c67861c61c3303f90e0932d44c936c99a6a9831ccf047ad608b912ce8db1b513ab58be08f30d0f0af032c611525a56b21d9334d6f02d59334c16b614b293630cc715e15e48818e70d850896d5ad016a69912d482d4d315e12663b262dd9d5a4d53bc69c2d4daad217648819633ac637a458355690cf2be458b488764cd354ce7)))
(br 182
(br 106
(br 91
(k 5 8 0x2c48b27e1164496a0af24458c9f830e399164496a7385a4b53dc244e5)
(br 201
(k 6 11 0x2d6438af0991f42fd1d04c8fa1ce898af2b414b16a4489921c264af0ad0a99565f9224687b8db50c16a8e9650bf2fea9847c3253f61d6b26c2ac6385784998e4c82c8990911f45ad1d2c418f61d6b2d4ef)
(br 223
(k 7 11 0x2ec2ec1865f8cec38638bb4fc54c539ca2e62d4bc9873dc27eb5866c9b55c266a3ad25780d248b920ef2d42d43106189b1b4136d28fa17e46922d882bc7bb861eeb7ad23a83bcc717617618ecc8ce09b2ec3bcc74fc122999ca1472d4f712444c176538b350c2044c85f922468789a12222ae5ed470394b361d6b26c15e5a8b5a663cc2bcc33bc8b)
(k 7 11 0x13f15e7385a9ee39416a5994313f1475bcd30578b51ca3dcbf1660911561c8992b48d0cf0b591a9f8b898930eaf93610218644811a738ef0b2408c79125a82d46d15a32a5bcaf8c7aa6b496206d1a10d351c496c4998048b))))
(k 7 11 0x332234a9112c48116ce90212211a174a9624cf16b28e2d62d6c99a656831cf31e26481a4d30a996b2accb0a717b5accf0d31962142ad112342f66782223e83e95211a44956658c729415631c6d2c43c4a984898e0f22a415663ad6458b59530234892accb18e9982accb19e2a41e22acbf224a72b4e5))
(br 142
(br 100
(k 4 6 0x5b8db07315e09f5a4c70b705bb026393230ce9)
(br 106
(k 7 10 0xa17e42a97103bcb50b58924cb32c4822c811123820f7704892d41f45a9622d654cb7922b48af81264cabebc85a889142b882d5715a5a50778332699deb5af6362ab83dcd319d1a50f71c4ad70cccad2ca829c2446198e16b76c9f95e778538af0e72ec2747b8ef31c9b0204c712458c0e6b5b86186b79a7244b70459021b43a49d1692c42a66648b0ef0f31893bd991249934d85)
(k 6 8 0x3262c56954c594ce88bb4a16967430d852a40e6ce9652c56f34c2de8b96b16b2cc2d28b96b2742dc17b15585274b105a48f45c6196b2a4c7)))
(br 86
(br 214
(k 6 11 0x54c6d8b595f02756b2be63b322ca30c63aa67484d8bb15e1222664fc9b1762bc5a4f4899b4e594d33a408b1b4d33cc29cf7354196b586aa860bc99b61c1e9aaaf8af86191616b29d9334cf1)
(br 222
(k 6 9 0x5956b02ed8518eb5b32189189614baad60c72dc7e4d89a6b2ade74818ecc8bd8678c76256f5ac0a764c34c8b624a1aa67281a6c2aa61856e46487385bd9334d895acf1)
(br 120
(k 5 8 0xa18d316315250c69aa632e18634c34c54b2abd869a860a93daccb12b5830cc906383d26cd508b34d5f)
(k 7 12 0x34d6b0bf9630722c6b88c334d5302d5710c3694d35bc54c186af8578c35bc34d5333259869d6b09b54c9d31c36c26a1865b8619a6b7869aa6749922d61337442ac5893ab782ae53869a66e881a4ab1624eaa62f20d354d331b91620b176c34c896256b664e506256b079af62d55f022c6f3955334e14226440b324d84484088922c39c4fc9b0b508117caf64cd302447b8e55bd650e557c69c244e51ceb585bd650e55acab07b96f2d5712dcd5))))
(br 78
(br 214
(k 6 11 0xdb324266618459a61120895a595175134112b4822569774e098967416932c69132c29de3dcd50a39534cc1691ccd31532be63a2e04d9a613663b4e18934c735ace9)
(k 7 13 0x112ccb122d21125a82fc891624d83489930cd30409362a66198e2bc7b9aa15f1532d61a6afb2a0d232589354f109a8d21a732d113421aac482a55306a84d9626985b9960ab44cc75ac8b0698d396eb58b4a8e05890e69865893156c4aa69985b8a51aa539ca2a636c5dc2d55f078b2a684c4ad61892d42d48754cd30b4aa616a0c92d49b57c2a669d953426256b31ce9))
(k 0 0 0x0))))))
(br 97
(br 177
(br 120
(br 181
(br 212
(k 6 8 0x43c6a9422ee5d419522d3d585af0cb97a574b6a8619e14a688d516950c17458865943142bb9520cf2ec65d0f26c1522f49b34d9d)
(k 7 9 0x23ca18ce1b2604d3077b3a23ca195e2de15ec38b48b7a663485a8731bd1663a48d5c463cb7857b0e2de19ebd9691a4392ca96d1af6f5718048b0ef0e622c32a604cf2ec1aa348b7ae213733cbb0ef2bdeb1710d21711f59514b0094204591a093654a94cc26c6548b65c11e4d9b215e15a549a215208b2a4cb0a934422c9b33d0f))
(k 7 12 0xcf8c388b14260d4d087b0e0694cd7f54c2dad18bf19d0d245abe16629a4d8459431526885d8af33c5d457cb8adaeb94a07d19d5b452a9a0d2a995f0bab2a2ea3e8a528415ec38674a545c61ca995f0b516d6ac46ae24586759511a19d7445d5952a4a1942f581a35c4a936433ab68ef54c2c4d1abe878675771af18961c5a4ca987675536a58f0ba94a604878bb9536a4c9))
(br 116
(k 7 11 0x2dc2be3b9af34c162698ef0d31d445cb59161465b8535a506cb0ec491eb0822d5f16a0b50519b6325d51d42deb591122cd354c3bc15e678db2a415e6c8b50d91542be4bb4e2de2ee579465ba6e0da176248509b22d42ca2a85db4e0af1542eda7794910b9848bd23986cb4e176bda3a16a15e508e98b50d9122d396e16a142264d908d15b1f42ec9b2448b654d5)
(k 7 14 0x2be458bc8cf2ec6245b95e0d926c171092b59b25b85e8479a269ac208f96514a4589726c04591e6c9365a82beb8861c6762443c99364a906d8ad2f410f23cad344d354c122579372a61612bca505d57711e0de5dd794dc11e2a50f54cad03389205a98734c4916f43c5091e15321e6993a5e85c56b0e622c1264d84595a0b69b91bcb0b0e17a4d84593a2b48903e9771249934c1432d5610b75dcaf354ef)))
(br 182
(br 120
(k 7 11 0xbb2663c850c6718e14a08f63c670f25db0e2ae5bcaf18f0a18ce2865e4bb17931d871240b5b0ec48174a53242f2c3ae26c81e4239891744880ce2eb3a2ea585432945e4a18ab2b4d143c05994a2e82ee688a763c43c419662a6266b596f21c7d6742dea98355875ad436a42665ed8f2de2d6c38af828cb10d12946ab3a1aa0b5af6529a2a18d206753363d5313330e65cb7a6a17b63cc3ad6558c397b5c48b)
(k 7 10 0x5c55318e6c82ac8b3741221758f0999160c761c2661c95edf8bdb52b58c935415a4785bcab18e2a631c831f4584a98698b795e55a8618e18e4c85582394d31cad0c729579133099079132d49a629a132bc98e0936fc122ce8488b550da90792dcaf354ef0548d35ac6e857cabb3a47d6108797732e9995754ce7))
(br 142
(br 183
(k 6 10 0x31c31ca71666c822c731566e8d504594607311f22cb731c2ca65cc496e2caa195e1920a936c3656b0549b6ea8ea0d95ac8b0d90c931c5196e699d21a60d51422f56b16e6383558f096294354b72bcef)
(br 189
(k 6 11 0x1aa1aa5a867816ed28a91e44593e19e738ef2ec16b57d8711616e798053ad6c39aa508bd3bcc718f18f2d6bf83a4b757cd3)
(k 7 13 0xaf9a90eaae8354b50d91ce0b5584ef2ec624798ef1971deb583a56b57cc71611537a4116a9aca18f3cc7796a15f584bb064abe3cc3a4ef31d6961c5ac3bc031eb8916c49d2548b89de9b9536f4057ae2779aa18f57d6108b54dab15f06aae27787793707798ea981de63aa64de012842ec2a6cb95217631d5f286df863816a6a9deb886aabe54dd561d57)))
(k 7 14 0x8b15e9b95315726e1a6559a215e54c34d612f410f5ac5ad7b06ab0eaf936022d955ad0f0ceae207d2f4aeb126c82954d07d166569a2548648b798116f22cd4ad6699e20d55bc2be6c8d555cf304cd9509f6041a61529b8871752ca4884894ae8857c57b0e0a90d2185eb5d59515f16e34d8167434c578b7acade95a069b1e2bd3304f95257d571751a6bda9a1522deb28c497b5ac34d5f574e9))))
(br 137
(br 116
(br 174
(k 7 14 0x13acc96f5dc2de3556516a0c7474ca833ccc96f0c7175bd0c727da11325486042651d6645ac12287aee9b96ecb8ca8991161b65d86a96e2d55f0ca9661663785a867966b5833d372c25baf617611a5b84892a0b196e489aa2d626e0c71f56b6f411ab5b2a0c7254b7999474a90af96e063b7aeb8698c76556b2d589)
(k 7 12 0x4e8b2854b2a60434ca993ace82dcd30b731d1d19d0d316f31d1d0c70e75ed4d0d51a631c8b5e41ca2c6548af33c2de5682ad0f2c4354255612dcd31a72f613a16ec09bd2b42a62c5815342bd1d31c32a698b798e4c8156588b096e6981625ba1e5bcc722d6b0d502dec09624e86556b29a15a5343169cbd9a60d315e5bd6b034e58a1eb596e63a66069b0a0b134d9d2746546486a84d59527cc70de8fa604d32b4b5))
(br 121
(k 7 12 0x9f8c936c2d40b322cb51792bc8d0ab95e4d9aa15e5741e254c7126c63c4d831ca90b708a63ca71363eb3a0e232430eb7864b3a5391e16b2ca6051d27a3765ecafaba50857c18eb2adac396b16f06aa7eaf831d6f24457c9b0b5ada57aba59829415edfadaa586a95355c2bcc70b59772a4af8c39935b56f5e4d9)
(br 115
(br 188
(k 7 9 0x1964c834d772966885e822cb513516e579a20bf22c2dcaf36537032c8b55ca584d46055f2f50f54c3262bc57c8b2f4166af82e8598fa549a20ca9810b55b50f5accb1a67885756529a067b2669a3a1161a4d682043493a6259d0c99a68eb2a0d31652bc990afb1e6fc5ad930af2dcb55b4d5)
(br 89
(k 6 10 0x29613e28e5fa662c60d15855f18754d0f0d519716b6249b1524d4af16b1a230e13358c2c4d3857b32b5b1e16eaf9aa16b63c5795f3c417b7ec2dc87ba6af94705b4812d4cf584d3)
(br 80
(k 5 8 0x4d4a985c47d1951a409b43d6b5ecf115d17a6785b9b21162bcd5)
(br 71
(k 7 12 0x2f4595cd0d310f2ae4c869916b585eaba14734cb50cf0d3354ad043d5f16e6c8d519e0d52d4d329c2bc9997e0d32d43c42be699aaae8459332fc1e2355330999aa5a95a0b73646a8cf0af9aa3c4d329dc11330d50f115e1a4d32b443c33cd326daf)
(br 206
(k 7 12 0x5b82f50f05e8d5594af5ac1e215e9b97aae8116579aa5a86982d4d3354ad0788b73646a85a9a61a66794e1532b421eb59532a45e8d5022c9b08b2a56b31e7899614d7d4d386990215b34c33c5addb0d369d992ac22c15255a1ea98d506595215e699e26889a85589934c354b705a89934c34c8796e5383f8b70579aa3c4d32b41a6af90f087ad6574cf26c6b)
(k 7 10 0x19505b9bd22c6997a1692bd4d18908616e3785baeeae82dc931561563548b0f134c5ecdf8deb2a2f61a6b2ad61a69990621e2bc15e6a8af9e2698d656817a8786995e15e67ad61372f55d0d32d49b0d31ca354a981951fd6b43c4cc9f3c4cb))))))
(br 114
(br 103
(k 7 9 0x6ab26698136bd94263831cbd2da09b31c1a656956cea1e1aa2f45bc5ed372a457ca10b31aa1225e85ed372a45eca11bd5d0638a12cc1568783e9a6ce87042a59d68457d8957433a6c8a96542a467455b426257929c15226a2a47d67415331c55a6a2a4b30a55e4d1)
(br 109
(k 7 10 0x1565e85bcc9966698c708797a1526583549b2c2598b5843cb357c6f5741fc294c704b8bb18e5ac8f2b416b43d9d055a1ebc99609b23c488274bd43cb326461cbc85db7e04c98edf8ea2de0bd6748f166d48a396b0569a65b56564ca7)
(k 7 14 0x5ad6f22c28cb4b2616f4d42cc458aeb26a38588878ad2f42661a4c0ade59ad65586a85f96f54c10eae84d41523a8de13a3fade1331d4152b7a8e578274625a55ad0f6744d40bd1f50f5aca9af20751fc879661534d4a12accb05845f8bcade9a830e5e56f4d5531791420fa5e4d307f06934d6f1651626fc34c6f2bd6b2acc7)))
(k 6 7 0xb58c488796f5b5530b593636407d27c28e3e956549a26582f4cb11e09216b2c48b2cc2ba23c59a8e31e5bd6b2acd3)))))
(br 116
(br 174
(k 7 12 0x2be9b8d0ade03125796e3e98e4c8156d084cb326547d09917b3325e43485b97f61c1dc679563eb9a16e2bc6385b8de22c13657c8b2440b331da7284336b59472658535434c33d370b58db62416e6c8cf18734da15bc6242f261cad8bd9563e9021772dc9931ca90b7069936638af0b718e142578de10e2dc26cc7264c9)
(br 76
(k 7 11 0xa916e6385b89b16f1cc58d6534c2ec0c0a7a558d99e69f98e3022142de39b6227e5bc2ded8c024585edb12dc31c694731b15942dd7b64cd35ac0b66381264d8a916e639561732c60d59516b2c624d3d2ec2d639813655ad62c45f8ea0bb13f5ac9b22c1b231caf13f16b5bc732dcd361c1e66c8bd8bdb261775bcb734c74c4f8624735bc2d63999f16b26d7b31d79)
(br 69
(k 6 8 0x33c2ccd90b796e6382c56516f1ccd31611b21766a86c85bd655a42ac5baf66985587302c4f32dcaf13663ad60c73de4d831d572de57834c57cc75ecabb660b734c294cf58d79)
(k 7 12 0x15e1655a42557b34cb716119f1b255c0d369cb75ed9501a6408b12ad992c2b49761e62745784f4830af3cd3f0479b62a4588ab0b28ae5dd930af16f5dcb734cc70295632cc2ae594cf2bc26c166cb9522de5b98e05bac612e1889b69c58cb78b48b5ade2de2de6d89328eea8ea0792d6b78e0ad2c98b79632dc730a996f18e5685a56b2c56534d17))))
(br 115
(br 176
(k 7 10 0x4e85ec9534452ccf9690ab136bd97a32a27423e4d92237434c24434c6b67458d1f1665e976068ada34c34c6b0d123d9d16657807934c590e2e684485a0409a68f85a45a5f51bc665a71692259d5b415f22cb30579326997a16633a654254664815fcd3344b5)
(k 7 11 0xc4ad63e9522bc57423e9fb2a33cd10b50549665782c6bb84c9366c82d6ce8fa056ac6b59426e9769b827e599362dc23e558b309f9de2dc2cc9b22c3cc3889b16e4b96a2c64f427cccad21835eda12d624c05ab2a8fac65b9762ae2ac1324f8599471265a9362dcaf01bd7b26c5ec81022c36936bd8792b4092bd87927429c0de51c7126c16e24d711e4116598a7204b50d90b315e126438a39365a8166a38e606f5ac9b5ec9934cd5))
(br 121
(br 106
(k 7 11 0x732d40af9575e4732ee6385a85bc7514e40847926579de0779165a855c9f19516b1c4b52bd43047aee0b55c4b58eaabe132bb8e60931161264096a4384c8cb024d935acb52bcd305ac9116a7b8ae85a85a91e5e569053ad6bd9a62ae2ae14ed09022ae4984fcab8de5dd6b2bc9b)
(k 6 11 0x5dc4d8c736c040b262ddb12f6bb81c56126c102264b52bcd31610b731e31e53b0e1962bc0ab5ecb4b3a16f5ed4334d6b374196ab94b069aee2bd6f17905355f29c730a114ebb85accc96f264af31cd9))
(br 119
(br 104
(k 7 12 0x1d432c698de2ca588698af5dc24c1532ac498ea2dd4d31c31c2ec6997a0e621c2ec51ac6498af23c1cc1cc931612bc2f6b08b70af2acbd0ab2946a8518b11561a6a98579aa0b5b2654c5b0d32a6a698e3e8518a9aae146b78698a358c8f6742ac2c416f21d932f4d305aac25d816ab0b2a0b7584a32bd4306db261a637834d6f0b7b26cf9575dc126df854cab19ec98b731d79)
(br 94
(k 6 9 0x24c4e89718e0b49267b8a998e2bcab0b7152574538bb9612ecdb0a31525e4ae8518bb58ccf07d07d07d21438952117124990408a921c8b86d8499621565ac3549b0c722e569023e833eb590e0cc9964cd3)
(k 7 10 0x4882bd6b057ad6ce8b5af22ae0c42d463892509962d225c5ac910831262d69f96a2d624c5ac49b0654cc708b28e2dc4fc932bcab024d932d40bcb6a0de24c7d23c24c9b2d47900f25ab3a3e9432c45e43e851d93116cc823cb51e4674a1854d935e449264d3)))
(k 7 11 0x14e34a18e5e4b4b2e0b72444dca96240a96247d5746a45b94e5e8bb953153153265871b13120b7265a519316eca845854ca91632dc4fc31d6f34c7d67454c54cab47c5eca15acdd0cf16b0becf86dac60752ad7706dad213f2acc71cc14eb48b521c64c52cb4b0658c66436cb5922c48a39635ec5ac11eb4a8e699361772d4326b592608f5dc39817abbad2439a60db5a4ae85dcbd2d5632dcd5))))))))))))
(br 162
(br 180
(br 112
(br 84
(br 166
(br 74
(k 6 11 0x2117a4612ba2e8c78c70af39e6c4c327469416e308d108f8c22e9c918b7a57106f1a2d085cd876c5b51b5187714344345b52ba428c39e92ba1865749d6745745748d36591)
(k 7 11 0x1e93648d10a0ba2d6348d90a70b91a45acd92344e8b59b116b5e431cd12141d02d6f4ae6704350224c30d329c351742242245d2145cc2cce91912249d6743cabc863ddb018af2e0b425f40cb36ca3830da127423c8d7542d6b988d13a348b5861c8b5e434cd1215b519438210579179069b62688da38232e4ec658ba3627a4688d2364cd0faaf21ce364d98d09a563de92356d))
(br 116
(k 6 9 0x2d42d5c12ba5f45748513d6e45f4998c30be96adc8ae90a3682e663d5334c2ccc7b0e16ab1bda0b51745f46d0998b5916698c727457454d333760d)
(br 66
(k 6 9 0x6546c458ded6d4dd19112aae8bc84ec8d6856d044ada1b10d30d35cc5196a4aa3a0b3b32c78ca88158c61c345637b4376d5963372b69ba18e18e2560d2759d)
(k 7 10 0x1020895f4d085a6e86d8518ce11232cd33341126693a06994e478b98822d60f23099522417e338791220574e72cd73104b50618cb0cb4f48927422c5384511721c22ee798713308accb1e17e17e39ac66e8ae8d58d31332d6b18c797d7f44224c56b664aec1a1ce23a5a95d18f61c1a63988f58ded2545d))))
(br 92
(k 7 11 0x1b65856d0d684d2149e8594d690a0a71d2698ca4f51d0daa9a29ab685846aadacc82865ad4d29c5ab5a469021815842cac8834c852348116b2769e84eda15b55d02154d134d10be93a4742caae86995d16a8e90a18b6c43448f8d968408fb1ef498635aae84283d345915342d62745aa3a1815ad5d1770a3aba458c0863a3e364c303d3454d58495)
(br 108
(k 7 12 0x8d5c40479165197e2cc8133427ab881c48b05796e4f8b58712cd5d0a31ce1464781cec98b734c0ba7588213d34c7129c5845843516d1c4b3204b50b59d50e25853d02fd9d6ec674b0966ae861814e2e91659c2d6c58d0b0eda8638c31474cd9108f18e1e4408618c7102c881af48638bf0a330c6108b2ce187685611ad6455d53495)
(br 68
(k 7 11 0xb734c10a6e8b0aba0c347c30c3d0c31b54d2bc95344374cc8578d6ad608b9a63184f4d35adb11b40af30c2cab58b58aa214d36c49504a97d2da368584d315e6e9a258854c579a62dc095534af30c0b71b6ceb5a16b28e578da14752d5d32c9d065b6a0d545c27c8b0db30c2bc611b416e2fc57a2e4cc8105993e28c1ee4f8ea2da764e28e20cb27c47ca705b986578578a31b54d14d1472d6654a695e32d61344cd)
(br 116
(k 6 9 0x1b4d304a9ba9980dad892a619620e716612a2c459a6616b2c48b34c2d6458a98b9ad69998e4e815331dad2742d6d685f4e75c53d1c52c264427438a618f22459d16b2e29e8b58d30b330c95574b5)
(br 52
(k 7 11 0xb8866829a4996b31c1566e95e0db5cc30d3b334d124429a63828d4d0da0e26e95e4a816b4ccb30c729c810ab0beb020716c5ad1171735ade931c2d6b084d9b509b6c4d68b598f7a54d30c95015ec08d623cc704789a17d5349530c5ac116b58416749e86192a59aba4e82cc351b527ab886e89d08a18e0e2214d3186d892a17d2da3681c57307134cdd0b98a351ccd344b1)
(k 7 11 0xdd006b344c32bcd5030d4d2766899a48869828c28c3d5341461b54d6d42ce156378df946a6ac25792a22e2bc1c4e70710af34cd511d1ce354b708133422e36859aba6583282c2c795e3695d034c576291bcb9857946a692a6193a1ad2e206acc88a06a5c5e90584d337430c2acaf03293e6599a6896215d1a2035664ae8bace84689b04a94e678d121418157419acc8d116b5759d7142daccb72b081c49b1710578d363c350e2598d1354b5)))))))
(br 184
(br 189
(k 6 9 0x22e17351c31ec8ac6ca830d6361c5bca58d28b319a3ad475fc2faa58668eb51c1d6a3b32c98cb86055d5fd6b14b09995ab9873b161b216e7385b8e762cb9b6a1b22ba58c30c66ae6598e96454d)
(br 119
(k 7 12 0x2dec8861d4d15d704da8e79b30b29a661dc136abf8568739aa9e816364ca6aca39d9123daf015e58a7a6aa6215a574be816ed78ab534619a223a2b4d50b5b5e5f4cd62c23a13e5947d2c431c7387392a2ba429520d54cc1e44a8a930cad15d0e75f42b49e9aa0af1c4c72d4e9)
(br 105
(br 203
(k 7 9 0x1a22d42d46895a15a3c4d50a396a74832db931e1d24c4daae6b5811336d9b594694c7a8ebf88e95d03555d2242d4e9704da8738cb4f5b10748fa1b24a8fe9650f132c3a46519f26656b8217f32db50ad2ba0ad39cd16454d)
(br 210
(k 5 7 0x23a31ea68c994d59c1ce15a6a9961a27b86b56f5957f0a3b4645cbf8364d153591)
(k 7 11 0x2d65dcc79670d91a2c886c8d116b2ccc7afe32229ab287999631e2d69e94d364890daa9a4f4be9e236a2c6d68c79914746445ac2ad876d54d5cc2eec583e9b50c7a6656ae659c13d2c4b50c7ace31eb98535730ad47d8b22418f32dd506cc44ba62d58b214a96c43449e828e5aa7a0d12ccad6b4be86eca913d2d55d64c234668739650688d939c78c2a3e833468a9ada85f58f374166d691d0d1534ad5fdc1)))
(k 7 9 0x30c6f1b215e58ccf0b5aba1ba1c5b10dd2b43446ca9a73859ccb0c73746686d54d364eb0db19e15e6381bcaf1ce2d66c9867489996f33213351caf16b1127b82bc7bade14d63d636443446ad3322eb386a8659121ba364eb0b51ba1762d4d50579a25485a9b2738b185d9ce0fa2d4d916515d64431cb52bce965cb7))))
(br 88
(br 104
(k 6 10 0x32c5782dcbb35409310aa68fa1435b4ad043afe674cd0569266186685958b028c653348f17750c16ed78ab17751c7d534af3bc0970febf90f34c15a699862da1a613e2d56d1e423ca92bce7)
(br 84
(k 7 11 0xb680b59d16b7153d21423433ab586985adf31de658de2047d53429a4c411e1863ea9a579de0a696e659d66684ccb99ce32a6c4713740d33754729a1125ec0fa1b5d30e75ed995ac0bea9a378b71f4c3026ce718e3e93d2d4e9)
(br 74
(k 6 9 0x469a60c36c43e8b517d0b5332b585acaf1532d6499de23e2bcb731c679d232e5ec3a432e50c896c43eb320695ec2ed437a4dd)
(br 204
(k 7 11 0xad1962bcef0453ac27445cb58895841b4ad3742d66984d8a70c7872b59ee16e2d64d82ec699362c9ce0f215e7981963e91236849807d58c4e9a64d9ce16d1f4cb164ef3541863686189e836afa5ab8219d32a998c3154e9)
(br 64
(k 7 11 0xdd2a61653541ce1e4449aac396a0af3cc15e6a86c56d2fa15ece9a6a39534cc165334af1e20d33546747939d1713d1736d42de56b3a15a322748c700b24eb82ce96d3542bccd4cc15a698cf16d354a704e877a7a5b4d52d5ad)
(k 7 10 0xd31de4e84e96a0d5c167404e8b526cd539d3d14729a0cea8e669aab6837850d5324c3a4be8749266181d26997d126a68578be874a9a69a8e998372be96d3541ce4f57d3a4b50d5056ada15a3346a91232274b6227a5b4b56b46d))))))
(br 208
(br 84
(br 28
(k 6 8 0x6591a21429a698618534d339de92b40cb6c463dc5214187704e7674dd0b68bc9467054d0bc9965699d33457451c658dd10ace8b595d534d9)
(k 7 13 0x2da428ae86cb82ce86983bc739a23646f0e736d4d0534568569ce688d91bc39cb70e736c750dd3622b432c568d91b6a691a1a615a30ee09ba0ef32ccd15d095674254aea9a6c8ba0750739662547a4519c133458cdd1759d0cb1ba1a6788788d11d44695a03a9ce658754e734c36c758ef3341d4d104692a16e05baf6ed8e63ac7d3654d02403e976739ba2664ec5799a36a2141f46e86e90ace8da8450fa5754d36481))
(br 108
(k 6 10 0xb20f34cc8104d83e8b7286ce8aeada6a8d124429ada85353314d5e4aeada0d12baa69e22c22baa69d65c839d4d0c5a9a4682cd5d33a1e639d4d34c6743ad4d50c95)
(br 92
(k 6 9 0xb6961164266e096108f9161f4ad2040912dcad08503e87924c510a6aca409de688778799ee2ce0e4cb1793820bba86e09ee0778faa6bca29a56aca6a8234234ab1866984a99e0ea09f2b451344f1)
(k 7 10 0x5d82ed65244d5059a862ca46833a9db5a4899a0e71de3e877902688205e9013ee2aba4685d9024e8ce8b68ad664266665db117704813346640fa674cb1ce15e48aba15a2ec2b5650458798de5695e409aa15e25433a2dc812442d6204b706195a699ce0e08a32b4af0cb334ef34479))))
(br 220
(br 64
(br 204
(k 7 11 0x16665415a0af2b466952ce8b08dd35a5f407231ed295a2f654b3a4586e94eb58668e745c1ce21410ace9b23a4a91722da6aa661de3ac0a39522dceb09e9d642b3a16b3cc5b4e7584d90579a62dc5b4699e616e34cf70498af1f454d330af3ccef354b5)
(br 214
(k 6 10 0x8d2e4668bd85ed9d36a0e88d34a56811aa69b208d2443dc448692b4d529c2345b4d50d92e6354cd4cc19a568286469d93829e8a1ada0ef3359d354b5)
(k 7 11 0x32669b3a6c8978b6aee32e225d3073ac65a858d7768c2da97867597112e987396a15e4fb1e0e734c39d63073ac661cbc96d8057b0789ce19aa99870cd58c4f4674a19ba4283bc54d6d3346e95a0eb334675009b2a6bd254816a69a661ce0e72bc4d8cd34d1718f61c28e998738bb8bbb9e698a6b568bb4a0cd0fa5c83a5872a42ca6a96abe819a2f656b1ee28bb8cfb36da863d4d5b463cd2832bfa5b57d5e5c1)))
(br 52
(k 7 12 0x19d17d5b4d50cd1b406e9a6ee88d3649502c6c7b3acb9430e618763c9f0be9a30b1b3ac7b2e1e23628f8b32f2b69961223c414d45c5e4cf186698b58c7986b1c22bd80d95e54d844d8baa2da25434cdd16316b5cc5199a0b6b3a6c8b69ba4286740c7916bdb3b009b20af3bccd5340c31745b4db334ad7a4a9)
(br 28
(br 84
(br 224
(k 6 11 0x31e8b9791530a3b4abb85357906c96a4cc37517676050bda9a1532eecea2e1b55357973cd30ad17d1e274833cf10cd4cc8ba9ad583344ccdd675990be99d54d87)
(k 7 12 0x655630cb61c2eec3b460cf34cc3af61866d85acbe9e28b853457b9e16d2f6a6b0e27ab1b1e28e61c2ee69b4663db11970b597d65ccb13d22e5a867597078b562d6b18bcb9e658b563c32a6785695b30d7b8041ba334d32c604d9b23759d2142da668dd2b418736466b3a1873357953429abc8bd9f30ad9e2b18bd96d61d9d8040dd34cc3b3a5b5b17a410a3342e6739bace8568668dd676010856c599))
(k 7 13 0x568354790e917d354892d40e92d4790cd05aada2b4d52243345b4b90704d54f4b681de6a9122459d2d4596b435466816d030d8f24c593bcb53541aa3699a44810a1e4b32d4d90d50ef16d2342356110a2c972cc85a8dd14308d0b30c416a9e8b22e4d336495))
(br 84
(br 46
(k 7 11 0xa69f52e61ce3ac1963e9867886556318717758da319d066b3ae7858d9d65c2c6ceadac7be20c353419aa68ce29a29a2f28baf639ec79a62d62fa8b85dda336c30c6d97763d638445e45342f2a6b0e29ab1c22ea82144ab3a0eb1de8459d33423a2d656b3a16a9e9d2cc8c382a617b1e21ca1866a9a6985f5bb1c515339e664c3b3ac7be21792b46c8dd0c5c1)
(k 6 12 0x9e9c10b42fa3e8dd1b41c13759d2140cd6c5fd13319ae0a9a05a9a661ce90d3030c6c8e734ce91bc2b433a569d25b80c774ce930cdb7f42f26a4f2a9a2549e8bc95aea8ea1ba2b4364364db5348d))
(k 7 11 0x2f2568be96a3c86686a96a4483a4b50cd2242da5c87496a2cb5a0f2866ada2da569aa448668b69aa3c858cb5034c7d10a5c83dcab04488f2acd32d4d50b68cd5842c236d6d27a6a91a2c82c2354d91d25a8b081f4f73547497222b320999d25c89e830a9a6c86cb5a66495)))))
(br 244
(br 40
(br 104
(k 6 10 0xaf3557d016ed79471472bcef1f4186186579de39c955341867799a0619a673851c27c852bcef0579de5c831cef0e20e75356d1a4ad)
(k 7 13 0x5345a8ad19d2da4f413a2241652d4ad1e59d0af5f413a33a594ad2d42145c88929c39d336b48104d93a01bc592d49b1ad2b47913b2241de57972cc85ac9da7a38229a4882bcef2759d2daae9aa02254d6745843c86a912cc8b216b3bc8f875a760d33cc15ab284f9122e63c9de579026685759d2da1d66687587591616e4f81d62eb3a1e23ccd529c28e6a83893e4d96a27a5b436a5b5ad1915754d2e4d9))
(br 52
(br 182
(k 5 6 0x778a919d63c2a430e54b62be85686a9b211767c4099a0379433bcad345ad)
(br 189
(k 6 10 0x1873ccd95341524fa765941d6d58f719129a0d52cd9d34d470535916b4334334d13bc51cd31951870cf58d9d2a58f06c89da86ce9612f2b58254334a96757d)
(k 7 10 0x316a6ace16b2bc5350f61c33cb9a8e0a3b8a6b54d14d584bc868854af262d9d63c54c6d8b797351c1526683359d071152a69a2c785cccf1ad35433a3e9a2054b3ab98c7b1666bba0b9b5a6a8548af3341b6668c5858d8f7e4334711912a54d345b33bc1ee9d81aa5c9eea98345730a9ae61e69db0e2f262c3446e8d961c936cc61c9d96536c5e41ee978b2adec58d683dd3b06a9163ccaf0579e66cb3ac3ad617227647ca95f543)))
(br 108
(k 7 10 0xeb2d41f44bceb0538dd5ed1d2a43accd1ad09d92f6ada51c45eca1827a9796b5ec375437145b48e85b8951527589b11d0ce58c916748511314b2bc5b49104db3a0d6972bda7a5b4f31e26a8bd8af06458f2e4d319d16d6b58709b3c451c51cbf25e09f4cd8f3ad4d)
(br 92
(k 6 10 0x1170fab2961077aca568b28534578855cc2b5653bcd113b0d313b5b4af056ae60ad17636d4316e9d856aca7b85b57303e8ad34d653bcd5)
(k 7 13 0xe726c698ef0bf09b2ec910912d4d506993a6e83bc913442d42662d4f347c5b53b334354344344af0dd47c354668d18344d0d51a219a5786d5432da9d86e83147df10d303444996e7b8669d69d8688cd47c1de668d12bd9d02d45799a354ef594890678bb2b42cc2ec9116a1f166416aceb82569aa0af674b289d8af0ec0ef2ca5696a4cd733342dc4eccd15e15e34ce70a695e779a23c839cd319e1d617e0fa5d9ce6e83ac4cceca3e2bd9d334a9)))))
(br 256
(br 52
(k 7 14 0x17d32a17d65ccb195644b3858d972dac78b59a90c25e42f2e2856bb2caaf63220a38fa2b40cb0ec58ca32e62e8659b666b3a6440cb0cb084519731759d01759d374ad654a9754286ca97d0bdb2a5f49d1c51430856559d29a1522cad4991254d90b30f2244d5574354ae8674778568b95b4d519ad88ce8ad655ad)
(br 174
(k 6 9 0xbdb3a0bd9a6ce93a32e5ec8516a2fa33a654be9526e86e80b2d6b82ce83c96a16e489aa1472d432a1e4b730e075966a396b34d7b177066cb35fd4702cc9534cdb2d6cb8b299550cd9)
(br 204
(k 7 10 0xb50a9174b08ce9652b423e0fa739526e82869d93a2260ee6696a0ef45c2bd330b295a5a8f230e5e42fab28db3bc214f32e4d519d0a95f40a96747d5ac674ca8733225ed333a43347f51d0c78c78fae2a7a0748cd1f44a86696ae2965674654354b56b4d9)
(k 7 11 0xbe99507930e32ab196a32ac88be9d31956445aace1cf30e4f8668d92d47159163c214694ca9b20be9ce32a67ac63b2c38beb56ceaf61912bc39dab065cb9594788a99ce698356cea8e54c644354644d36754d073be2152ceafa9987154d2da5f57905dc3bd8f675c503bd9d63d651530e913a2d59d2cabeb0ee086759536219d364d896b0d9654a71b10cd1912b5954cc33a668ce9aa15a0ad61cd51e45c829cb713d34cd92d5ad))))
(br 214
(k 6 11 0x5edc93c2ce842866b3ada8335b5644266568cd066b3a5a87236a0b99aa4eb3a19a1cbba13d3548d0b2b22d28a180cd224b51a256b3a05799ace8696c56d)
(k 7 12 0x19a9d85ece75dcb5b8a14374c675911d95ed9506685d67474afa2d659409d3746cbfaca97d1915ecb6aba0739a6898ae8ad2bc2247799a688ce8694ee8365776cd9d59436aeeb2a0e92a4b685b451b3af087496506e96d08f8d51f42e99a44899946cebbabe86e8c89ab2e61d28f89ec1a2684f4a91aa3446e90a2e613a366bc8ee8e71a2d2aee19a844f0afa06895e448c9ae6b5b3a0bb96b5842f6b085ed288e8cd2ccd971599)))))))))
(br 188
(br 182
(br 216
(br 92
(k 5 8 0xbb5941c2a68534cd6e4e09522cacc84ed4d1a11e2385e339203e9deb29566895d)
(k 7 12 0x2bc738e49ee6895a1352ba4686887387116b3cd712b4c108b0cb1a65682bcef0a985799e3e8ad39cd10691a578c39c770851711a4dc91a60870c4d4bf214082d094d234e10518ea1464083bc811b6348a68abae2dc99a548102b283dc6d0810f71b49b11acc95d354234c1031c388738c71865989a97d2fcb515d3546d11a7084f8b599622654ce71ee1c9214e134499))
(br 206
(br 84
(k 7 13 0xdc8d91910e72fc639c20384cf6e5fd0d09c2f28821b96f422c4cba21b22c94a0d369c518be89ab722c810e739a6208f119119b07088297ba26c96a0d4b720db336a98d99e9535d13426c8518578d09e20fe2faa985799e7388e688fa12f32c34ccc9e6102758cc94d3842d62d63b99117e778a68f347c3ad3b1b2d3833c69067bfa1de60b72c681a6798e1174a687993b304a33342ae2bcef1d61ce608e89a11ce688535fd3c4ad)
(k 7 13 0x439662b6618439a6264264a50f08b22d4164a502bc8f39c2a6f49b91a4ad304354e885683ada73348101aba23a2be8cd14a7086d8e70409a615e3cc7b9362b4d50e8afa294e1264132408c8ba26cb321e12143843d06cba21b21e94a16a13252852854c5f5fd3c49911c7d0c13341e2cd8e4839cc35ec4716530e0c7bfa2f6ef88e23d9117b3dc34c579ce348684f1264ad34454c36d770cd8ba264688c14d4276cd8c16855d))
(br 166
(br 104
(k 6 10 0xe1067b56458739570cb52caf073b3e6982b4e89c164461da90c3b52debfa19e34c2a4f144c302cf8204b961cab03dc5487bb9ad08d5b6acd8deb0e3427441b25286d0b92b463dfd7342b5bd6457b)
(k 7 9 0x5c8708f11e4372144ad0dc97d354991b4392604a54d430e6c83d2c38c3b7a6c94a034d673c4792b5710b91871ab3d215eb8b921573bc693341e92346902eb220d317432c698c891a45b7a429c218f34e2f61ddd7172c3852855db91877447d1b9335fd0a5b5614b6acaf0bd86da963e9a617f6d5029bd61d71364a9))
(br 106
(br 256
(k 6 10 0xc10c10851a52fab2b324c8595991a25c8608d304095a2ec5a93616544c5595e05caa6458d13dc6641a2beb927085f4af25e1995f5533bc79)
(k 7 11 0xbe89974452c8513b16b684d90412645db785a51d1795652ba10a2765f4690cc95ab29a233661cb28e4b7203cb7a568c11a42d65a9b2b88364810c8987794deb323320e12646d1992b4d11e134a0f11e46d6e4132368132e689accafa0d97a426cb58de9cd20422b325742b4d168479469456b9218f2d4174c121431e2b5c9059305b90d11a50ad6f4e71c2b283c8469823482045b98f2d65a8234f3304d95c629))
(br 96
(br 256
(k 6 9 0x2349902945d113234991a67982d64d5b931e658be887ad6ab9653bc16b26a898b51352945d0a92ba18634cb30cf1325f81863295205d8ca548ba2e22ae61aba6591a1a21a423ca92b4e7)
(k 7 11 0x3725c51307b9b64d84d4992d407132ca906caa6b8830cdb14b39d352945d0f31ce3d25486853b57416732ce71b25946e4cdaa6b8832cef0a91b91a4e74d48d1b91723723489a8c98d2b885c83a2c89de2e2738d26885c48513b6e439c692a4ad0ef332344cd))
(k 5 7 0x29c594eb1de3c8b913b0eb0e432c798d254854cc79653bc1a6618af39cd1))))))
(br 86
(br 84
(br 116
(k 6 8 0xbb30c2c6c6861b3a4c8ab8bb32e15eb598e11d0b196e61a3e2bc132618b595326c579ce6985780ae508720652842845d0c71d57130ccf)
(k 7 11 0x2a632c579a61b60722c69d96e7585b8a109d10236c2bcb71e41b6ab91e05b8af674abac6b59de16b34c1bc19667ad636cef022c6513a618af39cc116309355cb881f59d0e4186378655571966d8a19263486984582d6b18ae878498a98ae699860d323caf39cd1008b1bc499862d624c9b39ccb19d0c31bc499a214d2341264d8af39c0ea4c493093754c334cf1))
(br 104
(k 7 13 0x9904c8932e4d316e16e6a830cd33c408f34cc30d32bc2bc11e619a634858c47cc315e6993273805124c490c10923a88568410a3090206998673830d7132c2c65adaf2bc790a516373c63c52af614a69c15edeb9e25e7b89f2f63e8aba8640234e2d66386f7a4b8853601015e30b2ab594d7a431c2957b5c5f90e456c54cadb1a535350304a515e334470cd1f4711a4ef)
(br 154
(k 7 10 0x18434cf08f264459cb5b6a0af1995ccc70618d226447c1164d9ce3c9a6c688f8b396b2bc0c32ec7936c67854c739360d2264c315e69b3a0e90b90b53a439074bd22882d6f498634aa60af0d2738579d2b380e764c396e430c6956c6841c8738a22a60c354c391531537a4513a430cb388b86398d19b28cc356c3365295b0c354de9061ab616f30d536e469674c1)
(br 184
(k 7 10 0x7e54d05b9d60a5284189dec685094d07795ede84747b9a6369aa1531535ac59d4d16b634d33c434c1b6284ef16b34d8d3040f2698409de142204388389a666814a285cf3bc34d7b0e79de5ec310739a6186284ef06191a18b1a608d20cf0cf6cc3057b6f41e2508790d303a634c17041d459434c311e44cc34c8b2041b42cacc8f28e82ae33d6b1e58d694e9)
(k 7 12 0x5342d58d042dc8f20619261aa6d9a64c8748996641655345349b3541a6ad9650c64cc1d65ecab916a699a11d354990dc877aca6697201e56522dbd069b724cc34c8b534e911d0b2b4a34a3cb3a0ef19d2ca478a12d41d63095322c594e697266817322d656f433c5acd36740d3595bd704116b28b386daca8e80faf49d95959d694e966481)))))
(br 206
(br 84
(br 62
(br 102
(k 5 9 0x1a6146a68e88abb422d61a45082a62b8f25accb1740db54d87534ef081081534eb)
(k 7 12 0x124429992ba6c8349a110a6881c86785798e409d20f1015cd31a4d09ce2142942d60257f2a673932688205a110a2d6574993642ba4082a6f4a3b0884d57d372d88b1957744e973419e31c810c3a6a19e1c8f490217b34c9984420434c9974455c1d640b5612f6acbf85da862a6cbb0e2bc5ac67c174536fc39cbb34cd90d3b2e5ec1323781c94a78829469157684ef3454d))
(k 7 12 0x2fce14ec15361ca55341243447494a3320b5af650e11364204709d242a3a0a9a66638a69a60db1a4c1031ca1534749c24e85b822ccf3d24083c94a274248c109b1de0d322c14e3c8b20f25aca13845d33418f05a2e85aca98c339cc10e11532cc4d8a105a7493a028dd50e897d285993845d334050798384385a71463a96e1e9534348538d11d4db0690508722d67a423c5f1a4ef0b1b927a4285993845d33435))
(br 154
(k 7 14 0x1a6268ba177134992d42954d0174c31a72e614c8b8c332c4d02cc45996116638bf8ad94661859845996b082ccd318e2e89a34861814cd2966659324e8384b50269c22954d0ef1f4d109d3043040f2708bb9321323365dce1174b529a08b34c33ca51f4e9)
(br 104
(k 6 9 0xfa23a699ce10277806ab0a3a334e10699ce6c96a018460872154ef1a4a50a723a085384ae870a3a2685782cc4917f694d30619a6788f71f499)
(br 174
(k 6 11 0x1f46a9420f4881594b72d4136268057936a18fa4c9aa2d42845abf21c8508698a9a864c81d29d953274c11542842dcb50cd97753432ebb99b3429d953274e1)
(k 7 12 0x7093228606089ad2932be83e8cd59413a5b84e8aa0f231e4c863c0db54dcf69c9d3a4e174436426c188850558ba0ba508a5334e10a188e9a66a8e1264590e91a50e1214092e6854cd31c2269aa04916569434ce1364b502ec5534a6c94a8e809b41abeb4a6a84c8698c73a4e127423e1aa50b4e5cc0ba354e1364cd20599)))))
(br 218
(br 166
(br 26
(k 6 9 0x34454cbd8b5a866c9521bf344422548f16e4102549b25c84d40f4e13440d13846d2a4132688384d10f4b92141de2dc34cdb1735aca93342145c83ac5acef2a455cb59711a4cd16b16b384a18b396b5ec5ed713648d)
(br 62
(k 7 11 0x1a105799e0cf11433ca515726455db92a40f29a855db92a4b93a42e4196698ab9d62d67795266855cef034cab952738529deea87885c9de429a21522ced58b3b3e0df8bb59cb5952a180cb22ca55c468827c6791634ca95ecd9)
(br 14
(k 7 10 0x9d1d53346880c74d49d384688d21573ac778b58528852fc5aca705f90a7f4166458a7754413843bc52834ce1214d12a410a1c4a91a26c84083ac8bace5aca905aca926ab982209d09d214e147c724a5868ac21c24d43644190245c214d159c3dd6b2ccb9)
(k 7 13 0x5786185ec8b33ca517204c8658d23925ca6a4e85c82e49d07913236971754a505cd573d24d49d05d0638c355c9d0bb91f704295730c32ce3791aea8f48b3a6a17232c8d1a426455cb594e1262042e89d22c852a4e10a90e11721e85494a68808b2a4d33cc2ae549d614a11e34465855dc106594a1a26dae6ea9520a95ac69384cd))))
(br 198
(k 7 13 0xe20d450c0e94a0db3047086c8e21b90b5b72609524d4b905ac4c84cb62549c20a9264b09b20b5b725482fc65af6b886d8e74d4c1194077aa60ab963805b95aca90798ef1cea9836c6959d3507799e36d713040c15ed7105d2a4d90d48d1710d911a2a4353621e60d11a41a5713bcc10384d15ac17b234690e136571584cd)
(k 6 10 0x1b10709a22e66656b5840abad6799526087e4a936215206a708d12642a41b25497b2940da528b91cd0e4b1e58ca9b72548fa748709810ef1c26882d5b30b55ed715851d)))
(br 230
(br 50
(br 116
(k 6 10 0x13236a6a13257422c4c9528e833c30d7d1b42a51d2946642ee5ad630d354ca902bccf2942ae5adb92a54d0a906c4b9594b726aae83c218a6a2941356c4e8b7218e50952be8fa0429524c8698c73849d)
(k 7 12 0xcb3848e82a4ae9b24689d1350685653655d1431c28e90a0e12e4334548e20738fa6885f5532ca70932d8819edf833c7d684a90186239524d42a4d339c2a4f1344316de8408d11d52a5b12ca068b3ede811642952c8ab626ab59c2a68334d11776640cd384d16cc2ba6c86694e0f7294d150c6646e54d2ca332b5af62ba9aac20705b92a439d3513b14336c4ec36cf4aca5b873a6aae91a3421cebe93a334c1))
(br 62
(br 102
(k 4 6 0xef204a90a96c41b2408d08e88f2365993545ad61)
(br 190
(k 7 10 0x69872684a916a0e09ce71499061ca93bc1ce4c9572b6eaa9a6883723c8b29a6e08124991ee3c45b82d4791992e4ef65c284348798f72654335408133ca9157142132eab661d53a254b2e18e754dc9657045ac2d55d4d4e9)
(br 166
(k 7 11 0xd082d667872684a906d9322041326d8ab97b6855d3542645089a9720af33ca50c396b17b0db65d576e4a93a40e2067af6d091aae8cf9d135219755cb5b7217b575a12a4d90f10c0831d81145e91022d655da13bc1a6738f72643c43c48b0ef2bc3c4f72942bc5aca99a60a5754f10528d2684ef2a4d1)
(k 7 10 0xb295b3641772d6b186e5e954ce92a45eca986a8265e93a274ac6cc82fe4c9a61aa779a228636c17274a6a14336c9d87a4e94d59b06c8ef32e2ddc50e94d5771b13d21972864c8779726daca03c8d9355650d53820e23659726abb850cbd9b26c53b6855d))))
(br 174
(k 7 11 0x1c23645084c9a114d15311ef489a9d270972132077972b293b684c101a4713040b75ddc5177276d094317d342cb97b3849d01e5a10cb1726d9c22a619736d65304286336bdb4233628616e27c40af6d0a765dcd923417b714bb8d89e9594b70e10e165d7d034c993a42c2b986c59b4ece14d4b5)
(k 7 10 0x1321322951d0e110a10a4c86c88b0d92bc6a4f72954d0ef1c21c46099a6882640d32d5533a57d0529a2a6a6a1c21d20d558d4332e0e9384cb93abe87446c9c230469470870ad6b099a1870b35cd431a12d6bd83dd7354c197265d92c223e1c24c8453a56347599))))
(br 242
(br 62
(br 174
(k 6 10 0x61cef2860594992e2cbbae38a2a4e08d113b2ee74b0e15213b714d917138a276f49d2cd96e09953454834ca93643dc779a26d87393b0e734535)
(k 7 12 0x3a45c4102758c39de5499a3641eecd89bb0e688408c386c587285711a938268aca11a18756c36d571672e2d48e989a996d8861d57684a91a11714dc3a454b722b659c15269ae2cdb82ea81a161cd91713a4a90684b8b0e549a2dea9a1b2382688e08664688bd9d2548bd95b7059b0e0b62665877140da6a8e96951d))
(br 50
(k 7 14 0xa18b72e20a108b18e1ce6986d2a4e102dcd33845c8a93454d0a10de859664ae97205a362362c3b1a08b0b4d908b3a4a9474342a695d0284f4869ae20db704378417554d063d715358d2a4e1054b7a634ae8992c26c81ce54ae20e74d55d3048d0368a93840d08c8b82062f49c2a6952de81ce5dd353055d2741721a12a47243845b8708ba54b8228dd55342e246816b22ca586916b284e1534a9634cd)
(br 198
(k 6 10 0x2765dcb71b60474592ba7085dd5d265c50264e11b5d166421418e70885264d10b511a14b30e694ef187385570bdbae39ecd98763d71)
(k 7 13 0x16b6c4c08791812e44c9c25c46896508d1a111a9abaa33234441ab0870ace345c50d12e2d2a3a2e23bca185dd871770384b943d3b66c50c286cdb621d2c88cbb52eb85c4e11a9322bd8b2a86f496e18211e3a46c49911a18156ce193a708cd8c8acaa186a49913a1912266c91acb9b61a61772c2d88cc8f2322584b9132276132c096a708d14d55d))))
(br 254
(br 50
(br 198
(k 6 9 0xc11740ba60ae206786d2a4e10993454d0709d205791636ce9063a6a5c4549c20d268a9a5286e4348d9294384a10b59a63ac3921a4174a1534e12a4cd)
(k 7 11 0x2e226ad882a436ca53a46682e4549c20c7932688fa335b153433595074a3a27408b174a906887a5c8bd8750722043c4d10689025c8fa10205799e748e12a42a4d12954d6f41876e427c6d2a4534d105f82a5ab322a69c2332382664790cf2a4e91825282a499199135132704ccc1a6084d438b623a4e12741913842a4c8a86322cb82e43aa70952d5b82a68c13357d))
(br 166
(br 222
(k 5 9 0xd10409aa364a10d11025c863c2046394206d986ab96b6e4e90a50c3ba2409713640cf3bd71344a9)
(k 7 12 0x5c4548d97e463dc96acc386c8549e233665cb8935725b903bca93341ee66c2e5877ccd16c4264b89351871ab0b961d572a40e959cc58dcb1e1965947bb2ed584d59b0f763d9f0365531c432c5c952c3b520d12a45c83dcd1265b17547241423cbc20a90a92e5b30d150db1039d9f35661ca96e455c698f71710cbace724991e16e43c433ce9285ab7057d))
(k 7 11 0x2041322e543344d51990a516ab8834cb54d4e90d914a1aa09909959da5365990d31de68a3a3aa1e2365c51c56640f1264d16c55d1990a93a46882845c5b93a5a50a90d51a228649b8aae83624c9a21de27434a70432cf10a73dcd3264d50d30db0d31cc2a4c318ed3877855cc32a49f054b725a9d2be8da0f32a4d885c86d1023cc2e4ef354cd)))
(br 222
(k 6 10 0x3a2684b88b886905abe8744d09c12a4187365a157419ec798714a15e5ecd518716b08d1363aca114abd9b2b885c86c8744ef1a4a93454d)
(br 190
(br 226
(k 7 12 0x1d13aa3c2dc84c9b934c332dd8cca961936eca5854cd7b0e6656734db30a91d559c55cef16734da515d1a218415e748d33c4cc8334754744a1412f18334349b97ec5dccf6bdab0ab0b92a6d7b0e664a965c55c55c6c59b0f0b821a654b1e142cc8ee068932cc8d598f3323395778c63c5ccd313b61c3a5992ad43)
(k 7 11 0x1e2b89991713326986e571332cb8688a950c1522d4e94d42e2664e9054b72a1bd23321990e5431991d2cb816adc8a13a5357843546e4e9099102344ccbc21991345c4e97a5a5054b566e41872a4d1684265b105c8996941ee26c77852e09aa26a1860992a49f1b419727dab065dab15761ca96e54d3a5d5))
(br 166
(br 234
(k 7 10 0x66ccb83449970461cc78c78a236666c30ed98518f766c517441a2cb8eb1ee26a2a4e92643362e6cbb563661973657361d716a414ab89351870c7b562f6c3ab61ab65c5eccbb0eab952dc82a4d1034ceb5ecd9050def12f6cd878a42a5c10cd0bd9d66c9461b22e4b88529a20af1a6366c38de294a93c5a1)
(k 6 12 0xb8b9209a8a91a46cb1e65df96acc38b58adb823825c4e91713c46c89ab92785b90f10cbaba6cb420d95749a8c39a114a0d37cc9934581))
(k 7 11 0x2ce1a6a9c5ae08152389de6884c8e969415e30e87823ebd9b2d0a763026bc664cb9815cc32e50cdb26acdaa60d0b9e778cc8739a29a8e78b985ccaf1a62e62bb62fbb2ebb8688cbaa645d710744db2761d29a874aca152b8b5213513566cb2932152b8b620d5235a17555d)))))))))))
(br 192
(br 108
(br 112
(k 7 10 0x19d0e694aa686686688acc8a6ae219d2841422697205d32aa396b2c216b16b1759d714b557435ace8a3ac23a26840b3175472d6735c51472d6b0aba1cd02e5471b6cb8d08db28ee7abae488f9d527616b5cc5cd9d3222e66445d22de953495)
(br 105
(k 7 10 0x26c134574a68fa5c8694dd0a68fa3745346e812ae80bba3a5b8b295e3e9ce689321660b22d626451dd157427aec9c50c33a57122c24cd12d42e4ae82bcf313d0ba29a2bc5d8fa7393214d36c738c389e9ced29261a5034936bdad61472d6bdaba678b58b59656943749eb1e0751e45ac690eb2654d30c95)
(k 7 12 0x2ba0eb27c67a8e1611644a94a0b894a9f9995ac18759ce72c216b16c684b36743454d052a9a166cc8a6ae228e1c4674b35749b5b41ba3343a4248fac39330609af322b38b2ab65857b099ace33aadb2e074b4ab38b6a9a1a559ca688ab880e65a91616a374c109ba8e0243045aae2685970cd8b32d6ce9615b55d133344b7)))
(br 116
(br 112
(br 90
(k 6 9 0x1531536b4b8a7a28e28c51cb35740c3926beaa613d2ad6b31c15b2a6d69714f409539d6b049a3ea993a1ce0a3932739662d6ddaba6982faa98b5836ab6d68beae29e8be96b574c3)
(k 7 13 0x2ba1872144597e0f217e2c4508b79990b761c9522cc315d15d33c2844f8498b28cf2841ba2a84c8731b4b1254c32bc2fa36839216d5d0c20f54d2e45744882d6aeb9a3694208a5745aca992a2445ac6d17d2d6509ba1b608b2ad6b2140b36646d045b5a6656b055ad6998bb9532d6ae93a6382dc7910a10a23a374428b08a6b9a2c24c8da4a9621e90f20f54d10a5c833245ad62a61b43d2a692a998132ccafe2d65dc998992bd5d274d3))
(br 105
(br 184
(k 6 7 0x14d2f617d54cc30dab4e5ed6b0ae92a2ba4298227a162079534c3704305a52b44f44f58d09eaa6be8b58b3574b5)
(br 174
(k 5 6 0x14773cdd8c1067a8ebd83e842aca2cabd8dd051ce72cc5adbb2d499)
(br 74
(k 7 12 0x8e85b98f0395addd04e96a389d11dd16b5ecd2b722ca0b5bf21c8715ecd293214d2a6998ee9a530dd50c100e4490aa29a3e89d2e4568d20adb1eee8b585acab28ea9b662d6bd96214d2e42ce87863a3ea988faf6167595a5265e90073714dd23a2a9620dd63c2a9a526599)
(k 6 9 0xb523a2660e25884585aaa659c992741862a6534ad0beaa65a93229a29a2fa5aaa65884e830cb117b264ad0bfad6186a996ad68da02fa5aaa6595c103e88a39a368aa5884289e96a0b554cb288a2a65ac6d26599))))
(k 7 13 0x2ec6782ad6b31c1822bc182508de61854cab1870ad30457986b5825cf33722d4186a98618af5acb124c55c6656b2ba6780ad61cbb30cdb3bc2c436c31cdd2642d6774585a50578c21e4608adb5a1cb723d2072154b916b5fc5fcdd19e5885a8551ba0aa6d9324a86d8dd2f6ae82d56505ec953045aaba16b695675c4b7)))
(br 92
(br 204
(k 5 8 0x5740cd47cd33cc684ef15d132385d907093a334be81f499575c50274e15741f48f83eb16b68288b133561)
(br 212
(k 6 9 0x3e9a6342274c102cc9509910a2a96d0779b64e982ae82dab08fa9a8132b29a613e5b85f4b68fa788574b996515d6bd4d0cd02cac59262bd4d1f48f3bcd1)
(k 7 13 0xbec126b434c6082b6ec96a0f4b09c2f492a061ada2c25b54d1f456a6a054cd6ad66992a05b4d35347d4d466859859a9a0b592aa68285912c239a65c990f22c25a85090aae89a034dcd30c4296125439a2554d13d14d2c24a91e3220eab08992cd5d274e10b30b0ada3e8cd0ef16d3c4ad345c9)))
(br 204
(br 112
(k 6 9 0x2fa2ca16b32adaace8e8704dd1e959caeb8a16b3744e81a68bb562ee1a6b5afeb382758711f21ebeaa6177714e885a89b90a275ad5759d0a39663462eeaeb5602cddd5b4aea6a7157f0dd65561)
(k 7 12 0x952da2742da2ba269362da274f336c2dc2542d56d0c3274d339c4dc584b5b4a15b2cee09a52ba16b694952dc2ce734ae84e842b9a2c8a99d91b5c10b2b1659da534c5840fa1657d6756d0c32ee33a15e35ac22da7ccddaa69a9ba0b5856b2a54cd339cd1))
(k 7 10 0x9a9960da26a3e9a61965a816add89d34c23a6992a608594d30a99a6e28388b2b4a0b3b1ad2bd24a82dd7b036b8a5f5c12daae815eae95315d2a63582fd5359ceb09d04eaba2686385d5b4f74d4dd0dd0268d319d1a6be85f59d5b47d3c415e5b88e84a85b8c315e3eafe54cd339cd1)))))
(br 176
(br 108
(br 204
(k 7 11 0x3343044c9ba1772053d1712c62cc186234dd694d30759175dcb289f86e9d2b5a8605bb1a2c6bb8618eb0eb22e4682ed872dd8f4bc63c6699d099342c6aca19a14e6ead6bd85ad8716b16c34c5c58763c18eb59663163162d8698578b6c7862d6b58c14a2649b0a52dcb339c2cac395d3ad6d0b896a0c594363dbf16364c59c286df96763d8d234166a396b574112538c30598f2204b5334e1)
(br 184
(k 7 12 0x2d6644c3ac6a698d0caa7a1d630c68a9a6342ca3454d31ad29a616a65431a5a86fc95575c93720c6a7a5ab66694e11b91a95749e86349eb0e0cf6d4c693d5acae96647c392e29a115d6a4c6b160aa1bad29d2bd85acc796a6e42c65a8d4aba0da831295a961d1f058cb56447b458c5996a685b962d6d)
(k 6 9 0x2ca2fe5ed4d13d3525dcb28d08265a56e4d4a9ac382ee9e9c28b85b54717f17350c67412aecb42bda9a30e674635732da5ed6b5740fa4c83eb4213f2dc5342ca2d4af1f4d339cd1)))
(br 116
(br 174
(k 6 9 0x1772759d5341a6264af16aa38a38f48cc9c2ee9de059b1ab5a8619d5ad7b0af06195e9b85dc850fa5c85c4dd30434c30c63a6e2e639cb32d535)
(br 181
(k 7 10 0xce85ccb90b2972a68dd6345ecc38698e7063b3a579ba9a8c684085fcd31542cac397b774116698c73851d0bb10a34ab284d4bb39c30c4c8c71351c24595e6eb32030cbb5ec5ec1ba588c122c5ab8e1e24f5b939c6948e98d5cd71)
(k 7 12 0x29af492a0bb95e6ea6a16e0e16552f26a31ab2b321714f4b50579ba0bd982093154b14745ecdd594a682dcdd2ee0d2b9a6eaca34a352c3a9aea82958704595e067b1ece85ed8f22cb11a531e5dcc1375350bb85b8596552f0c79622653505ec9547426461c95375656646d42a8e10c39b1304dd0589bac6873a7a14a61d4d5c4c3)))
(br 92
(br 204
(k 7 11 0x6689534cf31d616b50cef0a18b35b434c59a3a708c68b5aba0d351d1d15d0e1474850758fa0f34bc9a8b68cd18f6356b50c3ac22cb39c25995eb987586985959c3ac08d13ad784ebca2696d384b332c16e9784d4a39a60d351cd53cc2c663ca3869aee8e9c28f850cf28fa16b834fea3a0e109523466bcac68c791f19362c092709661a23e8c38c5ad6344cd5b565)
(k 7 11 0x16b16e2d65341f466aca6d8f11de1a223a535730779a2b292a16d5ad5d032c8d0c7a86b69e29a8754950cd05a9c28e9a22d65dd5d1911915743e8ae93a9ab920619b63849e94d14d754950cb07d02cda9116698c12356d4d5b9))
(br 204
(br 76
(br 112
(k 7 12 0x328594dd0b592a8e89d2142745511f068b5628d651b40ee738cb23e0aa58810abf9a628cd172414a75850c6d33a5742156d34c8916d33a7541966acca88d0448504e8b2c22344d30d10d11b4af2242dc345ab1d55fdc90041661a823a1a9a65fc214a3344790bf0bf09d30ceb11d06d2340eeb28cb3746749d34c1ce458b318616d594bf2d449)
(k 7 12 0xc304f84d2145284e88d3ccdb0619a673815e60a862ce22cd306945f1164d9ee11a5ec204d339cd501f4d339cd107b96e1a62dc7735628c39c34c9a95ec58698b7068aeed58c797728c15ed285accb15e9a8618495ec6acae8d2b9a234b76bc39c2dc344792bd8b1f45ac2bc2bda534c3ad7b59c16e27c458eb0d13dcaf50cdd))
(k 7 11 0xb110a578668d136c3344d9aa19a5943343446695e19a19ab291ece85946a9260c3334af62c24c16266aca0b13445accd2bd433bc22c618db011e579de5a8c333430cdd0f706593630cd3354f30166b8996669d61672fc16b2c4d324c1a2698cd5940bfbca674d13351f0344d347c25e7588f9a6599961a2574344012bce1))
(k 6 8 0x2ca6998231e182bd9ba08d304594dd7542e62f65b59d5ad5d02356d34c0f22d6d796732c579ba9a833ab69e216534c34d9502bc7d34d7f39cd1)))))
(br 184
(br 108
(br 182
(k 7 11 0xb38196468a50c4694dc8b2f684cd6704695e30c52bda7382d64d8f1059936798408b391630c34c1a62c8f22044ccf48e2599c25a85782cc9b3ccc13541b91063e9520e12343e8c3861c7d39c7094a8f8c399116b1a2d4ace0cfae62f6c3b6a08d17b3423e86449b295bf0eb335b962d4d)
(br 112
(k 6 9 0x19ada93d1c521419517431a22b720f22046784084d8e26983c8a130cb54f4d50998b3bd235e7a55d25418411659c61254e482cc890cd0d430c5ac4525407a4ab4a5ede96d54d)
(br 189
(k 7 11 0x1aa046986295b55343545ac730bf1a60fa59a26182166a694a1632d4c386a94d574b593631616ec8822ca11a62dcc130ce70ae999352bf97314d14d1f58b23e0c32dc4d966798e2825459ba662d4d3ac1864a819e6cd63294645472d64d830d570810c3295632ba2feb595216a25e5ad631b55341523e8d509b2d55d2dce9)
(br 105
(k 7 13 0xc3baa548fa17f6ac35e61b0e4aa9a18e6e861d5314d2d6b997f0af3da11a3ad4d59db50dd2ce58c2554d64445cbf96b4f45741d2548c1374644dd8b30eb0eb62d5311759d930795a91f46d51d074952304dd5fdc106a54d2bc758a69c104aa9a5adb55cc1656f48e84aa9ad4afe1ba12aa6b22d285accf16e16a2d64a8574a68fa549861867886184709509511d9109559411e578c31365a9ce057aba5b8c312a0e92dcb53ad97)
(k 7 9 0x7494d0e96d46eac6c88535e935229a7047d0e91826e82d4e90dd305b559c0bb39c7582ece71d6ec90a16330e7587592a0fa13e738c59d6daa9a0a539c6d8c716b33c12a2e85ad5d063b52a68fa619d216b31c1f4db16f16b58cc30b5a6631eb19ce10a2c60fa2d55d3a42c62e947534eb2dd97)))))
(br 116
(br 90
(k 7 11 0x3625fcb39ce9e8ae93d30c4f40792bcab0af30cef0c32dc16663d3d384d5035ec59670b5ae62d6b3c2a3eafa165165644951633823eaba2ca0b3705ad15316616eb1b1a5680dcb1acbad673a7a698a98a98b58fa1866443eaba6d456ae62d6ab82b4b7594c7)
(br 97
(k 7 12 0x17f0e70d48b361d7354c54cd58b7a3e061d4d26ed495222d2a4c892a26e6eae6ae89798b16b65c68cd394d0d2b2eb5b1e1915351f02a5a953497ae6b1869d993620db5745685bcd31c12dcdd3056508b0c795ee09310be8ad1bae086ac60916daae615e0dd704dabb2bf87a5bf1e961cca95d64557)
(br 153
(k 5 7 0x69aa61aa58ca6b1e28eb9815e608bb3741c2578bb35431e898b99912bc254e134ce7)
(k 7 11 0x1a63997b1976e42ec224af63c187535a918737a475b55cc0cf2ec63b6aab85ed970a9b2edc86959729a30eb3b1e069b6a64d9519e534a9ae60c719edaaae45831cdd039d37374a90dd30431c39ca9057b2e608305470c169d912540c76a46a94227a3160eb31d730b597673b52548fa15313d5aca10739a605d2543e99e1026e9522d60cf65c4759125454c5789b374c122d5d))))
(br 84
(br 204
(k 7 12 0x3ca2356d6c4e286d5972da19763dc50509ce2f6164b38a15cc2bc4396347dd93742da3e8b68ec88a6e9a24288f8a1075a6645d670af0b5b1a5b430c3932ccd1a25686c4ae90a12a8e826639a26142579ba10e568bd8b591d21c33caf14a0a11845b5530a1574c3234266a985b53359c0b32156d574f30a10738c2988b98b68ad39d8b3bcc1)
(br 220
(k 7 10 0x2dad8826ccb19e5a8b69c21b1284dd2146c4316da8beada3e8c58f294218b5acf30c58fa5b4eb3354d0c38b59ce6581023e9ce30cd316b374704b688f0a6b2250811661b0e758b59e66695a3163bc11a1a8590ca73a050a99a330c9996b40a22815ac696d3bc62c58d9139c6118b6c4c1)
(k 7 9 0xea85d0d26e8cd05086937466b621262d45ac5aada2da688cb8b6b6232e5edd9374850b68d22141cca99a6197316754428fa7780db61c7d0ef1a4cb14266a9a11a31e5ccef0dd17d2da2db0288a1ba5b5b111f574f30d895d2148e8bd96d1566e85b60516d1142ce9e96d6c42bc284c35748d39cc1)))
(k 7 9 0xdd0709a2d8868bb2428b389a99576410eb6b62191074d28b2ada6695a1a236c4c4c58a13bc47c30d650db16b374ab08fb62329e66086689b0cd2f626c54cb29a679835a5ad3132c6bc5b58b5cc62d653bc3745b4cd384d5))))
(br 178
(k 5 7 0xcd6c5ad2044a9a906c46447a5b10e46446b5b1694952b4e9)
(br 190
(br 204
(k 7 10 0x1c23bd470eb4bc1726aa6632e1aa65d2f61c1ee6a8d191717f0d563d3332c1aa4c9ce0d339d6b0ca9ee52d7354c1326a8e90e91824a87484d19a30e5ac957f42a4d585bb1e9e8133149aa172264d5b62b6ace1d63a43a4c30b511f30d87099adaa98674e10b693273a2e5ad63)
(k 6 8 0x1aa30416ab396b16b764c885cd5316b58db93a44d458cc309a9ceb58304d692a1672d674a6a4c8382b7aa61d231e4a93d59c3a4c3873a2e5ac2f66959d7a5632a5a9))
(k 7 11 0x6a86a9ad0698db30456a6adc82a4dd90a3340d3882e886187397e4c96a15252854ca93359d04c8db3cc2c4579de0ce8ba2349939cc10f30cd38454cd6ae62a60e4588e132c58c3355335a07d14b214cb14747da12e41f41f45907395a40854c853a211643db91b49935599))))))))
(br 166
(br 188
(br 157
(br 189
(k 7 11 0x1831aa3c4e508b19a2a40c927d871aa7898639c32c6f4675ab10f61cc355c1924f822c9f3a46582cc9b0b3294619ce5d866dab0b7394594aeb0e0c318743d5d0c31023246ccb759537065c8b6f43641524e992d582042a4a536465861992c39e27584ddc109b3c43345c86a97632c2cee1906b981aa97976a184dd8312f31eb99463ccf7)
(br 171
(br 182
(k 5 9 0x1b32b6d58458af2041ce78843db31a31fcadb822a6f49520e72bc54cf734428ca983c4cb44ce5)
(br 196
(k 7 11 0x748648b95742e4e51b309d67414acebf205caba4eb9213230e5c9b56c46c9c20879b637a675a12faae8578f7344c50b90cb0fed78bf9e9192196d9874b1ec3830e499720c561cfc94a78834b161461b6a9913073870b7a4e8af057b86c39869b8ea8b91b518ade872434b6a674e15f4a9)
(k 7 13 0x1fc68d5b704688519130c79b60fe5faa618f24cad986061a6ec797d1531fc31e9b97d56dc10eb22617e1ee344539b631e65aa6d99c20519b632cb915e0db116ae8d130c6e430c78b2261c172e498717d1a45f47f7f41b96acc3baa0c354dbd0deb7261de50be8fe2fa1a5ab0f730e5cbfa3e854dbd3aa6cc54c7f15361cad0c30a53c4be8c797f54d9d2a41bd1fdc10f71531e2c086cdaf30ec69a21bd5f55d31597)))
(br 180
(k 7 10 0x50c39c324f15b45b4384408f16d4070b1ed58a1b0e61aa60e150cd982ee70b5661d6d5f50f1cf18f6ac50cd9b0e2da7885dd9f382152395b30a95b57d3ac14ed68d106daa62e62eea9b8202a58f54d8d6cce10688c594ecf8d099118d4426681aadcae6d48e161d430cb30e386b38c394e1776e4d15b4f7)
(br 123
(k 6 8 0x1975cc3846a85ccb936dcf0a9b3a1c2ea8ceb1a3adab1730a19724089b19726e26edf9d61372a450de71432bd8d61c314538e78beb2eb98ad9770cb18a3e8d160c1872e4db062da961cbb50d9f)
(k 7 10 0x1e22e650c7f0f1634316cb8728b9624d91970709ce1e20fa70b7a4e832edeae62fabb95e0b91326d8675732ee659ca0af3142e426e312a9be6709b632e658458af03c9971f4a91ce17278986c3a1e18915ec38cb85f4af0b919672aee32ee18384811734dc192408e950c37e33b1265d8743c0c91fc5dd974dc324f11832ee1975ddc914361d7d67ceb)))))
(br 137
(br 114
(k 7 12 0x5c86d99a1692ac5c85edbd31a549c20bf38424c5589d2e455ccd15f0aa2f67082655d4d581055cdb2e4508294e74cc196a98ab1ce458498ab14a6889af280ab31ce127429438479031c8b2843849d14a348384af92636c36c5dcd32acb9135cd0a597b0c755ca50790f4294cd0598a11a418e509c24e86043c4a91746686a0cf0f1174384cd2941427093a0287081e4e127418e3494a26b3a1560cb1e4a50ab19a548bd9810c09a21e88d2656d)
(br 186
(k 6 10 0x1aa15332c6d8508658a170414a45b5a668c93ac09d4d4ae8f22ce284a90d334434cd539c0a122c810c08dad68dc9fd2a4352b998f4d46855d3a42045750f1d10978d318ab998f6f463d6d59cf1)
(br 105
(k 6 8 0x2ac29ccf1d63c419ed38c59611d642aca2d657878826642ad63acb732c1a24c85b85596615b33aae9aa4e8dc8690598f21a49d1326285b4f12a4e7)
(br 87
(k 6 10 0x1e57155c788ab8c314b33c15727ca91aa274204398c188b27cc531ce90b69aa1520792cc4dca91cc1a45493e628ab94b344e70274e931c16e6598a324eb)
(br 78
(br 222
(k 6 10 0xcb865de907d704e12962d63244bcce9d13aa704e15eca903c82a4c71f4629c2ae85ed7307d0e1574315c155c81)
(k 7 12 0x39256c2b6bdb0218e2e45f8384b917e18b574c098a498748eb0c7384a15cc6745ec30cb99c2ea8e495b7042ee6dabaab81661fc9798a758f139c19628430249ab6e0865b5a2d22e64bdd535a57452cab839c4998aadb820c0b5a638509ad2042a6ab952d99c22969a82a59d0b4a1e4bdfb65c19697855ce130c2e6759573cc14a78862cc53ace75edab))
(k 7 10 0x186708e754c9b818a7392e0a52da73952788508a72663cccd0c30ab986789760c519654873af609f21eab94e4cceb0bf0b3aa6878b497b0f31535b4c5aaec78b38cb9673ac1c22ce508cb6cd7b4bc3345746a8d13c417b5c4c53ac19a75827cb592f31ce12e4294508812ba7485cc658659e24dd7b2960e74dc3ad5355ca96f48b))))))
(br 142
(br 189
(k 7 12 0x334364e9067dbf384d31ee2ce0d36055f16b1960a92d679aaeda98e0a12da618184b49961a65c4d90f319d5cd576cc32c738d96d41b25b4c30d16cc2ec6496b67da73543641de384c70e91ce5d8739d61d633a5d59f804a10c33665b8618f70c71a230ce10509867599a9b839cd15842ec528759922ca15f6acd90c3abe7389b8c3abf1696e1873bc7b8508d950c0f34bc75db36acc3abedf82a4c09422be314d93358b)
(br 171
(k 7 11 0xb3845abe1863cd871712ba15e3246d9861756cc2ce62b7ab982ec639a22e639256ae2da9aa03aca76cd870d167419a779c10b59c21a262b661e92955f6342da784e09523458f08b0db6cc1c2459860d9b922e262b0e75b2ea982bcc30cb9b354c6cd5f2d60eb6ce012841ce758a30c7b121ce4e98730dbf1710db2a43ac8b1a22be0c3952b89de30e7098666a6e36661c3fa344e0b663fa345873358b)
(br 180
(k 6 9 0x30e3dc2eac78ae8d9902d58c782a4cb6cc16d6dccb5dcf71a9181384af9970204c56b5b361d532c22be7a457d5d0f77058b)
(k 7 12 0xc915b6a4724ad99f057b3e31265d7f1c957dab3ac192b28648c5604b98c0870b82624724b8b2ed58b3b3e7b80f37a55b11f50c3255f0578a98de1d4d9392cbb561b2b2815e6ca8634226e54cd965d73197018a6393ae2abec0b0e2d63341de5c86a98b0cd54cd30a90a93a4594ef31d8715f18e19a3255313718754c770afa6e15f31ed5aa6e49d615229c6a8c93dd75))))
(br 182
(br 102
(br 211
(k 5 8 0x1fd3951f0692220a97d4b59536e4cb1b2061ad6cd830d5b61d7b)
(br 81
(k 6 8 0x55c604cd8bb869b2e33a3258f5a466c3ad9752d530cf1e65c42bd2f0579a638472956c585ddb12d232e2bc31e3ac79916d58e555d7d)
(br 42
(k 5 7 0x408f49525c41b6ed9caa98349e91ca7d44bc579117058b1e91db8157d)
(br 29
(k 7 13 0x1dece8cb2ae37a3658b0b498f19655d7d12f62ca9bd21aa324468a994a0c788b2e55318162c590558a60d962ca991640b5a2a62a64593339404ccaf384ab62c5a4abafa54cd103acb96c46d4f08f09ad5d5b91572f6b282e553605c10b495a2d6548e09711c12e2e19aa30266c5d54b0eb0cb34c63d751773dd6954c0debee31eba886fe867d4b2aef186c8c70f72e4c51331c23dcab62df5)
(k 5 8 0x1c99655c152faaea0f747c65bc2dc8ab97b5942e4744444b962d81)))))
(br 97
(k 7 10 0x21e2fa3c45f55b0738de3c57761c152878e4afa0a95f45c468b564586fc87b22152be95e1727a4314d117d0f16c4366bfb92b8b0eab830e4686d6b41ce569a20f12bc1b2234e134c18eed8f161ca95a470c2a4c8a1e1e22ae45b5617f5acd315b0d8b7eabb0ebd86a85c8d54025b89a89a95a87854ca96a575)
(br 112
(br 180
(k 6 11 0x468da9532040d32346490a1b5c108110a728395531ce17d0d9b6a685e93823e86a553234a712f1565f47055322ca90c50698fa5c832c7d2a4d1)
(k 7 12 0x55aee3820a35f59d30e15218e2e85785d78c5f4c56ac1a23c8215ab33a54b7a17d30ece865d530ed8a36742a6ed8a38157d6adc90cd834d9b70451aa60ab22d8b0739523541b4c55f5b152c37a17d36ddb0c7b56e0aa608b1970e56757d54ca355c2e4638c89b218e15734ed99aa62db10da9aae4af615f54d81))
(k 7 11 0xc7aa61922aea98e75f42e46396e043d531e45498a3642dc2dc36c8d14c2dc6d8fe0d93cc5f4db61cb929c30ea589995355c1871dc62a961caab873af6d8820c5f5b952c705570e75edc91ad26a3958126432c5c8739ca15217ea98548e52e4d912f16e12f32c2f6164b891a6c9e62d22ce78855dcd54ce73148b))))
(br 187
(br 102
(br 171
(k 7 11 0xb89d60a70a75ccdb17130c32c63c9f19e2e6344db0c788f1a2d5986e08528d50648db674c7aa60d130c67b16e79c22a6154394658af0aaed8658f3186c682edaf5cc0a1674c7aa630ec5b9e1a31e4344a90812e5c13bc1d6275ab30e3955f)
(k 7 13 0x1a6708eb070ab632eb59ca0d1385810b9ab66cca1b0e07795e3dcc70758e627c274e10999c23dd1f1b218f1ded9996a9868ac20559c299868b0ec58344f70d11ca705a901f5d533a549c2bead22ca2fa6586586d9112b41e428ca9674e50728e15a53318d30e5cc192548e51766b5692be594a71110e15f432ca5077996364db3454b))
(br 117
(br 153
(k 6 8 0x3522845b878937065dc95757d67c34c4f8c48c51a67982bd9b1a6618624770c7314b75fc5f4186508b738454c729960be84361c5727d8f)
(br 174
(k 7 11 0xe135a0e72a5a91376041813851115e39e230b9b6e2e669c9bb3efc82e46506997222239c2b65cb02708fa13a28456d81315c11870d5b3af185f4e11871736ada772461c7098aaf8365ab17d55c26a0d936c991f436c9a93aceb1239210f6f437ace98a39674c9b97d7254b1372facf8af97f6ad97)
(k 7 10 0xc68af98d33e21832cef17d56c2fa70abee4854ccb2ca3b8b998a2be594a70750549c22e57d0f32865b832439c4689d384a930d6906ccafaa618ac59420e12a4674e55f4316b98e087087bb82548e554c9909d15e1ce36c64830ee89bd5f4a52a454d7130d57)))
(br 171
(k 6 9 0x5285fb7ece82fc9914616b2a4c343c31ce086398628ca10a318f75415228c991863550f6d418e28ca162c674e49b11b503dc7d7559d2a46acb98c357c724adb8219e18e33cb99b60d12bcc36cd7d)
(br 165
(k 7 11 0x1de356c486385c865794364c563418e39dd50639de36667ae66ad9710f1420f41925386d8c92ac7444e952d482a4c7294394699b2ce8578cf065ca15ccb298e39c0af2acc71ab33ca302b6d5932879b69b86c9bf06c8c71f478c55b9a1111b25c866d486386794650b1607d18a888698e70d32a665b5619f32ee49b15cc14aea8cb8e74d431ce51e12d26c4d16757d)
(br 153
(k 7 11 0x2fc264d12bc5a4b998131c15e5594605cd5d394c3b4e19d394574a10c73557d0a12d21cabe98754ccb1870871424e8d909d31c18efd9832bcc31530354b913a618579560ab2e4336a41565ada718d1b35a42ad8754d0f07d13a1ce6458b0813557d021cb91f462c851aa0ee2ac9d2dcd3)
(k 7 11 0x2e6584be867463b7a1734dcaf173065b3a4c9ca2e65845cd7d0cf54cd343c57c0db60c618e6f9861bb60ab54c23c3647d30cc7043d5373cc485fabe69b0e19d1b6b98af3dc1a2b08729e15f40a9aba698fa2ba0e754ca930d0f15f0af152618356a9b6657cc7053b6611f2a42dca757c15e53a8669b0e0b936c698af3dd69))))))
(br 192
(br 112
(br 98
(k 6 8 0x15e27414206922c9d1b5ad07baf69a8d10d09b21b6344990d95842bc1e4a113218e1166c8fa5c8af82acc728457cb72755d)
(br 206
(k 5 9 0xfa18e4d4668e528455ca5744050b86afaba15f57472a6e2221d64cd351caa993a10a1f45749d0ef29561)
(br 230
(k 6 8 0xe55ec3949d15b32e31634472af6088aa65848515305088b31d5f2755d1340d35ecd11732b660c10f66cdb54c3ac6986998731d5f5747d)
(k 7 11 0x18eafaba15d31c9aa6e58439ecb9a315d172d485cd871ee9b96175454c60c9d1421af2e4d16f41a211154d5d2c2428d49ad25e8741ca2eba2584a517b26a39454c142e1869916afaba4e8668c782849d6b46d26a18734c528cd34434cc1953394650639d527461c4444186da6e5c88888b15f2dc9d0b72855d16b3aa0bfb3661d530d357d5d4d44dc638559a629431c2dcd3264d11f5e5))))
(k 7 12 0x1c957c1920c926dab57d7b04ca1e09d294cd3143a4629b32be0c56ac69af61d1314744cd1320c7264628a53a4314c97046d02be6d8a995f34c7d3a46c85c8af8af85b95f735c1274c906d0fa1920391325b8c971457da16fcd498aae8508889c10e253834cb70d339c8b19d17b2b4993941ceaf95315f2a626432cb93142eaa9827cbd93230d5f32535))
(br 117
(k 7 13 0x15763c5d45f4395d555db318f5c44d4cf8ef16557d871752d2978b28af94e2e2ae8af8186af8a61023943d6cd570548ad6cc97ad22e205955f6adb325eb48afa96072afa18f385d56cd5710de31532be2d2dc861cb4abe17f54db939cc78c39715cc57cd98ae9b330ebe8cd55cc50af94e15361d5d01cec3bca72ad2b0834db31710d5b662aec3abe618af9e615f61c2fd7139c1762fc22cb736430ce74bd7b)
(br 98
(k 6 11 0x2bc334690cd1841b35f5577840af5f4668d219a3244ca220ae9564e8ae8c719a508991720c82344e966222558b919218b620e761c688558d4aba349115a461c2aec3aba2960af5cd875c4d9)
(br 218
(k 5 9 0x5ac3dc15f7a45cdd52a457cd161d690afad2bd82bc458532a46d8af8db61d57)
(br 230
(k 6 9 0x1561b2c3aba1657842e46c9a92fad882a45f5b131c650699b2073b0e6c966097b62b99650d3364c71f54b0afb6215f6acb2a2d2dc57cdeb7e25e63c18663833db334d5f7557b)
(br 242
(br 62
(k 6 9 0x344473c21c15a4bd9576c45a5650d087bb62ed8b485a5bf6845a5b128c594bd9572d2e0baa1576c4595a95743dc334594c752c4bc69d5361dbd)
(k 7 12 0x2944c88e1b29b8a597b09909923c4d8aea6e2fda906191e18e4d8d89db15728d371a915728cc697eea8be1360f2364b3057c8511a5c86c9325f8bdb22458b49330d95ecb70e5064862d886185d2f66c9421ee19a6d82caafb0e5ecd317b0d17545ec2fdd522c5084599a368b09112ca5ec444b2ad208b30d5731c5ac3342e97b30c5a4ab4cc65))
(k 7 12 0x6d05cb622a4c72662be1e4549b15ec15261aae0b911a34208f33446b6254baab48d4861da15a455c698f715f2e655d8730615215d6fcb952db112f33e574b48d9b0e36652cc38c382e55f52c63d9f34c47cab9eed8831c8b1d729667cd312f3dc4bced831d2f5cd87685d50cf94b34c47cab9ee2aec3afa0e8851b625c8c21a27847915d36455ca96f47d))))))))))))
(br 196
(br 174
(br 206
(br 112
(k 7 13 0x2c63169d8c3b06316af8bb86dce715e3658b75c15260cb18fa1672541673649518a4c8314991341524c8699b23eba202648f7ecd95844ec2a4cb274db06c92a26e276a998b18b75c54cc5bd24e9921aa1aa4c82a46cba21b2b092a0b19b248831d5f1de4c89b89bba2548fa18e316548c90afac660499275a1)
(k 7 12 0x1920f157de90cf68439424436c1a66d9323e82442ec7d36c9536426458c31c365377441b687ac2342788fa0b73a41a4a91d135216ec09324e98a09ab024e99275843c7d10f2441d6549a93240991f44898a1226a8244d52dc13af09a907593ac0992f481d664a6e1e2b38d5af69a8bd89f93a0c95ed370548d11f4344913c5a14ec03e9aa749221e23146a93235212a488de83ac73a6a36c3c4d17447d2a513))
(br 230
(br 74
(k 7 14 0x23a1b22c6316b28e723e2fbaa2cad4862c4dd9760430eea93b60de917707391f1633645f754595a9276fd81a2ea9ce47cb28548b28cbb025cbd20e97548f8244d8972b2bae5b8ab8d906ca763846051d17b0a9b2e62d81275e913b2ca365fb324364c08bdbaa32269cc5acad08898c397b4ed350b19522b667d811572264ed350688c96044ece17557d)
(br 98
(k 7 10 0x9d83089d604342c08d09b21a1604ab19706d0a9274c9057a769a8d2ef8a986057d2ee276a1b2e17771cc0ac22fabfb920a9a76a186c91f302b086048fb2ebfb0e2c627623ebe855ca93246906a466c8f93a5c8995f5811a721e4ec5b8c93655b)
(br 62
(k 7 11 0x5bb0e2f67c4b295616e4ec7093a02dc9b14ec395b0f13449136419f5f4d0b020693523857d1b66a87883dca312439c9134456c5fd871372c25b8c3b426c93211f1ce23a6885b9c2ea82b69b9b66c9521772bc5dd3b0b736423e1ee9d956c581fddf17d724605875fc58cc091f5844ec4991f56cb9)
(k 7 10 0x5482a4e92e48d08f89d84cb021a4e92e447c3a4690c59d6c09924e808f22e6d857cb32765b8ea5c83c42dc6d9b25c91a0b31964c89d89304993b3857d072a7647cb70b323e070b02c39d26d97213b23a7483a581384c92744d))))
(br 98
(k 7 11 0x2762ace49721320a8ad82749909d2e5350ab31632e5d55b5f58109d86f31a6c86c8e11d617f11a6c9aa276604b969c18161d5b17f4d418161d5b325530d7bca6f46484ecc913b4d4951812ac66d7162c1ce276759521872eaadb02beb523ca3024d45dcb19812dc6057d7242c675cd90c3935795816a42c6f88d968561)
(br 242
(br 154
(k 4 6 0xc398b3021876a41d65cace172bda760e534513)
(br 100
(k 5 5 0x13b644302d489a26e2763658b1651b230e7ed3b6a495)
(k 7 12 0x302698c71462a40f65c9ca1612746a4b08fa2be39c9d92a7083e9b21b231cb18bba6e1630d59c2fab222f655854ae2c582c66cba2356d4ac2eb86587095211f0fa27626be213b3a5d504a9c2b29722e2584d48d492a6882fec39611f44ec6acad9716a438561254d916502e47d36468a3a0c38fa6c9d61a2898658c59b270bae3022a402b92ac089d09a5c9ca12a55c6593b384172c380c31d42688d2e495644d97a4db)))
(br 74
(k 7 9 0x5c8d90d916eea8cf96368459c59d5b06c9d26bd710a927606d97274b02276684649b2c3b522ca2c25f56317d4ed910cf95b774605ad1ad4d46c4c6aca05c9d2ad89bb0e0e94dcb7165276364c97546c45946c937316ee89d937316d697d6462d)
(k 6 11 0x17723aab82a5bd0e15dc4dd1d39c56d3b754b285fcad972c081c2d59a771cd186046c9b6ee8b1b42b08bb847da719f1d29b99b16e4d46057d56c604cf86cbda6f45fc59cde88e4ddd561c137754a95c5a9))))))
(br 153
(br 117
(k 7 12 0x4dcaf0b918ec180b94d57d5b475432cf11d55f56306c8ba13a70870922c58b197f60c13763cd90c532c4dc3157d2bd7730c4dc55c5f57715edf84d4f126e2da2da4cafacf83146758b27456d371cd3c58f39c2ee788314b90c53257d0bf8e61b248b1679832c5f5573bc0d91d4302d4926d98c9197196beafe054aeeea8b6b521c1314ba8d59777257d63d53)
(br 112
(br 169
(k 6 7 0x16d2c61a6c0887822ccb6cca516d3aa30ed48b196d43d8f0d30921a68799204fb5661cc70a912a344d319d2c65dc2ad8b3957d)
(k 7 9 0xb1856cb1a3e6985c4d51726c862dcf0d56344dcb12bc2c62c637b4213a64815e6aac65bb0626e17418e2eafa1ad274c90325692bc2b65a57d32cab03f9a614615669862986578699b232cb75dc32269d630c35dc1a6ceb162ee3daad9691810af5a58b2ac1a24982cc631a716362c9363c13a72afa1ca5b9aa4dce7))
(k 7 10 0x639aa1875c4d910f2fa15463c286c7b0e4582e2df9b2699e215e0789262bcc534431c579aa778be86caa630e789ce0d15f4a981b2b89aa748be869aa6354ef10f0d929463c605b36b422cbe9a20295c363c8b19d43d713c41537a4d31de1b2754a91a21a6196a986596e72972b1834cc3057986748e501a672afa5593704c95e6a83957d0d316d2a434c610f296d2a5cd63cf139d13)))
(br 139
(br 157
(k 6 8 0xa18e73c439cb39655ec0c9314d106a95e7482e4e536c1762bd7d39d6306c8314af344f105c9b672815ee9afa2fab195339d57)
(k 7 14 0x36ad6ad2c3815e78b7e18abeaae0b725c5186a9a61aa57824c6297632e579de31e36c3457d39c2c24985c49322c1817a4d15f4f100c4308d90d97a4d69a64a836dd52a4344f102ec7f0d328c931972bcef028c931aa1265b9a607f0ae594931b26d9ca5cac601d5e92a4b9157186578264b89aa1263658b2c26981367a42a5a11d45bb462b655db331c3165fcd30c59a6f486c8a96844dc36cd563ce70cbac60922dc1725498a5d8af3bd1d))
(br 104
(br 195
(br 142
(k 4 6 0xc331c16e4c8b092a6982a4b92fe778e7)
(k 7 11 0xbead21165f4f11ce06d34c578a99ce1162b6be9e20db3dc6d4b688f92a1832cc8f89a1f5610c35ecb958c5a4794a1bda16963c50d7d1696759f0af3c209534c16eb097d2bd690b92a654ac60af2ac6d8cb0b70991f447c9534d7717326e0b31a69fb3ec09c218f774be81ee529e22e868cf10cb3dc7d0d92fa354a98f28d8ada7889a0b936c7389a9e219672b7216934e6a8ceafa2b626ace89ab2278b3e4dd3b))
(br 216
(k 7 10 0x62aae0c7ace6589f92615e34ce715713f2cc55c172c895a5b567395130b98af4fcbd845aae0a918a6c9ce8e832c7395e394bd836ce74fc286d78a1af62bc0379724a9b6489ee9d8264c70992bc1269f8244db12f28cf70bd93215632c2ac309265c9a63e82442e5e564457dcd0bd97d1923489f97b2aeeab6a4a80fa6387b9224c98a09a7341b56d394e1)
(br 223
(k 7 12 0x1a62be5ecef47411634c9f9e215f19e4fcbd95759c2bea593f2cce544c1965793f13f39c32ce506a9761aa659ee9d824c5b8a52e415e5299227e16d4fc4dd57225e10f7055ca33dc578e526491055c5d2543e8abbc20b3b6a4ab1a39a069b6ab3af60f76d55775462cbe957674a90a30c75ecab8184a512a09317d184c71a63e9720f715e5289532581039c931922faab95e2fa5ecab9ca28625e599ee33a2be60447d772542a424cb91f4d35a4e1)
(k 7 11 0x16119f34c578b958c60432c579528e822cc30ab91613b55cc315657854d63226474d339c18f4024597d06ca865cac611607393269afa2fa62a261772bc12f2b66198ab193f4ecf112f11f2dc8993b3944bcaf8b292f2be9f855ccb13f2ac4eca188f28ce512f2fa4fc1775a56158c4ed572bc1742646d0b19160da67c2a51d23c15eb4a864a816e248cf972c096911f2a47d34ce1))))
(br 195
(br 83
(k 7 12 0x35a7945cdd33141cab4b3a2a62e69f82e6ea8e5675573841b23959d2862e647ca18a91696b447ca19ca5c4e15dc0f16b56917155c31c469ad0184a50f4469ca0d931452cd197347d713840beaae9a9ad14b794c5078aaece86ca8675ada19226e5484dca975434eaf9696b43542a4c55c51d028672afa54d690798548e554d9d55d3b)
(br 76
(br 114
(k 6 9 0x16d1cd274568255cd09d67455d810cb11f0d350c9b5dc32c302cf9660ca2943d11ab69c219631c58d5316d39abe836563584eb0a99723641726d9aa23e5ecd895732d3b)
(k 7 12 0x70aae276474d898103b9d6648923023089b8c736435654cd2856b1ae88a9bc226e54c789b22da17d58d8d17d39a6a4b6bc216d24db11a4a91810499d6248708c217630c3848f2a631cd911d11d5ec1536753b23aab87095358ca97540b33854b11d1c2648b68a99c2475d71672c654db315327e5ed8f03853b1ce4898116430232449153364956b42f61735b5573ad35))
(br 184
(k 4 6 0x4dca98639773220569aa62adaab86a8f12d254d63)
(k 7 11 0x2ae3ac55d3b03b8e75ecb4a3a276364be847cb9584a9ac6137276bd878ad21e254d630b6aae58c5f4a9ad2ce8b496d15358c692a431c2e4369a60b72444e8758c72e4e10249e1302e69b1324604bd823c24ac254d633641776755717723ab48a9ac654baa1cd1cd54c9b9d60d569c9b97609d26cc717f0b1b9a2dad89920af114d889eb9ac783c5632a6d98da0d92a6b192ad683a5571576049d83c5575b535))))
(br 216
(k 7 10 0xe11e95b4b8a1e13a6cc34857a5e36a4a9713ac35a2a69a9713ad750c90c9132d9831eeab66126324ea8d2548b68c50b69d664a6a1d526ad58754e1274314af2545ccb6ae2ab86994313b39a192e0ae627657c6cd5762c6ac599436457b)
(br 177
(k 7 10 0x1731a962c2d2c7ac254c5a57d1531e20e1274744f16743c4a99e117d634724daad23495206d34c24c67cd315e7081dceb32454c38425ce92e4d908f98b54c3a27497254baa15b36c34e498a994a45843c578e68af22c6db1e1e254db31b462ca992ad685dcdb1a77a454db304590f3c42b4d563d71)
(k 7 11 0x57833e498549ce1ad67c8eb564e8af3ac57cdb8c082a6f4952b6a1e67cd30c5b1e4d4382b497307091d5a4b989aaeed593a2ca6fc3548b16d43c2da5da763160c54d45b4a93c5ab09aada21ebbbc257aae2be09a98a7383accb0e10a9314e76ac9d0beabe69af60beb02748604eb32423aad9520db1145b5cd1cd165ad018a879e2b6a6a1926a455d1d5c575))))))))
(br 180
(br 197
(br 174
(br 206
(k 7 12 0x445bf3ac18a7593b60419275b521a11ee3e81b21b23eb9e698f725424834ccf17759c5dcb71650bf5dcab1bf54c811772865ec2bc15e448578f24a9a2177714c55841f4629aa356336cb89d8ef2d65dc39c16645926afb7e1de57da1274e1)
(k 7 11 0xe173ca1b5208e95661cb90b8b820bb99e3bce16a47d0c3b426440bb97270b9e50c595976a4957f42e2e082acefb7e705910e78ab5dc2ee5b96b77c5ad8709d94332e4a992177384e08b5b2eb8b52f287098136230ed09c10cb8ba2767b86ac604ab18161ddd13b7946ac50d87714e16a4c5))
(br 104
(br 112
(br 92
(k 5 7 0xa321418e8f92a0af35442828c29a860ab6451f2544d0d894608f24c23d1f34c61c24cd331c7d)
(br 84
(k 6 8 0x1467641a622db50ef1112fc7305f94634c8f54c2bc33e8f83695e699561ee34c444a98da1a6428cd11f1f4c7)
(k 7 11 0x18e18e579560c70d31b47295617d184428c7850dd95f46d28c950ab0ab24c2ac59ad604793b30caf1eec792231a28c2e2c6845ae6b581564a8da3783e82ac950fa3692658828cb58368de11e5b83e834cab1b4932c41ee68c999460a358452c30d332acaf2543342dc599ee1aa579223c836a5b4931b43e82ccf715e488588af102162a982dcd314b0b74ccaf2ac95057ac20b31a5533348906392a214c9)))
(k 7 12 0xd31650ef54c95054aa6c392f06991e1531aa3e8a9b022e4ef1e215e39c24c578bd9e226673b7e3d25ed7d5b4c306985796e0a92bcab3940a32dcaf3bccd0ab1a61a67286985cafa2dab39e2898ab97b05b97618747cdb3dd3b))
(br 153
(k 7 11 0x65d8f2da619130f333419a778b6b0e19a44c1ce72ada44bd234a3bc58c1cec7a264482fdb311f65c778bae98b6847d772e42dabbc2e0a192275b7e6a417e758ef0ab394cd6440e75dcbf1debd85dc5dca93825c4c30458c398e618fe9af1532ee559a68f863cb5aee31c32e31c69aee5b82ad710b32a413a518b7254c30c51aa2ace72bc2acc197719d2ae61c63d8154c2ace72fc28c18e498e70c72bcc33bce1)
(br 181
(k 7 11 0x50c38438597286d8858d5f68c2acaf99763c1cc27634d1d3dc648d90af18731c58cc39a62a67b9c211d34c11f6751d3dc11d34c73b3ab18674ef2a6c3952f48698cd27630e18f6750283857d19af4ac6458334e111355c3867093b3dcc394e72818e70b0e11d1b53858765d71)
(br 139
(k 6 10 0x1a63bc9515217b34c6d9ca3ca7ccf485c9525c40e75ecf4952b69862da2f65b5b102edbf32eb6bd215e7799a0b9594c882e56532249869991126638549b21b27382ca499d22ec669de8e87a56d2f655d3b)
(br 97
(br 195
(k 7 11 0x7485c8d92341b2d08f08c22e63e8224b76c4e10d917b3142fa4e8891923641a631c6f0d96348f05c9d631cb7385e91911772bed186caf62221a157ccbba61e508ad0af60d49120e71858d78439c5bb622e6d09c2ea870864b7e6e43857d05db22d989791d685e92a45ec1bf34c77b6665d5315358d71)
(k 7 12 0xe10e132417373c2bdab38415e70aae35634d7b0639c20b9192758172759c2d593a2bc2f6af9a6f492a0318e738467d913ac15ed986ade93aa3484e8af2555705b8c936488af65497106485c8d92346acbd96313d276ab9c217232457cc5067d6363c4ed57385e92543c44e9b30b933a04d8fa7097b75463c3255f15f16d63ddf1576cde91a4172e98b19c25ec38463bfa23a2be50c39d1f385e9254559525c5a3))
(k 7 11 0x14315f286d189daf623a1536fcbe9c215f4744ece70e72769783844a8c9675532a5e90eb1921922fcb99c21b61a9384f09fd174364668e12441ce4eda15eca97545b45959d0d09c237214c0a16d4ec254578d0b6670bd2070ae66c84ec23c931b2d98af2e42f69d82ae47b662bce1225b13943846a4d999754d71)))))))
(br 190
(br 182
(br 104
(k 7 12 0x384384385db1bc7881f45196203c59f30c708fa07d0ba7782107d28ccd2a40fa7082bc8f334896746c4f8834dbf0f49c2395db1bc6c4588d8aee448f89e2b38b38c38e51e138511276a1860cdf9ee03e8d31eeceb6af086959d6adc1)
(k 7 9 0xc31720c74cc619c22661e26198a03eb526e61533430e61861839cc31f4c50a991e65c6748fb7219d3bc69335e90810cd2a407d19ace952698f711736236ad981f4d2952ceb56e09028334a903d19a5ca2e0cd2a447cb94cce5))
(br 192
(k 6 10 0x11e0675d5254729c24e83a47d2c42cc65ce52e40c51a2394e12e46741c2629a25886887b97b2e43a5130ae98a7583446d13a0a330c628ec9833447915d3a474c748afb5e1a25791f2e4e125561)
(br 112
(k 7 10 0x1ce27a2543443cb3a728b399b2a655c73b561872c4d185ed9f19b61d4315d59c5acc3afe9d830caf16b266738b097f18f1ce99bc654d630e50c3baa3e95d068b6a1d51f41aa448a18f268b3af0867d6714367439c1c8344af07244834d1f2e5616c45742e4d16a43fa3e868b6a4f41972a53303145d0f71f4793459d70577)
(k 7 11 0x65859ccb2ae8981a2b3a869d83466e577276e08bb83eac2fe81d6d58f75dc9d875ac6da8e08d58a9ac6548784e09e92a43bcd185427658ca9072ac644b4ace8394cb15e33acf862875b6a0a93bc54ca307d2259d58c0eb1e6cea869dc42668548e50e50cb3bcd104cdc12a47295d3ac0d273839cd32ce314cb44c3943e818a5fcef6cc3345cb4a50cd158c1e60eb61c9f16374c34461d5d3dd434eda9))))
(br 176
(br 104
(k 7 12 0xc38af09534c244f702c49315e7b8ce86192a698f20cf9a63e9721ee17206d10a448b9057b523c92a69870872af60d36cc224af61c32c27d733dccd5dc1aadf8638af162ce857a860f2628bd86fd4361cc306c912314365430910ef1ca58857912ce99ab6825ed09721622ee63caf5ac63cbbb46061a861c2c8a5e166a9836657b6abbb0eb18ae8708fa2f657458d6b2cc1cebd95d59d13)
(k 7 14 0x1813842e5170b19b213a05cb526849d1b2c38518c718143c3426a4c08de5cd871f418143cbdb9e31ed59876c4e130c31c0eb604b191621e2dc7911261834c8b18123e619720b747458c1c2458578b92dd1d5ac15e7091d0e116b43c5bac66198af492a0b32e4b18c7a2640a3645c866aee166898674e119d5dc6756d61ca718d45ce50e722660430ed499d5dc3a4352c098a177385cf3bca18bb9815ed5d))
(br 169
(br 182
(k 6 9 0x2becd8999a360c73c57c8fb56362c186299d1cac0b2e13b3dc2c6d68ce95219d55cd168c70470581047ce1204335b96b4705a90611cf6cd9d4cd8f)
(br 179
(k 4 6 0x58c6983dd3b069b2e0cb6c4f75dc18d3858758cd1)
(k 7 12 0x5c465d5d077b5efe861ce10e12cc34cc38ea8fa30e65d5d3a49518d03ac9561ce79de0f7345b3044cd1634345ad65cc50c3b5231ebb9810c6aee37ec09de25e2262d6bb92f634c7b660d999e19a7788fb56bb8445f3392c0b2ece83853b0e7b1a1c936270b0e65d776d46ac7b86887bb2e628ba8f73bc57419a274c9366d589d9bf177574f73840d13857734dc1009f29ceb0e130d0f61c1a63dd875dd43)))
(br 218
(br 99
(k 7 10 0x16b0abad6d98b9b521960b730ceb0619d615e778b59ee6682265ba6632e44c4798619215e34d1134418a688e39736b56b3857706d1721774cc36b5a0c95dc8b8c30c3986f49521de3dc15f674b395232459c628322e4e13456d)
(k 7 9 0x2d670c0a19219299b822761c261ca70e14cc2ee99b824085dccd0b5ac606cb665b9475dce15c43bc18a1e46d3845d8634c896d2c65cd3b3dcd1068a26372072d086847d344b906d064986549ad15f37e59c1872bd7f4ecd15b4f1))
(br 120
(br 239
(k 7 11 0xb186197715e39d130d09522ce44c5ecbfa76e08235009a11922683448f1d2568c7957276fcb225c82c6cb99d34c276e08325b313b684b5b3abf84e8729621a664b22c08dc85593322ed08d0b62362728228bb9876c5ad045a6645dc10c31876fcb3832cb195e3dd3b3456d)
(k 6 9 0x2cec7ac636630e31431ee087b864bcac8af69d8b58c958cb90d31161a6ea861ac61475c451d5d3ac9db020b9b1e6fd330e09a11bc6498637e0c563d3b1bf156675a10df98f4ecc93456d))
(k 7 11 0xf316618755cc311719161c6745fd715adb31c11170c536d712bacf8315712bad48619a31a957499a2635a2d6c682d6b8a3a2e23dc7299a36663cb59c2ce815ab898633a795170e1345910b8ad630e3e84b86495e68b52b182d67bae660c05b97636cf750d870739761a27baf69d8ce94319d39463cbf850cf3226385ad0e70599c2a39ca998649ad30c16e778bb18e1471b42e4ad39432cf73456d)))))))
(br 192
(br 108
(br 120
(k 6 8 0x628da34426d7108b1a614a166878b894262868972b182da998da16d295711e918aae9d62ba5b45746896d3153b)
(br 176
(k 6 8 0x31e69ac61a961ce10eb0d30d32c64c8bd85b93222d6b384e505ac47ac6739a20da147675bf02e59b2eee29476a40d33856b5ed5d)
(br 92
(k 7 11 0x3942dc5ecc53ac1864a8e50f492a2143e84ab220b32544fc6bd971f5a9574e10644952bab184a95d3ac18758c998d6ad64a81a6598a1254147255976a55d384574644952da0e15ad3d395a70c515d38416670a7a1cab6aa60d492ab18f31ca1ca2f6ae9d610a2d6728c3aba2d625e14661b9a073023c6f1348b30d91254ec8b58e50db3be61c61d97575a93858b)
(k 7 12 0xb319234d6b19d574953842942d62d634b524ab160e68da3946894a18a1ca7589f8e5384954dc1d60b5916ce899b527092a2c652aa609e9427083527a4a13858b062b6665c9e84cadaa9870870b161d64fcbaa6e16b284518999632cd538244905b4e14fc5b55f0ab860d5d57c5c5d93858b04fd7b1d28e8bda7615d2dc5745759d314af9d604a87d5759d1717a4ec9c29b86cc61d97070abaafb3a1b36e56d54dd1))))
(br 116
(br 174
(br 98
(k 7 13 0x1d93d26f4d08be8be9562d6684a98d0afae489b95361d732fe23a73c2be2bcc73f27089daf6c586847d1e21d63423ac7091626e62cbf96e2f69d93ace822e9d93a0be98e4e9c25c427451cbe8a3c0a22932e08bd8bd93218e14773caf385610af0991d615e70858c9315ee79de0c73845c97d7042e61742bce162c61c64aa633e5d57d65da9)
(br 78
(k 6 10 0x4f9131a6322704d084f9326d97218e1d626d7b05b8993ad5f0eb23a699920c38de20c7d1921532e45987396e6981c49511612a1f4b913213e54c0fa5c85b88a4cbd20d2265a90abb9e0fa161444954fdf931ce1)
(k 7 15 0xd08b72fa638725730699c2ad9610ef165385a9034ce1704385a979418e5b8ef17b075b16b29a6093116698284550c2639c2e69721a931c0e41a44c8aa0db61c61c5b02ddcf6a4a115e126698790c270815e1e4e16a4b087a18e2a6b9831ce162ce49f92c21c2d48fa5c84fcc70c32f657cbb08ea3e24cd33249506d92a284e5)))
(br 153
(k 6 10 0x70aae1c2ad84e84e98a1372a6e6875b720c7124314898e1275a91b5ad0b18b596362c2bd3730ca9856d3717f2c6c5818e70b66a9b5a2b62a6b1baa4a834c5acc744c34c1f4c73ac14af487d38571)
(br 181
(k 6 9 0xaf8af21e2bec685d8d35ec1de5d8af55c31c5d85789d1530ac18e2a6699162492a0c51141c2458bd986e684e93236b5a12636c34d13276728d48cfa7a352d287a59d5ed71)
(k 7 13 0x15717556c31458c6d6b42bc356458d35ec18a25e758c79a65c9612a6b18bd8578b0b4ab1baa18b2a6b1b5a4a8dc8451570f158de901a6adaf655dc10ab8f2ce9a91f5710af1531732e4eb0e155c55dd5070860d531e275ac6d697101c275ac655dd503c50f1d6b1b5a0eb34ce5265870bd98e34c9d8314af028cb9254b89a60db2e4e558d17))))
(br 100
(br 220
(k 6 9 0x334be868972c385c8cd5ac79862c4ec1e49531434db11350b93158730c54c142a98ca26a5c856cbb95363d7d4cceb1c113b1d626c69b160d15b4428ad2cc14abe93b314f1)
(br 212
(k 7 12 0xb595d0b93440851245c9a258c3342ccd304eaa635e27ec58b6a3eb598e9985c9e533a31665c285e50a16749d1531725f44e85948f1666985c97d0a1274c725428c5798aae9c23cc39a08792ae98b8b0eb19863824d4b88ad8a998f58c954cc0b325462a6a13a62cf299d0b31424a82549d31597574eb)
(br 228
(br 120
(k 3 4 0x9989a862ae2698cf)
(k 7 12 0x1724c86694e3cc12a69813af49b11352656b19d574c705086d0992140c3574a1274c70284c7274af19a9b82755d04eaba538699861a699aa606293e578d3069aa68f811e4e9e330c2bae689ab3acd8ceaa6638ce8cea6a704aeaeebe9c20952cc1534dc9d67417e36c9d314314e099d1d32da675872642ba5c85749ab3a1c2e98afa3aa98cf8b995d30ee9afa13b0c524c254a12743157515e9b98614228e2fea99661532ccc54cceb))
(k 7 13 0x276629351e60315e9254315710afb629a9860b19737a4952e231654d354cc6742a6ce93a17b1356458b030c9d4d59d2542e44e9bf06d13aa991d3155d3ac3149984cdcd0a999d5cdb1051867ceb27434c7930c18e619534cde92540af1ec34cc32a6b5a6a15329c618428c26c5710851656fc1667b98e17d2944295e1652a6429a6689c20c53443153b0a99a2b184d4c317126a9995d3acf1))))
(br 92
(br 212
(br 114
(k 6 8 0x1c216e385cd06d8cd5ac8bada39a5b458d870b6a7e58d6b06d86db2e4aaba598574e689a1a613a7092a2c69e8669c15b48f0e115d22c8b87093a334a1)
(br 104
(k 5 7 0x34cb681f4b691e77842842867ca30a98fe999a616b6bc8f834daf214c71f4e1)
(br 174
(br 112
(k 7 10 0xe686388f1660792cc50b9e35e0794d4b30c7285e527465cc586198b2742d630ec588531c16e0de6198e4e9420c31bc50863863b2e18e34d351542bc792cc9502bc6f1322845503d95e3c827eef87bab6153724adae61d6c38b61775cc2bdaf30e3793a628314a318b0850b424c9518b5fcb29a626e28e142bbb3e28ebf8c58db18a248c590a7585f5c11776bc54cbb96b79461cad84a98762dbb16b0a15dd9f31c7d)
(k 5 7 0x1d69a8d39a10eb265970eb1f41873422889936c6844c88b34c9d))
(k 6 8 0x731d63dd63163366d6854d6b0d32a64bd631872d6d68c3933754e10999d618715e0af2ccd35ac54d6d38535))))
(br 220
(k 7 10 0x334334c50a9ac615358c7d2c26b495030eb69611f4eb0628d33acf14d42c65b8d3066ada3163e870cb09af58c8f3bc2c21de34d8b1f42da3e8ad23c0fe34c7d2ccf13441632dd1f11e066b62b69662760a5156108b129c23eb68ad265870d32f61b69d8698db0bb96e68ac60af0b747c2458b5b4cd5ac33462d6345ce5)
(br 114
(k 5 7 0xaf0e10459c2268cd2842642be458995ac0e122dcd0992555d2cc132b59171635751f)
(br 174
(k 7 10 0x73464411659b9a4e82159113a0c7274a104593a0692759109f916b09664a8599af1af5842a60b5cd0f628ebfb823e8685372fa079385611b13420af65c70899704b08fa0b0afa4ecdb1a61a44c89d9532fa0a2e085fdc5584e1274c5)
(k 6 10 0x8b93d0385a77a44cada045e1d3144d13ae683acb308b93313ab99610d32763ac26ada628b5857b0e2d6bd83144d16d1f533385350e690a1a61e41667593a6186995326a39ad6ad61537a4eaa660a9ae6f496131495)))))
(br 114
(k 4 5 0xe11631b42e8b1afa0414f49d)
(br 98
(k 6 10 0x18eae834d531463c8689352ba2ba2a8708688fa48ac201ee70aba9a8d113423a384d10eb4d439c758639c2ae8fa04ab2eae811e639c2688708eb4d45d12465c31c5fceb8541c23ad5d4d49d)
(k 7 11 0xd6834d6b2da9a8b1831d6b3d2be92a18e0c72557d065c5fc5fde54d4b313418e538bf9661de658fa4eaba1c214631d8b0f754c09f98e708fb04861c214f738431c698a325e1a6cf9134fc63447ac6b081cca31531464a818e708fa248698ef0c73846d5f4d1)))))))
(br 176
(br 108
(br 177
(k 7 10 0xbd85c9c21c22f6384c361c50c698bd9728b860cb308f3ac2dc2cc8b172b58354d345ce507258f6942ee2ee47a2254d870bd98a8b830e3eb6a63430da55ad710619e216e34ce73442ee5b8d0b522d6a185ad8d16b6442e5a15ed5d)
(k 6 9 0x13f0b8986bd85393f17333654c5cd43575a90e51a929c14e30c4bdb961d7b17b574eb1a90b58ae9d6335c90cd6e57b5dc3348b8e51a217172466a7e33a39419ab88e56c42946c46adf731433ab58eb395c95ed6d))
(br 116
(k 7 14 0x2be698709e90c6b92b8ac617b3ac8e81d66286125472ac61ce1c20af3ade901a65ec7d1b475b923c57158cc361c1a6c397b0b895e0af1e2b89860db394b958d17039d130c71a68eaf618634c5785c9ca34a17b7a419ed28fae4ae2b1ad607396e3c8444bd9226387351d0af384d50e48f8b428e81e4674912bce109d0920c3384790674af384916a4c50eab4264444c38479122d48c6845dd5684c895e2ee342b1a221a658d1f2e55d)
(br 92
(k 7 12 0x1a131a0c30c4e158c2c661baa4a8314cb4d45b45f4d296d13a4c8bd9635ac47d1739418358da1054daf58d8d06aac6c8aba18d18d7e448847c5b485385b134416d5ace51b12265b4d14fc2d645ce518d3f2244d158c057c2aa18b339a1f41230683860d0c458cc68d262ae647d5d6a42fe688d891d1d6c393f1171a55942d6598c532c3ad115ec1175b4e534a1ca345d558db9)
(k 7 10 0x3c98a30e72860cc3b620a30af245b162c8e8bfa26688c59134fc0e11221963adc961c32c89ad6728187634fc9c23c82bce1244d158c4746a832ceb31439c4d4a18b9935286e485198d7e47916b2a6214674af0af39c913855d))))
(br 184
(br 108
(br 182
(k 7 12 0xfa10f3c4c30f13ac3540face83e99d3acf16945ec3c587316d8830ca918762c2ce4fcb9b0e11f61da70c3b62c59c20cd3cc11a629c26a9537a409f8fa548f331c3146c54b0e158cd56a454c1e2528a99521532a4831f461db10f10879e2d59530c398f11726661db90f12a6f58fa2a62a654b62f298a18734e6395347dc9)
(br 177
(k 6 10 0x998c5b0e30ed999705098639c06293d1bc499862662669e8d48fa59942709aa087af60d316b5edbd1f41f433d7b10f314a530cf1)
(br 187
(k 6 10 0x16e99ba23e8ba9870b74cca523a1b530c7599adc854db5322e486954b06ab2e6d462aea1537446a997575a9)
(k 7 12 0xb705ecc31f4a90c3314186bd9ce0c52f6619d627e186c39c217b2dc65c5ad7b2a4628549e6061b0e3e83e85ac8b27ed3942314e131c16e15730ce12847a43e99d0f33525098a6a829d8732e027ce161d572ead9aa61e630e4fd972f615d65cbd9d62f67545ed8d0b5b1a228bd8bdb6ad88ae89f94b6cc575972f6f48c389f86ab3654d5d366063bda3555d65da93858b))))
(br 100
(k 7 13 0x13316d34415e1a2ba94a15372478ac60294feafa68b723cd6d30c32e1a5a903146f05f46f254628aad48f48628c2528c5ada998568c51632ba315a903098a0c25494a15a2c64ccc394ab698675830cf30508b71a6619d666833a308a9ac67e4254254c305ed8b2c64a9a254858d330c5952c3baa14b2f6c5b62ec86895d0c3085187754369a2574a91530d152cae89b98b4fdb16a429c628334b694e12a61bd22dad895d724e1)
(br 116
(br 84
(k 7 11 0x8b68cb599e5295315731658c2224f4d48fac39332ba7586755d0675b55ac1ce99ba23e855cc32951306184517d0daae92a0c34dc6355323433c618ab91f31c7d3842ea31ca9aae58c2aea9b0e0ab91e63a2e352284634d2b3ab583aacb82d12a315a95751d)
(k 7 13 0xab99e19e314899761867595303e95a0e1314af1766a899857986382133205b511d035e9062a6e1a6a982c9aa3e86a4c55743826297d0c53542b4d311d2ec0fa619d623a0c73841aab1b523e862aba36831c18e50b866a81aa508329b953154310314e1191475e90c55741d52b5b50a118ad48fa24b920beaae618628eb0a317b1a6898eb1f5bd0f4845b465accf294f1))
(br 212
(k 7 11 0x16b4fcb189b862d872ac316c398e9985fcc59ce2a65f4feae610f6bcc58beae64a83eb3aae81564dcaf39c27e8e9de06d29406d31d8b06793f31d670888da4792a2a623e32cc71f4e134459c1d6cb8b19c21a89f96367452c4fca11d61115d5772c63e8558b1aa60af52c9f98eb699a0e73ac146c59561b362c5cc2e6778659d6d9b0e1ce4788995d2ea61cab54c2ba34cf311d3bc574eb31cc5)
(k 7 12 0x6c45b45282bcd344c15e698cb3ac7d08b0c31f4ad031c7d31639c1f44597d3c56d0ad09f98b6fc3a8659163e82a6788fa73a261962bc73a3a6881f4529e20cf8999b17257d0b199e879e2b6843c569ce8981f4c39b109314a1cd5326e61832d6d4cceb1533d62851d3141572ee9b858cb6aae2da14a39996a986198e7784fc45ada30c4fc54cd32ee999e61b618e618638888cb54d333accd)))))
(br 197
(k 7 11 0x568ba8d12ba648384e97840d10c26a4e115d3acc96c41867585acc33845dc5688d14a0ab2344e8618c7254e13a42c6528bd99a2f6674c38ba956b6b720e72769f81ce9f97331e70a6659c13a4aac6d495213338457cbd96d0d30d26b468b6627a5ed870ae9d60c37a4ae9c24a9721ad3d26a4e131cd9)
(k 7 11 0x2344a9b22a5633a41635dc4689d34c11a255e91636b4ae9b2708152152c3ac6618b1a660c358d5d3ac15723c7496734ebb98e2f60a11d2bdaee9b815d3acc96c458c177394cd6e404a91e68ac6d49522ba0e1734d8aee1ca575637257d))))))))
(br 158
(br 180
(br 174
(k 7 12 0x6aabe0f16a45c96d30217a2ae312bb9725b55f3ac5b4cb8b68b957c57c5ed611a95bc6258b5ad130b683a432c354d9675bb0ce91e3a4c95dd6f1471815ad6116f057992bb816e4e9ce1920d52dd710ceae2e29b2af8362e29b232e1162dd8913339c624d9674c09575ad8b3841925d8e2864b420c9685c33c416b3dce10853622f674870b3ad08878b337621e2bc17e709ee64b12c5861caf9892e417230e598c96256d6653b)
(br 181
(br 171
(k 7 10 0xbeb2e2661ce89889be6728c599758c3dcb18b18b1bfa548778f70afb42b197a1c2316498d29a158c31d13395a30af9c33c422c7bade62d8f18706aa3a6046048f6741dece9871e2312da96f4c415e708c39632d4e915f3260e157d7d62d85)
(br 173
(k 5 9 0x17d0f708f2c25f4b79a68e9132760c08731c269a3a4ece9)
(k 7 13 0x1b20f12fad686a8ef1e23523bcc32f467d3b1b2b1823a6c898b7219317b70c2f702afa5bd3116f44c2ded68b7bc28eb3a0ceb3ed2870af6c09a602de5e9a6cea3a1432bd3b3dd470d520d38461c78a6218b474d90d51e24742c66348b3845bc5b85ec835f42de5a8b7474bd062dbf18b1665b9c26cb3a1872de5bb1e0e561cc78e70ceb0e8e85b97d58c1aa36c1e2f3986b1870cc361d3b2ec27464869a3a187474d931d5f)))
(br 153
(k 4 6 0x39d3118b181316be8ab8b7b162debba9656ce1)
(br 139
(br 112
(k 7 10 0x9b6ad7d2d4c3059916a582aebe865ade729461960cf17e5182542a4e9286be986ab8354ce8e72cc2da59996a595e1660e536465a9617d6055b18106498647aae63839cb88be96f5dd4b17d0af5bc9896d302a38205611aa059ae2538b3977254d957cd3)
(k 7 10 0xd35bc34cd51570bd9726c8698890c727caf3a452c17624d4b60c59824cc797d57cd339c364738b798756c3243bd7d55cb698607795eb78658be97a302748e534c34c34ce50d339d5f022cc357c326b798b5dd574c40c362c5b57d55d3b))
(br 195
(br 90
(k 7 12 0x6c83557d4ec31e6245b41863798d3857d4ed571830ccb129dab62761a636470bd21d631c23a758e1644665eb1717ec23a2e4eb1c2f49921b26341c26a9c3332d686a9b15c5b30970648b730cbb0584e12fc3859134d8f0778eb2f47391d073be2b684ec73baa674e15f55f)
(k 7 12 0x2c64ec66c2ed8f0a18a1926d5863d6d0c950cbb4ed57039cbb63cc183ad8933a3a53b56c17a5c8be8324eb1cece86c8e762c192ce8d93a51d06aaae2f473a6230a4ec738c49b2b6813abe96f2c27582dcd934c274648599b2639c2af8226be8c48c7b8633a50d7d14362d3b55c2765c8325430e713e1a57d1436b56d17d04e9cec586c98f192cea3a1d60b1714c49ca39d31030c5cb761b2599d60a198b7544583e96e6c9a631ce157ca7))
(br 97
(k 7 11 0x3c43421c2c7b56c5aae56d3b0d534a21ec786a9922fa69455d8f22c3544ec8b1896943ac6c992cc8255a510f63c648789ce262694c797a698116d59261c21ba568879aa9d8584e139c4c4b08d52f49d0f10f12b42e4e919930a5c45e9aab1abe0b696e2de4386396663c43c6c93b0d922d990d51ce2f49d0e91312f41c2b89b269abe0e96ac63c1a162cdf92623ad593aaf86a8316e7926578c789d6ad3b55db1)
(k 7 10 0x39cad957063db9312aba7616f324364bb17d6645f4c789d8c4b4acc9160bb354648c72742e21aabe976b18c784756f2dc1f49897a18f73c356beb3e739a6af830298b362dec78c187488a6943a4c90b7b562c27bb1edc8b69b51e2226b7b5a0d52bc70ae229619d3547494b2bc39c748579c26983859d0e158426c50caf354f75f547)))))))
(br 192
(br 174
(br 195
(k 7 11 0xc48c91632dd3b0d337e43c384ef192a985b4b706fd532ee759a60e958cef09d1b22e21dea9b920c954d893851117104db1234e70a76d0867ce1b12316b6ad613723cc58b30698eb444ce9923ca172ee834e708f16b47a4c9675a913b0c954d991130e52e42ae30c2e4b53acc962535)
(br 200
(k 6 9 0x1c2444b316b13e0e130cb3142d7844434b3622261b1622218b1e2584b326ea3833a67af6b59b201c23db3630d8b4446083ad7b26a09d724e1674c9)
(br 215
(k 7 11 0x2d66180db394991729aa262c2664b8836c7f12a2ae59cc94d41929a85a8ef13ecba8e7584dda12d62d61e664af609b9ba4c83acdb2e40bf274579d664a6a2f60c35dd0f0f727c59c55b3262c30c30caf13e9b96e9d84e8e19a93246c86cb620b51242d4b90c7274e91a10f727eb5b120b532458c9f9b22ee5acc71890b53a4b969c0b59865cb92172365b11713a45c477c1ce9fb5a1bade8559717956b6258b19526a09fb9a674675c95ad89584e1)
(br 205
(br 116
(k 5 10 0xef54c2d5472762c20d32e47d13f0b326eb080ee1844d2643c8698fa5c96a16b31c54cd3274e1)
(k 7 12 0x1c217f384385a93242d6bd9b21c2364384c962462418926d373647d05c8d96c4324384d9674a1054db165c3859d1610e11245acc705edd1674c917f2c232ee9972e484d49d8e11923659d1dd1dd2e5616a45fd9917b17f54c4dd6b624b30b90b89c2d899d1351973643843acb333a64b9232e4d4d89616a45859915705fd3543d5304cd3f3856b6258b))
(k 7 9 0x1353041c2ce9921de0b598e4e9c27483849d04e9d25c85fc9d325890346749de2d6bdb5a2f651c675772d6d085dda107b899a7e70ad6c4b9a28e5acc4875a6a3bc2bc6c84eb52172365b119d58418e4e8a396b2bce916b16b2bd89385c3)))))
(br 171
(br 196
(k 6 11 0x5846f45f48f33a62cb39c23bc316b58ef2f42bc9f83257d61c3bcbd704186608dd0609b63acb90f71ba30e15e61857a66759929a8a99310a33845f48995361c69454d8f5ace5)
(k 7 11 0x1ca9a86c44c9114c4ef01f5af0e5222c593226a26a478beb16b09c21351313bccf13117a6d8b08b0baa16123c5858b4d444585385c91350bb98b38270a220eb2d69a82548f3859d05789b3ac06d2d48f385b903ad674d42a615e2d66393212ace91e70bb26481cac58bb9952d6bd93631a6746c5c10dc8da0d8b1e5ddd118b6e4956142c2dc9ca709b21ca2b616b31d851ca77899830d7d61c16b31c9d1772d585384e9))
(br 173
(br 116
(k 6 11 0x4bcc3030cd30d313e5ec6d6b4c2866cbe9865ad714743246c8d30c71a6ca98704596e30e364499a6619333ac9d8be8528b509905f5ab10ce48beaf65a8dad6818e50ade4dc58d7d5c40c72856f614e1)
(k 7 13 0x3262de5f43ac7099216a26cd9624508584ee84e8f16b4384d68bd17b3943942f44d6957d13b226cc84a8698db2f47284a8e53858926436c30c4fc9b0c3136479a61427099232a4cc6949bb120e558426675a6e5b89f8bf1631963e8b18b197e479a6023cb522e4aba2584e13659d075b321a62d6d48ceb32266c4afa2d634c1d6be96e1895f4e161d67))
(br 169
(br 177
(k 6 9 0xef2da0c33a428c619952d64cce14dc31e3bc63ce16cc5856d5f43dccb84cc551b369ce1070b524c45c8618999ce24ce93bd87)
(k 7 10 0x77b12c797f05accdafe69a622da0d36cd7f1de75859d870d330ebf98f1de7084d4eb2da19d6a41a63259d6643bc709973a41c2f087b97a1c24c459cb9133324cb6257d09a8e144c19d654b5266758758659de13a708274ab17a364d330d9b1130619927586191d1d6698d398f3bc31c748d697132e705a903aca13a5b90c90b332c59cd9624e161d6f))
(k 5 8 0xe1036436589394e15ac2d6d282d669af6be86c8e90b123a8b96b06c97a34accb2a0e53853f58547)))))
(br 184
(br 108
(br 112
(br 106
(k 6 8 0x9b22c0e25390230c126458d304f89a13e3e8f21361ec4f8e22ce33c6990259839858d3f067966a59162965782bd6b31ca1)
(br 176
(k 6 11 0x538b397e15d6a4ce859db133a6346255d62c575632cc0b36d47d31a528b1816ec69ce1a62c8598f239816d6a47d2cc3689504f96613e368c692a388e4867b26366ea9671648f0322c5ada6d5c9204b5)
(br 99
(k 5 11 0x674490ba362674a10ceb121860f6089d110252c625530d3111724c4abec5888aee4a83099d15f444a5)
(k 7 12 0x1c55d27e61c2baceac608d0c32558b18b2fc6c4ce9421631bca59662ba15f1bca5b622b66c5b92046c46bca585a892ce830d8b0afb165fa221471bcbb94b38265da937229633aaeb1247ade2962cebb8458d30ce097b92538bf61d8b0598fe23d630951472d65a861d8b445b10b785bcb322dab04096a254d30c322215d2cc618fa2946ccda8812d56367416f64c2d56734c6ec2942948f2cc8b62553))))
(br 117
(k 7 11 0x32422c9b2da0c9664c3abe0c35bcd30710ca94a59ac21632baaf96d0890c96f42fcb534c575610afb62574dc8ca97b11d65d995bc810c31632fc294c916358416e2a669b122a6cb858d951636741cf3f6f4b2ad5abeb791e0afb664982cd5d51c214c93c4574b18ae96e18754d891b12ba61d7b16f2ba33a5756357d37)
(k 7 11 0x12f12605b8fa6ad5d2d6798b58bd9952da17a2c65b85b8892f6598faae93339c58411aca811acab0e348b58fa788f3064b162be59ada2a63045b56103e95216b26c2f48d354b09e2067952cb97b02a446916caabe74ac66182d66395b5ec18663cb5abeb794b0b5ac652c24c1263eb1e27eb58b1ab612636d4b354e715f2f61b6a582c663dc9362afad62be18e1a34dd5b5ec31a6655f58cc33a51d)))
(br 100
(k 7 13 0x70aba0a98c72d5c91e630c34c61c9995d09896abe82d4a95bc8f1c10de08f574af31ceb0d316a0a5185f90b514a5485283c8a99630699663c8925ab9270a22034aba7582d4eb4c4bd0698e154c3840f2ec9ab4c56708ba960eb2a4698e154c2a6b1aba5986a9426582c6618e49c2ad8708c357d8f)
(br 116
(br 115
(k 6 9 0x17b2660fa5a816acc9aa1632d499aa69884ccb31b12665f8c31330b197e354b31865783681c42cc79724d896a2ba5f433d532a4d338434cbd8bdad630d1d)
(k 7 12 0x11752c3ac70aba16a14a18e2843c96ae481666991a2a630c1263698e5a952034c792d5c91372a5771bb0d318e30c9981164795211e31dbd5758b0ae91e2be63b2a7581665f834cb552c2a4ccadea980b331d955ecccabe9885282a85286196a70b920c3235990d319e30ca958d110c30c311a0ab34cb5384384a11472bd8f))
(br 84
(br 196
(k 6 12 0xc70a98e762cce94e32c5bc1254b2be0d332c17e69a22a99660af8af62d111ce9b98f063d313bc26622659aa64dce730459cdd073b1a23a248296c5b622a6e4b6a63c2be8e8eb4dcbd)
(k 7 13 0x17d32c39cb51259d05b4e4afaa595b0d330e186b1aa68884c4ef029d132145291d0490a5889aa6d8b6a469ce6084c4ef0a595d31ceb0a595d2ac9b9ce5e86acc7ace284dd060ac616628e69a260e72140923784297a1759d3acf10c38bbade33a0d33851158d53078878b1aceab60599967588e97a0a996633c658c7444e152db902d4cb0cb44c850699ce1266195a1313bc6d829456a262a614b234ab4c48e9ce6087591d37599))
(k 7 12 0x8d1ba2bc3ac5b4ad0989861866d9820bb2b4474c13744cc58c9b0d344c2d51d354e705b4b08e61534c48e9566082145a8a395a759e222647454d31354cb0af1b9070aa6dd98f34c6755d0d56f44745a830cb535423a5e892e480d534ce744c2f4eb0dc96270b621e63dc23a5a9ce3759915d0349ce8980c22d4d557c6343bd3354d3102dd7b39d1d30589)))))
(br 176
(br 92
(br 171
(br 116
(k 3 6 0x1770f270a6a3943ad5d)
(k 7 11 0x385351ca2daae863ce10db13a7591d2c61a56e4695890ae93518c58c9b1d526a574e17258b08eb12b38b217d2da34a30ebeb5e15d26a31875488b42694e162dc91351350791b270b162ee19e1fc70afaa1b7226a3942a6e8937575891f432a0e130ddf18f2de5dda320c26a2ba31e9ac0626ad1ada1d561d77644474b196f15d37217a4d4aeb92bbb5e13512a18f5f5b330edc8c39172da0eb26c574e15ddc91350e543cbeb12c583ad8959c8f))
(br 108
(k 6 9 0x1e216ef285bb1689861c5a8af986b7830d5f5ec2daa3aba75854d8b2ee28662c62d171b95ace514326e35659aba7086195d0cab323322f4c34bc5b5530e55ad63)
(k 7 14 0x664b52862d6b193f0f123a0db61ca705ed8b44cb1aba1225f42de699166187b97b17b0f174c5ed8b44c36c618c697b5ad6363cbd0a58a99476acc78b79b931e3326acc78b198f3562c66acc783a3b8b18a6da8b79b931e2de30ed598f6d5eb15d645d32ce5999605a9aa0b53554315d3a563058d9930c2c66d8c7574244bd3ac18e2d55d058c8f254684c6aba188fc9b90aeac612a5758b7247938511)))
(br 108
(br 112
(k 6 10 0x69b16157695771771536e463cd2b12c389f8b79636e463cd2b12b58372c39321770b797745da974462cbbb8a18b695b9255d50bbba231ae285dd470b592ae284c8b5655a91530cead6599376255d)
(k 7 11 0xb79872ba5ac51ca996b79465416b3958916b5ec9b0ca9ce698ae8bd9e65bb3a15d23432aa396b34c5747996ec585b85ed8f62c598aeada1434bca98aead6b19861532f42a6c399529c0d36a49517a618102ca8fa294294ea865563665b30ab95d655472d4eb))
(br 116
(k 6 11 0x1952ba1a53920e75ec2bd5762d35015e58cb334c6393a3121c915e0f273966c59632d55d3842f629657b328e8694bd9992d41765aaba2ba2bace95e16a14a574c355ceb)
(br 196
(k 6 11 0x16b304305e13928e88e8e12543ace4a6a33a5ac8b9ca2261ba091274bd3ac70aba0c7962dc99d6642cc2eeae855d5d244e10a9b5663ce98608ae8728e167dc9332ce8575c9332c5a261820479ce609c92f43759947499)
(k 7 12 0x2ba395c902ccae89539cd30b332c7906395e4885798b1225b40d33c4bd16b5756330c2f42f4a715d15e26a5e91e1822542f41cc950e7824a70e70e739a5391ec58394bd07089a2de6e4c7ba61c27ac182f594e26a26b3a658574b52f673966898738738dd3922f66097a8e8ae9d30d33965dd8b0dd3ac304c30c1474374af16323a59c1aa5896665839cb30b6aa6b18394cb15f16a5ece70eab52e9834ce762c1ca52b3a898204d50e73751d26599)))))
(br 196
(br 190
(br 171
(k 6 11 0x2ee44d3322e0e730450ca90c3952e08152b5bc2c2a3a1b118418d1a4cea761eec59523621ee15f4ecbbb0e54b82047a2ed5b0a17231e13ad29521321a4dcb62729c21851523dc609921cad880eb3253550c3dd8b7256d)
(k 7 11 0x31a665670c799664d6d0675875dcb6ab61d61a60d2e88e139c665111b12625e889861ce74755b5ec30ad89991995dc3856d1312f45dc226d89994c4cb0bd196ad8708eb17aafade1ab57c4d45fcb38bbadea9a660afbda9881ce3b8ab4c5f10db1312b65b4e76ac1ceb69536e42f64cd77049abecfb3ac3857c598d339c1cef08b6b925ece145d4b))
(br 182
(br 89
(k 6 8 0x18f0c7b366cade31e39cb7abe0e74d41b33851730ed58999174454b15f0a99c23adff054ce12e5f116f2a616e39c88abed5861d0f4ed5d)
(br 199
(k 5 7 0x15315f4fc57d6f0b90b59ca6a9530afaa6c686a95372557)
(br 100
(k 5 10 0x364364c702a58b0a95bcaf3842b42ae6395e7580a1bc2308c11525384d4c71525a95d55cf7)
(k 7 10 0x62cd58e757c9982cead95f4456f060a223bc15210e5ca224ed430b91d64ed670ab13b3043042ac893741828893b2e58b574394cc9a126a26adc8758548ae8ab2e4e14454b0d59ce26aab8ae8fc9ca348aea223322ae4cce56e472439c9db322ba268c286d9ca348368e56e49911109aa660d222247967060a22a1aba2d8276a1aba4d459c4cd31394872e4394575d70b91821b51102dc9939471365d1))))
(br 157
(k 7 11 0x738e52ae0b91f4729d63163ccf76bc1ca75abe39e26c748d7855c631ca74b46064a1ea989b9aa6659d61c0f72bd370bb15e1af2bcf762d6b0cd9ee55c0e1bca5cb32c3ace0c92ec324325a73543dcc890f0bb57d8b0bb1ce30e758f74dd7b)
(br 137
(k 6 9 0x79ade5eb561ca2659d0658bf9ce9a83ada90599ca879b6a987383166dba2ab8384e7070a6e5485b9b2ceabe2ae1aa08b1961166a4e51e6b796615e385376756b)
(br 117
(k 7 10 0x17a6d8c895b33a79ade0658bd274c91c55fd530d31c96643258757c19d66d6719b19d60d6f0bdb9216774439ce125474423c739c26559d57ca9b1609b9972f59d2ae39c15ec59990b91332ce4eb5e3325bd874446bc43d111af7441ce6da6e11e64aa610f0d30925b8fa16e7296757d77)
(k 7 12 0x222d786d8c96a4c98d091169c65c6ecf09d167434d5f30eb7857a6e063a22598df98622216b2ee888bb96b1a5bf72422255dc511116ee48c99677d495018e29c99b929f9932ce54d112ac54c0c931c44b3637ec8ad60e531c2d4738d934d5f6758b))))))
(br 152
(br 190
(k 7 13 0x1872dadc8c6b5206a982b6b3208897236274b721520e123d1117a0eb3a65ea8665da90cb8698ef1d65aa220529829a860ada65b32b7aa61d20639d2355116640eb445995bd5f16f18d63cbb8dc9a9058aeecc96a4cc4bc9d878854b4225ed485b4d5664c361c1a6cf98d5ac5b431ad9b521873ba77899adaccaa634219e30c16a6ab0eccabeb1875839d995b4b183ac34ce76655f0b7aa699854cab1a90d566415f734b53a4e761d4b)
(k 7 10 0x1aa1aac881aac2aaed88355913244d40abb62308578f31573dc91355850a99573542aeb595a7286a87909d9aa78992dc839cad0990e72b5b11330a913b2e5b139426439d1130429658cb52664ec65854ccb2224ecb90428fa1e226839d2f30e4082d4e71649935599))
(br 200
(k 7 9 0x28e57cb916f6545ed3b1951a72be3bcb958c2deb1846831dd52558b06fd6b62dc93845ece099d1992deaf8e48dcb56ab81dea1b52099aee549c2392caac6be8b79b90a96a430eae877ac6cc82be2fc8f5bcdc8774d90eb325997042045486558757461cb1b722be58d9962d6d)
(k 7 11 0x1633a46c9d105487d3ac3553b65457c61c324b562c26a64aee1d664c65d674ec57c2eecb95f3ac16aaf9deb19720c9133744b9099ab6d48bd95f6549d85c82eea1b4607d2e5876a45ec1ba979771c35ec1ba9797769d430b557d9558d7d02acb796354cad859987574c3058d5314a04fa862d8a9ac60de25e40885133294b32e4d90a9a6615b2b454ca530cc93ad6d))))))))
(br 154
(br 157
(br 174
(br 188
(br 117
(k 7 10 0x314a90c96a42ee64b0217e3a431474b262f6d881f44eb7ece9c21892a467c3146d38439a315891d2d4afa30e0d4b7ec38c397ed78c99770539437cc302e299d6fd8743c31418aceb56064b92315a707087098adfb3ac3abea9833eaf90f69c5dd8903255f6ac395df1a4196728888bbb3e64d991fcad8192d3abe3021c8664c0b4e08f69ce918110a332888d49d2e29896fc09f69dc50a9624bb61cb9)
(k 6 9 0x31a352748e70e75ec444222c391619913ace9521965785f84c9892e4624cc97d32ce519d05e9ca34861c55b165f430e53aa6549ce8782f4264c51826d8af054d3705490a314ab2fc314db384f7))
(br 196
(br 135
(k 6 9 0x1ba36c5ad970352c3afa75a860f773417217234b9ae4836ce51ce5599d62c172bd86e8cb5ad911910e5172166324f161d6d)
(k 7 12 0x322be93716a3c466455cdfb0e758f706d8e755c7b84dc7398a324eb0739760c961c3249d3ac7b93ecf832459b0e1b67ba3e091172c3819232cf126ec3860d676bc2eccc8b38b393a19d871cacf9d62b618a18264862ba24ddbf55c4dc4d9ee5f8c6839dd11af62c3a2d7afa4dd5717d26e09f3c4d11ca7b8325873320c92fab3b5e2ce0c3b2ebe9924dd9f3acaf))
(br 192
(k 7 12 0x15303758b714374a987bb16ce93a03e986689e25f409d3ac609b63947141869b8f71bf3ad9d3859911107092ac896d05b5113ad9904aae631659de518a2e64281d626932ecb525c8609b117d3166c430c6e982c896d0e1a6e1c23ad536743dcd5878b7e1826187baa6ec870817ece93a75b320bb9533ddb10b383c44d0da4a84e98a37499167215c51a71bb66c3c40aa2693a1d6274857159d6a4c9)
(k 6 9 0x274e100af384c362c33e744c315766d7d724c90b93a419d2745786496a3950f0384b6952325530428598fa3224e9c2324b93ad99))))
(k 6 11 0x1810569726443c45cb02dc835687aa61ca344f1068aa61a2789121b61ca4397215a374c90729720a50f71f4d11ca78b1ec483925caaebd979))
(br 112
(br 174
(br 188
(br 161
(k 4 6 0x79430e5a85a8fae68b09c50a10c31f5cd18ab996d)
(br 169
(k 7 13 0x5cc2fe61d9b67461c2d5cd0c31f42d4ad8bf6741f456dab1a90998c7285af30ece99616a1d134eceb5256c5f9ce1873330087360135ad38675c9332b0ae6bb8b08b0b562c2b98336d887d794156d88cc8fae6a22c58314548cd996ce9115b4087b323ebca5b4352f2ac20f2a6e16177d7f66cafb620c9214265613a2069a225a8a11323e8cc9f508b1421a5d1174264af84cdc35fc9d67581)
(k 6 10 0x444ceada2e6173674156ce94264cad8b982e66783c94655b3ad4b321933a46adb15f5770d88638f6cd9770ab5cc13a889b105798a34ce939d8b)))
(br 204
(k 7 13 0x56c172adba23821ba2b64eb3a64aee09937451d9106385f88b54c951bb1536bd870a3ad655b9a17752ca385ccbf54d9d62c3241962cc7d2a41d6166698fa5cada2ee1d6738b996d1771cecea96b887385acc350c1861964c8b997217362de727461cb326ea9ac233e3362282e4eb27c7385b5c11f5034c792d4428dd13ad684444296a3744e992ce85b5dd10f7241663e89d2e56154d81)
(k 7 10 0x18b16d5c427c62d5705a89d6755360462c095645116040c50fa275576841d44298109527591584b90dd1ad28e16b30c73aaec5862db11912a4314c8b92b882eee4b5615e9b862854d8b2d4b3584e90b30579225a84886755332c30c392c3aa6b99320a98f2b99722ee1a626e549ce0d339c3a2bb9920e73a4ce952a5ae215e27cbb8bb99d3242143ad612e466cbe84eb3a187774beac23e6196f297232553605a9)))
(br 182
(br 110
(k 5 6 0x152dc8a994b6a450c30c264c0a66a9831c649321524457152d99)
(br 46
(k 6 10 0x2ae634ceae20a9b024cb520c3a96296b8832c7d444a914329632a52c0c76ed8d0a528cc0a66a9932cc8c08332c6869a66a98f08a98cb724152658e76654b67579)
(br 54
(k 6 11 0x296cc8605a92f20c7264214c90598cb1f4a96651105a8853240b3664d30bc9962ae5f90a54864823e32c7d16acca626040cb5bd530cb52d79265b10bd88966561)
(k 7 11 0x3527842a6d49796040f2133316a99a65c81962ccc5a66a98dd8cb1332cd4b2a599054d816a452c4282154b5c452c30d5344432c4297122452c18654a2260499664332332336c0adea982a44cb32a5af2ce8605a90cb2e2214186a9a2210a2c48902a65995288932cc82a42a56f54c09932ca952d796c4157604b91bf2861722cd7b66561))))
(br 188
(br 78
(k 7 10 0x444285db32a0a161d770ef1736fc50b022ee605330186a9a625dd6f50c57c15f6cd5344c1961a464865932268e4864b3216aeea58d88c086c5770648996c459cdfa22c0adea98a985186586232432c996c45ccad88508b2659952dad0ccaa60c367476c4446b5b15dccaaa6b78314348a90cb2659d0adaee30e26418ad5987325b103259d0c9315776651152d7d)
(k 6 10 0xa984457717750d6f18505a9d2142d898aa580ceb92bbb32a9876cca831ed8b76bbaa6b782859d054aee2ee4c9b132c2d4549b11d27383c9b11530c55dd994454b1f57d))
(k 7 10 0x31625e50cbd88966433e50cbd8896645ec18657aae749ba04dcc761dc90c282d0db62cc0b0e4e8725873a4274748bba86bdafa1332ae18b2d54b06659d2a452cab9d23eafa1995bc0e2648e955c1a90b46659d5dc0e96c56762d4b37571))))
(br 117
(br 171
(br 196
(k 7 13 0x3024c4cb16d3241d43250f04e9920c8aeade96d2ec16d32587294c0afabb84c85294e10f2fa4e98614e0be97a4e9860bd30da504e98664aee6d837e5fb2a31e17d10edf8b6b1e5789f65c324c584f8638bf13eb388b654a50585bf574d298f0c51b65c87b8baade2bcc9604f30c7b6632ace86058716d16d23dab5840c943cbe98616d6ccc3a66ba83946491e2dacb9815755304e8c53c421ee898f54c655370db0f132c0fa26e2758b30cdd224e7)
(k 7 10 0x2e211231418f584c5262658c085f5815d417abe96d585b92e427406195acbb72b68ae9316445f418abe98626661c61db95b437e57d9d0a991e2fa628beb16e4abac082bcb517515a61ae26485f57526215d0c32edc91872bac58574dcb220e521c5f5377a5955845dc3c42bca91373623c5d9022cc34dc1f57d725955c4e9))
(br 169
(br 174
(k 7 10 0x192b68659730b9932cc8e91a9111664b95845bcd58b78b7b3a658b098b2da888e76241ce548665111615ccb9061d732e58b18717362c35e6accb0cb5cc43ce75dda91115b57908786e85997a4a9890728f6bc86289b9bacc9320cb31434c5e4ef2be3e8314ef2be4e84f97a5c8428f70b9aee1a6c3a1e13a34d5f32581)
(br 186
(k 7 11 0x17a3dcd30b91d2638294c517a658c08b7b12302625870a502a5a739c6598a1722a4bd5e4a718b0c59676bc7796f16d63d890c7b2a5b57918718763c5f56f605330be8bd5dc325810c794a2f42a4e718f30ec58738878325a95f5115dc6743257d605d30c5b6239aca864b02de8b996108b5e4b68d497d6045f57732cc3)
(k 7 11 0x32a6596a09791665986b78ce8ceb022de36e66d8f625332c2061cc927d1109f5cc59cbb8ef25e658648c71962be6996a21e0bd6755f29c5b42fc6bcc3b1eb3a663020c91dc325a70c92d5110ca88d10e312528459866284e856966649960a97440c967454bc2ca889aee09d0b53259d604bd5bd79)))
(br 161
(k 7 12 0x64864adeaf83248f172b681c9274c9064adec499965432436c8d31230d8b5741766eac2079b5a30d5d15d58436c5b4ae99242ae60c93cc52d670dd0c35d56103258765419261b0651d5d2bc0d30b505aadebe93a2e57957c312c5aba3125e4574b9584bd)
(br 165
(k 7 11 0x2ba1662a46e8ae992b687381e6ccadac3a62073a661a90e75f5b906498e3c59d61d6d16d1e60af59c6db3a17a09d26ecf95273abac487895f15f0b9adac396a19f2deb3863ada9983123a434b3ade81ce9bb3a2eeb9b5219231d6d5757106482ccc91a6af82dec49927984f9b688831ce90ad13a6486492f2bc658af96f06daee4c4c726e5eb3a2ee27c5bcf35cc13abe93739d79)
(k 6 9 0xb8ade1752e2cc96129c6041d278ae2998324b90274c92e59905e91170c32ccea2639d61078878b52548e9192b885784dcdd18acc84a9a90b3724b91770f127cc96055d)))))
(br 137
(br 165
(k 7 11 0x19e65aa6c48af81770c71bcab5bccb54c2a4cf5e418e33d733a41a95e5731ba798c387489b952b88558bfaa64dc0c14dc2d4b3574e90ae99e2bacc85fd5d54c9b952c4843d7731616d67c2bc2d4d319e4789d5f49b85fd8d17f2d41822d56d43d535e4e7)
(k 7 10 0x68b3e1d228c5a839dd167d5d039cab5c5330146b09cacc81672acd32bce95bc5fc37e798664bcb7ebfaba3120a117ad3af22e63a66f5815742f45e4c105aaf2ae9ce8782f437ebc99663815d28ccb6242842fc15663b4e5e86785095615663996bc9ca195284e95bd53))
(br 152
(br 171
(k 6 9 0x1b639464b721ca3c47e4a90b510e5c8678e563c64b1218d624073986c4a1e59d8b061b12b7aea1d205a94630ce95bd71)
(k 7 12 0xc32f4d31cabc843d7317aba845d9f1ee5bcbd8b797b57d470cb16a30c05e8b934d770d318e619de3957954c1a6be8778549ceb68b88798559ca3121525a9ceb6b0e2f621c578af8a716f14e7b9b602e4cb5b48d13a1b633c1321f416a3e972b69966286755f2f4ef15f063aa6539ca17a16a634b395605e8812a4b554ce75e54b))
(k 7 11 0x78878b0e5bcaf8b797b068ade438b3584312de8ce97717957d5d0304ab39cbf81bac0afe0b539cdf9a963d9b06258f39c6e8cbb02bea661bf1ba1771796fcbe9a677a2232d6f54c2e43758905cb721e210f224e731ec490e32557))))))
(br 152
(br 178
(br 169
(br 177
(k 7 11 0x3bccb15f19d3665f4e719e698c095f1b96bc55cc586249165d6930c18634d6905fc7734d7d45c2d269ad60afbaabe8305d519d17af0b5e35a2be35a35597675695e411a758758f72cc384c499612e18f234eb30c65cfe9d71891dc65daf34d87)
(br 183
(k 6 10 0x2fa5b4b58c0817d65d6934d6b21dc702ac6d98e70a26069b2a5a9873ac16a2d644487192698699d616b16b4448b16b11121c649a67085ac5f88896b21cd33bcc3)
(br 171
(k 7 10 0xe70f20e108b3559d3947b862419a70b56458b591739419a77982d7831ed59162d6728f70c91aa372624b93059b0bcb6260432ef988b30260867579312d5abe1921892f2e68c7b3aaf839ad9af21d6c79de0c931cce8c7b1a19d5a4cd38587)
(k 7 11 0x72860c2be498c36ac324a7384172bc9dec38e39b339e50ccb85e4ef17ec39a61a664c63c63c699a32d4192af98f30c6741c245a5ebcb5619d57c64829cef2e6c786b5b133abcb0e758568c78354e11dec394e31e31ac984ab6e093385872d4f7))))
(br 161
(br 183
(k 6 8 0x19e3ac3a4258cf34c2bc7089f9de5582e4e50eb2f45ab2a17a1c23a5ef0d892a2f59730c17d6f4e90ab0b48fa2c4d32f42cc6d86edaf3225a4d33956b)
(k 7 11 0x30c5aac62f21d24885e982bd8b58678d29737e44fc9789fbbed884a8e53057b17315f68c34d6b072916bcac65c8618b5061b1eba8ce85e982ab82f4c15ec1ca16b394bd675690bdada0eb4bcd68b5860af27287597a568bd8c696a2d22aec8855db92d2fea2e5ac952e464c1d23bcbb18f43d7b2ad8b19303ad5f306d581de69aeec9ad208b99ad68bc8bbad25e8b49aa1775a4b958c1de698b685ead2304b905eb3a304d55ed7d))
(k 7 10 0xc136c64b823125e86d8618db0f775c3a59126c5b4e12e40499a65a85a97231d890c3b12b7a7e072b62324d48cead2b782fa4cb521c21eebead20be92a699d21691d2b7b2a5a826c2ad8b5ecab818b2acd33a447869b02b7a2e17b2ac1929f8b52f66998b17b5f434d6f5ad47)))
(br 184
(br 169
(br 182
(k 7 10 0x35439cc14cc30465870a3eb1831460a662fab1952cc82d4d516b304222458c6ace64c3ac55d673266289998254b1218a1932b455c4d97d6f459ccdb1a6083359d0ab9de39cc11e418ac4852d1f0db2beab982296634deb3a54af218237e64cb186699355dc90eb604c9)
(br 198
(br 188
(k 6 10 0x7384f8ab18e234ef304444334ef0e11573bdb30cd19d38415a7398acb8f21b61573bc39c6295a0ad39c698ab9dee28abb3ad982b5d90be8c131456b8a6759706d8c52b430ee883ad676d4bd624a9)
(k 7 11 0x2a4cd17ab4a226240ef3342c65498a33a70ad21bb1110e123d6365d990c99676ed8918405698a06199a889c23cad21de448445b316b6ec6cd6303359d385990bd624a91971332c61d630c444bf384152889a646830cd32b4e92d418a569993120a923434cad3a595))
(br 190
(k 6 9 0x6f4c08675ab30eb483165e59361cbfb6616f5e4c08dd811c798bf6ad9d5a461cbc8ceb565bd9957c112cc8dc9990889d2c0ade1d237673834cd52f466464d870e134d115a597)
(br 206
(k 7 11 0xb32c62c6bcb660d5182619b62ae65d6b05a5c10c1116c4936169192e08bc895116c49a60c33ac39cc10b1ad2664e92a4ad0a90d51ce3ad630549793bcc107596a17958c1522d6dd9863ad6f17c0872a4758549ce5ab262f228e738eb22cd32f43ac2f275abe2663dc4cc2a5793acd305ead217a18e65952778b48a11793325a4cb058d992a42e60d4a95a511384cd)
(k 6 9 0x5a8c91b35e45e434ebc9a6152c495a1921876cc2a5895e4bd017ab1b92bcb5a2d224c6d96b47434c35464b122f2302c497a30e1ee215691692f5ad0bcaae1866d96b47595)))))
(br 163
(k 7 11 0x1691ee52c1a673a663320d33a42d6cc857ad2668bd67417a58afa34a0b59c23bccd17ace97d23d6f0ceb324cc45c39c5f4e11d29987496ab387b816b5cccd67599069b2ebead25584cc5aace0d35ec5aabe13315e2d5993a4334b68c132465415e5b8d29a61a62bcbd0b119217a4499ace85a816a369a6738e095e0e710e2ccd32f57d5a4d5)
(k 7 11 0x1b616d30474b6a6a8548c90b6b325a834ce11ce2d5870655c91731d2cc9aa1d2324c75ad5f0cd9c23bc5f45f51d39c5f43acc90d558d2f16304592639cd357c1262e6b6a5e0eb24d5f0d30e9354559ce312324ab88f8be9522dac48c957ca761c0e75f48f1560bd57ca90be9c2648c39770f34bcab82ae63ada332ce8d2854b32beabe53866ce71e60ef58d2f0699de0de70abe45af20c39672ac5f4b69aa7383256d034d672ad9f0a55fcf34cd4b)))
(br 186
(br 163
(k 7 13 0x758c9724cc9570bd9ca3c4be8b9b32b4835a748beb5215a05c996d29915b439d7d6656706ab923a5570d6ba635ada83142c4d56b59918f0d519aceafab4a661523c434ce904daf6af9570729620659a62bcef1ad0bdb3ae1858b32729aa5f434cf15a5170bda7e2f6698748f31ce9986d8b78ccb3e5ecd357c1de998889730cc9aa5f59d34d690788c97247496955d6b)
(br 165
(k 5 10 0xc93b22dac4abe0d68e61ce33a7893e366bd86685d06b5b33c4cc93e1d16757b29d5f5e439d33)
(k 7 12 0xd518e798db18917b66424c664bb05c976da96f22c69ccc8c4b6a5bc3bc649d9197625870c4c021ca3250f654a757c4bc5dc3bc72ad62d25dc6a45dd695f4bd674b989986657d45c312c8ad6c783ad791916641d35f4cbad22debc867d8963c30c2fac491227c5f430d6f645ab2f4186d889f067ca770c30d6f74c2f2b785d8b1665915cd5f0f123a0e56d47882f4c35bd5f55d43)))
(br 182
(br 169
(br 204
(br 180
(k 7 11 0xc4857dc311663c372215b131218a888fe2964cc63d892221eb6616345c5bc7bb2a222bca5e31252c1b68f8cb0c34456f18f222c98b791f31231ec9a66558778b10e517d35a668f20b1a2e6683bcd519a5a9120c7a22ee8708174e12d466afa1331f5892a59d)
(k 7 10 0xcb0e76ec1976cd9d0b909926d1108b1bf265ad0ceb86132d8afabc81866d98f47c45cca8619b663c59d7d32c18e3bc759863365f5794456f0f38bc9d6af86a8c13863ad7d58c28e658cb831ce11d6b78ce8c15fd1103844fa22df860b26cd86286a847d77384ab18f18f2ac18e708d53ae6ed9d1f46246a8c49561aa6ed9d0d53045d5f533))
(br 180
(k 7 12 0x3acc919ace85381c247b3a5a9ee3124444288d1921ce62847d972de559a63666743c8f707396a1fc1cebb96717d5bcab34dc108899a08a1a63ddb107b95abc8da0d3146708a703ac9f1c2459631a699902d6831e45b6616a1b92d5171b34cd631471471fc32c59caf8fed98c996f2acd30a91b9312654b53dd850b911a31e56833ce115f24c6758f22217265415a5cb7253af21c232c58db328e8b819af4912172334e11ad0f239ccb4cce5)
(br 196
(k 7 11 0x16b0eb2e61331754b72416b3048d16f2b5b10c69ed19c0a8304c6a668883e87895ace815669a6636b8202657952c58dc90c96046d6b40bf99699a9655c18660ade0788c10c45491a1e21d65c8a92b5bd163296e4b0a1820aba228b96b0cb1821a63059b4cc890d317332c3045ad1123433cad2a42663498109a1b61226ab725ac2fcc78a51b65acad2e4e5)
(k 7 11 0x2e652db114b3026483541226a8d88313048d0c10ef354cd08d1a6204ad6143044cc3e9aa2d6569ca30230218f5f5636b43dc5bcd32c61573cc78982c2992dc86f4c119317d6dce49bd67407b8dad8a9619d3ad636b444433456b3a6b433445b7234eaf83ad6f18d4cd9b39579))))
(br 165
(br 188
(k 6 10 0x708e50f33fe172658e166417d29c5f48b6b40c1444ceafacca5e2ae6741ced687991f0f139d9927c2a418ecc88b0d329c3942176c18acc869a3e55c6f38411f5f5992d55f)
(k 7 13 0x664bf9ce60c1976657d1736252f0356ccafa73abe064b0adc86757d5a45f439dbb05a59d5f5a56654708f1ce0354ad684b90e50eb325b9078b5a0d56757d5a40e10af39db133ac597b2fe2fe78cd5ace36205a8fa6ab3abeb32a3a6615f3242fa97897973325b911f2221116957715f19d2946e42659d2227996f0e7222cbafacc82fa738dd9e68e8cc867cb3192538cc96a97832467d116c55f62587))
(br 163
(k 7 11 0xaf85483055757cb901b660b0a18272972dc8cf87396a222b78bd89fb6227eb59171432fe182be8d8b2299acecc832ca199d5ec44d6f0548b96c4ce9d618f395571991996e41a63dd9d5f40856c4cebfa362c28385b1665952d419ad68d6b8617f34cf10e50c29a633a72b2ab783f8ab1ab31eb38888c7b662ac3559d6fd990664d56757d4cc1a6cb834c579aa7785ec35a6aa66cc96f39434cf145d69)
(br 171
(k 6 11 0x1e2548bc9ca0f1066bde478e494a1e25db821b672aee18716ac48738639e636a62cdb5ad3f0619c23946244081e6325b91955a587182c28a18c39b1624b4870ddb5e4e5354186e08e53c53b)
(k 7 13 0xc09165c82d6b9972538cf8cf94e1871e273b626058909dbe221439c39ca761c31e708638385e729c5db42302dfad61de1951326a9ce5ab3205f5873ac3326aa22b481b669a22b780b15f4d33146a82e4a93847585acd539463c61c1ca6a8f167430d8f5acaf06b4b91ca3c51730eb9830dab061cb93acbb0b53dd3b58d43)))))
(br 165
(br 188
(k 7 10 0x4bc2aed9997079b8a6b577078b365dc29dad57d9d11136632e44577634332e285ebaa2ee1776759754c1ce444c50d598ad286b4bd50c674674ab18acba5e3a627c2e4549c20e181438a674670e16c5ab111664a71e9088b326ac470e120cb557d7d)
(k 7 11 0x1b911f1d639d5f0e751c31662553045b8a116c4abece98d0e72a612a2ac5fd9d51c274d59631a6afafa1ce0d69aa5bd9d0e735603bcd52757f0d56a4bbb3abea8e0d9b12cb862dbb634166316ddb2ece865d1f0eb5bc35aa397d3bd8554d33))
(br 163
(br 190
(k 7 12 0x1561562feef9a66ac38447c5fe0534c4cc2665e8d192aef92f6adb105eca998134d1707598a3241ce4a84e9566996a7486992f07bb1e559aa19375c7659f0384b56548b870a66d58758db899b761cecf9c2cc8f708107d13a548c90cb3344911702c49d34cb53a41de4ccaf04095e39c1a44497a698f73559d)
(br 206
(k 7 12 0x5799f1775ecd31ee4cc704ea81c23e9cae287bb5a0bf15e69ae60bd26c7baf619535a7284499a08734c3497ada813a33e59ad6698f7266cc9aa2ae65cc08758f75cc17aca8758f73bc2d42748b1d63dce10df9cf1eec99a6c2aa631e1de384d298f0d50d566cbba6633e8b96b714384999172d6dc83249d1ca1d65e8cf8478ad065a6629c9d644a91850659a932461419274e16556f)
(k 7 12 0x3bcbd6cd3354ccc8cc8ccad633245da50758d31eea98548bd30ab781566ccc53fab9985665954740999aaf4834c6c4ef4cd53614013a3997226d7b0c2b926cd9334d1704e9a605e91664cf12a67594e2a60af2acd515305ed85394698af354bd034d8532ea99992b533655ad)))
(br 161
(br 190
(k 7 9 0x61ccd3ac1c2b79a688809f335873ac6997a356070b0e54baa21e3ac5a8699c2cc887834666b5675a761d61d6c385a9a65eabe1793ac6d8c38bb35661822ed59c23326a8bc8758ef6ac9d44430eb5877aee18730d3b070a223559d2bc33c2bed583344e8d52259d3bc57ceb2f563)
(br 198
(k 4 7 0x2d63c5630d335a6cc3ac69a2216f5e4619b65ad53)
(k 7 12 0xd54ec36c2b57317aa981e25eb721de1c2c38cbaf217a78b5a18732eb592f6240d35ac649e2bb80e52ecd54ed57066b220ad34d6f19935444843cd50c33c53b19519a3165bc7895aab85a8cab221a63cc386e9991394d50e1b1235a08b6fcc4b16c88b53c41d64585ab86b797aaf8111254549c2354c30d325e2225cc4a94e64816a4083adc31e6549921a66a8679ca56870cd6a761ad3ad113343bc75875bfe2ae0a7274eb74cbd54d9d)))
(br 169
(br 198
(k 7 11 0x2f22c41a4588bcc02568e904cc6396a74a220b1704d31951624440696e4ad07396a8898a1ce3ac7b9a6cb85e5c533a0ce97a428e96e40d35ac63c6f0e924cb52c418a468be97a889de17d32a04ab724696a7483ba5a91a16a2a4cd4443359d3841eec78b19951874cc8bace2665ac47d630c53465ad8f65d89)
(br 190
(br 203
(k 6 7 0x30c4d8698f762474834c890bbb3251a2218616a16a3e9a63ace70c4899b3a33a45845ba6d5859dff0c71893add361cbd)
(k 7 13 0xb198f05eade19d3841d6c79dec3b821af0384c7445bf1b113a58cef61c162d593363db30d5b1e5bd8906fdb133ac3abe1ab31cca8d8863cee96f665894cc5dd1759c17ab798719d58c4523782d4ef0b53ac9d834c3e96a73bb63727883ad870b558c6997ad9af20f763cbb84bdb133a58c59c356cebaec3abe1e22a42d4bd0f6b0e2ced5b0ad9858db509991775cddb56c484cdab1ee12f59c37ece99375d877058b))
(br 206
(br 203
(k 7 10 0x70b2a14e214c4aae0db26c31ce947c316f69890d789995670b5a88818e42aae0d3166708e947d1d0c91c10b51cac49360e92d47b9a6075624788e518932a649525684d87295a1d613434c830aa1c251869ae68899a0ef22464c668b21633bd770eb073936163164d59de5a8c393eff86d8458b1abe4d83958f2c66bcef056b2a624a974cbd)
(br 188
(k 6 9 0xa919a0f2324325952742f43ad8f222778548cd0c7b2a4e835ec9aae5dc3ac7bb1e7785f9a6d98384384a97d4324f10b52f55f)
(br 185
(k 5 8 0x16f0b79d63dc1eec78c916f30e5999a0eb1eedf897b565bc9d3845bcd3)
(k 7 13 0x872ae2f423cb593a5482045497a0be1249d19a778e098930e6982a4cd06ad8955c519c1274e1074d876fc714c09955bd5f063863936af81d647abe39ce10c3abe69861dab0f76fc57c6a4ef1d31de6acbd069b5656be61176ac0f71a61e4b5764b5b7e4cdd709798f276c48116d5baa6fd5f0bd09d23c1a65e91277b92238ab8648c318f2d5950e2abec38638c09a68b8888778e163d332fd8b))))
(br 202
(k 7 11 0x2b419256be221431456baa54834cef0ad3acbd18b2e618f57dfd3bacc8384698f7354354308a97142f4708c90eb2b4196698f7355b11d2c2831c699aa214354709891890b2328624e503ada83548131431c204c51333544cd890709aa3a60d302c293a0c29de30e59cc2b126597a08117a629970b3b0ac495f2b5ad)
(k 7 12 0x222222998cbad60488c25e4d50c7b66d881d656b623822e6ea869c1a6abd21995addd0eb1a61d6af8618a73bdc5474444c48222668d52c42746907b9aa624b909d3124444511123a3124e852f487141d6c396373d2f2d6bc8c9847d9334c0bd61c5c94e19761cc33ac06993a64996998f76c5ad)))))
(k 6 10 0x18547410270b3a0e1675b50bd152186af98d3c430a30ad5a3a3122a470861836c57992c48a91c2d5b3a6358b)))))))))
(br 176
(br 161
(br 116
(k 7 11 0x2ae2aee48abb62be80d347d1770c5d8bd9635ad8d0d331a1a68b8528b197661baa4a81765ac8b5cc5e4b584c9768f82ecb5ac6ca870d17186ba8bd85ad7b2ed656642c66284b9723865acaf16b3045acbb17d2d6b98e18bb55d5d)
(br 117
(k 5 6 0x2f4d30af16515e4cb321ba1ba4cb1215e264ae8d88992f579)
(br 121
(k 6 7 0x334304cf12e30ea586656f16b29655cd51ba57863cafb3e1322f22bc7970c17a4c824cb52e48f05c85c97ab797b5acd3)
(k 7 11 0xab19a30c126618cd28c2e4574664890c388e2ac9930caf03451f0d12bad8851863c8f1655acb5664b90490b705196e22c190b291e24b324c8ae8344dca3e2bc5ed6566415613a4a96a1472bca32e433a595995e47934c25c33c689460b928ccd02d4d124cb284c85944916b184b92f4d3058cd124cb2858c57c93345570992f4bb0ab04a932618265950b72ae58ca30b79565c9a21866a86199a05a9792ca55972264d32bcef))))
(br 165
(br 104
(k 5 7 0x598f269831c69932cc9890439a609312a698f215e22c638499a65a9720af62415e34d7f264e7)
(br 174
(k 6 8 0xd4afe54c39d832e2172684342b4999352a3ada0ab99e0d339d1f5f57b0c11d23421b68f8d085d86f36dab60c1a775462dab39c69d1f5f589)
(k 7 11 0x28e6982c6679262bce115f25e758b488f0b1ad2163664993140f26989b1633158b39c36c2be4798e34c58c2cc6595e33a2ca4798e04a98547c7934ce10d316313634c57c2ec69b3ef68ee18938a498a5069a3e6d91a0d33a4cf0204bd2ec5f4af17d2d56939d17060b120d32e4e10db1a67481a6709725a8c48798cc9c25c94e0e10e22755f18d153614664816cc163314e72943ccaf860b122c6ea8724e96157d26587)))
(br 163
(k 7 11 0x7796d1811de5b56f07596515eb78e796d0609a615f34c35469ae6428698ef2da57ade4cb320b7b026996b1570d373d5d3a41eeba83325796a1d2778c5ada57d6f0ef0579c2e48e955cb916f1a61667582545eb3a0c7adacc8bd654b506596f2bc366c98c08e967cd345c1de5bccf9a619d6ccf75ac32c3dc6993a30259855cf398a0c5275cf3bc3156d57569)
(k 7 12 0x3e6c09733bc1d677aea1de2f5630dc9c223c15d5f5c931430e1d5bf2fa64c6ccc991e2e230a4cb3a2be2e4c56242fa31e54dd5031587724d88c15c4c3153574e90be95e1c23263842f4c56cd530c31c233e3845c4c56ccc497b63c5d55f5e557))))
(br 188
(br 161
(k 6 10 0x16334e3bcb7875aa60eb336648778eb5f43accd8e6847d9f7f462afa3fbbe27617b3a51f18b192356beaaee48bd96f2ac1763ad3b05b97d2a6698a99d6d588f953306b98a98de9a118d67d7d55d87)
(br 157
(br 196
(k 6 10 0xf70db0db69cd50629d636c26cc682a5e532455cb19b6f48d88619e51842bcd97145dc5583acd961da14dc1b67bb160c506293a2a4a306a9ee5c8d25957d)
(k 7 11 0x38a35409f30d7b3a4bb0c910a65c6bc61d5f7145ec5f55f3a4eb070b8a16d2d4bd9aa7b832e5edaf1ab57dc50cbafa17b61da13a432ebe9aaab87b8af35e67c17e354f773c54c2a63fbbe2ac47d8765cb697b64c1b67b8cfb822a6cb95f15f0f72ae1ee21bc62bed797b0c92fa34bbe0beaae3ac3ac696ac354f772433e7097b2adb1))
(k 5 8 0x758605b13dc5f4ef07b8db3bdcf0eb57c3dc7597d0bd1b26db2e2fa2fa779cf17d65c1426497d57d57)))
(br 184
(k 7 12 0x1d20f765da9054836ca91f422cc53a5570c59376243120b32a4d31f462b820d130433260952b6862dc10d95b5a111f07d0e9315c15f54b19f0c59a63cc21c59b2658da705195614e639910c57059b18b3225b5830b6abe2beeb862cb1b4e22662d9b36cb702da6a9ce3ccd9062cc5704e96842de645891a70c8a3ecc86c98962d6d5ad3f)
(br 192
(br 159
(k 6 10 0x599362d6cf84c8a3995146cf8b58c1abe63b320db60caf8324db47c704c4b46147384748c91891841dec1946558af98ec58b58e296b57d37)
(k 7 12 0x62d8932e1763ad5f0bdb520990bb2ae7498ae099106d9eec593a2f60c936cf72ac0c93ad5f54c32e578bf064b8215ed58c6875aee62b3e1763ad5f075abe0c398e749c20c73a4ef54c2fa62818a759920c539cd90be9a1314e97343846cb0aaba6e1a61327b8315c12ce6442f6d1b164e83bccf8c5af6698c59993dcab19331665c68d9b074992b4aa60c9aee758f74dd47))
(br 180
(k 7 11 0x2ec55caf0eb1eea98624afb0abe81aa4e8c39d25d86a9eec58354f71533ad990b78704e15f42fed490ae28c297d16d5bc6642da59ade42b6216f2bc2742d65fc6f2cc594c934ce902acb31926989d9573dcd551c1567097d3426243643a44e99232862c5d17d1c45f43aabe8de22ce9314332bb8bb97d62c5dca9b262ee5f57f6a42bea99990e92be5fd7d17d6a45f4ccb3e3622ac57cd488fafae4b16c2862ce11921c4156c5b120ab62cd55b54b)
(br 161
(k 7 11 0x7995716d57c609870799913524a8ab9a93157d1a31e655c1a674a3e1a625447dc908f9d260b1623eb793a03e8695b5c915761c1b261c2344a982d4861c8d165255913a405b6ec304b33646d8b29a6798ab9de5c8b68644d90b598b34eb68d2e483ccaf1cd18aea8bd0f3365870b5ada132629826a86d8488a36ec1fc519921a67993b1e5382192e68b797b2fa316a5c420db3ccc1594ab)
(br 165
(k 6 9 0xc188b8b1aee3aac18c598324da103163a9936ad830eb2c662d6536c3a464dab2ae12ab29920a9754628548b292a315a909907f3a465cc5aae0b1b1674a3e0c592a60acae681e6e4b562ae6ad7f2be1ce3a51f6157d)
(br 159
(k 7 11 0xb1889b3639c36cd09e61af30e6d86d858cdb69cd50cdacecc98b4ec61cc587549d8ded08c91bf2ce4ec3aae484ec9b305910c761c2dac38fa1c2689b6c1813b3a473982226c39d713b714b7192af8c18578c747c18ad18e3b2658d370cd879b5e08d0fa5c9d2b2879a3eb786153b2cacc86d8e709b3469d84999147c64d5762d6b)
(k 7 13 0x18b68cbe818261992af8de98b0c5316c2ad612e32a1927497619257836cf711f1921ee6d9aad385dd9716b6442c62c62c6f293668cbb98a2cd854dc1ee5c9c12ce30eb6875b0acc80bb57c2bed597e60aae1b67bb161ce2bc7b817b1364a982b28690c99eef8b5e30a6641e639c990db2e4c118d362664e1028dc9614a967c55c0ee739763ad5f5f53b))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x120008d00000000000000000000000000000000, 0x4105d241200000000000000000000000000000000) :=
  (br 120
(br 103
(br 160
(k 7 13 0x15f2ce3061896842a5356c45dc2bd836356d1792b252415f3a4a517230a62a9a2ee60cb59671435641a4748b957cbd5d427aaf860d5f63cb58254b91832865eab2b4832d6d0ac9969e8658b6b5615928c1a4b3394196538a5146ba97ab782d4bd18933a534a90893425640bd5b49e8bab16c782f58f77c6918d25417aac86a8b5152c7b3a598bb92f0bd684ac8548c512a16d2f454b3ac794614d6241524dabe18f6756d32d63)
(br 181
(k 7 15 0x6497aba8918c35b404d89167cbb5d42f6c79695640ce22cbd152b1a8608d48c15e65ac63325f42daccaae17630c0349162e8cd3d4c78918a73249b5d413661ac6cb8ab86256d58c50c624a197a5b5755e42ecb185d4bd19a61adea482bc5dcbb14e3945dc26cc331c0b95e5a10b91aaac916ba8658a48c70692a4c358d4d)
(br 188
(k 7 10 0x17d31257d6d12f17b2daac8284b317d2e433a918b326d5f22c624978918b357c2355929c624ab8b1a5e09b0b92f57518f0b539c2ed575b55f00f26694e72848cbdaea5eab2a18be85f4ba97a3252f0234c333458c2c64d8c7a86ba97aac866830c47196186538648cd26d6d2faafa921b359caf8b695f29c3145c8196d9abe538ac8b930d75057b3a6cc2a4c355d4d)
(k 7 11 0xa327a0bd55d491891834d4b180c15b58f2ee9aaae57c0c90c91fcd999d5b49eaae065adaaba92ca96a2d209b26aafa862be1529aaae17231254a9a2ea2d466a922d22ea58d430b69754d5570ba97a3354915718529231c54ac6a6b4617a2ead999d27a2ea2d549654c3))))
(br 106
(br 98
(k 5 7 0xa197ad6857d755b4be8286ba94d5aca09d20539025784a92e2ea0cb2054d274c9)
(br 70
(k 7 9 0x1644eb322b21541965e90a2b26b49d5a4065a82afad219630c6649eabe27abdab2c285e5bd072b12d2a9a2f22f2179394c2ab2de819624985565a501646d2645ac32ccd18644b3210250430ca09122be3486647d32a505595a56d)
(k 7 10 0x52c4982d47d0a71cc14e4089321cb318e12627c61c4bc730d2538539ea14e669961416145049e97a61827ccd09f2bc32eab85a55f2b29e84c8baabe58d4106d0a16154d30c5bc17a2bd834fc60c91a96534ab3bc5342eaac8265593045a9ce12e2825e48704ca82579660c630e16410e6455f68c2ea438af52c087204a71662a9ce5d85e8a70bd1bc22c3885086b49d1cc2848b3bc5930d43)))
(br 115
(br 101
(br 171
(k 6 9 0x609323f82c6a695229a4c8c78b693d57cb514d5ac9309b32616ab99762be0e64d9932e61a331e61d5f2d6898304a930ca7)
(br 165
(k 7 11 0x1835f49a8b1926af8bb9632ce1995d45d5851756848126a0851a44c8b69722be56ab20b19835b57f1891896cd671633122eac2875b06af926a08b382ac5cadabba661de0bb936acb121676cca695917711ce6ada1df346b694d0be90256416a395bf1752ec9311c534a157d79)
(k 7 11 0xbb8c35b4a686648d1deac8126d998f5b415a1724998f50424cc34f4085394b9182ac85e857d6d2b5495a42b417230667cd588e7ad6d57ca4857cad18a28230cb9535751a330e56418f5b5330d09590a925ec792ec18c68b4a7a0b96b56d24d410b90690c7a6630a26cd198d24d892a54d1e70ef2da9991f52563)))
(k 7 10 0xa95ac1522f58d0b55b5410ba9735f408d2e4b516327ed3adaaf89985f55f5e46342a4174b916a312d3adaa0a9605487314ee98b56341525aadaab8749c10625752e5350b91d27a42cc3a48b69c2e49f61455c30e598c358ca9534c5))
(br 114
(k 6 10 0x14b0ba16a9185c9df18358caba761729799615f24cc709192f31ca50b7899ad62662664ec2b45ca82b5ab216b4cd4d099aeea599614d5ac1594cd7714d5ac9b31cab)
(br 116
(k 6 9 0x13e2cd5f2d413e5d85356b2acef047d2305a8fa4993607b48c57c932f45642bd4d04cca6ad64d85e952a495615f2d457d4127cc7)
(br 117
(br 100
(k 6 9 0x13e4ec97af227612f25c1264f97612659abe5a84c830aa6b462de9a93a18a15f1f4b7a6a59830aab9de16a29a4e9754d49f09e94d3462c8534c50932cc6f0bf1495bd352a4c3)
(k 7 11 0x605a705caea61c571632ae9d8a494b04992eafa5e05d5410c15e51302e5755046043c94e498898539130c160ddf34e59abe4f8b183bcbab0612eb78a6b5a2682bd632de318c69ef09358c2b462aea14e7bd6f1e42be2c69daae5242b42e45498aa6b026184f8a48a4afa3726355930ccd))
(k 6 8 0x5a93b0af96a4cc9f060ada564175165a3159635430b5b7204dada2eb3a18e30ebbaeaa48325851630a661d49534c3)))))))
(br 180
(br 190
(br 78
(k 7 11 0x17b05897a7586a9ea6195916b195564384b582f4eb29c3841627797a32a26c385a31627a986afa861ee3bc32caf9c23363543555f25e5393352c17a16b5d4cd3bc17a324c336c34627657cb130ceb1990fa16b2a4c9b2a06540264af20c326c658548bbb5e2ee51889444152618bace84593307b13e538668a930cad38470434c8b3a549)
(br 102
(k 6 10 0x6645eabe4cd4b0ab1c23bc57c44456af21deb594e1de57c346ceade1deb587798e0a9384ab30c1de1a670ad699a921c23bc9982ecef1d6538758e10b13bc558d530d43)
(k 7 13 0x2de34a61839c615641792d6cb9590d5172af97617a0eb30d655bd4315f3ba1c4d487391617739d3352c30c1161c25391e09b39cb91330e72e56350c57c978709164cd4b00c36f4f0847b32889c2222648e91f438414e6491e31cad1870e91b40f536ab58fa2d6ca9796f4bd524a9)))
(br 183
(k 7 10 0xc7a9214350460850d4116b304bd0d898650ccd5941de29c34cc333430c30472ad6a18b595f31e52d856742ee1caafa9205d94e30d5f50c2f4524e10ad1721c22ef0291e1c2cb9caa0ada17232e4e81cab585ad8b18655acaa184454152d8d05babe17a32c16e7a93a2a54107aab21965ba6606d98d3044e97a32c32c5e9d62be184d88ac93a2a4f530d3d)
(br 204
(br 78
(k 7 10 0x5055f0cd5241b6a0a96d685256b0a5949775110c79774cd590d55059d0ac8a4a82335bd15f2b2133565bf16b2661c2a0b12ceb0a1622eeac89982a4f530d89012a7a9126aa829e867472a823346dd571410c12ec30ccd56411136d4152d8d)
(k 7 11 0xb91332825684f559292c985c9790354b94f4c6a824b835465a7a172c69330b95e54b0ab94e0952b422c8d099a7a0a739d6d35455976073ab29997925c1ce99a96608634e12e218d62437a9eae2f886258d27aea831a4f54152cab07495a1ea9e98e5482c4ef03ca2212355ca4b0e2921deba98d5aca70ab2861c22ad4930ccd))
(br 197
(br 78
(k 6 9 0xbd624a0b7a2b20aa775fd141704266ac9cace855dbd16b27652c57d41675850f507aa66c48394af18533a5e86a9eaa0a7a0c19b658d4113b2d6ca85e8ca94139436665d6b0e1505855658d)
(br 102
(k 5 8 0x57cb2a862bec3834d3f0ef50d6b29c304ac855a866185aca194b56533)
(br 84
(k 6 11 0x14b14b2f450ca59951336241b6ed9a529631eb1a82b68b89416340c79827398617aa0a7a1111b6a095630627aaf836d4152cc7)
(k 7 12 0xc69811432ec1665eaf22be0e72f56b0a597abc94e0254b939c75a7a1aa25d4330c52c21452c45010a73a7a6a8c2aca660b693d214d31b62962bc5045393321cb3015a5b90a2ca4ba820db5045dd7952cc70d28ad1410a7266c990a25d5914152cab0a58a5b0a568ac9751b61125eb1a10a31c6d85cd9f3726a8a0839d594cc1ce63c810ab5645b94e568538892f56d039c5d5053d2e4e5))))
(br 99
(k 7 10 0x6757702a4f530d5f16b09332a5ad5f4fc4f45e859d7719d5ac16ec989758c25c5dabe4e83855f2a54109b0c527436ca926617f5b4bb82e4e557d7952c0b11227297a03eb5abb9852741deba93315f0e15aca705dd753bcc333549)
(k 7 11 0x2824b8bc98552cbd05c85c85aa08aca669e810a296dc8fa14164c4b94b2f4b95b4030a8652cf52ca5e814eab8da1865eada2ae4cc61a7a608ce8a5b5a6144cc618448e95053d27450cba816e729720ef1b4c929c50cc314b4cccd))))))
(br 114
(br 183
(br 160
(br 198
(k 5 8 0x75b8647c8885e4b6a2263d630b90692b42d643833cab295110db17203094ab69972ad8f56456565)
(k 7 11 0xf95945e458c30b926c42caa4922ba85acd31592dcc28d28cbb62b28b28d886d8630db23cb5922ba97ade8c7985074b62b2a7a088ab25249111f292e48524851492b48895206d8cb3e4c4abe1b668d630db0bd31c55a92d88558db1c932c0db524911721723c83c8a48cf1b64889982d4bd244b1b9252bde382734525b1063cab565e10759961f25eb92e185685997a0db31c6794a2e5975d56d))
(br 153
(k 4 5 0x69834cbaa92b58a4832d3d564b7)
(br 83
(k 6 8 0x14931c524a5996010e69a26a4ad65582ea7587cacaa1875a925b82ac57c6f44c43995089b1e21d6b16b19d57c525595e4cf)
(k 7 11 0x67559312a585088733c296ba8a18b719ece833ca90d316e56adaaf80cb44c2b4d3674b28658ef16e1892b4d35d5490b29a6a18594c0975113069b0a56b7a04395669b3aa48c58cf1492ca69a8645ad63122f4b289eaae07597aba96d16b5954315f1770cb19eafaf2a583e5750b5aca2d65eb7a18e0b59a64e8c72dc67832d89302226c29751b1594ab6742ad6d524b5))))
(br 197
(k 7 11 0x55c56433d5f52c50c9f869aae2ae45ad616b58caf867aae1352beb6817a9185ea6ab6af2a596a0598f9312b6abe31a5ac654b5aeaac834c6a9ce33d5715f073ab257d7952ca7016619a51b065dcb705d4d29562da599aa0b9694d339d594cc6342d6c695f4fc1112cac6ab2ba86a8c71521ce254c38638cf4bda519764d6308f9721b66a828cdb1566383845998e2accf52d41)
(br 204
(k 7 13 0x286266ac82d6698cd50c5d54158c26ab585282da9a92634ce716d384b50e729d57014c609ce4bccb19a12a6da9609e99d5658519d19aba8ab93d0530b92cd431332f2a5ada6a8c9866aea2d605b57732c196bb8e6c9a66ac85e499ada13d5056752cab05baee57c222b1a820cd5b49a8a09b6a48af93315f088b1aaca8216d5dc136ba99d57d7952cc7)
(br 106
(br 186
(k 7 12 0xe716617952c669431c457c2bc2bcc7564504668998a099636da558cb7014c972e4559de16d53413a42b4a64c2d653933334d30b5abe2d6ac84b9930ac8bd2e56d5045e477a961653bc2e40ac95efd90a2c6d18c22d6489a615e72460966a1b6a0db4fc3354d2960ab504334c38ab534b70b5ab21595b5410cd534d30b6a8210e3354d3bda7)
(k 7 11 0x16d0cd57c19ab59635340db4ed6d0a753416a749796d55705e59d564312b19335342be654b5163504182dc899b925c852d410e74cd59060972182acaf2b685e466aca133112ac82044496a244f90acb922ac6e58719a5cadada85b55f030655adaa0ab203a591312a685cadaa0ac60b95b54b05dd595353369da5))
(br 99
(br 218
(k 6 11 0x6596517527a1729fabe2ee57c57ce906055f26cb952c2ee9984e977282c68a0aeaac856575016b33a4daea309813a4bd0baa662be5399a09999a19a249220ea2d4136bb981294795b549)
(k 7 10 0x57cb58af96b29c34aafa820669935956b5243725d4d28695592ad77149065a9a55ad6998b586d96b56412659abe9f89e899a9a1816245d5770c9ad62d56552457c978978c196e14a67b4a1872d65dcb764d4158c57c5d4292b6a5e2c62cccf156a08ac89b4cd4b))
(k 7 10 0x69a82b38669815ac5cc2a4cb19a998b58738c783048539d8d4cc63cb9aeaac85b5a530209360465839cd329c9f869a82baabe08b5ac5a82ee65a9a0d3694e74cc1a539cd30bcb1a30e6c454b4a1ce30e5bb2665a82b185b4cb02a49309b1bce712ea08564e74cd4b))))))
(br 186
(br 96
(k 7 10 0xdb0db1a32d6b793a0c33bc4e8ad2e45ac336b5ab20b916ac396b57d3f1712c61236256d0cb1d6af8c49830bd57c3bc7585c9ce53873916bc93352c16b594d31ce05e98669ade0619de6683bcc334c9d0b7aca3bc748679ce558748e72e4346618f70b295630cef16d0892f4e735543)
(br 102
(k 7 11 0x5acb71862ee2ca30d435bc17a6193a1775bc68c33d775ac2cab5a86534ab030d4d2dc5ac14e44891534d30225a330d4314d28614e204d33dcd50a49866d86585d96e1366d85acb74cc063ad6a496e1464f96a04d93a28cb70b11462964da465385fcd50a131c1766356f15915928c9d1aaa185bd770e0ad663a92619de1872e45b827d5f05ba8652c478b94bcb50a4afa29a5249d30ceb)
(br 165
(k 6 10 0xad33a19ec68738d55b45c41d626d2f58c3927399b3061ce355895b41923a59d06797f6c4366cbb32be875adaafb461ce998b6848c97b9225ed8b1209aafe65d6d60c332b68bd57d79)
(br 171
(k 5 7 0x3123e56d0c3a6a5ac5ac9d62c1d6618cf5bc39c2bec397150cd5)
(k 7 10 0x664d29810f9043b92748c718916f3e56d05b9aa33a5b5a506a96e2da354e764c634b6adeb1a821a5354664c18ccb561ced2afa1423d430c7597ab786a8be9992e2d283552f64c2d6e58354c363d6f58c1932ad8b07c95a1f23247497ab78d8afab2a8637a3322dec0afa16f30c5bcab3bc0bb2ad7d39c5f4648ce97d2822fac498e748b58778919d263ac60e92f434cce83a56b2f56f0e71d67857d59549)))))
(br 192
(k 7 11 0x14b0af9d62ae186a49a6b7818b39d6d27aab86482f2b19ce658cf52cb917d067afa3bc74ade13539cb3a965585f54916506197aa49de2927498e073ada4cc3165bcc185cabeb6af2a5827a699861866d8152664e706999939cad5b44d53d2e5573042ac172478c336c2920ee28d4d5f404dad6a494d2dc534c331c304266bea9a5c9de0af93e2d4b93accd)
(br 198
(k 7 10 0x1a61863a4cf2e40e95bcab5940e76256d0bbada9985c88b1770db5c5670db19917273adabca960ef1d6618619b62741874d49d877ad6b68186b791ab8972ab8172659ce27619ea18738db52d79063899b161d242b2609999139cb90abb22c59761deb7ad6ac82a43e57d5342f2b7a86069ab29f8b7aae52ca71652ae088b32b897952cb50ac81967cab25585495931ce10a6986031ccb534b75acef4cccd)
(k 7 11 0x30c9f8675772be6e42d6b79860b79c23ad110e12b4a75240bc96a30cacac6a18978bf0af9d630e70a220c3384ac877ad6cea92057d715e4b552d7d032ca909fc2a569c232e77827d572d616b55ca5af25380c726c5f9c21562eb3a0a9384ad0dc9022443bcb91126a96a0c155c18ece8ef1d6a494330d6d)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x420008d00000000000000000000000000000000, 0x115d241200000000000000000000000000000000) :=
  (br 162
(br 188
(br 96
(br 182
(k 7 10 0x17f31e19163d8117f0cf63db711f5bc6ac34ec8b025bdf52ee0ba0b7bd2348992ac7cb262ee1ea7b87396a2ee65a9613236c16a5c8bb39c1727391f0d13d4ed18f0d2057b1a69cab6742fc478b96e48d0ab05d0ee2ac8708b0ba1163b8ab2ecad0394ab63c3d5ab18f2d6c09b91b567)
(br 190
(k 5 8 0x39d9d1ea4e8b58a5ae656aa60699ea4e861822d4b08b2ec790e51d63d4a91a1372764b92b567)
(br 206
(k 7 11 0xa109f16a2fc8f09b1a21b6508152c788b284050459ce2bc6186a5585d4638589561a21dc30cab18e348a954c69c638ab0af1a230c69152b38ba8babfe32c7b8b79817a430c3b8c70c32ac690ba9861a645892ac95a07390a2ecd31b60b59ce658bf9672a6699ea1860e729c618d21e91a4a92b49d)
(br 198
(br 179
(k 6 9 0x2842849d05c9ce3ac1720eb721d630c5c9da1721720e93ada8284cf0d3274f50612fe2fe2f8d285f3b4578619b916a758cd96b31e1a6459ea0696e42bd592e4ad)
(k 7 11 0x9936c9d05ac69235cd0c0ad62d6b9b6a19e274f51b9162144604085b92e4548e989b0b989d714b1372054be6388bf3b2f48d256aa639a10ada842845bb27a8c78c781ab72da91a36a31e7a93a14b27c63cf71962fe3720e7715811c445bd214b27cc88cb0bfa3ef49722fe1963887697e0e22fdc52ea348c78f5076871116c0bb25d4492b559))
(k 7 9 0xb09531752a610ab0b4e2d4172678a58bf36c7a8ac95a2e88f8bb0b7aa64b94b07414b604690b993ee6813a5c9ce1361736045d69c172b384c8495649f6d4067b66b393e7abba0ea2741d44286a39a27c735911d509b13242b6a3281a45caa60cf30c5cace36a695592b5fd)))))
(br 114
(br 103
(k 6 10 0x15233a508588b521c10e568509f21423c8a684095a549c20923e432ca92bc30252c7903e430ad6c094b2ba508b105dd8133aae96b2a49b)
(br 109
(k 7 12 0x14126c79132568898ae96b26c2d654c9b31c5f94211f2cc132898b59366582b4ed2fca91810c27645b54d16d5d4342ca8698ee568a68ad0932de2a68fb4e1735dcc396f18130e49ba623e5bc2a6c08b09ce4edd306937229a5758169c5d07d0a6764534a132e1105096157431afa873b4217721c50a9a7686218115a5d4ed2822a650499644b9)
(br 99
(k 5 7 0xa484db0209b2645c96e2de2eec0824d930525935dc832dd6b09b09b52414d2c51305fd8169c9b24d53)
(br 101
(k 7 10 0x534a9057b3a7643685c85c8fa778674265811cc54942bb85bca1064ca15dd6b2dc64cb98c99731935acf9055b26bba7616a0a6952238ca16a2ba5c89a0eb59cad0635672a42eeb3a9613b14d5d7cc26c5c9de302152b58ceace09b5355d284e7)
(k 7 12 0xa10ad3bc16a7b94627675815e559de16104b972569560a71cc578b92cce73445bc558604731492a42bcb75ac38455821ca92ba0b96cc2b261cc8afe6cc9b1d6c0926a98b68588b56742c427b020ad54c2b56702cc8b11cbf8b5b926054d2a46042d4534a96755d39cd3)))))
(br 104
(k 7 10 0x3b41da4c8b695d7d47d0d323434c5d87397235e5795a0e12643e85d8993b42263c8612340e71a4af1d92da5c95a42827c5595e0ab1f45b434cec8f23e4af08d0ab2b4b939c0d32e4ad384b508d0658d36bc08522d67342ca9c21132342a631ab3b5e0d359d952b4e711335e2ce4585750886a685873b4a9)
(br 112
(br 78
(k 7 11 0x7a9325bc2ee9d8f533aae82d6a68ca06759cb595a549861ea47c30d730ce942f78cea823261eaa991e15d2de618ce9b6cb8675492e6b598e0ad1a45c9b11932bacc8b795d1e40a7392a68ca2ce0dab595a549a60ecb623482bc991863c859d9515d2d6bf9520a959cb7a3e14d1942a4ad284cb)
(br 90
(k 6 7 0x1d93b4ae84c97d04cb02aebca6742e4644990790bf264710f9674d8ada1a652c30c2a4d30e70d35ad330ecb3ac0aa61a62e434ca959cad)
(k 7 11 0x31ced0c08d3356e495d0c09a62e87b8af2925082e48b1321162fc1e4c094e1e86d1da5882bc2bccb0db34c6906595e302699725690a0774c709332d4d1b41f26989b1ab32c34cc397e18134c5356d17432c5b4ae95e099534d31b4850f52da22ccc8d894d61ced076436986a98618cb61c0ea2a65346530c28c8f8a132c8b033ccb186b395e29a1262fc29cc304094e67aa629a08b0e5d90771b45f5a559cd32b4a9)))
(br 118
(k 7 10 0xc385347d5d4142328a68fa4e81366385d47334e5d8f209b31c2e4eb274ad0ad1c90b91742a6504ad275ab05f9322b59905ca9a3628984d956c39526d85c8b3889b4e0c359cb693e5485c96a0b92a48b0ad0b92d42a619cad2a5990618f22e42e4b55d4cf)
(k 7 13 0x34c34c8d1b60c09a6738db31a4285f4e717d36c9d16109310aa98be99d0a95b45f42e56d33c634be8baada659ce5a82dc6182ec7913a7399633c5744685d95a17f3b2ae8b6854cbfb02a68ba0f2468a68458731970e95a428a68a983aafa569520ad634ae93a6980a9176b39ce658cf2c4f5))))))
(br 172
(br 198
(br 200
(k 5 9 0xce9a72ce2ceb88cd830256b8a2baceaa6b7864c67439cad29a5283959d2fd33062d5723e5f9da50577)
(br 212
(k 4 7 0x19d54cb383c44c94d2e433a789a2b5975)
(br 206
(k 6 10 0x32c8d1774cc15adc8788ad302cdad6728a6844832d33394ad0b5b926649d38416739cad0cc8c21ca4c8dcc020920db224e6c22604ad0613324ead66083c44c855982468604e51d13044c832ce51862bc792b4d1)
(k 7 11 0x1772cc19eb5a862ae5bc23e6ddc51b7764ccaee11f30434e609dab8b163b65bcc591f5fc5dcf397f1532ee998c799b0769723c256b72b58c79b9336caace1750cf5ad4308f9575dc15a304f19ea4ec34d575ac1da304ad5d58b0ccaa61e26658b1d915d2de6187655d6fdaf5fdcd))))
(br 183
(k 7 13 0x2c2728f69a50679f3645cd17f0bfa01195916f4c10505c12b4e6aea76818b705750d299534c65575244284e50bf98660bda1c15d411f5fcc3305bd1751752442dc31cc3305cd3747155d1491ea10a1ee7a91a10a568469750e116e31661aee18f30d534cc17530d8f3360ad7f4c7aa6ca82dc6193a1326e8214d31ee688659caae820d930ab54c31ebb8f534c181284659ca8985fdbd1b95d4c35ad9d)
(br 203
(br 174
(k 6 9 0x344384ec90a3022746f472972a68618395732fe6d8ccad61c5604e6aee4c8bb8cf18e0cc9864e9c20c72641772ec664c312416e638c32649d3743dc394993459d)
(k 7 12 0xc0b22bb96b5342d6728678d113318f5acc123419630ce11824e8cc8f702cc8f3dcd10a5a665ace5032ce74cc1ce5dad66095ace80bb59ce70bb5dd330e493a18625c5d4bb24595056b3232a4e85cd750cc9422e8ad24460ad66e84e82b595394cc837e375916f43023325c89927cc88490679ea44b6a177664b8b9a60828cb5995374568cd8508b96a417752da7665cd5d4ed))
(br 208
(k 6 8 0x63d712eaab83b4ceb02b3852d712ea59d7f073533374504322e98c093699b3a2c276c5d53337a133305cd3b462c62d9d57577)
(br 153
(br 187
(k 7 12 0xc719618174d9b199302d7836a60b3233220330ca3039caf07cb32619ba15a18e4e9c2e08658b73959d5cc1815accf8604dd7759d59c3265d5990f107295a375c91731ee296734b99a5385990384ab186b58c98b9b32e983e4dd1c23949b7059d62c11f67d4d33a1b32ec7899930219d2ad9374c0d330d9f3662a6d386049b33ece9936fd91)
(k 6 12 0x172499a662da75cc034d9f6d4930f65c4c0b4e33e64c1a673b16186c0ad654d67034c851e20af10e4997633a5d478986b98344ed175374a68789993165d59d5ad8f))
(k 6 10 0xc09990b8982665cd28236e605951572ee1815741a670da733e1e2c7b2ab9b920b927655d7f067df334c181304ed03993a34469cb9575cf18f0c11e2c883c59d655bd5cc332605535ddbf))))))
(br 164
(br 176
(k 7 12 0x4dc4dd9328c698c35dd9d076aee4ecb3061b1e5ccc3a860eb186c78d29ed1da6b5af0619da59864d9b18718764d77061b0e1cd68d77326c7b3ab7831eb7864c479a230d776740ed64d770d11dab79662e25bcc3a86d082759d039cb561d6d0a193616d2d4c33b51f)
(br 181
(br 203
(k 6 10 0x1ed0395c123c2ed432b461c1766eb321e2f083c4c323c34a1c2459862ed4367463d6d0dd0ed1433446ec0213a374f90f126664c244788cf2ecb15d42fa64daf0c350d71)
(k 7 10 0xe98e9ae6508698d897530d430d8b025d5af0c09860ad5f5a51932ea4eb3a1b91931acbab3a1a61525c4ba986a18375752858f0c0b5e072b92be89d31eceaee0d2afa5b59d030270b3a61b7ebf81c16be012b4784785b90f095ae0b3a1420c30dd285ed6bc29438421ce52b4294619baceb025c450c704a1b9a0ed44c66cc36bc266e48dcb3e1b9395130f130d9d5d56f))
(br 171
(k 7 9 0xddaeaca9713420caae6d596f54c34c2ead58c0ade6182a4c32e21f32ea61b2e738344bf0d3152619b6cd8698e70871361a24dcaf33c15a6756d2e20f150d0585d8689e2d58d1adeba986c78528be9a21752759d1421864783b4cf047b3661ade05d986478a16840ce26cdb17d33c2a44e8604a93b4c347d77)
(k 7 13 0x31ced1a2598166bfb363260cb39d335dd9d056b5a6742cd731930a1b46804ad0b51a23ac61ca518664c6acc3b5ece9735f45dc2645681ca6886890e4cbca598d196f50c15abe8186bfb62cda3e2fe0c74cd930d18384b513699afabbb3ab6830d8f2ee18e1a64d82d58130d330db0e89a2bb8768db44c34ceb06eba61ba5091f30d6f0d309b33c28c8984cd7709f61c9b31c2d43085a8615bc4b8f130dab5d553))))
(br 176
(br 92
(k 7 11 0x2da0e508d305b93b45cc1da15ed4ae6a19576fc63c63d3b1935dc3b4cdaaee48ae97503b5932cd7f03b5934ed7704791f734ae96d55c1dada8c3bcab3b421760f62ee685cd0b98f607d224616e42e63d8c0afed48c79772e6176126e6aaecc9da09d3b40f159db91816a58753455c31eab98750d6d6ac1da31eb68c8abae4863d6d6e56f)
(k 7 9 0x4ec0bb4bd672fed08196b39734bc9db561da2aedf81869daee2baabb4212ed583858f173181176bbb56684996643045fc970c112ed286d88517f25d930b38ca23d810b51a213a6e9760bbb3a4e96d05d8f26eb420c7986ab830d9d2ce2cccb5bcf9))
(br 184
(br 92
(k 7 11 0x1ab2ae2821e24bc73b52b3ada352ae8aebb21a93c476aea2966642aecd8cf18613e738b53327685adb51da296b6999234c10b595d2145acf10d317433c7d1753b40fa0f222c61c7d2a4ed04cce732c3b4b599e78b722ba604548ed6a54d)
(k 7 12 0x6081ba38822ced2143b46e9910619da302f4ada60ace0679da42830ccf11e60aae18631e22dab30e35634a605873754d019e768759bab395d02d5673b4356b39bad88e21ea0d11ab6c5675b43b55d2142ce6e836d873b54d6a408f55cc1664a9))
(br 192
(br 124
(k 6 11 0x32e7a56767436afa1821c2714ba85a982c596707094a19d384b51746c4ce8fab68186b786747d142cbaae1a62fc61aa616b1331cc2a44967430d750db1864cace6e8ab834d7f072b3ac6ad65b54d)
(br 92
(k 7 12 0x1f42ae8f8abb165683b5736d455c55d4d14d5759114d1c52eac5834c992cc534be83b54d5cd1f5b43045347d0a9a3e18d54cabb162d63b5672b42d6c68385673b5b51572ce3b4a6b2210a7b4ba8ba94a16b59c2d4ed0a9a3e5698218f6cc5ad67296fa8998ed6842ae8fa9ab6b720645ad3b4beaa655c5d56d2bacc82d42e8ed0b3ada575c507889a3b5d92645b57508f90a0d32145d1ca16d1f4ed535a9)
(br 84
(k 7 9 0x2ce16b59ddd1673b45ac59ced63461c62d572de195362beacec88a98aba3e2ae2a6e29a162c5ac6ad5318f2d6fa9a159d6d17f30e2a62a6ceada1ba33630ea99326855d0bf95361cc6ad634e4bcb5832d2f16d7141ba4cb62c789998d0c311e0ed30cc76ad5359da90c8aba2b45ac6e95d7145f4b698216d54cab95d67599)
(k 6 10 0x17f19161c16a3445fdbf54ca5ada0e54ec31abf98754d5d069aa61a633a72b1ab589785fcc363c30c3dc72b1ab5837469a661dac68618c76ad5359c1ab5ccb6aa617d764ceaae19d3743b4b557599))))
(k 7 12 0x2b4e723ee097f3225caa61f2b382fee09661723d58b1a96742e4316548c597273863c5cb721935fda947d53035673966c59870cf17ec784c8d095a5d4b90bab726c41ca46b427c8d09ab30e3560d1264ce976c7b52b3ada06fc6758d54d7f01ea4c9a2cead6d486fcc6aa601964493a70b3ab58099274e1675776655d)))))))
(br 174
(br 172
(br 72
(br 206
(br 104
(k 5 8 0xd315e2de11e0e5174ab21c1ce72966f68b797513b175d1065cbd5d43953b0992bcf1)
(k 7 12 0xab2bccf18e02eb32638cc95e0af30c132254af31c9d3841132ec61a6e31c0ee2fe2383b8c62345197626ea693a1d62fc47cc7264dd0598ba167088dd0af2241126d85799e0892ac2649d34df3033ca99373951318613a19e789372bdcf1371e219e1d6698ba21417733d372763ac33c6391627416667833d974dcaf125bd0a99ca39c374374691125783788b3ac3c434c5d1a115e1e22ee9bb2e24c374c7124c35d4bd))
(k 7 13 0x11f0c5aaed082cdc90dd6a5953021ba605990e50bf37434c729a211a15e234d1181276729560d11ba578678691812ace577c1a779438872932e086eb9a0fa13a6e93d0af735970bd5b5c90bd02ccbd5b46e8f652c4e8b68dd664604e53b589050ae61ca5c816672b2e9b819ec897278a9a0e702d3947d13729a1c4dd072b9223e6eb5209a21432eab9a21c95cc685570b347cbd5b43446e839cb6b7a374bd73575))
(br 78
(br 204
(k 7 12 0x8b2ec618d48c1c222dee88f215e30ca13742bc658309867086a5770cb35270cc33240cb186449c22e8186186509ba3259d0bac488f8744dd67575015e3f9ba268708dd0dd624f502bcc31964483bc893242bce18618735ac6bd9707d44cdd67499)
(br 120
(k 4 8 0x618711a44c97a14d644264fa8fe5c9961753acc9)
(br 60
(k 7 9 0x8f9ba0fa3d57907a9723843d4509bad0870b1a32e63429a3eb822ded085bd7f1531a170d830af042ba9ba15e0428fae09c26482a70898632c3b4844e13245d4c185d4a31cac59bae4860ce105589b96e708638579921ebee0709cabc8e7b161c26f472b06e182bc2bc21375757e59d)
(br 228
(k 7 10 0x5bc2f6c4b161ea2e62d6f693253465c62cdd5d5a90b92765cd790cb0b737418618639597374890cb112708ba85116f2a70885dba264b3a3120648be65d894f4534bab521eabc80c365cdd2243b4538a684930cc9674311890bbb122eecba7a08fb12f28f55e4132186449c21de17e7b85fb9e5d4c967461)
(k 6 8 0x648e112a0f54dcb7bea061b22ab8bca76ef847d7f2f276831c4282259d264bd0db0d33acc914d0ea861b8244b3a708648c892a1ce558ed78461)))))
(br 114
(k 7 12 0x428f2065a262bcd1264196156638a68852fd1307d38477c3c463b3a08933c264cc99631cab2bca10a99b632c04291218e4c892e48538a118413719499605131371c9204eb067a6e3c4af2f42f2c097331254c316cb9ce1ce18126dc91a41e2664cb04d27a2ea6247d7d42d65ed3b3020e75d465dfd2dab9b923f80ca508b306516623ca336c639da2ee18965d3b05359779454c4c9894f5812acb9)
(k 6 10 0x2ea2ea7599633a0ce942ba9861361c4af33c1ce658458af04695ea683eaea679720ba97213e5799e6481764c9ee0e209db2e60c7d17a13e7b932578de84095e1a91f4b95d4d1))))
(br 188
(br 84
(br 166
(k 7 11 0xc3abec08729874ec6041a6bb9ea6381c244d7f03add30eb6fc9b61d8106fc9b61d3b0e71ca19d384d31ee1816fcc18f761d7754c07d3d48f9735dc3dc7283d5d561d3b5f403847d6a5775cc1726d830e618fa70a761d60fa708e560537)
(k 7 12 0x665c5362c09731d926ece834d232be1c20ab28c5c9eac58ceadaa185b59d00e1175bf744e2b3a1c2d8b021d66246d0c49ea5dc0f7314eb0993d581765531c30c4ba63385cb3e0e167537028cab62c36d5306d8e754d891b43145b5b10b91cac4870b3ad0854d9d18a18a5c8f57653b))
(br 78
(br 157
(k 7 10 0x61dc33acc90648d20d2ce8578c93141ce628759923eb5218a7a807d27cc91991ce6583b4bb36c510c56841caf28c398aa69720eb15e6183e9960a11b42a6d8a9a0c21e47d1c31c35359d3243243c99907a19d53461314e1)
(k 7 9 0x15f0a6b3aa98315732960c334ca59eacf8b985c9ce0c55cce10739a67a8b991303ea225cce10e1079102699eaa983d5112e6a5b161ce1ca758584ceae6708204d33d45cc1c2fb8cc9a16a59d52c3942e4eb0e48c55cc26e54c791371562bdf7674e153577))
(br 90
(k 7 10 0x39cb90e70b95cce12da0674d37d42ee0fac0a22369c204c9265cce10cf0cf2e4e744c38461c769721775cc30e498f71a6c099275aa60810c0aea5c9ce181222369c219275a9603dcc93ac738ce873b0e3de2d05c9a232c1d6c387595e0eb23cf7325f51443244c83255367462872a0d0e579462972ec830ce10b68b697e709320a9b0e758578c5384c91b53b)
(k 7 10 0x1969d88d03eb024ec18e3e9c25089d89d9423020c098ea9a264ec992f40fa8fafe8385c930ee6ae60e9beaa98a6bca5b58101f4ef3442844c81e5cd3325181e5cd0991848536c14d1e5cd0c1af63d83e8bd5f4156bbac2664cb4ecb9))))
(br 196
(br 157
(br 195
(k 5 7 0xccb3a5ed3d0ccad638234265da95f5430f12d6c88728fa9a72e460cc69973c56d)
(br 206
(k 6 10 0x16a19917a6d8579ba4e8584cb1a27281a25b4b572413a2bdbd0d1394910cb9a27899922432e1ca3749d62ca98658e50728f62bcd13c49b9521523ac2a465c759e25785eceb274c9)
(k 7 10 0x2da65c5b4bf5dcb580e53457b6840e56a56b65c4f4c183956b65c6977c4dc4e862da51975f5f71970c966465ce570c1ceab99722c26ebd8b68b697ebb8b5b2e3f86e8649ee26e5785792205d9ba3d86e95e17e6493a0db2e4e51a5c902d4ef2bc6d831a4ea3e09d5ad9739c60c34597394ab)))
(br 117
(k 7 10 0x3022ce52d110cbb46302c9aae14b2f488b4e06996aab865d6769ce719326e32e738a094b09d2f47395736c2de2ecc5ba632ed1986bb82bcc3ace196b7874c1928896ab796e302296889b6c1816a649ee0c90bd3dd7774c5b58d14b17713d6058760c74c444b55bd53)
(br 137
(k 6 9 0x13e639ba34cf5197172172cc95339c1992a5810a69a67a8578a9952739220a90b390e29654cb32e4e72d41992aca98332559964cb3a17752c60d53604e5)
(br 122
(k 7 13 0x3241d4b91ce17222417ace865cc18fa57830c490459862ab0e4c9a20a9b9a3b4d10a998e6e832c54c6761c2ace1843b525785595322ce70e72a6136224368ae2a6e185e99922c6649e9570cc8cea986a156156a99321775f4a9a9a699520bd2e4548678678dd22d990c719939d87017a448f627cef1ba172678448b939caf0990c72a62aca90bd2e4d324418a7385485fc993142ee265992e4d309f0c3264264a93749d)
(k 6 7 0x1ce1565e8990b32e461c458a98a99667395205e9a67785c8bb9667396a2a60af50ca9b3a6042ea438c955cf1)))))
(br 204
(br 76
(br 192
(k 7 9 0x13b0db1576fcd395f66c27ab099d09eb522765f8f6055a7a7a93715d770369c21ba9e857ce152c48ccd97755c9f0649c24f43841ba9b9221d65a8f155cc30ed072a763d5c90d31ca3753d033adf9c2bf9774cc33ac395f07ab0e0bf5cd7774c324b560d53)
(k 7 11 0x9d374274c93ac27464830c9d374f50c317752c5dcc896d55c0ab30c658da13ad0a7619d5b460d8b54ce1027577196708698e13d5410b91c21fc5586e8e124478818a27478b42ab8708b68619533843d0628dd654b68e12fc157c4306758bb96f30670a222de0c93858367561))
(br 84
(k 7 10 0x1c27d44cdd10448679167687584488b3847d11ab88274e15041377d4e10e150444c32ceb1bd11270ae22eb3a0478da07d274eb32436c9d9ca1dd5b454c6758304eb7e5dd976f4d08284306558fa2558b030ca13d44cc950c1b16eeb225b46d38511)
(br 100
(k 6 11 0x58423e2da3859d065a7ac0ac20e15841c2b8b3a1c21c23ac7d12a0eb4f5612eac089204d89a25434c7d3842e42bc8f12a75a225a8374c88fb9c3674e117704a8b90fae49af62cca9d616f11132ac19d61c360ce15849d)
(k 7 13 0xaf19618632c5d67430c65ac2708a10492d41a64e830cb78fa3224e9c22e6604302629d65b57507884223e1a8b98b78bbb42ab85dda13069dbe217755c8fc520ab9c24e83849d83406591a255a13c46944496a1833427093af886213a8885993722238581584b9))))
(br 212
(br 192
(k 7 13 0x16d3b25d4059b3628a7ab0861cd0922a68709e11a618e27abf8a695ec383429d9a27886996a0fa0db65c276cb93d1ed9b17d2c2bb86758d54ce526465c2bd3d09e9d632e4f53b2d4c909baee072bb2684648688e5264f103753d2e6cd872aee9b8b94ec57c73857d9d66c3d4788e526e5f57752c12a315d91ba3843dc388e290a64869869bb23749954c1365dcce9c20fa5c8998bfb1aa98de84ab22be8c68cd97765d37534a9)
(k 7 12 0x8f8c5844d975dc0c315ec59c23ac891772dad0b3a152764b90e10d32447891f0688e11243ac7093a0684bd3d4d13c59d2641ce3945eccf8ceaeedfa761ce0b90f7325774ed3d0d113b2eeea8bd8dbaee2eee78bbb0ece87884e85798aea8e4891214b9685610eb075b925c83ac491727884f48f9c51c42e647c764f562c9b90a32e1ee69cc70d09cf2bc7b85d3c46845dd3d4dd9d16b2265dd4d2a571))
(br 100
(k 7 11 0x264678af6041ee2a669b021a6b89520dd2bd3b0bbae21a6c087b97560c09baee578f7605973ac0675835b5610baaeeb885847d17226e2e59715360d813ac58455d710af2661ee2bd97604e10f515e2da19d38454ceb3dc17754d3d34c0f51957d26e57b021a631650ce11373ac34cc35c4a9031661b2a06989a12a2491e5c9d618b70ce107597238561275c9)
(k 7 11 0x3843d43116a1c23ac1664e9ea548315730ec932444bab161a765cc5a7a13d1ea3164a91e1ea8f85348b2ea59b220d0b16265c52eab6b0227a7643ac7aa22534222708ba9d65aae21ce314768ba9370ed2cc4f5a52d40c5684e12745ac9d99b08f97e15d7711f54c47ce739561)))))))
(br 186
(br 117
(br 90
(k 7 12 0x302a9854c931025c8e50bc8b957c172afa961ce17261aae2c2a499631a2be0b9605535e430d6f34c16d60caf2be2ee2dab7a921793d6afa9613e17d65cb79d909f6655f55c2f24383593e32a2960b3ada478b96057930649823c60ade08f21417ac0af2499a613a03bc4b9723c5ab0ef60d8124cc354cc9)
(k 7 11 0xe652cb906ace72e54136c54c2dc30e5c9ce538584322d5aa64285eadea09a60e729c16d1e4cc972a09960274931745e97209f18a2c4564bd50413a5883e97a0a092e5c98a6199617a57c5f82a96615e1964e8b30578fa1964e93e61992788a9852ca9af253815927439cb952c2f4c0aa617316f54dbd322ab9b61262ae4f87889d2f4c93b417aa18b78f10c908f36cbb55c5e4788888bd5bd5330cc1))
(br 172
(br 96
(k 7 11 0x7395623c3c45bc788788bade8788bb27cbd98615a5c862c62d7739c1cec5a8630a5b45bcc354d331530a198d2b41765685d9dab697226e5786756f1d719e13a3b4b92ec19e294bd13a78986b58728a99ce1ce76867cad0ad5b469cbd8a593e7697215a2f4af06589d17a778e705d93e5eced30d79)
(br 120
(k 7 10 0x3125dca999e39c33c2f4d11cd2da76b2a1ce16665a820cf2ac344bb11f32d6b0e71a2059aeea59435042e619ea1b2e0cb5058306897ac6ad65787387689b0cb8fa2a6ca85ca8204db7a2947d0bb11650ad65e99e0cb94a3e8ed19d05db2e12e2ab7a1462de4594a1cd0bb6f428c2edbd11c5ad7b14127d97244bd344c3)
(k 7 11 0x638a599639c65c62c39b4a26ec99810dc9df0ad17a32dc96756f5ac0dd6646758128468b2a19d2845eaf20853523b47d14d18d5e4ad0b328633219739dc962cbcada5c8a084cd9d13324433acb97731ee498162c5e5610a5a660e6b5941664af)))
(br 137
(br 114
(k 6 10 0x16d5e43567392edb85e9795bc674c185cb5633a0bd79d6d5e5810bcb02a6868d890cb19ebca96031ce4956c9ad60c398ea9b5665c32a605532dabc80bd735af33a312b5b7a33ac0837243b3a5e56d5bd49)
(k 7 10 0xb785cb02a98c0a9610230d4916116152462c62c6057d59c2f25cabea58172c098a3442daa59811a20ab52ccf5e40ab3454b6355339c2de172c09da1ab3924b82b4479f22e45b45eaf2c09ce1723745b45c97102e53359d890b95e4e752cc1))
(k 7 10 0x3021531762bc5e9a6778e485c9760790b32e553604e703b4bb2deb08324ed1de2f260c59dab13c17a7684cd8b39c970bd5bd5316f16f2c2478568872e5573040bbaaec4854d6f286a49a20535b9624890c717622c1f4cb0912f4b919d32e5bd4933c0d1624890a0887316598d117a5c94939cf1))))
(br 120
(br 183
(k 7 11 0x658cc8c133c32c978871872ac292116d58564a33dc609a216d625411491961825dad6679ea1491531896356d065b12292ce832c65cbd634de982ac9a2172312a485c8c10c12f4664458c132d6d07b3320e685eb3a50ad660ab26798604ea921bd1e4609ea61813a22c970b329cc332ceb)
(br 171
(br 117
(k 6 9 0x5c4a90ed04995e5a82ee47b5615f23d9715212611ed5847b2e4f98664839cb51ab17365cc335e0932d424c5e8499526198a59ccb)
(k 7 10 0x1960b92bcb599e12327c678524cf28c659a207395e678679da17615e65ad609f15e7b8579961822e45794668ab21460c69ee6897616a344cb4ec1723125c4a90930970ae29cbd09314e549967385785c42bd89634a905cae262415e665710f51822bd895b418d284c132aac93e6785b5ab302302ea8acb4a0a1967305892e201c57b7ccc15658d344c3))
(k 7 12 0x3442eea99ce29a29a658a182ac59c5eb026356d54cd13d418d27c2f4c134454c2cc6cc2757732ce72e409d2f4609ce08d302ce854c69172c482f58d18f302a998268986ac86585c4b699ea08b88c48264856040599222ab7a634bd1893626348d5b4d1017a7bb1a6885b43958d3441a2739da2daa09720cf1ce5e82cd77504af5645043b4c9060d77504cb3ad4b)))
(br 114
(br 171
(k 7 12 0x33233a5b5492c21f22c4524bf26e0b534c0a6bcaa4aee5f91e15a534b0972c0818134c9354c0a934c6596a0c150cce8ceb02172ca8654c39a6c594e7384785e8b917e769b67582da5cb1226e1425cb020ed694c0ac29d82bcd30af27651824cdb09d0db2e4a3017251b5e6d85bcce9b675b7e76862db308f67433ac09a20cf28c2fc5c9b676b2a33231633a13d8118b2158d0bf18b2e56f5ad59)
(br 183
(br 117
(k 6 8 0x111384bf0c09622f4d30a497e16665a5e16d32ca1834d77524664bc94957c5dcc1ab25b8389871490a597217ea997a7682fd49504db)
(br 112
(k 7 10 0x34c65ac216162d4306758122619d28488aeebcaa6282142156888cb5e54b17d1bd17903bcad6757d5dc54c47c8731e342bcadacc86f4ed2fa2f2b68156678569b6898d31bb2f2a9b3ac0a9218106795a3ba9215a0ed6659d2840a5aee4285e5771ccab32d59)
(k 7 11 0x1da5ccdb28408536c69b025e8af97732c0cf3b42e66d8bb99e9bab2156156658ac8ce8875e4cf52c33a1da5ad590c75e4a104319e2f26397aa98624a53a26f4675590b0ba20bd54dbd1bb38210ece9795b5b10589561b66385999e0ad33c639420c79563e85ad2f294cb66419697852ccb1a655854863c8528c674a116b2444399e15a1964c81531cca12fced36d8152513)))
(br 165
(k 7 12 0x2da559a22ee59c2e55f32c0935e55331c2ac524d118930276857d810c7153604305995b57933c0a35dd790c588899d6657908899d5e58d0a699d5e58157c19d604beaf2b3868c524ed167316bcb020cb6ec445796656d384302504bc8dd2f46085e4b932ceb1810e763433c6758d1770b939d970e10e72e5bf3b45ec2ac32ce75dd330a4aee5b54119d065b722a64dd9d6341c31c564cad634a6854db5675815e559)
(k 7 11 0x2dacc815654afa5b54d05b57963416d6645b58d34ca9063956c9aa6032ca9664ab29a8985dccb31e0a1b92304b939c1cebb8698c70c5aeee482e5a7316bd90ad282ee5598e1cec580cb2ac32ce76cc62caf2142ac6163419d2accb0c71859964d59))))
(br 192
(br 90
(br 171
(k 7 11 0x4397273873a760c934c3226ec7330c15e1c464986e4833cd30a108b1465ed991a661ade0a30c26193716d2e59703da7caa62e56d634e10699925840ad30cc94dc1862fce108734c4ec54d7732e5bcc923c316b696f31a1533253d2e4eb)
(k 7 12 0xc3385992ac1867098e16739c6740ab644ad5e41a661cad59c5fcceada70aa6061ced0c31a656869abe0d591e76ac27086195f3ad490264d895a63411f30cad1993b59d047dad2b4116768fa9852b59d52421436261a3eb69c218617e30ce11a675aa6b782e4356688cf54ce706ad795bcaf96705e4c724c738af5b4e11a305c9823dc0c554d9d1da1536756d665793ad4b))
(br 171
(k 7 10 0x2faea839261ada0c35b56f1871da6c53d6f4336acb1a18a28434462c5098624a6e1a60d31b4990d35ac08e4a89f0a30ad2ecdb0a70ad1843d4bb34cc30ac97a6881d66d8d1192a99da478c688508f1420c30b5874f42d6c695a0508ca0a12a4750aade84f8ad6945c447cdc9895b58d3b4b9)
(br 165
(k 7 10 0x2da44cac9ce0ab17a37489ada1ba4cd5934444c29ceb09331c2b27382a4cf44cab0599ce2b25085081222cb93b4336b6838622db56741eea9ada0b95b6052142b2ce8bd0b93b5a50898eb1c4458ac8ed76454c45b3a6ac3acf763579)
(k 7 12 0xc75dc1a62f5790699721a6558c5ace0873dcdcafe37a1ce245672fe61ada17963c186c8ace5dd5954c05e986b59790cd9bf26661a7aac81722acd313371c1da9e9795dcf51c918d5e431a9187691117a47dbd5b4322de8deb320ed6f59d564c30dd0509b61462e45599e76a262f21791eac291e2e4eb54d6f))))
(br 172
(k 7 10 0x2149b864d5305d9726882865d972679da1a62a642834d8b26e5dad619636c738bb8ceada3165b427463b3adf87a8b9734ed17f0bfaa63dd9d5e54b0ef1ea0d33bc44c3e4c336d6b17718636c2a6618c7972778698cb3ad791bd23e55c54c5c91311f2ae61861b7a688a98568bd1426199e76ade0a99de688558bb0d3977186a9ade3bcd30cc9560d150ca597218634d5339d33)
(k 7 12 0xc596d50c2eebc8428644d32a439c4b986b685e577033ced62430c759135e56d5bd5301ce0ab224cf3b56d624b8873af20b95e4172b88b6af273a260cb1b6bc9d6a58c382b4b908f16b2e5990d12d60c37447a96f23c64c1eadeb325bcb96256d1775c557))))))))

set_option maxHeartbeats 1600000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have h129 : c 129 = true := hq (129, true) (by decide)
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
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, false), (148, true), (147, false)] ++
      [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, true)]
    have hm : (mask true l, mask false l) = (0x40002010400b00000000000000000000000000000000, 0x100005806d001400000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed0)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, true)]
    have hm : (mask true l, mask false l) = (0x1020000d00000000000000000000000000000000, 0x5d201200000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed1)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, true)]
    have hm : (mask true l, mask false l) = (0x20040d00000000000000000000000000000000, 0x105d201200000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed2)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, false)]
    have hm : (mask true l, mask false l) = (0x120008d00000000000000000000000000000000, 0x4105d241200000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed3)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, true)]
    have hm : (mask true l, mask false l) = (0x420008d00000000000000000000000000000000, 0x115d241200000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed4)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4.result
