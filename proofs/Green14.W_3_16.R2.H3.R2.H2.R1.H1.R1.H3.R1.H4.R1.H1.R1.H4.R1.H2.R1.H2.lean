import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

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
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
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
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n := Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.land r right) d) (Nat.land left right))
    (Nat.shiftLeft (Nat.land r left) d)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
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
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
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
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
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
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (s.1) M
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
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

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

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
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (360 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (360 * off))) (360 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 360 * (k + off) - 360 * off = 360 * k by rw [Nat.mul_add]; omega]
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
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 360 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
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
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 0 238 (0x401001404000000000000000000000000000, 0x121c4109400400000000000000000000000) :=
(br 141 (k 7 18 0x1172bd0f09fa84b919467a94b5ce93fc4840e4f434eeea21f3b24e87d0d3f4ceaa35c679aea1d56c297860b6d2f16a3aed4950d732d6b759ca830d1d6618c2acd9e699c66588558435cbb4a902ccad4388a7a7ecf34d0aa92e487a5e65b05b6197270b354b3e073d09532eea55d3b5e6aa45ec297a829ecdc6d8a8d2d3d13328cb9ab926b9996db34ce367a6e979d614242893ad4c34bd96db6b8abd562f2b) (br 101 (k 8 22 0x9ec9d4f50d2b15a4f95661afc97a8686b1c2beaccf53f5058f5dd39939c2a1943a994397a471f2a25451949e5eaf88ccad034395149e7623ea5c0d332575126c5554f4ad0db5c9d195590d4ed6ef71f28c899869663e50d2d60691a3ecf1234be3e5f850aac874ed2f2dc81ab5eed313f49d56af90e978892859ed71435a93349d2f53c2d4c7a8a4f2b465ee2bcb32dc5f92f2dd577bad63e91870c7c4353993bdd82db0c116e9bd0e3e0a16da76a9d0c285b6af99f03939039591f31c9f33e461c25b8b75a94260c7d23b5ac2e323e9f8939daa69185fcad1f9791f4be066196eeb) (br 151 (k 8 16 0x5495a4da566384794586b04ad33c1ad4b8f94eb77bb4c4adee91aeca794e6b8e18c95b50cc18b93b55c9db065614ab72bcb535c9cab2c12e44ed435b983178fa46db30c6b9ee9196756cd7465b70f26e0a92b4c16397e51d9cd78f89dcdd5718e60c7e2e45cd72868bceca10c7306b294a7b1f95bac515592a55134d7e508305d667a975f384a5b4e3e2fec217f69544a956467e2c56de4350f6592847094b69abf1fa78acaa33da18ac90b4f5ccbf47d435845a9733913b26d8e67a64c1868c70a5639a6992142c8c7a19ee50a3ead3065703) (br 156 (br 178 (k 5 9 0xf90a544b52bcc7cb8946528a54cc6481a4f3d23e8ca7ab913d6a50ab688ab0822a2545586e2c1) (br 162 (k 6 13 0x1b6b3af31f14b36e3f4f584719b6699ae47d4731cd775a664ed578b98957c912e4997b94334e070d22f373e53d) (k 8 24 0x59434f916ea79b69ea320692257e439460e85a992444c9d61a1123a966e2564b8ab2995f4b0cf4da264917cad41f3754f4b22eaf93aab44f5123a8d24505396e893847123d6a3e8f24687556922550693e6ea48f147ca7a349944dc9da3e939a6819ef0d10de090dc8ac371609033dd1a5192233cd70729eada40cf786b053216eeb3dd0f1891727b03569f2850993ad0328d7e264916397608cbace38baa67c8d32ee07752155a95061853595e61a7c91f4dc45d0f639ee69aa62fdb681a55990f736cb78fac2f9baa944291a4893247d37466e223edb2fcf7869f210386b5a8523442dc4ad3e4912a97222e819b69e9641d089348ca5c8e25193248c34f95a84523ef9665374642e3792d5464cc354ba5))) (br 161 (k 8 19 0x35c38d0f48e3e55b1cc322e91b4c34e3e87bac2ad8e8bacea597f0315e63857b6e2e9185a8eab2b1ca72fe0618f1f51ca74dc55afdd654d1731e1ec108724cab48d17639035f8bf305a631cc1156bf758eb2e52331e1e285ae990a3c0d8e5797e206c729c71afe4e2edb669a466b9d6618eb38e1ea321a36e2e9b8db4cc9322c8326cab2cca36397e5d85f9b7176991734e4e23ed336cb52ed196b9867589ebad1731e1eb7) (k 8 18 0x1334643dd3358da71f49cc335c53d6b4fd634ed0d6dc3d3722eb3bac51c9dd55457ba4e919d64fe0610eb6a4edb48cd3166b19423887728d5246bac91c3c24e555d6aa5a90ab2ab3038f8a2cad2d5053f4cd274ed2340d0fa7955654850eab296a3ad0a36e64429d687a8b850eb43d0aca8ebba90f40ecaa2aa67a282505122245940887c9d6b552156528345869233ad0f9b895c5d2328aa0933505454ee56f743c8ba46878bb7bcdc43db695a073db0b0491))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x401001004080000000000000000000000000, 0x121c4509400400000000000000000000000) :=
(br 101
(br 104 (k 7 13 0xac8e61da5c28a9c8723c931f68790343cdb1b67548e4e1593ac0d0f21e5d8c936910872464ea89367d04997eb714491c9c499f2718ff515aa24878756da4619cbb2bc875b8439d4fe36c874da849293d4645ba47251145187848c94978f86f12e508de691ee0626e97975f6a9) (br 90 (k 8 20 0x2323fd64bf032388da1887aa924e548937d48c8697eb70ca931527281e897209038c942a920687a76e59e892aa4a194849b95128a9a444a521b4859ea2a1516612637bdd2395842aa5b61333d166064f5894a49972ae2868846da06284917289922552868b44b94e48952395032cca94c8e4508459427124c49a15524350348d32450a9b0912388b0d652324c894c944aba5e9da4e8fa3691846e7a7da3e8caa447d528ce6447d1954dc5b61517b9aea957d1949c8b38d2347e5611f4c8fa48c3c48b8dca594369420f66b8de7336d533d819742861a1c43e926a16d92246d5147cd712f4dc6e4667e29cc651c3dca4f43eab286a47272b319819d437ab224489594694a499548a91d499a8857c3ce33dd6ef9) (br 76 (k 6 14 0x2ccb710e6ba0647b947064aaaa5272b1a26aca8a84527aa8a14479947d25691a3681a1e4d456c25945bd453d45752246499947d55515394e2166651150f39632a9) (br 72 (k 7 21 0x1ee38aaca72cc70ada4dbe4590eae5049a828c9946d0f67ac6a2a2692b1195e5a19ea56269130348d1f36d1b43cfb2e82867a3ea2a269125d1685d9747205e2da6e5d288855d51b27b4d495f221525455c2a9) (k 8 18 0x4f926228aa20a2b611649ec6434aa2cf57954447aa2255d4aa47d0372a2a710af2fcba2289328a92cf44b9264d0e529454d26522a21ee12ca208b2699293d10425454452e915194e26d047aa52d08f549b48a2a46d2aa2a72a84454610f52d57976750f9579665d8095292a974135292ad1b2eb944a4ba650e5554ba2d14d9489a4524aba8cae10e5949a47da3e70c55527d0671f5c2ac8ac822af29cab19cb73a8af2acb72e9591f5ca15e94cf45644d0a1aca373d45452455291888246cb25d13e4996e208af2c8e4b98aa8d8ba5112b6da5e5197ee11ee43c131acb0c6c40cd68d9067ad093d2fd1b0d761166ca3ee2a6954a142ddf2369ca1565b9365797492895d8581535257c85d2154db892594914194ba228b54106f42a4a2bc9b2e94492a564991f8792f215f681b855289)))))
(br 141
(br 158 (k 8 17 0x172991e4912aa8aa841d4515046d5c85cbbd032cd321b52210a5952681bbd6b99153a794f5389f942852bdae5f8a12be560de235b62cca35ba14bc966aab02556ca93048a15665c8ca5aaa6c7cedde25f2b2aeef7d8b0a141fc6328d0b75154214d24cd545548f2eec2684e1bcad451ac2bcaa325819472dd51147599773f1ae5fb6e1ea90b30da42b6cb7509222657229abdacb81504429c4a13849954e143a8d25b8391446bca410ab3c0a82479ae69548b31aeb530d326685aa64a950b94488b51c85497489244b53489295ea9286520baa92e4a2122391a4513a877c951ad1) (br 155 (k 6 12 0xc1b8cd73bc555395051250539c689ce0ef22829ce34aaa7379d6b34137835d69aa0a2a9d8bade489456ae6bafc226dead93ba3a2b4b2468aa8f2f) (br 125 (k 5 11 0x29f2b4e54128e2a28524ca199a464ce8253d479ca1ecd165a7a52a895715365ada572f) (k 8 17 0x36ccd4bc32355545b65197e97a52938db5de7f651856da5ea0a7f571175f8a93e4d16da5f3b27297c0c53dde8794f38c40efa529265bafc29cb3234b9294a14291edb2aec29ca87b367e53c34d5fa7c0d2727ee31275f9713959aef9d8a78bb778b73867e87b6c6db0a72b341f4d1394b323eae6bafe662cae343cd721f53a3c947794f2ca9da9f55545272aaa8d1cc4af2a8cfc72aaaa8d0450a7739668e321c81ce438d7351a1f3bba8abcfd5153d2721f475053916e71a1f3b1c6a3a4c4e54a49c0d7e53551284932a234eab3b1ae87c8c2a3335d69e6ba1f25277471c659aae6b97e9dc9c54ee69da07391727091b416d80a3529766da47655e503a79af4d5bd472be91a8e9cd6e5f0d0428d3c7abc9fa5f7313f5cea294963aad5c50926a36d8a7ccd3f505de28eaf71866d45412fca8d2d3f4be072b))))
(br 91
(br 113 (k 7 19 0x5cc7c932bd3b4b49ed9452e4693a2e77d34acaf29da5ab2a7a3ed3d3be9bc522e77eec6894a5c94257a7696aca3be9bb124677a2e2e4d38fe9c294b98f99159d598b9de7de747d9de8be4c9ba3e435f677a2f8906d99d594b63e77a468bdfc52e3e9390d919de8bdd452e4693a2e77d848f94e919df25) (br 125 (k 8 19 0x434f91f2b39655461a77a145454b99a82a2a4687a769be744de1a3ddde7ca6491a76d28d19e85adc68a1d70a36d0d3454a1f2b8b0b1f43d234eecb392969da1e9b8d13e50d9ce245466691a1e9d8d39b91f59c9b53d379cdfc698d39c8a7d5e76878d14366e55cbb3de477515e96a9e9da6e91886a7af753d4b51cd748c259af372769bc3eaf611ad334f752d374345a9a33d9993d5c5374361e55537434d19d97536ccd3de474d1373bcb331d9a19c44aa48fe149b6d893266b99a73b51d0f48dee2a6c2b6ca3a6e9dbbe7aa59337cc945a857a84b908922a94b56d90f2bcbb3b8a51c453d59bc8a5b29130d54892b4c9296b5767442a4a5aabd1f4b5f22eca912e57ad4aba95a254c41dec26eae2e4cd3dcccbb29ddf2f) (k 7 13 0xa14ed1f23ebb2325fa3e2cd4b58e2edb166a98b326ca314db694f3387976d7232d32da55e3f231336da5a9da2e86a325d93627a8cacf3358c8cd2c96b4d23598d34b53b5fbdc96a3e2ed411ed579d9665ed1f4ec4b53b7ba2e8fb6c97aee66ef)))
(br 146
(br 81 (k 7 15 0x7124c19c937c885c2a1aa12449921aa510a49a56a92762a23f25e9e17f511575f92691a575f97854d537d1995f96695a94db93c0c5cc97a8897afa4f1f15157ce126e4661976a58b326cd751c976dc3c498d38fa562fa529b72747e06e31365d9563dd2747db6719572aec7b02a19589eaac99aec9ecae06ef) (br 71 (k 7 13 0x1b75b35c69a33334dc36da73b1195467eaf869d3cf79d8db24ca797c0c9f8a899a43d3cf74be072313b56e072708daf95729ea225cc769a4f1f23e29503938db91b8c4ccdb1b72f86897d455f8192f36df2fb2faa38b52ccbb7bace4ecd19e8a72d4b32ed9a157032ecd33ece33590e2edb6ef) (br 104 (k 0 0 0x0) (br 61 (k 6 17 0x12677a064d9a6558695990f5faa48d184aa89a913342acc32e8de6da843e6aab921a1decd16af72fd2f4984d1c8cd3dcbf37a64bb) (br 56 (k 7 14 0x3ea8491224bf21a36ad47cae429b29515611373d34aa43dd2f3348959459986511a61a224694a552a5142578f721d23334a52fc9e9ee6697e6728e2fd4bbe94a918ac7b94a3399a5f8ff2617f7d1ef47152a548efe34c5996a55ae66192f0347c5f99aef2aa52bed0fab87da1f7d51d232965e99) (br 51 (k 7 13 0x4a4751de318fe890e37ca44559032ad7e598d2a9234bcaca948b540cc32bd1230922a511acd1865a966a11512a71234c1caca44aa6e224e63234a5d08d37cae41555c9ca5a9525dbe8ef13b95a1afb1a6f743e8e3bd0f13c7da1c2ad6a5cbdc5cb345491fa3cbd2621e7d9decc9150d2a54a19b0343ce31ae59952f791a64bb) (br 151 (k 6 13 0x21ea929449e06384a1535b6b5334c31228fa1ebf1a64ad792fe068f95f70cd36b551295f687ae429ea590e26b4b7dcb8c394a7e1150d2a54a3ed0f47e8e43e4699) (k 8 17 0x7d9a6a3a46f728f3d28e52b345a9665cb6cbf1ee2d5b1288b92d44a2e4c7548b531cfa5f974549425c8a12cc87ae5b62d48d2ccbfae4a17b8b92859a206a92e57e51c4f3dc7ba4c7b9268748ca524652b3481afd320afa3bdc8748ca514a50972db14a6db3481aff4e531517da468fa4e30dde294db81a1e2ccd32be939a654c0d1f19aef09aaa94afb43d322a2afa4ea69ac7dd1cc325c5299a50bbc21cb3296fa47d0fd98f749d1f3ed0fa39473ed0f30e46991582fd32b52e4a12946a3ec5a99a50bbc528eb511865fb8527050accb52e4af7b849bddc55f5479e89348d472959a40d1f43d7e991f85aa648d244a12e4a524877b6c871425cbdccd172bf2fa3dd2747d0fa390e9194a6697e992990f142b51226696abf30c43ee2d09f2b90bf53cd781a3e2d4c326cab7793d545f687a64bb57))))))))
(br 170
(k 0 0 0x0)
(br 81 (br 166 (k 5 9 0x91c3cdb27a53c6b2fe5e8cc0c8ca1e9bb8c7b85da5adb29f034f51997a6eef) (k 8 24 0x8ad654523f2911f4b5de3bd2b2b29dc360687e744f52b8189ead5ee87a144adde8fa4681a1e992b6464e3a79ae9e881a969da665dc64d736c8d34e3e4365e206b52158533286a964e9b85aa4e539af199188fb8cbb30c8fb6d234ee1e1caa13445d9c66dad5de21a9ba95ef392569da46a591f2a32b43606879190a2c656334e3e93ab6e343c93d3cf723e93a5e7ba1f0d3bd379ce249693d28e715e60691a6e2bdee878d74f48c91a69c7d2f4dd2323e91a770f3bcf79cdfc958a5aa48d3bc6dcf4a8ab2a3a7b2b28a9da4f0d818b5244a9264a57ba1e21a7c86aa29caa12443ca6447976b516ad111f43da247d2f48dca9ba9673751654ee1e4f519819ee918f748d654b424ca14b6666da56ef29e95c0e5f612561b69dde416b1952ce6064bdee23edb48e1f57)) (br 151 (br 66 (k 6 12 0x5abbc6d394a918624e06699f77d1ca54a9440f32b09f27295286d1c50d647ba2a87c8c085715590e0e5514f515468d3244ea20775655857c8631dca9529031f286bed6a40cfb61886c0cd74dd7e8f) (br 61 (k 5 12 0x1291e47b89351d4b6982ad4b8fac2869749dbbc8fa969381870ad5f62849726ca929cc72fdb68f) (br 56 (k 6 16 0x2a4b51f655d1c8ad648695272a947ba1f2302d995151fc911f5524694212275455726694a3ed0361855a97031c2bb30c86bed6a27b034653735d7e8f) (br 51 (k 6 11 0xa78db8fc0cd73dc9da066dbbc294755c9765abec1ca52cad4b14a86cee0635dee4ed0377a1e1d4b5295f699) (k 8 17 0x16b59515514f47da1a3bd2345e329e90d4f5191787d98757665152293d464ef4394556c9d9ef3d53ec645e6f6126636e76a5a4e9189f344f936df653d378b8bf3bd3d81d342ecb9334ea2a891529ca35cfb5ace46b9ee81a1e2bca9295f624cc334c52c0cfbbe8c3256a5c0d0f16a54beeb2256a5c0c5a94a54bed0fa3895c0c4f952fb43e469903b89a7545572508e15a863b44e5528ac8fb464d326efa4b0e47da1f231ca869f6a54c92414e754557252889384a15a9155355230d2343c7793e549f2fb0f2528c395a77034c94c8f9ae3bd0f61a464ad3d53c55c7e06285a64a4b5295f64cc9e9de8fb6c9d97e93a3ea5b4c4eddea5b0d2313d52e9e2eca8b6d4b8f93d2951f77c0c1d4915c97655c915abed1e5d))))) (k 7 13 0x47d1927a94a461f33db2b4a851724284a5fc67cb8f231c9147dd4869654f573450870944547aa2335a53a919b29999e9031d53d5967e94ad423e99ad67a2d50e3c99ae526e8f8cd3dd373ec8acc8611d551868acc0dcaa5))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x401001004000000000000000000000000000, 0x121c4509480400000000000000000000000) :=
(br 109
(br 101
(br 123 (k 8 16 0x40c656d0972ccab28d0286c9cb726c0fa811b50d4b8438fa81519367112d5ba56b69594b457e164e24d59a8a84288fe4088124d1249c3d94eb750a5495b124b9021a4b31023aa1ab59390d8ca44228e259892cf5294544f6f2284e2b19755624e633d89ea4a8fa32692bd6e53d891563dcac2155694cf451c95f211465049aae7a1c89b94a1494acaa89294ee7b25408a349c4b9272dd5140979695595856d545f33d0a319a6aa4868da1d52a11649ad4b726d02538b52dcaf61493449272b35150b3424d25548f6438871a47b938ab28c9b2a50229a81146322545792b19284eac1) (k 8 19 0x1524ee7a8c9f70f55d1b4ac2a67a6b95e4cc4f4b75a93d50952d78d98e40d5b4665e09f81d34876e41432f21e06bb966ab1573332a59a66ad9a4e1939274be569185096a5491e31cbdf6a713d495ae5b9269789996e57cbd3b31df629ccc8ca3da822a54efb9392f16e93cf47dd3cbd8a9a89c25bc961f2910e49d6e639231ad3d5794e2d4508d6af2fc669274656a54a9e061ac27cd735c0c48d2f67e06550b52fcd729e0681449265c451ca42dd392866691b853b1d49387c7c27f3d938939785793f27182bab6ac4c7df7150ab9f9860d6a7aad231426083e2392e91c6c91b0d5e2bd3f4ad8e16a50c9d6e126b531c9f5f8284911ad0e4fabc50a4ab78f849ad4a323cc327caf2fe1ee3))
(br 96
(br 138 (k 6 16 0x48c49a771709fa8b574bdee50ca2bdd5e3de4e9da5a919c6556372b25693a762c357504934ee3671cf44f5ee146b72fcc717246c5e8697c7c63cb358eae15f2758e86fb) (br 123 (br 58 (k 6 11 0x147851b495a049513d4ad46428855796ae12342846b959f628e3ed30af4edf69287b55e3e1edc6b70af71983b39ae95a3f19) (k 8 22 0x13da0a55714a5a50a994d9494a7b5523345252250d45551294a7a552d442a4a1b4b5cc893a258d13442d961a4a4b6a26e227a4952f94a1455549a45345b4286a2a5713490d5a8844a52a5a8d22d09f428e221a2ca146d13eb51c4d2548e4b2aaa948b734ca9349144a90a5a88510a228aa26aa4d251028f815a6af3d585394a49ea5355252228c3654a8449b47d9285d0c228a568a534c28da4dae24a9536513489153294281467a94a547d5ab844a53d16d0a4a96a978428ba5acf416e852d67b574bc16a95e05699eaab2512a92ed42567aa696aace3410b3daba9a2296a10a5acf64a86d942dd0a5a8e424c972dd0a4d388255c25b9a634f32a0ab33d28261134b216e5516f45254b5449256050347e32810b2a8f0d25ca95c4812ca9e8fa35928892a53d2a854ae24b903651524b902a2cf50a4f5395052a8d)) (br 113 (k 7 17 0x4ed334fd2b3ec51a7e21cc32355f2708dabcb68f6a14b53b48c50a770d54e4e9fadc81afc126819ed9960e8650ec260eceada82595292e6aa5053ba78c1cec932861a46e5717296a7ab251cb723d1728a9188ec3946c724e5cafe862dd172fcc7b58c72be4b1f0e126d2624f8318646db55e50a3f0f) (br 93 (k 6 13 0x13d12d8ba5e94a7a8fa4687d1469d9494a7a184894f51a5652922818cf52928902952861ec4f34e3e46e567523e2dd198793b8da0725) (k 8 19 0x40cbf4bca1a571746c8c9c2ad919b68f70f1aefb1ae24e5e2bdf663850a76fb9386ba5f2b758409263acf54f0af2a5c325878898bca44a91a2caaa96a929c4408fa20ea4408bad107f368fa5a8baa19488113e54a52852347210b29504a18fe6910a34944174514ab84428aa8d0d246ed4a1a4a9785e81146469523912950469144ab4ee8e28e957091a4090cb387f7da1e8195e7a25292aaa450d457942851549a28cd331cb72e4a12ac46abcc248d33286eb3ecab12f549c28c9a6a1a4cd650ce122ed30fa27cd72bce22acb6284a327f1e439fcea156e1464559725b92a344955796a519527128697a73a50bf548ea5c96e5a94650e3c4aeaab296aa2941516863ad0fbf88fba941b594343d6949d039296d49d199ca1d131f)))))
(br 91
(br 143 (k 8 16 0xbcdd43b8825fa145d6f22f6248bb12450ef559c294a2e710fb3dd463de4625a93dd485a9a1c3ed173f93d215eeb319a63947698a338cd31a78f1c6b3a58b92ccab45c50b8666545592ac5c96b71386469dce43d8e15c5a653853aac5a952e15c4a9ca53b7b9334edde5f82bda699d2d3b8bcbc595815d56da5a8eaba8aa08b95d6aa456b2176a5214b5284b914223b1cbf718a296abb2bca355d3377d0c7d9294f4949ed5729cd35487b1f6a734cce0ea52a84812148919cd1094a2a7aa93370a55e865f87b2bdc725) (k 8 21 0xa6cf42bc853db32a0bec879f7251de75a2e21a7ca94951333a9f246ae4e116a4aa048caa452a2477d45291526681c956a0c6d733d428294cdb28ea44a529ea14d21fcd30699e91e9fa5e86c6cef1aeeb45d4296a9c53929e2b5eb6aaac091b1af0f34e4a14e75594895461a27ed71af0f3ae7a2da8da868bbbd5e11e4bbbd4f22f4134e764655550ceb48e5abb0b8d3d2514df6869274ee7a8c92553c5ccf4894648bcecaf1728ccb59a59d235d857a46fb63bdc5a9ca4692a5c94622e9198f433bcfb4f429f277d9ee35ec3d0d0d8bac28de3c7bdcd4204fa1a9e9ca82a5a47274fcf73bd1b579190c7344b99397e9fa6677d0e5a2d4d12fcb928c7da7a5cd0676e312d77893a76a39df43585f610f57385814ee7b15))
(br 81
(br 141 (k 5 11 0x7194ea7a5e4bc9c718e3295155c9564556a59976ef14e8a92f40d76d7077952a15d9270f) (br 161 (k 7 13 0x7dd3d572064ccfba795e95a5ed710353a2b2748c578b92bcc7b88c755c7c2be4e51cc78fb8c6b986eb14e71a2a6894a47cfb08742942b966850b44b935d6a1425ca9d294558638d660b950cbc25e5e9315699c7d76ef) (br 146 (k 7 15 0xea72aecd32bcb30a140b34669268519a89344579663bd76a51276263e4994e1571f2853b1ef035d9a668966a91c64994e1ee9347d3b40d766b88929c9366ad430912499c69e976558d326cea2ed4a7c869bdc3ac3ee62ae8fa76528e45153ddc944f9a3ae4284b5948a12e4eb53976c3) (k 8 17 0x2ca96d3d4b514a2de56328a47d2ba89195c65aace2440ea296ab24eca8ab2c8a1ac2dc4e1c7869a2aab22b3b386f24b6c7752522772b466a24ecab385299e881a52bb34caf334c3ac9c4618ab1ecc325a7529572850e33de3229ce33ddf61ef734bd2740c499d73b868f74cc51ecb2740e7a56d515ed6d34c4eea25664e4b63269d1c18ea51d632b6a4e698fc5c529ad9c675a66ef8fce449e1aa79713863243e7a77887a06bb1766998ef71c2a745475a1f6397d848f90dc489dae4c71790a2e5895848a1569dae4c730cb62ad3b3852930ce216af748ceb43ec629c5a98e59c7d291a663bde7357206918e393927778a57b8bb2e67b9de75a1f3d1eefb1767bc344995e96a771997aab4d))))
(br 141 (k 8 16 0x13d2ece327b150efa18753848d9e85accc93b8e1b4d1272bcefa18a12bd8f40e7a38d3386ce42fcb577a8e38e1e38e4e6bc9450d2ba38cd2d67a998a14ee5217e8f71a2a350d73bd422ed155790f498e38185fa1f3d1765ca7aaabbc71c345f9af25478fc43cd72bd031428f5d894c9cef1de8f538c32fc6197e8f71a2a490a9234bb24515578d743ce35090f498e3818abc3d4329c6199a86b5d2f45c5993b5dbbd1e530d740c929de8f5d8a1334b59488f718b58a9742ed5e4bd0f49a062e4953345daa4a54799c2bd262bd0321eb49228f5d8bf40c52a2e6197e8f718b54ae2a7117e4952b172508a25a902204a9468d33d0ef51d2f699865fccd4e22444926bf1265fb4cc3948b32bc5792e8ba1ec314e59986b914a3bd3d489c24a972bf71854a7abf30ca0ae62a85) (br 160 (k 0 0 0x0) (br 146 (br 61 (k 5 12 0xaf30cd734ca9152bf2e45f8c723f032bcd32ccbf548a56899a06a72aecc3508439af0343d728f) (br 56 (k 6 11 0x1a4ab204c352912cd0e51f576a911f2fda6abae45da84498ea44a5215e5cb34a9152d37b8c32d4bf2e5c685) (br 51 (k 6 10 0xbf2ccd310f639665faa4d11023c912cd23ecf91fc485261a8e35caf47df687ae44085997e53a056a4491a21e5fa6cb32bca72957214ebf34d5285) (br 46 (k 6 15 0x5cb34d3152bf30c1fc930cae0b2a1c9cabb34cbf549a26199a29e6bbdc7bbed0f143ab9a71f2ed723bca955c5db4d428f) (k 8 21 0xa5224a9126b530cbf2e434dde8f9274f4b93957e24daf430af48d0353a3e34def2f186599a62531f4ec52a4c8fa7681aecaf2acd3176b32fd52295a220447caba19268d668a9344c32ac728ea69aed4226681a76f71ef2328669a8f1f136fb43d728f14e5087729c892859a6b9a654853a957e2fcc35c87ba3e3f92653976559a65997ea934452b3440d76539a6a1075b88391e461c48fb7c8a21d45252986b9478ac2d4bf2e54e3a8b91f5ee71853ae475a851e35053926c712672aecbf549a2668bb5084d9d454a95722cc4492640986b535cd32fca91a6618c33a94ab9428fc529565a88d295725f8a534426cea4694ab9176539a6a19d6a147924126c72ecbf548bb2ad121ee81aeca5469866899a2bcd12a4ab1a6bb30d424ec43c0d23294fb43d7229c50912558a12256a5cb345cb4cc31525cafd0a53))))) (k 7 14 0xa92acbf4a45f9a62bc9f668af24c752258f1f1750eb65514e52957214248bbd2340d8645d1948d1f63a9c235526688d0ef34eea96a8444a1e40b34ea334aa29ca12a52a12aa12a4b9a291f48dcabb09361445514a5699224f845669232a303578b92444a9225c96d0f515764f5192471f63bdc9e98e6197315))))))))
(br 124
(br 101 (k 8 19 0xa1a66b748cc30c38784f4a75b987374ec6196f0f2972f94887ccc6ba1f29498559fc4f932a921ee115331cb3ab89521d2f3dadab71c27521e930af70aa25496ea78f8cc94eb6adc751235ba1c97a4c9f5dbec25ea75b95e19a549232f5da7663b4d2b0a7cbd377dc6c979ae1c32f081565236397eab0af2ccfe549c2358ea9f2b24fa46a78f84fc7d3f35e6661866a7d770315150c63b841c8f6b78f953818bf48e36e3069cbcde2a6fa4ed0e26669cbd53206a5a66a893d16a7f225524d9a64cc54c7c4f6b08554e84544fe4d889549a634f8a4ef662a525d0a046696a27aa8a14b554d6556264a91fc23cbf55a6d6d09b31e5e5d97ed34982a4973991f2d50d6695f4dccc496668f88947d51a5a1b2f43d6ef7) (br 141 (k 6 12 0x49b352f5ba522bd3b16e57b3576ef17653afc87a6ec31ded305d56ed14a946a58569473b13ba1a9e86d9461abd7ee31c703) (br 91 (k 7 20 0x47c4a499a5e87a9cb6aedf629d6b9396617657bee464ce3ed725e8fadad1051a9cbb7da4e91a66c32fc2249ec963e5db1d1712d284a75d9864a44bd9a63c7c97a3eb6aec99a3e97986a77dbbc57a6691976255378b9de2667b8f95924ea316d8fa8a77cf58e5fb8c15eabcdcc7093b9a5aab9574b54f2f7d871bee4e38d0d8bb4c71a965f97638cbf495a634e46f7) (br 146 (k 7 13 0x4f6563ed67998bb97bbc2e5f697a66b2976d713d4bdf657aa695a672748c4f5f66b97f1f1865d92f99891a5ec735e3f0318e2b4992e67a40d7e24f1f40e9691b8c5d8b32ec70b8c48ef62aebf03638a929c5953d4c9655154ab9246b32eda6206699c240d333b15f471a68fa069320615b03afaad7ef7) (br 151 (k 6 12 0x91a664a5f6d703d9565ac7e066ba1e77b1c9da2e8193d1454c94af75c9a2614653959a57b4cbf1de698b5518ce514e229a8148cf62068f4f85192232d14b57094a1233a903751ee7da94b53855abb) (k 8 21 0x2ae7ac730c38912bf1865fb3440d7e66ad49490f30cab48f3a30ca8a7ab2d1d234c8ef2ad1f2d5032ccd338d0a18e599766bbecbf34c9b95399a3eef1f6e323e6bc0cf79c88fbecd3256ef40c438ef4993e55b8cf7c491f13e55b8c4ad0f40d8691a9cf7bf92b24d0f48d032ec95a767d9df1f24e77b8cf7ba8639768fbec47e86ef34c93c0c77956e314af7b5849a1e91a06a71de81a76bb206e33dec21f6879dea721e7dc7d293deae49d3b2869dc3d033de9aa313338d297d89dd45295b5858f9855b5a59b88fa1f752167a186ef27693986bf23ec718f231559dc5c4ed870f1c663bec48cfb30cea3292a4294247e5ad717e45cab639f66bc0e861de818a77dd0eae24e49a7687cf4334912fdc21c871bbc8ba7681d0ceb550ab20477a8693564eb850aa451864c994719ee81ad477a2e99a06949ee71a169aad))))))
(br 112
(br 84 (k 8 17 0x18eeb45c63bbcfb1965b9ae6097e35cc72dccb07775afd121de559a67dc948b9ae779f669cbc7796f4335c7c6590e1de95214b5519292d4d332e96ba9039e892b054332e3e9316e578850f65b932956089528d962558e5a85bbacef45d7ea70cb2ea9a608872355a23e65974690a1469147d08924481a2aeaad928bf52cc0cf5610c12b65ea597e5f67b454b456e142f2a0ac2ada245fd4477cf68b7518256d54aa17f2546c91926cb126ad328d72fd6abb25663a3e46ceb8b8bf2ecc777c54555654a42dd2a8acf58216e4cb1cc1978b5194854de9a13b4be7a44b32c4a52b88bfa8951aacac91cfc7dbbe4af7) (br 90 (k 8 17 0x1514a4a8b2ae325ef771438ec2286a3252829ec5445ee61eea5cf52945475ab8b713d4a702bcd0c9ea52a2c952f8f860a868da5f3d25e75818d72cc605699e9a9a8aab2b1ee6b9c687b1c38ea2a68a1a9b819ebbc29aa9af3a56d67aaa8eb03d6a045964a40e9a8aa5213f31e4b655b44998e81939466cb4d554aa9d54125663ca5152c9651d529454a6a048a23e3ad94bcce541322bcca51536e643ed261a54e8f9ee16e5fa36759f6930aba19534fe728db8c2d2c12b50234a9c60a5ef72da46d2fcaaabad9e86b9eebf2aa38b04cd31e5231c46d61719aec18a87796695afc5bb1ea2950e33ad0335c92b050a0b24aa4c718d236add32489021a5654e569146496cb55245413a8535551ca8a81bc92f46e2a49447dde4a96663de6a371) (br 102 (k 8 19 0x14d5a53947d412a24b551409415445927a96a04ea86dd4586ea2f2b0aebad436a218e759c85bd84b0de55111b779571fca332e0663dd67a4f55194828f61505795a60663a569fcf5294e78a5d5674ad3f21b511de8bce529da8a18cb5ba36978e260cf57127b395870a950da4088a204452870a3eee22861a47cfb11b4bd3977a7e63cf486a7351183294a89532d944aa1a23e8ba1ad343cbf0ef7dadeae0614a90287ab45686a42a6487b047d9a6b7a1861c0cfb43d961827792942a05855c435a6d5448cc346d0f32e7e23e9da049e8c2711ee8f94e992e230ce32fcad369025da24ccae28d285de2e35125355958992858e22481011584894288a992861b25) (br 80 (k 8 17 0x3dd152141553da2aea4f64a555693a8994bd1b8a8cb4282a8f736c957525e8dc5485d6a0431d2b9ea9ab08409de751f6ea0b7369d6ca5d6aa4a4594f45508499204312449e946719ee6d0568a0cb514db61071b09d5752662a0ef61a371538d1f34ccb3dd0b8508badda62cd2b40d9628ccb16e29e5e65a645d52f4f4f75b9565d09e9e491ba8795947a4f68b3963a54718aa30d0a29d2a4cd1f2cb555a499a3e5dd44ea1463aaed130d) (br 76 (k 7 20 0x6d174b284e6cac8ad2618cac22eaced156959561555121b41b5269793e3123419224aa8f48116e5d1844e4b246912408c21ed967a9509f368449b48a4f46a3ec947b88b8f697a46955393e31d6e40d467512a17e43c7c5fccc8bb8cf7b28ea85143585c66591b3dd6169c54615712555e40cb345da6194754b922ad) (br 74 (k 7 17 0x2d948ea40c5d6ed322438e0659b2c59891206562ce2ebf2e2b6ad2a0971185665b98c9f611f19d4ce56110b55b28a70b2b89196468a61d097561447e5eabad69fd147194e7bb036127f655551254d8531d715853f504bad54ea46c93b1c35ca73de8e3d9474f8f79da5f030daa2cfcc2a8b2b9e965555451d6c728b3f0eb38e3e9bc5cb6aaaa2cae522871f46c71c5c97bde2ac1) (k 8 18 0x2052922f1521a5521a2dcb327c8a1a8ab2dcb32a9b44b946554596e32d465412073d2c8da206a32ca4a67a8ca9d027508b2064a8a8ea7d13e2dca72be2e29caf818bf0935fd94b2a1c8fcbe1a8512d20677dd4ea1a83a96f852286174a711857592816954392d65ba4645a28ca17ee33dc65ca4519ee61252c14295549411523958f78b8c3819df854487ba143ab044fa2e30e062fdde89b889eaa277a2e969d44504122d141868a9299440da630ccb40d4660a15021ee894e5414a411294e453dc28f747d51b884512d14350c1c29546992e651d43048b9fa5677c94daad1e4b88c3408815d8456c240d137110a8aa041168a36aea1a8aa42c35828d0c32fccb1ee6dbc9126167a4f50291)))))))
(br 62 (k 0 0 0x0) (br 97 (br 113 (k 8 24 0x9291e5155a60c3cfb48c7293e5b97e0a563c8751e36ac9825bd0c66c362e495172ddde4fcbf2dcef3ec5bc6d174984b90b252dd1b3046245cef1433050d8b9de851f83bcc7529a32521a8bc6cc12687da468545c429deb721e8bc6cc12dd9445cc73beca7718e4f9de21d4b4f56e30b3d3358245cb78da7243cad29cb73bee6a112523c92b0a68ab46898ec18796e394b719ac756c66cdd0d496461a286c9d23171639a272b3b377d851e86ad24b6b30656434d18dabc63a6e9f93e21c9f8b9257796e45ceb0e31b5f8a9bed1b9e8bfa5cec7d877a4699b354b2fe862fd6e14aad9c887335832d0e55fa462dc5794f239389f394689cb3d2fe1ecb) (br 138 (k 6 12 0x4bcb32dcc725eaba87171ca6392b939aefb18393a5699b2230aa1aca7a5fa2e5b8acaa296d0cabcacabcf65eef) (br 93 (k 7 18 0x24a23d53434b2a84eb4ac5bcec346868ccb65eef48c95896cbcad77c5c4794e8b93e284af4eddf0f46c4364a528e525eef31eca2dd2325ca71de68c3ee63bce557856e5eef16ec748d2b96bec72a1a9589ca7a97ab52577b4c56a2e31d17595421165ad71ae4f95e31e5e4bc9eace539af25063cf65e92a56a377a2f03) (br 83 (br 158 (k 7 17 0x77a14819de75144448c2206750b724dde59a0685195324892b40d0f5c889244b928840d9a99244b946e6431d033bc4b3a8b69b5265b8a3850d651832d0aaaa8b0327cc7568c750a0481a1e021baab4b7204892e5de289034690f3aeca1de75aaa8ad1093778938190f5951b40d7243d2268902e5) (k 8 21 0x23486a9497a4629b5740c689ca86abca14b68e2c6a6a6f85272b0ed5953952524b47d0957284af40c3be5e66ccf2e34cef3ac8193fbd93e9ca1b47c19d4879ae75886a645121b412068e206cd21c812ff2e19a5fdc54119a42944a5207425057110a65944434653968e9917e810f256a9706892724968e1968a282cd2e5ca23cb752e34689034b4bf5c8896694211ab93348528892ab48d22444a850240d1b3acfb52de443d1b6697e9781d4855e6aa55caf92e648d294bc9424497e811d681b4457a069bb950da3dbc43ceb8c933aaa8640e4a266cd28c8740c9b3acab778ef31d03434e57dd944352b7799691a068d9d64bcbf2568da2e81b9481b446ba070da3d6c4adde659a66ba4687a367585094a8121e4491a4094ae5206d11ae81c368f51097957434adde65a36758ef8785794aef2ccc7395f729)) (k 8 18 0x304a116e1ed5b1ae9b28459d734f6d6add5d2d1a663cee5eef0a327a6b94325779832b1572b8ee6b877a56a363a8e0ce4f92e6bc967e60a2e24a9ebbe5f0348ccb0ada7aef97bad1b15a508b2dad7b77a369d9970f12f77a4e8ba36879966b9475bc797d840ab4c10713699a2aa84b5144509ca668f28d171664d1395de759f6a5498fb16eeb45c2055a508a24bd252dd4aef218ad344224da6686a2a90aa1304511ca8d075a8d122799aa5268fb45ceb3bc5a8f2609a2511f6a52b8890ca991448d3944ac815189e3bd9aa5308c74acbf35d271af0f0e5204b752849a95a21548550bbc95c5cd62672f1de63bec77c9ceb46c7d9ae77c3c9ba57173a824da259a5663bed170a526526c0aca34cfb4ad5e3ee5aef0932054a60bacff29))))) (k 8 17 0x14d26d3b1cccd5d84be3e96aedae55ccc5da770f2fcc711947e66f71294cd37778d786c6c9695eb993313356a9e5fd0d398f8a72ee328694f4ccbf4eca5a669da72abc7deed3176688c749cbb4389dad64db1c6891f4ee86bb1421571f4b53b5287f43b4cb59764db051b4a852a54870bb47d0ec1b388fccd3f1655e51569ceca1a1a49a6e4ce771b2ad7e29e77a1b392334d7bb8c4ccbb4a5154be6e564c159dc67792f38e32eb))))))
private theorem closedC1 : ClosedState 0 238 (0x401001004000000000000000000000000000, 0x121c4109400400000000000000000000000) :=
  (br 118 closedC1_1 (br 103 closedC1_2 closedC1_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10000801404000000000000000000000000000, 0x4121c4109480400000000000000000000000) :=
(br 99
(br 95 (k 6 12 0x11f0a5a9a82932154d13e5a9a256b2c4a89da9481344b549a2e24d564f996bb08fa948fa648fa7e5eaf84795ea5266762777350d534cd56eb) (br 123 (k 6 14 0x4ec9f4b5f621e91a873b5da95635654f32c13f234cd5624cab5d9f665b5c2ae4614a5a95b3b4b57665c24295f64ed435b9374f92648d56978ab65abc0de4fa9b2b5596ee1) (br 151 (k 7 11 0x11f28c931c333196ad8cb70a4e554a54e4ad9db8c70cac8f8935a93e6898235d3b143a2c7d5238c46a0d874dd5e0a69ed55395bbac2725aa4c9fade763acd7a4838a72a5344a9968ad27cd165aec294b59d95e53537a485d9ae9ca9545554d14565ac3) (br 158 (k 7 15 0x264e12769594665976930d7ae283136ad4e5c65190f4b53949df65d93975adc579367095357cd77d97654d2775a569f13b35c9b536567d97654d4d2729575aac15a8798aa1abe8ab7a5a9c9399389298a5a93345535274e52d6b9c3232ae9d9464ed4956a5a52456ced6ac3) (br 81 (br 172 (k 4 5 0x15357c4ad0fa9cec68982c3) (k 8 17 0x2b9322bcde2bd3f2311f849c26b95e9315ebbaac49a575f0af559574cd26b1cec4f976b712b3c887d8c821631dd4a4168982c309b35ca6c24e19186b95e70c8d2647caf55aa60d656abc7caa70f23d1f9d8bb5b8caa94d155535454c161e0c5b8c32dd7730abeaab83b1b4a59c9327c95aacb730cb6214afa4655cad61d9c8fcac70cd4e252519a6f244b56d23f574ae465de765b89ddb5574ad862ee7c93f230af386469311f919f695aad532ee54cdf3b2dc6152d6554aaaa2a9a982c3c1eec6086b3e8a9264ad5b5ae4d98625ac545612315254548123485254a970eb409d7757d2648cae3d86baeeaf5582b977234ace34f96e246a1a56a510a49a344ad3b528da4491ad115ead61e7c5593e25a812b6465b852b5d2715a4cabc9b31a36a5a8ac2462b870629a89184811c44295ead11246b458791)) (k 8 20 0x5b93e559265b11e5690a45246a19c638526711264f96ea9d8c22a96b6246dcd5d27d32428aea6e99ce8529c49934672154d12a485568932ba56d4c7b0c5b688d54f0654cf6b71777d8eba9c5c3d96f3b3c832ee6ae93e99674851a33914a57a2a2a9a25490aad15310d2d4f8bb2b62e3eccb2eceb5b87b9d9e466294aaab5861a2529c5735759d19dae9a3390f2549a2ad304c3208c1294ad1f632ea6b7126a1d7c7d9763eeef170f65b893a9cec5295ac3278ad0a93473a4c95a952e9172ad5f22e9deb4ce90a9c8aa9e4d156983530a5a9ad63da7655e6c56b0cd759))))))
(br 104
(br 117 (k 7 12 0x8a90b6d6a59515ea50aa32aaa3a8c14294a4d4852ed645657652a544ec8d5d996465435794a284a52bd872f0a14b576558c1578bb2bd9652c4c3a9020cea53d84ea95e615257a950e25527545192a53e134af55892a748522586bf) (k 8 15 0x4bcc13dc2b53e5396e5594691b2cbf25e2ac97946b72edc621d2310e9dd64a34bd9609f4191649946fb1455b93ebb11b4ed6e3d90ecb7b97eaf07d65a5a14256aec2856ef71796095a50b2ca1afe8a3a87d285854b52a2daa28d239af2509273eb2cbf1765bb8e2a17657d146928a79a84bf92c4c284892148d348854bcfa216da11a5689591a286915e5593e7d5b42bc4ac8d14d65147555535466b24d5152142248d2866a8a90a7d5145090a8cd654615a50d14754552550e2619735215154957ec30a37da2621d2f13ea913ea3718a344d3b7984b91ea304ea772743caf46d46fb38c71a8713618549464e94361a26f349d7ea5))
(br 139
(k 7 13 0x5794e5ba5eeb26629297adcab75a361d635d652f28aa1a5b1357b5c5ba5ee31134bd4947dae4bdd67194eb52269791325b2f7589ccb5c6514eb7d8af52489cb5aebb25e2ee267092f7189f655692355325a9ba671308196a3f2f75945385677db04384d744c7f1ae55cfcbb2bde6bf)
(br 124
(k 8 18 0x294719c93e4e5565b8a12bd3b5db8c14aa34f64624d3b8984fa8d564ed235787b2572f25a8721ebfa4a57a7e545434665e15b0f1fd7f2be469327e2851e57aad7624afb15e50c4d6ed710f23c95a7d46124b72b4711269da5a5796dc8a8df62bcad2edc627caf12650a76d7898a12b67ac302b526439573b50d764bc7bcec4ed5643abe26314ad61afc13e4dabc932ad1215689518ab2dce24097621234b155f4d4b75080c449a284a42b151a0aa42b152a4c97e2555d2121e9492ad542ac955a1a53b0bf34b0c4d9545baa24d98a284812269b090ba44d156acb)
(br 84 (k 8 19 0xa32acacbcc469154a90e9ecd48dcfc518a4a34696254154d2f1573f71a2638df62bd1b425137b8a9cf55d55497aa689c949ecd5d6c127a97a26b54ac849ee75a4a24aaf3ae923ee563ae6a29b8f68c8b16aa7a7a7bcfc7b93b4cd23a4d9c4951aa0dc424749568a4a94b5a68e35d25ea388d5064655cac27a51ddd6e5591b356baec49d3d27e95cec4f90695a1428d3e55a5f1f1aeaf7591f7b8af6252d27c385538fa769695f3f13e1e551304f72bea61368547d2d51d252b7992d2bd7689afc54ca74995621cbf4f9530d72bea63daac5fa7e6a13e24cf3b989faba3e9db5ca72fc0fea3499e6409365d97e53bae56c5) (br 149 (br 74 (k 7 14 0x9c90a53a74990935251f51a9447d961fce1146ca8aa5553a8ab2daead10a8992626c552ad96b5044a5c8b0de50a8d565294e7d9e629dd63ad7e42b1444ceb4983cb5ceb9d92f48c8d27d96a489ae2542bb) (br 64 (k 6 10 0x61b228729ca30fe87a771319675afc5fbdc1dc5a92ea12158618252b853526d7e629762acbf264ad23ec1315969f) (k 8 19 0x2259117661a8450a768f9732fd572aa6297ecb47d3e16a1491250b046093b39264c2d34620c53888244b2d574ec46c7c775d09f4daa2a18cb708bb35ca546d246b9c213ebf304c52edd659d594f4bf618bf304bb234c513e44ad4991dcd4146d7618ad2d596559763f93d44d2e539ee2b4c13149d5f85092642b0cbb47caf9c29ab2c5ab5c9aafc2ed42c54f91448d965d88721e9fb5d865f8cb47c35d42315968fd7462dc46b9c23f91b491ae75cd53e4f0c33855a5a87f3857e2d58a30c9f5d964559825f97625cbf618758f66ba845f9af490eb9fb2d1f4f98c27c932acf35f86294242a7d860a3508d25ab0dae142899ee9f5d9b45d8ad2d4591f4c565845ab4b5314bb6b93f2665d9d69fa7d8677))) (br 79 (br 164 (k 6 14 0x1d649a4ebf3dcd72acbb24e49dd66bb0caba8a75b2c6b9ee75ccc565865dbec5797675986e317e9293d3dd424a94d5a843a6ef33dd233ad8335) (br 169 (k 5 12 0x1451d73d27a8aa54bf12565b3ab9cbcf71822bcb72d4c530559518c54a8cb47d7e9e9ef35) (k 8 18 0x4bc62cf465a66bf3dc759254b519978c39e88f98acee16b27b964928b6d6d5155de64bdc64bdf63dee64b52599eb42dcbf759562e6eb61976998bb7d9c66d25a3acf33ec71dae7a4cc62bcd7e7ba047b8bb3ae7a8aa5a9511a4c8a1608fb38c8fab6f325b33518265e6719f759438bb314b54aa46146eb30c9332cbf946f35f8f33acfb48d0f9e9232ecfb7bcd45597655caf61897ae65fbcd9647d3d2552f7da667b93d255c649c6298359254aca1eab9d73d1e699afcf79adec8aa8a35ceb9e97e7b8d730ceb4de6a89dc44b5862bd2517f0f1456594a5fc7c65c9de6294bb53d0930e6630dc63ed0f47d4717e4adcd5b18733186e31af239ad9c6b8d74a9d64deb25f9ee9e9635cc3ae3e35caf30d4f8abccfb0f297b8c2663287cce7f5d))) (k 5 9 0x1391c5892bd2d3121c2699cad45b94e5796a5d9395fa7449f1238a8409b659a47b2fd6a99))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10000803004000000000000000000000000000, 0x4121c4509480400000000000000000000000) :=
(br 104
(br 97 (k 8 17 0x4b4692854932c51a262fc8f32ca14ed6c4397e284cb4ed1c51a5e9097e196bf23ca14eccc5b885519565f8a132cbf4e90c5f90e14655afc874e9342147d3353260842a653a5714a2953a569845190a4598215665afc8f11a65a7d3a6b14a29513b2a9a9288532c4391ea14e9d487a5e274d39089d5f8a151a9c97a7e908ab2b59ae311a7c8fa30502276ab9dd5a4e8810fe5a304a73493519a51a269dc9542bb) (br 117 (k 7 14 0x1024a93a50aeca929cb50a78c8c6a8952bf142548a344d82284bb6697e5aaac205355d9525194e182a155a34274a92857629d825aa4c29c851a57e0a95fa9d96668bf24d569917b4ad3f10a9da5a892a64fa7469a9d7e12f1a63e0f9fc9d2d59a5091aa5) (br 82 (k 7 16 0x27c2ac4cd9a90a268b28d123a9334fdc6113969ad1f284a991b3b7badca703490a50a24a723ebdbdd6e49b4c9d0d27b843c7d4911f69a669f9ee53dec49dac4494e49b1625d6caba28a32a44eb36b23357b14e499eec61377b93a9fcd44eaa5432dd194b67650e26bf) (k 8 16 0x25eab4ec4edee90946acadc7db4c9f0c1274d3558975bb2c3dc5d1d4f928d675b93eb50935d96e10ecb28cbb21eb73584296a90d155928a96956f224a69565422fe871313e46932515851d4b55584392a47aac9f28cb5939f40fe31cd5765196a5697e938a10c12549d32e9eb6a8b3507f5d97f430951d5c64ec9c4a8ad5090e4eb4d5626a4adb55126aa292a44e4aab28cc1468ad38c9d27c8f28c7191e69892a5d3aab0fea19a6bf4c90f0532da42d31324f9463b89728c9f458992349f2559650e76890ab4694632c7728d125a869924c14a95abb01a56a4ad941cbe48d4b83aa6a92b2d2d22d3b4c8f9568bb4fbdd6ecd))))
(br 139
(br 87 (k 8 21 0x2362697962c52d52118a4f8c558945456ce89a42b72ce97ab275a265652f3ad1362aec1dc4f459365583b936972af8712aab1364fc8d76cd097b14b7334b1a288b5a92f8aa5a909213367e5ac9b3eec644d214bcb12d483305d6d714324df6255d62c59a25c9b156919dca75d85592658a5535628c51473acb125e72504923890a4ca54622c4eb3343f99a3baec4a962c51d8a728477162cd0491c45d4ab148a2dc4ab14eb279592c458b141dd563db3453aecb21dd5320c62a2b2b1ec9194ebb318abd9c58e0d2f18a4db35217c9592c4c50a64d94ebb54b4c9596e5288931452ac49fa5f5b0974beb689aec9096297a9cee224b131443a265898a432ed1611262a5f5b26a5baed3ec318a0b1abaf72b1624ba6c52962bb2ad2a58d3f28abb3189954d52bf) (br 117 (k 7 11 0xb712f4396ec50b7acb0690a9c9712f6292ebb26a62843b15562744f9632d163495bb344b4b124d8a6086f0cc5b5ccab5bb5c25eab2a4b124ca7628b12aca7608b13353f16266d3d6ed327e4788f274bb3159a23d0e9092d5892d5265ec3) (br 93 (k 7 15 0x126d31a696afca1a6a1a6b72c4ab27c9793e7c88c318f8909a71f2d8629a44f96e5a25d3726e4b9a7632b6a4aaf333b862b129aa7c4fa5d42cd13e5391e27d4f4be5ab292f53c97d2581293653b92f27d4f508668975290eaca7eaec30bf27c77ab9192a4b73165a4852d55d4313) (k 8 15 0x61d3713d9a4d9aeb72ace330c2acbf6b96a1ae9b4acab608b72acbf38d9a2fd2f2ac7b4ad86334d72aca738c4fade47b0d16314cf330cd2de7e5382ac9b9fb34e144d7e5fc8f2fc25a4ea0cd6cd8bf66d36459f73f6b8ad9f6b72aca7b79fc1ac7b4ac9b5f94e116ad8b64dadd9a559c6565491dd7316ec4a6a8ccb49fa858689a5c628e1335135f824dc2bf9994e25abf12f3f5bd4f61d5c2c56e4ad7b1ed7e4cc7f116c123eb72fdae0ab5bb5ca7a78d712642afcad3054f4d856952bf22a5fac4a12d6bd9217daddc20b155a1c2b55652947494a558a5c23b16b5956b711f5296ebf6694729cbd9f73f25b2f1f296afd86d3))))
(br 124
(br 102 (k 8 20 0x61a144a88a6196aad17422c7d2d45bccc8d9c86d1d4952d55a13ec32dca54285295a4093e8b1f4ba890ab14e9e22845998fa224ad61aba410de22aba224af5a8fa1025296a56a24bb61924428ba568824cc7d2d48713ac323512512663e96a438568e4756191a21449174ad4096461912113892486aa68ba610a52d50a248ba0fa9996b3916a3a8f65293e85175126904ddbd432fcd37b82ea058a1a5914e8ad2fc42b122495ac316e2e94a56ccc7d44b845b95a1a65b1b51652461ae8bb2b666275863e9e42be9a1f4b52e9651f5552d5339c95ab12f212a42abca52fc6590ab70eaad0af5bad5122bc9f294d32f269afc4a94a42adc52ab450d6eb57b85b91335112bca94854e945554b72d56299) (br 97 (k 7 13 0xaf43c2ed4592a4e2ee1e5bd0f51d9c32caf4e54592a32555458796d38722b125a274992846b349464e5c2b6a8b3d0b52b55e429814d5275094596997210cb2be1e5d86bb151938543ab9454f64f130979d93f28e5a26a37964a757996bf) (br 107 (k 7 16 0x2bc7f0d68f8ff274fd3312551916368fe25e9eabd3ba2a4e1fe7e44d3d4fd2728eae4be66c51254cca362ac43791628d212c56ed325c5149f9fd2157a662adee4583f8a9a2c9523485a624aad284af4bb2c62952274612b68228cd34c93f15ea4d164abf) (k 8 17 0xaf1455055e8b55c92cfd3315716b0f15d2d52552a8e764385898c62cec952a49b2ac3d9524dd8d5e03149ad4495395a9a45396a92abca912657a8dc23dd5b51c930ab4ad26a30ab26ea63189b2c6f649656af89afcb3a7a4d94aa28af43e26385135fadc0a59dc954129d7e29c53afd5e5153b2d52f4f69e1422856aa0a4ac589aec464d23dd2f3e8a72c4b53168a18b45c090f55c91d16ee2c4552d4c52b6da1ee9796d232ab0f55cb525e91d16c625c5893eaf21e7651458dbd215eca89231bd4757d5c4656a5694254bdc4c8fa22d5e4b88b5ac3c5aa825164abb89827d624292a549255693f50abc7d8c2538fb0f4cc9ea268b0652555250a5dc2cb2462dc9918a53ac4a491650e329188b90a949ba293f4dd234652109558942cb282bf70b4c5195e1f74f4fcaf14a57b15a62e6af718b75a95b27))))
(br 144
(br 84
(k 7 16 0x56ca9bec224e32753e454aaa2b4129b5d4ccfb29d6e1ee93d053315efb558aab8414eaf1ce8a93a268d4555acb0fb625b153596b10d744d96b51562833f47d6e24ca757962d30b1579366994a2d626bb282a6842b49461ab3a27cb7204a5428b7294e22bd5abf)
(br 79
(k 7 15 0x1f5133ad3a4594e274e35784993ae129c81568af27562cb2d4bb032a576b45850aaf555745bcb535998bb2dd6acd045a94ad4496a2255e32dcd4b4af4e82dd5f3f44d334bd7622aa115eb52b52f7194ec3196126b53aca3335c24d8cd2d66abf)
(br 69 (k 7 16 0xfb3ac11f20682b72353a5395e508a0d151558857dbd852c4935ab2c274e3378e3278d72fb3e2851e284cb878a3ac450b8d5ec30a143caf61aec30d122d56216a99ac499a249e2bd3f2ecaaa6ac35af3223caf224f618944adc8d384ca4cceb95b345b85095a5db2cb1ab32d9f893adcd73accd2ee3ed3) (br 59 (k 5 11 0x12769a6e87bed3329c5689d5b95e58b2cbb08f4bd3f4d666cd12e978de4fd1ec3) (br 54 (k 5 8 0x71674a2a2aad17466a142b4b15f9422b5a65d99a95) (br 49 (k 6 9 0xd32fcbb266cd1554d51550851d34712b65ac326aa299a5d95a32b2c6689d65a142bda65053329d7e13b4129cfb658eb5d99a95) (br 44 (k 6 12 0xaaa7ab1284351245d674615c25aab4cd19a85049ad450a5b3516296d169a5145dce8c32d4a13350a35ccd19649b848d4555a81) (br 39 (k 6 16 0x6915d2d9aafa2e8eabba82b71ec93234a50ba9c95ab110a0fba9a82b714ec32c5962c63e2949d2b4cb0facd44c71962c39692681) (br 34 (k 6 12 0xad2fcb1196b514a75a26bb334285a67091a1a52d32ca1248425346a2e8b5294e2284a52d4cd2fd0a3349d214669248d25a498649693a5aa255a81) (k 8 17 0x1c335174752c4a50bf4bd96508d73363e42a047d86924d2f2c56a4b6824d51510a70996c31f45592765976b518669976fb1d741408b50a13890a2e9455069a4555a810ecfc5895e2949d0fab15f8cb5a8b5668a132d872b14e5f96a2c4e165976668a12149332d5747c32c8561915978eba0cfc3de8a8aa6a19642b0d2f1d693d067fa3312979623de3c6997e7b96e4785d9c6c39fdeca717e3c8fe4299a2fd6a51d4c6599a5acad02271621435319666cad3f9c90a30ccd16d4f5419f90f4fea695d342fccd428cd2ee7502310b77090a568b7528af2ec9d588e12c4895a99a17466a14214954d53a5d99a588ab29d6acb16a5899ace8ba3350b1f24c5293a5886a51a7a7dcb5023b))))))))))
(br 149
(br 84 (k 6 14 0x226589d6ab91f9f9ee99b2ca51d6aba663ed332658258b5c97a3e529d65895ed32264093e21c594dd4d588d31c53352b143ad9653ad46b95e1c29a94aaf32c7bcee4a5755328e3e4ee26bf) (br 79 (k 6 10 0x28a75a773f2933317ef72667b99626ccb5f9d62fd2f61c544fdae658a7505d71f0c3ab831936bf7bc4cab98a65af723) (br 64 (k 5 10 0x1fc335a675c7c65936559a68acfc6bb0c6947163c87a29419f8eb8a8f789a4695) (k 8 18 0x18f694c34dcb78eb57a7e9d8a58fd74659a661d2465a66759a661cd47b8a7699d61d6529c549aeaae3ed895055d9f858b5d3b0ba42b84aea66eb8aa6e13670bdc5a9335730eeb8996755cd32aecb91a5415e9fa66c5335ae4d499b859648c6f19b1f69862abd8616aa09f745574c50a5aea827dce4aecfc6090a4cc5469997231c24e58b134a9142c596295ae1631f4fda6619413ec38d74aea667dc5523112a0c4d2a4f15e2bc9d6295a5a92e5194e5583ec8b57b14ad2c42ad8ab56b8e12c4eb668c521c8b3ace1335a64ece13accd44d7e619641d64dabd8a56982588eb3dd9653821ca7b79fc6f47da6618a292e51c7d1315f151966096245a8253bdceb2ba8a9d73f4cd2a631ae315a653866c7d135f9866d14e55962698eb4cd9a4fd2f6598677))))
(br 84
(br 154 (k 7 14 0x2b2c52fc69a9a5a9825f8af5ba4a2fcb56c449494a4842c1708d71ef191965ae445f9c53224abf34cb72d54b5316e5d8529d6bb35cb5438c5519ee2ff3b47d2d136cb28d7e9f1ee3c92a51829dd6a29ae9f5f9262bceb5156e17e759a545288bf5c54a1eecb28a51afcd3305338917635d8349ceb609968d) (br 169 (k 6 10 0x28eb15652f3dc4ecf22187f29d41579eebf24ad71624957ed302ed6453cbe8a8ab0415d8fab7594be8a8aa9a1a74553d3b2e69dcbe4b3f) (k 8 19 0x29aacb064b65e7bb2cb51d6bb2b25895e97976d32aa3dc58aef598a92f2368ac10a52dcab27d46bf28a24a70e451524aa69054910925264b25294d1e9275a56d2954d4b5ee282b4c95515255b9784ca9ab16b52fac892dfc92da57f3f13e5154d45525125bc8822116562304ad4695b978bb18356562979eecb177ac9ee97b0453946bfa4dec544a5069ac72297d164ab68a2aa3252b29b8aa5a15a928d2d724aeb1627dabc6472ab6a8a8d294176a551afe9289dc4a8ab22c52f504c0a3f852f287e768a16345626da5155128a6ba77699297355e9a35d3b1965f9ae2c5a6abd14bb9636d0cb2d4bf6b94555d5e2c5371509de3c87ceb07552aa92d369367065afd3e469455665e47ce1a08af35c5ab8492a8a70a34a52fe935d)))
(br 79 (br 164 (k 7 16 0xb71f6468e155d515b68aaea7b0f30630dc23f91a16d4d5baa3251ae5f987152c7272ce7b93314cb529cc323eb8aaa50e9461a1d376086194ec1284422ce9e9eec1334a51a8c329c874df3a304ba49c93cb69a4ee4b35) (br 169 (k 6 13 0xeb49c26d7e71a045f9d65d2947597e6691f4de7a7badc9e9ee8adac87a8a93a2b5913f2cf336ad5b3dce31c67b9de7649cf7578cd2aed738cbf8f8c524e99a4a75b35674f4bf65853a2b591f54335) (br 174 (k 7 15 0x2eca52d497b0cc52fd3d16e5658335ccd2fd3d62aa31f1c2b9aa2ceadaa7c5431712cb84f0e51570aa3250f73884e8a2708c35296a719c8591c4b5455321c2469c5826a499132592873a4cd3747eaa2b73b2cf4f928acacf4f535378c892c3ceb4fe7b35) (br 179 (k 7 15 0x12715e5a9c62bcd75b9765fc54a2aa3252ae49ab65bad73d2caabac6b9d343df06d7ada8a8c4b024cdb4a129faf17783454e2ab93b454fb4954f48d1f43d27c78d753d27294e12729399687b0c7babc7d96a60a553a2bccb55cabc7cabced2318361c9d0e43d2349e9b35) (br 184 (k 6 11 0x13badaca16ecda7aa3252da8fb2f3d4b42bcc3ada9f15092e3d9a28d7e306b255dee2fccd1335924af72d9254fc48d9aacd3d0e2a30f4b53f276f79ba7b35) (br 189 (k 7 15 0x5ac96add5914d5b53d4b515cc8bf239c6aca04a89254552dcc9b48a93b92eb43ded618aa2c7eb22fcf75b94b850a2d3cb53ee3e87a2a950c1102c523251ab6c3ac95553d5b132a69836d27725668a6cfd5756e7a2edee4ed1f32d7f35) (k 8 16 0x13d2152d29f25454b99d68ac9c5456d8aa9a5355192a7a504bf4f52f2393b7193d4b515cc96d3854d544b6a4f9927a9791ce3eaa0492a5a9e8b1a9f254b5574f7326d05fc56b68fa7a2b7655464bad11f53e8a385278a89956cfb9ea54c5b06334f74f499d6583ab95929e9bd5e461154fd93b6d64bf5fd7d4f6b649c793ed7f1275fe9eada6e2af275feaa92b349bbdcbfafc29f02abcf6d624a9eaaa9bdac556d75727f3327e9ba4b5bb48a7c9d5b4dc4e54dc88b6aa2b2ce752aa93b92b344c8fa53b5a49d867dd642ed251aafe51afee73512db5866d87b9acb595ad3da7a66ad94517e9ed6c5ae7acfab34f4bcaca9aa8e0c4f6b6a6a8aac959b58e1625974df3697a4f633065f9ee97dcc619d696cce7f85))))))) (k 8 19 0xa524ce13045d1825a99a52a642dcab5a94a315452fc933aca5c48fb574a79f7899c86299b891423cce4922e865ad4bf10e9b91271b35320bf5b9c5c5674284715b90f391745a94e5fa64e1df824e667dabb391245d17e2e98b9d26475a4e539f789d68cd2fc38b3a9c8baab0e22ea4ce116a99cd9a49b90e499322dc6b9a4cd21c9317e3499a9933a60b86ca5715d51d5e2854e2846997e6b9392759a691ae575b8b52859d17499335395587116ec121f39708bf3149cb354b531469e99666932538cd5a8cd5f9767b0af21c4cd6ec1264a11a65d8aaa5b38c1295ee9e933304aece59a8d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x10000811004000000000000000000000000000, 0x4121c6509480400000000000000000000000) :=
(br 79
(br 125 (k 7 14 0x7f22ca30af51d46c524d334fc4593b17d4643827a8c7f25d3f6b9634fd5ecb344b50af5c54758ca34cd8a5bb8c48d5e4be12518af6592f515a258aeca39c65d8b73155f2cf0f13acb98b272ed462bc972ec56932a39e871976af24d2d15acb90b0c9da4e849ae618a72bc851866bcb4cb47e4222449d131f4cc57276af9ac629d4e32ed46c7) (br 113 (k 7 16 0x908fe4247dababc22d5e5595299a8c579424c93b56c7b26c995495a53b1c57ac45191359c9dcbd2163ad44cd8e31cf6c5ab631d36b72269da3e1470922cb562aec53cab4bd231473b57857947632ec284b13e933574ce2615e518fe639bd331f48b29dc203e258ef1321cada773d28e12cb0bb9d90ea785dbdc9da8c878482668a43a9a92b3a6b165791f4a189b445a95a2ec8b2be26484f243a7ac3) (br 137 (k 8 17 0x3ec3ca32ac9b5ed273449d956419162bd4618aaf284d12a43391eb549b1c4d84d9169363adc5794266916285a2136932f6aba858ebb13b4ae1e2eca3ab95728e66514a1938932ed8ec308b2ed260f2459a25aa4d8ebdac693afc6696e559232cb3b2dd8e1647d2765ba4d7ef7093962c531cb7578ee2a4f708d388d2639527babcb12b4bf2dd26314b1334bf5589322ca131d2761b5c8798e2de6612128d5ec518b0f18b574ce8e18b0f55d474ccae19495112439163e88b3491a4094254b14d628eaf2acad2fcea2aeaf25c57a8c8b5ecc74ccfe2b495344a131c4591aa94988b28c92abd62089628f24094254c24919268b34576cb) (k 8 15 0x58c9328cef21266ccc90842a5aef6685db34872fc24d5f51b5c4489aa259a9e926c79db0c5da8e51d352c4bb5187121cb1418d726d2624d8614645b8445b5c4952d97947091194265a3eb344c99a90942c399b2c6182ed0237a6aa3a8c4496283276a3a4c9fa1e4994ec312161b1ea3ccd96146c98fe4b97757085285870f4cdde17e66aedef2b0af15293518cd21ca79579d9214f68a63889314b187abc92a8b0965866a12cb5b90931d7628ca14f4bb24ca71461d50f57b2d8610949d3362a8c518fec70a69326cb7242638c73f86394d4631e66cb05ba4eafd9d469e98ec36b8ab334b749cd77b856ca793a66c326c7baaddf23))))
(br 76
(br 102 (k 8 20 0xad0d2a510f5ba144cd96b513650c8f6992363856d547d65a9c2aa46965671f44765889639ae4316a214a5539345296a4a94e478fa6b95c29c8f4183523e1e959ae610a75ba322391a19d2b20da62ddde6b9ac45c8d26c6f5795a5a8c32b4bf2ac4db1ccb2354e751a6518d76588794663add0a5a8b72fcef31d4e7f12b55842aacb78989aaad4721d2f2dd9669bdc91821f229e852d4a32459a86a28e9a9d6aa18645a28b7b36cb5aac4568f734cd79a86a595a5233355290a9d09ab2cd73dcab91a86958cb2fe371f) (k 8 17 0x1864d95f355549518e61ad46885aa6b394ad0f578cb344bf4388343c674d8bf43e4e2144dad5862dc5192a3f95e4bac449a2e5785a3f92a38aa5ae1621a91a32de4b518e5f9c4d10cd146598e6997e2d4bf898bf9d90e18eb52a5364e50f9384ec4c7910f4e96abf096bed3b3d6188c8fea916e9d6b9a48d84d8f2b1214972a5962a58e2fd276883893677a8c4ec4cbf0a3319364eac5867d041b4d0f35d6e28aaaaaca72dd8e1d54514e71a158616f25194955689b3235150c43d96b72fc5197e3a9c6c349d6a10ac32fcb54e8952d46524a34cbf4a8ca7154c242dcad112549365ba8c568ad89aace33ed8e28cf735c509aeb74ada620d0f1ee87946c7688515191fd433bd264dc4c4dc6c6b95e8da1289a4e96b4d7e21f133dcbf3ed6a1de5b9ae891e4931124eb23130af24da66bafd86a5))
(br 97
(br 86 (k 7 16 0x485134f47198e668bb2c4932a8a3c24cd28e6bb84eb55194b693a669c2384eaaa85f546e14f44eae255b350b651625fa8215ea4adc9b3bc71aa8a12bd9dda8af60549c2afa30b2d0e2af24eda24d132c4bf336ca44c5d92644c84bf336baa51566b8d75b9092adde46e3214e58a8dc3252329393670942b5) (br 88 (k 8 16 0x59a293a5aa6b2b28a8cc3c4eb5c5a93a50aec3295e2a9425a8f58d16a275261f49d1d55e302551f4e15154219b35636923365a2bd96210b51943ee6a919c27526a9da5bd92929da5bb1674ee0dea3a46709d4a5184796755e22d9649070a8aa1594b2d244d32e9a3528a52869d154214aa1b28528faa13b96545d4f14afb6755e48c3f294932beae5567628caf6586d96ce4b8a8a2d4a3276aeb98b52949db296346d3f5169228e763bd3f23cbf4995716f3f1c69ed155e22d3328d9725) (br 90 (k 6 12 0x812bc772dccb17657dc618a971dc9b2dd9643c4c449023151920596a3176284e113662b2e721086a514b9aaf5542c84449192dcab26d9670b34bf) (br 82 (k 7 14 0x2fd2d344448c268abc51926458ee3396e59c2da6e4ec4cbf4851225a456c72228d134ec7724da24dcaab232150ce43b8b624d5e557222bca14ecae93b6504a594f345898b6d155d13f498a9d555d50b72d5ce4a1cb642314935f92d4d5652cb7946591d89c4224e3276266698190866acf5528eca28e9cb352196a143bcd73c882c885b9afbb27579898d335d7f25) (br 78 (k 7 13 0x1d4350a32fcea710d73844212122db455384cd9c9391a832a8c794f4bf38cd4c48af2853b19b659c86a2cb390d53b9e8af302a1a6b14a69494f70a29b0f27b39b294796a149ca66266ef35e1216e57c4d3d2a8fb25) (k 8 20 0x10915497246ab2dc2bc8735d464792e5f976117231bd355596e4da2411e855197e5b93614690a155e2149b3a94ee104389e9323c47c4d5e5d97e5b936539a40f46d194755191e5d92e5b9360dea31dc8f25c9b27a90a9cb7429e41ae891c5464791628c714b97e4d8891c556539f4559265f96e42a04314755790a4ba1e1391c4ea36b849287562c25451f42dc7dc198a851c24292d84e45465559d5f59515d62d34a6d942deaab2a14b7a72cda2e3e97649c9461cd31299d5954d3cd162627709514b299696ce420612204a7a2a1470d367a18aa2d343e8aa3ab7a62ce4c08814e54d1168a3ea1642a122651b442dccb25c9b44902cd))))))
(br 91
(br 107 (k 7 13 0x2ce8784f285835254199aec99845cccafb596b49556ad8af24ca12ad5b22ea624b4f67d5f91b4c43c7f34ccd22e664cd0f91b2c8798724251d8d0f49d5e45c932a5424cc9365c4c4cd6334d272bea32bece2c5214bc97d9f4649d4351d0fc78d358d0f2bea6242c3b4c5155e5dd8e2e50d274cd4728d16fb) (br 135 (k 6 14 0x137852845aaa49389ab626ce1336662bccd91b2c44d8a5d93666bbc65976a98cb224bb28450a4c4990651976a989b1c578af65a4e2ed8efb04beab1356d96bf) (br 93 (k 7 12 0xa14b41a662a474f47d2f7d8b39fcf748636af25a5aa8a4e8d3439464ccd358d2547d4397869d0c57c8dee4fd2f51cd350e7b092cab99523dd2613a52b4cc53bcf75784b937852a49365c4c9096a5189ece4ad9192d25acb99a2647e86cd) (br 86 (k 6 11 0x5796ae33bc8b2acfb16d5793617612236a92bdc2cb22645909659097d87d96ae31ad36c712d6598e77b348994abf) (br 163 (k 5 15 0x2b7733ec7099acb47d2d03da36af21ce142513699ee77884b4df65f8e16599a83) (br 156 (k 8 19 0x18a2a92a6896a4ec252744c4a9625ab8465b34b68afa28a1064d1534b5276122bca117ecb898952fcb12d5c22de5fa5acb66edc8988babe8a938b52761210aa15b4952c4b57099b630b5658a1639a25f99b7f1c67d9ee2bc935952d6997e6598e4b59a830429c479629a218e65b85421c665a856a335623ed3a2d466ac506210a12d4d12761232e265b57749c5ac248bd155e214779ee63996a12c45fad5c223ecb2ad9a344b5334bf31c66b2d062f091abe8a5b62617eb52549d8495d5b5c22559a344cd2c46697ea5418f4719a6659f644cfb978fb8b84ec2484adaa2abc4994265c4c50d423292a5f9625ab8465b34b24b) (k 7 15 0x12f123659368dd9c590de32e5e9fa8424da67ba374347ca79628f94efb1964393645cbf8491757a362fe2666d5425b89aaa824f555428b19285fa94e3a92368fa5e9987b926af29e6f2272f19b1f2fec78d03db8ca326cab639f691891a12af21c9b385966697f7f155a2a7a5e52127b63429134264b71)))))))
(br 112
(k 8 19 0x24ca357bec7dccc519365593b230932854713043a8cab62850c8c9524697a1c7b11a4aaad5e1d48529c4994e50a5caf5695146c5164a7d94e4aabc8b5893b4bc7b25c46abcab54b2c91956ef3dc25d5a48cab579625482c4a15794b3958c3a94b4762b8c48c7b4bc93588952155654b4c2bd5646d461264a98aa32a469898b16581c52631a9240a94a969afc579562bca3204b1272ab2b59632cc55f9ee77b341271326d7e66ad444d4a5099a6256a2a4ab2343da5e4d95691ad4cd41821542ab1ec55a34cd2d459752389421e4a133a96720931de26a515ea11263faa5ae16751c8c9da4697c4e1ec7)
(br 88 (k 8 15 0xa326c95aaca73ec4b9367d933519454e53f45c499568bccc9694257bed76d708b99d5e2e8ee1563db5c8726d130a58b9f6af5d925174a5498af24ca551b4cb515649dde45dae24da6bf1893edb14953991871d165e4ad562463d956af2fc57a1cad9d8a7a5e872a6b6a72af2fe2634d3b2ec91bec152d33dcafa2a729fc9454c834e5451f52655ccdaecb1391465d2b5968b9176b87732c53abda62bcbb4eddecd) (br 73 (br 82 (k 8 22 0x6243ecbfc4d15bd189a28f4551a66897f8d145cedf431cbfce9a36d2d4312c52fe8a5ad943dd8928d766897f2d28b351ee3dda6639a25a97e31cbb17e6397679274b518432aa4d1518d747c94629a64d857b5cf734ce306234cab1eb1c5191ebf2d5122ece334c47afcb53082ea248f348224af3c956d73dce315ed312fad9565da76c72fc5f984692086996b555456d4d52d1a72235cd338c8f0d333b1cb5508b568ce411790a26bb1fca887f3ca5aa32744eaac45d76952a44a952af6b9ee1d5de719454b4a2a54ef2a5a624ac4b5c2acd36b8eb390ef9da2e91aec5dc3d8e6885da123cc4c77a6a92cacd346c6898e928c49d5f9c443d8e69a14ad) (k 7 15 0x4ed2b2ed8a4e96a54abcad1de2b52b978959769d9f671b14cb31cad9e8d37b89ca548f2b4cb5fc245d9ee3dc8f2b57e5a8a11426896b3920cbb63899dbc5f67d8f4bcbf659c7130313883491b396742ae24a2d351234cc732d4228caf2fccb4a8919ee5798e6591b25535523dcaf28cd310938afd3a4955ad7)) (br 70 (k 7 15 0x2ec95274d13341a266d1672254e29e9456a5099290b2328a9593d2849d2a5ae4da4e66cd46b909335768124a42ab4a28d734ccd315712e862abd3b505893882274a509a35d5f431ce2509a28fe15919c90a33a5d1c4334c75795d53cfb346768fce6da18e248a62e8e251aec5748fdf4f22493ac53464a3dcef38cd334490b1ccd9a879094552156d3455aa5) (br 67 (k 8 17 0x852b4335a67d9de5f9c66b8ad2d4bf1463895abb408c52d45d99a5a9d47dd9406112c5344a92b4b52fccd1965a97e5da044e102c5344bb2fcb53347215a5aa04d11c4a125e3c419ae35c44e575f40884cace350d1397df471976569a25a91b2b596669af230659de5f9773b5155e2fdae9399b350bb719de1773b5252d47c4d285ae2a41c48f2a87a12a843ed5ebb6990a1ae45aeca32ac612059a68819c8f699569dabd1f5f96aa5) (br 85 (br 82 (k 7 22 0x7db5c8315ebb4ac1d4611544d7442ae942b15e16e3e9689a490fc519ee4ab221587e24915212745323d123dc8f2fc9548453274d231c8f50ce41464ece5ae779c67b939698bb191136723aa24a126d8e6892b46d7e0aabb2758d1d4834e7627113a3dca32ff222fc5328c4eebaa28aa7120c94154756397e669a22fcd1388c734542ad0752b58e669c685) (k 8 17 0x4e90ac52d4ad3344a93a56b44939ae8992aa117e284d1254b53a8c5344c72d4bf9c8a2a76cb3ecef10926d8a68b4e5622c8f0da891d4f7254a1275ae35c9b5699a6f15a38857a4e6b9543090b090852578a909f4cd2284e96b250cd95a153934b5a49492a5a7d604508c268c2469334eba115a389136889550897abf3933489cac4e99a50b5cad37df43a9366689b3355a3dcfb3bcd395889a76733357628ab2e259d1425499a4ed344ec94ad6ba04779ee0eac52427bb1cd1274b59c8909f67babd76315253dc62a54c4a4aa9275ae5699b2302fe72959773b57a8a1f4a334c752ec951464aa7ac51ee51a74bf6b851a7ac5344b52fe4e4e59b35)) (k 8 21 0x5f98a6b8634cca322d8ebb26d1b11ee33ec4d9a67d9c638cd32eebe29e8e11f519ee90aecad29caf34cd11aecd15e50a3ec519b47318fb38cd3344c52d4cd1f85794687aecc51475f51c719a65d8f7254cd44c7e28ebea39ec9629cd133463ab453aecb52bc8c689ee779c6568569ae87c8d8e5a97e6f1c67d8ef4cd4334d2b26c69c4cfb15ae33d9392b490d545690b9516a5fe345790a8fa93851c67dcb5253a863aec6f38cd33ec7e34cfb1a671a26959f67b25850aed133ecd31a66f2b8a1a6669aec9b38d133ecc72f1134acbf3bd768d85097ea495fab65457a9353215a64852f7d9c717)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x10000801004000000000000000000000000000, 0x4121d6509480400000000000000000000000) :=
(br 112
(br 139
(br 125 (k 6 11 0x2dc9593eb1906af2de9f8b148636d7056ac66bd1547050e14334dd2a45ce51b5bb4c909622053f9792f59d3ec3) (k 8 18 0x6095e4cd1646dae4bb0c6bc8c9796a66a42c717e6189ca4cc34958e093b9acb336bc4c23ea56298258d2b548b16189ab3466b1d212c54e30cb52c458d539ca8e4be56c52b297b055e292a2d542c91f8d0c14fd8c6698347126509214bcb127d5f395bbac5895a564cd4bd822c440a9cb50eb5aa7cad15b1b618a393e8fb14a93056e24a608b233d544fd15428a538a4a9f0a1758ebaba3e55d1fbdce58ee315a2b55e083266ad12a45ce4f77b0ad2152a36953549176b2731b2aa254779cbad6e2c4472dc9350c4fd26d71d695c7d820731fc794995e4286a8fa5424c9756962590b1958d6631b45047b1155a47c9358a2c419ae5686aa95f8932fc9f8b12b55e7729e5fa2d864acd725e4aa26a11aea93058ed3))
(br 99
(br 97 (k 7 14 0x934541b53549471509d4455427d0af719462932f28d4e49a428514323cea508fa42a5e305255367a1b4a189a42890a34553d44d428d0aaa428553902448eacd24211e4d8f6cd1372f25e4fa1f13485c611f1348526b5) (br 91 (k 8 16 0x284cd2d4505252d65e348698bd212b8cd2d4f6254a9334285c64d956b5418b514a669823490a5a942752585a9a6509d4b3552baa4a422a4cd2d5078d22a3d850b8c8b26ca32accb41dfc1e8f2255429290a668a15a8852849b1c77b47caaa4a9acec1bd426690acb3a8b541ce429a928f76b56c37cedc62d4534d916518a12142861242a54cd2a5961bc71926b522dd69f0b59d93b4d91690890b14a12a59648d470f) (br 85 (k 8 14 0x12f276a9a5f1332c5564a429824bd3f2768fa5e9f99c4be4a592d8852348931242a5492925c4a844a9064dad492a94e248d13a6838ad4a53349fb151f90cac9daa64eebe37a5e33a8fcad4f3ac24eba9fa6b3b4bc9dc8cce2144990aa10853888550a5450b34214976294e49ad4b214ea1304932d49541ce415e9ddcca6a6aacd4ca3959392ef2b99850b149d9ac893de26182a744c8975a7c1c54d448932254a3144ad3344d23629c462ce52a116c524c8950893212a6a25524cd2344d6ad7) (br 145 (k 7 13 0x43c629833935c539361464db155e508a75496a931794f58a5770a5a8b5928b59a8ae750c29e946a0850a8c65946cd304a91551a779bc0753ca348935d8a4a90f4ad525a9ec9581e4a19cd75353a86291e3da8d13878a344cb56ba940f61e1ecb5959ae2d4d72c8ea81) (br 151 (k 6 11 0x26695a26cb1969da72e33acd31525a9ec899c6a50bf998a720440ad4a9295c632d46958a338e2638c4b1fc718fe25daca5565d69f) (k 8 16 0x32c2bd1f4fd0fa98e332ceb0b638cecae32ceb4d42a4b52bcef060d344cea65a56879afa71f841cec9dc4d3334ccb22641baf1e1164dc4ce33accb10f5fd7d4ad673be26659d73bbb875a275321e3bd0fa9ddca99ae8791a4acd73d8fc3d88fd56a646953879af8fb5a4c719d632ca338e775f196519c6899bc4d5124998a27ab52a5c6958bf7594f5fd67898e34ed2b14313126eb182388c19cd649da66959d6a51464cd2565a5675cd6a612662ceca715eb19251c4859db8c6ba1eb3af626d5b32ea7130bfa9baf1e2b657936e34ac93bad1313984a66a08fa2269eb8d2b3ad6b3bc18cb49d2b197133ac71a567588111ab2a4c45a957d89ceeee304b3cec99a269db2c53cf665a76e32a6ebb583dccd5a9461477b10d524dd3f53b8c2a526a9cac4852671baebe9f))))))
(br 119
(br 95 (k 6 10 0x4ecaf24e56ab156a396e4fa5ea30934dccc528cd294b1a4aae2c6762ad5eeb0a5b2a762b43c94a56a8d2713090a15465790224ca1a76af568c526d9a2bd62c3) (k 8 15 0x3049f09f558a360b8c5593e4f5672c491aaa9da8e4ecea8793e8b28e3d9564fa77092de879d6a762abc89a8e9ca1e4f92110929c9d5093754d2357a7739277471470f1c657a7d8a56adc29a932141e52645a35650ea55ca79c92b26c8b5161ea1518a313c871e46927a90a242ad2390a14aca855e29a3a9219ca4aaf19950a922355e24ac545526a3589210854952653962a356857ec43298ab2d343513550aae57a77390816753b24f49aa98a55539b2a2a85057d6d193a8ca42ab53a4f4abaca771633b1124695aaf21582c30448ea4eab4448ea3b895aaa87a858aa319924b35508eeb16189b50c87cad23147575214d586eb5391b05923dd6a1a468dd244dced6e53d2526a4d65649d4943e469db0c9b1864f90ee346d5ecd))
(br 84
(br 90 (k 4 8 0x22a8fa76eb3ec932ace3) (br 96 (k 7 15 0x13d24a9ea2a8924640afa1683292a8945421469554f5152ecac5b53d4947aaacd42c4ca98d58a4640915ad0de49a46c2aba8d31a568b77d929956355d4a835f2a22abb8d1c6212b68a5147da670f2831f0faccaa325aa85bc3cd72672b54c9f5566b49045236925652f25e9da936715a5facf53a28a2c96fab694911b259e8bec94150d6ba524790f25fd156d428812247d17583aaa2b79) (k 8 19 0x56bec4eaad1b4fd1312f15e4592b21aa92f123578fbb1c868a11a3eac53d4be4a8a9c164442b128dde4b1a4e75a468dd270a57d472932f4ecabbd93d255452aa9ea2aa2c86ce12156d14a4a554d49515ae8a74956d4f54d5546b95a8dc86a615a58a7c9324a4292a8aadc4faae7e24c9d2c4a70f65593eaf958651f55d266228fa7d97449162b387a9eabb259ab2c498de9792e1626f578f60de4692a84a4ad725d56635554d4127214fcba2969a92b5c5928a556429fab56ed30852bc3789f35a3e4d4facb10ed335d1232d3b2be2a4cd2558851aa699aac9f2dc55d0b1334dee13f3313e41bac9b28cf716e43b4d4ebf)))
(br 144
(br 79 (k 7 17 0x2bdc68a8af4e9124689d2bc8956b0c085604e2e32c52b579ae38eae16ee34ae3ec51d6bf0af7196e99a56898eb6197ecd10a4088506929a7a1c9123cadca70beab1f695abd3a0af389124eb151a2752a18a468434d0d449625396694d4e5621128508957d155acb) (br 74 (k 7 12 0x189629895b9a65f94a2fd6a710af2058b9d13d58a8a19a5a9a7823346299aab99659d4857b14b5294e21963119a5a9a44e97e61148bf294f3390d32bcb20aa595543d2759632caf1b57e6696a2bc750aa1e93adab2ca52fccd44ab434912b6865f14b53348a2fccb506fa2ea2a85) (br 59 (k 5 8 0x314428b76299a9d10aad19ab5294619a6668d3a48cd27442ab5962de3e8b) (br 54 (k 5 8 0x4e45f9c4ad0fba296a4e66b1f55d4918a6695a85) (k 8 20 0x12f1a48d1266263e6590a294b556d4ca990a349977b18a6696b2b3121eb523a95b3f1a66197e5a8a53c8c32c462a34ad18aa52d4cd578d2274a52b4b52fccd428492b45d17e85a488335c42ab59628b475acb731256d4d6d0b556a733d4d63e8b0715269a10a9d1245d314b1ce8529e4690a4719c8c41a8ea8a90a2acbf29d8a6691f5a91a528855685f9ae932146299a6babc6b95acb1895b6a6b5a8e9aa7b1f458ec334c5658b52fcd2215894be3e17e669aeaf19a8526a2e8de3da46cb0d355c7d164510a498ad315968f8c335c2495a2e90b4932d1f4593c388ba2ad0238cf72fcd75a99a2ac8144838abcab29c813351a11a3e8d28f9973918a5ad356220466a147518b4f517550d740ad55a5913a5f98a5694a2dc931a4855242ad8a5b97e7b9aeaf1ae5f95e3d96ecb196a4b0c659ee69c8d1663)))))
(br 149 (br 79 (k 7 14 0x84a8ca7ab92f2123ecee1e9fa66cb1574cd9655c4c28d965aafc518abaf6b1a8d3f1830f2bd96c30a361bec2ad1f5f99af70af275823e9425894e5296a668aa93ac129ca12d4cd618b11ad8b47d7eeb) (br 64 (k 5 10 0x5398a55b2cfb3dc9d95697996bf3ac47c692352f2ad826697ed321e3797ec3) (br 59 (k 5 12 0x11b3043e94e9993b48d16cb3ecf715612a53a4c8d21cab6095e66b4ceb15ec3) (k 8 20 0xf729cbf0af669ae5fa7aac9ef4919a4e96a5094a334f72fe92310ae3d9565294d2756234cd72fd873514e5295a10e55b2d5e5896a25ecb44ca3608ab669f624c877b91b2ac8fb2c899362bccd1a4b155bdd7e033235825f8d25895e930d2589bc58c8d2f19a58aada654c7b4bd3b75a547d99689906518cb29ca3978ae9d8af3ecf735e463d8d72fc9994ecb55887a7ed72fd86450cb498f69da4632caf34cbf196d7618d332c65a4c7b28ebf4a93c5795a5396a0f69db2d9a7d9ee6b97e559a6126af34c872ac5ab5d861a6ad2c425f396755e2e90ac51ae56ad47591acd4a9642fcaf4994a34ed62fcde3d9569d8af3ecf7918af12d86182a703fa1cb165926af2ac55afc499626094257bdc569425898a60a66d73ec57bad2a631a628cd35f9d635ceb21d866d)))) (br 79 (br 137 (k 0 0 0x0) (br 164 (k 6 11 0x266cb0c12c527bc9428fbacf7186fb19a5a96e61b8ca8b0e579ee87aae438a2bad3335cf760875c9e9b35) (k 8 17 0xcd4bcf71c73d07dcf6faaceb48c8eb38e7a8aa549e97e5094f49466ab25fccd962a355182a6a4b0f4e5d67b8cd30dc635cf73acaca7acb146acb0df73519aa09ee978b1bad333ee9a8a8a3a72eb15965943331eefb9ae64998c628f339a86697f35759ae7b86bcd5f62bca724ace8e3352dc4aa6acb71e3c3eceb38d024e499d3515cc9154a85bccc71b0cbf1259dad6eb3dc61bee6b7b0bf759ee0b749ae6399865fbae7e2c4a327e51b149790ec371e1424a9accd967b849b0c7b8a161cd5f653462c553571d9c14666ab2cb9997e4ccaf61dae7b8bf5653d759594f4f77d84bcbf99a7acb2acf708b6287922d9666b8c6689d6588f6097eeb27692a1efb9fd741562d97e45ccd964bcb12dcb530ccd719ee32ce330cf77d84994aa3ab26b19aa11f4fb7582acbf99b2c5a96e66986e33dcaa8faeb3ee6b53))) (k 6 12 0x294b15545f9a52756e334b534822334b52c8b5164c210e595895561543391ae2dd3d28caf6597e7126e24cb721c792b84215c87b288a224a3c6562c1))))))))
(br 97
(br 139
(br 150 (k 8 20 0xa112144c87509828129a3890a609a477a7e0eaa12745269aa5214ad90b06b38b1bad5b9794f8997e09242a9447a7e57b344666675ab72f2b6ab9de34e9f132ff2a1d4b19a699a3691b349f9de791de57abf671d628ba12de672f1deafc4cbfe092cb118e4bd8359cd72fcb1998cd58d3316e62cbc872c5d64cd6f55c972325bb1e2635e468d84665e5fcccab92e63c4cac90e464c566bad2346c6b7f11611c6b285a6205d66b8e3514eb35cc623c81368af2fca2ccc5bc4c99a732377881295a26124297a4622dae5792e4cda616e52aecaf112588bed335e26102588714e54abb22caf9064fa5dc634cd72be361632dd3e9c976cd21c5b9de99cbc52c851b759dc578972bcc55b49b1773534eb2274a6a94852b6422cea7ded5b9786d3ad624d4b713c6b34d8efb) (br 164 (k 7 16 0x1d69f9f626a3ab045d95e3ea354d2949d2b4f22b4d7590ad2156d778bb58d554acad15a92a946090a81a28d350e7e58ceb2be36cd075d1557a78c12b67e38c633eceb22d1e22d5e1833355d4f10f4577ac431ae29595b6aa5b493d2a94165551d56eb5a68bb28f5b2ad1b569433bcad51d0b2115999a7e3ed434ae8aa7cbc699aebf) (br 171 (k 7 16 0x1365593e971a31b102538aca5cab156afa3cee0e2a12d4a54f8b6bb1215392ea785f9f88da4d7e2949954c91962ac92b46e6a7757b4c0b15397e49cac50a6cab6984193f87304ab27444d2b3bb4c419361dca5698663f0e26093a69226bdab6a196c69a4d76286c1af6bb56d530e24ecad5eef256a78a72aca52d4779a6a114a856688158bac4d5192bd9a24ce32ee2656c9faee42c7) (br 178 (k 8 21 0x538bf2f2269f3bc7156744cd12c54a4bcb144d6e46d3391a6bab135566729fa128adcc4550929545978ef4392f23cef58845b4cb525d3f46d7e89a4c2955948cb7bca6e44c79388899a2a548e9a43884a8b2f16a872c4bf44d26230a5978ef58925898c14e59a28b2f2c4bf44d2631079ac88a9335951468a965e4ccc734e266697e4d4a5588fcaa95a22cb531dae4d2b2a79de5145a926a59793324e263bc9f6697e5b0a2ade5e899626694a64585496469a9390f266b06b22c6bba12caa8a52919accbcb12fd13499a45156243ace6693325e5e34e2610f5959c4bcbd13499dc2ada67d8ef56cfba296a2acfb24d1563862a332f2c5d68dabc229a22aae2a8a590ea468d26d3456e1f675a7c672b5022fd134988da12a7d5515516fa28733424bcadb15516b2335135664685) (br 87 (k 6 11 0x5bd3f3449ca129f9268ab1c1ddf655a5644c9363b4c90bbc6264258bac2c5d61327769959264b17d98f8118e908b175a128aa7e14abb4af039d) (k 8 21 0x90b14ada56b55e4b3a4236d1425745ac94d90aceb49838528ab4df57114d3042dceb0a4c8ea4854a5ad74a1a6ea7cd490c5466ace89c946998e4ccc72d656759f625c9a96ec70ab3ee5eb7a66a79ded319a97a133f18a5aaaa8aa4aeb508eb31d331d68f19b3f08169a7e63cbc305d669bbcbf0a88a94e49b1d3f27e77926d316266bac46574cd24c24e54a6b14a6a3260ad45adb4676426697f3545475c946222c9731c49b4c63cacfb2668a8a59096266bac7e3ac44ddebfa5e5fcccaec25151d666a133f2688a9d74f4bc69bbd3f2fcb634cc74aceb3ec29b330db39486aa314b5556ba4cd3f9aa2a92a84d225c77a9e9fb4c4b9825a99aeb3b89331c77927333ac75c2463c853f2276d25e5fc548ac950b73))))))
(br 119 (k 7 13 0x19c516f655ab696ce423cf645ab46052143a8ebbcac27ca76683796e5053e8b1459cd6c9b51ccc9695ecd8af2ad5b5268e28b659c92152656d31323a93b9c88f4e54e4989329d4395b1ca094e27b6529458aff455694510aa2a6b65179b2a82af26b2d4ee732727a928af31ed651ca4a676b45856516a12bf162158b09e3da84934d8a2a84af5265644d5d4f6770f) (br 99 (k 7 14 0x1335bd0f21e93142bb11a3b885518a128d4e29cea43dc653539344ad5dd645656d1a6caa29454e64a9a96b3d2721c4934e54a29aa54e51211238a9539a28a54285d945a4a951a68842d148d1d45d912a5568af5ac84b7b2e116af5bc9dc3d262b53943dc62ee5bd3cbda7d0f5dc4c56d3338ece1346147942a194313d2b3a92b2ad1926d4e4b54323ca8a864d94656a8576cd) (k 8 17 0x28eaf34d0f14628ca14595e7d8aba4c77315ae21e99d640fa9d24cc5659f6a310f4cd96cd4f66a9f14728e6f23cd757d0fb38ad51d6f43ea6958bb49c5195ecb157578f29697699b8cd74f8712b539214da1464294e69d3c6f23c65dbc57a665d9469f3b9734b496db438a7242e65411ec5ba1e4f95ecb294969265ba92d345c842148b1c4b3a1ebc8fa9d1d53e378ee5796e5384ca8d1b4990f2ec46a4e8cb349396f13485c655d2d51466a4289ab43352147a9e57aec37a5a1d55f391575794eafcada626a49976aca8c9ac85f6d1))))
(br 107 (br 143 (k 2 3 0xbb5ad5b) (br 150 (k 7 19 0x1d6a2a669fa541a677588a531545a0a5f212673526a13226b28fb97a821dd624ca8a1d06e5d8ee57ade9f89c3da82978c469a26918ec3d8d34ce464f162349325911b44ceb3b86a1a496294b1ca8bb4bdf663176609b452a5e58aa499a2644e8215269198f68b11324dd6919f69f) (br 87 (k 7 16 0x46434e275d25f4924675a2669c85351a6a0adaa492f5068a162d32428496aa2d06aa2c48d9a91b3ae2a95095589824c8ec91a260d6d30b619aec9b4a93c8ca6a628b12935d4d52a590b1294694a932631454553f1b93f454a6848de4caa48d9d63acbb89a2c9f) (k 8 18 0xfe5fc6c2d69aaaa2b214fca69833306f2ad73759f69187f57d3f699dc27f8346cbf336c629b214553fa7869a7e75a4389714ad2434db695ba28542eceb34d4a55936469162248d5493e231354554560890d8d5d29f1b4fe9a928c448d5f5d973759f61dcbf698fcb1a668aab2a29349093f5d9412fe2a5b097aeceb26f061d6b14be2a3d840ade7f4fd2f698eb56cfb22697aec91a6c9e3149d2d4b2102198f67f16c614bc7325ebb304c61a72f2c4a2c8513368bb20cab0375d96a4e9ed154a846d25815493ea12de3acfe3ad16133b79fd8f4bc3dafda60ebafa667f5bcb2cbd7624aeb50c69aee7e93)))) (br 117 (k 7 14 0x25eb296296b1425562d33342bd2d5366e4b69e9aa4a5952d1950e2a54a8eed31a63da2aa0b1c58a6aa492a20ab2c12a6a0c244bcb196a92cdaa9d4556e6497025065aa498266d1c4ccfb979628983ed2689d9497a823b9f72d2bd8a18345543655242c7895954d4e5427dcb58e1631366aec284af379f6459328a9524996a1f72f44d822d4a75d85555b998c689cb447d259a9f) (k 8 17 0x33666bb2bc35ab69992655884d94a7cb4935dc4c588b2a5b6b1ed069c8a4d0d335d82c68ac59ecab1a2bb48c90c6d5e5955350447ea759163a1a672f8490958c4b51655a3739162ad25a3ba3699aed9a51d4f15a9c9572f0a197aec1dd76b5956af89b4c25e854b51f6691b84a26bf136a499a0eebb24e265795691a36ef153ac8bb2ae5e588d331d5b2ac96b02bb8996343889b1cc14da3646c9b139b293e5acab26ea75921c639a6268ee429271384b8c979766396314c8dd0c9312116c7f4a9a2548b1a54a91de8ad3121a7b1d5e05d8ff4f6998aaf46d0e2bd36fb)))))
private theorem closedC4 : ClosedState 0 238 (0x10000801004000000000000000000000000000, 0x4121c6509480400000000000000000000000) :=
  (br 124 closedC4_1 closedC4_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,true),(103,false),(118,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,true),(103,false),(118,false),(121,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,true),(103,false),(118,false),(121,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2.result
