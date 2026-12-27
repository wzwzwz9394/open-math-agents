import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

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
private theorem closedC1_1 : ClosedState 0 238 (0x2001104080000000000000000000000000, 0x101c600b400000000000000000000000000) :=
(br 101
(k 8 17 0x991674fca0a9f2b7b86120c6f3b90e5b85b94e4293251af4a927e629b09f21d4e29e6610f51a6d3225cd219c8343ce64ac9d2a4e543cfa265311852148c9c2ec6d3ea1a4f9327d94e439665b8224ba7da827d29c299461c896c7a4659a642647d55976730fa4f9329b2dd524d50d13b1acfaa90fa9f2cc8727e1ad1b2549f9aa56910d6a358858a627d152519762ecfb29cd32321cb75ec7416e53956e54e91210b951145d1cb651ca3ed353229ae52ed494acea5098a4ad1f49c72a8a2a8e54293d534ea81072a06faa68e42044ccf54d1f55220d3e50974a2a9b2312e5498ab75e85bb946d2cc5d16655a4623eab2fcba5baa491af63b0914e4f966394694749f2cd7a12b918799a92b13d02bd5191228c5441d4f86653902974c84f8ea288d2a728d221470d1e4ab20c1552e3aa368eaf49f2cc915092b244894bd62c3)
(br 94
(br 93 (br 132 (k 6 15 0x34323174a90a1268c29e8baa6a0422aa2309f4150fa2514251952408d4509543e99439536518fa34a3a4f94d1551d625511f5427529a8e84ab28ea1d4d21d5025351d50952a5) (k 8 23 0x21a8ca05352dc10752e52a6b2a86a6b4599845887294d519ae93b05b8cf459489a3aa2c459169e22e8204752c950e22e81a2090724ea41907f4ccf2250533c89238902e5a2811f1b45b684752e9b291454ce533513475434fa20e9784183a4a9e4a11c4190971a0f2148ba24a549b284691eaab29135352a5f6a50e210e8b286fb408713e9524dc43e52268eafb0623c9528b145948ea7d52cc47ba6e284a911b58b6a0aab1394713a9f66a1f48b3ed0e5e4a2a62b6ca44d92f330fa54d04a18cefb067348f254a2d4a1063b8e2a50e21a52a9b23c4d8f6a12a56f1d01968a2a882c0929464fa3aa62811a5361e4251d4694f897204771c4839462e8ee38a6d4a26c5d19c8f28c7d58894a94116a514a8148e5295d14750a594cd53d1291354a3aa6b2114a91c7542c3)) (br 84 (k 7 14 0x14628345534fb091352c4fa8496f1d1023e8e24790f6288f3155145a94294858e98a8793eb90ef3e84f86d1f4794e8789ba87331252127c1f54e328ef0f459cc5ca6a2e4255b8ba409ec99931427420da469f8a687ab2a473110210a473d28a52c652187887c8d5303e878b6734f89eacb094d5ca1cb3d2c422ca79ecd5652963a9b12e3993e3384b19c9f958b24851d87909474f6fb) (br 114 (k 7 15 0x29c61284b110647881539365893ec309b93a6a3e8a2a4f295294345d376184a54b5468aa530e321f44fc8cb7132a58e93747d194ac26c99409433d84a2c07d408e22648b1f56353cf32952a42538b7132a58e89b29cef4ac94a7737618a527aa6a04a184a8c286bba95814ed27948691665526e7a0bb3d848fa424d0aca2876594a963a85) (br 69 (k 7 12 0xc31368490e61c8c41d8643cd44da123e986810754753684adca18fa28883408ce1ac6713532a50c319c75958c32e5314245f94e95c9d1f4180f24c94e62a514a4c9425bc2452ae44dc9e1e594831d4849325cadc850a192c8319e523aa963a5ac671ed3e97) (k 8 16 0x11d424878b636a1c47a6258d314242864294a333f49d714196b145424ee41d5d274ce564ac41c9d574f8a10ca2aa94758eb0c8e9ec0fc531ec759593149d8d42571212938f72b41850ca519424b916e309733149e1e11e7520cb911a5cadc1d4d25ca963a9b0fa5390f1ef2b26293a0d3629c4aa6a7d13253a1cb78e8234753c9329f11b9ac752b205862465096e40d14408da509d4c58487d2629da9e20c979991d43c94cad3243d2b47612619e4751294d50d474753e847652629f4f20f28c84286a3a7d2291d2328ec3d326188e9f47530c92710794250624a564243a9f61e8152a8c4c94e0ee5c932c3528d63d85f506b2974751063aa953626c8f29c7b4091d109919e486a3a9912e6191d434fa8490f4ca9452a5684a8a87a054685)))))
(br 143
(br 88 (k 6 13 0x14ea0a6b45256bfc650f3ec22d4a4387d294a0e4d43a2a9687c741df754aca7d163aaea7a14f9fc766a8da929112972a56879224d5595055728d934a63b2726a3294a6989d8698ab9) (br 92 (k 6 10 0x152958bb55dde8bc754917695a8a515278ecd42831d515a693a36475770d28aa494a8bc249a8d242a1aa294b21) (k 8 18 0x12121ca149d09054a2cd39fa1214a84b4eae45e96939471d5c40d34794e8b25c478e27323283a0c77528951dc9d11a45a9d9a438a151b942528b72a7e7da430f0a2a2c7d3ed215281f48b25efb13e5ba2a941174552a849d9490d4f53556448535528d345083a56438ef4528b4f5293b29a0890a9ea5051ca571ae9f5352529ea43419d894a545d252a0a6ab6acaa2a966229522514b1a874f2835726afb52d0f8e8224a1b28a9aca94294a1a2ab29ec7612bb26a4d50d45d3221253a7d2145c775288ea56878ee55976a51470910252a4450d16875488ba950d4853d505714a53abf090d8d8d4ace543d9a26a4d6436366d8d1d4a2a42a0a4e49e6b2b2530f52829517486c6959cb355c5222928c945466caa0a9612c5)))
(br 80
(br 132 (k 5 9 0x1665bb12b2972992ec23691d9551a4a94c294a4ad3d2edca225531d) (br 144 (k 7 14 0x27a26cb95ba471d20416f3b20512c6af2a520e2062a9ecd44ce5687a3a30d765b92b4f677290fb4ad238e902948812366b9d0549725bc76e2c48d22dc69468cd4093552a538f0b32dd898e9020d25ba24811d5795288715428abb22b2abca3ab6abaa52148ea4f1594e040458debb29cb7a2a948d49c635555290a46b0e5349) (br 148 (k 7 13 0x23a4fa6c5152e8ea7628b2b47566a52568ea1e45d3ecd16651aac2571727d1d69a3627d2e51b0c9985b08b95943555de55d663532b9ad154a2ba9ab2ab291455254a566845254a58e86686d1f4d252bbc9a8a5128b636a7d86bb176b7) (br 138 (k 7 14 0xc321d6d2041764b946816191a7d2b23e96e991864c8d3450ea91132beae43966abec9c26c7d9388d4d5720ea9728c77916bb12e4c9475561828d865cd66fa28c22d764b946c3b8ac45f6c25ba4612babdc68a2c34f4ad3d50c4dd4b4f6e258e85919a9452569ecd4b7b4891d0c618c39f94647977571878f2e272e042a4e5a19f6aad96b31d) (k 8 16 0x257515c440ae3651322a8215554a3a94545d2772d349fa1e5bafa16e891a426a578d2c68ab68a52dd455f6d25c4226e345b2853e76a5df4b71652c61a548b772a5745b08b90a9a29cb2316972a1aa5a684a94a11aa521dcab16347290a3954aaa934d8b1adab4aaa9d43950d5892b4cceb811523ad96b31d2caa8959588e5a6d244fd66958bb2ddca114e554cf493a461161e946b1958a52553e2548da9458aca815d9bd1b4ea4cd6352d1b5cc39562d0912b2d5c9eacac993d8dda5452d3911123aad23ef43890f7aba365a53d99ae6b29655a5ca66b7a276b10ba4a94b65a2d8428b5758b4255e7a39545b2d663b35)))))
(br 66
(br 164 (k 6 10 0x23521434952a4b92caa29721d49f3961a4352ba0846d0faad94b28a2549734198a42a54546191a4a8aaa56b32ac69946c33954b29) (br 171 (k 7 16 0x8ed65515153d0991a5ca95a2e7794640895a3ae552ca45848bd054552923214549e9295150d253210e5949a4815291d4853d455222052a25284b95452050d4c809b594cafa558df1d23a8d2045e5658ea1a90aa2a513d8ed05523349b24284a953ab306f2a5a11668695359153238e91d42521528308ea9ec7459a0e82b90a712ec319aab28e52c5) (br 185 (k 6 17 0x4c50daca6486a96b4a8a98a946197e52ca44c5454a54b1d01315e4a2a952ab31d4a5155c5095062e475de212a50acccd7b43e529ea828aa12b3315ca236b4d0551565454561b65) (k 8 18 0x18662a0430cb943531aca64a2a4298a945997e6194b2905d54955514549ca891d52952c7498a1a6242e92b312e46913f45c8d2e552c292a72a1b590a92e67a848b9436b25654561a63238e8b4933aca8b1d4255103ed671d27d0f2e552a2cc54a2470d21b1b4f531a0859b35454c51d1caa522e448a1b954ac321ea2b16536510d5150221a9fd65322628dd0515b289ba8a87a37654c521528a930cb9145bc912a5286a2a7e5667a2e33d426462a663658e825566cd29452cec52aac2351729d9a988fa93b16538f081263652caa2a668228a8da574128b31165aac252121aa2d654a0bac522499274b2adaa5948a51e489244992fc4c8565322291a5654b6559aa63b81))))
(br 157
(br 52
(k 8 16 0x2c5291195891a948958e886ac51d236fa6f093ac4b98aa9a86a12a0a623149d2644cb352730e522ccc32e51b590e5454bf4e9224a855ca5416285da1a8c93a9b34cc32fa8ca454d58a0422d097284cd45459f69912aab66842666939ee69b9458a529f9ca90c3d3a11d465ca90a6ccd42576b716e599623148911947666848b62ce428b668628eacd3c8599ca7326690a2da614950e8a2da672943d1b4c51913372c749489a3ac857625284a3357119729195dccca4a5272a330f21e5048b95a1a72a53214e82ca1daea57315342766281254e55151947422475a6c8522a5)
(br 161
(k 0 0 0x0)
(br 38
(k 7 14 0xab1f72116e58c5c2ed4a9398620d2b45c344c93a6d1765593aef25677a0ee5176438bf23cab698e623d46a90b721c8d22c8f0ce47a454a23c8d2e4c534ccd5582959a8b43c911e5321323ec744cd072fd2b10c875d91b19ce54acbb59a9459976912e55210f4ae62a0a1a8c9753948f43642a514b29234992c53a77)
(br 31
(k 7 15 0xb14a45d916519a6999866f132a08a33a9764f51958a5359051c7451b0c9b588ab669760ceb1314bb5497335152519565d9628108b1cc87a74bb314994d88791a9b1a6bf314a32ac4ca759a54972b725212a94974751221cac44bbe84d99a6197299504752ec5ca1ab14a6b22ac2554948936b12ec2fcb32ee3a4daa4b99a8b32ac66aeca91f4b11769b4250215659b345f1769b2e56e77)
(br 24 (k 7 14 0x15622d4a629122dd2a5cb341c5365593e2949f4491e2949b4a8a514a8966972bb10f528bb4d89959972a90fa588ea4c90f4a48da570d4854a485729d04ea051d2659a849865cb4c27d1743477156e522d4a2951d2dd521f54d25686a4294a94754e841adca31f45fa94ab274a94c8549469b49c49d1746e1a7da3aa5588b12657213c5da0d865b) (br 17 (k 8 13 0x669731d4a461976949194a562812528e8f749d62258b14a4bb7d0bf2e532a09765053d46562336535909123d624c93f54976669733513a4798a2eca31cd625c952b70c341cfb4f89f86a2e26cfb41d5243d07465452ad0920e5321d1620d3741dcaa51067d88b9de83ccc83d8c1d51e3da0f4b458bf1ca48accab30e362a4ab334b92fdee46d5757d4f3dc33a36372ce959f73f23d2969852a2c4893a5c984b9a66699f48ec244f922294452ad9a5cb0d7616e58bed7f2ecbf1672b4de1e77) (br 10 (k 8 18 0x83a5e9b3ecb723c7b2acbb19a548ce3790e4f91e7d88daa4cd358f6559765313e4396e478f623d767d9cc2957e2f8e54d91e5750935a36a30530ed7356d7e2fcbe959f6d32364588b2ada6519ca5db0c5b843e668b16eab8bf99aecfb2985c97e275573319817576ef59c8f22a94c1c5dcdc5599afb3984e91e489cc39c6c236813954a46d226699c8e92252a2c528babb59847a0e8b1624893e6694abb6185bcdc4cafc46a5258a3ab33ec30eaebf8668d44f33cada677) (br 59 (br 164 (k 5 8 0x1414d4a2a1e90922a522ab105d9e49d52902619a729) (br 178 (k 6 11 0x474bfade9f9674dd07bd96c699ee5dd5c418ce699522cd077285293b295d8a90ea94a963b332528ca5e8ad14a6a3a27ca92fcb32ed4a9122ebd92ab8aba72a7f0f) (k 8 15 0x1414a43a97658a535916294a3a3adf41bd1a27159588ea4b145a096294a0434e3a72a1e5dadc2e51d264f2478899f97694cd426e5341cb75d8bb459638d89923dee4ae1ea51314553223475266822e515588cd4c4c39488f12b7d19a54976b78e848891645454663ab1314a2ae66a1f46716c5c8f499966a90ce4cb349d0fb998b68b08b3391e4ca44549cb0f52e742fb55515318ea522ee82a68e543cbb5b94d4a5024648690d3ac75295287ba6669972a9244116550f54a4893354972bb9a91d4a54d2537d1ca87976b72128ca62be91924562224b18e92b474e594a944c4f247a7e5d8893154a94cd773d52522c6fa138960bb72a8a62d05292c5025150f4cd1546529ac8c52c4a92e56e504e548499a430d51519474b1233591ca8eca54b81))) (br 178 (k 5 10 0x26c45a949d23c3a8ca4e94abf0a35f91aa92ec434e522d4a4cb0c8c8ef94b144363a97a36b9) (k 8 16 0x4a423d323aa535923a94df4271624c92c4656251652811074ddca5dadc4c9525ccd43ee42485354762e27e1a1865cc850d45886a6b7f45d5241dcaa5146699863bcfb4ae7e47509314e5456aa28c832dc9d478b11525bc7576186b1234993349d9484fa6735575171798ea62a91170d20ee552e74a0a52236fa4a54d408b12a4b95b848915395914663ab1314b99a85da1e8eaa48120ee5528a2d048ac75295348ea537d176b71525c91e9f97694cd48690f4755243d0241dcaa5dcf542fe8b9bd1558a524c84e25862d04994a494ac5024353d51499c55192ff29ac84d9329d23cc52c4a92e56e4c50911b86a1298d04b15642c5524588a908eb1d4a441a6e83b954b8126aa0890a1aa0a742521a75282aca8a84b15355454a455622c47927472a965349))))))))))
(br 81
(k 0 0 0x0)
(br 59
(br 178
(k 6 15 0x13741e52cd26e35a367792e1bc61244a93ed771d1333bd178ea2ab91de7dc242e62e4ddca2edde59b0c46c4fd4baaac7172469bc3d4aa2923a0a7a9aa1a8a8a29caa530e5349)
(br 185 (k 7 15 0x4bca08a531652a6a8a9acc53d24515434516624d62ab90d35885dc554d489724cd5152c9152b0ca0ae248e9b0921a21eb3166e525c8312e52aacd30fa4392252a1ebb2de3a21ad343c308fa7daec19d4a4093a48acc1f652c56691d4f48ecd49ac557214aa0accb931612334959f69b93e9712e2a3294754a4759a48972bb22e959724fb4d8757) (br 192 (k 7 15 0x99a950f626629eab248e1286d35712ba9ea1a90d04a2a2ab10e55293b291155353212b90a8a9ba134d529214dd234368251515588409124cb34a54546cd766999aa5d16522c491162991ca4b922a51caaa88952aa63b57) (br 199 (k 7 15 0x9fa969b92ba2adab4ac21bcb79ec74a2a2ea5915998bb30cfb9bd642ec8306b46d62d314aa7accb78e98a2255112e69ac499236c5619711fcab515721d430cfb529a65396e89314accf55166cd44fd4b8e94f8da2e18691d3d459092345e1341052aecb3668d38eca44c682b88a59a856587155890714a8dcc65349) (br 206 (k 7 17 0x1a641afa91ac4ab2ccb716e3ed764b922a53144b829ca49712f1d5291a29521489a625cd34c8972458ac3274838a55369ebbafaaaada4de3a4a5374be8aa08acc7551535458c91d5064286b349b94586a428aae4515558e9195569aa0c24489724a54a6355514b4d515514d51509d52ca66212254af227579246b2a55042dd4a814561349) (br 213 (k 7 13 0x1195542ed66539334d88f26e1b4f2aaa78a7aed3355586ef10953c875992e2cd2f4d8b793e5ca669734d8653d5d5dcac61a5648ca2a9a99cae3a8aa12fb123a7ac6a2c1c1fd6634d3f46cf7a790e4b8b67d84faccfb3995d23afb5dcdc1fcfb4cc8b94a42488a92acbb14abf989155c8a28fab11e4912e47291e45922a5618acd5545455715361349) (br 220 (k 7 15 0x4a5352e4589225c88f2454ac328297a9a8aa8a9acc44ad1b5154b091798ca42948a5133ac91b9194ab116252acc69ade3a26d0f12a4889994cfb52aec5bb144093a48acd9a295494f5453153528b210bb8ea8b155c945525414f423479539665d8895297262cd425c7123d4a5898b2914a62973212364b97715618a528a9ec749ed061357) (br 164 (k 7 13 0x266e55d91729435352442523aaa2bb29a1d6aa9d29a9a9e4aaa9aa2a6aa8aa54a48cc49aa8a262c4d3559435454d54a45562b9086d656d0b5451f5623c858c554d485222c5722ec8b39425c8b949e49152b0c5e68aaa9554f51b48e82b8872c8e9b09) (k 8 19 0x1329494aa0b3494a824a515bbb0c61d3d588722887a2a4cd295564aa329085ccd555536e22568294c748e90fa58973092b4542430cb32e59a3c9ca3f8a522484b1461ac4b94b89b25c9f2944754a4f92e89254528a525d12cd2e576176699665bc75092e552159528ea4cb353a3125214a3facc9734cab2ecb78e82ed12a52449d2659a31235a36b32acbb5c895c5c2ed4a62962e50a523d76ef2cd8626e9ea56b330cd384934253455045d8eb212450d5298a4e83535dacae253efab1adaaaca494a6e97d153d50452a83214359a5ca12122b12dc3ed4a48aec5d966cd22a52ae63a69)))))))))
(k 8 22 0x4854139545434921e85d98d9898d24d75852bb6d094b1d1434d63a2831ae84b551763d26e5b8b793b965227d0f53d45395411ca12c250db29653bce529a98c850d3a8458f23faccbb0ac5d9cab7242988ce4f97e8f4ea945949a39652136b32ad3a8d072a424d1d45fa0f6552a4428aaa9ca93ca50d1d54a9514a61a2a8481373187a95094e9ca2aaa6a953d45522c509d1d54a62acaa2a1a09d1d69a86a954590a7a8aae4396524cca745e4e5568214ae534cbb619455ca7a4881f6b23ab0c2dceab94a62ab1)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x2001104000000000000000000000000000, 0x101c600b480000000000000000000000000) :=
(br 97
(br 119
(br 129
(k 7 19 0x5356554453633375254528f4129b3d296cfaaf3b0a5514b156633330394c199ac75761c37b7f3f21d7713e5dcdca7a8b478ccd4396cab6a8ab89599bc244f5335451951535a3947b18a3cd5225dcc499a7e60a6256cbd5509dad45ed169aa4aaa55682505599e93751e6a1468715c672465c9574798cac6288d224468ba45b14b5116812866a1765196a45d354a2d4bb28c5297656aea6722e8321)
(br 93 (br 94 (k 7 20 0xc391e569da5ecdae67da6e99a12932ac52a0c4768e1bb2ebbace2acae9b96583a3c23a77abace83a629b12946526418fa4d91d4c52f4a51e6715a3e96a5594a24d4623b5719d367f11d4793652942a70178f2349f49b304fe2d45d478a1144591c5269f) (br 73 (k 7 12 0x5262a8cac5654744251952a6a58a3b4d121528a4945621463b5f12152a6a588ad27cb9284e52c4a58ecec4850d4ad51143159a897946ab9dcc3aae674dd07528a52e4a18e9d441c7599c2b14ca35289b28ca12dd9a62881112a55694129444b948b58ca495a7619cb78e8a294828d127720c651b47f245623f) (br 80 (k 7 17 0x2b3452dc8159444936575453eb32a490245a94546aa750ea31956be8b7204ad2aa7594acb150b2d3d4352551564ea409562ad954cca35165297851a672995cd4204ab8ac349a93f1028b94c8509165184ce14a40e1cf20b53b0b63a923651867e45a131d) (k 8 24 0x1352954169d1d1194ae6aa09628ed3458dc48ed7c296422c63a8a94427ea0aa2a6a8a3aa3a72a248120c9b5288f26d5a26d63291464faac2a8f29104191628d6240a94c131440ab6528482e4c13a90255cd5298aa1a08b1f4752054b2924643492328688c9d48ad24ab9aa528e8fc294a74491e488a52c6924d2829aa2a27ea52b652053a94c53487e56ca693650811574dac4913b96c1cb194c5212e54a2ac72a7ea59496219c33a0c731e49122c8f10637aaebba0e9b14a5c96a48936318e69f11e4593eab3b83ea7c9123c2ac8b1f4815291e2e53e48936770a85594a4d916771169f1069badc460d29b0d21e53645a943791e45aac52a6a8ca528ea7c6213655922b14747e0733b8de33916a52449a2d51d2e4b12b4ab13e84a44b73b)))) (br 117 (k 7 12 0x1375545ea928bcc422c91306669b89fd1ca3a7c9191c344993e2955a26a86d8d712b67642c6425e935f451a856224e6a42c54534a35292213f3b51d5528e6b21145609464584193e8b28eaa9fca427eadb2932334a3ab8a2a42ad9d8fa55c3acec90a4d4a28d6227f3727f0d50850c25294c57b1d) (br 81 (k 8 24 0x1314d409d195147f49ccc98a6a51d3741c45b76930b65bc4c9b999dc26a4c9623d09d4530666a1256908429fd453066749262aea1aa1a568e92b848478b65f99c4751944d2ba39dc8ea5291a9d0799af45ba6e4293146453a6e98ca5135e9292b49150d2ca588e4d9f651c4dccd134adca13c5f19c1f26c73d5840c873252d21ba933b193d4d515a88c89d45298aa8ca486848993c88cd348aa435f0de199f69b96e75047c3abe9ba64728f32949899a871d2132b23b130935296262983290a540c84624d4272dc6f2869b93713e56931f84f14a3a9025ba24992441fc2b3ed371bf0e1bcfb2796e9326899e6cfb4dc99a3a89a4239551949dcb64a5214252ba4884c752b2b4915084a54a4c9027713d53d338ea52a741d0a26ea3c75354cc8eca51314f2d4ee08ebfe1d3e1acad7b57) (br 69 (k 8 21 0x45c5fd9d5f16f4b2462f97f544c14ae0e4dd432de966729652d0a3b83bd2e92370935b87289a56ade979f20e1299b89da92e55572eafd2d7f2dc8711d4294249d9d073387713f491be4c49afea7a2ea594f5dcee7f0b9abe939990720e7727c8750e1c4790e1dd8724d6e2de0f7b121a49422dd7f9d83fa8a72a4cc129ab8a52a298349284729833b99dbc5b9438b88bb4f07126b79990f630478ee89184b15096e41d772aa8e8b660ade762d521246933f) (k 8 21 0x90a6ab526e912ca294b93963a396528516a48d242b52b6092b5aaf4142a714e49adcb36683953252adc6f5a987424e54fd22608b52442a89b2e4b32b5ca4896a8505748c7745d73728b5188aa162b5336a23ca4c5a9234926e919175a8f2bd304fe0e5b2a1442a44c1123494ec6097ebd1b8932cc3b90a245265e9fc861ca8f1bcb3122a72dc122a52fcb32e4b5428471dd26a48b55e9fc9e29c9317cb71bc4a50a5e8cd2d4913b9174dd267f2d8a7314ad24c3150624dca9595ab51295296656856d9c4353244a6a58d44755a9fc791314854a46ae22ce6a8e8851d4493fa443fb04cf33))))))
(br 131 (k 8 14 0x2fc8f22e8691e9092f22c8fb9a84851298b95558cbb86929294b950643492529aad248a322948d86d943b942499354662f5709f9485a94aa6a8a9f2ee7e8c9152ed554644f9268b9a9334d49f0bb9ac54a4a825266b1b13f1926b2786852b1ea1253499085da949320427d2e55545429464fc9f5dc845da8f350bf4fe3693c357aeb13f545765192618b2955c27d5d5090a49aaea550493cd64216a52cfc50d2b4bd762d67f214ec50e4295a8c27d2b4b94660c9c9592790cd57a1a7218b92927f3524d212c494a566993e9dc5e2afb) (br 139 (br 129 (k 7 13 0x5545355d3156552a8349062d254aa08294ea4fa5cb52b57a56c4896a75d8d33a68a7839264bdbfa7c528c25aab555aecc44bdbb2b71baa9553382cf1636a4467bf93717b0e6ff6568434d7b489165ab153ea3cd456a8e53ec6a5a7e9daae9988f157bfa7c5fe9e64d7f6351e6a11f4f52d3726b3f4ed3372c64a3a76998aa843d3e8f4d28f3598a8228e5ab12c55e69321) (k 8 15 0x13e9122a62ad4c1334a4aae479267f0feb709aa865bc8549a7ade95a5e142c7a3ca49fc9f4be4e4a53151e7e97142abb16595494ee6e62efe26ea714ee60ad216922452150919aba9e9e3589328448d2448ced577d8a4bed734182154a568ad3b9429f09f3b942b78987f55d274ce564bc56a1a528c64f9176516252d245696252ced7ed321a8c95f27d0d4653f5989f2dc9723d0d4652fad8a12f44f95a50a3c4b95a4f919539dc4face9e1492f4fe46e9e524bd9fa9c5ba3d2f11e97a5e6eeb)) (br 95 (k 8 18 0xa8c352121a90d24bfaaaa7ab698a933f23a86d9447676a49499f9474766b372ca9acbc56a3a94852d55472b51d9385593e8b9f89f2b65ebd1325189fa369986a4223aa712b1d49f93a8d7a2649103fa5cd24c926bd5a886aa28da649311b3fa4562cb0a51473b868a50d248932568ae6287f3b4f921434ee4350a2773f5250db292b4352151d26d30675dec6698f2a2aa29f93553419d2f5ea82ac8b5a6d54bd96b6316a6294b2b0813166a52a4452ab64e32d3f2aa2253e5454595c9cb19355153f95cbe1a13fa0a64a52f45297b27848b594a4889fa97314ed274be6b5526b6342452ae25e962ad8d9715344f8a55695995cdc4ed77b8ac695cd49aaca197375c53e5693595b1ab1d3e322965252b49e9aa514a25e5e49af57125ea7a32b8cd64303) (k 8 15 0x1dd492b48f4f916142b7a7c8b9f84750948d19ab9dd3b72cdc86917134844551915ab34be6eeb12f729314ee4259bec4c89f484993f826e992cc9729e7e7f4cdca629621293f92e4db95215ab2c2853b478d641a264ed57243490b1296929db949d942b37d89b13ec527e86a64a12c42650d4d48f26dca90ad59655cb34ddd60ef4913ea11824b946bd09b8691d23ac15e91d51d661324891acd0f2bd102c1728cd2444c8f2449227f2f43fb053ecb242554ada4ae65eaaeeb242486929aa1a429ca2929f1dc85396e61dce5abb4ca6aaaa2932394a5515624c57a2f4995667a516822f55529e2f663471b148ad2abd8ce59a94d556122ab355044b95a4faf6430353a5727)))))
(br 94
(br 101
(br 137 (k 6 17 0x1f5ca3aa3aa0aa64a58f5be569f93f39547102a396e499531d4ae422669da7f1d2ed2127eb7cae1a2d63284bdc2de5284a63271195da1aa3cbc9f24e53d3f1f) (k 8 18 0x25286bdca70ce3badcbf03f94e47a4c674fdee8f93e5b97e1dc24cfe9f91ef727c95c7c14c77a2adaa6a630f15242afcfa1f4e51fc85304d217c9723d3f47d0f2dce71d13d8e9ca26414660a06628e92f9193149a9c14e3ea06628ea5e1e14eaec3c994f96b14e3fa5f3520497102a324d7e43d1d395272645aa5d6e28695a4c4ca04b74d50d13fb5818d331eec681c7a6a4996f1d23a5bc9dee9b21e7b97e1744ac7b4ba6e9389b4fc3c4f65693a3af72fed6254399fc751656251d87afad08a6b964ea72eaa4a9aae93da292a476caf7106bf40826c7d53a6e1cca73b8fe9591d1cd2f0f1369f21c95ada8eaa6f72fd262925268a72a3a4fa570f918696242aa04408da3c82a1288b45314145c68b2bb5c475348aa43a3a25c753c8fe95264292a29a589508a22c893926e543d324aad42e88a368aa5aaa56f09))
(br 125
(br 93 (k 8 21 0x4d282c508b24cf221e7932825d46a58ce299e4b53e85393e12d6e794a89727cb329c7d26c8b1cc872484b906459267912a69092299f54216e5f47c51bbd0f4090f0f233a7e7296a9f3bca1adce3290ef47e533551d370b7948ea4a44d1d4d212645a4765134a25143d155023895219c8727ca7242b748d373109f23dee2523ed147326c58ecabda9e3c8e63eccdde4a5311ef21879454c54b8fc7416f2947d2f778a2a6ea1ca5237ba7e28eb0bbe622829fa86f723e98a66b790c4ca192f8fa6e23e4ad9447ecaa8d153d1474153662999314fd334dc9896b1f3de263dd1f918bed153123f413953d958ef4dd1f48d3d26e91a3ee51de4393e8fcae3b09) (k 7 21 0x6092e51a6a9b1368793eadc74458f25192e8e952a513f130f251952b9226aec242671d4b94660a125aa6255c50c5524e3a91a533352c94c3c51a7a9aa12f709b1a4878ea629d92f8499c5ca126d0a352972439e44ce3a9da12e52d48ea7a98aa4c15b8872e4a514a94acd4e12e56add56ef))
(br 123
(br 95 (k 7 11 0x424a50ea309625ca6c4dacc3aa6a2148123a87a654a23a93902a58483e90a992dc8ea05361de95c753d4844ae3a93c2572a323a93a125684ba4cb75ca2c4da124750f27c7b40cab5289b22d72a90e23489499586a6e7658c7d4ad47939274ae12b5) (k 8 22 0x4bc75130978eae48ec2445a824664611691aa2e551e6a97a4286877ca517137219d84fa6d072950d9388f3bc60a1a7788b4b88b51a6c4594ea58e84b916519531d23b4727c54ab6260c297282a32a425ca99ea271d4357245d1348d2727b1d84adc7d1074b90e4d8a31747b3b9292533548d2f4850d53a8206e5f4fd0f27d1610e71144695a85a8a553d6d3eca53d15d53d4394a373528647c867626c2549726c8723e9e7d29e9ba568b26a90a7a91a6ea78e8c796f4f054d3e4277abb4154428a5bca69f5752d4750c3ea8623e433b4fd3713e9f9df2b13f596832308b5456d94ae25748ba6aca1534d5956b192429bc340ea52d04fa53d171d89816b4d9bc65135041713c8c2a0d44c5a2a7b2b21e4ad43a2acb2313f9ba329e93d95c7612bb))
(br 129 (k 7 15 0xa54351b4ecb926698c244363e97a4253d1f8b84c62f0f3bd66eb2625ca1227e32569774de562953b2e61e0a74f8a54855b1f097cd4a5aa95b2703aa06629ec3dd6bf1214354e4c50d17d4668a9895146e82b2a9a9ec253b12e53a6ca2aca86ae69ea6a98badde242eb22e1ebb) (br 117 (br 95 (k 8 20 0x21e5326c1863633a122aa0c632cc258ba16253a130f475025c8e2474fa4f875569328b1624b89a2b8c253aaa3a8a7629b4849163a98a1294756ea288a62a6a41a2d4e790ad43d163189922cab4189726ca5599fc1d54a2e9025993e15a8145a142e4faae9023c88ea04b7458812dd4e47426c346129d324dcef47612a313322eca4d44fc36a228b094ce7a43c296cb1d2688ea644193e8ec247d2b840954b2914855396220d8aa90d23584b4a4949c53d3a9624a494d549f5c5479a92714b1f86a12b5) (br 91 (k 8 19 0x17514e54ad4baaa2136a89d4a95ad3499aab650c54fd338b89f89d745a92ab88b33bd3118b378781dcefa4a6f0f4c4c53a8aea9c6121e9fad57616a45932a521e4fdb45a8f24ccc6ab2915391a4e3bd3f16a4ccbd270772ce9277c3e53452ca3a98a16abb94d0493834a6250ad6533d1073bd174fd2faaa46b1a8e4a52f5dcd44fc8b8393e1d5472b4a98b81fc458fe732a4a353b12b8d3c3154753d0c12aa71fc934592eb31371787a5f210a2c4d499789f4c5de4bcef879374c4b58b84fc4d17aea7b0927e22ceab892748d214f9770d22e0bb569094cd559ecdd279f89bcfd5b50c9bb793e42459c851787909504a72668793284a5c25612a32a5df1d) (k 8 17 0x2ceaba2e2f877a3aaa3f92e425178e95aef10e4b95b0705d63cea58a6a3be469f1064d84bd0412e7d94a1b4f07725e2698a5e25d3794ccc9d8959b92e99a629791f4c62709226b57790e12a18c7c7d4fd2f43cd1b170917c9fa5f1326d3e15d90a6a7d4cc99a7eb526a9ba670d83aec4fa9e246a3cfc8eca4a58f9475549f4a4ad47497779472b49f8392927f2112a4b9065190e3d93f1f23f371434f65298a128693d4754750d094c61e27e3eef2529989f90c1d7693a9c990fe0fea7a5e2e2ca949631728d3e12149e8e8712c5d2629e96a93173a3943be8bea125acf4a3d3c772594a4f4b51dd26a71469f8784f8a75dca5094348795b1b26294c4c539354b8814290951c75deb3))) (br 95 (k 6 13 0xa521d1b2523aa7a408c2589729b136b326a504812654a2945f8491b4ad72465292371d4ad0d4da8d3b2661f49b1fc4d29cc5518a355aa41fc8da8c7d21cb324e6286a761a612b5) (br 93 (k 8 18 0x5955103ca94a95388323c93254592a56a309191d49b3ecc43e872aa21e5514fc99b94fb455043968aa752ca50d0b74d88ca1a9b5a88a23cfa434c33b1572dc1ba5e662a54e14e4fdada151c934d4fa25c0e5a7ca44da2adabaad29aa627d0fa4510254d04349423ca9d4b1d28aa88ca9caa51cca8a627d9981caa8a94fa5b86f294c6ba4cd1f4c51d4a68229aa0a3a869f48a55d0751c97262b7308b2cc57d5048fc356b132324bd3b4c4b49894bd37b98caa1b0a56c7cc295b0f142506a23098b2b0a9b2aa319a28c55e55159423f796346953d654de8b8928b710d254d06ba4cd3126f1943e9a4dc08e791eca1206f24a850de4c24fecb450c254d063a136811e4b51a67b09) (k 7 16 0x12387ad444cea9714a4d9722849b514a5256124c8875a83aa6c872e5093089b21cb95392962a8c5a81d612b9519432e61e12e5ac3d0e1430f4da4c43e3a9da268482dc938ea2e86ae49b10249c25134b89ba623098b0909b35a6443a9d46137314353b1328b9430944d6a4c4a72268dc2582b312e2b4a35baac7d))))))))
(br 88
(br 101 (k 7 18 0x8dbdc455ef2f4a51943cb727c265525989117e519365bad448936a716f3386a8294c9c7ba3e5b860a77271a641cfc60947534f87ba6e93a3e4f94f3521e951cc7ba6c5f93e39937532dd5227ef754c9f43cb75981f49b99a76f726653cdc9f13553a67272dd1f86859d3c4cafd1f23e9f95c742feb7cac4fd2aa2c742d65715465297b9155052993a5e4fa3f13) (br 105 (k 8 18 0x72aab592ba538b93aee345544b8df4394a51d542b99264ce761ca60ab7274bd23a4d3449a3ea285997ea59d93b47e2675d04b095a9595343486bdd2745eae1fee6498b721d454ad3f49c95a9eafa7ef79d886a8a9fa573b5f8abaff3f49d2b50416f174aeead2a94e5256c9d163f1d24e9597f3d276488911d572555d65154a0778ba4f570e569545aba84a7a667dad33b0b764e7e93aff1f8eabb35029e8b1f24d4a17ea59d8934ed1f8e8a12cd3b47c8bb962617e89a7cb3475d7290871f48ba6a8eae486bad42226b717297bdc49afe7626e8397eeb10d3a91a2ee6ad68a7cd4bf57f2ac4ae693150932fe3a4763e17e62c7cb37594f2dc9faaf1717eb9cce7689c645ca768b94555d1f28aa793a7b03) (k 8 19 0x21eb74d90e559673b47c558b1cd4b54351d349174bd0f498bb21aa78fbac22cbb8e85dc652924c459531d126a52e6764a515a484f9672909d369162671943d2f4a51d778b75488354d3e295673b16350e1a4a51d4343f64d734fc7dd6bf09ac65d6938a52e42e3199ba7aa0a7699877a1c9f2ec974de6a97bad275fc0c5b91d44c3eaecef2ae760bb3bca32ae769ba4a062e48ba668da4e2963a4766a26d1d2e62a94cec4a51524d365cd248da33035fbdc2ed363ea7a77bec2dd1f75887a8eeb24475a4c77598eb5f9f67ba061035f9665b90347e1eeb8cb14a1)))
(br 82
(br 91 (br 80 (k 6 10 0xfb23b1716147e3a9aa42e514e8bc342ec792254e23b297d91d226129f07529951b092183a543de9e568e6b3) (br 59 (k 7 23 0xde84aec8b28c5da6a526428cbad0726e86a7606f4493a4aaec99a266b1ec37a6c1e5768326e8b24294a8c4e96a459479d176459478f2661ecbba990651e04879763d90645dcc28d1394a8aa0a6a86a1298d95de838bb43c43a8e3ecd1fc28c5a9474975a3ebf08b668cd2a5769391efb) (k 8 19 0x2ca289094d4ea1d4e594875a629f3953ad32ec75a6a7d976c520e479d65f89d1d4832eda613ad3315f608977a2c9d3eceb2cc23cea599124eb4cb52e4254717791944d06839d669936bb13a5db145aafcd23dd074dc8f2fcd33ec2547123c9b3a8d64493a5a9722549d2249b5d8bb628b55f9a4463ac4596a692743ad0f4593a5aa24b91d669aec519524e912bf13134b14622a4e5116a497e69a1a4089d2fcd3599ca6926cec434e52044f9ca849fc4fb1a8687244d1458d3539653210a3252329e4991a52a254a32343920c8f4087f15cbb2b48f08323c8d948eaa74f8a723b29459524e96c8b916328bb274a72e69e8395a4a5123126a8688f2b4712e5ca2ed524d6998a4357e16a8b28cc52e5df1f))) (k 7 12 0xa3906c52d4b91f63ee0ebb0de1dc5b14f036294f25ca727bdcb32429aa52a383bca445cd4a0cc5091265ca5ca75d966ef2ce4391f40d4e47e8e40e5e838a94ec772ec5da4c8da3295c0ca37792921a8b885549df3b24c90a2e4d6362eecca8d7f95c0deebf083b94a95c92b62814e3ea74ac872a5133dd760fe9f91ef74ed66d3))
(br 79
(br 85 (k 7 16 0x19af794a3a81aec107a990651ced4926dee3dd1781a3ebf1424a453aa686c748ed15356096a1fd662ab352657241ca096a53b357621ca99674741ca75fbac275666098ab39314a62695894a6a47b048ea52bb10260a2684b163e2529d91e489d689c7e5e176629dc8f22684932b310e84a9deed30a15d9463ba76fb08ea2684b4c8725c4890e84a8c4391e84c0e3ecb) (k 8 18 0x41a125ca273b2df1f0932cd9b0f1169713d27489112776697249a92a30a72d536849720b57796689a4d9af70a366a125c93b4d5eec5077c4e5219aef9aa3abb07b8f7424b945a0e76599464750926d263ba3ebf146598a72d48b498b39d85aa7659a266947493285825fbac50872c7454a66122cc27e994266e8b97e2533745f02b991345eca772765b1324ed0d45e3a1fc892ee6a11653a2ee51cb354be531f14e849169366834d245f9673b13244a849375b4c47535265721ee93916c14d97669bec4b9a65d8b38787924cc5274895392344c44cfe2d9063c93ad32269743d321669947549848bb4d952cb))
(br 76 (br 91 (k 8 19 0x87a4c8b4ec3b9270d0279cca325c83998ad7591d465314a61e25289a8d3f25c5dd270f26c9aa5e5553594bac3992e419a6ae4cc930ee4491d4a52641c3c49bae7652c8ea530f4fc8b8fbbc75a3f0710f4cc9722e3a9aa62fb07789e9b22cab2d89a26a4a84a3696aef13177a868bc3c7f49bdc4759a44cfb1f73b22a9aa5e21d2aa125e930cd4aa6a5cc7e2e1cc8727422e97ca494cd63e34a762529ac7d2f49b349e93b47e3a9a83aa853b8aae5ca3ad521579f89e479dca159b4c458da20d6a4e8ab759a6519525985a946ef41c519ef35434b334d2621a59946eb24c59b4cee8fafc2a63a13f8ca2a91a4e49d23a0a9a8eb942a5ca5f254b38482747f93b951d2cd0e4743688a4fc4f54ca654c5e27b294d51d3b894d758d615755c56d4f44a67ea98ef1d2d2a2cd632e51ca4fe3b0d6684fe1e7bb955343536cb) (k 7 17 0x21a244b94588db34b92b60626d5223b1f2a50375afc4a50a8aa6aef2ccb52844b8f741d7245d66d33ec0fd5f51c668d23e936a3cbc3351326dca19ae54249b245024251b819527f14724cfe9795c72902548ee6f19a1d4e6970e5474936693aa714234a3dee0ef032a57ecb)) (br 73 (k 8 15 0x4a51d3eccb2264788d1ca9aa43291f6af91f1d65966152cb4ada6f71a6598b5479ee7dc5c51cbb305d67d8b969c1c102459671d4a5357bafc5ca524e8a3976eb2e5092fd8aef08b3eccb46483629ca39447d9a4d9d7212347523e97a473d1d6469730d22e3acc68215520c694a9825ab34aa976eb2e4668e67593672a366a32cbf3bc5f898ccd1722ca7778e5698a72d596cd0c5779971318a539425a8b5316aab1982698b55dbae5210647976b7a1ef711e484bb87bac44d291e51a2548b25ca34089522d120ea7928d722b622a8a4aa04b956bbc47945435358fb4c1757244840b34b956afc879525fb2e3ab7) (br 70 (k 8 23 0x5691ed3334c11d7073ec455726098af70917b9f6b326a2c95a489665ca3aef0a7077205036690e899fd2f23deecb2125c9a622d0f0c14d89b729725693a1f95245bdc66c1c4db14a321e304b92b49d2a4cd7b946fb21e8e95aeb0b320cd2d318a4d9d855e6e93a9283b4cfb3bc43c7522dd67db14ee19aa30e566a125cb4d071172ad9a5ca5243bee3e23a77c5484a54e50d372d347d93677cd49aa1eb950826ca772a4225ca72ad66cd119455ca44d6686a74a12a596b7) (br 142 (k 8 19 0x10d0950811a5ca2e92a86a842837d10250d65474d45d72b04849363eaa596569720fe2791ecb598cd28447ced76f70a147d4e47c8fa9da61fc6f4edee7dc5ca094e4ec691ddee8f8a965afc428ea5c8d2ef0f256912549720a36095a5cbdc77aec8907ba6cab28c4d669125f972609d676304d203a90294a559a3997256952d32fc51bbe3e0ea4abdceb12a1d4f7254fe3dd1e53d854f67e8f95ad33bd42184451fc810752cc958490e4da84892a596b7) (br 148 (k 8 16 0xef1969b2fc69942598f76597ecd2aa3bd76eb0c131416a691e49d4a89d3bb2d3606977cec1d52a8b9ca569df1f2fcf70538de759aa1e1a5ca20d66cb1759a0d3304b534d253b21e59a8409dab9dcc14edde90942bb75adc599f63dd967797e4d8bb758cb334196694ab14c10754a9de891e44591f77869c9dca9d083699de5998287a84ad5ba1c284a76597e2ccbf1665fa3ecb66877a4250aedd6304772b4a1314cb19669c9c305364a9a66598a56cc456c4c778564a3998deef45cee8391741e3e5f9ee2549d65b344ec97254cd3493b5d8ea06f62aecee50bad6e81) (k 8 19 0x54add9656c4c658d32713b47c4ab2d6ecd292a68ea5690a2de8aeb2ba3351328cef2deaaa2cc4939d62dd9a2de633d12b48dee8b97e778955144eb94274a926dca59b2d6f090896685bb353a5491f45cef8994575c3445dd67b9de608b96997e2e4b531495224c1b88c125489a09312fd96304ef26d420756092a54baca12442eca17ba3e8397ecd408892846094266a04722ed5520c952d4a93346997e50ae48a34cf73bcc12fc2559a609528119a5fb2ca216a60bac4896a50b34b92e8953349b244778bb3ecf73bccb2fc2a2847275348cb284c10d3aa875a39cb270bb1dccb47c3a9a52a12eef3dccb5a982cd072a1ad350ae44ecea524a93053b5dbad6f35)))))))))))
private theorem closedC1 : ClosedState 0 238 (0x2001104000000000000000000000000000, 0x101c600b400000000000000000000000000) :=
  (br 103 closedC1_1 closedC1_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x402003004000000000000000000000000000, 0x101c4109400400000000000000000000000) :=
(br 103
(br 91 (k 8 23 0x2855747c16c7732877b697625eae69cec7b8b68f8a32cd4234c47aecee2548b17ea92d50a2ed96870d14d53fac946588b3a5ace21d5928cb18fa7b271465dac634ce332cb520cbb28d0e230ee50868ad4bb658b4588b6132308f2a51d4b12265a1f90a658dc2145b549425a8ea58877112852854a410fb345525096a2a445ad4d14c8ea43521588d14b45b284771ca90a154a4b11f2148f90a5d115525096a588ea1a27ba43290ee42aa48952954519766997c908b5728a9284fb598a92eda2434e5484b33454a691a21dca72155214ee51dca934521529cc4b4b1294a15d90a28495518e54ba6c86859cec775cd5717f1f28552434a94bae4264a53b8348f2bc9733b17669c7e1a9089b20d434b51f72966cd) (br 154 (k 8 15 0x29c2d712d8ac2712543ba444d0b58c9726117254d44908a2b087de241cd84e2890b0d64bf3cad20d4a15c8b2448b523eb92485aa245ac645a99ab9389d4b4a322e492ce8b91a866ae56938a3422ba1605314842e51226aa28adc552cc93d0c226b6a44a7b7117239146325d571b48a5254a12e4b50f28c9733d1d515544464b9b2b42a8e74254b92d6ca294b5a8a2b75ac9745193e27ca53457e5399653d33545155488aa069e934549dca132d66465030c42fcb618c7c5492acb05d184894399a52a856a2d49116a48a7cd12cc52a2c22e069b9f68ab4d7299) (br 82 (k 7 18 0x48acccd2e423ee5435215897259a9c47d4372a068c93786a42b54ac5a94e2569ba96a9664952569ba770d1665ab97124ad573dca749f3e4dd434eee68d8b3aa695aa5991470d98d3c277374ad437293786a42c312b4b92bcf8e540d0d485863345f976a925521989378dccc1fcb543a422cd464a87f20c9b28d7e244a3285862d48b5cb44959a286a42fb) (br 172 (br 46 (k 7 15 0x12122a4a962669420a531285665c93f40ce54856b7924e22ccc9cab52a90db9895a7e2aaaaa952d152550d98d3c818da958b11963e962b572a4286b0c27ee24a92b54931818b130dca90ccc95a1a90bec489465f976548aaaa8ea50875395754a97249c9ea1d372e56ad1) (k 8 15 0x2e49e89a94a2ab88ea6916a3999a5c94e4d8842d0d1395619ea524b62a2ea5ab442ca8468ae4ea390a93494454a325c8591e4b946450d846a484fb434729524add4392d492394b55544846a75a6ac45a99a5c8a9255a25e4d13ed332667da5d3110a68aaa4a9ca5aa2b5f30ebc9a2999f7b3d6895152792e4b52676314e5f454fbc78d161c5493669dccabb0c99a2a7da5ee216a2d606592066d0652c6078530ab310a3296aa911f9fa629b92b505454c5ef0d1865896a2867e94b94aab4472991665d9426693d4556a28572284b9254ea19a692e4a21524593651accb92d45c9673125d326f)) (k 7 20 0x262a8aa5c966569225192e493e0d651728cdc466ca45492e5094e5996a285722fcb3669a4b0a52388b9334d2451525c9445497294a345a92e508a24a946750cd5a89b2d5667d8d15ca6442a82b8a52224b9465413a8a254521464bcb92ccad25ca33a127abab3ab0a33712ea2a27d245523ca325cac48f9965f9625096a668b542ca4bb7d)))))
(br 123
(br 101 (k 8 18 0xa953ce521a508868ca992c48f28552728932c4995ccad5a9764b8e55ba6cb3126349125089329c815483fa04632cc428da9a87f5a8ca2153526a2aa92b5324690d2547529a4cad51558a44166992248d1cb29608694d4811514550facad640a6a9923552112935a8aca532b4dd0d589f49ea6295889aacbb2ddca4c48d2c4bb81850a64b15661a59b347296b95893dac4f54e6e26e93a7e599fc434b34c67e4f17efe4fd734dcd34ed1e2aa98a772b15681ae65da6eb3135559765bb969e87) (br 105 (k 6 12 0x9e90d4d4b747d3c81a5ab98bba5b33c5a76ad903a78b99e91752d4f56e32bf15a28ca71ad825c82fcb5034ec81d3d7f2b0bf95866d95572853b868cd2fe6b37) (br 95 (k 8 15 0x3272b57ca5a1f370a79db319f84cd5249cc62e46caaa9a5369f33266b4cfd4b51449cde1a2e2c28ee4acfe7a9ad94a78a8d054f3b6564ad613b53d4c533909696266a1322c8f254de454b52b9099a0a9f8986cec556a690a762975b5567e152589f55519aa8ace561b4955e52116ea8aa6621672b4fd359b8a2aa32b4d6332d02f9373329a52ceeceb99674fca6ddd3b9589faee9dcaeaa27ca5ad9354ec48a04b12969e29e99d9449a6a392cb8d68429495b2de499d442ed4a56972ed9892b57d354b5532a6a7ccd4b8c89b16749ae4afdfc264771b57240bb49f2acb19373f2d6a6d3e7b03) (k 7 17 0x1194dd6c8ca62b9a774f1528bc4c27e86a56872e49b2be9fa1e931342dd26879a6ae21a9f9269ba1c4d10a692e4e1b28265295a9468744c7d2e54225c9f81acc43626a7886a57170a51e4b945e06ab96f4f12d94973410d2204a194972b559b3445d4f598b553e2653c50a9f3744d8253aec8f))))
(br 135
(br 95 (k 8 16 0x296b4cdd3550d3d48416a449daa99f93f4cd43153318b89f2cc98a871749d94d126a3452198a864d632169ba9828dcd5539bcec4d4774f5194f89b96f3f50d19548609529f2dcc368a42cb1539aaa2a2a9aad9979d99d605b90a99fa6a99a9a9dd94a5a778d6849da9b7910e4bada4cd4f519893b2fe5ccc68629c875346193249d9e7b0305ba64b527e9ea6eed29d534f81f506659765acfd9350d5354849ad4ed4d56661c971a79fa8aa9a7b6765c626b298aa2a2dde0627b674dca71753366a40a64ed27ea894ea52dda31f) (br 101 (k 6 12 0x2d4970a76096a4b89ec316a5095a9113e5b92e3e8e6489c2950775d96656a666193224c4fd32d12cc4cb944ccd56e166e54bb3427e7eb11f69f979344ada77299ea6321) (br 97 (k 7 12 0x27cd15ed214fc4a53d46533267437293738c9ed3d434c67e9093f9da149b94e71935989f62dcb129ceb5991614f373ed318b8fb4c6422b24c99b35295a2a127a2b2a752d1927aaaccd3fb3a7659e621855654d5391f3d4c69f03) (k 8 17 0x52a9c539429f13b285464eca148552b71469da0648ae4528b73494e81ad4818429428b9da7f2c50e11f76a1d2e27d722d4fa21c932c47d53868acc83142a71265650a25ca350a6c3448159959645752c5366927aa587551ae56ec122e16a519da3fa7da24b9175bbac9ba865ba3e40c4d2dca1539f613f4a53d4c4a74de3e4849550a769f2768f942b76894abb1425396a594a147ca334582e30b5599374c51f27ad1b2abc8d64996a8b962b34f898a7d177593245cb339432a4cb2e04599f6a1cec72c7c394d19ba9e419664848524ca9cedf6a19594a63f571f649a62395358fe656e2cc2862e51a7dc6cd))))
(br 139
(br 95 (k 8 19 0x4dd2b50c2a4959fa962b6a1cfc7958cb94b9194c5a61664acc5298d93f58c9734d1b263954cc9fa668ddfc69a36b949899cfd6352c98b4d1b12e3fa26933bd949fac2aaabea6a668d861cccacb12bc95294b4cbb52d1b9bae6ad9c65ad63262a2ccd5b52cbb8c8afab6a9ac65dcfd4b898a9ad6afccd31555872ce572d0418d64996d936ac1dd27632c6b5a86c9aee7e625432a6ca8ee5b2d6a1aedab64cfe67d632ed8d9699358c64ec73f1639fd3da71f12165459d524a94f9ad9456e7ea79d4a7bb662091b1aea90a6731a18a9ac6acab65aaab3f4d5435046a5939fd14c6a8b2d59e3f03) (br 83 (k 7 17 0x34caf8b7244b92ecb338c56b444294281b0eb25845c98652d651fc185d952598ed609a359ba88524d0347ece7924e9b8fe37a9e47a3e4b5271fc8fa5a1c5a8b338cbb608b723ebb69a5440d825c91e1dca140d86b128721) (br 75 (k 7 18 0x561a4589e5295bd9a219165ca3693a06b30b14a566eb04db367e55cb908b4495ab1ae6cd8fadc4d8224792e70a56c4d432ccfb26d9abb23c8993fab89bdbd8f1dd5f2268f2633f9685f2268f50a06c326e4aebe515554ad5358d5740e3e0d6ddc7c839fa42d3) (k 8 16 0x284a5a265095b38e5aab957262adcb4e327cfc2c4cd2e5a65dc7c938cd2ddd681866bad0359898d95571667dcb51f40d767193355cbb49ceb1d68540d866ec4f16290bec8fa0da69f1c60fb96a3ecd5b97219a9f47c89c84fb2cd762acb72558216f1f53d2b699bc30f4b9b966334a9ad9c655d732869e0ced38f89bace7da9e624718faed3340c60e3e419f695b4d274f9dc0ef1353d1f26cfb5d8348f294962cd46566718999d65d9dc8540d8620cc33ada62ec8f858c7da65a9165d90aa52b6a19f659957a789fb4c8b2ee3ecd0ad304a189966eb0fb4c4b396b0d6e7f09b44d2d2cd57177439f84dcdd1920ce3b79271a6855cc69a869e22e3e304cd26ea59d693a06b30ee81aec3b9423ad0a81b0cd338d3e8725a4fe3e8188517649d6ea140d868f))))
(br 95 (br 143 (k 8 17 0xbbb4c56e6aeb0772dc5e541baa86b5a5cb6226b55a54f218b524726282910e13895ab55a5765dd4f698b3e0d5156ca8a6eaddad4375cfc9aaa6b5a1aa1977327671a668ade7f6326e4de1a5b93e5393fb3aa6594ed2a5432566a2eca33ad6634e57450b7b4d632cea667ca0d14eb9fa572d29e2a33f50d2b4c4a7ac6a1e1ca9e9ca1b0f974385a50e3bcfd63516ce545672878710e75bb4769f4439d74128abb9d6b54b83f9d651d45454b54f03) (br 167 (k 6 11 0xc6a98d39fc356727cb326a8d8bb34e7f3b5cc4f5311527f162bb9fb2c28ab4a1ece5a47f515333b899cc6ef03) (k 8 17 0x44d5b50d330aec793e4c55546ceb25b4312e75c4d2b439693395b22695a1cef872869ea261fcd3958aacad431db134b92b4c59738d434f4ce345314cd3d38d2b3bddc3aefe4b4933f99630c7f3ae267188544c89ceccb38e1a32c9325d533acb9a18d112e69b2e7ab723619b0d2a48dacc9f966a5d4c61e6a4cda293b2854cfca70bb226a6304912eceb9fb44ac95335266c3aaa59a7f2b969455a486d2d1b9d8ad8ce2d856219695d9a73f27e5dd144d9873365cdc95a5a5b876c34a92cc51a4d2b4ec95a7f2d9ba076f296345d6346369999625c9ebac4ba369316a5692a548892a576cb1595a55195a86186eb4ce6221da75ad4b9ec0c2ed554ce6295cee7f67226ad9692e656a1a7a2570332c932573bb3876a6697bb92b28a99ddc8d977673b92b196969d73f25a65ccc9fd149fc6e6f5f))) (br 143 (br 83 (k 6 12 0xb113228c869a2eb1f4e160acc28d82b914628cfe5c9274594ab70874f4956095a51aec2e67a5192a588a32c4a55b93d5db4c488fa40c72a067f2ed0e40d62cb) (br 75 (k 6 13 0x294a91f63796a4c8b59f916e508938e7e5d91669c3443a266589abec8b66acc21cb9599565d8993ec7d244a96594a758b90b9224ad5b956719d6991d68b16e5d9c6b5668ed3eda69f) (k 8 15 0x334b9345662cd76659a7570aba7e96b44fb5d9c6699dc69aae17671c4e7f37051b44c12e4b1598b12b4a9658cb1cab169c9c5d93e26eb568916518bbcdc832ac5595abb106599562acb727077689ca86966a30e52533f24e9ddbca32ee828b0abcfda21a299163291e5ca2548d5a66a86b4d9a28c66947572ed6d0bb1fd450c4a14a8d16694658b4d4a19a60ada8b55c66a7a58b4c29f354deaeb1a4e98a8d72b71034dc833ed6630e9b966d122cb53ed7616cab13216cab60922729fd6340c189abcdd51689f6bb659c62cc730aba98d1cdc0ed66659bcab9f9fca0a7e1fcb5ccadeb1982b6a2c345f6658eebb16698a8d6e8724e6585d8fed15b8b728da68f))) (br 159 (k 7 15 0x3aca9aeca934c224e36094a569525c90d394b36695769a144349f2cd9a5c9525d933689a6930d1ab8c334702254b152d5769a8408a56926cd3f9ca30c9b4b8a12c4894a576224b15494f21ca969b2ca9ab656529aba8a759592a6672d0b32866e718d34dca965a5a4f4a1a7a7727) (k 8 16 0x2ccb3b0cd313eafb2c34ccb72aa69acdc9bd54658a8ab303196e54d67b4f1429699690b8c6192daf8d340cde32cb52e4c31ecb34f8589a6cba7cac27d864d5964ad82fb075dfe7ab38599967dcf53eb787295259b2ca11977b1615099735a7aa6554b50a170450eb5994f8ee49d4b46d6649d45d18ab99759585454b5292b28d88fa5aea9edc71ee510a214a132c32e66d12cd3e47d9c9e889684a5d94ed0b9a5cf4a5ebd3e11e9319b2d286de52d574b6fe52d45a7cd423d263ba765099634d6f53ca7d2eae29aa132e6653d31506370d0cb939523349b9689b9992ddf94bd78eb14275a774bbf933a7d4e6eb7))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x402001004001000000000000000000000000, 0x2101c6109420400000000000000000000000) :=
(br 161
(k 8 17 0x23f3f05d9f8b730e5a5096f57e762dc5cb863e4268ec70bf254cd284b13071f9fc5c15a5ad95863484497284b0d423463e7091f58c3c63aa686ae65653d18e54a1ab72aced508c796a76a38854fd7e2cd3b3453587855b1cd1435358fbac38c973861e5d8b113575aad7e43e2e28e98d6589424a59469eb844d63e8baad8f0311ea78a11431711f2d5b8a38f93f256a127f2d27f572caabc5c47a6abfd1d030abe6d8728a5ad2d2343a26285d71f6382a6939fa8ea7a2f652a2a5972a9c7c8bc0c5ccb57edb0fe4b8a3a1ac74794eafa9e52e2e27650b0cb72eca93449db1e1efb)
(br 166
(br 114 (k 6 13 0x12758d4b28d6ee31c71713755d3b61c3cbb14e28d0d5b896b0df655b1c549261d54296b6c5b8fb44d0d4ad264a49ea4eca9dbdc30ce3879ee95a2f03) (br 90 (k 7 14 0x12b2a68ba7e26f191b73dcc93134d9461917759b636d172d88a3acd3571694647be667a9584093399625599888b03119aba07ad4eca10626cb9d6d66e95b222e5599edc430cdb448aba64a1a891958c3438c9b21d6e5f9b6d1) (br 58 (k 6 10 0x12b12b8c8db34663032067da3357322aca62b8cb45ba8f3b19998ae224c6f28eab2dcdb2327da070a852aecc98542e545c4d19e97130a68e2581585699b8db40cd18ca6365) (br 104 (k 0 0 0x0) (br 42 (k 5 12 0x2e24255940d192870b3d1c22ea25514a4c2e545fa1e466ae4a57350a7745) (k 8 17 0x5c551564ac92b54d8454c6496b02ab8d250e1450561c4ad28c8fb0d25a565194b71a264694493f28559333415c5199e8899f72d286526848198e9fd1d2313fa59194fdee465315f99a54c40cfe7ab718e4f54f9fa2e86b0c989f686a7ee105d384819b838a32812367a7d9694661adbb28b493d8ce65815853126270aa416e454c8d22a5c230ce118919564b22b2849c51940e1448d2b46557cca62a0b030de288ce645a67a98aa47b9b70d26e96dc4b8b02acb1a4667a94e174a0c74fd6e6d9c2a9282b0a9e8ca269e941464b385ca88bc64996056d4c426632988d389424425199ea62c0acb99103ad0db45d0384a32c4ab3850db9e889c29c298aa444b0281a7b71276b2aa2c0ae2c2a630dba8ace34894a44648d385b675aa446471e09f6c2a04c6912b2aa371232b496928581d0c368a85))))))
(br 181
(br 171 (k 8 17 0x256ad92b8193756dd67db1cad9f651499594754d5ee939138bb4cbb2dea7875cde7ea3a4e879374356744d8e27b6756d4f434a7c4dee8f9f6b70a731ca375895a4d037b9f61f659bdcc745da6879174ad4545576e110f47d2d7590f818b77b87da4c8bc0da6b118e4b9374aede3fb3ea793720cb353d2b9fa8e9394b3ec61d0952c8343959424ea4b5c2594e594a7e3e21d09505592264b4eb7126ea79738fa27295b92b4fd1f4362e0a3479765b8d71f3ee1edb038499c796e8f29c7f1b69f2564fdbd5f9ba9ea3a064ad2d40e4e1b67dcdd1940e1ec3) (k 7 12 0x2fe4797eafbdcb743d1727a4c62e5150d455c228b3748c86ccc54a1b314f50a2629eaa5853450d4d4d36524e8babe878a29cb894249ed670226a98e2459d539ba629ed6509b2a84b793eafa9e5f92b2fd4f36d0d93a2e26a61a973148d3349e1f031c25f9715b8fb17f4b56d538babea888bbee4f2d))
(br 186
(br 171 (k 8 19 0x162ab1da58b4c43b06b89c2db2ec2a49569986819b64ec89966d330d034fc5c69977371a66da2f2706899aab8f8b32152b4341d4956554158953435c276c7da69b90d29eb0a5686b4d038b9f65d875a5b273ed3f4dd86a7086a1423da24f9d48f92642a55a66191321b3749dd645db6b71238fa6e2acb789895a2e86a15352c29e9d4956993d4348bc4d2b22e9b6d88523d3b57c6dc7df62feb7d6d2b4645467aaca569ac7c2e4d18fac34145e06c727ab395b47d37758b696f1f2d33d6d93b7dc3c9ea7e36e6e86a6a4fe5631ce125686a7adb1416567a86add0a156c72ec8bb6cb72c49a2ace12c4b736cbb2d92b4f56d5849ecd50d348b71f686b4c86aee761773d1772b434c736e06f7) (k 7 11 0x2133d4c452d0f4267a86a623dceb2971726a729f70fb9a4c728e54d572254e51db35b4895346128cceca3ade4fabea78b15f8b3cf54f4364e4c54f565198793152d278bc0c2dd3ebfade4c57e3ee2eaf92b3ee4f2d))
(br 191
(br 171 (k 8 16 0x93bacfb252db30e4991e51a969393512ab723da68192d51d41759f71f1d647d4f4ad1369a067dc5c2ca3347d3b66b1f49c4a9631769885254c345e0615659a0686c7d2745dd6a727a1a33d5a8b53a93db288badd2a4f42cd1f9ea97352b365255a626e69c4c9bab68fa968f0b72866ea5a6db6226c347ced2acdb7d9671199eaa2a5a6b1f4ae06c7058acdd65b91f6d9f70f1269f93eaf9f627d35559132cd5b53ccaa533d434fb5b93753d5b4f4fb435b630a85695654d5a61174a56e70a14554545b962e5126db34c9a2b6a7a1a7dadcdb2d83f93e9aaace12b6a7a1a7dadc9e9f686b6cd334935252db1b6ed27a869f6b7508c736e06f7) (k 7 12 0x11510f2862a729279adcc5ce2ac29a4285cac2a149aa1a9ba9e99ade53d274d6a243d5b5655149d944fabea78b15f93551d4f4364e4d54f4c61e8bc0cb295143e6a72cec2fcb144e669da6a1d7531cb4b9baa24de4f2d))
(br 196 (k 8 18 0x1374c49ba629aa56931da9a9ca26f450f733495a2cd55143531b291757d0fb9a845c52ba28e37294f9a91743d86515c33b076cd485596624d63295c0ca59135cc6d9524ad2d3b57d599b8a8cacfb93cb429c8f698c77b9f65d886a9dd614f585138ba7ed331c869f68cbdc86a26eb5b8d33dcfb22e5bd0f28dd67b9f6b74983ed6ef740c5bd6e87a3eeb04aa26d15bb4d323dc89a1243b4c8ca3e89bad3e26eada062adf6c7206bb12b584d12b70a3aaca3dd4b9ab4ca5a6e3cadab0ab65196786a26eb76863bad0f2eca5a26d311963a2e81a5631cfa69966f73edc24dd134ad2745c729a295bec31cd19bbac1ae6a95c0d8609b508d659926969f73726ea7a4e8bcac2de6ea7a8e8bc4c0eaed424d14fa2e5b92b639594a6db1f1ee8b8a270c35b757) (br 201 (k 8 17 0x297171b68b9ca7dc3cf728e4f5357ba2e93d944561e2bf591cb69427022133d4c50db2a844ae8ab2895da5199a9cb3b17e506ce71a6286a570315f54c9f2fe2e2fd6f5dd675b92b93cb444d276d8b16997623ed330cdb3ee2e36c9ba1a899f6769b68f1fc9ba7c4adb73f57c136d244d173edb62cdc31f6388bc7c68c4cb9966b091f9ea1adb26cb7a2e8fbec8993eeb5b87596eadacd3747cad8ea5c5698fb6c9dbee1e2beab2ccb2b4c86b6c61e567d8c79ba4c8a8ea72aca4d2dab8ad2a0a1ab0aca9a9a45596e5dcec7d91e769763ed6e3ed0d6da8495c0def57) (br 206 (br 171 (k 8 17 0x26ad340cbb252eb09569986819b647cbb25689b4cc340d3f1723236e3f3f23e7dc9d37068b4cb38fa3295a6e2aced939767d92b3ed374fd86a723e86a325162625b3749d0d14644c7db66191f7d8464ed2ecd39bcfc9f5bd2775adc95836ced12ab24aa3c7f08f44db69f9babe4a476ab4d14652b8f95b8b89544c21d3689a56db9fb1c7596e54e6e4d45acddb67dc3c10ec7559c253cfb435b6505454a56e27f19177372c29bae65d95b133ec9fcad2631c59b84ed2c486a9edb252b72ed351f985253651d42c9031516e58b949a2ace12c4db2eca79f6adadcb65cc895855b53cfb4ad0d4d4d24ad454a5374d54227ce12c4bb21ab79d92b36e06f7) (k 7 19 0x29e87c0d3b2852d09bd2d634cd6f57ce33ad7e53a9e4dd5f638509265dd953b40dee3ed31878db6b581134e1939eca594b29c9f57e2e5fa9e24d352849aced037b93738cfb4c61e93a3c479374c50d44d42c098f2fd3743d26514e54d676465132fd3149e5ab71596054239498c3d263960618e5b97e84cde5aa3)) (br 211 (k 8 14 0x4252717284cf5514c4b292b4368a729339a8a9594d11d4e526cec5c67a86a622a4d14d67669352348724493226a992a5a11a6d284a849594e9397ea796753d31879318bc0c5f8b72c4bf36d358babe4de4f2d2066da7e7d8fe27d1e36c1773f9bbacfb5b8a7ade4e1daa3a6aab1da9ab4cbb212db16d465a65d9f6b78f8b994691c7ca9a1a3367e95b4c559a65dc0cfb30c8fa1a959f7175395b23f3d36cadabe8fada9ebed2b1454b5419fade8ba3f130db3ee3ec7adf676389ba3eeb13d614b78f93da7ac29bb6cfb878ab4a4ada26869f6b738494b6cb4a1294a8489a1a7da569bcec95c0def57) (br 171 (br 123 (k 8 19 0x119425291373ed0d6d8fb5d9133ed6e69e042ee267d96f9592bcf90fb9a8e56ee49b9f7652123e88f55843aacb9639673edc23ed3d435b659d5b53ca7c4cfb4356e8513e479c2435b63ed0d5b8b31fcab34cb38eac7226869f6b7498c4434c75594f44cfb4356e709b621b1329d371a69fadf2b3ed263f21a8aaca3a8db72844e52b734ced384db42934699563ed6e6d8ab31cdb2dd265b26a6555f3b4e125270b6cbb9e8a966535b0965394855161a6917645d296d93e4c8750eadb2edda2533d3ed0d5ba845d96eb68a0ae61b3b2e69594f5cd2b5d92b639b703) (k 8 15 0xb4ae634509c2951b6a1adb13d2b5193a91258aac70926154754d5da58b4c68aec2cca9255a661a06435b62ccbb23ed330d034fc5c69976759f6af89ea1b272ee9e9ba7e4d4b1334e11564d494a5562d3232688e169accfb2ee3ea711f9f91f9a88cc7ea647e1a939135862e23e8749c9eca5176d91726e9eb6d86265474ecab25b1747df61194f5292ee6f3f27c9bdbd4749dd6b713d52e6e4f6b658d238f8b789868cdd1927e59a6b3d5850d27b5b26a4acaca2c4da60feb7a8e8bc4c8bc7cb395a9ea1a425178fa3c285294fe6e95a7a86a6db61d53b2ad1751c3a9329da2e8f1575f16e5cc7df61699eaa291a6aa0ab71f14b48e3f674ad1781b1c2d33da789fb2b3db389ed9d5b26a68cdd1f75893212b69c294c7c2d31fc18a124cc1ae71f54e533d6d8accdd3d4edf70f)) (k 8 15 0x4dc9ea6249d947696270cec7b94e55a8487a9f0324f2d22ec292ab89ca868f757d372e7171c68c9f698c3d2622e752e234b6c7ba2eed2ad422550d34498a325ccd6764d4b29473de6a72cf54f26b3124f0d818b93944ee2efb2fd2796a3c8ca6e98a7a4c72e14bb2c5cf71658ba7cbf1d6ad9f70f4997122e93c788ca136522e55d64b1c089ac3d6f1314f6b284d945962eb8e3cb4a12ac9578150872ae53526a72da4a7a1f194267622e9f5bcbf49e5ab70fb879ee23c7bafd5f53d3743c7293676938e50992aeb284d944c91254b5284e054229e5fa1e66cd4953960616e5fcde5aa3)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x20000402001004000080000000000000000000000, 0x2101c6109421400000000000000000000000) :=
(br 143
(k 7 11 0x11715a458ca5aad6a0b1c2eeaeb7a7e87b44546ae9688b2ecc79f9174fe9621cb95457987b3c668aad5d7610ebbb7843aee9614f3f19e43d2d1629f5752d4622e5f1ad1363b6c25ac7b197ea58b1b1e7ee3)
(br 73 (k 7 16 0x10f027c3c8b5a9574a53d5184bab4b9d34399463f1ca4f4adb8a64872e6abc5d294ed9a2b4b512a4255acd2ad7616b3355c66986bb16a22ac344c4b1ccb94ca525590ea368855d5ca1132438a1a6a7655d84ab93b9b94d6070e4b64655b4499aae9dcf58e27b332770f16a5ca1ea35fbbc48d4745d376389fb1d2e5f84b67ec72fe963bcbf4ed46e3) (br 150 (k 8 22 0x1d77f165b39b6719136f1b6448655b472b6d8e688c725cab71cfc59a42549a26dafca5a6629e7ea0b3c9f9b64eda77d87da66539a33748d9f570a3132cd44d3b58d8e2a5765be6642529758cd1122e5a2a336eae9f98f1635bcc34495a71b1cb7ccceb112b995b572a6abcfd0a19a9aa46992a4569c68503844a12a5334d125439aa4528bab90a9a76456510b331cd3708329cb921547574fcc71095692aeb2ec463445925466844b350a99425292a4b91884cab4d1254a915751a7e4fd16b91f840ab4d114e5f95a68a642aceab92a4b63ed334246697e99132d12a44b8b338d8ec4ae4d2344891a4992a428d13449c7892e50950bbc2cebaa64bb534ab2433b7786db1d1e3f96f4cd7e9b96347) (br 80 (k 7 16 0x1170a3779094fce38b8a36da1a59b0cb922621dde528a3618a36d9c6d12a2848c39573f4dd473bd0f1193751d171df0f2788bdb71e45ca89cb6d1c8992ac9bca51763e2a9d872aa28f2266da1a9ea6a3f9673f5bc449a256bbeaec712e5d89e5384cb1c639ca971156898e72aec68a8d3631d4b4dc59c3d3f43859b1d72cf) (br 157 (k 7 11 0xc3878be47b1c418e65d986ef186478c35fbace318e43d374a54f6790f22c89966c7778c77190f425d6850c7878bea791e2edde759c631c7799f0f3ad0a4d145778efab890e24a94251987884bbcc744d762fcbb335d669) (br 185 (k 4 7 0x1cdde7dccd0f3ac619dea58e6879d757) (br 192 (k 6 12 0x8ca12248d233d6d38a948919a990c740ae2b521e77ab4a99466399ea90b52b5de7595245db64fd6f51cdb1fcfb3bd8e26d9f57) (br 199 (k 6 10 0x13726f5718e3bd9a5fa644cee455db65f98e989f671c5c44d57639175fca4448cd4c92a5a95255c975c989154974c536cf) (k 8 16 0x2d495264a917145d8eb922ea9972bf1d6cc8ca3ad4ecd172cf0e55450999ac616aa2a2c55b1c7f9f8a2cdd47758cf8788c4d9462a58e5c851846b92d5863bcdb3ad9a25cc73bd0f45d376781c4f55328d7e5c90f66855cfd0f6396c265174a4ab779d645db611f3f51cdb1fcfb5bcef638a71cca32ccb921c20d12a526d9f5704a6aecd77a2e878ef45d0f63826d2e5998e51d5d0f67f1c2d4c77789ba8ec7759c627ec76d8b92d4226aea56787f28ceb4dd9b4650f5fee44fcef43d8e3bceb668ef38d7e25cef67861bbceb08977a7e76936598fec71de4b936cfabeac879453966e565514267e4cd3752ceb26ea5cfe5228ceb52d0f9190d54e623ac8bb6c9f9b63f9f6b79dec7082329124db3eaf9d)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x402001004000080000000000000000000000, 0x200002101c6109421400000000000000000000000) :=
(br 176
(br 171 (br 103 (k 6 13 0x1a6fb53d372cc26c736cd3b9ba2e86a9e779dc5061a4cd51515217784b1d4e59b872aa4679ea14a7aaa938e54266e172a919e7a4ce1aa10db1b69a92ce52ee6ead8b38ca472d) (k 8 20 0x1b663bdc9aa671749d370bb113bf976d31356397669bacc7b6e6e050b0cb363976fb3adaf4650d8b8fb34e4e2ced7b1cdb394bb7b93751cf736f3e8f2766389b34c994ee6e2650d4ee4e1d7138ba7ca5a7699a8e27d235ec30c9bb8a76fb2ceeb2b29390edb9b88bbee1a4de336f27634d7b4d4db9b8d336d379393b7bd3c2edf6ada9e3acdb9ba330f072a4c3b5ca121623a836973dd0f3ac59926c72ec72a42c3176d19d8b9cdd4154d4f43d130d225d725096254976619a33bb889da6c733acb324c4dd133591320c8e2b4b8a6c837da1acd12e51966b911351a1e7588944d8ec314f4dd4654893638a987b453229e86a32bb25c858b89db1d56ef)) (k 7 14 0x2a4d13946054f4f5caa2b0aaaa8466a8a72884ccd270ef9ba4e9ea62a914b5150f9ba7b711719eb94bcb128ca630d42898e24a2de50950d941a70d5c521a28d79a6a9434d1b293717254cf54f435ca43571344cdaacec9da3244d194c62ebbace554db1944cd95450ef36d4a569424514aaa85db291258aa4aab466e6250946458a8a8cdc489a32a9485ee16252d3254967accdcf77295b1caa9cde4f2d))
(br 181
(br 171 (br 143 (k 5 10 0x1170d2ca97394ae28ba26db2640d39510e25a26b1dc49945df6c713dcaa2662d7744e52b8a2eef) (br 150 (k 5 9 0x9bab64ddf68ca2e93e3c9bab68cdbc34cdb9bab73f) (br 73 (k 6 12 0x9b93e94a2f8f5bc9483ad34acaeb71265299b93351626a38d18bbbc1d64b9773756d19435de7b93769cfc9baaaad9ee30df70f) (br 52 (k 5 7 0x2269eb1cd126e7da26b9b4c6d9ee7d9d62cd8e27f4f5cc8bc65a685) (br 45 (k 5 8 0xf748ceb1f6d31de7db0c77b1c34e6e26cd1868adad3354dd477d94f3ee7aa1) (k 8 16 0x699deb3859cfcd3395b7371a668c3456d699a9599ba8efb11777a9ea3a469bc4ca6cf4878b328dde7d8fb2cdee758e5435474fd2745da627d6f4fcef638759de899f68c9d41ac8377a64b7a1e8761a14848712b50eb8a2ea69134f65229eb7a1e8768589654898eb712de75953292669fc5d0a151de759ee5c93744cfb698d328d8636cfb264ef3ac9fa4e8bb4c77ae4484e53a93243b0d0a231d62669acaae2565093a93f8b8b3cdc9bc4e522250956519654639a6991ee6989b63ca493a7f17428c4569320d611a469b28c7320cb36695236d7254d0d45d3f698894a4ed26476ab4b56184a9626d8c77589f23cdb69cdc699a30d26aad8d39ba8efb29ea3a469bc4c94a9b3d508fc36cd39b9ee3461a2b33745d474d5f689a7a1a663d34a69d469a643be6e4de7e4fe67711136993d63ca49fc5d0a4d)))))) (k 8 16 0x14745d371cb0f13726f3f49d3db4b224de32a8a622b4a951468952b5394bc98746732c289fb4cc7549ca8594893a7b696449bc65514c74229eaaa7b6927ba16450927a68c653134d949ba1e3167daf2b4cf5134355b4c6cb810a76196529da2638723d93745d271696766e86cfd4f698c3344a7b4ee6a117f6bcfb23e2e56ede5f8d34cceb23cb2af76f2fe6e2cf13465ee56cbf67e4e1675e65284ab28ccde7f2d))
(br 186
(br 171 (br 143 (k 7 16 0xd10d3cfd9a848b3528b35c8a0b9535caa1a1552567ed12cc5cb2b35435562e509b89455554f4254752c54e7f414d62ed31728b8992ac9ee557115996c5df6c714a11351b4e9966a2eef1514254143ab222687b893f66d5b52cb35cd358bb6c4a96628d122a4e5232bca5451b454a2d4cd294d1848bb28c9743886b4cc743cef25d72cf) (k 8 20 0x15328cc334c6690d1ca17e6a8695b9faa73751d176993726d1363c7f5bd8e22b3749d176d8d35bc69952519768bd3df626edb464eb878d31a691ac66b366b1e2487dcd9e30c8328d370fb9ba7b532771321f73779dc0923fcdd211f72769a1e63859b34d3759b62a737555215053d6788cb4d53155699f71358e766909eacd17434599f6c77b8a331dde48ca32cc899da59ac691b1dd60fe63a1c9e9d5176d8b9cdd1345c4f642fb46451bbc9ebad862a6197ace2d234f56527b5356e7e84cdd4727e7daa686bdca9c9d17698ac96b373ec4fd4e7da2e5ac341a4b9548cf3d67a141ad135550d2cdde26e51bbd13618c35d9a25bc9f27a9aa6e9dbbd8e28d0f7d8ef27a9aa46cd7b847aaa35a1b373eda6931894845ce82b2de5595556d89ab62f2b2d666e56d671dab329ab2ab6b1a769b96333d5b9fde6332d)) (k 8 16 0x26e9ede5894255128b19435311de87aa68ba4291a8a52d0943e6e4de824f5454df725467ed5a4cac909b2e0486af2c0a62908ef22ecf53c5ed02729a2868d290f14f653d5129f3d27eb8d5531a09192a258c34e516ad1486da23cfb395314352169cec58a32322aa94145dc198a94aca8298ab4b1408a9cdc2c49940c6541c299121319b88aa9723293252de452a1365224b1548a92c6425e5a11c4811a48ca1298d945298489555a32d))
(br 191
(br 171 (br 105 (k 7 17 0x1133dc66cb49bd643acf42b4a99f93f4f95b47cfb6397133db68b9658688caa46da2f854378a5a53d5474acaa1459485438a8a7b656692745dd63ad09caa54a0a5a4b6ca9d91f5953bda9514874aa50c349d3b9b8b996737a7ab64de1a8b89dcdd5b8c94f7d93d8fb942b485536f2348692c4a55c94b4f5323df121874f615734f6d284d54cca3253d3747d19c4a7a5551f2d2a0aa33d11e8fc653335) (k 8 16 0x1371ce663ed237b84de12b345cfb87aa4878e643ad43bd3643a8c99a1e8f94649d3745d0d22f1f44db6266db7d91f51d4f2770f1273f336b99f6b7ccdde22686a32a7cccc29cb3d48c9ecd489ab68ccb5ee13d4370e198b6cdae6ef49d0f2df3775b3459851cdca145c42bed136d89dc3c7da1ea3778b34ddd6c321e419365187f28449e3ea928db633df63ed862d4a90fb99a8e8fa8d3f18651c3dded109ea973364cacd4cc4b3c27f333951edb9b95333e3286ab626e0f8de47cfc9f07f26d56c3bdcc38eea3a6edb898285273f0f651966e19bd9b0cc0ee9b3ae7ea3a7684aac9da1a5b7794b296db156ef8f8425563d98651a245099d5365a44e3ed10a13f8b3479de8fab477a6e67a6df6c7)) (br 150 (k 6 12 0x15b464103794286a2648a98d54242fb4dd31aa9d4651134c6aa54a428c9372cf19c2a948cb0a4dd19b8909465556891334d53651599b9dee5) (k 8 20 0x30cd134c87d54e515b434bcd5595428d32a4aac68d352971434b6b1cacb44cf715951eca75a840a8f3756cfb3bd0d728eb26ed3b9a8498a8e1a667aa49eb9585434b4a1e84aa371119694355146571d596942551b98c6ccc99da5632533f545264a4f728ccd2e29faa31359cb4aa287a4c625a58d2db0f544988e24496a86952569515c572851f8c2899205525295a8514ae526872ccd3f5448ca627b9b6669719eace852d8b4a6294ccc94cfd2723309348c2ae33d2c6a8c4d672d2b19cac6aa287a4cee4dd5b4353130ab8cf5672a31350d944f56742b1a668d1434ea2c72150551265791d6a946490da5095a909484b4a3284e9454a1b65529791de9fae369aa93d435cb3b)))
(br 196
(br 171 (k 8 14 0x4fd3b24e9da964d53b48d27adace243412c73524f234ee9efb173779699fa6a30d235cece59f3e2473f34d2d2b6d5b1696e7db61a696b0f715a509a58b9b3eb33714f4deb25673e49d516d93fb39ee4fd2751e42485679dc348693753eb228ccf30cc73aece53d67a59ef191a64f847e3deea392358d5b26e8baeed326e8bb6c5064669bde7e4ed373ec50bde9e4fcf71e430e7f2d1a2a7ca4a798e619a33b77c4c529174d4869a313226a313f66a528b9479f1418bd2c84a2f5969868c4d5913545c7e52f56fb639171a643ae691ac75919a8b9679f1676728c8bd2d9e2cf632cd735649f9a313779514254110e56dc5591a6918e643d6651b3cb8a7f2917663c5db71f) (k 7 14 0x5556d24e94a322d4b8927cc971c29855e55286a166e98d94aaada7289fa1f3727e72ca531b2a4d41137498425a73750dcca291346541c28aaa075a555192e531cc9374fd1948ee25553154a4272cb443dde619f6719ee484e53d93f434e5485a6514e54c555a096539579b6967344e54342154544c87433b))
(br 201
(br 171 (br 86 (k 6 12 0x12752d3baaa7a87bec99ab64cd3b2167aef1594edde759a7370efb28d3a2c644fc9f3bd0a9d8ef3b95926f2950c4c4a57145da62cdde16b29224a92e5b71f) (br 166 (k 6 13 0x4645ccb39e942b3929ad96956d29aaa1aef12e68ae61476719b9f2c5592ab3d25b3b7788f699d7372aa9bab66793d4dcc358d774ed177793787bec22ed336e7e5a5555cddf13) (br 76 (k 7 17 0x8f43c44d4726e8fa26a3b35465489e92644a8ce52a5a29f85c9533d3449ed661e4bbbcb7a3e1263ccf495126cd5651319a4aa7a89a25de4fb1c43cc75999a21d46146ef5cd36cf1f68c89b4ed8e4989366bdc89a964f8ef27d9a8793761bac27c8f9b9373dd19ad9f622e4f8ee5cb354b8f868a333f45e26d3) (br 66 (k 7 13 0x16f47c9ba333b16a849a661ca48cae7171deab26e86a3e3ee7acf152204b93bcc33b9454dee62e529425365551f4dd123acc323ed38ce74778fb45d8e5c9b64351f4f59e3eda61fd19619da1ca77cdd1343444c7ca2c673bd91867699e3acd330ca15a44852acd2e67a5053dc293744cef4f6e630c7793ecd33d36254b531cb91dad330e33b1) (br 36 (k 7 12 0x10d55494912cbae737136b99a313227191a244a331f1f69ba2633489234b92a4ee344cd224b92a65a146cf117205525aca63e1dd8526d3d5091959d370ef134b467a531f30a4da87b2284a904d8f942a5114559ee678fe6923e50a3455bb78a71) (k 8 14 0x42579164b930c54af24dd3550973731026191f4dd13b9904949525c9947d94b5ce6e24e3e8912933e6eada1a89a6c505358fab28691f89b4477ae64a66e89a3f19186516e644d73c292126b6950467d65299e8791a5294d9214a5594d5a24d52d4a5598c90d3bc9dd541dd9e94a773726f1927e7ba6f1316752d9e8b8d194c7f3a65d1f283852d2b6cf4d1465730cd9ba2633d174a63f9dec9815e5095a519564549432923e1dd1f67b2a5a5199d9568b9194f653b1e29c4184795299a4696a5c97326d422b2694a5092e45c99484a6c47e52aca12d114a409625ac673a35)))))) (k 7 14 0x28a656bc9bdb54134c9e91399877dc56744d554367e9390f98d94a3a6e1dec59f73d44d5b43531b2e049ea6e988a3d44a8dc53fbc95544ed243d514fe324653d84cec89a6e8ca622e2accdd1346531cc8999d6ef3dccf49cf656d5544cfb4c5a6a0cb44f4b15a5cac2a52b2937b9a76136cf344f645d275bccf4fda6a1))
(br 206
(br 171 (br 143 (k 6 17 0x54c53d5b5559a438ef589536dace89cfc53eb2a2c8d272b2a8cb45ced24b70a849724252d52b6a5ccb9d9d59a296aaad0469b3272a5b4b1da3b4fb69a5a72a133712a438ef389b735) (k 8 19 0x5490b334a54550535242ac9dd3b0a3778564d64cece4b6a6b9966aabbd9a4fcaab356f2cecf946acbbd8ea592321eb313644a9ea32ed9e5ed533173f4d4a793e59aaacd698619b366e66a9a473f3944f99ed316c429a42e5ca699dcaccb5b7371715cb32546124eed21de7bccd0f49d23514cc973351873ba78acb94a9b4caccb5099b899294bc8f7a0aa2b92a569adbec2cca3679f654d5b5cdee758b96d93f24ca12a5595d89bccd23639a229eb9d6579121a7ae6ad8ca75aa4a78eeb9345a70d069b34a32c4cf9ba96b38cf30e9e4dd4f15972a9ac296aa2b343bac5de1269aacc67bbd4f7bc64b19a63dcc33acdb4fa6e0d6a8aaa4fb1cb6a8ac2aaaada6ed3152298d25093668b6c8cbde7e4fca0a7e9dc5c50bde9e4cd4d3dd511ef2922aaaaeeacadaa8aa72d25255d144bb0e55cfca88c77bceddf13)) (k 8 19 0x26eb526f45554e5040cdd9a1eb1aa28bca3254cdd6a7293f21e99a26a5da5a12d291de49ba4687a7ebcdc499c2551464465515489f933695461b4542a636511743e66918e54266e9893743494aa3134c6caa12629b8b4ab294a13375550d44d3150e046561a68aca72ae2434d1395c948572226b3de55253cb8a431324f37b493f43c54a1b45546323ecb89a71984cec4a5099ba268c8892c4949d6aa4dd192a531263555289bab689aa521a28f72522e69faccddcb2d))
(br 211
(br 166 (br 150 (k 6 11 0x171485292e29099f551ee47973abaaabb97e9fc4c61732c0b6a67cbf7256744ef284cdc5e6ca3a9675e54a614a9a2c642a6cacaaab31) (k 8 21 0x4851969cfc6da4289bbc8cdbccf14f4f6d24fd0f51569bc9795c6122cea7adaaaaf2c3e649eda6524de32a8a6229eadcf4698d37595267cdc77a9f1322efb1a6a8c3494a7b19ab9195e531544a893753e125b6528cd5f8e2e290e14b525290d149eb944f6e29493db4aa28ca6365dc9191a667cdce329e5fc4c8799efbd5a14266ef62cfb9e96952d719b97189a1a3ed0d2d2b88d33727ecfc4eae98e04779d63acd31ca909849ea4294a1a8cd2d1726ea297199a5298aa36542dcc9faae44b1aa8a6261521948eb1a5525c93d27b576e6d25a551848b4cdd13d58484e5b6a7b694c498a26a2ca509c085db3c9b9de5d94ec3344b799ed3b9a842b74563551bc90f58d4b98a4244d372a54f4f4e527b21b48bca833753d3d849092a5ad2a30d346333b)) (br 86 (k 6 11 0x277551fd0f121779b669d3c21d45b8a76554a994a833729658ace4a5b677c7c2a496952b923f29aaadb1308fbbcf736cce2e55275cf43dd3db296a2a68bf04a92a7656068b19) (k 8 15 0x34d2152cf7282b2a521c902771724d1133b9a4a5a7a89c7c9a99a5ccb4b4a42a11554f4815c6f2505718493db48a5254cd4f65254a322267718e619d73d26d19478c71dac334c9fa1eb7a3e8725a6150da0c5c69aac487424852d348c6a948da0b3c409a663890a94a12258729e293d4b44b5734116a61ca447f0acb913b992144e9e2e67a51633b1eca142267be1565297551533db4b0213f58ece34e269e9ef41bc9696061234b3511fbcb1b454b6326a5992db8126ea7a7b8f6553b27b419491953d1f12e3f9f66198e75d9c8fa3286d2c25dde3bd8e31d377591769c4c89ae68cbdc5cd53c28b3dcd63cd9533dec8d16b4a7a3e8ca1b4b1a66898f13232f713533b3654cf76299)))
(br 216
(br 171 (br 86 (k 6 11 0xb308f2cdde506b73d276a0a5a505219ea46adbeca99d677a7e1725490f7150469a7e96ca5b7372ca173716052129f29aa8b96670a22b59b6c4c45da654d1734d8e779292a4b96dc7c6068b19) (br 66 (k 7 15 0x33c869cad315331d32908399a70931ceb5496a30ccf50941564c326572172ef31ceb34c5f3d22a58d595949fda67a4f6da8698148571c2884b3290ab2b4cf5293b6e6410db9e84fa1ad33aee61d4a91fc95264cd31d02334cf778c745cef1defb44ced619dc4b9724a84a956fb44d0d669173b4b52658e3bd133eced61a6c1adde59a3e869d62950d395a625d1f3bd8e3958719) (br 56 (k 7 14 0x23ca110f2eca32cdde4ed4f7b9b675b34b90aca84a0a7f1f1069e2849347e7a284a92e4553b8e58cb4c9b9de2d4a19e8772869e2d6268cb0c48559698fb61851b354f4d5de47d354b5b6d11a6484d233487254b98f9212425ccf49b508a9a1a8bdcc5dbbceecf) (k 8 20 0x464f2464d24665a42542a5084a5254de441529541a51952972cd1025294230ad49ea1a8c9d46896639452e3ec7adf5349c47d5b9ecfc7dc5d13698b323efb638fb29f9f22e68a1b7310697678a7a1b591479f2c4638b9499099d9b38fcf458c4dde3bd7343491a1b1926dd644d0d53c49c65ee992d28c8b52a4ee464d22a686da55948542968359de61a12a097277169425595e4b93bd9519179464ef8104ade4b9464ee2f25c9deca1dc9bc08fc8a94a4d226aaa332d0cd2a4a52e5a6519f67798f1f11f8c9a44d98e61872d66f2c0a12a1345324926eaaab67d955899415653f2f39954d219eada5a53b2855986a3221b5952d13145bcaaa86dcc7ba26669874f18e5a90d66a6c69986bc9425ccf45b50dac93d94b44b6b1ab8b029694526c65325d)))) (k 7 18 0x98c5d774dc4f6b24f50db4952227335154b48d214c53db98b9cf612a128a16b55cc8bdb0e99a4f55704b9cf6d2c8b0205550b87b8ccd4507ba2771bda9ebbcfd27bc8e52aabca16521f68529e93cf6123229eda44fd13516e379425425e663653229894549d3fbc8a93953db487bde53d84886ad5458ccec2973733f3e4670e5f8b9ab337778bfbb913465ee4dd1958e7e3ee4f2d))
(br 166
(br 150
(k 7 15 0x242949995dd81acd54adde4ade4477dccaad9cbdae2c8ebcaab3cb3ae6bc9677b979abaaabb97e5e5595567f130a59b68996fcce15b530ba194967555a119a6d973b3a2729bc8a29a1b2de5994242c732bcb4355b88b3a7ee5555b5accdc2a4b9b28ea6655156591167c2e1caba26a3a769fde54a1775cf23852a68b19159c6aa2c0979b2b6acaaab31)
(br 157
(k 6 13 0xa8d942a67ae5514b8a4e2267dd9d3756e8a49d3fc08abc4d3da8a63790fba7967555795b6269b8e54867b6931a4fc9fd456a42969528a92a2a5c368b190b3de66e5e69e52e322d2bcbbd5359e7b09)
(br 171
(br 73 (k 6 14 0xa94366e89a2f3f5bc2cd679e913aaab68c8cd1e4a32c567565459ba1aef19af734c7b9a63fa2efb13d45dde9bab67b9f70f) (br 80 (k 5 11 0x6998675971515b73756cbda7a90d3c9ba52b3ab6aaa42ef2b69ebec45e7ea79df132b30d) (br 52 (k 5 14 0x3bc5dbeceb1f68cb4c0a9335673d4dd0d2259e33df64d9d622519639a685) (br 45 (k 6 11 0x2e23fa8b3756d4f29f0d4646da7a90bbca2ab6fb0b3aab711fd5b9b9373bd5b9e95b7d87bde5518690d45e3285) (br 38 (k 6 9 0x551f68ca1b4529e77a1a9eb9555232869124343b45c6399f595c8c734d3221acf31d5222e7db1cd32a55a85) (br 31 (k 6 12 0x4650da29944368a351547517254b9467ade4fa42b507f669634fd095a8a92ad544f461146755c8e24091220c9b2251922eb94c90d48471174815a971464812355a33d5285) (k 8 16 0x1595b5794650d113bc8b986a33451d4778fe8799e4fade90ad42cf795b66e2a4b99e95186a9ee52135526e949699eacea5a276510f25ca377917435d616681395ee252a5224b52b5b622e72bdd72549370ea55bbc8cdbc9f638b7cdd4f56d13464fb435a60feadcf537159bcaa2b2c34fb67a1452912344714685556972485522b5192241d95667a2eb919ea942854487724dd0d4f54f7290f27d6f4856a22686a33b9a2aaa554779f6adcf50d44f022d33d59d13b2890ad44f9b659919b890290b344dd3d66b94b92a49f93e77b1c89a32869f6d3117b9b3ecf4288c3b9592cecfab3796d494db5559b96726ea3db55556df630a855b4a7d562633ceb172c734cd1868a2cdd474a63231)))))))
(br 178 (br 80 (k 5 9 0xc29a254a8aa8ca4aab224fe7b6928a72ad3791699e9df09) (br 59 (k 6 11 0x999694a5719fa4f3d27f671295c5699eab67da1a8cd2c9fa9f131a62673d44dde3bd7e2fccd4c4efb7a1e93) (br 52 (k 5 9 0xcd46494ad284a32b52a48cae43893db496984ae2335852950d4494b635455a5724dd3d8ca1531) (br 45 (k 6 9 0x32b34b92b4a921a54d14639a254ad443e7a86b944a54ab895a11e815a8a55489f94b9edc572302b4de41aae5194c53285) (k 8 18 0x2f329465315449edc42f3374f6d28caa2233994fd85394a994919436e3ab2d284a3294af2a8a637309fe650946461e7f699ea8a30ebbb173d3ed139993f43d455e486da5199b90f988b5614a9344b3cfce594a4c4695aaa868b343d3a861164c7224d12a56a4f50d728258c22ba945d1d454a044f6d2a8a3298a6423420a95522a70a233996958d61577409cb2917959d4543e6e86a323162ab3fbdad2b1e65c1605856850f9edc50a231699b9f64a62686a329893719b2921f31498c4334caaa863b34b9234ad3a839a046196444b44a95a93d435ca252ad22440ad440aa45c4ba9888a3aae4728bf9e89b2fc894c59a1d6592056a5486a99428fc568ea72881294991375153f4f6e24f50d61532b910294ab50a4d))))) (k 7 19 0xd32a44352161976669a2b521f5517177a1a54a434521eb7a2e86b944fd7b54d71705695b66eaa8b8cdcfb56e7a86877d554589a622da53b3cb9109b694ec3176d11459b99ed3b99814fd510e59eda4a92e4b4b42a8acf09ea9092538119e93a9c391ef8e2b2b6cdc5acf50d44d3126e30e66759475452145da773dc8accdd0d3ed1314f9b8a5cdd9e87dcf56a1)))))
(br 86 (k 7 13 0x4cd3b2ccada9e2b73b4a4ab2cddf3d0fe9d9417793ba7a1e4ecab9e849ae4a9adbec26485a0aca516b2564759a63bd2650a66e25c50e564db4f46dd54aab4e5234e773722eb892621d522ab712ab215453d5c93348ca5cb53726e49e153dac877a9f554f6531305c94a992ad295c4b8a8294c5da65c46690e52ca4b9c5db6344b943cc777c7c3bc9da5317b28f75a884a2fc12a68b19) (k 8 15 0x43c9ea2686bdcfb252ef11f55969ca90e94a2ec71de55ae431e2e33652db15653e2e9d8a129652d314f4662e3b67622652c31595a572849525a90d52941112692291f4dd594353d2e850cf51f4dd0d46b3c0e6339194b946cd0a614d1951b0dde3b44b9562991e4b48f448c2ef6387d9ac87dcc14cb32ad8e51bbc976791927a8ca1aa7b348ca1ac77b8933b49ba3286b34aab0dd61ee8bd3c66946588cd2e67aa5c7c5ee7ea9cdc9ea9e7bbec8b98e68c4da62cc51a1e1729726d0f28d9a14c29a8d86ef04a8aeb51350d27a338b28977b1c3ecd62cee628dde4bb3c86a324f54f4650d6693d4351963bdc89a964dd1966986eb26e4d53f22717a78c33ad3e4dd139194f7bb4fb299))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_4 : ClosedState 0 238 (0x402001004000000000000000000000000000, 0x2101c6109421480000000000000000000000) :=
(br 86
(br 171
(k 8 18 0x166ef176f73aca711e50a1e56440a432966b6cab0a32edb654956b90334ff3340ceb02c9bc3f1269f57e6e4b5854868ea308a1e51940aedde19a5dbbd37538db40d1766484e1521878fb4dd2b93b0c2cc9f23cfb7b94e9ba4ed30ef52aaa3acab2ea66aecd33a96a9b895a9e4ed10b54090e40d4748d593a8851d55621448d0a4a6ca4668ac3468b52b291b0d3244d374f844937bc9ad8ca049694281b4494c854a1429f2569ecfc2166e7ddbc7da572d1dd036db1c037518a3538853fa7e1fe66758a34fceb2c966c317624d864c851b0d4ad11c24990a509d6db7787787e47a6edb2e52e0a094abb53a2edb8f850a76ef3ac565de7daac870ab429428fa350323e81a64264ab285de8ba760f25cbbd0a8f8b67591f81a9481a2e7dbb458d514fd1e1793f37a5ab7a068fb6d8e13b779d6c348e1f43)
(br 176 (k 7 14 0x99425592e42284553e8a1a122cb70a232dbb2dc4acc8451425554856daa44ecea5295596b44bab323caa22c6ef45d0f4993745c90c3c779c6939d88bbb4b1384db8186199a68ab28493254bbd1725c558ea4c94a819b6c75084cceb619c2918eb6dbbc2424aa95de6db1e5b43) (br 181 (k 8 21 0xdb1b671c5c849624c94a17659a851f6d8db2656a5cbbd0f099a965db6cebb28a5b6c7f28ceb43e3e28a8ca2eb136e06bf11f45db6d123e7d8a8c7db6151565b65c9a31f52a0651d1f5091f4cb1c31d85346ca28eef25652922b2b1d42c30eb36d035f91f63cb47b97e9f8c72fd8630c1791c55b61d4594a32816dd950a30d3110f61c6440aa50981834d8e77a045d9d5591dec3508b9bbd0f172bf16715ddecba6ea394e4fd2140e1ec34986dd950328a81acaa1468bf30c4c4232811e4892a50b296dd94538712a50a4992724d872d15284a848c95284c0d3e2eaaa8c75aa8b032852d4c850ca49940d19424604cd4254296aca81e14316b44b51940d0399103639de6db4521528a92e5094642d502a293f42952c2d94212ef49d8669c0c40cdb7ba7e93cb4a170832a04594844668a52a4c5c6eaa2a430314a3aa85634d) (br 186 (k 8 17 0x22e95a05212a4d11195e4ea1c8c244b4222521529791d5b6708592052158cb4bf8b196e044b54543d234f632a88d143e63651099e93f18ea2c8e32297996b521344a9988992c5192a65703242558849128134521619622a4b14868e46509344b14854b3b23e8b93f52ceb1d70325a499328194a58bbc8f92681a5adb5f877a066da4254afd0f5c909464b1264a522e7daac8b92edb6685649955bbd173b50f6890f2ecb89a36521f3b0a2acb67778ef53a8e9bcb58647c8540cc491784a32acaac47cfb76a0696a643acef8fa424ad214c6069690aa511752d415463e81a5adb27657d474dd3f96b0d8f43) (br 191 (k 8 16 0x5cad52d68a42c2d1c87a2e664d16168ec31a53352d615651950246e844b52177a6e7ba1f2325ac2d6496aa284b4a4a559c2b5a34a66b6ac2a073259484e95a22e642a521e9b8f743d262a5854868e91b8452d33546e62f33f4cd27546ca81b6c96a7652ac41b659b349f8ae9994ea3b0dde9b9038b8c38796528f2d4ec4fd2196bacb2b6c53d4e87a2f035f93b28f2d22e9f8dea3965acaaca3ab22855681a640c45b3465a50a7647c5b40c8ca1556a527ea393f54547b2a3e81b6c1573f43d4b8f95181bb58f43) (br 196 (k 8 15 0x18127f652574525644d414ae5a81acb8534ada9a540f0ac0eb46165ac089fca551b2e64619c23bc9fa6ec7919b771103c292b53e8a2256a3ca62acc8440db6206db4093e49932a90cd3a8cd5296ad10e37094a61890b1ccd14e4ed8ec31d65d91e4bb84ed23edb30831ca09536f96aca81bbd4f1b7371db1f43d4618f710ea25a754ed864c956709b48fb44a95c82ad8eef1fc8f57ca753ca294f3752d1718676c3df743) (br 201 (k 8 18 0x5652310246a14aa91a552268cd14639deb51f65953b40d8e939734ed03879035f8516325ca1294ab26560ddec32324a559c2b5a25a8159732908c768a94a8a8a2b6d2cf513545194c6ca59702256ef45cf749e5a43d4281b6c334b930dde938c38797946496c257ee12764668a4652152ac421e819bc344de3f57c558ff4769c61957871b659956575dc61d4761a1c28ccd61962accdd177793f43ca315396a76ef23eeb23e8bb6c87a2f035f8bf2c48d264a517edb2ad2e27ea3b6ca52ac44a5284956c7932528b2aa73f5bd476da843bd17559db3b28e77a1f03232a08ed505176dc7d8f43) (br 161 (k 8 18 0x4394abb3ae7e818b8aeccda5b6c58932528eb2ecb36d96a5c956284ab29499688b3a7eb7967c390e9b921a3cb429e665d88761ca79fa4c378aea390ea14ed86ef0a2c7db67198677c5c68877a4ca14eca761c3c7d9d64c94a558a14b5036d972972429593f4ee2e1514994a55d9425ec699a7f2d21e94cedde2428ccec77a7ea9cb51f758a5aa71f24d2d25a42a3eb96d95328c8bbb4296f25ca32b113f2969e0914394a58cfd728bb6e06bf28e9691750a0629d4145e3e47c286b2ef1de8bbed0355848d1d594c909141425de81d4c8d28cfb14281a3edb528aca149fa962b33f7594b6dc7ca8a1303769634fd511c6b28ea3c9124ca5259e12a128ea8b0e9ba2e87cec5ca46a38b9af8ef2e66e9fcb586c7) (k 8 17 0x1855c4a9185a38812c4d14854a2a5b72d48c9ea5698c0c34ef230ce194952a12f28495290cec5c52d285036d8852d46540842a0650b6d2356444a053e43cbf4988546932212ac863856b481e65213454a29c50a06db1de9348dc2484651d4a5589ecaa8e13aca55f9725a8ccae290ad4a7102b8a429114ebb618f751d3749da61d4a11023a93e4ccb5031033b0a140db690a958e4b4b568846b6ce12aca522e939de1d6db639a32d1a654a12a112d8c8a598c0c849a254a433bd3a3cc2ae25484fabe5597ec71556193e5295670bbc5fbdd279684cceb96bbcf743d2616ab2bbd4f49d0f508a2c64a94260643e76a3)))))))))
(br 103 (k 7 15 0x2de99a841879ea6359625430f187395433753c1aeb2548a7cad37c4963948ab30c21ad50b5729f3b4645dece4c4ef21c2fea272a5c9a9b6a7a7899adea2bbc6baf8b52cc638ceefab8d12d53387c0c2254a2c99a508a548d354c96331c9729c8736d23548a750452b0f1255ca136e525bd3318668aa6a536c68cd66f2d0b34acdb33852b449963aee264856254e9b90e29cabaa74f5052e4b54558ddf1f) (k 8 18 0xa3b6ced264bf3ec718fb38cb39b8e31c703af8e125a2aeb924db64a942549a270cdd1e40d7e2ac204e343a8edb8fb1c2e58e5996a5d9d65f9c25296226a90aae7292142bec932fd870f048ce61ba9c4990eb9639665a9152d5764dc5ca5240a1254cb57e132425421125491aa69327d21da2c72d4b92fd56089a09f684ac2688934ab1ceb2ecb9206bf5285094a49a3ebb1268fab254ad4b90932956a5cb45b6132c729d3718e4394e94a12852beb89c2948c70f2a742d5c4ca1248c2652b6390e5d144329129597e75062e15c868a650966a5228e89424994a4af9323aa52932154b2d21219ca721d094a51229d4755e56a79a2a16184a59aa147c4cc0cab30d62ef)))
private theorem closedC3 : ClosedState 0 238 (0x402001004000000000000000000000000000, 0x2101c6109420400000000000000000000000) :=
  (br 96 closedC3_1 (br 91 (br 161 closedC3_2 closedC3_3) closedC3_4))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,true),(121,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,true),(121,false),(141,false),(101,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2.result
