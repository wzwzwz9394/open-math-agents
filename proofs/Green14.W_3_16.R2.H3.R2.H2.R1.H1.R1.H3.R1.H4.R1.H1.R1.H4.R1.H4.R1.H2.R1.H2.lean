import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x40101004400000000000000000000000000, 0x4004000c4408000000000000000000000000000) :=
(br 121
(br 89 (k 6 13 0x5055f2725c2d6429fa92a08af30d9e4bd1c93a46a70b529d675ad3f93a3627eb529e46a0b5c95afc9d94ea094193a62505ae2fe271f24e524e926662a2a8317) (br 109 (k 5 11 0x97a82264c198abc9b1414fd5e9797e999367dcec5fa33130fb45d82538af2c48b46596d7) (br 94 (k 7 22 0x24eb5a6c909465fb0c93a62a0b4a244afa4913cc913bc8afb496426caf30e92526eaceb0a565b148493a87815d67ac889ed65b1675816466230d3122661a6359ae89ec9cc344ec24f531dcb42b8898d26ca19e5594e578a11f586b2c9c8d262c534f5226cfb49cc344d31c489ec9c53cc425d425594ec32bed2690e21c6b244cbf9887d30ea2244699ea644855e2bccb9382a8fa811a49961a2719) (k 8 15 0x2bc579465ab3ca7162629465794e559a6f719f5348c9f89feb495a5e99a329edc6765451991899705712268248d41ae861a0440b32b89746f24eb5cfea6174811bc9348c998d72be46226833fa4a7c538ad1aebf2ee662058613b195a827d8657a84b10e2a18818cad4b230d3b4bc5aa6653c8c61a04c62c47d30cb5368c33b91330c6796b470c3939ae99cec33e4e89c8d17210d3a49d26096a5f879225761213b8db472058717))))
(br 139 (br 144 (k 6 11 0xbe9a55d665895e499af371585451335e6e2caa8accac2792761d32330f1257d436d99e699237ba0f49) (br 160 (k 6 10 0xdb2c92268e55a90b33118649d22a2a242bdae679a634dee2869d6dc24a29094c5451282f5b709ba96299) (br 152 (k 7 13 0x17a60b6cd7191685655a5a9ae83ba56d4b6d2f5e8bdc49a46d9751156b2f481bc8bd20772d494753d75cc85f9ee36d97129923e1a451265a12877daeb5a36b32e90fb17adb408d39eeb2b6ce9348408d2b2ba7721b6691475a36c6296ae913a5eaca693071349) (k 8 17 0x1a2b8b2b372872f4ccb8a76abacac89654cec3091719d927b295e84da42244141d75ca9d2654f236da2284bd30420ea1275d24fd3b7b8bd34d5f13b4edb5b7953485e96b0924f45176b39a63a5f61869d2f4ad6d9277be550218a83a873b514a291f4dd5fcab5c6ba47275895d5944ed2735f2a5968a8132ab1e28cab5cd341c699f6e95d49fa4634e4ef72fc6ba8a9d93bb2b6f7224ea1a446d344c71a2b54cc244a1749097b8516dee4212da2bedb3df2a69069105aec090e4895e6564eb1d691b4ec69936af98b2b1ae6d9a662ccee216391a6ed719e7b9a72718d6c52226cb75acef1349)))) (br 151 (k 7 18 0x11955a564dc4cbb1735ad6356d4b4ee7ea9a566897a90b2c4ad8ea0b0c28b374ad86989221a25eadcb38bd5ba6f5f50c2beb31989913918b750e3e544b72a289c6636db18e2426898ec387a4e91a3e8db3c9fa4227cdb9892b50c5da86919966dd44102bda8d65311b741848345995a4e9a898a98cad21578d146c9f93bdc43ca0cfd7163a36504a896ea19369d244b8b05b630d1f53d3341e42d7) (k 8 18 0x24636bf4cc8d962d70af35e371f4acfb15e489369b9ae3464298aae35e36f70b7466d623537345212deaf0f2429e9414ad214f5a64f5659b8bab4e3e9393d1613a5435aaba9ec85ae2b69fa6d2b47c57d0c912b3573a42a32b9fa8e2576b55e765942e779ac88a4ed2686575616866e1224c936bd4fcdba0c2474834caf4c96ebd346829ec4c5799f270ab63a426db5dee0fed71aef78d84dd3616b3f50ce62e68dee42123674a046909b9f96e99a76a1d649dd969216ef736e83090a36396e7bc9c6399ec3062b1d1f2de831316a6594f4fcab57d8e2dcc76db5df60d23ca9f593a4acd746bd45332b244aea74cf61f23))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x4000000101004400000000000000000000000000, 0x4004400c4408000000000000000000000000000) :=
(br 145 (br 107 (k 7 17 0x43d3732cc29024a6badb1333edb63b9594a477ae9033f0a8a331b6d9ee7dd249fa929513f36e269f41c89a1e8cb1c53cf74fc60a36da5253927231d644895e8daf859d64638af30cc7b193a505674916a63914a4932aca0495938cca8274d656d156a22c4b526633030af9755864e5be545bb5a58e0692654e9d48392c7323ca86d095f2c4b750e9a535315767257d4394a3321) (br 97 (k 7 12 0x97c4d270cb2f64e63c2cfb1965994f099baa72b596727638a7a4ec797c0c9ba5e65893a8f6753d8b28f2b2ce0646df6cf2661d2b3c9d8e32d3e1825a9434946449d229998f5917a5a93ee9819519583ce045091a4e9a434a4e74b423ca464307091c0afaa8a62274b52778d16aa1e04a6a8751576b24494d49d07949132dd2740e730f) (k 8 18 0x90a36f753c7db3c95a07070d35e9663ed7b4658e6883c982c72ccd33de06292a7e5529908a09326896acf27c485970f0cb22c952c61683a9c2d59e5195a5594ef33ecf717ad30aa459a63c8acad70b9fb1d23270db878e990a5293cc42dd5150c99565ee83a1e12165c0c81b1cd32d6a0bccf720e81c3e4e29ccb1966d9e687a3c576b2c0aa25653294a42a121f43a78659b6a7c3d2198abc284854c6ca3dd2f43d7ab9a761599fa9e98b1d2f13f63c9c95a42f71424cab3074d865b1d073dd0f349214fc93d64ae9a25ace519579615057d24f592246896a7dce52313))) (br 133 (br 137 (k 6 17 0x9b8b0a629ba57595351929b572f5659fb1d5f13f3458f2f27e95c9c61b5e9d8bdaa92998966bf0b52f67ea98abca5995a49190a5707) (k 8 17 0xe95642049552521a29593445a16479224e94a4824fd2b4866212f4eefaa3acb49264e92924a9a3594894914f4ce937d0b248a9268d64acca4aa2249953c8796efb0aad10ab5f95a2658e5897a912f860acd033cc81a6679a44d219e59d647da66a7df459a06699e62cccb67a0f6b1a663adce72716e7d94f4bc993ed9e838f329e688c77dd247d9972b253211e703939b648494a5690cfc599e69592a90c9d2f98a6c90a562f4b34ac59c6d291a25acb0d66062f4a769c9d7e091688acc9e0640e5646d036dafe5e1b72f5b83fc9c93a5295cdd2f63894c8491232bd1225bb444785993a976597e5bb6cc724e94bec4bd2bac912b4a424ce33038784a542c740cb32b2d10a152491349d28ca52bd2b2564e9465029967845c841a64248af45664e49d434ceceb8a52aea5690b1e0ec3)) (br 121 (k 7 16 0xb534676f74c5334fd37266a1b5cb4879524a4e54d1a38b534653271ae243312ccd730d3b27f6d24d3627f6d60531a8895b3caf3dc51e069fb5e4e49da71b14d5a529619ae149566829dc0d2b4fd294864f07061cdd7e8da6640d2183a5e40d21939272fd074bd5e1716669eb5a670336c4ea9b216bc64262f74bd074dd3626369566be35d074be8635d078c894abf213464f13) (br 151 (k 8 17 0x2accb26d43ac9d303207494fc16afb4ceb22a25bd6529caaee57d43a28a8a525ba86c39da625447f2dd434c50e4ed314893331dae0af658c37dc0e4f0f142989f6145bdaa6db1b6c74fcd15b9371455ba6edb27f073ec4fdb6a9b5ebe206a9a7ea2d648914581da529a185797e145aca72b4d55af61c0c6196efb35e4f131ae29cbd3ec5ee55315b830d7e67c0d3f3453193aa31b1ae87a4e898c75253f838db44eb319) (k 8 17 0x17e489332bc5f2fdaf1b4ac8da8f033ecb69d24cab2486bea894d8cc3c90bdc2c49550d196b890b4c69a72a5cdcae98e90b5e2695a4e6786dabd434c4d71325a98e2d6565ed4368c4d270b534676a295f50caad3cb5346264ee4e6bc85ee2bccb524509861693244cc33491330cb5b6ab2bd11334ca790a5490a929fa7ca192149e26c74ae0e44d5319e619ae8d0c346dec8d88b2d4d189a624384495a68982db6193f36d6d6badc9da266bc65278786397af735d271af1b11b6190e6ba4f0f7dca47ba5611bc6abb6d23693cc65341)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x40000000000101004400000000000000000000000000, 0x444004400c4408000000000000000000000000000) :=
(br 148
(br 107 (k 7 19 0x1094ed1b1ee7d917486268391741d375f07726d665b62e8d0af47e2e0fe458c24490f48d1f45d1b3ed5f18a929d19426d3ab121e8d95e51a8451933afb12956d83ca74a30794ed7d591d2556944ae2453ac40ee4db6d3aac93e4a946a12d642234952fc9b22ca359adc43d338b959154b1286420f2a13058ec5) (br 132 (k 8 16 0x2268fa7ea998e87857a545523e8ba1eb18f29d2f56e4fe164db6c15eb297a65c4d8e5f9138fa360952b4995797a8fc4e2e45c8daaf1f11f8ba64276af28d32bd6db4c8fa7e32cdb2f61e18a56c7cbd63bec63a2e6897a7d912cf065d5c98d35394d8aaa62a0a6eda2ed1a0a3aba545523426db68ba7468ab44695abd5b8aba553953479234992b44a932bd69bdc55da62b3239ba5631cbd18e4aa66821966199ed19d8cb31d5346e7f07) (br 97 (k 6 14 0xaf2f52b698a3b4d8e85cdcfb3cd1b33c2f447a8469abdb6a385095edb42cfb5bc5c89a9ea6a8e524cb18f4f5fc9f2fe668dc1c3ed1a142448ca6895adb41d6e52d574dd3b858bd2858b0f) (br 137 (br 62 (k 5 13 0xd145cb30cb579e67d96663a6e8b9b69b11a659f65988f26d176dd7c79b150b) (k 8 19 0x41c85ada62a1c21d6e46af621da685883ced41157a3a569da82cea1eda13e5fced4d50485a1d65ca885a1ca3a676dc08b4b698a8588716e46db50b1692c4cf3acc889664622c57a346b222f3321f02412668da1e43c96274c13a4833116e09d2f4d15bacedb2d61e838bb34dee4cc5095b315058e18259a84b12b468a74a39b69f4395441e765669a2dcd3316725b68243e622be87d650b2369ca836d2363ee77814c50e5f18e2ddee2dc8d3ecc73161e8391f41cf743c4ac89509664cb1d0e690235696f672a5a63175045667298a369969832e8e9da8298946b7242959968d7b82c5168f9394c62ea09a2b72ae3f98eacad290a36d36d9e6af02856ebd0b75ea7c954c52b345ee273375bd5753d8e1b67daf42dcd2caada98a842dcd346a96af8b9214cd3b5060e9b)) (k 7 18 0x3ce6e65a56a7bdd0b46d071a223691a1ebfb6d073dcf3a7841e76cbadc79b1483a76d3ca90734cf3bb91b52cf32bf231ee879e6839325acec5ba469d907021e663b14db1b75f3e92b48c8da568fa1e599e66d9a73bb695f2766dadcc534ec6246f741c53d1a5bc3eb2af2564adee196b76d8c57991b4dc8d98f17698cf53c9fa6650c5c7bc6d3731)))))
(br 133
(k 8 19 0xb29a4e92662e1331746e7e9b965049beb5aa6921ac872534a3491754872a5ad7db48f352d75d4b8a46d0fb2b42a689d284abac9a46d8ad2acb58bba447d8e28db68b9995ea65233125641d17998cf9d836e37372dcc71022cb694ccd274933172b2bcad30f98b0c5a4e99fa9645d1f624acaf2591e48fba64313224a39378ba3691a7e9daca19e8bcad1b48efa19f2b48c91cdd3bac991605691236527e9d9516a6ca99132488d25117a33d1a48932811534dd3b137654c903ad29ecaa97a113b705495a4d25ac5457b752750253f437d9892324689a9e5253b8bcc69b09)
(br 121
(k 8 16 0x7945d2b5355925683891132a32d63f3b2e6c2ac25aa82a78e9206599b7395263e99a0e544c536e362fcc5352dea86a7adb398bb5c4e62e95a0eacb0c26f12a1b2a3eab2b492b748d7505ad22e59a56c52f69b15e6bd0e724e6aa4e69b1327e5066e254c56b9ee1329135cfb4cc6998b4117a59d4e3e282a9c7e5636c9b2f52b9191f4dcd750cf7899656b4a6a82b48bf99941abd245957da4a83a9664599865eba5791435eecaa0a645ed3355d325d4d2d08919a45e9469b398bcc4254a12b6628989da6695a469cbdccf2a69ccdc9ba931741c95a7274e253623f3b1493a553cab42a6cc51a26e7ba3f3b2731319db4afea9d6456a5731a184899e659565095a5e8fa43cc4af20e8bb0da721)
(br 139
(br 144 (k 8 19 0xa78db899aee90e934dc49b8d76a45799e7b9165aba56e0ae4f97e7b99ee947da662cec14d34b1381746774348c1a648ba6266ba7733050e776934964c498948b42b8a66c0de4899ae34c4eb02b731676a193b99af279123b1a66a18f734cc50e2b1f815799e8fd0e7651cb0ced4da7d241a65bac66babfa9169a1ef4d23531335f424ecc344cd7276899aeb10bd1a543de8e453d853494f61472a129e7dc4a9b3916b5f469abf4950c598b72cd3a5eba46c6e65fce5d101d4e8e2468bd488774e543ad348cada459765c57445eafbb16a448da557cd73df2b495e50252539a6867abd1f2f4aba3f392fba95e74331) (br 152 (br 160 (k 6 14 0xa1b6a955b48f97a6295b755f5a11ee7d8d8ded656db1ebe8bdd0ba46daca679ae910bd25742be8d0b6d7d74a645ecd32eeae48a3646d33a9133991439d95e5e923691656d9f67b8722c9d349) (br 202 (k 7 14 0x11b43d332f43915e8f97ba121f9109d2f4d22c923810952ae9d27791349021d25693b4d2574309276a7ea5990dbb6abe629096999e7d81dd36812bcc1285ee4cc4236cf73a47236cf7288b5e8d24256ce7b97b57d13b58b59a722366b59a50957d6dab9d369) (k 8 20 0xbe99e699f67b9658496547cbd74a0469abe4ed81a18db54d5748d6b5eca9d7c5097a57ba284a72e0b0343b2a642ec651b55f65d7b2e6a7d0db6628a1408748e2950e2d4a929c9d230a3475314a7936a4a84c15b943b594953e4643c267555976253d65dab7aa1b4ad4ce4daabed2b83092a64ae876934ae691b4cf5349be84cafa9ce45a9527a26909da3eb9b8284a935554d4312a629d22f4c5489825a5a926d3950d94d25f56b27e3baaadb4ceb4a1aa62ab396a5794cd8150a3e2a68f8bfabce4a1c26cba11752f4a9d94b2eb557d097355d3bc8899a1e6b99e7ba66f20cf578cf5ee844e91b818493317b3913a469224ce05d2744bca06934d))) (br 160 (k 7 14 0x1031226d8db30e4630d6f3b0abb6cb79dabc628afd25693a72a4ed224e48fccc6db524ca7323b6b5cb4b12bd8e9265234acc6b62c4ce569b6ba223e8926752272b4d94333752c5322c9f6bd48899a56e966495da72b1314b176db3dc6398c47a97c30c72455e8fc4d3f918a1c8e7623ebd3a489594319ca362465bb4cc741ccf2928fb5e6e122bd98ebb2f66344e5709) (br 156 (k 8 21 0x2f549123c8a9253d77226a9a9e1238d5bd1f4ce76d329eb1aa6a3dec9daef9757f5235cfa65cb750f7a18a9111ac12249d52612690618fba92441f57a348f30969abe1a6869912a12b91554d2368d7a4861b6c6f5e95f11e47dae6194754e269d9a4348a46ba269da2465d6b69abe99d48899f644dc1a18c369a477a1373b06d91a5713246c3162526ead7b686b9bd47227233e835a648fa069daae690d32347dc893aba92ac11a66399e879ee2349b6d87d255825baf613891d148a1254f5234d5f50d322468fa576d1f458e92a9ea45f95a2fe0643e764acad8fc2713ad18654c7d899a96b95f51ccf28e91b0c7dc4c254a1c4a3ed74895f3574755d432afc133cabd4e13a106d9a69150d1fb1847eaea9ea543287bd89889a3e919d8afc7d7354d1b50d4984d94595492f58a2f565525a653ebe20737526134d) (k 5 6 0x6544ef2a6913bcaa049d8d3652d25b8d3316577d)))))
(br 145 (br 144 (k 7 19 0x32b3b30283d3d7d4c4a38abd7da533cbd9ba662fe679e68655e764dd334ed433497b31543e69a521e67aff43ce90f3de622626bbdd07a4d642dd5f6b4af91a5b9a683d64d228e99c0cf741c9ba669dd64f3a9068ae665d0d334c53b286cea669d9e6b2185345ee83d66937933a9da86c2841e8e67cdcd750d3b1a25a9aef7a4af3890f79dac66f5a989b42a697335d3750d85aca6339) (br 152 (k 6 11 0xbb4e5b70f44cfb3025da26f7109899f6879eead05792650b1d4946dee9b09536e1e7b8f789cac36e1f4f) (br 160 (k 7 14 0x81a3683b5c41eb2c4a72a4abcc327e244d19cb52ccb1223e839eed31669b50d320c599595131320e6b9f62af07a59035185ea648122463aedee23c28cc72f5ee48aedb65348396e8f9967d9ee30ccb4caf4b34aca3b6e266249155e7f09) (k 8 16 0x2f50336d073dc5bb44694c54a91a4eb04839599b90795a7e56565a1a04ac93a28d7a628b268982210a3408db488f23dd5a4498a3935236d75e893b4feca60561a692bbe9447baea6d94763581746b2245836375a57d3bbe8f7a6aca6913ba1aa2c483eacb3b26cc317b13d48d721f3b0aba9ad350cc554d8e7da1e6bc4d221a6b992b62af6a1c4c9b40cc32e6b3a6ea1936d7ac844d94a4abee8aca692bea8aca9928eafb4ab2a87a12bea8d34b3857b9833e56b99a5652b4d1da88fa1f7b5470b591824c8c126585b292b614d389848c2e3d792cc44e564db0a69344a11874911343d0347cb644cd75991f136d74ed66db39)))) (k 7 13 0x2831b40d373ecf727e35e9e46e6e7d9ef312366ba061965babd3135def214252b0b79cad6a19674dd47484d721cbf2de36146bdc24d77b9f71f2b2abada5e559a8895a34afa577d544afaa295e25659ca9a4c42b58668ade430f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x101004400000000000000000000000000, 0x400444004400c4408000000000000000000000000000) :=
(br 178
(br 166 (k 8 17 0x914c41a4511354b092528c894a6475849494dd22bd1649fad244e728c93f52652d15c48d91b28d6391836d0735e132f5a5378c884d24d10d14891984af672424a490682212d10c110612bd5265210f9caa2bd11b9cd26628514a268ca2129ca94654885293329465a22cae2425815e8a35a54117b3913920c64528bd61613291e591181644415ea933142834083092449caa3315e9024e569a4ae23d149265294e54a292b0a34710f494a949930a32ac25851a40af612213491095ea9268ce522c0e348d94991868a92a5227238c8d1524d79c88dcbd6314a48d33191512457aa4d053984b02212bc9d262672db0245b667c25793a4d0b82c4ce57b1708baf61274a725904916469286369cd266375) (br 152 (k 8 16 0x5ec5cd6cfc84a7353253491326292210a36c5cc70dadb4a8b2409594e4851b4b55e8a514260a14b48f474ad46da48bd52425212a48b240e9462a924a9226d2d776773222049130692253b15457a4105aba5392d32f3dd2755e2e948f73ed27848749ef175ed534fcb38d8389224ca5481302bd89a6c252993149121281d689cad294c5c4a62e639b76b505094a917264a730c6d504b55e879a146d2d4c1a4afc43dd21a6d2aca534f) (k 8 17 0x3a56d079c9d1fccd65791378ba3e5ae4e22e68a7f279783c8f4e089444cdb3cd3b12e944c986d15299922e79af4d12f2169a341b691f24e8fb2e68cbc97c3eb3395450b276978a593a3eb69635b46d24eace3599a0a17490b4cee2e4ee82167a4c5e4e0d1cc8955258534985584954cb1317277419cc249bae268a7623717136db344345b743157b8d3c68a874b03aadc9568ad634489265b73b1b6b8d0612332e0c5cbd3456754d4f5c4b8ced41b68b4b3284a8643e73533325ccd19cd9eb252d1b0af128cf42cf32ccc72bd0a5ab44c48d166571d287a955284bd4b27564c6ab34ba4ca581)))
(br 182
(br 166 (br 186 (k 6 11 0x207093a57a4fe934151ca48b4d25238bce4409a279a171911734672a4a168ccac1d2bd4e62e2fece9591b42e9331) (br 78 (k 7 15 0x8bd249929274da55130ab8841d0234ab2a0a87232465fc6e9285c2495c64919b695a82284dc8c62e0c399c5d2b1176b9872342519556921f679c5c4d8fef768ce4579424fd968493fc09932736722da226651aaed730e932928ea9a568b850522409431742e9331) (k 8 19 0xdcce457997290456b8a194a3298a134916494a32424414695a5894211b3948af48ba137127e4ff023148d29eac9ae8991672848b18ca821d2c344c45d33899174ce761d31761ce4609623491b1950460923091d3315e845e12accc52b2571940856e94c10c391a133922e84d042862e85cc42f699e95c16c579625859c8a54268298c6d2b22e9ca569dc6445d0b9987be96360f7d2b5d599fca69242541b895435d514eca39194f9590f2368ca1f3b56445cf35e9a313119a4b5e7248d1746460933398490921241a0981226bd34489a6c095593057a4e4c168c24a55265210959e2ebd1eeacd266285))) (br 152 (k 7 12 0x94e64811b6bd1178f917bf90b53917425af492529da825d49cb6cf78b94ba99173cd419f893c2c6d9ef174a69373091cc999408db2cc4e96a4898373a4869565295e91717cc520c8b95794afe7759d5b44f76412766590a489174a7322650b504f345d02204915d489ad57a274859e6812f4b506940a946da44c1a4afc8b81762e6da44a130692292bea7650c5d024a46dc5d752d57a9b) (k 8 15 0x1535c62f335652728631aa8cee3684a264ed518f8d8d24993a5595450993d049da2e11f8baa6b39434722f4f06d8b966a9d0f3210b9da8ea0d9c26e775345da23227d287995a4b1136578d2b4a14a3a77a5089975912c4faacad57a1af334ed092770f212a7a7757b8893dec93dbc93d8d572168bccc47dae2dca551e4e49eb399a4ca416b175e82fa5bc9d1f5ec5f126253fcc92768989345e6ac8992c493b46820dbb3e64bd2ced11bd6273236cc35e9a3179491b49d0947e9339)))
(br 186
(br 166 (br 152 (k 7 17 0xf742c2b59648f1e3a6ae5090f3cd0b46d7adb0aba3685a1e67c257a1b6bd2c884af5d243ef2d68d33cccf9cc5cac91743e722ccac1235ede67d9ee691663645e72306121668bc6e17491171853a568db5e9222f4d250cd379a162f7a217a690e782274c52f4ad2470210b348b3b116b34f06923ccf7186a78bd8bba45095a49c4885e1da353d6bac89d2f4629a6a4a4459122610d2b9a92aca867321) (k 8 14 0x53d5952429569654d156626293173cdaf3f14f36d0f61a2679cac30aaab0eb26b8c361d95344f265485d3cd7a4cbc24679abe9e20687b0eb24fca540e264dd214fca7af32f293176b8cb345212c69fd272b190bd89aeea79ae2c9a253e9244c40e2e6dd3c8b9e6d112fa7d254a4bd374ad0f30b23acce42f67244a9225691d3cd70e9e09a313ca8e925e9cb448148d4952d048b88596e56c6d43978a5a1f1714aa49824f9a26dcbe3216ea1a928daa32fa09432064dd43e0951c28b34112f51eaea0a86b1d264646491226879b68d8b7979234bef2bd34469a2e8cd267309)) (k 8 18 0x121161524b59b625613899c9571b65baf45ea05995f5492e6a4afbad9884ad3c5eb5a4aa06c494b39d081e74298ce643171175a6437112734e43592fa34eb2312b4933172ce90e84bf5654f98a13472b252662292a56f455d4993c24689225ece489a12abc7c8d9d284a93318bd04316721430d2bd81c850f47c9fc4eb2a8959a49174854924287a2759988dea449ca9579525312268fd66820d23cc8551526e32f093d668ea1a7e22e248d24ae2569243599893f5f6a217e2c98934ab331a4ae2236accdd4322ea4cc6130b))
(br 190
(br 166 (br 198 (k 7 17 0x508a758c840412251ac1a4933094e54105450491ca860c6539acb021828dd25194e6120aaf458942564af6044cc24424991a5a6a1a16911857a35119d2a922f49984a42c0a824d11452569624e9908c2525519ca8242d22a5117979491e4e990854613712134934682213a5485b5346728ca74122448a534ab309a4a820d256962bd8c909604a521341b8874a958118699d664225) (k 8 18 0x8497b19109a4ce43093b529ae525b1c08c34ceb3212422c933311494e440a92bcc65412731353d4a3e8a8c6541ca91b4ed69247190915ed04a4ce612c09492052198842cd3a4ced13624277876558699d6453e5e44e5632ac31854f45e76524fa14a6298256b0d4facc648d93391860cbd238cc245670a908a542693392924e64331d2954ac92268923a484ac469a58635d4e68d644cd8729cd1ac8a5891ae216699dd253908daca72790bf8b94ee9909135545a51797a664cd3b918afe967349848f3242d72435925f098c9514e45b9175a692c4aa309a08c0a669cd24dcb8214899ee6b2c4a7245d6b74c86629d)) (k 8 15 0x45c8daae83c9c8f857a765e922a4c9c50e065eccd1f8b8a49d3272deb1d0cc56c55197893ac689d65e74103696abd524db1322dcdb4e9495ac244eef4a49a24aa962e1491cc9c89a6cb7292c55465e2955979ce44a90245d3236d673324092a74c5c8bd253a2175345d4912f6da2ea4a757e09caf54936c5d362f4952769e25edb21684d4c9ca1317de917705495acc42978249f029885a8693897b2f0d13696a391244c4b2f3ac81ca5e68d64f21e497a623449d3cd673251c93ac72f16b317496325e85d6513bc80e4d224479d083998c5d590f393cbe7321))
(br 194
(br 166 (br 132 (k 7 15 0x13342c9f9ee8bcdd1b0afab8fb35e368bcbc679ae6da0e87a2e1ae850f45e98244e349d97c641ae99c4cf743d1b5bb1248d0fa890343e32698bdb12b721e6dc64a49d2d38bce422e40adc716255f4e92f6357a4e5d2a8d0432da20cb5ba1653a829d2bcb2264752b57b29) (k 8 16 0x4843d2521ee3458c319c9339094994a82d71d2c4890abcd10d790d265218f1722e94c850f9c8b13a539a0d3c90b1aa08c71ee8b43d26242a0d5d0a1143a62ea7987213455e4852f81c4c97a7e9585ae5699b0d3f26713266d7909334fc99a7e0a4d7114d190b929d0f4851965ea938d948cbcbc89c8d2b4a448e26799a3212a30f9cd64344f3ac94ac49d25ad1734533899ae4851312162a1f5934e72a0a44a490a53d8913a52ca441d0f61d6446d6e62b5c99a7f131291e5894ea923d2522dcc5625ae5658989a16422163248c994a513a0aa3951ae61933acb7226645655d246d233cc4ce9eaca964cd1ba4a6ec322e4ce42a9c4ca493f526be4695f4dd3662b5e5381)) (k 8 16 0x14760d0b29f2fb49a4a3a162765ee912fb4b3274ef4b51a61e68796b81c9cc52de5e2d45ab0c9fa951385d642972f42eb24ccb574e8453dd2bcab25665e44e17712923a51f5e5895254a26689949c6c9d1f5ed3facd0434495529e6c4840cf356d1343e4e8f98b2f25f41acce4a3a6e99a9232d1fde890c4d0a15f2710793a6c83b5c16b394cd4bb995f4ce8f1309d6596a5097a20937cea92c3ac831cd193abe62abc2d485b9a859d1475b98a85a4ea0c7c3ecf39392752eeeac9874952ca434cc554e66afa6e9388dadca536e8249cb754c4cd05ad9c89ca831f272a0abc639b6a0b2e52a893349d594a61709))
(br 198
(br 170 (k 8 17 0x1beef1729497d646f444a9672bc99529532748db4beb341127a0acf510acaf67287d3447d27a0b02acd250b1498fa1e1b5993454d20eaba9b490b74ab32a4d062e36dad56617091096d99359d2a564da42d3726c29d5793a1622485254b55bd9da22b26d21236e769514a4d8951a61261b46a61956b52a68abc85272529aea5c7e2e49c44ea644ecf595e8afb5d3b0c745d4a1a2a55bc9c85a3ea5d669329021669b4b62b08f2cccbd17a7af222ee95a52f9b92fa492f524a7a2679ce69a54c93903a78f336d0f13b03315872f25ea1a270bac89d2c4284afa7a9a8fa6e696920c883950af939ae899861cd642865babc93b998329e3ea4a965321) (br 202 (k 7 14 0x13325f611174be764bd864bdae4bd81afd2444d3b348b2daab36911743e76b4e2435e6635e5ee925e8b9a22f445e76b190963a491343d179591b5a5595466f1915791a6655d699792f36e3622ea4cbe3309382242c35648cb5e92849a32914f5dc91cec2353a52c26924291b0824c9d30944c855e9a341) (k 8 17 0x1a115b899aea79a2dace57950442d239b90f95a5e46468e744bd23a794e6893b99ed64230e68a6721a492b59d2152652243b59cd6489a92277b50a15b94faf98b39624267b534d6434ab34936aac959a49e4e9908af0a7ed6e635f8321242acd26525c4d1a0a9485a6e40d179795958e4629e91a2f370bd6d9578ba924ecbe32132568fa489a3c111bafacea7a768c91b59e2f49373b59c845d1ac4aa2bd25ea8dc68217aabc5d5394c24171b4b72c4ab33b908a7c84acd265381272a0881524993a44ef6ae0a923cb1274c84a4a4253ebea8ce412a42a4ca54a525893a44caf329c08c12444c8c2749a23495a48af4595c44895a2454b490812be2e91855e2f2f14fabc8e928c91794a7613d5)))
(br 202
(br 166 (br 78 (k 7 15 0x1b695a2f315a4b49627492f57d0b2be85c5e1242c20c6e621af332631b4fe53491492a8fa208a2309622164b1668d1dca7a569da1697da441d86a7a2f8927697a17491ae59ca4d211b59107acadc89a7698c2cc522e8198a85d246d9ae5398a85ca4b24ecc0cc483a1f131365d9135bb5dd245c74a52c52b2749c4f32121690a52a0aa2d1) (br 210 (k 8 18 0x35d22c49a49dd247913b3e8af3494a48626265af19216978798ba330929284ca490cc44bd1946d69848d756652989290c5a4b0d771eeb0cec94b5d13169585c934b1294e444bd63191d3319086b8d79496930e3284d2531644b2a889d9aebbab32164531425025478230d89564e910f45e7661c642b4692c632509d313236b4a33095e95435c8dc642154a48c2531a48528fa705315092f4a562af27662586ac9ae98a445653150b1c4a48d3c94248a164230d133a4408d242c6440a368cc257a0d) (k 8 14 0x4895a60b62b093142702426d3490412c6324257998af442d613a5894a519a790b4667629e3ccfd294ce2698c8434d5f91a1697839204798b889a12bd1e663b45498c949566622b34994862abcd12841a55e912949da5299947133128cb5c348b33190a82851815a6925057a18a46a32949e494a84bd246420d1814c692a88a12c49190919505315e8d1294acb04d88bd204a329549b4c64accc42c93329504509a25e85948c850a3d))) (br 90 (k 6 10 0x12274c2d27205591096f62e7991f2dd89ccaa34107dc5d0ba497b310af276a3c25596891b4cd99a4ca43ceb274832e66a4ab3272dc89c2e5321) (br 30 (k 7 14 0x1ef172b30b2b21a499566e6564825250956442a657e2925e9a509564994da9f313623128598b71b488b25732639a245cc7346932958485a5251922292592b285b9297a2ee08db22e5235e92691e53b212521c89221532ac9174a612a8d0497ad2aca12565174268225e795a44c616939a63c9a6422677123f2134468cee53bd) (br 210 (k 7 18 0x2370b49c838738dc5c44d59424d325e7f26d0bb893763f5acc8aba3f474cd378b98e688b1c9d59a4ca55113f45f3213fb997e1a4854da575a31d17408aba67174a51f424409831ba4cc481a2e6da36899277993f4c5138592744e5321) (br 222 (k 6 9 0x564215d222e5e9a6d221799accc41a4994a90210b17a0c2422e1d3150bb8885a4f3b4dd4168ca442d2f45c79704d242ccecbdd233acb47e5321) (k 8 17 0x2be93c5c0ec2cc50626e2db2af17b4843c8492a59115b66945f62cc9a22efb1a4ca5512924ed6754c4ccfc8ba1285d26e6102a8eb5991b67ba17495f8693a4348fa60943491445a4d284a0536a7cc429652a489b57c99a7f0b122b4cbc49d5eabc5ca394e8ba7fc917b49e8e9bca494a17493482ce2e85927979a497a057110bd08d7d8b22a494b29748f229531131a49a479e087945ce94a58b21059a49124ca12ce84ce2e97a5349d8aa3411b617e55c2d27084810e4c58b9494fc8ba12770e98b885c5e12bf21684a263a5098ba6c63a2f4f9882c91349264e91124ce6452452b1262dc5998bc2551a0845cdbe0ec56918e6da2f9901d625b68b98f711575064ecc89b42d3784b4415eb7295475664e9dd265245d1b44cdb15e899173464ef329274a6289c2c3ce4e89ca64285))))))
(br 170 (br 148 (br 152 (k 6 12 0x14f0da4ed2b531420e2609429d0f5674a9692ae8fe64dadb2e6ab8da8fc5c34dbd5a62e44ece1b5b6bd08b9a4d2a871349) (k 8 19 0x11330cd74ec5ea76c542c378baa3c9c2bc4c92a5aaf46bc7d49cc899ce8991e6e2486f2266bcc85535c5491b68590b90d3c8598a772169b0c3908716958ea4c1c1cb44fa2d49d0740a49caf0d6d744c68a925ab5a48549d2890e96e2bc9716973b73226579076bd1c5b5927615e10a4a9c4c12c57a35e3ea4e6490e9452732909a39d646b2c49046ba4e133d298b71ac99d4ec43d0b6d98e0e29d1b5a5214b1256425e9a359b4b126909f2ccc75dd59b88c72ec8b986af47e4268a929d9171995ba823eb6d49345214e87a293270b32bd3968a933b44d0a4849d95ed15256a484d11715e5a33bdea943694a5a86910b89674d28d242dc5a21b487a64a52d64da544db448790f35e366241dabdc46f56e69a17676d8a5ac71f16668b2c33c39689b73ba997110a4ea54d167442d073dccf4293a5ad5c5bc7e2f09)) (br 160 (k 6 14 0x74a72a5245594253144c16a3692b09c480eec5891f5bd666e2294e9526f31705660640d3f89a928ba372750f32d8aa2526e32f113aca62f3) (k 8 17 0x17a47d0fccb4a24e8daaeb5c5c36e36b5c2c8ba9245ceef311316edb8b99925474af549859e6bf0c7859b616ab727e84b6e2e9b22e564e92d57b4fc4cc42a69fc9d5f3151f979e6212acadd3134c9b2368fbcc4c6d62e9316d96e174fa23e22eb5993461317c4ce434d43ccac21a733c0af234493ccd79a38792d6999365b98ad2da45b86599e619e7272dcb257ccf3ccf3990b3799784ecbca78a4e66be7999f2744c2fd4f2c8d33185c8451e2e52ea612a98c5ca59c84c527a3ace858ab0b54894ecf3cd790f20a89b9997c8447d213165f39ace8442933aca5e1e8c0d64e88a53a3c9d2a49890f390a95599c94948423669a493381988183a556702bcd26134d09dc7d33858b7a96b4eb58167434d6999a77a53162e2bc5290aac9e4565ae89a2e858d2a1759978f269113314f35289b2dd2f6bba64371))) (br 210 (br 152 (k 5 8 0x18fad0adc49179c8c3acc844251b1227bc84d22896f1b71b42c8b98721c4ab349) (k 8 17 0x1ee5f93f3322f1b14357e2eb0ab32f0a30f260d64749a51bc0c8c45e764bc8190a81b8b5a4ee926893f4bc619af5125f0fac93736d170db32ccf35ee2a4b42a88bdacac32f48e1319322ac89fabccb849134fd59302c31329fc257a30c45f02d767559a4ca450e5281a4615434da4e94ce76154524e98ba673b528a12b48ca92948f2155d2a5618a134422b6329624e905574a52a5898790aaa13144114238ad211653abc972ab62a56b8212345116479314b13e8294d3690c23e9a21487224e249db3ab487d34702295af494892f42cb491b3305246b0ca714e99ad24525e22e765283b91b4f89879abd872529db4d86539692366655346b22b268abca11431335c949293ca94348b21a549b4a450b2117a688b13a519624c4b448cb134952aa248494a1f91ac9b56b61339)) (br 78 (k 7 15 0x3a49929f194a4b8ac2346325e6526b56122f79464bcc8e9309133848e4c273ad0b13d10d18caef51312d0c8445ef234ac2a0a42911578b86928e46166a49a4791c1348f23eba64244d0994e0436d51d6a2e60589a48691458990cc438895a9eb094733346b23c9d25a5c9484b4b621a642a534632625799c868a96822a3711a3194e612484595e663b5) (k 8 16 0x4140af420ae244b044249dc650218a529c99d2d3b962539a489de25a190a947d2129ca42910bbf2612c5a76c4aa290f4453d3f4254994ae2705491e47d27689ec643810bd9c949167624093990921d0921ceaa209549206f331029f125a74321528fa5e8bd164818492198ed42433b27290c4d4a4869e67431114590d38c98371524a4a72a8eb4b8904798492144c5ea92a7ca70222f0952539545814866225f69485294e44eda2d69022b2694e5291e642a513990a829124617a8bcbd23346320cbb4b4652566730925690cc76a85)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x400000101006000000000000000000000000000, 0xc4408400000000000000000000000000) :=
(br 142
(br 116 (k 8 18 0x29f2f4ed3f5ac6ba5f3314a14abf33d26455215797d5541b4a78ee95e9575abdc559508b9a873f036db6434b34b335e8a15d4578ef1552eca55c914cc5eafb21586771725e999af23153a79715662e53a822c62a99a8a96c7c5e89babc97256d367a8e2845eaa547638bd31c286ae34cbdb98d39dc85158b852d152d8fa665152d52d3397bec505338fa5e5053391a5661bac30460af62e2aea1594bd6797e2fd26658eb1f74555e3f0b) (br 140 (k 7 13 0x3ad2331299c7d4718e60dae29e7bccd750af8b9d685d152db0b04a2a5a7badc3dd82ceb1247eeab0b2c65ae65cd1f696669f8f796cbc060e7eeac4af6b6ac34f9699f5eca33ae9629ea906ad13068a27aac9c56369666f3) (br 172 (k 7 14 0xd132cba8d10fabd285e6345461a3752f48d2c4a15b996351751ae242f48d2843d5b8550f515798bd0c5962c2a53c9c42bcf72c4a108d8ba66a79a4fa22e8d22849a3469688452f4d12c472c10b1609e65082349b6092a255427d5044534924488bd1d445509411f562688baa2a2a92a7d114d16091a59) (k 8 16 0x16f412c34f4cd1711722e45a34bdb88454c5511cb047996e6588a529c46893334459a6f417985fbced629e9bbcec25187bd859617d90aa3619782856e5d28c2ccbf2e97af332eea27a1aeb73cc8a88a85b2ec2584f3c085b99775989a4b08cb254a3c0ac541248452f5810cbc08cbb08cb5f66297961799a4a8ac2519974138ea44546d154579564f9463e9d42a8da390af254124522e68a3582488304b72a97445234495087114238add2f3cd615282856e659245862e459a2c125e5997e09717234a31f48b3458247d2d284eb5b8ab65974085415c4fa504aaba982242a0954e232af425afb22d6eb0a5e1c57579a95522845d62e1fceb68a9eb0b047d8b74688da190b17afb2359617a5d9257535624efe7d9c5e61548d60aa4d389))))
(br 117
(br 135 (k 6 12 0xb330cbb2fcd723c8c8af27c3ba6ea3a669e1aeb0d3cfa48d1f4e51623e91d5d61689374ad86c1035e9f23456ae53e9a9cad617b4d4e51648d3b2fcb361adc09347932a6cdcbd20d864c549959af2f) (k 8 14 0x959e643485a2a90a7f233cd6f37246818c35acd1908818f679c857e26cbf5bcbc4851542d7a435821439197e90a572f528919dd475bb1c90a326089994eb731cc191a5e13291a6696a62c131cbf4352181b5c469625994f4ccd11323e8bf688d731e67576083aacf4f34539ba88d18339b589920649b045d97ed133f3397853cd15798ec1a18b32ecd30929c9325e9a6a723c1ef12b2a5ea0853933892669bcbd41caafc4c8bf2bcea2fd4a10e45b04d346a7c579669989d294a95fb5de6132bd3043e932538c7a7a664b17a609dc29cbf5e9124c922610af27d33609a68aa35d22c4b30775e96247966698a568abc5e93a68976a70fa2648b53d8253b5d471f))
(br 107
(br 88 (k 8 20 0x6f15d771fc9f2bccf57c60a7b3f4dcd4a77192332d25a9cc345f4a165c84658c1276a592991b2c94ce52f6194d4e4a3ae846583614e494d352f9992f0d233d232328b294c9194a5154cc99a2a94a42cb2672f3ec3c4849d659765f98226e994cc7d87c7cab1322ec731fca9246ada5ea1abd6e2c2a1e04190992a435b0a8694a726909d348e50cd645352f3b91a7d143c18f68ad1582292549428fa773318250c0caf74c5c2bca3539194ca82998a31329daea8e23f5d23f4f28e4bccd822654f5046f679415dbdc51a5e27254ab3214a52d1574fe0723434c2c55960a190a2a86a1e9490f54b2c972659e1fc90a2ab1a1eaf28d6efb) (br 82 (k 7 15 0xc72fccf10f4bd86559524bd5e47c97c5d7e6796631ca92acb330e8699141579525997648d2f50d86286c32acaf7da8c28576549165155e4ed1f264a12bc579434d4bd57879214b52915e99c8d0d45df6b70b35796e99916618c348d0d47d172a4af2fe06e91f69088b22e4693eaf28d6e559663d93345d7ef3) (br 58 (k 7 13 0x2341c9d244a8c57a5457a5c94a2e8fa32992fc99a5e96a528ca2a7ba7c87a2eb7266264891ddee26296b04cf2bcc381a5230ccf2de2e22ec133cc708960b0c51ade1e15651ba4f333cb790a84619565f982565815b871264a72acc316ebf1595b942c13488be057116e3488e30d421dcbf1f515388c346d64b211738932b72ac2661e8bb0cbf306522068ba52c1246929d) (br 148 (k 7 18 0x21f571335b9665fbcc16e65db5855f555395594e92b3913987a8679a2ec13a47b8cb4e43ed361e30e2e1b63299152508e422443d82799b542304654c92a53552304994e91445d3232a3e9c4c12653a5111fa993e2ae79aa491a668bb04d25d) (br 52 (k 7 17 0x9c9c4f304a3e9ca2a86a43d0347d17ac8abd67122bd1274a72c12442dcf38ba5e564e91dc898f92f87a849546432ec22e9665d91760aa4998c32fe06979ee7d854b1cb330c50adc3fb062e11f4cd6e72a74b328460a5ea98785b9a522a7495868b72fe3299) (br 46 (k 6 16 0x5359647966a93a539144591841f582891c47496e59a54910c3235465f93e5b88fb2c969347f24d52990a9224e94e4aa98a8a4c47d4ca42a1) (br 40 (k 4 6 0x22ee90e4498c2990ab2fcc105a98add329d) (k 8 24 0x43e9e32ac389248554f4651b4090844960a9aa95645c553194e42491748d1f40d524aba4b8a82591d28ca72b8984312c1464e9256e2a0a2471244ac9d297860aa459224e94e42cd662e196539565bba53916474aa4772263ea10e2164414c5520b5129d25ea08424f8cb2ccfa2ccb74687d2348911a611fc936085bc7c61a5f0f1865bc5c2de3e4be1e30e2e254e88d1dd3d508b71263f8c2c12346d22e8787d46a848fa2e5ba75ca0ff595147d2a49ea852a9919659976277333cc871851730d824891743c3291ac14c8618c13a4f38ba5e87860d3c891dcbb8fa35423908f5792e4f96e28a988e40e4fa43caa1944998e2474d05524a83e8e42d565454c52f43cc4ab31750820a738950531165594e93340cf728b170da63a8a7b9458bcc48fcbd2d032aa49d3e84d16a632323e8ba5e9cc3c4ec3416ab23ec653245))))))))
(br 97
(br 135 (br 101 (k 7 17 0x518d6af1fc9f2fc3a91a488a2d1c7f588b15f97a670af3a88a60946508ba55d472fd625e95c8c92f455194cb06266e2af89948519a6a76257671f88cabcbf2ccd2265192e84e9435753499948d12cd1a2857a97139129164e29c9d445234acaaaa7ada16a62992253a274975088d11a1a5329d1fc8b51562b7) (k 8 17 0x5149d93ba7c5ca7a772b29f1948c59d3d15e81d8452d45328c85fc5c9b91c971c695b1c4798e4f97e5797a670a14c97a7117e639eeb25345ea6417eaf284bd4ce642bd652f4a14c8938952662265395268b2f0897da5625297bed2b9c863cbd36a31594c4d7a1a98a6655d6191a334f0a2a623fd5d39a7e2cc596b4e561298d77f24699d9d1e26e3fae649ac4a3284c727d361629b13e839584ba84bb17ab123298a2a9785092e435865691abc3a9325e936c7718710f50d5d43495f6128aacce566c1166292609775729e7dce45fcbcd255d755ad3920c4e8f25198efb4dcb35086888aa247b23cae35a5e53cfefb48d5eb7)) (br 139 (br 116 (k 7 14 0x4855757922369168d1745b9d44b8bf818fe2fda645847c0e9e9d9571fd5eb112e57ada2bd223e8af50a629908d1f4994b9215798e25c979cc8b50af42929cade91818fe11648c0d3b908af0f5752423cb949ca447f0729d52e50a7703ab8aba42af2fc7f22e96157b1a5c3d1fce522e66a51663ea762bcc7aca62c1) (k 8 19 0x7f17c999168f1f650b1ca7a56598fb47abc819a6517822748b34efebf0729a46a234a13ca9a44a3252cfb53e722fc7f31ce50fe8cabc1fc6357a6681a753212e8f3945897a50abcbb31c922b695abc5797ac72eca623ce52ecbf2e9032ecaf31c81a93454c4ce40c5295e50a649ca434f4c4e22ecada567dabc4cafc4cb1cf72f14557a9e9d9655cd4997d0c4b936529124693a688bf53e7634cee2249cb1c38d37639cc4bccc47aec99a74d3508a2a2a1fe7297bec199f7434dd5eb7046a84b15d9a612650a77452af3934c6bd6757d43478fe97ccd034b9374acb35782f51ea12bd8ec1)) (k 7 14 0xc163a632f05ec852b48e5e8abed4702f4919bc85d29c8c7514538d64d91e7d9972197897a72c791a330305153251a94bd97894a85472f5830b2a24dd7f85a665653112d3a9454cc2c63978b192148d0bab9214558f370ea4ccbdf6b7052ba4cb90a322428ccbe1694a2a959c6bf)))
(br 87
(br 162
(k 8 21 0xc13a48ba823dd17538a334cbb06ac13a4fa1a6b722ec13a52ab112f27cb122e87a528cb7296d8c2c5418ba1e8f8bcaca3274cdc4f96297d34a0a1cca45d0343d197285894e439a4911d33106334eb28c9d27d1a86525ed1395151a65fa9ab12847a47c304d3594a4d33a494a3e74aa4ac9a674a527d229194a4a08791bccaa903b9a4913286ab12849a2b3173dd2940d0f4351922e878bc7da06959d296a5286a1e8cd8c45eb28c9d3370c234a824fa1cb34aa649ca9223ecb2dd6223290bcd4325e81a428ca3ecb2dd495355269871adcf35d91f0b34ba8e98c5cb0ab29cd75828d08f947639664659e68ce53250c7338d6e2dccf51d315191f25e51932cf2dcbf7991f2fd0d40dd2a5)
(br 157
(k 7 13 0x1a55b49d9cc7cf73cc3294a28f1f3dcbf798cf2fcbb7497b65a44565eea3a6e98a463cc7bb05593a62a5f8bf294a79a65fba44c9d29cab298b044dac6399a6b78bd5c4ddf61526897b892c62e8f86796e69a349f47d037488fbec9f48ce36589fbede72119ea3a06197214ad0d2b2a4c55ee2baf78fa8c4e8a7d5cc3adb4d4e582344cf5186b48c8f47cfb5b8678c76313a6893246562a323f232cd970f)
(br 172
(k 8 15 0x7da0697a1a94ce52143d511435b890d5d96609294669a3ed434ae7255ca327d7b66de640d4d4ddd35d2aea8a723ed233dce343d6e0fab12728d274d1658ada34469f4d1608bda338927d2f22f57505e63cd374bd0331d2b4a50d749542caa0a5f578ba32304cb2de1e32e423f22e94a1a95a42ab92b2de1e9705fa64bb14d4caf433da547d325da849d28e5e234a52649d2f56e17e9d33cbb29438932a6af5e61c55d164389d54d275290f2435035ecb5c3d3a9965855d7b174ad29455d240c5d4998fd3d5d20687c5d8331)
(br 177 (k 7 14 0x4bd4114345cf32d6a8aab2f4c8aea65839904da65a92fd2b8b9174852bb5915a0e2424a9a60d24245574862e95a2ae91655767e87ca40fbab92263cfcaba93390c7575234b8b8e932c33e2ec781863c0e4645d374bc91a52cb28c81a5ee990879a3c95d0d678c9471976155c609634d2de1f4f) (br 182 (k 7 14 0x1d2a52f48d0f33ee3e81879c7ce352d03918b78ba324e4b787a1c32cbb2fe3e81a468ba1e9d21e91a528cd347d9ee8fa1e23e8d2c5965190374c845dc9f4c865a9afb45d41c4a922e63b97f1747dd25765331) (br 187 (k 7 14 0x19643d6e609d38922e4be468fa3251a1e90dcc60a32a69d29cd74488b790aae87a5c486067ba1e95d1c4c96e6583044ecbc9fba89d456a2aea6455ca5baabb41cca9a2945465e45eaea1975a0aaaa6a645d532288ea490c12dccbbaaaa69c48493054da495152c5292254c852b455d331) (br 192 (k 7 12 0x2349f4ce6448d174c892554d3894a460a9b4923e1c75713671d0d4d608d2a9b0f253214659609b879f7235857b5ace30fb8ba3f435b87d99f892969fa4486d5ca30bb305498b899575498fa1a8ca348fa7c48946abd95e74f) (br 197 (k 8 17 0x304e93cc4bc58ba487b2cc1819c62dda69189d21d57799a54309d5edb13f92d5454b5182128e991d58e2bb1f45eae32ce990a1e28c99246cb22ee910e4ebcf527d090c0d2355e5e33cd33454643d23658bd799d29112dcf946aba4287b6a38d371e646a9cbfb9871adcf33a4aa43e8e38d2ea52ca1332f5949f2dccbba853eea4f91a27ebaaaa648aabaaad0732dca9a234a5103456d68bafa2df15b2a82a6aaa991a54ca42288ea490bd35632df699baacaaa9a7123cccb124a7a2ec15369255c529325fd452b52c54c851574a5331) (br 202 (k 7 16 0x484699c6659463893357121465976111965d345265a8ba3290aa32f1ee71ad681b04265295263e5262e86a32f30f35cd475763e81a2e313034be42e9132a084fabaa0afaa8aaa99ccb92dca9a21e2752bb5a2a99099aba0690aa34d505552ceadaaa69c4921455d218351a490f4fe5331) (br 152 (k 8 17 0x4c8923893e90bccbaacaa8cbc4cb2d4104fd5d4310faeaa28d16b53eea5ad15a8aab2f4c8456ea576faaaa644ca34a5a0e641a6ebc96e54d11a5285ae5e4fa837513f8be9448c756597e9d16fb2aa3154c94d504ba93fd2a6475144922650f0f5bd1f6b7c541dc65a96fb4cdd57d14bbad055534e247999624834d3d1760a9b490799a71f40e7e97aae294991dcbfa8a56a58aaa94912a64222e993062ae9072b7aaed953d9fa965361f29) (k 8 16 0x4bc91adc7da3ecb242e913aabbcc47d21659467489d798c728d372752143f7a144751e669114571766598212a349f5050e30479ea4cb22ee96c4aea8cc74850fe89f4ba92d3e99f28d2143c7e4e55143e8e1f4aba5b9b23365ae8b48f9e6869d23a42c582798b174ef4fa4116e3d8e22de721c53965871799d23a4c153460af5291d4b13e95448e5e2f4cf34cd151a9a12f81a871f4ad1943c87c8d962f4872849d535e67492311aa31623ab2c5357a5093af33a7a29123290a2e58a1e5b8b7689765f863beca72fce343c5fa1e3fb991f40d215450fa3871adcd8aae48bcc7da0690ba4aa38d2ea5)))))))))))
(br 82 (k 8 16 0x1495b8a4a866953552948a4af5e615245c0dd31721e2eb3f43e2e4ea64948b74c91774a9c29d0f28d7a5b98e4ebec5188fdd5325b94b74d045f9a2345464e447e724e4a997b1c9cb3cd12cd32286978b2c5d2f9cd2486cb4266ae99a864ce731f04cd5d8e38d76a15b8b70f24c9224cd52bf08d4be2eb5a66bb7984ce3ebb484b32dcbf74d145cca314e6792ee95d9322e674aec534e95d9525525d475b94725cbb5f88ba3eb728d2f638b7688292b72a6ea38a9a1f54629dd2bb1177496e79afc45d2143eea28c54ba5cabd25e4bd32a6a86c798d3c5e894a6299a470f435192731f09c912acd5ecb175b825cd12fc9d5b91422e8fce57e68a86694c8bb2ccbf2a6bd798bf40c45c5dd33b) (k 8 15 0x1e68d14dac8799675934af422f890e22ed057a1e6bd34aa4598b30daccafc655491528cb35ea642fcb34cba467a0613f2b4dcfb1972140d0d7b88b345333ee1e2670f4ad035f8998da8797ec119ee91824ea6658acab78b834c914ca929484a97e9731c9928dd2bd1d238a822065f994954ca5221ebd32cb32e9292cccb34aa487a56798a9254992362e4a6bac12766233d0324295a52b2bdc5bc5c27d333dd825b9a265c3c79afc4a54d3a4995e8bd2548d26582242879cabd254995493b31a790f4cce33ed033dc575825bc5c45ca1948c146cc68a9b)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,false),(174,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,false),(174,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2.result
