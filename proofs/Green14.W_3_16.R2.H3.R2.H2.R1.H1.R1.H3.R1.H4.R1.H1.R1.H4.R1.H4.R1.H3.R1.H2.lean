import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x400000101004400000000000000000000000000, 0x4000c4408000000000000000000000000000) :=
(br 107
(br 125 (k 6 13 0xc516edb49cc704f99651ad4cf31cc514667b0cbeaa2bb91c0c948b14c8a7dce722ecc7a489521eb136e062d54543e77171422d4a112650a454544844d24722c8db31cd229289cc89f36eb315) (br 139 (k 8 17 0x52d2713a9797e58c4b5d9833331c4898231c9f22cab3cd1218edb3ce9e49c8d33d3683a8448e92799dc14da5982c34fc5fb6d16272489326096a50b0d232ce1e2d50f2c2a7a873938a2c481b693334c64a2a67495dcec3066648ca491b334ed7626660b6cb348d8f1f136284b32c444a6c9f2a93b0f86226e7e294a12d4c52c4b3162629ed414e8a5ad4b3254cf1323492abf3151612152b0c9b33c4d93f52afcc51364fac5222546da4243d6339116be8b3991215298a4e9631928a99d25762fe93d8c59976676382c5123e8b2274d23d8cadcb324ca338160c0ca186097e8b1d2609624c9ec9391a9b2ee0640d43599562529548410677255764d95693ac646978b717e53c41197568c9845f9665ba5e77235b60c297ad4c5167b1a7ea5afde6af) (br 129 (br 144 (k 6 11 0xdca4430a8431cfa45a66244a1618c3c49a434962490c32679d616b2cc964509224094f4cd4a4aba428d024e98a0e4c34cd81528b32bcd24cd6319) (k 8 19 0xac964619a42c7128927679ba44ed24609626952229e4fe675930d8934b3216a61e049dd6591504509492fe64b20b5c4cecc0abaa1544baac67baa3a92a399448b09899dad54130dd233caf5dd5f282f75253f9c9612b29c9d27d27e2d15e3eea4585a94dcfb8115e691966389d5a986911669ba95332350c618de4f59e30ca78eeb9a0e9912459225395b53d91c3c8720e449d21464b98ecb1b667aee9e3085997d7d54461a08893a46796d9b62c50afb5b146cb2ed6a196f35c49c9d35f2ce66514609ec59b2cdb4cc7c61ca5a7a51a04390a34092428d02591840e57e71304b12d7b11879d8a345a1fa35a8579836b4c824df451a2ca5a7eabcec6dc3e9e564c127aa797e6dd8d7521e91a8e304556f6774b276a3a4739137bad158635aa5a7a58ab29d276acacc71514ace966719)) (br 131 (k 6 15 0x464e915e8b050ad4931dcaf2ac5a94acf252c52fde62bcb72c59625c8b61a7c242aeaae4699a865d94361b1c5b8af274a52ac94b14bf79a1e4cd4122d7695) (k 8 17 0x57a662fd2a504ee408af2fccb6d9671f4dc8a92b2f12f2cb12349d244a3f270ee5f9662fca36dca49fa661a4e9224db8ac8c6595e6d8ee4091659c6422ca12056a5f84ec9d86ae8c32fe67211961968fa774f61c61b0f194093b276c399650b0c48cee9e97eb0d744eec2a6a87335983154690c8c874bc50b0d8e48d33264b34a8a7aaf294646098e5297eaea64a79326f2328aa2c2a33955d5d9d8ae98e598d69991e1c1853b235263989951ac64bea76b182519224c8b3499964a52f48d42c322aaaa525854d4e6762c5964bd4230b395fe3f336dc3c99a6e0c16d9024a93e890bb305b64098f4f1dcbf8f8a1c7d3394921938890ef8516a99c8646112a5a769f32cc716263982db8a89548d3332c3ea724c91699b6e1ef7)))))
(br 97
(br 135
(br 125 (k 7 15 0x284d13321aca7b181ed66a231cf24ea64a88529429dd65513c8e4490b533ac64e8f2592c669224b3a966d87224899a88aa2853a36cd222a99ace24a7a7628eb3acaabe0d5f4ee4e14b4ecee2e5165f390f2638fe4b96a5d93b4e93b5967329) (br 129 (k 7 17 0x2949117e59a56918bf93a438905169f8b14c6b4dd0732dc14788fce88f41cfa5156662c64256b0c1d3753ccb3e9335f883a669ea5e91e2d1e41c8f4dd4f50937575335992758d4d5ad4b4cd2faad644657e4794746596314b3959553152b2fe9f39) (k 8 16 0x1334ac244b76892e5e929264b55985eccd2b4ee0ecb4e4298fe58c9894b512624894a8b10eaf4ed322447d5c4b23ca8a28cbf4853d535079483c9328326ea5a87535b4659079d97685e1c2bca329d224091a0f532948af3cb444087d1654221d3d28cbf4c88d3c8bfbd890e1d451fd235dac855e8b2b22f4355495aab274ee722bc5b32d0b15f3b0cb54d0bc3d6632cf03eabcc713e832f6564ed594c56352c55d424ed6348d5e5ed3c2be9f67478a38d6af27cb71fc508fe972529ca75660439a4939da747f22c9113a48a7aaf15ebd5f84ea32448fe9717a6715c4491a68add96db)))
(br 125 (k 7 15 0x17a5194f51d6ea1a771511e62469c9d438ab1c13ec78acac624e95653b8ab3d2f4a46399e97c8d39176a59a6638671e56352c97aecd33b82ceae972d49d52c3c927749b6c734d4231c9125cbb34d7a9dc5c11e2f8fe4f9a6e914adb8b94597a5625f1721d9f03) (br 131 (br 157 (k 6 13 0x2bcbd057b3ccb4f8ee4097a2fda3272a2bb0b3b2d515f9d33345c4ceb2c49d226759624874f4e99394557656315458c9335162f03) (k 8 17 0x99ba4274cb90d9cc5129525d2978d4ba529909f490a444a642a50cf2868d1a753908abd0d2b8a8639569ec8d2f456a240cc134c487328aaa2aed4c95a333d99d6490a2a999214bc40d33d4ba4fa489335454a2a299c8d294644393b151036795757575a9c86b38b03cd453345529ac90e3452916fa999f599097f810d32ecaf908c7999962b32145d2b46606a8ddc9995981db4455334ad0bac917ba8d32bd7e206a534cb54a559909499795316190d0d2f4cd2b4a50b74d144596e5087d114d134869a484e9a45293b595055114949242a15f5511c8306b2c8a82a8cbd212482bcd6309034e98a69d495f0b4873cccf3c9551425b8cf3c87954473595073217e69205414492f2853d28aaab7a1e8da8a8ae5393b594c842eaa47afd21c48c0a8b214f457afe5227c8b524af16a578c262c0c4596a57af5d327)) (br 121 (k 7 12 0x42d034845653390a5681a164cd638ccbc8ca6294a43371664797a5399e33e5615e9f2f69e2d6a727b674de42818bd2ccd314e59996cf1669785c9c3f895a9e4dc9d3e1dc74b02b6a6293a5d1e1824ecbc3ba1ce9484a12f54e1667911e4194ee910653a1d215793112b57a96699dc81dfd7f17) (br 129 (k 8 16 0x2d62ad0e37c9d2f31c2b3895264ea5a5ecf15f65a5e598a7c9d7e2fd899b9372cd8e6845569eadac3596259f21055b2cb393a569b874cdd2723cb36389ea9f271dcc74acb367c8c18b4f6797e16647a9ebf9bc6427d2f1fc8731c1857f234cf508cf45a768f1366797c0f2a13048b4ed1e77a7863d3ee6554c53a4578cc4ea9e6995f3b25eaba665f048a8b5b62d7f4794f5cf2615a2d7e56ce92aebf5fd667052f25f7f4ecbfa9a97d166f17) (k 7 19 0x45cbd31c22ec748493a2cb35094b4bd51484ee2622fe4f2952451aae5dba551485195eb3c122bf5e84ec9da25996e17aa32569767b2c5ba5229f4b4cd5b1ac9b4acb31ab5955e2fd4f9d8a15e9845395715d2b29d5e608fe4584dd4e8c8e2268ae3fabcbfa59a629d7642d2be09dc276922da765e9422f4a15392b2cc52a56a757a349ca8a52545998459a6bf53e777f8b857a9e9da63174be46db))))))
(br 87
(br 152
(k 7 15 0x4fd4522ae94a54948c2b294d74b190ea3d3ca7293418f949979891a5493a459c7e4e9193f49d458b8aeba642f32769b93b8fa5293a4628a9398349246a1a4f293a62e90bdc659665d8b5a9e8ba65b65754f2badb45c7232cbb5ad4f36c9236f122b2db34845a2e28ed6db33e530f)
(br 147
(k 7 13 0x12991a76cb4acd30cb5597e6996b678cf4ee0e2cccb31cd39187d624e91848b1d2b590c0d1720651a9623f03345965b890c1ca34dcb715646f71665e8cb1463bace3e32e0632cd30fc97838550fe4629cb590a2ef312f1a2cf6597e25281b2e0f0f)
(br 157
(k 8 20 0x1234a481c85192334520e87c54aba0e455211575c537959364dee62dacf234cb839f6b223f6b41d572ae43e0f29d4883ca7122566d97e94c3d211a67bc7e7247d0740dd20fa9cca494e248aba4c35d0a3d143d276328aa468fae61ef1f48c65c1c6d9968399f0f40eba991b190aba8a89128d2143cfa4850f2990f55c8a41d0f244c243d334f107679ee5f96e65ad459ac6919461155e96edb2fc308ee9eaedee3dd96176599970f1671f6782459ebb2fc91b2e0ed10a4c8d6321eabacd436d8cf81a0e52c9196e6793655a07390c526c8d2dccf07a399ce24993a5ee166db40d075f84d97edb33da717)
(br 172 (k 7 14 0x90aa32350c5ae3e9fa6e97a564dcc547e468cc0c8c916db20695a528c84396acf28e3ef30a325e3e9492f4dd6b56e42f71236d97e639ee5bc3c83a1e20679dcc83a066bb591f43d2923f2b45441e5791ae8c3c3d0768879c7e8345) (br 177 (k 7 15 0x5d859a87456d8a794ea1b6cb3639a667c5d1f48ca791f50cbdaae5ad3e2e9f9459791791bcc33e9e33cb519f7b31ca1a924cae2b0a83458b867d3d1f97a561619cd3c8b1622c8e2b566589908c78c92191c0c7b99f0f) (br 182 (k 7 15 0x4648ba0e0b59cade9fc7d074ad1981a1e8711943e0645cf7525294ad0348d0f6d8c54f9a29d24695a067be3c43e734d0f35262e838cf31d074fe325252b3a606206a1a1cb38f9191b68bcad0350e1f45) (br 187 (k 6 15 0x4e56f4fe3e97a5691a3217ca190aa3031362428ca2b4b69976919970720e40d2990a2af72067ba5691c3c34cbb32e0e36dee575214ad1752519818aeae32b4a61f45) (br 192 (k 6 13 0x79c5d1f10747da67996b34e071923e50e0e87ca4234cf8ba1e8fa2a528beadea2a7b7316a4e95479d1c978c852cee4699f1743d1f29690c67123cd2352d0f9492352e934f) (br 197 (k 7 15 0x296aec0d233cc91a1e1b7ab308f334d4655c81d754725d9e2535d469f44e8f316acf17a61234fa5512174867c5d2b10ebaa8290c7d0f9c90352d2345692910cf23cbf31e062fdb69192345d4779a949096159cbf8b97340e56ad881a1c5b17e68c863e34ccf31d1f4fd371a70743d038c82362e8fbccf72b6a1c1d0f94aa21ee5fc7c69c1c53d0f2b4a5157488ba568cc0cf35ce9345) (br 207 (k 7 14 0x34cf73cc33e069597640da628cb5798bb7b846c849d6da1e7d13a4a4748f3a93e954485d233d2b47d0f09b81b6ca33ce7252d0748d15a4a4431cbf43e0640d2b50ca36da462eccf2fc9128cb579a94a1943879437ba0e47d1716b8ba5749264b5a565d97e6dc646da3e95ba60651ca1c5c8ba5626632ae9d2a0c0da647d212868f8b54be43390db8fca48ba069599e8fc65e745) (k 8 20 0xd324287c0d230952f6aef30a8e443ccdb0feeaa0a92b8afba9b9aaa45529da890ba487a438937a90a1f39352aaca443e73d1ae94945d394a519454699b7212070fa390f55cb54b9f4509a25893a31ccb34cf35fccf1848d106699e6873e954d4a3e8a8871429d5345854d81a972143e7211a67c5d074bd2b47d157482ad2d23456929121e33cf3b98bb3ccaa3cd2ba38db4ba9434cbb32e0e7b84ca73175060636d070d32fe2e5aa82f31b70f2ca95ab645e32a49d25aa83034b9074bc79c7cdb2870f29f03506e640d6b3dd0f45d4b20695991a5c6421d378f94f90ba4b5a9b29a38b8c7c2a9226296b211733dd5b50e3e383435ae2e9590387ce423f9dd4b42b8ca6bb45)))))))))))
(br 147
(br 82
(k 6 12 0x2d674accab50c2c2ce171f18e5fc1c459566298e31ce9598992cca32accf5fc0c5f96ef70a316e599e45522d3f63bec5a94e4d8a359956f3)
(br 72
(k 8 16 0x1034dd2b26c6792e6890747d0f3ed3e629422c4b516469217494e57acb19e19f0b3ed7a62a8c659467d9eea71073ed032f4f765aac2849727c9b29d6a518992429f132a35e9033dcbd55bcc2069f274a32858a659561648b9a49922e1eaeb395eb4c91889266168b8d34fe0e8785528e063cb1c65851b2e1612a4597b0b6790b4ec9f698ab7b85eaaed32ae2e53cb54cc639a655c5c7496aa0a67072b2aa96ac49d3211463790e859571f819031ec40d9e3db2e1ebf)
(br 62 (k 6 11 0x23f033cd0b41ca72cc90a068ba0ed31033dd466992ecf0fb23e2e2d4992261687b1c4793e5390341ca727d9641cd33ed172a30363966216a331cd33dd1741d9e9b) (br 57 (k 6 12 0x6798f0b19e9dc7d151a667c1d1743c95bdc1549f22c79639ee69a5efb1965199ef324648e068b8cb33d2b859e6156c73ccf77d90304d2b3cc6727e0e9b) (br 52 (k 6 13 0x16e5fa067ba2a8391729e42d30d15996e55b1cf311228471224791b42d8da9d304c714850a5c791fc3c94244b1ca4a5253b076231d3231da29b) (br 47 (k 8 17 0x224794e5291a25a879284810c915234b502d644489d1e47e40cd640d17b98b42fe9274a8294a722849d2d6b25525218eb5345124ce042ccee50a0665d144ca5274cc44496a4eaea8a8f740c63c2c5ac850743c469422e8b2609a2388f22d07a12a2a5a816b2224593a5391e5291822c9d23cd648219f0318eb3242d33cc639a64eea4aa0ee4f98e4a81258a25991640f455d896b29564790f3aca670242cab3ecb322e9d9f6d312a629a660bcc4fd6a5f95703a28d345cf743c60bce6287) (br 42 (k 6 12 0x8923c8d1a665a84a70b22d47b34cb744a744b8f2448e24689722c7f5098e688a760863a256a2253a9b) (br 37 (k 8 13 0x28a24591e52913a5a9122848d2745a2d460d5c85a067ba2aa331d0f43db44ca827d9a21756a1c4e91e48242c45c0cfb285361746507a608f28709450c54b52340a33c3b9422750e6b13a3c8a4798a73ed41344b543dcc23532508e2a487174e245b590ab2c52e458fe518996386722cf75a8c76085aa84448a4cb18250a5c85a2b731124c9d2814dd147b9e632cf74d8c12c8721968fa649242d1f43cf355e52306922f45d3149523459184712d5d331) (br 32 (k 6 14 0x224593a4790f287ce529081248e268a72608d12c9d23cd645a983450b23c88a6896b8125274cc46396e33e763ecb5819295e9961dc5ac0ccba2889c0a629b) (k 8 17 0x204b5274a1216699f6799ee8a8d12d64283a1e873124b90247d1516b2141d0f438dc29da6798f33ed334d89d304c734c50a7681a6cd60fe4da6471234a11124f9329d06d19532508e21c5d359c48f340c8a899504fb29cd12d6b22e9075ba1ee62fc9b11a4e829ace2431eda4bccf4d9ac6e42d0f4568e2d08fa247128712248b23c87916421a4a5253cfb29cd12d41ad3268a6eb3810c73b86f064992d48d508c7819961b42648d1b5a68b1fc6291aa331c50902448cb2acb77b80ab518ec1439034ccf31f6699e641cf34da5c508ee34c97439ac254f21c8b24493274a0495a53471b89b146819e6599034de7c3c932291426296a60dcc94d1c5b4522e879ee7989d304b216653982992491743cf355e523069234cf73cdd21f67ba2e994a44cba53731))))))))))
(br 152
(k 8 18 0x555d49d484515421a563a84d2166a128c732909d28d7e3337523f45638b32fd6a990a152cd3491215d946389325aba4878db22dee2f5f607d538ca52b1c87a2a8bafcbd17e65ad53229c5ebec6397e5ea647217b0f48c16b939fafa2fe1f1f17b17cc86396a99248bd17e4c92a5089f5a97b5917e5e9a4b22fc90a46f736c8f9269d9965aa46fb12b0b45dd21437b9f679c552342c256bb33cc72d4bf8ba2b4522b4ba4a44c11ee6da7e9ba5e799150a5349b6609421cd14287329917ae98b8a194a4626f294bd2b27f178584be168bba6429b)
(br 82 (br 167 (k 8 18 0x978f8fc6395490a32811e650c4cce4e9205198f93494a723111951de685e3c134c2ca5398fa1e909755b6337323e94933811f685ae68c91f74d9436cf38f9a47da0e3ce2e13ebb36ca331c978fd244b8aab9a8ea1a6697a5687a421e4552d48b58d3f8c8bf4caa217d7d22d51a492141d0b36dd3031f64d98e539565b8c72c5b6a12329ba5295a464fe2e8fa0e2ed3340dee232bf799f6274a32ecd12fdb73b) (br 172 (k 7 16 0x19e7bad42d59e7d36c9917e5596e5ab446d90779ccc5bbec2d4508be5ba7640d63b9a56fb132d120ea1b03331b64ca73418f8689f71f41e5229cbf41cd116a68cad332072f20f298786de1c795ad338c89129cb51e69db464345) (br 177 (k 7 19 0x176bf8bb6c2cdb70f40d0b3ec42d7ef309143ca3d28995ab3c22e2e254a352df69985fd25b67b8a4c5c8b2d5715ad5150606978f736d03959322dd037495747e520bfa5a66b9a57494a616615613a52990a1e43c63ad70322e2cca38fbce3345) (br 182 (k 7 10 0x2dc99aec9123e8185bce5ee799f645d19c0a7499a1e48947bd20e17ea59633f679f67bad4878e98599e83917798c741c6dc3d1622e8fae74922e8fc64e9ba8db5846d97e58985b8ca4e99f90341d1f3a5ef45) (br 187 (k 6 13 0x16a8b9a2cf22e7b9a25bb6cfb1f68391747c971b7194e4e9ba9394a4621666dc5d333ecf24a67e645614a547204e97baa345) (br 192 (k 6 9 0x47d43051bcd3fab8b54cd3f81c649118725e2e61e328f94b2cea9c7d19baaa3490cf36e323ed659494b546933b) (k 8 18 0x11f585212428fce52923e81c64c3aa3491038b9752ce3e908bac7d6524cb5a667940c8b4fe320e285c7d21748c3b527bd954d23f859487dc2cb322d875469259573206339034cd6b3c9169fc6490ba4b2a9ac29ef2921659916c3aa349e39cc5963e908a0c7d21748c3c5e922876553585526521dc7922d034fe328704dd4bbab0f492662e52573949038c90390a6c27ea8ad59e2d5ee19eb52c4c52acb33e9b64c8cf16e45b6c5ba465abdda22ec912d53f1225aafc9cae29d0a1aecab40e72b8bde2e09fafe2e79a1e8fb6cf7998c52dc9d28cab2ccf336df73b266a5a7e4cd4bde961555659c9615c642a8899c7d4918e932848f91747e924c9173456b8c9d37523e87a52525870cfbac65298bad64ca6679126a48db81a2d3f2068f88a87a9a90a8e949d2f75468b8b))))))) (k 6 13 0x42d1517e859f71713785a2a91a2e7db3c7dadc5a9f6257590cfb5a9e79d24e98aa66949230bfaccdd4f4ccd12d6421f667a24a49a4792867dce4993a4bf8bbdc3e96a7b8f35f9565b99667a2f07)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x400101006000000400000000000000000000, 0x4000400c4408400000000000000000000000000) :=
(br 116 (k 7 19 0x11b142484a92859e972aceb28d1f29c5487da3ea967abcad21ab103babca367acc1fca14b8e25794654850a5caf28d9eb722e23e8b45ca75b8a359b5c6b9164b93e67a12538a74256e47c9721259b3e16bb11348ceb42d6e2f45babc918b9aec313b4ce2ec489347e164d8a91dd6ebf) (br 121 (k 8 17 0x7d344fb0b0af55729d895b869236daa8da41755bcc56d546d3a92a3990e2679f6a9871584855b937595e4669465694e5987da2f5713daf29c4295f995b8bb33e865f93322ca7664451ae5fb3281a8912791a229a650f74fe5a57e655729d6e2dccf344bfb6871214ad2fd37290952256e589665d89b3ed9e2db176257e4ed2d47d512dcb368aa414ef75ea2e2a55e5896645d6e6b881c5ca75f94529d9e12ebf2b4b32dda319) (br 141 (k 7 18 0x5d5650c3c49c5611a2c3a82436d34d19a5fa14ad19e535ae22c40984d2aaad1284b114242a256e2fe17292aa908cf2ec29eaa30a62a0adc8db4885949a45353b5952d4c555263a515b6d5b8852dce32b6865f8bf33e1655575a885692ab71c47f42e52449e42cd9e44c835e88b2256e13b59d0a3d96f175f90324caf68aa4959294fd2b679434cd3b4ae2e2fd514ae5f09) (br 86 (k 7 13 0x8727e8ba3f431174ed6e469994ee865c6a32f0a2a5ab6aa379b8baa07246de70a90d34254813ad215b91a204a6c87128919a12912254f218e459461497e812f50a534d11c67dd0c8b9ee9b12b0ba28a290ab76256d25b0bc2ca4215025e9a22ecbd2dcc728aaca6646c5e86b087ba2fa55d65f19) (br 91 (br 166 (k 7 17 0xa70a57a810294098440e14d88c253c845195ed12429f95ea112d2f477215023450d388bd50c24b1142578a2aaaa1adaa8dc4bf11485ab2285038515ea8c36f255c7b29cbf848b6aab21949e46255e26921429422bca18492134652891a25ec642f4af8ba462f616759eea9) (br 151 (k 7 13 0x9fd941e76266d552d54455d095162e689437d91761dd48c8fb30ce38922e3199e558a92ae5a556765e8ab4ed2d2f4e3611454cd518f87528b299695655d451967625d425d13f4854555e2e3ae122f5f685176b090aa7) (k 8 19 0x2535527f6534a66da5412b2948d2849524497e0529b38d591a5092a48946686852d2a09655144d9125fd5d0b932aab4b0a4fecaa0965545451363b9125f94f5742dfc9f985694c2e34cdaba5a2671747c40a1a5e882549125f94f57429651e485465451a82a99b5728a224bf29eae85bfe7484a7e909094b58d212cd14e8521221ab929565094646b892dab4a8215268d573aec8a8d94a1bf921428952a50d34521c493f13babccd2d4878a2f2c4d576a6768a5d2168fa2e45e7e758bc9e4a919eb88ea42a2e892868bc26af75226858715d62e7d8bf2762ee2e712528ba76509744d97e85abdac5799e6ba8e8b93751d3348ceb42ca3a76cf266f745eaf61))) (k 7 17 0xa7a3ec723e75b5c55d1f3460695a1691b3c54a32a88d73dcfb122244b18c912948cf2fd17345528fa695113334517548fe3aca38cd347e1523f9223ed474d29823e8622479a89138cd34ce2c218663ac309a1a528f2342f69abac646a1537b50c54942288f3512eb192e8c32aca933cbf152bd1765e986a33887dd0c8d25b19544a91523aa525ea8cf612e5194ebd35c51b1ccd2fd0b2f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10002001004000004000000000000000000000, 0x4000004101c4109401400000000000000000000000) :=
(br 101
(br 112 (k 7 16 0x4fd210a74dc84d5d2f699761f684a7d2f1f46cd09b649d3747ed62eca3dd91fd890930f4e4bd1f49f3a57555c48bbbf8972ede6a1a36bf2ba42858d2a42c852b0aaf9aa92115295cfc7db4e8a3e6cb071512a26714e9d426aa55465b692f4fd6dc285faaedb3e53fb285519c54d4509a2a370f) (br 97 (k 7 14 0x4e8d13952166a467f1cca30811bc93728a3689f228acd0fe8ca74ab87f4666e93a8c939472f3cd3f0f2d440a121a23284f9373740b9455214689b6756684dd0f72a04b11d53a394f95aadc90932589f246d43215b6bf0a2a2b211d4f93454627d3a4856b07) (br 132 (k 7 13 0x3352a5ab1ca72fc2aa87335ca5a87db94c72d6fa0d13950e5aa54bab70a7398be4d821cfe3c9529533ac0b94b35ba644f41bd0f50d6f552d5152aa5aa2a996388a92ab724da27510e2f8ea4c93609972b356e9f066b9473ab8f727c63a1e7b90f571ef4346eaa554652d585b68b6a64756145f9ef559682645abe88ae51d6baf9) (br 102 (k 8 21 0x7baacbf24c55a7c688c247d3d5f5ca25541a286f42868d94e53282d1cd6ab70c2689ca3948a5a8e5d6bcc07f2c8a24b93a15ca847f5247ef244a86c8a7a8993ee51caab0592249772bccd1b28f310230b949522863a04954ad6a9908a688ca5a826e8cadcab3f8c20d63bd5c1953cd34ad414b8f2e52d5325d27a33a5c50ad1099408671cda2db12746da2ab0f76892af3aa85bb1c813ccdb968a0b1c7b8cea1a7ad11321e48928d4e999a2db18e19c9d68aac6892af3b288113649b456a7527e90941099345414a8ab6d4ee5aae88514e8902a1e89a168ba3aa04539e499aa8814b53d574891141fc79ab8f695a6541112a772859146811025192679a24aaa656af90c24e8eaa0a8ab1) (k 7 18 0x938b336e3e97adc5b8deafbdc5b8de2de5e7c9b6c726ea0a7a9382064eb71d48d24c9f24edb2acb1ac9413ec31ce5408ea6894e58c9c820a72d64e753e4b12a8bb28c8d29cf324c53a7cdb12e63a64b1a28c71f6f716a4c963279d8f727e36d534fed68d9e72798a1c2c64e83a56a287c9544f64f5916345aa83796a551054550a865156d1546393ea150e261a24c902db3e463a86ab152f327e629b)))))
(br 121
(br 97 (k 7 19 0x8b28c21f49aaada9ea2a29cbf41d0f256a3118e514a449c3655b5454573a2dc69c1cbfd587cd97021cce1167ab146239692743cd3b98b746d0f0d63ca9d0734ca3aba1493a5e38d3e4de1e5fcec17e6f2dd59428fc3ed3b5b8fb38e1e4bc51a7e0e45cf95f96c3f9a614f51a7e0e28d4e41d372ccaba774f27c669165ddfd6e28d7e7711e5293e87885274b52cd6ea1) (br 105 (k 7 19 0x4cc7cfb2d90ab724d3b4ac4293ebf344132a0b95213463e47e9e9782dad4d5d2fa28979fa6e4dd3f1f53e2e7b91f958b728c4aa5e0e45d074f52b28a3ac857ecd28ab294552a2b311215b89f9469092f1f41d9a39c9c47d2b8b9ee8383692e3bc5caa94b2112e51a7ca95f91e45c8b2a576e1) (k 8 18 0x22628d4ab30a352d3e878a316b0f1160813fa946d6887ca4d6a8793ef725d66cd29c49d135aa6254839ac64588b5649793a368784622d5950d172dc7c39545408ea850e64586f22eb28b9dc1dce551502308e54c91258a4c11690cfd512da90d0493d163e4da8634521899175152183a6e99cb59ab709b98883a2e771672d13716d6e8792e59c7c5ba1e5992e932859a53aec13f43d1b8ba6653a5c53a8c3aaec4989a43ad5c216a8912d214b5aa92d28e8a811e45aa8a4a93e95a659a24c8513e9712d8b9f259926bb28d4abf)))
(br 131
(br 112 (k 5 10 0xfb186ef3dc61b4ca9052a8c40ad5266188b699522d5652aaef30cd3429172a63ebf) (br 97 (k 8 17 0x29e9ba86d38bf5265eb7893564a5aba8c4ea2c498a114647164ee1551e53aec514a5595773f25e302753e4812aa8ad64485135091ea18ef26c9f23eaaa5c1853a141aca7429a34913e2391647cb411e6b529f2468c228ceaa12589da8d4514759484a8b32c39a248e5b13ce851a249f26c42a568b3441165a3b8ea5a90a8110244a859a29c794cb1d1b0d19fa5e0f33f4bd8e25ea7de555538518f24cb1cd14797ed3145b2ae64fd2f133459692611e9fb1e76fb04491e539368506718d3e979de3796e3991ea116d8e22aa0b1d49285168d92618ecd46d6ae3) (k 8 21 0x398bec70772858eb72c4bf08b0689ad4a3b92f27cef5092d2faac50b02b6a7af96396a5d8978eeb7699625fc4c2554a549a34f047c5f3bd56a512d50d4af96396a5d97e58cec7c9622aaa2b1cb1529ee294b16997f2717e8727e1325b7798e3b8a542a3e4b53f485a61162d47529d32c72dcbb10abf09963a56f738c3ba5a5b97669b4429499639c669a855614e2055651b1cbb2fc5dbbdf20a5699c677d5434cef38c8a52d1562cd1c6778992849d89996a924554550adc9dbe58e5d9269b)))
(br 141
(k 7 16 0x459471f53b6d172ccab1532cd438fa5ab70857094a5b9624c496b84a56dafc5b88ba1ecd6db442cc9345ca1668bf45dc2bb1665f9c6a1a32c30e566a1213b8fb3452a7f310a58fc24c35b95723c9728e4e3850930d7e524a18bb4c2cd4366866a4eb736ca5688e12957ef704588547d66b724c5b94e71a642869edb2aa9eac49db959a29e9db350e16650b35360e55b94acd2fe125753d6150f2edc2ef)
(br 161
(k 8 17 0xa794aef2dca70e144e3e8b9268712e1771f5b8a7aa651a57554f4c6a56b8d14aaa7a24d6e5394659b95decd066aedded11025b94a498e1294ab428e156487a4a761764ba66e14c4a56dafc5d94e5184cd9aa493aa59fc4de5aa492650a7e8b0a596a9250937ab95761cbf4dca799a8c11d772dd3745d262dd42bb4eddec312d84a764c99a214a1528a51d43f0eaa128a854ed864edf23e4a155d494b443ab289c7db6c70e54ae7eb1aae3bcbf518bf2dd2e08726d6f094c4a2a62a53344393698b6c4f542b2a927ca76276e59691ac363b8c3bd1761917688a2ac698a2e9fd957318684a6e4267f2d63a76fb1429684990996a76b716549a5aa712696942bb14ab36684d9ca66adca536da21f23a90944e5a50a923ed139dadc429f28d1669936d8e0951d4aaad5264287596b84992c449a957ef7)
(br 181 (br 151 (k 8 20 0x1ef4553d374f53328a3d95569a2a4c54528a8d1ca68a8aa50cd53d4552b6ce14290f3dcef17e66a8a9894a469c2851188530c3bd3f42b847e26c872349918e5fa949f9dec28ef50b0c77952e1268c329442b6ce12dd9444d27386aa5e68a8c9099ea2a061d568a99c4c0c261d14a3aaa2ac8cad374f54238cd32dec32ec46555452d515186335f230dc2851f8cd4248723499294f9384b10db3beb2b7b0c9a36cf9384c311595a7aa12dd5c4f54561a9e34e622fdc3490f7a2a969ba7a1869ed150944eae142cd4c513c7898b0ca53356351513b28aaa7aa2b0d31a4a4c668db5f9a25d8a74dd132fd861871329cbf26edb6391352537719ee2ec5d946c37dcb4668c7898ef849c31f) (k 6 14 0xaaada8aabb370811d48d5650a54cf48b93745d3e45cf7a79df1346423e6e4d9de8c96d4927a93a6e9fadf2d1c669a4c53cb344db631dc71f)) (br 151 (br 138 (k 6 12 0x34cb12f2aa8821d48d2a85a5568a36e62c349c779ee4c5b65897668a6c31ce55b956519de589ee8718709) (br 150 (k 8 17 0x1452c4f92aaaeb85093345899a7cb958516e618caa2a12255627c9591954570e5429258b851321c9b31ccd2de8a334ca26d094a88fb35ca5d061d653b49c8b9f251a6690b34acb86aa424e1c29d4395861424ccf59a2b2c320872cf51fa28bf34c5555d6db0ccd70d94a29a2708c34ece14266e19f6998e53933455dca2d8ce14263e1b677e14aab3b5d2543591e8fb94d1898484955bb4c7925ca32ecd17d99547d996255d5e54959632a5) (br 158 (k 6 15 0x1769b14993aaeaea7e8c91a16a75234aa24d852fe8a98b0c58cd3a2c4c508a15953b878e53e64e5967e264b1a2b349d9428fb84dcab6ac90a30e8a47f0a5a8c32ac993e5cb09) (br 162 (k 7 15 0x71a4c549b677a846db23736144ec77b387724eaa5550a16b5562d8f67542625b95757156591b9b0b2b1174acefabd3cfb322dea9f650a94992b684a950cc4699ee30cc72fdde45d4f95d240a11348552adda65a8ab36d8e28d7e1a6b738cef2f90e2dcb11e56354436cb7ceb959a31ca32ec872d4bf3ee1238dc31f) (k 8 18 0x29e719de7d85a20b0d2724f133349d83e69ebbb34e14ed31a5adeb193b55d63878a09a71329ea124d3b524fb9987da1531285494ee4e069d658666a3ea7a629dd2d631f6a4ccca4a7727de93b58c6191f4ed4b1349c8f9262d4d19daca2d54299b347ca93311de559f67197e69986e1a88b1aeea0c7d4949e4355089d55de7b92b3ec52aca5acc45c6ca52de4ceb3634d7e54d545a9ca1c38f5f6aa3f1de3e4a9aa96a72936764c4e1a482d6b2c32956318652cc5131cb09262cd498619a66899a227571273b526aa22755daa9498b3a309134c4e1aa9d452ac670a138514a89a62295c266d947099ab55093b5dd6353cca96ab2cc4872c669c4d57484c29f27d8f972c263f5d))))) (k 8 18 0x21e9f8e69992e2cc974fc216aa4aaca2d9cb3377b347f02c9dc5b24d9a14e4bb34a56daec07724cb247942ef29e9fc5d76142ef8790f44e4e3fb0c335279ba2649e3e266bb30cab225de59b1c53d3b9ea928c859956c7274bb068a46b32ad0a49b3626f7084a2ea523e9d91f23cef45d4242c4c5090a96a2e9b0acc263e8b91e876384fe6e77a2ec749d86e328aaa836d2145eaac684c90220d153f2f293d04b2a9f3d72c7cb32ab374643463e2690b1366872b3612554ae9ca4b64268a6e9f9422690b1f117a2d245090b1313b72c654a08f72aab3749d1744d86d3))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10002001004000000000000000000000000000, 0x4000004101c4109401404010040100000000000000) :=
(br 46
(br 216
(br 206 (br 101 (k 6 15 0x20416545555c8b82989a4f98484c555849a489212814d91b70aa4399094c52744d529a8a94d4fa4d5027c8ea2aca32a51246b4446a5acd12d899a67099ab1) (k 8 16 0x17e9ba4ccf47d2d0d347d57bc8d3292f7aa8a53971a4ec84c7efa28aab36eca2ac932fcb13162a2565a12669a8d093dce55245599f65127154b4f72f2126694947eaa3950fa2a2a334a59684dc9baab1a9f2aa832264dae668aec3363ea4a6e8cb948ba130fab83deaf5516315162669553954b2d4d6fe55d4947c3448952cb6d62768fa1296d5454e349adc42a61266b9686b70b1254a5345313a93b42527728cd424e14c57629298d553587c6c5f89b67875a55a26684a3e54929355528b1294ea47cf9237552b2aad5d496288fb348fc9d13728cf344689f2a4a94aaaf2b8ab2a4b9475c691f4ec47d736294b4523e49b96fa14acf2fc52a26c53345292a72b46ca1d6a90b36797e2fda2a514ac59a893b3cc58a8cf334d116268a565af3)) (k 8 19 0x5fa4d4f4dccf47d2d117505098f89dd55154b626213554b66e3ae922d4d18c828c8bb1a0ca78cd68aec8499ae5a1adc55d495b9554d63e286cd96daca284dd2baba765163f55348e5268e5a497143c87a4f5521266b96ca55c58cec549124256b658a8a0ac4cd968aa9ca4d524a2d94b2c552d51cbc1a6124ed6387a4e26a92335413ecb54268a1135496b45335ca054d56ae6952581ca8549a23a99a4a96355262abd057160549c693b50c5a9f684d153150569be8a91cad10a9348a230887408eab5336ca25475262a4aa4892c4e18a8cd19b3149cfb9aa5acb292282cb4ed6545ca0c7c98a7675aaf49262a0a92ef2928bd0eaa8c8d12628cad5179a870953314662a45e5b1b))
(br 226
(br 158 (k 0 0 0x0) (br 206 (br 154 (k 5 11 0x133344951f6689f2a90b72acc75098a0fb555955327514a29a3312c44493345d522ed0f589a2eb) (br 150 (k 6 11 0x20489384cd1d4b6a267dac4a4955425415494950d5568893d24a4aaaa0b472aa50b12a8425527cd554ad4b1a292a579d1428489345a9aa962c0a93150b1acae249e92e5) (br 138 (k 7 17 0xab20e9f36cb728c4c676aba1249863a6c5b9e7133ac5bc24d224ccb70aa41a27da2e84adceb5da568784d9d6b74f9274259e799814c4519f4ea2ecc732dc2a120e7999e5b8eb4490242579505c2c50fa32dc2aaa8aa49d6b1) (k 8 22 0x15732ca314983ad6ab949979972b25f0f06516552368fa3ad12126a9524589c240d652a3e5495299af314f516ae508eb3cd2741e3e4ae7616e6892757095204cd2a68a93a971f1a2a14ec998c27d9a2cb69844caa70aa4b133434676a57b88fa934549d2119e6896662bcc50a768f28ca49079dadc9dd0d16262a5e257165493a63694863610f33545abadca28aa62b2cb8a2f1b84d54ac8f3459ee69a138d131cc9216695926399368cb848839e65b99684aa43ad5295256a1334285f2425524fe92a5a2df484869384811f58a129573dd1b5886a224d11b4759c2b10f52a2aed10d12aa55495283e92a2aac441e3e7ca7616f17ab862a4a94424fb65a868b6d1411d4816295269450b354a332849b52a295a943cf3a2d94848b306920612b7549121a65d8faa9184895299a628d333562e5)))) (br 131 (k 7 15 0x46ce149d2d4542d4bf45e8ab2a2a688a79f6f93bd17346aa3471a1d755bf8cd44cebb8a0c4d9454b6262852d6685fd152d528b72c5d69f090d152d5283ea3f455552d6685abe517485154b4d18985f926b12945aaddd6bb0a0a9419ca36397e69b851332e8a8aa6b2b) (br 141 (k 6 12 0x4d51f4b4335de58c77a6a8b953693ae6222f3133d1f25aef33d543866255eaa9aa5abb131526ab0f212e5) (k 8 17 0x344f731cbf53c58c7c50a5acf4dc45d098fa924b66e28b1750454c243fad4d1898d18c833cfbb1a0c3ec9bb9a9e68aece5a188312696a3ebb39489a328fa5aa4d5ed6b70d15d90672868aec83394464de5aa2e68897604e584d5d6e8f1731178f9cb4f50d2b4c45fd268a2568ba9345664b1c3c8bd2d27aa84d5946924cb18a94996887d1450a8d4928b6539449c545899a50cb4f643d4b29ea1a62aa9174fa9287d1452a1eaad948499ae51f684a832d15262aae58a5b155bcbca4889ad56f2a47da7965456f244da24de12a085ba8450a54893145baa498a269309b3356e9f1314de128999af90f74de12cf0f766ac48ab86d61c3155b47dcd5554b6fe262a4d1493d55154b65e28c9716e5f99e70aec41d547c99e589c32b21266b9686cb)))))
(br 206
(br 121 (k 8 17 0x19e8daeceb2acbf38422aa29f5415ad2d25b33227175f846e9ea54c527678e165aa42959e65a84459468d8d32ccb728e4e1731f68a8db4a2aaa4a1529072dcbf75a2670b145182ccab31502309134546a5a2254a10262d54a550b344ad3f5269e27745998a5d5d1f18a5fd15498b96ba09f622e4ad14a5c6890b346d266a0d14fbbe9451a695195951468db14a2b827cb32a4a94fbb688fc5cfb44dca19a5fc5ca1a3272cccfb5065a3ece13ad138aac42cd8d52902da88b28d271d45f966eb3342cd526999a7595628d7ea5aa8a5335135f5ca262a52545299ae5b285b9372732cbf2ed311765fbae6ad1) (br 131 (k 8 20 0x65ac455b34a522e308faa114a509f2d10cf52a2ab2893a966a668abced5926c8753c7bb3499aae7bc4c6599f2717e68baeaa19668c4c5899e5fa94aab34ebdb852b1c7f2c458902a3196972aacdd48c733ccd2c4bf32f369f0d1284a9aae34ac899aae7bc4d3e2a4bf2c4c5758509a35566dc46894566996558a53357e336e2831164cc8b5e541149aab1a3ddf23bd8d54a6b45528a9294b148499a82f945c8a9f2d18985894252d5452cb4d1669514fd2d2c4519629f2946698ab775aec89ab29d8a49f2a518ae117e69c4ccd28ccba29453345268a99aaea5c699905faa4c570a26668f92a54952d16fa3848bb34449f2cca92a5346da44ccf3862a1330cf1728cfba2a966b2b) (br 141 (k 6 11 0x284c52c4528a566a4e989d455662a4a8665a3e4ee5a9aaec9895728d1f5245299a54cc6ab0f1a247d194b59a50d1584a4ee5) (br 101 (k 7 15 0xf724e70ccc72984669c2359bd79344aad042856e6698a47d570919a4249b44ccd5b889aa459a84cd6d862c259e2ecbf334c5708cd385636b0ab9a48138552448954b5651d535508e16299a44ce1334fb58e24424aa3a98a314cd72855316da1a4e12c62a555153965a9adfc2fa8aa5b092267d26ce154843adcab5099a4fcd362945469333ed632f0b72fccf385762ed06424c545535959cb43) (br 91 (k 8 16 0x5951523e9da925a57d5bea259d3b52d5b5bd77969ef551d666a12c6afab298a4262b711455299a84b948ac3c629a22959a14c4d9bc62c24d12ab8d4f86998a669a3554184d9bc66a273345cd15d884aa4b172923345174261f5721266866d44e53dc394f752a122259b57aa949b68a12a4bb19475054e55552853e3a976a53965a17651a84a91d4b18aa6b7f0b3d96aa8a9ca4dd1996a928f93752493c7d1909b38d4f2a6ab13abdac5554f345b75d884d5506113335a22869ebb0d15d99a83bf875a12668eb554d6e2334295a254c25cb43) (k 8 16 0xbf33c72cdc5097f4f1d71f0bb345b6678bb70956528a921ea55f8e5628c55882c68b1f18a4d332849ee729dc52e8299a1268a4c7298b49284aa9cb2d19e6dd94509c2629626dacb15518a925c9b284ab294bf31462ac43b89a2c4db49a3e508e5968a18a8cf36ecaa33dcbc50a5a8f8a32851f14ada8bbaaa8a72cb496c545d97e62d965f6b0d177a3e7b8d16792b1d4e51367094abb33484a7e72aca8ab143dccf4cd46b10e129576668cf334d358909629ee5f57))))))
(br 131 (k 8 19 0x7d22693a5aa5334256a293a2ae10bfa2a2eb2a2a688a53ac46d6a69a9e7dbe4ef45c75b46aa33cd134ccb2fcabcd8b2a5af945ca2a2b213471a33ccb334ebbfa0c3ad077114a708cf29468afcab4199c282aad154aa78bf32c87938c73bcbf344cb4b62647ccb2852d66866adc50926b175a7c2834553d4a48450a2d172d4d1668ef4845abe496c5cd18993f4b45f926b12948b96ab775aec44ea2196628c728cbf5a906e1282a527665942c8c4e8a8aa6b2b) (br 141 (k 6 13 0x8bcd52d47c49c529b6f745e628f99e334a9778a794f7ba2f3147ccf0eaef33d5445e62a4a3e2ae5196acd426aa1c3318aa5abb0cda7a4e1df4345612e50b3a2f31526aab6a3219a75b44b545e6b0f) (br 101 (k 7 13 0x4dd2b5251919a93a2670d3c89b448f92d9bc249bd04424a2c4ccd5b85a97f0944ccd6d8409525098b0949d9e44c7bb3562254c55b52d455c36b14254946498bb28d3e44df25899e7089ba3ea4d556d5952d24f35abdfc98a923dd0f49eaa5c549242a49c345ca8952a2b54271a2569fa42a4d16fa728e5556ca1a4e12c62a96cbc31d2b3956a5f9661a254aec83394cd5b8c72fd56589c2384fb2d59f43) (br 151 (k 8 19 0xbcdc451a7d0f4ad316f487a574923e9d8a113546666935519bad0a15cc9347ed62934528db7952f259d2b45eaaa4e34aba3e9da32a4b94348fad499a4c55543c909f2a35268a44d27424cd72df4518bf2d5b628ca5554e555d94268d29dacb152127dcb424f5158cf734eaa878ccd56fa728bf36c34b3eca8a8c79684d2768fa847bb323cd24e519f65163154b5467b0d18499a634e51d7951f2a529693cc45ab36aa53d434c5492935511fa7a8698aaaa4aece543e8a15266c5cfb4265a2a4c52c5574b62ab7) (k 7 15 0x53d373dc55afc96b3c28cee1d7554d52d9ba9218a68c248ba1268b363e58cbb17163e8aa5a6e9dd551522ea0cb62643ce545cb5346320cf3eec6830fb26ee62851fa78cd68aec6699184b9686b726a9ba268c9358f9095065aa488f94f518f6bb1de9f9468321289b952ba1dac49e2e5a9a244d3784851a0c51a9e6897ebb396868f))))))))
(br 101
(k 8 18 0xab2ecb707cadc2acf936cfa2ece584a059a29c6b315129504f90e89936bb1fd6e7c99e6d87355946d10ab478cd51512144fa4a8e50e5559b7131f4d6c2441976879e65995651b347296655b0d0216e6d99e951569b1d436ccf4a94e8134ad4a292a6289b1565396a6db34c39a861a6335d68c336c2a254c52d43d1865a9f72a0f461224668e695136ca33cc316866a8a552d4c51c8bb29cc52acdb33cc3228c570a843dca75059a6983a9bcfb5d853b6d6a2ec9b4aac493b029889f36c2d3e5133e88a995c2a9)
(br 121
(br 80 (k 7 14 0x149084c514b556d5ad0a50e6ba378c52956f952ab8d0e1aee1495a2e55585aedf495a92294952dcc555585aeafb6d13f529c3651954a98ab294b2d24e28d216184098a5a9c6619a69f33c7baad9a0c32ad9a550d2b531472146c31373dd1fb6a62cd22887254f713e6892acd4854b35) (br 59 (k 5 11 0x16e409c2a9344cd05ba7ca316e96aad9a6797e3ad8a54a54654755b945604e1336fab1) (br 143 (k 7 15 0xbf176d133ccd13e67b1434cbf3454a1e4836698a54adc8bac42fcd1528b74d5522948b44ce16299a294b720562690fb529c20d2cd205a2628a53855229d175881c17e68a94733356e2dc87334e1102b134854408d152a6a294cd5b91321ce149ceb394791fc52a4e70b4ccd3488c2dd9a629d670952334b7588fc5fa267099a629624d) (k 8 18 0x3454abf334eb314e334c2956a6299a7cb3c69b842fc975289f3956ac317b4098a3092a328cd3c952b72fac796eb10e54aeaa516da8a9695156d9a8d16a6ba0795b8df9512a72a2a752764fd074bd27a29ca4beaab6a9449e967bcd69233d4913ba2ad2b694929ebaa50b47519b35c785f9ee90a94cd2c44d692daaa7021d451692b4a94a2dacd2b1a7170a169ca815b51529335b98b51fcd32ec6d334939d69d94a9509b9eea59da4e439d689aa4e10e55299a79b2861a9f916a452952d14642d586939d670d26ae690eb3947db4c9708ce11e54a2959a4a8b70b352b5a1d56e4d5892744ce1548a91f93520e89e45a91a64a98a549c349464d32d))))
(br 131 (br 149 (k 5 9 0x314bfa293b51a945a9626297e69b8414745555355097d295359db0c9d9431318e678c770a267b) (br 93 (k 7 15 0x3acb1a7e2a535344d244cc31fcec45555be8ea3354526ceb9a96e918c548cb7b28c33ae927710291a6a518c619d56478f626ac31ed3e4d49b678955b8c718da2c85355547b5293558a844fca331d9a9d9d71f) (k 8 17 0xe123ca4a3eb723e3bcb126a8c2949b3356e3359e7081f2a5a2ada3d45562618ea2fca12d4cd344c3aa85fa94cd1d4954551734468d575233ccd344c31a261d571a30f368316e709060a5314a92c6ab2d47c419dca151dfc6187233d4a91834ac4e10d226a946997e83aa99ca88f7a28c72c4972a4cd96a2a19b2d454ea1a2eb25a8ab1d2717ef7aa8b298b2d1ef454548a9d4345d64558e939ef55db85fd452d3dc6199e58d8c96a3e3b942b70951e58e2856a8fd484acb4a918677519873dc619c691d8ca3cd854942c72c6f728f1a26b3b14a6296254cb49aa463f2baaaa6a48f063da8462c7c679dc3ae76968ee2a5428fadc314cd969ee3dcee8fa8efe9f))) (br 141 (k 7 13 0x4c51947c2847bcee6219adb3ae3e314d1334a928c8f7783dd43311b675c7c6d962ef33d5471a3e1ef3116247bbd1faadfcaaa92a18296d25aceca39886694b554d63e30c5b9626194b5557542bb23e8c9191d71f9a877add1f3ace336cb130eab0f069a94a333676594cda791e61a4e294c52d612e5) (br 91 (k 8 20 0x15d1ca3bd67aa9138aa8b3b1ca4d2aaa2a92b98a9b29dca88a5a2a628995d3154584c7c516aac6ac6465cb2d13151475a94b1aaac6254c6aaaa51a6b15da1ea126a8ba3e77a922d5a238ceb3bcf70549a6a11dcf989a922a5de53d278fd553e2d4524d22da946525a8fa92754671a0a93e6275556d4918a67c7d19419451096998a6899e63c7d491ee8fc66c60ee62943135244eeaa6294269aa29fcdd1914a89c7d76213374651f8786698a529a254c7c8fd2466c65cb571d698ac61633bd9a898d131613578f897d558d5fc9f3965a59443a545ddf4394d42d53ec6afe55ceb5da1ea517687ac5436b0d26899a8495725a8fd8d063acc32aab1cec67c7c424b1296aa9aa8576294c3334335453163e5ac25cb43) (k 8 16 0x19e529134249b1f0f7aa9cb2d0ab2c576958c570a8450a5a25a8f91470987651d6d618a5a8eae116a7b97eab2c71e394cf30c753e4b1be8b5284721c2a9344c32d4a12c4de2c44a962a16d834d545b16ae527d0f21ea1528b112a549631f16262cb44d162618b1be8726d9dc2d49540962a104d3954555d65524b65549f3965aa5518ab14b3b1625251934cb4629631f1625a9342a53e698e12c57687a846d9dc294a9314b18f85896e5a1d4b136c9a2c4db0e4ee204b150a8cce36d6504d40ced2d47c5598a58a8431cb696a94698c734d3e3a91f1a45aa84775da1e72a3cf72f)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,false),(82,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false),(56,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2.result
