import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x101404800000000000000000000000000, 0xc4008000000000000000000000000000) :=
(br 131
(k 8 18 0x2bc7320c8b294b74ccbf4a4b52ac2de4e2d626f311949d6e4a596eb127465e6a58bf2d5d6618a32be464ed2d4cc9326ca32ac55ca50f48c91a52bb4a9512524c92295408c523e8cbcccb30cbb45cd47592649d3347d2979a364ecbd96b2f5d8b717e8cbcc97a5abb1951a4912ef8129b3b5b5765a8af5b58b239a848eee4fa83351328dae8b12d4bf44d1b48ccfa98465d6b727658aad332d48ca9acf2ec535855d4a32d4a55dc8e92a913527284a532327649b0250ccd7622d4b4cde64a626177398dc5c0931ed17529aa5aaec51a962ea7aab919532a6932add62d59629586c7)
(br 139
(br 121 (k 7 16 0x810ab0ca27a2c6d9fe7e162afb18458e6559624dabd492864e262af136a18d86d95645c7d4999adcb327e9393f0954be737b6342567298a6a1de9a91227452d55e99857ce5554c52928636c5156274a15b8955154b4847b578579268f942c558b4c54a7e1ad533f854a6aaf54e9626da62749334e66bf) (br 141 (k 7 18 0x4c51d2c6a194d434a936e46265a65982152a9b2a48b3ecd336cb3b99394853147529dc8bb34ca936cb3d58792a46991e89ce8a6abb214744cca55549d31c084aabab6ce51d1b731b2abcba9294269aaa85ad54858e897a434f14c9b98931536caa102894a4cd546296b0d1b4b3b066dadb5d9c92f9884e9634d226428e8d34e51d0b734cc6d248555475533b) (k 8 15 0xb5274b12fcd31a65d93b4d5299fa12878b154e662a6bb36cb317659ccc4a93a4c90ad39c9334ed6535a4faa6b2ce6c2b704ac3d272ad3f4cd1314f194894ab4c43df6999195d95689aa42be7e4657699b6c87acd6f4316e5897e63893adcc57d8b731c9199a261135babca14cd4911935a6240cec9d9c47b5dcbc254b118e9b918b3246263c85bade59abd4b43d3322c9129257b1db611687ad4b7314c77d8812c4475391e54934a333b1344fc7922d879d9dc9ca12254f22556259abd76d5)))
(br 135
(br 141 (k 7 15 0x12f4a53b48ccf3eca9894a73539d92991986b30a52d4b1314aea7ad59d97766d834ee52354c55d6a6356462cd8122d8697c848c93d42539485531aa8cb13292432f5b84292e51aa454adcbb2859e28586db24210ab1a134d52e5eaeaaaa8a6e535519da3e99862aab3b47e730d) (k 8 17 0xcf31c63b0d33054d846a17e51aa4db31e9a2bd3b15ea3248b1284b528cba33cc331cce24cb509d49a8d3b284e2434db31cf633cc742cbc6198e1759092a86a945fa74b52c54642ce45996a7d875cbd7ea198e991d659976619f69991913590a668fa33395ae760c39d9d72144d33b092147d4916654a3299a3f35a1833d45316769fa7b214d53713d90c4d33a691336cc3152899f6599b6284db2b95e3d8a91ecfbbb9874d12b6b1668fce652146a9bed434ccc4b3eeb21b13054a95091489d2ec832a4d6274b12a4aadb0549a4d68490d5d54a2d290e5529295092aa5451b0e5eb712948c4e4999da668fa47355989d2bd3f1199da5313116274b559942c310323909354645894247ca14e89d3f90a458a157adc9124248e6a2753594a32bb0934e92254542c36d891aec8736cc33ed8ed5))
(br 121
(br 89 (k 6 12 0x2dd7ec2ac29e92d59d5d4a633574dc349322d5533f15736d214353f4dd9e33d3f5b9871b0eb46e322dceb354ee2fa9daa5194d4b75fc7c5785ac6c4aabc8cace8fa8d9e47d9723) (br 84 (k 8 16 0x214a109b4289214adb1e52129932af14e174a5292a0a144990a712374d448852424fd3b86a6aa4dccbaacaaa92aa0a6b97242a492a9ae14ee243334351346ec22669dc7cfb4dd27252a6a8296c6d0da79212d5358cadc9aa5e2ae9bcce3a15e27cb751d5d6d909494be1a29651cb490abd3b899552d4af2557d0b4b6cfe55946b709f3b8fafc4aa8a5185d255459091f4dc9f2049921d7e1125fa54455954558922d31412fe2694a364654da489dc8cfb54491d05374cd2f44d4547e1a2771f49d0d5466ac5) (br 109 (k 7 15 0x1fc8d26d424ca8aaf29c28a651f4555d55eaaa664eac42ae364fd57173aba7f1f156a3c6cfb5790d46e6646d0d44c51e36aba764dabdd61329d2bd1653c5f2bd5723621eaf1f2373b4ccfb51adc47d192655e5388cabd3327562d50999d71f3fa1a8991d465134b91357afc224a1244952655e6597ecf) (k 8 22 0x1426a96a62a5e5fc7d230bf21e3ea5a6e7da5e93a462863a16b3321d374bc475625aceb2ad7e286b245c7d2316e5596a5f98b139fa7c2866a45a334946c619625f9192256a2d67e113351e48518657a94d52445b94a6aac469a8457942b54f84ea04911aab12d4a11d89d34c589425aa7c8a2944e99681102d5244529aab110244ad49e112b5354911aab10b54f912a12c857a944da84b50a1619962256a5fa04c62d4d324496a74a13688113e5f9565b95ea535491284528bf6aac4ee30cd32accb112224a752adc2c95e4894221512b5458b728ca72bcab294a13542756eb10895797ecf2d52b210892656e53956578ab65828872348e24cadcab2fd4a6183b8db45205755545b91a4ca545b986a558852e7739046ac52f28cbf9cad23ca931f17f130f323629392c4811969915e895256b0d))))
(br 125 (k 8 15 0x12a45d6432d464595edb1336246796e519325acbd439aaa465a669bb1c0db99d5d432ae9c93f3749c29d524f9b72f5b8db15e2f91f3b2724fc8cabc9cba9299693a57cbd460514890250b149c9022058ab1139614814a66a9d2d5972113e2a665a47574a543534a3908b103d8ff5757916b730db7132429392149d526d8b715ea3041c9d335ba665e226a3a6e97adc97a8c9948e9a132b4a92b52c4c517c7d29ac48d2acad265132c2b1226aa4cbeeaa69dc48d32b4a42a4d859616eaf98b2f4fd3713b2ad6e519324ed5f2ad97279cc3419ea94dd3f54d294bd4d10a65a048b90833d522dd3234d5d390b72ee5e55a466795245abc4c8d255672b4b2e1b1b) (br 117 (k 8 17 0x27293a8c316731f44c6d98a28c9f36d625a8db44d76638a9294a3284af2c4b54ccbc4d5455893f24d3b4cd2747e1a45851acaaa92759e6ab1284a74f8af27d8e4fc8751cb547d66cb065a770d52519aba865349eacc2bcbb2a6aedb26299c3496c8496a8e90dd455db686dac99a5a90d852721a90966cb1196d967438986d9531397adc5594153c97a9b3d4a51925a9d8a15492d4597350d5e51b6c475294bd5eb9a5a9dc844c6ae57a770d1164f5199f8feb35b857c356a23e9dc353f10e3890aa9628b748d214bd971b) (br 164 (k 0 0 0x0) (br 154 (k 0 0 0x0) (br 99 (k 0 0 0x0) (br 137 (k 8 16 0x5098aa992758b2c65adc2bd9641cbc46d4d584ee2473f9e86aa365bcfd5d8c97eb30424894f5198d91b4669aa1cfd6e0b55baee5e51aa4ada765d93da182eeaeb7b089f93ba3ade9a514b5232c56594308b5bb12a1a4e6924ea1a7a7924ea1ca5196a857a3e65d1cab15e47a6e9fa3f3b11f5bd4c9b966c38dc84a294a50d196a89993a73054d5c668d8de419fc8b0a9248890de8a22e420cd871bcfeaf15e55c7f3b942bb5b8a9464d50fe45add7e13b1b25d8616ea8a8646a7429912a107d2355e8da664eac596db29a2fe620bb6dab7574ee668faea34ed64cec293899a7eb757cc549e5e1b6af1615cd523493244cec2dcc5a0aab1f8d8c526445ad4b117c7d0f2849325a93a652b2848f24110aaa8b75a96277585970d) (k 8 16 0x2428692aa52129e912a12644a8894294a29e32a907f47d526aa2c2ae66284e64bd469d13b348aba9491274ee2e29dd3d3d29542bb142548b99cd430b62389955a8d6eaf046add4a16f65654ca4ecab4a9322dd19265aab10a928d6eb302fa3e9daa477428f651889244952648ca8c7b5782548942aa4af2656e5d891946af0eeb32ed42cf0ab4e86aa6491598199669d5b9431c48d2ccb750919234b7114552755558b2c65a5a4ed2d5295558942c3)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x901404000000000000000000000000000, 0xc4008800000000000000000000000000) :=
(br 99
(br 117 (k 7 15 0xbf57440d4b4ccbcb1f532075f4f92f3d899a5aa1cbc954f56e14a56cbd3d618bf25557274ac4f85495e94a4c94a7c65a665e4bd6e55897a94892b4b54f5871926e999414f64e5249924cbd58e5e30c990b72665ea597e9ec665b0b1324f98f5cc8baf89a9532f22d2650e165054b42d571f) (br 97 (k 7 18 0x13540d764d9534d6b685a56293434d55338d0b40d2b35848a94892d4bd30435ab42e294bd2b4c12d44a48d0b4d5034ac66287654d493a16a7d5482212a2ad4892dcad2e825c891f692408e2a530481ab4f32f10234922448895658215e5ea3d8b50d5a2b4913ccf422494b45710b6818e2815288f40caf568915557a6089ca94c12b4ea2f4893066aa3) (k 8 16 0x47d0b2464f9aa6788b558519172340d2b24695aaca4a82aca8b0b528ab28c790629f9163ca94fb271231c6a4b3cb74cc9f2accb179556930b0b733dc65598b31646999973512f4f88f3164655c0c55a8667cae4e9b22e16f27465c649d17535562dd960cb93cbd3d2ac950c5b995aaea8c575476d58e46af2528b91945d2b2328bd0d764ad4d65827e4e37a572f24ccf26696a56ab25e9ed4d4d1654aa5f1781867ca52746517719412835d4b429565256ea5758aa36445d89f5955315d476714a6a941526ca5265a95cbe4709)))
(br 101
(br 104 (k 7 14 0xb702dac96d604822a8e63484c982af3ec9d3b0af14143ab47d93d1428c3a8d26a93eaf29cab2b64e910cf2bd2f28c44afe4e07d9aa8cd5919798ca36c30a34ce6a4689790e47d7e9f18642a8ca72b64e4d51f8ca36eb091276b24495a2dc2be8b279492996975575653563313) (br 129 (k 7 14 0x46897e548d28e6a62baca4a7a515354f49aaf699d265e23e4ceaa5158b354f6b217e58a5ea4cd6a628b390fb49163591a683270c333ca4aa22867b2f93aa7095349a96a4bd674f64e4e5865452726cc584c8c6193d84a4f1b0a2aab2746c93936a8ccd2b5e68224f8b51d559e8b0aa32f30cab5065b13) (br 94 (k 7 13 0x159154974ad3f0b1166724ca32910a1489a4265227d18a50a6c96a9a9e89b2deeab29192dc9b5a89b2858b09048c9d0b46462c254642d194b9162fe6616acf8db0c16260ce45926a9e9a49a96a42a5a994a64e3153549e3e8dbac18b41536122c4d24c92b949559e8b53163313) (k 8 16 0x11f42c2ee16629414b53d97a3242cab99c4c42de642e27271894e52993927aca664d8a5c9e8a266ada172748d196184994699c7d29465d73522653d453ae6b5d1864d858c9d4d4a5d653c8cbad139fd4c28d5eaca66a2936285867592742e7f490a113e43b151fae92747c7d0b594a9a96a72c522813f593c9129cc9d3b23e62a52eb9a893a5291a12a12131fa48cf2fc8488744d09939d661a7cb235428cbb4f8de3f97e67d9c6aa844fb142c48d284ad315d71f319394b4624894e549939d69dcd53d36858a7c3533c7d314ee4a434a847d27648a131f315032b))))
(br 117 (br 149 (k 6 10 0x2065e9a24d4a12353e53c3c4f6be4d55329e1e59ca14fc9d1b0c36289dc9cf3426ce4d4c52a43dc9e3ebf094b0ca4cbc5098a3b97f3b87a26bb) (br 104 (k 7 12 0x2f4ad27c970928da26948b244d82ab1569aaa254a32af11935857c650b43d1e4bc43c9c96c2d0fb3881c9d0faa854bcc2754a3995ea358d034ce3ebf2aab2a8a2766a49d334d6325253914a4ec665a4d5192332d8593b51caf4d51987927466528db0c13a5491a9ccd4478d63ea86958c9298796551626bb) (br 129 (k 7 18 0x4bd45315370f244956a0cb45482ba66298d6ada3c35ae6872e6ada7ca76189f2aca7608a7718ab2d69ab0d53179a488720eceaacbc2b586439573b5f855953355152d62c9c978c596c243158630e767194d2b29ba8735524ac9233d5165e89c3c4d454abd7a5389aaad8a4d49aaacf34bd7f1f) (k 8 19 0xd2c5274992d48796a4e962bb24487a262c4a344d565797322d6555cb52a68547c4ea5a20c634ccf312e3e51cd57e5d90b15e9d244b561a7c2acaf9a8aa5d50a2f2aad253b2bd1f23f675755323e57947355f8854d4524d25250abf5b91f2129ea156a305764888fa6e8da5e93d05194a493cd55d54d8aa923696a3e556524a53e25f394254d2132d2b33d27b299f8a0d754d4b4aeca53dd190b27a94cff32287395750953484cb529c78a95e5594a49ba6697c254d2132d12d5967eaacf70a27b1b44c5aaab2947c4be724b67a94cfef6163414f6e25748fa6693a5f39282aec254d4f484cb6ce46d0b4cd132732716d4bf0aa6a7a29559aaca6a649d3b4dd2f4cd391433d42493cb497a3f0f4a69217e1b4911d4952d5a5aab163e98b274ccc0a924cc2d2d27aa1ca44a92e2a4a35f94e57c7e6abd)))) (br 113 (k 8 18 0x15575292a9a1444e76a9a5f030ab15487abc9b54cd517055a1c81aa69b0a340d0e52a7ea72dc91a5eaf938a310e52a7ebb2dc4d4b558a8297abe76554a116469564a6aba9ec648ccb429459574b554d04a9ca626bd16e43d1956497a4655c9c2dcab9397745578af28c9f2ed454885794f274ec9da8ab7528af2dcc12ec5e8bd4ee52968b72ee3217b414a519e99294b51913b94db7824b45d95f192336dd79ac3292946561358d44a52d35e744894a2946a2ecc13889129507792caa2964609f626d112f81a2e9a88528a429324649551b442664ea2a773525e87c0d5e29281a6aa9c9c4b51b939364bd5f3b5e85497a68c9d1946d175bb3c4d48b294b52bc912b289d7460d4d7a0ea9aa8abaa1ca514aa2a1e9aaa72f1292254a3ac4da2c3) (br 121 (k 8 16 0x4a52d42c14a43c651f5f94b40d1f6789b5bcec910a5adaaccd6329493591891aee2e12f5d9625fc5e8aaf27ea5946286b3b442a65a9ea6f3f45d765593f4a494c5d5e25b3f5bc4c9a94652a062a4a35e8a55a81fcd49d937495786798aa54d428da24a99e62a1c9dabc9b5bc9c9985aa852d2bcb9936458d614acf2be765593db5c0c42e5e359621833951af45193b25e5ed1282a98a13153eaf99f2b938d19495314a3a9aad127cabadaaccd632344bd2be26c3) (br 103 (k 8 15 0x1271273592a2a668c9c54d5d5e8a52acb595c253b51c8c524d145ca59da8a525178490995aec8b8af4b517a29354ad2d45e760f645abca92d4c52fc5e98a5a90e21d5ea32ae4e25ea9b145593d9dabeacaa697c9cbb5342d4c5518f2316962ed2b97c8d1784c0c146c5848af27b09282afa77278194b5d49540d3da99276884f68294c26568bc6c8ca3624d2d1465d96abd95851894a8cb58daf6a62f6920ce2ee5a4595ebd9a9090e233aae51a4f2b4f8c514a28d7a45850c24c51556a2f55f2715951d3b9aa4e91a7b0f27b1b81848926af204a72fc48a8c89234ab119225465fa95a2c3) (k 8 18 0x2ab392ab3d51467555a4955aca725553762cd49aa135314f54d335593db595f2be77410a3ba843ce54d506ce23ca14e67b2327a9a835dac9b27ac1b2e516673b93cbc49e721e43c926f2a4a8a84cb417f354ee4f2b046896bf97e51d666ab398ab1a7626f355e5675554d524afaa34518b3b58e5e292556b3354bd4593a461769dcbd2b48e7b0f282958d5a57419389b5b5514ad279e92f1a4c554527665895048996c4c8996228cb19ca5a49d514e67b1b)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x101404080000000000000000000000000, 0x8c4008800000000000000000000000000) :=
(br 135
(k 8 17 0x59adca1c6c2f42aa54d19c952534d59094d8c885a4a5228cbb38c6aa2d3f11f9cdd551a29455250db1919264d513b3ed76b7aca9494a3e4a5465b9aa50d1f19c992366dadca3356762dcd511f26d438d96e519ab3bb692f2dd1b356c62351f464a31f6519b6b7356b2af17a6285fb6cbb978bd27ab2aea2a94ab314697ad4bb10d51b16362ccbb6a91b2ed6f0914e5faae28e469593614739235c64f42bd36a5b8d3b17e71c0e5e6a96f27050cad373ecb329cbf6a92731c5098a5ea9c5e94e2da6c5eafd46c3)
(br 121 (br 97 (k 6 12 0x40cd1146bd2cc228aa285aaa289b4dd4349d6d529292256a14a695ec84698bb5665e8d9213464f1909f31335508539e606529a259c74958a38da3b0d) (br 142 (k 8 19 0x22cd328c549cc9b0469e4591a489244954293524ac2254a54c88da9c1de5e8fbec9b549036aabc2855e68b2c5191a237371ad4315efb26c21d1e455489f32d0328caf6a89b528a526d42bb15f8d85ba2c7f2ec81abe7e518a38facc1b70325c7b5492b4dda62a4795d89728cbb528a9354a59465da94e64bd36bf112549328c9272dc2e8e2a9125795a5592572922519438912a889176912f8991852946489232913984caa519528894655eb5) (k 8 23 0x5bd4cb49224b642692324b5192eebea8a8662cbc90b54316dab2a343f91f4a51946d0d276c79662dad23fa4269d4896a6a59c7d194852247d2d4a5194854a46d1f13d8da3286d3f2a47c47d1b43a9a22d3f1646d1f0439ab358fa7a94a3646e3286d3f0253d1f123414f52946497c3521bb90d4a51947ca3486da28f1b47c819f686a3f4fb1abc8c816e9f1f4851957d6426a6ac84db2fc86a372f2374f9dab29b16e4b9763154d26a7190acea9a6aa8459a068fa1a9957896a6b1f1ab1b27a71c852225e9bc6c9ac85373104696eb6a87214c52d4ad4a2e6c2a9f1f5783555f1f4bd2b4c6524daa247cfb4dd354bc9b4c52b86d14488fa3c845ad4cb2dd0e4eccb57854a44732948fabccb152b727a9aaf6424ec5497b21918bd4f4d14852b8c93f3449ea3f0316a9ecae3727))) (br 125 (k 8 14 0x2457a6a9355acc446d6e6a88fa5e5dadcd5a28d52de76a51398ba1a8f8abcbcc491ab2965a2a5f1725e69a6e8bc351f5b868c845bc7d0d658a52d49797a40d0e2dd2b4f8dabc5d84dabd321579089996cdc69ced1f0999ba8e8bd84abcbd6e26c2a4a59087b68abcab27a90acc4a8ca52aec439325295e94ad63614ab52ac5aa52b32dc52ad29496abb6a8af2ecb565c742f4b523e3625c4fa1a68966af658d346daac3) (br 113 (k 8 17 0x12f32caf0cb57c85090af2fe5e2d4bf345971d0954c84aaca855090d2554a22d46132db254d328d2115e52946d15b884a5286a428524e84add522bc4352122d5ea1658a51224c946af2724ca7e95a1a94c9cb4a8294cc57a23a98a1457922ba90e51a948ea55664acaf4c51d16695a1a51c2451a956a61c6c25468a4249cceaf2d498a82bd30e3611e9b29d4b46cb52bcc34c457a5b1d9784d542af2acbd2d597230c72a461d1eb52fe5e2ccb58d82a4954b96a63a9463a128da6d6f17) (br 129 (br 101 (k 7 15 0x11a3fd3d3d2255e538af559665da84848e66195e26445a1c55156c3244af9388926457987395266a112afa1ad41fc8d30c26475579572748b4412339264691f64e61898a8291c9d5184af43c92f48d1b4358653c654ae4e2b234a44a1578bcac638cbe12c5) (k 8 19 0x17f27545352bc919fcd32346d91a1762a4bb2fdb63dd3c5f9525d9b76729d4347d1e17edb2650b2f24e98a569aa42a3a460bda091b27315234d63e13b47d3d7347ca8a432b24e53986bf9789597f2fb09094d587544bab0e84923a8cbeae5d48b544af4b5234269a14a2cd5f21242a9a5ea0c9c5794154d2193c7c2acbb2d552448f22ec99acc7686a305498aa31465599c62956619ec990d23c9322eda234d2730c5e448b52247648517ada3c48c5ae46a75cd463d9a66d976531866297634d5f2eca6b997c3145d94d5b479de9e49c4c9571d24e8ea3e8618a61a9c77266564f5314eca18c395d1d17599094c428cab2be83278fc6c51642978996263a2acbb2d45aa8e939ac839594f4784a9424c9a2af12157a4e84b1493ad63e564b4c74c34256621c6922e8fa4e62a9449d354856a62b0d7ed5)) (k 7 17 0x529a2468af2fe5e992aea6a5e2bc9ba18afadadc1ed4e3b99616f3750d4f2ab1f232469565ba3ccb9d8429465ba9cab23cbb13d3455294acd2b32e3a18b4351e3e942bd1dcab2bcbb47c9fa3eb34accb84895a96631b))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x8101404000000000000000000000000000, 0x8c4008880000000000000000000000000) :=
(br 117 (br 141 (k 6 12 0x10d277214acccb124f6124c94329c9b2dc719c9559489ca941c4b19cdd642bd21648c8557986142bd4356ec502aaa67a555656da724e61a95b045993b61982d1) (br 96 (k 8 17 0x54c6193e5ba8b0b4ec9adac9dd0c615755554d526b210b592b2692a72a3ea8a20649aa661cdc5797ee350e6a2f4db84cbc1526897b3d97a1b1324e9daa229d7326c58a5ee350ca7e666a4fd1336d3b4be1238d439c93950e7b2307f618db54d5f16b234bd3e9d93b5fcac36d4758e6a85a4651d3b48e722be49a7691ce6d62be871f2aa9aa8a628b749cc0adb356549a9947524e852d555316ae26a62d371255461a474dbf9455f4b53155526a62d36d64d4c59c9553165f29) (k 8 23 0x8b29a344b15edd43f91a4da32af17b090e23cd449dabe314c314661b445189e95b06314eaaf97b751a854a56bf146c52f69a17eb12d44ab14bd9c8d1314c32fc6198a68a3c9230caf2fc30eae48929cca3ca630cbf0a95f9425a986629a28f2e8bf274a12d4c515ed125284af4ce30ca9344b531447afd3b2f4e22ecc32fc719a25fa3cf72f18a18347afcbd3165e85084af50347c68986af23d4642d0ca391f9189108248a133d17e68d165e0e258952bf212c31427daf69a0b35794ec32f686ad0a8a4e38936bd2b44aac4b39c84d4d62c93547afe5e1454265ebf2bcb32b56aa191a2a4af50cad2cda29912944e9ab0aca2a72944ca4c9eae54ca344e5e4e45557f2f44c9ac9c50953215e890af5761a4b50f24a963212850d2f4b36285fa7d0d17edb2cd86b7))) (br 113 (k 8 14 0x12742494a424255117b279cab45e861c9d0924e46abd5b4310949e7285a86a30a5639a25f8a710eaf0aaa88f21e53257b1c5398ed12fe4e25286af493afcd1899394a44d57a5095e9092136eae4cd4549e928f61cbc2c6462a2a1cbe8a2f421d7a51562a728cbf1394a5455392e639f443abe4e4e54342c4e57a86cbd331425ecaca4af29cc8caba8a9ca5e5aca5862ae9cca53328a9496b2b49c9c8ea5aa53238492f48caa96b2989b0494abea3a72485292734f618b29474721a95cbe262d50b30e131b) (br 125 (k 8 18 0x44d2f15144e5ebd22648962d52ca47d5e4a51f43626c1149a283cd667a52672435539d89ca8b035250b4ecbd25e9ca770d9386897b5925e5b9ab279a92f081344bd54e5f3d8993929aa2a772f28a4f9666896ab72b64218256d64a68d2aba773914560d26564bcad304285b69596668a76d50b34ae7739949294e636c31491a28697abbcbd294851b619434dc9330d294bd1b2b458b055e0a99ecbd334852989aec8f9174d4a7ca51f57929618a3a528bce48b9aa61d0e4ec7) (br 109 (br 137 (k 7 15 0x4ad1f0a8abe8f2855597971545599b92f9994d95a473d23697945186a9d5d892aa9ea671b5352f5b897d5497d14a5255522ab2f4dca457d5146c5156997a66b7a6c34515755856e294a6dd63615a4e976b7235ab210c33463623d792cd6e2eb4d4f65e0f6b6abdab19) (k 8 19 0x2f4594ca42b045b9524c92b60afc4dd1f5b95a599622cdaa5d84a53ab7545192a4bb5f863976b726ca918e979775f42d51a2a944d8d5599514657e46e3e28d3540d23135919468f4dc9c8fe9b2fe9e2feb32fd1f24648ca3479554d97f4fb689b5ccb32fc4d51e4dd3ec640c6a91ab2a5e8fceeb24dd1f4a52f2dd51a2abc26a8ccec4667699ddc8ca668dd8d452eab2a8a48e1a2dd1bd7aaa48d295574641d3c28cbb177371ae76b1a1681a478b2368ca4642c7f48f1635dfc48d394a51920e9f67478b73045b9834f4d9372c7675156628c4d8d546d669731e56354ad13b4cd2f4eadd7ec30995e95e6089ea1b1b2671948d2956d66232b1a2e91a3e9e27aa2a1b2f25e5b9ab1916f295f863a8c8528a9caea3ab051b3565655d7516e8cce42dca92f6528cc6e3f09)) (k 7 16 0x7b26c9ca1aa892f47d5f4515e50d364bd07271639bace89893a9c63a6c8f2fc2bd8aa8a6693d3d135184d539aca7693cdd3353c4f69ebca73230a14366a5acacb344d8229eb0a7b2159d334bd2314a62afd2b27299a46b344daa1e49da8a59ce55ac3)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 0 238 (0x101404008000000000000000000000000, 0x88c4008880000000000000000000000000) :=
(br 139
(k 8 13 0x3554d244ad2dc13655a96999c94ba18932ec23cad3aa6e5e2bd1d25f0913655a9eada8647c9daa15e55afc859372f52d830305496f455283060649cc5362b74528b43564a6a5e5b8b7354c1b4b2b4f5792f2a429d02449224cb54c111e41936a7ade12304ad26a8ccbcb7093bfd0e3adb262948951747952cdb28a93ab67215b31a691f4c49bb12b293eaf4745797aabc9d6e49d316a82a55e8eb6c5d60bec5696a525396056524d031325696f31528ad488ad15a3c9329fcbc4397ec12162f53652ade4e2b61249d09183036063ae3)
(br 125
(k 8 17 0x1234b529484969ab1d24648d295067223abda92b723a95a92c3435412a2a4c8e8614381c75aa087b5b2e172715f8ea1a91a4227a90c2d6f5ac7f57c3fabe9097ac310e3fa42b3abf239391d0c38ea832743493c8d5f5723a91a524e6422ae65cd55f1865babf1d434659aaa1c8e4f4f15793a6213534daaa1c0c4c90eaf96f574b499a46cb8ea52146aca97274dc4ac8d2b8692315fab98265a5b1d1aa56a9660996b5c9e1747196958cb909826a927306173f28aa7a6698a4e698a3578af5151d4c4eb65982504afcd455a6252d1c57a62b736d239c843c9ca51322dcd23c912c4af294c75ab1f)
(br 117
(br 91 (k 5 9 0x96a671913726eaea1c754748490cbc978cb8ea424761a23c9f19b71cbe1727) (br 101 (k 6 12 0x5acbc5d91a646f1274bc5a9365e95b234ca1c5541ad219c8b284a457a2bd3221286afcaf2f486a1582515315d4552147556a7c97a3e93) (k 8 18 0xe09ec8cd946927ca6a1a8cdfca3a5255a3291c9d530c3252db21d4a4b92a4f9361c6a55f976224714a56a544e312447cba38892872474d4a55254449628a51265e9358fa06b50bd47d4a5a92aa90e391a3294a3eaf4c8e31d44915257a650b2f0a9c755d4f6ea40d1fb296aa28c323a214af4f9878314450606a495e36e3f5f1d498a64bd97903524af2f51f24693a3f43b5887264bd27ab4d0ec236cc31193591947a628fcbeae0f64f9b691a5f1f25e9ec25211495756db2aa7199c921514acc2c97a63094ac29465a495eb2c669aad1369594e50c96cad0318696957278e89498b2b25e6dc8e124dd4726e9fc752f49e16256871e495afcdb868c54d52309f48c93a5ace5f9b75718a54cbc5a5b6a5a5e93d0e3ec1)))
(br 113 (k 7 15 0x15ac325696a6309196b0a6f1d26261843a64795e5198ea132307b52e5e2f55a4bd3d6089921d961865ea3c518a9294a728d7a6185494a872f46f5b93f4ccbcad0c35eb044396ecb85c9c42656909432869acbe3a9b92f060a644caf65e65c2e4f03) (br 109 (k 7 15 0x1314ccc325f1d4250d12fa789aa9f1641ae64d94765ab72313191a5b3706aa966225f314d8a32dcad2f4c14dd8650d3f4ac15465979966ac643bab69597f478492d0a7aba5a65cfca1d1e3b0b09932d3550cd32a5815b5595789932cbd34d432a6128ea623546a8b7a1a5f091aa16e87aba871d4c6171f) (br 105 (k 7 13 0x479972350c6095a27c7b21cab6592b2fdaaa1c9c4f64696a4286cdc15acb56d2b8e87d564919ba8a4dd1d988ad2f5861ab1d5854d9f8ad29cb729281b5429d1e4aca74f8df5793c2c24343558ab3d92691839c24425aa98a46171f) (br 129 (br 143 (k 7 16 0x12712d93a8a8e8bf8495e47509ce8bf4872626b1d2bd09c4afe24ea2a1d092beeacb28eb5a464ce3a908558aa57c9e8221c912be6ad504aa4327a398a28e55c9d459aa47390bd628cb4ac6b2a6be5151d9a94532ca2ac70985cbc54d5f4be128ea4e47527beb2743) (br 155 (k 6 14 0x28b0b0545365da173153ca6c265e2bd31b3a7b234b430daa56c8485a4648c7b6a885b0efe9ca8727) (k 8 15 0x17356c2ae3b43212528cb50ede439863fcac96a3a26243c8d2126b1d65923b98a8cc486d1486c251d9592110f1da1cbc4750958ede12c8fbf95e10d84cac43c8d210a395976a5474af9792f29c8f2cd876711ea199650c9b11d54536cb23aaf2cea8d14c397d7c30e56ad91ea199608e5f94e3ba7b2b14e5fdcc42d0e42c7f216a761d9e5f570aba198695a1286a4630d3113626459a895fa18992266a295531d09b50e3b092965d9864dc3430c924ad4b3aacf2197d3c2642b5328705fc2e1290a46bd21262aad962b69b59c56b2d2b216a9956bf282a3e24a38a32ad877f1969597f6b6a9474d4a3c346594f239c8c5891e2e7aaaa92cb1556a597731334194615e9f1ec87658c1a6675545374f0872f5964190b61d9e5e12155d1c5ed055334e37cbe8727))) (k 7 13 0x12f47c5587327cab48ca3438fb270c12b51216660a5a874c89fa5a878c8d2484a347ce63ec74314b5a0a62a2a86ac97e123b3a1d3d2fe7e4651f4ae5e5ac9ed5d2f93c2490a124f451a7a90dac51d5ca4a1a90cbe4e9b))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 0 238 (0x101404000000000000000000000000000, 0x88c4008888000000000000000000000000) :=
(br 139
(br 113
(k 8 16 0x15abb2c4b52f43c96284b0468a4e5d846aecb52754a49c609664ac6cd12744aaed361332ec9b6db061215739c4da6b706f1fd826897649cbb2957a17ad31a64e9bc7357c7f29eaf8fe5ea431b17a3b8febb5b8b73445baee5e871825d96a2957a226a91fc8da4e3fb04d122684936bb5ba3c21d6e5684db6c3fa4e8723ab11565dc4d825a89d90a49adca72ecb368889962c1212989268ea2639adda69716627e45c4d7a8ea12272b7475a69f16e85a5e1cd2f26498a52c12b4f38992f3ce3a2743faa49995a9ca5c9c87f9795b2740cbb5286249fabadd392eab2aaa2a8ca5ab0612bf)
(br 121
(br 147 (k 5 9 0x156c50a750d0e4db04972f45eabc57913609135e9a2058ade4357bec7329da6b7) (br 137 (k 6 12 0x50d37094abd815dd1457dbc2dc98abc94a8690a62bba2d5c9ba461732f54ac29ab4d909374be8a47d2f48468d663a264ad1a58926eaad656998cfc5da56314bd4fd5e2ed7d4ad7f4b) (br 142 (k 6 11 0x1434dcb30b1599b62c5335bb0459976d512e29c4ad0e9f60943578af5bb4c2ceae4beca2dcb38fa06d12325497625c9f976a5a4c7747c97c0d0e465355789a8eb0324caf2dd36bf) (k 8 16 0x16318a795d53f17c5dadc8b2329aa5226b3f40f2a635573e923465295296a29b3948d1917a5acd5224842fe72a4cd46a91a4fca4a5a872fa289fa96a4cd5194a51b132a1af2b48d550e5345c093914394a5e9fd16ee28adb52c94a6abf272a2a3291ac521b689cda58d55c9aa44b508d5de52355659aa5f45b189aa5e94bec8cda5952eeb2a6a97d16b2af25e286d2c4ab2948c19c8bf3c93246c9fa365b18aabe34275b64aa5e4fd035f9fc285b64a97f6913256d1521578db2552f484bf1765b97e9b39957515211423aa6cfa40d1b0c5b98c5a795a5fabd0e2065d95ebf354bd0f245b154a2f49912a9a90aa2b4cd52cc4aa5e3cb152331))))
(br 125 (k 7 15 0x5eab498c6c5895ad509f898fa53b0434cbd56a365156519489b1582525aabb058d8c935794356521988a18e9578984d5394dd3b90a36273574856f93a8aaf4c490c74aba4f1369adc355665e89b07f4d952af6094e2265eabc4855e89b4d6edb) (br 129 (k 7 13 0xad2ad1b15ec1354d1054abd1e29ab635a8625e2641aec46cad5d962a71664e55a2b6864253b49d3126321474a78d89b27cb3139665895e55e89a12c52ce419668fa5daa2c44dd0e58a269f1369760b4c26d0b4d45d1c4859790b26d356a982568af1274d9930fd5ed521224f5743936c12b5a6bf) (br 133 (k 7 12 0x226bb26c55d338995746d1d4ccb347e124dadc5e9a2a70832cd822154d539323055a14e59cc5218d898a12c11f4914f9314dd2712a6dc244c5134ed37a78a6c4cb34de7eb7a1d6ed31162f48b26e66b1a965d8b5b543561256d35a6bf) (br 109 (br 95 (k 7 14 0x34ca94644c8aa1cc932ad825e897add3a548a92fc2484c741fc8b34cbb89a56a589523cad3563a870a497ab74ba322dc99549192a576a511348632233132cd734d4fe5484c8f6d569abc2bdaa6096e304b7308969b) (k 8 15 0x20c60a6c8dabeb31822ecbd152c1898d611aad264d526ac15986aaccbd2aec14dabc3547b378be2ee5e2ccabaecbd16691ce4c14bd5e2bd3753d2b8d9dc4d8978f6c18994327ea1c4c60cbc3b91a9946d5e7f11b59906a79363062623e4ee6eb3942b3236a1a6e8f9ac8d9dd5e871334da3646d666a9a25d91b2b44693655552515399ab0450c9b60b5491a36a1b4446f2a157432cc93b491b3baf55e8f2868f89da3f45262a6897a2d5c23ed36a97a5dc846aa333389841d0c77263130feb32671f12e5512e8d97c4c62659a3e73848972a44bb44286269baed4a0a62ae5d94d42449574ac4c284890d6266b2b69d897cfd6355e2613770daf2d95769236868f1571fd2189ab6242d38d9dd5e0bd99a5c90a748b2b61badeaf4dadc69850d2334d5a47834a4684a45aaaf1dca15d9624c57a4248d97ca526d6ea7)) (k 7 13 0x165244af2fc98ac69fa429996b4fcbb4cd3babac2b711d4c6aa2568e96357a2858d5d8aba9572f53b2fed62f6c2c10ee465294e95a4c93642a3e0bb26cef572851f4f8bf2cd5e1167321caf5bb546a89d9425e9cc9da1c4a9a25eabd6f43)))))))
(br 95
(br 143
(br 117 (k 8 19 0x491d567099698e254b6c94a762ac776ad274c93b5055a4ed4127d47390db248ea9d935464a94c899428b2aa5194755a15294a7c996084ca325498aa51ccaf51cbc12d0320d3355c49d33afa336b28d3e9d91997b2c2555220c7b859a68c98a2bd194d4c51c44cb4c9d3044d521ac899c48d3bca528c8d41773a25c9dc495a27d82090d12ccbd85a52265494a5a662a321fca95b5955753c5e92a54a168c98a49033902551053e4d56d40d1942d0e6297a2754a485454e53355d9c8ca1662df48e8bd9a8fe5289d859398c98a752733b3b8992f4ab18aa5308a0a42bea529daa4589414a53e5eb4c9fabaa2a430b31519b4899104730e6ab27c62a9546f3) (k 7 13 0x9aaad534bc4bca999916579352a606db0b58fe4ba1d969794b0b2d23b8a2c2d6d4d6064ccb528c81a66b386628d335bd145193b3113a9fced4a1463fcd4c5464a2a3a3ba76a95786dab65590e1fcc539a773f28c62abe26f304c51d6d9633d85ece67665bcd5e0e6afa8f572be26d3))
(br 147
(k 8 16 0x51d2902f4635acfe358bd53cbd0ea991d54d56146b99361c6772f1024e956688ab5897acb272ad2ce358b247513aa98ad56189f30da7030a597865cbe26e3052d4d6b4ee1a89a32274b109d86a268ca64ad28ea98ad2d4f65b91961e244f8f65ad6e9d9877f2d6a98f62f56e46587756584f8f71d54d3b2dd132ad822630354cd12669daaaadc749fc652197947162349873b54d7925297a6b214dd1950672eb13b2f546568c1c0d9d2bf490732d4ec4b6069a9a29099481a5a9dd047b06929532bd758992dc479325aaf4a32625161aa544cc37186093a4c96a2d8fe872f413e5ea5d0e899472f09b2f49db59a45ea570913a5a92ec36582d4ab294ad6198b0325440d0e61b4dab0b)
(br 151 (br 121 (k 7 15 0x25d3747a629b28aa932aaca8a98cd4a5896e255257d36164db344b3ab69faa6a9a88b5224a99ac745489aaa4594c63b2b4a4c525626d2baf91d5491d9a98b0d05254b3b515310f6eb26e424fe570b10b2a4c59f97b57c62cfeae2a4bd54cd14aea24fd533465b130af1d699a951db384b4cbc5ab2eb474b3cec90de4d62f4579ec99a95594751e4d58b19) (k 8 24 0x17b672133131455d2d2f4832ee7e68a562bc16f56cbbbdd5d2e338ee9b87f4cd6ea3a3d554c5534ac5bc35b625c672dcd52bcad618d14ac3fa7e57b6d971305e9533f0b751e7edb4ad0d89b8c30e6644e7e5d821da29a953831ec1ee5a9d97b2117a68c4dd6087899fd3326ca312ec3658eb28dc70b0d531462a95312be57d142f51e65cb447ae662a6e98cd642848c31368594662953218690d23c98aab5121abd8bd6251ea8a6c38d1eaaa1aa93162612b55ebe7f2a29b13244b13352fe959b653aa63b03)) (br 163 (k 6 15 0x4dc27c759c6b7ab9573acaf46596a68d332daa3566f1313f4ac9fc84a34a6264ad354de1a99a32f314a6192d75810635a5d4b3f4ccc33acd379946475824edaa44d970b) (br 167 (k 7 13 0x75890de496d55b6a9c4c4b53d4ae26f30db4ec4394af38eaa696a27030b5c0d7f5953b8ea123cd4a3cdd70b0f3354c127eaeaa65ed546da7e90a3cc54362618b19476162732142cf3818f33044ed5379a730d2b65737) (br 171 (k 7 13 0x1d64395e57d513152b9b89da7f2b484af869338cbcce316e35499addb6618db2df3b4ac869b6bb2774b7995316699b56b775955718b71aa6582897a73294875bb6c9daa6e32be6daa6eb12ba89374852b5485ab2ceb5b98af39fc4c95a6a4d479aa443b4e3a4e64303) (br 175 (k 7 14 0x95bcd03424af0f33982a6ee5dbcd4a579dc95a06256f3304cb89a6214af38ea1257a5c3ae164760689a1ca709ea3290d342acfe75bce26b7038c935b95b4d3562623aeb4fc759769dc4d337983ae7e99bcc89a3a95b04d58584ecc186a132b26a56a732144e0737) (br 179 (k 6 10 0x95a528ca3a4398657bcc9da124ce3a98a56969091e6a512d3069a475e6eb9fc2c30d0995885ada52aa257bccd58ea4303) (k 8 16 0x4fbcccb1e66aa72a5217092bc1e665c2c95a5b0313b79ac313c3a1c8ea1a2428ea32eb42471ab6a585875a8a909734ed5999d349d8733ae4298bce26b7109534a53ae1681a9c899136088eb06168184fd3389a3294d356e4ec9ac85334c52d4a495c2c75a76b1c64a5ad24352da2a7e95a671d095bad3f58e5a4997a9dc4de623b0b4ac89a76b2bcd036a9039ccdc15b1346529a68c1434c5958434bd85a56eb2ec95a4298b4d6326286a3b33799132bdaa9c9138188e94a535d70b12b5293738d2b8589dc752932d734add6f306d9a675adcada6979594b555531659aa5a5212d490a1ca898a732eca8bade713095bccd58e8cb89c0caf9fddc226f340c65cad0e38c2ed515295ef34b94e2128ec2d6e4c52921695a06c121699a5681b544b4bd4ee26436564766648606f317a43616b79ba736f)))))))))
(br 143
(br 91
(k 8 16 0x972d4073afae69babeae458a93048b9989d8d6a196d51abcaea8299a1a96a431314b3116d94a1aa0a7232d128cc26361173f46e16db0a34e55e08b89abd96fb0a368996629414b46899662d153124e8d9541ce7eb1a4e51a365f116b185e9cd2193a36698989fac6c122ca31a32732d338e856b6c8b4345594658d1241b046961a4fb14bd5784e65abaa36a322c51994a716a5794954af4c52754af32769882a4b6db1043fa54d2ac4a30b16d9528697b7913b6d96251a756328b2179931515274853b162569a33932d1b7d8a2a52c1abf5748427e90d1eae65a76af14139dd490966d5252a3c6e261294cd394c6368cb6d4942e12d3)
(br 87 (br 117 (k 7 16 0x4cd1ca7a795b431224ccd44c95aa90589566a15a7fa190d0ee4193e45cd51a475295553554b044d5852b582b32d5191432ccfe3066a54a32d10a3264ad242b1bcd435e89f59b4c1e6d34d5194f87f26a8ca7d0e40d354848b434b34689f22d0d58b2c1e655ce4c13b82c5132990af33043ba8c5e996e648491a5f6317a55ce4853069e2a632c5) (k 8 23 0x1dcad4642c52156d234fa1a5992f020d2331a1e8ebb88719ece5395f2ae4e4bd3c892b48b2cca1a4ed1819475dd274252f4c6362429f434b32be4fa5f0389b2c5e84be429aa7c25d3f032ccd165bec46d564fa4621a54a6a5b58c51a42bd24286b2de635455d975f2ad434eca3c6e2617af34edf6d31392b497a64154454869e89ac45395aa95e9aa46c69a768ca6abd6894f15a44a343195d48455a791b430fba78a12651268cd5196591d079a467719cb321cff5f11b4328aaa8aaa90be59a069bcd582db)) (br 75 (k 6 13 0x29c4383ebcd2f316264890b44e124750953b2c2429f2ccbd4ecb56589a93ab32a479a9da25598aeb0bd2b4b179851e729f2ad1b162f342dd69d8c18e8a384a26d3) (br 71 (k 7 15 0x47513588be3a97a651628981916cb0b1284b365bac40ca32ae9cbad824596240d1922d96db07928d82245aa3eceb9c9e6d30913ad094744f902458eb90a245ed3d1934596698bd34ceb6d828c8b7594ad14c566a7) (br 67 (k 7 12 0xab79aae978b35385193eb32f52f688ab62bacfb0fe938b4c750949e068d8a32cc68a072324dd63acab4748b2565586727798897d884a265ad3955e4f0324e51916fb09d3fa0645bcc468bd2ce6a44cf393a32eb4fb2c599524d444eaf0b6097adb) (br 63 (k 7 15 0x6dbad2f0ebb5865bae7297d9c24659bad1d44d962955a272eb608a56aa5f470c16d997571a73705ea44af8ad79bad972703ed4b93a629142596182f327c91946cb2add613e55bad1d425a61a26aacc759529894abd32db6a7) (br 59 (k 6 12 0xa32b5665a98a60aae8da5eeb18256966588d50b375ce4488c175bcd3ed30f346c69a36d55989c91a97bad096097adb) (k 8 16 0x9aa7eeb44c197b74fdd68494b393552f1a61d689b4c58b6c28dd63eb2caf571a218262bccd5107396985e95691099589465acf35e95aeb65c9c354914e4f3699b73712b2b596146cb8e860c75a66d82ad966296a91938bd2b4b12d4d31e6518f6c513e59956c1095966f32329f1ed62a5a4251b2dd642cd32cc3cbac5eb6e12314ad354db52a9c32cc52d522598909a659bcd2342c7b15a68982ab758b31e4cb4be12528bd32db61e6d30a73ecb369851b04b544c6b2cde6eb02ae06859e7274c522224ad8990b8492917b5711a8cdac58c8c46bcdd6cb1663ad0960996db4bd3e670eb36c89aceae1669ca5eeba3a6e1aa60b4e4e2d4699666dc746dc2428d9634566558bd6dbac345a7275394a6f))))))))
(br 91
(br 151 (br 117 (k 6 14 0x11342ca79f64a6269face3052984a16a4af5351965ec841c49aa657a9526a5eaa4a197a2f49697ac189936db) (k 8 19 0xa2a623994a4fa7e2951d27693a628ec342ed4a8ea633f48636e32164fb0c688a34cca523699a4f0d1335e99624da252cfc93a7f537184fb8d5361c4c61a662bd96b994e9b93f2eccb86e0d63994a4d98697ada8e5dd5c6598659e5a84ad2a89511bd8757897ab85e9527317a50a94af9f9fc55d3f50cbb688afd5f0a2bc168a2bb86d14a1aaa294c3b3a1b33899461a5632769fac6a54c4c3474aba8a99898a8b5f1bdaf5cc832967e46d3386aa71326dc612e5dc4d450972ee268dc249b0c128cea28b0e16db10b4344ec857642d1d55cb659da336ce3338bb21cfe187575182ecc532c9d9a2c3ab8e3c3c8529434435b713578a2a76988bb8ec8417aaf908e3ab93b9cc350bb782a61a319464d94ad142d1d304182778688d2b5a2c332e4e4752744ccb998a5262a0a730d21a6aaf6952a4bd54c61a3a98c8636fb)) (br 159 (k 7 16 0x23a99a42db0db89a628e90e84c2c2f6af97757263451fd21899c657a66d32328e97a2a75717b432334d89a72eb0aab6e3aa6a1684941474c17584cc7498c2d4d69c6c4752d48529758c1236d12b25aa42bd31626f3044d0f1b484af69a72a1834cbdb5a768daa6cb44c8ed0dd627a58a271b50dc632ce31c7211970b46c609a262c4de727) (br 163 (k 7 11 0x8dbcc30e36db0bd8db8c89a12242db1fcd127d86d3242595494b4fe44ebe1ec90b4cc336e9eeb29e8ea424854561d632d6262425ac6dc618b1375abc35616849311d679d151d908fb29e8da8653996eb0bd344c32791b318eee386875c2d1d484af9a8759c6849a6619974f186659fc89a7ea727) (br 167 (k 7 12 0x13b2422ecae99b6c6daa64ce3a8691d4ed3990bec556268ea7284b8c5062690bac89bcc9a8c58ca630b1136889da3b1386869475311c64794e5b316b994e89bad336d92d4ee431b084b4cc38588742ca526c68a1ac37d91946d412af0b75859d7b85d5d4346dc60cbb3b4549152524a132cbd85cd5e727) (br 171 (k 8 13 0x1769dad62f6b39673b69c4c4b498d145dc84a6a828ecce26db0db3462684b8c2f57b434db23caf89bac9d92154c57a66db8e92d57d310b58eaa7214ce264c49dc861afb1d65adb636ceb38e76799314269a4c509a0c6c3449f36e3a3ae321a699a7c475b686a3e268dc2c5791e4850d1c675a54719467d9d6a927871a5289a17210fb699c6619d685cd47da16899d70d3b879abc759868f1fece2275f1fea642c9b1964dbcc89bad3f27) (br 175 (k 6 11 0x9d9b699ac621b4d759c617ac9bade71321a799c64753b68995295336da431b11b4771e21b1b4d539b2a76a4bec233397591d425a6609c6898a4c8462c6513799aa3463727) (k 8 15 0xbd4352175a6669c4c8ea670b3ecbbad63bc9c1d69cc850d7d8db435214ee2667d7b4cc99ad6bd9fc978588eb6cd148636424a4a8aadc850d1e675cd42b321a1935b1ab7af286ad8fb42cf3458ef9f93a3ca1a7286a9a276d338ca2a5a90b6d6b1b6eb58e2623a9db442da9a8e9d6db486364756b46d133ce4eaf1217d9c685945475e6226c3425a657865dacfb2173756cada6e356275393a7c4ed3590a1a8ca1214a98a3a99b6c6daeb0d345218d88eb6d598591947450d5390a3af311d79b8c6ac2ca9af658a7b1b10b90a3a8da1afb93dbc7d8a6a72eb3ed1b3f88ea1b0b29a98a128ec6c6dc4d1e475134253e4354d1d6b1c4c7593b44ceb6d9f68ec6d5e42cfb0c3799c68da26254a975a3c719f67f0c344ca579a726aa7c8e93b8d8cb7990d89abe4f67)))))))
(br 147 (br 79 (k 8 16 0x1565ec0c40d9656982ab9aad30990796989e3faa75f2f5967da5e55c2c48d8290845a1c9b18a916594af3122699aa2449d3051d7989aa8ac134c9185b0c55d825a97a618ad256c12c4bd2d5e62571d1870d10a9497b2146596eb0990b29a93d90dac3174f1dd0eaf90d4ccbc31555436be55ce5964da6e12290b2c834dc6ac4da610a48d32568978d68748d5f2ac99bab2cc10cb90a1b3934df623a8cb2c34e42fb2424a9525ec4de6af) (br 87 (k 8 18 0x2730d524979a3210a368cd48d98256af41a2518f65ebed3b9789dcbd5a4e4912d4a32b6362d58244dab031562ada245897ad64bd395ad43a3a4687272426d64e575918d110c575be5f5f10d4250e34646991a23baae060b12ca1b03346364848b0c6af98655a830389b2ca921a354ad246cb50c4753bb493bc6c6e06264ad30df6d30899f653c85350aba7a42b9c0d86474568b516ab1458ef2165bcc609969c95752cfb46d0e21f06bb85ac8d57af88da1e7610d48d1944c86c6d0e46d4b3ecaebd2d4d10d181b2e5e21d2322c16a9acbd325195a48d82bd090cbd7a438a352b44d3378c120689b2d562429aaf4cb798274a5b3a42d14d4bd2369c8b560c3586e3) (k 8 16 0x992f44857a0fb0e238bd91a1c4396290aac6a886b04972b532af89925f095ad7a55c2c212bd2460f88e872ae071b13f23d0eafaa630556eb055c0c8b2f43bc35966abec908ab25d1d4852b15f90a6a8191e8b12360b44bd65952f30c128da2869562b57a57c6f23dd68d87713a4ba3290b2d2d28460af5e61466095abd7d82f4895193b751e65ece44893aad1553a88a329399aacac181b0c242d52ad8a689325495a28a75aacd5608f311b859f67997c85cfc6f5890d1830311b81a3d86d316256885a8c7990a3ce6aa92957a5a8a908ecbd330322c5a90a46d594a53542d23439d6bd2ad8230460946bd295a227e37ac5a612f65a5a2d8eed12369cc3458af586e3))) (br 98 (k 6 9 0x11e5194e27df61470335626c32064654544d76f324679a268d8909dc5711aa725c9f81b2c54a6a8997a4850944e06eb) (br 140 (k 6 13 0x23d21a7a769b93f7193f425971b051cfedb4fd7a5d9aa5a98665c4c619765a996eb14f44d7a5a9aa61996f3) (k 8 20 0x899f630dc61865da7f1338eae32ce3bb9dc3eeceab99c27d9675903719f6870c17d9d671cdc5253f56545475c6799f6a718630d7a4a87da9c5751db60c251ad32142451c352948c9ba8f133185ebcc2f643034342f67f1348cab430991e626266122f4d18d84c94ad12563a12a794e5492ad4491a3646e42a4871cdd8725e0636cbea763aaf4d51f6818ea9db44b52ec5392ecbbd8eb1215eb6cd11624fb2cbbc48bd1e49cb4549a89233ec5d9c737a1a6c56889a1b4529365659216a8a4a4286d7d5161945355828d1314ca929c8b3d3d4553432e064a9b6719d66897a519e66ad64b0a63991e69ce245a9a28990a1a1322d495799f7590d14ce24898ecd45688f264911f679a1a90a7675a12851147594a5525286d5438ceb90a1b355e84dd456da062f503525d68528a55555356088727c99295a2a9))))))))
private theorem closedC2 : ClosedState 0 238 (0x101404000000000000000000000000000, 0xc4008800000000000000000000000000) :=
  (br 131 closedC2_1 (br 103 closedC2_2 (br 135 closedC2_3 (br 99 closedC2_4 closedC2_5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x408001004002000000000000000000000000, 0x131c4109480400000000000000000000000) :=
(br 129
(br 118 (k 7 14 0x2e56992d456d13d75a5ebdad727554e10439e73d9c972aa9f2b3125a88875553b93a6abf1e69c93549d5f2d29ca6cbf2ce4b4f24a798c12729abcd2f5fd4e5f9670d145a7a7a5a8acd553d9790a16aa2ce54f56ac64ed3d4e5824f5354e57192bec515511e5599785cd464b13) (br 93 (k 7 14 0x121bab5245a3c778d6899ed6b151409b69cd5c44d4f4789a9b6a7a468f1c67a3d88f99c9425d3351cc745d674788bab453538f72f112ac8d120565554ea26c491e4b927a99c664a55d4745cd729e6ac124a9789aa5e5e64b75514075bcc9471116a26d3c870a327528f3560a8c578565359ed3d3353a2ef3) (br 88 (br 153 (k 6 11 0xa8c94b539465a265f8cb6b9de5b05b61cb59c8a779a5e1175153d5f92e9416d4e5fa2677e3c86a2692d349295a60996b3) (k 8 17 0x9ed5d2745ccc927182d725e7bab26a9789ac8c9acbcacbce7aa72ce2e240c95874d4e52d67a931967993b3cc3cd2e45d44b6b196690e5c494f9295999ca5e29c3a90266c94930cd92b02650cb4524e77b948cad67a4f54f9de349f8b8c96721732553e6a9da5e25c72d45815ec8d0ce5f9d640ab26dc9c2064aa29595ac6492a5f353be7b830f94867a86856a5f51384efa2b0a5c44bd464595f519286d485395a93d4953f4edcb7925e4f53b2d5356093d798a8da45f5239ede64b6f21a4e6324e5199285195e48b4a58cda66995451824e4da66c945855953e4eaf9de9aa32751029aad4979e677b967b651961f665a9f2728a8d4d67a32e1a2cc6b32c59d9e322731957ce1898b59f6a32b5df47)) (k 8 14 0x277135195b3922647936c7966a68f6c10571bd5f6bc9457e272f2f25ca724fe4a9898f5e4b3696324e5de49d6d4d45846570a6b3109cbed12658a668c34b39971953c2b672efa38c13942b926a3564c793ebf4bc295359c94f6090d4659697d1ea2a714d6b8bea9a815649324a5c98335179929969ca9b23296ab8fb19e4e26a37b2e7e32e478f246264b946535928a19c93560d4c4c88cab4a1a6935609655167347040ab2fb93a6a5f849eb25fa648965cbc508cb3aeb2138de9abcd4f3d))))
(br 101
(br 113 (k 7 14 0xb126450886a2ce53452224e13a2d32af24c9b0995795a499367f34e37846abc9124c992fcb52c68e116af26ca12c64e8f19a3349915c8ccdd5e1224ca6acd5fa7c142db22cd15793e4d849ceadb33521174995a8938ba4cad49f5fa5c728591b44694748d32d1112369c335182448b3a7f4323c934cb944c90a6094270c359a344ad3844f20642264ad2057e43562a7) (k 8 17 0x5aa5c7f23cbf14236cf9568cad72dc9b9ae36ceba38db35e6623cb73acd72fd262d4cd284d130460a42e11a2992b8d13946ba4cc227caf2fcb735c5fa4cd62cec2ae2db12726c8d3349920d12e53e450b44ea132b5304ad24cff29060bcda2598c1132cd72a427c8f346cd73ee522cd1934448b94f91ca66ca6ca27ac12bd2f28cbfa889fb450d0cd3f9829f132b30c1728a12066a4f96686bee8e2b45fbcccd99a9c89a32545294f6e2c288c9365bb6c5a9226313df22dc519225abe4da35cbf2dcba95af9408db0ceaf2dcd729e7e35d3327a8ca763e48cd1d599bb6c819a8f9232a196f7159d3f4d4eb4584cb04a394e99a448b598b51d4b0cd5554945fa33472a292d9420a325fcce1a4349a96b3d4a642b12e23846096a56e2450a6a72da5123ad4f3cc58bed31948d12cce54fd3315))
(br 87
(br 119
(k 7 15 0xa79ec5b22c2255a50b6c28512eb24afb4ec32a6a48cdb3ee4a0eb484b245a246b11232a32949f4a15184c9474651e5918c8b116832856eb10f617b3dd1d3da1856d1d3d4a4b3759297da9c294d111268a856e0ead13e52156aec36ceb29cbb928909162dab4bba18708eaad1d6b5a6672e305ae244855b591ca9a95a9928eb72ee8715)
(br 113 (br 199 (k 7 15 0x1213cab51b166f3045b05253cc90ab5138926a4951ba895145535c498751702395954f48d17e539fce1b890d346623ec8b5ed1bdc9252b52f3cd1bd492f3cd1bbca6460a367995a3cd1b4c8a3a36992cda4688d19086898e729f7435ac3f60a9a18f4349d359788b2ede75924a29d6d609e719) (br 192 (k 6 16 0x1212da53a2ac1075534e190b325995968b12344b34c91226589225828cd0c94899214ad3290d488fb3acbb53c94346f2b493294c6c458a75993ef3) (br 206 (k 7 14 0x27cdb2f294aa2d792f4ff064bda148d9d972ce970ae4fa5f37296af9f72703b68966a7166639b62ccc736ee217eb336c9f9a96956519868328ea8aa64a5285250a2ce5996157b4fe8689a62ad0a73aa8a8aa4ac16886dcbd433cdcb65) (br 213 (k 6 13 0x295a29fa6a868eb31e5e31e4a9912e4c92725d8731f06087a18e75e26a5ad96da8a8b153b0449db69f98e50c7129645aa7276157b36d3f688a790ab445896b59f65dbcd1b) (br 220 (k 6 13 0xfb22cb29739cada2c686a694e8ab042ca8650ca7295156894353642ad1156d97675cbc53c9427df65dbcc9aa1b1b) (br 227 (k 7 14 0x4bcccb5e48b076765c3ad436ccce2ed4397d1c97cdc3ed82769e69725eafc9c72a9c3ac7dcbd1e3ec5d4cd68ae29ace52f4ca2a4bc9c8bba1b5e3921a68a6a72db4a74558231cdb159ba99a8ab455a27c8b2ede636d354363765) (k 8 15 0x30468966991a26dab459bcc459b622e1a26491295ca2b4cd90a14297831956d33a2a51d2e2654727d2f9ba4e3112159a1a9793e2b4996892f6da8430b3f5994b66d6b3ed8e1c2b6a33856d8b331c8cb6ee223679accdb27e6a625a9165695e5195661a0ca3aa2a99334a52844cc94929459c8a2d0d514beb294ab449c7f1c5193a8a2769152e95ac1688a59b72f535433cdcb650b352d0e4bb0e9ba4e305434bc68ab4f31c8a18e75e29aa1b04ad3ceda1c339624792651948a2a3954e16493ca49bda4a8ad24de524f5139ca32394c45a5194a473af0c736ee2869a29a9cb6d1a272a447298e3c9625fa9ca1c56cbd5))))))) (k 8 23 0xc14bcb71735d8a694a2b4b1629ec6c5b51a3f8ad8c85691f851635919d6f130fe5d88b9fc2b48a45876bb478a3a6e8bdcd3b2fd3c529a248a2a58afc465da8aacc97b5e8d852e0c7f118db54cc73d8ca4bd374991bc0a7631cb35381d4934491a484f9568fa4896a5295960c8d1f542db0db54d6e3fb44295a244942494a12b8fa499229f28617a6a2191a23706c718e50a9c9aacdda2b294b0423499639cb438a9290972dd1e72a6a508fadb48494c5d0d23672be56214a488fa9f5dbec5f9068b8a513294a7e8b9167f464716883b4bba1b450d45d373189ca528cbb51559929454932ec56afc465da8aacdb622afb4fbac2ccfe22c9f4489f2cdda0fe8b5887297f151ca45ac4ed2b8b353866a7ca718d76f3)))
(br 80
(br 157
(k 7 14 0xa2ad2c4a528131cb345c3b6869fa72f90f97698e4fa528abec768d65d962252c1384ad46ca349897aca49bb45bac4763049f3ea2edb0b71adda2ce2a5897699bcc22d0d344b39b989a1bac4e4b95da8e99a52ef)
(br 171
(k 7 14 0x4da5d173e44fe262ed4b9ba7c832cc8d88d9ea8698a9c7ca2e598bb455a2fb0fb2cc8f60c6b51dda498b728cad23d6252c5bc4d375db6c689b64fbac948ed2c41dab23eaec4ba4db6598a3214977cb5c4d5765390a4c545a38aca2675adcad8a85dc4c853353f3ae52ef)
(br 192
(k 8 18 0x3b5212ec4d4e1b0d1d511471e73d514d69a35124b31408421e7a2dcb42585c37913dd69a223755516429896431cef45d61346f2991622267da7b1b1f689a7af34951214d9ba1a89a4a8924a2a51ce32c5152cda4688779af832434d568a74556e0eb43534453b48d608fb27a58cdd130ea5b94e58965e660d5f5348a94eb72a28aa669e9daf31483ccc1718e377d0d3744d0d249355c44f54e27b45335926ea6a7a8d93d26d1729dad14e3de157192a63290a1a8d4e5d95a8d9e646d45948fb36ddaf9)
(br 199 (k 7 15 0xa713d6d28a92aaa5dac2a8ada892e2baa637909b9b9666b9de7da263b64a98a7b6927a14e488da75295a24093dc2a1b5913d5d9334f54e3bca74d5633915a9ea363ed4346e8e76be425efb4dc832cc60b8d2e3389b38c9f4385dbccfb27e8d154e153817976b6bec8344cb32677f4dca75b853a8c9f10ead14eb7495de14f3d25f1525ea8bb5af73) (br 206 (k 7 13 0x3b43b5f2c2a6a869a2a510d3454b2526a7ca1a1ec4f5e563244da1399aa1ae32c4f9ba9d4539711b50d718f976a14719125897676b827cad5152e286a6a35d76b694e22d3f1a3511a2c1948b729ca1a5e94becdb3acd77692f2dc8ba4e5b94eef12fc1ada53b5e6629c4b94ef317653cbc4fab41d4994b90e53b05c650e2b73) (br 213 (k 7 14 0x3ad4745d271157d9e63b54530499719d697162498851d5c63053e870a33ccc628d1a70a9c4d50d27d172cdf66d9d6b70a77d9262b2b4a52c112968b0aad71b1c36d17b8b0a4e66a2ddf2d70d7a1a4aef22e93859bcce33acdb28d2e304ed4bc71a7d0e182fb38c5da7e8d154e15385dbed6d3cceb29d6e14ea3266949764296ab72b525778a31da8b16e54546bb25cc14bdaf73) (br 220 (br 185 (k 7 13 0x21cf92cc9f2dc689665393e79dec798f317ef64393e8b13e4fd213e54e5baec2eee213a8aef176bda2e97aa691a26d727a8a8f945cef344b33c8e34a515338b8bbcb3346a2496c62cd82fb11692ac660aa2535254bf5e536da26b3910e8bc970648b6c598e34f9166d88d688bb38d2977a2aeb) (k 8 19 0x2ec5d8d675a366de0c3ad6e479ae599ecac8ea2ee6a52a9c8696a52a6b6d0ce3ca4494c5438c1929ce12c67224a621459b90ea6a26d2bc9692c8529c258ce48daeb793c8594d452b450dac959295153465229cbb22d3f46ced7c88c7685dcd527132949f2769c4efc192745cb319c873bcd73d876a14b54d6da3b4ef48959225694a62a3f0da46aea1b45d0f5759299a5685b914ada28b72654a14cd7304608f4913a8a55c46d434f91f2ed14a7cca50a4a62a5b11a668f95d46d434913a8dba29354364a3e5295a8ad52a2a93)) (br 227 (k 8 17 0x6745c871da60a5c5d9b67db1c8b9667cb5c528715a88942834ef09ae0d7626cad58894b072f3051b719da182e33b78a4f16a45849b04ed4b8be378ce438b33eceb5b9176b9de7b094dc5593e56a112e33b50a9adb45d9c676a44518bb7198e384b7759ae38d3d7d8d777a9c79a871508ba99b6c1a2e3acdb2984f90ef329cb750dda28cdb2dd176b9634fe5e4a46d9d45d60871a2ac11de6da8c5b94e9f9aebb22c914686daa29fdc46da2e3cceb4396e53b04538f35bbb46da2ed7cd97b2ecd73bcbd976fb2e276baebe38cb727292bbcdb35e4773) (br 185 (k 8 16 0x12f35c29e5ee3454a18bb25f0651d3338cedb6897538f33e4ad48a2b3f1694da965c54575871d147dcbcd7ba99ca2b263aebe918b138d154bcd71f292bb6ea790e3ba89776ae228dae8b2e2768db3be4a22b7116e53bb5e638d7b36e5f632869c94321d176b93e53853becbb28cdb978eb28cbb29de61cceb214a72ed6e28c8b469432dc98ce52f91e1c5991e779ae19c9f2e29735f061d677c94acd0f5e252b55d4551da85556da28c8525c9f2cd4e8ad443cceb768b6b6d3522cd14357622cdb0ba3a932970ea47a1dc68a875b44b33b54ec1) (k 8 17 0x2eced38c4344f938b39a8c735d1a3b4e24a54d38ddf8312e4a4bb17c678b90e599de3bcb36b9ecc68ed428ed3e56a9adb47598e77a44a1c54b8892dc6f22caa298971435854d515b483bdc7711c789384539de9ab0ab19c98345cf32041b4ea52b450dac91710a36b1a8ae14d11b771948a73b4bb5d48b14f3f46df2231da26a63234713bf0638ced2eeda25cd72ccf6489438a8e345475e1c518a5ba9e43b64a2eceb5696e3ade73f2d24c672339d6a1ab3510b74d5b659a1a7cc6c16a3ae25a944a72aca52c11181c4c8da4688d3346095b4522aaa3b445928b73cc995287b29c29eeac11823d244ea1dea714e77b8c7cbb50a2b2a8913438a96cb8b0a869f2aa9453348d9a9751b47b29c913a8f91f29adb5831ec915a8ad52a2a93))))))))))
(br 73
(br 157
(k 7 17 0xa347937375fd7351d1721cc725c47accbf0e536d0d1da5da2ab951936252c15993222ac12eca35882bf1963a8c9922cb3528f9484a33055ad7166305da264f99ea8e8a93e94bec5353946d66419297dbac5897694a7228eb1a189faed334a55aef)
(br 171
(k 7 13 0x44c709373721c9711ebf0ed4f5f23b547454a759a2e09b225633d455ca51d3d21d156dbed230a325df260929728b11c246ab49b295b622a94b049759b5c51d377d939177474fe26b193d4545694a51aee86ef11759d4752cb3d4d7f46d6636e6e2cdf616ab72b4a8ce5deeb)
(br 192 (k 7 11 0x61498be4aaa7a98919436c2c11f627afb3ae9ab715a435f66396b3ecbb779c743312bc95fb493d5457150e3245d5f5457194c949ba629ea5222529719d6235b71b1124c9f2464e54349f9ca8ba6286d35821ae759f74d5b95f45cb5976ef27afb38e8629c75d1c75adc759b6b5a46afd9d3717194c5e4b73) (br 199 (k 8 14 0x45efeb58efa193745cf72510e7d97e5393e6bab4719665d9f66b94e3aca73ed3ec11de35d4b7d9d66da8c5ee669ea8e5daa68993d2eced7d8bb3b5ae2edd6b71177d9ae6dcbc3ec4f3ac99ce5322665e3bce129c712fd460797d9de75a2a459cab1115b59365d9f675ad56e45498ab250e328107f224d74bf326d6148c9236b9b67dbe55a1ca86bed2331d331ae7d966db162568e153b8ceb608b32fc9b1f65fade3765) (br 206 (k 7 17 0x1354945685aa3cad588589b45922c9f44897dbf424bf1a26f254bcadbcaa2e31aebb24aa1a5eed06d395829ca5f2922e24b6b5ed9b60d2345dde979174bdb73345492a5e3ed2f1174c91f2516253b049cc6cc2ab5c62b576304b10c192e649fa9697a3771164e5236f99489731c1d4855b4a76094a56b5c4664ab095a2ee869cbbe662d4ad295da1322ca62bcd0e2b65) (br 213 (k 7 14 0x14b4bdc35bc26cb39ed4d1348c1ee8eb5a2eaf9179796745e86fb1176ba5e25d3e5f8bf2b64a51b6c9c97629d4626cfb2ed295b8d9a334759d1792bbc4f982539534bb8c2ce8e2de7e91bac4ccb12ed29455822cd4a176f92cd5a4952f12ec146cad7186b93ead46ca36d89aaa32f21b5f1768ad1c86a2f437d8b33edd63ecbb312b4a528cc949f97694ce5df65) (br 220 (k 7 12 0x2b5c77b0ad49536ef22c22ddebb16360913568ad97946db0b71eea644e5ec1946c98c129686fb12972966252e5435c644d376dc6c16eb3a98b322cdb8dac691bac4d84bdedc64f92550ca37789f35cb7458d75d91324b3354c6ba8c35e329acbdb615a6097b92d1d171f2728bb295de8bd0c4f9b72f7d95328efb48dd773) (br 227 (k 8 17 0x2eac2aaa7294b4d2525ca33252c228f06279173dada48ce47da97431b72f0db3eceb47b2ec3851b6c7f3ae6e50dde16a669d68f3be2e5f92f45dae1f65d93ec13ac75a8d2e25276becd73ad6e3126e3069a4c9463acfb5b87dca4e33b5339298554448ad575496723bcc9bed4ba18db97a145d494d54e52969a26ce33ed4ba18fb36ceb1f677ade4a3ecbb36e5e4d08b2cd0d8d90dcd88da87674de96434a9a8e8bbe444936e528eb310d6094a56a7df652d8e1825198f4b22c6098e9b18ebb1825295a92e6c7ca2efb6b939494a9dfc7da8d1b2969acbdb62729b22c45aec51b6c72a6efb778a393f174fc98a32b322cdb43494ac29cbbdd765) (br 178 (k 8 15 0x13554ca1a5ee51365994b0d14750e36a9c5c4795a9f1823ca1a26f5328e4f59d177c8a72dc9b7299759d3751d6621ac1294ad4fbec38532978b3224a760b1c294b1478b12ed82234e18d9474bc5da3c872fd5a51b6c8a9ca4b845175151d48aa15824a4b14c8c73948b2cd4a30a3990a45b6cb33e4a356b5c23d1b5fd662cc9729e6e2cd0d22c9f71840c5cb3435f6eb162465991f6f96155a2c49f916992e2892a319929292a6b5a6e98a273f22c8ca63519c8b5a2cfb2ee86ef) (k 8 18 0x5464aa68e256c6428a89a6a5f690ad8c9645b95a3ed82b9183439338ba9a70ada48ce43964a389936256b60a5e9cca456a725bbe428c359366d9f675a3cce23d2f38c7f3ae6e11f294ce2e287471469f61c4fcdd177797e3ecbb36ceb1f65fa8d2e26cbb4a45da5276bec76bad6e22ce525c94b05ae3052f8a8c4305f6759aea888bc9453b0460902ad4bdc6294ad2dc7d9b6b5b0460aa3394be52294d77689b52d1727251a4a97b6c4d9b63da2eef9992f8aa144a6427c93745cd729d82246759f74d5b9172d65dbbc60a2e98bec60b8e8628a60a33471d6b7332d9a9698abf671c66dcdc5c65317928e5296e336e5e4d))))))))))
(br 157 (k 7 16 0x294609465bd2910d474ccef3d8971cc7928cca0ae9728d47ab85c966972ff063bd22b125e608eba19e658c541165c95ad72fd461f6d11f66b9667cae52e14b432dcdb4bd8e25cc760922ed0b92b4554fcb7305ae4dde6759debb18e759f6778b90eaad304f350e2a434c720494a329b24286a94f92cc8d2444a53990a7e50cdb46df2ad16656b05da85) (br 185 (k 7 13 0xf9394608f94fceb3be52a887cbed233ae8e3be66a714a48a7229e5e4c859a9d825a95ae31b659a1a7cbb45a95b15102ac89c9c2fb3ae8ea8860835b954aa73bceb94a462b48b9f6c18a8912d44fb05db57) (k 8 17 0x3eceb3bc779f67b5b4650c79797e464b72049b3858248872bbc9ebed9a3bc79a36f956a9c2247124425de68db950d08b928f28da054a27cb34c96d60c7b26459a324d9c2a76089914a4ca47715a8c10a59cb638556b8c7c88de0d5f144f3529852366dbe55a5c48143582ed159608a1ac38556c544c9f2408f94fcebac877966fb2fceb48e8e4f6a236c225ca5691760a9cef3ae52224779b6b927e8b9b64fb0440ab62a27cb33e47cab44fb05db571f675a323e4ef4fe7aa8a462e4c12b62a2d4599f2a5305da3bd3f1e677aaa9fcf5514cc4954e233255296679a361c2a7609595a95ae30c1b8a1a7cbb46155b15b2e3c13670b0446e52a52b54e1ca8690d92a9452c6c99304b89e6b5159c2ab5c61e4b096a48be5da8a8995647d9df4714e759df2913260c5459a327cbb6af81))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x408001404000000000000000000000000000, 0x131c4109482400000000000000000000000) :=
(br 99
(k 8 15 0x2473d53d334ecb296699a7737276fb11952972136fb38cadace9ea3f0348d3210d166eab2a1470ad447dc2752ceb093ba7cd5820672fe073d2774f4dc36d3b9393b48ebf1f4655b3907d9766da333b9c87ba8ea7a8d5e4ccb38f926b70ad4e6463daa68b8c128d268f89eced5324d178196e1469e8ad90cec40d3b5698317197579392a4b99daddf62ec57bed336bd0c549326095a3294e4885baa6fb24653b8c48cf6db5792354d333ecdb2dcee36c5498365498a9becd750c49b8d230a94d6e2ca8a970a52db8f9712a254a6b2314b439454cee2db2966dc5c48aeb5f81c940d64dabc56eca93719ee9992945c49a7b656d97650cb736e761c29eb8c71afc5457971acf25189a8af290ab27cd0e072f)
(br 107
(br 95 (k 6 12 0x90a6b3b17675ce4a1aee75d5d251214353549a664d9d72f21c55d3b75926b745c8c8a92668f97822caf55c8754a164a23ea922d6edb) (br 93 (k 8 15 0xb91e52913348e7636d175795f4ed23ab8a949a868f0a92d51e7112a5aa3739054a4c54916af2e4a147c94369b64ec8722c92a4c454ee7120d52538f906db08459dce2a94a8af52854ced6a2aea1dccab8fd252524dc6d42b724646d4f4653950d379d82a902f92e48aa4a4a902a94987ca32790951dc7f46a323caa4468f63a9f2b9578a93e542ad152c092350c6d9e6ae4e54361e761e542285257b86da8486a26a1cee36a3) (k 8 19 0x11e56b6c991dc46e1a236db9a83d9327747ca1369f2a329c51acc8da2c24d465151556aa497050e7e4ff32a88aaeb4ed3320c41becabb6c4eeaeb0a86b30a7a1a2c55d0a5096d55e771b548cfb7eadd4d7312641bec549d74321a909f3131371b13b8987f10c7356d1fa9b6d5e47c3acdb3c95e45dcc6da2636c7f892269da66485d6599ac86a424ecaf9a933495b71b51adc598ad6d88cc5c869529a9b69f8d357139adb2e28d43b7a664ccd33b1298daa29fa844d52151a2628d133ae86af47d6eb5)))
(br 104
(br 113 (k 5 8 0x2ccbb167031615d93256a7c4b9252b53f1f0c12cc599828725532528a32ed3eaf) (br 117 (k 7 11 0x26d37132478a31fca14facc4c94a8b93ea715a8d946379324f89f26582af12f3050e2a440a8cc1798f3305b62a4c10f351e6a8ca4f1f4fafc5f90215294a328f1a53b28497468f3494a3304a12bd3ebb) (k 8 17 0x972849f27655e3e28ca950adc8f94248946ad0b78f8d29dae41f48a2a8eac123e34942a70d61cca5304a39d95b28cc12cc7b4ee3ebf1372cd3e5397e4089ba329f438979d89b1a56e1529f2dd42bb17e9ba2621cb72fc4d92a4b94a489475713b60d94ee16e439dcbf268a52448ccecd24bc568eac146ca321aaa93626e7314d1e51add5e12fa2914bab1a369d4a525454c954228d39272c10a944d82598c128c6522d6e5fbcc28b8928d35b8852aa7025ee53258fb6c4b97e60892aa57624abb2bd1347c54ada9398240afdb7030a326d6e47c695c98209b519164badc28d6eaf27257acca28eab2a2ac16d8b72048727c2525320d135babc4794660c0d76fb)))
(br 95
(br 123 (k 5 11 0x1194953d429264353d5789f56c7b8fbcc9ba7b3b1264f676bb13f4849bc35e660a4b13) (br 113 (k 6 9 0x28cc107f6091654d2e51a4c43926458c12b5b690966af2a6a193f36d4379c7ca9ada93a8650e2f03) (br 117 (k 8 18 0x2cd032b49da06c149425d5212a5695c81efc5392f8f167774c8ea26ca54089dc344ca86a8cfd354850e21c7512a3ac35217089cd0ce146562f30779aa7644d4381a432f0ee9d9162873b51ea697a427b0af26ca5232b12b45a63ea9799134665e15e3d92742aa454ab64a02aa1d124590258aa43d96257a6d82db10d42894d5d2f899575855b55493cf513b992549d0d4bd138182cd8292b6c2d66a1593bcfd294d4a354a32f38fa7c1ecb35496a5188b254b30d65991edb2b292ac293a730d4850a2329ea87970bc59dbc90a7f5b51e76b7) (br 129 (k 7 14 0x11f4393ea92c4a5152851579ea1a8f84f9623acd52792b0447d83392772f27a92a2611f92a1c9f54ab45164a9084cd2f548ff8329d57a8ada29d7f0a754c966a2e525a189cab25cd0c5ccd67a27f891b73550e3ef3) (br 121 (k 8 16 0x9edcd1356c60d2c60b6c5a4546d3652cb530d63d9dd524fc675a89cd950d50d134f58251925565454f557c08a1a2686b0495294b5113654772d9513faa4a3b9a145c95a4d475455824283992d3d2e56a5acadae52e52d5b45d4327aa1d5f02518b527ac128eca9315153d3d465b62e5194e61a555434f5379a97521b63908a8a8b139fcec9aa424962e26d3b8691352d5b2b73b3b9351c29a9370d44d3d465b659abc9f9024cd394fc874f854db465456763d85986b4fa773fad87313c6705690a4a96d52b5699cfed24fd723c93fa9aa4439060ce874f9665895a49b042e5534ed528c8b39aabdb71f) (k 7 12 0x11f4f5514648ca262333b47cbc54a662a55a0f657aaea925cad42c940fe778996621ae126d3527b81498e121eca2b69354cb344d5e5853d4bd39436760e18992659d5d398fb049793b9ca4a0e685ab8ee2ae45a76a93063eb7))))))
(br 96 (br 113 (k 6 13 0x8d588db2c52eb325e498934ba8c50aec2cd26868b5a1c9328692c5e0650a9c4690e518439623f91aa8a4f835b5156d88724d2f81853a644cda458ce61aaf) (br 109 (k 8 19 0x139206b2c949c9733d0e243879aa43aa3481b853e4b846a535122a9288942aa55e2bc86a853b5bc4c3cd3e4b8c63ac8749a664ed1b27c3196e4fd8d3347842a2aa2aa41acbb23eae9dadce189cdc1729ca528914c40ab53e1e689089358e25ca7c5f5483aae294d5d7f5d56b4954221d064a49e95ef34e5164a470a5257a475715b39478eb1129e95aaf4993549ca951850bcd254e4a35bc7c47d0324d3e5184a5c293a246b1467711aa109354ab55e15246abcb9a069f22ab75c88f2bcfafb0b90e329a88ad4f46150a8ad84b2c6cb09299e83a2055b25548b49a4b9082a9163399a84ba1cb95bacc5870a40a1acaaea27699a5f554e4aa1544350b5771435a28b8b326d1730d5a8a7cf5671722a96b379a9612e3692247921a9ace45095f2915ab9252568aa1af1449aca8195e1ae664a2c294cde2a9b) (k 8 16 0x97963171525ca730d09b4b9723e84dacc214e19faa48fa7b351630d45d6e5190d1174a50e5cacd4e4353545c50e1a9e90d89946b3578932bd3b21a9d95e555d56526ea7a869ecd5151d576f30ea27ab350d1f79c0c4a4992c53e4d4b51d4a389f264b33b9434350e8be0c9ba2e7b10a5aa6b6d042aa61a2c8a99a93e27d668bd5d5e4f4a32c4991dc4c93e3f94658acd4e21b456157559421d1754a72949c2a1c943893e53b23351d57644c89a3c8b29d4310a92acca5937899630d10e58a5f17152868934ed66a1cd56eeb1359ba268f891cfd1728b0d29f351c3651724da853b5d8b34d5175784d97254c353545c79a269f1365cacd6ef7))) (k 7 12 0x2e4a14f440f4a43c9426af357a4b19142588979788f2be364ed3f4f5457989721caf568af1c2a14ed6f1327655c47cede6318a12bd3b18f063ccad2768d9e68f17d262dc93a9a6655cad5d51958457cbc70c6e27370a92e8f3388f32be722bd5792892aa51e4655a51acc4f8ad57a06e3))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x408001004000000000000000000000000000, 0x131c4509482400000000000000000000000) :=
(br 121
(br 104
(br 113 (k 5 8 0x52acc6dad426d3e4694ebb304599b62cd3e2a29f5dc7c5691e5d94e116a8aeca719d3ecb) (br 93 (k 8 21 0x2cc8f95140d0e8f08754afc4fcc19e8a9a8a522ae5faa23e9d6549dd87252c3a1c974de76544a910e4ba6f3bb29161829dcf48927b6f5948b4a533348a89519fb4ea9a1c4fca922d2367182228e259854cab35235192a47f43839aa6770b93557d192a44e3046e5ad7b48c7754c8f571223aeae4ecebcbaee9713b8c8a9e2d3b9acdc29982a78f83ecd52954434a527ca341d4b5aba2e9bada9b16aa95089ccf44d92e54b0411af9225292a4ee4bcfc8b17e3e9535165a7c5088d08b4aa42cb4eca14d8a326d17565290ad9faae3c9831f4ec4b93e56b2d9a097358ee478691dd4f1f4ed0eb7) (k 8 16 0x2dca93accb196b527a92afc2e4cd20449d6a668ee7f2b53e24e3ba6e9f5992e15256a7c8f6588cddc3f15c6b21c54b6c28c63a885d54a7d7e10f3f1e48b3955126a9caa2890db2259a1ac8b439739907f1cca36d8b628cb97d87365d5d6e244a52d5192b41fd4a5c9324fafc9732c0fecd22c872e732abadceb1f0cb2fcb78fccc28ca95b94a27c4c94ab322cadade3e1664584aa2d5b5bc7cd23ad4228cbf4f533818912a46092e48a648d2dd96a7)))
(br 102
(br 91 (k 8 13 0x8ba4c9daecb110b3d16aa7a4a8bbdc6d9ca8688a36cf9435215a8bb2a672c7df65ccf78b84990d395969dccca7a4a9ea632927a98a26f72a6599332d4fb7ca1a72c7f8a650b5ae73744e52c08bb4a55e29e58933292ed9644caf132cb7b8bb272b51caa9a6afb29ea9a87252663e14f65aa6f727e64224a528e3e5d9ee3dcaca731f1559ea3f295a89fa6a72aa64fbdc9eaaa98aa672ca44fce54349f65c7d323044e5f29a9caa9c7c7caa686a42bb7d9312629aafd433ee2f57) (br 95 (k 6 11 0x21a90a2e8124a2595e4c96a51a4c5aa8a8ba1a5d22e45c48c94b522f33b2925d08994cc4cc7d124cd259ecd44c88bbdd339aa6c70a9e4c8e38ba6743) (k 8 15 0x25c2d4ad4bb2c939b675a8c7194a948d658acc495336d8a140e2e3ec4a9b733495174baec4d4976d9d612e9b1f6a7a6692b85355d8976595f53d174d527599dc5894a6095a518931eca52c529599174dc45eea9fa5cc15d9fc6096a589d62c5661e53f46c975da1c43a2e25da761c6726d5745ebe0bb92d7d3345c994685a98258b6c114b59f8f260aec9293258b2dc238c8916a4ccf48bcce6a32cb393a7c21b2524b3d5d8b11f69296a55e6a624ad93b6c43926b32ee3e494e149e5259c7725d27025db735484e52cdf63949f4c96a3912750df650d279296a6571abc24d9657cb527aafc94bdc5c6d93f3326453e2e5aa4a52933894d93d2cc59d7d1a2ece330471abccb22eb39a85d9625ab6d1738c36e4a8babdc2f7)))
(br 101
(br 88 (k 8 22 0x23caf4dcf749c45adc2bc7f22cb52441d6145a9823ea546d6d85793e49db67d2d4fb54892cfd663ecb55353916b757c89ec9d332d557818b527a8abee4226e7da7b21538246e2c28b53047d4a8dadb12536cfa5a9f6a92cc2d4fba6a72babe44f56a7dc850313d90a9f965509f9b8ee3f84b48cb336e4eab9371dd575f891c34f940d4e1c2a92d4eb5b9ac4dd5253d152d4611f52516efb6d93f3ad66464a750cfb4dc5dcf5f250c2d6f33d2528abee421c69913b4ddeea89c6b527254c94fb869254f4bb81dcc244b75a94e3e835a7690ad4755569a2483eaa4b50fb03136db4364a60a042fd225d982ad) (br 90 (k 6 12 0x11f38d152b25f9522b536f7059a5ca72fd221fcfa0ea2ea3cbf29cad4d8a775a4c0ea93489d63ea0424ee33dc488fa934b97e25d5e1fc913dd02db1f286886bdc932ed1529d36454f7579d6b7) (k 8 18 0x933dc869f242adcdb3943e96eb324e6d9c25b94e7babc14e9f9f645aec5dabd3e7b92522690b84eb1eeaf5b847c735ba246b4cd1515e4093699bddb63ed3329cb33ac9b49aa43dd76429ca174db29d5e4bd3f29c8b2ccb72bc8fa528ac4cdb3dc8aa527bc85528d020a4d66549c26d85d8669f5797e9108b29d5e22a17abd3329ceb5b81a55eb714eb0b849323552950539c6953dd5e598bf0ae4aa6a4d49a35bdc4fcfe2bace72967151ee57a9c9354a641ef254cc25d269954854b845f26cc292a54abc4097e916d8eb5985db84385f6999545f14e4ca6c7b9164c94eaf0a74292a917c8a736cbb818e3455294f5870af94a2afb90ab44fa2a4589522c57b94b34350327c9aa06e1538a929cbf4fcb340c57a7c81b8438d5e5f93edba78f72fca72645f94ee114224d4e7d9981fdb6af15ee1435f6c1)))
(br 95
(br 129 (k 7 13 0x13626d4f3328614a4095a0db294728754c94a7a894f50e6629e7abb18b359772665a94ea524d7614f5756d4314ea196aa57593508754a6b254ccb56dc7c53a2e47d338c9333f84ccf5334d952266a2b1) (br 157 (k 7 16 0x21c94a2b574dcf721a9aaa66d9662dc86a427ca2a6326a9f12edb4fcb3498f723329232b0a4294cf4d22cd3f4350a24d1f21cf757ad45ad537c91f5ad4f4c67e9a8588a349c7c54bde1a991155b8db4d52e47d314f5ef33) (br 143 (k 7 13 0x16ee527cb33e55362c4fc9fa7ec658d0e0ec6327f176b0e53e6b65b1f27b1c24f9ee5454314a5ccd64a3dc7b8fc935a89799860a7d4ebb28614f875ad2550e6a2b459a64b59fbac64d454a531438ee2729ea26a9a1cad99ca9cdcb75a89cb85352a63dab7512de4a2733705339a2ab753e66db) (br 87 (k 6 13 0x949c7252d42a4b99296a9ea2a71b6c4362e4e5293e489384a35a95a5ca4c448e229cb5496325466aa18bb3dd52a5143385195aa4a464fa3ad1b53ac48686329c7b26df23dd5224d6699) (br 171 (k 7 17 0x14f2922e2b96e7093ef7136a58d6759b71505bc4d0d50d1961d6a59d3f266d627c875395b2c4bb4550d50e2e9311b1adee9e93d8a852ad44cdac7d21aa1c5d26310a1de587498bb455434362e22e93b5849bdd152c4faa78fc4c89353a2e4d132263292ee2e5b0531f4997b8b51f4992e5264a54e589769e9a42c4f74548da669e46d4b2c6ad96e8dd3d4e2dd3514b4beb7194362e77) (br 73 (k 8 19 0x136b6a6a5b95bb59328bcfc7096e9acdcc1913b594e8bd2d2f1774311944d432cd6a434ad2c64a5fd955a4e512c5f21d7726e2e1ed1b1229b21d4e434b30eea5ad3174cd94172b59b9779fa5ea594b4dd6d26d2f4d4fa56d3252cf7454bb8b92f5385f26e67c70e53e497dceb65cd7645c531f4b54cdb68dee444d25435c25b93f52ea2978bba18a52b4259ca51a7ab54cd251147ca1a51a644d90ea7b2eac4890a29d33609761f37f6556a45cb1244a72d5ca5188bc344cad71356c70a6a5bcdd2f50ee79d0ad2c4c14545292a6096e458b84b6553d226e528d6a52d6b56c9b4c87b26d4e1434b9ee5bad43dd6a7d1f286a645ba6aa1c5c43936a7b9e3c2d49945e7e2dd359b8bbdad17a5a8629c5292a3e52258c5d2527a519cab522e7ca66cb81) (k 5 9 0x7b91253aa4951c6b309b305ee449c70d14a5396e4a982e50b571a2adb)))))))
(br 96 (br 91 (k 7 13 0x3dd3d594753947babc3a9ca5ac7c8f8f747cb12ee9e4a51f5a953434bb7d87bcc4bb50cfb8bd5c21ce12e499a263e224b324e5253d132cdee5ddb422e934ed625d85aa7689a6c932cdee4f2865994f4ccb58fa7a45cb32e5f689c543a8b3102e54350a21475268d250cfb2cce5435263ac42ae5423863ea7) (k 8 15 0x47c4363ea74f52945c21ab13dc9fa7a66455335154f465434de2e2548ac5df640d0d12a50a7d4ebb1022c8d25c84da4d3211b5393e992c69e26af71378ca4f292c441c562e54c58c5d0d7dacc7096a56826c878b96626dca86a9ca3498b3234bb1325ca9d428f80b77325d324690e58b953f434a791a43acd5ee31468996638d3611f2c6ae3b92e93bec4ba4e58ad42c4ee93d3c94a2b17579170772cce3a796a8babd0e17658d3c49a2a58ad43f9362772947dc25cbec8f937334f93711f8c8d25ce54308e35789d9bd774d8af38d762c56626ca35ad3c4d91947d6b6b2768fccc599c68cc5deedb)) (k 7 16 0x7d15e43d948ba670316f3b11e7b92e4388f25cb750b1eb9a76abcdc4d66e5f276ab9aca8aaa56c8b14c438e27d10e5fa78a94d4ccd44ccade4a0329ac7e81926871fcb75a9372de671f1422dd163093f4dcfa2a29f464af13e57a1c970ca27942b79284aadc8724c975ac4c4792e1dd3721e3e0fa37acb4f4955ee310e7b8de093c189e3dd45354664a03f43926f72846f1fc975a9354662eb3))))))
(br 124
(br 101 (br 107 (k 6 13 0x4cc589ec599622c5c29314f9e97699c8c99a5231e2299d3f15552428a8bed3329d3f5d8a77295e4cc89dad7726516b708d2cc612dcb10c7cc9be664ccfa25299ab4af2dd164a457ac5f6db) (k 8 13 0x22d3313da3aaeb1116bb0fa2fa9c5d9c24f93d98cbc4f562708994cce12ee6323176588c62a454b847d2bc53cbd3e4a4b19d8b14bc7f27ca74988996297a42a922c5ae2697a429707e2b4a72c5c24cb3447cbb89abd6efb16a3ea66688773969e2a4b77da7a23e321673322c4bab4549354b8feb52fd26545354e4b728e5b9fc70d5c0fa895797e5a9d4938f87f47c3b96e8b1848f9f44dd5e5bbec4666e5bccc26d5e5bad562db2661524cd633b3d94b4cc5f8e2569633b13266d1d262649994e5aca756d4b4cd32cd252318934ca6c4c916ada36af5b83f92e5b9665195eb516a58a1a8f9f451893b5a9e8b0b14da32a8a6a5bccdb6f7)) (br 141 (k 6 13 0x4a42a6935b9769dccc9da2e5dafcd107d5f8af24d475d8bb344b7998b516abf334d11773194b6c24ca70a75b9623b95eb321a89aed3736d9a26a52ad6a7ced4721b172dd7ef70ab8d257aed9afb) (br 91 (k 7 16 0xd714e1944f1ed1f2866657aec5aa524ca661176b2c46f2eccc89f336bc4c99a26b30bb89a46d12fc5d96691b1c99849d5d76578bb8f857aca9aaec578a6d5ca12bd7653cf450a5f29143336b857a86bb4cc5dc7da247d6150d8efb024c9b5856a9c932cd126bf8991f284cd99bdc344b522d769985a9f757589ee614a92c44a5a2bb3dd5e428a7b855716aabca40fed124689d3eae334c77da1e3edb) (k 8 19 0x14e7bb1cd11668bafc66b4a34ecd17e689b6ca36cc7428db5a87d9766db346698e5f95424d9ad3994498fb5794281ad44cdb659a067d9ae5398e85a68499625c97e68b6ca6ced5f45d23bf828e7b6d96a8baecfb1f6aaac4a7132538bb2c5f62ed6a68a2f39ba9171776d645311ae6397e4c4fb5dd36d65544c942b518e53a1443a6e598d1ba8aa3452a5290a5a903c2ce6c23ed0335c5a9f6db17e6896a3470b39abab45d94e5885daeaad2ccb12d45d94ed11f69d8fb29d5ecd2fe72a317e63a6624ca128cc75d91731c8b91e58aecbf81851aecd131df743226344b11996bccdb62eca763863aecb129cbf81899972d719aaf2d5293446b95ea88e25293e68946bb7d8db2edef2f))))
(br 109
(br 101
(br 148 (k 8 19 0xa12ea2444c54999f6f71424797e56b8ce10c126c652fcd1334951464aad4a12b5120fa39d44ad5eccd26d197b8bf2b5c6811192b56a50850ded713d9d489906939662a4a1068aa6263a9c2af1a4bf26ccd1f512224851d49555cad8a8ad284bf71a7c2fcad4da321f6d726d522b4bf70a4c1c240aa4bf449852a4b37b9374c4fb55e2ab73320faa2994b55485aded2a3044aaa4a3c28a124b57b385aaa53924a9cadc2d64a60a7351466e2908ad55e2ab1) (br 112 (k 7 14 0x182a93349b2849ca326ba7ead2fc7d87da4516465392fcd72de6617f33b288b4ceb6b11825f854c950d58a73510b5c0c932629fc4d23458fa2c4ad2bcb77d8aaa6b6b998fb1f493ab8bf2b49313344ea28992c7c99933b4933496728cb8c3053f4bc8b5496315) (br 166 (k 6 16 0x30a396f6a94e42dd275452144a720fa93994b55493d8cac42dd12262929223eb12a8a04999ecb71ca98a4a3ea34b154a7252c8b53e32f7127545129c8b549632e3) (br 157 (k 6 16 0x8b3ed5109aae3614be32b48d29c963588ea44d5b5554f3ed13330a958af28ccf4204b724cb1548fb4f5129cbdca88bf9cc7c90826ed697a4c892c5522b72119d549a3711d6f22c4ad4ced315) (k 8 16 0x27adc93d494c19a93d224d1b68852d6a24551f63551c4aa42a50a92aa29e9374f6c22cde44d56db0d64a8a6b39162669a31927aad92253d6b52c9ba5efb7b9393329bc963e2fcaf719793ecd18a89f9eeb096251d3d2c64a8daa492a36c48fbb4ab22c5659ccd46b95eaca735118e5f9af19c19793454f3332546c92a72498a958a3783dc9153dce324b1f1c67b919589022a4894664a8de0f4e6306b925346e319318b28c14967b711264f6e3150c64658224a4ab154e5416d379c889bc889b48b72c939ac8c4a6c7f2345fadcd22bcb52345aa4495334d18c9392a2495333eed26248fa1ac2dd561ac892e96733516a5f9624f95b19c18bf2dc458de5aa9e68a4b19232a8a2b8927a92de72a75)))))
(br 141
(k 8 17 0x4cc7ba7a99cdc6b20c5b43957b8d13054a6b2545cb57ba664a5c658acc709de9e8ad1c277ca53d49892a1ae14d4a93bd622d4b11dead29e92abdc6bf17e7badc2cdee8997e2bcbf71ae44a4e32c494a2eaf77871a5299bbd89235461ee2d5c694abdc227657ac533316b98d641966f75bb3416b515884a4a95aa4ab19e8c1b8accac485998b324ab596a99b04cd7bb5c8b8a9334b9479825553516e48ad5170de51d29928b74d5291a4b95aa2f57252494b545eae9cd94ee2d4a54d42466655c58e0e4a5a8ec7196f170ef35c973d8e2609f41564ab2a6a2dc7b5a92aa9508874ec43a76bf17339a76ef4dca38e12a4ef9996b13498a897e548fa37d3cb8a1a2e5399a9470d2550f5bd54c9459c5d5ebb1de16e7716ea127a94aa2af5d93b999c6d1)
(br 146
(br 171 (k 8 16 0x152b73bcd1106bf26a7783f8fbb8d44479473549d0e1473549cefc1b2a1823fd44b73be5223cbf1296099a89185c215a47b0460adcd713ebf28ceb1f08735ca3609665a99a385355f89b2a457b84ef35c529debf94a4c22f395a45b95270ca5821de70ca59a5c8b52dcad5fac423d0e6ba2e30443a3447aa6a215351cb894a84972c4a92ea9fae4af17220c7d54b05c24c4b896270d459729e59e0d6551d3d9a9de15244972aab841baaaef5697320c43a9a94953131532345d6e4d48d2a4b71269bb84ef51aecb190691966569395a5296096a2cca348d6e2a224ca348dc2c15c8a32ccb5166b96b9352dc59d6c549ae59c8d76f7) (br 61 (k 8 19 0x21a54bdc60b8c28c9f3b8ae339534dd2e5368e8b8b10b41fca4a9a96e115a7551c3dd35a5a72a3c5eca18f535454726e3ae8e8bdcf7258cc718e9b2b6d73af5654d5152c3392e8bdcf3a2a5714f4ef17f73c797345d4b51f029312966929609515d48b3dcc10d7ab67576689720b3a8aea45982bb394b1b9a84898e6518592a52624cd73f891b04cd2e4bf5893954423d0e4b95a2a4eb5bdccb4ab691aa2a2ee459a47ab2a2ade7459a4689e057656d237babca994b545532a7b9439692e72a312bcd4539708c1d2ce344ca8d4ce53be52266546474f5aca2a67534dee24a58326771adc7c16ac723c9f718d72e5175895b48c63ccd2f45d7654c43d4452d0ea949e3f03) (br 50 (k 7 14 0xaf47d035daa4b3152bf344cd1375d9666b97eb12728c9895d97e5c95e0b25ca4cee1525cb84ef49e3e8189758ab42e7063a95356d45b88bb2e69a2ee52a31235d9623edee29487234a3123a5aa6a3e6494b2a70f163e3badc1c4815a9122fd522355a3846f1a4b72357285) (br 39 (k 8 19 0x4f9665bbdc4fa5ee328c31efe978bb31d4693266305bb22631a468badd764996251858adca3d594f5ccd1ce8b728f1e23c5d9ee58a2eb728f02a10a371a665dc0c2cefe5c5471f10328ea7aa71f2874e126b3126bfbf8e5304b935cd112681aed478325e518c1ca4f718251e7451e3c51d4594e05422ed338196954e3fc525ec085dcbd1e2ecc751851b8cbb81817663aa4bf334b92cd1e52d3340d5aa9e9d7f2e2caa52a38f96f99) (br 193 (k 8 19 0x2fc3ed0e2fcbb899d62d4b19d6c12feca146d758d133af565cc54a3ca3ce8a3c7a4c499ee2ca8f2b4a35d962c7a845f8e6718a3588999c76b22e5450e8f28d770316928d52589665a97249cef689ae3853549d7f1f15e34a0644cfb3bcbf2ec77a4e3f0d4578b634a068f9245f85c6b9765f94c549a25d1c68f9ee2e4834999c38d82669ae35c833bd7671b58e33dc6096a6b9275f9736b4282a53549ca157b04599ae9716249a06bfbf8338e66b8535cd765fa4c1a5735ad9d5d9a2609625ca849a9deb29d6688f74a4e33473aaf0bb2fd262b7873ad5e1d645a2ebb2c4c1509a3811ee70a6a77c7c21d768f9c68bc0d1e232939c2c11c28c9de93b3451d4281aec5db454623) (k 7 20 0x1825c95252a3d7f16a52cbc609525c94a3f16a5294c5d172671c4369022c952ad1de719f62e4ef2eee6a3175a3a9aa9ee4298ba0a6ad388cedd8a597afe51eac4797351e742e76b5fd2f609478f05d19ce51547d305522a451469665a8a92d5262a7714a5461855d5c2c12678735d5b1f29a2b5c6147514cd7623d955c63f03))))))
(br 151
(k 7 14 0xd70b789a06530b7899ae6138c5ca730d1295c5262fe771924e549027091923286e1c8ca6a3fdac8accd820ee9daec3b9315095e42b5c89a8e8a9773710abf5b886b5c499773738d46b510d4653360903479f4989316b927718a5d94af4ee3224ce32ee6f1726e44c8f2fd7644d3d26f3b8a9c6d10ad28d9a2c5333356e38c4991357ae6819ec28d131c77357a079928e9ed5d822b6af38da2fb)
(br 96
(br 171 (k 7 14 0x44d3715b98a6e6f11237c7d3d2772907dd4912b08c2b13dc89a3e8691f2c4f7a793d4547b8e10643949a2b292c72ab513147d46a5ae647cb181ac68999d4dc9cc4d314356b6b272ac9534ed454e5317ba8e4ee7a2a6af28d712ce3e4ee2afb04495a8712a44ca43f9d63e514469029516e9b9d448d538fa6e9ecd57627628aa498a6f290eab98ab444a4bb26ab340e622c61b17) (br 166 (k 7 13 0x3ecb50fb3310a5ab8494a6658c9c2ca9da056aa7c643e969564b91f666a92fe5196e28cb7a78e149ca32ddf68b93c719872e7333ec54c5d814989ba6291bdd3d4a4bb5794238cbb819ec2d4b8bed171ca5ad948be055e38cb12ee07991336555542885ba96a729776d) (br 181 (k 7 16 0x5958f24f031655aa6b3913758e664dd335d9ee4d5c61444a88a1496ae154486cd48fc9c5d9ee68a345aac45aa6a0d9ce0ca8ab212b6511268dd4449c6b54d6736d29e595739b93758e661353aaee629388ba4d352147ba6aaf2b698d9499ae286a6b1f26671963039c9ec4cee6c089acdd31566ca4dd594cd0b15) (br 186 (k 6 10 0x81a774f2b3173ec5cb44b7ab22150d255f660d6d1ed162ed0338e2e38cb15a88f9d4514f4e368ce515) (br 191 (k 6 11 0x1f68ba4c455a2a7abc9ea66a140c58cec9496222f85429855b53b4a9174ccd122e7b27f6db28f747e6a2773361d4f45d292d5133468b39) (br 196 (k 5 9 0x1374d523075509358195ee326a9da4c5a66aa2aec9ba4693a6b150d1b2a8a9a96b39) (k 8 17 0xfb5958140cb4adb3b1854292a4ed6547e6a4d68b394549a8b15a8ea24d3b40c8abed4f2d4d1b0a8cb291f70a528ba762ccbb2c6c28aadc2667da4d175ecb7b98d145f1e45d815093348d354c53d818b19d8d145c3dad49d9698fcd49dd1673bb14f81942579ee40d3b5951e46546166f72c56e15ea9124b98aec44edf699a2e284af21dc627a9bcd5452e2955d8c7c0c8cced623444cf0a85146214a13db32b6a5471962b52765094f4ce3f350e18f95e50a77459c82e5a2ac9f68babe2ba7146545454c5234d53b7b87b28c8f7190348d3b58945255763444370a8515468ada951a28ca3f3526a68d1458ad672214b98ae748c9c29a89ad9571cc93549d1915e81e66c2564ac96ab29a24aa6b39b68b4cc54b515274f5330e147e6668a9e7d9338bce4f65962b93)))))))
(br 91 (k 8 17 0x334b935c38ad44a515ceb44669aefb45c5656a7d9a28bab4224f75a9f68ba1452971385290c7b8a769497e898f8bca7eb522c94a76d14cd175d89bad5333ed172fc8b5891f2668ba329ab34bb7bce45193b45d766656d5e4fb8f9ee1a26bc546896a8baec4a5a2aca967dc7c91bdeaf892765155b5663e6bd992fd627b86563e8a9627b97eb53ec8aa3ed145eaf7f2f2a79a253ee29da2e1595c59afb2b2b8a76d12d517abdd454d135790a26f1328d338f8b19d82263e58a2a7b93b5dad444ca38fa2a5db44b89c2276d18a9627bbed17abdaca89ee2ecf745d5e428b19d868ae270a2f154f45aa2ebb1f68bbdeaf6115e3b90aab99a5f8aba7a5caa2a3abd3b22e99a84bf588a8a7eb522c2a516af45d764ec3ed5ecd2edef4d) (k 8 18 0x1336bae4b12ccb52665aaec14a9ea52af5a8b17da66cd16a5c9667197646b44638fb6697e688952a2acad48cd14c29a365163176afdd8cd50a074d3d881d3415e9a6f18e8b23277c5c66becd14788c8e3a6b1cb12ccb529e99b34bb3454610a52e1468d949fad457d142a5215a9134c6664c62e242cd31df74d4572622f852d2acc84a2b44d68815670acc9134c64254d3515c488b96a332ef385274669acd2ca579c681a768fa2ac72665aa2ebf346fe61458a7b21242cc92a308cd7da2e4856b3905156576d1ba85a94b9951442a8a334c749c8a2ce14564b1b28e12c5451890a950fbb9a7681a632111a71b44d68afcc85dca481c2931908bb2d48524cf754d3515b585aab270a55ad20785484d12422ec853dd534d456c23dd391762ee72b545c3dd1f66a2afb346aead)))))))
(br 112 (br 101 (k 8 15 0x4ca6ac71328cc35211765790d588cd2bd324d50d5095a9f13f5f18e909ec639351294e54f21a3a4c9fa6a90a7323089a9697cfd52b38991ec934ed3f6384994ea926454552b147d1986a42d714e2269f2dd2f48e4a232b138cbb246a72465bc961a23240a1a549176b153259a8bb4552990bac5895e5d99a2c4bb4cd1f5485d94e25562a916253a661a25f294ee42fb16271853a6ab5b8c89a8733978a1a9d333ec4e519c29323ec5da9dd63e8b154a7e8e47d4f4c64703) (br 99 (k 7 15 0x13b23e8a8c123f257b9234bdaf131de1eea91eea13356ebb14e4d9294e4691dd2f5a976518b528d820d6a5b73474bc9f1832357857b07021336528d815089c8b63da65432465a8f6c18fb8ca589f45cb5a972f7192f306668f97703) (br 95 (k 7 14 0x3d9473b24c873bc9089b2ecbaceddf130ef58976a3c6c495378da662dd6b51d5348626f71768a8a74550a2ee764547b4ed5e435434ee3eeb056c5d029fa1a2862e68b1ac976068f6b56d1b2869ca371749877a36934850d4bd5e2a686a7e3ee3) (k 8 17 0x50d4f472cea59631f4a451824d5750ca153a274726e54a4289ca51575849bdd2950ccd435217dadc8d8f6949134da66918495354c56ef74cc4c56f1f7d94611f5bbed4e818a74a5d6ef0ad53a3e254ef24d2327d5e0951dc8149c5d0d1263da2e5a5894e65f0321a29f474be06af25e24e06a360881b04af27c498f64fa8d6ae31031b5c6b914e3ed2392a869c9394a6362c471224815b877a8a6d2052140d5a518a929c9f45c5795750c4fabe2e8fbec7da6b03454539f68bbdc3da2e91b8d82bb14645d034855a10e40ab51b28d522668fc353511f91c0c4cc9321d767da071760856946bb5a8548ee931bc8715277a07234bd175c92344c448d252d215b552b4a722eaef4d50da8aeca71217d9258da272911349a5e5092f2c6773322715099aed0d89c7d6ed7)))) (k 7 13 0x4cc6b8d745686142d72973b99aec6097e5cd265da66f7049943336ba8e9da2a24d57285eeb331c4ed632cd3654d5e09ddcd26a99314d566f76695326373098d95814ee87156b9a22a659bdca1c558e15b4555eb6aaf53142630a155e2a9ca8f435dbec7d95b4d96655e5e26e779669355d9a2cc94a1c4a526398c159b354e3056254d732bdae2b7530cc432b66351c735da2aeb)))))
private theorem closedC4 : ClosedState 0 238 (0x408001004000000000000000000000000000, 0x131c4109482400000000000000000000000) :=
  (br 118 closedC4_1 closedC4_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,true),(107,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,true),(107,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,true),(103,false),(97,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,true),(103,false),(97,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2.result
