import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x410001005000040000000000000000000000, 0x1c4008000000000000000000000000000) :=
(br 119 (k 8 18 0x10b43d6eeb16e9b09b519662ea947d0fa47ac43e8da2dda93231b19d0a156a3106b723d19408a20d69b23c5193e8513e579f481389134bc9f28caf4c8a318465204991b562bd042d364f9c4af10e57a657a51d3b5cd1b20c9328d0b44d6e322bca64811f562bf0a98ce9da5f1b27697bac75c3d1f043962a751dd641a42ad8eb2bc6b559472315746d0246f3286a43135b8fa95b5c9d8ee41a4628e0628d76598891a55926b212c54a0d258c3458af46d3e4fa46c5cd3d53e3681a32a3106449470b43b3c5d85992e859563a94a8510e8f6795eb9) (br 117 (k 7 14 0x43cd74bd2342d27555251766b95a5f9da57c7c4f95e499e661cac4f94a558af6189ec3d134cd0b47f329592bb8855a04999aacc9796229c38cd63e2fd1f898564e2c8c7ca726c4dcbc2649b5f92e53c9e56bd13e4b94ea389f51c97978bd938b122c896bc0c27cbd24ec355c8da7f475f829c9f2f67e8dc9d6e57863154714652342cab224ed8f891a26b70a35ba3eab102b16b9270d) (br 121 (k 8 18 0x4bb0cb92f44dc8b4baec4bb2c8984953532b321caaf377c8389473720d7ab7097599760e256cdd6e9f1765596665972a72bd2b14e599969295e2be568cc9c17a66accad4f94e578f92f56e3e4b365c7c3346d958a72657146566818cd4f4992266a4653d14e4792e4ca7ab15e94f3232b225f224e9bcad3d90b3c8d93f44c99a6a8dc851622ca32bd1b49d664fd272bcb3485354f8a1a4e9acfc9fa428b46e06d7) (k 8 17 0x10e7718d7e8fc350f2cc5eace6591227ca5909f2464265673523ea1a6a8caf451a6a368a55ecac93975a8ad249d2b4dd43aa8bf334b99a8b1cfd43acc3414b3f52eaaa0a1e9ac8616cf27ebda3e51ac659c4cad13f6185c66a1f63292b0e1e236c343e4e5390b26a93a16a1a564d67a1268f8c8a76589932c1a23c9932d2718cfc658e2550cb43883b3a8e4b94e8b1465592649d3595a7a53c6d9f03186528ee91852b0ca733d6616ea1c846194a55a42b30c32c6a2224bf5bc36264f88b1438da8ca726c50d2767a649f91926d169f2942667e4d636b12b606d7))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10008001404000000000000000000000000000, 0x4129c4109400400000000000000000000000) :=
(br 143
(k 8 18 0xb338cbf1c224f455b535c4935d69454f7364d6a6db3dc5997e4793a6889f3e4796289da47353458231cb52fce13055b39146146af385f6499669daee0bf35c2fa98a9b5d465994589945ad89fdab6eaeb7123a28549535bd15b62a6db48cfb708db5ddae2ccdb35c6dafce1315d636d67384c589c94599b61b6d727a46c24b6a4aa5b859e2cd133ec8f38ceb6292b2a6db609133ada31b1133ac5093254abcf724db636d464b8af7194e3ad3b44d665152509d7595e4de278927e4a9536d8b54e642e1031a7dd6a2aa69d9c3351c29dc657e1b6e121d134ec57a2643966c15b875afd3d44d8a515192326d982eb055d6f4557537c4af71314a3e9d671c9da22fcb511a57adcc54d4468f73b0db5796e62c9d9ef3)
(br 157
(k 8 17 0x89a33535dc4f5b675b0c4f555226959735fd51aaafa544a18ae74e21aebb1b6bf344c331cf70d161bed5a36256ad33d674acaa2a2c550a2dc4adb6519d6bf1f695b3cc74ccbc61959544384c595a93550c55ee6e898ad95932a4d754597dac5b9d66193d4aca7a7a95b0db65551597b04ac986b5a426da5e33aa4a94b53146daaf552a646987359b86d9a2c12b5b1187c52a6bb9869393c9aa4e7b26ea7ab7574be7a08b61c8452a7aa2b4497b6e2636cd14f4c518662cd632f31d62b4c56b861afea55e4b53153d1ef55898aa98b3da78852d53d31438cd6331b2da4495a68a8a694c55f4a9cd69e4d4f95b6aa136b507cd448d3854a5a9a233b5d5c56d62a8c316da851d6c10e1aaa8a46ab65739)
(br 164
(br 121 (k 7 15 0x4942cd8a4f5825f9252dcc55b53d4d68a516b2af26e535352baa6aaa9acdc1dc852bca75495b255f9f62bc8b28c95629551b6fb60b8415efb1b73760843adce36893767c9c29e59c95372553d2d57e628b32eda252d2f14262cf582eb1f6479c65f8a16895e304d19a91629ec88a1a5ab2872fd662b459d3456cf54545642c3) (k 8 15 0x4f51906bb85591556a4ad195292baa93d4dc1d5424493a6455952a6aaa98afb4cd6f4d0895a8fb4e8554d4c5c08eb56762c68eb38cc315fa29815b66a62cf4a9a96959d6c7cdcf7ab955535151872b3eed6c115f6da96b38a5bed3f2a6e31b6a89ef23578c5294bf3ec3ed6e8ca6a2de8adb1463db3d86153578572947d2fd86db3de9e31c6095ae30c523dc661afc42895a147d548cf2dcbb5294256b6c6796e5f95a50bddc2234c30dba991a61a8c4e95a7b05693b235d98a5f986999f68f0c36da66b76b8a9a7cb718ac32468b9ae2a49f2ccc35bd2c30d664d94f5fa566bb6c3494754d6f5e77a428aaa2cf5d7251f6999ae35cc7345862d6beaf6b7c953d326314d1305c661dddd64cd5d2bb3d556b259cd73acc4a4a5498aafaa260bed33182cb98a5bea32b4f68a0c16745daaa9afb4f64f2f))
(br 171
(br 87
(k 7 17 0x1f36d57475ab6136bf27cc3315e659d83455554f121574f9a2d34689f2ceaab4b28ebdaa67ccbcae96d57d2711465a28ea3e58a13693b6cc52cc44c856a59cf9aa8993066b3d05dc4c936d85bb6dae5999e16edb618c32dd2f75861a5ec171cdc30cd18d96e7995b19152b3ae25f95359854569a9aa4a9b5a61dc5b636cbf8b8a8e548ca945bd15a26a4550f4caa766b25)
(br 66
(k 7 14 0x30459b44439264f9531edd6bf18a8badc6893e909f2c31255f9665196a2ccc35b8bf146b76897924f3d0d23ea9ea29d670c94a2ab3152d582db29a36d674868a978c59e8619836d3154d9b9158cbcc6092b5fbdc97a3649e7a4f5159ba4acf)
(br 59 (k 7 14 0x3ad1359b043ad1b48d6656b441354f94ec17594abb26e89adc43926a9a2e21cb775afc53d279b8eb9e8a2b44c189bcc4e95a2dcad5a925454aa88a92e6450cd571608a52b4bf2dda222a9aa5692b85452949a96eeb5db6c44d8244da25fbdc3ad1b5dabe26abb6d966176db5a93d53d194956e4ad8a4951391b5c2d4bf4c9375b9e6cf) (br 52 (k 6 15 0x5ba7292a749516ea91e65bb14a6a725bad49915244b52c10c5516daaab3a575695654d23c994bc8ab04aca5e60ea4aea6a7cd566e1a216ac39ab04aa98a7cd367a1d6c1266564f555384a55164aa1) (br 45 (k 6 10 0x24a9d2549ca4aa50953e4e227502ad2249915a6296ea92568b9b63cd529ab04798e12964a2b5c630c6db04c5898ad304c59586d565454267aa1) (br 38 (k 5 8 0x16adb2cc6098aa93e467868a8d86628c55492b4f56a34582a1) (br 31 (k 7 14 0x2648aab4ceb04c51d66bcf4569829ed547596e79cdc7094a30f0254d2f30e8b251af19256909f26d9831318a2dcc1a2a5e1c45d5348f264ad4bcc5212c19b85d1c4ad264c19586d95268d147d384a5929592d5450a95a92a62c267aa1) (br 24 (k 6 11 0xa6a8cf30a938adc5a9745196f2524a5b93b39264389325488244b04a69355554f4f6360cfa6cdd3d7994d1c56e344b3314b72964a4c8eb3cce33dd82a1) (br 17 (k 7 12 0x18a712245b95aa9304274e22e9195692b4de724d64a5e583b918675a12296b28c92f89a4b9d0ad9e8c1958a92b4a5928ad8ce042f91e3068a3e65e26b1b2b4719d6c19589aaaaf31754d4bc8f2b284b066e2a2afd147d0da9a952e12964a3054d4967aa1) (k 8 19 0x4e94a7118a8a92a5a97452a2aa2ab495a6f39152d6a6b252f2c12ee0a32b67297cadae619d61832b84935296b2566321326296e799833752e2692e746090935e7a294d730e4a24b451b73d8993d8ce04a6a2aaa8c1a295525545344f99785a932d29836d1d59d254c516a52d351511e4c9833525e7cd566e0b6b5ce19ac6c61ab4991eec1958b48d79ae0430ea2af98a2b5a3451b68ba6a54b84a59286d564b55142cca95aabaa292a62c267aa1089a128c9f29d1354653a95294c5389121aebb2d4cf12ac5548bf33d324d4a96088f5147ccbc388ba97a9a4795a4c983371358d932569832b28b3d1b69aa2e599a252c954215))))))))))
(br 87
(br 192 (k 6 14 0x13f49d4b2ba9fd351b4d422469284992a4c5a6a962a5828dc4c608ad8d9212a4ada6cf49fa2a2666a9ec64515694f6e229d52694609566b25) (br 206 (k 6 10 0x534b6ce4a6a37354fc9ca2a9ad3c569e697c64979d636cfb30d6e6358255673370d12fdd670995152a5386e7251595366ea8a9e59a96909a313) (br 213 (k 8 15 0x4d4565279e94d4f69e25f8954527898c34be4a9be0c92a7a4968a45cb328b354869a651f230d133ed6e4c946465e660ad6546361b6bdd3d2745d3f28b3d555379cdb493a5e5ed274d67a166fb46e9e18f4f5164a30cf33ae321ae49ac6db2ec632ce6e7b26a9f945465953864a4dd1397c543ed2f3cd1b9e8f33ed6daaa2a27b5348d4b51c7ccbc9ea971b8996d455358c89ab04aaa2a9ecbcb72a7399b85fbac9ab844547b548b22dda2b8d1468c4e4b8f) (br 220 (k 6 11 0x91a373d1c259e8b2524f1914d4968e4968a9ec4c59a273729e93a7e97ace46d4d4e67a3e57b5748dc84d18994d8c94d4e66e4f4a8a95a9385134546255f544b79fd164b73) (br 227 (k 8 13 0x55449cc597c4c56c649e8bf484c589bcc9ea271b24e5150949e7b391133d96e44d675de5e9ccdc5dcbf5c5d66a53db1935708db45cd159d71a2a272523233d194f5137993d4d5475b93d44d8214d7dd55191f313979355550953c75ada84cf5138d8aca4f556442ecf7a7db4b6aaaa2a4f5b34ada8d13068a84ab33d9c9150db3acf6c1adb4d2a6a598a71ce66e1a254a945a515a7aef952aa9ca6ae11b6b38dbb896768d1468c4e4b73) (k 8 19 0x4e4939279c9e6a6a6b551825d9c67d96e979e635e373d1e6609895368e5346dcf63624ebdb6cf997c4c33de635d6e56c64638bb2132f5695351d174d52f608a6c4d6e2ce73371b6304a5344c52fdd662d7d5e5554e535708db45d6716454aceaf9365bb4571a29673149eb4627250a2a4f5597a9a8daa224f55646729aa7eb68a760d1546ece49c57d27a2adaacce4b6a12acd34a2a132f1d684c6e7a4e43ad86b73045d986f346c3acbf5667236de65ee373da789ec6cad186f31af2f8c96d4f4a33cd1b1e660a7a6651597a36db16ea5a8e97a36f925ed18991527e31552ae9f29ad349e98b399b86898e0cac1e55b67bd3c68952a50c52153d4544e9572a3454aeb0a9a6afabcaaa9ca6ae10e1228b217f1529c7b5495f26cb768d145f96768c4e4b73))))))
(br 185
(br 66 (k 6 12 0x8494ab328cf736c759f67badc70a7a89a12bf212cf13e539669096e7cb0c70986c72a27da7e8da562427cb0cc13169a4bd2ba2a2a1f4a53864a425595167aa1) (br 59 (k 7 14 0x125137cf9234d8cfbb93743b84959c69bc243056e5d9b6eb17f1315a4bd6e13a4c96656cad3d9cb5c6899e3ed3d5b9323ecf73455a3dd823ad4f4f460c4e3605ba94954d53d6daecb3304c533de6137294eb6daecb31d67bb04c533e4aa1) (br 52 (k 6 12 0xc529ab7174991325bce52519f1b19ef305d448823888a9a87138552c106299f4d5b9325554d608acabaa6cdd5b44d5529b3d799554f5358d9555145b98a68c4ce12964aa1) (br 45 (k 7 12 0xfb2646197ead135a6b04b716e15ac8cad379cdac3dcdb605c2a28db75a27252f68c96f2f1d697a26f321289c6c44d3d7996e60868b0e4a8d8959787bc94719eec12269ebcd1b4bf3644d3d1c252c9460cbc849c252c6d1a1ef254f4f346e46a1) (br 38 (k 5 9 0x9918e5baa44cad4ad18689b042cd253cd9e494f34bd86688f32dd8a1f582a1) (br 31 (k 7 15 0x9d2646b9c65fab489a4ab71523ad1392b04274c1264ad959c65667a9ba4b39113af98a8ccbc5b99f1b1d697a26f31895347b1c4ad2665e608c14dd554f5135b92b555093ace353d134f6362daaea9a3db073759d5b4555544d3d7987d16ee12964aa1) (br 24 (k 6 13 0x2dc1132b62a7a4e96f394951b19ef3264549321f512c1067aecb3344c58d93756d5544d3d7992f46c2ce9afb5b87d2a25b98abcaaae116e62d14a59293230d091f582a1) (k 8 17 0x529831335ce12728d9e76d15260d1460a5e71a9a89a6f090719795a79a3644d8215a60cad6738d374f6725151392ee43ee725ba5e4ace34dd19708ad2dcc14bd86314c3305d6464a5556b25554d848f34be2692e7489a7e9a8c195a7a384eb44e4a36ccf8d9e78117668986628db30cd1569325342769a7bbed3d5b909535825b54f25eb6c4d554d484cf6360c33866b3756d5518aaaa2b130833d798315d74544c7d15a22d8662b84a592a842b4e22d512494ad54909608f34bd1b1748dab489b0495ace71a6e9ece489c97722dd2f25671a6e8cb846da96eb14a54983592aaa6c2479a5f134973a26ac12dc619d689c946d99f1b3cf023144dd5544e9a9eadc6196e68ab4a69eec106294a56b5e56aaa12719d6a7a269ec6c5355d9bab63151589aaa9ebcc898c5a28b7315c252c954223))))))))
(k 6 13 0x1769fd3ccf3151b305670c13169b1315d1c3358d932535832b29b3d059b0ceb9ea26f31ee9ea2a35ceb3dccf5c489d353d958ad2dcc116ec36da2e53c20b5c5d8db3df4aa6b866b25)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10008011004000000000000000000000000000, 0x4129c6509400400000000000000000000000) :=
(br 141
(br 154 (k 6 9 0xcf3bc9c9a3554ad4916b678a5af8d121ccd6da47310cb95a927da72c32664ad195269a294a10b34d38a72e10cf5f9968f9ee77a325b6933b) (k 8 16 0x6199666b6ccf3ec688b757d9a344544f7989fc89a9298adc65976a96d98a58d3b3328bcc461a77492ee9c8a8d2d338499b2b678c54c4cb33cc3525f629f394c4a7ccd494eddf5529e65acaad8ef9d99d4edc562662624ad3dccf3ee8e30d89a4db499a7e4be7690868986a523452b94c5186659d4689964698a414873a0b566b6c6dafcd1232c30e16db2cfb19a5f9a2ef5688fb6ccf3ecef5245aaca5298b19344aa9ca7b99e7da769fa5e8c9c7121196dafc528cad10cd6db2c9db0ccf0a9946bf2dcb3528ca68bbd3230ab2bdccf2caef1966798670a9efb9cd745b97628eb74bd962d4e517e65cc58559c98db5550a6c3d3d49186669c32b292b2b0b196d852d3651a5f5b29cbf17ecb19a70cac9898b19678a4adca4b0c5b926a394f61b2c58a42cf7d898aaacd2fc29d6e8bb15df4d))
(br 151
(k 8 17 0x4f5091f5ae24d535f8d7a49494ee3226498ad4d16153d5366edb0d11c3455353d6dcac0e1b9cc519a58d1426565753d1a29ed16764c5194f4544e13468a9ba7e9ea9b2b2568ca6f4b2baa2ceec64652b4ec9fc1b2d330935f98a5b9762dcd115a5a8b55b9a2af2ec579a25d96c5d93a692e6aba4c668d15a926851a2a128b3b6d9092653316a5692658b6d9619649976db2bd3b60d8f1303dadd5e5085dadcaf2158a689b615eb76791329b374c4899c29894f5526345113bdcf59628aaee248553527a48cb2d4db34465b3e76fb)
(br 156
(br 86 (k 6 14 0x19a708892845b93f0909338942e13344d2a822c24e142d54652123845533485aaa548f8b7344bf31cc31c2db3eeaa0712273a50d56daa52da19ab6c4d774eeaa44ccd4ece1ae96d9ed946d9c2b5) (br 101 (k 7 13 0x1915b4a5a7ea896b4ce9b2b1ee266cf1aedb3de575556c57db69d93e36cc589d3c0b79092ac52ecb1a78a3d16265ad5f2d74f4eeaafb18a33cb7aa8af4ecd73356d386ca53cd73866b1f0fb5b99e5b551385b6a3cdca59457d8db898db95a473d) (br 91 (k 7 16 0x47d3d4dd6b54c5a9a262976344c5c29265f8db638bf7b899425af132ca2bca16d9136bb0c4e8c68496633a7a8bab689893b1f855b49399e6745d5e2269eab6b6a2ea3dcd2652d45212a2cf55f56d6d45c5b6273749eca2970928e52c4d273863efb15d8f945ad8c33455d47e7b2313744d6f45d422ab134dd2733) (br 71 (k 5 11 0x26adb26cc331ca72ccb12fcb50fb498fb29d5e30cb1226e1508ef36cf748eae36e3e47e76a3) (br 66 (k 5 9 0x778cf36d6f51d5484a2693a3f8513baad94959ee89933450d22359a18b09335473d) (br 61 (k 6 9 0x31c58a74cd17e6698e67ad4939351d4b55786199ed73ed2616ac32cccf2ed421f72b1f7139d9094ed1349e3ea3) (k 8 21 0x650a74da6a8f8fe7791b7f16a5f8af2c4b530ca14ed1f958ca53dac6d9ee679269a966344c32cdde46d5c7b8aaa24aaea59118830ce12c58a9a8bf5292b3a8c47da9d5e0cda6cac27c4d3718aa2cf7721f6b69873ed5e84cad134df3a36c7d9b65fabcee14d95aba89a6e9e913aadcd4229cbf2269e9f693226a1b2819ec336d262d909508ef2b56d4b0a9a4dae7bc4c6b9b723ab90935d7744d278f91f1c24d97f5555ca28bfaacac18699b148d6b9f7139da8c27adb3eccf938db30cfb29cfe2bd363347515e95195de468508fb5792b52eae9db0cb30c529df6c709aa85572953b61b5c5a96647da26198edb3dcbf2569eb3d466714a26aa54e84f6387dcec3154a5f8fb1f212a28fb528c733d1a4a8c32fd3a4ca4c4e92a4c9a230cbf52abc84a8a30dc21d4953ea854671)))))))
(br 101 (br 171 (k 7 15 0x2dc28cbb91a4d3b14659b0c5747d549a2509325a97e2bcb52fcad17eb71c4e10fa5aaa512224ea2d5262bca32a4b558b6c8f89097e4c962c32d4d142656a38b14dd192133d4867616661abc549a257aca6296b091ae61b9696cf2e6a399e49a56b187123676166a2ad6a3ade26f7) (br 191 (k 8 19 0x3ed6d070963132bf4e3dd6e4fc89cccd1caf1e5b736db266a5a575f29699a562dd9b57db6c313da5a6e99a56cf33a33d9da6a6a226b7384a31d48d11f3ddb6b3a7e23226931b6468473b0b16dace9fb0f0633cf72767d8d7a7ab6a4a3e5366e7bb6c5b9ef7b26ea4a9eada767da3f3f227673294d5454553d3f13fc1a2690ceeda16eada9e8fb6c4c5b7b71332c51f24ccf6dcdcd73dc999078f0976d9ef7b1f6c73d94e36cf795a476b) (br 196 (k 7 14 0x664a723298949465313d8ca538f795d1495a7edba8ebb9ef6d0f79b99a68a8e1ef2b525313ee8abd8a3a8a716958fa88a4b5d45b189ba8e7b046a3e0e97552324dd493d919524ca315450b48db694f5d1199da8a98a460d47161899314b16b99b351477da7e56d739ba3259d552e6b2b03372cb19a586dcdd4559d6357caeaf27d9ef472bf4b8984fd3e574d) (br 201 (k 7 15 0x574d131ebca6e9092b29e32a56c50ca3eaa4d138e74498b530cb13d8e54d4ca53a5699053bed2b4c519a28c5256e157c99aaa143dca7728ea5ece157eaab6acaad0c77d9eea382d5f67badc9351c4254544926db33c721ef134f5093293356c7bb2f4b19f3751cf653913b693333e574d) (k 8 20 0x5955d3444aca7aaada2c6ba194a74ad3ba296d2aa98b02b6abaa2ad33514eb723e66a6319e29455ed352635dd8a6414ea4a6295a327bec48cf168a145b1a127bf16aa8513b1aead8e41caf6cbf14b4ebcb49f67b4aca7aaada5a47b8ca53b94750cb65242b5aeab4538af5b9263868e1a45a9627f5158625c5998699a26b727e61a4dae29e9f94f52666b74adee0bf98a329ed2c989865acac7bccd9e51c5bcccb690627a4c3296aa2a325b48313d262f15a6696a390895696a24d42431429e9345699a5a8935095c612b69fa666b2327516a509fc599365f95e194854c96acf26684bdca29429eac5b74d14e2a2bda673b524b4cdd21aaada2337921495a465b2ce8997e7b9c4aac868a395855554531521ae8a330c61ae72b4cd239a94f0db9ba8b1357d5b1ee67a92988db33df7334fc2c5b64cd9e35cdb61cae9b9d))))) (k 8 16 0x59ec493314bb2a4bf2d63d976d727a13539a8f4bb98ef35d464246f34566b193d526a65c55d1624e96a6899ca92fe26db17e10bb1284932fe26b18936bb0c8f9766885dd3d496b98628aa3b6e261cb1f44def232661ee9e93d51e26a5a669594c6698e5fd6c5b52b66a4e9ee1cb290b196d842a9355113669c2b6d95de19b651266505561b95ae05aa4ee65089ba7a98a4cdbb2b0cc77d87bb1cbf31484932d716a2d55ea484cb34cf42942db1266b885285b6c31176198e67898a8ac0d2d1728a67d1d5b4dd262d5454d4c518b655084dc46c2e0c30f066724d171866798e7b1268bdb55e26232adadb2dac6cf692fb29e56b0a1df7356d554dc6b99efb4986de0ccc8e47b29d42a4ccd6f4d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x90008001006000000000000000000000000000, 0x4129d6509400400000000000000000000000) :=
(br 138
(k 8 16 0x26c7d182e13ad2735c93a8aac88cb85133ad2756545b28c730cadce87d49cebc7a144dd1942dcc4d8fa57e8a6b919619d6930c72edc65f9ae9b98749d454de261c32528b134dc576f331ab8a323cc1214addc89314ca3262939c2e354c939272deaf1330f564c53f24345ce889a63372b34b4fd45b294535ca3a7f1922e61b855fb9abc8caa25b95128ce34d8b76187d4c5336b8c35552bac8645675766351555592325bd1d33898b135cb75468a2cebdc4d5b52d19938654cf28d5260c95c2cb0e15466e44eb6c8913aa951564af97da89c35d394b9cfe621a27116a68aa498ab35f3865631ab52e2c334632556673b)
(br 149 (k 8 22 0x1873ec5bd7dabb1e5ad5b5a677552775d49428aaf14363565311262c546d724a9ec24ebca98516b554942d2953d2e74d89875a275514b59eaaa8cc549292b4aa37d1825fb94b9aaea4c9433ce3a2f3ca2a634d4f4ba32aacb5d31424eb10aa5126298e65f976719744192f13d9851b5ceb1c649a64526aac2a8aaeafa6913251a974a1751332cb5344cfcbaa484a26758988c130e8a92a9b5715e61b2d490e698a12f7a89fc4c6aa84921a2ababea9a52b5e898c3adf6344c89c9452e14b1df4a4d7455caf4eec745102aed36a29b13baaa9ac2a4a162c2dbd5b24c49abc9f0cb49b1ccf4d8aca135761d6745cfe5554d4945dc4d535f2425ae9230d173eca4b04cbaa8b9abd45524cbc28714e461ab4cbae857aaea4ad4c33ee9a2bb732bb5732cae9d74992b8489a9a4c6ba49596a4a7719) (br 171 (k 8 20 0x38c2f2b56755da6a8e11b5e6ba8bd35474fe6272afa4c68b7362c322b2b6acea125cef313a6a7e2a3133868a28b13aed9c22eb2cc579a68bdcc4e3aed6cb5b0e68931ae951b8a2e90d54189d2abf73aa81ae4dad72b735ed7945cc3a6a8b492b6898549d65966259ec74d5c55d526f652571226a9ded5ba89135756558d6761ca4aaaaedcc449767bdedc238cd744ebf250a4e2551386aa5cd135eca915389386ba554b9986bccc559a69632f6b3cc64b37173aea7e0bf2ed6f13098ade269db2cbeabb5b19b3759ef6142bc8cbacace98ded520bb2a4b711ef6a9c4cd738ebe1975bcb189ab6b3ded3b5264f3d) (br 61 (br 164 (k 5 10 0x3ed3d2b6bda96a8a3671cc49ec9c9bbac989ae659c69e85b0bd797da4345) (br 101 (k 6 13 0x1591f545424511d451e26e1ae671947b1a96ad9133ed5b466675d2a252d3db1ab23ed3da2a13712c62d7372dd2789973a5a677b26f21) (k 8 16 0x9ba266b13da9a2eb8d5467bec4f53156d132277b4d8c733d5235d318c9554c6a226c98d4519226a9ce8899ae75c645daa484d471e9326292ab665d7b2ab5149ca90a8fb4953156ebe2dca93848bd7ee6614a6a66a8a8f255143debe93cf521dc8fb1d7374c7562f6b8c4ce33ec546b289cdcaeb5accaf731ce93738d1335c44d6e549c373c7a8458e267da623866e65cb1d6cb1a2737cc9134dcd74c4fb17b4655f9ea72a3e66e632eb5c4d3756c4e62670a62a2dcfaa2e6d729a49cfe5d926a3c4cb9befb6296b9a8f5d2be70a3293d4cb198717312afa33712e6ae9474e54bb89378bf6f8e495314e547262adb334d15fae939a9cf545dc96364c9bd4ca33ecc3d59255cc6324ca364cc3199a6aa29ca6f1326e7da27dbce8b9926d765c5f1dcbf4dc5b9ae93c4ca33ef1eaf))) (br 50 (k 8 16 0x13b32cb56254932aad4e4d2b3a65a9242d34c4a92a6b94536e67d95d9ba9385262848accdd67465494c6bb6524e59e2698d148c818a9475384609a55e5a54dd58a3ce94d4cc989c25bcfd4bb28a6c4c70d15962bf453ae93251826599e2c4ad2154561aba3ad495164a49e133d24e293192a52659cfb56d3752470a26a4c95962125fab2cb1863dd0213b25348ba4ca148ca4eca2b6b4cf46191332ef6c4d7677af2be8c94d5e5395657123293cf55d1c6619394f53f564d61a2fb4f8a934519c4d955e1f73d27a92b1257d1949d975627eaca9b65ce8a5aa7692e2accf48cabf5d296acabaafd96e62334d2335d1365496e8ca4f3d21270c9596564a6abb3149e9399) (br 39 (k 8 13 0x17b2275f545192e2aeaaa9294d44cfb29a93cf47099b25296caa109bded21a6aba5c521aa93746555b28ad0ea4cd7571485ca16f0930ccd384b9cc51392b2ca695d536627593d93d24549593aca926e7da14929326088f429a47da6e719deca2d4a52a55122671a6f194993144d3713144d6a72d74849c289c9498d5596267594c527a49312e6bca935d55493cf677af1528c9134dcafdcd42465552628cad49bb948c9c2bdc959652d7b46d3354d273ae9224aaaaba4de256327aa49f69bdec44d269b9ae65a929dc644fd55b2a76a4b849ec9f5fc5) (k 7 14 0xb2ded5f263192b35127a92959534a6c4cfb4f47099b25b2a844deaa554553973ac29553969a2d4e59e8396b3371cb1313654a4f3d466caaf13fa69ca534e16770a5654d232e5386ca26cc335ca9465513851329b31928495c2afa4e9ed9d71aaa42cb2a69993146d5a2e8384a9aeaa256cc64b49)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x10208001006000000000000000000000000000, 0x804129d6509400400000000000000000000000) :=
(br 97
(k 8 16 0xc11969db5ca49966070abe8d7b2abaa688f12ecb44d47af8eb42498a7313bd9fc98852d35494c6a36d4f42fd2b32d55596c66b9d69d92ba48388c66bd8e4a0e29728c65a74a1264a518cd798cd49d871d253ba390e5947197eb6d26cec38cb6bc642bd3b5a93129ea4a335db284b0d5531aea3928e34acbf9ab84d1a663fb1611f3d285194c5964cc8e41865c95315f9474cc7f5996f4cc7f225ae15f4e93256962cb30a852bca1898a14ecaf44d76b7)
(br 88
(k 8 16 0x4f5735ba32691964592316e95a7a77a32d734d3c2864a4a93d2a34f6be041526bc954d25555a79f42ddae2b57667a94959c6304999e8af32e322bccb5b852bbc95d7d19a7b341967359caf2ce50d8c56b5c779af8b9291758d8b9594d8ca3e2d56547c5351e3ea3e508b23695325a7b845568e51ccaaba565554d53d474ae722dcef4667b130993356e28eaf47c936097eeb23e8ca7a4f49e15b3d594ca4f6af3b)
(br 169 (k 8 16 0x226b728cb31c289afcd1166266d75b95e1465794a59bbcb73859a2267d16ed72bc4ca957e2fda29d1821a4993355e459de4b8a3abc976891f0de84932198d299b5c9aade75b34d15b88f8fa6baab1313bc1a3e734cd7e891634ece1608af2cce16694f2cd6ef71669a9c244cad4ac56acd825185a95a52b853b5fa4c5495e4994215e50b5d5729ef751cf613953dae7baaea39ece2464e12a493152a1568d7385094eca124d4615eef14257d3c12a6941886199471f152c2c4d6ebb16e276d78ca92aaa4a424e14ee3e58ce15f8b6b5ce142656cf) (br 178 (br 61 (k 6 13 0x11f44d635ac26aaacc5699e8759c335a8a462bb97a6d5c9ea634f19a70a134b1d69eada89ce4a7a2733) (br 43 (k 7 12 0x4fc9fced4b27e9da964669ea48e14d7b6652625293f2a33b2128bd2f063927647e7e4ee96a793c4f533848a34cd235ad17a79d64ce279914f466669da7e9a94f9edb4518af53dc62bb3d5456b53d3b89a4757) (br 25 (k 6 12 0x11714a690cf6ba2e33cf71ee7759c9fa9ed745cd26518f4edae4b96e8b93ca7a76989134669a5267a9adb44c6a2a7a260e26095b319ea962cd1358e76759a353d3d52e9a1c6b5a77b39fa4757) (br 16 (k 6 9 0x109334e12966926a70899334c1349944c4d2709352dd9a390bf2ec3dd6e5f97669c193c77a6a42552708e353d131de54cf4d3571528c8ba4c53d464d270a6b6d) (k 8 20 0x8718c6f3b9193bc868985b32f2ac08bad716d27662af0b54e91249bac1756d47d3d44d7b548bba89df091042d4cb98951849d445c9a9de54a3299214ad5f88cab576a50811d4af3049977b348b8bb438bb2bccb378c6494654d4ea2d4a315abb5299ee11425494a1c2ccd254b4e4a4d7535276a7a933d292a7a7aaeb2a89f6cca334a5152494755094b99278aaced674cd5f276afcfc9dac74bc195553d8548d3f4f6da0c198cf498a7ab699a70cd45ad3557662a7ced4b11249bacd9a9e71cfd23ab9a49a8d732ccf989895ed5f2af513be122084cbbd9a1264295abf22684aeccd528af2fccb33c6319aa51966f708508e489966a52644c94a4989d294c126485e2994aaa469fabe4669783131aab0a91a9e9fa7b6d12627b312ed4f898cf52dc675a7e91d5cd20f))))) (br 61 (k 8 18 0x19eb9a849aafaa6ada95a42a5a9ea3a7b570e1334d792b0a729639a935b6921aea7a75d245ab0ab690a9e8c1a435748d4b57d6351e6aaf272a38ef9eada5255f51e6b1f199485495ab0a4e531535472c6c0af658e9749929ca2a2a7a2ea5cc53951cb1d26aa29355616da23ec0aaf47243494e6ba19a75d5d6348c5ae634b51e6b891354f4afc091761cd751e9235ee651d3d5b5358f97151d5533ac8aab49292a3e14e511f6068e9ca935d2936d2934d296a3cd713d1262b18a119f1f929ca58d579e957526ba14baacc4ceb2aaad25472aab4df5854e4e52735d2626ba3e75cd713bf2ba55d794cd4757d7158e4a4a9313ad639a9ca0d73ae4aaad24929cb31247354e489d1f13ad) (k 7 12 0x167ccb5e95d253916760d5f9fa736914a729965256e4cd74616ba5a94972aaf7d14b44d475253b5491f44d6e4ed492773977d5451d39aab0b6d1498fa3229487988832cd6348dae465256689d4ad1f24dd735))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x10008001006000000000000000000000000000, 0x806129d6509400400000000000000000000000) :=
(br 146
(br 88
(br 137 (k 6 10 0x7dd1d2b59c5f8fa2b48f49d5c91a9f6517e2a539608abd1d39478312a56eaf246ab971a39652bc8fb39336bb2c2debaa885b9945b9ed57a28e19c9575ecb72a67b1f0ef3849b498faa1) (br 167 (k 7 18 0x2847747ccb16e23c7d164d7578af3b8d71f45756cbf658d7334e18f9942751e599ae2b68f26cbf6bc9f5545935d5e35f493b87748d694f59645c7d27d55508b38f9ec7185959c9f556e627d55b285babce130cad932d7659452b63b1f4aac5d4235ca5334e18fe0c64cb34dd69a59175ed65ad965186510dc9f91d5c5787ba8cada48a326542132d74dc7727cf72fd972b) (br 162 (k 7 11 0xa526cc32a25b9de709535711e569822949b334e13b8c122ab734d243e9512a5194c8d726d4655d631a5394796eaf18662555519324796ea12baa4952b8835b5f364fcf751d2bc48bf35cb761b2c668be16f53579536b86513c7b55cb3a5957546b71f) (k 8 17 0x25cbf19657942b712e45a6c65c64c10b8b0e55d494a57d2b4d55b4d8cb8c89199d175bb34ad8d213695c8cfb38c9328d5e1a5861965a99e66d6c659a452535aba4636b0519b184def444a92bc944678dca6a93892f2aa9f650d8f6616d37575655e451b4aaba4636d8f522bd1f22a95d6d9d196692929aacaa686d596c6c14673e5955129456ac65533454a6a6d4572a2babee3da54dd795942bccb60947ad9492bca133f0e8cd8f16e126aa68ad1deba2fd2b2b6924f4a5a7a19b3d48ecaaf63c9ea56a104648eb6c7b2c3ed5b3d9815ae568ad24a98a93865691d5ec6146479494fd3dc78cf529574dd3dadd8f16d7))))
(br 97
(br 101 (k 6 13 0x9b464b70a1c08c1286623e8a130612750b71e8ad5f8ae3923245136224d15ba325109753c631fcd74c66a4d840a744ea24cd344a15ba32691ae5ba6428ce356942e1) (br 80 (k 6 10 0x1850d25722ca51f435a8f1728eeb12b2b53d389c277936930757796e9a8d725745708631c4e10e2b73494abb059183311de95936694247d3a8459a48a35c971a5029d) (br 87 (k 7 17 0x3a8fa84a8a892cc4d4b734a744e946d133451ad4ad26a046922688a848ad2dc321e452214b7188bf2b482224bb248b7464a23495d11f35388e368a9445dde38a325b898cd47f57c8bbbcb7ab849bbd192747f18cf659d3731d172be77d5e562623d2fe2a990454d512514c15696ae1) (k 8 20 0x44adc5bafc2fd3a71accd113acd13a59ad44e9c65da94688ca3d93731d17718fe1fd5f3bcb7386ae2d4ad8a82ce1571344651ed1513951ee25455f25da272d5d3a2ae95b8cb1a7515a4a144c563a390e2966764c8f28d2bb392b63a6e58e2e1fc9b262a2bbcb1cd451b86ae6559f2af1335ce13ac52d1451cc7aa23270d8d9f654a6a8e99c4c7095a77cc78e182b32eca3224cd2d470ab4a5dc88f57cbf22695a1c9731d172a2af9de28dc29ad5f56274cd38489264a5ce8599c24c946c11f651ad44c9aead1f6a5c085299a70d8ceb267091f651cc513b28c13343aab49d2969293))))
(br 79
(br 82 (k 6 12 0x3eaec832ccaf34444b34c713a4489d5f9af3859e284af668448ea7b63a14689d65f98e5d942b718e4e97e669668f1a25f926ad) (br 112 (k 7 14 0x1d5351964994604a04449b45f95e85176498852dea60cac12ddf651d9e518652a91f24cda32c691fcbb3eaa444946cd081429823ecaf51ad4479765ba840afc1a9e8924d825a96e24ce3146896697ead) (br 58 (k 6 11 0x3ea62af1952a8d251e623ec4c2dd6928e622ae37b04b7264b52ff023ebac3f9852bc671cceb5b899b04bb7793709) (br 76 (k 6 9 0x2631353d451f4659430918e54898a6a8cb3cc73eabc2bc5b1a49ac7c85339191ecfacd086578d650a3e8a8feeb) (k 8 21 0x4253124c7d32c9b524eb0eb428b6a98cd3ad26508eba49974d09d2d6122d6622d59b6517e5984eb2d6e5d99e4489d212579d765609a233cb73056a668a9425633ad313375a2147d1150d552688db651de2deca9d3372a0d542182af3345bbae6a690fa4d9d6668c14c4cd466ca2ed652d4c11529d334a11d73534884508930ca368f25096a4e9a5822847d658cd2d546568b432c9d1f4a12b72a1a25ac245095b311de5696a5b936cdb2860cc465d1465c269a334b59a8e431ccb549a2989420d309608c12ccbf7589d2855e1debd926c14d5196695a4513a678fa669a22fcb74d5524496a1d68516c669d6931de21ceb5496f1f32d49409444247d17687549362a6621964996ea92ed5e758a93ac85224816899a4649b2dca35a95a5d)))))
(br 169
(br 91 (k 6 12 0x14f51515292c1a2a8509d33d666bd5c3b95aada9e9baaa4d89b6b9f6af212a294a1a55275a84548ae5f9cb1f) (k 8 18 0x15ecf334b32fc95a2ac71261c23f348de2849d3a835e92b2dfd1f408a10bb045157e204e11d493608575717e66945679156384da04e11d5825318e6899a524d12a54a509745f99e6393d1d4e1205827123e31c335090e75ec1a2b650cdb2e74a126f7347efe16a6090a8f9952b1d715b58c1294cf2c6cd2fc5c49ba8d16ae992e68f8af154a533495926e11f8cd384a3c4ca4a3f45d38e1108e1514ae3854f5951fc98e162c8f9aea3c4ca6384aeaf34528a57abab46b99e549662943ea657e11fa299aa7a158e5d877952af9555a5659a9a44e944812127515725d1354b858217ee1334a5569ec4299e639ae35d2631d5e8f870b0470b343b8b650926bb15270976cf31c8a35ccd53ceb1dea8aaf0919a5d98ea514a49b841e35d3751c3ad5e49a3f892caa4a3fbd23e5119e63a14f61c28cd14eb0c7a8c24aea3))
(br 178
(br 43 (k 7 13 0x1ccaba6c8714b3ece64c5174d90ee115b48e62af262cab344ce6291b5c9192398bac35e9666583b38ef4e56b4c53fab8e1ad931918ef67c77aa29b35e670926691a2e1d681654cd146a50ef91a66694e891e24e14669a4cce39b97345ca893677c8d6b43d3ca8a9a91aae9ea9f13) (br 61 (k 7 13 0x84d2cb5d449aa2f4f1d6a7d251523e33666a594bc59d6849355c69e89d543ad09a5a925aea22bf3da790944ceb53d5f29f17aa8dca7a96296a8d8c7b9c74f3ae6e4d49ad3e6253ccd384eb4c6929ce244d53d5453927a9cd6d579195b8f8eb9b8cd42513999ac849d689913334ebbd8eb53f0a4e53db88a79d7378ba9285) (br 25 (k 6 13 0x1a4992949894a669c215e8fadc711a299226cb304d242994c486e32ca4adca3cc90a4f0fe60ab656d4b2632344cd3570af98b02758b570a2715) (br 16 (k 6 11 0x99175530915b311decd3842dcc15a8ea2750a2a45bad44e9d46096a85278e14c4cd1c89d214cd34481264c1328714d4ef226a9386ae384a944e2a69) (br 7 (k 7 11 0x7595e3295a2b4bb312bebd9dea88bb09099778c69ab346898e668af31d46338e2568bf334cf31d0aa51426794ae112e408671c4534996b1df5713d154c8cf19eb32fd0a44d372c69196689e0489a5d194cd6e19a5095270adc275525fa645fa4cafa3270b3d9669) (k 8 17 0x33509166549825f976658af2ccd133471214c119aa332c461de8114aa9175354645f97665b841b8315a388c7429822147724cce48d83478e16594647d3344cc4aaaa332f324f17622e40aa4ad3bd7e67982659c266994af93fa8a6a778eb58d1370d5c3066270c542851f5b8ce38982334e1658b72849317e66a1489b2c608bf428a11dd1f5b90935ccd4d5193859623c18853045fa3c7590a3ba92b721298a6e70a264d89a9369d3dccf6bb2c478bf658a1295495bf1447a66899134cd495b9354649b3351338597992785babc5f99e68a64c115e771095ece144d521d97ecb11e65a4c669c2988a96099749296af889a7a9285328385c7632f670d6caed2c9ca632324698a9f13ab8aaaae99cc581384eb44e2a69))))))
(br 61 (br 214 (k 6 12 0x19ea155c75d251f32c549664c4cd568b3519445a8cd5997644cfb5687450899598e156976372c666a2675a14a4a3fbd1d68495b98a264ad3751d35b1a7389) (br 223 (k 7 12 0x1665fb2cb5a84b4c7c2b69233d422fccf31e3e659aca31964b97e5199e47d8e85136478cf4e946511234acad5d99e515314d54722691a8f8f6755e0d14493a5d99eafb989baa46ba26b71aeef385358f9314d547658a39c667d8d1529f5d29e8fd1495a46f71ee5ce2f4b6469389) (br 196 (k 8 18 0x26ceb44c44d2b2b576668b36785baeccd33ee6ce973c7a84c9a46898d1664aadc42fcd250aa4e52c735b99954d42126a451445d2e29ca6aae9a4e1ea93956c89d1d3753f8e114a926a72974511a4e1dc99348c3ed4659a4773d58516e689aa571574e54d73a51d370a55d98e7d99ea96657126275cd4e5c0abc9ca6289a469a8e3a78d7385319b889abccda3b2c899d6a595f3be72708a7d74afdc55ba28b5afabcad37b516629ba6b1f12bb1af6b98d745eb635ed65756338e9e56e3e2c6cd3ae8e51d4f4adee2a291a8f635ed1519748d4fb1aaaafd17222f2bda9ea8ab72328cadacc7ba3249ab7635ce9749) (k 7 11 0x15a5f9661bb2cb5af6bfafb492b71f0c749870b04ada48cf509133ae3e48d966b28c5c57b3be1214a9b464ef669335e5454e45f9834970a2675a144991610abf304c75493a334c75689b21c8f17489a656624d4651)))) (k 7 14 0x1ae49a0489344cd294a119e274e58fb0235ccda495e224a48ea9d13b1f3285cd5557732d7d249e8aadc509a22bca15ba72ae9c42fccf34493328d1286562bcb56062a992928f92b5f99e66a148c9c24dc89acd522a49d5f8991d55e2b67dd8c832c62dc8cb344d6ecb)))))))
(br 156
(br 154 (k 7 15 0x285574ec6586b9c2cb4ee9e53ecefb0576cb732fcb53454f27c32ac676718c733ccb385f6346471f13e58986344c72c4c32fc61a95320d24fa6426486c3388a79d6a299a991331f3d8cd5144c869619c36d6158228aaf334d73841d52e6bb0d972b) (br 162 (k 6 13 0x5954d1eea52b629451174998984854a2ee25658fa7ab72c448d472c67aad8af3accba795d485678fd7c344b161521899215967a4853b8fc9c55d2b58bbc7d9674863e284cb30656e1) (br 166 (k 6 11 0x752a270ad45ae956533ea78c3ac88519459142b570832d656228d4b850c433b73acada2d5c215351e27734ad4a556ae65c8452af244ecb5d) (br 158 (k 7 13 0x6895d34527b2d64778c11d64e5656385226a79d6564acd3ebe1a52193ad4c2aba2d493a8469304b1ac9541df59b2ef455565af8c29d57d29765174cc92aaea656e304997798559caad6e4f09058efcc354eaa22824e7511465cc8d2b88e4d4874b1b2b341825bad4d22d5861f668d6c849a35955ecb6d) (k 8 19 0x1a2b7264b52ba909374ba6644cfb4dd2b485960bc965c266ab2bee64a516abcc855d5896721293d7cafa575945c89a13831f695cef5a295ad2137d1142d59a849b452932d1c492b257132275724e9ba56afb2d3b6185ed27ac8767597eaf2265eeb2932573ba9d542dca3b985ba573a3bd5162493913b9a56afaa85b9debdaab735085b9df5d189aaa7caeac5ad66e3e21295061b8470e2551c197b49ed75565e141328fa95add28a54a8c1eb468a437d2ce68a425d2fae1294ae9a389326b4b0eaa23ea5c2db44cd3b55d678995157e3e2a31334a5cea268d666e38509bc9511d48499aac8ba589c247ce32fceb9917e311c656ae6450d28529470abea889bc4cfb1f75345cf656d9359d17b68e347cef12f0945eae95352ac962274b5708e12c4c19a52a52e143ae6e1d675425de9d93b8fb46ab65)))))
(br 166
(br 101
(br 88 (k 6 13 0xb77dd25796d53d335190a19599d9b8cd9ea333507d654c15ae1453d9a29f57284fa4f6b255dc355113669c3650f759ca195a3345) (br 97 (k 8 21 0x15a4e8d6d7305454641ec634e9fc4f942e30369309d27ca61c4a32b44da04796b84ad313ece29d18479334fe60a322b526304cd4247d449d4262aec24614e9126695a35d45508972bd82151363185335cc13aa32718843f87f1bdae5f87f1956e35cc10c14e96a7f464e3224ea2d0e3938609fcea8c9143a90a07f40a74897299a395820bf4091260a749b24d6a5126e4b89bcd481395679384ea275f09dae394d74fc9bd74652256e9909348d5a50844cd46559444902854253ae1) (k 8 19 0x3952b214908d67290a81132265793ec7284e245095a54a32575354c9144e91e549361524c4cd9aabab519555214e54c9445a9caa297424c9b3135f51d6a5697e0c63ba74f7579095b9d4a2aaa9ab84aa8a12bd472dcea57533d11f6aea66848cd1f5314253270eb44c5092bccdbd8cd2d6baa491315f54b5caf3344099e524f631c9d19228d744caf3344499ea4c9d191ecba165490af2264e8c914ea292a2aba7b70d9491a8e2d7364259b3a9094cf5a4d5c22bcb72fc4990944ce6258be22d3666a045250aa2b86ca570c1849424d8fa56457d15312bb0917c71b347d4c8b726c7d409090af7da1365109d6acb55263454d5c29f)))
(br 91 (k 8 15 0x33d570a51d53a679eca9aae571769f19a708ca45eaeb11caaea9e8b8a53853114b6da4d9423cad528ba28b5a2249d18e71304ea4c8759524e932d726c7b99efba989b4f8d71ae9b23cfb5888f11e90c4c51512fb176ad61abc5aa6a20c9f25d4a2de8ba951215a794243914a8ba24ea2ecfe594c1131424c13ab0ce14e99e44c998de8b8f6ab932d707a154a56bb0ccf51562a115b3050252932119a4952a514a5117499448c119a84a24ea3ed193f8fb31dee4f59e85) (br 81 (k 6 11 0x1333947095e498ea528e144962c331c7baec9a9ca4d4a93952623c2256a328ea729de92384b16143a9c3493955e615492a542c1) (br 76 (k 5 8 0x2144988957a3250cd4a905d66ab242b9426d9a5744db94a957859394a949942ad) (br 71 (k 6 9 0xc32bcc7131515867db845158659976ef2a4a4c6442acaa28a11466a549ca24d4913e85408c39d6af28a72a4d62c1) (br 66 (k 6 16 0x45c3853a728a524c9d2327557b0c40986b30a29268cb84cd4f8ee4392e7b9123aad424dc2528ea4493abf14a448eac707d548a9a48ad3ec79524a28a4714650272909233490c481394eac1) (br 61 (k 6 13 0x225c238881526324d9529314a4e9363c9c254abc07977a94e12a5764e8ea5a8792759aa126a72881394a94d475385260ca81394a9b289d1d48915293a48a90fa54ac55e50b04cf) (k 8 19 0x6196a8bab40d0d44d5424e93e0fa935889d288af7089b24c9f40965384a52c4c31766396261982a12bc5aa2e26d8757568b1142c115ea4b0c58aa62958757dd8c130cb68cb6523260d248b88ba4d835707538582afd38b6d94b130c27d826b9766199f57c98fc2b6ae25c9f2a4ad578b130542492922b4ee50949b2828582b51f458c5d09ab974589864f942709021d470a94528e1618c14fa844fac55a1623a93e50b04ba1d4e12c5570ae4f8656196245eaead03f1bc9f11457594b160975276b0a918e5aa248a1d417e43d4d2681608bb26cc72fcc12b850b053e2fc70a84a514252abd86530c32d4a9498892c4395024e8f23aa4d82268ad1f460a4cb60b36097e5799eb10fb425825f99e9f3b99ca98a5618a5b2875204a5ab85295c2135760a7cee30cc73054271))))))))
(br 96
(br 171 (br 158 (k 7 15 0x2aa9aa8ad11d649ad459eaa5aa8b09135c1d3c68932a7a139b27e35d9b4dd2753eb67585adece559cad4d6964d6776516a52493348934ca13530b52b555396fa10a81664d1396ca274a19a935108e5168810b4e5345351c9453942d28869142e32ec931de89424ea1fc934cb0c1a99ba8a2da2586254a94d53212781554449a5595156ab1) (br 154 (k 7 15 0x131142334ead111f5556b870933493eb2aa76b0d161cd2b59263459da99f438d231bc9da46871d4d25b8519d4532d53e1c6b1cc491c7cefb2d3c1c76348f121d789959deb2c5c3a912226aa2269e71931a48a4a25de07a564e26995b0cb2895a2586333315aa2ee10893466e95a3eaa89b2a66214b3bdc64ecc51f938e32256527d535fa642d495b0d17a49ad5f4a2e7512da83366e8fa2595526aab1) (k 8 23 0x13147c20850926692e84a709321a96a1a517265ca34549204ea24e779a477ea4a3a77093848a3ad2753d3b44cae2d42eb2b09264e1146499d53e227474ad512c698d24b8a573bd68cd0d23a8fa70ad54f45d62524e54c4779c2452f68bae2a4843959d58629f4b2e33bb2d544ae76a3a92b2df459d7dc49794275a5f56761acb6d29277a6244d5f6547196244c9c4f98658bbc5893ea9986e122870db55924ea8a9277a63951692b4fd71297491329f0de4c96a8bac44f96249e3f9b16a4ae13532e86195270cac89986efbe8adc7c9faceb5cc6cb452f298895a55ad5249bdc56a24c692145bb9495dc4ca88a3ad25864c49ba5689a62692629da265d186812267568861cc4a5cae2f15))) (k 7 18 0xbdacea4a565248b55654656ab8512baadf56d0d2beb2b451c651926a3cd44095c4d56d448cd4e926728af3862aa2a7c9589f3862a516da9ae6c204752647b6ba4e5799a3ed3370a13650ea1d5461263fd645120499132255a8e15683ea247f12ee357b0c8f979526aa1f6acd25131c3198a919a295551656b1))
(br 101
(br 191
(br 171 (k 7 16 0x29f2b1274b48cb8acea484c974e1a2ada1a4e18aaba44efa574e5204ea9a857612579aea949d353848a1d4e11264e9a4af8928aa8927afa9e5ed714fe767193b44ec63851fad91f4fe47650935a99a688af246b709cc4a9295d7d3a2dcaf2fd5a2dc274cb0c2f26b5cc89d754f30d32312b56754f2e89d28d5ab1) (k 8 17 0x4acfb44d4b0b52b4a1459a231ac2adaa2aba694d434df4176fae1548c1a57456156d5f55d1d50238d1319a5093a5cd8338d135797e69228e31c689942751264499a5093a692be246ba6a93a120fe93a646f5799a709192a4e324cbf194395b45b91326d595bd3249c54d22fcb726b6d4546631242adc932ba66945b68ca811d4ae3dca4ab2aecdd1f49d5b53cf765038964e11145b946814e9126899a2486c53a719c4855a89749cd757c3fa2ab74c851b5cbf22ab756b0c999f61ed99195154af1235ca2995154ad3222ca32fd5ab1))
(br 196 (k 8 22 0x7b664b8a92b3d55855f4cc83fded71526aac28e4a4a6eb1cac655b4226a9226d1224d2618694c53a5696d15222987314c84c9a47d6056270c54556c64ad839da2652e12b6d744c971525212e8c2a434735cc73dc8a1ed154aefa44eca93d1450912669521f4af35c5518639926694e8a92886a2e8c335d6349dbd6056d22a4da566bcc4d2d14cd4c8d730cb1b7ac0a6527514cd58cd4384cf2bcf7aaa962a4e1a293b514d730e6a13bbd8b554b1e53cb53349d2b5cb5559d3f605515e49facf6522ab2acf6d0e195d145a8cd4c8ea2d4d14ecd66235cc33845a9524e91556cc69208ac32769899ad153c116aab50e18adb4b8a7f652e6b19c695cd471d766e29f555b468a134516e54d7491cd63e5455d4ed3151c2a4e5b8a42aed162757) (br 201 (k 8 17 0x15e678cfaba6466a1475232ad3845684dad4af2b4b34c88f2cca22e8b716e63ab5021c4ad709ec55d6e10b652b5027095c13699174855a9664c468d5c5796aaba1438d135796e25d1f1a331576ae9915e2a4a13893a59e76ca69089a649fa16ca56eb44d84e9c48538499578a126566568a39c651abc70936ad2ded69f13d27a854e93d4649e96a3aa1512249a2275196694227e89a9298a773a2deaca2ab735cb3c9d32136b727caf56b0c2758f56d274c89d27cf728d5ab1) (br 206 (k 8 16 0xe133c9310a514bdae3654d532288ba2bcc72dcbf3ab5a7b1665f8a7c4d37b2844d6f652fc89b0671abed6d69a45099a4e89baa2af424693349b4c87d3a9c25f5276156d575350a3578be4d99a215c36509b62dc6b992689e6ed69f13559585344e55749a8ca72a2a9916e318fe4ad7d24cfb389a4e10d2b28ea70a153a24e996687515545215421ae8aaba68a327556b0c459f6ab9651af35455453353222ca34655ab1) (br 86 (k 6 13 0x127464e11ae2f99a4d96555cea26ccd4ad3259557709ec336caab85f26ccd55d027095c68eb4335193a8cd208aa2f90251557709369f306b79c65f92626ca355d1524daea28938cb0c45946b1) (br 66 (k 6 11 0x14f4241d6aa526fac2dace2db4aa9cb3d22aab8b5d16da9ee6c345094feb4408578f7555b53d4e9422dd32c32da728e18aa8a59d454fd324dd1f4f49da269b9ac9eb0eaf65) (br 76 (k 8 14 0x1361fc655483fabd094e99a50a7c2ccbf2853fad26a454eabea760e35f2bf2726cb7abb0c2ae699aa2a454fa4f55d66ac45155d32a2a1c84dad4af2fcf6146af2fcb74f84dcdd2735cb76195d5552b4556215d349233dd94579465497e59a7c3897e939365bb0c54ac6afc50af2fcb70fa4d99b574f89f56f5a555154ac35a8ecdd5d6209b9dae6abcdc57c9cd717eb761eecb9851abcb72fd3e575554ad15589551956d45493d15862e698cd5675757b44eca26c7f2dc44eca4f8b7619c46193657afcb2e3c9da26c7a4727abe9ca59a749d5f2dd8630d3e5152b455624546526aa28e5a5426ca26cc313e5cd453356244d3161adcb2a8aaad7c5949f30ce25fcd4aab4a2bd6a72a2aa29239ac9eafb1) (k 6 12 0x1d6ca28d02b50abadd3557eca289022af6528dc29d0811ec651145d695090958496a68d5ecaa91353853a21269595529f09eadcb2d7cabcd4e14e9a2c3))))))))
(k 8 16 0x11328c89c8c4ed664dec65ed5d5c6262f7315b646204973bd0a47d3748ca2c4f3a19e8a8b529576492ba8ae04b1a6e8996697397122bc566471f23f494dca3c4c8990b3ddf98916689a648a9ca8ba175a690e248ede2d54f45d5a4f54f395455c517428b314fada467b8b5426973147d3729e84c4f12424c4c5f5a7b1214493a7b9553953d8496a2751f2257e2264b9fcf7689769f2da9d945595355b63e454b53466e6c49913268ab67a4569353113c495a565815149aa8a72b348fb3cbf4c9550d5132264ea3e9ba656a8bac4449763895a2b589264eb45d42a48478cf1311f373bd5e13b3d1fd454550ac3))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_4 : ClosedState 0 238 (0x10008001004000000000000000000000000000, 0x4129d650b400400000000000000000000000) :=
(br 112
(br 141
(k 8 15 0x13bceb14a133aa52d4909de8b8e23bf2a54b0a1c53b5ae2466996c298630ce33ed6aad11353ee665a77392a2b69534ccb529298aef1730d824ad1f232b6aa79d304e29ccd42929dab4c577a2e17e62bbce29c899a2e61b05399ad946194f0a57dd251390aca4d44cd9e97cad13548428aa52a6a54d8ab715f2377d34bb962beaca35cf71af4b19ea3afe92bdaba48cbfb3875d26a616f4b2fd679f8bb9aeab996cf30e564fd471ae7d9c638cbf7b8d738e9e75d2430e929fcc4a3871ac4c3616933527ea48e3a7aa76529f398b8bb2fc9ca92a7a7e998c5afaa6b7296a9c5c6bc8ddf25)
(br 146
(br 99 (k 6 15 0x4547b2a6304a31ed263b87b12f53a169229d5e1ee3ee30ef525c7330f618262d25c72b0a15196ebb097cad373bcd75096a60b0c3bce3b98b71dc85456ca8fc4c1be5e498cd3168e9187b6b96ecb) (br 119 (k 7 11 0x2dcfb051add8a54bac57858a8c8562952e308f28d9abb15747d6e45d1f5d8eb3ece357b044cd135ba2e28e46d71654f9262154924d335b92b52c9b8bafc4d845a34ad1169f99ab1498a31c465334c10e2459828d1466697ead5788118a56983496150a21459f0aaeaaea4d1469109518e63ca7e45b5d42c3) (br 139 (k 6 9 0x6b98a54d762dd2f2c59efb0794bcb17db0c2edae7bc8c3b94960854b05265692b56c40b352f3dd0ae325e579166292f608b729d9aeb) (k 8 18 0x65976cf1aec30e3658ee999ee678979ac7921cb13ddf62b4abb02beaa2a2a0465e146d95865b3cf7b3866b2c712b45194233ceb65cacb7ae8ad304b72af2ba9877235333dc439eefb33c3ef1e3eed652efa7bcae929f0af6197e609960b1498b657a8c8f1626690250b2c2d51f75b053f3516b6155b57ea298afa56ef22bf79284d7a692f21c9333cb76beca3ecd70cf48f2a35d572ed2c658a3679ae75cbc5b99ef712f33dc66b9474bd4b2dd964bdd6bfa48eb44ce325e89b2c71afef633cf7173a4bec5d99667c8d13b38cb33cbf1496599f475ed13ae856aecb74cd2344cfb35c5b946cfa98fb23d233ace32fc35cda303233eb04555651577ad2abacb9a891a5ecb2d4246b1658b151b3c2bccb978cb67ace6bafc97b0656a9))))
(br 151 (k 8 20 0x14918a529c5b54e4ad3326095a38ceb5acfb30c65d7452aa65632cc4b3260d258e296aea674955e2e32d7355d4990d5445cc7484a912a42eb45daa989071b596e23d4b5d62e74ce949c48a556871a2e759f699d25530cb71a66c744cb9a9230d972b1f6a4c86ab9515a9c867949719d6658c761cac676929d996fb44eab8d0afaa8c19592b424c34fcfb6596f49d51576928ca278535e99aba44d19638fb30ca4b8d338b9499fd9428ca9304cb959315252b4cd13266cb638c332c65bee434d2428b95d3ad17989592a2c19592b4fe3289c548b852e259d3069230c849d67d986a30bfb5a1261b2ca4b06561872b3ac95bec95d2e6345) (br 156 (br 154 (k 5 11 0xc59da9e1874f65acefb0c32c4771f6a1b98ef30eae27cc79d89f30cc76585a9c5832b1831f) (br 166 (k 5 10 0x8530456964cbc2cacc2bbc65a56c71de55ccb95d741472bb994555513658a2bbeaf21) (k 8 19 0x2764799646b14a998608aef19e61aa72126f17bc9735ac54e278f4ec45296ba1a4a10a5388d2589176d4ef50d7450eb430873790c332ce2da85dbcb5a3496321b493b32c52d5f13552465b850a54594842852a574b2909d40aa42a56d2c4976aa15a5ba2e9552e7415a9509f2c5532dd174a8bf4ad1731eba909d4284b14aa425d2565ba2e90a96aa5556b8d075296e60ef499866796f486463b8c3568935bdceba2dcad5092131c63d55968fe142eeb3a5421cad95d74c745c32e5721aadf4296424ad67485174a8952d45aeb44dd4f44c8f6295a8d18e9096e4794256a96bb6d09994e7d9c695114bbe15de24efb8b8bbcdc4eddf13aed942772145df624271704a1169626da14aa3ced743897d2cb1e235438532cc19592b4863f45))) (br 166 (k 8 17 0xaf61a46ef0c3a48eb3de6a9f2468993ec71264fa4689aa42a5217589997ea9a96ef484c735d864c55b91850bbd2154e2610a6095eef524a4a8b217dadc7da269189ba42eb31cd73dd131de90bed6e8f15e498af5a95218a5290aef2a42934f52df689c84c75ba8c3bccd71a265d96e5f8aaaca32a8aef28a5aa272161889a8ebf2dccd7b92b28d2330dae2dcb524257acac3305f6ad058942fb4ce6a4d69289875a7c5395e5d98a5897ecf48e564dd4f48d3326e91d253f19e91cad13548d755413ec3a7a969fbed1390851d3ee31ed232dd8ecb) (k 8 16 0xc490a3897eeb0b1779aec348c77c4c26b77234b1b5895a7ca931ca2a2b2122a5dc494f424c328a90a7e4de5663dac55d674868b6d18f652569098f15429211dc4853a9f8675195189e35a429d9aa7cc704eaaf3531d215b9465fa5427cc7ceb12a138b2c91871aa52b484fb65ab43ee7631e8e91986296acacf4922e4aacfc1212a90c377ace30e5638cc38bd541875595a3289df4a4acea2db4e0952aad9454dd69d9ee6b8f745e462d54f45dc6658af32c77ace9f61cd477a2e3be6a246a71bd1754c56aec1))))))
(br 103
(br 101 (br 132 (k 8 23 0x17e6992a5ebdaa44f53747d9d263894953a2a8fa15e6942912e524a6193e72acc2a525be85b2b10a3e8851552540b4417f675653d4bd7b28dcab892f30e7e2a656b509f9faba95a844f9661ca854e4f295a5ec509ea4b7d0b5ca4953e1a5a262872a4b7d102356242d5482fc551950244b9459ad69a39048f2b8957c2bded52628e548e4e450b77296626e5668955574d8a5f3d495521e58a5109e9a49f4bd5225c8324c8526c9f28cb72bdca44897a7a92aa489958a9204896885493657cad424bc5095e4f96f3d629744f5454bc9ea4a97cad5d548af30d3e256a92dd27598978b79e9c4591464da25ca99) (br 107 (k 8 17 0x28d33146c324649a66265399a9394be7ea4a5449a66918a324d23247254ce5648c24e4b2bc794d0aa348faa2c9471c28a2c96e248c92a672bb3895a647153498c95af316ba0bb892c6a2a632512f224b15a98b4da489995c5195e5ba34a693292ac66aa9246ada762d4c395a662474b1333d266f78d86514c518d2a2cad3d28b19929259cacc2547bb126938b3a0d32b525374f69a2764a2ca97aa4951464aad4ba2dc5996ea92547bab292a751a5145112fa2aa44f4d38127b590d29d1f532e50fba68fb47ce22ea7321) (k 8 18 0xa131451927374f5194cc4d6e69fb264194655d3959a4651cb748c4e52a54a344696a451f69296a5d0a94ae4ab116647cfb48ca6acd52494fb3ea668a13bb5a64bb93e469c4854bca2ce54dacabc24d3a5d96e5098a16e62952854a8c5288a92eca32dca1314ba469321a27320c92acc92a8ca396f231426896ae31526893b5992b51868dac3366dc616f3514f2b91a655f311ca909a22d4994bd392628cdac4c96e97a72d1579352cce55251f3ec9c29c8b14e3e88a42a4aa32cd02449a225c8b1acaf28d4210321102458d657946498fa4489292b94b35a80aa854953a81224d116649ad4a20e23fa744fa56a30d69fa563cabc8b394a11cab524eb34c93d13250895a7a2ca6e7118ca1628674dc9945a8c4f56645932791ad1a48493acd62c3))) (br 91 (k 7 13 0x139376a5a6e5d93735d5b2ee4ab5a7297ccc4c536a4a4a4c4cd2941fe7b09598a49429dacc8b15ea36b859946cd294af14257946d7ad95329cbf17e519ae5299ab31465295e8b24e3e146d714649c7d771b0a99cb4dadafe9c85994ecd2bc66a7ad74264a29a92b12b327ad79885dc956b55e3f230aca5f31529395cd2f4c49357858a5f1725ea92369cc85ae47d2f5ae7631d2f34612fb) (br 141 (br 66 (k 7 18 0x5491b09284a30c51373d126539364693250a1c9e9366893a4ce44a384acc28d5262851a576b4bd5324d36bf13d174bf4bca354aa262ad4519ee9097e59a942a67a95ae268a2e51a5e34497cfd1748e62b1abc2cd4b98a7a13dbd9125ad5caf26349959f6c30255664d94281628b3484e546b349ea3f3b) (k 8 20 0x9096335594e51765a95e449422bd52468d758d349aaa28c9524f4f74689aa32d758c949dce45795b295665f9360b13b95ea911c7b95e8d2849b22cfb6b9172ccb54bcbf8489b618e56686bcf5551af3147e769909b2bd5268912669424a8a125ca92bd1a35d3b5898d2ccb515e46936459f6d71673b424cd4c9743f8d22bd52469620691ecbf3dcb1599c6a91fc8d4c99c5f936578af26e760d2b52bca16b986176a12bd1a26c3dd174bc9d98abca52d4bf0a147d665fa5e7db5c4f5673b2765fb0d327127a6693692a126192b3166235d6d2949ec25318f8b5314cd5b51f14297cc4c3a485299ab348498a54d15790930d264c55523f494653d55e76a3)) (br 146 (k 8 19 0x3ec8d19a9b10971a66959794c5f6a919a98cd42cdc7191325497648c95acc68b0cb150884a8a989af2316a52a6268962e330d5e2a4c54d4b32ee3ea30c31a2a55790230d428f909212a2a63234cc9897e97b8c7ba5efb15e4ac9b50b0d3d4c9c4334af24e56718284692bd872b162fb126e347d327b08d71a462a5857d9451f4a296a689a49961838d448d17e53a6c95aaeafaa54a0a338da2b8902a5174990f74f5665faa4599868d2ae539865fa6c8fe947de5c61d7c55ca734b161227e5fa2ee3296519ee8bc8ca49ee97a2efb9883da575f247976259a85) (k 7 15 0x3f936629872b246a58669af3553545166c5616568d25671cdc95cf4295664fac4256566894da8a8a255452567da95361a3452551a9382bd86668b6abcf7a29592fccd3de772b1ae66a4f1f9aa644c90a3494257a9210a50a94cd30d272d6ad9365153130e564ad0aaf2d6ada9765525c618f2b1364ccdcd79da665455f464934cd762bcb52c5f72f)))))
(br 97 (br 145 (k 8 18 0x52caf7294560cc54f29b49242a5cf4a49832b25689dfc26d513069b6b296cfb2258a7a898e22269ea145b2f6934d847c4cb1a8a6a51d1762c9495a7b3908b5786751d3e2054ecb27a3354b4f66284c6c6067a95a36256cb4cc5b94a24b2b54d46934edca296b3c952b3962e296b390f254c4939cb3d0ff132d566176a124c92ce53b63b5c5189f3467a988a322c4fcf44f53f31658a16bd8b4c4c595bac26e925791689a7a56513bda96958b8a624fe8a6ba8469214a3947bb98e8bb8e4f77251c6731d17d594b44f3ab3abc2ce9e6ba2698d946694ab3a7a588d756947499291327aeb52c22f492be96bd9d72529e1d657d2ccd92a6289dad6e0a5acf2529b6b34d244aceb92925b5abc3351392a85829d92559ca75b492b166b98b2b0eb5152b4995f3d4ee72ef) (k 8 18 0x4ad652bd4915eb9858d8d454c5f624d497185796b732856552442acaa4b35d72524a4854b2c6a2a63257d8a5c94a5a4afb778b5395ae3eefe99adcb2a9aac8aaa934b38d2b438b769c9ec1ace126eb4ac50b8d9a24d652bd625cd4933565c49592c6fec113149d457da66959ae759314ad4218a93bece34cc49df671a56eba48a49a2fb31d5f2f0a7a62b69a34925f652bdf618a9ad249ad95c61315bada9ad2450d95af1b29e30535958c59ba4a428acaef37496ca24e2c69e9ba4afb46d2b57ce452e4a988c595850b35592c69e2fa2fd4a25a424aeb2a3a1431656759368da4c95a85c611952696eb15a60caddf57)) (k 8 16 0x5dd34c73dd2f052ccd5dc95396b98e77c8c599425797633454e92579774f77a1224cbf4be624956353caf7bc6cadaaa48efe48ed6153abb34d729ac112639dfd6b8c8c0d2c58d666e13eb5b36622ba90d25318d9379c8a1524af54c9191a59aa6c532ac0a8ac10c12d49d16a81265265c5ad429ad0d3651ec9f174a9a9692cd928466caaba929354cb1b1ea4cde5eeb2363b850b5c30489a4a9ec0ae6eba98d71dd830bb22daf5341877598a549ceb4294f29ea4b03532a68dd8d7357897962eb3dcaf25e92a72d728ab6b1526fb))))
private theorem closedC4 : ClosedState 0 238 (0x10008001004000000000000000000000000000, 0x4129d6509400400000000000000000000000) :=
  (br 109 (br 151 closedC4_1 (br 141 closedC4_2 closedC4_3)) closedC4_4)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 0 238 (0x10001001404000000000000000000000000000, 0x41a9c4109400400000000000000000000000) :=
(br 117 (k 7 16 0x54a869db051b32e3e9ba6691cfd2f13d6b98261896adc96cbe26918c12d4bf35e3edb09cb054332caea872f8fb1c6594613f571b6c74dcbf60865b1cd7a188f996bf13260b1cd797a372b22663895c4d59256db6091352cdb4c69a0c19bab72d4c55747d2b9792f47d2b9ca3717) (br 123 (k 8 18 0x12b2b495a266dc559519436eaa752148aadab8ad45e6e3451453e4c154e266da7699adc4a9f2255152d49d20d32429532dc4d96ef9568b3608f9ce89b2dcd349f262da69cad3749d13c489b2dd27bfb2c5695e5a9175f8932b57628e56b4cbf2ed6e22aa2b0a8112baab0aa29b5712a5824ed5f21c6256a5998257b6c5dadd974315732d027caba53cf91a696c5e2632e6e9ed34276cea5b4347db630460aee5628a8ab04cf13ea3adc96aeda63e45696ec7256db65a672f13a575820c8b327ca8c8995a6f555f52d5354a428db4ad4f1b55550d3d3e68b39) (br 113 (k 7 16 0x5cc2fca1304c75693e95d5c9bce52d153b59566da964acaab0a42ab54518e95b1495ad59615a95d5d82575774fc5696a93be40f2a33058a709a72b52d3b276a5d167222e9fce4c294aaa917a2ab47ca2e969d4a3a2f2ba1c7c8a9b632d394a927a5c8c9395651d274ce2e6da5647d2b36d27659271825dc5e9b1315551d396d9f228e65a76f936e3e9589ecad396795736e2f1b) (k 8 18 0x23ead23c8fa62b753499cbc97a971b09cb063e50d3158d6e978c14be56554c133cd72aa52ce45b99e699526094b5d0d732cc32ed6a0c35a90b4d508af2ed833d11f45ccfaa84ab32b5455ae5dcc42ccbb678a150ce130cbb2a5ae8bcae36db027d4d5ad6e628a296f5760a862dcc597b4c96aee2e0852956ed316e8db1457b026ba76bb2d5f250d2f2ecf929aa2a2ed75c460a9b5d5f8abc5cd746e563e4b3618ab895514c57cb5c246afd5d1b16b2f6ba9f2b49d9612d4f5635baecb9aaf474ac6595327eaab1906a3c9c9997693afc609965f8d34bd0634ccb4bd3f1f19d5356e2851e2dd324554525e49ea695ad596d729a4acbfab92b97c5db713))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 0 238 (0x10001001006000000000000000000000000000, 0x41a9c4509400400000000000000000000000) :=
(br 101
(br 123 (k 7 13 0x496869ecbc97c9c27b4355c2be8654d6ea89d63ea68a9d0d6b9395399d541f33350e4a54d2f7da7a4cd539392529e44a7b438fb5c42a8a50d91554ea9294549571574d27cce4a09955f45d1d4f9a8a7a2a4f954539b6822a5ea090c16ebcf916a519522647b579749ea4a7c9d6872b) (br 125 (k 7 12 0xa6983a1ccd3f14f99a969db3c29d4b5787352caf15ea36b89729d6f2f2de9fafe4fcc79ca5f1f143aa96a2d4a325e722d5ca15f674fdae2d25aa674f4f56e1ca4f1947b13a40d044e4e5cca833d09e61a823dd55121cad4aaa8929a9ca5f3d25e77538bda7272c4c8328e3e224d11de2b27) (br 137 (k 7 14 0x4da36970fec791e4f91b978a1d5d5e2bebed713e225154cd6322d1b6badc9593e5bafc549c2a18d73952b4565e71b1c8db2e99d3c27d393958e6b96e2acbf2a2a18872756e54abeae25eabb5e371f12f714655a9528a84fd5563394d765d1547ce3a992f5ace31ca4f89f8f9af9b25e35f37af11c8a9c72357ece1caaf2a49f2fc72d7ef727) (k 8 14 0x2873f2723997b6390e2473f21ece51a960a19d4e1578e7790af509327299a60a1ca3abc7c22ae5a18639cab6d0d398fc9c4e92a548f9506569c89cabc21ccd275ca0e4ea9cadc95a72a78f8a7033d5d5253885274994f51f5bb9539678e11d4cf31259d53a19c24513d54e8650d6d5b9c22d3252571fc49a495870a7b53a78a7b395ca193da7aae9f9c34127ec36b854b94d71975b9c33d27b2b47e5e4e46b89d29d15534e372cc417ee520ef65358f4ed2fb392f9fcf49da8238ca72cdca276a0d56a6b6871e6d3b9ec7e4f1b))))
(br 96
(br 76
(k 8 16 0xb52149530a452045554536aba2d465335021b5ad6d55d4945d228e43a96a19a752747d1945d408652d493368044eaaa5155d556762763e1155ea6874574871154d5790ab29262763f6d24a8a89347f325794507d579fc7513669a4d2a5145970325254935491524b69606bb3129a3d877b5c752293d574d24554d4f8934ed862fb3d5754d4565e45545574950ea9312aaf28a92a5f1f2ab3b98f0416c8524f4a187572145b93b1f2bc3a5948524c9cc7d1bb69812bc9524ba50614ab5b8998ea52d024c11c483b55654eab2a5aa2a4a5b4959ae4fab2451455b52d22966a68770a4f55934b25516ba38c7524c116a6979852aa1)
(br 112
(k 8 16 0xb412951555754dc4aa4143d6ab2a6d545aaab3d1adb2a9aaa81325408b2c94da2746d1f6ba126d727c4f9d52a710b549450d2aaea83554e4e2292ca1688a2e8811269daca9514811555b2a54751f485208b2a3e96a044124ea4328aa5153d5952a6362a5754d515659290a254451554d215154947a25485454aeacb25d491f4f4a0b0ab2d0d25536aa2149328c4aabcea891555167626aca46d1749955595255163e4291f177321555163e42a070a6149cd156d28b6505244d55154a8d710b390ab8f91b49a773d30b45369150ea4e92a8aaab3b5944d934932beba15e49aec49b5c32a7d5379)
(br 58
(br 105 (k 6 8 0x9f24c24d12ab11f44a8c51a548f87f4b88955a1443861d54369a200c9565448a1a369cd54aacb436c94d2a1) (br 147 (k 6 12 0x2d48f9423d8c327eae9dd540f74352d3d8fb0385157aa902c2df46b8c4a361ca679912a7b22f57aad9450aae6070a10b5740d341f485c28e34a9032d22698ab315) (k 8 22 0x31cf745c28d123e9422150218849a5eaf4a91f15e4ebdda2711465584490a71578e43eecac0a5a1eed10c495204e247156551a2509854552a4784b5154a9c57134531a189f0c8689c4d22ac7d248a12a88f20c721423ec952d25498d551525e61b0298d0f821ae8f9ef5318e7bd952f30f6628c9f0fa47abc854b4596ba4aa56a1d28d71ae7bd4c572ca694bcc31429fcb91f4ac96d553111b52d57aaa5a8aa6343c485092aaf133aa906f727ef67f0f745c50c7da2284509464f91245d8c5b21cda494e32de75af68ba26ba1426d5c53a1dd1f4b4854095727d2f142449ed2a44cfb8aadc2dc854e9124a87747cbb4f88aa2485558c31f41c52a408fa44c7c99cb54628c5b8664fa547d2155e1ae4fe14a6d55250689eeaa96965929a4759463693c9292b5715750ca3aaa4b2b24ab2a2542ef)))
(br 46 (k 7 12 0x1f471284556ae554bbb2a5a5552d5f5658aa3697b444f952508a15aa8a6d1523e96a44dc4a39764f89a1127b9c75746cee28ab2a2b2f2d51b4995516a329536517997a87458f8b51969a555454565a27d0a81) (br 40 (k 7 13 0x35be88a85045429c4b51f42a539616fa16a748a90a5aa4a2d44af5ac2f253d25424eae8fe6559aa8bb09a2d24a6691442df75212522afaa6a7c8322abb13d8fb5ef224c8505a22ced2d12b22c7da281) (br 34 (k 7 14 0x274c30fa5a93a670aac95424496ad728a274b5aaa623bc712a4d392842c949d4c65e9f1433e99a2a8a94eaec3890a44b8255585ccabb3916a535254f955575259591f24dae5d875a7ca38fb2f25f2b35cbb46c42d0d2a12bd6a87556157d5b5654b54de486b976b5a9aa1de4a6d545da56d1ac9654959a81) (br 28 (k 6 13 0xb549449b5cbb16a3290a1124e9951510244a14b54f8a9224b56b86d574719c8cd5dd9414681328da2a865548554e96a2d0ca5a90b4d) (br 22 (k 6 11 0x50cd32a4ca89d0d6caa296a27c9d92c7c4d152930934aa2b2d09d1f64a1aaca8a8891f4ca5156a69) (k 8 20 0xb52a4d1576ae1879992d541b55d3351227da3710a124c854ecdaae8e339024cab57aab4aaeb0a97a8a8aa4a1a80e92614a7d0a8110a3296a4494219502b8832aa428ca98f926816b8ef3dd3f4ed3348c328da1e89234cbc10a6954c953e194cd0ee49a55769cd9427a95d5d39103252ab4ac28206ae9cd552542881214258a8d110a49a056a1a26d102b54541c53934a16ca4aeb44faca5a8fa5d84993ab550a62454932d48510b65408846193a4f52515f2f338719c8a124caf6b97625424d021086554a5ad74e6ca151aec6ae2b1aaa4c53d5d82063e57b5d632ee362aa8592925275152da93ad446eaad495541a16fa1a4c34bd2524e548893dc5ba4f1f40926d70ca4aa4abb0ae54556ae0aa3e927575aa8ab28ca42a5b4d)))))))))
(br 91
(br 143
(br 146 (k 6 13 0x25e4fa24d729cb338c2ed3a6899a13e9cb44f952ec4a11766b98e68932698d35093952e145284e9ecf94bcc635d474f70272d0c3686d136ca4293a1129f394d72e8832ed4aa90d739636459a6bf) (br 156 (k 7 18 0x13a1a4f9174e12652a668cd68d9410e755093266ed42e93ba514f4a9663e5426893b55142668bf1d53a8512a5513e7cb2228291a7f5dc2868e16fa345851127197e68af2c2d76ca574aeebdbd1414ae1463aae6697ef92aed1aaa942558559cd127cf9aaad4575852f371529a3451f62a2711c65fd95912aa4fde5455296a668ae9c5456a54f6453d38d32e5) (k 8 18 0x555473951713e7bc8d7335ca38a7e259d22485bc90e5993b132fea39ae72d4c45c92318699a47b133533a9ae4b438eaa14f38c92a52a68a68e243e6aaa2e75762ae93d553da387b5054518e5997ee372d0c2827caeca99d6aabfae26ba8e728e554cd728e63c4eaf6b18931aa2a5b9d5dae2a394b5bdae72cbc17e9d674a9388cd429320e51d6f6778e5a9ace7c9c4c4975c5276a08939d09d335ca3aa149d971a0aa67ca66aa59eda1ca991855556dc49c42ec9d13ae535ce39dae84eb945952f1c4d372a8e991caaa8ebc52167b1b)))
(br 150
(k 6 11 0x6bcbd172469cad697bec91a6658d4735d2f7d97e758d12fce377d0c35d394e94d4e5433457627cbb5ad3971c4c3a9324bd0a556733d)
(br 157 (k 6 17 0x2731b3ec0e2b8af2579424eaed39899f675cbc979254be722872f5d93ef71132732f46eae2ef06a0bbc44d1bc49874723675a5e7b9dea7cfca191b3ee7b27) (br 87 (k 7 13 0x27a8aa4ad719ee31aeeb146ef286f73ec18739394d77d8d78d9d72f1ee4c46bd0d2f605f72713677c5c12a3a9fc4f64f839c875a381ed1347338939de894f895495450694492ab56ba2a49c9f236ef7182565e6b9fc4e95252bac4ad157713) (br 80 (br 192 (k 5 10 0x4c56ac290a52d343dd764f8aba7e61c6cfb44daea3c953d) (br 171 (k 6 11 0x50c9ea4b3911749d1341d5444d2f3bd074727aaeb2aa38c49a6689a47b30eaa929d47b9de93a7c97a4e77a26d7) (br 199 (k 5 9 0x18e751eebb2aad70c733e7234d3e44d4346d4d4e53d5d8b551495495af65) (k 8 18 0xd7a194352eaaaee249793e8513e29576c6917aa8b5515af4d155a1a7a4be27392364bc4db5e8635d524bca575c9425485346ca7c8b525532a68ba45ce348d1b44d062268bb4c71b1cea25e9fc6ce348ceb3dc75c4d7616a204892e9f2614eb4d0ba7cce45a94e4aa65af731f692aaa27e93b5d5551e864fd474bdd60baa690a570a69e9c67149d5229ad4a736530d2f8bf542ea9a34cc73a93d44d0644ceb48cc733cf75d8954f5ae28b8925e4fa145d93e22eb5515af4d0f79ece44bcd7a195275c96cbc726250c854e68a24f399e80f49f40ad4851d4c2a969a09446d769ca8e6bd0c1749d5d93e6baa49794ab9bae4bb91ee0e24ecbe264bdde4bca944df64e52f2ecd72a46bbae4bab055494a59c8409f2a514a552748d9f25165e955d82ea946d214954f853a55af9d)))) (br 66 (k 8 20 0x1de92b447da2e8991b496aad48a6d8efe832ab7127a22ebf23d5359cef4be2692ce49f913939673ee5e9f14a9e9f6e5286226b52e24aa4a9d344a59c9791c4b30cfb18e259a5c6894b4d4189b102a52649d3a93f49d233dd3e45dcb5722e4f477a5f1350d250f6723dd274bcce50d396a57f227555c50622659c9d234f9ca2aaa2a4a2ea9a1e94b390f749eaa75226b6a8646cf79ea0c91a7ce5abf1c27c7a27ccd27442d48ea2949d2567249543a39cbb904fc9d4714153e72a3c5d2f8992746e7a20c75929ca4f54f33cef4952f395f7ab0494b24aa76723ed5544d3e494fb72e74a18cf34c3e67aa7b34d129672334d33a875cbcf74fd273ed3e72e3c4a9254fae24f68e2cb434553d495cb81068d945d534a59c9253ed13d49134f6fe4e4ea49513b891313338e2717aa9554f543a39173edcb73) (k 5 11 0x27ad751d552deaad3d250d72fd123353b131ae63bace328e2762671c5c75946ef)))))))
(br 141
(k 8 17 0x14aa73951512b4e454a4ee535c3952b35d5298a65662cc5515e855086714133acd4acf0674e48359b44419ca6b92728d4724b2b4e4d70a3aa9552967292ded5ecd15e538a895270a3f2b3959e1329395270b3dae24b1f33c2872baaa9a98a5f1768ad49d8d38f97b59d3b93a2e2aa9eabb1f1258f91f42926c0a0caa96a8aa9a592ba7ccee8e10a9da0c93b18389c2b5344aaa9ea1a9a9287aa512c4f43d9c4e15a9a2599c834ce32cd32af24c2a4d3aa8a9aec7c47c833da8297a1656125549665294f1f24c2ae999a5521e54d52a1434d4a55815eae338e61cc8344d0f1f4cd528f728a90f6af6bafc95a7aa19c2226852853b272a3abe4e29d2b979312bcabcae2e14ea16bb0c528a52a43a8953da84fe2aa92a853b998a11ae53c7d6a11f4bdaeb3a8e53a848f9dc934ed46bb)
(br 81
(k 8 18 0x72c7d2d18e5996a61a646b9ca47d7661e74619ca8524e30c53b1cd77d8cf2acc71c2bb7b8c30d75d95ea3c7d2b4cdde75ce493a4647d4777877a9f556156d2d4e5516563dcd70a92bcb334cd17b9d71f0cd8f9f6ef2aa8ac9e87892ca49e3e9d955127aa9caa2c7caaa84854ee877f0f757d47959de1eea5d0e3e3bd1f4b51533cf793981595274ed2d999d76b05ad0dee9da6691a4e61852a6695b2acd344cf2a4ab30dde75d5c49e8612d57d865998f277d9d691d341a6b32acbb18654956679772b77869c7cd7758f91f24fcadee3acc39d863bde660b52edf247cf64fbdcc3918a3b1cef35cc32d5f725029cd35094ac7344b52862855270aedee618a107b29c894ad42bb176a51867cb44d3142a91ee4baac50b3c5db35de15e4ee4ec32a5f72f)
(br 146 (br 66 (k 7 16 0x1fc698f757b3c13e41a94a933d66d10d152942345715ed69124e557b3426697a577f0d4774f5ee899d67d8d18f870aa254bece347d9eb50ef959c64bc9f8993927e3e72afc4adde7d897899135fa46c3) (br 61 (k 6 10 0x266bb33c5d97e47d8e57aa4d133441a941d4cd2757652986a112b3ed2344d5e4bcfb3ad13498c3508a11ae67ad4b32763e99) (br 56 (k 6 10 0x729a4511d43ad7624d8e5f95ea93441078d068c34eabaa519e5da84698752bc57926a92958e5992f27c695a86bc4cef25e4fbad7e1f72f2fc4e8ee5090eef35d8699) (br 51 (k 6 9 0x895748118e5995e5faa4d13346195e3494a3aa74529ca6696a14ecd2a4b52cb5251c7dd54d79889d30cbf2d51299) (k 8 18 0x2fc9b3acef34c5f89f98aa43e4a92958e5a96635d864c57f430d32bca72a4a56399a26ca933d6a3bceb6197f2f03aaecbf4e99a709022ecc72fcaf548c32ac4eaec3aa9d422849f3347552a3c195523e8a9449c2408ea6899a31cc322d5734ca75084e9d4cd528c7334a193654ad4c32cc6799aa51aebf4c8ac5099a4e94a17f1f1a4771665a986a14c8d434926578bb26ccf509a26691313e691d53a1669f33475528b533cc318e5a9666197f432269b3bc5299ad30ca7296a988b2a94c8fc334bf4c9a2328ea3347519a8f5289b33d6a490bb2fcc72bd521d4816899a13abb2bcc35089f20ccd52856cfa698daa92949d15ecd13e6b936548a967ad46394e779aec318652acc6bafd325313e2c8a15d8a15595e5f9a22bd9a2bd4a15ecd29463aa4b52fd325d))))) (br 76 (br 161 (k 6 14 0x17338c9b11f2ac976391f35d6a599865fd547ddb4aab1ac2ada1c4a1b2cf45997e61d1450cb452a7a548af28586136c735d6a35d7e4b59b2f) (k 8 18 0xc327696c9c6199ad326cef1555153d5a8b56691f44caaa8aafcad4a670ef4ad3d578c3509555173a22f134f6ca24e69b1e3e274a59685294ec730f267b2262fcb38fa7a77a3c4e94529c8991e4d94e98a56a522a52aa58e2749c91f95a957e2635d515154b53d285864f5316693d137454556b2f0f73ed5e508ef9d8ef8f847ebab691faad453d15e9da6cb29429da9e8f91f9ec9cef9cdfc8a91fec93d44b6a4f545e0b5250945596624f52dc88a14c591c48959ca5b22a969c49dce94f554579429da5a67c9d173acf738c939c67bcf4afaa29dcaca8a4f1f3be736b0a934e26939d67b9de8f965576623dd2747cef9e8e5127899d63acc38bd5493d3c45eaa2d68b2b1ef3d19a5fbbe73570c2a4ce3224a189913b682fe4e699ae77c4eaa1c431164e54bdf62af274fc7dcbca19e854ad4a5596634d)) (k 6 16 0x39430a68e54e54f54d54912668756145514f45508eb4cd3abb33c2bc9f52849c4cf747d3d54b1c5d88515545509a26684e92e4fc4ca73bceb3ed4ac3044a8e4992ea52762668a2ebf))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_3 : ClosedState 0 238 (0x10001001004000000000000000000000000000, 0x41a9c450b400400000000000000000000000) :=
(br 124
(br 107 (k 8 24 0x13f0c728d9624ccf5789596cdc6999e6293f4cca36597328d5ec7a5b2f0932eca34cd96255255095e196a5a4d5b4cca5ab6431346116e5998e69986669ac619d47f0a1c956e9d156afaa66193d2fd6ec5ab94d16b57eaf559b92f16eaf24aa1e04a98af34e964bcc3add5e8f1328a92861b1f5754e7251525978af605f72b1579e8af2869a96c9c12ba2a4ab2d5d3749e2723066a4656aad479c8c5929c24c857a7cab48d96314a1c965e0fe36946a0d2cc089265d5d275bc7c0fac51948d2549d33672a689eb165e55d652bd1f9288fc9465254cd4bd322bcc73349556852d33abc4d374fd2f47d6eef0a1334ad9c8c72ecbf92947a1a5e67854aac871569333d96f71554b54f47d2b23e72568b2add812b51fa19334ae5f17) (br 125 (k 8 18 0xd32b4e5314cea66cb604a1a9b2d13946e96a1a5699a6e969439dbbca68d377d3c95a6e96a774718a55cfc595734b45a94a72a36af16e9f29d86778b72bcb36991b62c9c28dc65d96f49d6e28eb72ae364dc8725c15f6ba5ac65aadca729651dfc5a94e5bce44e56e55c6d9632d1b68c7c5694d5ba86a2a4a2659647d2751d37555914954332d4d5193b4fc62ce49dc95435367a5953b50d2532c5ba4b1f196bb16e92996c589b1c65a9a24a671ec8f5acb732d4d28f1ba584ece54d46cf217695c94b7257395367acf04f956af659a215f7347c254c52d5762be964952d99a36cb17652b456e9389ca8e72adc14325614e52556e6894abb315276985db14d34edde0653449d2d576a3a577347d3b4b59f2f) (br 119 (k 8 18 0x2849d13da38935f5479c8aace56525745576d62caaea5aaaa8b39aba8c595559ca8b4d14e688a9a0c6897eb8aaa9f276618c7a9ce455d73b5b3621e962ccd12fcc79dd1c5093a51aee269fa6e18757274a1145629a25093aaf6044f58a6893d61a145fa7a99958ab4ecc7344cf19ebb8fc9469828cd3aba7e934b53b5f98e24ca547caea7b3b4b5772f17624c6297e6399a4ece547166a59164da7c5f8af5192645936671428f95ebb8994717e9f2ed39535434fd334dc4b97717718638a331eaf13226aba5b334fd3761adc5ba2e345569d8af174928cec6a66b70da998f45797e4b16e839c8cd344ea4cc679fca35d8abd56571b0791764b69a8d9d485aa8ca33a42d55854b52a0a1a1a37554b54a25e9d956c715e3bafc50a7e9da6e99b0e4aad) (br 123 (k 8 17 0x2cf454b42fe2699d554f2ab1f28eb39a69fcf447d371a72b529424e99e15d5154ac733ccd4c8336aa296bb131a69fa4f3d5b84d9c25bd555b3902ed26afafd461a691a0c5154b9c99d4728a5aaed6e052c7d5751c858b8e1439265bd553d56d0c5545aaaa9f2ed3d5ba722bd2d2155b4d1164dabe558e32b49b2ad139d893276af9369f2acb31c254a872b5f9132ad3314b8fafd6e2ac47c9e9d8933d94ec75d943296598a15da7e2b64699adda22a4ab28e49a46b729eb32764996ebf2eda62ed9f2528669a5699cbc408ad9790e2b4d31c4a10e492906a915b7d2564189b56a05564ac754e4ad1a654aad2654c2556d9ea725dc4c2d5255d95a9c91f57d83d6a9b4324a5acfc56925555073328699b1ab89255da732f5b8555525aa4b2b4dd9ecb) (br 78 (k 0 0 0x0) (br 103 (k 5 8 0xbf2d472a8eb7142689325ace49ea972524a7291f518b528e625556d95c6d17) (k 8 21 0x6896447a154326f3b0ab5ba849792f92a36c510aa6a4a6115e20d6e639ac97a4e8b9d49798e8b89ba2eaf22e8528512c0aca7f2768baec55c999295a5b8ab8f64dadd399b885296af91a3f87f9ca8cb5aac1964a46a64c19639ca7e50696b715625d533d851aba59af67b52cab5f85295a5aace4badc8d545a20f76b63d5c6393b2acb75fa97438fa6647e562b53925b1f93893a6e95ce56b52caeab54326f259193b2dc4fd475baee2debe5d8bf2ee762dd3b68c7c44d1f4edcb278d92b2ec264b74995a8fa5abf15a8da545acab26cbb5b8284932ad6a4690ab7a68a124d1f56c4e2ee312f5b97e63857cbd23628af30c9c8b5a6adca1a9652ca592e5d98eb718c6f1eed64985da96b7a9897558af52e771f286a5aa69dcfd330af8fa7ea2a4a53cac12557d5cc78fa6f2346dc6cb)))))))
(br 112
(br 139 (k 8 15 0x2544aa94b55142855d13a52cb451e9651c9f34dd75727296acaa9dae2629691ce63e5743a8ba52adb2d9badc1d445aaafaaea5ab2875c7c28295204a9aaa5b1328a8a89f30c89aab532babb042bca92a6a0986b7aa8204ea2294b55c68c15170a1ae5498355b28c4a825db6a2a47d732b7575a4492833308d4a95345294b533a5ab1ea2e1447cf7a2b0b6d56d0c3ae6e3ae3e30cefa1a6630cc1456562858530ac8cb6272f2bab2a871b) (br 119 (br 141 (k 5 10 0xa34cd672dc46b0a509824e92b3924a52b0aad12f33d428f8b757b5c35cbb2fd5667a5f2b) (k 8 19 0xeb156c319a6294a332c509f5faa50b251275588561861d556d4b53da38a9294cd21457573a3a869ba66aaa8aa159414252d7585959f6af9289290b134dcfb49e9a186a12ba50a344f95e5997e95274cd9c8c32ba92a72a6939b2b1235a84a3a9a9ccb495a165ea3156978872ac9f4bd7e102aed5457c9497a6745618a6a7a9c86daec945f4a51d502aed549566ab42ed029c85d9ae95a055997a8e1673b28eaccb51f214a3abd3e28ab2a4a8a90a81664a29b4515559d8d2b2a5a57d74c4af22143d44aa55613e539ae1a5671f5944aabd0e55d2d28aaececaf61b04a5863ded4b28eeb0bf7592e4e58f578984ee27651f66795749677ad504c354e666052d4ee6e9f866ad224946509766398313282a9ccd3f7b89cae69ba84c2ace59547a1a6e4df52c8a7b2d1d75717656a733b978a1ad692aaee32af133ee3eb7)) (br 99 (k 8 15 0xa3a25154ac5ba562dccd2a4bf65982575534ae8e24a60d4cabd9c60cae3e93889ce54723f2b91b8ccf256314c16589f17cbf5192351d6747b5c44d254f51f48d6e515464ec9f48c4fa6d821466096e9bcec929825ba2723aea5e50d4d4e52f2d69d956c1a993b4cd2f3067e25ea114295126a909f49a5e2ad5e50e768fb0656f715d9b9530cb5da732f2e74789a3e22697a84a9155aba869297e89a5ec129656eb) (k 8 23 0x1f67baec7dab42d5f65bb5c4e5578fa5e999ae938e37b9d69f24e6794647dee47cf77da3611f9e92556b5cfb899d608b52d3b2ee3ee34cd2748d1b30c5db3ccb1eefb23e8d9965bbacd79f91b49cd744ceb2268fa86f7272759af3fc28fb49d1b286ab99ef744ceb0c18f96e99a4e33df68d9ee75cfef616e569824a946fb46cd719e50d5747ea6f71af13b38fb2fcd73dceb46c6b9d713aeacc7d97e2869c9964fb8ccf8f88fb8e362a573605ae3353b2fc5295b3916a1ec9d95e9f2355b254bc92a72495435f9a666a144ecf646a5e11f69d5d3e11a932bd1f5992f49552c17b857cbf4ccd346eae3051b5ce8e97b5ce32aa5cd2327b3b9285dcee72f78986595f2f27ca727a9ca5e8dc7dd72b))))
(br 103 (br 125 (k 7 12 0x16a6894a214b5295333913f3bd1f3396e4fd2ba593f4ed2b1044f2565d9e8a11ed654ec852bcb77bc944c8bb779a24f51f576572f13d9593d779472ed666894d5965f1b18a35d6324abb5489959850aec9d2a49f4e5a2cb) (k 8 20 0x46c32ccd9b8cd9283db94831534fe966697f2505196ea5334c572aba9f9a3390e5549a2cb8fa6626455c874e4c58fb2d259589cc7e4e14b5763e92b222659a2dcb505d28d6a9934ccd3167ae51ca52abb3932251e96668add1ca09a646c7e7b2b27a51b463617eb746e2ee313b256994ce5e1332b4cd2711f9597699cbd461a72f38e9a52cab2ec4fd773b186638c55f86bd5d3352ca1519772b2771f9293323ee35b8c52345b8871322eadc893467a9799a2dca3274d1334cf94697a957e13a5996e6962b945297f2b18ad714628e3e9daee36ef095a95654c8ef6942e7471eea277cac3be569ba8d5f4ec2d655d5d65a8b2eafc8c284a55953b51aec99a4628e56d3928ef54c4c58e5a9772b176d34ce5e2ccbb48d6e24a5da72d109e9752f49552a8cac35d39938a995acc24b2b54a6596f7)) (br 158 (k 0 0 0x0) (br 139 (br 91 (br 143 (k 7 13 0x971fda71331cf73bc3b9cae311355858d4f3ddedc644cb1af239b8f167795f2f2599cad33be97571eeab98e779af7f1ae18e7b9ecab71a965da46a9dac44cd73bc566c6abb8d53506aa58eda1a4a529ecb912689c68d2aa729af53a2d0c35d4317713699df2f) (br 155 (k 6 9 0xeb3bd8125e51cd7a69cb730eb3a8ba3acef628eb528acaceb7d54a5a6953536d61155dbacd73be5f2d) (k 8 19 0x11b29697bac6197621c50a54930857295abf7198e284bf698606d64d976e37b9ae57d0c53ca998755b98a9a9755b28eb31e5aa296753c9ca8e6bde4759de595535050254d54b2aaa1aa8a2adb69a2835535ca5a4693a9f39ce92d2f2b6d372659545675796155d3441a4509d48d4aae25152d369a339c483a8bb2d514aaa8a5ad35823bceb29eb39555e69b2d0a2db69aa1bf92d0b6b3269d366693a96a7d945cd473dadb53b58b32ac4d96655b44555eec13142b49b27deebf31cc318954ed625d334d89755b8ca583dd96d635956d32aa3b936b98e3a7baeae314d33bc6bd9d739782fdee779af6560469d5e87130abccc729771b7798e2ec394ad8dad655afc4d976b5c4dc6594a991348ef65ed37572477f2bd432ed2f7b8a6dad2f286a6a5e6697f1b6b84fd5cabcbdd731))) (k 7 14 0x89304c513334d394acbb978930d389a57572869cabc89a732d5691551c66a0582ef31cb285aa7e63d5c93113a6aaf2d568ef2aacd44d82e328660a5e4c4c1b2b024be5ad725eeb0cd28662afd2b7195e699d71b)) (k 6 12 0xcd28f1371b1c63cfc344c751ce54fdc7270e54fe4e95b2d1b25a5653b32e6e2268ab964e29a92982c79fbec0fe99b2c937298e9f9668db5ceb))))))
private theorem closedC5 : ClosedState 0 238 (0x10001001004000000000000000000000000000, 0x41a9c4109400400000000000000000000000) :=
  (br 118 closedC5_1 (br 109 closedC5_2 closedC5_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,false),(135,true),(118,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,false),(135,true),(118,false),(121,false),(124,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,false),(135,true),(118,false),(121,false),(124,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,false),(135,false),(132,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3.result
