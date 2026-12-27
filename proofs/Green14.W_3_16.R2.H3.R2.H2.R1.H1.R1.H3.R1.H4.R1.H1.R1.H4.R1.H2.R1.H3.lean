import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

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
private theorem closedC1_1 : ClosedState 0 238 (0x2101004080000000000000000000000000, 0xc640a400000000000000000000000000) :=
(br 131
(br 102 (k 6 10 0x12f55e9b211ca95cb5652d53d2ba55caea5f1f4b64210b454bd378ba765754d95ca42852d47e424b5ca47cb74ee2eb1) (br 97 (k 7 13 0x48490d8c29268a56a3b1cb4b1d44519234bd3590891d8e5aa8dbc50e4228e566897a8bd5c958a31e5a24d5754b4555e851af52b3445ec85164a4892656a485b3272425952796a6aa0851a96520e2a512d52a6aa368850a8d3d4c96a117275eb1c4a5494d47550921589324862e13294a858e284995eb4c3a94a5a9235aeba4b53d909a21762f1b) (k 8 20 0x559c6c755c948b7b1881365734188b45cb5a1aec1890aa4a5a6ca8c2832d546ae1a31945e9625b4b4595d5251725aa52925b94a8731e52a46373b07fb689d942a499735595293668a2fcd9ac826502b5a47410a334d52cc8b2448f247d5517a46b454f5845d2d69274cd458d652218c9148ce31ec8334ccb2a8d338c8332cd928c509525f98a32d62344995ea44be4f545484316832d1a3293488b27c4c91aac8cb58a44e65246045b8f9965e9422d50f350b1264e99aab3451355e9965598a58cb5293e9531cc96c8c338f25052b9692dc49b28da8c2c4b7968f22d516830bfa0ab294a424b4319a942ab282a2a6a5065ae3529414b545246c194663cd44ed4baaa8a2f4cb4ee6b5308f5e5553a6823a4a15e69f4911653c8451cad3727)))
(br 116
(br 154 (k 8 17 0x11727e8b9f62ae51a871f4bc51ca54b23e50ac29d9b321a2a9427ea5a05524a8ea6c93217f3f28d4b52890aed4b4fd174dcc4ac8bd2a48213699a284daf4d9988a7504aa22c9b2f85ea646f29c8b398bd284b38b851af4fa1165984322da551af53b2845997ad9528cb45d3b364a148c9c234b1548ee4a8bd2954e22851452d888b4f458c232ca7b4abd3e94f5c56129ed2cc53251521ca8912ae9b1f62e4854b7d8d95eca32ecd35bd6327f5717a6cd2c659b345a0c7449d161fdca3652e0f222c79bac9ce5519a65d84ad466cc9ec645c729a6bac9eaeae86cc9d374be8a112d94ec22ca3a7a4e97a849132c65b142ed023628152942bd9085ec9d374bea2c3) (br 88 (k 6 10 0x8b2dd170a7a2a949125e5752913b72aaa59cf636a2b0ca49224bc65d068a565295067a28b5986c9c46e1a2774f1974158e7e5153f9591f8b97b1d) (br 82 (k 8 15 0x14f5855930d4954447e82acaa30908bd9662ac89fcc52f13bbdaaf17a094b58d0f29357292a394d5521072cec6cb3497e5642242cd9485497f635d5674ac87ac622c854b54662293234ec9bc5d3184d34959315992b4a92b49d29a4941535522832b49ca12831f729814ed315847d9494ed872990d1417f3f4ad1754b322cd2a2a5691fc348621c88228952d9256a35e84b94654af423e9e8bb653b90c749fa3625cbbab9464bd1fa28aac75515164e536430d) (k 8 16 0x2acb72cd3105d204aa468b73a848acd0a535caa107d50a542cc9f28c20576ab29cb70778e9d52aa685d5088516e59a5652394d912ab330d1acd07d17e5da6e824682cd33235f42e8cab72363aa92425754d18681a08336baa6a342e91a8594b145b47d1525d9473140917b592f5ba46505214a44ccf50d1f64e0e5316da3956d3154d3e87531662811425d14f49dca62c8d8626d615444ae8262aa25bd75312faca90ab2cf428e4698a2f4d84851a626ca15652ec98aca9512a84ade3abd))))
(br 101
(br 97 (k 8 17 0x90ad4a12f49f0979784fd3eaea32622f44bcad2d9792f25f5729e47030ee31a064871e918a724286a06970a73ba07b31024b48e5f1b26a484a726aa0a532fce871c995948caccbda70e597e74aca47934c8a75659f644a32c5211ca84a5b2fc48b1264bd314e525eb516a4f97a97ba89916259c754c9429117e91a9e95a8c4c91aa0b66d640cb363d238d82c4eaa28ca913145eb949713259b66c32713e4d94d2654e0ce2394e93aa335555451d4c5518b13f8991fcb34a4bd315ca112a3244832cd6a10290a52b51024666abd4b935235b30f) (br 132 (k 7 18 0x9ead45496672d345190e4891f59a563e84ba4ea31ac204b793a5e98a5a95cf44d96ebf115522fcd210f3d4aceb4131410aa69362a8cb3d4bcbf5494201dd0ee2d95817296695a65891547d5a98b2915d58491a1f4db3b2249d312832d536ea5855146529246bed345bcb65e152a6ac37d2fabaac38f0b38197661d476b11e41aa659ade7a2448328d7d2dcb55faf49da469593b93a3e4f4bf46e7f1d) (k 8 21 0x25ebb43ca325ca094e4c852479408eb3516b4126425cfb5490e34932bd48cc47290a6c92e1ca33ad4c52c68a2d4d99893d514688995acd45a8ca428a2628ea46d044f5354cad22d552bd1351d5325aac5221622256a9111a5497a94b446120833a36b5344a7085408ba2d4b34c9622657a91259352f529184d12a8162790f243b951b4c872a6485538c2912f8a12c4a71a248d3291348b51e47f234a33645ea5c215022e8d21a25aaccab4c91a264692a57a58a44e6079d9949238f73526b454c49acb45a8b55e962873e895a6a3a9ca99184399464ba9c5b952d14dc9c40eaeb4af640c9728ec6a28872fea25f4b78d93548c3f97627d2e8da1c5652269097ac96e732c69b1f67e565514b4b1aa296d84549a25add45bc6e4e25cbb09721eaea3132b12fe3f1d)))
(br 141
(br 142 (k 8 14 0x14d5845997a2cd7e8512a86a424850d429745f8bf4299c479c4599566196a4a4a75f90e4aa64aba6ea30ea5a90a1c45fa145f92a995296121442a942a214a3138bab4aa52a29ead4722d4388bf4ca948525885186b52caa52ee3c4c5214a4a355d2d27686c9d3752e84869a238d439faae424cd8b93b4f64e1b25ea5b754f66eb7066a1b4149d314f69e53cb350d3d9f8cd4f4d19bc8c81a1a4854352c9d9b3414a62e45eaeaf9034ed534364f7d) (br 166 (k 7 15 0x16671946316dab75f45f4b7525b9164d95e91a244755553245d49576533111771a86908819772f28d4b48662b68b5c3d57b185fa6253c84b138d2f24375a7a949ea5e28cd39b94bb993d4beb6719565d8b2a474b26e9fcf56617a94932853445525355146a55fc241dcb3bb90e53aae21c792c66e2c45897ea58b85fa1aa54c85398c9ba1e338be5fa2d0351b0c4c5298ba7e3651990a064a5cacd) (br 148 (k 6 13 0x2134b64440912cd16ba596bc8861c5e5e52e9290d54a4909aae14263175c521524ba5ecbf484e37d2a69da62a0a936d15b93a868fcb41c49948e9690d744ca622f4a18498666884a63c53350b3d) (br 88 (k 5 12 0x1190729664ccf5559386556d1f51f492249961d04a53342da9da3c996199b71) (k 8 22 0x87818eeb519475848a924dd43e952669a24a98a710b5424cdb288a8505dbe869365195b9411a42a6fab6a5b890e424469174b7b4d94bed2454964d99893d50486a5ba9123991550e66296e24a7a2e1472310268ade824f6fb493664e18fba8b3b28b35b931be9652eac250cf44f6eab0d7612364a0925230c52fd465a966424694b90950975612827161af442ae221b6167486a16828d1b998a1a6667a4f523546128c89126cc34c47d4244d96a598bf2ce1261dac1d502391024ae3c5f96a6f18684c8c4d8b584ade8228309b8a64424292a33664eb1a76848a4c9d634253b29d7ec1909255793659b55a0adaa892f334548d25d6126ca93419892f28253afccd86a329085f9c6adc9d2f21b379685ac693654968682a5d552d435215e85e8e331465214345d6aa518a1d55791a5695b4893887186d06faa5)))))
(br 91
(br 161
(k 7 16 0x16b23271c5c71ad497beca72c6ab921161346424a9628cc5d374bd1f87cec6ca774f22ea7ade4852d9f8cbae69b87a7a4dd0f4fd0f3111f4853f438872ed5728e9e9d91f0fcd91b8d9208a32ec964fcc72ecaa2ecbe14f3f55c528be9ba3e47aecd22ecc725a55cfce61a253cfd1712a51963374dc741e4894291d5063e1e5794665a22ea52d5b2cd)
(br 151 (k 6 12 0x26e53a9e9b2ecb190f5cd2726e2e1f6b1ae68faec7f3ba7e8324e87a7f230a713ece26d8ea30548735ac9d4a1cd311ed8e31d4631d36e3) (br 176 (k 6 11 0x9da83174b523159689734de828ba9e4dd5b53d372726e7da9e8b9594f5371d0a35e8f28eab29ec248e962cd21e9ba2e91a5a8499a53e3b4d) (br 181 (k 6 12 0x13745d3f53c87a328ba5b0925acd26e1a29eacd4f29ed393893b1cd94fd0f28d4f2ed3649c5ad649b21e93a9ea34f6121124aa151f3659b57) (br 186 (k 6 12 0x11d1374c54f23d4a4d99ad91518ea12bd11784a7f494b428e3e9ba9e475414b5234dc51d3d4a4754f4d852b8c2f5a271a7ab334c5192ea7a6e4e24ea31e5594f612254c55348b9caa52c59b57) (br 191 (k 6 10 0x2ecd31a6519371d2ceac9199ec2428cd3428ba504e29eb348ca5a5452d988c734ca326e3a28d5921e98a333d2fe121023c98a44a1472ced2d3659b4d) (br 196 (k 6 12 0x1174fd4f25aa8c74518a55fab30925a6c91258b345d93559453d17506cf554b64e2ec90c9d4f4d8b334ca326d218e919224d92c59a2828ca5a9fd9d9f645593361357) (br 201 (k 7 13 0x93a7e9db4517147092ce90ab29ea76939364f55984891d051d669c44d88ba0565236525e8cd48559528b545e3a254cd4873a852a61e55928e128e94a364a34da64699c61cb09514cd4ee6e48523878bf3351d4262f4d) (k 8 15 0x26c90a951d2828ea7b09334a08e2ca4bd84851a1e3a2f51d4d8a328b594854a29426d0244ca4356689ed05295c559eca1453e8a3488ccf47928d5984851a1e3a38c2058e87acc95166a79c6a3528d91594f66eada9ea32c536992429ba5a21f214dc5face4fce32ecd390a6f174b67626f0f514d35452d9885f9664d9c73f27b37242b39625fc5e3a2ed634fc9ba1ea32929dd6469afc87a628ccf612129b2b02b998a44a14909cb3b4b4d966d3419aacb1cd35bd0f9b9214262e2cca7246a99a73738e7e38c952eca32c438d0e698d151c9d211a65196290c7451a4293a3a9b16a539f6cd1a2b3a7e47d4666c26af9d)))))))))
(br 81
(br 166 (k 6 11 0x15152c5299a61c3c81ac74f0bf26d8713d865392b4b523a094558e9e4eda214b9ba3ca726cbf40e132f) (br 171 (k 6 10 0x8ecdd410d14ae3a66c7c51656474cd81d3c959412d499a286396ae329e4e29c9498f454f52d84895a0d3738ca76694b4dca7a9c53cad8627a86cad372f) (br 176 (k 6 10 0x595034ecb7ab2b4abaa8a9691cdd0f1234c92d3654a588a548d7a28b2d29ebd29e959c6a1c0e6b2f) (k 8 17 0x1872076725cc74dd0f091c26822f6532f0a71fd6f25d63a7a6e8782d6caa0a95235665e8521e58ce51e50914a91ab28597e4c52d6f9ba1e2971d4ee3e342a5233352a2b8c8d5997a64c391d4ee3eb7aeeb394b2ed6f43e6e59d6f50d4b26a86a8a95d8c4c66aaad446199ae526a94ae32d28a96c265f9d2762ce219cb4b54563a79315561e5452d9b96311fb1cd50d1319ad44e52772d4265f890cd4ee1e4753b8fa9e25290a83554f50d21291cb4a7cd65f7f08729ccd81923a5ac64b55d5448ed2e6e878a5c74cd8f847d2d244d9254cd345034129642479226069692b26db24d5552123ca3365388c742a94426062fcc78f9b296a64294cd81a3eb10a5938a9264d926a9ed44319893d84af65f75131464c33361e8f8a5d9e9e4ad8714587a4296af7674dcc39a28fb1c6190a4d99aa7316539033669e4d94fadc9e5f6b))))
(br 66 (k 5 7 0x1c72710655c0c97136c713e4b87b26d7e5596a49d8e99) (br 61 (k 4 9 0x26420d1e5397e55c9c4ca6c4cc24cd) (br 56 (k 6 13 0x34912acc9c4b91f639776314b98a4f9914a2ace393b326723e8cd4493a773f24ee51e4a2a7a9491b0916a5f93e2f425d6aa117e3c92ea561861ad479244bf18648af50630c6cafcc75593699) (br 51 (k 6 14 0x2ac73039c9d63a7a9625e061629753a86c33ec2c54d48986e30e361b1c50cfb61aec4ad4310f2f4656c96abf21e2f52e0ad8ea7618c3398ab48df60bf87a4eb507761a0697418911429db0dc699) (k 8 18 0x2a3355952d4ed314245a92a62952349314257a2065ea5ac326d620e67d92ea942519364c752dd42466a2c4d1366b24d68a9da1225cc752d842950930cd98185fa87034fd2e2c5765153110e5dc247963d344256a5885393e5aa565fc0c7f49cd912d9a8b12590252a5c2d4ee398fe4f91e43b1d864253f7d88bc0ca749c9723ec755848af4b10ab52ad4c331dc60f2c712aa9245369904daf52d364739389b20c2f4e5abb0d434b85ab8cab0351a69e68afec381829b16419f6a1b0d2926d095d8c32528fc2494b16b3c9d8e2d4b121e96a968185aafe4e50d2b63b0cfb2064ba4e63aac2ad4a4898663b8c4258e48a6d325d)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x2101004000000000000000000000000000, 0xc640a480000000000000000000000000) :=
(br 97
(br 131
(br 99 (k 7 17 0x11330f2b28aa0a7b2745c93cdc89a4225cab93a4645c8bcdc90b4c52a6b2347e3c69a4630f2b45d3763d3e5f1566f1335462675ab21576793dfc25ca394a8228e6a25291a8d1728a8bc4c5ea472147dbc565459e8aca4ea52d493af64250c56ca59b5f2429a94148535a2a4eb2829b196a58952b32b8a82516536729aa2ae32128b3596893a8b7524ea2cb551306922428ba94996c96325b132c660c9d7b2f) (k 8 17 0x2fc08faba05493669eaf97f2126ad11294d537a7830a4cd95fc5c17e9e315350c548d951e2b57ebd12734a5e49ca3968a5264ee49a5212d4cc8ba6a945cd42968a52249da4ca428d3d96926b125b35908246aa6294a51d2f9ac842fcc5555af63d6f53d2f9aa43271215fc6d7a14666a4228cbd5f94ea513b2f64e25f1996a5290cd5a2eb2de3669e978a746cb7688eb29d7a46c8b4be2e242eb22d3ee31276296a17d2f12ebf5e85faf5579a8bd9587346c53aaaa36883a98aa314f4ee6a62a8b3326a949325e89aa56755e545194c551c9d3ecb))
(br 135
(br 101 (k 8 20 0x729c4d901a5ca68cbd234aeb2536322ce1249d2ba2a62991499da9a6c81e4691c4c14e91248879574d92454262a7c6d16a5bb942454e5bb44ea5c498922a298b4d0c5a6ced0249c971ca369021e46b4f869465a2a71b251a84b509f24c814e9a25aafc2853e68adc464f22dcd6b34ccd429cb528cb77294d674992c921279219a8e52fe5649cbf3189926a66a7a95b05891825fa134d09728dca95cbd3e1ca3aab4bf2dda25349946d6729081a8d2e3f84c8faa34f8c551d4e13f271365089f40d2b51a5ca79789aa44b5908ad2448dad57ebd0a740a56368a72756649c29f3560aaaa75e8bd5f89d2d56eb1) (k 8 15 0x29c932523666ab31466095abd16e5e95a295298da5f211b2d117a689211369eaf4e53451e2f4e22124ca52bd11e4fa4c47a854624ca1132bd5697b1494e8b5336c672c5c9d92650a7cd1142b35b8b5252e52534560bec28d426097ab09b2c71422948d6c9315e8bd274a136532132bd364e248ca54bd314a468a644792e718d849ac49d2d4c7132a71625b0996391646a8443845a3d622eaf5822cc8b27ca1132bd56b8c4c93e4bace15552e6a4c69aa29599ea657e2c4bd27aa29ca4ea654e27a98d9caca762f49b98cdd1e0a559692c4af24c9cb4d2f55a132accf5652d426d425651e5fc8f598c5a3ca1a7cd44ad4f2ce6a5acc58303))
(br 139 (br 113 (k 6 12 0x8ca8284a52b718256a2666949978b72b642c722c23c7f1ca4e98f2f5d5612fd6e5693b2f5832712f5b91e252b1484cd4b8a3a64a516252974711b23b966b72b57f1b) (br 125 (k 6 13 0x2b4c150c28b2f4ed433a4ad90d5c23d3b90976afd8c3068ad313a0f2974ed1e5393b1dca134d6e5684f97b7512e53abf632527934c25d7a9db9450a771d749832713e609763055769d2c5b982c7) (k 8 22 0x2fc5fa26a789f0ff4f5beae2b6c2b70a7ade9a9929229ebfcd533509269b8d68990695856add7ee90935397589b0453c7f53906594c55fc6c316bd8b1b19ca4e8f29757d4b4789752c9953884d154b9bafe29d37b998b29d37b3963424792744ea12995f825c871e51e5fd3d7317f674dce214ab2a8a72d355a0abcd4aaa93274c5214b853a5abe25e6e8f1acabafe9784869eafa6697a5d1e9b13eb30505472952f4fb1aea245097289f6999aa712126f3549d1e49d09bf8794265ebf7498b14d5b0e9a7a6e9b2cc23ab531742c7afa16a90a3bab52afc4869e264ab52cbf97afe9b926a3a9e3611f4f59d3731c9a926a72cd8303))) (br 99 (k 8 15 0x99474bd1294cefe26f1d4a521b78e33ad3e4741fd32348eb3511e3faf472ca583570a4a95653955a10ead4c94623c295939bc4d335b850a062657aad165396fe3ecebb39033aeaec14f8aca9294ab4a393e2e90e5ba644a55aa323a94a26c1b7d3431ea3bed33479471beae5fdd628c4ddf694a9234aae6f3aedf43165242a5a6a829497a296bd4a58221ca5d5d434cd7c27aada277f63d1e21d293f93e099abcd51d4a443a2651af58327157918bd14e993048fb3829ec6aba8a84a64ad306562c64a696a5129a5ad43ca9c5ec8c6f0e52e8f243a645296a515274cadc2853229d7ac112d52a824c97aad719354a49ec8c94ae29aa42e31425ed0dd72f) (br 95 (k 8 16 0x23298c0c869a2684b28df8f2c45e94ea5818ad434d140da671c6c699c6b72568da1a4345ec752975852dfca346d3181ba48e99a4d5414e95a5897a23a58e544e96a3fb4e990875f4a4bd1325ea52a3b593b146bd0f2d917a58b2c2a29dcd54a569452d4ad295322ee439329dcd49ac3545588b0aa3354ed5f5e955294a8cd545a0c0c2b692265b2d3748bd141bead66aca752c0cd117a589378ec3637271a25ea56484bd4b84e97b35555452d47551898c352134636524a8a125aca5a2cac20682b58935e84beaca7529631b0a7a69625e94f9ac844b54abe853a5aa2a04a5a0962504a55e95552458cea19d3c749337313d51549b9e4d519ac9e062b42652d294bd93cd45ec844c896a765ea946551b4468c534ce4ebb83b24e6bb3b16bfa6f037590d2f4eb4ac1fe1a90c6dc72f) (br 147 (br 79 (k 6 12 0xa12f4529323f99a6097ae92b499af61fc8e7d9569189e274cd2d8992acbd81b2c7d9972f11e4194e8983b9432f3a5f63349d2653b2529da5d962cdd6b7) (k 8 16 0x32c43ba51b6fc5ee37472d6334a32b4e93040fbf96b5fd0e7f0cb9aad61fe46258fc32d325195ab5851982bd60dd38f0a390274a36b5a46cb3eceb3f95948c7f5f04f68a1a72a5a508659a24f38d7a32d1b318e932d6614c6b2cccb10e8dcdca39577f81a3c2fe43c0dd218ae95195a0d303285826f156b5a46d18ab46d3648ca62f5a31aece53efe60c872f4cd35250ace992b4c1b990d30e4b91e25d57355ac47d1c2ad2223d2e51a043950d4b92c9a98b23658e54344790951982bd7d8e52f44f1326597b8f1ddc72f1c62cc773447322d1e1168fbf887116991338f3f9294346c99660b4415b29265a765b948ba789dc34132cb4ec9e3bb945198265b44265ca688eee33ae5eb7)) (k 6 12 0x15721a555a20cdab962774b53b72b4ce308f86a6aa7bac5bd2d294b12892134652438e525eae12ee5434999cc2429ad5d2e3bd8cd108d265ca869a31b65931719434ddd72f)))))))
(br 91
(br 117
(br 99 (k 8 20 0x285570a126f6756d6f38cb3a68e3a1890dfe0e2ff079394349f1e7f2ae0ea2553243d5d434a486ab34d4f4536b36f9b890e3e0e8f0ac99b3714196b025ec4ce3a685eccd5d226b55048ca52aca660e2a69ecb4b69651ca8549132458febda182cc4c90ea1a3e3a9aa5a8ca533713d4cd139b937b3ab6a1967871c647c8c4ca66d32aac39666987c84a824c97c89a46399a6ada86599beaf3f0d38986f71a0e41e4ea3a7c13234c4c8549d2da082a6af41464a12832d5292d49d7a949334269238c99c8d199aa432f) (br 151 (k 6 13 0x2fce317e60aa49693e2653d2d5314267e4b71ebd909b88b5266cebd12a4f92343d7b352764b53553d6750e6721) (br 131 (k 7 13 0x5b2fc5894aa90c5466763b926294bf27e5b351d22949599874cd5294f64e4f529898e34a494c4e5a0fe5fcf52d8daf42f91e9faa61fcbf27c8f13f875e447d746cd3d16143292945298abd17b353095d5254f284d9378d32eca54b4931625d94b491525097651af54f21) (br 135 (k 6 15 0x5faa49e95d5265298a4eb3026536e9146a72cd9160c59afe524f4e950d3f9893d4c54391a4ebd2629b91e5f966a1cd417a4c5356ca4e9b2ccbf458409464294254af4bb334bf24d4f21) (k 8 18 0x8c97f909214d61a4a51921ae325296ccf76252b326ce3cb90d467164750d486ce525294669e596274d133b3ab61acb329dc71b17a2f63a94ba4535a6509b25f97694a922ae459b33f1954ed4d8ca63454b66a2328e862d35352c47e4250e4f49eba652254d3364a54ccfc56a6a25a3c8ca536f17b5969a74afd661829da86266ae99c75310609b34d9f93299c8c99aceba99b1b4b61a25a9ed35433a5694cd510ee26549425294a85ac75294267a5356150e262b53d585d33f21a44d1b3a5299fe3c749476f04ff472374933425559ea268dd3c86a3a34ca38dac274afd7b3717a1a5414a427b4f2273f2fc9f4592e549822fd6abd10d4c97ad91326c97aa12825aa673b74853da660cd49aaf4316524397b4913f53ab89ecfc96a7abd27a96d245e9628ec363727)))))
(br 105
(br 102 (k 7 14 0x41c46849ceea795a95235d22548d4488d3961341069aea7a2aec4a0ea6b45172ceca2cc85a28ad624a2a7ae927b1b535ca10a3aa544a8eae95345daaca41c449ba449a5b755ad6146d2a2ae86ac295428956084a9268127c5d2cc4aa66d14855b1d045a29755854d0843a93a35516aa1dc694b4932531f41dcab1) (k 8 16 0x46d579ba9e65cfcc708dcde7e4a643171c683953292909b317242519b24f2ae6c9be9e1663056b32d8e32cef7f09e68cee8ed3d1e524d9484c79f9652f4cb365215fc9c4fe6e55e2e32ce91170729ea9d5e4f4527eab9f69b8e932d1b55cfb93cec4fd3749e36a6cc48b883ac6c1aaf171624e9bc6389e3fa648b3467e3ed1e21b274dd17a790732d7e2f49fa9e83a4e8ba148ba7ea78eb6522e214bd9fd542648b2af175767e1431743521a7d145552149d29282aaaa32d4dc8bd16af1f39c4c21555516261455665253e828e97b574a8852557e7486897a51a8aabd3c9b98e7f166a298e8f28abf439131525097a952fce90fea797e872a868c4ce929e47a1c8e97abf09521e6ec715746e525e84fd4e3b27068c4d591e6ae74c7cbe4a4aa9caa2cdc3966ec713e639cb27145899d28dc7ce709))
(br 113 (br 82 (k 7 15 0x49d13549fcb516a39c6c97a0e93a36a325e9f9314750a27e83c9d5151509a489520f1313f8b9332f508a6a3ad110e89947093ee5ac713f4c9138b896c9d1d44da2d918e16b1b1291a441aa4d99395727e9e7f19b48d0d93a5ac79787f31e2610d89a6293a362798f2f53c9f5192abd2c45a8b4aa486ad6365192ebf) (k 8 17 0x1f691d5ccb41d3722e8d8df6f0e68da0e8f0a7264fb5e98268898aa4d9274c15162e3451763cbc2ae908fea9304a35e9b22aca3688bd658cba9d3c43636bf1464b88bcbc8f63868c9ca325c50532948995eb1ce631c5e982639a27334c4c31cc19f9462431b25ca331d0f1d12f41d6a4e9822a71307d8748c93a62a2cbc988e69f13f91a3c4fbed8e16b2f53c5e96640cc46cc7636254b332cd9102c74b83052198a8a63cbd4f51a6c54893a7ea6ca4509269925a3b9431d6389fa4e51a9a8dca51d688e5524d147444e7ec76584e92aa49a57f09)) (br 125 (k 7 13 0x1314744bd7a8ea3e87c244bd45aba1e8710d27e8a8490f27d7aa51268ba1e4863e96b343f97a47a2e3361e17f4d9665da3c8499a4ddbc28e3a938bb898b32ed915291766c7eae0cd2fac76f26c8f27c90c5c66c3e9a26d82c70bd3465e93a3a474b166831eae9396674c7c3baa74f4bd0ecb) (br 101 (br 102 (k 6 13 0x344e5126439363c9125053a6296a81090ca50d4e9126909f379ca598c2538b3a096568a34408ea31d0d5a91b1d282539668696ab1) (br 77 (k 7 13 0x2ecb52149d17a7317a86a6a970d19f93ebf2623c94d58626909099792325d335fd1e4fade12f1327d2fabb1c5a8f26c93a3952e4bc8f6393f270b5214975e8e9485ca1dd276893e49d21639630f09f89a3627cb1628bd31c6f27d4307) (br 132 (k 8 21 0x7309d224a134ca427d493465e63a1f4d0e5346527516a1cd1f2532772873118e5aeaa64f9662b49ead58e991494f4285ca3ad352d97812e7f23e5e734ec9ea5b2747cd6898b57497ebd17f1d099284ad728ea5aa3a3957a628b44e9121ca4295aa90e972a749f2ccb531d32628b5314c727cd13a8992b4852d4d1314755ea3a3709d316524a4ea20549252a497e3a9a26943e9a5ea3a4110a44942394ad21421e73729dc9f2ccc718eb54c89931c77344ea44ce92fd7a8e92c4be52ac872af69a8e954899d25da362a494a764e29aa289d314ad94b949f1525daf5493465e5f87947d8e5f13f5aaba5d96747dca47ea63b83bcfc55dfc8f5bd2709956a331f638bd6896687) (k 7 16 0x9731c13dca5ea1a3b9a2bf98e47ea67311f2ac1f61d733992e5fd8c5e90d8d8ce63c8c5a8ce2f52e831a253acc3f92e2658e31c97b18d15d863a633f49cbfa3c4a4b1909a25ed3c53d2e55c7c2652963a1a5ecbce64cc4ea64d134c4c558ab8fa9e0ceb517a869669716a2d8aa33b1cbb46d0f1d)))) (k 6 10 0x50d534cca30734588b51891a7d534fd37270d94b68227c8f63d2f9489f4bd7a4b4d289f29a468b22ebb0994865a45aaca352c4c46517a6aca266ae9a32d47e52cd))))))
(br 88
(br 101 (k 8 17 0x44d3b1327dc9ccd16a519a65d4c12b59a8d8c110ea310eb52a4690a334d0e40abe7316a51a6c625613a4ad26475ca8b531545af956912b2a08ea9195694b364e27a60a822ae6a5ea532797a9c2f4a910e51a7e4e27e260de9f4aca72d59b070754d4b59f855a447f304a91223aa65330f619d0eb5938991d4b589819d035a9328d9032729d074dafc1594c9215ea773526aaccf5454a64e4cd2720659a9d9b0f) (br 125 (k 4 5 0x304cd2ec7498253a3ed3) (br 105 (k 7 13 0x30448a8a9d99a89c5c4352944d1d226c18b932569469f0913add20b3435d666b054e8dc7c9f8de2244ca5dd625ca3939574b51f6689fbacc13354f0713b1230347dd241d3256a36515822649da3ee92b4c18e90723683cb456a373b20e8dc7c4c95abd7590747e26bf) (k 8 17 0x24ea715212a9f21ca75e89eaf56a2f58266c1c46d1f5388ca9c9987acc15a8ca9e36518a728d3b4b60e28ceb10775a3aa70a383a3a9f13e97a4f0f5e840e9f5714e59c5c2f64f2f14e24d470726a4d57a9489aa9cb375a9aa292e66c3d82e313248a36569821694896b1b3063a8991b2b54a02666b2747606969274de76c12f51f09aaff032d63daf64e8784baf63a5ac9ad8c9ac0e3ee926e9fa425986296ae9264ad5ea5a2cd638fc6c25b274dc8737860c0cbd5a9352f5332f0539d3494ecd21d294a2ca726489a52b55e97358e3f0775afc83a1ebb))))
(br 82
(k 8 20 0x2b45697651a132f49c21293a665e4bd17a694351aac28f3ec593654ca336f234ce4e25345bb9212fca3b68e528d27ac850e8294cb4a1898cc92a68ca5196693322ca325aa092d94c4d7b0720e8788f8d694a644a54699c6c4cc1cad0a9215328496ae95f9072d447d0f7495abb22d4e23674afd4329d660d222d3254c1c5091f29cbf4ca42a4ab58e23c53a531b14647afe29e36a1c7c3a5674095a8d913a390f2f0a0c6cad5fc9c970955f95a5d96a668bf2b5a2485354b57b072863d97e8fa4e17e99978932425399a7f47c6f2fe0ec755bac5a9b259896adea5a06759472f5f84656ab58d210ce54cb1d1726275c3c4ca6c63a7cab29ca6a9296a52ad18e10cad4b57ea312f3ad8e5995653d0c1a5194a50f5f94f1b08b44d1e49ceb6393e5594f075eb8c28d7606cd0c539fa3e13e87d357aad55d8efb)
(br 79
(br 94 (k 8 14 0x1d50915468a14e5084afcc72edd628ceb53c8bc4d3b719134ed277dcbc26c8714eeb6394d599767d88bc4d273ad1f69b044388744c9b27e4dcc47d93253c9c4389989cbc91a5e9f9270963899344a74257e24eabb06a32af13484bf2269dcbe3e1373149c5fc261ecb11f65a6e879660a78fa5eeb4dd760ea45a1253bac935f88eaedf68bba4132c72ac32d26919d2bb2fc45a7ee389a9e4b45c6aabe92a9ac84b5a6a49ca449c7dd631ca72276b0a39aafabf06720ed6264a79ab2c48982518c529cd963c8e4f07) (k 8 15 0x4cb2ceb0a365afc565476592d8ea6a9fb1d170a76595a09b63a3ecb2fc63bace34c91a0a74ce4e4db2cfb38c3057e5d96a63bae6a18e89bacfb38e532f19644c66c8d3508190e75215138e9d69ad1c94a6a75cbd8e1a65fab47da6ac18bd342d48eaecbf2a64694681afecb3ee3e978c9856bf8f6d38bba4234996099a1d689ca450a3e51a65356389a91aeb5d8cd14796a7642a3eeb5f84fd03350faa6a531314e8713393a769b0c134652cd659c707))
(br 76
(k 8 17 0x15b61425967dc9c93a123e93671cbce92545ac1d1714d51e124da4e8383fa46c7c1d1749c3f97c53596338cba198283cfd1f8989351c89850b2e1226dd65d978759224dcbc9e4bc4dc1d2a24546c7083cd475254979d213ce92e8de697588b1b49d11d4ed973551454a1522214954dafc25e124d8e921c4da1272a8c34cbd0f53898a6ca34752708729ca3938a32d61228e3a1fc570979791ea3a3e9389b2c5694e6cbed8e122348fac753ca74ee0e0b58992a8ea62c728c13551d83273950e4aa3aa771889a3e83a5e56b1ca3758759f6a723ce345d660cb56946c746c3e8d228d2275c1da61d224ee92d6c7c6d2f75cc5130eb8d99674c745a92b090e9255d63ae5e63a0e6597c4d483a4d9605a84a3a81554952d53575a6c408ba49893598c4a128cc6ca0af29ea3286cbd074756a16acb41e6a910969a92a539a57ebd)
(br 94 (br 99 (k 8 17 0x5d46c942752563aad1465f8bf9f90e8ca5251d194a6268fa1ecb0a98991743d36a4b04254b56089529ae55685fd05432473f17f0f65c242d69acfd4747d4d659434d5755358210aa94a5096549556cc48ea6a1a4a7424568b5286122c89b548d253dad96284a72428990e6092e4a94253a3d1f28cadabc9c14e5aa2ea9525293653622e56b8ca32626ca5234a6c8b96a9193894ad53345e2618a81cb45d50249a8f3d2ca72a8f4d84cbc4d9c68f94e504408c248943092a55aeb09128d69a08b26ca52bcad64a5162294e165295a894cd4fa5b5a960519164d92a4559426c952692326ca46263021f4c1b6ca499ababd94e5aaa5d707) (br 95 (k 7 15 0x8593a0eb525c812a41ecab54a44489a5130934296b0912e871d28384bd476b2fb4d41c4b96655ba4ad21b8f2e8419671b236a31472f2430712e55946e9a3859906245471b152ad11d4350a2a8ea1535d62ba4b68c548c1d02253070c22054e27f31154ea4a56d5aba66aeb0eb4a9524989156884a4f1b17d4665893aa4ad83b4c458a95a8a38a743c6d2f4d64e32cb528e3a8984596a28d4f1b4bdd6e3) (k 8 18 0x45c749465698253c3c438d23ea6274a423a46094634a1c2049e9f8fe0fee99e90e51a6c74a470993840a465186943c9c96926a6c265e2a46912e9b242948694a4a99e9d32729a3a523ae94d9798f12f7d9ec2434982938a6cbd2384a9e1e898538a320c591a50e48c9c949531383b2c212a32b5661d31f23ec12b41dd268facd4e1d28da9e4e1d2608958dc7d56978b2b22504ba5aaac2a49155a5c439169b28c999064988328d76a783bac3459610e48c9c49e9e3fa8d3b3accb83887484a3302b6a6221c8b484953484088543aa5293ec9c4aa422530f5195a28e0eeb2331d53b8c60a364fc5188b4cd2eeb1534ad565194f4ba7e8fc9e0e22c3ea531321d1ed3))) (br 70 (k 5 11 0x56a5f2711b699c7170c1759a2489366695a718e5344a9658eb2457707) (br 142 (k 6 11 0x46da650dc7170e953c7c47ccb428cb28ce92b4c13aa6a4a8c1255c6bf15a8b856c0cfb1594d67e44e3ecb28e86142852b4a3304609467545e9ac7) (br 154 (k 6 14 0x7593707534cb3a4988629a26396a5faa69ec1ca3152e97586397e699c70728c2e891ba8e24db2e4e8126225e5fb2ca341cc126e4e34cd120eb530460b1dd675) (br 58 (k 6 14 0x68cbe4ecb3acd3314e945c74afc2255a42946c71230720e5f92a32d1b3a6aa4bce941d1746eca72891b1ce59687599a9dc1ebb292fa2fccb526b241c8f91a8f4d) (k 8 18 0x304cb20f433a51b286748a95747d2758a3a52a72df4548fa4490a728e46391383a4c595827299a5092a4ed652320e2d4e53158e5f842cbce299b070cd42c6c849d666ab483ba418bc52d4e5426baaaa1b892286598a66976719d647c1c62afc12d4f68284cbd96518692254918ab696a56ca60ec70c7aaa1b892e9433a5171d666c1cbf0cb3ae5e51a0ec7be91f4fc758c54d99b8f1d68499b4748c38b0746d0ace95a74a472921266884e852394eb4ba8cd569d37db89171c6bf12f6595ac71d30714549d1b39509be869b3451a3674bac4a9ca9bc790791ca6ca2b4a312797862cbd296397ecb092214ad94c1c83ba6b2810c741f42bea4632d734b44250b85595550a983a2e5fb148bb96534d))))))))))))
private theorem closedC1 : ClosedState 0 238 (0x2101004000000000000000000000000000, 0xc640a400000000000000000000000000) :=
  (br 103 closedC1_1 closedC1_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x101004080000000000000000000000000, 0x20c640a400000000000000000000000000) :=
(br 139
(br 116
(br 125 (k 8 15 0x2a44d539455b287ad2908a90de8b17a7b162ab286c9ac6731522a49f589354cb4e9eaf14d9da446f490e94859da9412a40d744dd55351f57a17aaf548a92bcab1fc8d2dc4ddb5434d54a295233117a4d49f1639a9272145543578af3f9355ed6d50e96454d9246362c4994ec93364a127c25926af698bd63b0c4c5215293150455195651d51a0654691341aeb34b68939a9a650cd32a56d0c7b8a8335a5857e3c2866aa6a63576049acee4224c548a1b6a94618ea50df5478d8b72c4b8943aca862b1d) (k 7 13 0x3148324d530939cd434d9271b48c93a8ead8c522a98a93272633595a864251591acca189b98a4e26e3a2c4c72acfa8488eaccbf2dd9ad308aced09336369184a4bd506aa8ac6cc76194b46c63a2a90a36c3424cd69c1c558af2fc4c63aa096294ace3649893a2ce561b5c3152ba68c5aea2aaa84dcc5214e47d424b2a1aa55c4b14a6370f))
(br 131
(br 97 (k 8 19 0x2c49a8ca4654a4a58a18aa52f433ac4420ce8335cd129cc526c565f9214bccd2c47b1fd3455a5640e768d8b51a4bd2c4f64ad3b46c9a9ec7f3914e5d9565090234d06284ab459193153e2343c99aa129cf6350ab4891246840a34bd2254e2c4bd234588f3355088d3153e4d9245595e5388d528a5418a12aca5448c74f8c7499365f94c10695b4d1b5897e5d91a4996a1a6b14d5563154a4f9365d212818bd2d4a6a36a516b291c681cd64226a90a94f234d7e669c491837818919570333ade1352d5635dc8cbfab8b533455a6f2160cbf8d93758d2340d8e8f0bd22d1b116af2d5625fa5e99) (k 8 16 0x2ec25f652c5599c88b9aa830338c90a2aa58b13125890b215052f8184f9632140e4622b7552caaa6f218d8ab0999a89531e52a09412c656d329a2c4999aa822ae5f03a2abc50d632dd4a1cb6553457cd52f81a5615f4b254b191858abd568d8bf2dc3c9168f2965fc6cab4d9c73b14aa6a8a9ba56a08a5535293c91b2ecd340d7e4ae5f0909f29cab214b7232c50a12fd764d9c6a514a75a69020ab38d4b39b2848549a6aaaa2ab3394656218a52d3420485255a65dd54205534ada74538e52cd306b1a862422c45d23d774b58e46283234852925290a2c90a52bb8d852ce4991bb53696ac9769093b2657f3517f4107b5dac606d7))
(br 91
(br 113 (k 6 9 0x4c92ac746cb1162469a24aa5c5a9363f854ac49cafc954b83faa48e8c658ad4978d8952b72f63a9412e8ea957f09) (k 8 18 0x9da62277435fd3654caba7aecbf09fd4c9ca5f6324c2567323277435db5c7bacc48caba43434d8a1ae69b2ad53a78935f96612191aec0ec6b5dd4c3f91e21957431cc399ec485565fa2c22cb690a6c6c99a4dacdaf1b0b166829a8d4a4b16695e18d2e9b13684a2c11acd2bd36938d8d746c1169b9d93b5799a6ba374308dd0d939d8eea9cdd770f12a4c83de8a6928a5492e8d504a1cbcb15284d926971528b2d67646c4b90a4598e9b8e93128b2f1362f8a5234bd2c506475311185ea0c674325e4753b2af4f17d37a194c1565f4dca62546b3dc791163bac5076321e8ddcc8ea8a98a4cab96a46e9e98c8d5e2554d28a1dcb3a6a343888d4bcf244a9446d163b966b128a90a371d6685791654c3c2555e54d8c2a4955094348d5e49aeca19429195f1b6bbec2552111d2652a54ac44c906bd14d46a3a58b35f6d3))
(br 141 (br 76 (k 7 14 0x252a91fc8d50cd349c1fcd943d5e559665aa544a527a59e40854552252aa5c64752781a1e4d9a6bf2e25b47d556828a8b55547d949298eac45355d2fd152d6624a49b8e9432fe764752993bdc35d0f3ec84a769340c98b8d5246871936a528294a05b35ae4f2f) (br 61 (k 8 17 0x38d0334c2a4b55b4d119ba1a089b49cc34257a5052121b4d588a1574bd1caaee3e52810a9468ea2a5095e844bece33de3a2138f9487f2550317a3ae878a930aac9d37a0a72908a7a6f394252ba68c32bd095e8abd55372c33b4ac95d35218e95557472d353994d1c1bca486a6ca9a8118a69a08ea2425f9b3311c669a072717ec32bd095e8284af594bdc4a92ecb8acea73555754d9485fa54750bab58edf429b311ee97abd274257ab89394851549d62292a38e29cd547ba974d576536b) (br 56 (k 7 13 0x29aa5052aa52750eaa14aa998a9b1d093528933a8a98e91b410e32fd522ca726caf47b9c66bca45a9a26292a668e5435154690d4854d5293b49c290e4939245966452ce4d95e8752f48d152932863caf284a963a4c52742452c765285) (br 51 (k 6 11 0x3649340c52a3435cf7a19fc51c938e94a2c5ae84aa44bdc661966a59567b9af272066bb14295525797a2ccab38cfe4690338e4e50529629a685) (br 46 (k 7 14 0x12734c46a2a2a479334d98e90229652b30a93663a40a52b53145a94a93a12bd17a5f956253312951d42481b5c8e902529095ea5397548a9469291c7310ca52a6d151626198c98a727f236da1fc8ebed030fed713666a62f7a1871a06bd234b147472a3a6bca64e294bd4a58a8f) (k 8 18 0x186bd2c4426aa6ca951d2ba2c62aaaa422a5091e4358ed85290cd25cbb245361a8fe294e5549215a47f366862a4794a58b4d14a14b655884db8cf75e89b3169a94ce47ba5e6692a19ac29b2549a27287962d350d4551a21ab312f98a9290ae2a0aa459a6c435665ad0caaa1b27528af2949792b311c7274257a08a5297b5524f8517e90db43369b65156e5948952f475234549425a97b4708b5491a5052993a86a58ea14429b219a97a15425482d50a81a0842a6caf424c35e9154e52119b4d58842d94c539462a735d94855e82b2a9a94d1d7d8e9242da426c9412f529474924991d296c22a4751ae9b0d6669ef433169a334bb3667214d66a342ad275f8d759a9462aca2891a528ab72ca44bd4a84af45499a508bf52c750a53)))))) (br 76 (k 8 16 0x2ba9ea0871619ae30c8d1eda7578a7abcd73fcd46392257a6c5cd674c45fd560626d3b718e39593591c9c4a9ee09f2ce6a915897a6cb4c2f4b1576ca53cd79ac647d9316251d55606619c627ea5a6efb1a57d97e8fc0c81b8e6a14266d5b4d95619e76e352cd73dc559c63da770393a332f256918952c5c61ed4b8193134d037b8528ff3526cd37d92b26a8cb8c93a6b033dc548474d6c4aaba59abee5f571a6468d1394bda58bd4d51934dee1d4a55f8455955539475588a91457d94b5be0671cd51997d342bd31294d74a8c730cf226e59d64691af451f49158898acc57becd37b8539366bb0c142afa5a1e9fbec878ab93a76e347c5e9565a96257c0e5f43) (k 6 16 0xab4d47326c2aeb6b59fca1b1c157434d4938e91d2353f9d98a5acab938e316a83528c52ed9a84852e6a93d3d6761c0c9a936a1943338f24c4cd4ee7efb1264d841c0d56ad8cd26df6f71f6d7))))))
(br 142
(br 129
(br 101 (br 154 (k 6 11 0x119abe748fa8e4fd5152cf7aba6428d2152cf7abe2465d8754d77a7a7ea38b12f4a9abdd45c5514c89154848a66b26ccbc665322bc8b544598e69095fa915f8954ab23de3361) (k 8 18 0x16a995e5691a4d91623492257aa5190bd428a9aaa8a1d48ca656a588e449d5150d32bcad22f4b15488d6ca32031525a97a5885490abe9593d4ae8e8c9895e519a1963115479fa3e07bafa3ea91fd7b312bc8f655d0d19eb84c962a91546323e71234bcd0d19e2854d1d5f4b4a3cac6bd0d1fd98a3a56a947cbcd0d19d09bca1a7e8f855d32b48d26cc9d6d1b3435443296a5e8b558aa458c668e15347467424b2569fa3e2d44c8fa349aea92c68e5d14b97a5634451a42b52c4d911699a189fd0eda26593674596878910d484d1a1dd422d3284d8557938a1516a213268d951a585756156516b458cd642e8b13a86c9334349c2e88a38932a95a8b526445a2df425ad12f48cac4a91a25e96235b288a2a857aa4bd2850a2829ec9d6d27b5f4656b23)) (br 141 (br 61 (k 6 11 0xb32d4b10bd4289954cd15a8b1237426f1b258ada2c4bb3489e688a934f424b0951526cad4b1a3974588b51d4b11a4952e8b51d472132b5254df7d0c32bcb5a39ee93) (k 8 21 0x792aa3ad34849b2351661a243abc6d2f4bf2c4952d4fe25432ad552255a61d49546a641a923a68952d52324ca54c94c2656a265694a924508bf528b1328ea4a89ea6268aa5095a817e9ecc5555aaa47f34c8d4c9742c475b2aaa174210d54a0ba69344790d52a294954c99c2f4d749d5134c7e24ce65e47936686468a51d46d25493a86b54c9c422d4a5a52a238c62d45ed54919943ca549da964eb68d72c4990fa488f24c8b538a944ad4a499944ca55521d495468539bc930b52f52e6c957470de2392e55c9e86a30911fd5223ce329c955e99a5584c975554fb4128e9fa4f09055cad2d4f68efb5985297a4caa424ca5549124cd0c4c8ba9194b275a854aa29392ea524d7e85)) (k 8 17 0xa9127236126c8d491a6a492a2a19534d12b24e5b52c87534fe12a935491a99091d3cbf50d76619c62a4a125cb52c4c37da762455629a439fca9235325d1f62a5435da762547f49ca94c99c4b926508bd5295214a348ea91558912d4bd1269aafc46a6a93b0d32710fb47ce32e9432594ba39269a84b5f41c5bb7dcd4934c9ec9d9566397e1fc5faa48d4ca146896a53959a087b62c8b0c72b2ecab54d3ba7896d3dae4ad4b4b53554e3e156a7a57755953d50495af6b2aaa9dd44439672d31321a39350d1a8a12a2a96b49c450e562d8e33d9769da4e870bf559769dde461c865e5f55953d4727630c9743a432fb0851d3ba194bcc99c50ccf8724e2ecb33468679424f7ab92b257511a25552d5169ea0d0e9aa3)))
(br 113 (k 7 13 0xc714b49d3f4c91eb9a5b2f121578914bcaf93b2c5b93757d2f1965b96b3f68848cfc5396b695e8b892a2659d68abc17f8fc4b3a94af45e9a2cb4b6564fd694ad31276a1c9c5ea774f4be1a5d555214b590c6c1a7439ba8e9192b4850d51e3628ab746e5efb) (br 125 (br 116 (k 8 17 0x51d374ec26cb72daae36af5452128a83356ea1d4e6eb88d38fb1c97a9e454952954554d524551baf8b331cc32ec2e91aa92c5a6455475152fa1cacb69415646b51cda1e85562531d2aea26ea3a5e9def49ba76a09b49ba8f75a58a5dc5611228d2c2acac4b1aeaaca86c8a862a5c49950497a6e55e3e9da9450ca5b888f295322cf22a1a289925426ea94bc9f2cec2c8ac42b697aa47518499b0af4a196cd42ee94b1eaf2f4b0a8b2d9b94f9588dd3e4652e76b793732d3bb388dabca7af4cb4eebe2a77b2247348c5ba474fab8bd29469cec9ea9b231a72b46dee15e61d5c54cb4cb4ee5f21) (k 8 18 0x4344850d346f64faec970498f639986afaba96435ee990a0aecc74c49bab82ee46499a61fd67579b81772354d535722dae7ba8e28ed32aef79d8b35ed5359cb13363e1eea7d5d3d0d32ceaf3751c335a67bceec24b57355cabb5d470a7b0894c8557455454d94768cdcab9a73ba188328a90953abaec1d92350c9e48ceeaf10d424bd336a6f797adc29c95ccad251e524be125853d2dcb0d1d664f52f54da22aaa6cdd5150c2d5eea799b3129b2f868a7cf54b4bd2d4c42d543b0a9a98e259927a1a58998a5f6925a97a62b4de497ca6422f49569585332c4a12b4c54b5136a514734d665595e6696a8595c6c5b9514257657a9654c834850d21b737b8b72ccd129e97c850d8d94b58c86a6af79d8abd3c436372f51e4655e3ecb)) (k 7 13 0xb349c54d3b698d32a52d514549a69aa4f410d328d374f9586bac69b93554eae93a7f412a69fa570991ba46ba6ea78ab3a4bb53e572f1619d93f2f54b979914a4515d2a6d044657a5f553092a641d3e56cb14d4dc318eec9ac6a9d3c97a629bad498d061a5054749c2ee93dcccb35d5ba0d4c4a527a9ad5660a352afa49a8f4153e5658c294bd2c5525bad6431b))))
(br 145
(br 113
(k 8 16 0x24e98c3d0909b638a0c9e7e0f2af2d4c729655c9d4f21b314c89942cbca389caf45e9a29ca7f414a64e4f4871e49518693a1ab14bd324fcd1434a39299390e8f2e88d10d93ac493a1298a64ce294cd30cb50d63c90e4aa1a97a64e20b366a349919aa511a4aa42bd2d52f42c6c558e2429328d894a833d2832d06b57a9296943359389ec9eb21a290abc9ea5e90b1c8cabab5618e566868abcc72d6120d64d8b61bd5caea929127ab525a9ea6b271a31b9dc1c1a2b59a5811636d27655d64fb18f4f4c55e46c7f2d4c752890abc5064e98b1d363ec68d64b584adc509525aa4258858abc5a9f458a1c4f487a096290a464e24eaf1fc8b2d50fac85ac3c791fc8b16a46962af46c3455e8dd3d86244992a46195e90ad66229658a425aabd1b9d87921e12cb)
(br 131
(br 154 (k 8 17 0x4847916e65954abdcc4facb5d2aea88c5818c73445370eaece4576cea1c3d2111e909215358b03ac834cc79c8c7a887121e1e40ccb90d67164b5510d19093daeaa359c0b0c2aae6ae8adcb4cb40c9c89caf499aea435961db4b591f688f25da52e895d394659551a5e82a6ba8dd684fa8cbb16bad2ad4a2345a9a2a54deca5890f55c2ad3ed6acb5d53d364b5512bc96a2caca7b0327b0f61cec14f89565293a6d62b6b0a7a9bdad3228cab31662c0c62b2e9e296a32acc5c0c2a4c5d8aaecb4de82264a315eab15ecb5a92115ea3045a655ecb688aca72a1282aca5e90e749092d5d57a5d52d15516344bd5796a639a7671419ca52c517ae961c9c55c254a946aa63ad74fa2c4b74c89da3c992bca7abaa332cab16297aed6a52ca5a076d62c81c9d59a0881ace5a99d514b47727d86d7) (br 166 (k 8 18 0x4855158490a14551aea7a76a8cb44ad2f4b642cd0a4a070953cd79793e464848e247a349b3a58658e94848e94872ac098666ada6b9214b50946e9fd52329684db0c8d4bcb1d2a83c52428c9374a539d2ed4282bd4a499286126b99a292b39494794274c242a90b595b45aec6b6a12cd53cd752831cd18499ab1a9ea535ceb850a1d25032126baa52b119619af215294f30ccd58897a83091361a5a6c35e840e12bd42dd458a824c9b2545195290a34d4954d5d5e81d57a948a152c2450d4acd638a7ac6af14b092ba968eac368d941d3415b549565394f676595534bc28d4a63932ab863946dcab2a1214995e9a339063db4d35e94952d06122655d16f412ed096b92d4f53957450903092c59ae50a5a7ada206c3ac8c7395034b59a6b872ce54146676c5) (k 8 16 0x4bc848e252762a8aea35cc774d0411f279d2aba94508a24caf612426f228cb555cc76658f40e8268ce45447152423e12b69a2bcce54a629395ec6450834af42ad0529938a4a43274d8b529c3664ea1d052220672c9eb2594a8d054f2d67616b03282e5485ae272b16683360765132b561cf405bdd46a9c9ca31d0aa50e5529d440c9530d4a992c6822ce81c9cb694a62c24c37044d94959d0393e5d3b27743141266129ddc57a3350930c5064ea89a662c0cc4aa2244a5bc874de551a7a82e50bd9396ed1b290930d492ca4ab442e94a42c86532d02d499565ca81b5cc313309a089ca9296a833b075b298a5ab0c314e59cac24cc257a2766b99a950c7484bd9cb1466ad6535d)))
(br 129 (br 101 (k 8 15 0xb59391aa8cf55d425194c50d23235d3146d341325ac9d222d5ae14648916a112240916c5146489564cad586284b52a49957cd42bda20e29ccd56d24e995a8d7234af24e6954d0446454a1a691a27d9384ca8ce51fc8b2d58621c96a1b2784af4b3854a326353a8e21e32cd44521e550aa54ad42666a469d43ac649aa5ac56b8d71fc2bc8b9aa346bb16b6a9ec529f196189caeb65154b5292acb121f532526733529290c34316ca9acb64eb1) (k 8 15 0x4f5310835d9574f59c98c7d27095394b5466ba245319ea5a49e6a4d441a34a914f27979354344ed279aaba98ce6ae4c47da12a7cbe9a9913d938a93152797a142d5412b2a5265ae54519316124ae764ad3d989351af3d29e4e0f735a132b25a629319ac7ca749e5ea315757d3f28c14a23d964f5b5fd6662541534852946195652a64698c371d3f539a314d5bab921a38bd5064e8f0a6c5ae65f15721347479de9e264a5534b1276a7afe7b941ab93d93a8ca6a82aba4ec314d5494a38a32a89ee9faedae25a9eaa55129f5f315f71b)) (br 123 (k 8 18 0x424d33ec1769b2951a4ad624f8b56bac64b53593a6235d59a095d848d7345414269aa311e95884b5d4326d2b518d15d9f72f292264b572a425245ab952198826e87a2d464ca6c4853652a3c90b5e763947154d9a504b52ac58e83493441a32d4556655d4e4f1b09b4dc8fb5a4e6b99a98931564cd7d8e54f4bd54e825351584ba48d9a623d411bc9932e2fafe2391ed14da121213653643c9ccd42566525310b121c9b90aaf3b335f6b7) (br 105 (k 0 0 0x0) (br 107 (k 7 13 0x12127d9655d6eaf040c84a7a9b0d5b846a52a943596bb0a0892a92dc955893252a9a9494d4a6431b23628c8324c24eb14a55286b2cbcacd4e15272b2c7320c9328caeaf2b34c886a9c992bca9a8c5894abb2cd6a1525d9334d4a612264e52cd870f) (br 135 (k 8 20 0x4245294e9399a84adc52463a929cd350d4ae12e9136538a526a52ce45399a84d3429d665eba40e73b62d5b33566a194e8fadd1a49ccda9895cecbcc9d62139b3b2e63cad1f4f89b4ae5ea310e2dc4751eb64ecee55d5bbf94e1a33b11ab2cc6871b14347ccd4256e8d9d2bb062a2cbb2c56e5ad791145318499344b514b9a936949f64e19c3bd1c58adc2366a58a53275797957494abc992d6622f42dd7b4d4a612cb14a2869b09ba1a9d46146abb2e63cacbb26c4d946a7978b126a9491a3f9626711cafa863f98b471354c53d436ce2f687270ce2349b315466c95ea765a36c3) (k 7 15 0x2dccb25e9b96a48c6cc7090d3420cee4d98f57a78549a24fd3d964852d4fe5e9c8ab96f4f8dabc4c56d15e869a34f8d8e95d91551d3963b0c535575b9968d9410d1579774d4b65e2ed4d455d3090868895653790add2f3a54a08b2ce9b214ad1a2dd62cd0abb2d434dc90a6eabac68fadd5f3b))))))))
(br 154
(br 148 (k 7 18 0x1812f55990b0cd7a199671a6e9dc1d3f00a35ee1d2d1e4af345873b839534edc6a5c9d2b25635cc35cc61dad6338c5796b61caca5a7e95d3495ce5963567bced5338e0e5bc3c41e765156353d31959a71f1eea59a69f8af74a6e4e61e5153132e3efb) (k 8 17 0x14335d3120eb1a432711957a632b47c1ae68d0c68cad970f2de262aca8b4354e1e0914c8f26c8b5a66621732bed699346b24e549a289765a0f0f53e5693b0c5aa9a4c91e23ecb28e43a9aa3578a4ab34583a42878a294a57c7c65c3d219885f94e29c9765c3d4f4b48f155acc1c62cc5a7aaa98c858653c32d8b5af4a297765ad8b43c1c2bd636596b3dc3ca7aaa98c864f030c759d539382bda2a4a734516a41d87591873149e1e43d0748465c9e06e31866c949a285854581b0d3135c579aea2a625eb2ca595e7b0a5a2a62e92626bade4255e56544d71aecb1a52d5333109132cb52a532a4d14a1aa6b787841926acabc5791f034c63efb))
(br 157
(br 148 (k 8 20 0x9b3357e479964854954e8650daf1b4dd2b2369bc9c95c242d4bd2343ddca68a7e95a64852d661e74aae2458d3fabdfd9658ca3132c34acc4aee5e55c5eaaf555b4389335d2e66590a6bcf6364ad559c8cb4acbb0b7459766b99b5d19695a65d30f34cae861a135d15961d4d7a2bd092ad1b29451976c3688c52d5455b53d95c1c2f6ae12db3b45539383444f215499e99ac8a437b1ca97a42772725264eb34fe3695b8c295d29785babc8b25ca9878e94be3e4bd3934e12fb) (k 8 15 0x20e8fb2c3961ec338c8fbeca191b030a8c3d2747d21a29caaaa3220672c3c41d43819c7271865aa131b47d19b2a944e56a207594c90338d076191f7d886dad592dc8cad54f206c33eecab1272989594c5395c47d87de3663658688da1e86ab28fce48fcc6aa38c429d30f4ac81ae31b4667a4ad1f41c65a0ec346ce38a8f741cb2c0c90bee5abd1f63ecbb27ea293f515967dc24a898ac387a5a34461c3ce31c7038d83dd6efb34642316334d0fb1527dabea1cace340e1a27aa2ad367395498394f16b9fb8cd7152a892771c0e3627ef759d078aa3f41))
(br 160 (k 8 18 0x1eeafcad4338c4c55266a87032065b8e340e9e40ce361849cac5b986fb256e3313039887d96f0d3953f6bc6c959ae8192b2a53d2bea8c0cd78dc250716b2ac2c6d655d642f36b5cd8b55a96062ac9ba1a962aa72a5a29ce34b54a5ced638e8f030b55a5c73f2e64dbdcd78d8156e2ad73d40ab2a394a96c0cd73dc65c6e132706ec875461298aa48d50e06555595152b839af1f0d78da866191b71c54534a6cf495cbc9caba9fa56cd0a5988b9a874954e4e4ad9af7314d38d8a9ae2b6abaa4c6dae1a2c335d2b2568d9c709236a9c9e0e186849aeb48db1b7d92b26284beccd35e3f29) (br 148 (br 125 (k 6 13 0x28a96cbca2cac15e40b15d25b9963a4b732e626b9870f1ee5b94f51d2b2ccd1618bd2cd5d4ad3f9882ab5363e9e87a5f214fdaf1b0b723d2b9799616aa3aab3d4be370912fa2a624be131f) (br 113 (k 7 12 0x9949d190b1579865349b84a4ecb13251a4f392caaa8b56194a4fc95cbe624fcb696b214ad9a27e6697b9eb95715752b346125ed8f29697a7b4927ab6cfe4f1b0af334b530e4225e4fabd0930da250c93a9ea192d97d6ca1a6f7b2876b63859d21aaa7b2730d7b07) (k 8 16 0x256394b52966222cb566c6d37058e9ea1d25538dc9cd311b4dd5e93c850917aab95e294552d58e22cc7688538c761c8549149515894d9868499b536982d64268b0d76658bd54d27424d13342d586116a5314b52559b218d8c52d4698b8952c584874df6434514561a133d2366690a574d1a2d36570714923293a86e58d91b90a1216a61c84cb27e0ed70f663d6b57d574bec6499093353122d4627f0927ed70a957cc584a4e6b95f4b658988a3cf54b848b7465af1b5988493f98c6d76272b52bca39ae83c6d8627a97c24b698a8cb5cc3a98c32bb314256d2db3d196599d24e54d54eda8cd16570f))) (br 94 (k 8 16 0x12b4645da56a5996bbc3c1369932e1ee346ca8c0cfb0bb52a8e5b9214ad3d2a31b38d154650761d3c8793d436566182de7a86c3d2d47df621f655c47dd353954519394a8a333d456365342c2a9316caa6cb53d81c242729e8a55969aaaa644db2ce92de1e2970f40e1238d03908a53ecb75ac90a56a9df4d19ca90a569fb8ca898b038d85d986b2c3e2a40d2b4563f31065c3e860fb437b8cb2a6b3c1dc62fd2150d071599c90f51e7a9692d2055951ecacb28ea190fb5b3641ef60a9ee06262b0aa29c94ab5a8f0313668bde3727) (br 88 (k 7 12 0x1c6959568fa366b866a34a949c8129606a72728aa3247c5923f39466b2176e2b52b25b8acc0d1b939ae990813961e32c2fe429594d8da1ec52428d90db9c9e0612162aca9ea5a93c0e0ec31ae53d862dd9a2ab2147eb2fb) (br 166 (k 8 21 0xc5539f6849a2391ca4298b891caa2a13711ca62df44658a729a3592dc549420f790a5a838e986a334f21a549a3634c509c4895a9cd142423e1a4f9a2fb1c92d1f63cad27495321466e21a3213a50f42519aca9454afa6296e1528f2dce91d22121227cd17d8e45b90a74dc54a450a4a330746d860bf81c6ccb848b77d90968974629ca549a21ee7da3c8ca13072dce9529a43958a5b883b0d7953c7d424fb52884a95a2751ae668316428cc1ce36192140d2b46d0d7d8529f71b4b519849a2811f65e4fb87a0e8487dc2481cc63696a3299) (k 7 15 0x87b8cf73ec0f6839573d5164f034c4a29f7091458785f9c6a7c9d4381887a07756556598c3457ce5235855161a436632b256719ef1547c9ec643de56266064851f7d8a4c35077190f485ca207214251f49ce3ba90f41c818fba4c851faaa3216e4cbed0328aacaaab18992dce998a7284c3c41c27aae07270a9314fb266063160e6bc7c434e5988fb84aa296a731b466caa5)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x80101004000000000000000000000000000, 0x20c640a480000000000000000000000000) :=
(br 97
(br 113
(br 131 (k 6 14 0x113116b7ac62fa362f54e5b91363d3c2f576a7ade4a53bb196f338e6458cd4863633513638b74d4556428ca2a4866b8f99a3c2750961d76458cd4853563959484cd99a7c58d8727d76b78bb56d8f2f) (br 96 (k 6 11 0x2f4932921d4ad2c49acbd7a50926a71474d4ee26a8f9d93550846c3c7f49a5c2ec4f23c5f1fcee2649344da21fd66b72b695929474f243a26c7) (k 8 19 0x11918d431fc9b22c2c4874b88b5fc9c5e9b25fc3c898f2c70a1c3c835dab656df655a762564dc3cadb1d32176c727cbf2e895976c71f70f49cce43d2731cbf38887a3c5db1cbf3dcbc14b490d33b284794851e4c8be498fe2f4794bcb1264871fe1e235271fc9b25e672654e2c49d17aa507b5294e4e9fc24eb529ca53fa6452a4e715fc6c6c8f21f8a5274e52763dad4e6115409ca9d17e909ca4bc3f33ad63623635b64934ccfe294d109d1e446cb68118d7e59ade68a9f3b0b52657e4496668a4cd908f46d02a127d2e4748d04f4349f3965e89a9423c7f27d0252ad4d11429d11e23cee72ac5761d51d4a489a94d11f6990a13965e89ad58eb70529328eb1c872345a93a59adc9f5094d5751d2364cc557a2449d22d26ad)))
(br 125
(br 96 (k 7 13 0x72a93315150d127aca62869313c9454357189a642b266d95552cd0d166aca1e3ed3672564e58aac4588a256458d55313a9374ecd14c62a2256a1a3594ee8b1d2aa5aa8a1e4b124d7d48eca508b55169329096454ba9192324d3627c9338915469a6bd) (br 116 (br 87 (k 7 14 0x11d5545a98a2d4911fc48a5f0358853a34995e8a701cd48aa3a314b52f66b7d18a0f35714f2f9a89c468652b532234ad5e92c53543908afa874da4847a5e17d3bab9de6a11a449543d2d4cd2294d12f3bcd6061c4539228d2069399a7f72893e4d2f4f97aa5103529322649e0dd03484b55e92b2b5664bcd34fa4c2951e4195a11e432643490e4c9ac4795a4c81fb99fcee264b2294a1314b5264d34f98eb7) (k 8 17 0x3f46cee819b27f4bc49d5534e8e1fb060a70346c589b266b4cfe34c14cee6c9fede3956f1ca8ec9c939427946e5e970aa9ca8ac9c17d215569ebf87997cd4218ae524fe9b4ba3cb7a8e538ab2b69e09aa52755a8d6552cca72b44d5295a9665698c449c4448d69b478fec70e52cd2e1dc933f9a60a4cd565454b547a858eb7081a44b51fd4b16ec7c388198e675fc8f2deea2bab4a72a0c0d4b31dca28499244d9315a69f)) (br 91 (k 8 19 0x6399aa53149d0cd34c9d40ac4524d127d763949f2ce1e8d9a6932c68d8ad3c96a4e9a611e41c84479066b21d13639134bd3e59a841424d94e439264f07c508fc142493ca425aa3c9f5d85294f57524a4c6cfe08dd5c9f3fad47993849a9ea49fc9f699dc1634f5851e4195a4c8328d23cac458a8a891c40d2898aa4f21cb1468eaa10ea4490e28ad4468f2ad1212d5123f8ca1a4791951a1acb147a9458a26438f2993b85095a669d444d1250a94996386b56d132de56d4f93a1f2f4f83aa64893344792e44932a568abc4e8b6b18a394249a5c9aa74b58781124cdbd2758c861789916cd677132d12de87a7d5e27da73b) (br 86 (k 6 13 0x2868dc754d2c415e69d663aa6a62a28b18aa65692d2c4a244c899a08ea18ee553521529633918e3b94e2b291d955e2957b29) (br 141 (k 7 14 0x48c4b2951d25e4389b1fd1e48c7e2868f4acd11ad34108a51e4d91ad841e54a2952324d62a0a53391623cace6689635e4629c72a2a5aa3d024914724d2e1a25ea94935792143d2f6b94c1fc9c99a3ca4297a3d2e284d96b9749090e668a5204939788eb347914b211024994b2f4799c1e48748d5e6b9c44387f55d0f48c93588a524c9b2365e99) (br 151 (k 8 24 0x286318fe4dd344d8a0a94b14a64e52ca7dee6b3915e87852b94af2764e0d993a1ea2973346aec5a9695ab67f9aa863949d318792751a4da644789912d7d93a862949d46879344770f2a117a6c95e4ea666a27502628d44e64ea18bd728f23455e1fc72c9d43234af26d323f26a1fcd1578f2728af1ca794c899258e5409245e9353454349c7f578912f5ca3c93a15e4b93e589fc6313a25a349b4c94c1b2bd34479478bd12e6b93e5597a5aa656972974a589f81976284692f4a512c5e9744ea064e2651a4ec994d89ba934b56c53d9393a8aa594555e56ada666a2654b2ee866299c1fc792946b24d5e56c2f4f9ae12e670a5335a2334873babc6694a5eb9494a7479479c449d434b8932347f579ae0feaf43c3c93b2726c53e96c594badcd45fd8387d0d1e7b) (k 6 11 0xd326a18f35529ca3693a689e41cad12349d57942598634a56a870aad65414a64ea193669c4c2d4ee868da72966b1)))))))
(br 129 (br 141 (k 6 10 0x2b74114a91cc49ca42588d357e82b8d749c89b49cd3a09414c5325a4be8bf3a54b3912774a5f414857b552623354b2fd2f4d8a7ce49cc86be594654c4e5699394c58b4d276a0ab69092797a631d) (br 131 (k 8 15 0x4debeb69394de32a52329b921165c12eabd9cb1468921704d152a92535024c89bc854958921b8a834525e9b8a4cdd2fa2d9490a76999330c59ca665ac857a2d532a0d745297b5eb12a0ada4e5454258a69d543166bc65392b645ade56eba9c8d3abba45da1c9caaeb12eab2cbe9e55d334bcab93346aff8b2728c9835be9eaadec90aea63aff5bac8e921c99afeb132a45afcaf9d8bdab69bab29797eaf2937534e8b35) (br 116 (k 8 18 0x629a7312629c9374cd234e6be4c7124c6da4c5a62f5330a55ea9272ce58b4d08124ea5266624cd574bcd3a08a117aa4a94528c22c8da44d0673552829c8bd5049998d7415e48b142a8ea8d34e9aaec8453c8b3f8be12e5ed56919bba5a7660f174f29ea729ebf2cc58e9e5f9662974f29e972ff76ce95da69cf4eec35b15baeaf653e9658e76c3cdd1e30f5b5ed3b26eaf97b5fa77632b6a3d74a7a4653e76a3ce49dccefe1af4dd8b48cab4ee9e8f2cca711655aff2629ead8bf478509023ba5d4a9b2b66b29f4b29f3bab852d4ec597e4d9563fd3c56521a5cde5f35) (br 96 (k 6 13 0x2c5494c4466ca72d344c57b5526698c741365992e53c3caf5894f56eae5667224f0f4e4c729f57438acce4add5e97350bb4de6b2f) (k 8 20 0x9ba46c9aaf5f23498a46d30a52c6caa6c645668a4eeab270bf35ec2aa8d755547a7cd429e9b1fcc54d69a14ac557d270bba7cd67244ca2a3b272353514f2fe6b4b4ec5aa6d322ed4b31447a77271565dcd46a26429b3753e6b4b4ecbb1f89b1569dc9cc51324b26e4dae735248990a6cd66f4b24f3b13b4ba6e89aeca62965da77375cd671369d8e53f963394ab5dd3cbd91a7298a93c4cba44d4b2ce89b149dc9c52e6e55977353384d6965da77375cd6709b0ecab4ed1e26d774f18a93c4ce20fe17a7655a3ca72ec4d6f65da773714e4de5c9ba777f5cc9dc4cf72f56caea8a0999fd1e44cf6bfaaf5f18e1d4934f94e9b26250b4c4853952939ba95d4de8b19a69132fd4b28ab2a3a9b23a9dc9e5ead))))) (br 105 (k 7 17 0x142af27d4f2fc5d09c4b15ea797f470e557c8c3954598942ad15b4312e588c557ba43d8963584fd15555d8d945adc50a76328a14ee8ac10aba394e14e4e916b730576274d924cfe16f1b1fedeaf95f2f849ac57e304b74fb5c8da2a4a64291a6a26cab5ed2344d2b46c91a6a26cd953d3cbe1c4992b44d656b19359188ad1cbb48e36772568998c4cb44c75786caf68b44c3898a74cac9b46d7f07) (k 8 18 0x16954c294995093316b214bd155e89f23d269b0a52056954e8663252364a2a84af52932b728a99c644cd43accd4629394e916608c5116a53057620ea56382787947aec9d25e60a0eaf87e26ca72ed1e2fb1c898be8b2cc45a7d4215b99a4ea58b524e74a44c18dd242e293d251d8de3d130e6458fea9a9689dcc244c12863689d94ee04ca0ebf1ac9b52d2fb9891a4cccc706d31d1e3faed2649c2fe669398ee90e663cbc2fc9f458ce93adc2856ebb18e5dc1c2dd433169a86a2b1b6c96f2ad4313a60a828ecbc47b1e3a5275fa9e23cc1a5a2cb788b478be9797f1b1628e94ba7ade23c3f13c5bdbe5ebb9db5c6c8994ee5e09d266763f9b25aa045ab94535439d9265fa668b5b8394c7a59165da4cc1a9697cec97a858214d436929ca94992c52910245a842ccbfa6b66370f)))))
(br 88
(br 91 (br 113 (k 5 16 0x8dcec27269464a91e49d2d676a514a29636774749344c1673b4da3a89b04bb0a193a26d3) (br 105 (k 8 18 0xde3fa76fb41c2fe763f942154651d4e7132d2c6a6690a8a0febda8b4f1154d4fea2a6643dbd5f1f68d97c93a3a20c735dcfc9f5087b2ecfb4989908727cb649a867daa41265b3ed52c1126c6a420ee4996e669d19c9f8debb9d96f09544e8644e72bb09d1e672a1cee3ed70a2a43399d9d212abb0ec7ba189518ca9266360bba78334ecee9508d4e49f5369eb08ee830751ad2a4f8eea10aa34a25f6181aab2a86a3a9524f6509527c775dad6358f74589849aed131ed232431b83abc4f95a22c9f24c8d53955514930c1176aa5544966cd) (k 8 16 0x62acc3ba3e21f339d85a93a398d25086b2355e53a6e3649b5c498b36087b49daf1323a8988ca3cad26d9a4e54d54c87a4c43e9a2b29d9dce59cc8c585199dd0ca4a3e9d903330a5579268f9422d4b20dcb54a9031312a7296321f3b594ee394955083757c6daebb1362cd3b47c936ba26bf09da0c99c8d5f5d9264ec7b89c1c9da3a93a26136e522c4d91256aecb36682d5373b49d13294cd2cd8a484b51fd2743c2da5e3c8fe53454c6e46254a9a1a26af15e3c9362d4e5255155d93aa121e93cec87a4daefb))) (k 7 14 0x2769b47513182fb23a9dc6c7bab50704dbdcfb25d2744d824749156a3657826d561f8de1f46f3d93249abe0ed30499331b3a4ad7b837933553960ebf15a4c93e83856aac0e687609165aa9c56afe4e46d4314e559264790ec12b63a1a7072fe26e3))
(br 91
(br 113
(br 77 (k 7 16 0x272a492a568a52550a9723ab512f1ec9f5292a5a9328e87ba429f24e89cbc97c75421a6922d49949b1c3487da54b568aec4a51906f3b4c46127698942675d8c73993149dca3dc67264e542871254411246152424a844aa267ba643de3aaec656abd0b3428f2329ca508958e8b59a8a20c74ce5e853dd132d4955e8a292b2f12b1d54d321a259bdc7ba1c951a24acbd1346b049d) (br 82 (k 8 16 0x226439dc9f2048d8a13dc9521c81464d95d9ca1c519264d944d0a4fc7f2ed1b142f75a83f9772f3dd1354af43dcfe8d86cbdd1b5493b7285ebdc7344d6a1332d6766cbdd1311d424ad465399d8fe954bb445e92a21ca1cbc9544ed61572f4f6f725513ad84ba84872f444b657614259a92ab9e45ea548e97af77db1c1ed524c5394a422932a98d8a97b8558f626636a93f93349ca09ca86a3b1b3dd6a13f331fcf70b3a0c6d3a0a918c9f358f610e3daa4952051d2dcec4fa152ebf) (k 8 14 0x159b1cbc5ea533948d4326b9b10a3b9426997a97bec4857aa085547b5f91b579aceca494398a7234cd9a0898d556d94c6c4ee42939552d47b2766b16abb3989950529a286cd042b4959c9526caf45dca4aa1ec8706b39cecab2f8ab4ecbb25e51676ad8f62849d5d9ccd3130c72ee9a978485453657663cbc5d921698d94ee4f432aa9d8d1a2d3451c69226d2c6a422b4a16cc6d0f1d132a088da14a124e522fc958e9294745a27d1b5043d8b6559768dca51d1b863d044292729474820a134ca5412651d2fc961768dca49dc74aa5ad1b129235528e932639824e9a4be514d12fca0a3b3b13294a3b6b17e60c6cbb31d0f09)))
(br 125
(br 107 (k 6 11 0x5d921698a3d3e4e2653587d0c5955327d4a27d219a8af24d3b266822276524e5339145485a6242afb1949485762a7213361f4d14354e1e50d7344e4e485495bd772f1674a90f6691d90a5f1b) (br 105 (k 7 13 0xc75142a49d7b94e4997c4293aa497a9d9bc2863a9893a7f1d25493a27682a69394c54549d1b948ad344a2284ad3463a23a3ba84852248d2b49d3a8432d6cd8967f47cb2a828e9126b24d322369544c4fc857aaf0fea2844d754553521468972cca72b63acd) (br 123 (k 8 20 0xbd305414bc62a765098248cb35ec9c132c150537310b35e9831d16a2858e5d97a6288f17ca79bc9f57d37130952a6524ca3a2651d6391d5d8254d329265a22358a25f3b0cd272772347493276a0a5293c4d7aaf03fa0d5e3598193889184852d4a99daa64ee46898c68f9365988f98c89c8c50acd8e5d9132cd7a4e8509e425672693a58aa512a4e95d5350f514a0cc51a1e46922491cecaf47d4a4bd1b49e3acd) (k 8 15 0x2f45ec751f1213a63a50d7a4c92191abc8f9163f85ea0d5e358c65596713242918c65588b55e262844d31566a50751ed5e479211413157a5095ee9256de15e87d0c8e93f1354d6f35a6c1a4349e43d93689528af47e3acd18e0d22c952bd304879889d0e23c9828d2953114320d311652a6095a52952bd5792f12f5e8c649a3e871825eabca58e94355cbdac68f921abd1452ce6260af5269a8d15e44d234863ea54759abb))))
(br 105
(br 123 (k 7 15 0x3ad948517b55283450d18997e44cbfa796b2ece62fe764a5412f4824a4bd2584fca5412ac2527276b5a131d16b8485fc26765f089284838994e2ad668701d6aa95183651022ed16525154d468938ea76cd) (br 131 (k 6 14 0x99a54e92fc595154d5754a8ab7497e90b5c4e6d26ca42872a6a08bf99d1453d6d2826bd668684a8a59d218dabc5571246a8a5153fb28bba0c4c11bb2d54a9d1652cd) (k 8 17 0x23eabca5412f428674a2dab66c909d33b2ae3e2fcb32acfe0feab5ed6b358ab2849f1955527576730733d8955588ec7e765f07f6bd8f60cd61fd1627f471fd5627ea7d1e765da1c4697a17c8e9aed6474298e93bd1d971fd1f558a2d1cab47e7609fa292a8d11b1d2aabd5dabc4e90a2554d4849ca9b454685fd54a0d16521763f8ea953044a96642a363acd2ca2a4a172a8a1128d10244a75453640bae5255d28daa6820a94a9331fcc1135d28d182759a8ab089465574315739090d3e869caecc6a8a99dac72c6e52116539264291aa908d54a544ed3e5494ec112a4f8a64ecbb46ceea18e9391265594e35d141bc9f458d655ccc365167f46d32d7)))
(br 99 (k 6 12 0xa51cc9b484cd17683a4f23246b317f53c9cc7c35abd562f4a1295764fc8f23aaf27d36093b2b1ec095e9b266ab17a6caee0e93c4d0f) (br 131 (k 5 8 0x1412953530ecd91f366833315e20c3311d764cd571326723139528a194a831b) (br 95 (k 7 12 0x29a9ca2c5353945a4f131663d9fc22d5b26d662f6485335ad37134992726c60c4d5615713296a6294b4a6e76f71662cd4a49d1d2f53b53d3616652d242ccb55493a4cb653b26dae23a9b49c6c4a4932f6370f) (br 135 (k 6 11 0x669822348b6bd34991af29276bd2628a8a52f68609b20e774354e9e13ba9a8691a66a5143aca4297a673524699ca5aebb136ad856cc6364eca992a66b373346daeb3) (br 137 (k 7 13 0x4748cbd9ec41a473b0972d57a254bd60893134af669a29b15a4a88e2f4cd4da2c918cdad9164dacc74a724e4af2a4b55e9b226d195358a60aac5ea3a55c954e6ca586aa6294a2051d2968a908bd295615aaecad8afa3a3e2bd263f85aaac9f23e4993e8b1fe664e4999634ce9aa1a73971299ca9b854645493a3654a8ed85761fd6628e99aae4ed7) (k 8 15 0x49d3314e8fbdc53d4e448628d148557398a1315074f1415969eafd0d3615e418e74f246a9a6641933399dc892922d6ca508e61ad5e9b1299099a438cd485368b6b9271b04d94f574e56747e62849432869190660ad69cc7c918cbcbe8628297d0d1da7a6e7629e9b29e36282469036327e4fe5eb0a735323a930d9525613065e33494a3b214bc6527741a69351b3414a67333119b1b0e524d947e67430a1a544ab351a4850d52884a674d40c8c4bc97c85714354a3352fa09336958950caf8e8af94c6daebb24623d163d88723d568f8b1ccd27ad85e9435b4d9274cc98a4f5b26e8613147527afa865f1fe361fc524d9b095b3ba324dccc8f87e2f93e9fa473b27e9099a4dc6daeb3)))))))))
(br 113 (k 8 19 0x256c70914fb4c4daf695c9c4f97f3b1a73113652a6a4d63a8ca2606cd6d337baad8329cc7938bb27d192fe760f74da56c74ecbf4c95b5acfb44c5fa1f630548feab93bdc89b94993d91323a89d7c5f98f2723b1942cbc9d94f137271314ca9cbb2ae5f4308a9ca91989394be262b291c556d4e64e286d94a63a2874d4754aad11d5da1e48e4e364991ee4aa5f2710e90cc54e6985aecaa0afaa9087bea8f2724e94c74a4a527295f5ed274ed52a55fc6c539ee69956638ab31e5e27e49a8e9abdc4da54c698e878e8559a69b4767626c29cab31d372f4744754f6717662152c72acbb89b049793e4cca69364f92252aecb1aae8714d8c952c710ed38994f07) (br 105 (k 8 14 0x47565395153dc524d95d50a47531b29132fd2172d344ed5e4f89f4a91327cca27dca9a9ee2544253142d3413731246bb651134cb955b3910e63acea58aea9a8ac2459a3f1d49dee3ddf621a8526294a3a86a5450eb227ed6a3d5626c11f6a5a422b57f1b05320d0e21d9b2b43a8be7b9085ad29acacea597f5d2965fd35158484cd9c7d50ca13142354162d349ca9a90dd45358b6d272a6a42e52829ba7e94d9494d562707) (k 8 17 0x26caf49d097495b0307f276b9a6ce69993b49d39819271b44c3a4c14e4610aea0d0d3626d162b4136535fdd28c9831355855c4e462d66b52c938c2306a691862a7cc12589aa96e9214c12ba6ccda96ad884df53717c754d9ec198ea47542930a7a1289ba4854da325f95d56aae06c7048c4b4dcc52781c3c40dd20912bca53dc9e36b329ec2936569431ca9d94a8492a8ea2aad086a729b9d854cee3a8489cb95551b626c123a50d671ac779dc6deebb0ab818a6c0d2b45497aee120e247b15952d4a19632bd8b4d282a195290dd44e58a14a8b5f69b6d1399ba3297a5365137b2a9a90b949ca6697a5250e4254d5627070a74c9b254855d0d0312155ca1cfd0f4d953311234d98a54c4c40d239ac9c4853654a4f1d748309233dd4e9b2a5821431d44c54ab41a63b1b226c15d966fb))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x101004000000000000000000000000000, 0x820c640a480000000000000000000000000) :=
(br 97
(br 145
(br 131
(br 154 (br 107 (k 6 8 0x55c9332c5a9624c89d34d514088757caf90e8f17cef03077252cb24d4681a7c559762a92d15551529325d5515a982c7) (br 157 (k 5 10 0x9ea7c872bc55d2d545d24dc9d588a13a5515767a55d4f4393d57c0c4f95e939a2e3) (br 147 (k 6 12 0x5ecab2929e8cbd7a8432caf9e487ac96b5ed495fd7356e5e272bd4a6439d05597a9f1a24fabcb76596b2ad8e69d9c3ca52c52f627cbd266b60c299af4a7639a6e9) (br 182 (k 6 11 0x43dbd2ae57d7f55d43c3a83390bd9ca069ed74a6ccc51975a6a86a9c84b596f4cecead98a25a69dd56f55d33748ab5ae874f) (br 187 (k 6 13 0x4a58b23cb7aa2ab951999a6e93154359c908579c446aa7214dd7a1d2bd1f8e332d0e34a5b21c714dd324e5332a721545564e93343c9cc865240d0f31d7f4f6bf59) (k 8 18 0x1194a48c8bddea447498e71a9487a662bcd331eae4cc51b1ee6546caa490f4cd9643d5f5fc8f27299ba44793e57b1607590ab32d33b398a55d2d54533748afaff9d23cc39a6a8d9ca8a66e915e69a4243b16b3a91515d8ae2deabaa2e9ada667186295e4389f74c0c4855746afe9eb8c9eb1eb39f0cdaeccb5aece2ec5aca446c0cd37498a2a24dd6190e74b9a936707a4eb1499aa2e9ace545b9295388190d6fad8e9464d14a6667182ac6b24d1ed98a34394e4857b43d5e4e6ff0309381b1ce3266cb206998f67198ea9dcc87aa365ace2cb5996467163e96bb3a864cd2121eaea4299aa39d32abd9469ea3c5867aa9abebfe2c878a5a8a436750eb381)))))) (k 8 18 0x12d4f686af93950489a832d4f5a693af4a097a959815065ab11626c9824c899364cd40896ac4da5741d51e57b4ccb1225d95e53c0c48d4d7a43ca110f819c6a4a3c1a638a3cea35206af2dd160bd2b4cd478bd20541d6b2ec08f25dc0d3e2645793e5395abd0cd948a1a6d5f49c49b4d7a2b6827563842581245463cb22506275d4bccd2525ecb5a22652911a50af4b122d945195e6594e14d69af5755b52d90aa64f9ae43c5794ed395899a329cd352d139a6ac606c51274657a4c89917ab690266cf65226d43464b75884f52216a12bdb2ad45d51331682909621c5a52653931652464d11214bcc23da3c4b6fe9f18aaf0a128c8f4d8a15b9298c96f5ed095450f54e86c70bb43e265e962e32668193e50d1963b5e9a14146607492f4d118e5e936629ae81cb6caa5))
(br 107 (k 8 15 0x55d3749d5357c86a4f2f03fa329498aa3729a69f2be4fc84b31565da5ec71966085ed6e97997214081d936934ecb396ecb7284c942c12764dadc9eac28a96acb598c1264d963c3c409ca59c6c14f51d5d6318f59d53a7afe97c6cbdc9dca25e938e55dc851d9a897c9c659b31b2ee1a638c14bc519827331d3efb29aa0a6a5890e4d4a54c828c819a89972a74c52844b5464eac4b32e24c90eafa72b565829cbb439994667a51cd47293d9aa34278b5394594786d3961eb126a5aa9b1d6082ecfe37abe2ed1eb111a23d62c114f4dcbb9a962a103f9d66aa0932b515f53cee23c9e49c7f23d5f4096616a4db94794fa95d259d3749c6d0c1b29274654a5a98a5054d728c536d3c4ed628edfe3703) (br 135 (k 8 15 0x53d7a2f61a688ad2dd3ea71a22bca1345674593e8f22a13a409b248933354f853869296897acb10e0ab35454a53154f2b06751c8d17b27b392751d165985e967272345ea6d4e2f45724ccb166a73f859b051b2b459a3d0e4ac4aecebd3445691e8dacca38cb93a2d5e10ea394f2f11a4da5ead0ce5e8913354ea3b2d3e24e49e5e991495ea524cb0494a929395ead63b8c314991ecad3054e14a62a9c9f4d91e3048f2b5662ae9ea5626a9b53b069e16a990609d49953aee53d5f93cd457ac453af59703) (br 99 (k 8 19 0x14257a7a0b7d1a6a3fdbd7310e90abcee9594f370c13a61229294adce9909098a9299c86c9fc29542a493eb7a3bec23caf9bb4c28650936ad9b8874f5215b9374f54b60b8c3f9a68c898d3559205419bb0a228aa26d6a08cb3521569474d5293d2c6e99ac0ca393e5b95e23caf51da618256d1cb771c4c55d4d9b8afaa2e93054d51df6898aba9b37719153953569869a6a5a936e928ec181d3c1428f9b88fa195f09b5196f432428e91d8aba48ea52c14e5f61674cd64bd4a54189913226c1253432deafa6b39718a0c4da6474b54d49ece42f66aa096ae981c9c51e863b8a394c3b62d439ba562d44644d9451ea51363daf4a4a72ad23ac10eb4750db59a25291d3ca65c62ec9b2dd27899461fc529a249976998bba7a6cd1936c5ace8f08f3a5353f8d129536a749e072f) (br 91 (k 7 16 0x1fcaf12921cf6358af9d9372751c27d462924a65b2724cfe39428cee27b449f578e53450d27d76a3bec729a2909671b0875d95e9396f0af909a35721a729a228a4243abf277d84b5f70d29296b94d18dcbc8b1273f96a0ee4f9fc677189f434d151d1b57916cb10d54c8b9390d9792722d97131378694d2bc819a8cb459214f94d22a3bc865eeb2268d9cad3) (br 79 (k 7 14 0x4ccea439565eb2c2acc52f5964dd3c669414a4bd6591e4c95a9c982eb34c4c91e4e95a60bec4183ca65c63ad4765a2659c877da0632ca527a90aea48672608792965efb2831334e4eaf1f61f72f57a26699c737) (k 8 21 0x72a570915b21434d11773f8a74de6a51c6b29c7f636a262c0c2a34729cd181b2c62996a89a28cc6c3b97a86c4c27921434d19595123535464ee52521434e526277a5a36e318a1dc833157a22b191519aa7a7168bac32c77868cb23d2f688a35e953346365988f6990d11eb31826caf5f613a8134423c7fb292f1668f9a94a9926a4bc7f4ca1c9a94a62aac25b353154660af6065253515b2114660c3460af6e50f268d7b59d1ea794e3d886ad5825195a3ee727711e7d982b3121569828b30213dca2646c9d5a22d52145966cb1495e9a31b12f50cc132dca908c186c4c728a53147d996e5c691b2b4cd4bcc1bd8a52f48b3454627335474992f56b2c3812956a32cad90c0c81b4d5f27)))))))
(br 107 (k 6 10 0x121434c712f8685d9a6b732ce990c4c32e1a63c9c32cd98691659c6c5a9195666a2bf5753c2c6bf272bf1365a9a5052111a69ced2d59d472829dc9e3703) (br 129 (k 8 16 0xd12f4a39fca72345a94a51ca74c8a7accd45ad465d56165822cbd324bd5a25e379d535608a3ad6409d440996365289aa8c12ed6a3a6acb0a7e0dbf65d6f1fdf6539635acd165cbc5a87952c6d5e29c53cbd574fc9c21c99ab643d7ed6abb4e5af364b557a996b5052d8da76266a2d9d5715a52d449b2aa51559b09599e8408de52a9d834ce9e4f54f2ac9bb9c9c29d5749d322d5462d6a59d5513ad1f3597afc10e96a67273aa6a4ad3328e9a0bb47a6a938993228f2b4c14dd3c305363fcac4dc4e5ec7) (br 137 (k 6 11 0x3455327d0d2cce31a286a868c9532ed1b4349f38d6f2f119979477db1cbf0a12c6428685d12c812dc90acb476397ed3) (br 125 (k 8 16 0x11abd14b9aaa29f2862f6a29ab4459c3b0b540c865e0752965ed1bd8c6099579d72f2431b4ecee25ed1a9a6a15e8dcbc57ae69dd3e1a26a75cbc699d73b4f966b721b4721a4bd5f3acab3057a2132f46cc11d290a6abd075ac8de2654a9ab44b3578992b4529325eba4c126acb29d3e4eccb09728eced10b590a7cb31673519657a770d5bc9c2d535294a78b6378ff572ae8ad945b9a654ca123e869acb45356e74a8669a6a288a352b06af1d2bd9b9470fe47932c7a8e5bd0c958ba969425ea1ac115b1fcc1ab9359695e5eba64ec7) (k 7 14 0x4c6a23466a8c8b50bda8a6a8ca7d212ce25d4ba1b455f2f29c3a5434bcfe8cb1c59d735fdd21829f2d68f6588fa191926a86a436b17a6694ae92b4a9a5674d5c5456138e6a90cbd7e0c19aaccb0982a1c3432f0eba917215b83b8b72d25686a42a10fe4fa5ebd63c9c21ae322cb3242d154d6e3ad532dc715b55126d7e15f2b54c3035571c364e2dc4acd15f95e434d15bc9d971b18e256e93054393a36d3))))))
(br 123
(br 151 (k 8 18 0x2d515294528934d8c612afb2d4e37b57c4aa342d4a554ab35107166552608fb53d2b74cd46095a47c6428ed6e2b1e464e99a84dc0c8fa8c8194753151cc8c33337881a1e8e9d89b31ea3a6a872b8bb244a8d644087e2a8d68dab26f1f64850f3551cc614e4d90f6b56499cd5473d88ca1c5a8ea50a447d23695a6d26cb2ea3eecaaab8a229514ed6a8a95149a8e5466a2a48d4d5195daacc9a76a8abc998fb0a97d997339093e91828ca999bed239a91f0bb4394afb32ea69fadc24c8cd4c54936a39591f9185b936a5b2e66196478ab4dd3c4dcac9ac7e06c72c2a98a9d84c3e26a24fe7aa690d2dc48d4eb24fd37bc83e95e48d657126eaade4b25d4c1536d205222d649a9f4fb4cc9992299348479fc9b2344f4c71fe7ea9adc24285aaa7b274d5b20fb534dd3d4fd2b9489a9f48f2a6b2de632e3) (br 116 (k 6 12 0x4f64695a773508f919262953e9b2b6a7a3e9d97648452cce264ec4b97657cd5537dadc850b71fc9b919355566615eb726e264d656c70b749d354ad0e848b74d8854ecfacb16649e36bf) (br 141 (k 6 13 0x28c25287a3b2cbf2ec5f8a94a57624d973b28eaf92626d3322ca75f976ab1b2366669389ea8e96a76d9665895a45aca64217ea51f659a1ea6b71529b9666c9c723) (br 101 (k 8 18 0x5e55516f5928e9d89b5ba645cd569d8b4a1e8ec11368aab4899699d89ac35551ad7e51d8f479474ecb7a7d84556d69a95f58526152b2aaa26d6a8adad3555890a7e874249b5bec45ad359d840b62b9a8e85304ad585564249b5be9c9aa569d91e04dad5159fa6a5faac9ad7caaa6b3b136b7b5e74a38bf9d8a795a7f27e49a3cbf558874249b5b93b17eab13254adc5f91ec7a5693b0e4c21cbf27e9da969aaaed64fd262ab6b566be465291a49f9f68e4249b5be244ac8f4fd5f47d2609b556d6855948ca1243936b54d55644d274fd334249b5bdfc1353ec95a6b412d6d7595e4b5a6a5aaa509558bcab28724e8e47d6f7527a9aa7e95a662fc8f2567da1e8e24d35256879d8899cc284ad89a768726d6f5710a5d68e26ca95d435115562667da156e9d8a79f71340eca5a5594a6ab4d) (k 8 19 0x1093586a47909599f6854ec4294ea79f63ad944c8e28ca942fe764ee9ea3a6a26cbb2d54f9f95b4664653d294fe3e1469b2b66612d4f6a6a3a7686a43134fca9a432330a3ab6aca89da6ca52a6ab33a684eeae991f65f94ea949ec2b70a9519355b89b3eca72bcb32767dadc7daeeae2a45a6c33d5552923335dd95721ab748d35d88fb425330fb5b97757d39955555152d3f4ec5bac3333ed09ce8b53ed332b3091a67d95e598b33ed6e5dd5f2651cab4ecb7c493510f472bcab2cd231f6b7132b4a32e3bf9591a5895a4a9426ea26cfb29caf2cc699f6b72ec4d5a94f5594c8556a552b4a322cb3d84d86d62ea84b2a99a153b12942d94b4ab294d569ac1)))))
(br 113 (br 147 (k 7 18 0x428c72bd32246af38cbc4c95e5fa52ad12a9ea4256e5e4fc4d56a99cbdd626b2f7dadc97a6a6396e4be46c12465596e5fb2c54d23ac85798f594865ed4829caf4ccbc4bd32b70c2ad32ef21d72fc49592b32f34ad37518237a428da5ad1c5fdcc5f9acad4c858a64524845be647216e99c4848d33592490d40ef22dca5b4a336116e5fb02a09416c8d227ea0adf124bcb74eed24fe531b) (k 8 15 0x874dca713d91946819f631d0c91926a1a349b0eb2d5322d4723ac9f2d71224af2b49b3510d26ccd4a5a5b192864cd133ae5e1332f57df64bd29484a6c36364853510d48636b1cbe9e3ec86c6e8e2431b5344da362ecb5c6d5e75cbc1b28cad5333465e8dc4e7eb71825b891a6747a1996af869a6a5bd1e9e29699a64a8936264d99ac0d194ac40d3295bad2905b98299366a294a3313978264694652a65c8d4d1ac35a8e4ce5f139fb1c2a25ba332f898a88719acbe062a32f4ecb734e36bf)) (br 125 (k 8 20 0x24281a6d43234a9206749473514a9aaec5790e57c8f27c90abd7611b90a6a86d7caf7584cea6aaa4286a6a5aa6c4b92a4f9133ba945291aaf2ae8705a92e9b152a12b6a63a4a99abac2d4694d5217590ecb9788daae46d3355e5ebb1d4cba78266aba5b5397abe86bacd3a3adc2ac9f23d9626a27e1aeb5b9a657c9c4d4e957982538e930576ab9664d56e2ed2f3a4b729d9669c7c7495b4cd5f5b94391874d7c7494e9f2069a94e8fa395f48c29d1f47ab899c8c18686b0982a69d22bd1cbba78608af35875268af3088f5dadc17a66a38af538e95dc8c7494e5da7e6e4d496a569aa4e99a96e91672b54f5bd5e3ec7) (br 129 (k 8 15 0x296899624265e21c571ecab27c589471f0992a50993cbd4ecb0cb53acc26aa19ac8344c9b97abc13e992b65e25ca749c37a6b2f2ad968d926bf14e57aec8fb4c26aab54c5190f4728f236592324d4fab8cb28e9a3accb147a78fe57aad570a330556bfd4d5f24e8615691b2c55927438f82bca153a665aaa43eab2999a43fabe9a95293951074a14da6408f408d260dd4ea2b54a26d2a2c24cd656b092664cb665ec7) (br 117 (br 143 (k 6 11 0xad2c51331c93946bf1825692b14e63b04ada38a9424cb91d5c4689fd04a5695655495b4fd339aa4ee909fab4a7919564ba7663d0c688d11a2b54ce6a175a8ad294c24a8ab294b46572f) (k 8 15 0x6f1dc5053d74a9aa1cfcaf27eaf92a51a7a90a6c5a8b5505339f9414ce1a90c4c4f5139f93390c6c32e7e1415ba7669c34d114754d132ccd35ba762dd573f8d91b4ed3795afc365695652928674c2442559b3b46562864db452b2d626226b3a57512d6acd7d355f9214dc5d8b565a6f2327e9695e4f5612fd675a860a66d62acbf99c4d6f2f1964daae4f68648474a873f0e950e7f671339fd5e2615eb724c44eaea6a8644dd3239b94359d3727eb38994a56a99c4e5e242a6d1d3715784cbe56c713e2468715c30646a986659a7d96558a1d644ad9c32cee3293656ba4a30b59fcf450d4e99c852f5b8692555b16e21c7f2ded6abb2c65ab44c94e99ba459d0d5ba7668c6c68aac5a9a299cbd7e1d29f50c50687232ac4dadc5f96a99cbd8f27)) (k 5 8 0x994ce6ea3adc53521595851833fa3b1ca1a1b1f)))))))
private theorem closedC3 : ClosedState 0 238 (0x101004000000000000000000000000000, 0x20c640a480000000000000000000000000) :=
  (br 139 closedC3_1 closedC3_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x1001106000000000000000000000000000, 0x103e4009400000000000000000000000000) :=
(br 142
(br 138 (k 6 14 0x8bae35548d2d5153d47c19e93aa755585a14b6564ed2d40a3e182856e4819e85b98e60cf5615947946aa43724faa4595a51a3ea8ab9) (br 133 (k 7 15 0x5f94556541555df3315932d435fe6719091912c9aa62fe87459f93fa09271f28a728c144889304c23acaca0aaaa6c9c53887a4e5ba8c42a5d0210a328dabd1765d5491210a548d23aaf4d327cb730d1a488b734cbb2f4c35088d1cba11442f4bf1750aaad05720ea50a144b86a5b97f65515833d) (br 103 (k 7 15 0x294b90d0b025d548a95e9733d0a949f132508d548b31d54b19266505474eeb655489958914b4a98cc5c49ea6515694f5539d98fa5a664e52d5062f1f1ae5163e92c8c4e5254bd474f49ecada65e8a9bd8af2f53b32e4e1cb3d59555b6c6c5594e5993e5d8752ec9728dc16b59928aa0e1426912b291491528652fcbb2dc8f92ea516e8d54985084869a5590c46d2a54229469284b92a454aed7aef) (k 8 15 0x8caaaa1c5d251df2b3ad1b23277aaa92c3c4b856541a1943aa8bd2a52d8ccce2e4cd5352ca3d6e4e4cd3f4b5d69193959499d55258da9c5b61eab9d6959de2f45ec6c9f31c8dc9ceb53cf42fcaf63d7a438a1295121fca53a9196256d498392b24d1426116e5c94a75286ada9643a9c654a92e6ca9cab32d50450ada54a262e3054318e4f94649aa451abc4f9465495ed329ca50a754afc53af5d613d0ee611d487518935794ebd2445294ed3224b777c7ca1a322d35b4ec4fe8f2b4f453d434f57a96a7695ccc8b778a314b19146a90ab1d571529525c85b9142f5ebbe3e91852dec950a98f9665f9af195b4999ae4b8ee5ed3f63c779dbbc21d3b8f9334f5de2bdaeb78793b43c7724cbd4bc9da7aef34e36bb))))
(br 94
(br 133 (k 8 16 0x21e5de346505da96cada8f493dd44515443d3260942b512724765a49411de3e89a32e52545fb26b194b3130f4fd2f8fa6647c87a8f4f5855b2a73150e462668fd952350d4d8c9334bd1f396274514543e5ea8a2e21e8bcbd51a4a364be821776514a4ab2b8d5445454d53d3fb2afb0f98d745c5410968a5141a54b7d17eb5269ca1c8c2d0cac47e9243cef45d27151bab6ab296b314669a4aa567511a50931234d228e8515228b95454091f33d333949790b0f10254942bbb29656148fab6e52672b2ee821ca5996a5fc9cbb4669b3d) (k 8 18 0x11f2dc8fc4c2dd770f46d2723e95a3696b3c8792e75a365f9de4645bc4c54b1caf4ac51dde5495e1dd6eeb48d1b0a15b9529591f0f5d865c3c87cad2748c5d95f1b679895645b97f8f0c723cb72bd7667a73798f91949c2be7a86c6d2347d4f2f23e8da4e6782de154d594b2935514f4e597d045f9d677a5a43c632bc564a94b626a19d6b7067a396eef5d9a1564b2aa6177651c8d246a1c5050e5dcf58f08a46a5f7915e5f9de5716ebe91a611de5b97e6b1d63e939271194f63e214bb598a36593d9597f0f3bd9f3b21e72a56968a6a5aaed1c99ce498a728ca9eae90ee5538bca94551d4850b1d954d98a56e56787520d7f5743acac59672a0b963f17))
(br 160
(k 8 17 0x428ca72cf461152429cb6511f24cca2aaaa8932a35eaa42c47d7f17728aa9d0bb4ea544f4d0a7ab92250a728fa42c8932886a155522ee54e92a1131f2753d1970b5aa649e8c2594654492a0e51c92d1289b1f1853d23e658832692630c2c894c974428b32ac6b26ca713e5db94554e92a24d0b4f44d6248596e9d4c9a53919e4ae66858b8d15756063e1162fa4c4485b6247121e1b1f19ea6a2eaf2ab4924693a2e47cbe524af5b8e71a5d4616babaa254dd08ef2470b17e42d2372a733316e21d3b4e49f42d7f1f25e4ece58fa1a8da1691aec5d9464c9725790a17ea79c49a27d52216c2c7d234355544b3eca46d2b42cada9ea1a568dcbd2349ea20e520e2e7589f85afcb31cab52dc9593e72ae45799e5baed3aa509193d42b5c91a7d39b289cd9575534c352885d752a34d0b46c42d9e93accc331dca8d)
(br 166
(k 8 19 0x164354ec3bd9e44a7a85995755155513ae5093998cb17e9328616b51334ee4a7d13317f0f3ae5e8ca4e0672bc972de5ebb898a79183ea9c892742bc57b2b3e2e0ee54ab250d251985a9424c5d94628c555c8e2772bc722a287cbccf48c91a750bc4ab245d3b48c91a2e77b3c4eaaa7296b3d196499430b4c91412f899de98a66a4a46bb2930b5294450d0d97a2e529173945f95ea53bd9e4bd272267a17e9316acb2854985887cbc5465e98a671342d235d9745393a45d2343d9e9e91948d3185877a9cab2dcb5274434e58994e525debb16e91a1ecf159a4c2d4a609d426a7a538fa2dcb32fd3a1e4b31f54243c97216bf30cbb19e61ab73b19e558895d966a152982811255b9666094a294e549919494eb545235392f4cd4f4351949527143230a58ba4a93bbd9e0d787cbd275d67a274a9304a1396168d)
(br 82 (br 184 (k 7 15 0x44d1946c97c3ca713e5f90e53aae5b8bf5c8b769c7c2fe5e8da3e5151977b3c226b721c9729d765c9a661d4c5763299a92ba9795468aaad648f99e5b9de99a1e89986232a2bbd1346d0f978a8d151952555acd1c5d94e8da1e16e5cc3d9e61c8c47ccf4e6cabeaeaaeaaa16ae55663317) (br 190 (k 6 12 0xbcd157555519435b54e4a2d44869d4aaa72a8a742771f778abb3d1f15197d1e364e53146433d7f2f87843676bb8990f21e5cb3cc39189ca32cf23298c7e2e51523465552baaab5a40b1254cc61765) (br 196 (k 6 10 0x77c7d194c51b28a8da3297c3c2333b5dc4c97aa25399e17f455463e93d6429d7626295c3d9e61c8c48d194ae8aaa8931a47798a4f0b) (br 202 (k 6 11 0x4ed5d5d555545452367592f87a265fd9b3950f8f9254c53343c4ea3f1324b1ba390f918a4cbc97d15552ab31859475555d05fd566691a3e98a5f494662f65) (br 208 (k 5 11 0x45c8baa71f44d0f5655142c45d0b98aa2acd750d21a5fd4743e5f25) (br 214 (k 6 12 0x2329cd75855d4a4d5499821e76bb2fcb98f91f2ae97c6d9e44d1b4643ad1b5599f2fa390f33e46072ad2935fccc892669d2728cb3c72c7e2e4661765) (k 8 16 0x2ccc32fc8ca632f233170bf67a3f3b176699867534a2a4e5bca322a64aaaa24216bf2ccbb3b8892fd498f8bf42a748f99e19f672dd579d961664c0cee8e21e8cb3cc391839666bf1a71f2929ca32cf14ec38b8a4d5519123a4ac345859a45f9769d844aecbf8f8bf30d0a2169d90f8bd251917e61976859494eeaaa2a4ac8ec445e92c2abb39584d2391ca86a469d91343e8a10b47e1f5d25662aa9475550f92a644ed238c9194ed2baeaa22a35d9c9395261a49d2b4e6aa48c2fe3e8ca4685d9447d234bc9a47c737910b51a2d6487a4e1d42fcb78f91f46d63778bb8791946cef67d96761315f97267a268cab20ef67cc519aed950d2cabaabac38b8bcacb4526295d7617b9))))))) (k 6 12 0x3bd0b4ee331525e91a774522b554b42dd1f24e1677a773d11f3ab1aa2861c2c8d9ea841475562b133fa1e8ba7643d1f45d26214a1514cb47c49afe16b510f4551f16e5a97f0b4ee7a32e5a9d))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,false),(121,false),(133,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,false),(121,false),(133,false),(103,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,false),(121,false),(133,false),(103,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3.result
