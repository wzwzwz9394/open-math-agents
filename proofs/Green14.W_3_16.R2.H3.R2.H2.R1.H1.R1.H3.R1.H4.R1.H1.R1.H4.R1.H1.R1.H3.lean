import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x410001005000000400000000000000000000, 0x1c4008000040000000000000000000000) :=
(br 124 (k 8 17 0x451f42ad0248b0ced2ca3eaab2509b3be269785d4399a3e892c4d2f5c4cd3087d588cd4b4aab3290a72851d421d3b229da30e4a811f42a8ba9c8c23a8fab118e3cd6e668fa6920ea41123458d6da1933a3a9ea5a7e43cef4feaa556ca9090331b654ce4a29eef96a73910e320c7d899558f85656f37555132bcbaaab1f7995544dae1225e8c34f2869fa4e8daca96a64a71f5de819556364b79091b8cab44c8993653b5d0343d8e2573323ea7495763e8d743d0338d8689) (br 144 (k 8 18 0x10b4bca7c3c091add1232882a690b2bf1b40d178555682176b72c56b538a1a7e9dab71b4bd272b2a0c8d03059a2d725dc2cba87a2aac69e3ebbc3bc892e477ba48a2b645da889104c2ba8fab696b53ca79df7160415722b896dd49847daa9da236779d7852eb55a08679ae779e6b92beb32b4e49d9d2ac975179acaff852db2d3a4bcad7554d5e6a08a0c6c9dd0d234acd32c56b1f5df371594e42be69e1573bcaa6acadb41187556b8d763a9e2b22988ab6aaa5b55534cc3415acb11f5df13) (br 94 (br 154 (k 5 11 0x4094e6184a4cea4790443cadab4903190ea504cad2ae48fa36759dee9) (k 8 19 0x29ac8a8d69146c8ce46b6f25cd0451af2790f243ada5e5a92a9391e487c6d6440d8e8f9df13199acb1ab8adab48f2a6ba4898851de89a07794b44111f99a5a87e4496a1fa9acad212f44ea6819df79266a223289d4c89c0e7246451ae559a68552151b74e94696b249d134dd3f536f2565a5466661374af4ad8d66dab49034fe7296f14137ace05b15c77a5371a2675946cbc88b516374bb5276a0a5e93b82b6861246d227e87a3693ad21dde8c350579c0820a154126579a88873a4d8aa279082c8af261244aa6c44518481a2c74a9c1ab22248c299d28899e685ad7916a4290eab90a777de65b552b251a5e12f606aaac89914ea4112e5415e66e206c725a9dad65e4b9a0bbe26322991734129d4f8f96b61c20852a89734f2264cd065647d133ac53bbd1b43dd375)) (br 154 (k 7 12 0x618948f9665ca33750823d19e6392d694255c987670b7208225a56d595674e6325052d4e572b11de81cbcb4a6ea1a568c96756d4f1e697a37374aeea40c7a3ae5b4b2829caa25a5894e492d95515c7520890b47c9298648da5814e5718cb3424e75c2d6649da542d3e49ddee9) (br 64 (k 7 14 0xc334cd70eb38d6e8f88dbcd136b8bb334e9878b71e6d70f374a330fbd8d743d1fb8889b5d0f38d1f1ae71b36ceb30cd2ec896b94f2b089adc8fdc52b7191347daec7089b0ccd2edae55a5e24a8cb0d433b58e38d1987c0c22d1b43c5353b9294ebb27eab91996a1ec75b8fa6989d8fad287a2aaec53b4d62ef) (k 8 18 0xcd06929a796689921d3fac854de693ad2a0c95197488ccfd4f47caf898b730d0b27ef338ccfb3acc1a6f330c9f6ba3e322c0a374d5a54167cac71a1e6b9da28cd367b1c22d1b519a95e5195a54166ab271a270327e87a5a24ee959d9eef1a675a3253d0f47c4b712a8a333f59859bcc9f98c7748d1b3ad2f47c76a66cf0b9335e671a7e561a6c353d0f186e36393f4bd191db1338e0611461157664653a56d5ba647d25a95a9d6b7782dccf3c85d195322e50a33ce34cd6b34acc97a3e5399e3cced38d3f2b0d34659e97a1f0313253ad6ef0edc491))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x408001004080000000000000000000000000, 0x131c4109400400000000000000000000000) :=
(br 101
(br 104
(br 97 (k 6 10 0x1658c9f25d16620cba32a64488915395e75146599f43e55e4c92e4d94653a2411699519668d0634855e469164d92e45546a1) (k 8 19 0x2ea441ba64750f9488a34cacc1423728cba9d88a28a4e25ca73aad41f676bb0ba288ea2fd324b04a94259a7c6f2e88a288b52eca7284ea2eca925c9529d1a551223f82ea4499598b31bd5229ca35a9765f0459d4bf29d6a27a6da4230a2a915984b4ec5f5d9a454946265665397e5d9ccb728e9394e5b9434d5232dc489744ca465b8949b8ce5e224b5286ea26a91cbc6fb38388b67d8669bcbeb22b2bc9529c9f291224224ba99099494baa10d2228a22ead67a46c8fa639d1f244dd4348ea249127cd85391163fa652a09f549125d2d4a1254519085ba547f1ec8b1f48927caca848ca4445545b0a362264aa96d82b94e9918c449229f51abc908349f2951f4892424ba844aa655e518af1bc2e9ec9954834932955393508e5d36d7e11d194c4579caa12656e9b))
(br 90 (br 97 (k 5 9 0x2c51918c93a33030bb214a48c9129486b174a34cb94244c62449922632f913749d327ca42b3) (br 107 (k 6 14 0xbb548a934cf450d165794e41942b71427b4643ea24458f65794e44946510b348d0d40c6e16f3d2a3192267e2ae3dcf489aa96794a643947722d0d4c9d4112af4a9034354e50946419031ed32b1) (k 8 16 0x3e962a94a4712dc1ecb1548e240c81c65350992c55238d8d223705fbe4b11627d548a92088b4fcbb8c96f3b2329484651653a45623a96e39533271122c552598e20ba378bf4c962a9464712060ed2e319265d9fd274892c3895229d62124613e449d165d96349d4eb11f2754895450966388b11d426516498995994e371623a98c4c8b27c9123b9c7552ed225f0e22c5529385f3e53b131285219e8728a962a92867f2069f963191ca90c9d226916212ab1548e21673f6048b0b33387729d16225ca8daa45998c711263952ebb9fc2646372917270eebb4896e731f28c875449274648ca4e5b8edbf077b11124ce8c8c877873ec25cd8a326bb166ca212a59a6459a43790c69f967390c69fc6686194893e84cb8c774f49fc64819b6264a172a1a909f3791431baaa94beeb2af))) (br 84 (br 125 (k 7 15 0x97d0d5b495290af5468acaa6ab29655892136e2aaad845886b1f5254a589214cab9e143dd21b0ae653162a29152c66ab88afb3966254b17c92990a06770674ab55255652e9356156555712389212bd0342858cd50392a24929765892919cbb24a8dacd0350d5e45555084852c499495af3d) (br 153 (k 7 13 0x9b3843ce6a86a069921a72a527b11b51ec64946746c8b155152da6ea6ac4a896246c4ca44732694346c734ee7e5854d46c531deaa948651dcfab328e9b93751e7e35c9551ea24de36bb25ea59592c4db4bdaeb7) (br 146 (k 7 15 0x4f545126263632cc93a5a367986f24cb7a18db2c54b91cfca1a9691a8e61c6f17e58a2db7672863e9224bc8f8d2db3dd5e5f8d75bb9458c2f2cea2a1a8e8f91b50d4b9e8709b6ca2376946563350bf4fe3691a8658c34a8ab636ca32fc2ab1a12ac70e4f4bf4c63e4f5652c4d303) (k 8 18 0x9fad2c0a52852366d0b12fe7ec0a534528a4527aa88abcfe8a94a548fa1a8188b5509527e654a67a7b946e50bfa19e691c541944db08daa690a2bc8a3e8919e6af13cb12fca346d32264731f42652a97a42318f646abcbf2dc4caaa2aa9ab1bc82654d9ea1a8ce5ca292ac29cb811234c9f23491a5b9665fcfc23434a547d6b6c2a698d29e68545792ce86ada3691d845b95e5fa14254b1579433cdca8da64b289e9ac8d28cbf72885aad354bdf93d2c56547d1505fcfc5fb9521a1a361be0691de76250d7340d1b48c4fd21a1ae68da062c64779d18919518da973d236a5cdd0d4672aa7)))) (k 8 20 0xdb27d2906750d129ca53251f20c6f94352951b0c22c6b57a9c81a1a7ba428aa664352992aec53adc1f46930ca61a67ab313e0eaa71f44e66a46a86fb1f259b0d15207254889126ca13085398692a44a127cce207253688a8ea91154b72349b3983e9f692a449f284fe5549ccd44d52286c94464f90747c9b52275455160a73aa8a329195a64a631f244a4b8111292d55294554626e8b4fd1b1224fbec81a6a86a53255dac42bd3329a7a718579243515e45a53394cd624f43bb0a9e85d44a72b17da5428cf72555e5396e28cb7598b33e50346cf71f24a93eaf1228a92a8b2528aa8d6299))))
(br 121
(br 97
(k 6 12 0x2333749c434b322d4a5a97285067599f24b852a451625c8b1c5275a99a26e9b25d7651a8459ace52dc68d94e5d8b327d437dabc5f97703)
(br 152
(k 8 13 0xf919a81967651945b97ea9152952771517226ca3578a92e6f2a70b2cfd522a60650d4d868a99a8948d2a9335cb250a9254912657e6693b40d1f2fd765cccc14b5912e9922aa92e66a254754d4b2a6aa910a4c922cd2e5f212aaf334b32eca92e61a5d5554549b4f4c0b8e42fb14a4c936539794a55251892a444394ea333a4ca4aa9598b328c8d136a131292aa5764ed1f1465da8454976691cc9b5b892a5c912a572d1)
(br 141
(k 6 11 0x1330d14d8a72fc68bed6ea8a6b3d26a9fa669cc341533f394db498a73ed422cca936d5f251362cb554954d54957594b2ae650e5d6e24d632d27cd55215866b371873457e5553d52d4d9ba673b)
(br 75 (k 8 15 0x20c4196c7b38d7b10a4ed7b2ee3e0f71f50d0671ad447d3738d6a8b26c45936a71c636c9b5f91f5b8bf26d766353d5c85b9d48d266f22d4bb2fcdb23eb7cab4438ca75092622d5b2ee3e2fca781a773315226d6756d7e538b9718a124cb1a7f574ee6e4ecaf8c89e90e2ddecbf56d3b8fbb458c4b2bc5b2deb64d89b5d8e36dc949a8e23f952a889326d6e5384dadd9a1a27919c4322d72284a94ed1f5897721c9b5d95b0e62baa73b47c45d0d5efb) (br 53 (k 8 17 0x7ba6d3b136b110ea133466adc5b926bf2e42866e4a63e2dc852329340c8fa86f249dc626aa1a1a8caccbca331f16e7bafce3d890323ea1cec5092681b6c5b9ef5b2ef46b51624356e5c93727693c7ce35ae1c5b8e556c8b52cdb4989b1ca91508bb1ec93b6d5b8f8a1d9d9749e072513e4c9364dc4dbdc3b5996e21c7f1ec8cd2c7356d6a2a27b936a91e5722e42e6dab524f8319515458a526d4613f9b83ba2c9bb3925465eeb313b9f8f2b94885fa873b285035dbb43b9362ed4b26d3b2850e2fd1913f2850e33d0d1fab91f20d4338c9b136b99394314a5cc7ca15bb445896e10392aab6750d37466963d96328c5ba3273ad88528c8b4da9c4d9165896e24d9715d3755ca72dd6a16e5ca6d9a47d76fb) (br 42 (br 196 (k 7 15 0xe50a736aa40eeb329cb75497e85039769f4294f75797e29576890b729ce54488929d528d1765fa4429d2224ab3548a926d6e234b32dc9b5db442bca92dcbb7da4a53a842a5263dd5e104f7508a781ad4929f6cd) (br 207 (k 7 15 0x5f966a946450d5e455425d539494858fa076715ca19067197e2ed4b54d1f4fca5c8ece0e3459f767d3b6e1428ad456d25f19bba1c2bcca2ec732beda27a2ab73dc495665bc9c579625ba96ad8b77d8f6a7) (br 229 (k 7 15 0x1f6a9334539625d96ea114e3eca7aba4c50df68692992a32af1f250e3294a733b28a9e9294673a2493b56e7292c7c9394f0305bb6d3b2ec7b5a8a12c471ad4c22c450926b53e83de4a9160c651ed168a82ed3650d7ea914a57ad5da14a5a952b3136bf1665f93b28536bb2dda256d3b4bd437d8b72154f73) (k 8 17 0xa93e5290e3928e35a94e50d2f7dabc53a4a2cebba1cb73dca757a4c549225796a53935434895e4a97d8a9394912d5a3572b6aaac29e8bab44b59b90d3e5357d8ed3ee873b2b27ca52564594a519ce849942b5614b6cd5459c959464f9ba92992c7c2ee3eada8659d7e1ed4f031792e351145291a55228633abc59ace4d8eeabaa497942bb152b77d9232dca116e6dbed622bc913ed4a3953540d4e14e21cf729c7716d664dd4326cfb5d96e2949b5faa5da12258952529a43129c33d5c419165b94e5da8419d0e2a54a3ea4c43a4e53c0c49cf7598b77d9c653abd6a27abc9da91294a91428194eb5136bf2762b9362a4b52549b43aec5d936b76889ca53252be86a869abed9b73)))) (br 185 (k 8 18 0xdb2344dcf7548f7468af49cfe22d6eb31a2768b72c4e53366e335667707b2e48754a863f96ebf2966dab6e3053214a92dd162076349e96ada9c19ca71fcb750d5eb1aee9dbecbeab25b8a32bcf77691628da29294e7da6c548bb299423d936488a5b36c5c9450a6c49a6a7b4c872a6cc21525c963253e8b92dc58c951623e7197f25c38bb22a266f23dd2792acc81afce35a89ba32b350d1f176bf38c9b768910b543aa4a52e49b68897ddc4dd9c4dd5c5713b54a86318fe6726a4da865b676b77d88b3ecb726d4e292325c9520af3719c57916b759c9fa6e5fbdd27928bf17eb5c38af26c7d1665d972579365ba2ef24dc57adc489dc59d0d4fd665fbdd277684b17d3b14a50adc9b49da2162770fe45addf63f) (k 8 18 0x776654a3997257adca8a7e72916428adc7caf338af6749cf70e357a3e818912bc9b2edda2bd253e925458a312254936bf2dcb916ebb6893738d6a2dc3c95f210ee9ba3edb4bc5ba86cd7d8bb26c6896a26dda434f9396f24ddf75907f459437dab63ed77834ec4fe6e71a8638e4a3e4af7dd2c549167d9a24dce35ab6c5d95e9da072f1f62d66e86c84465664653b4dbdc8690d4292650e0656cbb8fa76bf24a5a87919caf7db345236cf93dd21099428ca52aa45fb9457a765fa06b516ebb16a7db34495525094a688bb2bdf6286fb668e32fd035a8fc2789))))))))
(br 91
(br 125 (k 8 18 0x992d4a9294669523e50d4845ce3697a86a93350e5c897a4aa9335ae06d1549e5d9eecd4da4c4996650ca1a9b6514a0db69173449b36cb31c89b35ca8a536dc089b21cb9077439aeb510e5caa4f68a94ea11766b93654d0635cbb26e862ff770a99423caa4b52ec43439dcd745c3ba6d2621c428ef632ff7726d675738aa6a721164d6c69cf168658cf7d79432a6da54d432ceae50e2b3b1365d92f45ee6cf865d374a9ae5c9128b1169b2ee862763dd0d2f33e2ae45d0d174bd4d061128baa4a9a2e9522d26af06b20ea654c77499664ce7236e4b1f) (br 109 (k 7 18 0x4bd2555c28d6a3b67a48ca6308de4595b286668b9234ce624ce4a4ed338cb5c22ca915b4a5315292e549ccd7b98c612e549cd53b1946286673703450e3f92aa15489ea665c94a30a1a8b905251949b428ee7299ab311629a66598a94f525428b610eb522ceebf1512cd999980d6af1ce4659946d1173688df5352c1cc8752ee659946edab891a6659aa4a32864b1f) (k 8 14 0x5b29d4b15e9b22cc70b94c94b22c9b9291f26ca14e52555da233454a4c4d8f6a12871f2728acee66b30631cd2e2153b668669626348d5e2427ca146b8d653a846bd3735d425398caf51826d0a53a8c772bd160614cc46a9d25669429b498468d74c92a2fd0e21e7621d213dcd150926a909b89a58aa47b9d9268b0872950a50a8c49a76cd59c6c4ed5728d4bada4699b1623286916999f2d7496e6276298bc5095e470cd294a9579426b12a459f2d7a19752bc8b14649c6ca99dd339b89db4557655254ce3ebb)))
(br 81
(br 141 (k 7 17 0x35d3710e66922495aec29434dccd2467a449a2359864d8b50c6c32a54e71a84929da2354e4892a13da99f286aa532528a535ca738d6a668a7618a55fa1486aa614e8b18e424a479598a7689b67cabc6197e6d9c693) (br 146 (k 7 14 0xb338d0330c47e6659d1f35e464d5c62fcd729c30ea257b1d7755e074b24671aae4988b81e6c35e06719ec2d28cdf49315e45922a511657bb606a38af24d037193916653aa4d791d6c7195e9b23e6b9524d8329a2e3284d726d5e6392946566db126819eebb) (br 151 (k 5 8 0x5d986a11b69329635db661abd5718e6193e6dcec7194f03) (br 166 (k 5 7 0x2d4a730c9dccc40ef2719762ed4b618bb51e6743) (br 171 (k 5 9 0xe534686c327cb32a2cca96ba8b130cce72c0c59d53a1c8cdb) (br 176 (k 6 10 0x10320699a770d24e4dadaa8cf4b2cc493a333720624f0348d33ad93340d23a5871a46a1246af4d8c32cd239d8794ec9310d7743) (k 8 19 0x2a4f914b4ee064cced13719664895e5c62bd8691e74a58a52c4f2cc8ed4ccc38c8c37c8d42779d81a466192440cc348e9640ce351d23ad90348e762629dabd36991221cb81554a54c8b330ca53c9124ed232455240df28509330f32a8886bb05a962633448f94f29122a56f5160bbc3a84b1294f223e8b1e7320f6b529c94de4ed30d5e34452a525d9a27cad450e328fa63654d6a27bce48f93b86a629b859a2c819ec939dad1d2c9b4ec549665ac8c9d92657b0c3caee87892064ce96284af4dab69d8d7918b1334b512a5ab444cea257b0e2bf3248a949dca4f79cdfcada76a58a11ae5fa333b24caf618ed598a3d6c6b19b57a6d4b719796655991976176b5136a73b42fcbb4a96ad10db2ed6a68de67375)))))))
(br 76
(br 141 (k 8 18 0x2a4532fca1a46af14a2355e728a54289ea967b9368516c9ea962dcec42b4aaf5496ab3123579722a4b52a6cd836af072cf5524da15664dd4325e76731351ee4abb46f599ec488562bc4d3dcb1548af664b92c4914d97e8b057cf499a6ef75497e09bcf49e579ee97aa4a1334b92fd369308b26d4311693578a55c8579cd335887baa47baa69b2a687254b12a29acf5661ecb32e5a2fb172588b329d424344aa5ed157b8c3e5813948b2cd26508d74be7629d5ec3) (br 151 (k 6 13 0x26c1eca539a86152af2e526418d161bec5f4a57d9db3b1f69dccd23061abd511e4a5345f629c93a197f031262d4c75093150d9b56cfb578244a724d5e5896afb1ee06e3) (br 138 (k 0 0 0x0) (br 161 (k 6 12 0x3ed5b52cc49f6a9332c4ae4ad9f77919b3115b819871907b166488f68b81a764d9534d5253464656d4b26dc626c4da85572ae854ec9dabd861e4a513526c95579729db45f739) (k 8 17 0x4dc956d0fb48cb30e40dc1b3252d5fb68fb4894e30cfb1164d9869189b22dc63ddf63f92dfc16661d2d2317347e9733bf857eff032fee348eb64e55b4cd1751df647cfb9d899a46b320cc31668b057e4b4b819ac9ca3e99bef4e67206b29654288a4a4d1a292a5a96d3ed1f9a826aaa94becc338c24d1f3b696adc0e4a7b1f652c8cced234defe332b694f7f29852ada9ab325a8e491c98589e49a935ad12ad13d94b3ec91aa68ba6e40ce554e977f0fbbf94c7d93629e4c605f671a067b92d84466e22961a2d5457c854d2c8b26cfb14c38d0349a8e7b92d349ca8ea5b16bd8a5d544d294545665ace54d7d8fb26d8652cf79d8adc964757)))))
(br 138
(k 0 0 0x0)
(br 141
(br 56 (k 7 13 0x12a531dd66619c64da845f85dd767711c975c95293166619362ce8624d7e26daf3b1a2194d1598ee24d366babc2cd42528298ee32a429eacc9eb6d5213479554a51f7574ed72618a95f8951167daa56a85) (br 51 (k 6 9 0x43aa566a114e5998693166499866dabd3b092a7aa90ee635985cd0ce1545c611b3d6d917485f685) (br 46 (k 7 16 0x549729326aafaa22d4957091a548cd2a536a111668865345660caa91eeb322e2bb45363b9aeaf17e2cc8d26cc33866e08e43accbfa18c36bcec5794a7292a3ed2324c7b8ee4d8f73292a494e59ea42b327a44b6d522cd9a6184d916a93357e152a39b7552ab252957207ca4c97295727f1f2e11666d9165faa56a85) (br 41 (k 7 19 0xd125257687ca73351c896254de60565a38d738db6a113d9a8a92d5daa39b6af1723969a2e6ea2e4a9928af9ca4c2a5663b97e6bcec022ed1528d22d66719362cce126d26166a953859aa52a7292e528a529d9a0a55994ea9384e35a9865f8a92cc8b48d4736ca54ed7285) (br 36 (k 5 8 0x1b64d97661a8461abc5fcec7197e619362fdb685) (br 31 (k 7 17 0x1665d9864da8438475a68a9929771ccc326e72931363dd666babc4dd4335ec224f1224d47a6a733b07b92a90a7ab322cdb24c9194a9b2e4b52fd524e5792e45faa44dbe68614a5cacd0d36cf9a88a92d4c32fdc285) (br 26 (k 5 8 0x9c9f294972a1272349f25cabc4d9c33b142539865f861b856a528e126d7285) (k 8 18 0x394b55554736c2a4b9498cd2d475395422a4db3455f252545dc9b498452d535578ed3e4a8b6d35b290d9dce45294e4a8654f47726c989f63c9377b92a4a5693967a61555294a14ee42b336d5250c9b3859a618a95f87cd0d511f2e1166499b645aa56a1347913d59936619b7571526da4652dcd3b5ca149495236c4b3b4709524da4ee61524da86ca17e4da4c2d566219deae1dcd15789351c9ba6286a865f9af614e676284a730cbf1b67c89770ae4a50b93e5c2b5094c853d599725a9b65faa50a210a92449533566618e15a9431b63b07b599725daa54216a548b52a50b65498a99a3255353921a6962e6d9f21367d9b6a9284a5c0a155e4d4ed51cdb2a66dc946b9f74d0afc95668b8de26eb325dda5a8a3acdf6619b685ab8bf35c854e6762b))))))))
(k 7 14 0xb52cc912e41c2a19c94a5c989b4a5385286459c24d8a13849b6ddc430cbf26d126691a7093916542336d2bc9552953f5cc347b90d45df652e460d34b0d33d4bcbf818b8aa6819ecd7a4e65166546fec98f7831c293a8f576daa40badb50d3340c69206bf54942e5))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x400201404000000000000000000000000000, 0x1b1c4109480400000000000000000000000) :=
(br 99
(br 151 (k 8 16 0x31240aa453cbf50ca1c9428aeb36ed2acc7d5247d434c4a8a632552892a634f2fc48d0d1f5c8a911255186af3dd6a8f0450f27ba14954b55226c92aa54a4ed5f384a1a5671a3e875ca8c4690250d213d91f918bb3791f11e35a62a1a3e8d4389ca63174edb638d4f4c4af9a698c7d3e29d862e656ad352c48d6b0a54cf56123eb0cd50d37325b49254ad43a888d16ab91e6622d5654d67245ca1ac75facb0426a92a1b691653154539565824892a29da25ab2c2d4ad28c9f65a9650e76958cb3af1e11e5fb8c9893123d5592a1b4f0af4b5969d9d76735eb397f4319646a6a70952a1c7c50ea2556626e6b32b43895ace4ad0d50c5389075215824f9555c94a5acc495996a59d74716a54a04b294a34c9b1cc9c9e461bab7a25552068a9a296aad182974b4b699) (br 101 (k 6 14 0x2be893e455d0c812655134c9b11a36dc269969164994e559a3b0454d1a6984caae8e91b443f936b51320a3a1d122cda5514e4990852ca6b59608995a84caad5348da3270db8f90ea3a56f7) (br 146 (k 8 16 0x4397e51aac3050e5fe6d8f1f63d8a355d4ca5abe9a9a72328aa5a662ada72bcc1a1855a66a99a9a6db2764ec9f2ad4625653abeab172c34ee7a13256946ab27d7e182ab28d954edb7270a0aaebec7ab655d456d951505395144fd5d5f2831f2bf67918a09a66d9531fa5a9e2beb39995f59d4f2fe7648d3b95bdc359365d956ad8812a4b92869cb05b64ed431a3394d49da6aa1a72dbba8d329f5f4d4a97b93b4e5815869717) (k 8 16 0x10e709b6264892bd574728f1f0939c33526d4614326d4735514ca147353a89b1317c89b4c52a86a654a24e991461ea944525452dd451eea75515a217eaf5ace43ac512fe4e7ba2e0f7256ea42a8b174f4b52fe9e2da3ae4e69dd44691248a15452d63e1a2a511475215bd254b5988870a59d933472435f54c9dae2db132449f2ab28e4cabea99571f18734caf47e72aaa4e9996598c5e86ad2664ad33a3aceaf8f7a79338b8b4ab26d276ac8f5750b8999a0ac24d713555493d4ed354c6d2ac9542a9c26991a5a559584b99a9d4d4ad2c4ae261575aca8244ac298a14939362e5c2b5ab91722f891552d68e98d66865c5ad24f0d1a2d4ac275594939c24dad42d61a38c758fcd672c1))))
(br 123
(br 101 (k 8 16 0x14f2bd3f07f488973e91e12a89438c15f95e44c44a1cafa3936ab2262fd7925b890d32bd2d5095a5abe4b0d644353f58983390e2b19669955d7c60942306265a8974892757d4c0259290a3aa65825d893d656a0ec512655a47c69aa3831f234e5495a3e2b55192a648fd7d632f1514c52d24f794c899c4899b4969264d227aa7a5686a62992c6b223eb19cbcc2ac9b28caf609224a8af3049126d624e4f95449b568449f39b0d27cd6444a6d6adb) (k 8 20 0x45154852d4548fa568f2ac8468d23e95ab91e497abea8aa53992871204ea565392b32b9aaec4d49926eae37926a9a768b893c7d3d4c672099a56a92c4fa2a57249cbb5295e4daac57d56631bc4da4c4e64e988af9ac5cafa6a49cee4a29e92a62c4a2e95a6c4d8ff5124a90a768ba5a6953b546564fd334b52b8faa4549324a96b3579afc5192e57843a7c385568f24ca32be3e2becead84296ae12e4af7d825266ba95535214b50da5ad8c874d89ca634f56c11f4f54a6b2525f0d5db6c97a72568a75cde612b52bcc54c9479ac449ab57e15216242a7c4f2fd323dc948f0954867254ab56626a2170ab8b1b590851d533990aa5056118792ab2c4aaa9a88b51368552486d1271aa91351d4d21548994e872cd654d44554843c94754cda42e35792aca9ace582d3))
(br 139
(k 8 16 0x15b38c538c34344c24aada264dabcbb2cca7758b125f3179897962a77185aabdb6c11252acafa5d76599823ad5ed10899632550c4b96290a631b13e54ab5660af9c94eb4952ad27cf35d858a6c3c962a716653a868723e4c55924a5d82d30a950d6d47898cd54349d8249d5a50d6d4d52771852d3b92a628fa864c51f9ca6444d4a5495ead15798a26a1b1a8fb05a627ec9ace97a5aa90eb3534c2eda69acc54352c6993628b3f54931a18a99ac95e6bf)
(br 95
(br 147 (k 7 15 0xa9abe9d956a91562ae3e2a6afa76a93e64aad1569d85cb0cab27e4a8f156990ad2d5867193230d3ea308f2ac5455285929325a8c34ecab51d5c27e874eed2163b497325a0ab21b69da1d639cb04998c126caf55aa621d594e4ab6d8b5344ad61b2ca2acaac96b59d6558d575667a0c365cf6e657d59aaa9e3ac58b12bc986cb36d3b3e64b2f090b8d6f56e7638ccba98c14edb634cdb29e5f43) (br 143 (k 7 19 0x2ee95cbcab3cd571b63cd6a588554414c4ea2c64a71da4794e5592727160cd43ce6b6d043cd4c121443ab56d6daa6af856cee60d4155d7db49733f5155f0b99fa8aafcad2d4cca0db44b94f35798eb36cf997aa436d2f53896dbb2ebbaa651854932479263fae55328eaf43059d5ca725cfa5295ed3) (br 167 (k 7 12 0x3ccaf3049c9e73519679b4c11eb3c95b6a996755c5ccade6a90872ac53ae57f6d9e6a9d0c4a902369a27c8db4ae6a204953e4aba8a99cd5214d86da7695bcd5259daf25cb1af3834aebe14f6916c7f2ef454844c52b53a7b576989ea1e872f) (br 171 (k 7 11 0xc1254b1196759824296a710b538d0c959565d9fc32cc15895a52986d31560874790b254f5b636d5f266865692b50de6a90fe4dabe8689acf555132bcabf2526b31b987f1b6a92d66da769eb4e261a76f2aa98d4498cf6562aa54a4a95d46cf2f) (k 8 15 0xca8c34bd3b3bbac9fad45ce7eb1a77694844e5259a8fe19636da54569895bccc15484966aa88e4496a2651134ef2e90b4d2b97a5c6d98621a95b4d3d0a392a569ecd41325ccc525b4a8b5113d7990f432f2988a986a7aa1e5e5ea71e6aa9392e4714d4c1a8253aa64a89a56a18a8cc498d54a8c9469c4d2b1474397ddc44d734acb94f65ea18c113654a56c4aa2a1cbd4e0fe54cbcd33bdbc9c9867985594f254ed2b4f5520ab439276b5dc5150ef3a1892965aa9c63ad6998a57510b9439266d8a77992b9dd0e5f670e34ac92a577750c89a7aa1e5d0e50ca924d3b3cc4393dcc89ea1d554370695cbc3f95277b385dbccc132d391671648f34e7a34eaa34e4a34e1a95cbd2f5f)))))
(br 143 (k 8 20 0x564992cc2a4549dcb375abcfb28e93923246f316aab5392d28c8b3043e68e79897d1d7749ca62c4ca3e55a16a9544956af43857a242ae8e3da4679912938bc28eaf589951ecb0b5b2ca3d0d252cd0e2ee8715cc197926e31225a87c912a12b4b15791e152eb2d4a360b6c5194eb9055a459675966608db2555214f43183272a55ed10ad1a2af22c8f658b16084e53d91a9d66d305aabd962cc932acb12d5d634493718b369a5c58875215b69c8755189ab6d2757e4a979f60ea42b6ca37994e3aca35785ae8e4ba4eaf29c9c932114856152d44a56c118249d5729cd6154951744a947753068e40ac4b8b0a254af9c9327cab5961828d1c47f272e10accd48560bcce359939564995a8205629c95acb2a470b05a606724d2d9a8935aa4a54b6d729f) (br 147 (br 79 (k 5 10 0x30c992b48b2c4a92f67d9e6619d6c11b6b92d460972698fb4950d65936af) (br 75 (k 6 14 0xc33ac0d6af23ca162e7a26559aab2c9fabe9dd6c92936659a66dd3c92b8c5aa422654f0d0aab85832665e17260da58d5ed45484b557bed2b) (k 8 19 0x48c69b6cc31e65751c4e4f3619825a9bc305c221aa7b0cd134f0632d43485e64ccbc4bd8668996609333f19668972698db48c53b0cf317868972609243ed8665a8cb5228c3634b913d3ed0d6597260da465986b5b189ca1ac334c70956cb3ce42af121488fb5789128c5895a4cabd965496a30c8b2bca9689727f0345c62b8d69f8f72f2ad2328686d1d965c9432d58279848a42cb69868bed861f6959d6519e63d90ac334c9f9a67995e719d6c12d456a46265397095122521ca9e61fd56cb53a1c51c70a9d0eaf9569190d25f250dac11c2a30d13e5f64e4c146eb6aa9395661a3ee4aaf618a726c2d54e99b2de615a52b0cc1698c33cd237587b2ac24aab4bd9669abdc68f))) (k 8 18 0x57c5db85432a44b5223fb4c798ca0469dc957095367c18f6699453acb54b854bcce1538a538543a3854e9479d14a1bacb5dd9143aeea3acaac6a5a5a89713e61b8432d4e4bbcd3b22e3c385832668e44cc196b4f4b8c6803bdd3da324b7338d6750c451c279933452d54f630a3719e644d2550c4c9f244a84a1ab486b05965a8c15d972295a24d4d1618539c69e8cacb294a9344c369a1c30ce332e1a32c70b0ce3b3a6232e8721)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x400201004002000000000000000000000000, 0x1b1c4509480400000000000000000000000) :=
(br 93
(k 8 17 0x589ca68a3c44ab4c127aaaa32a3947899479d93bb385cc6c44ab25cb0525b791912baba5a99b04a39319dce469a47250b570936485a64b6a31ba79193e4aba9ac127a7dce455ea69cc96be1f2263652d67292ab44ba471b0e5a89572d95736a66c19fb5c9f14e609f6aba361834d12e7dabf252be92c6eb699c5c4668e57e2e26a52d44a7cf50d44d2b1ee5e226958f72f45e4a0e1a3ce451673574944d94e958e189a5b2f51b1ca38e5546665e56946496aea2aa8a5ace55a4cc7dd1c72a5aa3146198b655b1c5094aa70a144a72485722c51e6714255855d1c8d5186eb39c43b8fe6394e31d1e7b14729d3d7daaa5a5394cc8d50ab65e14a9ad445896ab4cf447c65390f28ca72a392bbc53e2ef3)
(br 88
(br 139 (k 4 7 0x304609e71953c4b94e4795a60bed25) (br 119 (k 8 14 0x5acf50d06d728ca16d633a9474cd6a133489a6e51d4652d65e2447f334b52ceae4e46525eb5a6a644f64ea7965514b539535a3abe16d2199872a8a5acf4c2a6b19918a7ac3515e56511ebccf53397a8c36902464aa0a32c90290d34ba8db39242b2e14ea52ab44783554532277716b5854d6324fd274ee7255d5f54d2f44d234fd391134bed691d46f25a44ccf44cea479b79194e49ca3351b283d9169da7e5b2cc5a9169fd366725) (br 95 (k 7 15 0x8cd9c47a5c599b6a8d5ca72ce8c9e66991934efe16b33795bc34e7a89a1b651514baae53d6cada760ea5acf535565328d996244d32955b2708f929276595a79ccc1cb2726d514d4d39e847cf69e95a26869354950d44e672f2367989b294996995ad7) (k 8 18 0x1e4a50cba390e7f14a3f1462576f53d5a609bc4d5453967aa793932cc1868a58c9393ce4a8f2e695996ad92ba3cfc2af2744d234ed4b4787f60d2723ebe1f52d0fe5ab0aaccf69e4e51b3cc973941b6a2c12d67e1fc6f11b3f91ea326a92b04b5b788f13b9ea1a89dbc93a7689d7c9da5b4f0e5305452d67a89a1b3fb2895a4a4ee7b4f13da791f7f0df6f59c3f91f5f17f5bcfe37d5c12f8f15cb659af33fad95129b874b53f3946f2d44969a59b06662646f12e8f1ca969134f52b53e3627a8c46d46ad03c93e9eafa7e21d1ec1146cba3b5c51481395359ea4a86cbcb89ca9a87736c69e14e54d67a4348714a92a6aa35a545167a7a5611e60b94db565f665cf64e56d672f2b39592961a65d3cb3cac609f31944e8eaf))))
(br 158 (k 8 21 0x15c56942d731cc117f3f0c77792e5fcbc6991a70a6a1d4f9234cd0709bd23206ce5cc9b1c240d9ccbbc8eb1e5393e49f7d879aaab411e168c668a42798e4e19c87520535ac8a3215f2a10810e6b2564b38ca7246539289c2c1119669423cd55ac8d13e57551465918508e66a30451a8485194ad40a649aa466dae64e1d7275543aa6aa7946c115948cdb93ce52513654527386ce6a6572f638c728c232752350a9c9c279ae450a645bcf22a8ce1e52169946ad1193a8a21d53270b05ae2ce98c649b5b4d324b3509969a6b2f15a689724caab275f83a91aaaa65250753867223cd78c932ad1795a4a6d665e26c8f3ecb35e64acd0e53d93655a569cae5dea7) (br 83 (br 168 (k 6 11 0xbf93f271b666d3cbf17e60cfc28e4a9cab2ef099534792e45fde64b2f14d95a468d94f4655936e4e1b6d79f919579393058e1a2ac98f2b49cfb97898a9e2b6572f14f225a25c95a70ce5df47) (br 173 (k 5 12 0x49d3f45c1fc6f232aca428f27e4e4ad5e9f92b146c16391b8bd1c565212fe72ef) (br 178 (k 5 8 0x1314948bc649ca4aef25e9a93598a9e585598696753ccb8c898a5aaccbc56ce5df47) (k 8 17 0x555415656169521534a79de9c8e14d6624e61a8cd1c4ff1e5574a909593e5394668f9729e4f92b4964e5f9de4965e3052f8b95915a60a36b94e465c64f914a46d726089446479ca8c12b5c28b8e68e49cbf3bd2f45c4669a8bd1c9ba1272295727ca327794f1c30d26b31464ef1173bf1e0c9272da9a4b643333ae0c45c77a732fc7832434ef2d8f94e69a9091b35d6718e97cac4fa5efb272ef27265c668e4e48b9df8f06492a1a5b2734d4844be567d8cb8c9df47c1a2452b2a3bcf345d2f72a5a608639a64ba84b9334c10ef508cd4c9724356d46582852b3a56548d982e52734512797a36a5a3e348caaa86a624fe4a4c430aad429ca6894a4c943391f698cbc939aecb46e8f7913f92917609e69792f18e97cad4f24e979830d183313be8f6f)))) (k 6 12 0xef57c546ae55dae3bd8f25067abab428c9923d5f3be7263d1c25cd792cfc33eafadf571bc8f6ba7ec1272a6c5c31d4777a1b2f)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x400201004000000000000000000000000000, 0x1b1c4509482400000000000000000000000) :=
(br 121
(br 123
(br 101 (br 88 (k 5 13 0x5990f7d65d63b5e7c2ad642aa3286b6c95a5eac9b7732b496919d189569a0521) (k 8 23 0x4d5590a9254a13ea325a8c25d0b6b19661fc3f9ae5794ebb872272e64b8d6572729fd7ed608f25daf1e25d8927a86a326b29d31ac82d5222f8e6668faa89126b112a8e25319aa64548ba2a49e913355596568429d333dac872690892e8cd229634d5593489895a7107d8fa9e97d8c5a95a5b4c9bc1fc972455e49c9b5a94e4b55a137630642f114378bbbb1c54d559d49a8a7ac8f91394f4acde1346316cb30d69892e2cd1e3911e4b2b46f4c9ec5492a5696a4886f505252d59a11ecd29ca12b2b52b425a9e488be53936bf15b2d1f4a92cd328114e26d195a9224a85d205421dc9b6695a23ea74fc972bcb32b2b52b532870fa538511f4a8aa5328d11e10eab29c8f2a6c388eadabe3ea58a924b355465e47d2f53c9ccf519938c12d4ad23ea99fb6cbb)) (br 105 (k 8 15 0x3362493e9905391eab5ecdb4ae3e24ca76b89b29eb626cd714555d4aa7a7ae48fa1a4fd2f1ae53c7d72b10a75044f67f2595858cae9ea98a7cae962652553e762646b29e53cae3e4c51f8bafc1bb26e5e8fa792f56d4e5f92f2fee62aaadd8d8b53c8b0eea996335c5c14a230dec6bb8be22a9ca78bf418faec9a8813a8b1ad21d50ea6dd44ca2ecd6349223f630a7b2b1a452566ba1c713686f1f4995ac5fc5cb6c1) (br 95 (br 140 (k 7 13 0x54d574e5352a73107335c5ad8fb3e2cd61ad4fad9312045b25c2f4d8c5de4bb8bc5b1c49b3174f55ccc6bac653c4c4fa3794e732bd5613d2ced6ab6ac962cc6b2d8b127c6bad9394c55353ca72d5771f15752d4d4494d3a852b2a4ca8b3353ca74954da894d2cd632b) (k 8 19 0xb9b1659aad5b1566b46c52956429122377963c5b4c9621ca36912b91d46f334ad3e4812aca51022ca64e3511513fdb47c972558895296213253a4aa51323994eb92c4c1a89332b68ba369da832553d594f6be9b29a29676aca425053f2838914ea0a375192a5a11258aa33f4b41cd2555cce3e14b511252d54a55a2455db4b195951204250bba8a941771752db44caae62a909b694b6c785e1567cc7ec690895a4a89da844a94992a49a22e92b2253a94b5304a91128122e8fa4cabd097f14e4c93e4997655c7d4f2b30d27ea9a7692a9f31b28a75052514ea0da45298254ccd45a8838912b5254590b326d6a53a64ab3044894e5aac3593e67b35)) (br 93 (k 7 11 0x15f1f53cb309c9de3e8c937171c251a9c47ea22831f56e6a2a2a0c7d31708f92e5663e492d6d4f4db3491a3697919316ab27f7323387a793f56c558b6919dc4711e532465f15343b662f9acbc86f48f1e43a9e3edb) (k 8 15 0x13f412bc7d23e5195ea710e5894e579462dd3d170992e5199e919b2ad4b5ab216d2652a3649d5f11d19385462949924c8d42916126a313e4592521578931253591644a7ca5548b30da51a9cba9392ab1a16d0b4106f4c9634f29e26c3a88a9f38a9b336091956428a648913e4c94ab95ab5c9f88ba1c9f2be3e26cafa78589264fa8ca2a42af0fa27c9726d4d99b048c89f2bd72b56bb6c4d84fc94995898226d6a5c89aabe93a2eacb1269117bc9e4bca2e5abe449962b9598a59fc56d1452962b528212a2e5aacd5e29e5aa2eacb12695e45abe44d91ab95591f2d4469c2b9ab647a7c930d22d5f25caac5c9419894f35e4a86a6db6cd)))))
(br 93
(br 139 (k 8 18 0x4fd3529e5fcc44fe634329ea1aaf191ca9294528a96a62a5395251425c92268ce44887d33491529f27089495bc9592b35550569139a19c28cde49cac696e34ea2cc69a9c97308204ad529264fafc53b4457b6ccd4482446e5a8fa5ca9e43afceb1829f33e43abd631f14d53e62a193f59d1b928a52c4375dc872cc21c43a5cb3528db588b921d264c4ad4b4c155afc5fa3ceb2b61da8647966af07e10ebf2cd2e2ce6235a7cb195e7590e59a9e3f6509aa9e3e8cdbca18eb12e3f33) (k 8 17 0x53cf45164aa796799933a1875d466250d4f55eb61a25ad5ca1937679e836ecea1d45732ceabcf429d79494d1a8cc50d97afc97a7aa0a66309a22945dd9744aac59ac499a4c58c494e4fa99a4a9f22cee27c4983eddceb58d3e77c387d2d48b0eba8a32a187d50d3d4bc50cfb41286b52a259952d1ab8d12d45cd0eeebf4385294649d455f2665ac66ce04750d7e8747887294b116321f1619687a99569f4b8a0bac1827d22d253bddc48a8a75d9c1f531bb945b399c45a5d5e514aca7a5c96a689473910252ab44e5b64fc94c1119172d3528eb40975675394953e34d562b53970de429f3914aad3048a758a527cbf8f13ebbace468797097734d6752d8c4698766d732acabc8db65f996608c123ccb4f8b54e4cb26ac17094a872cd4f1f))
(br 143 (br 83 (k 8 17 0x69b6d3d59ca308952a4a5695255afc5fb44cb2d4559c2c10458dad35c9d65a98236ccb3ad7f8f1822e5a6658db32ceb5f86da7ab3946b932c56a6a92afc51b074bbb04f9b6ad284ab2d456ac59615648b4d7268857b6c731966b152a1bacab5fde41a32f15e952c5967587308ccb286eb2ad7f63155558b38feabc8c331bcab6594a304a9689465c855b2cb920db608650dd657c64559fc631d6a95f855d43758d63d916c132dae8705512a58aa4e12d4a3608952c59621d3d28da2b3) (br 63 (k 7 14 0x16ab336caf23ca7891334ae5987d2d525264eb4384cddcb33b8eb1ad974b8732cc9924c5990e4c9ac5795258b6c4895eab8bafc28c9350d5a45d25505665792b1d660f1e95a64872c493152db5f88913257afd6ad71625a966439564b86d962d749d5e4788725d7ecb156479175792e14adb32d7ed3054a1c6d9dc971566d9ca69c5d7ed1) (br 88 (k 6 14 0x8332cb3182559a649cd70bd9632c67c7ac659a7c6b9dc6b99655a1c8f1ae8b956699d6970b51f4a8c94c12a2995487d264b58c8cb4ada6bf0bfb98cbb191758f3e32d0e3ad2eaf) (br 58 (k 7 15 0x2bca32acd1156488ce57b2c659a29712e5094a6595e5c96ad71a29a88e15671af871a18c60f3394f52d54632bf19a6990e4792e688c15194a28d1734c872448f5c95635d630c6699cc3b1464b21d8b66c4c9a243cacdb2ad7e5782acd4559b7193856a93) (br 53 (k 7 10 0x1465999a69b5c8f0e22a8439c455a88874f6862a27358c8735e3269afc6b9b65fa7c4f4cd32cb56ba2e1829f45c8f6d9561f2266a27126a6312f432ce7caa31905d3e50e5292e45d3e1cca355aa57e89) (k 8 16 0x6896adb12c7b3ac22d825a99a1b71722d25699a236c4b2ad7f650db6b96636cab23caf669a64acdb2ad7e68857afca319a6d97ed719c23511414ccb2c95aeb3cf42bd825a972519564b9a221c2b50e1babc6712f57a5d96146c125caf15ecd15e54b2c52ad5ae2644c94a55d0d6d19655d7c5a8c66ba2e4b88e2acd46d9264e53d4aece7caa31902d974f9438eb1cd1e578db4f8871cd2b27caf20ca35285cad28711c7755aa57e890cb34d5e2bcb334ccb10ac16b851a9443aac99133346566d956935f93434dae45cd72a25acacdb2ad7e126bf1562ae243f13e4796a5795613e57b6c6328c3ea6aab2657f7309f24d7e6892a4c916669465096a810af2059624d7e974495c2cc971b6cb34d5e28caf25c5999a69a4dae61)))))) (k 8 17 0x2cf3d1322d33f929253354a2d2a2c94eb28670ad4579252d4993f8b5264db566dec1d3e7a4f5251334f2d6cad7132a086bad54f5067a4f54fb2d5c0c11bcd3a7d0e7a1519ea5aabd3e464f4af95a9c928b553d571726093550d675fa9e7b2f09292a5a9333d16b656b8cb3041d65ac8c4716aab25d961b691ae5a6256bfac69f2bc40a469ad3d9513e57d058210e2ba5e37aacdb68cf54f2704cb5c532b2b59e892a7a4c96abca9ad7a789ea86d7ab93d50d6753d6d170b92c6a26084d87749afc8f13b26d7e609a29736cab32e7e4d42c6a2608bf1c2b19fb5c2c5ae4b8aaa7a8cb5d7fab9575f0d79fb2d3e2b45f9464095aa6b5e9e3054e2a535434acd0e5e544c10ab25d23659ae5c8d746582a7938d72ac29e32bf1ae669fd5504c4cd72a4d7f4317e29d828917e5cac62f33))))
(br 112
(br 101 (br 107 (k 7 13 0x15a871bc7b15290a7c4fd5a63942db09e43a461f5b62b8c25acd62bcea15edb21d4f1f05692a50b6d4e91ccc1551f5494d125215798251896b4caf28c7d0ca3eaa53e2bcf6254a6a42af304a36d8c11cca343ac4a2a6a304b1438f6bb) (br 99 (k 6 13 0x2244cdac59d04611ac750a795723a381d952a1cf57959551978ab48c7b054954674b4b622a72db8fa9c4b54e339833314f3793e6da822049927c7b49d4e14e6f36c7b60b8c27d5227c8d48d42bb) (k 8 16 0x38c54a4629b3d4ad0d5884752c6f5ad3548d0e3da9c37a6a918f64f50d5883b50ceb71a6458976fb086a72a7a3a9ea1890d1d5f958db8c943466ca28ea736c7b48eb61562a4694e5196d945918a9304999aa9e7a1b6a9a7d2f9989ed044368e9aa6455943435196da9dc727071a8a5599d2f13357a38a3ac4e32b8588d63adad3993837a6a40aad531ec2c54b1eeaf2309e2eeae1bcbc588ad54854ab53922b6d4e15d272463d9b6558ab22966a73f87d22c15522429165d845d1d2f2ad2360a9d0e0a9b4922bda8b474bd5749ca790e5593991865979b6a74784bd135d90a4392a1bce35692d609529f4b89a9f36b2a413339bc85e13e992724cac4ad438ad389667f15a4c95258a442cd0e318f64fbac5895a5dd1426a91a650e2b92e27ca936df61f6a5a46871ecdb53cbc97a8a75d0d5f1f))) (br 96 (br 90 (k 7 12 0x12b3918f192e426d8e6d9465395e55b8c4ad1938d336394e2731f57a7e14ee38ba4c3ea32464724d4922c9654f47535c1d58f174c97127ae0a626d5cbdc9c8fa27a590b27d1b6322bcd70a56921d2a3ad32b1) (br 66 (k 6 11 0x464c74ac4668697a2435cb61ac9563895335d6a70a7638dae30a72e4812acdb38cb622ea0cc5134ad196398536bdc29ceb38d8f534714feca63c71536ab33) (k 8 18 0x5d62414ea9435121f46115281a8da53d063ce5514f49caa3a94c51911f674f79cb02b8a3298e645cd54b24f4991c4591e519408da75089040e0512a92aa5a450b0cb5554f4cdc29393698f6cc8ba66db0c445b887946503650a71d48f915124f5623dca71145888a7d08a28cb6754c85895453aca4f50d4c4ab6954951594baa5a751b4455c9755948b9336b9d663d5c2c62e4cdee63d86321698cac2b1297439ccd444d2b4f6a25d585c0889aa8752c4c699b51cc9610c744955d4aa68227aa99888da246751246f23511ef6123f312627914e44aa71214653a2e7598e890a745d13614bd1b13d595ee8f88f25caf588af115121554ea9b4831ceb2c6ea9e964538c229075baa7a790a71488a1644dcc5614cd95359c8f749d1738c6d4cca33acdb2bc38ca730a7a44b1e3295))) (br 99 (k 7 16 0xa72ea0b293b2a8a9aae4ab15eb50bb47c7f45d524a8bb50972578db48c6f2541b8e693a7c815387ba7c872bd6a136a723e95bdc539725ab8d3247cef38c5354e999ee2d4872e5c6993d91f2248fd44f714e5a972e34cd0b2f1455d893b6d4e1b6b94cc228b6bca4257a5aa7256f714ea2a66bb978a72ec77a56f7ab842aa69a14ea093246dd5655148ccd455a5672a3) (k 8 17 0x4bd2f1729c9f28c4e4e35685496b3197a368cbdc1129ca9c872bd5a08956a9e871f1f229cad2bc8513e55962691647911f4ccb544db6429f6f9978db2bceb2ec47db659977191b6f915e8f9f32f1c7170af44bbe860a72d69aa8e5aabd1797a86e33ad321632f2d4b325eaf27c5d9328cbbd4615e6dbdd3f49d1717659bbe36cd1172bd5a8d946b91629993510a588459aa8cb59c8852d451d4e99d0cb1568ef2d4a6a8a1a8aa0e255aa8f91b4492ea36ae5193a96aad1455d471284555696a9ace57636cbaa6a598ca4bac46d946a98f64d67691a2ebb8db5c24d4e8b9ae1c6ad1855c6caba9854f68a90a6ab913235c9f0e42466a4aa6566b12ee721195d99a2aab5552169a3dd1729c4adee8fa2e71ae4538428923fa64792e5c6af0654c92ab1152509723e9f63ee3e578a956aee5e51d2745c8bb5e36d3))))
(br 109
(br 101
(br 123 (k 8 16 0x14b4fd6151d1b0b10a9bdadaa8a338f1793fb18cd2d90d908b12047f71067b49f2614674952d8c93f2bd1f46f063358f23763b89d45a93f23e323351a318a8cbd3f464de2d4ea53ca7c9c7dcbcf64650d3ed2158d3427a82234a12b45896aa9488ac8a2588ce2c552913487f19c971bcaf398b15457923e46a24f923e98aa4fa1a4f94659a0df3f27ecb91e2bd3caf24a86cbd274daac5ad53a782b69ebbce42d66aa8d5d2754e3ea38ad24e8cad45696ac19fa3687) (br 113 (k 6 12 0x29c5392eb3a9ebf21c1fc92a9eaf558ab1df0e418ad09155942af4b82452e55abd0e2ac875fc9c0f7434d65e2734d21e4ec70872c56715355b2b275798e2c53f1f) (br 88 (k 6 13 0x4fcaf27ca7a7e3582f1465b3a91b4fd5b4cc2f55ee2909b12ca9296afb2b69ad727a2ad4d27e4e4f5133ee8e99cbcb3a5e3b93d4ccab93afc49d4e4f8636b853aac56dc583bc8d71797160f1f1f) (k 8 17 0x1d4872ac892b2536725b5357c94731d278c8408f65791b4d54cf42ac87a3aae8d8af27e4e2a65e5fe348d97e26b3d9fe0c6baceaba8e63a5e1363ea049f29e5797e872adb993de4488815a889668bf688929f34d5c5536527e5fa4f5b081569a25094d5c553511514648ce0c5ad2560d5e5193e6397e7f43844a327c856a24f992a1f2a1464797e4f96c4093f7916a5f98256a1ee22bc8f27cbf14749d5e5f87d2d58e89185561835099aaf35cc72d4bf26a27f694e64e3187d3451a8ca24ea5451963d7924a5aa7256856e6c9f5fa1c9ae0c4d56a56dc411a5b4890eab08aa953c7c4797e31d562f22da437160c6397f4d0fa4daad4f33))))
(br 96
(br 88 (k 7 11 0xee8b9f4eb11e2fd2651b5ca39ae9f13b1d5ae97a2e972b28c9a6f71592489f36875519d64656a2fca325cf727cd32d82be728d49cd30ba3e8aa92aa45ac64338f25ea3a4e8b9395650d465ef631022bccd1d5ca395193acaa4654326d6a4664b4d) (br 113 (k 6 12 0x12f5fd1f12f4db1d3f24e8ba3e871ee9fa5e8f8c78ba3c49c5ab1e9e26c7349e7e970d21ca8247d5549d252552f1d546494fb638b8a7aab1d56aaf10e409694cd56bf) (br 123 (k 7 14 0x8f4fc811129f2aa30887cba7e34ca91ec9d88cab27d5584d184898ba34510d23e99a811a68c9d51f4f24e4ed272af3f928fa43531a089b564892e5195a9190ea712d2aca734d99b5c939a69a8a5a1cab45d52495414cd179c8b92a47135c565399aada2253d54a1eae1a6ab45d712be5f1f0b95a5395644715463a889d9575158d4d2c6a6db5365a5330ea4aa8cb5939a65c4890e2d2a4d52fb) (k 8 16 0x9faba9ad71574fa7ea6d1d2f45ca6b1c2db4a1a25ab12654b5a0925394b5b88a950d19408d2894388910ec723c2148b1a48144afc2a90a9f55869d94495529aa32891862e16962512224e33515144a3431e72acd0cb4b12a1a7327464d33ac7c2df171464b92a509521f845aa497284df4f152419164992a4b9433f6b97145e3e9788146440ab495044a1c8b2e902a925d7e071abc7c4e63e45a1c974bd474f935464a3a5e8bbad5ebb))))
(br 141
(k 7 12 0x11338c4f4d350d0d51d4e15ecd71c9c34843aa44bea2ad5d8972b56271852b8cb193afc15e51ac5725f8a94d427b575a69f5116b3f5d853d4e57a76b92ed4344e8ed709aafdc7171529a88d2bc9ea4a54a6abb2c4b56b935719274d59af7)
(br 81
(k 7 17 0x4cd3127743133b8a7653ce44090ec19565791926c999569dc954d4bdee26af73a91f1dd2626c569428d465c61f45f26caf2444d9d495284b953b1ca1a4ab12d443896b2a875388f27d1f4bd8e24b1f54d4d51d3b1c72f7b8279433fa474f2876f05ace6e23aa4acac7daebb051e9ab8a77436b86bd0eae928e329c9f939438f871a8e8f8f6af29a236e2a727e5ecd0a1c7ca7578a79392ed1)
(br 86 (br 151 (k 7 11 0xf97ba2e38d13639a29b0eb18eb9a89a258a343ec71235122c8af2fc9b1c572136c72fdf3431025c8a72fcaf718fba3a667b83e52153b349f25d632723e14aa72ecf72c5722e7120e5712c6d222e55c7d134c672d308fa9d8e2bd767b97e136a724cf7a6a762362ea9) (br 161 (k 8 18 0x2fc5aa6629cb54cd7f3f27a5149fb4eb7ad6a6a773d6b890a9ad758a674f38c1d6bb35e7e71abc9d95f47176ada664ee8e2bdc6c717e5583367b4d51d4e998d758c9c5e468977391459fae45cd6dc658cbfa3c5f2be8e99c5c24caf6b85b18d4e0fc27638a9a4ebf2e48cae2b52bc0caa75d96ad108b5d96a5f926d7334c74389114a7588a439195059aa731d561655b4b1a5a9eabce54555541272adc662f1f) (br 146 (k 7 13 0x3dd171ee5a9262bd766884fecadaaf31f3df12a90539aea95fa9e6387112646902a98f8c7176a97bd444085f94e8719aab1d63e999c67b836902cd58c9c47899cfdae638d72c64e8b852b34c722ea7aedef1911f538a5335ee45d764e51916562d3) (k 8 20 0x69a4ea8c7c6f27d3f27f4d2fc578be3791934d275463e4f8d744d171a68cc9e9a7b1368c962669a25f9a61d445234b13e468a94639a65fa1495615459ca3c4fd175da4e53cd73edee3ed3d588f97187d894451b4f934468a94852546993693e1469d14b59ce4c7d91927331545762d4fb7b9c628ea5aa365615458fe2426d27639a65892745d7e6893f5a93d26289ccc9338cb12d4d31c6bf3469b7f04091aa93e67a98869aee264f55116af78c896d3c2c54d53a437917f1718e69962fb22741176d1232b59cdd438e2e7b85fc64d353ce39f87c9633d51d333dcfb938b959485344baa8a5c96a68c649ea66589ef2718ea7d447da6289b4e736b0d3a397e8b8d32a5ee2fd4f5551993d843e67a2ecb1898f953df61146534585176551b42258e5fa1469a4f452d67357)))) (br 71 (br 156 (k 5 10 0x5d98e5f9ae8bae4d117257a2e5597668a845dac42fea22e4c72fda647d613ee6b2f) (br 161 (k 6 11 0x8714ecb97eabc7cc729eabb5d3b23e71c5c5d972266a738cbb63a3e5f89729d569d9332e499c7e2f2f) (k 8 16 0x17f91bdcbf12e21cb125cd75da66539c62a29ab34d328abb7bcfc52d0e55855e6443956a7087b895741a89a521e6a31da71f1193dd559fa8a718ada8aaacfe3ea5c5c3ecd12eb62c48bd9a78f5e5639290a1a69ac94210d4851f963137794c5212c6bc90a90dc4ea1ee4da264bb4ca79c644a3ea72fd5634e7614b4c63e99aa48fa67358bcbc38e2e9993514e5faac69a6b714ed1797d8458ac22e90a0ba42c7d133eee23dcfb29cd11a2bf559333ecf79d8c747d338b8639562ad76589a2a90bb2264db1c8f8ea529264dafd0e31cbf2c4a229ccd34447d5252962bf55d448b8cd22854b1cab13d549aebb15252afd0e2fca525ccd388f7b1cd453cfb7b97e8fb4e4b570e34cd7e63863a9e99a7ea92c5ee38e2e1a2a92fc899f7511ee899f65fb4e5f4d))) (k 6 14 0x18926653aa59f23497204a133447d525794266b5c13d54a32f763ad44d94e4688fe258e625ae10ea72bf3eb9ae4334718f8a79f68fae4cd7bb4c2ad4e4d871c3481528712056a5448929d52bf)))))))
(br 88 (k 7 13 0x494ad2bc8b8929bd3325b1722efb569253ed46bb26a979328d847c951b7b9ae1225dbdcd756afc2ca2a94aad6bb34a3aae8c95207c8b19d4e28b5151c4394ea3c7d5e2a49e9c6a8cbc9f5f89098c4c952579469f1767b21dae1732b6d6aca6a0754d40a42a9aac5693592a572f7bb2c45d2f16d4346c4fa5e3de2ebf1257ba2e45c955fa36b33353251c49646d725ef725e7bafd96d3) (br 79 (k 7 19 0xe318eb52cc7b9c6bf0e32a2afa6b1f44d8e38d7e7d9a72f052b1d5a578bf6b966699765ace424e56d139dabebf7b95653853b1e7a9995e7d9192fdc659821d1eb1b1d76172f747caf29cb315f7bafdae17ef738cbb69c9428cbf548895088b668ae3ed25358a111a8cab4bf3a82a63f234bd4753853c7d2f31e6613657aa495285762b45db1ca72fdc6cb) (br 85 (k 8 17 0x89246ad264a324e3e25b2f2b52553848ab576c712247d3251afc7289695ea8912c7112bf1223e90ea78f91f1c666cb34c26448ab4a35f9a62fca765b8c4d94254899978f629c9b569460954caa452916a314aad5f9252b44c95abf599c614e3dc94ad5a9765f4935657246cc74bd9a1235c98e5dc954d11e5dce5a6284990893e8c211e996696a0d6a9334a12b4de2d47d2bc9996a5391acd13dac5aa4a2447d336d666ca919c7d184bfbea041f5526694e5ad64497429e9524cca7668895acd596f7) (br 73 (k 7 11 0x4fd1f146a1a368751c639f6719a65f8f743cbc26b252d5ee99cec11ee356d1f2ee4a8d88d4655b171435c9669c92550d2f1ed3b1ee9b6388bbdd7e26c3fa6a8cafcd1718cd2fcd745c54a9a6697e9cbdda699) (k 8 16 0xf738c0f6c1b1d76698e33debe5f8e34ccf79d84db1cfb1f6af0912955a5a99a5cbdce31523d9ee5cb4c18ea52d53d71a3ebf4ccbc699ae3debe4951b31a760a33358e598b36b8b92ccc769a9c8909b4bd8e669a6f74cc8c6997e132bf9c86bc7d333dce35685c95abf17e7195e599722fcb31eda6f717ea70d7a19531f928264ad5fb8c66bde36125485314e686b69368cab5771715129ce33dd570d16397f2f5685fb8c38d8e689368929c47cad639aef72ee4a2d4d151871afcf78d8cb35cb32fc0ad4d4d397abcd7204b36597ea709b1fd8e698b551d2d1f596f70b92955e6889b25e7f6389acbd175f93565b8d32870ad34cb32e5ee44865a37230f7579a25c89b63cbd4e10eb934459cedc61d4898b91b2a2448f7afcbcc6912346a2870c72bdc73b23656c5d4a8d))))))))
private theorem closedC3 : ClosedState 0 238 (0x400201004000000000000000000000000000, 0x1b1c4109480400000000000000000000000) :=
  (br 118 closedC3_1 (br 97 closedC3_2 closedC3_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x404021004000000000000000000000000000, 0x1b3c4109400400000000000000000000000) :=
(br 101
(k 8 19 0x57c43cbc9727c97b3cc73dd272a6729b633e8e33caf9798e132cf36dee93857a5e679b6f749c3dc93a98c6459b64f8a92f8fad7b985799f2f2ae27e5ed73dd2706dd5c7d6b98e33cdb7ba4f61cb8bb3dccf0f73aac70a531624bd764f95e4bd9e36dee3b5333de4e19e991321c9a4f907d679c279aa425e67c95352d4f35494dcc8d2ac9252d6727cac4cdb08899467bde4c6ab3650bb2a5ee3dda657ac4cdc29945d8b7979333b52f51ebe4f94e16a60bb4a72ed5e4bcaf9b86dd1d3316ac2982ed9398e56449ad4c1272db2a5ee01a12abc3def21292a256caa88ba8da479324f9949558aa41a4e24c83eac552b5679dc264c12855e999765481d672a1234992a59e304bb2a58ed1)
(br 157
(br 123 (k 7 13 0x14b49ccbb52b09c669d14b51a671b1c5b8468d2c15ad2f49572d48a30ceb712772a8a92b067216aa31a6b7bcb6c9c9325496a17254a8d634cd8e6b97969bb45e4b9625395164a132ef57cd39794f26ca2dcc669373314da7ac232b4d6ecf) (k 8 18 0x3bc2dcc193a9e2dcd377872982d73be6635cc33068eb1266a5aa298a8253c3454f63d1cafa8eaba8abe8954d6a32716db7afea391ea7c5c53d4bbaac32f9c8a0982929e697ea5521a551672baad6b0adc93a8cafa4f2518669cbcf3bc8c3284b12e4991aea34bdf2ed079941128d10948639d14a28dca296c5ba6ab5578798f32dabc7323e423ccababea2abea23cec61e7214594d3cd254be66494b115721e5e9bbcc9c92151572b76984592191966999a6b72672563b3c4e4f963ace1f2c7af8a6d45211b73924b793e55e4fa9e15e5b1cca352cd34cc9f9792134d333cc698e699cbd6351d9e34d633ac97c9e2ee3))
(br 87
(br 113 (k 6 12 0xd346c3853550e968de3ca5ace8dd94c7ae64bd25a29259aa562a38960521566869cc9c90a728dace5153528695a6b8f16797dce4e4bd3c5baee305b691b1c97b3cf7) (br 123 (k 5 9 0x304bb54c98c4c8331c63bb49294624eab45d826396edb05dace361e4a54c91b20d6ecf) (br 118 (k 8 17 0x141495355153952d4344c4e531d28799c24cd153110b39bc979565315a53990865344679867727d0e485a521d79ce898ab34b4845bce543c794552ecb2f31c52e5e8da8652c97b03459a95958d4b4bcc6dcd6f5e459f26b99f2b4925c6adebcd5e7224b3998c5c52d5597aa260a4a8d92f5666a56521a191b50d5b187739cc9c566962cf75295a549672939399091b28689aa6b7306ae4bc855d5392aac2c94c1ea9434e4a0c6c8da832149c5ba5ea9d5f8e5645b93293a3692a7260d5f7218e9916a63a14a1a26b7282c1d58d2a157550c9acbcbace4a5c94993073a28b712a6a7aaaa2da5594c6cb37) (k 7 14 0x26aef26a9cc9c45cc33e5395b8b94e4b16089ccbde6a8aec2de6e9785aac4870f9ab96acd2b6173b5ab962c6cbe360919a7b55b963573cd81908919b6c69614e6b7571e6611235b9e7816868a29b1b5153918f4e5535ba3692b033728b1729a9c854d6e4c9e7571eca734e8b2fbc897a469badc97a86f30a1b34b12c32fabb1a4bcfeb4c6eca495391435d9a295a734f2466bc6ea2cf))))
(br 80
(br 192 (k 5 12 0x1332ca67b8cf71ee51535b4989386c23ce42d49527ca249aa627ba4eed18e679deacd44b1) (br 185 (k 7 12 0x9296f3334d1b4ac618e3698d34cc21ea6d1a571b678b74fcbc69a6658c9c4e51b7194b76866c6c9cac6abb4d9f171865b88b25f1b34d9e28cb75dbbc2672f45c9cc6d2b678d3305da1a648cbd174adb6f7) (br 199 (k 6 17 0x7ba6725a5925ada8ea69c698aa2a7da469ada938d3a8e244d882cbb0ad4ae49aac298be479aa359097adcf745cef6999a3cd82688499e69719b1b22e95b4c5bbdcbb678bb24a91b3d8f57) (br 206 (k 7 11 0xc7112c6b3ca72c448f1a9ab6a58ccc77a4f5118d2c5516798228cb7305b6f70b52ed9e2dcb32c5a668982ed24e4ce6249ea22169a38c97b3cf7a29519a8851f2896164a4c5592b2b4a15a52b2cd2d345528b13cdca3b4b11766698e609dca2b8d2b65) (br 213 (k 6 12 0x9aac7893e52528aada6a92da4515f224e9a9cb4546f13614c477a4f51296b1946a89e759059b4dda58976539ee638c77792508726d6e4c9e491ac7971328da94d12ec58e6ea8bcd9f57) (br 220 (k 7 13 0x53ca93e5895bd7529b69585592b32719e495de7ba4f5116997a865a69a9a94a7292b4514e45d762ea8de34a2ab36510ebaa3689237516781d6caa893744b3c44aa2db7b85d92ecf1175b966d33445ab05da16b392249914ab93e56357) (k 8 20 0x5368a26a54d151bb094349ca7cd6a254663890a6cdc26eed3de96a6aa3255fd31cb8a6cdd3652d3551f0a4c54d719716169f6929e29f695453124f2ed4b0ab92c2c4a8ab8a62f92962cf454dd4b979e759097adcf71eec1c5cef6999a16aed1dadb3cd8268845d6ef74ccf92ed8e34c99a8ea1a2e9ba46b718e4ba6448552486d27cc6cb4aa245d379cc94b191ba78bb2c4b597bcd9f571f2928c2d6d455343b4f74ce964da9b25b48a1a4e9ae24b94cd69a88774cc4ca667cb8cd19894b24f2f3ceb2176b74bd1b3ccc10f78992f43a4e758bde5c9cd6c9caa36d27254ab3b559e9e2b29ce5cace2d67dd8eb49ca89829cd3c76aa3315b567d49dc589653b4b13be147b962b2a663dd27a88c176a6ca8a42544f39c9527ca243cd252ed9e93a2e63cac2ed9e63b46afc7)))))))
(br 73 (br 185 (k 7 14 0x4cc619574ccd346d9e4fcbc4ceae609339c9e63b4cf97b5c6b9b6699864cc97c6cd36792f46ca35dbbc699ae136b72732f54c97d1c99a7297c6d2b67897b04a34adb6f71c6a38abab2b3abea9ce434cdb306af414ad477b8ed7584e59acf1daf78d8ed23c5b95259ada69bde9717) (br 192 (k 6 12 0x19f37262a2c5cacbdc3cd9e3cd76151395ae7b9a6a95b8d32ccdb335625a9a21eea91ee76da58357) (br 199 (k 6 10 0x5354750c396d27cab2b0d2c536d2cc9f2bca6268ccc7b9af511e6a394e4bcdb35ddaa8869bbe6634ced294d7182db7b8b914ecd29479a36b32ecb0b2e95ad59e33da357) (br 206 (k 6 12 0x26f333dca1c6cb4ac2acd2c7ba875111e53abe978db77a2e35dda3bea23b460b6dee08738566a911e95264a52d4549f26d966b9679a357) (br 213 (k 6 10 0xd33ac9b9df333dca6a86a3c6c57ed27cac2acd2c77d448b9ee35d4745cf7af9173de5e46c5bbdc346367bad49734c344b545d6ebb679333dc5baec5a92e5db3cd336ddf57) (k 8 16 0x135199636c27cccd3134abade499a8ea6da5591a6999d67b983450a6d555b57ed27c8f9b0ab34b13350dde304f36b9ef511ae4794e26676b5ebea38d33ccdb978ed2ee2e34cd72fedb7b8b7137172ac2ed9a5cb8428d9adb34dde68866c6c5bbdc336367bad4a8a366ba5c5b9e6bb34d9f572863e4d14c6665a5318d87ba6672a9aafda4f95669635cf7a885997779104591236b90e7589c932b2de4c11670a495894e499307527710e90a6e4bccfb3afe2ec70b070a1ee6da1cd73af2e8922eaf9de34d9e9b26e979ee8bcac5459ed1abf1c54e6aad9a55a575a6a86ac8d34cceb3de8a35cf7a88d729c8f57d471b72f45c769ae4bdb6f7236162cd2e5c28b9b669bbc2dcb3549325289b22572177614ad975ab3c2d4a567b46afb9)))))) (br 66 (k 8 19 0xb931cc11524b939639791847556da612b1ba8b3c2adb6709e62363ca24752838d5459f3329e4d8ea44892a946f1514ad67471a6b75659e134b518475224c1545b6f7055c95392dd8e6784a8cab76985bb1c3cd524692a4cb3d6631d6a36d2f60bb4619ee3dd6e3b4f7264d733cab16e92b1c67b0d4a33433cc35154b61545121e4c346844adcb34a844bb4cf0cf3dd6ed319ea1b1d523b53322e97b8cf7608a8a36c2912cf2b2c2bdd73651da8d9c6679eeb18e33de961ef2748d31a8867da531546663048db3c79a564859f331a62dcc16d9324e4b767bdc639a6678f35996a36cf360bb6af8f0c144aa2565ee49454adcb3244952d4c1768d733c5ba9a92b1cc32547bb347bb06cb8105aaddae6193319a59c6c8d8f34b8b369d5d9e55c5b9a65a945b2b3c6996a609aeed25eb2a2e95b6dee305c773) (k 7 14 0xa3ac42a56e4b956599a64bd4e7798f330a37c854b5c91334c1709e6bb15f5ba8e97a4e538ab2a679adcd36b8b763bb43f8ce3cce646d6a2a4952ac9ba2e8d88726e46b726e99a5ef35d8832ecf34b9234ad8e2c4cd69b3c639a66d869a3c5aa659ef7)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x440021004000000000000000000000000000, 0x1f3c4109400400000000000000000000000) :=
(br 121 (k 8 19 0x4793e187435055e50a769ec8423e8657b95350d357869d2d4396a772b1276d94156dca34e6a95c7c5794e0b153abc57a671f658cb44c9b5b91f5c9776725660869b952b4d63f5f25661872a6aaf6589e95acb1b6c18fd5c65a3e9a9274d55eb8acea98c395d3cb2b0296a3e0fea2a42af5b8b1485722bca1a84b52e52125a95a8640ac5862af4b59c94d142d55e3ea54a1ac58215ebfa3ec123db71717116e5a973215782bd615be8699aae9dc853d0db2a55e4ed8f4f53f67939612b3572e4d330e5615f579a895af7574d6be2a4c32e42c5825c95661cae9e16e6997258abc4a68698a8459696931a6c683fd2d62369872d8bb5c91a668d82ed0e4ab0a71cd53d2c52b16a99b6e3e1ae256aeb3cacb7159bab3ab096a4cb325ccd69ecf) (br 141 (k 8 15 0xd3344c110f671a66b87f96aaf4b3dc5c541094692455226abca82a9b493226f17126a3cad532d2a8a8298a8735a589bbbc98c5ca7a6ea3cac28ea0cdd2b23552508f3357b8b74b4a126a95abc5a66acb588cb6641d4b19a9df691df799eb3c32cb77b8890d39ba86a92ce6a2f35552d475a5432873549d294c62e16a5d972cf958b751ca5c5ccf68bb42c59e26ad1939ae49cd77294f2bc791323ca525cac62ec3) (br 101 (k 8 18 0x9512a43a65712455a60b1c5ad315cd61b4b12accd4b4b12ac8c750e53210b7c4927bc890c9e52d124e7b93b2d254a533752d6327655a53273dd5e2c6af3dcde2ae99b5cc751c9dbdd1e182c735c2ced7274f893a6a4d7122b4b5bca24bda96938ababaa49ed663edb2462666e16954442b8969624d2624691698921472228af289892151a58aa499d6468a66ae51c53d77286af35d5337264a7a8e4ca6723b0b3c5b89f4a44493294c9d5e6b99ec3) (br 161 (br 96 (k 6 10 0x2dac69bb94d154cac92a55c5cb10fe0a3b3a57274dd5e4dd1e2bd9f5fe2edb0c7b3aa6958b18bab2ed) (br 81 (k 7 13 0xb94a542ab926968b757bbc489124ca6a284854b572c70931fd32132bdde4bad11de276b963842a5a9dae48d4a5aee5057ab4b5618579d4ab4ed722dda6688a963b6c57c63d3caf6b96715eb1aeab6ab3214ae4eed) (k 8 18 0x276c72e4a88f250aca9da5a3bd17579a2c30af61a4c50a765ca5a49aac4ed2945cd757917479dedb142b1242a8902249212055a0aab6d5eb5125a22a2db28aa0a77212c42b5a29a9cb895c8db4842252357926546ca96a77895480bb4156872af4b4852d4a12ce90a7a6da2629f2159cdb33d5e2c32135d137690275aa40baa92b4722a4d13b48a15e49b4489254ea2a4e52551a484e534712409e46d91a3ca42899dab9bc85ac5ccf2c499a6aa8af365163811b6679632dcc94f61457a5a9dab49d986579120baaf27624a5a6954b443455eb529690a84b19497f53ccf3bc31d452d62e77a2691abc99a4c31e2e48d3367d5c1a53d5096256a5381acadc2bd86559623bc6994b63c5c63bb4579de2c5724db3d6e99))) (k 8 15 0x99b1cd723e3791e578d24d93b5c8ab5c53b21dae224a92e5a2db26e47d264dc63d3cf79196635e66cf0d13aec664d26a9c5c5a8b5242af5690a52d134c840932ad1134cb47122b48d2148914ea12c4f245eb231ca124c6d9dea325d72c30b99b9ae93830cff4b514f78b9623dd177688b956af24d8122f7326f2d6d8b905bbdca363976ed2c4d72769b863aaca0a6247ced175493154475235722ad175c6b2db18e939ae8b92b262e5164815c6b234572c3abb0491)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x400021004000000000000000000000000000, 0x5f3c4109400400000000000000000000000) :=
(br 137
(br 123 (k 7 18 0x670b33696ab8a4d854b56eef1debb2ac5db5cc134d210b9215a6608c15d892d04b8cb531165214da3fa8aab87fe0b6670b13392764c672b5ac251e4a2628d6ac3fab91f53525d998526c9de5f4a2af2d505294c6f618529536dac71574eca1a7abe4f8b9a8abfac69dce5578fb4c5064a55e76988959c929a2b056f1732c16eb0b2d1b90a4a2ec9db062eed) (br 118 (k 8 17 0x7f1b53317f27cafb5899d5ebebba77211a259a676724259d4c21c934cd9661be428aaf53f2e99b6c5b93e55cd34cdb62dc9f36ea632c699378dabc9f7ccbc97a77471e6698d31a7574cdb628b5752ea6266cb7cc7c1a6b73ce3e1a72f50eca9d8555a675cbcf39685c55fd4b02bcb127c897d855f50eb345ab84ed6ed390892a86d32ecf317669b0492a7e97170af34c2bea6b3d46ae4ed574dd43a58b39a75716d379983b916549a6af077aba3c9f5bc54eaf5f9089ba774b4852d8b83f96e65abc8b4cdb6d7) (br 93 (br 121 (k 6 8 0x2ee9bade167abb456f1f1f2af04fd454326ca957cbc51539578e12f2b7968d1336caab85bd15571574dd6eb6ce63f17) (k 8 21 0x2bca14b6caa2adce509ecbd2513d9788ea3ab95723d872868e242754e54d4a56eef4dc0ef39285214b5de4951b3052d72b5c2855a26d465b93728e5ac704e55b2d60652928ada39822af2d50d314952f145b2b021a34d14fbdab669cbe5b2913950aaf4726216a58b34ababc2848925956a59c9396096355d314e64a2aed397c7d6f1732c8b8978fe266775eebeb7b5c5356e55bbca7b1d17ab84fbbcb79ded7272a2c5eca186ef27c55d6e9ca5ed7b98ef45d2f46c52942b726861ab4a32d8abadd2f46cd2129a3956bbaa68dbbcb727c28d8f6b91e5b93f2f16e56a5f1749877a2e97add2525ead46d5e0ef8bce53319b2f267258f821e5e8f98eb712f5ba3e9327d96f92de9793e2de3e0939caa3472375f60c3356ea3d4c8fa5b2f2ac9f2ae50a5ac37796655caba3f392ab2d8b92d32e42e1)) (br 88 (k 8 16 0x27294c84db4cc2bda679829b5157d5cd34cdb6545432a4d372cbc4bdf26dd1c28e97aae9d8eed32aeaa92b512a2af7c8d32e5251a6c372823d825a9861f8be3793e971fca8a6e94abdb6d70cb2e5f22ae9b9525babdb6728abadcaf395a71f028d268fa76b735caf669722b5b66983796ca148443b4c7f16eaf61bbc52d5e5a850ac690a5ab76994b618d3609391a7573ac5b9d74b8f8eb1a6a59de75d5e8f17) (br 143 (k 8 18 0x28b4f4dc185699174f595674de737b27226e59ce5a6b5d2c559a75728255aae893bc9292d16655d456d117d5917c987f45ef6b73beae18f513bf0e4bede458b73be6622f574945c5295ba8e2de2e7793f2f305a6db05bce525638b73bd873949ea8e9cd46ae16a66996a8ce6c631e6616f3955d25a58c73bd5f3abe46da2e75855d6e609725993f17699dee102cea2af952af22e598ea1b654b2cc120d5eb7ab868add46f3054582db3e4d1578af778af3bd6e5199636e66a59d693) (k 8 12 0x2e4ab334c157c35df268adc2ddaf2f0f95b94a2ddae335b668bbc5ba8e3e52136dae2bceb8b9de09ef9332db30ca39de8b9878318741638b751c2de66579d6d70d7578e64b84b582b7345d717236ef498c351c60986d716e61c5c6052d8b9aea3b1c61bbc5b9b6609962bd8693358b751c90b5c2dc8d26d5e75c5cef09b6d986c1a82c71ae5b8af25ceb8b9de933a8db266979d6b751cd70a1b0cdb5792e75c5c2bca14b62e30e6ea3b1cef16ea39ae1ae6dabceb25e2e77a4cff29))))))
(br 139
(br 143
(br 121 (k 7 14 0x5152f135bd8afded5ba2aec2bebb4ae8a9be1c254cda2a622cb45b7858add452ec9f5bd69a7abe9bb4c3368b630d3a794e4baa6a08acde541a2d5c112cd3056e538b726a60a5edb5782aeac955315792ecd1c2c129e9b8d1abdad765054509f4c5765657b55d635bd3da739) (br 146 (k 7 15 0x12f698d363ace4399a6795756db7452ce1a6ad1dcb5ea4895ceae9babe9d95f4ee8255d5f4ece5a2ce459f32352448d3704b3651b4e557e7230b916a4b930b895d4e52a68a2b4895ceaa555f2c085be245bdecc48a956aaab9afad357ed234c69ac4669a6e133e834b) (br 151 (k 7 21 0x53adce15d9ee7582a6ababd9f3ad77bca6eaaab4d10e5616d2b8d3da633dc6c1a5634cf73ae774517ba7833e525cd4d59a2a6b2d2aeaf85b9a25799e6d93f4f2dfb33ada6c19c629eafb4c5e5a643d5ee69dce46d9a2679535d9d65a4b4d5436da33716e53e3da74b) (k 8 20 0x96d65815c56915b54d8596d044d69e3b9a33116251efe296aeb594b5ad3b19a5b72e68d8c3dccf49dcc668a5d3cd163acc254b936d8e7bb8ca7aaea38b7aaedb4dc6bbd8a7acb7955d375794f2be965ecc755ec69db4d6e1a677b3cf9384aba8e1a74f57d590a7471a757b18655b4a755d47b5a7658d372ce96b733869b3cf91a2334a13452641966718eaaaea29caa5384a7966cd2e5ad66452972d169adce2344cf14b2bd634eda67b8b92d58eb73d8b736ce333ceb0e35b91ac70b7c292a5c9cad3428cf0b36395e5d926419c6b747ce454d7353cd32cd639685b8ba4c94a559622ddb62edf2cd057adcb35d9d6d111a6d85cb8cb35bb1c55f82a285654ba551575b897169557d6b323dccd12ae12c4a7b6f0a17266adcdb68b4e72ad28eb4a825066219a5796ab736c2aea2f070a6175298b8672c1))))
(br 157
(k 8 14 0x49ceb55d2d52ca1a4a5bcbe36cb160925bf943494d73051e4e54b55d43a7860b4e5eed1216996d18ed3b785bcb763d1ec727ec64945bcbdd6335216bc92ace95dbd2f93b8c2b5b65589354d4f5b9c628aabadca949c5b956e3608471215be5c7717c31b2155d6e5c93660d3cef1829f698b716f4f08355d6eb6a6aa7a3c17d4f5b93252abc719a69f2ac9a9a6ed63bdc6893159c7bb5259d6c69d3eae1213e4d123eea5aa6b4f59e722c6ab9a658ce52113245a3e86242d30d35bbdd4b23e5e4d423ee29a9f3391da549f345169549f29ad2e4acf)
(br 150
(br 96 (k 6 12 0x19a4a956709b7470d3978e1669b64a8db2249563b8c51e724a952b10b1c294fb3870ab6a7d9581535599b9375fc75cbd1b536ab292b29485854754d65294c53942aaa555753a962ed) (br 121 (k 6 17 0x5b5352a462696a9afe9794b4bd27a681427f1b5a6b1514c32ccd1155bd8daa2aee9eb68b75b4e1516b6242d3242bb9bca44c54f699395d9661a6439764dadcb368bb45b98938535619b666a4ee3) (br 141 (k 7 13 0x29f396054129c2deb6bb1c22ecd35bb8ca6a82b294d52d47aa8b7384d1b994f60eda344bbb39213aeb7293dc152b71555bac5a65d9720a569adcab3acb92eda2ed26a779c2125523dcab254cd2c4529a2c32cd322a46196699338b69df5528290a7335254f63b4ab24d47294cd28e52ae4c3428a0aa7211b47f5cc4da4c5c99ab30eed338d6ecf) (br 156 (k 8 18 0x5d4b2ac62cb2960d635aea671aea58d6ba39b3a6e14abade2f676b3b631627b9da3e495dadaeea6356f676b34f29a0e35b9db6b55cc2d8e9f7916fbd8da488a569553c6aaf732b2a58bdb1a4895ab15e42c4f7c2ca69eabdb4a5ac6bd92275a5e2d6a59fc910e35bded574be9e1cb4f4292951c6d244f73ad5756d9c769c6ac9ca38cb6a94e5345754d4eda7d8414268d658336cf7b28d11ee9553eea3ddca2ec953dd5b31) (br 151 (k 7 15 0x38d832b2a6ca4acaa6a2aaf6512966da661b0629b6f60d75595711da99a9d54cfa9a90aae555595969e9adcc17675addc6b9959bda9b7912738e9f671da2edee71d84ab97b3dc912bceb55d27a68e149e96265619ad6c30d5e15a48e4d8354d767585b962ed2ed292b5a63adc737) (k 8 19 0x12938c949c6db2c477a4ef9159b19316994761aa65bd815c45965255df35b171aad64a3972abab3732af7917953a82ab8eb55eab672f2d0b32ab8adde585a097b2ab6f2525cdce422ab7b56eb34f2966dacebcab3373425cceabcacb31a6999505592835b2ceb99d779179add5d6d1c676cc4a5cdf262c74f49d4b176aad5d6d4c537c49535cceb58d2751d575b5671ee30eaf5b17356c9b7b94e76cc537bf8f9344adc84b2a8e58e6248571adaa757ba8a98c73adc659e64bdebc7b9eca70bb3de9ea3a969ba62d349ca7a62ada8f57b58cf2a6f70c75c912e31a659986b9ac61eeb95e6b6a9d5ec2b7))))))
(br 87
(br 123 (k 6 13 0x932cd2f304b9ac62a49541adced1823056655d265bb6c9a9b655906a989caaea7d4d6ec71414a52b52d394d4938da9a978a94d64a54d7324d6ecf) (br 103 (k 7 13 0x142abd2d2f334554b5908f24d65e669355885aa4c6f3b4a5428a6cbcabc84cd254ce2146f294b2cd4e31b03f96a951164a96acd26ab7a52b18d94b55e5e4d4ed1da792944da6ad124a5aca6724bd256068a9903dd2eca34652595295bcb1d15212985aa2c44aa43a96ad12365daae29a549b49863d0ca9ce52f24357514d99263daa655cab4b418652aeb1ae65313955d2a419dda6b7) (br 118 (k 8 17 0x68d64b67cad243d2c18e5c9826896b43acad32729e4be8721287251692d69692aaaa1b03291695669693854d0d4f90cd490cc4a18accbd4346cb4cd5254a696b1a433710a345675b5a96456f0d1a7ac6a9de4b990b6128659a96a7cdeea31cb93056a9aa4a2cea9abf375653126a68d0eca59525255352d6af392c2d4adebc93992aaaad8304d357e8697d85275a5395c4f94d591b2892aa6a1ca5214d70345) (br 148 (br 192 (k 5 12 0x2249b4ad73a5c94ada62f30fe3068a5a88963d0cafd8ca5ace75c6ca1a9a8dc8426d733be8727) (k 8 20 0x16b5be4a395912d55553d5b9797b2d4c7a1d2d31287272c6aca86a6af2b396ab68b136e4b3929f4514334d6e0775bb4cad5d88de15271696a471a5d5531608349264496ab7294993e5a22dd8f8f18e7594d4e5674acbdabeb3a578556c2a6ca9ca832533355a5859d4d568c7359874bb486b29cbb56ec62732f2d2aa96b4b8d868d0d4f56e4e2b4852d4d131e42a2f1c6a59153d259c9435055b9399190a8bb9092ad4afda4c7a5959536729395ba2875b04b30935bb4cd131c24d6e569e6bbc7eacbd8952a4e5344c7a5869aecc15ecd13ae36344c790a4e54d4353428552214ad4a9a231dcb4b12a619f31b2869cc9c346867c9af60d5334e9f45b2e74759660f243a24394893bc772856eb124d861865bd2d632b697c85b649d213acb56b84aa4a50926b72cda630cdb3e5a373)) (k 5 11 0x14349535505812d248c6c98d5c2c6abd0cc354d6e335e62557556b032126e9aacb45)))))
(br 171
(br 66 (k 7 13 0x19a4392a7f1bc8f36c69bbc909214be363f94139a96639394956525661d1da6cf24a2946695260acd7354c4d90e9315ad35b8b6ce5214bd2b6d85cb4ccf70bdc2956e2dd9e5a9394ad252dd8e675255a5394c582ed) (br 59 (k 7 13 0x7f0be69d7c5896eef12e8f14b92a62958b19e6b729c9095a8db0697bbeb6bb1826d87f25d4f69bb42ccb18da72929a65d83366aa7a6297c6d254e44958697478d326d6ecf0996995634db62ccb52ec495669787349a3d9ef7) (br 52 (k 6 13 0xb1089294b926d6e2c53247b3c25e9cd3d732249b5ba3647982f70a7adda668982ed1127688db3eca5dc9b10f835952b7b85f21ceba38733aeb693) (br 45 (k 6 10 0x9b5b91ecf1733074f4c6724c9535ccf244bdc21ca76999eed28e538aaadca536dee29c8f7688f2dd9e93) (br 38 (k 6 10 0x121adaecb10b926d6e31d3220d1ecf125b2897c94e5516f2448d358bdc167454c535228ea2ed4aed0ef25d5b5d8d323c97538a723dda23c4dadd9e224ad4c5731836126b67113554adee93) (br 31 (k 6 9 0x70962a3aeca705f2e49b5b863b0c8347b3c2cd535bbdc23d9e68982ed0a776a8e1671b34cbb136b709b5d8e68f678b71a65f1cc875ddee93) (k 8 16 0x176479df4711ea725e5b91e53bb42ce366997619b1b4785f26d6ecf0d34d91256a624bd691db31606e6b6981396c233ece596aa33e56f7143515475d869d1d624949928f1b52c2ce367f16ebb09b5ba4ac716ed3678e10f239567b2b6a751326125f792728924a9aa8eada56b17b8451d5250951d66a92dd40d0f5a524b452d4c176a8497a9e3348760d4b564dba393553c5698347588d3304c7768b746cc123c609a66da4dee05d4954d498ce38c6c5297249936b767854539de3bd475d8bb1fc8729cc7768d336cc12ecc77b8d12aa68a645297249936b76788c77a962ecefa398e09b49adc3f9de37b4cdb31dee13c5f16e7f3dcc776811f6149c6d4d4e447c945a95263a6434cb3529722ed3617c9b49add9e31)))))))
(br 80
(br 192 (k 7 17 0x252b156d53534cd14d2c5599ba5630b255ad5f46c5ad357d5c492a9ad4a87655665251e6b4b262f7125a38639fd6167cefa1a6b270d3a18a1a247bca4ed928952acf736ced60d1494a8aa6a369aa6321) (br 199 (k 7 14 0xa6a869ac6ceb179a1a52b7a4a95a6b272534b129a5b3cf724f4714b3ae8e2d52594931245217bce466a5e50da6c1ada4d5694bc26acfb4a8f2526f29a594b51dee31cd32b4d12ec8d9a6cf0855ccb5a5a9ab3a4b293de7256438cb152cedacd0ca3d85294d5390d3a3a86a6c964f65) (br 206 (k 7 15 0x69962b6b067bce54d042983852969f29585254c4a5a6293cac71b0667a9648653434d4a1a6a26b595c58929b6926f29a59ee50d4d0f99bb3c728daa19f267cc525286b3a4b293de7253d3552cf73b64e0b77292a9a8957cb8c97b3c53da6b3982c3ab7293de8b65) (br 213 (k 7 15 0x51c92ca44c56d5be9e9a929a6ab71b58ceb1394c69ea3a5692ab6f71eea396994d2c0a53ccad2a8db29699d67bc84a7ace79a86a394f9ca4a5b55b94a6b2728656d6953d478d8a3ab37b5a46d699d67b9433dec66392919ea1ce4b495f9cc956da594d4a5254e64e17929d6e56d0d393068b65) (br 220 (k 6 10 0xa3b06b124b292b694a6a76c6ceb272f7272586869ac9c9aa62769ef212629aa525654d2b21ccc4a3a53251a663d0e7253dee4e4949db43938b0a4f4329e7bcbd4d4e68b65) (k 8 20 0x92dbd8312550ef74724b292629a94f4aedead9da2db392cf4d5a6531b3ac2d34f245259cbdca38949ef4f1ef59586724a561a1c9cb7ab67ba8e94d2c758b7698b72ccb5768c334d5b949ef2125e9a96794858b0ab6ac26dacf4726eb6ac2b3a5ecf4a467a5e58cef6956d9bd6498b0ab3adb4d1853e68e94c945ee36b19a663d0e722633953dee565255c53511eaf99ea19ef3926e9296b2930aadb523e4a934c69e149b2b5a99ba9f69a59255354334adeca43be86a69ef39938bcd0cbccbcb394333d47b0a527bce49cb049ca52adea4536529ae468b651358d84be9ea1b4c34cc1a796a92ca5839c8c1a872956e4e7584a583a7ce52f56d2b495ee24f7b5a5633dceb4954da3a965a5291b697b06a6ab233e62b9adab38c7a194792ce49cbdca1c9c4965ea7d2c49d294bd91306864be6eadd16cbc7))))))
(br 178 (br 59 (k 7 13 0x4dd310ed8dcbcf7296a79ee7694f94c9c759a652d5f54cb51b4f9928e598ce5452629aaa6a383d99e47a3679cdc75af6afcbc3ced2accd69651d317b8a5b06a9cdc33e96af8b71eea7259c95b54e8a93) (br 52 (k 7 13 0xed97ace66c6c66bacc2adab0a62c7272f71da948b531c6d679ef4b159495695352f4e5c631e524e5ee4e5db272c2c8d1467860dec6d5a4b55d92e26c3752da64bc9ba6339759354e5ee2eceb136cf34c75b3636584bda974356e8a93) (br 45 (k 6 11 0x18252d1b5168eada9c9792f9ca36a2b8c63982ed1b65999a6998ef716a52952cf15351da692a862ab2f23cef33e367b88f27c72a372f33c4d64ab0bdc479db43a58a5d0d5b3de8a93) (br 38 (k 7 11 0x1db2f3349499e76d2cf72967b9da948a7a5ee33b6872718e758892c8b936a62335f238d293ddcb391527cac2c8d1469897ded395a47f8d9ee4bc8f33c3459e7b9fcb9a6eadda6964a53914eafd2dd6585791a6a5d0d5b3de8a93) (k 8 16 0xcf4a4c2ae692da438ccf3b65eb399b1b0959ca5276bac11929c7b1c9cbdc64463a26524bdda25f8b18e69af6b69b59e16b2f4e5ef4b08f4bcefa1871cbe9ea5a72194891b6e3a39594e5da4e4d37bc9c9baceada9eb0b23451827296a60d2f2ce97dec7f8db0246eea29aa3c6ed254ca3c6ede286afa9aa3a5f3913757e72a3a9a92aab69699474a4565539ba4b39759397b95f4bd4727c85334cf272979895b66e23ccfa1ab78d12951ccf69982729167bdecaaae61fe6eadda48d9ca6089f2dc87459eeb509f76a52a3bae963ac33ec34b2f6a5d0c75d6cf7a2a4ca3a861872f59ccd8d9d650d8e3ac66c6ec67b897bb54731636b3ca7bde9638d391c747159a1a72ed3de4e1ef67a286799b1b1936056f67cfe4951bb4b4c9cbacf728634d1b22cfe7b9556bd734dd5bb488b3dd6a57d2f75d2cadaa652e867bd15263f))))) (k 6 11 0x505434d434e5e47929b7ab62b694c6cd36788f5ae8f4b1252c294aab2f4ae96f716a729da1ef4b1ee5a9d74757e4a15f3f922d352e8739252ad8b5769ef21))))))))
(br 119 (k 8 20 0xbb4a424d6e16e935895e2dd76cd34c23d35295625a96e2e4cd0674badc5b94aabad50a0e62fb346b21c952c23bbdd3d26c56f2ebfb0eb7aef73272a0a87ab19a7b96f5dee79d26f8f08726d6e5de0495ae66995363cbe50c5f34eee344c7aeea1aa6b52acbb398a72dd3757499333dd2f4d45bafa2266b571ee9a8d32ceaf8f14f7b99a2946d4d5624ad9458a52a8e05422469ac8452a46f71264d9213dd2345adc10a995c94e5094acd0917b99a90acc4996ebb96b3c15e54ac56e2ad2d2bd761ee2d56297a842d5ee9ea42932424a9424896a851522ec75246432d678adaca1f2c4a4eae96adca31263ca7234a5a50aec9c9f296acc2d5397ba7a5dabd9ae1) (br 123 (k 8 18 0xaf32ccd19666acc6696a385225d899225399a86d2d4aba8eb09fc9ea5a58a44bb1760ee59a3eae2696e1f596578450e4ed2354296858a64b71267132caf4b732244b5c4cd552cf176093c796eaf153a7a82a6cb424ceebdaa62148f5f4b759d5d9e1267691a27a229db69665894e66acf15e54add9721182668545665aaa4b94a45c854a4d6357852a44a12bcb559a644b529549624b99a5a89aacd5e7b67cace5) (br 107 (k 8 17 0x17667dd43359e9994e58a644dca151d9f894e4182995a5294a9032b12f3b9422c4ab658febf8b72ad5e246bdb1f574dd47679e62bccf9585099655ceb57afebbace32e8f3553ea6a930c548ab3ccc3b386594296ae74f27b57a9867aa6563b49ecd5552aa162a922479ab9395054352d559b8eda7a549e4d4c091e3ca52952c937604c78cf2acc348e9eb3a5ecb3184aa6a5ccb433cb154b2cda48cc32aa5552b54cbd870ed33e9f7719e61dbc769e661d9c226d2bc8f20e691b3cf354d5cee3b581214cb4a50209ad854b55686cf3cc32d9f4f45c849ea5a42996e5) (br 147 (k 6 12 0x9cb4ccd151505da79a52d116a5c9e668aa49a96294acc28c5196294abd863b4b168c632cda666be49694271b952b0a9769662ae65b95860a1af91e57b0d2f335f21fd5f2be56a7) (br 103 (br 151 (k 7 14 0x265694e435361625512a2b9a7b315a4ee54547bd8b4cc6a6a915157c5cd61c4a7335614ee27b35bd8b751d57a9b44799c629cb751d2d55ea654ca9b2cc64d465d85314dc63d195b5854f4def6f9346a9955969374cd4b5354f29f7b54eaf2109eb0b5368c346a2b7a7af329ed330eaf2b) (k 8 19 0xfeb712d4e5626698f5de96f904b94266a14d2966a52555596857adced48d97210cb90921a5a7a254794f52ed125b2b26a2d4919435a54153d4bc7c84c7be452f1f3527b2b0952d55590a6a95e755e29ea5aab2110af929f2b1a34d29735968b8a82aac84909622978f6e67b35296f96594b0b530b69a5be6cb370af5baeeb9aca2567c99a2dced90abc6064258a66cb5966f5f13d90ad25ed522c54b3353d0f228553213b9414f49ecd5661525cc857152d3d68876e0cc1d2cd17ca562eaf952d3d0ee59c84a8cac90c8e9ea9d5c9c8b5244bb19a9ecd4a7a6b7b598872a2b0891284cb5067b3553d7b5485854f65acaab94d545294e65ab13025a6ca96aaf4b2669ca6e96951abb35f252d3d688599c2b4aa3574b65747)) (k 8 16 0x5d95255b2cb93cccd1967199b214ac3b55b2ed292ad965a9727199af930c768f65295638c994a586d1133968f94d6ca65899b2cbad96be1a6ed2a4d122cf95784d5da951a660aa45794296996d107b34eaa2beb69bbe432da2b2b0c30d77ada6e9eb965e5bcaf57cc7aa29ea6626487385db2fab8afc84e53e44a8cd34ce37c8ce548bb3b4e368871b458672cbe9eb70cd7ca9e728cb4b66a48d536bcd32a69a9cb2d55d6597d1c2a596618f94d438ccb26df22ae65b95872f5b95f129729527ccbe8ea7))))))))
private theorem closedC4 : ClosedState 0 238 (0x400021004000000000000000000000000000, 0x1b3c4109400400000000000000000000000) :=
  (br 134 closedC4_1 (br 138 closedC4_2 closedC4_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,true),(103,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,false),(129,true),(103,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,false),(129,false),(125,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3.result
