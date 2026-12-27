import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x400000103004000000000000000000000000000, 0xc440a400000000000000000000000000) :=
(br 82
(br 95
(br 148 (k 6 12 0x157d8b3ac49d216a9f1a6731f1af332669b896b44b529e3f0731274a9b2127ea7a3e9bc2c52d333dd3fa29ae6195f17) (br 83 (k 6 14 0x14d224e0aa7390908f775584f2689221ecd19c8d45796a05f4dceea99e4691d55129ba44895e3453a992624ad333dcc1a1695c7cee2334d22457a643bba48f9d235ca99c2d6064db3cb7) (br 31 (k 7 16 0xa9cac67aa71f1471d25a95a1a8f945978f6275514f97f8e94625c9d22ccc8c939999844e63e81a66978812f60e27c7b4be42868812263ab52664edeeb6ab247e9e25a9cc7d0727321435d628c972c3338eb449592e57a761671981a6686933909036790325d374bdae2fe67a7cbd3452b83b0c4da6617b5b28a5ecadee0eb5b17c9b81a9638d766555f17) (k 8 16 0x1311150b474624e9565391863e8ca3b4f11fa291f4e899224a95365a2f52d3a5b153502a3ccc9db02b6ab2a7919225594e68a8eb441e497274af8c89d4b4af90a1a8eb0c2f4912cc754c882309a2242655491240ad42d4a925e7e99a9617e065d91d7b83d91e776555f1716e8389cc7d2f4dca9cad1d103194ccde4ccc22a4892056a0ba9cc7d331458f8d249c1d2d23f2b1130d28b2105d8fa671d689192f53b4ccd140d0d2669dc84cf1a295c1d861575b5ecbb4ac1deae3dd7a81a937f1d2a4a73c114f97b5a5153e40d8795292cca72a7a62618b9cc3ad1d5a897bad45475a213b530d4a29857f23aa351e661ae97c65214351d618c3a788fa3b4f30e6235d1d273455fe2e5fc6128a8eb446f17a8e95eb523a8c8b5c4d3c9099e83b0d312b65da56526fe30c5ce625))))
(br 97 (br 116 (k 7 17 0x1674dc5acaf4ee4f073ec90c0c83ccd310bd40e432f4ac2d53e59a57290b333ca79389f4860e24e81e1d639785aa7cb39493395c2c49d9e9782cec290c9d2f5796e27daf1d122578af4cc8b081d2a445789a3fa5caa068b8ec490e577a14244932af22c9cb6490aae4093291ba83f922ababcd91e8d92256b171338bc3453a0eb8a1b51) (br 81 (k 5 11 0x26c4fa06314ee4b91e2657b070c58391e7dabcb726e7da5e83a4e9492990b5c96a570d) (k 8 19 0x4fc5c8191693b5ccf16e94a32117274a51983857a074558d3915f274ce2e13f1709f22e2eaf33e96265335454d4e422e2e5799f4bb39e42762e2d49d2ee0e679ae010a731735d2742cd2d9272bea448b9ae93a3234a0449e728c9c4679ae57a649e4650735caf19834b64912048910234912712091d464d14345d53e47a0eb1c5cd72e825cee8395f1733c535372762e85a3a8c85093b59464e29f13e3d932813ccbc2e93a3894335d073ee9a1c4baa441cc9fa68e2818c835175d91c5b11c94558d3b11733d07a68ba3893bb0d64f2464716c7322774d175121349f104612d435cd23a8f2449425d081308ba229a2350b38ba8e5b99e22daf4d6c897c64388e4b0a9ad9107a6a271213e45966af284459a21a51250b6493a326caf435eaaadc0d3b9c86b99f4d624354e65321))) (br 104 (k 7 14 0x2722e8e2364994651d5eb3c2e8e2a929cab27e99883a8d213de4e4cc7dc9eda28d6554c51a427bc9ec626469ac893a8d59254f7a78a33dc90db5572f6762eac8ab2a32b3218eadc1b3219390e9d94b4593747d2723c9f518bea448b28cb549deeb317a4d966eb) (br 103 (k 8 16 0xb72bc2e92938b5ac49324848a978718589d9165da7c94d4c8c912b0c752f1668394f0bc385492250975292527121697a6746b50a38ea169783e8aa38aa4d92453e5387493238c742d9162aa352f27d5e13ea31468b2bc9129d8a17b8b4ed5b26d0b29d6e1ee379169b50c29c7d075d840952459768710238a52a325e5dbdd6b4f2967485d89120ca162a2c8c902549b2b529d3e49cd74c6a623e50a065e9b327121ba94f31859450947d29d1b6b23e598909525e966afab82bea996757a2a5a90c7d4324296cdcb3aa72f0978fa8659e5f7b5d89da5e9ba626bc84b9b0a2d51255e9f1f48d0d9f857c752912d2d72ec2c8696fb) (k 8 18 0x21d371d2a725c29c8b8f8f6af08b8f952b716722c5338c7b174b7a28e35366213c59975b12363b17176519c616e278c2b08fa8c8d4166f72556e990b54b4b78c9524c9c44cd374fd215b95e59ba63a25c5463e839077badc7dabce32ce762bc349b254932264a9128e33994eb713e5b94eb3938b32bc59a0eb775845d7615321545275b9c7750f662bd09f2f5b25197545c45d3e45d1f23ee9538954349f5b92d7bd1499ced760fcd94ec8fa1a8bcc44f89f8b89f625f6b75791f49c2bc2eac24dd948d2dd0b27e8a4ec5c5396efb1755162e53cc53b598a314741e9eaf2dc8f92948dd2a74cdd6c508b6c894a04611c53a13f4b3dc9526d2f5488b27c931c5221528b3ed461d68b04690ed9458fe75aa490a747da8d6e13249e2ee9484a312a7b946c5579665949f5a92ed7)))))
(br 87
(br 94 (br 76 (k 7 14 0x1d2499f49b0cabf2d49512a519ee5f88f2348b1a44a97e6f1ec3f99e499f4b623c912348b1bc7d0188f2448b1bc719267d0ce3c3e8ca1843d4a8915a9c4364b53ad2a47d2f5192740d0d45cb5749ee1ec9338ca75fd8c18d191a91a0d48d1bc4a3e87d4a96ab3) (k 8 16 0x2dca72ee4275a54184aa41d2b47eba8d055348c21e828cfb19248722c8aca3234a567212a5509590d743d7483e92ad886439095acb625917eb6ce4e95a9215b4e946515469c40d29b25c8b24cfa3a4f728d5d4551a13e97a3a5923a98ba49dc65394ab040d4592a8694c6ba8a94f2ca97a83634eceb127348b3811d238cc438b2aaea83594a838a722ca0c30a556ad911e7b96b30c8f5189f4a97e1f637a54bf3dc49c6f4a9ee5fce4d25344a9ee5197f39272bee64b212424d8db167496a2b611631a52b395369204a9e8954f4d228d3c5369f5923f3b2c31d8c963146b312a7b9c48ba3339535b29117698a4e719d6082350ca209254d22eb5aba719094d1c527484b1a4238c753b7b941242759f45391e8d7497ea9)) (br 76 (br 78 (k 5 8 0xb37b84b2dcf22dd0ecb34c8ba1a599522a51797afc8b8894f966c3) (k 8 20 0x3dc952dcbf12a515ee5fb04574fe24a848b9524ab644aad435ce33ad826c9a6679966197e5a89f22c95092758fe5faa4aba848b93e5492ad90fe27ceab5228752d45f8fa4a9a43e9524c5425a92e6cc743062adea8aaea346796e5aa7c4f97ec30184a8ca3eb04a9364b50ce3c6092f3dcbf8b8c12d61a2848926c652d53e19f2f19e4d8fae92fd521c68bb04a12d498a3a8fadcd33652a5b04aaa4d96796a13c3e96a81a1a8fba4469e59628c796197e7109f22db26095219e718fe75aa4fa28acf304bf3acd94a85bb04ca22c9f5aa1c619366b9825f898a8eaeb04d333cb53652a19e6ca551611a9cb04b58685ab04a1818659f6539164db3c4d24ce33ac7486643b64d725467b4cb7304bf54d8c1d2a9679ae6c88d609865f87b9318bb04d7364bf4a82563aa29227122c4885a7b1bd6ab3)) (br 58 (k 7 19 0x274b5304a123450b3c465394a4d935cb7388a2489360471146a9c9e4b53dd4245c43942b560843a44c12845190eb51232d628b52dd3a9f16a448794ec3445d0d27c8d33d220b6c31b2cf2dca33dd4245d824e9dc6795d4b4978aea093e2ddd487117aea5a716287d29d824ea542bb59505223e830d464a5ee439c4892456a364914a843ad4691e48923a198ae46a55828b) (br 90 (k 0 0 0x0) (br 142 (k 6 14 0xb8ba4aa8d015465c492433cb32de2a1577a2e2c4d3d434fd21d2a82e946aa45d9662a59e5fa542e22aac2e92a5195151aacb0451) (k 8 18 0x254c4a4c5098262adc508e9629829f19d549824494365182c312745e4232e5e48490921d292145ebb892494f5ad1757545a685b99e55312a0cc4679567d245d227c499f4aea2a8b13149eae4be8b1724e97946c36084392b61534b6a6248ba5b208728e3e83a2e90a635d0b6ba521aea624526234a549e9d24aef44a8954f87492b8967a5e08b74c5d2f4f52143586550449544d18469245d238c554210eb19671f41c8fa972909cb02695b47d2469e989af171ef190c351e2e86a3ed0a82305a18c849534b3b054b948c34c69245d1f6cd144a9177494b94a324a4d94668a2503acd21cd85495443cadb71748e9c48e9624716ca3315628448f29f4343ca33032cca94ea344551a27cb31668d4e822a82c5184a722db228a5162e24d4f3ea358251))))))
(br 97
(br 139 (k 8 17 0x2ccabb04991495d91648b149d2d40caa7116adadcb34c88729cb72cd3a29cb72cc9d1d58a2ec8b5ab642dda64592ea584b976775fcfb234d72ab274c53e34ca5d5d272ee9e25cbb4792725c4091abb97a845994e11ea1314c1132b5749594395f53e961d483a84b59085da9c8f25d0797c0c9787f7485d9a2aa9832f2728cc84e94f9752ec8b0ba459d29747860aff5934e0e25cbb3054ebd09d2d595818d35e8eebf) (br 131 (k 7 17 0x4ec11ac1244a32049d314b54f851a84ab11a4cb0474b144c93a40ad60629cb728da24b4c12d42ca724ca8ca4aaaaccf4519825aba57b2704f5826293a5a94667c9d3e28cbf68ca47594550d33ac943ba84398a771a6ce2d4d15f8bf5657a535759ea5f190c52d49d4f85b28da54bcbf5ec54204754e91a1223891b394645dba57a266ada6ea1d648d509275aa8b21) (br 107 (k 6 17 0x1190a78cabe98c0d2d51d43277373ec4bcbcb30a14fa07274a4302b5a965993b274fa76a1a667dc550d1423e98917512948a3116c4aeab5408d22052229abaa04949d53b21) (k 8 18 0xcad9344c11824c9b2bd1870cd732acd3a7a6e3049d3ad3e958cb1dd2d555a230497598975ec2c489827593a265665ec544e542689393657b2114b5150d4c52985a568182d52f5752c90c0c435f6a1936bb9782f6965aa8b1d4a45d9a7194850d9b9214368e21674a7a3fa5ebd146d116a3facc959670317a2d56671c549b99671c864ecf0b52752e2629d31451af54e147214e575544cb5cd65526ce1875ae96aea5aa2c6496a5e98c35294742f607219b9192cd3b40d330bd2d65e9da67214a515ab95729c8725a98a5e85a528ea3337a78a7a8a75cbe8e0bd97a7695a8cd316b0367afc59a5286951858234c52d5d29f59c8b1833d11e8728c3ed3e51c5428d32d11425a9a3219397eb7))))
(br 117
(br 91 (k 6 13 0x1211299faa296a433723a53e46909234b5314a5219fa8e9bb5c5396aa0a6627e4fa6d6723ca72ce169196732c5ed3e2a29d3390c9c5a86924d2a32d525653d315154b57a4b454af64307) (br 107 (k 6 14 0x5a93b15286a74b54cafccb29c93acc1dccb4c8d21325aa7c953a8bf29d5d3d89943b045193659a3412b3329d829317eab0755591ac5) (br 95 (k 8 17 0x71136a915291254a28549471f435159893729e3a454a92d49d1fc7529d2220e9792d7d1d483cec5194f671688fd9d5f53d3f4dd5741c65abea71b881a0ea32d4a72ccbe2f44aacc9daa4d228d3699152598cb5aa1c2f50b485a24cd0b4553295a825a92f4ac8197b534f4a383a9e2671d42d2941d219f89d2f41d49d6888a4c89db45414392e4cd57539dca38fa7c97a661d5935f551838ee1a24cc7cbdb383a93ad14384c9231f2f54eab) (k 8 19 0x24237a16a7af48f2ac12539304e948556468ab3a5323a5215ec7c5e92669a9f37196958484a3595a2b32a4d9156bd1592a5216893a6097a5183049d6894f6746aec4857ad324e46b2c5994e74976b58f85594e2348f29d765a9971fa7832cb346a1c3446f5d97a6996677166659a7279fa7c25c875d89721d972f0a760813b194bd2d4a50252d2f4a52146b45760693aa2a9f12e90a2abb29d7a1028198254aacbd6283453e53aecc52d44e6429eaf596304cb2f5a707))))
(br 107
(br 76 (k 8 16 0x45c5190e4aaa4a127427c9b45c43adcee2dcd21ec8b26d4211526c109527d6e4e93627d46538931d25192ab754b4ccf15250854a1ae921d6ecb1461ee74aa50d65aac549b24e95d514a36096e8b92ab31662ac348fe45136679949554886a2e6b56d3b2ad3abf05fc7d1743519ac88ba1a8cd6752284d9cab0240c59a3297a1acb3028bb668a045a1e063dd2f54966cb3563992fa1b64438ba4aa863a2fd2f23286a4697b2d22b5) (br 70 (k 6 16 0x7daa50d04fcaa20899dc5418ea62a9749462a4a34aa7a4eadc54b3c7b92a979462556ec511954a2e4a96e4eacc99a2e22c45c5d3e266e921d3d28d6ec1) (k 8 20 0x4844fccc90aae54e66b72ac05d54aad96678909d251aa56e22e5d5f8692fce91b4cf32851942b733c392fc69448cb33cfa0d31a55251ab2b72fd2a1f4a7a665d1592eadd821965b956a915230983193656a28c7428a8aaea534e93289a3a4459f65d2a90e29d46a95b99e33cb7599175f8bf4892a13e7ba5e5f87f438bf4bd9e4bd26a9254a697e49a44b7628c52fcb32dc550932fcb7628b72a92a7117e535415b8d4365191add53a0d92859e5f8cb5b8d96e54955e242dd128c9035fe742a4bf565193673a5d13fa9a5ea088f2fd3e5b9562a445c64b710dd56a8109124ca1146ab628a122d6e5f88b2249129ca11b481434365193892250a525fa7ce90a14fadc65aad6a1426ca528cadc45e3294afcb54e853a2e4594627a5b1551d2856a9f0b528d3e8716a3b9168badd8275)))
(br 142
(br 62
(k 7 16 0x2d455b04d305d3a576538e9658c12f5a71f16a548bd5d982304bd69c5c4648b5e96a50460b12508a240ad4a95983047148552485d28caf576304bb2cc5e96646956a92d596156c12a49f2ec54a32bd69bdc29e98872ccaa5592e8c4aa559465a2a08a21c4548e2e956428cca4aa6474becd14657a3a4515643edd2bd6594e3ed6617b19624a11190e4baa92256acf)
(br 72
(k 7 15 0x2363e9f24da253942bb2d4f71ee1c4d94656116a9959af42acb32ec8c932bd7b91f2ccbd4fb2c2a4a1234935d88c925612657ad31192657a2f546508bd17499194955494e2f4e9174515d8a91445d2656acf1325e8e2b0832a64755f7323c9126655214e99132908d7120bad117a8a8ea991a3670ba164754ca7ab5ac9d2bf)
(br 57
(k 6 11 0x1fc4194e47adce315260aec5dad45bb2c20ca73ed6a658a92d4515db3c5aafc32ce3304bb7b8bb8b874c9d171424c982f75b9534f4a35f8548ea6892a4caf4b72fd9e9b)
(br 52
(k 6 15 0x14f24deebb38cab32cb30ea4a8f24493250adcbf1d254932acb042dca716ed32ccbf54ab2749122a4b34c99622479264a9515596083ab05422a5b287)
(br 47
(k 6 11 0x519822b2551d542e9224b5286479671916ad90b3518fe4596a0a53160a64235820b64b8fec122ca34c8a2a04891035919e5fa656a1023a932b5235b23647db3c60b4d4287)
(br 42 (k 6 13 0xcf2dc2498238916508c24aaf45116e2e9126892a3dd4281142751b28d0cf2cc67afd526096a50895285022885bad4bf304ea1615d966a92843456ea2b051a87) (br 37 (k 7 17 0x1a65d966f719669976a726e7b9274dc3f9f8f747adc4dca74c8a74996e55afc54942cf1820a88b184a1564d10fea2a652a2845b9965fa656a2846a264b5328d9565410da2a4a7a29b22cccb45cbf5aa648a152b5134651c8b5288a13a8b52a4a1408bb22aa2add1a87) (br 32 (k 6 10 0x1b28ca2a812548904a4aaa44ab04b51b2448892fd023c9192252a113710e481548a2b04cb3451a87) (br 27 (k 6 10 0x2a4bd1525e8945f9d4204995e952650f71ad3254a324b9b2b5051a64752358218299224815a8c1234b55081297423cbf3ecba4522a3684a8d14e812d55287) (br 22 (k 6 12 0xbd3042648d6097a24d52950995e95265284750bf32d328c9526cad42eccb8f8d134e2e32c60b4cbb7b8d92854f45cf71967f24e7b8ff3f1827d99668c7d6e2a4cb0eab52ed9e102a9345212d57e87) (br 17 (k 7 18 0x1526c9821c8a2152f48d08d608994657a54a5445d52650a35b97e750cb2fd32288bf3a8bab51413ed52688689526c92e451353250851b04972846a1c4c134461284895a8c1344bf0fe308da5fb4c21484b52ec609765a914974a8992d4ca304bb2d4891e4a21325fad45aaa495285021b2b5284953a8d12cccb2845bb051a87) (br 12 (k 6 14 0x6997e4caa4d10d42fda2650bf4c912b51325ab04ac8774ca54a105fa656a3c944344bf5a92a549428116a75) (k 8 20 0x19e5eaa45497a25049a65820d34c9a2610c4811c449565195e9529502fdd28ca04952657a32cbf549944657a4c94e689a6659565f9d45385f996992a519c487e2fca7b992e6cad4504fb22d52688b31b4a33645f9353250865b044d2846a136c4b04d11c4610c12dcba30952a12256a284d12d4689c6679665f96a98a652a1a24a97e99132b5328993a4d90bf4cad4891e4a20e21c892449325fad45f96aa9254a14088cab26cad4a1254ea1526c9565d99660c546d0f78c9b34546a1c4b853af4cb2ecb3678bb28d335b853a82999ac9728331365ee2f4a140cbf8b82eaa4c1284508d4688d138ccf2ccbf4ca429505d4a8da30912b517e2656a6505d124d12a4612256a3682a2686a328e44a9425aab2a085d514651b4d91666597eb54c914ab0991e582559445a8f25092a750bb2cccb3062a1ef193668a36a350e0f)))))))))))))
(br 147 (br 72 (k 7 15 0x2648d2ac4c9ee26443a3e7b8d4689d556cb083a648129d9650ad426dee3b91e0eb074f88fa0691a42f745c3fa3566bd046acca34fb142ca726c92e4d932264d159996508092389f68245932bd5494e2249c85d54af45255924a0447966995a8b528230916bd2348162b3c21690a7c99242a90593652aa35e89f5389f0f73ab2d56d3) (br 62 (k 5 11 0x1ee3f91e469324fb2c272a723d7a2f56ae32cc42d7a59b3c609a6718b51d59e34ccf32d3287) (br 57 (k 6 14 0x10b689825591f9da428b91662adc5bb2c5a99662b3c67b8c2654e4788b93b4f4dd075b85391ebd234b7719a622abd3159e9b) (br 52 (k 6 11 0x5eb2cc52ace32cc2852e4598a4e982b71211fd525093a6c996598a92ccb76285996f571b4468a94cd158287) (br 47 (k 5 9 0x18251adcab182e32cc5eb4c3f91669b3c1dc8d5093a5a8b527502196c11825bad53287) (k 8 19 0xb51945a93a305322751a871822d4ab30532314b5304438526ca645a2ccc1314a11c8c52d499228559665a8b260a64a2304c52844c936b52e82d57bb9b3e4ba665209559b3ccb31494ad50212a68894388fca73057b5911a364ba5e8d12d45aa642d4c14ca6c2d49b4c9744cca4bdace04658a72762a81a468ba4232cc52ae51b050f311a24a832d033653268a1d6a6291f608c5167365215baa4c146d145492a6893a1c56a225d2344a92751a19eb53145bb05313a853a04b52548d5e90460907658a76996622f4f07f3f23d6e07e53af4b72cd9e314cb2cc6999e6586d23495598cb5aa64345415b91a67a62750b54bd9e659a662956814392c11aa9274a11a2d926d6e658a16796a60867ad48d274c13a8e9304d34e4d92a57a55)))))) (k 8 17 0x2069bafcab96e4ba6ecf1764592e216bf99a069fc1c5196e6788b2d54f8aa069488b3445f997332d6422d5334561af70cfb98ca9e84caf4755f92b3dd3d18a5eafc9632cab2fc7517e67a6467a2e5faf69e1f6cf25c4cafcf79d84b94ecf2dc8a92f91a5290bdc5b9765e8bb2f5a62dd7f174d8d934ccb2fcb70bf549b217ea9524d948af5291d49d0e946ab2c12a893274ab364a11748d1b2bd17a990c1749b245d3294a6cbe2cc4ed3ec52f48f95d4fd458ba1a90afc7d8bb32dee4b8cb53a5e484d93dd6e45d215fa6cd22f4cb4f52b17abf242216bd3159e5b97e2ecb72fcfb8ba6ce604d2ac92ac8b24ea0429ca32ad02e91445d1d499132bd17a4c956609c65991e4bd2e2ec4c91a55b04b3315ee4ad374a50b48d9e9b3e846b14951d4a12745fa64628ca4a9464e8d94691728d23948ea32cbf4ca6d0f31))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10000103004000000000000000000000000000, 0x4000000c440a400000000000000000000000000) :=
(br 104
(br 82 (k 8 17 0x3dc25a850f6324ea1628a2693b3b0bb7d54afca7236b39ee475465f92ecf1ee4f94e8bb8c5f92eab11346d1f7b899a370b5fb3493a367b92d535894e4994b890a732d47d493f94d51426c833491a4f932974289910a4caa4a74589da5a89a9b0b10a9f2348fc754625b4d29a356244f88b20cd247c8f44a1446ce59ab70395b94e518a359932ad0aab1aa4ae2896156d0a36576519022a9429459c94924f128ead48d8714e4994b91b3f8569332d518cf4593ac3) (k 8 19 0x12d1d74d09ec4c13685d74852488a3491acd3ad27ca81d795ae9a47d3365a8ea54146cd2b51a5492aac8c129ca908ea5ab748c922ea54d20c134ab2ae9953212b1d5646a4b46d30ccd2295915a6d4743052a5587b9845156b34ea2262a5d6695642ccd246b350b6504a952b710ec11324eacc409336d1f64e0fa5d20490a5a3ea54758e883b04bb2ccbf7584b9368503495649c48a31450a60a549d6689961d5418222c9d4d44ceb428da618fa668268aa8eadc9326cab29d121524dadc26d133356e854a84f986519959d16e4f9464da142dd3e4d94655926c10b760aa4448d2952b51a08b3050e45d86b75ad4724c44ceba3afa49914698c13295a1ed653d16e56a5412f27439d64d8fa854c86690e3348a42ab48910a99092568c26690a9515503450c4d555d668b72a8fa15a67a4c9fc7e3aa2833692ad1c5b921502b5))
(br 139 (br 162 (k 8 18 0x54adc56a628999b6b2955925e5fa9631582b194f9fa4e7b94f59d076988d264a54285b9dc6d2a4b3268c13dcb749cd34fc629a6852d854aba90d35b1124714e4993046694a8534d5c988d63696a38d52aeae220ebb2fcc534eae933625893241d436085faa5215769a152a516e4994ab112e56c742a54a4c9639b28693cbf1e30485334ad186c50e42dd1a512c499152c2986a5ce88d2cc5ba7c4f9679528eac96e7718527ab8ad0d33116252a5c56aa459564c32b6a5a7ea7d7460dc6caaf2269895ea38af4656e50cb72aca1abcb3669574fd8a177632bd3f3dd7e2c4408daaea42cd699af1f1169f9ee34cc347caf568cd47caf248af2da4495aa5b34d319a9895ec5428a94c55d14b4bd0b498934f8f75ba34c315a61ac58349) (br 142 (k 7 15 0x13f0a952b2a52d6349d69aa8cd2158d4a89524943909415aabc9092752c619a721b9a842a54a2bd2aca96b812625ab4a29a90953a5528c32ecd32feab570853346d15eb55ed575667e35ca526ea1dad7d566962dd4f29b3152d2f8d8c3333434fe4f650b5b1eacd95852942fecaa0ab2b6ad67f1f) (br 166 (k 7 12 0x15728721133619ae3036d50d9b490af5f9135daa425ea3c855e44d311a7212a6ae6356f58c66a6357a4d54a494a42e1446d3fae8a557672152af6e485677621ae66cfd4bc0a9252d394fd492a6ae13f4955e66c5226989ae52f1a53d6360531ae8c0d758dc2a9365) (k 8 17 0x6b8ff1b0feabcfd33227212ae53d57a59579ca362b33952ef65255799b14624c56b8c589987850fa6694922d811f4cd3a893408c34cad446d4ba7ade14a5bce53e978d74c5261f73949d8d0ea22b2a5894b6914ab525ea1a8f2114b9ca86a3a8298eacc6ad250cb190e755e50ca1a971353c71c9c6655da0a66a3e547196b5769e99a8f31ab8b9a66b7aaf27069b357eb795e939863e8e952d8ca5a43590bf38e6731a48a19a73919b2135d318fd544cdd2c49574ce722656a0fe4fa8490abc99a8e98d5c6282ea94a12d5d2295c542b134914990c7eab6d0bdaaf434c5495064e2544ab0b596f44a96aa55b672505498d85498aa514a6917ea7b0a4aa9359a581259a988d2950e96252a6095a51119acb0266ac46b986992c698a266b986752d6c4a969c931abaf6c518666ad6bb65)))) (br 149 (k 8 15 0x33ccd13b4c4cd8fa6e4ce0e6253967b14315d661a278511942eb2204fa66ad45f9ee698a52ae75b145799ad350e3e5042d552a1c860e13639cfc8b28cd34ce1651cf742e262945794a659a6f730c30d32ceb3e334513267446b0483ce58a09f6695e52c7c8fa26576430710a4ca72cf23252a42f7a2db44ceb25289994b85b8b6a29eaf47d2a5a95355f2a6549faa785b6a624cd4ba085fc7ca7b3c69bdd2fa2c746097e67857ac44759e5faa4cd3068a3a8a4b3c90a92cd2fca9528bf41d8b4d12aa19735a55d29cc33ee8a2cd4342d6b3d) (br 144 (k 8 17 0x12d474692fccf32ad2812712ce845235d395aea7a3129ee563a950af2dc951148517434caf619d54232a714e434cc32bce21aa7274954851865f99a754e85d15e5999f4d1025fa142e88a428fa9554834caa4acccfb08a5992b3907d2a48b99986539f619e5522d356355292aca2635d6744f0ada84fd6e4695285d2513ca893ccc7d3ec2ceae578e90d692c3aa8c354d33069285d34913383a7e7bd36da50ca921452543604a9a6b12352aabcada71174ad969592ae42d7eb9d54ad27f858ea9454d4783a1693b0633ccb749a611aa6ac4ad176a50bb52a9a58e556b538fa4ed135b50bae99d21467ae6a52b5f61632bcb322dd21aa9a9ca94b11275797e97ab587450a2ee55d47438952ad0ad66a15894085153e711848122c40a2442b12a93131d52861a0461a2cea5155d5b49f62562b5) (br 89 (k 8 19 0x8fd14a2d54aaa7ab529ac5141968d79d8ad2fd198f8e350a54554a712c81e0a8eac9b48f98a52cf7678f738cb55faa4aca8e2298a5556acaacbad14716af78d91b9192733cbf859455563f490cb47eaa5554a5a98a4dcbf47eca0f78da3f555953da4e6442d2347d4e595795554519ea52ab874c8ab13699295495a9f78f0cf5be4ea39ee51d4546e3e3acb55169385065a86cf27d135264e5f84b6825ab35498f8a096acd16b497bdec48dae8f9497b93d2cb2d9bdc47b99e5f91b8f945536936723e85a32656a6293951157daa953b291942e8a47d376296b5d05ab3c5aafe16918c52d464d43b995a5fd14669ee5697f2d8f8caa8a52a641536b56454a96cad6b4aa2a7a2a481caad45ad063b3f) (k 8 18 0xb5cbadb335ec9bc9d2f0eb5fa5e938b52959f0b08b2d59a438bb2fdd65293d93c1c458fa4c9275aa823aed28e285add8f3ed59a28d71f4872b2af1a6ebae8cd2fc5bba5ad3de5b1f2bb231274a98a52893a179523f31296aabe955b6aca5692f52e8a1a597c6d2d3de9a1aeabc7d3342c4cd377b875a65414cc6ba3eb56b5835fa9697c7491a3b4d0e35f91f38d274cd1dc1a5f459f8c528ad728b65119a2abc42b12a55342948749d4342d1da28a3d170ab68a2c76caa6a473fb393f5b48d2656323f450a6d2636a293f8fa32d72967b9ae91a173113f7b97e9b296eb44eba25a8133cb12346b9d6b710ac4a9aa55ad4711f41deea597e314b5515023793b22ce3528759aebf237833dd6ea3cfea6a9))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x10000000103004000000000000000000000000000, 0x4100000c440a400000000000000000000000000) :=
(br 88
(br 91 (k 7 13 0x25b955b42a56a2d48e83234aa532314a94589922d2b3f332239c64a88d256929facc8fa468aa5a9cb7ab6a8a28b1f456b2224812759a554cd1d41d4494cad63b0d23a9992349eae30d2724e920cdaaa8b274755e11256966cd314bf35e3f17) (br 145 (k 7 13 0x47440b3443522aca2e5657a5d99a1961d234eb6527a2aecf2f4bbba959b2a5454b124f6864751793ad4ba95d9c8ba74a9a22e36b333966b141769205d34d8752c498924912568d333d3249d4322f8931522174634d36109389264adaca3b15) (br 73 (k 6 13 0x474898bf8e851b5ceb0ed9c32e26454b58e9077584e87b0d45cb36b97c8a945554c5454fa56915255322fcc528ceb2bccb5a9f73b1d657a2c5e97ee30ba448911a46d434899c95acd) (br 163 (k 8 18 0x3292a3a885e55593356d24d24328fa39095249972553f23dad61692691154b579caada5f68aa928ab699a892ca8a8652748d1226d1f5521f472ac95d1eea79976956486aca49e2b490fa393496952513612d2a2a2a22ed708b1f4d240d12c33accdba9748a95d5541dc652264e97c548a92ab699b2d24893afb155b5555752b4dec38922a455221f75224f1525555115c4ea4d259575456b2b684cd275e515e2afaa9179e2db48d5d559a2830e8a96de599564ba24f454b589665594ad1728b032cc729927a95aca8f92b4cebab492b4dd2f4cd27a28c51d65ae922696834b142358b858690da2ce44792e5f99aad) (br 64 (k 8 21 0xa2a2e8e8eabab12d4b32bc8d4bab62a684ada5553497422b75536d2bc8ead4924592d2d4b12a6a24ad2a6155a91f5893a8ca4a9a962ba422a96b1aaac75696a57952459224ba1d53d515155e549248895269a2aa8a927122262a8cb45554a2b14957495b6b1756254db4b72d4b32bc8b22d3756254d4495a0fac49d465254c5748ccaf2a48b244974bc9254d15545493892b4aaa8ae9b5ecc526eace88aaeaa92ea9a568b243512315d37d034c75455551522b490a45a99ac55b6ea1c8bd1a5490e56d24817b274be2aaa89a49c4955514c5748395155b59) (br 172 (k 7 17 0x8ead44fe3b75594939675515b151495746d1d4922cb3a575d256a725512b86aba2cd0d4be2b8911d5aacb6d0b39c92b42cb33485274b149ea1a2b62a1d29eaf5992aada254690a4e9629745aaaa4a9668a850e6ebcaf4b340caa57515c485ead565b6885966690a4e96290d454a4b32555b4c52e89c514b54561aa4aba454b548836ad465454b34c95a39) (k 8 16 0x10323f4922b0d20e5fa272b22a859152fd452d67e2d5459588fcad535252a33c62aa49522e1a22ba91f46296aaadb45fc757a46d1d2cb1f42e0623ecf23ea735cbf598939a69f23a89936668522aa3647bdc6299a61966d713261afcba1b4952f4b32268fa664563a3ed9c8697a5997cd48fa8e9d45492a5357a59df45159e8b20ee30da59b34839ee2cdae2d4c35f9744e2cea9c342d4e354cfd2b16a41e8b0311a41acc40cb36b854b5e4e1551b7ba0e5f974736b)))))))
(br 94
(br 97 (k 7 14 0xaf44cbf2270714b8ba569ea3a86a2a89d644ce2f7d075258aa2275d5953d49d6aaa98a16a992b4b38a8912b48a8ca992342b47044cb2d91c4d13e8d9314b5455224551a569bc459a645c96a7c77838994b8ad5f97412e51ba459364ea25e5fb6249174992b45b2ce2a328bf5a98a81) (br 117 (k 7 12 0xa32ecd30e98fab241ed634cb349a469f1469b9768fa9c598b3899d24ae5e47d1583abc8d9575264e2171349e7e4b60eb70915b45f59c489d551a38d32a27f29cc5ac94729c5194f3741ed626507be93f41d6ebf) (br 87 (k 8 20 0x5196ae92b448a642d4911f533990fe5f9d2a9091566bab6aab39069ba842d8b3a122d9086c25755543672569d22fcc491a95194b54c8bf54883a4f5923a89a2b6b1c74713254a4c3f96a51a7ab70d254a7323388950929121aaace4a93a44a96a9915149eb21f712d88b51f672748911f53215552710c883a2e93add5951c54a4c4c8d238c8c5e5945f9fcb51b2454652d5322fd525b22eec4b575595550c251c5451a14b54cad29c91d74a923dce92fd525b5315651d45db2455394b54943424a724c86454ab24c9c5237915247527ac92741d13b58bf38cd3a388bcc48ba73594ed1d4988aaecd3918f72724c96a953a4a35bd8c8a90649eb2be895c4e8e0d29c9c45aa64d9378d926526525392926912a9918aa8b6646b32468991748eda989553a63b4d) (br 137 (k 8 19 0x592047ba2e8397e2d095a6dee146b73dccb8f97e52e2f1d16e8b97f310972dd47548e9624922cab210b4dadcb36c9043dd1f2dd072feb21684ad36f71a31f45cbf8e8b72fe624b06cadc7f4d92e4f9c65997e550b5205d26888b25d322ecb36c959156725f12a4288574a724c92326db95487b8e6b72ecb36c9a41b29ca3e4c8ee47accb1aa49f28cab38c54a72bb7b8f727cab38e2e32ca32ee0e264694e4c542ca3aa57e9111e3dca95d8ac926bb4f8f71fd2f41d463dd2f49d1f45d56146f745c9f7187b9fc6f27c8f47d667d) (k 8 15 0x38a9a4cb3d170d25ad52153154cafc549b2748a93a52645445a44d35b543546b23a4479664fbdca716abfb588fd9d574dca71a6f79196f1d4e4565237b9464a9d212b755844ae1475594c513ea49239fa2f155b47b9464ac74a18b56793e83cf5225bc9c96a7227eb8c565e85a6e1c6f70bf7ba6e9fade363dd0791a5655d2f4fd3710b48d9e9badc4c97e979522dca974c5e6248d0b5acb71ee9785aba4a33dd6eb5ab355123525ee1fd4697c542ccfb2dd591a4e9a4a573d938aaa2b5919555515518854886b46d6a9912b7bb6448dee5faa433cbf45d954292a43517aaba63a9b)))))
(br 142
(br 90 (k 7 17 0x2eaaa155cca1a71345693a90b9d1a24add44acd11b4ba0b31948f29cfe24a165ba06ea35c9f2dccf42895a046d344ea56b64868716885b9c4932b502891966888fa0642afcd74f8d132cd727eeb5b92667aa44ed1f2170327a51a4caf5f87b97e57c0cb34ac6ba3f0d658aac349548c935f4b7678af6186d2a5b299) (k 8 19 0xb70af6599e64d7e17e7bcfc7bc356ea911a44b345f9d26c912ad0d72ecb30d24cb3c2eafd524b5a20c449184514b45b93e5f95a46a25592d2748ceda6b26966a541175b95e956695a689d42645d1a552ac95bb50899ee69946b72fccf54867aa5225685696e816685b8bf4c89134aa4d109134b352a334d10d15f95e911a295164eb750c340818522ac6e92fe7e3ee1a8badcbda4fa126e93dac95df55209185aa2bf176d924ecb30d5a16e32912815c50d2b424cd246a5445565791124aba456b659a0954caa4692242ab644ad65a345206255a216e49a14711f4952a21b42256e49a1455cc89332dd25d0b7428fa2aa0440c4add71269548812bcc49a442a8acca259b550659a65d99e5fcfd520cb254d38f97f3f5691f55cc33662f15))
(br 70
(br 138 (k 6 11 0x51a267b8af6792f3dd49658b0b3ccb59976a91766596661ab4349222c837eb4914f53244a74625b2c5) (k 8 17 0x292599a2cd117549a21c4e96688b5d4f50d113d8aa29c949244d92b499345139e91b45d314f6ca12298b2cd333cd186a14226cdae8b08d9748e24c95a68d772a15a688e966539524d93459b5db299586a5422651a5f6116e85535521a3611c52a19632cbaa94482bd4b54b2c439d648b44c3568b74c89391328c956752f8fa2ea92b6f234493204be9173449f28cf75b8945d9865d255b23467245d1f12b7922e9592218d22b3a3968ce43656e5198657a259b45074e3569a4ae2186899d72b2722ca9274acc4e626b1c5c34395748e33132a48a63b5ae98d5453901c8b33936491899d75dc28e936459be8b345d491179c9022c8958c22cce5b2a49d35db686c9d35db291f3648ba27790918ba5739a289129ab0825274919cb12695261ac5))
(br 58 (k 7 17 0x254ad0fab51542faaa9c4355d4494542aa14d1ac8aed647d6292a5918a4a8851756a5bb642aca329cb74e92a4b53d2555ae9056926b566a2a3ea2421a4f88a408da195a845c324ad75156c95a688b54346d364d14891515d0edd4228dad9254d13485fc0c951b31712b2b43662344fa99) (br 52 (k 8 21 0x11512418a67accb72fc5baa50a22a42aaa9d0b69508520b5aa9224e216e952a492254aeaeaa2b15d3951521a9a21d6a9629124e86ca74d12aa8aa8aa94289513b4c4ebaeadaaab15d2451b21a9d8b3acab1ab8d152d117b4a931555426d163edd55245522448d94a98624489669a25d1756ba7689a62489a22759a5b45bace9799b492dad919b6922ee962917364893a68a2a50d63513aad3416d331b52ac290a12b65654129a6399768a49d1734e2a12b951574a917120f75baa5855746d0af67a55b21525fb128516e619949568886914655d41c4a965987150b53a99) (br 46 (k 7 18 0x66bdd072fc5498a4a96ad70d338cad22e5a8d6bf32d520cb6290aa9344cd2b452ac96b2ed154b53d535b22c8ad749129f083b14b5548bb32c525f8c535cb2749129318a568d11656a1d2d721ceb54adc12ba2a2ad91256a6895a74912c3115344b32b59617d544fe21c9b35cd671aa4ad5f80973f6b8e635d6d43aa46ba2a4dc5d0d3456e6185f9b26b9874527a2c92aa2d6454a456a99) (br 40 (k 7 11 0x2b515115c4a25591125906ad918ae9214248e2748e95255a451855b555515b22495a749134d0915aa2a4a8aa92a16d65311f545228a2c0c5aa545a90a4aacc61c5c4a90ad1436ca05a48951a2ad495456fa99) (br 34 (k 7 15 0x4e952851c4c53a4ad15274ab22a68a364d12ac4c6295b310d1899f4428fa215154e92a5a98ad715a5485baa5593468a154ac9b3455aa2a24d152ccb74ad0d62bac2b52a5a8ad25a9522e4ab1545748c54f5452d485535b2cd0d91342fcd13289a3686485ac8659a65fa1c689a6eb12745d6a42b5c4aabc27f475f5595acd1b2902969b22da284ad0a2fcca36aa4c6a2a9d2b6622bcd12ccfa99) (br 76 (k 8 16 0x22e86c5468a5426922b50d95a95a3e92a688d13289d34468a565a15e988fa8510a195526c87a3ed14ad0b7549b2688fa95030cb205a2ada16a7a4f522b503ecfd5286c542b9512a68a1a47d152b32f1a24ac9c2be38aa2d11d6a93292a49d6a19a293f3449cdac68d645a0ca86d1485b68ab25ad4b7232b3236aa4c3364ad1965fa2e86c548b952b548828f79705b1364e99faba2fd238baa50d98d941b47d549a26c8388b3592445496eb6aa3455a91f187174362b7d) (k 8 17 0x2aac2a1ab5454615524a8b2ac9c462ba4ad0ab54868a547d2a4b5248c574895124892a52d38895568d92a454ba4712b4568baaa459364e9d085a92a629645a892bab64e9ac8b5316469f08ba1acd1652a628712b512275b274851b5ceb2628754adc62885549b266912122b533495248e274b3c3898a569d2c30ae5440d52a482b3554f6eab50bad24315a8d5451b24c55d43712d8a551524865ad4a298a1032ae74315ab5aa916559388aeadaa2b15d22a54556df40aa44d179892375548b20824eb35b22f24b662b6a92a95a4cd22e3eada4ad9ad922ee962889a2ea9164893668a44c3563489b16ab4d)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x400103004000000000000000000000000000, 0x104100000c440a400000000000000000000000000) :=
(br 82
(br 104 (k 7 14 0x30cb310e4a8972d65ea712d9994d8d96725559335219389697b374ee7e26693a36d92f62eb707dd5cbd5b94e75c7c4b91623d46908a6b6561265191c57a53921254a35b921132a359851a42b34bd5251438aa559364895ab3c4b522245465a84b63291334d2244974c87326ca3043eac3f978999fa2e6b0ba388d27f54838a3f8926512bf) (br 97 (k 7 13 0x2e29f2e2b315e6c942364a125e8dabee22bd31ccc5c264ad25646a337122c0c4be06284d9959334c5035cca11327492fa6b662e811594b522408bf29c89c5d32264a344db217e812847174af43e88a5d4ad15f61bc88d2dd0bd4b322453b24e8b922af102bd285d25a457ba512137bc87d2268ab6a62e9263b11758922f4d6cc842765784b555354574ab2142b5245330d) (br 103 (k 7 15 0xbf9faa48b2549faf46457f030afab9463fa8b0d15e6c922a717aa2a06598a2aa2bf585522f4b3ac9b295a3244ad48d8e92fc4795e6b97e5d8b14daa4951764596a9f9f8b52f4af27ca717a8b28cbb818579625ea0ca72fca31629b27696b8e5655d691164c9fc4ca8cb526f4586d3c4ed524da8625a5e96695d5d4b24295c6e6e2bdaea7a3efb) (br 102 (k 7 16 0x40c748f234a870d09b2edee6b8b353d6e435034ad21c390d40cd9486f28b052aa8c211569a6bb20a495bab62d4898d5c86b02b8d1449ef27f6a498e6486a44f22ccbf26eb77497128a5da05214c5b2535990a4e944c5c2ded245cbf35cabadcf223eb72fcbb74830da5122dcbb6cccc485434355e22f214356e1e5aefb10244ac2b5) (br 107 (k 7 13 0xa9ccc7f549bc5492a86a65171323088faa49ba8caf8694e1473322ca79086ca3e99a2d2746c22d1b57cab9fa4eaf26e2eb722e519f6538fab10eb434a34ca4253a2e0959124c57c5d7eb30409acb1549124c95e0b19faa5214356eb5) (br 108 (k 6 10 0x7d5548f7ba9d1714e2656a42d198bacceb059a7e2e11a8cc5ce95395ebb0ad8b94f2d56b0ad2ce7ef727e93ba4a326e98a271713656c857ab7) (k 8 21 0x45dc6539031915e4d9465392e993a4a93ac748f28c885936a89e519bc84662e791a481228793a5195390d204bd4c83794f0b10b8b8de539e4893a589362c49d244db4204bd85a647122e52d4d4b57a5992b194888b9fd195787f0ee9b8b11ad3729ccc25aa63bb8abe8b59ee254ccd6990439acb1b3c5d525c4b10715e9661d502992fa26e1f102488cab08e24cd4c4b35962a92256a3a435aa42157a549664be0686a644ca424093754912b551afc9991f8b93223e8d937172652e16748666a9759215194e4ec51c7d6a0af7b8b51dd7e4a90d51a640fe06a04fb4b9424c9463895ee94649094653d1f267175f9eea95eadc1a842b08e21ee810fb2a9c5d22d6325490d03bcfeaeb392e9baa651ccc81a6e90a9c42cad466ce71c5c54ab249912b55faec8d)))))))
(br 91
(br 139 (k 7 17 0xb510ab292a5ada4bd8bdb496aabd5410315b495f364366cb4f9f94f5cd5fab8b4cfeb246d6955eaa58caaa2b3f55ea7310bc9d37154d59aa95955663215842a559aa955596634d15faca9a1b33f58d57486625663f430d3455578fd142b76916d21364acad67e0ca8fcfd631b2d329e8a1fca1364b548561554bd8dcdcab874af5574d898c7c8cb65ae28587331b2578459fc8f2be8615f55515439fa6727) (br 134 (k 7 17 0x5e5552ab21079bc9d216b37ac8b5b48b5918d1909752476d69565556a23469b3f1d2b4ab22af0b57d1f9ba434526e53d6b8fd0c2c481548d228b79545324489fd545e9a7514871253cc374cec4d8a6d5daea7851a6dee167ab97b555166e8fccc9b9ee2648b9f8690cb2fd5299304bd09435ba99a1a4aa3a8266cb1b1333f485334ab6a0c491a9954ad234d974a27ea7a66c69a4256eb651d72b31) (br 104 (k 7 13 0x50c6b28b1f12db7a9e49cd3478b3167379f899554951d4b56797e24e96d5ca2aa296994b3946a78fa1c242a1cdc6b2fd274fd2a3a96a9b0c13c8d2227121022e91a79bc8715d45d2343aab5b2cd056a668a2a8eaaa97ec3) (k 8 19 0x6642150e57aa4758b22342265fde551a2994855490299145454594c8622fcf72c55240dac42a8a8a86bd1485454f754ccc611264c9b23dc5f9ee8117f452c552b515a4c9825896a16b1334c2b487408652b5554c91ae93dcb154a2c5a83aecaaaa8a994ccb554a540b24095285554228b2252e2408d515146954c8a346cf73ad4e619f6b327e4596a4dd272664c96b3f4d8555329996a5fcfc51a7b27758e944d5ebd0a334e6691a268d95e1764f9a65ebec2c4bdaa9554f70b3314266aeac327ab4912b0952b55166e2366996a53cdd9e2bcd917338eaab0ab267d0cc2aaab4ac2a2cdc5866ea1ccc5868ab4adb3b145749b33d938b529d337b82f4a92c4cdaa85eab3554f5954aa2b33071a04752f5b2b49122f4b154ad67f21))))
(br 145
(k 8 17 0x14f3ec65ad42669fab9333b89fa569dd454343a5a40e6221d1f1f0a8cc50d4cd438fa9d3725a99a762d67e16b434dd3d90c9c9ba1a4dd034352b5392b4344a99b3f2f48dac48aaee9e49d1921b514853d5a9214adf6cf0b32ecd30953656669a66d64854e2a29ecfd034856a99bdc305329996a4092a266c133ccd2c421e7ab5818b529d6630a66ab28515475254a8ad61a32ccd2ccb590b5c5a96616b514b63e17a53937651d4b30ba5ead59ed1)
(br 73
(k 8 16 0x29ca894e4da320cad15ac669373309b4ca7ab4912b59fafc9588cad44db44a5a36fb97b3c5d96a14e99c2c5da6c4cb4d195fcdc59cb5a293ba8a5a0d1abab7454cd434ee564ce1a25b454cd43818cf2fcaf16ab4a675911a4fdae7f1f2062fccb34c659a68bb593747c5354595a07875e54e0cb4da6459224a94656a2a2b55554523251afc5497a2565690b4e66f70b54b89b9733467e9759936479370e64dd36bb3ed3e5594e4fcd933498aed5e13641a3e7da7c872bca5bdc60a9da646dc61a6b6ba4991e499a5ea5c644dd214c52b859374d9a6b6a324b09121e168c9dd7f17051b04cd2fcb199899b04cf2fe0659881a3e3edac5597f339f85fcce4255d377d84c666a2b04b32fe2ed7)
(br 64
(br 107 (k 6 10 0x2d4b10cd0d47555859a1a995a8b558b2c2c5964ab4c4c92a6696255afc8199628d15508654c88b5d51b5456ac3) (br 123 (k 7 15 0x9b29c4b54d48936b310a329622a4b321cb1aaa8a4648c962872a47d5ab2c1a5590d4e946495194b55e90e4faec55562549325689b1cc915e94f29d175db4c45c55932c49fc5534ca9488bd2ac9f2c536bf176598ab2256a46962cd) (k 8 15 0x3ac25e065553d90a56cb166d104ca5a97244ea228caa28bd8ab0c2858658b4c264fb5989fa636755d375d8999f6bb69927658993a496a62a8bac68a5a98a454e32c5a9124892a4cb44cd4386696a569669f2628d264b12f51e2cca92c4b5162a74bc7c2ec5d966a75e88d264b3689a62ad9a25d7355cd940c4f0be7753c6ca067f618d3264c3438a729ad940d1f4784895250a068a9b2bb19ab12d449d9a68acce31b281b0d3f17266aaa5a54e623453359d6b9d89b1a28fb4c68a570b46498ad2c4a33c521ab3a5690ecc5e90e6896a58987a123f599b8b51a25eab3511524d9962567f26eb35f0bd2552d6895295c665e16255ccc45264d12d44c9a25a89126d7a58e3c5a8b5264bd2c6aeb392d47e6f6b9f91925e98c0d731a4852669f94d8d9a6bd1454890e66c7e2ebf)))
(br 55
(br 190 (k 7 12 0x60c54b5254a2aca8a96a4aa7c6896a224e9464d9559d46b97e4f4ea87054a7a6cad4fb344bacf15e869a22e97e679aec30c136aea263751426d4aa8a33ccb364eb2a293ef56a28ab0aa4952cc699b3178aa643042ca662a2a8ea33d2a8d) (br 181 (k 7 17 0x1312b5590d66c95b7112a489528c8651f4953593fc4a626c9a448a626c95a5a944254b52b57e6b9a66c8f735d9668a64609a2658ad3457e3656a1b5852550d345327517e7b9ae6c9a62cd9668a1c35a626c95a47ee2c48b3345328d0bf8b94e27d0d2548b2a5ee939aeab035d5d7e53a6e3a4bf44caf8b8b323ca73ae4e13e852d5152546c8d245f0eb6a6d13156699965d9f49eabdeebd24e435aec3) (br 208 (k 7 13 0x13735d273dc689a44ae9e539a25ab3c5a944938b5679d4549124a99a5096a288ea871a229cb3334d167a341cae227b69348952bc7d3add2535316c8b58caf4b394e93a6e9797e6bb0c6ca3268943464ea4650e2d59e2b586304ad2848733c722548c9d45aa1cc333ca212aa1304d22669ec9c74d0cd32cac2c657b59) (br 217 (k 8 14 0x3446bdc45f8913356acf16a569445d9667d9a24ccfb12ad14f8d13d9a4304ba92a8a96bb91b28ce253e7515e7b9ae3eccd344bb67a3454a3274a9a544579d6a91d63eba519c48b2a155545495464d210a48b6469464a23dd1fb8af45a8951d4b54da2633ccb2ccfa1f659cad0d4fd17578bf25ca72bdd640d176ba648aa6ea28bf33cd7288aad3712b8b0c2b6e290a1a4a89f688b52844a8fac1344ea284953490d344f6166819b5855c495434d14c8d161d793ed9e284ad6195112ac112575534d30ca1ad6a4aa64c4adaa1a4e699a4899eed92cae92da9eb0ab2c657b59) (br 226 (k 7 14 0xd130c5aaf44a90e6796a5e944a2a2a8d09fa76a9365195e8a389119a79f6999a221b4f3ecd13d9333ecd14690e1675494e5099b4f152fb12ad1679a44f57ad6b0a2c9524ad192329eaf4a29b50d4293d465454a961514ca365455aa643c9d26c8b56790e6187155a3250cd3364e94657a182fb1428a92a86d3c4a982d14ccd20fb4550a328715aaf4328db9910a32e14590e28ca549fa8b0d3453359) (br 172 (k 7 15 0x5095b710f3214349534490a1a4a9a27b1823455a4a9427523274a1c5f9aec30d95a87550b3c698a1ad43d254e22487d1d69560a9a1c5b24fd337493d27b654cdb5255858caf4488fa5092a45485244a12557a3459e69166818eb1a775071c3c55552ca389944bad57a215452b4651d70a2157555545456e21d42d4655ea5c2917a32cc4b230460cc4ad4a85ecc61a255a299) (k 8 16 0x47d2735cf717e244cd5ab3c5129e669f6689333ecd14f9a46897e2b4af2d46ca33894f9d45a8d2288ea870d7346e2e88d1254d259515c494f254cd29cb33459e8d1528c96a8a9214b5512caaaa2a5aaa44a95e3e9d6e9467121365aaa4d10c2688b2d9466e215a42922d9464a215e5994e851423ed546cc5495464d2bd0cf2fca72bd715e8b510a4a96b3f549795c4a73ed662cece2634f2d5333ee563128c9b34f119428eb792d533819512caca92a3acc545868975146bcc62e68a644355e55c7729d376785127caf6264e2d4a7285aec3)))))))
(br 46
(br 181 (k 7 15 0x13f59d570ab6590e4f99a26c5f27c8f69976f72be8ca667bcdc6589b28cab23cd927ccd7b9d669c9c689a61369f5d8e334c994391f17054a329f26cb328d8232cb328d6232d6a559a62ad0d66b5c8b96a688269968ba6ceb35d32264d2344ea1a6993448fc5d0e2d5175891734556bf24ec3) (br 199 (k 7 14 0x14516a510a28d19e979ae8bb0c210f74f91a4f59f71206b88b595a2e869a29920695ac2aaa4286ac46b8ad38d7e2ed2f3dcd72fd3e2ecd22fc90ab4ea3ecd13d9716b4592550d344689f69f4392f266f717647c5cd716abf588d727cbf61890a56b52f286b0c4aa1b4f3448fbed9f59) (br 208 (k 6 10 0x19ea91b52155474a54aa9d48ba426cc5454ac29ead44896a45d034aee22d4da4a8ad908a186955255a359) (k 8 19 0x14515154986b50d16c9124a9d28c9442128a508c18a92a10e5092a55aa56b711f6256062d6564cd2b585318ba1a68a643034558606959693de4286ac49fadaa8a2a42aaa23e429b3172eb2b2eb031378bb9ab3cc84c914285323e9b28cad465214588995ad5455e6e9fdd48ba5659c56e25cd034642aa33711322ce652a30ccd34c4ab5cf733e4230c3aadab1254aaa861a1d4cf2546cad55568d648a92a5aaaa2d519095c0af3454c9215553d589032cd21434d10f733ab2964995a92aaa9218a90da29c49092a68954b2db519acf14a299e468d9254893a5192884245c4acacd143532515432ab3b4f6e251561554b49ef21435621b32b5b515215552568ba0659e64264a11f56a3290a4feaabaa2b712e216732951865d9a66b9ee67c844a9430d16a67b46b3b3))))
(br 172 (br 19 (k 8 17 0x1193a4cf206459662fcad4a8b5869a2990591b6064aa42598b55149586ac42cc951f56253cd1679a48f8c32bce38b8972bdee47d4e24f7953d151a25f3ed9e454e359d515faf406551606594c8da2653fc282ca646d10b859585f9825aa646d8b899598b52c61a909a22b45096a591b517435213445a95e7d8fa8716a5f9a2cf3a8b13488ad7d6d49d434645aa8485060b2caf4acfb3ae4e8cd9c44d7b5d56a1b37542927b29658ad457a39) (br 10 (k 7 16 0x95095244b274a32bd17e631d2616327b1b28716a539f668b3c688d95d585195554557a10b0c5a9826c9a22fcc6464e93d90e3459e6194450914909a28699e2154d304534ad38922d9124bab1ae94657a3912a608fa74a32b11224292a6088a0e47d305a269) (br 28 (k 8 16 0x10b5d53eb515a304cd2ce146d12321434d116a122b0ad5a2cf117b88509665616b718183ca2b711f4ad5993f45c8bacd03368c32fd17194ad1b436a8a32c0c4295ab3c2895a5e9bad61a0cb5395a7515a5f995a29910aa69820b53aa9a45d0a569c42998668a45b224868982b534aa89d499b1aa895bb561632285d215e67a1449d0b7526624ad55522f1530aaab7a50eea50e2ae30710b46d5a88a3297c3064e389658cd9c429135a9658ad44a14caf42148b9f668a457a3d99a6094243891334d1679a43686d43521a2aaa1b4b30fa50acebd4862a0bd32a645e9b47d4656ab1) (k 8 18 0x4346d344951d2871a2cf0af2b4bf2d62e2858516a6d818852d5661acad4a897a6eb586875255a2992062d566214ad1970a2b52a869a221095434d14c8c62550d344f616a9943868a659e2d0da6892a678b32550d34532510d7364d3166cb434d14c8a1344cd3045fad4ad61914508952fd323a8f6679a45d5855c46d819034652a1254d2b6423ed660da755b4b55149586ac44864e9b8899d261a5e2e27ea5aaf2745d5e4dd4b49c8bcad3d16aaa9a7332bdee0ff5f34d195457e344c324f7953c98a7a95c54959a25f3ed9ebd)))) (k 7 15 0xbf14e4f47928d5e3dc6b4f513659a615a95194b55f9a29906d22c60a550d4c9a2751b2748bf35cd3364cb345328714e6b8c134cd14ca3447abe3f94e5790d2cdae15a9929d7e555698fac4658ab52d374792747ceb538f745d5e29cd12d57ebd24e435aec3)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x103004000000000000000000000000000, 0x104104000c440a400000000000000000000000000) :=
(br 94
(br 166
(br 82 (k 8 13 0x17e57a7661c6d071a3131864d96e24627172c62669cc1c57cbdd650d392a6262565fcfc7d95ea19532f3de772129e7d86cc0c5da075717681ce53325e549b31b8b91348d179b854c6d0b25f2167cc490a5e244d141d239caf24bd21276f76c889d3d3354cb454a720ebb49a5895242aba445caaa9d2969565494e50b0d17e53d7917ed1272a5a431789ab217e3ed3cd19d85d1025534ad912d48834ab2912a894cab6ab28f58719) (br 98 (k 6 10 0x123162ba8eb42db5590e944e2e45e5e3a59f31142408eb54837afcf748848cc5133ad0a15e2858675dd4aa1d7495a4b6ce74b0d1818da0e89a4698cb448e9eca995899959d89dad22ad2d5d546b319) (k 8 17 0x28c689398b9167dc4c83a5eeb0911a5816192148eb22fcb70914e55990c1dd6899372fd1742cb7988a72fcb729e7d95260abc97a0eeb04b3ecd22dd519c896de553134289cd646ccc49115e75a26850a9131b381273591424e50b48cc4244a957939262a9899d6851285b90aaf16e549d29cc4c4e5374ae0e97bac33d433f8696985d85b0c6a2447d25e9ea5a918bf3a662af272549d31312b8397e97bacca9d689b02acb0caa4c454a7289898a26b8aa55e75a14cb7510d46d17b5a4618689c650d4f72a4f702b684e4a95f9d3174bc86b3e624c483bac37b0c8a4652d06954cc56d32d944c6ea4c65a2c69fa27214f41f6b339242579d689cc489a632d2a86c87a2849f2ab0c4852d8397eeb152af1a8509625495489a632d6348a22e57cc42be373b1074be4286bacacaf29cc4d0b55)))
(br 184
(k 8 15 0x1554653d11910aaf2a88531555b68993a50d485192beb243519167152aeb49b2af484d24dd3f22a90bdcbf4bc8f9ee5fa5eaf3992f3a52125a8ca42af3ecec0fbb0b2aa8aca62cb5559da942a6a2264591f6689a45ba0e5792e3eb665a1a4e9868bccb48a98b5d8c82dd4334b02b6b64aad65199e8a3a7e9ba3ebc94a8b3ecbf90c4c4b96a6984c9d33b42c5553dbea8f2f5b4586435922b4f679211825693246cbcbf57899c552d4ad0b44c52aaaacc860ec311f99a6e97895ae81fc9b2dd4a99123a49a44bd5e5398a5bb665a4ec83aa69f29caf2dcbf4be2a48490a5b1f8683fadf0753c9f4fcaf2fc57cbe7aeb)
(br 190
(br 138 (k 7 15 0x1176192ac1182af1c49111f45d67436b2c0895aba86d6595606a259e7a4bd1722e6d22ec1989595753d48a656925e9ea3e2de625653d2b22eb2a9ea0642aea2ed91513e9474eeaad4851a429b2be62189b4abb3158522a90c344d2bacace9e858587472bd134ed3d90abb19) (k 8 19 0x89a771f644a3a768b99e910c29c52a0b26ca55222d123247855d6b255226084b16296a7d14353eca4e58a47d9f3111fd0a2e979624c90344c89d4c388aa688c22d533175291747c93a3f13ac82ac5eda54d5f564bf4ed2f51ca9c7d130daa3a671723f5d98d54574d1aad4491a2e5b6aa45d1f2b35d98d244e531ba8e92a56a16a28892e886d12742309a258ce43892a528c240b641c48152b02e914a57a62a9aa939b6c848998719276619d6ba8528aa4a98ba5614899d7759caca0ebbab0b39ac88fa5f39aa8acce6a20ebbace4e92a6421649998c34ac9b22c93224e494e498ba4d9266ea6570a262755d6ca2c26ca72552424be724ca45595a8e936499566ab3d))
(br 196
(k 8 22 0x4ecd24ef2a277216658d366924c949256a4e563224289e54c12654998aa24644fd914c551ca94c9fa62bbde89fe553132b195476a5253127e98949c597795d694913b90a2e4ae929fe5551d2c559d27e97897ce61b850af3ae72a8a9234ca1266624fc9fa5e989826910a98a64d98add4a4a436d23e8993f187398ba9249d674fc93c5c8bcbca4cc62a4550386d544ed1744d855d63e5d4b590aa2a492145e2a30e335d132609522a71b47d1345d0a36949544939233f47c5564f1727eb3a2ea48d33127e8bcbe2a45ca52d430e2f592c6728c91354d1756444e728fc6515ae91f24ccfaf6989d74742d3b24e989d64669e538cf619f75323e8596b8aa267da9f3f0d22974724d235d968208652554a295532d27ea8a2a8ba5f490af304a33ad32aca9244ceb28c4d2347154cc61b65)
(br 202 (k 8 16 0x465154b5512953122a8ca7ba12765a58d304d93a4a49d260d74bac36628a9493a67a3a4d996a3269052923791d33154447e62c0d4e5a4c491605992d6ba17598922aa94b795861a2f2bacc58157561545998aa7a29632992922fc9f33e768b8aaa5a8c9a56d15a91a389149ac48991f2762b65699ac4f7266bf10a6c92f389825692f4ccc62a18256c56a2b692b4cc95a67492275d5b6325d4979314bd3f366ea2d4911c6c3155b642186989279da5ea9c543dd374fa5eb2a0f232da5baa293c4caea06a9ace59c667a44c2df2e5aa4eb690aec9a51f58d2d4492c6c3214f6aa24298dd471584993a61b59) (br 208 (k 8 15 0x4f5190c3aea2f3908596a7b6d1866888da3e8bce591606bab4a1a8a9395a67a91085454954c9132545fce5b92c8d244db22fd52575d29ecc416b179c8a92162a6328fd4cd196a1aa51d6a7a66959868b8b750e264e48baaea5dd48fa27659894f24e57c5d3b4c51f27313aa895a6339869474cd1f59d3b4344caea56cc62a43493955435279ba63752aa86e74ad34a364b1aaa1b399084c60675c8d531f699abaa9c55139e96522b3d2963359) (br 214 (k 8 17 0xb26c9178ca44a56044f5b3311693a4a986a4e4c561aa9555262a41d2744e7a2c2e92a65a24e8fa276b30d171422292a48d767258632692a68b8e91868b9f6689a421a38f745d472e92745c34d1cde4988c9532d528349d3312d685af25abad6e5b4912945a9a2eb4c647b9045ed64996e9b25eeb25eaf1174f55f4730e6227ba927a96ec59158581465153484c65a8aa729ea14b548889aa68bce450cb51925b0d52a642d49948a2e27ba9a39471388b9d69191926316da1332d45d0d45702b1091ad74ab288fd96626284fd3398c5d0744c8ba0e8fa6327aa8c5a8a920e240885348935590965254c58c8349c4d2a628caa2990926c8d2ae90a10b514cdd46caa2695328cab457986c18a89922ee2aab391331522b491752951534c861a20f232bb13132574f76095a97c542cd8256c667b59) (br 220 (k 7 14 0x90a32a49492b70aa8c544353f27f493662a0fa689a6424be73755b44ae268c96a265612b62b3d085dad224655e345d6565864fe2654e62186989d7470fb91cfcd142d2f1ee49c89bded626c7bc9ceb5b8eba3d4e5a8b854cb551564d893296cc61a1819faa72d24e9fd25511b2a4cc62b65) (br 172 (br 158 (k 5 8 0x98a76a9a5f15262759273ad2f8aa0f231a2619f6b5aba5ad2795c4c899c54c8c36095b19) (k 8 16 0x4cc75c8c3ad13b2c7c8bb32d49d2ba8bdc5d1348ecb31133a99a29fa9e4bcaf2f6b5c9cc6ad236a67318b91754e3e0b58bce62755247515243acc39b889a3fa95b672988ca5a8a10e2c6d4d2f16a51344b1093adb9d636a62bcbb57e5ea39a442d244090ac68d29c924cea4e97975a3b66ab210c32bd6ab298b1908bdd45d214ada4a424fd2b4cd2f242aeaab3b4d8bf132a49b29b9889d95c4aa42691ec9da7c69565556779b256a7a2f2f182b157890ae6a5a329da5698d4c5ba3f2351c95cbe264ad214bd312ba4c62e990fa5a92b4bc8cc85224cd84ad20e57a5e8bb058622d5113e9dc1c93adcaf2fca3c7d2f75c544beaa2772b4be72456920291f6ea691c59d22a48a64ba94b39988c6869dd5c5d4b6aceada52aaa694e6430d)) (br 88 (k 6 12 0x1795249cea5bd09c3945c4b5bd9395e899d72313d4550d2269da4f39d4d1c9327aaa93d5adb42665aaaa2e86a2b81) (k 8 15 0xb513d43515a4af2969179ca44aaa9286a943063381085295b3311534665a9e96a2ba9ea1aaa90a8aabc5f95e8aa3e93a5eeb21a8b88d4aaaa4351732a2a9b30e62147bccb51927b394c5174349ead44bc9351e62b0a33154884bcbb392f2ccaa29ca324651f3eea6214d96891341d1f42d2f9fcb42a6c298aa274c354a9917e839ee29cbf258cf27e7649d194b6164c51349e2e4b45f99e4fcec89a4f1713949645694c47249cc33ac4e752dea632f1ee41d3749e776b09198a4e89c5c9ba0e9389cea5bd4c65eafeccde29e8ba62af15f272aa4c8ca8ab0c9cc4c4b75298b02eba389ca5b274c4465494a9eeaf1179ca63133ae4653d27364264254a9d2af2326a56d9cc4c4e52d9ba0e93bad6e5a41747ad290b395249cb02605614e6332d0e9a4b0296c354a69)))))))))))
(br 166
(br 70
(br 98 (k 7 13 0x256cd515790a7b13172cd2b66a8b5d0b340c66e24b15b70a2ba39e091460e3699a5e9593b91d244e595488fa45caecac814ee8a52c646867245ccf115d2bc899abae9408aba67172cd2f4ac53e0640916959671b42e933125e08ad08e4492ba979a4b19c92f14a4eabb39c4af25f4a29316050b793c9312443c8d225576930d) (br 162 (k 6 14 0x1314cc8ba676915d4362e97a0e899a33936432a478d44d1847d529a25696d22e97b34b134672294ad34539448a534553211a240d179ba423dd1795a7719) (k 8 17 0x99d257936467aa46893361ac6898a1b35130252758666cc62e4eceb3465e1f668ced6325f31679ef2115ea499e5d986688bb19574912c32a90b0d0cf868cf909a3390448f274e9485868d19ced442c641831335cebb6b024892134468ce58936579668d113f4cd2f66a561a307758e930d2b89c8442c3442c654a0399cae24e4d1c4af26cb35811d6899132c5891d24493a42db5519ca1a8ca948a42d2144d0d5e4284726c8f2d08a2349233946422551228c32cd2f3dccf9095230d7986a32a52a8c11a491334a495286a32a532e144e52166b02489d43a54ab6a729e90d988ea5b58124467a9462552a89b29ca9331428a8a93314671a44c5262e599a3394c59a0b389a2f394c448c66bb65)))
(br 64 (k 8 17 0x53c96a44eb1f490d64cd23296a424846a25b19484ab4528a51469d649d8c345c6a918c8aea456d565a55161ac5055565130b1d247d564aacd90a7a8698b551492a63683a46898a9cb4a90eb9bc0d4919e6bc6c26ec353e0668a933b48c68cbc67a5e515ef2b28b178c850e66b72eca709f2acb366c5d2f3dc3ed6e59b5c1d34925b554ae6653afc2ddf653b3c1d2aca87338389b465432868cc1c3a6164da32bf9793b4bd436b93351d435162ec309f6194e54956589666b9ee7d9082df2a228fb2114f48d7b8dac699a5a51cabcbe43491f6a7a93892164fa2e89de48b933a490bc4aa490a2e2872142d4f4ad23819634ce929dba6625a4893a5a5134b4ab26934ad8a43490cf30f4b0328454ab23c9d25a4c530cd281a747491254af2b4a074514922ea95f99e68a161aa5) (br 58 (k 8 18 0x33d07273170eb44d3b45c842fcc335cebbaaca565391e491a458b0d19a6b9d630c8b4cc961af7533559b59753364612e4d9167599b752e90d6051717523336cb0317569a323353b628d74ed1326ceb3356e33521434ba9f0c522c9b50d0742c6297f19819194f834ab3314662e26d192dc0ee2e9129b13d1942d86668c367c0c22f95618c3999f6538fa9f1ae678fa2270735d1761a2e4240d0742d172b31914e7d9958b99e8199545c870a13ac30ee4fafccf17e853161a334ab26d432dc5bb643912f4dc9d5fa2e539c67b99e5595a5bc64890398c96f39435a2a5) (br 82 (br 104 (k 7 17 0x232a94b626f724296a728caca123194e4892a68a2a4a346d3b13a54c352d89afc5fa9c44d7eab097a9e9bc644eaa4b3a76695fbace31655faaa2cd71a288ca5f45aca9ecf0695fb3428696a77214e59a45e8a27696c847f28e26b7045da4d2b88a24650dc4af2ac84fc852da485124672624c4ce51246d2112b85c1d172ddb2c31b2ad) (br 84 (k 6 10 0xaf1ae838d7999194c62e75b14b308b163176badc34ae221a96c6c9da63214ae66263672dce38bafc95a766ba6227f3b5f56738c96a368ba78a9ae34f42c691f4decf) (br 134 (k 6 14 0x6c5892923caf274e55b52f38519e5f8a8abceb1865fa5ca3216913b844954794f8912eca359917a50c3958e94e64255e2f452a24d8459f73b2bd6e5d89c9e58a2bd869d19e1a4b32457e85) (k 8 20 0x284712c5c13ed538b86962636898ab9b225aa7172cd6ea8ce440d8697a563662f1913357caf98d5d4d9629335bce5438ba0e3149b0773658a4d96f172568b0b7b3ace362cd3327d2b8583149b8196e59c6d0742e5a1ae6797eacc0cb345e334923683a260faa791703256a7a929f08a7bacd178ca8b7119a5d9422c4c35b8bf8593623e3222ea3a0ec33acd935c99aec999aecd186cf81889c1d6b136899af171ae75a9c3acd74c56e85cccfb22e9f9ae7b95e589f53e13345d6e57b348b8b6b06329d2cd4ed135b95657cfd473acf71f6cf0fb29d6e67b5c4ac5b93f33838a1d1dae50d138bb0d1619a5d8b6ce53f5fc5c7d29c6b93e16f3950e2ec33ed6721)))) (k 8 16 0x16d3368ec34fc9cc5d0d25aa91862bcc12a4fa1f59a56919574a74cc2dceeb4aa71721a8b96ec33292115f17091176b30d039ac96e9f2cc90aa44a1174ccd261994ad33434e728c9f44fa446b452329c89cc6533aeae245cad1947d22e892bab5a2ea999f392a6425522e66a8aa488bd65458ca5a56545869194b55221666d24a4c64a4ce5ad1ae8ba8a45e335d04b48eba30e323522e4654909d3e65232a918645ebad2a8b0d4892b4bd3b3025258966cb5451036ba2e1891746693393e8cd575495b4228bb0d4b542c523629c83a7e7ba2cb32a642525ad13f2747d6698689ab297a73218ba1b55)))))
(br 172
(br 82
(br 134 (k 6 11 0xd726e9cc5c8598aa188bb16731f0295f58a3170a27f433150ba2cac959d29cd452323e91d2422fb55f672b2b2b3113b55ec2657125ae72a48bb2fcf321) (k 8 24 0x99c5d1347c8ba3e89b3245da339524429420bf1a83935c853edd4f25d4d20bb1f4f375344ba3887d2d4d1366720f2c0abc2ab4a2cc7268a72d9b0c84b090224f7522e5992361176ad21692174712b4994a89da675326f77116c3689791f4689763e9a45bb64012fa394641f6cf2ecbf03ac3154f2335a242d2227630cd235344724ee3215e459efa51541a89a3e8ca39344416cd841f497a7649d84f268903d9085d84d1114d219e6b987611552b2fcf25853b8cf142eccd348c32ecf209fb08e441145b25d117348f2710bf334d22045b99a559a5b22fcf2eca142bd86229a2669b2ad9092747cb731424ea18e2c33e8d95ac843e92a15465488e230c8b4cb4673452929c885174714e6436d272365a2a488fa76588852d53b6892b194fe8b65))
(br 64
(k 7 16 0x48d1f195055748f2249d4450c3bab8a5da48d68eb49c495b151d23161b4502e954190a5a55b43c8e42eb5a69ba875514952481d4691b62a49c495b2112f576ea08a8a92aada2849eeaab8da4a95b455b4bb191232b5555992a81cf4ce92a2542d9e90b2fb191768aaa861cad3f45e2a32aa88bb4548e1a142751951522e81d54952b66299)
(br 58 (k 8 14 0x47cb744c91c5caeaca8fa5e8b8c52557516f859cc341f62e86d5435eea5a824dd5614e6aa0494e49dba96b8986c84a48c34be2e21e564bd2b86834852351648fa76491742fcc324843892b643151752b6424a8c12b6bb1924616ab293669c8d0b466064549595cf49d96e4d986899538b881a2f374ad338c8b5a88912548192748d1368d94b59e818717bad7445ebb659891722c4ce2f852548ba3e98c0cd14f6aa61495d7433cc34f9b495263178a8eb54497ce4187754ecc61a99) (br 52 (k 8 16 0x4aaaa254c51b4a124891aa686aaac5516722daaec55394f54574915515824512ab6a2aaa8cd55455314912546292a49b0b3a3155d46515ba93d255d24f50360e544846d2550d5256d1866b9d64892a3edd4c6ba4c18a8148fa4a88ab0c850d4e6aa49d171f4908da48a1a3eb0d33a2915554959e97423e89a475d9c88facd17a4a8a9e85d8c94586d9432aa2a33855c429d664f96e44e7aaab450d4284c53d466bb65515714345b9825fb44ca5c55d1b4ae8dab30db174362a3652a99) (br 46 (k 7 18 0x2b4911b430c6d45c7d2a8ca5ac84955c4d693fba9171648bd2495a2861d25b512761164ad9084fa446d254b38cc541cce4489436d115a4b329cd9447e2e598229e46d254495864248673550914f92a4660630cfb59cf43a62a9ca8a22e7d9e4c36292b0d13f45e2a2d53d1668bc57324f515465454a91355426e565992a8bc5519b88b1869a299) (br 40 (k 7 14 0x13d485394649c924790aa8c8b23e8da4e8c54e4f25691457422b0d33a296a62ada9e84ac853daa9612558930449164e98a8953161b7d09f1b4b3435222446d18a594652a3cd94269b23290d5a871464d328a4a96668a1a42adc8a96aa28546b95e7da7a9348c8a47c8aa62a2cfc98c5c9eaa28ca8a98c0c47c8518719a2aaa9eb450db29455444acf555434436729ead53112a86c56fa99) (br 34 (k 8 16 0xc328a628a2c5539315d27d0fa9d0fa65254290b72ecbf21ac54a8ee4e521554fa2549d609644e4c127a9c9552a329243e8c14ab131927aaab5ab298a5149eaaaa2d95ad9c915ec8553178a2728cd151511ec51a865314923155545582792b41cd6a3b8b50f565364ca269b9134d9254f24646ba4cda10f2722a86bac81a7a59a3286b5caaa8a9ea1aaf1689515d5b50d9ca2a40e7a6522aa2aa2514d193a16699b4324288b9664aa1b1510da2ce48ac64fa57436abb154341b4b78aa1a852ba8aa1a9522e8185fb04d94ad566299) (br 28 (k 6 11 0x749f4ad2842a9e4214651f4b286a64d106d40cca868b24896a50845cca8ad748ae650d21ad14cd941f68a62a1a8a86d5a81649a868dab51f4ad4c9a37d) (br 22 (k 7 16 0x115154cd194a1274aeb5a576cb3913d4a8fac10b296f15a48c515672a2a7ae909c9d2952849d1f4b23689a4e46d3a4aa190911f4a12c95a290da148820faa4b04b3190c54e4e94a8952a89a568553a542284da491653282446a9c982650eaaa2a9e4364da268fa8695a0922c8da3eb3ac11c4ad2629ea1aa1344d94a8304bf81a2e869a3652ca4d3282115e759ae590da8692491134869956a99) (k 8 14 0x489425912a5092412a68c668aaa8ccd56628aa1a9913d315194a99a1649f434749f6953289a5694216a4915d9c964da575194f50d2b5153c83286a4ab45154349e865a293d5156a8aa1a9123e49cd19eaaaa8832b453da29175762a868648ba0645d15aea1b314cd9426922368952849d15d81a4286ce495a06c12c85255545314957489527255134ad2845095a6d2485bd14c509260c54f20d4490944d1f50d0c1368fa388b29521a268922c90d48ad5337d))))))))))
(br 178 (br 76 (k 7 15 0x48c96a36aaaa48aaaa3052ab31394651faeb2a2469d8923aa4495968912d702152aec651fa2c0ca2a2aaac5c196da3a9224a897adb79a2aab0d15249d3b68867accbf40c3649528d6e2dd9e759135fb44c3968d11a3459c90334539aa844d1738d52bf3649face2bd2381b3cc39888db12c6aa2bf33cc30a7244bca5d7e28c7f6793b244eb689872d0859365badb795f92f679a26185f96f1f74d161aa5) (br 70 (k 6 11 0x11531430e2a9113b8ca5e47e1b453348b99a334ca4a8b5d255da2ce4335458192a7dcf41631740d3f15a6c91f9c94b8cd2422ca234b44a95c48fc368aa5) (br 58 (k 6 8 0x13b174b53ec96927a4a322d4c39cc0c9ca331709122ecda4848ba65b0d22e45e92688a8d261a8c853c0cfb4365aa5) (br 52 (k 7 14 0x1450d55525436c548999a36a8a8ad7433672a2aaa86a2b1710d45d393294748c932dd2a51d2324cdaa722a9c9393a65a9ebec81a2e86a2a12244a1b47328b34356ec311b52f1ab4917a2874d2445d135faa50d98845d526c9d2a4cc6aa214315f668aa4175a2d9968d1059d4d7b5c4549d69d9167196e851c5a32d2a69dd26323348bd241162e24f174ed2fa4a074522f851f69fcb672a5) (br 46 (k 7 11 0x98aa30d664a934454d234fda286cb4aa88bd14d1a492a869444b5528686ca1b2d68e84a28d130d0d968d18cdc481963868b759891bc8cd7d85262aaaaa5035a8911b48cc0d0d618a2ce4a2aab0d4562eb1) (k 8 15 0x12d4f49d93f273174368e45d2614e8b8ee952b48b94e6199430cca569e56f4512d2498220654ad42d45a61a2e2499512569436d16a5398616b034fca922b172c30da38b54546d2b47220659a1aa71039ead517918b52b526911173eccaaa822d82b09e49113f394b58a5ab34b49b2c481e7734562692d69523128b963491a128b1258a54144b136428963498ba3e89d148fb12dcb4672918512c493a3e9ba169dd24d0b4458aa6320e206a56a9d2b035c4a91f6a7cfc66922bc9b254912364a236742364a9226e2d196854d859d0a9bc9c555544ce953316256924642b13490bf29ca92acaf42ac28908a268ca6690aa2ba61aa5)))))) (k 8 20 0xb4ced1722eb4ccd2f099df56dd29374bf2aba87ba96c6cec9dcfc3a48bd8dae4d987338a91f26715aad24d6afb5d266979174bd6d4cac2276a7a671f4bc52a8f2b74a924cd17149b6cad2f8ad14314a9528d6d24a4e54cade58219a6b915619f74928b792e866d25995e55a3131532a2ea5579515332d03e8a42a4554b68a25b795288bd159d4357d617728a9e469b0885d155dbab32297124485aaea5db495b21292174ad2665a2b52daec644f8994a96648e06909035b6333d)))))
private theorem closedC3 : ClosedState 0 238 (0x103004000000000000000000000000000, 0x4100000c440a400000000000000000000000000) :=
  (br 160 closedC3_1 (br 142 closedC3_2 closedC3_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x21106000000000000000000000000000, 0x101c4009400000000000000000000000000) :=
(br 129 (k 6 16 0x4246395e5a9726994a24ead32d4e44c7c9791f91cf43063e8ba4d0f14e4492660a1f334ec52a748ba1eb1) (br 135 (k 8 20 0x42d4a48a129d23a57d4aaf092a629ea8a2254aaf8eab240932a9049d5194a755e23aaf54b2c474a9579224752567ac42cd1f26c874253a285524744dbcd6357894a3a4548ea76f35891d3cec6af65946b716e16f295355e0b794a4aaf58ad48e9325894a126a5264b14e8bca2b1d4ad52b92b4778274792256e692169f24c5110a49a0449d654d234aaafabaa7aa6aae9ca4a8ea264a5394767649ac5360692de528924d514f51f145592354d2aaa6a7a9ca4a8eac55e47c9d8488ac7572c113677a563bccb26c8b948519828f0d2409469726651972b716ecb1464d996938584391d3cd2957996938f847616b6a95512dc8d0974d91a5babc26e3a90a7aa967877c7549097a6e3b3d58af424e9996e4da263aa68cb2b4a33045b8af4da4e8ea26528b97a4cc2bd6e4cd531d0c71705357ca59ec7) (br 132 (k 8 16 0x678ea53b1cc323e63ad49192367a174d2caaa90a7292a4e853a146518ea9274954c8b9254c1224a242cba30499254d2254e546d0412544c7ca75b8b725d9e59895922cf3bd272cd5e5a92724d3b2bd86a51de48d4e9d9264ac974bc851ccaf22d9ebd16e5590e579de25f3d47d4e0a92563ec72bcb7304c33bca54486590f1f4992714560c7cef2e62a47c28c9eab6975e916ef858b0b424af12c0aa444dc4548da91141549228d1d4691524892e57b0a5948922a945494aa112b4bd2ea59166252b5b58e57af59f1d) (br 133 (k 7 13 0x2e4874bc6196a5c97a698a12f4cb5b8cb2f497a9d2e2dcb9304cb4fc9c24ebd539a66088eb4cb921d6f1f14245a3e5e85ec9c97d5c98cfd154b83067e972e51e10a5095ac32ccb92d44b96a93af54f171132e425c3ca8e671d5e92223a9098298a52a5a8d86ef04cd7a659629716ed38e8a94751f2f6621a71d45572cf) (br 137 (k 8 18 0x17a5b8659725eabeae2b445e729da3ab722c8f3bcc127da693c7c25e4a8ed1c8ba6e5e9961cb2d554b55142c55e2bd6ecb0af2c596cea5ac32f64e2f6c622e9b9de8fcb5630b756d4347d473fce52723f2123e609674569ca477a8e4ed4748e3e9f857a5aa3ca48d47e4f150d35b9725ea7e9ba4e23a5eade3e65ccc94a3a08fd155593ca434ce49491b2123f1d245129985ec8d50d123fa8e4dc74a3ca62ac7) (br 138 (k 8 15 0x16ab90c75c996912249524633c939d87b30e2e24ccb27651e5a8fae457a7693936a99a93b16ac3b8872b0a56ae49b10a5a95ac3b2a644d4679273b57a4e23e578c349cd5725693a60a34810a357922565725652b48c9fced86091a4a5a57c5ccb4ed230c68fa7e65cd49adf64eb11274ed3609f5a94e56b1c2b64e9badc2c4a7a492696c5cef61879ad49d2b4b157ca49ba3e10a8d2bd2d639a6659665b9021a64d95ecf2dc939dec324e8fb2d6227cb729c9b2acacaf298a428d0b69da3e5851a511a67298e692d610b5a3191eb4aaab15c8b745caf1625c8e64d95e59b4c235122e49b3ab1d5a0fec72bc9b15f2712d49d314ed3731d5f1747d831d) (k 8 15 0x284ad2bc242af1fd3f61a9463a431d49c25cd33b95a44963475274c6522b489ada9d3b045d2d3194a76931274c4c194a76ada74538a796a7e478c32452e49c7298261ada52e3a939fc4997a6d24e5e94eb594ac42c4bd4d5725792d4e6624c5394ad479293153c914e6429483f922d30e669b1c97ab61fc5b31eca31e52a3d2c585795654196d5c4a5a64b95e63ce463852a25a16359fa5a5269c863acf25a9ca6a395724894a90a4a1e73f48539989259d807f9cadccfa7b4cbd2f2dd90f5731c15e7169ada9bd2e3b1f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x10000801004080000000000000000000000000, 0x4121c4109400400000000000000000000000) :=
(br 76
(br 102 (k 7 15 0x7f2290e9babc9badcbf2768f95e5f9365a8fe136af29cab4ccb54a8c340cac4d91a28c3cc9b4aabca72c4b52fe6a9f13b47caf9a87fb2aaa2dcc34289f28cab2fd2a1fcb75abe44a96a9aa4a116d31fc9b958958f6b591658b4ce32ae5ac6cce4f9af170254a79ca56ab22c9b9189b4649188343e6a8d618a7295c6c7135555252958663892a77355896eef) (br 132 (k 7 18 0xbf2bc0ee45abd42539566589d6197e32be449df2b5294286a24693693a7c7c85acace215e5acaea696869afcb52caa40faa192b0ab2aaa8a84085e4dc7a54cac53c3d4a5ab1c28d86699528d9c64e58e5bbbc5f96a4ce5f17) (br 107 (k 7 12 0x16a5b97e8b08a3887f22c8d26c7795abc9d136afa6617e9d3dc4eabc8b284b59aa7c1694a3488dabcb52fc2bab25f93f353885fcd46766a7d494b51a4b229632bcaa44acfb5498650916579354953af92662fc7d2963717) (k 8 19 0x4fa56a93bca12acb731c5496e8ca863dc9ca5b674f6da1a70231c50e6abca4af72c52f3e8d312b4ecfb38d47b3a5e9e99cb3a7a979ee9f1267192f7dc3c9abce8a2549598e195a3452badea5a11a952c68a0ccd49d18e8bc541f68a85ac83eab2a2ce4919f69f1f2f3a7abc7989534d1b5f9565a897cad0f63897cad0f3dcf3578f31a6bf21ec727679aa697abeb231c833ce9ea5087c8cab38d1b5797e15f5926d8151457952879e67d2966a15ef34ccd346df234c83639df270e27791a5655e4590a5658e195151f28c9de389f48aa4a2d1a53a28ca2cf58156459d5951959579f485508469368b3e4ef588711a56a26c19d8e31dde459e46b0711ac85689024d91677a8c689de5aafd4ac3))))
(br 146
(br 102 (k 7 15 0x1332fd0f142384c0d44d3a48a1ae8b1284b24ee6a2c49d2148907d45a84c60faa14ed35368a54d4ee3cca307d50a2d3b40cac3b90a266bb186429f48d99d422ecc338e76ef077315125a871a254a1dc8547d02102a32948f17643d2f61a766750b1c1a74595ab671870ad63717) (br 123 (k 7 13 0x1573455d0ab2dd42549355754b3b53c5b9a27ca324d676a7abc3bd5195ad6b1996999a64acd1918a89a69dcadf70904eee6d9b46c9a672b5590f8d8a96984fad4a92c491cd4d32ddf6e11512af9528381384aeaa270cad524f93b5dd4f9a9f2d7) (br 151 (k 6 15 0x31cd157d154f2deb1b842bcc358e8a70c3c51e567dc253305496a4f98e68abcc3a28a3cacfb4ce12931de8bd944247f2ed337cb2c1e695abd5121e8a35e9f4947c2bd15b19de3be673b) (br 158 (k 6 11 0x1625ab844acc72eec6ab863ced1fc38a12c4a947da74517634cc3959df1b28a2bf2b4d5af0f1c2af9a638d872bd6f2ecab952b2b4df220455174c52d58e55d65275df09) (br 95 (k 7 13 0x45cd1b1b0c2a59643e3669b848f8a549b5c4eaae5db0e45a373b0cb4ecc535e562ecd37caba5953b77c24709aea293346e763bcf984f24316c68faee4cd6532d1f849ae55d1b9deec2a4c52d5c224dae9d854656b52a613ad1865d8e1659a68f9e61de8accc5dd5e7767) (k 8 17 0x123177631775717679c3c4ad4f7c9ded309aaa5173e5ae1f29ae04692969e2d46bc6d1513f0f16b33709331a72b25671c5cefa291b2be7648c2d55f6324647d5c4eac7330af3396ed326b0fb3877a1da51495491b8b9f36329ea2d347ca743e6c648eae6993587a6767e488b9dec32363e55e69b848bb5c8dcef7616a549a6e121e5d95ed715f3bd68e14ec6b93b9592bc2ae23ccd3b3aa45d95e87a7c43cd75493f353026b9c29c8d3b3be47d891ad74569a371727670bbf3eb131c3e586578ef27ca97094a3853942451612ab939534a9d16c72b0e12dec6c3cec9592ba892b9aa333326687bcc425f24ac8363952d3246efb3a6ea3))))))
(br 156
(br 104
(k 6 17 0x2ab0d09214b72544ad5e999e611c8f6196a5b8b7978b7438b722c57a8d2a13e97abc1f546c3286b22575747e427b8ab46cb55fa9493986f9093619595790a4bd5921cf72fd4a2952aed)
(br 88
(k 8 16 0x44914a7a1c9d2832b1339aa7c2ae96d349d9a85a56524a84412248a13b352af4d4b4b255d1f4b4da05599d5e4d9af453852a4fc5c4a9690d36d4f4b6e74b6b9acea7b1f32d124f4cea244d112690b2cb1128bc7f522b355534cb55d9d1f73d50c84dcb62b889a8da5b92b555953d19745d485a9868bdb59d4f5122fa45184b525e7d508cd2d5b1c8be465a7a484629646d8ba76295172d53f79022cd4c55949550a76ef)
(br 80
(br 82 (k 6 10 0xf7564cd63d74a9abb711a6106d329d578ba547b8fb3cd2ab88cd14cac9ef85674f3ae8c29e75da6cac4af1e1f4a7d76b2439ee2544a96b9166cd46393e34cfb46d2b8f85db1c9f256af21) (k 8 18 0x550952ad1441085b2a6acd135514cd4a9f44f58aa28ab091091644162a24a285ba4eaf35ccd4a8954cc4ac5cc73bc468db096291728a66c856a6918a5a89f31cc52151a3915e44a4e2250e6b88bcd5454f5655e49e98a396692f25579224fa516121216a6faa6d14c55752d59493cf4a292684d54d24515e4393622e2c9159aac8fa486f2243455e69ab2a7a848a68aa5ae657115e6ba542bcd74a96b21349745f4cbc295d2345d1168a5a8add76ca6169a615655f5692ba0a8722e8fb593dccd9a9174d76a0951a425124554688b8514f59cf7ae967114f7c2afb35214b526b65d48e31179a926aca5ec316ed332eaa3dd2f27d17bc8aecae7ae116a2bd2149d17a29174f52f3ddc23dcfa55d2b2a695cf59116b2f3de12f9))
(br 112 (k 8 16 0xb298662a74cd13b5952ab51f4628fa469214e904121d488a956284f9f2af2dd3a468a3174b72154a7919635c855b8950a4b72fd4a4856a610449087ca7a90a5e3cb14551f2b29da854e89aabc45d5e638d23cb1428dae69adcbf4a82555e6393a4f9569eb151a2ae8fc848728d2f2fd3d5a87da7c69a554a710c7908bf3362e778b530de431c4298e711f42e9e58a1f691a36719a4612aab29da8519a979f56a079ae9da9eaca638da66b151a59) (br 56 (k 8 14 0x6590e24cf932d86a334c2e95d46abc23455579da4797e5b9e45190e979f453565235f2768da90a142347d628aa1f2855944257e57882c5348188ab356948576a7421e249a535174a2a355e234ed1a5ae10faa98a9eaca693b53a950a7a766ba4e9527c9d424d2b50aecad3e2ba14aca619464397e7ba7e6a0b545eae9f47c639088f575590c4ae9ee5acd5216386e431a2aca9a94f167567736d556ba2aabc1f72b57cec55d656468a156dab1ab29da4c45d215d8fe639dc8d9a657837abcbb2a9a52aa5) (br 52 (k 7 12 0x7c8454dd2a46b14334af4a98ab2a744ad2ab8aba5b54d55e42a514d23f215293b91085628444a843a2e9799aaf2fcab629456756d0ce2996f5d1e6950fb5763f215284852a959da4fd54aaa9477a4652d953a19af917f1731d2114b431fc63c9d6a89) (br 48 (k 5 9 0x214f24a8aa84be48d04397f354a95d2552f63a2e234a29ae93c7c4ad5e42a50aa3e94ab5) (br 44 (k 6 14 0xf922a741dac5243352148a1dac54d472891f2aa9445d1590b4aeadab2c247d6282a1a8aa42a342355e235ae234faaca5423445b292a13e8d14446b2228a24951766a256aacd072229dab5) (br 40 (k 6 12 0x234958a32dcbf9aa42a52744854a4ede41112b5744515595a5497c5c5197e7bb4a2290f352da42a3f2152935215552953a31c953b5794f56a89) (k 8 17 0x3b509022b16122a935214c53e83e8da39a2890abcbf2acba136791b49d1551a4a88d1345d6682a9147c8e56a5b59d54d2b19a439ee5fcd428c8f4f9161144d3358f5d16e5188a2ea542692642ada237555b63f2152a240f91c88a12aaf2dcab2ea242fab2be49548512856283910aed4e96a0ba3b90b2b2542e96e2691e42b1d1713e638e54a291216293a18ea9dc55d2daaeaaf215285ab1ddb7918a2a90a3352a4e8a2dc43394f4cd465bcd43396e518fa951178fa8231c95506af215283ea94cd424ba4d4850a32fd599ab149512d4aa95da0a6a141dd5e5f974368b4454491ac519a957c9041ae7993e26b14554688a36862b0abca34fa0f94d55e55b147d2e87cb150a112f94d485768449968d174ed4a895d74578873dccd44845c8cd44498e42aaf2112120935055654ed2d0c51211722955296a49))))))))))
(br 166
(br 170 (k 8 16 0x242c534c90a1e8da94296428dd3c52642b3a9f6d096a932143d87593126949d62a6a58d4a3ea9e2429d0691f4a922692b2ad5a526a5ada6da24296a94c5acb5c35c9adb66629e8ba8f5716356430ec54a5ad24caaeeccab32d909ee26abb2aeb9a66b1cacd78d9635dcd75661ecd133659c67d9472eeb1ab349186699c6a7a1ea3d5c43c8b4e96254b2e42e1083a18409867bcd4d16586898e77a0dc629243d5965c8535186d1798f369a37270cd71976659a68d9f709) (br 198 (k 8 17 0x22a42645851f519322c2af28c8e265548a91a9a224268963916147d5099b450a1708d2ac91a21ee149d526887993693aa4d1a299aca8a1346ca8511b95a2e45cef4ad5228457ab250e14b3a6f79ae8f34ada2142c8a9f812cec8b832d90835d67cac851755c619af2d18e54c3c778efbd9572724f1b15dcaf5458d866ba4e27dc3c50e149cd79095fc8a5e4cd0f49eb24852f2435942e148dd9692a50e12a5197c8bb3ed8e43d451c238c6e564662e425a2b5) (br 44 (k 8 19 0x49ca111a68b0c54c244ad52e109f48450c5dae484af939270fa769c58622ca4af2851a417485408d23e9529310aaf285c2214692bc93a868ba859a4f61218727256d718e4f9ae4f656e110250b349ec27aa149b6b02d732b6316d90a36e12868cb0c8cb344f9ae8dc9d09e2857942d715f270ed38b0c49e92508a12c55ee125e9ec270ab52663ce869ba7a958e33ccacaf2c88a931e7b811c679e755e09f57b84d74990f46ee648c8d9569ecace33ceae127564e140c844296af92a5963ce5ac529e35a429e82a9f22eb5f023e8b4b0290b5eda0814ea5aaeb5eb25b54f1a23e8ca6296276d658646c51d3dc09e6aed3cc8a32a4d64a4db59a102589523895e50ad55d335c23cd0f93cd46b95e61a120cd4093a50ad479a15f21f76343cbb234c563909689df65) (br 30 (br 178 (k 5 11 0xcd2fc5f99a97d8c775fc5ba868cb5c9f0b13294205281224a15a90af912f3dd6a4294a66b1cef) (br 154 (k 7 14 0x152e113a2a8ca811c25d28a43e4e5155d708fa1c53a8934470a8aac8faa11ae7c8716195e3e8af285c2b5040e45b54f542cd05797ef324c9b25699aecfb38d774f85bd9d21a988cb35212fc49a8c8f61a9495a9e9bb0a9e89f2a55e236a1b984fa7aa1ab91b49db1a4854a75452d59651e5ab1) (k 8 17 0xc3424d110284a849692ba4835214639df2d2f309549473cd2b6892d5bca4a5781564a4db642466ba2bc6bd245451961a4e6ba132d2425527461a4e84a170a29268974b112fa4b346069321617aa30349465795b55d18693919285ae84e178a1a28babc9ba82aed5f6aa51490af348fb81295ae32e4e0e38146573618bf4f6120a16bc84f931ca4aba90b84799466594270a12a90cb909f263c9d5122f193472a2ba95a2e68d5c932bc30e4268a12cbdaad440aba4b64255c6b9e72d32caf548ab95ea568868e445d4856a256a1a5b2f28cae9a35930a50d2bc0ab2cec854245ca9142f93bc50c8562242bcb3aa14b4af3e59b45))) (br 16 (k 8 16 0x3eaa48d344cd16266a84409a21f450d152d5891a5b47d564284f2308e2e14e80e7229ea84af66cd45155d2284648b4546962142456685b4fa45234611c53b950cd274668f2a1c8a7ab68e28c8b10cb3de32bca3458a5ec8a868a550811853a468aa96850a34d12c68b8511a274a332caf589a2669942bcc7c294743d2b3cd526884fa8caf2a4ab2fd3a66a143b68e6ba1e798a3564b14bc40b3443d67ca9db914f54228d591c2acb02abc852f2fcac97f6d4f4e245cef31ef245cc78cb14274a1215f2a49de639a36515732caf388b2cbc45a8c408fab13353d508cb8c893a12f9576f2425a2b5) (k 8 15 0xc0e94c2ab2c0cb4cd0934ee54094391356e70a32b51547c90268942aea5a66d944ad21589a250d1424ccb4094296aba5b53d90b14315626696a68cd4969969aa8a32d095a8c2269454d4aa09f3396e51a945559535514f2284b5154cb515353e850ad4c5348d4286422866a48535ca8ca2859ab29a21544d542cd628d13354a5d21e798c0a5b916753d90965d685096a811a70a59541645796153d7c8e1694c2a5e79224a12d565a485d1a5a285))))))
(br 66
(br 206 (k 8 22 0x2942be578f11b8d20c7d9870f1f268bcc879e7d118e579ee79a1f790f7958d17994930e1e8715e938c3879e643cf3c39ef2102ddc29d2fac53442bce1425265baa4d20af2fe5679aa49f3bc4acef34a42c5334a11c84eb8444a42c528aaca12a9344a224cb73cca290e90df5f2196c32fcc52a47d9c69f3cd023848124e70a12a915240a5457a6e43a42a13445597e5bb34ba1565baa44fa838f1a29d21d3752d544a921549a26a6fa204a9528b99de6192142599348a9334c51cdf417f7d3ccb74e9a262952811c2408a927c814a99a68974565915488768902a5aadb45293a14aa9d54cb38cfb48d3eb898f3e57921d372761e345e7651c2152689a6fa2132b3cd021095498a6925687b84bab2c54ca9176292b3ce2aed0bf49ccd1f6a53b53e485e72d) (br 236 (br 216 (k 6 12 0x195234879e6344834688a3cd0f52d1495ae27c9de45d71a2df443d7120cf34ae8aed0cd2a6567984a9532b5c4ef45efa274e122854becd33cd4b551796d5a9aca82a489ddf6ab151a32d) (k 8 24 0x159484708d2426a67caa4d13349d2d2a4a54426aadeb52cca92a0ad2b8ad4424bbad1216b509564d1336f25ab53b5242c52d2a499b54cba525f3a5242dcb7a55d535cf32d4953276c3b8945486b2a4a825676a32355d2a94a3a8a9d89ba8ec7a3f2159ef24dd474ef5249d97a08f748579a48d3d17221a6778aa54a4345b88629c29f29e32d4c699c262b0eb22a64f98663dc3555e6d395121bcab22a661dc559c8e345053b848a4e6cc33e541a2df4256e129642e4b7aacad284e14336422e92143cc3505c2e4b7a3487097445b4a1214a4085321344cd0ba952a6a9a2db4619368489f30d41708ba3845c6aaa4bdd5934c54a4ad22bd093de8aed090b0d41528ba7c9db2d0d22e9021df0913e9b5492a3e53a1a4811159b3d)) (br 226 (br 121 (k 5 8 0x52abc6698622cfb4b54b212aab2a5aa2be49dcac2956a5f986d1) (br 135 (k 7 19 0x15268adcbf334b8ad4c50692e85d709277ce547da56abeb451d4960463a436970a4eaf91468952908c3a4ae2c0a94a4b6abce34a4a3699a8f85061b852757e8b7d09f54e8a31cd161db449cb7689f365186848ba49df33d0bf3de8a9ebb4619c315) (br 79 (k 6 11 0x22a96952af26c4edc2779363fd5c579025299a70986c7152174ed6292145ca5594ed455c277ccc4ad567d97ef70a5b295e65a4727) (k 8 26 0x187213451715ef93bc62d8f4ec4248a2e94a4baa8a2a129db62ccd55595a541be84bec69dd57822e6b8af7555f76ac693b28a9ddf54160559d4858c97454ee92c284868b4128ac354eda515da424c33367a1972f54e2a5a55968571276a2ab39132268ed4a0b02acea5496358508b6d103150d33d6b47caa65d27aed1086197bb1ab29dd54a2a37a904b1968a9dd2585145a0986a9db4ed19b3d4545e5153b50419e8acada58156425a82acb028dea549634a0986a9db585292c2a36ed0ed61aa7151873d1ecac8b9a2779f219a4dd4184ab29dd549dd258d2b284e149d9c261a836d1873d3b656590224de9191439174ed509a21c47db847d424cd30d275a8f93b4bf4e890a2e8b3bc51b454a83)))) (k 7 13 0x1f6c71de70cccf749c34470a92afa7e8a2949f3165a24e9f9ed8c5a93a3454a38493564719967ddf4452953f551713e54959e8a48d3b55e7a18e68a42a755eaa38ccb4ecfb8ac3c2a453a5aa523642153455952d7c8c368bcc22a9211aa496b45c2b5a02c953096296b3d504a1a8270e16fa15268d15da5262a16b092bc25ad26896ac30b540b34a2a6ea093b506fad6b8470916ab2b))))
(br 56
(br 226 (k 8 15 0x10913e8b9de1c315154c5408d27c9da9d15e698d73848baca9a9f2af4ea54578af4ab449e98512a62d55154f72a2aac69a6fa24c8148c8a9a9357c9daa928a28a82ae8a196e69aaaca5566a3ed2338ca3708cb76ad469a822bd6555d1f4eeaa595416171aa50b6269a634cd2295263cd96d6893b4484a1e8acacef3e48aa8aa795e93cd5ee5553557449cd2b2b031543ece2ba1a62a8ccedb928b7328b6528b1f97847ef345605690af24ccb47e8b6d454b6cd64389) (br 196 (k 8 15 0x176799a71f6b5811e6699349d9a44e9a23454a9316acb087d1d57aa9475462ab2863c55279d915a19155466b671f22be6a2542e95535509a229e93cd55512734c5509548959a5455756531d353b4e15a96d594a7cd4348d350acb551a254af38d52bdca1aaa2a355466765163e768849af1f4ed19ae8af32d3b8a9173becb2f14528aa5656f211a52d151f0f70ac694550efa5e682c0ad21a947d4abe91b45b6852db66a31a6932d576062b21) (k 8 15 0x1c265a8caa8d2af1465796e1c315154c540921349357c8f976a742c83c93aaf2dcab62b1a8d0e1234695798e698349f2d738453e428baca9a9f2af4ea546195e2bd2ad1135594ed2d89a2549d3489513c87424c33b8ab254ed6585ba6a952247d57ad422aaeaf256595aaa048b9a4f96b9454f4ed3e6122fc9332d36254aaa32c6b0a466baa2a7a2298dbe9a53557aa428a99aca76e4579abb3269a826655750457aae46e3e9d9a47798e4d1a6a096b65aa8a9344ef282aac871aa5)))
(br 158 (k 0 0 0x0) (br 46 (br 226 (k 8 19 0xd73846ba12579da70c542525e90afaac9da96ada25ea94868a9a95463d21a2a5a652429a8af32aca892422a50e9ba545652138509aaafa8aa6ab2b142556d49d5957a12d10a10d6aa32a8acd1f61a55911757d14a4b84cd90a6ebcac44bcb1d299a8492f2c65ab294929279de4872568aa5165968a9254a792b8bac4b5a287b94697abe7626a8a8aa32af2a928a2c66ab28ca891454555251a549a8aa55d2aa121e51b14408a154a321c8d2b56b854a427cb5d0f27e4e0bf5496238d6b453147ba4f5527715708b2a84c52fe122852d5955522455194c542450ad59a46d092429596a484f77da1345594a49de46e4231df684cb54b89) (br 206 (k 8 17 0xc52945da365798e69a54579a252a8c4a9a25154af72366597669afc384d78bac452b34a49a2152669942ed52189ae79b52a5a28f343d8ab29da384d13162b791a266a8a154d19a80f68aa9594d132917344a49522dda355594c48a30f553451465fcd54a5647cd142abb45fcd58a15f2f17e34a5ea9344c58a96c3ed15424ed958409425fa2c611bc5498aed2b2fb9a89797ec5194cd7c852abd27425a277a1c32ca3579765b92d528f36287dcedad385624257e4265e5559b371f68b8bb46e9e1aeb212a4f9f2af22ca3145ca957456f2a9146c56b8d74ac7dc3c5798e87b15c24ce4e514c5669a321) (k 8 21 0x9da4f4954455d173ecb5426e2a88ab9974f2431f157909a75bbc87da9e8b927384af6956b21256a3334bf142669f6a7bdc7d99671a572fa4a33450aba574964519a2ad37d2869d869c5d792fccd3dc65c84d4845c851721d127ba3381a28d749c54d1f3ed434ae425f9ef45a4949cadb419a5fa5f173bcf9a2d943462a628f7a2bb445d621aea94a869d15426688d9f72131cef5288bac4a5b293b8acb43dd674855e3ecd1529672869daec90d1e9e292f7465912fc87a3651ac5216b8e346cb51c71734d9a48d1b43e4f352866992b58d531ae93c6d43256fb34dee46ccb54cd322e7d8f90656aca8f9b1af2b1c89514b56353cd349e5e4ad3b54c3ee768ba5ea79a763b39171df1b34d9b55))) (br 198 (k 6 17 0x143211ae66a54654672b5d0a95e519aead57d6d490a3e14a5bb2a2875fbec84bf3b4f714a76cbe92295c914b213b6da254a5cea334505493f21694c73bd4b2d08b9f39f7268a97ace96d94589a315) (br 30 (k 7 16 0xcd908fb639dea56d4c518a4852322834a3e50c855334448563339472b3bd4b451ae61a124868a2946531452a572b5d13e3bd5d5da1e79d943172ac2eb415e8fa8d4a7c8a511e659156229d1766852ac5673350e294b133776294f914a7cbdccd2da6e25b6d5756990cd462a5a4bd79a28f79abb45a8f2268ca68a5a6598a3e92b15) (br 2 (k 7 14 0x45422a465bada9687d8ae5449cc333521408a2082b6e4549335633512aed0af49ccd4ad943e99ab292a6296a0af22a6b453356d59515588a12c565454c52d4d2708957685b91e1a2af47c4d51d74cd2d4ed24277cb54ba9) (k 8 19 0x16a1270c552d0f92c52a465795756a3294562ada9687d8ae54909496d5196694919b5d4652a15345c2866d1595b68b11a4ca5e56d5458a8aa3468868abcb5335095d9234fa1e79d94284b57b8a1184790a74a84b495b51966a42688a27c8a883220ada66e454958cd45a8f27b97e49d374abb46554a5a98a0faa1334c52d4b1069d2579909a277a945257947e42779914be2e8da294f424468fa49d2a6898a5a9213dd4b45c288c8cdadd144ae8b5753d3b0af24297e1cf734e8a1a7455dd27c296b490d12d68b416d6fa23e9da94cd2d4c50a59099a7bb2345b684a94a5aa36bb43cf3b2834d1b669eeb3a42671eeb3a43850a57b99a7d1af179a935514bf4bdda2d4d18a890a2e77d1c9f19ad73ce5ba9))))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,false),(121,true),(154,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,false),(121,true),(154,false),(148,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,false),(121,true),(154,false),(148,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,true),(103,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1.result
