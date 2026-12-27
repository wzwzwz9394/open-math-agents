import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x2001106000000000000000000000000000, 0x113e4009400000000000000000000000000) :=
(br 143
(br 137 (k 6 12 0x1a69bca4aba8eb732d274fd212bab5cc44588b5ba62b5c748ea4294a1b171292d5214c51d5da7e8b932ef) (k 8 19 0x4d4955148d1a69fa3690829efebb146ad296a7a7f0f22f2bae8a0a9e3bd6a50d4ebb19e5896a4ca8c15719e52bb2c4b733d47538ad4ad32d31a62dd935da7ea1a2c19f29abc3e8aa51a6aba968d89fa373517a87d15179894545d3190ae4a78a7c8d932d665b26bfd4c2ed2253e8b439f917b79465bd3f64d4745d7f6988713f43d04256bb91b0669a8651d3d6b45eae286b5aceab96e8bd3ca7a2e73a586597f4f87c745f98267848b3d4629491298cb43cbf318e6c98a7c75474acbf43ea62fcad2e4c109952adda727020c9594a8258ad53e778ef21c4994637a7c52d3f55d7f91866c9a8650ca651a9d765ca2e4c8bb474ad0bb3ba9e56a9d1743d7a6987b23d1b23ad323aaea3651d5b23d1b41dcc56a8e8ed0d7eeb))
(br 101
(k 7 16 0x2d49127cb161cfc25e7eb1c742a63a9893ab1c6c66d8748d37a7947246be186671fc979f89b2748720d330992669b5a92224562c354d7e4fc9c126b5244b127d8609f61a6672a5e4e10691c9c9f4dcbc7344c5e93f12e25c731fe4e83187475a81fd0d5a93f274bcc37289b27d3a54adc21c731ca7d939222a4a111b5393651ac63acf16a3b9325b899489332644ccc491253154864e184451f63b0f)
(br 94
(br 95 (k 7 16 0x13743cad26430d4f5153149c993ad4e10230a9d0f4d84d4693ac5f8e9d4995896e2c519568831f493127170d249b0c1fd863ea04348933c90a9952a5c2149b3ac94c9cea21e751fd1621a75528a51f54753835d1c591852b43c934c8939d69b2143a8fa8b23295a1e99388751547d3ad62b513d5966222e834ad219a8a529e325893d22e4594f652c63aa9) (br 103 (k 7 15 0xa32a4959763955543ca0a672ba28bb396da2af2b25651977314850db1a94242e5116bb1d54a9e90b4f0a73c8e25487965c95d8c28d4e298ee47d3cfa3bd1743cbe0c641a5cd20fa8f1ac30a2eef20cb33989728c51d5cef0434b8ff3f43d3622c9fa9d0f43c744353d538e5a791d3953d9b88328e5659c9c53a1ea8a56b9) (k 8 17 0x1ca7f08b2a63a7295b4f4fc3fa7f5b0e53fa362be7f53853c6e9e23b4353d139fc5c1ca56c9d4e16693a9cbb9fcdc4fc67304ad4da6e2e53109ba7ab72753a565dcbc26f3f1673346d2e8f0539674f2e5139f9d616e66a588997ca72cc539673f1571d4e64b9768f9b89b96689cfc899fe4e44d3149c89a6a90bad3d15a60a6cb997adc2c57354ca34cd364c5279588b9169b2ed0659898a6c87264519269b966a52e51e16a8ba669b20cb34dcbb5bc3c539465153f30586097a7a929baec7520c4b946b6a8b557594512f333ac85306261e51b0ea5dd3caa8ea5dd8487a6cc68ea9fa52a8cae621d661973319e945176a3a57319a90f4ac29cb5a2a949f976c32669fc4e321d47598689a5e8313389a36bb8688329cc323c61a4ca0a2e26cfa1f49b53a5c26d4e3ea14ba9573c9335063687a8c3ea2e53aa63aef)))
(br 80
(k 8 18 0x4ad4311e4dc9d225de9fa5e2d61eeb16e9bc4c5dac675a7e4b9460eabb214a3778ad8b9555164ec313718630a4f135ba2e95b4c3a90a4ab045da4ecf23691a8e9f8a519e77b1e9f8812c6e3452e2a69715e561c0acb5511772a8aaaacb592e2d692b299b85d972ef304a7a4629e7e9bb3c99a5317a185ba531727cef898c32c4b94fcb9b3d1795c7449d6e8799e3954549c53916cf43e3b3d051bbd6345d8658e4e2e29eac2b4d5d451a5aba8b9d19eb49ded2a8b658ecd44754955e4e25c8b2dc4bd725bb4e2e5452f7781d63a8dbbd2f4ad7660858a949b21c8eadc4ce3a41a564e93eb92568d8b95663abb67c3444850e2e77a56c31de87aeccf94ae246859952cf2b4b921e72aec28c8b778ef8bb0d738e92949d3d6766b21)
(br 73
(k 8 16 0xc334c618be379665aa9c9b23c242912b5864ccd3989314655b50e3a29269cce5614b6521c6992e8db0c98a8b499b88dc5e8e2945f2e48db0cbbab24ed249b97afc2c47f5a9164dd514ad634cceb519214c5354748112a5aa6a40881a6a9251047589023f18c5ca624a94a40a3a7514a8a9495354158d7c22d4a4a95a4eca57622c8ec6c972ed7eef0a53ad1d5d97207721d6998a3290a949b2c490ae2b91368bc757f0f)
(br 66 (k 8 14 0x1d43be3aa2a94992d4c12e50f22e47b4c14f1d265415cb3c475864653d4543495a52a8b290759ba8e5c67e1873f43a531d5f89bb4cc11ca89ca49bc550d46486d062e4f5151671d8785292b1d27434ca98e94aa0ae59f651865aa6e9793e539726988bc75154a57e2d4a52e61e23aa92742463a87a2ab967dcc304ad093aaabf34ad46056d5155a1acc15ab0e5286972469455954117e5995a5a8f26999e72ca494c854b49) (br 164 (br 45 (k 7 16 0xa71f425d7e699865391e3eac434d1558a44c123429c81759229d26a58ae443d2b9485cafd2baa9ca25729a2a6a33e1a257291d642a516e9596a951724aa52484538fa8b98651916792424ea454a12ec333d1a2442665318d7e3ea94cf30d025149bc9c5cc541f64e4aca56277) (br 38 (k 6 11 0x235292049091a27502435214d522a529eaca5e93a8a94ac430cea48a82484516629ad943952e2d5172952890a94879cb292353a26a90a9572609712aa959ca29e8b295053d1451f653352e56269) (br 31 (k 6 11 0xb9255291824a83aafcbb29c93a7495949a5412663ae365fd4f4dd5b5364e4ac93a2e67cd461dc62a176eb5b5451f4951dc47946538fa56b0e52b11364a8d25892281) (br 24 (k 7 14 0xbf4ea94952b4618c333cbb52ac42fc5fa754a4a95a7925286a6a17e699355d966a52542754ab53066213abf34cc193890bbd0f13d49d4594a6a98a42bf13ad326ac1758bb12b3952e45976b10754f8b73bc9f22d4ab513ec1619a4594b15354a9aa7a8aa42b9) (br 17 (k 7 13 0x116bb1ac9d3c89d48a944e92a488912754a81234939728aac42749526cc130e52469720e49d1165a9872916b4139494d150d14545ceb94c854a30529254a59a893a575911775a4e61ca445cef94cd46197293c356269) (k 8 21 0x27c9b0729a88228239908459472943494a2f3522e86d9494842c4a4286a74f2a50909d49d52a44618b767a344a92228c910532dd7e1f5769d52a04aca8a4dcb727c97a8abf939632554549e2a18669c9c9b94ac405f98669c5ebb6503a4a9d54a46a8a0bbc687aa51375525452ad42fcd352d14c121c5f9a660a8aeb0bb528fa154ea7296a60b0c16abfaac9e52186b53048124e72a767a46c8b9de5f8fa5d9824dd6a4aca66a4cc8dcd467c8d2f514a790245d3a46a6b278685396ec324e91d642d587292342e5de34e2e93cd62a0aba4f455b55d529272ed3b29909a4234959aa82105212454a9482fccf4bd3a48a950245d29455622caa514b555145f98226eeb21cc35da563a89b2045d25475a4e9daa9cb294f41f4959497246cd4b88c12d6522466a46c5449d3e3068e72c3428aa52d65248c84d215)))))) (k 6 12 0xef22e77a444adde93a8c971134551d9ba8e11b8ea427523aa8d355f151529628d93b2977a1ebb15f938fe8bb4c14abb43c58b4c58a5e3acf))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x602001004000000000000000000000000000, 0x101c6109400400000000000000000000000) :=
(br 134
(br 92 (k 7 18 0x1375fbbcdb34c4dd474cd73428c4b92dcb1ab4a166228685b887ba4e85a8885546aa2a285634bb529693bdca9ad94b4852ecb692c69ac7a6a3dea2295352d66290a848ba4e36cb14859e33ca8a42cd7795152d41485477bd5c2c57e609769b9da29535679860f65bafc5b962cd7791749da73b19eb38e177a8e4edee4ee4f03) (br 180 (k 7 15 0xb733ccb2fcb516a72b04679862d57e2d485254e560a64618a55f895609241a57e698bf25582592ec5a8a12d50324d7619e90a849940cb5619655f8f740d828917e6587b96e9396acb3bc8d558d24c94a174a526469679c2304bb40cf72d5daa9) (br 188 (k 8 21 0xb7234a509acf384aad9426695294e5b0a82a6ac4ed18f295c551c5f9a261a4ced9d83bb3cd1ab85fad454a558539555658cf48d2781955184753b50a2c3750b76686a58b06c888b552ee53a949a2ead2cc5555c6ca990bf2ea9a5b8e216ea394a76cec5293532b28e55544d5947096ea9659234c5474fd2781864708e52d5627687516ab13b452aaa4d59532290e13b50a15252b225aafcf716e5ab3472aaa26ac5323908732d6e5285ab2d6276876ceca8e3c76997732830355d654c9245f96e7696a534e5588b2cc55513b5cd31bab4aaad45414c9642c321555a55347b9df519d8759de9b9dc93216ae48d274fd4781aca8912a76955394eec08e526aca0b14cb34d3345263bd2148d274fd47818bf3350a79) (k 8 16 0x48ca5cd493a9691a9b6126693a6b511619aa9aa8983aab0b4113f819973126a24f4f3456ba895153d4d50d3bb09574ed81a093f50561908aacd54d175b2adb3129f8d31a9dd8468ad751112a8d04ed4c8e52ecb5242a13043356e528cf2fd8676a647254541484b6a9a3456b3b6a2b0a82992484a97e5a9d4613b460682b08bf586428934961544635515b94a709da99484f3890a7997751db65a893f4d7029b83de9eb59db51c48ed5454ba09a9555612c4ed909222dd510e4b29824d988a8a9a49996c0ccd3f49d354dc58aa276a97414c732a9))))
(br 119
(br 104 (k 7 15 0xa324251aecb92fd3548c2c8668b54d9722d4d33d53c39d0eae334bb2d4a92e676264ad4a4b92a65a50adc0d6a35b942759c6a513d9d92a5f9464de5a2eca319cbf81942cf27a9aa6e4d4b52b54229d265f8a94a65adb) (br 103 (k 8 17 0x2866691d958f07716c975ce675750503085be9325285ab8cb35bcec4a6ae9191755e7629ccf973b1a77575de5a162891a4992a471ae4909c644ca542282a8a957d4d607430b71eebad950a9a8db3dd355097560d353de7645d3396cdc94899936f7136a31479f60c294b76050a348ee9695181afcdb5484555196aa4a160503d68a925454c0d81cc8a990a6b31266a99694dc5bd5c5a8bba15f5230b3abe3c9baae91dcc4897f814287bb2f4f5fc4d8b655d5d374d6760b1abb1e7b9bd3f2e5234d6073d) (k 8 19 0x7b1c4b75ce9e478ee4495aa10be39a4d2d1636cd8ba1ab656e6e2d4a51525c93252931205c24c5568514a6d93f55a7a2949b498c45c9264885ca15b6558fc5288bd0d554cd371573d429345b9724993224dc25596c264e12acb92950a690b7264ab9ea62499deca265352b4172849a4ad2552e5a952b716ea51d65daac2aeead2acae19d8b92a4999334eeceafd0c529b737968a92b4bb28cb181afc429464a4a3598a15d8a35a8790eab95684a7322253153d943a9555c4b350d268b8951748d1a48994894cf5373bd5c5c87a2352a2d4d33b2829ba632d5b9935cca348c5557349a773d14129d7e4495b432774f4c5324a50925a1a55b428ee98add4a394891caaaa6ab913baa9cb292656226ca12c49ba7b091a4792ca58ca45f9425696291a65c2cd)))
(br 155 (br 123 (k 5 7 0xcf3b4c5b3e9394e284cba7b6c2ccbb4d4b567996e5) (br 103 (k 7 15 0xb748c5341d557b8b03555050a5c4b8ad34d1533d4c5425a5852a5961a243dc65adb0a255f0a2e2bade4bcac2b8c2569a693d36ccb14b3ba08a91b77996b944f4c1a96baa7a98d950a36ccd52d094f53150923152db65cfc2852d2154a4b4a125b4b5b94d584a1a96a7a852d6dc5cb09172d55255ccbcc93b4b4a15c8cb9895722ea132ed21675750d5556e8335) (k 8 16 0xc32eceb29eb9a5adb12d55db6758b7b6cb53accb4796f3accb3f97b2cccb38c50b1ebdaae65b6c336ea6da9717a79651653b97647b4cb2b8c50b6c1dc8f698b36dd5cbca62b4a1254b2e7eb71a6659b636c42af63ba636524c699b7571ca6d952cb9f93f23d5f2964fd4f1ddb7651b63791e935cd2d8ba9c45d35619a2146c32c4e165861946abae64990a8f1ac772aeb71125496ecb6d9732f2b4d94cb71c3c5a5419f8b73b5a216ecb72865cfdb7271967594a17254af2b4a63652d254b2c54cb5b64ec6db2d2d9a96514f52da73b31a99cb449a5adb26e2e30ceb152b4971bca62db0a96db2e7ebf))) (br 152 (k 8 16 0x32c9324268b0ca5384818a965b6c4d54332e7e27f7d1a2a536d35bb9210debbc0cdb4d52e2f70354d21594659b73f538d14858f48ebecf0b49a73b9093b32c9d8a965afe7eb3adc5e5655f840a6abf484d114e5cb35c65d92a0d1be9295296e9aafccd153216794f054d3d35b2a2a94afce369921335d62869fa84771652a6d2b6ac2aaa6aa0a9a50e7f034b5b71717e619c22873b67965718c33859632db70f19ea797e16e5289370afcbb29eccb3e2e2fced17d2957e52d2359b3c76854d3c9967b2e062074f2a6cb6d89d9674f27abf36ccb9089dd9d5b27676a82cb6666af7) (br 158 (br 123 (k 6 14 0x21ea7b6c142dba7a1ebb56c0db2de524ca1c9ba7b3e4a4a9264edbfa1ecb1856d93587b342ccb7a7ab64d84ca449b65b3c668ea5c8a92b4cd2e5564c9265b9c2bf) (br 103 (k 7 15 0x62d5b17b6d8de4fe46b9d3c54ca9a7f65a7add3b0de6da6a4eca15bac38f206b29034eccb27694d0c48e9ae290a4ca869f870852654eb0dfcb297329abad94a9afb3ba7ddc6d8db5e551bd8db908badf54d36e063165a52154736bdd3cbe9b77f50c5bd6e7e9ad5caba7618757137736597e2dd23ad9c627665de599a1c3c37a4653cad8bb7d48e06688a153d7755d4b6d90356e7e40ccb2866b27) (k 8 15 0x619a671c0ce54d44a69edb2ca65855da55181cfc30c87264ab819a26d8ab2644c96255c0c43a4c14e8754db649a6a36d5337b2d8f9f8939864c89558957031b6949c38f32d734ee9e4fd3ba3afc6d8b5334d32a5964986dd3cbf31e56ecb3f93adc5fa12689352fc94966548b334612b76584252968a6a2e32990b2d8630cd17684d6ca65b0ced7189495297163abd3c30d2ee31294bb2c55ca9a78a965adc2a6ca65afdb70f))) (k 5 8 0x2062e66a9dc5ceb28c9d935243298badeaf8cb40e7ecf0b932e6b0f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x402001004020000000000000000000000000, 0x2101c6109400400000000000000000000000) :=
(br 161
(br 135 (k 7 13 0x137091599767317c5fd8d3b26c4d9423349b31cb34c89b2fe9a5d5352fe769099eb70a7668970992359aa72ddca39567233355197e265093356690b0c464b3a7e4c982a3aa4819a93f599792a4b390867a9d4781ac459d8e4c4a981a42e1) (br 103 (k 8 16 0xbb28c2a4b581946a704ca3254cff0e07321d6a509873f2ef2e0735a97655cfeee972dc5d9598196361e66156c3a469695936d2d48d239f12e5dc84c3d14ce933339fd9c9f93f4b88e2b84b9773f4b50e5399759f1e91d7c4cab2949295559b48e568c9f62a4bb2148ce244656a54932970919ea32689acc39fd5c53903aba7e5d96e08ca54e54890eb531ea99cb79504b74bc7c30cd19f8fb5d9462dcb128d2d36e6737) (br 99 (k 8 17 0x5450315b3970f2d2dc5596f632661bf0eebb4e439194d50948c39a26b19bc58da2c3a12875589b24c8d21db606f4ab4e35a42732d68758dda25d232ad1515691db41277f17d0e5556d89937875bcfc89ad6bea460bf9eaa7594d52d48d56564872fdda3b4a758d336d8952671336c32b356f770dba6ac65e6ea1db592a61aad9775fd9c84a66948bc932539bc5f0e62f88787425335587317d210dec3a1dda425333b5c26d843b4f873b4db29cb78fd5ca2a5a5e5874cc9ed667e91a764b4465099e91aa9cfdda27a304c2a9cfdc27dd7c21d133f92d58ca74cd7e8f8995ad794cd1970959464691f4e1769b65bd1c84ad6a0a660ff2d5153310e5dd9a4d899a654d89cfd1f5b9592fdda16ca34cdb737) (k 7 17 0x1225ab450d398b6ab36c385a7cd957244b5c38b5335570310d55d8ca315651a5cbb055aee0af0e7f2ee8199c619452d606a79f93d5fec610e4993261cfd2e0ed9fac5762ec1f25e6651afc4bac65d97f47054cfcdb5fcdc6ac972342dd4ce509989aa4a6a52bb9f8e51a286966729527fbf8668ad2652e54cfc4c953635fa8e4342fc971ce12438949cc4366cfd6310e9daee3eb7))))
(br 181
(br 97 (k 7 11 0x29c5a93653a5c51cdc4c851a6712b495fac872cf4fb948db4d52134537047aaacf2b0b14cc357f2719a5a92e27ecd2d497998975fac62cc9719ae52d4fb4364eb728e344a34d46696e5ab94b10c625cb744a52db9ba061839aa06994a66226f3f1a32932b3510a9acc6330f) (br 112 (k 8 15 0x15244932bca533d15290b12b4cacfb43416c91538fe2149119d0e40d1e336c3c0ce620d5314eb323e4e14eaaacd034352e5dc7c869b64cc4fa5686952d32ee7e173aaa8ab3cac4cc364e58cbb8fafc8489ba57094a547519365396610a124ca4aa9c4f91a409f49ba4e9fccc9ba3f095484aa9d3d44c5d21ca2a2aa32cc53926a94c83492244a9c994249b0994a57e84a8cbb2cd9a24d0919a519b6a72ccbb50b1c999522c4ad24ebf6d9675c498cfd1f63836d53314654581a430f) (br 118 (k 8 14 0x2d30358c9334d0e3ecfcaf959264891f495c267e2bec7cdeae264695a47da3b1cbcab24c931b19222d4bf25cc714e731f67e2bf592251996856b1c568fa51afe131f0b52c6d22fcb52c6b21429f8489ed445aa8b5917f094c9692d2994274f271034cae2c18ada7ad36bd9b24f379f92140c8ccfebe4644249126cff7127f8357e9e21a8ccfcb8d3c8198f5f2f88726499a7f712264d90f83478b52b4b15fbdc848b52b4a115b952c50e21a68a1d0926d3227e8fa1d0926ee2b7) (br 109 (br 148 (k 8 23 0x37a6c5f94e7d27c17e53a049327cfa2f93749d3689881668fc6397e538f66313f3ed377b98e4de4e31ca78f97e872568ca623dc9731ca3438a12a612898be66d2d5659a090c61649b17c73335025b868a3e3f4989bbdd2731d1f29cbf4385431e7ea7a4e8f88f8796e5f94e210872fc9f608812a47d2869a284e22a4bf0875aa055a2d15a6888526d6a549422aa26848be204e620489284c13959a3e8e4608c729cbf43a2643ce631ca766914569665a94e5f9525109b3355a0fa81395715a9a243c9f6097e75166538b326ce21c449214a2aaa98e2552449a266871508989a2a92d4a12cd826916a518bf6095ab1) (k 7 15 0x13f4dc3397f694649ea5aa2c244546334962545212d290a622ccc66914712684b1bc8b10e4696245fa3e878c9458495395046398bf4da263dd1f2fd0f831332569ea6f3f7b93e0879ba7b3f6389bcfd4f5f95717f0328e3e4fd21515374ce1f712ea72aa27da264dd2b4c47d44d5224c7d2fc2de6e9ea26a9b4898c3d3f106469625baa6b23dc9f2fd0f8c89fcf50f466134d)) (br 91 (k 8 15 0x47c10a44974b5348ea3949f2ccc74c89eca4994a8be31dee5fc244b53e8697e6384496a692c4729a286849d5d8e99ca85fcdd5753ca7ace9e9673f43ee227aa7a333f0ea5ab44b3484e5a694512aaa96ad11a2b312e87b1c24d32e548652cd16242519a6872d374e22519426e23449726e87b1d213965213e47a1e4aa26c73dd329b24e49e6e378c5cf50d4c449a464795324d2335b124f5a73716641b4698a1b679f9132f67dc9c44ef737a792316686a5d63123a88d116ca1969239fac6c725a84a7ebb0e659906b1c9e3e1a2d359d7e87) (k 7 17 0x86952f72cd0307f7bcfc206f73fd7c1464dbdcff4f056bdc7b24cfe6726e8189bbde7e27ef727f37a7a1c2cdeeafa7e4661a5497c81a9e465379f9bc81921434b34fd037ba3c4c952a6abe94a7c7ba9e3de8e4354f4f529939972b4939ba261fcb540cbb4dd0e5cc814dafc398731fc7d2a4912d60628f35554b55197616b031fcbb5fc7c2066a58449304994fd5281a430f))))))
(br 176
(br 135 (k 7 16 0x1474ec4c8a7184fb265622dcdb66847264a74d8d1394cd97e49a65695658659d8f57d574ee133d56c39666a3a6a90a774f21291b8c345355649aaa4ce36cc3385827b85ba64a9728e584cdc6796e709864d4c13dd333128a23cb39aa764d66319) (br 123 (k 7 16 0x20686b04ad11399a76a3a4e1527dd551944d97a7898d3c9e1ca214551d4e5c08753b6262a6aa7fbf826cba37926a94790d0fa4ca12a90854c9224aa12cd2b57eab2f28c88f11ea6dfc81d7c86afc873368e21a8ca54754573e2068f21abfb995ab10849373356d4749efe379212a4e5a797eb711e3788f18d97a7b6c54a32448d24d8a24387d8d2a9488a94a8ea32e4796ea94c99f5cd62cf) (k 8 19 0xfe4793ed32ec44cdba7ccc426b221a4b58afa918b19a9c25589f53db619a479a654dfc66a7c54d3d6f271a26da6a36c564a99aa433d53c8486d9b43921d093ecac54ab26898616f51305330d93afc5ee2a56cbf96a8a9989ad45451db2116589ccd034ed632778f1c25ba3c21d3b58d564cd0d6152b709b6bfa388f1da6da6ebfbb9511567d97f3340c5ee5aa2b1e5f9412fe6737b3881a669dd1ebe13eb7384db089aeeab21ce1bfa774726e91a778f1b670a3cc5a6f5fab84353d3ee8e1f686976b22fe6a91aad3736c4793eb793b1c624abe7cc325e567188aa66a95649998a32424e51565b966a9152a114e4c986b10b1346b22a66a6dcac58b8caa9a34f099344e5548d30d9385b97ea9284a325c72ccc53d3b2dd5250aec5dac66ecf)))
(br 186
(br 171 (br 103 (k 6 16 0x1094646922413515acae2455652126d96ed4cf519348695045a1a472288a69f51a70aa42447d21cd62dc874b9869912743d0328cd62a4912a85d1d49961b447d87d29cfb2a89121cfb35986b1) (br 135 (k 5 9 0x13755484cf4fb4849a93e4660690ac4599ca68a42b7137b8b2aa6a12db242e1) (br 123 (k 6 12 0x96a6a95a6f7f1375896e6dd3c5b9b65648ca6f3563cb736e9e0d38c9128717c6916a56a447d76a833f25a9da6e465635f) (k 8 18 0x434fb4dd231a35f2aa68a7c63d5f9e9f686a3cb9a6e95d3c429ca5496a3349514fddac6c1a269f698cd2c4e1398ab5189f2c4db3864e5d859b847b2acdb0ad15e9e2b54f89a4e9f3f85a93f3458272c0c81a7ca9c9ca32ed0e244992ecb52a43eac4e136d1e15a5d9529f15281a1ae14bc7c5546dcde9e2c6a9a26994ed71c790927a9ba1b27bfa8e655a763cbca7b5348cb8ded9b56e7e265090971cd32d38b355b3425ea6b1a46939535da1e3eb711ea38a9246b52ab419f9094f891a1e3e4f53513d5a9a2aca3256523bc8c2c7d55a0cfc89a765659a43d1cafaaa26c9d560d49913f8ca124dab423d2aaca7a90ad4ac946c17694d16d44e2579565092a5b614e4f682a94251928284b35c2c7)))) (k 7 14 0x40d47564a2a7651cdb48e7a2ce9e566567dc9c36e4f371214b53b9fac6344e54f5213ed0d2a64e5dadc5f9b67d919564db9fabe4f50d3ee4e9b94549d4713b5956a556833f5b941425c2c7126afa7e53cfba392bac8b3394a95b87da32b555475588a0cfd096dbdc53a122a469224489d56a2a5232dd321546b5ccc35895136cb768b3c46509615716da7e4c6064f4c172a430f))
(br 191
(br 166 (k 8 16 0x212a8b1a96b4466a5b71614a9434546a69fa064f6e24661a0a16d96f295c4a79f7592ce9bab6a79f7094670a212a95c50d212b8a3385d2929625094648c90954d9521caa146390929d523f9a65895a668709566796ea927ea9a0686a644c9c2a10a942502ad429995c521434d11a884af253aa4d31fcad13d548a94353256a148a142b8aa6c7122db40c6698e6987ad1434eb5518e9b8dea792740d7e4fd4f7b8931be1e2849b2a56e0b29313d84aa4bf4353249c90bdc939eebf2430f40d6229e9fa8e4852b716b2f72dc5667ea3a4eaf89e37b1d5628d2b40d0f2cd861f7592dd9eb51b643ca36199e224d1644350c768b228f126ac953790995ba1e6d99ea1186b39eab64f5796769e5cd4f7d8cf166c7286568683ed4f7b93eab30e26e5) (br 103 (k 6 10 0x284a71c22151a4c89abdd56a9152b70f74cac44ecd6b986db13093986b1d4b13e90e675892aad458b0c3e90327d86a3) (br 135 (k 5 9 0x1194dc29cdf3f20690ac4f712947b6c94a6ab893254adce11212a56f3b) (br 123 (k 7 18 0x21d132dc556669493336e7a96a6a4f65621c95c4d955568e9b9fc1027f67d892b4c72a64995327a1c8ca1ab751d5651d8fd7b364f519698db9bcfca3a6e58d7c63cb7998d316e769631944d0d9f8b19b87da1c7da3a3c6395a31cd32b4a95b9625f) (k 8 17 0xdb1326095b3d2cf2b3ed0d13e29d46398334dea393ea74de7e13e6d86f58e7aa715d234ad471da5acd6062acb14a4e136e4e38458a4eab1ecdb22693a7cfe212a319c7349d0e40cd310e519b6a747c7c21acd1ccb52a64ea3a3e19a5c50eca93720e52559092ad527f9f83fa1c9f4ec6559a84c7d2769adc499526553210eaccdd1fb899b34d3d49d373ee76227379492b4b5351a64f513379414350ebb92d2a56e2dd262122343541ac9199acfc33626bba761a4894650f4714721e3e4f9033fc9d5613760d64a32b249cf5217688fdc58316a769f684a1c9bb37296d8aab0a8127a5527a8cd1dc2c7)))))
(br 196
(br 171 (k 8 17 0x57d4f12a898ea56889a8d6949d291196690ea7558cd21b13708a929cad6dc7c2473f2cc9f8fa9e21b3fb385c66f3f43626ac9b69091f93adc9593b9b8db5b46dcdd5556cac8a76d9da36eb72b0ed4c9530d4667e939675651319a89ab2b7384ed36e3e49c89a4276ab26dcff1e564e133521afb1c9693b14795a1a8ccfc4ad139fa764f23d56226ab49889a1b3f5b8a7cdcfb435b61f6b7132edc793b4debef70e136cf79ba3e564f7386330f2127b889264a9129a79a2d8a1261a85855565648df62558328cdb8f8a91ee99868b53de32cf) (k 7 16 0x256aaa32accfca7a7ef727ebf28ea79f691c9c3956a688d1485123452156889cfc9f4850f5090954adc44d199f8b7a793749d035f9194c61e0bf44ab28ca1ca9424cd1f48a1b55aa0555394a24fce53448956519424eadb0893ed294264e21b279b96e36cb340ce54861ec318ebc8a943521a29034fd0db28db68547aab844dd46909791d551ac96e385b6cf))
(br 201
(br 166 (k 7 15 0x1214a47a95a32a092186cfc2d4a925cbb34e7e1675c5594356f3f63cdc959374352b9f89fadcfb47b5f2726684a82589b69bbdc9b9ee2f284d54b6ed4a3e5490e149bd15659f93f59c5bbdd27d785bc9d47dfafc9ba8e28eab638c29cb597bd7c95a1a8c9f69b861e5d639f9274dd7391937d08f721c9b5b88ccfdb6cf1034844a58684d9c84b8c99a76fb9eab616ee54fe6e40e32486630f) (k 8 23 0x3b494ac4db152669425997627aaca433f257470995696b1f7692b44d1f63d476d8ac95566d7d56e7a28359898c18695b436333f57d56c72be3b4b136e3f27054c4d5b226adc650d2b2266e2564ea9499b47cde7e2262ed3661cdc4ca529dcf50d4fa8e0d3c7a1a9f93834ad3950c727d9a4a90e58ace89a65711134ba6e69ca63eb716e6da8e055ccd79265413f98e6d96e47306a9e5c379dd672329ea3d9b34c76cde7e66cbe17d552aab12aebef70d69095a5193d564f74856e0d651aaa90b0d3e8f8b530cfb58894b068fcf5454d5713ed476d93770c3c94a323ecd6434fbcfae64b9860972247d34872228a2434d13aad484a52a12d2d4aa28c915aca5226c7d25cd2228a2a9388c3186b50b7b991a70aa50a0d65baa4599569110eb528c28d6a4396e971193eeb291b0d32cf))
(br 206
(br 171 (br 135 (k 5 8 0x618a372a7e5666b370ad25e7e93a6e9ac7c669ef19) (br 103 (k 6 17 0x5496e58bdd032d4731fc589eebb1625a8d417552689625a9245576b4d152852329ba062dd557b90d93dcc518a39ba32869f66b1214d54d2dd524248746484a32ac9a4755a932971212c6568c9f6c3) (k 8 18 0x619369f12b4fc9c5ecd19596e8ca274f57c4d9ca4cd9b5ec67668e65497669cfc589c26d8d340ca32ec6b2b53e4d453cfc669cc9aa8d372ecde36c204e12b69e89a4e9f3f89fa829ac0c2b55581a7d2728cbb43865345192259f1ad1e1529f3852e344434e54c8d1948d143556cd2a691ac693976871b7095bc7c2dced4f8fe564992a52b5553556d0d464698992a626aaab686a32b7232ed26691a5689b6e7e938accfc44d053510e48d9a89adcc1946ed0ea94b6ce18f91f4dce1afb1c94a762fac7ab32b276e540d3526481bb4b726e95b6e9e2b456d5995a1a8c91976a6aab25243a9a4c95ab122686ab6b726e41b6e7e232b2aaaed2aebef7))) (k 7 16 0xe519e918bf4356f3f27f6719f5f054c4cdb565679f8e536e9e36d7e4fd9f370344a94662666add21564bf152aaa2684a32db9fabec7167544b1ac858d3d37d08e52333f2fd6e679372333f6dbdcac9655a55f5666ead959aa959a78a8d66561215b93f4f7dc9c36c5bb94bdb36567073f9b93b8ca630f))
(br 211
(k 8 16 0x94a3228ad491234cd2f296a42a113e919026d9095baa43852a48912363095e529464891f56a0fa70a5aa8c25295087baace1246cf2dd528528e2d28ca1225c29234d5522c4f744d094a4fa1ac9730d47968b73b4da92f3548f625a5194249196ea92d284a527d4b78a992324dc709b72924e5ba1e7bc2519339094a519cd9794a5094665a2829ea437928aa0a5b09c2952ad26a919da6d97d63d234d4ed36c6dd1d8e9ba4e1864c9633d4dcfb4661e28e769b73f17d5f43deec124eb394e3961e639ee33490ab4b113b59d639fa1e6799c908cf43ccf9b27e67cb468afc2fe1286a62a95b95149c4ad313f8e534582a2ab7290fa3057f6909b5a9a23ea5689a62a921f1905fad34f9ea33096d85f90d54da45aa8ac2c668e242464bb9fa6ecf49c425195050d9fa4ec743e474d)
(br 216
(br 166 (k 8 18 0x12b4650d21a304cd2870a851855a53194b6a9eb1b950d4b10bcb0b375cd6d56c50d3d133ed314350b65038a05734c5524c89927b09509292a50956d5494a32262bc94e3e962a915329426aa4850da295450a1a20668a1b592dcdbaa89fca5093ed31436ca7516695a064ad3d466e236c992c4c31b6b74089fa6281c3ca1212b8add524fd3710919ef254a53276893f86a42b5127c5b46878bdabea9de66e2eeafcdf0a27b0f57ccf3dd41b9929c88349333db695921eafcf6b65656d1433da78c327d0f57df6898a195a1ae5) (br 86 (k 5 10 0x29e596da9ed64684e19e93dc0a82acc24b292b486aa54d214f6f3291c2a91a59eae294a8b19) (br 96 (k 6 10 0x10d13d464d6cf871345024bc7c104a19e9365652968a32c70811ad7357d566d9daf727a7d9626d9c30f) (k 8 18 0x2556e8786967ad4349da70a448d16ecd16a66ab290af25e58156612a11b65baa43894240ef233d0f8c8b7335133b92743da23dc66a264a8be43936b73b4e1408f7246cf43ee621d1321e7096acd4b8a32c496b351361a64204ed5a9224699a565215e50950889b44ac8a2b51594b56e6396a7092d61b34b9986b14c8d416e9528c9b5a99a4891a424e1508b75485b9c2cd344a916e709dac70a95b99e76ad4b116289b0d32490cf49d1f43cb75a91a2e64bb3c8127c9336cb75497909aa942542669594d49748d2747c8499a4dadc3aa7c489462dd2ecf3b4e110fb9ac45899a5ba26c34c9743852a4893d505595e46da0695c2424cb730d03294656a2dcc7384c3212b54c8436b2aa955b4a640a4999e8faa2a5aacc254223d2747c9f0d6b9b3cdb38484add5285))))
(br 221 (br 166 (k 7 16 0x54e7ea7cccb526e9593e1caaaacb3d4acfba7855d6523afc9c4ce7e5d94669a064355b53cbbcae4ebf1374ac2a56ea39c26d8f5272430d9f84667eb73851e36cab5f9194c4fb51ce1afb1c589326d96e4654f59c95a6edb51e7e51cb75fabef703061254a52db2e281a42c32c67a16ee54fe6e40e32486630f0c3cb9f62d4b16d8bb43e461a33d464fb17c8726d6ecf) (k 8 18 0x4a431d27559b66796ea91c26196ecd1b667986409dab5093184a73b58e81a1e16acf2acb731dca282cd566122dcc76990d4dc76a057351dee5065a33cb726ef743c7b8732a56e769c28114643a2666a5c43d4699a074710f9eaaa9ba3289dcc2ddca84a5ac3eca644a542204ed5a8cf548973344faa41cc616692e54adc289ee54ad4c34c9c55b0a940cdb28c9f21cbb13e970e6439766dade3e256adcfc4fab7370871cf5244caeadc7c959f68fa6f5f6391f63d4f1a69f9388ca6f3f57dee4851940e1ead2be959f6868b13b4e10bb70a7c1ce065193e5da1c86a328f1c2978f8a7424fb2667db6ce127a449a2ed63884a32a0cfc5f2334f57dee26a81b0cdb3861ec1)) (br 166 (br 114 (k 6 14 0x12723cdb0db38d8e89a1a95cfd4f4dca7abef718254c3c2d4850d24ca867a5e5672cd3d669f686952b728e6d89b9f6cd2d56e112949833d38cacb0b3787b0cacb0a48cacdccac9b6979ea5686986cf) (br 90 (k 7 15 0x27ea940c81afd0f13d44d192fd21434a99f8d12a69e87adc9f9517b8a95b93744d2b4658e2c73f4cd0353d274dd7e1029731cbf26c931d4b12de1edb13b2b33f2435f7b96e28293a1a8ca573f63aac6da424850d40d7e4850d5bb0c908d1263633eeb2284a321c869d4452c5b63dcdb21d6ecf) (k 8 16 0xc6aa4612b4750f4bcb2284a327da632d0d15c66e7d9095c484b467ac2a62cd27edca1ab89711537970456db5194373240d6743742c68a913eaf87f9fa4327266c694690afc4b6f299a827db1c5b9b6f73027da428cc3ccfc2868652acae284e14152a166489153294870b3d465314374a23284aa42573f43c7dcb65284a33854872a8526e95a32226958d258d6489ca50921319c2894a3385ea8565696dcdd2bb889fcdd2b46552564a99082dd53794661b45063adcc3224db244b16687a4c5295c65a252bca12a10b290ab4949a65dac50d0fabca12a92a83d0fe5d87d5e50929d52569548a4245599e5b93d5ce12a9152991325bb349491254a1270ab50b55))) (br 96 (k 7 15 0x27d5b27b4f57ca7cacfb434438cd589da7083954693a065da1c55962cd0aaa3b853e1c29f4784fa1aed4bc7c51d358f93d434a0c4e7eaf9674f51370847cfd1f27db64f45067a89345dac723286895ccd0950495a6b4f57d564d52b40d0d7684ad3754d73506533d435b6f7212a7a327d96214f9ea3f296d9c30f) (br 86 (k 7 18 0x30a95204671ee06689526d92740ca32a53e40c9f439761da9f4bc7c4ba663353e6997619a4aaaad32eda2548a9939b690adc465569d90e244878f8a242529224ea4691f21d32c79193ed1faf889a0651b3484a1d3e132872449b7689f6db1c959526da064f52d44d3728b199f8c72a52140cb1af95f2c4bef70c348e7e4a4a9385b681a430f) (k 8 19 0x2048ca448921244a52a114f49d1f27d566da1e0ba91aac8d3859e5baa4225566d99e61861ca48c9850276ad45067e25c8f29e3e938a0cfd4f7b87da6669a2691ae6cd1ee66c244367ea7a1c6396a9b5b81cd02ac8d64ba4e8f96eb5768a924448ad4a325d9e23ea9334cf43dc210d2d34c87d1d735893f2330f2b2cf6184fc7c9d93e709dac733d0f12a5196231d2b8990c25cb56796e6184badc9f31ca128cab66a26e523e13ecd21d6e63b4c50a325a94166ab309119505379f83ea069eafa1e7699e58bdcccb0aa0cb78a991c2508813b56a2dccf548548e6998cd93827b1f668d2e569adc5b9c30f0b52a4d35b9daf7152488575192e61b3d3271)))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10008003004000000000000000000000000000, 0x4129c4509400400000000000000000000000) :=
(br 87
(br 158
(k 8 20 0xb3a55714fcb2aaaa2adaf928a2dd9ae51272dd196da6a38ccf3153e18269599cab516d1ed6a8b0f9486f2a727e729f2264f922d213968eac8993066a5bb0c4f89f30cb123582334c327f5919cbf4c985133592fd5a264b1246a9aff992ce7b88c61ebc93acf8324e7b18658a9f6230a53d2d8b4ed9b27e9d99d593ac5ba4e53dff4e27d59159bdb95672cedb16e5f9b6f95244c98735ab8db316364d55b196adb9461acc58b6cc6ad2f9a68db54d579cd3c30d3a4a9162b275255455a8255454fcb33978b5924c8cafc1648f0e56e1fd719aa33b10c3289195b736498b35f86eaadfc669871b4bd3218abbb35595156d9ca92126b7235195b55b5d0bb29d363f8e51ca90994235b56e24ca29f2b729d8a3954932cb730cc5938995351b9abec9aace1cab7515190d33532875cd4f63954f25)
(br 146 (k 8 19 0x4d5172a465b942fd4aa98a958b6c9a8c24694254acc2633526c2254aa93857e5a96e11b4f44ce1658b3619316799a1624cafccf0db65a267dadc8b9537b19667c644c539595b68b952e11ee5f98667cd75e18965ca28fab12657e4f9456599ea923e989f6b718667997190258eebf54b841a752caa6270cd78a14f58a5e458b7729666da6a70b2c294532655254e6a70afc72966c31c272966cdc19947b92e8b84668e4bb6d3526317126b33957e5a8265b6469634729ea2a3e89bdc97658a79965fa63353859a4c4cd678b3619ec2c4db6596a2a57e5159e6189f9cacb30ccf5b854a2e7298689ac58a293454be3245ca91525ab6dc3151326292667a2e619454c5ca1e4a1264a33dd66a7) (br 125 (k 8 16 0x1dce149c9fb05210a59c5911a54a49a260e2a554982b322e8988ad2cb144d8ab728a53d45a592a97a260f24a963174fcb360aec0bb15cee16d5b33d9d7723eacc9d3e4d53229735394f92767cc85135b93f58b2c12eb1939158b89893b2c47b8fc9c976590e26cc7ab6cba3e9da4ecb5bb6c6da7e4d6969794b36d2f988cba5d87187b9a1c328728aade76cf04bf0653b96ce16ee5a9a7e29e98b95498b9214bd130e39aa1ca34f8875652144d66c3) (br 137 (k 7 14 0x19a5aa94c326426cb36099a22ca3a5e996597e1169dd1c5193a569bca561b943a96a49d32465275885c68a99534a2a729da9b4f12ab56084c96acb5b826ea63ba64abd3c4dad57e16b272dd9a0ca3da2a8b2ba309f576db2daab8f61392c6baa6afc59b1458b2cfa196891a4a15a8b6b2cb32dc8c9524dafd3251c4f976a52dd8628e4b96ecb30c9331516f90b732cbf5a85ab2d1628f272dd8721) (br 143 (k 8 18 0x5245acfd3b28ea891b61d275469e24eada8ed6acedb526629ca77551314edf2d693951eceb8aa6a4a436d055deb4a728c14e56a1194eac76b4c84cdad4e176a717ea3ad70e59d272d4a76fcb708d295ca2653a66cc427d82658b566954b1aa747a7cd4b8a7e2a77f7147b60d6d1b675997571c3794e56a4d52154d4e31691b6ccb3ad5b3125c52759f063d94fbb306adb5e3d94fb11d691e9cc599675a46ade749a9cab89eea4aceb1ab7574e69f45232548bf629f20cf3e9964698a7117ea919aa12c45099a589846598a32a2ca7c487d234cb254a93146122f3a1f21c5195992a5895354afcb52dc9db3c9a96ecd4c8286daaacd55129eb719a50962c59c851552c2ab2cb152bf3355b5d) (br 156 (k 0 0 0x0) (br 113 (k 6 12 0x15d30ecebbaae3953536e8f4546d2f3846da92c3987270d260a7e5255211b6b574c31467ba7e6a2a4c17289f0a527e9e694bdb731) (br 164 (k 6 11 0x8f0db5a88f3162e61afc30ccfb394d4bd8a47a9c62b2c4a95a574ad54982b30bb2dcdb8b99e305153148330e9e3144f92645b04cf30d6630c4db3d4e19a7b9b74f15a3ed74a730d961371730d7f31) (k 8 16 0x4cb0e9dad66194f31147a2a4e9d88761867a651730c4ca2e61afc8b9169b16672a2e42a9e637328aae96623cb36d8db9a8db4d6feb689907f33cf74c8de3dd175d1caa717ec326a17e56d2d3baee2e62cb0598bb53d14e1a5a365ce8e97a4e30cad13261afc8b9167711683132619168f26c619f272a9cb595a6197ecb98d9c5756b53559a3aa245dadab88b96eb38cbaba2a53d16968d9d697a7622a991caae8bfa6852afe8aa3c5c8b9caa798d6c6597e7294e2648da5f9d2b6ba13e532fd864bd272af352d7472b7458bd5436eba36ea636ece17ebb65c2a986a7196f79a98946d7332e8e9d8c1afc2dd7759c95c1b2d5b26aa6d1c609665b996264e15fbdc2748d9aacaa29353292a52986bb14b3ac8b32d81c1a7659d4bab95d2a4cac51673dd962cd172b5766297e61c543e5172ccc14c91a5298672a9e634f)))))))))
(br 97
(br 101 (k 8 19 0x1594c4fe9d5b99e4b84badd3e2c5173f0408d6a7a589e2349913d66b394d265259e89f608538feb34b96a18ab738c23cb74eaccb566867a757e304a12d5173514d4e67a13a66cd4b54fe6e276260799ea2a9d334b52c4ad5993d5253745c846784953a6b4854e29d5a27ccd5f96ed10408bf4f5211e4e2b710268a4a3e91aa70d2ac9a2b34e912334b326ca72258a2cc8d6085fa5c8f2cc9b5a84fa748929c8d5693753cacc652513d6705aa2cf52f44ccd4cb942fccf5a8b52ccad2c59a4b94ef9) (br 80 (k 7 16 0x51d3c9b2cca48cd59ca3486da22f063d8d1ab96627cf92ccd153cdc19e9bcdad6a58ceb34c14be62e308d26566689f25353934ae22347560a5f3d24258a2a4b90a315154ed3a5254f4f4b32c56a60946fb2e2978fb53d1529d3e45937689672513e25c9f2ddf26896713) (br 66 (br 157 (k 5 13 0xab95951d959e8f6b69218a953aaa745b93e8916e599f24fa8ec54cc9b9f6cf) (br 178 (k 7 12 0xe127a3599a518e53457e0d74b22ceb9b8a37d8c2be4d189adc5f92e7199e538a75b93f2cc8b3e766a513f68a924589fd5ca7455ca60d5729df36b0e5348e21a5826899a5696a39549344715295345d674fdad4c9c359) (k 8 21 0x75609c2469465698aa71944499e7b28aa6a7b6d243150c5306da2b4ca3da2a5b2da328f68a8fc51519b383e6aaa2a2b31a78455ca6893f317189fd3cacaa6a5a3637d9c5fa8e25ab2e39e92154d6727e265353d1ed4b3ae6f572b2a9aceaaada5667a92a2a525374657d5b472a7e909f33d456afc72da3054e8a8b5a3675d357d22e369a36d1d7451d73dabee4466ce2944b7191b1ae263ec5694ae3a4eac45e629b8a5344cd3848d304c55b54549515a4e749faceb88349333d455ca90a2e5b44f9cb3d49515a49f3811022594a5b9155549ed3c97c6513bdad6232e530517a59d63e5211c6aca3345394a2db45ba8eaccf429d6d7dd55254569373))) (k 8 20 0xa5112b52c4a70972ece5528976696a58924212422ed626898a4699a2956a3519b9d097a9732328f68a94f250b34b89b20cb52cd3e1947d454892c54ec113e4c5195f8b7afd472ce9e26c6322c7b09d4f9625f92ea399eb39b89f33df628a62dbc6b2ec872fd47898b52c4d107b6253a459762cd6a6898a710f94e9764598a68e743456e52a6468966c129f393487d9669721c51afccf0b32d4d1314e2ce93260a72690a8b5137b7a8e67977891a262e744f966c12b489a9f391189d454b11354e976449a2a298a4d545455339d13ec12273918870a329d2d48b2ec4496a5889d2ece38916a588844e8d453d1944d3a4597662e7459b04ad4e47e224b12d45553a5a98a7118b9d1f29f9a2992b472a7e68b049b3b))))
(br 102
(br 146 (k 8 14 0xd252adc47c935b9768d15340912225ca8b942c51875c6c65269e98cd42b4cb2ddb69a8a18bb8424d49162cb5b858acce52ca42c5d8a1d71f1d693132cb9a88facadb4d438cbfa490b17709353849a98a70962cb1c31fe293c599965daa653d313f84c962cb1ca9aa4c9faa66d89dd2b2e9ac7d6e24ca3284e31a259942cb142bb2c51a14a5893f3f4d4e5127172858a0d258b6d532a7351431770e0c32f32162cb2decbc7c8b96a930d22251a5694a45d63495b94945dc26516658ceb17f319a935468bb27ca34d4bf32dc27b) (br 158 (k 7 14 0x4c5665197656a729f21cf723eb291a47ea619df2b72e23e6f6468f9b68f993827addca9aa641b67c9ca1cadab728cb1285325b55b5d0db2556eb698a93a4213e999a8ad59ad43a9324685eeae1191b27bdc2d6f6892ec2a96b6d5b8cb23cb32d4b7938beacad1b62b4b066ad1) (br 137 (k 6 10 0xb71f5f227cb76d9cb4f0f932cdb2cec6254b336e3626cb37bad426f555156e46a4e26c5176275addb628dca991454d860d156e939cad1) (br 143 (k 7 15 0x1965d90e17651dbc675656e7b8bf304e12c4fa2dcbf30d3c7ba7e8d93f9c89f3852756ad40fe1caae8dafcdb33ccb49cc19a93513ea9962db29eb4aaabcabaf929ee50e56e46a6423eaaa28486af555f583564650fe5dd744fcfe7b977455b8b291b3926459553aab0455d59595822ed266ad1) (br 164 (k 7 12 0x14f17653d6e1ed6d5986112c775fc5c6797e659273dadb331824694252b442dd275a9335ad8a58cf7297172db33346aa5b5992674db29ca58c70adaad6c4e56754dae8f769468a2ec15366b370c0d3535576da54d33278ca49d353d8d1ab8599765fc5d3334662e3) (k 8 18 0xc514d4d5475162e4ca6693173575679fa9a68a676528a16f17a6a153b1a24cb2ca2945689172b6bab322e1f33f3dd6a2c670b4ac4de5310455aa736d272c5ae8653154d2cb27728aedb465942224595aa65b117432b6d68a2ec12db4d2da4cb63a99acdc5b6ba2cb4d9888b8fa68cc5ca33cc522ee1a2d6c2ba4c9a2bfabaca16e75c5cd13e56533d0a56e765093357596204f95756649ce13146896aae96d60ed699935b2b3acb26659d712ccdb4d6ca9333a346caa10b749da2ae8f75ad5c4d5274c8f75a92768cee6f5516dae98a939ca3066a10a50c5d3334499988b1d74e518a70cc6b65b5772cb6349c93d5c4c95a42942b299731aab8c384c5ae8c5b68cb2856da68a9ae3654ecaed5eaa1f2a9acaa6d55a99a85693acb26e65aec65b14aea6a62ceca6a8a62a14a1988508d29f23cbf32dc74f))))))
(br 112
(br 98 (k 6 13 0x13917e6596e38cbb21cbf28e6a9f09f2c56e718bb5fc5c8f8a7a92fb4c53726d1f29e45abb135b94e2d4a35f996f9) (br 96 (k 7 17 0x2a2851544bdf68fd154d23e9b9f6a6cfcc4a7e3db06ab81ed2ab16252f27753526aa196a4d570a1ed57be98954c2ed16da4fcb6d246d2a40a4794a862a495355b28b5a68b544e2adb29e5a94f29cb58f86dc7d671f632045dcd634facb4f13f6b98cd4524a4d14955cd7d097aa495a2d94b2c5449cd662126a4d566e36df717) (k 8 17 0x92a853b4649993b5cd1f3759c9297355d3b9ba335b1174ccee9d9ac3ea2a5a83da864b130975090e284eee31451869e3e86513c7b9296b1f29226b258fa7627d267590a5191714ca70b77b912495c69b88553d2442a2e2154f570a2ac7531de4ab494f1f4ed522a52a153252371729d5a4947d29ceb022c94a7a4a2608b2529e3e9daa56224a89a32854ec9aaaa8ca269294d4e525258b3be47b27d469328a9aa4a46d25a9c7d6abf0a7175524fcf91527ccd5215d88127cb710aa75f8a94a92124b3f1f3510e329caaa916e7192e53a2c90aed5a1495753f92aa42dc8b9f9f290aed6213e554955956e58a2adb22b210fb5ba9a9ccd53acb)))
(br 117
(k 8 16 0x8f25c13a6927cb147a265aadc599364c96a45a2e5d8a11ac49962b344d6e0d258932b316e59a6e4ca3e49cd49aa32989631753b0492852aa4b10b554a7e92132a926cb72c49527e7e53c4fd244c96b3b0a9b296655c9729d3f1f9a8a6d749d90a8fa648f90ab52928fc95b690afc588952fd2f2c5522b29e962b72fc9f9f82a54e4c89f2656627d766096b4b16e4f91a95152b293ebf0a6a9c8b4faba9296b3d9a95d90b2c08952932a928c9f1d41c4852a49bab9199d96527e3e9d5f89f2954e23e4eafca323c9f29d6a14a4093e46a749ea4251932a7598b313e54afcb5659351fd1926c2753e50a0427ca92da1c548c19aa32691176093a8d5db449c88d44c1955d274c144cd2304a344d1ab72fc89a944594e51ac56627eb117ea5548235669326ea9adcb14be2ec5)
(br 137
(br 101 (k 7 16 0xacd55812848f3144beaa4798b4513292cc4279a22ccf9346a253525cb8a6a72973def6236da23e4e629f492a9e5098a17e9f36cb13e9044689b23cb36d84db6cb3485625b92c6d87d4f8934b921345ee5b9549398a2fc974d97c36cb15488f938395525da7cb1628b71764c96af9093265525ab9521345366917e4b8fb5a8c18ae8fadc7f2fc8f6d9993de4212e4d942b7265a215a9723cc52fdca73) (k 8 19 0x2a4348ee50adca3a771914a272a54547721d4d4e93e4295d51414a4f9c6baa98f88c9c53925526588b72f259a4c56c7c6d8a990a156a26c5486e258d22f8a9464fa4db6c47c93528be2a4d2554fa4dbe5320b76dc7c931368cb964abf13122434912429f4515531f5f95a14b5727ca124f1f4ec5292e3ea756636dc62848d5d892a14a1236a89eeccaaf1f1d43ed1fa294292a24bb5bb4440915cc9534a8db3e8a2a2b4f2aa98a64fb54b0a29edb3ec22abf6d9f6e2b395747cf71f4a338cbf728b3a3e9dd14e568b045b84faec498de4f63eab942b71465aafdf22fdcac5))
(br 82
(br 147 (k 5 9 0x53accdb2b48f94eb70e54e5a247d195a8534d33747c8d5b962cf13ac5) (br 157 (k 7 13 0x56c5999e5d91b1f4dca2c64274b55257e6285675f1f4dd5b38a62cc456d26ba56cfba2994678cf27521599593dc9f5b95a484566baa796b1f2ba9acc5195f93715b594857662db4264b5166d13166eada9e5b5458cd5c4cc2a63e54e6ef724cb15f8b54cd767b) (br 167 (k 6 13 0x2fcd1315371315f9a25158b4911b1eca35f94e568a75b8bfa28bf3dcb729d762eca72dcbf2c58b1f09b52d1b1ed7e16a5fbdc8938ca7a2a14a1) (br 172 (k 6 12 0x29242a3f192d7513ec1ca51a4c855251f5f95a395554d5654bd9e26a71124a4d34ad5d842d954d27d6f31) (br 177 (k 6 14 0x16babc651f3ec4d51926ca32148f91f7b89b4eaa57e11926d26a4952bf6d95b311314deae8fadc2e95a031a4d150a16d4296e56cc6ae2dcad2b67dd163ed10a6d251f5f9464594d4eb14a1) (br 182 (k 5 13 0x1575242ff0e62c7c5270e9fbec1265490aa4c5d5d29d335f8691669f2359e524a16898b31) (k 8 18 0x5255747c595174bcf91ed7e5688d5b98b31232aaa4a8f89d28c3db8f1f0a93948b28cef4919e5ba14629767ca4e6250a1c8faae1529aa32bf2b4c511ab79893117654947490ef1f28a8faae5b1f258a4c5f95a5a96e67a147da3fdb2850f9507bad6878caa221e626297c92a32ab9672552f36c5b98a771524ca4c3dd675f95a5ba14a198a6c2fccf98826d7e5698b31498a8cfd472a6b3a8e91ab7458f88f94ebb50e7c2cad145d5d98a6e28b252b692525470f7a9aae91ab690d163e2dcad2325696f45133a4a2ebea8abf429438b23e9b9662931947c4953329d3e47c85b292529f122d69929d177ccc57e1325ad5d9929d9e575a53074555ca762e042a5191ec9b5f96e157a5a324dafcb7678c4afcb75d925628546b64da96bf2dcbb2aecf11f5f91f67c6445b06abb168b77)))))))
(br 147 (k 8 17 0xcf314c132c27cb32c5b65b8b16793d2848f465975923e1dd6247cb16d9c647ce36291f679974516e6d8db718b36798a2352f65cc44e8b136d8271851936b738d8a5acd14cd9e2a4c12c4c5659046096a589c66d84da2eb738d8a26e98a853b47d9e6592c3056e4f9c66d99e2c48d4eca114e5ab2cd1314cf4d954598b32d5a26d8b110a8cad59e4f5316597c2cd826d9c638d8a0d159906b55ac45a9d9e36c8d27ce31123ecd699adca716acb14ed10a794f3d5ba5e71b1427b3729d6e59b3d36690a71fd6e718b5678e3628b7659cc2ccb5678439c64eacda2136db2cc8d29d822c5967d) (br 162 (k 5 12 0x2b66592ebbaaf193ecf713f53d33b385faa495264adc89466d856cfd3348dee9ea5f31) (k 8 17 0x36d2f2a21ca56e74c55e6bac6858a5f57aa8c09a6ca574aabdc5a8ba5690b21b6cdc1a56a4596d68cf4183376da42978cf4be7afb14e29d7e17ea92cca1254ad1ee598d15fb053e304bf43860a7d1a2847b9964a94697aa4a71469eb145490a6293a9a926bf678fb13a68982bf13b5f996f75b86893eb32dc4e926bf1266584fd525bc553d4d4d2c16d829d9642afcad22e4f5559ab048b17ea34ccc4b999633b359bab6aa92f5a5572af795767a7d89933c68955455424a8bb55d6b535023a9329f10a4e96d4d4d1275825088522ca34c95a2ecbf264eb652ba232691d5ca8aaab772baa6a2aaacbe635915bac95b6d9ee3dd5d46d573167a2ed5b4ce327d8284d365624f91763a860a76bb4392a2ee7a29cbb1d57e9f1ec6096e8d0a75f9c65998251a645fb6e634f))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 0 238 (0x10000021004000000000000000000000000000, 0x41b9c4109400400000000000000000000000) :=
(br 138
(br 121 (k 8 23 0x4ecc312b60d25350c16b90e578c32bd6627d1303f8aaa2b045d4c55e5390e69860b3b856bd257b6d9332bdca524a2aaa2c692cb30cd39094f5266b272929a9b64ac47b6d356bd1c6da86a2a429895936cac9b7331b4ac881608a922d96b51b7451972130daf3f2ec58ad25a8c507d5aaf6c19382b26db0525176924cabc6096a4397765a296963521514aca4e52d5936e8ac1149285455bad4ac8af5aa8ac56b8691f5450bbbfa87591ac5268e5b95eb1485862bd8f524db98c5c15f49496762b258abe9e9885896b3f6b98646d2530d4f2668ecf) (br 141 (k 6 14 0x14f54c5790ef71af4b3ac2d4a34d55ea3a2675a4e9f8b74b4cb6bbb46b95e75ac46ba62132569cb172cd6251a26c31253ddaea58af2ecb535d3398986cf) (k 8 18 0x44d2118e61bb4b9acb17186ab04c8eaaf2152d639a25ab6c61ac4638c7344c335dda2bd5f3dcef1df8f35d471ee93a8e6bceca39af494b5b6187651429b35c9328a58f02af12757a626be3ca39af498b8bb30ad751d9eb71de63a5615ac31d4b16d857b1cb52ecc376a8c569424c893a7eaf44cd76d9261aedb4f9132bcd73dd562265ae4e3ddb6af35ceb48d6e2e6a1974992b56227c772cce52d64cabc50e4e36d43579d6b735d862eca1b5cc367b2c44db69198662858d5e6b98658957170729a6fa1269b2beca1ae692e8e54c92b2b4c0a2562565313ab6c5d8bb5795961a26eda1b04195b18fabba8b4b3dcb18b865a673119665e62d7196639866ba8e9fcec4cd15136d8f7256d72967bcfd371ae75c5dda0f7a29065dabc5d9373116e65a56d719658b0d9f25)))
(br 137
(br 109 (k 8 18 0xef23e8ba6ec135c97a869cb444bea296a42548fea7a3ecb1826883b55ec117f3955ec3c08a2abc4e89d5696250b0c4eb46ca304d130c769a37b6345b5165a22cc316ab4a8a2c6f690abc870753b55ea78fe970b788b1acff7b5797bb4a8a90a7c2aa6bd9d2157cfeb751d960bdace90dacaca8b3957b2c5796b65adc59d5b57ce61fcf357d5e5ecafb596ec13be3f2722e16e4da5b3950e6e2842d55ec1345650b5d5abeb7a8ecb4b64f6329a30c30e7f9ca8ab797a8e51521938a14b48715a5b9da58966af8b8af2ccb177803ba7a8e7f485459ca4eb7305258fb4c609a21a72f4dcef30496a76a526d6e498ad2a4a52c433aacb50cb4b4fe97addaf330af21ca59cafe9284ee8b4328a3e94b4d11f5053249d450e599504d3254a134965285731a65bc7d3b52ce44e63e8bc9512c7) (br 121 (k 8 13 0x29f4b1375d86894abb1a290c6d6f1f11f30e420d1a6a8a8faddf272c9c3fcbc4b4c15d88f9425ee5abb2cd8a2dd275bca16184b69ebb63c5ddbc8fa5c5c6296e5147f07f47d97213e64e59c772dc29586515f327a784db142d51690893a5a4e4dadc4a9362b53154a8653c8925a9b29e7f62a42bb0c550d4a5bb0e2e1f2bb32c6592a549f32746e5eaf147a592e5782d5456594261c852d93a5e24c49cab58d6e5a8b55158aaf8ba36d7) (br 118 (k 7 14 0xaf979864bdae35e4e8fbe428a9f4f5632064e7b8f749d37a186199727a6a362d6cb34e3f210969a665bdcbba68f7a1a36a38ad0af65a7d47938bb51e5e254a54b5454be3ed118925ab9d4cf95b95a1766bcb48fd165e23f459286be068717) (br 112 (k 7 15 0x26e5ad2393865dad1b8f9ef211330d358d3365ae69dd1daea78cb4ee5e1af4d9388db2e3ef91468d8a15d85d93a4badc96942a316e85628bb2dd2d4ed821255092f96aec96962509832761bbc5085bb4e3e0dab79690a478aeb4ceb25a50c9e5e1d6a59eeb734ed64b582a194135d5523f3958c59672a15764b17) (br 124 (k 8 19 0x939dea56044958e415149d3149294597a9a8d8ccd352546eca5352546ca6a4a8dd975649545ce92524a8dd971e137432b4a395a6ba672546f02a116f4cd1b77a5e9b8bb5ce2e930b1b15552d56e2dd4634cd731ca796593a6eceadc16b6d24d536f4a55be3c91a3cad2969ba8e722d649c5cc354d5b48d5f92a36127c7b4cd797abc24ab75d9a21a4a51f452e832563c7c63a9e9ba3e516863465f3b1463f92e349765ad3748d5e4f5391a73751d335149ca3699cbd6e2bc3155eb7264ab6398652d6f24d331a663a66b1d1c99cbdaecb) (br 139 (br 88 (k 6 16 0x182af0a55656d57942556ca8f8a59689b9de45abc9331a90b5f2da6849bacd730d1fbf8eb272a3b4cc5b5982272a6aaad30a55665aeb49e5e2aaaf2868651d392d64ab7) (k 8 22 0x9ca9a97a4b6524b811269c89397cb44b6c651531c68accb5415b531aaa8e57559214b55954d02758a5aea4d3552ca566aaa69045cd595a6aa5063e2ea5aa691a552abbd14f51cd246db4b681ed5f4f51e3f459c89cd94b2ab2b69455669b2d2f6cfb0e7ba4d1fbf8f71d6c5126d731cd330589b58bdb1b2d0b3aa72d47d77450d796a72eb306adc9e5e0aa34d0421e3f454e64a0af1a48524e8a98d945da8e6be0686b70af1dca14b4bb0d6935687924d3292861aca688d1a6abc579a27729aa12aab18af346732d2722be8246e3c5a9454dd47a0aaaaeacb1f10a1ecc350a3f7f2a61eeadd953e8f91b6b0699fc6990a54d15125a9d6628759a654cb57628aaab4e3f2f273251454e6ca12b6550d0d6ea51d65da4e4d92d2bd1f639276b9a260953b5a4aa1a5e0acc72ed86ab)) (k 5 11 0x1432f628a72ce4c17796615aa3a8cb76897390c9cbb176c7)))))))
(br 143
(br 141 (k 7 16 0x3dc979565c4bb4e56e58ac60ed629825bd3de64856312b2ee9e972dca767abc658b18eaa3a72cb3ccbb166d31669c8ea5db056e7b8c1778a7ce490996bb4ad9ee11354fce534cd1799da314ef7cc9ceb) (k 8 26 0x15ad34d4c53064854b565a6b70a5b86b74acad69976a9847d757dbd9ef2f304bdade9fac6c6ad25a8acb4d2f36cb3304bb6365af30975796a928d12d4db568af20ce348c6992691e2490a9659a47412f2b3d945055e7b9b7255fd6e254db60824239696af0e55c6f6769eea5d3da6b7314c13bc698bdade49b4d5357aece32ac5db3c71b6c731f65e182af5fd591ad210c15d96a6898b2f36c5d982689cc7d7984fd8af3494ed36c929b6c743d145542d2b12149d285a662977395fd6b5b8a29459092a28ab797b4d5a4b4a08e34538ca28294ace5822a6aaaeeb7ab745087a59ee58d8c6dcfd399284f94e4e5454856ed312f36e8a96a7ec10874b56f4bd769fb15e6e10d357d875be5e9f869cbdef31182588304d370d2e4aeb))
(br 157
(k 0 0 0x0)
(br 144
(br 141 (k 8 16 0x149096a93175b8d338cc3155618ad69c5d3f3bcf70b75da56cf57d3ca6a6a9e95a53d6d55452a6a62bb4c4a9acf3ccc3968b522e77a5eb72c4f3b9848cd38b9de97adcb13cc79b3d5e133a79892db4d5562e97adca69cac33ce921532c541a7b3cf74bc97b0d96d70c2a7a9ace4aee245a94b4d2b44aebaa6a6b9d044d354a9ae055e30d0a29ac50b1d3dc1a6a94c2d056d4d47ba6b434f65a314952d433d4a0858b4d12b9d2169215d4ab5d2f2153565b84555714e62e9fa56778ed34cb132daeeb) (k 8 20 0x1450b733cd1aa9ca62b12be9495568a5d0a0a8ab76265a1275056e49d5589b99c4718615b5a79d62868aaccb42869eacdcca098d5fd912869f811caa2e74b99276d17f6bb1a57d6d2d6c613f6335cbb62d24b9927a492635ceb5665b555bd3429e62a7d5bb1a8ac694952d2daa85bb1e316e75566d8d979ca850a6ada58d7139702534d7396e6b757858d71c0ae6b75086bd1555536920eb553950b430e156545071a7aeeaca8b4d96942283555746469eacadb4db98296aaaf394ed28545a1ab4b1a4e286af4b549619b64dd4909357adda6524a4b0d762932768bcc75853d275bb4c53d6f632aa49de5230619a649d557d3b5355356e565273855b730b9d3d6ecea7e91db42c74f57d4b24d6e29eb76ed6bb9a5f671a65dbcc2c693adac7adcf3aaa6aa2d0c575a6a1a47375784d54d5b8b556d3d375154339))
(br 139
(br 150
(br 99 (k 5 11 0x14b36cf714a3ea4e2aaa5acada5098a3dd595b55a5b4db9bce4c1) (br 117 (k 6 12 0x1ad5bac4871de9fd2c1a6b738eaa2dee2186b718671a3d762ddaf2f29e53e5e558d72ecc33047d588b7264c1769c216f4fb694f5756b58d595b66f391ae54d715255b35e5f1b) (br 162 (k 6 13 0x56c5bd6b5969eaaab74b16e68b6cdbaa6b2838af2c5b076f53c5b9c76b5deaa34d7b556ce1e685174bcb06932f16e6d9ee9794b36eb74d) (br 189 (k 8 22 0xa9ce5595b95a609392b4c1b591e575595ae5e3de36296acadcdb30456aede62728736d595fcc8d351b2baaccbd874f0d33dccfa7ddc60e9eacd8cac8c5b5ac631460a9eab2726aaca8236d355fd39aab8415ab1c1b36ac862932b1674db79aaabf879d3d27b5a376d24ea38e162559141caab34d5ae9e58d473863630b3939461aee5f671865657197a4e4bd27bf92f8d95958c25ea7618b74bd8a60b5f27a6d6c6dacea585e6baadd3e5ea6cdc4e57f56d1b4bd86314c34da6e14b506baacadac54d5654ddc26d) (k 7 16 0x1595b47d2cacaa92e10d295277a947d0f7aaa82a4b84699655bd735ae969f8aaae661d2d49504f78d94b25d1b3dd5d5e5419c8b9ad74b46cf797e7e9e5cd4956cc6cbd7f31a6bdac2bc973dd8daace54dac8f34bd392caced04a5ad75559c56555619a38d0d1c6d255b9385cf3f4f4dcc894f4df3e6dbcc51d35b3a92c19eeadc6eda7f)))))
(br 164
(k 8 16 0x51435e8b6315f270af30cb89aeb7a2945176aaaecbc20c52eaaa2cbd475ba142f34b4ac30d766ba5743a286574abc9674558c579de619275165f4baa94b25745ae8bcd14a2ac69fd0ed6c117916ed32a6eb97ace31ceb163c2982bb0772ecc1b1ea5732ee75945d48eeb9d541dcc1c2b5caf8db60cae9616b454c5ee3854535ceb28e859fc949785b9b6439eeb531ceb4be4e4bebb4d25eb68c3385434d6964d4aaa6bb126b81938c529e979b789186688844bcdbc48d468e746254f5bcc3a59796965e2ddb6c117454e5eb39b725a286997649dbd630af215c2384d730f12a1d2c619a668c9f1af324a429254d4a7a62b6a9693e34fe127c1a9a496ce53d82b125493a9f4b1c32f16e5d99ef75a85d534c14bdd71b)
(br 87
(br 192 (k 7 20 0xb894b6bac7430e535e8727085a29da395794c69ac128a33b4b1855db2eb7e7cb12838356591a795dbcae6b69415746fd6fa7d16cead96f5b54d185536975d95a62f30798cf36e574514a6db0c79a56e10875a9c363256eba58a19cb4558d317b8eb36c70ac67f2516349d4fa592b5b53153f3e31b4bc1ace2edeebd9d71b) (br 199 (k 8 19 0xaad3c6d9ef6d58c72abb594c5271551f69e4fd4fb194f3dd3fb694f5753fac89bd749cd553570a622dcb33064e0f7a7ce53f1832709da4a5a4e25f3f3dc4d5c292d2c6898327b48945da7ead99e7b89c96dc2b18f74feda5753fac8f36ba62370cfa79ee9fa628d897d55254dd3153cf74fd1bb4e7ca188da9a92da69653e722636993e342f6d312f50eaa9aabb4b3dd1b4fe9e2bb4b46d3f36d6d6b8aaa6aa6d2ca7dec97da56f3dca7d753faca62344c5939fc419e65652738531495820835b982919e6d72cd8a68849add1b67ad4569825b8b733e8692b1c97a365596229f392ed1b58d6eeb) (br 206 (k 8 20 0x2de7b99f4f4c47293956531aa959c2ada5656da6a4b69155b49ca9ac9c5769eb6a62a5a4f8d1693067ba975d5f5954fc689cb4d5b535a79354fd86574a9505355b5c29894bac9554d64e7f0aca967bd3cd75b52b9cad65554d5b6869fa6293a4ac7030d634f5b52b9cad692a7e8dbac2b2b69fe7e7b89a95dac9fce15de9656672938566d33f3dc4d4e5a79c2acd2cacce5272d9275dd595b531c68adc9d6d4c6f61fcdb534f74bc2b55230dca9a9a3430d19792f33def3156e8a2dcc10d749e869bce5256392f5645bac48db85d765) (br 213 (k 8 19 0x1634c4f74fd2729e28669d554d4d525a595958d6d9c94b4be7f690aca6369216aa628b4d572a5a70abe9594c69a92ec49f88da63555b535496d39f1aea5a7293e345556f30a72d349ca9b5d4fd4b4d69e52d5daca6255535939fc53ce16a59149696c3af624b394bede7ba6235e364c56d9fa4eb531c53d239ca7e92bacaea367ba4e56470ab34b3dd1b4e6d24fc556868da7f4f5b5312aa7994fc6c9cfe2ab5919e68a94e16a49fa37915b452c95315a8346f2b6d0c67cc55ba28c14958e565d765) (br 220 (k 6 13 0x54d41c29593ae9a19ec1d3d1b48edaa1a4b393dc3cdb697cfd27145a1982515e65165eae8b15352f9f8a6cbcf759d434d6369ba4a28b434967365) (br 227 (k 8 20 0x52d31aaa7e9aa9a92da452d63aaa6a92e64496d29fd7450d4fb4a4b39126679ee370a596eaacab0abe898da6ba3864bb105bcbb066794e7be7ca7969a5a7293e3446d5d56d833dcaed2d3fa7b166ba6252d5dac9554d64e7f16353e96989254c52f9fa367ba4eb50f75656d50d2b35e729fa4e92b1c4ae96eb15942b4a4c5caae8b159c4bace9d694a59ee93a72e5272bdd74276d2d29313dd3972abb9f2d8b4cfd872b267a3763574f7159386d34b49c4a4c467a967ba369cda46e195566aac8a4a98da71a2ab4b3dd3f574a5aba36d595067f4f62d315b4b4b1b273f9590ca68a94e16a4b1a369fe456d1637094b25236aea7f315a9394958e352bba9eca9c34b75879d0d2f53497a727999e709f37962c6457ba1d9da90f3a1db44bdef3156e8b65) (br 178 (k 8 19 0x5399eaca15a557498b9492a724bd252c54d59d3ad297158d39ae9274e5ca29e4eda4a7a62e56955d2b2b6ce4f746f3e5b296938d749ce14c559b48941c2cada559a5a4e9ce34aca6253cd7385594c4f746d39b494b4e71a372aaa18a514d52ed59124f556348db1ba9a79554e537495c225f4b4d53f5749babb39ac93f3dd5d46e62b69fc346b21c4d1529c24fd374e752535354fd1bc8ada0f7b1b84a59293546d5d33d3f98ad47ba724c64ac727258d4d2c57753d95386962ab39acbacc88d74e72e569a25f53536d6b3dd4d4be9e19367d273df22bdd0ece4bf521ef43b68ae9ca68cbc5ba867099e97bde62536b745) (k 7 20 0xa7abe95a5e69b0eb6d545be9e95adb4d2f735153acb1ca9a4695bad252723065f6b3395aca7cbc70d0c63ddcebaa8d8d64eba6a4b4b0a73cf3ea7895ce4f3496de16f394959eadd8c3074f48d2b9cad65665e56e9a3ae4a98d7425f555355d2ce9e98bdc19e7bd547bb234da7adab18b54bdae989d71b0c36d94fa59315365f3f0b3da57b2d4c7aaa6b27))))))))
(br 80 (k 8 20 0x7bd3d595b5679cd74a5a7e6b9d698d3463a7e98a37351d6575c298c95271828da62322a55b531a6870ab54d30453efed4ae32fa28f346e6a53470a8b439c8b1a94e13ad3192d943cdb697ab24be367b87bd3d3f58d6d535676453550d651d7259c89cd964e4e68bb90b89b6aca7f39ae94b35cc73ad31a691b4c4c79a8eb92852ada98d34a19824c65f454d451687391c2989d725b2eac0eb31cf95298b394ad31aeafa294c5a6893decc79aa4a29a98a375d4d42b68697d141f345a1ce525b2e745b966629765a95d4d6d25948d8e65dad4c76b892adced75a625964f8f0db2c74ba6982075a268eb9a574b0e1a2ac698bdc7b9b658cfe4a34cbb30c98c9c69cfde6163693dcb39ef7b3ae3781) (k 8 17 0x3e55b16756f023ceda2dd393ceb2a28d32d4c752c9c5b9e628a92add1b4fdeeaccc44c54597981516964fd39516b252cef1e54a9183be4ea562d4f6056d565456db0c8da72704a93e68a34cb51a7273dc7cce6aae125eacbac9aaaab296a9f8287659cb4cbb574f74feb2386da0ff4b4fdae26eb6a57394952f4fcaaae695c6dd64bcf31694fe5f1b98835d6ebead6679b72f3ccbd97623ccfa59ef435b47baf6a5d9d5ba289fadae11af591255b51b5b9daeb0f79fcc71e2bae15b4b4ae6d74c4eb3dd1b5170293)))))
(k 8 14 0xd3729669abcced0a32c58662be47c94f1fd52989a2619d62ccc134cab32c59b0cd193abc7c952989863e5c2729d62a555186d12bf351e628d866894769be45292f618a596996e593adc60a7a9288f2be6a3cc8b9f857a7f357693f4bd733b4a7a5eaf9598653d3f72b5c53ada3852b2ba96aaa9ca574ba793f4ad356b896aab4ba38a71534f27ed71c261d1e7a5252b262f93465ecf14b4bd2b156578a32a48b2bd6ed704bd4296b5d6e57926bb15635d395b89591b05c24acb4a66d74c59eef098b45355790e2ed474e4676794a1779aa5677b3cc16ba4e15e42cacbb0a35db5c599de95b05c2f7)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 0 238 (0x10000011004000000000000000000000000000, 0x41b9e4109400400000000000000000000000) :=
(br 137
(br 101
(br 123 (k 8 17 0x2d4b109ca4ab1a3a1c2ecb543aa6ed0bf5883f97ec7ade38a3254a66a62d5da1fcbfa3a4cafa3e5f91e34c9b1d42a6563198f6b2a3530d7c7d7cde1aea9234712b4cd28472464d313256a3692e55ad19a509d48dd08e535d2b19aad13256a3692e85022b4d70ae119421c9025fa836bbe95126ca9465262d5daab1452eb1e514dea3825efe7f1531f2fd262650211e4dad497284b32ecaf438a92b4934688b153a6ad49927325588549bc516a28124d56f30be6697e194852424c56a63a1c98abc9b155a6966cd568b126caf1a4cd2b6720b250d3c6f28e8f47caf5d8ab25c47a3e23c6725c795fb345f9ccaf26de6b7) (br 107 (k 8 17 0x2c6c4b2692a7225ca3a8cc734eae1fc69d5f1e4e58f2a269d5eee9f2e61fcc7a5861b9551abac77f0c7ae763a2a7290892a7cdb63892a729f48cf324ab7a59b12a47dab95758efeaf1ca494ab3b4db57aa22ac7b21da624a98aaa95ebc8caaa58dc2a8d2d9b0ed4f90ed31da57dce8f6f0fe34d3b5ce8e28cc734d3e1a663a7f1e616fe157cba24b6b03855cd2b2b55e5cd8547d9c63e9a5696352d21c4afe58d3392a864852b27ab9a56d3171a2a43632cb99176e51daa0d46af5f0619da55aa88b505333b4c36293d3b52a2a4c572cdcae86294325265413b68a1a64996e99506722868cd8d513944fa3263b4e672f24aa085b28cc74e543a58e558eae9095d506a31f) (k 8 15 0x9f19c8b2c4af2ae13e9699b8cd33cc5555d1cb454e55e2de36999261bcd1264ab2c4ed2dda62ecd3157a2a722de36af7189751de72f14757ac65d946719a616f551f6722d495554d38d8e30e1abb6c589cad39bafc8c919a39262b939284c212737358ad978ea284a93f89f2b54d1c339394c78bfab941a5a6670d1ca2a672f718559c6a12a41bd5e55a6645a6ec569b1ca88c759ede2aab69a351ab8b78d9574bcb68fa70ce42d563396ae3147d38673210caa089e51d556ace5aba734b0bb5bc6dc62ec5ad8d2115ea8d5de71f)))
(br 87
(br 141 (k 7 14 0x59b14bb3449ca76db093ab893b390e4e56eef14152eae2ac9321ddebf12579868d7ccd2fdb747054936f32c477936932beab5f96e5d93b68bdc5fa562ed556d8bf314bb79955699da2ecd136cd33369b2f30c314a3b1eb5a6acb27) (br 121 (k 8 18 0x12724e8faccaea825a829696b5a5655bdd2f8c892a94992ad5214b2c4ab72c5d8a4dafc45936b72a24d91f22c67e96abc5d8abb2a29ca3e5a9368c96e93b6c55e32a88b1d1d1f45d5152d2755d8a494955994b22d6ed70b77b8ea4993a16abcd35a95b49385d536dad4d143bd5445cf51216e992c94d1ee4993a44a64c227b3917485264d226cd72dcbb588458fb4f264aac5c5b93256a62a8d74f2cd0a5a95479396e9d97ec3) (br 151 (k 7 16 0x5bd14147555286b162ce9fc47b14ed11ebb1773ba2b4ca2869d54aad16ae8fd44ad9456dc9c49eaea0a3e3a926294a12a4c569b1c6296e2bea3264b7a29415349dbb55da89454f64ed72ae9da9a2aea391e5bb14b536cd12fcbb1b6c71a6afaa363a299734c5558552d46725164ee3) (br 146 (k 8 15 0x18eef57d192dc629765f8c52ccbb2ae55946b76b8a30fe51a95232dd862aa6bbbd8e276a0b1d2b2fcd72edee2ab576654728f414adc616ed728e2ea46ef53c5b98f1769d2c9d9166d82ce96458b19d9b7471a25ba7c55d86699a25fcacbb778e52c4bb132bf7b8c52c4b72d4d12ecbf23cc331cf78b8b12846296250a8c63a649eaddaf451325a82dcc37798e719aec5344b5a28c5de8d736cd33dd4a18ea2bbd7b294fb39) (br 156 (k 8 20 0x19a509a2951d42549b668cda28fae524ea506393936b50fe68a4e4d9ee5997e66927116c5505ae48c43d4d477793b698628eaef61a8c36cd7939361426ba24e36991a255de28eef4ece335d466714a7293a29477b14d32fcd130d46711ca3a94a5a8bf344c30eaef3dcb5519ec719ee2aacd5147d295328509d1f5ca4a8ea5754a5a88b2d4c351a3c4699a688a11546926e90b352a4e8cd4293749d4f1de93c5c6f30cc738d8a344832ecd71ae6730ac8ec46b986639ef1752945294c28cedb5aadc4a90a2ab0a154cd5a9ca55471adc8d49d4aad) (k 7 15 0x216ca72aab316042d5554c9a23cb356d0d74dcc5ce96a55547428d74c9555681b745a395a85594a5d54345ee619b6b502cc5ced22dae6198e77aaac5a685d899465af450a96fd17a2aba28eab474dc42aaa36d6a62d3712554d724ea59ae7799c932a4639ae515315953718b3dd88c738cd7498ed2648531d5357bf8b19af45595550a16d9ee41ad46b9dec5147554ad779a67b9ae19c69aa5b655d5ed6b7))))))
(br 143
(br 107 (k 6 15 0x2c747aeaaa55683394f45ad5d4595d8bab456d5ced0e563a645da4e544bbabadc9ea42ab95d5048b7ba4ef3141a8a7b2f070ab53d1c2bf31cc52643f946abade962947d3867325) (k 8 17 0x24a9ca369d8a95589d9564f96ea513e9c9f546bf1c2548ad66aec56976d11468b93949d7e9789d92697afe361ed1b2aca8956a5a4e8db156e2dd1b14697a36bf5d8bb68b8c7b9323dd6e4e55a5553da1987246aea76f70f770ce64a97b1c50eaa9eaba2e6a1a9f552caaacf56e394b518c2654a4a96a294b1728a563eca92aa42a53d5da4a4ed6b7bd0c5aa4a9eb84147252d636b75f9630feb716a4e5765ba7b572ae5bc6d276285ad752568bcc5b9664952f4e4ad638c545d7622ebb15d56acd9a334bb68bbc2b4b74bd3d57525638c7b78c79089d3942eeaab69a351ab8a1c9439686a8872d5d47549c22756ebf334d13be3631ce53b64edb))
(br 157
(k 8 16 0x55d6f25cdb0bca63572db4caac6c24a9f63c30d479cafd4617f254c95a1475734e8655c8b79899c96be2ecd34ce5ed714b22de697cdc6b8db97a4a494a35d925628a8cbd37718891126baa455b15a6c70a8a7d76176a52b4498a3319174309d79a364c9469b05955d51c94975296ae124a34a8626aa57e272e126c56aecab66824aa5254b170952bf335ae146a1afcab2eda65b54f5542aea35bca153cb523dc2c49a7252b4a7d0d8ef704cd54c59ca8a2ecc7142528b342932d315a689625dbde4a1329cb4d51978ad2149531539273655b4126e32b6ae43aee7bd5636ef)
(br 80
(br 192 (k 6 11 0x799a68d8c75ad355d1795b54b46e9b6513151d2b7792b3ce2e28ead4adae51cd335dee8dc94950d361cb731cdb3dcd7928d3a6a8745) (br 185 (k 7 15 0xd33bcd73b62e49952b70a29c23ece5de47a8c2d672ad16e5195a77d34554c52d5919c931a6a7a3be8a93cbc22c5d9578714ad3275de31e5e8b8ccaaec7176d37b8b731db7251ee5da5ef30d1315de7ba4f1b) (br 199 (k 6 11 0x2aa9ece46bd0c7baba9eb2a99a63253cd1b1de384ef498ed54a2e516861ae9d58cb69c2d346e9a264b5588f718a5a976a51a6e1998fb57) (br 206 (k 6 13 0x14d2aaadabaa6ce51b49c9cad6a6d148ba6e9398e799ee778c73dc63a37973b85d9e787152d33dd1b718f346d2f4dd173de563dd1b275a22955b57) (br 213 (k 6 14 0xefaaaba9ece4a7d3477a9e99b2a98c94c1adabfbcd1b04fadcc5698978bea391ed35d986799b60fab7926c3b6c71b4d8e2ed6f23c69cbc9f6b94f7b9254c5655b459d5447d15df57) (k 8 19 0x1af6334c6bd0ca6abaad0e335cd33dcefaa9279ece47ba9eaea7a998d2caa6325296f31ef1b1de639ae7985db5cc39469390a4bb0c5d8d6c718e5db6c2a56e5193256b8cf33c84ab5cdb3cd3a31c24d8e68b6cf313ed7b192f05f4bca5d3d6f171a29ed0c92a2e76aa5a635d332c47d7b8628faef49cf78dd5c1af63274f746c9cb4dc2ca91b49d395754a9894da28ef3cc2edae2b4a349c8525d86638c72edb6719e6790956b9b679a7457d7f27dae27dc679d8c5195f5ba5e5893999b4c6b962998faf71ef1babf1c4e69a92aba99a36a28d73cc6b986638b76d9c6799e46ba746d9ae79d8c929172a5435b8ef51b4ca2962998faf71dea3a5e7bc6eafb9))))))
(br 73
(br 178 (k 7 18 0x25cb791e55d3ed711e6b986b70c4aba98bccad2968b25e2e61ade8dafc35d466192e99cdc92b1c2ecd76688f639a237891a7ab728cbb31cd74f8c735cbbb784e6eeabadf4b46c55d4b8b9465ba37432de2b8dec796e8bd4d375fbdc638bf345ee31c8b3de2ee30d72a533ab98e8db6c5162eadaa691a8651551a693348d53928db54e36ef) (br 192 (k 6 10 0x143125394952a345abb5c1c3575f9456685b9332528d8ef724aa1862d5de6719af171325691b9292aa2bbca6a8737) (br 199 (k 7 14 0x99ab43de72a31532fdee9b9ae71adc16e47bde72a2a9699dac31cab2fdee779b7251ee9ba2ef32672f46c2c4cd6b96e71867779173449f2dcef36cd75d8b7214bb45ce3a5851932d736cef6388c9c254bccef1c272ce41334b2ad8e68c9417eb55559a7090eb77b8d13bcdb998b738cdb3cd474be3757) (br 206 (k 7 15 0x46e5ebbadeef38cf335ca9a66f7267174dc1cb5327d175f96e54d7f23c9f17e62cbd232ddae2fea325cbb618993dd8e27cc51437bafcb74dd2f1464bb5de615a58a8c972a4d130cc7718a19c254b5d1b4dcc76d859d554d273251eea8d15df57) (br 213 (k 7 16 0xc735d670c75fd1d375bc3dd3735d6e35d1779a7c99a372f17b4ce72b5a5e8dbbc17e4fa5ebfa8c3ce5655a5c5691e5b986bb6ba6e4854b8b98e334d131c9f18f6f15a92855c95c2a196ebf7b8639a2f74dd2f7192f2a4c76d93127290af259d549cd756d2727bcf4a8d15df57) (br 220 (k 7 14 0xf717e77add6b2b477a2f253cca2a672f46c3857e6696e1daa1a8c51c94ad266b76b892a8cb72b58628d2f2acf763850deebf27cb74dd2f35de646c5fbdcc7718c746db623725254a5146639eea8d15df57) (br 227 (k 7 17 0xcfadef735c51cb726deebf45d3728eb5aa2a6bbc5b97f1b2668dcbc5d919544b75f84c96ebf5bc569bc8f16e9f17699cbdae0a518a8c972ed86264929465bbdd8e1c262a32a2afcb717e9f5bd3d4dcd717e6bcbde605bad57ef731d374bdc66d89ca424cd21c39e49ca7495956f754495c6ddf57) (k 8 20 0x267170c7345ee6ba2f7f29b371e692dbc5baa6494c52de8e574ed5366e3dcc78bafc51d339ca8ac4aa2272c7b58f7a6bbc63976464ef99cbc97c6c8da5e8c9525553d7796e236c52375539545a689eb14266aaa5394c6ae3459c8b72a6bf30d171aec74bc7ba2e97b8c4e9ee8dbbc8db6e4a133251332f0ef2fdee719aeb71ee6b9395da5ef328e97c6cd218a3dd6a5498f550c7528fa5566270c946394ae52a2a59ef45268ef30d3745cc714b63bdcf336d0b57054d7ef74ceeec3a6ea38f74dd1731cdb3cd25b794d77a5e8d9173dc6bd1b73ea64f84fbdc975ba8e619e6719b6638f7274e525cc331ce38ba6ebf09f2ac7b8df536ba6e8b98e35de646db76f0aaa8b516b98e719452a4cd6dcbc929214cf0e4e8b14cdee536a2554c58dbbeafd5))))))))
(br 66 (br 185 (k 5 10 0x2dc3b56ed330cc718a4ebbc9b98edb3cc69bdc58d515b9b6a28f73be7245d31928f779a3765) (br 192 (k 5 11 0x31431cd346dde8b9ef25394ed1e745082c8a62bc8f7929ca5c68b65) (br 199 (k 6 15 0x23dee19a51bdd1b3f93a76adc2dd9aef16e4faace319adb1474e49d5ba2e778b73bda23dd9ad322e598939468dadde669b141e4e5ab9a6629de1b757719391392b696bdd5deec7) (k 8 17 0x34c51672aa95aef1c6a7a4ac70e35bcd39ca873727292c5ca7a368bbcc5b946559c65ad8e69bdc07b56d3eb7315a66186b2ad8e50ca916a56b1db6236b72cc5ba36c524ab2a7a9d7784bc5d2f798cd38c5196e2dd9ad316b27d56c77bd5c13eb7315a66186b2ad8e31db62728dc953d51555779174bde6334e334cc77b94f5fd5f0fe8db6cd318a71b1c699e71727256aaaef16eb79de2ad8e136b731cb3689a6f7b2f1c5e5311f4cda69633dd51a29795a67a334c538cd331c569ca79c5c689c6639a6f728aefb2ee469a8e9b952a19e63ce2e1acab15adb638d134d6f53dee5e5555153d778db34d4f1c669c5cc714f5b9c6639a6f728a4fbbecbab15a5598609f71adcb32a461b4cf3628779b669d94e525f254e8b738cad16e56956cd256d3272c77b9db9d)))) (k 8 19 0xb12cca52d4a3a46a30b54ca3c4cced48dae6898648d8e49cc76d9dead0c334c34e72e16b9b671a9e30dde8b98b246afd2d2b7bc94558999dabb6b98e1c2c76d827cab51afcd131dc72f03b5763f9329396651aa41febe9799dae5f9866385da7ca5d7c2ecab8b98e9bd3cbf698bb176359e551275de1a6639de672fdb6b71b6939a636d7754d2f2ddde21def1b1278ba6e7b9ae37b1e1cb1954461b84b75f93749e9e1c28cafd2735e5ef3))))))))
(br 141 (k 8 17 0x4ec729db273444c49ab353b3863e574a4b0b4d97896afccd3964edb1c62b4e593b0c1c31f6da5ecb14d275c261a4ea799a36e56b89ca5db3c6da5e93b4c61936989314ece18f8e14c53b9794f4b4b2afae593bcc6590a2d4b294951e4b4f5783ccab2dd5f5fcc4bb528caa62d29cb5d5b4a4cd463c95dcc9aadb495aaaf4d668b515a51cb75aafc852549d26acd0b55da564ab3dc22d52d594ed3964ef714f4c53b5dae295bbc799767083cce55b976cd176d12925b926534a6abd4979afe624c6862f6c0aae2be9ebf0f35fcc4d1929494c470cad861c32b1c257c959e2fc5dd3cb69c32b1c298c95a63dccf2fc5257e90b0c14a5495abf2c64a42b84729db274b5c648c4e69ea4a56cd1435da7295b8419a478db571fd335da573149ddf17) (br 143 (k 7 22 0x66bdc669c295a4671d0cd7127385c6679af570a7b6ce3aea7b2f29e5d90e689c26b8bf635632dcbb33d571525895a2fd4ad713ae19686bd752da88d12d4c593bccef12d50d9a7098d31dae12d5742eeaad2acb6d27e9ba839525b8b6045dd3d6e4698acd17e17f55594b55d96d505499f98a92b84395259fcc422d219fb5de6679de3b4cf2aad72626bbce5618e31dee90a7e31ccf96b85c717) (br 144 (k 3 4 0xb9aaf432aa3ce5b37) (br 139 (br 121 (k 8 17 0xbf2cd4f2675b52c5daaaadb8c61adaa6caca5abaa68b11768a9285153f529a25ac954d34d245b98a167374ad9a334b769895b354b61a145facea4a66b985dcfd331c6674992163295b0292a93455285292a4e56a2d55abf315c2132a695abf2cc5f967370d35f9672b66898b4d49232a4ccc8b5cdae93186293336ba4ea124e70986698bf4bdae635339bcb428b4b4b4e15f8b7618c569945635692fd2f6b8c54fcd316ec317eadad2d70a39ef8f5269e4657bb38a094ebf59eb745928598a55f9aeadd14a2cfca2c9e620bf4bda6a4d14d29ca2fcb52ccc32c4cd4be8b571455a57e9cbdc5ed893131955d49a29ca35d4faa945a6d2e56af) (k 8 14 0x2729198ad74ac2974592a724c66695aecbf1769c8a19285b95b3348c4ed0c579772577b0cc709cb5cab5ba5e61a56cf097a153192898a46b70a15bd0c95a8677ce42853fc0939b2945a4c95aed3286778669a2ad26266a6656272b34ae6626492adda6f727e998a1bdd331575256ea190a4ca722648592d154a15b51cbbab8bba19379cadc498c72d4cf3150b252b5c215ab750ca2cbd399382ed6e9295ab12fd86e3)) (br 119 (k 5 11 0x4ece11a66395268d16461f4d795c952716f4d098d757d6d54a9ea9a27b3b92b0b2f) (k 8 20 0x4de4aabb1d270b391893214335caa3976b72b68632a93a86b2ab69a53ce15dd795c4525b6699c75d5f53d14955d6b4d978932153314a429124696256b8451469aba92d7256a792ba2abe4a4bd3325e99a56cd0a1b3657451b6678a9334ad958ab24c54b3e663353197b5c4c5574be9671a8a35d3195abd96f70ad2c5256b94a5a9c24d4e529e98ae2a6d2c2bece2bccb525ae35d4bab8b51575fa94d17bd146754da2d46569d93126eaba9e25d6234c97b39466db5c65bdc2c4c56ba6261b3e66296516c6a8ace9baae5fcdb99946d71a26bbde4625ae11c292a9492b5d3b4c65e30cc50db3dd0a55c7b34cb129cdb3dd5e59cdb9d85da4d145155ea4e14214afa2df4ad5b4428b14c95b3d18634cc36755e52eae6c56d50e934d14e2c54d2759e2dcaf698ad688a52c4a361cb64ef3)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_3 : ClosedState 0 238 (0x10000001004000000000000000000000000000, 0x41b9f4109400400000000000000000000000) :=
(br 137
(br 121
(br 87
(br 139 (k 8 18 0x28256adca9464133452c4754a88a3265bd14f749d522c51f136bb7282a90a50b3aa9768a2aa4e5a6898942cbaa4b726319ae9272ccb747ca196b0493891bac75d2d2747d6e1d6b75a966d729a2ecb34d83b95abb2aedb2ac9b5b8a5a42abab472aa74f65e862149528b213964ecd0a52c4ab72872599b636d533194352c58d143acb6321f48f2cd3652cf754afcae8b127238a94ed4a88b3b4b1228ed1e4b12849d2c8c629655aed3e55d2d549660c1aebac27eba2c88ca8295d75474c52b4516d594ed4a87159d5c5cd8f53ebb4b468a9966eb2d44652b46d145d9365f96654d5c5db2e55d1b4bd588d0b1aeae260d2b5052a54d14a296654d5f2a35ca926cb39388f26c5952f4989358afdcac517646543314bb529270e43bd5e8e2ed6ec3) (br 149 (k 7 14 0x15d16315484a0d2d1b054b16ba5ad5c2d4c3ab93e548728eea793eb895357a895d55d4d8c957bd8cb315d653d4130e372f1662a49b4643ee2d3114ab35f8a92fdae5ac2ea837d157472a7590bab16595126d9af7) (br 144 (k 6 12 0x167156b715759d6ed70b7285438fb34a1aec54936bf0a0962b76b976668d7a18a95fd1cc329616341162b516a50bb596162b514544d059a2c49ea2c9f1dcb361c9c2dcab2c5962a57ef7) (k 8 17 0x3052535cc50f75f99a9398aa521c93a7c25c4bb2cbf7b93a9930cabace59d579791f2a5975b5434668e5991f5a96f55cbdc7d9626d9a2a45daaf2f2daa1a33475f85dd5d1b5b95346c548b7b8abb5728f6f59c2fd5354a865bc7c8ca872f6b8254b654b0aa28fecb2cc25d2365ad49895215ce34b88f7b28a3290a3fa2a2ad7b25f0a25d2ac10a51d5672752acd93b6c4bd0eb196765cee53c9930cb50a52c69e4c96b1fab8b547d2e286abc7cabdbe8e55c672ae7724a61a5cb7d1d7ea58b30a95295658afc92916bb13226536a1b3415a4b9bc5d51d32438495325d1bd1acb7b89907f2d7454c916cb14725c7f4c916c1162c51661ecab6598ab5157a3b0e4ee5))))
(br 107 (k 8 16 0xa31573fdfc6f2aea39ef6f12746ca356b2e3b9439ec7c4de5a2ae3e9dafc5495347c9f28c8f95b415b88fadc9f5bd66588ab22c4fadd6a14a58b84b72749daa4b55f85aadc5ac9d9a24f6f46cbf61c8417eed2d46f70a861528cafccd23ea3ade360bf5ceaec3adc8f943470774f49f2feae973f851e3eb725d161528cafccd28eb775850996b788b1fe3e3b65f5319650d9e4edb142ab93712f57272abd2d967ba765bca31d7573dd3e0e12a4c3ab9dc16ae12a5ef3b5f95d544ed30ceb46e5f2b095a853ec791e3144793eb77594d2c6b7cb64f17) (br 123 (br 101 (k 7 13 0xb7a9e871f423e93568995997653d1f5b97e136b75ab4468aa4152b32853153cfe53cbe37ade132a9345315fcac938a92d4b34c8ab469451fcb549b94a385596e7fbf9432dc7e278be3784badcb12ac7d8f8b1b797f21) (br 95 (k 8 17 0x28a8a9cb1912a8ab84396a2a91177096e4da6e3951519a7196e6911445dc24d8e126f5a7b117709365ba7c72ac490d06ae9326e2434d5f4b52553d29ab8a42a9a82a1a6345035184778ba9eb8a8290d5490c5427eaa9ea2ae5aba1428b172f6b5a96d122ea7956e5428a096ba1a97170b55ae868da96e549d9450cb719ab3a98cd346ba4de4214a4f952d153cb17296d141bdd3cab62d735ad531c254d2e2f2d0a52a686a89c224292b84a95dad6345213963655c7c54aa25ba86a98e111eb726ca9d0e421a2215527d12e47153af16427dc254e2d31959312a458d44a9d0dcb3b) (k 8 16 0x3ec7ca112d5bd163e93e5ab344d8968ef4ba784dd5d828f8bda964db356e30456982b7465571716ee309b2dd2d3062ebb14d8ba2aa91665a94650cc15db9453eae4f85a9328b99b5709fabe3c336af6f53d66b9a772b48410b575284da153e07f21eaf7f4994227e5a55d274b4be24ca14b6de2ca21e5a50a9499a7845a5d234dd9b1ed1b8f86b26c93a2c27cd6bd9164ddfca196650d3c2836b35a36506771f5b835a968d936b7304cd7184697b4b632548a14b4a8ced362856e9f11aa19522b4871cd6f1f53d76d1))) (br 91 (k 8 16 0x9f53c554b56593e5f987212ae5d89f55d4f2fe96d109f23d76459d6db0978da8aab83491aa0aeca2abab8aceadaf6659455452d5dd5c6697d4b54b1b688bb1965dd5c5a916769a31b9081b8bf3455151cfe51d6733c6c6bce62d4d15dd5db71f23e306a3d3d1f29ea39c65151b8fb46a619671a8f4f5fc9baf71f18385142659c622d378fd9db647c47d167696acb344c390c9c25d27b3b2e9b8bb0bbab9fc8b25aa293eeb12d3fc9efe55c9f52cbe24f2d10a3b9429f378bb22d4b3af5e49d1e1733fb2eada8eeb24f4b15396942bb14b65cbb96a2e9e2ca46d3c1776524d9a46a3c47ac71e5f8a9acea78aab06aebb1995b447c8d375dad6665576322e3f17) (br 95 (k 8 16 0x2372f12e9d92695897a5e3f870c3cbd2e77070a5d8758c671c27716a68cbd7675ddd4b19dadae68c951988e1466f25c551396aa6295312e75d0ca92a6e13163ea5d5c3951f0eedb1c6aacaeae1b672aaed3a5ea9aed7752d0f4f1d62ab5146495b84c5abae61a2aeaec5dd8c92aa26698a70c6ca8ada6299aa3242eb8fd1c3955d287212332b0b39da564da8caa9474d4c6ae55d870e553cd1abcb472dbc50eaf215d8d1395214ae96344db4852b75cdc47e8a908b6a3f534bc718ee66d3e5a2da9d13b39514315434668ac11360cccd26d772d145a19528c83aa4d2d62b96ae25f1f4b4bd9b6b5a564d96d1dc0f2cd49d152d5dd5f0e1527b2cd6b36c9b0cd1d52549b0221c69494a2b14e12a63e18ae326c62b365abb23254ad66d93647d2d5d9cec60e166a4a934b69717) (k 7 16 0x871dc70a5da74dc598b534577570e3a895262a8c4dd823056a6883f92ead2a4b12ad96628972acb131567271b693a42eb1762ccb7a5ac317f4de5abb3acfe2d4c12ec93b0e5e28670aee3e1c26095266cab52d8a1df0a6892d8c9193589314296c8c96e6d374daec8c98aa592e344c52864eb312d24655d5d76e30bb1dc8528502be95725d2752b0d3e2ed4352d2738cb336c25e4ea5b0c4b57693b151f17))))))
(br 118 (k 7 13 0xa1afca1a36bb35c57b2c32ca520cb319e8e10e5293657adc91b4d5a2a4b720487235762aeb7145abb04b3c953ed1068aecd32d4bfa19474ecab34c50da2bb1a74d5b94d2a6ad2ecd7658d78dc8492aa635d262fd0a35d428d8a7d1cbf24c8cd4d9617ecb496772b16e09f5baef5769976262d6aee55553a290a5ad5d822ab5747e8651d31312cdd164b17) (br 101 (k 0 0 0x0) (br 112 (k 8 17 0x51d3b2ca5aa6634e2e4cd6514f5f9a6852d69aad04fafcbb2cd4a4e96216252afccd2ec2ad7e6b9778556ce455f3a4288bd5f12334d35689dd553e24ca12b576b1957a38b3117abb1ca5956bfbf9892aa9f51c2cd9a69ab6d60958baa64eca1296ba90d54a9abb6523f8518e52cb53d9c955214a508563ad69ab7136a7a322852323cb7ae91fc2af62dc429269dafc3a9769cb1c63b5dde5cc216ee58b5b5748c9ea725762b3b958676ab4351d315055d19a5d9a663ce62f250ad4e54728cb727a42a9a96c8456a72ef5fa5651d2b3bcb321daf1b0efa3941a99258ba4628e55aa6c72a42ad7e4fcac153551d4b5aba864e64b174992b54cef155aba72c0ab317428b52dd4f2acbf27d7b24aa7cad530b7204a9928ca3a854c974a4292aef9d85455577c954f2d498a73175b5534f63ec1) (k 8 18 0x24caf5c68a99ab45c68aa0aecc4a8298a47632da98ae7470cd558f64d9655d95759d852c6abd3e973915ea79365da3ea587b0c3a1156bd87c4b317315a6af551ab5d8bb22f16177455554fbddfc2eca5a7d47a296a0ab8fd16720b5348ea4fa8258d5eaac10c4aa7559ca8e08dc4aa691d5e8a515836b15aa9aaa2cb454989b509655794b197a5af634577458fb03433026acaba096327cad55696177415556962cab98a8e51eba13ea0c7caf28258d5e8a1571fd1ab498ecd14b8faaf4529673252669ca96494755544dad48713e52e82a9a143f14aac9624d141aaa8e9c97669ab8bfa7d472ef021a2cd21c515992a55a516c6336aa9ca14459763f262c09344faaa5da7269b28bb304a59365db455f4d14153d76312bdd2d33aa8639736b59aacd569a5ed8b2eefe4ccaad36d62fea9d5c68e346d31e732d)))))
(br 158
(k 0 0 0x0)
(br 140
(br 139 (k 8 15 0x36c4999aa4a5a57898afeb9c8d3314a70b8eaeb714d5d8db2ed5372a8e1a65b962595492c5b745534ed56d0c66a4e5794d595b64d4229c65d8daa489f2c66a5ad5c9ad945da9257d75c2c1126699c6a1a6695cbc2cdb6292db33d77668a5d24af2bb5728652ac77d5e535595c23126258558aef492946dabe8b2514553d43ab84b9a74542a66b982a57e569a62fd765bd5c2ec7f2d4855f9a247c854b5a74552842a3eb524abb27424abf56976495624eb4c29eb34c5431b71fa2a6ac17089a9ca294b1a2985564e1a5a5abf2d4b72caa688d2c4b7a28b31f696c1579492d4719caa6ae657b0496b4e4ef3) (k 8 14 0x11b1e6a19672b4dc7992f6da8ea1a7e286af2ba2bc9ad5e9ef315d57b6caeadaa8b3ac0aaeed9586dabd4355ccf9bcc41e64fa648d2acb12dc58b3d5e9fd144bda24f94346d2f6d99e2cd6727c538e63e936bface71b6ce579c9c6591659a6a0b165ad4c716a92b05b612fac8812be62ad15a92a746595eb5768348edcea4aa91468d2366595e92a745164ab167b5c6084fb06ae4489353d1a4a860a4d25588934e8d2b28b52c49d5789d42a5ae1))
(br 141
(br 139 (k 8 20 0x2aaa094e49b94f3608a124d76b70b1906930d24b266a7bcc4e842b05e6331ed6ebf2645f87993ac123495264a15b95a5aaac5dbb42a5ca5d932cf2865b8a1adab76897e678cf2acb1304bb2fc5f9b65abce56344bf77abc2dc992aced16e77abd828717e2da50adcaf15379afccf1b66796abb98a94598b55d895a6335131abaf699bbdb616b250468f69b36dcaa495a5d95f315b8b6cc5254d453caf98adde6cd2ae4b4da9096a4c549455354b4529315ac957e53d2b08d9292ab2a6b4926249535a4a8695a4c479154d4955a4b559abc76a1582494b51819294a4ad057d4e43ce4a9cd956d2cab6a73354b59a0b592a62bb51c52696cd97e42cad9ee106d966af0e55b9da6d9c257b045ab345b95ebf9899e1a2db33ddf27) (k 7 14 0x2352b2652f3cc959669abb4256569e65db6e62918ae943a7cacbb678689b69acc5daaf1316889b679e66d854abdc73b0cf182f3989df270ea409962845a952479a59e2851a49439946cf2b556304a19b7252b562918bf495e616a5695250cad2576b5c1c7316da6a29e45a4abb7794f18292a4cabe0492abc8519e929e642a8656e1))
(br 143
(br 112 (k 8 17 0x1b6bb2fccd594ed06d976a5d5686918bb48d4bb18dbbf923b5adc5152d5d97e668b4d2d235bce4ac8eda29c15646d4c42bd24a5a57553b6ae9faca247574fe6a4fd4bb5814a55656646d3b5359cb042eca7d2d2b6996b4adc628b436daca4adda2ed5396cbc2aea2a7ebdb8d7645ae6b59b62c6d3a59634c5354e54191c942c6d6c3a462af5529e95d152d4d59a0736dac6b71ec3b94ebb4ada61024faa6bb28650d41bda9ea99ec59e8a9aa732b5f96b12a36a934561451576b5d8d394fd6513f4fcd582f3) (k 8 15 0x27e964588b5db4cab2864facce316e92a8297a56db09cb4d6e5a97e47ac44e48b4ada6558c7344b5919b6ed16e97871a4b432dd7e2fda62fcdb2ccb768bcc1cb432ce8ac0adaac8d191a56304a1952bf79abc16ec12fde61e64291e4cd5d7f16ec9ab54a2dcaf36cf3978db3ce4a494db9fcc46895a2ec8b699565996d2b4b538cb30a59a8771ada62b54f5baec53cbf9a8b32b56e2a67769aac69a6a4fe868b139698bf34e869acade62874f1336d2d628b695fce5a1a97650af79a56779a6570d34d4e350d2ba7859b4d3523cb7398f32dd5eb1246a5a56a1d04a1cbdb6cd))
(br 144 (k 6 13 0x35d2726eaaa4ea79df2f054b2cad6d91b430b52e95ab10a3cec50d5f2b25ed749d96cf2dc2e8e24296ee10aeb5caf386564aeaa1af2ba4a4ef31c21c29395f4348ddf17) (br 139 (br 149 (k 8 17 0x31cc14c4a1abca495f2f0ea155aba8a97a9ac12b6638914557a934122a5f9b6599355b4ab9cb31668cd5269e26a6993246b368a054ddeae4faa6bf36c50ca909f5fded35abb4454d7ed30d366a854a3045499adb1324da6a54afd5ef30ad30469a8671966f3668bb57ac42d4bb346ae34d4315760a862fcdb2cde697a6e62ed099578ef1a697a659a98b3c699c60a3afa77aab5292d5d812145de4aa2a62aa88d5fd53b5a5e2fd2fa1d2427d66af60850d2faa897d746d2568acaa4b571424956b24b6f2876352d6d5749299d245f95e779b77356899a6ca7ade126c15793eb329ce30c1214b5499a51638f152b3a48b157afcab8ad4ce9250b4de6e1) (br 146 (k 8 16 0x66d77a19c691d5cf30ad2ed4939455d49a1d8d816d96371a4653ca152539798a1bceee38d230ba46d246da868acd093176a3a85b618263a6cbb1263bb6dc64bca7a82a3abaa4cfd45798a19c75791cc45fa863bc932fe67d0db624c77598a1b6d76272a2a14aba4d5d0dbb1d2458db6cdaf645dccab9276b718bb28b474e459d8e465940d2b1a28bf5ad24a179b84a7926599de28b6928ae533e8628a98d0cef9184d8ee59b3454afde6af) (br 119 (k 6 13 0x4bd4d0cfa28fa39aee438db578db938bf2ed394d547455c343266a9a9a56577515272be87550ab95f432aee36d866a4ea1b6d5369d3c6da46a1a5f31) (k 8 17 0x515154284db04d331cdb4983731c8d34d42e117e5d96555ca16da9236d62525454d5c2cd0b71b6c134cbfb2915b9a932715715655cab4db8cabccd235fc91afebb15edb5b923136709764c956e315771a66db60850926db1b638d3f5fd6ebb29b470af6d9c642b94991c21caaf285b6ada182ad833f0db60d3d4327ca711ea7a7e4593f23db6b314f27d365ed9a6dadc10a50deccd25cdb5b89f4fd66d1060a6e9e53836d4f4f5b97b4fb4c0ef4faba8623d4249aec708b18c2ca8a572a6c6b14a4daad0a176bd9c7572f65dd0d26141aba7e55d3f49a6c77b989ba4afc5996e67c9b50d76126bb2aca1a6d7eaf7988f29caf2ec62d4f29b73b1b8d531e65d9424295ea4d0e5f31)))) (br 112 (k 8 17 0x1639d62457aca28e5a94e51ca976a9f2b256d4af2a1c8eae53d23282a7d0e76c11b6918c1a1a1491a3c27671d0e6e91973155abb52c195dac1daa12bcb12d4ba284e2256c72d50a2a695d5caaa9ea1a573b2bd832f1de93877cbe62b725e918a92c476ad653a9e428bf3b49f9d95e1c56ac134ca195bcc38d23638e33cd3e1433f3cd66163372bab3a7f3b277236d9de2a5992769ba9e2d48d609e75d0a12c4c1c0ae6abd442d70aaed165725) (br 121 (k 7 17 0xe36dcc55550d4f27ca1abc6596a5f8b4aae58d3ca31b64fad4b329ec12fca79666797f59579a51825691a5899e5fabe8a152cb27cdb33cbf2ccbb9512b6ba6097e2ff0eaf98cac28ca92bcb109d2a6aea2b2c1523a962cb2bf122ea4a56ad458afcd313ea794ec195b5c15d67abcd395a4a304d36bc8c2cc9f36cb735cd333e6327) (k 8 18 0x14725d4ba7d0d9697a4b2b0b19597656b6ca1a9e4d4a925e2b9624fa6c870d12d499a1899978d392b3e573b05f96acb34c304adaba4aa19a997b6c2929b6dac67737136599a6264ad32d2515d57cbdb6196af1534be9e5ab474312fd892fcaabadb9582bcef97b6c9dc953e26c7795d29e56db4948755cc49d989675434bc65c9656286b6cdc979354be8650e4b3b14697a86568a93be4a53cadb6d70d335e86678cf5893e558db3bcb197c9ca095a5893752468a8343608a1ced7758c9da8a28d9ebbb5e4b231433bdb691838e86db5ae4eb7143988a8aaf2f0c797a9e6797f3b95897a833b53e6e9189d952a1ab4a31465596a508ab36d5a92b2c34ccb95a7f2f6b94349435db6599773713b92c8d5e0dba1cc64eed))))))))))
private theorem closedC5 : ClosedState 0 238 (0x10000001004000000000000000000000000000, 0x41b9c4109400400000000000000000000000) :=
  (br 125 closedC5_1 (br 124 closedC5_2 closedC5_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,false),(133,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,true),(121,false),(141,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,true),(121,false),(141,false),(101,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,false),(135,true),(118,false),(121,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,false),(131,false),(135,false),(132,false)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1.result
