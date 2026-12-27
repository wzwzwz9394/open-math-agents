import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x400101004400000000000000000000000000, 0xc4408000000000000000000000000000) :=
(br 143
(br 154
(br 140 (k 5 9 0x17eb6d5cc0d64296166b99336d5981cfc56d6757eeac2b023cd432dd03acd1533) (br 116 (k 6 14 0x145099d496f756d59d5b4a7a76a1a7e3ee8a99dc499a868a94f6f5154ceb3a116ec9afb9928aaca2a93e448a94f264fb456b38927e93a6635cdb2bcf3a2d042d7759fa824fedabea2b31) (k 8 20 0x12b14355f02aa975a0957556e3931225adf495ae65fd443b9a28590b4c9814fca2b03575fd2fb38698a460a65421825a86d2d4d1cedacc8cbcccd5d75a896f5904da0aa221699284a2932b6d9cceb5abad46b23910e50ace5b99d5b43696aa2e45814c924489a26092a5b94264585605315b57d5448592f55d75a892fb3943594c8d1304a10bad44a159eb25668253d915056d5f662991cee485957455455fc7dcbece53d425b9a459afa5faa20fa4cd3c5d9625bbed331225796ed1ac9e53b14a999a2545155d4f71e4af34c8aa661ae6d6f4b525fada8e653209a5ea649245468963454ccd3a91f681a2a1a6518af2ac922acb32fc322ccc260923751ee3597e0d14a4889428cf72feebd52b25face7b9b47bc5533890c73050e5d4fa0aa3eb0431d0e950b72aa84504fb5d99e5596e5f8b751a94a094291c48f289)))
(br 152 (k 6 12 0xb742c3f8a9a2e7d2bc9da45a62d73f52e1699095a2fad25532491a45ba165d56d6557d4ce82e929729) (br 162 (k 8 17 0x1196752942541232cea837d232c0d44448d2948a9acedb31dd2426324bd43684a8b52d0c644ca3379256c8ba5023a5291884252a8cd5d434bc9fba52b2291921244a5674a32812c9792f2beaa28ca54dbc12566d8d31267d9b7937988ccfd5f49d2bab8c1abe79a9489244a1264ad282c8ab2bc9098ca54311624896e609421c5194a966ea2dd2b97e148194f1ad732b52ba19575d55f50d6e13281c244cabcd29f5a60b7556529fa6f573a47999f4327f75859432eaa1aaa50ef309566a3710acd0c51e566da67191572781a2612b40d0e52c655f2449dd0d27798b749df6d1) (br 160 (k 7 14 0x4ac755f5672dc48e145fa54d11513f8f335cf73ee4e3cd1744cd7a185e94e599627d2bc3aafa9da45a6992a255da612a5fc0cd73de4e5b8db45efe5446b9f7272ded6a1c24a19515b52750c56adf12544b71f72750e128924ea5ca434e66a58d39fa4ee9) (br 148 (k 4 6 0xc6aab4b33b3f49c3de7eb1a776d) (br 170 (k 7 13 0x137063dd69f3f4bd3328699e04545579fa8656666978b5a6697d647226697d6571544f3990d12667e97a7634e66266a22ff3f4ceb3790819e636aaf3f50d374ed338926e49d37ab885d3cd1a1868cdeeb091822649ddc4b8e64b8e449dd46122e2a3cfd3b1ee93cdf1289) (br 182 (k 6 11 0x1033cc79ccd2349c9fcad4b51d4312759cbad444c94e5aa84b79f92ba394f5cc84cae8657c89dace93cdc527ea9e754399d653b) (br 184 (k 7 16 0x50ca7ad6a9a87331ef3734ac2987bacfc69a164ed3f50ef2c485bcbd434cd3fac8950a4092944a90a529e41b5024a90a5e96ad49045297a5112a4297a5298469a16990fe5ba163cb46122864ee16d4c24a1e25124cd3b2669fc0c21c7d9fa969dc2e3351) (k 8 19 0xa535e324493b57c9da878d6557d84a04608725eb32294bd304528c2518c913b93aa50d995af1a25f8d8c98dc093fbca2a6b47925f9110ac6a54d1ca903bea646967e9da862869d9f79d297a944e240873687a99a881b76a993a4790c73216f992c8db0d650d2ec4a6ebd17a35a3259c68a5e35a9645990431dea24ff324ad67c6ed502635991b44ad67c6a7e36ed52a2d679cfd534bd4b50ca5e35a229799605513028526ea9e375a3333f4bc95d0d370d1a1a6f8dd29438a9433539928654e66a5b44a8b7a68b3295be854eaebfad679cfcb19b69fa97372569bd1cb5abe35de7331335ba6ea3a96b1a332fc2d64a1899287095e5194a93fe08621e6815e4799f6992869fe25a250d275e4a1a5e68c257a29ed34648ccbd4710334cd754d0ba3c9ca9a4e9197d286574330aa7ad649f0ea58db8ccfc689f66dcdeb375)))))))))
(br 107
(k 8 17 0xbb9a98e90c8d3318ecb1363fa6adb17e304cb2acbf2d45796b3554d3e30cb59085aa6a9fa43275984ee6645b04bf6dbcc53c634f45099657adc3ca13516d89ed0e431b1b69098e58490cf68631cdb8cc4c26c9f6094a53956589965b89526d5732d8e24ea1a6e9d8d3895666afb1363b96a50c5f96af323313579022d4799b689abee611545b051b3a4792bcb4a32bb9dc5c4fc9bafaa256489a18caad4c353e3216d54c69af9fc388b659a9a9b1e74314a609856b6b29ea8b199994d4f4a8d06461625d96a810c445164bcad22bcb558633712f2a1a567627acc9625f8b1598e2811145a963ad08b8516a589b42d8e2425669593893b12a19a4ac9e64210e598e23042569445afab5cca6427e8b286b2591415b45ad55430da5ad871258a24408d24488b4fcaf4c98258c666b03)
(br 129
(br 87 (k 8 24 0x1c8e34160493a976130f355443896a1c475488ca4285f966918de2ce8f2728e9f86f93d0c59a873527ed32c82f4d16664e285a65914891344c12c4a11432cb5a26d7a0cca1544b39a83d305a2991cd640eb4a9aaa224451e4e49e8669a6a59acf249097a4a83fa8659255354c9245d682c0ac2a889fb4497b0ca1a7f412874facee4d2aea42845d3c992265f966c30550f545489824ab46b27924e4858d5bd4b4fe9e484c759f0e1ad73b59a4638fe5a9672ceb2248d3a905197f27142f71439aa9b174fd33891a6286a8cbd234fcf250c7f26cd348d337906b1bd47939a6116b3d3c9da7e97c5cd2a8da43f8bf282cb9388f5e5552cd361b6cba192769c2450cb332d9e5f8cf9f94750d6118eb4d45459385997f3549e2f19) (br 123 (k 8 17 0x294bf304bd09722d964cd3d5fa262f4bfa89fc97834da5595e47da7a79103095d946799562c484af5b63ccab36d9645d5f5fa6c1f6a3d665690a7626521c493bbc89f9a6d24ad178487d2857923e46d317a5595a588b528cb12b47b51cacad6a3aad96212cb679091e4995646926ca55fc9c5fa9e958fa26cbf0be45aa2fb0bea8a3c3ee9e3bada95a7aa1256b6ac39d1825096b55ac8a51f51229e959f650a245fa9eb0a671335) (br 103 (k 8 21 0x1463cd3c2d56665c9c2d632b4cec0d3c1aa7473785aa64792241529f199a8ba2d526870b14cad24486b25e323c853cde49a65691631922479438dc4cad22c6323c9120e23f9a2995a422d6b1916242942792250e4b0c2389123c9042c48924e323c9544c8f22d50e5f1425890e69132b4a323c91225f59132448f28ccd45d24d0e730b528cd34c859946991d4d15e8591e48950b0c61459665714c9a2146991a57b093022f4d11a6459479f96469a7e39ac8594fcbb24af22d4a3c48689f650d64d256579284f24bc7d94269b49694492742cd384a4428c87256bf4bda21e5194a87fb89810fa991e43cd6450e9f199aa42a5) (k 8 17 0x166a7bcc26b2f52df65991989b0c4fa6a93a42d31434d9f6db1865d94f59d433edb68f2768c9a6a2a82909894666a23d6716445eb6b9a7a95acef312ebbaf2b3b2c4c9168bb4e7e4d429535566aabc90b1fd19b3cfe9e51887122ab145ada329ea9e2949728ece146992948dad44d2f6aa59b0c58b4e4e1a5531875115145d1e35a6c53cac96b5561c9caa9133597afc8c96f859a63f88fbf8c321d63af9194f8fb59c7db16bfacead9666f0f2849fc21df659ace65a3cc792b43a429f1564393ebf50e4e14690b0c90c8c425513fa6a8c8a12b4ab69d1cbba790b465432333517f274862e32ca7a8a89ac29eaaa9b29eb399695d4454ca3ac9121e6f25155184d0c65a87270d244cd65ec7))))
(br 87 (k 8 18 0x242bdae253e7ec72fca394f55d4163a2a31cd19f97e4665e34cb74dd438d92f4651b42646db09f5b91329c5ba32a1a6a23d6744d43bd8c42fc974aca12aea726da6236b7465864fc8cd1626a1d3ca2835a549769a6a11f135b936736dc5d2733c2266598e6da2f7b17b6d4d88b93e5ec4d2f17b1b48cc736ccb5b92ba892132d23938db32c6926479196e99abdc12a459969dd3e568da42137352f53f4849514edb978b32542c65691af42f5865ac84b0a822c8d22cc9525d323ccd64e2d5134d4909b72f5f84a93f35484db7b8b31766f262a5a837d2868cb6c93a32a50bf74b323c9768ccd62ef3) (br 123 (br 101 (k 7 16 0x49cd357d511e699a5e89cfc5baa24bd472dd6b9fe64ada5e49cb7546a78f22644c91a9e14544d33e9225b8932dd6b4ddec44d377116f671362fccf938bf2f5a72b13d0aa4bd657a3485f94e55a67122f5d244cd4508b11c48516291122a1624d217a2cad4ad2c4779485b956a12149174c841a6a8a6aab26e6626d6e7d85bcce5e26e56c712b5e94e5895ac496ea89594ee6adb) (br 94 (k 8 21 0x51cb717569ada33e4e5b8b71ed5429d02a396f4d1e699cf447942136abae629d3ca5a4efb18e5b97f3329c5229cbab4a8aa84fa22d6412e509f445acee4142292da9a9f6b3a92aa2de9a16e55d3d87226fb29eb38929a2fcdb31c589560a44550b4cb7ac8a72ff32595e421da693871254ad1a4b10523a96aa14d85598e67a6d273eca427c931429b1ac4fc4c8f698cf5194e34cfb44d8e1226b1a48f59d7e9912b44d8e0693e95a4ed029b156712dd76e90db22f6d57d3662c4a6566dbed792fc8f69a4e11e5694f4f59cbf5b8bf17e5d69e81186a309) (k 8 19 0x1b7711645b9626796b21254aaab335067b4c67a6e56909b634c9b2dcad2c4cf2d543732b23c9d23cd1733cbf36d362fcc736cfe2a2bb304b509f5d96acf36ce209b538fac112aa3902b11d260a52bb2b5a65b86dada9b5453516256b4cb7188ac8f274933351fc1e49948a12438fad32dc7e2c4993049a4d47117e9b0fb24cbe48d33be8b12b4eaa8b4cb72d8952645d982b11625da94b7348898fa4db04a52b469946b733cb118eb5508db1c45f94650b4ccf0c7539b626d42c114ab7242b542d5c2a2bb2fd6d1315d95a6097ed349e562d6a3902d35b4408b2d692ab7103278b84aa6c4daddb622d174ccb5908991a43cca55f96e5dba66b3b))) (br 121 (k 8 14 0x48d1b1a68d9172b1665ea562ce3659e462ae9996b9321669a6b3b1135159d7f3f1a24a8b528d662471b5e8932433b2f57e27f2b3ecbf4fcdc659765893b24c85284a34a9514648ccd49bc8d7a1fc5ed44348f2449d335266a5c657f2f11b34cbf9b99626aa8a32bf97a9c5289f2846093ebd618912146758d5110c2aaa233a5c8b658cb4d4c369921344952c461d4f5046fac8e9918a7164e99aaf45aacd9f2714e6d9a6589825987d925675d89729c993a5195e8d3232bd428c32acad2f4b117a4494a5696253b6cb32d54317) (br 125 (k 8 18 0x34aecd30bd5d996d12ccab97a2f6662669728e5edb4d453ca3ac4e9136a196f2f5c5675e8bd4a93e34cbb5991b22d4b17a65aeda20952ceae6597abb2765eb4e6acf0912d48b34cb79aa572714534eae14ed3a58c32f6361dca12f4b53044fb4e4e22abd5dc5c9e93db8a6a4a834d9ea7cdd2751c14a451670a4cee23a66a4aa843a8a22d59e8b8c450a4644d6a69a8e4d56793a2e3f15a529825c535509349391e8bafe6796c5b9825d9a6ae0b73070acc92b57428a3d7c29ef69aa3c9a9329f26ecf26a95c9c27e968ac5ca3ab699aae2b97667d3d7a59d3521c4f8e99ac9d96c7) (br 137 (k 7 12 0x2667e5fb1c979222ec918b8284775b9268593757099a6dd294a32bd13f22d4256a5ecb63b6c4ac4ed333f5f8a795aa12546197a5b9769f0b33b89a264d24297abf8b861c853f45c3492125543572524ca32bd10b9fb2d8ed3) (k 8 18 0x69aa2bf1095b9232f029d7a958a7598a368b2c65b0e4e4fc9313512269cfd475e88da449928cbb68b2d7e17b3713fabcacbf1a68485a932339a684a1c34a53210ad59ed6a6afe7e1122fd329113287a3b2d8e12a0d346d864dcdd4f3b90b575cc528b33456e9acec21291265a2cb2122d473215095b9374fda948ce94666abd67861d5d732f45e996bf15b9fa565f90965853cfd6fab8bdd5cbd2fe6ec76dc2c958a1538a7af57e25cbf46cb734c2128ca04952b4b14b8b7698b160922bd17a2f5824894a8529e50e5e53d43478d30969b465355fcec2dcc32cd2e3f8c34794e429164a58960922a16d84ad432feae0d284a328130495a84915eb6d8e27e958a534d352de76b99dc2de76692145a96e5992a63a845baf59f17)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10000101006000000000000000000000000000, 0x4004000c4408400000000000000000000000000) :=
(br 162
(br 82 (k 8 18 0x2432f1866797ee92762932f1a2f315ead8b8ad2c4b3334cf3463e47cc735e2630cbb848ad3a4ab43068986ad264f38ba12899394bce987a6c798b2b028530cb1186a11f66babd498b8832ad394ec539a255bcd172fcfb8f9d64bd173ad1f8484092ac29a32f484d717663a671718f1f8984cd5da53a54d22f3929a9cdb61eb708597885d88b7a1a9a0fe695054d17e33ce3638f6a1a572f4c94625e58c5c5f9771f485e6a916e2dd0a518b729cbf2cc6165ec34c8bb11f6399a5d97f2f5688528c5fa64394fb28e5eadb5890953571529330a60642a14b69a2dc85264a30e58ba3eada189994ebb2ccc32fdd30b14e15f1742d13568cd42946264bb2b485798af4b69b19) (br 88 (k 7 14 0xa487724ce52859a6b850cca3ed344ad9495e555f173ac30d6e5f957284ca9caaf8b8a90ca4aadd436bc4c59a4269455a19132bda63356e15e75a642eacac154c7c334cb176bf979575262e8f99f0b0b3748555b84a99ab7d28619165512ba54d8aba5ea6add52196c3336170f15a1a6c15f5650954cf14351759d2b5e6305c5674ad20549a18c299aaf4b69b19) (br 52 (k 8 16 0xb6b7053a5e2eadd0a0cf42afab7a1829e125793685658af26d1945d130bb9d79aa4890af3ad52728af0fa57936a96583ad52bea16b730e8612a7290b50f622ffb2a99791744de6990cea5f657156e79a32cd16e3d9964ca847b90f47d1345cc329272a1e6394f8fc2eae15f87a268fa2f57bf91726c5d89b5fc2c42add5f9791f23e97adcaf3dc8ba177da18a1c4de6c112f26cb732d4260ce42e90a618da3c8fa08a5d1f5424a932e9) (br 46 (k 6 13 0x895b966550d44516e72879b2c5b946a14b69a1a713424eb42aa495136ad334599194a88a7285b0d63e936cb0d6850ca4d33c9db8c6098e935494226d5a99) (br 40 (k 5 8 0x29a390759a4b5864dab4a69955f472d358208aaf26d5a99) (br 34 (k 6 12 0x65214d1334953cc1c9a634d8666ab46b95ae91a221ecb534ad2f72f22ef3549134252f54cc3a1889a1242abc9fbacc3698b329cbf30cad858cb2b63299) (br 28 (k 6 12 0x2142d10aa9334d108baba729a2cda6ab4182152b42d134ca368549834d42a6426cc3569a23dd9a449422a4d3344c3152c1182854c85c43d0344d0d50244ab46d305cb65) (k 8 24 0x2a4a1334e916e1f582bf885aa65e79a3274a6432d5266909335422156d16f7f2a51919a61d0c669872f569d22a4cf15249074a1032d103a50ae28920429065549425912a610c22c8ca350790644919552618f45493460a3230cca6d13657986ad1d6578c8902a9286128504487519569522c8da84b9533650129947d2b43510a3e93442925522c91968842aa489a12a122661ab41955a44b347d408074655695284a64cd728852ad3425ea08b230a652a668352055a268ab7d065aa54d428da728ca6899a10e8cadca72fd2a2156d464a9569d2344a12b4a912a3515e85394ae9cb0915ab6cc43450a569cb4d4c8a90614ca544d156fa21049aa4d12b424d522c9a3954c8ad6959d195609a224caf548810d46d0ea322329f165654bd41bea652a0fa3698156a64cd728aa2d))))))))
(br 170
(br 133
(k 7 13 0x54c87a6299d3ccf4dd2d47ca79138fa6e67d0c2cac3b1a9e292c3ac885668eb5a55789a632f0bbc6b4a4e91f19f57848856694f2fc71cbd8647d4375c6c5654f267094c61e5389d44c855f8cd639138f90967b2ca5932177492f54a43d2f759172fd8622e9bcce26e9)
(br 105 (k 7 15 0x8495e9899a4d96615e6199b1b58d4ba785ba673930499ba62629f69a19f71726246e12799f69db3c8b9e690cdc15e66d1ccf162a78d9464ed594c454c24cd5b8eb19a75c6d8229f1b3ad5b272a7c4eae5ccaf5b5594ed133ac9dab2d1a1866d3d594ed3115eeb79c7c8b9f698a769b8734ed318fa42f7) (br 91 (br 74 (k 7 13 0x21ed723f3b21c9b44c99a1eeb21e46d173ed0f6b90f47e7618e43a2c998988b264a775a9422f1b714e26095d4c90f44dd21331bc4cc42249b1d53d346721a9825945142b3487a3e9cd64a1aa62871f2852d3d94e0e247cf74ef1269147c49eeae175654e543a0899d5d3f09) (br 114 (k 7 14 0xe94eb4a2bd8b528a9304aad711743d4ac30a6d3cf24093a42982cd14a21461a961e719ee7d99a8fcec525172bd1f529951359d624a53a54d4e8a56698211b54a94af5ecc43a4853052f5356987a7290d643ed968fb3aa691f2bd4a33ccb428389021adf4cee5485534a54e99a15ea521461a753309) (br 42 (k 8 19 0x2d6956d3a5890d4c486b7d11274d34511d24e4e9508f227502449d48522e84974204d23a8421ab34d12923c942428621c8a22e89f5f49b175a2c10284d30917c8722444b5ceb2e8d72148727a429a53aa90c1348ea2e85369e6f136c345c8b504a7668c13a539de8eb102cd276da48539acac4549a2508d1484e21a271c48812c654ab29da12d133cc7428a96154918721a69790e2d19c88b9f70f44d39485d2a51414be2629676759335055d98829346b2bd) (k 8 17 0x13bb1345212421cd6589425d51025369331139aca6284e94248a74c8d126612304bd1e449266635d23e90a125ecb4a6b129c831609a23c9024eb34174d11882a1c5894e44d2665a17589534994844257e719a32d548424f34d62454a64908f33922e9ca42e91329ccb47a25a54862909c490ba440a65394e879292849a290974688f33966a94304d18499a988e95050919a4bb458512dd89a3211322663e57aa54a251421335d2f662486b2304d1848b1304d1668a928479077a4a4268952485425ed3484986689c497a826181aac84a25ea93c93a9907a1293ae9528d444cd2439363cce344ca752899c4eb24bd3955c52c6c97a8e9bc4d1f9d89929dd6142cf0eb4cd524b93abf3045286954b461222414a121c89bb454f34902204f2a51a2a4b059a85)))) (br 161 (k 7 17 0xf352c5c8bb5c35e2f8b0a58bb0c8bb34798b99a34b5ed633dd214ce2f590e98bdb4eb4ec2f690d3d5e33d9a619d62a666a434f5cd3d6b8d73362f1b22e659f6a99d645e369dc2417157a9509182cda794f7599d2154b485396eeb2264c119a85106da9d88499b4f5653bcb8a9c24a7b34eb13952db53b4488bc24cd3ac75d649cceda31f12f45e9e6ba7b13) (br 84 (k 8 21 0x133264879ee99a2f955b40d48566cd2b2a7a4ac242655e899d65a52d5293b5061253ce39894733c9729cf745ef64ecd744c45ef7091c69ecc78255d7b47ca735d17d9832a98e24d240914a52f5ad2936514ab1d28af4c5093acd7cb899a7690a94eb44c5daa660c26be1543d9c4539ee57966679a28514a9904b5797e4b9ee6bb06db1b1093acd78da8c2ed1733cf735e3635cc151d342126bc6d9d136c134932204fa5e8c71a44da26b12f4aa44c44cd22aabc539330942b2c4c4eb17ed78d9f699a6e2673135e2e89a42f30eb44d1e31d3298875c6c75c3d2d21ea09a27da9429f698da1ea5cc7132f) (k 7 15 0x11b3a54b4f23653dd266c4c2ed5330e3647d965344f55d830908bdee3684aae998c13a6bb3123e84a263ee6690d6433672978cb2a76f5753955c55d396093b749977b879e64dd5f9093731c7498279c5d2f89889b2e122aea694674a5f0f3cc749e697c5d09cb86094acaa630f2971722f09c4a6c9c98243dd2424eb3350a2631b22e879f667ba54a21f3344c749e71721f3b14679a95376d))))))
(br 114
(br 150
(k 6 15 0x8c829d335babe8c9a71b48ce366d3c2dd0b3ee5e91b029bb0c32ac099a52adc2647d2969f43466367db5c3dd2f8da427dcec14a669f7654e54d9797e465ae4e63f13)
(br 158
(k 7 14 0x44cd72324655e18297c3c8793b814ed8643d1b1d381465ae4e626690c321f1335f022c4a92b77a5509b3ed5d87a3285d646194ea093a56889305392b562254ad40b345497a3ecc387a4689cc45ba1e5d97e6b95d594be85bb2c934c97443eca851034d54a7221e89a046121e60552852168da2687a65395e99b09)
(br 166
(k 8 14 0x6045895a2f499c0b0c2ac4c2c49d2a499c0b5c54857d3d862bc936b89b2a54342e26a516532cafa1a92899ae1af572bccb5269ecd21e91a26909ad15c89a7c2657aa492665b0d364bc5255b58903215b92144e8618666c5d1369957214cb5251385d642af17998a519a75304bd8da961c4a533452a04ad2f4c114a99aa61f310c3388cb10f2fd9649a7454a1489408225869d4c8932b2af2154a2259a1864da04409646516e752942e984b3a86a7a657b09)
(br 190 (k 6 11 0xa5aaf4f59c5ee9689a3743286acce46b9398499b41157b3ab73b296c5af6acd2419acbc485eb5aacb2d325655a6094f4eccd232d70796b53238c25138d85e9a47d565d244d09312cd566735d) (br 194 (k 5 11 0x1132271b4246bba484ce429f1b655866bb02ac8d8d04cb56e1289a7365) (br 198 (k 7 12 0xb1334ad0e93490228b12569329d1869da26aca6284af5ad18229ecb4ca16569a68c9198d91430cd7216cd15a69cc5138d8a7cc549878c335c619526ba76a533559a59411432548da86a538cc5916761365) (br 202 (k 6 12 0x13f14987cbc5ecc387a2e89a1669d5c5b997092629fa82a4c6c5ed895b8fe85a36e90cb4c8548f2c4b5acb388b15698214f5ba1667552711863ea64ad23285b063621eb742dd35d) (br 206 (k 6 11 0x1815653142489a369c9d442dd3ad0fb10f619f6a59d99a34d0b466b243c46d2f8b94f3f6f47d9d26698254e943ad766250ca1a96cc974952649ca86a514acd296a1a724caf61365) (br 210 (k 6 12 0xabe244c636c12ae99212acce45ea62e90b5d3d498794f19a89af661a2f4319a98d263643cc0b5ca55657b23f3b14a60cc460b367e117428e24cd0d312873b849095667365) (br 214 (k 5 9 0x1890a934e6295a3289c6c84ab33926256469425311c931424e24252f54a3365) (k 8 19 0xa9274d2425594ca168cb2c4cc6ce94e46596e44d1f2dd0b74a3616eaca66129caf43129d254e258932608c12745e9c4998d84d1a9c49a509566727518643cc35294330f0257d1923674b16b4a94466869be05ae0755bac4a51128514f4089358ab4c4872c1189ccabb8b15ac49838135d9a1695298666c6cfb1a957d7b524d2548b4add7b2a54a66c3cc0c66760b74bcc4b52b7b04e96f5819fc5d23077ab94334d46bdb7ab4c6c5256e645362938957cabded530f15a74d76625a439466b24dd4389979334792248da8697aa465a5e1d14354e45a905f9c68f26c856d4d24a8ab946a91524d21429334952950224e245f976e6b72cc88255d0f255bd6d4d2276a1add2f1771b2154a7104adc762acb021b4752571229eadd5d1b362549474327f2f52d99c88bdd4a6612287174ed131a4bc97b095667365)))))))))))
(br 82
(br 178 (k 8 15 0x2bc388f2a9285492f45e84a68b0a3c90952d5258e938d04c984a15eb0a2bd52a48f48c90f75a26344bd1747984a141e48b4294242489205a221f1ba4b342a50bb38d74246bc4cfe42d3747cd751884af497a739915a91a72952a58e758854e484a8cc73af0a46489a776729d433eca0a86a9a971f33c89b02b1a77373def646d2f28679a37b111b07a128f634a54812a53242e247ba3eadb891f15b0b9fcb559) (br 182 (k 7 14 0x10b814e454a42509393a431cfeceab66ba327bcd99b4f8b728c993a58643d3f85e94216b7214a33cce9a49a254835cfb5bd24a344d2b3cce9908af286d39510b429329c8ad4e70a23663a147128c99674ad13fce9321c499c495a228f64fb3658bcf2b2d) (br 190 (k 6 14 0x2deaec0f04932bd210aa90d24a929250c2d19152e0a32989333cca7a631b3a6925651333643a502aaf4a934521d299bb50aa5089c95a555e874e96922a50b5253b85) (br 194 (k 7 15 0xafaa71353d091d6b19866bd245bce48d91b4c93f275d2272c7274a34d92d22f4929e6b9d630f02acab689c8496a92d12a64265ea0af56e42428d7f33d1f4f35d5258d592749bbad2d4251385913566334d) (br 166 (k 8 17 0x50e35b12372d16e5e65ad1114606368b93f6052dc4d2455d595ae921f749bdb8289a572115e4250a498eb42531bdaa44c489a48eb689530b25ae4ab2b4c6484a629688ba12af24d2d5491356591734c0f051931ac0b138f2172b4fd7a27eaf55c4caf52d688859d34f44d5990885a32adabf4f5ac85d8cb1b13312c698ab6b5e559d16e54a16429d38110b4672ace8e9c0d6693a5131abb02606be292d0d3d3144ede4c54f50d5fc690953ed2143574fc84cb51915e96aa4849d6d1262bc91b4fd2db3d2521caf5429eacd2531c68853a4a92f521c08acb03434852b4dd4f64519b4896b444522f49484bdaa44c6923ada290c2c96c672bc51a285b4a228b69095248526226b746458a82a929e54a56a1c855e2b2caa87215096344d095657bb5) (k 5 9 0x11347c8995b7962489aa50b46c3350aceb02b18c326d0b56d244c97acc9a339))))))
(br 74
(br 150 (k 8 18 0x44cf346d1f59c8fa16569e63ced68ca3646c9b74d7455d1baeb22c6cf446eba74e046b99b791196047d759361a49b4659a6bd244f5192264d9a285a33a91d3813482845ea0471bc8bdc8e244ca72509a21d2a6126249c9a59b652bab88b2c4cd72ca9ea72eb5242672b713495d5e4284a950f1250d3d2a5829cd96122059bd516b46ce9aeaf229cc8b026931260a72bdaba1895baf4d14e43a54c242b502cdb2ed462563334d7a4b22c6b02bcae29e8d4b229ca7eb8b026931260a7309182cdb2e9423eeb23f1335cd24651bc09655c469ce61385) (k 8 19 0xb59e7595048da1f712a6a0a163c8a9a82859a445144758d8712123a962b7c4946216a12c4a9093549a31b4c91b26caf236992c55a1d50b2171b236b1608eb34d7b4cc8dc8c69c5d1326c3493289aa51979885c3d1b74d74266368791b66d4142ebb7d15dca995b1874baf024e6b24d8acce62657d896b9414f42a6d326ebb394be121739cd75492bb592bb95bee142a5325ed829ca92264a12c4693687a3029c9a5591a55e9830942869304ad4e59a28ce93cc33672569d2264812f469389393a44c8d271d991335ceb337823cc9fa62e94e74ab70c09a434902cd4256f89182568eb44ccd8da7274d7c8d9d64d91f46d81898eb26d139899a46e12d30718d99a5698274c2c579e61c49922698bccd22361a9a562a9466bb65))
(br 62 (k 0 0 0x0) (br 66 (k 8 15 0x54e92b88b8bae7a20e544f4415a72b6327abcad31325a89853cf5d781564237695067b090bd2655eac93675a136d302b6890c4d0bac8bd5b581265d611e7d8cf50d3d6d45c439464e61f6712f5bace8bc4d5b84d34226bd579d643d2d29e9eabc9ebac5e9124b55313348eb4e513ac897a8665a72bd1a6a12aea93044bd4346ca1ce57a4bd4346d5234d422bcbf3dd833d848348733d284408395b67aad668bd20416e658d68daa44918420952c15e979655b1041d8e25a55a475b44a1408a1aa425e7ac2e053917a509522ee2533090ad40b369b65) (br 34 (k 7 15 0xc119660a655240871305393a57a56860b4d19182a9105635d2622a4609d2569033156509ae8f4589b44c982408822a48134860aa479206132d16240b341829c9d2a1344812c543162cd3f8a1344bd50ce245d135650915a3c902cd698a129cad14ecd85a3275) (br 26 (k 7 13 0x538e2bd3047904c98269206123054d265ae535d6a9054d74d220adaa6ac498ab4568a1304bd2266bac4d222759168822ae79a375dca85e95a85d76620dac4a84d126612a6830612a120427b0950af4412b65a75) (br 18 (k 7 16 0x69565a2991e466532a48da4c589426ba0f6afa68baa92b4cd03a4623c932549a441aea9a1b59ab10579d64b982694c5094c86d1094c95b5d53552bd1a25e9125687a142989a2518da991c498ab498a131b1a668bcc284d184ce6ba2ba6097b3115d50983093469a18150962690c334caf3054309968ad2ba188da2cac59a75) (br 10 (k 7 13 0x334a93a4890d1ae8da96a645d0c1126d6d755240a7a4499a69054d74549032d34ab2208368b2892059ab109c862a106268a324cb044cac4adaea9a1826906531424da0c134ac509204ad968d1304c4ac59a75) (k 8 16 0x2a4e94e4ad27e87ac42b55244902589b498e949cb344f4c11d63066284a65895495a4c4ac9d29919684aa57a264ad3a5022b4e90d323679aa4bd4c98220499748d2b4d5f62672691049c9824095acd58d74848aea12bd69662b68812b45d344893059b4d030d32589029c8b6da17a68924c11e471204abaa4d2344a6aa4c184840ab4c166cb42ad82509625e95a9c8a12f4b162485b04ad2ae3c982cb099348ad42e623058984c6c589a25095a20a62f32269da1220ab339ae9490746d20436902990315246d34ab2b116284902bd1e82b4c12f441989635da681b595165425897a693120f4311b5423c86d4c983099683045d4e571188da2cac4248ba8111722d0236887984c168ab59a75))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x101006000400000000000000000000000, 0x4104000c4408400000000000000000000000000) :=
(br 157
(br 138 (k 7 14 0xb715e3453326ec387a3e759c61374134495c25ee554b75ee2f2f132468e22a50a3dd17609464bd5a2fd96182accc4695a4a94256f572464be2e8f8a4ef559604a0c25ee3dcd338cfb2bd3167d0c429174cc7d548a9c48af4cceb30e920fa9888d48e25321dc1ad52bf3453d84861d252d4f57d8cc6c2dd5e47d475f8af26d9e10da0abd1f2fd33978a926ca0a45eef3) (br 114 (k 7 14 0x46cc127a4da428cc3c2d922908fa15331425214661e8f89ea5aad97abc2629ea430f74a3626d96cf152699192a55a4d9962a49b74afc8fa468b9f62a8bea6a7a10687a14a32ec9722d4a1f687a9a9ec250e2330f3ec46aaab2a83174d90f2b55eb715a4850f4d94af7) (br 170 (k 7 21 0x1692bea1ac24c94ab68b6c6d2f4c6ca2896257d31d08911552f29436cc7133922e4e63e69a8759272b2d4571139636634d22e8fd249796e749392a4aed24e98d9172de261b5333ae3f410e98da662dd4397939565498fc3489cf48d9d29c939a68bf2de272d) (br 82 (k 7 14 0x2128c897aa7194845493341429862f2994271a2a253e332f2728ceb442499979f789286c3d2d341569a8cb7a025978fbc4d34550aac31a74b7d14130e9ac68c3d2db474a92d28084614c922389528513158612b4a929ce369b651514e65e584d2619090b6a928c910cf48947193aeca22690a46a91526917b28ecb194272b2d) (br 178 (k 8 17 0x14d6f48da1287a261250f8b9098fd7457a126190d426ae55cb12b4411c492519d72d2629ca32969b42b339213314f6ba3a5199692d369d44f53963582688af3049743ceb28d323696256834a3c6d20d52142a32bcad2c4a68ba913a89419e990e2a92c48d5790f2fd867587595ea98486d1319ca7a84d74aed350d12256cb4ea35071104b11a4a915309aeb4a15ea9124b12b4713ae5a368b1284ea450a8d271a0698492250eb339069b493651a1248d0420445104313051a2864dba443c6b04d5e2d9469938834cc251982991d481a8cc6ba8c8995767a4e4e91237b97f094665a9516352d5150489a2e9c939506468cd3489a332d4f612b693d4e6b21178c93726536389532f0f7699363883dc666b24d53412324d9095495c8ca3e86a352246d1348d192268ccb496ab2a4c34d285) (k 5 10 0xa4932849d3412833110f48eb2a0cf48c932506bb7d149c6c348c9d32d))))))
(br 121
(k 8 14 0x9522e5b99e4aa5b5519e97c543484cd524dafe2a2fd2a91182349635353d29b7542941464bacb53d4a94d4655d082489528ccb53f4f6ca47d17aa8264e996a54254fe2d92f519223ad944bd2a3a94696a3e90d542af655f62e9790da0c5662af27296a32565651d34d4349ca3691a9b2d98a94ab92ea395751e9e7d8a1a33394862e9b859d5d4745d218f89922e4ca6e9b545190dea95f9574845794a5649290c7c4bafd375bc4c55d475f8ee2ccbf11a770ee59854d1d7e7f8fa6e1a2bf4b84551a54c7d4e1418daa6918bb89a43374556eeb)
(br 133
(br 137 (k 6 11 0x4645d9d6295553ee672f484aba1286a3290c5d1f27a99a5a21555295522caa924832aa4b22a4d227a8f12a52adccb3061212d2dcad5290b4d8cb1c2a4b12de5e56996bf) (k 8 21 0x2828ca429704ca5c6d978fe9b91669afc34aaa4ca3290c3c97a1ec712b8ba1f6d08daeb415865e2e64d98f4191941a8a3231ca8a969fb3c97c3c53e83170c397a82a1c6c2965e9fc648da2f33a6a564aeba122399865957d87cbd192824acae7a12363cbd3f246cf196bf4ac659825265ea1c7e5b091093a502608d24895a29c7518e5fb0c8ba7a91a1a96a6c34a46ca25b0912d84d957d2452a23695881a2f7509923ca3baa44489422514231176638f61253c4d97f0954917bc8baaa6922a4250f5d216f095e5492b4e92aa5b4d4354a5d54d1962fd4a22936a90a32dccb54e656902eaa54a61ba42452d6654a99aacc40c32ce6f1b4857e236bf9784d94f232fd21638e94bc74a9cc78f93148d1f16e97c861eeb))
(br 139
(br 137 (k 7 14 0x2b44d9a6a1ce51913946521429392b44c95ee9266ab8f690add4a2eb093a58d4e53727331466ca1a739485cb4d050cd3acb957516ebda87659c898923392dc75a6965536324e4e950db5654cba8669d968290d74a1aae8fa5e122d32dd439c8992a4395363bba66290d5498a56a08b750cd3236725559514b4d4c6670d) (br 132 (k 8 18 0x34cb70bf26c8daa5430f63aadd19a6a9425e9fa8299a4785a6b2a14397a474dbaa149514798ab2a088caf2b0a932f51c42d053f4e46091a2dd43528eb31a6d9410a98d36cabadb450d5f97a3e2fe7246d3f4cd39a685d69e5f9368f05d23552a6942b75b53931a9c85486281b2b02b4aeab68b2288c234ba6628cb9474a721d3315351912b26c8d50ce5ca2a898a33656249f97648d052a15ec114240adceb5d11ba0ab23069315) (k 8 18 0xa90a08e3555345fd951554a868f4e42fc9325f1554ab44696699141486aaae9431f581a6919b2975555152e62868f1dca7a78995697f651ca868e9266aa8ad045491a72aaa3ad36622bae543555282b2a16da2728cd3486d05650d323475b292a535caaaa2b31b18479f7432330348cd3123af915a196e69cc6b2af2728ca420a15b8a1609a423425b2965728811f475a68951d4c1aaba4a68aa8aa5e5955574982a91154e56d12a9a5950d4ccca9998a6ca196e549398c939565493a4baaa595154564d2594af144717491b5e4e953552e5097e65693a5523a52f4d93912e2895e38ba49925eb2aa56f5543662a511e1caa52864ccbc98ba51b3049c8e250dd2609334f13250dd36d3f88b1fc9113374a5c72a2ac14d93948565242754344cc551a46cad305a639632c3)))
(br 160
(k 8 19 0x11353c32cfe7194e38ca79bb1c177133ad5d3951563cfc0af34cc72eeaf135b9963aca5395d242575095899d75d396731f0a7a8f1b8489b34d6d50e62cf16e9cbdc38ca38d9f6a1a5650ca38fa4647d0d988a92354348898c6cf7436c647eb24da2a26c8da5686a2a5b0af31d32455524525691a37631518da1b4d848a1abcc76191f4ad1b25ca8936bf2ddd626d512a457cbb15eae126a926d2e65ce39ba8e4de86af1474dd5f1f08f9ad5e4da36718e65d8971a2af3f8691055942492214a9999d6b70995b8a6acaaa8ae718d53d54835264771853da893da1b1e272f)
(br 163
(k 8 20 0x13743cf721e7bd343ad8e879ee1394661299105311314c94238952a53ac98e8443e2684a62305d652d648a2729fc253144c54a9429d8e9fa3e87bac436521298a2675931d087f29cd3ac871b1d1f43cf73d84c4a53094e991448114fa11d689dc4437710f2947d1ee12489d64dd1f1ed0f89d4c848c74fd1f43dd68989cd96622131b32ce9ca87bd0d7b5b4d357d19ac8eb44ce9b89a41cb4d43495456127590f89a628d2c44694f3f90e4647f6394e29e6ec313d849155366275a26175585638498715525391134ae634d55454cb6a244c75a5671b1ca72271f33c23d2b84bde860f7a7ac62fc2513132aca6244d1f84abc8997eeb5b85fa5623dee8fa1f0908aabc7d8d9154261ec3087a9565a6a7a99c4e332f)
(br 166
(br 151 (k 8 19 0xea3450a72a44aa9f454a323a586a521a30ca590a33590fb2a882133a8ce4e9464a9529894e4a90bf68a9f19488a93a55943d193ec4c4f62690a365f8995ba1eeb286a888f284d14d873304af5b89b226479a2b750d512a44d8eb5baa243e3254e150a2049130444cd6b391b44d1e7da148dca943544b72a46a24453a14aa2285397e7ba1e853297110260923750f52d3123a89230859125a216e5487a9b1cd026e5894883d17448965328510a451326891a3a90246d0f54996ca53c8da87490aa5ba870d286548c72fe272d1528d8a91750a1e88f214a92aa5b195291b5253972c245452146f1a0bb28d023e8a26092232c25591644d96e48a6484aa6ea17942532612a4a1a448daa2811f6712aeb1861dd63657e7265272a4b724515184a7275b28e94e42dd0248c2444d238494ea972aab31) (k 6 13 0x4e61275a6299263a10f743e120e32ec219fb1d0f8993798d4c899094ce1e7b9ec5b8526cb0f5794e4c585679ee8d2c469a328794ec3))
(br 151 (br 184 (k 6 13 0x2a35946543242b2aa28ca7b4f0a1a64591a65aa8ab2749595f5658c86926f599ec4c14a3ea665a9ebaca18b1d0d3352d49969ca4b57d8ca2aac9153a575526a309) (br 172 (k 7 14 0x1093ac9165456954849d68524636a868cd945b90f3de32a4a7298b957547d211d6998bf50d86539435e56748d1f3acbad46131517529565266628a8692ecc34548acc4a5908b757e730d226539ee3ad6e435214553630d134f68755) (br 196 (k 7 13 0x5d585262a4a1b553942629926309a8aab15096a65194e551344fb898264a752986349d32d4669e13261cb549455d61f653b950d2d6ca94eb4987159882ed6e5797e50e3e8ccb55121f31226ada9675a3e8da3247e63152628ac361365) (br 202 (k 6 10 0x26299a4315232952950d39472d544892d4f55184a3229519455094f4bc9d3314c9315853d4b49fd249ea5b7b464d244d6365) (br 214 (k 6 15 0x84b9555149556eb0d2a2aac54264d13ec6989913488a57595152450d4b466c2b4a929caa25b13d4c8a5d85695253934915635e6122a56929d49292afac7095e4fb5566365) (k 8 19 0x22684dd455e7a59d43b085d55384af331a8a431511316e8cc267ae5294a4a42525434874adab0a8ac3452522a88995295f546635503f98e9ca64e94650d899d6525694553d4648ad4496a2a8ca724e6a29984846e5a993a5194354927aa4a32a89195453309d490920852551bac24e91098a94aaaa666226c8d2b4a94642165a9ea62aa93158509465558a9ca9948898ba4a1abe4f51b43515b0c2450e629eda41161298a9f490b72349b84ce4a7c64d24e519115619329158d94424954c67a8aaaa525794850d5550244c91272eb2c286a2a8c96196a724652d40af30922a9fabea1cc6ca3ac7d58f1484a62099306a2b4cc5218a840e1289cf5ca455318689ca929153c8abac9caa216ea1d251955d154b539544b6546c6bcc24425ca4ca1a8a90dbccc6cbb9)))))) (k 8 26 0x9c9392b4c14aa875d30b0d45486a2a4527a86a2a3ddca8d21a899d652a63531d64894a1c4a7284a5229133ac4b54aaca1286a2a8ca7a254a5989153216f1f2370f33cf74686394f1f2dd0f3dcf625b092953d13d9c9d28494b311090f29cf714a2661220a62450a78fa1e7ba347213fa4a7296c2487bac8fa1f13143a7a127dcc4d267471213752648cab4cb27ae921e7bc6d036519e7bac48a90923e87c4ceb27a96a629c9a44f50f4e626759394b6125e662450b78f98e879ee7bb2963b91d221cc787b0c9ba3e8791b159574c1a1a72f743e121f6c747d0f8991f9890f61eb4609d25b90967856a56c29cb39435154663e4e5338789cd95197be842629fd96ae44d3130d965950d4b5d243cf78de549e9190b77bcb61222b3747d0f758abb1d1f3a50f899877116226299c6d3955e1e8a919455318f9ef7d)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x101006000010000000000000000000000, 0x4104000c4408400400000000000000000000000) :=
(br 160
(br 133 (k 5 10 0x2dc9b3acd311e8d9325697e5bb0ccb33466932cf) (br 145 (k 7 14 0xa1a449cdb55915a9cb346b976489a6578af6186966b9435c9134cc3335ca2a48b850cd72dd44d9d256954349222a4e91cb39a68e9868694e65aa5091678d71f576698bb34e2695152449326994915269ea4fa19667aa54348975164992b6b315) (br 139 (k 7 16 0xaf2747f2773315e6ba2614a71a368f3cc993a55212ea535d6e4dafc1c6a950c7f46d1e13ad723ea5226a1abd6e25eaf7995abb07340d5e4ed4a16c8d9324da447f6b96da2b3c254e5455455784dd5e99ade26d30d39d91b40d155166e4ed4955d039996738c57adc4ea6d4397a56c3072a34ad2449d1b4199c945294ad1994e6aa36aba55448226721a892b734cd2cd) (k 8 20 0x186aa9ca35c911f52a1f54b1b0cb2de369bbdc7ba3f333ec549a70304ac6d6e69a8a999370d139515ee9fcb52b2aaa2a66a7a56273458f86694b1b5152b9bc4c19ea934cb7266364cd1f65a8656c547d84aabcbb4fca6a8a9fa064f65b5f099549454b53d19b4d32857a7e96d172a28a66d349dc28aa2a42d5292b7b14aaae254389a560e5a2a5aaab12a923489add438f86593256c4c50ccf6bbde2a132528a5679762271555596a9334759fc264cf3488929d9a29d4ab78dcbc4dc549a6b6abe9b96745154175392ad5428b792755e958fa56514a2cb52b898b72eccd0fb552266ba56365ed4334c979167da6696d8c579d66b9149d2ce2af3))))
(br 166
(br 114 (k 7 13 0x1322a4999eb129cc6d2b1398da572d21e89a3656c84153034849fc6d136b8c1335212a61e7b89967c8c43cd761a667d94e30cd733d321f67bc844cc3c669331b5b9234f52d40d13a19532f133748f24c92facb1235caf064411a65bb34aa933ae933590a12bd6ea59c895ce68a16e56d658915a892ab399095317186485454b47966a270b) (br 82 (k 8 16 0x5095eb717ef318667a8cad2362ecbf799462bca15b95a3ecc31f4a72b7128917e5baa422952237a53ccad614aa2b47a0f348e9254abca4d949328690c0eea23687a7e90d24456759a4868b1912342e921aec3216a71f6324ccbf54cb487a2e46d17bca321744d6b4650642aa2421e1fa32b719f0a7922979188c2afab69e48d0845cf0aa2b6aaaada69712391123c86515e895b95a451671990ce4e91d29cb124e4893a68a4ccfb2ecbf30d3b0d) (br 170 (k 7 13 0x10d4e4a48f2076b250a73212432d152a49d225e89292491d6792a4122af284935990959654e99e88ba5e96a1f49486725507999685a5f492a43a8fb5990949484999ca1a251492a642868999c8d42925493b214f5392a8fa242751f58dac89cc86da45) (br 58 (k 6 12 0x25ac0a1a912368995f08b899ca5acd292ae91b3ce4222ec3488fac0850d8667965191870d4e6b20b797a2f956044fe429ba1b596b8ab943596047d1ae91759491235799681a5b192333d4e59b75) (k 8 19 0x2f29ea72a4a1a4f7029111ba4a7296b356d08240a3254a422f2acc352d484fa2730d232a9484ba4855a668e94ad59081c5d0b9ba77192769592f4ae1b39226b8cb5213291917997a2ec0a565b6724ad9dacc343a52b5661b712b29cc840a22f79565392a49da731911a8ca7254c852d129795649d9971948490a1b391ad1497a7a66a5a33ae0b62aca575d1795665e1e7594cc898ba570d2f2c0a172d2324495321a2e54a488b9a7394b59acab02b6897ce469a7379104a946425ab72a55f89a5687a42859e627290a3267abc9340d818b9945b59d2867244a32cd2b68a4ee1445d9a464cd4fd3d4b72ac09194bd394b521a2dd49d95a65943464a9909d2999174ed2f25f219c9193a65a55)))))
(br 178
(br 139 (k 7 18 0x43c57d4aacadade8da6685b56e6996d571b4ac9fdca57d632875906526d732b4692256e69a86af98957ceacd2be3692a91aece497a6e575492c75f1c7435b6729fd14c09634ee92526da526b250d2f47e8b152721e73714922932bc8da5a6bb39a2a5f19) (k 8 21 0x10f40d3f3dc4f6368aa328fa64564cd9ca8a9ea2a4e65b5d0999e8e944e5a8ca3f4f05fc6e6ea7a32719d681a1ec325a9ebec48a8a51559466f24b5494f519a78a2a5a86a2aad9c6758bb89adc4cabe7f2931907f879c69b10f3f9370350d8619af71ae66c6d035393d44d2d4351f7dcbc8a9a612dbcabc8fb5ceb4c92dae92da78d74b5867d8a753c53c998d9d689a32a1b0c44d6ea1bee5f4712286a32ac89dce5715244c94656982ba996abd64ac8b44119e5da4581336ba1156596ed725a52b354e4bc8daae9791b2b6c32d56475ab289a1f3d4669e47d135250d4553d7d8b725b712e2af976d74ec9ca2b0f61c8c4668a3aab2aa8cf3dc46515d4919456b2c08bf34ccf455224568a99ae89b25aeb44d4523e89a2d592269ba3f53b5858d3748cb53d5142965a8ca7aa2a2e9e514549965bb5ca53ad4e44d1f455f6f3))
(br 190 (k 8 17 0x1214f4aaa2a21f1b44d2b9e99d90a333b034a8aa957e7aa1ac2aaaf2254e55155fa485babea1d261a90a332f0eb8794e5fa3e67c2c22b815b4cd9e94a8697546585a4abb231159091550e3e8c85557590c3457c9baace54521e57df681a8695cf475a6653c54304a78aa9252c665e4cd1923ec493da1a332fa39394854544d154652b4f53327a8a9154da332f7994352519485755b50d276aba3f152964643ca72dd1f33e1759) (br 196 (k 7 13 0x175374bc45e6e8796f9d93b979374ac51a2e87ceceb8ad25695745495a095396ab952ab811cb6d4ccb429c9996ad2aec64b0ad2aec8425e75ba94a72872d758d5b448ebb752967225e692b539272e5296420eb758c921232909179d91743d8675d241a69274933818a88fa5e52ce497c56ab59) (br 202 (k 8 19 0xa5243454543ecc32b62ab6957a2ac2aeaaa44d2b9ea5a9093d265618ccec5a58256ac24f5d28c9554b53d4851979d1c9ea2a6665a455525e5699092d45521d29453332d454a4cf569486f614e569333d5a5618ccbc5165e4c8c35fa1e3ae3e67c2c2ab3355d7551692ae93347d2b4ed455762a2f2ccd857590a33171179b8b0aea74d165e9593b4ac86936afcbe2aaa8aaa172f25e69c5487cae7a2eaf3584bacbe324bc2bd3b5ba336125e9da8c5d57ba9a5e24bcccb6764359) (br 208 (k 7 13 0x46cf52129752a927aaa94a44d0fa2a2b69056a9475164999695d67643790879e685e067ab6a1a3e94ae92429ec642ab39455218b88badcab50e5e85a322ab394f51917534b0248c575a25645e73751434e643553943967274c349da431512f8a87dcbe1f3d464ea21a90a3285d1475394569d2b089929c7d97c551a434c28a1a76b7aa95b393a54b59) (br 214 (k 6 11 0x1555d4524baba9824ccb4676f2b495b21464a4aba90aaa3a4619d74957521b6c546062a72adaaacf41e690a1a9c9d6ea4e53d486aa4e50d485ca3cc91a3ee91d6ad265758a8aace4ad4654b59) (br 172 (k 8 17 0x2dc9ee94979158ba46cb98c9c9548aa7aaa8ab430af3362ea9a46d32430b5b4a2a2b190d2d281d28cf3586aa56875b4b754ec9dd56722575d584ada491733513729392ab49868aaba4c12b47d264619d77515ac8d762a10f72cbc4e5cb234ac48d2fd2c548ad567a1e656c8448431124e5aece4569833d2a8baa2b5d4f632750994ccc31325684ace5831754d470991eca75ba86afcbc8fa1e67c2e8a3a8675855b62e89a1a97ce549485ca164993a46095a74cec6095aa2a43170b290a329ecbe2a8d28a2c206adc7b14286cbc1aa1af31a4ad909855b5559ca32a5) (k 8 20 0x16116425ca386a66f245e92435d2b492b2652d435174ad14525793a4ab5527a96a424b51f48517a293dd48bcd25456a5991b481225215a59ae510f22c999a6679f4991aefb30e7630e8e35ceb44cc391a5e242a2b5e2f1506f264c34bc7d8a99b192764ec5d51574ad21a9a4999eac2ae915aaa1a90a5a266323e92169486d25794659a7509dd249913ba4ad2ae9327d8a9ca2a48923e85889c5552c12b499243795a68a8d022e79a2de48912fd2a8b49b08a29759917e459f6a99685d8c919ba89daeb192255a1cb8d55495d15d2a5))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x101006000000000000000000000000000, 0x4104000c4408400410000000000000000000000) :=
(br 160
(br 82
(br 145 (k 8 16 0x424695e5592a6aeb71c72f1331b2b44c89b2b4c250cd339186e9185409ca68985143bab0a4cdc4a1b961218f094ed035495758d3f4cc44af685a8709a4812d45ad72454dd549bc93b40dd222640eda84e1575212e59cd34255328484ccbd52729b1b28992a485cbeea42ec242c20431265715b9524be17095269a5e46923e97c2549396863dd2f1526952636132950c4e5244d19c95b2d084b12892656e2dd0bb085baa3092669a266b742e5e25e63c2559524e5a18bb30dd30d) (br 139 (k 8 16 0x2ec3f98eb726c8fa6e9cd0c4c54f3f98e48d7d0b072ceed2a491b4fd334ec858493b2bc9d95ea92ae999a349276895b90b56898dd431e5e99a63094c94b4fd574cdd257ce59cd349c98e48b1a989695d4ad264e94e69b6d1364cd3965d4397899de4abd25592768fac2a1c242867172862cc92a449a3395b9312ae50e764ee6709112b2d249da937916f398d89c93b99aaebf2aecf15ec374d5450c8d26e1255d4313b6134a7215e42c25590859998e891859c939b09a434b4442af2aca9244a9a815b885244e530aac9ca9d4c85ba16bf33c99b0dd30d084d3454ab284a1447d6e4dabe85a665e061ceef6afa172f0e397d96c216eafcbd3b4c6ae30a729a2b75b6722255b45) (br 133 (k 6 12 0x1374cd2d8da9a13a205225fd52990b4a29765126eb3a574d97afc2268f9c695a648f9c695d7e5e56b1c55c8dcb468c7d322371fc19575244fe26a4cb69ab70396132f8fa6e46e624c53f96a56cf) (k 8 22 0x2a29cc7eaaafa7e556af1b3dd033ec50cbc989b89d2a4d5637374cc8dcc45493fa498d545329cd341c6a7d54a8d367e8fc242de3e2a31b9b9c67b8bf819f617f1f3de6698c35450f78d8d29ca129fcb52b054afe36569d24cc9995f1f53d375bc4c4cd594e6aa26667a775157e8a2bea1d3ceb5165a312894b4a94e45551f4c57e6b89b2a5436388161a6444ab24cab461ba62616ebb30cc7262bf15f50e5a4e85be3d5fa2c7e1295844d2b47d7e619d35f234639a2679865d9d2aad0c2663e4ccaf2ecc789ade1a38cf706ba3f2d595554fce5435a925a86e6532a489934672186a31fceb4490d2257553612b70d274a3425a994257e68867afcd14256e5daa444a72312bc9d3712673faaa561334f4e56596d46372f))))
(br 76
(br 86 (k 7 15 0x11a2362a915b40cb31ecaa98a915ae83a152acd957d36cc419649aa4812eab20af44db95f9d263aa46d3452d32d1413e99a5e95a5a7321d172be8a152aed166245113152afa285155ed326cc798a5448a76aca8ae5) (k 8 18 0x16e45d865457e3cda7150b73990e578d6ab2aa94e9eadc229a4b3235ae1a50b5f9a63ea147b8b72acb36b8d745d8669b94849ae4d9ee1e6911245b0fa7f25474d155e06922f45328e529a7ad75b8af2269729c8da0679a26d715e95c7c4c51b47e2af742c7bacc3532f4ce26a2889d15ae5148584a62b765857b3cf727ab76991338c3ae3695a2e89994329b474d549d1095b4698da3e898cf8ba142ae3626e5e4c54579a2f1509b5399e955f842a2a5383ebfa7a519ee28d26678af71cbc44d1fa2a46aa8f748e2a42b2c8bba44299eb763aa42767d312695b559579174b51f4568a12e8fabc8fa1abf2cc4e68ab6ab2b7899454548aacdd65145bc5586d1))
(br 52
(k 8 16 0xe95f45b97e48a544a9145b89b74b9435d5934d6f1504a94eb750d0b229a665a1432ce22cdd242a7a0ca69996729c48530e2a8d18e5599e45d7e13b0921cd73ad6e2de861cabf3dcd734ccf2cc2e93ab707f2757e539666989167a163639485554baa5745658c4d54bad15e62ccd328acb2ca3ce2aa29454bd0a45597610f332e8b9d1ca32cbb5f475a6f6138c899d7858aadb8946aa40c24b93ab746c38bcd2a15663a550a449222e8c29c4893629cd9438922e54f4acd151acd09f2ad9a4d8f332c8556522448950a942d151ad1)
(br 46 (k 7 15 0x16d40ba53908ac7c855b8f72dd9611b28dae3dd3ebb25cad044b5d1326e2e23e8f21496a3ee9848e945afc848b6429ae75adca2aea1a8b72aaaa8a90ac710ba2aaa7290acb40aa42c91ad1038a929cb95454695acd) (br 40 (k 7 13 0x65c24e217e8bb969a29a2548a46c245542a049109532ce246a25390812256da491553455bcab21ca4d92a42a05d228a8924672ad0452152a468955148544ab256af248a72cd149535124283214872568b2ac91ad1) (br 34 (k 7 15 0x1d27292a8a81dc955b9670934c84b2ce942a043685fc2545154b342885274f343945395153e8a2a2a6515432cb772a2a9d212b6a8a856b8851e65bd151575857a3e42adc2156e438fa2dce914e8557b3c3ea8a8587d89b2c2dc4251492bb46aa4274951f51a7595ed105ba268a4293e1d21c8924ad155928a8940846a1745758a2aece92cccb1847157ab46169a72895849a21495949295274ad51502cd) (br 28 (k 7 15 0x74912814e40aa851f4adca82a917849095e68a852b47da686bba57526c19612a2a14ad1b6ca2dcaf2b4cb59456c542de12b68af679968529a2490a196af3ad5a84d151aa91847113b428da276853955a28a8ab2cd32ecad46a44d114d4e4850d455395454695acd) (br 22 (k 7 13 0xfa32aa4d1275467104573aa93886af332c196a29e6a93299a28cf34ed342fcca2a8daaa84db953a4aba4454e5549d244ab46895a868ad0cacdb2865976a92b4cd728a93342bc9f54912ada2854d845498644ab62a8d) (br 16 (k 6 13 0x1ca5b86a710a442575394e24aa92a69d20e2e53a51546a74d104aba50238ab47294531d0ad6a2a0bf84a8a851caadb285d9ae6899e65d145862a7d16e5dc251aa9) (br 70 (k 7 13 0x1491c44a85da568ab6a24e90af212855b88524d1f1e6429d2af10a57add9e35d3b4547d5148acc48a89142c4d960f346d5e81a3e4908acc56d0b320913455792275ab576a91521c4a9245ca1662a44a744080934d38b942dce232d94858486152a429c672a280cb39ae939a6d945752b952734515512cd13a196b73ad524aa9225512d1) (k 8 17 0x11528ccb394853a416f0942853a148f2a8d726cca3eaa4455754e8fa24a2418e851f552911d2950b2d10519366396695514e515492cd1d244ab4394fa669490d4594a93a2122ca747d564548b2550aab6a24d1334e5254e2748e9394a956df4136ba9d6569942de1245e8a8521256b9552194ad4486598e850cb31d52acab5221c52a0baaddc5675518490a952b44aa259a68d94a2aaa26dca262618bf45e12e54e833cc72aaa45917eaa8b72fd1754c2495d150a079afccb31d0a728aa3eaa522275122143d154891f465669a22a545394e92255b4d)))))))))))
(br 166
(br 70
(br 114 (k 8 15 0xa9625394be631b51453d5b50cfb40e5f091821970f33d4334c849232f8dc34678c3334cf87a372b1f630d2f8799e7bc846099a4c539979316bc4c226e22895915dacd25893a4a928e8794f97c26624cd2b1224c94ad74dca1cbc8490952932cf86903425134ae72186459d30f33cf790c8c1827724c47b03092a4e909120552425d3891448195d748e92cd66625ccad44caccdd4f4ae7215e4cb3cd330cbb30298b061a4e4793a643171868999a526130b) (br 162 (k 7 15 0x4853317134d5a6096e267024ad3fab890abd0f9d861ab6061a22bc9134d86ad334abb06ee10dbccc539b2c5c55c91899595a57986886d7ca95461e958a9988d157e7290cbc4850d9794e55d038b99f0b1b9685133467254a424ee32f3) (br 178 (k 7 15 0x21b8927aa934468e84992137115245246189424caa931349989859ca338d2729e9a18688a8cf54b89d4097d259ea934c4be1a54a32a4a72c134612c08d1488cf3454a8525e4fe46525099e8a74244d91284e2491b45a19c8c6adec4a734998b34335099c86095a54a7274a648198a335d) (k 8 20 0x4bc625694495274c846690b19099e35b160692d6a42548ab311763a53b0d1529c8748e242abca32ac912a59e1d25492251b3d665683c95244a72b70af5b99c71152f328cad5d9214e490a728916e25d1e51c242bc811c4a12462e6bba586688a3292acb13314859ba51766899e224a93a64204b49484e92a474a125533662212449d3a52161a1a261ee559686728cf1454812225848f274e94448f274a7485868c3346728ced497a1e1824cd655e155596b9d61524cb2ccf344eb4882cd25895e4388b22898248af268893391831916d685599c9e59a3eccf242acb42c4aa26269268ce445c61b627d99a68e25a19ca24e92a41e672bcab2748e94e90b0d4654b851d66bb2a8c8b21e59ac08924893275))))
(br 64
(br 82 (br 150 (k 6 12 0x98c6c63c4ca391353ca73de5e798b79dc64858c7898a730d4f8c913dc9e485a33490bf31d323e916a913f85a768187badd439185bcbd3b2fe2709) (br 129 (k 6 18 0x8da1a89a428cafc262a2c5c61214995fa330f3dcd717e7baac264f35fb3cd117e4d9a2ad1224e90b5b55f8ba1e6ba32c33342a7315248528d219792156a32c7) (k 8 18 0x1765fc347295986cc44add24bed2ac8e93cc842dcf32b497a56e99090b8d9122761a48c85cce134921a44a92a2a139d0f34d8868e990b132f3cd6ea8e3c6ba569bc64344cf2ee1a5d50d46c89a4a8a16e5dba5590bb31d6e8d8b7519e643dd2799091b5146397eafa16a4cbe128cdcc07f98a8f1b48d37a4a1aa2a33650bb3948793e9d13ea35b8974da3210f45e6216638a755186a8a3a642b70e926662a287d51642a911f43464b615a74a1244adc9b50ca9189314645b8424daa2a1a3353233ad232b2e24332329f19b2f1f8a2add5150c2756e4d9dd1926ceca4a7622d522b4b3123b2b1cd18c8bf2b29924349868cf11397afccd84a142b4993cb121ca2aadc990975b8f6429d3492268ba63458485d9367292eb7214f32b48910f5d92ee9908a2aecb330e1aa1))) (k 7 16 0x11925a0c8c24e943311f4914243aaf26244996ea925a752866219612b6d943a95a4ee14b69144b53a68d544ed171f5526892d4bd3156d1456489a37099e89d1746533e1a96b942dcb309a32b12a912d21d965fa761223284aa52285))
(br 58
(k 8 21 0x11743c4ec3450a7242aab3d464adaaa10b2f4ed3912fbaabaaa9cb595461a9ea5a1657160897abcd745c6ba14c15553b091592750b86a5a8ce54ad25a8be04d1032d3eaf22ec318675a9cab689ca9105095663dd61a8c9f4858ad304a898309b2b4a45d3b9cab2ca85b8c745c792dd4375868b2aacc41ed3b27d5e1e48ca92344c22bd123cadca4a4268ab4ab6683c9d244942b7265ae142544894847950c89adc71a271957cbc5ba8f3b42c5c52e5b89badd43578b78cc5c8489f18d71449328cc3c9093286a5a8cb5d8615c9f1a250ab285add9e184993444c8e268a743a61638a32910d18caa2af1365bb957e4e4a4ae286c247916e85a8c1e489a4a42ad1172de725453986a658ea5)
(br 46
(br 82 (k 8 19 0x2a4d11e4a112d24612449d2b48e986a42395219ca32689334250d2a484eb47d8fa9f6d4e5594d115a749cadaa8a1a2b750d392b4e9516a6346cb3b0fa7dbcc50939424214650d344a9b28b72b4e9d68ad3a6ee2bc5f7239212bc9d218a32908854b4448c21ca1248dd4c0b96926890d394d113f3b3cd17151729393a642869a2c3dc9442b4e97d8fa8490f619a24244884228b0c7499efb10ad197890a2448c24e91a2a9466761a3193a4a9426178928645e8a1d284d142156ea88c2e5868a11e4e9909235252162491c265a11b45d0f4269281a5b758cdc4546727485bce6120799790a74afcb712d9796ec7548979872d466e22cc612442aeb797a1685868eb30da299) (k 6 14 0xa9434d10b6a7aa943522c08a91830d84a142123ea155286e541ad52869a2351155512f4ad8221e95c2c54e5a95cbd175492d424e9b8d1496a7a9ca12e5))
(br 40 (k 8 22 0x969958256d142750d848fa6148a68922850ab3f8e259a165b9a65152d5690a60b944d8d126e7b8be9f9a25fd4d6e4649b4f8b71f6d716f0f6195743ca73dcc7334bb3a466a6c44d093acfb3dd0f43521ab8ca38cfb539d2b70ad224e990a1286d0c81a5ab89cb51242688b7c6ce343e93199782864dc253329e5ec72ccbb25ecd25ed118e59845add191c5034b576669a35315197a868c94e4d957605494b53b5b9199b8fb44dae87b0e462fc5fa7d2f798ad3a4a498e6897666a864d8d18c95729ce95bcbc26d32b6a362bd3322c9b7495aa1868ab4998c89ba26af5bb0e2e0773c8bf749126890b4924284d5c5d886a449d5f8994358f032124ccb616a5) (br 34 (br 76 (k 7 16 0x3a4bcaa50d183095b42a32f8da265e4cf85a122dc715b5179ca32232bf33cc71f5526890b2de1aa51194f70a868bcc35094e51934484aa54a2329ee14d1ac8fa85206abb024e6ca4c52b4648499f2d8595d4367629ce94ac5ba8685c345e56154d3189a128b94e95aa49cb465f452120fa96aa4d12170d52d545e43f9235bce54acaab2c0939848a52b68a237099e885a965ae5) (k 8 20 0x42479285393a4ad10b96a1a486d284a3215e9690d5096544a76b7466724655a485d20a7b2b5acd9314ecaba993e28616263658badc6898e85898add198b9ec509128f212999a22ca8c8d14675ab78b9199dce4908c268a92b491254a32f323268ab454ba772465434e47d9a36516e9cd4c9f2b4e91d254a428cbcc98a72a49494e5192a6cb17139b2942485394665fa1e88e47d9a20399090a63adc71544429fd0b0a4a76095baa33944a3211e7121438adca1848891c5d24248b34552063a3c85849c4e90faa4a84a910e240cd5467239424e9434e2688cd10a9d94257adcf359)) (br 82 (br 76 (k 7 12 0x464854b58e4b5195f8855bcbc428bf819270b0fa599ec5f95e5b9194e4ca44885cb496c64e230cfad10fa268c22dcbf1f479194859853a2864dcbc211ed0b1f46142c34678796398616f394b47a4891242979137394b4b72cc85b3cc2e5) (br 172 (k 6 17 0x419365992f21aa2a428ca1429936a14ecaf5ba725c521568cd2329f1ede6793a4869caa1a4211750e92d6c26168ca4445cfb30c7d4e6427113b388711c8710f465848fad1) (br 184 (k 7 20 0x1890552144d5b9360d0a47d514ad2a2790795ba874916ea89364e89a32852bc8fae923689aa290cb48db12a889d9dd2d2bc2fd2d3c99a851356f090d8ab48f3ccaa1a87a208554249a328bf4291730e423ec641765f994552744d22485849218b8b331cfa2ed16a9112d10a4ade124255196879908894b444c863210a3ec652d5150d0e48968984176b71e4e9909514865aa1) (k 8 17 0x6321434d10c73c9194b4e2a9284b4af2849d23a56922445ef33921648c25ca4e52dc2a321123e8ca48da5393a64246d1726296c24e948569549a22fc8ca7c7b0f7334d7344f611254adca33a4ad34433a98a71f4d14fc8c2dd09184fb1f4d12b86895eca344fb4fcec2a43b942b71531b2b4e916e569d3ad3d898a727b614abad2a2c34d1085192a6cb17176525314b4a15b946569d30bdc8e4274e5048b71c4ad0fa688e64226c4848544942b7113519c853c84242c329d85448246687a488fa42b463232a891c47d245494c5d212f388c33107d1c922d112f3887274c348692274a861209a1c93a328fa96c248b242d15481943d0e5a31909dc65a286c24e9284458aa84aa44389)))) (k 8 20 0x40d2d22e8da5b895e66217e60cc56184a7a8cadaa92325f982b6dc50d2dac0a1ad111945d52ae97942d098688b9ef19435a34501eabb31425194f5522128caa68a2a75a635452c9a23049d86e548ca12cab02b6885a8f134351945e8b850bca5aa9435894e66211342d5d3a6629ea32a9434d1cab0227ab8a32a9436121532f09354a1b0ba2dd497ab29ca3245d0b5c5192324652d6b53d604b2268bf32aa414eb718c6b58251a6d4397c361214542d0954cb4b8c643fa170d344fa33ca72fc5d545586329e91916612a9084cbd528be150d48a144b68acab02ac922848d715685c34b31091961ab716eacce4d34e8679a654c24c73050ae5))))))))
(br 82
(br 184
(k 7 13 0x19512f4c9d22872f57ec215f97a5761256e984d157523e84d556d079d15956157d5b555b0943556ea5e55b214642372f7288bcec8fa2f372972f868a8943544b6436f243ec72f22f3f1d337a292f12f4c91f26d5a2871bb0de4978f661a8e9d9e7891a48fa36a9286ba87badec22865b0a9b0b1240de56397c265a14f2f51d3b1435465ea3a772d5263365)
(br 190 (k 7 13 0x2be95a86aace5512ab49293312724e6ab2121679aeb195b4396724e47990a630d0a8cbd2346e32424c3212b1a272f4ec46cd231d4b55d3317247599c82e9332f11f97a26e9286b6ce4264ad4e62e8992f2b4e9859e73106a532d0b95493467285c668a25f392a2a4a7266cc6aa2c2c4cbd3b0793893266cc61b65) (br 196 (k 8 17 0x1c4e53a509265392438511f98a93554640953284a320422ea64410b32fd32848d2613352a48919e0830a544e70b09467322646933309409134ec89a767dcbcf30bf4c9771b54889a067bc8d0f2731f272b0c6d4913946ca991cb49cac296ab31905fa870953cfb29e62264694e65a4e5598ca932f42dca2a4cd3948584ccbe26264c33ee762a5e72d0e554e3696c254913687a92979a279ce6aa43d1f4bc388d24c850d2f849c5ca2367166cc45ba86519430523497461254194ccb61b65) (br 202 (k 7 16 0x1ca7ba665e47d2b74d15310aaadec2585e6388a33ceeb214656d12f3cec2257454c895d15d30d1597283d16e479461a4794265e5a51b244a9545d2152e923ca34bc3c95274add512e8ac9e55ae5988a4ac287cbd3f45c43d139795faba2e79cc68a5842dd5f97a6e85a2f454c61a4ed4f5251b516321529934497a3654a05316050925e85a8b1910b26ef23ce32ad6c65b65) (br 178 (br 150 (k 8 17 0x85b0ca761491dcb3268a1a3934319073092121caa4689662b48a8d8f661854afc2550d3b90d30963a99cb5f17e68922ab332a8a72849368cb3e5e46d094650da3867adca72b4b3344c32fc394a3639a25f96e67cbd1b858759152f1a2c39d886afcd117e549a286adde6990f342d1b4bc97dd454d86329883acfb63d0bb0ba2d0b632f848849f6950c4e59c9a42167ba2681a369fa8e30e477964531ba834a9148d3b5b5324ec4ccbd0a38de41c6f309d8885a469dde55125e9dc655a81) (br 134 (k 6 10 0x1e6accdc8d9d33b2b32f2a2674e93497452cd2acaa3610e942d578f8bdde59110b1c91b59584acaf3a11d36997d14348675030968559212693891b544615153331) (br 170 (k 6 16 0x5ed0b3499d42c8184a920a95f9665b987170e554c6d1374ab231ae9565333123e688e5254d1122668c755da57294326e92c2943b4ac2698b985d0ab208b1779aa647d0f5465f39) (k 8 19 0x2dc9b235d238a04245a120762ba8bf2edd2391574fd6e8dde4062714089174da45f8bf40aa446eea2869dec4e22fc9b7494346f72d48b750d1b548a1add5351c38ceed2690b7aba9638e86287314251f46ebe2dd5f1c743a3aa628e7622eb72351397ce5611d20f24cc5d2f44e7284d650b081849d248d599ca175127648c4bcad2dd8e3fad2a5c5d3b9c897dd4ad586b3192128fa1e7d9093ecc391a5e85ab34909957ccf43e5e19f2f858b08ba429332f4ee2e3ccd15241cae0d0c9b2dd493462e87cdc72a92afcbe7243c57eeaa187197eb79c9394c9392655b1722f4754c2dca33a4ad2665ea1c2c8ba92f39888ba1679cdc2662e4882bccf4c96f172db4772aa679a9268ce63345)))) (k 8 16 0x3a4cca6457cb78ba8689a3f39425492c23ccd19cc84a48a368866da2f38c8d19c83ccf26887942de44656e79e0418779604f2ad4e6434512b264e9a28b095b4590879b44952429d9a3555467298e3447d2b45e8a1e7459088badd5548d519ca338516ea29432bea1d155197a32554a1c85314661616e9cc8531465e691dd4a4a436d161122993a50f4e65e1175b91aa1d155542e3e0c34c9d279a174557e56a891fa4a460e479923612aa712db3990a630d))))))
(k 8 17 0xe561450d1fb2895136ea4ac57967137292faaa8b390c754523578c75596e5999661c34254e5216473d08ba175d436ca2541e4eb0dba895aacc4b288d4249cd7571a2ada186a2c5d1372897ce6aa5752f43ea213684a172f4ac50dcb239e842dca8fd1442e861f5e75d8c85f96634832af1454ed5e7d21c97a2e91c242152a9b25e8bb0e2a57447d0baed940edd44ac548a92b5598b04979875d4953952f9c88d454afa291330c38abe7a8c8d32fcc718eeb16945074659666998ee548818e579d4a655d7599102aec542bd8e9598ab42fcc130e5e16e69b947bc567a25f15aaa1a2142162e97d5469b967221a2c9a4408d2aea1b150693ad56629d24685a7645d2fa2ada47eaa4ad2342c5fc4cc39e8190b42362e95d155148e1ad1))))
private theorem closedC3 : ClosedState 0 238 (0x101006000000000000000000000000000, 0x4104000c4408400000000000000000000000000) :=
  (br 94 closedC3_1 (br 88 closedC3_2 closedC3_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10002001004000000000040000000000000000, 0x4000004101c4109401404010000000000000000000) :=
(br 196
(br 141 (k 6 12 0x8cc5426ccd5b956344d33354a6188b9f33147cef3a88bcc4cf47cef33d5493a5e8ba3e8aa5a8cbcc424d132ccd3163e16e59b35de8ca5a8ab942928bcc46dbbeaa8cadb0f) (br 121 (k 8 17 0x5b956499a4e117e619564996e750cfb58e130d02499144dd5747cfb50da22fc792ce9230df295a9424dc2186b524c1e6f2cd2285a94ebf116c334ccd52d1487949a8a4e20433502b51e4710d3408e244b14a92967bb843e549d4aaaa5a2df4b4a1e19a690c390b0aa4a94c5a2db4a5aa252ea6b896352e9224f6b8b85ab4445524ea70889cdd494ed317c8a92d4cd16a54b84a5a2d945ad8f22869386ca3a9493e4a94854a1d4a32a58b2d079484cd52b5a14ac33348a3a8a5336fa1e4c5604951a244b36cae518a34cc3314d22ae4a9525adf5022fcb5224eb15) (br 161 (k 6 11 0x21266a8c66b6ab732c51866d2c679867dd8d6e65a0c3adc422aaaadceb419966714a3451966868d955584b9428cc7a28a5b69ca55eab2b) (br 151 (k 8 19 0x1634ac45e6295c3c5a8db384bad68f9ca82a13b493bcf9528b5314ea8797159c30e5689d5ca129687aae93a8a7bd251f51875a7ca559cb399c1522eb8a927543d6e34d0f3dd2765d54b19d689a4e1b6e12dc95a968b85199a5a1e9392b6149dd24f910455a8868a92a53e4cb3e9516694b49f526151f22ea49632dccf551972b2570fa2df4b8a1e2af515a4eb49c93d2d63276b1c3eab6518693a266a4d18499a44eaae51734ae62a28b52629baaa879cab734847ad49d315c22d4212b75ab44893ac54b28a2c5c62beeaa08a2ea7cf919a849d6e2466c644dcb2d) (k 8 17 0xc518b1526e8ba928f9de7b8d1524ea5244ed49b3a7ccf5528a2d4ba7c8a4d55153adc427e268fd8c7ba3ea49de516328326e8ca2b0f2928aa32e50e33463ea486da27553dd0f9b9555b53f52489d16568c8b1aaf4124f37524484bf3361e67a4e7bd14a48e1a2db47ba264dd49aad94619c23ac544f9072d12da0a92e5b589ba92abd556d13e6798670c547bcb6fecb0c34f9063a9ca3849330d151f29f2aea2a2b0f20c6da2a7539596a3)))))
(br 206
(br 150 (k 7 18 0xb3689f254a94528d270912564cb384615099a629d46198a5bd595cd7b6156d1495e55997dfc6157997dad8d5b830e5ea51d546155409122b2a8e5585555a27c952cda94315427514a3ae360e1d5969f0a9334ba224a13adc4549c222670aa4a1334ba17e67d2440acc4fd865ba3244b445f966a93e54a628a0c5c5f99662d25213e4eaf319944d8560579524979a359528cb44d525658ae5) (br 138 (k 7 14 0x5b94683a7c5fa624aa8a62952f3394388b731d52448cf31d2a2dc4c6caa930da22554b44d8a6905fa053a212899d6b731cbf548816289d2a4c5d694418e4148552449a262e544c52b424e507d8ca62849a552309121a5a2509741972b43d8e5948136d1b5f98622d0946d8a4eb8465855302c74c4cb38542103315f9a275) (br 114 (k 7 11 0x6695284a046889d5b93e55913549a416549549122cda266974849b66984156586344892ad9a2867bb44715998ea50ab2a64e1a327aca261c489345862dcef36cd323ecf30c2356e61b461234c38adc79943425275bb4436ca344c82206b2c316ec75284dadca52ac5b9e6d12259b65) (br 178 (k 7 17 0x12f09b44ceb385522a4b330cf95299af30b754883b4469aa54a50d1b32d077c8cb708e11410a5027c8d2a514a34b344bd5741cf952b448926270a8470b14ea314ef31cdb344f916e8d99683a0cce47c69cdc99aae4c64e294e14c6a27bcbc9991faba5ecb08b274f799aa293c1d3e52498cbc61c6d57878a9524d113130cbf225a25253146d52a51a27538498a7689be5e755) (br 182 (k 7 12 0x25681224691c1409c2a4a42c543c90a1ea4a34a11e687a944e942282334529d424a8a3684b4479a84c5409213150914346e426898a84a8b7d3480a502c5344a108162942e12e95927650a92abb44a4e644f829345e68da054b55) (br 170 (br 82 (k 7 14 0x286ac93b548871d56b3cd1b41da6b71e68d96ecf2ac3456e2cca140956cd12b45e3e256d19d84faa48138489a4afc14ed3154673dd0f4ae5e12e9f1d527838a89d686c71e625641286d1ab889d5ca17c8f99d850a7c891cc68d6692c3) (k 8 18 0x109112a9284cd072a18309bc9312e0e2a5e620f7d26261b2c54bcc97c3c2ae1063b85522259a4e9a2512863844b83a5e14e54c1d434bcce32c66a632f15256452a09a3074fa36485493e4d12b2909c2a1127d8b14a979a048d88daa4d3224d125ccd275e63cd2f41e561526698a4eb2d7f256879454ada6c39ef2f50c4e95249d215153e41c1ccca431bbe9a432a4d9d63ea13c15246999731548c2448639d6599a48968881668c52dcd142542424cd7c854b1c87afccd156c570974206b2484f9348cb989c21a4e14485f85962a04692259a2fda2164d15252114e274cb618b768d646898f313854275)) (k 7 15 0x5299a3858a1851761c1c30e0f6b0c345e0f570f751cbc315027c99e425c246986cb1461a6989a4679747ca62758b37d3848d54854ab269384814a81651a8105116502caa544a9a489668bf3e4c31667cea54af320e6587ca949512acd79e3447d9611c9545cc383869b149509540912cd102449f254a95e69f1513dd96314cd7992b4c65f0f)))))))
(br 236
(br 216 (br 131 (k 7 15 0xe15f4bead4bca56cd256c518a95a928d29449cd22a4a226654cad173befad68a92d48a133959528b93b77a4f7d4088b274f734cb599cf3528a4c84eb5523e3ad524e8691d56a1d446a059b3d0690e6fa22985d689ddf502468eb150f92254a4a99a629a32d) (br 121 (k 7 17 0xb5ab2dede56929448549bcad2b88eb551c23aeb429379aae944accd2944ad525d1d454b86ab95159bc92b486aa8c95534692b8e34a48453848d2928fa968b851f28b9332ae7da628fc5eaa68df4334f744c45348cd34d4ae50696292a448751a5952359a2548d68875a26618ea693356b3d0d330cd23a91a4a8cb50d574fd8a4ec54484f9345495654a4a98b2d) (k 8 20 0x10923ea4a1f9531454b94448ea2e8b56b4754250248549529535529259d21526aa47ee22a61f4523315112729a32d24e5f52b6658d525695e6ae2566ddf4456b4669125d384639d6aa3149d14f40912cd2124daa454d55ca4251330c75234e18a88491aa90d2228ba40ad4cda2a5a07f334e11d6ab955a5715e4aaaf2a4ae38d614b4a6299a829fab37d2fa468ea70c546996a66d152dc9b2c72855a96aa96a2aa283ad543367ae5454699ef454b596a324e384a750475aaafa5a454b94c56944fa1e65b1aa4e5453d3dca8ea408fa0ba5a8ea81669215254a70d54719c22ab0921246b367aa3ab9550ea70b2e2a344cb96dfc9686293a659d4e1aa8384eb555190932d3d4552d72884d553d14646d165743))) (br 141 (k 6 15 0x228c33354a334cb2d4a1314891a4ea879e7555b4e50eaa09e672cb4316fa689521537d1c88a31469344eb3d) (br 131 (k 8 20 0x54ca5145bca4e5164355243a926695a6f9924e32d1f58e422947d316f2de9796a495a2d0493a76a2d2490979a2d64685a9a2b2a34a923adc451490912e11de6924275aada4b8a92295e695b5218675a9f3350d1f524b8af2a4ab2d4d1527aaad37d2e279a56dae351914999a4f851210e50238912528d21c2908bab5242a5a2db41c82a2337d348a0a8aacb848a384ba292c2d6545408a1224e11a4d11c2b8a92b53ac545254563585554f3528a52e9f2294c5334eb2d15969502629123152aa2862a8a4a88a816689f20d533d) (br 121 (k 7 19 0x2a4d3316a475485415257922ea4933cca5690a2a50eb24ad21b4d5434902d6dc493a2ab4a32d2df425715b9a3f851524a96b8d256296436d3949d943556daa485498b49554aa98b6daca82b8cb46797e2fccf5a8bf34d2a0ca8116d38502951a4896685faa4f9485a952d14688cd1a4753e53a1f649e82812258b3d) (br 161 (k 5 10 0x20c1ef555c4eaa31497b9098f8f765cac52b942e8a93454a0fe34d558d4f52d5c4ea295cab7) (k 8 19 0x3929448549aaa329ea5a750ba2aa93df5f2555196a54a3aa7d8d0d2409553adc49ea32a2a2b0f27a5494a96b9461a626697d169abcf56d2fb5519b4534b5a33cc319a9f3948a21235a62a9284ba5550f14e54b945f6ab6d2d64fa1f45409555b5454b5c2274cd34489284b53a8aab369f1d58d1137ba6261cac7bc3c564a99eb952ddd84e99a2256a68952696b4335b66798645152509744f89f9e93d879ca8114e5fb845097e5a9d74ecb03f27675aab1ab1a3247e1e455ca23e5558d3864e9ba7c67cac349022e8a7708eb0f13daba82a9a9296b9597930e54094a3a8e10b24f9ca811ee7565a8c3dccd426aac68a972955b68e5969558a8c56144e9ee84d54ac952e5121aa9c36d18670c543acb5962943950298b2d477f))))))
(br 226
(br 121
(br 82 (k 7 15 0x1956f47361a4e70b02c6d2468a42486936d2a7851662cc973ad216683fb456e559494852b4c4cd67898d25214ad7e2fccf334f92ad2b69943156598fe8dd24a1a57732b32d2573b61d54b68d333ca91ee4c6a6bdaced12f687a36b1a9749113619a269be6ab650bf2d4cd8b9664acbf336422ae95b0ca734df24ac278f695afcd354d142ce1e6b251b0d13336cae5) (k 8 17 0xcd4c47d5152d594335865a9143e53a728715152a5a99a688b733d853945bc552d5489f19acf2ad8f0f94e9ca6696a68952b709b334eb5b8f629cd16192c7599a93b29133accd13a669a2c3229a42dcd332cbf44ceb549120d2a94a8a96899a2366914946d1934aa56a509742fda5395554b5525099a1167d9a7554f58a2aacd3ad155a87ca9295b148fa764ad2166ada98d5466b94abb0298c54d2979165491c56a54d16fa090df59a98d556d05218ad585394c2a9298c552dd68b52fceb055695814c54296a2a72a8a5ab0c2da3f9a695a2a5a50b348a8105550251b1471ac915c08b729cab34a624482fcb74b502c51a489669a20a3aca62b596ec332cd1315425556a75256908c5186539ee75ad4bfaaada3e549456ca96866ad489a2855a5a378d22e902bf2d552e1))
(br 131
(br 149 (k 6 15 0x2948bb0c1525ab8513334c3152a4ab2d0a968a28a68d5d499094955e675514990b7ab48708bab5292a5a2db5851574eeaa30e93151873d) (br 79 (k 8 18 0xbca9eb9adaa4d158513a6294254cf48cb0aa4c544d94a77865c85493bdc27c85fa94cb3349b3ad6e3bcf94854938d17242a4cbd45618b52daa2a045d684c9d655755173a2acaa4b0a296da6165a9e91747d5353d373328acbc9da937d0cb409d64b9de38d45619bc99ac68aa42a2d044ea5b5725eabaaeabb72668a97b61e4e9689d1e52d3deae334b52568a1d652adccf2aae122ab29c6c3b1ea453e66516ae30dd64864e7b8c728ca93144bb8ceb32c67afcc3a32a29c68bb0ec79b0a12a68a8aa7b8d30aa48615955254fd8b926877ab495732d49ccccca4cb477c8490c9eaa32cef30cb733e2a5046f3bcc39edfc758eb33556678c522586175f218ea12d4eb71) (k 7 15 0x29496c85530a12d58f4919a52ab2a4c5c4e99aef14ad115630d49485854b54af90b52a4d2228ba3a8cd34ccb2fca9708d333ccd2acb52fc5aaa4779f254d154a16af925430eaa8ab4461bbf522fccd3e4cb33cab0a1689dec3cd8d12a71a16e3e587554553dbfa0c2a4d2228ba121ac8d22ad9a68d54aaad4eb71)))
(br 141
(k 7 15 0x68adcb532cf92acc316e61954909f2c5098a4e8499ab71dedb1ee6599aab30eaa30ce18a8b730c5d9ea0c5b9862d4a13adc498884df56524c849a266b6cc31145d1b6759e9c30f14977a3e8ca5a0d23ac24c30c5409a2448a329cb34ab367ae5)
(br 161
(k 7 18 0xf714a5093a6299a849a2b71f277a8ccb05a98a549a45d2aa4ba94751537f6356e758971166dd8d4658c5b99ef765a0c2dccb3488a3e49333cab2e89dab3554f4eb71156334d15b8348ba52add061c2836599c618fa315196697909765d17b2e16124262a96897a32a4d954ae518e7b9573bcbf31c529f2f728a84c7d464fe5f2b)
(br 151 (k 8 19 0x4ada6314f23153a7bd558d2422d4db30cf9a2df585099d25713beab6517e36cea2e9f33d262c79c2caaca2e8eb150a94f98a41cb46192a5498ae525a9e92d3146198a7cb4c9d3dcb5aa85ad55454b736c68693e475426e227a98a268fa7ec62fcc317e61ad50638cfb87852b0c6198ac772a3c385523858a0a7408ba37a7c7520c89b95562a4cd1d49d5f8ab2fccd3443aa858643ca4d15555ab2c314a9348ba0d35492f5563545528335314098e36ae2a48a102a2ba95496da42455214b4f77787ba949b24ca168d54ea136315861b28b170a161a62849d64d9a2668714e96a750ea5d18aa2a2a968c5224ea6928a44eaa96be42a4abd24f9484bea6ea08de2ec5eaa293552f69fd8ecac688bd55a96368aa54f865a6e7dcf5454561e30d274f42d3575667a9bc24cd19b2d455cab7) (br 191 (k 7 13 0x3349d1c6759de7ba7c54a0c9ea2b0f09d24ca99ea928aa5ae50a13a90e44d31498c74f90927df249d0f618c3678c32fdc22dc871d487a4c63ae69f19a898eadb3e43de12cf24e2cca12d61e67b0ce1abb2c3a99a7c88343ce55284d99a70a045fa4ec34c596a3) (br 81 (k 6 9 0x72a045d1d4879caa51023954a3a9c44ba626189f395022e8b5335313a93743dc227c4f9ca811565d1567538726cb) (br 101 (br 201 (k 6 11 0x15f47c539275b99e34c974c63e31e6ec693747ee29f1a24e9ee4de12516d70f1136d99e709572b13b4256e2dd861a44517566559528aa5ae5) (br 211 (k 7 15 0x335131ca8121c72906b717e26d6e9f13d3dcbf0e612cf16b18e1e5f92148d9e93b0cb2eb4498e55b90e4f99e61e5417f0944ccd6d8b528586450835b8cd498c64393e67974334c30f61e4193e556ca31ca99e8a972a5af916e629425f8db3e4c35a9d45098a6197ee1) (br 216 (k 6 12 0x3844852743e7a58d0934eaa8aa5ac53448aaca594e54b50229cab228b72fcab3a9c29d2123e9367c9c2a91021145daa8eab2a2ab5) (k 8 20 0x1650e504adc29dcaaaa1c87a4c5996526d6e9f07bd96124da62cf21e939425ab0c4990e4f99e61e5484a266699e285864512e66836395023190e2a5264f99e5d0e544d6e47d0f4f99e61be4284d15b9f2285865f96a7518a618a95fb849f8a12a523a2aaa8a8c32f28cb94832130f2d263d56ca20404adc9321c5b90e9f1caab33cc3108c319e61c3ce50a94555515102639ca54d94724b75a27f3d39515ca92b394a743c54a7c84b3c5ab0c8a21c9f13eab33cba0a9a7cf52d5153b44c67b0df216e55a74cd224d1284b53a88a99f2b30d0f2a5c357186559f249cd331d3f4fb3649d3f3dd06c68bf33c89bdd3130e5655cf71ef4545461cf61e19a4eadcc308a2eacc40aaca90d3154b5cbbb)))) (k 6 13 0xbe893df4d24f5275a502334ba1fd87528c5344b51d6a51a309334eb5513d5251faaa0d8d27a53e2633e3f631864659a689b6232cd7b99e8fc3c18b093441ab3468d64a99ea9296a2ae5)))))))))
(br 131
(k 8 20 0x19a4a953455952d0d1529522a4ef709172d4a5524485855254a62b1c6399a62bbc485575293ad13ad545a81c56a54df48d2fac2a9e66a968a19b3db2867a94d1334953165a334d4b0a16b212a4ef28b17346fa69114515173bd4f4eefab2b84669a25a9d46796a29d4f55ccd6197ea5aa89ed952d1999092ab29a277a2ea4d57361556196e5fa94953348ba927cad4aab44a9c6830d4a40b5a5e4eb5514faae156924ea7a777d23455d27aaa936518a6593a6196e67c547599a618c35acf6fe12e51b14b52a6e29f0cd296420bf90a948d256921455954ac3254c52d4bf25acd8b86694b454b5f25a58546465d2555548669d661d54aad95a2f31415664299a7e27ab50cf30efa7c9c2c52a48da289ddf4758a8c328aaab851fc28c32a6932b)
(br 121
(br 138 (k 5 6 0xc3152bf1a670902950d2469c296b14348ea3e9c2b5) (br 150 (k 5 10 0x24ec333c3fafc5facccb1495654ad111f50d4acd0d1349022ea54334eac5) (br 158 (k 6 15 0x2b2c344ceb4c487a4ea2946988a34da2675b14890f962a3462a26399d6950e5a788d4ad86a08b72fc7544b342ccbf4e8a329d2ad113f3dcd23a99ab5) (br 114 (k 5 9 0x44c2259a296b37912e61d246695226cc544cc32ac89aa4d230ccd44ca92aca1acd4b55) (k 8 20 0x11a6696a1ede4bca424a96ba946549564bca63695c44a96a452d25aef456752b4a948fb6a242a5335bd23e90ed44854a45384a4a4275bc979d69574ed49d2890de52bd08a1d4d174aed219a75a265db8d547da3e274cd344a90fb688f290952a51526899a210a9528e475a56899864512bb987e344d64b974a4a42959d454b86aa5a4a4a5649da355988f747e33950cb2aea1b45172672b197211863dd663fd26aa8c868a42a56b4529d4e11a66692a5a8cd46d16f234cf7c0ae38d23e61875658eba48453848d186a5a2e147da3e1c6264491347f829591f4af5247e628c97123f21157899f698a3f172aeb78eabda4299caeab7d0cd4c4e12962e5ccc32cf316887f2ce922a553262a7a26a1aaee0b6af96a57114a4a96a54d268b65)))))
(br 161 (k 7 14 0x11f3dc9fa62c2a936545d2d0cd314b52a56e759c25199614a8499a6898a4eadc779b663a8ca4b2ceb5516e75a5a0eab7aa8836599c1f4d161a264cd214653d4b59a1df654f451d5612212b724284a8d2d52b943deaa28c8da28f79e93f3de5f2b) (br 151 (k 8 16 0x70afc3950f52896a9c874eb0c709f254b143e6127bad41a25a93a75aa8d12fc8d29c95274ab0d12052152b0c699dec527e849eeb54f863b0cf936e1e30cc772a3c1a266a9c9749ccf6198e19ec5275562aa96a2a9d5f87c9b70944caab855220c7519e61c3d654547bd556acb13f9eaca968a90814854a6691231d8a5a87ba949b24da275aa87bd8d3f6a58d5c4669655298b2d1524a96a4c59ad48a9c694b454546693630ccd3ac9b348ba1d69d344b53a9853bca94854925d4b554f8a70f95267b5760d454561e30c9da5a8ca949e9a28cb3468569abab28ac25cab7) (br 191 (k 7 13 0x594b53153e2d4a92761e274a93ddcb3d1cb2d233150d227a68b3469b28ea2d4a93445d5272a44d1f4dd4952d54336f2a4861c9c31502cf8d6b9866c3d272d587579e88327ccf30c2ad9a618fa36e135718a75386aa33cc31d4e18a8c52765acb0c384ab23459a26f556a52d52519528669c28121e5fa4ec34c596a3) (br 81 (k 6 9 0x1551d5632124e9ef0f1023c952e5055a9475516aa8c9c45a8cd3849b408d649d86384db17e93b0ed636ccf384ab1ad3130f26cb) (br 101 (k 8 18 0x274a97288726cc34fb1a58d4f4ed2726c6296ac3878b3314849a31f95cf419b0f6367ab8a2695d144ecb5151264385d21d3e5590926d9e43ccf618ea70d5430e7a70a5aa2c64274d12d5874917e4e9665389b43c835b8b5314ea4682059a89936b74f93d5152d7c85492e43d3b092349b67887a7487b14b5618c530cbf70dac27a98aaa96a8acd1cc8ca629b44c72a1d6e1579ea5696a67095144a96acd44db617e6296a4bc249b4c59e10f5b99e53b14d11654c61e6797e9d136b5618c530cbf70e9c2cec7c9cf754d37212a2cfe7a49d453863e89a924b4e1516321739eb52a2c25154654934533958425ca87adc93a26db09784936cf21e9399e5996ac318a61b86d793) (k 7 13 0x52454893df53e0a8d123f215254a2a4ba295275a5024f54947ceb554649399e7ba768f91f89a336306da9f559ba3e31469a74a99ea928cb949e94fb2ab68a93daaa921b667cf5554566e3bc938fa330f))))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,true),(142,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,false),(148,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,false),(148,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1.result
