import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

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
private theorem closedC1_1 : ClosedState 0 238 (0x400203004080000000000000000000000000, 0x1b1c4109400400000000000000000000000) :=
(br 159
(br 149 (k 6 10 0xa1d654d4c4b4a46a0a24a19a693cf450533ac94a91ac4658afd6566619722d4b9a0a62ed312ac9ca689527c89dd3d25506d2344c335d4faba6751) (k 8 16 0x509662ce7ab6dcc5dee659a7ab6afc5a951bf93557d279eadab9b5cafaa29395f49e7b671451aea0d7c5073a599af35544d392d6cb496a9995157d35c18b9cd55f49c9ee2a826992734e7b551399aaa2939276993549cd39ed3ccd8b52e4b12bdb655d76ada9626648ab669dc4489a7395464b432ee7b94334c7bcd4b2aa522236bf35ccb5cc54d5541ab93534c45932bca82a9b496d50e67311625b4b6d94ed224b15485997e65d5c8dda533a899b22d3b46ebe2ccbf32e6a4ec8356da66acb332d5ba1c345a9525f966588a954d4354435ae665a7c4fa0c9323caf6d85fb2cb3d58439aeb992f435452724e5b34f362c493b6cd345891aa68758c43aceab9b74f2bd76286d769cd3d5ca8d9eb71f))
(br 143 (k 8 16 0x16335ca79ae43cac699464893268b365b08f29d526992268b6c489a64ac85244d33d8489a695afd67ad8431e447b4c916d8911e44ba1c48a66db45ae44ad7ecd15243b2c2a4c666b025282925c55a28db3344b8716bd146e21c929c56348946af14a449425492729cabaa6a7a1c6da56a57284ba4e43b2c9aa875bb189757c4aaca15c9d191c4a9458459b7732c79f2b695a5d5eb50b51c85aa4a5b1af8f58c2f2e91934e4621d5b5ed2b528a08b59cb3a54e4b791464796db6b106b15abea1858d3ca7122d12d4ed95876caf5656cad96c6f2b75f3d876caf3653ced4582aa62b98b72b0aa14a627bbd8b5344a92c596b311a698cf89e8c92c2717caf15e47b38689dcb358eae17391d3d2f25aa8d0c54a3367152469b654e8757287774389a935929a3632aec7ac6b3aee4b0d62388cad596872bd2ebb) (br 147 (k 8 14 0xdb1ad7b30c3daaebd89dab33d5eeceb31da2d4b12bcb316a4be2e7aaab2ccb96f57c91ab3672b291e5d739eb5c2a4aac487e24669cf6362d8f6135b9a6691abf3d659595bd1bbd8d332c834f5b74f0af6d9969d8cb1cab512eb9abcb39ed0c599591bef627a99d6499c8d9653c5ab5c4fae4a9abc99a9ecb6d8b335e77192a2aa94153c61cceb23dd33258acad4b330cde19b515658324aaca833d3dd339a8f74cd4a2d4a8ae5db2b) (br 123 (k 7 18 0x4ccb115e519321768d5089ca769997f0d3954a588a12c48e2c4aa2bcb132cbb2fcc75124697962479965997e5a9fc2fe7699a5e14f5997eed266a0a24b126751958bcaca61ea34f4cd419894b58c958fe99d44769a64aa914b4ee564ceae1525f96b2b4ce9e32d2b97cd45867691ae65fa9e48d5752d4f599962ccbf32e7b5f14f9592b5fb4cad8c4a634f26b2595aa6256a5afccb07e4bac66719) (br 107 (k 7 16 0x2fcb12361fd6da8a66a9152379068b162cd1168dad456d51529433caaacbabc9eaca3ca66266972a4cda89354ad3d8dd5c99a6aa8a8616b338c95150d1b92e1c91a768d92d46f3e48d5e1c5795370e4cc99d451babdfc9dab68da569993346d2babddc61a664cd2b2578930d7346e9f6f27695a469988ce1c8cdd452aab51abd9c99aa2c4986b995161eaf5f) (br 171 (k 7 16 0xcb196b2a6653c35671354eedea6a7aa8cac4c50e4f9469e8439473b60d5b52e322f6a8ced1b5984c50e29aec731769dace860e5b7a36a8ab6b395867658b332cb91545c9623f41919236b350c91cac2aa0c61b2cae1a70d4f519236b316658a0ccb4acee256a90f665c649585494c6f6db4d4f4f) (br 175 (k 5 7 0x2568dae74f05567c8c91ac35ce9f6727aa1a5697) (k 8 19 0x4653162ecac1af2a8ae6298915ed512326d3b9074f32ca8d0c20cd3a197e958bf34c52b2eaf4cc5aaf68da5691a661f122b492ba29469999c65b2e8d9695b55b5ee5699edd4da78bf28ccbaaaaf0cb4ad5f2f13efe43543179536665453134d0d97933546868dd3f0ea719632d4ecb93db99254cd8765e8695a5c2fc5f29e8654596958a1a5699cc4988fca8af2ade24a18ef7316669c6c596868da5699a9e9f772862868daa28765d21959a762d535ecb9c8c30f4f2b25696c6d335369e24b43266a197e41d3f0e0ac9db8995a4a9da674f0fd9f29f1bbbdbc28a552f7734c49999e861766767c5fe1caf8c8871cca322d2b2bc95a76b332d5232d2b20c37acd1a1b639906550fc3395f31256c323943545872bca5a76672b88b48c99cad4e4ec99a8a6767caf3b86594e30e575128a90aa299d0e5f67))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x4002010040a0000000000000000000000000, 0x1b1c6109400400000000000000000000000) :=
(br 104 (br 97 (k 5 13 0x12753d2b465ca928ca9910e5f891539d44c9f489123175328d11aa1) (k 8 18 0x9918c8d2a4468ce538ee91075175213b52241142449323191a2a25d2655214f432ef19132a94894f47c46eef5719ca7c58dc19c63a191a174451449954d8c06746ceaa292372a4a915587d5988b1f56b272c6338ae3b8992a52e8c8ab114513b4489425a9d64e4b08d488975a97e5d9421d48d539661225d11451549544c927464a90e555a35225f1665484692b3d08b4bce258ec21d58555545a6d64890ba5fa64f913292a9b19489a41ca9155848a4aab5494e1d45d1f56a28d21599cc509463e88b4c87ca32552727cd8ce522d6a23251ad551234b35d853ad5512657e871129c9325153931895a1cb3cbc95a728684719e87471dcfe1223a9424ad64244a12547f3ace42e9da91a664e264a10ca4aa8c4c9f345a885d494551d451e86acad426686958c8909745127a4aa6552af)) (br 90 (br 84 (k 7 16 0x1b73d2646305997e4325c7f1286f04b1fd2e93d0cdb0f638a322c8ca252ea44f9122428f639224a6a4a4c85f9167729c3dc9d22b10bb3791f4640892a6d94253cf52227a8c9bcabd087b8637291691c6872589a4494f90378767a8ca64392252e4594e3b89e92a5187299224478fe51ac5ae730724954d1ad62348e27d) (k 8 17 0x37a447d0d287224570871b83e4e55f47112d70a6cf5259fb023e579566aa4957624b394789715caf1124ca1c44b5e864950d13f22d0e579af43c48e528697c6ca1a5eaf3def62c45d1a4f9226da7f069226aa5d91e2b2769649e9da6910e6ba646d9da89a19431219e8722549776912b49a45db69c42ae713a9da489621c459284ce8fe1c94290ac5653b67211e4a922b1594ed0fa3f9daa17c91f16221df3430630c6519c9f23f9f51216c871435667a1c8ea44891769c533350fa4351f4f6b2d48751856549712bc8a12448687290ac40e5414972e91a7e693b6722fcc492176d0c7d449594d4b4974ed48c728e44ad1f38eb238e865f91d33270db1bb7a4ff122969e9633529e9fb6c99aaf47a184396261cd4db5f8755953d2c4a2a676128775352589f3575344c97eb319)) (br 88 (k 8 17 0x13e670ed9b5644950ed2849bcac6a6d14585394ac842c9f21128cce48c8ea99092bed866a232f94847ccd68a4652708fda533449325a5f28ccd5239289388e9eaca7da6a70a3339282998c23ed852a9127a7d9459288753521579fc21cfe908555942d2559aa472524a6c5339a9d448d35595459c86a248ba9548a2c273355949aa462ea55f627295cd46d1a50d254fa255160ee9135e664e54da088ccd52392aecb98528d83e9749a8fb7516647c692da654d0d3451b69188d9b5759ac94ca1f5451f65d28b755345391e458d64f93548d22348e6578af23c9f6bc94aa1b47d0fa7d9744907dabc93750b26b966994aaa44c84c91b30c4b7d0ad2f928bb18c31e3c7f0ff7921d4d3a92515e7b8ac30d1e5dcbccaa3) (br 76 (k 6 12 0x468e2518f71a47b4acfeaf30c075464295eb30710e8ee8c811465358e33d0ff2f0fef72555e254a33dc4a9471f0d67b89a695986f1343d10a9112c5f1a57ea9) (br 74 (k 6 9 0xd29128c7ca72bc9da7dabc3b4d2b30917c8fa34aec3d8558f6857086f4cc99aac7d2e87d27a2127a3e9751a6c438ac2bacf4d2a9) (k 8 17 0xfe468ce3dce293a44a338411492cd4e52ab216a5122caf21f676966b21f75f2c292cd47db85f228f974fe72af0753853d9c88b18ce123512147357cb0c1cb9710b55605f265d3f9c8e534acc484912bc51b85f22486b3dd213487d22c3abed2544aec3e8ca4295e1f6af2ec48925578e65987ba457e6f15e5f9f6632e81f491329ca5d1681aefb2eabc2eafd3e4cc48c94bc9f69284a449f55624a5d1945c512109f2176f27d0f957966d72284952722cba91166d7288929ee51aecdb16311492978fe7ba42af125534859eaca910b37288aa28d6536a216ca09154d449f51a2447da829294e14e853952548cf42290ba106f48cdb92aaa4293ed71ca7d07f29d45578856552529c8b48d94d208abcd1565055b0aeb350bb249352e994979b651a15c2a9))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x400201004080000000000000000000000000, 0x1b1c6109420400000000000000000000000) :=
(br 141
(br 81
(br 84 (k 7 15 0x262a5384a1a1c9310ebb1775b176ef4ac4cb5ca71de95aac4bc795393d2fa44c951eb1336909ee5047d29cb55e4ba96a42bb6da14c709233d4af4268acc174de4594e1bcfa1f5324bc173bc95a4a9dbdc969229749d4a11296a95aebf) (k 8 20 0x1ae7194e5fc34529425acacef1ef251865f966254e5688a3d0d3549c939ee59bbd4a5a9620ff55294d1e48a12c4d10e298a977249c58bbc6890e7f387529921a9ea4a779627092757d2550d3116a58bbc589fce14cde42fce33bd25529224a893509c2588e52c4b5554778fea54cda4778c39282cd4a32b446d39532588ef1627293268cf5254c6f2294b126531b48e4a8a4225686a4aa5334b5a0892a9475d4a5e589c22943f9ded14c8a54bca12c4e1266d2491627095534532266d25905995e618e5424954f4f4e35889138cbf2c54a235a23445d2448d294a12c51216a559665fa3c9127a92ac44d344b221a98a95333915e539666188b61ced30d4a14b79256c358955689e4346561a32792a62f9))
(br 61
(br 90 (k 7 14 0x551fc711725d12b2ed1c3926a9392eed24cdb1327c92b29c7d54abe1f66a24a95da5795064f550a230caf1c87735ce32e8a738dda38db6630de29d439a94f50dda50c9aa5efba38897192610e3eaa43eae47ca26da06d54cf4530b1549dce322498a4af9d094324b171f4939c8f951ced1c23f87276a64b91aa3c57e9e25d5f45e8650cb30d6566baec29d17a1952d1) (k 8 19 0x8522ce51ae3e9c2bb2be45e86b9ab6959de3b4913847d27a01038a5525215da49d479e9a5664baa4779c211e34aa566ab29c99122598e653b44cd08590818d0a32a6b21548428eaa13f8a1489326899aaf1393e5424c9a2c30631c8f21d5891c499aa869952318963ca14250fe90d54344722e8d6eab28318963ca1565328a0a4b3d25b2f2ae48b349ec866a4f54b33486a7a71a572f287174952629ebacf471cbdda35ce36dae4b292a7282a6fb2528695b9495378a907f24532548bb993e53924a718efb0ada95a7b6927b219a89e97495a7aa1a1a1d5329ccd4434eb651ae48a724ca5495b968e14f4335c4bb8db6b1))
(br 66
(k 8 18 0xd322cb312259a941b49159a64950fb11d5eab0f7123177d891539ae0b648cf5750693f8ed4b522f727aa6c8566a91f244932cd0891e4f950849a9cd72cd321e52152b0c599165587d4c93d0e4d21a5b63946d9661ccd736cfea9245215299abf1ee8b8a74bcc349517d092f4fc971f7ae45f8a4bd2b435430cbe153f4ccf495a1a2667bc527a86a567da5a66aa3a56545065686a86584a99e95f90d549ea1b65a39434353d6959521b6516654a4f1e1fc6d4849155c48aaf65496464f44854f4315ed7122bf38db6092a94848b2429752ae4a39ee2cc9512e439ae6326686272bc973433889c9db0d1644ca54f99381d57244932931337d1264cc8c22a42a57787ccc49ca8e97bec6da43434adc21eeb324cdb0cdd55255344918cd222891289333d2e24cde4599b63914a892c270a8252bb552b5)
(br 56
(k 7 13 0x224970bb334915592eb917e6698644972a508735c7d5d868aa3254f57e29572a91725594a54a7a6688d619c6a10a521ca15c85224ad2284955a4b2448ed29552b506ba5c9122ccd5c8b95584bcd44aa94ab5f9520cac69ca52a456638cd7244cd57852afd431b50d2a43697d51d233b52a868ed54e6c9194a86d3423d664b91661b956a99)
(br 51
(k 8 22 0xb92a4549f2e50cd5c9620d2a9344b925ccd28576559860d268aa4cd25cb6166a91cccd09866ae44a34c589e46e3945548d5c549a55c9f2c48f94b5229c9b453d2735cc334c91ab9fc2446d9c8a55c9f38d0b12fd2a3bd315293d9a961536ab211251ae6daec49acca7549424945f912a51d5724d4afaa32538cef58da45f972599355541ded13364b8d394a548868e34fe0655c9625f94a971fcb314a8b12a59abcba8da3fb0ea90ea52a445894a61b96d21a252962ab1a6bf131c389e729a2528fec324c3692269aceae99)
(br 46 (k 8 19 0xa90f4e5116669525b0a9b48d1c69b4698a54b916729527f156284a52ad2e7299a2fc9354967571622faaa6694a688755c8fa910ca48a562d29c9433d50c50c9454cc52b9f88b1fc75e18ef494a14ac9ea4a95cff5a25d4daa88b394a952ad46bb16ad9de718a1294a91d450aeccd2721a9a250ad4721425c86b35594a52d49514a4f56a23b685dda45286a689fd210a91de1aa2c5b4c9a2b5328bb1769751d276985d92e6d8e649aa45d9263995661a345aa6a4ab845fb4c49bbcc49c2be96230942284b23c9127cdb44c4a1549125c8b15c6d234d327ceec98a862d67a92925778b5296dba10d32cd3253cbf5c9f2351424b956449326694a5f962263255c9a414a3d549ca5d986d1ab81c779b0a421334f2cd6db497250cbf595c59ccf4c190e55e7aa599a7bc9454aaaca93d9aa4afb1529a9a7310ca449c668bbd228f) (br 41 (k 7 14 0x29487484b48ee50e245a92a52b136d17269344ada86a89a39d0ed549f24497224c5cd8c4521c6bc870e349a361089c4879bc947294dbb49f34d1525a8da14db49f24916c6d349a3250a125ca52d57229df2350a735d6a3c92e5d9a73915215e4b916492a43d396d22fcb32a4da2e4972fc932a4b3ab8af25cc3294b92fca93f8ef1ae399c6619673f30e9ca3c4ba9b552956a99) (br 36 (k 7 15 0x1224391a349a2a925ca10e59c917b48db29c8b1a5527cac4cd08a1a8a73a94ab910d3e4a958a7a978ef1d4b12947daac357b99a4a8a950d0eb514a545b669afc68a6286a4a5fb0c4b9ca699a25094a34d4e559521a6b92ad9a34c95ad28b2ac91578a512ee35a8ab22d7e51d5b26a93a9cd74aca52fd8699) (br 31 (k 7 18 0xda468fa5faa4792e4d11a42a8fa309c22291a1c8b1234b2109a2348f236df34d1622c8a5115727c8a5334b134869d09a3251a25c8f2350b13a9ca4a891529a206a308ea3e94ab1254bf5ace4688a92bed20dacd3947925c49aa6ae04d5344a1e8fa66c942c64a9a9945895e75394a5488b130cb93f87ba4e6bbbc4a9fca91664f46538d3947b856a99) (br 26 (k 6 11 0x2d46d162689424a91a7909134cb59c964509a44bd357d8b598a4af91a25fae4668f24b916578e55545897335295222c4c32e4872fcfe2fc7314ac3122b3ab85fa867f14aef06547b856a99) (br 21 (k 7 14 0x162468ee5faa4f9344692e4c48f2108e1344211e475bc98b3bcfbb49f34d0872fc955a8f25d9654d52269ce45a8cd368cd3e48753522294cd2c4d221d4d3e469d08d32d67268c947b97e6698657824d6a6197f7958c4597e6b9868716c5a9ae4897eb3cd8b32acc3335ca16c8718655d1cb30c3b18c343967351ae59c8d620bf3f9a654a943f96b471225ac8e9a99) (br 16 (k 7 19 0x952a89a3691b3d1dcbf34469b0aa4590bf549e47da62f92e454972284cd2e4d2d09a32513548a42368bf5ace42fd2e668971e4cd22c58aa4b62c4b32fcd122ccd17ea9368689d45c9a26508f589523e9a2e5295220f721d2652a469a962ef0e45992a1951ee10b234aa56a99) (k 8 18 0x595552945288a709f268ad4589662d4bb34e1a56cf753d5f7d9de544ef3dd4f98a7a4f65e1c2b5262a5a6ce454912489425299a588a52d4b19c939d085494e5099a6d19a52b1e43a4452b1243ad70e688693e4db684d1a6c944a9cac089a688c31e4b3186509564a94a5cb34a92bef60bf328ea6ba5c3d394469ca8b29472966a92bed22c458b34599e4e510e5897e9705b345665faa6ae5352d4c42a44a1ec94cd11a3ea5a66cd5550dac79f298af2a69a27508d598fae5295221e46b21c54afcc30eab90eab115258a54e53f8e11fcef126778935f9ae535c6619562fd673f1de24d3551ced9feb47792ea6d549a9ca1c96654a94a09421528b2acc324c548c4a1c3a3d6a9914a349a21235890e5fad45aa558512b654d468a82e51f698a94d39c8b32c45a963396854d3464a17)))))))))))))
(br 146
(br 81
(k 8 17 0x4c4ef27655afc52aec369deb114d589424c553a5296cd17d4bd624c99a68935344ab5283452b2e956a554dd4228ea5287a66855a943528475baef427375a7a5e77eac1db752ad4a4889966e6430e6bafcb31665f9571f54d52156a56899a2a542554cd256a934495a94ab4c9635114e9387694b2735cd6988d721d8623f6750d774ad2729cd72adde8b0f909b1f3bf021ac8b2acdb478d7318892c48730ccd5d89130da2e52626189d9566b5ccc336e4e20ca7165695e4f99786b4c63eaf1124e4f9509324645fa249152973256ef25d624ecad8d62edae5cd335fe1d52f7)
(br 71
(br 84 (k 8 17 0xa52143e90a251b53324455c6d4cdb62449945afc7d8db5faac7d8cf92e7d294876db1c438a1dc4489af893e4ba0da87284911f5da2e48746aec498439ae49bdd3f2e228cf5792e8727c94a44ad4bcb4aa6891296c643ac44890e1c93d1f6875986f36ca54c57e29c9722d722cc5f4ba428ca6dafc12ae4a5b29896056176832a469121c7d29562690fb52e5e3ed4b9e9793e491a6a4f9f4a5588b31eca1aed0e56cbb10f4b5f88b97663974b126af92adb71f0584ba5aae67a2e4a5978912957e2ed0e294872edb6d1) (br 104 (k 5 13 0x12e4698e5d89149d66539425acf47ccbc769265a92e52afc5a8f65da1cdb) (k 8 21 0x9122424ed33343aa455626a8caec6396c7322c46916cd26a8ca453e22c9121c0d66d2151a44922cd5382e9daab3dcbf4bae45f8d31fcc72445c6332312c9cb4a4bd1a4cd1f66aea3ecd4ed24c5f8d44898e755ca643dc870651847541a3e9ca666a2e6fa5bc7d919264e42a0759aa652324c421321abdd3f154722fcf728875244b894b72b3211c7f0e4611d51f4e66a991572467e7bae4ba24c89265f2b50623a8cd2d5328c892308d2448e2488336caa8a645a9b65395661a24b99a85f8ba61956891a44ba8a5aae49986a9418e4b94c4bcf436d17a79ae775c912558a1ae4890d2cd245761dc52a249acf56a21d2f33586a11b62868cdf43de32469dea8c8ca5232dbb8b5a10f1f0915f551d2b7aba96321d6b391669919ab905b5f71e43967199a9392e61a264694e5ca2337d08bc790e59cd4399163eb6df2b1)))
(br 61 (k 6 12 0xa90a9aadf45c96adb1bc54986ed1526d9127698c4d09a54aaa5552f134539decd152f7498c39068fcd57d1624d19b55259a22c4cd554d13792f3ddda99) (br 56 (k 7 13 0x2d4a12a4511725998650be466a3454986ed1124bd913361a166b2934893b46954a9448dee4b86b3edae8b9271daf733434e76bf298549b47299a52a445f9fc768cd528cdc9d145fcccce2e4b51f68752c5496af7334344a99d93bcda965455f958cd558ab24c33a5eeebfab8529525796a8707f5796b3d1525296abf14acda1898b5ab089aaa9a37d294a5a573512e69952ed48e5e99) (br 51 (k 8 15 0x1669348cdb08b27c93224ba2e477469da2acaf2ff0e3b4d2a905d06f9e8c28d1d6fa2364676a8431c975c8d2489122e41c9da44c7c48e1c6954a9421aa5448b25091a1268d1a572cd0da2d9223fa8aa1aae2bca10af1fe7e68ae43456663aa48c9a67793e7a12c5b1ac61a2cfb23e9fd2d0e06e488feaf31c68b0e5e244b92a5ee3442149155916a95f8c0a33351bc539425797323214e5116a566825434a939441a3e09465b190e395662cfaa47c832cf8699cd477b03231bd6299) (br 46 (k 8 16 0x972cc5f912559266393d225721a55559aa4548fa8b8b3a1a84939de5958d22d3d54ad45c912cd10d115723491248845a24226e379073514c46954a9453d234fdee2fd2e639ae56cfb8b93f134d13dc7da1ca5246cd06e91ac49d916bf0ed34d23ada56295f7a7298bf1a65fb0d3114aef1a6598a9528b13349aaa8b512bbea6ab14f4cd9f9ca688fcb4b02aaa7e68836b4cef2a46b9fc7e1664d2773f554d12c8b320eee170bf2ccd79d8963593d959f653ab84ae7ec089a31cef68cf4546569d91655afc9ca62a8d2c5c94a9ab342cd81bea6ab1a189366ca55e45f96d23534586fa9aa4676cac34c7320cc3438b6a6d2c4c569be9a2529db3b2aa52bee5e99) (br 41 (k 7 16 0x449de54a4ca510e52a5e66c8c31cb52fcb62a4f9bc9736250ea6b6c29cb32fd5261942ed1a25547da56379165b1726695e549165a98f6327645a1cc0a7eaaace6a14eef2a52653c1b89b574bc55e5645cfcd1918fb1ae41b34bf528f72fdda99) (br 36 (k 7 14 0x2a48d3bd51117669625fa649f89a2a54a14e7797eab3ec7324652a0c52b0d325dd5c48ced4c8834ed4b4acfb1f6c32acdb2eeae2b2725c9f26053f344ab19aa54d4ed4cd0c6d9da52923344a517257bb5332f) (br 31 (k 7 15 0xef0a25f8d246aa41dcbf2cd529c8d230922a50ea2fd4a91875295b6b90a5448b246972cd11f49e7a06b1a552b31126bad48c94a93ae4af7b8a934c8b5f877a4c5a89a22cd52318ea526a52a47a76689fa2e918c7abbdc95a7655916bf1269aa4652b3726116bf14a9ab368627e6894a5b1da9194b63157792474d9789fdf44d3ec3eed25a93f1f3812d8e52a48b59cd56299) (k 8 16 0xd3262a93bc26b02aa9a29f9811353f554d12c83692ed33bc49aa54e2acfb2cc83bba64296963b67a284b9ae5b614ab95f99a55d5f296870699acef6cd269a9db3d11655afc3bd314994a9ab34be9f66066ab14cd0c295235c9f21fc52b4cef27eaa9a22447f31d339a8d3529db434c8d4cf9862a6627782a99b892a69dabe6b4c4efa189d9ad313bca5a569d9f6234d3618bf346621532dac659cd4a577d5d3211254a9450bb435b6d230ef625319a835d0d4a76a4661a674e36c6387da66ae6b0a54ca46ef14266954c3c991731cd7262619de1a63f9ac69b0c7b94aef4cd5efe2b1512454a508ab36c935492336c8d152a55c8a936ced7c854a4c5494b7d256a59f7230b654656a59f73517257bb5321a29a94a76a65793e46b2f))))))))))
(br 151
(br 81
(k 8 20 0xa53e4b117e619626d10e3d14b8d33430d6266932a28ca689523bd2b5292b751625299a296ebbd1766197e77eac1e84ad28a9ba99b99142589524a83b73b2b528ed344c3176588be399c266987792c242a724519a4ad8671534621dea521c52aeccd12e3999abf2c495b0c3f5114a709227690e3b55268932538a5588a5244d15f85dbbd2b619e436d4b7184748c831ad4b5394f2a2d1958712363eaf2722974357cef2a69a2a45392eef257352d8675dc6197f5715c61a5ce21872b52cbb4ed0ee50bb77843aa5353be3f2d0bb2d5337794f3b656f7)
(br 66
(k 7 15 0x98e2539186529525f9725a96c2fd4724ca55652355879295f635b7d4fca53b6777908a4ed4b4ad439f8af2fcf22a293df559aa872914a952d8c30e562e4b5295f624ca59d84b554793b4f6870afa39525a97e394a95290d2a6b22953f91d3427aa96da7610e41bec4b2ad3b14e53126894f4775c87d45ced5f8ab2fca5335864fd4b3ec939de49bdd6a8f)
(br 61 (k 7 15 0x1a345395552d43c9a24b1ca4a96b7d0b1268f2aa8973514e5496a9316a38bb43dd223f9ca4b87c92644954e511249bdd6a2d54e53c9558c4abece5126b5548a92967bad58e50c98887a1dcc25cfa708be3450f1f3bd761227099a2fa4f350be93d645d99b475592d34ca29a6451a6752d5722c4ab4ed4b1625abec639caa73bd868f) (br 56 (k 7 13 0xfaa9234e12845148a3a94a5492269ae4cd23e3b6629eafc5297ec30592a4892a93b52e7e18c6b20dee72ad471a9e61a8630cd13b6561a652ae4a913e34cfe48abcb57d8a92d49ca94ed9d8752bcb52542a56aa292b590fb351a3231a25492aa515e4aa4c48afd5699) (br 51 (k 7 13 0xa7334bf30cd3186499db3b14e71a3edb26258c878fd2c5293e4a94e558a558552fb0a99a8ea2355564423c1838497a798643a768d36eae30cbf698a920cd132aec688a73b9c65f88314d21c9ea7b0c54b44ed95858cad31186870fe5496d4da5852ae4a72aca928a3f922af7d872df4a53b67699) (br 46 (k 8 16 0x1a71f50c48d83a79bb13d86689db2b0a534572579525896a4fbec21b27234a9be8a9529db3b17e448ef384a91527ba7f57244d3bc8a79dd2b20ce32fec6224e32fcb639445514b511241a94bf48e9aab0be69869a7b4f1a71f3bd435d83d2fd1f3bd430973dd2247eaeabc594f47d4313da7a1aa1a3e69aac5097616473abb063292c12e9e7784b49d1f558e65bbd87ba458330c439da8b986bb21a8fa877b358869c6a7a8669df4a1a94ed9d8549758f9f498a3f173b4d16d8874ec5290e669865a9944a8a93c8b5162a97b857a8d5cb08a57b8f29114f58572d37d8224d15c96a58bece32fd1f50e968f) (br 41 (k 6 10 0xb52a4d30963ecefc192625d86bb1273b13b2fcfbab8ca69b6c58a9c0d64f6ed86a79a276866ae49f2c4af2a4b57d8ed24e7699) (br 36 (k 8 21 0x28686d65212c69aa7ea5a4331263695446194a5e4b62ed3b43959b196726ab7d0e43750b1ac9359089fd96625e531b4a7bc50b2ad3316157934533a79c65f89dd3d3f5161a779355154b8f96517f59a1a7bb123e86a6262569566c62ed3b4390d59cab98e4bc7cd12d9455a6439d1ca968fb52d3b43927436c61d4b5bc87d9de98cd6436123e47c5abec619a2ef2feae2d4725853d4c52231d4e69ce43ed4b564961c94f9187d6d94352d3469ac261a9ea185ca3c79294d17d8cda468309e1394a259a2c3958ed5f4c39d92b15248a3cd118e4a9a654a955699) (br 31 (k 7 11 0xb92a4d11a45a8ea528d21e50668d351f0d22c8b1254d13c8d15c8d43a9627292a6893f3956a4d527529a73915695947152933b4a5dd8a794aab4eca79db2bb185abec34d4aabbc83f9529315272a948a4ac3330cab24c7d956a51f6a5d1c959f6a5c8e9a99) (k 8 17 0x1e4b92a4d1172329a40e52336d62229c2468ea2254a2c4d21e50668d351f1c68f88fcd545294e531c9fad6ae2d472538afbecef1c31f4c52238cbf69ce42a4d38fa9ea18e12a4d13b4d3123419c6c1d3c58d4d21c9e53762a79a2c395852ae4a90d33f922af26a4aac4b57d8b52bca9152a53b6760699d4e52d49525d1c72acaaaa8a5a92b5915e25c8cb18b6ddcd4488a3ab34d09e48de45b3f9a654a9556991222c67231cd20d661af2b13c8b12d5f25d5612fcd15c8d350cc30915796afb14f3eced419a60e4a512d872b4ec16c453f9de709a61fcd3bea469a8a688abc9fcd352aad3235))))))))))
(br 156
(br 71 (k 6 12 0x14d1c450cd4450d322d145fa949539424dc286a6a2ac439f87ca45411ed1621c473bd4172ad40f52d9aacaa29ca2fcb331cb12454a4a859a94a721c91688c32c54216250b956aa3) (br 66 (k 6 11 0x15e99966619e4631865f9563c912a52449510e9395e52ad4cb8af30d3d3ca7e10d498ba91e5c48f0abacfd721c33f5a94a99) (br 61 (k 5 14 0x30d75514e506b20ca73a8dbc2acaa293372ac491254d115eb50b524cedcb8f239475255a299) (br 56 (k 6 15 0xbf34c911d4489a6a5254e50fe48abcbf89150686396ae52ad4619565f8a0abd2a488891ac831bd413b43caccab262bf119ba9ca98abcc35287918cab2ecc35083e96ca1089529a2af22d6aa3) (br 51 (k 6 12 0x7526aba9ca29ceaa12245d8f28d24495344688bf4c4fe468c6a503c97e57b4451dd4b1a7e3c88b353a83ce5cd1a28b13453f4a8d1728891fc3de325fb4d4a99) (br 46 (k 7 17 0xfe63b4d9908d384ef2786b1c8e114c39cc9971e4a54fda6345237f059ebc9e31da648d0c1b66a1eb1a2294a4aa8a7296b571120de831646b2247d22d624892a0fea54c88ca625fa95861873551495509da294e5688af22d6aa3) (k 8 19 0x1b4639a6751143d635451a6a5254e52d49a88a68a8a5292a7296a1632ce6abaa8a7292ab1344b5296fe3949534422ae4b52977617eab16c579ac2fc472d8d75b3066997e8b1a2fbd388f9f69160c8f9f6d31237da7757c98fc9e962244b5294c7b18d12fc5fd8f1e2d4d129566254a52d50e2545acf48b430c33a83c9767559545395622ec7946935515224a871a325f9e532132e5254916886130cd117e599c67f06b2ac834492268a34255ae5f98d4a294d114a4c9a2e514a68abd6aa3266c9a824f4f7aba861d896344a52d5f616a91ac4bf3de7660d4114ad3458752cc3a9f4a12243ca34950f2991ca4ab4422cfe3451a2fcc6a50a545ad54653)))))))
(br 140 (k 6 13 0x11248a94cd2c45292a66984528a5a7a64a7a2c2bcb12fe9f8716626562a7296ab94b72ad4a892b8f93b36e4e534b56268ed1132ce85e3899b57d6733) (br 124 (k 5 9 0xb5345331625ac9cbbb1693aa23999a2ecb543c7c5d97ed7) (br 172 (k 7 12 0x2847529ab1166588bf2c516346a249d4552d5e72a642965957945a89ca5d8e45356221d324928ab29ae2c5162ea1ea95551b5454d49533817aecb1534b372aa42cb514869e4f6f22c4b32ecbf99850abca91c4bb2fdda395a279) (k 8 14 0x2bcbb2cca514ab134431cbf4a9515954a5054f6696a588d756c7b0ed3ddec6897eab4eef2584593442adde3f9c379e482fce23fa94a12d4b1dca6452a6a3890e1fc485573968f3d282b8c7c5a8ab52bbef28911672a5a4b4a5a2ec2c0843cf6e2988e5214952fd655554b4f6a217f2d4cc58c84439c33d1652d53270cc51fbc933484a89cb3d47c589274b6c24f6e2a8e6772a90d15794e5f9765a8a6d55810fea534532174baaa2579ca990c8bb1666698e5fa64b51c82355e5f976a5334a12d4e11a29924832dd4b291276cb46da97512d47696a5597e8b12e6b8e648b95522f29922ca71525d97eed344f389))))))))
private theorem closedC1 : ClosedState 0 238 (0x400201004080000000000000000000000000, 0x1b1c4109400400000000000000000000000) :=
  (br 121 closedC1_1 (br 101 closedC1_2 closedC1_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x400011004000000000000000000000000000, 0x1b3e4109400400000000000000000000000) :=
(br 137
(br 143
(br 165 (k 6 11 0x335235b97e5dce45b976afc945d8ed4cd17a18e545c7d4ce724e4afda5312875592b5c1ed163e8a92c4c89964a76a6657c9cced537bb2cd10cb48cabb58a3ce56e1da55ade4ae3) (br 153 (k 6 12 0x55a6ec72dcaaab6ab92f55d5b70abe4bd434e6a2664596a29fd5d6ed70b76b861672ad264a32dd9a2dcdb6898eef0afd5c7b5ba4a6b835d575f2dd96f72a231e5ebfa4a53e72e3) (br 168 (k 7 14 0x5b4c72ae638e5b19664fd814ed8913dab8f6554a5b6dd5b5396f233466ab72a31d671cb79c3a6432cef51eae94a7636e5e33aba95ac3cfd294bde63ccefa19632cd879cad450d394bdb60b1abace5babc5a8c2bb22de64fd294ed397bd3c5b9761edc6658b732db616b57665e6d1) (k 8 17 0x1693953276a4b3d4dc1e6b9d3d3756c494b56d99a5f996639af571c6b697e6598f6316da7a46acab6f75b86896b574ed5930f5b778b51ee63d3d5b2af47708c755c8bb5ccb2deabb6c5f9aef3a1ce4919955c4e16d9de6b86bb857b1ee6baf75518e6b9a2ef0ca556aeb706555d6e469df692aeb8ad33d0ef2dd57b29db31928abadc7bdb44f53192a9ee16586d9aeb724aada9e5ab844ec9968a4aef9c85baec5564ac7272aca2e76b5c68bbe864c4abaaab49431f6b2394b19cd3c6b9695fa862e44b9956f2528656dbb66cab2dd7e6bc5caaada556d29c8b11d6b2b5157272b55bb45e73f))))
(br 101
(br 123 (k 8 17 0x15ab13b42fc8f25663aa6b3abe999bed617f5f2fe5f91f6b29e5fa4ba1408afcceb2136b6a84ad2d5daab07f59ab2a984d9a6338faed6867687092ac4ad2d45696a9943d1c5dc874fd9f13f8c9538f1bcbfa9854e3cbf9d88c8e2469537f17c6f2673f2fe8e9313f5aa4a22c9d89ddad59a6892b0ad49fa73255888f31e6f07d2e8df7d152814c88b1bcbf4fd2549bcc4ca8a509621daa12c424e4a94a62b51269943899aa4284895a932873494f03f912955f92642a6498a7eb513f49ccd9a4fd1b1434f16af35ad331ed3661492a62a95655eb7) (k 8 18 0x36c2c5a6ed2ecf31a6a8a728da7ee314211657a5525588875d8a5a8a8dabcd32369996aaccbc931273f7184ce6e3fca443956ed25ee36d8e379adc9f8a1cfdda94853e7eb1162ed6985d95e69cfcb72325bad4ad7193f2ece34a5e628e9e9dad30e1aaa6256b8cf39bafc6655717f474de522dca32ecbf2a2ad1364a4995bad5c669b1c6188b08b4f91e9b8ab30cb79f8b797ccd2609f4ecab99a5e39b4c6707399cfccd28c4aabc1fca9698d3518751f55f2530d62284ad2a424d6f3322d765145597651ae64116e534ac8913f3aa4a2bd0a2ea9f97671129552ecaf494aaad0a1264fe9789520525284ad5d95e494af51ac5dad7))
(br 157
(br 121 (k 5 10 0xe39fafd37070952b516b6b2d74f13970abf255f8b5b85c6f70cd7b96292986d7) (br 141 (k 6 10 0x12f71afd371a66892522cd1485515d967718afd5d6799bbc5589b153708ad77936932a6ab5f90ef7) (k 8 21 0x16ae3157639a6f73b45897235cc799a9e38cef8b8e35a8ab34cef1ae779c67b8bb38da7451ee4668e57d19768b57188ca0d8758cfc7b9a671d2cc39ef33928d355d21a192f9ca3cd11a6639c6afa9e515ee35c47b26f79f8f7998b4cfdde1c663a5299bbcd714558b4c5f96243bde7228e6192577a46b12729317eed1726692569bdeae27fa5147588c244d14719627bce69aa1863a66e335c5f962d33b65e990af97a669b85d9da8ccfd511b47902abb46f30d17485762ecf3750875d93e5f966a9214cd2668b2bdae2ed8e2662cca551ea2bb4a4a8916b1778ef4dd172fc92a5ec7718d70bbaba7e9998e5fc945f99b397bab424ced2ecaf0bb92d7c579a666cbdae126d72ed7e2ecd363a6e23297b1d3771857cd3aba67254e5eea3)))
(br 87
(br 171 (k 7 13 0xa9142b3bbcf335c698d35f8e5619b6799256bac415a5bca51b779e618f294947d6ba4c35cbf36cef929862dcad2fda22dcad8b9e6bb0d324cab5b9725a9172b51b5d9a25f9862532f6dbb4799665d89cc5c4f5318cabe54bcd7e9b85fc94ed6b8a316e51aad8ef7) (br 192 (k 6 13 0x98a6f6b30cd127e9badc34cbb36e8e18ed338e963de5698ad2b18e32c4ed9fc947b9df1b1ee6ba7ef3) (br 178 (k 6 11 0x28e99778f7a89a63dd473910a5a88b9eea5214952d672b71ee8b9aef327a16ebb2c67e3dcef9cc943b66e7b93f53ddf1b) (br 206 (k 5 10 0x45c9c9799fb8cb127277a9e9ba428dca55128aa8a369ca6ef727e90aa2ed) (k 8 18 0x699da8dcdc698b7344ad4e51b5d97e34cbf71cbc5b9394a53d92a36ef3cd1709b3bca95fbdc5ad328b97676b5ca28d73bc77a9f3d1ae619b6ed38c6396ef7928e35685aa8ab728e421c7252de7e35cd316ebb3de721765892643afcdb30c7bb5d3f7985db4cb75ec5d9db3f233634e65e4bd373dcef8de3c6b8bf30cdb3ccd7588d74988dbbcf34bcd75d88dbbd2f2fdc64bd1b35dda2fcd77b8b79de638ef8b9ef252b45bc853f22e9fbcc2eda65bb2e9fcbc3dd6e779a7391ee77c6f1fc70bdcbe8a2b6d331d3f929e63ccb77b97b1a2bb3de722dcf33b6424dcf73be3611a699473929a5a9eeb0adc8bbcc7bc9434ce33ccd7a2a732f1ee9bc6ee7b917e1768dcbda66193946dde8b9e62dd834acbb2fdee45cbb3b5ae45cef3dca326eb71c6ad16f214fc699ee5dce428cb7a2a732f1ee779871b22e97bcf1fab)))))
(br 80
(br 185 (k 6 12 0x54946d3152acb6c4a494b6d6e589724fc8b618bb69bbc295a679cdc618ed69c5c5b8ad30c8b3b576d71a68d96af7) (br 192 (k 6 15 0x252999a6224ad346ae4dec2b702ee8a99d852b2b5ae639b62254527eb2ac529778589765bb4cd77bc94699ae44a8e26cad58a5235cdb76d0c949ae7bbcc779ef1b) (br 199 (k 6 12 0x38c5b9a71727e69b5ca3aa6918d399a8aef2722b5ae5dbdcf346c5b899e1d5f4a4b17791731da679861b4ce54fcbb4a5ae76851b4cbb2dd1b3cdef57) (br 206 (k 6 12 0x4fc4de7279b8cb14a4ed1e6f724a5bccca1d151b04fe66ef34cf315ad75d88b9054f4acad588d346e5235dda34def57) (br 213 (k 6 12 0x5bc953928d431e68de0c5b946b19ee63a96c6a376d1ee9124a5fd4f5b9468db4c2edae689868b98e2ddb628e932c4bb779e64949997658add1b3cdef57) (k 8 20 0x27e99ac2b7296ad1a66ba7e38cd38b9235a5df39056b5cdb2d4913bcc79f8b735e6634e97250d39fa662dcbb9c9256bbdc30e2e6b9eef31de7bc6c0accbcc357d1799bbc8bb4c34e6661b5cf35d8d745c998faef34e8e2ec99b5cd33ce7a19cbcaed6334d1b948c33cc699cad745d6216259972d73451730cdb768d331cb52ecad2661d8f65d962b73cd1b7bd5c72ac67b8e33de964e68a4e49934e7e798f78d86b9a73322f47132689864f96e699e73d176b19a68dca477986798d34fce56ba2eb113f6b9a28b9866dbb4928a36996e8d9e6f7abf1c8ba6e2dcf316e79b8cb13b67e4e4f37b892b4c7b60c91998a1add39a286dbbd4730cf78d8699ae79aec35d76699e73d2c669a37290d377a6e798e56ba2eb113f5d5ae8bbb49295a5b9e68dbdeafb9))))))
(br 73 (br 171 (k 8 14 0x22ebb2cc5dafc5db445d9732fd46c31464b8e52c5725997e19c7f4fd6e25f331bd9a2e4a52b4b725e5bbb46f13fa39564fce597ccc2055a5c94ac35db5c55a9628cb75db1c13f4b11eab46d6e4e477947251df1b2dd7e48c5bc5d253b5762ecab1525a972b70b69928d39638a3a47256bbdc46dde97a6e0c33b576428bf4b99aad6b85296b2563b6c5996e27ef70bf2a5ee5b9b7374bd6a2fcb74fc97adebb56e2e45da2f3) (br 192 (k 6 9 0x35e3dadab71ee6dc949f976f326f1b0ef3dd5a4dc51aa663d0d6e3dcbf96ea1cfc51d2e4a1c73f545e624abf30e3765) (br 199 (k 6 12 0xbb09e146e12dcef5f976f70b75fb8cc336c5db5c8b871d2e6e24b397b917b19373dd47a29254e46bbcd6d2a471adab71b663d0e7e2ecf777863bdcdb998f73be3765) (br 206 (k 6 11 0x266ef4bc97b6cf31dad74dd1726646d375f9766bbdc4cdde719e63bcf35b93336d8e24a9c9e73f6b8db46cf39b82ddae63cce2e2733f4dc6bccdef65) (br 213 (k 6 10 0x5db5cc3186e308db84b75fbdc4dd2f26d7edb07d9ca4a8dbbc36d7e63892a7279cfdae4ccc738e2e2669fadad7a38b716e8cafc66976d731dee1ee5dce499a8c9fa66b72672546ddf65) (k 8 16 0xef2968dafccd2ec2eddec325e8bbcc23dde9bb6c9c96e2ee5e79b5c22ccacc85191e55b849b15aef2dd1b5f9762edaef72364e52546d7e5d93345d3724af7272116655badb3f6b92513392a72f7639172b73f0b79fa2ea3a332546dc625d3759d1723691a6ef735de61e6d751cc76d859d17a3ab6a9a473928e99adc9ccfc99b36aaa7e91d0c9fa527b870d1e672546ddf6515a3dad6478f751832b325dbdd6e3dcdb929174fcbb799378d86dccd1b9797f11b9bab6bf24a999336b9c66dd1c52d452dd7e47afe99c5ca3aa691a8650d474cd83a8943a2a36ef048dfe4a9ca8636cd779a373fb2f1c5d88dafcbb7b88dafdc6618ef4ddb64bcf36b87b8f6478f751ce44cd397b9c66baeab0adc60d1766d23779b74305a9944f9f9ee60e672527eb39ae51a467ba6ef31b661c6ecbb9)))))) (k 8 16 0xef3ccd7061a8c4a952b723c2ad1e52ab5de36cb717254c945cb0dae6991779aec45d765f95628d86147331ca4bb0dae35cef45d3948d1b1324aadca36989bc6c4892e46ab4b76d91779ac41563d8b15dadc5bab5ae8ba6e1ee5e8d8d76dbb434cbb60cab1665a97647c5d2331e4a45d5348e728d88ba9ebf2ecd779bdc63a2e7984e75ecc8f62ceaeb73bc928519945593d6e16e56aaca3ab8a52b672c70abbcd7266b5c559172ad7213e9fa9f576ac98a7f9d0d647e3d6e2df029cb4c2dd39335a66bdcdee3bc92946535615ba72c71253bd728db4dc60a569adc1324192ab769bdce336cad0ad6b922c32d5da85)))))))
(br 139
(br 121 (k 8 16 0x1579fa43314bd2511e5994d4fe632d29e9fa8a978b3d1459e8b4b4be3224cb290aaa9659ca8b25a185f9873f25c4994ed39b95734c57942abd2d1b9593f98ca45a9764dc61a1b430bb49cc5190b54994e85b286894b61cdd5b2ec5dcc52b96aaf3313695895a1a90a629fa735725694a4298a72af145536325947598cb57e0932bd7e59cc52b66bdc97858cb52113ea16191b3dd2d2ed7ee308b5b8ab8ff3f3dc9f9ef5b1ec0fea99fa726695eab4ad7e1c25d4ad624aaa62e15fcfd2d4bc5faf739072afcb79faaebdd0d7616e5fcfd722aeb79985dce429d995bccc2ed6e46cfda21173f4cdaf1f) (br 107 (k 6 10 0x194a76652d2ca8fa5a2b5432864fcc756c9676bb13b4b5764298ec328692a5f2b2624dd33435195b850add3ba1890dcd2d4ecbb4ce5e60451cc7a5a876514531e8f3b9292f4942856e63bb50ad3) (br 123 (k 7 15 0x12677a3ead0b760d3647aa64b496a6d7e3bca726d264e54b51d2d2dcb9598b32629291e86afd760abd969ea6a733127293c359b1b08d95997aad9e5691b2b57e16b1b214ad2e4cd598ab94296c6d2f495772b16677a328fa5663ccc9c93b9288d91e46e4f3b4b51f5fb8c0a5336cabacc67216642a4f2b29e9597f4b2569d962e31ee4a25ae32fd3352d6ed3) (k 8 17 0xcd9489799a5dca5a31b11b94cad3b1392ee7695d1c25acd5da5608b2eec68d936934ed2d5989ca32ad17645add87330a1a729daee665795695c7c14296adca73bd625cd1b4ed2d9089350cb28ee49a5b39ac856a5c5c94a7296b1b2ec23e364855a5bcb47796e3c9ca2791b2ad454b4fe28f1b4ad2e1c296c6d1650d194bc709df1b2dec6930b516a47d0d192de7f1f5f85ba5443ac2a6d645dcbda2e32ca8f92d47e72a699b61d374b49cc7e5e23e992b57e90b1c136b74ed255da4e558672ec8f17fa163c55936b725e9cdf63695986077a76b54b57e58c6c8d8ff2f16a47a4e58a3e42a5f2513672adc97a42c771b3c28696a7329163338da5e46d2f928cd4bd254285cafc2771b5f8a197a64264a524d6297c94236b5a84772aee60792c51b5292a36a86ca5ed314665ab70b92de5eaca15c6d3))))
(br 141
(k 8 16 0xed1554e54d51e6e17258a3d2b176b30d32d497ab95ea7a7b3c67afc768e1a3a672f12b2fd9e76c9c276b2d1c5fd3d9e2dccf2fc4399e5fdcca7e745fe3d3b978c3146bf14a5aabc52d9485272a193b8c2fd5b4ac5f8a76dd3d9e4ce5e55d3b5945bcce6ef316e4cd372bc5a9460f42f57976b329e599769b0ab4deae4dee6c0cad9e069549373b156a3abc932dd7e0811f56a5d8bf57ac46913646a443a92a2fd6a991c44ace39aabe5b936a1072554955858158aa25baa5964cc4cea29ca6cb5a673526a99a72b749d9af714249a76578b12cca3172bb14643972b5678a32665396a9c932931a46796a59a145d9333b176af668932bc92aee53aece326657a9e53ac5a63dcb71ed811ef571a4af122ab8e34cced7eef)
(br 140 (br 119 (k 7 13 0x2565bd345367e38d334d65a2d4852b67616a52aeb514b63e29f2b4ec99ab6958d247a7642b4eaf2f256998a7cbd4d4ad7528ebaa7b2751676c092b3dca3a7a7bc9d5e4cc99a9af7b2899c9cf70fa6bcaeaf25) (br 121 (br 171 (k 7 18 0x12b162cb2ec5396232cbf568d35ed3b529777917e6b99e33ef27d1454d5ee94865bde6e5da9691a764dd518fa4e23ea5a76bf34cfb6b17e32d1f4ed23579665b97214a9aa8aaf6b99e93895a5e5bbdda647cb723e59bdccf5dd3c32d237ba5e545438f96e5c9769394f4a4bb67ad4245965d99e1625cd94a54d5af3313d979336796e16b51177338fa4ed10b1938d79992767976c3) (k 8 14 0x52e5e99b3c32d2d52e5ea2afcb72462c66652d3397b5c4bcb7a58539c665adc5ba4c5bcb4cf99cdc5153517f4b5795165853afccb33d87968a585ab3ee6b1a4c5688758d6a2c68acb0a75f9a667cb66e15f2553d511772d978b92c4cf2d42455a6bb2c6599f2d998d391bdca896e0b5568a75b49238d457650c5dd46c64dc98a7b517b85b8bb32cb738e7440a62990d12ed2d256ca5296aad14a5c96a8599c7c619a614b6798669d146195b3d4bd5e68894b0ce33dcd31624c986cf3465a4cce33444cdb6cf9d89eaeab927aac951a1b12cf2a29eb463f27)) (br 143 (k 7 13 0x13328cbb2fc55aee0e6a79aebfaae66af90e5b95152d336db2ca79da0ecc735e66306cb2e4a395a464cd372e294d445aa6f4b6d8b55dcbc52d3397b123890a2672f4c8a5976b599499a4e7b5b56e2bc4cac448ad596e3) (k 8 17 0xcb4dc4fd96a5a66b9cbd2713359a9e5f976256cf28e9eac691abead933a78d393d94af99e9594628f2b69a7e5da6e26ec728ed391d5c2feb9d15654d53d2ff4b919c62fe5693abe4a15792cdce316a55e4b2ba68e348d3316e7193238e9693abc4ad4f5da661726696e8569d5ca9a96999c72d978a9b273f58d51514166af23db615eb52c59e53c4995247ad4479af2597892cbe7f4b0a72eca92c52597b4c52d2d9792f9fb8c5ac8f57d4f55a8e6d99e9293d4365e2c4ad4c5361b6678712cc8d55aa4ad6b8b725a28dfd470de47a4cdb1ae86cbc49ab36166ccc4bed676a6624aa2ac4cd2b5ae61ced4ce6233caf59cad96f7)))) (br 119 (k 7 13 0x15747d230b538cc799957514a3a8a9dd8569939714d5698f93f91c9449e4b4d0d355e4e5792757e762663f3913b28455a46b529c99a76559a75747d1e4cd3949c2e5b6559a75747d464ccbc2733350ce38f95797a6e61a46b7) (br 121 (k 8 17 0x5467e53e66cf058a9b5753e6653b5c5aea255c812169ea6942a594f988b92c4b524ca10fe3791e67b2e6626c8938d4f2855719650cae7e53d25173339dbdc2d45aa6b572b229aafab2b169a6b4552cb6ce5ee32cc314eb726261b3c5c99a6596af799cdc55d5b4e59e1774f28a9fc94afa6ab515f4d6ae9ca9dee3ddc6162cb334b933c6599e5cb5e672f058ccdaf230bc96a58d641c34fb2da67e342abb9253d3f55d5f44cd444962b719eabd0e720cdab94e5a9165db44ba96b4f2ae2d7333f27e51c8c5a9a2a7cac95ada5acec5b94eb1897abd0c9aaeb39a89432f2c0933555a5350a521475205b54d4b5ced442c4cda8b0ab4ce6671f) (k 8 16 0xc750cb70c63f8e22c5961fd465bce45a672c0af2b8c9499cbc34ce316aa3053ae5a65aa5671a165e142d32ec295a6db38c9d97e28493699762af615a65671a8c679794c572711625a95250933479ec31d666d8b3166cf2f298ae5a671a164a2cce34c84894663aac76abcb32ec55aa2afada2368e4085fb4d6d546e64dd332f2a8942814dac453916588b12bcbf4cb34122ed2c66aa893136d89154974dad4bca6ab2aa25a99e10aa8a6a4d2d53229aa8de55928f6158aa5960d3659c72f1536da7e71c7c33d1f32cce49953335bbdc0b7a5b2d3f4cd73979518fa4f23)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x404001004020000000000000000000000000, 0x1b3f4109400400000000000000000000000) :=
(br 84 (k 8 16 0x11f31c48d2b539768f9274dd1f58bac589768fb5c4bcd7998a5c942de7e9da5e24e6e088b712de5a17b8505455fab268a33798f899a4a4593312bdca72ec5a4e55f9a28cc7eca23e5dafcd752c594e5495352d5324091a4996ef7a888b12a6b0d6b52c25ac943596bb51257baa37309260a4a8158bcc4ed212e68c97d3e9352c537337b8bca6ab2962f397826def5128eb19584dccd2b93933546462be3e17426a64691336516ab18d9c2cf) (br 140 (k 7 14 0x6d962769c25bc9cc733c345da679c31f0bf35ccf9b9571a7512a3338f8d352d3397bcc26caf3a88a4a8d23b5591a49336cb7408755e455926ed4897329ab529a2e8a5472eaa6a056215179a8e559625b99e5fad5322445d2c59a26f6b2d53336d82f723e126b524e5fb45da3b56e1db274dd86162acc7cb735de6eb) (br 76 (k 8 15 0xb10b75abb51f12f57927a5a664598e1c2a1abcb71622c56ebf1a2cf8d8b731e262bca13849f2acb12dc93a7e99b3e3ee30a17189f539262bc7512743a464d926b515e5fa265196ac1285da194952d48fa4ee1588a7116578b18dbb56e0bf2ddc699963274dd86eb1c62c6662c4a74cdae4fd2358d33678b129cbf33e6e14e5893176abc974ce5e3044364c4b96c344e34ad2e7312f7b22d630bf40ccceb17eaf8fbcc6096a3daa65f9269d8a8a6a4dad4bf2bc60a9cb3235e634abc9fc3fcd495a6c8d0af5a942ed5584895e652d495136a891af358933136ed0cd79afd6e2c4bf15e5fad59ef7) (br 156 (k 8 18 0x544720ca8491254d15e40af6d933678e4c30654226c194692a66913136f33acc33347d235a236cb530d22750da9a9225a94244c71889bdd5b38d2fb9bcc799aec333cb2b10721232526a652d471a6a95588e22c41dce32fc5142962596083cc729168bb45a879d8461a66c6b8d4222675e746da84ed245a207285608a41b645a35352d46d11a9a9d4244617694e49c9b5aa8a6766a955883a914513899a33c61a45a2185592c4455092424edb308b5254a12bcea4686d9845a9d5564f89b2e6f3588752c56e284b1678c1234952441a8ca5a9354aac5da69) (k 7 13 0x390ea61a04911ee678b523e89bb5c695a847b94ecd11a50b4467a3e7b8ed758752847d255e6068c33b5412eac40e2689d56a468cf508488ea50ad5634d071284d13ccea1e6d1b285aa82f3588b5504d167836a54750e26792648ad4d107dbaac2b17686d8b376a14711f476a342cb251c4eac69daa12445d4e3768ea38a5449db61d5565b8a16789b49cb733ddab513e1ef276d9c25bb36d269)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0xc04001004000000000000000000000000000, 0x1b3f4109420400000000000000000000000) :=
(br 121
(br 156
(br 75 (k 7 14 0x5b48c96e9aae2b48b8cd4b7b3d153f1a668d0444c75dd56db1a8b4315b5a68a26af7a0a875f16a3a90a28cb56959d7298f5ada5928d3ba95b3dd679ad445d9d62d5454d59a2e6bb3ad7b4cccdd6c7597f6bb394328a5fade262ad5b97d5c2d467ed5a13a8d37696261c855d6a359) (br 53 (k 7 14 0x2bea2ab6b1ccc6bac661d6b2ad475713329ced609222dd9a58c7b4ed7ef715956cfe9d9173f146479a2538a318c7f50d7eeb02f90f6b3ac9bccd13aba8614f43b1963a29373dca72deb60e2c696e752eb512c6b2bb0a733cbfb18be50ce66b9d6d3) (br 42 (k 8 15 0xb4d3d4150d59182ed075af6a2dc5a152a825a99b7916b510b5305da17e68a94cd304b5a8866dd585505593a82fee26889a38b42a5504952d4cdbced45f4a7aaea2dc541169a7a8aa0a87a144b6a14ec1345da2b666dd5693a86854a4a96b195b6f23b6b20892fedaa51a2b5304566da53a86a39f07516eed6e46799a459da8914469984449a4929da71529a2225b536a7554542254e5684516d55126aa2bb58389) (br 31 (k 8 15 0xcf2acbf448ea76cd4cd8d7c39565fd445f9ae67c65430a355a7645976b70bf7baae36ca2a6b3b2ada656d3b9f8f72dccf2fd762d4bb23cbf75dcc679aed7b0e35d569b9435f8a8b4d5717e5baecb6a32a8bdcb4cfc699ae5fbaee7cb0bf998abab8ab2fd7635ccd38cbf7b8d79f9d622ed355c669825fbdc7b99e5b97ebb122abcfc5fbaee7b51a6678d35f9660e2a51946d5d91a0c2a5688b95092a1c64aa9475669a1145b55458d3b58389) (k 8 21 0x69ddc5dd9c2f967574dc69c5c66bdc2c5826696ad71761ca3269b3c6d9d6558febf1a659d699f8bbabadc19e6696e89184a124a3e9c4d15286d55c69976a55c92a344b92898258d572f33f182eb4c93f3acd3184752b3a1348c134c95768b4d3d4150d590c1a7aaea0a8aa1e3492a6aacaeb51061062795292233d325a9737912269bb6e616ed0a24d31d58d5e45154a5ca6a4a982ed1cad2d44a29a69a96ea1ab22cee549535566a373e586d1cac2b4b576c4ba92b8d1a23699a609324ad14508c2eb0a51b4993049115eb52573a3b475348993049a544611d54373da8a45bb423ab1a2aeb72e6f276941a893f58d5719af728c5b9ee3baeceb1ae5baad3716e75afc36cbf2ad5e58d162dccf2fd76465ee758a6e79f)))))
(br 153 (k 8 16 0xa2a4a54a82d8de4595815e68ab6ae22c4c1a8c64cc9454dd5b4fd57556d25a70255545bc8589ee66a64491c4852ce66c944296a54b06a21ef3719a7113242de6821ee5fa874517e7b96260d4632970d7a887b8e3515496d0e24298f1c56360b5292d457226452932429caa2aaa92d46f235c62d3bc79256774a9bac6b90b9294b59290a4cde6e217f56eca344bf2eef2c0a87450ba5a8b53953236cd3428b160d4632125bc925d28e24666ed71565d9b68ca567197c5f9c6731c65dd8c4bbaed26b01c54a5ad45552a5416c6f218292a24591123a9da69b48c154632552a20895f9ae38aa4d3284cd2d46badc3052544aeed21caa2aaa92d442dca94cd06f2394c10d16096e5f97658a87454d63281) (br 159 (k 8 17 0x16d54a8ba934a494a7ad77361eea5d6aab294fbed44aa875d957da8e6428aa9255da4487b99a89d052b34c7f2274512ba7b0ea0967b595b4ad6bd2d5c5d95e5fbaea389313912a65884abb5b51d7121d4b1cc9252d4d10890d5a292870aa4cda094124e26a23ce04aa97b1db8948e8a34ce15b702514b555ccce3d2333abaadb6b155ab96a75df6a2b2de4699539a96744d6ebe96733513bd8abd4c9ab1f7358cb95d869a6b5550557545d644cbca82cd26b7322666d3eb656d4f5e54114fab9355f4e5a0d46d6283515155595da45d6f616f455d712b69a6302d8aea5aed4ea674265a25ad14ada9f3529eb5b0ebcdd6a21c65fc5c992eaa2afe5c99ed12d6add3eca1d695afc5fb44cf34dda17da9afe67973752656359) (br 168 (k 8 17 0x15954c304aba8a51ae4992a559689875a82fcb526559b3ab7571825fa9c7bcaed6153896644aecebaae4bad6457a669f355e47b8d1539d62e5a95a57969b33250c1214ccaab255cb923075234446ae71217e71c96f2496d218268e25691c5792485cb4ccf344bf2d4b1304b21ee5557db79d622eec344cd2a8ca3a96aaaa4a8716f3ae4aaade51224a9abdc9ad5c92bad32624c4cd6b3410d153d6b91a822f6bb58ceb34e4b43226a79ee5bd633dcebb68f73ae5628af75bceba0833d46bdd3c72d05a73b) (k 7 15 0x1763d9b6adcdc9aae75553c699b69ad052f2a72b12b53c69a6ba924ab190b73b884694a428aab04a544a4a3453371c49520adabe893b71341c08a7b1268b4cc49522eccd22dc269d06f20e14d55bd0a247b9d669bb4ada9f655e52bb48a92dcd150454a865b9a6ed1c65d5a36516ebdde4b1ac859dd66d977370c2449632b11734438aea6092a4cd3eca605133506793439185a25e5815acee3345)))))
(br 103 (k 6 14 0x4793999b6c139515535565e92aee6649499d5d276d9a6496465646522686ef0dbacaa2a2a66464ef34c38a3277a66724fd331a699a7f435b85faac9ccec63b6e4a58cd34ce5ee3) (br 112 (k 7 14 0x1b6a8c4c4d4951c6d28cbacd73bc112d4a32eb609de9918250a8228289b04ef4c9525c8e33ac995c633432a2779ae123266a2eb45cd73bd520d754d47120b7a8ac485264545d66b9dea9bc8d75c81e46d1d56e4cde4a16248bae6e3250e33be8a9a8b4b8d25a5a332f) (br 118 (k 8 16 0x1131c6699ae2766da94b97b9d624e3fa668bafcb72e4ada969da66c735cf74cce4899b669a8a5a4b9a08b8b1a45112555b42add4699ee6da146dad672c1135759eec49722be55b048124460a646991775aa4a12e6d234c3dd525897341bc8db4cc2c6eab4af2e326aeb9c8899ae71adc759c67bcd49cad250b4ee3250c71565bb449cb02a0b05c62dd1928cc12a5a628c2fe7250a8254c9429e724c952c1758eb89d0c6898252d5e6d8c151a5691925304e3698b7265ae16260b4d2b7ba272f) (br 109 (br 96 (k 7 22 0xd126a698892a827c6f1f4d143a2e55b1235a24b946dc49c89292a892e51b412ca5a6a2210891e4b9b88892e6822d14227ca12bd17468e413551109515a5196248cc5c722862551a892a2a1a7649164b9a0914466a2c6944a092751581625411564fa26b5ce5122249ada8b734f1a24b69b29a45a5123ca32810a39673b28f172ae72b1) (k 8 15 0x8ca6aa1c5cd31f43be72428e3331ee8ba9cd114a5a889509275c8a50f7a89a69aae4559a25d972a11725fac51e0bf2ed123c9a2a52e62097e68ae4b52c4ce3448d2ec4f9a2b911e29a84b5388c72ec8bae4d1284b52c4f725127bcad25c8d34ccc73ace32e6759c7891d663d1c43bbe723beae3bcc7a1831da646af68c902f719a69bbe5ea32f6b7a9699a4e2c4691d4872823a94e69aacd89a2a197f3b2861d4892c696a394338d13acc5e724ccf719aef0ccc4d439ca6717ab94b266ada864dc81156971705ac4ce39caaa5569699b727528a8ce546994eab4ee5e296abab6a8ce59908ba24bf5299a2fd6b790b52fd12349022c91a669436917e8b93b225337bae64ab7)) (k 6 11 0x17e2fd564594f2fd6713226a9a32bb14f62e9699a76116559fc752ec9cac626d32269993b4ce722969db4c9cc4e4ad7176b7a66ab96655bbc4e5434954a3dd0ee3))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x404001004000000000000000000000000000, 0x81b3f4109420400000000000000000000000) :=
(br 157
(br 140
(k 7 17 0x50ccf4fc1a7395343cade99976638a5345a6e355d6e35e69addb60b55b92a66b8cd73b50a60d3327ee331cd3266d76084e4c14bd4d9395b9f92f99b8d33172ae22e51b8e9a1515fbb471c5e721db27a1bac59e662af336ba56175769c6ad9cb3914f56cd7d2ac272cce5e9bbcc61899c5d6e49d654ce5eef)
(br 196 (br 123 (k 7 14 0x8da5ebb28c834ac92946d30cf5796a2e59a24d824dd1330576718a9545355f9a6f325669aac38c5aa82bf17e5d98246c4cd379adc8d976698b0a7e9cc4d1b227731825fb8cd35bc5c2d4cd31c9aaa293b048badd122dcef4c51b545275c9274bca2c5e72db) (k 8 15 0x2722dca390a36db1a6759de8d972c3182bc97254b85651b6759df513cc0bf448d21b4b55c9479cc6d2f49d2b1125cc8db62ca9fa47252dc5aaf660eae506a29094f496cb1b1a6b2cbdde25e5ed618da249c89caeab0a2643976848de3446d3f51537b78db97de42ea97d5e369fd9436cbfa7a7e4fe575179b3c52a2e6882bd9f1b16a4091a4a8eb52adca3384939c231d27a8ae2a0b0497bcd123ad6346d41236639d7711e721348ef2fc28e3691a5697b3c9f0c35a9664fc5cab28293adab709560b8497bcd32097a656a6892f5296d5098d54582c322e939de97b6c58d5f5463659e2ecf3ce72e3)) (br 156 (k 8 17 0xeb34c7598e69aeca6a9e3ae8e31cd1bcb8c89976719a663bdc6094635ea09a6b724ea3b04a358ab649ea22fcc745d2f1338ba5e8d9d6c128d761371717e57c9d2f17eef7194f24ee324ed716eef7bb6c8991749cef3aca11d68da4e66ad85b49177ac68e2fca7a7e4f97f1722e5797f1b4bca8c4c2664e5ba2e97bbdc635d173ac97972ef5db0c4cd258ba5e93890cfc8d98e69c5c8babea7ccd2f27e5156754d4d8bc9dc649ca295399c5dae16a90aa299c6c619a66da37274bdde4cd2124ca31ae77b6cbb1ded37bb3c38d9e978e324eb696e71afc71a96c714f55db6cf34e2e49c5d98e69c5dae09fb8d6e55d515f8bf34cc76bc9c6bace71c5dd634c5cb5cbf7bbb44cd5b33eabacecfa795f54535135a7ab66b9c7337b8cf3b5519f8f735e262be9b28a72b4e5ef3) (br 188 (br 121 (k 7 15 0x29f3344ced38c2fd4f38d239f92153d578db3c56e264fd6f59e36998abc6d9e59d33a7b5caf9755bd575453fa7b16b9857926a916a9b234d36b94f586b6718b72da5496ebf17e66b5e26f7121af95b53da638cd770cbc5b4d37ba423868b37) (br 151 (k 6 11 0x145362214b92268a4cd551b2aa4ca8a5aa374d2eaab9635d6aaa6889dcc992a59ba2d8455ecaa6cc4a2a6321) (br 141 (k 8 20 0xcf2dced204aa9335956192a9ab124495334d11a5256a272aca546c2e295148565ba96119a5ad056592a9a294952d5413b4e142a241d4e5589a24a94a16252c954d448e25a8b1344a0adaa8acaa6a256e1903b6e23d8e279528b292ae134cb7588855a8a44795e529222459a6896a34aa8a42a52d50a3915e5d9624892a669a21ecc33b4772dc90a82af2151249162688e529a92a4eb523491254cd34512591ca5aa82a8aaa1d4e5baa9a27ebaa8f65535555064a242cf11af742ae4589de30cd1718b8b0ee319aef67849946cf7b8d176a641af133acf7345da494ed24c92aedc217ebaa42ef28c4d9765192657bdd9ea9) (k 7 15 0x1655054516a76a144de62b8aabb11d6991ca5aa8a1ef45a0a629382a56bb5396a34d14d99aa244ceb49dda679c77f0eb3dd27a8a437522e938f72ddac48e8ac0a4ea88699ef133ad1749d23abd846b9b667a6ea39c6759de5cced34ce34dccf26edb7ba461412a5612668b1748ec638ceb3de666047b9d677a47419f8991e4a931b7d57e4f25)))) (k 8 15 0x635555143cd9e4bd751d68bd15da18272ac4ed24b8d514f399893a1def611da3ccb55166619f333cced3dec3811625d9da679821ac8924d332eccf10ef779d445d5454bca2bcec2a0c84ba88db3c26a27333decaa8cc45d55ba68d296b4d99869bdd333be8a9a9331ee99d557552c3debe699df45296a2cd75249c69c4c2fd1355636a6bdc9fa9e99976334a7b6d9e5b52b34deef30992d5338da9aa1bbea246da9143dcd4722654adadeb1c954d5f5551cabeaab5129b45a082f7334feca76ec4abe345b6677d5046c591b2d34799658da86608b5a6d46620f7ba9634d4c6424cd6d4d5452aaa5a8a9aea44fd4f3dde6778abdd5655b42c6ea99983558d8efa1a9b51143a8e442f69fd9762c8b1aa6991536a33148792b9)))))
(br 87
(br 171
(k 8 14 0x95a4edb3cc53d2f4ddb677a2e45d2f79aeca8a9c2365bc5d276d98e16adb6b8e149dde385173bd4f4710a2cd1e5193745d82aca724d65e22e89cc5455042fe2e95cd521227391ae5dcbde63cd1b36d2f5bbdcafa5e699372fd2f6d897b6cc19198e494c150d3748d1b758a1a26db2fca1966c734e2e1739ca7e98c5d1b48c52d7e89cbc97a46d77985d9524d96e6bc6c5f9ae97bcca2a429bc4dee93bb46ba9e53a86959662c8d2b48a72dd72283314d545485394fd4329e5a90659d4f2f1512376fa7cade6146499372ed671b14198a6a97bcc106f3a7a4b2b7b85bb6e2ecf)
(br 192 (k 8 28 0x151585310c7485ee45d2776ea47987985a8254192a94ed2825d1ca8d25479aa4cd448cdb09c2989a21c67b9da89608a6a6a9fa6e3dd51b8a428950895584a1108529c67999e7b85a3dc8a2d4953a91a70a24e224e68bb43b4f754545a0a42b0a24920ef719377b9da89348a8bb4799ee67a2e909a276a24f3891173dd315452792946b093f485274dd318d88bcfcf74c5e6485374c4f3791c6304a346c9abccb77b91b3cd9e2b6a9a63174fd277688d96ef733cb23dca7384cf1ee93bb553691434dd1749d613dd6e4ad3545d2379d64609de7b9e719) (br 185 (k 8 15 0xf33bc3ccc39f91b44dde93d44899177589fadd252eddf4725e36e366b89cb04d72fd1316ed38ba4611e9fc5d1b50d23758d72dc52e5ebf1724e5826993f5fc5de693bb410ef316f1b44cd39791b48dde1832352d1b93b8c152bf2eccd126c12dde6237374bc2b351a0a4b2b2969cc5db61398da5e9ba4e89b04d72fddaf713f53d2f8d89bc6db69591b2373f50ca19c72f4ade61465bc6cbb11b28e4a97cac6ba7297a56f37b8599271b50cc334c4ad438db6e2ecf) (br 206 (k 8 16 0x11b304f3097c6d5b6da4636e26242a5a872f57ca5a37171125f9773f799d693bb4639de93d444fcf321d672dd1346e5e13f91cbd8e46d59939dee311b6d91b7195f4d52b50d2359de6cf14149452ad4a723649967176d898c5d1318266cad2f798bb3cd137691b28c992dcf367bdc899c630c97bb4e333d239f9ee24abab6a61bb497a26e33de9644cef3dea216e60b8cef1b6a5bde4e33ce33dd513325893124aed5caf37506598ae2ba8c3a8a6ba514b546d226325215738d3363765) (br 213 (k 8 17 0xeb0eb588e16b9df4716e3ad82a8aec8da46a18db8991775bb446d1397abe75836e5f236391b5664e77b8c26f1b6da46a19c6cf03da5ec146ca32ddb646d137684bc6cbb2dd9ef7029eb6c3a8689bb4a5a8ab1a7e8db8e5e6796e33dae4e51bb3abe4bd2b44dee27ea5a36ed25ef78bbcc79a863ccd751e4689a6e22679a2e7bcbcb0a47354de8a2d2a2bcceb44cef48c97d667e3bcf3a88b730517494f73be4e5a5714c476ad251d44699725f9862e4f2898915ddd4b4af2b8aa254535bae94b8aa38d1465c892bcb363765) (br 220 (k 8 17 0x1136d8bf759deb125e8d8eb4fd1b609e6bb1e695a4f5112649d1b24ec1465596193e529195656249d6e48d2b44d1b6d92f2dde6e309fa4ee335e3634e2e2deafc6de6cf1761472b4bd3954c37a6f1b6d9175b94f2d56f46d255352114b454e48ccbc9cc5de689bdc46dc66b9d625f1b7991b2369fd0e2e93849c6cf37b9374fcf746d2189bb49b97b978992e497d667e27ef33bc92c4ed27b93f35ceb24aef3ccf7a8897982e335cef1b6f7939254fca6da4bdad3512f2b096153ea3750851966253d75a8a6ba5131a8e3451b363765) (br 227 (k 8 14 0x12729d233ad131c2d73bc46db6699d6779e6bb1e75106bc6d276da46344bb304bf30cdb8988dc5d237592f34cc3226bf35c5fcfde6ed13f26b1b44e5e27e89cbcb76386dc6d599391b7784394b4854f2f57cb779b8c4dc4cad2bcb8cd78d8b72662e10e5dcfd4348d6779b3c46c5dd357124a7521c7792659c5db646d137694b4d4c38bf36ccda7a4b2b2969cc5d132332f7991b2dc49656f367bdc359d6a38eb91a263ae6e1af353bd4744d3711345db635a8ea5cbe8a7b861963133bd2312379d667e3bcf33dea22dcc145c52db6f73be4e495694c4b4d444c8bf548ed5c9637513155535b4af253ea3a526e9796998e34a8b363765) (br 178 (k 8 15 0x12f4d46b3ad4712f719ae75c8d131d7370eb38e6a77a9aa3a2619eb73066e3cd1728f7b52e5f45296f70ed33cb1799c69b9d61254bed2ed51ce32c62677a460e379a2691cbeb33f19e6b9d624b23779e67bd44264c35b9828b9de16ea9a96db7bc9c38ced496d25ed25b0a624c4a35ed69a88991767b99e5faa4bcac453cbf98925a890a9a9dab9ba83ad69428a532cc5712d3550c398a4f514d438e62a8a6b75d2853ed33128751c68c4a8cb95e59b1b) (k 8 16 0x8da46899d6b11c2d724eef23645c589534111b6d9d677a32c33456e272db48d1b26a5892aeb609174fde6bb0c38d9e695a4f5108dc5cadcbd276da4634cc3242db8989ca371748dd6186699af2f57d3f2dc4e54b97a7eafafca1ab69f99fa5a371779bb44fc709a69ac6d139789fc8ceb638db2d2bcc6d599391b77843861d2d2153cbd5f2dde6e304c8a5b4931bcb8cd72a636236ad96edb8b95f4ad4348d6779b3c18251cac5ac6cb716f2f236499665bc5db631cbf2ed13769394c4a8a9aa596a92a429ac6d1314b46d17609511d4932c57e66cac66cbde6137599271b14641cacbb2dc9a92595bcd9ef7)))))))))
(br 171
(br 66
(br 118 (k 7 20 0x8da5e8ca4ea903b8828caa56e2dd2a1523cadd42d3079aa4a134d668b8a12ac8925c956db3c409663dd3f3ad334ad1723d4349c8bc952f5491322527152a3a56f73ad460ee3e9e52e0b77b9d6a925d32565515052abf24e36ceb49d17136f75f8f32ad1736d9eb51277593945d2f798a0aa4894e5ee4e5b6c11d6919ae262a3ccd2b36deec7) (k 8 16 0x46c6dc5cef113759de2a3390894e54a4692a244712056b791de8bae5b64c46996a5c99b792aa7518459ccd98a9b651ae53d445c98266a25e63bd7916e3bd4f650cdb2e945cc95c3330bf306262ce366984f88153956c133463565af89ba88a5254c12a965257512255252d174ae32bf282a2a7e9094f56c9b999314ce36b70775c9825bb4de656477a245992a2dc9b235725ade4a2ac2acd941e7335ca8ec4a8a9ca56acd45b6f70ab1ec5ba6e6628f334ddb62bea0a8e9bacc772e7531122d5723cb6e3624af795a4e16ab9918a9504992544d8da5492eb9172cd26653adc28d3253a82b32865496eb57992b1425c96adb236d38b8508a3669725a8f7595515585a99a5cde42518565545671b16a2dd72db18e46d395cb4ddecf))
(br 59
(br 121 (k 8 17 0x2c7674fd7e4dab695a9e2dcd33acdb26cbb0ea3f91258a7c97182a79b8a7afe5e2c4c16bccc19a58d6e3629e5e958d3334b72e49b97ebb99b3c67846d3659b3c52afd767598d17e5996e55295522fd462c4b9488b72fc9cac5a628a452665560bb4959234ad9e5b94e1a6ed22493139d2a9b3312ecf6bd44154e55984a94a4caa49597719152529227f5f8b96d8a92e47f266c16b85066e9f93797aec7f67859cd44ca6d9a0aac133cbf0a79baec3aae5a6f7) (k 8 19 0x54982bb1768dbbcd3176eb1132cd6e7797e69c5c95a468b9a6a70bf2acd377836c4d456bac48ba5e77a36519510b7529a25ade43bd3538666bcaca3beb6a8da48da4a51982b95648bce5762fc448de93a365a9a6b71eca316e77a2eb924e8bce5595888b9deb718ea353b6c10ebf23e4e9ba7e9186ba5e9392edb29e3634c34d6e4c85b9e46734d462dd6f36e36d74dc6d936afcbe26296c116e53b6cbf22695a36d38bbb434e2e34ca3afaa69ca36978518f73354d4b51d2b45d2f2a695a8e99a2e97b04a89de9ac6db6f706996e3dc6d2b48db616e25cbf5dc6cab07325d1e5bb6c8da72d3778d305fa4cb347c6c9c8b38da65eecf))
(br 52
(k 7 14 0x3cc1d56f1f5596d9e6f70c72d4ea3093156561346ca26cab44b3c678b4952b76986d11582ed15969ac4069c5d6e9bbacef35c3957e9ba5e305aef3125b48ef9cb6e6619ab295263c4d1b34c5b99a698a96bbcc699dedb7b8b92946b9b62d5e6751e66118e89266929a365678b733c7992e67afc5b91ed331c47a36db1a6639b691b5c6097e6d9af130d336d826898e6bbadda93)
(br 45
(k 8 14 0x45dee20559a3a66538b958b6c58b84609a2699d6ed1894e5597ba4e36e2e9188dd3c2aa6c8977b3c2ec6f7b90e4b96e1529b20c5aacd9ef31ee639a612f959a689a36f73acd7768c73bcd335dc209b77c6cbb34d2b35d236792f3dcef34ceb1122cad25c8e31b1122c8f79c972c11ee77a8db634c870965c9464dd2f99aa2bf26e5dadc465355f9465d9b66991b5bbdc2de6e36d7e2d65659b3c2e4b79999e3acb776b5de693)
(br 38
(k 7 14 0x4cab29cd155505c9e4010645d96231246ea4e521369d49c9532518ea292266a946796e529022e2a6aa2b0ce55958b94ac956638f3448db3cea2609542edee638b1759a625689a36f73ac75b5dda19a63bbcd335dc204f54cb777c6d4334d2b35d23678d308f5cc6d251ee95a3675a8cc16d8b714639666bf17e979aeada9cb117e5baec6b9625d94f5117e5d9b66b9a6305064cd6ef717659b3de693)
(br 31
(k 8 14 0x25f2b1ae97c4d2346ceb0b7759765f98e699df1726e5884cb34b931dde699aee10ef8da2ea19a6959ae91b3c7b8b91c636225392e5823ad46db14e4cca35fa7e97860ccd656bab62dd764e4699765f17f671d4cd2ddee256f7266d7a885d9c499ce4769a2ac9759ef30d32cd6e978f6608892e636919174bcc789895a66cf4bd177989ba66546374f44c4c953611049ba26892b24c9532b7b8d349d3f2dd37176c7758519325bd3c6d9c29b0b56d99a63a25dea1)
(br 24
(k 7 15 0x9c97240ab2db0ea5295640a24993cc2e4a94e6a2b29123a8ef4c8f33bd17acb3ce107d9c9124c972b11a6759ee67bb416a54c4d1b7b976639d6698f717e7bc6cc11d695a8db61174fd2f5fccd51176b70c1264b928d7e5bbdc7bab64fd2b36e66d77985192aa9464992e4548ca4aac5c217651afcd336cc716ed718eeb7684b9065b8ce6bbcc36e66a9a5e2fd378d8a395bdd1711b478b55196e4cbbd9e93)
(br 17 (br 80 (k 7 15 0x8b899d3ca759e5e9bb6c7bcad270b92648f165376799a2d260a24b96d9a71b48c2dda6639ef130d34f8de3dd0e4b94e4cd3f544f75b85c96e9b17c832cca767bcc5396e9fa6e63bac698db385362dc82ef) (k 8 18 0xed2c5311138915154ea436ce133d1276da45497e68964236821c8a270962b92a2589db1931aa89da6357d58551589513b713391a61ae69ccc750eb99a9cb11eebb56c7b94e6bd45e61ee891ee751e67ba3677d442c9125cac5b62ec5864a1c66b337089faa2f335c8da56f72a2ef45d9e1458ba5ef316d95a36f735c6b9b7131ae51baddbb90f3294db3866636cf3308c73acd7448db3854e1e670ccd6231cefa88d30a35f99a6b9a644d6e5dbcc9a9a677b6dee25ef34ad2346cef16e4cc5cd1678912344895465122752542aa944c9d66da7260ad5db9d1255847144889148b22dca0bb42112a32b84812c5522c268bb4679eea8a24769e712312536e270a2459b48a3166b21c48f28d4330633811d66b9de3bcc735cd37085c9131b50cd335d2367889565b63dceb2a27b99e6b167999eea8cc460a5c9bab689c6de765)) (br 10 (k 8 18 0xaa3290492a9a60944211c4811da3cd513b4f744e244a8e240875c947144de4294679e7416248138513691c25890222461397120e289bc86799a5a94a89b48a492842384b1608e2390b7344c12d4b1548a9b49645492552962184c12d4fa46ae44cd434bde69185dbccd331ccf23e2e45d374aca335cf3759df192c238a9a47d644cdeea3a869f8f7978bf23cb38b8b7779d62a2f3898c1544b13b5191a259dcce436871536a2d4a42988753b49aaa23b582a6dc4213845da06d222551384f316e44bdcedc4839174e1205521ee798f367a258d24f51084679e6b11e7899c8ed1668994e8bbceb2a1) (br 80 (k 7 16 0xcf2ec4e6b6a9a6ea3849aaccf1f666565434e5253062edb0c17bcac60c9c2a59e668b49828916e20a56b96d8b969c6d231b69b98e3b5ef13068acc8317254a6d9e236cf4bd0e0b54d90659a26f74f92e152cf2ecc13454e13659cdc99cfd133dd6e594b4d6c95cce2ef3176a3a7e5ba6e2ed8eeb28626666266cf36ce14d8a3494b72091b3129c9625ab6ccd31d12ef) (br 192 (k 7 13 0x1614947114a689e45296a291642dceda0842242552546570902588d331cd1bcaa414a71204d17685d1c44fddac144835d52ed2ece533c523b4f3891617699d53477a6b4162476a0460b85122cda438a9a479462cd64388baa198319) (br 178 (k 6 10 0x899a6f726eeb35cef1d660a366b9a6e10ef34e36a19ae91b3c2e64a51982acb6c7b9d62c33354497a26f733cd64ccf7546624cd514b876cdd5b44e36f3) (br 234 (k 7 13 0x283c958666265eeada24a0e3435de66d9c3510f33de728caa2adac4b6935a8aeaed119584e1195b4ac34126abea8a92945a0aebb54489ca4b4146531c687ba466d9c32534541a88f31179cb6ce15889ad45315a5214e545505dbb9) (k 8 17 0x3cc69866a9658a9b174dd2f35de61df391deb6de5696d93569525635c33318e77d446989aaa36d2673919a5d93c99adde61573354d4b4bd1746d2b6dbdc4dd3f545e66b8b5265ee46d2f265de46cb72662ecf1225051a2ea40aa489234912a8ca2646d154ea32aa94e52a094555285c98e993acdb4e4c15abb42edee639d66987bae495294b128ea89ee38c6c779d6a3162c16d8a6ccc99de58d29c5854d999d453666b11eebb1af5b1ee6bd45e62eca724a4c94f51161928719accdc20894c666c6933226f24fea2f3266bdaa62cd378da56f705f26e3697bbc6daf3176792f45c549465abdcc11465d966bf31c2a5e6d325e8ba36db1b71316e9cb5c639ae51baddbb9))))))))))))))
(br 80
(br 192 (k 7 17 0xc11da4dcf724e7bd44939ef61485138903366b256748558471d343ccd22eb051224a89b2b1a30c6933d27768b5334c716e7b99a70982892482e91a40a258d1d4b254da449cef44ca1cfd354dd6e7b8cf226f745de759) (br 199 (k 8 19 0x38da72f3cc99a8e71c5c9f49c4de3691a8e7193f79b3c5996e36c5a9a69290aed609766692b2ed1b3cd9ef70b567952698cf5c88f5d8acb3cbb22eacb4d627092f494b1a658633cc35bbbc2668a1ca7b9a74546ec29fa623bcf33dd1b34ea2394954c552625315c876a8e679ef372ccef44c77a2646c77c9d13cd8e1d88ed33cbb8b93254d3c8d983a90f35b9de7b8f3678a95ddcc3359192a6b850f63495231cefc1922410b93a9da429ca4c9529b0b729e66305767699e89182304d24cb8ed245cef44c49d4b8b9332f27ea8bceb365) (br 206 (k 8 14 0x1331a72f0e33a912589db17060b8d335b9a64fc9c1db4f54d518d89cad31b71a464fd5179b3c63551679513b9124e55958870c6d135d917384b730c9971bbc4cea290ae2626c2a293345e724e6b2f7362d2a7e1ef253b6a2544edc887b8f74cd471249d1212b515488dd4545d494d4d5516a4a8e26e21db3f53c89ccc44cda33d0a3354b2524f5119152ce344d0a72d3497982add16d20f7a2a364d6a389b091345c3de8a3de7ea5cbc939eea5d847b99ea8bceb365) (br 213 (k 8 13 0x12f061b8cea44a8e1a7694c55976963170e32c56e6993f270b4b8e3638e2e79b3c7997646cf3679c61e6d36d8cf34d6ef70b12ad468b9c2618893dd0a1c691b3c9ca5e51b0d322ecc35bbbc4d68a4fd2744ea2515891de79d4572547524fda55446967ea8e25c96a6625455219e5d9871b14e4caeab71c67b9d6c11ee77a2675c944bd3f7199f4d29a4bd5fa5aa233cb79fbced20eb3dd13a2a3649ea389b08a5aa2215892ac9997aeab0adc7baa2a327ea8bceb365) (br 185 (k 8 14 0x46cd33cc38da72f16f9c88999a8e2d254b04b934dda4e561565631703d9c2e330cb15b8e36993f2712f272b1a87378dab216a59ad31b565c638d2b919374fd591c739545e6cf0b745ced2565bbcda62a22eb6c2dd6a9290aed6095f1e660b4cb149d9a1465bac297ccd5329ec1a6f1b26e9fa5ef324a8d9e72b67bdc28c459b6b56795228da6132cf5c956146cf27ca52ad761b65aa2e47ce5a917299565622d4cd1a72f1625da8d25619697085adb4bb1ec5db0d6eef) (k 8 14 0x535554d497d14f70c1394d33de8a8dd853f1de8d9e67ba27511c6a39da7b8a5d2b1a3dea33106d0f56e6698e395823ac769c7831ec6399aa74c86384a99ea75ba64b23bccf33475b1c53adcc144da46399e7292aa91ca42877a26a1d472e3b47bac6a8e5e623dcb30b7799ee9b1ef133bed25a551d49451e677d45a9145a8e2433ced2e875396ea66da43b636a88cd5a66731a78669de9ada58dc2ae489a2e1da711cb751ee89a14a5a8c99979274bcf752ec2362246eb3f545e759))))))
(br 73
(br 192
(k 7 15 0x3dcd73bc2d5eecf161d4a43b912128a75a36a6af690cfd123dea38924a8bac24fd374c63645d37798f32dca91485aaa4b2515314dcf37911b44b52c6af2304b2548d72a71776da479a8759287192a265cd126a91d85372a240cc55253561516f21a49b9eec124acd16489aa6d224698aa2f350e323cca3586b365)
(br 199
(k 8 16 0x67c5c9f0d346cb728dda5d99ef314358cd38ba8ee348c6dc4c4cc9b44d512ece351d6e4fbac34ddaa88ed4bd7667b5c46ce1236b7998adc6d235159e2ee8e7191ba8bbc5a8a32dcd392871adcd38b8bf16ed335dda26e8f3bca31ded335cbb6d86dccd531472b3cd9ef71ca699d622eed3ad4738d1348e96516c64dd3144d257b8a6e64929e76933272de5312871999875e24b905dbcd4d8ba66898f73ce5f69099386d379113798e397d65239f98929a98da5790855e66ebaa86afa6aa5dc4c4af3618d8b3bdcef3ac77c6c589da79c8ea365)
(br 206 (k 8 16 0x9ba2ec377a366985356f17759c23bd176dccc8da4aad94646d434bd1726e57ecf33779ae4fde6cf0bf9799e5b8d325d334fe2e91a368986097661adc9f35dd6ed24628cd3978c1ab73f3aca1c6e2ee313f48dde678ef6bd44719a617f3757cbca6eb5cfd1b1699fa63171ae6997f2b4bde624a51ccd2f2ed2b3cc4e69aa9aa31b679334948b45cb52dec1545b654d6112b9292a5aaeb51565daf725e9b9615e5315a498e954554c988f34be3343998d2d343cd4d99a6aa9a5f457b8f331c92b5d5f2deafbace344d231e6919c72f26a92902f7a58b4a4b4d4c44c50b374d454d0d4b8d8d299ab92a43def6639d7896a5c95d44cd5b38cbb799861a68b94ebe9a499678bac95db691237995b5ad4b97d667e4cceb24aef44d1b2668dbdea365) (br 213 (k 8 14 0x13f27c79976619c669861a9651b8e5eb70d346ca32ede671afc51d3f2eced89a56979333b62e172ed79b5c6d9464fc8bc6ca371a462728dcdcd779b3c6d8e334cdb97a6e4954391a2e22ebb9469bb3cb1176e136e36ef1c6698b72ecbf34cd7798bb2fcd335dda256f325e4aea69bc6d9e28a99c649b146d3236ef6dbdc9ba2634e5e26e98bcd233ad13286ef998e345d5351d1324a979b65353179a27337b8db5854338c92a869ba66f344d23a5943624a9ab6af95fa5a9aa3da477b13615e4a1cc636624c12b7b116eb58f7978bf2eccf79899bcceb608e333cef3ae37691b162485798efa1d667e44d1b24a8dbbea365) (br 220 (k 8 15 0x26e5f95b97bcce31b7131766d9c2769e6d71479bbac92a6e9ca864cd3f38cd3978bba6ecf2c49bb6e36ef2366994756d4d998b13b67f17099a6f1b2ed5334c51cad9e58897ccd1b54db65153f545e6545614bd45565daf71ca699d63cc8cd0d61494b4a33990eb8b94d79b06661a55a69aa2aa7337b899af2baad292d34b4cc4bacdd3551d438d8b96c4ad92f46ea6a3a8aa6da4a1aea97d667e44d1b24a8dbbc3ccdb99a264cd1b76bdea365) (br 227 (k 8 14 0x19e5b8ed56e5ef338c71987231b71316fa3a7e979da4bde691b5c9bafe4fa7eeb2f28da7e3acdb99ab636e8e34d3f678a3cfdc71724a9ba72a18bb545338d8c32dd332c69fd1e5e2873360d478bbbc97a362ec4fb0495a8d1b6d92554caaaa2a9c6c8da6423d6a959ae5fa8d9e4ad214c53946d1758ca8adebcad68bcfcb6a33371ae71cbde64cd474bd6ef726e898d397860c5d233ac9ba9aa199e97bccb19cb13998929e697ccdee50d371a679ccd4738c97adef73ad1348e962a5c92e44cde6a69825ae5f6925e91de42ed2379a87599f91324aef266a3bdea2624adaa6216aa4fd5392a9a98da492a637914bccaeabcb1ac4d8477d463765) (br 178 (k 8 14 0x1d677cdd1318264ce3b19a72f0b72646db062e919d651537535434c5e65e56958ce589ccc4dd1779aa689892da492de531332c6a8b6125f1999bdc537323ace314d9ba66f344ed251491d363266519b092f50eb34b18e75925bc995695c15495b54f622a79254f5218667c9489cbc75b047ba2697ab65d9c66795b99bced20f738e2e89a46f31ee6794b79cbeb33f079b5cc789933495de352b0a33337bd4450d4bcc955c494754c304753690b55296a9c94aaa6e92d36d209ba14e5a6a4b69bc9b15354354ca9da460ad254ea66229aa5a8799332e4ec57963589b08cf51cf75acc33b6a31b) (br 52 (k 7 12 0x77ab66bb6d47266a3adcf3236608751348928b8d7987534d6ef7099e34ea2ccc22378d44895a5ea1a6e71ab71b27292a9b33d0b3c699c6305b62b28cbdd5b798a9464b970ac44fd335b9c6979a66d86d9a6c17b8d34cc95bdd7e2a4d3679aeed) (br 66 (k 7 13 0x25e8b9b71b5153f6848ba56918b7384db8d8e136e26759174ac6d96e70c6d233af4333266919334fdde495d7472366d8b39aeef998efa3d44698cd2fca32dcd335d2f798bba5e9bc6d5334cf34ad9e1a64d9253a91ab9254b52a244b05b6f71ee8da464fe2ee30e28c9325596626479609224a8c1549192a56aed) (k 8 15 0x14dd0ac238cf73b712892c29ba420e4b19ce645047b9c9399ba43a909fb04b52951369061ac4c11c4d19c964388b15458319175224cd3a9ca5a9620954a46ae46791976872a89514851958aa4619a638c99cfe2e978d3478e334c28dda5daa2f35f91734cdb4ad233ac76bcdae11e69a3651b8cd748c9f9aef367861c953936c99a266d9c669cbd3727e75c8d170b74dd7767962709b71b77845e7e9b9375ecab45d1baf8bb97bcc6bade34e5e77b6c798f34c946cf19e2cd9a69972b77b8c4911d6799c6979b638cd322e71bcd7e4bd3934cdb4ad233acf36b8709b7331d74725e5b986bb38dde34ca08a9928bf8bad65bbcc11582ed2568c9a6b7a5e77b6dee0a3668ca5298659a648d166a914a3aae59e4d))))))))))
(br 118 (k 6 17 0x34ad23cceb584f74644154912b71522a566cf0eb28d43494f22f3255854349d2f54912bf1eec730c9124ea8a543ad7e71854afd66246a925d9e3dd8e9911b3ccf74c92f36c89b4952c1) (k 8 18 0xc161bad2331cd30a533586ef117759dee10b74962e919d617333335618db6c29491264952a57e6198236daea791997bcc6d9c279d4428c5cacc599728bd0c8d967332865cb0c4bd525cb4dde0bf448f2a52548daa263ae5596d86dccd374fc266bf3367e5d4db9bc6c999872f79b3c92a268d88da963d9195593ebf0a55cb4ccd17e66acc4652f556fa46589b5b0499aeab785f95333a8a26a5a7ea2adde61515499a5b5835cc6c99b4c5f9665bbcd596789ba4a4cea2b925f1925f596dbdc14d44a4a7594640afc5bb4ccd232b30d2c7039b94eb22cc744ab240b0d4a225594652212ec32dcc733c529363854e518755598ecd4c92a117619512adc279897e65b348ee298a645d54b5b966559866d9e76922e7b9e698a4697c6582e3)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_4 : ClosedState 0 238 (0x400001004000000000000000000000000000, 0x1f3f4109400400000000000000000000000) :=
(br 123
(br 137
(br 118
(k 8 16 0x56cab22cab9e65bb04b92ed1b35c46926588f6a39565bb2c126bfab97650a762aed32ed732fd3b9285a9524b8a9968b99dafc2cca9ab9429db05e635e3654d474ec2ccab3f8bf7f2fd972b13b24d7e2cd72091549668f5d834d569d9264f96b572e4bb5b85b8a95daf6ad92395d5c5c6ae54a842dd8356cd3aba471f4ed822aebda56a5acc55d6952d3b5496a4bafc60aec548975f96ad779879a4a5b8d28cacc9565cfc2a44d9c25b93f2dd3b5495ef35f9a614289244690d32dcb224943592d4b095ab165894b2ca58dc844eda6559264d96a5d95e5c82d255abd55752c345102b5608b4a973b4c455ed22cb696987f5a5828ca633f1a6228b24ecda40d164a4b521495294ad31515e717)
(br 121 (br 107 (k 6 12 0x145b594a99504b5276a28bf4eccb2bd6a32d16c3a4aa0caca099a309161b495384a95a8e12a64b3f1165c9c321) (br 101 (k 7 15 0x1324596a34a9e4097649963592aeb729eaf96e579512a4b79f93f2deceb3044a553624d522a6a28ccac928af2ad192d4b30aea94c8994391a1532522c4dad526e5040adca95a8a921cb72349cac68321) (k 8 19 0x156e54fd1707f1dca0a2e9fab9175796b395178facc9f96a8badc2ac55a764daa4a5ace7e15e4c5255496eab25aa2a724e6967b2627096c57a5a9b8b89f2a4950b1549c2a8d5415296d55c28cebc8be2c8ba825aa4a57acd3195857d193ea3e59a94a9204c114cb114a5c9622639354c5c8fad45595258c95ca0b749a7657ad49ca7f1790afc369024a93f549662cee2386a62a4b12d525729172d6423944995e50c5d82bb0e32fcab92951a08b95a94123ec0943252d56617652d162f936504c2ae2228da4f967571025ae6712d28b5cbadc9696598d7c9fa9694a6247d579c9392465ae18b8bb2acb32fc47e4a4cd45ca54459b8656cd))) (br 101 (k 0 0 0x0) (br 112 (br 141 (k 5 9 0x24ca153d2d12d5b9c659898add3b5f9aeef12d55957a3cac614b55f97721) (br 96 (k 7 14 0x45c2ed17a3a4654d2b1773f1666397717498ab48c9f923958b32ec718ba4c624ad5b2a69593eab1ec8baec7e2a495a2f250d4451d5152692b21c2fcbb49c5cab48cb5a828b977532d82a86a95c94451d515102b534d5c13eab56d6728e91cad531a717aba14a794d495399f94153ea65852595858d5531495398bcec48d834ee7e55e2ea991738ed62d2bac5e731f) (k 8 17 0x166669a76b264a3a773353c13299aa32d42a765e533b28c74853b5a82652655966cd1363d8c755ad459aa4a32e42858ebb16654cb3548a5a4d1f5a946bf0bb8b96663a42d3ab84cddf572ae45d4cb31a717b0adc5c8ea9495a54428cb275486ea2151f09956943754a89f14259962950d44519431ea76b2a6b8e1c244c72c8bf31c853689134cc74a953b8c5cb88955c54b8bccecb3915724ca1a38812de762ecb72fd5213b9feb4a7a7ea927e3ba3f9923f852777b0abcfe46b5dc58e47c49a465b9428fcfd6612659adce328e9189caae76c70b766aec61571498ee9dafc28d76d777849976beb668ccfd315848fd04a0ac33b2c34b0cd2c3ad368b255c63d3ee3398b846551a3a468bd5cc4a52a14ee5725))) (k 8 19 0x8b2ec47b2e8fa9e4954d9fd2c52d264e4c6b5ebc2ec9b2bd062ec679b13b6fdaf07d4b4795f870a527d764595e6f08347c6f29eaf26eaea094f27aac9d91f4ee7e615714ee8a4ec3895a4aaec9b2acb3ab93f5145593659d5f122beab2cf262bebdd5efe2ae992e289466ea28e99a7757b594b15a4aaa6bb1268b12a56972ab12a98a6c5c962b39c8b318eaa96771132448d28116659a6b344d84a9729326cb36696a112ab54afc52d59b285899b1f4b70aa2850d2db32ecab17f3bab8ab22efe4c53b14a50ce5212a6ea15635d5d3b286d628591b08a52e452952851a4b89533b2864a555312e22b50254a1498cee9ad30afd2d7b34c47aad5b1024aa629b2eeae3128f4c6761734558d314fc5dd5d6b12b398f8b32a495508bb26d5ec1)))))
(br 140
(k 8 18 0x4fc9f428b72b65ab32fd7f3bca5a6a52d314d65e60a731f09fdcd2d2dd66306ce5ac69cbe3e2cd83ad8599deaf24ec6db18e31e7214babc7cef698a2ce55a252b32c4ab609b697ccc5d9b67699e1db575ce4a2bd1f97cac272a2a16ca8f8b74e65ae32cac6a52588793952930499a4a98a728525692a629aa978104b394775feae9326aa5a72af05ad654599a731f1936a448a9a75528af5884c94a58e4d532d5f939534935cca9cb5c614a6b52c54aac9b099cc4b34d90e8f95ec122d6e2dc4995e8fafcb35c82bd5b5fd5ca2a5e305459cc7ca5a3e934b57616698abd1f29e599c68faedb62634f1334a57e5ca632b1574d6669cc7da6f3)
(br 139
(br 143 (br 121 (k 8 16 0x958f654abe55acc112a52d66a0e6b1ccd3f4d567495520f6258d75b28a99cadc2bf1562c6399acab5f916b7073ad8a92355695916b9272a2aa6718b9566b6b594e59824dc33f4b55f505454e45aad7355faec59956548952856e29f394fd5961d550a955b0f5b5db6c5f9762b6afaf7572729fa8aadaf7af17b9fa5a9ce64ada67415b93f5052b4bd2d2f2a08dac2d15331773970898a7365273a11844fed29ca266acd2a6b9abe9aa722563dafca7bb85cadc6db1ea72ecbf14f2ba78c12e4b72f8d5af2c5d4d833989c9355f95acba9ebb5cc4bd314cd5acbae61dcb7a7aaec6d3) (k 7 12 0x2dd4f55a96d3296bb141a5a66db1294c5c252d456dcac699c62ecab29f4b28b3b4cc2ee8a99a76e35b899d14a2a9f3b0e22dd2db614b4cd3b5b96260b4ddb2f0a7b0ab6d2da65d94514f6a5c20e34f69adb4b6d899dacdb718c71d5bad3c6d39535595631cab3a97459dce4176625674b306a29773b31db64e5451634bd8b4eed2a294f4ee82615ad9cd2da65055f515c725)) (br 149 (k 8 14 0x15ebf1294c6ae9db4c54eae9d93bb5aece3147b0a6aa5a8aa0a53250d3aba767798e579c72f0b32ed7e7199b1b0ef5355a15e50a62ad978b789e1de5f575cca7cec59abd8255d2d24ec133636db12956531ab8dbb9a7658529928b0b4d535cd3b97a36ed262a09554c4b92c45490a52d26a6afc9aa9a4c5a6cd12653b6c9aada5496a4297266aceae52c2e5a659d5c97dcd4226cb529c9a99ab32e470a6abf57812552bf3365af32aea2a4e55c93166af1532d17e598b3c4955505315ca163634ca159c58a52b313598b5ec59574b4a12bd671b4c869a64bb46e5ecf) (br 146 (k 8 17 0x55c8329cb32af730ef679825f9572bd6e458b1aaf4f29db628e9ad5c5fabc9ca85662bcbf36d062e6c1af7414d54749c6c24cb32fd6e768bf24d9e2e6ad8ef6320ca731293a6ab324db74b1572be3653d57a5926bb1732dce15fa9e2fd8b3bd4f1de935d9734bc585bb65ec6c199ab9bbc5ecefb9d3db73b16555e9e5f9262969ca6b4f3be76d30a12bc50d6c5cc9b4d4bb2cd5eb2d3d9a4e4a5a4c9ca8aaf5f829d425fd3da6f327ea3a6293a720dbb1ad73f46d45498aadc4814d44fd8e69adc5b96a5c98263b6e76e3) (k 8 17 0x54cb367c6c5bb8c55d39b98ab2dd761ed9edb34c5f9da6789f294cf2dd76458cfb985b94a67afcbb49816f576053b3b6376319a499655f9da24d9f735585dafca7a98992aca51265ba6acf3b56617e60adca716ecf3b45f9726098e7699eb311b5b98e4e59eab99870d3c59ccd3b059b05732b6aea694f29e5f5b1669996153e369c96397bbdb636cbf2734f05bdcd7f3b3bda64bd391425351a34cc75c95a5aadc9aa649ca7c639a69aa946097eab2725c93946d29508ee49a5adb7194f2cce3050ad257a66615b9265394f5d9652529545535598a124dc6c10ab57c2beae96ade9e598e171a6acd1c227ea9254c5a9e3d8a6db4e18dab7574295f15a4c99ab7384c994a5baa65a4e5334fd262a4e15791b24e6abf2a65fb4de731))))
(br 121 (br 149 (k 8 15 0x54d1f6b597333814fd290a8d2d454d71e32d0e90854b2cc12e56a45869e3c872d53387116ccad24ca628d96a46c70e3cde3059f264ad09954916679a672cc6b22fcd34099932255d666b4f0992a52959895484b322ca92349fa4c564a99fa76b16588fb2ca76d865ad54f22dae11ab336cccb5d7232cb969daca79428f94f17d3b162569cc49a6d7e4a4a92151f4edb66b8c12c5a616759624892a329658a91269d922b532c54afd9e24d45585312851f4ed72ed) (k 8 20 0x2e72757d5b52d532b2a9ab6b99973f55c93cec72a6b1b4bc5c97e969716146d1dcaca048b2567e2aeb3ab6acadab28b5a8cfd2d4ed2f548a9ab635cd32e6f22a6a9564b1c2d056949c9fa4f454b52f15359d5ba0acaa2cec5ccf5b62b2c11c644a845070ab6aa66a282c12fdcb1f1452d33b55d2f4b5b6172db9e8625792e559a08a95e4792e55976c7d2f9fa435512f47dca0d3155732b5522a53b409164a9cb1f9f8acc7c991598fa76819ad3c72a5e504b1d3e6a3b535505b653e96908ad9fc6d29e76d5c914be7e395354867619ee5282db4d63731)) (br 103 (k 7 14 0x728b3a98d71e66a77aaa2a442ad67a4dc54cd553769532faefa794f95c6c3bd4f173599dea7d4ce529f2b8da645a93ba79da3b4bb24c76a842853b3b49354932b52c636a30e54d6360d75aaa4994a66e152b527e995667a0fa58aa4994a4548a9566a24d961938cbaa4999ad3c5abb656cb2462625aa829aa7b1b51d3f48ddeb7) (k 8 21 0x17254ae6b28a7cad23abb0428d8e1323e8b95a94ec771896a3ec7918b73057648d7952d4f4edae53d6b5e5a72f2569a849d4d472dd3b5f92b4d5831b17665a365b85cb04bb28cb725e4a72acb16e564a965d8451cc65d8b9c3a531b5a870cbc5bad56146c5ab2c7dbc8b1152cb2dd1b19635e5e8d8c146e6e4ddc632cc19e9de32cc18fad40eab52c59647a36609de8f9f6d6182a5a6e9da475723e93962b0b2c7793b9bc6e8226e38e3f6b26eb79df1b45b6c285674dd3567656a5a764d54191ab6c289f8de5fcad3b49d964accb48ec248535161ab9969dcae5e4d52d4ae365b8db54d3f2764ee5e65a372baa9572572f46cb7a7860a5f2b4dc9796e609733b1325cd842ddb653e569ac6e62305232d65b8696da76cb26a95cbe3eed))))))
(br 107 (br 143 (k 7 13 0x65854b2cab4f8cb1acfe50dd62a5432dd5e25d372ac76aa5161da5aaa52a17f4117e58c945cbb4b559cfc16e65a2ccd304df96a5babe7e32ab51f5873b42dcb37696aafab8bf335d6db0564fedb5ec4b1acab30e9b9568b9f9d717) (k 8 21 0x59cfc59a4b2b16a92b6d2f061c852b0af5ab6c93ab8b5494c397850d5f4b1375b99aeb8bca424295ad56b5049fc94c358cf4a88a33ad7e2dd210ff5357865a76b511a4856eaf185104892b56e4b4af4ed7ea906587c732ad534f84e55d3b43a5e7e4857b54c5cab22dcb12d4bf5485496a4b9875b60e433f4af0e0b35792e2fd533f12e459452cd5e75a36db13f5b96a65c86fe16e4bcfcb560ccb2e4549725756eee3acaf28c9fae4c3b78af28622caf5b8af659873fb387f484a8cac5a97e5b9865c95b2fcb954cfebe27e975bc95a2c4b96a5fadeeb1d74b46e6e46cdb27e95afc4b95ecb30e5e1165a95eb72fe2eed0b55785cbb46117260a2c2fd524a943791525cab29ead490b0e7e17265bb56b30e562dcb9304b50c22e4c145af22e56b3f6d89fbb57930e5f15)) (br 139 (br 113 (k 6 9 0x16e9727c6b12e4991edb2fcab22cc9a8a9c95f47c90adc669629f2fe5a2449747d394b5212dd42bb) (k 8 16 0xa19c2b6a3227cbf2dd275716f7b0935fa5e2fd5e35d8c8b15f4b16e599562dd8268bac17e4c55f29ab9394fc3a99ab396f574985499aafc0929509195645ba3270adb2996854ca44492254972af2858115f5b519adcb6f22a72d63cb3a9f5732eb391e4dabede17d98ae2aca4a96cfd4b51412e932bca19c88b2be8a2a4e196ca6cabb11996a5e9282def6a19c2cd2ae9695ec115ec315ebf94ac42c6ab27eb6a2d6e12a50adcb32867093f1e5294b53958c56d5d6ecd5d9d61375dcfd570ab5b837956bb2dcb92cd5261d572b686af3adb61675f50c9faf6b197b58cafd5cbda1d76b76881fce19caecaf093709b6b6956224b164d525bcfd7f1f0ab5792e4fd2d214af936a196e2dd0b452d58252c64d4b495528c936af2ae57a5abb28a2ee7e975f8ad27cab94296aec4b576913045656d9fa629ba5c60bada2ed)) (br 91 (k 8 16 0x1154f4930fe49ab6ed13e60b8ceb13f305da12e459d617bb72e2849fbb5653f9652364ab45261b668cf476952619a3655d898b449ec841a2a0a5e7e8db6dc611e5d97e61c84a5b445d91675b6e5337054b2c60aec8b196558c15dabc659525da54872e4a52f2c7ac69b96acd2fc3f916b39f93f07f2ce9bd14b59fd042d57b9febc0ff7b2d67e9ca5b9928c5d96a51b3363039b2c932cd5b4b95656d7b5185ace5291967317c6906e3fa9e875dd5da21161b8a0a2a8b5a915a2cfc2ee655b4bc96643d0515247b79f9fc4fcfea296aaf2a6d9a463454f2d5761766f3b4b557d5db71f) (br 87 (k 7 12 0x9b2a4544992c4ed54a1cab9dc4da5c2a24dcfd3e4fd522aeb1a874f495ca12e3bbb44bad54f1767696b576dcbc2aebf25ccb5485da5c671dc8769d660b332d52a899b3fb385aa5c5ad5d67728a95ad3b17f430872b6862cd1a2a27d284ed54d5c1db89aba62472aec299c28357a89dc236a254d9db71f) (br 143 (k 8 20 0x3945a9a2a1a4aa957c21c476d94a49d446d96649b84338b557eae19c68a83574686591b510eea943a6e4955370a7cad95764c2ad7e5986f5d996cdcfd7b438659565dcfc0d5ddc6f6dafcab15691aed5b9fd5cce4bd430bb2ac6f15d5b6ce7f57c399b17e5dd5d7b61cee152a1b373f5ae6e7f0cb438ae9ba2c3b4996096a669961579fae2b3d455f6882aea8ab6e118e7e9f1259fa6ea9152afb457eeb166468fe9b9521a3715f8774dea643a8c10ebb6d8ee3959a9b854a863fa6f3f3957e8f05f4ed9fb8417f7d295594967f5157d3e196bf3ad67548234a5a89529f6895118c8d2a454ad692afdca97) (k 8 17 0xdb27ce54ac6d9153b4fa4866259a8626ccb61868953791c432dda71c870f3f07f2a5511263fade7189b298b5244bcda521c3a5ceb9fddc36ca8952a1bb44870ebbc5465cf67e871a276af298aaa05cb6c995f559a096a61c54eb4f4659512a5a254682bb06d996e157d2e5a9764ad5f3fa861773b50d52ed9fd5c276879fac61766d8ed9dab73f4aeae2d287a59578d95751d3c5daaa28ca0aec93948bb2c675a969f97c90a5a7527e95e4ca2a973b768486aabca62e1465c737)))))))
private theorem closedC3 : ClosedState 0 238 (0x400001004000000000000000000000000000, 0x1b3f4109400400000000000000000000000) :=
  (br 134 (br 101 closedC3_1 (br 143 closedC3_2 closedC3_3)) closedC3_4)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,false),(129,true),(103,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,false),(129,false),(125,false),(124,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true),(133,false),(132,false),(135,false),(129,false),(125,false),(124,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1.result
