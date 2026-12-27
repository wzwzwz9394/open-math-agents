import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H2.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x40000000101004400000000000000000000000000, 0x44004400c4408000000000000000000000000000) :=
(br 133
(br 144 (k 7 15 0x5396a25317116a753cb56786f22cb531e06176a722db629de6a5276564ab9972916f3b232168c32bb18abae7294ac6924d3b32f0e565492b2a4cbeea4eda6c323e9fa569dc4cba9a69f8a70cb4ef0e69a96c31e6b5ac861b4e521a4814a5d3272922fb4947ccb284d21c97d604a22937ddcaf2a6b4331) (br 140 (k 7 14 0x17b2252b03ca94c52c65699df45466f651512577558d3f22cb29e54a4ee265955984a54705094a986592266d2ae4de06658cb9fa669493f4a63f850bf2dc8522d0740ccf28c2062ec72d54a5d4c127699a6f592777d5961232aaccdcc141d8749) (k 8 17 0x29ea19499ba67170c72fe5e9b9669da2f130cb36e5ea3a7e5acd353d3f36ccb5f94e32d3b878854ee2e20471244576b2d0b2a99122c5159a4902a567cacac9b633e7e9b85598e5d97f0311363b2cfb36e5e7485fc0ccb3ecdb0bbb8ab2326addf6932b2b337baa871f0c31815958771186591b461d754923ea4a958e2950934d130fb22d3f25cad52a12c74a8a52aea1c7cc349d0f598aba3ea4adca4daca48972b52aa58b8aba86305499797e32e1ec326d3f0a34c92b092921acad4aa95b7292fab2ad24ad1747eba2131731c95a4c4cb72e09e6bea5274abb1f2852a2fa609375f6d679a8697c5d2725ed2cac849d22c943d12fa3917d6a502244d2510bf3cd2f8ba3e93ee44bc4ce2f6b3489128e5460ca69331)))
(br 121 (br 144 (k 8 16 0xb0cbd534ed134fd1706beaccf2fa9d99e9bd28af0e8b52c47230caf2a898df481a6e8b3f852a9a791a5293a4e34314a1c4813452a50d2910294d255a8d1592b3493a4fe655593a4b54e53615a2c96b59388569a34946d7c8ba7645efa30cb5276c1daeb2254b11a2b5d6495e867228ec332cb5748c345c41ce2568c2b5346532728eb1a56be8a4afb274ad63a98c32d4d19d8c3a8f274dcaba573bac907a6c644c5765fa4e30caf2b2a69d291568b5c9d172bd62d3) (k 8 16 0x12b4a5270b2244d260a525f673491314a571a4aae850a5b14d350e5297a4e26434a7234d32951654998a82af12a628b32b249a7ca8a8669b6ca39b6a1c5d5e2343a52aa4902c550d51528db2cd176b8a4ace4e19f27545a31f17b5b5433dcd32be72147566729fabca58f834e731793a57032da3464e22ea9b156d49d439c89b3154349e522fd2b2daafa875d206631318554c954fcd193a268b94349c62a8669c5cd194c1c81a566dabea3a2e5a742a68428a3ca539578af8fc5c57a670336c94a772b4a88fcac2555eabc5c5ad33a3a2ea6c0c4ad5edbc292b4e46dcec61a4e4ad27ca8c1bec5c5aad652d6b8ba5647db729a4865c9cc317e5188190a811856aa544da319)) (br 139 (br 105 (k 8 14 0x15e81d745f9ac50ab531089466fab88b23692990974bc89dc4cc38ca82988b329c9da06ad16653a66128120649d2b4cd67c7889abd03b58772271f23e90c0c93a8695a0eaf306fa21303459bc639652275740d3b29d0e9888faaca72b6124c509488a72fd8618a90962138df132570757d1c2851f988b3176a78484dafe266185da343ca5463a845386a46a64b157b6c112a110750a1e26254ad8483bab4a161850c4cdb4ecad2c55eb7) (br 109 (k 8 18 0xd1121818a73058659a662ecd12ccc14698f535212cc5d9a260a34724cd0344c8e266a525ca72ccb1304a1234aa2cd134cc599828d31d7c7dab68196689a662774d1421920650a773716321bd8c7cb881b1cd12bcb32c4bfb6a6c6893956a5615a68d954940d2b4eed2bf9f612cfb4d8346fb394c468c8484dc54d46d0c8f9332eab0dec8fa77b3102b8a35a52fe7dd0d97c18fb4cd3be29094e5a11a242982569132953472524af4ec9e18f1356d3b11a7dd0eae2925895aae9a32942531b689731cafa094eb717d4fd4d9d93bb296d81a3e47cfe1763dadb0329290adaa6ced16428791f485234b126495578952048fa24ad20657a658e47caf4ad8319) (k 8 17 0x50aaf132ae50a42c32ecba881848bfb18bfc789f13741d5b90a5c3c922bf52a8e292b897190a9490a5e3924e9792d5e0f2b192f84df4558f6b5b224cd7e5ae425f272a163a7f0315e9393761c3c47ca19985794327234b750d19058abc9131e8eaea62ab0bf8f95ebb8986294e48a8477618a3cdcb5afaa6ce45f70a36a93192329c8badf563a4c848f91a93d0606d70a1986bb18659c3e768385f632a6ce4a3c7d3f5052f242a0c9e0650c2ceae9d9770f95b3c2fcaf16eab136c7899295f53129484a72a198b1f1dcada9250e3e50e5f3b14962a872b5d88f14d6b55c4e54990aec4d8be50b1ccf81bdc3de924c98d185526fa6930a9901c9677da494916782c2ee462abae0b0ba153672b8868ce57918699a08d114dc0b3aa15244bd3f52a8e98c7e52fb))) (br 151 (k 8 19 0x1b743286fb4c47b98b2b0c557d4331d769996e1a29598b092bd96212d17d99e16ea1bddb66bc7c26489a891a15b85254d10e29b953a89fc6da34c51b665d0e1223549316730328250e5616ef731d3335c9595ecb2124aea22eccb4698aa1c0e3f070a16397e839f617699becd717b5d90ab1a7e99982db1b6c1b1d6e4cc5c5b6af54c83b445f87f26d5f03af9032fcc335cfb629073ecdb18f034c6871315f50da231543958cb4ad8e2ddb6314b79495f2de7236d2b98c3c32d5e9f9f66b863a7f418390387c9ca19b61496dd0c4dca568cedee1763891a5598af736e569393b4ae3e18b2b839495e474dc54d0a49d2c549d5e5649b57ec6c3127ca842abcf72948d256b29c94330cad296f2d12f249d639c97174ad60721) (k 8 25 0x2570f4dc1d2b787c849ba564ad6d87c649099634d199c8f7a1c7c1b667d0c50e12d3958c3011e76a3a9e2ca86d15baa65597e34477659a62dcab51d8e95bdc69a32db18e909eed789869c857b54cd11a627cd189bde4e2aeb798ea1b6c55db690a86d312b9cb3a36d2b34eae344c736e86f78f89dc853f31c46656cf0cb468cb5bbdcab9d25ac4f2bb4d2b6a9d5c45a66e95b8bb1a256abab7b683da566bdae32db87869996aea2687a924a93f2b069c4d434ad1644d3f211865d99630e6654cc395856abaa9aaca9a4c54d2ab8aba90adca9b0e26c715789a66679ee132ad65a56d18393b11a345715b92b62c3d271ee938b730cc0d1d8e598c734c9b50db7130d11a35d4ae731f525f729)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x400010002001004000000000000000000000000000, 0x4101c4109400400000000000000000000000) :=
(br 101
(br 97 (br 131 (k 5 9 0xec4f1e67718c7c95a8daff3f4d49fcac27499314a14b899cd4c551a7c39a364d546d1) (br 103 (k 6 15 0x314b124eb528c2fd3a5181f5313145540a766a4c9429f1dc2fd215a89bc3c9f51be4484b14ea36b31468db442d48d34499ac92f2672a264f984a8ae5) (k 8 20 0x2ccdb25c3949f3ccfe4bcfc6d91e12c8136c1fc8f9b9f6b7729061a2b779811ab7729a2599fd5a13ab71e4a117b4845b36d234ccb74e95a7f26e2b699cdc835ba6289b34c125ca34fc9c98a661677d9fc974fd1b4cd6f2f4ac4ac8c8e395d5cce14f257674f99cfebb8a315a599834ad3364d469f095a66c9a8cb34f9fe6e1f69ba629f9389925e379264ca42729217cad49099a79acc6d93e93a8d2e13a264fe429354ad829f1324698ae524e79acc669464b9e6f9539194c49e99a58a5e25f373ed316d897bee429d27e7ca5e909b69709b6da42b525e5e67aa4a8a53d374bdf6e55bc3c9ea568991b43c7f2567094e976d899a422126914d2f4661e51a74ad4f89728df228da2bf))) (br 112 (k 8 14 0x212a91434c5528d2c4c117ead14e56a82cd19e43d5a30aa936ccd5f92b36d8243d3363a144e98228259a672b50cfb4668a6509f1f2ad1b70f3cd0a4fcdb3e4b33290749d9467a1e8387d29ccd638ad1a68499abf13ebca1ea099ac7428a12c40a10a84a5aa933466b1aa12742a31c5f98e8512854a145d3344250aad1569d2c46a174205095f9568525a84ab49d2c48b5512d1773f4f887a7c8733e562ed1b7c966176a721e97a4f335058ec5) (br 132 (k 8 20 0x1676b3dca72fc9f5f43e4d11ef53aa90fb2a8a26ef92a459cad97b1c9398eb7d4d3f0fb7cc3d6a554d127c3fa9e4fd4d5d4fcea08f97afe93a7e59a1f3d675791792ce7b4f1596766f5527ae350c43bedcab71ca4f52f3351354e4e7b9439faac5f93e0b556ceb27aa8814fd853e45a8eab2acea2abb311825bbee1e4f52f31d4344dcadb2aa5561e3eeca5d8ca4c53d1f2bb1f29fc3d6a1ef3156e8a13634aa4d1185194b39e91242a6440a75cacf) (br 137 (k 7 12 0x4ccd316ea7afd21166688bf344ea799cb2726eb58bf0c13e99b2f6d8f93952b5597f2feaacbd6e9092154d231cadb1569791e4fa42a9ade4ec71554ad565d9212a5533e5621a34f2fc7519a9f5b9e7070ad0d266b948d1d5562adf239456be5322aaf9564a92cd621674f1bc8f2fd6ef7) (br 102 (k 8 15 0xea56b1cc118e5fb44b3394908932149b2248d6896672adc1d4c7aa9555155a31e56878f71439eaddca991514b493cfe0e28d3f31d7e4c4569126f5044498a56a9caaa8a429ca990fe5db456e9f12b5556a5552b3954e655553955a25cb312641a6659c3cbb10a328aaad3956e2aabe9caad15a993153e5f4b74d4d155be44b89bcfc6f4bd6f43d262ad7e12f0749c4c69e93a670f4f9335754111a44b44b55bbcc12ead27ca128d8e16a9b25c9d7b899274a13e444942b55395348d5b4bd3d50c5a93b314656e2056660b6c5386296b375ba4e1553f9465da7e0e0f4f3505272cdeeb1) (k 8 18 0x58d5d0d15aa6b5125ea89ef450db9b8db4adef332cea9c6c524799a691d3ce30c1b5cdd07102da95a4ba0e9bac89a9ca629f628cfb30702870856950e9a98a58db48231c9b4d443ad4c59890756d31a296346c9ba6333184b5182274b17d875174292c56a872a828d0ea73449910a2a98aa2a6b310c24c90ea2c1c4c962fb2f8f71024ba373d18f0718ea9cc47993e599a26393d38d3772a1cd2166832b49e9f6a2b9472bcc639b643c8328cf39e95398a0e9b398839f6831369f13ef343cfb27))))))
(br 150
(br 114 (k 7 12 0x15b63c9c93d8d453dd3f1a61b655cbd8e18ead304f393861ab4c1779ef1305b9e7275291334889b1ca3c09275458128d9a19a89986b99ef79104bcb46b33718e678ef61936668ef3de26b1d0c3ee4e7b9dea1ac749) (br 121 (k 6 12 0x13f27eadc1d1950c9994737286add142fe5e9fa869bbac1d7334fc9a99f43839664d4f99bb34e120e4d54954d3f3ae6f2705f964aab0aa2a062e54862c5eba25e5fb4aa5595a23de4313) (br 93 (k 8 18 0x25e7bd0c89d9cb3c1d375e5190a15b86a2e8e23d8c33bc935195a5249bacea4e171a615072b51bcd9133ed43524a1c66c616650c4cb3aa7434dc9be6489ac75d22684de5192a6ca0f254e3475174a4b0a8cadca346f4aa51591f5d6449625699a2b4f9848849c3857043ad598394656c84310b76195a70d24a952856a9429559619d7072297316f8518eabab4899d6669f3072aa37552c67d9a62845b946a5758eb4847146c8f28d8670b145191966982b196375cd490943839437d921614b3de490aa743899736363259c9f9b67cd0d35466c745) (br 86 (k 7 17 0x44cfbc8a32b1b45496341416392e69ac713528a5ca889a0e9ba92a593889b1cd32a8b73e4a584858d7e699828570e15b5068a9283a964e18e5f98690a95d189890c4c2ab0eb2102ace64d1484f96696b1dfb35e4bcec452e2454d66122fcc370d54608156d1c6ac68c989aac4c89a0e9b8c7215a3275291358c31681cc9a27cd54aa9b77966919554a570d94b39de44df64855358e86bc8c6952818cab745) (br 79 (k 8 17 0x1133ad0938442523bcb228cd955916228eb2619c293b14c8a928c889a929b9f650adc2a56f651e83d4645b24d461335b987136049fc9c0f4b1cad660e1465898e6698a8124e62d25213aa9431e4e669833524e678a2d9d733ae0e45ca36152741e264bd5f54d5741d3f8c907a4d8c11358d4a53b0cc53e4a92acb18397f60e6c3038558d4ada949ca9134dd19b2a8b8d24eb19322fe97c4d49212fb22675bbd6e1d63e65e89d8d6757d5b227574dc89c9e0f55) (k 8 19 0x516cf0717e83c4c3ae0f4320e759c34920f19077cbe267da868d8cd56458bad1349e0e4d5950c73e60e7dd8c6da2f270ef36d0290c4c6294966535c8af67bd6444a6a909f2cd16e7cc24ea4bc3a99b0746c4244cfb46d431d689a4f070e2ad67cc1cfbb190793890a96265e59a848a4a6b915ecf7ac9d45e41d1b2dca90cd38d4a3ae6abf14ab108b27586588f7294b15f8892650963979669d47a46d4316e5f9630708933447a849d1c4992fca350d1b619f25888999aacc8477d256e7525862962eb18b130992c4f936ceacd09d3ac24e12c9073ed592929abac3bd5940a431349d0912f899f6a1a363bca93e4b183a0ccf55))))))
(br 164
(br 117 (k 7 12 0x22cb54fcc1615650d34be66bdaae4bd5f8dd5490a66a19468d95550d1983d8c5298a99abaabac66090750d6330491ade7ebb0b35b85896a50adca361921214a362976166b5595353158297c3c43d27ac9465f868c1d19c19434de5e24e9f97eb358d353467a41e42f3) (br 112 (k 7 16 0xad28447b16bca86bf31ac131c10a34bdce336d7e23d071b6bf6184fc1d1b67885608c143cbb63869214a123660e34839e659d2ad44fa568797610a49afde62fcbb5685fc1cf3d2a94428ccad485499a56d8ad52899a4edb236b1a971a296bb6509321582978bb8d92b798b2c514320e9d3dcd3b7863c1cf33dcd3bd89d3dd275deae43c692acf7b18b1a4f0736d2fd2933274f734c34d8f1b55) (br 97 (br 152 (k 5 9 0xcc9e72724ec134c5698279a1f6325f5d22e8799e97c6c51982558ef5f9b733) (br 147 (k 7 12 0x5e46c5a52a833592fc395c6799a4b1aeebce0456db4a7a7e69b0634cc71fca7c3d6e518e534d3f978b559581394a160bec42946798fe43cf3348b39626928583370d346eaa20c9f56ec64fcb558de64bd5b07) (k 8 17 0x2d4a12669fa36634752b542a5242999f22ccfb52a14b9ab6b290f48557b5a469a91b13f073cd2f2fd4a6923660a6a7d0d3bd92b0b75aa42f31c6e545c63af6e4dfe7eb78c5694e548535ab89d22d6f5745ab4b3f1e65195a42b94c2a6ab7b061e3bd430b5b7af2b9cdc9fc1cbcae6b7a6bcd0cbcdd076455762ed6bd93741edf9945e675922e15ab515aa53146798ee59f8851a4ab30666284799a41e449aca7ac187a37811674bd21528fac093f43d575bed69a89d17b99a1e850aa344ee5590fbdb22e52d4c54d555acddc5b946564a3799a68d98221eb741cacbcd1b2c935108b55955a5eeab6d12350d5556e0e8b8d9c1cc8a82f32b5192acc19fa36155909625fc1cc1998fb4ad193061f63))) (k 8 16 0x182b796a3deaa62ccc8badea78b72b4c187d8c5a98b5d12f5b95667c6c25c41082a1ac89d6344395250982b598ada20e569cac718ed3304aa0aa589a260e943d2758d394be2345fb4ab2a045f9836d08d5b8f367957313e46098a699550a0d3419ca4fa1eb71ca87b051b2ab0718a6251b4c48168887add82698c534e6af3348b32daaccdc68a6ee33ed072c6c6b033116e7198e305b62a4b167a6ce627d0f1a260bccfb271956956f5ef324e9553ce36b18bf67cad46d8319e55a8c568fedb9986798e719a6b746cad3cc5f98e4f99e33de7071a621eb76398afb19e5f8851dca62fcfe2c5072fcd33793a32a5))))
(br 171
(br 59
(k 8 19 0x72b0cd12a462555959cac719eb12aa4f5ca87a3c6194e559526398a850bb33666a2a129f9d6878d333caabbe7a49dc62ed552b293b9467c3e6e58d0f8c897d556389adc554e54adde2572f63a4e1b6b7879a67ba8c5b9134f58e95a2e4f61e113639a28f284b69c245e1355778e11cc4f5b677b34c7345ee49c8ca6e7bb350926e8cdbd3f385a6ad10fa7ab64fc9743d2f19af733e6e718e18c869b3cf7386563dd2f89bcc7294687877d3c679a7093acc31b69ac9ce19e9638cc6c1e677b34d113e529deeb5d9171356bd3e278de4ba7ef35bd5f146a8a7eef6189f554f37186f1fc8f26a709d73f5bda627ea52d5453e55558ce11de9fabf2b13f6194a7caed8e25679b349ed8c3ce6a4298b5925679d149593e8db859f07)
(br 73
(k 7 15 0x117066db559424e19ed9c2b275a133d8798e8bb8c8798e91a2f5b25e3ad6b2b470c6d2f9eab6ef1d6a5a1270d54798c34d4f3214c5ac8f35290f3bcc7708b74bd553cdd65561337077b34d3568ad6192f3dd46608c17097f4bce379cac38cc336e2e4bd8e9b8b72ecc71bc8f18f6f57dee55468ab4b777c4c1d6ef619561de4b90ec35d82656ac33e495ac6aab858e3ace131da63ada307)
(br 52
(k 8 19 0x72cdd2b07ba960e959c284d54779f272a24839273ad09aab449ba264deaa68a56554d183a37d90f343ce59b9274bd1346eaa11799a6f558395595f0495a423bc83a27215ed2baaed46c5a15ad864da26224d12059a20736549d6394729f355848addad091ca54b2a5a98a7122702394c5accf420a7a66ab2204ef31cb2274cd31e425955568db45a98ab2a8b191820c3334eba7aed8d266f32677f5cd5b83899d8d7f3ce2616a62a6b0722ef3306563e4a94d66e5fd6363499ae6f344d5b2fe89ab6c6bbc79b1b37da9073bd3749d133ac345e697a364cb3479b8509aa9373bd2b23c9926ac146eda24268ad5651d47cb14b716e8398f3521270aa454a6a8398b5918aaabae7aa1)
(br 45
(k 8 19 0x7d3143956e978acb959b6355a394a53161e798a7ab2e5694b5317b23cf823cf6ab68f93cd2f25f67aacdc5548f5698279c4c315e6b19334deab070c1ce98a31513aacac314b3a429599d9a30ca72aada2ce9f99e120d662b345518309cd8c5ac89b549d73d0e1665022d4b77c95268c6433b024d8c766a127089b38552ac9d62b49ad54689f2f39b84f976aacd5374fc54ab275cf5458390f6357f56c84a37552aaa2c1dde5fc84d5460a0f633ce2633acd20e77c4ce15b5554f656a1)
(br 38
(k 7 11 0x226f320e56e4460b230f0c1a28ea5a98a9acac83a277921270cf44854a6256945e13550ad2b284b966e514f339563898f358e0e314e5958a9664f9346321a65498ee13ac7c9f509aa8aa8ad72c24555667a85)
(br 31 (k 8 15 0x695174ad212aa4fcd154d219ea264dd3d48e0e60ad4656f283a7a4247daa9d4849c23ad94638c333642384ef31eba30ce17c952c52263056d95d14304aa644faac899b68f3264a346cc166ac6a28b398f3d41e4f3526e4fd53bca0e8c881265099e92b45c958eb9948467702ca96ef92a58a1679e8f343ef2cd464cc9a36d2b689a0eb6a32e121eb1a2709b292b2a444ef2f94868a121a7aeeb1a4e75b3453d7758d9a3351793986759047d186639b6e10f3709329bdb45ba368bc26aa605591a259b349ea270927a84f049bab2849de89de42659a84d55ca85) (br 24 (k 8 18 0x9f5542dd2f878d35d935798f3b6aab372feaa8bd9f268cbec6609e713052d3d373ad135db1a56ec67985667ef363545bc87cccd35aac1c31cbb33cd38394679aaab69832b0d15a98a594849c2b540b426d830586555b463b366a549d64d6b33d07ba5ef33956389ab61cac69d6b74bd0f2a69fbcc798a7d99b862bcc8358e0e514c1394b4b1656394879cb373bc315e6b1c1ca2caf824cd3f4dd2b43d63da90718e628fb131074af32d0999bcb34eb16a79b8509aa8f32573f2aa879e668cdd45b6860e047c9326d902cd1865544caa9cb0919a2a944eb2a5599e8d131470d963285) (br 17 (k 8 17 0x10f6355529ea29d64cde6c6ac64cefeb9945bcab649ceb386ab070fec6982b18c6e45795565ea5a8a79c4c3056a528a93e58a9a8689f2f3b68f959d35aacdc2b4f3529455a8ea9a8f33058a3ceda43eab2b061e04822a8589326766a2655612708e1548a93452b4d4c5ac95375cf4878f389ab631545958a9594a53966e31cc58386892150b34eb1f466aee2862675a94839e656b849ba3709aa97f2e737226bbd547995a49d375deab0728b2be0890bcd3728b2b43c75a4e34489c859a484a970a1355da8e543d2f0f979a1e565cb37554aa982689e672c4c34ccf79aab07bc890bbd2b54cb187d316573f12b799a33724345b68eb24e6992744cce53d27cd9d6cd3364c9d76d1797296b591f272aaa552c68795a2b5ca665b15e569aac267a294413847099a62e646998e6696ef92a4b2b463285) (br 10 (k 8 14 0x9ba0e958e19ead470a123a95d3454b65212204611559a4eb1a274eb551de639f254b149091b304996686747f2ad02f3acac693cd489ada41ca33056d95991b1a1f4519a334d14854a2de12181bfb62c6d944250231cd152a427c9c35521270ad55a2d4c528a6296aaaa7b072aa5aab4c19588b99e9fa56d6a05212a4669c2f91215299aac8fad1799194f477a57ad2329ebe4a927b21878c0c9d09564a7bbc7bc4c66ac6accac84a2660657c11099bab289de4226671459a2aa12accf5ca85) (br 66 (br 140 (k 5 10 0x29441384528b22a9c26698b992a4b2b447099af9) (br 158 (k 6 14 0x30d273ac93893ac7674852b4fcce204dbcd9d6cd05a9a2bca059a4c9d76d04cb029fde5ca5ad647c959728cd144a93aeaa552c68795a2b5ca1d7996c5795a6ab09) (k 8 17 0x27f0f2ca528cd4255972cdd5b1ca79c4c565ca7098aa2cacb28f362c1cb1aee142a5898b3a951341e4e758991f28912fa7aeeb1b12d11a290a84eb668a5334f93e92b12b99852a7e83073cc69ab5c2332e4b12b4cdd1b84d547990f26684b966e49ceb12fb99c713aa852952f32b493a6ebbd560e22f452c6bbd5657c11e63cd2189a6ec694595a1e1de9baee938a9899d6a511b3dd4a7d12b6891b90b34408ad90952e1426abb521e1f2f32cb0f63454a12acb966e43cf35157fad853cf79bded17aa897946bdd547bbcce5898c559569635451f268bcd5583de455626a79de3ccc195aa658c3e98b2b9f8ccacf554ad0f3cc2350956856a9656aab466e4acd0c868b6d))) (k 8 16 0x56dfd8d5543056a4bcc1629279a8b39a27cbccadb69671525bded35aacdc17679d3d639f8f349e6aa2ae6ada6e2d6b3ab33f4cd8d516f258ceb38537aac1c34e42c6ac660aba31b915e555979e6a58ad3cc83d566ea2c4c071619c2c733cd38394653ce144d17798b55698228aad306da43eab2b0674d4c51816e591cde549b2a99b314b5b684ccd5650b133ad463b159a89a1219cf9709093855227ed2a56812a4d14d4c5ac8b52a555314d154dd73d)))))))))))
(br 178
(br 73
(k 8 18 0x50d6f43d6721f4b4dc9bcfc5f93eb1a7ebfa1f5326243e8b2f2ce50c26662ef34d9aa28cd758b6dfd55899635550f84f5ca2b9463a0e3bcbb4bf1a2ed3fbf883cfec641d2faa8b759d3f31ca92128dbe46098a8db861e226f92a466a26839d6d179897c254544dcbb336659863c5cb34fcef2295d5583a27cad68913729522ba4495268c5d3f395e6708a9394e1eba94838bb4249fd8c8dadea5d549bc3ce55b94a4fd372630f6185f98669ab454b051b15aaac1dc252d1b56d334dd071530f1d73f395e76b13158d453ac29481619525d97e8f21eaa9ca999793756d3d2a36d58c99cc4408b2549cb4544d5a204b52ec991d675395823bd1927f4339636db2fe9fa6e83a1f23)
(br 59
(k 8 16 0x31cd12a4e5262c290968a847c9a234cd13aa8a6294a5484254baa95a79b4452e1433cc752aa46695543d321c90f2b7aef93aee542adc8d95a2b4e542861ad4750eb6396aa518e49d6363469d553e568a3879ca855ba043a8ad264e51d46690e3dbe50a1e656b44a91f689b94ae9662b5a2a1528468ea850e52a50aa513868a945494a851c8d1152850e5d8b0a6154214a85549d65fadc9610ad12a4a52129e98ae52e868a94a9186758d12a489b954a8537861ad4750eb6396668a94b187ca7eb7879ca8540eccbfac641d76879cb23236568ba7c9c21a2b723cad46d4a46c51a3709104a53aa8a2aab18d33bd063e61e72adc8f106879caa31794f59ac0ada2fcd370a8aad27a8cc6d0adb)
(br 52 (k 7 15 0x2ad1b1caf341c23d0268a8483f5c8c8bf0e45d1caa527a89a85e63de864c98e181576fec6a7c750a199a4f5517ef32ee0e30ce160dac5496918666d8cb4ac7c50f53e58c873bf1a3e469aa493a969faa8425a3550d122e2e63a7f633a86696af919ad11d689aa42a5f29fecde64fcf92a4c0a3385878a79ef81424cd72897a96276269ead48d10268a94689d542b70ef41d3e41d76879cb23) (br 45 (k 8 16 0x574a93e44f8b7408ba799457c9c2b528a6096e91b14a1a7abcaaa344f9989d4a19d65162e6da7e5e531ae91736f0a3ccad68a946385595a818b89f16af32b5d7688bf33cc7548c733dca152bf3949fb84993e43ad027289652b0ccfb582b59977ace9f8ad43e2e811de63e1456d191054a52d5166a6284b4498a8a264d166a12f90e320d1952aa48499ae55b9192268c91956dfca29178cd8c46ca646cfe19b1759ce197d54385091d4a5c2b5a2c8c7549f30f15a63982e56d9855fc9fd8c66a12e543e4685) (br 38 (k 7 15 0x45d53574d13e53f0619f33142885a28857088552ab49f885263232955b9b26252a127522ea9aba9f9f210ae12955d56dfc574f998a6e30cc1a7a7a23262aa498cf470eb47094f4654a54613852127095af942c3c4298a10a812a54a2dca55054314a75848d89f2c4a1663550851d662a29c2112d12cc679a6a92854af322622641528a929612e5) (br 31 (k 8 18 0x15d2a4f90b2ae887334cf4089b30df270ad47099e6196e91b1450d135553d3e6123455d3e6627519a27d0f39532152f343ce52e9313a868b0a549cab71ca9907966a12318de3a8f64cbe4cf14b516ce4f54b9fb0ac31521bdf2e1b58a2ab4aaa7d0f39458c98d550f394569ca87ddd6e679c36b4084cb0cf30e4689cab71ca559e65d1ca799d4e116343ce55b99e70a076633cc12aa50d55b18fb879cb095b44c8f26088a509a22ccb730502167871fdf2cd0d356a3660b847cd15b62a5673459939484e164685) (br 24 (k 8 17 0xcd385315143a96a52a9c52a8b6d0ea529ec4096e2ea4630c9b334e15a89ec249e9a3313a8cd2f298d74d125f8552a8a230b73053e1d4c52957646d31aa93d878a56ccb779eac294e1515914f6d2988a2c3cf3556f243ea3731194c541546c65461e1b7995ad315e6aa728cf29450adde63ad3146ce089ee0551c28b2548b77c9194c6c69f332664ea4fa62b48e128709bcd545ba5f0f19a528b784b9451531b5931d99c252bcc4631c79a1e72b0c8da0e60dac4091361a368cadc5b98261a36db21f23d58c2a978d514879e672d4497a329eda4a2de6e685) (br 17 (k 8 18 0x574a93e4212a2a62c33ac733350226df270ad477a2e2356e91b14146c3344d330612574d13e6627518d1e8ad2659a3356a1e779676ba20f5d2d70a3cda2a51de638668823cab4671d50f4095558cf3cc83a3ccad75da22ccc7548c331dca0896895272a94799665a98acf199778b2599a2425cac30ef41d86f91de2fccf34d5230ccf34df2e1b58cd4245690f2b5de6395543e2e556ce43d639f955637328110243e125298f852f249d0f4cd51988cd2672ac0882a2a12f92127590f3bd3f33cc752aa4aa9e6b4ac6b69134bd4a58cefa8a7e55612d119a5293d50e12e55b919182549f22955b7f2263367a8cd8c5f98e4f537c391b29ab623693c5ce159e5f5527a204a53870ad68cd274b2549f30f21289b95b624f7f27f63212e543e4685) (br 185 (k 6 12 0x15d3e430d027c9c2b5246c52a23047b34e127522ec2979ae951425a2a5236a5a8a8cb0a5e5694254baa898d4509bf96754d176b58516e8dbe61e2da6db0b173e6c6295e616e97c25ca85) (k 8 16 0x1450d1529c39916a52a8b6d0ea5a98a7990752a9c52860ad475295b6919ecc298e26509689527288ba049f2a460b1c84a96a8b4466a1261be452eaac693ea293187bbc84b956e45d7f233631525e5a2f355452a12e5b5856e34a1a33632da70b4a849a2d8b1246d4bbcd54bcb0232adb0f212e56d96343ce591a1454aba7c9855740b56e81136f93856a28ab748d8a286918f669c25313a85aa8b1736d3f6149ba26cea635d1165a99ad15293f22e87b0a51599b398563a7fc513e7995aebb448daa49bb944c509679f22833f3e4e5618f931dc36b041344a93954a346da45cb331c89344f93959a554e543e1243e8ab7117a78c13852f3ae6e4bc8358ce52b5458985f987095b4ad3367a8c93d8db6c58ccfa99ca87c8d0bab))))))))))
(br 80 (br 206 (k 7 13 0xa3256db52c3ec8453d8541d76798c2ccd2195a1e49ceb44cc13ab1428cc1958c18797643d8b451a540b32162a5a070aa526e799f683a8695adaa294b9890793cd47c8aa564eb44dc19084c9d6849c285c29591a6c4a628dd54ea3cc8b34cc146d8a4ac5b932979830f182c5a292b3cca298a81554296a2d648b90475ac503851e695b454a53d6d514a5cc66b73) (br 213 (k 7 17 0x10db5c14f531304485539e863cf53350d37b68f6698e153e57850d34af0a25785e2a627525658d6b9eb22616f298e5450d2136d4bc2b22bcb2a98a945da1e9589ba62f343d2bc39072dd1b348f355982c527a9b91b98a0e43d6393cd441e564ae1f4527a67abe95a6e4bccf638ad3cd2b8b96753c3069e97a969ebecb6b07374ae1e514e13ac51533958f675b07915e55546e0f73) (br 220 (k 8 16 0x30c9b3ad090a31258675af28498e813e48d27a83a624c72a2dac33ad09c2982b50b1a1293d6487236dbc2aba4ad5b50e42a518599a1e8da7a50d2b56d3d90b1490b22e096326cb554d595a67ab694a4f66241cc166cd46357641cc19592b4c5513061f4514f779f6b3ab63ad1b838eb4255b69a6e9594528a66d8ceb43c97ccc9d28ad35451bc891b654b53154521ea2a3735988ad2266db04f346eda0ad849828daec9f2629bc3cf3bc9634251b4867b73) (br 227 (k 7 15 0x3bc84d3caecbd3741c97a0e8b945e290f4dd2f41f067b0aec5e6227d55779f65451b839219ea9c5561290a8aa8db451551569875560e609e72b3229ea6a5468a3ccf94842130431e7a999de9be1456a943ed373bcb210b0ac524e98cd44c61f45b693f1829f29e83a629eaec5b9830f2629ebcd4e182b51d441d9a93cd4a55145d93e77b14f628a77ab5171355172267a7b0727ac13ce5781) (br 185 (k 7 13 0x554f948497acecf4ad5f2869e8c195b1c899f695c5c636965b6a284cdc2dcc146d765155a4254b44eaa95bbc4d66229d83b3931adaaa36cb4cf69e27aadadcf34bcc17d94f778ad42551152c19b8ad306570f266b4ade2b2b499b2f4cec6ae96330e69cae8a2c4e121ceb33513a8a365bd7d2c6c69c369705a16251baa9553cef307) (k 8 19 0x19ef32649bb1ab716eadc1c9fa1e93a42c6cf43e4a96356e95cc4c109edb52b619096784d2b52b41c7d3858e6086190967904f91f48d3850a30e1eab655b0ccf31cc1186848eb31c9934982b52288d1f441cf34acad305863ead49b20e8795a8db8434c24ab851327094f56c95e14a9a5654a433d5e5313056b9518756cab425866098e09e95b0c9594ec73056a750ef0f62790e589b73756c538f7431626d96670a9e4c9e72bc2879e16f236d21b6a62156908eb855b531d2a9433d3f4ade627abb3cd2b8384ba7e9f2ed0f146f31e634a756e3ce362a4b760b144dd3d66ac62436d2433d6469e3354a2df0f5451b9889ea62f343d6393cd483b1a32253cfd1733c9fc1e5629eb74fc6db061f45)))))) (k 8 15 0x34ce326675879cc637172debf8d338e5eb70db34cc12ae5e5bb1c2cfaf44c79cad175f8bf23d17bf913b79432651baf90997bdc3ad6a52a6a29cd3a5a6684cdc619d6266d6c5cf959c5aa8a62d74a5cd66214f4b54d2f8c875a9c759ec7ca6b6d9b8aaadac37d8bf176619f6ad186629f6c195c3c556869b8f72fcd13355a2b5324265e384eb8dbbc638c728ad36186393b333de2614af730c4dd3ec738cd37093775a3707)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10002001004001000000000000000000000000, 0x4000004101c4109400400000000000000000000000) :=
(br 121
(br 91 (k 8 15 0x14941c5666ab6a8b1f4b47292a549a28512a54a851721e5face7ba0e9f92d3ece321e9fcf50793859cec348aa8513e8b966a1a79074fd2745e8a9b10a50a3e595494eca11a3c563537311265992d8b83ab1232abb65688bc88268c7c3a8b3becf5ca2266a575450215b63e498eb3598b343ed3150c4696a449634922f57349652d43599ae522f454550a45cb350d3f9689f2cc369e48728d42c31312853e27a9ac3c4fe7b2750c968939acdd195995d41ca154907285313354b8bbac7d85fcb62e4b5a313) (br 95 (k 7 13 0x53a0451a6426259a04895da7cab25cb11a251535408b3344d22ccd155844cd485514954cb3495a2f130a92cd3223f0729d3e58bac4cca4a3f174a9562d48fc5d2b4f837d147d57515548691351528c9503fad5ee8da2a4b97662a4d66e1) (br 123 (k 6 10 0x26ce144ca710a4d5652859a524a19398f53e2624dc2b315658a4e1fc97264ab2c59a1567f19d6f17c9789b2c2ac9727d17669c2d3) (k 8 16 0x4c6b266cfd2f0bb70a6289c7c2eccb9f92b254be4ae5e2acbb32e3e227172547093689aa52e28c9726ce332cc3378e332cd325cff070b345d8670c3d4b0a124ceb25d663ed135d9a64d58619a70c9c70cfca305f2cd9a439c2bb24e899c2cb1594d45320d9ad30598d6d151541264b5ab8d393a2eeb8f89daec314b143c9ca311759b34e113d59bac2649ab4533669c2cb1155143489eb234549b594545502142b3142cb9ab0e1e1f72710e89a5c45d9a899f6bb0a126d56518d6eb1a2d08a1454bb27485516b21390219aa128e6ac383a7c25e8f8d34ca1c69966398de9f2c64e10e3592aa5a7c25b5959a96992aca4a2eb17584fc5c4b64f3741c5090f0f21f4b1ca87a6e83cf432e1e839ac344e54aeb2becbca32c58608547c938bd152d5748bd4d3d23eb34adc2a7))))
(br 131
(k 8 17 0x9b49ccd0d14d5d666aec6153d8999b2b097c553d14653d14b54d656154d1334b28321699a8111e439a28d568d122c28d1e408b6ef5db0c26ac3334d19592a54a6418e7321cf789a4e1a2cb2ed9a47ca37580eaa325d965a90a77d9c4999642de44d4aa2362a5a90a564449bd234d4ea4ca8420d235c6ca23a2ec695a5d8a377a3c49cf297946fb61a7c19b3f4f9158b8f719a61aee6a3ecc3958c5455deb10b398a47a3ec718e459567d996759873f45cef4f8a90c32fe8a99a37173bd5a3153b2d43ee925252f4498538d145a98b3d352c2c5656e10fb689523ec5197e7bc4c7dc9c97a2651b0ceb0eb77ac67bb351f4f82828ab1d3f28d8630e4e23d357599a8fa7cea25e9e94658b0c873dc5493eeb44ccd47d76b7)
(br 141
(k 7 13 0xcb29c70bdc6dcbc98c5d1f162455c26d9ee4994265986bb25e8ba3e36cab2c4e130d767519a19695214b57086590a96b84cd6d96261ab484935759ee2ae8717ceb4c535335b626a5bb6cd145d864f4c33356270c3c276b777996718f75891f45db627a9aa770f50d17618b736ccb3dccd47e4ee5)
(br 161
(k 8 17 0x28cba5f96270a26f71b6899f661c5d1f28a8a8a2bde7616e9a9864f59b6d9c2ef2fe5a19a589c2ef2fceb8f8db3851f226b72acc33ed261d64dadcc336d4265aec1c33f52ecac28cd196b1b8458dc266a26db14ec3a2865d156217495614b11d65a2acc32c62aad31aceb0aa48cd18ebe8ef29d5a1688a3dd1ae12649d99ab136cc3a28c7162f747eda514ef23f3f55cf79e89eb353130e6b2b05b966ef38ccb11f5bb6cab6698e29d5753d373bc55c5ccb619173de26e5)
(br 151
(br 138 (k 6 11 0x1b677976b195a72c4c89a7670a133719650cac7792630d4222670b6cab30d9643cc74ae773117961a624c6bab29c319) (br 150 (k 6 13 0x11347d371d73d52447d37466ca4a98b7f66ca2acb8d30a2ba75a7cdb3467a596323463f6327a8c8b72c52a5cd494f68a2dce162aecb29622c68a4aab4526b289a8a9d9139399ae5) (br 162 (k 7 16 0x30cdb342e12c445cbfbca9e7d8eb8f8eb4fe7a13ec3a4dc49e9f68fa9ea4840926c336ce12c55a671623ed1f4f475d26e236d3fcda0c77ace62a627d85bc4d738f8ef47d3f9d8bf498b730cdb5099645c7bb6f36bb0699d71f4c62e4c51f2b58e9fd8cb9a3eacaaeae97347e622851fc2811b0e932b0db9e8c32dcdb988acaaf09334e12c4c395c3c334b1be8bac28c347e92e5) (k 8 16 0x526b210632c333436c84dfcea36ca927f7f418cd3855a0cb3147ec6b88669d45119a89a048f942b7276b13852a11330e629f5c52b2b4e15a9635c4779c265aed2b629133151f4eccd72d742ecad2b24eeb72b3bc7098a18f63b295b5d25662acb57848b1976ae95ac3abeb8d9470e3c95d5d499f8b3abedb4ac8499a759865896eadb1f3f27eb3a5662d5c55d869dd261e2c73f524ccab463d576da930f938cb1599f8a4d664ec323ecd44dcb3d))))
(br 171 (br 112 (k 6 13 0x7ba2e8998a5ae3e22a5aa3cb327b1f316fe47f1a9f10a5a91fa2ac6ad27aae8efa28ef58ccb629178aaec36e7e9ea8a1f5ee8b9de8fcac3168b0f) (br 97 (k 7 16 0xe51599b9151ca9aa773d6583453565cf69e515d636d354fd3725dc6454397529a979284af3da4859b2ceb8c8a2a2acca7ca795c3c2ce7a958ad4ad1327ee334ceb9bb1c35adb9e9a22f2d6cf5caa789eb973216663a8a72cf69232d491d4e50e5599433d9aa27270d38ca27171a95b427d2b56e8a3aa2a72d249ecb4d20d72d5e53b2767d2d8db335131ac7d429132daada56a4cd48559446d1542ef) (br 109 (k 8 15 0x2da31dd63964e84c7cb69ca93a9e75cdcbfac672c4c34533256dad7aba2fb454ce1289cac8f8d18798e3bc569de49c7cb32859a899273bca7c3cbb58dd606587d94b56354527ea998e89a4f631668fa8b2b84cf4395999e93738c53dcac6a1e8bc7cef668fa4f55b24f374d91f2c73d4ddd616abfb1a3acf55b1956367a96a8b1f848bfac69f2ece589de472a5a9ea3e3e89ec3c2d67b7f11f2ce6abb58dd749) (k 8 15 0x2128999b2b10e9393666ab4335ee53a4e8b9c677b94bb1ee314a147d76166b1a4651bad1f19aa4a32f78788fc9cf7335cab7084952cb34dee53a3e7591347ceb6396e87a4c5b99649ccd2ddca3365675a1e990a3778ef8984d946ef84a4e63847ec6b8966cd425a61df3d46513758514bb669d69ac7c75c9c3ad2d8998f17176f71d6ef55a7c779967b88bb4cf732d9a38cd332e2632cb734d17938b8afe9f28a3a91f45e6abb23e4666ac6afa9ec3dd6b1)))) (k 6 10 0xcd44c9b96343e4e27c8343e1243cf76691f89b6c9b92b1d58d58d8e31d2d5463e93863a4f4587b844dd3372ac6519494fd2b3449ba4edb28acd2c61ec3)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10002001004000000010000000000000000000, 0x4000004101c4109401404000000000000000000000) :=
(br 121
(br 97 (k 8 19 0x27e45a5668966b8b3cbf1cae28e53448b3a8e52cccfca8a24b52b25b17394d11ca689d472614e51ca2fe2ee292eca2fd0717f174bc72a1c68b3c2b590a32d8ee6594e29cbf559425aa56599ca2862e1963b966cf45c2a32c331465ff5c96997bf45c97351422845a9ca878e545f8b5922866cb43953a3296a66b2c66a2a1a8ca7716aa19a931335171354ad3e689ca8bd6450dacea810d1394b53356d0f92cce545d6d566ca3ad553145545428d12cc87a4ee54fe761134e9626913a58d654508e9ea26a1b365a11b354546521421d3a1373750d9ae516af902f9fc7366b44b3658b528c8550adc16645a2e9f9f3651cb855b5454291722e67cd53f3949ba4ef922cb39684accd28dca688779ab3c72a6ab71ca47cbe7644d42a5) (br 102 (br 88 (k 4 5 0x2d5551d45b93649912e5) (k 8 17 0x2f22cc7c9aa829d8499de6ed103bcdda33113e5e531126d1504eeadcf447cd13bd3d430b2a151f4ed2b0713e126951d4a568c4c9a9358facea2ab64fc754d67a47e9ea1835ae685134771471f4ee0e53c9f34626891352aea0be4bc8b2e58f8d38390747e2683011be4d13950a344e54fe764dd7356d3d50d139690f44d269b10734d3e255ee1fc9aa8a4a90a9f0811dd0a1e52af92caae8eaaaa6a1d48539b44359365567aa1a3ee55b942cb25ab5a6627696a3ea5126a32adf20955b91f52be67e9588510ab288aa3274ab1559da3e96a945596e3392d51cd5a210a3bd952d1a655c7e2e3e52b31e2ead6346b3651154510295022d94694b4cbc48cbb5aff354fafc58d1b3dca133c50a7c8b9a8bf26c9f28cab13f50e8a9aaa2c8aaacb0958f90acf7c84aa7ca3266bf38cab32db19588924d1f2862eb5)) (k 8 18 0xa352a264d9cab7136a709b5ba2645b8c294e55b8fa4daac47a26eb2668d9464652b47c8d9437b92e97a573b528aaa6a87a662a68aa53e93b25d0e14a43cee9e2a49314628e3e1f297499174ad452059942a966222a45e5af752c8789827e3e10e4bc7d373ba5b3523e42a5b3f1469689d1b6763490a4ed52d175afc518a31467bacd524b94e2cc69214a15a8b3254d15f82690ab5344a128c72a94a72a48fa7ab30d2acac47d9386652b52aa4731f442afe6228ca129ca90859d8d296afc9d96eb14db3c729a24f96658858aa4b54d8aba8a166875abdd2789b2c514a355d6e1a24f90ebf2acb17593b2851f13b6893b4b5f21fca34aafc4b4733590a7b926a9152959cacf2ad4ad3)))
(br 131
(br 149
(k 7 16 0x56542566ae658ac9269aa8c8b31d3f9db0c33cf920e8a5a8bf28d3b55d86a509d997715a49ae068aa8b1a1968fd16da32d1fae852ab3452af33aa94516b3f9e8acd1535575554cf625547c987452c73acd0d330cbfa28a2b2f0ab6869b0e2a344d3334c32a4b52fc5f9a6a5aea7b13)
(br 79 (br 177 (k 6 11 0x31ccb38c31c9d1aca73dd9a75adc66a8a428bf28d453356e1ac874bcbfb593f31d17aca46c316b5658691b3cb1) (br 191 (k 6 13 0x872b2c32b2eb1864391f759a4196a31cc85284c7619d67d2ce8f8f749c93953b6d9c7b98faf1967d24f1f27aa19a9573ad27aa8b72fd2a2a2aba4f55429513dd6acd) (k 8 20 0x14596a329e8d62d6f2515793eb3a6753d50b348712eab94616e5ab347928d8ec30c799aae7bc4c4d5862856e58bac6193b53c65b0e66438639df338993b4b4cb4d8c72d45fadc9ab0cb1758cd30ceb44cb5a6b6d516ae2e661cd4d119663d4e4f5512d4f54553d9a438a331c51a8357619573de2653d1f7591f2764ed3796997332db570c31be6aa998f274547ca5b45aaf1416f3b5654553d9a438f7898c3142b72c5d61873331d1321caba8a96bac6198e898c7a9c9eabb71815158b53d9a31ca32d58655cf72fcb1898c32d4b72c5d6186a2a9f334ec8744c9b22661d5c5b962eb17330e6a68aa727aaea44cd3f6693f618acb0cb175a261873355c61962eb26b27aae6c2a24593b333dd9a4396b48d576195d55d515152d4651f75a4f8d))) (br 170 (br 51 (k 6 11 0xa52acbf2a4b12d4294d1274528faa128d8625eaf8be3fa3ec7558d130c893e57e0bac738cbf3356a3bd6275) (br 44 (k 6 10 0x2c5d656586439a475db45498e7d1f216e85255de2dcc3689173bcc72d49daae65b0c77ad69abe4b13ab347c95345) (br 37 (k 5 9 0x4da2661be45fc5c61bbcd107798ecd5b9353449a9a2c35296a2fcb57c96275) (k 8 17 0x4ecc353c619a71326b27276a78c789a4ecd22e45cd15b93b5dd4f49d13528eb499a4294b1188868d93a7d15399adeb48d193a2b590d16197e6596a44df2565639b11757586688c37c963631d64ccd355d1b7c9522aec326d133ae2e2dca155ccf30dde334eb30da28311b55df2548cd3acc3689133ae2e3ad5730dde344a730c42926bf2d49d8ef968d1428c765b343bcd15b8ab30cb552926690cb2c46266ac68d93a7d18e8b899cb515779a3593a84c274b5b28b59a88a1a27cab226cb53e66a691f4c89a2cd3a8843bcd166a4e898d1758d13bd864ed2724d1317e6196aa514a1c8ba408c75b8110a4d19ab343bd1796ad2b1a4e8ad646899a589868d9f4ea2f0eb8b9523acc3688c344df23ad5730dde1e5352c46197e68a949d8c765a863e63ecd1624b58e7d19396b1ab4ac63464e8ad64ea3d)))) (k 5 12 0x44ceb0a1699c67d99e65986589455abe4a915261a2ad1))))
(br 141
(k 8 17 0x8cb6ca73e46694a9dbdd2745d1f1b69a97398821d7edb2ccd10db3aa12d30db6690ecb3ae3e36d1f1b7313e65e12650b573155d2d8b8a7a86b71269da5abf345de67d541873b284cb594b598a324c5093ad3b8f8eb30d6715d9fac691a97319a8cd4ed4b196b2a2e9a8eb9dcc468bbeaa42467b345f99adb2c46d9a2c39ec3c3dcd3528fa2aa9eacb4f266cb1195bcecab6689db033d618b732ccd2d55d05a967651759e6999a55986ec889e2cf48fd0cef849554ed2d4d415729f636584af2c095566cf64ee5)
(br 161
(k 8 18 0x61bbc4edde6d9f2bf16ec747d1734427b2d545de689f28bcbcabb2c12696bbcfb32e663bcc332d1f45eae7587d8cf65952970cf3e5966894e549625fa26f722ca33aec6831d6334bf3456e3bca1519331ee7dd8ceb23e2da7650a8d0667096b0cb32c5de8f9ee67852cec4fe3e9b99e29dee6394f77b349ba76c313d26d9b095b9152268499b6519a68a278f28a89cb53b47e5e09b5b94626d8f090c725d6e4e94655b346d95255c4ccf30d96e519e779098f8b52a4b329cb12acc747ccf30d960cb639ee9fd147ba7f3d5565f2b)
(br 151
(br 196 (k 8 15 0x11947d130ab2d69f09334335a64c6964ed177593b5954b3aec63ac50b354bab9314eceb8793145d85394fb4ee4f5514b3de9e75887acb371cb1f4ae761f62661489d94a184d745b92616261b6ce55acb743c2a5c4b8a2f554ad0f21266b94ba2ae8fb6cabdac8f9f69597347e625d22861cad8d0b52fe57552768fb9495a630f5294f5e50f4c6cb4505b94ed12c47dd49671f72a5559518fa8ab69fa776598a8a84c541cb455062622f453963e8c9134ec9f4266f2d) (br 206 (k 8 16 0xa1277152baaccb4779f230ab3bbcf93a89d9f275968952a4d13e46d92a30d8e689f2756985f99aa5454b11de689d53a344ab33c7cb34c32c4334d15b8db5f917574d161956589f27533858a545898631db62dc93b6d9a988712dcd2ac9d45f98e689f277a2e5d2b255d5177a2f654fd542667534cd29532d2549d90b51aa82a38f5acead6d5465ae8cd44cdb426ca1f5954262b71065a5a49a327da9d8625aa2aca429269db0d4a276a549d450d18fa6e8cb348f9f69bc256e4655556c77c4cfb5584654a4de12b744d5223ecd44d62e52624a8e3529ca274e5aa861cc62a8c8b17da8b0f1565ccbf47d4a5887bd3d5763453d4a46d74aed668a30ca915653a3ec7226b172861b2d1fc298723e9bdbc9da8b572a30faa9ad1d62b2b) (br 216 (br 150 (k 6 11 0x11347c8baba4a8cd7798e68d541d675b2aaa8a840aba2fcab4ad55454659a0fa85455a258a7c645195283ab173d44c7d47d1966962e5) (k 8 17 0x13d0f73ed6a52d14aa8aaad4e54548a879aa974aaab2335b644d09334ba4527ac2abaaa9d48d34b2c8aa8a529854554513a69d55964d27e32d4baa9092970a8a8a918e9fa56cb234a5a2a14456128999a1a498b351328a8ac259655545454a5269274fd4f13365d546591a52d151542e3c98a82bc8ef58d2baa9632c6b3ad2b8d5579ae9274267a4f5790c395d54fb29513a2cecacb5a3374acaaf2274e5277134dd3d4aeaa8a89daef5546579ae85c58ee52baaa9cb3d2aac8cae8b5722629699aaf17615712aeefaa8bc8efaaa627da1468a7ecb4ed3e57d3b5cce356c9ed9d552767bcdc68bee1e21266cf5134dc9b9df551965abedcb650cdaa96a5554ac2971b289f2e2db14a5899ae54ae8a30ae52c669cf6131f)) (k 8 16 0x47c43f2b316a4a513b5ce63a51312956b7913b58e96277133ee66938754ed1f05d5a899b2ceacd0cd284ea7d27650aba8fa96a21d48314a98d453349da62571f32d3b550668fa312766924c89b2d1faaa32e5155659423ac72c263f8513e9d8c2b1dca17f8b171aba7665d5465e16564ad73a78cb7d89f0b55290e66cac0eea55b9965aa2666b963e4ad552aa4fcba46b2d1f98d1484a8a27d2b2cee555596614e553d55c79091f272d15279d8ca9caa2b33675a4a2d5579ab8abac70934e3f3d1625554f395374652b658b750b1e212619628cb66c7cad3f394d19d95546509abc548f895295152ba4a8cd77a2e7c9d6aa5746693b26cc33acea22d558519484c5489a3f454f889a3e8ca94aaa7acd196a92c5cb2d))))
(br 101
(br 191 (k 7 14 0x3fade6f3319ea72fd1f58c3953f3fc9ca327e136b759db693c3c72a1ef70cd44ca728cb372a1e44e564f9f2c725699a6e3dd0f4dd9a4dcfa3dd0e3369e4dd2b465364cd0f31e763dd1f89887b6cc7156e54d64e4fc7333ca316e6794e2bc3c4f4a34fa1e89c9d8757) (br 196 (k 6 12 0x2cf3f31cd31913eeaa899cb27127aaa57373dc48d3f4dd86a29624c51f4dd45939ee4de12233355753f5159b0f0ab38cb166a1224e9db06a7a13552130f9b8c8c24c39589b8c8e54ae2757) (br 201 (k 7 12 0xcf47c6389b5bd6e1274f9a3578f91f67d542c63e9f99f633dc4f4fb4de129d93623229e3eb728cab668f7898b7adccf61b948f90967cac30d839b8c34267e3ed27a2859b6cb717c5b93e58b347d49c9b07f5167a4f4b336eaa8cb0eaf0f) (br 206 (k 7 12 0x4d4a2a2a9acac7520d2726e54d3520e4e8fd54668cd49cd12a53a7ba130f1454ad9a4ea123358651a2659952e50c749d3e4261e16ecd2a5ca0bb09334c395855b34b18f8ae97947e5ab6b349b8c8e54ae2757) (br 211 (k 7 15 0xc713daa9ca87c9c1a69f31d6e5a8b56d89f58b342a4a128d8e7b99e4f8db5f893ac62f9369f3950f5b8f759c24729ee8fc4c2de7e99a6e4ad378793f43e4ec311393a6e7b9374661e26f3153d270b72fcfe4ac2513c78a7a6f0f34cf749ee64de5a49d138ff6423eb7284a31eeb51eeb1668c73dd3718ecfc7e1254e4e58ce53dd2b8982dc7a4f4af0f246cf49d8757) (br 216 (k 7 15 0x69adf3712b849873f27f1f145968db31e12698b5335ca6cc95b1c9cf719a2e6a74552b61a4e516130f0fac6a5a8a909aa8afa7e4f8c3879ac84a3d79212b35567a21e9b98f559586993a969cacd165565699ea5aaa93d40c263e1ee63a3ecd26e322dcf74ae2757) (br 221 (k 7 16 0x1a64dd1333e67550b731e124da2618eb728d9ae51313ee4e9fa0c47d9a93a130f4ac939ab87b0c43cf731d9a43c834ace64dcfa3955520c9f4393d465364dd0f939553dce54ae2621ecd21c7bc4c87c9c523952bcf89bcf51944ee613e879eecd2aab6ae6ada6f09358cf26e5194e28caf0f1ca89c9d8757) (k 8 17 0x939eeb9a3e43ad4a70ea87afcb31093349b729063350987a26b711317c9b5b9669f0c728cbf2d59a6555d1d61289be44f545176124db3c4d4b566ac449d0fd5a5ac32ceb9a9e59aaa2123fc3c9f21234b94b6dc66e27a31eab092aacd19ec3959555b5454b55d0ae58a82cd49e3e3349b8c8e53dd2b89d5cb1ace958e54ae6e4cd9e4dd8e2c6c74fe3e0eab3d543fa7d456349ea8ae5938b9cadee4d58d4556d57d5d1f693d148493b558785554f21f1f4656e5094647cf75589aa7c75555625ab34aa8935652d2a67a9bc24a2a6e4d67b2713eaf93d2c59e2330f5b896cf64ec30f730dca49eaa95c4eafc5))))))))
(k 8 18 0x44d1f0cd8fa2630dde36c53db671c7cb7a3ec718e4f54f66bbc8fc5c9ba7a77b44eb551655b4b2994852d5155162630d2726d090d1b3b35799b89b30ccd516323dd279e9194f545c684b9d6cd344d331d2745d45aa8f7466c634d2717cd11a67798ecd8fa7c26ca524e8aa5a42de44b6f2cd19b554266e499270d2c36054518e69c24596ce29cef2c965c5aaa2766acd9e83dd4fa2a94c326e538b2cd8c828c77a298e68a945dd4f49da66d98e77b344b98e2953d6999b098fb9424dde142ef6189bb35b67b854bbcf768859cdd196789388966b6cb33449306e68bbe3f0f)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1.result
