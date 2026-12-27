import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x440101006000000000000000000000000000, 0x4000000c4408400000000000000000000000000) :=
(br 94 (k 7 16 0xb734c8f92347cf71367da08658fa855d44d9d6492b54e3dc56a571f7d879d05311361e65b9cd7f555962e2dcd350e66a9065d052125f515952d56933b092f32d3655d6532d7f79071305522fef25930c2c4714f6866091a69943234cb30438982b7182d334d643e92f46d02489614b4a8b0b3d548f74f51b4b58309) (br 104 (k 5 11 0x751f4951644a9a45f8d2811e4912b43c95a2c9237919e8b96e2dccb304d2a9) (br 88 (k 6 12 0x5053345f3232d2db0a425d1244f732c123627b755bb4ab69a61a865add6d34ec256da458666619f68b88bced3d4fd2f287370a6aa96ba43a449715612b4521b481255213ea8359) (br 96 (k 6 15 0x234848fa7495a44dc4c488db888d74892ac87d184f244a544aaa24496416e6997565145bd9a7615b52d4f551b8885225512344a82421c493342472625a10848a4f496a7b096e4aa91b894c4d2a9) (k 8 19 0x408babb15ec32fc34d020e63ca04af5b936468c248ba42056e46a8674a245563e26d969695e584852b45b91f27d765f98e3cc8faad965da088d424569222c9895ec49c5cbb41d08410c4790411957665ab4e90fb176679133b2d89595ababcd2f3a63e27abf33c44a7ab731d0a2b4d331d26116d74247d26d965db8961256853a4208f224996ad11722cfb43a124f4b6afdae2149375865cacfa5d1088d0d3545731551b2b4bb710bb41168cf2663e99ecb2ec9ba3e3ce663e91b47cf78487494665b1cb32ddf610e4896c4d214938b974724f52b2fc9597e3ac1246e2474909d89176e551b08fb3ccaac5f123913d4296150cf332cbb4122879afcb734c5f98e31d465b95a2d34574c7c5b97f2d13d5f91729d8e8518e93408215432342165abc3dd1f659e6b334c79aecc70af4b6c255d3b9eadcd2a9)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x400101006000000000000000000000000000, 0x4000400c4408400000400000000000000000000) :=
(br 162
(br 88
(k 8 23 0x679ae6997e24bcc57892cb0bab70fb751522fccf35cda33cfae90da45c7d54b0436a428cab4bcab2b482dcb240a4286d6490924894a569252a94669a252b4a334d10845cb7549877922479da529464ba2dcc31a4892356914e3ea2e22e81de77234f52a9466c20c46194e81485294655a4cc37d04679f4c3749942dccb2e8f342dd21f4c360845d522a46d42ed2aca524915246a32949743e986e9328543a4ca089a6ac274994ad1a65d9827d236e2225192e2e95845d304da1bc679f4a71e660c5d52112b722ef32b6421a64b922e95648d868948c90b2dc8db883eb522a9e4694a6423a5592361a351120de4594eb70d274b4c60c2c94af244ab3432a825ef6b0a86f33a48b8fac1548a90af47d52c12b5594685d0fac11e6a1ab63295)
(br 52 (k 7 13 0x63aa4bf02eaecb30a78cb4abf54bcc46ac28c857dd5612c253a122119e63a155244adc1948fa5ea3a159d25f6154912cb232848aca32951a834f52a9b0b445b8acadeea65a84548f25a51aac88bacd0b4dcc0ab2591b4424d63f8b23eaa4b4c350a257713446a18194aa48942591216a1d84c1a56859a7691a35922b0442d0a368f23e8b8b02551b47d509222dd0b4a8cae9) (br 64 (k 8 23 0xaa46adccb28c5ba1421c9bb8a4226dd29491a30e3205118d3639b524383994ad274a32c72ccbf32d0a286a8a32871ccc31a8eb25ec321c8aad2323ca4442dd21d2c72ccbb25ebf56a54658fa5e5215a47d7485b96663a1ceb56847e66a79f653b1c56c5c63b5cd32cc3594eb72a69e8914f54ebf428674a144974495d4224ba3eba42854e852a842e9a8bb1cbf1d6b732aa44a827d5a15a4ade56e8511f09bbcdc49f5692a65114f24bf52b48639ee9088aad15a9594912cd0a32dd2a32912a69170e645add5ad1) (br 40 (k 5 9 0x32895215192251aad3a485a5284a325651946b04d1) (br 34 (k 7 15 0x18256834f4369485090bba7ac20e8ca56de4bce3472a907266c342b5529518256a3218e4f97e6bb04ad54a43290a6ac256ded0b34d51548c28699b4115266a12689422c8f22c2688ba2490a56aa445c7d54a1b69465091c8534b2a1584d115e5089255a12c12b6b215a65aa50d2555942459184d1336828d) (br 28 (k 7 19 0xd390adcbb0faa94346d24254a242dd52869668517942465a15528d0a09748554a443ed17425522c8a928cda868a9152644ab095651946b0446b34235524297136b0aad112489215499a8c85416e855484130451d7954a151a4881551aa96146d5699a252326099ed108d075425691916509688d42dcad5499a8684295a84aa4849a2891851a65) (br 22 (k 7 14 0x2a50d0f230af254a12224772852a1286b71121509522255a2a44916489284e92b52a129212546b29504548f21aa122c815552c10892aab561b88688daa6a1a4a9e509166b2a0a342b552669222b51a65) (br 46 (k 8 23 0x2123c91a3e92a1286b51d0aa94352116e85a9a3632f5347991e5196e6597b5452b9790bd88cb4bd5ab0ea418a0625112148fa65173a7a2e85363b954885194d32c9814b4a124c650ca26894853c82a9e47d1528d06210a1495334428a4a118459bc889a3e79d3c6bccc609f432bec2ab0dd22147d0d4dc86296917428caa923421482748b22151230a54c384dc4428c12dccb2e6a3a15521550b34cb716442aa5426695a1a8ad328a13a461164892b45f99e4796e5ede69789356aa5194a850adcb3214351942aab4cd90ca4117abadc85ba4f332d523092266a1b41) (k 7 19 0xa91526698319424d110332c7d655b12a862b090a3282a55a8690a369e495334d115aa690a66986f21b5422b54db48b22b569535611951230454a1435194185829584dc43446d5350d254853ca125085ba128519479254d12cd64534852b4cb548c24899a0caad53489688b2aca1341)))))))))
(br 170
(br 58
(br 168 (k 4 5 0x212a13444ff123cb04bd) (br 133 (k 5 12 0x146531bca750adc8bb0cbf25a8f996b0ac448b44658b1284d2bd16e5e9966797ee9) (br 105 (k 6 11 0x1751895356e7984960a37290a1304538fb1bb493f4a71258485306b2691426892a60b3225652791a2609228dc245b99e5f88dafd62e9) (k 8 19 0x67bcca322e7da26e94dc47e5284851d6460e6489424ba9a379112e9d29094a4e92271232ca12048522491254bd304d10e863b3cfb1d6a3092c48d2848a1304f2749fc5630cbd344cd304723044267a44a8474ac48e304609d2b12a8f3162e932ca34d87d9469eabcd733ce34310a2152d22894de55942461a127b226e929d4222e53a84815e9a2224d166884dd42518284cb4cd4a8bc91274dd474cb42e9d260955626c4451624a942609a3292d289253995e509e0845113748f653a84d1334539d295169abb32539d2b114242902bdd98e90f6539d2a129acd212c2b6222b04d10a750af74a644d119a4a9a25ede425653992244a9125894660ba475a6690d648fc268622481665712130d2545e652ac9d2bd0349135729d2acd34712b7))))
(br 66
(br 80 (k 4 8 0x13ec12ccb7424698a92dd1722ca76399a81) (br 102 (k 4 7 0x27cab2bc51216952445198e5592281) (br 96 (k 7 18 0x3e9123cb62a92543c9093a4591e50e27e6e25b091e69a59dc4148b2448a93ce84549f644823891662870986b0a50ce92c89b3686b212b3916930fa7f549a426cdac2d643589a2fd2616e579a5c6210de40ceb46d1f848b72bdf62be2e3904fadd432a4e93484234d6d50e52acaa24510d25536a89442087238c7f3494f4f441548b2ac9d2bd) (k 8 19 0x1f5096c5792662fd168b8fa84dc43ea2eb3865a2c6f1f6e3a10b72fc89b8e24599a66393d5fd04639a65996e54d3d29d7e810824d867a2ca75f88423f0945ca75f96e578e42cc7227b9917f095468232cc794853afd024533a4bf62a0853a66bf32c8d996b72669bbcd2fb485326ca0916bfc485fadd4317e4db2e12690b21649234897a6d0b74aa20c64394e2f8d2399d63886b3e9964194c3a4eb538e6388a72acc73e90445afc1487e624aa3a4d69b5485395274a1c658d2ac8cb12e5274a6d0246ca34bc50553896657914669d6522bd))))
(br 34
(k 7 15 0x13d0574798e65d3c410e267882bf548a94497417441225527d0bad1044926a9284ba3e8a2c103a4c143aa4eb2ccc32bce24a4a93eaf45ba869798934581798a92852f3ccba21389969d2b0874913894a5822892956485ba57a143893a5024a4bd50559144811e81c55296955613a44a95)
(br 26
(k 7 17 0x284cd0fabd244d13047118274b4c5099674c2c9098210ea129ceb1c4af5e96266adc7da2e678688af509a44130459174b1204349e56e16ebb33c689ace21d2bd174b13f929174b4ab26923660c24793a5a62fcb133c509025897ab728ce985a5450ad22899a6097b51)
(br 18
(k 6 15 0x3e892b1344cd0923457550d2f3cd2d3887142d9a7497956435f62bc976e95847d30562a8a545107d2243d98e60c0c2fcb744c7ccb0c421ce2695484396ea96891b3a52219634aa46d485629699a5d)
(br 10 (k 8 17 0x1d2812247116661a1211f4f1049b11e40afd522ecbf30d125d0baac87240a4416ea916e892e902d11442a5120692eaa4da2244fa126d30d4210ab21c8a2c1052a0b3261896a04912a4891aea09b5d2ba982b105d9966397552509821c8a2589f4332baaf25d58869564b114582cd142288b2589a2609292a4e940849aa4a138838982a93e922bd152aca120a354e24284911f4d244da579564e9426ea1715e652c4aa4c49a454ba45b8a26090274c265a2ecc72fcd121268b0451182b1368312b731cab408a2493059a95) (br 42 (br 94 (k 7 14 0x9eaa446ccb2a712ce9245910e4bccb3889b3e9237503eaa502288b23cccb58942625295e459388cb48d34508b23892ac113712f4f762c49c5750a6d24ccfb2c4d16098930652691965bb1260a9a94d64758c733d42042a0aa4e24bcb72ecc7408b72834342d2ae9) (br 88 (k 7 14 0x112aca541a4291f43b97f9db482a41d148fb695051247c933c84da544122465862291f54138e522a6f25d044c85712a49115294a5e7db4971bcab34d0a91fcb75b4d31a6d22a47d6144f9b49594ab2c1020ec5994b5022255234d4342d2a2fd2f33cd7504dae9) (br 40 (k 0 0 0x0) (br 64 (k 5 12 0x3a471061a8576718fe5d32a891766598e619f474a445998e9513659942cd14e5f922d1) (br 28 (k 5 8 0x1125d0bad13344853345cc32ea847d0cb284ba91) (k 8 21 0x17519e7119e315b8ac9c6865a5896757579853adc9b50e5e951b4368e23c952acb040ee9550ba42087da12caaa51218844a9ea93e865aa5796899a126a92252a2241109b53cf218b2a44ba46f43174de5422a47928495644868508921ec3bb154982669126c5094ada4485424aba4d22246c552669824492a6914244a4222552e915244e6579d084a8faa91a289022a101d345524a895449a7124bce9488ce86d4b712a6aa4549a2188fa4ab04cd2122ce42a19485b9d2a9244cda097411e458d23c84596d0332d125d548a96885d0694b56e3acc7ba892a93a484b2ac14a8956691b32ce94882408f22d9e2fc9b35926a92e843975a25799a1265b986a11e5821425baa4e90bf18e5f974711e4cd4a762689d2694a8fa2108b136a90a154a24912e8baadd2f0e294a82ac85faa4892ebcc50ba52a1759a17489245a22d)))))) (k 7 16 0x171504b114559204bd049a065d0d3895487d16e979223e9a489b48f2284792f6f2166b2849d37517b2c5672484a4b1a7979999f668975521c589348f22dcc18493f62469952c4e5467a7f79425d32d05d5d98e5f9a23a4b8c24d1608a23a4c1589b46256e6395616909224e207471093891b4d228982cd))))))))
(br 74
(br 194 (k 8 18 0x1631c4b34dc9484b5d2715e88a1c4cd25aa1344d25d4a107a429c444ab45e95ae9408af30562213594b45e95a68913411143890a4b5d2810a19fa6696ac4aa25274a128dd052d59494a133de0959504a0ba5090e954e832d58496a82b0c6f66b716ebc9d22deb29ea34a59669b874a13414a5595b91b892821e6baded610bf31cb7a09094b65389348c158aa44cd2d4f56121454b04a32b6ae0e269085348b35959499ca52d5853d7993733d178d894c7ccf2831774b4c17a4b59e8badca32b6ae33d178d8cf74c2c595614b53d9794b4f5e719) (br 202 (k 8 22 0x31a66a5a424a9ba9292caa8a7aa12a4bd38875ac4d12eac24243ca12b0dc5a1144b1084a9e22956d29eaca288ea66a5b29608a9284bd17ac14284a59a2ed0e579ae75add1e1a3091e5292a546214891e4a956d5c5eed2c49528c909624a94665a4667ab093f40e62225091837123256a05892a6a32f09bd056525284cf52d253315856e424a0ad21a44b4d34198ac24b48aa9c49314f4cd46854a134105390a58aa69e94da53d22e84d95472836154da64f52929f314b6165a5090baa9a8c6c21471248b14c529348f25a51229c674b4dd485584d2263696652916b4c452c48d548a0ca5995e7822eb412b694a63695953dbd898ac226e5269034d05655856e890abb3b695c5754b48534ac2a9c4a32f30679af1b63682988d7baa122eaa9adca934c54e24569524da9eb3d965ae9) (br 218 (k 7 15 0x2c42a4591e762848c146884aa561344d2589b4348945b92f33e8685aa250d314ec7d9a2849034b18347546f63051b4bd09819099fcb4126b2508f22c912b8a52109292285b924ad408449c4d2cd1622e751bca822f2cc9d4f2c48b73485e979a1ac6389372f2a296a829eac238add1b27ac18491242458d05654b531585d254495a7f2d8c8a8a638916f415c4b2a829eac4625098d919799a55375) (br 226 (k 7 13 0x1294c4b114b4251b94ab2344d2589b427aa9464bd3128da1250a32811f6849a652b08bd205195e6b28511238a364c51a34b348caf268a12213694667a10bb49a48dba4791167d8fa04aa6623a44f6f6a1b12f320657a3eab0f3b491268ab2748353a56228b3e8375) (br 186 (k 8 15 0x424894649edc44f55162552308a9248b2210c723e2fa5ab7549a3412a2b0a7a143092b42b4f238b46b24256946459224a13a6e2750c12b4bf344ea5122e559663a48945d41568fa425171f5422fcb768a042ad528c88bd5d2f2b2a12aed15b8496a4eb0fb54903a0a7b691e48956519798a94240cf42d651769f314f47d54da636749a4306a25b8b0adcf34bc5bd64d245c28cfe4d96eb190b2f3051b8487127e75a12b722e9b282b2ac30b74af42a6f2b8a32b08e922474aa56166474de6821f519ac90b2a4894667ab1) (k 8 17 0x1fcc725bb129e46d61c699a4a4e92a7628b074a2c8b87252468425e8d20e3296254342d514669e612b255c9fcb569a7de4349025e8ad3348a0daad0d4855859d3a7464a4569d2b0aa7623cd1b3a59d5853d6c70e15a812a4bdbca9c2cee95c5292a65a4a53d5669681aa2fb0369a579549d22a4a11a452ec6a7ad2aba368531234b34aba97812968de3652acac31718e4f454e256eceac22a4cd214bf12250b3ab0af65e4f636624c697ad4ca53d23494d65824b4a974c24608ccca551669295471a124791a5812b5613065ad12523a599968748b254cb559bca32b1))))))
(br 178
(br 66 (k 8 16 0x50952871a45eabc50a4494b345a6368f98e7ba06d71375f9ae44d5135d8e565518f869a38c77b88f9ae36da466a8c89a3e7bb1e9e8b0e92a65a9488b46d195a48dca5611226694254cb69eacde44354244922568cf548b721c63bacd723491285021e694aa4893481bc7f1b529438d2a911f54bac74a1a9b18428d0e47dd6815ea9c47cf74088196c5fb523dd6ea89fc4f50b65a366d17a6b96e59a8c8f9a6eb54897a868daf5220ead72168fafcabbdd825c479224816150d6692f2a50d50c241cad2c082a4611c57a2e8e65aa6aa22a410425549d2bd437122a29eaa4793a5024b5693492f2073d4deb247d2f3dd6f5a56342652fb2128da96a3a869f88cd2d1b9b94b15e55e9e8fcfc33e968da12abd0c748c7a5cde52b0884aaf431818fa5ecccfd470529fcdeb317) (br 34 (k 5 10 0x4271a18e249a481968daa910246ab4cd15a5e8699d68cab4da1e8a11e59915a819699a75) (br 26 (k 7 16 0x2fcaf0872450246ab43acc3518815395e56af43c922468dab11822c4615e92224529688b2212748624655a3c9a281244aca7a8cac45457a3cae2a1ba884af4795c49eb477a2f45d284c12c48cab4da28ca11e4af244b13047a14fbac24a11a4284691c57ae94647924443a3274851a046d3cab44a6128c8f22cb065a75) (br 18 (k 7 17 0x4daa432d314f5528d1b446b349111b2dc8dea45bca53d1749ea1268dd5615491a4499a749a414ea9434cd6158da6ac2ac86d96ac45687abaa5a36af4369a21b51a05b3c8c26d3a489614713455a868c11a4595e8ac9e6d11746d334e9488569869b1fc00b4c86adc8d4656275) (br 10 (k 6 16 0x26d3b4b502b8a521c8c9ace5bdd468ac284cb52934aa4891b48d33420559488da6691aad15a74ac4569a2608c2488ad2c49136836a8489244c11e8c1434812b4b12459a20474ac4cd305092465a75) (br 58 (k 8 16 0x8ccbcd89ee8daf3374fcb4b02849a28ccf56117a869a284d6417b8f5365e9fd44102e91a4915457a868f33108124962b08d16084db032956569545192255a6d232424d14667a4feb2345714fea2988dba51d2388a334eea2eac728caf508d2368f24891209128dd21d465622f4b1608f43451a8690256446d02609a3292255a58922cd191174cd40942589821826d2162b45db8aea810811b55a48e65513c8b2348ad244bd306321d661af45ea6c38923990815be14d3165d2204e91a4748ba38a84c1336132d) (k 8 20 0xbaa7aa9434890bf32cb71c5528127696ba416e8ddd46072a68a332d4a53d549d23ca1a490fb98a7a408dab08e421117344749e6bf32c8bb1cb754974579966196e8d11acd1225c51715274cb5290f2872326d2b298a52cd4091aad0a96150da695ab1a6e2e2248b754a1b4d584ad538ba99b4d585598b83c90254b3274cb50352df6094dc51996a1ab72fd170f236b5d86b101e952e940857aa4e236962464a93a5755691abd)))))))
(br 66 (br 202 (k 7 13 0x4656945d413a55a3a542810b732cc7a0941c48d32fc53b1d174090945c53a128ba04725052d34aa426e95d052d151bcad2b6d34cccf5524f6124b5d2bd13d4bd3f4b54d5493d1d5432114d8ca4248456a046994b02142569525ecb581bcae26048cdc67a2a469b4854c86c255cab9a53d3a4ccaf284a7a74af4209d28d224d6a7a910c72355274912ad3368385) (br 210 (k 8 16 0x1094ad374cd8114d1422999a068491908a8d33e7f590adac95274c844667e9ba8f7921234d0b426b28cdc49f9094669aa3db41f74d3a57a4491b5c46d609532923699a6ea38a7a133f4a456ccc60a5f3751eb3691d28da5ebbb02aba8e4a519a6909334ad306b33d05e98254ca5094669ab8af32d0a122599334b20cfaca8491908d331cb32fc9111631cb732d4e30a2ead122cd4083a50290ab509304a229ca8a9a9eaa49eaa3093a57a28684af4c10a93eed244a1274b2290a333d4b4d375) (br 226 (k 8 14 0x5e5693a5891d2849835924229d1722eb24be125a5993a509465919ea5a811093a57a5129a6099a4ded22a4c19eac25d03ea13594f52d5e92d5499a6914d6e45fbcc959f717054210e4cf16e799a55266d04659a62a58e5f86993d5359ea946912204a148863996979568156859425192259a5658211aad46489304a21644bd1b9491b4be128ca04b4a9abcac2613a44be528c9d2712525a5199ea9ab0aa48c91b84a457a3a4af1c4abac233c43b5e364b5e697aa44f552388f28c9d2aca3404a5f59d5274a44892d21146dacac296b048cb34d385) (br 194 (k 8 18 0x43ca4e90b36b9a61bcfb29d8e5faa42fcd317d5271a444bd8e599966ba8456922cd07960589a6a3274ad23a5995a4614667a3a4ad08ac1ac8439a667aa559336828d0792355a609125115729d895b9a6858a12f6699e4e9569094491a669224a5b1605094b54d584b71e4892b296a9ab4965711b582156578dac1244818c9d41b49bacac296a7a3632942452d3379975676374123697cb435a8ea0d85524481053da0aa55946855b2d2f25af3488b742d1929c892459a69060ada65ca422d830922e97ba53626f414a54d28296a7a4bec222e9b7b2cec99179719e639673edee4a63f6d548399d68da12811841495a4916426d82690b2711169994e849f6a95b8459f6a942454a3729698539167da3ea923f0914fa6a3729117a0a7ae9858489373329c95a4697a168fc2479c5e32bd) (k 8 22 0x425171668b9a65f98f410a35b68389212499161248753a2e8108b5f94e211665b90945d02391374ad092365be26825047ba5f099ea5a692829e8b084a1e8aaced056d4f45ed4f32c52d88fb6928290a9aecaa3891f6b4ad6d88293ee7aa8ea55227b410e5711a4b250439197a090265584519969b2fef222ea0845adccb389a491ac820439328aaa91715496449144979a46125e918482fd2ba0a42b0a7aa926c9ec2dd2bd072448b25c5891a48b8e552cca1a288e9425175e9712f4eac10b248a1a40b34224e918642608e229c8b45c32d4e8baa55914e8b9e44b58e59ba5020bf2ce32a08c72fdd281225212888111735881136338e465538910e4811c526a95657aad151868ceb5359908a719b0919b174093d22479424baa1))))) (k 8 19 0x13f5ba16698492aac4bcb347d1c4d10d32c4fac10e21a9a660a84093594b5615898268838983595095948850c84d15c4914b71269067d646a2e815ec7909025fa3f59569a266886d35a501d578d2a5a3e818ab59588a34885692359cc9827916e518e222e9ba574d4f49fd654226c6130ca334c458c251862811e55a4b56248496ac52260ba42dda286a422dd896556142d511f6d274a242a32f4ad2d4f502286a8cbd2b0550f5033d4b542689126690b25aa1225821968daf4d148c24588fa2b4611a47d226e225d026892319))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x1104080000000000000000000000000, 0x121c600b400000000000000000000000000) :=
(br 139
(br 125
(br 142 (k 8 21 0x2cc46846cd585253211b4458aaca1b5359290a348b73aa845096657a442355e3a92216e4da247566a5422a4a3a90a4a869adca110a4aabcc32ad9a991de3b84d5128334d2911a20d6e8b27c775784a8eeaf3bd565e4954d5654a56625c914849a9dc632cd433bd86a52f268579aa8ca1b5c1615218a95523e4a47caca42b4c566a2d3355c6ca52ae49288529495496f22e2b0d2c579365cc6c4bd370f4b6ca2441372eaa8f2af046bab1ec72e4b70e45555e5c914194955794e479725123e9d8c63c91e8d8a84d526a193547d4a4d51aaf15e31add12a913e1651f4b49527d2e4b426da6a13f8a56347f4592d47d52164a926e9514a9f57896a2a8fcd43bd1ca18c6479bca5488632ce1eb12d230d4324a4226e1e235353bce6369353bcf250cef428f74b49bc3d4b4589b136b763965555790e4b128552bd) (br 102 (k 6 9 0x87a974d29a992921228d9ccd54116552939a6a829acc41d66a28f595e5414ac914ccb44e47552b1aa0a6b21) (br 152 (k 6 13 0x282af244b726aaa9354cae427d0fb28723aa942dcaf2b749293652a54a16ea51f491409324a957a0a745996e8798f2927e26e1e8d90a2469b295162ca94c3d2b57952bd) (br 157 (k 7 12 0x14952d4d27ea5da45966aa5a829cb1c20d392456f4dd5d2b1356395e61863af4992c57230cda28f35535232d43c30d124da72a797f4e55ba6a5a56d1f9a97a2b74d87c8430c41a56af9aa1e3dcaf18657da55743d6315) (k 8 16 0x1231555e8bd4ccb54122b354e42f65a4566a9ca42274a118a42a6a8d2c469aa6a1cac96a829ca2a90afa2f690b4cb39aa7d5e1154853557a7c2c5352e53f391d5364848148d3c19cb31232151e9ea5494628a12bc992c4bd3e84b5159ab1d1b34d7248525214d352858e2aadcd54d4892152c7f14f2f52f1b244af1295097ac7ca96556c5ec849aacb152f629549594fe90ca7162d2aba42d31cc4bc6c7f14352926af31c91c084852e3c90a63922810fa5c92335252a524eee1064fa5c732147f46ca797a4fabc4a5659aaaa8ab1ca6a46da5353f31c77cb54125b392ca9ca5694cd458d2b9aa4694c56b2c3)))))
(br 135 (k 8 18 0x131455292c4535395b93bc988eceeff6d49c4294249ab6a5d0d192f45569a50cc55293b285625e898a72c594cac16559aa6fa4968e2a4b911d4e45fd0c9bb2acd4a25ce52a57a47562948276b350d614decaa50b3b2ce525485292c58a04ed4b6559b133143450eca86ce521495712c4bec752945833acc125b2aa5665fc74bd2da8eca5271b2524c9721435b2433b52d2b50e9a535154ae1a625439297a24b0d2e63723) (br 123 (k 8 17 0x1223f98e832c6978a633a4c8c98b5326b3311e5f93514a4593a5cbbce6998af1ca489cc98a773317a9a95e48d0d362ac95a86b92f4af49c6c495192ae33cac8f3bd57230addb4ef98a4e9aa1a136934b4bd8c8b114a5897ac514a928a54952652c8357a5a5ec646695e98cd44b4a12f4afc997eb9b4eb58a72795895b3495cc54f49caf2f68629292a6a96cc4929429aa5acd425272f6463351d19c9a9352963a58a4636b32c69fa8eab96b58c8cd2d3b26ee691925464b5afe5bafc598ea9bb38b14a455d2f9da47310ab3167691c941ee662acb99dc3519779394742452f4dcec4e6776b51c63d8c5f96753a794955c4dcec66922a118e5ba4e864b5196144e58aaad344296650a9496d0499a2b35092ae49f294bf3a8b9234952cc9930a2b1d23a5c8508ef554d94ab10b3669424994a5596263ca656d3) (br 131 (k 8 15 0x25acd35d094ec589523b9722f4b63f95e4a49dd0c94d4c9d8fe84ccd5635d4f4ed0917e35f0e1cd3550e969b4585ca5b414d4bd4852949c6c67d4799a422d8ce4cd4f3f89b53edeab9294d4bd24e364ed4f4258f231223997a4f89b2849692650a449f4582f6af3b485431571b579394a5155b48ad0c9da8691a57354658ec31ca9ca8ea98918d89acb49ac55215c9395554725a86a2b2b12d62d16286834e58b245364b457c56576309bb1db51b272a3d3d862948d04ed665a8da6448d633393695ca59a2728ca949ba5e4ca5b4d1572bd1f52d0612d3) (k 8 19 0xb912d39394a92f4b124424516ad9368da2aa9acd4b50c419222c4b38dced2b48c283098d92e91aac48a564ccfe459334b4cd86b0c45411633a4c93a6b494b66657c356606745cce7642527918af4744ed62668a94b53b335665784ea2ab3458549369accd692bd570d8d893a153b425152c4a161a86d7172618932cc9db0cb9335271269ac76669691d39461972669358eccd2db2a2a8f84294e44942599568fa94a914e59b3427649d948952afc50455aa91d4ac7552a2ab914a8aa5ac584b4d29)))))
(br 148
(br 125 (k 8 15 0x2c44291a7b9324e9629babd4704b9b4855091a4c962c34c490b131d16e5d90a314b12dc63a6d3d9d89e8b7a2d4c3994a5b8bd27d277309b9dacc22d4a5bd8caaa7a5468b595782154555536bd2645ba966218f531fc52c863b0f2423f8bd48450cad478e89aaf662176bd2cd871b067a4a569a91f22d6529da66290a4ac87d4c484d2a9aca4cd0c4fcbc5e93f4f578bd50d3515e39b1c9d9d8bb1cc8546cd32424697a4cb1d8707) (br 135 (k 8 22 0x4852b35c4c4af4757a6b9314f52535e5690c6c4659a126d3b36afdcc93d6d674d9496b925464bbab731474d78d818e6bd26fe9ca33334de764f8a74c4b397f6751ba4ccc26d9ab39ae98c96463dd3927ccd28a4659b2519a6bcce56b315346cb34585ea95854554510659a2e56257454c51547e4626e8cacd2b31e66232b32ee4ecacc72de4abb0b755c994cc5e8e52353a4ccc521475274d812622a2c8109da4d6e93a65591f5ca22e7e4a9429594e90a74a325c90aec598de53ac5ae29d254749d0b34953a992c55ecb) (k 8 18 0x59cad2f46cc7090a75364692a4c8ab9469b58cec4accb2fe774515e4ccc5271665785993f5728c8b4853a4a8b34689194657a7665c946f58b5d1d0b72c64612b45a832350d335d824d16bb698509124a9624e94abb1768702c66645cd57677c6e7615d485564ca832b0ce5da571b34d5e27277b4d1b0fa99cac18f2355a7c5948a2a8978d33322d2a2aa955953a1a5335952f27d4abb669152bd1b071155154d485235421e4735248528ca4a2caf5298b211215da328d8509624994abb4590a46d5ebd12b699164e52b5192145576ef1153e90a26b234657a4491a6692b4555546532c715648d1563891a2ac74595e233234557628c6722caf31e569f61869946831065eccd3b18e5ed8c9d99c339a72346c2aab1ced863d9369f938af2c48722a5de3691cacc325e4d63695a4622d2d155872127daf07)))
(br 142
(br 125
(br 135 (k 6 16 0x50c9b13d51e36aba6e97abe4d96e4f53bb6a86448a1e7c9751d8f531fc22a4aa8a5d15eb75499a4ed7228b3d5e82dc8a891d54b21) (br 132 (k 7 12 0x9bb4c9b2dc5c94224ac49748d5ed52c288f95ea9336e2c703a94ab757c8d26d6da9af42aebfa3697aa6f64553daf88aaa4a569cac2e4a5c2b321269da3ea5234b9246e222ab92c84d95611d655d96e5c9754111b4ed665ba64bcaca44a9552514b7ac6aba5d1b14ab4aeca2b1d7aef) (br 166 (k 0 0 0x0) (br 141 (k 8 16 0x1434c444cdc294b125b474de6ab312d4de6a8b1ee53887a38b113d48b2caf2852d2ca8a9129ecdc98cbc65a8296d1e6aa90ea509352da664d555368aba5f35ccb22c4b0227b35b4a6225f35b8af4aba824d57b7b9555052da793d978bd5052da3cac95ac298a6a9c9352867a584894ad3d9b8a55569e2a4bd97c845094a26b2d25aa159452a6b575c8b3284a72959a29452d94b92caa9286a7a72a126b2d5d8a148d622a57aef) (k 8 17 0xd27d1590d3210f3711b4ba5c5591a4fa13db8b1cacaf2b8bbd213aa8431cef0e5690d26d115215ca146195e4c5215ca342e87526cef1fee24d581468d223449a8a699088d165215ca44268f2479ad5548f5ca642bc3e95ebb958b72bcee950bfc7c268c6aacaeb22aa2312b8f22ee2254711b43e9346513e7918e5ba3d3247d2b116c7dc42a0ab3e9224a84a5d10812884488fb592645a63d751c8bb26ea1a568fabcb0961b8a627d2e48a2ec4a94eaf32cb92897522cb8a425927c912c2488846598c5c4b24f9e43e97290a3d1aa91374f49ed659150c8fa6f69286a3a67619a85daab575fd439592347ddeb1)))))
(br 135 (k 8 19 0xc7294bd2c44dab68698952d3192a12395672e64fe62a3963650aa4d8a5435674fee6a3a84bd99acc4fca9a7f334253759a433b12529d09438de0a633aa55f3b857c95333f97d24aa517a7bc8d362bc9119c929fc9b2d90929cb10a529d6690abcbd318555323ede47297e9bc24a99cb253589b24a53df44b21292a9455d6658a765ec8ce65f5473d93710959912a510a529629ddf523458b32f49ea4ae52fd37485262730d125a1abf53485471b1365ba7e8dace918cc9170d54c4656d86c249da3f3f46e6627e58aa49f2870d464c792a42bb0af589795948d2c439a66aca8e31a465b91a13265455633f5482869dde5234ce7ea92852a4f8495525d9433f2bd095984653d4c6669b6557921a8fa329ec257a13d9291a998a2a91d427aa9c0ace27a8aaa67e991094cd194c5363494347c614c4fabd728bd52e42cb) (br 138 (k 6 12 0x8dcf52d0b0a632d4bd5795996a592f9d86f51e374f046aa6565992b6393d1525ccadde4de464ccb78fa3709) (br 152 (k 0 0 0x0) (br 123 (k 7 12 0xcb19691acc5da46bd1a6c71425297a4f555225532b14a5498e5596e5e92b4ed76136adcccbb59bbc495a64d4d39ba4e59941658bf4dc778b763ee62aa8eb31655494258b2e6626684a43a12b292a838d2664d4d3a09352a52792ac45da26561cacad04bea8f5528f2506fa7ab6a3aa677a4f3927697a8eb0d94b8b12b0a72a0cd6370d) (k 8 15 0x4f6a6d349c9d8bb4f55b53e5f332c69fa7a54d5b6994614a92aee671f14a5e942494aa9d4891853d5d8614f5a64f46155cac4bd579ea569b93d1d5395d5654971e2e859aa4bb286fa0eb55394bd5054b1b2761422c57aab8b79daee664cd434eda624abca66931a1277792c6aaa52829cab77d13bb8b42c7afab4ac36515735e6692a83358d89db4c4d9169da833346d3f277219189b2251b212929234be673b2768dd5c91a765492e8daf547938a2a4aa09a73b28d431534ed7651ccc99c8e3f0d24e8f93349e462ccc319ad34ae1319))))))
(br 154 (k 7 18 0x2652746cd348c35d45999567b8f72bda6658bd958cb35e4e8f92730e362ac93a7cd791c345c91f66a8a9384d9225c9525294d5897b335d893a425ecccaf50d86272a5dcd1f526560b118489a2aae566a28daed2726693a36d71a6abcac52461d65415d9ca4cd41264c36b8c350656506732d4f42ee8a163339c939618c36b99b1925b2191c1c48e7295a8eaa9454f6424c5074fc48a572f51e3630e2afb) (br 157 (k 8 20 0x9bc251b4844ad49a2a9a46cc70b7b2ccc29475396674d49d591655d69b512a2b297a49d6345145b6aa25ba8741868a0b95454ae729e84e6cee517a50ecb0d212a0cae5a26651e8b0d0bb5297ae58cc1c86a7a29b0d5153948515b59494345954a5ed14a494956ccb98d361210d41d4752d9414a9d0f475154e586d355921a9fa93454e53d27b31456661168adad334f53958c3c18655a0e5b98ee551c9f35e1a7bbbc998bd5252b84a2a90bec2eeca9e869ccd4117b2d86a4e9585297a58aecd38fa424b53d535258ca362eccb4ac92a664959634d4395c352714a5ec851b7b84ca13598a817b098fa5a122a58ca2abb49c93a3295a2ac38385fa6499ac4bd08cc3515999451d48397e9ba56a584aed1b8792b091a2a9a98a7a9cc3d25484b14b496c1df72f) (br 160 (k 7 12 0x52963aec6cc349c35d4f8da86ac8cd2e44b636d751c9f91c3434d434ce1a9392b91a4253e36f7256a7aaa9ca5a14a9692ba2c26460877797a9589bd1647098fa4292bec63b0e99a8650d338694590a4e52472a92a8d952b17b45143959de2569272cb45d96e5e854aecc72f6122ed7231cd36191b187332ddaf0d186a29ae93c864707) (br 163 (k 7 15 0x494bd4ad27266ad9570d21af71ee84c551f14d485a65ea564ccd361c1d1b196a9a370f2629c8a992a5a958d38f96283a36fb20e7da1e5156d465394c487a32699ae52539839de494ef41df76552895c1c61c3465c3c8c9eeef29283bee9a1ae529869ea728cc1d25454f743cfb5882ed1b8494e99a9e61973073dc61a96959667bbbc98a7a8dbed7b23) (br 166 (k 8 17 0x2e4d79192393c35214652b266698525669b9af2332e12f702969ea1d252d90a321ca96b4d4b93a560e517672a95422a33355d262ed2b5ec34395752676584d242ed7a63ce53d2aea497b2117b190a92ed2b3957a4ccb6470717a48498ab3434cd9624abb95852d2456d4359a5635d9614b095dc34a48aaa2ce53d2a21635132e8a66a132505eacccb4f5ca2f5651dcf74ce9295cc43ded72191c3c4be429e86389b22c9f2357b23556122f4cd4861efb) (br 172 (k 8 17 0xa52f4a197a4cc344651f4c94a5d94361884932b5c7d1595c1c86a4e8a8bd5d8869af192f59632e1299bdc17a3ed0c516133365858aee570f062d1565544b298b3d84a7296962fb20e9e86b972959870796a2a849197b9077d90987a6212b618a1a32c35dc1cf72a29ca7a5cc3c2a4bb849729ebed315e887c550d46895cb4ef47d3d46539454f714e4caf299a7a9cc3cfb5885babe62aa269a1e7bd15194e56d05d9a7454655149e0e4249929e1f0d4c54b23) (k 8 17 0x26651c8c35e47454c486a47193dc495310a2aa33350d665da4b0d396470f03be66a7a6eaba86a8c34a8b96461766298677c8e321095dc8d5d9cc1c495525991b48ddefb28697a121de7d9ef2321f1fa2a32aaa722470f35d4f92a635310f41dae27d7241c8dc3ec63ed864351f41c95c3e8a05cd9563a48c31aeefa2c352d4651522a8cbdcfb1334957da2a7a9c8a2acb254ce2a5cc3e4693ac45788dc2447d1b43e13335d85f6123ec3d276598613d8797695a3651713094b5217d8ada564bd2b98d15394f4baa8a939730d48490a128685da329ca5b0953d1b176c32e6cb07109a2a4ef73bc4251b4f6cafb91886d14af10791a1ac31754e551869371073de92a7a6f234344bdf6879df1f2a277cae8a4ad1b546bb092129eada61c66e2bd))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10002001004000000000000100000000000000, 0x4000004101c4109401404010040000000000000000) :=
(br 206
(br 121 (k 8 17 0x28ce13ac32d361a45fb2d2d618757590f3ddc29d1a624d461d53511334b953a8d226699d670867a6c733ace14ea5439626938a3758619d4f94e9122551ad118a16e9d3ac733945fb4cbb17e5ba5e764ec9a0f93953a4b8c35dcecd225d3f49d2f22e9fafcf79684fa9ebf314d318a67bec5fc5c5f9565b9a6d18f81dd358ba664f92abf17ec52cce534526a50cb98a8610e51d3e6e89b0a2ccfb44cee0aa52b0ccb4d9c695a8433c9332cab2fd274d8f72fcb720626315d661434676b28d145e3f5518b2d24c34d7689b954aa9) (br 141 (k 6 12 0x47d173dd4333c4b57e599b66899eef2628c850d3d4a2849350ccb1471f84889234a5315c261aec8f8a52a48bd556598a6a1a254a96330f05b9b64fd9eaac263e53dde4da3261a4ee5) (br 101 (k 7 18 0x1c3151867513ebe8cab2a6a16e9099ec326d132edca13735594e5408c326ce53a9c29d212729c2890e53853a8d176959c616e558fb091cc9b0fa753853a950cf3e6122752d7087c8eea361b144e89d46b443dc9da8b1f4bcfb16f3750c81849091f48150e621cb09938933dcab2de26a9) (br 91 (k 8 19 0xa523f574b5b514a50d151516550a5a9da3e44d373451f0a5898ef9ba3e75ab8eb1a3571a2989d71355077a6a7cd54b31dd4a4491a6898a0d1aaa946554a0caba5adaa8a8a92d1a33b47c89a6e44cef8fd5eaa9f26e8c8c556ccf3451947eaf0f13b1579dd3d2752853d51978a7cbcc5a2c7d553ed378489d4d89d61b9450a2a72a764dd193965a425554c5138f93738d5b14aa8afab690662aca8aaab131cb190e543e1293c7eaf7f152689ca4dd192ece5968bb43eae4c5138f8bb6145d93e9b38d436b18d284758aa6aa2847e9ec28824493668aec3454a75aa8c32766dc25cb43) (k 8 14 0x1ee72a56931eea1176419cb2d47c4e8a92753e55506274679f2a925a69b14a7936a15d9193ee1e295ca3445f9866289a49cec6798a61a84629435db1a3ecd1aa9cb2d19e33d8a5f9d71f5188f31cd3344ab142cf25672b1428d4a5498abf3dcbc2ec83b29ca96a3e30cf9136299c695a845f98a6197672cb45cd771f97dac77a3e7b8a16787ca8a43936679c252aecab25672a1ec515589a6e8ca1e95b0e5f57)))))
(br 226
(br 196 (br 121 (k 7 17 0x33c72adc2a4a15b8f64b1d668a4c75a8a98a4e48587350a12764e98a2661d94989315152717e90b0ceb9a96d516fa810b29a56a50a62390d11ce26314b528493758284d2b534586450c3242729a2b709b44ceb5b97e2716a5093a728e44b24cd22d4a13eb02989d43ea62a2be43153a4a8b3508a15ab84958a15a8b3a5f0f52d214feba0ef3b47c93a291f24dca1cac33ee5aa5) (br 131 (k 6 11 0x4b51514a509175a9528322a5065a2a68a9a89ac9d45455651de7ca2e9aa8b2daa919c6a7c1f345528f734c68adca53e6264b5452ae96c85862dca5242c375aeca2b0a25e7bd16aa2ace18aa6b2b) (k 8 15 0x50bbcbf53d1f4dccf25aa28c52fcb520eaa1f2a91f29d2d4c2936a15d945878a92d5ca55545135b90e59dd94a289adcaca931c284a622d68ab2a84aaa8b1f2aaa0a8b2d518db31cd133c7c99ec5126282a52a65abf14234ad4f72f28a514e59d942516e62129dd7541515558f9415165a4d5452feb1aab131555b612938d189c7c346aa5db1a87cdc5ac66ae594a12832d47cb6a321a3098f9556362757b589aa5aa2aec391765d25af92947528b8d0ba54d4ab6a8a3ad545958d505454ee12e5a1adc47e1298a2617f0926c5dc4d6e1b651a8a5fc249b6789f20d56212b50d136e2698adcab3a9131424495268d5df219e5b97e3aad4d131495a6e8ca75862549d2fdc25155527e98d95ad157951455556e618b43918645131a2a2a96aaa5d16e6d986753e4509564a93a6d97ee1978959f255c25311cb1330c5fb8686cb))) (br 101 (k 8 20 0x4c5415644ad553d112618fb45054946aaa056a629124f51544d094e9134c5274adf5ad1091ca8726d6a21295565a22698a15534c249b4e987650b54c5360d29d224d1315873507d549120e534c247d26d3a4258a16e5f9469d618b4112695a87d103094e8e46286292b095490944d6a083a5ca340ad4791f4d16191426c1ca695b95709549120ab8490e4d9a56a4258a5d09b3cc72b0c8f28cab5a9a23152a15987a0ec316e55987094e9d40e5b2965a2c255268be45593a2750f4a97ee1) (br 131 (k 7 15 0x1865ba744d519348722289aaba693a9c2b50d22eccf229f2a92aaa7b06a514a4d0e15a93a628b73e55213baab1b575154a294e13171e5170251515b98a5274c5b29dc619565f8e13ad8a4a9a25496517e69d147f52a4c5f8d34fc9d528aaaac9f295d65153d70c7c75a2613a813e54a1a65596e63a95a2274752958b2d) (br 121 (k 7 15 0x1a267ad44d4d23a9f270a745b86949d9e7caa4a2aaaa5176599866988c2fccf5a8cf204f93853a548fc68955528d3549349798652aae629dc2cce34f8a55b92e5f8a5385a61a6a567c7c5f9a29325e938a55f9a6146a56898b2d) (k 8 16 0xf72fd374ed2d1b71f33c619ca87a562a4b59dae61cabda7f3bb29654ed45dc8a94ec7e16a54cec9a2fcc3314d22acdb1a252b0d264252116a349c3458f8619555f976a514ad114a55b06c596cbc87aaab19ca4dc9bd553d14b190699deaab1c4eae39509069aaaa5a295584d5cabc4e3e1ca3a9f29d224d12a526232a525eaab1a9d968a523e7526e8ca7ae50759a48fa9545aaaed8d43d63d39131559bace71a3289d5c8494549eae89c7c4d9126895293155529a24ecb726394aa8a99ea268cd5c5555d4d527abc7c54a4c688bf4ecb6fe27495344a921293a271f1191a54a2ed3b2db589347ca2cb49da3e96d548498652b9686b7)))))
(br 196
(br 121 (k 8 20 0xcf12a449a25098a5aadc390a92856e3d92c345d6930d14d872adc934398765126c79142fd21758d13ae4e484bf61cd4c0a62254d12d4a1be8659a3274c4c51465fa42c317e5192690bae6a811425542fd2161a4e75cd43ad6e28587b32d2b2ef58f1876b1424b24cd2314b5284fac0a62750a1346269383ea62a1344cb61be43153a4a8952cd422856ae116d60d2b53d7e25a7d1d58a698b7314cf7d8e51a45f9dc599cb2d2858617e59cec59c7c4d1a493689192568cada2515391484689664d2856aa5) (br 131 (k 8 16 0xab284b51a2b726a4a9a2a53e4e10ab2dd4a32d42284cb5a8cb54a0c529f2708a94199c26d6e678b52858631565515f22d5c25295d454c0cd4ea5753545451523b6aaea0a9ec1a2b63d494f4fca2a5a8ad8f365b519c689d22cabbdc7ba8493aa28ad949aa8b2daaa7c19eb1ad67d2d4fb1a74f528a116ea92d4d116e5aa94f9898a2a8c7914a4498a6896b1321c96b1b21618934d4b716aa5242c375aec4fc7d96ac6d14f9529576053f5b52118132e4345619556156d2aac2d7468c562651555455c32b) (br 141 (k 6 12 0x47c8fa2e7ba86679df550b5529c21de5f99e8b96b555761261aec9a88ba6b5598a330f0c2af2b4a82aac263e26d4f77a3261a4ee5) (br 101 (k 7 15 0xb527e96a629bc254512b848b736e6e8cd5c3aa1e72936438bf21c9b4f99e55c9c27d6e6d957130a32fd214e9a228d421b647a430f33cbf5ab0c2cd2a4e97ee113784aae2dc8727cab938b736cab8990f2fd862549d70dfc3968ad69454c6aa96aca13184936b744cdb2acc33493149d1336cab2e872adcdb17ec33a9455552d7c85da84ab2549d36cbf70cbc558e52aab73e4ab84a62396262fdc22fd8743) (k 8 17 0xa14ed4f4dd1f33c5587cacf55455459d85ad555d509555148498e52b963e31cc33165a1c2618e5268f949b72b2ceca10a59d785466baaaa8b1f18e629866dcb5472f25a8f8b2b0cf92baa126e8ccb496abb1f97dac77a3e7b99e515154b45cd4f899a24ed4f44e6e8f8a195d541a35d3e517aaac687de4b2a2a5ac665f570226a5656ab5d5167655545614e350945b99374665a34453d41c2a5aa2af3094c5138f8a11dcbfac62774faac4c53cd1aa97687cdc1b687d3ce3346123464e58cd189c7c529a25ac66ae594aea849b9ca8ccb51f26e8c871c263e29f5589d5ed625aa2afa9ab6e2eaec96be42ecd24b2cabea6a4d76e4b5f2672944c66a7528b8d14f614d15d8bb4b8d13ad546193b84b9686b7)))))
(br 101 (br 84 (k 6 14 0xb716a4e8479154e906b7204931ca2a88a62a7c4f98a4eb3ca1a36ab34c2416e62a82c2af2e51549551612f905f6aac29a4f915745849f417556498e51453e395029b) (k 8 17 0x39472a34599e43c9f446a044c45b95628954c5234518b728db6959d45ba6ebba76c099e518fae5618db396263147512f5b9762dcbb3ab943a89eaaab72edca81848db2cdc29d2262de127085f88a9a5ad5b957090ab849d4e14ea545b9565183ab0d134e89d1f46146b440d45584ab298a8aaeaaa0aac39a81e90edb44cab10e8992cc3b28872dcf3212cf30cab17d61a7461a6c899865589a1e8c34e9376513661cd4d20f484a6a9d1f430efab284bb0e6a55936691c89b13a61957651caaaaca814d4a21564ac24693cc4391251b6d1305fa5ca340b0c8a12c551f421ccf84a2655936692e89b23c9d28cab3cc36ca34b88923c6b21c9b5b97e83b0ceab5)) (br 150 (k 8 16 0x2ac972dca312e3f9a6518c228c7c966d3418771ee3c8c3070ee49a8d1b5d8638fe4b9763c8eeb728c6392e628f228c93074f84fafcab2dcb32ecc5102909f230b4de634c97b1dcaa50ea848490771a56e51a36bb16e51a0e9f1a6f318ee552a54349f2155248894fa8ce52aac692672b1d4ad1212708aaa6ab5adcbf28c51d0c75a270746d7641d0623eb72fec62324f519abadc97a8c6198b074f83abac9f97e97a2ec314b13385e69d) (br 143 (k 8 18 0x33c269c2b2895ac6abcf6124ee42146628e52ed4acf3868b2f063b4ce53be8a5164258d4b84811972aab17504b552d144f5ca878e527d0fa29695deab09ab9452c7578980e73d5561289d5efe2aeaac246dc9d13b58b1c253b44e86b72629a8d33146d97eb3d545f9a6679563acf61227a6db964e759c31b1274f96e7585ab84a55f84f97eeb2dd2744da216e6297ea5385a612e691451deae69a959ef30c6879aad14b1c9d4a2ac9f0b579a95d618e91ad4a5275c307) (br 73 (k 7 14 0x8498652cbc87a6ef31633ae829ba86a28e18ac1c709d71b0c32ae5e1a69d344a95b84eafd1534cd17984e986e15dd1345545838c534cc341e37650a597937798eb3860e4f63618a52c4d3126c97a1e51a370914a4eb86cb8f072d953a3cd1a548d35054b810e3629a66898e59884b14a9184d15b8b316ea19468da0e9d224d116b83a36a561d5c348d32fd3a4494134d4a34d533b) (br 59 (k 7 14 0x879553956e618c3519e72f2aa79dfc599c677a331b18e61c1c899c672a1e3bc8327a9b2cce30d3426ab370bb30cd3aa945b1c4d195b8d12ccc531cc334cf7518699766798670cf5198d8619366794abb18a61a7c8316a5498b2b838b330c4726e95b15e757) (k 8 16 0x274b52a472a943bcc7346fa26c72a9468b0d6e2bad14fcefac931514c39ad94b294a4f5314666a465ca12a81464e1234a5a2ee4abafea18a92960e8de045293a619633955526e89a3357233a72429f913abe4d6e2aa8aa6ab7bf8aa9cab7a189acc4679c261cf4aad0d198d8cf2829591ac334cd119ea92caa2aba3d9a6a5799655144d56a528cf5493b5513b3d4660e690d15b9d655883b3d76137529d6b7698b73bd864bd0763889a32395213465ed38e5344b522757c9afeb70b1aed553956f4310f6798669c6c295276798669bcc5a91a295524ec1cd22315630cab24272adc79acd3a1575ba86978d1839e6691566797431d2139586753856a3cc349d6b73e5523f0ef2ccc73954a688a520e693856a3cc72a94f92ad524d)))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,false),(82,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false),(56,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1.result
