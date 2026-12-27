import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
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
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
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
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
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
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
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
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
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
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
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
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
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
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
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

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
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
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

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

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 113 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 113 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 113 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 113 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 113 238 (0x40010800004000000000000000000000, 0x41040041207e4104100000000000000000000000) ∧
    ClosedState 113 238 (0x40010000000000000000000000000000, 0x49207e4924000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 176
(br 137
(br 78
(br 132 (k 5 8 0xa3c14aa96a82afb415445a93f505394ae0b490b32929f82aaa25cb52cc349170a369532d) (br 142 (k 6 10 0xa4b04a4a5c30692cf2cc6d92e414a15988b9a59e2d4cf1b4a120493392d2679664b95650a2427c53b6d2e4cd0b60ad245c9f615491b59ec90cf2cd2e1948564942a9) (k 8 15 0x45e3e6d97630e8bc7d47282cf28333a48a72d293c5c40e8e9facb414cd12504a0a0a89ac861a7e4fa2f1f22ecf044e65519f9826792b504d3adccd9213f8fa6624d9ec90c99999e53a5c30c878fa855222e6f95c519a6559a47b27e5999e60ab6b4d05536ccd467867977652834756ca4c2e4e21eaacd452f163699f1742e3e2cd3f958a3a9285a2e186a0dde6acf0b5c9aee9aacd5b99ce434992449b2224b313e59c7c44966bb13f3059333166d99a822ce44593e6db248b966d9b8827e3ea89b227e67350695a90b7d09f8f84df0b355f6a30526a999b34120ac28aa42c2e920e4211564b914150a1324d38b8cf619bf051a648a5620b22551176c99460b32acad26c9d4da33c24cea42b246513e34aa6a0a16970ea42a85532d)))
(br 108
(br 132 (k 4 6 0x505855252d28296dd555) (br 136 (k 5 9 0xd6afb6522e99aa7351172a6cac284154e6b2d56449d2d53d555d) (k 7 15 0xb6a944dd27beabb8524e99d955508bcfd8522eaa94e6fddcae1bf3f56c6d25cc1348f6a9cd432485116ca4a899ddc451ed539ad24998c11668bb3db565d8319e93d943fd175ae6646e92afd6d699ad0456e2e99a8222c8d95664acc8ba82a90b325c692a4caa0af6ca59446993172288b2cc4516771524bd2a917c288ba2c5052e559a6bd156b3529171518ba666f95ca89a47b505539a8ff4d6ab2d)))
(br 68 (k 8 15 0x12b1572d49c93cd423cbf8ba1eae9be84d4434e2eae9be84dbc6fa83650db1bca92f682458d38b864c4455c754e2ee13471026d9fe5593f3fc812ad260ea9aacca52375b30577332828ba12154ab1b5461bd09488954b86497f171f4a7425824b5090736592a970eebf2128d54b3c7f83493f354451d9982a66b3354f624472a4dcff11aa985a24aec64a04206a248c451d2a62e26ac1b592d8491d4b5bf1f22282aaa37e3a23cff1059b94a7faccab968ab3fd5b596830b) (br 168 (br 132 (k 4 8 0x6f9a7174fd1b4cd2b20b39) (k 7 15 0x10267cd4254b434d052d47216b1f42c1c92eadaed43390da2484950864858ea5399e33ca2291a63291a14f394756a272bb42c5de4d3f5096447a36ad89254d0b1179beb5059c9355265a88a442b7915f4b59ab044bb0a4b59e60a7e25c8ba06cf19e95cfe726920b892668f8df8588525c6daeaad94659a2eb567b249aa5a508cf16abb45d6325b3737cd233d9369)) (br 58 (br 178 (k 6 14 0x47423f3f878bb8939fbfc9fcdc9dc6e5a4dc81096aa2172d09622a48cf4fd5b46d376f68225b758eaa4a485d92685acc5f93e3292646b3d5231159bb9555659367ab781) (br 198 (k 5 13 0xba90a82b2469b897a84ad210b7fa83756955554cb511216a3a76a090a4ab4a52a2349) (k 7 15 0xaed25892a5594245acc3968972a4593266a2bb3756cc345e3a849354753ba0b3c13f2d49d1d67a9c938afcd5274eeb78326a84ab2aa975a084dd058da96cf8ed1caaa82888baa6aff4de5a103355d69220549c4935649174d549aca13330649f4a922f694fd950d2ac90f54e866a848ba84aac9cc574151b26aa9bfe5a54c815263b1f15ba0a3b0b))) (k 6 11 0xb538ce49c97b414451d27288a049ca22a0d242cd9ec91399fa36a0aa453a5a8d9a664a1624c5eaed2e2829c952bb1530b1529359869ce5350db9ca6b41524c952933272a4c7e7e39))))))
(br 143
(br 95
(k 7 14 0x12b27c9499f1721f3f2f48da8a42cbb7f8df4cd1b24c8ba36879bed330ce62ed5646d0b4cc969a687a96c1a0b2b0bd2437e561674914af6b886facea69fa6a5e8bb50cc342e2e54d6c7f90f3fda68d8cf61a1655a5445cdfa5ab6999564cd355da3619f1754e1737)
(br 130 (br 129 (br 164 (k 5 15 0x1124b99e59a744faa6811be733fca9d1c8b9ff434749a9866fa874511a44ad32b4fd37) (k 6 13 0xa545474ccae22b69b94e9d26e8d8e4619d4899a8ada6e53a74ff969518eb24448539133550ea28ede43fc81125a12266aa8a3a4d65b69)) (k 7 13 0x6922427565a4a6aaaa8a296168d9ff2b05dc24d3a4a9e61a76958c32dcd34ed3f4d5be525357facc95a92679fe9aa7e9f0856989db4ede17b65ced354b53729d7651465d54a9ab667cb53b10337a592d4dd3526aa56f94b0df9daa6a5b4e7f17)) (br 74 (k 7 14 0xdf1b294a92a2a3aaaa124d6b2d31feab1599a92981a570f1033fd1794a9284952acad44e5355546fda5a64d52b5596a87e0c42e721529d544898e9755a58d0ab34c8dc2df445d1a8eafb95212beb2a8ead6534b) (br 165 (br 39 (k 5 9 0x1966999f1719eb5aa6a38a4ad6530346c999a681a564b6a6ff2770f) (br 32 (k 6 9 0x145292526caa8c753f14940e1614b5333e2e4ad1740ca933dff2d16633e2e9fa57390a4dd4eaca9174ad4b29) (k 8 15 0x23a96a1445e529ca94b8a3ab2d1445cff4ee725463a4dca4ad4939d59547653ad1b254d1794aa2a4aaaa2971526125c4b4c0e3b7508ba94752d652aa94933d5b4fe5a4b68a45e735928aaaaa2565474ec8bc2e72594b5555a11d4892ab518e881c2c524a5306a667c5c22e85e8593565656099eff969092d485aa6a50cf2a5961b4e29ba936514b959489433e0640ea640d3e59a5615b96a35955a4c92d62e16b1733d5351e7e33c2cca76992e87992d2b2a7520695d148ea73552169fa1ea52b653ad4d633))) (k 4 8 0x1330b5999931737d0f26f1b22e879570b)))))
(br 161
(br 155
(br 147 (k 2 3 0x11d43cdf) (br 141 (k 6 12 0x23aa3a1e2ba35ab12d111095797e87aeca0aba9aa7e17ebb64d5d52e2ecf19ea8a8e84a1699a74565358b8fa96a12d9) (br 142 (k 5 9 0x2fcdb2bd4b4cc5955b33e66a59a71737c56ccf8ba6b0f) (br 135 (k 4 7 0xd965a66819a633e1717) (br 150 (k 3 4 0x42d0522282c0cdf) (br 133 (k 4 10 0x67ccd03084a5cbf4a94ab2b0a9cca511) (br 129 (k 3 6 0x1b64a9a71752d05) (k 6 15 0x17610e539422d91aa32ec9528f05659474ccb297abb6da761ed3b52cbf2eda7170db214bb34e2f11))))))))
(k 6 14 0x42cdf49cff46d0f36429c9da384aa96896ca53690c9234b534ece4a8ff43e9645cff5f8ff6da1682b044cc4169265aee2e6fa06858df7facd3f))
(br 164
(br 149
(br 130 (k 5 10 0xb6b1d6d12529661b681d6cb34e93951ecabb14f5994b0b) (br 165 (k 5 13 0x56d3f1d45958943d5394a5aa0a949514e5dad533266b2e9545) (k 7 15 0x24c3da2e3698252839c5cff59952bb19f8b9fe87a12d9095c2a8ab2c2c9387fa06b31338ba1681ddc8496ac19b937b98d9b488dcd4a55950ba08b54ae0c45d3b3a91288a3a7fa364451b476a24753aa385a94b654d652539452548529616db)))
(br 133 (k 6 9 0x14528ab2d2ca2dd443cab43d641d566429174257a54afca2aea529773ab6c4251a28a82950cf5fd0f52d038ba3a1224b93ab340e3705) (br 127 (k 4 10 0xc294ab2a6b294e50519e94c45092ea4d6532d) (br 129 (k 4 9 0xdb14b8bca53926b2d415274451b) (br 135 (k 5 9 0x5d933659a7172768daa446d2d52ea2b1aa69493954d2950666db) (br 147 (k 0 0 0x0) (k 6 15 0xb553d4158d83545474cc28ad2aba9cb6d4b1425aaee6628505658b4d2da6234c1d95512c669d1c96cccb2b663629665cccd3a982cd478296a69aed4b33cd99dc5c256662ee76df)))))))
(br 167
(br 155 (br 133 (k 5 11 0x17ea59856d92a2575e82acc54f0a4b9b269a94c1206a99a75b266cf) (br 129 (k 4 9 0x1174cd2b49d1146c5da66db52d05) (br 141 (k 4 8 0x33d5151d9358cd336533) (k 6 15 0x1b711414d31762cdb6a98db54ec62b78364c5358cb319c7fa5a7e52d3b69c5cdf1769998358cb2d4c94a7f336d9a70f1294cdb727)))) (k 6 12 0x43c43cd365d9c2729ab4ece5aa54a0a528ea674b0c9284b594929474ff49a8e234b55d94e50616db0ff0ed763fd266ca162ec893650bb68d91ff0b4aafc4e61705))
(br 170
(k 6 11 0x8493b67a8e2ca5ecb539999394252d506171719e6ca1711185575032f6172713b679172f4df64e66938b3054abb336daa6cf85c7445d773fe8e999b2364f68585f9b682c2cc9cccd959a7f2b)
(br 155
(br 133
(k 7 15 0xc133ca9a2e81d2d59153176579a68da97176155d598adc5d7a54afc40e2e151516cea9a2eaeb3ca2aa6acaa22b24ed15519694a9cdde6614b5ba08c953b6c305416da062fcd38b8bd304cf5388d6954184a549c917a8a3a30b175ae5a45cfa25b174ae12664cf56e8305)
(br 141 (br 108 (k 5 9 0x17e4aab31143c28cbf8bcb54105faccbb34e2f3522f03) (k 6 15 0x1660b5bbd46d22fcb5549414d6b22231784aec1925f9b46d9465f96aa9204958b828d524092b17c79511024a8bf54a971759896c5f0aae9119f917574b52baa0d8c65ace6acf)) (br 129 (k 6 15 0xa59466db0a2756a4aca412ab517b6594d054506496aa38b894c5db73514b8b94b5a9be4a6672d16f2b49cb39294ccb56dc444e62e5aa8295a4e88a8f05) (br 127 (k 6 14 0x51ccf4cc6d9a636ccb34e2f290ccb52a962559224bd999176ca532d1458ba72949174a65b091294fe669aa76a9a561b7334a65b1117667a5b05) (br 147 (k 3 7 0x33cc12ed6aa0a66db) (br 111 (k 4 8 0xb32d4bb5185d926b334d7e4ac5d05) (br 149 (k 6 12 0x2a4b74ec43c5b284b534d462d52a27d8f23d0fa58d32ed7f1722ea096a4a666a394e88a3adb17705) (k 7 15 0x2ed6a8889fb07294e545445419989d2533396b6c2d5416d99669cd416a6bb58b7ad8cfa5867982a91b55d15e812f57608529535648b6a325451c3ca1415962e76f306b9c3d3f23a9684699244d1529546229cccc4ce5a2df5b88d8c19e3a234bd96d2db61775b594a599351297473667652d4729cbb27f334eda717))))))))
(br 130 (k 5 9 0x1093fc206d251e1243e72bb0a730d09a2aa69d8a59ca830b) (br 95 (k 6 10 0xd942c46cff5d8ff499173fd0f6ca175b0ff498ff43db243d7656e165f1655daa2a3965614b594888d95456c94551e176d1293fd2616669c5d0f3fdb25061695) (br 109 (k 5 14 0x30d466095e93a228ea8e7fa4c2ca9aca61e9d0ab2d6da4451d3feb6bb22e55a9c968b3295930b) (k 7 15 0x8b9be46a134157d2746cff2d4ab2670f1b24fca55390f22ed32ac55a1d97670a330cb78791737d0946d0342da65aa54a296ac2aa245e7240d17424b5596522a2adc5d0346e5a28f6f57d5749cdf46e3b4b)))))))))))
(br 182
(br 131
(br 130 (k 5 9 0x4bc61cac97c851d08d9572151682978b18c2abd254195c2c97a3ecf) (br 148 (k 8 15 0x10b0d9a2b2ab294a28d562f46da12bf4bd0419ec32ad1b36d7f6909d95ecf1d49d426828fad4a78515b6451d4a512a52e5565a08db654cab6ac2a54a5be8a940cdb504ca0c36dd1595616d227628e0657a751f5ac3c81a1e5958525545be9755152f5f497a070f32822e54caa956551509a08df12b0312a51a5f4565585b490b55d095ab4c224512f99638a9243d5f50415b28288b2526ea44b6a751a89d1127522b2ac28a3304af146d3528bca751f42d6ac9) (k 8 14 0x28a87ccc45cab43e8b2b4bc4e8d987a369799f4122e45d0b7faba55a8a819139792f87869c2c64a1ed9958ff4ec8bcbd598fce4678d325caaaeac911fa4ad53a19287a7502644895e464d255d55509506a652d2f2fd0b33d568dc747f9862aa5296a81d06a6274b52fe2e9791b2367fafca98ee971a64eaac54cd65f9b6c92924295eb585899a87532d4bf5bc34cab999968da56ff09d9cc2c275a661a172f8f857903594af3fd6b4150c5a95f394bc293418dafc8daad9f21)))
(br 137
(br 156 (br 80 (k 4 7 0x27eada236527e851036ca948588125d3ab5) (br 44 (k 5 11 0x1661948f6d54ac999e9f93f33ca5255b33726e87a0450465b2b0a9696aff) (k 7 15 0x1651b64cad440a94be88a25d92968679669f9b37daa93fb289da8e97b128eb3c4eefa8eacc9da5ea3cfc8eda56a0a499325694b54b4916955693c12ca36d695a8445a84b5fd11328e6408b34fccf9b96535a8e825565ad6551d4086947642b52aac2b2ad6a3a84a54854e8214da5e99555255b2121b297a52aaf1a71))) (br 144 (k 7 15 0x11755c54d6f2d62eabd44a4ab7650db7f956294b33057618337324812ad2623b552828edd4a4d953b3325a505519bae230d41b2941af93757eb2a98ab324aea83379da222d55331acb949b2d055d7f8a32a496a7681ad44b66e7fa12bf8bb3c2d70e999be2a69bad4625659bb4cbf8b9535253b2ab337fa231f2ae54cffa58c934c959d92da18b3294cf30666958ff45e830b) (br 142 (k 7 13 0x155255052d45eb24214bdb2aaad92ba2af0b365662570a26f1f3667e40d1b264c313b1716ac2d759e23eb52558560d24cc92a20ba130a9d13f8bb0f1f544d9a4da41435346e937118999a16a8875215b3412aac8b0ad692b11) (br 136 (k 6 13 0x20a52aeccf42d8d11f4be0b514cc9bb2282abf655655d25e8fd54646ca3a9991954aaa955ac8cf5c60b2d) (br 150 (k 7 15 0x1174acc95c4bd0a58bb64365719f8891c49b9fea9965718b89d5c5b626f3f54c7f993172a68be55552145da3eb554869c5d7b59152a8da497ae22d6b8a958902585df70a2fa255a845ceba1aa91710b3a97b5510b3aad6b22a6751173270b3ad64183593aad6ea47c8bd450b82d246497a214b53655b54d522d505a4d0442a821d4ab2756a5c6aa2ac85cde0b09) (k 6 11 0x85d25710b333e2ea1a3699a7e1593aad575978cf50c67a16b34fd2b829534dd1b26f2f13f9bafa8dcce8309))))))
(br 143
(br 130 (k 7 15 0x12d2929da5aa2c2d1b292ff5c40b354dbe61aae769692d8da6e4ed377fc84a48bb2d5fe87cac6fa373f0a2acd5b33d3f3990b29632688accc956d69a2ced3f1695c68a8ea232b4082cd5b9daed0b4fe6e4ecd32d5ff1707fcb6928e8ff46c652a7374ae4303) (br 95 (k 7 14 0x111324eb4521eb4dd4ab1fe5d956a52d41bf0b43c579490f39895a2ebb7f90f8d8bb559c45e8df2f6429f8ff8bd6c37e96ada665d9562cc5dc5e168dcdc9f99e60b525089fa2ccf27ca94289fca822c9f909525e94265aa90b3fd1b4451d4a5953a87facd3f13ecf3056a33d3f15218994bd0d4968ca451d68a4d10f3fda68d98646cff8595695) (br 74 (k 6 11 0x61595516fa4e57151509476aa14a44c5c8ec0d1bb4b4c4b90b6fa367faac5ea7e81a570f15965652aa89fd667256529be94b5d63a4a48da167fdf642b5) (br 67 (k 6 12 0x99acc90c2cdf25b0324237d17a4965635293887fa17214e529476f2b52169f88b6faac658c36f9fe4b494c8606c90a8cb53947696baa850f) (br 144 (k 7 15 0x23659bfcdf42cd297d4b6caba852cb48a1aeaa25a3294ed28537525b651337f8529bd54ead31fe0a489aab4a32b0a4a4ff2254ac910a52aac33dfe819be1c485df559324b735ad44b5fe859be4b484913551494a4eb7561496a95a62955645d0342c67bfcb75a894aab0aba9920ff0a5a7554dcc90ff96aab753a8813249999eff2dd6a2acc937d4a33) (k 7 14 0x22e095ff4951c56e169dce48ba17090a4952b51944b1d0ff4ee725463bad0599822542cdfa48b342d3e54969554a12d4c9958a519eb528452b262e12ba2aca3a94ac9144652d47fa2e9b93f5b2f1175265f750a4bfd0b9793e548b4aeed319eb58ba7f59))))))
(br 161
(br 155 (br 133 (k 5 11 0x33d66bbb0a4fd24a4af55d166bbab667c5c87d4c445b6ba92aa5a0b03) (br 127 (k 4 10 0x1925a9a65fc5d054bd2d26667c450f) (k 6 15 0x15d5049d51d330b356d7e47abe126b356d3f998cb34e52325b22d4c92fd9e33d5ba3c5c33db6a59a72f1b22fd76df0d32eac2c865296a0a4ce2236637030bb20acb34e2ea9a7e5ea070f))) (k 6 12 0x4a4d9266859be819338d9fe52d05d0acc7fa524cd0385a8f772828daaa81a1e698a75aa0ac128e3fd03948bf255b3692533f))
(br 164
(br 149 (k 7 13 0x2852d0ee968d34ce166f9293663652e067facc4be166da067f8c95052d4851152ddc295095faaaa08bf9694b698909d5555159240d0b5ab0452e1e90a368ea073f11d254a5505b2a3da446d2fb4aee5dc5da06b385a7f05) (k 7 15 0x8ba533b36c5a4d936ccf8bd2c2ca5aaa7774fc5fb3e2e5dc8933c95282a55965288ccc4ee2ea599e6dcbc99a764cd296d9a70f2cac1b26bcac62ad66596a2a39119991d6cc6ca39174453f998b52550f446526cc0c54d478baba0bb8497ea5e4c8ea5e9492c6154d115989536d0554d7f26711bb8bf92b2946d4550509475534458212999b06a9b6c57acd9f0b))
(br 167
(br 149 (k 7 15 0x1112d52126e5ac6cd337c2af45654b59486dace9fca52db294e4a5694453ba8859eef295452d4e5114fe666cc3c4b50f2d6b6294956c94e2549ce1487d14c2ab7652d652a3c5c90c0c2fd2f36eb62bf775998243d5fc2c2d05) (k 6 13 0x142bb8bced5325233d292ee2edb14b4ee2e90a3ad315388cccdf1296da6669c3c414976793a69a8e999176cc6c6d8d38baa70b20a96a664ce4303))
(br 170
(k 6 10 0x27eb4c5d094148baa71127284a228191140d0b5d57b2d212b4a231d1b669a662a53381c8482a5ea890388a3a56cc1365334161e089ada8e82aed338b86ca12b3121426b689243a127290dde172b)
(br 173
(br 149 (k 7 15 0x4fd539495347622a3a96303294b6821470f42d119cd944e45f9b6c8ca54b95242276a3a7f294852d4e4d9529514e53f3654742e14216bf94822afe129cb0645d1b40d4642539a588bca53951cff42db74516e3650b5f9114751b42d564851d40d1b69a5494a5a42672a8a6653a16a3a7e42d82b510950576a2a1705) (k 7 14 0xcb5e9334a5b70f23a14b5f9925aacccb99857b3c57a245a9429d29d47137292c699aedb620abb28edb9dc5c26c51dde52a5a8a9c96954e42828d94ce23030a351d33274d98ba071b1b66992d46e068899e45cd340ea70b))
(br 149 (br 159 (k 5 15 0x12a5ad74a994a5b0f15187ccd4737d214151d23a4aa9682c0c34d03949b31b) (br 180 (k 6 13 0xa7529830f0db30e1e7fc6c58f1e65c5d03a295155d39ca96b291128291b52d1c4a84ac5d1b40e8ad9) (br 96 (k 4 8 0xa0b436525487a17452d45061705242a8a5385) (k 7 15 0x9cc2d471913299236d4329364294956c93757d41516529995d57d5325ed35ed574ce1628c956f8d94a5338da064cdfe545655152d57d4b41742b32a6ab888a42a54989ca942ce8a5aca5763fd3a538951464aa95b254d4585a8f77)))) (br 133 (k 6 10 0x52d0596d4c4e6eec2b6c36e528dc0c9495328aa9a9793598bf4144a6a3952777f16682a128ed4eef1702eeceaeccd832cd536d8b5254a2a83052fe2ecf) (br 129 (k 6 13 0x2af2951c94aca45cdfa9a8e9dd44254a336d6594d05450db94a72a5cb5114145dd65616522d667211b31b) (k 7 15 0xdb4ed4b4145da8e28a8eb6547a58a3678bb16a508bb52d7eb30a5acd7e649a689159b5af665cfc5fb3e6616a5094a284bf9fccdb6565693654733e7717036676bb274a74a4cf8b9b72f13365a7652d5323a9694a60a7f3313637ca5b64ccc14fda70f141574994cc5a97f172ba9fc3d9e4cc284bfa8b06b1aca69a8e99c5c5ec3d7623a37a1e50c5db31b))))))))))))
(br 188
(br 131
(br 164 (br 148 (k 6 9 0x295350da50aaed308a9a8c12a4ea36c7f22ca947d6b0f0ff49eea184c14854a13a858a193dd56a58d573ff1abea3b41) (br 108 (k 4 7 0x45d1f49d0f25f1d0bacbda687c2541) (k 7 15 0x3fc8ba4e8da1290a7441526485054e91d416de30c97dbcae414132d34ea6661cbe8a1664fa749355897a0aa5b4d2b32dfe426371f1826d849e3735475923051a26a99c6c8f5a8a355a0a578a2a36db8792154c90a971b5148f43e06cf2426985a9a72145c69cad2f49d1e25697a4e8fcc893a3c95c16fa1bf05a28d32d5561656351d5f6832149d1f8d83ac85ff0b))) (k 6 13 0x33c9d42cd911f365a6b5ac6a59866d8ff85a077f23e619b285a2e4e57a54a0608f81b3db75b26a9ca3a90905a28bd36d5647dfecb))
(br 143
(br 164 (k 7 14 0x25ed32fd0f52c5fa96879354ae0b451a6a592f255058590581a6642d7e16cdc2441f45e966fa064ad038792116ca449d3785a1f1b10569942648a2a569bc152952c82c86068d85aacd3f25dbe5d5054761e9d05bcbc52c84be96e4ea55a62edbf2aaafad216a2cb75f8b4aaad31113a94abf52c87508bf4459216681aec9734e0aff23a2ce0a998bb4accb7fa362f49f16ab35dccf858a5cad3f2f61eab) (br 127 (k 4 9 0x32e6e2666695c850944490ce42732181a6735) (k 6 15 0x448a24b9525a97f2142511474a5a1e99a164853981cdc859964cd0b9b95c4ad3f84a5e82a734523a84a72908449a65a953215151d4e60687a744ae162f61eab)))
(br 161 (br 155 (k 7 15 0x1694fe729aa131722e85c451d49c51d3381a5e93c8449eaad6a3a5f559aeb3a52aea4e68a51d299a977829471fecf24293a3b2924ed925255a8f0bc289aa8b675d494d6493d2d2f23a8bb6d2111767c16e62666da361691e33e8f174bcdf49d0f2228ea528d9570b3fd7f49) (k 6 12 0x3653342c859567facd3f20a12699c5d0b40cff598ff40eee55484a168da354134cb543d8251c9aa72d9b4a7f49)) (br 164 (br 149 (br 133 (k 5 8 0x93b6d051059ba52559feb31534466ea0a0aa528a5a8d2c1) (k 7 15 0x40d1722e87a062fd411564eafaa29830f21f1b20a24d7e55a1eff0a17fc0eb637cff40d77156a53068ebb15d6f521b2a3a2968d4a90f5a973296979830f4768a43d119aca42ad762acff55cb749955c191727f0f46db63266fc5d0f40e9690ccc2962ecd39792b173fd030bbb4c7754e5f0f9a852c5d039c85fa5f1740e3ad9)) (k 7 15 0x12912951e2e88a3ad336c14b7733d09505218ba52596233315358db66c9294466669c3c99c9c58d17165b9b26b1c3d51678b1b6c9d34e8e9988ec5db31b0a11b6a3b24d38ba0a889291bcb541642938d98dc0c8ea524a51da988bb3cc13484a94a4799f174451d49e7246d034bca3c5e0b0b)) (k 7 13 0x5d966b1aa669a671711d6d9b269a670f49c82a1e9aa2248511a3a4e999b30323a88a5f0b117486b6609666f911305097f8ff819114251d49c88c5e8e45d0f3053f9990f37d2740d1d6c8af3646da4297a0ab3105426b6bba26172b)))))
(br 194
(br 164
(br 131
(k 7 15 0x2acff12a5aa12baab297a42237354860a9d28a7f9969d9098da067f14a49d1f4252146d6a468a35597e5ad2f5751d4261e82b3c7f88bd554b9ca0a8d8a5ce53b49d1b8ea8b0b24e2751b5163a84b644d5921b445324b5234a16995929e4999edb4be1f29)
(br 137
(br 108 (k 5 9 0x93df485d546fa2f1d0c94c8c9539be8bcd48b8df475539aaab2d23a52d7509) (br 133 (k 5 10 0xbea5a5ea0b0916a5f916b18a52747769a4f170ff4bac63fda76b11d52d1a5ad744b94adf) (k 8 15 0x425533fd1b2128ba748ba5e9693a55a428dd444b897295564ea367fe34ae852b7ea38310584aba414b54ee2e1a65ac5cc337d5d17b09486a36f15d37eb6575664b94b65097294c1539053f8a75ad5d4492629d5330d175ad3b472362ed5649abe7f8598b3b4a4e9d54c4e976ab618549534e6069db58bb4fd0315c5f56f698c15a8d322d923ba74234bf5d9824ebfc81d4e2e12f69accb525d2725e93cdc4bd4dbe54d2d4bcbd12f59a6e9fc16131f20a469561ec54d9493a8e9dd4c8d5a888ad4952953252d0f2fc8d4b48193e59c15860de5be9696a6ea9ad48d1febf0ff51b262e58d3b297354e44eab72db588da5e88ad4a54748dae84ead52d09328d664fc1612cf)))
(br 143 (br 129 (k 6 11 0x28b294e494c7496ade8d867a7543a9a6e2255346d37399fe2faa9a569d8ec14bea6e53dfe8da532116aa9a6ea28b5236528d9fe95) (br 135 (k 5 8 0x2f5090c35e8c395952bf27284a7e95d2d750a595a7f05) (k 7 15 0x21c952fc4b56630e430525e50ab282c244152d8494a4ad531765ecdd29b5890a5c6d52d05256a56f94b4169f0b212b5a0a9ba5b1b1a69fab24bcd35d5214eede5bd2d246964fcc1c599e284c91864aafe8a52d4317f2d4eea612da5b4c414bd5dceca3c2e6e13cbb20495ad4565a65fd15352565317236a595f52c954169e53f0e25e90cb575554951a7058494e4ac69d2e2eff))) (br 149 (k 8 15 0x4752745c82a8a5162e8d94b43dfe818d316a559ec6d1a6b33053a20735c690944497c6d2140ea24ed2140c415ff5bb292d41577206a53068ebb1566994b228ab2347f2844595ec922290a069329d4a2acd32fd7d2866a45ca5a352a43ca74452137d0346d3f2ccbb5aca45a93a36d054492f17eb525f452545da07055986fafc872552136d05529094852d60c2c45cff40d0fa58859fe94d156521ed6cd444a7e855f92ad9) (br 133 (k 5 11 0x8127c952a48ea5e9ca5282d3ca716654a06b52735d12a8297b090b3294cf96a8f17) (br 148 (k 5 11 0x69c3d21054da6a5254b5a58d351e866dc5c54d658b92a5aaba6fc0d1d) (k 6 15 0x1174bd1d1fe486060b33052296a8f17575090bf5994adf17a6dc3d03a8aec58d47a7aba17e46996914b48dd1e2e97a4e45cdb2a48bd961e7fb3c21cbf2562e93a1e7fa06d9)))))))
(br 131 (k 6 15 0x84a742acffad997a912a2129d3889d3ff531f23e84a438d23e82a3a326436551c1212553b39324e2b8953aca3aa2c2d510a990aa284e444167284a849ca3ad9) (br 137 (k 8 13 0x9cad2b8ab284a74b4ab28e93254d94415359cad288a138d2228eb648e93947521206de23b212f4db5591f42d472b365182bad44d99b9393652d485ffa92b256742c68acb3cc9b2a164b509a89516ce442cc974fccf9c9924e55942484a428eb3c8ec2d474e85992e9f99e9906245d6990a0a6919ec9b288fce521565091059ca5a90a129dc693514ecaabb11565096c9c49aaba45d5d4b62245cdf57642aca1289) (br 149 (k 6 11 0x8496690a0739242539094fcc13891252d2f32d0550c7c88a1281a428fd4490889a8d1c7fa064a946d916a6c89b92a65ce4c6c24d954482a8566485130b) (br 161 (k 6 13 0x4bd0548481a0a97a425f13a18742a89b2952de4be8a7fa9c85a0689156a2aa67fe8c4fede7fea45fa0aa124250b2c36559889174b527286728488bce52f4b6a240e4337) (k 7 15 0x87b6d3b34d0327282a2281a4284d4490a5e8e90354c5156c5f8bd1c2b2a5c5db6a9a76938db4ed477fb3c594a19c92d446a2aca130b364485452f55385a768198d3652a40d4e22e7fd2d0f4ec8b97a90c2c90aea82c0ce2a892125f3b12d5999e9097b0b20b03d488ed2d3b42c90aa6a2c0d124bd052fd431f))))))
(br 200
(br 131
(br 164 (k 8 15 0xab44cff087ade979ff134ac9dc9c87c6e6a9d0baaca9da0a5e8bc848ba5e46d179a94a8e890a748123c59682a5c6d6a4686f15e61ad5098785aa13271231b43ca3558935f88dcd51d4be0acf06197e679442dcbd2fc52a12d61e4d4a52d575648c925ea12d5576983a93a678a94a8872856b7514a3aa436547683292764cd274be42a285a93b215968234c21eeab2a3b419492f82c2c4ea36a2855e8287dd451a9495516525d612d9) (k 6 15 0x1595c4a99fe8bc25510992273254a13215141fe97c850547490d0592c49324d545ac89d5155284b3c196c92264254ab30b2127fa5ed9))
(br 137
(br 164
(br 108
(k 5 8 0x5f58950459a947fd541beb32f503aa89faf50345d0b1d282aa90b09)
(br 133 (k 6 10 0xb356c2ac9d5992e1dd1167982b52ca1332d475094eaa6752a65d65aa0a22a5186a0a1269ac6ab9bf05) (br 153 (k 6 11 0x11b45cbaaaaff282a5cec3fd1b5d4a5978b569485296828bcb4baa5f0924e5597756ccf7f9a159c97d6e373509fd966f11) (br 103 (br 178 (k 5 8 0x559fe6716a61ad6a0a0b1b186aea824326a8ea429d) (br 168 (k 3 5 0x16b5750948517) (br 193 (k 3 4 0x4d55529505) (br 198 (k 4 7 0x8bcd57d2125aa837557490a5a84d54a5) (k 6 15 0x6955d20a528b5a1282b0f372baa0c6c8f204adbfcebb536a5bcab539227feac43d3f8d9567fe5c575096956a829179a9354b6aba12d64d682848a7244ffd5975e6882c274235b355f5055d72e9d))))) (k 7 13 0x15d42484d4c9abfd1b25e6f8a984a74aaa0a52aea84a6b5114bada0a25e6a25d6a6094ba12367fe5caa88ad286fa2f5b5a66a25d0a25d6a2ad4b8d23a90a769aa4ea8e0c4d6d26090945d5daddbc908b25754145eb765)))))
(k 7 15 0x242a5da589564a92830908990a825be12485414253a193215674224288a82a94271a40f06445835fb3c909524d5172050544571475414859f650b5cd521b4b1240d9284d44d1a6a2827fa2f214d59254b121ff35506b245e133309d3fd536856652d27ad854d5290cb53b4459f0b151505115ea06ae952d9))
(br 161 (k 7 13 0x1774fe93332aad915740d6660c2cbba7f2915133d6534d338ba4e4ccd9819fe45e1620b0b40d272771b21699a6ab2aa2c126685a5e87a4e2462e7fb3c58d4b266df8b9114d60642d2d7fddc416ca99aa240e533f5a69337) (br 164 (br 149 (k 7 15 0x1452ad033fc43d03bb8d36086fa3d452ac5fa1f1b2421670982bfd03adaec87a067f94124f3599a747f90f99a9c1bf1d425212130f40d77511fe8b881d2d0f4fe8a45cff40d114854a43d2a475bd5dc8dcfd8d5a91b9aca452d418ba1e17e51a5f173fd03a291d42aaa4a94ad925e5fab64ea0a5949541742369654143aaca82d6d122a5032aaa2aca5152d40e0ab3bb95b5dd055285ab6d212fd830b) (br 133 (k 6 12 0x5156512a6865e5fd114393aa997e529035060b93327af1a15fe528e93a43e0a47555a9a23770bf999b62ecaf1fd664ccbbacc364e955a988dace0acf) (br 148 (k 5 15 0x2d681ac6bfaa7774fccf8ba4e4fccf36e1f754748ba3a87a769fa065a99f652ee7fa0693a2335) (k 6 15 0x4e969b9b26b18b19ecab24541b2b071b49c58e369daa70f3fc45d0f5563a96b65030425774b8ba0a9784d577179da064b5094d49d8d9b35117751565504818b8bba131790a4e8d9217f9655162333)))) (k 7 13 0x1416255921ea942490a1ec4ab245e133325a99a4264a13510bb52d0f6daa65467625b1799933939337fb3cd92b288a130b121b4b72c4952849094fe666c90931a41612b3243a1312ccb72414bb84a2490dde172b)))))
(br 206
(br 164
(br 131
(br 148 (k 6 12 0x14643b1e6fc3c8d34c13adb28d2f2fca587afa69a8446d275f5519a94abab24d6982908a9947815dd274eeea24e7faee9ddd54a21f5721d2b41) (br 108 (k 4 8 0xafd15551a625565aace4c943d4128b1d) (br 133 (k 5 8 0xa2933576ab3913345d5daac846349d2d56590d044bd416992e4e55e6fa3705) (k 8 15 0x1fe4d5214bede751925fa0a55a24afa825055687a0a9d0ea559052ad122ad054ee0c53e6aa0a1290e346490543d3a489032cc875c56a475216095f6522e6fa9e565552ae6fa1e8dc166a2fcab8ea122774b9ca4234c9730caf33e5f1f2364be3e90d4437a0a5f956af9032acff46e3f4717a5557e4b91a508a3a7697aa69d2ad1b5a890a74936984b9429d2acff13b1b0b54ec268212ba989d61aee67cd53b4be1f33))))
(br 149
(br 96
(k 6 14 0x2ed0b0c97f92d8bd2c9aaca5af2428b295051d295352d697ad26aa0a3a4ea5285a5a4690b6496adb1b645d1b47d0b5f96b830c9aaa6a42d6b130c9aa97e9692a42d6b21)
(br 89
(br 180 (k 5 11 0x46d033fc17f4552c9d8ba068d890a5ebb324a97fc7c42449485764993b5112fa2aaa5292ad9) (k 8 15 0x4ead545226a0d94999be8fa0755414979b6a0939af8ab54d453fc7fc86aa4865a24c891b69d42e0b5b0819febbad8ff8f9b28595f94f2c2d4a5514825152a9089d2250b82ef45a97d5555d6345f59389a5f99282bee248fa17712084ead4a551535d688d4dcd32d52a2544ead64224c891469d42e0baf12fa29554a94ab292d9aa0ba10a55f96a558ff40c5a94a9ac4cdb28aabcbc99a5281d2c822953551481d2f5a234ab2d52a5052d324ab254b59088ba071f2724257681c2e0b77))
(br 82 (k 6 12 0xa14b428d168190228db6412668f9b2daaa2325516066a88a83ad28246a54d0913051b247e22a0a5a11fa2a5abb51e0b69) (br 54 (k 4 8 0x15f5f569296b4b0697d15a525535) (br 187 (k 7 14 0x97a4281c7d4710f3fd035d903858bd40c956ca522fa3aa4355254a2d95352cb054484e956bb42cd94a497a4282a246a515293fdab2531154ca321834aec9d4a50b36482a066d9fe859634b62e8928881aecd942d292aa4a945b2a6a82a24bf5b) (br 173 (br 47 (k 5 12 0xaf1b65ea06bb12ad942d292966daca97a6a34cc9428ead6a4234cb74a90945d4742e0a89) (br 40 (k 5 9 0xb2558d2bb2750b4a428d165ea06d911d42a5a4a8b5ca52da2a6a282bb42e0a89) (br 33 (k 5 9 0x5ea06bb16b0b1465ea064ab652914b36d2f20935d692d34e4232cd34a8bb28cd342cbf3260a89) (k 7 15 0xaf0991651618cff6d9025ea06bb17a8192ad92070b4a460d171dca95f9173fe963fd0b6d8d397935d6896a164234d354a840a42819b6bb1a74742e0a8912d1fed09f4bf32d76498ab3fd4e40c956c8af44d0385a5214b87a069320a9a9f46496382c5c81a42a5cb51227081274ab5da16255b29494b4bcdb4848492251c151235)))) (k 4 7 0x1554850320a4ad1c659fe879be81c7cb292ad9)))))))
(br 137
(br 95
(k 7 13 0x1826fa4c6d94a60a6a369378b87346cff598ff30552bb0a92ec97a4edb2828fc84b38d83a8f7a126b51236a8d966e2eca936d1e15275595fe55b3c479417f9570b1668b9174d51d3a9350ab59d5569304aa4292ad9)
(br 203
(br 127 (k 4 6 0x12d3a92b754d467a3f05) (br 141 (k 5 9 0x93b3d8319f65544156cfa0a0a69d1cb5a131f36533) (k 7 15 0xad96a5db5693a5c4bda45a9a682acc52d0f5aa0a4b917504a364b3c36d6a8799269b0496a828789782975594854153564921699438b11f33d664f8aeaed336d935294b35eaac2137d6376a256ea52d4143e6a506ca214a0cd55673135a5abe509a68290555a049aa96b294b595051be972853a2b9025055753)))
(br 230 (br 130 (k 4 6 0x1b66142c60571968adadf2dbaafa9d) (br 78 (k 5 12 0x2b6a096660b42c9c8539be8859ff593ad5446d5322eadd65d16e5413ab5b75) (br 210 (k 4 8 0x305935a5212ea4a94a59982c9ad2d9) (br 186 (k 4 10 0xd950499a8e8fab64095b6ccd50948551) (br 90 (k 4 6 0x15ba8df49ba42309533ad54a993555a378d) (k 6 15 0x18d364beae2a89592071b351febea82888a9a378d685515c57d9a902e4b5a7512e36b262a4d967ad2852fa40a5440b32beaa2a5)))))) (br 96 (k 5 11 0x9baa2c68b55f5095053b4e9b2255ff552942fb173fd7196a1375) (k 8 15 0x1568d9febb544d942cb2b1a4e8a0b24bb2f6b656535254b559505d08ab4dd1bc9a5c3fd7645db2858ab5f5373fd1b2745aaca82e849ba37934b97c425762d4bb4b9b36919296ad26d13a3fd3746d761d58d1a65aa0a9d8f89d634576aa82a67a185aa24dd1b2af262d66fb0e84a0b1f546d2255b2b32cabe97596a825066a88a0aa517640c5b87896a129aa748113a96a12a8cdc9ac6d6a2a24eb6c9f42521236b3365564251a295352654115b9adaca5a0693c5d9237a9d5960acf)))))
(br 143 (br 95 (k 5 12 0x15b69bfd2946c94a367fc2c122b31b53545ca97f84994837d663ba368d266a924ce6bb30cab) (k 8 15 0x445292128e92d94d2c34e2e84a672f17daa8752acb5bac8442517449095a5bd4d53ab2c146f90b8787fcb5394ec5ab5b1d4a69656569555832d5a54d5754a8b7aa6999ff55294b4d1496a53754d65e5552d696422ebc9244909847510959896c0d17426ee67a760bcd2662770557c69a5a6489d46e0b935988ba1eb5a677752909297176794b2552160855a37055d51d1feb5a372f4e527b4e5c2d69696aea52d77ac8c943975908d34aa1e45c81a1e8d8ae7fcb48da228ecec0a29d226069dcd60b4f)) (br 180 (k 5 9 0x45d2743cff3650316354e2e6fa5e7f911366074725e14ba7d957d5564284a5b51) (k 8 15 0x14b5762e88c2cdf3653349ca8a671b40c8bca44850943ca5ba96aa2aaa4d48496abf222b294a84ea742c105492b29859be25ebd2a4db878b3a169aca5114154f253218182cc52bfaa70b16aa2ccc5992a9aca494a94296664d58994cb494b7e2f7729eaea829991d4bd2d4448dccd534a61642e4e12d51cdf0514659ad48da96c928ebf8b9174450942dfe2168da969797ea905296c5c4a54199ac64a6a65fb6e1ecf))))))
(br 80
(k 6 14 0x27284a8e999b2a1d6c88a12a39b3772a26cda4b4dfc24c9d1d5662a5b242547366eeb48bd4bc4c2747589a166cc1d7515b9aae305)
(br 56 (br 149 (k 5 8 0x36484992424c9449b35b2067f8c9426164257642666255b2b3212649b2c1) (k 7 15 0x45c9d2730349d0f2728ea133322e84a7688a3a97a4e87b3cd92bb0b2229cae25e896aa6a3c2c60a126fcce429a89ca0b2181c7c4d5febeaa6a28cf64cb7a1f699bd3caea6a9091722e25dbf21182bbcd5038fd0c33c971354eaca828e44e9267223eb325ceab32cfac87528f6925c308e63f9224baeacf17d909029aa75326489d8484acd4bd40db313)) (br 68 (br 131 (k 5 8 0x10308590a6a82a135b16990a6aa2a3a84a544cd2b2a56990a12cb) (br 149 (k 5 10 0x169425411414755184a22b4a540941484903476d321) (k 7 15 0x8ea1299c5d2d267212773540c414c934d338b93b4ce3e93899b6cd3879118192d446164252110234d2a5497a84d6d9322e93a1e819b6c11b685b3caea1369dd93322e99b6d0b5fcdc514ff6594553947364cf4cd0b9bd3c81a6a121aca135b21e7f9b6c1242cf242ace84a0ddc84a5ab2da66f43))) (br 212 (br 131 (k 5 9 0x485352a6fa9d13aab242ff16f4eb32276fa7f9b2950cf42d1f55ade7f9b2cb) (k 7 15 0x1a1304575219ca8e99dbc5de6a90afaab28e85a663aaca6cbfc21e81a76b61829d33e8e2751d99a161834727689a4e7fb3d3342cea4b5215d6a2153392f53547505b293540db3372ca4cd0b67b26b4d3cae9214d5561a539684c1be92d7f95b19f474cd0b2d35126a82d94d99bd0c2f66ebe9fe2fa9d1d58d546424e51d8193716567bfe6b1f)) (k 7 13 0xa92f44e9ff214d50331a8493a3a9b29528aa72ca6c8bd506a654f325050543cb534d3a40965274d95589d594d9686fa2d29d2d275594d97fc4c2753284992859b26098d59469a74753651359cac4d5091529544d3a26a9dc6840a76ca3a9b307))))))
(br 212
(br 131
(br 164 (br 148 (k 5 7 0x2d4a5255352eab2a6ad316a2d66b0f1816259ec6891186cb41) (br 127 (k 4 6 0x12146c9aa0b1f19282b3c5557590c2cd9) (br 141 (k 5 12 0x43c596824869614ab2d054b558855fa1e82b3d1f20abac2cd9) (br 85 (k 4 5 0x4851f5445993e5ec2c9392287946cf) (k 6 15 0x12736482a72b4ab240d274cd41b2909c6aea47487ccc43d2799cd50947c4256a69aeb2124305be8b55545a90ad692aaac7541485055d48fcd509d3890a6a8fad4daaea2d63a9ab24a1417329d))))) (k 6 12 0x24f0b51cd90a99ca124fe8211f1491265b250534e426853947e6a9d12f9aa4213b271b6a343d9e85a3eab2166ca5e8ba3eff))
(br 143
(br 164 (br 130 (k 6 13 0x121426fad2899baa6a19f174844ca1240aced24ed2f16681c75a55d77a9d16bbaa6a8eaaa5d555ac8df42499beb1289137beaaa9ae844deea8eaaa96d4450d8b5f52f4de3b65) (br 154 (k 5 9 0x2d2ad95637d6b9ba3629c9746d337fc4c99a36bf2372f) (br 82 (k 5 7 0x9c99294d9443ca194ad375175685fe8d8df949572d) (k 7 15 0x2fab34fd212f50313e90aac9ba42bea7440d4746d2942cbbbfe5ab4a122525fcb64252d3b4cd0b40c85a3a84a42bea741499250a0484bfeaa7513a55a2246d594a51d3ad942cd374ed0b2ad1b0b7baca6962ed0323aaca5a84a74ab46e262ae94df57569555908d0983295fad4bea3a207370c35eaacffaa939446ca85)))) (k 6 11 0x1214753508ec5d5223b175ea6a818bbc5d094ccdf4be43372425eae29fa076f2425f50f9aaac4ce42819034ce6aff))
(br 161
(br 155 (k 7 14 0x28e85a537d47488a8294a5e8e91d4a67e45d2f4748ece742b4d952d1173fd2742e5296a13752caaca3a968cf42cdfbec1467897da577a3a53352068790fad8df45cffa38a32ed4151ca5c5d2722f0f3fd9e49d2d2831d9991d445273fd036c9492f57756d1740e1755) (br 141 (k 4 8 0x19ec328eaba4f41575094ccd9) (br 127 (k 3 5 0x88ccd2f4b50b) (br 183 (k 5 9 0x13b4bd2717a6daac5ac84819949fa065d6427324e52e428112f4cd27a4ad24fe7284a429d) (k 7 15 0x26696a4f49605715a4b4d05592aa968695aa6b2126a90a7e24cd92ed0b2426da7499927a39b285df487a5e93f4497a1e9ff0e9236c93c85354ff6a26abd59cdb26b21d39054d46da7e5999edeb26b4d5732ab26a9cb02b8a4eb4ab234e422ec51976cf42d56811b667a8e6ca161b6bb33cd942d568f)))))
(br 164
(br 155
(br 180 (k 5 9 0x12d554a7a82879fe8b8df475034e5b36516344cd33663650565366074712f9aaea9691753ecb51) (br 159 (k 5 11 0xbaacb1349d0f3fd1b2d6a0aca59623335448eb644cccb36e2e93a1e595274460729) (br 201 (k 5 14 0x88a42999be93a1e81d55ad2aba5295054b451d0b96881c5d2f49d0b43e524860a51e1375) (k 8 15 0x555652948b9fe272c4dbd5151d65898af49d1bc1884dd4a8d5494d96664b575596c64b4afaae8490aaadf4a54153523a9ad97422768d9feb344c42a12a5cccb2d8caa94a82a6ab2e879651d51594aaaca96cccbad8caaacba1deb3cae86794b17227114bc52ed6bfa5f29504a5c76ca9690b1a665a169da07292525e9b70f2b2b3a1697c4c81a5e7f95989c8509ba94719e88c2d65aa92d51c87b3c5d95e87a070b8295151c88ca66b77))))
(br 141 (k 5 10 0x13559682a5a1e96a0acf1475aaeab2a6a82aec99a12d9) (br 127 (k 5 9 0x2668bce5414157514199a5f3503add5554d66685cb44b7129c939aaaeb21) (br 85 (k 7 13 0x5ac47a4d592fd2d2ca4feea88a72abad77d1274bf3643d265fa5bd109399897b6d215d884af4b36ca17c316b64f36415262ed7e4d65bb51759093e4cdb625f5b2957a59e9c224bf24e66678aea66db2f57649e166ce648ea2236cb35a94b4a9112d74abaaca52a0b6f) (br 64 (k 4 7 0x1274849ca3a4e6ca4be0a34eea4e66a9d) (k 7 15 0xb5adacaa392e60aec82992cf1b669c2cd91174752142539416aac6b5a25e82cb5adba92f49d33b290b21f3525b2126685a8f3923b6b34abad5efa475274cd8d5d48ea0b2d485092d6abab37dc5a74414c98ba126f893a73175ad334850926a90a0a9c9a55d6aeb5df53a73))))))
(br 167 (k 4 6 0xd922eb5d1ccf4ccaea070b) (br 155 (k 7 15 0x45d2743ca0c0c90d4481dbc9ad94283218196956c5f8bd1c26b2d60c475529ad954789a4e4d55145e1e7f92d12d445b7173fd27ad91d50676cf27296a424852743d095963b3326a9f9fe81b6481a2e40d114b51dbb9175759f0b) (k 7 14 0x48436e7e85a9645d219c9394745aa73214e88baba9fce51d485036f06ca566a3655d24ccf42d6651d336d8c5b64bb42d7a685595a539908a3a5f352f521d38bd2cd216f53f64d69cc8db2f49cd7521b7aac19edece4c19990b968a0b25694e642ff)))))))
(br 164
(br 131
(br 148 (k 7 15 0x42c30abaab96a46942d30b523ea54d6bec909aa5654ad52a2a52b5f8a9ac8c3324a129eb56da5f0f17d678ea49d7716349d2a278a56d97ebbd5c5fa1e2d702cf9febba1d3b286ea8e8871d4b52fa39286cb41) (br 108 (k 5 9 0x5150f55461d5daa92a52927a2ce4aad045553a8da8b1d) (br 133 (k 6 11 0x4ec4cd2f698d2ccd43a585f9ffbf21d57aac8434b8d5946990e5aaca9d90d05451a6d292a52a96a28a5df5892f42fe2f65aace414b8ec5d4f9ca368fa76979175065705) (br 143 (k 7 14 0x4d50548509069c5cdf30e0a5fd149aa3a32cc382a5f6f1a69aa1e5aa0a414b540924658a2c15212fd472dd2f69986572964b9925091d8793582959485054bede2846193305a2a746f8b327d214e9094999eab2562b6a5b4cc999bfc30cd32d54f82a9690a131b) (br 103 (k 7 15 0xa92bc8b91e8d80a0a9ad2a4af42cd493a5e45e6a752945998652ea6274922b927425214091e283212434b8dad48da827fa8a84a346496aa99094bd02a28a936e370f0af9ca5f05236999866d96649afc5a9229d95b938b599a1e24e9f36d46ab) (k 7 15 0x1453fc8b9a69794b95a4e8d88da57354be1ea2854945d93068221f55516122d54b2a67fa5f55596429d044efab2a8aa891b34f0234d0fbaab24acd53a1a69d909d47fa262364aa42d343d3a7f24e21e6998264cd53a2764289))))))
(br 137
(br 95
(br 85 (k 4 5 0xcf27e5e966d926a295b6bb) (br 127 (k 5 8 0x2b68b8a399aecb5c7c998a6379328bb3caea830b0a92f5179aa5ad9) (br 155 (br 209 (k 6 15 0x33cbb0915dd831ed41679a12d5822ecd9b48bbc98cf4ce7e730db2cc9367a3e6c8b467a8e8fa666c9250b1768f) (k 7 13 0x8da7f6554547223330bd9a92ad942c4feca4a90b82a6a4d47cba9b29af345955167a8e9988dcd4955d5b28f93349e17b5266859b24acdb16654aed0bda8cf3651f42c5a2cacf365474cd0b1d8b33053f5a49242d1f55)) (k 6 11 0x504df12e3061636c6ddbd9e6ca3c27c1ed6a60b6c27e6a90a1e54a8c5a946b3678b354c7b16690b3c18341a3aa299b6d7619f3559485255b31b))))
(br 149
(br 133 (k 4 7 0x1a6aba6693acd5b16ac1) (k 7 15 0x1ff3f56c5ab04a5157b496a1813d9676f294ab25ea3c6d5315687bfeb660aec6094a26b6956cc15dd448b9fe595173fe8e88a6b3308ba949d4fd1d2cc75506ca2069c953692cc64ae35b3066a22c772a4bd2a655accc1aa92ad9))
(br 203
(br 127 (k 4 6 0x1394b4952d24fd6996dd487cd467a3f05) (br 169 (k 5 9 0x5f4bea3655b4b2d0415665aafa82a5cd455d394eefa47d596066b052d282a9765) (br 141 (k 5 9 0x56c4b65e2a55b87a4ecf055d059e829a74718697ad684c7c96ccc9aa5a99a12d9) (br 183 (br 64 (k 5 9 0x2eca316a84a3a4292a43cc99a91d4253582aea9d) (br 57 (k 3 5 0x2aec943cd326aab) (br 43 (k 3 6 0xa30d38b9be99a129d) (k 7 15 0x2f4db31aac854905ad5666a324a14292a4d521b28bba1f35486ea25ecf27f1f42e0a9d13e16a69c5cdf61d094cd0b4e87c6d92140cb336ca94e8b46c97619269c5cdf5ad0921e93ccd3a3b1666d93e4d4855d467c153a49)))) (k 8 15 0x116265b659ad4856949512a69a3e42e5b7525aa0841648db879433510b96a12a3a72476769ac144cc67a3e99cfd3e2d4d325d27598cf2ed336d9355eaac2cd6ad290f9a90a26b1f51d5b33d0b82882acca3a66db26abd5592427d2136d92878db509a61b28b43cd32eca35595c265090ee695ab4a2172dba91f57d0f9a90a4a86dad4955d493a6735559cc4d57555e96af94287939699358289f2ccdb2f55681)))))
(br 185
(br 103 (k 6 13 0x1552162566e5da5c7f92e46c3c4093a13a972dca76d91b81a1636c7740d7627586b504fad4cb51977050ee40a2e3fe06858f62052625cc12d5b6c909728d3e5d8969023baedb6ab) (k 7 15 0x2ac2d4d3609759fa743fc84a23339f864a0b3f448f6528ffb489d23cff60ab6a8a9c34d2d5d5354147fa06971b6b62135b3d92140d4a4d48b1b5032a6d234d82bb06992f5b294c14fd7a3fe064d497548bd3052ad90ab414d32d4c3ad94a5d5830b))
(br 209
(br 130 (k 5 9 0x23e49b06b32950b51c42da15465aa0a6a97b3ca8a8f3f) (br 154 (k 5 10 0x544d9baa22b5a5e4bf42cf11d8f8cf2ee8ea891d3fdb56cda45f5c9ccab2b8aeb77) (br 82 (k 2 2 0x4b511) (br 186 (k 4 9 0x4bcb5133625411a70b3a97a1d56b2d16b21) (br 210 (k 4 6 0x13f5a5594844eb1ab52aa95) (br 150 (k 4 6 0x565893a9595e9716263b55) (k 5 15 0x26e69abf7d1d50f4758d05be9687cdd3f8ea5eaca4ea0a6684897ddd3f5a67264d694e64355)))))))
(br 179 (k 6 14 0x4e5096350f474bea3aa0ab29090b88a13551533feab2d28e5a66e7fade426b29091d485095a89d4ae94a509d6254196a437523ad2aea97a3642d5196c14d08dfc6b065396f6caa2a3a6735) (br 224 (k 5 8 0x5d51d282becd5052eeb58d927475445fe415354e6de6358347d0b51ea755) (br 173 (k 7 12 0x6958126ad6ababee849aade506a6555c54d5757fa378d2375111d8d9fed9139aa97d82882cb6ea9d1275d99e8591d4b5055d53a627325d5054d45ea426ddbd9955885425774d54722f1f42ea6415355d5fe43ca0cb637b51beae91d242b5a0abadf53a49d3517a909b76f55899a2ea0d557d5d535485fe4bd4147636282972ad0f42ea7c7) (k 7 15 0x49d354e52f2fa22a3a82a3e635a1d3b32b4a7459a7eb49095ad338faac8891f222a5a4f0b365335995123a9d23a9acb4c9c259e2d684c7d83365514cd82545339f91db4cdc4b59e235829fad2ff16b37d098fb0649cdf85a8f53216a5890a7293df5995a53a4fd695588fb06b79b285a66b31764ba1e93a66cf266c14fd699b8a3ddd3f5a5fe60d0b51ea7c7)))))))))
(br 143
(br 95 (br 85 (k 3 4 0x18699b7cbb) (k 6 15 0xdf4cc698a52d4932905785c6c1829fc5cb5425a66191799ade45e5234e6e87a367314b2675b69a3695a162d68d892b34d5211b484a42499cd1726a42aa576ff)) (br 149 (k 7 12 0xd357d1b1538ba524b5fe45d1b3fd099791d4a4b543d2b4b2ca429564a96aa58ffaa8d3c6a5b211034e9225956a14b8ba367fa07696251213a7f8e6a5c5d4f1a75b598bb244c4a248dabd4a1478ea8a8dc0e7f05) (br 167 (k 6 15 0x5d5352542fb2d81a6a9da17054852f13582a5aafa1f5313f52d0b8292a97d14999538595c85c6c43eca9694b43e8a9aca42cabab4ccfa596996a0aff) (br 203 (k 7 13 0x11713cdfc999e4753b9fad34b11b969a637ccfa590b34d57af8d35ad1bb4cbc2fb55594a569955295922069d4a51b5ac84474515f5696995513a85b4d6a95296acc3c97a769fb0e848b333ca5a773f5a53a45d6961d092d29d4fede34cc34ed0b2b84bddca533c57a9a362cd3f27d5633dff05) (br 218 (k 5 8 0xaf933aacbcbe909ba98996a6a212b340d3f4d6ab0520ad2b1a96aab21) (k 8 15 0x515094e488d657527e9ac1488a73212672f0cf5dd3fac9095ad33a597742d17979556964245c37d66d09634492e52e4c4ed638ba12b5ddc69a1e81a373f82dfc4cd17a58d323b0f4a93537d1797a421ff870c0ab3a596a6b6b424a2aa67fc5e0a2aaafa1e9560c8bd2c7fa2e6fcbd212d66fa1254e2f05e3896d658352c7fa372f4844fd2d4ea6a62743054a7835b21645d3b3fd59103c0d14a2b1ba516b2dd59aaad4a505bad65284dd69652d372d5a54d484dd50f4a8df45d3b1bf0b30d1b9784fefa5ed55a59093f46c54503534dc81a7e9ba36730b36fa1eab3fc54c775992dad92f6791b9fa760ba3))))))
(br 149 (br 130 (k 6 11 0x45c43d16819b652d1b4b5638b97d5de8e2b68b2b71730cda45d1b40d66684beb128952aec4497b22cbdaed035994b0b) (br 144 (k 5 7 0x4a4b516aa08b5968b35deab0b1924aaaa9697eff2531b) (k 8 15 0x22e889fe8db245da36b52ac9a92645cff43db21828b2a4b35d8b33061621ed94a46094a59aec9cc2f5abf35a45d3ba894ea390f4fe5288a3a445fe32693acca515e93d6e1651d3f4a63642d3349d114753f3fd1bc1b6c7f91b2b6a2abb09475b221ed94e94e2ed0f46ea221e8db136551652a38a8d9545556172f21e7f9456051d6252d26b8d575556c90343d39b28bba8989312598c960d148197d6862ea5254c6b12b52b7359484d52dbb9beadc5cff40d27426674b))) (br 95 (k 7 14 0x11736cbb99e96a822ecdb4fe5236e4245e12889573311199a526c894b6d432cd0967ad2ff49c36d1760d5167a8e59547506661465d967176cc6c5296a45d1d445293fcabbb8bb22293accab678b320b1b2af270b) (br 167 (k 6 14 0x8dd1d334a454e2e484d945d1181ddc94cfc237754be8e6cda45d57364d5158d652c6c9d1e36a9a669393b7fb3c99aa6595055d6ef0b) (br 185 (br 180 (k 3 5 0x43cff12ad954547) (k 7 15 0x10b4ccbb1a141616a8a671b49cdf40c40eead294aa29654d742c122e938aedbd33546368792d5945662e84c148bcd742cf13361d4b58db56b6caa2a5a59545ae890a9765415454d6fa47521c0945c4ddcb296550666a897594945255b33f)) (k 8 14 0xd93fc67d1d3342c93a068d97569555514aaa6ba1609174bc99a970b49cff6791721e85a6b294451dbb8ff9f84e9b24bd1ccf546d36709cdf51d6956a9692745d2146d09ba9335468a4fe0a46e6a365273fc8ba4f332074713367b42bbc2eabaf12f46c9d2ae1694a664a53326ba1609752eb1749c94a670f3fc9996655c2cc3b4ac7b0263d87baef48ba4e87e4d9e2aaacb13174bc87a6b292b3111a697a1f1dbb90346e7e2074722e90a3751b4e8c46db68b8a9c5d0346ea245d0f49cff40db25ad1b505119991737d534bd333fd035de8e57446d4b59aa699b3cbee8577294c185842eee9fdd6537f))))))))
(br 80
(br 130 (k 3 4 0x4d51f42d71) (br 186 (k 2 2 0x4252d) (br 32 (br 155 (k 4 7 0x15d12eb4a1244aa46ccd4bd) (k 6 15 0x2067faed0b3646c8a43b2166cc1c4465e2f57f1f04b8ff39264895450947c59b666a366bab89415497b13)) (br 150 (k 0 0 0x0) (k 5 15 0x11fccad4852a6ca4691f4fca9be9b2366bb390b34eab69f926aea13511074fd5284d04a8c4571)))))
(br 56
(br 131 (k 6 14 0x594ab2242ad9e8119eff51455a1e8484a8cb9aa433922487d650999a745fed26589244889ac992a2a3a27672636131f06127672a285ece682b891245cdbac9928ec2c9ca3ad9) (br 149 (k 6 15 0x24369424c912ad9095206d25a61223f6966642a0a242ee4dc2d3347e7217739dc91263482a7489849921ff1fb4939445b2b31b28fa673f13347e12649b2c1) (k 8 15 0x8baeccf22e8ecccd949c999b30f27248511a3a666cc0cae97b0b0bb2f6a64869665a769a89fa72d356c90a73334ee2e272d34cc8ecedbe4d61e2f467c5e162d24e89244a7321366071f2228493f9ca0616a5fd4d6f2ae425645ea0aaece4b2a4f41207211766da16bf9bd0cb484489264cd505446b2594409d4aca2447d16b3da4491a642326821fe2bc7d0b4ccb193f30b3e728490b57c699465daac9ca2290a071a25a44c856926a82a8244893591995a92a8291f4ce6a5a4991253590ce490a5a9ac253a4d55d0cb3066a84a2295272bd40db313)))
(br 68 (br 131 (k 6 9 0x42cdb40c5a6429aa0a84d6c9aa3a5a64284a549aad2ac899d64a95a64284b2c90a1250551625099991d859b313) (br 143 (k 6 11 0x4fc81d443feb2c08ffb4cd49a84a19689af53f26735accb44a97a9ac748ba9eacc44a89530920a37d0bac93345d4f37d925485fc5cdf53ed25461321) (br 149 (k 6 9 0x5a42ecd381c85091775123a9aad2096228492ad923a9aa1244d0390ccc486b62fb415458184aef0b) (k 8 15 0x1211179aa5e213352a5214e9036f1355753e575664fd5d5e9336d941575095a6424d4acc86faab19ea093ab292fa3941425b285d4c96888d64acb256990bfcb491749d03ad903b7aca44d0337717a38c91923f92f1349d0f3fd9e4bd273fd036c88bc8509476661a6952a55d2f61636d3334c54aecd942d7f371b2a399e99a174f2424853f55921b78d95954742ea61b285976ab5f9fe485112429ad6490da48ba170917685afe6f43)))) (br 149 (k 6 12 0x13b1f24299a4d4727224a1254982bb1663dc2cd920e6c976608f63b0c15d9b285c4c6ca7e60e8c6c8d93d982a7) (br 131 (k 5 9 0x75274858ecc693a54cffb2d6cd927254ab24ca12424c13a9b29513b678bd859b313) (k 7 15 0x2f5172429cccd3b2430b24303132849526ca5485a06a719e5da166c8cf51d1f42d65366a64084bb25414145b43cb534d3a2cd2136cbd559115c559426fa4e5592424097ac9264d97fc4caca229c854a74ab9092f414bec845218509274753652a3fd4e5c56943c3649e2ad3b43cf65ea835327296ae288a82ff2b2b8a237d89d0cc69b23fd4f4f))))))))))))))
  · exact (br 137
(br 95
(br 109
(br 80
(br 133
(br 127 (k 5 8 0x53aed6f116526669724a98a5ac72e25e92ac7845a5d6367cc75be92d3) (k 7 15 0x29e9fb7c8745c9588f50ec6c397f12e8f263439f9314fede325234adbe2b615dacadaa6b594c499165db7e4e0979ca92a6a8296913550ea5a94b3112e4f91e31955d3cf4a8a5aaea4f25978a3a86a556c8ea2496a3b3f8bb1c3648969a4e5d85d94c9b25a69b0f6b0b65dd0c4b94ec39372f638c3adebb1e53f0a653b4cae0f2991bd1f37))
(br 108
(br 74 (k 7 11 0x4fd232cd311865891a23c961647b2b2629185756c431fc96263351748d1ec3c1bcc3b084ba3d1b9293fa48a9d551b13f5266b0f51d233fe6210d3f34e72751663fd1b3d986559391868dc156d524ea91) (br 70 (k 6 9 0x1372ac7fa367b27a5115218da496b3a4fd751567a6d15236a242a6aa18f0520aa0995759ec8c548ea368ab31) (br 66 (k 7 15 0xdf116218f284a5c7fa4e8d9ec8ea4e4b8f793155584639568dc96fe4e561a99394964ea4cfc9ca8284821231a253f25ef265074ad9ab2ab68448f7352a5493fd09476ab69064b1d372ae6a8490982a3a5689ab1cab2a64b23) (k 6 14 0x149426ca8e8ba650c348a1e5d9928ec1464ac28dc9428296a3b6532b2a4c45fd2754ec29ea9298932650f64792eaaa62448d66a23cab46e4aad05b5d90e2652e548314c52518f5d18e8daa4fa75))))
(br 83
(br 85 (k 4 6 0x1fc44a46851e44692a42a2c91) (br 127 (k 4 6 0x28e2599248a5c2a4f6458a6bb) (k 7 15 0x98a7adf12ed32c414c7b9eaec4b8855dd445dd1c4697a548a9429334c454cf4ca4923a4293e22c5308b4296b515d85f16a38ad65485c2b0c6458e32f0bb4b93e49916448fc38a624914c1f52e3ca6427cb65d91685a384c8a67f25c4aa2c4913eb52a67ac7)))
(br 88
(br 132 (k 3 5 0x4f976c724a87c6cab) (br 180 (k 6 11 0x9eaaab0a635d6646d2a2c586f96b51aa9615695198834dcc999e842d8539c09375853996cd41d4d295) (br 68 (k 4 7 0x24a6d164c0acb352f42a298de4bd6066b99) (br 76 (k 5 10 0x5453d4b412ec723cabaace56d2b43ca72125632cea32516a2d52a2f35151da91e53d9aa5b31) (br 156 (k 6 15 0x25ac723cff2625b891a7edf58d315358e2ed4d4789fc5d534bd23535319b9317fd444c54d45a2e9b891d84494c5373fd6a61d1caa94a5a8591a52b3d0a52cd317fcccab) (k 4 6 0xbda3c94cecd531153b9aaf51))))))
(br 93 (br 158 (k 7 13 0xa904a0cd375482b0512318a6a54c944c91a5507b4c5524dcb2a4854a47373e994a889a194aaba939928a99a9b436a922a2ba9b4b2548550c4a93e9d4ae912b4859ddd5b5a6922a3699a952ad1774d5694c523dc91755ea20f4531332f2ad4d48e6ea513746cc7a4899ae952b5) (br 168 (k 7 13 0x5e5551133123aa0af22e7792245b2ce4a4cd2b989b44b45d416aa55448eaaa6e059dbca4a98cd444a12a6937b9a22b2d7437c18b264a265351b6f2a6ad22aeab7113554d0ab695a468ea25b695287f91e5b325374b8c72945f1ec97ad8cecdd1b1324bbfd66234492d66349) (k 7 15 0x1ecb31a696a36751739aa2e4ca1292a62156a99ff9f18e4d476b68907fa8f632a99f6e51d1b44d2d48d459a6849354254d49637791354bd1d63909479567f939265094c68f6f044d26d24d5395b52552a9a12e52b1c23d1696d4c52aac95a6affadd9493a5e22f1122e8d7f9315366e26f4d4c63733))) (k 3 6 0x19d0e6b525cff46cab))))))
(br 86
(br 85
(k 6 10 0x11b43c734c49891e8b135414a598829d16891a4993e87d29c6a48c3e8de8922c994951ebb08b445124b5116788b24f256c962c1)
(br 127
(br 83 (k 4 6 0x2b652a62bb13199a2d63) (br 93 (br 89 (k 4 5 0x7aad982931a660a3711) (k 7 15 0x21d1708b3e88f6796dc9b0ab48cfad86a23c67e4d8522f5b2c98252e74504fa299164c96a51d5b8b8b51a87d45c8b264b52ce2c498baa5d17ad897b495b4482b90ec99ec5323c67679494b5113658355236a4a5a889b331)) (k 7 11 0xb329244b044b5174cd2e2ab3334d0fad911608a0a5585267554d662d90b323da64ccce22298c84496aa24e8698ccd2e51e3662ca3cc61ecf0954b4ee3487d4297a26b316c9574b4a0a5ad960ac424d8213997a66972734730f3769847b4cce51d8745ac70b)))
(br 141
(br 88 (k 3 5 0x135214b6d94a523b25) (br 108 (k 5 11 0x93e4d855a53f1d49521450d614fe8299cd53128f25) (k 7 15 0x4c450d8b23d3131698cbd0f4b8b4a7e7543d5123cb350d319b87323d312cd6e495314f4c19388f3167724d43a3b3c938b51699ba4f436bc4f492ac9539d3e86a28f93614b233c97305254792f49d6649e62bb)))
(br 155
(br 71 (k 6 14 0x135215413eaeca0b4d3f27e53131a0c3c6f1764b952990c15dd235da7e19e5da179d555a651e1f4f0b1a875160d3d51f0e2793f4bc5c6ca7a449264c52314d76df) (br 57 (k 6 9 0x177171265db7c67ad5331926c8d9978a62c4d9609f45a86fcbcc13ee2c2edbe5ab06a09512c666a3cc4649823646caeccf9792ab3) (br 36 (k 7 12 0x33d69294c148c9fa46449835514a60a464bc5330523aa96427e975a523304ca614573e843cb73290a7da4e2c2f49f966725465a908c38d33947521c291d484fa33cc14fd69a4d0c82a161e9822ee5eb314a828c2b64cb31) (br 29 (k 5 10 0x504b091237c6f2d662193616a5310a73ac58d46f8b74c4ca48d31ce8dfc59642b97660a5eb3) (br 22 (k 6 10 0xc12aa3e93f2c966989d4c2aaac58b24bcc1598b198ea4648652c8c159a637d1b25899e99a62a3adc4d4fac58d92c6630f) (br 15 (k 6 10 0x2a50a412a3612253514e999be327224496b551be12a439d4ca4ccdf2d6aa286cf304a548f3a2d4dfc596418666539be5acc4a0a2e2ed336f96ab3) (br 8 (k 6 11 0x544d90c13a92da8d0c69976879be4fe661bf3f48cc12c8b7134609d4cb550c1a896eb3147999be42e823647532cc459b163286cd44fa26ad92c56f3d) (k 8 15 0x64953612fa29225912ba6fe14256c260b2244d5448d69b0b0ac8923306ab9d282999be33c671a73f48cc1aa8c122323ce964176a714cdfaaa7a37cb38b10a58a6a0f4531a52f1b258a66c1aa9559e888a24712aa60e453de993d2d252983491c73a54475a18691539d30543b09f44d5052947a4d505608df9792ab32fa5846f2c666a09336fcc4364394f4609d6aabe84193f3a90d351bc6f8cc64df56616a54982919d4b20d2889266c9d4fa33cb35b8591b27d62e1e3647537e6265))))))))
(k 8 15 0x972ab4755d3f26b0f0c287a7f4f1bc48d3fbb8d942d2e414d94f6aedf30c215be5bd47445176c9570979698245c5c45d1c91a8f0f5d859912bb305268592551d1724a9712ea3b4d9f6110f5da8e499628599e2ee4baaedf30edf7d12f6fa7e8795b5bd2f43c49a3db23668e3667a06f2f21d0f49d47087bba1eab8ce4ba5ea3a3d7628ebb1419387d4961e24e7e73678df4fd47858cf4fc2dd1e23e4b0f27e42d2eab8d924cbb39b7cc32b837d0f49eb69f8aeb7b65474f49312543d3f39b3ca3c2ccb53)))))
(br 146
(br 62
(br 127 (k 5 9 0x1911c73aaaa868512e6096ab2a4ccc9932d12d2155d528609a48554842e959349) (br 141 (k 6 13 0x1b2a884fb3d579e9573653f8ad04161a49b2364b1d7b3caba92d79b33f456824fd15586bf47149254c92a5815cd9e2cdb305067d0565a3abe4f505939659fcd487a632d) (br 99 (br 176 (k 4 9 0x17779324549928524cd94b4969526ccc549) (k 7 15 0x54d3d42d65192854b549454d92a62a57653a2a2a4a724cc9305b2491769ea168a84c532a9305b2650c9498c92a6925250a42e5a304b16cf4442a9243d2648d554fd434c5519684ca62a92c5b3c310550531498a52d4a9306922eca72c50a96a2a262a9575b3b5045aed0a49a5a097a0a9244a62a9305b23662b99)) (br 85 (k 4 5 0xb12aea4a5ac10b1212cf42a5aa9) (k 7 15 0x6ca9296aa49b1b296ac4c927ca519e9facd311158799e105b0b652d24e7e6f8c91e427c7b42aa4b0b64e62ec0ea73549824a932d91b2b2c573255d4725cb71b273088d92d45a08547aa49f2645da94b52490f3649721e67aecdf2b842aa48d304c937ca522a24ea9304936c9cccb53)))))
(br 74 (k 7 14 0xd95242c5b22d57aa4b1ca497aff152ab1be2731529cb1ab8d2548a9a48b55e8ab46db3310b1429268599ea497a584c746c4b99e00852b12adb28f16a538cfa490a31cdf4997a31cab46db3431622ad1b6c926b3) (br 68 (k 7 12 0x114993bb04932124989ab12a4639567f91d14eb71ecdf988639ff31bc8aba1822a126fc3c753251e37d66bd17629d7a2ec7949a941dc35638abb095948549a99fe2a4d9324a52f51e06ac71576112f5317a8fbc891b1cab27f1b3fe8685) (br 38 (k 5 8 0xc73fcab18e558c17fd0c3fd1b5a8c14697a6515658952428da5ea3ca49266c97ab3) (br 32 (k 6 11 0xbd17a571ccab1234b4d9639562f52d525ff432925e9b33114a429b25e97655a3c2f423638bd7f9562168a9b2c727e8ac6cffa18a52648d304a92f51536662126a52f51e65) (br 26 (k 6 11 0x4c54b2d2d49312d5496a8514ebd10a368ea3c982d914a34834a12b142a5a4d592608694b5095a869ce4c95e9b271) (br 20 (k 4 7 0xb12ec38cb43bd24692f4d9) (k 8 15 0xd95c52142417b55638bd18f43a98bd7f8d98dde4969526c8bcaa49742854956d95ea3c49a5a5e9b2b3242a0847a1493364bdbcaaa59ea4639fe19e60a669fc6cd9a1885364bd478932f4d959d245497a6096a528d959d844b54a4b5494d56a5497a8a9b33108517475589824c896c8535524735a97a304b55252d2f4d998842d3d3648ec709367a2a6ca631b0c13248effa188a99ea52c458a14d92f51e24cbd2acd9599c424d323c95224d4a364a75e8639568dde44bd248f428a5264b52cce21d))))))))
(br 152
(br 68
(k 6 11 0x1146d1d4950954c895a0916c122a36935455827d03ad548d145b2a926a8aa16458de9988f31c9342ca96f8ff53af44a8d2368ea469854d4955eac429d766f8f24997aa5)
(br 56 (k 7 15 0x6fd24d31219ecb4248aea22c73fd1b3aaae96a7ab51762647949c5449ad234a5aa4b042656a3a8da5292a125694e49949893348b5295414ce5ab10b534cb23c8d2a4af48a932468ca3aa6a11624c733fcab1ea36b485222d1ab14a8b126cab29d7a2c4b32ad82d9) (br 50 (k 6 14 0x8b46c8d1333a8c32d19f110a93ab0a186a98a845b0a4ceaaa926d1a2c69fa3645aa4ab34ca74ab644ccfa42ed6a0b044aa7a304490d288aa4ea8aad45d92612a93a48754f65aa51b2bd) (br 44 (k 7 14 0x3c9848d09b2ecb349b042a359498b6b1264691825ab32348f32d0c15054a468735ad24266752c434cf65a8aaa44f552bcc44282a98a875468aa60b642d4c1525261544796e7918469565495e8c10c3aa852469554ae82b128245a36a91fea76c89cb662295) (br 32 (k 7 13 0x8aa6439184791a431cff348f2b52c4a94442aa8daa4993062a3ab640ea99498c118849ac50b33cd2548b5304a9a483d1155921f7d054c68434104c854d2151caab2153ed54792d20fe60916b11a499aa8f2756c83c8c2a0b657a3662295) (br 26 (k 6 14 0x9f16a95499e44916a609a4a908d5493d5ac44312accf4392b26154cb44b9262a51a2a8a0a3699986a926cab29c611e52a60b64bd) (br 20 (k 6 11 0x4b45896aa91a4609534913d548f23493260c4430a992dea93062a264b12ab64584ee0c1b0da4459a7a51e42ac2187917416c8d9888692c451234b55e8a3a1e9cb66fa95) (br 14 (k 6 9 0x93126994b5491a496aa5110b1144eac2a2ad90bd85a2a52511678692f4a9589551e5b2444992c46915658b66fa95) (k 8 15 0x29d7a7917a49a9449a22c12c54909329eaea4a229919e8598e5389924d625e9a488aa49588d9c8c12c44511e6916653956aa29c8d956b31868fb793746cb329da6d91622c4a713e933c872248b53489e8c2a52c4751a5052d65a14a490e451184690e6b5a488d9d44cd5b3a8725667a58cb5520eac6a7aa90a97f8e63cad6225548d304b114461532588da4fc8b5a56f5555315162550a926ca7639fe8d8611e4e62c4752cd1e956c9f424d114c9622c472092b5264d24149999e1ca7a58cb467a169ec4552153156c849a9288a64539625e9a446a822c43d304552aeaad922222d556caa52a11)))))))))
(br 158 (br 74 (k 6 13 0x8f224588fe4494ea49dc20e36938fe639be37cea45a4c33d5260c442a4c1b083fcabaa9672b24539da8ca27248ac49926ca72ccab27248877262c48f46cab29d162c2b1266a2d9) (br 62 (br 108 (k 6 12 0x5b91765549222e88b25c9b468b74c9826514e18e8de4c8b2dd521495496644925512dd330532624933458a95b8891c532164b76158315) (k 7 15 0xb1294b53242ed4a6090931cc15a8b2a0a9aaa4c123663ad4d34918ea9a6e7f8b5304a55d8bb3f826aa4a534cc114b8d2d55567852b1c67bfcab53852aa5691a499425632d0c10c1a4ad2b53a8c92243272284ad26e513b506d57722449256126e8baaf8126a2a96a82d2441692b0cb6a22c516931355d8bb29d0b549a64d51b608a931b494256b11)) (k 5 7 0x5243ab24a4b0449aca3a89ab105f6caa431d26a5))) (br 164 (br 62 (k 6 11 0x11e55b3ca71ff0b36411e3988f26556bb37cd964846c6767a16851344be3ad954882992850fc3aa1e6fa4d4a15275126328d299cd58289) (k 8 15 0x1524a97a60aac5ebfc4297a46a0a3fcab2a4c12f6aa214a5b691b31cab4ad0c4f9b2498d3679768f0a9528aaa0aa0b64cf42d2ab308954854a247b479666498223cb35e96a4d085548ea5e9825282151154926698735a94acf0a5639fea7135235395497a53b652a590851dc69264d3294c1678b5294c74983a9654e272a92aca7424bd305b207342aa49115653b24b31d4c10d954982951b28594ebd126a544994166b53059e2d54e3a9b22f4a514a8f0923aacd1271)) (k 8 14 0x559ff5b213471573318e999fc7518e32956a7162998ea449526918e4552760a4c1c45896434d62858ea919c87542ca73c8a7348d34d512bd19322d33549824dca0aa32f21f2b0b7d8d4730703274ce6a4ad43187474ccff4149b8ab99a5f415a43991e7fa5e99d662a29c91a2a99861c8d410b2a0a36c21d45516461916152ba8ddaac44558e32956479669910f9fac645aa67231cb32ad6184b645a8ab304a96c99f11)))))))
(br 111
(br 99
(br 133 (k 7 14 0x5c92a4bac4165623f87a1fd1f3391264a844b8bea713d4949fa5e8bd54458da4494b633a86f15e56284b90c693a259212b3f8ea8c5292114b3f13931bb9555252b3265e8b92f45c7e4748bcad0e9b11f45c974c92154d491492ccfca98fa4c67e4b5bca4c7d174967227aa4a85256484492b3f58549495178ea4c1263f3328addc45a1ea69594129e965754950e5e34e69d0e93a7b5350d2f8f896a962ebb) (br 139 (k 6 12 0x6344a6c4b15c649068ea4c15d4228443ae54a294a222cda08d0cd2f378992ba85255986f15452a4d12bb0992e4a95d89959b6423c3f21d76458c62aa44a4abb47526b1) (br 73 (k 7 14 0x3250f504224b32c4a106db29ea3f4b098a4b1d5896651a2c6ca2a9b0fa15d414d511508c99286956d12bb27a8f91f1d4adb56a5c3c92b251d4588b14a5acc42c8623687d1b6e22d66aa149436a25215dc8c45a7a8f91f5bd6523f5b5453d1318ea1e9eac6a76b) (br 67 (k 5 14 0x50972d91131f262448a923ea5918328b22f8e2448faa52d4b12629b23c33aa6a6bb) (k 6 15 0xa320c11a449327f1dc8f5d860d233faec5d9dc1a5375da7e8f95a961aa6491ebb45495418225435b1fc6a8d597aed1656c5712714284cde461327d23c96bb5182646d47562b3b59bc9b)))))
(br 106
(k 8 14 0x21628646a755c4c9872722ab7112528892c49b295721628b50c5c5ca626d08aae5163693d456632114e58a669ea9620eb64d916106d927252c2d1d8b8b12228fa627519c832451d90893a2e34d17a4c2c23c8b5093653b64b195a543c9326c8b125a9936662a492f1fc6d1265bd25120ea418ced92c441a3b1f4a845ac445a4c4b2a68bae24a9d4218ce2b8eab7912366668acad42b3058ce4693646cd044fe724593f22db23cd5448d252a454b123c9129d1221699a2b39225495086ca2a87a8c8d224a728572bd)
(br 155
(br 93 (k 6 15 0x7a5723c969fd275326aa9cbc27a571ccb95a54a62c364b4ab4ae3d06625a84ad2ad1092ba85263d9fccdcbd6647d3d1b647172463d9238bcac8bc844f531224f65c8b3295098ba46a9) (k 7 14 0x73599731f29d33088af52691a5e69a424e48328e2e5492324c834e5874bd677b0d910d6625e21ace2a45459b66de999235391769cac61c5c962955b88f8feb39793d4ac5c962958b9529b049b651f476a62ded617a07e7b12d66254b94d9a71f0b325a56d94ce2f4b))
(br 92
(br 94 (k 6 13 0xbb94e9390695c8d1114ec910f56d2b2b56299a162c62a255b2c31cc93a2e45c7b25a976c87f8a8429427b15c630f68a942b753a8c8a87f858ad23a56a5d62d3) (br 84 (k 6 15 0x1fc4d184a722412525284860f862ba91621ccebb22ea522e9b21ea32dc10a8b23b3f5d52d6ca16c3) (k 7 13 0x21d775719c2161644a9c44617272dc12c6f8596e4564688c8495cd4459064ba7e2ec2cac4d918e4607b428fa32a2d125a891a5abb52890a1491a7f254d4a536c5c137174fd218f8ad4fd2b186161559aa431f07a850cea158824f0f509652b0f48326ca342c51c5db295)))
(br 176 (k 7 12 0x25cb315b1a5350ee9549a2c4996d2b1b295a8c9b09ec8d5b2947b8ba6a59aec6c85ea862a24f355656224eb31dc87296bd498bb2a695a7f5725d279188b3251d1a44d9fc47d664dac42593693116958f6d90a9448a93d8da4586cac4912a4b559aee2e1859faa6ae87b30c3715eeebd21c6494b2b25c448f64b89b52c5e168f) (br 169 (br 50 (k 6 11 0x6cb0c9b21d232242593693117150b34991643aec459364ba2f0b08b1ec9b498d959a2a1368b2cd7673) (br 43 (k 6 13 0x24c775894a549667b08fd2d265196d5b4ac59952bb0f6419770b0952ccf64194616eb3456562cd7673) (br 36 (k 6 13 0x7aad364694999250a2d2b26c19cf65bacc6ca2abd0bb92e8bc2d1622d361ed666188b86eab8eeb30ad858b63daf5268f) (k 8 15 0x49d172ee8bc2c58b0c138ee9324e438ada2d7b4ac9b6187b2ec9b498a318c935dc8725e165a5a129452b248fc448fc8e2fb5050b651547d862ec9b4995f53d3f19c92c9c978588fc955514aaca23498be6436455d2b1547d864990e57d2b2ec8b1177725e1627f0b116bb2931f8bdf4598b70d9569423492a934583da4c832d9272de561ed2b518b724d360893bc5d35116871ecb35d9cc45c9b25cf645c8b92e164558645d571dcbd4983392e7b16c8b26c285162d9369308b8ba6a3d8cebb398b42b5163d9361dcb745d46599761ec6348cc30ee5d9861bddc671264d97654a1c9712661d5c22c8326e164f63e5dc5d1e3b)))) (k 5 9 0x52e6a909667b4ac9b0a93b9762ed1547eae4bc8c28696a46b19dc875e9530b)))))))
(br 127
(br 139
(br 93 (br 99 (k 5 8 0x141b88d24f6b75706956d23ab8ac4b52e4f64652966a31425899a10c554b54a53) (k 7 15 0x25d231324495a539ec1ee3ec5af3930d52d572928ad9835756891c7f263f0c148eaa3edfc2b47d3252e6094c589aa64a3c3d912a111eab95b9e83d09d5b3055a55cd3929571eca350acc1ec538f8fa47936508a11463d56c56b05666d08524a5c9eca34b8531eca3528975992560a7c33cd99691644582a9)) (k 7 14 0x4ac9b20c2b6d92d4c11833349a2c4cd16ad94727cbda5936970a1c7d475389f20c4b6ac6cded5b26d7f4ad26c7126678b14b91f63acc18e9351d336c9233054758c4bccd4e13d51e9695286aaccc3b5ec5b26cb367a8c2722d9137b6ad9b24644d2c9b8fa8e0adbbac66623e99a2c5b14b8fa667b6c86c9ed6b12e7726c5b2cd9ed3))
(br 144
(br 152 (k 7 14 0x3051b25c51a3691b1c999166a8afa8eb1225a62a4b323d768d82ac7320e976b2724f906599779334d1b63c7c8d94daaa461d4ad224bb6088b31d1b0d242aedaa2b291ac4bb69d5ca3925a998d556b2a6d2460a5642ca733d2bb58c133c9e966d599845ab52bc395392cb40fd1b14cd522aa36395a2b5a6bd) (br 146 (k 6 13 0x11f2f54926aa9a9256e8e958aca178751e66abd542ab33a78bd5cea2abaa6a3a9255e7a2ccc195d7c4989321555ab854eb6bb4f50b33e9224c85d2567412aa57c67d4d59a48cf9ea832d) (br 92 (br 188 (k 5 10 0xb12ac9328ca8866c70a7609aa9f2a44b8da4ad8244a2a91a2c54adcbd) (k 7 15 0x12d3ee2c5d9524558f1f0d3354c1458d324cab28cee304d54f8975c49556d4d48d153058e5ed5424cb14b89e96297b493d8a8da919822369567e746491ed78c98f899a2c95a6aaeb1cbdaae4464888aaeb9a8f4f61d6b576aa22c9f2a51f851165b8bbaa99e29a8dccd6b8f91f49)) (br 86 (k 7 15 0x1650b14f459f06caba964ac91f9c9c45290a4aa24baea41c6ca164719e9639d4d44f593910a94e4c99ee1423d1fad91fb48bb5999e5290a4a8852570a25aa0e35654f6eb491825a8b34b8cf51899ac4a3c2ccf6989bacd7755) (k 7 14 0x3248d2a4bd1826697b5511466982551325e952852aa42a5b85156616b6a510b95a72356822af334ad412229917a88d64608cf6a97b4933e4babb39aaa5456d9a549625595b5292d2a4115a489066994d58f92688de4499a68fa2339054b36ca529ab490b3224eaaa94ac93e8529628938979225a92c69b9a691ce48faa457f4a6aa9aa0d252b3d)))))
(br 149
(br 108 (br 96 (k 5 8 0x49ccd4b43d1b0d52b5052554e5ba2c11b31519625c956c7) (k 7 15 0x4723ca12a4045d561655dad4163a6628cbcdad2f5454e544aacce8e22ca95bcc42a2b5cc58e18f1ba394e26236a2ca95bd6c22e625452a3b85da1ea7ad95b5b9ec17751d8d514a95245a965d828c7320cabb7dad0f2625ca7b2f53d8e5ba6f23)) (br 133 (k 6 10 0x61c22c9f53aee9baed475bc4e57b58eaa59549a08b9dbe465ad63262a4dbe5ac7147a69669898333) (br 88 (k 4 10 0xbb096acabb24cb3a892d24e7a29531a3b1cc1) (br 93 (k 7 15 0x29a9898219c8745d1d77050a1e7bd3a62c9a8e9793e51a9cbdcdc5092d60aa4a78aada4a8ecc88cbcab448499f497a36a15295151e622844c63693ad8a14b646c71264bd6f53d5b6391124eee4cd2f3066eb3) (k 6 10 0x1234c5173d126c9946978592853152e8ec743c5c53125a54b04bd5195626e5ad345acc55b29aadb34a599a399870dd0f4593ec14988716d6733)))))
(br 154
(br 99
(br 93 (br 150 (k 3 5 0xa89b35552541) (br 141 (k 4 5 0x574a3d043ea8ea4d2d0f) (k 7 15 0x14b56d4f58d1f0d9284350fc53216a24597bb1cbc928aaa4687d456397eec28485a8916b1e9c889b2444d929a85a8ac658d0f52d177f2a2c591547d5353f0ecf94147d5548da753ef647ec6a599c214fa2ac6750966a3))) (k 6 10 0x554a162d4b17a96aca59ac45ce8ea4d6d3d15658eb69ca5a8dc7c4c68eb893187a731523626d1b34c98a9250aae1e2e5499c93147d06284ead9))
(br 89 (k 6 10 0x33cf6d32ac8b28c30576459368d9a6970888d523d26bb25cd3c3a1c334c1459365192e22da68dadc23d2f305764d95737) (br 94 (k 4 7 0xaa95aa4a62d92aaa4a4acd1628a9b2d3) (br 84 (k 5 9 0x22296a8c9baecab1dc50b0a9891b4a8bb56b6496a22c1156cd) (br 69 (k 6 11 0xee1b8ce1438765d0e28d4e4bb6425db24f54f4909761d4769a371f272aac44669a68da8e23f473395346d4b5b9474394e9f) (k 7 15 0xf639946539277b0d31d4ad43cf6259064990f4dab65598c499475321e26eb79eda6266935192d0a125e8923d4ba3a6ed30a5455424bd6344a4acd19a3a94ac15d90f021d768aa3f9ba3b4d3655824d7658a2a8fd1e369f09f21c9769d376994728e364189728e4392f1b4985b92e2da8ed3ad8545b30f46ca327d5677))))))
(br 164
(br 94 (k 5 8 0x34ca931d131f1125492663c2c4b58e54946a706accca798955614d553e5ad9) (br 89 (k 7 13 0x13718e1cc8b13e64a5ccd2a4c744c7ca893d4466627ca124d2e294d51351124c972b50e29eaea8296cbc98a5b1b29eb1a8d8e3052f9baec1dc934b90e9b875324bb63c2c1cda68d95209343e1d775d946cf) (br 79 (k 6 11 0xc13349ea5aa7a4a2832f4b51f494a0abb315d92547d26097ac63314c1b5da94c15391f51cb7cbe16c7) (k 8 15 0x11e92b3c12f252e59e9b136891131f29642936a720c58d25285470b2f65049933abca628faeeab94325a994ebb077679b25daac2a3472a2bb42e622ed4f88898d456334e72544d39e84bcd385dad4153e5a4f5114b5318d9394f5a34b485daca5a5a9cd3e3e2f2a3ab6aa95b5452d46e62bb304bbab73d2b6989831f12f96aaaa0c2e4ac7097508855c92d44a4a28424d0a46a0ab9988d560843aaebb1d50b25d4d2253124ac154a2c6c88da8c9b67982262ababa8dd1d634e43649398a7aa692e83097cc5056cc3d8e95))))
(br 99
(br 184 (k 6 14 0x43d550c16c8555170b58dac9cd3c96a361b3574b662aad0456d1b8a8b19d6162cd62705911c5312e44cde5593253911450aa577252728d89ead3550c12a5b2ab9f6624f51146d315c9652f64b5d) (br 189 (k 6 12 0x2732550c5ea166ccb51b47d2f2166dca95d86ccb6725056baacc45fd0f5566282a22a09574c67221f3150cb397a3650e4b5d) (br 194 (k 6 9 0x1394b49cab2a8cf42ed6ab5cc430f399689382a1f2527ab4ac2889574be72554a8aec69aa33943e628d9734164b5d) (br 199 (k 6 13 0x1411f4892af310a59e97243e4a989b458d259ca1e952166c9622e4a15daa45aaf497a82888b99c95b5bd0b4558752dab21eaadd4c19893158d0f8da4b5d) (br 204 (k 6 10 0x4e496a835522296ae4b5897ad56bc3a8261d415aeae8dcc48f9265bd638589ca84a52e4adaa57725173444365775798a3655e4b5d) (br 209 (k 5 8 0x14b3d2e460c948da3e95136399665daa4bd2728da4b5d) (br 214 (k 5 12 0x50515594a536cf436ae4ac97254a732524a8fa54bd2fe496733127a8d8bb43d399890f4164b5d) (k 7 15 0xa147cb12de49936d9222b9a4a8fc2c6dc835d4619296a254cd43d254caa4454b142ca392a9e5aaf49e97252d6f55c5d551a5a5ebb2d3552970f988b9157aaa1f319c828377b1a9687b3e4e6dea7b64bd2735791888cc6362735759498af64b5d))))))))
(k 6 12 0x13d4beaebb88f4b92f9baec5053dab91533f0e5bc6ca32629296a08b6c8d969cc4364a998a244c61eaaa8e9c93e88ae44c5116cab42c50b69c96babd)))))))
(br 99
(br 133 (br 143 (k 4 8 0x45aaa7516b1d12e9f19d2f109a4a7e8f) (br 139 (k 5 9 0x294b9225254f49ee2c9f89f4ad4aa1113551b28ea56b3) (k 7 15 0xa6e64b5d25a7115a8a124bd394953daea4269cb4ebd8fa492161d8fcf898d2521b1d1d4b044d24b94965e576628ea5a4c646ad88aa4aaea13474b44c68f494e4a4ace56a5dbc2f6aa9892352e7a0b397ce52d2de53c759f52e924e49f5fef61128705b338967f23ca728c9f95cdc1fd42528d94b562538a13a93e4744b12e571aa5c94a6f27d462925a6232b27a752629f9785a942754ad1d21c44a7d1f3f))) (k 8 15 0x14753d1f28e8f847e4da728d2f55d7b9fa428b0ec0fe41a364f51652ac65e0972f53846db25ecbe2a22a58cacaddac8b256ad8b12d4a345c8d1ba39bc5950a5097a9ea5a26a4bac44b8bea12cdb216cd944896cac8b56d3d0a12cd36ada96d9226463029a8ea44a84bd26ad909b6cc8e2a870225431528ea5ac44da96a7cd825d4296ac53d47c5ec549614e8b0ec5b4bcc64544b22c6f13747262a4c6f0622c25ea7cdcac5ec56ee294c10bda3ac53db5a7c5093ebfa86438d39464b09723a5b3647c27e3e8bbd853a2ed64e4852d8a71829194747366561824fa9c7f21d3717))
(br 105
(br 92
(br 94 (k 7 13 0x48d374bca3a47170976193f295238bc7c8d92f45d63330b745a66618869289a2b92b4853530c5422e7e8fa6e2962e268ae294c30b042916874da6e4791d22c834b96e12c954dc83518b7569238bb648b92342ca1c5d5a95a1e89) (br 74 (k 7 15 0x11747116ada36b74dc43a6ed911b8f9b2a111f284d99ca0a2f645b171f2866a92845a171f3655a8ec5cc0a2e4dd176caaf5d077679121edb233d0b364892b51d8bd2450c599ca4a8e8619b2ad0c38fc3d1d045c7d8f8ea1e6ca866b3f06196eb150a928591245cc36ccac679122d8c31164dc5c52a8f0b8faaf21) (br 144 (k 4 7 0x10b12ebb246449159f87b304a5adcc342e3e8b) (k 7 15 0x31adcc348d0b23c5b94f2f43c29ca15dad647ca185923306560892c48d25d4e519f430cb7a498b22a6b1f176472851622c45cfc14517230993e8e23c96a56b043d976cf294b21070b12d2b08d29d2e1f4b525c99234ad609128b31892c2cbb4ac4fe4a6aa2cdb17))))
(br 141
(k 7 15 0x19e619dc9bdec4ddb25ba3f3f0a147d11a3898a82b5a13359b844976a1446ba23eb1336ae47d510b5cd59f474f5332dd5728ebba4a7c979868a9b25dcac8f88fa5461ab525a3ad721159425624c5b28aaf44f8abcbd373d86cab49f4752b5b8b747c9727f3627ea7a5e8eadd376786ccbc9f33ed6b3)
(br 106
(br 80 (k 6 9 0x6ca3e2c4d995a5422c899f92b26c8b9194b171164c9b219cfe448b5264eab313926562a48a545499539129f21658a2a98947a4912bd) (br 152 (k 5 11 0x13f47c45a969aa7d4916e16ed95251197a1e43d154fcac2de7eab85bb665e8facc96c8458912bd) (br 158 (k 6 13 0xa31c426d825a9621f532528ca294e2b3484888ee4b47744a7c6c896b0f1755d4f51d1297a2c335052de3e2565f28e97a2db295) (br 74 (k 7 15 0x9cab284c7cbd0599a97a95b647122442cea448a329db3490859a485a497a14f496cea45e9b20d27526ad9a4e742c5a11c63e5e912a488fd25b38519e99869214a52ce16485358f91fab8b15e8b4a6f354ad0b51d0542495d049ca829a97a4e567496cde46c939a4a0a21349a0a3b6d11f9aa9a82a12a0a3a1d4598e2d92269361) (k 5 12 0x2dd0b608de3d9364ca2ca508b1dd325199a52acc60a7cbd)))))
(br 155 (br 74 (k 6 11 0x4fcac4393e5b26c4b8ce7b19e3f96b4d935535474769623b172f48eaff3f858a12cd15366566509f4fdab4d91d26e969587ca5a565ed4b22e9fc2d2b328ec1d616679b28f) (br 94 (k 5 9 0xd92168a962a491284a84426165890b8fa66ad1479996b31) (k 7 15 0x6957cb723e2853d11e60a25762225dcc53d285474da96b5cd42227d16c7747d559e885a7d5a2953f0c55d165235087b13e1829f32c2cc62b53d36c5c0bb42d4256aaaa6a2b2f1a4c14fcac0f695ab5314fc846c91f4b5111c497574d99e81fe96cf2230b25ab1296bda7e90a6b1f1325896ed95691136662292aea6a7d0dc519875d8a51684b8f42225c2d97a643b2d4294b5a49243e86e5a9cd42b3))) (k 7 15 0x4f91f4a8775e87730cbd2bddc4399c5e96667a5c454d92ee5642d4b26cd943d7b4717a95d5c2263e6c91f8597627d234ae1e16eb351c9f67d842dd0b48d2f598895e85da1c9751cb79a8a3c2cbb43e57a708725d572dd662dc5bb769f0cf364f645a566a5ed1523f0b5e8bb28f0b95e646c96185976678bd8fe2c2d885977472dd574f9165dd1f25cb755d661131f3650b43d7a42cbb95df521)))))
(br 135 (br 84 (k 7 15 0xdd4719c55adca711b928c12ad12569729f24a4a89f5cdc41b289255566304492b372e5365ddec8d846c9416c7b3e86e30a2446ae43ca543264b8513e469721e52b71559dc13ebd8ef1b24a56aab09a49b35d25a1ecad18247d4b8da5b250929f489559366c9358da5aadd04b530e935317211f48add3725a6ca3ea1a6289254b95589b12f1b2ad86524ab4b5473f) (br 59 (k 4 6 0x9f56c46db23c82db353eab266a9a8ea1a36bb) (k 6 15 0x2e4a76c89a42a6c6a8e6930790dc736c926a48d948aaca32360ab46d9a4b96a5dcd51d8f925b291b969375949aa4a8ec7d2da991b596ba2e4ab0bb5c95624d2d8dcd6929f))) (k 7 12 0xa326c5d9464ccbb28e6e2255324f25558c14fd535caa41473f2e48f2ad52950954451f938bb5c92729d566ac844a93e2e49399237a3c5c91e7727cd55d9864b4d9254d551c5c8ba9647ccd1aad913e4e4bc3fa5e8f355761b33719d273549bc4546b3)))))))
(br 86
(br 92
(br 111
(br 108 (k 4 8 0x5291254aec9b25c51977230cf4d9770f) (k 8 15 0x13f0b47d0326c8588b47e4226d1f16e9d42d2a0d6b14cc3bace52c2c22d2e3bc7c8328c2352e52a6e2e136b129d1f81b4c5188323c0ae6b4b91247c2c3fc4b42d2e42d1f45ac5a6bd22ebb1930ae76859364790634c7f2d4834088bc2c215a646a1e9b4a93e54821c9fb59ac41917474d62dd2c4b91e2d94f3b8184d91e929239090e9aa046d11a449364ea1ea95db3c1447f1a69e8a2b12750b0d64648cb19f8859764eb4d0f324da066234b6b51bc8308723d6b4b43d2322e11e8b936770dd2a81b4d9ec3))
(br 97
(k 6 12 0x1fc9d0c24eaa493a546796e468b72361e2eca35582d956a5b3d0f5a9930322e53c2c2d41fd364693b1711e4ec0c45d031fc3f8da60c850b3ba559e0a69d5b9035397ad3)
(br 93 (k 7 13 0x2063ba466083da2c3f9dd2f1723c81847d2e3da2e2e45d02ff2067fc3c45d0253c529064d993444ef176988bcedfe25e43a066a1624493ad31a6929568136a1e45c870d35aa9e194b39ee6634e2e770811dc875290a3290655a1e6d8188b9fea9a6b0540caec3c96a3633ad552cf) (br 91 (k 6 13 0x274958f60c94b94a2c6471722321458cf408216622c8d6b10994ce6a20e2f1f4a88322c1eaaa679335d2aa8fc5c23ca555916a7819254cd170832154a4b91ed95eb4ca9) (br 103 (br 84 (k 5 8 0x7f12e9b16a1ed5d4d54e495370f06c9ec874bc2c82a1f03) (br 79 (k 6 14 0x1350a730906a8ad44194b43d3b5aa362d527558ce368ff0326d0b04f4775aaae0640d0685a5c14e93a2e43d51499ed3b12d1b81a169d) (k 8 15 0x16a4194e47882d328e9b93723f214b9359f89accc3666b252653643c484ee33b4c85a5cd95583da3b3549a547f86b26c4da1642f2626e223f90677698428c2d31fd020ce26d0b3bb4d4e4792693c5c878a4a42989844ed27650929dcf56a07d47d2e879dc9506d24c7721cf62d86d9da0c41a3ca74e9b251c4694a5ad8b4ed4b8b81ecb19a9dd3297102a5a76a76984c91ed315d4b90a40a9d3311e4a8c21caca4ee7ab5063538da4ab655703))) (br 83 (k 5 12 0x12e91902529831716285852a471f1fc893062e95a2c8bcbc529126098755c0c818df0f) (br 135 (k 1 1 0x8f) (k 7 15 0x1fc98a7a99bfd623fc9d1c5b285a5c40c3bafea7a87174bcfc266ff589b29b12e6ca16ab1333650b4b93655cdc858bd40dff2f03b8d3212f5030d93da161ec8b19d7f4bd0b3583dac49d4d83f8fc7330507174b8bd40d571f2164e9b28f))))))))
(br 111
(br 127 (k 6 15 0x27cb11422c8a14ca92285122847799b4c58af4469069b89b36e5a04b6dda67757d2361cb74dcb59d9172dd262dc8d1ae06cf2664997a9b88ba4d9ebb) (br 155 (k 8 15 0x1225723caba5ab28f5330775091a41cbc8182b96c36a6aa11dd0327562999172dd1d52c9b8f8774cc97a66db5db4c224916da6a848db5d92699a3ebd23a224938f93923d6927a8fc2562cd0754d4952f52e9697636c6f4bcb107a588fe07a571fd26bb2dd42d920a9196a1dc8f28da60ca41c1496b4c82aaa40a341de929da3eb516a9af2496a7a98a73b31e8bb1dc9326c475a6918de5acecd93f92d47d3b3665e3652acf) (br 78 (br 108 (k 0 0 0x0) (k 7 15 0x81c5d2782b0c1bc6761a8419d86b5142b7049a066f0ee93a0e0a47d030dc6da465d9dd275ab3c97161286720ea9e91f39dc8526c24969f5214339cc88bce7161c5751dc5725ede2931f1dca1b485b93f395a58b1489c9deb256d2f40d3240c9528512d3)) (k 7 15 0x46906277175aace93b3c59d9eabb4c16a41c5d2767cf42362e2ba4e3b85851b2d19c77415b65e9a6bb11ab125cd907358823cee33a4ebb6d96e0ee8d1cc830e6b525a5ba4f23678bb5e98612e731b64c96ea152db35311d334b7b09265e8b561846c5d6708d8296a16b2d4c5a69da6a91d859e1b66795c69a4682a351d4bd76296b52629aa3ad399883224b72f426e0a5aa46cf08d48d9e5eaeea681))))
(br 97 (k 4 9 0x8fc9c46c8f2748d2ad9e284c95bc0cdb) (br 109 (br 91 (k 5 8 0x869746c97ab68bb4ca9156cd11769ac427f37699378da4e82906cf) (k 8 15 0x2fea1cfd4f1bd2f1829d25e275113649393a7e15c82922468995a9dc6713a23526889b2416df2721e3607a4e927ada5eb523691a348da6f055d8570468f45aaae6e7704d8f7874bc959b93b1719da6cf0ab9ba5e34caeb3a7e3390e4145d9b285a6e4e8bd32505c98d955f0e972164ecfe2e8f07721d6a368ce1cd3a1dc6769a7c5e83b9265ea5cc123d6212ed323d3a3049d17b3f0eed38584449569c5c8709b93da67746c936785091a0ad1b4997a971265ea1c9bb3d76ff)) (br 127 (br 93 (k 6 10 0x15dab932571bc5253540d111f848ce4895e9429702c9ec570fd333fc5c8196a1bc8382a460f66f246a323e2e22f2d2b87f24e6ecf) (k 8 15 0x2a4b516a7f13a359570310e5bc6c26e2e46d0e81a8c525392ce894d64a4ca2e5a84da3f395bd5b564292248fb062badeada653a5253926e894d5172de41541555319ca76661433d565991436923e2cce48fb2ec1ade9923f5b099c496b4deb25dc414c673335890323eab29f5b5ac9b1ad1b27edbade8f8ff672628face8de5c4f682a7a3e27666928914cadc88a3f371031dcf68f8d65bd37176791f23c9f2de66aaecb94f4ccb5bb9dc48549abb2e8fa2222d7a50a5c4b67e5aaceae97abfcde16d3)) (br 93 (k 6 12 0x96934774449d5a8812952346899a6f2d57d274bc8b8fd1f8291b07a478ff374bc4866e5719c4be6e4e8cf176980cb618ba6705099968aab534ca096a69a7493a0a69c6e06cf) (br 133 (k 7 14 0x13a9f04aa7e2f371179bcbcab23c54a66585534dcb527546698d31a69bb249f9a69baadb24cc7315cd922ed319c7e365379d9614dc87888673649bb4e3e0b55591a419fc9b93a5589d3d8ce47b4ceecf) (k 8 15 0x1ecab52c3f9624e92e9bcec225624ca12425b2998afccd1b03daae668dced3748d2520a58a47098fadc9b86b47c589b29994940e3f1b5bcbc0e53e9994b8f88f9933b6c89927a25e661ec5b8fa7d3a27a9d07b9bac49bc7d335b8a587b4f9164dc7d0317139224a94e843a4e8f0ee93a756a24eb58d88f1dc8724f1b4685bc6d92105249126c8774ca746ca446c992cd0ee1bad55623681846d6aa0a67779f9dcb38614ea374f4bc5f5254ce7ea7a5e40c92a66cbcfd1f53e365250328292a673f53d09b0adc4d6121dd6aa0a6650533b3aba2469de1c951fe4252e7f3705b9fce61584e4aa061b36f1225a947872d63d9465b9fc954be6e5ac9d9cc3bdbc5b0ac61317030b74aa063fd2c15a6d3b1769aa6cf))))))))
(br 83
(br 92
(br 111
(br 133 (k 6 15 0xf75b4fd150aaa545b2464aeca305ea95156499e830a51ec812f4a36490697115649aaa109f648976399eb51aa32642b897a5499e4ad8e1926aa2e7f2308f5288a9128129642d3) (k 8 14 0x4f489166235529790e4f48326d154fad41fcb527d6645a850f0b74ee2a4be3e13eb52069d4d84962a2852ebd2d53d518529128aa7c95cecff48576c904d67697acc41977375092e23a9790e2856e41c0cbb87b642ed03528838a8bb2d427cb53250f5da948796b15052cf4b196acdfec7112132448794594a4eacc52c842948945c0d6ed30ff27e6a53e228ea5e214d610a4e90f52b1c9f2a53611e4091a4fa3ab54dd662768eacc8ea770369b3c20c976c890af4b54f59218d8e4ad3b4f51d47c3e93a1ed064bb64418c6c70d6cf5986acaca9484c90ce518fe41b1c875d8a509c9f91595976b327a8ac85a723))
(br 127
(br 91 (k 0 0 0x0) (br 93 (k 6 12 0x7da8ac62349f2a53a4f5494965a45cbc4b400e5e9dc154b52a62918864499c8a9121a52b224fa4e992a3) (br 89 (k 5 14 0x5b2ac2d47922d920fd2f48e560de58cbd063252311683a19321067d32546c72f4d53049f) (br 85 (k 1 1 0x10f) (k 7 15 0x1032069ac3c21e7b4ec5a92e631ae0640a0d0b26c1928793e33983a108d8793f7512e64d24994d845a349f264674189798c5727c6b4ac9696a87a6e0643c4690a3056a6708356d1a95a1e2ba162b147a18fc8794d260fa37902831628ac3cc922abd27546c7)))))
(br 105
(br 99 (k 8 15 0x1171d324a7a3e9792c6c8c148e3e9f8c12948b1acc7170d6958448b89f6565b1664b92c959ae5e22b0f4f44ca3b2b56d4b919bc4b88ea3cd3ade9ecbd4325f6b48eb605e44a3d2f9d88d25c8fa593b52c9621e8ea64429062d8f28d274468f264a1ea54db3c26d1a3093a23c8d27440a62858a84c50aacc544e2861ae5e852962599c8f132479f44d91e9d6788d0a3a592d2e0d67d60b0c45f16296922cca54c83f1bc8f14d6b28c44a7b2f648a347d6b23ccf8e84dcfa61cbc6f23d174b6570b) (br 135 (k 5 7 0xcf4ecb71562b96e6199e8114a22a99a96561f48f40d128b) (br 103 (k 6 13 0x8d29464a3a1dcd61ae9620cc913fa19dd365ad2f476161acc71703b9cd92aa8ce9ca3a6a91a29e8f21d6a20d3ab329e9796b1aeb6a5a7625e673255703) (br 143 (k 7 15 0x10b30cb70ee30d764d8560ee974fca5224c1a186b1dcce3065e5b90b31c5c5ba160c69199c712dc893062e8b0fe60a6a183172ad0b49587a4a7e25e2d9bd2311e97c2cb7a7961157354fd214943a50cab19c4eadcee58cb7a6ec90859ab4937951594d51dd619aa429baee7a03565e85d2535484debb44acc23d5727a4dcbd566196f03) (k 8 13 0x3f91e5293ab340c319463389740d8618c4e96ac116e31a06a50faa1a2435a165dacd23a78c1224974dc5b889459fc919dcb3af82c8c6970ce2c8c7232944b8ce2ec1b1aede2ed0b3faccde11a3ea5cb885e818dea52cc26d4328d2e42d671d0d281b267f170969b94a3593a27ac2a953f3048906f21d7615ad613ad99583f35a16b38b84f4aebb5ac9b30c6305e55ade0610aa52223654a4eacc528fe4790a4ec0c609669f8a54fc892792e1f8ff1726685e9d172f)))))
(br 133 (k 3 6 0x971924da3a4f986c7) (br 129 (br 103 (k 7 12 0x23c8796b41966619acb5a1e4796b2ef4323d3d3596f4b14b5a92e25e5b8789d648b5325662d697c3d873b082a0d3a4693e12eb7886b1a0c88c74b5aaaa5a769f5a8834d51d4ed2f102c38783ba7497649ec2349323d6a4b90a0eea5a15b2ab) (br 91 (k 3 7 0x43d051dcf68526cc9) (k 7 15 0x2c68629946c1c3c3f044ab6a5a57472d8d68f47c4ec8f52a2a60a7d7709f126a5a770f4aca3a3dac4d8a5225772f16623e974d9771705b2148d8294225e4eaed054b91fa59561028d2f49d136559029722a498935e9027b3061e0f69d28d92c3))) (k 6 9 0x9faba27e6a4daa41ac7b5cc5326d52c30d62994329296a772f13a534d83599c53474b88a691d0d26c716aab))))))
(br 146
(br 127 (k 6 14 0x2642b25a64a7eb1aaa959832f64caad0c2251a225423b99a4aa8c9da929696e5d97adf12d5d97a266974fd92db13b6f946cf) (k 7 15 0xc728d331dc4f63e5b844a57170836c92f225172d8d63b9bc56d8b5acb615a9635b3c8fa5f0b63855cb73b9129ec7c8fa5a6c85e3b912cf4acc2a569eb332f55b4cc319e1264fb34bb34c3da7a44b3d1e23a41ab645c8d2f23a41b3cbb4ad8edf176698cd34dbe5ba4e6784bc9cd333d56db))
(br 80
(br 97 (k 4 8 0x4ac914e91f639564fc0d0b) (br 109 (k 6 13 0xfe7b2dcdf09e9b3871b32f254816f93f1ee2e5bcdc0f6df4dd171bc6f8f72f5da742d92e4b459264a9225764b57a64bfcab) (br 111 (k 7 15 0x13f492a44f8d597a464989a9168311a9127d234adfecd083548e64e8feb7126454896aaf40feb720c936ab64bb1aa454e6a59022057622297cad3b0e64893a4b5ba46d3077918eab19064f52b20c2b896bb455fec7) (br 127 (k 6 10 0x2921c4fa968c9548969cc971e5322252b6acbc4c93d4ae5e3f12b22d3b9e9922748d5da2a48e16a30eab19064559343) (k 7 15 0x2df8366d763586bb59568f8ab3fcbc53c95aaa96cf4571fe5f3b09ead72f1acde8fc5c930fe52d2d9f93e1ab2b56cab1ae5e13b64cb79aa9281d849fa073d53e3e2047f16c2ec7940a7c872dc81a5e5713e3f9cc3987f27c894fe7a22d3f99a3ed511a5da762e04ac7e27cbd1f33992ab07f3191295c5d8ed327e51a5e1fdaa4e83f1fc5266e6483393a458fe56448ff2f6393f2254f4f46ae4ca7cbe3f0b)))))
(br 152
(br 68 (k 6 9 0xcf3fcbb19edb0d9959b690a0a2f4ff31d2edf1b6818b6c692d4447740d3e6c8df31e5627d3337c8736d76d3) (br 74 (br 149 (k 4 8 0xdb081a3aa4cbd0b63b4cdf) (k 7 15 0x5848aaa26c939366c2194d911db09ff8d5557158f522d4d3179646d99e4e4a9366c237cdb34f5249c5e6720a7516a469a6558724ca7c48ec28eac63a8d32653f9729691a0a1b70525d4158cea1e46a9fe592653f3d)) (br 50 (k 7 15 0x30c6ac744ca7cbb13abca2aa8a163355142cc39c89d204994f9768e9b3851aa624c4aa6aa4f9769c9b33d19a608b5549b3612166da4e7f9bf2b17a4089d2d442f0b49248cf31cc3274cd304bd0f4f21d49d25c8d4c9b271) (k 8 15 0x58d3947434c92bb364698df8e9fe25b3958cea1e4994f8d35d9f4548b534c973398d5e51525ad942d061e4392653e182492a4d95de1419cf24c9394750b454bbc29b24e549264d9aaea420c3d4749f13e7d3c84116b39249526cd842ed0b34d8e31ce60fab5264c12f50234cdf6a86396e6a97a6dce49f7f83bac45ec5551625792a4d9b08c6a2b853646c93355d496442cd3639aa559fe2ae81ce4a9366c22f0bb4c8721be8327cf21fe5d9dd526c84f9e46998666ce4bb364e20ea7906439264d92a49a265552a4d92069f9b690ce4415321c8f275132549b2bb209630f254d5496a2339364638d36a89f7f9dc5d8ea4e4a9624d9aa8bcb33d18e9f96e28dfe49cff6d840d493651197a16c7698a4952b534dbf2b))))
(br 74
(br 158 (k 7 15 0x1b2848f281b4c972d436cc38292e6996a4149752cd348c5e590cf304c336e0a4b89daf690a6a2dc7d4940da641497504d3b8ac67514155881cbcb169a166d9be7f8ab61a442d5be7f9b65b9aa60885c7d03699869f13b4dda197a7e3662e8196e93a167f8b5365be34cb76d9872b) (br 176 (k 6 9 0x2168eb4d412349723b052d433e067f96e33c54ad50525dbe6188eaf4b730ccf6d844c7d03365a755) (br 149 (k 4 6 0xc73fcb736cdf0ab283176ca06d3) (br 68 (k 4 7 0x25d0534ceb551569f1b71d) (br 32 (k 5 7 0x11a5a9650523ea8c74751aa6c98636e9e5a4a95263a40d112f4eb55) (k 6 15 0x22f6f204c7354ff084b4cc337cff8f8a981a225e9b224d112f4d9d4899364e2651fe6a91f24d112f4d9329647fa16c693aad8c3a899e6c86a9b2d310b33e724fa3b052d69f49))))))
(br 68
(br 170 (k 7 13 0x48a74a92c469a0ac120a7fb244d4c74ea4254982651827f9927515264a343fd2e6496169b3433d02ae9529a956d50ff67a165d89d23475354cd365a63fcab6d90525cd36f80fa6f032ec468ea4e9aa669b2d31fedb20a969a6dfe6855b3cbb36cdf1b26499ad3dd8d337e5749) (br 176 (k 6 10 0x10349d373fcc737c6d9be54cac91a5b6326ac91a633cdb648d33fccf37f6e615653571a22ed337e5645d855d469cd6c637e3b49) (br 182 (k 5 11 0x6995682cac91d8c4099ac91921b26697ac9b292e1b2c9ba9655d4ea1b2d36a92b4760b49) (br 188 (k 6 9 0xaaae85dcd5b2d3474970cf9aa3ac923b051a62bad348d059585bcd569935524d555b655db18d3156db3fd933d) (br 194 (k 6 10 0x34c8eb24699b32d19e6d9ff3523a95c1469a0a46b546392318e794b6c61a6a5a478b1be794b50595866b4cdb3fd933d) (k 8 15 0xd324296a0a334bd9ab8a4176ec911164e34195a64dcc73fd9219535355576320a9a9ab1d1b612d32b65a66fcac55869b34bd9a866b4cab475aa334c982934829373fdb7648c92aec63563a42cff36cdf959f43562ec59be6d9fe9b98e31663aded348c6098e6a93eabb1855a6ed336cff648b7b4cff36c91b7c6d96e45da634dbf8b1ff5b95cf4699214d50520bb764b1a4b54d3fd11b19353563a36cd337e5622255a3ad54d4669930526905325631ab1d1bf2b3e8c5b4cdf3fd3731c69a46304c735557630d9699b67fb2431d17699fe3fdb61624e9aad36fcae7b91))))))
(br 127 (k 5 12 0x48e725593b24d0628cdf95b1c28cdf63aecb7132d525ea1b24ad8f69da1655992cf17667992db) (br 109 (k 5 9 0x67a3c5aa745b8b7328a916892408df66c979789713cdc3f92eab) (br 111 (k 5 10 0x13f67cdc9ba46cd2ecd92744c9b2d513b49b1c97) (k 7 15 0x9d95695b1cb7077639460d74b4ec7b18eab81b3c4ecdebb09fc5ccf47e9233c9f22ed547c48c9f5daae9fa568fb78b7c7cb75594919e919564ae776f6384fa7f1733c81987a4a6b1fb088193e3f9aa63c5ccfc58a4abb0b52d3b16c9ca5e4b13948aac9f242aa9b2c92ecc5af6a59776325e4fd6e63cae6ed3))))))))))
(br 80
(br 89
(br 111
(br 93
(k 8 15 0x5243d857408571fe6e4ec5d2f1172572f9ba7c8bbfc4fa6649d675453da985256924a12449dc4f12353e125495d2f4e844c5dfe0653fc4f8727a98cbe6edb27a958ca4dc48e7a9bc5c4de2f3b26e277376be7b2f37896a96aed3d2747d3726eaea9e44c8c47c823293644c5d262925acb55711a4e96b5120b652a2abd6d157fb1c9da461dc3b8fe81a982c62ea50ae40a4cdb9b92f4ec52c5c26cfe3b91215cfa3aa4d8e2c420d4b529ed72d9)
(br 79
(k 6 11 0xc33546ad248919a7f89bb353339aa65b97a1e489265aa5cac44e59a5b97a2c5a60f2cd2dcd3b48d55a512225326197315)
(br 149
(k 8 15 0x8d34cdb29ac324a4a9aa4f55f18f234dc9b90f06172a53572e19c753f815d8eabc8d5f52cd31b737b7989574c3b28d524a4a94a9a9ab2352d2d34eb6b10c345cff36cd34e8fe275133318e355494962e5566a26c831aa4aaa6c3334378b641b1e821aa6698f4154e961aa5ca4b172aa92d5cb718e669fc3556e669ae464cc8ba7e91ae435a765ba7e91b1ccd36e6ed9097a7e3fb1c3e9ab579189eaa65bce491d866e4bd234eda715)
(br 72
(k 4 7 0x13667619a69d17a8a9b3370d34ea2aff)
(br 65
(br 68 (k 4 8 0x2068b9ac258b74b0f25493a7b22c81dfcdb) (br 59 (k 3 4 0x13a7b13a3fa2cdb) (k 8 15 0x48d934c58d116bdc7d5b4ccadc544e8ea3fa2a55d2f49cbe52cdb9b8a9d55ab22d4b8f89d24d1547f1b3d13d5ecd6a587f459b77f16e9389ea751f45483711233fe7aa58cd364f6459b76322ea59166d8979aca596c7b22c97dee3eb382c22cdb24739635b24e63e30e2a54d233fc8b2a68ba06aece4db02cae927b1e367a27abd9ad4b22cdbbf91f454d9b8e5c619fe5ac6cadd9b3d91616e939ac7b1a6a0ce6b6a59b74f)))
(br 51 (k 7 15 0xd6a5936c72d46a94b40b0c44a668ab4c6194f26c918daae92b3d5888b96c6f25c3792f055044fd2f45a77234ddb24dd41495234d62a246d531ccd8f9412e537544d99982bac51569ce4639a60d3334f7610d33dcf54f0de69a2c9b8de69a6c8fd2e7363) (br 58 (br 177 (k 4 7 0x4cd150fe4db4cdb0d6d9112bd14b35936c7) (br 184 (k 6 12 0xdb22a328c74d8c334cd59e9e426cf2290b13c8da596249cda44b9a6990f66a8d58fa66a90d531ec2a7936d9) (br 191 (k 6 11 0x9da966d9366a86526ce23654761137251b669abb3d11f4558e5a8b748db26d88bc0c9ed6c95618db6997b55) (br 198 (k 6 10 0x30c7b36cff10227b8b5d58e205aa6997a4b0c336cbd4b8b64fcdb91abe275a7b718e9883ba673f57c81c7c8fd9ec23fcd531e9e4cf2f9b) (br 205 (k 5 9 0x31cd56ca2a8fa67611372504eb0cd34d83fc7d154cc8ac0c20a56c22552f4551f4ce9f55) (k 7 15 0x9b13557495208da36515c59b699d844dc94549a6246b1ae92b3d12f204954e93d1947753c891329b6386ca0495575aa1e4894549d698895ed54456aab6915a7a622dc9d3fcdb354c59aac39eb2fc50d94551f4cec2b68a92555d9e89d254b536cd9102c31025492aaeb54bdaaea44551f4cec22676b4ecdb2244ce76b59b74f1529baa8c73fe4a26ec72d4db2ba36b4e7bb7)))))) (k 6 10 0x276919271f1271511f4ccdb076c2264dba78cd2555d9e936b118b525336a8da5288b1949bcf52ad9))))))))
(br 109 (k 6 11 0xf7171dc2747e9ba5e1926f17717152b57f842d7669962ff4ca5c8704baed329f49c4e9172549d6997ab7) (br 127 (k 8 15 0x1150bd4bc2c4c9064b8eab1274418ea489fc2649758a163fa2e42d6a9f135b4912a488fa1693132b10de7f0d31e5325a9d67223e55ce6c6274771d46b1fc931323bc7c4f67315225062d4546de66a06b2ab6b11fc930de5a9564b53f91c2e5606f28cd70b22592c712b3e8224ea41889489f5a647d154cdaa5e9921cc9728ca532532b712e3f86f25c44845a64564f47f571165a89722d3225c6f2587f2f2825aa0a47d6596c6c4ae5e26eae8d9c4379321bc5f3ea8d8ebb) (br 133 (k 6 13 0x954947f22e265172d47f9f8438d622e84cdc471f9163fcac2d6ab8ff2b5fd553266f3d97b1c4f52f2258f1f0c9a7f179b9569f) (br 97 (k 4 7 0x12f47c978be475354be3ec718e58c5c9f) (br 93 (k 5 8 0xcd89625f0629e95cbe766f47c3fa3e9309bcbd030f61ee6e66963174fa46d3) (k 8 15 0xab3f8ae9982d455352c45f979f5250dd091b21fc3fead835ba664ec5c3e9164c949495030b09129eb55a70a537a5c5d092656f1f0fead87f53e5e22c8bcfc4f27a95cbc3fd3db21fd3f4486ca7a5a8f27520d3a282929165acbc2de5f4f2473f8a84b8d645a97172124ca36b72ae3e27a58c5c1fe2f4f2564d9123667a4e9621bd4f45cb53f858a65172d6df2f25e5b96956c998b96b1f81b1c1f66e4c89953d254243bad63e2249b14a5bac62e9f)))))))
(br 105
(br 93 (k 5 7 0xae338ee4bc0c136814ba463b81b4ee40c8dbf17) (br 78 (k 6 11 0x61add17206958c32d58e1ec878ba0c2aaa4ac2975de2e45d6e47c745b87b41c3c9aa7a3290a1b5694f62ac9) (br 108 (k 6 13 0x1f52343a760865b1c4871449748d8647616c718eb7206a4a7e9aa66ff097294670d5b0a4a9ec8e72418978ea5717) (k 8 15 0x2a22c89b394750f20c95a7eae97a31cbd1572bbcad22548b2d4dfb089b5753f31cbd1beb9cae624fd2b92c544567241a573d27e95a2f33092b251d63822c773f91ec7958971eca58bc2c5e9174188b98e8199c63c3c36a0c593b8418b2770e8638572b68accc992cce48ba0c63a2f1d29861abac74fd033321ded3359895d0958ba073918e839e8b793b42cc39f85b9fd0b9ba9ec7029adc9922d253fcbc2652530d6e99c3d171465bb7e562f536b1))))
(br 127
(br 85 (k 0 0 0x0) (br 93 (br 99 (k 7 15 0x9d2d48b125102958999aad445b7d17bf86d27b6964d5b53515a78968da7f22ece5310345efe43ece231053f86d3e837a94992c50a5a91a3b0339f4829fc9d2d437a14a6470de92a2e455be6b0a23692e25d2683) (k 2 3 0x11727ca9)) (br 91 (k 3 4 0x18ea326c8b93293) (br 79 (k 3 6 0xb58596249b1cc9) (k 6 15 0x12b06c93a9b40c2d4cea4932414b55292e9328e722944d9b6564154d2d44bc8d151b50611a9312695ac4d987b1c8ab5451a2ac9)))))
(br 111 (br 100 (k 5 7 0x10a9d29431d032f5554ec54939152958e4553e2962ebb) (br 106 (k 4 7 0x22a41a1ea326c2732343db28ab0c9f) (br 108 (k 6 9 0x216c74bca4a4b170fa4eaa53513916f2b6194631d2b26b171ad772309ac549acc58626d6e2dcbb9d8c391c3c5d93737) (br 94 (k 4 7 0x116b127d0f20c87a747f) (k 7 15 0x27d4b20d230b206791cad552545943d86519364fac4554952d5865184c66a4ac551f4ce1e22e54916c340ca341a744d9fc918671dd235493e051a8a3e9ec8e2e06d3b9072313b87a6e20c8f91a171525e8b89f2166e878ee4da958ebb))))) (br 93 (k 6 9 0x13a4f23c47c3c9f0fa1f53e4569e9d87d23e5e23c8aa7d6a13a971b487a0a64c55862a24ea5e2ec7) (br 85 (k 0 0 0x0) (k 6 15 0x1362751f0f1269d94697852a4d322756a0675449d8796a64c555b1b447a5d8626ca55de2ec718e58a7c1b5324da2e528b14b487a3e47a744eb2586b7)))))))
(br 92
(br 111
(br 100
(br 103 (k 6 14 0x1028323c968ee88a7ca507e2aa2e9d0c742ae218e85a48c752971524974e9159aa4222e8a932854093e9b09f4d9ec26ca58bb4c25d320f69da5d3a5289d2656e1ed3f03) (k 8 15 0x494c723c9b294214711b49927c9b2d52e27cf6918d328d130b17a206908da8529452af513151462f5a66193618c771b4d314aadc0c1dc8323da663af63e272bd1b45c65b492aa56c7da4c44a4c76162f2a1a3f355543e87ea1a3ea52d67a40c8547c51a069581d45af569564ac92b565395ed553d8aa7413b15144891368f90e3ea958e23c42a8c99484da454a54d41548752c5d2123c47a64529129b4583da8c6d22c891f48d26d0213a369134d2949dc553ebb))
(br 105
(br 93 (k 6 10 0xa5b3c8490d5d3711f5289b2d4a567a471722e113174e9dc3f89927aa527622118268fe11c5e3e22226c7f8fc5c7e26c672d8ada74eeb3) (br 135 (k 5 10 0x4ad03294bd13b30cb7818c35ec5495a9281d6c95ccc48cc39aa071f07b20c6b5b936cf) (br 149 (k 6 15 0x16695294a326c52e343f97b7965c4ddbd6527697d6c4ed5b5b93bb3a6f154cc26e4b9ea3a8aab699a74b386e478aeaba2f0b) (k 8 15 0x12a4eac64db3c8ba5f1f26a90c548bc2c25ca526d9e30ccf4cd3d4e91785dc49185ad45796789b5449a16a4ab3e7a12e5ab3e665cd3748d3b2f62a25c7d29495081a5c95468d24126c46a645eccd6214b178582dd259e8c2cf11a2f65e61a751542d073919e8a82bac44b5633d4cd1511e4b94acf9c99c4aa4a4d89911a4cac49da6e3e27e98ac6662dc7f5ac9b2ab3b8a88f12a971674b0d512c858ba6a59a229b6795122c5e8ee4d91640d2f4dd6633d338b92d3a4853f27e67c5e171d))))
(br 90 (k 8 14 0x7940d6308343d871f28c48d3f8aa2e4b88ad552d48c7363c2c295362956625a81a773d42d1547d869d0f691a2a1363ba944e94b2313e4ec544447737acd8ebb16319cb2a9298cb49dcf5768a91785b543391e19d0e16c9757d4b4fa1e204919fe8d08d968d23ba229f10a43a9447a649d5d8c745c8d23c2a8f29527c9d09eb1d174c93abb4195b1068eafab3d2d3b43e06065b0a9e4de7b110823293e4d11e5293e5b40c475325293a4f9dd66cf) (br 135 (br 93 (k 5 10 0x23d1a288b626c993289d28d06c70b128c9b2958f350a54e91f45aa46aa2a3b99e9f) (br 81 (k 4 6 0x31c63c54bd2069db5463d6d33) (k 7 15 0x4d55f54c67c7499cbc419aa8b11647d153d99e116b390e4c93e63a0665104d636533958b1454a7b646ccad1e2a5832766cc54cf29b0c818972dd034aca96193e0d6d91b39756c9dc7d8e1e46be5e8ea76cc9fe8ab1c3caa454a7d9e9b))) (br 145 (k 8 14 0x45cc74c9524eb0c4ea3ccf2568eacc4948f548a9599620ee8fedc90dd55f354d9528c34eaec61859a5487234458f6a56c88bb0c43b1d3a2759e31cd52041de2e45a9452acc8f24a24916a911167a757633e160b721ea645d376a8b73da3ad91aabb1b24ec550b51a0c5990e274b7294a94184191eb32a4b145a1616e8e8f643b650b31d46791665197a2c4611fc57619326784ea7a8a8fec333d0b4193930ccf338d90fe8a93f8fb0c5e47b6c9128aa8c22d3f638f6419470b33e3a97) (k 7 14 0x6c8f68319c26d6e8b9065e9463dc749f04ed55068eb3c6c8d94f7623e93230cd92b27fb3eaa2249f0da44a929b2648b365aa5d49eb3c9e912d508fc5cc75d91e4db65495289b33c6d2950a47d3f09b599524fb3cb12f458b0e4a295352f4cf09daa84e936cf3666a9290a52a0c20ca96799c6199e9f0d9444cfaa8b0b0a9d1f66a274b14cccf42c752f2d))))))
(br 105
(br 91
(br 78 (k 6 9 0x1172cc4a90499ad62ce2e771319799e5311753f269f8ee59cac4a98e8a9335e89981c3c1ad8e90a2e47d3345d7a818994cd173b88ab1d212f51ec9) (br 108 (br 85 (k 3 7 0x8f88e4796633a2d25) (br 71 (k 2 2 0x137106a5) (k 7 15 0x4490b1710ac72f40d625a2ca31fc81216721ae1e1fc97a2e5640c572f47b41a9420cf24497a1cca31fc8123e3da0c979023f9072b52acc3e8ba2728790659a2c87a1d4a1b50ab11799c84192c8ba397933a3a17a8b4385e8fb3919c428fb1d3586b4ee6e475392256697))) (br 103 (k 6 12 0x1fd5b46c6b0fe608f2952ac8f0694aa2245e06970255068d92c6b4c87b0de4ca2e6b4b9035591e850ab4ab54429031ac8541a1ea5) (br 88 (k 6 12 0x6d11611f28a2cc21dd033f87a369050f50a950ee968c745d0aa320618e9fa2f4f10637a250a9712e27a98d74b32763dc5e0631d1740d0aa5) (k 7 15 0x134c31324bd3c59916529566509b3d12a77085294992550617a9723c9964a1e89166449aa5290a167354863e0973fb06add74978d28ea64c3818aad3d5d4cc97c957a11295594a521492af503218ab30c5328c9ca648f2691f0a54f53261c0c92af4ae26247b54a51124aa14255564b94a4c987031125569e9ec7c2aa90a8e98a5ca544af4c22431f08941a3a64af4d715)))))
(br 103
(br 129 (br 139 (k 6 13 0x2cc7f2c29e84c99c7f1dd662cd8f3b06c2b2d66b06ca5d0633867b18978e9ec1633b418f61b52e4e8eebb176a58d6c3) (k 8 15 0x173156ada367724298a253d21edd912d4ae64eec251e7a29446a64a630d745cc77648972ae8e87dac5892e31c9723d4a0d6972ecb3276c18f68f4c8b30d89ccf46ad544bd845218e992cc6e5253547539277212283dad635ab69746c8f12e1b8ce3baeca6273515f567565211324aa0a52d244ed54c34f09e8ee99438b1234954b91e2ec4c4ee32a7a9799d0f5593ac303baac8f20e8e2ceee11aab2cc8f1b8b3234c323c9d2550f43887294c323d8eb5)) (br 99 (br 135 (k 4 6 0x9da3e96a64358ce37b0c4da5a87) (k 7 15 0xb30ba9b25e294b32d6922147d0a48d2952d2d53214c77c58992544a8ba9b4463a5910b298ee599361ac34a6cb38e92c5552d23d2f12e7610f2f14c8f2d845532852748d4d8d68313b42c308daa58e68aa65251ad1e2646b4b8a7a3c875283bad46d1f4a55981dd1f42a6421e5e8ec944c8f28d27536c906b4396616c6b4788f2cd4a67)) (k 8 14 0x11ad51765590e46ad4a523a4767619d0b8f833e3d5b21e7709b30c8f3baf6b3cec2ac833392e9bc7c3550621cab1dd37878ced99a93543e7e9523a3f90a1dc7f234d51473b9926d2ed325a84baec7d4e841aec6b1fd4a0f2d529430a14182971e51a2648130c614293ab58853d9dc428ee6d4d808ca54ba0d6351c4bc746704bc7ca541a3a9b4ac5c6493a27576264b54cd5d48464a3b3f9b8419dece1371136477438d91dc6ca22873387726c9d294d90ce6ca562eb3)))
(br 99 (br 133 (k 6 10 0x731fc3b22cb31dc2b8a52ccb51fe924c8a52c499959649b861a2f851865996b2b9f91e8fc744e9462751e598a323d12c9) (br 108 (k 6 11 0x45d74aca734f16658c965e6f0adb4f2f45a4a22d4b2cc9b91a1c234bd08d36a15364792e10b0f12e834e85913b1d19d46c31391370f20eba4e483a7bfc246674ec839ca8e8ea5717) (br 143 (k 6 13 0x9d12f8e84db250f14323e8e5cd3d978ae834eb0c4b9664193aff1071712f619ac419669e8eeb1097b262e41a1e89) (k 7 15 0x30c2b8de43986832724b8eec908b294fecb82c90698af44b9073b40e8e21f6153c87a270651c7729695af48b9fe87c0ef25ad3b29435d1ede23a418ee97224b3296ca164833fc43c3eb61072d187039eac4275867f8aaa4b2315c9e8c992bfc9f93a58b0e7611daaac34f5752521ec35e83fa64b50891fcb14c96aff25e4796287b0e0715)))) (br 135 (k 5 8 0x1dd36bd09d5ea8c6c8992d537032ec2adb219ca332512454c94e9038f83bc0d768f) (br 143 (k 7 13 0x4ec6713a7b2ec9f8f70b07e1be864de5e338f69b0f6bfa5e339ac3399208d1f8ce3e9b26f5dacc1ec6727a96d5d2f29e9ed0c73b49828315659a2e2068ba0c45d074722e40966bb22ec94b84f6729722f47324ae45c5d8bd59a5cde12a31a5c8107f4dc5c3062f03338206b12252e671174ba0c85b24eeff12a17664906971dc67a787f224bb9296a8f) (br 71 (k 5 10 0x339fc89274266baa78de5a8852d5169285721c9759aec8197ad9) (k 8 15 0xd92ed0b0ee2ed6551d3d42e9e57d3d4cefe1766b0ceb3b79bca78c34190b12c6b26e3a1dc812cd762ecf67f0812cd7653e166ca669e8bb42cd94766f2f18b6f5b22753328f0b8e9933f097254bd5889726db228cb31168b96685a5d062750b6494f1034ba2c4192e8103e8d68b4b903170b52348b26e06889034b8b6b35d8d932445966bb20cde22d3d4cc22d2e51b646c842a5d629522b21116264b14b9174d95703338b136418c7b42d2e83206909064499c85b24ee12e994cd4942cd90ae9b8ee51a2e45d662652e832065599c485354588b8b9311ad022062da949759aecfeff)))))))
(br 127
(br 93 (k 8 14 0x4cd250f64793252937172ce87899cb4ab43cdb03236234b52ad1e4daa44787f23e2e9bacc91a1e2cc429328d20c3294a5550a4853d8ab2497aaf2325a8dc3e9e11f24d666793b98cb43e895cf4b14690b050934189359c8c25f5196c3e4a0a69720ca314a92b244b99e59c144e6aec9947238b88b46c25d2b3e8672651a42c1428d2f4188e59c8eba24c8b2144593a4f9f4438fe4c90a9b0938a8934b89d14d9367a0c55d934bd1bbab1624d060df2f2350b4cacd6ac7) (br 91 (k 5 8 0x81c3c9b2cc8332433c854188327d2e136831e49ca5e4640d1533cd98784ea6ca32cc59b3d92c7) (br 89 (k 6 14 0x2da0d1b20a2370528d064b84999e835a8991748328d6391b1c13b055567a9196a85cac49465184a540d154499ec92f4d53049f) (br 85 (k 4 8 0x1dc8f5a8cf03484c106b26e1ea9) (br 81 (k 5 9 0x1319d87745a4b0527a8a9272310624d258ac3c8a8b2c916b495930b) (br 79 (k 4 6 0xa65aa1e932169b0a64d92683) (br 99 (k 7 15 0x87a0a96b6498c549c9931f20a4b90687993791056c9135d05367c941fe3e67c5c96a1e3fa0a990ce959064ead413a8b6488b35c2c12e99574b52da768da564d8d7030ce19e6755e0a19e858ce995a8971439d8d64dcb5052aed5c8d7158d1b4181bcce46d07052fe8fd2e8e2630520cb548e56287153644cac61e93) (k 5 11 0x4b8ff3906b54c3c07b16d3a973660687896c0d1e8342c41a362a499879929b))))))))
(br 133
(k 7 13 0x59d4b16b3749c97474a5963a7a6693c8426c328f6771629f2965aaa5762ed334154b61c5c2752f5d92d1543bcccfe93acc598ab25d3e5f51148e3a64cfc4f87f49d7624b614f4894551e22a61aecee31877398d613a82aed1d132c95984a94a82c5c9925f2545536c7)
(br 103 (br 129 (br 135 (k 6 12 0x9689d185153b98326a98c554713b1d4eec21767bb9ad4a493560d4728f3bb0897906bb2dee733179095356f2aea272e56cbfaec7bb9a641264cde48732ae624e7b4eca6c3) (br 100 (k 7 13 0x7d2651722e8d09e3ba2a5f567bcac2b513e55a5a5291ab09b4731e45596e8517920c414c961998992962e53d611dd155aa5c19c871cc774c9265b93e1dc735286d234a559b1c19c5b3e91a428c727d062ed153b8c60ee970eebb3d8e607631d3d611323e9dd269d) (k 8 15 0xc32a4d94cd1f147328829e96122b4f156ada4f932228ed9c97a9eb0a7b3baaad4474bb1acca194da275212a8bb428bb4e54a4c44293539474b0a92c2a429d11d276c3654f56a272b53c85866a9d1b4550c23ea14a51354853ab2a7ab54194f0cac18f7171332d54b2f4751a27e7725cb727b2755cb42285dcf56a16b436bd8b29a664e5856187b62d6b46c9998625e2e8faecabc98299473bad56b574b5ab74f16b3d976a5c5d3309d296922d6c249be8ada9655ce455d554716a8b98699aec59976558aba3c76ce1ecab46d6f05))) (k 8 14 0xb530c9b274266a68e9aa364c112e42c94994d88715d2709b52db28da768fa5d86494c34dc8fad4975583d982770ee932249da5a5320c5a982ab02eb3a3ec326d3f3506136460a371f4b64a1dd155a88ed86664d446c74612f2308ee4ee2ab52c29aabaa4ccd2628e9b90f1b3049d5d92721c4fd73a393b8a94d864c5614d54910ac30f6529bc3d90a8ac9536a9041ebc2949f5de65159288ea4c8727ca4a5a3994c277328a9dc835a88d94c774c94b12cbb1ad7312d5d92d8d94d861354b75e20471ccb0c8ea469798461c555d0c18aa6536c7)) (br 93 (br 99 (k 7 15 0x26c5b25c831fd0f23c64a5a87d3c25ca5a7a7c87d745249923d3e46d671552d43e5eb514a47c7f23d0f5a93e2d5053ea4c27c57a790f27d6a97cec59951bbab636885449375e54b1710523f2d43d2e4144ec3e2a324dac3) (k 5 9 0x25c4d91e2a28a9b25311640a6d2f0f0c2ac29ecb505136c94b98317)) (br 91 (k 6 11 0x97324878f35d0964d9931723a4f88ea935f23f4b11c4fa5e0a27695c555151c428b28fa6cb093695a3e1e1369d64b0cab) (k 8 15 0x2634b4ed471b24c56758a3e9b14651d1547d2e5aa3ca3aae4d91e1371523d264b87725e3e93a7c5554727d2e5a993171328ba724d93b59c41936499629930c60c5e0a56d4b51c26e8e9927c6cced2f0f24b89b8f962c387897a2e61a631f276a8cf65a56cc31b44da9461c55922a6959864fb0531294b4a6224d2f528ff1f0993248d4198621e9bb052630c938d91b59cff155ab1c1952e4faac3399229449a768bc15372d4c96388d93655c7d3eb3))))))))
(br 146
(br 111 (k 8 14 0x11f14acf36c67ac4c32f419eb745d02479fe63858952c70a596952cf30ccd2f51b230c78fa2a204c76ca7a2349f1125893ebd96a5c294952c59e999b62c4a56c8c73fd6e1f4db3fca509b54b1c2948363b64b15d986224b14ec6154fa9939554b1b087163b651f4cd9b0527a58d514fd2d9c92b2668a96732c48bdbc9391c43d4bc652482cb3c48a4c49926920ee32b3d331031f2555218f1f454f2b512e0893b97a96ac5152edfed3) (br 109 (k 6 13 0x8d91e8734d674fc969a624d2d26c96af52e2f49343ace25d1b216d3237673bbfc4b4777fcbc5591b2adb24f65b2710593a5eb713f4b8bb33dfe5b9574fd1f17) (br 127 (k 8 13 0x55d872dc61d129aa5d171390b679264fa4a89744ac44bb3eb3abac3c2c5b8b63ba3f1523e5896aa483b9270b47c38a9e4aac67223e55ce6c624d55455061570b5265648ca53343ba3f0b112b28d68fc5592c7096a1c9745d7a8f8b647c5265e8d87f2d24c9684d64a2496a36269267115142e5aa363aec1f592588ca5a8bb46d338f8d3113634fc8d83f28d1b96b1c20d8f1f5dcb616ed31929c96e41b1d3346cee2ed26cf) (br 97 (k 0 0 0x0) (k 7 15 0x4192d26c5d3349d4f14b2ad8e93c7c63a667710eab92e5b84d9131f2762de9eced9e33e3e8a96c26c894ad3d4c99252d1525e9fcad634e54a1f5621635520c58cad2ad911a589825a9dd8e11d5b93f1f2cecf18e6796f2f558cf0c79dabe61cc79ac7e36d3)))))
(br 152
(br 68
(k 7 13 0x26e27c8b8f841cbd3747d8ed342c5065a5583b9372d97a9f0fe4392ebb69bfc42c61a08d5414d32ac6a98666137275a6bb1d49f4748d2ad32cf17a4459e554cf2f45eaed2b7fb6c33cbba989d2ed7a2f5b695a4233cdb09acd24e6daee0a27a99a2a9f2ed2b69858b3441aa24ea4696af4d327d2edf)
(br 74
(k 7 15 0xff34c49c549d1864993b511326193e8eb3c61c2c48dbed916247c9d4550b1035a94acf3c89f23e818ca38ce4b1624bc963592c888c8cb5548d325c2a49791a72df6cd8419e6cb4d052d4b233c9637cdb25cb733867c14ea33cb74fa6c619b6678b525cd36f927b89fe34d0b444ab52d23416724bd5749c69a0b39338aaa730523497504ea2acd34fcf41b288b1cc397a16939b64f8b56f9ff2b)
(br 50
(br 56 (k 6 13 0x156498eaa53548d3049da492431c4faaa8eb3d6a669825e9e4216c734cc315558cbbc2a7acf5a91a1a6bb13d8f8eea4b3c936aa643a9826697ad9) (k 6 15 0x19d492ca72b518e4d5215a9e4292b52ca048d0f29d1769910246a924cb549c8723cb3463a2a5d90367a1616ec77f9b6a91a66d9fe85976c10df42d034b8994cda6d9))
(br 44
(br 62 (k 7 15 0x2c49911685ce51d2ecd911a4b92334d2d4de725d87334cff3553f971a696a465da3a4f863c74c39a691ce49fcbeec304b1ac91d34c9fced1f4b5039c897549b3610d931c81264cd305a63c8ff27d1a4b8c734d0b36cff5aa6c18eb0ad4d5264b1306b23c867aec63d555255c54aec4ca7ef248d050ff60d57a9a072d9c9b33d18e939b64f8bb364b16f89ea46a896a85b1cdb305ff2b) (k 7 14 0x1592645e96a3c932a4d54d911a5e8c75a93467db49c8d5416f25890352d058a88ab1ab1d65392643a6c8cd2f44cad458a349b970cf1fcbbbc91f588b5636162d5792662a6ce146097a4694a589572f62a273153c8794e6f26cd842c4c1ac9214c896ad4c9a94cd9c9b33d1be4f9ff2b))
(br 38
(k 7 15 0x3fccf31d6a3691a6099a3fd2b5e9e4390cd24d2427c7526d2b4f56a16ac736cc333c5a9dd3a30cdf33daa991bed916a18667c15352429cad4aa96acd304f22d481334c1a489aa0a9cab2b11c8418ab3526a61c14751bed53053219eb516b155488a9824eb4db27d)
(br 32
(k 7 14 0x8e8b54770a2d49aa742d2c4d59e9363fe569906153a8a8ea815a92419b395553d41a568e9e4265768ea72aa8bb26439c2a574913a5eb646992e33cb78e8ea16c8d34cd925d7616a491e4a9366c242c5496267a166cc741c9b24caec6ca0f0a12edf2dccf3fc4c9526caec6c9d53640c4c8a53c872549b28313222d526caec25d321c9d67a1b2619772f42cdb49c5ab7c1dc932a3035258e6dbfe567d)
(br 20
(k 8 14 0x13e79524a4c74bb22a82ce4d92724c8f26ca6c27d1d3c95d9c9b3a91326cd54274613b8fe5d9621dd494b5112f616264792f62a275b38509f2ecee888cf2d9b219e5b27d1116a4fa3a3f0a90f63a4e4ea2d48d294992c53e304b12a576773672e2d437d3a5899e859b31d1524c9b2bb09d248f24c9629f20f0a7d0673ba3abc9559c8bd6c8294ee9f20ca925a8fa0739364fb61014ad36ccbcbb42d8e6da4e4f9574bd512d48ab4dbe31d3336dff2b)
(br 149 (k 6 12 0xd9b7ab6d397a16c736d2727c1524caed334556a55cb769b7c13f9ec14ab1768592723639825e9b6ff) (br 77 (k 5 9 0x5296a9913a3a933491e4d911a6696a608b13053227cf233cbb549b27d) (br 23 (k 6 10 0xd319e859b31d0f21c9329f2ec969a61b6df8e8994f8a95de5c2c511305324e47219f5511666ce4bb5486fa0c9f3c9b33d08d2d4cd3c902608b11c8b5549b361) (br 176 (k 5 10 0xea04455a94a490ee1c864296e2aaa723a83ea7c1e874304fa0ec74833b9e43baa4d9) (br 194 (k 6 9 0x554a936481ce4549b2bb1329f12334d9e5b8cf1b2df8e8ff418cf30c1acf2a4932df4f86f924a93657677) (br 212 (k 5 8 0x11d2ed393644f8f224976576726ccf46a8f22495d9c9b355) (br 158 (k 6 15 0x19e710ee38d8c9a935acb135512e38b12bb10357521aaa9691a0a96ce49c8246684ead4d54c864a0aaa829554167239155207390f43a30cc133d3e3a9e44e9039c9065daa4d9) (k 6 12 0x58d3e9ca3a79125492c69ca3a993645a9526c8d32a4b5294a322c97338b53a88d1e4392653e11a49304a9365767d)))))))))))))))
(br 74
(br 164
(k 7 11 0x31d1d19e619fe6daac619b21bed947d8e4e51d5543d936df678cf7fa162668db3cb76dc1447dbe4e91f639b6859110b254a734f5849ccf59eb50b255612555124f53a2f6161053d1949926c8967895cbcab2570b236cf18f1f12b85a82419396790f1725db2d3)
(br 176
(br 170 (k 7 14 0x22ac708fa2c6b1b28fa2a831628d918d91b2d582863c7d152756adf1b2a5a764d843ad50581b3c22a794e4898f88eb3d15818894557a848cf6cb4c36511679870b08d30cb5414d36f93e365174459e5bb6c91a3e4573248d1f27f12958cd2f469a0ad52c67224cbd44512ff) (k 6 15 0x1064696adf31cd340c54a46ff1d434cf245f3640d814ed11d4b1a1a6791cb12b491284a7c505224fdc4639be7fcac5c63e82869c15696ca0739))
(br 182
(k 7 14 0x4550b33cd912681a225e9b242ccf444bd364cba90db9189ca3a84a431f2b244af503365a64460a4553342ccf275095ad3c42d7a81a226ccac8fa12aba226c84fda661c7c6998667c0c934453e27d41b8849cec7fc0d09444d9959692d54b48e733d)
(br 188
(br 158 (k 6 13 0x26b37354ff16d1b69986555714e4916fc7c908c718f373fcd5aa955488c737c90b4cb5b19414865620a69a6f2f53673031825299a4e9052adab1119e8b91722da66192e6d90525dbed9) (br 149 (k 3 5 0x1febd40d1118ed9) (br 167 (k 6 13 0x30c365be67a0669dac6ca668b1a681a6c34d03b58b645eac6399e69e6cbba2e91d2c699870b1b2db) (k 7 15 0x2ad9f03216bd444d9055b3d158197a889b22f242889228e86999e859fe8ec7c9ca2a8ec0c5a983112168eaf46f99e48b64ca242121268631f40d112f4d932a0c37cb733d4d25cca67474838516e36cb24893e8e849c7c8fa67034444f96e61af46fb67762f51133c6fb67529b))))
(br 194
(br 170 (br 68 (k 4 10 0x1b2df42d0336ccf234ab414aba066c97ad3) (k 7 15 0x40d0b2f5111224da56d913b1ec7fa2cdb42d063646ca75d1222b8a42d59e8b73fc6cb3c96454cf364ca36d3637cff95a3a411265ea164553d8f9034459e47c4d24cbd58882b7ccf34db2243152c4d90d36aba33de096424d039cae2b48819269f246b25ea22848914adb271)) (k 7 13 0x4ac9ca129f2444ae0a4192e4143651f82b4c5e564a21330532905469395674a565212a5094e52b5a964b4a4226f0347d113667238881a468fa226cce4b2b890342cdb37cff1c6564120a47c934453e415222acd34165689))
(br 206 (k 8 15 0x1b29b0ea352b4a2a8313237db275a78a98e9048a9b21631f42d33544d91529cc5491982bba2a2fa785eac4d91ff15d49646c8f284a3a1e499424d94d9c48a939455b222a28d3c8aeecb2424d92131f3899424cbd8a8d3858e234cdf6ccac84a2290ad2c4b1ab8903366725a5393a939364acae305272849b2d323e81ad44e76a414b54089f365abc12c84ad273b152166b2b4a730313b110d3639bed9d4881ce49916509364e33d) (br 212 (k 7 14 0x6cadec73549c932ff16249a1667a225e8df6ca6c8599e6c91dad9c48a8db33d2633e068897a33c792ac8325d2737db24122a4999e85a225e8cf6c9948aa169989ca2ad34251137db32b1268599e4ce065ea22424df455b2890db30c6ab7c95a4e7633d15274b49329f244b4953634ac5565e9b9fe52d378bce60633c9d42e2233c4b9a6c720a4bb7db33d) (br 56 (k 6 10 0x1112f4d91b284c7c4ea2a589b220a75474834f17a34d05a7a247fcac635635c53e4891f40e7227c794ad39b4a124adb33d) (br 68 (k 6 12 0x47d11424d905b699569f2126ca44889b32b10324cd9829562d3030d3acad290a131f44441b667a36c63a5c8f9aa8197a6cb4c609a705a784396e4fa2ed336cdf3fe5755) (br 158 (br 44 (k 6 15 0xff36c6f99ea9a36859b67fc149723e9ca126cb4c81a3eb52baa690948541565775beaad28aeadf55c0921ba86cce5095071ab19055554b34d41b89394449cb6483c1) (k 5 9 0x1215a55913f8fa06889b3391595767284a226cd8c88dc4b49119ca1275)) (k 7 15 0x4149718ed32d48fa6634e1658863d65392a62a4e589a890b849b34f097414ea33a3a2226c890c7d032f4d9447828318e818d96999c3fcdb918d92f5a6829d4a8a223cad31da7904679b2454d9a79948a9b32b)))))))))))
(br 68
(br 170
(br 164 (k 7 15 0x6f92f2d1be3fe0a4bc7d1140c6d9bed924cbd1a634d033fcc7609923a8df34cff192c76686c93a66b4caead3052adaa45d5d504df5eea40d531e2ec3a131f699b28584ee2ed35ad5d42dfe45c994259e42cd9425b64152d365bf852666c9bf2b) (k 7 13 0x4855d444558ab6399b031aa6695664bfc8baae819354863e96a2222284a04454d5215749a22e8fa7c8f26ecf31cb6275b2d317b4ce7688926335b2db1626a99a11a6a926b1364cdae8d925c67c15525e491da4992a642df))
(br 176
(k 7 13 0x354cd2acc11b6939fe56d036798e6faec425762eeba54e344b557a0a664fd2745a126fd8c81917699156fcac9ab2431d1f13e47aeda6858c917685b4dfe1d50534c9127cab63445eb681956c94759e24e8e9f5331923aa0a6f425b61aa2f54ad347447cd3529aa66a3b0525dbf49)
(br 182
(k 7 13 0x222c958c6995647593656145e9b24859288956a50cf3fcb734d2b36d4a3fcdb648df3fcdb4ad52424c966c1496ac68885daa4cd27e0a95a3a55b5469a4682869a94992744e956d5334c14f8cf45cdf4888b91721dfe6fb4cc726e6d9be4ddfe2c4c16ac14975d856e5e63a7e4fa2e5748f275bed32ad059586dd944561445da66c9b7054543fcaba483a228d390a95933d)
(br 188
(k 7 15 0x90a82504a0cd55db1b4c19e4b9bf97615764fc144893eab0a8922a54162234d3333cdb9ab242eda6a093526b75615938d069b650324d6e5da167f98e6fcac64a0a9b9b66fc74275a61aa4eb4c97304ab4f86099b634884249d5459e459b26d983050cf81a224dcb63b9b2d348d7616e4fa2e5bdbed33fd234165604596ed932b4c67b6c888ee55bfd933d)
(br 194
(k 7 14 0x10523ed31646725a9125a40e0a55b6466da64692f4d60a26b515f48b96aec5a48d52da637e5b8d0db82a6a969571d2172b0d928c91528aa9aa0a2948d4c91625a88a95358bb241aa46a659e45a1234dbe1a6a5156d516369b34c14f8b1b7cdb2a49d1bed9304cd4887fa3658c77364519bb4d4b2232321249d496fc1434d4a4ba0b2d5d8a4a12b49b2d352d231b260cb505958ff2dccf36c8b14a82c5d933d)
(br 200
(br 158 (k 7 15 0x33c69b7cc70d35284d6b2b4a92d3414ab6a99a60a7c608d3304cdb1a444dd570a4a229f6ac5da6859b613e47c5d5721dfe29305234d36f923638c72752ebb12f4fda64f9768ba16939b67f92313ad36fcac4443aa2a829dcd9698cd11f176d905455fec9) (br 38 (k 5 7 0x324ab41496a223360a8e956d51a68e8db64a0b35) (br 62 (br 149 (k 3 4 0x1aa9ab1cdf) (br 167 (k 4 6 0xd34149732427da64b9938d1ab1d) (k 5 15 0xb1a3a5b192d903b90e379b70534cff31c975d93e1764fb4c972af1a4d59237e3b97))) (k 6 13 0x8b90e3bb4d414dc9aaca970df32c144454d328d55d65a0d396a9a6582957630bb365a64ba8255e34506ea486ca1966a82b243559e6d92d355bf1d069b64935ba16819fe2ed35639bf2b))))
(br 212 (k 8 15 0x19e6ca166f19e6ce1d6b4cc85d055d4244bb7c5a66a192a51b49db2aea61055b3e0631dfe0ce47aae6396c4c9562dd4a4eb6484af5a633c9f3fcb76d85da3b0534c976f994192cd2f66a176d323e9f1b32b474ab6a84ea568eb54cd3260a4d1a626509679b631dbe2946f956d5334c14f8a5304cd48897a6eab888b55378bb4d0b36c27ca323e2eab90eff0d9549a6aea9290b7cc713a975d897a7e4f8c78bb4d0b49cdb3fc6ca2adf959351b67fa42a514a8aa4240a35933d) (br 158 (br 100 (k 5 11 0xa541442d156392e4f96e31d378f8a54162ed314a82a2aff19a8b9fedb) (k 7 15 0x3fc4ca12cf36c669a6df0d3528d3274df2adaa212a4b4d9a34d829f06fb66c66099a9118e528ff37e76a88ff36e46137c98b1a8b3ca9aba36ac6a4b7e0a4bd3755c445aa9bc5c8b90eff37da63fcc74baec0d663ab6b7cbda64f97631e2e85a4e2ddb67f92316f4256247a2a4eb4dbf2b)) (br 149 (k 4 7 0x1a649a06b73fc34db285b1cdf) (br 142 (k 3 3 0xcf36c829aadf) (k 7 15 0x6f893956cf1a71f4cd0647d3e19e4bdbf051be6d9fe4bcdf46cffcdb4c975d855a94a0a224f956d51be5d54d57533b1c176f972ea4d49aa83636992e5a60b4f22eda975595054d72e337655f52d4d5754169e2fa96a0a9ae6c4526aba9846dccc99a17412fa9ac5c6a4d505268cddd496c176ec914a19e7faec16d332f4ca9f0bb6aa6a4d698d34192e27d565d46dcd499a23650c79a935938d)))))))))))
(br 111 (k 7 14 0xa51b249a22969592e2d69531f4b51146c8c9f0b12443a9229caa59e15258aedb220d6e294b1274a91d45493a58aec83638b12a58627299234b16ac14b092ba4ad29c95d274b4a5735484f254ad45a922454d96693e97292132551326b575039b8b12ed15c5896a3e81cdd57b787912509b089da5ab12ed157f91e20a418ca990d6794e92ed3) (br 109 (k 6 13 0x176999a62ec6f374fc670fe870974e8fe43a6e2ed3725d5747c5c4e937364cd24d9f2710e93a7c4ca92668bb334975489733d1b0b6bb64bfc46da6829563652eb7) (br 97 (k 4 7 0xab488ab4b67225ccd2653e31c9f95c0cc9) (br 105 (k 8 14 0x8d992d94b5032ac4f8fec18d699cdc4ce6eab92e2369bccd0953d6f1f27e4bd0e2c7499b949ae887293379aa06cf0cf364b540cc11829db089dc5851a5e819929f21c972dd2b9b8a4924591e4993648713eb76ac5c4c96a848b51d442d4a58932599c9033644ece563418ada172f4fe560ee8f89ecf182d964b1c294924699a2055d5a922ac96210699ce5492c95731c872dcd5295322444ea7cf225c6b19acf2ed92ff) (br 127 (k 6 11 0x81ce49120c3a952528792a56ac718e5592eb73341bd8e5aa6e91b5467b2447847c5d468daee9b90525cb53252363aec9f) (k 6 15 0x938b59693463976999dd11115366aa4be724bd5749e560831d53a4f9224694a54a370513e9cad45b8ee63aad9e2770512782b3c67a7254ad49727d7703)))))))))))))))
(br 111
(br 133
(br 99 (br 145 (k 4 5 0x58c459572b156d9cfc498978b) (k 7 15 0x9b2acbb053b193129cb194a5d992c9ae5254d89b29d1629c53a6d2549d56630b931e0c5ca4a8b83da569b0dea77327264a3a4fcadb6e9392da3d8cb1b1693e8e924fc97b89638b8bb909494f45dcc4adc9487a56a654d2745d63b9a4c2ac3715c55a1c934488914eb69f8ab28e9b52887234a5324a722c5724d2f43)) (br 139 (k 6 13 0xc334c930a4a2495a2aa616596a4285254b55c93d94da44d92624d123dd6c136b4d168651586514891ecae69aa62b54b56d49949aa474ad325733f0954a5265d8b9255a6a5) (br 94 (k 7 13 0x494a10963d90ed38a9286a6650ec18e8e18d92888a3d4d2b91906b90afa3aee4b8ee20e4e3da3c32493ca6a6b89299fa42485aa15e5a8ff4727f271dd1e932ce9794e20d1124ca1a8e9f90653a57234388711c4a99d5e5cc43a0c9393aac4ad219885c9b67e4852e4fe46c307f20cae29f534fc579877761d2e3389fa9290ddcee097471ec671deced3) (br 84 (br 144 (k 3 5 0x2ac41a86b94a4c3) (br 159 (k 4 6 0x1566350c5c92ec317255c8c45972a7) (k 6 15 0x14e93d8c1066d224a5b18ab25f47492c659d479590c296c6d194d9314ea3dcc22cabbb94ea3a57432624bb0d2324e49d7751c9728e87d0c5d94e9353))) (k 7 12 0x1490cea4a245c68f231ec448f6529a61164195661a7a9fd1e469510e2ba46213454fd2da38c354c832564e6d0a749d534a48f459dc588f649c8750cc355861a15255ca5211753162a494e52b54a1986ab0a556ae52b21)))))
(br 105
(br 89 (k 5 9 0x13f9bc8c919bc9706f4cd435d8a9d249512ad54a6561ec9ba5c5c398462932b25b3ea7aeeb7) (br 94 (k 6 13 0x123aaa1f534cc2d29fc5d232586e1ad86a7d2c54d0f3da975b04ba4c89568e6479721cc98e2d5b52c87a2eb95885697297244955ba2c15aa5284955ba4648e2e45986358ea28f2345d632b) (k 7 15 0x58abc24e468aaec91a2b2b25e3db168b94756c7b24cc34d91723e961ab1748cc31aa618b6b723e56951625d99a5b936568890c35096e25c895696d49563174d68a12ab11d917264b148492095112ad39c5d2b12b5096249b089553c4b29cb72648d1623f932469366f1ec8a8f64bb0d722da4192392972a4c5d219491e8b)))
(br 145
(br 93
(k 7 14 0x474a143c2c8da8e90656d0e1b8964b69eb192515252ae53d2866ac71159ab2e33ae247511ab94f1cd8eb304394e8bab88708c7353e8e14a874f4a12ad8e59cac50845ab4a14970a23c52ae6e23566a4b4430ad438f6af1925c9325691e8b369374a4ad4f4b1a96cfc95661354cae4cfcf4b1a858e28499252478854d572af15f7524a50cb45c91e8b4255317)
(br 97 (br 85 (k 5 8 0x4fca9a7e959354acae15cff5711c55e562ba7f47) (k 7 15 0xab96f6b56d4b12c58aa4cf939b198b171a3d8d8f55e96297454a4a5d1ca58d7434ceb71712a5ca96b5cfc6aa5243d72258d645499b1f17adcd41ec3b4aa96548955b8978ea3fd5da70ff9f4f4ee2ae54ac42a48b266ae7f439550993f962b92b53d8b884a22a6a6296a2a97d6d4f4fd5716da5a9f8b5ce8f2b)) (br 73 (k 5 10 0x10f5323452c3712ec6a795eb3087d8d8b1cd3f55b1c2ccb11a4d5474af55cd467e9717) (br 85 (br 87 (k 5 9 0x1622390ebd1ac8922d352ae2b8ce284b11ad0f2b) (br 154 (k 5 9 0x13729d1d0a7bd95795ab7630c729ec64b26e5be7c8e8d631d6253a1c4def63394e43ab777) (br 149 (k 6 9 0x31ca5d1cb755c15ce6a389695d6b51eae84e7c548a922c733f8d6455622548b20d4e871314f58e2637b5ac98e7eaf63) (k 7 15 0x12ea29cc74c95c94252e4a569254a46c8c298c4492a624ac746cc54398046b78ed8d572389643a6e8910e23ac6a6bd0b79f93fbba6e3395319c96b30a641887d8d8b1188343d1d398a12c49651cc94767ec7)))) (k 6 12 0x2bdaa948e6638ab98f6316f9f26b772bef67b0999067b8baa75b28a4d6524798e8b13f8b96ea7aaf4b14253caf4a86e0adc7d8caf67d3d8b8ce354955b89e9ed8f2b)))))
(br 149 (br 89 (k 6 10 0x12f29256a7b17063aacb7b591d444afa99571aab731e5e2fa5bd14d531e2f5506f5aca58b852c5ea65b956a6a6b2d) (br 93 (k 5 10 0xc72a445ace6f69d8f14b4b6a6398dea198f470c72a6aa50cc7a5cbc295531eed2ada2b17) (br 77 (k 4 6 0x58a1e950c6a910e1b96e54a2ec3) (br 97 (k 5 9 0x2544c92a9e9420959ac3d3d58d344aa224461f314fc284b948450af6aa60e1f15) (k 6 15 0x29252a2a98c3c98a7e25ab74d515326a6a1a96c1c74878b398f0fa9a86a5ca51112d4494a8a8aa9cee6555575452d52ea6a1d1c22b632beaaa5cbc153318ea2333))))) (k 7 13 0x1b23a9928ec152d52cb5a964d8c22b8ea49a5c589274d0949ab174bd27a5ad64d956b32b655c54b5a5ea995b8ba962e43560a64a5b5b1aa6b22f4b6186aacd2622e58a7eb92a4d52724963a488b733acd362628aa7f5727f6711d272a65b8ce19d3693986b355ccc21d56294892a5158b81b93656c7b399ab174bd66bb)))))
(br 135
(br 99 (k 5 9 0xa98fc9195c50d268de3c91a378318c56c8b15f1b49d1c494b522d8ba9a3695a7c4e55f0b) (k 8 15 0xabaa6a3a6c4392e25e8699b0c61aa70b24a5c89b4cc4dd4e36117532ad2385894c94949569527e3d9164fae421e36ad217672928ea8e94a475361843a4f335daa45ad164d95622c54916aba18a9c94994cc3992e5491699a6c16c9722ca954c57abb0ea3b0e3654d335d8d92a48b116c32ee47350e619d362dcc38d824b354dea69b4cc88a6a98c6c53aed0b4f82e58552531c58b927d2923ef65dcd5162ce99a7d57129a991688a0ab709554d6e53b0c22c4b63cee618ae22d6e5395715ecf2342e561155a9175323747116ada564dc8ca3b0c66a724e68e9bc2d7ad3))
(br 127
(br 105
(br 139 (k 7 15 0x2728ad0d3327248c8c4e53762cf62b5372468a897252e68650d37a99432e4b799deca494222b25bd96c5c98e459ac8a98227c4184e5b8b14b9ec25cf62996e3b4a8ad27d47368a49727b6397a254a1246ad106b95251622cb731c7b35d2c4cda761d5752eaa4193e50e7254d8752e8e9b0f655d3754d33599330ad3e55d4b64ca6bb) (br 99 (k 7 14 0x14346d0b52c12b55525322c5494585897b59525299296a75286a595316b4baaac683296a18b6292a18ea994d8998d89955563c3a1653d164c49320c955aa1212ec14c51592a7ca4ab29e9492d69691a1739) (br 144 (k 7 13 0x1312e53d326b1aae1b9314d53d45de5a30c9ded2e5ee2a6697326c4ba2cb35dab72512f4b8cea3ace56d6eb1d3c5a85bad516368b54f97a4f4952f612252afa5c4fadd67a7d2c57a6e56ccd2ab4b13e48a6e59aeeae55d975de5e2af5b1174b5bccc2ccbd56892dc53e2f68e27d771b12557d5bc3847a2c4b91e9f14b97a36672a657a3aee13e4a97a67b38427269758cc9ac77759cef0b) (k 8 14 0x9512b5506d4baed6319eaaac69c91b858a9ab699a365093e975dd24abb0e5d842d5a609aa9927cb14b91b22d5b5256f710774dcb722cb553ea76702e516b755c9b46e661368dd6456ae64a5a88b26e9cc244da373349692bd0973d896266674dc974d9478d8b525c2b636b74dd6610a8aa724b9ec3dacc4b2666b28f1b3b8b716e50cce4ba8e25ccf4d93348f169545899dec9b24aa3c6c2cd635564a99aeca9a4b374f8ab937332b64dc94b546d7b35))))
(br 133
(br 149 (k 5 10 0x1772ac53aec5ddbd471635bcab26e462b69925549424b55994349b1c2ced6dd8b3c987e478cf27) (k 8 15 0x52d7664c8c285764f592b32c62998e25c8358d4b46e8631d4f498c7366bb46cddb4e84a36c1c9d4f59d2496a4688a4ea1a6226214a712e65ac72a5322932dd1898a8e93a86c7514b88b963cb4bdca84c6d6c72cc9ea5b953e89bc9ca4d155128aa8a876f58c49d92b1a8f1b92838ab65ca4a4ab1cbd5aa9f5313e33d165586a99a1d49f63977930efa746c8f4984599f6324d06296aacc4a5afab9ad36b53d25171b58a641926304cf31e4b2d1314968ea6a9327a992724ebb13d64976c754d1b5cd691762ecc963cb56721))
(br 93
(br 145 (k 7 14 0x30ab8982ad883ab94bd3b26478f62e5252853d54c5c32552238a7bb8da3350e23d6b8bcac131aba6f534396b23d2e273572853d4ce2e95acc9e9532a7314f49cae4b253ca2b529cc94da425524f531294a12c49ee6c84aaeb1cbc52e7a8aa4aa2a62a7d4ee225b312843d9261fae656494a10f73d8b84e46d296f28bae4abcc53d27a56ea69cc966ac7) (br 141 (k 7 13 0x3390e939cc8324c4be4d3507e3d85316a5892e7b13c874984392699126972e69b2ad06c7292929751b463a4e4bd252639a7c8496a33e4ac9ae621cc915627b1d06a915f58da3a49269a93d5264e2be870dc3f286ce15343a6b2d1535150f5fab8516be96c95312858e1264f27c871264794c6b4bacc27cb31520ad678757d0ecb898e5c43acd8727d2f33) (br 165 (k 5 11 0xaba2d5115324da764cf647a5f2b0535ac9f99c5c4ad2d5d5093052f99aa4a9926c7) (br 153 (br 151 (k 5 8 0xcbaaf215cc90d54cbaab53106a910e5270ebb9494f52d5ceaeb3) (br 84 (k 5 8 0xa74dcc1087599067b1373de4c53a4e3f182b991796a6f572ee9b863ab90667) (br 89 (k 6 10 0x1171269724295c9c872d62c52e03e58e1c7325d0e6a8fc9a9214d5535aebeb98893265a54d5b9bd5c2862e0fd0e7b) (k 6 15 0x71164892e58284957968cd17256a92c120ac92d60ddc9d827b21f2ec99952aeae53d54abb2f2d45c841f9274f893a7cce27d4ebb88b5df272b316ad87b14f76306d6c99153053f17)))) (k 6 11 0x2125aad68b88b9ec938fc674bcc76304c956add8d8e45a0c2a4c74c8a95aa9e8bd4c4790e9312f1c67a23d2fa4b4e09e7b4bc3f2858ebb9095264e16b23e9250d8e2eb3)))))
(br 89 (br 149 (k 6 10 0x8b2bc4a8b598942c713349ce6304cd4bd1621c99a132745d5e2650945d8e8916f1cd396389cb1d1693a6648952b1) (br 145 (k 6 10 0x45d35157a98ef6f1163713c24cb145933b5ade4d8931ae2e971174d51245d26af17b4e48b58cea41992c7) (br 161 (k 4 7 0x15b20a9699f494d454eaed3a4e9a98f1b) (k 7 15 0x6495acf15a4f9272a4c9455164d9262db04678cf4593649ad449b34aaa7264844dacd622487234b124d164da5c1ed2f4487b49abc2b58266aaca49492853d19e50cb522524cd33d5a4f89ea4a5e93d90a242db3d931b)))) (k 7 14 0x22a60b64b124c418e649a86beb0eb4a974725aa5a44b985aa12c72bcb7498e6a1a672b0d941a66c915e4588363926494265096ca2a58a0c84dcc63a4e3624c538c184cae964d50924e5795252982a6aef2ba184fa1c7765cb70a745a4ebb977a18675ba372b99aac55e6624b39555353258e17bd3a8620d63b5a12c72be5723)))))
(br 99 (k 6 12 0x4e51d4245319d1b0964f92b51c7522c9f979233389f3d91f6309f478ce1865e3725623c7b4a5254251729e7229d0aaf) (k 8 15 0x21ca7a1a4661cfd5301dd37a1a473f30d5297064ad68ba998641c9c4fee264ac6a9c6c26c91a9a86bb17622cd546cab2ee86418832ac5c95ac9296a625d1b61c844795622ccd292d9938a4917271dd378d8a9b2627d9d1b61ca9c9c27a5ec3cdc7748576b308bcf862cd5b1aef0e1374b30c9e2ecc32daf61874b4b8c328aa9a525ca2e7f1708b8b97a598952f4b36a84b9b89545cbd1598ba934512e5ea2e59b541fd872be2e2eca5ce52f295bc5ea8e4facf37978c3aded3cacbd15d2154c95aded39665eb5537338bb59d174bc4dd394fe2e848674fc9745d2fa791719ec64b17a4dc5dc5d66af3d9212f58b5dc3710a279762f4ad8e2b3bb9dc27e3388ec64fd236195f4715e59a5c5ea4ab3a7e4fcdd1e51c9facea3a6e9f30caf13fa3af44b95e9bace36d3))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, true), (146, false), (152, false), (158, false), (92, false), (86, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 0 := hmem (87, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, false), (101, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3.main
