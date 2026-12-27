import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3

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
    ClosedState 113 238 (0x100010000040000000000000000000000, 0x1060504040000000000000000000000000) := by
  exact (br 114
(br 93
(br 141 (k 8 19 0x56aa589164b94648b92950646979234be5a25a9ec8d174bf3a22d7d59cb3cb71e33c9f2ad2fb99054bd2db29dc99282828389251916446962308caa93b9334909ba5b3117ea548c56b3cef3b0da1e8ba2951a4e8b3295252693b3bc7ca2a62055da49a796265a12439a4826cb54954a524c84d1a26d09a8d274c51f92f152beb529dd5ca4a32549ecef1125e9d867a76d72e4b3a0859cb6be13f3b23d2f9b93755c59ca5418c93d4bd3b4de470311310ec493e8f67a6291936529235c80cd8cdf5f8671dc9f25c2383e91b3cc72fd6693096893b69b42a8f4ad25a1e89a568b48ca924c8dc8c8f27d2959e4e83d94a6d0f44d5748109a92cf47d275ae23c7d2cca52dc996387b27c9962a841ff2356ca52a5ae95966bd) (br 137 (k 7 15 0x9d2e4464a91a3293fc9d2acf625b1925a5e8835d55faab0b29524e3110cf316228f05098b2d2349d88a643d91a629862cac4aeecf30e2230eea33d432fc50d9ec3b08c32feaead4ac4e972172c32c43b94247b3ca52cf0e9f8bf33c7f9733f2992d2feb62853b1bc8730dae4a53530d178cb7c9a9624f5492c9235a53155d03296524a4f22946d5c932d5) (k 8 16 0x5c936b4a5c8bcc46b9cecf19e8b9ce8c9195686295a68c7c4658e9493b4339d6e39c4c9525ca531f35cab1425ec664a23256a853755d2d2f4569418cc7e5e17294aa29fc7c932f5aa2a64a6fa4e8d72cd7b552fb051739fa4ea8a9698ab64c6875d39c4ca532d88c8c52ab650e6a9fa6252c4e97b5517b8519f7d25256d1498d747f956c49524ccb6222a49927f1f4f64a1292ac9d2f6aa50eba96c46462871f4bd2d49c47e872382892a5e6a9e5891aa6fae4a92662f3b17aa5943919ce0bf5693aa124cbd4b63262c5ba62c52f4c72fc949329aa46d58f88c952ad2ccd1264c72fc91b560b2b1865299e54d4145d3747e861a31f30ccf4a52745cbd97896a6e5096691c6491a644ba4659b4459b3cbd13791a9e67b5cc3888a0929266929ea6b2326b1726aa495b116a9cf03)))
(br 129
(br 115 (k 0 0 0x0) (br 107 (k 7 13 0x37cd5186679479692d9892d4c5419d93b51e6f1b059907414ed734de37271478d867c6d1e4ca6a26ac36fc644d63298a369391b57d279dc1c576525ea7e9aa6218667ca48f624a92665a17a9f30c96b3e322f66f1126a6aabea9a531f0b94a5575ad076aa5a2772954d374b62223c5f1bc59b3e3723) (br 97 (k 7 14 0x47c4b4958fc8c9733c8d8c5ace62b3c96cc55a2b52b13296989aa9192e9b1362b66247e46b91374c52d4a53547c5cc4dbe9191b44d234c8ab28e919331b5684b8eedf63c870ae55a6e9f236cf2be2264c752e51b47e5eb3) (k 8 19 0x2535d1356d51491cf488cb491ab49aa8a22e5d13a889f49aaba8ba46ad8ca624451963e5ac509741e3291b6445c6c9f451a754256b54bd28a41d138d86c9f42d27a4d6a8439071341d2b2ac94a571923255d7c95a872d20f235693d27a969b4439294ad2f419674655651a5a91ab51e232afa5e91ab52a12746ec74312f8da472b233071073552651c4da248d2f46c4652f56a46aac45314b58acf28288a5e91856c452f48e52a295f4b449d05474452f28297c8e361ecad4452f55accb92a68d9294bc2fc6c8dc4d664a5534ec55c6d0745c46a2f1956847ca52f4acaf29cb723289a2ea323647a6c88a8e97acda25c931256cf172a326e4e91e5ca6ca3a5e5cacd8a093492b2bca6a889e5292ac992268fae44de525cab5aadf))))
(br 97
(br 145 (k 8 17 0x2fcaea0a969744a92e715d42cd7a4e894afeba2fe0a4a4a9969ce5bccf13654afccf110bd4b62273cbc43e965492e4a4c74de23252e49e9ce4f46d4b48d9289d8884ddac798da642cd574c6ba73a5a1dc9b9ceaf14b4ee529bb3e862ad379291f2cd379796b6b5298dab455a6e2a622a185faa56f8da5e46d2ea323e46d7e4d98eb714625c9328c795f81164f45d7e63d2d6f25c994d92920489a655a1dd4b3649347d72d5) (br 103 (k 7 14 0x49c5e97292655a8322c968eed739c9498eb30d7574952b4bf889ce8bcec1ddae222d74a95a49888b5cc54c57e1743915b1114ba1a4d671b02463254ab471889114c9462969d967296f92d1273b51cd92bb118d98e21ead35dab13) (br 89 (k 7 15 0x516329d31ce799c4425b336f852d5e5f9be54cce2329266568c788a532f04fb3e97d0e2327099ca5274bcab31e232513731e2297a865cc14b5911ad888ad6add0e971f06fdae82ac95997a52175495bf2919c54ab4990f305498df2b5292f68e4dd2f23ea9aee979ec5693a96a44aed5cbd88c6c23273a74ad88956639325c8e709d8c9ae3fca4b96f856a4c96a6f1151e3713) (br 75 (k 7 15 0x15311264a32dcdf4948f92a5ccbc97a4aade5c14cd71dcc64a89d3553651c935cd0c8789d2f4a95262256d6915c9b4dc9d354b9a1d545cca43bb9c4b5373b9064a9365c896a2298a92d72e6531b0a32ac9d39e225c9324a49d2e5be147291c5472655b1264ec463713) (br 54 (k 5 13 0x6117f270f24a84939e924cb7c20b6d4a53d39d2d6fa2244d466a8e74a55b31131a585ccc5bf69) (br 47 (k 6 15 0x1844a97e4d9cedf1ae5f9366393ca906aa356d4b53d5f92a3e8934d8796288124cd55c8a95649ba7b292e55a73cc4548569cf1141473c5c52e22aca8f1347e6369) (k 8 18 0x23eb92549eb5ce72fc22f135c89a73a52ad1ce2be7a96981264a95697a2b4e735c4a946bf1a8e72fc952b4a212d88a6d3d08daeada9ea5abf314e71cead9893d27a96afcc539cad0955f8bf4d85721d2f6b98144c57a64a95691373d6f7a37d272a48f9ce8bced4b22e97c6c57d0d131ae5f8d44a95a5127a8988d5b53d4b57e6295a73cc75e11b4a6bab6a5abf4f4ad39c2557e4d9136b8a9569cf5bd084a95e6a946bf26c9792f8da96a1a26d70c24093254ab489b9c3557e7395b31c98bf314ad39c6f95247d179dd6c56d4cad9cf4b04dc6cd5314ad98a3e88a2e949cf13c291f44c9b39c9ea32d7089d6d021e5aa94afeee464d90f473aa43c9b254cc6d27b)))))))
(br 137 (br 115 (k 5 8 0x67b7cc5264679725fab4ab31c9998e2b533274c794aa311) (k 8 19 0x4450708d1e87f27b546a93e54a8c0b79d58d87604ae9fd276a9a29322246962285524b83d87f6a91b6327a2ea5a3591a3e906478a123d315687d5e5a25b1295548f345aa8749b3c41f1644507b38913ea626294aab2367fa0e1ac1ff2d94c6d0703fa3d1b3fcab3d83d9849113d3f1167acc46c67889328393b17b07264aeaa627d7a46c445ea22d555911222d5234b123683a5c58942a951b5c99a524466e5f8ff96a320d63b906cf23c95284a329ca9a529da36bf03c94d2919f87a59291feaad54984a53e51b54b91fe8bb1449afd3607f9491e5ca7c8884991b191fe52cf3fd66df20e029d2d2b26c9e1e8c2c08fed51aa9f2c5261aa4ca4c9f459562a7115bc4456fa9c1d66c7)) (br 89 (k 8 17 0xa39269d4a4ff2e4ab20e889fe5597ad71febf1116898a5eb9c4b6224465e83b1c47ce79295a5194b2a55d2b4a3ab85eca4cf4dcab27496b1e222fc4f531a5857a4ebab799e55b1e0f231fe6b98e31cbd738ff26430916a5aba7f926c70ff458d6cf19ee791d0c26a9491aa0c94a34bd2719e5f956df8c97a1576397f2347c679565cc9e0e18e91a8f074be0b2b126939b2a38974f9fe1567f9ec55c1cb910e4f92ea3142996b8ff628479112862bbbb1623c15a1ec66bd2c43b1624d112aeee21ec6265ae223615ddfea92e6968a9a48992b542244ff888ad4adb32715d2c911bb891a4cd91a311a59859e49c7929288a7d474bcff1434c5254a5263b84ce25694652996a9288b3cd71ae55a3eb92228fb1449ea6bf6f84d1755d14238924315a44c8f424eca24e9288a5e8f9858f1b) (k 8 19 0x1aa6898abf11141eee7f90e41d3658b5c9a962cf39c5f9ae5b9cea920e21c7b6b9075b99e73a5c41d9e639ce549726f8ad1466a87717a3b54e0e2a46a90c6f26e22d72dc5754b6bb1e46ab06292a630f66ac8d336ba0e959234795a35cd95c8671849717b63c270d54b95263918bfb3e87c8e869993ed70d54cc9f6baac41e662de86df06125ca945d8f91afc2f4f68386ac8e96c74d87fa46d7091b14d537daeab097629a2b72464fa568bafc344838f53630b1d062dc1eb1c41a669199e63aad1637cb903d638c24f9565b9be54a6c974982fd3658c8d771ae5fb3c68c1d310c494973692f4688d926cd15f95626f3d2349bcb5ae2f56ea923288b32b495255911284936796e5ea5d471b))))))
(br 129
(br 115
(k 0 0 0x0)
(br 113
(br 150 (k 7 13 0x2165e56abc971395ad475194712ea328f4b8d9274d54797b3c979469b93ab72e44bca35ba9ebb16ebd14f525671ee5e49d4f1369394f8da172f47897c6d154656e4bd4733d432e53954e96c709cadd62d3) (k 8 18 0x1174bc1a64593f5d26eb1a34bd898bdbaca497ce50b2eb191539b99e95a768b8c291b4152d8d97ada272d3ac937ae82dd9e4c9b263cbeaa8cc5431d3aae91a555751274ed654b107b68ba5b868942b6d054b4ecbdaa58d15312b429ecf31e2a988af41ccf97a5620f5552d5f4de5241d8d5b4a3026d760e9f96e3eb3cd58c8699aa9d57537939156c94b2ecd956cd45793b4c5354bd9e33d6e5c9765e82ecf2579372f638a12649b23c9796ebd6c8b733d0731ca30b797b655da1883b3d434bcbd25ea193283b1cd9a59554d4992ee63a0f13226b720eb4ac457eeaaad0c83d2da633cbd2c547286575459a9352f67e4fd495764e9dc1cbc96eb09664ead65c9765ea8e331d))
(br 105
(br 106
(br 86 (k 6 11 0x1074dc8b16e9a8b94091708d598c6cf37cd64fcf43789ec1c59a3e83c5d37a5d9c37cb72288f08ab3c286245d3b408cf49d0f4dc4fc5cdf2dcaec1e6a28ea7a3ecf13f1737c2649167c1c94ade3b13) (br 92 (k 7 13 0x46d15551be136af8b859a1d176789aa6e870f44d1427d2349a9760f4b29eab9155568e33e7e9ba4e1e63e116ab2661e10e8d57d642cd2ba3aaea78556353f1fc9a9028783a6e41c871de4e33c8d2ec9b8b8794d4814743d1ad5e13650932b318dbf3d0fe43850b3d3b4788f1fd865d91646859d1e9391acf22d0721d5651d3b45d1f2ad3713) (br 77 (k 6 10 0x23e17dbe8b95f150876fa2e579ec22d8d2f50e3d93d2f4c749895a3d1f37d870718f230c78b83ca27173da765591747c4f4f8358fe55c1c8f31d0eb3) (br 71 (k 7 14 0x5542cae29a85741d3749cb737cc72ecf42d05b898d95a489ad3194a4bb1d18e6c8c645a74898d643af451d274dd1f4f841cf27d095562ec679be83aad0b2649d208409ed5e27cab2781e4613e8beab2e8af2ad0eb3) (br 65 (k 7 13 0x932dd0f226df47ca7a3f1709c4f95e7b10e45e2a5f2568ba7aa785a268fa8e8b727e268fb3c2c56e19e815798e5e91707132578af2350e1ec8ea6441c6b1ed42872bc8b2359e12c7b13c1ee2e874f8af9da16b3) (k 8 16 0x33c7f21c4391a1684516535268da1e4878ea64468fe0b240a34b6a966d134f227846b3d37236a5c5d0e9f0fe839176f93e1023c91a2a8823f8e66ba58ba27cab41cc7899132347f26a740e22f9e59e0b2cf4c93a8b0b1a2a6ada94baa92b50c43c1c3a932b316645c4cb118e4885f4983db3cc737d66166cf459767a44c21c5f679beb347eda16852d8d31c8a2ca92b341d134d49a16e8124405e775ba1cc307b3b8be35a4c3f90e619266331c8b1022055e63acd3a10f1727cc707926481525359ec1c9aa972b47c33d1f5b88747d865991621c751fd154fc4c5a692aeac63a10e63c1c6b2cd7aa107913d3e4d52b4dd272ad0e839166384f924d91e53a5a444e2a9e8b31c92b5753d14ce45a63a21c9d44c6b24c6445926878fe21d3d5b93ed92b25553d566bacc85f47c6b41cb39a9e5427d))))))
(br 150
(br 88 (k 6 12 0x51d238da86d713e43a264fd152bdaedf09d3b8489ed23454716badc1c8b2549f44c96e67a0c46dae8794721c98a2ad76fa6c455be42a465bb444e4a98aa5267a46a7) (br 137 (k 7 15 0x11f4dd270106bed74face9b94e439316189dd9c9da9d9edf2826f93f8ea7637e52b718624e5b98f356794fb5a7615a6fa1ecf2ce53392be57cafa62a1c9d4fa08d733e768ec6c9f94e5b9ae638a1b3cb74d53f57cc393a6f11) (br 67 (k 8 17 0x852992b2ad1e4dcf71114724cab54e2343256259563da16df14253adca3a52918d759c6c35d4f4de36a18d729caf31d37888a75b88ad4d475050b57d4f6fcf488a365b986a99535254f2dd1b91a8237d1b8592342ca1c9d4f4de7bbb2468896b57d53237235049f9be8dc2ecfad13f4dc959568f2a7431ae7b2dc9bcf62229ec733cd74de36217676fe7c31d370ab4790a5acf65baa767889114650b53c94a17676f96753d378de4468a9e2bd3d2dcdf5393651d3759e0c8d95351d39a7a8653dbe0ab478f7112dca7c6cdf50ecf7514733d378da864fd3788885cfd3133dbf4b) (k 8 19 0xdf33c42dbea1a22a74dc88b1c6fb5c2329ca22c342dae37d0b9b94e29d9e236d750cad29e4e46d434458e30d415b885b7ccf0d733e3656ac246ca7a1c9cc735867c6d43216df22237e1637ccf61a825d0b86ba6e6399f1b19e53a6ead50cdf26f110599ae5393615ba8a731d3f33cb737cae446be2cd325d12830c9f2ddae63d1c6b96f3f2474f0c727ccf53d2b8da865bc9c6619f1b1c5432b48ca16df17224932308cf4c6731120867c44ad139266228ca16df2dc9f3d))))
(br 142
(br 88
(k 7 12 0xa12528c8d13c9c43da2a838b4dd5426892953adc194712860e4a9ae852bacc8a1948b2286925492a2bc9f4d8b768c6c4f9865791a5489a96ecf41d155392a29d314553641d1568b7c525424a936aea2a99)
(br 137
(br 138 (k 5 11 0x1566fa3abe3d8ab4ad9e5b9870714f9ea869fa829da631b2766196edf) (k 8 19 0x14794c1d7747c8db82d6b3d5b1438bcc44c6973511751ede8dcfc8ca829aa6237d079488ca53072dc4c9731b444c227ebaa869aaaab9a63791a96f66b191be83ca4f2265194a4d0a333548d749aa625e52954888cd529344f25556d2325ca927d2b45598ebea5291aee942234b4fe6a5555752e5255d55988cf1beb31115ca324ccd49f99f3b20e67ca4bca924ccc6bb9913f595575056166632948b7445522e519aee34aba7a52e6a23335156adceca5ca6ba5be7f810b0cf463e56a7d04abcc53f15da3aae98a832983840ae561277292ddbe28ebe992cf27cdf28eab9beb731c9db5e364c53f4ee23690c333d3f4ae0e33e225b8b75ad561665c942cf2dc9db5e36d9))
(br 165 (k 8 19 0x48d314ee9e29f234ee7ea3b5c59b3c9f99e59c5cbe83a5093d525314556555468867d8c872751f752487b2983da1c450c7baa2aa2d8c9d2fa4593bc527aaea5698aab89324ba3125ca933d47d2bb08d7285191658919ed95244d92ac93885397c5591e4da2caa9d4d72850a08745acc3646b598cc75312a12e449465330709fa3f17192bba2ecf83d0c4d44795e679ac45a560e12b0745e36ad262a4a7a94acaaa88ccf5294d5a94c418e7a9a91f53e637dba8615f44a6eab2da449c693f4a4aaaa6b0a5369c09314ad291d6ba4ac2e4eacf1ec3aace8a53e76df28e2cc35284b92b4a395691dac5799f873460e4ad3b6f98f11) (br 193 (k 6 13 0x599314d4bed4935be95b46d430737c8b1aea79891756127e93ad64a6b655dd4a9b649fc560e0d94a6ea696d3075855a1af3f42d234ee222c24fcba889326fb5cad94766ed291c1e373d) (br 67 (k 7 16 0x136612063250802c4ad21857264835a15530726431cbe6b93659afa5b9431b0992de62df11751d236b84d9563d924b70f65b8de9aac25d0f2a4ac23512a4d9427128ab09728aa660e1ae508f6490d46786f83ac25d0d9599367126463ae66ba56b78d93f25691c1c29f2ac3b3cc788947445614d485b5c67a16a7345bf3d) (br 60 (k 7 14 0x1267b2846a298ab22d6e58d191f4c9428ab1ece307264b494318d5b94a4653d5b50e631b2629ab7c33cba23254902d6a6a5d838b94a4d6da6c214307344e214f7525471584d73456e0bb756947112561605156f89ab65194c9192a515366233d) (br 53 (k 6 15 0x1848122e3250b12b48b2549930726431c6c9f8bedf24e2526c975892cd610d44dac2712644da6aad8398745c3ec1c4ca16d731e3646ca3d15156f8df27f0727ed731e233d) (br 39 (k 6 12 0x2ea95067ae4c9466d2c08c21b48b11459205350b25c932959ec1c56c8b839ae5395612b075867ab71694567adf1b311) (k 8 18 0x2851154933890c319153292ae1b4de2eb072c9714466ad91358c9522adb294e04949326ca334515235db26fc5408b752060e3886f26d5a284a735d6e2dec20ad54dd4b7ab9bf69132a4ac20b326d5b65556d28a894ad668a7f0727e91adcdf46c29cd75b853b24b383943184d72cc9d8d859aad1b42dbe33ba856ac24cd151516919294e04a98392948e366fdd75a13b4545423e91a7eab26c7b2848b8393248c9d13a6b9ec8b24e8fa46ab5b89b5acab42cb76f8cf42c932763775dd8a48599bd5ab093345132c0c54604b92a49916e259868616e919865a5233dd6c8b376649664eaae0e1724c984a95a4549f6365a53117cb747d356fdd73e4d52946d311a250933811794a51917c5599e8da624cadeea8a9846f93d5863264da4b4b3ac4ac22ca472295)))))))))
(br 138
(br 136 (k 6 10 0x17354e635d16751e629b93791a569aa1c838b92a71220e7bcd9072dd6131d35a989b35d8628f7357d374fcf42bc9f29e2e4d4ab2a6bba8f314ae0e41cb329d9f4b) (k 8 17 0x8996ba5ace8cce46194f67a866f96f310bbade26afacf3729eb3a6eafcf4b3b065c67aafa7e2e2c4a833d132b19ba3e1655ae729faba9ea831b20f1fa5c5c1ae4d9671727f3d8da32234b7274bd45e3e95d6459e2e2970723c9b29e628c93d59d4b9b941585434de3f5313d59d139b81f6fa5ea7b0737e622748d4644296ebd9c850e7aaca6d6b2b2a094f9bc6c8fad74b8bd1c588b0c65792e82c54e4ad856e0da574fa58c1cbd4289e93a58c1d322b29ed8458a7a4ea6458a15be1be4cc4d4b2db592f6733526e232bc9925ce75be5748d2f50a22658b7f1211359942df4c91746535266d64f4b126eafa8f9d71427c9b8992a58e244697a85172998d8bec6ca59352e499beada9d0b326e3695a34bd9ccec9e93a272aea824fcaf53e7ad726e58b1ccf8d91f236d729d6f23))
(br 162 (k 6 10 0x272a120c9b20e6f962955748c9534ea6295a525cd312746588d2caed644da0e539174c52ba5db49c952319b243d29c08813663226e83c5e96ad) (br 154 (br 108 (k 5 11 0x9b94e98a468ba9689a7aad226a5c444e5425389bc4d5ab7) (br 156 (k 7 13 0x226a5c1c40cfc4cc8ca093eb324648d8625503ad14b44e0e91df441c94e86262825d1234ae84b1baab35d094b7c53add3b6d2968988ba577d54dbe44d4b5651e42848d4e511ecd75ba22124792ee59962a5a477dec9f49191352e0e88966bd33631b028c894b3d3f2b694c1cb38992345d2954e96ad) (br 192 (k 7 15 0x2269d8ad3dadcdf27aaec4456854d6530e335d49d559e95d1ed274fe2651d1744d2ba59295e54958c1c37eea4c84991eb097449264aec45720bb5d4454e47caec4d3d52d5acf01667a3e97b752b6ca2ba56a767bbb965297772b9112b53eb315752c9ed75612660e27aa5c1d5b23) (br 198 (k 6 9 0x45c89adc8f9298ba1edf1524a5192e90a58c1d1122eab8b15b861c4ca9cf4b18393d8892456a222264ca7b072dd1130888ca499465235d) (br 204 (k 7 13 0x172aca523c974491174645ca3294c1cbb5d2ba9912a0f25d266ba26adc37c8f6c5615f4ba24889963074297d2b264d74d75b9f41937583966bd17ac282e97a4d232649f6bb1120e88859d8d4b4fc61b7d07576262537552c634652aad) (k 8 16 0x11746553ce842df22e8cd0c8ba269ec1c5060ea196e58a7b610aca84f2992523ea32464c94a4f24a67b112b444d3d839074c93d44d5756929889842a74b839325ba22ab91352d3d12a53adc94a922b49b29e262a6bbc8d17a5941465494ac1c27f1354c9556a7adf27a3e8cb11309621636d1bf3d2643eadc4fd27898b718d2aad27b111425baf552061a6cb32adbe5d09b2ccba7b11e4910726ca13ea14990fa32b0a44d319ec444ea7a29cfa4aadcf3750f254898a2e95c1c46529aec469618707264b7252df4445863294d7626246a98ad2a495948b23cdd5b92643595a61929aec667a1eccf48d0758ec44f4b1162b72490a4c907569be2f6221198896f3d6b45ba237d0b46f90a7d3c842c1cdf2642324d4f4f3112b421652aca46bba5)))))) (k 6 10 0x27e4fa22d713e43c9c2cd1121cf6af31c13f3f273236b98e59a3c918958b87b578a385961a3c479fcc75086cb0c619232ca326c9edaf0705d21cc750830965194a9a2b7)))))))
(br 111
(br 150
(br 97 (k 8 16 0x44cd7236859dc275429b23c4690244c9bbb93d218ae4eae44d9461dc9958b14628c54d9135c9295554247e143b8814793623457275722c58a2be9ba3e772a4c73d95f42ca22373747d472f8974f56751ca5c7d1b44c506275f42cdb5b11e6b9375184dc7d4f4dd2ba5939524a95893743d2b89a7b3111e4d89cced1d2bb418993962519265622e67a2854126e5f15043a8497899672772f1271f3b84f956c751e562ac970ee269463692ea147889a5c5f1ac571dd8acf2a685a7625e43d9d9e2631326eee4ac33d0e97c7c9ba396e9bab42632b5ce8ebbace8f9ae4b9114d53b51d2b9b9672beb3a5cd731d378988dd1ca387b94cde7a31d372767725e5eb3) (br 107 (k 6 18 0x4f4f7131ad15ada9ea1a975f4dd1b297472969ec2cb714754d3b42e7a2c4b7ba94714a98a3f0b2173ba5a6c0ae7b43e76a390e15c9d5ba8c4c95f4fa8e3798eb3) (br 100 (k 8 15 0x4db149bd5441a3e3b95a2ad4e49885a0c95a16a74dd47670a3538eeada6e4ddd42becf4c63a8da164fd4f53a6e9591d54d4742e3e28e4690e51a5ca517c754d8a74de774b216286d161561538a7568ee2ad4b4ed1ba7a6e13ad1314ad8f8772a48fa95154fd372f15a19e5bab50626e9f28d722dd8a0cf4c49741b166b4acb74ed4e204a327cb712e5bb1495a76a73d88313e9b8ee5ba76ad082ba9465ba6ec529d262b45294d3125eaf93e98a1d3713) (br 98 (k 8 16 0x2163ca0cb314e4ba6c265264d904638ae53a6e4f276b5a8e4996e67a1633cb742ece26d0b2b685d9f22126a753d37a584cc451942eeaa32869ba3e52d3b46d664dcbc54d1b4f91b6789b9da5e2cc9b1ec8d204935386b20ca32cc9b29d2f1bf0e4bca761c8e172a9b3cb3126a7b392f24e6e2a688a3a59b3d2f63841c6d3b4ac3ca6ca35bc4c9491e1243da2a9892f3962453a15752652614b9cd6d7526536b1) (br 99 (k 7 13 0x5bc4c8da167714127cb150a168f12b5094b56d2e265198aa6254cd147a0c6786b4987685a56a70ae44d3d4fa5eb91065c9ec98a22a990b9e96e27cb7898a543cb74565e9b0371cca517d4e43cb74daac67a7a12c9b97a26b3) (br 92 (k 7 13 0x4ec57dac59d7d5327a9792e25d46ab09fa2b1d4455697a1c52c2c5384b8ae97a8e4b0c6a3896236d66b56c87a5e4bcaf8fc2cb3a962ba7a52e8f2b41888902a723e87a5e85a5cb33d8a715c47a5d56cf) (k 8 16 0x11f8d8e64c9031352d3d2969da9c25685a8a8115b2953a8c25c9f2054eab256559321ed0b4acab53a0c20ca34392e3b8559268127c8fa163daa54e8f06da085bc4c8f29cf629d3e28697a7a85a9729514574ac36a3d064a546a12264ad1f53877b38a329ca114ca0cf52fa3acc898ee4795e53a162dc4796c4e9374792c5bcad0b51846b3ca329cd62dca742c53a2695a6ea3398b723caf29c4aca71aece29c87aaa8cf611e53a1c932bc428f28dadd3626e58879165198a8f65299e4ba3c9b94a2c52e5ba6c4b8ae25cb4ab50e6b11e464b256a9d5614e5590a4692647b3c5b99e970811c8b254a944bd419c8b28cc550625ca74dd47102528af2f27a25e5eab0ae53b3d66d1)))))))
(br 142
(br 140 (k 8 15 0x51444d3b5d61c5bdd4551624a90eaf28a558b728b3bde955635352d694dd545d086a2ac9b2193b28e9b2cea5a7aba9b26aaacbe2526aa8ad12e489b24d935cdb3f15e354d7172c59fda43cac695a7e35c9fd9eee1ecab30cba9d975515699e94b1ec9b4ec9f30e262d2c32d2c74a89a8de3f8af1751c9da7d46b30b144e5222ed531cab30d472567a52c491d5459a89eb54c331458848d1d5e53a7a52d3db1a7f45172a2b667707332b4895e6529ae935ba8b324c5baae7e27a49048d150661a7e651cca2ad29f966d5106b92ad5ecf) (br 165 (br 162 (k 6 12 0x2cdaf5dd074ec6c8d7bb97752566839549aa769ea5e4a90e265665f5671d53b67851ae49983abcbba869599e4ae0f1b29eb3a762e60e9d) (br 108 (k 6 13 0x2ad53354beace9d8b954cd59f90c628ccc445d215724d6a64084d992a721d5627ab326daa791661155d5246d9886d839029d19e6b9864eaa6408b36a95435e9295a5e4fe7a316631b) (k 8 15 0x1894a4445655c8ad4c907684cf2233f649554c65399149556ee4d60e525574a66217399624c952495ca67e49222b89aa38a82b0b52445654c93159cd555561949e42c26acee923ca529116697a56a0a524ed4147e0e69511988ab102b93245aebb295797d355556fd674eec615a6adfc6aa53895ad114be7e4c52910a30cc556b1288e955325365252d58dda498888cc56dccb62524994889492aaf1ab3f19294c6ed38d27e31d924cf12a4a522a4b19e4a9a526acfed3812262e4c73460e4c5298f8cfa193f47d314d529d493d4d4a1aab775a4164b99ea3f070c931c6228f07cea23312d2838ad35e621dbe810b3144541ccac2d4ae42a57389172538413cda49fa632915a5ca64ea5055d5a561554c4932e0a5230d5268cf51f252639922b5866bcc4b494798ccecf75))) (br 170 (k 8 15 0x54d4f4cd1f2be41d064b95e26294dd461c4ca19672fcda6c2cd1516f3f4d96caf92e3d9ac57e7a5194f97e2cb1aba2bd87275638a87bb48b4cf4d15993d838c322e6196e379ed5f1d89ec556929f3141c9622a7961cb76b1726b94e59859936a19bcb3e1c9751a5e2ba8aad29fc1d4f586265a67b3b099a878b21d2a50d074fe7a1365b89d53967731bc59a76b3cfe5e41d46ab0a7314d75ccd1b3867d3cd151a7b0b) (k 8 18 0x13f4ed472a6a3953e0953315849f95eba9474512f8da7e4bc8757d242233f2bd1bb3d7419335c993106335be96e30d3f1a25c94eab1ed0b4acbe9314feea48891ae8afb4a2a951ae4552a79b399d25459ebaa7a8a8aabc5561c83a628aa7459ed6abcfca29b39120ea7dd54613a2adec4d96d3f1ac35dad8b1154ea7f3b4ac9da569fa9f1b898619468ab5c54abaa4a2ad158858d678396698aae99dd42a5c15c6ea6ada46cc567b4113b4aece19e934ad6b2dcb5a5735899694567a5151535d6227f2b35cb4a2b135d44dcbd935f))))
(br 138
(br 78 (br 140 (k 6 8 0x55adc4a9629eb0c8992a9eacf5f564aeac6a7ab29e93d9ad1cb6a26b3971588d52e4c9ac92a1a2d52667b3b) (br 76 (k 4 7 0x4d31c41554c30656198eb925ec5) (k 7 19 0xb329cc51aad6d0531554256d120535519674d52a505621a3414d626605559792fe68505a26a98f672fac0ac5134bf5a59d55b68aab446d2567b3926aaa851a777d4d6722925e58a7b890a19c8889e6aa4e4c7a0d640d46892b39a384b586b24e59d27341093379a8aab0cc53462231d4ab92624bd414c7129a9674be22c9))) (br 87 (k 6 9 0x155325192b25190e58df44d632aadb44ed1b4ad31b3ab258d7429d9e1342caba5ca35aa2e5196888cacd873d) (k 8 16 0x276989694e66e4d6be4e561aaa333d1194ae7a8d1792c5593266a6751198a3295d74acadeaea624d63264aab6d1375549cc667a2573d46935445314ad19ae92f44cb14f6da5b44af1ab6a3497a76989359b8d1aa9398ccf44466a8ca6295d748644cbea34979636d26e346aa8ccf41a4d4bea3497a2658db49ba6a58a275d2621b3359baaa8ccf43e564b144c8d4bc5565e58a276d26eaaa333d18d8c58a269799d10299444d51134e4b15666a9897daaa327d4bcf21354c4f2aaa327db68aeada889e52f46e6447eaaa089c9ab3b8c89aa5719555372329ba36ba55571575373e8565139ac649cd56da56d3719f199ecfc29ec4cbd1729f3b9ea6251eba35cb91666b97268cf4b4b125cab35da0941af95d64ada565455047d6753d0d19ea8347576331b)))
(br 98
(k 8 15 0x1195b566ada629d4fc265114ea7f8d2b42968c9eca393e6b2fa9b4bd3a21e27cc38ca771a2a74b1370f47eda44ca34bd5b7518ea9a522761e2b633392322571ba5a1e20d0f5cd37166234a383a634b2629fcbc5ca1e64a32954e91b2bc59a6283a564aa7499a7294d6443d072cd3a45d0b57a8cb1be82568fdf6729ad2c51c3eda26cc342c8d296afa6e87cbc8ca1687a8d5b452728da5698a7652cb15653994937296aca73174cd5f26ec9297294ac1e73a1743dbaac24c95e2dc995849f4e89f2c48b9ed5733d474acdb190cf41cf241d314ec3e6b5d12f4651f4e5314a59525e51a353a13a57a8efab6929ae887a32585291677d5b6729d1398b92a9898158e326753989d766b55)
(br 158
(br 106 (k 8 19 0xa128e8ba36b31ec9722e95a375b236a2c1c8bcfc9ba2685a7628f5b294cf3173f94a6a1754d62f0799a574b1426ca762af75575459be4458e5288a8e9da0e9aa56574972375b4fd079ba178726e9c95b4de669aa577d1378ba568da5e85dcc51e6eb68526971b9dab289917566669594558d3b44d37226d194a5e4ce17692764de229aa669789ad2e2e85d7c42e529aa0e9fa664e52f4d5294ee2e0f24eca53b4cd2f4d62755142284ba4e88d5d5694e4d9264b1a49855d4d9217392c8611479ba6769635812d64995667a177528e85ce5a24dd3326e85dd56db898152457d6b508be5bdd66b190aeade9bcee369a91b9782cd438dda65626e8dd75493458d1a3699492f4d5134ee2e19ec2dd63341) (k 6 9 0x18e9ba531956494a962db4b8ba8226ec333e3375141466eb8d14bba8b5dd4c299ec38caab8125e9ba561729fd2d378b8cf30e32d9))
(br 162 (br 154 (k 7 14 0x1c4990b91c54a31e7452dae5094b28d664d1ae6c992951429d92a4465e589948c96245d074ee9698a5697a528f89d4be1f6d0a5b07174a52b47cb14edf4a5ab22564ad2cb15653a0d54ed2cb1b69074455e5667f5d06b5ed6b2ad314a51f43eea19f1926f170a357a6295a1e4ec1e9647d0f4fe5ead) (br 88 (k 3 5 0x5b57d575366d) (k 8 19 0x5b55d2b4b6abb99154a0a52aea22af11a246229d0972953a2a8a0ab441ae4a15787b2452b50636871ae2b599154ad96652a749b9af1ba5e0c56b5acc89da574b505838d8874e8cc9492943e44a0a22958cf4cd2b439042b55d10ede9b6962b4aa21d3a4f056abb1b2d248ef4ae95b99034948c69621caa4e9753f094aaf4b5055aaa937ceafa4a6db75043d571abeabb5908ba769bc652b4a50b4455e35c8ba7695a5288acca54e919555379fa8c46eda2cd5a4a4d9264a54ea7f2f))) (br 154 (br 108 (k 7 18 0x5cac27954c8fcfd39071bab8a2cdaa2d6ad95695d8d572b7332334bce8c3324d5d89555d495d28b325ca51192e5669594b9dc0a729d03893288dbcab2235315559936d54ee344c51747d3b7d2269589dcc4cf878778b9751b54b8cd744c696ad9465994154cd54bcb3b18c92e53a465314bd1747e7ead) (br 174 (k 7 17 0xbac1d5f4fca093a56850d7ba0c4dc928256d2d72649559cab31704cc4f324dd4b53eb24def264cc4a5aaa0a7276aaafaeb1383ca52b095a9ec32b4a7324d7988354c7ccaeac3c4d2b8391345cafcad9f0f21ea7a5630d5331cd53253345d29a5aea31cd554d292f2a7d555f89c448b9565b9072cd866b992296a18d63d956959e53f2bd9e45cab51c52d29ba95e9fb3cc935cdb19) (k 8 17 0x52d632c699a7287929a58b929c6243c8ba534b2add42cc9b284da616c652d5b21e8c8b9284da1b4ba649e6ea5d4d73267e2fb394c52f4ad2947d5f6d1aa1aa6114897975115c898c4592674b919532063db4ba88a84b729c466da4fa22b92524cdf4c907d50afad53c93b2845596683ab6c72dc8f95644d2b46566d0929ad9132c455dd60ec309a5996d508b325ca1beb567209b59c5d2f4ad294451f22e8fa95074fd5f2c3191114656da594bbe919b595775c0a7459ab624e7e83889aee98a9f4b56c52d2b89a3e87d8ca5a7655cfc9da5297a568fabd9e2bd2b25e89acc2aeea57c1c949533161889aae8b8ab36d0d794c592ad))) (k 6 12 0x364af28e9d93f5dd5b5a4af9ca52a0db48ca5e94a929c8409a294ce499c68b6ce702ce8816ca74505374ce7288df411a791a244cd18392e9d2be52227294e6675d))))))))
(br 107
(br 106
(br 158
(br 180 (k 7 17 0x9120491a82489f4a11348d474af97d6264648d4b6268eb2ce4919a35905c5ad4097a7d13424b4696378a5639361367533c49508290e5631911b594fa0fea109248ac4615e89114649065a32907ea189a46a3a0f614a6c91136af6882691a48b44652870a1f429094750d4d1236ba409e48ca824fc8edc5416142e90291d7457b46961035d346c2b9) (br 138 (k 6 14 0x585811374fee226f71a3b2ad09354df0291a82a2c64a097248e249aa229fa8e3173f53e475926eaf9476055b5855991a2339) (br 162 (k 6 10 0x68abb29265334e5592d6ca9a220e9fe14b24e502604b14e693192524a59e8e933ad8abc754783d2c9d87b60d575992eada7f37) (br 174 (k 8 16 0x2c450b0329164792caaae2450a6491aab395649f83c9329c91baca9e6b252d48f24cc1d892e64618144eea9aca549a58274af489725d47d2e4f3290794e99e8897b39aae84409223a875104b92e8a11e5294e9295e86434522d8b92c4ab230a72565393c9721658d344b92534b0b268a6d1a4e5290ba565393ca84412653a1624694241f1259246aace57b851174fc67a7f232c2173b1baadac2b53412af37172508c35594830a349d284b9c484893b894c937506b3bd) (k 8 17 0x2528ca266f2bd3aa129281264b90a51489223cb25c932611233431d8c8a5344513eb524c941685a9949e48ca669385554b852973f14f51d538caaacf8b95b22e9b31e2222f3757d4b949852eb5b2b761554a394b9fdb467abe9ba7f5919f5258f33d5357d47caa7eb5d8e473934268b0a9482ee14d1204f24c971615615c9a12d78524e91df5652276113f91db673b10c22c935286524c8d12049d6a4994a4f3bd0fa40972a4932164b9264c24a55f4444fcaf13cb128e4e61559b6c8c88adb199ce34918a12e632464d1275853cb524cb126bd6d13b35948d1266922849d1f57a1225d27491a2289a4e8ca66d1246a5a268c8acc8d4b4670a5924648cb28caf42bccf4fe4689a960b2998cd267381)))))
(br 142 (k 7 15 0x91a4e9497b551a2de8b9b897b4102df439918632bc9333528244732e4b121e55557ef22c2351612862651d54a3ad69fd2e524c89de646da4d74a0adac4af24ca52b0abb8d232bcaaa3ca522aa994a6bb8113b4ce965c5c107940e644fd2740ae44ccf35d2f6aa1735d2f68252c52c6257d5458af46d9494149e936904192f5551955524b4ab73347d294d696129a5a7f55e6963452c288941bc941516d315) (br 162 (k 7 14 0xa326ab12729d97d9ad2c51c3c2670aa4941aa93b41d4104d8ccd44d63315ce84ca828c93426e74a594755c682cd15509a2b3a8c8cac414335504d18ca368f9419c9194e50b46d1fa4d2eda9d0a330a870e894a746a52eda52eaa14baa975592c47a0d56d36d74428a0df58d576b24651546c43e731f4dc9ba373b2bb29a5899053a587b2cacc8f26d468d) (br 138 (k 7 16 0x2748d246116369037d634fa296c696481468a32c54b2dbad4e8b15ea273911346adab9172c4d742cd631149d205ad634bd91a8e057e16fa99a34bd1155da0a235916d2f569596760afb6d3cb6c8cbd47d3350eb21959cac36d6768ea0c645e93f2bcbd9c93a28339249632bc1847128696ac962dea7453d59b6eb58d162bd8c8439476d0a33ed757335) (k 8 17 0x1191f4226491431909a994e95f550aca1d13aaaf453d3a46a2248d1f445a2c2a925e8a32474b44e6b7d22e8c8a352d59688a342c8747e925ea262bf3f2b289ab68b146af1225889a615429d9adb41449258881aab6a0e355c29554c848e32c293335ce81853994b4485a72810a22c4e22b6a5a273f2268b0c22891960559144929d2c4fb35b68492339d2658514645e96919636d369494440929cd24fb35be8b1296aca2658924595edd4beada2697a27e57db4bd9aaeb652329ca525c95e4e5494a6da252875eda4ac972146b9564acef4fa4a539252b9b683c916579354a52743d3ac8894a76eaa319e59b0a2083c943292653583c4c34652a4d2eab5d)))))
(br 131
(br 138 (k 7 18 0x13947d1113e59a364d89b46cb3c186610a9fb587e14642ae51b258a322cb35ec9b46cae37d1c2ceb0d2d3d9c8f26c842d2d875c8b931ee64cd31b491fafaaa64c5c254a344d164d89ed05198dadc98a328f857cf51f8ea222968b9ab3c6494b4f68a29f39475454f55d29e9ed044c696b3a268ca82c98d851ce485445733b23646d624ed1b899399ea22c3) (br 154 (k 7 16 0x119389329d4fc4a579aaa828c9199fc4c326a6638ce98a4aa64855cd2c6c5118ca533d2da9e8c7d4c6198a9d584c78c94b10258c6452204a12c6f22c3192c8af2d64dc6422c9ba9abeaba7f0f948c72bc9d648a32bd3f56c2e90b4b10a8b5c88b54dd421e9d4fcaf22d464389fa6d5b4ed6227f3b5ed5b8988ca1e89a46b954cc7a5ce450495476ea5750f4c4a4c769745) (br 98 (k 6 9 0x252955c44595546498c8d462c33b4c543a591989d7489b644e94687962ba8bece51d47d334c69745) (br 162 (k 5 10 0xa0a7ebaa52954649da8c2c9528cb3a4aac494a32abcf4a38cf9da86a0a3f4b) (br 142 (br 108 (k 5 7 0x1e49da2d3f2ea4cb12bea7489aca98a7ab904ccf6824f531a58795ae471b) (k 8 19 0x504afb0ca457a7f5533ac4a229ed94a3a3e98a462a6b4ad6ab9537068ea7a6341263238d854a333d47d434c6960b78dabeb5d0543938a5d1d5f5ac7b45cafade7f751692cc58a7a49246a32deea38864a931b2e4c742a224ce94caaaab2a52296aacc565584c5a372928eaac8eeb990e288b2ab28a5cc5275956148d1917288a333d2be8cca6ea4ce349ea4e9da7e4e98e94a93810b0b136d2467d10a4dd559f5184a4c7aad9d654a887c888ca46a331294a56ea19f4150d3b4fd5f466262cb3b4fd434c6975d)) (k 6 13 0x54a326c8f6598d4a3a53390aaa44a1186526c9528cc444d9664910e61911465393d94c21c7b4d98e164d92a58659a7e5d0b64395e2551610f291651936536b7))))))
(br 141
(br 142 (k 8 16 0x95136a344c56d31c18a3adacf5a4b353d3f16ba7abb31ba8cf4c55b14f5c6eb69161ab961a3a9f159e89f33d3f89d04a48cf5d459e2ab2a8b6119e598d98a9741be2ea0ad6b3a9e7b2667aa193d9f8518e2d4dd4baacb61292b0d75459493d0b13c93b47ad74f29eb9d9d3f98d2c2f34151ca0d2e9eb38a395ea7d054b59d3bb09691699fd9d9f3654ba484ad3d5b0c5a7d2d831693655da7afe57d9e621893669e93a7f752eb692ce9fa9f159ec8c1474fba85c93264b1298a934fa5843a8e61d3ece292b193a272d) (br 138 (k 8 17 0x44d3d27e9eaaecf30c9badaa1a3296a8a2aeaee267a1ec5bdbcafb3a72283394f69e52d65514b75067f3b13d679864fd6f59d4f4e677592b2be992a2a6eae94f59e5a2de7a13e5193d5ba0e83472c22bcb79e961575415ccaccf67e15d8ca7b3fb3a6e10a67d05594f69e50537abc8c98a7ab09839c8a7cf66e162186cf6ae9eb3a87392733d27b37a594f4dc6cac2cecf4a5ace9ea6f39918b764c5c9e8c4cf66e64a5b11) (br 98 (k 5 7 0x4dc98d2d192978d2629fa329d5b491893c8d6229e9b9ed6d51a272d) (br 162 (k 5 8 0x2c53d27b475dc57d9c68cdca0a52346971f28f4f) (br 150 (br 143 (k 5 7 0x51c54d493dca485acaa9a8e94d2cbb8c32dea713) (br 155 (k 3 4 0x14716652a633b) (k 8 19 0x1470a0c8d535944c8919a34151d1d11a7dd46796e12451acb3911e67974b7b6a763124cc8c9f30c9193e61dad651892e53191d4c30e4651d1d39312aeacb1113288acb3ba7859d1edf3d16dada32186cf4eccb99f23a7d2c2d264aca7b9d8bb65e462bc91adc4bb0ca32ce8f6744c26561a09225e847b0d0b33cba33d0b4ecb09e4f65b8a525d310bba795f2333c29ab6c35881f683750e459cf567519534462727))) (k 6 13 0x282488a9b4ab361364508c2a092354891ca4b26cdd4acaa6a3a528c8b12548791ce41b4fe17a9e4185d92e6b53c52a63891b2512bb3b5bd1e1ee7e5d1752a4d991a6f112824fa3257a7e98a46b7))))))
(br 136
(br 172 (k 4 6 0x4e4d9172b098f15514c5) (br 137 (k 5 10 0x4a5535853731c93abe4e67eba9924fd3b9bcd4c528654e7e9bcb4aba66177532e67e9698f1d) (br 158 (br 81 (k 4 6 0x4749b22f8d1b2ba95e8aa6f35) (k 7 19 0x12d4fc8b26e8ba7e0da8110230a9475244528ea4d2351e6b0bb30c7b3582e53186458c32cd2d22caf284f62531a2992db098e9a8cc9c88d5c9b2410918c8729ca925c9b2248a64f0c75865a8e9e4458d93da464da543ca5a9f91626a8ad8c7922d2d1373f3d9749891948e3a9c9855ac7b5c55d2a49196a64122bb26d0e474f2b7)) (k 7 9 0x26698a6b1d514bd314ae8aad74af9a8cf48caf8e95d634c533253c68cdcf653cb49aa8e988959993f4c6471dbaa8c85ab62172da2a2a116538734dcf72d11b15087419539192f1d5185ec544feaa554af5253f91c752b67))))
(br 91 (br 156 (k 6 14 0x408a2baa8cb1256469d2475d12abd27eafa8693a8e9ba3e8cace2743d99f294ed3789cb4274bd4b6c22f52d9bc542b3154c53b4522a968b0b57235ac8ba392345e533d) (k 8 18 0x68aaf1360c4f68a61d2d5dd6929531a99154ea6e4544ed153d476af9d12da9a8a2f52d9ba14519864b49d5d896b3d164da642329d48e2a50529969138ee2489b064d53d4744f66a91a3b57ce91d4b7124dc9b4288b26d337f22e6794ab4aee98b5633d77c597733ef63453dad8989ec4e97a9ea953648c955f491db55d163192b698a471d23a89af55515b8eadb454f4c5abdd48a93d4751516251a7b43b785763298cd52750d3d4b49ead28ac768a4d53d51d1727f1d48ea615f4653d50e6aaaa8a96a3b7525b8994dac5da76398adcd5694b53d474f655d5951d1725b1d8a83ecd5152ce9da271d4f447cb59e13b75365152f55959cbac764761)) (br 81 (k 8 19 0x9ed6d7b52cae52e6626d4e23d771715ea7a1e43cf64fcec43d1c1c42f21d4b47a52cf05dab6a548cb34e95d2a96d4a67e578b3c8d0f27e93c4e5a9b92d1169f93a36a5ac5ae5378a8b6c544eabb35a2891a6f2d9ece453d0f67852e3b4554d373162ea392346448e6ac545d555153d9cdd456cbb8ba8e9d88f6797d57489a332d62c91a2f531a32926ac526b450794fc9d1b52d5cb162fa9da2c553d9cdac26f155a4b38b88f4a4816794f43e764751722c9b4ee8e6357d19d6b53abeabb3527644e6a59d4b91cb48ad153d9cd844752743d15678cf9d88ca7ccf4568e2469fcd5154f67357) (k 5 9 0x2264a9b4a595b4fe2658a7485a826291f50523a5923466ce4ee272d13a9ad1451e468ca273d)))))))
(br 103
(br 150
(br 141 (k 8 18 0x18f54ca321c359625193d93891cf4b163851a84b950d0f4f5fc6491eb1842a22a1344c56390e524524b73255a5254268d0511939534753bb7c4c63a2643aee772ee22658d051193cac4f686ada565055b5ad1189acc8983252e50d0e93c4d2b11e89d2e9e59d7c628ad2e4a5a84c59593d2c6864acee21c55d0ca35d5674718ebb8b1a84b3316264796321cc53269f2f282a986b4ba8e9497725cc71163595659d1cb79793952cc7ad6528ad6496f41063e3d6b2dc5cb268353292a096f2f898b7186a1315631f) (br 136 (k 8 17 0x949326490e85cbca34f425d7761d6f2ae9e63d2c9f92ea3856a9f6321d0b978c751c63d3e7a10f4f4554651cb7bf8a321d0bb3a3ca1d6c2c64399343979dc42d474ecabb3885992d1614ad5865e5852f51e9618e85cbd479e93d43d2fbf94b28e2fa4eab28ee6285231572f4f48728e9ea7177979772c237a46a5d9d5b438a323d4e11f672858e515292b4a3a38639ec8b42c94a8c246872f93acc2157263ac22ad4659d5f5dcaeb1d47a5a7b2b09fa1abe61a6a34425c933d9764f986b912e3b94eab186c7a78b0d3e5e27d2f5bc3d93e97d867f13) (br 151 (k 8 18 0x6517c778fae431c7721d73133145c98ea288749cc7b08c7299459eacc5869e89852e469ca2b4f50cc6c7d13b19234a5274751f44d6616cb32ed0e47d4385a3c8f90b408814c92718a59a666a649ec665395c9068998a167b1e35a74fd0b21d1e852968591f53d13bb90f42cc948ece4b855dd54e23f6b52e8e3253551d23a09612153593ab4438875391e2d88f4a545599454f616a328641ae65ae3e2ee26116a7648832d8bb22d0eb7) (br 91 (k 6 11 0x2829fa771322655c7d2b14e5088a5d84558e269e94627b2b2ec8b439934314e87a7e8f8b14f51347887a3f134f55a28d8b61) (k 8 18 0x5566aa0a16c70aacd53b89a169eae489a7ab310b58a26c50876898a29d9243e1644c734a494a1d0b216ab9c89cca54559829d93430b68f286c511d48e4eb3b0a8c26b534ed298991d43d0b2b65990f49c975d95f55a7713a194f23ea7d0d47a5a7a324872cd0b4f53552c9495e55ce487e754628767644948bb2ad3ba1c4d3dc989c90b43d9c93c4d3d28f4bc494b4f49cb0eb3b1f13bf8a7d2d3d0bfcd54ba9a83132265396685956a322647519a798752e3e8792954d1d93a8f43ba94701ee3f2954d0e42e87676458323e91a8f4b4f449d0f57d7249d1fa9ade2872743d5f94a7713b591d48ca1986594c9a0abe28735a995f43e528ea77131662a481324b3a1a8c5063ea79675ad294fe874b4f6c2ad)))))
(br 142
(br 151
(k 7 14 0x4d54951453d17a2a624fe93690b0dce2229d6e648b33453d9f9469a84fd4988a2c5391e2d8ab83a26b74d7162dd355d8af1b2889553f9dd546c8d9a2a62b4a9222ab9256d95266a2ac5994e8b4ed9261e8f4b262b0a7e2eeaa9e94b1ab49585554f6d215264da71a5a7022acd52cca12e51b6c93d5562b23)
(br 141 (br 145 (k 5 11 0x27a286ea8aa3c9ea9649d5fc597c93a0e6b0d183dfc9e9dd5b5cc9e9074fe96b3) (br 100 (k 5 7 0xd1baa970708bddb4268a96b30b0d1d4994a6313) (br 175 (k 4 7 0x24e0ea3c4c2ee26b72c4346569fa534b) (k 8 19 0x47d3d5b2ea8ad0d2b44c5165254a92d1143baa26b314f2ceea167754567a5d54f25d3f89a4cc1837b2e55acc55c1d4f49d3fba9b2a2a2b4713f8991e56adc2bab0a8ab2a8268e3d174ee9e21e7ea3862d1d574fe5614262d1d6f4fe26149509a262df4a1a7ba151e0e25347253174fd674b22241d1327ab3226b7a0dcc2c53d52c4fab60e27ea7c4cee2db4b2de562269e8badb529a5ab51e262ad5254b1e52a51d4b5c94f6282ae8e49d056769)))) (br 131 (br 87 (k 6 13 0x10e59c642912579524992969e95a68962d527a4a962c712b439629eaeb29042d2cf268a529e92ab9172ab) (k 8 18 0x18118632ccb1298ad26c9934b3063d9a35b12b4ec3f98ea0d2ebabd851d2eae589614a499357024d437ceca5af32b8a8872574b2c68a2cc776c8c92eed98a3a7d2ca59ac599478b13e4a96651aac20c7b509464ad6cd1ba9e4a59415a53d55c5ccec499474b0d13794bb9946ab3ce1ca5ab6254b19d8b6358e655d2731c4f192b33d85690c5b2cc3db1cb718891a972b1bc7b0734acec516564f6765549923554872c5864ed7b1ad5b29691caca59ec4a94e68a0c5890ec30a13146f2594b2d8553d88448e563d987a75ccf36311e314689c4dd96c23c999d86e39acc49ae637d8cf221499208d52e49e314d10f2b32e9231c4d5accb9a47632c623d674b2c6a5e452a48c5c9ab4b43862b0e368ea4fa3cab518a9a46ada54a32ac9aa634bba8a5a46a7284c5588b0a8a6aa52ad9577512aa4a53632c6b3076c6ae67a8b)) (br 136 (k 7 17 0x1451874c57742d234ed2ba7d2ca794951e8b3d028e62a3d3cb391dd4b1931bac4c48e62a3ab6a294f56e7659a868986ae8e9da875d52d634f657671434ee9e91a5659a275f04ef0f4fa59234aece9eac64f5454d6eb5716e51853aac7344c4796ea32eede2ecabe2c50ebabcae2b2a63995c9351b33d525aaa2cfca19b2a288f61d462cd474d6eb27) (k 8 19 0x17b1163daf65dc7d2b115a093daa89eaad2b4654e31d4262953296c39169fa3c345274fd47baca447a16ab51d0c52c2968fa8f2949d53bab0252e8aae9544f6324a6973f0a3248caae8954f572afa1ab4898a7d2c68cf4b127b13478b327a9fc4d465b8adaba8ad049fa8aa3c6461d779aa56638a2cd5298ba3e9fd2e8629e8f5cd1f2c447a7f1328cb7d88d92e5494a5472faa3a87412835f2dd6926a5ba8f1923e5bc8f4e5151523e91a4f75ce85baac5b23e97155a1a268fe1c2e682c0af2a4df49aa8e5bdcc58d7d6916e49a4eb4a8f1948f264a53d44cbaaba8ad0f122eab4c64a3d2d23bf8b49e49934427d733cad2b915eadb0859a56c1a8ca4a573d11fba8874591fc3d2c41ac6aed5)))))
(br 138
(br 158 (k 7 15 0xa7a2cc4ac297a730725e61c442acc75997299119564a5ae66a97a46d514e50adc1ab41978d59aa969192f4454e89a5644ca74e69e4ae0f6324698ae652e56a7a8652ebe8992f51d1748d4baaa333f12f444a31ed4b4ed66a78b983923958a3368d5204b94694eaf05cc1c979da8ea9a2e4bc9da5ea3accd1a08abab2a1a9f3b8ca471b) (br 70 (k 7 16 0x1072262d90ed5264555199ca62ae9194ae764ed311de2e9187b28cd515236a65ad97acc5c9415c55d6a9467d0b94c94657a0c48d2f59aba41d2fb185cabb41465238d8a0a2eb35767e8f12f83a8e43a2e2657248eba952628791b2db399da466146d255716b65ec51630a59790e4a9628b2be0e2bc7d17d3ca3d46a7) (br 174 (k 7 13 0xa7cc52b48c20f4b5c8b7accd555247192863462222f31117358382ceb26ccd4d16aa365d1593266aaa9072de322c657cd4c946656324c52e662918746889f16c6a946b314683a9cd13e8b4889726a907b1b0e9fa36578f446d0ab093546e222569ac1d132ccd12e93430e57c1e6a8c89aabd634453f4651b95a466d) (k 8 15 0x46c9ccbc4bd899ca1f173248fc8c515232e4a19cac31910f9cd64a5a4661caf4fe326284ae96d5215075c8a32bd433532a8ca46167614645088b2c632d5296b99a92b6a48dc8d0f1b44fc8f2cdaa5196f35466b29892f48d39aa91f41c1170728e724e45ccd5aa2973548e23996f4a5a26142d537ab3871aab9ab3630135a34157e7295a6291c6efa4e53155541139b6aaaa0a629da2c98aafbd14b9aa62aab2a1befb87262aaae6354df6312b4467247d31a0a3291c6f3a4e4d54445be1c83ead63088b455f9c9b291c6c54d615bd69cc8d55867e2dc35c1f0e1a2d541c864d4b9584d5b19318ddb71a7d))))
(br 98
(k 7 14 0x2e4c94a96251a2c519e455d4b8396e1466d9cdb430c5d134a5a2caf83a7211657c1cdb5d25e5186257ab49aa52649172dd1b41d614e6ba25687ce4a5ca4c92731946861c3c14e839ad5e1886b0b4752aa362091b2ed2c9f8735790746636a356d142331352eba979075f56d0b742ecea5d768b55)
(br 158
(br 106
(br 86
(k 5 9 0x1714d4d1246a5d8c2526b83a5697946af246a5cfc8386fa0a4641e971b)
(br 104 (k 6 12 0x10e0b28d21d46579564a52349acd4f22e88a5e4e4919494f9196346a3ca5a8b2b11b5d6824ee9713) (br 92 (k 6 12 0x91aaac69294ae975d1234683a3427913cfa284ba59232a5a57710f23a9323645d2caba1e4a51883a2725946e144652349d410ba22d74f2c6955c09b20e89b35) (br 71 (k 6 12 0x165494d431f75745bd16d1685ac61ec939f97440a860d2aea09671d67e28d1644513b183e9e44113e71266eab3) (br 65 (k 5 10 0x268b2ae9029a8fa7910759a9eb1a2c8c8a194a7297a464e47b75075509352691aaf) (br 89 (br 70 (k 4 7 0x2ba409e440939465713cb025928a1c6ba99) (br 76 (k 4 8 0x591044d21cd910e811c479) (k 7 19 0x14b1ed42558471dd265190e3f9e4111191d4595094681081508d4410ee259023f9763a90e529c49587e124bab6559aea9222c932c8872949f28d02465495666a7d1422088122cab28ca13e8341b35d5c5353e8b23a8a12bcab27ce21d07717d4220820a04b22e8a13a8e23d09f2947522a922ca6a4d))) (k 5 9 0x9f14caf458f663c408ef6321d270728c4fd634994713)))))))
(k 6 15 0x6853f51e3295a528bd0c504605b18c952a4d2c94abf5749eea05dbac64992a42eae4f25755f072ca41d86302d8a52b898719aec452f25e5557d58622d9))
(br 162 (k 7 15 0x1552e45c8a08a38cacc8ca3c9789723e96b9b69b441e9658ab252d7225e51acca5a3c36a5eb9b6cd4a707b4455e46d294ad3ba590f4fc5bd065e0c26d28487a05464650f52c8fdf4167432630729d2b256964a5193254652d2b97abca090fa5d8d3f9aab41725359a0e2f89a3892f3b8a322d064653f47879688a34bd5a8d) (br 154 (br 86 (k 7 14 0x5052352c6c95264a732f282649434e69618d1923253e276b28c466265b286a7e2c91d6c465236a972a9a534b10f89aeeea2723d976a5dd447972d9979544655f506262cca7518b329e9644e5f3f083b54b925696355461ec5ccae5eaf) (k 8 17 0x296d5272abc1ca36349cb1b1920e519aa26e0411e79605aa428af83ae41e5aa42b6451a8431cd5509111662ec1cb74a852d2a89c442145d4aa27073557254cb15390750cd512b6aa8483a9c46696b9b68b1a7f136454baa8c754d292b2b922251acc9b5d27222e0e518498be9d9564fa7e45b547b27ea35993f14658a2c4668e14986989e51e0f29cb543ca56b750895d2c8ba1e9fcbc97c1d72354958499e4a5a2e0e8887951a9c51ac64e4c957e26a5acc45911479136aae6fa2271128c3ca965191707296ac881519596aacc3c907639135554b948c78ca844ae96429aa10e4a90a7913e4392a8b83ae6ba7d)) (k 6 13 0x1a3394652911759a9e83a2c790d19ca22a4df451a0e8991352e5291d744d029a32e0ada40a93395756622caf418574f329464a0abb3f4789f8f28fafb39575a28d))))))))
(br 93
(k 8 17 0xf68a91f27d422c952b7137508b254849adc7f25c878f91321e1e5f089a051f2456e4f98a771ac2c4ca3ba326283ba856e4f92d455233561e8f11525c8b5b85ba853e27cb73161e9b12e6a84da5e2e4bc4ba8c97ab295c4422e2a4bb561eb913125f235bab42ad1789a7a1728331443acc9b13d476629192d8a88759a3c6288ea2b6723a8a9251e879ee5e42891cdc8e97a204bd27c3c9c4992154250cbd4ae1f2f5648ead24b54a59c4e2217f8b937a793e35cf423cc52cece4551d24859cb53d4551d1ad432f11e4293259e5a8e88ecbd1f599368712f96a2a8ec4e3645426d1f4ac830ce5e1368ca7a8ea5c5126aa54562617c968faa53ca844565e4751589b156e4549708f9ba3e8ba462644997acc59a6daa48c4ec541dc975b88e418d648c974551e4ca8562c7)
(br 91
(br 83 (k 0 0 0x0) (k 8 19 0x47afe8f92e57a4c4b47d4750758a5e89b142be2a2758a951264b98a23ac54aaac8e92e52a2a9683ca75454752d62a6c4550683816ec64e8e657c1c5117ca59583ba3f0748c9722a4ba4663d5f2bd1f83a0e3646c46cea2793b2f13a8dc4c8712f476464f51d4be0e529e536a112b438531193d8968d95b95a862613a8c8fa8b17c22d1b14e269f04e8f2579ed3b16d1b17d0246d524fa860e0f62193e489327515c3e8bab124c47e3a96b14ee0aa8d97497cb51d0b43a8f231a7443d374b65e4652b41e261f562c54788f9631d0328e28f17cf29d02f9e4c94e8fa1454c60f674bd2b44e3ac54a89128c4f16c8fa5c519dc8e96497a262792325f073cb1c3ca7c23c8b4e87b144fa8ea5ac54d91323a96a7b311aa512323a9264d9674be3e4bd134f66a4a5aa62c1c2a67a4d51d4b65e4ac8d5ac3))
(br 99
(br 106 (k 8 15 0x27aa525c46ea70723f2315e46caf24e0e27c872f8af17e4652d1b4ba0c21cf2579cc24d671cc774bcaf83a464bb0c4eadaae88bd7d6f1174453a8eabcbfc7e961e459127bab0e48cab51ec75f156529336f106279264cabe7a1e4811263fa84ab2949709a36a650e45c3798655dbd1f89821e7aa11b4ab25c24a2a9d2651d97acc2685a8e97a48c974553a8583593b07295154987b0da529024e8fe332163d9d44397d668f23247caf5745f1d4f20be792c9324f497a26128bb1b03b9747d1c4920c85d1f6329d0be24c9927e0e1f54a792bd429b139b6b1abead2ae82ad2f4e90e4795f2ad26b30bebead2a513a3ea5c8d95e58a5f239e887db58d5f443d748ba2297cf68a155baa8b291e4a2c65238e83ece48ca762ad1) (br 131 (br 138 (k 5 9 0x1733d5751d2f4618e23d93244c955c99227cc38ca7444cb16194b3262eaf91fa992b57e3b1b) (k 8 19 0x66932c4a5a8a2767a979627b0b91b466192b389524466b329c97ae4f62f85b508d41ec6b891864f9274ad3d4bcf7111426897244eba49091d7c91e3c6f45d269789b1ad8617dbaa8b3d2574b2c52f12f5c9a3673d9745394285226a29425ca6426c932ae7a1754467b29465391399ed74619264d93b5550af41b56d5768ac50853e95344c50cbcb14e95b4ad6b13f532ac8ccf4bc97264a32de97f53f0f4bae84ea3b2f10f1d4a14ed2e8a464648a1316ba2ccc5b69199e9e4359361cc9b2ce968f0b99867913a954bd722758a52d2f599ec17cfa284c98ea16ea274958b3a5a7b5d0932e4712ce9624cc32ccf60e2a1addd4aa48cb12544e9432f47445c6b2ae975d2f4a49724ccf55f35)) (br 141 (k 8 16 0x4ca751909bada564c63ea7a6e20c52a8491a6c47932b343861a8491b45625051153d37898a3b7eb3685772cea510659a84a7c8e5f2d058cb55d2bb37a0937918b348d374c4b18b88f17150cb4a5a476d97c5421c6f2c49f22a5ca4c9522ac322a9b3449ba2a97acd1e4549c8f2a125eb34c92f4dc97a6f2d3dcf410697126a548d1e4c6ba2728c9528f8aaf495a861414b5668f282969931529eb388f59c8c91a168e11f4f4ad139789ea5f4b262afd0ca5932b33262f1d) (k 8 18 0x6d58a272d18a58a754525a5895e4ac553d08f27cc39584e95f1525ca5358ac8c6752f49f2950f23a994d8598b34788f48d872d3161613a968f2b32549b43d5624626d672d51459cd4c512d2767315166628b34ea64e23151d08327936629627526a96a2a8e97a22f352f51d4572629d6f47d2b2cc668f1664a8b32ad8a47c3baccc34ad0b47d9c29d1f0f3dcbc2bd365e8f21432d1e51d4ca1446555598b323d4a988b34c6ba23ca12cc528b093951f0b676fca159a472f166afa9e97a474b25f139684dd2f598f64ba4629e632d9e92d44c4c65a4ea84952633d5e83d933774c52312397a272d62897acc989664ae468f0be3692e851315a6cec9a567b16691c9e3a4f51d2f41d4950a23a9ed7218592389329d28e87855d9c9b43ca1979319ecb62b11))))
(br 131
(br 87 (k 7 12 0x26a37ade9984ec8c459bd373586f43cf43d86f25d234ad169dcbc4d46f1367a2466b8e9620f2812cd3aa109d22ce25093251a548ca4651a5e26f2f9aa7a1332f6aab42ab2f5a5374668a2352a588a2a8d2f2c63a4e4c94662ac5) (br 75 (k 7 16 0x11e1fa3e87a6c2c49b47a1e97ceca7a3f5b08f2e90e8992a4d97223b134bd8a2b93347cc53a887498c558a2c5ecab4ee5e2084c91e4d9665ccd4179271d4544189814572649b2409ec611c52a1ec992ad0e1251958a7427d1f1326aa2d4262966316f612a5c98a6aa2c3b9d8a2b14f6551234791d4a51337afe4551324e9e4fa3f1b) (br 79 (k 7 13 0x3548f0c95697262d6c5189ac4d3d5684b14689b151e1c4d94a89da6f2f09f13255664ac5b5ca742ad1e4ec751249ea6455a3d661bd361333d5d497e6542790a3c3e8a8aa3a26ac5aa887a4f3547515898f22e49b438991b4b926a62ab54623c9b0d649a8449d567a8b11d49e2628251e1cab4de7b1b) (br 59 (k 7 15 0x12f17d5f16c6a9bd192ad236f458a5f6315b4585ca2cd5b59577508b1ac7556919365aa59954509227923f1b051a6c4d92c6b2acf225e58a7a6aa2a4312f8ea7a6a9549d9cec661d9b46456ada2ea3ea3afa9a85725d7c9e9ab232ad1624648ebf1d47e368f) (br 55 (k 7 14 0x4f45a84ab1567128c9c8b2474bd4e4249b29d47d164087b3689359a3c4d5452531d454d90f62586645acd1e95025a2cb347a6c8d9564e91e22d2f9a935a29352a5399e8876aab44e91d22cf28c9b22c4e61b546c5) (br 47 (k 6 13 0x28c2329d5e9523c810cd42f47d168da849513a3690245845cd58d47d428f04eaf5429b040a74269268b9a899cd67a8d89b47d1b8eab4368214a902c5) (k 8 19 0x1632de45a56558bc5c9363749c9b85e978ad2acd64389d58d7546cbaa26c1d5c4d6836f0c54d73e60d9721d5bab8550eedf370cc5095a629aa9aaaf2304e9792f2c5362c7234dcd7872ac860864b26e919267b0873da366d09c9b8ec451354752a592cce612d471ac3980e3568e314d72307b21a8e472ad168f11ec991d5097a6292b48cab1568f97893a8a3ca5f1d356ce315631f10244d2f2c4a311627542116219462add55a879a97a11e8b2c4a38a8ad6ac3c4593626c17a56a390e2c73b4ac9b22c8e8f2ce315631f26a25b4240cbcc9047ac6432cd164d656258cebe11e59c74ad31455d1e8fa7297cd430a5ed591889962519479789b22d0f352f44396251c5456b561e2d93c1173547aaa4768a628156438ea3c8e93d0f356ce09d22e6a8aace8f51945454c55889189b28c8e9b9562acafa4655a2c4f59a3e7a57)))))))
(br 135 (k 6 14 0x994b425d32c522622eabc551e578f69192ea30714b92d14f5869697ab3151469748d1eb391548d2d95c4458c8b274972be2a29e95a5e8f2be46d525eaea729192f969aaad) (k 8 13 0x2348a92d275325992f2f12e7125a4b8998ac6c4755b3c93a516364793646d424bb544a93710eb397ab423eaaa0a369b88891e7925e47a169d46d664bc8b46cd528e2a47d0b0ee5088759a644d9662f8b326d134793e4ce5f111729790ed528c2f4c54751e59a531b4bc5c3698a5acd544451a22c513a62cbd1e4c49b98b2f95814d2b629332f46cd58f91128c994a89ba56474d58fc8c88a7294993315684651d3c90ed511d4d52a95ab31112a43a571b0ad1de361ac793dae7172724ed2b42d11938958dcdca58d5438d54792a355352555a4a54156495456371f0f68d89acf4772b66e52d1b42e3e42d4b14c3592aad1eee64751595cbd66af))))))))))))
(br 111
(br 89
(br 141
(br 150
(k 8 17 0x6191e499ec9788d153fc5599e4992f2fc79b48b6cbd3d5ca3225e9d9ec294979788c97a3b1534eced124a5067a33e268297e4dd4759c5068e88cf4b3bfd132fd8f5d15f51e822c74134d114545d9a6678f2ff9e9474546b98e939ecff978bb314ad0d39ea8667a2aadce44ce246258e445a2619a6a915b47cf254da45064e6ba8ed98284b98e8fa4ee0b7e50a7a7f24f5b4bc7fb5e2631c40a22c32ce93a8e935fd4c5b505afaa68e8639ecb69af6b2d2adb426f0bf3da965e35e8e54d1d14552cbc46294c7a4d6b24eb7df497ab747a09132fda74927a9b98b44545a38a0d1cd6b3a3a4457e1fd5b50519899ff2b)
(br 142 (k 8 18 0x992a42a6d25ca2a5845d3552515a92aa4c4965292e4624fd53252549a29351f7259ca9153692e73b3b27ea997962569122b6aa52949d942552627a5f8bf48a4e8a1871a20a93a88ad24d61b4d24548b3aba9f9bc8ba7f6b152949329333a819d893b2848a5669d1469d4569a49dc5c9323caea16b35a8e499874bb39379786f5ac8124c832752a4a549292995f8995260aaf097c5c45267325492540af61658bcf53150ee22bf6d08c7b4dd15b389d113cc8ad266e254a4d4722692a2a81a992f20ac696ba5db4558594988ca59365f9ed41a486f2969ba049ea925fd1e56d90912ce97a8f2ba59314fd2b5266e4f5132fda711) (br 130 (br 174 (k 8 19 0x15327b3b1529c8a0a8b5927b692a5399da339d2c67f89e964a9266763f093acad254a323124a4eeb2b4a721273b4c9347f8590fe9e9ae299e461aa4999d9dc9f89c9aa8aa4a79464912a4994f4454f240a327d4984da7a7912249624712649a12240a324c952933bd9464d5f51d7d59d519b91351e7251449a8f3d9d849ced1730ccf3bd24123392a479465153e85a18667a8f411ed15204da33c67d2461cecba30d494653aa111735cf21c84eb5d328c8409ae4946499a48a49b5a2af292a59495868a267495867e4fc8b9ff3354d4b51e7a4f5139d9195456144e4f11) (br 86 (k 7 12 0x2663991b455043991a9ea8f5115314257cfd023692a244d3a4ce48f9426189126cc349aa41039924495a2952664a9506a21863991b45a4a7a28553526729935a204a1cc848da4cea7b392b375a48994aae25d4a4d15a319) (br 78 (k 6 11 0x25682889699e8af4ed119c9415c6f2792729eaa24f68aa0d245d6931913d31692134da40a643e986a09ae5058ad9) (br 70 (k 7 16 0x4916502488e2bcb624c953454948c941544f254da48cc545a5159d8c33449caca79186a9498c4ce51588879465492449957cf4a08a99e8ac924a94668a51559497329ce748c871264da314912644dcc9191c5024a89359d9d47cb2b8849a22cc93dac9e4c292a57a6467676598b945445a38d) (k 8 18 0x36686b9af289af6b38d9b0ce4c7345492726cc942eb498c8b4d2541099cca32b495345454da565192a450559a9ace8b87ad2b644d5464b6d292cc8994668a8aa4a13663ce4d15256d2db253e974255992a4c7526723664a56575496da54e2b9d24a8aa8b8d2cab4a7e22aa2ad250d519cc5f5a2d295e086c942aca553b2c82962f51515695486ca323ca5431276592a49cad26dc2947bd83e8e2d91e4a946454da6e214abf30cd31324bb54a3cfece12f619a667a54165328387fce4db855c4446a2a2aa6a633ca9a4d6506d254a99caa28ac458e5a58946449a4aa2aa4b4a32af445a20ba911b4b6aa49fa6e97d44446a3a52daa2ab2a3b645868ab1a8e69ce5410928c9b254da6933d))))) (br 146 (k 8 14 0x2828cb651514b4dd19ccae2549f43ea538d2762534b2693b2ed7452d5d45676b38ee4fd5e8fa348baa6a0975b2919575459d8611355e0db17257412a5b33d0fa6352915f17514d95752ba594bba86991b172aca5ced47b3836527172ad2951c6cabb3b9e9ac2bc938b93ba9abe45e8e69a324ac2bc9331a333d2b53fa08af285fe9514111a6aa82790f3790afafa832907ed94652608d8ba52932833b378aea7a9ba4e9fcec24cbb9cb12949526cc5cf645d2b51c8bcdc54d052946586bf) (k 8 18 0x14945cc74aca0abe9bcbc184d12649a2324ca36da1328dbe929266ba2849724d5abf0932347db4aea505b25ca324bcff0d63cabd11061a0b646caa73b229454e4d94ecb2273734ec4c8f365446ba1265f8933cabc8cad25791999cec95c45a207b248a23e97ea10bf249b2711648d266933d15351d3bb6911ae8c6aba368fa4a8952ed646b1111a33b54ee73d2be45ea6a3afd136989de14955c5535f49d2b21b31741d47a9ac2639a33d1739e989aca26b2d768244cbf22e8d2773d4fc4ee7a89d766e09da3f5958545b6a7b3f15e8fb455d4ae331528a50511296979195057f45c689ba828d12ba5a824e5296c5112657f45be8fa2352f2fcff5692f254bfba85fd1513b68234ad40afd2f15a97adb49256ca4ed192bc4ec41176962b45d51d7f45aeb14a9)))))
(br 137
(br 150
(br 107 (k 6 11 0x4fd729ba7d5313525c6f5ccbc9aa92c313b64cf61dd3e61a743597673186528c6a9b1cb598e4d576ff) (k 8 19 0x10263d4c8fb0ca31375da76cf27695b9c67bfc67aa654d8552494aa767afa7e1a69f20aa9a52cf0b92da9695b0e4eab89f2beabacec34b8cf2aec3638b931d414a5cf5b03392f534dd29314d12742ab1d26318de2b4a88662e5399db44d34f89398f8d154639bd861a2374ad6711c4799c7731d9e33cc734dfe7f0ea509614dcc72932927f354759e445356189bcd5572af2b2c2b7cfe764acc77fc6494aee4baae639ce13739ed6c794b493fc5fab68fd4c9bcd53f3d84a6d6c7d251131c504da50cd53f3589f11a6793e399dc9d4dc6729cc73fd7639cc734463d253f4d839f42c7a227fd4c2fec2b7aa67fcfe772f))
(br 138
(br 115 (k 2 3 0x1534acc7) (br 108 (k 5 8 0xb1a7e95a3acf25e9d9ec9fa7a3ea3a93135c3a56c3) (k 8 19 0x1a32f3fcc30712fd5b4db464ff1a355399a95d61d511a2d31ae9dce84693a8ecfcd14ad35dc8c39329c9e446a82aea3b3f26ed31fe9d0a89fe8c9f9a78d1a295ee45cab28ca73351195134446aba8ecfc9d34c7e1e5192e46226707282aad5cd726b3726cec2336d1335d2328d9da3b6511a8e82da670725ca74de7654d3b476ae93186a993d2765e7f89d4f483a875d9d95dab95db2a849d8de978d12559e275871f)))
(br 147 (k 7 13 0x102a4a757d20e5fd74a4aea9c8c327d2f4e894a7365554b0a529cc44b0aaad9ae9292eb494e51f3652f56cd44e95aaeb1450926aca5297894a85595454918697b666b3d13a6a89f9868b98e9354c77b289d5745fdf6220cfa9a6e619ab5d1ab3d22e97a75b230e3f05094d255d54eb62829323e963da56e7) (br 159 (k 7 13 0x47d312b447cd956b7b3515b7515b651b2a492f8c8d99a92f62db49ba2299a76254d756d332226ca83199a8d962a575d26aba9311b28fcd6dab29354aebad51aa4d507b697e4cc6ccd519ae9395751a62d548baa67fa5e2d26ccbcafccd318296525ed99acf4829114ee322227b27dae19f1147d2a274c727663c65271d) (br 165 (k 7 16 0x13d8ba6e8ec444460a45e7a45e6b4955c1aa8e9bcc32fc978b91729cf6d92ab1f0c74dd614a62e9309ec462eab90550a7c2c31725ca788aae24db35f27a82a6a6c9a6586a33b17263a52e708cc5c56cdcc754e0ab688ba0ea9c15299e841d3a4a55a354c7b6c5e6a56dcf39) (br 168 (k 6 11 0x1414dc9bad6978ad988c74de67052665fabb550c73455d4dcff99a629acf48f93d50539524954be66e7172c5ac2688e76392688a6b1d) (br 171 (k 5 8 0x8bb0aaea92525634ac69ce67ad507b4ed2b99b9c1a73b8b93b688d1b3a571d) (k 8 19 0x1051cf3d293551558baf6afa571d1558fa22504d35f44e93f054bd554f6925053d525cf7527aaaa3a274aaae48b94ed56066a959ced91854bd07a4907a184e95b1f59682be93b284a9aceb1ac2aca869da6a99df4b0e344d9769dac64e9a6ad31a8d829071765f5aa9d2329a97e83db4a4a34c5aa882afaaad4cd12a697d252b9e9494ad3d73ce4555199a98a9e88b9ff374d5534ed5b829ce0d54d542499b24d6228ec5ca4a22c312e5f9a6afcec9dbfcadb9e675d))))))))
(br 127
(br 149 (k 5 9 0x4b62293cf499a8b174646aa225155d4d6324651162a5aa32552f) (k 8 19 0x3545b82aaaafc9d5735c82a326bdcd374b56716958e2aa8a8a96cf44de2235cb650a8c6ba4e5cd4eb3a6f2f39c9689b9289b8ba4e4dd175d92d0d14d62ab4aa2a2892c167e96dcc45cd14d62a96a4f7f0cf8895e2b5421fcee73d9c96cde764fd274ed192541532d93b3b939ae49cee73c16b6d31190ef171193a96e7641d29465172753655d0c54d37ac892c49529c93b24ca12bce78a9159693554e4e097adc1463aa6e726b2d5fc4bd359692ad7161a9a7a68cde222765453992c149aa773d1aea383a5226b3d111286d6c5a765dab7050992948d315366b8c535d079d976a318a6b98e56a562f33))
(br 115
(k 7 19 0x11f4754923a52e228a94b50c4ad4cd18fb4ca9a86a494b4ec55d4cc72b73f8fccc56e66a1b0d2f26292a3a9ea2a4549cd2c951519ca3b2f8fcac2ae66a19254a67661867cf54b95c1c079266b69d54d2f1a254d14571cca59463cca4b92ec9510294afc4992e3994ac79984accd27958bb92e16c639ecaf1dc97ad95b51477958819dccd8717)
(br 131
(br 105 (k 6 10 0x16b55e678b4ac40a3f4b2965725612e96cf08895f2747e964cc414bf256676b1368f95e9c91f9fd2e2e7b20a9face99a56a581342393d2d0588a92ab) (br 149 (k 6 11 0x4d51d1b24d64ea2a7299a7e4d533a0cf44dd8a67857b3e7aa31378bad6afaa6a389acdd5f61afc54d9b8893657945475638ba8e0d51e6229a95f2767833e4e4dc45574b) (k 8 19 0xa2a0b3b4f4414bf20a9e97f3517f499dc9c4f66ab8a2eb1882ceea64d5535fc542fd294d97763e4e08f4b013b548119d7e4be3c1ed7eb989ec9d1915f25a5ddc2fcf63f9d8932585f8bf52cf73b2b8949727b3784b1ccd726c5054646525a58c582a7b3b08cd2e776b4f9355749dc95314552914b4a515466bb11a382fce6579ec3d92c9327c5f85fdad9b3793e49a6cb59260fc273d81e4f6a9b54b924cbf0f6c74d8c0abd8b0b957d149615f3554daf4b040afd4ba2a7a9a9b26bac24e9051e42be964bd9c4bcf44dafdaa5150554d8a4f5733b8b95554d291494d553828e1b5f05b39379e91f5fa536b097828979e8d55fa6c5fa7a1356b1e60b3b619054fd3d0d182a7a9b8c7a5c444460b490c382a971f24a829369e92a63a4d5733)))
(br 147
(br 143 (k 7 13 0x26f353148d595155f5250b0da5753663a6293ba292b4a4d39693f344ad92d2cb089d94d86179a6cbb0a52e568c93534d253655a9508c9ecc39d9193466633da7052ee1ccc337a8e2ee37ced474b526bf) (k 8 18 0x594d4b39ae6f16ca8a7ea98e6a288f6aafcb3d2c56d3bd78b60f6abb548cac2c5345530f75ba58bb56ebe52dae57efe55519122354c531cf74b0c73d9275b1726a8f73b082d45756a98a5bb9863d45630273dabc4c91a4a98c2b48d4098e935fccc378b656d6b20b4b5ce6743061998b92ee9d05b0eee6c5a86576ac5fd1ca1b3e76285431ccd605d3b97f3b524a14457603b254de41abc9f17e7b2ecb39773b1a25fc4696d32660bb430aea996cbf35e6b97eb39ae960ef5b3d83315ebf16d8752e76c3153a8ac657925474b0a8b3531e8227ad5475351536cc946ad5f571452b64a9aa84aead311a593d27c35a8cc39e4bf255a628a63c94d5476332b))
(br 149
(k 7 15 0x4bc952fd315a53f4cc4693b1512a8e97ed352c5fcb464d5158d8114b5f4d3504adc2ce5319a86ca3ea5b54c297e69a329b97d576d298ce53da29934c45f53bc29859aa63396285fad2af47c4cb65318e8a28d9a5a8269a33859288f54cc7332c4ad2516724f51d6ccdc4e67a4ab221fc9557d45ac840a6e4aa8a995fb4e2b17)
(br 151 (k 7 17 0x8ba5288d15050409771734677152a6a5cb53f2965f98e35d7729c68d9cc75589aa5c4d9dcc76183ba2b3515c6725c9ad5c4bd9cde2a70545426cbb52e6aa29558aa0a9d1519aa8a516aa8ae349a98a8a951829f4aa8b92762a8d082a056ba298aac951365453566aad22254eb641519556d650d675d9519dcf42bcd94093b47cd9b594b5566b1d8ba8f33) (br 153 (br 139 (br 165 (br 173 (k 5 9 0x283455545156d5ceeaab97788cd458575a2b142462305) (br 180 (k 5 10 0x4a4b957a3e499b31d2d66b575174bf6ad146395d524d1295ab3d0792ecd94e9a2a99436a98f05) (k 8 19 0x2ceb5aeb451fc9535c1eece1733d31ee64f51d9b93da1ddc2bebac0935cc93d9c8b68f6af5068a54c6128d114f6ea1ed11285a66d1021b2abdd5cf24482e653a219754e4f21054f6321e9ae4a9b55e445a61915eba945544d92e5298e8579a7456aa7a354c782aaa350bf9aa8aaaa0aa5119345612b68a2ce9d2b66a545395d4bad153b9e8af55cd947c9363c5ccd63aaaf64a2a5246451d149557b3e4f5ae9d8a297294aa76717263dcc82a8a8ecdd43bbf2c488f2889a65dd1d566eacc8ba9aab6c65612fcd10d5b9acea1ddf02c6949566a25253b47d61444d32228fdd68bbd276476ee6f5c75b55967d8b4ec63a865f929b3a6f778c870d53bbd9cbf62c88ab28ecdd1fa29752b53d5551d4d52a11dbbdad35565afaf1454e4d94e89eb32c09234523a56b653957894b0dc735cb3adaa1ddeea4753d2e511285a7a1))) (br 157 (k 6 11 0x1675653d1a3050aec153d6a96c464814158a6b9bc4fd464aa0a97141b99736253982e6c41495465614eaa6a29724143dd9d1f6ab4c11a8e98681a2aa62649b25daabf) (k 8 19 0x509b23bafe8f9ec9f24c31e0a4657e18a8e9ec8ea466e285a77708c4f926146273d8271d92aaf0f7630952363a6a93ed7119b3b2ebfa6eb19ae4b15e6aa52cf896399ae5b1aa888f6ab87ba487b3ba3e34ea220a5f896d554d424993d2553e2347b35c6a8e663c149511a8eaff369b03798e5f1cc33abcf66c85f9ed424f9264149626e7b2d911104af2fc791325cc55593151d09a6293a5095e49c1449a55378b03453f8a9415566a6b9e93d4552a58c6298e1e581619ae0a136b195ed52e4d935c4fb15464d482d746a98f3d20a159368d252ad5f89bb0c930af57cc33b88e7b1373592ecf5b17e5191f132d90f64fa84e60ee6895b054f4a32584fc451f24ca14d8d947daebb))) (k 6 13 0x9b12ab3863dae0aa5aac6f1261e43d8de568e6bf3b8ae254935392e6bcecaaa5a296b5a766bafc9b1dcada9ace20a4d9dc9735e6a1363bd4d8ec3)) (k 8 17 0xb3cfcd729ccf26a9f86f828a9e1cb6a293f1bd67cd882a32aaa6a8e9ab3f27f455f91f346a9d9e97174f53707b4e676a5aa64fd9e26d1f24a829535fab22fd5923305496729ecec9dace20a5fa2292a733b8fa6f451424da3e5d895416774309d4f55e9d93588a3e09b8cb0e27dae4aabc2fa85119f840b54a94d505a2d2e2ed31368f953344952fc4daceac9a2545379e88ea6e794fd7e1e5892b24df12992e53969c5e7604dd14d7255a717a1c548297f2d1055c4bf31e2a08f828d554d7e4f49b2fe2a4e68b3b17e4d93da1d6e2e08d274adc2aeeb48bbb3d69a1c5d37a589bc165ac3))))))))))
(br 99
(br 97
(br 115 (k 3 5 0x4aa1f134cd15) (br 107 (k 6 13 0x16c770ee2268debc32e643bdb5573692d288773dcc446cee274755091b8992d4c5855c5358fa1e4b622972668d89d15cb150a3e88c1c4d62699a36b8a2f15) (br 77 (k 6 12 0x20f1147c4f62a4bcb40b535114991d4da0927d289512272d10f1b2762a20a9306d1dd26288ba7d1d48dcf449a760e0b2949d43aa1d2ea1) (k 8 19 0x1dc7d20e4b506992a4455078891f41c9a9d06b8883696d0683a7c27a96933130d71f11c772ec1f52d266269f082c4ebab683bad6a5c4d2b43e5a26b139ea0d9e16c8319c1d487679ac6f1cc772f8a78cb1327a8da56831cc47d0b498fa4c9dc14e261e51b41a7cda15d89a572d544418da48c6c8c9729d8a84b51589a2e5b0654f51589c6c8da3e772270b4b8576b695cd515236858fb0523646d264ccf441a8695a3685a748a90b46e0a5d51b9ea7c89a5cb183a844b49a8f92e3b833c5193a1e8dada4ba2a5d0343391f42c676792e98cb416282b3c5113c73968b41767a4f507456262660a20a9294c77195073c9b43292b42d1b8392e8aa75428f11d41d158889d8f846ccf8292e98d755520b4511b82cf49995d95a962da7b3511f8dc543ca754295))))
(br 85
(k 7 15 0x25c7929526428b64663ea713d4749d539254752b0709720a9ea947b2670753a6c1ae228f9072d896a145b53cac4188396a224b63f1b1068588587f112145b53aec4744d9072d28294a5f1f27a8ea5a5dc445b8d88516c9693a8ec7c83c4616d709d4d976e7)
(br 93
(br 103
(k 6 12 0x8727c99040933133f8860fa408d7134f83bc4d26a113e3993210536a7a2ec4d430ba9350a3c4b46d4f47d5090e4792249a0c5493e1dd2641b44e7)
(br 138 (k 7 14 0x23e8b9ff991fe8fcfc7f99c5c81f6061e18a32b49ff2d17e96acab98bf4988bafea62a72f8fc6c8dd0c8f95747e2f2b23a4e569264d14d51d325264388325a8fa1c50a7e5e2849b3456e14e6bcb44665a3e93a9ea84509a2937fc4ce7) (br 82 (k 7 15 0x10a3b85949afc498ee9b28a9c8eeb4a849cad2a2ae421cb14bd815464a9aa0a7d1023e8f2429263b8ff2e4be26b134bc4cc144fae5362163890b3ba1c9b1edae42c631ec9926c8589a8721689a36afa4d7e27cff50d2b0fb131754f2d0b92fc9a29e222263987a7f1f491508871fca72849b44cb73b8bf17e9b9dd4307750a6c7d49cf44da222686d4d57249a74e7) (br 152 (br 47 (k 4 7 0x2664da56538b189bfce7) (br 61 (k 4 10 0x17ec5ab7534ac831cc5fccc1cd7e3ea4ce7) (br 33 (k 6 11 0x5cd2f2ba415559caa22dcff35d5b96a1f1313d85d0c25e6499423368649b68224dff1b23a444ff96cace7) (br 26 (k 5 9 0x4749d6145f9735d164415420c6992a57e0bf859ff2d475720b505629ce6d) (k 7 19 0x15d39c64972a4cb49ac748d91f21c37a3c284415fa26478faa198a9311f498969b8589aa6d3d4ae2e2649b97882a6aa13153e3154f08789a9e95a6c4db5dfe739b41fe88cb442d113fe5b25142b3cf45f89b85c14e735535368d54b63a1913aae91196a3a5f84d93e478cc4f91e531cc630592857e1e58a93369ce27))))) (k 7 16 0x931cce71727397f331538f9ce4f43ba235d4e4e72489f3fce7b389b2da47cff96a7aa2a6a2c53e9339d421fe8fc6d2b9289318c539ff3352c59d7e8fc2d2b3d8498ee8f9248fd9c2172d89a5e44e2e8fa3695a848fa572539c959ce7b2188f27c9b13e58a844f94e499eca33f136688f611b89a5699cfdfe369ce5f)))))
(br 133
(br 61 (k 7 12 0x639693443c319343fa9c444fcda3e863968638ea1477062c457e83ccc42a3e8792e7306b4f60e47d3d3b92a1a30743d1e57d0743d364fca527e99c1c1f16c35a5d0f20f7323b1f538a524423e368fa1e47e5a23e7e9b25aa494a48c9c2ea3a88852c9d0f4fe5a49d11c992d7e93) (br 103 (k 0 0 0x0) (br 57 (k 5 11 0x27c52a5a2a868a942a9b4ae8fb07b9b362955b08e8ce7e93c1ebe378a529e1e1ac2aa9d2e93) (br 53 (k 6 10 0x4450f3125d0732483a7c8e97e12d133143cafc8ea7a2dabe5fcfcda2da6d1f48da8689c745fcf49d8391347c3e89689a9c3a86d4387725afd2e93) (br 49 (k 6 10 0x26c1aa4c9266d4dcc45f87553936970d11b57e1f54e2a54925ac3a5ed115329dae61e2697e15174fd36a5) (br 45 (k 6 12 0x27cc50a525d0e6493e5318a8e8a51b49796c4c8e97e2a6a18bcb11f4ff04b1f5422fceb3f36892d74929f48da8689c7453cf60e1f48f25abf29d4a0cabf29d2e93) (k 8 19 0x14a5310c4b4d552c4c1fc612754a10a9fccd13368854ba1c21a26c912d52a6443832a1c774ba0e649323f20ea181310c1f89a7c8e97e44c47a26948f2bf272a4a52a2b14a1ace23e96284de64c4c8ee752857f3f368d1c9d1b13d2449d508fa4792a1d8334d9a21f54f4b14e574677312a3451e1549d23c7d509bc1b4431e6ba5267a4fca4c6e3abf83850c4d070160f8de89a1e8f0d14fc660fa1e9b1059ea4a4e5294fc42d24d196afc3ea9d4a44c44d43070993297347d133bafc25b133fcee2ba9d2e93)))))))
(br 149 (k 5 9 0x4bd1f0b78a8f683a0d634cc9ea9743236979fe8b8a55b9cf13) (br 137 (br 65 (k 6 11 0x354a9ab68b92d49d0f6787fcb49d4bd2c2b64aa7cd54759e8b9ac4151531495474d12fea6142975bc6c9aa2e9790e6a91d3fc9f4bcb78a8be3fc9f13f1717e0e142872dd2e9b) (br 57 (k 6 13 0x17e354d75b2a28e9ce87a2a54d5d26ab4b0aa4a94974c55b9684be5a8ee6d7b9f83197d07294e73c93743cbf39cce9b) (br 53 (k 6 12 0x974fc4badc9f08ea233f4c50e6495b5b93f1739c4b80eaa1254da3ea7c5094ed52371d6794b2b69f2c51d8b91526dce93) (k 8 19 0xa11f4e71ce8f3448b9cebf0eab59fe3ea9c3554a6493208f12c7fa5ad6331fed522b1d498a99aaff4383307c4743c9ba1e25697534f89fb24991315f92e87a1c96aa29fa1e43a7e5e454a54c55b10a3ea5c935b83c8cf331428f90c9fa4c338868f927398b88ba951573a6c4b5fe285114f95b5ba3e2847d23c95474d104ddcc660fc7f1dd7e22aa1314bf4b9293561f530812a5424a93668bfc8a9364badd271b0791543721cff508fa0daa145d1e56d2a689ce35496d2d7b39d7e09c9533d8f27cff53907456d622a88a0a4f9fea11f42965a3ea7a8aa3a8f254d107ebf8d92d1f45dcff1986d6a9158ea4cc78c9265fe4b0333551d49a1c082a5968da8ea7c4c88d9fd0e4fcbc24d1f9fc5c8ab9d365b04bd4ce75f919538c51dc8f8d917115295268fa2e5be1ce7115295264f96e7394c21a668f94e73cbc4bc653663)))) (k 7 12 0x1ac5bc743e8d6415176297e316ca9306b24c5d9e8930f235a7cda1b4a93e8934ea844be0a1de7a629438ed249ea6e62a3a4f51d6b93d4757f1116e3153135c51e9eadcbd4b13149afd43a98974553152cbfae8a7ac75b4c6932d08a6a93a3e849d4d49968f65b89696f535265f1f)))))))
(br 104
(br 93
(br 103 (k 6 14 0x2368f0ee97a1f431ac54d3f8dc7c232a59574353d1f0b0d650d1f2b02046a9ccb4850ef114f95a2f83ba7d224b5115185697c7749c4c21546479225592683) (br 138 (br 140 (k 4 6 0x8d9dc8da4c852369acb51f) (k 8 19 0x779daae44e3e88a748fb0288eb58d27649db44ae372d4f444d2f4ea7a2911b47e5ab68e41614466aaad756d2229d2fab2b1ab6aba6d23e95a4e889118dc74f3790da1f497cb53d9c964b68524ea7a88e244eb1ab6a7a0ee9ccec8ba4c854448d897c6f3a38ac29ca2295cb496c7cf36909a3287a368a32229f3e8874e8a329d0ab90ba4093d92b121364d0f4e232893624da6249ec453a0e62b9025c91e518bb2d1b50ac9)) (br 54 (k 6 13 0x13b44d2b21d1f46cab24cff45ca0895a4e8da235d8e95d929259e888c6d2b3fc8e93a56c7e8a9c90b49485c7e5b3f23e7fa368b846541b695b056352d4f67f69) (br 161 (k 0 0 0x0) (br 180 (k 5 7 0x4146ba6e958b78fcb44651182a8a9e89b9731342e5b3f) (k 8 19 0xab4bc2056e439194ed27130fa4ea229ebfc24cb721ea6b5a771f11b4165a4b67e9e93b4bd2b0d7969aa9ec4d1f3fd1724a5251f24d118e849a231d4ea7a2771342e5b3f1a95d2172d4f424c9d35e262de361ae47cb5554161e8fa2f5b288ff4ad1f4951b5754520a92c3c89a368fcb49ba267f8d723e2e4ae1612682c748d1f63e96cff7a4cd1b4ad1f44cff2371725a2a31d1f49d5b53d23f452275d4b77a28b1d25689d7489a172d1a93d4b4a33fd791347d0b2175d2768fc6d0f23687a3f452268da3e9fa172dd09174dcff47c8fc6d0f2369da5689a3f2d0b745d459d9458888d5b47d429262763e47e5b3fc992f3fd4b15396a964b4d587c4d170ee4fa2f1b24a496ba4d53a9e8a4c4d0b96cff0a21e416671321f2f49462c7cff14599c5c4fa2f1b13b46d2d8fa5e8b9fe47d4f858d725b2f89cfeee7b))))))
(br 105
(br 131 (k 7 16 0x28a889ff3311f5499288a3327049d45a9a171155caf596ba192b2a4d571dc8bc7d114684ad1f572bd1f56c942ac4554c572c53a1ec572c4fa2ad5b3505dae89347d113e8a32c5134ec54858aed4d7b55a8689a564fd575249fa929347e962ad0b316a9cfea22573fa2a2a125498ee5cdcd498dc748aa3e4e64a94a3ae7) (br 138 (k 7 13 0x584714448513d47d2d38889cb50a2373d8893d4b64ac90ff1c4959ea0a89e244b5458292a51a261767a27473cf551554c0a3e73aab61215113cda4588959cea3254b14e8e747e5a5fa2622ea3abd114b4e744e7b3909d26a89cf6762753557913b294746e5a8fc643d90e7f956b9) (br 54 (k 6 12 0x2772d39c21689d763a0ea2fdd67a45d2b23b1f3fe8a1366ba8aff4ac6b97f172eb1f9288fc2d13969cf3f26e50489cb496d153d9f9cf69) (br 161 (k 0 0 0x0) (br 180 (k 4 6 0x9e87d99a3f3f11b47cf72d27ee7) (k 8 19 0x11b47d3d2829da1616f6789a3f2d23e324a996c1459c6b35e268fa6f351671dcb726e3ee723a8b9ce8f892c6ce727aa4c4d0bae88fa22429cea913a9e8fa79ba91342e5a16e96c7d2b21c8fc5d130aeff39c9a87112489e25118e95d92a5a739ef7a2a2a2c749d23a9aab46bace73cf489a172dec889a175d2b49d4f5555149ecd52d39f0a0b7494e7bac748eab4ba9cf3d1258da56899ce85d7473ce48991385cb43227696c7cb71bd2b21c9ba3f1744cff39c2dd378d9378ba2685a3e42d13969ce7b139254f47d39c9d2b48f90e8ba265251f45d0b44cf673c7485cb46a26f1744c2b8de8b96f1f4b52b39c4de3635d378ba26858a2c749d8fa5a739ec862b58131294a933d1793cb335d23ac6b0224d1473ce485cb4a33f))))))
(br 137 (br 77 (k 7 13 0x10f4b4c547c5bc6cbdaa63ba2e5ec77c9a5c3586bada3e5f10f46d8abce1425e5a739aa9eda45f9b44dd1b3fd8a8f8a8c76f33f04725c6da18d64e43d3e89d4b48562a3e73c54164e7a18a9324b73ea3ea5) (br 133 (k 4 5 0x67cb4d50d59f99f1d1ab05) (br 65 (k 6 12 0x25ccf9692d3553d9ca4f1116c398f26a972850f6771274e4ad94b2da58c506e5b9f4f625b293549d358476be974dd2741ca517754d2e8aadcff2fe3693) (br 61 (k 7 15 0x2553739ccf16e838d658a5c10730a5cb713cb139cfa08d924614b89e7d3592a16e589f40f8ce6b254ee9f2324aa9c29c952458a8fafc8e91a73873a9c7717ece2748112eb9354d613a6a9525c9ac4e9525f1026a93a2e49d3573a773e82f0e25890c9d12e6b1fca76b87915496a3b292758aa3) (k 8 16 0xe720e8a915b7a7e39eb60ee9f39cb79994e6785f9bc770d8573b08d6aaa25c86b90ccf4096c16d073e885b398b2b0ca7f9ce2f94e5f93912e6790251a6e1dc772d11dbcace62a3f3f20e8b8b14b8be9d9d80cb2d41e527fb1453c7d430929faa2648f27d2d8a50ee33a4ecf13e3282b3b9629713ea4c1c9b8ee5f12eb718a8fafe36931ce39e0e9f896ca483c6cd56780929d9f53f1b0ea9d4b8e75b9293554e215072528111573a74b922ad5519ac498be36a0e1aa9343c4996eb62cf2d13e792ce62cfc9d27e4dd194fe5a4ea4e7612e5f13d354eecf41c6b05b254d69f2fe3645e5673))))) (br 141 (k 8 14 0x1072949ea3a9694abf12583a7c6291e8f83ea7ab74dc92c5c3fd06d716e8ba6e6bcfcf61dcd70ee9b9af3f3686bcec9d9dc85286b9abc4f60b1113ea9a572d47e2a0d64a9ed473fd170733592a58adcbf4b92d2348a91f588c982b5cb726641926bf52a6c4da5618d4354d2d0c68f28696d24b64ac5ba6e9b0c64fa7ea98aed72a641a3e224152513ac6c542c6a652d2fb8ace95cb63e11d4a9e48ea448123c2762a8393e52a0d5e13fa1ab68f23e6b0fa5686b56d1f50d1e09b1e23d430fa53a9c1c9b20d26ab) (k 8 18 0x26ea5abca5c4483a7e8ead28aa5b1f2222c65b0f3fc8393326d63ada2ae70eeb38836ba2e1fe93126bf2565f92b9dacea308fa1a3e4daac52c6f22ebf49a663984ad4e62ace8bafd4b519567b9f88d17e0e62bd4c652ac9d09ab9a38aa28d032d17d1552996cf48882ae265292b54524a9a98c9524a95590305529292baa88ad52e722b64f2524f0527e57556a590649ea31d838409aaa70d542a228f41c4794e3550583aad9f0b)))))
(br 139
(br 105
(br 103 (k 6 11 0x27a58a0a7747c27e6a9ea0a9f89f93c4c51c1c56856d148d4150293a1e8aa0c83a268f95d50a544091a3ba220d640a54a12655e3f952284a926576b9) (br 138 (k 8 18 0x2844eae4c927a3cb124748d4c88d5c9929513d59cbf255995cab26488292a9d6356d9ccd45097e9a92a2fc955c89524d923113a1e4955c89b5f89d509144d47f5c97e50dae2644690eb93252a4f12aac87747d722bca36b8b913542591865d9068f88321c8d24cbb11d39972955f89da55ae6324a428f21e52ac48a32349d284955c88747cbf26c9512aa14c8bb25493649b4234991b4b2a0ab492ac4c757e2547d235722646d4e47d27542810da2691159446ee6a1cec428e236a6c3f9edae9f) (br 131 (k 7 15 0x2f69b5ac47d37430ff4a9034b17f130ee3e92a5c9430b09b2e4f661a82588ff829ab33296077519625fa6d134ad4b9a94b9ea0a415522573540ce4172951655e2bcc33b926509524c4d5286922bca124ee71b) (br 180 (k 6 11 0x27a98b5c2a662ad2a65ca525d53d8d93744d1f1f45fa546ba6cab95e8fae48fab67f1d0faa18da136b99893ed5) (br 61 (k 8 15 0x2858b47446495aa9192049550afc50c7c50a3f1311b23f3b2ed133b92a10d974fb5c1dd1d6b9722e5369e9354153d2a25d6371d5fcc410c3bb16571acbb6b91d9b9353551d89a3e3329e8f254d75390ab9b57e329369e93a9ba3f4598e8426a9ea3abf98906475056ba3e89e4c49505ae8a9a16a5a273f18ca29b49f9e88fb5ca13553a2049546e142e56b35e7e47d319a8b88fe9fa849b27daa176d747c5fcc60b77) (k 8 16 0x24c21d729520a6b97546e3a8127c44e7e47d368da56324792e5314a8b9284b22e4bf35cc64c45ca631d415522fc8724c6acc50226d1b0d6a5a548ea0aa929681d089ea8a6ac6d272de359268fcff2646c4d52b3f11a81c293f0ac5f94254a6c899ad4b46eee5f0c94a67e4a44a53f92a7a8ecc4f2e49354f525415521299fec49ea7ea9a293320b4546c232d744c9b2b4bf286bb3fcc9434c4564958f9054f663451871a2965db5cbf47ca1c08bb14654afc831f49526ca18fa8fa4a59d0f3266254ab42d6a5a273f9aa86ea6d))))))
(br 93
(br 79
(k 6 10 0x11b4cd2b257111378aa629fb151310e51a228992b44d1962a3c1b5115c94a9b2564da26226cf3667a44c9b3ea84e7)
(br 84 (k 6 12 0x1354f51d4144957e6bcfd6956ce73242e4655f942739867b27a959925f936829cea50ad3ba268f8ad47972cf) (br 54 (k 7 15 0x11b09d439426193d39d1d1f4ad2752658cc435cbf9c8b25c9b31521624ce79da4a17e6c9ce9350cfc455354157e1f4d72749b6a8852e4d76c9cea5126479ce56962cf0fa479864692652b24464655098a46c9d20d5a465ae1e44694a5512641c6d7e81) (br 49 (k 6 13 0x932744d8519ddae7397f150b93b9ae5f90c4dd4346e2b3f13a7b046a7ad73251f4dcee959362357e4ea94cf) (br 44 (k 5 10 0x8dafc8d1f43d8a11ec4989aa52443d9e8fa126a54699e77) (br 39 (k 6 10 0xa19873104e9dcf73324a9ece48e93a9e9ce23c773dcfc519ce1ed06499861ec9597e8199881a1c5440887a0a776b9365097e73a945685720cad3b9ce26572cf) (br 34 (k 5 8 0x26ca12c4ef154fc20a81569624cb3c469024e9cea5) (br 29 (k 5 9 0x15d615352049d0b9326bac29052fd029ac54a493a409cea510b508ee5c9cecf) (k 7 19 0x64c545c9eccf0c539eb68c9b2366626794a64d248a9134ad333d89d5299f3504565632a327d5090a438bf1f51e489264c94a468a38e87744493232a14e88db3c9d56a0440895d6d0f52c5cccd1b3d91d39ed2218e70a189a66499ce7b9f95914535204b9364c98a8b96144d1f48d27549204e75293d2b4b939d9e31)))))))))
(br 97 (br 138 (k 8 19 0x324e7136c6ac258d7446ebb8508d476c62355d47543a882ecf5652347d476364755e4e9ce9521e9c864cdd0f958972bc9da1a673518139d33268a119295244ba39eda1ccb9324398f26497295468d939e3a4e91416d0f39e762e48f276b62fd1fa986cc3ce79589b4ae864f08d1cf1db18794af0e2733b39d43a89434acce2555e26f3b12a50b6636590d72fce79db16254bfbd93b276c593b1fa9a864dd0f39e5612a58b5d2b8d98c354b93cb564af0e1af3b4cd2b339118d89ccd5113255e73846b3aaea3b636ac6c8ee4994264a231b18a8894273abc9d4a9b495a363651b5c8b94d888c6d51275ae4946d1367d50a7c43c5fe6cf243cc62fd59478468fa8e93b3b50eaa565ce81) (br 131 (k 7 14 0x2a695c9488c149da57351555066a1b5aa4dd1312a9d3560a2835b4ad3b73ccc4167695937605554a456eeea9a8295a76e799d1413e54c15411b23c952bfbe8a927f4224d6957ca9c785d2fc96254a9a399240a531b) (br 103 (k 6 11 0x3651f4b2a31342d3b2332b15e85a764f505899254d63e9b93d5a53195ce45095a408ada8658cdd413b8af95c6c3665649c3ce7) (k 8 17 0x44d2b1299a9294dd2b47dce829ab3325694881999335456354d2c5d4af27667452be9b93d4952a5494540c6c0b4b1ae9ce4151d39e924747d2c8b94a873ab47d2751d4092b23a829cf33514959cf0f0b18e9aa9ec6c82a7b393693913e40a7499a769cabc959aa8ea7b1b0c91b39c2c95e3c9ce9520ab9a6e879ce6d24a8e9ce9aa048daa44e42d3b46c5912a54ac51f1a975444e72573951495a169dc3c9ec6c8623a9ea5673ccd2725673c3c879cf3b0d599a4f131378e9aa9ec6cf64ed2b1378ea0a6a9cf330e799a57452764d4e795c3c92ad28e9aa9ec6cbf31276a1a968593644e625746d4f4af2774244f0ab48772268fa848fa2698b142351da895e2351db1a16bf1aa3393a9b39e66444444ee40a3c6298e3611abf26d4339e1e97)))) (k 8 18 0x27e9f13ec52a4c939c4aafc365722b53d2357e49c8d648ad678bf2b42775b9f9dc56a7daa27d556296f10a3b9b33333e3a73a8c5f905999364e53133d8aaa9359e87726daa8e894cd50593a0c26289cfd2721f2528b055f893c750564857c951d6788397f454750562840afcad1022ca85aa2e50f4948ea0a4f92ac518ad712abf27e52b55370b26a469374d52911a815f8ad49d9e2723fa7c4ea55556285fa333f8e9ce20e89a7ca30a52551e515554752540a52bf0952057ed923e8394a4b95e4db26169345449c4b21d3b23a87a4a82a0436662b4ab632a7e3da557ea193e6485749b3d2351d2b4b914ac93149315e20c7b1cdae5fa544199249972628af4a9642552b629721eca56b9aa631052c4951e58a215aa5f9b41b48762972107875cd6943dae772a5371b))))
(br 84
(br 154
(k 8 17 0x4ec25d873316ea39563d8a72c59e98b4c52a632b14bae9b2a88f62b4952e47729d9e4b52e17ebb52c3c24d6b5ed4b15ea6958f643d9e49c416770f28a9ccad43105a2aeaa8ccd8623e9db5d5707096c44ad4150f69a56ff0fa5f86d17e67a7f2d5b54219fa16149390e6d41d315689f33c569aec334ede0cb2706cab4a7679ae52cb426f0e4a9af3f9b93125cb3aba93a7a1fd2e98b0d0709741d3161cec4da949f0492b47b4f90a5292a43d4b4b94e255a6cf5c88723a4f88749d372847f5d8a12547f29cf628546cf09f569365d8cf50a4d1e49d3915aaad756d12e13ead1a6b929d9e52cb53d94852aec2b68f5db3c96b4c5db5dff13)
(br 149
(k 8 18 0x2229d9b3072728db3d3f2944789f17d728d9fe5585bafc88a76c3324f61570b4951347e7e26e5bc4d4b1eca5b0ca32aca5a26b92c4a76788596ebf2accf3254b2d1429da366c94746cff0ad496169dafc33e167fa8c42d7eb152e5b452769fa226ca3606d98a7e29cab6794b0b14a9fab7131ff1b96cf44fe2646c64cfc9fa8b69368a726cb72fcc930cf62acc346e0e14746ae469a2656a3c559469529d9f1d1a65d94ae7)
(br 169
(br 159 (k 8 19 0x4d8a6ad94326e5e2ec636bc4d3334cab4a51f226a5ae2ada3ea19570b23685946588b75f8b9324bf0f49535e2623f755b5374c69697c7426c932dca189956999a626d4f14abf2861635cab83d5485a3e17f1f1a66c97f0746e3a97d142fd4385a5e4be265591b4a63b3d23e4d9fe89a365597634ca329d9e6c889a16cf5088751d2f5fc14b9a963d95616ed34ecab8f8474ad4b5a71f93a5e4154341dfe50d0747cd70874d976bf8dc9449da6e7) (k 6 11 0x8fab48d5b44d8ab46d2e47d1351d059890b28d130658590e5bafd4a10b28d5b1315a8f29d9f2d23689832c4cd34cd1b96cf498ad267ac236b3141ccf8d90793c74e7))
(br 174
(k 6 13 0xb694b59d5a5fc6c55a8233e52a391b49e3b2d237452273d236284a796a3b0539c8da4e29288a8649c6d0b0bf35e365ca6f138ea7a1729b9fe6bab7131fe55c2e5a50c4dda6b9a86509271b929cf3f)
(br 179 (k 7 16 0x252a3a5e829134ce3e859564c6372d594266a5aaf0b49d1f4bd2996d14b9a27550cf96cf444e5a41cbf8dc74e71332ae3e83834d7f2d2b42fe5b3d16f6995705858d350d0b2ac93476363fc529928eaed0b2b64a9427b24cd326eb6d54569a705899cf3f) (br 184 (k 6 12 0x2bea3a5e939058791b2ae172d44446e5b3d107939072fe371d39c99a4ea1a7634d474ee3e83896d148ea0452e3a9eae4ab3fe16524679ae5fc74a2a636d050ab51182cf4bac963623e9db4dcf3f) (br 189 (k 6 12 0x11149d370cf30d5a5fc6cff2ac35e362364153da290b28c9b4aa5ead1564fa5e67ae4d79fc743fd07699772527ee7) (br 194 (k 7 15 0x526367fab48f8ada4a228d1292ae161dc9f8d853c7c85a3d3135e2609bc3ab6978bb6bc4d1f1fe55c2e7f2d17594a8e4bd0b2ad1f9fd5497a7f450a18d9312867e49c479af132273f4ee5b3d069a353d8dc94e7) (br 199 (k 7 18 0x2db1b2ac2b74157c2dd9e52c15474be3694ac255cb5651294be5b4515689a535511396cf489a5e41cbf8d90793c74e714349e1625e9dae46bbfe2644e3e23ea1c2d272170711169a6649c6d2f13b5c9758dc4e3a1438fa5e88a4e83d142dc9f699764d9925f9431b1a6ff2ae0a23699a4e7fa0ed392893b4dcf3f) (br 159 (br 115 (k 2 3 0x7fa4ed3) (k 7 19 0x4e53b8da6693a3e3ff1aad26255db4a4a824a48d95694f1494e2421174ad17e4ac46d2c088faaf4107b8dd948dca6ea12a6ba5f1b2aea31d1729bd5449d5a41d1b236a1c152f8e9074c52fb6d148da224be264bc67a5ea3c6d2741d0b8ecf423c69ae537898679a62edaf134a5277f8bb33cd323f292b76f2de8f23e9dd14ff2ae172d20aa193b50d338fa0e1a64d93ead15a8d1b29da8b1d4f63725)) (k 6 13 0x5b49795f26f0526e8dcbd0b3bcb4b6d94468774bd2996d14af8cf94a8f5525a888778da0f3d19e4b8cf1ec9741cbf8da4f1d20ee70852b49b35ca7968ad26ca78e9ce9f)))))))))))
(br 149
(br 64 (k 7 18 0x7f96cd921477226a1a3c44cee42a7e529b27fa9c33cfaa108aa8477898cf3661e83b0c89a5f0b07789a66399ec83a0c4190e8394e21d1e56aace70fa44d4e5689d1b50ea5b4c368fa25a8e9ab3121ecf41d5aa313a46a3a1551b1f492a349d2b48ac7586858d9274c32b55633c9f4547d2748d42c45626a5c75a630d1334dce95) (br 59 (k 7 15 0xda4389d46d1d97a7a589cebb13656942679cf131b267c2c831158999e8588744e0ec311e4d8cf39d15898822850e0faa126d62d31860b687c2cc3628c535506474acb151e6987fcc50756a8c899ce2c48ea231b47c8dc4ce7618c3858879b25fc2c9ba268ca16c35185b99f354748fa4e87cece724e92c2da695) (br 54 (k 7 17 0x15685a26619a72d2bc69a14d90a344d57478c38391346d0b3590644d079d8cf20cb61ac8341db257ae45ca268597620eb9619a69b0875dab28590f3fd0720d4646e5e24eaba6f2d4562658b146299e4194b4bd13618b169a84e70b6429b292847d1167911649154f48d6caac6cb0ca35c8c34d8429fc85b657e11e57906264f23e93ac334d425149d4542bd87356288f2bc9f2ac55b3dce95) (br 49 (k 6 12 0xa31569539c4d8855694e7391d39d2b312922e4f673898c753d39d2b6923a929ceb497c4b4c3366264663e8d9cf150bb5c88d9fe85a2661ae52a539ce30ce762b3ca5) (br 44 (k 7 11 0x2bc41976c520e41d8a9b25a6ca3c7fa0e429b2a739c6c9a62eccf42cc334e7a73a844953113141cbb350baa3a371539eba27715494e74687fc948dc550b39e7a42d4946d1f2628a8729a96eaf39e3a95) (br 39 (k 7 15 0x2b25196297c555b186519766994ecf1eca50a767a7e314d533c8328cf64b48525ea18a94b130f66794b0b0f652bfc43ca344d8685c1ce718a6c97e6792533e1645487ad28c97f1113aa127aa293ad92bd8644d1f42c37a170733da626a4ec7c4ec3cff2b556132d344c7b30dce95) (br 34 (k 6 14 0xbb0e76294a5d85b2159267c4d0b20c439ceab0f24454767a2a83b0c678f28ab4cb10514c55a4c53a9e82ad1b2ea235d23688cf49d8a8a5a3ed333cbf30e3a5748d4750b628b933dce95) (k 8 18 0xc933c6c9930721e8dc54a539c162a5a272d355454766246d139f9593251151d9e52c62a8d138389d94658c3d138a9ce21e7f8f683d2c4698a569426f0f22a90c44e0e8a832218f69b2c4e704d74429b23550756869cf52d5091d33d8a73d242b4a7878d330c9d364ae987138a889c564e156ad4f49dc28a326cd92acf613a56c3e6249cb7ad9135284eaacaf30e0e7fcd44ed473fd11324d98390b32511464ff43d1b67a7e1396197e64c1c288d92bd5a1435d4e4fa9eb3c3c9926ca8b319a8c346c9d19e9fc941f5869899f35628619379fa96a2a37071867b0ab28d0b44d0a57a36cf1928d91f99cc63a21e8d97e58a5e2369acdcc99ea3ac304ca851d61c4c364af9b93f276268c8a12161ea327a46a3ad323a9e9b2468d953aae2a265492dcb9226a9b3dce95))))))))
(br 154 (br 93 (k 6 11 0x53cec53b4c8aa6214c8f67a7e6146d30c9b90ecf8c8b7adc4c2c3154fca589ccc3149ba86272f067a7a3b9a6a123c14ea694a7e98a2ac58991353c9c3562634d3613ac53654eff) (br 97 (k 8 15 0x465299c915a8a8b3b09d2bc9ea7c818aa3a94d0c34d32b09614f9194a672a58a5a6ecf2969796c4c5452e4f8d58a97b2276754c4e9053e95a4ba7c59282949b477232beaaa8183ccc99a5b2f1052fd3733c7b15e6d2a2578f6772067656c6b2ada609f35af6cf26ebd9ec4fd2e272707b20e35ced4b26cabae888ae4c93653a56824e2641e86999ac4b52cab0da9695a83a6d3e4ed4b111366ba3653a56a54ab40c3ca493664898cec456a6b3d6c6b26cab4e95333d3156a3b1f) (br 85 (k 5 8 0x932bd4915a8ec7c54e3f272669d9270f3fc275ae29e1e9f) (br 77 (k 6 11 0x13f4552d4a5251ae9bc444fc3c499ff0728f1f09d629b25f972698c52b4adcb4a527e2695ad534d3e17283a7cd5364bf25cda1fe83b4cd5364ef132267f96ea3) (k 8 19 0x3fc3d95a35a3acf0d6b71424a55a272acd4cff15b96ca49d6286b5b83e8ca4ac44850b69da5aad15aa7648508da4093a9fab49fa9daa9f1379d96ebf2629fa3a99a4e7fa262dc872fc5fa4cf644d3115a0e17e7badad61ee9641cff44cb621e8fb3c931ecb735836c4cada628aa664ce4ed70ff3da4e44d428f226ad1319da9c8991e2754e56c3d3ed30838b69f2dcbf34eb60d74fb4c34e268fd6c69cccf6062a7ca72fd2713a5a0c1373dcec6f33cb713d3dab62dcbc178863f8d62da969d89d6289db5d1e4a8c5354d35694b20e9b98a6acec3165b2f5ca7e262269f12c4f9ed4b879134cc354d34fcec27e2699d2dfea3))))) (k 8 17 0x53ccc889154a51129719275ae56b4c49e725c84dd7d1d19f4107b62ebe4badcff22a569ad96a3b3b8c8b918a56adc8755c972a6b097327ad915314b928c49b3cd34a89b2b437936c514e37936d533c9718aa3978466de99cec3b92ea9a7b5b4dd4b0a79d89d3feb6a5b4daf131056295a9ea3a649aa0ef772dd3751d361268f26e5ba6c9b9b262a85764f47d2b5a626d5614c5751d5b2829bccd4315673136ad8d67b44c218509b4ea474a29888e90d5b3d93ad36bc6c20a4a9629bb152657d53a1a66465150a68ca3ac52e48cb54d7898ff519570720e559361ec4752cab538899b50725ca592e7b1058387547a8d8a314ab5c83db157626c5cc1db228d9e29da70b1a69994e67a0ee7))))))))
(br 105
(br 113
(br 150 (k 6 14 0x24a28d7559d4b2fcb78cbfd054cd2b48c17f2733c15347ba97e58bfc5fcde4a272a359d05abc2c28c5996ebf93858c9d9e33cbf1fe9e2c56719f4b2fe6f1b) (br 141 (k 8 14 0x14b04fa0c9b588cf41e962644d2e57f5d2965fadac6b64ab96655caf594d936b1abe9434c4b35edd4589915fa964ee26092bf44d4ba883e91352d2acea1561b48af284a3a96b4d9498e74afad64fa2f73ba8bf52d136cc74ae91a2af5d4288d2dd5e5756d9d9b20b393aba5dafc9528cb99b25ddd492d2e3b450bfaeb1a9c82c9728d5b44d1b49da2a26d51374756e49ad62dcc791a7612650c74af5653b6789f33c50afcc78bc549c9679f91d48d338393f4e57e0fa4eadd072fcc78b91549539679172be7705) (k 8 17 0xa597f252754513b054d4e722e8c88cd7457df60a20b174ad293fe8a24694a27073fe6a9281614a9637552e0f255e9ce8eccc83823cb33444d1f6165cd198b94b57e0f5d0c785a2e8caf41464c6975d5f4bd85a0e8d92856d4b2ad3a52d13aec1e6a15b2aeea58a970748cbf8e8b744d4573c9c4799e53893a4699a6eff44cbd5ac5fc5c52dfe8bd0daa274bd14682d0d6e7384edf58d5b41ac3f8ba466a9b2b9af67245c73abab68615ed647fa2ebf52e4b15)))
(br 115
(br 138 (k 7 13 0x13f3fd1312b1ecc7acb1223d92346722350b2511f598b39c9524e65689a649cadc4fc92aaa9ca3ad131ca9a589f31eb2272d15192b31e7b1108fd4d66324a95e9334e5374949528d1d6887927f3d262a893a9ca7b11476564ae2707) (k 8 18 0x2af3148c672cc166ff48d1347e227b10b47e7ea495295a642ce22859fe89a8c89a4aad14989a3a8fa5698d0c514b3b4b2968a9247e7e2274f3fd3f47d524f4a952d1347e56175b7ca4a95ec1c33d498ea26a989faa6b327cd1166a998e9ba3e959a34b1665c9a295c14a4a5313889114152b44d5a414a344d6e4ac9eb25891664f58e68ae4a5aa64fd4595a664b2707fc4d2b495664ae0e98a468f8cf4f45995a479af0544d1f93ce48891e4c81eeba4693b1123c9917b07438992dc95a47074a82db39505a25eaeb2327e5e93f2549d460b7a2a8292cac4fe57394ec273079594e3dccc515531f49c9f98f31828506728295295c1ccf31e270f16654a56226b327c87a72d15185ca730528c558fe95c4d5a639135b9050d14295ab912347d6695a664b2d))
(br 131
(br 138
(br 94 (k 8 18 0x35a9e95c4526ab130c598a126cb35196246d2b5f8b2aab771ff6353e964ae2645e7a49186588d726cb32fc920904a5f9624a8a79269689b9a2caa0c6cc32075a5a67a191615962ea3a229a8a422d7e4784d2147d4d92618e409d49350aa4508b0aaab2c5cab30c2fd0249b6652dff5322e9fd1c9face89d05359c89cbfd1dbc9644685ba2ea344da21fc4d274934a936226ff2ac9559b2428c7f21c8b15238a3caf24d7e4a8499febf4d91759b645b9864d45ba6aa1344b3a995d3653953c6aac29ccd68eb489caba92a7b532c4d5125a9abb651aa58cd5ff19) (br 104 (k 6 11 0x23c52e725ca4caac4492aca20a5fd4d651ee2257d74232931b6ca57db4578718f83da8e229d03dc7d7254992c48e23255e31264d2cbf2de231d) (br 139 (k 8 17 0x2fcb935c9ca6647c8fccd7b66ece50555c8863963539ea2c8f8c741488cf6a654ec69b2e69b962b1a7ea3aaa2cb312ab3d59ea76b16e1af054f567458a1116b9162a735ed6414b14f5374319e638935f9365954e6b9662e5712a49bda5394f5422351d26a9cd955e3fd6b2bb2527b370796c5895ae7ab2a7eaea86a0c75b24f47fccd3f153394d525889392db3f5547d2751d8fd2c4697e35c6bdcc2c9929ce755e2fa9cdcd424c5895a446b3ab6ce6ca262a0ad22e4b3b0cf44cdb4988a96b9728d28298c75b31b14215eb3284192af3651159943ad27bd935bc3268b713db4993711665c9fc4e6ca475b34511aa99265b986953c94554c9aa73052a6a1cf5672c702286a726c6cacca116650abf672c6d72b) (br 99 (k 6 11 0x274b2a3e889567fd2c3e93a3fccf2bd662ac9d539af0515e284994e4b988cf4549aeb10cf504b73fd431315d44ca124cda9ea3abf) (k 8 19 0x1428fa7a99192325812c63a1371c85ab93ea145d13ac6ce45087d5745fc76228f85bb64a12a6468d7624c9ae8b78ec44a9c7e7ea90d9264a1aea8e8e83ca9c9b2c4a1266e21264ea3eb926cbf284b113a994e66a23a9e91a3ea9c9b2fc2163aa1548c32aca92c849952bf284da22654a9c8f26c89952a13b8796b437ae6b3dad3f44c8f27e8991e54afc9e93a8ea7ea14095d4e53d13a9ecd45c97e579428fc752b2b125a5a668d8af28656256af9a857d2d13096cdad72b6784fc7f6ac8f0ae968d936d9284771021931d6c8ee49d638fb3ea62bd1f1423ba3f533d82762260e3f532235d13699a27357f93d4144799f4b4cc49ca7478ff5307326cd73fe0aa5c7d56b3)))))
(br 135
(br 106 (k 4 7 0x10a50d155136489a0a5fb1c5f9626ca32bd) (br 130 (k 6 16 0x64ab49d5741f51f5c91e13ab94a8954d97e254c95687d2c84eae49b2b4ee36846a55032b1b2888b929d1a3e8da46c95a7f454e55aa92a6bba26919865c8589f49d5397ec70af55abe5ba46d1) (br 162 (k 6 9 0x28258aeb6b2ce58aeb5357d47444ae9472ad3a2bd5a30ccf51d5311695ab57e588b5a74ad50eeb35) (br 170 (k 5 8 0xa9ae2bd5748d3453f252d0ad698855937a1616724cea335) (br 154 (br 88 (k 3 5 0x9caf4248ba5b9329d) (k 7 19 0xbd35cd110e6488a4e89da882f58ba9aac9b5eca4a336b5cc61ccd43baa54b38aed0646a19415de579f2ba1928ca5543bae441869b9f49d4a9e42a69550d2355923b5e0c9185ed4d4348d564d95333e56a30ae95a5ed4ed654d164d97b5ac6b26e462cf5d15b3967e56bf07bb2a826187d274ad5097b13)) (k 5 10 0xbf12a509365189cd4d3746d7ebd266889413033991b445fb1ca0b3e88a472b2eab1))))))
(br 141
(br 130 (k 8 14 0x59d1f27e59e928faa436492925b3a551f95ae4919fe8f8516cf57215732bd1f5cb1c9cb162bccfa1ace12a54d9d7f17272227494fd7312b47a4c9fa4b1f54826a7e368ee54d0c7d8bab4365499c8d992a462c9253693948d02215734e5492bd1f63b5c99a7237a4628691a6717216b9cfd2b28a9cd255e19e91a2693cf56d1371d15e47a75b25055f51ccf3fe3eb3141545254654549864c95195150a4755e47523a48a4a4aad5f63ed1) (br 142 (k 8 17 0x44ca952cc1a962f6275d17ea5a269ee94344be9296f9927b8d1525eb649e8d1a5d144c52548eba15aa917359531499425797a95ba8b949cd91cc6c97aa95f89fdd5515167a284bd36627b522642a965264e4a5954f55212a56ada92e0cb2d2c42b1eb997b13ae98367cb2a4b4b2e65ec4f32226c8a9695494a4a2e5e96769c688ba7e68d5c64b3ab4952bd2d365262a1dceea6457552ca5cf68a2049fa26a90c254acc59af5b39b142568ee365172af3f0ca56942b4a8b495487924e54afd136382bd7e89b5c54a92a15e8a4d45456892467849d5c8512aa122f652f4d9ba8569a2930f2a1152bd0cf599025eb66962a69fd5c50d2440a4e54b6454942bd9e92b2ccbd31c5ed74d116f3f899f44a94b6397a549a24a5792a6eab1) (k 8 18 0x5d5130a3d753f85aa652d374fe2e654a4e5c655adaea928f919695f54f59653392ee4e6167f859d2647272622fcaf3fd663655d4e45d2ddae610c7478591957e11ed74d85d5744a6b66bce542a91279e93f5f5175686d2aea9b69a22a5295e89ea974f119674a95eae76d27e9ba973149eba2b53d2f46857dab97ace90b52ee75dd297d4c56d09fac36752e9e5cd4bb699d98d773245cd127ea5a7b5dc685054bb6af54f17b2717aa14c4938bdb6a63651465897ea5917b3dcd1f9c8d1282b2db4a0acaad2cb5d2af3da88b315a98a4e9522e47aa48baf45ba8f3f4adb32524e4dd4b506ae2bb295c54142ee64a456b44c74fe3e2553d6cd14127228b2a4cf457a9250d742cc95662ccda22ea4cf49ecfc7944d194ad0224ea127a36afc9b2158e2ba30cf57ad5)))
(br 153
(br 106 (k 7 15 0x2fc5f4fc0f37758535ae856308bf23ea7a590a284d917e53d2c8545c5c459b457a226ca3e2df0b48c9e42c7b54c6cc5c2355e3c8fe53c8eba11abf15843a3e99274c254d1f9386149dfe55acc57a3e5591615f4b49c8557542284854d84ec65295384647b3d1346d5fb1c2c42ca3eb486a912348b2cd7e1c4b1244854d95d4a56946542bd) (br 130 (k 7 13 0x2349fc2c9fd4c51d0b9fa9e3fa3e223674c51f5f90b2ccd157ae4889538f96e57aac24caf2b4b72fe2e549434c67e2dcbf2bda21fcaf59bfcab89b2ccda214a0c7cfa29cbf52459a62af0ab59ace98987119eb1c638955c9172555a31cd913f4091aaf29d669d) (br 146 (k 7 14 0x364ab47c9c9b217e9ebfcabaeae2b3af454eba4a519605395e95a46a9658b442f7122fcb1b89a2a99fe8895d94b1c7f962556a6a3cfc94a8ea9a972b1567f8abb1a8fdb52753d39a9aa22acc76187d4f56335) (br 162 (k 4 7 0x11968672a5a74a5a235d232a0a96ad) (k 8 18 0x81194aab1cff18f674c448e720ca40cdcc75fa9e9f8a9ce5fea11134fd024e9562ba55ce5feb31fe55a228ca4e5bb5c48d41548a0dbcc22b4bd429414f56b9396b44e96465134fc79142bc97a88aa5292f288b922b51194e8494a8251ae8898ba8898491214a4d2cb08625857744e3264a535dde8a7aeedf95dd69ec56a7a4528e2f6bb41222ae95ac32c74a226b5dbcbe95aa0aa54b1535dcff5fa962f62688d77322fa5bace6149c852e6a0aa4b9d2ca08a12f51136b435dc695d0bf15eba9498e5596e555fe4fd4f5acff2dd55df95d4a4ab3ff5a7b1235f6baa38ffa5aab5314f918bfaea32aab0ca4a52b1c084ca969d222a4cf45095e88d74ad292a9a8251a888130dad2dcbd2b445cff3d9771988a4654ba995544d8658e84b38812b547a5ae6229675d54b6b513a0aa6589467335)))))
(br 147
(br 154 (br 156 (k 6 11 0x19f530a32c505a9aac2aea79b27e6797f731756357a56aba674d7b9aaa82d6cada9e9fc4c5baa6679865897e2b4bdc2a272b) (br 162 (k 5 13 0xcedccb15d456abb05a99feb59054deb62b57d574852bd65a5de4a5a57492bb29) (br 174 (br 148 (k 4 6 0x29eaaab6abc8cbaaab53) (k 7 19 0xaf2ce35542d0a4c2552657942368ee409a2312745729d5b126611734c5262a79d7143ea14ad5097aa914224cab15d5b29d727915299256ada4612653aac29a5b2441523ad9658997d4dc559af53a59535465779)) (k 8 17 0x57c63d4d57129a9dac52529a9d6c8895ba4c4c98a8264a92bcd2c4f6923c93d5c93d648d5149289ab7d2b4526971d4f5313e8b92de6aab53db389d4f5ff5123ad493a9e91d4c89d4753d6497a34551a4a53bd13d2f5796e5524c84aab51d2f59294ec4a4aa26199e2eab3b374955cbd91891e2cd55f5373fe9627b5f59cc35ae57a505eaa6f254d135c971505316494b3469244e522478b5257d146a5d4cd511d3553dd4afa490bfa99724e9aa9ed9cffa8e3420b53558abb9b3655cb994fbad4ed666d6b898d55f53737eafa7f533fe9654cc35965781)))) (br 106 (k 6 14 0x995249ea8a9490b0cc5712c8795a9221ea647d5615749919feb313a559324a440a32949e49916e57ac513509195381e52985c746d2933d27b233fd7ec70a12ae524a51e598b32aed28c9b2bd) (br 130 (k 8 17 0x17e5b94ed94451f14b2753f6c8ee3fe3e57acc2e499aeae21e4993245ca8a4ed5caf47c5c93ad94a8a72fd1f17e53b64b224a45a3cad3b8bf3691f4442de7298a3a954088742c4797f532048f9b25fd1423d263b9b25f63e88ae4ab548d92bc874448faad672b157444ba2149347cfa47cb923ed729d3a31eaeae34516f414fe3a21691b1eaf2ce6b97f579eb1c2b51d1535da0a328883febab0cfd41928aed06a2474ad5a4b94668ad1) (k 8 19 0x5050b3fc5764685b5c458ff63afc5591650acc64a326cdc431e1694d242ccbf8596e7fcfc85cac5057e59555a58a5d253f9e82fcb1caacb49554446165bcfd53b494927b3f1672b2f5b2282cfaa242e7ea4b06bf2d685aa654d3faa9375f74b4bae852d652fd11aeaa29495da0b1c50e5264af454e82a5a86d118e68a6e85e3c5eacac4a32aaa822a658b1cd12f687714f46fc7b69d8f2fc87a9abe5951f4461617e569af5b2acb9dac4f6d78f57d6f3fbac742930b256c32dc599a3535f953524d14ae962972b4fe7a0bfa9b1c9fe3d4b2cc2dc87a9a96d15c6eb4514566e825753959cb1af8a2dd4b14ad3760c678bd366d655a5741a991f0afd05269fa3f53282cfa596713f4c545a999f4b0cfa5cae2233d1f2fc4e6ba8ea7ac7272bd28a9ba7a58a732b26ea0a72d1858c72f4d14fdff25))))
(k 6 11 0x2cc4a902549672b04ea54274584d44c8da5a57174fc5387d59b1a4ec640e69b935818b96d576569fc9495a2e59a4abd))))))
(br 133
(br 106 (k 8 16 0x21ca748c21511939b2cf0bf474ad15f3d14221c8f5796b494594e54e8fcac12d7e7f90e53d4c4f51355672ba913abd264e49d372fd1f24e297379fa3eaf10e9fbfe3610ea3afd3f29cff99acc598205479bacd2b10228566bf99895acd4f06f59971514f6bf938beafc1033757ace36236bf9f93187828d7e2356689c9c265671b43d9e49d3324e8facd4f170513ba3e8983f8e6a121cab0a62c89a8f942990cf2746f93a2d6609d59c9d1947849916438594891e7b11eb317488a3ea49118dc744c916479b57e11eb323acf43d4ec702bc87ad9ec284f73f1b3315f8fa4185f9ed1e17e59124d9288da2848d05951abc8f272ff2ad66bd) (br 146 (br 103 (k 6 13 0x11b2968f9423fd7f2712759859cdd1e23d4e8fb1c565514f5411b264d164e12aae953279c85c92a85264ad28cb1414bf878adc9d23a7cac4dcbf878c7938b353c59afe3717) (br 152 (k 6 10 0x12abf2b4588368f6a94a57e50966bd06d968fa2a4c94e57a8e97323abfaeb1c2a69dafcd72ce36a295d674d92f64e29eb1a4ea3afcd729e1f17) (br 145 (k 6 11 0x11f1ae3fd7e9ba3e59af428e7fafd3d96a723fe6687b1c2b51199a962bcbd8da7247cc94e65ad11b2ab9599ca7aa7a6f2b) (k 8 19 0xbf0ff21c7fabd7e59d72c725a9c92d4e61ed113d4eeba1b463a3ea91465913282946b90d651a0ac92ae95a6e63c665a47c63a7a9ba3f27a893b49d17a595345d2b0bf49d1fa997a6393795cb75e17e56d4cb9325194ac1435d4f4adac9525c99327a292b45db21dc7fafd193448f98e8f2b46895a510a5b46d747ea627ca3688af8b98f851a231d1f35ea68bf64142c745ecec58996ba6e8f84397aff325766cf2cae8ff49d7347ea65e9a231c6f4a62fbd1272329eb5ea6639458bebe3635d734dcc75ecb98c79bd751f18e9bcae722f55d2bb2724f45364aece449ea68f98e68cb7425748fcb4aed2d454e447971575a25e8c7a9c9cd926f2bada66b3)))) (br 136 (k 8 15 0x4dcd731c2f4a95f98e899136b8d728843afcff27c4fd3749d7e6baf45faae899aed117e479a26bb1cf624ea3a3610c2d52e6ebf29c4c93ac705190f6744e7e5dd8d1fea644d8eff17e89a7a4cb5d664ac9ea5689b1c59a7e89a662e6b3aebfd0f27a89b5cda56d5d2ba56cab54e548b26e94a7c9fa76aba7b2b16695a26479135c94ec767cb44c56963ab6678c2a3256d9d3d2cebf1675b4ce7f4523e16667c9c5999f450b333e4eb585697327364f73f28ea4a629bc6c8ca57335f893afca733d2b51831d5b9f9af2d5262633cd751e7b1d) (br 141 (k 8 19 0x8f9499254dd42fcc747974919659fa6217e811748f59ce48b98e49c615f9c4579fe5f824afcc254a8c688bca764dd433f143230852a4bb8b93f9b89963a473133d7e27e91a629bafccf1275fb1d1e22f314194933ca5c5c93a6eadafcc7598549a32307b8b98e9bcc44f5322e8e2b36bc7453e7e15a5fa673756d73598c967d151f1475fa3e6b86b1aea3833e46a39032735e92bf19e9393751e928724e679fea359843acccf166a32c53e0ff32662d747c98afc9e94954db14e57e50c8c5f946b35e94b1665c9272a5ae33d4735cf41fe6291966bf2623ea4667942b16391f17e51acc87c8da32d04ed3db3cfc6898f2333d7e41867c9d1725ac713357ee68cabd664b53b33cc6a32a4adb3f8f93d344579a32345ca3a4e8facdaf05) (k 7 15 0xb92fc49e569fa2e59ab489a92ae95d67553548bf959a22a6a0abaa4acc55aa4d126f2b51cb45682e4f667b1cce9566baa455a32a9a9244d7528d05aea82b34ae5a9915d656926567e68d5449d19525175999e52663452faab88ca92aeacca93449399e7fa8c9b9fe48ea631d3733d53a4a569996a673d0bbcdcff2c4ab938a38a68cafd0f1665fbfe5abd)))))
(br 127
(br 154
(k 8 16 0x4cc1724da156113e998a8d74c53f33e1e27c7b5dcb39995b4cc9d932a13456f432664fccf48c14e26a5a0b2d2b733a1ab45892a5f85da05426885e8fb1517c7b1ae508ae57cfc3d936b333d461672d2753211350cf6a0aa723286ada273f152cf11396a4eb356ce449ab65da9626317344c71ae9698eab8ab99acc51868c153da18c7a5a27772b64cd6650d4bbbeb4f6152639465ec549ea973f146b38f25fa7a4397ab34c6a62967d2fcad44d2d4f6ca1af3f1b4665524ca726cc54518a1615554f4ad4c8929ca528cacc8aa1f314fc444c4a15fa3e49d3b3b88aa846d33d31418fa479310a29c9b2a14d95927a50a65194e5275989f2cd5a2ec9b0fab35cb545eaba9ca7633d3115e5ec8e1e1af2313e519aab34fe6725)
(br 104
(k 7 15 0x50e7f334651f49c8da3e9993f4cd3d88acc4ed819ec8c234b1369052c4b7b6a7a568852b4566865fa6e56c44af2e69fc6d333d91b49c8f2b566276a8aaf1b15a57c3e472511b2de463684f4ba89c6d66bd17a2765ea3e5d27ac49c43ea3e5ea163623f1b2f6c22764297a8fc6e721b42de7657cf45f92a58af64a28b4b0d7b8b72c0b129c9733d2fc9ec162315)
(br 139
(br 138 (k 8 16 0x2e4950b94a937a2d0c3b9731f13a355395153747d4350a6c1947b10a9b31cbb8d898a6691aaa7753c50cf446acb6127b3913d9d943255187b27a9b284a913b9e936a38887d12a509633d2f49d5bb5c4e4f2648889429dcf477254f62564a1e50517687255324f45d23f056a83bc6c8b18d22c7f3bcec8897a459056115e3fa6d46b31aa574a5cf4bd8883dcec6ac8e4a10a378b26aa733b26d4b518cf53c9c8d79eac2a7934c3b3e9395e791aea7aee362f56ebf) (k 7 15 0x26c8cacd3f11f166a5d0e6648d338789d976b32fe4e2cc83246d72fd6d5cca2d9d4f8dc1499a1f550ad6a8b995e9dacc59a9743272b49b29fa46d59994f50c1525dc44772bd669199f058d8b3ae6b320c4eca159d0e4f3d01fd1959a8c671b2d50beb79eaf415c9351d93a199e918c9dcd4305724cbb5f992a19ae2ecbf59cc4ab8b332677232864edaf3f166cf8d89d99e5dacc98afe4f25))
(br 159 (br 89 (k 8 15 0x4e52751c6d332468ca2699b5493a6e98a674515b4e51b57ae6b297a4e67627b735553788c542bc99a6e8cc44339e93d27888cf4f24ed672cf8b50cd74dd462f52b25077939ae465334948da6692cf449d254ceba7d6f5ad2ba188da549763fa349d0d75d99e4ee34ad8893b24e92a637358d234cc4dd0d5f050575bccfa1a669189b22b332cf3b1293d93e9dc65235191928699c444da8d0e5ccb5a4767156a29af438287f466272d) (k 8 18 0xda5e9531313a4e52525a9ec44b72641f4da3f9ec6525a4693a444fa714f89f5083e8b3150fa6d06d5148d4b4ee9e97c45994a154858a4a855eb5c4f93a4b52524a26e6d6de2a96a7dae10ea5b5d1328d7a8f05ba731527b252f5ae950479465f5e8da4585f1b5131e58e548f62352d23c479b482c444b4da9913258a8c8892d4f92a7b6ba6c4dd434792d4da2644d9e6b87b2229b44d8e6aae429645d0d525190528d369b93725aa98989b44d2aad)) (br 99 (br 179 (k 6 12 0x1432472511659b544c9ab5b2dc09b155fa264a898ab685265ae5ca462a699355671b23e49d2347d7e444a193aaf59885445ae7b166ab) (br 184 (k 6 11 0x47c7d12ab335c3e97a2fe5a8512542d0c1275d368cf2ce5a4e82a527969431b9e8a18aa644cd666ba868fc44b717ea193657566d5) (k 8 18 0x2fcd728689896cc57e3e885265116b88da272d2bd2524ea1a2711222d559d745750a8888fa22b335d325baa4454932beba4ea7a575325ba544d925355115f9aebd1ae47c9c95d8dafd1335e2a46cd52de4623650d4ca9d0ca98ff250ff112bad55986aacc952859fad2226a88d8f6b32fcd7408969ae991ecb7548b74a97a445130f64ca22d722abf25a4955e49d4344e226aacebba31194c6da2c54b9693a4952d35d7a0bf324b396a8a8297b1b17e82aca4fc94a1a27112dc598fad5aee6415d8dafd1335e2a4946b9425fc6cd591825b535dcea4ea6488a3e969ecaeb55661325495645acc952859f8f23646e8e878d791859a631b93a96236918f6aaa62bf47cada468facc216368fa2287b5ea78510f4ceda4553a4557a968d7a58bf1f44ca22d72226aacebb7b))) (br 94 (k 7 16 0x4553d494b154ca9892a733b12d4b08fa9c6c8b8a8a2454a3354dabf0b15fc8c2ba6bc55238da4a950a221e2a9188f455116ba6c23e5f8bf192a62a273154b56928911369392a662a11365d97e8992a44e2254cbf44e5a1228f2fc959282fd364e89b21c9547d4cba20424e4ec643d1fcaf535dca98fe43a341dd278da7d4611b5197e899649cc65aab3) (k 7 19 0x35d3723691a72999334e67b5705dd9d7751cb7a8e5db5d451fe361af1b99a6e21cd71fe46939255847f8a83da8c872fe3250d372dcb44b6368aa86a392d4e66e1773756c92b5e661465f8b64f110451b4a94d93d4b4b2a124a4cc4653a5d99f2735e0a5b4ad1aeb4a332d5f92b1f)))))))
(br 135
(br 138
(br 106 (k 5 9 0x5c55d0f44d2748caf445cda4682870a92ce57abf1b224a724693a27632a708d1f62eb9) (br 146 (k 6 11 0x54c6bd64b12fcb728ca1a8b2b167a9b1245cbd46986589892c70647eb3230d7284bd34479b39454c57e48d2b31cbdacc442fd67a98bf91ab341) (k 8 19 0x1352a48d2742acb91f52d5b48d2f50a5e5192e762564e24c82ad0e38cb44fa748d2f45cc5d379c91727c9d95ed12f71222ea1cec6b22e45d239c99f2b11e9b2a75bbf86b94e4ca75534dc6193e8f1a2ab0f661ae6d60d14e91aaf5946893f2db0a8c33c353ea5a4e95944d4253d85465ae47caf4b4bd4e5a24dd455b57e2c51317a47b443ea5a4ea9c9cb5ed65752d274d725a57b44bfb0adcb99ae324a911ab947c1f50a47946a709f1ed0ea135c27eba4e91a79b389d5744e94251a7cc72f6b231c3ea9c5ca6cd728ad1829315544ad334388a4ee6e3885b2d0f44f9528ba3454af57f11)))
(br 103
(k 8 17 0x15d2b45fa868fdb45f94f1712a519622857f2b2bab694ec705bb1d294dd1324a88afcb929eba4e47b28d112e4fa494b3d0cacce5752c691a76bf0f655a8c4f894916731356cd44666a2e4fa46d542865d44525ae9255c94e4ac4ed2a5fcd55a46d1428d5a284ad17e5c9428b26a88a468144e5609f5689a468dabf2c62e2e6a14447d1346d63b542acfa4686a9b46aa4a8d5f91135572256492e4c91b45c9929527ca2a369caa55b05125445722c643afc7d226a128aa72368995ab954846d7e829dc7d20ca129c46d315f8fa4194e51a1cc94f8b144d0529d8f2d)
(br 145
(br 106 (k 5 11 0x414fec3c5c5fb1c117294d525125514e57e479b2bd) (br 154 (k 7 13 0x4ed2b1ec584af216baba8d110d6e4c8af29d5b430bdc2b42504b1288f647d1329cbf56854d415e88b7917a8727489a3e5f90d6e4b49d4cce46ca3e35c8f2dcc72af5318fbf6b4f654cae255172a4c72f5862f4d94e6822a655d751f2f56325) (k 8 18 0x5b495141b6afd592b4bd17a4a9625fa6234495af4adacce4d914130cb128c1c9b2bf5e95b752368888f2a29cc44991a31b2b6ce3442364c8f76743ac664aa4d60bf29da25497b6751853a4b6758863d9ca32c4bd4ff062924cce49fd0e261b2bf11b29d7e29d6289b1eeb2d14f1ad2b29ece2728dd9dad67d635f9622924cce543898bf2265bb1cadba86d5d4c7265331315f8949929ceb6ce4ad17aca3466da28ba566395c54a562b3116898f8925663b0c51d33aca9f5331e53eae96ac64b5d0a9518c73456e2fcada87835d4a388896ef48d17a46a5ba14c4639a2968d12ed7a3518e5e9a231d81c7af24392d545397e5b8da27456c6cb9262818b85fa57394fd51525314a84aafcad2dca71b5520a72c65a8fc951146cb76386059215b6d54cb457d64c0d243254996d45a305)))
(br 152
(k 7 14 0xb298e2929dbece48b98eabd44af98e4fe8231e22a385ba832b9dcb46c992a3a7288af4aba769c8bf88d755508ba7f43272a0cae0b45094ac699d15558b894d1656639594e4d95eb54958864c951365456a93b88aea57c6ac5d11a1899364b915b435462735058d7e6aa0a0a18e8728aa8cdcc98ba8e13f5fa866bb4a2f4d99b9931717a5498ea2a5b418d93f45d47b195d51eb65766725)
(br 54 (k 7 14 0x4f8df2517b113544fc146aa0b5f18e931ab3b0a3a9abe8b821d3749a2ea3d4c51962b3a0b431572b928ba947b3a8c56c15598882b4c942952aed148fd04a0a2ec5a9e37a8f252f6362768bafcb96acfc96882c6e8a9a93f2e5ab77) (br 159 (br 163 (k 0 0 0x0) (br 40 (k 6 9 0x4a4b92662b6728fa570526e50d3b8ba3e89cd445eba344955691146c94929aabd156a98d1284ad5ba772d) (br 33 (k 6 10 0x8d9aa569469f11147a366a95a51aac1469f3b94e559af3b2366ac5c4cea644ebe226b735e762fe2e7b) (br 26 (k 5 10 0x31c4ed334aeba516db05554176ba22f5d46c9445d1192af4afaa688a52446772d) (br 19 (k 6 10 0x2ad1315649d4c354a353a3644eae6bcec8dc5c8babe31d172fc639ae8ba655fa98d747e7624abf47e664d6267b) (k 8 17 0x44c6a95a51aac935dc21d1e2baae519268dabe4b53544743530ee558d528d4e6bcec5ea6a6ac5c8ba92af8bf20aaf5255f9d93747d5b57ea689899a269dcd46a91b451395b5458da668fc14a795ab697a46c945f96282a2635e772dd09ec8ba2616e8dd4d174ad3b2b8934ed172093b4ad5ea4911565294d4968bb25b7b9aa235317a2fca756c5c416728da233bd082c45e4aaa9aa514d52cf05568fa2ec9a9aaaace53a26b8d5e85f96282d4c89d7c389933b96f644f90e8da6613c732a5775591b9d9252b4d58b8a1dac2fd052b8bb99d4c8d9ab3b20a6ac5cf7bd24a5ad3b9a9aa17e51a2735495055692535492a2682ab6da2bb35515054e91117e58c945fa2647b557a444a0c9489adc8896282cee5a19)))))) (k 6 13 0x57d53414a1c4489a0b3b96b44c7282aba869da22bd13b9ca8688a9263d5482aceae98f4528293a222ad532dda2ae98f2506cd757ad5)))))))
(br 137 (br 138 (k 7 13 0x8fa6f2d4f49d1394fdae584ab67a4ea30d14e52b9b93f29d2b272d1558952f4bf3452bb098eb714227a8c942cf2fc53acf1f599271429f9591647d8e2fcb35eb5454a3257d474744e5aea396f3b9f93f23f474758e2765ed75a2276a3abf3f344c7b389fc755951e571b) (br 141 (k 7 15 0x6bacd314fc1ae8fd1c7b1ae8f9533b57e7e35d2747cc759949214d957d4f1b32747d9f0513d67a3e5b89f2de5633d3f2ccbf6397ad509d96f3f5f8b4aa22e41dd6ead9f949446babd947325112dd3795aa44fe8e64aee9f28e9bacd9e4fc44542cf222aba6eb5956b3638b351c6496ea3cfdaf1d23e6891d4ee624ecc759859972c729e9bcad9f2d) (br 150 (k 7 12 0x33c8fa4e9a93b9f868a575731e4655cc74acbf9899eb726229c59952cfa1ab418e31e3ecf19f3f19eb39a8cf2cd3fa085fc9ccf0f646b061049960e833f28268c7e4648cb333c83948cf9dce4638c73452b17e52cc767967359386566a95b3d319b8bf2dcae98ecf11b232bb3b4ce7f11) (k 8 13 0x598bf35e462667e1aaad67cd45983d1425693b198b97b3d0952649d8b9524fe569ac145ba2e9d911355392235d1aa9cd548ba7f3d98828e6a82c44ad17e63b54da0c78ea0a9ac444fa7653a3e558ab47d8ed50bf8b9174f9aea311f13d3e55ab56612a355295f89f256621aab0afc959fc5d4f08cc5daa8ecdcaaa6b1f1373567e47eb6b73dccc48d6e4fcc7233170d95f89f2ad66bd1174fd2b5254256eae45db24645faccab5ecf5aa0c79caa2989a311141ae855d955a8513a52cbb8b92a548b795b651f8283c932246925cdd42e5425edac5593a53a2e5eb644e961344fac289f66d6530ea26c83eaab794a6bb1118db9a0a51d669195b9f847f0a50949364a2ad3435d67ce66b27)))) (br 141 (k 8 15 0x4fd4927ea4c444ca773d27aa487bae84eb65115254359ce4325322e8e22db49428852f8a218c7d1776b174b73d8812348727c3e8ba379ec50ada4aa65671d05bab26ca227b9e81bd113667a7b59af45d932518b7364bd5953b9fc9419d4add4b596ebf16e2eac53d8e9515064aa2cc41fcbb3d98f17a4febb3b27a5eb664a2fd4f1329cabc5267e5797ea7b64851b3251434d94657c460b230bf13eaf13e77594870fa8e91ad917ea10afbb91a4f98711518549b25c9926d162579464da347d0b25c9b264c744d9a25daf50a05f6f2b26c95c4392a4e9ac6c8bd2355e3449b2ba3a7f2ecf60fa5ea7c87254a12756f15) (k 7 12 0x153495370812560a92a6b235a44ca6a92a225eacd311465b93588a86b4a621769dc15554d64649523a5c9c27b432b282d8e222744ea6f435b96b15f4326d4619539272812e45ca767615ca715f390fa4697a51c96971505fc54a5d0d4650d6e13e6196f154d62333)))))))))
(br 108
(br 115
(k 0 0 0x0)
(br 113
(k 8 17 0x4be3a9695ab725c9f09782a464fc5c4695a8ba5aff22e1f43546917aeada5652f2b64a234508f29da28b723c9f22ea74bcaf28b07829139aaaad5254555755b5254752d1045d9794b24aa5a3a96aaa4b5554554a3556146955429643e8c22892d5294b42905464551d899391275393e57c947fa4692d552a2dd39555254b552bd2964a84dc156e4f90512e9544e2e23699c152744e0ec324a91a269aa3a2359d474bd1414d6ba4697ad52dd258a92542c928992dc9b5d12abd24628a6aad9c82b64b0b454b748d1d9682046ab68ca92c745b62a98a3a8d24a8eaf45fd2728c51929aaad1232de4ea7a8e2b4b79bcb636bf)
(br 127 (k 8 16 0x1dc6541e2644e7a4f6468da8a27a88aee6aa913a4d98a9f266a5897a3c8508b97aa6b7898215775391a0e2ed538daf48393d2349d3163648d3317a62a0b1b5d85dc15354ce271742c9597a4ba2e1378b95296c8c979aa91af44b64693cad4608b4b46189af4a927c89cad3625a1c53116e2e95a8c9689ec1cb72f52d95a6e3644451a228d8d53695a455352b51154c5c9aa369f13598a472b5d92d17ad585afc8a9aa17e56c5e369691b95a6a1473f43d1b0fead92b2b20c58d469fc5e2617e32846a051e3e97220543172b444d3b4ae724fd2b2b52d8da22a95d92b2a5562572d85aaacf) (br 131 (br 107 (k 7 16 0xc49331b1254cc92db452e4e99d749d5554513b48c9f8da673da986793e44e931b8ea2ab324e2950b23e4a52ca0a4699dd42a527a0a473d8d91b8ea2abd24a598a5c7539514c516664c9492a769cc1492c2e3620b1b91a262de54c6d864f46711a9ea3aa31058db0e2a1871599c5c1ed3350c40a9227d3d2c915458ee4a952a322e294c99d887a3ace362cd172de273f) (k 8 18 0x12b24a4f53754656a3172af1239e91ab684f5318ba3c369e5138e81fd17a58e6b31428b166459269f215aa199a5a0ab3043d2d055997f6d04aace96b7a7241459a9552c7cf51d09559946ad1514e4a99e8a32a55b859296d0a5acd1e89c74265665095a4f90ad5a4882a3ac595eb323a6ac4c9cb0e571b03548159abc57a8e56146a12e420b539e8a0ae34b67d053e9718eacc5163b2b8d88ea571b89c548598657d3b4748ed4cad1419ee1432656c395f5d598ae95a8e88f124b93551b2be56b3368a88f257d746d23451a773d40857cad1b4f81026759cac7348d0b0e6c3256a315456e1c95c6d5212f9eaaab32365793f1da4c9c5b5139595b0f)) (br 133 (k 8 17 0x5fd748d51ce50f2db1b24e9b84c91e8cacca3272bf13759906519564fab6924e511ae9112644c95ab32ac5f95a55a8c8b2869f9f8b94dc9bc455750e572d11f569375f8ee8c836db55d15e8da4e87ab62e4dd4549c5fa0aa2cb6572513f88a4e2fc8b2cc28cde64c5e371d051afca18b95a574ad2572715a8ec6d66d50abc6e5a1575b65a4e896c9c9d59d573da8b1b474968fa4ecbc5fa3325575115992f0ba5fa5e4ac6c11e971ecb34a94b4391b5f8870f659a54bfb3a5f255e8a1a5e8cc14ae8fa5e87d2f58659c94082b38da8699c762ed7) (br 107 (br 135 (k 6 11 0x30d1327497a2291a4a8d93616f5d4b66a16f2da4aa41254296eab2764648d862dd1530e2644cbf187258daf461a6654cb92764617b252763717) (br 141 (k 8 17 0x9da5e64a2353968fa4e87b9e8a4afe3ab3acc954542fe3a9e9673f14a1ed669fa3a8aaf41025e9fca1478ce20c41c54f6046a1d2d414dd9e2fd37988a79fc4cafccf9192f414bf296a096e91aa467a62919529908d91aa6a1a6641a95764749d2468e8958a89b90e64c544388c9799f415b43b3d27a4e89d919dc9b9154c5378ea7abf5185056d9e8ee5f93aa32969186f20d2321cee21cbd2549f5f9ec1ee7a1c4411de3a4ea656717) (k 8 14 0x20d5350c409729ba8c528db3301de73054d5155196e273054cc9ec56222c7395449cd2caf1729bcfe4b2329626b279194b8aa66c31462a63e93aa39198623aa399891a05335151d4dc9d4cacca1a7a4e82e89a36846972ab9f85ba72aba4cb449e6b3d28688a671d0b0cbd399f90a2ad6eaec55521ec2a65e24f2f55a3c3da3a8aa14938a722ca910aa55dadc3893ac35e8bb4f497a8ea0a6a9ec9d4b1394de6a54d372e49d1b495829173f4cd1d8b87b1029b8971868b5593a9907d40a3a9b9724ea8d6713))) (k 6 10 0x4ac952566aa5aad12b48d7e418b95095abb1425695696c6c5b84fe5eab2a55a2a6366ac4c4f8bf8b9112847d5492a22ed546d72c3)))))))
(br 135
(br 113
(k 0 0 0x0)
(br 115
(k 8 16 0x2bd2a4594368833ea6b1a2c9f6297a638c7264b72b4bd314cf2c5772b2228a9a26397a2b5773328c45cbd31e6224a4e52f8896f2b22292c7cd78a845cacd731d9e12a97962409532b2f60ec30a72dda28b97a2048f274ff6b8d756d4341d9e25b532e492a2b172a4bd6192b2e4ff2a4bd5dc8c31ccf35c67956d12f499928cf518c52a55a1a26bd6575126acaa2baa554b28e230b11548c8ab0cc933e562ac35a9cb722b0768939164a93257a2dd4333d8f13)
(br 107
(br 94 (k 8 17 0x12330c12692649132fcb19c8a54c71248ca54c4e31b12f44c63916bf2c63685131898bb919232790e13d365fadc187555465e326ea27254a329b30d7f1111a979622dcaca96cbc8cad8b121a3e54caeab8d91b999161feb10a94657e4a891a628f58ae297a2e9b22e164bc4650f5911943d2c253758d91996ac57622254c8d3141d872513a5882a56f234ed7627f39176b597e5b88caecf645cbd0789897c8d3104da748b9ca4a16529bac1d1161cd42eebac6a7227f39544722ad1324abb30c9c987351768da264598759248c3285252ca32d512f2752d52cb1998408a65f936b9ce4a9326462bab72329cb55078982cce5192a58715) (br 139 (k 7 13 0x2878f694a354d370ee9d2221dcbf3d939444d59d8a1a58416bb11524a11426aa75764a4ff222a4a76bb275372322a6a941454d5446473319e4e5370b6a8e7f3b2732314aada469b8284ca524ed15aa2bab6a14af92c6c67a624c4a52edaa2658a0faa12be4b0b22a678cf3e91a45462d735f9368cd747d27542c3) (br 99 (k 8 16 0x12f47d2515197c44d5176444a12beba3e9495cd1f2853a2ed430ad97eb0aed332f24a8f17711969074444caed3723096d4c8382a221772d7f8bbcb65e1522c52f415772d35410e82aee5a50c9646247051233fe0a97cb4969fe91c95371b097cb4d5416464cd2350d495295d276622550513b85222d1465561774c53748d338dcb543082cb6a625ebb25105a4cbcaec453625a4ecc4a9a866293b5b45c2c11f2d2865e355fe2151f1332d55c4c3e9765893a48c7b4c5159688da8507a49494b63e414a14b622c3) (br 104 (k 8 17 0x25a632dc2bd115254fad9ec9aa7e82905accec57d2c8aa0a8fa92575158889522a9d578cfb6a4bcbcb12930596aac97962a588f275469b12f564e24b48a9b8a34e9254152f2ba9d95d88a928fcfca4a768fd444150e228e294cb4969aa8fa7646454496a22935d5b67e9693b23a191fa5897c44d54ec88a3e6aaacff2de66bb08ca6ea4cbc5299e91ac45dafca9a222ee47679689d6a95d2769ba3f45444679723c9932d828bb20aaf20b2d47e4b1b13b8aa6aa483d84ea6f3946c439c49aa31465392245ade5a1ab5d1b48d15322ce65ca372d4291b8fc4c57a5a4452d9192daa92d52845a15116798a54525575aa4b5495052f3560b0b) (k 7 16 0x1564dd7513083a86bac3274576468d85da9655937234ed132c36d8a91ba280c935d849797962ab2fc9b4ec48d6750d0ec7a76bb12f55c4e5a4e4495395090a88d7461976444aa6d2a245df447ec2428cf47c77325a94c8bb2acc35b85fa1d1350cc34ee724ee232d9a8559366259d58489d5d434e5462ed0b4792f2dadac6d325bcb692a9)))))
(br 127
(k 8 13 0x262bb94a91cac465112b57717232bd1198bb148991b44576d1097cad4f4d92d5f8d55383f1ec932f4d52de4625abf0bf92a224460a96a6e3608ba1ac2b725a5ecbc4c65b1b3562625a57a22c529d560fb252f52d04cc94da888974c65a5eafc17b234c64aa70bd5fa863e9a253b5616c712d9597e15a6894f2b55892a8a5fa5a8b0a995a8e168d8ad0718b9a2bf1a3375d8559773525b2b31c156c796c6cd534626cf)
(br 103
(br 150 (k 8 16 0x1130a72b556264ad165055ca362acee14656c2cb1c445396f234ed0289cac5ba2225f1310ec32ed3f352265b94623ebb30ca1ade9ba528d987134bc4a51b68626a356891aed13132c311b9bac64ae16a35f897a26559b495a5e89d7d7228c9344d4ea92362a4972dd11256858479ba3e4bab488a7d762b51b1e4b708d5696f132c55642d234ac42a37132aabf12942a9c9b94e8dabd46d11134ca5e47d2b8da223d8935b88344da244d0b6294ec7) (br 86 (k 8 14 0x22ec328cab1dcd118651a36558ab46e862865fb0cbb1de2e30c932ad3e2165da372b548bb9f8a32ada325156898812ec778b8a368b541ccd52824f9aa93898b1899a88990ed5e95226146af95a7c4451fa8ac6a96193b0674ac4cc312b2b2a230eea9f4fd5634417351189512aaa5773511b2ad2a27d8910bbaa8ad156492344af5d5724aca324d924fd6330c6197267049942bb28cc3a2a229297d9cc6d5305) (br 70 (k 7 14 0x51a2649afd0b1f4928bf4bd238a84fae60b2b08b1de5640b1424ca395a26a7049c95151730595a542560aaad2428cc324d7e4a98a53c5c92a0a2c8ee41d723e92a53aa423725315055150aa4a765163ed1) (br 62 (k 8 19 0x2dca31468d9355c5aaa104fcad1f6aa3683ae45594685a9c4ae6a8288541cab8ab4441a0e8982a6e2ad8ff2b1ab1322b191dc4658651c1d424e5114d52545489ae52a14995aad191471342d4e1139aa2a851dd8a4ad3741ca4c4c7768d74284d12e66aa888897339504b08a15ba7288cd6ba4d511628b18a129c6daecd5aa4d4c5aa88fa8412641aca88cad423b91b83d74c5216a792eb442ca95391b62972415a25052748c50973391766194688cd430e6ac5107465425397288c9455a6ec498e5ca33150f25cb56bb9d0a1344b99aaa220e98cd45092a6dae8a34458a0b9316bb2b1dd0729d1f9289da0e8faac49c4c5caec3cac64a98ac38ae34839265b9461aaab2ec91a3685c448da16776890b126d54946744c89c1d7244ca342d4f7d) (br 174 (br 38 (k 5 10 0x495150e23b9744ad561de368598689b1430d0b63a6e8da2683a8439905187258dafc414bab9) (br 30 (k 6 16 0xbf46507085c94994e4d5b98d546f3b2b1dc28cbb50a14d121661d5c41d294e66a8aa366acec31ca90d5424a97268c454905492a63c9515508ab2a48b255a2355721a2a341d8a6d) (k 8 18 0x932523a9529f98e83889a0f1b2da8131e0a2566a8aa844457689986b915eaba929d8ee41e22d110728546498ee4d50ac51aa2c48c97e83b0c6ac4d1b2563ba265fa36bb13251a370b107639726aa379d2265fa3283e3d4246c538ef0b22ec3ab883cd4d5286839ab159d8a1aec9597ec346d0b88844e7291a2305556925d2929da22214935f8c35c9112556d222b6cd51550849a8ca11dc856284ad868da26859155da847715761957199aa9322a6a9158b9533b0d542d424a8ab3557253c445d90b88a76d115f5dcc344d2342e0a58d24ba1d0930b2bf4a861a173944445a7e63c9461cd48bb55424452518705355722eca317685245a210ab68812549f4fcc7928c331cbb44e6aa117689986b91723b9524ab44da2d))) (k 6 11 0x11549505525352a51714531d134c9468da843c9868d95685ae4838a145d46c508351a16558ab46d0b25d5ed1))))))
(k 7 16 0x54d292dd23034ebbd2c4ecac8b26ea7353544d541526a70512b9aca49a9626ac8d271313a5e8429267d2746aaf6265951148d136291168aac45a3e0959aa0a9d88826ef2bacd55151555355150a48572b22c9b48d1b8284ecd4d5456275d0b14bc95459368daf542c3))))))
(br 138
(br 113
(br 106 (k 7 14 0x9ca6aa11fe9324623d437f92e8b867c6d233fd173edb4408b23c92242935508ce902a28d56d49485369251747a2dccf3fd173ed7482a2649d2b48c1889b37605260b6599f5855152526e50cb75d0b68bdb6762bab6accc089ac6adb6724e55a5697a3d5e42a341432f57893284af7f8a124caf5b8a18ba749290a28d1352cc23fd172c97e4bd132fd2217f414e542bd) (br 97 (k 5 10 0x17e89e74ba55caf2f6c24de725751d275331b1395095e969ceb715d4b4bd5f92a48e9725) (br 99 (k 6 13 0x3d97a5b932b9961174851ec998dcbc48d414b63699a7229e9bcb65f0525e9ca369bafc678f64987b9196e4ca4a46c994957f2727226ebd9795d474bd5fc5ce70cf39e5e39d575b85857b2f33e3713) (k 7 19 0x4296f2f29d2744c5396e42c5cff0932848b519379fa4e14247c14b3254574b0c752dc793b57c9540937bead74b4bc4294257d66364bd39738284b3a1a8cb715951c95fe24f1b2dd3989b3c579fe12d42a4b1b2659eb92ec2dc5b96657c6e5e2dd1751a960fa35ade264bd4b44d73575febd05991e931dca14b6364d65e9c96ebf))))
(br 115
(k 7 15 0x4e445c64c1c7f95d629765fa65662cc5db5cd1518b355ccc99899c1d6113b112b264c962e5e899c5cbdae98ec324e4e68a4e98e41c889629e96f2755854696bd98f254cc99c7cb741d862b29ec44b74e5772b045d4cff2748f2852b9788f9288f276222fccf1024e51e26d3b9b93ad119254af49293b175195345d2b2dd862dd371949d3fd772313941cb76897a2dd8e52d074cd2795907566bb13)
(br 127
(br 103 (k 7 14 0x45c5faa428c8f355052fd1f4589db54962dacc46aac4ee4a5188faccd131daa5ba2235492cec50a8d392dea6354a344696bb1ae8f98e4144b60a2356d576b250d079ed4c504f2919073252a143415fa0b1713d5fb456650d072844793d41d662357f17518d123556156d72da9eab2b39fc6c8385097ea32651b41d5227650a5a8fc6c8daed661671b2acbb6396d1ab5d4f5a313) (br 99 (k 8 18 0x992724e93d2765e414bf6a92d274a11524cc45391332511655c1c4c93ab4a72d599acd4b0a7a672d4f49d978a147c438b664a164a24d6547cbd6a91f35cbf8896ebb1726888324dab5751110e38cb450cf57e57517143234cdae4fd5d6448fe0c41c872a542689733d15ba9a7f2f1423e98a6ba0e8fc149e93a5ea545e6a6ae89927c935d95348c93529a2bf4d85d9268f92d4451f2e84a9790e4a9392a44b46d52e8d7e7b20a5fa7b070b6319063b8bf257460dcf6de9728389310e3d97e82cb4afc495d20b2d2768225b8997a6415f3d2763247e725749d4cb55664cd07314b3222d155c6c54e5a9e93a2851f4b44ceba14262d4d679697a858d8bd09b2ae5a9e93a9997899a6ab2a4cae8e264a144e9068d91649af60e1764da84c55b93d2da9e97aae964415419c9256913a9aa829ec6447d6650a65ab13) (k 8 19 0x2669a8814d67a46935aeacc4cd1f5d9465a58927b3959a47170b28caf426492cb5194d5664a8992bc791b62ec52f254a322bab31268faed133684991e88acc88aed139e88da66b344d7ad11aa22cbf4d54626a8ba0d7308d294bd6a8f6b322ea31a29fa2e9a93596ccc9aa2eb9a7e598b799d6c51d2d76092ced1f688d52dd7a2dd52bb026e5a9dcfca15489ca873b5ce2ea31764b92d1dca145d46b39193b27773594a911a3e9165594154a14a14f511136319164cc8b9face5d966bd2762fd0559ae655976428c95ea3e88b445cd4314b26cb65fa8c7b22cb32ee7603b1ec5b48cbf51cec8b27254a6cee071325463d9165dced0a4154b286ca48cc92cd7a2730588c5e3641cb746c2dd395e868add1b54aec4fd5d4d5aa355351ee0eb3096cfd3e20f3f285521dca159a8e26d7)))
(br 103 (k 8 19 0x4b4a15192a548a95d93d4b5673f08ec6e7eb096e6ad745b9ab352864dd4626f431cc285439e911688a14457ea38d83567a688d1578ee50a231b599112846aa8c5da969395e830a16aa22b39186a946a11dc9ec451f61c5c52d053390531688ac68fa4f4b2ad1652d6f19ba59929b93d23502b35792f11d59abc57a2d8e544889428123c57aad465ecb6a7a28495346d2c48a15493264c5c475a250d4c2feaeb291d5095f2b0494fa8cadb5357457c5c46abb41276579431da59175051dc892721ca11dd2b4e48ca72af47e0a55d53282a1864d2ea68ccee7ab32769e8ee52c952c477414af47da2638af47e56ab8d93545caf162c71374162f1b11b28cc72be0a58d1b2bcc79bcad862369391d638c749e6ac0a4c8d9dc4ad8e519658da843c8ce2a29cb463695cee2707) (br 131 (k 8 17 0x5c91a6a947170796a9469f2968723eab02ad6699cec82a823990ec9b0699d1cb79f8a5ced6b51c8fc149d97b1d28e51acda22774b296a3414c915eb2a6e2f1b0359ee769784fa5f3b5196e2673b116bd55c4c4d9524c98a4ac99aae579ec95852d5f2b97abe6f1274fd43a9a4c8fa6649aad66474d727a9b13da9956b38d9572f4bc93a9b93e325a79fa9e11e41a3b1b30ea7a2d37c7a4cb3153498a75eaac5eadc22d7b2f89b1c13e5ba2e5095ea31463d90e2a62eb38d93b2dca12ce2645d3354c9322e54d671b08b23b1b49a5e37c4d8ebf1274ce6a1933317b1b8b8af91e932f51115e8f8a14451f2bcb3958b399c14479ae6b12b4796e4ca54998c2444bd4eaa25781eab737326572f09d5088da3cb34997b13095a37394949950ac58ec3) (br 137 (k 7 19 0xfea30eeb7354bd2144ccc519e3646d2e0f75748c54ced2d2854610a9f2fd472dd4b2ad160d546e329caf446d395baa5761392767650a3e5eac2b2a8298a3a9eb5496942a359cfc5592327c5ea3eab6a92f47986c705e9419fcecc38d828e36b0956d12f56e17a98d65692e5ab5d0b5a8d0a4b4665a94665aa3b0896cbd472f51f9c85ed8539565193256e2ca596c3195e48fa7e4e97b392e5ab35) (br 97 (k 6 14 0x5b942a18a34dcb723c5ca864a2349d9c897a8769625396acec9ca3a50d95730c92a51ace8bfae861eee4dac29bc6d6f152c74ce7b111aa5bc7c5092a11bb188a9ba3cd52c952bd) (br 89 (k 6 13 0x1026491a4f9614e52548d5eb29238888726d42a3246124579425917e689e4b98d9ec249423447d13477594a14443ea7b393c88d1f53d2f4a12cb1214e46abd1f28572d5) (k 8 19 0x1024692aaf1726aac2772146aa84469ab1129e9da661b4a517e43918af27c5f9a24da142c9524f9dd652ba4fc44a126e5fa464dadc3b9428751868c45652bc852847706f9d8c588aca5198e57a6cc615e21c8c6326e2549f578953450a3b877216e62bc77b295d23622a3358b9325652849197f110b23c9922dd2318c862a4da9b3989b13628c924f473392c69b939518f25918ab93d8853542195eb70ce3c95e7b0d14f49b2fe7648cee1ecb75789bcf6225090ea341c6c5fa966489d97a57acb412fc64c154b4da2c9b89ca3d11354b74186752d274fc9d51829e570fc6327a0c6f19d2761d37a18bf97ea7a7f3b47c284a55cad29c9531106b2067254af64650c596dace8faaea3a852d29c97254a849c9725493d9bc4453d064dd3fa18a991af63614b97a728dced1f17e97c4666bb)))))))))
(br 99
(br 150
(br 115 (k 2 3 0xe344cb7) (br 113 (k 7 14 0x282b38a5a3d574bc7b92a730b464828a91525d8d421ba92750d3153e7251d272ce4a0d6cf27d2313e5299e35cbc1f65e4f94749a461bd9eb129e92c150a49c972a4bb2169187f4989724d9e852e8a92469785f9ba14bb3385fc9c58e72428b35d94f5064f2f3dc6c28b474a523092429529ca6f2f25e679399bc1636b7) (br 127 (br 141 (k 8 17 0x9c976b34c45d8ea4ea5cc50d75d94b4d9432ed27598bb50cb3408d74154b2c4bfae87f2ad522cd3162d4f176d747f0a166bf2c52fbd854acc24d524ba6c59afcd7b8849aba5d952b347d4f12659afcc535ece1673d1e44e5455990655c154b26cc52c4bf959eca5a46679526715d44d2f5986d204a95289c9735d9894b5745faa646122bb25ca92c289a9e98ce52706ba32bf59a275dc2889d74a949ef62cc5d952a5b5d1f50d5db88ab28aaea86a3a7254acc588b35fa27311762fd5323b39312a49c9895d9525cace56226b33159e992eeae8fa5e8a192777528a9c4d4f2c43697abf988d750e4602ca9493a990691afd2f14b13c28ae98a9b24cabbd93162c998c64191655b5c98a32b4c7d43b88bb20d1324cabb38a13165667a1428536b7) (k 5 11 0x257112ac4ae22bfacd57045d4c935f8bf4f5662cd7f95c94b3cbd4348cb7)) (k 7 13 0x6193f112148f042aca94c7d7714b2f559316189959c6c2635d2a5496b850692479a2d797953157311cd5b30c9eacc4798659932cf9292b25ed78882ec9d598bf2bd4a1dd2e990bb5991f55ea6a1a467b286919764c5868f15352a6227cbf4bd2ea1a662ae46850ab30e3e172c31ae6e4f5054bd66cf8dc2cb7))))
(br 141
(br 113 (k 7 11 0x4e4509729d1b4505514e6babe9f4a0db4584fa32ada57b3a1959d63569a4c741f56250a265faf4ab93a3686adaada6754b1963b4509ace90a17e8f2bc8296285368416ca58d754b55cfa8e8b12fd7b25) (br 127 (br 94 (k 4 8 0x458e25f94307214b7232d5) (br 146 (k 7 16 0x1524bacc4ba6c0f65b9ab9d1365997e4dae820b5157545356e6b3127a0d0e7a2ccb93ea4cae957b6a7b6505d95226d45454e5659e8faa12ba0ba82d76ae3e942576ca8516282919416ba4148595727156b2a33399eabc416db1f) (br 98 (k 5 12 0x79465112653b4559412a4e8da4ca4e82b295ea8961a2d747d) (k 7 19 0x4649d57432499a2b0a9c83573a222b2ce5452687b3544ad6744e72a2aa24c9ab112eacc5056549aae5935eba33b4511135ebb39be88cd155d54447cdb41b6965157a0d75515f449943393ec142ecf24c9458c8c2d955d9ca22189355663e8b9b2aae9335c0f739132a925c9c92e71355666bc442a6a258d670db659ca841326ad742b515514e56655abe0b3d)))) (br 103 (k 7 13 0x45cb9618f6558d7370992551d578d550a22b347c10b575963aa28aea3b41166a8cdc8ed14b290a57a9339828c3357062ba47cfa55caf8eacd23a58c3589391ad4b2a493127b28af49e92abacc52eae57ae67b0720a949498e8a4c15294758655ae713) (br 133 (k 8 14 0x3128f1ac9f4444bc91abe7a5febad517f27cbf5e97f27eae23291d7459ac71757a3f2526291b14ab8c348cb33554227293acc599572357a3e48d0b0503bb0c7b22d1e23d36688b35793e48d335fc74ae93a282a2d74a49394ee7423c9f4feba7d2737d09799a476d8285754bb693b456a9514e457aca516af5d2a2ae9f64a4955717faba7e770abc16ba9fabd4915e9f8af5fb567a4f46ba54b127a99a4623d2521526bf27ad55e8b3a9654caf4fe7a58d5ca5a0aae929a28d5b4d249e97e4ba964c53750d0b6525264af63b07) (k 8 17 0x176634cc3d9162fa0c9e97a92c8c264911ed5e88accc315e8f88fd4c82a537350d3348dae48d454758a12645e6691c142bd1f829ab8313e54c978e8c555a2e91d2c9189f2dd23509235ccf44cc5eaf353475264f4bd4753e17a579ec9391afd361052fd4bb1a7a4da4c9cabc292bf23d572aea4a6d275dd262fc7f50d4c2fc954f5054997355c773d93dcb8bf1dcae20aaf99c8c49aac2fa93c14fa4ea531f598174994ac75450a94ac94d509ec9ca95095e8f9e4a48ae9988f27d420c28f11e9f4995e8fc145085ea3d1f4b87a9c952b161c1c88888a3eab27cc38297a628c32ce3a0932ccab30ea65b8ab2ded705126c527ad51562f56e61c745fa72b4992293418eca60f13)))))
(br 113 (k 4 7 0x8396e9d574a5a5e4c96f1d17a8ca3a8bc94e7) (br 115 (k 5 12 0x2ccbb42e968291d5f9ed1315689a1492a72a1a268f4bc899425d91eb7) (br 127 (k 7 16 0xa734454d654e5574995e24a9acae224adaa2b705554829aa466232b0f68ca552f4e88fcacfa2cab9cae7aa1acc0d545af6adabca155d672313a4cd571665faab11ae8d552d199e97a91aec1422ccf545625314e455e7a4e942996a98a2aa6495f5d4f4bd27a42d064b0b) (br 131 (br 97 (k 7 14 0x67a169344442e0aaf47c57a172f44c2755d4f66a9292527d7a44cb49e505465aa4ad6e22caf4ca8482a5e899232ba5eae2a4c2d2b50a3c2d92b2748b42d26579354947d05d479331d275425ea545d61623cd63d91f3c8ab1ec6ba89162849947d3ad72c6859165152525691c153d4bcf627532b9) (br 137 (k 6 11 0xf35d5f4247392ca5baaf41ae8a8ce5334c6fb0509949a22c50932cd3a1aa93594a5c46bb352569fa6a55859956d5a4aaf3d04ea3cb7355264189d35556bd) (br 133 (k 8 19 0x4fcbf17e9f15ccf0c58e97a274af17e54e0a5b35e62d2ca595782d8d1e3143692f1d275324a479414996a8a114a2bd7e8f2e4a714ed59ea4cada5629c4d0bf416c66b1635fa3c771f495272c523a9e93ab94987d274bdb9b067b31e9797e1985eafc9f2bdaf15f8f49ccc265aa4de3a6291d4f60a355052e4c535cf7231414ad37524a595f458e94b60d6727e4595f05ae9231165797299a46939e9cca9a669192a499394a499629a2ab0af929aa545754fcaf829053e850a3f054e849a3e5095e9525c6b14b8f94257c14949524cafe3a52557132a12baa4a964be7eababe7ab3) (k 7 13 0x8faad3d27a55cbc5792f4153db584155e889eccfbd8a1099ebf4ebb99e97abc9ad5d11a5824d3a58d248e98a82c446babcbd55c8c4151e8f97e4441acafa5c74a0ad29ca8a57c1457cf59e0d5496969ed4459a873f13962abd572b)))) (k 7 16 0x2cc88c8cc320a15f291e48ea654914b7f1179ea8a82ce461967576a8285ab3d314bd978b34c64a4762224a6895e88d751d07b5994e47cf59f0b0559421b57a8fb548513a2867a9920a9a97b116bc4cb7)))))))
(br 113 (k 4 6 0x25ab71a28ba7ca122e5e93ec313ebf) (br 127 (k 7 15 0x2948fa224ac4bc7daab31454158b172a4445664952e919119eb44928aec1622204712654224b1f689118b9521394ed292a48791a333d5e81b5323cad25c93426c448c8c425d32a110e58a3294af444532508a55eaa65ad7324b9a7650a3e256aed053f4448890a50ce60a2851f24e8fa5705a28a155d3b4467a3453f11f9396f2b45daa17f272dc1edae8f92643a4e27b2795ace5acf) (k 8 16 0x2866e8faa4b9246bf292ae927a9acc1dd665f92d355258fb4425e869b9665fc5c91a628e8285332d4744ee5e9bc144b63e93d4c356936726f5d598854b51115658b3cb368821d1e6acf45fd4f91ac51f292b39aab2cbd7a1a305315251524dc74528654096654a84599522bb25355054750b3b1724ee82273052a6920f2b297305b48a4c1525919dc2c35d1f60a0f648c146acde7a62c440a3230b3248b27b444b79e89d6aa3abd8bb5c1de2e8f8a933c3ba6223d25355059199f176bb0c97a6e9f9374be3a2f5aa6284bea6aeaf4d12ce5a22c9122242a5c37a76b382c4d2b)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 0 := hmem (91, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3.main
