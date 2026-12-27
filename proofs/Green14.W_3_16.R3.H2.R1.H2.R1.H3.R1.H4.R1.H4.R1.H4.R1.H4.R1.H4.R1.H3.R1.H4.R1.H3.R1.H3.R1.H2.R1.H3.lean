import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3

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
    ClosedState 113 238 (0x50100000000000000000000000000, 0x120584000000000000000000000000000) ∧
    ClosedState 113 238 (0x800040010100000000000000000000000000, 0x1205e4000000000000000000000000000) ∧
    ClosedState 113 238 (0x10140000000000000000000000000, 0x1605e4000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 97
(br 140
(br 86 (k 7 13 0x11b0953089a48b1a652868d95f1fe264be46488af3d888a74731fcaf0e693a459e48c4cc4494a6f0b415668313344e6244d9f0f28abeaa633ca2a5f3148e361168133d3f48c45da491949661c4554e4611646289a94a142daec2ccc293a0642a44ca27e67a6234b5c919231f20cb3399328d) (br 91 (k 7 17 0x254c72e46390257572648b326d322548162883488992475a2473a2e50346d11c69f45c8b9264c53e8f44d972539344ddb48f8bb56e2e2660aa495e46e073d22a8ba0688915595325158b2d09f2cd0329d2246cc74a932cd) (br 81 (k 7 13 0x995e5654a450d394bd724c9f41ad053e89a1353d2ea549689a9e8fa29281d752d4f636a2b14c6873b2895246524c91329d8a8d1154c5234bd1b5cc4d8d653c4491a2267c0c933c898a9c9b33d1a29d929d) (k 8 19 0x26c85a9c9f18ea2acc9192eb92bc91cbc598a72ccf2329064693754d2397d5c2bcf6679214b8c762cb94de5ea2d0c94972174cd23533251324b92d1f4995c87d1749798b2d2348fa75664c5235f89d26d0f2fc9525cf71b1364b93e20c6b12e46a6d1f1260f6cf4bc7f4192e46acc25c8d59a7c5d0f64ba262ea9c1c481175064babd3a27c9d648a71344c53f25d4e57a750a1924b8ba46a74692047d0e640891df4cd4ea3685628274f62e90aa72bd2a1ac1747d1948d1ad3a4bacc9b09d59a7c5992ea72bd3311))))
(br 146
(br 135 (k 7 15 0x2e498a47594a47e91a4c466ca4b9514d2574fd504cd11863a347ed046246d4f50d1342c7e23541268692fcb7491524c5715f541665722672351d2f42e9248d13accb412652252a92662a62c442e4d531e46a0a6a94a371f28691a16af) (k 8 17 0x11713226912c722e7344481085aa512d0aa2d5514898b3679153f5119790b3f5175794318f133f45198e94a5f0b4441fa49acd9e6bc6d1a0b98598e833f51b1114a55fa6c54679aa409464398e5cc4c8aa2297b5d1f379134bc8d9028d3cc8c88a72564af4464690a3e8d8af2a4918acdc44513468b0c551711b2e67691c4d119688a9fa8da2723c8890a231345d1f22e89c8cfdbe923485173f513b99154851744ebe456aa5ec91514fda586ad0d7d5851747c5ca8b2346cfda08cd2b254a531148d4b46e6e9712935646938a29ab3b52c949aa5cd0e2e277178f9379085998b414c5394a462a623165b1747e36a4a6613142967294b422f2d42ae44b59b5f6769aa971b1ae8f922d58988a8cd94aa4c58889eab2c4a3e506931b2e5fabf))
(br 137 (k 8 15 0x94cb5352ec94972971723da529197e9bce49a894ada8526535969479ba1f1b2465c97e87b548789946ab43694690aca0ca994a4a91323551b54a7294a365a25a97a5846902c51aa4f9469526e4a636a5aa57e52cc71064b97e1253331e974d29abedcc1ed3b2ee9b372d36d0852a4a34e8fb351618da522cd8f2d6485495b1f11a4bcfccf2fc9f99e5fd7467afe5fdb49498b2d91c44638b32c59e4e531574a89632d46854a74b90a6ced235ccb52e172971466d13a8d9ec85972b318e5cc8d9257d4b4b4b1444d52468dae57e169236773151d2319e9fa6291cb61efd091a6b1f27d923f9374b93127e4fd0c9a94394afc949721f5029743d464eca5a6f3951d6108596993298d88f8f30f2fdab15) (br 143 (br 130 (br 141 (k 6 12 0x12ab12b44f69215b3d2c58d4aa6e515635deb67b06525562444c2c69413a9419ea5ca2a7ac2aeeb48b12e64288a24968cd9a87b9e89eade8290a2256acc2e553a0a6ab88b9b4a2315) (k 7 19 0xcd2343d8cac1922fd0caad05459d5e4ca991c5fa264c92556e888a49946f1655a44479164c9168762b489264c9249112b53b26caf450975b8e20bab71f50a4c4b348dfa48d5ab90b94bc8d568992a48d334ad88cdc2c4f6978fd9192f48d6e8891199b1c348b23c92d0f299cf4fd54888aa55a1134340d3348d720f29348d32d5)) (k 8 16 0x3252d43d1b19a16654a6a4d174579b47d07b5387b3589b9ecba42a75922a454a344d1f4cd5f83d96ebba5ca5cfc9dcc61e152578f25b8de5f9454bd34ad149a2df4bea9a5694d2b6af5591c45032d29091b2729aa64888b98db22aad342e56e9ca373d649431692452f1b3565a4b49d4445b90a6a92297918b91722e636b729a66c4448d72d55f89d35499634b73352d87c548894b4cd230a748d3b11649115f92396859cd53d4ed115f54b058d7e6a9eafc51535a4b1ab4a7a58ac298cb63646d3327f3548c91a6b314b61efd)) (br 152 (br 126 (k 6 9 0x10fa197e59c8d270b349d235c9aa63c844d57ea49498790f53e7617323535415265b1b31abc853c3d3b11) (br 138 (k 7 19 0xa891687a8c19ab7a86a3a9f3788cec4162250d4f28e772f4e494a76b71525053ad513788a7215d9ba8e86275ab731365d8d719b379dd8c15d9bd0d394bd465b89d6ad6c4ee6e4e4b73548b49d7e59d4ca196e2829d6ad2c24c855fa222764baa4b145cb95065a2fd372cd931b0a72dcb346d922de0b03) (k 8 17 0x12f3542e55a6393750c6f5bcaf2fdaa2cd6e97c8c6a8d797c3c91c9c448af5747d039a25468d0c244d352a1e48d668a30acad32d2354d44acb3708d4489ab2b5435259b432d5d535535131b54864a148123442892896291b354655a482aca26b1aa916539568851452354da1a6e59c8c236862aaa928cad9b93b50d4f0f0a19ec6753b253b110d746e1e5548d43e46534cd5f8b311aa74dd9329272a1a5e0adb6a5b3755cb731d2f25ad582a3650cd54bd23292a2c6e1f21))) (k 7 14 0x25a67b0aad96681c6c9ea8a81c8c9fc3c85a468d891d067681c55334a45b52d2b60a5b53d8aa6721176549664c91a2ecb32a48db68a3264b33684696654afc97132b2c169a1464692ea908d4498a99969052cd5b11))))))
(br 93
(br 140
(br 133 (k 8 18 0x11b52ebe5f18ea5cbc90abc9f14b97a23a144d4f26e96896a7aa3486725686f57d4b6fa2297cfc57e72a59be88a5e253111271b4bd676927224a791856913a5f71abce0494e56ba2f381aa955828a19ed419e8a9a8ed768c9b2a77f4fc5c98e92aa72b0af6bb5ebccdc92a7f67b689498f7325e6bcac9b59ec637d254f627230a11063491aad2369928695ecd362f337438c0ab499445ae2b4df2655e107435fd6725ebdb5d2bcf8b515346f02adca89ea875754d03485394ff164bd4b09f4d95ea5cdd6725e88b5c9b98f2b54eda4853913746d6631b06a1d2d5d0de25a23694fe9e28c9ca532d25b1137d2589b3c6693ac59729098e2149340cbe8fa9ece44f47d506724ca84b6cb54610aa5cdcc74a65e4bc63ce5294b63625ab94a51b6f8b6a272d3364b15) (br 129 (k 6 11 0x54d470f651c5d414dc50e2ea3a46a0aa694adca2a6e468cfb2a8ea98a32de833924629c8fa293f49d234e87b235ad5965248d2d9b885a9c441bd5f91aa68f87b2734154d9e26d6f1b) (br 137 (k 7 12 0x94c449ba4a2748d2229294642a7e535f33abaa365b62292888a75835959f352725695f2fe361664ba7c3352d4f9ee2228c8530b112b6520a788a7d0e4d456ce59f53292b292724f5d4d5258891194d1c5195a96aae6357d4b5755b463cd6224a4b96fa4b170c7c48c74dd294697352557446a723) (k 8 16 0x2daae99b2f4a4a9896a0c6f6bcbf9894b49d2d2bdaf2fd9f172862655d234cd2b65f0524a11aa0a6c87ab95e2ff1e2e63e14266d156d0c5a2ae2aac955d09b58cd72789b35eae35d1f4dcf79b08d5695baeb0a27349be89d31d29aa95d5f4c74a64ab6e24aaaaeb6d4c9bcbe2233446e844696d575112687379312be98f8d25ea1cf60a4e5534bcb74941f67a37d3a66e043e99b9525ea9db5278ac8c28492409724692f56893284395e5321d4974284996e7b16d416468d0b356ebe28ed65ba8e9f13a9698a94cbc58cd73dadac1aaf5388a4a274cd6356913e27d277310a98837b1b1610a9f4d9aea7d5c5ba5f1f26a94cb62b1b))))
(br 146
(br 95 (k 8 16 0x14748c66a5aa587e99b631aa5c952df1c5299195729f2d4ee361529ca532333e57170714eca699a9e9aa7ec7e469093b9589320c49942b312650c8e36ff27210b2d1b5729485d54c540d23c912509532346ada48e9a9699b110b1314a94694929259a4d112bf1f5a9421fe6aa525cd7f4a4ec4a6bf1f18a5099b11cd86a93d336535fc893d51d1733d3bc38cf51caca525cd7cfdbe89dca4cf3fee61af2931cb93564648c7b33c9f153174465b13) (br 90 (k 7 14 0x42c33e168ba26771173c9032d0a62f87aa28873ca4c2c6fa9a9510f44d574eaa1126508e51123633e2e48cb333c91a9b418595189a22a913b8595735d3b899138f93d47e2e53442e9691d753f24624d16232913e9aa76194c791a5a11e41b3c4798e8dc8c47ace162171b31dfaa2834a346d2b54d55623490da949261b45f408b327d52102498ab3d27cf24f56d1b4eab9) (br 145 (br 75 (k 5 9 0x1e44a62a7fa2e4a6277b22e89a8c599494a4d588a36277438bd143fe3e89a36fd) (k 8 19 0x3f4cd132569315c8b93551b31c85bf672a49532d08524d3254d046292922485588c55187b3f425569112153226447a8ca0bf5528d15a6691262893445325487eab4992a51a3d1325488dd5d8d1b4fd31d4596898ac4a9a08a9aa81a53266a6cb124c4ca8cad1faa94691c5165aaa917a08b328cad1a467a651a5b08d569723f4ad2353257889a34fd12552651522c8d66b98a223431aa6398b130dad7968af2a4ca2bca926d674dcd7aa8992a68215a594e54926469224449fa519aea9469bc4695231496a76835167242d3b44c9dc5eb223f1744ca998a227908d1d591a8aba22f51c4a220b326d2b6391e8da6e5719a969fb411be8b1fe51a2a8dd6c51b5c8bd167214547ea3894451216fab88523d8e4b5470b44c6fc5d11ac92d1129ea72fd28d521fe8dc2c28d8f1344692a1)) (k 7 14 0x1313f49fa631747c7e9464f59f0b45422966caafa166ca88b0b446b221659b1c8f46e7254a92256539ae59c2c95c5d1f1aa8da2f134451b2d0b9967594e61698a4288a3e204ff44418e54b3e1688d64859fa7fa3f3950cdd2911747d11968aca533b9ba2697))))
(br 137
(br 138 (k 7 17 0x1354b52325a9724641b1d2124298a522169acb4bf4dcadc8e7248efe3271227ac92fca1ba95357d4748d29ab8bfb085d3149da6a8c252a324ca727c94a75924dc9c90b234b5615087b252935fb7ca6a6a4c5296487b266964d65a9bc6c9ca422c45ca7ca329d7ed5) (br 144 (k 8 17 0x59a62b9e746956c568cf8da2e46d729713e3a8da6a92d3f5624698abf1aa1d8ca5c8b9ad9ae564c2a7b29524b996ad4a6a5a1065fda531298a327c97349354b6b64b50bb987fd34cf4c47f9a44e9727fa36a7a2f5bafb24bfa221513172ad8d34a4cb4a6ac73d4d44b8b1b552954d9e2fafe4457e2e5be7f89f3a4ed57525111675a69a96ae6536aea4a2269d985193a832fc88a5dae33cff146df5e6b7231237e9aaa1a3688858a5d232fdaf37) (br 148 (k 6 12 0x26e23531b299a2973153d49584a49af23aea5a7d1036491a969539d12d5a94d64e14a6a6e96a46ad) (br 150 (k 7 15 0x292a9a7c2cf06e2b3cc79316fa9e2d4c9678a14c49915d3f3b10e47c6b33d0233d1f639726ac8c918cfb989ec8ccf5350248ca12cd5b0b16156512568bf9192e59d9f172163f4b68dab4b32c187253d4c44d84e63155922462a65390a144d850216a4d132c50a7b48f289638c95646793e54a246113ec58d85a97f652878d225ab11) (k 8 18 0x49d3724eb1aba9bcd4a9a7647d3b91a6e958a12e4adb88b2da448e3ecede66b5127b4d13b9e90ab2aaf5914b9aa564d573938a1a971f4ac6ac9d7e3fd0b9bd24296a4d353545e3e95ae69384693d50a6450a76831428fa7b5b9191f35d479bce447d6a2fe6a4d5475094d9d93b5654d51ca4cd66e24c6fcecd0887356dac6b0aa6d5c9ac7e473105271a4eaf2add7454d36621e4a95266a9382a5735a6bab2a9b314fd1747c5096aa4953354e453c9d7e5355f4e51f4fd1714ba6cc527067a771b4fcf653ada5f4c746e973564866a9b312a69fa3f351033d93f1b49e6e2a69cd75375f46a98f4921663a6e55d6da9d364711)))))
(br 149
(br 126 (k 7 15 0x11e9796f73262a69bc37ebca3afd3729aaaaf25a4a9276b998c8d27584a59394d45ccc6465a96b4ed2f54c98a4d431fe43a5eb348e0b1f2828298e414a12d4c9505fea39312848547e5e25b315bc6c82a4224d2d599872ceee25f052d69a2738723c90a5a4b6826920a50aaf2f91c2c4f535504b6afe3897339919454d5772aa51e5a9ad451317) (br 144 (k 7 15 0x2fc5555a46b1a968d8972ad28c995069a449234ed4733e862656e1f48d534ad97c141bc51ab6bf33d3782c6c479ae414c94b5062cee60af6ae746aeccdf35d3929257cbe470b08391aaa9b8998297f15) (k 8 19 0x16146c97a369ccdd311729b92d5b437d3a96d554b4de7252cc72e51b98b241bf53355771ea9aa38d54e676679ae2371751eb6bf18e9b9434bd3b4192f378d52a57e4dd424dc6fa5e63a0cadaa69ba84bf9cc8ca6a5aa29455544c96f2dcc93d648d527aa5a6f1b50d55535454d6b22373d5546955d19e319ed854d16315c48a2e24b93248dd67023554319eadc6c23e9bd868b4d4d44dd324497315bc94d46c4f5ab0b206aba6a96a3e224cf8b89925ab98a84c962d54be1761b498752cbf12d6aa9a5165e5e687231574dd9ea39457f96e97c6c4b5556aa8697c2e9215c4b6468aa3eb0b542ccc991a4e5962f430cd4f6463362a8bcbc635b191891d5d03516f293d3662355434bc2dcf6498ff51d2f28d665253767c6d27236a199f1742e83051be5355d6487d3357f29)))
(br 143
(br 129 (k 6 14 0x1234dc8db244f5aaa196e2651b2ded2c6a5c2e425a2e37a3c7b214a4972ad97a86524a75b8b952454d449ed05aa24eff24cb78dc1529) (br 145 (k 7 14 0x13906d57eb69b92f5c866d153f16244cb4a6cf6922e4a2d26d24bc3b134514c79699a9ed2454992a4a7b37a8c146aaa24f4b4a6e5486d5ccc4a8cd40eeb6389729bce5faff4a42c6ad93c4eafa234b5569fa7b19a4cd5e8a5260a149a2a729febc4a566b4d5eaa4dd5b524a4ab753a6c45412a2639516f87131d6e544c76a8b96657d4dcd517ec79ca2315) (k 8 15 0x2eeb9a4d6307b889fa8aacc82a528897758c7331cb956e2a2829a92e9f11cc625c933dd4c1674968cafd6cb95f9534a4b357d9249d394d5314a6825053d28290d24b982bfc12e318f6ff5987b52d5fa9cbcada924d8e649adc5247714e5356d92a595b25e0a5fa6e2e55b2fd372be5f92e504bf536922feb6534fd69cdf4bc9f9b94ea654cb7b981ad1ba9c15412346fae6bf399a33fd5320a7fe2c7ea827fa6c8dae5273b115b1b164daa6bb96e2b64b9453548125d4e5054d9b973054a44ba9a324bf2deb656d4d9bc4490a0aa0972adc5c354c7538e255572534cd9bc567743)))
(br 152 (br 129 (k 6 11 0x4bc5b9af2315351444a060a6488f51459c6e5a35cb39192351c8754c1d5ff6508558595b699b2f9bc449bca42752d46d9250a0a3256f15) (br 145 (br 139 (k 4 6 0xaba375b26a9dd0d29064d168711) (br 141 (k 5 11 0xafac6bbd5c934b53b17e6b85fa0e8657553ad95d5b692a69455366f114a4ada5f2112650a52ff) (br 160 (k 0 0 0x0) (k 8 19 0x4ec5c8b3b7a6ead14356d4bb6aaaa2b3a96a7a55caf4ed2d5269ad50ab8f75347902a28b12b4a96a8ad9bb7cadae656eaf2f28a4dadc28b7f3557e514c76b8b7a5e6aaa68331ab79aa136a77f526865149d4bc5ba92d50ccad3453dadb53ad94d515279bc446ba869bca426f49564592e55a5b9aa979b1a6c844b4afb4ab2548875c9599ba761534bd06add0cbf4de221065cd0d672cd372f35b4be42fd29a23c9b9b850b7d2f6b8fd5357e52566ff)))) (k 8 18 0x37cd50d596aeab18cd8aa961be51a7cde67c4464a869b8c98acbc55d2d9bbf42b69f1be229796e49c1488888d4cf6569be5b9fa27f11828fd4165eff26e26f1137dff2907ea9a6f96eff4be0b2104ba9eb6485114e4df5f921a786a9730561d41a1c5c9d8a4cd4b75648d25e82af84d93a20d2f3b214a19b8cf5f85698b571ec4fa7667afc136ba4ea6aa6b249db063559e97cde2231a62c454196820c5ea6afcb3276a4d04c97fa2e32466afd499491132466cdd2d2825a4a93266aa109db4a5e2a2fd173fe431b))) (k 7 18 0x15aa6c44ff40e8a9ea7323504a6856a9b1140e8aa0a7a9cc6c88a732724697a4e889ff3523643a060b34696b1185a4f2d29a2bd5b2910b4084ba75052fca13d9394a44ba752d175624e49d4a4a96790f150cf8d859c6e1693bf48299e2236d2b4ff2753d91888db4ad2752d3f6864f62a4463721)))))))
(br 129
(br 107 (k 7 13 0x13711b9ba572341c2756262a844e4af678a9dad5718a1c5665cc1c67c6e4637d1b94856ce426c835a9665cc6cdf85c64568b328ccf2b4b12e63648d0b46d1947c8b2467facdbe48d1b49d1515e5ac7dab050972bc85a9c989238ca6c5dd533da4643ac24d94ea35a92342d1b584ff44c91cdd07598a72bccf22c4ca8d8b11) (br 103 (k 8 18 0x2cc1ab39919928dac32b09d46d930744c8d91b4ad1aa98c4b8accafa2668ab327ab513aa9abd7515f39a088f2cd3954c59a9f1b85852e8aa9d0d138bc6464a2698815aaf12d27a1aae8346c7723ca199255d06b32364b94628cad6f993138cca48905356b4b1dd2d094adeaf3daae47c668652cc94b5230a1a7e7ba29274b636274a532653195986aa9b2313a28b334c48f5bcf719126c9838b5294ad2cca325c132b38d87b94cb4599298ca5b5d6242967b949ff650a14b5664b98a573562711047d0e2293a2a91915599311ab59162569925b92659c6d2742d1595847a22b34ac95a7a918ef1b54e3305) (br 89 (k 7 17 0x4c91ad19154a63ea593141d1b4a6ee5891f49c8d2f3fc29a9ea92ff51d6f4be3620a4ba7264a5b318a825ca74c95229cb12a5313c97305284c90a9524c914ab982cb63e83a5246ca2d04b91068f0f6bad6565139a0acb471778d9bf0515a48d0664ca632324c51fea12940aeb2a5ca32f8fe9f91e94c650788add0b) (br 87 (k 7 13 0x48d0b12b4de468ba17191374ad1941ed230895a6ec9414919271941d4613ac94f5231529e15b41a764dcc66e27723325394cd374551983c441931595a8693a2e26e3e94894a828ba8e47aa7435ad398c8cd07b22d071912d336629b888c94548895a66c660eb7) (k 8 16 0x296835aaaa9698a97a0e9bc450542d191375c94258894a6eb529c45d0ab98c889a0e9bad4c588a0aa328e43a164dd054552b4650b53a3e9b22a4c52f14b1b0d52e6462f25cd860a64c552795896a5647c552708f8299317a1850a7664cad275390509192eff1cd2782a2c454a545a9c8d97c12a53a647925e0a5096a9b8fa5245d5323c6f8a0b7d3f23e869b11e6f9072b11b2f85068a5cc5d2948d362469b1ed171f22e94aa6a78c847a3ea0c660e11e97c14c94b51928c8d965479fea493f23cffa19aa9b13b52ea627f5b19b3b5554950cf697a9c23d2f9194252e3264c1e22b7)))))
(br 133
(br 107 (k 8 17 0x2e505152b543c14b4b43d5e2d58e4f90c530a72b60a5091a33e1e7316a8c91592e0c8ca1f3325687d4c63c4c2355a58952638678c791a66a14155e48c46d4b919be7b2956a9b15e232af23d9e6283da468c94ab52bc8933cb14da0c4564611a56c65374a5213f50509d56a0e7ead69223290a0aad26426afafd9690715d5ac6523888ad2d483578ff44507236399fe5893aad3f43fd169950acc7f8ff48d0559952568c74955e2849598f0558891a4b07264d52b4fd083a2a6f0cd2395a7a8cc157293) (br 111 (k 8 17 0x8ca4a83a0aaf27c14237cad191dd074155f2344c2d572949aa44d0546507c388a96347b0f2b19e8ac9477243071925096a8cc4cde17c4b6566b56d431dc285632be568f1115251e4e97307918b9315193250729ebea3099a8e0e9ea4a15a62962a38982bc6f584c5648b98ca8e56539cc898239ac7713a40c1caf8b6a7519ec6494a4f94e142a799282a0e8cabd9e4ad4f4650541c3f94ea98ae465028391e4ead40deaf958af83a2653952c912b91a8283a4a41ca55a9238cae45851e10b194453ac551a0c22b2544d421423d8de9491eaf106b98c895a328d9ed3f2956a82a6c28cad29e0e9e8b507721d6b2389a32668a953d3d29d19648a709d64963074f49b4955e93) (br 89 (k 8 16 0x12d231351124c51926a111ab524aaba362bd3f4be8646c99b98579432352eb71912d48d2946a22579422371110e3f1a4af286333715e9787ea8e50a0a5aabd3f047579432f9192f3f6e616aaf1a4a19bcac39a5e62c960da7eb244994ab52855f0714294846a864aff0fd91a6e3f9ff132323c96a64a0e494654a43491a32c644952134ad4c923295c1431e46a58fc4853d82a727ea5292936924952b24a89925b5a46649a420e4a4da2677968418a232c6463c1499272839fac95783fcc789ad44a4994dd0631d1b605375a89d3cc65258890544492c6c3b1941164387325445321f546c72229d13792a2256bfd42cf) (br 87 (k 8 18 0x2d492a9c16a7b4794f2b16b070839bc5721d428281bcd72b1dd3729c455114853a369fb0764a8c8c91e9292383a0a9302b8fe992249f50a6c94a2e4fa321063786ea308a8ff0f48d4628d077f106918bc3b958355061aa83378772ba7842896a0cd58a841c8e732b238832f862cac7327e6e464b5314a10fd4098e2d4834ea8e0e3b84b54192c3c0e6a3419331916c204d531cff92a22274c78ca848cc1536cf) (k 8 16 0x20e9e8b592a328f21e1a51a53c4551e9493b2b20a50a770744d62529522a592284a95aa8c39a36489491a5214293a494a141495cdc9d13b135894a54a6c4ac4fc4d076493b1dd3787a0a2267ea36454fd83b244cd3b3f60f05499364ac9311582943071469b88aa8d3750c4d6211e83a850f62899aee9dc1c47cad131254acf69f835a0a4f184da223194ad4a9b2269593647a2d6ac723283a262573f13d7f20e50a7c8f3fd261373d9273f0bc4667e83b1e6f0de1fcbc66c7383a2a44a6e8f232929128ac3d46234ff43d051aa7ead536a7)))))
(br 89
(br 137
(br 127 (k 6 14 0x1fa94a2a46e4a2a4cd88d7d7e7b1925a9c4992b4df13256a7e8a95b26d6bab9574c4ad455298f86fc9492ca69323222cdb1637cbf4da5737) (k 8 16 0x4cb1c9d1be2658e4ec449babe4454d26f536f9073f4a35fa7c5f8d69591b12c6b26d3e572329b98c4d57e338fe4e8bf37c1f0b45a99a650915f992731ae4d5538ca753e7b17e6b95a2d54b6f8df12d8caa66b8feb51be569468d25cc9146bf4fca41ad3e63a1c695191dd7121e5a2b52d59515146c703d8e632b29629d495424b54910737d3146c9f8ca74c7498519521433da4d6b1b07920e3226f195aa74c7889190d24951b23633494dcbf2328a97f2d0a928ca52756a5fc44c994b3c50a62a4a4a9089d31d3788851c449baaead94d1c26d7e4adbe157458b1a5aa6df2fcc72e52629288a751f5bc88a3f371be8fca494a6e77091398ca2231994afcf623e51b1d0e24b4914363a532d4459f23))
(br 149
(k 8 14 0x232a5adc9b962cf1634726e545194e6a6b18af47f1258c8c3255e275432f1932911e5c95a5244d2d71f0bf52e3f612856e0ad9692650b3cbb9ecb58f6a392d5ceeeb70bf5ba971f8d88aa848aa4254abc5bc7e5f05093918bf57a5e8f92149d652bca125e91c7e0a14257c8d414be4a2dd471432f8ac1c92a3e2bd1f2430591882c7e5e4d45bd045056f6b4be36fd1fa48c66953058fa4e3f4b74bd3937e4294a4a152693f4a4c14b52e65a97e9ca625264aa11055fc7c50b2636ff)
(br 141
(br 131 (k 6 12 0xbfada5ca4b4118e58aeec5a4f23246282a5dce4a27d479ba844151949682a39472dc9349e6a14192a0a90d8d9f17ed749e474913567abe4fa8e91d5c24d7f2e6a65056f1f) (br 146 (k 6 12 0x177a0adc46b3c5665a49a8250c8c51ccf48e8294c547e91a6691f0c52a4b1a0d244891258a4c234f67ea845b91f735f96a4e446962a0dcc94a9aa0943571721528d1449728712a0d2646ff) (k 8 16 0xfd444aca232f1116793f6b22347223230b949942a492f1be9799f231262956e1475f4f99ebf29ac925f37888b91ae33d125a71a62c4541968bf28549193117f85f992baa6b7f526522fd37324a0cb62a524c94dd574b6433120a7e8be8aafe5c8a4ab6b5afd3e16b82921a0d6d4920a909fa94ae56e0694452e50b3eb1adcd727e5e0b95260ab70a0a5d7357d6ec92d425d738296ad71fa6695f2c541a4b462d70505f5f2fa66d06b6bf7f86bcbe6f1f25e54d5d5f6b638893a5345c89895d5534be929b9a11264f99e9d63579b689f51cb72eecf23e6bcbe6a5cc4c91ac563529968b697293132529265ca532d2b69b906ce932a12a697c7e2a5b4cd5741a493a489950a3f3d2e688a3e5ce3450a3e88de48fc560b19)))
(br 161 (k 8 17 0x12f51d311265ba5e4bd4763ac214f194965215b8cb3d474e856ae6cf51e6f113f496a4e8fa5e9b973050c94de222a4cd5752737d2f82bfc8fa0e5dca331c5798e8adecff0ffae9053fef69ca2ad72dc5ee22a4a5b8b3d847ce693adc23ebf31ce6579ae7b0ad8f9fa98a0aff0f66ba4e7f99e2b1fe3d8ec3d9be3199e4b0e68a9fe5c93a6bad8bf0e657b3c5c86e930e6c5adc524b983c9c4956b4a5158fa0a98bfd1611f6391e4ea529bc445cc149ea6a94a0aff097c0adb154d88c8c746a5f112922352f889727ec1ca297305454afa5e5bc7e9723) (br 165 (k 7 16 0x514c79ac648ccbd2747d3115e525252e52629263c954298892a8eaf33cd721eae18e5cc963f230cd2d68a18b194953147d8e3244694a56c6525948cf51e6e126a98831e5534f91b194c51f285374e9454955319e92d9c92aa7190893168a3987b234cf4e95f33d2f63c1c56afaa69454be4b1f28b5b91c4491a3e4de22fd11fa2afa9b92f4b51f6397223e9ea334523c44692adb1cb991c14b6a4f15) (br 169 (k 7 17 0x48d214bd1935cbf97253c1d151fe4191947cf64551941c2bc8783a6e9e8fd8fa2a47d2f4563237dae7b23eb9a3210e8f9ee0e575ae4b9188f9ec3dc1d15464b61fe9493a5cc8cd77b23e9b9195253d3fd1f135505213f60e8aa7a4de3e2de327b919074f51f23e2760f2335dac90891cc49195a6f93f1f829054b54916d1687323c4d2c9334be3f234de228a84cd6e4ec46335b) (br 173 (k 7 12 0x57d357eafd252be92a5a4e8cf9bc443fe228f97263a6e9ec14978a2d7c832fc87136b74dd2f88c642b49cac7158fa625b53d49e5a2e2a6ce5354c5fa908a2c7d494f5378285ba3f158c857589989aea49595246592a3f454bc57cf64399e97cde2323) (br 177 (k 7 14 0x2352f8fa0f2353c8face9b89790f374a4ff31c92a325260e574ad9bdac5263e3fece5157d83eec839498f9419beae4647d3726eb3898c95378fc8f3615e88a9323c59ec19f3724a2be328fa6f23889fa4462a9b) (br 181 (k 6 12 0x5fa0a4e9731918e5cc1c2fdfe4eabe9398f1f20a7fa8f3718e97a2a7f9fa495672e63226b4931c8f5bc8ca74b928ab79ae0e2be526ae9fe0497e54abdde3e444b15042c60a569ee6f23) (k 8 19 0x5b2fc8311145519b39112bcb983c8c1ed0615e7f9ed7e3fe6e46446515abad23febeb3a671f10f0726e8f88735d3583a424bd334dc9895a66abb118c9fa23e58cdcc7829fe35cff8a9ec8fb16838439ff1f62d3735d073d8ec4ce3e4452d22a549bf1f3d92e4647c3099a91ccc8fa0e19e6e4567e5dd1f999ecb648c9f9ecd77b096c1926438a0abc4bd8d234b167e2cb721d1f91dcc4b64aa48ad51ccf9b8ff8f93731d1f4860a13a9bc46325ec514c792a9266e3e9bc45212230527a8fc5447d3788a0b1908f28d1a58a83cb1255251f889fa9ea4282a2a495398ceec4953788a2a27ec0a729bc45158ce2e469b))))))))))
(br 137
(br 77
(k 8 19 0x6a9237ead4c514a5a88d14a44a2a9f24d0a1524b8fe9089bbfd6b113d860cff4ed6b4f8b949a14b113519cff4f8df96a9f9db4646962bda567b8d850c54989432508d5094a5ac45aa1629bbfc3da7d0f4b4244a92b8da24d431f507232863d92f177e8ab9228d12ca51bc9ba7e878573164648eeeb5abe8b9ed46bf2329ba1e7f87b13e3d9fe851fe8bb541ec9743dfefd28d7ea7125445195088528d4a2853e28c9d2856225a50afd520d4a15691b28cff0f69d2c58a63b3c2953e11a9f21c9317294c5ccf9689f3fc58a22cf9b8cf8c95f13c2715f4b5ab3f4ac6aa32949731722e8ca6e6322e8ca4d7edf)
(br 69
(k 7 16 0xb513108d7922a5947d622c572097495157fa765b32542bf0751f4850fad51c57e9f2a4ad126162528ee6f1625f918469aa2e672428958aa4c9f1fc2449f63b157ea308385947e7695a4d7e23e50a32bf4f8bf7f90ea71468c858946dbafe935f85c9925f98aa325e467fb7c4653e43a8e12a4b85b37d42bf2e4a92b526d7)
(br 65
(k 8 18 0x2d876bf29c45cff16d3e5fb7cd709f13e5b5a97ecf13e25cdf1625916a4f9f57e11145d354a525a59534863296ad4bf679ae7b02234b94aa60cf4b6ab3d6a549725398e6b9ac12e3f96b1112315495075f88526491d0c91c1d8e0de92a8683ad4bf20ec767cec8c992056a7afe7fac4b56394e41c7d5fcac7f85c519429225a8fea516a972e47f8b2b127d7e0a55a99a9f3fdbf1b04e638ee43c6f2f63e98abf076cf3d84e9ed294f83157e7b29ccf31e2e33cd731cd613e87a468bac4c92d417912268fe04e7b0ec771bd172c8fa62afca717e678bf314b12d5374fb5c37a1ea78b14f91567b1e7648d171255898a5ab3ca70fa628febf12d91867c8d29a9a2edf95827ca993e573147f9dafc6f31e36a3)
(br 61 (br 107 (k 7 15 0x222949154a50f485259d8893153e22a44b54734dd295acc591afcad29c5091ab10924e89d21c9f6f85648d2eb50d52041dc9f6aaa73b1624fca4ff4ad7ea58a3131519224b902949febf91a325395a93) (br 103 (k 6 12 0xfa3492a2527d2569627f118c8a196ad417c6b2a4975aa8c4f92a508a122a92ced4d25b2913e31a7f1145d46bf1190bf4b49ab41253b44636222bf3993ac50beb1) (br 95 (k 8 15 0x1575250729296859bd86a8e6dfad95cc526e8d9aa9c9393551b90a520fa4692a892863e9424d25b293162250cc592cec4e5aa94c5c3e87d1251762a7c25b3b0a1254917ed2d2b089889be4660e36a04959025716a909fa65a988fb7d3909faea9a9699b11263259484f93f27e775f16a48d2c4890a5894a2992b236a8a4cd48fa5353534a9dac3354a5a94257d6b4f8ef1116daf84e96a96c78ee2792d4fcee3654d1726252a528ad2c48da452c8dfe93) (k 6 19 0xd6b51dd191424682467727c5f4991a3fb5481275374656a54a8c0d64b294955a9468ca9c5a9425294e918b551b24cd13ac5)))) (br 57 (k 7 15 0x5894f1718f2313e2b8de8b9172458e1625696d9e0ae3fafc770d84b97ecf15c6f45c56072d79228aafcc72594f3b1ac2545712cc55f8ce2fcde3f94e45d8e439af2b18a16d491a44fa151118d9e6bc6c5ac2dd0d075f99e37cd61311f4a151923a192583afc27d7e6395acf1626792d5f992df9d85196235542bf1aca727e7fb5e56085354a35ad473fd3e41c51a7ea695afc28d7e56b3e3693) (br 53 (k 6 11 0x2d519334ad2764993ea329cff0974f926d70d528c975a83ea4c771fc8727c975698acf119192b92d526c7) (br 73 (k 8 18 0xa70ec5f31ccf35c389be2fafc4b52e639422c5be6794b48ca329cc75a8a350d571466d5250712e2e4468ed475f0234975f6849f06c6d51cb46fa7266ccc839bf4b5f89d2e4c7648a329cc733c67a8467a5a23a965398eb520e4c4976ba8e28d4b25afca9b24573b13f27c6b93f2d5f86a9febf31cad5091a2be4fafcc75a8df648cf9187e9534edaa4ee0ebf2868392ea72b44fb7c7fa46d71075fb3e961aa7e8d56fafc5fa8c64a5a8ca9c29a46c712d9da227f8b12e6468cb5c5fa96cfbd89dafccf37c67a468cb5ed65b0464faa3294b11aaa15f94e0a35ad075fc8d193fdae2d4a92b4c73251967cac1dd6a568536f6c789e0fa851c4a34f935525290a19abf521a9d7c94a2227ca19dcb42148f83e3e92e714fb1e27cb92849727a574b223195f83554a5c94650a0ebf2c4b5638b5464c92c4222a52c4a1a9afdbf1b) (k 8 15 0x1111be67c8c4bc5c324628fabf4f8de48e2e539170b69f638bf0c52257e5a92e9f6b88a9fc9116c971bc1b6780ecc7231bc37b3c573b14e2221e4b63909997d3e43c792fcfe37a2e2324baf17f1518e9129e764b02852d4094a5712cc55f93512d292527f16d9e14294b3cce12d6797e2dc8d2919f3b18f473785c98f234a547439253f62f2b0b62853b2db116798e54c692352b0791f4be4d511338ee9f5f8df1b))))))))
(br 141
(br 147 (k 0 0 0x0) (br 73 (k 7 15 0x52a46b51221c4428fe5f10a832554a293633f45b23d423549f5c84f9856a58afc5aa2292a628c858afca18a91991adc4457e82a328fb7c2457e508fe4e98e5295256b3c569174e5152227ecc48aa6a7ec9496a9288c649d921466f2d089591a7325d1227e2b075f96227a9492942a724ee2abf2c58e24a53e3245656bf2f2d0a2a58c1d6ea3) (br 69 (k 7 15 0x33cd706f5f98e222428e6972956e1a4851dd112845894c4b152634ed9f430cf4c53b5f8cf2d4a55bccc4ac95a0a92e0dfe60d253febe04b93eb71be62bf35e7683087c953d5b8a14f4a52a59e4f4a15f9418cc8c3d83597c3720f3b4f88a952bf11ac52942a57e8391eb513647ac59e11583a56b12e44f8debf638bf1ad191418ca6c26e5a1ee932b1159dc1d6e10a2da7c2057e5a4a95ab3daea3) (br 65 (k 8 17 0x318bc4759d4f29e3197c6f4f41fe8b9a446a145b98afc1f57e9f1254fcdc27d6e91c645f9fe3fcac1ab6713876a9a56445254ae2e24a83ced1757d3e12d8a9fb3121e82a2f434f41da6d19142a4cac26a2a58943075ba8c50d2d415194ad8f53d0f27d6e5c84fd2c615a84f9e4314843da5e4bd6e5dd3f5d1122de0f814e43d94f63d2f5b93f1551b1c5fa9e3f9154953e48d257f8bf31cb131428737495071fe769f4bc6fd7f2351b5c8b9fedf) (br 61 (k 8 15 0x27a2e3fd1721afc5349d7faeed7067214794f91a4e94ac721e8badc4150f334b523e975b9be2d4b133dae6398c4ad6e7f9114b62e2fc6f1e53e45c9f6f919679ae7316a2228fa4b5f256ff4ed175f8bf2dc8d2d58e464abcad9e6fa6f330ff52d6a628432324f0d55095258d9c2745d7e6394356c50cf5195bc8c2853b839365ac3f277672768c9dc9dd4c35a7c1f46b4faa6cf12d4ee4b1725a8b917a9cad7e2852319e1ae464fafc4fa5ea52b488a0ec52224bad5ae2fd3d4648cd0cab8be96aee10aa1c3d372b276a4c1d6e094a14c591a768bafcb72c488a2f3913b1dd115f96e58c558ea3) (br 57 (k 7 13 0x6f0ed171feb5cac6692e15a973491710a3c9232ba0897245aa58adc5f9222447f8aa7c8293e162b75fb7c46a0a9e9315f9259ba32cf18a3199e4fb5c9586b4fa463785ca4a8cafd2b1259d87d50c1d6e2a6bf4649b0a92b4b14fcdc9dc1d9e27c88b3daea3) (br 81 (k 8 16 0x15e622364b170c51f5171ad532f86eb19079da7cbfa4ac5a9e2feb64967aa1a3211e9f63c639b858c5c63465362328aa849c9058acb4214b182a4a8ca7349959492853b83b3c4c4c68bace22a7ecc57e4c67a21f25a189f26e322af4f58d7717e5f10a9ca2a9b958929fb3b1fa3ea860eb70f218895cb57555d11909194a505292fd446ba14b2b27707c09119c8a13244453ebf8ab1caba2226ebf05f9bdbe76bbad6a981a48550d3ebf2b450ac44b952b56789da7e5e54c8509d8f25e2d4a98798e46d7) (k 7 16 0xb70d6cf0666fbfc88c5c8b92c92a6f3b096cc427e86b5c643fe871f4ac8fa578312e50c99528bf735b90527dbe20a8cadcb12a59e33dae6309f35ccf31e865313b5ad7e2d69dafcc767a2e5348cabe87b3ca510a48ad69dafcb55bccc8798a24ab14659e5c84b1bc3309d6708592a7b175f98e2233124b435253d59cb3a2e9eafc5fc656f23))))))))
(br 131 (k 7 16 0x9d31d4318e318ee2fd67204774dc9d2aec73d8770f6c1aae3bc447617e7b444975b0f61ed5e4987b2dc2dded8f59c7731e22b9e2c245024793a6b0c72fcbe258adb1cb923d5e438548e47b247168b2725689d31e9aa290f55d395054992a6a53545988a126a85574a9828af2dcbf17e5bdcc5157e5ba4c5fe3dfb2b282a2a6a272c7205372e64a31c814c5372e60a11ac72049d4de233b) (br 140 (k 6 12 0x82a2aa109bb246f0f6832fe2a56a0aaf1364ae721f58d1b462a7563272aea6b6d8a9796851582d5d4911a13529ae95ab693b11) (br 155 (k 6 11 0x15b4ecad94d9d87756cc52b08297f2b578ee25739505421bed79d92992c54fd17eb59ae17e979be7b21ccfad88d9d85aa353711) (br 149 (k 7 19 0xd54bd45129ae873c0ade4a50a54c94312b9d5d3d4fd43b6a9a496aa18ec9554a12daa6a6b5727264b432d4eea24f52d24a5d1f49dc08a1554a99ab39bc96d58d2f0c4ae76daba9aaaab6a9ce6d217eaf24c64cee4220cbf32653152865b4959c89ad4541172a2d664a98a53170bf172df58d3ba8a8a37cc72fe7226cb92f258adca92fe1e90bf417e6bd0d4d262fd39898ac45f9aa67a250a54a2b05) (k 7 15 0xcf21ec716aaf5253d25e4a5214155345d9e1c54d9290545d25579114851710650c558e6fd0c26d8e772869e95e6fa3c55d7f82a2e11e63a8a4192a8988863c450f62a522dca2afa94c5cfd2531117294c564a1730545c62a531122a6f9fa8ba1f25a1892a9b1148444aa305a48fd505259eafc54cc74ed29888971cca9b7e0a31cd52a4b94a5112531592a7ad7))))))))))))
  · exact (br 129
(br 156
(br 151
(k 8 18 0xff3f94e9b5ad2b16a64c2c631ac64a5a4a89b5a92e7b22a588bfa74b1b3aa2508674751a53aac26caf53d1363917254b911655a9d49a29172ef0b52e6e42c4796699524bb8b2af7fb4c35695a967f2c4a769936b714e8b96e2bd5f5266e25cb744d497f8a12d453c8cd4d8d512472d63aed3325ab19494ea1658833a565f58d4e14e974c464c55362bc9ba8a9b3d94b51537599495144da97376984aae4a5a934545b7c5a4538e25cc8cd352d2d638c94b71662d2b1734b2aac95268a6ab0ca586adfca72aab9918aaae54944d925553d3565acf)
(br 142
(k 8 19 0x5151528a4da9253ab70f161b2aa26acb4c2c8c1429d1f62a3a90fb29aa5a945454d52d73e96ac4be9421aa9fa9ea4df491a848d516ce5a9672d549af9a69505ceb78f5c72a635676e5bd5c5958a981a28bdd6eca274ab31cbd16bbfb2a678f246a554d0b3ead3a276c6275a6255634535565c29156144eacb4528aa6a5782594c6b5a63dadcad875230a4b6b665d873a30b7d28ac92dd6b1745aa569218dc2d8549534b8a9ab0ad42d4d3b0b16a8c56634b22e2d6b71575462a9fb0ca8ab6cf8785ac3c87b3a5ec5592185b0acf4722ad7a9298a9b6b45e960cb653565b13)
(br 133
(br 144 (k 4 7 0x2b45f47522eaab52623fd66d32aac9) (br 165 (k 5 6 0x95355651feb28d39ba64556d6b2d24b4ab6a6acb5f) (br 158 (k 5 12 0x4fd4791abeb4aaa9ba5469937aa9d5652462ed56d515f7fa92c59aa9b8ea50916b5) (k 7 19 0x5846a85a9aa79beb5230a968ca5aa62aa9e61e45a74111aa5a8e426f65c2a624d0b2e2c6dc2887aa9841865496a59d54f210e4cd544d1f59db29d45596b8d0d5c2d442d53a2475f266aa22e9a1e48d34cea2fa4ce16a29504ae16fa3a97d285aa33d5f5aa5ab1))))
(br 127 (k 8 18 0xc2a54752d49ed140c299d55855149bcf551aca2e566be15facd54acd1448d3aa8df51b9b13a4a8264429e4554ed649552d795444a95b3daa83c88b4b2553d5e68a15fa5a429ea74958ae24a888d4a85a96e5654d56cf6d319255b3c69a364222b3789ddc6596e639592b355266a4d2ca59496d6435f6495515590a7b5f44c5596e63d2d6a5446491acb9b81ad2e59a9a8ac85594f4aca7aa59e51369d94558a3ae2b2abf1515ea5932accc5232dc8aa8a4aa5c8aacab36982cb4cb548d8e48cb567ac432e462ec2a5425db2e6ed5) (br 147 (k 0 0 0x0) (br 163 (k 7 18 0x186d361d2d1425a993154fccf41c4ca0e5146a59fcd96a8aa8ac0df5b912aa296b595c49ea2bd158858e14a5af34515fa2cf515c48a5e153d1d4aca7b45455861a361d51c296ac6a5b5959eee52c3296b592faa2ab3612beb3b12accf5ab23) (br 166 (k 6 15 0x592ef0ab116bc2d2c4dc95c29ab6716a6ae344dc9bd9cd5c2d445aa6ea29abc145498a8bb51626aa2ba92cf792ceb1b021aa9d4deb3553164696aaa9b56aa6f3d) (br 145 (k 8 19 0x26e6ad545dd8163515aaaaf7d5c4658aaac6c0a8b7d57ca2dc586515155571228a5aaaa9d5451a515ab4b2aa0b968ca756d37aaa1c9bafaca9e52d17d4397d3cd14b5186bb8b5488ce9515b3c8ab4ab553a0e22758e1877f5dec221e6f552d418e9b9e48daa96ac6b52d5028d54f24ab3b453a89be16a3592960eabede57158559a284adf5aa5642ecad42df45495a1ca5450b54b5c29456262a3565ab12aa9ba7eb9ad6c48b0d16be5558551458ad42b87ad5ac8c09423cad3452d6e33d) (k 7 14 0x14e5bb2c9ea26bb31ca596542b2aaa8976acb4aaa6ea10d559559a58b733d2635d3633d76b518612e619265bb1f4b3d830efa41eb34b358b6455361bcb7659212c5132cd76d316a3a89d6d5511c6aaa2955515156185554565d652144caec9)))))))))
(br 152
(br 145 (br 90 (k 5 9 0x9ea6e750ff459be1d50f3ca5aa913d3a977692aa9e9521657f87977590acde6faaaa5a4ea7ab9) (br 130 (k 7 16 0x33cd30b337cb74c92d548bb225425895b5b0b1286b62908d284adad9347f9521e4a946942589551348d3a8a12c4a92259a2a55aa716e2bed214ec722cd337cad2dcb14c8b16953d2c7457243aa7a5890b69163995490fac858b4d1295095bc95a112ab3fd5212a56abc56e2ed21fea9256b2cb1a6968894baaa554aac74fa0c2448fb793290f4752a2d2b1468b156ae4b18ea58caf5d95b37) (br 162 (k 7 17 0xb113797d453d10f3c8922c4c4cf6d232aa7bb2d8b469bb42a6cbea299067164469d4bb43f12890b7ab69dd593d57865ab74f734c4ec6c696aa4b8b2a08b89685122bd2d54f245a6962a258ae3695565e12b899eae461542b496334ccada69628569979699ede4878b23aa5636a28952d1972bfcac5caee5e264d6da59b99) (k 8 19 0x52d3d2b4cda8b32288f38911a56b2ab897b6925e9e8f2b92d23cd649e989257992a230a7b69566aa52d4d152c4d563a5f4a8d561e2a55a952d22244aa74bbd44a8ae2b4cbcb4cf559aa914aaa1e56e944bd4b5653a2eea9e351d448254ce66a9649e257da899426599566fa44a7a15953976c72a44c9529d2aeb4a964bd3da8a5ca5a7aa12965feb30faa9d45690f296751138d19bb51841d4bbac92fcca74a5afa669951fe9be265f51aaa1456afe2b50a13a7f97656a1596352c7aecad9b8ad13aa8d55373295722d8f2ab0f2aaa6a971d2b52b85)))) (br 127 (k 7 12 0x8999d8e65d1cad1336b83c8b3595a6aab50af5daaa569472b45595aa9abc2daa6bb658264b1a8aec57cad8e15aa9aecb56bc142a5423c91a5595b52cb55650b54c2d4a7476bcdc255626591e5e972216952f55e28e4797a672bc9e96289a0a42a5c54e2a5aa8aaacdc5aadd765245996a5b8af5942c5ad4c5ad1dae2c44ca935342c9e9624ecbd5ad3) (br 151 (k 6 10 0x474ad176b52925af1651e8a2bdb3a985ca05472dd8e12c5cadc6f6185598ea728f4944dbf05112a48c714e5c9874554e8e5dc59172a75bab2d30b71563dab25bb1d7651cea568ad51dbf37) (br 133 (k 8 18 0x11da5b4c69da4acb4b0f1ae56cdc15269972954eb6a1871a2752133455a551252d6b33521a8a7b5523ab58bea3ab58f246c3d3721e259ae56a9a8eb4d2b750ad5591a6988ec3d3734d2a451a6b494287a6e2964a8bbac8ab90a75b52b2892d6bea4351aa994335a6a58acad7858794b4865a2554b4848918551aaa14275370bdaa9e4b7a6e3c99437a34a1879d4566c22055924d4734d8e113474aca3c3cbb2b556176ab2b77352ea635ccb33c65aa49eb1c4295aaf5c8af29c87b1c5d95ed79bc146f94e5d8af29dae1ec816385ca6e56b5c9331d662acbb1bd9eb5) (k 8 15 0x54972a48b95256b4b0ab2bcbb156cb35ed6c7b06292ab31cb722cbb156cba38baafb515c4665525cd55496197d69d8b5844b2ac6f2dcc767c3c5268e499495b893bb94ba9b4c544caa48a48f29d2c56b2d149534b720706524be902c796f1db89372ac19e44976b755c74c3bb84756ec724c2feab5863adf35c16f1d63ac22ed72c333ed621e69ddcd72ec932eecf23467aa23a88f5d9aec3ac8cf28a49a6e559725d8b9698ab24d8e2e45d96aaf67ac414e56aad9615aab6f9ae0d3659be6ba56334b54d956575b8bb2ac412354967ddc2a549639555c8a5ae6c31da38af52d371ae57a4cd38ae7b1be4758e5d95aab15e569aec314724c814ba96b98bb474ad55b3ea705)))))
(br 144
(br 130 (k 8 16 0x53d695d42b592b4b13513134d0899bd644557226f652c78d2b6679d4254c9c0c57325dd4f4cea250d4b4bed24cd4b50cada8737acd54a6a6e9384ce64b92a493aa369aaed4544b564b02beaea54ad2ac9374546350a46a2551aaea40cf97d1d2b50d4b2b333aaa5b9d11230989a6aeab2ad2535699686bb72995a4c9a8e449ba662fb5b25ea9c542a4fa6697256acccf34289aa854eab2f49d7db494752d334deca50cadaef374ceb3792aa5694d5dd8b1a6ff53e5ea18b2a24af94fb2acd7d536565bc8929f519692f5de6f49) (k 8 15 0x614be9125d6b34952c44d75a8acaac977a4af22b375aacdca48d5aaa2b43137aa9ae5a993330b34566e969696556b3d08ba9c8aae5922cd159b8c92dd479685dd63a3aac578ab6394ec945c869bc57aeeb1adda622ad310a3aa2ac910a6acb5861aa9ba447510a3a96aa6a2ac914ead1a72b6f856cb496a34a396eb5155a494e5cb259f2f15a97a5635c9ea66cf5a85acacaaa925dccc5ccbd922eca92ccb532445592cb9b8ba8ea4a90dac99355d2f2b6ab3753d4d2961d4959bd244bd2eada2aa6d1c8a966a6cf5a6ff0156b35535485968d72ecdf0ad96a4e97b3d6a27a95a5a891ecb31b196d6da652d4750c67c9d8d5f52d31ba565493b2a750bb4499e851669690b8514359ad5930b))
(br 164
(br 142 (k 7 13 0x61cb528ecd151225566a830d94895c8ab56e8b0519a47972a2c3c8b97fc18b5616d66ab174b296a294b285aa52d6a0b5a748bdaad5858983e9666791b512c26aaa28982cb4b5a9634eee838a2a5aaaa0a5ab25476792da6cbc5346bcfc6ba260a41d774154d9795f4be972b16e3599b27) (k 8 18 0x28a4aa9a5ada4b2ad2a6a7f3716b8baa67fd2c66eeec996622d51ad85dda464a24cf9795b9586bdde6e19f65336adc5e7e234a2b02a7ac62ecad2d6d2acacc35d47b4a5c2b4bb59e1452c7ac2ad254d591c636de8ae458bb2b4d717691b18732459129d5e244ada8b3c56561b1a360d348ae363c0ade6d571de87d2a4952d6d299d346ba56a3cfe7b051be4495b4fe962aa5aaea87ac84eab2b569575356269e9a109da290a5ab24b72aa5d166d50852d593ad155bbd665e3269a29aa7ab32f4f68e5f46a9565ad64adb026ab5abeab34b29ac5ab32f1aaaccf6162a45499eb52148d0a7adad22b4d52356615ead354853248d31d9f51042d4a8e2a461ac87d0a93e9ed2fd08a91851a6a8c962d85514d5a8a2485a5e4bed2a3ab22448b15d9e51e7f3d82cb507))
(br 172
(br 134 (k 7 14 0x21cb12d32f09d636aacac8cb0aaebf99a589512c65a6257f334b19b869af2bb1be911be4e96e37d7ac9979ae33d0710e978f26696323a38a599a58cdc69cbd277fd1424595355552ee46514bb559a628a9d615934d1322ed1a4e99a116a8a34cda293fb28a8a35551232d6a8468f2dcad32334ceb3d) (br 150 (k 7 18 0xd52d44e96a25f4544d055958d274b55dae2415176ba1e45d4d16b23416c2651176a52f51eca544d0a9b6182aea7d0d52d64629f9182a161774552d4f97a8f9d02a54d2664648e2e9d246859aa896850e225170852d5a9649226b94787a74f25fd47b28b76a48b116bba756597d542754517705354b5918a9c8e8e6b867996d3ad69135e7e554d72d6d33d) (k 8 15 0x544b95e44fd79193514291a3a994a892229b3748d33bca54334b3bca6691e7445d12caaca48ef3611922bcbb1aa63aa4c93a8a92e4cd1281e5aa752e4cd1547233d23bc82997685234d554d13551aa33c8b2de0a9b923535a62f65aa7f2317bb18c399a7f551a6aa84491b5591a0a4dd525ada4153558296acf3a80f254a5545355572319a555653a8794ab4c6598669a346996629d870515548d9e48da654ad52248ccf2c76912322d1a48d9b45594aa95267899164a9919d4d51521176948c5f3557305172b55d85a973054fc9729a9fb4cb4a9a9fcddaf3d)))
(br 180 (k 8 16 0x14f4feef231629fa4e1a636cad3fbbd1d4d57e0b454dc313551af4d9b94750cc4a9b4595c5491abe16344d452b527d0ac68e2bf056190557d75859174155f5af125af5a48cd73fc4ac14b5a6cf4c29456155544905514ad2d5629ecb46455556e7e255919782ec75554c935dfe51d5591cdcaa96e2ad8e67869a2444b34b12f4b95d89bd54ea44cb92f5932f2cab5abea6a8f2b8a92f59d1321ec2c144bf222660b45674a2d8458d3797d565a4b54533513869453fd1362d4f29f893176b1554151a569451f5737112abad367b51) (br 184 (k 7 12 0x27f4b5554522658cb455a2a6acf482a3aaa9554147120acb44e7b790554653c89305a2913187c796f652c58d968958b76b9e4496267ab9085a7482d965ac90a756eaa89853a96add571213d8aa3aa2a857d27aa5ab7550fa42c16f214b5152faac74aaa272d1ab3d5c829d1397a8a95c5482a8aaacb59351) (br 188 (k 8 16 0x12345c5566e95c146682c50a51d4d4a9a6669e429a952e5652c4d3334f231172a6e060b4528b0d0799192328f3f45565535a64dcb1a8b2328a8aa9a2cb4d4228e7948cb95a8a3ac695945aa9e58182cf45be9a2ab27a2a6608982993456b53359e471d14d51e6e33d4d97967998b1a1f535345d8a6a8b3752d0564989aacbc2c737b3a9aa592fa2a1f234fc5565f2b8a86f9766199f053242dd475ae0a649335aeab2f0a7266b9978b7aaf2fa2a8f2322ea391359e1e64aaa59cd391cfc5092f6992faa9932b8e92313aa2b4c6aa8b912d75517656c14509aa82d341a795aaae67a42d475361b51) (br 158 (k 7 13 0xd522e99d151349c50e04491234572a828cfb298911b670745f16a46a2c62274b52489fa2b2b0924596ed73cae48a89fb0f23c4aa4414a15db1a2349734dae516565ad4f606aa1429d2b4921051d5328d334b235d2b554d229ad74acf235c6aa34afa9ec4ad7554b57351) (br 196 (k 8 19 0x6d3346526a6495175d0d5429d0a669374fd2faa89a4abb2892bea693f8bd8434d0f514cd3285cb5aa6afb4b2252a254c98294b5d50f415456a897ae4d52648299aa2a26aa414d5557524bd33ce9651513354d99d55055154749ec2c2c74a8a8e93a5e324b95868a5869b8106517f649ae87e149512f44d055f592baed42cac997a47a92caa5a5e7fd566ea68c95568e0c99baab2f33505a28d72e50f325855567e4bca2d56565554b51d1d5348bd152b4cc95a6e87aa6c24acaaafa82d84c9c0c5433646aa833722a3aab515d68a85a5f0d) (br 162 (k 7 11 0x21f1d55447723b51675963abee74979632d6150d1632450a669aa30cd731c854a92faac14c289bb0aaacbf22195552b60ac923a968d0c8c44a2ab293f8bc157225696c750d4dcb2d2c34aca6195a3ac159361) (k 8 18 0x59ccd52c4ce96c910ba596e918a5c75235d5720d58eae55389962475a123b13cc96523a44c4d932d0b71436a54f6c581246cac905b872355cee4892c42c6869fe665b052caca87d23585829aaceaaa29c226aacea55138e90b4bc31f0a5690b0510b6513797a975525e5bca3afb4b14f2faa8bed2f2a5556131e0b1d64897d946665ea5d5419f13969a697a96ce94b4beaaba887a47b925f554a8ab26caf2edab1d5cd450d08ed2d75255055c905337322ecbf99f5543409d3eb6b95664f2d68656a4abb2943cea1a48efa52d754bd99aaae49bb6a97aca274ca4bd4b416aa4bd13ce9132cabea74bdc2b26a315105214d596882e15921266525ea5a75b52f62a869234dd2d43452d138e9b512d449f4b2ad60a86b26c34d))))))))))))
(br 131
(br 105
(br 83
(br 133 (k 6 13 0x52d49585231212fd5952d8e2fccdb087362cc355973390bf8eab22c8ce2e55b310c72e4ab9cc9458d8ea5cbc97a4b0d) (k 8 19 0x1054848ed2d6350c87a561166332c84a629ca872bbb8cd41583c792ba384997ca5a1b4f1f943196a589ca5ade99a9e348fcb4ae3472585f1cc95a4cae10f82a732b2c62fa9f4b21acb37c8c5dd4f296e1b0ec9ac6a7aee9391d7c5be3a87a8ec1aee9aa661976f43e46b704355ebb8be6f95825a9e2f9be964596f2f08d24a43545b1d942dc939ca7f1d4bc963255948cb724e9e18e6b14c9319cbe474b13998b5dc4a97e66d8ca597e8299a4e9cc31a4625926af9592b4fc4acbe118e74b4cd9717116ada5652d215655b11a19d2b2b5625c5358ec8ca1a4747c5849adf2b50c334b5589358ec8ce64ac0f9bed5adf2325eadb6e5bc9395a665f08eeeab0c751e6a97a7e4b86b91a6621a5cafc536630511e86b349d0a29ac430d65f0d68f2e663b786323ec72f4865625f234ad56c3))
(br 78 (k 8 19 0xb91965ccd49aa8b0d4c41c4991e55922e7286a2a988ff42d170b91d4c50d1288ece50d45531208cb31cb92b4b3278b332cb92ed2c476b65c89598e1dd6c712e6724d539aca625151d4e53352e932f07313f02172b516aa1e167267d854b87955585654752d6962e4ad97265b252b1d62b21167484c2b3a3ca632f9c897ce51dccb122166195f39485312b6b252c77a491d0973d9be2eb5cad43d72102d743c9144a543f9be2563a2bd4715ec387899254ea07251284b92655ab1) (br 88 (br 135 (k 5 9 0x4d51d2faac67d56c7156378f6af2fc5f8ae2f85f558de57b0c429324584546d2ab7) (br 86 (k 7 15 0xee8ba4cab2cc21526458b34c92ab71163da3612c7b52d1b0591b0b82f9feab46c7bad8ab12d1b1184598b67d565f46c5ea1845484ab494429c4953588b50c6b1ec7faac8e495669722e8589292d5611aab25d72df) (br 142 (k 5 10 0x95a5e92c25614c49914b5594b4bd8f390fa11a92d44314e4616452a2560ab9) (k 7 19 0x15e4c92eff31cb907fd2e628b94b91a1697a369aa862acc76ad6f32d574bd471797fa9f4b5cd3316a4ac2d439c8c72e457926ff17e57d1ec60e2e3b6a6592b3950eaa670c72ccbf398ab24d5e2bc932f83f8be5ba4caf264a118e848bf17d915ca362bc6f63d5695258932bc992ccac42477428fa3f91a494714c8aca13252aa7117cadce52e0f4614e52a75)))) (br 68 (k 7 14 0x97b241cd6e4792e6691a6498e07d235ae87ae57e990b732e0a2e65e5f8975e8934bc90c2d2a4ad0f66abc4792e235266498e24abf2b695cbd6e57a846b8cb5095e4cacc489356484bb5cc92457a4161e12e5797a5bb5c4b8e6a1a450f4a8d743d1aab) (br 73 (k 8 18 0xa8ad28aae5494244c9562dcc95696a5c89e2e91d494b4a7284984859bf511d5151c52b4b15a4c98e5588d214992bc753c8c72f48d30cb716e56d44754ad640eb692354221425543694c89923572236952e491578af2e4955aafc99a8e52c579c84a8eb3931b254c52b858abd4d4346e6a2e50b32e2f210144951a4813088f25c7235d2126ae44bb249121647b0d5a5f83d9868eab4992556e0fa3c8bab924485a548d3fd5624a23d72ad2556a30ca99872b1ec92b230b2ad5f05) (k 8 16 0xd264a8450a4a59a645794234932952d44c8b532cc730c55a3cbf22c92996b3a885f1c4cbbc84a8d44b12a7754d791c8d720485264a130cc72fcaf1328b13245a549a12a50abcad2d4bf08f9ca569facc8b3a84798eab11e6197a458ea5a9729530c2c2850fa99538d8959584c92b77828a9aab35166aa916c5ccd314e45667299d2dfe4aca5aeb535de3a20aa5a3ab7a38434a14589ea998e59d2c0a2af5bcae5e2b4b92d4c72fcb305ca556e638b9579672b8b847accc72fc48abc950cd1ed5e4597e998588ea178b19a8a9be5bddc59c8b31e96ad8aace5675250d4953185a36ff0973ff464adbe379cc285325e96a237153351e48abd567f))))))
(br 97 (k 8 16 0x3354e58c3c2a56249a2c48d4e49a5cb4a72649238592343482b54815390d2ad62af10eaf83cd656751d1d2c61e29c4b916872c6469d0a7284ea4bccd8e8cd1172f9588b55d394ed2e1aa49e3ab1ced5348d1b11baf9492394591cac4ed2653a164ba7e0a0972327d561423d91a4ed2e1ec6b55ac44d4819dac64ecab9196395a9c22d63aca3695ace8e967918952ad629d87935425252168bc842198748d0b2d98748f26b1cbd0564b1c82a365594354d6346d474251d4ee1e1165594f0f9191d2ac2c6768da3a2a4a791c3c8dc158e4150f11582a1f1b4887947465a168d8b637c142a60b232ad5e2bc26b593cace5890f0f4eb3c64a1e498a12ad0f6392e4bc2ad39424871e6b28ec3d3ad7) (br 101 (br 135 (k 6 10 0x21b3b51ccf46d2b1562c58e17e8b9a9358694f52d474d6ce2c49aa249d95c8c33e768d93b57e5673127b599e27ea4d654b1beb1336761566adac9f1526fb3d3b82a4733) (br 145 (k 7 16 0x1fe5ca1aa927452d3a669394d6de9709d4b99b332ded59454e557c98cd4e4b64592b4ed39b1848b260ce7b33d52b799a4bd4c4f45c8b2ce66af2129c8612250215f532cd2b558892c5355c9334ad358695529627d14954d446ac53adf2760aabfd63a5aae5568b314350995a6a2a5098e852ee2b3cc449a164e8fc8125e72c7) (k 8 17 0xdf2b5390de63a7c9da4e43893c19092a4b9a9c74a9d1cff14b25d1ba98a5a6b531fe9ada51b39953af8a5a168db1d2625caf27d3599afca992659a6658d33b3933438934cd7e46c970938ea2e99b7e9625cb3afb244ac95a8e92a76af37cdecd8b62a4c737e965f84f99e5faa4ab156c737c5f956af1be578cc44a5ea621c5595aaf25c458fe5f98e439be57d8c5792eb1e0ce64c45693e64cec64c6d0b24e8d98e57cad6624a9dc6c23c9cab0b72e48e27d1d4ae965f956c70ab54a5c58e7685b7d2645cbf2acbad2ca5a2c57a5c8d956cd37e6705))) (br 89 (k 8 16 0x4cc22e670546cc948c8da469d19291abc8ea722bd92474c9558a4c143eb2493d2c4151a3694b5a93ab99585aa6a979628299aa712f469929c95e66c9458a0ab9918c98db1c82a4664895c149748cab0cd494b9919573916ac963bfc3258e216a5a86c746d33a48ab46d0b236c79291b1c59ebf099284b52e58e489524e9052fd5e19e8a913050c99da0a5bd2e36274ad16a5793a71105a49345596a4eae6564948bd2e66d70ab8297ea591d4e455a97251052d6e286a9cb99185cc8d67484bf52e56df) (br 85 (k 8 15 0x9314b54ce61538292d4b19cc949839a9c87a55a352686c70a5a4d8e87916488933555e5a8c943d3ad72869daa664a1e54e96df10f0c69122c9d0d582a1eaf67943192936389dd4ca5d0c9d6bc6c1528ab3e0a35d5337e57331be5f99e639394750d4168626295c15473254b2968dd0cc633cff1027fa86c71274ed834fd4382b7ce62f4912bcb5324c73fc6395e5e992d71ae6492250d3957afd270b29643d4b459b3ab8c9245395794b4d43184e98e6b7b155a5a0a4766a8b434515354c6b22be0a66a975319160c8b5894708c6f12a9896aa8a1e972b6f811a8b334e622ccd2588924c6b354cd57b7d7e5b8af2dc977f9354944981cd2ab124c39a9ccf2b2129d95e29c964945f2bccf1d2963389619e53d449cc24e61cf3e29c779d8b757c3c92a0a5fb258f23) (k 7 13 0x298e6c71be1cd8f0514998a7ea1963131b1a4eb9d2d43414c6bf0df52d7e7f92b50c95ce58f231212734b2570528490a0ac920b236394b284c94f8471bd233255e3548b4345389f29c96d994bcf8a71b91b4fe4e57b1d7e246b528427d8e93a3648afc4c5475fa46af7f82e4c9579be5692250c1450939579226fafdae93))))))
(br 111
(br 89
(br 145 (br 149 (k 5 12 0x334aec7a5e2a4d51cf4e55a9c5799c19d569ea961f99a97b1c9ea9666c5c5cadc8b96ebf) (k 8 19 0x571144e9ec549328d4bc68533ac9324bd135128a92c24449328a899a8a122442b9e4979aaaf4cc244af448579e6d2291123912457aa482a6a8aa2298a642be8a92c24ea4bc9729d090cb4ee6e54cd58b94e0f299124a963925849d49624533104af0ea6aa64b2265092d64593365a967533d5457a66335139da96b594513d46a6657c94b5b8899514a2a4a5adc70a494b5456f66dcaf265712ae7e2c4cd5652f44e6b392665783d8ef2f9bb0e22677ab896a7a88a726d17e47a645fcccaf8b88d2fca12d58e13257dc50d53aec414cda991346a5e44d05097274ae494db0958ab488ac2549455c9454be12645150ab31d4e5ca4b2f18eabd2d13153052fee24b54d24b5117e89de5114e67e26489ac254ae4a1a8b394c66b1d)) (br 103 (k 6 11 0xad47423aa92b49ba46263553799c142ecad29c9d2451d4be2624c912753799ad4474912b49b99a76ab) (br 91 (k 6 13 0x6ac148ea2f3715b2d1054b97e9bc4c4b6675322e9689753511416274b1aa9ba673b042522ab25c8b2e4fe4c891335122e56253b4c29da69697f2b) (br 85 (k 6 15 0x4e9126bd4c5665e8ea234b08edae4e539aec18d72b89729cd715c7ec790dbb97797ccc569aea59774dd672b4d769cec4163a13b0956922cb26ab5853b4cbf52e5e34e772b) (br 73 (k 6 12 0x2fc974dc4766e5f92f3320a8ed2d4326e4153726e66a1846b7ec4aa658a3b13a585fa6f135dc5ca5a0acb1765786ab5d1d24e8ba6e37aec8e976568f2cb4ce0a297332ed6b3b) (br 139 (k 8 18 0x2eccb4ad4b2969b9366597695dac275a650845234b18288d5acec5155b9b97e1bc82e1cbf1494f553b5977378985aa0a5fc4e962d6762a6bb44c8289d3c9633b0de40a225e9434b698d3415962d4bf959ec0b67f19c772fe2620b3b52da665a5625a4b96a5f8b182c4d430b927676a189d43696d317f2b32cde330bf4166a1acbf4ae2234ca12d5054082d4979697e26e6e82c4c2ab779dae62ed4ba1b4ccb17f2b378fc2a497245122344547b829bd4b266a5cb437b4cbf5d86f07937b4c974e92c5a89d225a64b89d244972b49d9a665ddc274de2ea221bd11bbef42453baf13a4b95b696151a2b44ba7532276a5ccd134adaa4acd317e82cd55917eac8e45d5898c9b8912fe26132449134e8ad58b4c3560b339d93b4cc9ba5b39474ad6583fb4cbf4b65657) (k 7 15 0x9998f4b1768ecdc1af594d74e2b8df0528a9baced313b1ae4ba766f2775b69a86222ac9769dcdd0509b9ed772d1054b4f69d98e261a6c39425fa9633ace6f95a672f0bb22d5b899379d9374153306b96c6f828b54866e20ad759c90cdda73b3dddc378c7a59154866e1aa63a1a4ee6eb4a0b1352d2b4ce5f6b0d74766e19d5759da6a5a6663a561768ecdc9ba26a5b5d6731e7753)))))))
(br 101
(br 103 (k 7 15 0x4744b55a5494e266a1cdd5e970bb12e5d90ead2c4a746c8c2748143a26908d6485131ad5253889a7572578c1aae97274a726caf21d2156b245392e459770f12a24ca72bc39a5d5a11aad2bc8f5d8a99948f5488f58c1426c89549224e8891cc55544af19d0f246914a8a91e49d43c914695aab) (br 157 (k 7 13 0x2bca72ee1f8a7bdcdcc712e9395313e6e63a4c6992613e6e570c73da2a87a6263097499bc648a92747b24d2e325058a95532533ad8d39fc5c698de34d4387c2c1fcaf17d154fe4e122894c5151ed4e0977b54d2b2b4ae2ee9bd4d7b0ed3f43d2e43d2b63aacbba8e2ad47638975dca731e7e23aa731e6a31c6f51e562b4bd2e47b2c4c71528f2ecaf8b84b8f71758e6f23) (br 133 (k 7 15 0x24d430ea4c47baab4c42a7a1ed3daab249885eafd2144cca193855550a4c64b2d112a7a9a9e91354cd398a870526296a5614f314e52b6995bd18a4cc726c1a870f262272a9a568e99cad43c916952a3a8ababd1daa89eb1cb7a12abd4d0d92898a7b5313d8f31e0b23) (br 139 (k 7 15 0x286b5a26a9a5a9594b4cd2bada24698de6397e4795e2fd0e475393dcfc2357744d5a5e9621b44b4cd766397e266a1438439b458e2d1e27447ac46f1ed5f230913255e5e9425491d324c72bca92b53a073194da434b2ad31cbf274a949a5c4e545aa8a292e5ed0d339b9532c64648f16828bd27592177235ad5b17264d0ca1ad73927282cceee4e63b15) (br 145 (k 8 19 0x5dd5751ca287b479554553a5ca2c1622bd154e43ac25593c4c52d4f74e43a8ec7126558932aeee2aca12fcad25a98a7aa1ddcbfe9d0e28699a4a98a1dbf287772625695eae54455927639b869d525cc7450aed8e55d154451da3d4c588f6468dad0b36273615bd8bbb9394c63a4f53128f43a9a678f1772ef4755cc61628aa229ed1561459474e4592ed1d638569765893a6d15a57192569238b13a58abca2a2298c76a78516255622998b9325398a925456262977158d6b8ecfc21c9722cc754cae4155e998a8a8b394c63b3514b18d8f4fcc73d94549535454d227aa597f45555254683355a5f95654a4c89a749baeea70d1094c46d1931d4395731ec61931da786729c8ed1d5f2b) (k 7 15 0x56d31456ce1daf69fccd2b13f4563aaca6b4305fc9cc70cf3749833a6a2faae63a4f4e25cc7c793725cbf0978ea0aabbb8c92b464882a5d1d56a4cae20a9ad3531454c6324910ae5f92e63a4cf625c52e3a88a0aab43d4c458972bc9624cce2387322cae41535a1943318de54d830a749d8cd3262631be969586315322e0a31d0c2fea6a5cad0f47))))))
(br 105
(br 75 (k 8 17 0x274b124cc598b9185f94e934be8611d9fa86a7c8d2f89a2c23b3f4be460e6a7c8c918c697c4d166b0d64582e4bf4749717c58f61186e6b83d97e58c5cb789a9f4b08b1de46a988b4fd535ba5e54c9115ec935cf75b2ee9b947b8a7e2c5269784b14c938b89d24caf2e4b13d8409263997c7b22d6f3b09d1dd622055b5784e92ab9284bf2c4f69b0a71a5621f5152249d6496e888b12748935c8f5e89d334b157822d5a3e9125f076319ac64a9d26ab) (br 68 (k 7 19 0x559726515658973151565b97e58a270508aa26b91cd374c8b73254247936538911e4c9498959cc96a2a538f2b958a141327323d0d429d40eeb725ebb22d424790b499724bc97c95454555658af4579365396e5e962cd11e49936539568d0932bca73990f2bc9b5c90221682b5c9155a5422c7f0b98a90a9b29c6b978c94545d9e915214f28992a9d) (br 138 (k 7 18 0x2467b6246697a4ed94b14bd1d2fa328795aaaa09121498ab4a936478645e9424e8a42b88226d2f99a3a490ab29c9d3cde45a90a24d7a589642b853926751363da266726ebfa264b25e3db5cf3690952f4b1436d2c49a407a55a55625a95e5d9364794e2c53ab908b1c49b29e5e89a0a90b24498ca428fa2dcea14e855d93a1dd173d843ed3315954d484da99) (br 145 (k 8 16 0x7723cbf0948e85fa8a4c49a5f3d0a12555b2fc77499342f8ee5f95c254ad1dd265f9842dd26c3a8e24e2e6b11a45932478bf23c77499d44991a4a93256e6e0f639a548d2ecaf5c956b108f176b954d87434ee338a5a3c532fe8f0b0d68b9324bc955791e458b152c95499569d08998c93c7a1a3b94b9f92f9593744c9da169595c56896338ea6492287a1a95e2c4e50913ab9b8a7e4be571d2f6c7a1a9fccc49abcbe4fd2b23a42d1d9fa1a9597c6aa7) (br 152 (k 7 14 0x42c6baac35e16932dc4a90aa29592e4952f4c22ad629e93a6d0938582ca4c81a9a762e5569796e1346125eb14f49d3689c8585735ca7559494e526254a75b8d45f8fe4d8bb5591d17f0b13c6368c774996e12a4d9853d274da4312f5dd53558cd2f4b185953498935b97c0b93baecb12dd3759e76a98bb2765e35c6759e167b) (k 8 18 0x26439b289a3093a6504a309628523a9515e58c1444cb759d379d94b979894149b26f73a992155d0d54d6785897a76d759c4cd0fa989eb3cdc1d926a9916b72765b9dc9da9aa59219ca5ec3aaeb3c2eb62733b44c97a730b2765596e13ad755d672de5e2fd5761d6785d6ed27b0931bc5cade76a9858a9d6715e7785899a4c6b52c2c5269b2de2e23aa2d9485494955e53d23ab112547526752742c526479165f9570b368b2a7a9312a611d4b9274b10b79daa6266932dc6b16f4b8b8a759c7745e165f1a89da86ada969317e55c2ca72183251d66ea6a5ab62745723cd79da8e9307751d26479165fc2cab2dca213352e2e2bcb79da4c8eac41ad5e479165f88e8b956b3c2cf73f))))))
(br 93
(br 145 (k 8 17 0x4dca7a2a9a969714b64b094c55911a5ab2453a22b925a45ab2b4858d1612a912b4387120a871cccf8b96e32497aaca12a7052f8c924cab28445c151e1ad2f08546a1d134154e1eca724c4399c544b142cb4a92448b07a4292645a257e992a69592b256447334545450ae295ce4ce27267188912dcb1284ad2a8ab264ad4348acad16262896d45597292ab26aac495cf539968872c52f454651d4d54e9b429e5e9e9563792f509250473729cd58289124c0f644a64a95c8e218e6e53a157eaf16152d7292a6e5352f8985ca4b2f2124ce442d5455cd2d13416e2545395849cc4d919a82c4bf43a8e63ae4545094c65e53db358e9639a9e571d0b9b885c9564edc7462a2adddd972dd37bd9114f54b4be1a29f7765f1e16f5ba995b0b91c4f65b9ae2f33) (br 137 (k 7 15 0x4dd6722c55cbd98905445128a96e3d90f5310f3b9ae0ff779b9514248b5b9372dcde18f3749cecc78eeab9ae4589bb249bad4bf2b6a6cb5053d831d0d509925acdc6f5b837c152d43cbc82840cb4a12d4a9c169a2d4a9c16630b17ea58c9415120f75bbba6f1705a9dc6745c874e8429ec43a751a4888d455625696e4c8b52347749936cf) (k 8 17 0x115b1ad42c66e35a843da6a4dd49496c70532490921648c735c7b45e0b5316aaca421357f52454f3e1989e5f4960a64a4c416a635c3c649315fae61ad2529c3396e438894554eab156472c657ebc53a4aad8ef7322ebf828cf0bfa9a1b4d4744862a67c5e6e2228a9553133d3b2a667a6b2d2761f330bd246a64c5266793b4bd1756c55936cf99d2c97a2e6788b99287a248b9564de429cc54cf9dd0c97a9658a1e4b54d4c51543cc628e8bafd0f3993545e6623aa4d3487c56872b1724b5050ea2c58942a0b6907131dcca4972a6d4c5321e7324d2544882d4c82d34be2a649d34f649429d7e50a0b6310e1ee0aa59255fd4ca497e9398855d8c438ee4793629d4c37ae6a5a1e55d0d9f0b)))
(br 137 (k 8 17 0x31cad20a5fa4644a9c6aa1a3550d85891a0a96a964ba050d3543f92a9dcdd6e4e83da962d8d64aad44dd6a86a9c29d0d2d8d6ad12eb7679234b53720a9685391a6f1d20b7f246a5a0b7126f630b542d4ec9638a713b9badcc76b85ed4b9b9aa869ec509325894e5b21a8b18e5396a58a1b0b5fa4c2928a933696488badea998e86d2c735f91118f2f16e56d4c5ba4c275928eced17192cf9b84e93242a4a5ab24ad4765a3548ecdcc7204c92b60a19f3529eadaaf775650526a82d4c6796e63cee1e9b) (br 145 (br 85 (br 83 (k 7 14 0x2ee6712cad32419c912b4e658c962f8731165fbb90f244ad9d90e5713ac79894bd774598e58c85ab4913267e56492afaa2a2b71bd8b53544ef0e5bb4ea395e56454d586e2c2e7464176e6396b086876cd631cd3b9593121298a725cdc6f631f0a29751213715e5114e67e4bcbf3366b1d18e324f22b52e4892f1cd3a992768692f5dd37bdb1e4467f33) (br 53 (k 6 11 0x972dc6723a42cb14768e4957f09c8e99248a1eee2c4a5ad71d4b91d1ed6f3f24a2a4994a8732b87352d632393c9993b21e86ddc86d1ef65b98c10caf1cd0e238b93396f2b) (k 8 18 0x96aba6e4395a33ac49db3c4dcce6495a932766384e8e96e4395e21cb713cc726e5a54b43d3711d4c08d4b49a16449633f22a6ac37164cd7f54c4bea7474dc4e9633f26e270c69fadc60e7e2199cc7b989792e43a2c4f2a6648e6c7ad839b1c67162872de565f126354952f411a74cf2c44b84e5b98e63192932f8ec58a162199e2444b3249d12e63a8e08d5a9592b258ceb133cbe4708755ca5a5e4a4a93b9b8d55cc28e2c424afbd887bb16f5b52c25d7a6498e9d42c42d0545457cacce19c4b8e836c24491a55ab126e22d8e5bb3c12e3a879922f5228912ebb84e5ba6f3b2f94c338c74dc962a61e43c913248712caf44a1612c2b90e9132526bf))) (k 6 12 0x2c4c718e930c743526bf33c44926a716a5f8be22d4e6794c6396c5f98e6788b53a1a9598c578ce19d263b8934ad4e679ac5399e730a74995e5dd9719c8731d7e7b)) (k 8 19 0x12f095aae6253848aad120d64795eab1dd9e29a6795eab3dc2c205890fe9a98ab68a8325123391e58aac324b145b5e878ee43b3cbf29a5786baae626798c13ad719c875595e7b85d4c8e92d14cd7a9a768785399f0f1bc1bc8160e5ab4863dce0a147b39ad2b35e1e19f0fa9aae16730a5c769a3250f8aa7e17e638a9b5cb491cc721c8f558a6358ab3190f39a246391239cfc5793b2bd56cf85d0c454b11fea658d3b43ce64553fa18b52c43d922bf33c41553a68ab23a87cb5394bd9e29c87cad535ce626305d1be0a1ed6a59d494ad53879cc1d55b2974d44a7e3250518ea9c3cab67d0e169b0aba98ab284bf1499fab6b4c1442b24da2d2bf10b2d1630520a42b25124ed394f49cd345faa73f3d90520aa5aac4e6b692a9253afc29cf6b598a4c88a6b33)))))))
(br 127
(br 105
(br 152
(br 156 (k 6 11 0x15f55d255f55556caa95b92b1b59534ad899a5afa52d3daf945b4dc426ebc966b12764661e762655fa5d9caaa4a4ce8b49) (br 86 (k 6 13 0x829849d10b3086dbca7a4e86d1456246902b92aa82b32524923917130af213530de6d21c84294369589a4414a15889a9eaf23496452c9a12569588959e8899953a99) (k 8 19 0x454bf9216588aa6a6f4b44d0b2deb9ad2a58995a62a45aea859595a5494993a52ca8c2d3b4ceaa59d355249da669ad57525a54b2aebbd573632c595dc255128593b7fc68aba8a85132bad2c4cc54975268e22769266a5d6499526e29f0c6478b113d3e23c9b2269f1f4b55f95e2276727d4d16d0bc394944ccfd9eee27caf61d5729689a9a52e1667a3849a349d2f4854b8672a68f226cb2ceaca92a9a4299d544b95e47dfe6e21442a648b10ab12f4b55baec26a892157a5c90b4c8b92fcb74a8b3214bb2f424d32b94e89d5a85ca4a99d44615a44493a30d251ad7)))
(br 145
(k 8 17 0x7d234a2a444d576b927aa2a16c925ea7a86a68af932bb1e44eb255512363a28aacd5995ed1799a975918f6167aa6ace2b3455361a4ce6a8ade4649724cc3cd154bacdc44f5055868aa6a6a4d6ae2ee2b692d222692a5c9ed9c4bc5c89996b716e5f92f375d8c6ae35924a9eae38912ec4a1b794889da7b1551489a7ab3c950564d445466ea7a7697a8620a5faecb108d5da268a5169b0927aa69778a92f254cba290b928da8afc495a63ac49d16eafaeece176499ec8d0954b95a164bb2b712b8ac62e2267b36a6389d4b89756ac4aacbe6b39)
(br 138
(br 156 (k 5 10 0x13d5552f29ab2a8e57d624f82caaa9997d2ca5a4aaacec5e54d4f54b4c94d2ba669bc4ca5a6b43) (k 8 19 0x1555349eaa282aaa35cf389085274b55d8b51269d6bae4a9a2e2d54d4f45a9d46d2749990b24aaa7a25e9baed6335cc9556a37913dbc92f4f52564dc49da8e6457954e6a52e7a4f6aa09d5d9aea3a85554145c53e2f5aea39e4828f2190bb4e96a2927a4093a588ea5eaaa27d473c92444ccd5090a5556a55562692c644efeb8a8eaaab69921a9eaaaa3ae49da2ea3a8aa19139b89d9eb26a36928a8da864bccd9da6690a9a224591e4992e66a13ac913a66e267b112669e83f8bd44a7c5e96ad717abbbc91754c4f962a989f3ccd53db48bb35d7361))
(br 89
(k 8 14 0x15ab11ae9d1fc894240a2b150d5a5a8b12e53a0e682b5d8759cada173731c9f8126ab486b2fe928493d50d354ec6f45ce623682b5d671ae64b1c9f6f1170fe40a36b723d3e2ac4fa250b488ab42cb156b344f95e4797e1bc8d2f437a65ae27a9bd4d63326bf9973b4ce2ebb1ae56ab627d564d8d62449f35d120fa9908d204cd1f93e712a657a3d762ec9f0ea7123c44d324fab53a2124cab4568f3712125c932bb27ca1212aaa6abd58a5c97a4224a5ca6562af955536664dd3315b58e92a6ac2accd4b54962616b134f4b1a18ab98f552af494de1739)
(br 166
(br 54 (k 5 9 0x86a9288a426529286a153d12154d324d95e4291b051722dcb96b92295) (br 68 (k 6 13 0xaab0a9dc844d8cb5597e5c9324699b052a6aca9290a5488a1489b4ac290b0d51415caf26533267795253e54569445212e54934885274953d840a0a9fd695b46e5e2e563555215a6a735) (k 8 16 0x12a469fc6ba4c6490a579729d1ae4ea6e284b55baec5c85e98489973510e53d5d8b92bc5caecc94e85c8e27d2f48d2748549a5c274caa291a46d735a88d8284991a4e99a65515054b82c2ed6a21b5155461428852d53a4a8852549ea06722f4a8a1442a4d3d1929d2552e1927a3d87226cbb268ae308bb1ec9535a16a189511e514852d4953dd642550d3a2715327d764988f4e9671dc9d27c9eac6bb26aa4a7a4eb5ca4a6b3916a42a8a82b24f6352aa6483f9ca162b8c2358b92bd3a35cb75d8a993ebb13e64a745f8e23ba4d2e430c21ca7a4a9264e8c6aec5a93ad710ac927b393d94411a7f25d22649ae4f8d62ac9727c914e8852742293a32a8a42a0a975da165f)))
(br 173
(br 68 (k 6 10 0xaf31c50afcb105e40a6eb716f6316e2155e55a4490aa242a4aa2a0ac913b18d5324d2e0ec6598c8b5baec25497c164209ea9aed6f25e6ad7) (br 54 (k 5 8 0x14526697d24a4a1ac2aa24ce0a4ac846b976484714dd2f25) (br 47 (k 6 9 0x12ab71dcc709d558fe3a96e49b5c24dae3791e5baec27454d5aa88eab1bf98f2c44f22d535d8a12747f24dae97) (br 40 (k 5 8 0x25e9da6ebb24ac935cafa969bce42750b6497658c9d6b9354971a61561525254d6727b) (br 33 (k 5 9 0xab2dc55a74c7aa6bb24c179ae2b4d7498cb31cab266b52bd3a35e165ec3754d672dd767b) (k 8 17 0x63d539b95c2792615cbf458c6a9b5c5892ab709d3090a57d379c9dc2dd393a87a2adae27592c70eebd8c755d872777328b4bcf8aaddc4e90ad755ea213c7722d5331d369b85dd456515c5b8bd5d984931924aa744ca129c8b2b1c28ad2e4ab31cb70630ef1e325164dea6bb0e2bca6e278ae931095689b5dac7421c4a396eabaed3709b5da6f3908f26e8e5baae9bab442a8a82b241ec8d0cd3ad7b4a5c327372b8ee3258e5b889a75ae5d8d7276c7876a9aec358ae9317a14c774dd5ab109ad647d24e423ca2658a752e0b0d72b4fe4993a588b75d846b24912b54735c3187ba9aec5690a932263c92a9d15aa989bab4ee63ac52e192ae3fa6e5bcbf5b98e6b976565432fca9aec50d3ad74b89c2ec9318ef63b8d7c79475dcb74dea66388593a631627704f179ae5d9574de722eec77b16f67192c7266cdd4cf635))))))
(br 180 (br 61 (k 6 11 0x2ec731845897264a6e852344f8d75da74276a1cd53d4e57254d43a49534e66e22e4593ebb1fcb189a5cb5) (br 54 (k 5 9 0xa4997094dc4bd3ba4ac2acc450d21ac2a7682c8446d43a2a0b3d) (br 47 (k 6 10 0x4f5374bc5b91e979373b277731631328a9aa6f5328a9aa7b1b042338ea084755d93d515924d752414854d53dc689dd26aa89) (br 40 (k 6 9 0x4e43893b49149a5a86a9cdc348f264c4c86ae42436541692616b23245d1d49d9e86b9771b4866a4f5a34dc9e97e82d268a89) (br 33 (k 6 12 0x524af544571ad3d1845d9d45ca269d24c2e4bd274cda4866a7c9d324c72dcab2e5324f535c593b25e9ec2d5e89) (k 8 15 0xa29546519a3cb4aca9d430a9666c145db026693a58cd42932f84a6e4de22869374ee424167a5bccd9aebca29059ea4227d8d58d552e444e6e5ba2ebb9ae4c2ae6a9ea42ab8aba186baab35516a68593d8dddc9094b54d3b50c9d0e29093a29a494b117486762c6968d9c6fe2aa9da87354353d4e5725ec8bd2c9d957431aea3d4e6e4853d4e5956144e99a569799ca43350459aa1a8526b0589a5c2dc89aee6e2ed723891b54d622e53a25f0926f11434829859dc84264bd27475328bd274d7c2a1aaacd4aaa6a828ea1d4252359b3d4489c2c50a3087f1d59a3993a4d7164f5a310acb217372e55e1d4d7326be4bd3d44d21414cda481489ba189ba9cdc5e942469623b16f13162649c49aa1a9cae52e35)))))) (k 6 14 0xaba9eafccd9360d7b28a9ca8f7d15699cdd552677315767d3360d3649882ccd9f55ade4def7430e25ca42c5af699a6f5327a908b99ab0e4d6fa486bf1b))))))))
(br 101
(br 145 (k 8 17 0x2b16c432cc5454d4ad3b4e6ce21d66a9d8c087275676faf89edb9b75bc9d368bf0c62196763578872dc9b96f63cf89d4253914e9bd8f2621ca714e4d66f63c3aec98b424eabe28b173236726ea6a6a98d4cb357d5c64922568aba1caf29cb75da2c56858a9d524e93122eab96e6d26284a72a2d7d774b2b284a9610a66d4563145c393ab1aa34b42656162a12cec28818ba3485962ab9c85c9524e9b44697e50d7d76c7) (br 100 (k 7 13 0x44a2a9f29c678f68aaa4910b655aaa9ba744e95a9babc225154f8ad4e9522b55e52d3746c532bc461364faecaf19d4c22a6357e0c1b5152764e8d89d2b55f4310521d7657acc20a46a4a8acf5394dd764ea3713) (k 8 18 0x4fa8666c9cc71394ae9650e4e2b63a93e8913ea9a27314558e44d2209b3992689a3449a848ae44afa278726229ebf7d5d9156695e24f394ac9f2ca8aa8abaa922a4a7afaecbd22acd0a6afb494b2ed0b297532b6a6a2a67d8c57a8e1ac8b52d57244f667d0eaabf276a9a8619d9a50d5742cab5797ea59632ccadd4d0b0fec393b13226bf2a6b19664ea35773716e56898a132b2b49f9385899c59cac49a2a9f2b63646c2fc935496210b4d45542568b72b486284ad29d8c256a921cb7284adb19cc236962a6be2d89f23d425fd4c22d51989355c69a5459e5462b130a745e7689a36b35d82eeb62a6d2891569b97689a868dacc5095315668bb2262be2fa2d51a9cc4a9ac67b454539523a8b655acd8e4ecad4ac95a7631a6f531178a8752ad9e56d0c5497256acd5f05)))
(br 107
(k 8 17 0xb65592eb9a5eb52fc5589b3fcdc20a9bd8cc62a245ac70525f3759905484ab4993d4852f132264b9aa92697afca12ad7322e5f9574b0bda5cab438ab908675fcde66bb1374152e2d6961152d69624e0aab2cd8e54d172aed3b2697afc2d69697aac13d5752ef655d63a992f59a2f3726e9e8a1234852d6a2a5a2b055dc4c56d8e98a6625e3d8b952662bf0b9b1a13052d5762d4bf1765ac145fccd672b29a989225499e5c94b5a8892cccf64844a6259b1c912d57e9b9532f6b7ac697afc5ad2c86cdd770b28aca96a8a8959cc2d5571350e9633cab050a5d4ba992539ae615a67d4e26136509bcbf25d66bb1668ab1e0b1b)
(br 103
(k 8 16 0x56846b10c9638a907b15d6a8b15a9d0875cd375aa0a91abe66b314731e0a2b556266ab648c92b5671b14e43b0eab8732ce4e2ad5e8d8c914e32487599524aad464aad8f0b11b398ce46cab4b85596b3913a55966c963c4c1ac8f5584f21cb144d4b5a8b322e93aaec98a9c94b956ebe2cee655e9612e7b5ad579bccc25cf633c4c65d2751ea627b46c79671b5f90b2cd3b0a659ccc999159ca4a9bc4d9212eafd4d732cc46d3622c9b2f88749d673309b99d2c52d33338aa2ce37138293b4f5311254c5394692e558a290ea9a350b64a64ab98e5cc6b44cce58cc722d6f5f1512766ea5a769e9675c6726d16e5f8be59ccc59abe46bb)
(br 86 (k 0 0 0x0) (br 93 (br 95 (br 141 (k 6 11 0x4aea651f26b18e625d668989799d7c1ed8e4ba6612eb34ce924d5338988b64d1559d7292c142e55b5252639a274b) (br 137 (k 7 13 0x52d1510a21ca725cf6298cdae2a3c153748e5f511513da5e1f07b26f5717182a6e91cbea24309e4e53751eae2189b9ef2629a5f63246a9855d5ca6246a5a5cc392ea73d8b1c152397a2c22f0e54d236cd7161c530f691aaeae266b1c157330f3748e5e297152974d48f4e67) (br 133 (k 5 8 0x29a9b98c9312653cc4928c72bd72bb94b53a6f2329293a6eb3) (br 149 (k 6 11 0x5352307e478c75dc88c5cf697d6c31cf654c7e4ccce47b4e97d2445c6db1ae645c54b1e464991799ae402199c91a8a6421abd5f918e619d774c666a7) (k 8 18 0x12f5ac46973574c9395c4da1677b5ad5bafd444bd3729ea3b72e286eac4c535aba6f9f09b5cea39317214f692e50a66a7aaf28a29c31cb397aaf5b5aea2d590dccdbc9cc24495375989bcbc8f312d9b56bbd5c63e7eb659c272cc4731c97a9ee64dcb926b5b828a75ad9745cd76314e9ba2e918278634b95425d1a88a7b0914e8b1729eabc2cc9f13c47c3a2e9bf3cf645c2389f53a2f6b2995b5dca72471749c7e45523262a6a476b338aaabe91a2c45edc9f10eb345eae2b6155735108d8ba229ec245cab648d4e8b2bf265355b2cd732af2397ccca4a4aad95baf917aa95b9b83355eccd653105aa1cb93264ac8b1aadd45371669bd8e46a3d4c29d2745931534733395b55517a8a1222eb3b22add4563426474b))))) (k 7 14 0x16322b1324c9da5622a4157e96b510922c7b46d662cd2612e23abf1ba98b3b18a4d4c7324ca7a584c96e9714bba916a8cc498aa3152ce262ce5705216534b54949cc55058993b54d0b318af92e8d2d566c92628495122c9d0cda891625d3a6a97c338e63da9c509169b4c9091168988622c9d5988e4da645622c31274458e65f11c4ba6cda22cab25c730cc22c933dade4eac6abacc471aa3560a66a9ebf23)) (k 8 16 0x972724fb1c2a491ad5161ec498933d8da0f6a1a4ebebf1099582fcae73233258f0b12e272bf3246496a27cc982c4c2667285aab234ad8e99a6c638bf8599225cc919212b499ed1525e0ac74dc6c4499a095d2d05368a5c4cbe3d8b159d354ae464e5558a99c26549898b585a564c52baaa7c8292322b134e95f1fd6ac963aac918b124ccd5f84995723324b1b0e5593624d77b7a4ebf8585fd7c5fc1636af25646d9a09348af4d55789327d1346d2b42d6a125a8a62aca132317366c592375f0ce0a559495f9514c45f1c5092e6472b12b1d51a495135f9234b9562624b93b5f1025fabd6b3920a1ec9924a329751a12e5757caf5ab258eb30a9599564d96a44c9592e9c992b32ad8eb7)))))))
(br 107
(br 135
(br 133 (k 6 12 0x1ccd30c722d862fda7310a5a2cbb68e861778f3985de3c2e49954a2c9d61b3c69a24524bf69dec96a229d92d53d3749d3bad84dcdd4352d3b67d4ca4aa288a72416632b) (k 8 18 0x52c9d06797e4eaae6a33e0a5b8954154b9dc6c4154b444b7a9a8652cb7958bf52e6641676bb1519aab24d576af84b99e9fcd6a62ed6e122cf45426b535596ebb31e0a0bb2f5153baac57d566b15c63d566f18ca71fcb70b663d7b54d767b9d87123aac89d2eea626335254b54567682aac53a1cb745c4c8aa2610e89b3c7f25d159a84bcd6a6157138ea2244c82a7635a26cf257314557622a4ba9c8aaed8e35555564bacc54522695c550d0a1a2cc754ca1cfe26358b95d52b3527e8a9494d5339889aae499bac753ac313589ab288844d334aeee4aecb354451d5b93fa9895177050559dcbd9bc8b4cd763f98e53c4c89a0aa7ade7631d2b27253cfc57e2688a0a5fc5586d3))
(br 133
(br 103 (k 7 15 0x156c32fcc92cd53a5a0a8b19c2ae369ba0a73166a989f296ab8dad44e822d6a4eaace6899862249f22c91275672703b91643a749110e20ab56a4bd13558a9244ab26d7e11aab2cc48a6e0abb06aaacc610237a22ab398734d976116b532566af) (br 89 (k 8 15 0xd51cc670fe4094233ad49116a8b0c6934abcf4a5d443f8ce612969b9d56b1b10e898ba4983e92646a64b92460a11a45a9ca92449b5a8a4cdd5346d4246c92c34564934cb557ebb0a12fc388ba8d5d4ca1328d132b98287b1c5312664a284325114c8e28d3a8790f2932043c8e6a125aa96a8438ee88a6c8b2ac81102a710ea15ab1c24ca14c8fe133054097254840a849b2449f5a893867051ad5a5eabc234caba8da2360a3264a264a11114c8e28d3a840a6e48a9caf27ca15a8ab2bc9f5e91317655c144c916489ad5ad312f3297d545aa0f23acf52f44d422044091a6f18e93a365727d6a22c7346d591bc8124d5644c5d226408eb7d2ca3ad65a69d) (br 152 (k 8 16 0x5aedf514b4639174b2df6349c9bc6c5aede5aec634d8332abc902b5d36969394b8dd4c9cb3eb1a36938566a2bfad76f58d2746ea7990c360e9652ec693a363074b49d1ba9e3c31c8ba58d5b1a4e8d96f52d2746ea7850bf46d2f565a6c196956d594bd6b89ac60a63dae68997abb2de5db4d632d7272d74b46ea77b14e2f57e1aa54aae5a2ecc7828952f49d698a6aa77d565475ac8469a5a828d34b42d492a6d2c96a971b3d93d1d46a414aa94da59ec8629a951429ecb496aeaaaa4ad324f052fdc458d6f49cb50ceaf8283f19cc35f9a65365f2b) (br 68 (k 8 18 0x25a889944697acaaea75242d2b2a8527a31a5429c9b5d95f05242958a14294b4dc8d34d2a12640d4d0d4adaa2ecb92be0b4d3124851d32b2a3a8a13250a34c634a85c94e4d942bb324912be0a4adabcb10a4aa5a5ceaa2be0a5cc6b41496df495a1b6b56511a6ef44e9113293d5f5a5655753a9214293d18d2a14e4daecaf829214ac851a6952a695b545c95f05a6ebc2e4a92f48d328c9428a9234d34a842aecc9244af828912a5aba125abea7ad2b2a1d6ea18d2a29c9f2be0a10a8992a6aafc4ab4ca117257c169b930c92fe4288a924b52142a7a4aa0a48450a145f91a69a542f5565fb5505a6e14264d32f493285765f93617a6aaec79558bb459222ecb93253a548ab34c331cc42a7a4aa4d5e8dddc638d35c8639cc8b5597a488c72e53a12149a15271cd5e23624a7645aaca12bc852fd535b) (br 61 (k 8 19 0x126c709d5595731cbd285265fb4c97a6f1b27239abc2149f69a0a5097e5395e5d93954579436fa54d0d20b2bb5921436b2135654f6234d0ab6995e5e551176a5cf69ba10bf63a3624cbd284b52fda65790d17a4e97657a4c4253ad0aa286af37d2a686a576b4469b9304eaacbf6989d29c936388513c73578a9a1b5125f791263796ab5a236516a4a8e43e8da469324acf4bead6ac9329da6e1455c751fc8b24cbf69a360d6499dcb0a1a8da2cb5a235325b2ba6ddc24d8e8d84eaac7f24cbf69873578a4af286934aca1a9d4f69b69) (k 5 11 0x13a991c418e5caae969b97e95114699428514b5597ed518e4895e2857705))))))
(br 141 (k 8 16 0x3388aad4994bb3c8912e276a59925b558ab33cce9d0c952c9d45556c72dc5b9fc2d5564e9cc55a2ac58a9aac325573b1672f4e9ec9796e4b50555a2c5992e6388aaac4eea6979eccf2de0a2acb325c7b33d375f9532dd2f9683d99e6acecb754d47a5aec6a99203d97a974e98e5d99f359685095abb82b0c2eca1a66c39a8c32ae2252c61225152ec30eb2a5e1d334967614b4fa2515a393543425e6a5a90a9d1ac7545459aee5ed3) (br 137 (br 105 (k 8 17 0x739b94b2061a639724b9354145ba548d55a24254b52b556bda961bc979d8ad27cb745a9c07b9f8509ed6717a588b21a5c92e619ec9bade7630d6f434c7ad9fc618ab4d4731869aae461c850d4585092e4491aab5bc7316ab9434ee26e868772f2def61ed660deb38baec5bca1abec39a93e1864fcd68e139c3ab2a5a7e469b11f4c9c99ec1f559c38bb30ede4fe9c5593f7f24211a61e1ed29bd0cafaf69fa869befd339d9491664fad296ae76f31c59b1e559769dcdd0d97816a3aab27ba5ace2e9d) (br 93 (k 8 18 0x54ae4ab3544d52f476a62a72f33dab5984bddcc7cbcab2798ea38a8b0f7b5be762cccf8bcdc187d39ed7f2de7607b50d6667ad4bf8bd2c496b25b97b2a64cd4997a5c4ba2497acc25d873db3e6a524bdade99cd63a33c679268d284bf2262f2d172489aa535634592f5998e27a9d9ed435fd2f28f6352d272d2a6d5ea649d15c78b329c8d08d55c97a9ab45252246ad70a16949d4c4bb3ca8a2b3b2def62b43e90a46ae4a1b884c92648acd69144b49b450a2456b3e2e1575161cc72a648d8d274566b05) (k 8 18 0x1572d156bf0ea929568ab253711525e7619e9fa4e378c350cd5172672f9687b266ab9b94b2ac42a6ab1a5e8b55d3327eb7aae99b0d2764a7450e7610e16c994bcdc97cb50529c932a69dd2d6355833a5eab35844a2a3594eab089558d63fd4d173994727c275565cd4d3b4bd1654c82e0c82a6f2f4ec5fa97175988ab244bd6655c149aa2e97cb586c712f35a9625d2f31d439d8c71444253a9727f151335ad4b49d2f4bb3d56296ab3d8598f6325094eaad16b5))) (k 8 16 0xaf59855ada2b0514b59a2a67ad45f815cfe9b50d2f5a94b3393a57a7619eb5126bf285773315b828b91c55b5f96a8a853c152d14ea116a82a5ac710597abc4555ba5ccc44549268e2bf59cac1fe661ed2b50d2d63976c309d29e9652d6f4e6760ba81445764ecbb0bba19054f4a4cbe56486764353da5a249d9125f14314cb74bd126d276274a15d840cdd4913a9eae495449eed24ec9ed2d5307f274a7a583dd2d435d8bb41676b3c289daa6958c649aed6f2563983398c7b5daceee0c5cdc69b49929ca6c61aec2dc85a8a229ccec5a4b932676b1a3ab0a4230d6527d2f476734b276a5ccc539394a89d5ccae2a3267b1592cca79cd0c5f5593d86b1ec86e6d6e566874b4cc41495485593dafe255215bcee7ed3)))))
(br 103
(br 73
(k 0 0 0x0)
(br 137 (br 135 (k 8 17 0xc909f26d2aadae4b11674fd2e25cf65f88ddc4a394c694f8975b90d54cb946c3d99697246734daa41f5124f9360f6674a905475234689b1279aa8e91a76cb22ac94e85716ea9489152548d016d3e9fcd54747523658ee58a752eab09d18c9f59c9153a8e9388605b658a653a752ec32362548d236414a611a7c3b0b69712a649024b91a6b1523092e9ca2a7714ba1a9d562ad152dc48e8629a9d36c71364b90e25c5f1bc731dc3baacb721cca41565494d52773250c9bc6ccb2dd2213bdb9dc4eeee9f63d5369d871563ba96a9d9c59f0e55cdc872dcf61053ed4455a762abb0771acb74b90e1a53e254792748d2443111a489341f8d263a6e9397ca70ca53a2a469dd564d51d266a5a5c4f07e730ab9ab1e4faa6b3aecf6b5) (k 6 11 0x1925f956672d4244ee43a2e9ba960e6cb2ae4ebb4fc14b5399c53297434bd56618871dd76324539665db068d2ad36c7)) (br 139 (k 5 11 0x29637a6ebb17665966c9166bf166b5176671769b96a731873f0b3378b36496aaf) (br 133 (br 90 (k 7 13 0xab15e2fd166313952d1657d0c31d53b1b3ea795e55c8c1dd56444774f90e57891040d0d236393a5ca2d4e479cc31956a98a613a5c9028b23ce67b29622c9d21d8e8d8569924d938872449d27d5eb314948686b983b88e73a98662ac9f244c61cd3b13c1da3ca6918a92449d27d66236a927d7ebb) (br 99 (k 7 14 0x22c7b14e9b09f5492a58c1430d4354d234a9aa4e939555632bcce48c9d4463a24e952c4a9275114f8d55daac1672d415763389bc953987a3a4e51d43c6709b929729baee462ec9f2749540a34328a92747d3a86b19ca99289b2bd232ed0a2160ac9) (k 8 18 0x2cc829cc12a3cb55861dd3749d5618656972952c4298f6874e893aacbf33c3c4e8c3879931b06a93a4fb0e1e21ea723c9f39a363d936850c94290d3a9051d4fa2370f12c671d52a3253a8b1164dcc98d8ad2ccc94ea44a5827edc6746d0f21ebdacf873b8afc852f2c54b12597c8ca4a969ea5f0543c2f93950d4911b253baaeae50d2354c479b88f11e659ccb330e4e194c3a9634a353720b2343cbf17f2f43aec4ed43035b0e733faca92a98c354d620b937a1e91dc431986919a422d522250a93a552f3025da4e331724fe369b8b3a4aa63d1864d91c4a9445696c429e60a2144dab445c8cb36489ba4e950ce4897693b5556af))) (br 101 (k 8 16 0x19d2aab0794aa9c8d27c23a8e5395a2da6c2eb3f18d6727d2a56abc8295ea1abead8af2dc9b8da96a38af9d8af26e46850de2d9920ae2f234b946c91c3486a365b325528b2463192a0f29557a444590513e6acd51d4ee6625505236450645b61a4613e45a54c31ad2308b4a8e6618d76716b57e66a1a470557a5c0a8a21867b2ad520f6ab448889ed235c8b9286b1a76a397b88d65232b291d9c5c9869da8e91d2cf21e48b235629d17e318e612e5bc14b14ee662de46bb) (k 8 15 0x47463972d554c54a2b051056ab121e6a7590d74b0970ed5726c561dc6b29e86569431ac3b33ac44dafc5484b953354452a25cc72f2a9829434cd624ed332fa962548d5f89aaaec9951b1ddc3b8814b98e5bd4d47162a5cecc4aef114d93331c7752cbf09dab9229b45c6c2acbfa86772fc9b2de0a16e7b17e914566a2fd154d62231c5f8e64dd5c82a965fd0c4d97e358fc82a96b7918a98b799a869bc14bf52c9ad1d118d846cb71ece691ac676bb0a6565559fa8a1f8bbaba8e2ac399ac9b22d932ee8622c9d31c88a0b43b185fd5cc751c638d65fd0ea627f43a5857a9d7725d7f0fc5397e4bd0d279989d07b539472f8d75908d63a8e4b9362bd3f53ac54b9d84db1d7755c34a222d90a972fe36c3))))))
(br 133
(br 99 (br 105 (k 8 14 0x46ac49f224b927459ad44bcc345e9243e6e9da9a27cc323cbf2e4b52ccc243c4f9847b6f20a928ca368ea5a8599d52b14e5792c5943c9fc991730ede730ea29cab274b56481eae4c922f498e8891ed3f4b2c227c2274ab7c3d2b98a9a25687cc517a4895d352f25f49889375253b4c64a86a1419d0f4aa4a2147526295595252f84987240a23311935b23b4d3d887a54651d4b5495554ae462d49d09d408963d8e664abd6739) (k 8 17 0x89a246d2728e976b30b16a88a4295b92887284ca4ac9f3ccb41eec6158861a5762ec6624c7b1e88e234a226240a34b610f133281794257d8c5b10cf3230a92c4af36ab62f9373d91d4ad664c5374f647053069586344c934492b354b121c2c8ea5d936933685892a53936933d9631772d4e449cfe46bf26253891a22a9335278e850e6e5f971556469099e72246679589fd0d134faaca3a7e4fe8651d674fe470f)) (br 97 (k 6 14 0x45c8721e9f8bf6bcbd9390e53cc4414c957a7e8ba1e6d15eb315e2dc8c2152fa384fd4d478a6336ae97a9c4714e579dc3f95f172f887b0e1faae97a9c772bc5ca5e53afe461dcbf45cdad3) (br 95 (k 7 12 0xa931a269f922499fc91c3ca19271b14d0f47f448f654d1329e624dca743e46bb131319311eea629d3791abc19d2f32d5e51e261eccb29d721662315c372bc24c992ed5f474dd1e4dca7868c7d3d474de36d3) (br 93 (k 7 12 0x59c144ea1aa723c3f91f370b62394e8b91ea126eaf324868c921d5f2343c4c9499b88ea38913b8891dc27accaccc458cdc65d1d3e4dd2f2ac9f47866acc931663da7e2e48e1e0aa3093a3a90a66a24558ea649129ba1b232aa3aa4a828b94dd6a66acd4ed3) (k 8 17 0x12746c910f69f8864fa86919230f3344ec954e5564dc6591e2fcc44a962338ee7b28e889626494b55a253ed30b569c5c87066c8e1e24e4e27ecb32455a1ab111e97ae54d04aaad625ccc45ca25a62470f3da9c55a0a51c8790f9f9cd17a18879573117cc62acc9a9853886a3cac11992558873f163a3a6f539194d56d23246474fc8f0ab1ecce8d873abb0e770de19705254b14bd0a48c89c08cb1dd9a9cd1c0dc579f8c9244ad86895a4cdc6687b32e7f1719649962648854499aa769916af19220b372ac9d2a64e3350548cc957a3645c988896689e58a0b130c99b8cd2c62f3b04f33636a9a1a4ea2f4f0fe4589e308754e937274b95a8ab4359aa7027a0a3f32c7353a3c484e615b3d48672284892f4a766abda6b3)))))
(br 139
(k 8 17 0x6b13a86aed3b1054dd769d8e69f30c630b14f89f2fcb75d9924ec6b1025f96261a6ccb0b9434de5b8b99d986bb4b825a7661aecb71fc5d8b764a248613abb3245d935a395a64a729728da416e58da52e5f12e5f98e6485d98631a5eee6d13e5b84ea6ebb10288ad3712ca9aa4ac2ce51d4b9ec5b8d61ad86d3a8613e7f2244f9869d3d94313e7b55c3dd2d3621a531ecb79d89ba557161d973f172638b931ca72b49db88bb57d5719c4f9ec35adcfe25cc7c38b9434c74dd3b97acc32c58a6cb32b89716cbb1ad863d86d2755f264de1ec36aecee4dd6e5f88d2c4b730d8f23)
(br 135 (br 145 (k 7 12 0x2f4a12d4669531ed5e4d9422f5562accd46a24264955794332d8e18e991154e5163d95e63a556eb10ee334b144d6e5faec4a8c732d628989547a7461a3a13299a345f99a9fc745bb0c865895923acb1868ea3c44ebe672f8b12ecb7334ab2549d23512a7) (k 8 18 0x11398b7ecdaca55c77bba2b3522b054744c5154fd9355d3ea189f956898dd1c0c9b4a22894f892a7e2b530bb47a6e11e894fd1550d4e46d8e2aab0cd52b5254f425110b14eac65266f3127266cfca9a23154fcec31d155de764ec9dc568ead8da0b14ea6f3b9898c1dc6729d159aa0a8e94351427d131ba384568e9f2b69fa6214cbea79d9bc226a1c551d4453e6384aa7e8aa7ea61629f0b14f9dc5726eaf12a8aa0a1973517562c79d9ec588a9ac65655189cd52b56c6a5855566a84ab6a7a1b3b17f1144888a24da28f355251126a96a9288e4c58912cd4e67e4741565dd1d495466a8eabf1315f9ac6c88cac9ba9f3b98899cd49a956b8d1d112232b54c3276288a72a7cee2ab73266393a31e62538c729cbe2dcbb3d895a765dadca72a6a1d1e2ac3)) (br 99 (k 6 10 0xadb168b23b4b4eccb192449164c96a4e52f4752ab728e26467276a3cd5498e992ab0b73a8992e535524b78e817d1aa72dd92c31124762a26ca72d67632c4aced6e6189ca3b1525e5e9f) (br 95 (k 5 8 0x48d2f25e4bca79c91529e3a5dae44889f30d2fa384fd1d771b25eb1a46889770d) (br 91 (k 7 15 0x51d11475231228ed3444b244494eb311d13e4bd1d2365976a597b29e7737122509324b8a18a8992b891308973592a2849922cb35383da5ebb2449544aac0ee4aab4fe358ad255624489d8be9f1ac489dd762b655a24bb6482ecee399568956d3f45412d3e9fa5c58b12979ae8f1b15a429624c8ad4a81f53d4b932c94494eb913b52c8b4bd714f8b929d5a565694257649475454a72b5930d) (br 75 (k 8 17 0x632cd0d09d434df234dc1dcb34fe86888d20ef5f4ef76234953393f13cb36596722cb397aacaba8697b0c4e95686832cf655a67354142c4b32ae3657d69658f73bb38ab1ecac99284ced1d4e66e416ae2beb9a873b4142931b2925ddee6a888bb2ccab2becb1ee7767cd8446364ea6ebb22c5d9627b09d435375d882aec896495a1965d9fd435c56658cec46d339a91b4fd339daaeee2f4ad2c4b3c189da9eb3aae26a539bade86aecbd2b4acac4472369b9565eace5e21477254a12f586274ab8cea1a5eab162649865e8715d85e2c4cd324c32f47623c6c485498da97371564e9424595a3a89d5db2e8e9f) (br 79 (k 7 19 0x4f5310b3526369991b2ecab5bc7f3b8b3538c5d8d7b5be6f354748d97629aa7cd54964d4b495334c6ceab94f05064b475142511565335254f55e364ea1a5ec0dc2f2ccf655aecbfc6e6e2ac5dcdd0d53cbc5beee5cd699f8bb94c8ac6cfe2fa55a1aacb2cb7cbc8ad0d4e565095bcc94766f3b30c5893a097c6cce3ba629b93abb29c4f5258dac4ab44a7e286b0a74ab29737135b0c6e2b47) (k 6 11 0x2cc59912b94348e86f4e8449bd7286a6f2312a2468a99ccb4ed2f2f89119cc95989544aac97a8650e2ac3)))))))))))))))
  · exact (br 95
(br 133
(br 134 (k 6 11 0x49465aeb3d1969296688a0f2124283d4488d2c83a224cccd430cb97a8627654a6529928cb34e0f15) (br 138 (k 7 16 0xaf2322471950853ced26284a9b991b2432557a648790f50951aa8595555348632cb2cf434444eccb92a23370834cd43459562248b698715991949529d19692d4c7cc91b4bd294dca9ccd43c793955525c29534ccab2ccd3bd8d3b384a91655932af0cebd32e43070d322d423bae649a4234e0e5e8d350d9713) (k 8 19 0x11b485414a539273194245c50a658b33158d54462967414e50f9094d4854143d394a63243d2188c9441d39909398ca1223293a12ac985512428992e148ca137d266a0aa29ca4a94a1e84dd44ad2590a1e8d93943c758c85098a59c96136d1074ac9ca832590a1e21f254ae1365226a1a6e8ca12315432ce4b5d17351d19089aca329cc964224659c953984d5412a9ca3692c84b4c2596494caa9a8f9969295b48e37194c91b56c8dace233d)))
(br 93 (br 101 (k 6 11 0x87a340ae3cc5509498f62247b4451aa11151bd161b479498f614d1353a6484a1e24d134a490aee87c95094484591e438f23ea648913249856918aa7c0de45c54879ec894c82334d0eaf) (br 136 (k 7 15 0x86ccd4b44c92a328da263891e26e8bcad1944cf64ad1321882a8a8c9ec5d1c4a21c4439ecbf5b0979aabaa28d344d2186da44291e46d093d97754c6a4ac86288c52fd344690e4988d24d1e628ba3d95e2129598a8da3d3e50acc29d324a64b15) (k 8 17 0x28a9a90aa6c8444d425789f44e768fc548fa1a95915484a590691a77192469d9070d037a851f55e2a87c4d2b4c886a64ba26f1f4348fc8d2b44cce45509388a10d34cd5e348d350a64f627c86a329942cbc8a90d485094e48fa13159da1e49d0f536562bd0943e462428cd6d8515590a334d48c99aae23f414e6764987ad2aaa44d514e5428cc553226f332263d8862f8da4850944d6c90a528ca134d21f2342c945593219c55b1d173d892a7d2928509448a12b694c648ccf43391e38c7c338e24c943134b94108f50c64a0aae8ca66af2ae9d8e31324ab3c7e2a2329325d2b47caf18e4962e7b1744b95e715993b45509127adade94c64284af8ccf6471b))) (br 98 (k 6 13 0x54c9f31ec6a3a571b12b3985957aaaa388da4f2b44cce265234561e4faac1265593e39a571b2bcf62349727e220ab24c832dc6c41abc9747824d222328aa0a911f4814fc6c8949c498b688a5d6eb3) (br 83 (k 7 15 0x19c8b20f2743c879332306731a5639ae649a465cc9348c7358e2a24d234567213ec784852d0d7354c5324d23938994ac670c78a9d55e4552948e1ecb18eb191f908c7486724b9219982662a91a52cb20e1f13) (br 73 (k 7 17 0x4452589a5d272bc51c4ba7e3ed3069c85434ac6d2acb348e3e89a4a8cce45363244e429184b966911125b92e59a7ca0ce459cae3f1b08f1eccb46d2b2cd3e34cab32d07091224f94291a3e8691127c45add662dd114951b898994448d55ccc12e62d7520d964ca468246c9132cae44c2ae5bc4e364c996913d889a3f1b0cd1107352916cb3a8d32551b14c5bacd1132c6999639a3d3f15) (k 8 16 0x11b2468dc9490cac2de66a5a7695a470d09dc950707b2be0e869d417b074f50d3a9ada6166af2864627cd322d3d0bd2cc8b8c9d63715022d6ebd284998ac4c9090f92a264340be0e8cd6c31906898e74714a5490546c894f87b5790c2549f8ca1a4489f1cc7b8995c38a2244d126112983a9ea1a7a2dc8722c9f2f4918c891a1f2553d434f5126b8ab2c1d52b5798e8daa629844abcc7398754264616d1b32c65a361329f2bd1b2d8e64887318e8e89075a39229c9ada627c27e2a152d34ee4284a253348c84a472b0a71b45830a2d3989825a24528d64fa7295add1111b27d1291a568f59c7cab))))))
(br 99
(br 135 (k 7 15 0x232a1a230318a2250691cad1b04ea069955c4d0b236889254454e494b746e26bb1414fe1a8ca4a4f8489070d53c89525454652544e522265f12553962a52268e4852928681c64465219f93b1328691c962a04654b5d5c4894568691c952b4fe16cb) (br 130 (k 8 19 0xb129e66b190649cac95c8c4ee6613f99a4c75106c529b1f8d9478ac4c8d899c951b4650744c591fc752c51fb18df2dc75aa85253588a9a4464b3341cb12dd5b16e2367183c7e56234a537e8eb308893235b1488a9c53623339591189a328a92f8fc0c86a4a898a524d4da382ad66a692146e0e91cac1d54a59d1c9f8f89f13f192ab07133138ab2c4192148d0992889a64831ad2b8d9158896612688a1ab33d891c7c6b5b85094e8fc8c498e64592544d023a90e4694eb32127b11350a128cc5596bb) (br 140 (br 93 (k 6 13 0x1c526588d22facc44d0b47e368509dc552140e268f91f4552740d4e9910d47e46424f6534da46c46d47a2a1a651545096294c95355981b5264c93ea18ab2c40e268f8d627d96b70b38da0711) (br 129 (k 6 12 0x4a52118a5396216eb348d7f9493b8a8b3a3a0c2953a8a8fe53853a74796f90a4c96e63581575455fd155c63691052b2cb7a68a51ee36516861965bd36aa86885d36232b) (k 8 17 0x11547d0714e9c8be83a3f23132a3a3e94cac5ba0e274b1106c58da7229cb14a5be2853b1c4b713e9351e2b1311b4860e8f93b28485444df89a5627c914acf637d1146d270b0854f9264ac9f5886d27c8529d4a247394ac9f5781cd23438b13b8f63f99c47e424fdab51c83a762a2752f1fe4e24e369114e508fe589325927d5628e671429f0a38d71546d56913790946c4fcf51f51cf21233d2649d236a127c2ca948da4e95ac51a2c46d1fc931555895e5bc544d4952462a95ca42be2b4741b2c24c9d8a94e62a164548f88ab2c7b85a467225253a3e62a46c62528a8f24551f316469142eaa07948b2d11a384991a89b7d07094963634e6367b2dc24e2a94b2d0623e85a52cb2d5110a127562df2de56b3))) (br 145 (k 7 13 0x1395349c92f4e49495d8587f4d95a6a9e8b737d0732d3589c846592931656858b19c8cb234a75dc942c8a748976554629255da5240cdf4867a99dcc49d0a92d7440ccb4c95255419091225dc9c4ccf5422ed1f4bc3432eaa5564a10692a9ecb5d8bb4967a32e72625254e6864e4bb2dccb898b332e3f15) (k 8 18 0xb737c4856685c1c89a3e8aa0e2565dc45454e53d4d52909f264b78995583c540f7690547d5553254c35561ed0d1965b97689c5444557072250641c93a070d3c84fe228faac52a5244c4c55c1d1a157134344a515898d64194e86aed2e2951f25d0711f44489a669caab0755c552922a52c35434b27a8fa4a16e5a98ab30a9659be4ca94929ed56236a18a3a724b5a47789aac5da4a5acf44e49f554bb176b755c7e2a0be418f642aecb304caed2927e26ab4952e44c94a3e41b2c47d963b9071b2373d12a3685d1b5324495294c9413e4cce626df50859b7c8522acb4948aa7e99899908c52ed6e4ad29455be37d291e64aab25e1b41)))))
(br 111
(br 134
(br 133 (k 5 7 0x568cb2b557412064999629515495572318a4f57a56894a831555c644fd2f50596a7a26d3) (k 8 18 0x36c8cc0c8484ed1509228aa528819b71925c3895ad33a91925cd33f923284d3448db34d1340d2748d45484a549cf41268890a509e43ca7e490a13c9fcd3b48b2296a395693549320f695acc5eb6cd344856aa489265114eccc50a328792e24556174bd0439948156a23650b29149f0d55a88cd4c49221aa22a515e5394a5ea153a34d1925d332450f23287996a73a869acc69a5d073f91317aa10d2cea07234641de6e65b4c52aad261665ea844bc8c586aa92b4d0f44ca49193a34d273f9234990f36c9713a87b4c539654e926ab27d7a4645095625da6a0a32830ea8cd1c509568ca7cb0a456634ccb2b6559968351c55a7d5e2acd344c9f43d6f15052a9c1ed4e930f6b781840e468c9ac7b4ad6623282a9c53ab488acdb6c5))
(br 149 (k 6 11 0x1230c542ccb91c949ac3d3d18a85903424b12127f42d5640cb35aa1f211253166e36cab2cd0b5aa1f1129a9fa1e8d9454d53a2b68895eb340d8a0b192ad29aacc589b54da389fa429cd361719) (br 131 (k 8 18 0x48490a724e5370d38cc95090af6996721a3ac458a7491a2648456aaa4fc6562425113a8fe246899458dc64918ff094e925515132908cacd2e5aa0a658b3558c6106db2aeb60b39ba0a65b6ea616b3b2f686167192f483284b532d058984e5294d4b527d624ea9b198d8594cb2be72b12249d27288996aa9d42757a889965796a8369c541628ac14275573748d668da262c51115e508fe5896a5995715275a7330b54f922a395a4391e1cc634b889a3699a46268912dcecaf44566c52729489c98a94c664a888a1a53191575f1474fd5e55b4e2b0b) (br 137 (k 8 18 0x105495291379a937b3aa71552c45c84998ae33acf1b18a2a3790a1bca44995a62a4164a2748aaf4a72dc81b14b142e3220a69ccd1b42e23711571b4859a6b58aa96999338d93d42c6296e5eaae5ac5482a829b90535a173352c24cb35ac6d3e4cc26e7f2d62aa5a3699a7cb21971552d1b40cce465354a44a67b11266a8c14ea4a50b40c2f4b78c96a32e6e91c548ac1523630b59ea6a16a50d045396e69997230d36d8a165cde2a16a69c564a12f27d7a4c9575a96f1527455e2aaea4a9aac50b8c85ad2c99cdd5d4653588ce469824cb34fb14a72c52942e3221719929032933382ab44549d6992e22a9f6d8abc55970f) (br 155 (k 7 15 0x7b22e87a0a8890fb9887c5505b188aa7cad43e66db1156da1343286ab4ec27689425398a9264253f08924d3e33c550f58b4c829569d9a7230d323505a994e94869a1f1541686455299da46cb28a27cad538ad58afe9c8b193abfa44bf9b69f2070f4e62a51456a9cb14e49192266d434f9579ca1f15ad840d624eacc81a87152969da5e8e4fd034554743e5207b53b6cb348d8b19) (br 158 (k 7 16 0x454b323d435049cc8c4f8d30db8a92e91a0683a193f4bc9fc2d3b50c9fc8c24646a1c0d4e04bace53cfd4345d27adb6c69aae84a8a90cec2862a2b5476296226a914ec6c568b729d4fb1aaa9cc8ca09630359897a7441a7c27d3a3f926ab0f6a713a53abc3a93f1d68e4fac429e4636ab45153a3f92651d271de2a53acd9719) (br 161 (k 7 13 0x10f1a6ca8b1a093f91a1f392472921f092662b71b48d8b0529a368b527456897b1d15475549fcd4659669faae53c96522c69ca1e5368eabcd4978b18da1f672aa9ccfc94c0e2a166db48d036292329e1719) (k 8 17 0x4fe3287c2d5352c9fc0c5b62a419235398a9493b20b1b122a38829a6894653e56dce4ab3232878244a14b8f641c65b655a66919234fe062670546d410838a922d321323048b6caba4f2346d038a91b444af4ed5748d03628832448da7c81ab55594c656640c9d9b669881b14b123681aab290fb158cacd1f5b10f4468e91887ce5098a9154465229a8ab4d0f48e1617362e7669a3681acc6d1479da068d881a9c7723eb61dd7749f5e49d4755c538ef5bd191b40f2e51d57c5891a6ab129c4faf6ff1512745d4743eb6456ff2909fc54855093b51eaaae92392c2e32cb1554a62a9192343e122b33310959b160a888a723691a0715167456369aa1e9fca459a4681b145695640d2353c2e334f1965994e91882a22b399899a370548d0f62a522cca72fab6aeaaeaaaa6a6b2914e2452959b163349))))))))
(br 109
(br 135 (k 6 12 0x888b1314bb1765898a8f92cdc2b6a3a3c772b24ca672514aad55e6f0d04897a5295e4fc561a1635b92a16cb0659eeb652a7f2b176495329c8bb569298d85597b154a59713) (br 130 (k 7 16 0x49d0940c2324cb1aad1d4b51fd4a19656c9c7346cd35992734d1b8384252140d9692abd131f24a8da3e3f91333059c1d112b64e2b6662568fc461227cb328ea8a5e3681b1489859a3f2111f47c248f9672792aae24e69d6d7940c95c256f25686a6e59ccd1347e22267131671f8daec8f93b83854abd9613254c7e2315) (br 140 (k 8 16 0x8fb4ca6a4abb2864a5219da8e47cbb314a0ca69a2c4bb0f233b164a286ad4bccb9ec9c3692e83a7a53493a6ea4c1ccb90d2c9299683852b2d1126e972cca1906599a6bfc1e4f45252a3a7a4952f24ab7aed4d3142be4a5e9973d42e433f0bbbc8ea4d56232d274467a535354f63e536173918a859254f49fa96a1b151f479963152747e0f0924a5aa8a2d67a16b3d41ede2834d4fc83ac65250c51d3f134ad070ad4bacd8a2cc8988f59a5d275d89aa9aa52cd078f9072be171b2163d94d658a51453f091556527ba189ea527b8888f8dc0c8f853a86bd16d1f1dcaf0ee50ca757a665e254999288f47cb344e3611e8d96aaf40cf62c49f264538b14baf469c7e0e2c4bd264911224faac489bc5893e59a0d9715) (br 105 (k 7 15 0x4788f56acd4324a8d8494ad2b8ce3ba3c52a66421dc4e49f2ecce19c9f2b8ee8f8a8b3456231f04e51f2f8aa528891545d0b4464b3709b9154b8bb1fccf2f50d1e133a1a4b29242928b3595688f47cb388c344cd3d47d0b8891194921928ad54503869031ee2b1301fe4a90a1ab1275154b90e2c49d454a92b5164551f2a4ad478b12b49d2455707) (k 8 17 0x25e65a22197152963e9586292e8dd0e0e2cd131973d22665aaaa1a3647a7b154a52b1329cab25493920cbb8ac94a195a65a66244bb2b6070da0aac2273f166a18ae49d5d4b4b859a26975d89ec45254566615a2f96683a5e4e177154a4ad485114fe064545145b55e2b251258ac35331118aa7f033c82ba7249892a27214e576a5a5c24b0d45459c1d2f2740d064953340d1a4450732d0350cdc2a55a8d8a9839074f45354e95a3e5360e9ed561212e5993e9b8f7078a862c1c928c590a2a81cde22b5)))))
(br 105
(br 137
(k 8 16 0x1b4891ed324692540e225a92217d5abb196359214560eab0695699681a2ab3242878cb8a90f45452ab444a14992b817a219fcab18c8b65c54454fe3795ab3a38176576593315339218ba7c10a65ac43da9a3fab48aa22bd0ad658b53dacd3e22a4ca74658ce38932839fd562accb459dcb88dabd9225049aa9a9ec452949488a4b0d99888a1b339f9332c5259c83bab47b1a50724a52c44bd90850a65072ccbd8aa5c4950d26681c156211665a7c4a4fead40d1b24294a3692ce63e1961eec6b8a7c8f99627d7b392868694335c3e2a0d68baf4831123592e3991641a64b52b44caac569064c92e8ba4488915224be65a7d76b7)
(br 131
(k 8 16 0x9cd2c2ad5ab1a733312284909a38832454746e528912e5995e6591a4c93324265ca51b41841d5519b88af2cc9752d5b1d49aa5292c6c82a4a94ccd09a38a2a92b6aaa99c85292669ba472524b199c850d29a490a5094b46c3b8feab8fa5ccb14947ca14b94ab312e47d32b756ac4a392146e3e94a6647c4cab62226683244ad86a746593747d2fa5a868d88f2d4b323294b2c4b9661c4955795b8f997553a95b1ac8b50cadd1ca9ace45d2c15f47a9b2d1b419531972f1ec5797a8f9968dac44d1968d95c5297a5496630b4548533589ac2559632d1147e96ad883999fc57942529524597a65966479569d9cc549c922568489c429642ad5991506755a1d9648511133a9b4659b1ec28b390a7f1510656c355f0b)
(br 143
(br 71 (k 8 15 0x9daa6bb13b46c2f8d633d4d76971225681fa5d375da8654acc568ea33a944f91a2f4bb2b52e2a54a9d11b569035d9032b47527d4a9312f59555276a294b4d90921536369e9215166a1774d9495113e3388d2cd76aac864a10a9f1d6122ec9f4961a8921a828bb84a732325e2bca92acb51665a9d68e2c8909d4599c811d325aadc6f1325096aab1565996a4e9f45599c2790313cd2935d91b12a92e845d95654a642ac9d16c2db2c5fb4dd53f15) (br 91 (k 7 15 0x24658a4c2c5231d8ad31a5c4292144a2a9f09fa689f8a92c5b0b52b59b5da731b12e4aaac5697621240a369f1d49144a721124aa369f4e44495e4f97abb8a873245392b4448e2b12ad4a454ab2be46cb21299a424cd094851b0ff4d48d5a2231548e7225c5ed174ba248b17aab5d9ac236931ad5a20a25a369f8a8a1a7c9122c6b46d12771223a94a4b85b32d3e9ca1281a2a32c52a2c975889f46d12b3) (br 101 (k 7 12 0x4c9bc67112a51472ed124e90ab12ac4a9424093a24aa6a37214251215e57204271bd4745d375988912a499174516c45c862a9f26e2bc8191c4f9265795c8192a678a90919c2f53e5744827cad90a2a8195d667f) (br 76 (k 5 9 0x11b19d4345c338b12b636971fc0ec559c5374952e23654a7c8b24cab8a9154951277) (br 66 (k 5 7 0x7312e932ec8b1fc4cd0946d2e3f97c2c47f4b91277) (k 7 19 0x9704ea34934b8fe5aaec3b9560e23e93a3faac9512c8b2668dab65f1261dc4b588fe5d85cada4a4a88cb9a364ec8b46cee47045a3677589763f94c388be4a9ad2e11b1ad62772ec7f12e8b1d4912043fa7caf5983fa5cab2bc9f22eb352a46ad))))))
(br 134 (k 8 14 0x7724a48afe87976b724a85ab456a0642a172f087c544fa1eb124d6e13b292664ea0d5b4326658e5285977112226b1152753d4a65eb08bb2755a4552992a222750f456868f22a94a4aa18af4dd2540d43568bb42e2213e56a06b14556eb324e908832429f2b56287881d5d0f48448e4e9fa1e90a749f9667f242939488724287a127b1b494a1281acc57c8d76252554a59ea4b274861624c578fe5ba0c4eaed0f0491fd8d43eea0f373626c292a7e2acb) (br 155 (k 7 15 0x1292a259142b3aaa59d844a539658a120d32b117685985455391159dd8cfe20cad3690b166bb2c56a4f4aac2eae87a6709126858832cd771122a99c84a5a6a28297cf49d28b795d8978a165cf5622c54d12ebba382f53b1f54347cbc4251f2506714493d788fc583fbc891ce5352c893a1966cb0598a7124bade2a49d0f949394950f0b365c561719) (br 101 (k 8 18 0x9fa2a0b2711eb716652d1c20755bf88dadd2f21d27bc83b5bc51cb85d8949314251ad8a2c9d1bb9c544fd17a2a6a8aca45568e338eebbaaeaec2c5b923439415153945d2f4fd23a8aca224b14e50f46e8e5053b2a5094e51913e5dd6c2dc6d0f48e2a48d3b23511948127152954da39ac5ce8e426ae93acc93a84a3a776785c94556164a5398aa128286d1dd5728e94a1c94add178cd3c8daa291a522dd4724e87ca633492128890f8a84151b2c4935b90ea3a4f152068aca6334321290a2a4854956529a0a461fd110ee298be4a95a3585508d545295a485452447f35e7417cd6230fe52d034ed23aa91c2c54a8a93f5a54d24f1535de48a9225d87b294af4ea3c1fd3a5290e4591e42d22b30f2288da48a842aea2c9d034d53a84a2a5146d58d0e333d) (k 7 14 0x43d050b755d4725eb694c642ee323fa1244a073d2365ba5e1773b92c549d17a16f034fcc6c6e5212a52adc99126c8a3c499846b2762a16e979331525d6212384a2299ca42253e2ca1e24d0715109ada2ab192d0c1fc6940caf162818ff2915f0b2ed5a13e3d90e56aed431fd292871547843aed0b888b12456e097284a527d625dab41dd6244922b70ac8769f2bcad5da3e4ab3)))))))
(br 135 (k 8 16 0x95a7e41dcc90a7e44c0c4261a92c8c2ad3a4d5452354e276a0c3525ad85f223039f90d53d455252544e4644ca489a060732bcde5095646a9c27d0646ac54a2ecda4952944d1c49ec6586e651d3f51459e5f4148606312cfd052991929506761cd3920d038ca9e4d5692745564f19a1881ca40fe074150c81c666e13e4eac429d32158daab08e2b93a53aec4e4f255ade2659d0d2842c489a0a228cd0c30c8e4b1527258c7353c2be2b414e5239288ac9686287259ba570b) (br 130 (k 8 18 0x4352544d712135511a58a122ac872bc469d481a127f9594318d132cc7f4f8b7166839fd5b1f296958b12264e166b10b38fa2689818b18dd1c19cb3151599fd2393a1251e369307f938ad90893c7d212b55e0ea56c7e0640c57c868ea707b86a26a8a2e8f9119792f4dd5191899544acad28cacc515358fa4a8925ea6a6aa8a6f239394d2a35b2cca895f23908a8d34b348e362b6a8a9ac6a46a1142ad84aec27cd6a391e46d0348d3b4d5455094a5890324cb32ac1bd32127c2a2e3ea650924d42bb1265596612657d2ea69f8f94553503207475053baaa9e2075551e86049a654284aec9f2a454d1ca2a9b199b89dabc20ea659c9c9dc6e0e07f4c96e53aee2715) (br 85 (k 8 17 0x212b1c2c49a132b24a5062b13286858b14550d41e464551f4ac4e56641a56b984f59d151b52b4fec7371664192695c64ff2722a49852a2a9311f8a94b6350d2393d2c95962858a63fa465b26a928aa848918a9cc919092463da1a8fc842dc553a0da83589151ec7314236a0cfeaf11f242af4e8672b4466924ca1a915395547c94a3f45154fe246a8a3e94a434515562242af1b43f93a0f29f9fc6b2753236a44464fe4656235a0e2b0308f235622829f1dd3a16291a3d271b) (br 145 (k 8 18 0x93a3739164455325e962ab8dabb4ac5b90753a4415d25ab8819025e9224caee6e274a92c49307ebb93846d1549516818ceb12249313256aed6e3790722a908ad49612bb21a536330343894a4ab14f48913a4aa1a92c544e912569524ac2c5691644aed5e8310d4651b495095d8bb294bdaaa72958465355d95a85c9d3946d250db09133155791522c56c0d1b379222c481a0d2b2b491438bb4ac9153a845d89eaed294ad1f47891177214e44a6332753a4a8d) (br 70 (k 6 11 0x2ed254f442e7e41ca513d3f8b6a1ace4e15f20d374ae4eb31ed761b44ea7a2a8eab3294598dabd14ab1818b112759aee3719) (br 155 (k 7 14 0x93144678aaecaf1458aa3e9ec9c8ac0c5d8bb245664788f338bb2cd26a1a0c5da969f89120e06909bc5ce2a14e2dacc0fe44a7c8f20caa29c5229cba9329fa3c55762cd4320d570feb987ea3c555e17641d4d631125394a5495a279769309f2c48124cfe5395e2167f43acc33d0e4e10a52c35454445daaa0da515ed455568e48c5606a1) (br 140 (k 8 19 0x514911b4938bb4ad0b8da067911f4a52b81a721b6122de3690d7c12a35adcb12f4af17e2a44e0e15f1540cf63692b2449f2564fabc49ab48a90a368f6bb50d2ca191350c9fd2e2a2cd1581a1227e3624e8da06b31ec6d41c81c2d1f0ce49a86868671366a24f0e81c54f2470ea0ea9d254fe248da1244a9fc499b54251089a7c912ee2a40cf68388f22c91598af2ec95a8659c9c95c0d1b5096c2cc6d1ed768fa160f69d1869a92847926b120e36a44958a9294ac52a9b274953942447c6c9c8af4f9664889f1ec935dc5542651762cc338b35390ebb0e6a1966af8a84fa84672bd071de362cc48a528da8606909bc838da1c4992444fa06b314ab117d4d1b47b9e9073f90746e52276af0a32719c93d0c248dab89231b40e2a09590a128dabc7f40e164aca5a567f42d2614248933151ec9390e57acd7683) (k 5 8 0x832a5394a4a5a8e819398dc7cb4a4b3d122132bb2c53f130b0ca4792a5252662b0d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, false), (126, true), (143, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, false), (126, false), (102, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3.main
