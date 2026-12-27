import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3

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
    ClosedState 113 238 (0x10800000000000000000000000000, 0x41607e4104000000000000000000000000) ∧
    ClosedState 113 238 (0x800010000000000000000000000000000, 0x41607e4904000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 130
(br 86
(br 143
(br 105 (k 7 12 0x50c32ea6a1a272d21345092d4d7358d1352e5b172828bcd42ee129693a6096a2d5252566b1b155a99531855b58f0226c3194b1b58d2e0cb196ada4d168b903535d860a5ca0a2e45d02bb9d94919c9329a96e041828b27e82a512f53516bb25f5545e9721212424b5ab92d609694c5234d52d1765a93b3da694928a4ecf45acd4a0a9f2d8d9352132d2d68703) (br 129 (k 7 15 0x29c27aa2c6d6a488b99688d9aaa6923412d4a745e425ac9ed34b7142cb2571b84aeca094e8b917908b996a12464b94c56a9d26ea088dd053790a462ae8da9b1961555585795a4692266a244b55a5412e5354865a5a5215d662c1) (k 6 10 0x53a2e92aec9724a598732cc59d052590979a28c58c34153d2560c6c1b61355b4956689aee36b5155658b3526364b86099f2b2e71b45c5265692a6e65acc8ba56a5c8d7709)))
(br 103
(k 8 15 0x5fc5c48c94a5a56918cb45d118db044289728d82b52929ea26236db60cb42b6db92a7e9aa422989536cde2fca35be2e5384b956db09cc95316d92abca8d6a0fa2936592b6c6dc5d770f0a32accb48d0213abb17688c6ccb28d2359c249c8a3c6e6a9fa4616aa7a135f2df8b0955a9b65612b84a2ebb234c925e924e53f1465aa8f2ba19094d48da472b9e85add45aa5a4ea42db5266227e36d758dad49d17298a929ecb45aa828bb062703)
(br 158
(br 90 (k 6 12 0x5a5450c4972bb1fe724d6d303176d3176df1035dc2424a9b88b39505695c4b9425772d0db819bea7) (br 132 (k 5 8 0x29d9664b7d2b2a6b4a2e4b888c6ccb599354451b4b52b81aecd3) (br 150 (k 5 9 0x6da2e264a7506063091b4eaec929225d8b4a72b15993ad322e8196952566df) (br 111 (k 6 15 0x13725606aba9339284ab5b93940c81d248dc5cab4d59664a74a71394fd669aaec196a4ce62e24e7e81a6b69) (k 5 8 0x2365388ddac8dc5c4593aa749672bb26240e72d3)))))
(br 88
(br 93 (k 6 15 0x1175ac4965a6093a40e122449d272c1426b623289b7c60c948cc2756244c149509d09194c513cb92b4651349509c68d342503c1881b0509276f221325207194c513b789151481b052d276cab3) (k 6 11 0x4ed0324b7d67642a291b96b4d0912569a56495178da0623681a6e9ace56d4865a46e12c125a8190346d826a8aaa7c4eacc4ea5596df))
(br 131 (k 0 0 0x0) (br 93 (br 178 (k 7 12 0x27695c94a9c5d4122e9fa6e89a57034b4bf9968ba922ce4a89c6ca4a4a89b4c90a6e8ca968db7c888d09b70f45d2195a3648481a7290cae9243cdf9b96d24246d666dce490aeb492e64a16aa0a4a6fce6275b) (br 183 (k 6 11 0x40c96a8b6d139add844edbe69a2287cc48890943d0395d544257d12f84d1d2d95d2442541909a68b94181949599b7191be96c4cada369693b32d1b908d356e2e25b8d5e56725) (br 188 (k 6 11 0x13b22e95c0cd3296df2da5ca9292c6c9ba4b09145536122072b5c92b426c22432b426aa2fb214269237c2d642d316b039884ed0f699832146cb50c255d825ace4a4c264b5b) (br 193 (k 6 12 0xdb40ca49322b8df498df40c89529b7531374c6a79b0df4271ac28eaa49128d12b46e12d54bc1a72537e42525254c5138b92b5253144e06424df40d6623db75b) (br 198 (k 6 11 0x11148445cdfada43311314e6b76124243d2195d544ae068d9be96c4c90a5a4ed812852d55e724e7120c3212057284c9459a62425aa46a5f19) (k 7 15 0xadc24b955495d241b4b5444859098284a5b2518296c4c426dabec64aa845c84c14b5092064a89884db57d8ce5c6d8c11851a185aa978b530492a9309125909138b8d5819b661ade8460922256cba33419092334aa2cac85466124ad3196a249086f2ae92899725266e56d219897d536329d)))))) (k 3 6 0x16a6598303424df)))))))
(br 158
(br 132
(k 8 14 0x40ca189c9334932e372b16e4cc7c133496d5918da8665c64509926ca6a2ccda651b24ca2429c934549d24ab1639be69863aacd32fcb16ca545d8d69b267c67d14c73652d15692bb50846d2f5d91e6f98ea14e844a4b495749558a345b946349323a8b6c652b20d3756cda33cd91d48a4652b4dd029a8369029a9f64a24a8fc6c5b9774b2068ba7e5197e59d0c679351b49959cac9297e518bb4cb6d4245cb72b659cad374952ab5)
(br 129
(br 90 (br 92 (k 5 8 0x34c8fa567b12db0a6a63c448d94b5867288a8c9c91b08aa5ce5354ea3e9909925d7667a3ed5) (k 7 15 0x11b1e54d33efe69a0c9ca6b1329a9adb4b1cdca71aa5069a88b4ab0879186f2535b22caa0d34349bf61356d22569f30a5134e724e559969f53112d3642a8eb712283a1466f9aa5b932452e8fa56d1331c20d6e7311e20c995bd0cdb36985312289aa4f96339514d94b49cac2a69326d2c9531a43eb549f40961265119aa8433c612c51f29cb225691a62cf184a747c26e729d3c8d26c8d92cd3295)) (k 8 15 0x18e6f9b45da22639be911392ca2a16ea0aecdf509154b4fa1769118437cb75e4b27944a945d94a48a6453539444a30ca9913228c99468da4e4faa15d9892ba9ad056ed903c9f48aa32654c4a19c817691365327d4c44c9be3ca2a891466f87731db28aa851ab10b2408d346863a362a4445d1968891e53a344554a889f5b2b916e659a647d156388926562223155c86592eb133c2ea22b96ca5431cb72ed422dca52ed125c85d9b4177374ad627d4c458946950cb1dcc7588cf5988dc5ca75d96ea10cb2ddb2ab94b51895185622371753ca329d8eb99c8a4a82b72aebb25a53ae44a973392e8a096e4e52d589b27d4c46ca24256c7ae89cb1d5728e929aa5ab94c8995642dd43396051516ed9a6a74b4a9a30a2a2323eaba9d4b4914558e67879184912548b1429d5b9151129d4657628d5718551c5572d5))
(br 111
(br 154 (k 3 5 0x4ed44b53648ca2315) (br 99 (br 146 (k 4 7 0x91997392d53b16b1b11b2d672a49932d) (k 7 15 0x1431b3644e9b2cb4ed151239ca368a8a5274c99696a46cb527f2d4551744436a2a6493a6adc446cd527672a893f3549d96d2542235151d44b515529224c9927d354b52c92d4549d4449fad27d1514e9ab7145d85329232d51546d2b13171256269da4731246a591348e3651d495751565a7719)) (k 7 15 0x46c4e92a1271326d1b5b84aac5a66496a0a52849d96c4d3146d255dc5c4493a3e9695296a244529b4b5c29152d49696b852c94532cd32d52a2744fc9d9cb52bcad2a5354b5b893bb393f2729fa2b132551b41d25466ba12b394fd2d051ac44eaee726d5149ca8a9102c8fe4da85765392ab5a985191b34d2339237514fc8cd156922692cb692b3)))
(br 108 (br 150 (k 5 9 0x89a3646cb1aec5db3d6995a7e8b27e69a7c4559651821d4a8ab2cfa2853a32ca344572c7) (br 138 (k 5 7 0xaeb1c8d97691a6f170a12e6c2a6a22534b74456b35) (br 159 (k 5 8 0xbb226c72552f16f2322691cac9f0c25dad6a7a2f1b) (br 162 (k 3 6 0x1110999596b1b46489) (k 7 15 0x254b797612b41a589f2949d254b9c096b504b5194b9b4cac28cb9094aba584ca95235db1c28d43959a65dc5c4be2653e328894f5ae3654c658da63d2c45aed430b152b4c5ac53d2d8e5dc8c639162dd971b4de2e14383c5d374f817253a2d96c3c5cb52ad2308b27d47630519332341d1113b17c3916a5923446c6c7113458a163a96b1aeca69875e56a26569b59438bc6e5739))))) (br 105 (k 6 11 0x2ba9d514b54449a96aa2c7ca2a2265a2ebb0b54466aae94341c8fd2d2346e2e9fc5420e8ca75965d96a88a2b3911f4c525324b92d56623e89a97174fd49459254f8912d51547d3116a5cc958f2d) (br 99 (k 7 14 0x912d45746125cb5197393e92a1464cd754d0b365ce5721473913c9750a741395aa654288891a4b395454565aecb59534d682a7a4a5a52b5aa8b1f11f8da7244cb31ee0e464b965a226ac545d9724e8a12d4b92751fc291f196d291a2b2d) (k 7 15 0x4dcd52327eb345c46e3e9da5a9ca2246546db0b51392d54545cae361329dae6b2a9229351515158f845d42b52e62213aa11425c94b4944546445aa275971b5982722ea8a3ea856a8a93a1427b28d4b1b6d8b8a562b325368929732bae8b3a48b320ca348e2f1b149494b98db6e5abb)))))))
(br 150
(br 146 (k 7 14 0x879a631f0a2cee2aea4234d4346e8e48cb337c95a374721ea1a4a125cac41671b34d095f8b331d3b4d91b4fcc14265615348e366fa92b32464d91b5f8cac74845f982dba8aec6998e8493e424bba494958d138b8a4c6d436d85dc6cdb90c7c172db2cd769085a9928fb6ccb48e122e582cf) (br 152 (br 56 (k 5 9 0x9ca929dac5214ad11121609325b9ab1f06d2770a40ca0d2ee315) (k 7 15 0x8196e6faeccf59488a574747c8193e4e58e4e62e64c54529aa5893220645a564fa14a5276e218258e24c91d4592970a2231718581a1e991829bd3c8ab7cda2ecd533ccea566ad1d1fa491737e428906d5c5479cab220da12575f5a46a9b4c2a8e995646fc85126523e588bf8ab0a28e8fc0d0fb8a4247e92b9)) (br 164 (k 7 14 0x1932b53c89aed0911b50e56d914a4891a4b93a64a126c84eb2d4346cb71764bb654234c91b1c27d965bb65726ac7c8da8631cd9659aa2a71b3554d50e569bd1c6ca3e2653a5a4cf428d92448fad267a16c2a187d134bf9c9aa37ccf3666f51) (br 176 (k 7 13 0x2069a93f2975d61491cd5731518ed926b512d631cd9425969796e6a8a5aae594bd4d2828bcd5731f1b25cd3c11f53cb2b981aba4551f3666a9f8b925ca36dd0c4551f2e60622ab96dcdc2e576848b15a98218e4f91ab913eb50595c96b8d6c8b5176b7b64609b29aae63f2b) (k 5 15 0x2074726a9783526cd06a6b2ab2b1a6aa5c6d5790c7c8fd0d37)))))
(br 78
(br 140
(br 138
(br 174 (k 5 7 0x50c659672f18581967374845bd43389121bea6c0d573e881ad49b35) (br 190 (k 5 8 0x2e2c2c0d3f2ee349664f814942df1f50958cd521) (br 214 (k 6 11 0x1355a52124233926a199490f34b7a5ea1a7eb4ae290d544e606599aa40c9f2cd8522502cc86ac0ee229eabdd4afde5455366a26e6ac0cd348e439d) (br 222 (k 6 12 0x9caea2e9aac4c0c2ce0ece5375553181dc4224712aa7d81a04b8cfc57ee2baa8aa6cd4a0af21f56b21) (br 230 (k 5 8 0x2243ee644e4d581903851b4699965360691c853f) (k 7 15 0x3ec0c9f07d1c606b327298903b2903850a7ce51f4dd3181dc4b8b326d25e4bcca44c8fbb829d4a8998f771a457d8f414bca2ac43b9462089a3e9125ca7c49b0aa18fab3cecd4bab124dee232aab3f097ceda66586aa9b3b4de062d64721))))))
(br 143
(k 7 13 0x2fa53696b1b4ca69ab3b4aca6ad6a19aa354995a94d26a9b9737526a9b9aab5e05830316b32ca6b060683b64365a5604c15168220d7f28490a6ab4ae56a304d96c5a5604a4dd545a7881d3cb5c6afab5c6c95a469ba5e40d4348d37a6b1a4aefb09)
(br 103
(k 6 13 0x236a1a2c48ccb519165da423bc5c5a94b57c6f28f394fc95a2f214c43da82a9b06a3cd51616a7122491a727d194da1c4411764d16aa11f5030317628e1240d6ab3)
(br 93
(k 5 8 0x45b04a51aa479be429f42cd825299422e0663ae46fa12a1)
(br 83
(k 5 9 0x45d3f37c518c1a997246c0c29596609be97b1c9f0c18195665a274719659a26819bf65)
(br 108 (br 178 (k 5 10 0x40d2b5b96a639734d25c2c54563a5e46e43071210c4c71b4cac1) (br 188 (k 5 10 0x20690a2e4fadcc931cb510729497638a525e064e55d3693eb115d485454d5553888b294cac1) (br 193 (k 5 8 0x2126fb2c9da868db4c95c0c8dc4cab1354e6ba575455571abe8cb40e9b47) (br 198 (k 5 8 0xda4596e652846393e90a5665a365bcb525e06b9) (br 203 (k 5 9 0x61481a427d23690a5697e7490a777d53446e6a97a565ad2bae9562e4b12ad1b4853bbea9b47) (br 208 (k 4 6 0x4d52f31246a5f4d2aa4be9b4726a90a137d) (k 7 15 0x2570320d1318e81a36849becb09f9ca5e8db4cab14a4ba7e838a1d75822e4b12aefa2d777a6d1c6088b1bd175c96e559ac5c8fa8ba9a4853b4aede7f09f40d725596e60a4caab0a3e86092f355ad2fce903a6afa10aa525d3f41cc126a9bdf45c91a97d368fbf26a40e9a48509beed429b47c2912614c2a2c6f2d5720754212bce8776a3054d2568da26699576f2691329b473e969514cbab))))))) (k 6 13 0x5f673034fd1b37cb52faaab046fda490942ccaab4518e60c2441d9641a26425425ce3459996609735d)))))))
(br 152 (br 138 (k 7 15 0x44e142e982142348a15c873859ca5571276a5a0e6ac8535102ad976b88d0906952060616b434e4cb41db61766aaaf3b52c8b9130390a6b9d23440f0acc94b55642486fbcd0486736566c43b4b892c52a9a840c0d711731748535ceef453a9ea09be2b6abc0d674fcdba18df50526276b5ce4df41c4aa6a36d0d5b8b9abad) (br 143 (k 5 8 0x2acb355cb525c5aa2ed32eca696ab596b1575cdd58303) (k 6 15 0x14f2d5179ca55212e681a562a30344a425caec9ca8616a53a9e5dce54d3564297a0e48656899bf471576096a256a32d4bab0606cf))) (br 164 (k 7 11 0x4250f4bd23050adcb12e5b2142d9638ab2128da5ea6a8ea15dcac1dd2b2266aa88d951ccf1772b9cc4c12a4fae4c92c5b211b5cb658e23691ac5bf0711b6c9a65d9435ad1b356060d340e82a7c869a286131f) (br 92 (br 194 (k 7 13 0x12f48c8a97667a8e48d2fadce467a068dacaa38659473946d4d6ccac6ca8f4f14b20cd346d5529b2b48db24e68e5655d8ad0c4e62a8789f6ccdc26a97e7569565215762a6792b45d595752324695c85b307) (k 7 15 0x504328fa4aae2aec6d3f17557683032aab4c5491a2a594afab6aaacaaea9ad995a9e9ba0f390cf3657d5352f46e565f55d8392f9bc846ca1e43ee629a5ba6e9da5f2146d158f90326aaec5467a2b398993532e9aa5e91c860f9d175576369f895a6a9bd061e8aad25a57d595554ad3741e4391)) (k 6 11 0x12b41d1f4549ca468ba3e8a91f84aa2815c4a8a1335115366066d8d983864d453989855b6656484d94263e95)))))
(br 70
(br 174
(br 146 (k 4 7 0xb5424424fa30572bb14932c9558d4484a9ccf) (br 140 (br 138 (k 3 3 0x50c6dcdc639672f) (k 6 15 0x3058f131832b48c5892b55d5345d7651f06b7a6e91c0c6c98f3f37c60c2452982589131b18240d6a6ca129ba46cf)) (k 6 11 0x26e4de5e83888b64cf9585fb64d5a4a5432db28393988a5e91903698d92d4cf4de1e2ecb141e364de2ab9)))
(br 198
(k 8 15 0x14d594b126c64163195468aacdb450a24509a687913312dab9075509732505b56b15364992c90750c6cc6441db260cac8acbd722e662928519bf155449fa0e91a3e1724546656d950830c556936513852da3288226979256a1a3f092145291947d2b5d9565fb6542284a54486ca2f194bc6ccad1f5c8b92eac12d4a1988a12e64a8113950a9aa89131156591789907193291213f8c8cb45546da1828922aa19889ca12652864a6d0bf6ca1244c515b281a132b2131faa8aaa9ad92c51f27297a3f155c834e7260c56620b25cac51f33e4a95)
(br 206
(k 6 12 0x145565311196953144a046ca54848cf41db349185525763050940d9e8f840c9f5a982c2c654911b48d0f95a06a12e5b2425134d)
(br 214
(k 7 11 0xc12d4a742440d825aa12cf0c725e125a982698b581c7c42692132952868aaaa2212fa492b415c949505558cb6460919aaaa229e631528a3050940d9e44aa22a31b8f865a471947d370b98da964e51187a7ea2cac225765a983036c891c648caab3f36c8c9124ac0e2b4d)
(br 222
(br 182 (br 164 (k 4 8 0x12b414663681a1ed912b5096309) (k 5 15 0x5145356a6aa225296259556325c8a198e646d2625ca548aa2298aa385)) (k 5 10 0x455394252b550fa109b2af2aae650236c653112347c6fc65b28491349))
(br 182
(br 164 (k 5 10 0x1190c728b2b45e362ecb981a1ed90bb31c6d364cf5092a5d485589ab09) (br 194 (k 5 8 0x6d3a963755a55112b50632a8b649d89da3e81ad4c198aa315) (br 74 (k 3 5 0x1552d531494b9) (k 6 15 0x5868aacb64b94c5251b29594d10a6c90711f8a9b34d5a91b2cd4a58965558c9555c915182b9224a198909544c192e641b2a1565514c525227326d))))
(br 164 (k 5 8 0x8fa8709509736518e46d0f4fe5681b644de1289) (br 194 (k 4 9 0x2d4911b673655d5512aa5c9034fd2b8cb6489) (br 74 (k 3 6 0x22ac8ae5554c525) (br 54 (k 2 3 0x654c525) (br 146 (k 1 1 0x151) (k 6 15 0x3e89a44b5319047cfb153656a609424485ac551f5956926e640fa2291260c67339108ce658e285b695de445509509b244d54364b540ae531))))))))))))
(br 62
(br 182
(br 138 (br 92 (k 4 7 0x1234bd3b5554326b1f16b37) (br 74 (k 0 0 0x0) (br 170 (k 0 0 0x0) (k 6 15 0x12f2ee4fa5f354849bb1297d756a2ec3fad50a4488198e90d355d6c8b0cd56214f24a1335508b0a9a4fa8e9db12b5596b218f4d2c5ab19)))) (k 7 11 0x2c55d37d0f1799aa9aa0da492d4421562509922f2b2963192ae8fc956a47d2b0924a214d325d0940c428da2153284962bb2365ba0eb58f925a8c848f9495561217e952d48da069fa7695a6eb990890ae6222e2a13244460650636a512140d372429fcae9aae95da0ad632d9))
(br 174
(br 146 (k 5 11 0x1be5aa1253d8526ca4d84d5594b5a8ac4294b92d6f2588b9b2a12294b5a8aeccf) (br 140 (br 103 (k 4 8 0x162b5058cd60649a6f152468ab6509) (k 6 15 0x14ab12d450d2b9ca1281a4240d4344d2ba3b641234de06b5224b152c83c85096cde429d6a49a0e41db2449226496365046cb737e6a90a46b58192627cc76c912488c72cd622370324c83b654b15)) (k 6 10 0x162d933d150cf9185f992d99582fd2ad93562633e0f4909ad85598a8cf29d6a6c8c70ded91b2b59584fa7ed92d66e55d4b4fd1533e0eb9)))
(br 206
(k 7 12 0x5dc85755a45299ebcce4172859a92aaaa43151398ca428fa6ed91094e64a4e6c2b51695a85856a5caeeca16b212cb098f909678952e4a51214ae324a972b56c921425121195c56a52aaa4ac0cdb0a58c92a5e573350b522491356324ac862b4d)
(br 214
(k 7 13 0x121125534894de42b4a722851b4854da8a32bb22e9fa2297a424854d9b96948d11486564e6265d55558495903b790331ef34d8cb644656a54606232b58493711995a4683a6f4d6cb3ca6a4aa89b25348cad52590897a869bd36131f)
(br 222
(k 7 15 0x814257d4d490a2a84a548929a48440c56aa53722b92ab851719ca42aa8859a8cf07f1dccf5a8b8ad5216a97252c548486dad4a58ade49aa12b4a42890bb3260663a562feb5324892e642d9a6c645346d6ca124650f28ea6ce46cd444ad424a963094288cb65514854b490bb2c51f90842aed0929ccf9c89fa129ad44a8c869b25)
(br 230 (k 7 13 0x1152721e62a6c9358f8d983a56a11b284a244dd2b9c8d95869a9091f4aeaab90cf9c94d90890a6e4de9b39505b284d2490a128a93f48d154292152890a72bad94891aa449264897250a3eb2c544456a52b3c29ccf31cc9529722cb034acb2b13215ab669b19) (br 166 (br 146 (k 4 7 0x5dc24d337d0f213790b95daa321) (br 164 (k 5 9 0x2569fa1e4e519324c78192ad91194adb28f9772126e4a9ab09) (br 92 (k 5 7 0x1024aa6b154e447d8e95b64364bb22b418cb0b21) (br 74 (k 2 2 0xd922b55) (br 170 (k 3 4 0x1429aa14d5) (k 6 15 0x1038aaa2c2b650905fd3744d7653ad4c9b2912424896784bd89505763b8fe67ad4b5a82a51994fd714856a44b562a0a0ad489244a55b99e649415dc0d2b31c29d6a52c85b319)))))) (k 7 14 0x6d6cce5514d46fc848cb22b0aa2aac544654a48837d8e5f97719589922122ed2b40d099cd248acd54252535455215ca142cd0733d1f45562449225c942d519e8f891a37396c92b2e6421b2a12c4b98aa5410a52c8576ba92143d4e4ecd34dd098f99e0a55dc6c58b7d0929ccf9cc944ae7288a6a5849aa5739565215c884a72bb2c488b3c84c7e4ab5))))))))
(br 54
(br 174
(k 6 11 0xc2b651530a2c4d938afe9bad45a9b22d44d8adb45b4356c858b649338aca2c4351362a850649836d42a24324bf6ca0e67a549ca92848cb304b5a8a32305096797725)
(br 190
(k 6 12 0x364c11326fa94d52d4950956ca4284d253109b2526aa8a2284a5642692089c4ac2889ab152ec90a071f98855976a11216fa12b1264c122e4ca944cb56324264b6d)
(br 198
(br 140 (k 5 15 0xca4c8c12c56b45c99b6a4a8509a8992b19e8fa2b355a565585454c5130a44db6a4ab5) (k 5 9 0x14545539095b691f45513310c4a9a4ac850f4c8cf84a7325))
(br 214
(k 7 13 0xc93543663e67a546c8d94269237d09212b52569ba3ebc94984aa2d9456daa105dc550f30521264294a1324d58aa4260b7edb3108adb69e4ca2e23e26cd56523eb2d151519e33e2a5d9b34d5a8a6c55ab190a8a8549465395d85ac25494e59e182c490a5aa9b215249bc263f25)
(br 222
(k 6 11 0xd916a213355956267a424d565484a56cdb4848a590921a8a9b2512a2146c96267c2521b694a92d242d5762ecd540e3f31)
(br 182
(br 146 (k 4 6 0x15148446e431f095ad4b184b3ca8a42bb) (br 152 (k 5 9 0x2ed4712a5288946495588c396271254a15a9ab1522a2d6071f) (br 164 (k 5 14 0xab2dcbb06ca64df625614a8b2b1095589c5190cf84b4abaaa2a2a8467b24508e24aa42a51bed5) (br 74 (k 2 3 0xcf364b1) (br 68 (k 4 6 0x324993326ca12a8a84a2a2ad5) (br 106 (k 2 2 0x66571) (br 90 (k 6 15 0x45509544c4d1467a3e8a91533e8a4d515596422de59614bfa6ab21b2a10b19aa4291a0c1d1d8df4be6e22b355362629475264520b3455646b190cfa69824c9345954733ca2ac481a2e90b663271) (k 6 15 0x28ab132429b215c69e8b8e2a52648c932115d8a146f96375664995e66a8891513565ac89932479a2aa22c612a11325888b94b19265591e4d9545095089a75))))))))
(k 6 14 0x16b37c7106ca2aa12328a9c46a33c9bb649ab5026b66320dab656b19388ca850bb6156a4cb5413319195a942a246ca54264956c94a6a909678a5224d548577492422d5773115134cdf4857725)))))))
(br 166 (br 38 (br 90 (k 6 11 0xdf2324a942989731f5444649528606284b384b3c29cb914acf8c95d31cb94d469bc9424ac5436e32988c72cd72bb0bf4f8e23494a5c89f5092ad9) (k 8 15 0xbb2062dcbf4f8a8aeccb6d8a72acbf4958ea11b28a99ec901bcaeafa9c998ca4ac1115509263649351860b1cdb538bb47d32b91be848c12863e5c84c942bf32ca7146c12e5b2304a12e4d9679212e62a951762159e2ed2f1a68e284952e5b2bc860942958a97429e3e49888a562a67976454cf2ed4221572652a22ee8e48545305038f8c1679490cfa4a844594eb92f2b596f5e68253c65b253c8cd048c92b5d18e60976a737e2aa518e6f9252e5762e62ad5)) (k 6 10 0x52b3d1f1e50923ea38cf2e52a34cdf52a242acbf3052a5c88b29e32244b6a84410c181a42892e45ca550a40cd30d45b606a1254b95ab644bca73654a50542284b8aee979436d5a897d552b15)) (k 7 13 0x12a44c0cdf424609035ab3c9ca4267912226a5356929ba4abb0bf4a895528c2a9ea1ce541525212f2a3cdd075c9034ad2334c972ac1ed4181a7e9ca94295692691242521b6a1632d919234a12116c4a5e29d37a0aaaa50af9b67b62469506066cad63315)))))))))
(br 138
(br 74
(br 146
(br 109
(k 6 12 0x972ab332ac4bafd1b14d5a92e9ed044bcdc33ca75aa8c4b8fa28d6aa91332f58251c3c1468d5353da08bf2e6aa4cca387b1c14e51d7d925fa3709)
(br 139
(k 6 9 0x43ca931c37e765ea3e37d97232f6b597a65923504b11d46d9d89da4d9751d1f28eae9d686d306b33d969d97a17f7d6749dcf6831b)
(br 144 (k 6 9 0x1621ec692c6bea0b4c5f8bf5353da08bfaaa1f1318e31d13aa93d5368287c2c42eaa5f98128d1f16285d7da634e6f33) (br 159 (k 6 8 0x27b372765ec8c32a0e9ec4c91a82878da83b2c4eccb2f6471b08d20eb94f57a4dd411b507659071b4a7a0f332be3ad0d1bb294557d554e4baabea6d0676d3) (br 99 (br 184 (k 4 6 0x2833916aa0aa4c942464aab5d) (br 189 (k 4 7 0x4eece99c8c99d7c91a9e99c3d41) (br 194 (k 5 8 0x2175d2ae326bb2317557686a2a72a7c3caba7b41) (br 199 (k 4 7 0x14330eab9614f6bb232468fd7c35a63412c30f) (k 7 15 0x50d3b44c40a76c4c8c85c6c83a6632cc49633b9185fae4c9426aa4461f5d2ba4ed570b92a51a5aaa2849935d919091925ca135d536aa4bda92fd4f4ce1e4f683ad266aa93b17e84ac35d919398794d55e83a32ba59d3b47e4617f4353d3387a8399))))) (k 5 11 0x1a6429168792e7916e42984912bf0916191a6ec109b3f962b5))))))
(br 152
(br 158
(k 6 13 0xd9047a5e6f9977369aaaa58792a68361050b52d340d52ac9215d4df6494b4bc8ba074157db25d2668b91faf947a5ce485aab11)
(br 94 (br 80 (k 3 5 0x162d340c79222b5) (br 184 (k 5 9 0x3658918212d674fda65f9e445a66539be1a93337cee37e22c91061dd7f69a366d966b5) (k 7 15 0xb96992e55d5430a1e792fcc6afabca865fa2ec92666f98e4cc999735511a45d3b40eaa1f2aa99815a61bed355899a266da2281d556a5f91115c5b9be834ccdb16e889be979b61f87899b04d32d4df9befc27cbf97355699114be1e304d39b97e1a483cbc9f6488ba1e64916c132c8f29d1a274b108330962d921697963390fe4e89a40b24469a56a871824e98e36cb35a8b52adbf57))) (br 70 (br 198 (k 6 8 0x5891e8dc0cb5206d927e819b68b853b2ca387ce4bc96616b0332cd94391740cdbd288b2d4bf43eaec1) (k 8 15 0x29c53d16a0a665a94ec7196479469f27e5396ab3060a2c4de9e61be8589b4835a94e5d483a08abb051199c0c1fcb15a94e304a346e66a0b6c699666dab623ca330606999418d8cb09ec117ea31968da1f831720e59d0345d8222ca7659175191f18247a370318ecb438a745d035085adad794ceafbd26631cafb662e31d1f1462e8e28887160a2ca08b38b88f30606305b66f1968d91e51a224474a36986fa32ca32848753eb4aaa2287a6e32d1143827b04610fe6c962b5ab961444db5d)) (br 78 (br 174 (k 5 9 0x21d725895285174712d40f4295c5a6aa8cb29ca36496ac1) (k 8 15 0x40d29152c78dbc2d95712ea2a4b958933cfa366dc5c41ecb210ba325412a4b9608e27517244a528b94e6f96b352363250f6385cc5d33196838c2a0a168b1bda60ee4dc0d174d5be05ce152181a3f3907741e73890f2349c56a2f2a0b4c54b2438ad5837d2eaaf9b62d4c94ccd330b5523eabd7cee0c26086ab91a4792a6e64e4c91e460aa5361a6c11c5124cc64c5cdf304b583ef45188dc5d034d5a60c28523665ce47163864c0d1722eb8b2297e75356f82e4a9beb4c36e1e9733a40b2583ad1165a99e19250dacb545cdfc286f9370f5572e2a48da5e6f996e62d4831bc97284ab16a6fa2ec934c47da689a175f22f7321eafe14ee2a4711a6c1448d352c8fad60f6d)) (k 7 10 0x6c9821ed04819b642d7d90b24b89b288a0640d11438d9abad4d4a4294b33550d357d0f8b9174593743d796f83887a14a237d144c21dc8db64308d33bac56a1527910a364e288b24444fe268c258ad6ba6d)))))
(br 158
(br 143 (k 6 9 0x8ba6ad336c40cf69ac6d112061434129681ae29ac8d8e296a1a469dc5d0969b2c1969dc5d3540da640e1246d6ab7) (br 131 (k 6 11 0x4842dd095e9966ca774b242a5a6ad31174cc2d5b3214d4649426fa126cdd4ba4d6c2a6d0488a429da735f) (k 7 15 0xc936499996a3935a09419797136d03aaabea58c74d647612064be6b4d13540d522bf3540db26493f5c5034d6b2206a32971b32cb7b09741925d6f996a6c8442e9691ce46caae6da0629b032f53b207575b9032c245d099ca9ad365917126b307635996c5937032073344d3b6f85b997034ccdb42e2236e5f37)))
(br 170 (br 143 (k 6 13 0x63ae290a0cd936c64c7522d51818c92fd37b889d192bd8b8cb90b052f14b698d333e42659b70705ec5da634e062ac8b5aadd11) (br 131 (k 6 10 0x4fcaca13334e4db16a273656057369c5c14faba12c7ae9b636d5b32e2f290ab89a9616399ad49d266a5a22c737e162737f14ad928da644d4b3259721) (br 161 (k 6 15 0x2673f133b0aa29fa729db0b032675d2fc624bd205478b9775d606aea5e6d859b077d6755d536c2252979b69bc29172970336d121b69fa746ddb54d3291736d7f37) (k 8 15 0x2bb2f48caec8437d2f4e994609464bdbe65dcc97a46a88db5765237d7f90921c2a24609be4fcdb97a7236e524fe47610c163a426dafc41a66129b628a2e16f032f52f2666fc8488c5cdb1be9792f32d1a32cb32dd4642e2267ea53626c33d3649a754d3285e91ac91a488ca4d94242897a46a228904b184cf4e9970a2164d9f481a2e6da345a9be468965ca22bd1b74db0897a232145cdb5fcdc97a06b8a7e4462e25e9d222bd576434f)))) (br 131 (k 6 11 0x1175748fa674b13947da66da9685d7c32e2e6dacecea6a4cd2f4d6baa6894a5f3f23659997176753553543410b5b2d1f252a6a42a8dcda634cb55590b36d7e6488fd0cb0d2d3b42ebf6d) (br 137 (k 7 15 0xa08d323582771166f982892ba5ea42bf2829197f390df1bcb5468ab34d232fcfa5e81e4d95348240f3a40f1a5f9f4a69b4548d9704a9536068d17ebd50d842d672ba9123e91ac6aba5e8bf31a8d574bdb0e143b97f6d) (k 7 14 0x3051153445e976d296a0a2460a2373156bf146858d342cdaafa662da6d2354d3286fdb48d0ae7d13a88e755d2f70a29a85d3d73208c1444bd5351242d7f3705aefaa6d053381ae25066a6d8cf23488a9a46904bd2fc5a91736d1a25e8daea9a3e97ab99b9331730342d4b4bc306068bc7e9f611419aa2e8196d2354d282891b6bf9b891a833540cdb1be5a8fa5e8a691a412f4bf50cdec343)))))))
(br 106
(br 140
(br 129
(br 90 (br 92 (k 3 7 0x51ab29adb53d4b521) (br 56 (k 5 9 0x1b445165992f49aa6e870df9aa829ba5b130973693a274bb9697ab129a5e9bf21) (br 80 (k 5 9 0x46d5f51c1f49db6b6a8304eac5077f0f25190e5f13b37236a391713) (br 50 (k 4 7 0xbb23c972c4484f23a98258a6c20d629f) (br 38 (k 5 9 0x8d2741b53db8a425e9e4235461d53e52964c113a61) (k 7 15 0x1365d9467d0c23c88da5aa32c49b294b28308b21d663b91e589364b8ec4f5469093e0daa3484fa5f0a327c9d4189daf87d274db130c2608c1248a327c52ac4b21d1463b8a3235665893617658cd46d13941a6f71484bd3e8a44693e589361b5212f4fa3513d615061d8428d29bd34bd0f29bcf58d3e93b18c7723c732ccbb898be41)))))) (k 7 13 0x2c45893abb3042c4bd2357621ebb4e897235825b58e7d1725893a4698e60984b5972608c14e942304b751a2c9091307dbac8460966fac689d0f290a8cc79e84e9e489284c1a691b41025d169f5c94628ca12756628cbd5898e4d8b32c4b9608790fd1b2856edf1621e4815b91a5e98309))
(br 144 (k 7 15 0x13d2f56a6fcec6b0df9d9ed9b16b7b060cee9a27649d34da2833b2153a9ea3e5eaec16a2f64aa0ced776327aa7926a089e97b7924d87506274b29eb98a725cb95e8c737efa2ecdf31e7a1834f4ec2c5a9be3b93b6390a31c7742f1ec086fd357dab8b529cdf2e57b231725193acb) (br 154 (k 6 11 0x1825cacc5ca8c348b64997a4eca7638bda5aec5d94e5185a97f3b24d1f13aa1598bb5ec8c5198233ca72ec9f28d6a4ed1b2edbe4f6831314e5d8dea0a12cb) (br 94 (k 5 9 0x42d2320d1b26c4d94ebb05aa2e268da964d91321cb113a7925d3d5d9973f) (br 79 (k 3 5 0x13f24c9b2cccb) (k 7 15 0x13b4b56a509645293a4ba1244ca6ced2d5a9b41649b9d92650a044b47db393f294b5274da494351953f1746d27e7d35b9d16a50b1b6d2dacea7492a7f3d4096d51d4b5bd6157c5a93a46d4367c2b1c8d99689851c6d4b1270b21f131425acfd8f71))))))
(br 146 (k 7 15 0x8796469424a92e43051b2c939ccb12506f243eba43c96aa28da855d5492328665a672d84b1cc39424b8c498e54a736117b51147099189ec8d13af889acf8748c9741d5fa095b50ccb9b8a332cc787cfc2fc9b28e46a184f6a32d4c5418d90f31d97170c131d415f89eccccb9ba1f21) (br 152 (k 6 12 0xb543d2d11b5912d4f56a46a1e2cccb8ba6a9097ab9053a7ec727b173045ea7e97968bb4cca345c41b2d0b878c15fa248d8a7a672d504bf63a6a25b1b32e2e44d332d50b8791b42dbea1) (br 158 (k 7 13 0x161277412f463a7f234b4bf031cb9ae97b2d4fd1a5fa2440cdf9aae29fa845ca665b8a11bd522f44497323102275665ea5c59afd76243396245089a9c8cb6917aa913581a16b95a83dc0c9348d3b5ac9b2edbf3717e5d96a48c9715226d6aa181844a82acc0cfa22ea92f57226e5fa24a92e66a90c7c44d5f42d6a224b52e57f07) (k 7 15 0xb537cce88d328691e4fb130fa329122f45e9f4659b97e333132075d206aeaa444cfaa683286b1396cd5172f6c222e9091b7d574bdc290352d3b4cc51b2d0ba792342ccb19d234bd1f6c2329125fb0b13a1ae4468519631759d3f4b54d5742c6c3352fd736d09b5a8c116b032f45fc5d215cc7c5cadb07)))))
(br 94
(br 92
(br 111 (k 7 15 0x53c652e14f194188b4688b2c5424659222e1e91a6f0308f22d3a5088f14ca1588c38de4850719284c90ff374fb2c3c93a5389d46a4626a8b9fd422461aced5b23291c6c3f4b8a145acc1fc8b4e94a0fe88c6d5b48431cec8b2430b4b89d484a521d9647897a74a15bb4c59d214290b69a6a4bc330d39f8764fac48726e8ca0f7b16691c85354b88929d16ab) (br 99 (k 5 10 0x4992e53953251b69ea3f11236859b633c1c9292343e2e232879b641a7493285164653ecb) (br 108 (k 6 14 0x42c5754f4ce5e3491e25e8b11f45b4d23559268193eb71a64f95685c448bc6c11647adc9325c4b2c5a68da1707) (k 7 15 0x852dc87a424843a9265892e54d7438a7288de4fa1f579308aea0e7db5871215391615353daeadcae8fe90a2685c1c9ca178726a8fde51121e3fa7e81dad162c49342c5094a7f59d0f1632192834a5eb71559fa14672c298a22aa9079fdec5b8e288c842dec29ea2242cd66619683a22932fcb30d249ade2ed3))))
(br 80
(br 129 (k 6 15 0x2c612378798b94e4593a4888b8fa84ac57654a26cb10e14f19589199e849dfc4b2e644a62b12c28d13e58cf6260a765ac5134ee6edf1311553e43adcac9372367b11) (k 8 15 0x85a270722683b2c859769da363250f89b7c4f8ba9796252c4494e9f1a4c28fa92aaab12585729aaca7c9199298cbc4be7244a12acac67a166870936fa6713212b14688dc948dd6c5f11655c4cee34cbb32d3b46e233f0a72d62637e6e8389da3637e261f09da97851f562b292c4bd956f8df3ea1235045b7e26778c85d4e489ab29797ec2d8511bc8bf0a78ca6f2f1a59b26e9f232b10ba5f8934f962131634b4467a174538d471446633513e2ca4fd650e2cc9f13e799ea962365752cba2465866e98b2d2524b1b23d07588b723d7f17))
(br 68
(br 158 (br 136 (k 5 9 0x85cb55f1b3552fc4b9b263b246da173747caa99707) (k 7 15 0xdb57c84c2c229b24e9a48ca12b1131ae86dc66e32f2333512f42c692c49b8a74de32496f86fc4c838d92f27c695b8831bf1356e0e14edf16658952d32acc90798c9a637ca755925960a78ca632f2430b27d4a364d345ca74cc6b8910325ebba2ed35ba3604a22cda45c9284b4c2494e8d2ad9640c81cdc9686a6ccc5be25e8fa6ad32fe0f6120e539096589f4bd6e8d8c76f85dadc90b7c8e36d934d)) (br 170 (br 140 (k 6 12 0x19623626486fedf29eb588387d875e4df53efe5fc9641c6db2ed28b046c4eba11b13134ab6fa9e7d0c13c89664906af9b632d1aa7) (k 6 15 0x565929695969a1ec11895f55d42d4521097274d322aba792b2d90a6ab9074bd57428ba32d2f41f1243d2f609846998e36d826c9dc2c5be0bfb8d752136e5e3660eb0da48b96199a5e53a34819b711)) (br 176 (k 6 14 0x3bc6434ed22891a9697f20d134263235117968a9234a22535d0d320d3e5996255b7d0929c8d0836f8d6338515d304d937e2657cdb9b94e7d) (br 188 (k 7 14 0x10773429cb327cf2a5a6e46992c12b26dc445388b29cdf388b4d341a274d9244ba1169f26ca736d83190cb37c3e3b8960da6db2cdf388b732d0737e9a3246dc647760a239d00a37f3ac488d60a23850bb244215b9be839827d) (br 194 (k 7 15 0x8357cdb12e6393a57cdb609b2c90bf429712e917c49822fe232d0db2fcb18b94e8d2529b8b7304cb61d162c51355d5948d31041d0ebab8aaf2f4dd3b514899969bae2a2cfdbe20d2f36d4e675b13061319) (k 8 15 0x468530e592c144490a6abea5221e6ca0799aeacaac84e92655b7c6ca9c35c489b29cdb60c643272e8395936e22608bed655125ad6a2369664caaa3895c46a14e6f94a7113a6c9225d42497999909b6c11825745d22690d34c16fa12358ced4b499296846ae26da0ec14449ba92d29a8c1aea5a37d098c97d734ac9b7110db9ba9687b042fe9e13545d36ba063d379a38a75be31cd95389f26ca760a131926e449085d1dd35979b660a222a28d9a7691b2513246a5f86596e1f12c775aca708b0915d97a0690b7c909b6c120e608aecbd032c5216f935848d6324cc90c5cdf08332e9e9b9be4bcdb5398151613190ee7437cc19b8b73044bb7e2636d4e7d))))))
(br 62
(br 140
(br 59 (k 4 9 0x5baf2b59bf1306993cb71a6ba2c67e909b725) (br 158 (k 6 10 0x34d033642c4928b7662ac8e22cbbbfb7d4b15d31cdb928df89c6c11dbe33aff070d2488a79793eb7) (br 70 (k 5 10 0x17c973642c52f51d37ae8bb46cab9f8b181b7caea7e6dc1c1c4b34998e5a92e1b73749536c1) (br 180 (k 5 9 0x29d62ac9354de4297b7c27e0691adc4d9225599771d1f4188f6d8ab2949a23cdfbfc6cbf9b707) (br 37 (br 191 (k 4 7 0x8f22c5d8eab52dc498d69f25ca7) (br 224 (k 4 8 0x5a9265994f0b14e571264dd3653ac43c9629f) (k 6 15 0xdb559664daec6b364a71379b24c5395c539670b0df4948341c6b4994e4dac45baf24794e9f2729b89b29d6223cd94f923485394de1795))) (k 6 13 0x1210c441144b0a6e92afa9117649a04beb048593e4910689b64aea4222c911a69b2d4a725d82304912c49727e36106a725dbe26c9124ca727d6e838588b560a0e9b2dc9325c498d63aa7c6b7f))))))
(br 170 (k 6 13 0xb52c432d0720edfb0a4288903ac890de5032d5619c9e465a0eac90758672492666fa4689a06d908193eb52ad6e8398e659a49f961485072fc90d6490ce4f221739248d226691a265fd74db45e5325) (br 176 (k 6 14 0x4bc81b7c37ed248aaecb16e9ca362373f6f9966397db89b681a6b1322e9ac7c65a26afc1c2a4cb4253946d0b968a7a135d45da636d179b894a7b5d25f3f45e4725) (br 188 (k 5 8 0x4fadc16b7c69b2c4fa5e46c7c65c1c1e4d99babe5fc448baca85a6e5f93f45e462fe1f25) (k 8 15 0x1294e443c87ae8918bd644debb2f48487a46565511a4d4c2539968a24253946a6c34a5284821eba8bd6494cbd21a794c104534456a1a4a94e51a4253996e14545594e65a53cd314882d49594a539879594e646770e263afd072b28893749559849b248d3942497a22659bf370d348cab65a3688c7ca18cba5c1f5213eb746c23eb290a132511f111691fd2169a4655b2c9ba26beb7c88a42ac91b44cdf6c8472222f252469b9b284b7d1141cb33d)))))
(br 140
(br 38 (k 6 12 0x5294e8f32c20ccb5596a53b7cc104597e9134d3e5b87f2ed6a11abb24d562162a91a8b0d483982b522697b7d3a5386591f691dd4a71) (br 32 (k 7 13 0x4b09b4296240e1437d06659dc8d16a3505da354e31cb54f94a58c944951e6fcf432d1b304df6543e274963b8b123c931065aa7420d3adf12f5a90664a9c8dc286096e839bf7f11b1324297ad2469b6a7aa84f9764096259881234494ead4598aac4c5d1ac5aac53adf1a85a97e589b690a6c498d658a7cbf9b646a9c6998e3ba964a71) (br 26 (k 6 10 0x428973258269c945599959b7c3655659c243f97630562b519660abe838b12447f16ebb226908ba305629d5a8bb192c134cb5928235963b966b108d4e90720d3e1628d20d271312241b172f485be71) (br 158 (k 5 10 0x5d535394dd6a8494e36e4a8f0d9469921746d588d22acd9488eadf) (br 20 (k 6 9 0x7740c4b17f6543e2c49636cee710b531cd3304ee2585d98e60d745596264cfd1b251be29c832ce6d9defe5fc96242cb2dcdb41ed22ecd9304b11145dad4589d51b55) (br 170 (k 6 11 0xdf14348eba48e4220e066d92159cdb3bdfc65891c850336efe4b12332e7e2d4a76d89d312beeb4b1ae8df81a344856e485966da0f69) (k 8 15 0x53a14b1204911dc4093abc84ec4c872c5be2ac912756a57d6936d4e710b12ec9d5a8c1538b1564ab957acc4c41cbdbe2461232ca72fc4b1dc5a642af96981a6a6d849c0d2136c9636cee71ce874428f25a8d232a239c411075624fb8229cb19769194750e3689d74458444debb7107487a36db2c689c86fe22c9125d09304df31c44eba9fa426d9fc639ac609a6931b690874ee226a1a46c725aa6a72a2cfc44dbe1fe368792e848b325d76212836389f2d4b1608bb3046908d751b25)))))))
(br 170
(br 152 (br 108 (k 4 6 0xd320e6fccc41eba90c2d1313703) (br 100 (k 3 4 0x1824da9c75) (br 52 (k 4 8 0x2d52d16a7720cd32ac9ca345aa5b69) (br 156 (k 4 7 0x1032ecc110b4ce9e584ee8397e79) (br 28 (k 3 3 0x2744eca4c1) (k 6 15 0xd32d4db40cb0aec16a7916a6130569ae907ccb1e6db0a81a2e5fca42977329761266a5d3d072fcf359)))))) (k 6 10 0x113cf9033913f9cae2b0e242fcf2acde4469a4c908997f3b26f8f676ba6da2f291b645cdb9499311))
(br 176
(k 5 10 0x12d0c1bead228a5b851a65fe7425f3f56517576462d57e36e6e217396265b25)
(br 188
(k 6 11 0x595715145779ac125e6dab29ac4489ab6b2ce452d754be9e8890f3b89d4d97f9d16a45ca74693b8512f484db4db0a8397f25)
(br 194 (br 152 (k 6 13 0x31cbb2d43130429d1a58b646c97d4dd6b390e46cafabaae2ccb129c9a46c8695a82a1cda46c872348b59cad25114f2fe7259cbf52d4f55cb26ccb45a9024f9665594ec9) (br 150 (k 2 3 0xaba9f39) (br 136 (k 0 0 0x0) (br 184 (k 0 0 0x0) (br 156 (k 2 2 0x4dd23) (br 100 (k 3 4 0x27cab29d89) (k 5 15 0x81685ad235756959159491a1f5910facb62d0df5a92469be658914469))))))) (k 7 12 0x2fa96d6571624aea6a96da4969a42c6d24696a9aca4c9082648b532597444a62acb5324ee4e4b516442962d94a4c94d8c72d57f9d169cbb52a7a0e29697a43692d29ca0ea7d953519288d779a26c94a74a52073a4d04fd64aca72b12532f4869e4bcdb1626da43392738911a690db5a8b14bd1b2925e6db253683863ce529244c91623cad57f25))))))))))
(br 90
(br 80
(br 129 (k 7 15 0xcf4e487273412c54d09fa693955c9d9889d535614f49f40adc53632438872eb225855bc1ace4654151820e326d1f49d56d625854d9e88760c96ac53d8f85acda7b2c43fa5a58a7c4b66a54d06271b10ec8b061ed41518519c4a75894d5867a9b87f29d3389b7c5186d28caacf66311) (br 139 (k 6 11 0x495551be92a3646e628fdb448cbb46ec241f623651f9c91b8893b46e4b3d14f4ce36a5a46276b1c6c58c8e4a8fcb431cb3205359c8e29d) (k 7 15 0x4f5622c5319ab4c36935269353ac4d0b033cfa36a9b6189a3e8392f5049f9e9119884f91ed322c40a7a3aaec9b9faa49d0424da41c6c21e3689abf3f3d89d33e0e22c3ea9a4eaca8123645936875188127dbeb304093e589b47d534b3dc498cd5114289f2c60e23685a049b27c872c5bec7)))
(br 92
(br 78
(k 7 13 0x36cc745c6dcd52110f6da3691a16485b931d359d9074670228d1342cd30de63b6ee64e5196254d1a6c1b29dc638c16da2e9acb49ca6a1c53526b398d87134ca36f8b311b9aa8c4391651a6edb2632160c0c3390319e3620edb34d831f)
(br 70
(k 6 14 0x20d0a81a226faec7f36457481889bea723cae906598b23694e6c8fe2cd0b6f91e9f10323d765994e971b64fa165d9b2ab0bb2aca74290345d1ea9)
(br 150
(br 84 (k 5 9 0x294cf1fcc72aca70ae978d26d90336cd94f956a314a53946672068ba6a8f) (k 7 15 0xdb2fcfa1ac4d1f29f254c44d0fa2682d16d5191e4f9d43b5d2b292a620fa26a9498d954dae8c4074594f6bbad02aec292a7a593e892965ad1688723c165b641a7cea18e14444833d8d94f8ce6f8416b50a478750fe9f4bc7b0853a95c3a984bb5189f2cd5631d2e6d0b327d032c29c982c3b6e322c2ce9f41d48f3ee444d2c3858984fb063f35))
(br 158 (br 30 (k 4 6 0x889b21660690a8cae8eadf) (k 7 15 0x1b23f9024193e5592e539ec3aa22818ae30976539b2a311190a6a4fa2e28d4181a3c5384a228c2328d21766d3c8eadf09729cf6445033654625dbe1d51e0d0a91e49247e721dd1f9284fcdc85d7e221d11f888908b2a51f490e14a99c87d1e4a923e9a4d)) (br 166 (br 38 (k 4 7 0xdb0fe6cc1d1347c4ed1f6d93e63c6555) (k 6 15 0x228871ecfabb25e2ccf6a08ff3b176691dd111771f0a523ca35da228f95c0fe851dd11909b70b1b659b3c32a32a72429ab64348fe8593e2b99e6c853b6cc711f445762b94e6cc84fa3d)) (br 174 (br 38 (k 4 7 0x7d232aa91936a158930511) (k 7 15 0x10b6d6256119e6c9251110a9da232508ab28b2350fe24abb15c611fca7428bf53c7741e766c8df2469da831b53d434de06889f4428fa07b428666d40d115d87d23c5daa49f2b8c21f5b22a4976794e1d1314650ab0855a149f4ee4a88837e066c86b6119e8510a5992e53b0442a7725444fa2d05db6d3f45d03518a35f98e5983f8aea34588b31cb34b95640d11364c14f94e3d)) (br 182 (k 8 15 0xc14bcdf0db4ee6a1893990c65431a66cc1c42a77251824fc7c1564ba164a4bcdb11e55952798d8a925cab838976f8851dc752ec37d439fa3703519b447d4e2151f40d761dd1f40cea565b226292a3ebb184cf0ee8f90a75368746d97e83a324ec85928c18f8459e4bf36c9d97681a8cda2d23e6ca06188a529ca32ac9f9085193edb1b33f1464fc5d031466fc84da3d028cda54a1c8b22e81a3e724bd0b146ac9b50a23298ab26dc49824d) (k 5 9 0x1592fd5124b851b46fa7288a0e8f90792c842164a83a3ea92e644d0747ec335))))))))
(br 152
(br 56 (k 8 15 0x949933b1a467561419b7030f2648d3113641653e3da1647d115d89b27cae3093b40d1f2156227c4bc0d176c826d76793249cac48bb673a6d09a888d26c91f444851844bb6481a3e429b2b136df433a9089b3b8ca724e44d2493b4e4f218297a0f214d49aa04d246539574323438ce7606464795f63e9d19225e92aec53237572c903444d91646d94c589b35724abbae8b1184d93685193e5729d021118198f5d206ae96481de8815753a24abb14c6ca223650e5dd746c93a6dbea3437d76298d91641d2c42c97431c293a1b3170b2649b385368db55492d64690db3aab2a594ec914bacacb19366ba52cdb27eaf916598596d974ac9926c9b434a76e32d) (k 6 13 0x13743c54ab32d0c490a9cdb5850d4da40cb331c60b6e5a61481db55d468b8a43894e67a5649ca6a60a75bd1758d10336db12ea733d206639b72d328819b65d0c72ca148198e6da43393049b19))
(br 158
(k 8 15 0x88cfc8fa231711f64a729ba832136c42e225748127d6e979be6d8a96155d31cdb273214d6262b245e7284cb4a0af2348f290cecaca1311928b48f33b365118389ac1cc2a428b88146e6ab78f9f4369b6c28fa205211b3892069aa426d994204ca4126a6d8fa90934ba2426d9025d0812e9f48d1a8c491f1b37c6ca3f072369791e839be352c8591f48da5e3291e31dbe40c6d5b9776226b3b1358d9be5056f031358d96f1f3669a30a3e8b240c0cb331c6ca068fc84db9c834e426dcec63cb64b19)
(br 170
(k 7 10 0x1175b4a39355d11aaea05210715fe5a4e93f29651c0cdbb88db214d940eba23ea71fc9fa06c2a355d23e9d4090347cd923e9d5764319199819b65b67e36d3fb8b0a40c81ae89fd349ca7f6d5764236cc745c9da228f98e8ba0445e5296a335d23e88c864a7d)
(br 176
(br 140
(br 50
(k 4 7 0x2266dcd46ddc45d27eb8a6b2d0cfb8a6b4d)
(br 56 (k 6 12 0x26a9ca530347cd923e6c9033666b4d135204d93e8f42c6068f9036cb3a6d09cc0eda8d03eca4b68db3548e0640db35d1666386a9289f28c355fd693e8b4ac47f364da6146d5751b2d) (br 32 (k 5 11 0x2066ccd42cabab8aca55d4f9aab21acb423c813e86aaea3440cdb4d4fada80b4d2cb25) (br 26 (k 4 7 0x29aaea5b03206b325a8fb6c5d962c7) (br 146 (k 2 3 0x12d55d23) (br 20 (k 5 8 0xb8903366ba33ab2cb54d9a9f5b532a40d5d36cc7b8881364c12c66b6d) (br 14 (k 5 8 0x1032ccc736cc2b328d67420d8b36e066cd7467976538462b9b32d) (br 2 (k 4 8 0x504b18192d47db62c58e7d1033c9b49aaba3d) (k 8 15 0xba528d242cb54d1626d0f4aea3447cd9a6971969032ccc736eda1b7034b4d9ae8db2c559368d9409035951f29e63d71aecb497d366a7d33240d653666a40eba4d42cd74ac9b44596f34b8ed453e6aa29034d69a0fa91c0cd9ae90357caba9f3596e742068f9b27d236daceaba3651b5753952d5796e149691a4b46cd746ddc4a7aba96a9b351b2811b4fa5c76a1579aa52a2db55d1b28daba9ca96abcb70a11)))))))))
(k 6 10 0x11b2468b9b65754f5666636e372d0a9beada46e5aaed5c4cdb71f0db5766669c441f54d4b5b64b67e8ba2265))
(br 62
(br 182 (k 7 15 0x854dc9da3ed322e8fc8d0f11753eb2566a24fe732d2268589db4c2059b27cb19d9b3132770b48e424d4774b490c7d661633b0b6afcb51f6384a5b227d02aeadcac935ce90aa694b4ed3f51d4f9cc6c63b7c2c6be2bb060610b1b2374d12e4da9ac141c96c95b719) (br 188 (br 146 (k 4 10 0x29a97abb3b27c9db6c3bb1d214451f) (k 6 15 0x1212068fcd5893040ae4fa16811b606598c1639b640f82207774be6b4d206b98eeaba3e6ce348d14324690e7485974c1819b35d)) (br 140 (k 7 15 0x89b0ac88933530521183416256909f16451ab371818772050347db626f71655599f836c0c85e088347c91d3c919764edfc259466da9d131463baaf25909774be6b4d10347f32496e29a9b38d14d4e5415a559818ccd367ec2a340f22d66487dcc49429214d57f53d3714733ca79aa7f43819034bd216cd74699132ae6a8586f983355991b4e4df236b73060637cc163892c6c49576a3305b72d) (k 6 12 0x21454951c2902b8b6caba2284a72b8aa24ee9a5053953e5b3f13b47d11beb7a4473a48cdb29e918dab8d665a40c5c36eb28893794d74a690faca724debb21))))
(br 50
(k 7 13 0xdb48535049216de2070a33897e26b21dccf2ee9ac69b45a44b47d5f36d4e1a51f679745992181a3e29ac4c6cb729a90966c1ac90353458a9b354fe8633a7450d1b304df818b6ab3039f96637cc1639b72d18990854a128ca1469a9abea469bced1f444da1a47747d112e9112e2c2952db27254cfc91c5e5b25)
(br 182
(br 140
(br 38 (k 6 12 0x15d45c844fcd42529fa8b898d9be60a9a10e9aa272d9cc0c4e9765397ec7067a0d466393e5597e4d94edb) (br 26 (k 6 12 0x2066c89f23cf26d204850b44f936428f4679b21689f1e90b4d0df304978198e4fa346da0663cb4596b2968ce9d) (br 20 (k 6 11 0x4a440d03392078956434c94306066cd74678ae1687a5294e6cd348fab233a744e6066d98e9acb46da0618303366ba8d) (br 14 (k 6 13 0x6f94f03214d923e174592fd625d8ea6c9b4368b427ce23d038ac4da3a8f21d45b2d18e6155d6d842c6cc14e6068d2068fab2968ce9d) (br 8 (k 6 10 0x9badf4515db7b0a33ca4639b72d16240ade40d3f19d1a4e88d2765b3912d2e91a4eb0436d21a2abab28c796c9433ca723490a76df4d) (br 2 (k 4 9 0xea428cf07e1e90ab1364e26d1822d07a9d) (br 56 (k 7 15 0x64a04a5565b12fc678c2588622c4ee42a3e5bc9aa5359819036c9b4428d246d9d306066cd742c49b27cda27c5da68f42dcdf4e525cc892dacb463aba3054d4e6062079924aace1453a055d6da3481a3e31d2140d1f596b2968ce9d) (k 6 10 0x33cd91a4528ea5650a929b4368b4408f46ca075d206639b6daa523045b2d13e63aba28db662539536068d))))))))
(k 5 11 0x25a87b6d1727651eae8f86a6fac4e165a27e6d9b6e240ce44b5b7091b6b28d28bca521))
(k 8 14 0x691b6856055747c6d2e24ee7e90d34879234de76349651b50ab8a4243cd31a4c988d748ba9ec2848ece9ba6c9f875a9614bfb8859184b11249f9e511424da18e5f9b759aecb4b29b250e061e82c6870331d1f484674e971605395a65a1766cd349faba8d29a9d05f43cb7aecb46c9621b34d36867982db31e5a4853b9d1a86ca5a5d1b440eba5953996a34236a1c0cd92e80a035aea6a9cae25d96858cd52119d2d5753a36d3f1666c8c1819b75d6b51a71c2834e5ac712d9facc50ca32baa6ab31b9694d2b260cb676db13b5969b2192894d9559122528da3489f3cd3490a7e8198f5d18e51913616064952d535b68d0c1818d26c95929c81aeccf3669a2ec6133cd91564f9e4da0bb89ab3034d48d97e60b6cc79688198f5d20663d351a574819b481cd4c72b3214e9c49b19))))))))))
(br 70
(br 82 (br 84 (k 6 10 0x32cc123c214cb5d99e21cdb2fe2e1947741d3d458cb17f1723cdeb90bf8991e83897cdd1f41e7a1fc658ee88cfd17196db929f406fb0a9a88cf596184835191e23d7289) (br 174 (k 7 15 0x389833105fae66283a276d1111044d36662a18bf89a0f5520e2db11136628920e7d0fa6cad21e46d244492f2593646c8aa89b0a62ba8895e4c95a5312e864af3311f6233d091db58713d8e14ecb23ca33060628d03598a76dc642e56644496a1e9197e60ae4c9638b9325b630511185293e891a86c728cc13136d20e3325) (k 7 13 0x4462e379beb9262bca8437d339fa066d93741d314462f3d05cb1e72bc9164f88dce5515e5118b9b62cc8b27cdb3cc94458a327cdb92c6444cbf28c51cf58e28cdf598c14fdb622c7d4cca737e0636dbd2753d8ba0428cbf2323ea4a596383c8aa5959931494818b843976596d9315541f4b3198189286f8cb1c638fe4593a519a66facc50a4b171258cb6cdb99))) (br 140 (k 6 15 0x12d5edbebca82c711627248992df1bf995e4611bd8e849b49f053a26a13058e226a159a7a810c92e58e2e48959d745c94ea084594eb919289ae85c992df2ec6f424da1bea13050303) (k 7 13 0x12d2297640952c132454b633d20e9e90731c6fa0e4920ec120e85536ba45c8b29d5223d0737c6591e6fa0f391be352da9eabb4d36ae45ca5a20e40dbeb936845d8265a0eb91d4c9549941a696b06620ca1aa62b9369027110345e7a45d0398898a3ec712958c5c98a3f03c289ec0d174090732d52a1)))
(br 66
(br 78 (k 7 14 0x40c1152189a6e83ae4206723c8b729cbb3044f956a94486399922a0e458635d0b1aec5d214d4a95c84591422b1ca922e814d5433109ab7c7d5c98243c5b96d4528d163053e16e85a850227edf50424d4d5f682c3a9e53dc440d23a790344dbe44cb3abf9da0cd4a395f4be86a2a829f96598967918b92c4c19ad748163865a0ec71264d99265b0440aee4319) (br 152 (k 5 8 0x64c0ca94945c8a250a32929b41b5712d35d6396d556062c4bf8b9532d) (k 8 15 0xc74fc96c5c31d3536d174dc4b4a15366b1f3e92d081226066d9533726f4341edab9123484305b6a6cdc814b5735507163a06908b73045c96d61ebac748477182db27cfa4bc85c84bbb12b293e85a5e90d751627cdb31c27cf2c1538aec0c53b6ed60bb3066ab893748eba4e54f909f5b55544d5711b75d3ee7418e5f9f5465cd36831918e2c8da9087733c9fcb46796479548bb34e324b46d077639462057669c6479324e2164a92ba63a2e37e42549f42229ca7ec745cdb969218c9b572192c745d4325)))
(br 62
(br 82 (br 80 (k 5 7 0x233132fcb108b31c83c5ee245d02d917637d661628cdc60679) (br 146 (k 7 15 0x2cd1727cdb2a2ccb12bca22a09554dd0f5064240ae44fd17577524b595507324fd5dc49574b57d504a0e66e2506f222f2d55c4f65a4d1dd1fa89411347732d0f9093f48622a90a927cb14f67e34cbf43e2e40885a76dcdf53d90ce4369028b8919e555aeca430676aba5a304ef19) (br 140 (k 7 13 0x4f4819b69fa7a5916e83965134d9a6a7b2110347cc11dd3a594c29ecd4165821f8b712e379a6c11360631c9d3b84eb050720d2622ca1c0d3f27cc76cd749d926b1a16918ee4f966162c123c46d725d9824ba8e06146b91c430972b6b050763d3c4b4592046d1777181966305b76b0819024fb649d2ad6e1e582a7) (br 170 (k 5 12 0x792049d5a5893653905f9133744e424852dcc896c4c77225972fd4f50d3d446bab9) (br 176 (k 6 13 0xdb0770fe5a659266cc4c29c93366274353c658ee498f2889136ccf424d116997f071a65fa6a4d5726dc7c32d0747d110fc77548d31e5b289) (k 7 15 0xdb45c65c851108127cdb298535043a484ca4451236d7f370ee4497f131210f339445a634e8255c1ca08b22cf695c8b3b1d3fc48df90881d0521a690345d5d25d216c831d034b46f194bf25e82a9242791216992ed92e8909b249a068fb4c972acbf4b67211769cdd5f2acbf4b6233d)))))) (k 8 15 0x22e815c4b9aaa2a4ca21e9748c775770a969556152d448b9a9eb32a4db2249f5566e36d17485558f88fb4e0eb90bb34d665596e24c4121d8e1be9cc0c9f10e8393ec716f215c9211dc9f1bec71091866a8193e5c53536a427124389206be8da9f90337d0953e6a53e43395886396641d02d3126408ee59a5d831912154a3228236abad4ae5711e5211436924250c6454e24922069aa8440d095b91ea9a690314317486733d))
(br 58
(br 78 (k 7 12 0x15234d1641e66378b75389f31dbeb909f819669085988a9086554b4d72c12425d10f94890b0490ac6324652111948d0660cd5727118e9a8818de6d0bb3545c349925c9dcc7206ea5485d98f35204e2a1) (br 54 (k 5 15 0x125119659b281822c876996ccb1dd2343c98cb5199292d32622b9134638ba4f62231e4aa1) (k 6 15 0x324bf0b319104711344851226a33554940a9484bad32fd11325122ca324d459205425a488c84815c850c45194949b3d1192e52936431e4b99134b22fd25174b0a22895487a134a789a53c666b2d)))
(br 54
(br 82 (k 8 15 0x4dc47e72a8d355d4449c8df3297e8f8ab2fe0f6d0549b73741d13b68c745c44d074454d9a952b932d845d9a663ad240db264903e0a6a2c3356b413fad8bce445cbf326732153496c45733d16627ab12fe2e639020778ba7e88db7329a896ada3267a8397f39267890df45eda9ea6aaed84284c99e94697c45733112d32662222b94e4c98b91714931228c22ba969933144d076f8c945c4518464b7ef237ec218f170b958a5edf509c423e65ae5a65597e91a1e34d2343efa47ce231cbb0bf6393e8b9b6b91e4a9968c727d7116294c5d43252066d8cb41c8f12140d724849a8b1869e2e42cdb4611724d1c6ba20e65942c74846396690b4e4b19) (br 140 (k 6 10 0x535891c5395c942b5a2c38858b1c599633516303508a11254d1c481ce4055c9032dd92df0c75099309) (k 7 15 0x14d29ac90c72a59d45d034d6724bc40e733dc29774bd65bc84db0a9ea6b39b689ae7458994e0a6b3d1359ee15790451753598db6ea42d03a6a841e4534a43cd756230916449c441e7227ce2545214e51f41eda4dd4d5d52119254a43399e831d16999174cf12492961dd4f8794f9bce662b9)))
(br 78
(br 80 (k 7 14 0x51a0ec7098b7c7128d8f7110e588b1ba8b331c8bb8c0c16264b1c8b1708c94d5667a5cb7d09156d3598cf13958ace0624c872ad164f531146931bc41ac428d728763cd44653121c29d098ca7a98a8d076385994e84c653d9a8df1c45b9777742e065dd658ba04659095b90983972a9) (br 92 (br 84 (k 4 7 0x262c141c22916678d24fb2c1dc7945da6b7) (br 154 (k 6 8 0x9992419492211a669123418df41d2ee29c49994e6f93f4d0ca1ab0ab6a5ac114f286a7acf418caf339) (k 7 15 0x58c0c5536d1722464a0e8cdb464a069daaebacf4115955f4a5154792ec8ca0f890c492233656557d294e2206d34b5231a7191bd82096874358cb1cdba6d74126d320cc94584bb1cd3308de47d4e47d073062f21))) (k 8 12 0x1211a655aa4971bec9121c48cb23c69956b76c5526488fa0683996d31a72d1764094e9708b45d4653b25833104bd8e5d5388b1bca72063b98e539754a37c29e0663a42c91bc97608452e2c7182b30c91938522c0c3085d4256234c9160cd4305163094f2132c64aeb329a99d448815f5219c85dd75213ca5a29e3207733e3244a5c4b672949218c912d360917252ac9835d2ca52a43190c748455acc9f8ccd56271)))
(br 150 (k 7 15 0x2626ca276d284895851918f2513118f194489ea244d48919389199293d13572172929c49118d74226da224ca262a8b7d2f4467ab0999366aa2ccc736cc9272799284796ea7496321e4d95085fac29ece4c93646ca8463711899893188a9ab0844cf444db4609957231cb992aa432a6e0db4dccb615c829d8e5d96681d3c26d763335) (br 158 (br 46 (k 6 15 0x18e699945753f47d8e193412c62e466066d8c9364b23653117e699b361535119a907535b1446420a232c8f2dc52329034450ed31e53748cbf54a2432c943b89caecd3598871dd8ea1) (k 8 15 0x1031929c94d303258ca624446f9e459364606726c984815c8df445132105fa243c8c2b924a2292d7424a06699616c8b28c86cde6233529a1bf4d9094132662534a78c9421522cae4a19c832aaad3324bf2862223265204a1929340b15ca628c9e4d92049122289908367125c9257544525ae849465119a8d9112a9244a12045c9533917250c443290325268741e85912532936321e4d90673c964dc9b2ae984810a99ca222493572134bf1b34d1a65f99311585122d)) (br 166 (k 6 12 0x364c749465ce88319242948658caaa4d14e464c91e64a7129eaea8253a244f90281a6aa11beaa9826c952b9) (br 146 (k 2 3 0xc9464a9) (k 6 15 0x1a65f9928ca24912225f9928cdb44119260ada8c9c43251944512389346dad20bf3c9a79d4443d48512649112fc923098226a3355)))))))))))))))
(br 106
(br 132
(br 140 (k 7 13 0x2d2609499faec51ab29092b4d5630352d4305ea7ebb9aa9a2ed5792c6ca717a5384b94ec75895a2ecb32c4bd1f4ad4e8c72fcbb29c5e92181a5c5ea4b2313a53acd6a2b491aedbe2568b13a5aaf4c72cc4396290c0d830b049acd1712e4695a58c0c5918c8b5d903608b6afe41c0c8196685cb56acf0a5962b5819962d63615a4e8fa46acca6a0496af57648497d349c8bf450cba6cb58f1f) (br 146 (k 7 14 0x588c72d63e5399e33d232c656b316a2b25899e31cbd4b91b3396897cce1e22ca4a5ab331d7e2cd512a4bd4b431e5e5fc7e46bb0cf2c29716aad9685d9634912d526b3534ad6791891accad2d44b5235998ebb5f8bd0bf49976c74861e59d0f4ae6f0b0bd91a3f1b0cf8785dc3d2d63946cb) (br 164 (k 6 11 0x4bca31465ea54544cf91a42297452563e8d91b24e0e970aac7e46388fa83a0c8da165195a234ad535375dafc1765bcbd4b2c42ed2ead2fe3e0bb44afe572d) (br 131 (k 2 3 0x11b584cb) (k 6 15 0x51d0b1be25aa6892aaaf2bb2f51a4b92b40d571dd115a80a395a46b396aed7e17e8925a3696aa0aaa75b0a86ad17e17690a5c2757990a5eb52fd5b1f)))))
(br 136
(k 7 14 0xb50a9928b32d12ac712b127130c1498c14dc2e5a256b9059cb5723ead5764ad3b44c5aaee6e42e32df17244d4233e7a4193d0cf51d5b95d550b5a92e12d4b896ab56abb42e6e0a1968fa56b3c2b4cf5acf4aca7b0b8cc0c19e4bcf54f5d899a7abb988bd85885cb53506397abb5acf45a982cf8cc6c8192b496b6496a253831e4a2fe62bb256bca8703998c1254a915598a3292b1d03486170f2369b9531f)
(br 146
(br 144 (br 135 (k 5 9 0x14d96aae97c2c2eea65899eb1c6ca3146cb2b713) (br 111 (k 5 8 0x126859e42c50b968b324481348ee5ead4859418d94697) (br 96 (k 5 7 0x5eaed3917b0b216a69554deba96afc8596651ad45c90b2557a1d4fa97) (br 155 (k 0 0 0x0) (k 7 15 0x991e5662cd2e4897b2d0aea9a265495355daa9f4bca72a4cf4bd5052d5fb1c1e4d2409965e807a659ea5a3eaeca725ab12f58f19159464b996afa40a3e5ea822ab1f1328ccb4bd63ad49695a5e92d2558ea9))))) (k 5 7 0x42cb513d9cb1c67b0425e1642e364fe7a67cb42f6170f))
(br 144
(br 135
(k 6 10 0x33c2eccbadcc47d254adae498d44aa89320ccb22e630b16aa0a2ebc82b6ca53d3b4d12b3894e65d146fcb61719)
(br 95
(k 7 12 0x27aa7c64569728ccb49e96a56a6615b1959c7c458fa8529a9697a5fc91a0f1356d490a5898be659e9192f662146932c52ac71553ea8a11f42cb58c934268e489a16954c551a68264a34593eb94665ac1)
(br 90
(br 86 (k 6 12 0x26289a332d47c25d1b2ee91a9b2d22d762ee6628d9e116b985889a6f1911643882994ec0c4b4b320576206163ba06df) (br 92 (k 5 10 0x972148b264a98daecc111f9e8da4f65aaec0c40d76a3) (br 62 (k 6 13 0x10b13a5389d1dd7f29e3f4d16691a7e8381f8a32c4d25ea0c8197b132073729e32464772f7121a4bd1dc2c4d3030e45893a79b48859630329cbd47e733d) (br 56 (k 6 10 0x9d96a6a690b1639be990ea9aaaa4ac819bf0b2071f968a714f1f5e840cbb44c6aaaa744e89453a3e679369b19) (br 78 (k 0 0 0x0) (br 166 (k 5 8 0x2270b081135765ecf417cb74ed0b41c7c4f60660b3ca7) (k 6 15 0x8b5d99e5894a3aa0c22d064d0df9d8b381c4d3729c5d89767a165891b29d2f26cb433ca79e8c75897441a6e899b414eaa9a4ea608da408f2bd)))))))
(br 75 (k 7 15 0xb328c2f636bb31c53d7937e365382769aa2d3d7985825ab9a7a82bb31d4929c5d95a53a767a304a728d9f1910342d725687d304c718e60d04a78cc7c26e470705692d5c8bad3d418caeca930539819bf37) (br 140 (k 7 15 0x96ac49d2b43e95a368389e441a968b2468d8b27d10a1f53a458f26fa784e95ab30f28ba08cf13b238b94ebb0fa0faa2cf54a9690a1073d4b5625e91328e831c53a539071625ea0ca78fa16c705bcf4bd2e50b3cb7c37d179697a37e9ac1) (k 4 4 0x226bb0fa89b1c37e7a2c57303))))))
(br 135 (k 6 11 0x283755a66aa285aa824b9f4cb2b67226ab51bc9996c0c81a86959971705ead656609be14ebb24ccb6392b4ed374e54b2c6070b) (br 111 (k 6 12 0x9326e5a5aa8b0346caba8aa5a7241a36bb29c8da060bba48a1b897a9d1867217a9d1868a46d0316549968b52ecbd164f33d12d3069216b69534c148e061172d26d4540e570b) (br 150 (k 7 14 0x2cc994f40da2cc0d494d53240d1615a8b5eaec5193aa385197a9d9ea3f17034d4d355990a25d7a0b250a0d132e4aca962953f33d634729658c7cac88acc8b25ea962f5630b37a2cd37d092e52a7eb497b3d81ad45da6a5ea2e5a96545d9e8fa16c11768fa7a4e9622fd594bd3d47e9e8bb1ca7) (br 96 (k 5 10 0x47d0b33c8f89bd1c9d5d56f42d1fa68b547e6b03) (br 99 (k 6 12 0x58a177514d06941a273d5d8bbb496285c6c85a7a6347153c5d96285ad5418dd1445cb59ea162d54f504a7a831f42e373927b3f) (k 7 15 0x234b92c6065e8a3a3f0342aec5e8b711a45c8b1c4ada2aee069d11f515665e8811e4a12b45ece54526eaca8aaaa6a1646f4dc9b10ec0cd67abb1652cb752d33d9aa56918bacd702624b955444cb33d9c8794f68acf1372e67aa592b43c2c0f2bb26c9c8f31b5167a33e971f04ed1d1f9a8b4cd67a5eac606b5))))))))))
(br 146
(br 82
(br 140 (br 135 (k 6 14 0x8b45c459436096b652c417b5350c936092e46d8e54c935d8bd31da61b663d4c9350cd330941286c12ecd33a9630b0bd5a97544d8329) (k 8 15 0x2eccf2c46dd942c5770b14348e16949620814287e65c8427f215150a50b6d2325a90acc9ea52bd5d86d99659a52bb5192933c508b14297abb5ac6c35947595621fcb59ea522f4b2a157617a44c932cecb0b04db297abb10b29cfa610fab111328d2642cee5e87965cf6422ecb11532cd43859631b089aecb18da7ea1cf65ac713d638da9aa2e908a159827acb45c8490af52317b1b5d92629b2d06196acd4517b390c7969666589f4997b2185a52d3)) (br 144 (br 135 (k 6 14 0x8ba5e4471a524ea5884457f534ad1331265a8911c1913b78a9526cabb176a715ba994d29b414e531a79532c45da4e5634e5f0b1265d94624ca35496acf) (br 105 (br 88 (k 4 8 0xa9524b91723897d3e9e5412d55515231d732d) (k 7 15 0x4991bc08bd0e53d9c9531f25a332a4cb4ea3f926324b52ba1667b2dcd95d14d328faa937c971532dc881f5524ce4455b24b5c392d47cbd27acb059644ca93be896964c1a0aab0b0ad1f5325c8cb3c830aca85df44c9735518341292444935ccb456a44b51e51622c4cdf4b508b16d724c471c4cb42cd1796d24da1063acb537196888b67d126b95484daa539524712b57abb)) (br 141 (k 6 10 0xbb8fcf54d0bb5c8714c8bb26d2f2d04dcb576830269732d15a852f57667aac608c25899e2b4369525989b2d5dafc6f99ec9) (k 7 15 0xb913665946c94dcbf1b64d946126999670b55424e168fcb485d04b15f809749cf6821c65b0b29d560c62ae66899670b29d92c7136518458f64d95659c2ca72c58eb50429267d1357e132549315cafc972ae5a25aa6a14a332e820fa5495a36afc4b97b2d60aec276b94e5765889b85893558a49732d28cab4dd2e1170b2accb28d92df)))) (k 6 11 0x2569dcdc948932350b4de66d355431cb35752b859991ad472fc5993d8b93d958a163ae454a657618e4f9665eae54e67cb44cc8324ca332cd35d86998f67645835d463a9295cbc958599f0f)))
(br 94
(br 132 (br 93 (k 7 13 0x1620c2a8cbcb12fc8c23cca214fa4fd42888194a1ad87b534fc8b56a5c5088d285194b43d25a69a4661568ad8892d48dbe5aacc242d3328db14d99b4c5d5632343e5a2b43e91e34ca6958149f536b12469ba1f2f16287934586a64be5665166db468b159632c1) (k 8 15 0x91a0ed34acdb2cc41da641cc12cd3f43e36ada460fa4ab04852848d896d2535485a6ad9988dabb2325cb3a8ac44f95d0ca469a65ade43296b910a93290423465608ba47996952b45aa856329094a6c8b699561a75348d9656cab32e428d9b71f25648cc1658b5598c72cdb6a7136358db2fd2637cb531c5fd352e0b58798e69a5d37ad85facea9b4d1b4cc3a9629491e42aa6971534ad6297b7c65b1cb591864a525393e5aa5427da624d2e5aac4aea66a4a572f2cabc9632112e4a9928c96adb6089ba5c8b4644a848ac52f484bf2555ad346d1112a53ad42849569b2d670b)) (br 136 (k 6 9 0xbb29c42d3769ccc42ceaa893f1bec79ecb4a993e30463b4e1634cc14de3e539772105ab0531536162630b538755e5515d8989830b4ae530f) (br 144 (br 93 (k 6 11 0x608bea92cb391537914f2a65b4915659cac25cb369a5b3d0923ca56559c427b2da4a72262d354ab426c791bd823052e12d531369a54e7e25c5ad367b19) (br 143 (k 6 11 0x267554dc17264922ad0f2c14b9575ed6356d33217554de7225a4fa4d372c552d317e649076992e60a5ac7) (k 7 15 0x11edf31c978c97e44d2baa859c6e5a9b85ac1c89cb55f4de662ab79524952e6a234c1b5a6aec652d2a4b531e7ab104bddd5b27b4d41dbe2bf071724a936976396625c2c632b52be968eac943d822ac5724c611d4989664652f8389525d82b115f83982c769c2c217196f8c92d5371be9fc65822630b44e1ea7))) (k 7 12 0x4ba0eb15961648d0b2d67b390b16567e85a7aacd1424da653842da6c11226facd3f588d342d774fcea0914e562858925ab4cc79ecb4b28db2fe16177392d52d9e8915bcb55fc83d945756b3d09760cb441e8f45588bb2d4b1162c11838194c6c2c52f4a5821825fd9529a6a7f0f))))
(br 74
(k 7 15 0x2be3ab25554dc972c424e3e1534144c8f5561650451244264ca6d30562d309e972b169a664baaa5390b64a6edf2170f12642a16648d32acc94f5960a799a1755a49552aa8dc85498fc241f5654f48558889c3ca34ecb367885538c14dcc0952a6b4e3e246879429eac4851b71f29e12b5155234bf608859b6c1878a70db53c2484d550f21f2947c50d0b87b3d6b11)
(br 70
(br 86 (br 132 (br 149 (k 5 9 0x52458ab28898d2c65ac11494456652459cb5826f8ee4093fa1) (br 159 (k 2 3 0x11b48c9f) (br 79 (k 1 1 0xb3) (br 89 (br 174 (k 2 2 0x42d1b) (k 6 15 0x4bc13346d77234674251897962acc8d7d28a3acb51960a9a6fd2451a5e4b4754f692a91194f69281216438bb24d7e5197d58dec91a3767)) (k 3 4 0x91aec609d53d))))) (k 5 7 0x4fd175249f8608f6bb6da2f0f11b6096a574c19686096adb45e1f19)) (k 6 10 0x2369ccec692148dd9458a7a67cb436cc785a52abc3c548a91ed76858bb1fca787854aec7f69c4496aae8fa521fd023690747d5309))
(br 66
(br 140 (k 6 9 0x9093e22cab5a8c1425b6698a71746163c2c9aaca56ac422d1736c5f8ca69c2c6da5d5a0b930642425b61b58f65a6a46bb) (k 8 15 0xb95d8ea2ad0b6794e0c199aecd31530b56c3c1b47b5d9a685b7c9697e4085fae427cb9969643ab258211640aee1e51851afc7532552325be2b52d28d350c153a3e4e4796244b8f298d64a95d864c3cc167d941b532539461b651ae4692a4c9568b9d08690f4e2750a35c90b46cc1368c9268bb29cfb512c56b2111b47c25e1e649a6486ab65544fa2e93f19f4725e5a0f65590264abeaab6c9f08138a37210c96dd469a10e358c990946752c55b09))
(br 90
(br 136 (k 7 15 0x10925aa6aaa1c642c71b654a42639570f24254b4c4d956df2de43eba549be4d15d639a6879be57182599216998e610a92cdbe42d2b28c1f67e9892f33878a94c47b45c4fd174d5214c9beb36993f0ad5350b9b9a696acc6da5e12bb0816f9216390b36e1228e1ea705dc85a6638db84c7c15151cac519573350d0b8785da1eb7cac5d9b64b56559ccc95c2e12cf) (br 132 (k 7 12 0x10b27f4d4f485ab446d231b70b678db4853d2a5635721643d7d34d1920e5bd55422aaa1a68c934e7b650c128ecf48eb228ebb1b6cf2e275c681d66691aec99a46cf42f4214795b3d0bb286d12e67c84a95884c95ab3266a1a5c95a873f9ecb42663daec5d9a660c2e428d8a6d4d3d639b71f) (br 144 (br 143 (k 5 8 0xb956425c83598b36dd044c93e3f837acd7658b4c4c55b53532505552c60ec712e2b672c1) (br 59 (k 5 8 0xdf43c59a62a6cb46fcec574fa4653b9e832cc4992a51996ac4cf) (br 52 (k 6 13 0x504c934ca69a7194dc50555684ea534a733ea21666faeca733d3f9e9632d19e9ee3c69a9a87e04a6abe534cf8ca6e30454aec60a9ccf2c65b651195f5414dc54a332d5d92d3050f6796357) (k 6 15 0x10b51d3333d5d4f467d345585dd313a8c24d686162647d2e6a2262599729f92ebb9984d4fe7a1824d5391943c5b3059e1f499464a95881d46126b430b177514f44c9933329ccf09a638da54ac47f2d)))) (k 6 12 0x5150b0db4d67ab6a9a33cbb31eae1669faeccf42d4530485ce6771b25e37e161bebb4fe7a4fcc15894e2cd9f2d0db5bd3f31d1796aaf0f))))
(br 132 (k 7 15 0x2fcc9176999968da569fa6a8b085a36b124d2e6491124c96a3e88afd1917e3a962a15d8bf325460aba5b33aa933b589728ca12647bc0ac5290b14b9564c9424597f0b17e588f6bb698936facc4b94660a6694869a5c8b4ac90b7e16484555a7498f94e9f17e4b8bf328a34bc2ed0b5fe6f3d2fd424450b196a747d92284bf3243264297946750e42fca3c69846992e9fcf65aa9) (br 136 (k 6 11 0x2cb2d0b342cea26b2424db6519961435328c36ca996943335dc3c2fa93644c955464aaa4fc2c54aee4287859aec3432159a9a98c2e5ad3) (br 144 (br 96 (k 7 15 0x1724895297152bf34cc912e519765c9525993e266538965199e9734c6f4994155537126d33263e47c49952cf3b9d45f87732e328783aa4da7790692928c924a95f89369885a3e811d5924d1a6879223683a92f2d4dd0f2c92d43cd221e69bc8d32fd0f9c90b33e32b1) (br 111 (k 5 11 0x162a0b4c5cd5434e923497254cb53722653a171943c97216c9) (br 135 (k 3 5 0x15324d2d32cd3) (k 7 15 0x2b25597254cb42ac91969bc970d31932c4f92e1fc8b27e1613f0b3a93345d2612e9f2163e8a4e055d1a5194e4fe26d46132771a52eb35883797e1e89e399ec9b1247f132970923a9260da991f51365a2d760251b47d574329cc97588b13f91f32c695dacc5da2d2227c5ba4c49aed52d3)))) (k 6 8 0x2cd170976fcb45dc3c8790b14758cfc9f5365ad31a664a728590b878cf2ed0b8d8b11634933e5ac1))))))))))
(br 150
(br 90
(br 132
(k 7 14 0x1b31f1178fa9691a1681a7247ec2a1ab436565b0cac0a7a6a57214d55a6d66f550b388a7219f11264b74be6e8f92b6441b622b0aae97cdca74855b3d0d9609765993d2cb4d58606a185fa42c12432f17ead8594d50ccf28cc16d93950e5719)
(br 136
(br 140 (k 7 14 0x12f10f286ca25c725e9712f55d3a8636e2369d55d684c30b09b31cbd5dcf431cdb4d5174fd7729036ae537859594f4a3a39652350b949fc4d4bd5745ecf46dc2c2949741d1e0687a9c5dd892bb29286aca8aa7d95472cb3d2570b2cb358198250e1ecf11395a7a8b8c11c57ad9) (k 8 14 0x12913394acb37177512069bb3c8992e4fb648990b33c67c4d426cd5481d3c4dd9e859b3432caaa98d3646cd855b2b039998ea949b26786caa294c857125335aa9513669e33cd942e8633c4cd5154b649ad566eb90415845d9b253ae45c994a15285497a20d2b4dd723e95abb2ee63a9d66177132c29b9370348421936d331d290b94cd76559a64db667e226256b8d86ca85c0d2107789b653767cf44dc89b22acaed472683895a5ca6e89c2d473a84cd8912742b29c4c215d2a572bb17669ab67a06dab55303574452f4c11b6c7165ac9470f5389723c852645498287ae46510f54a859e2ba228db2b17717146568521a8ad268caa92f5b331))
(br 140
(br 103 (k 7 15 0xb3297134d52b22c898591f49ece494d854613aa32ecb35855a50d6e0a7a1b22a32dcad5fc94c4e9a36ed0aea6ddb4972ff13116599b6b98dc0c2ccb944e36abc84819b640cdb51b042b4c14e6065349dc6db685a528bc3c28c8345d16d9) (br 108 (k 6 13 0x9bb4cab25c46d165588b519a65d8d33ba272109f69a273f11328d172b216899132956e2954d8d84d8774fb4d826faf42273969a565d9bf17) (br 133 (k 7 13 0x43d0324243a2659a9c3060687ce443d83570c18198f4313d819a690ab469a1e6d98eb5cbc2654a36d8231cb3304cac84bd0c1a5a629da72a2db4e218e7b18ec1bf85d993031a69f1315d93e5fb22db12ebd0f6b3418438f30313e59b6c5d93ac72ca9e93b215cc6c958d38197a4b982df) (br 143 (k 6 11 0x142c72a6a68b918d4adb2f42e4f656acd7660c6c2648527a6daec4c8e29d14ab18d9215698246c9ccc490d34c145d6f0315790a5e5d97e294c158a2ed3) (br 148 (k 6 11 0x4ed032069ac6c60ac49fa2e6d9846095a589d4a5a765990331d352c6366d95c8da5e589b7472064d636305626d9fc1b663a067b8d91b5196e6f95abb09aabb750f22be8483819b6a7) (br 93 (k 7 15 0x16752d2f106529671b37c09a50a663646cbd979be169c4c0cc737cd3554a5ae67256cf481a725692fa3e3497d342cd4d8da56818565698da5e6fa65392b67b6f0b6a94b3b0a95b234d2ce364791b34d5a6f88d9a6639bf39136a5ab67b65) (k 7 11 0x4d9b69b8bec11822fcfc971366998ea52fc8987d2185c90cb2c4d3a17481a429d30863a953f0b38da74ae13256dbcb7ac4ea14b1b2c68e44cdb0bd58c6d5731c5892e59b7cff3d09cadcad37c56d1e066390360a1ea7)))))))
(br 158 (k 6 8 0x2b4166269590b29d5adf05d89a562db314aca9c4d5b1b1be47946089dd772b4c6d322ac4c4cfb2c6d5ab9) (br 152 (k 7 14 0x43c539751d61655d59b29b2df2aec10b6afeb2ccea62e733ababa564d947e9e2a6c2abaacc2d1fa5a8b1b11f8d8d2608bd6cacb4d21e65c3b23cb4ab27144e361134c9929d0e24f95253b669a13259aec5d94655b65bead10a4ccd947d0b52cb2d463630460993515969a14f51365beb9) (k 6 15 0xc116685b7ca0aceb1aaea9a971b26a564bfa0a96133a9ac6aba8aa5c6d5a2fcad9796f1f25e5b8b737e2755129565658d96e9794e2d2bbc6d4d5cd3c6f96e97cdc6c969266b98db132b))))))
(br 82
(br 140 (k 8 13 0x6d966284a31228d81a42bb2170f0a33246d81a1e19e58d3d5d45e42c116647d0b4595d4cad64e5118bb4c44cb195a6a19695a363bd3d8790ad62424fa2d4e2269090e51a2c778bb644297644db2524cb44d82244699766ca24412e4609134ac56aed696c90a7dae89e93a6cd74de2ec931768927431d3a5dcf487ca469a868da56d91129ea5246d2b6c9f69e18f0309d4be42c124289c3c44d765593e97b654e1b339584a3a525fc462ebd) (br 148 (k 6 12 0x2b48baba9ad554f2aaa7d0c2f51789a7f3d15a9faa2a284d5754454d56c4eaaa7846d5b134be921136fa228dab67b210a4adb4156860c6d4da7a2f1f) (br 136 (k 7 12 0x191585851a69597e64a244111e449642adb29c9945386fc4d2b6cae42ec63cf4f248a844ce263646984a3c9928911b40c972ecf269a867a5fcc44e44fa5c85a5e5eaac3332b4593e8d6ca1e2ee062fc85c4d4326737699371b264973132265fcc582ad) (br 151 (k 4 8 0xa5a66d3364c15055b1f) (k 7 15 0x29a7d44d246555455d0aa2aea53575aa94d23cca608aaa2439524b938cc4224654c5be37d31bacf454d6562662b3965aaa9e4cd13a4889b4c6ca5cab9e8d951d339ba5613369a1e2668b6c90b60c4d37282c3a9f1fab8a9a8aa5cc4596634f44d2b0bb37cd35c912d49922acd36c9233d11f4ae828ba46a9a8ad0d2636324991148959426662aa9558fb669aad)))))
(br 78
(br 132 (k 5 10 0x135085156ca3a865a2a6b19284b29133d13d4aca4a9a90c668a1969b914a5d2447e9b21aaa6aad) (br 140 (br 94 (k 7 15 0x304851825b871b2b0aa292f9a8ea42a2c42d0bcd0654594245182639b2a71034ad3f328d94a50bd8832942b15653da28c11c539364949625d9426ca5fb19a9b13a83a9823c91355e690b2c4bb5153542895a7e65514852aaa28eaa122b7c1c539306aa229122df55104352e41ad950a9ad742dd65b590a5ad8247d554f67317) (k 6 11 0xa321e48a8a518a49d535514db0313d26b5d45932c394e3bc844d46d9c9bf1728a4294523d1316e75698b94b9569f085a3e75194484eb654d545698df50956b3)) (k 6 11 0x194cb14598c6d3d2e45da1e42caac4d8244d1f27ab6d94855148fa2eb3cd6362ad96ad11353d5a2b45c95a655166219255aaaada4d340c92ad499994e52d49a0ab63f2f)))
(br 70
(br 132 (k 7 15 0x145444c121445e3e47d43a4a7a8c93340d4742c2ee9281a2f1f1bea1cac5ec643094e25fa16e48ca57595f692cc8948188f9d529548d68a14997c7c9bcf52b464aa4a48ba071f4f52b464ca4ad614644d17ab14293d4dd894a4a5ab2a6d26aaad) (k 7 12 0xb0a622aa7aa96655d21653a14c2a629ed146cd544ba6260832b647924455aa93d2845f9b731a290abd1b237d0a22ed91b27521692554d915485ae8d91828d86d6f849ab49f26db2752624492e0a48936582248aa45cc13699487a06639b23662e538c16fd1429cad104652e5628fa157b19))
(br 66
(br 140 (k 7 13 0xf241c0cad2acdb28c6d85592edf4244bb045267ed35eac42b4b12ac55a5c5392e5c95a55d357a36c539624b992bd60840dbe2ad1684af5a615658b7caa9635d63c2c21d131ad168b8ab42db62244892eb11824b8970d689a269a42e63655eaec8192e17a60d3c998d9176998f1f) (br 132 (k 5 9 0x42d431213a92f48512aac7cb126e858896463e328fa0a756c7d37c2889b0acabd) (br 136 (k 5 9 0x85a665dcc42f53144d035d8bf285035488da2698afcc95558242da6ad) (br 86 (k 5 15 0x5ca2d172f444898a8b59524652c8975ca4622592c128ca943c4ba1f0308b4dd562e5374b992df) (k 6 10 0x17e64a2549149abaea5969a97d544c4356faea8da5f6d0c155d1b4486faae89564c2651f46f98eb9)))))
(br 62
(k 8 14 0x21e34c81a5e3ead4f4569134be92a78ad8f8df9ec84609b31917260c440976fa365b9b2609944b8ea598e2558c829d8238c653d908754f4549b260db41b6bd2e58232c64194b960966a69692253f9eb0a5054f232c1224648a932acd3fb6c855b6512f908c18891143d03242912a860a46a6c85b252488a52751165d5361208b09464d92ae65a5e8888a2ea9b21328df304cb4bd4d0499d4b16085992edf2dcd9304f248c646c86f9e4d98c954488d93c9822ac457b5510334d5a182b129c5d98e60ca42ed5b6547c5d982cf8c889ab54f15b5515556c7c53a3f1990947595334a495a5267cde1335)
(br 58
(br 86 (br 132 (k 6 13 0xa4d1d0b2066795533e171910b33eea34cbb8caab3d14355c7f59893608bb485034b92f918d38c8972ecd950992486ab1f192328d950d1150a6b2b) (br 136 (k 6 13 0xa3a6e366c36550d1328b1921e595b281cc53d0d92a591b2972b6a7b9506ccc48b94f61b2a7b8514354e261b2bf28656646333508bca4a733d822a8bd4d52153db355) (br 144 (br 151 (k 4 6 0xa742c6c9822ce8253c7d37) (k 6 15 0x1335040d25ea5c8b916bf2a57646523699b26096545f0a4a54945d41a293347d674666b1b17eb710b2f52e28c9b6493d46c85c65a6df)) (k 6 13 0xaeaca9aa7e5eb4d0f1a70345ca308725d624997685b7caa97a9aaba53a2e2c4a724cbb42dbec11264f94f37d7a44ccb37e2ed9)))) (k 6 13 0xd912e8d8f26f9b36112e4994e48b042fd594bc63931609226cd553544897aec9342c5489763a1e2aa9d42389312cd7311053a252f46d491a6989c582baa232112bb0aea8f982286923063309))
(br 54 (k 8 15 0xb18c894c6511b691944662465294454245222908498c8b33d0c127a8ba79212a53221ecb4862e5b53d2330b6fa66292a7a2f1994895c2d3751d3333d2914d6992e60a531f07340d4b535a66f8c960896124c519888caac298a228ca9abee8484a228c919ca8bbbecf490d95291aab4364c156834cc7304d945858c0d2b4fdbe2c51f4a4d98b860ac70abd266320448f36560a9b315d4b911258a2f19172173656f8b94a48c9b2949734f61d165353234d1b444bf8b8a7a569bb643faa5694a4b94f666ad90837d12589b260c642fca9508b24a4e28cac2ad84994133b09328bb0b134dd5a37c40e9e4462e4c8b12ecd96fab6321b2b299f198488da229bab54f13356a2f1f236aba9a595b267a3f196164335) (br 50 (k 8 15 0x3051b2b2d4d354598921364c188a6a894a498a229aaa42c4cbbaa9a2526c9a75588ae437e7a94a8a4d552a1097449291130b2c41c51259aec97162b292ec712ed91b3453c86992e890572c54e514414f9e5831913750a6a2242ceca798cc24878bd6c8d942da66091f2e4494c4991165eb64691b294972c10b25ca629e9314caa4b2aaa91908a7a2f21216df116d92f4698d34897ac18c91f08ba863f3d4ac9ed851926e90a9a13eb3914d91754db8d548ccd612ad) (br 154 (k 7 11 0x84c64a12e450952551b2123654a6c2365479b8a9b6881aecd317ad937c29d2e5f9a6c18c95553c2ac7c609b28fc66424accf4cd2920695cde1236c6cc4ca3cdc8b9426f933192aaa79552fe3e8cc846ca6694c246aad) (br 178 (k 6 10 0x244d92b4534692455b21038cc491568ad9e91714e6fa2f2109136d5a9eaf633451b290881a24712459946521a2c4509) (br 186 (k 6 10 0xd92c4aa48943551226c8d91526cafaa692224685b652938c868a5c45d534244a91863e8c8915092938d1612ad) (br 162 (br 86 (k 8 15 0x1572631b4bd4d0cba8749242a6aec8ba07615563e5250345d219e828d4264956cb37d4395c248da066da928bca499a1622ed9306631118290847d83774fd69a4890b6422d0f4a692c108ba0645a4a42611b2a1d08bd2cd1740ebe6d8df4cc6460aae3892297a9a14d5da071f4f4324ab659be54e872b84a520df59a2e81d24db29b211b245d2250af63234cc136531466222515281847d1226a7a45535663424536422b133d2457d5364294881cf4d94c622524911b2a12663235) (k 6 15 0x1194a582309b22c4bfc2a2252612365095867a8929a88aa455232aaa7a91088cf555488849149712ea93ca84192c11e4558c9224c4558894271)) (k 6 11 0x1be309b258ae46cc64692445992288a8429a8bc851169859ad22ea46a6b4e1221f1942576253096f8a6cad4914d45c8491af5b2ad))))))))))))))
(br 94
(br 162
(k 8 15 0x13743c4e47743d1b236d947d625dd071dd69b2881a36b15654b2fd3e46d0fa9c645260e9b8b11629fb64bb8cc2416ad92a6622c48da46d92f246d574e6cabb2371f8cc8483883c5e66978b332ca5c1e3e52e361b69dcdd2f2126cc7d1b889074ae521be6cd7d55988888d956e44424d95555b7912a64d2431cdf9c9926c8c956cc441da69b97e2471b0c4d2da691aab072e91b554c956a228990907212cb242df24242483ad5498d8b12930b6f9071cd0346d091623a8cadf6586ca135337d6e212cb37cb7d897448cb7526365b549838d346d096588ba92a16f907364df148cb236a9a87071425f9b3232949a5253729c8dadc489b2df2cce46f95f41db311059a0ed325e121b576424aa42503292d3295222475f14b491a7076cab6333d)
(br 132
(k 7 13 0x1694a4d951d2b5f42ee6ea12a2a3923284bf95d24949565f8698c733a4c1c589a629ad34ad2340c97a9b796c89fa9b475d8d92ed39b2c645b9be4ba96648508fab124cc98389c94d2fc9d4486d274abce63265b28d352c9d207374ac2cd07568d92ee9b199a837d6683b4c9d20ed931d2a13a6d25c1fcd923da699a566d957070d91d4a1274da4aa0eb72cd6b3d)
(br 136
(br 154 (br 151 (k 4 6 0x1391bf1b4dd211b30f21f33) (br 79 (k 3 5 0x6cad489b4c9fcdd19) (br 205 (k 4 8 0x226d336d374650f2fc90a364f52b99a1f53) (k 5 15 0x1393662631ace49a42d3254db2d46dc650f2fc8797ea79be5a91943d4e8f869c7d2b43e6753)))) (k 7 13 0xdf364bf40c42c9f224224ca56e94c902ac874abaabb912854a3651f41d315ab4c4ccd940c64c854a4a903095b0aeedf2856b3715731e725645dce56a177396c85fb1cd92ec6cad6422d60755063c0d1b528ea16f0346d6b19))
(br 148 (k 7 12 0x14b2d26c973031826c8fa5756b1b2aea6c3c1bf0314a9ac6db22bb1b5acf441eaaa7a3e2eaad9b90744d375557229e8b9bed30df53da62069fb7d4f4bcdc58b36256df53e17232fc6993a5487d6c98ec90dfba8dfa6a7237d07bcad67b21) (br 144 (br 166 (k 7 13 0x11f41caab225acc45da3f19097604a9699195553548d7632d238198e19683d949f5dcde32cad538a993e85b4d0331d1b15a5496e6cc1e6615585976d32969a955858d3232aa6c9229ac64c96f86f84db651329cbb5ba0e7d4c46f94e6ca556b3d) (br 158 (br 86 (br 129 (k 3 4 0xb4b4d23135555a719) (br 93 (k 4 9 0x45efab4b4d554dd230da48c6497) (k 6 15 0xda8fa2e162a962d3055699fc42cb1838bac2dbe47e36971a6911a634e6aa90d34651620e99d95554d69653eae6fa7691a568d91b4d956d9))) (k 8 13 0x224df23299919ae9f44e9222a8b7694955a8b732d0755e6a4656916adf55eaa4648c93a89192bea546520e5b8d94aad7125d1030f264c4dbe162df3660e5a46cc8e36658df32d1b085072557932a621e4972ad554dcc95c91b41c93751075a88a3652325d2a48c9ba56df126639b289c1c255a637d56cbbc847c1c91b7c6fadc64b2e625f4510d2ba9924e98e6ca544d5a6920551b6ca53d3a650791453a3686d3ea94839be52d1f26d1b5bad63223264d4c8ca7c6fc2c699565fa3232c69b7cca64d949ba4664dd44b98e4e9b264a5442cd96fd557339)) (k 7 12 0x34cb52aebacdc8daeb1312b0708fab6d2ac92f11b4bce260ad48ddf5b2304365a691a1e5fab4b554cc415b074e5754bef226f1fb4933c8847da6819bea7cccd9b692f4e6aab91be2ab9d5756a37c91d5d2f1bf1b6c93944d2336ccb4bd4e25f4754c3667297de446e624bd1bb4d957640d3b46e3f19))) (k 7 14 0x50d2b1625dc0c6f8b5575631b12326ca984a58a5ebb29241b4e7244c9b2ec5aa2ed3879531ac6fac4a19bf1381913594df8db649caae163958dc7cc482b589a1a9a6fc0c9ac6db21b224a271b1bf032374d5a8c734d1b3646998e27edf489b2aed54324b72ad2f23d076c8d957479275a66387d8da941164dc0d232acd35b98e23d138da0e2acb36fad6733d))))))
(br 132 (k 6 10 0x27672becad1153488a5e5b656a1ab45095a88c1c40e228ba5e4452f50e56253575951183cf4679623b90a33eae276ca2c4bb6453729c779e82fe3697a86ad23691a7491a074d23669cf5b319) (br 136 (k 7 13 0x46c1b70346d0f4855a15b5553c94cc497a7e94c66ba132bca52d324294d542865290aa26fcdc4feba6fc667a34d370fb612b490d553d4c519a6aec4a5472528cabb3d81881d56429993387a9c8c92aaa8974fcc14c45593f19569554c519a69375549bab53125440a9a6fa37199eb641723ab6cb356a7a36cb346cae226baa7b034dd0f2072146cf6cf) (br 148 (k 7 14 0x69c7c23f39536275553d070c1abcdc6fa0ea6cf42eab095a60a8b3b0b15d98e6fa84594b15dc7c6f976d98d93b4ac5d44dae95b1b14756581b6abb610ace1eda60cb152c4d556ba28d5b570b95558219f1336d5b43157cd9afb29621479b2ecf46c94e6d8aa93ea3bbd360637d57534a6ac28daae6c97f772c61f19) (br 140 (k 8 15 0x5893d28e9ea842e57e54db658c7c5363e855dc6c6790a8fb045888fc85764855d52d3f9eb4c29a9e95b1b1dc60c4d23908b92da41a6ed32ad2b4f85da47398bb6450c5396e22c83a9dbcbcd059e2daaed1d622ba4e95b47535762ba268b9146c14e840a8cb72cd5acf2c48da72bbb2843c6cc14e51711bb7a728b94b5d5bda1a749ca86aa89b5d2369ca2e51ccfa1ab45bc4a1da865bd85baa434d6c96d5345ba7256a9b2123660b6c46c9d306dab18f9411b254d412a6a09625dba8679624e84b757653227f6f2d27d56c6cbaabab48b95195d5a53f5b8b14c8a756d0ca9d367b0311b2ad3b4867a13e63cf5625d8a32ac9b304bb6cb7c2ba56d0d3953606ab9035089b34c37ede89a8658c0c5dc5db30f) (br 158 (k 5 10 0x2f2b48ad6c9315a55736532505698fc6c81a36abb7c46d1f6cad34d23f07) (br 152 (k 6 15 0xaba5ed912f6cac51f41eda6d056e9691a1f1b237574bdb2a3a3e41d9e53ab446db2568aec6cc14c88fc6d7247e5e83a7427d2f6caa34d) (k 6 14 0x2671b237650b2505b24ece4b9aba6fafab95346997e2e4c118297aaf4157d4d2839d56b0b1f15a5f4db9c96e97a9a022c824ca66d92671f56ce54d89d5497aaeaaa9b4f2aeaaa5f3723e6796307)))))))))))))
  · exact (br 130
(br 111
(br 86
(br 158 (k 6 11 0x5659717292db2cc5992ab39276db3cd30a327ca76489d29d272d31b65aa4589aa9116555caf4d59e649aab50db678af6991949d9745) (k 8 15 0x32d254ed4311b659aa0b5a2d5b65a9234c851b2cda6b126a9191350cbdcdd231538da874756e7248ec636eae46c8bc653748d31a595348d1ba28c12bcab28cb3296d32a669d6ca4ab6b694754d5b92a6b1b26a9ba9323908ab99642942db242952cd352a64ecf19e51898a924095289a4a9b1024b69a463044e98249a6c48d82a499b3b598af4ec2cc9b67867962b366993491216793958c96361269d942b327d5733))
(br 101
(br 100 (k 4 6 0x4945195260b6c8ac5c368fb21) (br 65 (k 5 8 0x24688aa4a526b2714263ab655c545792145566cf14209d50c5d554855ed9) (br 79 (k 6 10 0x4f4d92a4c72628ca4a455514f64f3b58c9dac655d6c4f64e8ca2e255194c6434b063a98a5599271b1318aa7b13) (br 58 (k 6 12 0x26b272323e89a3688ce351aae8516a6b32a55d1268a9234eb1cdb9e99b390aaa4b535998f631668a9b747) (br 156 (k 6 15 0x1150508fa69a2c6ca562e24a9329d8e90ac44aa6250aa48ca62c113d918e6b19a6af246ab0a5524a9365253e831d2536ca950a338d46aba51d1514254b647d08758c959a591254f51a3e93a4b) (k 3 4 0x14b4ed631571b))))))
(br 89 (br 79 (k 5 9 0x11b5093346e4a8cb34db1b627253cccb19293a2766215f1529e32c1) (br 65 (k 6 10 0x35d5412a9d99a2b6351c67a7a8a915899a6db22c33666a19b6ab15e8ca8e8a85ce668ab1d4736d271b) (br 72 (br 96 (k 0 0 0x0) (k 6 15 0x33ca745444cda33d3d51d51a4a7455a54454795092a44a94990955747d2359e53aa43b926b126667ad4a4a22db14951d61455420a18d91688b3c9dac64a51d118cb34578cd2353d25562d3)) (br 163 (k 5 10 0x6f25c6b334eb3350c589ab3b13d284eaa4c6c444ead3) (k 6 15 0x1e521304cd155526664c5554662a46cab9e827b813aa84af4454967911525b6544559b67f292a74cd3b44519454756687569933608a4ccd1513acf4f49739))))) (br 145 (k 5 10 0xc7304244835c58e142c72a59a5796a48592a30c963a42ab) (k 7 15 0x2629b1ce7226d2264b1c4da7ca91529a9267b0a94da0c6c9aa66a2c19a4ece44da969120d8e6496aa324a90898a2339244889b2c95a8a1942b52259a0fa98a4b534fd6b18354e4e98a7290d2c9ecec92a628ac4d8edb286638b528526ab)))))
(br 105
(br 86
(br 153 (k 7 13 0x5aca1c6c9ca6c5aa7ab699a5554d2976d2aaa6adacd90a6a9fa0442a9288a3e4982ff3e3396a931826697e4d12e5b9dc4ec46428b098a93179c86d304b52747590a545ac812bc9b4e88119cc126cb54983ba427b2bca324c50c423ea269b67aa4123669a53a2749a4489cd253d13655b3e2219a3aa4a7b2363b12c4c9ac9b5791b12c8b26cab8f88d95645b353924493c7d62b3) (k 8 14 0xa4a9f394d52356c16a3ea4a9324b116da6b2728a5a8a495e65c6e733d13567d1c334cb59a4eb126a5a9356099a232aaa629ea86ad8eedb9388ca7b1b5268a24edba5a2f1f236499965fa9652c8ba9e5aa36b1a4e49e976524e59d55aba935b4459e153414d4cd49c6d99644a4a53cb549498c5ef650535aba4f5358c5492f57d5959e9e6da4e2da8b2a4db52682505274c56a8bd2c9296aa6b0e36cb31124ea8ea9a094f2d549a2c6e3f21))
(br 101 (k 7 13 0x1638fa2e2a4b34d64e8346c2ce3e0afa9a26b32a49aa37178a9b219c772fcaf5ecaaa634b2936356c6cc6e434713a66aa213b1b9e94f2a44ea324aac3354854113a66a7a8dc5e2a574aeafaa693b7911aa4d85550ce19e2f3d0b3196cce48b966c9) (br 92 (br 100 (k 4 8 0x939174ea42cf2253d47c2553a2be7b15) (br 156 (br 78 (k 7 15 0x22c5b36cc2a931b2629b0b724caf238930f638b3cfa478af445660c88f4d863de5214d47d12688cf56a751665a8fa32a7a23c4a8faa6a7acfa4a62268846089333cb520cfa6d8db2a51e59a622f292bc966988fa485311f4955a89a3d143238b520cfa59a624b) (k 7 15 0x55d11364a4927679628a8951c4585491c4b28d23db24cd252945b3d2c216acf454b128647b667a429345e5b298a4a999110b247b667a5d0c76c92658a2a7d0a95a890b65654446c99e58dec55d8e54d2cab3e86ccf4bb7d0af524b29f59e26757444ba15e88b3e7a484a4acea1dec526429f98f5b26c90b6db35d0cf26a7a8a833a3db34d)) (br 184 (k 4 5 0xdb52d211826ca7e5364347) (br 163 (k 7 15 0x9eb6c8d1b721365332671b4945a95248515468ba296a4953214bd3f455334ea7a751174c6668a95d5257d535254cd3190a7e3d236a4a7e47d31909b62bc975992c90915468d9ae89a2ea7a5923e589358a9b24d6665747d0fb7d5364267) (k 4 6 0x1b659aa7274844f6f2a1ab733))))) (k 8 15 0x292a9ccd154851724adb16b62d5b5ed23908cda4a6a4562e6dd541418daa6923168b16b3eb1a2051aa6a6d5b24b1b909214551b8b9212d493454d96dd1c555b62249551d5549666255192c6421b34d2355d3358d2cf7f8da442554a608db524a94459e8a86dcf42a4af4ad25196c88d292579533d58ce45454512b3919b2167a7a2454720c66a7b3913a419231b5893d2666da2a93d556313d8da86b191b36d178ad1c99a424c4cd8aa4ec924e12f4732636b1916838f8679124c53b3319f214562246495139326364db3c8dc7c4a9368dc555eb3))))
(br 108
(br 101 (br 147 (k 6 9 0x13d0b0d756b5c9422c75d48e7a7d13e6d9521b691d552a8c9239ea9cc29020fabea9b554a8a936ca32c75d48e7a99) (br 141 (k 7 13 0x3244f9b6a12252109e93aa2a845cc7cb49f656466429d97958673411395c9924e5522b7396ad63638838fa464e52390d3c28aa0a84955f56da48508d69da0c7317e930c950a8d239e8274a94567ab69f4591159ea857317) (br 144 (k 5 8 0x5258e51841d54c9a58a7d56469508d174a32c8c728cfa8fae4272a3d2d23bc941aaa3f19) (k 7 15 0x13b58d3713f2f14b50511959b61164fac4b72e4c18b88cc5cdbab941274c103eae6ba508a152d4f2327a2849d30657174451515daa89d5ca929ecbc5754d2c93b48cce1425ca34b12946dba886b19824ec658e5245ccac09fa5aaf3d5f4cd50c5d5f39)))) (br 109 (k 7 14 0x276a5a7e5553d4664e8b927958a8c9e3e90b1c9f92a50ad414247a2ca331e3295895a7e7d27e46a3e428f88b242a331e2a4e52b47c3e8a59e93aa309d60d1f3794a3e91623ea52873f1e56a9f14d276723a88f31e56cf8d8498b6a19069f13a2870e1f6baa32bab5b1c3c93a4193ea793ae463a420a99ea325c9425ad8c2d67a50aa7513064e25650926b52644191ea1a26a916ac0a7e36bf) (br 141 (k 7 12 0xc68fa9eb1cb71339584fa2c616396e9b13324cfa50a8c4ce566382e50b2b31ca9b588f9ab3dc085347917325212664f4cd8b8b99586b9093427cc98ba428f12a3a99b8151847b02a34984aae2acce5412a495b1e26bf) (br 137 (k 7 15 0x9dcf4933e833a564593b394f4935089db7aa33063225460c653626daf62c8b24e7e11641942b3937390fa50a7b2b2cf3f5cb1c4bd3363c5424d2311632537336393b56ca38b8a32c645b3628e8b2852733304c3b32bd9829b95a2abf) (k 6 9 0x954cc5f96ea949c8cc8429c9ed2527485193e820d3b4ad4f3949d42c70aeb1d1750e7293a4231e56b9)))))
(br 102
(k 8 15 0x52d2324a27cafa3c6d5b65ac415b2b59a4636cab26aa1925a8949a3aca48d5eb31172a4675091655aae42afe36cf095b2ccfa59b69aa4a4ad214d467c96371f14e5a95a8c96546e4aad935444ad28690c64b0ab290c963e4d555496a32715689845ace3e4942bd6644828d2264acd422cd392ad5b1b089598b38d85aa56b3569572167858acd2346d1328c8da84bf63ccc999176584e54d4d626c74fec22fc6399ea709f51e6ab593920d555c58e53d6b90b2c29e7665b6e3315)
(br 99
(br 138 (br 101 (k 6 13 0x2c34b46d7b4eccb9271304cc4e62ceac236a324ea9a4bd179ece4294d59ea622c63371030ce4b23a9322753d5a5195891960999605514e4492754355) (br 109 (k 5 7 0x24c988fa4e4b5264c98ca9c899674c67247d92b9) (k 7 15 0x9aa4cb1179586729ea6698919c6aba9a9652a6e264a9c4d53327a9b126b3a6a8b20ca39c992b913d4fd314d5422aa9ece4c915550a46662b3314ccae9995ed3f576675532676b32324653e5349d4f6722cc9d648a30fa46b1ab0a7b39325731b))) (br 144 (k 7 12 0xa5aa73146d2529aa0a925c93655854d834f94195ac6cba594d2aa8d1832b275b62e29f58cc91492cd732b8dc7c5992329a4e53ab398824d1a3ea3e58ace4a24d795b4b127636292934c44686959ac57e0fa98a8c95992b35cccc48cb336e6236e4a8c847d492de568da46b336d72cf) (k 8 15 0x24b1b5f56d0658d27d549225a84e4fa45ad6a0b2c16339544fa8c83ecac914e51959c6c9c96a64a841671b9c84ca7e64a727d1398d896b3aeae53b3d0db2cccb48e7aa70a76d9469186a9565095eb9cad115985bc4c9b324a4939276ca2bd654894929291a8992b38db3c2d545306564aca89824ed4d836d86597e9f27a8ca922d68b6316aa29832b326371f2622ff393049cab2a6aa3252e45dd6b2fe569aa773d2573159829d3a5f95e60cad5d5597f44c4aaba9c93b491c4a492e64e45792576d0a7ce52658a3f251822d4fa524834acc959a3eb91525a96544cb2d26722c64a5ca84494b9285268fafe3733)))
(br 96 (br 138 (k 6 9 0x3246dc644a8e217e9544897d76c232e621fc7511b6dce4bf33d7251c6d93165a7eda8d09ac9d1b65846e72b1a8eaeae5b69d) (br 147 (k 5 8 0x196116cb172db48e42cf1b655966166ad95a371f067ab4b9494b75596733) (k 7 15 0x65966196ad2763747065d2d632fd234ad1151923578a1dbd510935688f5ca8765287572bc5688d2b4d6cb8db3c15a4eb2d232de969fa9c16345b2cb7a59b64b925242b90a9564b96151918682a796a5664aad276371f2228f95e9196e2c5665144ea3eb92dcb311f5fc963733))) (k 5 9 0x12264ace36a595689b3c599196493613ac95c89cc6cb1c9d7edb)))))))
(br 138
(br 101
(br 100
(br 94 (k 6 13 0xfe90c94b745c8993b44d0b5190e28d562754edf1a7091be29cdf45e6207f21c754a90b312c912bc8a737d098c83a94e951a68992b04a9) (br 78 (k 4 6 0x69983171a657c845294e9e9375cb6ca9) (br 70 (k 5 12 0x1523fa5409f1a8d61fd66a32828cc6d274ab04af07f4a8ee54b4cdf) (br 66 (k 2 2 0x6d1534d) (k 6 15 0xd92bcd32cca90c12a4d937d554aa9a928952ce3250974651a63652a1b269a54a154cf437cd94a9b4598954962e494d3548da152d32bcdb37e7a75)))))
(br 105
(br 156 (k 8 15 0x19b4dd474bc6ca62a3d2c9aaa75b24259ab7630635c5296396652e2e9ac6d0b137a9a264f56950525466364d53f282a5c5e8e45db275212909535998e52e2e52e6a26f5344c5e99b1b119505662a5428fd1cd93a8bc908ee459666394b46e2e2f51731cd93a9199a8f42f4b3234736aea613fa3d4cd93a875b18c7465418da264b14b4a99a3b845a126fd4d7a5498e1555a57a66d4caad2e2e4666a67095bea4a49682aa84ac84a924a50b1ca9a971722f6d4688ca6f252aaa59f53526adf23292c248dc5d7a142b128e467127f1d59a59) (br 65 (br 177 (k 5 11 0x59c5b95e3b9694bc57c7d2714737598af5488b53d0928b2537d7b5356c979530b) (br 133 (k 3 4 0x2f4a92a6a7a8f21) (k 7 15 0x4bc989b31f4dc5e96698a5ea6a6f2722f4b23ea5a6f931662f4b33f87f3b97e4955e66dbe2bcdfd588b2f51755697472aab4a6eddb56c3955a5e0c505194d52f52d93a3dcc5bea6c192f3f8861165e90e5495e8bd2e8f6b1be0df5ed4c52cba21b1eab5b27a8fa4b1b))) (br 177 (k 4 6 0x24a8cc852947c2d3535e85a51fa3d4d6675) (br 58 (k 7 14 0x9ba3f5344c37e3294ad3350df8cad288ab294a4abd2a4b9ad6a5c5c4f49d4aaf654d7a12a4d96e4eaf6ba9f897a9e9ea3e9ba8f53574accfd13599254a62f550b32851f8c95d4f4acad28caf4cd45eab71) (k 6 15 0xbda9689c84578932fcdf5ed4c579dc5554b9097e6fa3e928a5a0aba94a268b2a4a79bf350bd5a50ebd95e3b9414f6de8da9717)))))
(br 140
(br 65 (k 6 13 0x2ce4a84a9e4c8b36d90b90a6acd18165c634f88da5ecfa851f2cd319ca5214b1dea73baab1c6daba22d4f42e42d91358da16df) (br 58 (k 6 14 0x238cd4f6e2aea6e2dacc5751649d3f92a126faf44697a29c9966a1216dbe6cb6c4fa8e52e7335059598cdb886ca353d6da6a65046acca5354bd9f84f8bac1424d911acd6d8cd9a9bcbf09d6f9b2a1) (br 79 (br 80 (k 6 12 0x27a3691a848bf6695f5308d639bf130da4692a849be9322629d8e849bebd2cc6393245a36a0a126f95f35) (br 85 (k 4 11 0x11b0fe4e9124ed21574db42d13aaa62a347cb3) (k 7 15 0xdf29c2f45ea34b2234d63666254d638fd2c1be7935566899264588b26509a591c5788e234933556698cdc164b1a2531bc844de6aa58e3e510bd304b22395328cdb18ea5c4eaace95344d832de6246d831e53536e3e44cd55996c4699a8495e6f98e6515e28c9344eaa16313988af37c28caf46d6493355668f9bc2375344d8e5198214e92d4d1f4d59abf))) (br 72 (k 7 13 0x16c19aab2358e30ecd6d88b37d7b550ab2946d1958e2fc356d8a5468df28d7a2ac794ede42fea6b1c7c2f476128bdac92624e8db3509304df5585914a6546acc6f98516e9563854d4ac717ecdb88c71bd0937d7a4ed5b54d4b46d7351e6aa1) (br 156 (k 7 15 0xc736cbd2425ed54c4a42cf9b2514d6952e53147ca9ae29a93524cdf5ea8431cdf3669a42829b3f54d2152b1caf37d1a16290ac657aa68d1e463a842ac7612acc9aafd9a46c84b1cc128e9ab7d7a59053a9ea0a36962ce6e2d8305b64fd6619d7a90a34de5c8ca0b6b8b1cbd4d45ed2d37508639b26094657a9d254257e3d19a9e89354c4ac8466b6cb34690a42484b34df5e93a4b) (k 4 4 0x1211dc6f97edb1168d9bebd))))))
(br 85 (k 7 14 0x2bd1328d4119b470a0942669be3cab284cf52a92a444c53da794e849721724aa428d5349da0ce4a5a1689a7237e8f3712252c5eced0631c733054b498bd36d21518df858a0ced6613da0a96c718ea33062755) (br 155 (k 6 9 0x90a2e5ea8c8b9b6731551ae2ec7abca5946b1a262bd3b425665e9479a97b27a8499a5caab4b4fe2ea1) (br 160 (k 7 12 0x23f3d4c5550a54faaa9cb1c63abcaac244e4913eb04555392458e8d18ed509d6f95211ba9a9b39274898b355638294fa2ea7a6ab1ee2424a9063b64a94aa34d52aa9cd349d9f84ac6cd5274a3cf54b8b84f9ab3d4e49d51e6aa1) (k 6 15 0x4e4af366f24e5478baba84cf4aea2eb90a544d3953906aea8f312629093eb195e939714864a486f2848bca52849b2c7ae95752e2e31c8b365b631d7b5511b4257a5559b69)))))))
(br 83
(br 109
(br 95 (k 6 10 0x30e3392e2ab875456350c9393ad41ed162a6a199e4ed90868992661dab545095a8934254a19d754e4c94257ac7) (br 100 (k 8 15 0x9728c9d1b12ca2ea18b8cfe6228d2759ad4228df49d171a52a255124653916cc7929179eb344a89d98aa45a8ba348ea52884a8c51a26c72329bb7c3c93a8f4a84c4795aa8c4c6eedf31ce2274c7448c75c952bd0b5518fe4bade2f612165311adbe42497a4f3b639dc37eaab69554de4a37c9d988c72f5125cc4407f28eab2f45c50c5318eab274a82357a4492a52964639ac8f14d675432cad6322f42a6a1a7a952254631a273f98b64212c7a98c62f6a5c2551a19671f) (br 85 (k 6 10 0xa199c831354f53fa18df1fd2759a26cd1be93b3c9f8fe9393eb91064fa725549fc6531a18932f626c7) (br 140 (k 7 15 0xa350c7709ca8e4fb3ad927e9ad0cb2364fab547c6f8a34fcd916a46b7e8e10a44a5d09364b191666a12b7a8c4592e42a12425461c56b27286df4189fa4a4aa12a31068b0b65a906df09fcf5092ca5e72bd1be51a7e8f8519be38ce458d466fa0d7ab31be518aaad543938df59b3c27d396c8df28d7ab911a668aa84aea234cd1f5431ad1f4894b4ed3f4254312e379066b4c51f9c884d0d1320d3ec7) (k 6 12 0x2629c92abd36467a3e5e98e12faa9668fce49127d2a49c418b29c92abd272c79885ea2355272a3955b1a8c9cb7d2733c84b1d419284193e9cb649cb1d72b5)))))
(br 133 (br 159 (k 6 12 0x46426d935550490af2978a1aae964c6822a73b2bca3605432449f8c9330a150d3a5e93366a8cab64b1c64a822be32b3) (br 89 (k 3 4 0x1568c8af30592c7) (br 103 (k 4 4 0x464519375322257a3321) (br 111 (k 4 7 0xc751936c92bab8d051923321) (k 7 15 0x22d7a55b355d304aa8ab4653e50d9217e5ad55192ee07389965a5c670e28d4b19789b173bbda82141c3c4e4a52d695dd4199ce4267875fae6126898e63d937310935fcce9693a7cafb0ebda4a25e6693b26a6222b2d2d731bc8d57d4115f9c922972724faac59696bfae6adabe97c641ad7a55b2642c7))))) (br 137 (k 7 15 0x4ec8b24c9b067244838c9161164fe77194988310648a5d3616c8b1aa52926c094b1d4835e93e9b5a825d4b18e7f3b484d2a7a5eae29088d6ca6d92c70a1488bd17aa14f88ca8261d65a5cfc4ee33359c93d2f52164aac2d59a6a8aaad4ab5c455c64c963acc17a8b9093e364930cda5af6a69a8a9a43551269f08b4d926a89825594b30643393258ebf2dc13692d4d8e4e5479a866b6642cf) (k 5 8 0x1412dc1ed6a55b1c1ac831ecab6396ec913f54ca36f96f37))))
(br 92
(br 100
(k 8 14 0x1a66d1845993e4d8fe8d1e43691a8506f0f32545c6169af4638da308ab4291a34c9f2ad4a5fa5c42d8e4f9135b99e31db69d04a9b4616390a23655b4d0b5e92145c352848f2dd3a24abd4442cb1db65fa8c34eda34ccfa68a11867a34d1a31d170ee8890adb34d3a42cd31634ed0b1847f51b6d7a2f49533d56df136559668588f31cfe22ed342d3aaf16699a3631cea2ccae3097d2948f9026d9be639d67a36cc72ce9a2ccdb1fd1a36ca1cf48d8584aacc8f2bc6d966ab6786fa229b2424a86aa333cd32bc8f47d3ab5)
(br 79
(br 99 (k 5 10 0x17320d434cc6d9371b12713226a0afc97216a102da4e265189328e1650c7d47db719) (br 111 (k 5 12 0x36ca32f5218cb64d511342c6326c8b46b0497284ab051b649d2adb737) (br 87 (k 0 0 0x0) (br 91 (k 0 0 0x0) (k 6 15 0x22c6728d6a29a9cad6820de6728d2a1169399c8f468a39b82d4b71b1268b2a57e4eb6c6cb540fe4ed2d730a643c65372fdb651b04ab26eb3)))))
(br 156
(br 44
(k 7 15 0x8d946b545c216b56397a6095e678378ce4da7e3f98e51ad4bd6d9574b0c4a175f4bd6a2ca6ca541178fd2d8dc5a7a29ad51a2d445d6ad92151f444fa1be8d0a4512fa999e4a5a857ad309eb4d13908d3284df5e8d39f84d8f6d38b8a36dcdc5995685af2928baa54b5665791652d557b0e14639a72546a9b41)
(br 51
(k 7 14 0x232a0b1c971132fd8e6095e6fa6ca32ac6f97a9286390667946b5a5a8255a6e31cbd5fb6c4852a1ed2f5a86c94295204a954cc714b8fc851a59d534869a1b32145cfa4454d9a89b36cab22e9e9be92a331b58cb4ccc9991e58d2d7ad3)
(br 37 (k 6 11 0x364850c71d52a429f44a85a25eb53a8fb3d18e6d90b4d06cc846d11e953aa34255a65b9be50519639b64649560a7426c8b4dd4b42c429be5b9d5a634cdf2adb6464976397ebd) (br 30 (k 6 11 0x13d2147d234452d49d18e5f9a7210c7565212567a36a0467495495a68caf42549d639255e94d4f4816649d2f5b634cdf26ca31be67c2cb336cab9091b2cc2d696db4ee2e83) (br 23 (k 6 11 0x2bcb731cdf28c31d7edb2cc85a966da3e2744d2353d2f6362f4a52a8bd6cb4c146c78999e6f9b68596621ca1232bea754d22e90cf49aa2e639f48ba6ebd69a0cab) (br 16 (k 6 10 0xa12d41f6425492b3d12a8d1355a9371557969a744dda66f98ebd19e6f98e12ab52951a34cc74e86da2ed35ea0cab) (br 9 (k 7 12 0x69df5691671928490ad42a4815a92b3d1b4a09354858515579698df8ca745a52569a6e23d253c8df50892b4cdf2fe32bd1212a4b345cc73e87d5e69a1f67a37d4a22ed337cdb2828c946c74e869da4df1bf371e4ab1a6a11be92c657a83) (br 65 (k 6 15 0x47e42146a5a433726d8559d7a2754d2f66a2831b22d4b8bb4c444bd69b6c8b9b64dcab5eb7c46a163693337d7a6d8d34ecdb8bb642d551274bd34e262364ba74bdc08bd318d350652c7) (br 105 (k 6 15 0x37ada5492a8ca758d1348d2968caf53d1254653d5e84d4f7024863e88d1c8d899d1d7a529544697ad909eda46f952a14657a168fa5aada81) (k 5 9 0x4dd9e5eacca32dc4f4bd8ca6edb22646cd9a0b1c51a264f5212f61622cbd31db6bf))))))))))
(br 58
(k 8 15 0x63c8b1dd1f90ace576a659a2ed322ecf12f4f5a65f952db22e679b6d91b6df1734455d47c3052b351619491f9e95392af446aba5e87d17ab347e324451f9ec849989b2be965054b8dc5c42e226cae65995ea96989aa664cc7625a962db4d3b26a8bc6d1367847e4a9eb4cae91a9e92537d7b1916a67a966fcddb617a19caf52d339088b26e2ed30bd45a36a313545aa71327a5ec2c13da634cceb7aae8db6d7f47)
(br 163 (br 44 (k 6 12 0x11e9b88a2d8db38ac62355d4f642d31a6459425595ecf1b258afcdf08da4d0b11a5eac5a645db217ad32acb56d8d322cd92bd9e365be83) (br 37 (k 6 13 0x13352d299aaa646d4b8b89b52d3390b4c5e956bf33c609be5a93adb19e9f9b7131332971757494cd52142cb36999e6d8db6c8db2cdbe83) (br 30 (k 6 12 0x11b574b68dace91f46525bea9a4e9574ec8dd0ebadb1a66f9b6b34fc9e87d2ad13b397d2753d98845e96d32ae3e59c840f224d84ae9bf19262599428fc95a6578db37db2bd) (k 8 15 0x45a4a4dd33496a653cbd4ce6a3655262c9b23e98d2d339089b52d1b8bb4d1314d45d2116da648556cf022db29b24da617ad351a6e17ad3558ab24c9d33d6a364b55fb6c22c9b699566db7c18d6b14298a3e9b2b6b59665b1335eaca8fc6c4f5414cd312ce42b3c2da61a651a169995f211a69dc5db2558275814f48d4988dc957a495178fb4c4d946d96d847db64db4c69a669d364af678db2ccab4cc6d9b31b42dbe83)))) (br 111 (k 2 3 0x8cb6d17) (br 109 (k 4 8 0x11e59b4ccf2fc0f69523c932c57e2f546d9) (br 103 (k 3 7 0x11f4dd3324d132cd17) (k 5 15 0x2ce93d2d29505371dda61163ba3ed39993351a272116754da68dadd170feb3)))))))))
(br 80
(br 95 (k 7 13 0xa52bcd52448f912cd3246c88d4993d234ea4895326cab64b1c44c7324cab63a7c63aa489a6624a458b353699536680b64db4cc73a953532a6b15aa12bd113489473a8cd4f8bd33d4d336733526e2973d14a8d12659af4cd8d88d2f4bfae2b19375fc95aaa4a75335a717) (br 99 (k 6 9 0xda5493d5a99a2371934cab41ce452aaa5a9d412f1342e3225585aa96a910cf1fc489533d5352a42c7f2259ac9) (k 7 15 0x13b9b96acd1322f48d3f865234a52556251c51e6f536349cdfc137395edc56313b552864a525b5a37174d4ea13d998872bc7f51ea66b59c1fcb1276a654e8f1b22c264b258c2ca3a7a98cd5062124cd4c4dc5d92d32d64da76244c98d89bce48dd1c85a44a1a7685a0c45d1f6692ac91bf13a990b4ed13b389120c8cce66acf)))
(br 77
(br 95 (br 106 (k 4 8 0x44c89af51715eb311363a12609b259a7c91) (br 90 (k 6 11 0x9120d8e39c6caf17a1e506d304848f4c9c465928aaa52c79885e8fad38c9d42f5a66092657ac4163195e869a32bd42eaa2f51b9e889c8490acea0ce52a5493e1294857141a723ab4d5725db6d9) (k 7 15 0x6c95e5492658cf42dd1224c8134cd9388a32dd2abd1825792658849b1cd32a57a5d194589252122cc657a6d0955e9a6232bd6c9d413ec728d0934d7a1e552588d919d5d245827d0d35a51936c4aa32d94257a2bd92549828511b22c99abd2545d0936c6c92644b4d7a25592364912bd6236cc927d828d0859568999c499123a9931b4258e1063a8cf9cc7c930ea49af492c45a61f582a5))) (br 79 (k 2 3 0xc92dcbd) (br 100 (k 5 8 0x2127f28c792a46998288a54226c73887f6da324aad423275254896996ebd) (k 6 15 0x232a52d42d48f6996ebd152699b65b8d3234ab12d9e60846c8f3ab4d7b390254715ea3e889d45ea3e579323d0ea4b92da66f8d34c5aa6099f4708d2758e5b9b66797a91))))
(br 74
(br 95
(br 140
(k 7 14 0x54d3b46d0b44cb31b659d8c85a266799c9127c51d574997a578c744cdb6cd74575676389325cc134c5753d5a9924f562d96d8ab15e9ec2e424f66b410cd5e8b36390b908c76dc9418c7358c936d946599554e5a709)
(br 146
(k 6 12 0x28f1b4ec9398edb44c2ccc7a9a4289a2e6dd544499ec91268f95e60d0485a2e6dcdc56c5ec2d1b418b133e722f4ead3)
(br 152
(k 6 11 0xd3a9ccc6cd754136d172524c9b646cdb6c9829f16f24d576da6a484bd5b6668bd1c2ccd3a98596ab534de66b8ace6d86dd55378bce445d876c8db2cd82c9)
(br 176 (k 5 8 0x44c8fd055f21659cdc44ea6b390b2cc22db35d2d57a44d292535d23f41425b636e2f55) (br 182 (k 6 10 0x9aa4299a2685d2ca5b4c34d673711390aba1a6598932be1655c849095959d4e66848a5af6d336e2f55) (br 194 (k 6 8 0x575095045ab6abea83a9192aea12a09c4426ea38b6288e4494929264c9ae8c71b2db4868234cc98ba1355) (br 200 (k 5 8 0xe288d7469c5d354848baf69095631db61b6831d5a6242accce1755) (br 206 (k 6 11 0x2ea9a88b64992bf39325091925a911bea83a928290a2284a24a09214a6668ba128987d4f54d192bd22e84b378236c6da66699575b19a5ec4f52534cd2f51355) (br 212 (k 6 10 0x2238b1a76750d4119258d673715d505378595620d376992751d394bd174ddb6116db2ad3317ad3ad9414ce2755) (br 218 (k 5 8 0x1112144d11b34ce2d92c49c8e2930a436d0945cd3aa8a9a2f55a189f3256689) (k 7 15 0x2a284d2c99df4c9296d33623257fbaa9a38d043668284a24859b6648d33250959913372763daf60d99cb12b8a53335055d8590b1ed7b52da66d89722ca0a12aeaf6a38ead34cca0c2cabad8d32ad0b1a6db9b9535055d0d9214bd90cce2755)))))))))))
(k 7 15 0x4251a3e93a11ac988a3e49b048492728e3210e519fc935a8a39baf49b96a5587f2d51f8cb348fa4e3fa22499164e95210627ad511518b557b3cb71564e56a1d4b10d29a97acd55caf24c36d1346a4ec133e3230682df0b542eaa48847caf8da173915e918c8ea224754243f96d1f44592c71534d636459561fdb62c43c95349e329e8db42eaa7511e5ba0c4495623cb585b257a27241c2c5b106b9c6d5ed3))
(br 71
(br 95 (br 109 (k 4 9 0x214bd25d4a4c952d3304d9) (br 139 (k 0 0 0x0) (k 6 15 0x41b4ccd15b23713555314956a0593a8fa49912d324498a7689b64c9aeaf45ea7c2257aa90ea204a922d0633897a7aa0c65314961642d66558d924cd389c84418c18988969a6335))) (k 6 14 0x1931b0979d91646636df2dd0b1562c4891fca3a123fb344e57ac147c9333ca58ca8222ecd2a592db0fe46537113130993eab26ac94ea17a8fb6c8b0fe4ec6d0b418ac9532517b1922592d3))
(br 68
(br 95 (k 6 10 0x8fcf52236d3e4f48d64b1c36d064647d3ab4c19d8e57a12598a9152670ea52916712aab769af48da262bcd92f6164d5172f5a6cd28e4f922d5) (k 6 15 0x4886da43196693a52b7cd5232aa9194691927522c1504ab22ea0932c92dc4cd1b44ccd64b1c25c8d2757a57a3e106bd47cafa3885916578b6bd23e5e91685a0eaa10b57a22a512e52af592d3))
(br 140
(br 89
(br 62 (k 5 9 0xc719e5b9aa639a44893b4f9dc6089163a4c20c916d96e5f8529d5a6bd0c78d9b71f) (br 50 (k 5 9 0xdf12264b1c3258e60c2c6091a52b6cd3083639be9b89d69abc2447120d8e5b99e6da4c8d9b71f) (br 32 (k 6 12 0xa52c4990c694e14639bf3d19a326ba58d7127d393276a51cc94e49f9e9c5550838d91f24ca56d9a76d0cd6d9a7370c72e2df9d8c7498dfb297b13) (br 26 (k 6 11 0x28c9f3045b2bd1f1be8fa44639a615e992aca3678c149ad424d6a848db6f96e5f9a6bd18e4fa7442e8eb893ed5) (br 20 (k 7 10 0x37cd517a4c9ab851b6265a73701d49aca5ec4c3691a6a99a3557b250daa691a3059a6adb4668df5e8cdb6d543259a37cb53257aae857a76b50ea49962bd354cd9289aabb475c4529266093b3919ac9b68db34d432caabc4eaa71) (br 14 (k 6 12 0xd537c6d9a725083a393eb18c164e446a8d552db424db669cdc35676c08d23052634eca37cb55ec4c5a89d2c493418b124c422747a274ab24c962d4b13549327484a94ea334bd488db4f8752f59271) (k 8 15 0x7f2c4cf34c9342c46d8e5e9be17a4699b85564936d9a7251219e90b31cd392e441e99a46893529aa1071b34d0b1ddb42fcbd24db669cdc294d51aa699d86ab1cc1498d534eca28c52b4cbf5ec4c4e59aae91f2f53b23edb17a8fb4e7a34e6e22cdf4ec9355d6589834cec69abc6d97e35962bd24e4a0eaaed1c66dc44c98247d622bc75529264ece49f326da42cd350c31cb19d9612c57a49c4eaa71064b1c63cd463cfc2fd6a52b6c6682546a864e9aa699d848906c737cbf1324eb4d5e4dd1316a6f9167103b565b65b97e295a7255e84d4e31b1a6db5b63e11)))))))
(br 109 (k 6 14 0x25d26338e267ad4c92c4c134c24d6a60cec5356d1f55b1c56a608a52c5a71f11b4f92ed91623890952956bd) (k 7 15 0x226d924d460ea5b8cea321c9322cb169ad441851c2cab44d2264b1c365132acaaa8ed35ed7442d8e31cd9ae82a7575dcaed2d26c7899569f146558bd69cd42bcd92f696bd859ad8af141b2d2d2f8595618e93162bd16aa096e58b662721)))
(br 146 (k 8 15 0x33cdf36d1724c5a8aa9c509305b642ccf6697ac916a37cc79e8c9a69ab4126637e7685cdc1c592aa9338f863abb0b46d5e216a322ca55eb4c505379e8b54dca92bcd33690a469096a857c2d9a16a5d1b4579268d2baa69921ea14d51465798e64af4cd388a92355d534d533464af4825346d2148d354cd10a1aa9956529304c93a8c13552636d9e7126afc36ccd3556a36cb7558aaad59e638dba08aac4477212bd14a55a3f39699314e45aa123c932609625e99b5528eaa8ea47d559cb4c85a2e9d9b7370d3306fa9e91a6ad057e7d) (br 62 (br 95 (br 170 (k 5 9 0x10b1b73726fb556d130a9a428bce5295a9b24cd5d45d7b31) (k 6 15 0x15f4dd411a66c9e452d7a6a98c47da663a945ea77132668b82a69dc4d6a52adb4b57d372656745e723653f31)) (k 5 8 0x22694b1d3d19f3713eab16a639b66a983410b7c7a223ba3e47e62d3)) (k 7 14 0x1794e56a750cf1fd6a5eb249f11a10b212046d5a8ba2d4b13667a27eba6488bce5470b546db29f3257a6aafc272b53a93e34ccf649dc679be8d9aa4b91f69956638c76493345c36c9f6c99eb52c499324a53557e83))))))))))))
(br 132
(br 106
(k 7 14 0x2668ca4abf48cdf0b12764dc7ccf18f2b2b4df918930bcccd5ead2c4cf5f892b3c56afd6a19f1b8cacc459355552541867c9522485552c4589524957a26e2f1f0752250233552cf12a5b55d5eb655a06d998eead136bd09b48d3356aca57a2241b3c4da8e41a371f59b4c5f8cd2bc2be5723a48af46cbf568106c791c7ccf92a6e554a2c7ccf8c8a0a4e97c7c2b6428bb65a6cb)
(br 102
(br 146 (k 7 14 0xd30d354b3c4ed9e6d8db22c45956ad4e51b698102a167d559214946aa6cf2c51f91858e56cf1119595733156d39b91b5bcb7b3d238cacc163299195669a321a7374667a2a7238fb2c91a36659a64cd1b48cd3678cf8fafc9499e9993326723559234dc5ed4220e46df465662ad234659628c7b14747d6b55193732aca3ab667c65b6a7) (br 154 (k 7 15 0x1a63d2d40ad67ad4bf59923558b3699b62465f9a72965d54246cf50e141b669ca533aaa5432e965f9534ae6e2c494a9b5569cf42c5a69b933918bf34d23b48cb4ad23aad2413b5254edb34cbfa391b51d3a12359ab59f19) (br 170 (k 6 11 0x14959a7f331b28fa72659a7191972148d2926e32c598a75ab6cab34d2a2acdb34cb223e95902db17ecb34f0a34ccb36e4236529626bb3d) (br 174 (k 5 8 0x6db64cf4a4196a74a4d94a8891a719528895a6cb3d) (br 178 (k 5 13 0x9fa9690956999465f996599a662575536d33d1a749) (k 8 15 0x1474e49fa491f33c9d36632568a497aa10b3d2902ad195536422c7952769cdf693190ad164899092f5e953c51422f633b59e84e4753249f9ec65610b39eab70aa50a1a4851b649d8c94b4653734c69ed67a1a6296db53cf48ca74d9c2a5414b6da66a72ce7a1b691a9cd32fcd94a88d956cf364a75686d95a5fb646da373d8cad43663219717196bd31cdb1976725ea3afa46569a6a23499edd4465294aaea325190db2b4bf4ccb364a329b9a6959e8a727a952fc6794e6cab56b6d))))))
(br 146
(br 86
(br 103 (k 5 9 0x16f9196b48d1b2ada60f646d658524d5e28cbf4856ab31339b91b69851d4e46a9) (br 111 (k 3 4 0x1291a73d324a7) (br 101 (k 4 5 0x9f9a7292c464aaa54e471f) (br 100 (k 3 4 0x484854e4a7) (k 6 15 0x167292c51f29c53a8c358fa50aaa26613949e929accd42b32669aaf499c855b0b7a9a673d588294fe9b2ad1b246b9af4a90a9a2a5e9ea66aac863e4d652d3)))))
(br 90 (k 6 10 0x48c2db2b51a7a909196db3c9e99e4391e609b65ea4c699b634d2b142db5895f555238f8b334d21256db67afc59a465b97e554bf28e67c65b6a7) (br 74 (k 5 8 0x93224cb18e6f982a72c464a333d11a6494f5d13734cc99493734cc94667a998b9b4cc948e3ebd) (br 70 (k 5 12 0x166cf4a51f1fc6d966b117ebd13e5ea246d96267a3c5ea6c699be5e952a10bd2fdb6a7) (br 66 (k 4 7 0x1f45d1b55d16265af48ca9ca1) (k 7 15 0x99c9d6f37ca90aa5d143bd35a908ba3d5146f9521a6db28c65c84bf1527b27cb123e94dd6fa7d29a8c9b4698d39b8b129e333d1a691aaa649235395367d746394632cb19977369869b2e6e4cd2b4a64626e99a46a7648a3ac632bd))))))
(br 94 (br 158 (br 101 (k 5 8 0xbf4dcc91539b8a320cb38c992df1398cb1c8fa3664a52d3) (k 7 15 0x8d86492ad91928c92b1fa9844d149546a5e09a94d148ca553558b4d2b0a5ab6a1d1c56dfc99d8d3969a563652b5195627247ac4d924db6bf0b529695224bf0ea648b59cc65b699a9c5ad3358d19699924a4c937e6eb3)) (k 5 10 0x2c5bea78cb6cbf34c9d0b16998f330d332cbf5893f29)) (k 5 9 0xc734c6396e609a69512346d9e5b98e69a845993d5393b1909daccab6796e554a9b3d294bda6ad)))))
(br 136
(br 108
(k 7 14 0x4aa6e6496adb2e4af2dc6394657afc2e5b69da56df4cc8b96a99972d31331335555b2129699ae5a695834cbf5692a5cc85194ce26172555a72146596d526e26e64a4edb56847cb5214ad5167293b6e325fa160a39ea8b4b31d6149ca2c6596cd)
(br 111
(br 106 (k 4 9 0x2d5134ee6e4bacd1942cd3) (br 102 (k 6 10 0x28495b3d190ab4a8a2cdd4224294cf4955a8a1648959466da77379295b49d2951ca5a8a92c2e32a709ccf5278c919949a628a92c6616cb) (br 146 (k 4 8 0x10b09eb24d38599f2116a69cfc649a733) (br 94 (br 158 (br 153 (k 0 0 0x0) (k 6 15 0x4d4ba859d55752953a555956149212a52b2c8c8e29d55caa254c236ce41969d9ca16912a4325194dd4b53ad44c59659d145392a5c96721)) (k 2 2 0x54d33)) (k 3 3 0x34c4cecacf)))))
(br 144 (br 102 (k 6 13 0x4d54516a6a8c9208ca324b22cf222cc539f66e16a3291b3938cf42d585294994a67a6ade434a65244c9234d52967aa2d245fa262b6969b9962cccb51692950c72fc8599ed3afa6f25) (br 99 (k 4 8 0x14e951a6cb9e9355caf4698bd33eab2512ad5) (br 90 (k 5 8 0x2f54535415335569991e589324a9928a9574a3a72c2cd54d1529bc9572d3) (br 106 (k 4 5 0x9284eaa55a575352b572d3) (k 6 15 0xaaa6e5ec942e6aad4d634ce3e3248b0b922587d2b722a72257c552a592ad2677d5561644d375559e4dd7555485c9442e4b4523e94a5f355e93ad3))))) (k 7 15 0x4cc2d5925ea33252665996a8cb5433d2954e6a0c6912ad2b355a2a6f0b1b6b1b3e4a4c53d5345694ba3cd45f93f4d4b556a6f2599b4c2672508f9269baa64dc966665af5a66ab042a6b50a5cf57b3369ce4274a49aaa90b33dab655b3d0b56ac242ccf92859a2ecf15a9d42d420f645c5d0b5f8b1993514a5694d4d513553a6749574a4d1434e66aeab469836ea30b33d459bc9467aba92c664ecd))))
(br 146
(br 144
(br 105
(br 101 (br 143 (k 5 10 0xb324cc72bcbf2ab5319aaaa8e97a4e2be17632a75b2a6ad9ab413029c952639aa5e99b1b) (br 73 (k 5 7 0x54ca90faadac73d5441fd5a6a95228e8caaab15e98f0b) (k 7 15 0x4654115a6a97a22caf66953532725f953131620a33faccbf569392c59a6a963368d53b8891aab15485197eb15e8673558f0b16266ae2aa9aa64d44c688daccde63841d1c8ca45390ca46a828cab5633d))) (br 89 (br 143 (k 7 15 0x292a6a635f59d4f4bc6daaa93d4c9ab3ea7aceaba7227298c2ebec8b0e55d6754efb7b067d5a5ea5c5296aa912f56a9b813342d682a2c9e16559b77319bc3866e6c9c993c3337bb07f9ceac9cb0266ecc4895a64e4d53af8a991abfab4c9b9c6d6309b2aeab33) (k 7 14 0x25d274cc7f56875224c7ab9dc46932614992fca9529191fd556a9196687568cc75aabc5694964a72bd0ee4186d11346e8e85a66771355a4a9aa529390cd37ea7471b76346c4b8ee4397f0b0ab9baab335eac455d33569aa2662ab02ad594752348bad4d53b90b2a699c6d5ecf)) (br 92 (k 7 13 0x46a7aa6abb470af67a168fad425e8e498eaa523e4cccebd2ce9889355e1642d49224d242d5e5ea662e6b1ab699df48d27ab52e6adaa693d063e25c49d051923562ad0af5a957524af4c59e9991b15b418f91958858d94316053347d49528859e5374655d2a57b392164499ec9) (br 77 (k 6 9 0xbd2bc931195eab5512aa4989356ccc8904bd56a62b6364e6671f0c930499a26479b457a2699a6ea923e49a26db5694acf) (k 8 15 0x22d8ebd18e4aabc578d214b1f1c4b75ea244192e4e56a579aa3483292e4a99c715eac436c9cd05558fb3caa8afa38db2f6722587d45c6d22d229308b2f4abaaa6e1f4af23d311926695e590bf4995e6f182b29923b99a3255f8d8586696e7708b2557e5ba4c3591aaa8fa98af5620da23c832dd333bd24525b63d956b1a2e4c63699a4c8da2eaf67893d6c09ea6318953b9555e95b1ac83505170b155282aaa4f5b5cd7e3b956282aad6d9e2fc8b24ea6db2a65ed53af8a93b89320cbf2adb65e9535fd8d326e71b0aba2cabaacce3ead)))))
(br 155
(k 5 7 0x6d97f471265fcf437db6cf25666b2c6f99a5b97f33)
(br 140 (br 133 (br 151 (k 3 3 0x2bca6a92c7) (k 6 15 0x17e5997ac133c5e4b38db2d5719a2cd7e67abca3a36df0bd2bc5fb2c975cea654d71abaaaacabea4a9aa0a8ac7)) (k 5 8 0xdb2bcdf0c7899bf3d27b5b1139eab6cb24e65aae57b3c2fcdf2d68ead863a4c63d24af32d9f1b)) (br 160 (k 7 13 0x2342cebf36e16538cb23664b6e3e2ad9ead11f2c55a4b96e67a545f9628f94e678db3255ab535467946598b2a8e9eab4b915ea7648c95a9aadf2726492e47c8599e579398facd6a0852be1667a3eb55c9962d4a711a5ac7d4d16b3d5f9aac7) (br 100 (br 185 (k 4 6 0xa7a8e97c2c2d4ad859bf331b71f) (br 102 (k 4 7 0x3bb3caf19e5797ab347c8599ebf17a8f95ea7) (k 6 15 0x2369fa8e9ea66ad2e4598899463bab59e99b04a90a956a9d1f14654a7a99a3ebd17aaf0a76fad4554db8f90a5788fd557ac7))) (k 7 14 0x47c3936c66abacf1132cc9b2ca5ea3e95639aa6d9e4678f24d9a4679825b9bead18e60a6408b8599f1b49ca35691f5a9aa46c9cac633c2c2cd679ecad8e2caac90b1d4f2bd2249517ab12643cb5432cdb44d594e449569aac11794e58eb5aa89ea8a9c96a224a2a8e99d6499ce6aab9c2c2accb51eaa8fa9c55692ab9338fb3d9abf))))))
(br 147 (k 4 6 0x514b54e456db6a713b304cd6d98ecf) (k 8 15 0x12345c89a76cf1b669d1ca49b70b13d53535ae8c7679621b659b4c5a9752a6ada933d36cbd85b1c63b3e722929aab4d52f42b4bbd1d3594d742f5b6c1ce45697a5aac46d98ecf60836e8eada7c8d166639b7895dc6397a6dc2c51caeb25395989c95ab35fb3c509474e5661429caccdb56ac59b1b2764ee164e454d3b9cac70b163792f35b0cb2c5b6a9d1c6d8cb36cb3b1afe34cdb2c68f2929263b3e37452769e91358d7546d452d4698db37e365a91ba2d1d622b6db34c2d4c7c699a64c6e533f)))
(br 148
(br 102 (br 140 (br 147 (k 4 6 0x59d4923691d74a6d545255d59eaa48eff45) (k 6 15 0x13ea3d154d4d414956afea3d3d79a2aea3e8bfa8f456f856b6d3f5a9752d4b3b5b45ae8aea92ad5367a15a5999edf2d66b1b)) (br 158 (k 6 11 0x2aabf324d348c555922bda6b492b9b8cb3654991ab429265114752aaa52ab454d55a4915a4fe242b4b246cadbc8ad114a5d48be96ba91b28f9652b39) (br 164 (k 4 7 0x17f652262ae666fd5456b4d230ad919a745) (k 7 15 0x1350b1a558722691e65591b2c39f6aa163555f66a59089ab434cdf2091f32cb22549d3ed36aba9099afcc948e9a609554dd231339ada4c956a242fd2334eab9d0999239ad555b9106992334d5a59aa845eaaadc8832c8591ab51345155a2a6f79)))) (k 7 13 0x51cb50d331ca7a296a34db3270c7a29b25ac6c09d33d6aad51e36aacd4919922fc5e6eaa2963aac8d8e57a3644d1b36db213991a268b1525c966df247176983896ec746c9fb7c952cd6a44cd332caa95e48d82091d56ae57a3ed30d2c15aab44e54769a6e91ae4919238dcf66b21))
(br 102
(br 140
(br 147 (k 6 12 0xfb5d264a49499d8b365a9c54d66909b6cf1662e25eb6d3f525212d67ab118753859b6cd35aad71f09f8f2a737c41946b527f45285b65fa3614691a9d96d9) (br 141 (br 154 (k 4 7 0x59ac489574b51665fb3c659671f) (k 7 15 0x459a66d95a9fa762cdbe33cd9a7a542b49ea7fa5a7b0a31d32a50db2dccf31c33b2e9e2cdbf7512131d7e33d66b509ed1d4348d669f93d4fda653d3f65b542b4cb6d939a98c79ea92918b1ab665d1c65966a78ad5ad4ca796a6fce5239093d9fd1432e7232c7d2b53aa69122fd9f5d)) (br 144 (k 8 15 0x116d32bcab2dc9f33c515b29aa3edb16b2ae7a6da465791348caf678bd5ccaf85a3eb3056cf4bd42c42d6359a2f1f6996e34cab2cdbe63a54559668f8af5cd1f2cccf8589b967452c6146d99f9663ba933d4d51f6da9ca5af6bca8e5599e59a3e1b34519db184598f812cd5ec3b1e31cab2ce3f3d8588fb3da6bf1aa9a93d29c9fa5f0b17ed9aa94742f5e27a97d573a264ad13fa9ab6539b285d141a73d35ab2a2b5453ab735bc8568cab13650b239355758b534a6b646aa9b0b2c891ac4a714f0b598b1841d2ea6599b669cf52f4d63ecb) (k 7 14 0x10b44c11aa75288fa9d2aae8de8b8ad5a8bd2d69a52cc7a29450c4555554d50b6c535455754f6388994656a9d5d6d8952a7455762ecb15b589a66aa7a6ca1614e4e93e85a5459ad491a76a3a174512a5a90ba2d749d8a5cf62f5506ccfd5d2ab495395a59d3467cd672df))))
(br 86
(br 164 (k 6 10 0x61499d54d348c19f5569a6e4ba46aeb541a6651a769326ca1a65f993653a8653254a2d2d36acf42ae965f573645a69ba4647eab45) (br 158 (k 6 11 0x2aab4b4ccf2ac4eb25372365995548c8b2ce161328b91ed32cd3a53abc599568d90b2ad1b698d329db71f0b4a2457ad299216a96989955845a4e51a9d0b5fb2c2aa8fad5b62aa89afd96d9) (br 188 (k 5 10 0x4bd372b2beae6b8aae2959632db35511f1a50245a56599966cb548f99735) (br 194 (k 5 8 0x15936432539aaaca48db34d091b653923e6cd66ab4515ea3a3f35) (br 200 (k 4 6 0x4cd3f2a4d50d9aad1535) (k 7 15 0x1b2d5099aacd448db34d324acad21b29cab355a289da6847cea589666bc109d2c44e96b4d9c9392d732c4ab22ab651d4b12d4b21623d2d53228ccb36db27111f2cd3344cbf48cd3aa969b288fd557d6666a17e69b3355a2a246aa6a16a99146659b6d938899d553551513b50d90c264a14a5aa8d95a959365aa32d1f2d66ba9099a245f92e6d992d9aa96a1b259105aa0d94e559aaf0456599aaa268b9d))))))
(br 158 (k 7 14 0xa4a6a8faaca329abc8e24ca928fb6cb717a8f8c9a4acc42d46559372a51f2f44ae6e1ed24c959a542acfa8f95e1aa29e727d324a947caf85869a371f67822cfa47c4d1b6cafc95871646aa4d495558538a945aae9394635a367d2371f12a57a370b5f84cc2c9d2c5a6cb05ec2c4194689b2cb35f9454d555918a3e249929a4cb2da62cd9289) (br 74 (br 154 (k 2 2 0x32d1f) (k 7 15 0xa685a94e07d6cacb4d51afcdf85a27550bd47d4e4eaacd30af67a165e847d54c18facc2730b526aa2aabf34e3e554b5aba8bafd376cb2c04ccac9f6ca3e85b2d7e4192e48ca9598979b834952b32fda6d5)) (k 4 8 0xa3294850cb44eaaafafd2314a65b4c919a745)))))
(br 106
(br 144 (br 101 (br 105 (k 6 12 0xa68e617b3d46531a5aba54d1c22f4b6055d42d07552ba5916e408fe4c88babcbf0fe41addb22fd263646d0736067a6149d621674153d178fa16ad0f24c93d2a55a2a52a91) (k 7 15 0xfb3d4c54529693d54792dea5cac4193da488398b1c1163ba4ead11a93a7c4c5168ba0db3194dc11b554c227ab48309e9f45846d5a41a2c81398ce938d95654913f3d1625e94a4fcc51916283638954884a8951b55a4cb650b2c55ebf)) (br 105 (br 72 (k 4 8 0x26502369165257a4f552ad0d23c95295) (k 8 15 0x6544344c4a8da5e9174704ca933d3eaaa12b3d515558cd8c4a8faa3aba3691a592aa9ea32751271846d2752a1b5021363dd9d1f4c55245c7d0571fd336c9268b5b86c9268b25425536cf5888c8b24791a4ca04d916e4daa449a2d6a132950c5ab7472677b267136ca2d7e2c4491a41fc3d3896293b6411755535b2b49848ba668f88b85aa57aad13d4a84bcf4df293558c93715d49d3aa2a7a54d248da8e998fe2d616af1174a8a949e931f2f55a1ed332c4a3a5e99c2c4e962216a6a6b195268f1b41acca592e549314cd3f2368988b41cf68e52ca937d272c847d526fd1cea464b2cc45a54130862248d91e8aa47d0b548812a48b5acf55a1b2a3cf6ba47c23c9b56906cf09756ac66ab9)) (k 7 15 0xcf25d232465a972679830b08326cb56fa9c679831308cb3c95a9cb16faccb713d5353348c237314ad164caf2556662ab311f4adae9312b4b54668b0b6c814b9e95f568ea9342d1633a36d98995d59afc262589b2bf2d519898aa9229eafc15e33937555fcc4970fab5466161555fa47311495f92e9546566c7))) (k 5 9 0x1beb18b35a93e6384f9bec76c9831b16a609b24f98f27))
(br 154 (k 8 15 0x1992c5b6bd34cb28f6a0962cf1476f84f5a64e49f25d3d6393b1f14623ead4a9425f9024596663b3c67a7ab15ac6c2c51b659a62d67b3f1a66789ec7d3333d7e18f1336cbf3054e595332671f09d699bf471be9f5c8df2e4bf2d454db68997ea71965558e0bb475554d69cf469aae93982a9a371f11f5cccd7a2aa37d3d45d3358a3ed329e53a3e99b041551f52657967331654995ecf127a995599a371f6988fa66931a4af5f8cf29c9d60ad55b21) (br 152 (k 7 14 0x2724e4f236ad2a2b7c53ad4296d327edb9ca4e8db644659632c6d2a59252c52a8b392d24ed54a2952aaab48593a54b25a629cd35a87d0a73c8d28c9c42c67215651ce54e64a544e95289192224c24e94654a6cb70fa4a94acb27238aeab9638a592e47b4c9f2bcb736ca393e46d135b672ceaea5155a4ce9abf1be5b9756da9c466cabaae5b321) (br 144 (br 108 (k 6 12 0x136498a54b91ed327caf2a62badc69946db07d23d1f4a95daaa8a0e23292a832366d99c9f5aafc20cc9152ad6d936518db95a6628e46a708937d2a1a663c647927d4ab9) (k 8 15 0x498ce41a9d2325c8b8de53c64c90831d452a44e218c8348d33154793387d2551729d46bf0fa8fae45caf2aa9530a555697174ce3e12255173751e46d29e4e62f45588ad1e4a52e4b315a1d56665d741855a1f4935c9974f0c956973338588fc5cb324cb94eb4c52847d1756b4ca7a2aa48b9465397211f569725996f3369abc0e27d47d4e5b858952bf69ad41f48923c9509548aea36ab4b92d562112d3324a2aa4c68955898ecb0a53eae6164cd234dd193243e91e59ad4a92bd4edf)) (k 7 15 0x8fb4c2cc975ac6c6999608956d1569588b3abaaa8eb390c79ca36c0d94aada453d153a16656d14653683ace49ca54f227ea75ab7c37c29ec614a5aa9e7e6389fa9d365c97edb17e6fab64dc8c5a8a29b7175694f5cb4e7216ad5a7edb34e4e2d52737e36d9))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, false), (107, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, false), (107, false), (131, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3.main
