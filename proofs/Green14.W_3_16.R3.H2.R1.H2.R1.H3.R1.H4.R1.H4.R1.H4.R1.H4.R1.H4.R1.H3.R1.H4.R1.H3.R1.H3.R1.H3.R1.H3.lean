import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3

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
    ClosedState 113 238 (0x4000030000000000000000000000000000, 0x120784100000000000000000000000000) ∧
    ClosedState 113 238 (0x4080010000800000000000000000000000, 0x4001207a4100000000000000000000000000) ∧
    ClosedState 113 238 (0x4080010000000000000000000000000000, 0x4001207a4920820000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 105
(br 141
(br 93 (k 5 8 0x49d330b749cbf378b799cbc529424e9521e487414b14f8cb2852e284c13557f17) (br 149 (k 6 11 0x29eabb3d67096c9509af926bbc9c5b94665966609622dcb3829454c5415f99f170deaba825be2f2f) (k 8 19 0xaf96f25424a08fa99cbc97adea78de2dcb31cc613f87f4b846b0575354a15fc5c2bb235ad1799c1c286b249902032d4ac7bfccc52a6a409f42c432e66bd639bcb483e51ade5e2ccc5a9eb70954bca321d7a6599e294935897e204a559dfc5f96e4b52f4ceffb70a592ae26a93ba9050ac4bd2fcb352ad65b9039b0872550a6c93a6a8935ee362e31c8baf52f2bccf2fd0b9fa7ca284facccf2dcaf4e8912752a51569267515e89561545083944795152a46c9535609171f542256131d)))
(br 131
(br 142 (k 5 10 0x4bd4ba2aa26cd3d791423e8eb5d4944a88d609b309) (br 107 (k 6 13 0x2ad5b37d3c8b11abec946096254aae28ca92ccb76c86149d4b10a9b2a4c72b62dadc2a68aab5e8ab2dd5f3308bd24932bd625490b09085529b210aa5ab3255e93afd) (k 8 19 0x8299d6f1f45655350e9ebcaba99a9b27504ae853c9e8aa6a832f1ff174945064693a4b09097574d991bf5192ba609276caa2a59174968a103279f8ff33d17848a5a0dfb634d41aa5e8fb7909d5d16c836095227a65a533350d4b292a0c8d35267258485d519304a9953255052333a285ea14a9266a0a7a9aa52929ab093a8adae2c4902beacaa6aa6b596e7fccc99ca4836c89145d199f852d59a2a823667b234fc5d54b59d3d91acaa0a9b33296296acaf4c192cbd352b249a0dfb55)))
(br 139
(br 132 (k 6 12 0x499b24b54ac109560a1450ed6959435295527ca29b32babadc4757eb79fe4f8910815f96f2b27d4a254ea286c123a953e89f3fd0acb14958582256c1ab90a8d1465998232cb34a865a94955fa26d5) (br 147 (k 6 11 0xbb4ed0b4ac959775725ab9c942ed834305390f8f295832f1ae8ca5a495439591685a8c294bd2a5762fccf95b541be5e7f8a7a8b57354586d343496561bd3f3fcf6b7) (br 138 (k 7 13 0x14ab32fc31e5ebd2562ee86b72529592d5049dd545e9b2bb4ae5ea1b045f93350d3e4bd7b4a53341ae21613c8e2a52a4c1214bd5d86ca7cbf2deaccbe56cb0c758485548b34a9b21975913e5bcbcbf10695a8d7a25ab9cbc970d75e94e5d9665b997590b7cf89abf52c944ed714f89da5b3d2832f2fd764be56d5) (br 159 (k 6 10 0x4ec65912bfb52bb143a28bb60d5460d8c2de871d35c32cd54952f24ba95d8d5306c62172f55d25aa93b495af2d) (br 162 (k 6 10 0x1534ac489525e9b142957bab2c25ca9216aec116f55ea69dac72f2626ca161539f25d31528b12f4a93048946c949e854acf6b63cbb2de5e25f81574bba184b9bd430875bcbc2c4e24398b5ba7d9733) (br 168 (k 5 8 0x12b50c296c2a1b049ea0ad50a921d3e2db1ecb085675962767fa9ea4d5d8252531225ab2d) (k 8 19 0x584bbda67aa0a62a931a8e8bc96381aa9496aaca9e88525c7faeca9ba8a5356bac120a5290a4aca9cbd6e1915257f5ac93aeae64092ea55d56513b97a15822e3894646150a509539d30482dd44ee672f658c121c44a8cd1b1a37afd051825e97e6796f2f6a82f4cbacceca7cc45954a4697a60d0454d2342d4a2c489469aa2457a2c452e35834992cb41969f2ed6335e924ad5394a3a988cb3042c8ded54965ad9)))))))
(br 127 (br 107 (k 7 11 0x2c459cbd1399b0412a52ccd825fa8c3eadc2928d6094a2a4855e9554be8a24c97a76a2af62b250a7a836d25f496094627e999f56e2a4a4b1298af44be9298a825fa964b2d12a499765b88524d4a2dd3a2dc9d6c896a268b2529696f89cccc4a6296c957afd12d60a9a25b33929fb09) (br 93 (k 6 12 0x44d1692a7e2be675728292a26494c12147b9992544d33aba1250509b3a1c509826aa4a972668490620c8f2fe4b271aa41852982589164a24ea535612b7) (k 8 18 0x1fabf33c59d2561e7697b2c505fa4ee5a9992d9794d4cc8b5e55d93832e457d0d6aeacb2d5064a4bd2589a32494abcb5332670924b27b19271ac2cd4a4293a8cd74d9166972ce37a7e598ee3f95e4bd8f6e524b3cb4aec9c93aba3ca5aa0c9499a9713464424fd44d7e5e96665d8f522123e8c25ed4d8f24f6724e999dc4bacc8b10e3b9664b95f63cd879505692cf2d2851925a99a1293d8f1a28284c8d3b4cd2f116bcabb2725a328f2a0c9492c4d191275f926559965995e4bd8efe9126694aae2f6cebb8a13b8a54b92529f2d059b04a12bd2e5bccc4b54191a7a94a4a99c252212ab12f492a5a4a61299a44ce25a8acbd090ee4bced134cd07552662ba54c95454fc4396733426ae42ccb21299d5cce425333b941426ce1deee4b8535293dccd5b494cb4256e9f))) (br 133 (k 7 14 0x29d571662d649af5fad70439ae64d4f1516729e2b4552e5ebf0a522b5514d8ab5d6355c92a834b24aa094eb3d165e48b1c22b595ad495165eabb3c354abcbd19aa8bf33d57958bf48cfc7e85ad596b97e8b2bc9da8aa7159a2a96514c0b5ca755d59a4c94929fa35c9160d065e6786aaaf5d5046ad552b9fcb46085797ad549522496561f4a755d4d11e60c95af27) (k 8 17 0x16e5e4453a895e3d2d489768ec8c57d6f4ee66848ab15f99ade7e27f33424306129fa675704babb575495f96a2a53e662dd2d4ce7f2591b5c4744fe4a4ceaed791b1c5e81bdb260ccd576383d956659773364c559965dd5d6e5f85d996b735cfd9f85057633906b70a9274bd4f8ce5b906c71415eb5e2a16ed92a4c1122bba3ac714955d82d7155c08b729efeb6a9e2bcb75d8c0ccd6d5653d6bcb4639ae2dcc735e67452665dad6a5cfc538a72fc8b5d8b730499af45bb65af1515e2dcaf488294a153abc37add76fd919154fc2dcbfa2a96ab8a755c8b5067e29daf2395cbc9da92425423f65ecf0535576bd7ca6cacbb5b8bb61d5f9792b52573678d72ec458c153a672f1835750c14f2f55dae338d92f63a42576b714e5fb564727))))))
(br 130
(br 99 (k 8 17 0x135515494ccbca314245d32548fa2bd8acb247070b74be3f4d1523c98b2512f52519565414fc2be5e9fc748ec8c3fcec6294b5118b694e819506ad8ee6589f064e22931756542284934ca144c84da7c59244bb42a94a4ab63b9663888356d495089b52a768a12224cca38ac45f95e8d0b1429f426a452650a3ea842ec5d9853250b144589e618b12dd0a9d6c82fd3e3a906b19777928bc111a42e44428c2468fa41244a154c6c548355193a928911e55128e99a8a60491a4aa2b11629d1494284ba447938a84d92a6372d) (k 7 15 0x15a2b4a9659aa62c5c62abc6d98abf0db32cc396971a8c7c6285dd5c7713e971aa3e8996293ab78fa560c54fc9d97ade2647c5bd0c5bd5d2f0b7a4aa2d58b8af14e5793a4fb0cd52ccb73160e2a4bb14262952599766192521d355f9715bc7c2a57ea794f5794f5b90b2ded62de672f176619495652b4944ed156e0a1629aabb2a57f17171475864ed9662c1e36544538e25c5596aa84d72c47d2765ad9))
(br 140
(k 8 15 0x55c9749d0720e5fa3e93895515222cd1ccf30296a8a67a4f2b0b76093e2de5a30e4e4b63e3052d5faec5ba0e5294353507a2850acabb27cb129451d0742a4e41899a7e5fd1d5749d76b1d16360a730d1793a6745555221868fa2ea6b5c8fd1c268fa62c741e68e295231b5558225f1728ea29855d565ae92736d871b96b1c538bf33cffaa8cf29c29ef2bf9589991697a94b329dae35c998bf2dd32459871f17e8fc9c266d6ae91f32ca1a094eff12e9fa4e5fc6d763fc8316ed730c1fd33978ff358c54392ac14e81969929d76ff42d4620c26a9a41d546a90a4694e999872b0c2ae91685ada53b5c35c6fa095748cd532d1b998d527532354db53986bb578b8b1a5dcbccf282999871f13d97aaa5da7f2304c94e9f6365eaa9830b186539832718285a9a51b5d8f15)
(br 95
(br 132
(br 141 (k 8 17 0x1815449aa3a31cd932e9451d1d93a7e95a3432ca556a56a10acc5d6f57d3f47e7645e569ad044ad434fe4a8e93f2cb3ba48c74fe6a4d52ba0e448fa2e9f94d4764e958a1a2f3b4ae8387292a8a9a8e8b6d1e6a51d1d9fa564ad5745535a0df4488ce45d5a8e977731474fe4e8f94395935a0da423adb57c8faca35d1d3b9384ad1c549fa6cb0c9f2de7ea2d2c609fa3e94a18aca94a6ad25154d64e14265aecad8b830c93a3a3b8f28e32d768ede67f23) (br 139 (k 6 14 0x25acb16c65cec96a7665a8c519fc8b27a9da5b7b0ad5554727d1d4b8e655cfe519533f12b609aaa1c9c48ec2b594929e8614b3f35596bb0c51f4a56089127d96c7) (br 127 (k 7 13 0x196a1cad2316b16ec6306960db20c9f92d5e7652e46970d532d25958cb4ae965352532e7652e46bb2deab8d54d52da59574ed4b2ee461976f52d2595abc968c12bcbb928bb2bc65d2e56a315a304ad286c64ed3d96afa57ee6b49255853d5465652529a189520caba8749a58a4ab4832ee4727) (k 8 17 0x2ab3b2ed479fa6a276a4cfd4f55e97252965d98ea799f2901b7472ad8265d2ca5bf427c632acc3a5aa51627654d2ca59536316e49a8e67d5d2e10f471573b36d7615252b04cb314a3926fd63861d1c9294a65b6ca6a4a65ced5f1f0aaac2acaa2a0cee7e28e8e5da9e6793f2ae659faaf10665aee3f2b0db4fca3c9549a5a763f656a1849d1cab30c2acdb6c9493651f609535f89a5b272f6a1a765d8fa528bb295fa51c309523ba5c2567e996875e6ae4eedeaf28ebdaec316ae49686529967eb1e3e12babaf63584ab04996d956af28ebb31dae25a9ab05433f42ed66d593891514fd2ecc714b578af244e61ed2e32cd71ed8e5497625ca931cbb0186b98e7b2acc30ce3c6294a569965b8bb6a9fa3056b584c5294abab457976d515efd2ae63b2c5e1620d55a52d54512af691b28d22de67f23))))
(br 126
(br 145 (k 8 17 0x1b35723f472d6a58a1d2d718fa8e9725ea992e4bece4acffaba9e1cd57a3a3ebdabc56922244a9196bd956af2eea7ab457aaf7f2974714b22db21b3152a6ae8fcaef228e53a2c39a8eb7abc9717821af639a9d9755d4725f1e2ee7729d4728e53abc2beaa32e8e9785cfca38c79b2acd1e7f1b1355c4a52555a5e54f5768f272aec796643ace539572aeaf4b4a12af9346d4b978d92bca1a795721d1b52e8e20d1332c4694a8aa5b258f8872cd7993aec508ca368fa1f5751625097b553a85e9d71a2c4a1304bdb887d2c94a2bca9418a528576c7) (br 143 (k 8 17 0xbb216af226b6a9215b5508a59aca754d495b5856a0d495b49512e1d5525d98f6bd1b6244d6d12b6bca83297b551d4aaa5515c394b5b5492ca9aaab6bbca2c8da7e639135b5551072da79f44f6f29aaa2a4823591256f33d12b4d526962a253d51a3a5e9ac4d910fb6d15e95526aa2ab795c72a14bbccf54d5244aa26a4d570e2ed1b4fc1f4ad1345928591524959ea8697d2ed6990bbc89595c4f2525715651a2c7354a5432874bbe94752ee614f9792f4b51caf4d4a1c54a3a933faa9736454f18226d2420b22a4dc65b2514b4587f22e4e25aa91fc96a463652d2d49d1b3552e2852d5555ec3) (br 127 (k 6 13 0x22695a5ed719d7751c59e5697a86a38d72de96a355c44e96a1a5ca594214ecb364a195895a62d928626bb125b1ae685892cb55195abc496c6b9aa69595da5860c965b27) (k 8 15 0x9aa9e678a5d05352bea0941a5d1e7f254f451e96af9475067e67cc452c54cb454982cf4d68e989355fd319fc6c454a56dad636541524a15d946afa7e58cad17654a2b412bab5a9f4b29f2d8da872f27e4bd465054b5d95f504a0cbd2d8dcacaca9a536be57535535595254ba399e97ae653d5d30ed254cc316592aba61b7b4707325db233d46365835f8985664b4728f4f4d52f96c9c14f154b55e8da9615e8dd1c3f947671528aa9c96a528aa36979f889cbc2c4a92f65f5514152e4a8d89796d1d8e1474be968b2969726244e5ec76b93f53d9e0996c8a75ea347912a53a84a5e44a3ab25295e5ee1ca3a629fa577d28aa3a977328e339ae95da4a295954cacd2d455964a61cb64f0b))))
(br 108 (br 150 (k 7 13 0xb746c4796e518d798889c4891a4c9445a2e32eca538aca2d4f29eaa47c6f244b1089acac652ea6518891d64f490d258cc64a22ca79aab42a4b1248a1454b12e88b554a75691560a3447e2e4199645c974598d1bd234d54e156894c469928c345c4d32ca75091730d2529d7a0ca2491b490a435053a448f3289a368f25910582d5) (br 141 (k 8 14 0xad2a4bb17a4a9aa49517d29e4b593f49d5751e9e4562e8d14925513a79868ba8439925939528a893a7ea3c9463dac28b0e979124a6aa2a6294924b594c54532959475313c845a2e4ca547d354ad5094f5ac8ac5d1b8714b50e4e4767e988c39adf44695fa79a5308fab59164fe4a4fe2f730afd1543939459f93f8f91d5654d978ad5ac9fb0e6b6927e132a396f4920c95a7ad628e6297b45455318b9864fe4b23) (k 8 18 0xa323e7fabd3f31c7f92585d2c65a8692a529adf46b94f7f92585a2f732528fa6b6915e5e50b9fa2e1828d1d4d2966d55dae26bc8c2bc8b4c8af2cd8251836c19ef2a7c8cff97a9aa1a64a32ba3e946c1468a32dd7b5524a33aa213292a2ec51f4bd29c953c87fa8e9953ca745d1a44c9529d425751730c3c8cb252ba929874bc892f3544c942a798653d34197223cc9543c3849626a9b6d0b10b1ad1f928ffb0aaf4b50efa55d4f45cc32fa328f32550ee6534d555d2f2ae6aa5e28a9e61d2d43b484a95a8b8fa53b0459a16d511325532538c12be9f2f50e4727))) (br 99 (k 7 13 0x14b1b5449284c44d4c8a6a98dd1426a522d24da2aeaaa9275554ac124a418b2c94a720d8251849522a5284294faa9306372d2b2919ae2bd2d1329113251aec9f35d4a46c8f264a5508aa89a468fa91048c952f5854a5195e54b5d831515224a51d54a7dc4d78a8a924b159688f296a393af48e94a35d6948c8bc764e28571184d715e51b062ac5) (br 96 (br 147 (k 6 11 0x91afc955145c55e975d11a3cabf4529ec3aba8bda4a2a3a9ac8c2b6925969eae856d264b2d26a57a768f93b47e962be4653ca74965b15) (k 8 18 0x4bd3f3fd1747c92dc47fa2e8fd7c57c8c045928de45a2e956b8ca4fca33e8b22973f2bca31654b550a794f2352d5f9f86bc8d1f579468bcac6368215e95234a512e45996f22947d354b291157514ca4698a1573288226a948d3157b91892c7caf32e962f6a29228d08dbc87720994298de4c89a59aaaec244f245d1f4694531a58cbb8a983a2de45ba2aaeea456d84aed26822f7412a38d454a0d77222833b28b4913f5295acb1a51fc393f33d1d4d6fa23e914fc8bab51d2eee64bd1d2831f28335b492b4ec5bcbc5753ba3a169796f3fa589127643996a7aecad0772bd773f47455d67579972f91c6c14f1ba77174954a3e848d2591469254d55a05240e4427ea728d4a40964411f428c5220a362b2d)) (k 7 16 0x519790a536934594c902264af44832c77328f226912a5488ff48c29daa65946a54682dc7c771128dabd8a14e8d315431508bb2cd746ca3529622858b451232951b2859656aa428d4a224a746daa56cb447d232862a9695327))))))
(br 145
(br 85
(k 8 16 0x41d8a1524cb5c914adaa6d9554ad1d65986af274539162a64a4ca866d9860de61b5c972dca76a8db294c5127a5a26d516ea2d0e12bb16e29d623149d15eb183a7e6da260c55da56aaabc5bcfc9729c5dbfe2a2ed354549694e89ab51d93b05311095d9154b499a5b2f578bc93ab79f848906b74764e127569aa4eadd2e1768ec9d4e12d56a56c150ccb7f85d95f2517657cbdaed925ea59fe25caf224a10929c5825099661dc52224ec11276096e972755a4cd4b226579871f15f2729c2b4a129db2ff5d8a7196ff30e56fd)
(br 80
(k 8 17 0x49d172366d97641d3f3fc7faed970905392e46b1e5eaed9609d5b9fe57aed8b151965eaa4d51095794e9f96e52dfe5d84ac9c8f9669fadc5da9cb3a524ea7a58c1d860b75dc9c4bd765babd0732db61d44bd5f47216914adaafd28eaaa5613284abc973fd172a4a72c4a9a7a43add965992729c4eabd3f16e83c7d17618af24e8d9166d95ead0999edaf5b95f1d4ad8a0716290a7eadc4bbfcaf15e8ba34a715e7f94f8f2cd76d912f46e2aba90a17a7e92f45d1f5bf364bd1747d6fdb92f5bd1f49ee271089cbd2737a2e61e3c1dd6e4bd1f7ea74b35d8fd46ccb264469fa8516e8d8b755eb6236da10afd2654e1b28d4f5974528a9692284a944ea12c5a389907d3a8b241976fd07d7ea14a52f6aa16e8da669d2444cb644ec263ac7)
(br 70
(br 99 (k 8 19 0x2945e9c4110d44b52513d1f38b52a4934591f43f86291e9d10aa51169b2a4a71b242a64929964cede5e32e2e4552d3f5098f8a9365334b50945d27d4a7ebb2362a3754a52d2a50a2a76a1674a60847a5fa355d1b236abd6c8ddb47e97a54b2c48b068a2ae53bf4a924429dfa54922bd1fa48b043f5624895260cb5331624893260c264a365093058a52d1c65a0e60a5a10a65aa4bd294c18a8a2a5a9290ab12f41947d21c893a9065daa4c17e8adac507364a5306135507d0fb572823ecbd824c8c144cdb1b6aca2709929334260ed704298ab126caf2ccbd305258d8aec6cc193892ac45894e57b6e131d) (br 126 (k 7 13 0x8b24ea71365792e3fd5751d2753aec2555e2bd76d51768392eb32aa9584d9074712a928e2599072b0e29112a92ab55e10643af238cbd1f226ff5db0429cc123c9b9796683b6c152af83a7e55d4b4fdfecb) (br 141 (k 5 10 0xdb23ac1454d91825e98a6a9b24ca13270ad6093a548af36db30712f17) (k 8 19 0x4bb5c6b92e6d91ebb06f5da56d526412a49b5c8f3fc914ad8252acc4b9324ad66c532c5d996bd14a5ea9c22ed73fd82539329d0a7224d75daa424a378a999b5cbb4ac38a45824c92b2ed3f176ff6583ca5ebb2452b6aabc5ea86a29826a81ee5eaba2e3baec8b12d6098a4cabc9729c578af35d7a62c1c4b4a957b2c555475794ed5998a79326aabc9745c6a92a5ea9cd78a84cabc6aa86bb1aaa793b6412ec14d93a6a95241cad1074fd2749ade549573fd2741d6212c9bb388b43b045d52ad557819d6f49d5ec16d812e49b5c8fa5a4e36d5ec1182d52a566538db44c292a38f71f4fdae539ff2524a8bdaca5a26d550d7709))))
(br 60
(k 7 18 0x629d4136d92bd1b1dccb2048562885609451fd4a5893abb14a3a92a6a9129122a6c92a2964a839aad70714956d44d8a4ac742949b2648b5d94e5493a116bb578bd35495275b214e45a94528fa42b04bd274d9968c13664e45ca3a3b078d88db14d510757b2c2bd8a52962bb10ea92761230460adcdb35447e8e7fb2c3055ebda97554adfa224b126cbb2bc5b95253af42ee3683a74548da3a97a4ebf58e83)
(br 55
(br 75 (br 99 (k 3 4 0xa53648ab14fd) (br 126 (k 5 13 0x1974714a591d448a7e578b23ad54116cb29cdb2c4b383a7e9396ead14ebb182599aaff) (k 7 19 0xcb3660e36d6e47dae7fd2c609b618ac15994e6196e2dcc51864a6593d6a94a2953a19ccb494d5578cb494d55dccc4256e579ff3f27a6d9625293b2d0c1146c2364af83a8727125274d55daaa29c4a976528ef251ec8f355af15107609aa6596e8b9771b))) (k 7 13 0x7e92f3fc6cb5e96bb0ff35d2d4bc6bc5696af16e7f94e4e9163fd5e2dc7faecaf22db252c282d557a54b1848b729d4716f2f3fdfb3308f2dcc996eaf3fdfa2dcaf83a5f27060c9d5e4796e182af23c9d97a2f1b15e4c88dac45ecbc58c1cfd29c97aecaf4e98ac7))
(br 50 (k 8 19 0x304fd14ed923e6b8fe539fe264a91d4853149d8aa123fdfabb22c3fdfa83a5f2714f4bd6f1b1521625e9531b3048ec1d3a274a97e89932c93304b72c58ac71aa14e8b9ae7fccc5bd2d454fdb24e8cb2dd5247cff2666ba7e8f9415162e2ed4b7fc25821ae609626da7aad2944f5b2d5968c12dcd51830793832d4a3a8b74293abb1826c8ff2dca936d4b551826198ad70d6d58a8c12dd1d2ee3623eb7294255226aacc83ab4bb4fc5bc9ca71aaff7e8b11766ba947d21483a745dbf58e97) (br 45 (k 8 19 0x58507494569ab551445394a57976564bb2ae83a7e7fd2cb144cdba98bb494d53091336cef091ab2d0a584b1c6aaae8398f270a52249d35576aa8774f452952579666197662c94d56bc548fa4e554d532cea41c4a8fab73fd274897636cb329d3f2dcbb49d5afd18263a3a56c6c4b9168b85ea9cc345d760c6d73fd5e1ae7f93a975ec3150e7f9ae58abc548ff35e9658ccc659aabb8485e93b154b58e55d332bca5c1c5b976a59b72f17a4293a5db1cff7e87fa0e6bd2c7ea0ec70b7358c55d50e3fcd74a963336c8619b663bf463c1d2f938609866dc1cb745d2f24a62b1c4bed228c763683) (br 40 (k 7 17 0x4cd2713a84aec9997693b645bbf51b1265395243875655354553a62b1c9e9626d82147732d2ac13549d8486bc24c1548d51b475224912b4b12757615ad93565a2a4bb9384e922bb2a5558a8c12ee362a49d2c4b32b5272ecff7e8b11769d3f58e97) (br 35 (k 7 16 0x992c4a72a423697abcd72dcd6899b62bcbb43da451cd7999575d8d74be963fcd74be4e8d98f2d14b4ce123fdfa638c72ed178dd0452d5e55d7617645c98b14bc87998bd2153363d54236ad2c58a428fa6a8295646bb6c252c529612a2a4e45e368a9fa871967ec4ed21aabb0db529647d16e4f5966d9aaad14b8fd1cd7968d751c6093a6aaecad31c63bf51ba08609fa9eab42c95aa5356aa97) (br 30 (k 8 18 0x52d2b32e1252d3b32e663fd2f8a9faaf06b4bd5e7f15a588d54c9524eaec53a2c7e8bd83854abd8297a5b2708b2d2a0c1d5e3f96e2be5e8bc6c29ca95e8da3e8c141d3a62b1c1176cb2d5a2553d6a8b32bd4162a8a4e8cb54889212ad2c4d5275763fc44cb18f8d7578b17fc2444cb184cfd8224a6cab42b67ad5968c3354a92ec57a7e7fb052d938d716e62a549d3562a2eca93051715e548ff078d8cb1963d9761daf631966b7196244d56095b074fca397656c9c6abfdfa16e59962c53f58e97) (br 150 (k 7 14 0xcb35c32cd7568c735d4a5493a871824e95a6acf46b93a448d72dd5ab124e6bb6c5691536517609176594b425576a8ff2dca77e8bb3f65e0b7619b660bf52f9392745e36162bd214608fa44a758e830cb36d5a6b9aa1b254982ad1176097a6d9aea52362958256a74d5418a42b4d7438d72e8d59e8ad5892735cad6d915424d931c8d9fa2c5b2639c4548c1568fa35d4a870ff7ea5e8d95a9d42d0633) (k 8 18 0x1d48d9fa7f94ead15abb1aa8ab5cb6c742ee1241d2f93935515fa2ecd78a9178d8bd3158e8312a438751f4853552e2bc58ccc57914bb21c439b6a59524cc9157976114bbc9935b7865a54db152872c4b32deae97848549b2952f68a2f2c7c250b9f98e1825490f332ed7b1ff4b10ac71826a9965b9769f9fe63a5dfa1f4a52541ae659f4b75290a4492a978ad540afbf8ee9ea5dae488c12f4c52744ea5d76182971b7334fc439b6af2c2a1aee12244c12a49d17a62a0d8e266a598f074fcff15f2f7e841a8f4b36cc74fd174be3741))))))))))))
(br 150
(br 85
(k 7 16 0x4944595e495575d88b30c56a7f256c8a5a7e58c24c329658a7f257ec7c8f99f430d792a861dca765cec48aae5e9b28aa6aa08d92c4b32f4db33c5697653b05150ad6094e5b93e67d0d257fccc5b916578fd6b8b72f4cb35cd97f99f2b1356c98265845a4a54b663e2a4d5284d93062b2f2aea1b0ea79494fd4392829e12c1454b32dcbd33cd97fc9c1972529cc37e9b30b)
(br 75
(k 8 17 0x2666bbf5153653f1093f5625256d22b256d96d526961373355ca752e869fb043655a60b5436c56ac5828aa86b31828ab3c4cc7da5a86b70bbac959aba7eb1ad699a8624ccb27c569524f95eff0d5304cba9adcc730e96564639867116e569aa83282a3ab2cb1ab499e8679b28d294ad1824f98e67986fd58c7ca3abe57d6e6199e304db364b733dff2709192986304b12ccc732c63966609972514e56966579fe6599e9fd046d962c37e8c12be2a494c36cc2c2c53d28d8217642982a52b59628c6c9833d6a8ac9aad992c5c5b9860549d43d16483af88d4fd1d4f638c72b4d530caf186bb17656b0461ac63e30cd53062e3f4cb3059f1b)
(br 65
(k 7 14 0xc72ec63a4b1722f331aa92cec1ecdb23d7663a2f2f4ac25ec7424d98bc9c554b16c86c97afd2c5ae15251b5cad2c4af978bb2a50936484abcad6a917365962759eff0af45d82679966cc2c978d993926146579bc4e926519371722c7d2a58e152c74fc6c5e90a8496e3655a13a3e91a42b1e3608546838c557ac7978cb236cab1d551fe9996e97a4e85d147fcd463a15fa2bcbd528aeb651533daaa1)
(br 60 (k 7 14 0x14317a152ff47d962a52763bf4294912a58f1b454116d532cdb8a88b916c7354af36e36bb17663a2f09146539624eb64528af49d1f45cc73fd895a529388a52ef5224ad72ec82c104d8da2a8491f49dfa6c91523efd6599e0e31b454fd5e85bb65aaa1) (br 55 (k 8 18 0x1fefd49cd545c6ac551b044cbc6b7ea36bd28c2ccaf49d0b7ea129d2c4db05794e93af5fa518bb5555a8d8a317aa717a85abdaad90ad6ca2a14e3ea4aa0bfdfacb22e938bb4ac912b47d438fe3b8b323c9306ccbc67458ff45d769b6b89b49cb335cad57b0457a366a93a8a982cf166539626c8c1495098b88f28cc13f543939171626094a8f224b38db1c36ccb45cb4b0214a7132d223690ac78d885274a32bc45c93dc49f639c62a31c57c6c9d16e8dab5b250e1229cdb49cb747c5396ecb2f4c321693b1dfa2bc5b96661b6515215aaa1) (br 50 (k 7 16 0x2ecbd32cd52a51507d5b94ed91768b9970933c38a12c48aa4e8fa5e90b46d277e90ac7047bfca75d9169391763a362eccf304c718e4f9772f1045d9826c98e87182659b263b6c6c98e8dac410e495b697962ff45c9f5da36638cf0e46cc71ae4f98e8daec8b26693a36638ff31d765bb9915424d91176b9224fb1ebe1495b5fe8daecb332c9f0b3458fa99b1e968d) (br 45 (k 7 17 0x1fe49abc5d95a8f23e87196a70d5495fed71963f4d7579aa4e98256a2acf1826587f9857653cd76c94e67cbc92a8284b1c32cc1365437f99f2b0bb33dff270cb305417e87ed1c53b5d8e6cc2c4bccb63871609b284c5c67a4e6ca2e63c6c32cb37fa169397a2dd4329d865da2e1aad98a8cb30d1784a3667847d4f7ea1293a368b8b3472ed8ea1) (br 165 (k 7 13 0x5257665bfd3f24aaf07fa1db2a39fb2f1825195e292b6bfd762ecc16c86dc7d3f84a56d71ff271ae4f95e6cc2c4955e93c6c6082ca6c60946b345912295553ea66c70bb8f95e22d5d504c34cd8e30c7d938c72be167f85796e9fb2e12a1) (br 35 (br 185 (k 5 8 0x425271f46ca131724ab6c7c3655e63c2c4f95a5dc6c5e99e27d5563976a1) (k 8 18 0x3545e9866a9c46a99f6d56c529aa4d1525d98ecb1fea718693a368a8a349e126789f2458f5f0cf32cc17ea2a32cbd6ca1223e9fc2d3349c609971746d8e1832f50c4cc99aedfe939338fbf460977151b256a863fd826a8af679468bc24859258bb1d1bc38b5a7e9dbfc7fcad0b49d171771524ea19826a99e51a2f091258b9b635e3ec746c4cd2746d1f7ea2a6ca121228f9af0b49d1746d8f5fe1a34215fa5e95a6a8fd365091faa194ebb46c4f976aa9b649b1d1a5124ab6996424c78b892a82fd31cd9858bd32c929aa65aedfe31d2f8d8619aa7157c519fa6adb451a5e43b2c85a2ea750ebc6598247d275da2e8a8bb49ccf45ca38491763a36196fd454d94246b8ea4f99e6db1ebe30c61a4ed9455092aac723651aed423f4bd2b4d52668d8b3dad5936c936395b32ca75da34a39b)) (k 8 18 0x65a3e63bf42a58f1b2371522a6a996d94241c5ae0a6711f52256b04589666197a8aa126789110a7ea7d8ea10c77ea368a9b28487d2b582424c7134cf508f43fd2f46cd747d277ea2a6c857b0517848a7638cf30421d7663a4f0945c59912611b27db995f30cd945465c2445d1b3a92245d3ec72ed4216d7fc2517112610ce7d0faa11966ca2a60a1229d8e30cd945467c24539964fb1d435fd7893c25170ce611f43ea84849fa938c147e668d9095789127c84a2e53a358f5fcd857bf51514ed919e8bc2453b1c33e12554fd27d8ea122a1aa67bfe128b889308fa30c7d50dcf0e33212308fa4247d50846b64a90d77ea4ea346d1542454962b3a5e2e9b627d5524542c72923892256b06be51))))))))))
(br 85 (k 8 16 0x7fa448faec146d73fd771342c25ebb6b93f67856b04bb32dfe958ff4bcd755e162b52583bf489a5615e6dccc89cfd578f94347d354ce0f0927e25ebe49d5f6b95f35eaea793e4bd3b35cdb30c2656e6b8972744ba2caf99b646bcfc5b8d957c9c22699a9ea0ade2a9f8b793b0493aae25c959b6af2a453525a9ad6bb5b840a5d574f8b72b4d56bc245ad2f5d96622d865ad254a55960d5f4bd6e25c6722cbb4fbf63e50d152a4af32c13245aee2a56a56c14fc5d895ccd5d6cc9c6c8ad26d825b8b76b889b5c6b8fe60ccd7a2dd96fd16e11f7f5b55b5249b609b66b895b054362997097f8d73fcaf306161528eb2cc523a9398a54daeaf1224cd5a97a3a93b060f4b) (k 8 17 0x1475563e2ab1f99a6a6165233cff958cb45cff5dc2412acb84aa44d441d8a468bb52aab612aa9a97494a6b9d14a3e8da46a654d84848a131ba2952c7196b1986629173fc911611dd6ea69324fb14752349d16e53af4c35d846cde4e9532f47d1730c2aa9a4c9529f0b714a46a7ce2a6a448fa76618b74f9338d13e14a5bcbd1f535237116e529335563c54d508dcbc27d5597a6b154a44fa8f0b638519b663ca52f838cb2ccb7355fefd))))))))
  · exact (br 132
(br 149
(br 93 (k 7 14 0xa728e47d65a0aa213396a3e6c90a835b537b5b545dd4131c9f52841b599a33daacb08318cdb22ed2bb9332648b2a4db6091f23ec72a53791896cdd6d59bf45a577b991f296c620c733d9461968fd8ca36085f4dd6628a8ca9ea5c7e472f2c693a665449db3d77aa8c187859893dc58267893b3f13472cb59969514be4725) (k 8 18 0x3036313c366c657d446cadb4b43c506c687a97291b2cf18a8f9265385e94afd112ad2dc8f94f2fb48d924c9982622c86319267ea5ea725f3713599a532560899933a3b151f18ea1906b118e9311663a9e0e2972926f5115e6b18ea747e460a993a1f251170767aac5052f5195e528c743ca318231e0e9394849b1c60c9caf8f85cd8f072e6a1abc5458e8fc8c20a3ec1588b2cf52910b451631dd163395e354cd63947231554d52a368fa42b05b22a4a322d9ecb0c157a666b98e4ccbd12a93a6e99abc4652a92b1d8a11699db5276463e24e3d91eaf10741a4ac749893b049da3e91a32294fd96942c7588a367acc608a1b064e266c18792532c9295f49e0e930cb1ad2529ec7430bd83a0c49d83336391f364a718d3324d692cd5edb))
(br 145
(br 93 (k 8 18 0x3552f1aea93142f71f524852851a5295a18256a34938ca2091f24d1256b55023b26e6baee0a113c9c5719c8735ece4511f6a8d52352fb3967549642ae6e494cb2f66711a669aa37409ae4b93c3051935daa7ec5c26ec14951a13745e66b7a2ac12b51935daa19ad92f71f59e5e235412acd723f2f5498c23c9e3552f4193645d2733d9620c9bd796743d6f21c974cd7749f46365514cc4fcb88729c279ac53a6c83a7820e5e3da34cb24a5390665ab4cd8fa2c67c8f25c7b4bd6f8f91749d4226697cdd3b5bd5e49acca49426c91f28c932864aa691f364936a9674bd1f7e8a547d96c7) (br 101 (k 7 14 0x244a331c8343c3e9aa24c9926cb7286de5dc2555a87e2652d91aa2bcc7b79895dd4194a9c4a8fa4288b5690f55445ab652b10a16c94e2446743d5558d4424cbd35522aa99315061459065798e64c7c6c946459aacf) (br 105 (k 7 13 0x4babab111225d631f2fe9b8a1b1b6492ca44aa4aa79269b833ad749266954ddb212ad924d25b7955235414953794849c9424d2a92a2c6b12ab1d2e3e076c59673b67ab4999b2366ce366fe366870f15a59e962c5364ced6d7) (br 89 (k 6 12 0x12a3eb04fd18aa30836386b22d2e51d8c48a2a949637f12258d54cf11622cfd4b9524a51f3155e5199ead24e62b242ad8e4b946d7) (k 8 18 0x129624d550431453a2666948d58a8572dc6b18e4895ad56c8d92a59e50487a2ad50d862ccd1518ed910687b3c573b0538d6d94552933e764b4bcbcb5629f06506a2948bfabe6b63d4f45e674b064b16668a84a906a4a9f336c899a9aa5b24ad43c2852a7e98a6689bccd5b7b539ec3648933d4687835c9c39aa4af0d9978f6a0a8cee1b254982a1c9cc5a9ea1c3ca32bc9e28c7335ca1c3caf3183b9ae83a8d0f2bf1e26648952609ccafd196d524589b33318b1f182a763aac3056247c832ddb2304cd31d4e6788391294aa2a7454b199229d5a23456b5506d9192cf51a2c494f635916a5ae24cd4b22d5a4ce1e6b90f35caba2aa7a3e2be6f412429bddc6ba3463ac5569315d638356aa9114e14ed92f52a2558a5299ec91b2d714e67c3d469b)))))
(br 153
(br 109 (k 7 18 0x5294262aec87abc8a91258926578a514a29a2a59cbd4d24d76255b29911a17c29ab0a5b15514c526a36da514a199ec5a482ed26679624498a8d9284d36820d245f12543d3e5d93655b150a3e8c8ac257ef262c9433cc5c3a9ea1a3f495289143cd70b124eaaa5a1e9f126a521e49abc6baccc94ab042556250a866488d15e95608d33054a2ed6614f2948497a8727a68a53254f35d9efd) (br 93 (k 8 18 0xa2a3589504a7179534be5369207d270d54d47ca35392747e6e585915b537b5b04b094ea48a3aaab0a829da972d49d15486fe293479b8932bd3b4850f49c9dc7e9a25a67e2f4910a8335d1f5b45562ea6a8337b5b542e68f8c747d66679af932cabca534d10a1ed9b15aa8a124caf878c72caa4ac6a7d1e5a5351f9bc9423ecf304c627b1e8b88fa9ecf5dd4d2d7931ed165ad7f23f4d1266cb053e5ac5095f7f28d66fd1aebb9499382fe1cc9a9f475dcd724b2731869a974f5fd3d24b274599753ca947f6e0a72a6ee53f2e63c794b29669a825ad8b96dfcbfe3d3b14b53a4b1f4f896a1ed92858e35c938cd2865b4927657a0c969425f14f5253b96c95672f) (k 8 17 0x812b4c918e94825cad41cd6c131d8a0f693b046a9063db1d6267dac33dae2c55a419928b2aa2c4932f5ae6493e9b0a5264b1244cfaa8949635533ca956860a5ca34f99220ca7ac2abc965b3b12545936a5a7625466dec4f9af4b26d3b4997b26c24daeaad2d3b8f84da7c6b35e2a25d152de8adec20c95569465093e2d94d41d176b142418d656935aa8ad6bd2c4f9ae87a6ca6a2b3b6c9494d54515722ed6bd97f35e97770c72ceaab194b22d5a6bc1c4f9af155889d9370f1172ced626e7bbdab59ed309f24c5b32582489523258eab)))
(br 161 (k 8 17 0x4944b8cf4b15552e0e7e895494c960c9c8f89f3260e41cf65464a19c94b25fa12a29a7c9132582c710e29d2264abc35a3e6c9260b34aa32b1294cdaa8448a0d55631f15544927294f4286c64aa6ed9489633646c982912c93d454d947c8fa7a94a2a6cd54ce4a53d454b11825b9fa6ab644ed4b36d2636cae52e3f6309dd8d258fb0658d8f49e6c6c9624ecdb26d8f49e353e12f49edec1b653d155b7857c1c546bbf85297a225823587749c9f58c7c535075e9622da9bb549560b66e22764a93b1ae6e92c7c4ab229ba4b290934a8bec8aff3d568b29274de9aa8b661ed318e4599a15e63a1ea553a5231c4f95a932c220ca58228aad354565733da5447d294a8fa429fac16c8af2a48fa52c158883116365a65198e9f13e4199b5512a5eb262acb) (br 109 (k 6 13 0x19692af641f069319265926b7a1e5d89719caf2ee9641dcc609fa83833e9292976c19db4c304bb52ee669dac3158283acc7e9a683982659251b29916792a92c117acb0d993a82a588363c1e7763) (br 105 (br 177 (k 6 12 0x1b222d628a9aca4a6e285b24bd631f14d939ae7ea0eb6a2e4a66e9325f6f25e5253e45952bb1628f9265d8aaa931f2e6bb4a58247cbb5988f926c1a6ad92ee9a24cbb8a8bb43c52aaea6a0d9f3b) (br 181 (k 5 8 0x9ee0d655452908249d2f41a92bb5bc30576252ad24abb43d9f3b) (k 8 19 0x94c5d274bc12e9f1ac4a95ed98f91f24edea89628a8cd294b15d8bcc7cb12ed6f56dc4a8a2a9494d8f915364b12b8d6535615dadf551298fa6e97b5c5da5e364b12eedf7f0cb9e982535556ca528a89ba251525eb18f8c123ea8a7b4d455262ce548ee8b966ad6792725f4b22f4f24f6f5d93753e1f3b18731ede4b537556ce364cf4a6ae1175526ea78aab663e9f1b2b79629ea52ad22aaa90f9b13e8b89ec7d1745b5c4ec8b49db37f0fd9ba2e93a5ebba5e0c2c5aebf8a0c7d6f4a55a47d175d92925267ab467c3c2ce6e8baee777b162a8a2a47eaa5d9ae5eefe2528fab459a9a9119ea6c3c59aee7773))) (k 8 17 0x1871ab27d1881454c62a52519c2bd1db325c9e3562e525254f92f6392f29d2526c83c9a8ca68319ad4e928634be6e13c6324a8b298a749497cdc5392f9b94d4645c8b2a4c741d8cc989f49d6745d1e53561494c751a4c418835486acdc8ac9d4725ca93198f7315e63a1e5d99e2ed2731c5466f0f49849d375d9075395643d274b2975f27667d5c9d94b9b95797b0e5da1e63aceafe0c25e8131d7656ded462df4b28c930a5305021d98ebb176cfb997333c252a55d99ea3b585d94e49a3eb994db3c9d074bc97cdc6cc3c638bb3350f0c6c7176a3528d92c4da2552947d8228cbb55e2a55c41b1c4994ea3838a91dc8b67ceec6cb051a0c90cdd496a98249d1952457cde5e31d9333d452deb5ac6aed1c93d554f47c47ef693cde4ab3)))))))
(br 135
(br 105
(br 153 (br 93 (k 5 12 0x45cdd93e3f5259bb2ebba4e45a2e7b0a12bc8bbf94c8b88726e6e6bdac18c8b44d7343a4f2f) (br 109 (k 5 8 0x17fa6a4ec12fefd22aaeb2e63a4f251827e92792dad2f) (k 8 19 0xad115b0a62a0a26d51aecba9ebbbf54304f31cfa8b8c22478b44c7b4bd43458861f5171848b318ad294a6578639167b4987611666a8491182a9294932bcb6454b124c4996e8b35dec284a914c8b678c25e8ea2b4bd2e49511693a84a96c9b71959d226a1a2d62152d91d43f66260ac4cf2d9370a198a46b114254b64d76b0d77ea9a5ad974dcd792917a18d7979535accf51a6cbcac649e9a16f9761d1749daa5365f3b))) (br 108 (k 7 16 0x276a1dbc35e5d8333cbb0cf589362dd521d55a2776f60c932eccf458912a43aab4361fab12bca92b45222d532eca999f3b36c6e2549f2bc9b228a627caf2b4a930d744d9b64ed6350d2326d26218d75dd3c32cd529f57456766daa64c5514568717) (br 148 (k 5 11 0x12553c8b1962de5dd9d9735eae938bb62e9f2336c45a9f3b) (k 8 19 0x48c53d97919b6a99ac659b69de0c48e4aa7a836f0d68b19a596821527b16c6b1cc9da8c7eb168336c609fa9b8b86096ea926ca1458b92a44b16cb59529b286919368b36e4a36c50a2c5c95325c193b1def2247411aa8b093d0ed689c96decf2ee98a4645d2522d9e930a6c94d562c92abb3728293a6f171ab3b0d7b3a763f4d5a7c8c92c4ea24eccf44ecabb2629694d9d8659374348d5329b3ba0941c3af2504bb2986b4c44a9535d459231369310cbba7830572a29529a8b998ad232eb34329eb19b6a9d84a9a6efd8b8930a12f53645926d0aeb7b131a1a26cb12da9a26bb127a9b6e4b15))))
(br 109
(br 96 (k 8 14 0xc5364cf24a65a9a45c99a591655e769324ab5ae6330cb55d264309927f06b9a4a5311e506ae3d9165ad410a0aee6e93c946cd3ca753256a78a6162955244397c93a524a62b4d252b0dd4498a6fd2caa4aa725bf8ab26cb7a4e22d7633176a5a4e532c292a5aa4b5ecb90ed617cb099295193252e56917341c98bf9ada326c928bba4a537310e5f332524a51512665d1e82314bb33cd9283154c8a3d04a3d3d6b4588ab1ec0a4caba145db034932d2d9294f25f3b25ed924c4ba5e5dd266713) (k 8 16 0x634c95a22a995048b4cd772f0936ae2a4566695a52524545315cab2a48f264cb455c8f51d7933d4da9a57210c5a9a67155dc94294528aaa6a86a228516263495a55932529968932c4bfa6f334ad5efd32c9992d257214564a494f614ab14a5157e8b112f89c5596c71323e9164ac98d7498d3c8b2628a8f6c9ccd177e82d7472ee26a5aa6b3a2c218a6a9a64254432b6c25a69289cce5e2c4c92b489926995ac89a968b276a5c5d96d9))
(br 101
(br 103 (k 7 13 0x671411ed264d8cec1147899065b1ccb3ac695a8ea18b160a2c29cc133860c8d162d8ab39aa422e2ba2b6126d1aa30a749d45b1aae192a31368b94d45aa4d9a19374952351e26fd126bdae624ca99591655d2791a26bb) (br 108 (k 7 14 0x1354c52124775545632bcc119a1e4af4a95a12a7922a91d8ca6ae3514b4fb5d2c6398c78994d95e1ca396f51cbb4cdac5b8b71dc431823bd1cbbb592bc385bc8d855dd694549da874d51eba8b12952646988951f4d52de2a25763127a5ac69da932318313bc898a474917699b589da6f134af0ea725a24c64d0d2b988c926e9360845293793264717) (br 138 (k 7 13 0x12f2e6aed5c68c31a9c932ad4657517c195d9185196249a6517b9d2c29e829aa8a57541a5d8c4bd574c6f2a0a2eae897e0d9348f1657517b9cec1d4b7a08fa4589b96e41d05261ab5d2dd4e2e4a6aa453ac6a6d64a0a6f313264a26e95514c13262f430c75d92622cc73f6ba17649d1d2350e4a0c74c96e93132bb62e824ed372df4b51d632769be1d4f13) (k 8 17 0x5048b4951711348c9316ca36098e48d9a14b231cca357a9c2364649891a624694aa79d9ac5064649a6275044ea2a1cc5935dc9085392693d8d21a8c8d8e3064594f2357893c8d1324c5054b91a7695a272959582b12e689a769194b4dd5724b732e73b24b1329a90c8ea23340f2c12e51a6ad46f24948b2975159ca8a9d27b78a5e0d935cca8c4ecabb1674dc6098e45c4d7b151294c168d8789dcd76358eab587e9414bd82544c12ed4b1324d4e0bb98c4c544fd89b0562226a75346d2c6c630453a2f315367629464ca928eca34363c6aa2c116360a62b124e8747))))
(br 137 (br 93 (k 8 16 0x4b5515e54f1659aa5b2528f4137651a8ea72baa7a8253964a0af2a7a6655d4f4cd5311cd721d47928ec6b9362384991e398c14d95c9735ef635c6a9fb5d50533c793c495ae4b4934394f2b05b2153360a5e7e8abaeea39af5313d2b2864a3046e364c253aa49994e9789729d259692d1e55124a23666c1429254cc7d499429f1aa7e8863f65a3f6a2c70a4acb4d0c1594d73d8e6874850a12f43992fd242ad355b20fc4c9aa1794c7b499428b) (br 81 (k 7 13 0x1250c999a532d1519d936a59571522a94c844cc974992d1339d91655a4e2a10249a547d4b4ad538972559e276aba5a790c26d62b043054e3a99ea919e4552333e7614ec1a59564be56cd098a4e6617b4b26cab8a92d24d9efd) (k 8 17 0x3042792a3b93e4ccc17e9ec29cb6d914129d336094f29d336ccec609fa6ccac29a869db1c9192b6792619e588ce7768d2b276aba8e9f24c4f609220733e932cf5489918da34ad4f16b4ed4352f1ed184e95a9db21272518a6c94e49b045268e8a860a9db249bf58eab14b2351560853a969d95695b052626621c5b4ad26d97e8c13f52e224a70a693638b154a2c25c13d8a6904791b49628634ad9e3151533ee68518ab7a2a94cb45bd8a58d5c239332d94e93608674b44322c68cc627aa695916fd23c45adc9994e23516c16c92d043ae50a49c944b58a8a92d538a72e5b249b044b5b22f4938abf58e9b))) (br 93 (br 157 (k 7 14 0x22c2fa9248da728d4e1aeb9b4e53246b9a667b23ca3a68a3b588ba4d5348eaec10a79479bae7750ff2626653a2e2e50a49dd5464ac9f5051722d1e53ca74cd1722cc70a73189e959274598f4dbf8a315120d32a7dcd3348ed624ea397c6ba8e83246a9946a7b088b9168310651e2eaed5063c552951915576a62deb5a66e635cbf936b9d3593456672f) (br 145 (k 7 18 0x14f22d174a5794cc94d369249d575c94ec128aa483074f54ca7d5c8fa8a2a99a1cc996887498a9acf514ad33579432525aa89825783f55c8f1ed16539523652d22d8efd18e2e496c94d929d824b5aed5053972314ada4b66f25ad5db78506f641b1ea9dfcbddce672f) (k 8 18 0x10639e0d2f0fd96b46a30a8cdd6f4b5454be4a5456f4bd33732c2a6a8218f66ef663a57733074f316cddbefe0969266ab1d7766eff7318e9ba4fbb282a6dbd4f3d9511e4d52574d30546083a6dfd470c64b9ae30e6b98e9aa38c1284794b53e52487c798f7397ccc969b297ae6508a8cb4a1518948a6c122d752c235505496a24968aaaa8e9bcb40c52b6d32f4c52596aa218c9f45d8245d2460885535557e9aa5265ed914d929fa5a57397a86676b06ada451b06a22c32d116932859e6c860b665e1aa928834ad25bba2aa694d494f77f0d74ac7bb0e4c60aea29843a9b7f62c7ec7dac35d3796a923f47950926a30d7bfcbe67531aa305fa5065e2fec9946b5b04506fec987e51ad6d5182fd0afbf8afb9cbe674b))) (k 8 14 0x99932c5060a873345b64b11465b9432de666c98a58a4c4c8fd9894a62821a5b3318c93608c1614d966a9c2674328c934ed826cb3c2bcbd95a7649543256a5b04af4a58a27635a9c35b166655cbd286abcee2a4ec60cad9e132c50d6d912f639226099aa70c13368230562cf0d9334c128cafbfa9f33558a7083bf98f331b2cf01ad5e41c554e2bcc7998fd214a167a8d164ec2bccf9dd348b2e7214ac7e99a5e5154ce8231d0e90aee35ca746962ab498c72a4af2de35a664cd4e50d2f304af6293b214a167a8d3723))))))
(br 126
(br 165
(br 105 (k 8 15 0x1314bd2312f59dae439b66389aa7d7b59c9518cc736cfb4f0919f52d85ade48d7694dac90ac643b0649a163596342d5a989235251144d434848acbd29ae891a7a5255996c2d2960c91aeed68b2d2348adaca9248e53411318a92148d265863e889113492353491d4531445b235d372dc9ba1690ddc2ec93bba953141e9235cad20f494c55f445722ed434dcd794ccc499362ee8accd2327a88ab2a4a8b1f1af29bc8ad1b244a8296b5d551b64a48d5a555506f2bb2aa35977bb1296c963a52289f196bb35d0e2469360cbb47ec63651547d552ec27b3e1bb5e6f17) (br 93 (br 69 (k 7 17 0x28e334ad1fc7c2649723ca72ad726d9625699a54a1431ca7bf9135acf644cdbab9313254d58c8fc2cdb2990b4792397b64b4a62a69831111345616a688d45592a10876dcc735d27bfb4e14eae17c4d3da4cb5a2e22b1f5feea1071636456ae541324da4c6922b506cb) (k 8 17 0x89ddc99946a9d3465cc465a3f1529a8aa62918a1639156d8a132cce4c523188cb2b52336c6d99c87752b2a0a92535152171332d230d78f92349db2a4996a936c8636c5522627a2e6dc55231891f284cb524cf6312b4cd9a6a99642cab3395d5ad4f197875bd411b265942a09540d1aec3ade311426599cda142668f4a494a5cdc41894cab31913445214a4cb45d1f29a98cac55c8d8e294a16dd4489a16639b6324b9525292937d59ca1544b0aa38525254e8454e4d4a28b532936b53d4156662192949b4a991cb4328449726f21c734699a528a53551f1344493294a4c27cb16aa6ad932cda2941d5d5454d5155487d26e49ab449a95b6c1)) (br 109 (k 6 9 0x1169342d152c4958a745d074588b61d51304bba632d4b899a5a7393b645399227c7535d26324c62c44b93655af4c94196f24ce6c7) (br 101 (k 7 16 0x11f24ca722eb3a3e539523711f899078728e49d5c47d3ea38a08ea9344e5622d06c70b124c3e162a9454cd1baae4309363e2ea088bc7d164f044c8358d1c6b47d16a0895b1d4e5b1b2668b126ca96094e256aa9d483639cc30495a8ec753a3e246c7244c15899c49a3e28e6324d4318f23538938bc9c45c58cc9a09d62a22c64927176c94166c8ad94c13554ea3) (br 133 (k 8 15 0x1136b8953551560860a471f2f51166889e1c96a6697b5c96a3e97d1d076ca2c998fa5394f47c4454998a5a8fc4c83a3f2350d16364c149a5c888d960549446ba1493392e99b594741c60c9e665268259e9e2246b41c89a0f470d63a92683c9d16182498f68b1726a98d4ea304f9936b5768689a463646494dbb41d1313ea0d0d4614ea0a8cd62d6aed0d23155a18d683a8cf62845194189b24a0aba89a7ca0ae68fa5a97d1d362269f17ac9559475052624daec7) (k 8 13 0x9e97298b642ab912e5b35125b330a546a83291614a5b3155b45392663849a655d61d41959239386ca832b24d155188b13c6728d0747c608c141c93518cf2b99aac4bac66c89f1b582548ce5254747d1536427e8693639172d74747c54ccc6aa2a58c5b6c9636694363a4d1629cb114731d4ed924c9ea5a9bc7c22d8f27eaec386e2d89e33ccd565344c67ab7acaa89313068ea711a305aaa9acad90991e4c122d265097a6cc554713))))))
(br 149
(br 147 (k 6 14 0xa6cdca6d552d0515b39168ccb496aa0d967e9b3354d1751cb4cf525af9174965b6102c58355a3a9a2e75f30e57d567a9bc841674d54ebf31) (br 153 (k 8 18 0x45d3728a544a96065a5766e556424d622948d549535514a9a435515f4122337c985da1659b549525aa0cd525e593751caf5bd8124a9aa8aaaa82bb3377a51d1735f5ec101ce5ac12bd37c9a94559366d8ab579414596b4dcb0a52286826726e7b5d88b2ecaf59ddc57982548d5ae9519b99224c4c9aaafa08bb51d21506ab4d161bc932649b215659d45219b8c1a0c1c2bb95af90a27ab0d4d5153cae9675f6a953a286acb68331) (br 99 (k 8 17 0x932cd1316689a47c3125506169ea52217514b5b2a314ea0929929ccb8aba6b9a3a2a5ebb23e5cd7d536a2afad29493d53e422a2aed9444e165ddce82153695cd893665b6313dae8d5596a2a2a4aa7951a094750525969235354f50ca1d7d2d067859769e8d24190753569a8d06c7ab26aa394348d132cf56286cb48cdb2cce614a8391235c2c934f4d929cb35197619b415a523132bc84fc2e4a8bdccbd364a0e751f34b2db1e7c2bc8fb0563536aa4f51f29b51216d2a9f314864627a5ddcd651895a4cb596a2b5b3f63a0e4ca0aaaa7a86a38b348ca3d54b4a46a6d06a2b193128f41a28bb364a2aab0b47ca1d1e5b7b176b99124bccbc1a0e988d918358ebea2aaa594cba0a5b0b0996caac1065c86753a26d2a6a62bb5189ea172d444af12b1f598c119660d04b34c4c92aaa7cb62787) (k 8 16 0x45cd74994f290cda8a52d914149499838bd538ef0b1234a9729b9074dcb124cb2ca68242c9351ca8ca64a42c9b19a42b2c65aa4db53a2eaf0a745db24949347cd945c1ed96a7579cc3054e8f9778592655a2e598d94a43054e3bc2d468b22e238ae6b8a7a8f2d2cca914ea3a2c6bace9b92d32d0b4394e0fd8f6e2a3231cd1322c4b51fb390ebb9ae5a577305239bd8cce13292d9c4c9a392cdcb1b6e39906a737665c5d475786ba3ccb28d2f22645941536c621e466726eb391653a8e8babf562837355447e47675ad471b2c78d7b9a3f63cf9370da4591f5994135d671b33729ec7b7147369664597347ec79f0a0d8e2e2a53736d4ea3abf2668c6bacd131354f65a595539b84d6d2bc8b2a6d468294d8f0e182a29af4f29d2514732c8735ca7b4aee98d0429d82c91b75512d47daebbacc5054f60a5e53aee59c8edebb))))
(br 153
(br 109 (k 8 15 0x264c94a44b95645b3c2959e35a17490f62652e2d9169326f110e69492658cb448aaa56915648a4a44c92b6822165a25a64c9449d26e65dd57252a0c554d4c66eaf3122aeaf214a14466e2bd11bc8b2aaebaa8b37a48ad10a9928579526aa13dbb99e98873490854ce265a4dd2d9489babcbba9aa144592bb1514a68eb19314a55a5154758d159b99224fa164d2f534a1a26538cb15546aa2f53515acf3053196b643daae978933054d4c4cf0bb304cf5beee989669233d31348b5aae97a2469bc850a7c913c83e92ac115a4db3d31535156c9632ee52d3) (br 93 (br 84 (k 6 11 0x35cc958cc12bc44d9e5dd6660889b3cb3307422b4d951d21c99532af4798cb42cd319698257dcc528ea9aa8a2690a579434128a9798323) (br 89 (k 8 18 0x4695ac128435c7ec98c1ab987305453d946525414465e64c7b28d2fec83f515931eca34bd8d15ad7e486f1f48bdc9871136aa2a92b0424d8256b5c88cbf5289182529423a8932bca144e64508c23907b4995e88de4485aa3e9620a63f22c44daa2b963571ecc14986a8fb2d304b6534b5b33512eea6a6f498f855e6ed5224a52b55e88942990af22d2d29297a85114692d3048b3e8af4b54ac912dc3982979af29) (k 8 16 0x1230afcdcdc3266e96a4621eda4b4c91aa3e5dd4735c9f7b262a4b4a508892623054699262b92a298b665a6487d4dda655d274de465268353342bbb268aa8291c5cb195158daaaa99a295921268d334a5608c1a0846a24651f4a10a43926260a2a595e4d926f29698c93646ccc50b126488ca4694ac196a7c4951712f60ddd931b294b3ca3cc65a6484296bbbdfcc933e57d1cbbd8e6e4dd5749d179188bd245f20c64a7b37a0833aa2b1cdd5519285cb4949b26a99ad30da3291a6694ac14f98cb58933655767b2652521a6842c862a42c9a8ca6ab0464e4c55936a7b3c2d77fa9ac2abb1689a9f31969895e467d2529324d7a083590657aaf7f47e468b))) (br 133 (k 8 14 0xa0a46292c92b5559b9311b31553507a386751cee48d379394ea312d6c982264a724696e3433f1a430f260a5a6ae8d6121546284932c4c15999d53c5398d8f2cd36970ea589472ccc9244ad4c8559263598c7715ab33787753abc4f94f5cd6b4bd2e3b9552f6a9ab4912ce0e25eee3349f5566e27cb36bb4c488cd3068e3055a19d9314dae0af44d848aaa2d9526aa44529525924854957da62bd49a088528697968af3652d53e468b) (k 8 18 0x15b734dc93abea7a2c09acfa246b95a932c4cf45acc6c97a968f6b999e1eca3152b133d676b2aa6489133c49b5c67b249f59a6c484b34dd5ab1891484b3aa8a7a0ea1966ad1b28a926d719a91115a0a5a91e2c6bac6afa8648f17cb2f68a915a08d745ebe96eec0c65b99d5a4193e6beac8aa6a9791520e82245579191fafe6d1635c3db64419664f8b625d5d45ac44dd2e5196628d162db3ed622e2791659d549f126d74db4c28d3756ac6aa89749966648932628aa8c49acca0ead161b245d9ea32622cd9ea6b4ed628ca93649722cd313ea3eac64ded37130a9334ee518c616e19f5663d193e455ab458c7d8c66946ad0d947d16912c297a52a0b26462c4c133566ab))))
(br 133
(br 147 (k 7 15 0x2a6d5a46671e4c158c47eea26e753355e3254760949b197f4df2a968d947d2dc3942992ea60ac61559bcb4a1485115cd1f4cdac9184acf547516d660d5359d23aea2caea8ea6931454c1155a2a9a5552da4d9ccb41d375196328d064994d51646a72e2acb425cd2d5568e978c0d54a3cb549a28a4d4cb99474798a6f25) (br 105 (k 6 12 0x526824b54158d162852d51549928c1e1c6bd8e9f2f57c58d225155a5da9f2320e4c6cebbd4c54e8a97a524be9f1f246a0a9e2ba96dfe4b37) (br 99 (k 6 13 0x5ac4b65f632c79360d7325ab1a4cbd9766bacc92a625065b1325b1f13d598b1a8e8f5f1414f592125506e7635dc8ca8a8aae8c94a64a51d7132555a095db1b2743) (k 8 19 0xa1a8f2528f5d20ec3a8f410b35ee0ec3a8e6f12d19d539baeeb593729e46197454dca78f93747e9e22d2d9792347d4fb38c5997535ce8e2a7374bd4729d5e2f297abb1347d235045fea6b5b16b9a5e89d1d4fb78536e6b3aa737137a9a2747cf8a6aab3759d5314653d1c89acea9a3e91dbf262cd1351c9bd4ca9a9e8fdbf0ebb08aad29ea93474a52fa094744d2f96aaa29e4648c5268219e5aafd1c5368e77246a994157e8ea1c1c318eea75192344d472c242a9c339dc96a5297a46bb45828252dce8ebba0eaac953d4b529286c5ae683cbd5330f1f06f22e0ebbc8d5f63))))
(br 137 (br 105 (k 6 11 0x15cd9454a7a4b6f11291a7a2cab25ca2a45db2bb12fbd97658c91d5e2e5264b1f1b64d96f47cb7b6d5a2cd76cf) (br 99 (k 7 15 0x8aa22a6abaa4cbd172ab2150c97c95354c490af658898d5d215d8bb983254f535a888b14265a9f878ad04589516154f4bd315d8c14c5b214b6925cb33063f2d17b62eaa5599655c5eeb2a0cbcab5d9215059323) (k 8 18 0x3649b0933262a6cb6c35c573d9964784f51c569788e0acce4bd3148c60a5aa8d044f9666dd3c54531a0aaa91c9460d74a0b0aa3a7a91c5eae50445ee25c4a66b957630fa53a2e92a6aa0b073e2831729d4767c598cb62d3e6da2f57c98b1d4cabc5c97a6a928c133e5adb22ea915196a228facf0e14e5089f51454a7aba928acd4565a0a2e6d25e6ba5a60aa4444a1a8a2a53e3eb3bd9554c4153534bc9f928c1a7cb4ab94f23b7aec4b6fea7a2e8fa4697851d36c5c7c930cb285174f5314be822a2b3305319694191aeeae5052d27b234bd47b1a2c454a9496a68ba9e979664bc1b8ae53b3e33cdd8713292a5e45b5c4b5235e576539b2b5917170ab2eccec389f47b186ba8e53aeedea3))) (br 109 (k 7 15 0x45466d7b324d75d9b2aa925b195e53d2569cdc093bdaec9b25e6f471a7071258a9b2a3c9c96982454d929d6f4b88aabb6364d7b4bcaaa6e96c9ca0dbd5e25a7527c5e9628313d93a8296a4a94a2ac963917494aa93f154a5a743) (br 145 (br 93 (k 8 16 0x58c53abd2d1b32f24eab15e3e9968fb044bcab3e941031b26b7ae56db3a6f4f378a8a7a6ca3f3717c5290a50ae5324551f2b25cd452992941515374f5278b9b497a4e5ad2d3650625f5764d3626aa0a8b5714f6349d9634c9b5ef5e26b154a53dd189b2aecbcb8a2c949ec5ca75ae3e1454bd1741d5cabd8e9e8b1423052949894d5d270df3745d5e4d52f65d7745ca8a2eb5a53378facc5056dabb1eb7a4e24aa0dc4abb3a5e495355353d354a2a7ab5a9b2f8f898a83714be9ec7) (k 7 13 0x875de86a9b2cb316b51926558cf24cd92826cabc3b877578ce19cc6a76588fb2d7b2ad1719753a0e8ba8d176325c23e6cb2c47ef6b357d5c4a4cfb591533d1622caf087578c6d1916a725317659661b36b29d572719615251b2cb323e53aac9b418d917a5ca0ee226cb232c8b5ec9b2acce4a4d92acb364b1cb4ab24ddb247d3d36529488d90d76b23e8b1b28fb2d5ad3)) (k 7 13 0x12d24aa4d053d16b5eec63655a45cb367576454d9aa9af3727a554972dccb9b8aca93452e5352b337928a4b272d4f545a7c7c58d7ba7ad65256b92cbc8fa6296aba252912b6f6116cf5bed610648d549f4d894a628a99f2515e63a9c5553793d7469d0469aae6788aaaac993c5d960c7aea4b2728d412bd565ec9b5ad494a56743))))))))
(br 138
(br 93
(br 106
(br 140 (k 6 10 0x60ced1f2bd0b32c9b94b55d2d22e761bda6366174f090d4d4f9d9463651f2be4665a9c0cbbd98b579d88b2ccc7919a741) (br 172 (k 6 12 0x1132ccd329e4954f96ad25754fa58cd6993b34d6348d4ba0cbca592d89ad249646494cd698f44ee4a89a9e5757953e96b49534ee826994cc8862a9c98aa32596ad269dc492916d7) (br 108 (k 6 11 0xb8d3c9bd5d2f053d4e669e99685865a2685cb53d5369629b2f3064669d8431246ee5915f6ba52eca9ea9b21) (br 92 (k 6 12 0x55d3310b211464c9514b5255054d299696353355cb4aaf31c396923f4128331978a52c5ae6d2d2608a35352555ea21e56990a0496a3e28d13659269f) (k 8 19 0x133a0a5b615c55148496cc4a8a9a90ac258557242c14ce8291e243e93e135230fa1343f3c84d544aa20d040f642539953228848cf2994083c8da9914481468529025b0f2931325290220abd821f4544ca46a429b89f31c8ba0a6522244811e4930a6af628531514849a484ca9931451204242791ed664594a40b04911c941485312cde44291a32caf24cb0a14a7234659267d4c8658fa991a810b2fb095724ef2992682632d2f926a8a658a24da48fa5a468d7282c111f495674f683712af31547120b1d05319d9a65b0da3cac24d18293bc8b0cb55724ed289)))))
(br 101 (br 102 (k 5 10 0xc71321b4c7508cb41132609427d22ca745c9daf2267122469da64a1aca5325) (k 8 17 0x2a4870554593e14e458e72f0354c8b26494345548378f6a922d828d1322354129c994f8a745942790de3994a50a4422d1a23499639740f299245525393e30429e5e609792868a48aa44511754964305163998c35a7cc746994b08baa683ca341947952d445f1535789e63a5f4108d21ea621a27874c85289a99ae832d055d458791048d28446ae42e51a4caa64a55d6148c4b6c2baa6f4b8b9b4929255fd618b82c9b4c74c94e14d23515194bc5e5514c94e8bdd442d525888250d84244a331e5e1e8a1324a6a2c951a7514a09936a94a61e8519225c8a250a7cc722c698f2a59784d8e63d88b45d1aa924582306e27d09b23c5929c53a96ba47d232ba98a8f572f64393e4594e63cbc31cd6aed36824853111a608f399152588cb8926e98a42a0ae42e65e29a8b594a64a4ee2e85)) (br 146 (k 8 17 0x2c4a9090b263e449625c90b4cd235793331cc950867d0561485310c93c9046399289284b952a6411a98b265a5c9263252950a8c2684d153615454115244abc64cb52925224a4cb94689f13248a3446aa45057946846abe62c94a4cac110b4cd3b5492d2254a172c128ca549840b04a32d9427d020933415f5315c86d952b928cf22a4b13047906da0a62b9968a0b6ca331d12282a8a42a9269420c136eae999375064235d8eb90a1485522a712ac8f24d09929c914a5526546a1455e62a890b9495914642e2431e7685a649dca6826489491a64a045190a6d31e466244c891214a33cd6448b265ac514164a5228263a433b25a9dc4cab98f234cd320de8fceca3c4cd34789328546cd) (br 166 (k 7 13 0xa52bca11429bb647d09a579262097213220a6c6b13289a251a44d3729c5b4a4af32852a4cd93eb045298e6c83eb6ca927c104d632a3582850be9d9b231d4217ca0a673744c8c93e31a9d82c52baa088d195824291624cfa8f2ea368fa2d90a528933147d234d929d82a3) (br 171 (k 7 18 0xa5a76998be41850d044fa763ed6531898a12944948572990db4c8fa458b9a0a66852428caa20af4699a93acd8358c4ca823ec8d5352ca0b6cbe8d92498a66cce6e24c99a4e23299a9b14cd2f95d53c2153e54d0446ccc42a2e262668127c3ea2e4cb6c4c87d26c85318aa2b93348cde8d5cb04918deb1b2abca8244e6626427a466f0b67d24cd960a2ea3) (k 8 18 0x5fe66a3a4e6c97c91a9c8d25a499b31311a364fa2bd9a12940a9d8a18e5065aa510e2954e4b98e2dc7cb3916af13331d1a3ca849193189a6ed914a8f9424ddb27d1232f94e9b9062c74189b3448d3744db28f8c750b153229c8b0a0cb54a29c9731e3e59c8b579426c85f29d3744c83668d92858a993d8a0a94b10b12851ac73649386546b042845d4d532c542cbc13ec392e59d3d5d0af46d04264cd6c8b67d22e5e4298a8ba3c539b24cd410c154c835296c44d1a66b6485266a0a865ea3))))))
(br 105
(br 107 (k 6 13 0x29444ec252b041b242a3e8d5496e609624ed1f5297b2f2f2ac8752c5522f653252f6b991f364bda58933655f52e1707) (br 79 (k 8 18 0x4cc4996e6092c4ce5a3ba265b133bf926d59ec8b0a92f54d24cd95191e24cd960c2c9b131a0a4a8bb2c2948b60a4adb22e45933bf996494cb859366dedc9098e6ca6645d252dcc1259132d93b10c9347dab3d89345917495964d94d32c9098f25858c1495b7a91825b9966a933585af44d63979595e460aa52992e6c42d465b9962958232daa4b64b8d0cd518b13658245c8b5b9965e5594a64b550855d4d51b2c1978b71b2d5306c230450b669a12a6a94ac12f5895664b71) (br 184 (k 5 9 0x58449214acc949285bcccacc957a6a895668354f2354b240de5694654a83) (br 65 (br 191 (k 5 8 0x4bd4f22f3b29f4b62cdb093a0916cb16e65a0e4ee4b55) (k 8 19 0x28cb29166cb1e5dd271dee6b3a26a7c2c99a2f3b1aa85e2cdb28292916cb12a2043a984932257a6c8cb2dd621754d494311246da154a2959b5522e6794f9097956519a29b29983c9128caf4b923458a1449146a2a42a511252b34d9aaf1451a5e45eaa534d54be164588b4cd25d59363555542f1645d966dedc428923c9b25b9465e9694854a6699f45ccf24aa7c856936533b1ea497a4a28c936a87722d964bcb7116cb14a66c1c99a42a2c96ab9b1466aa0e6592d92897a8cb0adccb41c66c96ab8d)) (k 5 8 0xb732d0712a66dd441c5d2dd2a899976125248533c39871e9334865ea28509e4b92252b25)))))
(br 108 (k 8 17 0x45c14e9ba44aea66c935d472f146b7094a5592c135409b6d18e57a5493a0c57a8f374c850d2a2f9066ad751654c83c3864ac72951d611313cb5a2656932361aa9924a66f0720e50d460bea1a8efe5ccbc2f9234a9729bb04d59992f51c609ab331474ba7c2c6756326aaca62952ad5d2ae326672f5191e224b12e46b99249a54651ae7d2146bb15822f4c55b9592969bd1c99d8dab1316199a263190a31d8a22c61091999bc551744aa6455995172662c9224ca2e851f44fa2ec56091e13245a7cb10ce4598ea745e0edb06310d27a58e663a26324a927c7d14628d166389f3252a3ea64485374cb34d5bc8951746d1d59d5a4b08ea0aa9d647614a86a90a6220a64488956493ea70f2264c1469f45c91922d2a8514e48932d5ae94b4ed434dd2315e93b262ecb) (br 102 (k 8 15 0x32449592af284bd2ac9320e6a81bcc74d6526aa83339d864ccef655acc4996624d1616547282a3a43339d95618357283433569628c49aad4b3558f131413125d25a9914f97a67750af97d85461268b1064b592a32bc31caf4dd2751837a8d0649d166715e4b4932bca1519ee4a24a99ced815cd651474de4a99a84bd83896ccc9749c4fa8e93192af608aca45ab0b15e63851a449f53845de463916579ab41286839ab173a84ca449f20d26cb) (br 87 (k 6 11 0x2644654a2cd33cba5347089164b4a5275528cb588755c9065ed54216a346aaea6891a34ab36e4a8397ac91b6658c518a1cde4592249914e4c917194884d9468d29d92c1) (br 84 (k 5 10 0xab35e5aa8a8c7b0ea58a6507147a0a4696b2c6b88935d1a1276596685a548d6493ec1) (br 81 (k 7 16 0x12344c6a97b0b192285192e4c9c290bcf899224b935ea2550b65097a6599c23532c490a4beeab0aae244a12f4b93264a35d196a9972d19241d7a356da29d068b11933d1a629aab0a4a19ea51f4953158119f732acb32d87d3552d2ceca25a62a8f1348ccfab88b116d705307d7185a7d261ec671acc944c8b2acb33b84ab2435a7c911f44f8ce4c99212ac967a3596c1) (k 8 17 0x1666bde44f8ce6bca4c91265887732c934a8d73e8d727d0a1230b2cd236aa2c599961aa91164954584f922db42ccb33993272b29490b48c9320cd75c844d0b2ac83c399c4d90659956244935298b2d21691d44648b146a2d320ea4893e25592993d89b22c588a5a7d128c972db13eab28e499226bae30b48c48af28c93262acc5292ac96097342d430ce45983332ce0e18296a6ca39af0b4652323241acdaa64cb6dcca3c2caa899b8a8f1323273141495174f92948a8f4316249a8683173489072365b1c4c8993d8b3839aa12212662ca489465ae6488524c9922d3edb1b69b48c628fa4a9ae24cd52553e64acc6d90a35d2664c2d8297))))))))
(br 144
(br 105
(br 146 (k 7 13 0x41d633744cc9a0ea695359d4d9d8a9e4d8541ef64ec9b2ed55b994d41ec654db650549536271f2925c8ad2a4d72ee622ee9a1637b5ac9383ccc529b64ed3344c99dad5a4ed3344d762ecdb44eaacf29241d4d3c8bb61cb2aa258d8d1a107c6ac663abf49c893324e6ba268fa674923f4dbe89da5f9333d4d41e8217ad759cc79684be92aca83072e4cf536ab0b) (br 153 (k 8 15 0x2828fad2919292524136482aa69aad0bd256ea35e9a54cb329b7b5ad4b0be49906488de6b17a6c9268b56c1c2b5753299a2b429a7c914a858ab4cd8292d29a8399f1f24d4ac115ab89ae2e4519835115a5c953a94eccd52b6a35266a972a1b2549225c9716691b653a85ddb4ad5260abac4449836925622ec9f6085199ea6d544a916ad27cbb13ec16c82f54d6c983551b2ad244d21044beee91a0f796645d93f893c8569a479b48830da45ab445aed72d512635d6b458b124d731ae962b4d79d8d933ca6b7) (k 8 17 0x2ec5a4312cd3b5299a3a92a6ac2c56a222b4b1305aa3052a82b646ca520ee4bab4c15351117a2d8ad556226cc1cd744e160ea82a9a4789721d136ab646bc4443a4ecb5d90b4ed262ed9e8fa2c8f90b604bb19e85dad576a86a95256aecbda966da771f18758d2e439af0b4a65e276a2c7d3d4a69a0cd97aea60a9b0b1aabb33ca648d314ec42cbb4dd5a51cbc91a7647e5e2ee6296a6ed530889a9a9dc7ccf25eb59ab0b1dc8715797b5cc737d3c5899a82885cbccb33c85a96489523e9170756841ccbb2a8a82ab73a55d074bc5292a7d6085c912a50bb529f48d252ad6f494aa35d17185a3e5513d2ad55055169a17667cf551119b8b1aaac7dab41)))
(br 108
(br 153
(k 8 17 0x628b7828b7aad346498e4594f2b6969d9ae4bd5614da78c564a8cd74dc8c628a691636c14653147d2b58228e93a6ebbb049b94645b3ca9a97312d72308b60ae35718282a46aad35aa18c9f22cb9a0b7715e45aaaa5d34b9c8e5e35c3e90a5698ac115acf18a56a9f4d88aecaa98a24667dfca3aef4f4adaa5358248c53e9b55978a5b054d33cc94b6225244c8ad66d54c95cc6a98ab99955eeab2383c2c608b2cc6ae2ecc12a296b3e23132aa62a922142f9729bc14a6b158215ac10c982d34cf888c12aa62d365edb)
(br 167
(k 6 14 0x29a97c8d0b44c88d2c28d4b919566dd5c5ec3b4ac8b58d4b27d576a92397896a8a62b04cf8892355d63325735569abb05db54ab4be466da26c7)
(br 83 (k 7 16 0x95d4c83155a6d8c67818e0f4b28cc133ec633e7612a42b046a8a3310ad3245327e9652c8551c1ccfa98592b49f49b2c5daac9594b2bcc9458b5a8d5a419264d93d4dd7655a522d72b26ebba889ba56d526ea4cbd07bcc8ca99074450649b6c60a966392e5da2313) (br 76 (br 181 (k 6 12 0x1976342d3b4ac6d97632e4e4bd4c52d535d94b858c133d96a30cb35493cf58d5d8b1a7abbcb93d67aa249e164aedf2311132d8e6792f13) (br 195 (k 5 11 0x51916a99066495a95b2cb1ae6a99070b12f55ec629aa6db222b1aaf13) (br 202 (k 5 10 0x4c497a5b0b12f4c6f2b7a7b23262a39992be0e88caca9926db223132df4d) (br 209 (k 6 10 0x1e52d555b52aaa4d1d97634a6a936f4f433d235dd3dab84a98ac15653d33e2248e5e32d0b36e0f79) (k 8 19 0x1131e52d555b5322a991298a9aa4aaa89dbc58e7689a6f9728aa4a1688e34a6a23512ceaa912a4d1d3d19e3555591aee5648d9884f95acb2ab0b36e0e5554951d454f531ba90754c535dd3109532e8aa4a6f239784a98aaeb050733e237915e63af644c5c555bcadf23ab93132eb7c8e5e2bac133e2219f23246a5c2cdb83f6c5352632c989172b42d4641d2f536c665cbb2df2f5364644627cd2eeaba9a27695aec9bb6c5db2ea629b0b36ccb4994d41c6099ecb42d4641c556f2b7d5c4dd7685b2eb7cbd4d918554d7bcd5d1189efc5f589c8a7a0bb44ccad51aa3ec14cd25e9eb14baab48599e95bc8aab04cf48cb7217072472f449596b57d98a9bb1))))) (br 69 (k 8 19 0x10b4ac25d7655c8c32e964b9b685a575318ea5ace5baaea318298a471312a3aa0a55daa888c8b728d1e4c90eb194b505ce92344c964459b5d14d33c6dc1ec642ccb5184af3b4d41d2f91a27cd2ae52caf55ea65192f5dd57536c6534cbcbd0755e463551189efc2ed4b55ea642d464ed2b28cab42cdbb18b92de94b2d7f4f64648e27b1216959579190b4aea6899461d50527ad544448d1a3c9928ca5a82e7435616559766da264b222cdaee8c88889b5491af496162d54148920a952f73a3299b952a658c8354e16959566d8c14c6278711a8c8b93aaaa4a90b2ec95e75136a889b54ad2550560a2212aaaab4c11885dab4a93299b79) (k 5 13 0x1828513e56b5505216545969502fb1d5752c54c9c974a95a444ea8292c2c5aa828b14a8c4cd))))))
(br 102
(br 101 (k 6 13 0x1192a428d4e1796251f26a65195d91985a52c10a5a3a7a948a78f8d649a176913d4a50bb5926abc8c54d0b2532328d4f07) (br 137 (k 6 9 0x224c5266ab8b35d98e25517112664591f316aeb5adc3254955666616ae50464a932d5d8b363c94a48b249532d5) (br 133 (k 7 12 0x12d4cc5d9169994623e99356d26094b53cbd91893ab4d5305672f0c72bebe304a55a6964ad3d5cd6796c44319112bd0699a46232af444bd518cf22ca755967071896a559968a2a66a7ae68964b82664c9c8af228ac91337928aa7d66aa614b333e8325) (k 8 19 0x49666a733c9325e5ce2225264ad32d25eaf22c4b4af97a245dd1f44444a14934fb464bd471b6f69591149d16c10da45b3e6649c09a62b0532444b2649254496997ccea62cabb92d306222e6c1979ab33a5aec679191796249bb2519c98c94670ac110245b3d773b0de8f98e25a579171118ac129264953250ad5d98b2f18b07356660bb168bb4ee3e22c8733a985da2c7d31d1f95acc5e97618ab78b3a8b04d5ab84297aa32ae0e314b311657aee5f23))))
(br 93
(br 99 (k 7 14 0x52c7c99a468516c5286865aaaa950553482cc50a4b58b2510a48d2596926a31722aaa2d4505226133334ad13bb966b4cb54a4b58b1110591a621327919cb8a8b512d697a2292cb54acb082cc52325ca54c83391699464c21664ba9a992348ca94b13c897c8c9729522d5) (br 106 (k 7 16 0x13565094c52c4314c4afb51a48851f48219505236620ca4590a3ed2562990c5a4a63991265783216caf19c8b234a0a0a409b49a62de45e533692f298b32428823918a21765116b131692554af47caaa8349bc9644cc58d3389d054b3273733d23bc93744ed27922214d9994ea7a824da882bd1f36936f22147d29eca29c4a0da8529472b92d6a69415e676a597985a4719) (k 8 16 0x2642a52d3244a5e4a93246b252e44c9369496247a1419c6b92932890b9268499bc99448a24ec24e8e8fcac2d2b9b2aa218c8b2a459449633348d0b05053a27122c8b14cad225a4d25abaa66a68a93264aaf24a4cb2c85469942f9579b99692899324579268910ab9469b44b49a65926a08ca7d2ae918368f2b91aca796496a5ec6996660b2329be8225a4d47c852534d0da31a4c97af2b586232b2c54c44fa2a599524c92e64a102b9164631f54e0fa0cf4712688b5ca7c69343681a2675744525414151949b514ca94498491b4459289342845204a492450692591671926659aa4499499289342a26ca24ccb21519589651128529652ad25222229292a68ec42934416665f0bf4137889a6f3b0b6889264297ca090a4b622b5a9b511264fd9d321b4a09e4a0a652d5264a214398a68990588a4a8118d4ec5)))
(br 87 (k 7 15 0x99494b124c2953141d4628ea3218c628d07499253544991707b183da4c9bb9c2c4cd894292f4c855c1c99ba92b4be9aab92b20dab2313288b6c48d6228d4ecb13220daa64952b31269294e6a98a19685a564aac48929cc53382c656951b485354c52c85392a45c2cab32cdb2cd2211e8914f293155a29d92c1) (br 84 (k 7 13 0xab28c458b6294955192e2bc2c11a4d254ad51a4e2548d4592e4cb3c4f9aeb119651a0aa713311b252f4951966185a3e4c84c90a358f659c2cea48d1342c6094ab35886497aa318d2344c44cbd959224fb2d4ec7) (br 81 (k 7 15 0x48c6497217311494d53a848a94b92f5270b12729024984791357a64972a70a585a7a9494e6491a890675d4794b61642d66496264bd0791b1448c9294a368fa4a9ab0b268278e693934ad6783249126a54269f4ad538445238599e498ee954146d2347d44824cf6468f23ba6413d27858ad919bc22532a4c943b95aa76296511a4a8f253912c55547d1263ea9652c1) (br 75 (k 6 12 0x4ce0e9324a88a0edb26d231aab32ae2985388c4ca591614a319165693e3da4e1644d234d8499f4d52544da1656b15663245994a9915a46a2c529f5b6c1) (br 99 (k 8 15 0x4cc8348c45a4eb3131534f245859b14a5488c509f6da264d956a525a89a0b3142c94428c52acb93d82ae173312d85a4c49c4d4a254968e6a531567111515752752d77999264cc5e9277358e1655cbd91885dcc2f65693aae97d8db62a239ccc8b58c88cad2359c1c53926296938d33322c4fa5648aea83a4a938590b91855b144dc2c27cab428e6a72c48b2ae938984949952a4c1951ab1225050be92a26c56d8b111a4f12264c9c7331566c10434989924cbd2942454e9b858d71d44aa0c4a9628b49c7330566d50a795a8e4445e94a9116395a764b116a0a4a9f49885a7cc624eaba76a5a8e9ea52931cee61492654aa72c5318992b15d2914f0b14d57e5693918948d698a8eb147d06cb) (k 8 15 0x4a4b156a146522691a5624d9695354569ae2b495414d519f57ae895654d5a59875bd5714e9319f95aac2c4cf64eae64f3ec3a962c4a5b7b6d2325262acce642d2310a4699eab36c919b76f52c6da46314b133d567333ccc1f5b636c95495269186f1f566658cb48d4e33c94ab4329f42c55a4fa14588c948e1659a54d54592548c65a463252385a5267a2c9e1170b48c14cab99916224e6b18c6db0b142ea631ae691b2ccf27))))))))))
(br 147
(br 108
(br 139 (k 6 11 0x3554328654ca324d824ad4367a46cb13eb1a7658e9665b4c26291a34ad3359616d6321daa107675feae5fe22bb0ad2ecaf2e5822bcb988996db) (br 153 (k 8 15 0xb750c2de9aae95ea8a6b110a2a62a4ded533da96354c79d92f31d572320ebfb3e524c5a54b92226acdc9baab2b5194b12fc5a56a33d883a22a3418c118aa2c452f55c2ca88f25785c6a2ccb0e5519c792bdaa1aa4158a46a7c9bd4c2fcac468fa6318a829b5825694929ab19829f31d5397aec638c62daa64f97127d635561612241b1d532b49fa58aad34cf48e7654c9f5db4c2924169a53676c1bf8b0a625ca3ec1c984a92e47d5a4cd36d6346c147eae5354741499a18a5aa694aa2abcdd312c31f13e569925ed0c2be9a9aaa29bcae2217369346a1d2e5edb) (br 83 (k 7 16 0xb398f3b1466099f631824fa9667d4cb5d0c3da766583baa6a35683b8be5b90ecb4ec6b1cd232315e254912bce618281214731dd46a1cac8309127cc765a4c49862cae861dcc791aac2fa625698258d962bb6354d8317cc125e765e5454dca991aec2bea60f26392f1112e63aa23cc1d0625caf4986720e65a56c9d8cc74b463997512be86db) (br 181 (k 6 10 0x3599ea3b2c67a8f2b14641c2c5495a4fb4c36906bb10a4aa0adb10b50d46918a342cbb418a3d192d47d3d4c66e42cdb4a95323c8348c2ed06c718267a8d9699) (br 55 (k 6 13 0x13720e169da56a324641aec9db4cdb04aa6e35a8d7324c83858832b4bb918bb2ae5620db606b51c2c5dcac8336f0e99) (k 8 16 0x2c6c2ab45d584668f2851724bd6254a549da569189899aa325cad859a154d76d50bba8a5a699b70515e2547d608db2175510a629346a9e4a9a6ebb23eba11e5da0c919b6950cf305465db2ca8ac7492a29ecdc8888d31495a8895609354bec7791b8a3a3e9db2c65d4cc1aa660ac696c2ca9b6d4319ec1a16cbc8ca648d5311aa312aaf292658da3e92ac125f6320a48d6354eaa4dccb35488d54f228f2e48d534dd775ddf9372469bd74dfa6fc72bb910c5aeb8e67722832169530aaa95a334adbcb2f6213757ac7595c5695552d4f42dd8257ac7492aa96c44888a32555e0939d8be9560ac779d1856a0a4a99aaf1b6a9a465bb05630c158d2d858a6d0d2ba39639ed772a99256254d58593b699b614ba990651b2cab0bba9b26c1ae6b19070b0cb518cba988941d072b0bba9b6d3387))))))
(br 105 (br 139 (k 6 9 0x5b9aca190e30563330a958cf4aa926306c72913348d3d32efe10e22a52cb356ce92aec0ec6b36d5a41976cf) (k 8 19 0x2a4aa93f5112b2917294aec4c54dbf9724ac2ccf122639462ee7a5249520d0717155546cfb1ab498e7d859632ed45678cb2550794d7485a3e499625d885da442a6a6a94a2945349292949344294a6acdc9485ba4d3e48a548f99e85976b9609352a3111269d99e4bd774920ea1a6f29668cd3053711a91916aad25c926fb929399293790bbbfaaa34da4790b1a4a3e679763c94e8a0955155ab1c2d1f2c4cf10a56a5ebb54ccc1454c6e6bea5a9bdc59b29b7f292a6d5563859371375568aa69230b36d635d856553a2a9a9bac70b107536a6cb2a6db8f9852c2ace4d4d9d8c124d4d4c686524b92934d217071375dcc6661b4a3176aad14cd15a5cb045daa59f25)) (br 96 (k 7 19 0x29c25ca39998ab312d92b0a9b94e2aaa9d24a7494bbcdd1f9993749656bb089316668caa22ccc92ee532314588ac211654a9d3796a4a4dd5194c2c58d43a3a528f9264952985b2c85a3e5398a315711624994e628fa4a8d3794448910b2252353997690fa4c91251d55354d34912a62a8f292528fc6522162db28d2323ecb13296a570b2c84492549b6ca332c49a670b4f90b4a47d29d92c7) (br 93 (k 7 14 0x52d0548cab2a245d14496564c596a59b6685052ce764bcd545e472d262449669192532c3ccbd4aa9147615379293d5152597867a3e92d550522292cde662169bc4561225574bd85a5864a325999f11222a8b0b2595892aae9bb3e762672f9185190263a651729c22e7aa8a528bc8d96cd) (k 8 15 0x8590e751558595662a7c2d98aa6a0c5e992494cb18a52a65ab3c84aac4a12f51613292a8e4d6155e1aa29d5d49a4b0b36c85a8652e9acb13251acc6aa86b8c8d05a8a44889496a9963e92f444cb35498a468553a2e16632617774c64b2d125519566592342cb35892344852d2d51c2d2320d4ea923e2c7655dd9e49892a6ecf47c4be52355266288b67ccd6625f3d54451ca4c51166ab3c9319ebb98a53a663da5eab918acaf29bd156954415d9da6f5599ca45cd1f4de8a96a531113d4b6fe20c41a24c26292a48d4f2f2d2576a299a22d528aa38992e6baacb59aa8cf445922953b614cf969595466f258589920f250c6a1946a70a783ca4244ad53a2f2314353c7c63a2e918f645a4d96cd)))))
(br 108
(br 162
(k 8 15 0x1d46392e8d17665b34ad0b2508cb12e83568aa2b4ea828cb6697a8b0cf65a220db5d92e51dad5a8289733d9a36d236297a47d2bcaa9c52e469ba564bd3769d3c4ad2352ccd65a231721651a62544325554682fa774929d5a42c854ad858250d235b9612a282cac2de473147e9a4ed4b08b9197745e96a894b20e62d326ca5a9b1f4ac2b4d75553791c2e0e2ecab36cd1afe5d4d316ec12be9265d075384b95e53d36ddae749136a7b4c8c674c4a6b612b4b7b4b2615a5bd24a79188d41422e92ad60cb65e51c2beb5cdf2645cc52f060a2459468989832d147373258a4dd5a66aecb68a764a6e26f314befedb2dc27cc129aadbf976b8ada9bb4e2333)
(br 165
(k 8 16 0x8bb4cdb1170b15a5eaba2dc996554f45cea62a6a5455942dab2328665e142229915aa745d8aaa9519a89bb4d434ad1342d236ab0413ea3dad5d53daac284cdad5d26f4f62cc469936a39924bd766da166b8d54bc94abb11b48859512bd5db4c4561c99955d5550da3e95b2d2aacaca456cd43565aa8a529addca1a22b08925dd43a8a77af2aa949519a95b691aa95aca354b95465aaa9119ae4d824dd434d5552dc3da865b9b72b2eaaa9ab1f2532fa68c1155686932f355354f54d4a4a6d46460d345d77a4a9aa8c8ca4cbcb0aa2a6c7d11155546470b4ae0e3223c9935d28455222839ae5b86ba350a568d72b4c92852b752228396fa5063c45234a61695a266d89695f1130576c51a654d3b4459b5da8e89a5691b566333)
(br 168
(k 8 15 0x2466db147d19e989319d9a65bd6334e4628f6b85b54b71aa66b2c304cf5d98e69c4491a8e9daca9886ac8e9ec388727d4763d638bd5c63ac669a9e3e94e1aa62ac6c734ed74319e5e4891eccf888898f667c46ae1eccfbb869c4505a6a62918655d48f86588a5b054d44dd051b5762edb689a46c51f45788b2e4a7428d727d2e36ca348ce69560895c4d2317ad35b91726e224cf11682b5ac196aed31534535771f262a6a6f2b1ad96a56bac2c4deaa69977236a891c2c48aaa6b955c0aba54b4e0f33)
(br 171 (k 8 14 0x12951d0555491a76a3882b26ba8b1719da5ea4ad64ed439ea8e8fa649da278716964d8530626989319d9295be474f1966dac69aa8e51cc958e7691c5c558988a6a39d8c935d3b2ad3619242a0a4c4cf9bc4417d8a82b0448d4da4a229894db8882cb52347d1760b5425c5f2e6d260b26a694991cbd765a5055556b2aa6ba6c56a228285f1d48b4bdaabb4eda6117694c57724cab28eaaa6cb4b2698982bb26282aab3b898c164d314a42b65298d3460b26a6a532f2265c92a9bc45b733) (br 153 (br 152 (k 7 12 0x15abac444b976c12dd072220d34356a0e5b9d420f753aaf45e91334cbb48eea41f4a8514f4ed3d54e22a492944d2b36e86445234ae9a83b146d842c8d5df331115eb2aeb4319295b06be44da6306469525651d2b898b0aa6d6a269ecb54d5d96b15a6344c4faeda62ee46d5) (br 136 (k 7 15 0xb4d3cafaca69a5ab4cd53b10b96d1c5d5716449ba9f6996d4c33e5aa7a76a9a8f612d267aea609696ad74a3982b4ca45d99f3d41c26f9310ad2ea4491e4af20aafa2cb7959a626f714ac9baecab34e3f4d) (br 148 (k 7 12 0x4595f7f34c17c8b1253bbfb045d456d54c5a6dac62a6a2469560a8cb733a4a87b1b69a28d9e5b84a98b6f6058343062d3d47b4aee554c52de9b2f15daaae622d3b91a6e499554da5634aaed54d769a8f07) (br 180 (k 7 15 0x4ae9ed5315432a75517faaabea3aa7354f4539b6c8ada979355b63f4d06baee5e4befe4bed6b0a86558d5306166d8b1dfc82aeb4f4dc69ae6419264d947079182b5764d9b669cbd43304b741e3e354ad2dcc1287351aa568ad4b8b760cbd61898415a689dac44daabb36e2f49) (br 150 (k 6 13 0x2b47b354b71aaaa8fa56a6a628aaa8ed51f4ad4d45bb1692c106a8fa56d25837164c42c85d85aaa1b3c2aaaed265e555612936342dab23) (k 7 19 0x5552f25e9ec8c91885154adaab05072aaaf853cbd3d64646604a955656aed344bd4d4eeaa55576559b69b85d75aaa8aac1cb7354ea58ef3811054d485c0aa48290a9aaabb7156cd0c141ec7c910525f554d7025d99bbd10722eea2eda65790753d37356c7a529eaa90b35cbb2acc1b1e6464ac66b8c15daab5d9186b1ec8b24cbb36e2e15daaaea9bb048ba8ebb9764de86b0b3e2749)))))) (k 8 16 0x28e4ba3e51d491976b68edecaa64b599243a2c48d13b7a9c899aa91a5f4f28f1710b6a94f25685dbe22b093b64d7797e1c45e6a4ad3b48d0b6a9233059630523978c1a1891a172f216d550d2f631b65d4cd58d65354a7414c5aea2eaf1aa355114ad4336c1954cdbc7da1c2ed24470a658a7cbcacac6a4a16d52c68bb2e4644cbd29e91b54629136ad0ccb9884b8e6c55553541485b547d60b1c176d51d4a9216ad24698af51653ca79d5053e92f2dccb44505116d5ae99358e2ed3))))))
(br 105
(br 162
(br 153 (br 84 (k 4 8 0x85afe5899e45d766f20f251625d99e8b) (k 7 19 0x912ec6b922162ad1d48a8519ecd19ac115a1428b45db15446f4299a5dd222553752582890bb4899a11349608a49286f4948b448bb14ee48896e25aaad258283860d255150646989644299aa8866c1cb324b234898224772691226088b8de85244c144891304b2244c134e64304bd448d266de4668bd335414c6f27910a60856ada41a2c669826f448bd2b4d217cb1aab3720cf369)) (k 6 10 0xcf42c8fa5e9bd3c65d045da7a678cb8fc5c67ade8585690a89337122174934b3258d7f548892a6b325))
(br 165 (k 7 13 0x123535694a4bb179534874dd2627cb9294ad8fa161a4794a562172850fc4d47c3da4d76c12168f962304ad5daa45b91f0c14beae9baed0bb4917d7889a2e9baec9342eee42e4683b348ca2e34ab12ed3758c6a9170bbb9292538f25f6325e8725f0b9184de664cd76505634de3e85d24a49969bca46aae519608a542d752a29eb56632d) (br 168 (k 8 17 0x22f4910b6a8c2a464a6592960d8c524a95656294a169f2d6a7a4ab899a60d541b6c5a92b5905a0b06ae22ec114d57b098d24460922a99286d2245b245aa4de22bb29eaba0a42cb7dacbb23e4a5b94688b5c19b2d6a952a6a4a8381855d5890749a174912ec099a791832919b6912da4ad37f146a94887516483a52b4a44b4cb4c1aa92545c60aaa9296e88ca49d9b71f1d4255826aa4a98ac49bc2d3e16f291164da4caba0e5ba76b118288a0f0b6b84c6ca9aa0b571354165a49dfd6b26291aaeb5c94abad6bfd343054a3060a0a5b49e52966c44488920b3abad6158f6c109d125cb557733) (br 150 (br 133 (k 6 13 0x2932f57d5347d3b4dc5265e6aa6eb2abe88a764dc88b5ea6aaccc2d6bface97c8ccfa493ba99539886bd255399955575599bc946165e28c48d9cd731e4a31d9741) (k 8 18 0x2a416c87459366da7616e60d2453e932329291d0430cc46bae29186198e645baa498ae563331aa88823692c11aa92a9f23505110c144cc5990e425c936091a5294256a23691aa60a4a98a22b90a541582979379295aa999aecaa9174cd252e5371ad5a6b937498d74d941354abc5caca93252c6c992545ef7232af335d899a837135c9b1494de4aa0a2ebbd58b0b0491b54b1d0f16305252cdb648d25505971f2766d96649849b048fcbccbb19755ac45a672f32d115d897d3d5d19688a33172d291cceaa177334ed236bca458ccd419372f6549661aa92a5c9323cda19d467b26e2b16f4a6764b1621b4a33ddac6b10a368b399aaadb5689b12f6b03aac57244a32d523c499aaad2de55e672544576cf)) (br 102 (k 6 11 0x4fa2d3b2830b2771f12321d1685a7693089a225565292a767b42d5acf0c148eaeb0ad656a521422cd255d4f52988937928949129721e5ebb) (k 8 19 0xd724a83a2241ed30b47caba22b4a76cf2c48895abb10a21692b8a8288a522fadcca5712fb4915a4897741414da3229b8bbbe92f4eeab495c42ecf3312cb4124ab29225694a429766852341eab291ab11416ba283794c44294a92a6b49176b92aa9aca77a152b2973412f2b2d853115db9a6edca82aaca7625f442d54b296536d0571585110da42ca4b8961aa83e88b25214b1594d534892d5591b68d75ba0b5dcc95d2f24eebb5523e8391f5b647412beaaa83612931115dbea82214a5aaca531c68556928898439024d5692988f2b10656b922429761277d568bbaaca6ea594d5415555d4a4a86aea6aa6a268ba525f1aa89aea82df45d9ae4895a8b2ded2c1))))))
(br 101 (k 6 12 0x9342c26493638539524ca4ac78589f2057624d46a512631e165f123165195daca949262ec9131e167b0b4d454946576b28bb948bb8f92628e16c1) (br 93 (k 8 19 0x1615a559524c909721e66a589719c8751e1625e463b10ea383ea5c6721d47a989c22685a64611d93721c4e3ee3c9dd9c928891e5aa4a623171932b0893246484e6642c871b8a71eca1225228b051d44793255924699d264a13441224796a842d336956485ca6221931725c674593ca499254d67979aa88933244cf459642f8ad419591e4c99289295c7b3552f52e92192438dc43ac757095166314528c64a533355c518a34499393608c5a9757316a599294ccd2bbb9374bcd54456f12f5ad8251a22225ab3311397a230b2232bb4a7c6096104e60b552f448c164848b048f354f28cacc29444c83b4a25254c8b348c59993255184c923692cd236a83da577726695a27692ce22c7) (k 8 17 0x4ed2b22cc71266284598ea724cc54aed2304a5c9b0a4ed9e266a733cc54a467a52629144f59e94b2646a324648d262473355d9eab1164b98e1269222c99dacab4ed23949332bd2b2acc78f8a51e489112a32bc9731d8a256a322d9eb324a419465a48312422cbd538ee4ba8ea3b181139f4bcaf45a9c570c133d178721c22d824494aa0d1ca1cdc9485693eaaa8f43458ad355669719e4b8eea38b499f114a66e91a8e66252c15dcb3a6723a5822d1253a8c8517c7b25c499171114a4bb552512655ddc3164a6ac8c6aacd8f0b)))))))))))
  · exact (br 98
(br 109
(br 135
(br 137 (k 7 15 0x1414b53299cbc2de96d5d2b4c94d4b496d065e12e63cbe66c10934b5821329322b2d5d9154b4c163c943244dc9f4d99e63c0c5b10e6392e932854a65db320c8f12e9b33d5a133438ce9ba6c96a0650a7c8f5c97a4a52f4c441cdc4759c8725697b1d76df) (br 149 (k 6 10 0x2da26c8fad92a1b3332669ac1176274cd425421774d305316c8b94de5a23ca35eb7c334bb28d26509519697b252c651aa72f) (k 8 19 0x4fa4ca340d531765192edf2769aa534d09760a9a1769325d17adc9452483b0953b5aaea695a928c730e8bccc8354c99c0eb60a697ccca340f2e54d5b4952fc59572b499c9454d0325d8292897a94b96f89d1cd5b5bb995340c8bd6d2fb3a6c2652d1869e54e8254d5b12d4dccc678a333d5a2f2a291ead6097a5ddd4b19419984dd1d05819214cd1554541a9e24498962d84e5d9469692e418972395333d5b3b937572a6999065d8d667dfdbe206b58a326e96a9b7d410ce49ccc49a669a51d972ed2d56c40d6b54c4356d3651976df5065e2c63cb3456aec4db04bc992a0d4c9497666cce4b37)))
(br 130 (k 8 16 0x1115354328d4924a889822a2b0b05b32d1825d95aab8d99b84e99aad304a736537a1a96a3a2e31c9f25c56a6c5d9ac7725a98a4aa799b7c88a0e256a315153c1db25d91f41d82444c141d8e19f371226ca9c0a548dc49d3254e6095b076fc9c92a0e44498c1d8e24acd5d9411733323e88a5a49a64889325cc958256c95d344ae664cb05076c95b364a8931306a6adcdc9ba8f2715a5d95b53ccdbf2112d98a322445cb2499aed638892d5684f8de4895a44d77332c6489769960860cb49698331445190ad9bc85bf03) (br 100 (k 8 16 0x12523c9723e5ea4a51c551114e9ba2226c2449d4268656a224c4cf5369ea71155393f3751c0c4c85ea5cbb3389ba26971fcbb15a5b5465c8fe5d9b65a05ccc48d518a75292f2d25abd25abb3c84da0e9725a81a8c8c87f96a9c5191ebd2ee2a58c794885ccb5150ad9697a8892d81e4c888b92cb315a48d2f4a59692d2f62a28e07672062365aa14e8488912754ea11a4929434ad4f2d25a94a3290c0c4960eada2a41d174baf452a5a47a2abb84b7c29a8aa9d2b51825d1553a8d573d913147434783dccc9909d4ba62a745e2244c81a6689a5a1dc408f69b4652e4b5198a92d2849692e50a7662a714e4ba625d8974e912bd6f850d2733875615319693a970831c48723dbe8b9b44d9567312e4492d27662a3568485be84a2ea32966f89d52d3727a98a52a314e4e64c5f90a9c93ab60ed9) (br 140 (k 8 16 0x2951133cc145c4452f41d795759a8b97660c9c60a2e107b18f296a9cc193b6420f631e5b2a298250ca5cdca794e9bcc429d372e65685b3c5cb065adf1b228d8e1472f608d9334c78393710666d6c969832b6fc8429d415192d24d1f3664e4b58e133476091f29d76182d90a751cc1a1cb429d0648af4bb6fc54b1896a9ea3a19635d4cd0cf53a632d2662247c9b6083398296ab58d14e63d8c29c9b3cac69684ba2a98cb563a198347129a1a9f0b6fc0c8a8972ec8f22aa39784bd038a92e9599ea72edbe1771f26d2b2549760963146bdade6fd1e0f09) (br 150 (br 75 (k 7 14 0x5297a7753c651b2ad2768b8cf2ae868f14356a4a41922b8a6c929be38ec29dd06b0875444ca24b47a7936286a323d1148894d0ca191e94b650356976a71b25950b4a55a40cc1488418dca54a53e305030755451a2ba864fb7ca5cbd25a391155cc1495773709127c97a2ebb3285d9969e22292aec823057549467a5e55a0660d8c6cab3712078d568ad31d3713) (k 8 17 0x4bd2507328e6ea7922c123e53a969baec6f8b2ac9326c976ad0bb28ca509956b3d1e2b54e27ca731cef630fe5193a848a5ae50960909528d9486632b1136091e92a225189fb191f29d764452595852b3503264d956aac49cc792aaea19468894f5853d24a6fd1c1be6b23c776099e98cac608a751a23634696c6f9b2489823655a305764de568884ca12c10bb2b5828acbd11559945d95a9899e26e92b05319589588f19ec656976c1454cf559bc37e6e37d2595931235763a9227914124ecf518bb928a331e5e88826dbe489b263977151be56b3ca546a0c37d033f8ad5d92237d256149163828dbe81ae45da067915a9d07f515bed9988aba4b4707f295be5185cb7cf24e9595a59a84cac3693a81ab59ea1)) (k 8 17 0x8392b4bd176f92f28c975dc248faf295936a789b4ad438489b51d2b998ad4454e4ad472b60e09f60a5e83b1ca315760aeccd0c795a964b9770922695a8656947331464cd1fa3ac64191329d7715a092b20cad266425065688fd1e2b41afaac524c122ed92ed2e0c15693e972ecde11150d4d99b64df0d93052f03176a3ae22ee6315be8544cd9994e9f0cc8aa06694bc274c15687741d3e23ca75d8df53c53ccec64a54545533a389f2ed4728a5ed213e53c0cbb24e8a97d818a72adb25d9332769937d17608d93353a973290729c4b95b5722abb22a56cccb2a92dfa090337d0711e41d4e4da44669b275112a794e6faed2b3c8974952724b1524e8ab64bcabaa7c0c5e93e568ad90b7d0617656a4ec10a350d47536662ee4e8ab64ae92f51e9e51e67030ea4f92556b7d2b469250aa4e933a2b7cbb266d92666fc0d4337))))))
(br 111
(br 93
(br 137 (br 94 (k 5 7 0x454449b2224f30f13a5662a44a3448a426cb24a1) (br 99 (k 5 10 0x11514a498a74693141cb4a4a62a6ab64869695a5f0f097cb515485062954f2325a48db305) (br 79 (k 5 11 0x305151b49d24c8596a34609224e9270532442922a1) (k 8 19 0x1932d43c969832105b1bf36a5a829ba4666d5b509055054b48f1a64cfc969b28886d50cac325232965a608533055b3267f170d93681e4da6ccb53354491455421b5922a6b3cb464cfe0a614ad4ae1e2726e364b9264c921e27a9829ab660a5f9b58e7e24a4ccb4a1365113065648d5b25aa8a953f3062e310d9828b728e1e2dd152954229592142829935315a4494b650a64d9072f35502858ec23c9928ca72d8438ce9b29cad28db2364792744965a4893a8a9b54225a4cc14c928622451364e9266ca22112d9275155095a11a82a4cc916c82c445a47996922a120a878715095ad93693c30e97cfd2396922505598aa426090f22aa12b3053250259)))) (k 8 14 0x4f57311782a968799224cd52350f20a90a7a9f2e2a29928798c8296e90a066e9b052d1b2d4d99287d3c87a9e9ba9c17289b49879f94b6083d8da4fabc36b649693b11097a0d4abd6486d424c70f629983999aca09e45ea8d2f50861d3735936539cc536e653706830f653a8e324bd5b0da4ed34b9a673122e96942a53061f2b17a54d3f45cbd20a2feb715ea6dba2e839b8bd4bc5eadc9ea97174dc8f9595353c21e5a4bc8d3557b2b26f3f25611abd5245ba798d4e0bd53cad8f2323291841d9d23538539072d3251948e570b))
(br 129
(br 73 (k 7 14 0x11351c5bcdc5f15e8f15e6798e478ee0af7712f6512e678be8d27d4e14f4b8984fa9ca5c4f164652314e5693b0fbd9aca1a8e21ea7ad8adadcada9e6e29c674794b898256b6a723d3744f3614e9fc58a723ef65b15a5c53e4689f53ca7284c7a38b729c9f2361e9b09b4890525d2d4649b4f9ec56a529084fa9c8f26e5a29e470b) (br 81 (k 7 17 0xff134dc8f29c18d9256831a9e1ea38c751d6f2628a92e46a9f369b0425b327ed2972253f4c583a5a466b057a12c94d853a6e8e56dec23d6744c7707e67a9cd623c976b0b3a9d3712a36c4d924f9ec41923294839bace4d87f0d6c18fe99cdcee295236385096c7b0eeb38fe9999e831063f99e3b14d1326d6e5ac6326ea69eccdb1297c8c87b3d4f2b0de4babe50e9629c8f26c53cae5a14f53cae470b) (br 61 (k 6 12 0xa7b249f59c15d335b99e274851dd4e4f8a72dd8f2b14eaba3c82c4c998ae58d9b5392b58eb7370955bc4e8954b8fea7284b9294af6493e4243bb252d12a90c66569b) (br 57 (k 6 13 0x2264a95479424b59ac9896b5291291cacada4695c2c5b94a9794e6a8d220d3e3781b27c6fc189f0fea626f3351ca74acc62855f4b6169b) (k 8 16 0x2428999b653552f27c6798e4793e3312f5b98e4793f6b12f5b91a4794f2313e479375798e2dc8f2bcc733d239592c4ada761d5e1e4cf3354e4fc2c29d6e528b7979aa348834f8af294de3245091a64a7c579bf0612e81234c91aa97adeb716ec709e9f1838325828f373391e418ee53a7c96a1e3f09164a1e4badea629cc727ca12572d85a6ca995354509ad8969189f12c3f2ded629c9f95a1614e5bd4c270fc6f12d0b4d96c5b91e6395eb7a8e4cd4733c8f29c9f12e5651d2b2d84fc15190d24693ec909f64e344dcc7a5d1c6396e12e468ea40ded4f0f21e50d4e43e9e325839be2c8ca1e64cad362328352c9712ac948e166313e47831a26b5a169f4b8ae339234549f10c42cc697538a76789f29d8e142648ceaf25c3187ea711a6ab1d366b)))))
(br 77 (k 7 16 0x538911e49d365155f57313b413ba964a93ec912624e42a28a78ac642b497d1c28d3d3b93ec9a1ae62e48329d2595cb4828ad27c5655b05b88ad6254955c2a67920d6e5694e9312f54d6e5395ad92a240a849f151596a610ecf19cb7278c63053e5ad25283434bd8f2d8785651a92cb414b114965a489b2a19589d5252113a249424cb649122a9527d9313) (br 133 (k 7 13 0x11909f53a272d48c4ac5b1be32236460bd96a3291cac912b5422424e95f8ac1d2d06fb3a96a3a0f431073ba472b0eea744d9213f298d70720e770d6d1a3c99d0c4fc4ca393f2d4ba8c3348527d4e13f4357899a4ea3cac9715327d33abacf432ce4bc4c3ba9d4683) (br 73 (br 137 (k 7 19 0x6393eb3c3d230aba2f054dd2d48d21b8890a7cc7bfac629c5b94ec727c4b878a11e436a7e918be609ac3629cc7158b7294a30d6c71dd2c25a91a437115b7f58e978b0539ac3b87ac61b4bd56dec14f4b4f8a329e1ebd96c183052853e48af67b) (k 1 1 0x7b)) (k 7 12 0x27ea72f68ba7f3709f96aa22dcad29e1e90c4c50d1e8382f27e879ac879fc56a9e26a3d2c224ad26252921a6d2e2683ccc838c9246264f9ec4c53f2965a2632d284bd8782dcda5ecb4d96495126eaf0bda899e94c241dc8fb9b1f3f098af6a294c3c125aca427718cb0af6a21727718cbd6c85e98ea71326aae5139ecb6472b))))))
(br 93 (k 8 17 0x972ac8720a91a1f134ac195194ba621e49152a2aa711252a6c44d2b87909918a726d2b23e95a4e539692b8292d414ce23e95cb50f14f2338c94429034154e29e4a2f8d67b1254d8be2ce918f72f4ad4e4b53353d411415662a90c954d89925aba8c26506358994d92f115a6d06264cd2312111682c6c4c1e5329bab889a3e95cb489c144b62695c3d23929138b92340d2b84adc5384ca6ca5146a791853a6323a5915426822b69b29d2e12d41caca78c86cc4c8ca9e1e09b4c9e46d1b290a0649a460ad5028cde4ca4a8ba5c832365a11b4f4f54e29c994d84d9072d95866a4f2d50a3e1b32b24f1f8292b47e3311) (br 91 (k 7 13 0x43e262650981946cd10955a06af087c0cf2257655047b5592ec109b4ae1e0739587624c973594c958be9921e4fa5643c9f285054ca6d1789814e0a95841cad4326e1e91ccc8f84ca0e563ddac95a868992f5d4260625e9292f4cc4d0320aa08f65e5594a64a41ca1a5e14a0e7120c97c961241c8fd052f4ccad56c7) (br 99 (br 133 (k 6 11 0x4ad13518f64dcb4091a1a9c9b44c9f96a5c456f24ad07ae89b4ae831914240e564cd2740ec72323e89892cb4494cd90d051995895a0f335e446a9d1928e9099b414953eab) (br 129 (k 8 16 0x1e483297474ac96a846ac3d2315616ba18f2ab18cb9418be24e3e2ac87a0a8314e260abc4d8288aaca32e4a5245369928eb1a5644495b04d58284db052f3561e3064647c9b8c98435a86889562db4f59c7729e3ba469551932354a7c44a196231a650620b1120ad5899bc4da563da968c8ab4ac7b26c4b8f6a39792d5a455c65231324e92a49c14971324e90a4a8854d8b149c3c49936911569f608830d612897244c15199b2d1134f8b9366570530f1988a9c8a89b97aae2ad8225daa3064709) (k 8 15 0x41d435393691053ccf4554f439d8c128d5650d2f16f5054ba1a5ea34dc3c4867694a7e5e99a336124965a4252d20cb96c92d9e8aca524cc941c4ce24ca7bf923b5a8621f79425299287348e5ec112610fa19c4d61ae9a4252a43d594b50548e4a978cf4c5230d951e874d4bd06a30cd4fe964964eaf92596a331112651abe82a4648ccd848a75a52557d0993c1d572b05329e4a8893ba1aae29c96a8e82889879ad7b13ea38991be1e53cec3552f879b243d2390cad46355110899d89693a2b95a8d064849f455470a392a5e29532494932649f294a760c3d3610fa1a8d2b0429268fd052d90a2b2512d4f8894b5478a9b24cd2f1362f9129949442926a787a56c114b90c455713))) (k 7 11 0x146ab087a4eab958499464ac3e2685889c3e2ac10a1a228394f2b559253044ae1e90a5aa320b11898ad1d52b85b340af28e4b2b41d5709266538a724d19416224854550c53c4509579aa26653a26ad15646a0a91cac53c3d824cd090f6a724687992951573392e2fa66849b54703))))))
(br 86
(br 109
(br 94
(k 8 16 0x894642259255a32294af699772128a464d342c0c58a670f266154a5909195a529818b187a4494a665d8a76f95e1a49ba255650858ca49bc2c4dccda64cd292c61e184a74cc5094b2941c30a2592fd0ea1a90a9a89b14f4863264a9c6fa2e24d5e5d46269cdc90c4d2e226974a70a22c8ca1eaf15499a9ed3116189a62a9445fad93507aa28ab34d0a9aa269a43c87a6f75165615454d52ed314e44abe620df8cc84c92428bb4c2c6a5a5d4e649a72783b64948216612c53da48d28c99232a75614a7d55454d5b297bb86c976214bb364fd53a5ed23f4b28a21d68ad998cb4578a3116971168f1f4af13726b134b93743d5f331471725683a26df6c9532350b47c85c646992e55ca52641d1323d1f24a978d246aacaf4482350b6f9168ba4a95a3d1f1b244a53135d841cde8b9165252992a5d62c1)
(br 93
(br 83 (k 6 10 0x81a2688a4a2bc313666e970976ca4296a5e669bf1922647d4a44a622948946898a9b0347e82ab2c29699a929bf05) (br 143 (k 5 9 0x93284ab44c819ac96a0c4695641a1c4dda66ca8aa5a2e3065a8f0ce9791eaf) (br 137 (k 7 15 0x4b50534d0b2168bcdc2c64ecb50f21f3797887cbefe158fd4852d339accbb0e40d0f4ce5e159034b5213397ca0a1e96875908851d6ba43d2d92a2e8f04965b4f4ed2e99a8e23d4d9b92d4ce2ecf0f6bf8ab4787b2f906871a6829b245d42df) (k 8 18 0x24a26525ab899979469728292a2e5717c6ca2e672166f0be58d2d378cedf09945db249a1c5dccf9b8b1a5c8745d2508e69ac681a173710342e6e8bebd0642c6fa1e81a1737dd90343c9ba8f3b45cd6146b1921a9a96536073724a94c3d0b29717d18298d73713754cd3298d73b26f0342f2e2aeb1a8b3b0d39bd2d0b26e8bb7ca7c0c8ba530fbf885d1d7755c8710334d4b58ca6e1d5743e9e5153541532a0a4a54d636fcdee62eec9a62b4cb44b66f03296a9c3ece142a992f3708354e6f0f26ed321ea2b648ca2edf0d3274af9ba8e4b90f211119bc0eb68f10f4192d284a36f8934386f57860a9698cb49ba8e6fc846c95e96c3d1f2b))))
(br 102
(br 131 (k 7 15 0x92a8c8b0b193a83414c953953414a145845d0c9755845a9cab31864a0aa74954727045a4a9793b4c4ba324589718c3254ea393b64698cf29d0b23250b664edf0ab364a1ba85194ec9b198245949285a6fd) (br 96 (k 7 13 0x9d2768bb3c37caf51c6fa5a8f678556f220a335b233699484991252ddc59214b199cdd0b15627d922667769893a4c87678d3157034795f1f11f6493337d572b12e22652a3a3e22c8f58a1625d9e498932c55713) (br 103 (k 8 16 0xaf0da51c9c89c3ca4ccd29053a8ec64dda64b51347d29818b5a9c9923257cad1f45d25939411414ba0682956a74ad1f0bba6e1dcb52e299a71317e6743099a5b259b8d313c831cc872be3e4b4d940d1f5712648443cc9a4ac26c8a118653654648a21caf29c479564389d4ca329490a4525238ab28c88f2559233a08af29c834ac81a2e8f26687a0690c4c085b4996ca92ca4d223d4f44d2b2b84bc4e16df14628c8f648a38792e50d1343cce15651cdc90a3c4b91e81c4da634c2249764a9d5efd26e89a9e958229b242d14954957d417122262ba5c830a1a5e6681a9c50a4c8fbb8a2ac238942c95e4b4ae6829279bd24a49655914f4d6d329145649562ae5ad9b293734ca14661711) (br 82 (k 6 13 0x1924c9129ea9c539271f14eb142d190c2458c95395622ec9194934650f2855e23da75b11229d922acd394a339306114657a265225f030851d8ab2d2bcfd5392f8fda45090b5851f6491fb493385) (br 75 (k 8 17 0x50e6685907372863f54399a9ea712d3666669aae7ea4287c4c53a3c2acd32bc3da866f9ac5f9b94537d213f54e1b3331a72143e2634d0f47d6c50d7344c7ea875baa93343d1949eea4a64a82ef42ac7328c8317e6e4cc6fa427ed6d4e29e2647ebc0c99990649a0a8caa75b53933a18aaccc92c8485a7b2d4150f89e8419d9f1fa93b724cd3bb5d6d4ea7ae647905216ccb12589b32d43e279312d5392d58a164b5216ce1427b2d44d4e20ca1a748f24313226a7949272872d26f0f44db20eebfa743b17cd9286bfab6a712951622abcde6769) (k 7 19 0x13a49da6399169f2bc29623a2d9282a9c1be8313c16285a0e6e8f8774de26d3077418d69d19c89a2d3e09394a3ed34790e1bd1f4ac69a3d5e34c83518129aaa427eda4aaa2a4a4ab246f4154e5a492b24929faa143d05c286993a458ce9f23c9591eaf19282a9eee89))))))
(br 96
(br 131 (k 4 7 0xa792945a4b21242d9242949b2df1a6649b2fd) (br 143 (k 6 13 0x24a9ba428bb4c4dd6f52da7332bc1a63291a649575729b214b68251e9e1dc558be874de67030d333caf99a4b27) (br 137 (k 7 12 0x12e49ccc61d6745d9f5b156414ab49a2434912255925ca744490f67d1c4d93e5590a9a89f26aab4851221cc923cab678ab49ca44ce924b50f48652b10df4d65a6488b23da64d556d91929b86ca5c8b27da70b) (k 8 18 0x9d2146fa2e99b654710a9aca44cd2545d2eb124299a1e579532bdbecf096b7d176c834d26a3d2d039492137d0345d9e85890a8a7eace92cdd3b4bc499b24e9630f45eb68f266588df49c279499ea38fd1b2d3216df25a28245aad6b25e530347d0c348721bd192ae52a3842947291c4952e53a22eaea5aa2b4c7326e3f52e39ccca32bc5f52d4952999b7c4dc4a4ec8424cd3adacf0f679032aa479a41952534ca5195889988ea390f5b0de54dbe43d7599cdcada6f45267350ab235be3e9168508b3265288a32956c925484929732d4645caf26c9628d85a6c36666a595e365294cca35bd4b87887ccc449932545e4e364cf11e96aac42d928cabdbf2b))))
(br 72 (k 0 0 0x0) (br 92 (k 7 13 0x53b7ccf09b6991aaf10681a1e20ad340e429d214698d34852743d0308f24da633a4281a1e9d09b24c8d69a0687abd9e14edf28d4b2d15e28caf9393133e062bc8f22da62428b28d5619e9d34d2f2be1e4d65ad9) (br 88 (k 5 9 0x4cd2728c8d0754d46596a32d90a37ec3d0313a4d90624b1311c8326d2e41d46d3) (br 105 (k 7 18 0x94a153522e3652da1a6c92a2f1f12a27688a0657b3c88a0657c2d1f0ea82a764210645d314aa768a088c4d9e6d47c4be9244d491553798a765a24294a5a558690c51e33945294da51a228183aa6d5ecf04b9469b44d9f331134dd074b9165193e57c2c328cf41ceaa2a75fa27425c4f3a8ca4a8aa368c251d3c44c954b93e8fa2c4dc954da3e12a9789ccc57c5db2c9) (br 100 (br 108 (k 8 17 0x19cab1ccaf28c5f146cf41c23469274a14b89d22caf44861144692259e1176b18e621ec19c5f448f63ba8c7322c989163dabcaa26450a34690d29d0282a9848f91e892849d1283dabc44a5c4ca7624a746b452264185f44d0726e4193389a9f2d29e44c876f9069d4d820d2f2d58d4b43d1e087a074f4bc4c834589693adf4cd1722d462668bcdc71579d429c8f1ce62558a7578da23caf67a0e6512e338e643eea368aa1434b90f031ccdf43d1659d3b22d0f27aaa9a53a95) (k 8 14 0x20d468895ecf19f13036dd44dd2b67a5253cb489a2dbe29c8f26d734ad1f57c841dca140c53a924dd4944e632d6fa4214e95a3f2726253cb52157a74206cf90856d479b92a47a2694b7caf4ec3c125154d32d19d03678928aa88a06cf5191222699cb41a5036791283a8d4e206a7224a128d1612f654f44b9d5694a425d4ea51b425d4e3691e890e62669728d4e286494a536cf5793333c991a45959e288da83994acb2aaa84ba6c4ba9eb6b4897288da48559654a4af37567a0e750a720d694b8da4b59e45d2b44d153afd)) (k 6 9 0x36cb450a74969428cb646c8d650a0b2726e95a3282a3f211054654f0315d5852795c3c29d7328eb1cdd259684ba6e1efd))))))))))
(br 111
(br 93 (k 8 15 0x34c2be429793d13da9a2e839193d4a52fa59211ad0528db745e673710208e3396f3716e43dcc69d6e6685a6c4b51a91a3255906484919573d4bca36c846a46d93057a48d19578519b254902cf2f5432b11a4148d11aa96798245d674dc672dda63f446912c15e8a904c9b455266a996a7e8793acf2f444bf54225a90a1e8324645a344c5293a8b254d2f9a90aaa916a16cc4c4257a22c8908344d169fa563184e1a9128d6c93355a0a1b2ab44d82a7) (br 105 (k 8 17 0x28489adc9f2acb7b0652c7f41c8313a8f56c41adcaf3586b15c5b97a469dc8f1fd0745907275560eac92e5372915b1dc8f41c83aac8b9493693077204af2dc9f4eab656c7729694c1d7b49956324a11d4ab24caf2e5373322e23ca3a1a4625e0610f4aa43652cb794f52920a4dd4f90a7b330648cd6b5ecc13b84e2d72d4b88d42943134d91949d0f48c50c4d0326655da761d679fa6e87a269bad81a48d9f89f434cc9b40d56cf1234ba96bbace338af28411294986425490a4a5fabd15ecf17a7e90a5493ab912a90b042be4294a32cd8385f0fe4b93a2f9075725a9993f48533ab9dc55e7f8719c3a8de4694a67ddc3bd9e270b) (br 133 (k 8 19 0x26ca319eb990314e899469319e651be4633d2d41c9728c931be3233ca324d422472b49c971164a93ea741d56cd0acc8d192859ad52329195613695aad2d6c92324233db319235aab912d5494248a3241d2b25a4ba8c9f256ab6caf453a568ca462144a6968ca5b75514a54945d08bb2aeaa294a92c8495cbccd55b045793e4aa565382a4671ccea329ac549825d0a13a9b260c4c899832529460a55363351314a1ac2d174955e8cd2549f81a9c418cd1ad4e4d92795abd160bf311b48929e9714eaba4ecf232a0c1c94a8693a0f2320e91ed44c5234fd2996a828ce54369124b99e91a0f851279192e29d498399f55091a9d6755e865269e95d146693349db28197a9526291c942247f3b95e5ea954625c9b49c93cac256069697aa741d56c9) (br 137 (k 7 14 0x1b26793a33c9d3649ba2f334a656a30a7274cf0cf9b90e3250f2354f2b51e2d7b56c4ccd92e4d51b23667ebd51d2c8193a94853b24b71b5b2575210c9235354ae7ed92841b2772a59220c975ba572d679aa33cd94148d27d829b099a529f28c4ba9c5b94f7b668d95e99e29ccf609369317a24296942c92e4bd3065229ca111a37942930973556e60a6c6494248d6946a8db28b) (br 129 (k 8 19 0x27ca322c27e52999472b2ac1ad06132a51649526f2327d56a704dca4871dc974993a25248a425245922666ab1569753b04828a755adc5393a46ae4266ab53af491a5641498a667523284a74525168917b2ad4ba3afe91acf8d2678323291de4a7a8699dbc9ba969592b99d954e4ceb614e651fcb29319791a7522421ccd53a9652c93541dc874188d20d4e29d2e5b88b49853b24d52f4b92125ca5d4619d431434392a66a9c989123353e46a468313e6099a8f559315349708748556c111ab92dcd54db642dc8f55895cdb16bd8ee2ce2c90246aad4ead89529cb706312d235790a3f93a8308353a8e56cf) (br 77 (k 3 3 0x3245bb64a1) (k 7 19 0xc9334bd14fa5841a9d074582548553a2e9ba346f2865620c976a99a20d72d927417ad92251b290af4b656cf060caca1336529e850cac8514eb73053a2352f06b27c8d938fead8b933506304ce2e4cd3068e5b8832654f2b6c84f4fd412ca469426c92b2b67aac6a99e3054123556930ada9d070a136451af495b293e468a1a0cad5733)))))))
(br 93
(br 83
(k 0 0 0x0)
(br 103 (br 84 (k 5 10 0x284829422064c9ec733590f1f20a509a7131aaa2a4a4292144da6829428f21e699429b) (br 49 (k 6 11 0x36a9e09e46ccd3769a16830cd3650941cac444af366568f953699ac518d5408d995a169b1aa5ba12106d5534fd5fcb98f8d703) (br 129 (k 6 11 0x6b2e451c9721e9e1b6b651c765ca3c2dc872526d8fa0c235aa5b883a6a232b0a3dfd1f17e664ca9e3f68313) (k 8 17 0x36a0c6b29e69a3c43a6c50c4c4250f9b9094da3e20c9b6993747e661fa66cb4d926e179373389c5c6692d274c1879b2356132b10f34cd942536484d94251e34d212ce9bc3cd989cfc8590a5095e1415c91285444af21ea1142d9264da27142234d584a322353d5c9320a18b8fad91a687921274d94b956b946455a64da31126579421365591e4cb6434e826aa4ca113635abcda3b0ce424b9428d3466224254222e834ac9b5783b20b1710e829469b0765f1366b0a14dd3c2e50a50a3c94972889b250c4c8c896c954113a2f1f1b32b36914146b3ced3626e461626d0a13666e2fa6e6606c8e66d4193733213232673b8f90943cd99582f9369320b11284889aad98993c484853053f6999a45c7d285b21a6a0a0b134ac4726e664cd2b938509b3138792d2bc4991ed348d4143dfa11a854446995660a4caf2850259)))) (br 137 (k 7 17 0x10520cb3a064099c99cdc9fa662046b3d8a520d3fc9c5c4fe6692a2e8197a3646b458463648540cbd1795253d41495171d90322d0647d410f65590733494beb70ce55d938b9bc2154f505255b8a13652140cce9ba3c24a6d4442f9361187f3328516279253062e1b4a19f92f30511575176c8a08e250a164ea2c4f0e24ea6f177e911366421734127aadd3e064844da6f332673f27f874950345d7a97) (br 77 (k 6 15 0xc12946d24c8f266571552b8572c467498934ce1f3723e9bc5c1d4a5236925ca4a2f4de15c6fad95b81ae601b0ce669da2d8f54d1740c4b8f8b115c6f3697140e6e970da2f52eaf) (br 143 (k 8 19 0x1ac414cd318f62183eafe6d061494c6bd22c2b35a5c2f42b0f6834bace8b93c8b92e458930f649a5d066707b4b906939bc418670c6839b8834b933aba4e1ae2eaf22ead91692a6e42422a5e58a2c318e67d45d06b725e5587e1269741883578835b88c20d6e16f691534d48cc13389e37883578bc2f47e4985d414cd2c56e3d84586eb73589e2ee2de9ab4a0cce378fe40d5e471179994da4902ad9162be069284cd279d8f6b713c671bc36a167f1165ea16588f6974194c49a065053311e6e13c8498c35a5e85a2c298cebf89e3597320e5e82c0d2e5053310254c245309d035b97cab96e1aaa69533714956e5e6a97c83849454b50922e822a75b5350b48e4a8f) (k 6 10 0x4946f24c5e91a972b64191684a4ab7093172339ec928fab73686c974579264f16e6b2c57a425172dd021acb7548cd243412b666a529e953092429499a85c951f37))))))
(br 91
(br 105 (br 69 (k 7 16 0x3b93356c6b1fe52215035881b15c7f25c3692e6b20db3131020d693215114e893215621ac3b2e4836ca530707f9483fd3c909931341d096ca3c5e9b28185ca27696145cc8ca55355b49cd612f4b56c8e44c99a0693d6c89c8d4d3b867eb611a86b791c3892a6b839414b52549d09364818327f4783f5123f9b35b085448ff690ff4d1123a8fe90a9aa5336a98c640c1d071f) (br 85 (k 6 9 0x18d3f1dc1dd3a0ef3353e3e2748999a8fa66fd679f444a421fd2249a5325095448d69ea66679294f526215b309) (br 157 (k 7 13 0x19e33d2356c5320cf71f1b28fd0c67962ada528f929a19dc8f84f94e661187b27c5e1590623e7d3b854b3d1f4a64a4cd1f8bc4c8f91f92a52364cf84a3c4792589ade152cfad884a3d212c51744db219f0944e523b) (br 173 (k 7 17 0x1dc48d0cd50ac0853d92e3f9270713e09e7b5492e29c4c83998b133489a6e419aeba5a56f575573f53f43e9e1fa87a878f21f7b59c9f40c3610a9d364b147c5647d410c6bd93f33a59f46794f5e5b23b085484a9679622a4fd8fa5325) (k 8 18 0x4cd2906b62ea617a46a18a63ba071f042a2e9d999626c87740e3e94c4c3ea12d1b161f4ee1da46a1c1c8f8cf364a184a4a8f0a92271749509678cf42706bc842b3c431ad3a19e91c1ede2ba6b45c23cd7096c8428d60dcdc586d25ec9f1deee98a9b1310a6c8d61acee3f84636466218c64183707999174949ba0f09948c1a673726635c4c414b19986b91c1c5650d3340c359694c666a6c4c1de66a192a5ec1c976b0feb7926a09625063e22648e3e8398c8fa0f7b20e8fd4c8f85389a7e6620e91ccd2920ed92669bd143b2664b4fc44e469ba7f2d49e2e20eb11623255583b641ad063252a0d6a1c1cbcc8e925366e1266b52537159070c6aad34971f06b2563e8f0b1aaca6134b))))) (k 5 9 0x484fd0a73dc3c41c0c41cad231ac1ec94d0499a5681d959a4b83d9dc6d595b2ab1b24b95e9b))
(br 87
(k 8 17 0xd90d943d3635a563f4d985a8c9320a4692e2674347ca1a227e902a74250611a4192aa751c0c4852f14e3e26f172e5258391e4244eccc4266e8bb648b94145cd63dc7c99a2e2668ba7ebd334d64cccd1d9335048f0712984a3e9643c3da7a6c99240d2367c2483a3e6f17b63d534fcd64dc5350cef3303f9ae3e6790f94c9467a3e36435b3e12928ac4999e6c9293654b8391e3bad9273650945c84929929264ea2e425b33719e9183bc854b4bd052e4f71f24a8f9d89327449507309454b4a98b92128e121ed174cc3f28d431a35ee66ada87073789745ca6cf1fa2053a548776c93ec9037a5d076c926bd4d82f63b93f1f90a5b2524b5d141839bc1849f41830c1d3f35842984ee4fcdf3385b4c8b)
(br 105
(br 103
(br 77 (k 7 16 0x1132526ca3e50ac46c90ab91139ba2f0f145227214b64a15790c969e14341d625de268298482a16663f5454b50f8b81c4c2b13246b4f61212e39983132c5053e8b7aba9d1826d3362e51f25b4e89aee4262e48f6e97379dc32a0a41582428855ca043493f07f1ce0e51c84ab9470f3083b9b28fa5c4741cde13c9fa5ca63f54543e2e950de22721929210bc3a9024ab26668b8379dd3345e1e848faa9) (br 73 (k 6 12 0x35c7c8f07b50e6eb384e9deae938419ed2e83d6c4b13d848954850650e3e08f3749c6747cec0ce771ae3e49c670cd1e3060e3051aab) (br 81 (k 5 10 0x1371379f8c654876970be35c5c9daf619d2755a168f0768b8963592a85a0c4ce160ed5707) (br 85 (k 7 14 0x92a66bbace1f46112e408c24eb353d48443d2192a9e99a566e77141a1a168490350e3e6b103a09219289eb35053ea128f27e8191f5ad4f4ceee33903c38a1d0487a4325206879f6ce9bc4c90a8aa1a6684a4f07) (br 71 (k 7 11 0x226819bc66af27d424a092155e4a3e9571f60649503939034f6135b2824b529928fa84dac26e3b20d9a20d3747e420f66f49d254a9874de262f63b1024ad4c3614c830cd1315cec41e8248513928fb0b) (br 65 (k 6 13 0x9e8f9ed1340c3baa681a2e30a54630f63186c2b22e9b917898ec1dc953da275b109368fa4a9ac8f8fb0b) (br 137 (k 7 19 0x2f77745e666c9dc3bad2aebf43ba4b210eecba9eb7cfca7ad703111494ee1dd1f7ea4281a7e0be6c99a429fe2c3ba6690a069f8774fd034dc2f3b07e9ee2e9f8a62b08c819031a88ba6e819ec4b2787740e0a3b12161e7e5fd771d8575b13353490c94ee64e7e0d59319c770b1434dd0b96a7e496425ae066b) (k 6 13 0x859ec515339d856ad977858d6316b9b76b1aaf3b26614e7615ae76b56c4b545b8c2ca9a166b9b9dc99ab68fa7743))))))))
(br 79
(k 8 17 0x26c8f8ee479372142c8f91e4d95685a5447a8c449527ec4c2b93a49c7b49a1624b211252fc1485a563e47c2563f053b84e97a3bccc4e9165713a45dbc2bd6c4ce969d95645c7c47cee7f42e261dc1652a82a4c4ab6536c12b698a7e89a3e4d852a527e95b2aeaa3bc7c0d2611ccfe3d86140c6f3b9169b2668592194c4d82b10ee2427ec7c8fd6c3f62641ccc7ecf51228d132561612a85946770958fa16694e8a308384a668ba55b2c912613b299d956859492ac5fc954de96ad9565f1830b2963e089299a4a12164595c60ad26712e2bddc33d9c2ad0b99cdc9d894a7a533dc5c214ae8ba062f10f486529e9214ce163b09d2c4f6276b68f89d55a1677899332529993a56ca525d267b12c8b13325c7d0b4189d22d1f2ad1ecd)
(br 71
(k 8 17 0x8b2425eaacc933492a12a311222d094a4969fa92a4e84a241ecfe61558449564192b091bc90a5a93c948b358ea24a89af4c92e5371f0ab66d3b26e3f3d0774dd07242a5a8a96c7e82aea4a52c8fcec66aac4aa424a59b5b26e123e941575251f5724947d5e9415747d424bd9ea4c668fa1dca11a592137212832d49c66a4e3e9d121a592e81a4e429524e9fa116ab28c892743ea4d8214a4a9b5752235d5147e8fa9d304a924aaea6f2d49d921562b8fe8b07590927255ec2c89a8683885a9642a066f0dec112e27952c90773794e9e2ac7524c8d116c9308499822a5934f3e88b0fac9ae86916442a244d65e909464ab0428cea164694ab2612d9)
(br 59 (br 75 (k 8 17 0x3353b2253d0899bc4aa6e660383d8969dccc9b218fec913799a4c899725e860d2422e0e44a9e4dde44d5455060e56e6e4dc24b999ac42c666ad88d334254d227ac4d63a8ab26cfe2c4b94e899a4a8bcdc83498899366b27493cd89d33483a2641ac47f08358a2690af493c683a92a9d1fc7b23593290d650d075585ca0eab2f5534586aae50506182a52c11aacd498c926c7b3a81ee6619aa634af2a0a2ec9276cd27666aad3a24485121aab02949fa82a26c12b65595b9db343565ab9588ab1ad934ec533fc7c22d564996b2268b116468de9b2ad7a42442a2d1710ab95881bc8b4d9498fa6eb128ca292b212663ea2f13608519d445a5592d927e93867216664b5334fe265152740d2d5063e3266f0b) (k 6 10 0x1ac8b07e21546338898f93383aac859163390642d461566113c7383a4c999334a4c9928611cc858b82f9847321430aba3990ac1326123e9169b)) (br 55 (k 8 13 0x8314c4fd33838ce324bd8ba069b13641a4c17a8b26e0e35a26ab0ab8190362d168b93f45c45a2e5f40e2608b40e3e5fa194f5fc5f13d051d93f22d1740c2988b18d03978f71f3590b066d6f0a61533c5a86b5a2d170bd3189e8b85e9265f335160b8e245d7347d2a6b1b294a86858d942f0a338ee0e45c6d40c2551a116950ed135e88d5c992d903b4fd036c9d456d1f40ef25c95b47c6d22d03908e2b10f655a753697) (br 51 (k 8 15 0x1ad1308b2f8d7070bd254c2ae90a819b29b10744e16185b2106a11a59aa31064d8c5c1d1693162449261268b162b9aad0b2123e91692a4e8b9ac530c6498f69da16838f83593c2711d1740c532a463216839b86b0d77b05f9987b22cd76b050cccaa8f652c7d634b05d1ad163da4c458c6ab0bd2a4c22a4fa3186b20d170b838224be418d68b13c631b299c5d038985ea062c4571ad17552668fe34c90fa45a2622c57589d53697) (br 75 (br 77 (k 6 13 0xae25956bd1b415cd5aab1a558f622d8d5c89522c611f592d905e8db091f48b6c9d44a43f907331065345d095ea061ac7112d1636845af4b9c6ac410635a2c95649569d) (br 131 (k 8 16 0x2662fa2d6b1ecab0be9f8fb0b0b12f4cd17a669757b458f62fe8b63d7b4fd575b07117d163d88b55d0c12ccd17d09319563d87b9fa2f7303098d3f85ab63d9561717a5c827493c297d6b127af5ed1622d3f5588c9488b5ed5b1edb266ccd97e163b05724c56c6e366d7532a64998e122f4c94262e0ca4690abd324c222e1da4abd2a4fa17a5f0b58265f2557a6698c93459ac2f41f8f76b17b0b21230a54b5aa6a61856b52d09318649625cd2c7b8b8bd2c4b92951683) (k 8 18 0x6c9629485892e6649cdd4f1266c9ed3b0c681d6c8b2a681c2c3194d4184b6150316252a0d162068b0da3f93c63558bba0e162c4f645cc289e8b40c858f68329917096a19565319745a6ea98962b685a4acba6ebd3186340d572f12a92972589827b35c7c29853253253184ee9ea0c7c96c2d5b0d98fa9f33053319ad161ac35ad29bcce2e42d334de7e22e064fc4a64a632a5030b83a962318ae8f9ac2b56d3b11a35a2c1fb1f29a7e81aac4626645a4a8be85bb1b24f4147618c369fa6c90b56ed68b0d7174fc45c8422c6345ed69bccc5ec0cbe36e669d4b12951740d0713))) (k 6 12 0x7d45c830be9b906571164ce96859070723e4945e9f66e1382e4f71f8b8811b23e8c242b1abd2e4c983a6c17c8b56c7b26645c2e0e418c6aaaadc1c7b4da4c494bd19b33205092961daba66a2e0eab))))))))
(br 129 (k 8 16 0x8d0f63591b052769707b538d64ae0a50b3447c634ba56b9093d0d574444329d9a22653b34e63f92e223131fa40a9d3aa692b29c4e91e53b3453c14b1282a78670ec9761e661264799c591cc8153c4d82ab09d7e8fec3aee0fd33b3ec3b351eab8cd938254a566a646f424ee438a18fe889faaba4e43b35261cc815384ca12ab21c8f29db242cd94ba0c47a568990e538954ad1329d8228243c4d3306f3d94385a5641a9d0964962a3) (k 8 15 0x13a4ac9d093644b64aa1c3c87a12839b2a327a21e6491a40ced4e254d94186c9fb294f5338390943e56334c128c97364772548fa569f92e304d93b92ab11825199a4ad04304ee4aa355636460962a34dc8c88a4a4ac9ea433f1219fa86ab13b28e5a41ab69584452b3b8fe51cb557336682aca396cfc4b6869b935889ab336c84ba6d3728c8348c0ee752952e1a4d951b241fe661829f93a774b946ab0ab99947637e8669b27b4ed2b30414f253f59a4ba9a4cca7608a7305b2ab0fe365562b90e5393a4ba0c50db2548971fd829b0ab4ad9a3f56260a8e1f130cd9992e93853b354612ecd30464a461a65a88a8dfa09789a5651a0f332647d6c813a564a9b2a34189728c2aec97e942a912128d2b1ce664cb65370b))))))))
(br 92
(br 105
(br 100
(k 8 16 0x4a4a5105578d29d975034444aa0a30a3ec454a928bd5d4c21f4a68bab7444a34ec842f5be9990737d031be8d2f45e96e99a0e46dd492184565274dd3a3fa8d0706f5e942df1beb7a6844af46d1d48d38895284750ea8faf4a51245e9864b1511a069519be491be5d262a1a6f114e84bd466fa74c2093754442dcdf4ec547d05d1c5be44e22a536cb44dd1f53d3a274a14697a4cc94b332d625790df45e53695c45e9434d1433d5746fa668babb110c2486cb495288b53d6d5745eb0a4ec8481de45350f48d4b4de529eda5171be37d7a8bd662a1ab908f28923455284a51f64afd)
(br 135
(br 137 (k 7 16 0xb72eca32ac6c8ce8f04e94d765b98e51dcc5185b9069d234bb23ca52c4ab28d13850364d6895b8a39b98f972b6b78fe4ea666c835add62106875dd3c14d55e82bb9629d09d459bea909d3dab69da856e19e6cadd564788aa526b4cc999ed9b26694cecab519dcaba5e479fa21d971dcc755e4a15d571c444962671dc7f28c8f45833bf4a337899a1c3f99e7719dbe9b) (k 8 15 0x1b267a676b0b72bc938a9b267cec8cd6c999be50494c946dccd1737cee2ecab266b7a79414a4df45e321bf5b24c4b4ecdb2ecaf238db2eca32aca62eca32acbe2ed1936c56d6e49946266b7b59566d9dcd73725a829520ce8b5053345c91ae6a9a672514192a2f371264e9b299a0b4360a5e4953345c8ba6737206a98a1a1eb2ba98f4f7e89dcdd6726743519374cd5b08767a674306756c7721e2b036fa6c4966ea78a09be5456b4c54192cdc96a069dd3e2a48d274bd734ed034de5253d376c8358aedf926adb2e4ee4e5bc56868f))
(br 93
(br 143 (k 7 13 0x187304d55344465e3dccc3691660d044dc9418dfa609aa26cdb998d5a089b92d5cab8fd534c112e4191f2fa7854d2e8b355334d8c1a0ddc6a9fa1fa90d3c9b92d9c99a4b371065791e9ea33270fd2151149506cb9573069e8c9334553717) (k 8 15 0x9720649902559b6870a52bc7ea849d5c4da1f511818876d87d5c4db40c81478494853e9be8f54cdc4fd7b40eaebb85f23d030de47a052e1b2aba06875dc214c123d1630a4a37a5e9e157adcfd532b6a940ee61031be5e9dd3ece495578b8309be8bdc5032a66e9b2fe1f897979be2748b2c4a928497418419b6871fc8b1fab12ac9d17889274972aca126e558bd1e45c8f14a559424e91efd142df11e58b567a1fc33b3c6b1bc224fe679ec8b1fa459aab10de45a744ea3c3391637aacb991253d73429b250a0628502972993337c1d98f27a7e6d2af170d94450e3f88719dbe47a2c45c0c1850e6792f6faa53713))
(br 65
(br 184 (k 7 15 0xcf112678f44929499d74552429d214428a34453b2d1334b5aa5ba22d92166153d59eb64f442a6d8553d9e50e9afd2a2354934448f1f4a32f449a949d908a34bd0a4dc83a233349d036c8cf2956723c99cdd1f968d29e452a85694b5fb63) (br 191 (k 7 15 0x33c4ed4b56d1f6a94b8894b83a5c88a0e7eb1c42d0e4ed2ea315b92abaa0abcaea9e4b68292a3c2bd9e99a16df2b68587ec555b1269716e889aacf25a8aa9452ab62f9e8cf2067b25cee36d1f59d5b1595052aada074325f374493345d411b685dcd6756c8fdd9514853737d175070a6851536577625795356926a96a5f595069e1b34347e3355) (br 198 (k 6 10 0x12767ab699d0c4554663c4c8ba4b1f24a5752597a825ae67071b290a4e8f905224fd356d24cd0b47c89366b612a3ebf4d94847ea759e0fe81a14486229d5285b9be85286a0a43253f62b55) (br 205 (k 6 11 0x4f54f67926ada674311ead927859b6a5c1c9990792a2f1f11f1325e42c9db3e26479034bd33a18c3a4e8ca06cf295691fabaa4a6dc563e3f499da5834d6b755) (br 212 (k 7 11 0x42cbada447dfa93a5a909114eb3c909217ed342154d518db42dbe2556e2147d2364a495374cd217ec544cd0a4453aa514f24f1720f4137e9653d0712e6791f37b58a588b59e5f0744d1f858a1a8cc724db645c92a2ea0cdc99c7e7763) (br 219 (k 7 14 0x28635daca79278ba8245d2c4bd4b83a268fc2ca198e41d26db1255066e4ce3f3b25e2de99a966da174f21667d9c999de262174f478d92668bcf48a9be45d9ea6d3c6fa2f859b8934ce864cd2752d0b36e3f55) (br 226 (k 7 12 0x1339ecdd4347c9ba3e7728625e6e8fa244966e5451122f29a1e14678c7ada9a45e2b4f22a90c64ad916506165051737e96485b70725e6394699893a8cc729ea0cce2a5dc42b3c6116ea1a4b1596893354612764253caccf5796155b5344a9ab21445497e8adccdb355) (k 8 16 0x125478ee3fa06274a167a4c8b1fa88a0ec71339ba0ea320e8cabc3f93b42d5e458b4a9443a4e8bc5507519251bd171f5262670728d8e7508133c8720eb14b871214d53f52623e8ccec6b62d4b41c3f60f0b579152249741d463d1418a8971b3159e9371474f298cf25cee2830b24e6fd2d6b36e0e590cf4dc774b902829b20db6fa66a0a2f3723c94a425075a8ba6b132ae97aee93a2f4347e7a1b65de2e42ccfb393b3bc4d2723c8bc7c93a5e81d0ee644d2750c90943679438aa16df2429ba867d287175070a25a81a6690b3c90ddc3f6a2c09b2bcafb155344ce436912f96a43591255362a6c92f50e5a90ca48ad069e25a8a9b34347e3355))))))))
(k 7 11 0x15d147750f4491544a4b142d1f42cb45b9b1575be11e8fec65e116b74bcdf33eea4b527486229d1336a88b5b88997a22d91132165e5d4855b87f4cdb112425537756f8478a1d65515050b732a247c9b53cf2249ac555764b15)))))
(br 109
(br 96 (k 8 15 0x12b28c8f12651a6c1ec92a4ccf878499768ac3d4a21ea52bd0a21ea53e9e44b52743cbb4e89b3c899b650343d2a52c144c6066c8819269f555638c847a3ea7d1d639688a90b2d4149637c6fccd27958851269b53c37d25265363f916498c726c934fc4c49cac4995e8f8783f90e96a0a42c4d1f10a49a2681a3d768d17687893976531129913683b7c8b468d949455369153e8cf47c46a1e934aca0a5e592ed4aab) (br 108 (k 7 17 0x12d43c4dc8d49d4b485038c85448b46a6c8f2ec8a92a9f87915174579162ea548a9128555895c65371169543cc72bd7a087235364591e4fc3d3a2ea8a8ba8d2f65adf414988418eabd2ae2aa31129899e4f42ec89999334ee434d26690a065db3e0a263278ca5b110a3c5453c9e3213e53ad72722e0b07) (br 138 (k 7 15 0x4c95e43d122ae7a8c90a52aecbd09b64a1e8cb1c2bd92324bd2ee6e26f031935315733538bb2f4274a596a065eb2626df0af14e57af48ca15be0af29c9b64b7d3a099968e23d95ec963d0c3248cb1e8640cbb4784a97a57b24c74d837c89534994e8991c4eac953a8c43cc92f5be518c92670f63889a94af225855dc94465375e95642851b258f07) (k 8 17 0x9da23272bcbb415031135246940dbf0f14a9288528d1141e0a8c925878a54c5118188ca9d0b24a494f242a343c916a56fc846fa4e83a426386792b5db7e1f51037d925da1f754e9328891a9289d4960a09927d3a20d33133a7a7b2f5d8a75eb7c44d2b6fb1c5da1655a5ea309baedbe63a3f570a714967435265929d6fd0c0538994e18656bb6fc954a24ec72bc8f0ea5d9923ca1e55843c672ec25a8a14545815756926559429d44d2ca529b53d4682ea14492565d8855d4ea8d14a3ab2495aaf0f4eb7c81aaa9a90a82c459f2d))))
(br 111
(br 93 (k 8 16 0x5598d170a5a365a50a1e45d3d0c13251b2128e6eada6c52cab43e9e2066ea712d5a59260812db2aa72199a147512d90ab297c951a325317e85394641cb5112854a30451907191b30f6acac1462f22463c654e45c31a2e8329e6e2bca5a7b2d0a31e5aad995c8c50846cb4ab14a4e9fac9465239589b29e9f0b1b2a489fa464ce2a1ac9b20d8e1523d1fc5367925455823551522aa71aaa96ca365a18e609ab2d55c54936d98784e9533745c26d1a2e72d43d23528cf4eb1c4551ad9508368fa4e9faa106d1848196a92909fa5b14a9093a7ec459313) (br 85 (k 7 15 0x11a88c0e424852b2b11a21f214f683232570b1062c8ce8ca4687aea10a8d22c9faa890ab28d42d238aa6a10f4dc0d0b2168f0679b9554d64f2b4ab64225062265691a16bd0fe5183ca9c8f45844a42a51548591981c557a368a524a2aaf4fa4ab2413342a4b214bd4b959368392b43d4ac1) (br 81 (k 7 15 0x21c9f419429d2544ba949187548e5a2069d2868992f0b52a4a1fd0309b81a46ba87740caf4ca9a9d8aa421034ea9515495fa455214ab2491a1648c97295253f485c8491921466171564af491a328792ea385ae1e4faf64dc4c43ed6bdc8e2a4c51548c41a428ac649785b542168391841c8e5a4b88340e32217194cd37a3894bf52113f81a1637c648ccb44e92a378ea40a0ea1959194b53ed9) (br 77 (k 7 17 0x538c74311a4a93ed911a2953ec13547e894a953a2762a4ab24234cf52e5aa092e3646ca9c8a9126c94ec72f64b54d49535a9abead95ba1b3e1e075255b30fb893e4552933c752749564c4c4b992878970770ed9e06c4b63c3c9f0954eb2627331823661e4b4a9354fd36542648d9304d514a4ab26072b12b29d7114f4720c469069f9692e20c4a9829f8c9151241dcf2a50f27507722ca596a2a9d255930b) (k 8 19 0x2849712ac920e6312e4f94ec1a0c96a975314e418a7a7a0e4b4d995c8c365672dccf31c5797f21c774fcad060c73565b3d465b717d7759c63cac773589f4ac95b1e9e12b48d9e8325caf4792f12f95a8652eb65b21c6490f0b2420f28abf49d6488a9e57a10a469e5b260a2c1662a9a90a3a84b99f19419ad4e3649d2bc4c55b4f94e6b09f29db23596d2b9b813ec72bc5292ab74191f2b15e454751528d214a541a9d373dc0c508448d6a755c6f1dc8f649060772254ec94b8c93053e52c4bab66794e6b0cf87a5a9b9932b1aa64a2c649826a8c966d2b679ee0713)))))
(br 93 (k 8 16 0x8d1e49790a6c8f4144663e8991923d3647c4cd234d952d92671512e829530343ed622e4ca6c8f20c82c0d0fabb548a95287921415828992747847e4289b05334d1568293344e1e44c632266ad3c58a269b8ac944ce0a193138184da2681c15192ac7d6cc443193726c9316b5cd368fccd0b29e99c0c99a0654c4e5a12121d2e8122eaa0874cd3745e7a58c7c9b44c4788f4da26979193744d562269b936a555455495922664d9531387bf441a3e959364b54e11a9594293a1e456468512142c164a10f89a564da752529546324a340c3249990a069b11a8323220e56a725a64952326426cc4c8cc7e222c52f042a64932a48b9329b29e468d049a0c5f919bc19f4f4962653a3e29c46a6e469711352ad298897a0ca726e46a105353e2628d3624b514b6570f0fa95896c0ca348d4aba91f40d294862a4b4a192b25fac7) (br 91 (k 6 12 0x4ad1650a1f0325c57a0c9b1b24a9fa52906ab3241169d365368393d364a924e56116548932a50620d470f4144d93e49a8427d26459369722a4b936c98984ca82834cc95a26a31ec4ca6e06c7) (br 99 (br 129 (k 8 15 0x1ed3b4ac528da9b13a428fa5384aa0ca125d32264a7ce94f264a7c48a1cac5ea0aa7bf89b29c36c4c9717b6948eea06b5a5074325e4cc4c4e97aa7b5aaea309f4ba0aab91ac108aa0d4e25e9aa62834c92e0f6359464da56a714e89a574f11a998789924c9b5085195453946a529e958fa851595c6aacaaea9a94a9910a4c94b6b9684ea8694c54a51f592fd01e536c3a944994acf30441a5d4e1070525c96a849699e90b266711) (k 8 16 0x214618793ea3a6cc98a95290c9495915364cf0ce29a8693878679270f58d2b918bd27592fd067a6a42bf4d996a0b1108d22e1e0994da36468289b27d2ec12aacdae2d5a1e14f4e8eb154a5834ccd94d84292987bf49d2f47510687d0c8a8ea8297ac95390f4149989f904d6448891ad4e2530f20d47324ef3b10f414c93081de1e6f09691a0ca18a88942a2c1171564dec20d3ea08893f55758d2c4488343d3a2654e6ca6e263260e3049085e942fda89b2969294be1f2349e56a320e4ac7b11a95a6ca39688f8bf2d41d2e05f26cd946cac9791a3226420e9d8aa427e97a4aa8c1469d8aa4a88a5a4c9257ea6d930b)) (k 7 14 0x15efd13653c3cc90226664994a3691a91c8582485116ccac99a0e25d372ac57b25fa60c2c54855ccc4e952a7354994961e27614e972353665d8529c9b55c3c87cad831312182a5a29d5264857c8d472ac2c54e89ae70f14a55b25fa0934ebf5322bc45a66a96a88b2ac53ae68cc3c888aba1cad8303)))))))
(br 109 (k 8 18 0xb1b7d273f429645b6545485061636fc568e20cdf1d613192852b1be17a4ca0e32c70a34b8a6052c55454850941921a3af632cd33c499470511551a127e8631fa6ca0c711b24a9154a61292a8e4e1b32726f1525292c244b947216f955414a594b4ee5685a8c4aa4a4846529675495064ec8652cc76312947e122bb555f51993a962f709277758ad0d8ec9192639be4ac4fa56c733c334c793a9649d094b8a16fb268649aac0a29b32742521418a6cd22aa324e84a2a4fb1ccf8c8c7a08418a628546cd33e6eb1) (k 8 15 0x9ea5299af482aba2be4b16cb89ec8b26d064ec8b26d224ec82b64a0ca5922a290b65291b25eb7d0995b1c48d9aa08bd2a49b64982256a59224f926a115591ac69722b192669189d24355615752429517a57c552551b258f0b17a49a462573317aa4d0c50c8d920c927e96aaa833324ca1a6647d33a589347d3ba0890ccd3d82cac99962a5a0aae88524ca147d224ed1f6495d52cdf486572363aac4ae468c831e4e40a0cc92432b121454fd64a3241c2d46324b7a57234d9260eec951c939bf2b55b3cb7)))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, true), (95, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 0 := hmem (96, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, true), (95, false), (89, false), (107, false), (101, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3.main
