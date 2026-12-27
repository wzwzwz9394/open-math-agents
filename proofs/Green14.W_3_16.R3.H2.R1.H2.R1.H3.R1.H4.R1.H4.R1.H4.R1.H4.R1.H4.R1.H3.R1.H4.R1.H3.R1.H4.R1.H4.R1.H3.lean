import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3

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
    ClosedState 113 238 (0x840010000004000000000000000000000, 0x41207e4904100000000000000000000000) ∧
    ClosedState 113 238 (0x20040010020000000000000000000000000, 0x49207e4904000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 152
(br 103
(br 129
(br 135 (k 7 13 0x13b16cdb32ca4af29c9434c84cd451fc5aac3d9b665949224991dc955589d40dbc9aa8e30e5e5e4a9a0d141a49361845195411537d2368a42895575455295711b475072a545495770a30d792a56a16b5751e6b29) (br 105 (k 6 13 0x274a3aac1c532bc8b2448db9c9b3232463da8697ca455d8b54d564bd53a5c7ca9c8452edec5c4c9aa462c49544d3da0a531b) (k 7 15 0xd94e53aa2aa74b16edb102cb4ec46d526c9296095e8d2fa608a3306d24a4993291a4e499aa89d304df26682ab046d1db7a6741a4b32bc8994f6d29c91b548a3dd65212a9aca57916539264a99184ce65894f5694e4592a6aab5)))
(br 109
(k 7 14 0x4a4a743aaeb8ad45a83969afc69adc668390e6a18a75a93b572af736992387859ad5be77282928fa5c434d0f4194f575a91b5987343c39b4d7e50c4d4a9b7c6d0f44c54a1f29b9a4c545298d91348dbe87cec8d893c943086e37d054f51892c9ca33994e4151b43cbf5482aa8c676f8df1f45b53ca74eb2c6093a0fa449064796e499cca3275a6304cb2a51a2761e24a732a57ed9)
(br 144
(k 6 11 0x48d3746c2ac9b2be4652cb3699864d563476375718657966d28bf43aaf4926e7fa364e9373fc9d418df28d5627ca95fb2c6f95358da634ccb37e962acff99a371f)
(br 154 (k 7 12 0x1994f4b10c260963290c253a2449a6457a768f9962d5a994acc9489d334c1448af2498c2accd449be2bd322bcdf599dc555296dd47a99713d84ca558697a042d4b24491f2bcbf4ca529f089c3d233791f2cd7e30c8fc6d6aa9) (br 89 (br 174 (k 4 6 0x15e4a692b5292ab9b2d32acbf) (br 179 (k 4 6 0x6fc7d3b27669a46af156cb1396997ed9) (br 184 (k 5 8 0x9dce5691a657a645faa434cc22d4ff2acd3c68a941545bcd242dda6d9) (br 189 (k 5 9 0xbb936af2dc6f9531f4ecd932c4bd3b4774a414bf2ac7243aaf49) (br 194 (k 5 9 0x5a964495a44e95e994a4a93643674a34cab4147243aaf49) (k 7 15 0x4e5694a44995e659b2950d9aaa3a5a539264593674a2966fad6d32fc66aac72476ae43d2413b498296a5faa46f9864c8abb4cab416922bcd328c9d40854db2bf54eb4b4a526c8494a5d2a8aabb4c872d505a4949409052d553a311f365a62a56a24cab5f889a3b4947e0b99113524955aa0a5f9578f)))))) (k 5 8 0x555451970511387a344a4ff65a3628e1661afcb5))))))
(br 105
(br 108 (k 7 13 0x2174523c9d4a42352652a541948d5284593295195255f8bca4abf1dd624a54e1b48b2756edb0992c64a2dd33264ca2dcb1a292a0e63fa26b72bd4ab314e2c5135b99659c0c2066594832c95419ba360771fd1657c2d794ddfe22d1ebd) (br 148 (k 7 13 0x4dc6f99a293854f5454d4b3d74cd4acac4a889ae8b19aa922d4df9592fb1a3ab312e505692d6ae5095713a44a8692db0c238861be9820a86146ad249459a0942bd0a124cb1619692354e142b159cdb4f5be23c9d664c10c2cc892a5214918928dd1682286a71fc6da4d6b03) (br 133 (k 7 15 0x265492562cf595e5398f8ee2255e255961b6932114932e433f1398f8ff526429fa2c3fc778f89a25d420de3da249d57939284af25d96b31820e41f1a43fcc22694f71a485aafc8f50b6c5f4c2bc8b2184d25892130512bd) (br 153 (k 5 12 0x92d4c8fad689a36ae89e93a415e56b90a7e5657aff1fe87d1d410aad5e428f9211a490a257b23) (br 158 (k 5 9 0x47d134848fa3690de45be3e4e9fe4fcdb40e8a8dda45bcff91a8ea991397a0b392ba9f9b759) (br 143 (k 7 15 0x13551d1d4bc2d5563d8b16192b5b905a3a3a5bd5197d4d632422ccb7a997a474bd5168e4acbd4855397d2c61aa64d545a3861d155397c0c2ccafaaeaaa8b392257995858da4894e6066a5599a8815ec8c25e429c921a5bfc30e6b1b) (k 7 14 0x32c579962730355df452c8948d1381a562731d48db76f1b73724a9ad146da5624c5593a959084af72254a7cea4c3fcb244de44d459664289294adb2cd421ff215149d06927642952cd965d455a54a54dc91a73452751b818ab3fd7ab1)))))))
(br 109
(br 108 (k 7 13 0x10b49d2947432a362751b6596e1528b46d7a4bd83230a791a345289daa8cd4bcbd2891b1e8c124cca32cbd46c3c879256596ea10874a5be39a1e52e3621697d153f23d2943d1b236ff45847cfca2d44949fe8b4b8aa947a2d057957432c9582bf) (br 133 (k 6 10 0x2e6b528a93c15230a92d6924588b49afc22d7e2522cd256a91a0ac13349189d4de0a5fb2c4ba362251651982bd) (br 148 (k 7 15 0x2c4a70c32c61e5b99a510a2972466f9625392e32c4ab0aa2b0ca369087b0d3a49994334a232aac519523a9260ca47b0cb74ea846694e4e96259ad22a49d5096e328a95e983370ab4a8aa508ca2ac552dcc32872a52851e4db737cb129e4b411164d49529d525a46560afc5f8c112abf49840b04952dd3ab5) (k 6 13 0x11682a7ea92fcb730ccd20aa32d4508de559fe544c351845af4992dd2e25ca16685960ac430d59265625a9829d2825f8c32dc50956cb4e8cb2d4c32fd453fd4f3d))))
(br 111 (br 97 (k 6 10 0x48e66a3a74aca7a6697f292764f55915259c153b1f2269483790691a755248cbf958ab5ea430b282aa93240cbd878bd50869264a182894a2d7eb1) (br 95 (k 6 9 0x10b4594623e50a2d572b08b4789922d569bc841070b44d1e42c693288b22556bd08b85996a9256a591649956b3) (br 94 (k 4 6 0x813fc284d294912ab06591a1ed9) (k 7 15 0x156a747d0b097918a940c9f4dd4223aa08db032169f2555629d1f24e1e3fc45c853d4d60acb24681a6e2949727d3714f0565abc25244a424ab2d56829351dc65a27035092eb115627455ac4a0ca482c7d96b32d416681a859640d2b91a1ed9)))) (br 127 (k 7 13 0x4a55714747c494a527490932c8c4a9152af1a429e4e42aae4a4a98d9414dca79f891a9d1f4a516216bf23eab4158247c8b29d5e184ab058a527f4595ea14eb2cb714232ca3123a2b0a27eab2b08dc2d163794653af57ed9) (k 8 15 0xb1051ca55153a668f9672a2aacbd1328d3a58c3c4ea2658a844e89d3054eab13d4e89ea4e5224e3eb5236a2a522cc8b4e8599524d97b0b274a714559a6a54a065e86ea19b91b20555135a795f4105f4ba3e5794494a36409bc2b8af8d8a32bd028d1522bcb74085a9ba362b93aa19189aa56398cd24ca428c939494e810a94d67661a471b28e546773715e2dc571ed2324d2e50a761e2050b2c443c53a06569aa934513e578a74b9429d166a9a6a4d56285cde0a13a3696c4e94e671cc46a0a4e9fc4f8fe8517a4f9051f4a74ea5c819294f92e18512a3252cd55b2c878a9305352f6524ad21186a90c354a569aa422d2f6364585b986a94ad2122c9254ca9a37211ecc32dc5b91aa9398bd33556bf))))))
(br 146
(br 97
(k 8 15 0xd31a66fa672949c5fa461bd1f69d1469aac36c4ae46a0b7e524086dc8c54946bf0e6d3a28d38d9d45f91e4a5452adbe23cbf6995c21d46608732048f42c45d351a6466493fa0a1f296f8c0a66952f4256525ba2da617f451925f8df2fda634cbfbeae62861f296da4c0ab459233921f09000c8c855091a87a83296f90543d9a608ab4a494a36bf212949464d9dc4aadda6b111f9495645d21698a949db6a7057a65394a52a48d0220421e5fd26f28fc6d455482fd531b49ccd20adf15391aaa82abd662bd1b20d052fcd38b88dad4bf4144ab4e42cf)
(br 109
(br 83
(k 7 13 0xd36cc9fe1d2f193295144596aff0cea89139f8ff4583fef2dfb1a4e194d9525452ada66b12e5a952328972d556459464093f7f8a3949f4518d9214b12f4554b9a6415168f1212c6919a634d125927e939ae6e12e69cdd1e4094733d5633dff55)
(br 108
(br 148 (k 6 12 0x2fc9734cc915f5fa46152410a4595268214647d6d2f30593670b2649f45f5a65fa8264acc37d1b648c9a0a468786b2cc8f2dc8b69e2c698cb2dcbf34eb61e8d397a8aa1) (br 141 (k 6 10 0x43cc9166c5d058106d305450d2a2aa68379182a59a68787a4aa8b490c151495a0993511494f68a08aa2a1) (br 155 (k 6 11 0x58c4ab4c8eabf3f1a655d45cc92a5e9635d5528b860ac6a2de55b9fd041acb31948f64497de6a628b7923ebb591be115915e431554a1ae8ada8541368a1c29551d52b51) (k 8 15 0x59afc2cdbf2319eacb4c9c92f24927183414e4ca28459168c8b4d5f554a8c8ca115341a29495441d505851b4a9da8a2b4d6337d2743f4e2fd2734c56e8297c3f3225ec91930f284678be4bb4f160a9a9a2ea4d05274ecaa9675911739be9cc518c94b8ad92a60d052f87859214aaa6c9fd3da65084bafc50932d3a28974fc5453942ea6d343f4e3242155da9b4c97c3f320952f68285b4d0f287164e53f4ec25d7e69d16fa8f))))
(br 103
(br 157 (k 4 6 0x1472ac33ac6df2829ea6eadc9c2a5662d7171b) (br 101 (k 6 9 0x43cbc8873e95259c6c851671bcb2c58451beaa3fc832ad293e8c948d66a3086368ff2a8431550a33952df) (br 73 (k 6 12 0x3fd454a42c99493aad4b46c2a5738d9be939272a573a99ac1cc676090a54867519be5fa3c5c6caa8d54338670e633b06ca23c7d519be93927c7b021dc8fabe2c8d8dab3) (br 59 (k 5 10 0xab2549bab89b2dd0ad31a6b52ae27837a3c9b20da6c110aab8872dd6a60c3c2cc8faba92df) (br 171 (k 4 6 0x1368516c429be8f164b3) (br 66 (k 5 15 0x31636ae269571a4a2e379493eb4cb52a494a92df14997a8cb2ab72731647c6c6fa1e51a3773) (k 5 9 0x9b1466fa1e69d9c8d9be699ac7fa527d1a66fa3c9387269ae355)))))))
(br 88 (k 6 10 0x1210b246afa51eab5912e6991a484bd44de4be9426917a658bf2ccb7698cb25cbd23d460d2a166ce49d844982bd70495a085b99a6d0bfc0ab6bca73352f5432919a5ba764997e99) (br 133 (br 53 (k 6 14 0x214b5334731822e69f1bc852fc8f3fe369722c5f99763042bfc2f23c919bd2f4b8468be8510c6f5fb4c34d49a294f94b7c9b) (br 73 (k 5 9 0x304328ff2fe364cde45f97aa128a9bd5451ab619d825e97e8f11b52d2eb3) (br 48 (k 5 11 0x25c6f9fe41b2c9b27cbf12e4d93f8b0bf658b63b90a7d12e5e97eb30ea428ee8f) (k 7 15 0xc92ccbf116bd152cb0a349d965eb045492f5169255cdf94a42304bd25482d255923721e48b332cc12fea28917e5e99636982334b31dccb304bd44894335423b86f0dcdf6597aa58bc5997e659825e9420931b17a60a3c94ab2ff20512391925f8a36597a3685fb2cbd60869a6eff116811cd124317a659822fca332cb3449345997e37c8b5e8df658bd608a5a5d271cc47b4ca311e5e97edf22d1257)))) (k 7 13 0x59c8f1f454a8428cb3c385e28d56608b34ae0c2142947a6a2c8fa648a950d1c218fa508a12c88f1f4c9284de9ad6c648a94dcc934cbf2d542324c13e8bf192c14791b37d669313e304a9a08a217ac1648a9508974dd0f0de5a97ed3276df499ac12e39946c1214df6498b2ccb5152a13252675))))))
(br 103
(br 139
(k 7 14 0x36616a30b328e16af2473b0af91a0a9daaea597ecb0b5414b88fec92fd6619ac91414d53d54c14bf0935497e6d1576491a5fa7c829def23245499a57c14b5c5c6ca5867155be7fc4c31a5890a4dd4ed68989bace1612623de47d2ce36366962a63d936859cc91ca5373fc59c6d2ad3)
(br 144
(k 7 13 0x51d4113652cbf658b3559fe164b351e6f3315130692ab9663b93365a3e3fd5f0b3022fcabbc8cb2bd665248547951525474f54b8fc6c11eab59e924d8ee598b3498b32acbf65c4ca4926225398f95e26a97c7c8dabd66d3)
(br 154
(k 7 12 0x565992d48919a57a64ccce4a9963292366f8df28e7646e3e1053f92b1b4ed5e46d332bcdf498df24596b32aa196b32b8a3254f62aeca97a04a5a26aaace3048123ca0c6d374a59254d2f23689d0539828cb2cd7e2cca35aaa411e5790aa326cab8d859c6e9623f1b4de764dd290fb1b4ed96166ab23c59c6e269f)
(br 89
(br 174
(k 5 14 0x2ae8d14b33452218eeb8a5ec911b578eed32acbf2a2a5ad5551a6aaa9749)
(br 179
(k 4 7 0x1dcd328c51b2c69a465f92394a8ad9246af)
(br 184
(k 5 7 0x283575cd1f4ed6513baf9514e52f82965686aa34d6355e8349)
(br 194
(k 6 12 0x82d8d7f15e698952cce45ac24a2a73292f3510bea8b3b4752fa58b1a9e85ab2b2c6d512ad394be0b49)
(br 199
(k 5 9 0xa91b48128294a77492c6112b25653394aa29c88dc14bfa4a54525a642d7e9bd1449d9a6f9a6ab)
(br 204
(k 5 10 0xa2a3a97a775508db657e69a269da5f411a65597e97cdc59692a8a7293a8297a6f05)
(br 209
(k 6 9 0x2fcab4146cab22d6529520412b1b28cafa0a8aa910b2df2fa5849afc954bcaba08d3af94b4cd414be0b49)
(br 214 (br 164 (br 162 (k 2 3 0x6ca3ebf) (k 6 15 0x2a4a38dd04ff4a53b20a93a721925ac6e828e91e32502325fe9da527f15382a727f91b3fe829d8f46996a82a546f9a6ab2532f)) (k 4 7 0x932e6af19255b2d1f4ec5f9a664b649c8db65)) (br 84 (k 5 11 0x2929cc146f03b9fe921ea5e28b248497d5b4958dad4179a0a3a85a7b4b4a51f8da12bf) (br 164 (br 162 (k 3 4 0x47696d3126bf) (br 151 (k 2 3 0x1532ad29) (k 6 15 0x1a6479fc82a76810c6a7b532cb5fa0a6685a3a9dc6c699925fbfd29236a091b9d93b409fe3d1a68296a40a529519a6f9a6ab))) (k 3 5 0x1b2ea95194a7295)))))))))))
(k 6 10 0x23c519335fa1e15e8fc6cff82b2c4151b305470b1fe8dc4c415556591b3fe269321e27b1b2be0a9b)))))
(br 111
(br 105 (k 6 12 0xab4ac48e529b9474a5ff170429268f3fe1654caf28e523fd628f8a9a7eb128d2142cff55af4aa8ca55ace2ae3e47a547f956424ab225425e8631bcff2ae5299a3eb3) (k 8 15 0x22d4545d292a57f0b22e4992b55c8c23d7f1302259aa1589238f926b32165397eb52468789321d7ed9091a4eab11651893a2d570b0ab91a66b344d7ebd0a895e33a3c28ea673147290aaff8594b4d8a329c4fd4cff898bd27d56c908bce50991a8287887a548b2cce61238fd4ca9c2ca74088d2fc8ba7ed929d339b85155b8ba6a5e65659c8c48cfebeb245897e91967410feadcdc9193f0f9492951c8342ca70bd85a52c9415fe16241a1653a7c1a46dba92e428a39fa12bd08e951221fd9a4bacd56cb))
(br 105
(br 89 (br 108 (k 5 8 0x4f15e5f9cc578bd42d7e5bca41cd4f5bcdc5ba1657c6c3796e8f) (br 88 (br 95 (k 3 4 0x11b0da9aa84bd) (k 6 15 0x11f212a12f43fe66a584fe3fb96048bd94ee2369abfc6f45c894e5414250b4a57a1d542971963b942b7)) (k 6 12 0x14148d5358d2b256432de571427f247830cb3f9561375323caba589ebfe371f26e2f6ff46c44aae3f33044abc8f2c8cb0feafc68cb19a39abcde4bc5f99b45243398fa970b))) (br 94 (k 7 15 0x2845f92a2fc8f2849549ca42ae661ae965f92a46d4b4e64215ebf2552149c7c8d9214a539228a7a5e899fe971dd1f2fcc22154b45c2c9797e3b851d9d1f94979125559ba3642d1ed90854685211a6b59c4e51b1f0449169abfcabaca4234a726cd552e509293fd1b44d7eb1) (k 7 13 0x29c5bca48f2ac29c669944915e8a5255d4d65244dfe42c17ce632adc6cabc9ba52a7252ff2171f3b8734a4ff09347d6e659827736c5c08957d0b8f91f62d2665bfca723eab23e53a3d17211966c90b2c4d9b39813646cd9cb21570b29c55ac4d9aa857a9d0b3651e22445694ccafa3291e55a37214fca2a527fc5e3e95)))
(br 101 (br 108 (k 6 12 0x11b43d295143fa8a9b897919492a59254ebab3046d6e85aa4955fa4644d9287cac2be469b94611660d14a34de962fca18dc5ca2854b25370caa143e373f) (br 88 (k 5 10 0x610616448955a7ca715944a5284b049491a51a448509f45c8b5087fce60acd) (br 83 (k 6 12 0xa2a5c54a2e8d2ac27e6e94885a8aa922ce6119fe55de4549164f9027f9567d1567f8ab85d5445e471f) (br 133 (k 7 13 0x82a4233a267f97ea917e5490a488b7271cc94921254bf8d9492f49ec8459a3f1760a5c90a568bb341bd9255a469b9373fcab4f83790a4dc6d271ccab4b8894386b1f4a15f8d199d9925733544408e763c4a8c2c9128f854c14bfa48a122437959052fe424dd1b2361b9ae2eaf) (k 7 15 0xcd26e87a82468bd649ac64e2ca09927d13e5e956a11424f46164956b317e999354851782a1e2f53545e462771b09a96e90c6e0a5fa46ff4a55227693c152343d9a2770522f2343d5e0953faa491a5c82a4687abceb1f24641455b263e1bc9f10f8da8a7fc7d524f49543cbf949354ed230a927ef2c5ca54693))))) (k 5 9 0x10b47ca72ac8594e5243942529498d22cd2342e3ec121651a265594ecd)))))))
(br 182
(br 130
(br 144 (k 7 15 0x6fb2cff236d330c52636204ff2ad1b999519196316a54ab31b304df236af9b8505514cd9b8d9a74911bb7abe8697b3c65a866da56559fe47a9c1597f956d3999864fe364ce8634d4333cc397a560aca06a68dccd971f19e2fc95b6ca0b3ccba98566669fa57534084f8eec922ccd304b32fcc323ecf282cb5594952d4348d3f8dc2c226a21964deca8908544b03410a4b2a8259bc969c48c333532b1) (br 172 (k 5 8 0x4cc879b6a9a7ea892b370df5be3e89971999479b91b36e473d) (br 160 (k 6 11 0x4492b58a7bad5e467da4699b66194e45cdb52d0f4752f67d247fdc411b65a4cff999331472de6e6daa71b43d1d4bd9ea9) (br 142 (k 4 6 0x4bd71216a8a5e8f857cdd9f49) (br 164 (k 7 15 0xd312b24d3f699964edbe61c7c34cdf8fa9c6597e619b66fc2c14ba1966aac5ca999a1e8f917184c343e5ecf1a6618732056f2acff999b630cdb9d91f2ae1659c9fc7d3b36e3646e6e42d3f9787fc7ca742e566be273d) (k 4 6 0x1995a49ea64c9199a2cfc9ea76db))))))
(br 90
(br 103 (br 144 (k 7 12 0x5451b0c343a7a84887424ee6951b4250b49192949292828ec253da4a4c559378d9431648f2cd0b698d36fd5c3d8d691a168dabc59c21682a5d0d55349392c891a04752869d648a0a529ec6d53032527fa5e4a6171f) (br 132 (k 4 5 0x282a4acc46e92aba3f17) (k 7 15 0xa5cdd1f23f3b2068d952bc9a913bb3966715e6ba25f1d5f58511f87a6f75a4ca440d1752653655c49ba3e9dd549da5e24717575493262db6e535113aa8854aba21e93755f457e556594d0494aa25074aea8a4a0654ed5d5283a53a81525964652bcae30355d1f5472a2368f983494a6cb3d14b129409930b1ff3b8b8aba9249b4d4b25291a8d0f6d9495491f2766dca494aae0739))) (k 8 15 0x14e5192624c85a9c4a526525a91c63f21408499496447190a06561571f274a70924ca4c85458408f64c9fcbea3a93212a4a7e8ba9c1c54934a752a4e55b5052113a5392729092498b33d818204feaf40c9d59b4c2528fc851340a062652a5992947c69c5c408b3032169f2a59229c94c2d9a5fb7c27b034e85793e47af259c0cdf05992321818bf6fa4e524f494c844f521819be9d8f92145c8b2fc4f92adf85b0c1f6ae9e9796450e1a68d96579c5966243656545e4d21496e6988164ca53a2049d3fc40c9d6496e5f8935e54955d2369ca42fe86bccf54e30c1ac3329c7534d24324c334cdf2fea22fcc13a8c94a6fa45a4c948ff9c89f64a1616db))
(br 100
(br 82
(br 156 (k 5 8 0xdb40c7fa6e1b4bd949c4918ff5f6e2cc8615eabb79179b2b4b49) (k 7 15 0x829093b4fc7122579ba9236872a61521b2ca5711569b86c982db15eb32f5656152194d64c28daae8bae4642615911495d2cb2144af3510ffa5abe9b842eea90cdd7d47c47a3f0f57c8fe1653492baa49510b220912ac9c1a4d943a913a590d0434cbf32d6632d3e25cd3305b73d))
(br 66
(br 194 (k 6 11 0x15d94ab2b89650910959c9d36723514753935ac88c39caba36cbd366b24a6128e9c4949b2ac99a42e42485394763f49) (br 202 (k 2 2 0x13933329) (k 7 15 0x30b1aa8aae33d1f448b32109d90a3a6ce4490a72cd2669ba5e11ea1a3edf4ccc31b6cca424e9f579948bd52437caf275122c98da4c868219f915e54919f218e87d5e5419cd944e541b297d5c4a0941a4d964284ed45967227eccc2d1f33caf90a13a5)))
(br 170 (k 6 14 0x2a4bd0c4d255d209d445564a89594cd511ff1f42cea5e93347c61a9f2f3170bb2ae254c4acea9cc2efb2104e9d50b546434118d5451f90a73090d3a4aeac8a82a8a431d) (br 194 (k 4 6 0x29e6fca53d474a48e24c98739) (br 202 (k 4 7 0x36cda4094136553292af3d282a8a5365) (br 34 (k 6 13 0x2164493b295a4cf5444dd0f94b134924341292dcaa2d0a52526433d4245cd0f948bf8fa264a68238259283912ce8fd24899092947ca9a529ba83219e8af8ed94849812b2ccc847fb3339476cba5) (br 26 (k 6 13 0x908891f4c35e6d3295454929290d054b129a4a433d0cf90c246c9be578db1b7214e99b24329545715242f643412f2a4ce46dcf4eb65) (k 7 15 0x152908bb9bf3759ebb290a948653690895a59190d44c4a1eb4a974917a5490b90a97411298ba265a5519194990cf454865ca57a33e430925eafa6e11e35a3f0f1866fa9f5f11e59a87370ea7d302ccde6525242c9821b722a491321a08389b5995c4bd4846f9874923e94de437e921929238af2519c92f4a4a0a532147e7a2bc9d8e8d32bccd3649d13750642b89d42b65))))))))
(br 105
(br 170
(k 7 13 0x9ba7eabae349292b8a464a9334125e526caac85923eaba47a95e5491a96557cff4bd2356541dead3391414765647ccf2c62f091fe6093a10247a6e750ea2486a9d244450a82c4926855966b164ea6e75148bd1e88f8a5c7cafaca64491a44deaf495a49b90bbead339424cb21)
(br 180
(br 66 (k 5 14 0x206525e6834547509694151943289799652aeab26caa2a2a3ad4b22a4a1385) (k 7 15 0xd9052710d25164494a2458d2f43d3717b479497f6b6a24a63a1b2bd48682a4a7b75060915492f4949631d14e14a49392729ea863656671645496d5a54a9946c8d95e8a9aef2b19b6311238836af6f347949234a55f51e7a5e6720bd14ca53d225396471252509be88b98616afb2902994912a49b33d289c15749492a6caf4599c49cde68345))
(br 50
(br 200 (br 172 (k 0 0 0x0) (k 5 15 0xbd2ccdb0c2cd4becaba853964491c4d9a2923595379eca51d265711652557594c8509)) (br 186 (k 0 0 0x0) (k 7 15 0x1b1292ac979526720d37994d9494a5442c7b5e6521ee72a522e85a1e95a465e65284d146c97f3feca2647b30d2342efa5f46a17a40ae2e0d94c244cee6c49be8581364594a9a5f45a4de5239e93d5e549ac82c8596871acda57494f4858b3390ee99255859089ed161211fa48e2c0af2b8d95214263ba5)))
(br 190 (k 7 14 0x4a521524b8d14956544ad0f949499ca3a1a4891ab0aca8bca82caca539528ca96549694894a9796c4449b341a29444e5414251d5472a0d26cde45264341b2939595514752129549c2854a0902d8951524994e4524c2bcca54aca86ca152926509a28cab6b294852a3d) (br 160 (br 162 (k 5 12 0xb8aba5ec5d0f48c1d4b32575a24539094d93046d2f23d2a63b8057a18289706bb2916659d7b09) (br 74 (k 6 14 0x304cb2bc388572a364c13a9758e97a50d1d0b323ebb95e281e852733fc8f2ad4b29040f2a73a18af1cd666556fb38d9655fe2f549295565d51fb52521a72aac851449b29d36aca93ba5) (br 186 (k 5 6 0x51abaa4ca45ec84599168190390824ca51b23d7a75) (br 66 (k 3 6 0xbd526cb2947509) (k 6 15 0xd95e549485392522a2b1b1b291a4994e559909216369214b295e9392aee365162bc890b1b492f571b29146d494d75712f54b95))))) (k 5 11 0x8db6ecd9434ce469b965c6a1f294742cabaca54a4ac8559))))))
(br 135
(k 8 14 0x4cc959be6da74d9246cf2471f12aca90abc82ac714eb0ccf29ebc91f91288515652c984678a45fb06ac9b6710c267b6b793823baa667e44ca167a497aa51d432cbd166ce2f6f247d1423d2a52e546797a5e567a4d9682574389942964432ece5e8df47a3f4512a38af3950813a92b75b4ca494a3e14f646526cda48fa53495770a12b415455dba86ca3e67a52a899591b29491be81996d92776947cb7d46ab1d226475236599f09)
(br 95
(br 170 (k 6 11 0x6ca3edf33c0ca951cd96679b737139505be66982ab10b36ccf90867c86835326697a6e28c972be724868265612ff091df61345) (br 180 (k 6 12 0x4a5214f490d05490ab239668f91ed2a54909914aa926517aa4a3a28e142887a0b138b22515270a8524697a82d6b12be851d436fa36bfac72357e526267a58d872be7345) (br 160 (k 6 11 0x11b2bcc10beb64af2f4cb4ae546c8bd65986679be47428853294a86f9d4cf328af52dd4b3a7e52d29a48a52ccdf304af9089ca92ff46ee246ccb5ed948ba462578b6bd792cc85d9e5259e1345) (br 190 (k 6 13 0x14542452c8494a42952464a51d147476ca4e68b5f48c30a723495235d58b2de4b359efea98c11fd9e6510b36ccf8b9219998651) (br 50 (br 103 (k 3 5 0xa9424c119c7f) (k 5 15 0x2469bca5595c5214251d15f61d734de92cc9526ca8aacae24dd235667284a3ba5)) (k 3 6 0x26f294754b48559))))))
(br 75 (k 7 15 0x948cb3f46cab22c948fa45b05230af948934750b8d93a42446d1d3aaa37914ab49f48ea72c294bb2a8ab322e91a16a39b3559b8872129536c52b04a355b2c22eafa1697ce46dd1e6eaa844b2e46cd04da126448991a74933651f2ad962ad9ab71824dd7aff25285884d04949564ec8c2553a53aab376590944d55475b224294cdc58c8d9adf) (br 155 (k 6 12 0x29cb710e57b2cff22e6db3c5999a5ea3adf07f40d1b2443ea12a365865295825e84eb2cbd5b890a469da3acb335be36c8dacd9eab) (br 145 (br 55 (k 6 11 0x9ca13450cac89175768a52861a54852972a37f0b2919e6d9829d1b71b11f6599e5ebfc5e89d3352a213556150a40cdb5f4bda294aab) (br 50 (k 6 9 0x12469264949524ce445b9825e9866d8a4aa90a2f68a52de48f9c46f9b65b9166197a4e50966982ab) (br 40 (k 4 7 0x57b2c2be2e618fa254b355b3c4796e45d9edb) (k 7 15 0x7f9573954509474a293a60851b3c53916af2a4df09d67b6cb72f4baa364aa8ac330507410619b6a09157d2f68a334bdc28dbba8cf36d45aa8cf3a94a2932ad697a1526697aa0d148a212a0d16ea486aa51555429295e559164994e54a3d1b6678452f5950d4852437d1e857982a519e52dd455d16822ac8ed4c75516aa5b)))) (k 6 13 0x11d6596e6797a609b665644a2da45107d425965e98619e61c85091872b475be10a9098765186bea55454e959515955d4a560d043fd4765909679b632cbd36ccf23adf3068355))))))))))
(br 158
(br 97
(br 141 (k 7 12 0x27559322adca4b28b534cab4ea661a65f1a67520751156b2ab33b678d317edb85963412822bd3347e6a5a9a6c915e9d8bfca4995e4a981941325972323e85847a75b6698a9a92d4b36b1aa5276796305) (br 148 (k 7 12 0x28d271224256ac89095091747d0356c8fc26d2d313b5189342dbe183351d59636da6c911aca9912348a10254abb45484274a95091a64e54ea11aace44c8aeb694a94f1426499f5d4866a1794993b032853b47d6b230819d595ba895328cf2744a8ea54e556a52521196cb41) (k 7 15 0xa733c48dbe2d84196a9557895519a681a74275be9fa66939a65719e16a9536cd340d3a651b657d2316b0334d3a73192509a62755991a04699794e60623e952cd03b788b49d03d3aac20a69c5d2119681c8d3a5555f48e3e1261cd053557d054bd1f44ca8ab29cc8d3b679394255958d4c47eaa93ad216f1f4e4db1b72b4bd278293327281c7c8bc25a65e4286062859657e3f395664745)))
(br 105
(br 129
(k 7 15 0xaf4d5431be57cdd2f4ad6f2569b9534e6472947c2be82aec6c9aa5e91a3e47ede51d531b3238dd3c4a54347ea65892b46e8254d414d69f8b26ea9a46163234bcb2a5f1f9ca568da922736957d9194d145a4a0ad72916237ce64630ab2a3f2962d3790d8c29c9cac4d99b92bb78b13663713)
(br 69
(br 148 (k 5 15 0x1912849cad455e56b2926b59b250b2265ac6ad9b76915d2d6568b9b69aa43232eab296b41) (k 7 13 0x48d1f246979598fa1248e421cd7726d4f2062f5309399a1624d4932e4297844b2e4645d4916554caba5ac685a67214d63e594db6cbfc10b5393365aff1721682ad3498fa7e47e5e45d5351d0542e562b2a8c5d5d23e659b32b919b745))
(br 109
(br 108 (k 5 9 0x1291325b9294b91e53a94b8abaa4a528dd14b3b522faa29524755) (br 80 (k 4 6 0x91b7c4e9627d06d4b99a58a64b5) (br 164 (k 4 7 0x11345d2b4a50b29c8da564851e546f293) (br 91 (k 0 0 0x0) (br 171 (k 6 15 0x37a5c9b2ac8f2168da2ecf29c1c48329d3790a2e95a36485594a4ea46ea2932d2aca723112954d3790a564ae2e898fc45d1b64af2a0a72516524d1265b) (k 4 6 0x485293271746ca9a8695a37bf253a9))))))
(br 89 (k 7 14 0x44c4de3690a569490585d241be4caf294cd571588df2d53a2d616a11434bd7b4a5230e666c6d9e9597768d8d12e992723999ab51fe949be162653aaf2126f8ff45c5092ab758a661f51725caf37d3a25caf85b2ca59174fd214d6fe4853526884dff6a25c7337d875455f5a485d2e9227252e92594a5090b6894a93312f17424df65c7c4dd1b4a48f528655a4a1a2aaa2952ad9) (br 74 (k 7 13 0x2244723c8593a5a894a6d0b1ad9e5babc4bd2b57e0423695aa3432568fab92146d2b2bf025ba4c9090b95acf491334da968591b4a489959594a6a652d69a4a7e5a555909694a66b1f0b3a2509358b4a25294263e23f095a5594e6aacb14347d51283672762ed9) (br 139 (br 54 (k 5 8 0x1fd710f4c119432d142c51fb79bf0516e51936679374155e81) (br 49 (k 5 11 0x65abc4ea52a72dc184df35a42899625192e6698277) (k 8 15 0x335132aa5ac8467a825c5623dcd45253732d5e42c8d4bd4e5ba042d6420e6b11ee6a196af092a72dd022715e24d9e4dd4e32c8328caf29cee6c8c41ac814983363689a5685ace77a48c1205961026b50d5e6c8ec50c6b57866ace3e9de92252a72177f8f83350258d1458dc5966c9145794224ca76588d9fd713054559ca1a49491ee3e2ce35abca10faa59434932c53c7d0229345575b24f0a74dd2614550505bcace77a48775093755ca75255e524ff4a4a78f9b259))) (k 5 9 0x8f93794ad45aa970b48cb2d54499d44a6caa9cd4a5)))))))
(br 101
(br 130
(k 7 13 0x2aa26f2742cb1aaf1bbcaa495a4f891139aace8b96795da42e3333256946d578b9276d89f5053354d6955ca0c6e6b590972bcdf8f9570fa5994230d048b171515529aa57338d91f2d2ab9dcdf51e2e4cc99c6c6b216a189d2436cb36484ecd5124dd1b44e93511512bc8b8b84e916a895f1759d53919172bca795a4f39)
(br 100 (br 82 (k 4 9 0x1469f04b9f46b45d826f946db12357956b3) (br 58 (k 6 11 0xa4942a91426d2a685a053f36c60acc999be37d57a98d2a08db1b4b33dcd42f250aa5359b90236c814e9ff5516765) (k 7 15 0x54ae2909027fa344e9b26095e5990365041644925089a2886f24d021244d5386f29d1229cd21411ecd6899466da7451b3c248e2a713a1ea248a33d1f29cab4a40a1f4a72046913a6794e450a844d3e6da7494a9c4ea4ccb35))) (br 95 (k 7 14 0x25c238faa30a324cb1365fe8d94b57d23a2a528b2524591722d824b850d15556cb6c252e0acf4911ca1a08468ea6b47c3aa12a1a2945ca9912870a0ea3293ecf9a9372a6aca1345aaaa4a28d933d0b524d4d548e0e3555263e95) (br 145 (br 80 (k 4 7 0xb32ba8b36c6d204514eaa92d254a5335) (k 7 15 0x4d459a54168ea9ad54a0da49492b45d217f8af8d89540a34274316b4811b4ea11a8911a94e44714a979564d94e54a1a5299a944aaad2a091b2051a5b1754d6d2a093522ca52428dbc88d38846aa529c899440c9cab3453288d42d022436352dfe2bcdf28303948468cab38d9bc4d66e504932de7b42d535153a37ca340d274d6522750b8da5c506d2045154a79a94aa2a26f2556b294a72ab)) (br 85 (k 7 15 0x23e85b7c0d29d33e6a52859cd545b489f50c24194a53e91abca3ea726a9ca6f330bbc266aacaa6a3a3e4ad1f9da1755040cfa9d37cc1938df305519584f9f4a12ce362ce1211379426420a159e929d3058913f79565094a4ca4d589566aa529552cd2b41) (k 7 13 0x9d1a5552a421c151a53a58cd44e9d484912a54a425335294fa9c9414a4a5d1d39bc90952d392350b5982a5414e94e85c5d271514e94f21aa8ff2bc0aa9d2c66a2a4ea529f5330cd2a6162a5b258a526f03f87b351d4a5515663653e54c2458a6636e4e94b7d4337))))))
(br 111 (k 7 12 0x16285c8c2ad629994f37216b50ab47e464858b2ad292a61689afc25d23538a158a162529325258a857e4eb6c509531a4b19191751ca2a6f234a57ed90af468a4c4c4ec0cb18754eaa2db42d6a40c8fa7444dd447e4690a17514255649d2347caf82b3c548da9093e2758b4a6164844eae29f42d269193b36494d8c6ccfd5105742c45ad91742d2748cd29d6d9211432347d56c9) (br 109 (br 95 (k 6 12 0xcf224a70528aa3a9f5172d63645894ad52e9316a58a84b48a70ce3992e45d9575328aa2649722d274aaaad9) (br 103 (k 7 13 0xb73b13a60a4cd905b9d8b51b44ea44c12a5263b9b227c6c4e87d609b21662cd6b3752d0522659aad238d9cca2a0a0d3274bd2946d179d9274a51b45d26234c96ca8ca99532ca9aca4cda9691c6d6a4684ea8f41554a1d2d5703) (k 7 15 0x13f46c9dc8c9aa84ab14e276360ea9d0949d8ee4514f052952e0ce9fa9d9a0778ba8253ace59d253b28546295556cb242ad293fd4e13e4394e93127ab9dc4e9fe53ced92b51565aadc505261a55315d3f4bd3a12e9385869589b20ae9d364b157c5f4bcee3248b48d052ad1e0cac92ad0522ca487264a5285ad53ec1))) (br 129 (k 6 9 0x51441d6c46a8b4b4ed1b1825793a5e42ce836928d238d88d6556547d3594ad4448a9d0545a494194a72ab) (k 8 15 0x2be168f95653b349304693e9551b645253b3649dccd2789823d7950e2e4ecaf9aa42a38d91f4ec57a76a5c8c93c4ccd91fa597e504bf468506928ba6ab59b94915266e1d4b1b31315e6ccdd924ecd9919492bd1f82c6d663fcaf4ec2a7375550548d5e8face1626685a262bd1f1524e99a75596362bca91d54652b2459a34548fe608a757947054d8931134f9dc950a5c6d395a87739a4e2765b1347766acd56cf)))))))
(br 188
(br 164
(br 148
(br 162 (k 5 11 0xc1049a3ec32fccf304a2564478b253e44ca1b64597a911bea95091b0f) (br 154 (br 155 (k 2 2 0x49d2b) (k 5 15 0x1a61836f5d55924c8933d476d8a9c9e06959592d6370f5f48d90343e4f5f)) (k 7 14 0x613052153c43947ab9435d14f306fb8d16a449bd50466ad522246ba3a999574b5609bf1b541574c237c81cdc055cd4134c328ea6d90d9458d7f575226495d3098212e6d90a9434efa508d35a85bd7d7d6495d206c9234b52866e192be942852d61f85060b6e549be81d8c40ec6bf96355f1b272fea393781a0b0eac963605591b69995665c9d0b9b83aacb032ca3ab6cbd16356db7275661f75)))
(br 103 (br 129 (k 6 12 0x8ea4e34d4b4ecd48ed057d23c93a3a8faac69a9693c6d45117a991e55a8b3902c9534152d2f5a9414bda721) (k 8 15 0x5793b054bccd26a3fd2f90a125ad4b8ba4e8e94149ca0acab8cd51d11d4496a64c163646d8622459324ab659214750585acc4d5212cc59a4e364d95624259c6c9b618ab135a5aba93c6d9685a7c11e853648296ab30b551a4e3620b1b26aa0a128ec3d3623687a3e8ec144760a87a8c2a6a32dc9f8dafc8290a4ec859626a90a4f1b11a5fd149d6189b9bcb5324ff85aa445cdf4de3aa0a6a8791d504a29ff358d91b13aba9828dab73521739938d349d0f979a51bea8d5c6fa1e42db)) (br 108 (k 7 15 0x5f70a58c6993b77b2a8b1722e7fcbca2c7c85a5f2743c34d0fa9ade1b72b8d8a33347f4be6e2f4b73345c5b6b3a5f651a89bd948a324bf33434e37656d4aa34cea54d37aa92f1be97cdc6d94697b4e8b1d26f4111d2eb2f6991d659bf09) (br 133 (k 7 12 0x32cd336d1b47d2f4dc36c6dc1656a58699570552e66514ab3fe5e9392f8fce497a574126e37dad6457e4392b50d1b50537829394fd2720b4546c69cddb6b3c741bebf2ccb530cc134d1e2655617da0b2c99b4e36595855d5551a66d9d5ff21) (br 143 (k 7 12 0x192b324c4adfea29564ad35a9a3629684d4c4e9231799b2d031174fd35136b1cad1623c65bfd1b2ac82a429d5992f4e56752d218189aa42ff1168f2ad7ad312140cd34e8d353b0c2fd593366a84a425155360d678e855cce0adf) (br 153 (k 7 15 0x1358d8ca39956cb40c45e6e55a36d31a6599beff242142692a5096599232cb3425827f9a61a71749dbe9d0ca698e643d2734d3a819fe7517a6099a5f882c8527659fc46c732ac84a429d6591b275a6415be890a2c5d092ad0f49d966f9214dcab699fea7) (k 5 11 0xc36d9be65a74475054e535beab284a1eab4dcff)))))))
(br 144 (br 155 (k 5 7 0x81d1c59596819be2f5a7331b6698d3ab95e54596cf) (br 127 (k 5 15 0x426b71f645a64995e5b9be65a2c49a3e65acc42caf659be9f10b49996db07511512bd) (k 7 14 0x15b2bd7347d032068364422e0a69b2c1825509505215125f6b24fe720b56794f0347d3232d1f84aac2ad9e6d882aa489424832a284aad9636c2694e41a6429225a69d10b2751f33d03a9903b795633cd3148cf1d84597aab1876f53881dbcab54d062a4abb3f228f))) (br 142 (br 132 (k 3 7 0xd947ccf334b164575) (k 6 15 0x12b40c37ad942ccf225b655f0645d03baa0aa91b28596236cca55af41b39133d05a2957714d4558b14e971a2d4569)) (k 8 13 0x12b5c491a2e40c7faa73393a7e207234ac9bc5d1fa8ad22666dc9d1748cb11ff1faccd46da2e36eb24ac6dd66e2b4971a8d1447cd9c293f1b69791e8b2755260d9f4beba34c54afc599529ad2c678a9575b2db20847954b2afa47cd92290b851237f8c329d1e55af467a3ead94e36d4b165973558865654a9df4b2afb992a497d75356684de2e87a46959b6591966dab65393a67aa45ce66a8ab73582ce4153338ba6eae8bf2c59195a7e2bb239c859953232e717266adc9e6b09))))
(br 194
(br 164
(br 108 (k 7 14 0x40c959ba8b174ed0f47d2714f45d1e4ea361fd439b8c90c2aea3c6999ebe99a64d0caea850a8f93726edf5ad5daa8a10df85afccd56d1fa2c7443cd3285b6518a745d5d1fcc15d57e34e8a43c8d4aca4879a709) (br 148 (k 6 12 0x17d14347d0a52a6ac92345fa84a1a3e50ad450caedf4c9368932757d50b4c40d1e37cb55995d42cb5508d34ed0342e87370a9648b51be5aa4c7f29d1e0c93e852ae96adb2fd2f1fd425663f0f) (br 133 (k 7 12 0x4dc9793b5f6bb5526ea99bea7d2c27592a597e6995d558615949d7fa37211be2ad1b90c1545156b898246d372e260d94c2a28d31a657d9472304a929eb5aba6f98365268991f4395776a166d32ac208d6a5946909b6c92853b1d) (br 103 (br 178 (k 6 11 0x544c11fca343caf46c8dc0c32a2e264593266a4dd2f90a72829b49796b53d512fe6a9ca1c3fe6a82a7371) (k 7 15 0x13948484cbc9ca124dd272d72faa91b4796ba19669d1432768f4eaab472728486996a8f22eb5a13552d7432cd3b4ee0c45c992d6864d45ae876fd084ed0f2e50f063590523a9d3e967b51a68da12324ab34c97c150f4e91b3e88ba129daad6c9793b37842416b31f0a7c7d173fc61a2f1b9aa1290e344d53b4dd538b91782a8687a3e8da8a47d2f84a4351)) (k 7 13 0x4acce91737eaa37e869d16f50ed6ae90f6faac6d9a66fcdcff2429c8df20a90a4c8797f0923a90a72dfd94c234ccb30c7229e84b4cdf30c9a2373548509c695346d45a8861903484df425a6ab514ff538a5aea90a0acb3fc97aeaac92a82a42d329682b7d3b1f)))))
(br 142 (k 4 9 0x19e4c952ada7464d94649530b2c48f9b309) (br 162 (k 4 6 0x8d285625f53a48d594edb339) (br 144 (k 7 13 0x2169d6347fafb650a94253a2b254a768e2bccb8589d5bcff32e3e565354171a4dc41426a258ea44dcff634b11a6829b661a75323fcb14dc9ca469d26ba913758b1a4eda4d247e12711057fa6a272ffb29392475958aa233d512c66e5912f8591749d2f50d0b6373227752666a2b49525461391) (br 132 (k 4 8 0x2754b4dd5b2c48b99f5147cd9) (k 7 15 0x7fc7c48d2f858af2468297aacc2f1a4bc254e2d49430b19f5b4e93543cdf26e9aaaf1712b5a9866fa5e4dd2f8b97b0bb2895a2e91c2c5e99f5b5956237cc933c50b2c81996ab23c97d6c8ba56ff8f8aec8db3395c44d66e596de47d352e2b13654226f3926ba9624c9364b25a72351))))))
(br 200
(br 164
(br 108
(k 7 15 0xb8a5f7527697d15552c6d4a56878d343ea234d732ee9dc3eea2ee9dd057314269d971a0c365256faa2ca425f9d684ca42869992b3286d22cd672673207f40c875c77edf26f6b13f666deadd0509aa8b2a1737ae86fa82b5d555d1d49b4276a24e42a3c7512b2cede49a74b296542a173746f4a15197a52d3142a1ade85cde8b1d)
(br 133
(k 7 13 0x5556515599a6e978cb34e57452ba6f8cf32e6e2ccb52f4c130d4b33e765964f1d23abab1a17e55d54b5295052962cf655571ba50f8bf2acb54388ba8355414a56944eaa375576ae2cf65254a1c14a536c840bfa0a8453d63a0a1d37b28c0a76b1d0537baa8b29)
(br 148
(br 162 (k 4 5 0xd329e5393353ece0a5430f) (k 7 15 0x1432cd672848794e4dcbf5050f438511c8a1a15122c721544551d4da224750a4b550d9464a6e878df1c9a63694150a94950752853b2377f2aea9aee9de348192b63a091758c9ddfe6e36ca119f6787dd453e4e69a6e29cb553d6716aa187cd434d0f4dd21b2b5ace92b1d))
(br 83 (br 71 (k 2 2 0x34d03) (k 7 15 0x52c90a4f431fe2acaccdcff724aaaae84a429d1accca18698d6679713a4ce6e7fe0d8d171a189ad0e6690d944851d67956a29ff5b212a1a67510eac6aca25e8ba769ba8aa1c0cdf3fe66426a26b1339b9fe59)) (br 103 (br 153 (k 7 15 0x22f35153214249797e3fd3789a360eb412aab2d4cff4be421931b4bd130c92d6cabeaab2182acc84a8a7f8c90a93370ecdae641c14d32fd662321281a6a93a1e20b1b52d092fd2f40c2de827fa2e81a5f2117f275991c10eb8a5eb340eca46f1a556a25924e879214e95649e8b6726a97a8a4d63687a4e555ad685054be4343) (br 173 (k 5 13 0xaab4a82acb214250f26b1d1039a88ecd6871b5147fc9d3b15f2f) (br 168 (k 4 7 0x8dcd48da8aa1a771d2768ea5f0925f21) (k 7 15 0xa1a065054349d358ded48d9099792f90e848991d8da4e8485aaae84d55ad67575416429d14346e6a46e6e1b5719d9fe53cc397a2e26a97912d343e8a52e8246cdf4bd0f828bfac6aacdd274be43652822bca996a61c6e6a4d55350e2e5065e9da138d0d355e6e97a2618257cd64e287355963645cff49c81cbd439092f82a1383)))) (k 6 11 0x342599844c99260a436526a84a4351061659fe415be698d34bcff90a129d142415134e9a65f9fe751be7f96621282b2cdf4e9fc698cb4ea067f8d35f9be89))))))
(br 108 (k 5 10 0x15d1fe93a553f27c9b88f4dedec1ab68493ab4aa31d) (br 133 (k 5 9 0xa91331d31254d157109d634a1a5fb96489dd48bd32d1254d532124759) (br 153 (br 144 (k 5 10 0x2250314e44b1aa88891053a25e9d4dcffd497ac913aa91a622f7d1573565ae309) (br 162 (k 4 6 0x1595c5511518ba7e87a5709) (k 6 15 0x4fe6ea9aa464952a98ab055b2cdf939a691d4eb213ac92a559d48b2af7597fcd5716244ad562a4b19b8d37f84fcd455a553f4acff4ec242ae6a9ba1351))) (br 103 (k 7 15 0x4851d0af13a9ac0c4eee42653ac6e6642c9135d4b32a2aa57162440d819aa6e97da448d13548ab963179d93f09093cd53745d969da8b59123117ccd044e91f1d64b120899a92f90a16d245c9f48612a2d44475179a893a64596e49bb254b4be42242c96e68224f3545eb365) (k 4 8 0x8b2649d9aa8b69624092ab23c9d9a88b09))))))
(br 206
(br 164
(br 148
(br 162 (k 4 7 0x10347c8fbe89d50c3c50afad3) (br 154 (k 5 9 0x604ace348dd95515d4d31678786169df487a9eb5a2f371678797e69afa45e6ea1) (br 74 (k 3 4 0xa0b4d8d23f0f) (br 82 (k 5 9 0x6fa9ec914f45d933713764b0f5d26e69a8436e1f7d22eaeaa35f1810de60c9d774eeeb41) (br 66 (k 4 5 0x90b249ba2ea15f4bba9e93a4341) (br 218 (k 5 10 0x43d8d0db87890dde564863b6509bb36afb257d5057747eca55) (k 7 15 0xc934c6491b0f284634ff4ee6741053a9e8bcdd92508bac3efa142c32ead32eacba08db2fcd3336be751b6908a119acb3fc36942d3142db3a8d422f3764937474ca0eac9af8659d51da09146491a50a823248d284699ff413a95487f54dcabebea83c5)))))))
(br 108
(k 6 12 0x25f455544bc69c5d0f49eca2c693a17653feba4a8aead31747d27a292f576ab392eaaad0437d1eccafa3066e22e362fa28afc8d28442aa2be9895f75ad3a28df0cd9bdad09506ab1d)
(br 133
(br 144 (k 6 10 0x19e6f982b516a3feaabf2aad2951abb2450539beb4c55eaa3056f46c87b2d2c596a632cc334d3a558bbccd2bbe97d50d1d8dc14504ea4292a6d) (k 7 15 0x267554ed1f4bc57aaeb19b669cad1b16a4decac689bd95a5aea8a516962beb1acb174cc237435daa8117655555758d718b953334bc699b72b82ce49ba5e95d0420a4aaaaa29d76a3092b4dd39d0869c5c9ca5693b7cb1d3d6bb2aa31d))
(br 143 (k 7 13 0x7f8df33cc332d7e33cbf5ad5495a5e8e933545579ab4c4ad7e4e50966ab2212d333e5f5f25e9d93b4be122d7535bd458e9174be434b0aca556719e93afe6a848cb34e3b0f19659aca8b9173fc65932699875395abe34cbf4acc39781cb2dbf30e761be6599261a7430e84666faaaaea899a95558d2b51d434be421a72b4ee3b05) (br 103 (br 142 (k 6 12 0x11b2375b65c8b848efd57c39be84e844dd1b3ae0c5054f3ad1caaa8a82a24828c12293207c6d5c4c234c6d28cc11a4993a9136526aaaa8aa194597a422ae7351) (br 144 (k 6 12 0x16b3ad048b89d6368297d541d74a0b2653690e1a88ab3887aa8bf42d942aabaa7565a08874265eb523629cdf30d0e5974a166af05) (br 147 (k 5 10 0x2bd3b58cff0b530c6dc39656fa9e43e673550499ab709) (br 141 (k 4 7 0x99a96b2d04606828b9056193b2a56b3516709) (k 6 15 0x2661a659d2cc340ccb286db9cc5d3b267411fe28264a0a9d3fd375162f350d38bc244df5e3ba26a0a132f25e5489aa832f819b70f))))) (k 7 15 0x6999660d9461a8659a066fb1a61152609a6819fe7522e9dd44a08358fa59c14a12ac95c3d962570f2d5056f9fe197172552b46d0f485a634d829d09d6589d2ad6e5e9825fa067f99a415be891214bd0f4e91d43d564d52f4ad216fc874266e7f94337c90b4c819be6b08c591529b9f4ff9993343d09484425571d516a2a7))))))
(br 80 (k 6 13 0x4144266ab889a8eb3951d7ab128e20a65ce509999529d02760aa9117706cacd574bd0555eac672576a2b8a3b0b0cd2a4b19ca12d9) (br 68 (k 7 15 0xd92c55112b54c146495335067c9d1726693c7e6a48cdba2d656919e668c597a91b4cdb29693a6b7f17a57cdc9a84eccccf42f262ad372db2eb26649d54442aeea5c2cabc7d925bcff1feb7d6c4ea0c954dcc996f4dcb6cbd4937275523fc97a86cf19e9d26e97a56b15451fb4c8410b7d9093351ccf9aa3a4d495008d333d1b09) (br 44 (br 212 (k 5 9 0x13941509484c126a4d521306a2589b337137a8a049a935304c9b29b2ff) (br 168 (k 3 4 0x265094dd45) (br 108 (k 3 7 0x5f52a54abb395c509) (br 198 (k 5 9 0xd37fce47fb62e0b02ccc8509135acb32c48cf9cd4d41) (k 6 15 0x9bd65b11579cf0447d0f4deb3352f4e0e6499242c9625714744c9934108f4de42a0a8a1a62897e82bfc4599a8f4de72c49394cac509))))) (k 8 15 0x565711354eeb220685a3f959cb12b4a129d342c4a82849354ee34324b4a053b650cf594a742d1f12a6ddbc40abb459c96523ec4ce545476d2324b8a66b27526a5eac4206952a5659cad2aca12d9382cc9525e8d9aea062acff0a9a3a67370eaac939bea74559fe4ee34b19095d66521a8854c5c32d3a58c860a2fb218492132d372757d242b8882aebfcc1a0893dbd378e9594249ce844e74284df4a8e640a6724ca12ff342acacaa8cde6ba9)))))
(br 212
(br 164
(br 148 (k 7 11 0x14f42b249097eb525464a946496b352ba16aa11b45a9437db29571b4a168d8dba8b59ab4c214954d6ce26b675a91a294b516b3550a3f0f1928e8c95f43d1b6b525ea1d78b1a2e93a17755951da1a6b37242aeb32c4b1a574b199399163a196650e36cb41) (br 127 (k 6 11 0x26a9da4e59636cf12124da65392746cb34859e6f9533313569a369d9971f0b5d557590a830b1559c992d9) (br 155 (k 7 15 0x4bd4769467c142969dd55a54159f1d084d1eaa5ad7575059aab1d67a836528e90a13512c669642a08a3df575686125052146e0b3303f9566dd54954163a29f174bd1d49e730b286aaa1219b5525e858eb64a3aa335) (br 141 (k 6 14 0xd32fcc326a9da4e266aca3a4cf03354853b49e8620a9dccd6f2875159b3c5f58d5d6430b13b49e6a84c7cd9) (br 85 (k 7 13 0x282aeab2b8d558d2948fa4e99a83655d490aea6dc144fd059091d9c9659a95b5964e4853b49e161a7354150942ca1c3c59e8e82c8666335592fd05485098fdf45f48fc7505565ad4d5754eb6a555754d71a4d4aec76ca486a399) (br 78 (k 7 15 0x10523a82da5590db9ca83652138d5d433ca142e726caaa51d5b9a93934d0542d4143e6650535939055663e2aeb590e42b2447cd2148db43ad57527e69c16422d6137d24e99a82ac85a9a636c86fa9c88ea664fcd390df60a4849cc175a1a739506ca34db54871aba93343d1d49d1f9aa13a72ca8eb1aba89ab4ab2d0490a6a9cad499426fb99) (k 4 8 0x59482a172f425410a8b7e1667a072147d27)))))))
(br 127 (k 6 14 0x49d234cd1f23f174fcd08b24292345d2f9cb3244ad2ac8c9b8c8447e430542499a1691a5e939b6273572bccb90d04b2a8e37cada26d399a3f35) (br 155 (k 6 13 0x1652f62e5459f3652f5a6ba81a7f394244fe826cad31d196578d0a8303a39034e947588aead7412c55999aa321276b28bbda55f5ed9957581596a220658c85414268f35) (br 183 (k 6 11 0x2d31d2f55927e64ab321243394248ea0640cdb32e429d0215928296b214eaa284a3a8122e4e5474be468fa4e8496949d098e86999e81d6c81a9e828f) (br 71 (k 4 6 0x1212a4951865896556d9e8fa16ab) (br 64 (k 5 9 0x4850913aa8acb394750b19223e9d9c8b2a3f399aa3a84ae2276b37d) (k 7 15 0x47509089215924e60a5aa13212129cb43352424268e42497a4265d455b5959e0cf32cd389a4693cd53f272acc8666484bd85847e6a85abb391128290a9cc85715649aabb09be89aa76952cc42c952cd968fc8485a3ebd19edbd392147509212648d4c15a44851dc5a128928732ab)))))))
(br 218
(br 164
(br 143 (k 7 12 0x25f35484b525e30ccb42d7e13bbea16cf5ad54ba9179a9173fd1d4e521426aa3fd094754fbeb4c8d8d3668d3b3955908a7b4ccf97d7c1b3ad6691db385eca6eb0f0c92a4994e8993a9715a55146c87a565493345302a7c851dd388db4cff37c25517699869d33cde33e1634e7f05) (br 103 (br 89 (k 6 12 0x4aa74cd272264a9aab1a5551d84ad45958d5aaea47539aa9033a94a334a92be6ac92d685a3659d130eb213b9296c91b81b4c49a6abf2e2aaa42a2a3a476729792f46e6b05) (br 161 (k 7 15 0x13949d294746fa4e8da1e6c95e23ac943e061f177296fa9aa8ab2aeac68148d91b6d89e5d55590a0a5f8df102d340d274784d63a7fa4f7d1ffa16655d6046a335053ed5c4191b64ad2afa6e46e0a40e1e5fa1c9a903b2abaa28b5a6694cd702415471569b43eea6d26a97a769c9358ea4f71) (k 7 14 0x2ac55b4c93a2edb28b0324f0b4ec485294ddbe3faae9399325293dd6364751b4d5a634c2a682b581a3c8d9be69a4e818c332c7fc4c8bc0c93c2d3bb39ac5d6366f9a693a0620a69cd481aacff16a52aca9aca6ce7d27697a824be6a26a82cbe1e266619be57cd54557541939374ed2f2af358e92f4dc9ca5e999fe9ba0a5fa1c8ee9499a6f57909174752134e1355))) (br 108 (k 6 9 0x4ed2f26f2728a64b1b1743cc4aeaa2ca44ad0fcc98dbad044beeaa2aab0921e9b9a65bd3754d09aa8aed55093a93734e8b1d) (br 83 (k 6 14 0x13b4a469c2c36cc3558d33053a9ba8a7f90330cd3948bf304c385d0c659b66f9a56992b4d50f4bc84c8490a129dccd27558db37d1e37e43a13479b9fea2869a746596a5e97e69cdd453fe1755) (br 148 (k 6 15 0x625752ea34cdec6a948525499a2f3506fa861e30d1411d51535a19675716ab294aa2a6aa16d8bf5d53743d0e2fcb34a843d0d4650e429310a4aa8a9a9267f1be4752b58d89b2b1a58d37baa8b0b) (k 8 15 0x9aaab652cca1105b28e469934aaaea90e34a1d44909052ad3743d9632d92609fe2dd2125da64d4a2a1e55c15be9d1666090f284c94e890adc93698c943cd36197e10f61a75454de067f9d45f88e3e9661f48b10ad316a64b7d3a7f1a60c290a12cb324c14ea067f8b35f9be8926e69b46bb9374d8cb15164b7cc32ca4aaeaaaafcb52ae36b4e4231abeb4d452fac4acb5519669cde72166d32fc69b0c2a4dea09416193746d753eb2c8e8ab90b7e0b0b))))))
(br 80 (k 6 13 0x20611b99859268fce5094741d49d3651f9ca3ab4a12a90beb430b3667284d75712724c94164912c0ae2a8a12668bea6f51589398fcd4bd) (br 68 (k 6 11 0x189214a93248110b5471221695cc8556c9631d141649533519e50545999b2a8c2445e6a4d48d849b3691659a90a82aeac6858955056353220adf53c67d76d2549811965509495214754761321) (br 168 (k 0 0 0x0) (br 56 (br 108 (k 4 7 0x32a5751fbeacb39474bd) (k 7 15 0x1d59ead935b2b1a19f216649519f354e8686666b6f47d53935588c69623a933210ea598729557616275991a6ff5163f395c44e93567a3e2493b5951f9ca8b69199575359ca3ac912167a3e47ccf4d5622428faaf1a33d3b09)) (k 6 15 0x309b26548d4156540895cc8d9548d9aece51d16f5951f9c963352ca6cda5710ea4e9626cc2454c9d596d284864a7509ccafb21))))))
(br 224
(br 164
(br 148 (k 6 10 0x87e04bee3559046ece8fa1c6d25ed6a861f6510f4acc1d8f32d692f5fcd9c697d59e42634c3410274cfbed9d1f878ae8530f5f54345) (br 108 (k 6 12 0x1ff652deaed5447da685ae6aaa4f4508bb1aaea272f4ada6aaa1f0950445c8fb2ae2ccb02d6afa192509a7554ea365950b47c97b4e8b1d) (br 78 (br 103 (k 6 15 0x4e49aac6a2a7285a1e4e5418e859b6c9593a3e32575414b59087c255479aa3e99a7282893d553990d5cba8caa292a505394760a20b75909b464aaa3268248545474db4e5358291f46e1e8721f09) (k 7 14 0x4ad35426aa9ddf5433fc143412429c9530543d96242bea3650b2d92609fe2cc954e521698649a64acd4649a687c15bf3328a34e3a20acb304d39095552e730b099c1482a8f0f6596645d095b96a0c96fc152140d8632cff60859c14954e521285a71f)) (br 58 (k 7 14 0x819a63e93ba19b659b3c87a0b1f42c40d272777d6794e8fa3c85893b3d1d47d0ba988bd4d0542d1dbea044cd3b1b72149d9e2729ab4d3b4accb8f9415d5554e616ff06997f174752767899e856523d4e32ccf2964a99abeaaa82b4c69a069728432e770f22e61af6bf8fa1745) (k 8 15 0x1211056997e6592637cc332cd71f14b5553b9ca82266422f4bf32cfe60c2c8d9334be42a2a82829453fd6334e72cf09955ae27f90f4168aa711d41535368938d3598d3306ceaab3c8ea0a4991d64a731f09982905a0aab0b2aaa7d28cf23aaadc4829b7121a6659be4152149c7c90a8a59555516728285aa1e499ab3c9aa764d52156563b7933a29fea72429ca8a19f4582c2ca29339ac274261296649a69ca8212745cc0c6cff9a8ff9ca12cf181d290f24e6a9ca131f109485414ed56e19097fa9c2aac0e96430b30e347fa066f8a0a5ea1a9446e66a0a9e8bcd54526a97c151d2ab096789aa12ff266b28b3450d367a3d4e2668bad7550c2489526fc1455eaaba97753e0b2119681c74b4afa8eb1abaaab098f8216ca4aaaa82aeb2151433e0aa0c761689)))))
(br 162 (k 5 11 0x2462cd65711038fa6650a162bb2347d276c8a14ece4b10cb6cafeadc746199e5892b4fdb309) (br 127 (k 6 11 0x2473347c8b8cf42cea47ccf308a12553a6cce57113a9ac249ca0a9ad046d8dbad9595a539424e234cdf33c58b6d064e5094a8db53867a1493272bd89844a4759282c9425394ad9721) (br 183 (k 7 13 0x49d1747d231b623cea48cc255d1f5944a9c48fa853a275656cce42cad8b02cf9c9b2a3da5710cf51e6b0911765afe4d50f207274ad3a565095591f4119e85a3e58a46848c14fd09559651d4ca40c8299281952cb36d3a56c8944d1f21) (k 8 15 0x9ad05a160438a12dcc8448e435909ce366685a3e4cd1f42d12227214753528571b29591a682a1291c851d505622ba6992b396c91d5a4679a691c85091522f8d94252a4ecd98990490a127126ab4a12a14e89ce34b8d942f8e24a99650a74255652f67284b64cb5309d42c619ca12bea3a811626c851d9e509b285d4e2636433cc3a9c4c5219e69a3e85d4cbe1628f9b3530a94e9b39941885a3e6cd4d2a4254e8f02277d4cc8581ccb12b8ad21124ca47214d6b21973333d1f8489d42c84b3e72ab)))))
(br 164
(br 143
(br 105 (br 148 (k 2 3 0xb2a8b5f) (k 7 15 0x2ab1742caab1b2f51c5165e7f97eb199b652d2ad899d14ff45d4f66917b3ab2978cf45d7f3517145e669f85bc5d87332c0cce562cd592254f4ad179ac1440cbd619056f897a96bfd14a5dbd538b92f4d69f1d2364cdfe5969e556ae5f5a55d4db212568e94b5d55957d1d6365f09)) (k 7 14 0x64a74a743c186cd59d5952e1e9096952d2164854e660a62ea7d14beb02a7c84b4a3630ea73582b2ca9a96b7a168d95694afc57a1e43d864855343e068591e0e73343d03558ab43d03a2861a665acd503485098d90f94b3cba99a485925557ea290b28b3ba596b5649ad4d2b51d3b878cd2fcab0ab659933b50cc342ca2cfd2116f61aa6a1b4335829034ee52df0aab4733599b246d2765a162bd9eff))
(br 179
(br 108 (k 5 11 0x8ea1e698d3332c994a83652543250f2fd6f4be3a9c9ff5510f94dd469a5345) (br 133 (k 6 14 0x14b50487b292a5a8df16a8769557aa955ba965695555f60b214ec99a7e97d1428a9d5964e9dc742c664dd51da091dafa8b29) (br 103 (br 148 (k 4 6 0x69d7c36aaf0f0ff49d634eeeb41) (br 127 (k 2 3 0x1214ed27) (br 162 (k 4 10 0x10556d4b99a5e5fc5c9aa5f1d4ed27) (br 169 (k 5 15 0x34b0552e672150d2f4ece4a77414251343ca0c9c82aa245d4fb2c742be4e899515963b35) (k 6 11 0xd340d272ea9a94b4ecdb5a8af829274be1e4bd216991d1a665c852fd38b543cd35d505cca748e93390a5e26a9d5d4c16664eab))))) (k 6 12 0x6491b44e0a4fd5687b2cd31458ba1e93b7c53d7d2fdc9626caa296a2eb8d51d636994f4d4a7a369995e6f99637caf69a747f8788ba1e4ed776dd123fdd68329))))
(br 161
(br 173
(k 7 14 0x16557494a6b7d5c4594d9cca53750ea5391d448bab3d3aa893985a53ad19954cffaaa8b8111b9aa7290e345591b42cab6791b5795557d41415b620acf36d86484db40da7d32129ca3aa294a5aaea5d5718288e95ecf51e6a94f3481b0e82abe87956213212f5036992f42d39485274a5b6485454a5276f88bb3d0b4cd2961f1c4a68a5ab1aba91b4bd1d4a66a26a97b3d0b1a66fcce0ba3)
(br 185 (k 6 9 0x3fc6f98681ccc6f9b69d147636ea9aa8b291b66f92a52aeaa2b644ad216f9ff0b252575ad8e91d26aa2ca50f49eae4d545575695d5813691d49ee2cf) (br 170 (br 221 (k 5 9 0x37cff30cb79274392763517abae2cf1863fd9f3327290c2c5f565685718ea72d9) (k 7 15 0x22f4719e9d60d8d1175c59f6526ea2d445d5814e999716ca4e521d08ffc6ccc8ea7290c2c595c52d6aee85718ea72d92eac0b42c68b8b3ecaa8855aaecf998c3858d0ae2ccc75096cf4c4cf1a3a9124eaa25bc4dccca0ad699aa2875c59e0c94eaa37d60d775d581634a15c616342b8c74ff4e5b3cd1fe55d7167947c6aca272cfa88c32d6cf99899b3cbd30e162cab8b331d425b3c7)) (br 215 (k 6 13 0x33685d8d4b5a57143c879a152d718ea52a0d94b7957a395999a533529687ad34513567a8e5d57d99c1458d8d949a6b4a1ea58df848ccae31d4a541b2929a28b2adecf4a5339a8b2b3d0b4ce0b97) (br 221 (k 6 12 0x1635a54b4257143ca0ad36521ea395943e6694cd49ba96b4a1f4513567a8e33e170514763652b4a1ea5a1223b374e54b50569b294b5a50fa288d9658ea2ecf4a5339a89ab3d0b2eab8cce0b97) (br 227 (k 6 10 0x15681b24b33345956a4d5656493346e0a40e1ecf126539034848edc55767a5251494dd5b2d310551565679058589acdcb2d06525d5b2db12959682b4a1e4a5339a8bac2d514ce0ac3) (br 230 (k 6 11 0x286c7295a50f52c6caa30921699aa284a53452d48ea8e99a533515357d59bea6a72547546ea546e305) (k 8 15 0xd090fccae31d4a54121699aa284a534518d94ad494b1ab1a96b4a12b8a1f7523a8ba8e5666694cd468583544979b76567935a38c333e17051594eaa258cb1a76bbe3652b4a968795184854f421837ddcb32b8c749bad7292c741b2850c750b5453342529a285963a8bb0645e8ecf4a5339a8ba9fea8b065f68eb2b3c4e5756fc2cd0ae33382e5c415926689b20c4d9178da8cab2bea5a1ea2c0c519570b679292ead917155e2e4e52981a42cf698afca5391a6b8c754514767a5335217056d8d0acacf544a0ca53342d87d3))))))))
(br 170
(br 108 (k 5 9 0x42d3343d271be99d957d26ea296f4dd456f86fcdc97a76d63336f2df45aec74a9d0509) (br 133 (k 6 10 0x12b4bc4beba58d458ba4f393034130682a6e9fa829da4f1d0c333d3a3a875c6aa22ad0e5949f9a78dd28beb0245a74d0bfc75546af21) (br 103 (k 7 12 0x4ed454e5372829accc514778b90f2f42497a6e6051dd2b2e40d0e546ae84c848294121e5e99c3cb7956a99fe2757554497a828e8e47fadfa523a97a1d095c75e2676f2ad5369571424ffb9c4c5d5899987fccf1acb909ad933505735c6cb27) (br 83 (k 6 13 0x1332673723c4eaac4cd3b993fd45342e2a6ecc9ff8326e97afe959996052f695a199dbcb78b2479337fe3490a1e2ad7f4dcff5c667652769aa667fa8b5b1565fa6eb7a8b51) (k 6 15 0x26addafe90d947fe34a2a6b51226a2a82baa424fd0f6599232d822d4c96f9fe43d2169a7449d5334d3aa2a6e54d454de067f9d42cda65e9826692144d3b49d965f9fc9aa8a849a6819fe5f9be89)))))
(br 80 (k 7 13 0x32cbf30d033fcd308b245455290a34e6a16a9aa8baf28d26224a93a92f3fca46596a6f9fe5b9926984296a9aa8adb1b68728e529d093d9529504b2c775e5954a52e8a6bc14a823eb2cdf82c2c27c9b93ab307f4bf5f2950469c76ca334bfa28d7ca6ead9) (br 89 (br 108 (k 5 10 0x11d0096ca658ea52d316f0258ed95a64aaeb695044aa8abf2528eaeac9) (br 148 (k 6 12 0x34c324723737d665893694143d945f9a6a52541c90e5dd814ed63324c0a769bdccd3baad44ada69bcd545) (k 7 15 0xc33421fea2dc464c748ea4e97c8497c1539b2893a2e30e3735424bac871a1414ef47635c539296a7e35bb1fe9793b8b9355053b8ddfc8da5e93dce664bc61a0b1b25e5fc7521a8b3c5aa0a2d5053a9055ba761569db3cff2dcdf1453b95ed330482b0e6630cbab3ea29d14bb28c345d4f9c965a0aba2e255d963a4a8af52a8aba93952c25d5ed315e67934c92fcc336d3b24c276665063669b2e0b0b))) (k 7 15 0x36c8b58d3b0db27ca940e3a4bd03908c355d038b935545454dd3b8da4ecf206505b6be93bc491bba90f49d1b9aa8b291174decaa088794941828a09a697c85374a6ea19f05504a7a2f658e917a2c2c0c16d93e81c752b49d174a541b292a1a729baa8ad9)))))))
(br 80
(br 132 (k 4 9 0x27d624ecd48147ca9574d9) (k 7 15 0x16585aa28f85558865a751f1be66b655216a828b54e9279919b1f4090b33423cead9ae84b916555ece48fda57108bce6a24e63e1a69d3fd515c667352ba9ac742f4756f5651569ad4672192a94e84ccd4bd5c5620419caa571665b341))
(br 68
(br 144 (br 132 (k 4 6 0x37ccf21456666a8b2c58ad2a8d5d1f) (br 180 (k 6 14 0x10ec0bfc2471729cdfd0aead2885cc999c6b3c67a7427edf45d4fa3ac458a6edeaeac6d44a99ff1f) (br 84 (k 0 0 0x0) (k 7 15 0x33ccd16bcc882a6b65658cb428d3578b129d7a32cbd09d559443dc08ccb638bb98cb8f8ff23cab0ead326737d28cb604af2f51f4386fa9e1ee06475923e85aea59575409932dcd336d3a23e550d4752158bbe8699b69d064cd26a678b2858ff8f954228fa4ca2e6f99b052aed2b163ea1732c9)))) (k 7 12 0x1272668399204a9324479525e93a5882af129520455d76a31d20a5059254cd42d76f45c8bcde6b6924e49d1748caf34d0f0d3558cb34d0fa99ff331536599e7fc7e6a47d0f49d23a2d64574a9a0aa22a23d266679a6299aa3b09))
(br 56
(br 108
(k 4 7 0xff4dd7a5f6ba4ece51d)
(br 132 (k 5 8 0x242cf29d1f1d421475908cb30c973052a37ccf9aac425d966f9354859e9d) (br 100 (k 4 7 0xbd4d4575578d415715051d) (br 180 (k 5 11 0x204eac68cf4e86958865d4cff8fc844e9624913224c75450af9aaba4d6ca5163f39) (br 172 (k 6 12 0x6da547f8af67a3f35162bd04eabc5f98643c7e4282a8aa08af47e6a990cb9097a9a9358f8c590e91c86164906c599b2bfe42372cabfc95666729a84ba6ab139902c6a8a59) (br 184 (k 2 2 0x16321) (br 160 (k 5 10 0x1bd12e69ac58d2429aa7437b7d63642aea6a2cb3c636424aa64c1) (br 142 (k 0 0 0x0) (k 7 15 0x2757d2424997a2f5653090b3a84097b651d54e4847566445d2f90d959e12385aaccfc683ac84bd1164292e9558895bfe3e27695042f1717b2b1abe917ab8d8cce47214ece44ccc337cb2ec5cd6348599fa16e6430513a274af0cf37c59762ccb2d3a7fcccccd6c7fc7e73350b15eabacc93b45)))))))))
(k 7 15 0xccc853942ccca3a9aae365132b136485aa25463e4e499589b247cb13652a064c153a3c9ca0ab884cab35390a3aa8a044853567939a8867d95099991d858bd4d5892656228eada134140ca94e5516ccdc636b2d8aeab8b324c8deba2dcb6321133b2e6672849215c599265099a90b5c682485351a69be650526589589396cbfc505716ca1254ab29ca0b45))))))))))))))))
  · exact (br 92
(br 111
(br 135
(k 7 11 0x2f6ee27e6eab8d99598f3b13181a9245450e2a59db2979a8979db0c0ee972ec545154b8f29f9a854cd5879d8afa869761d6781b3c98ad25d9316c8a8a9ea1a77354962a67bfc1dd8763d279a86f4551f6388f2ed1531e5723)
(br 100
(br 129 (k 4 7 0x47d153fc13f831ed152052ecf) (k 6 15 0x224bb09ecf0348e47b67a2a448a55d8f2518266108d6289f4879aa565322a694ea7c27cad678ad44a0445d235d9128a9178fa2c8b852c2d1547d3a2948f27c9d14d12bd))
(br 105 (k 6 11 0x11f55c339767b1bd5f27a5da1c2672b1165f936ad475624e845a95231dc1ed4a3b93ab35dc5c2cd762064aac4a556bfc8b91755c8f95897569770b) (br 95 (k 6 12 0xdfd45972578315a6cdbd3d2568ec5456c7c528f654aec56a3a5da5649d524fd2763c2c164ad58845ab51d44843c8ca55dc5c8a9622c5178e8963395ac3) (br 80 (br 145 (k 6 11 0x19c9d4550b09db0a2a4694a23f35234a5929044d5556ca2a4ea166514a8acf46c88f1fe7a3653a30c878aa172b117469020f54abb) (k 6 15 0xdf2b16418f514f5feaba4e85a2ebb2a29989a9e9629f09f9ca5c45d769d899ac53f372622a459c5d0b5d846aed0b4fd7c9f92e59a2b551762ed3f4b)) (br 145 (k 6 12 0x9e912599b245aa422c8f33a3ab117622c7a9c88b4a8a6a523a5da7410ca51fcd947d16ad06d6c8fe6789d8e8d947ccf4551d2ccce60d572f55a970b22ce5679) (br 60 (k 4 6 0x4e42c89d42c8d4fcb52b) (k 7 15 0x19e99a2a9f1334ea7f1d0d98b99f391392b52e15a95cf54915a97528974284393e44a953f33c52a5c4bc2cff1fe5b929515942b53b3347cd99a9614447d1fe88d548fa16679124ea06a521444ae23fc94618b226a88d55855263a56852a75534e53e9732865494446e229a948513553692569352163a4fa5cdf2d))))))))
(br 127
(br 139
(br 103 (k 3 5 0x5faa4b340d3f) (br 108 (k 5 11 0x5bb4ca1528da31ca39197f3924621ca152982bb4acad) (br 143 (k 4 9 0x2fd4a2fe4659aec5fb04bb98303246c718ed3) (br 88 (k 5 10 0xc5a7e3d8da674ac4ea7cad09f528d3598c75be46bb20a5faa2b4a7f47) (br 163 (k 3 6 0x5faec5da24933053f) (k 6 15 0x2947b2cc6397e2ae9f31cbf5e4a19e86f55cd3598c755e4660aec438de3b93f6f0bf5d8bb27d669fd946486914d0330576890a52df2307ab33057693))))))
(br 146 (k 7 15 0x610ac850c21590ac715363a42a7a5654e929a8c95dd313068eb2aec414d33252d62ca12cd232b5773d12148cb35d9a6246bb51cc127d8f1f13f6999231cbb326465749ca633f87c54ab85f9432d25723639a70b152879662cd76cf) (br 167 (br 55 (k 6 12 0x50cd53947d114852d11e1a9678526b3d0b327d3d9a8c934e425e896aecd963dd4a8a7a599b2535772cc578fa1667d24958cebb8ae8790f33e8e3ba6f5f) (br 48 (k 5 10 0x4f5054b4639a63c9932117e36ce4206c94de429ca5a22d7e8791f33e0b49) (br 41 (k 6 10 0xc946c5d9646cb065da8eafa93675549194a3da845d8564852b17e82b1cae222a14b4c961464cf4da2ecd942ccfa490b2eebe7d) (br 34 (k 5 9 0x6d31c5757c64d9c64cecb722a8da570f21e43cda2ecd9ba94743ebe1925fc7cbb366928b) (k 8 15 0x52d2328f0f11587a5a324bfc29234b67a6d26a9fa76a6aaa88a42968c99edd48fa8e3267b5f27a6c9778fabb490ce879925688b55c5fb1c509930326a96a570f2b90f4b45fa569ea84c936867c1456b4c5db250fa494b10ebb3250faf9472ed0327288a4296b0a34cc99e9b432642b0dd4b49666099e4b69a9fa1f4926e338eea396e87d7ec67d2068792328f0f458a9c546cb549aa5a8a9f56522aa18b2598c93ee145da724f95a64cf4da48d2d0f6b28d2469b53d2083f9164d50e63aec9d42c56b66ea4d54d2ab214b464cf50faf8a4638fe81a1e43d160fb1514269cd4d55946991a64e148aa6ab2cf4da48d2d1b46495b3d2092121e56cd52d28e569933dba8c14fc42e9a59a7e6099e7d5769237))))) (k 7 14 0x3fcf458a5660d1c95a06d926290c54609b263c7c3690a5190534d7667854c8db243c9f1b62a4548ac148a976a3c3c31d76bf21ea3a2a5db4d1617e6995c459b49ca565d95a9e905491b851cf4b7a8ed921e4fc54878b669aeccf228d327f47256cba8ed913f1517e2d9a6bb33ca615245516bf15a449b25db4c95a368ac14ab3089b9a6a8aec95a42a6a7f471524c516d908b2b88222cdb1533cdf5d))))
(br 105
(br 135 (k 5 11 0x818288dab129a6aa949d4589d3b91eb711f2f56e9197e819ecab) (br 99 (k 7 13 0xae4ea1cb742d1703da394628c85235b24e8a789e47adc6f22e2a2de3e45e171d0b1a38862b91751cd612ab13fa3e4746f4153b8a8b997e95c5e165906f03f9bc8b4a94a51ac68e9d82c68e952956e2de3e47e2e67) (k 7 15 0x4fc88ccc9ea165b899912b72c67e255331662cdb25be7a998bb4487753d3f85a5cdf170812f4ae27440aecf62ecd9224de2aca1177569928908ea2d2a50ac499a756e11d4a90a55912569bc7d40c8b167253fc7c64a3c0b7589f5254cc893650b26a99c7d174a85bcd53f1ec872ed2b11317458b142d1710b56a257abf)))
(br 129
(br 99
(k 4 6 0x21f472dc2ccc18294247e5b17)
(br 135
(br 142 (k 5 9 0x4cd5d066b5a2d3f471153652e58b0c8f14255899a5cc92853a4cd52b71391936199986cf) (br 163 (k 4 8 0x3554f574fa365152c4cf325865ac58b0d1735) (br 175 (k 4 7 0x52d3f61abaa794b50d514fc9fd566735) (k 6 15 0x20b332b2a91b22668fa96454d9a7a5d279ab0c5be3c37f3569d864f80bf9428fa74d9bb986972955599cd56f6b02fe7d47eee6a96335998c24fd2759d86cf))))
(br 103
(k 7 14 0x9fa9e8eaa67d1851710ac310e3f89f0cd2e25ece12f1730f5230efa4cd5d5bc1418705c98c3beaa25b11782952a39059c9e445cc382a34968c2ae9b2ab14a13e3b89fa79f53a3086552c972dcbb2ce2ec9)
(br 91 (k 5 11 0x1372aca122e9391f45e0a3c94745e6e45d424fd8564a75152c482956d9) (br 85 (k 0 0 0x0) (br 100 (k 5 8 0x52d45334faec999163d8225054fa5ca54553b1f) (br 155 (k 5 14 0x99a8e56a742a24ecd4a54fa3e47aecd94b8bea7e0a0a52a9529f50c5d27) (br 147 (k 2 3 0x4fa5b17) (br 159 (k 3 4 0x27a50c5cb1) (br 139 (k 5 15 0x52c475cc5da3429eaaaa72d52d434f5398fa8e998a9a7a99cb5766ca5ca1) (k 3 5 0x4144ba0a61cd547)))))))))))
(br 69 (k 0 0 0x0) (br 133 (k 8 15 0xbb4dc2733f4743053e47a3e9fcb52e27d424b56f5253923c7328d274ce0a06f27c4f5da5c794fc52a7459a7e52a3d93171b213f45d63a8a4c93c94a1152d95192518692aa5210afa8d8692af4fe0c14ce2e9f22ea95dafc23b1757d4f48496a2a91cfcc913e56993274b891cfd3749cfe2cd2126e4cd6f49e5a3253a60c5d76cf12b91a0a969054b64e2929ea769fcb42ce72aaa929f8c196a3b3725a3c96660c162ec7) (k 7 12 0x13726b271334942552e4db0c272066b670bbacf339a9021679a90297049902979ac9d877b3322785dcb19accd374ecf6aea2a77155077224ad4e87f5d9f44eb0e6a04544992a8963359288daa6ba9f08e962a8cd549999024753592854a5c4bd9c8161854c94c34ecb3a6e61a753f3f)))))))
(br 146
(br 127
(br 100
(k 7 12 0x2cd7730692a08c15dca1182bba268ebb045cfd52599462a48928453acc9cc8d773d2c6b7aae48dbe69c2c2be43acd235d9a71f1763a90a1678b104db44943151672b4572dc2b67e39946a74855213f87aa4ee2dea8b7c778b8bb2ad660a921e8f1b1523991243b7db6cf)
(br 164
(br 103 (k 5 10 0x2acb314754c6d3f0b3a37474fd2d54c3c45d665fa1ebb37c87956c1) (br 159 (k 3 5 0x52c3cc12ad3d) (k 7 15 0x282a530434ef217f5353d47bb843a434746d3b98854afd0f34d8234d0559aec69a8259d942342258ebf2ae5aaa9a6a0c2c2a56b968c72a662e088d6088ba36eed58a126305556a71f2b2102bb29cb314a6fa24952b60a25b5f55d425595f5fa826986fa72a53346fddf433d)))
(br 156 (br 109 (k 4 8 0x1165697f414b50520adf1478a99f0f) (k 8 15 0x135919a6a16957d19e95c1456cb431ca334e465f91f42cbf34e5a2c547829158799e25a87a84611bcbf34c235424917e69a1e589e4679a7422168fc8d154c4cfe695c5092a20a595e56120a91d4cca34cab65c85994953b90f2ad5a2cccf22e9fc8cab34c9fcb67a48d3f4f55d25a82d4cad23e67cd49fa8269a4667c5d2120e2c2992a2a7774c53f0b163a2ea1aae5bc8d42558abc8d7e454cf879155450b2c256e2e8231d352cc5da4659a573d4c54733e0a6d)) (br 172 (k 6 12 0x2ac34d0f1bcb27d1666d9213fae255ab437d62951a6246aaa1e8d0fa654152d44b042acbfa393b8aaf48fa2a4546547d7a2144fa1e9a9f562792c6456e250505a389155a1ea9) (br 84 (k 7 15 0x8aaaf2327f2d0a1a3abe91aaea7a5696c3c9f96754d7521e12562539433f27f57a3867c6d579e831b6159d57c5acabacfc5fd4c2cb4755e1edb8a92b85d045da1e282469433fa390b56cc44fa56505315f8bf2ae5b21) (br 188 (br 52 (k 4 6 0xd32ec8d30444a7e8ab34509565fa1ebd) (br 44 (k 5 7 0x262a0a848fa168a976d322a67c3c58976b28c78f99f05) (k 7 15 0x26aa3a86b147d0b45491a0b3d0bb99eb2d1d539aaae454cf9f84fe6aa19ea868916285a2a334c10cd6db1695664454d5134128e5dcc457d552ed7e4c53f69c843363e85a2a09fa8acaaaaa73555d3f4f543449152be228da89a08bb9885db4e4239))) (k 5 8 0x22a9699f3f4f49f9b73109eeb4ad3692b4112d69a825597f21)))))))
(br 111
(br 99
(br 135 (k 3 6 0x1b28fcd52b36c9f) (br 130 (k 5 11 0x24f0b4f672b893b5da3ea505dd5d3d9ca3b232cd31) (k 7 15 0x2ecc59b73958d2b1611953d5088742e5645c875da3b2313f509bc918a7c8d3f9593e7922a2eca95d58b22adb47647550d094f2b0debb476474b24648eaaa5a3a4fa5c27d635c6ee45d3b59a7e9884f543394ac8baee4614a5e8fe755c49f4bcb41172352d410ae6dd54ea45e5624c8742d175da3abf)))
(br 71
(br 183
(k 6 12 0x27aa9294bf334bd2c4a7b529596454a84324974150f2fca1548b142d155e9a44694295a0a19d2b61d7e69a1e952ee33b0e6792eb394e7f)
(br 190 (k 5 7 0x364b122e4c616b2a2abd2e2a514a58a3e679b295) (br 197 (k 6 10 0x247852464b8fe4a9dc348fe891769cac73d24645cbd2ccdbc386948cd3d993d2c5151648aa86e248d0534d0f4a8d348cff61) (br 204 (k 5 9 0x17145d871fc7722aa349c2a59261966cf19e2eccfb8923414d233cfe2fd234152b53) (br 211 (k 6 11 0x36c4bb3c25d9f531616493d42d52848f226d0b545152c8c92a47950dc45d962b89154c5439d13f33d315496245542692568e93e1a6914ac9f4750fb090295) (br 218 (k 6 11 0x11736c58b3c5d89767d4c64a124f5152c6c23c9854ad612c93f4c51550dc45d9625d551b89439d1531535745e46a09a64c60a6917a2fd625099e7f) (br 176 (k 7 11 0x5dccf455312a64391f8b93d455b6192a92c4b367e1c5d99e5891f2cca19e9598adc46ca1648e2a67a544995791a2a679fc919b6294cd2f4b1164a1b888aaf47d348754ad1d43c9127ccf4a8a75dd6725d2733cfe7b) (br 74 (k 3 4 0xa141433afc81) (k 6 15 0x22a932ec4bb3c324bd5d8c96796247cb22c5437117952531165524f946489126697a58915509a45f92e455427f)))))))))
(k 8 14 0xb9abea125a59a3a971666dc145697ac923a82a2ebf2b29d8d942e468788ba6abb8293f5c59232464b6464a464bb3c9691791c7c9899e4b99291c2ea619e6c9178fa1787131a9dc45296691a6250e7495d38a10f2238de4bc1467a7ec923e67b0685c8c95c3f3242c971662392f0519e9fb248fb0685c8d0fc588ba6aa9c7c67a62aaa0a91c2cd94cefa54d0b1fc46c8c5e9224fa5c4ee2e9aaa705153c3b3a54ee2c943ede81)))
(br 105
(br 141 (k 5 8 0xc71b25dc3c28f954f66b1f059a7e8d2dd3d31e3f3b) (k 7 15 0x9aa431f16f0f11548d7e5b94b2c5154fa3e2628a90b4ae4747b78539bc8f2dcaca72a4a7c91a171fb3827d8298a4747ab88a92b4764747a789f4ac449b2c123eb314e47d62a0c8e2e16317283354ad1d23a9f2828eadc9ca926ccec6ca728ec8e7e23c6f2dc4568e9f87b1c338c14fa3a27e7e2cd2127e9aa7cb723ac78f81dd3e51cd52b2f4a3a3e8a9b25b915b5b1e1eab))
(br 133
(k 8 15 0x142aac5c8bcb48bb3c4f62e67a4f1f48ca7a465fa8e57cc9285055045c47f4e6df2d93893afc96c7ef649d4747ec606092ab34b9771727eae8f11e49d4e67a3e730a0c9d9e23e4799ebb8b8bb5fb0e23ef60672ee4ebf48c8133ec613e23d7717ab8bf51c4799ec397f175188f47c4b5414e64eb1b3ce75309f149225524a966cf19aa7938978faac8a8b793e51d7ea513952a7b2747cb32b284a76a8b04a3a7659e4f31829271494f64ea1afcc2a631f9689f45c8aa2ebf4c6824e4a99b795dbc9ea731f0b1976d1d4e8e95afe46c7)
(br 109
(br 139
(k 4 4 0x19e9749c6c92b9e8a12fd62c7)
(br 103
(k 7 14 0xab4d41565f9263250547d1cb754c6c2fcab9393c2a4378da7e0c94e48955aa64e7300bf612fcce96a12a955afa27cb71de370f11b2048f11a4f912ab549fc1128491e40d84a0a3a8287d64a5a87a2b1b0e651d098dd4d52972660ad559021cea73f4b8a099282d1d2d8da9e4f5330aba3a2a9ed0455cd64e14a454faab46e1ec1)
(br 135
(k 7 15 0x1574795960917615f4c72b31b0c79faaeaf9aba389cabb473b84e68ec746c6a46cc22ac8193b64364963091b830c76ca6a4b94b6512a608c746db3511b258a0b3327227eb393f47d8682be94749d234ad8f15)
(br 147
(k 5 11 0x29d334f46396e2fcc76c8d9b294e31e7a27c598ad04c94b505)
(br 153 (k 0 0 0x0) (br 138 (k 5 9 0x25d529ca34ab9fc8c63956a9ac6054d54d99fd1d3932682bf) (br 83 (k 5 13 0x9085592e98d04282a94e67e5fa9f234168e23a30cfdb20a9365515c539c4a6b3f9eb1cb7) (br 91 (k 2 2 0x162c7) (br 108 (k 4 7 0x48d2d9fa0a30450ac57e51e9ec7) (br 99 (br 150 (k 0 0 0x0) (k 5 15 0x8927d52c9b03474e6829aa9eb2afc4c6822f91222582ab4f422ca12ae8ea7a7b23)) (k 2 3 0x46e8ea9)))))))))))
(k 6 13 0x2ac1dc526c2c2d9c9ab05094b5562aebaa90b7318282c2d25534750ceeaec6c22459d554c68247d5f91d84a3a831b54861cd5033f0a925556ae851aae7e25d5d4fe369f))))))
(br 86
(br 127
(br 143 (k 7 14 0x176875dd5727347246b715c48ccf3069633f4bc9867d2f0e52d4750d3948eaeb78c92dccf8185296691adc445122cc7b58a7c9b69c5d312424d6061cd6f8b845a6a81c14bf5da9c91aa69897a909053255f2ae076b) (br 133 (k 5 9 0x9faae69977415ac91d3c5da9caf8de95a46989422eda6df) (br 163 (k 5 6 0x4fd2b2825066b1b0d63e93f33eaa193559ec8452d574fe82234bf2ad4f31) (br 158 (k 7 13 0x7f2fcdf112349b24e99e7713a5d8a1325236fa1c192b333d23ce8cd4ecd637d41aa8dfc59235ad4150cdc40cbba0ad62ee9e112a49766cb4cc92fd16b718b554b346905554de2aa892ecd9699925f82ddb25da94b348caacfd4227e69c8e8717052c8d374151a50d05328aaa868b28d9222cbb5f956a7) (k 7 15 0x96c455d243414e459cb350e5a9daca9b84eb24ab2fe428dd2410f2fd52a1d965a9aa3691d8445d65968bf9099357e4755143554a9d265a91a362ae6a2ae43831bf3112a6da068b9594446d96745d439f91b67d854920667d56cad9)))))
(br 141
(k 7 14 0x30d5d07d544954c68299a1261cd44cd3a43c9d2dccd5890f6c9475b55126f3d4c4a196698ccc24d3a54a6253152879bc12a9743d535d03eaa43ea752e59d3d9edb09eadb474c53f19259d3d5d30d9e27f419ba3f03266849334263e8797ed3)
(br 85
(br 105 (k 5 8 0x475234cd4e29d094cd626cc3caf84aa06a7c3a131f) (br 109 (k 6 14 0x1316798415c670ee4cc8a36a5c915759e7d1b26f21c13349d2e819f53a66a7c308de43cfa66adcbf01dd9f034e99a0774eb3d2ea7) (br 133 (k 4 6 0x59b3c4f97a3fafc1cd632a727849871f) (br 129 (k 7 15 0x2633999a74d903ed1cd95453da081de9251e727d99b3c149999f4c94e9b2b719e6f0b0adf4787a6e07727cfa4092a9d2149125cd96783ea629d3656ea726a5b94b4de8e3360a2ab3557d0599c7c28d9e14f4987a3e14e43a767229c8528d92c3) (k 4 6 0x4cca330c4266a4d5464b9829f)))))
(br 155
(br 78
(br 80 (k 4 7 0x81adc6d8ce8190f17424df) (br 100 (k 6 13 0x8fd853d09f8b96e879be8f8df43ca367a47b308b9f54347d9eb4a479d21e37d0f22ecf34a3f8711f9aaaa82b0499a3ea398303) (k 7 15 0xdb2ccc114e4fcbb8b9660facf19e27abea7c5ca76d91749d1f29e0604b99a7c3fa4dbe970df2ed2f230b319e4aa2edb23f03126df4b8b79194419e9745db622e9394e978196c33c932dc6fb6d034bc3c45d3e4b8fe5385396f174ce3e40e1e6f9b2d3)))
(br 50
(br 158 (br 80 (k 4 5 0x13edf40c6c8eadb13f0b) (k 7 15 0xcf37c6f904999be49e16698d9818a9324d9088a92050320965416c27d2069aa4204f4ba46828bb5faa4c936722122a94d4813586fa06b2aa46ccd6c238d544fa4e24d6e3259eb3064b4e2ed890b84ad69989faa5be37e071f)) (br 176 (k 7 15 0x19e91966a9152970a98fa66df34c9ab04cd1112970a96aaaba8c99ad442737d4470a9697daaaea1a5535066ad904ba828d75d7f44527144889b47bbb8d92cd4a22ed91fca747d0b9f847cb3c38ff2d1559f65) (k 8 14 0x2a3752b2a0aa29fb4267d95051353aaa22a4bdb29b24e5515649ab6440c519f96667d94b35523e6ca16a10c9b29426c9c44ceaa56569326caa891d425518597555503114a96ce44a89b2598b2ce5695652154509d4959c882cb647d5acdf45d092d264a726cb16bad448be84b2aa26ce46aa47d0938e1499a12425114b54a25cbb2960a266d351cdb1095053351d526d976cf13f549a660c2cea1a77723f692cd3f42ccfb2860c2ccf43c99a9f032bea9a7664a6adfa889f94a95a2e59b7cc123adb42cd340db349)))
(br 64
(k 5 9 0x2eca70b727d4e2dd76d336c26ca78fa66df22f0b0db82a46468a314653b7d92cf)
(br 36
(k 6 11 0xb78cf1706ca5d664b4675497a0fe27b3cb129d3edf0a742d3e5e8a559b4c54a8e5ea570f12e4b552668a5334851e8a645d82db08d5497a598db2a4bd348fe17edb34d8243cdf29e0673)
(br 29
(k 6 12 0x14645db25d99e99b7d470bf21cb76c8df67962db21e5f8f69196e5da8e999b2d3176aba4e25cbb67c2c33c872fcb745db636c9714cbd2cc951fdbe69a060fe4396693976cf34e1673)
(br 22
(k 6 11 0x2ccbd4ac3046799adf170a72c53e425525e88d59b7c3053e3b8df2dd66d3152a397a95c3c1a4554b95260b6c6d97a5496619adb2a4bd348a93f86789e5fb6cd3608539831736e0673)
(br 15
(k 6 14 0x12eaf92ab34c49ea3f232a69f19246b3c9ac3d470972a5be37e1edb24eabc2c2c47f4fa1691966d31176d91f2c4a7818b5adca7698a78589f9671716658b6c2352a53966cf40dbe73)
(br 8
(br 43 (br 152 (k 4 8 0x19e5f9b269a3edf2433326b41) (br 158 (k 4 7 0x1272ba90a6a95b7c95c2c9aa42d3) (br 182 (k 5 7 0x5549097a8559496aba90a82a5111cc9530520a95) (br 200 (k 4 6 0x21eb2b3caaccc8ec2cd9) (br 206 (k 5 8 0x91b5260965691c4a12d2ac9924b6a2283356c935588cf546cb61) (br 212 (k 5 10 0x14137cccacaaa9524ac5c8baf49ca135d23ea3cd521) (k 7 15 0x2d284b12891095652144b437d19e60e642f512290ee6d97a7117aa115212f77305232c8bd34cd6e390fb39422dccf5991754e3e20a9aacb97a1d8417b512c4d9449212f4711485e9a77f1527d216b322ea9c7d431a77323fbbb0f3467a466091148569448cf294c148c6997a6b26a549f45ed0c5bacd1fb0897295232cd43b5))))))) (k 7 15 0x414c934c8d1f467acca126a81c7c34d2a60a07430cf4aa0660d542cad2389422137716684b3c6fe4d69b0e74b49663f90b60a079121e538db6f9823259f6d0936f8ee938fe414c9678db33d7e5bcf4486666991d4cd0bae90ba09bf31))
(br 57 (br 190 (k 4 8 0x2562edf304d319f0b12e66982db1b25894f03) (br 204 (k 5 10 0x6d966d92a4750d9335b65e952691527f21669b048297e69a54539bf03) (br 176 (k 5 8 0x2f4a92cc285b6549a45f91a829a69519e699be7f1a6c121e539bf03) (br 158 (k 5 9 0x2a5032545bacc414d32cd2a90b23551531f206a1) (k 7 15 0xc147c33c6b4a8d260a0689109bb99e60b5e4267e59284555754d5054a8a54d58281d2429535575755a5654255126a8eb669250e74b49663f90b60a07911038b9be84abb85166214a5255052c86d9a6859d425544d928365a4869a552d1fd033051221505295436d))))) (k 7 15 0x2f445cb367ccc53a572755c5d8bd4b89723495598b31fc97a9a62234a125e762c4a74f88d0ee54b259e08d25d67511673d47e46df2dc212aeb3d525b97a95a8f0f13326252982b129d0b4f8a54c4c15e8df2dd66d310f5499a36437a9d0b266aba1f511546fa2e99cb52e45d82db))))))))))
(br 78 (br 105 (k 6 11 0x1f61d33057408891ed232cd6e2dc574b8a49131f2cc9f99d256d260967614fc5c4e53e818f691c3c4f53e3193185a46df08f9663ec5d3e15c976f815d024ac5c1f62e989be9f53a1f6f) (br 80 (k 5 12 0x531a5030ea34a16598696da063da5c919124ba1c49a167f43c30d1781a12b7) (br 100 (k 7 15 0x25d911056d1529a903611054d59d3e949c2975b689a8ca3a9f67a12e8bb6c7328eaa37cb743cd6216a927d218f9a437d2e27adf42d0f47e461176f9b6879f51f678cfbe94c4faea82893b3c9f43db641616c10a3aa235a48d65263e2a2cf1aca4c7ea6414a4b3d2119f11b78a1ccd835bd513654712d679839d11db2b0a82d9c545334e4d93ed5445cdf29d9e4b5829fc7c6ca3e609aec2242851d6db03) (k 7 14 0x3ea3ecf2cc5389f21dbe2a46137c99a4e8b93ec16d86791f4f96ea92260613e43b7c37d3e0d27d67982db2724495303828b2a3b61215351694c6c3055f6829712e6c81fc6949a5c816fd2c36d9e59881b3c4b5316793edb4b96c3495242d2136c871ecb74b8439263da5cb728867b6d1f2dc8c6798203bcd53f548934fb3c4ab6c6d8db3d96f031266ddbd2f0f)))) (br 64 (k 7 15 0x91a3e46992df09148d1a28d3d64b3cb71a681822523325a6a707b5397659c0cdb8b90e29e4e40cdb8782b8fe45cce43a4f1f29c9c92d9fa468ea630b193336f853976d336d6e36d0514e48a346f90a51b259f61) (k 6 11 0x6636cb62169acb52e42e0a24c9fc2d92df096b7d0352d2f1f06dcb52ea591a12e3b8f643c0c4b90e4db6cb364b3cb7064a2cbd36dbebf)))))))
(br 152
(br 68
(br 111
(k 6 13 0xb23692ab1266a92748faf4bb0ea4285ee1d034f54a43e2aa11625dc145994e5d962d309f5e89359a5c25587246cd1fd8e478e6bf)
(br 153
(k 6 12 0x155355533f24e6788ea5475454a54161e5fb6c4ae1e5fa3ed321e21e9f99f414b481446c2b79412ed554445061f479bc0c414ab6797f0b)
(br 83 (k 8 15 0x2569fd84d52acbf4dc9b85f92e55d052d15d8ecde7ec727e90c7c2fd1f4f97695b4c13e91da44fa46772048b28e6a9593527d2363c3c354ab2049f87b3c31c9d5056b4753e28e9f4ad1d5591f0f250d1d6b2ad6e2ad9f031214fe8e342c71fc8b40d3f5242ae7f5f958a59499fd1c81b3caed44b7aaa9db12b5941574af158798b16690d7ca6a8288abb495d8a0c3c8b282aea17494fbfc2fd3e4b8cd3a8c74dccf8e93f3fe56db) (br 160 (br 158 (k 4 7 0x2eab1d1d5757ccf09aa7d2b6da0727) (br 133 (k 5 10 0x12b2eab09bc959867ec715d59d7b639a64767f3707d63c9ccf25aff) (br 138 (k 6 10 0x1374fc59d55a3ad70f1a90fa5292a37d861e5fb6c51d3b87a7e5fb4ca3aba26abed1f161f46f5d92aaa9b6ff) (br 103 (k 3 6 0x8190f36d033e8df47) (br 93 (k 4 5 0x2067fd1c8ee348197f83) (k 5 15 0x10f4ac668d2b7acab1aaacd4c12a4fa57d1d379033fdb34724c81e0c9d)))))) (k 6 15 0x43c4ae7a6ca2aff49d1f1237f89dc555128e1e93842e6e91a9669b1d5740cb716e81c9ccf17655a56aabfc5662a67aa2a6c3cfb5d)))))
(br 80
(br 95
(br 127 (k 4 6 0x52e8e8aa17411b25495f9594b1eca5a49b6a7) (k 6 15 0x99d1d6b1ecb748c28e5067e8fb1cab12763b54fa31cab27ca953a66152a75e9870b43c85a7a29d5221e955d51d186754d5b2db27295a1e5d8d9624a92ae8fa7f3919d2b2ed0f638db9b8e6df))
(br 158 (k 7 12 0x1be1e9a72b1d44da7c5764626ad6c555d2568227c7525741574f369169b8e249f9beb48a722cc3a38ff37e564548d2accd3553e37d76a90db5386d254a96f98699abb390df1be3d95a72574a94d576d9) (br 149 (k 6 10 0x96cfd4122c25aa730e165ba07272a299a2b0f1864d6a249ca585a668ab7cbc89aa9d555aea235541859515ae8eff) (br 77 (k 5 9 0x8dc3c8fcdc9721c364bb81adc43e8245a3ec70bac550ba0bfc588c742d76df) (br 176 (br 14 (k 6 10 0x9a97685d05ad57447d156f8d561aba99ce58910a20aea6aa2aa928e9c82dd4b7f25d6949e1e40d76d9) (br 41 (br 108 (k 4 8 0xa09be53b1c8b2a461c0cdb) (k 6 15 0x19c31e1e7d0df30ea6aea064ee7e4cdb7396240ea7d154d51e5559a8624088ac3d1d27d2ad6aba9cda423e999d6aa5550a47eea2ee6a6aa2aa9)) (k 6 14 0x7926ad92a4c308122cdb31d893c93522c2de6b0336db24d515355530f093c3db259147b48c32cdb27515dca8c34cdaa8aa0b390ea1b70f47e7236d0b355531d1b2416065497abb))) (k 5 8 0x10336d0f31d2742c30e2a85a66df0d92ed4e3e91542dbeff))))))
(br 56
(br 108 (k 6 14 0x8a9f4750b11b62a8d0b358b542ad6281a1417e3d5553748cd32ad622ad9a468f29512a166953a9564ccc32ecab46b042c4ab878ea9d) (br 164 (k 6 9 0x529aa5e982751755f434d4a2d334beb0aaab04b22eaa541555214c124984182690ee49b98ab234d34d9474ce569d) (k 8 15 0xda4aac4752049d1be99a94aa87a96af459ccda0ad6999862c463a367fa949d2f53e0cc5f17ecd4ccc30ee4d8be34c9bb39169fbc84fa948d13e99a14952746d986cd2f6722fcaba7e9eb1c85bfcdf2168aa67399585893ea722cc30bdac8df9c89dbcc5460b3c5fc7c2f52ba0a7282cce1e7910a368fa0a6b113f3d5299a2c53a2ec7537c37d5d6384093ea74cda65da9458a744294acd9c9245299a5ea2a2fcc11289a4d56230abe8612eef23a91b8aa94308c13a8792162a950fa4aa2a8d22abd14a4ab54554295fa5a288f2354a5255a646ac6b24145536c6d1d46fa06b5aba369b699a9414505234d358a548ab343c91ab191f919a696af6725907a829155557a2746397651a0a4e95621449275a6b10ea46b06d269)))
(br 44
(br 74 (br 95 (k 6 15 0x36d2110ba08c2be916618b12a5be36c6f37e6e8f1be67a17530a56d9be699cc53a1e6d8a38a49d52b93c2cdb43e824591542dbec71a71b0a5b1c8b43d4e51d0ba0bfc30962669b2d5) (k 8 15 0x23469a1ec70ec7354cff46cd520414d2e12f41099aa682515543aa2a209b2792361e365a614e61b04b13560b6106cc3d23a08f2469a62c60a21e7948c8d26e639028da5c308d23ca926cb4c3ca464692e69eec3ca4646d2e29cd5365a646ea4a62f11a828468813ca9c7d1a687d74df30ca7851554b8a225e8216e61c3cf2468ff918a9304c32dcb13560a304b12f5a69b1334561e4ce0a6dd1d43cb737da72b)) (br 96 (k 5 11 0x8a94a9a86e2a6aa62437364521eafd2d14a40b4c24cc387a56aa8dcc3d2b9a8aa79) (br 102 (k 4 6 0x1e4d91b28d272549b2b120485) (br 88 (k 6 13 0x3653911a698a95fb6a40f0aa52aa2891a750bfaa8548da30ab2bfa08f217ed9468ff6255969c542a4a33c8bfac9a73518e2cd2b4ce723489b2348b54c146ca42d5) (k 6 15 0xbf414d34b5390b3308a681a2a79085d04295fa461e84d916752165a19d2d22e0a22d1b4b52e184f2a907a8122a8285997e959849c97654c554a8d22a22cea9692e43d4a55463a945546b642cdb2d5)))))
(br 38
(br 74 (br 130 (k 4 7 0x99a56639b6599e4588f269) (br 105 (k 3 6 0xa246a82691e4d9) (br 85 (k 5 15 0x1414cc63cac1aa669626cd0467a073330ca731ec24da570f0cf2dcc754c749f) (k 6 11 0xff0c76c9414555522d523049d0da6398261aa4958f6bd3c8a91525199e6913a6f9466397a79288792a43cb64b623ec13651b0f)))) (k 7 14 0x695641aa1eb4c6f3486f14ab225691a1eaccd49598e4ae6b050a6853cac4d9087cd4f26cb342dcc316cbb8a8ea283474f51f1364fa831510f14c9f26d9e36a143d55aa454a0a408aa6aa340ff46976a92565387a79364d38a8eac1))
(br 32
(br 74 (k 8 14 0x364a91e5051625b94bb38d966d048b26e6997f3316241552334f26cce434e7e5b94b48d057f90b40e4e6fcac4144cd7e8aa0b2b4e4f2a48bd2c4d22fdb27511522aa5304bd274f2a488537c61274bd35549348584bfa0d1c2768315115356823560b332066fc7c2c60a289aa45682184f26723e6aaba588f55230d330c3304699aab2a3a47690a9b088534d7e95d045598e5f982529e5b30f022cdf094612743093a4b1d6d2b12f4d2468586830f48ca08a2bf0a2ab0f44e98245c148aa35531d) (br 58 (k 2 2 0x1bc8d) (br 93 (k 5 11 0x41541248a2a5334b1304691032cd6266982d920a5f91aa9) (br 51 (k 6 13 0x8114a5b9168a8ab294c29eaa425d4ad9334d514142cf2408a520a52a5c5b26661aad526c9aa9d152a8845154853555622cb75457e69ab2153054b6726cac42aa2ac1) (k 7 15 0x31d0349cff37c13b054d515549b26a98210c745048d8a94a638a5306922a4799aa56584a55cc9b4ae064084ec54a5415b6364456d26cac4a91e83ccd48d40d2b1bec714a82b6c811b23d098692c4430f)))))
(br 26
(br 74 (br 142 (k 3 6 0xc734d626a9a4c1) (k 7 15 0xbf0f240a92588d254a9c7f9369e97e554b7336827d0f26f17f332673916e40e4e50523415fe6fcac0dac723cd5236db0e6df2828dbfd7e4f46fafc5fce52e2a43954479186c1829d42a479539be29cdf4ccc3b98619e469133558f646d8658aa5361bf354cc99986db2f430db669cfd7e276a0b06a8b6533456570f12e5f902698ab29499986c1274f24ae922c4d29f)) (br 95 (k 5 11 0x1e58e6dac4c129443c9f0f48d9d5b69c9760ea66b1cab23e16575417f9bea9) (br 149 (k 4 7 0x1feab415232a28aa670f12387b4c69952df) (br 158 (k 5 9 0x27cc728eb1aaaa911a6a982693644f99a36a67390d2ac9b254aec828de75) (k 7 15 0x40c3cde485aa28ad7453a728e93f6b0f24b9a6df30c8590ba08d546e66619be2a479bc86092434d62468924e99a609e4d90935892e469a44692e3fd56a93b86cac4d5334a5304a90edcc2054a669825543d484c74e452a7cf214adb6c89aa426dac4c720485354d227463a5c5893aab548c31beaac3d3947421152bb27f0a9b)))))
(br 20
(br 74 (br 108 (k 5 10 0x69274d55048b4cc5f9a66fcad390ab4e9823498747c9d1a56207a22cd55554c3c2a4795f96675) (br 52 (k 4 9 0x2743d891df48d55672c48a0a7692bd13ab1) (k 7 15 0x11636b549d0c24eaaabd334858a72067a29e668f8519d62a2ccfe6790b47d7a4e9e44fa5687b04b9a565fd24b123a9588fa17373fd1b23e5bb1cea4cd1f3083ad1d394ae7a0a79f98245c3d2b161144626721e758a9050a230b4aaa90f46a0a55e75620c337ed2bf22a46c3c97162ab15755183050887b1865ba46970673e986ab4e9aaa9))) (br 95 (k 6 14 0x1e426ca327c8f22e0a4166a2e23ab6d8742cff2ae2aa9075094455bc3d548aad93540f5529c8f22a70e55a946fb348a94ac1) (br 149 (k 5 9 0x20aff2dd574fc5591a96c9c8aa670f13387b4c8a9a6df) (br 158 (k 5 9 0x13ea91537909f54d646936452ce469aec2a4cd4b962468d275) (k 8 15 0x559a71541434d764fa94469d4d50d5539862a672304218e8df0c78aa0a52a6c21878a53553e574df5d90f4e51d27cbb0ee143c9b22891a3496222a529e53a234c124869409aa2a4d9234cd304b11a63ca7481182588794ede4d54d88aaa4d9334c12c4698f29d204d50a53c9b2288d2589821e53a6ade4160edcc1e5822babc9e589564d95889722b5548c4b94b2d22a792344d87a5293eab548d94e48a8f255aa43b61)))))
(br 14
(k 8 13 0x52a04cd2c4c10b18283911e8a984495f88113b052940aa0a24c552e1849593e9d2c556a917e55a0a1165dda5a6157154155212ea94e9aa45582690a51452e275a62aab487aa9334c15f84e9d65ad9152166cf13952a74c1334d933837ca30b62a829699aac4cd27254a744ac9b81a953e791624090f14a609d4529becf274f2a4831e1e4f8eab15247913a27cf2a0af4d21170525631cc3879e52311542e8291a0a9ea5c4f6824ae6661aac6787585b320f54141562bf54814a154ae830f1526099c0557e4b9d4309523d1e5b295)
(br 8
(br 62 (k 7 15 0xaaa5ab1274468d6299369e87a5593a0c52d12a828f45b2ac10d7e4aca68d30896a0a972ac8d4092d414878ea4fa5c259864faac72a917e958468c3829d4829848290b15548a94e99a6a8a9115554d455455824908d13d33c1552156a94ea8214cbf2ec1450520a39096d26d1569d2ab2119e82aa5626907712a54a6d2b2fe1e3563a2fc58b4c9715261982349628d14b2d338b32a576d9) (k 6 9 0x4e9a622ac422c69a149d5888d5057a6917e9ba464b9564f48f1ac77468df29cc3274c182aa45895216254afc588d29b8783d9c9552acd310f3096234a3656d9))
(br 74
(br 108 (k 6 12 0x35466d048b4cc5fa9637e4669cac1a65f984a91a4cf3912e60858956bf1dc30a6d2ba08959aa612a4694686197e61304b11e8a53cc3c4b88d98ea9304790d530ac57e75) (br 84 (k 7 14 0x12319e85a3e819bf1d0cfda88a51d393567a10a348c42fd2b228da79184998c245944198a8bf2ac8d588ab4e99c2564d9e48d82831e7b0546d371dd2e46cff31d7e7505fd04c329e8e0c33ca7435aaca0c6cd599855d84c71dcbf0c723a6d2b8a84e6aab491b612fe3f0f) (br 52 (k 5 8 0x9d34c1e4ea0ee79555414e94123692bd14129d8e4596934dbe5048b2ad3ab1) (k 7 15 0x354b134c2ba666dd544ad630509d5e89d589448105336d0b47d8e6985fa7d5514f2b1d48fa670f23e5e62b9922a3aaab8927a3aa2b39668a74cc5f9d453a6661a7d2b0c3539334554652c3c8fa169ea23696089f08f5f9d48aa672b5e8774e9e4828a29597f49))))
(br 95 (k 7 14 0x85414754e55918e6f9e433d629e8b122e0a26c8b3a845c14188544f9e62a2c51542aa425a3391705455528d0639463991755216b79ff155490ad93546f90acd02346230aaa3caa4d98a8a99ab049089f3c849a4858c3cb710b0e49f4b9d552a5) (br 77 (k 7 13 0x692a41fc9336a6679182348c12c5b214a3a8ce9716cab548879a71541460a94853c91c66982156b1304d236db218e972ad520a936aea4598e6dc3d3927cf20b14a669823048d349b219eab10297548df33c5889d33d5242c3c9f3c8ec2ecab5299a608b13048d348db6c8ab5486711663c3cf253) (br 149 (k 5 10 0xff49c294d5a0a96ab17f6396e4e5477fc1457c6d2adff231b28aa670f13387b4c999a6df) (br 158 (k 5 8 0x66a7c4faa44f9a4d925a69a0a36a67392ec4b8a91a51a75) (br 185 (k 6 11 0x1626091a6911d0f5568792e46aa469b647f98e87a7220ab130cb72953e790589869f3c87b4692e3fc9f4755669887b1cb733cff37ca66b0d26c8975486727cf225cd32acd613e793644baa416a7) (k 7 15 0x6d33c19f0534d4e61a6f471bf1d14e2a6ba6fc3c69aba1a6b1294492a4976f9869f1bebb034d3eb12349a94a9d162cd3c982408920f2b1204c1234d21e5b207a9694a9714a1e9e48d14a1eaad520ab58982469a4274b15592e46aa4d90db24c8b40cc73661e9c9e4a761)))))))))))))))))
(br 80
(br 164
(br 159
(br 186 (k 4 5 0xdf8fc445557d8bcb541) (br 106 (k 5 10 0x45cbf4b4aea9e4754727e2ea0a6645b4c85a8ea0bfd03) (br 82 (k 4 7 0x1474cc8d5044ac2c9da228493ea0a1765) (k 7 15 0x13924e42d3388995095045f51b32c748ba9aa3a1646dff3d23a42d099edb4538fe6c9172acc39ca3a84a823a9712cc7f2ad3a4757a350c34d9a93286fc2d474ce5651d33b98c74dcab5fd54474bccf4bd424ca51d330fa3a91a66a2499dcc55afeaa5515db287d47d0b5749bd563aa0a1296a14365474ce564dcd91ccc72ad7e95))))
(br 166
(k 7 13 0x4e5414248f8932968e858e49390e5b869d3d618f97685a8e47d3342cbb4b8bb4ad669d2764cd3b4151137d094763e424df4cd7626735575054768e0ff55214d5295051aa829a48eaae168917546d099b889425a64cd2b254d5a0895d8d094e60a34c9d4d505295933d)
(br 89
(br 201 (k 5 10 0x2062ecd54fc5cc71393262e8e8892dc7b27da71f49c47d8e4fc2cdb22e489b66193edf) (br 208 (k 6 11 0xfa84d95055a42ec911055d249524e6125950564cf45d922c69354cd5daa9032ad928ea24af8b74f90b7f9bf2b) (k 8 15 0x5956920abb23f1d324152649f5794263e5a55349db249e16999941be84a9535217055d8bb424ea488df50509272394f9654d505294ab64cf4818db8b94f45d6e638bbcf50b7f8d96fcac7f9b62ed2b6f86dcd47fc14d53f84f9bf172dcff818ff31d56890274fb1f365339ab4ab286fa167fa06bb2129f105bbaa739156c99e89f27a85bfc6cb7e564ccbaa6a829fc4ceef032ad13bd2caa89655da16998c94cc7faec8e9fc99c0cab4490b4ce57af)))
(br 82
(br 201 (k 5 12 0x8ba5ad343cdb54453a071f37d331566fb642ef032f66e8d98e27dbebb18e5d97a4a9570b) (br 208 (k 6 11 0x42e72e4abb3d425112229eaa73518e8599a6c91b050ce48916d52cac6aba45d3b1a6a8c2cc99ea125956d88a5a45d7937d099a89f22dab69) (br 215 (k 6 9 0x51d1f42c8fa172725a8d23e99a171123e25687adcab325b25d5095052d5d884e756d254ab4b61769) (br 222 (k 7 12 0x4267a2247d42622a9cd436e7a4f5754688988c149ea4e889114f66a12284cf5333673a3fee255d944ac2c4e50f27cc9538a7358ea22cc92ad262acc96c98711750509b2a239d28371283035d99d254ab4b61769) (br 229 (k 5 10 0x36c828ff61e2e9a91645d0f3fca781aec5dadcbd19aab) (br 180 (k 6 15 0x3992f372567fd2d414b50f11b4b413ecb2b1b481ce91631f0e506e245e06bb32487a36669a66fa166d92abf1b2539635dadc87992ab) (k 6 13 0x11749cff37cc99eaa2a3a9c6fc7ca3a4e55aa65bb644f896b1cbd22dfe87937235a64452754e06bb12a5597b0b)))))))
(br 180 (br 61 (br 106 (k 0 0 0x0) (br 74 (k 1 1 0x10b) (k 5 15 0x9d1524b9b24ea3abe9945d1b4449b24edd43666abaa3a2ed54cd2342746d4b9d44b8d947e6a85))) (br 54 (k 5 9 0x84a244493a66cd4551d42251f1f66a8526a3add495) (br 47 (k 5 11 0x2a4851120913a8fa123a91f3e86a13a893367b3517e1b3354b51d44d541f4cd9aaab7513ed5) (br 40 (k 5 10 0x11d09d32d940f5124ecd4baaca9a8624e9d4505091f66aaaa148d254d5) (k 7 15 0xa9c74237414251d3291a50d9b651873e95234a06d29d440e3aa0a5a8527a96aab750a745c8ba39263fe7a8f9b24e82fcaa42a7c8166cd481a16d51274b5b234e3e3267a2aa5bc0d7617e9f2a49585a5c6395557d765b986225be2ecb769844b653d6d85fa5c5521495859aa43))))) (k 5 8 0x51d1f42c6f9b685d4c85a066fa1ea323e51cdf82aea4aa6b3d13d6da1727))))))
(br 158
(br 109 (k 7 14 0x29d52d6902652473524659a5459c14a5152b88a9aa8618d284a74a93366a2a89d0f6d94a88952a444e4d22757912d9fce45fda49ba0ab307f4ec8d52236a944905849d42a54e25ac730cb3858cd22d629f13a9a8b38289d3a8a91b4814694ac9) (br 129 (k 7 13 0x113790a72c49aa26f34d141a692e88aa53929a5d93520512a5256d929ac4aa25367252e8495a6e55a5a13e95a9cd915f3366a52aee829cda454e6e47d693652b4e5a65a65b3f141bc91251cbb4adb2506d24dd05505532ba89a8a7315) (br 127 (k 7 13 0xa0b1c63b7c638c63d93e59864a9463c8cb3368b316771408abacd522ab234ac5c0d5208db39918c727c6d1aaa996a373f0b7c5d6b4090554857624692a4d94a8a91b295af93f1b23c992a5254a0a2f0536cac456e682a36a391737ed222a79a094137c9245d4f169c5abf414488dd05520cebbcac9108152aedb227e8dde62335) (br 111 (k 7 11 0x19c9f2c52a548a9c5ade8f22e45cbb4ac61aa7354155225c7f598914aa74368fe3666a48d35415524e52b2452a574a92548f4fcdc4482b897171559fa2f0b54e725c55d11aa94d57610bd09bc8795884a953f2251525d3ec7) (br 133 (k 6 15 0x2a49f47cbf16523475254a54150212aa721ce6478b34ec5c5fb544fa7e559372ad7e2fdaa2ce2f2b22e5fd4ca0a1223d1f0de8ba12a3cfc8249d1f2b95114a82c5d411bc9fac695c24dac7) (k 6 12 0x4d56e9992a424da409669fcdc5392ba091684aaea7a7ec70a7cd5664593b22d8e84c7c6a8bf0da4b8c95da7f3a2ff0e176d91aab2a6739326e24252b17))))))
(br 182
(br 170 (k 6 12 0x99aa31d53454c25692125e9ab2d02572abfad30b365b617f0b194bb3671699ce4a39398fc449cae2ae95315) (br 138 (k 3 4 0x20695ce4d9) (k 6 15 0x6c952d090551aa641553bba46b4cb45deca91aea82abb095454d12a42569a893348d6942e5aaec44b4c745a4d519566bba7e5451f3564628f3f48d772bb69528b325aa1cfecb39)))
(br 188
(br 170
(br 138 (k 5 10 0xae952b8c8d515049faba93a729be2c2a503a0aa37526f1d21733) (k 8 15 0x1eec33347c99d44a8c743cc45091b68fce48ea6650511476c22673f64e9e36cc715c7323d535f91d4cd369708fcfcff9a935a8a0a1b2a8cfc36551475339fcd505a0a122ed0b57622892129c93526b3942666444d3426164d511a3d341174248b44a9a3d95d1d192b29b2db9a92b4752a42d35475536911a8ead21524592a6acd4c5916548ab6dce51d6c8c745cbd2a57636c36d1d9fadec749c55e72a0b7cff85911425398f941a3c8c8b9be7f9331ff65193354154d505094451d2666ccac9a86aa8a12a0a3ab491a88ea4ca26a9ca3ad95949cc7d0b4ce9e2667f9b7354750944512b3))
(br 74
(br 132 (k 0 0 0x0) (br 136 (k 2 3 0x11f42d1d) (br 142 (k 3 5 0x8a9673922a59216a9) (br 156 (br 138 (k 4 6 0x247b72a69ae858b4cd8d) (k 6 15 0x11f10b9188bc2d47939038f97b954ac48cff2acbf43cd36ca8e8fcd4a3a16d52ef33103c59236dad299e342cd8d6ca8e85c1458d3f34db21b669b64695890535616a8a675d)) (k 6 9 0x9f1663e5484e94f4134e66588a50ff91cad4724e3d92f0f6ccd427e6aa9a0a27dfe85881c3c9fa08bfad30f4aea315)))))
(br 62
(br 84 (k 5 9 0x27e42ce54d47437cff8f9475da673526a7526a84dd48e88b5cd9f3651b7fa1715) (br 154 (br 100 (k 3 5 0x11b34c9d37cdb) (br 156 (k 5 9 0x16681e2da11b51d4cc5f9362922a9f8da82a4669) (k 6 15 0xca3d354253346d1039585cea2b4b4ccd4f94134d763a9228e83dc0c8b27e1e2ec5533475245fe6da242c5654cd15958b725cc722cdb878d3334df4f92279))) (k 5 9 0x413cc551d3649ca22a68c72cd038aaea8e9b41134d8a9b284a3a415b59c9ab5d)))
(br 206 (k 5 9 0x1353546f9fe30ea693c556926a829aab30dadeb424e53552a46a88a954d278aad265) (br 50 (k 7 15 0xb88ff40d53156b4bd4251147412f7754d3f456ca8e81b62a829ab7127e6aa46bdbece45ed44a68df30c6f98699eac9629c7f37c3db64bb4543fa747530e55a948ab56d245c99b6c9fa9b039388fb7d4130ea64ce2335) (br 178 (k 3 6 0x11f9fcd5394754d) (br 106 (k 4 7 0x10b8aa3aa90d969a8e7f969366fa4ce9b35) (k 7 15 0x13542d411751d1414ccbb4e52b12af48d2745f8a6209124d53a4695451d334557a7508b16e4f8a6538a26d55d4490f34cc9a6a2b03082afa66df29a91b6e6a4ff4a852e2455a50f2349934d2cc753366a236bb05))))))))
(br 200
(br 170 (k 7 14 0x4cc52a9665150d554b323fe2aa8b6505324ae9b2b8c742475152d3f4cd92b8cd4535529aaba8ea2a1b7354750b36515a8da4a69338a8d93263a9ad0420b0b47d52a8aba36d8b4ce6b090a6c2cc94d5b954885aa535576d25a5b93ca1311) (br 50 (k 7 15 0x40cb29ab2d26693aa735445b913349d539aa2285935a0b24112a996a3aa0aa3890c3cd5114763e858a1cd51d8ada42a7656d5754149d2348ba5687a044ccd5a09646aaa65a8aaa2d912754eca889754457a54aa309) (k 7 13 0x47e6a88a5ac4aa4224752a49d9a9ab6909d9aa0ac93650926688a2aa8a6a8ee7482b2abaa9a88a2a8e8d9426ba3254db88415b2b4cb51d325024b55d215954555243d2b2ec75475152a4a990337e3eb28b32954d99b266a7d)))
(br 206
(k 8 15 0x14725ab891728d1d1b39523511a88c757d1d36cbd85a8f2327288a3aa8acaa3da5332a2b49339cc548aa662668ab7cb731cff95acc8593a49ca36c89ca5a64a3511528c73fc9ca13332126fd445295f37f7ad92be6f9ffa1598aaa22969aa8ec2c88d1d51b4855672828c3354a354d279aa12a0b649a935a8aec4b5056f9ff0b10543e72a0a3b47918a354d0b26aff206998df28d9554d279a92b5d533aab64282a7bfcb72fcdf9a98e958919ff354af2a24695b16df30ea7390ff54b32aeda62b61)
(br 212
(br 170 (br 138 (k 4 8 0x62d754cc31e16a9544576c369504c5a6739) (br 89 (k 6 9 0x12745c99afab7b7c8eb1cff169d8aa2889358488d54682652a2b28ff85a9a9996944509504cb4f1fe354bd3f87a47d333660631d5689) (br 145 (k 5 9 0x46ad28e9354b51d6cd44bb27e6da4e5ad096392b27ec76f9ff0b22f1f28347) (k 7 15 0x26a84ccd0b216475b28fa661d4ff21499a3b2b2ea99d3c3aa6c9ca6a5ea12a0994a39b255afcbe42d1f4ccd92acff07f6392b479567f97c4e4d51d4b5111b28fce46a27c7f2dc8f2c38b5bcbf0fec723e999ec873f26a88a124d589475414249ac467e2d68ba13351b6bae64a9576d28923a2728ea8235272b8ac3a1ca9354e541938d92fc9b225461529caf4958891d274cd256d22165da74b8d969a97)))) (br 50 (k 6 13 0x4b5394749f854c548ab1b514b51d534963251a4b5159385dcd56ca2b351771a49f30e6b514e52d476d3b126a6aa0a4ceca415235a61640c89235275a62b410abb2a0a4aaeb09) (k 8 15 0x29a17f95576a285246752f49a9521b4b9b7ad2cd6724d50b6cc5423646a6a2b051175497ab89a55366ad52464d6d228f359f8a92ba81da4d98a831e2b6948d170dab2a673f4263e414d559ed42a35d4d5332fb159c899a2b3962461b64ea849392a430e2ad94261e1a5892a63a2c56f0b30b4cd152a299a6a8a9e5892a5091234feba9aa0a84a2ad95f8aea6a99a2b39152849b30f4743a2668a9a459266796248aaa5092ba9aa0a187358aaa284b6442d3345672c4951b49156c8d984e2ca61e48aa17396248aaa4d94265695)))
(br 218
(br 176 (br 74 (k 6 14 0x13a58a2b355048aaa50508da660fa4f0f2466a1feaac3e2ad96249aa0a87a2a5a51f51d0342d152b8a0cd505574a0c54da545472470b6da673928309444456731d) (br 50 (k 7 15 0x49d5348cc94e414ad0c7e6b6916954e6a5eb1abad449cc154d1524d571534a936b42baa67150b2449b29997b2d4749ca228e8aacb539474d0a228edd515549394551d36ae24fd2754c8aaa4691539c9e51122491b245d9122eea26862b699a9f44e67ebba46a69754762a42ed34125a9ca82368cd214755d5525957b09) (br 170 (k 6 13 0x1766ca169753451da163a2f232cc4b5b2247394452d41616a3b6c9aa9a82a22a0d7d7527e9aa9aa0a129ccccb4a729997b15312a6a2b1d) (br 14 (k 7 14 0x1ed150d23cb1264a126c915549f45360a8a9aa2228ea055d03a9a6723c993352726db13712a4fa4112da9aba9aa7e4d455414d534ae253569456074f1172f53f968d93266a8e85a66a6aa0a8ed1d3336499a3b15818d5454d21b2a74cc6f425568920a6aa462a4bd8a81cce479624c925ad9424a93e9231531542481ae23266a549f63e53) (k 8 15 0x15f4299b47544a8a3e99cfc8fc8c6497b4d1a14ce7242ed2a6a3ad51894267f6526aa6c1440ca99c935448c76c9356855d13a6db497b1508d828ea6aacca6840e0b2d5d4a547455454da426ba4e54d4742cabae1d033a8ab2d408d50391a74236a3a99ce4879b64f9227928e878ea5d86d8aa248facaa3a3a6da66c99a92d475392153523a7fa1642c55527d222968a8cd6464d6d24e533475518aa9a4d5114752d44923534d54148ec56824cd15aea1214a8a9b55d1763aa7264cd4a908ada66a54a24fa05))))) (k 7 14 0x2673f5a48fb0685a8f2326ea998e974544cd754767e2dcff918a92dcbb2f52e4e62a9b12e5da468a97a4e5694448eb1264a734126709a7994a09524d4bd64b12b492d84a22890ab3fea248f1ac1ade48d76a691785a8e99a2b7321228f5d5c48fcd4bd45e4642511449114246da3f399f899ce511225415c69a2729695ca8a8edb5d6d2325694e62abf))
(br 224
(br 74 (k 6 15 0x1094442c66a85a2a23e99e3499a3a9d456722ab15134b2c489d1d5155482ae1f350c387c54910a09a735cab4a0ea0ac6a2b39555b253613612c2548aac55b247d3303dd86463692ed94567284a22bf) (br 170 (br 132 (k 3 5 0x10b0b47d7529b33) (br 136 (k 1 1 0x139) (br 156 (k 5 9 0xff166d0a2f0b5951f4542ceca2149d2f4cd41616db137a6a2b33) (br 180 (k 4 8 0x10f4fe8e8fcd57516285c7515) (br 184 (k 4 8 0x1232ce6a8aa3a96b6589) (k 5 15 0x695b96366abaa5a8ea2a636ba40b42d922a4fd235366a5954d96e64455b38125b89)))))) (k 7 15 0x534214d56c9633523ea3a9b051526c9414cd1d63673151396e62a96a3aa6b124451d1b226ce6ba1b305155752946ca73153686ac2d3320a96a12d94087fc55522c49d13f154747523a8baeca39776f124690cd144798ace5654ccb2b266a7d)))
(br 170
(br 138 (k 5 13 0x49ee2c722d2b2cd5d17563a6681a569533281aa4c9316baa3b692d2aed44d0967c5a6739) (br 89 (k 7 11 0x2131f3650b4cc6da67a326685dfc45cc73fe1645e662172754d696c93541499ce511475098fd844e5098f8a0b7cd340db231cff45e1645cd599eec7f891474fe31cff11a7f1e89aa0a8ec7d333660631d56892123fe164757637db2998db47533b0884ac48bc2c63a3ad94cf772b) (br 145 (k 6 12 0x4246dce48491a476d211db8956c722c5f8f64ba55b3510c72f6a2bb1b69388ecfd276394327e95ce5416f9ff0b0d38baeaafa3b1f0d38ea2347) (k 7 15 0x15d1d36d4e2ee2e84cd49aaa48ed7425b51507126ca1242d1f36e7237d0b223032178b36d75216b29b2a8c76d297216a8a6628f2717e6c87bb8aa264a133347e6a2169d9fe2a7426257a9ad846c992c4dc56996951153715a63a25a8ec2d1f8886da570b59495a6ac5d451f9ccfc96a229ca568e999625394263e4d57132481ce509999114151d6268f4d))))
(br 74
(br 132 (k 3 5 0xa8c2d1153575) (k 7 15 0x16227e3e1ecd462e2a85a57412171147434d6f37c9d1a56224682a2f8b50d1d85881e54d54d58d4763e11b77998208ae36c8d1f4cd1d153d2b7b358ace48f8eac76162ad0b3fd398aaa58913326693c3d474ae6a3fc9aabac6c3c914ae2a15d3315d2ce4699a3e47ca695e5459e948fa67354144d53747d33beb1b159c86557db48f6bb946a9cd575416a2d9))
(br 50
(br 132 (k 4 9 0xc3a9abd364ab29aa0b56a9a2365415752caa9) (br 160 (k 5 8 0x2cf3f27e91d1c59a7ea6cccb2a9a8ea0a91ad30b1032cdb24d533476724d6d315) (br 62 (k 6 11 0x5343656996a9a9ca3a8a9b44e54d4451db28c9ba9aa811999693f9ca3a8a94d4574abaaa44e89d2259259575a8a2a544d2c56d254dad5967335) (br 216 (k 6 15 0x1653558d48ca1aa6186d92768eb2a67350c5da4c94e6fab2965ccb1abad449ac1454d279a8d2cc91254ad2a8c544d4a9b4992b2a0ae4d343549d235b236575356d32d2d31d) (k 3 5 0x12d544beb4b3947515)))))
(br 62 (br 84 (k 5 6 0x2cc2525a8edd48511299acb3526e4d51b7fa1715) (br 154 (k 6 14 0x1feb2c5481d1c91ad293c7d330824d97e2904a4593e9588aa464b84ac727cdb3aa0a6a9a44fa564551f4ce7279256a3aa25ae3e28cd33aa3a6da246d9be22cdb4eacac9) (k 6 15 0x9cb4291b4aa6c15951551d5d46db0e55a95151473660ad28d96aaea3662b5d22a23b154b4969b55d9cb1264dc4b892d4451d5360a2e32d5751dba98720a88a9b712ad4a4e54d445aa81))) (k 6 13 0x1114b54d0549b264a248fc8d4d4288948cea5e9ab3526a9595d4752d4d646a6c1410a6aa3a3acd55db48851d5a5282bd32a99b1b9932abe9b4a99c8429ab35575b315))))))))))))))
(br 158
(br 74
(br 72
(k 6 13 0x55a94d9274d51235583db04b1698651f57fa524e5b853bfd0b37d7e37e462ccc153523699475c52f411463fcdf3057e354ff2ae46156a9204d93052e282c0aea99aa290a25594e509365a755)
(br 79 (br 52 (k 3 4 0x17e61956cd) (br 132 (k 3 5 0x2fc8f962d336cdf) (br 156 (k 3 4 0xd52743cb34b1) (br 164 (k 3 5 0x55acc53ad68ba671f) (k 7 15 0x18b51dc12c2a8a23552431f1665b8d32ad9a088ff23c652aca2308e21d4796093a5894144581485ab7919abc9824e9aa388d31b4db37c6de0513690f25e561204408ea896093a34cc76a963590c11c436a25a60de895f9562aeb239))))) (br 149 (k 7 13 0x27323454c1524829154d505b093a6ade454a7238a922121254a9226a8aa0b61356f23d0a0a0abf548d2469a6849d42de0a3fcdf42d7e559a61e5093aa3c7f9be1a723534c1af86096ebf414ab6d8df45e67550ff8291737da63fd56b3) (br 156 (k 7 15 0x2fcd317e4b9a6b714a34aaa58d445f9a6cd0aaa2aa92952e1533fccadaa92a9354b182863a92a90f2a52c4d55f9332c5a67517e698d35b8b1a88ab34d9a2fc93a668ac143c8d26a93a58c8cd33a8bc2ad0934d9aa89160653c8a240a94cd1c4b118e329fe6aaa5093a8f42fcd35b8bf34d9a2668ac148d3fcbf48ca496299b4cea4b) (k 7 14 0x97216bf34c819a68b1fe67cec819a6b70c12dcb18297e9193f4d549699795a4c10f2d5274b1162690c752d2e52d5d88a8222b595a4894460a5faa4609a709aa8aac15412349fa8f23161548d2d48e244afc566aad320a69a7f09bf852b12b49e4bca222fcffb0aa549b88aed545491234c154915daaafcb4a92d3426c675)))))
(br 56
(br 68 (k 6 13 0x15646b0491354751aa90a12b1122149248be3ab4d058182ecdf31e3ed35e523414a655a944b8a55fb34c9) (br 100 (k 3 4 0x1b659a9505) (k 6 15 0x82a6a1e869366764588b339763aac419cf25d8d26c902d52349111a58902cd22a3ab041d5095e6563393e234bf4257627cbb19c759c92b27cf2a5)))
(br 50
(br 68
(br 100 (k 5 8 0xbb2349d10234d6e5294e5313a469a41d54ec10813fda6ab) (br 149 (br 170 (k 3 7 0x559be81aa4c1354cd) (k 6 15 0x3fcdf1563c85340cab455526c9224e9aa669822ac7fc156630475544cd1ade4294c1828f25f8df699568f)) (br 93 (k 6 14 0x13b544c11d461d034d55352509549534d453a670352983052429ac8c818819829f1be2e5b843a949d7f9bed3152669aa52afc6693a97) (k 7 15 0xfaab2fc8d304b2b34d52065fa942a4d3364d5274cd304fa1569f12d1e40c60c5d8720b6b53c8b8f8aba1d1c1b6859bea94f9b227c2ad3ea93653a6a8d32059b550a9294d555860a7d0b355a63352e9104dcc735553aa922b1e1cc122a3ca0b0354947a48818a6a93066a75))))
(br 164
(br 106 (k 0 0 0x0) (br 102 (k 4 6 0x2acbb1d4bf12240b4cc1) (k 7 15 0x27f6547d9d6157e9a9092750b55a5a4e4b32729716eb1a8ecf82aa446d3f549166c93f6f9a61b6cf4fd3a2cd1ac90bb2dcbf484925988f99e85c14972fd5225cd38495617e1c9b65340c752aca225628c149734db20f64fa170510342e0abacb484b4c8d2ad022742a4b36c8da271523d14cab14592a50c94ad4a3270a34e6ac1)))
(br 176 (br 154 (k 5 9 0xff37d7e25e4655aa42ad53691526a9a4414c36f9a6c9) (k 7 15 0x676cac930505024b35222cc8d244db648d260dc46094a84a04d0a12dca22b88c9274d927e59a46b4a9b0b3049fb3c91b1288ad2a6b7d03aa91725a3c95664acc93a8e8baa681b3c85a227fcfc84d36ca2566d94c6c8f464dc4c12ac5597e91a3ea1ed44fae26c97775528c32670b504ff40e2aa9)) (br 32 (k 5 9 0x4247f9be4596ec91d4549b284cacb88421e8a52a6725d91a4d47fa6a8da2cb7648eb79) (br 188 (k 7 14 0x6d89d368db9ab2431484d533448b0427cc93c9821b2849b4849772130a9490a34488ff46c8193a7fa36558cf263fc8dac70530323325415a42ba6739424ea31c46e0a55c0c3a93e48b6d6e1925fbfc9d46d162ad9aa9) (br 60 (k 3 5 0x4faa4a530491) (br 132 (k 5 7 0x52c8464983351058592e6f8a51d505308972ad22a9) (k 7 15 0x9d604c10ab48ca52cf73213735126b4123e33721c5b3aaa8a9a0aa3890972acc990da454c22b711fcab148c240b6c3f956ff10248977035482829f244c96da6667511afaa4649826d2489f1cd64244da3243911514a452b5a51154902d9))))))))
(br 38
(br 68 (k 7 14 0x2af6b35114c926a2299246c14d94548a83a40a0a36b040ce8d2dc9127cab8a8daa926a5490260992206a9304d3414c9469d4488ab649054558254a741b2d32fe6a469022ad52d5048b4d152a4259a82c50969cd4a9204ea1d425b29aacd) (br 188 (k 6 14 0x2c4558c95b916a93342508d1e4ab2dc8b5499a6993b151626093a469540aea9334c15f9a6136a93059275091a9b395055116667d75850f284cd5626491b0504fadc8b3c99a1e469336429a91ad5) (br 176 (k 6 15 0x4e589234d912469244cd324c120a6aa046d06cc1475589828ad741e56240ab22499335246b4982648c99a8129168d1e448aae2aa9) (k 5 11 0x2fd52669622acd44d54154a1275079505526cc55053545599a6491a5498241))))
(br 32
(k 8 15 0x588da4ecc120a49544cd469216992ebb1d4ab22a468ea52b246495615664bfd2745cdf59cac6988ba0a0a22c1e54a58a2b513367237c6aaac8d2721fcff10c143f9fe6f8f6561126696284982d325c8d3a8529b246d094ec8b2dd526a93b050692a51b2322e365fe6fb4c364cf5293a60a5d7622cd3152df22e6d9563fd3b1248b2dd522ad130504e91edf49d1f3fd528b96612e8d9fe5d9bea92cc9237c598a6ff46d16a508a409d5927d)
(br 26
(br 68 (br 100 (k 4 8 0x531a4ab11769cd48d1d436e6a9d156a5) (br 149 (k 6 8 0x2a4c1334d5274639fe93a2e6facc6992255875334d5276f28f1be42521afb422ad056d8d545e6755) (br 93 (k 5 10 0x2a23a982204a92c4c182a3446c8c5b8d58b9177f9bed318ebf19a6393a97) (k 8 15 0x2ac598ee6ab4c1fcc1698c18297e5596937d5915660acc8f50c169aa4ede482a671fbf8ab4153337c4157557e2e2ce9e999bf7fdb8c12c45fb3469a0a5fa975249d4f08d3e94c6f47cbaabf1711f69a0a5f95763cda7c5499a6a8553049d35454b353e0e6639aaa920634914699ff35204eb550f28297909266d0e824ecb7334422dd3b3351729c6f259932dd3b336aa2a4a5292cd1e8c150511524ea564559a691d04369e52347)))) (k 8 15 0x5d9564888146d645dda52115237e6a12e358421caa54a2a4d382b245d9222a48164b6431e6a908da24553091763a8a94f86fcd47541592117649d4bb31c55a7cd55f96936509958a44d59227c4f88d649239354464adc3fcc72831b4fcc14e509548a9424692c48a75168ab34c36e6aa896ec9192699d53a26679364696ade4649a625c6f34cab13b1d552c952971282559891677564a976a34c54b270a1a65589d8eaa914592a5b286f902c921266982d39a8aa6a823ebb2acb32485251872812765b956a911ad913337d6346d52c93560b49))
(br 20
(br 62 (br 164 (br 96 (k 2 2 0x192a5) (k 6 15 0xc90cf5355216e44b3d930503260a9ab3d3f5493a751545d9526c99e64846aec752fc9736cd31764eb270e2a4d92045d93ac9b885da349734e0655a944eb549a9aacd)) (br 188 (k 7 15 0x2ed152942fd527508b54a42288d28d364910a91b4914d6e21e8d255b248295690ac4c119a6086050544ac4a5304609a4c99a8a5304c9b88da1769aaeab2aaa453245d93e5b916a5246aa91a649d5536112b55a724f9225d8bb4b9a61a4c1648ea9d1625293ab8941445595a4699aa42d5) (br 68 (k 6 15 0x1d57e91a0a69d1c9122e09d8ebb4ac2c60a2c4d9698d94bc0c9aa2a829fc6913a6a94aab0ea5295690b24c1) (br 224 (k 7 13 0x16320ac90d9baaca2aa2a6aa0a3266b611b24d50548592848669835d2045d54ab2a2aa914a818aa6d4d6c39d116409522953e2a58936509ba8da2447514a828eac96da3c27d6254982182972ad05182c96d8d9424c9ba9372ad6f35667551b284976415354859232ad2a956515515414d54d6c22ecc93546d8da29565455529ad857f8b) (k 8 15 0x972349f17ebb2440f4ab528ea48983090d54f9e454922d90db4d54aaa9178288daa43d204a0dc4ea90b24545b2b4a132b036db2b11a53930589326e2294cd304d54089130415cdbb4b12b1ae9091765d47ab898255a9445d9e81a7ea6d9467ad29197164d5429557155481d4d269ac4c12955917ea909d1a5be609a6acb266b6114a669625d8a93a99d294ab3048d6492205aa9334c12c6aa2ec91424d93253a26a90b25026a864dc48119e91ad236d4a8aaa464cd4455529ad56c3d9))))) (k 7 14 0x55a7c751a64baec1e505539168bd1cc90c14f92737d7649d234868e64d0c31d7664a4229475334608aa8a94a9d20655b551f7913a9aa2a2a8ea2a4b16a99b5513337d1a288b616f0537a46489a64b956649ac34cbf22cc725d762ec5daa463258d5aa9052065fa94d54f858e1c102a5355a64692f031a4ea525211b5232a49748956295931f))
(br 14
(br 68 (k 7 15 0x558d264982588a92c47b05135455922ec91549624520a5d1625505da56a913a55b24c12c60a2a9b413e972fd523492d60869244c1649d431da63c91f5f992256908b12887a82b4c51d2b829e60632556a50a52c5a65f8d242d56d50bf48d4a3c92ecd) (br 164 (k 6 14 0x324c1156304ab2fca2a0992a505164b2385154a0ad2349933508da66cf548cf64a9a062810845d1565492439365c1216513254b0535428935649aa2a4d53246c992a5828913065b1f) (k 7 15 0x9116248b644260a25cab96aa4b29829a8b4aa535205518289d2acc11454ac919258982488aa304a5408d9624694e448a0a6094ac9b8884b4cab1626ac16ba5646fb266a1229dcb541081aab246098f231414ba466f6557518d2129cd9592a51e4ab4555361)))
(br 68
(br 100 (k 5 12 0x36c5d532cd2b2a695a048b9566d967491b735454298d2609d43a9028d07a29956a5) (br 149 (k 7 11 0x3ac14d32ac819563b1566997c45cdf698c7558b722c75828a9364a5334c13557e7d0a53557e13aff42cdb828c7698c742556230c1af8a745cdf57f42182bf2ad056d8df45e67550ea6a8df69a4645c8dbfe0a5585b9ff03304ab3e86acb46f98ed30d35b9ff052ac46b3) (br 93 (k 6 12 0x236a935481a94a88ea0c136a671754cb1a8f4982a3445d2146c8c8196e2061e9829f2de2e40c47d554f94c7f7f9bed31524598e348fe60afc34d0b6099a97) (k 7 15 0x61cc140e6e48d8e6aaa454cd460a04828aa6a8bf40d4a3fcd319adb14d031a42a51ac13ad1c40da6469561b64badc8290558cda46a2a6aaacbf548519be1e855909527d20a8a8aa6d1d5622349a9b4756083556260b4cbf66881966d305f69a5a999e48d2fd4a9f1626694a1fd66608a53557e304a91b5151526da94d55592e91))))
(br 164 (k 7 15 0x5fa8264a5aa9192699669d1a6cd3049685d9b26394c9b305a6182490e4a95f867558ceb0eb8aecbf2acc109d4ec7522c720b5650e43d1142210aa592a50a9304a5a08c11a4a237ca564cd4550cf28e9ca5cb3548d337c3490228b3d4d2cd9261cab0815d9565f8bfc596649272958e45f956a93642a4a72fcab308b328b254a0eab18ce9d916a91a495b651b0508d6999a488d2d5) (br 188 (br 106 (k 5 9 0x485054cc5c53a244664599a79364690a5274f335) (br 78 (k 5 6 0x9f13e5da5c4f922ab1b25d8ead30db4ae0a2acc15281c88a3fcdb30aa4eac9) (k 7 15 0x294c13243ca122897617e9b22c971e4ab5488a94a611e4298f24514469468a96c8d92a575115554d475235921529a9d5151e4d905522212a0aa30520a34a1275589822d182488828eab124419c453c9b2a5304c9b8833e0a27d4a4899a609e469426ba0ce4888ab113ea53042892222b244f8ce48992391a66a11a0e5927511a3cc543ca955361))) (br 176 (k 8 15 0xbb6cac448893893046918e59a062ba673914a82b24415b22ac911ca123490564a0458992324b1163712e281528aa8a9b43685d8dab1334c1245b22c481304d215c6c99a489b5339c8a5244cd84d74d096660a82506d28492b0f2c92166da5c589763a96ebf2acce969424d9baed54a14ca0da5090df36ca62dd7e95a948a12b17cc9885923c8c93a9165ba972a4fcb31922ed7e55a96ca0ee9723439afc9da176930503aa87f8622e9b234a34798aaa495b72304d2296b215769256795489d29c61b7c6fb4d9335) (k 6 10 0x334b12442ec9f246b220a9ba7cbbb4a4284aa454966204c12c4a95d8d548b642b284982b4aa4813a83913b2115628914248c3714d54a212a92060ac9)))))))))))))
(br 74
(br 176
(br 164 (k 6 13 0x2fc9aa130f34c8f9264eaa226a8ec3d9e85887a5669cd5096cda49ba964d4ff878c3559a6aea3a88df4546728ea3421e6997e8b9bf3360d699aa3a85d04448d91c4895291f33dab05) (br 142 (k 5 8 0x354b1304449621c93a6a9836924631c6f2361e266db37d0b5f89d30d56a9) (br 136 (k 3 4 0xa923eacaf4d5) (br 138 (k 6 12 0x54ca3a97273fc2a58e5e855c9db681d0434cdf186ae9bedb919ff3f1b6ba9be1bedb15e47370619bf3f59db62bce411b3f49d0f2ad056dcac2bc7c42e8e698d342d561574134d3b33) (br 156 (k 5 9 0x23f2325c2c647512dea8b3d0b2a249cff55e168be2c25cb36c9058591767b6c4ed0b45d9f33) (k 6 15 0x2bec393a2e4fd695bd0f10f36d4ea09bf2716660abf2b6c8d9c186cad3274ae8e2c4cf0c391b66a240d1737cff57e3e0b72c59e2c5124ba9a60c3cbf29ad399cd509))))))
(br 182
(k 8 14 0x8eb4c8ec3ca0c1491a0a8ea677327290a3a99afc879a6afa3a99cac1a6b133672849b2712126c97536d332c899d3c6d88199964a6424d911cee486e65d5a136c559ab335fa3bc10b1414d2849b24ad1548d215d55f22a6acccb28eea490a3a4cf764cd4b5052343d05a78aece515445214757e4e5114851547657792a28aa122749f2672b909895e50b4856941460d463a1b33751d2b4ee22891634ad1d9b9a51e84766f85356fa4ed1d42c7fafeaaa5a8231d032dccf47cff558aac2d890d26cce5414251d6990987819d9ea954459a56b4a12d9133a0a960b49)
(br 188
(br 170 (br 106 (k 5 8 0x4cc8ea2289216515a48fa8e8ea17231fe2263e999b2b31414761e5193acf) (br 127 (k 5 9 0x1625bc1458946bf22b0f26a4ae4288d7c8599e6cd2490dd4db) (br 78 (k 6 12 0x2dcc737d526c9630510f4ad1d82c8c5b18637d0f48d7a0eaa9425826ca5c3660643c9f6daac4757a589b2d3) (br 85 (k 4 9 0x999870f2dd0942c4b8a23d966cd2f469952b1) (br 99 (k 5 9 0x54c555147c0653aa35522fcb366c2c2728aa35526096643b6443cd38e8ae14429235b6b1) (br 169 (k 3 6 0x7517a651cc8b334b7) (k 7 15 0x3aa1e6696ea925634d2b66acc54b646f94669af443e0669b04609466c8cf24d525e96e1111d999238aa3e679b21f0a96fac428d7e6c97a33c9337d525b94f599623b1752eaaf9b68ecde9ec290f34e5633cb119ea919a9f2dd7e2a50b364cd2f4ca51c43d4e84cdf32194589828a99e6cafd73c58d33348ab04d92c6fa8f06d99eb32c52b2fcd343e6e73))))))) (k 7 12 0x99a124e51d4bcdc6166eba9aa8d11d55d044e51dbe9394751a2a30b37ed227295bfd69a590b5351da0afcbe9fe4cd3fa3a9a5a66aa08d55d5419094d84a3ad30cf5dc55a36c3267419aa1217b1f33d518ec3c448cf2cc95d3454d9e59e9459e7495a73854746ca675d5489f267394ad4a3656933dab05))
(br 194
(k 8 15 0xd951c8893f0b25648c54aca7284a0a9aaa20b3c59b7396c88fce55115321588ff4dc32e2cdb5d62a591b6ba8d92c5155d4b3c1135ac9356c84eb64bd2c51522b8b21667a2adb9c8d984a227106cc266aa690b909594862a890a990c7484905164a7a2e849bf1f449264744763e8924f1a30482ad269c7d3a47d351394263e49a94bd23ec1276a237cd53049d5459e685b563469a74849055293a60d461629687a4f7d55487861c3ed243cab34efa3555330cdfaacd49ac1482a1e48c25b349)
(br 206
(k 7 13 0x1837d5bcff354679828a99460ad28ad3ca3a6660a2b2b1fe4d5b6ba8c1356668ea6c3658242d473651f9199319566544b1678c5a67392a571485518a964baa668aa3a22b4f5f4a633cc14551d4d98d272d92c4bec54b3c10a0c544eac48aa3e99b36721e6b24cc59a3e99ce5715a511455b2366127113ab499a6c855b65515286746d5129e9d6784ce6a889d5a15449d4249ab65820bd4141482cad6749)
(br 212 (br 170 (br 138 (k 6 15 0xa57a4e96339564c7332c49a4c598ea9364283b51957dc49b2b4ade90ab25593a8917536d1d6393948490aa4d99b964ff) (k 7 14 0x6d9a62ca9d12498894e92e91d1c9b9fe486dea8b3c4ac2bc8e7219e4bafc9cc8c9cb4e422a4d5276225a5490ab9faea4eaa63b0b12b9ca12a4a6ad91623c939425211531d9b90229a8bce521b789708954962cf2cd561b24eb3c69acdab33)) (k 6 15 0xa75443aaa2cf42c84b64a0a0a590652366ea08d969a1e33d4d828cf3645e41467c3d1d448d32350f50499c14eea79ac4ea164d5b2a889d5450b3646c9dece8f20abaa6b4320a44935414d954656b3)) (br 164 (br 130 (k 6 15 0x2cc8908db3cb3c0ae2b4b12d6b4a8e899a17a1184d9aeaa45999ed5084da742d2b32acaba4e4d9226faa50a9449aa25687aa53b4d) (k 7 12 0x2668492e37d2baacdc3653355d04365568d18e5b92b4761627f1753cdf9989ad3e3e45cff6cb4c67a16ba91f4cc8ec2cea12f554d569294cf306a229d5142c529aacf1be84a3b1f44860cd541425b2bf099ddd9b14f4e9568db0e6a84935a0955236cf5463b0f)) (br 56 (k 6 10 0x484448911d57a6a962454d52c4b35923e9989d5891547d3366ce485a3f0923e999234ad1f4ce725be1288a2ad9) (br 224 (k 7 11 0x84e349cc5459b64b1121ba9b6204d599a3a9b22a90a3a4dd6f356664cd1d8f933d186393a31e829743c8ec14d3a79214d4db4cd1d18e7f966e6891352b9356da3a2ae664763e61d63305092126cdd493a6adb2428b9ab33474b2bf) (k 8 15 0x1533fc4b8d58291d69d3c9999ea88a98a9b26511d639fe6aa6ca985736d1d638cf6a9febf22a51d156dabe99a3b2b22a909698e86ca13375bcd5999334763e0b79b93a63a5cff23b0f312b4c14d3a786f8e73723ac7354ab3fc6522a8b9599aa3a88a42848d45062a8ea6a88a424d511ac941545b2849642ba668ec7d7e34c4b9a6912229aa667526ab4b129f2130f4746a98e7f966e654535365155a5114845a61699c2469ace5689))))))))))
(br 96
(k 7 15 0xbd88a9c8f99f175753350469c252d47488a6684a5aa0a3a4cd414697a45192aab4a5565aa0a128e9d4324d33e8ab34d41324204c9a3a3e999f48a2827d2fcba4cd092667d2a855c0cbf1b2db3fc4fb4cca43cc73fc4fa82d32fcda28cb334cc93a97a282d32fd9b35)
(br 85
(k 7 15 0x96891529aa2069d34c819667325d925eabaa7043d1d8daa4d53241f636aaa4e909669d679a6968b3274d34fd2d6c90585d045483e96a7e21e8fa753f14a558190f2a4d96da1643da733155859a69588faa4d914a47b6cd32f61f09)
(br 129 (k 7 12 0x11733d766a99a0cabb4e8bb1fea9116d53349d5bc145d86f5bc3c4e890a56bb31e8e29cb73563e16952cd5b2d30828eaa95b946539665da5c33d3347d3a27c5ba2e45c8b5287767a748ba66a78ea46a04a0bfd1b5d84fc5cb733cff46d66c9) (br 63 (k 6 14 0x16e4f91aba85f96f3754c4696ec7aa99a9a8679fe639bc539be858de47a3ebf42aa45f92e66a44d516e699aa4698e9d17e8790fbab0a42a6a6a8d59f93535566bd) (br 52 (k 5 9 0x11750535485765bb2446b34425855d5554d4d5a6a7ebd) (br 41 (br 228 (k 5 11 0x47c3fd1b529aa6698e47c6b5eb4c9aa1e9714a5e8ea6aa34334a93e8d645ca961e3f05) (br 94 (k 4 5 0x10b21687a5c87a949f92f87) (br 99 (k 0 0 0x0) (k 6 15 0xd34e92eb715346cff1ad769f354cd11f45ccf49d0f4f8eec39be23ed31bd0f5ba94a31762ee3ec3a9cdb21e53b668590f5b92ea9)))) (k 7 13 0x12d4749d8a5325b6879fe69aa2d951c5ddfe8793731dbf1f4cc1fea95f8a920576599926ab3c37cdb54ca3a3eff31eee4dcc746cff9f95331c8fa6aaabfcb2a8ea8b6ed2152bf1523baecb312e913259e3d))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, true), (92, false), (86, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 0 := hmem (87, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, false), (101, true), (137, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3.main
