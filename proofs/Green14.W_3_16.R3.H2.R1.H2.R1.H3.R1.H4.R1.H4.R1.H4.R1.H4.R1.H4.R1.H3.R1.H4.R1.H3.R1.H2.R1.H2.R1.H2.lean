import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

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
    ClosedState 113 238 (0x100010040000000000000000000000000, 0x1260564000000000000000000000000000) := by
  exact (br 131
(br 138
(br 109
(br 101 (k 6 13 0x97494a7055ced1b1ff4752e4a27eadced4d51e728f851bfc51aacc797c655723e31e6213a61c6d1714b199ca570513a5598f0f) (br 104 (k 6 10 0x444bd0a95a676888894fd1b5ecdc24aff5ea3a186a92f622d308fce52588a8e47d2b4dd459dc3c54ad23ba23050ee4a89a2ce3e254fa47d4a46d1f589254dcd24bd254dcff46d7b19) (br 98 (k 6 13 0x28cce9fb646ca72790451348d1e49dc28a536897294b740ae3051626c94b0f29aa2a729294528b255654d5c67630e3f1909bcee4a53a22ab) (br 173 (k 0 0 0x0) (br 77 (k 6 10 0x28e97a5ca334c88aae8f9126ca32df20a64c5cc31862562261571254ee1473711364906c7464ab5e845b1db2a7) (k 8 15 0x5192e7f93b8db2423e7f4dd459fa36ab14a3491b5e8ee295b3190bd88b4c8d8a5ced1147e0a3fd1b6491f69c5c466368b9a76b276889b211a4e94b3b4451f8291faa91f559a6224912f65b3651f8cb7c27d1f8d905465bec3051accc33651a3e94a589191d48c8d2619566ca34c91a6abac49dc293b2223b88f34d8655a34a52c6e2162974fc7f22cd94451f0d94b98e518c7234cac914588ae651b4d52364b19924ea8c4ba3f57047b249d51cfc7f0a344d92c722c9f9161f5464fe6e22d8f1927eb493a4598eab5ea9c2347959889b1c9fa3663c5c226c753a376b13f51a3663c9428d4ec337d9222e4dd1b31e4ac9a5864a9d5655543016cee4ab347c53dac0694f91ab39db7cc31668fad661cbe322f47769a1e95))))))
(br 139
(br 101 (k 6 15 0x438e61fe8b31d4ca2a7b3328c2d24493ac0e74ceb55115668a46ea24cd2b53e72356630524a54d4b39ade2fd8e4e9ff5516e589534fd4b3985baa4d12f53a6a9fe2677352e36d3) (br 105 (k 8 18 0x615711b48b1928ea54389aa92936494d595a36af52c4e9524a9a25391b2d533355a32734b5dcb1508aaa72a13449a1aad1aeea12d925555393489c9aad1aee58a8495116a7344ef731027fa36baa4a6a82d54540a8f392aa98a7369224bdad2a2d6543650694e84ad468722cc3116975084eacd2a33a812751b2bcd54d83fce4892a57e12b392251d495a2bd12e4accf07b5788167d2da35dd4215ea128c9d30cb50a127672bd324a94d863577a9dec4fea69b24a9fd2c54cad7e4dcd52754e4ad2568c445b88d2c4c32de8a2bca29c4672dd02166459a2df29cb74e85fd2d257f9ab1f) (k 8 15 0x9ba96c70d18297e9bb7c59abe26d6a6498e2beb331d7e5b9fe063a848d9bab2b32869bb249bafd056786797e7fd2d0545823c953156a5fb3cc90c52fe7299a77053fd471b15e338fe2bc3d96eb36382bc9ba5accbf0b55997ec74588123c9b95f1b31d462cc31cb15994737325bf2b2aa4e555347472765d5dc9b267112c66e56499c460a28c9d2bc9f2d592284d92bd112dc95c142254253b24b563836636578f22bd1b37237052fd9ec3)))
(br 149
(br 105 (k 6 19 0x2a5392fcd132c548599a25ea7264953530d1a995c690b29c99234eb4599a3651665eb5556284a734586116a9324bd2756e2a59f112541b4812c295344f2248b253579549931d) (k 8 19 0x324af88ba99aa2a49cd64c99795360caf4bd7782a3aab08b222579ecd555a2651a7cb72362ac648812952f4ed1d444c9bcad463a367d5993624eb1b470546c5aa228dd2d1646d373250fb5852d5f97acd474ed1b92b3c444a32be0a9b895878ab4bcb729a92b2464c44b50d55091e4d8af53c150f3458ec30ab9d89faac8788925474a387988da48919ed94e66e2541646d1de6eafc4461b1d9230e4eaaca344e1edf1454fd5b5365e4c4619be68d14d59d82c952a713e59952c3171a9a8e98ab29c9314e75b3314d5494ad182aa2151889a292ab32f24a99d1e96cb))
(br 159
(k 8 15 0x8d88ccce76a1acc9da8c9dc4c5b897a3aab2de260ab1ee0b532dd5f8db1c4cd3b598c72ae265bbfc898e6639471a253d5253e721e54facaae966856b564b897b3334468c4c5eaaa92a8a9ccec9daa6b5d346a96e97d1c332b8ced5344d661bd4b4598e52cab5e9a2ff8c858cd55165e2f583acccd4d1ab471a31328a6acee1ecb0aca72b322c65aa4d114eb9ad6ada875f2de222dd1da38b32dcaf2fcd11525bc7e0a0fe999335ea2257acc50a5450aa488b4454e4a93916a59a254b2dfed3)
(br 104 (br 184 (k 6 13 0x23a92a5f4d544b51969da239910f4dcab30cd3aab224ce0a5ae24659a644d674dd3ba69115f54da2aa36914d175537929a5364b19) (br 189 (k 6 8 0x23282b2c8d99655b7c44d7e6f854afd0565bfc8fa3a92a6e36b4c31ca38da261ff4b4bc99c150f659a767) (br 194 (k 5 13 0x7925e9682a1e8c9625e93acb2729bc6c9bb4c9ca3b13) (br 199 (k 5 10 0x15f6f96e639471b44c4ce0a87b2cd30df5996e5198e8998626693a4b1147da61630534d9753) (br 204 (k 5 8 0x2731b44c9ca4ad311147da69da36899555f56934ca2c14b4a8a92c659753) (k 8 19 0x6f96e639471b44c4ed1d25e964bd3382a1ecb27293a66d30df5994646d4344d8e6192f2aab4afc4ed7daaa4aa6a8b1916158c15962f4cb26693a4b1126705475a7532368988ed2d2f4150f659274cda7d509daa6f2105a9d456d44561475252d555c497d1a6b55567231d1334cb6a9aa2d4e3226e879a78944f2c29aa9bc94db48a6da5124ed4d8caca8e8a9da4a946511a2a4a4bd534ed119cf0431ca38da262764bd2c99c150f659a644c2ac97a5a3282b2c5590edf196ff22282a3ad3a9edc31ca38da2612e8ed2cbcc150f659394cda632c65bfd05474599565b8ff2dd9661cec658ff69af49ca3a296b6da68a92c46a7ad0c728e368993b474ff5ac97a670543d9649da6236df30c2960a47e32cb24a9c8c336b4ea7a3)))))) (br 99 (k 7 16 0x24f13143afa0b1b057acccb97ccc53a3e22e224de3a25e98d95813651d116bd55cff898ffa5919093a7aff2ad6b53a4b4b659114148b0b74593ab33fc45b2e66464c952d33061b6573594cb9ca3e93c151d8dd4c2a32f4c6a69e92f52d374c6264c58630e55997532be6629aa8a97054de3771) (k 7 19 0x55a3628d4f49c9dc953346e32cb14712e32c3272648bf7f9968eb4c4ce768981392969664a7a8cced47475055a85c4958c99257d1f3b51e4b1b678b5c6c8151d8619f3b51c939ff1313b3313b4ce0b1b6f86fa3eab1ecb71165ea228fbfcb59bf1d1333fe3f0569892a5d3346d6f2768d89fa59712a6670523ea38feb78b5ccca3979ff1911f7fb4d96b3)))))))
(br 135
(br 130 (k 8 19 0x2dc1aacb23e225b992c32fc8da6e2ac8f5151b318cb37ccf3b91b4f83e90255a668db2cd3496564c4be9569ba3749496f651525b88a2a3695b2ccf196d3b391124aa2caeba14ed337ea6a930e4e95e51853d56a723cbf31498a5e9b91857aae6615360d5667a46a112350a8c51b163617f4926cd98993344c9caba95c8d5f12b4eadc8994655a7c99a4b2f6592b2bc4ad1b419464f92b46d224ba84958f68da3c9b61b1c28a3dd4d2b28cb74bd1357d8f3f2269183eaa48509d55946a123d8e4c5925291f32ca323c9b6189d2956e48c0ce69cad1b4de8a9ca62c32627d067ce5378da3edf0cf9c99244953255684b98637ce51f554606726cc953162b6c549024291aaeaea5293b23f33165234cbb598e4f986215b6a9a772b4dc4ed962ad5f2dda7274be8a4cd374beaa2bac095b591a9aeaa64ad1) (br 146 (k 8 17 0xa2b6cd330d2b14552ed661ccc8d91b53e8a98a6e36c6db4cb295bc1a8cb2ac2a2d8e7e2bf592d458ed6c78c3bbd14abcdcc1abf3f95865a362f559555a76b18e95b0e67290d346d55ac91f55cc334d2ba2a9e2acc34ae6e23e5eb6ca2aaca72dd1b2fca7ac6c79fa661715668a9bb6c6d97ad32969bcae235313f4c6ba64702a2895b83915e4955645e5a150a32d2ac2b2b135d23698a665157795e344cc99cfd423c93f58d33c8e06534d0c3575b634d7358e7e5cc8daf6a627ecb344c354cdf99859d1f68b2c6897ad388d1c6d9a232ccf252b0a36db31c31eb3539ca9ea6a963446191b2bd36c72cecb998a5a72c714f8d98e57652db989591425ace54d95c8c051aa6664cd3f3f1754a67ebd48ca6a7ea2cac59e6691a96d1658c74ad86153a3ab7630c7b1aa73f515b630d750b7b1a8a33b6d9f2f) (br 106 (k 6 12 0x5144a65629c7b88a462bb298d894a32a1366265fb1c95b2c97a328897e155aeca52b4451965af428aa6ccc736593189cfc2dd3348cbd94a22d3) (br 170 (k 6 12 0x1535ae468c8cb5d65349133a4a5e9ca3252652c71474dd2f4ed194c586b59bedb4fc9894954c54da2d32a6db94a86292b8b2ccf2c6db4fe7745) (br 174 (k 7 15 0x18e6dca457c65430c391a33112624c646a39394fd3188a3385047a62b3a546dab652254db91dd4142649f4bd186578fe5e97e4d94e951b64aab652a3a77650c74fcdb9492998a32a3a76c5266659a66d85b98733186ad95bb58ba5bcad532b615f5098b536f91968986db9486dca537a391b36c6797eadadaa4ca46da66a1c467745) (br 178 (br 162 (k 7 19 0x30ea62d26298753163a9b45b6638b529c0dbad664616d9a24aab410230ad6ad6d82896aad689246d96e52ab339186b594f4d958db715755367e2b575a4ca4659b72f51c1b64a912ad1c53995a9aa1a8f3112f4c5b6658db4c5a711) (k 5 10 0x4dca98df95a7e186932951d2f4eca4a5731063cad5346d3b315864a5bf39)) (k 8 18 0x69a9cdf16f37db198a7e978acb0c9db7d4f9c8a7ce7020bf618fa53a67294bd19050a732b61a8691ace6da7f11caa5425288aaca326d712466fafc6197f67232cb63a7e37ccb6ddd415329445be32cdf9986397acb53a944a53111bc2ce65631ea632cbf9f931187291855a519255873925288b7db6c5236a99a21872b46db636d3f8c85b8df678aca9a812dd6b618c39dcac6199eafb1ec71524a8d330da24cd8f530be96aad6892a194b528552638ba31eeb492365195f659a73f15328c588f6d36f865a3ead23232a14a9ce5a24ec8fd4c50d254d5d586db94861b6d534fd3b5c68e31cd1027e76afc7d3152e9228f33b398ecb2d663b3668cfc51e66b8855b46a69fb4c9da7ea5a6e8fa62db8884da56c316752666256a96196768b2c61b3c61b6e5f45)))))))
(br 141
(br 158
(br 155 (k 7 14 0x55a7e6d9a68f1b38b22e21655a8aa320d8e4ac8ba9a8ea16c7618aca7eb59931717b0b48da611ebf99e4fa7f2517a95514a56d8325866d9a7172adbea118e22ecf508d327cc737cd622ea5b4cdf31f16bf0bdaea922e35d5462e2df17ac9a3b28acc5e8ea6aae4fcdb595572f61658d5732561525458e95145c566935d13c48b6d572f676b3) (br 140 (k 7 14 0x2765ab3cc334ccb28a6196a52dbe99d246f986c2d9c3fe92c6dc4566935d0af699973f15d578ffa495dab855a84af55d7e6c95d65b1c49585162b5355a6618859fea1638c0b62d565af450a4a2c4752957a6c9459d852a8b494953b3655a14aa12cd96db) (k 8 19 0x125514a99ff491e539028e9e47a858e0ff245666190e47946a12ad9e3646c99e9294aa16d8a12f5361b2db142cf5686da926f2dcc75fc5bbfc63abd97231561674913959c5d1d42cab679fe6382ce2ecf31e46b50bd32c929a7123c9473fdb245cffa48ff536721674913659c5c8b953599aa85956ff2ce50a62cb1332d6ce93b1e46bf0d96fa9e8b96a92859b1cb522e5ab3cc319e59b6e46594b5beb244e4c9b2aae5ad533fe92525395e9172acff65853d8157c5c2bd67492ce47a6216a751048f5988f50af459a926ab2cdb918eed3)))
(br 142
(br 145 (k 5 8 0x59d24cb1966caf457662a4a4e9bb1c3664abfade6188f1e4cb3169edb1052d692d1) (br 130 (k 7 16 0xdb5098a689515c41a26d6855abaa9b45575537910a15b456159d4955d54e64496baa8e244dd3fc4a24496baa8ac2c9171a29795d64a1533b496a2d908f1644e95256acc95ad6a3916a159f0226ecf56e8a61545ae95da18c74ae7ea88b337cb72fcc332e7749) (k 8 17 0x2144c6fa44e8e5bb2ca993e95b3c59b1c468b0ca56a508b5d4931c48a11425aaa6f23488d16e40a8eb52869212aa136cd115ea93c861a1667e3c47dac2f56a658f2b736f0e2ca98ac3296272251d452a42b561a4a8f29292579973149efad3166508c32b4bf33c4ecd956b7ebe2d6fac91252d5b95155212abe96aa9cc8f20ba37a629ddf498b6d6ba48df31ccb36db22a2b0c951737cb564d2cbc95264ac2a48a932431cf254aaf791426496b49ae94d4c5b9624c9d88c0d2589224a9d2864a922151262d7732147bcd74aecc468d345355371586ea18e679b654aeb79224cb99f49a292b17ec737c50b6db337)))
(br 130
(br 140
(k 8 19 0x226df3321873956547c2861ce5372a733a4ae237cc3b3891a8a99d26ba13b7fa8edf2a6d39facc44cff48d565a95e4b9863fcaf4fd46524d947caf59851a85062cd1e14aa14d8b524aa53657e535595758a575335c54965b1c1429f9b29da3edf1b3255998e6196e615995758a5354916e52ce5456592553559187495c55adb1434deeabe8a9cecacc9d374fe8a2769fd1523b688d1e6e211fbeadad2b32ad2158926f75234b1a49379293f50c9bd1575a694932cc52bebad1)
(br 146
(br 156 (k 6 10 0x37cb714257b1c2a4ff63b2cd30da63b6ccb94a2846914256e5eca287022a49b2b55ecf0af508b32bd4a5a86da3c212953f54552d90ab5089f6595e2cabce75024ecaf32ebac514a91952b1) (k 8 19 0x31d5b5091a5a9ac5755140b6ac52e2b12ae5795d54e6693971576561b75d9dd6458ea4958af9b9619de653f19646986628af314f249267891626927e3453f576669d9334ed2b0a6c3d76b2890cf225422957e2055ac9067e0712d49921accfbc89dde58919e0cb2b576f2d4e069a3448faae57cfc8949ccf2af37a8aa4b0aa218e5f996679866d94c3d56c6936959e08adb3ac3a84a52d469c282987aadd64c38d2add854d2b634d450254552d9))
(br 164 (k 8 18 0x15b226a6acaca2b7175acd122cb5568adc5cb56a8d1b0cad5f0c31cd43186b32fd9e45cdb37cd737117acad61965d12471214d52b47fe1ea7331b62b471214d55863e35b5615a4db7cb730c6a8cacb99cec5a9be1bd23619b62ac488f65751a4389721f0a351a63790e45aba9996a4d5986059eb32dc3fcab4ed4759b7cc334cfa36cd34181958e9593ec336c3ba8e57adeb34785995ecf2dc9196ec312350b1cd34d8589b23a90a4e952c2e041b6f66c94f63a8a632de99a8f130b32853e469622cf2aa56599d33ab387445d42999be31d6a529348b9863a9957e01291acc6d0f68127ca90c359a7e959024f916549cc1c9522516a175be5b98669d0c8b986db56ce4c9) (br 100 (k 0 0 0x0) (br 166 (k 6 12 0x30caeaa7332671f2bb372a6ae95d6dcec234cf32aba574d1ce95b590a9ceadad915b53d3759d8e147b3a269bb7c4eccba7ace8b574c36d857b0d339594f5767f39) (br 168 (k 6 12 0x1cd585b53456d1a4ad15aba9aa896b45844535732b8b641a29f9b48f8d48956aa4c28c51f6ba54ca1c5d3f1523dd99534fcdb5593f576b739) (br 172 (k 6 13 0x4ed84d5332224d5ae8851e5a39d2ba5d5a2356d42157d1c50230f32688d1b0994184494cd02b8922ad2eab293f56d734dd674ad4f30f17c28451f59530f324ec8f2773faece56d) (br 156 (k 8 19 0x1bd6c4a9ab699e74a7e54e685691f9db28cb452cae2b2aa2de4bab1a55ac2ad91736eca705615f68a0df4cd67530ad6fb6d2b276a7cfd0210265704351f46de74b3ad10a488df30d172cab0e1d5b514f245d8751561248b2956ada8aa122ecb214b22bd3b2a663a7edf2caba88f33e8b1740e640b32aec250d4d674ddbe61a4659d378b9619d95345e7e36cc745d3ba7a8e246c74aeb7850a7ab77565834956ada7f755095e9d8639b76715a6dd0d374aefa2a6c0e74ad195cd65451f3aadaa7792cecedf68aa90a7a8b5348cbe9b6a3d95425954f48d475cd3f578df2dcc336e76614351f4852844d8fac2a744e8ea4d315975d) (k 6 12 0x166619b6a120c8f1429da6c99a9e8fa7693b2cd10cf56aea32ca12a6b5b02479a2ad2a6a3a6f75bc85e54265ab6e2a922411ad55d73236d2bb08a5c08655b6e2266a1a6f75084495c552d9)))))))))
(br 146
(br 145 (k 7 16 0xcf3fccb23c35553184b16998614630d7596bd1532fe66a59539c9596266e4dee217f3352d39b3b1c2a6aeaa2a1234b59ca9ea5ae2546625ccbd3666e2b2cf30ccb9dc5c55da661899a529cd9cb36598a63b44a78de5b98e28ec1cecbd53c5596e6b478aba853b3659edb) (br 155 (k 7 16 0x61b1c31ca333ca55089f33d6662b6cd11a606f21cb12e88a6a94aa12170236cb3b9833d2a298d2c3ce489566ca244b531d7a1925aa8c30d42db6cc5c146b1d1d9760db655cd9146a29456c96a64c5d9f3b) (br 165 (k 6 14 0x2635359c31b7cd336cbd3446f91f6d82ee8fa3d675367cec6856536d59a9ce4574af2fcdf33e769caa7470b367cd96dcfd2b0a310c73679be54c4328d96515a628b395a99317) (k 8 16 0xc732cff18e830d165936731397f96f6facc9d996c31fe5b94abaa56cf152152cb47d572f45656b8b9fe6ddcd1a3fd4736c5e952891b68bb3cb897ab1508a2a8f2928e7f9633917aa95a895ca50b45cacaa2a6a9e988d14fd172a68b5fd283fd9f62d668d17e47d66792be42f1ad1a3e4299e5c4bd58a849c95dd4b3298ac2b8b12bc952b5cd8abcfd2b49d4f4c494d1447db6689835bd1f9fa56988ff9996b36cbd345338594f4ae2f73c896b162ff2dcc1a3edb33c6dc2cabab2a2c5f0ed329a95a660d9a9aae94a9b314ad3f16a6cceebec928aac857e35572b667d169a2af45a394733d539c8cb1be698da4acfccb99e99b1c65a8edb0a530cb157996d115d36e8ea996d9fa9a58af6522a7330cb366a6604d96dd1432ca12f6a6aece6160b39f97a68b2cc316661b7cc19453668e2df2edb139a9b3e7719))))
(br 106 (k 6 12 0x6cc5c6ca56a4d340955262e63d16be05dafa86ba34d6a17aa16464729133195c0b326c9ff49a2ae227685b7cff32e7e149a2adb293fd236397b19) (br 174 (k 7 13 0x4de925ec65390a4c8d5f948adca54b4fd378c8794667375246859379c9234fe33852529ca6ea5d949ca5255e32c5262694b9a8442ee6b56457d6989ca93ad6454d565474ee6ea58c736d391b652495344db568ade2b6231cdb42a9b290db6b6529cbfe3345) (br 178 (k 6 14 0x5e54d4ecc922e42c2959e63a8e7f92b5fc5e9619f1751d0b69ae60cf57d0ba1b4665ec7170cee662f479ba9b39166a78d330db1286a4ab71722f4faf95fa68a7d7d9329) (br 182 (k 6 11 0x191baca5390d133d4a35b29bac6491b1436e5285865ca5493651f4ed39af851efb39a58a6cfcccb1c36b6ca98d6ada7e99a72d127385276a98ad2157594d263345) (k 8 14 0x14a99c8d0b214c51b685dd468a9e18699dd646af8c95298b292921a34b4dc68c8f0a52d3726723ba90a62ce4689be9b868cec526529fe54688d9cace52a4a74a1a21b6d8b44a4b0d2b290d14a987394dd23ba86de1459ca39daaed1065cef1a6ca733f54d8a0c79c93a62b4a30b454b1929e42c8bd7d7e0ff4ad9e63d2d955a95f45d5351d4d42da642ee645d4d9b8d1524a4ce53f2a6564d1266b5df69237e7e28ed128edf23ec36dcec639376dc2e3234cdb4dd3f26f1753662322be91ad12c6a9ae653d5b32d7355c61c7d4969d7cbea92bcad45a8a7986db54c42cff321b657ab4855352a1638fae69daaf670852b6b35339b3f6884fb5a684896189ba9962ad2eabe8d42b566639746d8ea52e7485a4c665345)))))))))
(br 147
(br 105 (k 8 18 0x129222afa534528a4ac75551254759e27a46595fe6f85bafc85bfcdf8894b42eae216ff23cab3b8a5b6e99aacb73fca2a970b8f93337cff6591d32c8ed2e92b316632d1f28b1185859d4d135b8cb42d4b7f8ff42d2b3f14359cccd2652859fe8c8619aab88b332e932359559246a1ca4549930b2173f9e9494f4508ae58ad54f1846f17e9eb0e3a4cd314f53f1ff3992af462d711969ca22ab21ea65ad116195b5ac65ad7534cdfea596b57d110aad14b5634a3a9adc94a929bb0d0b48e3a1fe9b9575330d4b42ca9a171d928afaa74528a9fc7415256da5594668b114960ad1065d64a93267a5653d9c89babf593264a5cd3716ba2a7ea5a7a5e8936916ea916f4916a42a4ac98e8cb2cd1f2bc8eaba9ca4aa9153a2a4ad1829392971d2969fc96232b) (br 101 (br 130 (k 7 15 0x52b1c37cb15593a24b395158f991be7fa66274d6a94a124b9963a046f94e7f891ce52552c9ccc58f851fe4cca9abe91ce54563aa4998ccd4e6254e8b7113e7f84e9522ad433953d4b2674563d74ac9872bc372bab1b0e7d2b2aea2c2fea6afaaea730e7299a964cd4b98859946a71175d4cc5bb0e8a515614954b8ecac5485bac4a52b4a9a28acd16228e94557632d1) (k 8 18 0x276aea3a95d4c432a695b0d132764fc6893e5eceea62190642cab3fd463454954cb76184be4a94b454913ec799a275515f3fd8e5ea577d145aa9451a33b4cd2b92a3b732265253f346ab691591a4a9515492ba89d7d562d6ab8e8bd354d115992a3a9eaae764c40c72cca93cd4d5668c951d979ff4b0afc9545888aaab325979fe9e8c3ad6d5344274a368a7e3469345055a9c6d5c5666897b254f67629263d155d4f66654d5d44627192529daa24a4c3656928c9493453b8e93353c2f6aa2d2bd6ad7444d296a94f52d267b23)) (br 103 (k 8 19 0x9e8a5dcc8b2ad83aeacc6358c559468e8d99ec8c8288323e4653b0c4753d91d0c9ec4c8ca6e1428f98aab28c2e725475292ab394dc8eaa33b50aae8f8d51e4c76cace164dc81a184660a8ea84d991965366275326e465379dac6566a6ad98e156c732aaeacc6a953559195189d248e855ced5142ca8c95494e457aa3454451d9b91d26e9e95725648c924a45947113fd13a5815f25576b3390b2e656355cd99cd4d4352d3147453aba6196ad5d160b2b) (br 127 (k 6 13 0x2a614954eaa82cce764bacc99a8620b2b50d66c72762fe56a31499ea0b232aaa5a6e2babd17aabb1e7a4f5aa1594e6aab9afcc94de4b0b10568a6e4dea6a48b328d4b3265620cd122e16df) (br 97 (k 7 16 0x11d27688a3aa991650d56b5acd0b26e495932b13a549925a8ab4892e1dcaf20c9f25c48c9d38a2c6a97488a5685b7c82a8a92a8d42465234482c48950c8c7b4ad1e2ac4191e4591d359b2a10d659c2c88cad2a286a99ec4e97a8f93eab15e4fc2c55d2482cad4e46523415a2c7) (k 8 17 0x4ec4451fa9a92ab11d32545a5a6e1569e942b3af858acca3326772b1a295c2c166ad91685a7cd182a7b1315352d493d9115251f5582591eaf15ea49ec3da2c579664e4852be0a2f63a106a12ce7aab0d18ea7aa39193e13e28cd50c950a228555c153d89857e3a82aae564cca744d231be53a8c2f5567d091a9d562acb535a5489156c5344ac91f2bc7d14a99a2651a9cd182933355394a5135a91d91a2c18d235594628d2a449ec4bd3f476221c449b296fab9b23263e124c918d5e444d92bcf6204a53249751ace16c72261b33347d2b59adc9f906106ab95a7699868a570b51a262be31cad13598ab04fabe8ba99113666613c911b2579ed66284bd15e9fb651151c2c889333448b599063454627b33314a73455723166419464fcac157394c5198290b9ec4d8ebf))))))
(br 111
(br 153
(br 105 (k 7 18 0x416229ea4a89a3e95aa42a48926c61a7a589dc952968fab43bb2c94e444a99656df488cdc4ac668a09b57a928fd142068acbaa9aa2c5530a31fc9126d02ad153409aabf82c5ca3aa63d925416167f856963458bb44c5aee07b54d022b9115e5194a5aa32d634504dddc8d54d02588578ae3fa749726dab051116a9633d8b92554c28a9d244a188a536b2adfeb3) (br 101 (k 6 12 0x4448b92534455b1eaabf15110c792bc328bf16c97a8d14a2a62b9a762e2a48113b1734454cb155b1e3e156c7928c789c1428a9ea7e7e415a2275298b98f19) (k 8 19 0x4dea257a7f114a56947c92a5694882aa6a5c949f9494e9a3192332947e764a52ba38a3c652913aa88a4b56322a6c6aaaacd2d3b9c93b62d6b5c6630516a469422766f8c92e0f69b20b3b4657e4883ddae6e0f66a96d25d3aaf246974526e566d2aa86aabe9635553276773d4ae2e4fc4fe77194a5514ac4daee466772513f9daa6bbc7d56129b5a573725c9baac4ee924ee8a9cb164ee4a55c15feb30a5a6cab92a7e948c78c925415a23552917e8ca97454f62e95c2c9f9a2292a1aa2a5a76274c74dc14599aa638c75fcf49b93a9da52a38b93b4ac9b9394ee0ab34a5fe5350520e171323e27488a76a3c6413655acc7782c7ca8c4d29a484e9ab054a457aa24e95b9bd149bcf62e2ac9709155a84892549b63858e2289a2ea2cde56c3)))
(br 162
(k 8 16 0x1170a3c662eafa0ac354d43061a2c9d9ff43187635d6329b91982b6c5955951c5649d8ba8ea6c7d194c525a584a59f1714b8bc7e8645d2936d4b4954f50ea6d30a3c650532c61afc5f996d38b929446a623e88b4d056dc2c565535350bb4854d02d32d4ffa58b2c5d4d9bcac2fcab8fa5231c9f8c91f4c4b191fa1c65b64ed535983368ee45591664feb55b47e7685c65960db859692ab7922559a9a871f1694f6a645cffa1a1650d0b51e3329216a1cc52569898d0e6e1b71d4950b4de573f)
(br 165 (k 8 13 0xb2a926ac4434e9ab2aa2a498b32d539ea771d27a53622222db8ea27371b69d996858c73563e4ee273118e2acb29536ccdcc76d947324db69c945595f6d91da39ff2b262958a544d3154d2b3169a0a188d3559257174ed0b47eca23f4daa8599ec9b1475998e56b6caf0db9da22afa9a6168f1914d88a17318293f55cd332c5a953465964ddb669c5c8b9974718e5595f0b0db4fd5647ac60a355b6c47ac759a9cee4b39) (br 168 (k 7 18 0x639b68e9aaaeaab3144d4d4f511143698d3b9a9aaac7c4f5924753d69cac88a2e98cdc4dc7fb4ea66593795c94117bd96ab2aaec6d4c9d22685b1cab8286da7b179b8d3a68db4fd4745d0b92a2226e7fc949b9a74d95a3f39) (br 171 (k 7 13 0x5ab0ab9b4c98aba7fcdd192628ca9a9dd54aa8d33fcaf9ba3325222638ff31e4a9ba33050949ab1d49573555a642d4344e322be69a9c466527fab5925f88fd4d434ec98ab71342e0a1136dabe574ad5b3fe6f3f) (br 174 (k 7 12 0x15f4dd191b3550d3afaaa3fe6e8cc948cd344edb669a168b98e9ba26889438cc14446a6474aacc6164a464b6e7642d3d4c6864dd19599314de2613d50ed2c94de5646596414829529c9554f505b4a8c56a4482aaab49aa36e3442cd62b94253ad5a73f) (br 177 (k 7 12 0x11323a9ea4ad32d494a3a92b248edcc9ea4b1924a9ea32add549893b92c1436d17a9a865553d3fe2695cdc9baaa98a3242ccb4acdb34d730ff9595eb99b33727719928d327719a684db171336ca198e8591132e273113b6d95e659a685c942b5b663c660b39) (br 180 (k 7 13 0x12b5244ed0b8ca3e9598b4d08f5be2e63a2652517614c78cc144dc629ab2b085d3eca629aa54ca69a23e88b4ccb42d3b5246da7636e6f132be354c5a6cae3a594d932d499e89dc75112266dcc48cce60b3f) (br 156 (k 7 17 0x13f34ebf252529892b2bcd992a87371619d90b4ee9aa1c649488c96b3b42e4b551a62a72b56d139b929aa9438c919a4cf46d85bd87596a6b3a7f132bd434ec8ba7e63c2cab0d3a9a7711988b31435998a6195adb26f1731e3251d174fc27f5316651bfc62d85b661cecd318e55c2e4b05) (k 8 18 0x13741519156589aad324a9e9b44f692aca526484c9baaa82a32648944951d558ea529626a91d4953d368dcb9a325660a52559aa992492569da1689ad456d139ba7692a562a652a3216a199659a2695b1c9884ada7252d71d326be4a53d5b5258c931277258293daae346992b59a2644d6a4a53744d2b518b344d8e5852932cafc2d5b44cafcaf1ba51495c5318e931aa8aa997534ed2b92e6424b0557d31465376da564c6166593125725ccb6492a6e8ba3e4dd1f9492945d1fa1894a7adb50eb66588ca231f4c5298588ca3b374c62775))))))))))
(br 153 (br 105 (br 104 (k 6 11 0x155444b494b32e2e959775655351c61c46323fe3f450ffb9a32a59a15c5534feaa3ff3a2b4bd55ccb2bd662732954d45b3a3f2529295a228f9114fc4b8fe5bc7caf5592522255d15fe4450305) (br 94 (k 7 16 0x2dca9ab2286463f1425950cace34284615f95967cfe57a9f292d2a4cc412b43aad6a32864a268caceaa6a9064485995ed51949d2ad0b192ff4a931246ac8bf4fea688accab4d92b25c88cfc91d3c40912bf3fd4235491a268bd55973d129525394c571919294e6ba9fa2695a3e88d349f92916e57aac28652bcab2d516642bfeba3fc94d4d7159d3fba87fd4d674ae7325) (br 139 (k 8 18 0x1ad4a8cb52d6ba4c65792932906aca6aa9ba324e7022522a7752b4b1356336b4ad4ba49435b54959c276baa4c64b5cdc28eafd7b3eb79ff4b888a92dc81096179bd7f0b71ed16bf4fd9654c61a5665dde3f4510e619626a8b3145aeab2aaa0458bfcd5578d5ab8d517726cb1b5a9695a847d59e921025566eaf2d695d25573fcee26eca9feb52968cd14d58889d0f28cb55973d0b2368ad54977234cb42c5496a56a3e9fd4c56dbd022cc2b68a9caa44515e4396e2dd5a8116665d753a2eb49574591e4a4aba09723491a4925021a4da458b22151f448f216479bcd142ccc460692aac65aa28a9cab4a295ec5acdff05) (k 7 13 0x8726d5724b7f222abafc88bfc7fc7c5bcab54cff82a7a4a68a48d6f2465bafd1f09eb55295350591abc82a7aaaa8a94a3e55bfd662aa6aca51f4653d5152b4923229b37416a649652465134a68e2e3194a6161662a54245c95137f91342d1f4acfc2cc814392a5b843902889970b0c69368b2554288b0cb75f8285318596e9521692acd5e2c482c2cb79fa3f2b)))) (k 8 17 0x3251911c833da7e0f6a5a332f3788c9372f4fd1f5b88b1ee2eb34ac2855e649525e895abd2f1933f59c2c97c4c368c74f6aaae89daa749a2a4a2732f15ba2a329cc5c2d717a2a3289d2431d8a5489f59d4c8fcae0a5249e93da4ae242ea615eb7aeb1d1791b2c4f46d8b9532dd5210e8b28d3e48c28c9b91a56659ec28c8b91a5665d4c44539409925ec2c64a7a28e8b17045c2d3651aee39a7d8ebf1453549d8291791a3246492b2454c1422cde4093e2e86f20546a163b0c2f64682a2e88a56a2a16ff)) (k 8 17 0x123246db2fcff22e58c8f51537546564152555467a5f23465b645cbd4ad0b2dcdb7f87fc8d1965a8c53946958db569525e9174948b598ad7f96a22e92b2d7e142b32fcb1acea4a56b5246859b68b67d2c4ad172549b409172472b658cb33d0b7f97aaf0a9ac2db8c8cb2bcb7415fe45d259b96a5fcfc257458ba26888a192861d355d32b5515330d432591850a5450a9461d3485d1491c963224b233fd06274974ac59916579b625e6f6194a4fa8459a0c59a3c2049f295429b22ea788592b2c3d93e5254aa711753f0a286bac5828bd12b82a7a5ec5c40c94a725653a7d7ec7)))))))
(br 111
(br 135
(br 104
(br 138 (k 7 15 0x32d110812549d6991147db647e26256ab13647ac4bf65ce4699555b53b8913a628da3e9024891f0d39ccec23d624b94e4897ecb44465d545894e5b97e629032d3cda4698b131491a0a5ac4a4a6912db8ace4be57191625f93a266b12fd9695a2647ccb49545275b689) (br 82 (k 8 17 0x11f276cb1571b13662a3f0b21b132924a5492a48996896a1acb44c32d2e46b6caa4351f32d1342cab8d93b5b3029c91b27467a2afabaaca47ca4b165a524a982896ab32986f2c2a64a868a9968556a695a932d27673bd11f8da168996319685cb4859571b276b7af1992049194a924498944553a10610b39924652507124a52d44889a49055158923f2544553931259cb1232c8328d135490b36d138525a4356747ccb42cdb2751236e929c92d2755369) (k 7 15 0x12d5b97e851d43fd625496f050a95b98f0d2548b8bfb388dd16f24dcab36c5b156cbaa85fb4cdb4785893b2d3ea1a0d34f90e51936b11624d946b716ebf448b12fcab28c8d2549d43428c8d26d625f93a892885896a5f9567b2f92523c7d4348936d6c5590613aab2fca713ead65842a6d67136418ef37156cb6d8b54150d89847936db32c86c4f0a26c6b1dc8f1565395a5fb2ca325a82c4ed297)))
(br 139
(k 8 17 0x16edb15a5196ed31312c5a66183ba8cc71a63da7d421a6a331cbe62cac36d626498e414bb99e6dc955252882cc4a54556a2928cd0d156284298b454951595833d6254c6c9d2dca336eb650c8da526d4ac8d91b4ecc34a4db9b94543462081a2b4d0d95b3c4a6375b25c8d9b6a556a6c2c498ab586162c3959461473759c51cadb68f0c74a526a28556193609354d2930cd585c949da5715434f2145ada4a86a629b30e36435051422155a5493731131a2a0a86ddc4d9314de7695c55a6bf21a27695cc49733892b1cff4a50d3c9114c44bd1452c353a25299ae62b6875b141a2a4b318d84f903312fc7b6987f98eb1434c32fe2acb)
(br 109
(br 101 (k 8 15 0x1e70a1989ab12a498a2ac32b45295a23c5690655a8c5c62a44a3423d4b952b88f0bc5f11d1f13847a95314546f4759c2751b548431cc9328d56129204ca208a323d36a56296906b7f28d5a97252cbade95a3e4c48ae2d731271fa389daa4ad2ad2e6710b4993e478499ec4da573117c1d50649a264da5c891364991e2d92ea554882a5aa910c9d51897275312822ba5ea5455561253c8de9323ca32ad62c70b23ca5220c6f26c52a5d5a518971e58e244ab95d49936479e4245264da356277) (br 98 (k 7 16 0x54d138d8ce4d9b45f0de21487509224db3c4f91e4d90e488e297073255424889b4b492a044110251184916c89726cb224acca050d524592465224c831fc97272495b286a529b3ca94c30e63592689a3e958a49869da83375144bca536454a547ac4274b18a8589229b2559e0999de56ada6e8f9e5131b2835286c90a9b09b418e75b1ac6c8d7134badc418be4d91e958a120c5f12e8a94a8f1432b2a93aa3) (br 77 (k 7 11 0x20a968972253a6989d64aa48529455545329299292923d4ab10934bc9f2758e5890eab26eb6a9e2de26958cf14a614c4a310ea91425895297968a525cce232cf4dd3111c3688f5711f4719da625d3aad) (br 74 (k 6 12 0x9719e47aaca5146c323e47945988a4d16322aea2d050b4beea515314bd39b291944eba4c44ba3d1f928295254499341364366272f86ab515) (k 8 19 0x558fe2b4a52ad0e639865bc7c6392eaaa565894a262528769f55cc32dc8ca5c4b97d5b1309f4999e0738fa369da26cf12b67a7c6793b315682055a9f5290e24c5b1cc63113226931cd42b1274c915aa54b84bab4a5518936396e7712e95946558ee52877184d928c2de6e24e3e2de26cf252549b3312522150589a5c6ca955a830428b2929dd1347d6247d135494a1cd4f4ec399fe61a0c5f1ac3ba6e1dece678ce438be3598620d6f2b21a528ea82c4c2a8936999e5bc7d5a890311156252897225522c55627654c7728c613669a2eb4d43505b48498d698b4eb66d0931ad3e15525618d32754689146a525d5a8f)))))
(br 134 (br 127 (k 4 6 0x14b56c7b0d955cac2a54a8ab2cd3) (br 130 (br 105 (k 4 9 0x46d9e93a4a99a62ad2fccb) (k 6 19 0x4c467d0c988c33d84bd9f495754355496d053747cafcccabcc43cded36136adada97132ac4bd5f51e66618c3a18c389b2c226ee32eb62b4c72dc7b30cab3159f1b)) (k 8 18 0x11b2668fa568d92d5251f46d1555dac4a9aa524cb9892e8ab06c326e929138f95650d864951f4dcc58daae2851f95b3c6c93a1579ba8216e67a4aaa9b17e7b4ae26137495154b8d9694553133d8630c4ba042aea5aaab0da4f2a565cbc928a759d2b2367731e5a2a5791a4c365aaea49132ac52b2c95996c397d7c98a2a928c38faae49596a489d32cc346e5f5904dab74989a668d91b2d2648f254cb54955e835325e2634356d96a98455972f998a533e37470228794fa6ca79ac7b52c358cf4da96a330e26558ab28c9d55d1f30e56295312975b13197987134ad96256998adada253109b9b9255065689a62a4b3da729))) (br 99 (br 101 (k 8 14 0x17f3156d1511e58946558a55f9b453d56448931ed7e8122652939446622734541555b49972feb657e9aa92be50e8e27cab97850956a5225fe4ccf7490ff4be364bd1f49cb1ae7475061689e14a4a2244e6244d4352d33a694daa91b4e53352d4392a2b7b25e93a36a796ba1a26a59252056b999335551949cbfa623dcb545a4dc446d43af8a6cccb4a634349e161564fa5cb4a268e1edff5d185529814e51bb298a19d1ba2aba2870b444ff969113fd2f92a2b2b) (k 8 15 0x5344cb52945a94a58aa64da4c4ad9e4ba2a20c6b19e4b9129b1132b5492b58b0c26d8654a8c1269b1ac838d915295199986b15cb107919ec68da5acf2526aa8a97cc51529656ab2864a6a6998ab1cc9f13aa326c77959531dc9724c9b8fc2c9789b1373312d509365594a930a54ae5aa38583d94a98aac296162946b5595d526629320e3626e26bf30a8c97e11f4a9528925ca5498b3aa6933d94347d361068f8b6ab9589d518baac6930cf25d266b4ac4fa5e9b89a9c19ea0a3f1ba98cf949fe14a5a97f532a694a5f1350ca9ccd71575364bd139584bafd4329c949b2a513e5399e445390f259085291754a9b8582da5f5b52c9b17f0b4ad46c5)) (k 8 16 0x4c462ce4b0e949b9a6a9da4889a78113a33a3669d149da624e54d526827fa237d28298957a2b549ca624c5494e68b6527685a227f8ff445ab5d163559462a8f261a3669c94536762c6ab2749b28e231512f4a6ca273134bf0a5282c69aad99f1b13b2f47c55a6f3182929aa89d58d332771b11298b4e8a2261eccf8dc143bab7852c34529aa3d54a5968b1a3669d9595294618a54ea3642d3b69d14679124ecb39934da296a52cb446cf64499e52c96564ecbf29a82b4c96c4c52acaa6a8b1b1574dc7ba6925449454959e52caea6a9044c1545554a5658c3112cb2d4a54d8cf25c895694e18a9d26eb395665c6c4c6ca4ab4cc38cf4c5a628573524cb8dd145594653b5450511678f62151232ca352cb4535123d91b528a099288b4d1b67c946299697c56569f))))))
(br 127
(br 101
(br 105 (k 7 13 0x34562558912acf628a86c9c54a332536cfc55c3751c879f8b4c9d2546e2e4fd6968a2421e7e68d3450d1b8b8498fe4595e4eac48f68a1a55c5489a36358fe4feee4feae4fd53a38b9a872527e89ca51b8b821836278a64193b55cae3d9575b11e41917471ae4eb3) (br 130 (k 7 13 0x1170a7d357756c3b98eb38d9191ee2f39236a5aa668a8a86cbc465392ce8bdec4931e37250a952ad2152a5a4a1a46cc751d6644cb4549a2869415151912641957432be509573b598f6514a5c5cd144c9c89ab693883a9a869d971274896da2e46d79465a315) (br 140 (k 7 18 0x13918e56956284b12b49398eab36cfc399062c526899ec1639f928ea6293a554754f44f557b9d142398b25023c9d4d36ebc96e6c314b15870adcad61f13a489265383f5f4688da347f22c8da44b624a8d314ad378db18f2b419af17c95a86a72935509f22d15420831ec791fe4f255dcc729d5555acc2bca28eab32c4b251485a489fc94da8916689a861bcee4589fe15716d98e27e792749120da315) (k 8 18 0x59a8450c4c59a9a8a87344d4324ab356d4d454c28caa7ebd4245463b1a5890aa1b496c6c91254852aa4549648dd24891b28698e59952479690d2a43f9b32d3cdcca490e2b489e1d7d11256ebc96dcc96a7294a228aa2f69509bc5496614e47d4d6350ca49528688996a4c9694a2aacd1350d7c27ab389a5293a4a85896dcc894f54f50d5418ea18da2286a2aaaa0c9ea1a44d0d22463a5e86cfe5b4b23693a7e12663a16a5968f64b5664b61a2ce223450d30ab8a1b2d8a8a534496c351127715b4852a7e86d047b2cebe42eaa29452a7f1b1ec28c9352aea1a94da2c4696ab))))
(br 89
(br 149
(k 7 13 0xc728e50a4e92a2286cb458a9296a7688aac31e5ab527e4fe828dab29c8b516c5898ea125349139c68892b4b5b0abe8a4e6fa15e68a9345b6939446ba14255cfd632235d5a54528b39a685696b6131cb196c6450b0a9ca32bea5aa294d49d694b49ca9288a9a96c66c289a2e28aaea5b1945cab58a1b37)
(br 137
(k 8 16 0x2b673054353d55482aaab51b6c1cdc355a634eaa55d5f4466e27e7b36cd14ec892b60a5accc2d65e22543150a0abb3722305556664148b4ee73171b6a0a2ea68779f9268885560ab6ce54d4f6765353b9b9394deae4e6ba1b69bcec5b24c57e7ea18ac6529197225614f6928c933358d7a0d37a998e097c5d4c2d9063792f2f4fd162d4795a5392ae99cfe76152294a9b09042f1332a9dc4149299ab48a8ff196dcb449a5a5952dbbb4e4b70e4b6ce284b52c268c1519638d34b56f1b)
(br 141
(br 179
(k 7 14 0x15b24e5b922638c750b0e8330e50d478c86d61d47bd98e6f18e5baac41afac3956b513b2ad26cb8bd96a7745edf730de4e5274a5061ad475ec91468359dcaf11d1731d4750956465454ed475ad7c16f5b51e8a4ed47bd85088e6b51d2249c772856ad318e6da925aadf2d)
(br 173 (k 6 12 0x1491274bee65052f4e6ca4e52f889334be9305165525114cd2f82a5ca4a2250abeab2722be82b524e525474fd394a53d88897525421ed5ed3088c9cb751e7eae98e4f4d5574c5415455ae9319) (br 191 (k 5 8 0x1654ed4913b49eb2a4dcca1ac2a4d7c5cd3ba1a92b0c1451543a9a7294a932d) (br 197 (k 5 8 0xafc5cb70b6c7266b799ea391c9784ba4cdba1e5c99a5a939b69792da197c8f) (br 203 (k 5 7 0x12d5253d25ab1ad6afc6452682af8a4ce527828b567e325265b43) (br 209 (k 4 9 0x2dd278296b732dea3c652d2e65aa32969dc8f) (br 215 (k 5 13 0xafa7e93af7ab33d335bc3b89ea86a9c9d2dd5b7e4ed8749c82c5d9e2dd2db7a5e5dd1799dcc8f) (br 71 (k 1 1 0x117) (k 8 19 0x96a666da5f731a654d2d19e9695d4fd2d99a5f73bb92e33d334fd2f6393bd385adce2e25a8c94335dce4e7751c99a5e31d3f4bc1ad262dc9d173bf4c50a222de99dcc49ee66f20a8aa8b5f20c972d4ee33d33699535265a8ceec45cc7b9854ee77769d1725ec713fb9c9cb9906af96a9692769eecee2f13349d2fb982da8a99a5f731423cd7c8325cb534c67adf193ba5bc7049ee6cf2c3335bf8e5cd872fa8e47)))))))))
(br 109 (k 8 15 0x14315e2b5429daa7334fc24cd32bd3b9b95682c5427b159c952a4cb4969572f4a44fca94164a9ca524dd3f2533396a5f1113794a5e50d47062da4d3371e4a1ca65b0d0aaa1a8accc99a2b5b4ee6e4dd292aaa2a2b3369863682a2949565374fd4534623334545ce673b4e428f1a9c8ff2582c5c28f679da2e9ba864453d5356929a9128cadcee7eae94329288a529dcfe8a1713c9a69fcec9fae2af8a971146a2d0e5b19) (br 157 (k 7 16 0xb9a9256c148bac3414b4a4a7e8b89ec44a2a5b194557f45c93a67734dcb98abb3a6e43dc8b3cfd392323165b2ad5b6ac864e95b6fcae59c8b23d9f2722f334a71a24e9fc5d334b5374a44e53da498b5ce7e96c64b4a728c9a29fc556225b1152529067d9d4756e7e9bc66c2d3) (k 8 19 0x5ac8b0b0c454993a6f5b1498296a4dda64b527454436928aa7aaa96b1729c436e69e9a2b088bdcc8acf4ad584d73727e53eec96a524de2e8aebc86a5e45d0d9be5c2861a8b8d188e2c584d645d15b9dfed62e645c5b34622a495b055044373f3715393a4a4960a8ab4c8baba869492d668c460aa08a15259b699aeb64b4469a29ea5f1121b1555ccc94850cccaf4a5378b891286322d50520a8ab4eb6bd8a112986a2b335592d45d1743))))))
(br 83 (br 109 (br 138 (k 5 9 0x15e6ca1a2be5e96d0cb1aa651a6e2c58da1cec234c92acb19bccc9698e6496313) (br 153 (k 5 9 0x25a64c4d29494ab27e2b53989c142bcc73d8a14bc444a95a49956528c73d9130d) (k 7 19 0xa6c6555495052269b8a98ab1351d3b42c5a4cf432d26ccdca4d352e16c88a0a85a8c24d4389a8e95b1cd9678c2a9224d52c728c314ad89a568cb667e29294b1c7f3654b2d2264dd2e2b4c73659e4452b4a5259fd7433c972926ca965b511550c79fa9b2d8c92d53e1682a1b4b10d678f649519a692952919257294bd2554d114167f4505516c8396a6e569458ca5282a4a28695cb6162ae2339))) (k 7 17 0x4a40b625b1cb596a674b4ec94a2c50c50c4c931ed8e142932d4c954825d3f2947949afe3dacf2d07f9695e93b261a689070b12d4cd2989a2293a4a0b196a5299d2c8b14362d2f0b6389752c4b52f0b86a8cafb36579064fd0b51cac86ace286c7255339fa9e4f9a20e641a66869ec68a1aa521a41b3e56ab)) (br 98 (k 6 11 0x1194a48f4f99e6392d4554631ca341c4c41a570b12d46d9e25d3e2568998ed94a479529374ac4648d96c4d62db) (br 104 (k 7 15 0x1128a96ad336d0b0af50d2e4991a8295a41877129464f75b15e4b92656906db22b3b52da61b6a5b4cbe55cdc4554d26f0559cc720a6b435262c49d16ea92b4b5698b16dc4c069a1abca912ead6994b50d3b49d56097294b555962af36e368f07b5a53f295564696b2b) (br 74 (k 6 12 0xc706b1eccf95a6e8a91eab29447906106cf29656af2266390695ad423c836d84956747b6e36232ab28e564ae2e8591b4ce2626697c4d2b49e1aad) (k 8 16 0x16a589ed5b4ec25c81568f62bd9e528cf294a3648fa449628ab6c2b50b2ae1a0a596a36ad2adb663a0c28e16286af2a44fab4cf31ca315a6798e836d84cca3509b4cf1ec7d0a550a0d572b0a52145265b553550545562648639529345d2b34d6a29612aef0511b42c6b4f937519173f06b18d2e23644a7d064594a20d2625c8367b6d2b26e95a5299abb170499b245a1697256cf2965aa593356d174dd2b4be7f0d56c4c86a2213e2772d8292b8ba1aad0cf25e3286a22ab14649abc1cc938cac5156d89f2a4931565889721d4745e862b4b12bece33e56db8d819e931cd428c916519060a56d906cf2c48b4bab419e42cb55728d1b56d5ac92d62611b25b136d9024591b44c434f8a592f2d22cdb86ab449c9b8914bb6c49d2d86a048b5693e54aac56a1aaf2d5a68f)))))))
(br 133
(br 159
(br 95 (br 105 (k 6 12 0x21d52bcab28ba33451a35315247da28bca454a2f1b12e4a8a12552610aa12550f0d11147e1aa6a56d5) (br 137 (k 6 12 0x499925293d4b62257e5f0d12d5454186d8414b0d15d2f6f088a84a52d425a9d2629cb52a4c6204934d8a5658a745b1c938ee3d94e45926d5) (k 8 17 0x57d4a2f92e870da2f94eab2fea79ecaca2cacb2c5495e538da6384694529ea71f53d2b4d893d8cc715c6b29d562aa8cd8d96630952858e4ac775dd0d2b892949554144b9a32d4ad024a48115c86a24c5528814694f56d054644a6b7174adaa11637c9cc70dc5710a6b55a8c4b4461ba7657850b1cd145d364669e51e561bece1ab43a7767142968d695b1ca755881112a514eab0a68765ccc1425294c37a3e6b32cee1b68a1dc9e558c62328ea52285298f9b45586d5096b5d14e449365094a2868a55c358e28c9b2ac2b4d2a29570d408519b269514ab14e4b9562590ec7459113651f2c693b164dab68fb1d2a315792335547c489023c93657956529130d6889ea337f2529dd6d1f4e62e93))) (br 101 (k 7 13 0x2ba54d350d0892a6be29c890f6a9152ad0e6af4b86db1454b1cb137854962c74ccd93ccb41be5a4ba340f694d165a4b4d12a54a5352d4291f47485aaaacaf91b31cde509465395a29cc74b842b1d554acd155c6427d3a468d12055a538a0ab555549752a44c5534513a39d55625155521556d3) (br 83 (k 8 17 0x22cdb1925aa8c23e9b638f64a8999d4af47ca3445475482ee258af130dd8e94aa496c35262862f93624e26c72a51662d670631ac9363aa7136da5c4648fb25052858e31cdbbd9192852235464c4d7f1936750d464a553354a35ad2c29497498a627caf24ce63584db1c912bd166d845c34d589913c584b5335953b50d130f92e9336ece22cdb95d7c24d6550c31926a1c7c39cad8e266a1a3e95b1cad868b1a562fa4ec7459a250d3eab2524ed2d568d1558db588db57886aea88d14d10a757162918f9652c2aba9b4535656324b13562627ca93456ad3) (br 137 (k 6 14 0x9f4e850aa4d3262a0b24d98686dd7d4ba99aaad136c70d550ac4639a6b518e31cd328d6ad1093294b56389717d5fa9a1ac5) (k 8 16 0x11755cc711731d46c19573446731d17a191c2ae6f61cc721d464988c9b43699e6f19252a2e5494663a5e86770771bcaf51aa619317254a92528bb6cc72ae865f129445175191749aa623b2d4cd314e464cbc314ad3465a64ca51b30264c5e879708b85cc7cb82b687974b9561b26895f432386c95e971bcab2fe2c2526aa374337a9655dfc36d2ebb8eeabd3c2f8d65a98e1529b31cc631ca6434d131ce650c63558c76d8af31c2b5433694a2faac9718e3be8c5792f934986895aab0c751d174dd2ea612756a4c5495e869dc9533c19e29aa495569629715a58a2cab157569121b5575796a45956d169c7c518f25a992324b5a08428fa5a9414a9a26b28e9b55811d8eabd0d67156b3ccc77af84499e4391677112af17cab2551f345a72b)))))
(br 141
(k 8 16 0x36cd1153afa666287751e1a688c73465e2b7412b7053262e504d1a7a6c1b53d52a1aa6822f3952ddc93a5e9cd6c6898f4d82886a954d4c55f345562a4b391298e64a9927855c4b3ae298b6d5d434d196898c5d4d345a627d5b34632cb08296ac520acba9af632cb1294cf2a6c75ecaf6d83ca5a64952a52257725ea09a662b3e1a25aa5535a31f1064984a5261428961c5c294ab49b1eb61e56b294999862bc972a5a71713665916285292aca54995f59e66c798847d8759ea699b1e9abf)
(br 153
(br 166 (k 5 10 0x55d6118e94b4468dec624d94a65a829a634ef6db222be9b6abadea7d4c63a5a69a82a7aaf2b) (br 152 (k 7 14 0x1454f52d0bd9dd53bb913b3a5627ca92554e2cebf2837326ca0d0ccb4ae8e17bb9afca3a7acb44d2b938446eac95f4d95cc4d94f4b24e53c14d3a7c3428d7ea19964daa6958576fe9b2a6cb50c32eef673232b30ebe1b288946bf1871332d2b93b1c96a9e17353d3d674ad1364913829a632d2ba3b6c5f936a1a5650d5e10d82e74ba9a77151596325416ca7717) (br 82 (k 7 14 0x4f5454a61abf2d49ea1ac925ea2a2eaca269cc141e5298689b63d5336d5268cb410a889aa7922450b261a434da4a88892b0d50d52434c55553d445594e52968da44f505b48aa3caea4e8b4aa6a3c352b96e848695944e0a3465a0798695268d449d22e95abc8695268aa695cb6d393) (k 8 16 0x45d534acc721a63a9c95344435055492a4d90d539174ad5ebf10aa114e58b5428ece2ac3b9ec47659365fa2628aa89dc5395f1128a6acf42bd7e4452d539114a5965468689da61a51d5732d4fa98d1888d3cd65de86b992989a9c2a4ad4a65aa0a32cb04ea0b69b890dd1b1e44d43aeaa69b6d86592b692d265a6cb3a26bf8b8c763d6751c4461a4acbc9f54c2eea7b38b12b626db1965fc5f7a18f67089d7eee94a8252c6da236997967abc34a7d4c4659659d7f17d79451cc814a44b65e8eabe89a52aa891a3c349f54c539196597e89b1c4659644d7f17d08a1ace89b6c6d1566da0495102948bf32d1386aa4415969f2ea2ab7a44ea2c754c5fc5f2697))))
(br 147
(br 104 (k 4 8 0x102bf41428c8324d7e2a4595596a5060aa5) (br 139 (k 6 13 0x15ebf226c58c5152bfb9965b3b1e579136ccc4518932bd7ea5145364af5cd3b5fd6ca09a72b032942a54c4ad2260a469511e4af5f8569633169b2ccf) (k 8 18 0x11328c89a7aa104c55753b392689946a70a52243c9b444a0526358492044b6cea318cf610c791532d12785558a3051d9e62a12ad5b45afc21c9f44ca324d4a44cbe368bf10c933d912cb17ead9054f62654ca9aae3e659414bd474f4aa4edec24ca32a645946bf5fe6265a264f6b629d9f7117e56ccb44e62152bf3251267d740caa95f92a508a74a42fd26a98ee29d068f99689ddc3c91254e154a4b51128e2d32d444d9b3841d9f5e2a653cb95351f16bf2bea894a1e4a5ccb5e3d9a7732222145952d113657f4f152569b23668a9ea8ecb111a5aa2a9c4e622629e9a6cb53d1fad91f44cc567c342a4491646914246a25a9125a2a8e9db649899f399682b59e52cb42e36b96a233114e6197f696492509db59aa9ca233112a13f734b55acf6989e952a533c276d69ecc6832b)))
(br 162 (k 8 16 0x17e65a045397e65aa4b38a6d4e3ea5a5f850b3a3ea720cad26ccb548ad59d0247cb3ab74b4bf0adb296a18cb6ddc429d6d55e86a3a3e2955b1eccf4c45fa2732262ada3ec9dc858567a1a9cc532cbf56d532c2bac7cb5aea88d1ed22b4c559ccb25ebf47db30d29a365195a4a52deb6b42b8c948cd368e56d4d5c561466af2b11f34d5d50d056daa614a98c7c5dd318fafc8cad252a0a65a63438b9414665739) (br 165 (k 6 10 0x8997e8fc5d4d24a94a2e89d4c14c938f957898c557ece29d5f2fd47ae86cddcb398e62d6d31868aed0c5f59ca70cfa9a1b1f6d8a5535194e5a32d) (br 150 (br 104 (k 4 6 0xa6cad2f086a04ad94a945f96263a5289) (br 134 (k 8 17 0xa5abc7d5f58d2b049c3afe16c89bbade18acf14e892955b5dd6f638c7b38afa5c5f33db2518c7314ad0c5b4a94b09135b1526295abbb3eaf43326b7ac62c6b0da59318e6cdde8631d675deb62b71333eae14aa1146a7aacbc2beb9d54b4d0d5b978b4cbece29ccb15b13ab957a9a573d031aef970dcb4d552e2aa97ad84ad4e5f95ac92a54b4718a29ccb3158e1e45917e4da86891672fd4ec9a3892d0cbf545b226cc532eb651ea6214c5959433662731) (k 8 16 0x27cb3961aba8e811529d14eab27250d474c498a7281cc8814bf5a156b7ac71f23e50d5d5f11d4b95650abe5397f67548bfae6b3ab6605635be3f5355c55d3da9c4d5f17e5098aafcbf0a2af432fd2f0c992a3347b88ab44ca30c3afa8455a3a8cb2c1b2a55096ac52fe564656955c28731224cf30ebf2b2aeadd9d132fc2fd2f47aeb1c56a3e54cad408898fe97a8e9728c7b2953a44d2b47c61a6c25ca1549628cb2c4e902165394ad4ac563852aa48157652db))) (k 7 12 0x13134d2524b1922e67d048b892c5d4fa99b668d5426252afd4347e2e95b541574155c6ac64d395929356baa9d342bac74ee4a8ca5e495434641a75351d2f6581b6fab5acb5389865a1cc48ca876933e2f05))))))))
(br 137
(br 138
(br 134 (k 6 9 0x6065aaaa62a12aabf17e50b2434ec26ab122858934af21747164d04506d25faf26c941508c4975751c59353) (br 149 (k 5 8 0x9bad4c9464cb13aa68abaff5fa994d1c66e4ddab3b25a349126c9931d) (k 8 19 0xa728cc532c4bd02529262556e4752f67a760b74d8d55351db0a044ed1dbe92dd0ad652964aba4e6d0b75f96a50a56a614a5bcbd8333d3b12a2dd6bc493756d55b498d5843916469bcd4ee2137a9d8428537a9a245bc66ceb30cb3249b2de5e4988ea6d9e09f2de5e3260a8ea6c475269793e5ba2c6c9126497f1b06d49a5ecba985996ea98c64f9268b46ccbb3b1c4dea697937276764153734cd220a47d7e69a2459c4848961174815a93a79166f24bcb72d4bf13b3b34e722369bced054bc63ade32d111e4e85a66e9cced1f364d3277194b44d88d3665b5759969365054659664864a558e23f374b51955d864b5051a2c50a782acd4a364974b495464d35b84b46924d3b9c912974648d93a8eb4d62db)))
(br 147
(br 130 (k 7 14 0x15b46c8b4bcc332c1b526ada5e6199e57d372725c68288d8489272ad2fd67532725fa82889192fc8cb3d8f5d2bea98afa4c638d849d055f5dcb735852eca96accf616e934588b56d2f519a73f06593b3952d41a991923ccb2ccbf639416ac5c9fa6e25f434dd4b116a5cfe5a5cc596a2a9164ab88b1aca1b2952891425fb2662aac34294894de82116359976996a32d1) (k 8 14 0x999ec8b14242c5ca4ca52f0a5b068dd059e504d1b5949618d123741af85ba948dad4c55d4598f65b98711556a60f64eacd6b32cc746e5e18e812ae63aa4ad8892fd8f5d36aaa8b55998f49112d194cb45b8b3324cf57cb7a48b7959a211b59d24cb3465e524a50bf22ccbbab1224a72c70b52b4bf22cd33796e52b562e09d34eae65c5c52b442cd6a2b54a6ad26533d1864a59e2526892ab72b4cf30da615aaa94a6796e53ca5924a494b0d7e2b4c333d55262a4a5261afc5555b94b26a64cc99a7f4b55460ed2c2aee98a7e67b4cc98b8bf55451b265f0d))
(br 141
(br 99
(k 7 14 0x17c832c4498f2a511d49ad49c92d88a5e30c9336e0a0ee934a9053556222c9b5285065a23d1982a4c6b4bc8326d6aa108cb3d539f84badc50586279bc8e96a8cb3e6e56ccf97accb58de4fa5ed113ea591f2ce0a4cd1f97a32cb25ebf)
(br 91
(k 7 18 0x4449347c24cb12b49b2fc4ecee49a3e88ace0a1dd11654bf42849afcd3325194a8132449736d4a415196a91962cccbc94f4de92b3a1a6d89ed24db43522a9e7c47c49a0b4ac8b0ebeae64451f698c55d4954f4d58c939829938d09e9aa919b81325c88a3e910dc49699494cd11165791e48f926a9091599526dce60a4ad937b06f20d662a57e8c992d90955489ecfc97295a2b5)
(br 155
(br 108 (k 4 7 0xb325f0d59c2853159986db4ac599b73f) (br 153 (k 4 8 0x1115042636ba4a56c31053169a9fa628ea22db) (br 90 (k 3 5 0x97accd14ad3f) (br 207 (k 5 9 0xaf922b329abab329c9b5932f6b3a1b7723e48a9531) (br 54 (k 5 8 0x13d4ad0d27a5cc97d26eacc9895e549466ba4bd415753d9ca3f7b) (br 189 (k 7 19 0x44acca516695b3d3f15a5898a5f965599aa142db9ea3a20adbae85724da29591d5052f8696c1dd9e178cfd5b2ec18cf06ede2cc9f07b3b3589daccb1344c9314bf2b80486c7c2cedec18d61dd9e8f84c9e9055353d326a2d29053553d9c8db5dd6b2f33bae8948c91227ccf1429ea44d55998a2cd86649625f8dca49928c86da7f053553d9c8b9d051d4eeba49) (k 2 3 0x15d4ad0d)))))))
(br 179 (k 6 14 0x9315f498d68facc41b0ccb34c23f7b6360ab9a9664867616329691d998b34bcc35aa5c5994a5a91c99a729f8d99696a5363215bafa7cdb30da677) (k 8 19 0x10d23e97abf8d25ea7a3f7b3068fabe499873319eb525e9f94147529af906b98db30da64a4d99693f8c93f5a91915f6d9a2869199fa5e8f9b45998a61962549246993982a32911b64f67e4eeba869873327eb54b8ad2d4d30da47c93488b19996a971388c9b2db3450d20a8f92ab3324c530cb11a2b51b95f34cc94648c8db698c94652e6d25f9f29669a32910f6419a66592661ccc61b64ae36cd14344babe699928cdec8fe7c82a964a9a634632912d4b9b64cf7721a9f9a26d9264152947482ce55d11dcca7212e344e60a86a3a2cf1a4914982b628ea1a910b34998667ad52f87)))))
(br 150
(br 151 (br 134 (k 7 12 0x31c285667b0b33db0c3c8de25cc7418ad6493731d42295850c750b3c50aced6204b727cc3d5957192b731eb69b14a619664d8ada24b3296d68b0a134461948a51c8d22c8b73c8ad6c992db14a4097e618f659b0a4467ecb) (k 8 18 0x1695355b1964fb1645ab6252a9ac27709d59a9ed69b88b26d6e64d242d36b62c5993e8b2af5ba4e3c4dcb4897ab96b5359e1453992b08abacea65ad8b4ee6f71116d5b36ad9969dd9c5f8c9336b5993492dcc327d3630c9b5ad161bd53658b329ccb56ccfb3b1c20ab356cf659d719d882acd16204c7275714d87b65b445bca747d5b18acf2cc53a3ead8a228567572494a2aeb347ccf2d294a9cb60ab535842a8dea4ca4fe27467966add4c2359f376c9612cec7ca6660753254e9730a4094429c734b99241942cf63b6c3656955caaccc59aaa57b08d9584ca28ce65a8c3da4d92d557a98b329c2dc9fcda6c4b8dedb222cb2fd8f3f)) (br 157 (k 7 14 0x2973759d6f0bf529425ad5cb28b334e6e585935bcb7cddb2464cf56d4d2969e2d2aeadf3761d4f2d95f3f89329c9ecc55b534548f246aaa5098ab32cea5ab89d4a666db1694666e2bac5294b3d9652232c52953a534895949ce1505a9862da519b8b441a65fd5d6761d1e2ded594f572dd4f59ea64e8a533d4d9bcac6c96a62d6755533b08519b36f4e8c3da46d96ed92d4c1d5ea73f) (br 148 (k 7 14 0x5a459eb70d2d2a6d75491960934b97ed1a68535267f1a5662aeafd2ca597e31b2eee57eb6434b356cf7532222d4c5a48b34cca3868b563b0c5990d2ccf64589f31c4bacd36b729209f3754d67638509936b2bf5b1ee1acf0408ad29e1aaeda5a164d2e315655569a1d4c559865654a916cc71fd9e2a4a11e4833254adb) (br 130 (k 8 18 0x16b4b62ccb2cf5b0c73452631e9a24e7e505660bf639b2518fe934589f18d3623e9313f7d4459631d8759eb61674b26cabb2d5b3dd4ca5ab656ccba9ddc8fb4ec7ab76b1665dd674de1a63b0c5ac7b28e1a2cd3f4ea6e6395b4fc4f9a259d7c59dad3657d16b718e2cc9f15b9fb1d3631c7f18f5b359373d93754ca9accc7b58b31464d98a59b1e96cf09356d2e3d8972cc8d314c32a4b712e3dd5c9215261d5cb62dcc309db0acdb22cc6f3f94f2937d2830d0c9366e2298d337998a993ea0a94a7ae64d99652aa4c32dd8edb) (k 8 15 0x266a195731e7e9887531566db27e6496e49d7c6da5663b0c6d98ea5a56cf1a2214a530c295b68fb089fa3ecf10a5b94a5490664b6cc3638ad2fc79152a504aca544992adb487513e679121eab45529553653161b411491e4d932489bb889585755454fb4a625d5436798132447eeb699f8c90868ff85c490a28a94c4f54599a26152b63ad4c51872d70653d859edd683530c754ad217f495a4c946435aa8c732cbf428b4d247918f196283270a56a94a9afb7516163d943cb16834d15217ea5214349b2c5a9895aa4a55dd6e25cb723459996469d48c9425bb14856d875294852dcb33159e15750996a92dcc5618812cc59936b58c33fa32c71528cb456b11)))))
(br 156 (br 130 (k 8 17 0x2223b9fc934d95a5facc889266ca944d95acf1363495baf3673f0526faaae65afa9ac6a19535dc9f2dd3b2df1715adbab853acd6727c27c4ba9b1cbdb16526d7170a6db9bab62ca6dd4d3b724ba8f55b9fcc54f1534dd662f6b1acece16e9b32d676389b9fdbf65c5715b6f33e2e2cc8b1eca9ac29b9fcbc4bc8b9faba2236f286aaa7e67b55378b9414bcb763856cdd6131db7192fa2a7162631759d4f4bd8e2631731daa14b5462eaeddd415366f33) (k 8 17 0x14959d3f2a73b505292322669b12a9fc6542285314fca55fc5c2a4a72cca5315294bc18ea728cc32cd2aae89554d05422f77326d3f54d37aa8b5cdd3ba58b716f2f4ec95b0d7e5bcb1b1d37654b7ab6a58b5c466e97dd555356321ab3b4a51169d34a79771492ddab89444575556ae845a4cf2969268df62e059b0a671e4d34fd5d5566f174c6ca0cf4fe2f3755531a992b4c51934ca5a68d5136959b7374c46c9975597867c5cc74acdb26f5d26ea59145917eae9b49bb46533d)) (br 165 (k 7 13 0x2d6a0b1f0d136a8b1d2b069c35514fa575f21a8ea52aeaaaa08a1292aaa83053253a11dba9ab3d0a56aa1b414a5553c882a830d2eec72ef37a8975715554145a9495454182aaab312aaaa5da71716f5462eb0a5268cec4c6a654c8ecf59e9da324f62e32f5345e3e41488acb175348f8f667a2f539ba573f) (br 168 (k 8 14 0x12f4ec26e5e9dabb1122e3dcdc4eaea9b98f310c92fd1163975446a71d2c288a6f3d1538f87b62e6e54e6295c349b95731e3e97d34536e29594daea9268837c157355495afb412fd8ec591d5754d556c21118b87b2dcc3b5abe57e62214ad8ec149fab7550ad1d45d215558b8cb8e8a92848588b4c5e56d5760a62989aad061a4153122eb0cf457d8b36e1a62cdb9ec44444c5415b66893db8abb4d29aaea1a8bcae6f33) (br 159 (br 158 (k 6 14 0x356e28ea6f1733c9b98edb23aaa9aa45d579ba576526e32cdbbaa875f54d611263b9974d0b5355a68c88ba32a49b37b142db4ae6f110b2da4a364aaa5aa332f) (k 8 17 0x2cb69365534bc5d6934146431d533546acbe82505176066e1b697d255b5b666ae8aed24a9aa863a832f2c2aecde3226e63aa4792a6b7889445ab69694b6aaabae64446a78d98c142fcd34a9419daaa82b6635666366db1715ddb366d5d18b11415b6446bf339b869992db4ee56584d59782dd8eb09ab2f574abad3378cd342fd92325196da222fd021b637c14b5324bf6395d5d45fabf4d446a66ccbdf14c9444a9a2fab19247d6e8b917d59ad8b069b298369eae5a6928f94d4c6222b4b36cb6c55ebf2b9b88296a5f9a69b62c2de2f3b1a68b16a69cadab1d065dd6bea198f57cd3ad905596da5a5054dea61971d4ad37416bab09054cd1d2f6c596645ab665cbc32e5f5f4de921972f25f75136bd9971daa854aa6a527ccf2928f8d2b72b6b0a4c5f94256b24b4b26a4b12b0d76830d)) (br 105 (k 7 14 0x2f67b0853ddac56e1a5bd7d2b0ea4a859c356f82b6c8f9425fa56c313a6896a949ab3b232a08355674950d418691f8e8b53567aaa88ca1b494f5295575e4353d4651d55529d09494f555283054b93d2d45061ab7c14a4af294b566317) (k 8 16 0x4a8d2db1ec3144ab5682a115d55682889558e949a6a63051aa574c782c648ea9a3da0aaa94ac91bd82a6e2247b295923463220b3720d5faef3c1ed664b95f98949a695fad886c151914ec96d9194a596034b6c7b4b9073707b294b32b552244a944949505116cc14538a23d94ac913da492aae98e68c653a36c57e7a86a0b7768482a948ea0aaaa7b310b8a5f4982abeaaa7a94d6c4e942949934d188c31928c92edb62c7b56c82a528cb2c2dd174d8f6c58c9ad84b8df0528456b25b60894bae705285969d21dd45091a2ba54d05114c4aed360a2552b3463264943263552baaad04ab9a2446ba65cf44367a94d6caad3c6da52aed36ea792b62bb3747ed6afa564141a54ec94648ea22aaa528295d98cddb621b3d4a5555365e505194a5372eeb4ab6b6b1b4957498d54a1c762f63))))))))))
(br 139
(br 101
(br 140 (k 6 10 0x112275674531cadca415a92d14c7a18c74a69615a88a4b459dcfc9f8ae34457ba9a65244513ca29dcd14e98e2b6aed14a2b455594ccc5dd3a63859d14c7b4a7f39) (br 105 (k 7 17 0x35a8294a568fd153d1522533357b26c2a364cd1b56a5c5064a4351bc38a1aa69da2369554acd068a4f54147525b8cfc318de3d90e10a932055a46d6224c7b21d7f31081224b123446e457d0f4a15068a27293a37454750db2899ca50daa9552a91b18c6f1ec4e9129f2c60a2347b27e4ab30af274a34694243926126732751b5897f15) (k 8 16 0x24d5330c4fe8a4f54b334ac598a536d332d8a1c955d4353daf88ae5d3f296e618ea12bcad2a4a55f93b0971b50c9eccc49a669dafcde2a4b8a2a9e952aea1aa13c8a2aba9ea2aa14691b4355d0a556b0b454553d18651515296669dafd2f4132eb9b0a9e95315ea89539fccd7f55145368adc9552b8a92aea1a9e95b15e3caa3334e4296b71b11d4352651cfd7f4b24ab3a8654eb69885fd4e7628a86aa77516711214ad262551e43293656912198b3a58ad4ba744c61ab782fed28925cb34c68aaf998a550d252cd8527699a87319c868aa34531c9d8a850d2f771115266697a4f5b1435255b516822b7411193b496dab34563705)))
(br 109
(br 89 (k 8 16 0x27e3d12251277551624dd04408fe12b9bcf52a2a9374a4afc6c8152941294552561a4a50d46e4aaa9391224bc6d3fa5a84999b2435427909dd0444c549112a52a4aa19ba3446d394aaca4a6aa16f33868a08eb394fd751659ba3f111023aab41d6724f4d1888944b91a448d456a568a9289d1a44d16c4693aaf12a58d940fe5307d3b1f28b118ab4c475554c434949449113c949475b30d2d76f141b8b3aada63379985255999ad6ad1335686b7527e68c468a27468d162a0ad99cdd6f5167252436511bbb0a8acdd3f26ea1cec56ce5258dc1482a3a92873a285d511999b2a5cdd439f89fd151e4ce5319) (k 8 15 0x5dd3124d2b99a36529335880de669c8b15292e94cdd5a7714a4dd191264588e43b267e9c8a514b3315e4590e63cfd431f13da1a768f858d11ada8c82a6e63d0c498c63998f1f9fa5658c579624bd0cc730d674ae368aa3c8290a5894a569254751f1624f5255696f375bcc79f94324cd34dc2c48d69c7d114ec2a4b1294ba428972955a88cce8a958970cf4c68aaa93f4c64a52a846794a5698f059ca2a9b0b11129d28cb78a82949328cad3bcdc56c933bd0c6b23d2e468af27e8d94aad828ad2de32d127e52ae6afa96aaa1a4dc30ca39ba6d2e284a3468b70f29ca6d1f828cf23f3f4ce32c5))
(br 105
(br 95 (k 8 16 0x9ea4b4b22c20696b31458fa4aa9ced2b09351c4315ea6958d7310b786902949aa52d1f10e9b4ed2e18c4d9466f1027b2564da34b759824c8758caf3ddad1f0f63790e49a6d2b4ee63332669dafe95a632706f26e8e998795ad2998c6c525193566686aa6416362671b09599c34498aea3d4ee652c6b4cc56696572de6e16b4b4cd3b8fcfc4a91aac892c4ad211b4ad1f4096645a84a9a8a8d8b2959c88d2851315) (br 89 (br 143 (k 6 14 0x2c4b733caf19c731bc8cad29ca2a1be664b16c4ee729fa66a9a6c6b2768b0b1354cfa2a4a2d67e99d2c99a1a4e62b2b) (k 8 19 0x1153545b4343574eb7a6c4da4f5358c4c57799d9c8b1aab79024cd2586aa619ea9c9d2524ea9aef33b3d2c9381e92ab515ebb87b27d492553733b9c6c2dd471ddaa399114c502b78b54ce364447fa99150b725e6657a8ed52049c9cc8b46ecf3b10d2ded615e7b6cc63a5ac65655f5ad338d89ba984448ea3b556f46d539d8445535de6692a4f4b22a1fc6727caf25daa408e63547325cec2bd27a59ac8b15e9da2250c6ecf8b088a8ed59d86acced68693b5aea633d6f1ad338d8346773346ecf7f0bb9627b15922aa2c449f1dcaf3da6e6628eacd1555494b9a9288cccaccfe962dc2be665b8ae679ec1b6cc338d8b5515159dcdc1dd022ea8e236af1dd3b3787706940b3c3ba349646d6b52d3b4f93b5bd0c409114ecafc698d354cf125c6a7c75218a15253b588a1444afa58811aa8d8e640a1aa0a7d372b)) (k 8 16 0x1ec2155e589865dc8556c6d3b0852c442962a1988a12551b49d9e2bcb52c62b2b173464ad9d8be358569625796b3fa591595c7c4091636a4a204409ec9f5789f1dc6d17493589255489f9b5150f6a95a9593252904a952cf1472e4aed694ce42a4da949292a4bf3308c9b5734995e4f8b4ae68cd0d3b46d4b6791f28258a4d732f9655cd4927e6f3f0af379629756a6c9d81f68686a4c8725c7b22536136b52de2a26cbe24c8735ace25c1629d9dd269b225152de3e45656d1)))
(br 141 (br 89 (br 130 (k 7 15 0x2672f5c6e749029b269330ecf5bd9d1a571b9b1725162366ee5167e61c9fd152f488d924533d78aea4b716752f17f453d947a09455462b371159ba936712621a7ecbaee2d49167a8e9993b51d33516da297935de8228b996b4d18ad0ca0acaa2941455456c8b6ab333516225cd414be935b) (k 8 17 0x31d3312ecda562929eb2e95d14a0a56d931c52a2b339b89b364c722b33b99334dc77514a28d51149d53afa844354527a88cdd434b04fca550cde8acf8a2abe8aa8666c6a341e92a526b6959491863d9a35b2926cd0c6ca232ba595b14b4118e24a82accf55d3552f47515b99432832547468c56be28295a2b8725661531a289551d459292b4f62b392229da92d19bad49d9264e4d12226cd7d6a5244fe72688d337468a28de4d98f5f5095b59d2bd788aa563d9ac4fcf6959458916e34a568acdf4a65d6718f47cd9535153f0d24d9a25bcdf2259d2b22a95cdf0e4c50d4ad5b15b4c5152c87b379334d98f37be95d4955954d395242c8de4993663a7737b98b1a6e931ac48ada9fd1d2b0f649d6e9652d471bc49a6cc72dc4ef1a30d534ed3663ccca398ea5e6c639365ba5e82bf)) (k 8 16 0x4dc2c51ea12b411ea12b66eafa9664cac15f152cb1a4ba9698afc2e699a85492bd3ba08af5954928f3b26692d6e0a186a16487328653222b9a933315ac39b867d0537326561414396f331cc88b0d7e9b08f25cb79b882965a352d315f9331ccc352c152a15266661cdc9ba972b082c44a14ecaf998e661afd367b0c7276adc154b3253695825389146b698a76c314c6b5fa2c27ab52bcad4794b5f95b0a1b9949afa9637d048d27267912528b68aab70515ac908931ca9508de3c91a4e589524a95a9933727e226e64a8a1bf88131c95ad8c7204956d66252afd3693)) (br 149 (k 8 16 0x2fd3328b314e41335798e58a866e5fc542be962bcad9ba32cf0c75aa1a31d7e8c8504bfc2b428cc95319c850d2cbf4de8a2d4b195ebf2b719998639625acde2ab31699ca66139a596263ace6e2ccb7a08989654b06ba598eb35f91d8c9ec5f91a0b39cd068a4e63264a2a8b1122bc9d59b42505459885658da2a4ab333d319c99227244cdcb53262a9b2669c82356667a97454763230ab494b399b8b3166b1ccc1fd3359ce5315f8b3295694c4b1a633315f275a9922726c96a64cde2aa3) (br 153 (br 81 (k 7 16 0x2bd8dada76a5afd430a12fd3b2193a9b2325f87b4fd632be6e464b50f6bf4dc93dad53ad8154f6bf23456284762592e16ba88be21ddd270891ec4b27eb6af2d84314246a743d89631abd3649d9f26c4688d4a912af07b50a76961475fb555328a9fdfc6aaa76720aa5a7676b3) (br 77 (k 7 16 0xbf1522c542629e456913511428a96256a7447d393551106b1847f8887b12cc327d42498ef754ec13f0d4f6226aa73513c9194a4a91194a6226a9e67e296a9c7c2dcbf8aa82c1d8c9b92e5fcfc52edaa0d448626eb7a052917e5092f0d0ead5578aaa1a4e62aa10f2549122a539a089b9ef0648a2b050624f692ae9a24ac653ab3) (k 8 16 0x1772c4ad15a9d8d6a5c7c358815482a95e8a96454ddc9790cf69d86b2a35ba5afca8893d44795f951dd8814a50d4dd5e27c5ae0a8cdb49f8f24ea449e9a25fc544996eacd04d611268c14b50af9beb71916c5adaaa096ab798e86dccbface5794554d29ad89363afc889754fcbf58c1b8b2afb5cdc434c7b9a6e18e58b0c97ddc5fabeb79b0f2d581cd635fd6d375ce7e5cd3a2829bd6d5f8b3d97756c2fca186a526a8ad12d6d55d02468a12249f05e273dabcad89f61a4e27eee3550d4a481579e46a90247d435061aa98aeddd475666f511458ca6e2460a4148ca349e912a13da76964fc8f89757ac617e7b9fb542b68aa5a0447d3f5457e2da97530d5315458c8574a960d15be9ab7325cad82a7676b3))) (k 7 11 0x36d2cc54c431cb523e96142d52748f52e76b31476aa8abf17ea28bfb39454c5258f89ea0a56da433e96bd92e465059dddc82cc6873927a628b5414c94d9161365a94262cdcac96f411733689d4df0b053242c9368f951a2955409aa9bafe7715)))))))
(br 147
(br 141 (br 105 (k 8 16 0xc916244a3264a52790a15992a95a92869a3991665f9a2869924a984524c9a8b329c92b434d12488f21c890b32859e9896c5c5414c7324ae7294a92495490d34459a62a933864832c6e6459902a4b6295a1a689241dd5a2ea22928c332cd12ccbf21c86a9368c9222a916698ce45256695a1a68929549319c9253a32cbf434d142d1427d662ccf65e488a93751129d094a4d455d23e49e1ca9a76a3a3f9315a5f96e4f96259e348f9262dd3bc695f2dd534ed1f51f26515654951d43461cc8b74ed47aea73c39f820475478f6b327d9e910bf5492b20d3e11e359423db3c9f22296a3e268d6ab5985f27cb3455a2b5) (br 101 (k 7 17 0x1314fd263f126b9a968295d5b0a2a4aab59a2a4ac9354eb654e7f4714318c8363a1a872b614241956b368d4f50ca5d4e8e9f09fa62aea7a8ad051155ae62cd1582a338f1415cd56234ab96a0a8cddc2cd774fd3149929416b62cd3f58e8f5f1158ca0a5597e50e8e415192fe3f3b0ab21eb6a3cbc2aca0c156698a2ac3) (br 97 (k 6 12 0x12fa2abe9ba828e8b55165a25aa5c7c4e52f82d6d43a9acc286b333e0aa3a5e8ec3433e3a4c4cfa0cac2448b2829bcf5192252b598a1224ee282b31dd2a2ccb127d1ec7) (br 73 (k 8 19 0x294a1254830a568a3cad14a989314561abf02dccfa0dcc46c451d282a8a96acabe8ee3c464cfb99594654b8faced5cec52e3f472b2a3a228ea7b7727b2950e7e179b9b1f452d467b1d4750d3bae896ac64f2d4c2a3e4ed1f9fd049da3e91455a226ea0a333b25b5f51e9227ccf63d4750d774761a56c2736131cb147d2261d5f279454e5436cf5e8a9395153b59cf7051672fcf68acb4488b53d97e8fd2c5f8492c5774a63e98a9247d492ff2e4554918cb1a1d06a6b3) (br 69 (k 6 10 0x1424a94c632b48f20cbf0b147d3b2755625719504b9a3e8895f054b59e23e3ba44c75b8979575b4eccb8be47b3cf6b3) (k 8 19 0x13f4ad531a28f13e68ab44f9a2632fc4359e1745ba54b52b4b12a4a12747d0d28ea04284be5fa34475415252a455026f5582059f7350d5b2e6178aeaddfc4ecd65aeb7370d5d7d7718d3b2dcd7674f888a5a8faac62556a995c5598c50f126f68c4fd498f93767cec0df43a38ae54d29ada7d1e13ab712f54eb62ba7ceeb309f2c5770bc5597e5bd4d2920aa5cbc37b7e2b6b3b87ab5cd7763d5627c955ba766b25ea995cb098e55b5e2f91e475114ed199b91950656cf2a6c794ab582f05f5b59e5f97598861ac4493e4691ecf319ec5babea995315d973d8a9d6d47978a2aca3649d828a19291147cd95aacc959a286c5494a5f312955683)))))) (k 8 17 0x2fcad55ab7531bc55ab6b72933b1116788551459a2a67c748ea2b11558a9a87410ab5991267c65159dcac56ea699941107479592b50d4916e4c54e47d4d562aeee344b316c8b11e339624e8b353aae7616627e4aacd56a4ced47434de2b53b29c2c512113532f8794fc894662ad114ba99128ac35262b4ada762b6a6b3293672762cc6d45cfc9ca86a9aae254ad8ea2a96cacada570d67b4c2933b276ab276a3d2d6b29333276b5a9767598a2acc8eb3d5b4c51528f2d958d32fd2b23a99a56b333d158688ecaca9ccd8ec30aba98d35147f1064362a9fa62ab1f8a18b4a2a98a7f53a0a2294aaf1e34c2b696959a6ada2a98aacae1a65fd4d33bb8932ccd125b3f2a6d323b0d525434ae8e1a33f20ac39a6b34ae76143639029fa564cda2ab5dca190695d1d0e2cd2b43586cb))
(br 149
(br 141 (br 148 (k 7 13 0x5255d51c4bd8eb39254fe8e31cb751e82ab23e51e96b528e51d67a5afc2cf45a598e50b02c916ea3947a5b4ca3ace5156d5963f7d05fe04bda7eadd94cb928bf629aa5a96532d318ed7c10b8147ccb5268a5a9aa32e4b19) (br 151 (k 6 13 0x5ba8f41324306435bd474dac6679b6454a3d34cf61850a226c944ada7d6f59cdc1671f56ccf63b2e5368e4366f4b0ad9a3634fd4b4e69b19) (k 8 17 0xb322ad3324b298b4b4644ed74d54353d2664ccb333cc363cb469c9f30c59986cfb585469b595954f58cd5af95f36cc333f07372be8fa7e4c467d3c4d9679761c86dbc6c9673f0b32a4d136e8a868b5968cfe3983cbc7d3d5b8cf2dcdb30cb192d98d7d8718659dfc47daba9a8661d3d3f638af9b667986a116ba2abc30cdba2acaa6a7ad95266f411815669ab6aba86a929e93da5a3233cb3968632ba9ea5a5fc54a3553a2acc64d66a9b06a19865658bdeb3c33ca5a2a7a96abb5b159a2aba86b0699cfe83472622d52d51552dc93119e98aa7322a4bf1c85aa5b492c8a0a5b49349412a6f20bfbcabd114b4f2448549372dd414b55a50596ab09fd1d563d96ebf166b56c84499e98ab5931d))) (k 8 17 0x5454123aa098e9494a62d34a5a83655b4a59a6d51b6a38d361e7636d4760c5e6cec9ac33bb98a38a751db6d31a79335ab3dcd831a74da0d14a5c3428a98b1ea1d05b6b5aa6acada0d35b93f63d069a4753f8691988ccc5a65e8893b53d330b330f0eccd1682267415f96a28b3b698d5282a6d16333929a1b6226d8c3a9cb751d1d698cf2dcc3354a6cbe331505cd7db0a87416d86d98741c196134b41b596915aa94e6ca5843159e59a628ac76a6524364c9a2aca8a98b1da69495ac856c5430a9b4aca42aaea1969a6c768f2d))
(br 151
(br 141 (br 89 (k 8 16 0x4fa5cc7063a8f814c6920ee9b1ccaf9f94b86905a9d6c62caf26cabcb88699ab6119417164173e19d37975b95f52c86ccccf56eee58cb1d6d7763dcc277054b545a4899a8b412932d52e1a5cd2d2dea71f1479e8446926898f05d291965f5e41736c393310d1fb9915292d9293451424bad413c7b61b1e5a2a75bafd9c9d80ee3da84ab2dd9e3034d4551db7a8f7b47db61b71f0916dd1d5bb39454f5595061a19ecba8e4f0a567a9a910b5679ed41a491f33d8f37) (k 7 15 0x3440dec7998e6bf1a2832665250d07763aef3358c1dd8e5ba8f5321a73ad810d8e5bd4d6313baf949b9a5a8cccd472a6cfa7949344968c743696a396f538fa6c435366898eb1cdc4198e588e6558571dcc618f8318ea3883b3ccc6354d3e131a49b2acc34ada3e184b19990631b1d0ecb1376784ba971f59d372fccb18e1a32d3e1975f52ea616a9b20d8ec316e3b8a6a2b2d46596186772e68358e6edb)) (k 7 14 0x63cb55315ba498ea9d2d3918ea9af620ece869523784d92eab2554b2bc5bb4eabace6f59ccc5255399cec2de662a69755d474dc9dadd66c2ace1362d86e6ccb5452ce5bccd4b869495154b4cd6763b0c14d5762cc9d3c3f97c73a98cf53553a19861575350d4b5985ee861e4d9a9a5aab464a9906c98a94b14e2951563aac53b25199997322b7b4ce72db))
(br 153
(br 143
(br 157 (k 7 10 0x5dda72dca714b4668aaaa9a5154d4ad245dc954b8ab2a54e1a62ad675facd6f3f0ab538934b8ab46cd31668d98c471dece2fe30acd6ed117769967b989d1a2a4aac4b53821682ab4641fc77599a253b4d6edb) (br 142 (k 6 14 0x5e4c9166d38aebbaac6f21c2a55664b4c21aab54c9b59adc5dd6636a625562a4dc60e9ea8aab4531e7ed18a2cfcc7c788a966ab4dd4bb3854aacd3326a63648986b6c0ee5bacea6638b325e1ac3) (br 136 (k 7 13 0x9fd151ab6a6292a2adb30c8a853aac8718ec336e0a2b298c95159b96917f31a5d4c157053254b4dc2fcd165a1cb7a994931d8665d6153cd1525b60c9a292adb2ac6954e7f4d156415755b6a6535866a9733462a5461b6b) (k 8 18 0x8137e31ca7c7a4c698c6bbeccc90d14359664a1c869375998e64b0c55aae698b3a5a6edb2f21579f26d8b5defa5df1e152ab18d1b5299232d0e54c5697e68b4c3070d416eeb35b90522b0d4b48aab659eeec797f2356963d839faa686d14a29455552a4b69395292368c986db455552a492b316d86daa4952a66db1cb4af264952aac3482a5aaad25874115ba4ad2a8a7eaa8b315a58aa6628a95b65c68a5a6a8bca92b6c1495314d58690d8addc55eeae29aaaa92a8acc6836b13f54cd1a28b0a72958a9251669fa6263d2446945a9a4ad182d6416e559032da48952aa5b5664ad26820a7c15963196753196872dc53e0ac3638b4af2a4d4c872dda23445495aa79a305175989775b68349087a9e8c2acd352ea78f6d8b35accb2a6584bcd144ae556da0b6e7f4d))))
(br 155 (k 7 17 0x1bc8e4f98e9b2bd6321a8aace9f8aecfe3aaca9a27e86aba9b8293f366835f063afcb355e6c14155cfd67afe0c344c74d8869ed665050555ddc4d9664fcd9526822a4c93652d8e8d117f3f4359b60d4988adc86abaa6a8229b6b4c692c31a286abaa6a93470d13155d5269a5054d52a628a8564f648ddcd3455312ee4fd4988d34b5aee5dd614fdb2a4d04969b31d51d66db) (br 163 (k 5 11 0x1411362ac915051934d961a76759ddc6da1b150ab6597e59a86afd348ca0aaf95f32ecf3f) (br 167 (k 6 13 0x21a436be618d125c62992c72dea69da6c25d315590e415b661ae69d8db344ab246be31e324ecab21da6cb153638ab34d3fb396e61a76bf) (br 179 (br 161 (k 3 5 0x36cc382d7d29) (k 6 19 0x20a4ee32b3013f3f9daa66d846399dd9f12eaf30c4b8e66d9566191c2333f9daa61189f39986b731d6613f5990f1125b29add7c1577730caf59a0c34cbf11c8731ebecb)) (k 7 14 0x18b14d57676b5dcc2cd3f434aea1adb3b8a0c355326efe5dc415b773cbd7c54cbbc353fafd6c11db8a7f77afd0cbf0a1aff5fbb9b64fc9f6597e872f686888c3553ad83bddd3b0cbd7d534dd6e7e56f161b69fd7e8656d3f5fadcaf97317f54d36bb986a6a535fad894d7e86232a99b626c474fd7d962feadac75f54d7ec7))))))
(br 141
(br 155
(br 157 (k 7 13 0xa8aba35fbf5754347e8ab309eace8ab293daea3acf4c46cd34534a55759954515bd91514a8aa473e2f698d74b33159f17959c54da286cf31462a9454ab28ca92b31928cd3515a282b526b18e662a3cc30732448155a0a50acdb2db14d5748cddca566551bd8a4979aedec8cec5993688faf2a9564b3c6549a288fa8ebbacca4a956a2e3192262ad1) (br 130 (k 8 17 0xc1a869f1ad1f09b2bd3e2eeb7cd8f6b307759dac6898e4fc892e2a556d154f8234b71dd3658a7d66931a28698e11aada9a88a2a932dd674716b336b58f77708d8b28a9b1cc6c96aa3d256627eb324d52514d986850926b1936b363b3c29e57a4d631ccb3b593e25c88acd15a385151d4dac64fd0dbbaccad67aac28b6b5983bafe88acc9728a6cb3e1a23d1f20d152b68fad6b32bebbb069b63b0c286ba8689330cb714a8aa0cd1314c5ac6a3911bbacd1fbd8a0b5e5dd5f51d22b30b351ef74d12315cf8d115abbacc21b7759b3c59cfd15a283b9125051529a32b3315b230d8edb) (br 142 (k 7 15 0x16ab32fc9f88d5052d2d56651549504912d52d5697ea91a25f92d19f45a4924b2a229695d5052da49a45756567515606f22d55e535614f622969e42ccad4b97e8913e455664fd7e4696ad928a868af9f9366c96a5f98ec9) (br 163 (k 5 9 0x27eced11670d524545854561a50d85455b68f9856ca9341) (br 166 (k 6 12 0x67b065b956399a73f30c579155998adb1392a68a63b44acb4b492864e6ca65ee62e6b2d14c73646dd3e7e2e659b6d6b676e25c5a22cb455deba2d77560e9341) (k 8 19 0x8ab06629a2db1b636d2d4356630cb74d98a68ddc2953133e96b0a7ea7ab62cacbb0745436936b0d63bade5b99ed39455d53db5b0621b995e4514b55697ec927eaece6ca2bab9a7f7753f565456128b5d1930dce89fb6cd15750d429651b6ae9a23249b2161b450b36de746de7cb5578b0adeb5aa2db28ab7aa2b5c363e263454f5154fdb24f6934108ab6d3f28b0d57486abbab2f686abb9d4993f5750d5088ca73452d55e4953f6ca921b3515243572eb2b06ad9932ccd35ae7f451b668c5486ab668a72a7cb6235f0d9a8a9223ec7a0886e0d5b54486d068a27eb3a9345b29655beba2acb743441b1d4960cd136d419e8b2a3ec75164b59))))))
(br 143 (br 134 (k 6 10 0x2b2c3a7f255ad4917bbbb0e5156e63953244c1aa74531e7f4127e2db4527f51a0afaa5d1ca2a92a3aa66ccb4a4a9711) (br 109 (k 7 16 0x2dea64fd5352c6fa2906a4d048d031d56a5d4ca9cfc8da0941b9c951527622a23d1c48ade82a5b4c5051143a8e6397b5ccc792a2ac92529c9475354b53d4959e8a332c2a9345216da4ee2b1914d526cea396e1a66ca9623d1c872de7e63859a7f7b14262b64c792c14a28b7a9ace94867a62a132d8f2d) (k 8 18 0x14da0a0a96ddda70a9a0a5296d1cb719e25ab35b8a6ceccfc38972dd0e4b68f4909d8ee6196f5359d9ca0a96889194c541a4a5451d5a4896a5b9365597e658bbcec8ca966cd3b68cd34654b25d574715767136bb9dc379a6a3b3c5160a8c8ab2fdb2b759852e8e4b96eb34acfc294a9498c62fca92c5962a69b598505975322a832a654c8a6aa6c95094a4ea641afc2835352536b31676b558b35b84da844a6a69fac6b3678a4d051125b0559d86c7149504a091aa6cfe8e0db976fda75dd6714545682a5afa96d1ea6119bba5cc29025a8ee23d9ca6afaa5d1e7628258cfd67159a0afa96d4d6ed1))) (br 167 (k 8 18 0x1565b91252a62db31c19ead2acc30ad678c33b8af772df672de2b59e9714a24cb167d1db6494a0a23314b61a34d4354e7e09f54a4c83294c363a3c5788895e4f99c571dc970ae498ee58b6cc747b444c45894a8f6db144396e25ca58ce5592f7751d52494a29b288cc52d869472dca5126a190624d522956a2acb561a858e18c830ab63a762256e20cee9312ed368a6c28a48a5c89147a0ae6afa9696a95316d84bb6e7e15c630eedb1675e68f4516c916889350d97126b9849d06be82d4c55abe82a334710520ea75b63b2c4346b558528a555b1d0d49831e8e4595a934ed9615c6b0a12d4a5638ee4ba4d3b2990d6993143586bf) (br 163 (k 8 19 0x7334c63acc6cd9f4ed66ab11559b0c575494fcc78c945969394ee0a2cd154fc8e6997e1b6aea7f3d4354922a619a719bf859a9b5d4353fe397f2944b6feb321b151565fabea5aa73fdd92d4649ff1cbfd192d13f49b6653515b18936cd66619a78bcbb2c4452d2c65052d32d6661b1eba0b35e4c565d05915f45c5666898b2da99815669232c24ccf57b46b5956b31cd53316bcb4e7e4b5114fd3d86d6c49aa66998628b3b111b699148a2b1920aa9df44453b48d2c5dd85b6a2b2d57c9d8b557b4d662c661929c9aa74b2bebdb4d0518e698d94968b2d65d9ca9a92868cb6ad65524bca72a4a770534cc92e2aea93192def69697b5245fe825860b53435b24b5492b68ab456a5051d2acb557d193258f43) (br 179 (k 7 15 0x13b2ee6dae6a58af5dd26cbadeb356d431a6cb2a69fa6229a48b6cc7314d123269acc61afc5f98ecb0a4d6d775368a5acb6522ccbf1499cd0d254fe0a15eb332c59996c19ae3a04bd4cc350c969dd66414776597e5ba4e775f) (k 8 16 0x4dc3424cd34d9573f2fccb27eb9b6c15fcba4c6b5991e4fcd12cd3613b9f8d66d32f450d349a45962fec35f95327c86b0c43536cfad8cb186c199f5b5cf4e9715f2ad26678beb184d9864fe535fad854ccf4d89b21d5619e9b59849acccf4a5863263b5fa1843ac624d3659d7d9658c13fb99969305f7f4db3eb1d4d7ec7017a6c471ac46536619a677af867d0d532773f0829564ba6d8b30ebf5b598699673f1832e243d6ebf534ed7eb711d679414452637ed5b2e9cd04cbc167eb1a961ddbf9d90525a636e6c0a7753126d143469a968c98382cfe8615669a3221a874a51d446be9da4cafa766b2a69d95d960c72dcc9a092594a222acb768d4c96a6252e230dadddc6db625a894a7636ccf4ee7ed3e3461ad57b4b836ea668a1a4167f430d0a94eebea1a68d6eee26d3f1b2b327e86afd6f6f))))))
(br 109 (br 156 (k 7 15 0xa2b4d195ad151a661ae62e6a7d9f1ebb85145562555455a6b9d6ef6b5d049fad747186c1a7ebdad72928a9fa8ea4d0c1dcb396eaba085094752d9eada9aa4d142ccb7bda7f156996d1d4c55556115e33cc3455a6a4d16333b) (br 138 (k 7 14 0x28b532c21b264d4eee326634128254e7f592a66886d0c495434d1a0d1d4d131b49b2449931d2d292a6269993111374b4c9a9a236b28a96b1e92a1a4167f43173345562a37b54e6e2dc77112a726c515624eaf2d1699925149fd36333b) (k 8 17 0x59c639754968a20cd34deaea5d4c8683b15525a9acc0fe57236a62aca2a9f4ba08a12ae52a514555ca0c96a73128e5dc5297c54a96cf296abacd472631da9a1b7318e8688d324599fc2714aa599e59aacab8e6599a6a76b1856a4d143682a48ab98f494669a59cb731d37a9a8e294b394d6c1be9228b4963d664a54a504b30ab2d98ea2a961b431476393729e2bb1f0658537b99a63649b59892a9aa2a0aaa8d996aac55b24559814b766bb97bc5cdc26e5355866218c74df6659d2c22c4b55d4e5dc732b96ed3a993731ccb4b4a394eb30b3558ab9ba961931d4ad4ed64dd47156a5a1cc764d7326f53057a3a6e5bb4c55c57d995eb3ad8a5acc34d2234e8a6ca9c58525a29b347166a99a6b79d8b4a9f45494b2aae63c748edac31e3b4d2a282d4d5914b4deca5152558a3aa9ca6873f))) (k 8 16 0x868639b3632ccaf9fd1c9fd0d7713f4368e4193fa1a1c116972ae5a1565f0dc9b28e2fcfe964fd0d439058ad4c122b355859ab73f22c9523abeab294a828ac359ea385399645cfc950cb9fab70d0fe9894259849a5c68a6259a9e7eab27e5598cab83ba6d5b22e7ecf13f458a92cd56b7166225a315a992d2d33f1474de7f530b34de7ea9b3e96d31455354f698579665369292b4da252d4154cb3464498ae538ee24ab35b852522b31b5162cd2a29c4ba4c3b9bcc596ab768b4e7e54c2dc5bd4da29fb4e2b3b0b5a8e9b96ec7902b323ac7252a3a830da190d6990d31e2a08ca96b32de8aa6ced2d31e72c3))))))))))))
(br 127
(br 101
(br 138
(br 139 (k 7 13 0x17353d3d22493a729298328d738dafc236accf5435564e9c8a1a8d455564a4963ed314193aaaa7a3e9cc14a2a822f34392a730f0da5553db48b2354f21e571ac9754f4abaa325549b217a54cf4d12fe7323) (br 104 (k 8 18 0x48e83615d51127f4d1a687c942fcf2699414961e91afa82e645fa1e82a82a892206248d05230a7a0a46bf34ca0adab2c3c9edf45368288c1552161a0aeabea0ab6aca9eaa492414a92c85360aa9244bd34e24aa943829b6505a65f94134cdb87a264bd515142d63cd564ea29c511536764be7a2cea9c14bf34e3e2aeb0d054f2cf434ecb0cf4b0d44a0a5ea9d3647692365fa1e4bd1f43d3a2c97a5289797497d854525e69a3f4d54de4534b4d064651e5e92a362fcd3a990f54db643c87c8cd39fce414eb12f45e8f29d1065fa96a61751b4db4897a4e962ab03fd353a589e4d39f94d04db48b2a52f4494f2d8a7ab4ac6e319) (br 167 (k 6 12 0x8b2467d29c4bd3d91a8636573a594b48e3624a829163ec6c8fe4c2fd0591a276fa994b1425fd4ef64bd25b8b1c5d55248d192e254acaa16397a2dcbd31c821dd5721c50b1cda4b58b3f) (br 146 (k 7 15 0x43cb30468593cc65661952caef192fd4227e36af6b3acd139905096248c649fa256785052c64899fdc4508a1cb52343e7ea924696939aa853ecd998c8d343c6d233a1105759faf4284ab193c4ab29cd9e46225a94f519a19554b450c64bfa9b1c2ad529cab2aa9121fca3286af46cc78c93f87b6c584b35e5521e4912f4a12feb30d) (k 8 19 0xb31dc872dc9f2a4c724669a973f43463b6c5184496422dc4a950d8e2325fd4d7a314a1554c298eb897b1943c510a950994549e415aae7e2aca12fe1a15e9fa35052adb629b2358c2f51f31e468297f531525ed0d0d20adbcaa9c56d4313e5e90f54a9e7e14e8d20d052ad0f6d89e8ee5fa9e1a6f06d69a0a6d89faa4bd0575494282d4c82b6d0d539f46990f414bf4e51f1b636f0ab897b1953820a3ea73ede48cb5a6658e22622c5fa9ea6c7c29611128cb1ee229c5851f91ab62aca1a1a26286a6c7548599147722c69923378fa459b4b88dac7069d857322716ba95eadaa67e6b45995e629624e913850fa55a0a879129eaa497a5b716d92d47c3ed85b135448ec35925f79624b086a2eaa61b41)))))
(br 135
(br 145 (k 6 14 0x24aa0c34a713a448852448924c86e1d4e18b4d574d5554aec36824b4d54169e8b8894a53992b1c9ca2e8693992af48ba1a4bcd4d354325b410b685ce64a3a86f45d4aa90611765fa364a82a92d1) (br 82 (k 7 13 0x25a94b1c3694d5486d2a4de0de79524a98686e434a3c4d4320c8a18e6f434a741106a18596245eaab291b71930862cacdb2989f42cbd37a1b250a190ac72c8c7b8863a4f4352d3ba489f24c631de562748f284894957a13e94da589524596161aa7106465392c96335ae6c5a864fd25aa945494a91660a89a1ad109d55573435254989fe3e862754717) (br 166 (k 7 12 0x4947f1dd47152a7102c728e539766391cb5a834b0a92ba6aaf54e20b2d3e8aad24db2a68231cdb0c2bd92a2457512409b624a895e944524af2a5259f93b15e9f206564ad4b13a489ab43639b67b27297835682889f6565e4896243cd645ec664a6d) (k 8 16 0x257055252f555194a49597b2d2e6d5aea4955e4bd3b49ec64951949d17a193b49da622ea1d15052c66995e45d1a16f5693c95122ce93a2f4358cd313e4e95e56a24862826994144c950524b0d2889350c9d2867b34cbe2867915492abd7534c4acc745d2792a924960a894e4db5b25295a2e4ad2f4ee8a9caaa2263da9c3db7b412563d9f65a11563928930dea79a3130de55a8cd306f2852624e8645da6899ec3252c234ab5393f4325b1334c698d5899ec4e1bc8f16242a9c44d2242b1c639a6472b71752c2165a4ae8aaa9aa50cd3929ec6a1c50b1628d176790c7a1946ab22e4788ed315a579a63c8c734d56469b67b2183e8bd53a832d45cd1434229a6a1ac72528856d1555354a1c951245c22ad6b18c795a872524a8bc34db3f))))
(br 141
(br 145 (k 7 16 0xa495341272d118da98a98bace9494d5467e59e729dc9450d294e53b9298a3a9ab5d09ca964a2972a31ca5c289124b395746a152a5ba892a44c7228a331caa6c83eb1cbd328a331cea2bac72f4b36acf4929179cc1453d256395d18f255997b2d) (br 159 (k 7 13 0x8994318faf37c642464a1dcaf468caa79a2234de06d114a99286d21c452a68b4150dcc2364aae93ba29255151750d7c5cd932cd13a08fa6894d2c44996651d064a9e8b9a2741afaac505a2a7a2e4ed29122aba8b5f15e36913411666897b199288cc953b4e69a24a68c667ad3232559a74b) (br 89 (k 7 16 0x1050ab9c93950c2987930d4c6f30a56d742be8edb8c97b28ca6b1e0a4643e8c35369c942bb193c91a5085891b2596a2c8c8a6b0a49732a8a8a6d5748cdc4a9959992a45091a8b14c7d5fcae9a696986a62bd8721d576d8d5315050614b58a54a0a6ad36934109d3c8de1cd5613f1957d1a23446914251542be8a756985bd146d31e0ad124a44539277450dec728e0a9e8a2e4d435dda717) (k 8 17 0x525434152cd324a5ec644665692a5f0520a8c9a610f2b526824e53bae905504d318e6d97b19928ab2f4af2ecad6886392d4657a6dc945265a829a68cd3c54d0482b45122ca37d3c314da54d0463912569b65497b2515a44b443241541282bf18e5ec64d320a2f63228d7e69a244e0da379b654d048c9132515e4295a41512d109697a89308274f1a86d51c33afc5f9dc489026297a44b1cb72181bd25c29b463d7436b6cbd344a24acdb1425598a54b1cd118e6d9a2892fd34a488d2fd4936975548639642c8c73cace6d5c4810dab8b0a4088adb17e82aa44e65a94a32bd928afa854b4145364aafa9779089c2a9254d04a0d6d164155b22c63d2455a32bd3794117e58a35254f446d2c4ad49a284ece69a9ec6431d52185818c9130568895a729dc156520b254f4adafe2ea5))))
(br 150
(br 146 (k 7 13 0x2f485a4641abac74fc4acc759895acda5bb8a7b1cd391a7e31d771a68fd3463916579a7234ff124ad7748d3fdcaa40fa56acc8948ca54fd53a907fbba46a68b393a7e7913b18eafcad6750d6650eee4ad5759e468fa7f3918e6d97a31cbd448b897b3b36c4497a4898a5694d50cac5eae343598db2573f276639b623e57850a19e58163aae51dc44ad2251af54b19) (br 167 (k 6 12 0x2954d1ed3f0c7528f6ab2aabf34c4fe924aeba2957b19414514ab9f89fa2ca5a766f52c4463a9669c7c2acbf2a71f4158e295524a57b23) (br 160 (k 6 13 0x54a9c61149224a9529492250a62c4c4494aa8c149fa93292c29ec9c528ca4298b2325648c62ace926dc7c2ece242ac291a7e54b12594c594a930d) (br 174 (k 7 15 0x1052fc10b0b4451a4ad3d17cad419a67f5c482aaa42aac2ceaaba98a5597f19063c1566234ab34e7e41646450b23c9b244889a228d48d052acbf5394c234ab34e7e919120eb55594c5599849f8c72a4bd919128c9bc9193f48d0daaaca4fd234350a48cb32260a8b) (br 62 (k 5 7 0x2cc7b2253f10a48c3bacc8982955414c5469232cd56a7) (br 55 (k 6 12 0x31d0d4fcdb246b18db4355e2f57648c1851a50acd4644d4752d2350c429158e1b686abc732266da96a1a46c718e5eaec4691ea3d190d36f6227eafa9b1351d1f50cc3ade9fc8f2aa7) (k 8 19 0x11350a3246a947b2be419a6b30fe2dcbd21e5e588f646a57232a6b2d3444d4adb143afa9669a1a91cfc174a52a4bd5097e294bd55a0a1663b93e6d9525ea345896c316569e912a11528c9e42f54a91afc5216691a85052fc314a5468a2a5912918a94360a48cca3c97e292af4613e6d97a22d8ea52a639956293132e753c3cfc15ec529454a52a4d151a31d4282956b3152639222a5b323031ea6a1a26a12fc8d2ad4a28689a848d2ae7e15e3fa3505232a12ad6636647a32292758c79045285052af0a466e2c727c59a4644cac5c4af52966db14a91a5244af41e6d2c49b30dd892f49caf4fcb3224a9c8d7f22691dd48fa474d44416d7357c3d90b235097357d2347d13468c7828a344d235f842b1d2755daf2aa72962ce3e428db08ccacdb2c94d216925e9528d2470525686afc3f8b639aad4e61)))))))
(br 147 (br 145 (k 7 13 0x2fc790ad4e62eb0a16a50a58b994466ba9f97533b398bd5417b192fc40a925255b465955ecf62ea08bfaea16d52869d894ad2ac9d46cb54a59eaa245d5da4c341b4d1a1a76638c729ca9287179ca1b05) (br 159 (k 7 13 0x125365695142384d6395e51d0ca2abb2b28a9ea86e6050acd63c6c9545166b19432bafa97192869da964ad4ba0a2285aac495459da7a4ed6986945496225cd3b5162e5cc7d4452545e865569650616d3) (br 89 (k 8 15 0x52c2cafb0e4e5855a55da0a8ea287f1b5450feb4a8a470cc57dcca12d2a2a0ca39d8a322e87050a2a4ab1d7d73a9a928b93951d495f4a0a935d161b9d1656169b9ab76b22e871921628a9c93ab1cad43828b1cad438c87f2daaca391e5bace495478f8c5aee55d1d1f6ae8651543b98a3d0ed628e8fd4ec617159ed6d14949ca92a2d4eb61d4791f49111c831ec8cac25da8e4963e8f0aeada8e479dc68abc48a3eb79d925345412be16d3) (k 8 16 0x86a2c41656a19a686c94a1c5c29d5d8ca8245ca11aaa4c667a4664a45d250da2cc660a8917a54ca350e2e465056890520c8d28516a097358c436575323282906a58938bd0caac2eee2a651cad0b20a4694255d0f96273055953d434a1ac685c9486f1f7a146a1d1565554d5434a1a1725d78bd23282b443c97e28e0b1720a8b497422229ca4b052a64990651afca0aac8b9259597b19c989d97645a4ca358c8c97f5328ab2a7a82a1b4b42f0a31cbb15f17286a5a2eb6a5)))) (k 6 12 0x12b8285dcaf8b964451b63255a945763288a3f4d27a5347d4f656ae8daa088b409054f5524155d8bc8c8ca9ab2abaa0923aa9573f))))))
(br 109
(br 141 (br 89 (k 7 14 0x9d2447b11246abc5d19e489c434e3e2b95e49a3ca31476701dee623c95a6af929968b991e8fd055d4cd93570ab8e67d3451e11e23b4c5b4f95e51d1c2b54755c711eca392941378fa15b8734ca31ed4799a1c1bd45495b9615435694647a5c0956aee7254554559da6505155155f64852667434e52559cc6cae0b17) (k 8 16 0x4fc638cf3bc946145c7d0850a4a3508c28912ba694a8aa0c19ebb2c50a3d8a3aaf4d29433b72c2a5c4bb3d5b1309f34cbb2bd5a181a6ab5122beee1bc7d4948b6793388a2b1f07721cde21ca625d164ae2e1dc8704e9fd5c3bddc3e8d464942891ec338733b90e53eaecf0c22ad16a5035d0cde3e91622e2697286b3a571756a3c24cbd50c4655a55b3c67dfc3dd9d1e22e3ea86562b489295334963e12e99916ad31cbd89a2a9514996a0a4554561430a5430d268212ebba7e829f6ba25aa7ace8f19e14d42b2a5b2b47e4a5353f44d1f99a2ec50b14f97a5d83ba3d5647d2b5789ea2b1323d2ed1)) (br 138 (k 8 15 0xbb47caf28e97aaebf94555e6e2ed3b8fc9492d0c14a58c653d92ce5171a687a322cc6320cab43e5ed10ab20d255d9160b26cd4d3f2aaa9a769fc4d2ea195e50e96a714e3b9a292a86c524a17a8d274a92454e494a5a9d1e4dc7b1934b43d2a43cab2a4952f5a25658b1107d556c6578c99f917a5a661928caf464a828c95e9520aa9a192586937092cf592b08ee8c9bc83b3857c65054b496d0412f6334caf4fe6eab8a7a1c949bc5c6993d1dc89648c92a65a2260b33598d956496c658aa3) (br 135 (k 8 17 0xa30a5509053ea1aad09f2ecf6528ab6792e830a192a5e8910d56a5428e9ea0a668b9191e64a97b1456d3f92a5e88b44568ad9c8ad2ae221767b19d06629ac9ca5e49492ce4928fab3cb52fa9a7653539176549625e95e34caf5698b2545d2fada3c9690615e5da845799ec92ac83569631847d45d1e20c8ba854615f254cec224a8ba848322e8f2562214a67a7f2545e724965e1f533495114bd8a445a32b04dd5725a97a0ad74d56897a7a660a14ccdead9c9a313) (br 108 (k 7 13 0x8fa1a28685a32972e2c2a94cf23f4d56cb412f628ea52c65054365aa328a62a0a41432d14cf28a55a9aad046a9d33274a32b4ab9f8591f4814cd2ec596c4412a5094b194150b51a3e226a1af29733e222ac36c655d2333d4b55b39) (br 150 (k 8 16 0x5ed571855c4bd20d4a29e7f1947c8cb24a1aae338c7256af3d82bc8b2ecc73da9d1314353a5e7e2aca967c4441a562aaba8eaa2c6433e3264953250bd508fb112864bc150d53a8c45a824ed4347d2b9293f33c972bc4b906bb1772512e8286a8699ea353a3c29eaec6505435461a4c28fab8c66221155d92b144ae4a10564953254a4628b12964a496bb192869ba5692c354628cbb414c5129a28e2958c92a60a62ccc82acb5d17a234e23498a545423c90254c9622b3146a6a5e2ae5dc4c699771f1131dd2e25da651d3cde21a972eca314643519699774f1776b3e889a947b25d164fcbb2bc44d2e4910554b0aa4a3286a8d4e2861a592698a6b89576523286a26abdd4465294b976abb16ba28d5d15e4592e184a751b2451aa54528b19928c94fc54a526995664acc576224de1a414c58996692a5c64a9666ad) (k 5 10 0x10549567110ee44e6ea3a2e44cabacd2ead021e86abc5d0b5351149566a3))))))
(br 105
(br 104 (br 141 (k 8 18 0x56ca2d351505a8fa9f2ac812a49d2455a2e885a2e9f234f6244975bacc9396e4b85797b5b2b8862f5672ae8e25d7655d7749c9710c57a249d0da16d6a9317a6b29a8ad1e868f0a2a0b494ec3392e59d775747d3c22a9f2bca925d1e23ef215f45415152c8d60ea309768f1747b2225eadd66bf12a5a85fa569a277414660a8ac4c534b7599128a859d15512255b495155353b4cea62cd152af53bd8add16931f) (k 8 16 0xa1a769ec35054448c8b3ac913252822dd239e8a1ab74182905a6856c15294353d2d6225748911fa6aa52992ccc31254c954999d4488ad69d86b2ad7709f5691e5bacc599b6862a64a44854ab23da53115352599d14a694d88a4620b112252393d2ca4859a6f45416222cd3792917535234946b56c8bd0d4f12a5ac4e673f11f5251754c5fa2a4a9fa461438ba3f455355548d2599ce450d3f48d6e9c957112af2f45597635cfd23929372fe230f1525aa325e91216a589c4a89745eaca8fce45797b7515f6b17a9cd842a4b5c4a728cc945e85dd4e3f4d5b9454f539126338ba47aa49ea049d2f62315)) (br 95 (k 8 15 0x8aa2212b1f92984aba8e2851f9388f2347b12cee43ad459d5bb08b72ca3e8b0c28c91f458615a9255345ac6d0f0d28ccb6ba22cb516a8cd76e223685ad48b24aa6a724648996a1f5db3af421e369ca6625505a0927445162368f92a3786f5d91247d1630ccc4163693a5b41598d54e496ccc96a2d7b4917f5cdaa555454f6728891f5dc8f9052eeeeb3157505aa8920b2399a1e147392dc4ee6e93a3f118a90f928a2a2a9290aa15e482a2b67133b9ace92ace371726687887a2b89664795e5594a64a04a94323a4a823c88ba4749506d2bca4b3343d156a8a2c945da525ed0b2deee2a4a159cce230d) (br 89 (br 138 (k 8 19 0x3ba3244903ad1428fa5428ceeb9896d4e7a5a512a90d5a097314d614664a5ae6416b1b23cd54457f47e4e28cd59b953c396f8f24a14753999395a4c94656abd145634a32f64a21d375a92d23e96d4e838527e06f252d56b4ccb09633f9bb0e28d2e2256f7b15393a66c3a8e27b2751eb6bf8a99aa5a9645ed84b19ba27711a34f5192c56113b51a8b532f64a2e6c6964432326f1536147d6a54d1fa0d9c919972233da18b14ecbb9b9432dcbb8f828e772562cbcb54c696a99c6ee717125585462253d495615b9ab0d) (br 141 (k 8 16 0x23cb7272d52be99a824ce0a2aebb9dc5097dafb99294cd3d2e2afa66a0a8f5bcb9254f482d6f162d5332665aa4b9b48e8689cfd1f05797ab9a76abcfe4a4fcbb5ad9c4aa32ad8b147cb3ab68f9f64a2b725b58969f51f56e8228f254f51124b2d23e96d04c29992751ccf19e77086c6942875ad4ca08ea82a5a2829530a8a355054b54599d2411291a7705a194392a7a2ca5a9ab3d4a44ecaf678b1b7c96e717) (br 150 (k 7 17 0x272a6a4aa30c94e5295aa4b112dc57ecec5955416ba42d2344d435a945555052230b48e6644d6d5ce82465434cd2392cfc119b088658c9475414fa1192cc94755dcc2584b15fd9557516286430b4595a92548e8299a3f532ba99a82504450b1a1a3e8b5b9331376e6674588850b24a2aa64b0d2d69c891a3eb74e60aaaa8b49) (k 8 18 0x2774348e2ea4a173d2868b9ab0d415111432875da99555071a50e2e2aeacced4386c949eaba22e8fa52a0dd56e5253d889412d25a69288ab33d6a96a246b7356aa15eb9a4e8fd0cb9abb11828aaa5291a0b4944553a68adc364b332c22e93392a9a20ab0ccd1747d652d537534c2c953d8882f4a147e66895e55952488a9a929a5ab5124a4955d504b5a9a928b91f2230d54d29143b5a3e9dc5d2599a9b450cfa1adea3916494b5558a1c44bd08caf5cd49ad976444af95ec5c95679da46445418592548d0b45c25254c464a82882a776b8bdcc28a45dae2f43088cdd5592a0b5b27a4154d88c4e673f13b4467e20b252d6a6a496b5fd234ecbb8ba3e27ab0d2444458ab6d65da764ecef1722eb0d4e6739)))) (k 8 16 0x4ccb522daa518b547a92bd0a953d4122d1e504b52a6273f25251844a9f2547933505252bdaa4cc96c96230d2768fa268dc5c0d32d3a889a1f2d22d3b4cd2347e0a4f53949d3322d2aa28b5153250ee46d3e4bd3c8b152952b685a9650d3342d4b4f92b37282aea665a82d4faa191f2d46c2f942a1ccd3e465234592b139f8a09174344491c9489a4a223134ba6e4963e414d5b4a47332674b2674524a4dd414794148e273f09dd0e5a6aa5250d3392a470f24a4966e2533748e668fc9e1a4cd3b27f132d291c7d2746e2ead))))
(br 103
(br 89 (br 138 (k 6 11 0x4967657a8c7b13f4ed1743646d525a8fadd112d6bda7655d0c49cd5b9a3e57d2351e8632e3bdce7e1269fdcd8bb897350d058bc6c5b94f13) (br 141 (k 8 14 0x57c6495691d0d5b44c51905284c90eeb5af8b70ee5bdcd5b28f132d88fa8f252aea3a4eb52fe8b5f97f91d4ca6a5a15d6f2dd5f28ebf2beab4592d5749edccab3e8a398ea12be62cb4af9284b4c928c9c8751c144f66ab1c96ef56f5acac43a8e2d45ac145095eaba774122f2e116a12e68d2d4ab0deb9a4b053b911504934ed1e91cfc829aa5155731c9ea466aa0a96d758745af26644a88a45aa49118eae98a9698683491af3795b55d7ec3864dd492d44d55745664aa1a5688a9305b98af32b3d574d54164717) (k 7 13 0x31d474dc898b58cce55753431d6a53b0eaec4414a46b2539464a951c9445aae5da3c48e4a51d4642eae48cb5578b55dab428e7eab892cad8e31ca789adca4a2e86a228f896c6517434578c99693f2bd2d8c92d86a2f2524a86a5a6ac465618e45a0c472ae862ceb9a8d574b44ed4655d0ca1a3cad12682a5ab79189ccb53f2bc4e65a5095eaba8c96a4b1117e91b561727))) (k 8 18 0x10f4348f21a8798a5fa8c28282c3d2d4358a43d4eb724e6395ea58a79f8b59c9b287c4486a5aad16e2c55a2ae93a1f0d2e6a7a6f3f0a7314bf8aa4e52c5b87c5c29d162d98a55b1c2bd3f87a5b2b51c8c18e93a147b18c8b23c931424692647b14ad9591707d22d422ad1f2b11e2fb154628c428b29e9af5e69e4f6e662c5c18a47c9cb751d472b5f8c78fc6c46e9a4b50f46c50e5a8dcfc87a372b2ad5216f1b2851135495962548692c46f62aba30a8c48c5b355469592d88956a7638c74fd0f3561a8bc4c0af51c3d2d12d51c9c2232751a0c5f9aa6ca2e5646cd511196a4e6aa9c54c87d9d274ad4ea344c8db158e18aa312d4dd472755c6297f112b496aaf3f354d986c2c2864ecb90e5b848d42b3aaa28ca535916bf4dc2052324d428f47d138b9139f83252992a861a1ac8344c45e2641a8d8e4355abb))
(br 93
(br 95 (br 134 (k 6 9 0x21e9393b43d2392a3c9994e92a8c879b2ad1495295ad50f24895a25b694a5493254a1e5493256711) (br 104 (k 6 12 0x455455353952d2b43c23481224586ae639ec975993e5595f1b047a7d232be368511aa683da35661e62b11) (br 99 (k 7 11 0x8c9132d49c2949f31526244d26c89344c49a2641d6c4b95650d352342c6c21c932054a314b32d4f62462a33895a92a147cc518a7b42c444f92640992214935288125c25d0255a1491509122254ea31465388ac4493529191656ad5) (k 8 19 0x29d2724f5b48cada4644a2a142629225a95a519ec51c541e4f643946a51aa8918a89a5d1f408af2943991689c4445a468523c53b548da8cb2154af1e491a2a8b3189ea2a52c6cd523693a1f2528cdb1707b99926479469289328e36898339aa51a9422cf647d6c53d36569f1aa56946aba2297a16919494f4a0a5725536364ac47ea68ba931b42e8a1165ac9c91a6e8fa271724f2b52672445254bca32ae8bc6e662e24505a8f8de811394a56a999648daee51a22568df5d5265a10e93c6c8fd048b23e9bc5c8bc8c445026a946bd917b8ccd13236979aa51d9e2ab3)))) (k 7 14 0x11b4bc37a8d1109996b2d889332329e9bd1751a848884faac79958558be851cd1328d426b222959114ad4283097296368885f20d6e6ac7c41a26379468911349a4a8886b4463ed12a69990691847d0d42a9489a5c9699d1588842a165ac44f61ed0f25d052d5aa0691f52ebd24489112c951a9c4183ca4d6a6493354d0b1428c9932b47d13888649a45b102a14454625c3c90305294b5445aab3))
(br 91 (k 8 18 0x4cc7324e56919411a52f898952147b41aac8992ea32363c847e37415592eaa892c6d92236934451f82845d271b47e464162632447e370548e6646477414c92ad654462a0c9958ee44a327d156419124b9928ca2c25645a74a555a324b9925396acc4ac41c8c49a2a91a1f1355849a3f234151959b449597ab398a8ba2a116bd45cc526e42c352b9191b236a322e261a2869ec9190c5f21e939468da951555821ac28fa2c2985910d1f45cb496a5c07b998c2358868b96a8c0b4431651f0b28fcad161ac8b4b8998d62ca2ca391c9c8f92b998c6a2d61ae88b4ac5492aa4c7e8259c96c7d2b9288cae691a8282a44bd204891e4a91525597a8b0bdcca5da210c598bc6d66bf) (br 89 (br 99 (k 8 15 0x152253735fa460f2b58c8a982905c08bf0f254c16ca930938295d8c993491492a5264ae664ccd6287b75fe172d09322c815288c8f2a5448bf414c95493aaf24a86a162a7675cc494f72b9689295d496172da195f41486ae2ae89764a5254cb666466262a24ae730520ac9165829934d4f468c6499cb63650e2b1117e2fc4197f2d4e53f95825e1682cb6462c481314a5898bf28689a0c9748e66284a532429682bf17f0524aaec6499a86b3a17238d8649068292f33236bf59c45a37231168dc4e2aa32b6b58b5464bf958bf48e160796148950a934127ab51264e9395896a5fc14a2a7a284af2c64a5ac648c8af9c893a4c8e365051b48c3c8b2b511b9597f0599882a04b11425894a591a4891424995e8fa8689c662ad5) (br 138 (k 6 14 0x13d4651f5a91647e4b1b4ec4f55b8dc5ca9a5e3d9712f5aa22d174dd473344c28e368bd9c8b81b93f1b47a22d1125519ab0d) (k 8 16 0x95a276355c28ea614725869a222292a3c47a2c5aa2e24c59459ec308c55a916a3958a34be47271162848b6a92b23e8b5692e2248b9167b2928b9bc9f51828e1a8faa72f0a386aa695c44448f254d1f54a572596ccc4444dad8ee89acab9a825e913968b55cd0528c2ba66ada475761c49ade6a8d64595e51c9c91a0b1712a568bd24d1e5190f1a1d4891ad2b2ae4ba8e95ccc969425e98a95ad43db449da46afc5c91a0a2e94647e34b228eaba4eb9a275359c51d169994749c935acac515174915f48c93479573db46c235491af225b5751d27a0896d5c7751e674905b1cd1e3db44a0a4717379332aea388b56e4f5316aa6aa7670c298b2da0a0a6a9054b666a2d245151e2ea9a92b463f1b))) (br 87 (k 7 13 0x50c539ec53dcd2b46c5a92ba6a2a5cc6b2e7172970d21b8b12586dfd3725b2b91afc53ab68f8ee29d4646c8da4c22e565ea1aa35fc2c99a4a5a9424aa461ec9545506256b668a3e1ec24c8d23c6728c7ba6c6c6886124d333465685a9492a37234557eab) (br 85 (k 8 15 0x25f134ac538a1a9d1f4bc2c89888a84973589748d2a46d11419252869744d2353a144966639a4646d11419a225b115cd3349c4cc7388a5e41cad23539ec1f45f8986b17d1548d4244c1acda8aa46a14a899c8c7b45506a31a263a261679597a24c62a8d8e688f71b2669294f0f25663cb69a10fb18b72b24c7331c928dea34cd131332f692959a31b52899a72a349486ab45e9a2314a163c6e46222c74cd134362abf) (k 8 15 0x284c510b6a98b131aa18f2d8891f2b4a1456364786a85b8da94a10c72f6369f2ba4f8f63561a972b44f952888a16a95a8b85afc5f91e22d0f25a294978892d1254b527114e4f693a5e43daac785a9c9193325a8da2ab12a5173162611291a86561136b119a1d2d4f1068b058ce5113569620d1713227330c991cac2254224a89648546872d49d2f0b539291ec8b45c8b9252d5173d8539eed645cd64b464c9d172321aa4a2e4552743d2d91cec22d3b86a2e22e7b52c96cec65d1755efe8b91ccc9988bc8e1e93cac4de465546b2852e52829e1f6744d8e0db4d49c62a95239584494a6ada46cc8e1b0b16a8b8b545cb26283589362942c72f4a3cae9a23c8b45d1245cb54b84baf4c72729ea0b17918b3b1c9ca4a9eacf178ac6d7ea3))))))))))
(br 109
(br 135
(br 101
(br 75 (br 139 (k 6 10 0x12f4e51b59c86a4b7310c3b90b1c4de3ea4c5fe664367685a36c322a2b73ad9925b8ab72323633a7ea3) (br 104 (k 6 13 0x18656d14a2c35050f6529134cd6555873578351a4791c47d214ad4456e6b13f1557a469527f25223c7d26d522bc81234ab3ca745b97a89) (br 97 (k 6 16 0x2a4496e2948fea2d3c1023f9f4595491a5095e5e881a78af2a4bdc28ce650a39289d23e2a89094a8a4b5484b5b8329ec571fc790c467bf8b78891a4b5469b1425ea5319) (k 8 19 0xc52f4a1214329368ca663992c5697b1114a5e95a7718a8d0d69898a868da508331cc6d2848a3148f15a8c8d4218663992c5e9dc8d28e8265d7f44c28eee5bb2f41e697f1dcbf91a5191e3bd077e2a4452f50d2ce86ccf6244d631cca324cbf95ea5ccf4642d2346c4fd1bbf95f33ca89344ca327e4355e8dccef23150510dcf9024dcceba59446529a6d550514699d169e2464b0cc7324cad15b112347728e4a6f1123b8ab31cad9572925a8aa536122aaec443b95a44cbd25cf8b0aa5732f47722492ab7720864192d111dca3235362f4ab314b740891946ab1a57915a55c94ce7d)))) (br 99 (k 8 17 0x194c5153455743cc351541458e5e89a464b511414aaa0b23a79bc2a4af24cf251869084574bc9f55844a4d4227c771ec910f68a8e693224de17c774bd0b29a17a166f0d8a32849f2749b0ca37a04891487b1dc3b95e6f1b879284509bc8a13e97aac891bc5498a869e4c33325262a621ee5a86a0a8a9f43e862a6c9f23c9624c4991ea521489314bd308932248f3b8a52c4895183caa4a131623250892755e0e679285234d91e0de371cc9b4994717) (br 91 (k 7 18 0x4548929426ca927c913d83ba449f2182f534712751221b3313e44c9517529e44491515268a5289294f2292461ec4322430a4aa53c8cc204f24495a528449023e9eca5549223d0795287919cf621486470811dc85224910c2a527cf25103d9e53a56952489334f91e5b22a2bc73225360cc530a77330c5b4f8a685e895491e6f236528a5224e62189b2a4a53389f3fa0c4e89d21915244a24cd253454aab) (k 8 18 0x7d3446130ca311e508e64d94646abc618d11f50520cab5186e1f4b60c219a3c7328c35cccd130c1cd1e3a8d1429122711e3757d1c39946298ab6888d6182f88d529126114624a9cc8d1fa3b44369127d167468f241b0c1e5123694b574799c1cd2342912468c315e6316c7347899a46af4d8468b68f518a3498515254651e8d136479267933c5c2247b22a3d97b48d6144abeae28ca2a1aaf8b9bc529565188aa74892358310c236665318c8f0f22755699886468df6328d5e419dc194893451e0f6b1314c30f23791a14d42afab861a265f0ce619b450a24309a2235861babc28ca12f8da2855e47a38af3b9fc308b63fb2a46946578b12ac5b0c268986af28e8e16256c4c24a894555256b0c3e8dea3226ab3384192637ac4a313a328cead08a96c7f89906ab10dbbace518a6ababcee9f))))
(br 104
(br 137 (k 5 12 0x10d2ea2b5b1675755ac52d865a828892a5198aadc5e55d5bce45293f82a1b1b) (br 143 (k 5 8 0x14a2b3234795b2514a4a64a48e72b72464e5258ac4416f454967f1b) (br 149 (k 6 13 0x419154fc5d91d1e23ccf370699865711d1e4d8cf5745c26eae8b9fc42a925691588a1c479125288f2ed33238a60a99690aa5224d62ad36b708f6989d27c953c8529628f558be1e4512ad36af) (k 8 18 0x24a8696ebd13434ca347a1aaf14a5bd47918c334d23c596354c4ed2ea334eb621a62c9462ce42758abcc453611192a0a2469721e5a8f5e49cd548dc34761a691aec7f2369cd1c99a169b2392d52496c948bc451b2fd3c2cb4f1369ca332d9291722f4f8892334e366b2a656da62b65bccc3c96e435fc7354ca334d36771694b925918855289717c671bc7721c7f27d368315a97a2215f4f5bdccb4a469fd9c399063b9369daa699939524a2c652915ea94cd4a2951258d835cc51d4d3334c53054cb5631e49d4ba0c20ca34ba3c2bc8f3da5e5f1b49ca3254a9423d452a64a97a26b609747acea293362cb55d55454a948916330d5397c36d24e52511eaf55c2335358e5f2d057a338997cec9ca8a92c462a4cd0b16354cd3ad9535da3e7f37))))
(br 98
(br 137 (k 6 10 0x6c944972954d0ba38a9a99cbc1f4cf4cc615ba14a7a6642ce453d053ea6661c6c1bcc32ba8e338a55b99e33c7d4cd2ead) (br 143 (k 6 10 0xa52dc8cab5231055696e889f42de4649ae6889bcccb024353f1435348db2214f24fe732510a638558de9b5bccc478e210d6ec3) (br 149 (k 6 12 0x2631b4b53f2949d28c8da7e852824664a8bb3c2ad232c50a51b1c1b3154c4a24cd175292545d9eb704e69b1b24a3ecfc793686145d4a8f) (br 77 (k 7 17 0x1bceeb74448528c9693a52a3c37a2e3c97c56e4aae925a994649a2e6192599cdc4bca34e68299a2e61ebc28c53968a34296e4796f42cce2953a10ab723cf3a32ae244a12c652494b22dc8f214676c8853ce5c9ca2225e47d8d3728d2392a2e61e2c9b8a333897454a54e8853cdfc3393a25c3f33c775b84ba4667adca188861cb4672754642dcc2c44bab4a32de7e10a51a5c5f2965a25ca54e8b7214f34f) (br 71 (br 173 (k 5 7 0x8caa72545c9faa628d2e17d25918551e4da45d4b4f) (br 179 (k 4 6 0x367532c6a9925445571e6474f) (k 7 19 0x54c8aa6252a0c8b9866b083236b18f2b89b69ac2ad298a7e1e469919232f94a2962fcc523294a74f2723c94f1868be152eb488dd3c531dcad98a46147171854a8ae8c61a96419232949194a8318e3b96e53a7e5c8c95a1639f9b461a5c92c8ca5a7e2c618619769717c7635b1648cbb24c619ac51e2c9193a5294e9f7f))) (k 6 11 0x7323633a4c274de30a8c5693133d153e86e1b515308cf378b72b586831265192f1e6b60faa31bcc34197c5b87d0a4371846f419866b))))))
(br 77
(k 8 18 0x262918f64492f252944b98613792839cdd2382abcc32f4f638c440f211c8d29abcc79283cc96222362e3e88f52a1415e6f1f4c39290aa3098a3f330df41266519a71730c8ba66619d68a524a4d148ba058542834e3e35af66f23f3345cc34a94a28a514c34104534ca9a09f469c5ca6b0eca1f5332544c6722169a4c62345ae94f30d414ccc2a9297d14524c9594fa852965a10254ca4ab1171bd9e5888725cd612f4f65c4634c4ba848e1eca525d234ad1e2852d364853ee2c889b225d42118a1238812a4fa1b47b25d1e2847db986990f4d10f3f2dc69956cf95de4249925149554a726ccc448d339f864cfcd34b4b7a9c7e4a12e98d34409222bd422051e14ce48888192b24499425793aa982821495296532f2820cc94578a31864ac93661aad)
(br 74
(k 7 16 0x28c7b0a6228de1ad1961a3c61a0c478f65190a1572545cc3a2a1b2b06d1dc6f30d1e42c7c214a58daab1322e59e4a496622161a504c345d5d0550d1b2ad8d9a0c9461902c922e61a4b194790d28228a332530d06534b74bd0d2cec5a1a3251f2516f331a6a5c5cc39594d1a6b9a466f11291b0c534d3578ab5bccd0d0892a68228993258f8505398fa634d2335d4ccc389ab515)
(br 71
(br 86 (br 137 (k 6 13 0x852950d414369022c296d06ca8689cd060a3a9bd87085296836b141b2a9a3a854d351b829f4184894652d1f50d42d742de0ac3) (k 8 18 0x1839bd353f295230da3da464b94a8329e46ec669986494c3a9a466b1868baa65e523295314369fbb20a1f46130d06088916a691c94c345cd7af14f5269a52d3b98a4653d2e1851752e8c25d234c7464fd4b9b9a314b3b5acd1d2d232987b2949748d079710aa294a45d2354e0a54d1148e4b8b22e61a1abca622a705c58d329b3b1874b54e6f7f2c69b827e57296534f44461c5d2f8d8a525ea62226914cab91d9c24669d3cde9784ba472d58ca9cfcaf34c4fcaf51ac6a99a73792896c947524b053e92512e3da47114be2f5b14d9bace5ba5ea582d52c2250aa5984448345286c2914a9f9a6370ab36a463d94a4592858c94a4a1a44a14756543d913053e8205134d435234c58614a42962a11864eb262f2b16e3e8de2a669cfe4a61869c94c3989259186f1f4c310a8299325448559854b1f)) (k 7 16 0x11f0ff2b18c3db4c31c87a7b2e95c8c4dc891dd7652952113532958e5595e225461651f4ad1169a465311b4987b4183ba5d4691a3e46555899bc2634f24a2be6f2b5a4da9194f48c873d832d3d134b894a468fa57254bd128cb0c91a764ee229c923296561472bb392528d2fad8a330e6f17))
(br 137 (k 6 13 0x414c314d4f8bb6792e33c97828cf55a14a515732b1b4be6ea3829d04c31acce2156e112988ea46e0a9f3b9335287710a3aa0a7d21a3ad75334b8292b28494e48b4d1b58542a1a4e60a52d059ead) (br 143 (br 86 (k 7 19 0x1424e90244888c6d574fcdc8daaf47126558de4199c42894ad635a7d3318c734493a489053254a1bd06275265d95677266618fa3393330d5e87105494a99189d244a920d1252adc4993e449225b906ab88163d991025790f854fca2c34a90dc5090e419524592891282933792d664a943454c94facf) (k 4 10 0xc29dd4f19489928de524fa33e2285)) (br 65 (k 6 12 0x9731cab92a1442c44a31bcc30932c46b10e7b04d54a72949b33124a618de892953e34d2b58c1ce4a6124a829f4969bd9e2ed29294928dd2ead) (br 68 (k 5 10 0x27ca637a152f28c14282c9517324971a6611bceead) (k 8 19 0x578fe5588ba36af4398e8511719d26214a145d5e284cf439560fa8730d3e2747b2a49f5bab4959625e8928fa9f1bcc913e7b24a8ba9469aa6cf25cc70fab114aab099a949733e4a8b8df3942a5e15e499eccf25c5d1c4c72acbd888975189f2bc5790ea110e1b4671cd26102d31cc934f922cf2eedcb463596245c7d2c6573112545d4286a9499946970b721d9e14c611bd5e4bdfc4c4a525e6619e4bde50d4c64a494978bdcc94a6252840a9531578698464395f2b42d9e28d2f6716e868c2aba35a1a851ec8124c9792867a14931ad0d4c4c22dc973e933378af2762f5b2625287b295315796e10ca34bd3d5a77)))))))))))
(br 141
(br 99
(br 101 (k 7 15 0x1847d116b2a9a998c23ed3d7f57c1854a8aa7c55abc3792e29e98d055609f49d0533446e6af90b4cd4f918a7a4e973f0a6a628ad055f44556969154ce324cd1582c7c5047da3a3e4b523466672f12357d4b50a0b17) (k 8 19 0x10a51aac8f2628313e5b956519070526e8ba269712d4451f2312a8298a8b8af29497093534c536a629192e49495314b16788fc95121628b24d4b8911624d1f6193744cde8bef44483722d9e4c523224cf45d768fe8c4dca644c1b18c8345850d1354962cf17c89378638b9ac5d8b145a26378a54990661a7d1e15643c7d2b23e9ba2e9fd0c958878fccc630974f99e4092d465620de4fb3c8f9ac4586a28cfd5652c4c8311f234283b91212a62a0b89a788942a568f28e97a0d46a1))
(br 103
(br 89 (k 8 15 0x5eca355d8d4fc559a64690d0d99ba9695a5b0511e5b94695314fa1768f19c711ecb722d040fb3719c3ed5c87a094c1464a9b22b53b28c8f2dd63a2cdc9bd5c3b90e338e25bc7e826f30e47aae5b83da852d2bd3f2828e8f64796f4515e9d8c94ac6e3b96f5720a2bcab9fa56d99b94536458d0c57cae8e4153b54c9bcfcb78fc943d96e1ec931cf2e1424692773238c3d0d2f51cbe478ee2ee48e762fdcefe27a44b86a3115c395e9fd14d99b84691f4b4dc478d6c934e5717) (br 98 (k 5 10 0x14745c1b9265192f4f14639926a187345c933b8d7370a65185b35cac3ea9e92c7d13) (k 8 19 0x19425e9e48e2ebb29451ac43baac415232ed63105ab9dc5188a298fa5da1c2147b50c6b699561b976b72ae0b65188cde1b8fa97a787da387d9796314b64d0c97415238bab4509564947d12e48ab5a621ac61f453398378a6ad1ed262b4b74a850cd329aeca52a4b112334c760a1aba8c51aec7348cd32988ba8c9734e86ad478951cc930b0d0f0eb7a3cbe126489b2ad175111267b254b70d3a2925369226ca3cd73728e5b93751cee1ec8128c9130857a849124cb728e2e10a82a84a33e83bb4ca14489b8ce531a664984649f4ab8cf17478ad1847d4acac50cd34291e0e6ab12ad33240eeb761d57698e6504a0885266f126a9dacb2a1a3aa0a7d1b254eae4dcab325059fc955b1f0915d9622c52ea38d9139bd9b250d0d3669e8f8d99f9bc51e836b26e530da489b23a891829f55a15a5bdeebb13)))
(br 139 (br 91 (k 4 6 0xb314a9fc149b96651a0b23166d3) (k 8 19 0x5889d24c9525d5ead08d14cd12244692a44dcd5ea308d1672a7b15a0ad9be554757a1c2ccde08d25d6698a2b3708d25c859ba2b051159b93751ebe4560b67578ad2150e979dc3455e43a2a1952845094a773d8a2a66aba62919bd4b5690b51a8eaf5fcc597752d5f3f59d0c9890f4f2628a8ad1eca31654b6356668cac4fcaf53d2e1172325c6f28257a1d4257c1bd664ba2a91abd4f82b2c4ddaf2953f57d4b2ae51c8d4226eafa4777146a3d2c8582891ab451e862b66e95acd92166a18bc5196f59923658a318f065724630e8659aec319ad2e8f)) (br 143 (br 91 (k 6 11 0xa520d154b48a88b344ce34515b795e227415cd379fa62244d11f5254cc0f8e65b59aac8a93f2ce8a2963265459d056555c1412a5f26e82a4aaba3e7e98a2a515570ee0faaf3349566d3) (k 8 19 0x952849f9b25796f13a374fc4a912af9b89f30cbb24cd92ac6cd1c83238af15eb311eae324d32ac8333839889255192855f370af9b91c185115985e23906673786c92a2047d5994a989cc672744494a4e92a45abceead15a5d9625792a629a2116a12ac833454a284953451209324ad32ee6ea397ca39ae7e8506722b05aba322acaf13e67a3b2c494c31f55a156ad4597632cce0d2a5a0a96a3264ab46725a8c956cb5790a8715a52956549764658a6581ccc225ab47715a3bea4599a7612264a12c7306ce8a6ca274155d6650cdd671dcde314cb494fa4c46f2ec3bb4e9e2cc4dc5f50aed860e69d986b326ea397c89295a20e667458d311a698d392acccb2856b53ca4a622f9968a88d59b0c30da682956d122d5e8f)) (br 91 (k 8 19 0x86c4d2b2ce8989712ecba7cb4b7b56999777312d99d7c4ae2a9e9b22ef1a5191599c64ab8d94cd9659c68dcd672313355cd98989127c9729531418ee097b79bc6992e9f0bd999b2a0a4b3f0578a94a61a8f2f598399bc428ea829f52530cd928eb3478d3184c309128e765ea22b34a861a3d131dc88de4a32cd0d15e91a7f8374c88a4697b07bf0772cef6d89464552b1dcb3abdbc2cede27d134ff064325a3ba7a2cd462bd2da2d1c48a8a51aec3b967336885192a5287e2ed1e4fa0d3f30e8cc1442aac42a5d8b37) (k 6 10 0x51b468eb79768f4ac3792b619a2b312eb3a9e25cab12f23a394f34616cb32eb392ea39673ba9f33))))))
(br 133 (k 8 15 0x9bc954b5554d20c8d2a63298f1948d051976596f52d3fa189751eb6344c39b84d8326873f4943da6f2f53a8c8993126e6e2d6a726e7e62c443e8a71f5255ad19978c3a9d6b5067ecb63894a9d6b22d4113659886d0d6753a272f0af5384c5466ca8b4b55e4b37678579055dab44fd7b5798ecb8fcb4928ad8fb4c86852971b4a9a9fd0e5a50d7f4ad1312e91b2c4fd675ce5a4657f65a272f51d8e18b11494d99b8a2a629fa32cb4e4ad4be2e2b5a733) (br 139 (k 8 17 0x2b42bd5ab34c42b581a2a533f47c4b95759a7e91adc9b8b34c68a2060b3909b075234f64bacd1f29ca32de8a51523428a2a74815bc569230d82c442bca0b2cb721aada1882adeae15b454f622505199785299e46c645191e508a159891b1d9653e8b051458c8a591cf465861a851914a42c166e4668b259cb644eaae29e229299656c65a229d24b0d196adb1c4fe7292a7a27288acc4456692cec59d0c7348d1e0c753c44c53d847b448901b47a66b79dc9b518c55bcdd2e50d3909d539375455959a8a68c445bd1e4e68a63b2e0a2750d23e2750d53adc51c94275664d94f1169847cbc28d4e49044a9d2b47936ba9744dcc7519c44a8af4ecd99bb166153d4ac9ba298f2512a2744e92a8f538c738c459315) (br 138 (k 6 16 0xbdcbc9f30e6ea3a6629c8f3157654c6ccde7e414ab8f93f1fda6b712b1b2329129746483539365bb1ccf106829a6679ec8c9569988ecb499a8f1908b5bd2f234158e4cc4cd5644b1e3ecb) (br 153 (k 6 11 0x255a645ab469a9c7f32c435a696ac2559052ac98a9e6ca5c59a62aab4e6ea38a6a82555a7379f88695629555b0cb51997adc27e98a3f2d65865a5c4ba6c892556ec7) (k 8 19 0x25ef72d022cae688fe619769796d5c2446714b879689225a9748eaf3751c156b796c7c15b4f5065a59b3c82853abacf18667842a9ccf12e7519250c8c9b31453a951f2f2828f916b7246a6ade12e50956a752a3e98b2e5ac720a1695ecd94bb3c7f32d1f1963eb1c6116e3fa5e679874b814c458ea723e222a71f58f9514f639878fa2c415116383652ead67d745863ea999e12fccac2a9b2cb763d045bb465b3f1a21435ed39a78b6ad273374459e1413464698966b733e3ed3)))))))
(br 133
(br 103
(br 141 (k 8 19 0xd330cc50818b8eea9a7e1931745861aacbb28caf63857a151130d3e548a9b1d174358a9b10f60d731ccc38b88b986549de6e0a94a4c94dc5e86a984ee2e9b9fab427b5b8699717ea63250552c82d6e2e54cb9c5eae21a5f6bebe9792745d579f90d2e7174ff1628269c5efe1dca099282c5e861ecd5063946a12acd392a8261c3423b11365575a8af55cd9a0cfc31d36618a33547b57a766cc5e6eb30d35a829e579ba7633a8cde45a460d393d3d7f1a661cde1a4dd3f49d6624e9daff3f045dce4eb3a98d305d204c9294da43d05d082ac598a8e8a322d7337a844ed02276a334cdeb5992691dc28d639dae669a144dd4659986d98bafc34eae21cbb939aa5e4d918d3664a2a68261ab4a09c5113561a09b316a6a1a151163869d048b04892e55976ad2168a6aad67f1f) (br 135 (k 7 13 0x34c5ac452f28c69881324a5568a5338f62d525889461473950c51cbd111863eb5429d5e2a8ce69c952b2b09fa6cc35692b29c9b51aa4a2857b4c9b30e4aab82bd5356a6cc3a18c39792f4ec57ca4811cd4610252afc7729dab1714e25c5392eab6a8398ee95a4ea7428f65d896a225095ea714295518a307b28d4e61c45361371128d8ac7) (br 150 (k 8 16 0x25663ad4a749431d6a92d746998e31cc59597b8688b2fc579422a672a6a22a718a5397eb55067e0fa4497f753148314b4d18b25b38c3abb434ac9b09f2a676d4b2a8ecdeae10d284a731d922ccbf6c9532514e204ab5fce64e0a0b2512408fa509625298b0d03ec34a953a825acfe5ea30b52e2a757622978a14e4c5928b0a6f11224c9496562bb114961a8527e0b394cfeba2d44a4393256b3f40834d6a2d6baa0cfd52294652ac548d24499281958abaf651a8aa915399161514a592aba4fe82c94a45acbb92b661aad) (k 8 17 0x16655a84a30ab509463da548327e388f69b25645e7ebf22e4a98e4da151122e9fab48698a538bf29e2e54d8e16653abc634408df39b28b2ce529436d6a124ab097ed916186a2e95a733b0a0c95664352953d5d4611740957054f420469aad664ad524dd5f4161a8bc955a27a9dc3453a273f31e5e17e8f94e95aa69fa5486a049597e8b13b294a15fa2653c5c22d4e4492ac7051ce52f5ad5725eb5aafa11478b2d652aae2b4754226f3d2b41266f2b579578f850a24a5254ab6cacdaa137afd14a2913af8a72cd2530e6e13bb997ea1252ad699374c52f91c349c89fcdcc5b08cac726e98a4a9ccae2327))))
(br 99
(br 135
(br 139 (k 4 7 0x12924ec5a56a1d149592eadc14adb16b9a8725) (k 8 19 0x14526662d33a0aa419489308acaf2b5d14a65cc73224de3ea04a0af44ce9a4b94550e62bb9778d88cd0eb6938b4a4e8925e8e5355551cb9d0d4191d7491925574c24e4a628767504de4c5235754f9914356547ae961a08ada63252d35d504a7a29235760b8f127a2aaa2c7255ae8eaea7259e83852664ce82a692751ebb7b2b6aaab25a68a5069a58d61a1896a2292ac28cd0d5549c53d1d41516bb71058ebedb8566295ea718196c94bc98b33a6ab62634d41491c968229ab0a733318b2529e8a594d55145169b25a1caca29aa4c6aaa69472bf6312625e73a19479f0892a65aa2e2caf538a71b8a2aba629aaa6ccc6350d232288c87a2397f45195553082312c5f2638b2bc96a528ca62aaa9b33379312eb45554b5ac691d368225a851d496b1555354fb3f10a1573f4ad4a2cea592a0ad1))
(br 150 (br 143 (k 5 10 0x2a53f59d0dc3a9c811425fdac294a95f840a955682b44a99535ef121f5b286a7325) (br 147 (k 6 10 0x48d0515650a0a2ad4f5d2c295a7a9893148ca15ad05544fb4133211331c49b257caf2fd2b9cc945495691a0ad1) (br 151 (k 6 12 0x5df326154dc492320547446d24947d5ad416ca536722291a8e464a74452351e663ead6a09a33f0795ac7d2c2ced04d1b4925cc8751f71251d452c868a9511949b30d) (br 171 (k 4 8 0xb31335047d50cfd230a3a9d414ce7eb7a5d05) (br 175 (k 5 12 0x6cc3491a9ab4aff5d33e9ecac99d9c51d234cd4e29d11aead64cd6b378faada8208152aada33f) (k 8 19 0xaea66539a28c956af262ada56cfafc989615356b4aca1ad6a3a266f99855b06c3a8723444a55acbdad66f22655a7d47539472856b3e92308152aaaab68cfc2bd4e688fa99a360a752a22a3aacb5a22a3afe7f7f0d167d7ebf9434acab2a6a6ccc53a8ea6a235d5ac99ad67d156d19fddc57519379a24ac9f3e92351c7d5ad412aa91956d19fdbc1bcd1b7853aa5693657e21d3e28eb5ccc226d22755294a9c7d3467f67)))))) (k 8 15 0x434de3090d5365f331f44b9128c9395fc5d1f141464aaacf23999398b8fb3f0bf5feba48d3d86aa626341465239face25d23416ae59cd197953434bf345054663e5cd3d316b9afca0a5d058bc6c2ad664f6629f9694c53f4b88da6257c951d4fc262154feea8e9514c66657d54294bb3c8aa9fa364fd115f6a624ec645c864c49758c95ac7692be675f5f8bb94e68a824e70aa556c439565092eb3141b992e5fa57318293f13f2bebaa7167dfa8e438b0ad688d9ebec7ade2b33d4e65e57ccd413464727)))
(br 97
(k 7 13 0x4a93f0f51c98c9d1f22249caf6aa368fc3408b47d0f5096abf6a89ca5a8da1e86afd46bd10f5354656b444ccd598a36b4c5c25a829572748e5649d4786859a464492f27539254ad2f344244a14c523938974a53196a370d5f90d24f2b8f95749ca748c928ea25daa95af42be46d187882c9d1b06aa5e4e41636bf4644c53e5794ebb8bd1649b4bc3e2ecb)
(br 95 (br 101 (k 8 15 0x534bd0875dc46d3e9751e7ea9ccc4fd2799aa4536672b12314a9893d91c9c4387b4c5134bcfd4799c3451d27ae97724f3148d1f8692f95c94949560ce51c9d0f2ad7a4fc9f15cbd5484f97a54c9c54cb61aa713e3394e4382a65b3f266d951ca3a4b1b47e1a6f1365794a23f2d43c9ea3b27948295032747ea60ff2716d33049c9d4a82a8caf24a82c3d5629a9f88f675e51f8d842a3691a44bd1ec54a36a586b441ab314fed69c8931451690a2cafa811465ad39a2a3b292d692c343ca7294b564e435b2146499a745266d58781274536533af8a9a0a1f3114649d6ca7a1a9ecfe3717) (br 106 (k 7 15 0x975995e4aa773f1199b92ebd4ad4f51c5095e9dc5c28d3d51525448b23c844acc92c36b2166ada7f6b48d5917b6121a5ec4653271318ba562cd3b444bd47e4f392a69fa1a4e4894a5318bc6c5e88151e2f0f) (br 86 (k 6 11 0x966129d110a91b56a45a2e44a048da1a8fa2e6f2369c9d44493f43517409ec47d3e4aa2e46e1a93) (k 8 19 0x43487ca424cafba90f92ac221a8f8d73f21a5ecc523126af25ca14286f10237a1523298a9142b32e8b3338b338c6c96850a16374d13f45e373915e8d92b1030d2f6622864629d2e28a2156a68a4b3716a68ddc971459991d5aa4b271a30f3d892accd12f4e311125515612ba9a24a68cdd4724b0f515278893f3449d86e2f95e572cea7a63178d9291a4892a49d92759a464dcf64bce445d854d1664bc45022b31b28a92c461aa3)))) (br 93 (k 7 14 0x344a129e95a3e89c5c8743c889174351f43daa56a9c4454e59850a16369f21a9f943434de4149b68859888b4d054f9a22857b27538d10a2b4c5b9390e9f13ea7a5c5ea9e3e1054fa9e9f95f2712e578af82c6c4e5574953e5789fa7caf999052be36d34662e25ca728609b98a7f454953e1dd4f578a553c5c24a9f8b94f2b1174b8fe3552553af49fb461ecb) (br 89 (k 8 13 0x12746c970b51ce3688b4c25e0a8c8ba8cb16237c9e729f2b49ba3ed5494205471966f3253f1b69c5c9fa56ae9234352599a4e6888da3f054662e4cd4702f6a9311a4958ddcc5dd4b51cc98da4b374ac4ad4130a7e267734ae2e4fcde15b3f45d2b5a8ad1e489274a968c9c68a568bc7da6af0af6a8ab2749f8de8f95ed513757a8c4349782956087af97c9f1231f0a34690eaf6992f2bcd128c57b4e46cb939114949f47c12e69a8b2913e52a744b9a6ab938af49cd38fb2e5aa7) (br 101 (k 8 12 0x12b49c93cfc0b294cb4d94961a6f099a7f439682ad052971e9fc8e4ed11a215ed3162a90ab1fe7e52a7c3f9464b956bd1059194a44b464ea727e3f93f698a54fd2b578bd4950d4b891b444494a9f24ebd4e54f1f099abe0a9f90521ca325c82a56518c6af938872bcbbab7058d89fabca70d55793f3115a974942f4ad4b8f69fce45153e9fc6da636633172524e98a13a8d2ad7a45c9d2f5522ad056889d2ac93aae4a4ab53cac4166250ca3adad3172d255b44948d319ca3a2aaa62d3b26e5b3f4f855af49589b9fa7cd13f846a9caba4e53cac2634328c95b4e8a14f98d151b828811b5ab1727e9194a95a4a82b455e2bc99aa5411f4a711b354fa5391b92af4579465495a5ec5d2f0f) (k 7 16 0x15a5ac6d3949511344689060d12d636889ab3f4ae3e50abc7f0ad4463e22215f4d92a7e562b4a34ac955497a13e55a231f68c3c3567e6889ccc6568fa27170af8ba1c4fd5a47e2e45c358ce8b9bc8357a5c51a7e122989a32743e224dd4549d0d47e4a2548b435aa44493b56ee1565ac44d5b490f3469a2a46ac9c689530f919235344592ad54484961b2745d2ea7))))))))
(br 101
(br 169 (k 0 0 0x0) (br 67 (k 0 0 0x0) (br 139 (k 7 13 0x1ec29ca6598d28ca7c4f92f4f2fc434855bd554a52e5bd293555547d664356f554a4b552998ccc15f99cf51d6a98786cfc27daa94ce4354a0a866ac345f8932de568d94fa1d155523725989314a41ab8bb5a9ea1a77452735511b43686a7c967e224a1a569d1cd6f11a44b54acc362a26c6f24c3d926b729e470f) (k 8 16 0x20a88a7c9f9a25397648d47ab896c45474892951d1553e66b714e3548f25a8ac351b5ba4648e4e2373f3468ebf2226cd9d25a99a767f5b868add564b5274cc99ad30dafa8e3451591c7c1129d2ad1b82939aa8a7a284ed1350d3ea71128a8499ec4ea2552b70933d95663d115ad4723698cec47a77294f9dc99a7623a466d9f93314541666a90b7549f5020894febebba7c3e89f53cec24aa944a2ab748c4a6668195844a2a9d141445aa3292d496522834d496362253a9f2826aaaa8a92b92a3c30a4abf5e9294954315d5759c5b89d4953e8916e2dd56aaa4b3f06b479125e9111ed3b152aa958a72de4a3a9258284daa4892c49d8ac8da2282accc444d273dadd2931e4152d356633b129af96e1b4a329e773f0a91c4d556677150af3397e9389349d6e53c8e1b0f))))
(br 99
(k 7 14 0x12303ea6d1f50d1348d764ac95a6ea1a47251bd571b1265589b618cf11112428fa204c34d89b2048921626418dea312b46c8928cd618649cad19224a3418a52c4b589892aaceed50958f6c3888c36a89b5186aa2297a8695aac9b2564da8e4624ca350d2f0ee95a32ab26e26a716e8894628d2b26e4612324d6e88a6ca38d852926b72824f94252a6ca709325cfa508de53a8e26c5)
(br 105
(br 139
(br 135 (k 8 15 0xb52c4a92ecaf1fc872dc27f4514c95c950a1ed43216224adaa5188dac6a1a77454940ff314f96e27cbb244b724d9f2b569dc4285de8a5150a92cad5a951769da3645656d10b1509114f8988be9f1ed23568ad1154fc44fe438a2c6d5310a5189513754993454655b430aba8745435255683eab50a51cad9e9b16e4e55a0f73355d23272abced2b2edaa276a9d14a9ab2a2c56221764dd4cd095e91cae4a4942c925429aaa1152a4c348959c4e4a9a29aa564b792cc492a0b238dafc6893a4ad53113434fccf48d155b8b74a6721199f97668d0d39569452af532ecd0a2b2b15f2392892cc4cf48c4e93e68c562228495a76774349da55aaa7) (k 7 14 0x296cd97695afe4f531b5b54a799f4313186c442630d25caaa0ab32d3294dd6e292aea32a8c14b32d53d888854ed112dc9da22a71119495d67d1fa4cc5aa2b44355d4653162d6f82c44303494651d4a541599499894ed5bbccc14f4b2ec5ba8e9dccdaa2630d5953d888d562c9b1ab3babcfcb5a565dd312635525e6655c6acce0b39))
(br 135
(br 104 (k 8 18 0xab97e53d4d5f1bc8895651a1c2b6a1d4d6e55abe2ad5f2de226192d8288cd6d379d91144d054ef0a277392269ba771b4149ba0b11bb85495a88a929ccb488ca488c66d27b0f692a8e51d0e6197e6d10d4b5295b95b8d882adcc392925c288728a9da5a94c6eee4ed0516eacaab0d51529b4a24156adce45923f292a56ad289ca3c5f8ab53d9caca374347e4a4e4a995694c96aa4a4ad25b2546e1a2a4a4c4496c6d0d56555152acc960b230f2bc85d54ac28c89d2a51996a8a54d4716ea3cee7248e4a16a5493b395844e9025aa73454962315) (br 94 (k 7 14 0x11120d130ee41a26d5246a39261b4bb225860da4092a932467f5aa3c4396e2228a9645baa4693085f1c8b72522c8d2612190d4549a0f73b27c54adcae47c2fd550d454ea4a5190da408a248ad41ee52614988db0c4fb5454add12bf) (br 134 (k 8 16 0x8f91b96aaecf236abddc20d3396dad492d23c95264830d414ad0d1b21555a4c8c29293324b7679695e4c91b549b585690b1b2fcd5bbd94a48355255b8d5b3aaeada093655d233554f5f0af50e568da4a50e3e46d25aba924fd815248191d64a4896c951b35492a47572ab49a0d4ca092aaaa8a5f898a46a726291ab68626ebba7f65516362b28aaf3414c5ab3b1333b88dd053330d6e93889a3f41ab8b4d04696a8c92a64a3552513e519aa92cc4cf48c56a4aa953892d5ca74d89120492aa57f050bb538c32bc2bcc31ad314aa9cb12d2a0ab453986a16a95d565535554f56d23505314ce4b29) (br 84 (k 7 13 0x91a8627ece8f4dc96a0b131479fa469dacf1f23e6196e67d4c5351b444c246ca4c451f5a86b47d8692afc5192317cc30c23e8ea3da7c61b3c4aa4b5d0ee3391f5356a6c267458892517e57926ad9f9462d51ea119e225159d95348ca319d1522536a724a5fa728d85fa3e224c53b30c2d5054092acf093828ea4aa4a8948d5a09347d4e57a249544c53b3c414552552544ab56f2b) (br 64 (k 6 12 0x12948d150791945921d6a619124a4d55354744437af25ac155a2b5154a9361aa8aad488a52c31f5429f) (br 79 (k 8 16 0x2346924447a26a7134ad222a0992a3a8444488e154e4d861a671151d425930a2d51e3d9454949b8cf4d6155a12c4dd1d7e6d13f4e531a2a4a8a8ab94f3b2772ba6a8e25698d3429cb795d155594a548c92a2c91a34912355250d595c454750844b54b753dc48d92b9492b2ac7b6155a156ad4a8b88b24acacbb53828d9f2b5fa8f6725a948a123c5697e6da6ab6535459891146ca6a4aa0a0a88b54a3678282ad3b90e5bcad434dd1315751d3756a6c51cb722a9a43a6ebf15a176895b91e2fa9e7f5d1268899212b4d56d120ce8d946933259e16a4ec45058a85696f1f08956a3c23f572b65751d5a9b1794dc875aa6692afc5d9564da9e7f5307b4891a4495f51d3b28eab0b782a5aa296b2b56856d35554a88f224671ec5350530962ad4d93928b115084ad6e8933d4f49) (k 6 10 0x23c6795664ab41b489498bf54c96d50a2d059e44adc8ca629ca8b3b14eab90e5b9ab231454e59e448b79fa46a0c949da4b15)))))))
(br 103 (k 7 12 0x16a50c6d270a78887b26d3708d5ac6cab5484f94291ad5033f050aa6368aa5449d2d9f9274552d5ed675aad64b57b5ad3b4554e26f3f46d4722327aeacca7a6e1113e9865ad1cb78d8b78a896c464f2b1428fa0a29e2227ea34465a26ecfa4e6d26e5ba4ea38d91b3562b0d) (br 143 (k 7 12 0x4e55746d1117560539a696a2dd3946e5a1ab7744482aab3b9992d595474464f4927691dec5691d559058d85bc6e762d47f5a557a3a473f236506be8ea229491b4455646d153552947511618a4c6d159da470d) (k 8 18 0x12328e61a46d527e4ba8e91987112d623d86a31771a247aed2b2376b2d68da2b3b4f82ed2bbba7c4ad3e82dad23938d12d43d97655a573316b1b24688a0b2727715af893acc2ed331fe6ed1bf895c9c91a6ed129e9e0bd4ae7a2ceab274568e3448f1a247c44b309655a9c55e669ca2b411a2a0e0d232225aa8251a8e62d9b91c9d3b9fadc6aa728d96b4e52b46d6e16b1b9da2a9181de222592e9b94e9f13bab94e6f01ed870ae373b998864ed2b3f93323d394b51bad94e46d37c1899ceca74aeeeb725b239f82d5671b0b58dcfd230bd2867e68c568e4a541129ada66b72aa61a2b472824365289116a714ba3886b58d1ad94f232ee4ebf)))))
(br 139 (k 7 14 0x20495ca4d51424a98a2d47317ca0a8b3b5fa86287390c92a5392555a4e58a5fc94524a95698a4dd7e958c992a830d32e3bafe628a9184291bd461acbf3992618b2b24b5ba9854992ad31687454dc6c3c8795d49b8a395c6d7ea18955d47927d4e0a1445463895b1b1e536c3286a982868691926af1e6562468528c0ef398da5257a32ad4d851aa71b4ac8dc8d7ebb) (br 134 (k 7 15 0x11b54d23a3aceaba86ad0ab2bca34ab54c50d5569565d8ad5188dab4a32dd36629bc4b889ab4ab2dd26518349b2ad4186aab4bb28d1221442a0aad4d92a7d096caca9558ab5f92b2fd76504bf17f4748e3662c944ad1356936628bf4ac9b9794150d239284dab47b8d8a10d2ad6ab0c3c87b2ac9b51d3b1365b9532f28c55946d58984d87955a56462b495494d527d86a7) (k 8 17 0x1eea69b50c5055d569ab130ee89a4ca327689a4a44d42bb1863e9064494630cab1155a2158a2b55730d362ac9330d4e30c5198619e4a3c89b57aac61a4b1b15657a3661857aacc392994618af92b544955651883284bf5a879538af1e51b61d1455a2661c552a2bc790a39b8ceabc6c618fa46e4a6a8c3a2a2a953681aa7946c372bd2aab12a4dc4c889aa4daecee0a327caf4b5568d8a15dc9455976b515e338f28da5ac340cac4ac5aafd4628cbf4d8bf25649a5aa3928bf24ca326e2225239a8d4e094a8ea9aba91c95371b20aae882d055da693713236b195e9692d26f1b2be56bd92bb3aba2eea3c6ea6c3568a32ad6ea9)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, true), (113, false), (114, false), (129, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2.main
