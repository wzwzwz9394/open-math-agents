import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H3.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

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
    ClosedState 113 238 (0x100050000000000000000000000000000, 0x41060504040040000000000000000000000) ∧
    ClosedState 113 238 (0x100011000000000000000000000000000, 0x41060544040040000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 115
(br 137 (k 7 12 0xc333c638c331ca133e72ab8b94f52917b39a6a8d5f27223f232cd4d6184e8da51b0c8525e8630d3967ab4252b368851952ad34586266ab6298f1113a4a8da56966294b35f93e12ec32cd2b3fd7212b7fa5a94acc812e4bf6887f972b3628b1295272cd9edf) (br 149 (k 6 14 0x2dcc52e45caecbd1669fa5e6797b1931d2718e5ec9462a3f230ad9498a399726394e5ec5c8143c87a4e92a526f98e9e952ab) (k 7 19 0x4dc5ca298f1f1314dad68fc3c47cbfad8314bf30e235b18f1f59896a4e928c52f4bf2e632b3b58b315e4fa9e99458c32c4b92fcc71328b49853b0d473316629c314bf4a4c788ace674b186589725e8996298e87aac4c63e9293194a5a4c61ea3cec8522e8f8a728a5eaf65fc7d499daec8f0d15996e5c97e5d97a4e519444bb628bb1664da7a9d146b917e4d9668fca48fcdd8723)))
(br 95
(br 137
(br 111 (k 8 19 0x25b354f4458be528eb2904f3d96f41d3f4dc9313836aec8b2525d9ae93af83d8be338e653aec9b2526aa8eee2be932a777198a304f5d9ae45a4c7e1263f2aa3165b8f13649d7c965ccec94894cb53723e508b1286aa969ae9311a4fd26bb9d95c294d12a4c5519165554b22c9b49966631364594646cd74fd265c9bc96a7a24d599889724459a62ad354a32e4a9949312cd5b204d59a84692aa935622c32526293da5a6a54449cf57d5b48daaa3317) (br 131 (k 7 12 0xa3abf350d5aec8c95a633b2329c9234d67a59e8c3556b91a6b951194d511aede44ae7787292b098e4dd778885cac2bed2ca6a6b0f9dccc4d4a3a9abe4f9314f5374d47f244d93152b9da9c59a228ca6ad1) (br 141 (k 7 13 0xb495698a9f5323e4ba6224d66c333c35cc596a924b6522867a14d40926c3564ae8daa6de4a525aaba3eafcce633b13d94d1c8c8c749e9629f3757e9a2f4a1466ea466da27d89166c31a2a7d4e5a131569aac357d4fb2c442cc59abf5d5e54f459294b53d4e6664e50f4f5a2ff) (br 106 (k 7 15 0x9faf55d1b234a3ead2aa5755517668d8e469bce448d354ac8f47e734d2c2a6868943234d673490aaa4c855251fa69692e48dae8429957a56ca4aea6a48d7a47d5b1112a5881457f4e6d20a9435d4d55a116952b51a2caadb68da5569b310a326ca727d2a225724ed4a123555e95a478aba9699a738f58d4d988a596d815bd391c5634dd433d) (k 8 15 0x26a9888b2a566c326aacb144592e54a3e5d9661668b61917345330d77fa529b9568d07116d198b8b3459a445d7294a6e55b0c45a7d4633cc307761a2e2acff45d1630cc5539a2a33d8555198b862c8d166894ea342ce422d5a25645a8d4b8ba3ca8a7e99859b14d1be9314ceda18b3353c6295252a9c62b0cd123e5a30cd10a53465abea34ba11a3d90a47aa453a94489334c51a96b169a08aa696647aa4a1ae88f22c3da465291eab11e6298e4fa8cb3102489375492e2a49731546c35e8a7a2e6946447a3e59b64cf15251b0d5b11)))))
(br 141
(br 97 (k 8 18 0x254655b458a345c9b448ca3246a9c592e6369a28ea6e2c5a25ec224c97a58a9254b92dc63ca92557914e46ab28c97d183baae432468b92f4bad8ae8b71c67b232729e97d94d34b3670952a4d92e5461dd112acbd2e5aa0e64bac4469b2a33d84bac44baa4b96fb5c5053b45cf62dc712b4a3918a36792ec53164193629b29414a6a52a2c4512112ad27ca22b4b926c9f3687b355112dcbd4b92d514b744541adc7c1a46d234c51e448872b107f15d625ea4c9b254d911a88aa4f6184492ac4dd3d51e4ea592948cc291116731fca927d5a505594a54715a4aa4d116f8b12a49309344522459524fab4952231f5bacc6c9462e4aca2e9196eb12a5113c8a92e42351654946ad4f65331) (br 89 (br 111 (k 5 8 0x49c26d26948a588aac24d29445576b1428898b49d6741d274711f828a124d1fa0a22b7) (k 8 19 0x2a4bd19e49cd755847ac4bd2b5fe3156e498b1234952a4d924c46946a12f682534a9cf5451425ed076205d96a7a88b3c6baacb7d188d18e6ccb4bd2b72a2ac4a95a58adc93c3a2c5b43da2251a351656de42c48d25493284bd3151656d7482a8e7f9054f4619c8c7ae9533316e2dcbbaf8c5364c735e4625b41a39392a4d731cbd315fe94c941e8ba9e81cd223f9ed0723ca3468489533d3a8a528cda27cb72c58ad1)) (br 81 (k 8 15 0x3548d077558e62b95333282c085f41d0a5d92e9312e9f33c5e93e314bd388b627b231bc5c839236a88508f392ed8e131a0aaea7a2f2b679bc9598e27b2343c4fcb496d3537b385c9225492b4d5742ca36f233d1727d1e112a5244a9b3c46a7dae45cb727d8ad118a409425e95a1ec6295a5e9c463cf6199aa5b5e456d3468a529c8f3b72d2569aa46905466723ce947a18a3dc09a358463c32ddaf2a6ce6de1ecb7a2e43e0e4b6cf3b2778b19f4f19eff13ed726d0a1ec9891e6bac24dd3456de5528b) (br 93 (k 7 14 0x11920ab2e6449a466a9e4284d5468cf5698a22d4f2a682a76df45cd136850a235322e831be68a4c6b9a323098689be8bd4c3451739d8c459a28bc8c4a20ca9a4c6fdcc6f9a28bd8d231bda422cad2a4a522e9b1ee46295062b4a5354d149d5c4f8ad294299bea1a984d9cec654c52ced17418b9294989292254adf14acf3452745091a4d624793e4d9725094ac7) (br 73 (k 6 12 0x28299a4a8514291122530967fa0ec7046922d52e4b21e6622d9428b04e2949e45b7c344a1368fe22ea5234952f50a2f5b2285225ed176fa6c97) (br 69 (k 7 10 0xb722e830a96787123cde2f4d52c56f232b698a0e919075bccc57e9abc9be1ec93a8f0733ca69be73a989d9fe6d0df989ae8941d0610a6d0ba56a249d9ec6bc1e665e54d2ce4196751f462bb6757ee73b2feff49e46ab) (k 8 15 0x3baac7fad623e9f9da2e214915b895d34a54c5070617fd6c83a629494a6f8cc98a0e53558afbfd3b1577fb065b89fafa768ba6cf73313e5b8611bcdf41c8394d5627d2b13eb3a566faace7731b2b886bd9c739993bd1885aeaf61b2531846f354ee23414d0a479223f8878f68d7ba08a088c4b3fd8e2143725c4308f3f8cc378973fc54aaccf29925184d12193cbd86e379a2272b682a7b17156c74dc8c9d8e635d3b99829cce9e2567323c536fd4c7f96e27e7631e468b8c7244a9091d6b865cc8935f2e229395746e9494b332ce4ee9e4796e6f0859d952629aa6393b48c8f6cc9457c9e95b7d5683)))))))
(br 149 (k 8 17 0x4d60e96a1e8cb443466e5c98e8ca1f2515751d05aeb6ec9b025e471b78a991b079ca3254a2c545539cad6ab96e4e5aac7a7a55ce3172829989ed053593a96b48b723ca311699b556129ca99169993153c1c9aa8294c961e354ad11e629172514ba0ad65cd3b92c1e461414c5ab0f4e496c8e0a24667c94a32dcdf8caad1f0c50c58b9a253a8e728f89d95f1749ca0a471f4ddaa139aba7a9dc8d414654d5cd2d92898c5cab6faec20f413464641e4e94a32518cf568cf2dc9b98f234a4ff929beb3) (br 93 (k 6 11 0x2a65192d2b66e93c444194650569ad95b4472ec5a9f1714d5453936911b48b9b7d53a2c7c638c78fa3245d5d1753d234a56a8d52962245c8b9b569568d15049dab688c5d4723) (br 89 (k 8 17 0xa322c839465bcccdf11637cb72470799b76ab16e41d5611a58a6723459a26fe2c11b253092e9390768a822a527999bf7b0df4d8b737d577307fd7d3755c54dee4a519072dca31ada22c55749d161196f9aeab4dc6fca4ff31e676b092a6631ca6689ed8b20e5ba6e4655d8c7f8c726e63c7d0544646222ab4ddbf5b15d398be939fe1fe9498f6b0ec4f9461cd6f5b1b25b15aab18e49a4e7f9ae8b998b724e8fb3707a09110f62d917076891147dbf5309f2ae662accf459a22ac9f51c1753d3655d63957238385ec1d1f2d3394451e2ac9327ccf569bf4b0bd34622246ad2b83385492b7715cf7110672ee2b9ee229bc8ce612a62a6e9395b11535564a42b622ab928932a4b1315be27c974a56ec3) (br 97 (br 145 (k 7 17 0x1371728ba0b3955d4d0bd28c955e45192ac555979344959494d1468f936bd9b89baa49726ca3344ce146bd26ce31126e5c94d47f024b54d94aea2929bc451f316d62e537ab89dae698a3f294de4a9cab42452a08d1b53d5349b3daaea0a549151845956952041dd2725d7a91578af26da22ad1f5c84e62287dac5c9464d4a494973791164888c354c448c7d5ad51293569ab6a7a9688b2455ab7) (k 8 15 0x6b35d1f2a4df3549298f27cb75de224462ea086fa6f1157c88c5d41289252f8db5b0f687a0a37d391463e47d254a4db4d0ad3562e87a4a2a4d52b62294cc415a62cb52949d319b9319989b9eda75ac579364fad65cb544696b36a6edf131afab4b78f89b972a2c7d2d49e0a25c6d2aa7b5a53133c5bd062e1ae7b5ad570bd31622a3262a6a3ed512eb787cec534974c6764b5295a53129a4ba631f49c47e9a2b662adcce2211158677291319dc7c98ab525878adcce2e56e334b)) (br 85 (k 8 15 0x8895a83a3441daeb1a4f530a12b4ae2689135926d52c433d1a6389bc45074e5aa588bd3652d18f071b31922c944291a638c74e5aa114376fd63bb8a6c44ad29a9bc1ca6952b79993312d4664a8391537d194d4452d1ab25ca856c1cb72228cc96f241d1127a82a7294a22d52ee469ab25b5835666851cc7f11e6aabca931eba612f2b1a9a59d4d41eba22967535072b90724a9bc45aa46418ef2c7c1eee589bc63dab4edaa929ab26651b5698e3cc7a6f3b839252dd07526334116f60531579079d9fe11a5690c569eccf17a368b156866f218b3b67c4b096caa678b3fc468da56de74a17a9ec1da52b4b723325228af4ed7f15ec59679dc1cbca8e98a67054469a8b) (k 7 13 0x48b443713768ced41277251bc1ac719dc5c1bd359da2e4b0b735896354c754c718bd6c46a826aa7e6385298c274fcc72dda241cde1c62e9b1064da8283929464932244b50a4ba444986a952a4c568a2e7b0f6216f218a85a688f3fce22bd8b11a9b2533b3fe723fd528b))))))))
(br 85
(br 137
(k 8 19 0x46ca3146d541c43cd9459072966653af4b12e68c8994ce0ec514f5753320e99508a1328d6295612651b098c3c7f91c1cfa4cd4f4191b53507444a3222994cd4f44888a852a3fd234d898c452341c9962898a570726696dad293fd4ec72cc1ed5a6293646d66116ad28c98b553e3545992e9f279312249737849cdf2d55428cdf3748ede3551baf897a791b1b2d587b0c18b5d30d4f248c3284da4c899284d730d4653cc329d8ebb26a8c8ba46a9a1b28d2b46298e599f43160e2c5aa4518a6c8a1354d96396253176611626b9365358a6fae8569b2598d546d473fd1163a66d62224458e58a846125a9aa3288b169e354244bb359063bab49b15ab331586cf)
(br 145
(br 107 (br 97 (k 5 10 0x21c776fc4f5452513251b3c6f57c35499448990ed370f) (k 8 19 0x1354642e67a31cb12ccb98291b5365a9aa1e83a228cdac9a8ba4e91a96e8c9aa5b9517754e7a96a238718e88a1e6c8cf3fcfa43cd93093926511354b137d746a9365f4bd364639b39327aaea853b14dcbab70f8d893af5734ee0e2f53936633411354fc68d8b378cf29e161e1aa778888f2bcb1264b333cc7355114da7a2bc8da72bd4ed11838c0a84c52f663af4d944633251aa52e5eafa7e7f92d365721aa51a5ac7579075891b4449dc1c99629660de57c1d1121e57b557b33)) (k 8 17 0x97b1cb12ecbd1113bae68cb1461ab41ddb661ae45697a61972531b6679866b18a6a99e8f11e1aa6309c4f5b9255dcb71ecd56388f445b6618c72e4c336e6e36c8f18737c585895ecf30cb7bf86394c6718f1b15eb7b9a6c930d92a491679726287fc6c3ba6f2f6392e0fe4eb0cff122cf56848b3c998889bc951126f2f08b8da6e7725e92a229bb1cf625ea0ebc4caf24bd3fa0e5d7f27e679ff675b892a6ecf2e4c547acca988b2648f9c83592a47973395188b56899284b96a9495b50f4650529a9ed065e51d415646796e63c3d3b92cac9e96e40d114ec9d94288b3caf628a15884cb3d5a132ae89ba0a4acf59892a5ea0b14b12cdb64ed252bca15c92f24f5325e9dd04a996d5dd3ba090f92a5edb5e82553a92adcad2c4bd27ab96a8578e6a107f2bd429b19e3facd8f07))
(br 141
(br 89
(br 99
(k 4 8 0xa0a642491650cbc7f3fc23b2eb3add07)
(br 97 (k 5 7 0xdf565412b2566b645cbd290dfa095ab3a53470f656afa56d16b39bf11) (br 107 (k 4 9 0x4caba928fa4595283b3c4fa0ebd) (br 94 (k 2 2 0x1fedb) (br 98 (k 2 3 0x96adccf) (br 153 (k 0 0 0x0) (br 103 (br 69 (k 3 5 0x7741c27b4183c9cff) (k 6 19 0x932dcfe469121f4ad093b587bcb9b5424a962528ce2dce62c4f2df14c61162994944dd41184fe4893292aa42553256a4ad9)) (k 0 0 0x0))))))))
(br 107 (k 8 19 0x3fd2f37c6d86c976a292263d046fda463c145898a67c3d1931d8c13e9791e6794c53d4133cd529eeca0a1f5b13e3399f734585310a889b34d5e56308c3669ab18cc9d4c8c743d6319e533e90521f41065635348729a3ede55d2190f4bce62ec916fd4c509b2294295be929b576589221b4991ec8941d8e1ed8a8308f3feba13e99b589691e82a1f6d08cff2469e1dd2d364a120e7da086798e7d41d312992d3664a43cff23c3d33cb92a516a3162549aa4e8895e8ca628995c87b33cfa1463dda4628fa4ab3c96cc74626e7b13adf2653651c96a0b1114152d172fad87b37c9941b0c46537448d54b5414de6237cbd52a0f33) (k 8 17 0xc733c9530c4b8f667b1461ae45e8678ee6faec5288699b1cbd508679be6aaecc72f4a6448b714cd914ac74a83d87767d054729b2f628df14d732b06d28d76619b21bebb364c35c8d5364c75092b2dc7b62a0c2957a4b9625b93110c971ed8a2249710681b157f18b4524aa359d76264a92c4b7206c567851b3eb614a4b90edb33e6e2ecb96fa3c09352a858e2c4c51cc93679be2b4c556d869b05bd049dc3c9f23d8a6a89d94281b14ad26d9e6f8bd5244b26d8e2dcdf36cc72e60b07)))
(br 129 (k 6 12 0x33cb92f53329d3717a94859b0c5eb6cdf9b84c952c32dcb4932c533e5b110bd2e5b66298659845acd9e5ba5651cb7504af2ccb924ecf839bf19) (k 8 17 0x24e99b5c952b4a726c4d94f5552c28dae5c95a2b54e4da9e35c9b99c3c88a4f054648895a4456e6f8c7364b72e60a37e0eb3037d4d969459bb5cc52b4a788aec8f27659ac6ad8a59feb335e5e998a725ca90da4bb14af2cc96a524fa5ecf31cbd9b8be97b1151d295041cd3735d6641863d2ec651cbc53e5ebcabaa0d4c2e4df4494a59cce322972f1396357551551a08bd31e97251655266a92a6e88a5e4452fadc660e0b32e4c79bc65334b60a2b699c9425d8a5797a67c4454d336b90647cbc4dadc4ed264ed4617b355052f4eea70787b6c19e59cd45b947410d9a0a532514fa59259fcbc284af4b59edf8c89ca7e5ea77410aea7acfa0a766fc9cc08cf93d2d6919e99c160e41c5bb642e60e52b54a6a62283532bd3383b142f60e3fd2f5393662b1c0f2855192d5095a4db3e1f2b)))))
(br 135
(br 109 (k 8 15 0x15a4dadc1dd2350a6eaf052a468f1432b41d4625d6e2349720e9b9fea14daf441d1f26d2d2756e5289d5781ec1cb728d7ac706f4948d13e5ba0c5f8f9234db0c4195a99841c1c4ecac8f5b9262dcad4d95e46c9928c52add2f11f63ca1576825064697c1d8e4951b2dd2f2828cc1c5ba0e52a857a61ae44f946618d6147311b49747a4612333c979289728e225bd6c61a7699cdd361315b9465126c519b4cf959252466198f1146cb78f839aaf414444dced732c621e0c534d4398b94650a4ba8c8fa3695a5f532824ca4a88a6b2383b1424a9731caf5e897a366f4cc4ea65620a64ca8c932bd7224ab10b151ae58a2bcc51f59e28c9944586d7) (br 97 (k 8 17 0x8925c5c8ad19ed1178b731efe53531a785799ed12e48e33cb9314ad0bc63dfd4f29841ab4be11c5f53c9b35d0c6a95a358f68dd9c4ed3346d5a6297227cc74d8ad2e49b35cdc5b9aa264b94a4459ec458b646a2441a969d93723253315684dadcad2658a48c9768c7c18a98d3494a355a4c85698b315244c55a5cca5478d8ad4d4d16ac4c4b818d364cc6d25589726aa224445b1cc1d9262d8f6c5ace4da5d4625c9954b5c969360ed5a1aa4c95b4b2865b44c319535ec764fa2f3b22251a6d1215a8944d25c28a6cec92a6d134b86aa9a97cec9dd2c52cc63cd0c51c4e62a7) (k 8 19 0x4eb44c56bac4b92bcbd1165047b4db1c56d975fc732947b25d3683adc25a92ae723295a25e88bae72341d8a0f6b7294bd638d141ca12f4d51074dc4dd625c97a85ae907c0b1d46133494b15de46459febd2a4c531c3456221d722e58ea36b851ac4a52a4a194317ae663c8eb731c98a4b0716263cdc28d62d76784db1ccf355271b16e2a59e314bd1a2d50ff45ebac0a5e29b2d524bd91b1c2858eaf18e6a94a5895a6289b14c5f41e36cf2a5472b29c27691ae4c5518d50a149c6d076391b48d0729d36569294c42655a41b14c724d9f13)))
(br 130
(br 97 (br 83 (k 6 10 0x4e972ad28cd511147daa4c9466da5c88a5a8fa4f3106ca74c788af66d96eb31b22a4d123444a62ad4bcd52de3f4d) (br 107 (k 6 11 0x2cc48e36b10931fe465992eb91c41126f8db7c24d3a5c93e48b546da468ca8c15cc74c8ca6a97711) (k 8 19 0x1f5551aa48e6f4319744a9a9199e534cf5d86d33da229a91d0e6e247373e891e5d4f49d1798ab4689239b9ac8d8d6889aa5b8830834c9534d312177454652db4ab646a249b9ab232d2bca925a4895d9533156c7c50c4947e366a98e48c7b09f8db3c9c9533156a6c4b8aba7a9dc8d199b919287234d8b746c993563eb923e23e6fa7353999534de5e1ce4e366322644dce6ad2de46224888f65bb64b109aad4e845ab4992c4632a4d10e64e9a258952791a2274df2c4a93c8cc6c93a3d0f24715a689446c93a5b15a689621d93a8d1524ea5e3646cd12c58e49d234b51f26572b3))) (br 109 (k 8 17 0x91c1c59c6c4652d46d239b89946c2af536fad68bab63e2b65637d1722c50d1f8b916ad1161cca324d429d04bd152355d5a992a51e14aadc5d1f5c8aeaf651a654113752e3e4de368cb7d6610659c7d2b147174654ebb2365049f8fa2e9188f28ca75dadc529464e91f48d725395e132b929d66d72464ad1b48d6e4dc2be2ea0caca52a5762bd076b8a1232df50566cf11b2651f4449193ab719eaf29d4226e9fa568fc1d174c48da0e5bc8d722e4a11435327c7b29d4ac7) (br 93 (k 8 19 0x12f49c3fd17ada6d672ae282831bc9797a4ed716649ac693c7c55ca367a5f3712f4feaebd96b17d46638a12a4b1ae856a7a8fa65aa679190a9a495e96cf497cd5a22cd6747d168bc8c67a46b39194452f4fd8e49c689ab238f9391beb592f2f33c6391ebcaba3088d2c5a3236b8d15766f532468b9be9fa3e19f1b31d6633c4cabb236ba6f4b15f5dd4954d9e5ba2e2ee93b4498a4ecf15728d325652768b5e474329c8d9424d8a15994e48d4327ea2cbc8bc6cb76885196e4bd0aa12a4a52cc8c94b48e2ead67868a2ead15eb929dab2b15a25e4fd0d3714da2c7c5bcada235527445570dca353868c7c4fda29b29dbe5085368ab4c7c7f9a32d1fe51c6d2723651c8daf3b) (br 89 (br 153 (k 5 7 0x3448daa69b9fedf52c2c4a1ae8aea7aa11e67241e96c7) (k 7 19 0x4bcff1fe9b8a5254a92c46895a548d23b9268d17f41d3726e9794a911e5be2b552519235cc24c1d16a18db3c097a4a228fc6da24eb5cd908b29288a3e4bb46366c93ab707d968eab2a3e265ae6cae4264f2ae8fa688459e4d11a35d8d88b5043ea6542c729c3e9169190623f6b5748cd044e55d52c73509f447d32a0a5e45a0ca76391f2bda246858d7452d378da33413459f2b)) (k 7 12 0xc728683adcd711f4d89b6385ba8ca96c8b12b49314247962c7678b76f84c9a26798ea322daf1b1465395e2369b47cd929d6e6fcec8da3e26db21371b2c58e579be53ccc3454626c8f6c84fc8f26d1734646a3638d1578c70af0ad425495aa36794f2b)))))
(br 140
(br 75
(k 8 17 0x9148d326f86c9235b48c7b26d6ec31ae61966a316e51b266786d4e569172a391aec62d236b8a337d866790722ea09be6c97a679875b6ac689be619ec30ccfa29b28b5b9112b428622b096c91a8cb72be6b99f435dc0c30ccf888cfb0862946bb29cb92f4b33655a146bb9c8b96f8b929e0f1325a1672f1665bc1d0348c81a5b7d479234bc5ec1c97a4681a9840a9c9f2949f94aad2bcb315e52b3c5195db4aec6297ac39b830e233751d4114f1741e8a2dcb325e92af49529652db1774a586679b6344bd36ccf2bb41af8a2ca53d49537ac93d18667ca6a6594bd5246d98667ca68e2a769584689be61d15750da4694a56d9452e5aa2a3f6d1434a6d2c6a8a51d762230c3f9475d17b25918ad186689bf2d29e8fdb57531abb8d737cf65f1b)
(br 70
(k 8 19 0x314505b697a2ea729428ca72bcdf62ab497a82a38ba1be92ca54148c93236a12959e146c52bca1295b66bacc264a31329d23c67a5edf598488fe4cb3d5ad12468995e4a55348d2f5691725291ab5365994f1ccad24ca2abc9f28ca0acdb6539575146da46c0a85324bd4148dae1a491a65a20f24c8dad14e8979ed6925ea0accae8da92c8d8a36ccf52aec9196625b370895054f531671b6d9071768da0e3f93a892224ea0eb36b8a735caf6caf427622979466f92a1ad1f63d5a26c89346b625f1b5155350422d5a68ca488adaaaa5297a75660a2d0d0346d2594a5ead264c53659e19e4a55f5d5b51f2a64465292d5646c3)
(br 60
(k 8 17 0xdb1112644b4558d9254519e5387d4990ec75093d4b44f682cf5293ab3063a6428d327d1d43da5e4fa75664ab44638399f49d1d499a9566819be0c73ea85b618ea1275b253846d327d204652149568adc498f6408df4965a19e39adcfa35ccf328b728d4a1ed232950a26ca526a929f491a073d0c71cd1b3ed74528a129e5f2d4c93a16c969b46513591a2ea093e97a748568aec9782dc8724d6689b1cbb37c91b5cdb9c841d1b6c8da26d05654a52f25f2db08499f4651d45d1b52d928892944994e449749d4b50ab90b9acd6e519ae1d44c94e51a7495688b0b7d2524a9789d49652b348d72c326aa088510aa72044287499256ba23e99214951e8b92549a369425654116e5d96661cd48f9b2a0943ad09930e6ab0e358515d918a23696683df4b097d5067242d545b9868bd153a5944c90b3551e5ac5)
(br 55
(k 8 15 0x57652c34bd17364c72e455c6d5d946579b22edb62dcaf44d8e2b4af2e4b7618af6bc8c9196e6383d9ae62c0d5e122398fead618479364c946ad224d75db3c67976a517297c1c6297a5b98e5da82978d731444d8f7716e8dd0451cbe460db46e46bb2dcaf37cd9236d73d85697adb364af35cdf13548db699a3689b1e0e07b1b5b663a5e4faed12176c752863a36bb9a49ba4e9aa8e50d7344e2f6520695a269ba368b9ec9eaba3ed059ea1)
(br 50
(k 7 14 0xaf13abb13a1873556a7b231b406b16c9b61a44d95693e15a62a474335d2b26d5e5db3c4bd7257c1c21572890b733cc519ead18e5396e3d95abd6d89693ac535ccf1165b95abd818cf898a0a5f3f2246668297b3d691328baaa92c8d76a1)
(br 45
(k 8 19 0x2dc9f2bcad16e978952e4750be3f91e8f9be671b6aca5f9f16e6bc0eee274db4bc4ecd529d086d2770a2b475254b9275114bed2b307f0beb7af8c35789d2b65e5563f231235c8a1b0c96a6a91c7c45accb93655a8918e6d9be6c9af070519f57912639acc5d9463fa3d5a6c9123a847922398fead1d53214657ab52d62b3c6d9ae6795e5da94458a2cfca55a5235d847e7e5294b83b6ca59364992f5dc8c5b9471b22e91c4c264735bacd8e6f8b926cb32bc478ce3daf4539bebb6b891ae4af2cc3ea4a8b94eb72b5b2176a08f636cfc4ea83071538ba4a459332362891a273751454d765b94a8f09159946458da5295a62c6c2dca552c97aecfa226bb2bcda62b1d9ea1)
(br 40 (k 8 15 0x26adb21cb751ccf45d2f0a2d05596d8c72059e506a65068e2cd434ac6fb6cbb97a2f730c72e5b6819035d8b341d474be3689d7c2e5b649a36898db364732bc9d2e4c75992f25f1b273415dd2c17b416d99ea9a8e5952588a5f3719e1ec63916661223da72389f485a08cf459434462e1ec8b24c3e8a64590aa392c8c1264e90abb0fa3aadd424a83e8ba3aadc2eca451c8c8928297c1d721765c9869d214956884890a7d1b459a752d62828e46bb1764896e2dd66b4a46c5364399b2284730f6a35d95ecf11f4489d2bc8b5991f918a58f6911ccbb67b0d5a35ccf2ed4a83) (br 35 (k 8 16 0x50ca7449663db0cdf2dd0704da447f6191e6d8a35db3c5789d1d5663685798e4a9332b52c36aed9e83b44d90912549d598dab492555457d76462b4af67b1421c5690c89918da2746d59868d052f83ae46b99e578cf5da94594c728a63cd5b6c4840a365cb6d89b589929eee37c7d49535678bb2cc6da9c631ec872dccfa9867cd68e1ec8929463b3e2e0ea5693b6d55d2b2442dc8baea668b933530c73e836b1cc54c9538bddc5d9666c87d47dae7b9185c94e5d94a7d0c72e5323a94a6d274c499992a72bda092b0df59c6c59b4a9b9394fd1bc08afa590a6fb6e5ea1) (br 30 (k 8 15 0x14156553282acaa6cf51ca1a5699cbd170c76da065d92f8da275f0b36397a629695d881314af132c767d2c5d99e3d87d116664e445a08c736ccf458ad4462e2eca0a5ec746e4a27a5698b392ba56e0533230dba08f64454754d4167953918bd2753d4b65f372b6b4a4652859adcbb688b92bc28e46bb6b8a0a2eb96c8db21c93166b71ed8e2745692a4eacc6d5a45693b23628a29cc26cd73449929576459b257a046898ac707f2bd5a6b94b29678ad2bc6393a57acc4a9ec28a9ac7d7748c6b2cc7f568ea6ca2456b3d8683) (br 25 (k 8 16 0x6397259b6cbb25f1b2073344c36d135d97a295072cd8e6c907628c7314af67d2c8da66898cf4d547173172668dcbe97af14e599434d97699a268d8c51b689966c737c9aa2e89aec6395ecfa5e6c6d96699a06899762f4d737cbb3146398a57b3e9787282318b94990e2cd6e47d41a98c754d9ea391b50d2b4ce5e8bdcc3d935a990e4d55367a8e2f49da091b50d2b97cdc6d8ad928bb33e2e126c736ccf458d72eccf3e87d2b5814cc8c23d6e2bd1f2572f2b2a99266d87d5bd044798f350db2ed5a638ea4e97329598bb30cb715aa096e61abc8f26aaaa7b2f18e6cdbcaac7e462ec184539ccbb569b23ab0d1216e5da3c619765791273021d22491cc8f569132931d9e36d2f37cd715ecf31e0e364ad2bcb715ecf2ed4a83) (br 20 (k 6 14 0x6796e1a4a35d8b3204cf1ed86ad25a28c5195ecf5a4b32bb2356b14750933e836c8d02b90cf3655a48a243e95ac08ad3458548a645689ab0d2f5991224cc39192f83a74599725b976a5) (br 15 (k 8 16 0xbd318e6db40d1324c63acca2aec2f4c76da36899775f1b69aa2ea3a5e46d132eebfaf0c76da268d976166c737cc533cbba5e6c4d8731ac9326cbba5e1c282db2eebea9a8e52cbb28e5e8bdcc6dad63d87d4953567aa6a0a8e4ae5f3716e91a9625eb3958cf27d264d8b7296cf35e0633cb935cc7898d931cd737e3635c2155a268da96b14c76d94528cc748c5693ab3224514a31ed5acf2957615a2b55e539ec37d226393a57acc2ed5a4e9b23aa24296911cc7f569323d9365db3d8683) (br 65 (k 8 17 0x8d8d64dadccf36d1716e498b794868dbc7f47e46176519175d3454f4a59e8bd4c36ebe41ea61771336c9bcad591a3536792633e5233c6d8bd942e4bb114a53e857314a52e8da45d3b412724f52591a668d9462b53d12253cb5b72f0b73e8ba5683f916309f4ad598871d49336896942c509326d226c946ad2bc28d5a68932bb678a08da97ae4af19e5cab60e2b5126904cb457611252aecaf6b9b213a51aec9b2bc9793ab35a44d94657c8d8a1b66fa44d928caf14abb5b8d92dc36aec40abd9e2bcbb29c8926457a74d9639ec314cf819662ccc7998d7314c78d8cf31e269f0ad31d5e0af3dd6c8b0cec2d2c97a531b26a8893f13122db598d94bd1f2be46123a19238f8af1fc8b59ab4753651212954d454dd2239ab456abc56aed9ec3) (k 7 18 0x2bc6da2659b1cdf1b6c513e499692cdb6bb18e4798a5695ecf0750b931c9d3e9a4458d2531147b18f77ae96d49c38a7242a967da08c718e4522e6633cabadc4eab5118b867c6c812e497b1e4a2e4cf0cf9c9f4ad10a56e053228253282bbaa622c5c5c95ac0a642b2313eb283e95b1167aa6a391b50d2b978994952f918679773d176ad14ebd2742b37))))))))))))))
(br 145
(br 70
(br 93 (k 8 19 0x568f66aa235d30d4145c8bd541849d478a93d8c51a50a3fd1b1129d4c9aa30c991498da9a9c9aa94a235d29b41139aedb4aca529cc94929ab552488f264d5111ae93261a2ea089cd76da92aaa49098692a44da64d51864c93935529446baa0939536da5bd3b928d5aa9244b570569ecbd88a4a97892aaaaecdc56b5456ca497bfc43d4eae4a5414b51755525ea8a0d35252532de1845d25248d23cd5ca0a5a9922434a066bca762111a6d453b28494a837d5b494aa66aa5f554973e54d2f49492b54ff15b29c691109294ab4569a2d5b496c6788f4bda2236d14ae8292854b3c974c92b2ba68c4cde4ae2e61a8c0e8d1132d7a6942328a36288dce5114c450e367fcb6da8b86896250a64891aa8dd65394a64a6d) (k 7 15 0x34546b113689af4236a993a995894628d520a29128c94a369b9fd5ac3094a6ead61abc12e4ea65071eca36883f8bead4dc1fc3b56ca4978ff1b2758647acc22ea320c26e3694a2d1340d6228c8340d5a549265785195a9b35d3744d861254e4a94c8569a2b10e69b51c6d132362be6f071468f59b3c4790628dae23cd7294b11115ea753657899494d75984ca4a45a2eb1294a92ccaf6791b28c57ab586db))
(br 80
(br 93 (k 7 13 0x4da268f3fc50ca34d89928d671b4dc8ba3e5b89b59cb34de3625a9ed04b192a221dd2b4f65ec716ebd07d2666e2bc92ddd3b8f89298f174be5659b6c207391e4b98b8ad1ed162b532c50fa88844cb55d25f3d4c9854f64ad7) (k 8 18 0x40e5ab12b4932a43e8de4c89e8ba0e0fab5a668b926d5264bd314cf8192b41d46b71466c92d67abc24a4c93d4947d2b4931b1258dbfd9e5eacc2dd9eb9a0e9b82f88e9b09b2fcac8f56c959164dc1d1120e5891e7fa5f1b5184e55741e56a30ff23d468b1725e9aa9b89892aaa268af5052596a7a4ece41f59e3f93a9f95f5d20e9287641d176f08b24c874cd2d66c71725e8b346e66228b3928de28c62a6d323db5c23c95314ad18983a36888f67d22eba16e4cc7c5e932aea7b0717522c712667a96c6e824bd1146e662729ecad1f27aad17256d0d1146e2e4f52d2f452c85a0a5ec7445370b3bf99eafc6e4adb))
(br 60
(k 7 19 0x274a52a424d8e5d9866aae454a3c6a99e95176589aa61a6c51926819664d8995d99e444d561b5c5d8b72e48922ca92549126c96cbc3b98f6f2f87e2a49e126bb31cb32dd1e27a99224912559e2771b44dfed1172619625356d4b46d2e47d5191e488a0b725d25aa09f5324a887204b930d3ac50b16893a345525296e20642a3eb72c58a1223fb0d662ccc35c9112649799e479fe3da8d7697)
(br 55
(k 8 15 0xda51aec2c62e92932cf2364ea6e4da3e1ff0246c4daf63dcdd762447f89b0cd912d24d8e5796e4d8a344c9331caf6c84995ebb6a83ba663fab4b761ae440d2b50d1e555434bcee29428d7642ab59e488bb578b7c0d2f1474341d6e2ec93176499ff1363854c449b44d86d12aea19378884caee3e2bcb733e06132bb33c7b30e26c509d2649b1b576629136398624cc35c8ab912bb30d525295ed718a569722dd1e44467c6c2ee37374d868972629862ded2bb8f851b44cf30e2636caf838db24cb930c446f6b4aedae97)
(br 50
(k 7 18 0x2069b2bcd724d131726289168a26c318a56b6c24aa1a5f1f45d13bd8d122d4145ed2bb0bb2250725d52579071325b9aa83c7d8f17663dbc8f8bc6196e3f16e7f23e83a072f1ae5bbfcaf5c88da868baecc344da215e5c8b44d1746d16e5c9f49d6284d95f0311f4de5268b0cdb0cf61c4c49d574b494e34b6b4929124b936aed5a83)
(br 45
(br 65 (br 150 (k 5 9 0xb911e9922caf99e9795ed12374123688c953323e88a36c3) (br 160 (k 4 7 0xdb1fe61a5f1b19f032571729a54edb1f) (br 170 (k 5 7 0x24b4d5b488a5e83a742e5a214936839f4689733d) (k 8 19 0x199124693643469a9eca4b9266316a1ce49bca4c5aeada45d339a9179e87b30cd52c64a1322a902448ba3695a629a47fa3f531fe8f95e7b176639ae5cb5427b1e3f95e67b0c94ac47a0f4569724cb5499d4c5723ec78fe2dd5e67b0c9aa4ab10a91f0cf5698a4c9226927288a7b531b66c98e6b9ec5b9ae5c98ed50b75799ec32c4537d2362ec8f0a6726869288937948b750d1b41d2f9e89ea22d127ac34ce9b69)))) (k 7 13 0x67a3f7b14a7fb64a30db9291644d86292527037b28d994e5a28b9445c8b728d8645a4a4f49168a2f550d51c4894d9162cd1f44d864f549113114e5a244d1f8bda4978a6a4ad756d378da868b94b8f8af83d043fd664791ba18b93fdae344d930cd78fa272d))
(br 40
(k 7 15 0xb12eca5113639b65d9aa61ae42ecfa92986d7021d765896661924892e53a28d2a0a39cad244b3d4ad125628cbb3b9a2c510a4593a30d17494da0816790e3db448b51889b0d25489b299ab43f85cc1c53a0a4a314b3619163162e6649eda58d2823da8da297)
(br 35 (k 8 15 0x11757430cfeb48932f54630d222cd3f295b3411fe488a35e8d13e93b550db2ccfe27b415b47b2f5461726ad047b3fdb23d2a230d1b3f86db488f44cb351925489b32d1461b4a92b4c53491f4f511a98b72e5aa264af2b4b7618ff47ca33d95d4a562354ad18e1ece5494449bca47f89141d2b14cf49ca22a49132b2299edb5751a2a4aba88a7a4a66630cd95253d445174db482e4c5294ba3d5b483a744d9a2839f53d14a30d3a9e856aa364d530c8da0ed123e7f99e57b5c499b2578cf81acc4dd258db16824bd1b1ae452de2952bc0a767fa274d25689a1c569c42b63681a5689ace5a83) (br 30 (br 65 (br 150 (k 5 9 0x56a0689ae48123f293fc50ebe7f93d97c6c187135c9a262962c7) (br 170 (k 5 13 0x41c1ec718890a6aa0e9d13b6d1a244a0f5d1345c8d144507ae97468a4b4d16e97a0f3d) (k 8 19 0xa8aeb4d1f49d4d5990ff6897694d74bacf44ccd95698a368933e9414a4ad19e7f9f4c515a35226bab6868ce55d545814a5111b299ab4350c39cb039d5b69a2567d5b4ad1b54d9292726661ce4a1d44a0dd67b7d1759eb325646acd46ca673d2c6fbb9125655755b69a9aaba62559575759e94d1668f98aad0d9aeada9a9f494a6ab6a9a9d23683cf6fba526a88a525d67a2db5127b756646cd7683911aa346728893794a92a09174ccc35067a1ae62a6cc729377ca889ce5414a4a0cf6fa525410a5568e33db6aea1ae598d6d15051f4cca0b0e9b69))) (k 6 9 0x1a56645ca9294cb46d96e599fc8b9795051736da430cfe2f53f2fade30e5e5b513679177fa8c33cfa929325551361a2ed9)) (br 150 (k 8 16 0x30ca8e3461a4a910daa0abb6919e6d9867f0ad1eda235cb34c986a31fed911b446ee35ea62a48a3d962152b14591125f1b4ac67c4da22b6a1c6d1fa08bb0fe7f9af1b4464a26d1f9981fd5a5c98e88c4c97c6d868325233cc33fb1ab4925489131c4b3519b24ac62929569149592946cff56acc5698a52962710aa4ed13568da52d3506290c34891347ef6b48db30cfe264c3519b231d291ae958d7c0a767fa274d1a2710b728e524be36639feb32b6b99368fa2695a1d0633) (br 160 (k 8 16 0x1aa929f5352d26cd7462a0f4d1226c8db3d176619aa5d1726aaf46ca746898a34507495351fe6798b5d3e8499227d9e86294b4d4d447d753d2e852d347d4d53d368c72ecc530cd54ea0c7fa52249aa3450749535574fa1267d9e852d35354f55d2e8db4d53d30cda3553a0b1b248a7a2a4b95e93a3686d688214912e94b4d5b53d1766a98a61a745d9625c966619b5061520e9e834926a35a491364fa364d52e57a3653a33cda2369db2a989ff4d5b42ecf46894a21572629f46d9866d27297a0e6a9869d4187c61976365ae1b57241d8a27a6d688c30c34e8dab91b26b99e61acc2e8dad131506290b33b91f365369ea0e27a6d275a230c8fa0eb919e8f26c83b5c67a5e7fb4423e3e8db142ea7a2cc972953a2c4a5368550633) (k 6 11 0xb746c972ee63ce5111aa6b98b31524688fa50e2e9998645cb914c8b30cd73452f3d272a4a229eaf2b594b25d864f52999d344969ab6a7a344db45c8b30d3a3e82e4fa528a445cc3519225d2752f55))))))))))))
(br 150
(br 80
(br 137 (k 6 9 0x18adf46ca794e176cf2e4c56fd4c5d96b27d8e2a2569a539628b3314c767c44569be1fecf35cc79c939a49b335079b4a724f5ae5c97a132b4a72bb2a4c5679b33b) (k 8 19 0x12f0225315d97aff6b8bb2f4c59bcec2666f5b18f4b1bb6da6f432cc62ccc5185ba8d3328f5b4dace1bf531b68326d3311699a8dae31cd70d72ee6252ab67119e499ae5db7e86146c9d3c5d99edf4ce6e28edf4cc50d9e6d96e9997a63c449b9be99cbc6f96e27b7751532264e29cd05671b172569665b9535d97a628b3978891392a4996daecaf2ccb737c348b24cb14cf88c0c224cfa79be998c51ff7f206addbc67a62add3e821bd4b16741a3cac08b2656649c6d9e5eca4d15765c97a629b32727699b1215b57f0a95ae34151c67cee372511b31d456d8b324cbb40d6e14adb2cc59ccd039795737d2fa98b31532ce36a5a56bb7f9392b66b1f))
(br 99
(k 0 0 0x0)
(br 65
(k 7 16 0xb32ecc318a37cd130cda36cc3bd8c5074ad1b68a30d3726cfe30d2251c6c46d865dc9c5d8db4ed4d3fe37251ae2c59e2e4cf6f8df61c4c5d86d46d4b44d866cc7c26259a3ead264a7619365894a2cca56b9b22929cad27b2c49c9b33115a95acd8a1867b22449acc56a95a21ff4337d9e8d)
(br 60 (k 7 19 0xc32ec7fa34265626294a5c839972d726c8f2cd46264a52e44a224a526459a767fe04fe2245d294b9a292216262da4a510ab4aa4a0a767fce4d946c6c2ecd9346369dcac8d94a5cca42dcc52e4a2aecd98dc9c5491b9c8a6c6d726cc94628c3314b99d838b7c6fa3485266be314ff2e69a30ca52e4cf948df9ac4c2a5a26d986679226c85717ccf5296f11) (br 55 (k 7 17 0x14e6b97a68977111b6a3a3c98976ff4ac889a24ed769fca52727325294cf1ae6c98a2ecc56797a1be518da67ca587131766d9b22ec9f6b856a8298c7c56962449b29b35d865ec6c4dd2f6da963154b618b94bc61a6c5ca3c61b5e361773723d451362edaf1b14f2914f278197b186bb52c5d9af1b3fe3e0a35d98acf29cd935c5cb7c315465cb0e2697) (br 50 (k 7 13 0x12f3fc4d8b75d9fe971525e976172633448f0b9a2aed2f1b0b730cd733e366dca48da06a3a772b2369582e68b1b5ed7727236449729c9b3250975393625c9f2f58a2f4d9264a96b9be6899e314bd14e688d6af2b5868d96f1109937cb92b58630cbd314b96b99e25c9314eff4d57713) (br 45 (k 7 15 0x186689a45922461a64d91624f95a36cd730cd15994a2257b1b17a569a32b23729062accbd30e37270e64ee364091e30ccf948b4b14bd365ff131329cc94618815d98a949ff1f0db26ce6479027f89b2ccd71666bb448f296361b6679af1b948c346e4e36c44a731b928df33c5cb0e264bcc527cd716ec318a6bc6d133fe3e97) (br 40 (k 7 15 0x4445d98688a3ead344bdb49a4591b6a38ba9391b7fa822ca27490a76197a679a2891a2166ad2c58667ca461b64574df6d9865a58d293451fc59937aea8229986a3246362ecd993a4a2ecc33663e6357b14a7fa236919e619fc913662697) (br 35 (k 8 17 0x1375e99e5b98adb2cc9b8922bb0c3459e5d98a5e89b2cd861b46192636da45991ea3186912d234972a4d152f1b18668ccc35ccf9da5e266a9124591a289047a5f329912e368a39b953b4ce62303097619b6998c32f4599ae978dca45d97a68cac166c335cff33c938da7630ccf81a565157727186998d244b126c8894e4a2a5e37250c394a5e7f85bb0cbb3652f1f1116188d444c5678c32ecbd314b99d88123e6a2edff13) (br 75 (k 7 19 0x98a9f3751430cbb5391268936810bb6d99e5ba3c5d966ff186d886226cb1b4949173690c5b1c681dd3244927990c5c9173695268a36c4db0c933f9413445315299136c35185bb44a548c6c37db6618b3172d78dca42cca7618524b98daa3455ed77271b65d97b6349151637251ae5a4b7618b73fd7b8d92230c9b3f9b31f062a88b330d1b3f9112b6f6314c3b49291af3b33c679beff518c3489b313) (k 7 16 0x8da66ff4ac8dca52749494c7c67987131fe948d12ee22928df2153b44499898c526d1f089c48cf37ede4face375f06cd063647902a3a767fa560daa2c6e52237452457b3664e928df2648f3fe2636c39b0cd104c984a94e6aea2aee234b17615369264d99d8d12d2c52f4d930e2233cc39493b95a4e928c30eb2f1326ccee3614b453fc61ca63f37)))))))))))
(br 155 (br 70 (k 7 14 0x4be22a0a6294a4e928b12749f2a4bd2ce3689b0c40e3e94a4e92a2628e36bb0858db3c25465224772b4b38da0e4450792b6c928bb296fa6c9ae36d666a829682cea5f1b49d13678b33553a41cd5495655e8314d5a0c6d2544ebaa1) (br 65 (k 6 10 0x12f4ec8d94d88b0c5d966ff36c49e266db3c93a36998639f6fa24a6faecd933cd5569252771b9e91b506baa1) (br 60 (k 7 15 0x9cc6d29494619665dc7c85444d923e429b21d186678a52e4da6c8f43552741d11a28fe6ca7420f414452949535be9f451a8a6cd742e4b38da4a6ca0f3d19e639aa5c97d4d53a1393ec6d3544d25ae8c72ee7aa1) (br 55 (k 6 12 0x14b88a262e636c30df355870318667a8c8188f4e6268d90346e8a46d1351aec33cbd888bb2b636db15a629725e94e6395e6b91b47d2b2767f93f135da06131a0a5f1b15a4e98e5ec44bec7db6a1) (k 8 16 0x7f9b77b28c8fa0f45364446369893189a5237e3f6905ec458651966838cf89976445296dd5436c8190a5ea8c6894a915163683d04a5a7699898b6ccf2945199f3b0a5a0d1c6f9332f8d8ff93898bfd470a798cee2613292a66629aaad31c6aa7426aa797a268da6692af6221f46aaf437d76ad8fa841731b618c33fd663454130d45236a35d892c44a292251c6d296d88898e5eacd1340c1729cc1e4a8fa22db1beaea8253aed425133e6c9729492547d1b41efa4c5134a4619bf1fb49295452f49d2513b1f41eaa166479a252c6d272ed2947e821b6599361ca7697c6d0349cbb1fea3a771315a6392f44d1b4cd255e93b1115b1f5096c2f53d44d8617ac38d829e9a3e97a9eb0e064451b6d91346d762f53d44d0323689aed4265))))) (k 8 19 0x5c97a6bc0c95a769c8996c47135539b68bb2a4b3314d5469753557a31c2dcbb3e89a2a8da31d7a5f5652f6ea4917a638b23c9c46798e5d972990a35b9ae6797a63b567a2653935cb488535663432929388535663070b9a077751d27679be5a57bb7cac37d6f5bae93156c389aa9d5f55d1326c98a6aa368b1b2762769e9b44d173959f45d9626a98ac6a3435e0ead966bd8dc944d92663847ac4a92dc93679be19e4eac4a92dcb90dac527ebd6d8beaae5ea77432764ee869b29c5753db2a765ecad762ecbd26ca781c5c579665a5be5c9b2628b73649fa6283b1c5b94e63b54fa28a451262d1d483cd49cb137d18ed54e89293262aecd5468aaa6a92b6cd720ec73557b1f))))))))))
  · exact (br 115
(k 0 0 0x0)
(br 98
(br 129
(br 142 (k 8 15 0x29ec72d283aaa51883ad32f2e8d63c883add1729e264bc7945d07a5883ab4979264fa9c4b946b76f8b72f55f20f136b8ad13a56986df1028dc1d176db24639ae8388b1aa5996e5d99655cfd46c892b2ac9fa8ece29a5957483d2c6fa3e5bcd4f21664bb7cbb30cd756cc741e261bf3f25c63c445155d25e7f4d28aaec1db7191b6568f229c4097b2f4ecb34ac97b0e0e1e50760e4e4bc8f906db0ab2844136e5eaeb2c935b883a6aa30a1538fa2853299cbd8e18ea347daf23) (br 134 (k 7 14 0x11f4fc8da4e36a7e13f88cc489cbd1f49d2e4cc6d2ccc34fd573713752d4e44451b0d6e6d83692ead2dc3d92ebead2a76f8bd6bb2436d965684fd4eb591699cbcdb30d6e31b2f2564e0f22acb7329429925e8fccc97a9d8e4451b2ddaf231b64aa26a19be274b3a869ba574d266b5cfc93c8ca58a737cc3ba8cb36cdf30d4bb4cc65e4bc8992a6d8d8a847997cc497c8c8fb02beaa34d0a165cfe6b0f) (br 162 (k 7 11 0x47c445274b888a637d46a9a2631742d2bae8a72dcbb2cd5a236c747cc3575573722e4aabaa68a5165852562245d4b4ae6ac919127ebade70a5e5619a91b36c791b69552d4d469614e54dae8a5cd56752452e6b5d1e4bcaba954e935575672ecb714a3daba83b6d5b19) (br 154 (br 86 (k 6 9 0xd5979469f1194f94e8bb6cb3119285b62a689b265eb70ab23db6bb06aa861e8f83693e9d1cd9236e32df) (br 94 (k 4 7 0x48c97c3cc335c535116d9866bc64c9) (br 166 (k 6 9 0x6fd0d375849b98e32e1e6bc8c87cac3c861b6e1e2866e36d9260539aac7c95aab110df1353b5183d9865d1b5b64ee9719) (k 8 19 0x43c6aa73235852b07b54e7e30eb691895598a3191774b95728cacd84a5b552f193754e64630288a73551bec9528aac8d662ea6bddd93294a348e32262dca7e52c3c2092a508a2284cb231464c90a2ea6921622c90d530e262cd464ac671a25e9fa4e8b9b647d274bd8e6bc8c4ae5ec29b68994a2871b0f1be8bcdcc6a768992b19de8ab43d4b14ac9246a1554b0aab1913f2961e918852651164a338dd68d737d2b49c98c3d170b3518b3898df5ad432169637ca3191564296ec9ae859a2298a4e91a8c5594aad9119889cc6567132628bab68f89f528f64e646db21ec2a2e91d2efa9d0b92ac792563232942649396c429be8db44d6137d39356ba6d17709f50aaa88afb314fe1e10abea745baad61575936d)))) (k 5 7 0x1271424690f48eab391463c8ba41cc737d2a89a2f19)))))
(br 109
(br 135
(br 134
(k 7 15 0x29aa12f49d234ad12a4e95a468b92ecab2b48fdd43fd3bc0e9456d455da684ce9ab0cbd055452db4897d35514952dad9b430e5e7f94d46c89cbe625f1334c55b45e4a4b416f5b999869b23d3797892926ab284b730c8f658525be61a66b1a5a9acbe269711b2b57e5756f2ec4e8d4a9a5d6e4bd8f23)
(br 130
(k 7 16 0x2451b2ac265564e9433f144284ab36aecb92dc18f134dc8f26e99a6a89a729b1069b9369aa669f6f89b18e8f9288f3fca088f85b1c4598e9f65889a674127d6e2049542d32a52729f89342d5330e5a4b66a12b2599a2e37ccb89a5c6588db0d6f230a6afb857067226539536564fe3e918aed34529b64a2e62307)
(br 146 (k 7 15 0x1e4976fa0e47a948118bad92e9f8e265a849fa0e850da26a62958509565c976468ba175d14a0ce47a94b93688a408a54aaba7d2463eb1a128a15051936951d28a1c098113750d466a4ad5748d0baed341be5da94a1246b1a5681d689742d1148c5dcfd6d4c73248cb9aecb42acee666a6294c2348e229b535f56123d379a9372aebaad047a5d6e12e8524634a05562ec55a5d5a23cad41d4abd) (br 131 (k 0 0 0x0) (br 166 (br 150 (br 152 (k 5 8 0x5baf52b1be55a838511a5cd746fa224c96eae97b710a53091b49) (br 145 (k 3 6 0x12b0bb5b98e4bd3d3b) (k 8 19 0xab444674bc234390b4615c97edf05a30956cb2ba5ea6aad0a9906df5048fa6e95cceee26695ddf524ce762ec6fa728324d33a794f186c6a50c215a2d9925fb7d3329e9da2c97b0cda190df2653330eee0df36cdcbf9d8834ccb5b0e9e270ad6fa662e479244932eca12fd86308df18499528d41e4bb2fdbe2ed5a2ad961bf774ec2a97a49d3d331bf635290c574bd2b4bb2385a648c237c7d2b456aed4a5121653e66619fe9d97c5d94a9ccfc4ed53ad97eb39339b9fe30d6356cab4ce9e97))) (k 5 10 0x568da95a324ba47531538fa568ca7c99cbc3697ac3)) (br 170 (k 5 10 0xa252a741974f574df4cd2e446624e52f446464e4a9a654b2d) (k 8 19 0x2b422e675452e2953b7704bd5d4b4e52f4ec8c45975264ad4453ade8ad446fb311116355adecfc9c98631a9bd051997a22bd16127630ce4ad6f93912255ab51610bb0b7c612b47d2a6990c3391136f9539995344d332ae9e53d61a0a5eee37d3350455d3c5eac22f46fe155a2c3419ca96d20ad1bec24cd050b266586832f282bace511ad8a0dd4beb42ad14142c8da4a65392e311988979968dd041dd6f871968fcccab8c25da228dd3e463273325ebb29ea0ce67f2d1995d479bba7e5d599989612173929e15adf4cc7d2654b772925e93952da4b8aa6ccb0abad6ca0ae288cc465a733f96db42b6ee98a7e5e9390ee46a237725769132a0a9f5b30a5eae3314fe5b6524612e994c5239692325cc32b5962724b517aba5cab9456e173312625ccd5bf5d)))))))
(br 141 (br 150 (k 7 15 0x142bb11a61463234c350ae446a74ab2b4bd05ed04a0a7d0b8f8508f2b7978994cdfe1dd2b4dc9f24c8f28ebb8f2cb2ddbe52c525854ad423cb7d8ea51be5196e6385bc7d7b4acbf2cea7aae5154f30e3f852ae63d24bda69ec525329983fa8aa12fdbe525459b8c297aa4d050b8fcc427e3e1323fafe5e4bc4f4dd395b8bf6facd23) (k 8 18 0x41ca56749d2836d13745e628cab42fd7a2fc98a0e5ed047db68bf48c8ca84ab2f4a356c942634148d3b2071a5eb0214a59b7c8b1662ab0c5d0a1264b35f956648ab4693a810c4508f22cc9f5f8b3559923245a28d1a4ea568aa4d346f842ab57e20549509564bc5fb1d0791c7492a32a482cd2341efb395053a2c2ba933850abc2ce57d4471a1079c81089b3952a478d46888a326d083cecdb8d5d4a0a742e4912941d272812371a22c59b7cc33688cce5234deea2053b850df184da4e98d234599566d2770a9527349a698509fa84ab36c9511526da205855263b05082a447f1e57e45cad649562669b9056f98f4d29b253696928705324f61beb7cdcc952e624bc5fb1e470d)) (br 150 (br 127 (k 7 14 0xdf18ecb50c262a10b950cfc8d15a976f856da44c91e56cfe5e1fcab31d971341452cc72ed874ce7e36a620d63b91e6f1f49934ab8a9c8997f874b84ba62a72e5bf1125ea185dd3d6b57456b7e7e14256b7cda23ca350d5d15adf4b94b1914f88ac2ab8a323c995768626ca728dbec289994ea7c445693a5cb7ccb98c345691e3f98ea19971f) (k 8 18 0xad16e4e93253945c2b16b6a3a54d5bbb8408daa4d36d27b282bb9332669bdde9a5068ea2977514c99a846dcd4b4dcc997a94476664d51d3191da1cfc2651d82a8a5facc5254264a3b3116eab8a72a65ca6686ade5e29f114cd6b50d394be6e2ed3f4e63e4e4711399fa62cb097a9a622fa644ce7e98c458e0fa23d0d468a74e90d2754226b3723c38a750d56a5c5691a4e9766d0a72dd2e2767e7b2828ea233115a8cacc5052f525359c8a0a6b530d4614c9354bd3756a949f94a98966b96fc4c4bc994458e61d4f30e3f230ad17651cfc22c8f32e3e9589b89a945d9467b13f15d4228aa1a3cc49f91e44d4a4f94661a5dbe9b8a127c4ba324954224aa12451e25d851153251a945352532d3928d4291a0ab92f58e26ebb4fc97a6f3323e8b142c707b25d4256b7d7f0b)) (br 156 (k 7 14 0x20e8b5b44c6faa4d8c8ca3ead04b99e2e45d744de2e97a3e88a7448c85afab2c6555ae83089246502972aaa0a16bf5e8a15055b25282aed340c75debb194446194b234960e2353744533275be5f58d1725ad3a1e8a12749b5d1b4584b9aeaca2e71a8d8bc144fe828c8b32fc9fc162e2e4c391cd4ab23247d564fcb35faaa47c56cfe4626481284b924695a669d0abae9b45dc6f26ebac6a360b13) (br 153 (k 8 17 0x638b6a58bb37c141951d82cdc8d1314fcf63689559afc14b4ea1aa730cbb3d8da52b251917e29ccb4b8da20a25d7f0d23b372e482a7566465055282fe6b5d2f56d2829bc75059f9375051d98c5c8290d466232325e0979b8f6a7c9463cbd7e15abf6f8df31cbf8bc2cab282546222875d12f4115750d2f32c719fd555b172b31ed318e8bec1555504ab1114bd2e36ab652b1cba90a55a2282ae66a0df50e6a2ce23052b6b4a3ac94dc9b9933186c4c888972965faa33186aba4ad2f47e9aa0aaa4fe6a29a9fc4489b7e0aff) (k 7 16 0x47d19444172a2a35112b632464f229cb72ccad5f8979029d4dd4564c748e9438fa5685a5e7fd34a1a762fea9cdd1d465932e54323b1189a5e50543325374663e465117fcd445e6a85935464505352cea685a874d5b63e5363b0504a9035383a8a16382a32ad97f0750d8e4754d9b97297a5641543324632ce3f25))))))
(br 111
(br 89 (k 8 19 0x45d0713f9a8d58ec4d2746c1dd198b88bb0ec294c774664e54d1783919899139f85354b254746153aa6a3b414663609d2ec4eee6534662f3341cc332c2da8ec5cc383a4e13a81476331337c1444c86c6e0b2d514ad0be8fa56945aea3b334e62e8fa364cd852b63f8d31b47c8ba4e8fa371982a0c8693626c575b91b5344dc3f8da270d498c32dd2b4ec4e4ae238ce9398e5bc4c8e92b86c5d071874bd458692d1c6931b4c831e268dcb55541423325444998eadaae889a4cc3369a55f5694161a91409274652b0bb132364651149d3449e0b0d4a88da4d2f122992dd5abf13b20a97adc2e55e4e8f2ad9059dc5e666588ba8ac34760e27f195544dc150d20b398985f89356c4ca727e5a97) (br 134 (k 8 16 0x266a3c7c47e1ecb21f2b0c997a231b3fc5fa570b0bf368d729c9531c6d89a563250585897c4c9342c64bfcc711a4297224d4221d3e569b57642d135cd5f217052268fa572d4590b44d460df875cc1b5934b57c36a85973f23615a4a9b59251d1196896c2cb730d1b45c4a90a6d5f92b46ccb1439796f138792f2270f1e52d0da4e8f2c914e318da56afca331216575594753153489a167fd7c8d9fe85a279123685dcd7d6486babcbb29c95a8a8da6661a9abfa592b189a4c4d1f236888b985d6ca997e88cc65a44c4faeca30bb89a3685cfc85a367fd360a7b2b6568a710ab72b5364bd174592f44d1713f0f659131dc9f5193344d1743d8652d3f2e45fa26569465ccb457946a6ab69fc161697) (br 99 (br 101 (k 7 14 0x14a4f9470b25ea394f1f29a4e84ba6295c4d27494b3a571b47e5aa120c4bc9f5ca265194f190974c65e89a0f0f09aae2a4b421b70ab4cb45d24a2ea727d2168dd343ca754a46426479968ba3e877a6a945f14a7b4757705) (k 8 19 0x17e7fa2e35d2c4b8be36a0c25a83a3a93a9a2e97a2c4c4971f498c756b5b8971f5314746d9791943c7d1332d7fa6c4d93e3d95350c1b58545d49255ae93079969431341c89a0e730e6499ec4b48f4b9313c94d5092d44f0a9fa6d4a518a68259b48796a4c24cda9b29a0ee998ea5aa35fc2c2fe172b04ea6c4b52b4d9e457d362d9ec4da2647a4c24e1624a6d4da854a18d131ec835c92d44d7f1b13f1bc51a1c285199fadcbe21c93049d3616979fe8b8de4d662a10de9f368bf3d87d135a68fa1b47d4ae5a79226959bc828499172d8986d074f22363bc1479a6893194992ea854abb)) (k 8 18 0x4e95ec3226a3534a5082a5ecb8798623293a3a82c2c8ca16bb02355ebaa6cb72ee0a12a6d5b4ad50c6e7e9f09d96ea0a3a6aa969ac4d0b46cf629c862fc7755c5751cda43d4b838618832f41c85a0e8ca8d3e20e52d15651fe87d75254d492c6d134acac4e533838c28baba93341113c2b83394671a4e549466fa2869bce54b43d3b1ff3349eba50549b684e6fb07272972953f20e4ba7e98d74576836d0974fe329ba74659168d976ada293f25d0709741d3161a165dd15aa17527f99b69b49520e9fd74aeab64a15e21e775294b44d5acb226a34ac4c4a53695abb133ada62c39a83da2c9f22661a5d074c63b17))))
(br 127
(br 101 (k 7 17 0x9a9114665b3f26aae8c2368fa102c283aa4a9ec3a655d133411468287a0e93aa714d82a167d96b1c4bd2d44c89ab691c158f0f25aa28a2b1d3f205331b20ea4a468c90f9aa8b1714e50a2e64a0a12fa4aa3234d5311b51787a8a18e3bc8c5115d9fad25f4c431d4e4fa63871b65b0d) (k 8 19 0xd54da16a51ecbd20c2646f4dafc0998dafd369f13e25d4a5e845cc76aa5e83ccd130a6a46b1a933386c2d4511397a232d22e5ec6d7ea318e1dd4525ac720f2751a9c518a388a364b52728c89a171125b1b63aac4cd3f4b51b5188dccc6f5584352b5fcce16af18e8d882a1e96b1d1b898274a11858e5eccc2949763a64a755adc48c26cad216668b9b61a5350f5d52d46d3e4b50f49c9590f89adc5f92e82a1e9fa8a1e53f93b549597e8f92d89a1711185a697a1f49996a8b1b63aec999465b886a04951768badca391851cbc96c454389831e233343d5d85a0e4b4bd45e36d7))
(br 107 (br 131 (k 6 14 0x4664a88ccd278591d9182fea70b32d238d91d89946c730c6341970b7d9cada928afaea7e46e8a8e91999c5c93a3661a26bd) (br 137 (k 7 16 0x14f2d4751146c8daf488a370d45c4d52d9caae42a5e51a228d8889968daacb92dca3869274e62e4445bce51b5edcc9522e86946aba228d96e18eab5eafc28c8523d114b8da52a464b5234757a575654762f19) (k 8 16 0x43488b1c0d2a0976999285592a99978994da222fd055bc8c96923929238696f1b11b2de1a5eb0c1bcab978236c232ae64dcbe1a091d35314b65f0d3c8c782b2c3d94a98a662dd114345ea1a51c9646264a50f69894aa321aa0a4b238d91943c6370abeadaa2aca9aa4aa52b68ca7e7b2329aa4a86c8d3165887cc4519763cc8d87172224c92f4e51ba084c97ea5cb51d998811052fe5a2ea3b992564a27c7b2d6338f6bf23caf32eba4752526e4949d2e4af91c6d5d55c30d238dd2c4de37452ba92cb4429232ed3265cce1a21a27293aac9f42c94495413d8da9194b1b2ce4aa5e49d2d86c457a21a8ecc4b6a4aa2a962f0b))) (br 154 (k 0 0 0x0) (br 131 (br 97 (k 4 5 0xc91054bd3f2b236a2a3b17) (k 8 19 0x43d332bcb715e979464cc9328e7e9f11d5c55d8c8de95899a328d9e46f82992b315d82a8a4e531475458d9194e54599c5c8c9414bc146b742c9f2be82a5a232b82a4a16da0c15114c54d10bae89fa989f56d539ba3250a5725999052851944ccb24b339f8a126719a29232842044a8e2972853a294da24685d757d3ea9a32c15459c824679a5a4e9cc144e69a8ea86362569193e5c65ecb0a0adc6f4bd2382c4e1ec724689a168ca826a927a2897ccd2343c2ec6e9a12b0b20aa684f1c52240acc858ea4da8485a7cda09f49e4b0b46d135e9232169196653c9e3abf)) (k 7 15 0x256ae848e668dcbe1a2672f9f90593abc92893a8e8fd9d8344c92cbe5a4fd2f47c47666aea8292aae462652525e6f5092d4bd3946c99a832724f1f82933575258cb1c4fd7346d925dcb31671b4cd5b829054754556d3f8cc5c52492a830563a7e4153f4c62f0f))))))))
(br 106
(br 113
(k 8 18 0x4dd2f25f055150b2469b8b330cbb8289da2c5c9ea0aaaa17250975454b9eaba41d2f4e60a0bb69cf56748d374bc56d6e6597661c162e9a82de0aa8abe98a471727a51a5ea5bfe1a27a82a1a7fc5e564fd4f4bd073fe2627a82c1d2f4ae4b33169b0a869785a55db0a5f232466997f1716e5d9864dd7f132825ea9669c1e7a41d4b42e8a15abf30cbd0bfafa8252c5d07928c325f134966b2712fa690769a96187454966e468b330d3f4dd171414e53a3ea4a868c2b72ee0a4351750507496465655151d4d2829ba730514d59a7e86a63251314696e2ed157f1b0a08c23e9a6b789a964f8a6d048b2654b8d9378ba1703)
(br 129
(br 101 (k 8 18 0xc74fccf0fe4785b2cd6e1f48b244854f98e264c3558b731cab328c70e63f8c727d0a45946a13793d11495a6b5d1654d2368faacf24cd074ad1f46cab41861a7cab4691727c4756ec722c31e3eab4bd0422d2e59d3f3baae21a7928e8e2ac979393d8b8c32e60e25c4caaca1174a529e8ba8cbb63833d2e419573d17731c8b645414b9572f5bc8c3588b4fc9d1e62e8398e7044fd6999a3693dc42848b850a18baa6a6a8e1ae46a0d248ba4699ac6a3a7e45d8f359e83ca5c4695acf31d275188eb3d2741cc789c6417c6f47c9ea968fa5e2ea689a976b4c5c8752cad4f889adc878388fa2699284ab10e8b8c237add8ed316d5766a888b92b696b38265333ccd4ad868a595b352e84fd3a56cd54d15b0d978aed051919f35436270f) (br 86 (k 7 14 0x1771744d0f27c21ac29aa1a27b415ac8b23f1789adc9790e21f134bcda3184c93ed311747eea219a719075a0a2e69932a10feab599134bc7d45d7244d2f21cb35bb3d3314255a7e47d2b26b194dd0f5c91921d1343d6edf) (br 92 (k 8 17 0x508e64291630a4c8f9269708b6792ec320e4b8a11fc9743d9e9f26ca3023cf23992ec325641a2d9eab22e83a4622d425588ec648ea82918fea1116ab67acc3e88745a2e26e919e4459369743d86b7045aacb367aec8f91d46d1f4ac8e91d8fd05561f50d2ac8d25e6e2669da82a2c741e49b2291a4acf42e8792163b351b6324d50d87b7c30c971168f1868badd420958b91245b3cb723c8b96e9759825586cf21c9710ab719e8b55936d3) (br 89 (br 105 (k 7 13 0x20e952245593e13e3e9e4894ad04a4b3227c794a87f27ebaa10b7a0af441d2a6111b5b8418fa791fd9e4393b2ed2e27a9d4f8a5a773d2969dcd52a27d7b1716e10ea123cab67a2c8993d574750f27d1b51d6788eb3e0e42d174390b47d074792e12b1747d3e99) (k 8 19 0x4b93250a471711f27d37275429188b4bc1c8f9264cd1710e19c9d61a2e49d04af90b978fe8fc8d4245d41137234b8c325541017b0c834ea244aa84a0a9447c894a98493a3e898aa9e48997a655657cc32171722e619fc52a3c535274aa971f8cb1c1e52e4cd1713daf85e1993e8f89e0fa7925c4f9787b4391f89b0d425588ba849e93aab52adc45d2ebd2ec4c92f145a0c5d074ac4f545a0c6c2ea963ec7d0d5091b47c1863f4129697c75560792e8714e8fa0f2a2a745513a5d6b549165133d1359e9062833d27f3550c4c0de9d22d6e4fa8c1749d61a5632df12a5192652831cfa45d7445b0d1727ab6aba3a8aea933d534fa1d63b4107d1d45ba098e518ff4b50899294ae8da8ed042858f4b5585b53d509127d02ca86a19e9748b8fa459871d1b4368fa8ba9632cf)) (k 7 15 0x1132469937c268baa50ae9f599a088990e51a6cab99a2e25c1eca59aa2e979dc87a0497a7dbeb707720d324ad1f6f81ec773ed04a0b7d175bb3c89a7a439138b956d322c23d12a692e45e4644d2b48d9e09f8391e9593691cf44bcbc4be0e479364f1194d8f687136a30d3ad92f43e0f135b88927c3ba268fb3c4da4e87c8d56c3)))))
(br 111
(br 89 (br 85 (k 6 13 0x4e90654d3f434f22e4992b52f3329697cac4951d28f3da0863b0c3718e9b5dd674ec4ec9e9629a9d2e4ad1b63221a952845ba829d829494353f5043ccae6f1b) (br 75 (k 5 9 0x54d6e26d86a5a760974b2b66b23282a833b8b94f3313b26e6707) (br 95 (k 7 16 0x1546d03ca831737913258c69d89a9a5453d86d22d863a934434aa410fe3391624c711848b8f64c8f67a5149a41525369694155586897a8f1b47e9a950ae9746d5350d4aa241e8f65b92622c9524cba30d2b46e1a51475b6882a4a839750dae907a6a8428250a65473791b4996ead) (k 8 14 0x13b1313a8bccd2b41d1f49d1b14d4e936368b28911b9ea9a95226534b646d133793b4cd1b9b89bc5d1b41ee629b194348cc1c9eab2a9aba9dc4ed24cd2b46d072328dc4ebe4650d5352f4d69609d5f53d4d6331341eaa555352d2ba975546673d099c4e7a8bd742563692a3f4d1135ba6aada0a842b52599a5686a0e4f50d4d53989851e7aa695b418d8a5cccbb4ac8b9334de6aaaa3b1347d0746e3283272204f23795d2270d5342a934750629c94943481664a72aaba7d5088dc5d1f44d2f0daa6a92aea1a8bb0c1ed99506368994241b3d2a1274e6268fadc8ba8a9cb0ca08f71b11345d6e47d8616e619ed418d9bc26ec38da2e30d5389a3e9ca0d3b05)))) (k 8 18 0x13344d0b041c6d2b49c95c3d0b639164faaca511b4654b47d0b45d0d4d586af052553436369b4ac505124bb0c89a8c8da1eab6384bb0ca34091b8b8436369b4fadc29aa2a3b194dc8fa16ab10b2ee9a1b45d536daaec3e562551d27e6a28ca12349743e2e26e8faaa85aac971868d97689c3e1ab910b44d725b90d5dab42b6264c47b41c21ec342e0e5ba2c9a95a459b47712a8195822c811348d509725bb0cad84ad6e6698a724b90b9fa8c2355abb8b90b2b29ec6c4ce365189389a5623f4915b1d85cfc45cbb42d2b61cab9fe148b8bb2ae7f7743c8594b4953d4dd2b4fc5126e5f1ee3687d348da7e998954fc8b4ac938af1ba5a1e9bcc44ce168fa1e978688da5685898c6d1f26649c2d2a23685a5522ab25c2249585a26a309351956a163afc24d2f6399e5696e5c90d31c9f5d863a6267c4c9751822c9d95c3d56a7))
(br 127
(br 101 (k 7 15 0x34d0f11613aa6a8a9ed054f8da7e20a3cd361e93cac464d343d1f4fa8a9fa4f3513d9194a989412861c487275024fcf535938a19a727a29395167e1129ca6236a0ed326236afd231724ec16362750587c5c2fc7d4f9464f55e5393d174409467d5087945c8b2bca329d3a2822e8faa143d4ac70bf4c9723c9421333d829a64ed2f143315548bcd61e43e7f0d) (br 99 (k 7 12 0x52cf49d4346994646d3622a2eb704a93448d314ac345d5190d4f86d4f50d2455e28c9711b69a569f13e22a369b5e8a6a0e4d17499a1f0d50afc287234cc971424bcfd27518bf4fc974da8a21a3ea649129576a7) (br 103 (k 5 11 0xd344c28e3685a265dcac23f394fda687a568d8a3899771711729e4f0d) (k 8 19 0x972be6693c344b91651c5c44d4625c8f2bc9f28d135688fa27331f51b4daf49b9174de6645e4e43c8b14b4ee7a829314ee8a4ee4e87c5c8ba4e87af42ae9bc8e6688a3e4ee4f0d69826eab9170d5193e88ccd454da5634c45ac63c8ce699473343e2620e9b44c99af483a7a82917178d814657d551199af44c55526e45a56a5a5f4d99c3616bf123224912854549d1b518bd25c4ba2c9323caf27c912745ea1a4593e89ab44ed1b8b93ea16991b4dadc2f48b44d5a4c93e45caea7a2651a9f08d266624be4626499cbd1293c34910499b4992248d49e1aad5f94abb))))
(br 131
(br 103 (k 7 12 0x98a936f0736193292e0445882d04fa4c8a134e4b4b184414e6b78b342c5fb4e9642c5c8ea2e828a3ab34149517a591727cb742cac2649127c50a969642b1c698f6618790fa929fc1f4ff49141415115151d3ccad662fc3395f2b4f85060a4f5a65086d474a14caccb7294898a0a46952651d69a9d8f2720a5752761905205a689889a9cb72958f0f) (br 101 (k 8 19 0x15320a9190aa597f1727c4fcac42b1ca592e4bea6ae92344d534bcbf24ca727a85a9aaea8450a44ae95e53a74a56395d4f85256d4e95b450ada2d753118e31e925993e52c974094152ebb3d8b827ebb0513f3d44c82afc4990ad352e57331175f9a68c94127b1999cfc4652329697a5cd31a73f0a0cf4a52b63269d256627e562fcaf27c2fd054be3a27e7a24ca727cfaa107d50a44284fa5793253a74a563c9c97892aaea5c14a5d34814453195888adc95c8c4ecbd8f0f) (br 97 (k 7 16 0x3b91e4e93649d4e5ca544ad0f46d5e4eaf48d97253c5c0de9d9390511393cac5b1ed4e2b73334d134ac5b5b97a5749f2f53624e9ba8445a5c5cd534de5691a162bc971168595ea126485cbd1f99927a8c15195990550497464d314248adc9b29e8a495314452f50d1329b2b16c4a9ec8b8792726e36c7) (k 8 19 0x918f62bcb92850eb32b49b24c25c4b9bca747d665683dc8d4721c828b39ec5d3f5780c2b357a3f1754d0b95ccc4a90e428bea33252475512e49aa73d44c59a1e66bd0992545d44c6129aa09639190b1ec93142398c3175786125e7e8f93d5b54d97ccd664f899a46b325d4a2848325c27e818ba46d326c4be2f135397ac709d295665ea362ccc72f4ad1671b69adc89a1642d1728436a7a2e9433359839c9499087a58813990b1713624a89d757a25c9eaf6922ce7e10b0b24d4b9594954d0b638ad604ae887a592f3d4162f3369afc2ce968dace2569346ea620b232fcf607d4cd3a449264794ab325d6e9784960a9192eb3142bf2f61629c9d2b4b92f426533495665c899accbf639255ec2c13b4125d6640a3a274978284792eb32f58eb71662857e5391da4aa64f51d5ec8da64fc9c8c8c72ba9395a4eaf5a70f))))
(br 105 (br 135 (k 8 14 0x15ea127486ae4579863d8ab23c7f26637aea8babd7227c24f2b47d5e5593ecf568449579199ebab0cad10d5049d5596b4fc8f95916c753a5420d424790d45d4e8705bd06566391f23d7a8c92b31e6212abe8db5d1194a93ead142bea334d11e4f95ebd9a92b27c50a7e98c5c368bac70da1eababd9293531c2f8f6055194faf45ea36aa14e618bb4fe4a93a565366698c8c5769a46e633b1232de624cd3f9ac5e1abf14e234a726433d4ec30da67abcab4a8894e84eb1c91c5d0d658458b24092a57c3453c5d73051234e97a1723695a4ea549199e369965b97ec71224a98e5f93abd9a85396e5fb1e0a19e98a7f354161b13) (br 137 (k 8 18 0x2fd8f2359cbd4d5312ba489324693a15acf9a95d51d439ec5caeac6b0acaaca8e88949aacdc26a9ba0b174ad5531d9f4f26b1f0bf0ad4f59e5b93d2ed4eb39a8a716e5face56274afa9ea1cf4a799e5fc162e2be2bcf5554dd43445315261a2fd7a19e8f91e91b0c4ca828baccb72f423d4f95a4655a9ccb2fd8f2720aaaa9e9ba3e232adcf5054364f57050e7a9ab3cbf8baaaa79559ba3e06f21d4ead8f74f5fc8f092508eabf47caaa6acf93d2c82a1aa4a329ea86888a0d7463af44ecb74eada5e91b5509991acaa39475962ea7cf49e9224c91a2dd3b059ccfc85a6e2fe4e166b78f8142369777759a62bf5bd1f16e4590a1d4a32dcdeb79773f8b82657f174384e95693acc22e16adafd1f53c576168b96f3f6390d12a63cfc4acc40b665977172acb737a7e8facd4f33166415116397a33e3a4ce1b1b) (k 8 19 0x12a5ea2e4355d31cbd9ba572553d4715192a8eaaa23315251d05cc968ea7c1459aba95a2e2f5239292bac85997ec733d494ad4f0fa4693b1782ce45f99e638b3aa72559a2e9cd2c32c5fa96baa0b398b93155d254e656272a116665a751d5358f452d68895d415179ccfc43553265475f8bd9f9962fd251f5668f81bd7eb35dca4a0aa2a733f17f318b8b30a3a7a6f17678a9a73251971730d8f1b05561aa4aa69f89759cdc9fd3d4712586a925ec9d7e65893a7ebf9585790eb317ea3cc49bcfc98a7e9ba5e2e27e1332b57acc4c96622c935097abf1424eb2d8f33))) (br 103 (k 8 19 0xaea0b1726f2b1424bb1c051d464a8eabab5cdd2f4c61aa4a56414a58b857a858f2722e8e95d11a9953d179ccfc8293726e45afc97c161aa994f9f850a65256385cc14a58bc6c574978f215a53aacc34ad345091a4887d5352b059585b4b9244a536a7d5d174ad44c618da49a262e95a959a8b6aba56c94ae95b358b889a16a10c353a3652a165d9f44d1b58e48caecec4ad865392b4a95a4c93f51d3b4dd31aed344c57e4ad1b4aa2e43a0b51277550bb2bcad285324ad1315acb538b9285862ee2f350ab91ab65d8bf50d05658bb95a372586c3d3d) (k 6 13 0x1464965e8989cc9d4546c97ccc852ba99a760ac74644c52593a7e4be661279994c6f11d4e502b8a92ae93f46e1a4147936a658ebf15a11e4bacd6924f5b8291d496331705dcbcbf4158f0f))))))))
(br 130
(br 82
(br 113
(k 5 11 0xda1947d4eb1a48d259eada96b1c8d27a4688d8d93d9ca5acb1234967a46a5abb)
(br 70
(k 7 13 0x4e5b64f9528b889b0a224ad3311f6da4edf29d56cb35c1dc40a0c651f489272b690aa129e2e1dc9ec5d5233ca342e5629adf1748529ca36daec13a22d0f17658cb4f936539565da7e1963d90a8b1f53329db613e4f5024ac5daeb9)
(br 78
(k 8 17 0x107548f24b89f2a48920d55111549396d9944d578df1be53aa6db55b2c11e9922c7d26a3e912791beab65acc408624e4a23c837c7b42d022050a36aac5128a8ca5a9aa7a3eb0a188da791364291ea92087737c8b144658d6a71f424c2165862289228f0f228a6cb8b5cca081839beb30ee59936ab194512449ac704f511328faa929cab659361f58e31c9f6bb2432ca79a859cd5ae22e5391e51cd5b683a1636d52b9)
(br 150
(br 107 (k 7 14 0x31c6f87d7045853985c949ead2a6b32df53d8e6d0a9b2a5d638479322cd136fa9ec736e142a74129c89b7d8e0fac736dc48d956283131326fa830b48d8f4914189a773f05865f1348d8f3518e9aa7e9f) (k 8 17 0xcb06596631d731f23eb5a9ecf4de36142b723c9b2644ccb93d9c1a093ecb87b6ca9a8a2dd534d4af5492b4d4a74f853d161f532cb1969b19650532a119688a9d8e1163e94ecb264a36d86596e639474167bfc1b6cb878959b6cb578a311f2847950532379414e64a5355f55d134952f99b2d8e2572528d9f0b152639b618ecb53d3d27aa7997131765b9dc9f508194774f4a9639926db2cb73e865b6c54d4d3527d0613d49c9728d56cb196af4791211350a3ec74d44b86527d8ea918e9f9b6ab2dd3625e67c4c2a6c72de26c4a823d8a131dfe92b6c9f538cb2a69793e5268231cb73dc6ca3a769b98e99a5e9fc95110a0d4e369da7e9ac9c3c906379b69d96e4ee821bccf9791b23cb73dc4d66df))
(br 158 (br 162 (k 6 11 0xff41c195965c9072685a12a54e05555672a14ce4a492b5c549cad8495a2e6d92f4ae92236c74acdb4a8b325552991534bd2b466922ccb954ae25d) (br 198 (k 7 12 0x2562a7179194348d2b92ce4246d78b9be8393989c9c40ae22e8b32e52a0df639b6b31666495ecf0df59a267f906bb26c5993e8bb5c45cdb2cd2bd6941c2ae2cb3686b8411e566192952c973ad2048b9be88dc47b1b) (k 8 16 0x12f8ba566da044e53397939c493ea0d24a924f350a99ca222d1ae658c0c6d2726aa8a4fa5302704a9d2ce40a672a6ac369bb8a936d2b5c46fd2495a93a5c489fa929a9378bb7c63a6a95bfc93a7f079793324aa8ce6a62931b45d4b49d611a5195524aa6b51a08f41525c97636606661749993a72536d244d2b36c35cdf1b236df30a9ac9c6597333284790b74a550c72ecff07a49576d712f6fa9e25e99175118b8d71ee4b81312ac941c2ae245c928b5b519703bd16631dae1beb344cff35c9b5d92f65ec6360f66fa5ea0a656120f259381bca159c1d1336cff3242be0e6fb2e661b66ba644ca836144488b7c4cc9f4a1beab1b64aabc55a26d712f639064bdae4bdbe4f9b6b31136f9064da864bd662a697c5dae6daec32c972a4aba993e97b3e7212b36cab2a59659ce42ccd78da474d1666b8c94a976d26d))) (br 62 (k 8 19 0x65966a95c46b6ea2c2acdd732428d706bd4c7733e3699acdc13691b2e54154c94bad248dc6499a5711031cb30b692b8953750dab0ec5a52a69fd463646d0f42e56888999b53f13f36953812164a5d63227e2554241c6d3344459a7f2346442d972b9cd345d6828c9595064a6953912b379931b1e44e69254a169b9d05d8bb6596e142255987b491964c87b599b45ca54675961bd66a99c81ef335953446d5339133585194e50254dd459ac2a6a72549b64b7d) (br 147 (k 0 0 0x0) (br 54 (k 8 16 0x11342ca693f5a4b4db447e7e9bdd68250632276b335d75565510cb26cb0aceea54d04a9a7ec0d364b1b28626517358c932cdf2563baecaf508af41825d56cb31d1e4a943284cf196bb4d89ba929a95ec745daf0f1be7f86fb1d565792541d0b36d666482a6508cb755a6836d1351929a95c94a9cd5973311b43d1948c6fa9e20a070a4ace48ba229292524a9a925a6b2c44d0b63a2ed787859942586e341067acd3f4aca0b1c9592d35118d883a1e88a6a91e14959ce34a694d9aa32132a7a1e9ae1495466737d) (k 8 14 0x9cdd4514f2514546da852cdc413959ed57dba8dad05696053942d24639be37cff6d9673510a1a96644972a90df36d666b8b328ca920caa6486d9af254cd729526a254b99c99212b255c5414d6a2b488cb6d2b0619ca83491bf35d28a0a725ca549f98548e7288a0418503ad282a7dc42e61e9ccd71a5242dd42379ae81584a0ae50a1666b9729518da0a9e41d913fe6688dc535a293418489216da4e69221f6d9a8b932552524a91a8a2a9254b1ac92e52a4ce4a222855146b90f6f9ff3525499a83715249a2d292548c096459aa5494d6da2a64a14ec7166c92e52a5c5350c7839b6679beb32929a92ad72e49a3d)))))))))
(br 78
(br 113
(k 6 13 0x46c8f11b8b9125391eb72bcab4b48b91696b5c41e669aa5e85a1a4e4b70af9cc1e468ea9a26cb352caf2a63696b1c45d0b9ca8647a9a48d1d83a5a12d7f31d3752e36c3)
(br 89
(br 111 (k 8 15 0x49cdb4742ae4f1f1b64ba5f1306d9ed064cc73504f24bc5c28455936831b26e9783d922a0c6d199392715e3e4cd2f515394b91b1424bd4cdb8393b50d335151b4e43c9124a8a29cd04a125e2ec32761e5968fa5a9fa0e30d534bc41d873918649cb53f89849d4137b0c818db5c379421567b245418d9131e52746d1f11f99933a2a72939418d9bc9761adc03f2dd3693aad194be662329ecce2e0974dc7d8645cc383845936c3204a9a3a930974d916b7296b591665c5e262ac932dcbb92f3785326d19558c32ad17419ec204a617a321b481474713c8522ad2a3e8a24189350a44c2a7a4ad0636c7) (br 109 (k 6 15 0x46c9713234ca3a191e4b96e6199607b28c996998665942af16e6f4fc8f8dc5c998cb30cb78dc7c91861a3d1f1fc9f8d8a09331b25e7f07) (br 107 (k 7 13 0x30d2f246a1a771713e9c8af5ae869795383c9c31c86c9e5f1347c246994be725052f43497ce5970b25e54d4356d0b47ca9c1e4f450265a65bce52f8ba3e83cfc54d862dcc38b8c34889f9323793e5bc5da64fc95526831b0c3224d34c94130d9623ebbb2d2f2dca096f1b28e272d) (k 8 17 0x12e50956c722e9f12325d32af099578fe4b9334f9264acaf27c9393a3608b4ca366f06f22c974cc2c2b8de12339475413aa8a9fa37170811c49522cde419ec48e722664e99a4d8e49c8b83da367d12cde3c92ec75b8c70a963adc29a7d730713312e4bcaf23ca79c8af57c8fae91722e8fabb33a888fccd6b42e8ac713344c8fcad0b63c9c47d8f1b83b0c2dd1f197171eeee57d1f4ed17a0a3a23657a642be72a315ecb1fc8f25c9f13265a371747e1654d1d1279fa3e3f8995791f0b0deafa3e3fa7e8dc5c8b91742d5e3f91e7b18546d49a093349cf68eade0ed3))))
(br 101
(br 131 (k 7 14 0x11711f8bccc45d2c99a7c2dcaf29e46978b742c9327e66c70a19ca3f2b050a3f1799a574536c27cc799b7c31d5e2056e5c83e912224d650a3e6344d531b292ae91f6d87d47e564bd2b88c3c132c2adca32bca70c58e36827d4e51b1cc92bd02264a713e7d6157b13f530fa8fcad5327) (br 145 (k 7 15 0x2dcb92ac7f2bcf645eee46c3c4be6a0fa50b1c5796f171328b8faa99c89953c8b152a79690d4d4a91f41c49931d7f4e67a8ca6b1793a36ff0991163e9a48d12ec38790f8994e43e2e8fb6c8b917408da21e89a36ab0a71fd1f3d956af2e58ed707d639af0b) (k 8 16 0x8f93a3a979be87a668fc5c1f5fe89a172b26687b6c4cd72509924cd56618db3fd6e08f5c9925bc5c7fa172b4d4db44899ae4c9284b730c5baac95a6a6da248620499b6cc931cdf30ca32886bae4c728cab30cb72fd6c4352b2a489559422ad8e579b4859a66b9b695a724d56131d0d15d2154bb0a1b2b2772f18e4318e95a1a5121a6397e1e4ac8fa232d515397f8a98d90b21a2858edf0d6479129922c7d30c86a7aa936d346393e18f1f44dbe8b83d90e55c4da645cc72c30d8591743d0b6d91744d1f49c4dc3f7a216c722c9f4d496a168eb6c4d51d328fb1710b4dac30dd790b35c31e172f49c6da1b0f0d6a1942478fa86c5f4237cd335d0b45d3922685c9c6da2f0fc98a3c2d0f45c8cce527c28df43cdb2dd17ad93925a97c3e9a97)))
(br 92 (k 8 14 0x2dd2b254c707b5bc3c1530f5b91b1f0952b30d87c6c87a371728c6392e5790e4693e27c6151d69aa56e23ca7142254fa8f84ba551ec718e8dc5d870704988ac78395e11e95114a9435870b14625e2618e8fc1ca323c63a6a8ba1ac48aebbadc8d69bfc2288baea6a25a4ba2e1a515392150d4d52a27f1b4bc971174aabb0720e936393ed7096c4426c8f87a174d22f4322e11f0f45d6f392565ba3ea1a7e8ba471b28cf616e8d9359c8e67b2888528c8b9ff1b21a88a370f449232729e89ccf5522548fc2c6c9594d8fa464ad239cc3e0edb) (br 107 (k 7 17 0x20d4d63a164f9a6a1863a648b506365181ec9f418e71b17c8925d3f50d3b4d5beab045c6cc76f93e9a9325352341d4628c9f53b0c4f90b63abc4753b69a4689926618d31a6778693d34d3b45d354fd4d41d1634d3eb7) (br 105 (k 5 11 0xb728c5f53427d6e579924c90f8b9b651a24970c92648f638a9619b6504c34756f07) (br 97 (br 111 (k 5 7 0x11705d5495e971526d916891532363e31e368cd3446d1747d275495f07) (k 6 19 0x7b4ac2273995a1e0ac9269557e7a8ea8b2b93927ad8b68d9524b916a11463695253a6c46d6e2de0e519074b54edb097b1c8711eaf2a60f0b)) (k 7 13 0x11ec7040c1c5f2647b51a1e12e91a9a51a0ec76da9c1117fb1d4e85aac081838bea323d8e53abc29a4ba4d8e4590b36c41b1d5651831e267f91283b6ca318eab5395edf0fa8d88dc1d464995626ca32aca76f891a5db6b7))))))))
(br 70
(br 92
(k 8 16 0xd73fc45cc367837aa561205123fc5357e49d17679fea935c6d9a6679aeaf2ac9b3d83db6d23116cf35c43906d323c932ac9b42c6c09b3d90b0f47cadc5db648c978987b56c5f0f6bf21445c8f69a5dfe27daf111164b936116a3a468bb4d4e57869aa57e19d1723d864f8d37f9ae08f5494e4da56d335e7e4fcd319e459175f9864fc6c30e569ba3e919239cc3db7070428e6a16d8db23d5e558db22c7d30d3325a8ea6693d747f91f5354854c1d5d4e5272ed3e4b887a8a93d74c34ce1a08a47aa49708556d23c7a849f03ece6baacada88a1aa0a3b7942c4fa1e2ecb)
(br 84
(br 113 (k 2 3 0x11721507) (br 101 (k 7 13 0xa69ec5f95661b3c86aab2325d070ff36d0b9189cd152e514813fd1b2be0e31a969242ca159e652aa86a22111869569a45d2323b0733cca290ff23d7e5598612e91a0e996c496c4425e5b39214ca3512722f390aad897485678ff42e4637c6f99c99a474729e9a46cff2be0ea11862a9274cd1b4752d0d71223789d893d5552d4ae2228b2b10349a6a248d83fcba88a254d1fecf1fe3b9a685c8d767d) (k 8 16 0xf621a83924652adbe5194ec334c8f08f8d8cf51812789b3e7a3be25392149ed341de267b15d4352dc486a19e9a896f8ff21c774ac103116fa254d43d2330cd353aec14669d35692228d946892372325dfe272d32ae1e5361623c69a4eff8391b4358645cc305752672aba9aa323d2f14e61a2f076788fa1d170ca8509fd9d1f554f7111178da3c4ba46a6a369908f2648547e364b91b4de1f076d89f8963791b6d9027b065214f7691132ae7e6d0c38d92a979478590d878bf4d08db6f125a52d236559473f8890f46ca3a6a244751f6da665191b61c1c61a5dbebf)))
(br 74 (k 6 12 0x10d6fa2caf1be6da8cd715ea738cab0aa2ad0d518553995e2bc8f36b0c24683abc8b28d7e1554222dfe28ca12aca72bdae699c699) (br 72 (k 7 18 0x36c6dc1d2f28d42bf13f43449d346dc1ca3509364b93edf05dcfd2341ca35093ed717e4b9ae83b8c71a9c222db5f942858bf1ec9727dbe6b9c6ab17e37ca341d426b9c6af0655f94e71956d31be578af8b93ecf14e28c3b194ab43542c3) (br 97 (k 6 11 0x1ae15e51916df50c34a71329f0ba53a4641d1f1be6594683a4d2350c5c25d23579365197610f4d2253743d1748d075094edb) (br 95 (k 7 15 0x11b23d5e2255653b6c46cd75794655a2c28e0e28c454492e36a7c35cff9191ba68458eedf9fc3443e0e9f99e85833d234291e4cc6ccb1534ce3e87a264de36df139266364dd1f6fa1f076d8cf2a29fa4e2046d9c90733f4aa2cf41ce3693c74a2a6f5d8b8ff0cf8db6c979568d90a4c9454fd1b43d0b4be9adf86899a2c6319ebb24c734fa8426636e3) (br 93 (br 113 (k 0 0 0x0) (k 7 19 0x27c8b08dc5d0d27dfe8591b42ca71a5575514b7124293246e9b0d057a3e6d9f8154ee4fe24994489e954af2159f176fa8448e724288b4cb5c086a327f8d73747c7b6fd346fce447dbe5d29c44d1947dbe43d398b94e8f19e9ca15232468b94e9928d42db)) (k 6 12 0xa32168db7d0704bc34db4c9c610e91b6c91c5d0d15d5150da68db91a0e9923696b8d5e1be4cabce353b2c71916d3))))))))
(br 150
(k 0 0 0x0)
(br 62
(br 66 (k 8 18 0xa17191e1c69953b1c9512e7196ed30a16390d71aa41b66f1364fa847b548a336c6d91e459a6a95b9aecf14e6d93e8683caddc636871add424494614e9923c9f29aaea3a869c6b754b2c3b8db3d8c727e8db6d6e1b6198e6490e6791b6514f84b8da4db1c9f14edb4c88691b36a8459488a714c8923c539326520c9b07b6786dcac772256e36c154fa8552bb226858cb839fe043913696668288a1a6064aa924c51a5450552cc92a86a86362845770257682a92551115250c361e31ca92550d4451920e85c764e1a4450a11659e5baa4959cae44ca4a495525b8226a98d91e5bc75966b92ac9) (k 8 15 0x1cca30a79cb32605992ab1c59b32a10aa0aa991d4872858ea906f0ae868f5664b8a32a542cf14e718de9e5661bc9729ce354999434e350b0c599866f9522a2b4a9a86a9c92b3a86accaac90c735c9751859946508e4450a92e86b690b2ef64aa0e643090222ce4aab914e509c638d5213d9288f9caa4699869907b66636df0c36fa166d9c627d1f69ccc4353327598265663d2a59230250903254e4a6a1a450f573a51634fc7f28c831be7963891508699be6dacca15486facc4e4df59942a96785952c3c93234d52c715d6121eb1899a8cdd0d23d861a6889b66fa9ca11a15a50d45d434664e88acd920d330e72a58c393a670720e7b4446193e6b9fe6da8d735d06fb3cc316c9734c42d8e4f9ae6d87369a644ca841b66ba667a88a1aaea9ac9599c66d))
(br 58
(k 8 17 0x2a4508f6a0ae4508a35c934e316e51867946db17ecb19ec7508a134d12488bf20c4da84352255256575069a6c8f24ca9879ae19f1b4ce17255157271c34509522857227ea1112a90a1879fe85a36b986db45b9365191222e4ca8292c6d33509221166fafc8326c891258da66a15490724b1b1b685a4644ccd7271c74868732da869326f99e9b5081153641996a138c89549926d135524e34c97218471a64711c664d8511a2887a172551549039916995984c9beb35481bd7e648c46faa4999be87985a8b0d4215d4130c7b4448f5c976bad2888ab2deaa2b0c95b5525352c286a321ae69a648f9282fd4254c9561525198385f9869911ea19c8b388d74da95)
(br 54
(br 74 (br 113 (k 2 2 0x2fcd3) (br 89 (k 7 11 0x12b4ed86bec1ca3a8297c2ca484c9a70709949552db132d79e867b6cc734cd742e9b1b17dae9861ed42284d742cdb4c8d736e9b3904c911cca4a24cc32bd1fbe91fa6b1e0e6dccc4c9262a48b559274e4245419ea9b1b618996b850941435994cc6d0747c61a5f13638ab10d8d9b689a859edf) (br 107 (k 5 9 0x6f91644d8e69986ab10d1beaecf53555b2455a1661a84499a64f99eaf) (k 7 19 0x6391e859be31d9eab30c839be19d9eaf08f2664a6fa0e2c9070f655b7c9950830cb211e9fc6d3347d234d76a30c5aa927cc91869a892b6c49b7cff33c5a13f8da3291ce551daa869a24a4ca8429e9ba931b9ca323fe6b4dbe88f20cc32bcab27c535524f96424c7b27c996d91b49ccf619562ac9949dfea19e850b6c993fd2f14d8da4e9fb7e1abf0998686fd34852663e9b)))) (k 8 19 0xd6ab0d22fa2436c869ae69a7d7f1957e9b1fe13320c7363aadbe48c8b087c953937c5946c91a98eebf6d8558fec745dae4948b0c691a26bf37d9ea10d32fc6b19489558c710c8b50b2ce31562257f194d338d114d8770d63b9964b22ed729a44a4654c77459cc31afe3fd3e678ee9b38d422fce314d474e343636a148aec2657e3b89924cca24c911950622e6fafc5f9bd1e27c219a65daac934482057edf0dc45040afdbe21abf4c99459225361564fb7d072a625b6c258be4db3c4363621b2c081a6c941d1956d4363633b1d4271aa44c9522daaecd51d5089f45daec9))
(br 50
(k 8 17 0x2aa2cafc57b5cb938c284a99287ab0846f1aa8c8c5fcfc8938d3211271a668a516230d1c6155454e5422250734cc333d5e5c934a29453249935ce3284ab9e8992a47a5c9745c922226bf2822668b1b13f839bf271a19f91291ccd520a96fa4f6910725ef345465251421433f54a2f51408655a954dd449dbe99a83b12eaaaacaa2ae6e202ee5565549364893250c6e9248d171431b7182f99ebf24c8323c9b29ce306dc3d2746e46ad8d742cff9f91b35dc6991c654a2425ce34ca4467a4e37d0b36d599284bb2cc74c8a9a5eb8b3335545654776271a8491ab6548db509c695868a915240ae2264a1a4c6c1be8954ccc9f91227f2550829dbe6bcfc894cc36da85)
(br 66
(br 134 (k 8 17 0xbf2acb713f25d7e6b13e5b9dc2acbb3d92ecb0a332cf69b38ca71be37ca346db643d2737ca76789729d9627ccf638ff1465db7c3ca8a8db6d6e1ecc71be4db3d562ecab31dc6a12166f9b6538d75d82fca72ae4a51a36db0de5195653b3c6d9be7f93eb7509c669a245f9565b9c61be8db6cc738d4269a442acee67a564fd2311637b3d7e48d06478cf1ed3637c83538cf0f626d9edf055d8bfd422a29aaba92afc9b1565b9fea1449c6a9087b3cc73fcdf5f86f9febf25c55b3d426b844d7edf156adb6c46d1342d7e4f94ed74c9c6952267f91348c97a4b0b222ff999452666bd345d6b26bc96361b6659ed1b5dc13f3de069a607132514e92aef592ee92d5492d4c92cbc60469d664ac69775c6aea189733d9634aa624a8ba67816357997cd61eb9) (br 142 (k 7 17 0x17c8949552bf264d714f149cec5c45964815099d5c9224c8a12e54137c6a266da37d2f2829d9326fa5f6d548b911250972a9050cfea28192c6c17e4f98e65c6d176d8db32d178589927e44aa4a76fccc5c8c7ae883d753eb890737d022056950571ce8545d9839132554832d8f0737eab272468b8a149636e3) (br 182 (k 7 14 0x495415253546545112a194e287073fd7244d0b50ccc14150e45793268ac08a0cfc83ccd2f0998d99e83b032b13fb4c3cc0c9511548393245c68ab4a049a099a5ea9bad044d6069206bd4c9787a969fe04ff5166b4d) (k 8 19 0x2726798d44aa5711733538c27f896a57916353e1f8d5493f21f35c09c72509733da12254236d72648b92854d225520a16d99669c3cd721edf18ea98d2bbc1c559525f9af0b929c75d15610b264abb3888b6d0b34e3e47afd5203fcf6318de4c9034d1ddb6bf15331db651aa43d9b663aad422ba92afc22d7e55a859e156509466f1b73323643e7e99c945f94255946495a75d5c8508a1264ab28e9abf35d9271a543d9be838a1264ab8589544ad216ea1289c61465d9ed0718ed70592edb65fcbb4f84fc1c5f33d8e33c7b558db27d6ea10b2a490f9aa24558774f8df4954291125aea32b8a921130f4ce6ac90d32aca35f854db65599e51afd4210655946bf285929509da4637b6cc7a7ae29aaba4e55d4d6660a36da54c6b4a9c9655da0ae485b8e9a4d))))
(br 134
(k 7 13 0x8fa6ac6abb1349489aae928cf8585f9871342dbe7f9a72711744d0b142284aa57b0c3cb25be36cdf7f9a733181a6912ccad226427a554cd442a6a2c0d34c0aa325de89944450d44699326b9bf4d2c325d28d734c508375fb7c4496667b6e8a2e4712846fa166da644cd44a8c971b1b01e9ee361566197e57b5cff4c84bafcd729dbf0f236e3)
(br 158 (br 30 (k 6 14 0x1aeb3897c1d1337d66c710655b0c2bdae2bd66bf14e5f89fc1d1724a61c6d3359b2434abe85a69ace36a2834cf63fa2643acd8e2cd1334d567f8d33fd4ea9186e30db59a866b897a04ab30d46b9) (br 22 (k 6 11 0x3797f1b49d393029c902a12e441d2593a722e2a12e63671e344d0db37cff998839747137d25938c49425cb1ab4976735d088d74e32e88b45) (br 14 (k 7 15 0x409738559561172c2e0435cdf3ff034d224a693254d45690ba9285195672389274c8b9284838be36d6644a64718d879584beac2556fe34146b92aef444a72b489caa697a228ca4eab94edf0b961911466a697c1cff2e9c7450c7839b67f830942549727f9767241d25939bf5d) (k 8 16 0xbb8104d9ce145849bb11256c5a98d8b999899c6d1948e734d224e30ba31cdb599ae285866795271d44175615357271da45356938e721a6b31ae5991ebf0c239a7228cab2eae431d133fc9e399be0ca84b49bec98d8b9174ff1329c8e292e14a0da48993e344099254873184a949d6355d690aa92ce53f4cd72daef436d664088ddf5396b97d2054253539445355ce94099599763646dae37d3f9399e69a5646c9c93f56d4388ccd192732b6d844a4e994444ee369f8d399a5688a3293a5e5d838af33c69975fe71d142645d4ad3b4fe0e8b9fe92883a7f2b44483c6483c8d2735c5cac3131525cbfe7205d63c1c8bb6cff99945585bf5d)))) (br 46 (br 190 (k 6 14 0x139149c0aa25253546673bd26b8d26e9ca6a8cd145997263a6641d0b3fc7fccec611e4cce54d173194d5a616b91a67394d6a2a593953511a2883a167fd8c92a0ed35464e11ea9264d729cb987d74e3) (br 198 (k 6 11 0x6b9b67f9233fd3339272a8927a2a2e8ca4707342859132514183c3c93a4a9ab7c85a5e7f885cacff48e72284a93245056192a7297ae61e7192b28464932b314255946b938e374d) (k 8 14 0x9fb7d0799c7d39047a7ea9c89c6c0c6c2a722d0c451924a515814c9694e58111bc8af2c0d155271892a8d723d15641c8f638a31cc8b59861a9cab156d724eb3648c934cc3059b382d47afc4d525938df99a72b31799ca9a93a2345548ab13345a8ac31566385190c8b61a446fb32a2aa5421b6a198634d3f4cd6650c1c6b9b67fa8c4b956519861e86f114cf115cd742857e43cc3539335995221f254d5722f22d20585133eaae67227288aa6d211b54b026fe45a144519a295499a4aa4a6a15259972559c8b9b48a9a571b47d114d4e3a28df55d4543cb3a4a28f0b3fe4e44dbea5911a28ff99a1f632726fa96a2a668b27247a9a879174cd2353545839334e58192b4ebb9d))) (k 6 12 0x1464fafc41d7eaf30c83aba9c9b66facc33d5e5995d37c39954815f86fc6d0f61a84559425f966c908da734569455574f61ee2253cc35751e2bb335046122cc351ae4e3)))))))))))))
(br 134
(br 94
(k 8 16 0x9569a4664c6d2507b8d91f4b4bc9ea6a97ccc4b55530e2245cc7a1a361351d65b112153313f2cd3199adc99c6daf130b746c91a5b255f8b743a2612f919a647c944a91742a4b1b11b9797e89addaf0f11730d7e47a3e599274b5339292547e9a18645a7ebf31d1f8883d90b1b4442a64b2d1695548d42ccdaf0b12d9798e8f898cce2625485247358b84495ebf4c52317e5bace36089ccd1756cbc8ba6621535a6adc193755687a64555429555ca5b25262a68f691c6e1edb16e8789791e87a9d8e598919931146dae6991146ca361c0ca7943b2aaa9a84bd5535539115d448ca1cc551ba9d4a6ac2a4a628522248efa96cd434d135ba8755998ad50d1717ea6a5eb78792f29e4eff156469a65fa9a2d232afc4964ed3236364bcab555252365ae3)
(br 70
(br 74 (k 8 17 0x535319bc6c98b24ada9a4bd2c8db4c649729b9a7032d2a6aa298c3ca490b37cff44481cbe9a9895464a22445726d1be88d74569465494e6b95e61972508ff5586fa7e4bafcb91124bb0c37e4ecf9b91b45d2735c5f9be6bbfd03a59c629aad22e999c71b69d14b28a1a372321e718b9decbc97ec69a0bf97d36b20a337e674d0bfa6cbf4a15b239ea625973250cdfae8b4b2456c5cff38c535738da867f9c6d3a2e546492f5f923a697228a7fc9d03889c755) (br 66 (k 7 13 0x15d207596b57138c4c9c71b0a96990b3fcdb37d7f1127e9ba62a7a3e6f94f37d5138e3681d34a6c7457d4b8b93227ebf4ddbe2646dd7c5c9b665d2c8b8c2d38da0612f49d5b69574978f34d15b312baa92661f651c65c89749d3133d3f5f893b3e6e42cdb3fce340c33e2e35cdb999c71b69d144c942699522a59e2ae23ca32669a6fa846faa57e4bc37e674d515115c9c755) (br 170 (k 8 17 0x44b247f9b681a647fa071138c9186fafc894c92f2fc67b7c3d99e2cb2ec215342d1f6f9fe6ba0669cfd5b2072388861977031966f9330fa69c6550af284bf2a4e34c8859b67fafce334c32cd7579864f93a32d532db086babc9933c32d5ec9285593889d196a940e22247115c9d44e8cbb0896a8545274e24b54524667dac217913fd3d96a8b2f27b5706b21cdb6593650d0ce34c8c918526cbfc8a7a9928a4e9c4264252765a9ea8e7fd85be15444dbea9274c940e2265) (br 58 (k 8 18 0xdab4abad6d24699429ba923cc74aecc42fd4f17e8b568df53d5e489425c9860a8b3cbf4fd5ab0a22df226c4d746b99e2fca357a64c3c8897a64509c75a3ccb46da3681896ab59e2b5a66b836c6b6fad72d28c98d2ca134d96146cb548b49970b33c88942d335c4c666db1a66dc6c6d8db4bb7d7e26467d858636cdf4b5031a696c457271d1421e85ab58912f56bfe5aaca928eac246cdf2d22b4491c62ec915a38b4c1fe8dab6d24c8df2b471b89c72da2e5437d471beb0aa2ff27ea3c465aac896c6d1198a3a5e4818cf25dbead674712d25c65b61103568cb40cd3549731138e8b85) (br 50 (k 7 13 0x9ecfccf1695844a0cf2263681da67aa89514449998e94263b1324e2b0932889b4b08d332c7d888db2d70b43d321c49950867dac67d3c6792e5fb7d5b2d0bf36e36aba862167fcb4c952d964c53f5e65e32ccf34cdb1b66599f1b0bb1fca96792edf40d5a274ad204e219e44d7c972ac65b4d4b171596168fa767fcb6c236d1b37c55b5d0317ed30df1ed524e93653b0c4b67e40d2ecb889c745) (br 26 (k 6 14 0x56c2d4b534df15a6fcdcb2ae2675732d2742a59e3d93b449912cb241bebfaf8cb698ad96e5437d5a30ccf29cff37e9ab0de436e5aa5a6e649129902655e7953956189222253a5c8891749156914e3) (br 18 (k 7 15 0xc914665b2aa11fe6599e4c498a2f1b33d2d6d92d52dbe34e06ad14b548421892244af24b49b611924e8bf324d340ccb5689a5cc44388bf324cb33cd3112188a21933330922184911465adb177035689a2b47115a38abc9150865d34c94453a2245126f115c914e3) (k 8 19 0x6fa36619b681d7c40e9aada6250d2c2c9ae36cff112df5f94d2b40a5129899e9950cdc0f69dac2c34cd178d853a2ead3262245ca7658cbbcb4c9fa62ccaa2b48c88bb615a742b28b0b3d31b8971674c2525690ffb48924ce772b2d38c9883263696a255b4fc976f91b4b53b6792f939a646dae1b6994446d99ead2be30e5a69b2c2febe5592f36cbf96a96df8586dd7cd734c4c6369fcdc4492f4b8b8db2ecd733c938ad2ed2788afc88a86d319ecb7f85db246fcdcd3819c6450df18430c456114d6da65129894d5859e4dcbf34c65c45611c4659425f9b699229c615))))))))
(br 86
(br 113
(k 4 6 0x142bb24eab2cd4b095247258da5abf)
(br 127
(br 74 (k 4 7 0x1136f90f6db24d329abf2cab9) (br 66 (k 6 13 0x4fd45274594756854d5261ea29455264e29a3aafc5169abb99a6a5122e6fa8a938b74d66653535d894d3ea84446caacb0aa2830e966a65) (br 154 (k 5 7 0x49d454cc87a8a938bf99a84898ea1554d48e6637e4f7d19e9fa464fccf88a932d) (br 162 (k 6 11 0x974ddb6559be45da65b9375dccc6597669c9c1a4976d9765b89755cabcc57e1bda637d961b654b7ca753d9f2d) (k 7 19 0x2ac50e630f0b732dbf2d21669c9c1476fb3c8bb2a4619695b7c6f22c69d3ca1a5e6584d9169fb24b72e4cb6fdd6d20b9a19970b43c5fccd3f0b88a645ad74353e5a43d2f9fa4f650db96a4e28ea7cb533ba92f87a465fe56624bd2333c65cfca1a97710df67d96c25c45ad6153e5b65c28bac3d27ac82fe9f2d45d598895d25e5c65a9fa6775a49d54d)))))
(br 111 (br 135 (k 7 13 0x50d4b2ea12f65328cf4ad24a4a97a5293950bf289424ad34aba932d17664a5b25096b6d7e5c99650d4919c4fd44a8cb59e4bc9f194bab257d988a1193755457da6cd4cb93332e6a4d6d647d1c959964797717) (br 150 (k 6 12 0x1b6a5a5e4ff0626d25ab8cb2ecca0cb3111e97225835f8bf95c2c1772fa2a4b1f13f52eca27ea799db09d65e297651932fa9b0b1314b0a74b97f6189a56938b333d2727e9244ea335) (k 8 19 0xcb1d1971b47d0b2ccbb23689a1649d1f46d0b5086d25cca29b334f53549efa27b1b4cd2b49c97c4c97c7ed2bf09a9b67e67a9a29d2b5766229d2e26a92cfd31534ab94e97a59351b4cf25d31dc893c4c8bc6c89c0c81a2695a168ba668da4f4bd793125ccf5374a49d0345d131272f8da44a2eada9a4bd2f3644d174953d4754dc890b45d1f27e89913a5c6c25e970314727c392740efa19f6b20693a2f3f44c44c894ae7e98a9a4bd2ee613d4a8455e46508a30dc5595968b2f1d54d0971968b1db4b2419335898bf3249f2fa3292564c745d9725f9932f8d88fd15892149f25553535474966617f1b4d64e324b72ce0737))) (br 109 (k 8 16 0x6514954531ba9d4854d5251762ec851949bda57e2fd062664ccdd564953b42d374cd1f10a5dc5da61d5256498122e92aee471b22e8f92553d6947d2f45e374b14332d2f8b8c956e3e17e42cdc4cc999baac5a5311957e55d2c92ad29994b8bb4c8ba3e67b02c98dd14978cf85a468fa6a47c69ad699cd6272d04a9ec6931aa649576898994b54d2a696c9496a2733979474dd3352499cbe2e2a2a9a5aa6d96761549512f91a626799448e5e92a9acc94fc0b2497aca4f925a984bc951767a852d9ac3c1725dc8d4e4793734d6e34d9e4ed234be1f03) (k 8 14 0x2fd1313f5fa3f2d48c55d6b46e6e64a7e55d279185f94697c955d968cb14eab156bb1749daa691a3626576bf04c8debb29e468725453abb1387b3c29ecf45c855186f45c8b25a5090a9f24e91a3688a9acf5f865266c95352a47c45cc92ad0bb2a6a4ac9c64956858b729cbf9a92b3326688c6e260a7a9aee3d93e47b24b91968da9a1fc959d89333d7791afc9ac4e1ed314b5392f26b1327e1e2ba519235f54e3eb2465c3d9e5c84c956cf52d6628ab2a6b2f44c4d48597a7b230a6b2e5e43c3d6e43d769b88ec4c9552da703)))))
(br 66 (k 8 16 0xa712f98a9a91a1ebf0ab0a73caaa992857edf03da464ba857e5194edb1a5554795593e53832aaaab21c9354b5c50936549251431b24a45e370f5fb3c43d0b92849542bf26cd72ae36d328a43d3f34cb2a9a3daa893222aea66595554d5be92aac34d569709740926a33c86faacd325ca331c5598e7f8cf6d9a651afd42b938c8d9be2ad2343d4e0f65393226c779884ba6432a9e46ab658ab508ab518ab699c6142c75482290f53b4cdf26c284658788b265174b9561171369b2c46da69189acbe1ed728a8db8d6e05f1d5a66d86a499e46994e7b0d33ca248316e49a5c3aa9a878d3a28f4174be4b8de3d8ea109b6a15ca74bb) (br 62 (k 7 14 0x44561111819fe6fa1f4d19250c741dd2b6590e34c8f1bc975b9365186da2ed320d6626c63d3d2b50849444a15c9d4324ea12ecb5b93631cb4b0c819bf1d538df2a5426538c4b8a134d4e20cd3285522648f18e929a634d86a72749f2859233c95a846b9118191e6db24d3599550f6478ee95c9427cf21ea5635175115c9c695) (br 74 (br 111 (k 8 16 0x594cf2e595b4aac42d373fd0355d5411f3fe6e4bae49935c8dacd5625d9e7911b5595e539945c91f495175342ce372f3fe6ea11669b90b9892ea691b49efa27f1347d0b1125c966b7a6f1b49cf224edecc4afcfcca4dc872e479286d2535692269fa376f09750ae69623f3321659c9d13aaafc12f6da374d17495a2e8dc95726b8ab24d13538a11421eae45cc5d8612b98cd46da5d175fc3c22d3f28c9754892aa5424f88f10f1f12f8d9274ce167fb5d563fc7b224a34d93f25ca926c8787bd194dc4aaaab12e98a9aa35f84da229ba3e95c0d3324ca319e7f9271311381b6d4ec9) (br 136 (k 7 13 0xc35f8992c6c930dae5cc2d173fc3254d858e2919466da3e325372fcdb8b84de623269abf2e5ff330549469ea9ac92ad236ba262e4616dc6c4bc8f25e9192ea76392f6d94d4d52b48c53accc367859952c96b97303) (k 8 17 0x1c70f40c5d5925f955548ab36cc35bca98786dc3e96156a5c3e7ea29c642d171870f3fce393853b1d3f26c7f22ca912b22592508a163accdb14245b0e069924e226d7266ff36e5e7182865ec733cd781831e5e6bc0ce3a6a8c324a31ec15ea3678d3544ba338e228cf64c93133cb36bc9e166da7e17e618bf25ccf57972db0c39191ed734e1e71c942cd9217f371175997ec948c17e679e4a5b25234c91ed785a262fc9327ca12bcb931c5c942c30ab6b9c48f87892a2e999470b1c50f0c385a3d13698679cc5999e3d8ce4cafcb917e5c8f45c985b612330d9e69acc2a59269b5cb9818bf45d2330dc71b))) (br 154 (k 8 18 0x43d2334c879a6adb2c40e466d9039b92740da64dcb96f8cb2e61e7921e558cb36cff37d371970f4c897c0cd30d381b6c1966dcbc9fccc3cdfb089fcdcd38890337e9b5512f6b9b6172974fd2b49dbe173232253f8793f7fcb4b0a7a1ae6f9a68116e57a2e6f9e469154753b8df0ab2be7e91b2cca418654792f53512222752c288994894d93118e6d944b086a4ca87231a66b9b68953b24979866f8df614773a83242132917abadc7fa8c32b2cdf1be2de9e3b8ca75ba87fa5a87a07432eb5721e2dcdb31e067fcbc4b50f2eb7c8a15281adccb28c28d12d08dfc2ada98937c0977622dcc30ee7512dbae5487a5a4df0230f3243e63b1388d308b233fc2dcdf32eeb0fa6a84e3) (br 162 (k 7 14 0xb32dcb932ce3045ba9759692d38a9aa12ea45cc34ce36b0a9a3891b478a7888a76591b3fd46d305f2dca3659521dd31329061951e2bd124448b2a4652254d4d8aac0d173fc3fe62655397553542c905d325616f96e659320f6cb26e2240d0b444998e9033fcd31970b059975be5b8c32859775106449663fd4e992066b8cb85d84a59a74d229c6ab) (k 8 18 0x13d114994456112f446067f9be87d3432d9269838c0d0b50c744f59612eb72bcc930c926fac2156cb2bcb730cc920c89116d74c8d33262230c6595e5ba22c7246508a752d0f44b6ca90a832596619a6509af0336d0b27e4ba6edf8e99445cdf6587923c975b8cb20c8f5552d6498632c7130d3623c9b5187720c9b5484da5c45a2ed3598bab4c4daab0f5c8b8969c4ec5494755923653e5e659be0e8a9114ca1be8b9a65d3b8df1953775509c60df64ee648c97a78a34d9c769302819c7492935d58559166518979bf2d53f122cd4f4cac3551665cc44508a132caf8799271cc4aac772a32cdf3fd1738d511bf554770a75)))))))))
(br 142
(br 94
(k 8 17 0x46d3305c9665fccd6b5ba22444b70b32e5375bccdae10ab2966d78dc4c92a364956611e45afca356a2646c19240a46851ee3693a5abf2668da4f1144daf0b17e8f8b725c8fad69793799afcc789a2e31cb288f42a4abf2ce36db14b4f5a66b82b48f69936639175f9ae850756998664d942a66d8d72fe7f41bab4a4f54d48f03258dc1c45e26286a6a5f1f25c2149d23d4e5cc1d176d91146d8634c47a0ea76388da874b26b3d20e5ba37136bc0c29a5bafeca5591a42aaa49e4ae3)
(br 70
(k 8 19 0x115492224caa42295217245888e21aeab2a4af34cb9a6d140cac353942284d757954750a95c9928538c54a4e968db20e8b11934cbb326930320e818a1b6c4a278db0a4911a4312e831134d60f6253425d1ae9640e5e40e7aa92226484f37867c2d2740d1741cd636d2fbc8a5b6d113268633d2745d0341d421739d6d5495e4a6a0e88e15718f91432692092db2fc6b17481a448a35a2898aa296aa4b4aa3490ae24a3e3992f49d1f2d244c5cdf1a70317e65c1c46d2f41d03b4a22a8cf5520cf37d7e6590b96aa6e20d4c914423d52b8b3c621ec6fa245f9a707a4d14aa0db28cd312afc0968a25a9189636cb08b228bf48d52b93a8558a2925315c8ab2e48b5d1be645318d90393ae3851a6678a21152224e715f84564d241a68f50d1f4c45f9930748c9248c42a9429c6ad)
(br 66
(br 86 (k 8 17 0x1462168fa989b28d2b9ba8a97b24bb2e51910e5b94649afc4fa5eab09191692afd2f45db627c8732d23196b72e44f88a36d16bf83848db6959bc9f1f42a46d6da172521636d93176784959e83a2edb11e508a6bf0cf2fd52a30fa6dc4da624c126859964db3d075497536b245fa0c6d93eab6fc6c13a5cb6ccb8b8db8da462d2adb6e2646c9f6993745e17330cf6f9a64acd383c9c275191cd3e1b69d4b91e539565c891b6d6e2ad235d87d135a094eab0ca55b244bd565ca37236784ea3621d56c92dcb92baa48da9ac65be1438fa2e83b6c33d7255a371369c0ce3) (k 7 14 0x27c1346fcd481658a74d94231d356baac4f91b55b4c1ed560f6c769aa4558a11bcab6b83ea85191aeab6588dc4cdb69adc44d6e2866a4088323c9b1ec3da8465932509f552c90fa40d0b23237906dfaa91737e6a6d926226d30f6a154ae434d6e558fae3))
(br 62 (k 7 13 0x1030cf2dda71b49c85cb48d91e25cd35b9be1a6a4c6d965c9d4e30da1526fc6d33ba8a9c0b321a7274ceba71c9469a32524cb19688aa592124715086248a34aa454c44352644c943493284ca22574812a6ead31966f932889665b95a9718656973190c7188a24086bdd4e22a55aa13a9c69d) (br 58 (k 8 12 0x4c89934cba5b55588acc26d2e26cf2b72266d8de5196e2dcc3699c42dcd3464c320d9632cc320c9b54994e31461b436c463228d07445a6575851b4a9d88a9c4ae444c97c0d0738c45146839c66f119b69c632b0b17ba8b310325eeab72bd8938a845c97e236bf28c99a37136988ba273319e69906152b79bc45d2d7f1b6d86db4d231b628552bf0c2379a727838cb48cb72e45cb6c6db4e0632cb72e44d52624d6e19532bf6f892afd1741dc6ad) (br 54 (k 7 17 0x2a50729696b6c6fc0c5fb8ca5a6e8cc5c22d17658356f8e22acaf0f269acd3240e2213f22cb38988722e9695b7c6fcccd348d1749c2646f2e59e8b8b9325bf03569c73505fa4669c1c48ca1c398734956db0b349956df8d90b37e4e999c725) (br 78 (br 154 (k 7 13 0xc732d2f16e97b5c18f2352e5e246cb9f8a1b6c2b646aacbe3e4be4e21d1328c7150daf030cb23ca3ba9321665bc0cdb568ba93256cf4a31a6a5992dbaba5e93c5c2b592558b92b435193036151f1729bc5d2e222378e256c6495a4f2d20c552ad6617dba9323cb253798b7ce3) (k 8 16 0x40c208db2bcc338b4c6f0d22654d36d11449532a596c91754092238a8446ce39684a169c2914a95c4e39e84541eaa27ec925e454f4e31a67193532388448225c89a458886057922e1422dc55d141c2a5ea938db5a690336c2ad1922b7cb725e6d8f6288aa1b64557512c92e55a1a68c8247132aa6a224ca057127a9785cb6d2f2d2a8cf571ba9516655d5c62241c5768288aa2b4b6d2fa692f34cdb1449156914e31ad144fd0737eea4c881b7c40cd75b9be37e224c914859be771966fa22389328bb884b6ea456d92d40c64ab45794e56af29912e819b644dc68a26e96b6d3d4bcc9192ad444325719ea5e9933247a1683896b6f1234cc91a62232d3355548639164bd52991c4859a68388cb2cc9568e345a49c665)) (br 146 (k 6 14 0x34e0e6f9b71b2569f9be8bc9c46e5613d67a971b8b92b45da69f8478ca69142896da66325bea913f2a51793a675d4d432956e3) (k 8 17 0x1c42657e37e5a6482d22542a917e508df649a74922e6f9034cd2d39833d76db1b6c91b66fafc6db4e3632cbb33cbf34c25b858f9428db6d0b5594347c226822e8c2a95c91437c571c5926991734d0740c871933d10364d2464a828c922db22896916e236eba25a71124c92e45115461188553246108a00a25522514236c32533490291452dc2a44a49322ea848a14245b88a4a44622feba3515293897c0c6f9a68b23608b032931b488a118a6634ae2db09933d7e36d3d698b724d420fecf1ed92a9a28508c42fc833268a50aa4aa46d6596899d14a2b6c4cd2fa2c0c8b8c9819172970b41d03a2aa6ea719949da66173338ba4e69a46176699bf2d4ce262866fa2297aada525f451768f11948d12b91564794b4be8a5174a5c9943991e55819c735)))))))))
(br 94
(br 154 (k 8 15 0x47afc2ce722448f5f4a32cd7eb722e2dd179cab48b91661c444dda663888a5f2d5e55d0bf31d539cd067e2ad1f2fcc7998b931c23d232752e2cc972b5a64fcb35fce62edb12b5f84b8bf54d2b47c95b62fc4a90a5f9534be7e9892edb8884c53a5595220d4adb1524c4a925db6bf5b847afd13089cfc45a5f4d4794154d378f94132662db5694f0f017e41d052f55c8cbb8785f8ab97c3d6e18669c3e2230cd34796b45cc327e8ba662c3415f56554e722ac98a2cbb97adc9fa4e8b98630e671189b5c8c992879565d96645da643d866d91711189a7ad731c8ba6653b6d6e24687d5447d04c930cb3978c72dcab2ecc32cd464f54b25e34cc98f91f87b6d5b030a543e9e5f5553094f35e7e27ea6a4630d3e5a9392331c89afc5fa5a89a3edb53888a1ea6a464fdf444d6e569472d5566634ca359491a7f1927e2eff) (br 150 (k 8 14 0x5b95b234453b1652965ea092f4de7647ca55687531e2247cbf24652b1e36db0b75fa2655455c94a52aa92afc23d7252a6db612e57ace2951e8fb6c494ab8fafd5a53c3c6d88b5793e22d5d554aaccc23ea69592f4ddb7255f85fa3c9b2cca3618d30a645afd8f0b13b23d1b30e5e46d7e28299abab714b112931b89843abb2524abf44d2f2a6aec4616d715a8d96e5389cd745f9ae2fcd7988ad35e7e2fcd791dd48da23853a8538ab110bf328eab717e4ba8eaa2b51b28d3315aa731cb70ab5bb5d4aff146a1a5e568bf49d374bca58d91ae3) (br 146 (br 113 (k 5 15 0x11b1a50958dac6aba969fdd46da084a8f451be8ca48d3faab4c56a4e8ba469f8652cd318dafcab) (br 109 (k 8 17 0x2b4b34b9315f9a7171a655c7c63a96518c7464a325d162828f555a7071412b5a68c956648af2acb7599072969ccc52312a55926b35fc6c54d37a091934e764eeaa95a468f9561665fd05372ad2329b19326373f0bf4be168f94f3313f34d672bd1f9b8498a753478af8d845a3d1f55837836cfc8e1487a52d044296e47d55191445b0b7699946396e4795a52a0c5b9414bd1eab5c8ad2a49754c5796e1ad5420d164993f41ca661a3c2bb7d5057252e6e63a37310aba5b26545529cc7d7f0f) (k 8 16 0x246a6a2f1b13952d1b49d7e4bc2cc312b61a7ea718e61a3614f9cd4d274fd2ba08c3888a8c9d1f24e9cb1c28ec723d7e9cd752b8591b0ad9cb021b55d31c9ab5a7f078b847ab49b282959318593131d1b91a2ebf08f5f88f2fd368787b4c2ea42a468cc6c48e374b2469dce527a986994b50d3917f51918db5353429b3350ea711123a99772f878d311b2de4688a5f0f9f94317d0a4c987c8d274eeba2330f41c42a0f33237271275450a544da296c1a14be9b67229f392965fc3c83cceeb5317ea5aa69b88541e665564e466735d8591b2cd234644a9664fb4cc91933f2332743e2ed7))) (br 82 (k 5 8 0x4cc64c5c8b9178db6c8b92325daf032468c993072668d9aeff1726b99255b1ce3) (k 8 18 0x1074dc712b5190e356da41b62e6194f39186718af69a32551413fcd345e3775232a08c94653a274adb48a7235195a4e32767246cbec8c71b1246e9b4129b19262653241fe5538d5a4669a9ce142468d464c9caf145368264a329d14132471ca90330a65235192aed71a13383e25612b511111c2b9ab4ce6ba24e819ff671f4a6a3c81992b311ed738c48ce39c93956a9a8888cec461506362b64f85d28af30ca74dc8d4654111ba688bc654d3fc659c9c7a51699cd76ca2b48f0e289614becc4e320e4795a97a2e296bf31cd740cab11719aa2d38dd04a09418dda46b8738db26ea95055a9ad2718e39cabaa58718aab723c699c6a389829cb38396f2320e468ab2f8189196e97ce4aecce3210357646a0a77073fe4e59d5d10751d5f91a6e20f232cc8d97c0caebfcaecfe2355)))))
(br 146
(br 74
(br 86 (k 8 19 0x11b19e45c9f23d92d30b927da6af08f69afc193171952b8da1e2cd3f1668fc5da7070c90f4ab25e4e5fa329ca6646d0f17e838d68f91b49c2d5ad66d38b917ae8c91a6bf95c2c8d85791e4fc3c26d9e1ed1ed32ad726b5454cd1b4f447a3ea6a6e9889fc7d310553d5363659d1f9cd041941547af298a6791047a2caf25ccaa2867a46c09963699df4d2a622befa8f8f48d95647af3195f8d325cab17e699571b4fc838af8dc6533598652ac8f0d33147c45869534894297d43d074f54d54c6d3364b6c3263e51a2e2ae168d82149787a72db42c26d9255c6d9e5788da0e25d1e3263edb28c47946499570b4ad7e2fcab25d66df13f8b966e3) (k 7 15 0x5cc2cdb46c509368caccc6aeac91725045d2a8a1504da2829194e6b9076795e64c3c879ae50523638a167afa2cd931bc686dc3d1bc08c72825d464c9a2d342665c8f6a120d6664864c6d336d8839464dc6cab6b8ab1758dd04c96fcf4e3))
(br 66
(k 8 16 0xac8a123cb9075b64fa571b1592a2db604bb0f15950aaa8ca0409aa2a36aba09065143564aa42b25d4661f3511b31d6d1e85cc3c169734118e0eedb1ad76c095103dd6965729ad3542534a235d07536326d1527d38c22d7e34d3e19650c5d0e59c8db24155e46482b1f0cb32579d69446b4a635b1ba2ab648d56a16d8a08ab50b6c35cae9a049508ca144a11975a2ad1be088cc6d33ccb6c5c91b65867679a7171b615651658bf50a329f368a10f442f12b2a9b19156c929a64876ba0c636ce651afc5f8b7232468317e02b1b4e5b651b4c6b54d8d8872482a884e62dd1ea121e69887125423d0e645d65536361f44d47b2469942648c924c2a655491908fd4d612a6b0a3c8cae4a6cddb62e5964649fa6691b6da70f06497e5cb6cbb32e1e9fa4e8ba32df9a9c6ad)
(br 62
(k 8 17 0x1ad87e34286dabedd436d2b859be0bbd6b6e1f2d25a6113e4b8df265764d9ae4acdb6586b1e4db132338f66d8298f70f4dd176faed8e0f2408d66da8519599b4ba979c6a62aa86daec8caccda43d19555021b64bd5932596a3a230f46eda18e6da570f96e644d883a2e87b2c9b35d2e10f46db6b737cbb26cd741836c3d8db2d922eac6a5a8591b4cdb6c937d66a912e59b8c37d765c8a16589f69899a36db42ca711e4192eb32e445adc33e1e50aec8794264b7c28e365cb2c16e6793e4dc3d3313f1b6da7a51b4d5221e4c636db1b6a5b4cdf2fb0722425cdf5d972658db27da66d0bb2e487b2cd336a5a45cc8db37c6da7a519cc3aa3c8ca5ab9ae9c6ad)
(br 58
(k 8 17 0x2857d5057257c3c679ae57c64e31be88a4631c8c9526495e59b6d2b8593f4ac2e4c92be1697b6e1e71cb4678bf2bd3746db645c8db6da61b71b65841b6cbf34d7243cc9175515921d8db39eb48d96d39a8446eeaa29944fd2ba0ae4659be1bebf21c6fa8e2e23699a1e6523687b25b77d1531348ddadb695a7f2d548a29238db6ca5cad3f17598912504439b745c2b3236ca9664b31b72bd285136d19284dbad2290f45c859be45da7370b39bd8488873446174525ab90df858df93a1e324b72e4cf8ba3eba0b96d9a70f23e9ba5e95a4e998db87b7e6a24eaea5a91afd1741dc6ad)
(br 86 (br 113 (k 5 11 0x26242d3b24cb7939319fa5e918259471b4fd278bafcab) (br 154 (k 6 13 0x11f2ac95a9a32cdc8c8cab92628f0da5ca94bea6e556d8db2ad9626e5591e2ab6d170d2a927da70f0cb50d2b4ce1e8c8db4ed334be3edf) (br 174 (k 6 10 0x93a56cf32c34e4e99c1d3f20edb37c4dc8f157116da8e2e67e262db2a4b991c3c5854b4fe6ea291e1157317) (br 84 (k 8 15 0x26c2fd238da2e8782fe2e95b029fc6d452e5970724650996146bf25cc943ccb8b865afd2f95c2c2ee2e2de5659b7c8b93f48d175f946147174ae1687b4c4788323e91a1f2d0f63d3244c90e26c971ecc93997245348419272d3243991e1ea641cd3245914053084a2649325c37a3c1ee6283a4632d2e8328a8da2cca06f69a3c9317e870d2831364c92e4510e1e8944c88a653688d9ec3d906229b54217e6f92e87d04368e6a11425521e8d91b5091512db) (k 8 16 0x5f9a69f091acecf4fccb839a62fcd385acc6f99e23ca14c4bba9e98e34b097252db498df61e1757d8f843aae9bd054742e364dd1b838a8a669c9be7713e4790649cdc8ca7e8711e55a46971a64bc1c229be4ba0e46d5e6990f46d9e6597246d334e499be99425d765ca975adb06f5d93e459668389fcdc33f0e34c6cb96d85f9431b2e59613f1b43c6f69a3f170bf4f46d9586fafc9f1965da1d3d0b9659a69e8cb439b62e21c4391451caccb1a650992658db070bf8da3e8bb7d66224710694c683750c2349134532264ac24e444984248ae5c95682b2a238d0bb22d67286369ccf450d34285765790b4592f2d11747a3e508bf45d0f17eaf22cd329869977372a29ca7f5311e69ae6b659496df483282d31145125cd210f6faec8b25d566d09c92e99534635372e4aa529b682be871097129b65a64875b785))))) (br 158 (k 6 11 0xcf4fc6d8a13263693c5d350a7d4d2ba08a13262e88b7c2466d0db3963545d68c6d04971b69cc8f0a48d5264c1ce3) (br 166 (k 8 16 0x14b2ecdfa2b62c0855d04c9c6c6c2cc3c2166fb1d3f4394629c61265b72d1be4b52f63863c2cc6c3c37d8f1bb39074be7e1e52f95815779a0afb1b25d232c30f18e579662857635b8915761465315ccb417257a84832ae964b8995dd4462c99a7f3750afb816d9b4284dac28a7c3d1bc6a8a0976da570b23688b7c1770b6da5f0f96a049fa562cd3f4ac91a36db558db4acd74188323c9b0dab94b992a90b7a85552dea9a238d14351878c0c3e6735) (k 8 17 0x10b1856dc6c15e67d04d78da5699a5e88a16ab08319e5da6dbe4ca0e2e51e2ac54956db2c74b1432f6592f54d3f4d4a96bc3c838f243d1741db61965dc3e5f1938c2961977324761466ce12e50a1c9b9ac478344d28f0ac75ee16152a1d045cd8526d4215ecb2ed2f0b4653b48c65d428ca7608f5594259d4e8291c6db636ca3051542df4ddb70b48e569f8c71428f906a3a6e4786fae4b73253621649ac741658cb91b6c35e7ea99b72f879c72d))))))))
(br 113 (k 3 5 0x93a6f1b29d35) (br 154 (k 8 18 0x5f90e1375b99267acad30b643afc7fb2d2f8984bbfe2226ccb33ad38785b99f134acff49d0f6faa46f854e9b330d297aa699b7e3e958a72fcff153baac25ccfc9fe144ba7e6f8dfc2a946f92e5fd6c47d435852f5d94e11e972edbe505a6cf0cb2fd2e308f6ad94a37cd31ed2f67974282c92fcb96fa66699062633d374bd334ae222848f1765b9965ca949da673f14a2a88a4ccf697d34959425063ecf878d312fb394f4ce3e50c3e46db08f325436d9966999e938d34be3e47ca1c3eea10f0f49dbe9f13f156b2c9d3769a664585296e67c4d27465beb3) (br 82 (br 89 (k 4 5 0xaf2dd130ab85b3c979b65593b1ce26df) (k 8 19 0x44c6b28c18491328ff4ed0ba2891b087f9568dafacb14e9b90bbb8ff2ae3e29e96bb13746e5ed0a82beadcc90ca3a922c288264aeb6123e37c8b4ce1647e5f45a486fc7d8d52d4508d3088b29d22649178242d1315389a564be1e4be3646e8e44d1ba0830b7c8b4cd4185d27322849133c48adcc9514625c84192ebb1564bb2c21a968fb24b93687b235231764b95e67872648c933cbb25cc25c9b48d91b679765ba3e918ab2357231b8b6c23225e1e8fb25b611a1b4aeb0a8adb4fc3b6596e1b5729f)) (br 162 (k 7 14 0x47c45a328fa172b1318da224fccf25ee2db0dba0a6649d196facca3aae9b86dbfd2f42e3e42e4e10b37d379894137d9e504df59b6c224cf7f9a72b8d87f8c92ee7e9792edb33cd32cd270ff99c2e22a923619f1b49d19a98cb2d645a564f977d0afadf4ce1646e5f49) (k 8 19 0x4c4a0a568ca2222d4185a3654d473fd0b4451bc28d333cb918b6c44d1b06d89a324c636df29db771087d9d432859e4f4adb6c9b54e6234cb732d2e0bf6fa9e4c6831349d1143e7ea9045afd1328e5652ca34fd5229f112e3190ff4b86fa5ce625c7b459a7132cec5a6247c3d1b6d88f46d4123647a32df59825cda18b6cb311144db64f966659735d20834dfe8da161928f9725fc2dbea913fbbaca2648b065a5cbf2e67eaba969cb7c98cce1621e99a5ea646e8e1fe87a9e47a5e5e46e46db0cf32e16575b66faceea75)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, false), (114, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, false), (114, false), (108, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2.main
