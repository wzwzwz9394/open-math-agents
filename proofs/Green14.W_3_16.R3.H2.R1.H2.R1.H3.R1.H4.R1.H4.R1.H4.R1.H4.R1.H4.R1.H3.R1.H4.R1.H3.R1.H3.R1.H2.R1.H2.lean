import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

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
    ClosedState 113 238 (0x4040010100000000000000000000000000, 0x8009205e4000000000000000000000000000) ∧
    ClosedState 113 238 (0x40010100000000000000000000000000, 0x8249205e4000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 132
(br 127 (k 8 19 0x6dc94aac8d211565997e6dcac5a66a4d68a90a9a26b2326b2b2ab212a66da5725536a22e3352575149497a7721537424ed2b1454bf4323cb8c92fc469aa97c8d4d0d341a765793b49db689c18a8aeab4a4f354871a246bd28aa6abca2a9acbbc9254852b4ec4bd4591aaaa5a1e69d6ede28b5b25c5facd4db2aec2ed2b2cd7e2fd0f6d84da6e6ba5f5b137adacc5fa6f23535a7331a6978bf2865619a56996bb274aa13ac934cea4cd2fa2cf4535b62575b5a54d5dd1c2fd762fc9090e5faec5fa42ab9182ed626ac8ca299353659b6cf) (k 8 19 0x9eab72f169a89359ec5cc725693891c9e262ecaf5f84e993136795548c9a89aaee475b51c1849aa8d69236465fd444b95e28b5b48d55999625a68f2d26a2368a324eb3d0b19191a6497ecf8bb6c4993752d334f65a5eaae4dd2f2f557a38bb5f5672253d2fcc934e2e33e36d7286a6a9627f2d32c9aa9b6567aa24d52d9e834cbf59a8e56d12515814b54791aec899b6cf8bb7c4d5430a76993b6f1975d52e464b93b25f5b15e515516f92b44cbf6dc8d769f8cb17e658cb6dc8c6d8a29623fb6d9653d6c4bb5c96cfe661365fa264ea66db31d3fa3814e9d32676a3d95955d458b542bccb56e66abaa697a6e8d8a746d374be7691d155d12336c6594e9bcee5b5526691d4435cf6c1899a4ecb36d2354d57b3891a666db2cbf35eaa46d1354e6f350515892f568a3cb55746c959f0f))
(br 103
(br 95
(k 7 16 0x3e8db05758cb44da176527d0a2672d55cb63548549a229913e2e926589364c8da32cff24d1a25a99132b284a8d2c48f24d0ab91322487724d1a3ab2443cff9a90baa84fb2e2a1625651748d96ab9134ccb7b2c3c445764fc2c6bbfd0a21e6ba14da30c7fc45571fe45b2cea2364f97645e1e7fb2d5710b2d46aa44993e4d9621964dc3cff54a5c3548d89a36444a9858a89532d11acb87844c954524d92a3)
(br 100
(br 62 (k 7 12 0x159585411130951722e4caedb606b1348dbe2265ca6f2d16c6dceca09b6cb8784e8fe2aab51118f4122cd40f69313a54b1ab2b2e6a4d62222765a09945d5815e66e91ad2acaaa54c7b59488cbe6a113655568275) (br 70 (k 7 14 0x14110b48d17ac8a3112bcacb59a28bb2ccada0889276425504493b5590ac21472b64297d96822ecb32b4a9a29941e4874be8ab293d45d2faa9594bd3d44c89d968224d0365555909d425a49d6591624c214e54d955d269a13ab6a4858918512186e216689a0ac325) (k 8 19 0x1141295481264a9097984991e62215679a0887a468d9b67909229cf2b4a044ed79596b2229866a514450ee88cd52128ab087b9aa24991599aa04aa5545390619c93559534126451154818aa74549324bd2346d1313f4de420436058da0a23134866644db9226c797d945cd1b28e2aae765a0b726392146cdf152e689a3653521b2eb418f2f486ca28f21aaac22c2db1e68a4510f6d91132e264465e43cd53a65159485612a947155558a974113412826f31d612290f49cffb285aa6850521b292122a74ca1066591f418a9b49f843a82909244c9b55e3f9131ed032cc991fc818f69313c875481275928b114d5b643911898979268255642ad1968d89aa9db612e791253649abc6590349aa49b8be40e2644d961753621d1ebb4e91275)))
(br 135 (br 172 (k 8 19 0x1252ecaf2e4992aa1966d2165a1d4ada284ca14752b64a28ac2a14d522725cbac445d1bad8b12265a98a4ba102e4892a442b8d151aba92d15541aab2a08329cf297d156d5d5313aa74578cb21c65cdc5598681a9d1358931497420d710ae34555595262754ee0c0b1adb54aaa165a98e35351374be8a98a6b792369b9b689861b55459d87e46d3736d1324661a6a6aced0a4ed6348d1b36cee48eae18651cec8bacf2336c9aa4b13659454ed414c6076f26e50d735e646968a9a269fd9d374c66a5a5454d70a28f314d6ea48daa25a990e4892e64b5112d5066e9a84d9af2d276bfcd5b66193b65a864be06187b4b32aea7f414ecb0ada9faa25b561a08a731d37356772d8992d4d64e30c79286cb2e6b1b6e2e2b66bb6d1332e4b65) (br 92 (k 5 9 0x1aa9a89ad44d596a4b131554b48adf6a29a935bc9454d525b8ac481a772f) (k 8 18 0x29c92c4c6a91332c69428c72251b79044cb16590a818b15194e19c91a37175798e79bc8929d2b44294e578a3236af29cc73c8af2ec92618751855b692ca29c7736c9b35c8dcdc96a4b13a0892d0436d97222ab4113735d03a0d1525c48a894e4d9ae4b52589e66e2455575951340d51bc92346d1340c50ecaaba0741b4853abc4568250e5e91c0c6aaea9aceca0a772d98a64bea6a45450c9d65936ada6eb12c64ea6e4390351d9cb2abab6cbc4ed374d5254b6cab6c4cb2a6e59535b3a4aaaadbb9a0832c9b4dd624558d2250351a5e89d0565c48b131a4b6cba90b7c1b1ab7e2702206a74dc4dd3158acecb0b2a2acb40e82aec4ef222aa36452f20696c4ed222a449ae4da8c0b68b1f4ab2ce3ea349f2759632d5ba18cb29d254dac4266b2d05436593554e5a266b4ac696d06069dc4ec2a9))) (br 145 (br 65 (k 8 17 0x1570345d1311642b7c9710b44d6281a8c44a2e818851b572af28a328aacaa2a9a85195f0b37cdb1725595e599970345eaa1559545485a2e6f9b6a2a5e81d57362ccb130c57966589e44c8a44c8e4493aa74ac8ea3e8df25c81a8d322b655a0644d55354ee342acb76f92e5188940cb92169d57dfc1d4f228d32468b130c63966588ba269e4c48a4aaab2391253a215454d5255cdc44d4854e885cb4ff22696cec934445fd6642c0d3220688a64b114816355455355e53a1e9aa991c881a22991034cac49225a49a2281a64b224e43c2d170cb24cafad8afc3ae255bfc5896665c0d72bb0bb6d8b913acb0b1ada9e0689d1c5184ea15954d54549572216b22ec9aa7532ad) (k 7 16 0xff11e7fa06bb14e659666d9621969ba269292536a66a92242ce06992ae65a066fa2e8990321555495feb95da3417258b2ca7818b72edb689d1c5d925548a9518b4892aaa59acb6c65c0cff4bab4898ea1666a9d51a79206899762746928d5aab)) (br 85 (k 7 19 0x15eff49d2f37c6dc6c2bd115d9ae56c2c90a5e5e4a19263e8da99144692c43e8daa98a8ffa28df3fe6a9292f4954546820e8e5dc0cdf6a89956d0442cd590a769aa2292a5e4864e486075524a274ad11a56994451762ee22d511b258585d98ed52a335494db899271066594f471069395289aec5cab6072d) (br 150 (k 8 19 0x54b555551c93204b48d2db15aa39af5f0565515d976166d9be126d589cdc227596d8a732d5551445196d5819be176db8ba5c1268d54ab2565115c9446faaa4f9036b849e1681a5e8baec8ba4c81132b48d2db4696c13a45ea2974c88d44899226b228e2ea3552652066f84dd2785a2e2668244972bb117226b25cad36313234dc46d8ca6a964674685dc2cdb4ec9740eaa2e48b27a43aa4976b865c0d17a39bc4f8b32bcb76b9e428d1a44d2732dbe22693a64795a5b611aaaa8a2ec2092eb12dd0a6aa656928a97a226aae60610a459466fa64591a43690a4eae61683) (k 5 9 0x32cd78db6d275544cd771737c2bdb66b8932bd76ff)))))))
(br 88
(br 109 (k 8 17 0x4953b2ab455353d22a59a4643d0b48eaa1489e9d5421ff15be91b5114d29b5542b2a10f9ba265fa146d3347d8a8d4a146d3348d92d048a8ea9289331282be91a3ac845699a53523428cd165a0a743ca162a3a9451bd5368acad04a8c9417f5514741428da3c8fa554a6d053b151428797e75c48429ff512ca8ae6475b8925454c2a2b999887d2fc5fa5a46a15251d642990669655513ace8fab297b353c865a06793a851246c2ab6a6a162e3454d585536a2909e50a12e989e4d2165a0a42854d475235337907a1e4ad334b29a8114f21aaf46d0f28d2b64a0bfa3a16793a8aa9d466c9535448ad334aa9d4a8a7b35495322423ca5c6d1855568ea8a1723534a8aca85ab6a6a250b59) (br 105 (br 172 (k 6 14 0x296a2bfd0f2dc9682146a82495454b5353343d2c8521c92d0f57d5c91748d1b40c81c3cf35115542c2c9a955224eb3d) (br 92 (k 6 14 0x1255145954d5545550a448db7d8a9554b64aa2d453509ac3c4ebfeaa46a5b8126b791fe9a87fab75192dc45f62b21) (br 188 (k 6 13 0x1e5350772f682beac2a891a368bd40cf22c8d27521e43d3791a5e8da2e81a160f30f4bd1b45d0342cd285) (k 7 19 0x13f1542d3d0790f57d5542e87aa1428da3e8ff6691b51282b2a8bc9142596aabe91bb109f8aa8a2ab7f1dca3236a39909329c97428852289a214ba3a8da66a7a490ea928da1d4922291342c1eaaa50d450b8122e819414ee1e12e857fd8443d518aa8a9284f97687a568524cc4228fa468eb21)))) (k 8 16 0x494a0c5441a562cd762eeae57c8c21712a5a842aeb2aed0b4289950819c8b42942bb4b9525e8a0942854ac42a630b2f4ab57afc6394e494b94694246c4fb1caf26e93aed7e8b846ae4692fa9591aa90af41a5679135494f28a91554972ab18e152c791a4e5d95e8aafca17fb2c5d93b2bd2b142bb638b915e4e9775114398d1c48e82989731565c3cc30ff57a8e939564694228a3a9ab23282989731587851d072328450aed2d14296c3ca6d9428e1e6a29ea0e46969424b95187b543c8425c859224b94699a29b475943497244d450a545411ad148796650897284546823c94345919d455855a1f412a2b8a62a14c857c3c9754973156384b94285246509d425d525cc558703)))
(br 133
(br 106
(k 8 17 0x14edf2ccc3097accc30a7264fe47a5ebb245ae6589eaa58e6f85cb7cc318659976c791a3431d172b2638bbb4ab6a8a62d73fd1b37036aa47f29caf28d7248d4b25a4cb5ca72bd76599868184d9266f93257b5cbb63996ab0a32adbe579867f9112bdae2ec852bc17253c8d5557aca48d3f96b7c57916ff4c8932acaf10a46a8d7a2bcbd28c992255948afc3caaa418793a8ff244b30ea2cb1d120756395e8bb2cff37d52146bf2ac6fabcb330d32a1)
(br 146
(k 7 13 0x8517e9b95645da6bd24e6691a2fdb62fd8657c98c8d8e6ba6462682636465548535e2a10a46df58961575576622152d2b48d90aa48a8852b4ada34794b6a2c492356ee2215515c662b907facd1a8a8912255b48c91a3682c4ae22cc51122896157748da1636c2585715052356b24c0a5a9d90a6688d64448d5bced04d6b7ab695b2da88b911a91912c9d088909332d1a368ea66acecb59)
(br 138
(br 152
(k 6 10 0x4e97b414dc57952669962246fae57abf05e94731d974152d37b494152d3754a84142bd226d22253a15689bc969695a15f572d3)
(br 176 (k 6 10 0x1412828da4ebd0d395a823367a8da4f69091a57553cad2a8a824fd3d504692ad237914165a064adaea9) (br 168 (k 6 9 0xdf4dcc31be63aac226f2b48bd0e46d1f57237caf675654cafc27d1b449024aed20f232a253a1f4aa8f29d5cb4c28e9bc8d1b1a663caed2a1) (br 180 (k 6 14 0xc751c576b655e272f0a1abd039799b3d45d1b1a6639ae64a8f3713a5e82ad7a5c976df3fcc791aaaa58a9334cb2f57e1969d575922f5a721) (br 184 (k 5 9 0x157991e49110acc97b791be4f53b5bc9345d1b27aa5ccd3ac9) (br 188 (k 5 10 0x52d3f4f42bccd2a4cb2f57f412826694d5eaac5cb4c37d22c9) (br 192 (k 5 12 0x34caba0af4a786fa448913746cde2253663a7682b6a7aaeb24276aa9e992b9) (br 100 (k 6 19 0x6645ee843a9137d1862743829d3b947996b44e946bfea45bd334e8da90e96ca6673acab1a2769d3ff12286fb412fb755b4a0cf55d) (k 5 7 0x5f9575517e5593b410c71febf35e82a90a927499a0e24be999a685f95755b2a7ab9)))))))))
(br 66 (k 8 14 0x795342b44d69df448d3a8d1691e5124689abf1124ea848da869fa765086fa6e63d1cbb2b6468bd44544612751b2111230ac224644e65a95a6fa2d3234c6e2d09532d151968754452d5457e508a227454932266f34113b111846e5594ecb4a08abb7e5b5191834e4650a7579a68969734469a9f8bd24e46bf0af28cd62aabad30a097532a144d54234a12fe62b094d90a5a29ac4c45414858d28269de42e54d90b1296986aba50d32b2b0cfe5a0cb5fa967fcfe422ba69ac681cac89c852d17e9ba06699fe50cfe824b4a0a22c4a8521ad8a5969626425a54b9394197afca8cdc5ca5697b4e9b65) (br 58 (k 8 19 0x112b1d74b3958b6cae7e4ae769ba2e31b3f99d048ba4f5914311112226ee34d6634cc39f93f5fc84b4ab29996990d4448f12b889fc8d3b4dc91a772f45eb26255988891a7e566b6c9246832669fafaacb4c53906bf9096945d21a892f45c64a7697a6e8b9435b27e9baae242c92a5591a8bf448a323a0d54626aa13f93a5e8bac755ac8acd56f2b893f55c91ab69fcbd170b32d33f95a2f6546e824dc56c8d1b8896934c9e9a7771a73f0d220e072390e55312429f88d2f662267214f5a611a4c93aad913115c569159556ee15f3db48d39fc859375) (br 50 (br 186 (k 5 10 0x9fa22be9a755121548895953fac899224d3ad9474fed32d242486cb4d54531) (k 8 19 0x234bd33448cd31523ccb6b21e4c9626224bcdb5668232cd0b72d4b3373155472b6429d1472b642a089d0d28da689428e619754d2f53a39222be8b23c97d649595f512222a91e489b4b12611125cd472b642234bda6de417b215053a30afb8d28296d44b493f27f47aa8cc912c0aa52126e2bcd340e7f590d3acd6ca3a7ea197b69968ff256969969bda490a7650a2e9ba5696d6c6fa0632dff3fa082265696a436925a9da6777312aca2f3fa88a5da57966541282a5d85512d2c4c84bcb4e9b651793249fda6cadc8439b69d3128963445d219f92b28537ad937b4d968222eadd956946ec21a144af4ad8884dd2f54a42486d22a5215a53727713656869a2c2a0a42a996a63a5044a76c0d66aab8b4a123a3a869fd5456499666ab4d90ac2a88b2da4b4ac2a996a6385)) (k 7 15 0x2acc934c0e6ca1225c95b21308a1244acab4cd9ea82a8865b24994e8394f55115c612748631cc32fca33f099244a12bcad3367aa88c227a128c28d2f4cd53863b2457a653b231422acbd5c8a14c921584395057964acc40891558a248541648b35854b4194218e6d9be6bc0c5d96c77172692851a2a2a0a23370ed5b222b93e99a89)))))))
(br 138
(br 144 (k 8 14 0x1565f89d64b5d2731ccb29ad30bd6d96e2ecaf31ccb3345caf5561269995ebb52ccb15edb5f855531bcad2bd13ab9698d31d4bb24426d966b98e69a7592ff024d7e699965eaeca0d549117ac97f9b7231a6648ab177230895eb4c555123a922c97fb7c6d98e6592231cb932d7651d416b8aa8ca9913389133692a4b90914adbe6d9e6462dc7fb2cc313a44b1c95b7d56282aa93abd0fa3693ab96985568230a249119528ecad4b1251cff35da9506aa9d1b45d95e488f20a92f196ff35d3b4d5759303) (br 176 (k 7 18 0x5548bd044d5412ad233cb021886da2e91a37412ea66994a0d545e8fa4d59a7926a6a90a190e45797a3c9643c9a5237927a505552f45122e55a4e6b8ab879e6f29d2842bcc334881a857a2063ca85aa1a4752ecfa2fca14290f4ad1b34d0324e98a568da06bd44810abc85284bd554699ae87aaa794eda421493a0a3657a2e21e55b2c2ce8a55afcd77f8c348c91b1cff35e06a9) (br 152 (k 8 16 0x2a2aeee5359b9e440d1b9bdf432d2746cb19af039bda444e6e8dd7c4e8db4c95213aab7fa37411b66aabe32cdf35cc336e6a40c44972bd1ae790bd40ed25119457e965e10a2a47d1e4896693b0355c5c5563a952cb0db4e8b244af6820795cdf4512a4652bb419dc3c6d8aba14a92bcdb32cbd7fa36bf14144889b4969408bd2cc2f6d2894e9696949a8db7d5cb4c6987934dfe8d8d322606206892485d30c750eabd354d2176a99869dc0c6397e6abfd325045a53d665965fbfd52a1) (br 180 (k 8 16 0x87cac95a9ea1b4d4b2dabbb6c6db5d1b17751d896154d5566e87a9662503534a6cde8a5f54da1c8c8ba9b3d296ad90f95a468d893284cb89cd46d96589a06a1a7a26e5caeda95c54343d5591bfc6d9a650d539b86dcde1e37ca1ae6adaf36524d8132e268185b9ae9eb6d038d8ff2f51736cc352c26479428d2549a66484e992df13ac730c34992d350c4c44db71b21e36cbb46cd358e6e64c0e5e36ccb30c30e06275b689d1c4c89936d5740d125e95255d3b0f15736d034c97a54aec37cd3448db24cdf4eb264741) (br 184 (k 7 14 0x46d2520689a2e9da362fe6692d0491aaa0f29908b46d22ccaa2cd3568218e81a650a21f415e848d1ba89222acb32f4f3414ede44f51b494b3a26879565f8bf3cd05325ee2424d2221e8999d3d4ec4f6ee19d36a5ccc89cd51b21e7fa376f2b665a9e6bc5c6ba4d3ac9) (br 160 (br 100 (k 7 18 0x8a3a9e46de0422e81abd0f2fdb6635356f8af6ba4448a843392654a468d99553535674498879359d4d46f578af539e4174f21088244af42f6de8b92631195534f399196619aea9bc85d4f4d4a6a2906434cff32d0324d766185d5e924558e45fe5e51a7aa129a5e9952ea7a89c0851a6c7fddd4b18152dc9a195220669cdd7f3fedf2f0932a62735b28a1af31754c3b947031be63c8c6f9ff33aaa755d) (k 8 17 0xaaa9a792a69da2681a378111b44e4b5110f27cd73c862c0de42e95e2ac42048cd328df1e8db17a6ab7cd73c8bd17e850c8cd103669e4af1c8792c8d2912064cd3b44d1b40c91a1e81de513991764f9565990f46d7a1949f31c872ac512f444d0f35d7a48d6679bca74a121e5fa8a2ce89a7b2346d25a88a9a7b2346d25188b72ccbf3c8af24cff2c6c6aab7359443e462ecb330d230321e5f956311665f9e6f217e4197687b6cc716e5997661c0c5549f43ceedf17e619be275b636f821f1b6899239ba3692e546d98e6fdfc8198643db6a3cca646589d2bd1b638b32ec52d135e66a92b2ca2956bf7f88195f0f13a32aac42a3657afdaea9)) (k 7 14 0xaab6cdf24aff08bcdd2bbe92b40eaa13f43d5b91a36356577d2569d9fe81d553225691d54654eb238910f91889a5691df512066b3adb9aa9a791a4654889a90f35f72794e8ff55d034c97d3feab7919143c89429b92290f2f49a2f4aa3e8da6a9234e923224a597e851b41eb5535be8bd1547d24695a742fe2e81d948b94b91df6aab9)))))))
(br 93
(br 168
(br 92
(k 6 9 0x1868ba770f21e56cb38bb5ccb0a332d4b91851c8c4295e892ce2e4d49f89b7c43daab2aeaaaa6a92bfc87a4648d8e34dff03)
(br 76 (k 8 18 0x44c246968f6a73790e5b893478fe5a53d5788d5fc5c89896a362ed72d244e4644eb69896956d174ed312bdaf0f0b38b926c724644c7b25a578f73756c9695f238b95656d3525a50a27234c61edf1b6898bf49956494652e68799aa59b68ba276963da919a89e65421ab2355d3321edb37d5e282db35da92aa6ae6676ff1232768f63955bf85666f23a795e48e1e09b29e4655a1e89b1dfe619134b4ff43daf03) (br 36 (k 5 11 0x29194aaa1e25d75486d2bd2fc1696da965f9ec9f42a7a2aa8491) (br 28 (k 5 11 0x2624bab448af44d52d5553a6a99a5e8cd2f4d53b8912752da9a24a1) (br 180 (k 5 8 0x819544fa14578df35e5a5090a9d0756da4243af4cd) (br 188 (k 5 9 0xa0a7b454d5751aa17b35334d5a09754f521336aa0cb414e91a89) (br 204 (k 6 12 0xc8c8d2d0ea44882189226695b2508ba348942a4ac8e156535419a895e93a568622092511a5d3354389) (br 68 (k 6 14 0x671b62c89a169547d1b46513e852aa3290a9d03d6d9415550a4e90e90af450b34d5092aca8505a2688abd35682328522bc919683d3551a4b48d4e99b59) (k 6 19 0x1b687c5d4724aff4d48d8ceb12328ea56d048d3fe4aba92d9ad6c9a8d45e95a5f1b44ed1abee14a08da3a91a6695a4de8a39a8d5f70a4b66b2325b3128abaa6b4d)))))))))
(br 153
(k 8 16 0x13a6ac8d5543c5e91a4e88bd6d23536aa6ad053144461484514921ab4111298a357128d27cc8df40d2d48d1b9092388a643086ad055519521489554e91a40c31247214c5114c89d28293a429117781a22991c832a429123448a64b3790bf8ba4625adf8798644d962ad0f35c42a2257afdfe2ae06a9135889559094555535a08a23fc40e8a96a6b112aa9ad05214b84853a75223453685f8db4bcbfa0d14a0cf52d20711485354964622edb17a57a22ff32d03598b2d05550b54b2ab614d69ac925a59a9a91896b55259092d48ee251662b9)
(br 158
(k 8 16 0x5056108d3351240d33592b2b904699b03acda464899326b2b4ac2192bc984915a51a5a6ce5b84ed644908daca65315e4284cb46892b2da4819beb92a9232e449264a95699b4512b46d216495244ac2556b225681a2f65a094b4dd415548dd66b622e40d17a0a436522fb522eacd1575b4a622fcaf30ccb34cdb37d170bf53e2e6f8af32d3b285317f88d2860745919d48896e9d8ba5a559164b92a86fb246a1229918449274592a46d98e659bec93a850a64b92a55a2659b35156b797e2465592ec72bc96b5e068b99625b132adbe15ebf25dfed5)
(br 178
(k 8 15 0x93c0ccb35d0f206ff10f40d325c84b58e6bc0cdf45d0f0db20e82baab290c4d136925e81a6f4d0db4d5672e72f54dbe638df52daea386d94169a7721277135153515590abb2519250cadfe296ff939374ac649af411619d992a0cb47fb4e065a4a0a65892d2509966dcb44b5b6978b844ca32bd4334d4b978af34e57415541a8a23690331cdf448912253254ad2b89932d12d52eb24c992c4ae32524a2a4c996d861f5b)
(br 183
(k 7 17 0x2b29aac296a82db14b6fa4e4bc4c5062ec331ccb35c9d96e53541639af03050a74af9194549592ff131a29aaaa945a0a4a25689b5d0332cdb96c3c43dae9a9971b09d334a112d5f6b2ccac2911428d44848b32891c8aada5992490f24aff6491b40d1344572d30ff15e8da5a8928a6db4887a76ff21e96a830398a9a155514d56396e8795e4ad870345d1b2aadb44e4747)
(br 188
(k 7 13 0x445592ab210a2a6a90a26d3412826d26e659b66fa1e81cc4be992aad341aac736e068ba1e8999643d636fc8c8d8ff44d1b25c90ace51c0c81b6e460ff45ace6dc8d1b46891a26ff46d562d2a9d155506595f174dd31a2a36aad061e10f5e8b4994514e91a8911239242b969828e4e8da56b4d142f51746e8b414448dcd5935b)
(br 193
(k 8 13 0x9ad05214b489a8296a1e81cc429ccb638a09ab174bd216fa2624e8797e8d505b723296aa99291955215234ed349a9aa928b9444d095359164155252cd1a368fac93090f23457a36a111a36966c90a764b4cea22e87a8653626df46c96a370321e43d0e44d6e53b4c469a6d71353d917a085534d1adb44848d27ac90f3fe9643cdf35d4612b22a24996dd1413264b6c7fa1e8a650dba2aaa7510f4c98534eb223572988d328512851524c97264cd53b5b)
(br 198
(k 6 16 0x14126aa0da487a5a81cc4aa99635607230a5d65216657d626aaca8ea36d5948682baa62091a0a24992a4b93266a2a4b93264a0996f9964ba07232830f2adab5b)
(br 78
(br 203 (k 6 13 0x6d98e659ae7fa5c25e8a6d28a9acc54d1bf2306190f4b1be6ba8ca5ac298961b4ab24cb6e8a1ff21099325b643d14ca5046dd14ea28a8d21ea936c4b8fa4b70a992250a2a4a125cb93266b5b) (br 208 (k 6 14 0xdb52eb7452aa4ed1b13bada869bc8c91a6f2d4be8b590ca23669d650b4d0aca64a92e6b73509dd161ea3d8454a6aac9125ccc4aa9034b50b21) (br 213 (k 6 10 0x242db35cdf135a0a5c25e8a6d12d43e8a9acc4aad3443db6639966fc8c98ac25654b21ea5ac2db1aea3a29214b451d150a43d6944503486aa264a925aaaae48db266b5b) (br 218 (k 5 10 0x2b72f29a9ab6d1326a3aa5b31135b4b12c08ea4295baa9534110b21) (br 223 (k 7 14 0x46c908d732ed29728a6d12d52d0fa2a6b31534428ea5654ba2c8caca82a594b1aea32c298ad2ac8ab20c8d1bd4b4cb6e8a909691ff21312564996dd14ca2b3554c5410c96d95243d14ea10faaa64492e45e932896945869ab8a4296e150a264a92e48db266b5b) (k 8 15 0x959694bd154d15952cacb6e8b234c491ac226f45a0a625513254912852425152191a62750ff44b0aa68992e663352b2a0a961a70f59d4b18e61a9e6f9aea32d248d2dac999245691bd4b4cb6e8a4b4abab3415a4b4c84565694c5616da9745329554c490d044c9b7453a854999626aa99124aaae4aa932890a9a2973a50bdac95946e9a97891a355590a5b8542969264a91a6b9236c99ad6ca5891a8cacad2245691bd32b0b6d4ba284c5616da9745329315046dd14ea10faaa644c924b9225a527697a4296e150a46cff9af4c56d691924ccb6b2126c21935b9a85a512c092224d16829893528e9ad65614c4a5b0256e8a96d04aa26b594b53110e97a6b4132836d2f64933450c9adcd4ea11a5ca6254913452b73542a43c9))))))
(br 68 (br 203 (k 7 14 0x167aca9a92a6a98a42a0b6c7fb1c7fb7c96b5ca7a1e43dae7f92d58dbe698df34eea21ed322d636d83aa448792443db690a1469942cd57d6c549726497d507124b46ad06d236f0236c998892521643b5) (k 8 18 0x484ba9ab0325a81b5cff37c969be90cc4515b66a9bf2311a36cff23654a364a1a9411248d329815d4615a4aa154da1248d5d4ea4959a3e92d19a51d1585429692e4c99a82ccb535247033fdab5b1525c9925b57d28b41c48c9c09034b45e935428996ad06d228b692e4a29aa89a5f891fe89b13478888549643b51273fd0f283176da062aa429ab03639be235554b5ae5a52d25e519696dd04b4b025497264c452111b1febd928db28e8a4959a3e85b34c652852d147456150a3266a37d033fdabc9adeac2574533485356065f8b0d15254d5214c5b645dbe4b5ae34d1735c6fa1e8b9ec136b0d4d7a1450a450994299b2f1a6494aa44e5a8da3448b56b7a1)) (k 7 12 0xb1a143d0a4514c443ca6a45aa56a8a3ea6aa915b46972408da15b20cb346d14aa3e8ca9081ff5946b12b8d6e4ac90a9ad9114d555504aac8490aa44b97e69926d22265fd0521648a9484972aaa5a1e69d6c90da446a1e5f9521cd6437eaa11746eb2a5a235ba2846d652192b274275)))))))))))
(br 153 (br 78 (k 8 19 0x6492f44f32c6d051119669c8454cb55112f28e829ea9aa593f535239090fb0d545de8250555a6a5a88aa2c6f149b17a0db414f55564823732c6d05554452154932989d436cd361912141486ab795e972850a926436a42c9a0a22a8875484a0e36aa2f261d04992a4b94b5214450a98ed4325b95558d2ab6152c85a0854993415565a88a7a98e945456132a624f5514c4eb751555e8659e6f2619325495144572246db4bca326d4b22ec4d85711ff11649172f225c8948d4d648c321532db2c24d90aa32232fccd141d4cb2ccf24c911548bca5c891bf3f535236e49fa9a939128dc45925457335) (br 68 (k 6 13 0x11759a8e64a2655b7c89a5693a2e57b5ca3992899af0346c282af5e8fa4294666b6c92a2e91a568db4c6fa1e55a4615697a46df81824e064d96655b7dfe5f857af48d28ccd6d885335a6a7) (br 63 (k 5 11 0x264a91ae5f996b91b7173fcd33251b1b61fedf334a934d2e1ecff9fa9a40cff988b932566a7) (k 8 18 0x1565fa1ea914ec924259926b8ae4142ad4847d549925c8bd0cd9aa8a46d136aa4ef23904b8f685354ad2347924c395c853a8caf0e4cd4cd44a2a6a669aa0fad5515273d0d55395e6684ca1535356f226259a9d52515355c9251f46d64934234d5216f237cdb3fd27193032c317b28992e6a2355459e8d50bda2a4a4d2229084d3d8356853f4b8cd5991340e9b6503da14ad1e48d5c8c335d335119a9a9ab3d5395c2157a1be599566197e69a9d315c89ac45525542a68a9ac4592610854c891956df30cd7548ff3551346ccb40d721952564840ea266af2536ca1c8d59ea645195e5f98669ae444d2343dbe818976baa44f51a25c7b56b254e6b05fb34bd4891a214af17ecd4c824d4b5091a91b7cc335d0f2fd5237cd306f9a6ad4b97a40d11484d39f94550511485254d64659a9d9275)))) (br 158 (k 8 18 0x25f69566068d1af17334618419a64fb1cdf35cdb167172bd12249033fc236065199661c8cd35ca746f9fe196ff35c28b7d1b1966189231d4b4c8d34acd75c879146f3034e8639af0336cdf3fc46a5ab485995f55449729d2a86f8992e579818b37f914da36d0337cff0b0a22c92e48a9d5699b4512e699032fcc335cdb16691a06df34d1a48cbf34d9a32cdb1669fab6b494ed328490a5693a7e25d694fe268db24aa91a37ca731cc3648a12ccf240d1b3fd13548c9da955324a922299cac8d3a1528d449d44c922548d737cff568ba25689a4e9194255b7d1b16649c972bcc734d56ac9524c972ff35c0c2971447b64b6d3a0d37f9ae6da7475335133512308d96b5e26658a12fc977fb542269db24a94e8baa3469ab49191a31cdb30c39509a646d929d3a92b4c52340d1ba28ff22655b7daa93) (k 8 17 0xc732d1743c6bbfcdf2fc8b97e639967fa1e6f9374ed3f43d130ab6f95e639869fcbc97a5a90c9e06972069bd3425dfe6fa1e544751424ba1607310ab818d78996e5f8499362365655c0d276f89baf53b334af2fc90c0d1317f176da24b1aae5bd5757a4e32dbe544615a44694241a142750a970c742a24579b6250b76d95e35106449414b58d674aa45113a528395096a43554e89a30b1aa88c744955d2994a0a22751276d98697a962259a56c97cdeb34581a2723)))))))))
  · exact (br 149
(br 133
(br 127
(br 146 (k 6 11 0x58cdb1532714edf126c718e4997c87a6e6d35c2bcb522cbf938b52acc957da16397699accb1899cdd67771265e99657a6e197414f539638a950d8731dbf23) (br 90 (k 6 11 0xbf15ec7272909415e511b993354502aed3441851164692e6aa1ec692e4a9879692a6833104d95e7b63cfc9993f49db614e6a8e3555058e31c612ed7eb305f94eaf28503639bf23) (br 106 (k 5 9 0xcb18e4e531509066fc8c4c9622cd5e9b9229183d8da93162b348d8ebf0bf4be62848bf4be730f) (br 74 (k 6 10 0x27e67639aeab089659af372621ed4363a66bf14f504b3d56624c509444dabb9129fc3c57a1e14e5c9628d2aca1638a731dbe31d7f23) (br 202 (k 8 19 0x1372fd0f13d4853165ae6b293d484cd81864a74ad578ad8885fcc5115e85facd7721f3f0c79c9924ca13232128927290da491a825fcc4ea1f44e9d4dcaca509268d26244af40a2d2d08a3230bf2f83e9e4592e4a3311925597eb30a8b4a245faccc4a4284a732321e5fcc44a131486bed09b6cb1930315aaf444bd17e8790948646989d46a2ecd72426db2c5b2bc98af4989929b97f1122d554d091ce45fcc50926291a7ea093f64c86aa85) (k 8 18 0x18e6bcbc1447d64c84db1225797abf272cd17ea6aa2334bf9ca8211259a7ec92eead966bf90d9448e72989214f531a093152509b88c94dcbf888bf21290a2456d7e87e4d7726e5facc31d929ba1f3fb29d490921a092f2472136cbfaa8bf59d41247214c45fd34cdd286b4845a6cad6b6ca4a8298c3d3716698afd233a91459a7e2fc4452122ed24895e4e99a8927a90a737718f3f28284a426497eb326631d7ea0cc453ace40caf32d8e9bc8eaa27488a34485414494142566505219fd942fd239ca2298df4ca5512144adab0a7ea6897d25414e464d774457d44a83214fc31d7f4d18359d2f31d7ea0cc45f95e4858e6fc8eaa85))))))
(br 107
(br 138 (k 8 17 0x5ec852f4f4db12661857a4cc35c98e6aafc5fa84578bd24d7eab0af27d725498e0855c8beadd5413eaea7db463c9642546ce979b62e67ac92662e52a37d4f909392e57e9e84eed2bdb3ec72736f97b4c2a34355d3b2aaabc4469ce65e3257e6dc3c27b615caf2b88a1a7aa6a42b92d6d210ab9354b52866264c145798ecc9525c8f24e9a64bd3d5e4c936ea25acdb55d51b48a6cf45da1edb1a72f9c85fa8e97abc5515e5a9e59925e9eb4e2337) (br 152 (k 7 13 0x9d2f4ad1a64bcdb87889184935fa545f95587a5a4518624d7fa50952fece6da42979944be1e5f9d4142952feced68bfc1863d54b997a42850c24e8ea9e8db4f52f3d966b50af31cb516abb5f85fd9d3d485279692f87b542f7474be421776f5a61e2253d968a6ae4a756e4f05) (br 89 (k 7 16 0x1335be6f6b14c9b95e819edbb1b6b38af22c57a7688a42b3b1d033d87e29e4d4320669a674f16f59d4f27cdb2fc53b594d2accf2714d16a69abc4f21c9f9e8c92aca7b4e4216a9d2053726ec96dd5c2fd575d9162bd1163937698bb34c5cabc5daf6df2f) (k 8 18 0x34c454b496a1496b5496ad290c146395e6d89b818c72aea62bd2622d5340cc615324ebf5740c9babcbf17edf157b2af24ed3d2fa69ec46b7284ac23e839902bd1f4ea2ab1d4b4ca4b5410c75fc850a12699afc8d34d0f4a8b4afd0f6a8bf2bc9114e8495e4daee0a0fa75194851a687a549ea668eb5505de87d1372057a7523a9699490a14506aabea3a9525ed52b705d788d1f56125a6524296a145f9a687a548785dafe5a8eb542bed305d09611f43e9d48e9219699490a149b91a69a1e9517e97a1ed517e29c9b425764895f05c995343c6340c4151eb5b4d2f1aa90921829214165a255053567b69bb84697abf36d2f48469a142e4bd2fc8569a54d517649d7257c169a89))))
(br 111
(br 152 (br 138 (k 5 10 0x222bea3ab8a5e6384ca0ca3afafc484db4f52fa39034ed7319ece53b4c88abe97a766da4f0f) (k 8 19 0x5868e5398f2310e53b4d0f24f4124e2e4a95a6ce2648916929e469531e421578b5bcc797a7a0c24e9395a67a5f13a909629e9442b550ba8e93a5699a2e4bf43ca14a8941426999caac3c9f2b52a352da28a7aa0a9a34d2343c5eafc2fd2a4eb1eaa45121a68ba2e4c7cae946656963461546ce31e5e2f64265097d561e5f9d487a2291a5e908b931ca097e69d9ccd486aa85111524a3a4f2d57d7e284b3a7a90cb55653c4197a55ae650a2296d1cc7918a7a23674bd3b87b546389099a6da7a97a9c6d94e238cf67136c73da4e2544d25e5fae490d24a2b5)) (br 138 (k 8 17 0x14e63ce4a998f6910a40ae4bc86597b4744572444a14c8c736e7220ca3a22b19b755b4afc50d4f4bd4e545252aaaea9a92cbccd36d3d48561a38bb32ca7ab99f4758b63c8c4f53f4bd0e2b857a9e9d8d369264b3ae68e51d2f4f53b27aa9a77398b8672fd4ed30b4972449794cd0cbececdba8a22334aba772f36e724e64b0f1024898e204b949c9fb1d114288f204c72d4a73a8da11797acf5136d1d4e53d4e8aaa4292a145c9657ac9) (br 145 (k 7 15 0x5cc94b50d54973e4465e09555aa665972add54aab54b59092d5a5214fe7b471764595e36d1e2435549597571762aca35f92510f55d3db18bed9d5596c718e4e8ea6690a31d2a53daa2acc718ea92e6aba1f2d2fc9fb0e57a1eaba9ed53d8a3a5e87a9ecb98eabd552517655b54bea7) (br 159 (k 6 12 0xbf34d3311a4e99a892825f9445f9ec36e5a649a650d7e651a65f98e750b136d21968c76497e69a145597e69a54538ceab98eb50819697ed5) (br 166 (k 5 9 0x5052d31d6755d2f17e509a69690a34d2a6aa24a090a969aa6d) (br 54 (k 4 7 0xc71d6b76528296a142254269b82b3c94d5) (k 8 19 0x55d6708127546298e681a9c51a06c72829ea771724288a5a48589aa9114b56d22921d2a829e8ea2aa9795669c852d5072a4a92d5253d6a87d334a0a5a6516f2f6aa45283a51d484a2285654b798eaaacf251a65fa5487b56b6121445414b53db4d945a65a87b54b3c979627b65554d50ea42b2a2f4cd928d32fd2a6ad6f7a55d6745cc749c968eaca90a4a93d6a90369d789eb24d319241cb50f29290a5a486aa52509d2955caa7a4a93d43dab69d08db274af334a09944b4ca456948797e69a1475654a49b6aaacf252ce9535496a425252d4ee224452d5b48a51f4aa0a7a3a955ca92a6ada72689)))))))
(br 129 (k 8 18 0x193472cca70ab53882a8255992af65c9c64cdc538a32c5053359649c93b2d5e29ccb5dc3c51d77b788f2ce6e2ae9ba3e1e4b4b324d4ed30becb94e414b5324d3bf819da77f4791534d23336de535236bcd7accb920a69dfc2ccce54a86c5a9c918d3a3a3e5e1869ddbc38afe4a9722a54353cbece5a4a8c554d48c91a828f33e456da61a7747af823ace4794f2fab85a99a5bd5f5feda3277a4e52dd4abc579362be5fc70a8a6ca72bcd397ecca4a8296e7c8aaaa5aa0a2aaaf4bd7f25b5fb6e545fd57af9113265f8b29aada2b3b25aa4aba4bcb19cdde6e4144f4b19695e4e956b315664a248296a55cc64e4e489155414b5b590550d0288cc498ab69d8c9a895556cb167d439cc5425ecbaee66d54b5416629cc8e1ec7) (br 109 (k 7 14 0x23d532929fd5c47a1c4788f32d53ababc6586956c955051e4553f3722a58439d4d371024eade37a6eb317c6b57c9ca3869966af9bcbc4a93a454b3478b323e6f170d3abac69991e9b859cdc9d93a5ea70934cca12cd5e8796b56c954bda64bd7659cbb4bc4fda6879525dcdcb7a7f4745d1ebf) (br 99 (br 101 (br 135 (k 6 14 0x27c7b0579cc2308633589a64c51551a0a6f25a92a2a5d1469299a82a049ca869fa832308d59444a55155197e66c4549) (k 8 19 0x29f0e142aa967879babc8f0d3a3afcc3898a2ad3a3dfc4b50957539c3ddc5797ebf8af4dcbf6cc7334d73a3dec9da82a495d49505455bb334a4a7721a3dbc0ea8f1a684afcda5ecae8ed9cada9a9196fa385f4ef0f5f58cb786f5793baf93e48e8f572de6693a2fca11425f99cd32466992c3da7d2a2548a48d1155d49d2951274ca34cbf524ea4288157547b2850cb5232ac49962bf6a88ec8d378acfc4f56796823d264fa866e6856b51e0a24d7e2cc9f55c9c4b4bf34d1257caf23d664162b17)) (k 7 13 0x5093f49a231514633a24254892755e324595c91548d6a8f10a4a9123990e3f9162e4a127cb54794c558951f54633a2e4797c4f91e8885f458d628e8b8fc4fa3d2624c6b51afc2c89d5c9922bc852748d4486745cbea708a9f49d2d5428888f1bcc92755eb3)) (br 97 (k 6 15 0xab354a707f29d566a972bf067b3a4e274cd454b1c8d4f0f1058ac5c047afe41d1d5eb3aae23ccf6f9793e4bd4e59cb929d7e2e62ed3) (br 95 (k 8 16 0x29d4745d3f267270ab1864e2ae6e5c9aa51cae11e5c957274dc57498894ce2e53a8c29c8f51a444392a5894e08742a3c653a89122e93ac45729daaaf0b93564e5351548e6e4562ebb14691926164a1168762489355b341a52333b26ad94665884d1c43947239785aa4aa11438b143671f42aa8f552ccca27c93168a162d551d892a84bbd9c2a93da3d54b3248870a33e8b33705f429125aa9d175c849a1d2f07e88a460dc575cd27372dea7a6e9fd1d1ed3) (k 8 14 0xc9414d52acada9e9fa2b3719a2060aa08b196905a3a2255992af22a538a31469fb392714657a9d2358893cc57756d1548e0a2233726ea766c3c4b48f5053d15f5b21f7744866992af27d662730f325058ac5c23c4fd315dd09479074755ede538aeaa2aaec468d1e59dbe6e19ca34bd574dc43b2eab92f4fe6e8f0878aa7e98a7c33843963674165aa7878af09d4f86f43acc5c9374cd66a7057ad50559a1f771325c992bcae25453db4a1e5854e2a73d9cc562ed3)))))))))
(br 127
(br 153
(k 7 14 0x24ca3a6233c6ca71624c4b35a99a21c932ac9f2cd3a162649ec53166444f6af19d4edb10ea68535354e989054251b5981fd6d772a33153487aee9b8c3b1eafd6d778b9ec928b9a97312be228499c57eb6a3a631b5faec53adc2a4ad2e4b34e91b535312cd76223310a6a1a36b35ab5c1ab3752e2292931878bb2ce2edf)
(br 163
(k 7 18 0x4251b40c6595f0525e6a8418c6bf2134b4dda1a98a12ad2644551b98d781aec20d4340d56a093d64a745590649a8648606a72062d3535cd035d8a12ad374992140d1b415624dcc94ee4c4251ba991b49a8681ddcaaa7a15e4ea262212681aee374d0ab36d4e416073f15340d555e5495360a14d5d93b4b4fe2331)
(br 158
(br 93 (br 145 (k 5 9 0x9d8c96597e32dbf5128b3913a49d2ca28ea15249936c76a96b030c3b2e96b195f05) (br 152 (k 4 7 0x5549d2bc5f96a6aa8b1b48505) (br 166 (k 4 10 0x1391115260a4e99aca9aa5ac6d21) (k 8 19 0x9ac6c49c5d2114b88a4a82a368ba0645ed20aaa13248d274cd355122368d334ad274b5324322228d9af731aa5fd8c6fa375314303138a4d8c532375320a5596a9340c6a23d37554d759d032186bc452746ca9c5d0328d6c9092549d0546d03ad97c4460a2a71749e8a929b44452146ec632caf4451249aa77711140d6a8d8b5a08a14457e126939af1b24e8dc5c4696b252c657a068dc460a2fd1111182aaa7d2d592b3)))) (br 83 (k 6 12 0x2cc818db9faee58d39a68bf4166240c9336cbe4dcab3250559c442cd315a92a6ac845260aa0a432516a142952d545638935996e6596152d3f2de0a5fc8c659ae6da46a584eace4f17) (k 8 19 0x66acc579172b6d232d3b2bd525ca129cd6ca0a6e35cdb5a99237cadc0e469d16626c492b457a64a92e539426b64dc5ad04c9207234e934415968193748cc94e98448d969d8c749d1b818b55053732481c8d3a0da6db2d0319291a74c24306dd556a9b82e597039199240c82a6e2be46cb2065ab7cdb2fd62570aba5a0a64a465b9b66b97e6b1694256a6485ac0e460c750acc9b2fcdb17e8da0a41552cb10591a4a8dee53942562751034fcaf4c60a5a89aa8aab1b6b53253a7f1562ad8e5f9b66f9055799a4dd4b207232e4c94ea248d9164899a2accb24a669aab32d417a74275664491d7f639b61ccaf22cb55f9ae93)))
(br 93
(br 178
(br 166 (k 2 3 0x11141551) (br 173 (br 89 (k 3 6 0x5fc45054951720b09) (k 7 19 0x8897e84a4a4262f6314c57ac67324c6fd4d0313a6d95e2bea62bec654cc659ca1418af49a0689044aa4938493a57864b190654e2e6a97e8189c578db15d4914cafb19092bc63a99092bd26818d445d0f42506448bf35e9224db65055e431ae81a0a84973879538b88b157091549d57caf4494484aa649a0640d3a5f1162a921445415793a6d)) (k 3 4 0x26aa0a4369)))
(br 183
(br 173 (k 7 19 0x13b0e62d9965f93621d4c2854e63a4e59d5518ea1a98fa1ed274ed53218af46ca232ea797f53d1973c9a0ca29354be96aaa836317e4d8b76ba4c39846218b749d064997ca2c0c92a7288945829b487a4282a0731192276a2c251b57e0a5facc81905b596e43ccd40d2141596979216f97f23) (k 5 13 0x40d5542454e1e81a36a0a436910e51561575555b5392a72584a428ba072317387a0731))
(br 188
(k 7 13 0x9aa8290da45e996a2a82b9a4281c8c87a4281cc54d11148e72a6a42a08a9c25414e54da29395054d4c511ca88ba22bf292b9aa7412ac5fae7239a92148d2f1428195249a2c91a2e5524e3face5b87b639036bc6c9aa2250a92a2c260a24cbf1425e95249b6d6a40c88afc81a230f29281a23052d5ab5b)
(br 193
(k 7 12 0x1354849aa7290a4a5a4b940cbf231b44d62e92a4281acc8796690a073153436d5318c589aa97d8c8d95e93121aa8a924d4283243034495525e9da8b0f40d21416622d4c92fc458aa84c156618e8b96e5390e57b2d2f15eb9afc43a5e90b7e475b)
(br 198 (k 7 16 0x5a492a43234c54d292a5a8243cbf2d505a9941b187d284d749a0643d4b504ab2d4a0c148642490ce5351ab49288c99cc5316e93a0c9340cbe4469a4850598888afcb523684c156640c935cca12dc54a728495ecb2e6bf37e475b) (br 203 (br 168 (k 4 5 0x46cb524c87b54669b717) (k 7 19 0x46d092829b96a878aad2525515352853743f42415372850f1a8b5284a246cbe36a62919d435e0a579b666a5e41525908853347d3579289276819054dd2343d96579be6dac421ece6b90f6da5e356429d)) (br 208 (k 6 12 0x13548d4d4c5212472529a2075598a422c749535311551b82a122d6a49679daa7094c68a5a482d2459a46cec266a2a659a46bf45e4b5b) (br 213 (k 7 14 0x59cd71aa486d2b317e3528a9a9445f2726d2423ec8c90a373111b1556336d09829096a8b328567929052866a89246988a926d126126a9293584a429ca62b1242c8a9aa48dba2a6a9d27298b2aaea9a247095068a43e6a5050f19a97c8e4b51) (br 218 (br 168 (k 5 12 0x11b1935f96b172a70f40c6d17eb32ce3588babccb43d7e66a5e90a07234c54d) (k 7 19 0x16907e2a6d2b302cb489c2ced29390caf95e351445f2726d21323237312c62a8c92ad0f8d86da14cd578af84a242bc99598be36a622a46d46c5557cdb2bd094489458531bf939a993988a4e5c8e4324b5222bf598b335925b3890a12896b90536e624d2c65261243e366108da0d5f659099d8bf20ccd2ad5e5ea06b10fa49a2e6a9414c56aa2a6a9d)) (k 7 16 0x40d2144463a2e939af1b26b0926aaf24287a2e17e8336e124851757850996c78da06b120624e964c5915891145d0f6d9555365e90a748db5e496a645cadd4c43398894191b4990fb992146f262a70f2fa06283255f5455a4da2b6c99bf17485032826bc6d6605ce04bd8bae7251aab48bd4ed1aa9c252140e4643d0398a9b51))))))))))
(k 6 15 0x16954d97232465faccdb15e5f8b9a877963cb4d8d3727491b7d966dc3c5ac84496b643d4b37e46275232fd671709fb2d816396e8b9671b28b03)))))
(br 135
(br 153 (k 7 13 0x4b444d05050a135e929cc445555f50d4b9c93953d4b6466a139326cecfb4c69cd4dba9a0a54d4b29ea5ce561576231520a8a9495751588cfc36caeab69ca936b8886f9a66bdad7757c9f20aa5adc65a5aa496a82b6e8331) (br 138 (br 129 (k 7 16 0x18f4b4fca5963390cab1331a8a7e2c76ba195da58c75b4b4b4b31a2969335891d4bd5c6aa55d3f5154b0ce54d56732f2da554c99cd9431d5197aba4beaa6bd7c55d4397a8aaeaaacf8c4cbf224be624bd394a9395899b3b27e5553b4fd439793750d4fb3a96b092fae99a4ec6f98f2f98c44b08ea4bd2a66844c8e8a18ea1cbd3b9892305) (br 107 (k 7 12 0xab34cc336c57b0230d7a2bd72ab85caf557988a12f4539725eb0e732f0b7595a66d8814bcdbb99862ed4230d7b172e2b2abaa292a4e4955c6aa0c3c4b432f257224be624e53130db73b0b92d4a198c149f8c3a1a9e5a4792e4a91525ee256530eaa25ea79c854973434dd3953e6b11) (br 109 (k 7 15 0xabcbd5f297531675e555a2a971702f4f264e758132ef3350993251e1f7165a6ab3b22eafaaea98adabe4648d5f54caa92b2f5e8b156c7f65a6a45cb79dce49c95732e4652d3fb8ad6516caafaa65456555cabb2e6a244b582d84bbada2ac9d0b52b8864e977372d29ccec4ed2d3faaac2ae8bfa6f536454b4ee6b1113f52e22545459a945978ab2767731) (k 8 17 0x66ced111654e65eabaa655e464c535888cd9daac9da6c50e5e26d622765097b51519234457ebb09babcbd9797eaf92f10367a98a7abd3f176bd918c0b52b1acb2f1732f6f2d4e766a286aacbcb2ae36d9d85ea0b7319b3b9888296ac7ae573594c8a46a1b095b4ec312c0ac7374c5434fe5e5a4b9c893fb3a0b55172a9a6e9dcd6225b5254c46053f5dd45bc8b6a77110d4b6a7765aaa632f08127cab57d53c7ae65e942302bbd555b50d53889799a8af444bd91d9e72d322e33676272b16248391866cecb397e66a0b1713958c8da6cb)))) (br 178 (k 6 12 0x1456a59d5053f26a96a8252d2f15edb2fc9db1ccb0b736ea64249d51b5c9697ed322303ad8a331ccb222d340eeebb) (k 8 18 0x9ba3cb7302af2d49d09b65c6b91ad24bd354ee629fb4c36ccb34eb69a8a334c6d9566b15f63a2ecb9192f4ee62df2624c55bcac0caaa5ea095531d3b36ccb9a8bf45c43aaedf2dcc3276c71176f96ecb0bf41a4a2fb6d039185ff2b2f60d895f497d7c5c996a4cd53b98844a3caf2a6445414bd064db7cb9946bf276c732c5051141443a5e5b98ea65252f49539505731b72d4ed1151b5c96a22a2a4ad322243c0c13ab3b5d464198e6592f6f92f4453b27705515a681cc412d69a3d0e36c6d943675fa066595765dbe196d3106db276df5b9b34ec5b95e5fb6ccb8b8bf52d2f16266a0b0363c8eb6bb05aa8e464d89f6582e6ce97c8d3f10a46a25a628345819350df34ca1c0e5eafa77310b745cc7519066593b4b4bf69a075b17ea5a5e2ae88a8657cbcbf335056995181c8d76a7))))
(br 139
(br 107 (br 138 (k 8 16 0x2f4d34144e8b32ec4a93ad32fd5e415265ea76b92faa88b2348f25cd1b1e4591a5426060b791426f84fabd734ed0a23c8521d6a2cd7ac92a424ac9a8dc4127771ec9f3555e556e6555355e86ad14ceaf54f5b5731a65a9926dcec5beaaced96a36917630cdb2ed7e13f4b4bd3d6986996e6dabc92af4698d34e976a15a92f30d9234e773928e9bab69da9e0c94166ea1a77632ded3aaa7a1925f98e69d553d53e7311) (k 8 16 0x284bf518c6a9aec28d76db26cc30bf5d95e93049a873d105a4d1c59d4b36e8e9ecdc5f8bf31aa62fd4649d6c2a4af5fa0a69ae4715da245d92661828546a1a0abb27ad3448bea70bf5d9be8dccc34d435d9262de57b1e8da5e2d4bf51926a9986444dabbad8db1775b53a677716b36e5a579a628cdb508a14b5114ec57d6950a7749494b927a6d946978db28c7f5092f8290e2851116d7e57d6d7617ebb4983f28d2f2bc30d732839356ede9389f24e973d5389cabc8d4b4a1169a48bf2d6b664e6e92972bb24c9ca964b4d35da9ea2236bf5bcaf37c509a69d15e4fa9c9316a9ba96648935fe4e66b3)) (br 105 (k 8 15 0x5d926af2c4bf1379e8bea70a7579375fd1d330a715e9d2c5665fddc1ad2a928be9b899599375144755e4d9869d90a9d5384ea6e59abd0e2f4af5b91b5fc544554714ebb2dd022fe6e2bd4f4ec8c13ab39e83f97e5793db493eb31b576172b1a3a6612a4d93ab927a9915f979b69eb244f7122e752cc943611731aea3792e6afac371165a2ada9d89aac49f54ec369043ac4bb579732057a9d997390b1cdd3baaac2a3a7a9ac462a16651a6eb11669d2ee46df) (br 109 (br 138 (k 6 11 0xbd52e8a37d332a54b2ee6e2a4912ee36bf26e4ea369aa7a2aaa5a75379c952b52aa979864bcaaa371d30ea22ab374d53d46e22c927ab2aaa2d6c305) (br 145 (k 6 12 0x37caf09a5796a23ea2408afb79399baec56c874ecaf5da742a28f2046195e9d4dd76a72829693a53d1c4d5052d55e5452d0c4a35794e4bf58d15be37e973d) (k 7 19 0x9b99282aec9d27a84ac42fc531cc932bcc35d94615ebb6f9454de7a2fe66267371761bd5ec926e47afd054493726edf0de5a8d6af1339bafc8617e57aec84ac46496a9d28847ac4a72f857aecb1274db5b0bb2beb64f5375f8af2fe6777145057d457f1b4dc9bebc979928ee857715e5f8af2fe8a29caf9bd6d761bea11099ead53a142df2dc5497abf588bf26e5fd6c4dd5e5fdde66b3))) (k 8 18 0x9e8871bc23cbfb18a639aa657a767bad89ea4b5b36aec50a229a841a964467b2d0a151a7b375d84ea6a88cf56a2228d5facc2df8ecf90e1543f1ad9f5f8ad97f6371d9fa58578c99da8c96a2216b5151676bb11a9db2e7b23032ed2a1598b35d884accbf166519e6b61bcb5d6d1a2ccbb24a8d0b350cf47913d5d966bf9196ab115328d435d962146b114b4f766cf95e9daee47470871ed762b69d2c5673304ca05662c457a22b35f8814f4b151c429aabf5d8b323c59946bfaf858a8458a8c51a0c2bca14457ebb0a158a76cb9184f93a5cacc9b2765c8d2bb5a851a7a9797ebb13a9b17e9eb2d9315))))
(br 111 (k 8 17 0x1474bd3b1665a92f5c8c79cc8c50463cbe469093156d3f27e98c74978c74a8ea4294b4b53da296b23a3a9c5a86b25a545ad5c5315e67a9cd14b591945594b58eac44465ea38ab9d9392f2b48b25cd556a23cb32746b0ce48a9c9785998f2faab3eb08b78d653cbf2229e7a66a0c554cdd8511b4961bc8a79ca841aca79cad234972b59182ce46b1445650b75c95654539a2a6f2f242669331d699512ab210aad1ca71646b978ec4beaaa692f9ca425106f97a429cd0d93151314fd15a3a8333) (br 145 (k 8 15 0x58abc57dfd5f29d3f162d317711f47b7947a2a6e2c4bb6196e274ab2e45153726d5ed30ed9b2a54f2f28e58d3b5dd5f14f4728f9f3794144561277471a7572b64ecc3a3d7d1e2ee6a93a49c5447ac4a709d24e2a4dc8f5894f4722a58847ac68f9f28e2bd7d5e4554154459ccd5d81bd06449465d9868f5894e4144de0da3338b12eca765d1e9e2df3d162a795c30e7aa728a4e96f514d5a8aec546de30767254b953c836acae0ae6ad4576156670943b66ca953c5453c9d4198669976558832984ea7b1526ebb4d8ab53d1e5ec7) (br 129 (br 107 (k 7 12 0x5c97b1529cb5a42c1aec2631582a7a11eabb4cc990a969311e34d26630875d86397689538c98a9bc2d48db24d32f2b497264c1464aaf1d8a96f1ab5f0d582abd7627f475ad4eb70bb8ea368aa221a648c54bb82b0c18e9bd549bd35214e482cc62a0c94c62b21a888ac14a35d95f4552149e7b3b) (k 8 17 0x22b47504bb977a3962a0b4c648b10ce6f61ca3ddcc3156a2a1da6136ab5dd4d2ce6e04ca0e2aa3a7a59962d35b89b857c551db7a86d353cbc5588eac4b5a62bb5b8af23d3f2cca761c9c5d8b5a225bb4cb528aa6c142be5708d3a5ab262a5acb75046991298c467a44490a368ea255b20a978a72ee3a88cc4554515f44a90b69699422a56a5a420d5e8daa45bae60a274b54859315a382a5931505aaee3a82a22498c98aabe415676995f9d94134e5e4558747a78892ccc1b2abeacabbabea6a725553da3ac282c54a3a2a4565f1b0578714e9a7552cb4d4e62a4554d9ec466e4c4b34f64ec7)) (k 7 12 0x13726f471572ee5ea7a8e4f54d51d334fc2a6c288c54379bafc828bf4fe8e17f4d0a95fd85318ac9c97a6e93a8e263274bc59962a3cde2a9984550737107275dadc969771359ed35315d889a3a7e255254d6662c25ea233752c4492264c162ad7))))))))
(br 146
(br 133
(br 103
(br 90 (k 8 17 0x3246f6baacdb2ed4f28cbf29ca88a9ac9516353d455724f6724e6121926dd444d1d5414f69237c59d5f1e414db4851757463d270253d4126e59d5ee655d4143cdf31d37b29dc4f962595163fd1b4ddb629d468514347a9620ca35387fa2cbb46dae599099bcec2ad1b6069298ab22fb494e505236639371ada8abc5d395c46926721425411599b98e4db28ab28cad1946914685246a21ae6f903531ae93c6d379e9091a5632d116a79ae9b8ff4184ab5d37559371acab46d460ea9f22c3aa2a9128d66af) (br 74 (k 6 16 0x35c44973050a337cdc82c8c26f0f474d727c89578af488d729d1626dbe5198eab143525391a443cc46b35d5e51a0c548fe63a76518a928d968d31a8da7a65946bf) (br 86 (k 7 12 0x29c8f36cab0b91a509468ac9b70548d1e4b53b4c8d726556bb01ca1cab5da44a99514b5094ee6e48cc9479498d956a311b3a88f3fcb93092d19eca3267aa91092a4b9828814dcff2e506204831d4551366b8d68509b42aa4a726442a8d92af) (br 58 (k 5 10 0x8b23c9126483035a6ccb4891e4c835a6cd732d52c91fe32e4664a342148fa4996bf) (br 54 (k 6 10 0x16251afc830d2849324498e6f93d224b32acdf5c89c8776b9733d18489548a9264891324298eb9425628d) (br 50 (k 6 12 0x20aa92e49920c54972c9115225524f94ebf09a44862309226f8510d6599ae8d8a2daa624d26261225528d) (k 8 18 0xbb22c2cd92a331c2c46a1eb1ab282a12912664892e48a424829733d634d2a9196828d26113d2c8e230a4425b955957d26e41d048a8f61e288b1828b92a4b11851a0c68b91263a8c9f36c9906f27d126b8d74cabc18f054d932b911e6b890c55364571a3baa5922c49f1728a96244aa49111e8da8d7e851124c9068286babca9648ff5f896a3633932a92148b13e5595240a448d896acca730d0255a8c4248b53a6e59b1c65a86df46934599625589b9028d956479632d1224795658b2c6491e55ced462e4b12adbe29c8f2cd8e20d5e551064547a28a0a11e63a8c4cae4a9648b92c4a711ea35f88d886a9154611625399c1733d184b1549cc2c25ca0b3d224612c5524c9fc548c2851528b1365595291102558bf23c4f29cd22d8612c50a4dcab9d93721c9129d96a31625c87f55b7c2654ea18854ee6e59b1d1a5d)))))))
(br 138
(br 156 (k 7 14 0x266ff099cdd7751d574f5fe4f4d352d3b63961595556f8aaafd4353e1f5328e6b9fe6385fa9fad4c4b36694748db6c18b53267b710c734d7e5899aa5a7a4ddb7170df5c955a98d36394755941555ff21) (br 100 (k 7 12 0x342baada54f135f52c2d4bd24499d0853e8f9952d91b2d54b28db9ba8ea58ca51d893a94b4856a18b4295e50d95572afa197d453d15eabaa259da9b29832c789242b7a96abdf55124365429534dcab46d7b4105fa14b51325eb6e825054f97a7699a7b71) (k 8 18 0x1551e41fe9f24cab698bf6f976bd10f20c795e8cacd0ff5fa46559be9112230aa2908ab988d69522eca933cc89345cb3a2e6b9b6bae66825546ba5475196aaaba8524d654ecb5c493d1b6d28b331cdb1ae951d4852d732635575d79233275117722b6cb2c7734ef1341b8855a1e9b85d1d6aacb4eccd2d4aeea662254b2afcb590aa450966214cd6044299aa15f8bf29c5f94e850a742cc52108f579429da55a62bd5717e2c8d6a1a428521ecd6da646f9a66baa22cb555f50a115514a96a2fcab52c5557a9dd9cb59882d4abbe97a126b52acbdb2d54d352e42b9)))
(br 145
(k 8 17 0xb3afd5717255a9c5597214669977674794e55ca757b2c59d7e598a1b0b594153d2a296d9c9cd7498a862a28ed9e82564cd9c943aec3d96abb1c5797aab98f54c9c8eaaa9398e976c76585f91e53b2d57b3cdcb798ea79579bcbc2ed4e438bb2f6ce9b95758cb3c3cabc6d962f432d0f8731ec0acf3711f576990f55cc921eab97664d04a1cbd314f465a8650f02abce58eff17615ecb2fe1e53a5edb18b5856f2e43da9d571fe5c9df1e0f644a9d4311ebf45823cab2e68ec398c5c90e8b11e5c9fe77d1865286a70abacb2282a7acb02317ee6a1afd8e53cbf194736d85ea9eb9ab62f847e2d5b5cd9753c4765857a9ea5ac68f11cb95fd1c50d4f5055b6595b43e5a872863be1c5cd635f8b6d1cff65b1c20c8fa1d5ea624d85564db17247ae663afef6df)
(br 89
(k 8 16 0x13757857cdd1b2e45ca9da7171375794f2726e2b33723da693a5e55afcc326e97b1c49cab5383d8fe4395251922ad578af95f1d19c49c6f4dd1abb1d58ecb046b258e6595624caf2f57e55d8721cc7698639768d17657954469946d1525d9d41a8a2b52b45aef48da4faf4c6822b2d324f850d33fab6bfd4c69a4f679bbfc26d76539263f8f230922698ac9325c88b3d59461548a914e4f84d184e24f565549232d1523bcec2e976a11924093eaf5a8935446136850ad53137abba62af24cea34d4b49c12aec9315e499ac5d91a5a952db21d5a2633349d1b0ead31b65fabc9caed7ad7)
(br 68
(br 187 (k 6 9 0x1635f9fe4de1ecb196c708d648ea26d5153d4b4be1edf26edb0af878b92adbe4b4ab43d8e4dd1b6d93743dff31) (br 194 (k 6 11 0x2848f0a8d0e1e2128647ea45861e5918120f5231d59108b290ac3470992fca14297ac92c31d1494697a20b49577521428525430a3482b3442234852f4b232cc737e3b31) (br 201 (k 7 14 0x6d9fe2f52db3afc2fe8e12db39b747879fea9a3693a76cb1476fa1e979b67fd0c0e64797e43b2ece938bfa98cb639ff370635fa6e828a74dda632ca32acaf1466fafc50ca365b1ca9bfca0aa6a4b4cdb878cd2f5222e4a1196af2f451a35921b6bf31e3b5b) (br 208 (k 7 12 0x26e2a751566861e4612146d2f51f0f2c250d062f51f4717a910af264bf2850a5eb2463c747f9be26f55715a966d3e4bcff24230a341e9b4bd3357649d4b2cea4d7c2f6aae2a3e8e17b6757430b12a889349879474de3b31) (k 8 16 0x334156a98792745c8729d4628ccd2555ecb051ae6cb878b25063a64b1c414bf41922173435cd5312a42a8e1e2e4bd23592df0c97fac29bb6c65887b1cab2e54e23c9120d7e285a9324aed566ed32dab09fe11b2dac9b651d61476a64b642695ad17b7547692474a1ae890aa7892aa46ae482d645ecb4c4abb49a88932e4990cb36d525ca928d242a48d35caf4c4aeaaeb376a32abad8415285255752f53bb3951a9a4389172a8a5a24abbb9242aeea563311054297a2a6939d48bea450a86218786dc3c9622e6b285062f52231e3a1325e95e50a15920cd5d8eb7f6a458aa35525f632cea4c3d1d98ef41470f21ca73fccd10a66abd961635cd96a9c3d1d3258e3fcc92a35513ba4d8dbe4bd3b0ffb3cdda63fd4354d376d82e7896597a2f65a9dd9c9ba4e7fd4c4297a9da5b212b231eeabed2663af)))))
(br 54 (k 7 15 0xa315ecb26ed3272df0d69ca8647b1c5c98ed7172ac85d95e57537699b70f4bc65a5ec7046b0a992f4b94e65a4b6922bc61c7b5c50bfea213b54a34bd0bd5795b513a846ae4a908d4b5525c932908afa88f3591be639b64dd3b7fce56331) (br 47 (k 8 17 0x5fb7c51b6c5fb4ccb1a63591e25b1c69956538b94f55e63b5c6394f5d99a65899334bd2544b5724b6b2251022e9b67f90c5e99a39272a4ab2969343357eb78df968569bf2dac95caaa9637ee6cea5a6b1be7fa4c0450a6697abba888ed24cb4ed054b49c8bd3ca5a8291b5108520572248f2ace84c22fcff31cd32e429cbf31cff659a66fa144cab450a546f98e65b345c942468b23c99abd588bf162a92bcdf17661b1ceb31) (br 61 (br 187 (k 5 9 0x9da37531ae6f9b665d8c6bac6932aea5a37430a76fa8c8798e9794f43d2f6f94324dae43dff31) (br 194 (k 6 10 0x5a92a5e95a8f26e8ba84c0a3ab8a42acd9c659b7430fe30883538af49b5c468c74bcdf36cff5892dda95954ea23ff1b31) (br 201 (k 6 11 0xbf063d0d1787b2ca325e8ba1edf36c5fb4c87a96a998e6f86b69a863fd26d71417f8659ff434cd4b878d39791d35cff342a8d74a8d4e6f31) (k 8 16 0x2c22b573b2965da9349c8b5334912b6b26129284981ac9735119256a7224daea1cf4ac9729ca3a56ac45f996539b62d4bd2b51e4dd17508cb31e8654c9337cc72a639a1ed36bef44994628d4e2d4cd1c99d50d2d5745ed940d16c9a28c912a4bd334c20a142abcd33a8c95c5391d4953367a1a70f1d51d588d41fc6b268d3142af2a4df1524ab1c9ce34ea52442ce509564569d4c258d399e93737d5731c871b71758944caa0a8eaa697ab24eccb2f47fab3513a8b95252d6d472195acb12a4d449a2f52d524c22e4659b6a721c87a5ec72ce4cd4b5451da9959aecdd6235cff2bab8a92a0c3f1b310a594f2f1ff432baa9cdea224c28d4f432869d9ac9de349a2e49329c66ab4a3308d7254ad335719e8a1c3cad475620cd4c8923cab25cd445699a391595a93b4b4cb3c97a6695a469841bfb95cb52acac663a1)))) (k 7 13 0x2bb3952463682e4aba52d379c8a932cc73fe92ac9d44ed2d9c952c493b475c9a4984124395647917aa4ae4c3a13067f9855f56d2fb5d485899c983272ff0851a89a418ea790a4be95a3a9644a8e44b4f21c8b6b2254ad23572b1)))))))))
(br 127
(br 138
(br 102 (k 7 12 0x10f48cc8aab511224ad052114f5892a43ccb1a7951a76550887dc469d956a284651c4b524495a084092b890b1664f240881244cb65aace46905fa3d6750e8255d21d293b5c6aa50a6427c91a0abe91a1e32c43e82db2fee231cbf9ca42a9) (br 94 (k 7 15 0x4f976aab4cab2aa4f922bf43c1b73726cb32eea604acdd3f69d4d962aadb32e862a6db5c4aac86669d8c1aceb191ce4690b2d55a507b7d145a691a3665ae4137531142cd43a9d449cdc5b6978a75f842b6c665a14e6aa6b967334ee42c9) (br 74 (k 6 14 0x15ebf33c50b1c51d0f35da96e575a08a0a1e6be66e298a42a90b12d5814edb64eda65f43aa8f4111597390db46d5e244d79d891aa5396593729cd72fccb22e24162d327323bea36b9) (br 58 (k 7 15 0x2d52314e3c923548595092226e87ae2db2ed3b5052334d6b3918e5d869a1edb4ecb29a6a0a77215a94148d0f54e64890a15fa623ca726da4254a6436d5e9d85053791a8699afd2f16adb4285ab6c6dafd3d9c8479aedb4ccb334e42c9) (br 54 (k 4 7 0x264b117e87aa4b91325c95265144a1) (br 50 (k 6 10 0x810f21262eb6d03392e4a92845d85d50d3346cd35f9515065e25d3390897126a92244f912c9265b685) (br 46 (k 6 10 0x578bf225a63ca649117e3caa4a115e5ba42488bf2dd324e5524e48750b24508c0852af247572473b9c8a733c90a833b55d92b5) (k 8 19 0x2fd2653962792726117271244a10b399a86126b0a04a96d8b1285a7650539e6725c9022d0f491899aeccb172d31235d9a7951769999669915655f859da65dce46926465aa4b95893734d0f5143c96532d3bc48b26493222d54cca724feca66539b3b22a296735f124e445aad0455533810cb29ece479aeaadc4192895955e5d94e5896b511522a56b616d95350d5548c91d05319784e6aa25d1e6bb6d3b1419db2e4285141d68a12e482c88f24e4791a4992e5625053197a424e499325b655))))))))
(br 103
(k 8 16 0x213535cc5dd245b1dc932bc4c57e4266e4de1ec5887d247724d576bccc3b95eab1265790555d492be66b30c92fd37192a4c15b687d0c57898c9c57916488af54c3d3f0c957c5e865db2c49887d5d7621357598bb29cb35790922cdf4fcaf105579775120b3d65c8c325b658a6e4de124cd3d9192a426433b24615b3d184b129e9d9964995ac5aecb54785498e64a6cbf36c64b2e861970f484bb988bb31caf15eb5598bb282a94edaf1b)
(br 93 (br 152 (k 5 9 0x4ecdb4dd2349c5f9669bccc55f3265ab2a496b5108791a670f046b4cb55f6431b) (br 145 (br 153 (k 2 2 0x28553) (br 158 (k 4 6 0x8d2b450c6c234b5a88c9a2c5d39) (k 7 19 0x1054bc9c972a9ac4612ae84aba4ed57b0a24267025e939424cb24d5d2f51a2ce9ba36ae234c2b993726f73a99354bd1b5cd448b9164bd05272bf4dd42e0884b34bf41567ab2a2555579ba5ea2a77a11375cd3bd79594e497d473a45d53aa92f505734eecf972a29ca76a0e342a2b0c5d095c68a5466a45e729d9515165f8312f506ce5169e28a9dace97c24b3c5d1b416b76f))) (br 89 (k 6 12 0x424d332c4deb649d6156d49505218286392f0534c69cde133b153a0a8a16b05157adaef419ec6c16b050934696b418da6e97d444de0a5ea3733) (br 173 (k 8 19 0xa71b6bf11ba4aae2d97a9d926d7272648b6a11a68f276979b64dd4f32e1e8b8d753e36142bf999ec87a5ea3a4e90a0a8b9960f70545e764f6378512635e66415a62863636d0f45c6bc6d333d8644dda635cbf22cdb9993b45d1b4ccf6272668d96e478a618c4f36d7b6992658c9332c9db4d1b4ccf6350d745e76414d345d9635ca76d9495ccbd24ccb8d90c659a621355284d79984bcccd332e1e284cb8d97c5cc9787a4e999969d89790a2e286366d18e2fca76d88d659a62a290a135526aa1998d362cc71a7672863689) (k 3 5 0x4dd7e6bccd1b))))) (k 8 19 0x2cd092dc6dafcab35c84a7ed348c599b71b0ad59a7e919239c8b336d631396590fc1865ac6d32ccdf359272316387c6ea226cab10f4f646cb21f4321e56c6c84ceede10569accdb5dd3bb29595c5894e41428296b09878b2b8932ac9722e509aa959264ea1966dc3e7351ad8849318793791a7ed346c69adc2b709415a6b321287a6edb21edf99843d2145db631e76558d331e3665d6c50d3387cc53fa3ac49fa7a988cb2ccb94f6469d89fac73d6d850e4eb1b6d314fc5cdb63997e8e13f5ad54549312cdb7052dcbf35d2343e66a7))))
(br 141 (br 135 (k 7 12 0x48cbb615371775b4fc1c56264a7e9bd1c65a7e5fa6e989474dd315db6c91a7e4fa62262bf32db7330974dcb7ada6698b5c58d96a4ae631aa8d252d2bc7708a15347b1b2ca0cde865256b57d594d4b8ab29aa9341988c6d245dd445496c5d9dca0cb428cbba889aaf4cdaecf) (k 8 17 0xa12f4af2cc416b66d4f54712d292851655926546235592e4995d82d65b3d18552132a32a702166b5326764dd5ecf0bd64ac25cc548b95a8e847a6e5457e2bd67172dc64da16356698b5d275d8c92aea08a9a4a4284a346ba86b52542c4a4ab5764a95e2ae59d24c94256b5112a2aec962549a88a08e2c95aa138d1969388f4c66e5f93b6be0d9e04ba3c77a1afea784ba3e6e5a97e4dd8b15ea7d4c82a829bd0c57a8daecf0516b2b18b865cdd6e2fd3750d9f234fe8e23b3720a5fa3a5993b98b3cd799847967415453104ab337d5d68250523b8a62a9286b8ace59a629922e6796a6b86ba14b5a0b262adb)) (br 145 (br 111 (k 7 13 0x55afd4332c21cc75f8c753e8631d96bb2baa9a245dae64b69e1ae864184597263ac59747196558c75daf69a88b2dc6331d7ba3a9c5d94e36d97330a750e7244b125cc543165f0dc4b50d3565b3c9695e564b92969a8c751686273819baeea24dc5653752eb6bfaeede172cb4dcbf26ea1aee8e197391d4ad2b69ba86bb9e8c591ecb15e39a7743162b3679612cc6da765dce46917e6d96a5eb249eae62b17) (k 8 15 0x5da7e669152c53d578bb33caf518bb56d1533f328f0a5aaf5ba29cc2268e9ea2a67a049f9a78b1618adf467a76514a9564bd4e5874ed765ed1558cbd4eda64f67f3711215e5b94eb954c658f6c7196ab0c7a8ac255a8aa9d6d6229e8f112a708718e8ebf32c11e852bcbd43996414cb64d45761965b92d53ae4ab998c4ac29c9738132cbd8a8a70b3a6d31adcb4addcd570a757858ce4c996d0c4b57651956bf0af2a57251902234ad55b2d9e17aab942bf0a11ad315fd145faac8128e2fcbd8a9155da3c558b1a2ab11d55116cc947902cb08f5daa299d3db70f)) (br 147 (k 6 14 0x52c27ac94159e8ab2c5db5c2c6b69ea2a4b55f414acd2d1540a86db22a0ab2ed4ba1b3d866f89ba124de864d666cf659370a2d6d4b6b8ab5f996cf4c4b11ae6593732d9e98ccd472a69bc55b70f) (br 135 (br 105 (k 6 10 0x12f4154f50c2ee82a8a0a8925e163475468731263332733f28e9f93799933ada9c45e82988c7d06a6324b9625714c65e6da6715) (k 8 14 0x1572f4d5310d7a48d75794326ea1c165acf4548a8639775118f6555c5b163a1cb4a197655abd9ec32625ea5a8ab7c56c97a39768ba2a5cc4dd45398be55a8cc31be56992325155cade2bd514b53f9b91da2d0c595155494611a9bd06876327ea0a2e2bc96a7f372e56f516875b6784e51a5696e648b92a284cde0a2e4ab9ab3d1599b2c51d37a9a7e1416597aabd1e6222e8ed1458d73a3cdc13f96d1d37a0a5f53057a3a5eab8ee4baaeb61535ce6e0e75318c9720d7e28daf5b4c5764c484a6a97ac66614659d3f576c6b99674753f35e673722ea0a67450b537c83b194699aac9ba92ab8ab65d2c2b696cfd4b4cdae0eeaf5cd572c29ccb5559b8952d57f53678994c4a90549075bb195b5198617f8f55ea741296a8b02b8ac29cc5e2adb)) (k 8 18 0x276a331c28b5b51c9695ecf45676bb15e2b25c9932d58cafada8e4b4c92bd9e8a95b12a51aca649578297762c9ba58c99db3c2a95e09b1d59256d44672bd2d4ed9e3d92d41566bb08564c5596df27a9fa8e515531733b8a81bd354f4b95dacc6393b5cc55aed32b667a2a4f4bb25a2d8eacf25aa5d15154084fd59a0afa2c65aaf91534e974515ba2cece62bca32ec5fb7c8aabe5fa5b7b5cc586b68ab176327a8a858a8c9737cbb456c2c5d2ca2a2b7d29743478b30cfc19be22a679af831cd46d9d2c54561adcfc2ecb1ada2a9fdec566976b316b3dccd306fd6541584b1ad862559c0ae75ba8a8e56d818ad8c595815cc818aa8e2bd9e27365284bd5dd0c9ea8e58eb61af418acee6edb)))))))
(br 152
(br 133
(br 155
(br 107 (k 8 19 0x87dccaac452d32ab4a4e224b9da4b95e89d28fb55465a46d0f1fc8531c8aa5aaaab2a6b4e2234d1b1a74b9dd9cb4869952894a90a6a849234955a955354722d49a10a9d309a5554d5d0854ad45496a56dd4d5bc975355275f51d554eaa890f82d245d515356e62bd2742927499694e57a2f2d0c6d1d49d51a494b342a6cbd599dd742d6b24552d43e964550e15eb56d92782c0c999395a55588889564db27505968d0d553993aa353) (br 103 (k 7 15 0x13f54c4a95a43d1b549275452346d0a0f241c3d052ad5e4cca350c56aad234e87f54d762bc85234ad2e455a745fa0abbdcb2c879055d8b54bcdb4155357dcc938b51d4ad43e364fd392751b52e3b492aa24a725249fae6a4d661e526365f4db8ecb4a6863e1d995d52db389d2be9243c5a95a55acda3139bea3ac2a2b434ce7f11346a090f45555476bab3aa73b) (br 99 (k 7 16 0x9f17e5894f0f2931d1394770a6aa2abaaaa2ed0f0d38aaa296a4747476ce16767bd8aeaa296e1c82ded27a9955474c1ab33911d56511a1c3cd34b67e2eb792eaacd754141692cb1052262a91a5a15e97d557f3a9053352f22293dfd475d94b16a88aaa8acbe7231693a3ca334cab1562f1a63b11c530ea5f1563da9c97a2a4b5022bd2d88a6c93a22a0b2e1f03) (br 105 (k 7 13 0x56aab035754922296a76a486dab2775788aa7d961ecab27442a24bb36d1e654655d4952d51553c3c30aa26694f21d791850aba92a5a94736c1fd5ba990f27ece9fc462a4b4b958afcaaaea5a97e1765d54ba3a5ea0c0c32aa0da4992e68e87dcc97a973b8a89d0a15e93b152b45fa148a93ab588a46ff) (k 8 18 0x127575672a349142414ab5384fa7ea349ccd1233a906a393f8eabd1b20a46f0e46cfebb5f975564c1ae6998a723d3651d1d5073e1b8a739aee266bad05775ce4f672cec1decaaa0b4914e0ce6614ea3c18a623ce62ea6ad66873f879271530f24e3fa1ebb7fb2c56a7229f472b2af22b410ab8a8f6a7879595d4a92edff030a32b4a92ec4bc7b32c8f81b46c194626ccb99abc870bb3492a97a7e1e0a165966af9388a967275382ed5588ad52f1765ab0699c3c4e4a95ac55fe46d0f0b126c9323d2aada5e87abc97aed7edb)))))
(br 89
(k 8 17 0x14eb515f050b9a5a822ab4b4f521565a682b5c6bafc29cab659392ecb5819035252d32caf27ca4996bb2b5396797e40ccb0ea5596a5fce58e1749f264ad0d5bfa925399c2069d2b6c252d72a4aa6532831b6bc9c1418de3cbd2936b565116b85597f1116a82abd3b6785c9568db3ca734c48d769ca86c7819b72f25e5fa4e0b5aa91acf2fcc740ccb3a85aa0a55b3caf2fe3a2bccb34cbf4f8cb34d5b3f08f3cab256d592c8d75c8bb2bd7e5545ac568218e4ec546b9724398eb56993917a5aaecad0ee6397e5e9967535646ff)
(br 107
(br 105 (k 7 15 0x4853b56d5352c8297ea48aad4cc79086d8896131c9d12447a249eace90ae5398ad1c81a765a85593ebd285331733b40e2aa49334ee22ff09d584ff5e429e06b98a8ff54e434f282beab25d4bb454b57fc6c256ce5fab23fd59a794f8d959416770f1475e973578ff5652146e923fcaad6676273154f6232f) (br 150 (k 6 13 0x27b210d55f9b68296a2a46a9525e95aab414b590d1c6853da3c451b20a6d96a308d5415124ea7b27292aaa72a8ab68d97d415112fe86416770f) (br 130 (k 6 12 0x5f5b555692a5d1c2ecc72e4ad2d68f211bf4f2970f15e2bd3b90cbc2bd3b40c49b491216b035c943150acb06a6c84db54d5e508b930cc72d60727) (br 135 (k 7 17 0x133713545ae8699aaa938c3a7aa2a0d9c49d564de7caea0640ecf832925e58d8894993d645e8a93c863c0ca12f63aa48c78da4e23b0335d2c2976b342a196ba5c7606a4ab2286afaaaa4d9d5b4cd7588a1c93a96505595c55b2e549a191152666b1986bf15e88ace1ff494e54bb995b5cd67b18ccade7fd7571526862a4a4aceaca75872f13a6797e545754557626cbf5a95edb) (k 8 16 0x49d1b4545264e8e9672f62a31ca124c6ad241aa890e5494e53a5daf696ab07b4193355903284bd52527a59634cd033fc93d2d15cd93b51d2717a93d2f0e0ff37e06429425ea934b51efa4e5792e44a972511fecf2962e5117f9eee64bd2707b33d0693aeaa4d2ed21cd3350ca5a0ebe40c4ea9a9ed3d2f15367c9d1d14319d6fb4832508a240c922c95315a0ad45d9be12624e9355a544cb54b557824d2aaddcc3b509555a4b52832747461a831ba482c90aaaa82af292b55e883286531764cd5e932a6c19875546e22bf)))))
(br 101
(br 147 (k 8 16 0x59ccd36c2e4d531cffaa8b946cffcd8ffc38a72f515b9858d553d456d2564c746cffa0afc2c4c7a088327e2a6a95aab30a2ad71524564ffa0d9ccd04f504bd4e9fedbaa8adc0d7162cb0d3d4950440d71a3a9ea49d6ea59daa51e2b0f2822569a9e8ea1d4b4a72589b69ea429d6ac2fcc7b3a429ed8c54cbf2aeb26da42afaa90f284ab6ac8c568fa5e8bb43daa14f5942a832d0d52b68ea694d27a7a2ce8f126acafeb3aac968f21c926acb1e8218e354abb49734724cdb8a8ab31d4f05) (br 99 (k 8 19 0xc5ae72350ca8a7296a22354ab4152d1c92d4142fc8d4e2153969a8234d051645593aa92e5398ad1d1b16757d5da8955a08c9aa269e2d6b2cf63163b3e8cb3dccb3d6cb1dec5391a29d0255c0c82d268e1124ea3a91a54755d4d54568661575356362baa330aa3ac4cd564d35ed49416770f15f49ac6b4a8621515a084fa54d5215150cd88d8c399aa42aea8ad0e1e21e859691569cfc2ae2a5f8bac54bf8790f2ee3690881ce4a0a870f2ee46ff) (br 163 (k 8 18 0xee53a8c672bccd34c0ec635ecdb4785e90a578b15495669a3cce23cde274d32ec5c9aaaf2388d34cab36c4e9566a9b6af3b8b90f2b126ca12aca934cbb2b266a0a6dabcfe254254853c9a646a748122aa1aac59e2a5eae53e34caf30c4fae43b99a57aac5db557e274234bf2f912d52ad4f0f1a62e57a246392f4d35052a48d2142923475753a88f15aab7148115a66962d35060a0b112489b4a3cab0f2559429d21f3915687ae62a112ab23a5fa476153b7c50e1e6985ca7a9cb4c41aac9f85c952b1b3c3c5495ebf36e2a1554a9558ab4e42ff) (k 8 18 0x5fb7c40e9e91a36416770f11e5f99e6fa7b3f17eff0a9214ce4e9a65d89d23cab2e51b4f90f112a334ccd2ed7e13a51976ada470f1564ecfd9e276a9a3c9d2045fae4ab6f85fb4c87a465faa4df2edfe34c274d32ed1e565414fc3c5c93a55b7c37e1e69a465f976ff1bd9c2fe1e679fe0bb4797f0f176cf0b923d5f87b7c6f976ffb391c1a73fb38af2fc46d3e2acd55fd9e1e1dc9d11c91ae4ab6f90f4fd237fe1c156af33cbf87850d3e3f8672ed9f0f0a9214cd34cbb87abebfb38819a65dd9d877f8bf6f95c15e5d95a810d3aca7450a0a58896aa4af2ecded519a4e9aaab8789d2cebbabeab6f85db557e43d2148cab2fdfea717e50c428eaaaa0a53c8dbe13ebf33e7e1763aaab2350dfe87))))
(br 95
(k 8 17 0x2bca329e1eb90a75ccbd5317356e8e4467e97b1c63c6c56c764a9069388797624da4588da3e8af1b52a96ce5590a756d5e509514f65a9911da8d25aa0af6aa2a4550a4aa644295e2165a8710a3e92ab109551af57229c4394e832924394eb3a7f1d31e96a9248e230f0934c962888b93eaed5610a3e96b2d0de259274912651a471163b7c5d8a71068797773578699524aab653dcd67508a1a2ca1a7cc714387e642bd4e63e3d851737b11ba5d4c6396b671724696ad388853942955d430aa35515ed5a48a112a448f2226aaaf2d57aff12aa490651d6729c54d3388a93277f9278db6c27e2216a3ac443f16c879dc8546d5224f495d927518d546cada932716a51cfe5acf)
(br 161
(k 8 19 0x3989fad4b10656aabc9d585163556151896a7697ad556a713f458a72c4ab8793651d9c4d95697ddc485712e753a3867c388719ece2477743d673b8a99164d9464553f471dc5ed9d061728948c5a956cf53b7c4790623d565788953820a835c89d55a9c97a3d9f0322291854936a4c3d23b3897c3d4b48dbe57aee43e8eff0df2bd1ea79678788aae68e43caf11691d1d0648d4e53d7781aec51ca759dbea7a7e97a362d5fedb03bd9c2761e5195ea75dd9ec30755d515879425a915a0a5a9190f4bcdf3fd2321e9195640d6acf16a5d55da0c554e14eb3a06a4c3d3f0c322c6f87956a0a472f0792c61eff2384dc3d2f136df0a72e622a4bfc2ee1e96c0ca62d2a091a5aa54b910f2d4ab678f6a73586f99e2ea8abfc814dc3d2d1bf233b8879265aa46df33d1ec7)
(br 83 (br 167 (k 6 10 0x66962246d55a8830f64fad572df043cf6b515b236fbfc284b56faec2e61e93b0c998aca0e066d94640caf91a823554982b3cb0a5ed3) (br 185 (k 6 14 0x6fd1ccf19e69c3c6acbc679872718e6dbfc82a2a6a82b55641b7cff2ec97a1ecf19ec336c63a5ed3e394733c67abe91a670f18e6aa1f2f49c5a95687a46ffd19474ed4b4bd273fe9367) (br 191 (k 7 15 0xd31a75b081aac8b28d5b6f9764fd2f56d8630a49cfd4b57d3337d2f699fe6d97c619766d9ff2310521ea39075b6f95e7f851b7cff48d7620d5b699b6890c340e7e9da46bb94b414ab22a4fe22ada46a5c3c87b7ece4cebe2069dd9e5e40d234cdfecf) (br 197 (k 7 18 0x4ed2f21e3a95a41a0615944666ab66d8740d5f04e9ed6a56a8c83b3b7cb3bfc4cd636f9febb2b233883234b5415463d93b4d89db1c9d55b3c48d2f8798e25e88c3caf67a2ac324e979fedb2ce91840d4987d9cbe4fd2351d8ed3) (br 203 (k 7 14 0xc334c6f92748ca6da93b4547b35936c71a66d99e4cdbf7d30a5cab21bf0f5494748f1e5097a2d3556150596a77611466f97663986d50a981a46ff24651843f46a358d236f8df24d5e8190343cdf207237f92340c931d51d639863fdb6225154bda75b) (br 209 (k 7 16 0x21e5a9a6c7584ab18669a84bd524414b563975be905b0cb433efb9b0c337c7b28c9b63aa4939115858ebed644ff4e28dbe4d9565d92363986d50ab2d559818c691bfc2245597c7b6f8837f893a0c55ab451a5f0f4759e619b64bda75b) (k 8 17 0xdf246c72acd5149baa9a33ed77d12351d3bdad84ff06766ca93576a3fcd5b69425e8cf1ee5a37cc333cff9d8cf1ecd53fe926b0c333d2d878ff468de274cd558df3fd232ecdb5aa6c23d2f37ca367887ccd234ecf68321e93851a4621e070f1d481a0cad6f89320cab48d837f897d8c2be1e3c9062756a82a8c59e232312787a3a31cb551851c9d070367897b3d15618a0bfdb6224c74bda75b0cf5c95649d4b4452d5258e6a8df1ed6bbe8ab22ccf31c28d9ec336cd3359fe25e9db3c7b41893c3c40e1e5695641b7c4195691b06ff09fb556121e8eb1d4655b3cc31fedb11263a5ed3adf1c33ec2638c754863e657d20ab4d865a29b7d38e9dd86b22edaa7f92d2346f1b6b52ad3634c51b3c6fa5e9d9fe7b41840e1e4195adf21ebba4e97b3cc31618798e97b4cdb18e6dbfeb7af))))))) (k 7 16 0x2c4ad2acaf0ff48c89878af3aa3ac70ab4758e43b3c51cee334cf43b6cc308123c5c88347a8dbe246df40d7624cbb698bb34c676182e51edf2ecc334d3e08334e8e3bb7cbb30cdb1be5da6d5e36cd39fa5e136db2ed2334dfe2464da0b675dd9e13e5db7c4160688b3e4f4f))))))))
(br 127
(br 138
(br 156 (k 7 15 0x12f4cc55a86999436dd2ccb296a1da4a19675f057977112f497d5c832adb65092f54cb32dcbb35e0620688a96a165cdc15b65d6753d63474ed2f81a66a1c3c87857aec5eb6e66a1996bf25e0db9ba7f5326e9fd2c9eccd43888107374fd4358d1c15c3d56e6e9fa975315352e6ea7cbe061630350c9f1955f5559ba7f5367511658a196eb3ac52f52cdb48676d3) (br 92 (k 7 15 0x2ba2d5059daed4310f5557a43cbb578b14bd8954e765747d2d4bd2755588b4c2769fb4cbf2ae8e2fd3e34d3b5d93559c5798e6f93b4334e1ecb2a697864d068891e2cb4cab12b052d68e2ee23d63473133b1a65b98f2f878651b49d2acb55d85a97b3b5dd476bc0c2d5762cebf1b) (br 84 (k 7 13 0xcb4cd1b2ac8296a508bf2d450a0b993a905e28bf2ad05d48bf414abb88afc6aec4dd052d5b65d98e4149b93a4faad965fd1c8190324cbb2ccdba0abe4b8b5559039b97ed72965ce7621d371699ba9e5a6974129ea3c44a7ced2f81a660d5579164ea7ecb4ce870f) (br 76 (br 188 (k 4 7 0x2a93a6aaed8d09d81c3d71) (br 196 (k 5 9 0x698955595e6796f371b6a70bb55c7727cfa6aacc46d766995ebf) (k 8 19 0x20633a42a8a36bb0bb1649f43d559b90626b4c4153f46cd35997ec710353a6ea1a665f9370875da6cbf69a36851699ba1e50da69d19e2bdb68d90369a548db541436d27693a6edbb8b695d93b40d515d5411a769a3969c68d32acbf09d69da6e215e5b97667c0d332fc4eb4cdb87f6453881a225595ed32dccf9b869ada40e6e7d3556636d6946d7e34d472070fa1ee408a5d5514d60a8317c5f9665dcdcfa2170a2ecaf2cc9a2ec69a36852e93709479214ca2ec5a571574fb0f3685f9f4ea40d332fd4e55551166a19a68dda53a6a8795452ba9))) (br 180 (k 8 18 0x8d89369a146d05897f3716cdf42a848db5461035428bf1347a17521184d3aa83d50af42f5a65594287aaa9d10346c8793e20c9f19d5f699f562368b12fd1b3a86bb4d271af0346d6a15644b2cb321ed346cd74e8cb2a665a069dd54699668d9964d5e9e4449021e5423282fd3e53a143c882a1185620ba3c93ea13e9aa35d6a090cb24d625f98e699768d8d32bcbb5e9550d743c67b89e53a6a89f55481b5d6a1912f54cb16990f578979b57635cbb19d0f5546b8ce794e86751c3da5ed75a9aa2909f44837da6b11e51b428ea6a9550db5899e539ae599e53a40d2746d6a4907a34cf243c6b25c8f29d0a20cbb214ba2a820d3649c14853687d3a85daab3728f431365593ed715e81976a75a9aa214d54485d1e47512f69a36b51b4d55099d1425ae1497a9690934b8d557a69) (k 7 15 0x794844185fdf5ad4153e6ba547d35410aaa9d036da65597e87df6a2c2a8a17e79546aabd1a6275968d8a09664bc0c9316aa12f48915f3ca75ae1f4bdc694b4148193a5eb5ee212f5a95e5e98f0332c448d6d328216adb34ccb2f4f29d8797779))))))
(br 141 (k 8 18 0x2bb0f0b3274bac86fe2754db8a1e2cd4d5f455d4d5fd7c9093aa6d2d2343ea252d232fab8d6cd743f421112bd66a6afcb11af2136f2e19490a15852d71a35c90b2c6ba9abfc18add15851565fa82a8cd46ba1ed5222b5bc8b3a9abf2ccb721ed732c5face52d03485ae5b99693d6edebb093966bf2d4ab5d94b6b8cb2fcd71966b98f4387b3c5c8f22e56a548d72ed4535712ac86597f355ac5696aa2b4ed2206aeae235712a90cb50d5b35e6ab8a076913a6b9e6820cba08bf5aa8a6aaee473d0bbad90634e9ea186761d7e34cbf4fa1e10a9da934143daf33) (br 144 (k 7 11 0x30a4eb2a4beaab50b561555a38d72ed55a88aad4e67371559e8bbd56b6554bb99955a8c8c9eaa26b8caaa976d309db4ca4a5ebca6f752f231b23362b5ced325ad457634cbf116a895e69aec659b6a7a395551cbb2922ed5ebf34e6651ca8aea3395ebb27ead35d9f05) (br 145 (k 8 17 0x544d30accdca74eccba8a7a2ae9dd9cd35ed53ad95552f5259ca8a14b5c6aec9e99f7f4cc22cd32bd77711169999e579a6ad2b282882aaacb37cd39e857996bb15ead09d2c6b6a9ce59e162ac9329bc154527a67d541970aadaab39a8856d6d4f26d372ee67031a68195d59d8f37d961a657a6cdf32c43afd6f5d85db4cc715158b2d434e8cb10e5faed4e13a579becb0b76597ebb2ceb99565054b65c0d9e2fe670f) (k 8 15 0x9daec2ed832dcdf9bc0c2ee06a71772972f81a863427521e338616995e8915b978cb438b56da758d28e65a1e81de497a776f5d86dd2ccb414bf16a2b5a69d20682a76bb9e8d709ca9d6a5eb6c82acc9baea6ba8ad31aa891535f8751853dba882afcd7459056995ebb1b65d96651543215a69d998615e49dcf48927e59a764149dc3e06a198755c9fcde667b1124ea7bad0bf2ee6649a865999643e077717665b559f1115340eb6a185dcb1adc0d4b50e1e082c0d8b87b2d532fc32e1ea6d0cdba38bf2c45f8d653b6ca9c15431b70326eb399a7b27)))))
(br 141
(br 135 (k 7 15 0xb526a5a93aa2b4c2a32f2dd3b6b8d32c586639962fa5fcd4b56daec9dab2658ee4d9639b97ea19438e8c31dcbf97a4658c5ceae5b92e5d946cb1b6bd9863b8c6d72aec398f5edaf43276b185f2fc9b51a8737b79775ad5f564a4a87414bcaeaf723adb3c565414eeea5255f50523d289d27630ac4a0a47a54a90a2754157d23a293717c5fb5dab33) (k 8 17 0xcb454cf56c2cd9e97c8c56d1d50d9e5bad425cb32dd9e639074b11d67cb42b6bb6395b37196455512de8aaa22fec62c9233a9455d89a92b6f0bf54c563acf2666795a4563ab79b8504b765a862ce6e5ab3c8e95ebf9f93752cbf12314ca32ce6ea797ecf0cf9bace5fc545fcf65e19696cf49b9971593b6c23b3740e5e5f98ed30c35d93730e2a2daa4d052d678b50af4ed119bb3cbf16a9ad042ae825e941124592a56a5fc5422b7f5b6833d12a2fa92535495645ea93419bccc5aaa29ecb5b6d7))
(br 145
(br 111 (k 7 14 0x176a899e7719eaea2c5daba67b1c82a863b97e2baa8d2ccd415978f1965fb6ca3abb852864797e699b77b19667cd42b483a3ade1ee1e0b967a66ad19e99c750f04ea8adb31d4e5cab7470af67a8e99a0e9e2ac53e8eadac49d2eeabccd3d057b677314ed9dfe8ea7aaecf658cf2c53d27aa7cbd660db538a7558a72759641d1c515519caaa4ecce6f03) (br 109 (k 6 11 0x4093a55a9c834dc539bc4785dcdccb57adca78b11d4892d555274bb9bcbc5d89d2ad4e49d5753d96cf1456596a438a393acb5fc63d5da296b5b13b335885491a569454d4752353a40b2cbf679770f) (br 105 (k 6 12 0xbb2c4a7a6f2f23a4eb1caea0640e8a4e85c8bea7a3cb710ebc93aa732cbf5d95b0a0cb54e4bccb5dd9c62ef2514da4e97932c9d5ddc68e59e670f) (br 129 (k 8 16 0x1472b65882ec9b2beb655a9e8eabb1d270c79e96e5da8f2f13351e1e978adaed3d14ead88f56e774763d3c176579562ee5ec72de7aa8a66b309d45a765591d157d1aff4b1176b1514f6ab3b2ee9e172834749924e8789d459475bd6749d0f35a76a7ad8a32c4c35045feaa8296a56d3ca5962a2d5ca5cbd66cf11e558a71052ae662ae3a41d1c4ed5c4e97255a8b276789d2ac2ef3253945a09572757857976cf5b858d1e5597347296559629d0a352d454eccc254ad234a9559022c5454eb3c66aee1e18cab28a53d67a3ab693ac487a9e93aec5be8ea7cf58ecb0b1a9ea8a72bb638bb29c65a7632cab5395158d4f2e64194e4dcbd76c7a3a6737) (k 7 14 0x22cab52c518af414a3515365dd6caba0a2aca35a92d1ac776aa8b4309dc7972458ee25a451aaaaade93a9763141aa9aa9db3b2c5c9564b477444cb2aecebf16f1ac775e68659d36624c35bd676597e52ea3852ce4d967618ab4ecaf5397f7b15e2d90ebc9454454b4eec659c9bc38b3d8ede26ccb4eea35d0b3a7563545969d95f35)))))
(br 147
(k 7 15 0x28e32d1529347a1976adb3cafa8e32cbf4dcacd9d49a09af3314756f06c9858d6ec66182a5965fb3a6ba9341222b7d7d5926f0551e66db0b5b2c6bb6c53b0c51596cb9aea1b3e82ad86dae6cb50d4f175a1d068e32cc31ae6193b472ee61b3c5aa0a9bcce2219e6dd0d4f2ce5e17658af254eb699c153790a7b030a0a8f3328f43659b6df)
(br 135
(br 138
(br 109 (br 95 (k 4 6 0x16334c2ad965ea233317b4b) (br 107 (k 5 11 0x11eaf2aca325cc317661a745a4394e53a5daf415e9da5e9d2ad373c8b234952b5) (br 101 (k 7 15 0x835591e951746d04516d562c66e7d276753324fc89a0a75d928282f24448ab4dcfa3a8ab1ec7530d3a0fa4ed05625ee245bcb3d0696ad83ed6d374d68e82a224dd6f9dda45b82ac734a8fa891ac9bb3cbd0f2b48a2225529da08795a6228e94b4ce0b79296aaa76a3a3b39) (k 7 19 0x275452aca0a2297a76d693356d73bdb1e40f0a4bc992d579476ba9a8dcac4bd2d481a6675274cf4d85dc0d35043c0e8e67a669b238b52ecbd2a4a7371115cd5752c97a8e82a23039bd9c4cd0316267a6e6e5f16e6b0a0a2297c0e6e09f4493254cde768305f5896e5e881ac454aec44af29caf66e8f)))) (br 129 (k 8 16 0x2c4992a4b966c65adccf0cb35d436796ebb832d6e67dde8e32c9b23cd761c4435ed64d99637cc3a3aee35cbeaea82d0cc76796e28ecb0b92a539a399f4355c7428d696594e07d225562486faacf36918e5d9be990276cecb4dcbb55aa68e3d8cb51c51d9651e0d6b11ed75b8c596e589564eb2cd7678cb35d8741143639376f8bd6b89bb7c5066ec726e5cb5d6e286c714e66b7d564142d99b4f6194367cec52d934ed8334e6e306abcdd76cb8c194f37c5afeb989d99ba3cdd736f96b2a2a3b1cbb37e862d6a3a8343679872f) (k 8 13 0x13715d97a9682b5c15f351ac9b15f3f2fe864eca113f9dcbd752fd051a79daae5ed2daec32ce141a5b5d873310a296a94e4574a895354855c8a59e45d2c4a34e91d51da55545cc1451d9d5496f41998a34dd759db2c5a539a399e624cd41497a0abb9d859e8e9dabacb99b7c4dd3951c5165e61a8f438894726eb1a8f2f56ee61672e539a3d0cb76584dea2a1abf692d2c1d75892c64ccfcb795663933714e676d3)))
(br 153 (k 7 13 0x355a1aca25516357157cb109d54b72356b2a4d04a79966b9b73b1721a6b94e4a95a9753a85cad4abd282c54b4ea6ec4aa42756a2752a588b7dcae6aa51cb719669ae56f36c8125a9fcde0a33c9c96ecb37dab1d0f2185752d4d5bc8268c305c6867b2ca2b6cd53a85159e6ab2cd736cd3448a5abf0551496b557614632c9b6dd141728edd5b53cb7250a54a4a143c9a61e5b6b53553b11) (br 103 (k 7 13 0x28c6b26c35946d71624dd462a259e8e9ac749caf25dabab7c468668d715ed6726f5b51ca4a72a8c7696cb053d1e224e458c3c9369d889964165b6f25eacd46862eb6f35ccb287479db0c1974bb995d5bcdf52c83b192d26caf28ea5b2d4612d58d063bcdc4a8ea9ab2c51b5e76db2228ea822ae8e9d85ca8e9dc7511a18a3a8711504559731d6591d2e511205456b8ab167b5af288ab2a3d0e5f03) (k 8 15 0x82c0cdb042a8a82cde072f20aaccb4659a64ee5e4dd4f32e064bd3b566864ee5a4bcbaa6e829be274dfa49a73b52c9ba9e9da5edb32c63e764dd455bc0eb6bb1466f855aecb735e066590350ccb6193b50da6a70b732e06619456d90330c9cb6c9ab4e3a0db31cd39bc0e5e50c9b09fa1a6ed32fcc332cdf17edb0db6fced4b5d85d95e2ed570332cc3162d315b254cb58b6d3a16e5d99653d870326a21cab81a76d30a7a5ac3176ada6e87176b5a6f2f8197d4f47))))
(br 142 (k 7 13 0x20a3a96a584b953d1ca0a5a2ac8182ccc82a83150a79fa8e4ed3f29eb9accbad0d6a23c9d28eaba08524b9a1d1d4f172a9cfe0a155490ad549730513ad0962b596b3c598b36fadc41576416a22d5056793b55e2a2742d62aa8ae4cf54e7e5045acb666d7069d3e8e6f9152edae4b686c70c730ccf82947a594353da72f) (br 144 (k 7 14 0x17208f32b2aaba2acfa9d1d4f2a66db5c186d7a3a9e4f5156f92d67cec51d4f829af3328e6b9b65b933ac856e0a5aaec6bc5482a5a17669beb365a5595891b479dcdc4dd055554d2768e2bcc334d7618ebb09b94e3ae56d2d0937c4aeb4732ab6ce46a743558a853e8e5bc159f2f) (k 8 17 0x82d3dae67cec35e773f0df2ec5de9651a0a6db5e773705a6aa61edabae2437db666df59b9ba9652d6261867aa46b96ab9287691be679af9b18f5382d1c26e4deea9918967aa4a98ea638bab7cc71d66f69a3ae21e4c729e2dcc733d062c8ea9926e9f99ea9aa8b733d7613f50d37bc9e4490db9bda45aaa5af410974feeea99336d9a628657a9ebb27620b3b36e6e699871527ea9a7669cf4a9ccdae0a3a73534ee6f154f451e6e829af336f854e2b3750c82aed3d639471452e4c7bbb5a4ff13052869fa8f4b30ca1aad9f1129ea194f2cd9e34d434167a0bb829a6672ab6f2a434cc75fd069c94134d76b315551e0aa5a8269d3c575530eb5529655d1ca397739638b525ca76d8b1a0d39157476fcdc5d8ea679be638c71be6dcdc59e6ed1a7aced068f438acbc6798e6f83d8d261b3e7e2249d4ce6f2d)))))))))
(br 133
(br 138 (k 7 14 0x12715e4eae5792a42a63aa3d74b3a0640d525cd345ccf4caa7a45d03bc8af4ec9340d5236cbf4f593412369e94d43d5549ec36916da3a829d89ea965cd3dbbada9dda46dde45fae4c98b957574409931736e5f51155b3a07110bb34c87b6c5ed2c59cbc50cf62e36cd34f60739) (br 103 (k 6 12 0x8d95ab5236d5414979b6828db27d6a123052d55a2ac834aabd3b0b92b4b55d9529d89516adb4bd5e691062be665b0a1c3d4b9695e99a5e93a36850b527aaf426921fecf11) (br 89 (k 7 16 0x4f5094cd2f4b51d11756e72a8a9aa08c72be228e989204adaa88ea2365c2951ba9942b5420ea761fc672b67abc91b2b6a212551308a12f5761e52f13d1d0f2db4ead452cad97f274ce7a9793d8d91b49e2212688a92bf36e3a7527a43a5e1373d52d2f21d6a24e88a373d21d2f508af2f4b55f92f4cd1b55b54a089da073d5063640d4b1131b9688dcf52d5065e5064e2ecaf2d63b05) (k 8 16 0x554d55fa5e43cb4b290393a5e96a373d24e2fd2f96aaaacc454123aa0a7a4b6224f51d5062e979032ae3612aaf2a449b1c96aa28d92aa0b4d1234d0346d27138b3a2f4324f5336c88a3693c0c8ba3a93a4c97a368eb4c6a31c579729d1fc9310a4893a5795289218aad653d58511475414e4a215a53b4ca9aac9315edb2f9614f496d45112bab2a231d4e4db5b2969c95324d9340e4e6991d5f666888892765aa8842a0a6aa24414bd35512a8a7abb2763636e5e3548541434d2a429aa82a24a213a5750544c9c5d93a639a71d4bc829ab1b2f89caae63a9669c745453d5d8fe4ea3b1b4bcf74d))))
(br 129 (br 138 (k 8 16 0x15b2ecdb2be6dc143e85e92b69bc946aa8db9ed04aa9556da869ec44575922eeb6d7572b49aab2a8254a7b3b0b49b755bb955b29aaa09399ed1cb4af2b6ac290a7a545815e45d9b6a5da46dab7611b682d15211b739bb85096b7766cb4a433b3d8bd0bb52e72b4a42b534c5ac16ca27b692a539242b543d056a9795845b9262d592a32e656ec3692c33da0c5c9ca4216a90c5d4753511b293d3493d485aa26c9336cbb4f683332a24153d32682888d4a8c9b2ee9a193515754d2d33d506765dcd516e5e99341a382bd1241b25b71b) (k 8 16 0xb4a7ead93f2ed6b3d51c598adbfcdb1ab3b4b96a1b6972d67a08f28d2e5aaec24d2ea7a3c84057c5cff59d44a29452e4ab5b5357656d4b4fe7b0506da5cb551d179095f2dd669fa9b3312645d764f54e99a8ea68acac25ca92bb4f60b2d090d6d4d5d8594894f6b6bb96896aed175368e36cbb99c440aa5793b4520a9d9b72d50539ad92e4e54125e670f2669ec9c9093b06f9daed694fd4d5067a2ed3f6d96e14f2be2ebbad8a6aed5b25e8f1b)) (br 141 (br 135 (k 6 13 0x97a83691414b62f5b14b5049d25aa0d454652c5197e559b76fb1b26546865470652557292a1d46f225aa0a23175ed3fadb3c96a9253d5d8ea8333) (br 109 (k 8 19 0x16ab313db48af26abbad33d599354bd414f69abb12f234975d943a6d1c2dccd9cc63b997362ec62bd664ee864b5732e64a88639b176325b432cea226a5baa37302c3b62c432a26314ca8d0d63c188296a4babca2a42aba14b1a8711bc8a896e9d87329dcc9695e63276b315e96a229dd8e7a0c6af4ed2d58c31d0e8ecf075254856784293e4bb3d6a5dccc2ec9da0ad6a6a0a9785fa549d2d4a399ec92a5690be33d472eea25bd055e324574bb45f23419d8892544d614c95e93d51444ad34d2ee2315) (k 7 16 0x54acd5b2b6bca7a1812b85e244feaf5ccb49925ccec3c92abda8857a7cb72f6c25153d2b6b334e23150a3585114f4d35062b4722b33146a3a425f8d59e92d44583306a350eb699882d44a32fc579a73d4cd664ed112f62abb0ad6493a4b57e4685693ac916c5443eced434f9025bad496afc54a354616a5f91aa33d91516a4ecb511152af5985a9a4854453b2bd76cf))) (br 135 (k 7 18 0x4d94cdf22eaeacea9a8c8725d150b2a92cf0cfb2cb6a612d67d4d3a25e8bd6ee624f5bc1ac60d2cfa595bb78a9ac72da889691d88b3c8912d67aa23a9124e96f5b25aaecfe6658ca328288cccb0aaf4b8ab6d430a358d5360db60a9d654396a228ea82bb576b61b72d525414d6a222f5b53851a0b512a2db5062b3b12f2fd1dad95b5acab3fc3255d9792aa0a229acee2a4fe66d3) (k 8 19 0x172a5a7735699354fdb616a4e976db57667151335daa6a585aaec52d359dc55a6267152969da6688aedb72122a485b6a1c144cda6a1c245197e21cbf2b4c9234b54da961668aad428d12599472a62aa1159224a3a89214b444d64b9ada2b0503fa8c93484873fcaf2fd6613ab52fcaf67a2b335d8b569cb700f8729e902cf4549d5a864902cf24c9d5692d444a121c5f59881224a15ba8c670b9b24a1ad85f9435b51ec6cfb0e33d3dbd91533e7e15bb1c5547a1915555414749ead4a12fe66af2b623d465989695f5bb18b39d8bf6dcaf19ca3e7c8ae1c5fd2e8633d1599aedb60ad9eaeca1d1c9314b9ea8ea18bea72973327a499ec5556199ac64f5435d93db596b2ecf61425ed94498f773a584bd7552d3d255021fb6a326e6a3d44a3c45419dc5499ad69eaa61425ec56973f69c5d27))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, false), (126, true), (143, false), (131, false), (134, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, false), (126, true), (143, false), (131, false), (134, false), (137, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2.main
