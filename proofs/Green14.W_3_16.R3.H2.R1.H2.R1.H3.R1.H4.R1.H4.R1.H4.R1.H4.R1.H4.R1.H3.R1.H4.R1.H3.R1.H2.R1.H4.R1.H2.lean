import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2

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
    ClosedState 113 238 (0x300010000000000000000000000000000, 0x4106054d040040000000000000000000000) ∧
    ClosedState 113 238 (0x100010200000000000000000000000000, 0x4126054d040040000000000000000000000) ∧
    ClosedState 113 238 (0x8100010000000000000000000000000000, 0x4126054d240040000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 115
(k 0 0 0x0)
(br 84
(br 134
(br 150
(br 82 (k 7 14 0x4b98e5b88d2aca09bc7d428970d6af2dd3288b2c31d565d95e46acd4f1964fa9ec918e5b90a4b9322de22d1042d059619697a65113e8cb2c54f31d1e449412c48d598856249744572cf10f42b124c96e4f622d7) (k 8 16 0xbb2f44488a83450ba4ca225268a6517558545505962e4c931e5e8d8d3888cb35cc31f5327511365a96292cb197611979d23c585416598659a665e34cc788cd430cd74ca22129b0b2c3a867d85332f15f11aa897996552865865ea4a646bc468a2ca5ae8acb46d1132a346382eb2cd3344f644a623a859543a09a2cb46c32d3268cbd1146a14c487db0a9e53c5e2085196f750c35ad85505976106f6396e699af113a889b2cb7113658c78896f552c4ca2eab09d465b28cb2dc61a832f25e51a7f119a94142af45394648e1e1d51b28c504d11752e4f946cb2e59e0999a32f52d966b578cf25d660a2b2e5e9a9753d21d6e284835d82bcea9a8caa105d28e8a3aa350f618b2aeb1352da6ad))
(br 162 (k 8 18 0xc71a26188d658cb33cc750d04d714d4c414e9967a365e1965993663cbcd7528658cb3590f2f25e35b0d5a14ec735d2a4bd272dd5535c619ae29d6e8da5432e5e6192aadba8619ae951ae52d546ba34ad5184bd96af22251ace50b1d3b35e96c915a8da2293946274972c56e12e9520c6d194ab28488942752146897264a958e28c8f2dc856bcdc32ecea582de7e264a72b48d988c7368a70d4d12654d2b52e344995354acb13232c8512cb7295a2a18ad53b3c4ad4e9b93627596c397a760af4cd9647a872f4ee4e6b8b750e3f0f1866596e8894b2c50a46d434a9414f4d152d5ad3) (br 88 (k 0 0 0x0) (br 186 (k 7 13 0x46d8e5b976679866593d6a4655e57a56c8c329565091b2ad862ddae68cdc55c9531cbd5b9962554b44ca156a22d327a208b73a83db1cb751aca27acb444b70c96598620cbcca2e4af2dc6396ec90a323cb753986cf16ed716ed34a8a1429a212ac333c4a62616c6d4ab4d5b69) (br 192 (k 7 16 0x9b9a6a5ab51d4f47912fa6b1a29c51a36c353d11b28d352e3a4be929ea54bd1d44f55b8522225511de83cb2ca325511d291d5e93dc6d5429e551b69a88a9452d572f34d4466a4dd0fb2868af34d11aa5c454a58543446ab51) (br 198 (k 6 10 0x4f49e9462154acb26ab292aad585434445696534d232f4a142aaa2dd2f21565674ad4a99d26668a97112154b69) (br 204 (k 6 14 0x2a9a71d694a55b5b521429e89d0469c75114a4d142e145254b2acd388b62ceb128ea8234d0b6510a32ec2a4d54b6a3aaa9232ad3743d91518b2aab414c51d4d5118991b5851150e9751) (br 210 (k 7 15 0x196a5a1499196ad197611a228eca4a889b2d4a2ef916166b4d13d52e4650a6e69c444292a31d4b1b23633cd356a225e8f234c29d33659726b9674bd9e4a54d68a3451af50a25ead2f479ca8550796594688a34659465b9f485aa8ad1869bc452f236978d3568ab88d9488d552a35c359a25d8aacb2dc418f246956851a232cc73e8d468c454b69) (k 8 18 0x55a0d351129a46d57a0a228516755e83790add494bbcafab093dab94b2553d1e4a15f69a88cd44453d1969dc4a9252ef35519126aaba3741d4b12a490f2ad94535554452a5e8ca5691152d3d1e45b91e56a2231d4633e5e2228dd9efa2b589446ca952f4888f2756146869ac8b7a32ca34686b95e8d888951d712174414f57b552aaa6a22a52a8d734c699ae68a342359e509a6ad254aa9063451a55a9446e8288a5244eabb50ad295965b976a79a25e98e6b9a655d950a192ad444791d47d14d688fa99a14699ae61a5442a2243d4f44485b2a94db69)))))))))
(br 142
(br 94 (k 8 19 0x2eaad509d43aa22c4ac25688265534329562b592852342250a88ac355192aad942871f49c6399261cbc1248565a228d96e56b6c4295a87ba92f0b942b6c87092429d75a26acb46cad554820eac74fcb75186ba154d58cb435cad4b88dc44b950911698d72b458b4c2dd964daac56b246b8d745e1446a9d0a13f41c7b23c7524dd54d214b727e9da97112465796e5d8a7a6723638c75599261cbc42a1c508aaa30d78396e186a726d46412c255cf6aa29a56a5cd310ac92aecb69) (br 74 (k 7 12 0x1926d864b0cd33dc1c5160f2f192175a61926997712193455569ab70d32e8b950a3c64933514c76b91285172689871105a4ca0aadcb316ec9698539326505429cb3514e6948cac9678a6c7d3114ec96186529cb330ca28b6d3468656d2d320cc923646ad) (br 70 (k 7 12 0x161444651fd2d1973316647a0e4bd493253241e224a69b4525a509d46ba0ec2a8a851696983990232b2420e6b9e9b6d3a292727e50e3e97a4e578af49ccb459686da26d34b4ea918509a664e1450d1467cb50aad) (br 86 (k 8 17 0x27c29e8a36cca8390ac948c12ecb8fcb44bd0b96a82918c9285176da7a43abc2852332596b72ccb919232a463ab44041c7e82db5ba4668aeca2a6a518ea0d34528a37a9e3ea146d99592918ba9248f169baca421ca3a0af3451d5352f21950a9a9f452e5247a6b1750b3c514a33a91f26e5aa5a6a0db4d4c4b341d9215ea133e46c31438fa7e83a2e23e94a7685594b49428b96994929a09419aa77452eaa2a6a3ad448fcb5b628adb2f3352e84c6d2651369aa85419e845ed2ab8da8524445ed264d95354b626d3) (k 8 16 0x584509932f4442235535ace3c8b0a235589863a67559799431d6e4bd1336d61535964ca2250d2f25f6125e9927eadc466b2d1415ed33aa87a312b7a2355508ca1ae7d19498d55925852f4442dd8e998835596954328f20cbbd1b5a6a09114c4c2a62652e65a1b52d44542751b6658d72dc7b2ecdb2aacb6495631d5736da61fd3331c6498e699ec8996a144a68296992b084a3ab622acc94293241c69992968c9a690a88b6c969932f156b132864a5adb25ab1da883a22db52c4fe5a4fd932faa859aac6db4c9a34e7b45)))))
(br 74 (k 0 0 0x0) (br 82 (k 6 13 0x10f2acc9082196530bcfa15641b2cca959122dcdb31d1e27cd74dcb44b4b735d2e55ae412ecb35e462d323a082ed065a25cc7378c72ecaf55cf4e3) (br 150 (br 78 (k 7 14 0x18e47cdb43d13aa8a7429396544cec29cd066acb0af43cca3a90a36e6a30c4435d3d21cdb998a13254eb738c45c6c65986698c3344c91054b34d3d0b74b8dadb21e8a284b730c5bb243692edb34d4b9a8db429c6ad) (br 70 (k 7 11 0x1ae53a1ecb0db65d5436d4e3ea828f28ce30db5386d6b9c685097c6d9e1be1e4bc8725edb8f8cf49d1143c6dc7c6a1b6414f497a7a33c976dd14ca3a86da9c9f644af2ecd30cb208b92bd4e105a2cf429c6ad) (br 86 (k 8 19 0xc92f4a70948e65ca5e1e43c731949753b2c3265e21e47a5cd121ec947c8fa6ea12e5b63467a43abc28b2f4d4ba9e87529db6b716eb3057b6e1e36d42bb11f949022828fa9f4529e8fcd48d9d52e0e73526a812ea409d4856488da8a3aa6b412527d50b3c4be8a9a8ea4cca319e8fa1e36d3e5bd14ba8bb3550891967351547564b0c679869d96e53d471454d68268a9f1f4dc5bc3db647d474fd37a58939d5459eb4ce3) (k 8 17 0xc72e499cf46b973610cb28ca74f08fa7ac29ea622f0c3539ae410638664fcbc93cf51318e53b6d965ad4f21e63cbd1e1b7335b9940a731cbb2f25e93cf51312e9798e87b6cb165863b2e364bc9994edb5b825c7b9793ec743cb7519d42e4d720885b2c658f71b2dcca2266d962cb28cb73ad944fd5b133b0c8cd48b09f6534d3259622c91a9d4110f53a82354783d92f1321c3da46b092edb5b955584414ac4b9d4878d547350ab23ca36393e5b8c96b9162dcd7999365c88353a14e3)))) (k 8 16 0x98e24e31232acd36d88f32cd648cab34cba71ce414739919c653cc369a82551a628646246939c7071a6cb2dccb6909d30ccb34e7271ad22b4af2dcc335cb496eaa8971bd96619aea8c8c48ed34118e5b9866b92f1be461966bda68271a8432cad2ded238ca19cb4eea752d21948d504aa3697d22f69557021a76952d41ba957651b689a7a23e64b6d3dab93d44ec20c3de95a9ec8c2b54264aab3127b3f9789ecfd5588861a66a15f42b465538ad99b269a0ad4bd05550d76d8be9761e652b68398ed3afaa98aac1d4d31e1e36ca34be46a120c65aac5095a43e26a5b4c4fe82918c769dd4505ae53ac67335))))))
(br 150
(br 105
(br 86 (k 8 17 0x67a37831546503da0c418799e1a31f29ccbc1a1416791679b49d0852469128e33a6e6d8f88f29ca294e488db1f6793751cb75ad1187b6c43d621a2b729c9733c29d432da6e87b6c6b42847ed29ba150f3094719d0f4dc970c320cb367ac4db75053d34b746e3e47d9e444cf878a4aba9114342b3d0f0db3450aa758d9c9389b94e93cd61e2dd3f4dc326832724e5b07d1623da2d954c56b3456e5399f0f4284d4d18fa5d6719f3f28288a6b274dc65c3cda33c5ad6e678b729d62851745b9394464e9bb233548c4c8da46a38a730d4f8f9355d58d9fa6f4b06d4fd114e59f3d) (k 7 12 0x46d434448da8688a7e8f868b2d4d10b1b58a266d86897264b2c24675ba949a2c6c93c461a9d4e444dae63986578d74f513688a09174728e91cfd272271f2270f3459630c611f43e8db44da2851ae57ad68fa8261d963622ce305c9ae85899c7414f4db3456ebd))
(br 99
(br 94 (k 8 18 0x135147552946d35c5291942ad6ae8aa5a51936b2c51d2f9c9478cb14e3106378a3295691133148e22a6889a8e5e10eb95a529464448da8c9bd960de6494c44a6a419364658a912156e28c7b32c5ba5e465969d09aaaab6dcc9b586528ca4452444a332c224b965a268fcbc9a996a6a5e6d1b9c62c2448da8cb2c7b2aaba98ab7214e322ccc71933529391c58a9a8b90b99794658da4589733938d0a23ccb2728538c4a18a2ca334f32c42ae455dace32854118897196ab324a138c92324e3284aa1ae2ca5c8918b190b28ca0cab284e3489f422497cd451d554225e2a9d4655cb0c429c6092ab11297284e365992224710891c55687a1443d0a4988864c8d4d314e30b4a72692c4b94ba32419c68551842a32b499311142b494a949932f32caaa7) (br 142 (k 7 15 0x362aea9c6f1f49796299149625691a3294b94d446326b5429128e9397294868c7d275ba5e264d12863679286316366592b50e22344b329264d34345972338e5e52cb11964da8671cbebe46d11332d4992c48c551692d0b0aa6cbce3a7862c6c50b2d5f6b8b30a7b172f539662c5966bc8ca1d6ce3938c50db91a625469acb50c52599324b934646524c9a6cbe3e9d) (br 113 (k 0 0 0x0) (br 98 (k 8 17 0x12313759d4689ce543226cb26f1b12743e722266f658869be5e5251b2e6464e45919f1988d3c2de1e55a8e4e4b948d2f46d11a7dac2756748e9ea594f29e9d9794f4be261ec9758951604aa43d1925d2228eaaa9f352050b07b53e6a85e65193c89d332792452b19e4bd3a488f34fc392743c589393cc8c3c9224ea966dc2eba992568f9294d68632ec232d29a6923535324a5235b8a5535232cd1f44c8f9293e88a9b53c9197299978b9464949728c8a444e528c91448a6623332164e8a3a4e87cd5230faa785a4ea8e721ec8fb6c9f1624e9b70b658b30f2990f27119c44d329d1ec4b8f667a141f52e879424ea8c25ca1a7a3e5e2848325c4a61a8521a9a8a122a7622a7052ad29ca4481264b12149d4b9132c50b8c86b44cb187851a74b75593943d232ca2ae9a4ccbcf2d1) (k 8 18 0x26711344325a27106f5b9968da9e19294ad3338894e7928688888a5e4bf7a4bedeaae64f2992666894e1e5324cc9929cd188b12551464cca73465228d128da924cd298892f525114ca445ba3632cb746c5ba3655a1e64a9452a26ee08aa11e483294ab598c08e24ca932f1715265f75584948eb1146ca49948da22a514952d4f97cd646172949a2cb46eb651d430eb11504a598a74325954c4ea3295b48e6a12f3ca646d529f43446a2889ac8d12d0b0a46eb61d6622d6cb136b730a264892e6e64da9f2f172539325095711097244794c8fb1b0992c52e44b454a85)))))
(br 93
(br 98 (k 8 13 0x29d0f2dc2d9223d8dac30b5c3c41a44998fa87ad66d9782dd2e3da472f6193c2dd232665e8d81bc772de6629d272ded6a7cbd967901de664fabc9392e99c3e5e4bd866b21e14e4bd114bc3d8630d3e5ba8cb39266196e2de2685b5c4bcad5381eda252a67130972952251a8a99cdd3f2d691a671f5b898a3d3313b475458d8992e6229cd3d5f2225bcfd1f6b8a32b491adc27e98a3c9f2de6e25c992e5af114be1edb) (br 86 (k 8 15 0x4ea9c870972346f21e5e8592f42e7aaf09986a36408c24eadc25c6f48d4e50a6e11a7719d371224ea9e3e28299c4d3726f3f47c9d5b84e51147d3c4796e106971dd874dc8f97c4c5ba6f1f87b6c36e8a3693a12e8790f8ca3e46b6cb942b445068a9a94a2a8a0aa33526a91294fa0eea143c97298b9ae84366aa28871fd4a6d0b748a04b30aea5ca13695532244a88db4bca34f52345119264b9a291a556889714b1326a2ea441dd22db28cc246d610ee31a241de2647833290da319a4650973eae48123640972d142b3c9a90f2dccf50935184a733d5646b0ce3) (k 8 16 0x12f4459250962585112ad14649849119432596a485cb2caa32893a1ecb9a8b747d0f6d9ae9d1ae448d1142cf35d1a8514e44cb187850a443250a32a6a5d13c4e92241a1d3d5b9132c53d6b82152e51956b735c8d9953510a51a9c328daa16d89ac44a346d8671af4a7a8289a2209997abc4ba7eb735d27167515415965ea1c3d964648343c9ea26d728d7a2bd920a74dd6e87972519ae13ba7b5d372e6370d6d8991ae51d3ca191f8dd059e71a941aea32442dd966d9c66bd1436e8a650b7659c6619ae88cd53a0d79a8ca9d3e86b956bd38cdb1965cb250a10a9d1c665abcd713a6b9b71f4699f1d)))
(br 78
(br 113 (k 2 2 0x35cad) (k 8 19 0x31a6244a9c87246515231ec895dc1e4a762cc61ec32ac3169a29e61d1d2765a7cb311e4acb187a5e2b63e1a25ec8c894c497538b92ce5694a871e4b112e509331b48d943235353f8e85ec6a9726a6d12fa161442a6b23868a73454a192a68f25c984a730d8b2f2ce9790d58a7a28d3d5694a25ec362c9c1b5a161523294a3978a7628a3569630f6585091b2f0c5619e53d28d66af099cbc9e2655d3c98630c6f62a7a5889b5197ab70874dca5478f65b94e43ca3a9e2de3f2356d3108fa1e86a4735215923294232cd12dd2ead1296583cb44c32e65e5bc7453af4659925397aa557b6c6d962143351d4855854d51818a6aa35b9458d89888b27cf61223db0cb936a8d8a11a3ca8d4a1931b21e245418da8cb78697ad7))
(br 75 (br 60 (k 6 14 0xcb38932af344ab2c4b919e6b84a6666191ba7cbd965b8cb36c1b69a64a16cf2363991e5c87d43652d72dcb351b1435d471d0af26596539b65896e2bd924d9ae5c899b2cb716e67932a362a94e3) (k 8 18 0x195350ca869a285659665c8db2dcb964887236db43c42a6a8da459e71ab4439226d9c71d10d659622459e649ae71a9447899a5369539ae5996e61af409199a9ecb30e5e58b1414e574a23a9f48d46c6182a2891a588ea734345723c29e1e23c9f6b99e5ba158a2454a718318e64794e419961d89e4fb3c6794edb2cce3568478b9659565389b61c3cb75ea8c53d336299223499a9ec52f59610d65906ad23c2b4a5245293e88f20da2c52c59e0912c58a46a1b0f6196671832586c51f4852e4b32664ca94e3475ae09f87b1b9ac891d5973459629e1be82215a2cb083a5a5f1f679c6ad0751924c9a30d65865906ad679ae589c6a51ae59986bd0324592e66645b2c65b0e5e58b155e6d)) (br 72 (k 8 16 0x16e35c9f659860798791ac327cda3d9231b495a8494e958f42d9e59b1433c6f1e46b8de67a358aa538c2258671830e9a2dd1cb30dc314b6859672738c87678ee20c8938d4ead0c32ad1e7196ebd01e499445966ba961a47c3dc3c8d8ca4091f53932cf2cce3142db1b6b708d1968a9ab0c186a336e1ed1568db2ccd730d7a12999a9f2f47c6749c23e4685a9c4bd1f918a1234f6c32cc61946b70a715cc3574d1948794094b184d18db3c534714dd4658b5d8aaf) (br 60 (k 8 19 0xdb33e8aaf0cf598892654e75344852acb12e40dab16596e0a7918f64ce7ecb11e4d972b32dc29ca1658ce429a25bb3e5e1b41c83dc9ca72dd161d8a7325292c8c651cda26566cf0ee97a4e59847c8d274c4b35388b2cc6d67b2c678b733e1edb11b2dd3991a8ea686d43652d751b1411baea6a2c9a259b3cdb236ce9a24cac2a6b5d471d0a72cc65da5292dd5e5c844596af6484bd968da9e53abdb66b8cf08b6599e8d96eaf62a94e3) (br 66 (k 8 16 0x234478479dd964394f0f11f5689b23ca75e9a21b6234b9438871de5e538a329e1e21cd129e4ead0592e51a2654b0d0a6ccc5753e5e8fa4e53b1596af10e589b629546b70a4925625c9a24bcb114f939a21b8ae36c6f2854e3456ea36289396e53a8e3a36cb128cb95282dc936d9bd2b344a720c1a4c913cdb204de0d283284fa325a21f4d11b81cb2c7d23d0e2048953a8d5acf0c52f4a55888d324a5285b6059469325ca32879422e47b5b592c529546d717ae3) (br 69 (k 6 13 0x172751942c55e28d3e0aea3679b66bb147d1925c9322e86d9aea362a94e34749390e4f966659c66baf413e3791cc30dc7721d5e3246f21ca36d9c6ad) (k 8 19 0x1a28f0a397b4d4790ec311e938eecb06190f35568ad3a94a11a398f64991ed1184339f434a52c315d8acf38c16d1ed1ac31f4b90f6a16288d3247b2654a8eb5c889320772ea12a1d324488921d3e4989f24d4ac91941d451a2586658518de8967a8437a6668a0ce356835cdb649625c94b0d468d738d7a18659893679aea30b3619a267cbc6599e8d9a261ac58aaf11e5594a6d90e2b4c52945992ba6d1c87679c620ca1475ae58511194bd38ca51964382a8eac91958671ab4618cf978c358b155e7f))))))))))
(br 156
(br 98
(br 154 (br 140 (k 7 13 0x14522e5b9ae850fa33ca72dccb30e9a792cc284ce42858f7a36d7447eeab1d34f2c706a9e4a7a8c43f3aa7923c6a9b4b29e59a0e8bc4d8e6b84f957071ecd761a744fe2645ca32b46dba8f28f8796daec0d2a34e95a35cc3534bd2b69630d62af) (k 8 18 0x4bd2903d585075ea9aae92f25d3a41c5218f2f52cdb28c295594d2b41744ad7ad89c481248810c8c73485d215729d2a66d1466da5e31d2a915086db1d4b142af2c4ca13aaf99e8fb6d7552cb1be9075b52b0da4ec7c6f6da41e9aaed5447d4dbaa977d20e6390756d1f45c9ddb53a3e953beee4f3231234e86aa8cc72bcad3421769a3695a85058b1cc336cbb11e839b58fae9452a66d1516399e619769a7918e2ecaf4ba469f8c354d2f55d5f83a75422beb0ada9d13a42af4a9a534d12341c4ca953a12452984d56657aa6e344cd173426ac8f064fe275daa8528db44cca9d0a9b6d134e923ae99f552baba87a16c71534a53e8b12acdb30ccb26c7f23cda29d164887d5352e54ccb3545bb0d3a2952336d762969d579e6fb0f)) (br 162 (k 8 14 0x2bca7216c711aa695a5d92e1e58d0d13cdb44a94f1370b4d14db388d58d74ad5785f56736cbb46ada79cc94d5f4adba8caa22a3a5eaecc55b28e6da969da5f07102a49a2a530a0d2a15f52aaed353b0f0cb45a365791b2bd226388bb6d755d8268ba369a34d2cf5d3c94d20eadaba59a9aa329aaea553b1915e2ceb0ab31720f5f12a369a3471b7112f32f4e8952344d274999b488a9f8513a46a0e88b469a36ca32bd5a45d4d46d5959ebb37) (k 8 15 0xca8c9ae50d34cf29a5799e8d0879a49931319c691f44d294648d2869a52d5944c95be81e93234d54a6c6463a86ea9d04baf49daa9234694217ac2d34952c61e9118503191966d12953a03d68ef4a5164fa346ea13a3e91a9513a451163e887e158663a666d0da46a045594b4ee325f59509b594ee46d1a69e42c52b28f5b47caca3e97d56462f42eac353f0a5ed361f6d2d62ada261aaa555236513b9192953d3b48e1e8992345d4f142308f3751733464633e1f6744eab5d)))
(br 106
(br 66
(k 8 19 0x25d0f025ca14e8da46c3c268da46c8c4d53a46a9b1957b2c3691aae93e4b93a3eaac2c5aebd0d7ae8da5e9562f55eb91466592eb707913ea32c51387a3223e8bc3c42e9a5ec64535469a963236baec4b9a25094a1239a8b27d346dab28992968a3694f29e95ccc8f26d4125452a824c8be4e92ea13469a43c57956288bf2316255a5c6dae89b164955eb1c509565b853cd126d355d10e8d5795d25c8d23c46b443c91ab92ad760419f49955a858ecf03eb3d625796e27ea69ed2317a97658a1478b12bcb74a93612ebd234aad75455cb4c69a6ee3)
(br 78
(br 113 (k 3 4 0x2f4bb29a9ab4cab) (br 105 (k 6 12 0x1ac9198645a841e56e63a464b9f48315e5e9428f1863e9169526c9f87ba6a464bab455cab96ca596289a3ec723e5796e4f85237d162e1071f23caf29b5f4fe8218d4fc5c8f31caf4c916b3) (k 8 17 0x61a7cab2cc4795a5246193335157454f48ca5e26d564195587b448c9355591a4d2b4a1658a34bca112e46942c35997aaf1963794655966b70b747c4796e4192f0f12e5bc8d96bb0f22467a21ed1105625092a21e50ac4b3246ad942c321eb7518a32864f4f237c6491a34aca7a58a5c409a2a697a344bdaea8a9ac3d76d7111ab8f66b97a2644a9a46f12faa946290d2512be28a5e8f95d419e6461a25889297264bda084d079659663f26aa692e2d93f7750c4792a57caf599bc838c8689dc1eca5689f52320c68a6c950c1a56a0cdd27afa3e52d4197acd5612326a0c7714aad8d7a6aba7d1ae8f2545291f91ab6aeb461e2c48c95da0b0ab326a85d6c4f56e58941465674d0ee9592f9e84d9a4324bc528c84da7a3ba33553cc8d42c7)))
(br 54 (k 8 17 0x2fab4871aae834d19e6392a6b8cb254d7a69c70f0655a541a697a569415a494996db230ca4d9a28d186638ab2ed0f166af31c8123c9b244c323251986b9b69c615ecb28c47d1368996a0a465054f8cb1c34632a092e91852c6596cf14b0f2468793b48c81234a58cb5e9a790c791a822b4e387871c3c95ab3239ad746391f38e825355d2b66e33cb132cd71726b962619e42bc4d3caecc75d4e38785c9965d86bae4595898f6d29a4d2563345) (br 48 (k 7 17 0x6b9c69534c16668b1d351674d574d34a8aa7d0b43e9345d0552c8fa35cab344d34aa3469a6a2a935596ba9eae42558538e7a16aba46a6414646ab55e618a0b3d7628d0f2ad9643dae25cab639c6226ad27a9538da691) (br 42 (k 7 13 0x344ad15a68b3c5196287b2ce31ae679a228cb143d9671aec38e26438ba32d62d330a06fbaad2811146154215e94a8481616d35d2468cb44e39e8a12cd2338c51a475d2be6a2047d11446d745d96e598b33ecd69a79) (br 36 (k 7 15 0xb12e45d194284ba4cd754d1752ee9a9a88a9eaba4f4d35c9c65d4badf56d13563d75427d15d5ca341f4ad38e9a2f4259a8a69c7410b733cc759d5b4ae7a9aa9b2315a71b4f1a0cf6395ea122687b4457986ad38eba0d32059ead344e31d68a91) (br 30 (k 8 18 0xc353c4c9964694a58956cf1730f13d67986b70b34a96230cd19eaba2ccb926ccb30d1aaf0d72dccf51a5c2bcbd65962558af2ac975b868996af25cd7618b72c4ad08d2854156abd9e91156e31458ba7e9ba4e8f9455b88d5781fd664bb3ccb30cb127aa6adeae878af264b12f45797a56a544bb2c9b38d22d309516e59b44f2143599e66a35c4a94a565654c922a2867a4695294912cf041d52a52b7bad0f23e8ea52b45499e93dc684ab5a689e4691948d9a62cc9592a4d96735135afa66588c443e6a45164d13c9f69a0f2a15a433cb7132b319e68ac4f27d0cf0a13cc8d699e9d6ba254a12c44c94d50acaaa9f42562ea78fa4c96268cf49a34c509623294a792e97ac7) (k 8 19 0x2b48d55453535a0846abcc728e4627aa6ab4a138da78d16289923ac87d2b428a369a0baa325467c4eaa11791a855f15991da491d546b942699551ed8f379e9c75d067916618e44a9a46991a81568cf1a445a84d7164ba71d142bcd34a96214a409324a9a34512a68d351a22e4ca9ed32ad190d38b9a2cf12a2c9a28d08d679a22d294e39e84190271cf4ba3e94109f9f68287c4c5055f43d233eac491d6444ce350db48b9322e499518a331c912662755162acaab45162595321664525c3128d434d0889c6d328c7197542344a1919230b569616ab3d12648d0f639a6950c738d4268972751a633cd72bd72489328dae8b72bac72c46534468ae4a51665c96e619ae1187f1669309f5555d4f54247b3cd126a2c9a29eac459a645f66a2ccd74aa7aa5638cf45899294b94b89eae499295765344c962c75a50f699f6ea79))))))))
(br 66 (k 6 10 0x91b1cb94a59925e589a7612a625d8e12ec754e1e43cde31d560c245ae455972ad54da7410692e58e5d90f659ae52cdb69d546395e5d9a66b95a2ac6f2c59719) (br 54 (k 5 12 0x23228942a5234619ae5798f3514220c9705c8d465639aea12ac63c666a7189ac64b938d4a9d) (br 48 (k 5 10 0x2a957552558d2944b95655451255a646a743485bb1d722e586599226b85ba75116995b35) (br 42 (k 6 12 0x146aa4e955294532312f691948d09bd54e35da842953b1907faa92a556ae38c5096668913659c7551c69548b4c34ea6556522c295c8d4146465821e0ea11ed86a32bc598b92856e888b165b4d3b35) (k 8 16 0xa098e509c695294464c74a94a2544d1f5cd53428d2b8d9a89423275aa8954670a71aca34cc7196a32c44a84a3ab6c91a83599aa9b5d142539a23294a4ac1a9c45d134659a84ad54a50ba438c74a89558a9614cd63228450a324b855b1caf32d5455a3295050b1c59b4e0e2cca75b8c3658cb16e59996d32ec4a518a1186d33acd4d2284d30a251d542dda68c8d2951420d2c74b9a60cad34592336cb32dcd753863a846919483b4d87352957271a7432cad2dda65798e2da75134711946b99614c6432cca694e8f4639a62b258d743d051a85025c8ab464e21b697a84712c431d426997258e54a9afab6d042932a766a284b9228adb2816735344e34e87abab4c2beaa69a34ea49)))))))
(br 78
(br 162
(br 134 (k 8 18 0x1870f13197a36888b11416494253cbd5552c97a6251c9c29b33344a797a8e3455661c3d96af2cc51adc47d92262a68c65bcbe1e26e559931f49d5543d86bb14b4c4ab2de5e2de368e8534a557b24ab8f829a98b2c8f26d5e5dcbe1edb0bcab2792f234973915566e0a7529a2ab1a48915759236b9a0842d04b95254229ca114a98a9b1114e3c9a2992dd922ee98cbd6156d4d50e1ec71795245196ec98d99687b5c5754130d6e32559a688fa4ec3192d18d8a73459649e22d3) (br 98 (k 8 15 0x64a3246a7c07998a3e1ec309f61c1cab09a92a3dcc50761a9c978f227ca643cacc662e538839e4a692e43d598389f2f09f988f62ae0ea30ab3ca329561abc30c9528e3255acc4a946b71962dd3f5348314a36c3d5510fa6b0e5e0f6c32dd46bb10732e964a84fc657314d8ca0c52a0e98d2d3716f0f51868c64368eea35db5c4bd2947cd7879566491142d1b20e234da52c3cc92ad46db098de51122e692e437a5653a2e68ca434d261e29d492acb95088ba5693a3f35444d19b90b354d110787ace50d2c25f6230af2a7aba37a9a539a2950b72acf6838ab5288f59a8e32c7) (br 152 (k 0 0 0x0) (br 86 (k 6 12 0x146cb25ca115e15ea116d8658b54ab12e9b956b31aa4b92ab72ec5463aa594b9a91723ab743c59a7d6223b192321ea648920e8bca4b99eb4c4a57d285176988fca4b9a0992db) (br 82 (k 6 11 0x132ab21e449064591a464b74b8451b46392e9955b2c225192658e32d5e59962d10369e6322ecd132cb12de1ed7176e3) (br 106 (br 113 (k 3 6 0x2368b9a6b7344bb) (k 8 19 0x2964465f072534d12b4bcc383a8556c727c2ad1945e0e4669a5082044f8398ea125c4b91a8f02ac97ac9e5494660e36a55864dabc9b8663aa1e50ac42563203ba4e7950ab2449334124e85a228b9122c53234a933717928f4145d2a4cd0745e7a2853da59631963946b3023d368da57196386f0958391e0f3412571943d8e51b0d42282b326d56b72b644a9a9f966bb14247d1b1a3290f37928eaca6a99a08a0a56af1a2a795f3d52cb10b79e962bb28e324bcbb284b730cbc8d294833b075353f26aaa79acabc41d5f4b1a21a279464dab128e1ecb0a5a7aaf21c63ac4c32dc9fa9abb29aa7a7ea38c90b45d7929a9fa7b199b88ba16bb32cc32de1ed704ac7c4f60e4babcab619161629522494a325888da598152422902a4c667b17135134713c8d69916e3f91e8b5993d52c58a969ea925053dac90252e6a9922d96d3)) (k 8 14 0x8db221b4954d6f2791246932c89092b91465b996cc9124c91f41e9671aac53442a9ac74454216e4ca22c75c97631cbb6885798663c1cb76b93d142559a2a30624896eb1659c7192e6a5a7a0ca429514aaab752574b1425ccf60e1733d0491753268916b165814ea8a84b938d2b7514261cf56e8885e5b19aac29ea52a4c1d1b16ea5d35116db4c28d968d96e888db34d190a4cbd968896f5525e5be14954b8a334c9536c1a35565a572f4467e2146896e6523e69a569ac9)))))))
(br 186
(br 168 (br 134 (k 6 13 0xc72bcc329e4ea7a7e534ad51d3f8fc8c5095a5e98a688aa9571153587370f2aa9465bb5c28572aa8f2bc911aca92d313565ac2a6a870f) (k 8 18 0x29ab0a5eb7186a32f25c986cb14dbcc4448d13639a68891744712d4cf4e30a155523448b317aae8c34aa6ae48cb30cca30cf3230dec8d8e57a5c41eaebda4e4f5354c58e48d4be4b4d7204a98ea5cd5434f5275cb4f522824d485508954d4f3232475f247552aa290f26918668aac4d5b62b52ad3266f22f44452357d41638b72b5a6952eebc957b79434cd79da899abb235dec2bea6241d7dc4d5429c952b6f26a579508956b97d98cd59271c742851d448636aaa6a7a89a0a22123504d18ea2231d332854f4766a7914d5b51d3c9a6f22acd3264b5aa69792f49d1f9aa22a157555a4867542a08a1bcb0a284d74acd6b271b540a69e6f2a11315861fa924655e6f59264ced24194ce9e6f22e532d4e4452d0fa4df46d8cb29cbb30cb735d460f2c335d5ec99aaaac5)) (br 134 (k 6 11 0x4f54f91abf27286d3042a274d51d6e292c72dd478da87374fc1d428d6e9564aaad712951d134cd276595998895a6a870f) (br 98 (k 6 16 0x36c1bd191fcc96193e559665d96e45db60c236a52c920daea30a36596e5d9ae4aabc2de32332ab94f195f42acdb2e54ea1a98a592b19644f64653ec70a59572f66f55948a15f6b24ca92d5) (k 8 18 0xa15845cac3410a15c9296951264a9aa1a2295192a0db4649a6508b736c4ccf2d8832a13245c9b6648c469992bd079508828138d0a098a7f793c933231c71927ea1a4ed33a8c934451b5c50d1b2dd113c91930b1ca0a9ea5a629fac2a6a861e4618db4d2a2854132428572589927d332284b18c92326519bc8d4e3286464c983a22959ac744f966578c98b96e6d97641c6149d7b699c6ad06160425702a194b5271cf48da2e5544bd0451186569bc25e524d6f2ac9e64635c28d86af092d8b325e591665594dcf2a0b1d422bcb70d12549b83a9a91a6e48ca097b07509410bf5f24e7f59b1cbb55929123acaf294cd452d474dca0b12a134652bc933554461e22245cc394893cd511ac93279111475293f8da4451d4f5494a49963e04224711f4956389eacc95ab8da8795a61699c6d5))))
(br 192
(br 174 (br 134 (k 3 5 0xc928488d5585296c5) (br 158 (k 6 19 0x186948f24498eacb13235cd42285a6a5b542969bca5956a5596ab6385053e469bb56b39114b48da92e5b150cd44466ac4c6434daa5c9898cd54ad) (k 7 16 0x6494228519065c4e3264d847123269993115ecd42554b8caf264b222faa1e2493a66a1d8493c463b5512b853229ad3441ce39ab0aad107585579b883a7e992b5618c8ad64883b0ab0b1256c644fd464b92a6db263aa6b141e62e1e5238e8264952866b23132d31273244b1207d254d7a793323ac9c6a495988845e6e69a8652d5))) (br 100 (k 6 15 0xc48bb28c49196c25ea2220e5bd54354452a25e65d853f4466b1d26b4d12aad2956d2c2a595a8eada476aaa695553622c5) (k 7 19 0x41d1f29a53d7958411a9160cbdaccf41ce7abe93246b4b4927b555b49eb134d6a95a4f54d88868e2511354954d434507c4a6a291a4791554d4f37912f55cd741c3cb55a256a663a29b352555586c8ce3050b557d534ad172bd9a959099a848dacb52a4b54ad9e863d3cd129ac335e1a71cdc9aa22a68d2718a49333d444e36a95a1aa991e4e38e9355561ad3)))
(br 198
(br 168 (k 8 17 0x564a51722485ccbd0a32559a6a233538c4bd0745e7a4f6aa8892347d0f9a8adcd56dcc9355b55d4f4d3a484f692aea9a9ac8cd35e50f34828cd72b66a68abb4112f9a9a2c4d5549282aacf48d4c9c6d504ca930f0caa4ab3230a72dcd75195ec99ab143253232622719c562561534e34a825e8ba8e96c925e88ac2148a32bd924cc8d8a2846d34c89265ab1d19d6c469e24a3ab93256ac22949531636a1a230d) (k 8 18 0xc90fab692a1936d0e2a6a557b350e209230af549254698c4e342e1442a86658aa88d54ad161649329aab210a56cd4c31b5858ca922b6623251931d0fa6aaac529646aaa88858a44612824694b25c8744d07aa924aa86652bc929ac9232acac935ccc3c508c2d3448aa8a5b529150ca57923b493491d4c9c6d5034b1228ab2912e461614e32a94138c71b4c246462be51a2682224af699c6d8a8420ec2a4689a09c7910a10c2d394933556a8d5224b94652a284e36455b3d2825092a32d43446aa43d8b0d))
(br 204
(br 134 (k 6 14 0xfa4cb1cd734cc92f2bfb3aaca921b72352d0f5fd3261712315951d493a7f55aeb2cad065b1692a8d84556ba9ad0caec452f) (br 142 (k 8 16 0x30c5845ba0e85445721ab55645122ab2f28d3244441a64f2224492aabed246294699559274450735d1b2316e6a89955d04a092a146cb31c659469a90a4ab4ab6cbd119184298a4aa8caa961265119ab1e0e35e7ec920e56a222233589955a592a6ab4ce320e888659626dc8d062225851191b1caf4b8c54691150c44d8e599866dc1cb74fcb399658c9d5636c83a4e50dae5b89ac1d1161a8cbb042a560e5ba22c764844c792dd5183a2e589b67f196889aac72526a93291699351d5c75d) (k 8 19 0x15730d2f2ae97a156105fe0e91a3eade76b228c91a1e699af354c959d685fe9735566fa71b55490b35ec45315b449d3b43d17b3a2659d4b44c4d98f0794826c8965e741a92a2e50b0733b4311942993b1232ac895449c44499361083b1ca325632949931111769a464449587852e0f2b256a7c9ca7c8c3170795a1eaba8741ac92748c508f4a1d04924ad5b5b55594887a0e44e74d74c9c6d59ad7471a32ad2a241d5721e64c44839864faaeb0a239d132a4ab2d52b4bd142aaa322eea9c1c9f428bcec559674e22fb07325325691921471264adab8dbb08db54e864a51310a9924694a27596ad766ac5)))
(br 210
(k 8 17 0x42a6b1d2225c9c73d2b4c5434589c6d50972aca11a83138d35654758ea7a4d6aa15691c7535554e36a846792c8a8d6736d133558a11d519b689b155586924a6a22297290a1236534d2b335445aa2251925535585119e95a24669b548ccd63a47519628c544495869c691129aab2a4466a20e91ac3350ab2ecd3899624dd3f35e9729264c29279aa8288d64e36a94d46c52e52d5628a5a6ec555488af29586a7a7914a5852f17264c466a4d69a718e34bd1f06764e8f9e483a1e6ba66b271cd56d2f35525f492f2c4ab3116a8ad55d2f444e3107c49325c8a4c1d2fb78c788d54bca9269b563a09912f36d8eabd24b9919421571897a68a8d3364c758a2f4995546519688a94c525432d0a4c95a34e3688ae4ab95a5051d8dac288de452d261b51)
(br 216
(br 168 (k 7 16 0x1174ae7a8eb5531262c513d445aa892aa5554a4a98b0d0ca5352f3c9558695a5e84452ba5a5f356a82aa79979356dc8e3a0d5446fa4b9420f2c5a69a7352b4bd0d73c9b669aab1d34de452848e8288a868fd561a5698a1114beaadab2b230cb446aad38eae42ba3292b794c483afb89aa8cb444bcac228d2f29d3288c766a5285ba3f3556888cd56736c30e0e879ae5ba8c8e9aeaf62b24e3) (k 8 17 0x15f444b08e21b70738c6ba626494218b2d0b850b136cb72570a750c9bca52a5b2289d5410a4aaf4b18c9124c91d6484ac64c9949c735085254a78ca526484ae15b58ed34464c938e6a3a92aad2329191726ea9c6529a58a5d3d31c892a325a94a5b6534b5a0f192ab29899192acc91565998e61d2c648c991b6c41e33138eb145551da0a221073ccd49da471dbc8b75ad2347434e96518d389d54899a68d949c6d5232626aaca9714a66a719134ec88a8294e249938daa56cf46ba1e234a1c292347464ca58a4a57958543446ab0d))
(br 222
(br 168 (k 8 18 0xb8b0abeb2a8babaab99ddcb24b0ea44bd4d44592d4af4284c9ce991a692f5357b5929697d242869a88826637412b561c284cdad4d585115266a71511586ab0d38c525a9b0a22b89c60f244a9264a54d35f4e3ca84c9793ca932325e71696c96285cd85112f29922441ec288b24bed26ab1d0b9524e3caaaac294a56cf48e8899e8d2888a0a473d0f2a0abab8b0b35446b21e4d31a24ab0a5ea3b4144559bc9c6d5) (br 60 (k 7 17 0x232649c73525355132b0e1483a169fa4620f2707d50d424ba7f0f17f55e569bc8e6aa6a22734a155405dd0e75ad6a543351b6524c91d4a6f271b54296c73d9b634893d66a6232acd3471265866a519b09615348cd0e3a2b236ca4995e51d6ab1432d1d5550a4cac2a18c5a6a230d) (k 7 19 0x44432622c4c754d2b464855a8d574ccc78eb153d1295649938e82be91aaab54aaa7e6bc345b5425b459b0b6167511aaafaa08c54f692c889aca75223b29317123550dbcab2315354c8a0ab2c8b54950aaa4a1b554485ecd495614ad3153d8c9c691)))
(br 228
(br 168 (k 8 18 0x38cbcac2618b0a9a88de549be8cea5ea6de5a9c88db1865b9aea314d445866babd9229aaeb257d1957aa08116c336d46c92655a25e7950559525aa71cd56d222718d741c63aaf2724630c8b50afa56d07a0d6450afb4938daa3554938e6a3554a38d5b3d0c735e46324ad55d119a90a36da6a0a965057d284d312f3c9a7791a7496a835d462d9225f6ae2658f232925ca6a4d5934b62c7491a6e878a16470a9aa830d) (k 8 16 0x1110c9b08c949e2206ab692b195f4c9193415ecd4e3049245279aab41e6c25695f25719428eb850c736e4650d138c8d745cc7a583cde4b0ca5591435ae264aa96d4a52b08abe76b31906b9b4510c46151976c99ab14113349073cb0d423e9491e52938e820f3410f2d3112349323caf3238e8254d288b2279564e34a66ad5122b0a2218ea59a61875944483ab6a5ea5713ca846247f55e0e6564741644e36a9199a871d04a156cf43c9922dccb4fcd757d4b276b0a870f31d8a3a90a189a6a36a1644c91d70b0d))
(br 168
(br 134 (k 6 13 0x2b250d351114d91c74ab8ab9e73a56ac2a6a2229b595099d55e8335132265415e69a5684dd3d4ad8e8fd0422d724c9a391284c58dac38508ed5ef2a493d1b69eb2f12b0949a189bc8d3f49e2355) (br 142 (k 8 18 0x2e4226aa569aa628d2344bd15a88a54750ca850cac520f355c897946991a6f25f69229c8b30cb91aa9aa25424444ad0797995b39ae29ac54d5b779224993c8b946c8c265a24a90a146891a5aa62849d8e51a826d9e6f228c29d42aab1e92ab0cabeade888d12f465b091118e4fa8cc32dcd72b52a179646deb0d550a55d2f16e2f3235565f612b431d2f5f6aaa5c466a36c35cb791a96a32bd8ac929a5689ed84ad445579a89555d0aa589ea4ec71fc9127b574c6aa6ab4ce3) (br 98 (k 7 15 0xb090a88842e751158441d2fce92fb092f6a92f4ad13a69e421e6adf489d34f269bc852c93a27911aa97ee4f24bcca576ab794c8db186539766d96e535576ba8c61a966babd9243c996446765e89a96c9d484297465095c8d37ce9aa1872352d13a69e4cea9a99137a6b26b22977d2aa509924ae769335) (br 86 (k 2 3 0x69d24e3) (br 106 (k 7 19 0x16747d7938c52e468ba3e97843f2299e75850ada3ea12cd86a79e491a9e93d74ad9169997bb90fac289a992f2aed06b271cd56d33abeaf35552491a16aba66142c720f3321757938d39d863a24d234c141599af9162497ee57d0b7cbd12a6a858e4be66bdc8c9b9a64cc6c639a70bac831e46559a77d0c791a6e69a869271cf44bd3daa8d2b691abe9555f6babcab25e4f25e66b11) (k 6 12 0x31cba88ae5856a4a514aa6a2224d64ce95db09a9889a9648811846762242ac2978c2b91a6f225e64e754daccd4e3))))))
(br 60
(k 8 19 0x585351c7430c9429194aaaa38c1c42a644a9c6389331b27e93b2b11095c2d34bb93db692341dc56b6c22d6cea36a6a870a21e99a6f55ca93d5346d27ab6cd5331f78246857a1f9d5b49eaae8da9ab68dbc123aa6a3795a09730c7618fa68a6646c8c91d0464483e8646898a12561e4ad4344d0f5b6833524633a3eb9ac2a86534dac889d050b21f35534659ae878c72bd5f52ca6c3cd732cd350941e691b29d48cecf4a09419ecd5322964d92a16657a970750913c8cd452e53550d343e6b1111369c76f271b548994332d4632cb744cd25d91352d59586a643d175ddb630e3691e57c1d860db91aab794a483987198e91324695a27596a450ca452d799493355475aac5252b0af22f34d4752962929ca9613a9114aaab0d)
(br 36
(k 7 15 0x9a8eb1d1495c59144e3b55146899b6649194c464d666ac511a648eaaac353d2829ea224d54d5f6b23494113dc4d565271b5462830d8e57b551d43486a3ac50c5aca8288cd54246856cd4751296a93355252c55250d878bd1d4d1614ad31632083a847d2649b3458e5796e5d986d5559c691)
(br 24
(k 6 14 0x9ac74ad4f50d1866da628ea1ac538c505a95665271b5434daa8698a9a8d32ac8d504d2e08c54d7520696aca51d254c5c4af22850d5f6b22542857b352b4c58c9c691)
(br 12 (k 7 13 0x715351130a28c954cd13aaa6b1d2b41aec99ab146498b0d2aa8ccf426b591af2938e821138944469265715e6aad501c5431d5552a322b0c65594a4999a9c6568d135c449a26b933411457d13d5351d5e53534a84e36aa1a2858a91) (br 72 (br 113 (k 0 0 0x0) (br 140 (k 4 6 0x4d4752544a933852b49a92ac5) (br 68 (k 6 13 0xbb3d154889a5424f4a2d50a08a2d4cf5ab91156949431d4342ae83a82b0ca5aa888aa8e8a5b569286d5450b2a142d5aca3b35) (br 76 (k 3 7 0x6891a6bb54ad434c5) (br 172 (k 3 4 0x354c54357d) (k 7 19 0x41e469b9a73d50a3ad523ac54d57d04f60f296ad54284956a95a1439586a6b110d246a6a628c520e292ceab6117d235376aaaa62f0429b296aa1a62a6ba9644354d21aa692f6aa252d5a6831d42296a150652d524659d567a62e248ea1a20e88a866a11d49d43114d50daab2379)))))) (k 7 14 0x851c51118938d0a3a8851c52a9aa231d5348c9929aab48cab26495a264b91b6c98eb143258a3a92a312cb446ab0d05ea23291a4b926519aaa6a56cf452e825067a889354454d5f6b234af214b4f7135505195f3d5373ae293d257a2cab5341949c6d5))))))))))))))))
(br 162
(br 60 (k 8 18 0x8536cd31ae69ae4990974fd0738e6e38c99698a68e3b6b446bac4535a2719a6953693d23c9b1a655a84ba28299936143354648126d324a9ae68d34688bb6d42b542ecc32ccd36890d5c8ac932855892a8d033cd78d88528d6b31d4d95d042858e31d726bcdc56596519b66b93213397da4992d75942c3e1a1970f122d54dd1a9ea32a5067abd192c4b734cb935c52cd350a45aa469c71d3248ea1a1928d0f45d435960b25d5b43d2348c9571d435b621b0f11a2eb259e43c8eb5d3123286b2d7641d0f33d1b232b4a534d0f45a69b6d1352866e2e61f0d107536328dc758e1aab4ac24a4995a69b0f16987c341ab292661e8d29a869aaa14748e91a8d8c32ecd131c689b51d2369a0d1268ca46d34924cc6522c5) (br 54 (k 8 18 0x4493219f192ac6d92a58b4e3aad1d46b9a62241eae421e32196af25d925897255851b24ab6797611e6f1148b69c755a851a634d7268962489928d06898f2f55d1b33e8212299bca92b485086233b1ca35c992a538c5892a34cb1254d78e851ae863c64b134c51b68b92651a2b48795a3d1442c85db4652ac9c7411c7370952c55a71b4c8d48b5451a325884aabcb16b86f5594f34487c5d9e43d37465b635ca35d969194ab285196384ad1f948618b64bda4511c9112c8b1a4c3c478e68d895578a327ccb2bd7663c6522c5) (br 48 (k 7 12 0xc51196297248974a518a6894a31522315768d4f42561ea5a6e06d986bb4889157c649962ab418a42da4659b86bcdd1a4deaa2b48d95665ae68226f2f50c564b997b2e1f0d18e2bc9521451a7a43aecc71724ab5632176ad3568271c74518cf568ba46a6a36d766394ac9) (br 42 (k 7 17 0xd115e58946cb30e3204adb1753d254b169869186892661aad1d40d2d34641fcb7658cb67a564a9a68fb24449730d56a142b61a435224aa3431cd135e6e4bd4332cad5361e64a94e311a5351d26868a354d4744a4892661e9b8b169ab4719a73d48b542161abea9a5685dc745d15ead8c89115ead17497c361e2b592c5) (br 36 (k 8 17 0xdb698a134daaad134264e36a9628d0d3a48d36899475232559761425c863416795d2059236cb169833e9669a5e58c756d5745c9a65d1728d6aa148c956518b1699924a541564856a8eb351422cc30c8a892655a3a8b12e4d326e6997219f6934d12a4ab50a64c3424486b2d592ccd6619ae21b0f2ad62083a36ba9a87a569a3294354926485a9a59c64579af370d74dcc99f90dba9168d91b22d6e559075793f25d076588b93268c3d9e85518db43ca32cc1ae971edb651a1576c5) (br 72 (k 8 15 0x57c64ab26a4aa8c2be3255d2c36d3d2c63230cb11488fa0edb254b134932d312a2c912558ab25d4d4f58e5d8bb0a12ea9ac79b82bca3949124cab45d974c78782ae3a468ba5b916a107f2252a1134122d624cab5a62ecb7175c6d511aa6889524994dd5aa5045a9a68d65115290a2952abc831da26ba942bcd3b496628caf61ab512285791b66191251ab459a34d20c728cbb55a1ea52b5330d11a4c8d230cd72c49511a8e95a3991ea314657aec8eb1e325446191a28d5aaf146bb31c34c361ec5) (br 106 (k 6 13 0x18899699431d252889191425cd04d38e9192acd3269c668da5511736d0891a51938cd1b48e3a8d3438d5e5d9a68d) (k 8 19 0x1195444bb24ab2dc28c976495653b3cbb29650d4d4a53b6d962d314e6b9165596e0c48b6599e4dcab2dccb33f32ba9194de36475554dea221f2f28cb121e28d92cf1922c972aca6e4ad4446b5d5e10f346d2a8b6ca35d857a36a8d351d63b1432732324cf2bcbb34d5a2ecba3269a4745d536a33529446d8e6986dc6d5753446d4d50d11639af3726aa0c3c68b4ea236ca0aaaa59a799225c95e7621426891ab952469188d70cf5d96e69ab49534431e5e8da86b914b4910f2acd35692a6398a69b4c34e3))))))))
(br 98 (k 6 12 0x296c1c8c65554aaa649aa235906d92a4bc755553647691539187d434b09b66a534998e9e447caf86853a8caf8ea348ea6a1a61a2c90d626b23ca842ba42a666ab4b12a4a230f) (k 8 19 0xda46c8d1f68b0b4d068da69a89594a6a655d38cbcc4549564b4911ac9c616e639492648d5797a1945d234bd5dc8c49cc741e46aaa96ab15e5597a17ad75d95d63cdc2f549448f24c92ad338daa16e5d98ed55282d25dc8d37349a634ca34493271b555b3d07d4ca5e4bd5a4492fa4a7a03ca856e57c1c4c9ae28d434d07d0f5426bcf6b229a6ad657b35088cde4e32e1e5647959cb72563e2bd0f6d859b2cb730cbd6b887b2c5ba1edb14a2469e91ad56897a32e1ed75d8a690a88a9e53932a50891a549509aed514155556354755564642a1ed1112bd63895b0a6ad049ba566ad350b444790cb6a9a3595e46ad25a70d025f23bcb1244a922be96d1292950a35596e30c7957a82a134daa4689534c6aa6b4b50457a2469aca46a655a246a09a7695e9c71d))))))))
  · exact (br 150
(br 115
(k 8 19 0x68acc852eccf2e40ea44aa485a756653956578a94d4c7619c66784bb446d31c23ad1a1a74b338d7210f25da24f95285648d14e47d38e9aa309d599693686d6394e42826d0ad11d443da29d31ce35c8852cc9f2eca76490f49d1d131879fe93a3b0552c28e173d1a253a66a78a655c4ce354b2c638fe488ca4e8539c6852447d2754614e3fc4c65152649d49d22695a4767278c938c9d2e889b452b274e335829e2687a3ea90a92650ad138e0a44e7ab718e71882ae48d1848f92e46ce5a23e8a352d9248c944e60a8988ea8c526ba99a57131969ca4b0559a6e43d1d04dd0c7d4c48f87a170552d1f1373e91e8f93347d6695c4d522cd3515e679670519667899a74972ad6695c4d3ead)
(br 94
(br 154
(k 7 14 0x4ed236b98f3f1ae63a2265c9c61cdc89a762fd13276ae98699d34f61233f0f6a0974b12896750ca6b2d113682b4c3a6c4c8715ab14493950cd714d8997eb717e58b2e470f18e2267b1b49cc8e1edb162bfa72a18d15845bccd4123cc31a261ce62616e91c4cbf51d5365c7c9ca9ad4a324e44fa46a9d344f97e5b9ae61a785f1b456a2497444b3153a79674d458a9d35232dca6b72a9c4666ff)
(br 146
(br 113 (k 5 10 0x13b4cd274acab9fe162ff2fcc75194b60d0a2fcab4ad970b1fe3fd0a93a6695c642de6e2de4f1b) (br 135 (k 7 16 0x4c54116d9196751d3f98ce45c977a917389464519b6bab241ec6dc8cea5d962a9061aa57eba9628910b3d8b1a6849b24a92c6462fcb144924a0a9a989234c672c48db648bf28c35548a231254afd1261030723d2a4ec0d45316a57228c5cb6c54aff325894129ea0d3463a7f31c482b64530d52bf2c512534b18c9b45f94658889c494d8c858c8e7291) (k 8 15 0x4ed232aa869664e4b198850a633715e9bafccb63aae262850a991a9a98a3ccb30259a633755dae113996a539324b306d63cc64e18ebf244a9324b14e4db8fc2c48c975c8db64858cfe322fd121b642d1fa68db5766291a7eb913f5cea436e6291a7e44e64aea861af5350e7e6c69b19368a32fcdb324890374fd726d308bf36ca32c49e946558d246963231566ba5c890c75f9466dd3435e2291cfd522c5396a59913658c6523232d494654d3454d3b8ca473f43522ff)))
(br 170
(k 8 18 0x12748c44bfcb342ce308eae626509ae7f9969c9c74f1c6a7984879c623a71d3d967d1fe718216262261e71b2d1630887b2db11c4a4dd56150d393ed748796e71b4471a2638d0bab9134dd1f3fec243c89adce3a690f38e873330c48e4e226a7a2d337f9b6272a6c8d311ee1e344cb858bf36cb743d521bc6591e4d9f42fcbe8b07b48e1e4bb450a71a8c429472172748cdb2625992eff1130f459136190f2754b2463d92e59a8d3d36da311)
(br 178
(br 50 (k 6 10 0x3fd0f2b4e33623e9c629a145498425d6e9c99671a2c8da8630996718cb38d166d0da87a1671b44368a23d91ec3) (k 7 19 0xa915271d3c89a1671d044495225d5a8b1661c8fa348975498444b0c28cad574de458ad619b46da5689a3a859c6216ad2568c939466268ea16719f6ba0db8d8a59b71b4dcfa86a7eff47d2b49c659ae5fc3c4ae9aada7f1323295a4e8fa3a6d91956e268b38e9e43c89c9cd743487a4f1b47d4727e4bb6c649266daea45c2e820a394add6b36d3b35c3d8da44c3d0b38da285))
(br 50 (k 7 14 0x3fd52a59c733152719843fe667d2468e9c74f30c898cb4e575a79c6474e317e6d9c68bca8e32b4659c638e374f298b92fcd716b2ae525c9122e489caa2ce33086da268ed3cfa16f131114f95b0f0db2755e5893e9c99656c2c9fa2242d12a392e91e54e368898e2561664859ff4921e7fa8729116a91536938e6685) (br 186 (br 42 (k 7 14 0x10d222a4a7224cf4e30be0d2ad284cb35d2e32cf671aa45a5391a4e3388a93ea448d996889c66d29ea087f9bc8f8a7332e28b5691d15aa191e5f8a66bd041a55a15b0b36cff43ca7331a894d256153e1a124c9164a923c4b95258ae4d73e9114352747d1b44c5122697689c685) (br 34 (k 7 16 0x569f46f22ce327238a22910943e8891ece354924c30e2508f45495a209841ff1b569c647996889b49d04e9dd4f89a965883252e549231312edb2c55a18f132c5120b73fe266dab51e26e4b98f1336c874d90f28222667132c5ae197332dc549bc8b2bb115f91315b0b689c685) (br 26 (k 7 14 0x912168f9c6a952cad9aea58b28f984a09c64893a6f11235cff549f42849f274a92e47128e369c95ac31965f9ae2628fafc8921e5bb5c8fa1ecb16ead0c30d9985ae828ea2291c4cdb14d57d23a7bfcde14c7fa1e5bab489a242ac7f89ab65190ecb16189a96d73e8889b7131af0b222a3a82369130f689c685) (br 18 (k 7 15 0x2b5690c95698511111448fa910b34446d1051671942618de9d1565c947208b7448893255a0b26b9dc9b2d2b92225ba24a58748796ead99898ae45cdb4892b6b8956ad19688a9f0d4588990eab1129f36cb128c65a6c4792e44962b90c2589224489220ab4fa09264ab4d70d27d2265897e893788fa265bcfc5896e8922697689c685) (br 10 (k 7 13 0x429476d4f41c4e330a1a568bf136a321e89b2c44adce321ead42ccc88a9aa39624453e8e9c62bf1336ce3a09bc548c92a458a24b926c5c95220ab50a7d1114352747cb735d139f8b1449134b9c6d12369c95ac3) (k 8 15 0x1123938c690398991f859fe6b86f2c859349c6a9112a0a661fcd73e8859ff331fe3d9134f504e35498649116aea9e0ea82379863d10bb49c661569167390e4e31ae7d489842cc92b4a7234828ad3331668b1bd727198646ccb4448230d429d0c31846f8d8c322d1e5070a16999a8261c6d5a50471cf47fab5964ce226d24636cbf14d998fb532c45190e184533457e6dd049ba3e86ca44d97e6bc461e14d4c56e64d0417f3f5bc7427da255c44a0a228edacdb13928cada0a3b238991f4c56735c8795b330c965ad699972569f45797e369aea68cb44b445f9ae8f95a8b8592314432cd72e4fb5d29aa3a465885fd353e1ae7d186a74f087ab69a88a365bccdfe435c685)))))) (k 8 19 0x4c46b4346d97f1f49cd71464385256e64d05292ae9cc8d3b0b748e835d21e6397e6bdae2615a8dc7db635cb92fd0d7f9c66f0d78990e2dd7e6d848e3e63c4cb136cff2fc5bb5cde719144361e2fcdb8f9ae43d391b71b65432e1e6bdac879af5d38cde534448f863a24712b56e14d13464d747c8ca9eff65897156ad1c6722630f3fcd7889c68b1372fc6b47cd789858afc8fabcd78593946d111b45193a58c8c8896289879c6d1)))))))
(br 86
(br 127
(br 84 (k 8 16 0x82a1a2a93f1550d37a6b4110d37dac3ad74ab93536a1e51905b5aba7d16e25d5751e0a429472de6b331114e66a2ee0a9921a82a7e4dd4719c976dc944148291455146855953f0a322d0a2ab6d35a0932214374d6ba14d6da0b575eca357482cfe4a16e9faa70534a9f9b68520b9527f25226a4a3e91cd667710a0a6675baa1a1e9495c55322c990b751e92a9ccd0d829410b7bbaaea3cce6b9d286a794d46e8225c6722da72dd4799a6e3324bb6d3f4d5494c825d3759976db1b68693ebf4f64b45) (br 89 (k 8 15 0x8b4155d4953308da5cbb99965ae84ce6519928649993382da42648b4ce6a4ce0a4e5195750d92a443332551632648c4227194e5414ce6a8284ca326d928f425d323e897458ea9a8994d5221564c8d28c9b64a26a5baae3aa3692a6e9799924a0a6627e516326d434c9928a092e994cd253a9414ce6a5516b4cc12edb4f5328c8eb25369194e529504a496ea3cce6a610a4a7305a09054c941a2a6a28a82a6a97184bb999194e535616ba9d) (k 8 16 0x17e99d344ce2657a0a589055bcfc41545649625059e4888b5844597e855b8b497ea2a6b332675d889414c55d659050c2248d3896e599244c992c34534f62868b1bc7d28d2e21e6f1f59e0c9a0a9e3b92e6f29a88a2c233655350a82a6a7d1992e5890c89299019cc892216a6a14bb5ca3325368a30ee2baae4ce6e26519bb88541475b49b49b8ce5f0ee2b8ce7b31686882a4ac9a1a5c9b9192e68689cfc4c97331309195145f25c53cde4d5323eb3c4cd2eb3a6e8faed221054ba7e98b24b12e53adb)))
(br 135 (br 104 (k 6 12 0x4ecab36c4f8db1ac9f2c56e0c3051fc6b2751e7b07b429446d08559cbb1434953564986a32751e588ab53925366cec155f23) (br 109 (k 8 18 0x24a515868f23e4d88e1326187e2ba4b4d479259f93b98cdc47a7e91d1c6191e6712530d1e339bc2ec9b2bcf6589922f892a3e46989dc15d773b861a4a57ab94d4fd319b8aba366da3afc534af368f6989523a9131dd3a589869f11951499a4a82a6e88d6c4797e89cfc56d1e3b97e89c8cf62748508f4290548c8c4890b3f2889d2c44326662b726a3a8b39428fcd5454c85ba73055d565155454d68247d314364acf) (br 84 (k 7 13 0x28a9a904b0a3e9a974928a74350a5366b913224fc822eaf6ae88fcfea629abf33d239ae0c67965247352157f6726c5ca1a8d886b672321b31143a9a1b3f0ee939eccf349314d53f33c64a629ad368a1699987a8928a5ca1b31282b594ecfce8bb27cbf16353656a4a7e91adc5ba4acfadc14538b3c6cb92a29d8b7a0c353f8293f6cc27cf667e766a4d6cb13) (k 8 16 0x12744ca72fc245238297e89adc50491828ba275625f85d91648893b0ccf36c14539865799ea319eb1a18a0ab7292e4c92446d659414dca9a83492e4c98d836923233264b0d0e60e6bf28cb14150a665494fcb2d7464a6f0db4935436a227f69132a499351129354667223264a14621cd27102828afa48cf9aa1a8524842cfc4d7232b43447a8c64a6b132a9351966196f0519667986a305f4291639a6a86afcc20c23b88293cd4a490236a1a9aa7f0510564986a32c53a9f)))) (br 137 (k 8 15 0xb9584b32850d053cd142952b7b28b71867542eea30cb79acdc8598642c91464ab30c9f5384fe4694925351498695268966915bc9ca0a662a45b94edb4349191ad14cd0a1a2919b699a172a434b915b5256daf8b736e8343143a0986688db610b96d952599a34d32c68a922de82559866dc6e0a054add7d326830d2ad3f282a794edb42c86b0eca0fe5252269e674d14e4b859a7f335ba6f430c3489233fce66b1f14f9b84e2b8ce538add94618b61bc16d21d505518c32227523e47d414b94f9ba4e88cd4a1a82b5987053684e69eb5a8254cd50515d3e932b34889f0b76d8bf2dc9b28d524fd3c49e9e9bdaca78db4b96e9fa4f411435345bb492251a9d0acf) (k 8 15 0x8f2bd6e1a4a14b8ee6bd0d4c57f4f1862157e8ea8e889254751167cdc4c55e5f898a9e3bd0525678a0b3cb34c56e2cece9b8cf2ce8e33cb31d6531f2ee4c50d25d4e0ccaa51988a9b4526286c9492a76859b8c34ec9ccfe8e28d4b4142453945a82ae9864ac652e50d92afc88a722d692d16629192ea79392b4e50d236a6a73412e286e542aeaf2fca76da1b250db24f055794ed18f9251929ca232b27b0d524ae94e4ad0d36e4a435873723693a7215edb2464a61c7c50a82216bb3f67c2d35))))
(br 78
(br 142 (k 6 10 0x16e4f9b61669aade6e345ae1b6a4a6ab78fc4d271666d9a24151335d1f65885516230b24e539aee3) (br 140 (k 0 0 0x0) (br 130 (k 8 19 0x53962598a7add73270b35b9569198631e371f27226a9f4344353531cf69187d3687b1b4ca2ad2306542d253544aa59632d360faa92656231d5d4d4112851756e48d968d98f0d1890f685535395ba221ec8d658bea95cc3c22cc331d72648b1246cb1b51b12365a3664b1e1ed705ba230f0a31f46d7259b6c65a8647a225b826c8f1a4fa44aa4c9136c2a7a3eae46494eba574cb35cc2166479375d35cde32c576468fa3654acc892e5324e486ae46596e9c932a9a08b926c63a6acba7863c4d1f07725d47a1a3e132a951cbbb9a7ab314638a6e66ff0c735c4fc3ca747ca3d0487aaf33658cb43d462cd411676b30d338dc2c8da56e3) (k 7 14 0x8591a8aa0a6b0f36c59bfce3162286855d535899b644cdb8f842a6a7d1728b7f9c62cec2b71ae5acd785a565acd14d468c2e4e8f94127cb14c4a387826ed68b26aa1d05fecb1454d4db63a56918756554544e4e26b33575ff11146589b685a227183e9a288dd4e34291138e8b1b))))
(br 140
(k 0 0 0x0)
(br 142
(k 4 6 0xa7a3e2de7f131ae215969fc2ce3)
(br 130
(br 62
(br 66 (br 113 (k 2 3 0x11b33cd7) (k 7 19 0x4f98ea90b754a64549fec910f5b9760ab4499e41adccb4598e589261066dadcc7519324bae416e8954a1a6385ba1ea931c9328c975c9228f10d31cdb42d7248932087716748954a9c9b0ee449724f9222e53264b5c21ab748e3e6384cadc9f21c431445f1b45b9632318f3f879b628e16d1)) (k 4 9 0xb144429c351ee1e6786932dfe71aa4549c661))
(br 58 (k 6 14 0x1252649118e869c68521a449965393f1b45f33c8311629a249b112a7429c638ccaa90a910b538813097c28cb1458c24c9ec2c51653a16cf21a9a9133fd0b54a24e342ae44d57265952c9) (br 54 (k 7 17 0x38e3685494519496596668833e4a44914224c7658ca6f10e5798e44926d1429c6a917e47936599992a454a15a299068c6cd738c8b42842c6d3224698b1259924310643916442a241a2654350aa95a4e36584c9ae85236e392ac4689aec9) (br 72 (k 6 12 0x89379c68505195e5498f1b428878ba892b6a2aa4595b885929c6d10a7468469ecb325da2991323290d38c4c9350ab1) (br 48 (k 6 12 0xd13fc28db646ccb087c4a36859b7258683dc3d1342ca6e0497689c6b90c96d93e9906921e7fb2c88a9ad121aa738d528d) (br 50 (k 7 17 0xc7b88a7265029a844a6497689c6b91c65bad69294e1a54938da2092d123532b108d2e48f3449b2244518e5f96f6363c2169ac797c29d0a61b3e1e33c31da24ca16262e2bf26ccb7f9274351f11a98a1b2511e8fc6d39859c6a9) (br 46 (k 6 15 0x639b6408c736d4e4c885c8d4d16e891eda271ae48f8bf29e1e2eccb2e5fe679c611b3fd0e22a165f5342f8833114645936499ec5cb3c5596e228f62dec6a6a2685a24e342aa42ecb768952c9) (br 42 (k 7 12 0x8fc2d1311f2646a33d1b92a1b0f17234bfce30d154b029c899112a93464a718891a264c94494e3589c45a4946f344c92646a0a754c949924ad12c4e346871ac5251cd5c91a71a4ad111292b2444a649a32c858b7a0a4a2dd0b25d1642d4eb91524492ed138e1a85) (k 8 17 0x4c52365a7226d24d729c691966b94eb4a24e310d4acd736d1f44d0b459c64345921a6938e4a36d2514634c346d98f5d28335204e3378e353ae437ab486b235345191a4d9ec975c9450f6859261e8d2b9545121124d5b48d9a69235dc6d11352692e53a564f91236c44cd4815c9495449fe645ca2497235a2990d1204409a23d0db49cf6988d12f99e4d5c85cb4468a7d12c91110a74c8d4b243da2494991a482719255251226492409252dd2747cff42c688d1869bd2364a14ca71ac8c48cd11064b4d041164bf310d62ec593b9062646a5c90f47cc7689367b0771048f26d162e4409dc8f378592044153b3c1e96216a24e34288938cd1053db5127186a2d17e4790640912205666894e71a348aa9)))))))))
(k 7 15 0x4cd234fdae5789fc2d7e505954ce3e10b23878a2b2a8b28b417f9c6cb099bfd7e12562a59b618936d0b2354d41878851eccb28d4b47cb12a63128532ca32c45b91c3d5252ca344898a8d4b648d171c943264a1932557569b297743cd7a0aa62e4c99d83264b0f33d27919c71b1335152b54972ab92228aa924454922bf9395e554af496464f42a4c9aac4dae516366d85ca2d254cdff11))))))))
(br 156
(br 115
(k 8 17 0x129216a7cad3b1471bc5f1fc9f3fd2e0debd524d11fcff4ae0e07b9abfc5f1569f59c4c2f48583a632512e5796695c6441ca735d3757aa63f9074ddff23226b3a571f38c3da0e6787b2630733d4614698a3ebdba891a3e9d09f4e8faa691a79ac86897b235352b0d1526deb0a570733cc78989f9aa4f98e67cad314960a71c3c5d566548a95e98e68a922cd0fa999e9a9c648c5992e54a46bd33cc7246d12349aa4667d252b38e262744c9227d23495a6a9fab4d78284acd14fed6c4acb0b27ea2d1ce34a52349495c167b27)
(br 106
(br 66
(k 7 15 0x43d1b15726b3b4a8a722c79508aa83ab692b174ad7229c992448f16e9526c9aa164ca848b90595ae4fb5d14e575353e9062691e4d92a5b479575429d0956b67ea9953c28c7aea920992685cb3c43144fb0f4ce56276a9a6695a462647d67c3e6b4d09b0ee9915ea12762e25d3e8d24698865c3cf64b90f257335069a26c7d2e459b6aca1723d92f55ae83d1454146491a8f0f9aaf4a697ae3)
(br 60 (k 8 14 0x9ba571348c4ea7aaea7e9a8b90a1679f44a9429d2353d89c9c4d6669fa571f1322bab37f8b330ccf12accabaff63a571b095b08ca8c95d2567a5f89f33e260b32fe2250a3eff2bad692b6948e6612b4349459d9cbf53e371705091e899965fd758e12a9922d4f9f8509733718150a4abf53d3b32ca7a2665c9e2e4144caba4e8fa92acd3f47e560b32febac70bf59c5c5797f2b5352399c2c5d9725f83e91ec745c952e4bf918bf23c9522eb92894d2748d3d82575d5b5427d1725d2342eafd9f0f02d2464e2ea36b68b73e87d4ed2a2ed3ae3) (br 48 (k 7 16 0x1eaf48d33c6517448c97235695057a45ab48f1236154d33d695050520a69568b2950b2569324bb2c1f48d87ad285a9a2b59e4ba9c5557a32932e31063e94e29f0a479175686b4924cb0b3d53566205555b7320c73e91e5995a69266ba43e6a5e85b9a49731c34acd292f52a71a74b9) (br 42 (k 7 13 0x99c5d1f1323489eaccaf2dd0222d42ff0a759a3e10298cf55d2623e89b058bc2c8b8994fc3c26aba9eaf43eb8c678a1265494d44518c598b9022753e1331ec97a6ab45355a1d14d568d4591f4b491a508b33d5e8a1494651f5c691) (br 36 (k 7 15 0x7f98e5e9229ac4d234aca0a4a33caaa7a82a7627272271f0cb4ec5ed0d3a5f89fa9e4653e9d8989ba3e9d26227b49b49231399c5c4153a45d4d31cbd16619640c162e638b326cad2870a5ea75ff1b18e2847d2b57a08fabd664cd4f173fc8b1663e8ee8f9965354ec710593cacbd4ec2c2f47a2f4adbaa8a4c5555154d48d351ecbd4ec3ce3) (br 30 (br 72 (k 7 19 0x3fc31eba5ec3d1b0651f58e409161f4594a925958bf254ad5e9554953decc8c284651f58e4087d1652a5eddca48b24097a4a8d49e9254153d918c72f6ee948d2510bf63a6a254ad5e8bd2b4951a8bd1a4a35b12a5e8a34d08742caf5e82ca55458b98e7b0ee458772bd2a2545d26d8ecf05e974292b47d1c8d24ca5c49ccb9e97a4e8fae3) (k 7 15 0x1d456944412c44d14e5d0ee9592b5393620a409f5350fa9a8756614eb320887cd49a16e57acd5a0ff99a1f555e9a5290b3415193ea7a1a9192695a5e87726d2b22e4d2b5424d4bd948a406951a26b32acee11f63accfa2ccc3418b343c975395a9917ae3)) (br 24 (k 7 16 0x2b428493444632f47d169504a222942ad1c85d1f48d07d4ac8ccf2c8ad164295545d2350534d74144ae9f4416165d1c85eab4d216d3f33da521c5ec2cb38d0b25691b450fa32b8c5088223e49d338991b7fa050f0ea26a863245ca714eb3292e0a0aaea6a7d16e44cff59a544a966ad3486971a74b9) (k 8 17 0x11f4442f44159f2b93c2c9190b93c5c8b98e5e8bd47e171b17a17f232647b33e4e99c4c2857d5548d416ba123aecd50528955b48adad8bd1948d1f69a5347d234aeab4f60fab091a5fd74ad6787d2b417f23aaa9abdba8568eacf5348da2c3c5557a328fae312722e8dbfd0f4089eaaa750d42d1354228cb153495a9e2057d5764f0552c8fa9e27e988f659d550593c4c254a12b62e12eb32f4bb26a4aab54f99bfc45dfe89c6c3b8fa5e91e1ed2a0ee95c8d315395b0f3482297a9aa849a91347d0faa91a69948b3234599a45991a4d12e6b037b1d664b9f431d664ba0c8f282ad12ea714f0f4c8b729cab2bcbd2edc69d))))))))
(br 94
(br 158 (k 7 13 0xc340a5271a84b48a6655f48995d1953f45e4e88d54aad9499aae267755091aaec943e9a2be94271851bfd0b44d1915faeace8bc9eaa4648bc6ce3556ca1648f2dc45c3e966fa510fe3a832a1464e34a8a1695195f4e35d64a9105250c8f3294271871da465284c793854c1cdb53483bfd0b44d19119aeace28e2f27446aa16f3346c28da431195551851938d2a9d) (br 166 (k 6 11 0x142beaaaa7c4d2b2b32347cdb3fc244de2544a894a3995162849514688a75863e8c246555428a15f5552c5530f) (br 146 (br 84 (k 6 10 0x17b0bf839b67f9c6a30db32a8250b1c59d4b83ab6989c7331073fd465f962718e3bac9c0d4252154616f0720c8f2b491a629b6d883a46755f9630f) (br 48 (k 6 10 0x123614e3127ba8bf2b61eded0443d075746a41d0bde9c7552348593e7190b27c87d54aaee4e3328a231d7b15a17c2b0f49c51a08519b6591a51a85) (br 36 (k 7 13 0x87eb55926687894e31d438e6628e1e58e942e95a21cbf148872fcad1e8a22ec350544550afb753128593e3445327d6231d7b107aca9f0f49e8227e959b65311ea19ae6f22c6df345c8e39d4690faa8519565d8c9c685) (br 30 (k 6 11 0x1a4593445198e3f9263aae454cff2351983a16142a0a33073fd0b8d89a89b07938519272310e5fcfc43c1e1e9110ae3) (k 8 19 0x951ac5d15ab11593a926589c6a326646eba718e3acafc5760e7f9234fd0787d9d4b2b2c4a52123878e447d2aa58ae5d8ba450b41912a59508750944521cbf149173fc190a469288c720f0f49e820a2a094323be92771dd42c4e212b191623a94555162358fe6515a45a34d2948579364f946d11f443b5c952c81a92e651625132ab2abb191c89192f410450d497a08043f926650b28d46428c978c8cab15c9c6851624a8b138c4b895460535d564e35f88788f3fe0f5db3a9642c5886534a521c8b234a5693665174451a5195cc1c31e3699a5c638651448d466660b28d145b95055587c8c638db2c4bf59e1e93cfc5c8a33138d0a31))))) (k 8 15 0x63aac68b2c618fad2aab5b282becaca3a82d8894a471a48d8f132271147c28cc789a7695c5c8bbfc08158ca9276ee97899fe2a7551454b4654112a4d9726b996505535ba744e98451cb154e32aaa828522658953aaa8255696a98384288130d0e178b647d3a16d530736c83a3eff9184ec1c41cd73f93e5fa3eadc4cdb3fca095baa98567330b99d9fe60ea6948c7143292f6559134d9969592b6da744e984af953a39b6851465f9b689962a98397754cc7996abd04b1057c1d3a41d1ec328250ab42e55a329028518656aa6470f))))
(br 146
(k 8 15 0xb32549e9c64f4fa634ccd751aa913b2bd5224ccf3e857c1c879668f22ecb2651ab91c631da118e355c93645caeb6c9f4692341ce3635521a1235894ed72718a35d2ea14464a18b88a48d179a84524e8bcd56615f4cdff3b186af47d2a255a252c879422891adb0d250a335d22e2f30f58db64fcd4262bf2de0a0d2b72c447afc95a2fbda0830c143d37a30d05728caba950b9a087a28832dca3246b450a2a69aabf0747c95c2d174c436cff7554647cff246f630b7d65541a28a3516631b07b48d0733dbb6d85b91edb4a91f5f8454dece217bd8293f98c3c6dccd52ad)
(br 86
(br 66 (k 7 13 0x33c9741ca4de4b5d0c8f1118ba56bccc453a828b8a7504d6b324bc5ca94fe4e20e9fc5e37650491c5b64591323dad4088b204db229494653e5047d49d3354dd422f2341d3f8795b1ff2399cd46792e83a62262d6b331729d41b2842e62218f765549172a66daa6ea2f2479466b8d26227f411f6361f49f4c52b36e674d) (br 84 (k 7 16 0x9722e95b030748c2cc978ba470b44c8b9174d62691bfc4ad354fe0e8b92b12e67c5d3f85a27272b630ebeb3a29ab7690945792691196a3ba85fa8d755ec7a05b8b987694e8319771730e8a45e671b06da7f8d13e47ddc9b98a6a8384797e465253f45ca4a7e8b9bc9b4d4f622f6715ba29ff3150c7d679450343d4d46b0f) (br 48 (k 5 8 0x8da66db08a9ac5c9522e4087b3fc5b94f0725db64f81d4d2c316e4bae52a9d) (k 8 15 0x166814d4951436d90725e2e45d4959832a0445cc9174666a25cb34ad146d9165984cacd5e49dd425c8baccbb24e8b93ec33487b122b325d3236c57882955ca748b9b625e8645c8b2656613ec332c8bacc4f90224566991662927aa6a6b1912ab94e89f36c45932b335a50db64596691ba864e092ac2a6a1491722ea0916b3a293d5353509518c9f6199645c7d599a4a6a7ac2a6a291166dae53a3104d2053214b0a5c88b9668122e6d9674907231135222513a459b62654115e5f9ff332664e9624ce6467c9d660d659a44932e4994a88bc1d133fc4ec3d279a8f45f44d4eb3a5f5515d55b41e66d6baa2048f21f3122e45a82b30742cd318ba9ea098631c28b48cfa2c5d4f30c2d2d0acc7fa8b3148e2e5352b83ccc8b93f4fc3e923fd2722e4fc3e6a49))))
(br 92 (br 66 (k 7 14 0x45f3ab0af2aa89ad0d5d3b4444baaa6f426937a19a96b5488ca572327e4d8956b9ed0725eba9d1174aca9c681ac5cdb4aeba8d095c8d3f09b0710c8da22cf25c63952350f658e86ba7d24628b0f62e5621f2b54e628c85952ac726646a0447b6c3eaa6374d) (br 78 (br 74 (k 5 8 0x9326ca323c35eaeb746c2666d9dc935bcec5b91eaf) (br 84 (k 4 7 0x44c65c2cff27e91c3d0711e65a6c8d99785) (br 154 (k 5 12 0x49c9b83a2e88a3289b1d2b26658accdb27e18f238b9b70f) (k 7 19 0x11b08f53d8ecb4ed571970f2264ba0e03ec8c9741f3acb24c89a2f575cd1163907318c718e7e55d7324d1124683c5d3f4590745e566d8ff45d3b5cc22abc6d96f115981dc639192e83c5c4796e5cd62b336c635d)))) (k 6 11 0x246a6a4d1b1f41f6ae791272a6af3d13d93d9454cec3c932af1b624caf2225d8388daa4db2cd1e28aaba6687c5d2b659328d))) (k 8 17 0x45c839463cacc3ea54498a72cce39e846cb2bf17e6508bafcf62fe0e83132a0a3c9511128ccb358cb5899e4aacc43d1ea7468a29965392a398ca8d174e33a8b327ccf23ca70ee71a54faa91ae659c62554d38d5218ea9c3d1b57453aa48f2449916e9526c4aa9a4fb5c57636e33e81657e4186a2fc9f3291e23d4ea946a145b857c3d8e18f494ee364f88bb0b4907d91a9b5d0fa8bcd52b0d6418e23ea2c9f65822e2ecb4d8348ff9d933ce862b9d7483cd44c90726e6749598694a9c6262a1cf58509735a866516e838864ba9c19596830879ff3148d0714e4320e97659f465a368f1969b25411e7fb2d73267491767ac2aaa4cc8d996c73e92ab338d529d)))))))
(br 84
(br 135
(br 113 (k 0 0 0x0) (br 115 (k 6 10 0x2229aa8aa8a4ea316e9529242a9a0db2b4444694f310f727a2aa226aa2caebb0514399a3e93a4713) (br 94 (k 8 17 0x6754d44483aaea18a17252932485a6a235d2c4a89ae508839d4935188f1435d0a350a6c4796ead6d82fcfcbca532341cc3ae2576b6dca528911aaa898d5429236ba615f8d726d63252a241d5a888308eaa307a11ea13248daeb6c2254246a82bf9289ae946d44cca15d9fc96ca41d5750c755440d475aec96ab992223250a32e346657950d2b919479fa0e125509935d2c66a496ca2b72541eaa1148d59455214c919555a69355355588892b0ab2a848d214c994a93811554d51b898856357e635470d14769) (br 146 (k 8 14 0x8510aa32ce95106578919fe8547d1abf0a6b2d1ac8ac4a0a9b4515e33ca72e48f518a6d1433d1a8547c98cd57e54d314dd1b157a0ae4b3af222c9b5091e988b3d051142d3328e5dd4e3f456d8a16449510d5f9944ae5288a1745c08cf46c9f3fc8f2e441d922151a4d542db11a95142c8a6abeafebaad0a746898956adaf2858685fa14891969b21aa7a68ea3e90d1f54d3452a15b0f6da93d4c93a9f0d1796655bb6c6d5a1bc2ce34b1088a9ace997895ca1a85332536f2a8a56ba534a8aaa9facaa6a569ac345c9f4a68a79fa8e8d13f8dab70305) (br 154 (k 7 10 0x143095a28da53543868fb05196a6b3a2654d44495a88a8962cb6658d50e1a9d29a14ebf65a26a184edf50d20e88d4c4ae0e98a7e5e5514469b4521a2a699c1d3f33e8b8182ab49d8aaa830750d96ab84ea2707ce96767513a6a235d) (br 86 (k 8 17 0x5b8b65fd24932bc3fe265f96744cbfae913577624ad69d29413fd1719529cc8951971ac0d94a0d44645692fca1428cb851462dca6a04ff5fd1499a62869314350a11150e637d4fd0d4e963614a1af2b1a0f6da09332574104e29c469a11f414c445d2736c34236b7d06daa6a625361a851114c69aca931bea76a2262a889586a148690da88b4d35954c6225a5c96e59162595a0a77624cc46d0753656536674133b1120f310a6ccd318688dcfd6745d33a093f88d474a27f11111beadb315073233cb2a3f4354c86b2ca0c1c4c61a83aa7512a3115371a13f5a61b4d527020b4b1accd04d19fc7c9fad6a191f434db54e9a83ccc2a69dad665a8769525121dcda53461d4e0e534c320f4167cac5257755ccb95a769fc5c41c64ef34d959174ac5da194d4fe173114341e5650e1a68c9e8b05) (br 130 (k 8 17 0x1551116966695a4698d342654d29aa8b4b112e53b7d01f6d34152426ca73ecc43d1a25c99e8d429690f53144498d374a45c996251134498afcdb6d07b169a6a250a4e8d1a1899a46b9346364c4a4a9b23282a69b5970d111545854ea822761a4ae64ce89dc4aaaa88da4ad554c69a2a2b725454662cb8688513b514c6238d04292a9f8cbb4c369a5a6938119648ed24accfbc895a2ecb4ed6555d27a0941a8aaa236a6ccd174ac2fe470da484693b495554d88d74a191e64af2aa898912cb25693c1c33d0ad8c6c4eedaaec4483a7e9894e99468216da32f15113689da7f1b32e1a4ec8fccc8d94665c3486de4209366d3269a46d071b48d2642357253a6264d352a4c5072244c73aa6a2283ae465a6c83a548893283a9d3b45) (k 6 10 0x14e5ca54506caa28d1428858ba471b274449622fc5fb3c5169a2ecc523226894aadc4fd3148c7b2750a536aa2fe8acb))))))))
(br 141
(br 94
(k 7 14 0x16945cc32a2949915f4c9504b59179f86bc5cc356e53699e830e7a56a8369b2975869c67504fa85419eafa27aadb29c75d0a8d04c9196ea35cc91970a6161a8515e8f855b1d1f6da2e6b88d284c948dfe38c4c57e6b9996251a718eb7d13355ca338d1ba5098df565ccb5271e44292e2b294bc48d745d31624c394a844cc198392e3db26bb25)
(br 134 (k 8 19 0x49491a1442a542e9969d191675a9626ba49d1f82885c28934172a21463d76ca3126d24ad4b124aa0b5d2776215a95215852a32516665a3f05d28aec946541492a66309869524a998938b9a285cc892a9a9ea928d19e8fab49dc08328f264a549d2149fc16ea2159510b0532a82a744794624d0a95b485f9af4f26e57a9e6bccc649272516b5f966659ae2ce65afcd72cc371729e35e662b62e5ac933264a4e8a4c3a2c2c1f4d142975594ea33cc34a899c7d27828829a2b730c5bb3cb2a0b6b324b5d46824167713246408c2274955a4fae3) (br 146 (k 8 17 0x85234a3af38112a42c74cc8db3450b6d4f44eca6912852e943174ea9e98b59d43287a95e4b35f4da71871a157d3e851aae99e657938cb946d7438cb91f6ba8eacaa0dd43790a4da968f8d185842d5cab9b4a323f336d842a96a3a7737142b7282a3a9a5f6531f061b6d4ba0a530726265a77172a6af8b090adb28e82ff11f2855725caf6d9318bc2e8a20a46b6cb395f475074de7f4511aa29fed14af023445bb233f2c25c89251a66db098b9294eb51da084748a14b6cc345cff50afa32d9345ba8db3fc952cabea963fd0710b31616f25ca528d0a42d89f23d4699b245e5994a696266db28c7d42936a1aeab4d7) (br 86 (k 8 18 0x4297f3708f2fcb3378facf12e1d495599071728294aba2fca336ca1a28054c3b4aeaa8a8b4123449b252a1b68b9bc7d42c1c596ba594bf17f854a8851d429196ea32464acc8b986a123e8b0b10a10a955d59e5f949284cb2160f13282bc853565a8c7432ee2b2a233d04a39a8688a3f492cadc8b3167b5b4859da5b9d8ba3413684762e61da42dcb757117b493dd8af66d2a28eccd3a41d2714d5e49db489da4f697248a49ca7410a68eccd17344a8b2ab2c450a22eb3a92bcccca32569da663265bcacff4cd3ba08959e8c345d5188da74a67585292a8c743d2a311cc85a5a9524db3d0f4852a29ec47025456511723f3f47533b4d0549ba83449930d6f1f53d5751c9745ccf2eeafa92a99b64ce2e6791f50d87072769993349e3eff28299a2e61c2e8b05) (br 130 (br 162 (k 7 12 0x47c8e8ba9ea64e30ba9da3abc99271d34619c62da8ede549764e34c92b4ece3a6899bfd1f49e228d095264bc92a649b4e3a686f38d17ce871e7465468839fe5bccca696f2b4eeda265496763a8521659a828b917659864c9c69d) (br 186 (k 5 7 0x5a56523f4120e47d7938e834d5242766691a4f11) (br 174 (k 6 13 0x1574ec56e8695a4e9da149913245d892647d42c74ad96d8ed449d92b50d794cd854ee3b4d2da9d92b5353b2163b49276499960fa9d4ccf48ba4e4292731d3b11) (k 8 19 0x1a51b56d326b39c74d4749ea3a1a4da5d30ab2c446267a3133d614bab691d4f69a4f54d889c751132598cb1ec99444fa418ca22ecb4491e32d3633b3d6551d5357271a744ee7a4ec4e9c64eed3415269a2765d8e8578d649cf51d38d3295179b493f4ad3ba6862e9ac4da579d287a1435e6d34d1127d2e91a5353b49ccf2373a4eb2a07d236d34db29510faa8e963a718a6b2ad12e622851495463abee64a693d5253a0b34ecf4ba0af24d2b3d27a2e92a9d2f34da890a889c781)))) (k 6 9 0xb92645a4928893241d1736d0a2156daedd42e893284afba97535ca142885c2a542ce1652c4ccf60e2cdb745))))))
(br 159
(br 153 (br 162 (k 6 16 0x5260e52507a1a771722eff42ce35348b9ae71a16a6c342de0e86c7d2b4a483a5671a3f2547495a768f9c6e7) (br 180 (br 115 (k 3 6 0x2eb114753d32ce3) (br 94 (k 2 2 0x10d2ab3d) (k 6 19 0xe32b50b0a1c4d2b4352342e9aa4b2a44507aeada71885a3f4da096d98c1482b1a5052956888c15292b69a4add5550ad82cf42eaaaa0a9dade26858ad65a231d))) (k 8 18 0x15a88c14bd4945360ab6b2aaa97a5563a92a14e720a5eaaa929cebb0b0a230d2b51d9aaaa1c7b7829ce9d21a4ca0e55d4341eaa9e95a5e91d4a5233fce39a8899c6b741cc4a931182882bfcdb4ad2338e4a474e373d74a0a1a8e907444ad828ad4352a4d51d26507536aa15aff36d2b48ce347e4a73e94107a0d760a5b66a574899c665a870daa84452941d233febb3538d7a2bab7264ad32d0b4463a3fd2b48d1f38e4a73e6438d4d41e6a11311534e38290758543aa91f73a4a1c7052875539d255d89da23051055ba22929970d2b49a88abd23a71b9ebb8d0ff4a50748c2bf4d89942919fe71c351d9a93d4754daa8e341d112b60a3fd2b48ce347e4a73e04197132fca386aaa0c93aaaabd9e871add2a5689d38cad8294742cdb48d1f54ca1c5e3a929ce142aa9c70d4d465a9a91a1688c7525222929c70539ebb75))) (br 180 (k 6 11 0xff39c38e1aaaa8a829cf43149ba92aaaa8a73a836110aaaa0a4e885c368a45d055155a5e9ce274e747e3b1111d526eaaa91da2a7a569555e9c707) (k 8 17 0x11d38ce723a4a9252555538e1a829cf5d10538ce7aef242f507474e339d0a2ab0d4750539ebb9912586a3a4ee0a5e9ce414bd474e7429252551d216899c70d2230539eba12a9aaaa92c351d20f0539f32a313214671c351d39d0a4949547485a2671c34b2a7688c14e717a4aa1a8e911829ce5bae8bd4f51d24a9a92b0d2230539cdbb1050992a0d757a4f51d4e9074460a73b1c39d13a190539d1d88ac22228fc14ad2f60e7188895b0747d1735ce392e3492a0a73850af4952b492c14e7489254d51d2548ea4aad20f0539d461cf1d4f52538d2924a71a525b2f2c49c694a476223a9d49464af483a230539d8f810a138d415e94156911829ce17b3d20e8bc750d21aa4a5488c14e75190539c5e9ce9138f1a474e32baa0992bd25492c14e763dd415d88c2ce386a6a27b078e8a9a570745d0b829cf45)))
(br 162 (br 115 (k 4 7 0x4ac2630588c9c1059ac1d1199c7ce3) (k 8 19 0xa1c5c15b4b2c49add53d83a2f270b750e3e18e9aabb119382aea65b88d7fc7d2b2820b356a3ad113a8eb1cadabb352e2aecaf322a72b15ad1b484d71aad1b424c813fea6b8a3430d5b7d0935f481a9ae31d576f327839312fca187fa3457afe8f9fe9d254a5951318af3fcbf2ded668ab60f338b84b85392ead276224c90a5196f176d85797ea7c1d1d10a2cd5b5684eb1e0f2711793dd495a2f575361671c145ad7945c6f34422c4f97ead2d29899c858896e5191fa6ccdfe958a74cc2354e3290a4e86595e8d35c852b4ff999868fc44955361671c3457e16a9a3a325334c622a6a3e42a2e71a82262ff4ad1f41c5f946a59114751f86a5668a2e4acd183c9d5b25)) (br 168 (k 8 18 0x11d494274bd2b5859e8c74f54f51d4155e0a0c798dad8f32547928ad2f52588c2c829054e882c352a196abc167a9a8a1a6f0d42d3d929255ebfc57d855950b4461a4466a50c9aa965598ea3c460b1326a296b4dd53d4e85f92aab947534dcb99286194648aaf35196ba8ba3291e8894e4a90a5fb1c8e95a92a6ad182c1ce31162dc85689c6e710a2dcca3aa8665aaa2fd1150ca711159a750b09d53626cb38e0a21a55859c45fe71c151a08b505fe8b9c6aaa0aa1add2a20acb10d5c5358f9ae50e2eb724e46c463a47489a3aaa844dd61a7515586a141931189a2e9191348e9b355e826a61a771f45e1a5cc4d3712b0b5682fd1b0d0ff5ea9a59a630b36c950b37fa4f0524ead29ab691a6d97b1f928558a68fac73fcab428ff4684aacc57a9ecb4e953569c7058387b2b4a323f0738c95a2637a9e83b2dcf33) (br 165 (k 8 14 0x10d22305494e339c86a4a829ce6d07faf66a8e92a494e386a0a73a449292a8e9173fce3868ff829cea312538d7a6153d4353a215254460a73b1c7fa26738e7a18e7b0905474e7569552f4e741622718a0afa98a23054f5552aabd38e0f690c7536267fa16719495353d8387fd34bed26224f51d7392a1cecb41eaa20e7faf4e325453d53839fe71c1483d545869eaf9fee714f98a4653e0e6d9c725aeccc92a1a5692a829ce2f51d2550d39d054890d4950539cda2f51d43495414e75191d494954350539d8e20f3d254ad474a0a630539ed238c889c70d226949ff352169195a93a2f1d1c72520e7f9c70527ae714d2f53d39e867191339ce3658cb4c505534bd474e7888a6aaa98c14e783da66775) (br 174 (br 153 (br 115 (k 5 9 0x1133d93251c44e323a38e2691b2c2be4682a2695c1c8992aad) (k 8 19 0xa132432d1b550a0a2e9dc4cff5ba542aa85a9295a27071434350b6913b7fd6ce3a0889a870d51e9a2fd4f3fd4341c999e89d434c73fcc91fe8698e4ed254d88c145e54183a566d9438b8cb89a2271cd44690ad78bf60e9aad9c617e59bfcc749cdb42ce382c9442d2a4286dbfd0d2e64a9aab4719925a491b8eaa283075345195e5fa7b23444db14183a47173fe6a0c75facf074f4b136c838ff91863afcdb2c69b0b38e4abd166918a6a87139b9236ba4e4ddb65a53150e2f1d)) (k 7 15 0x13141d172222ea85568a1c4d0b4a9854c51145e4a71c342dd13aa92a4295a88a753519262569586aab2891986ada56a9c1d1145cff9a90b41d1738e4abd095d04a996e9ad554f83a868684eb2d4341c40a667a88855cc77fd6d8541d1792c142f57e5554f5054328ea0c2eea588a1a9e92c1e0a8bc742667aa495a9aa62889c6e7)) (k 8 18 0x25450c3fd3b11256fa18ea9ab71150eda50d1f54d4f868c736d5f51ca9bfc91a570d42e9a7187fa276d4356b11f7fa1671d36830521b55089c1ca1c5e0abacf45552b9eaf447d1765a231d2924f656a99c6e70919fe71d0e1a2870d5697d435550ff624b12269d6596e56cf60a4f529525ce8e98521b552171d39ec221a8d5f49d20aa4ab4bd39d1d8882b6824c6eabea228ec15554f49ea56bd38e0f271968894d4c541474e3828aaa228eafb0538e4e2b67f95b9392aa6c167a49c49e3abea93055b5655347fcf55a50d4919733444b72aa828e34291e88a742b695ade2671a169515b89893c15873fd5b998b748d2aad868bf47486ccc35d5593cf57a256b3aa671ccdcf57))))))))
(br 162
(br 78
(br 135 (k 8 15 0x5a4ff56d3b2d298adcbcad29994698d349faae8ba6228cb155e9a536771b0b19f8f69892751b2c32cca29f3a4a865a228b87b6f0a4add123491764d9285111b4ab683c9c8b8b76d85790a8986aed5a35c791ae995885baa661c34446629fc5c56d31a1a9a216369523e4da5698b6c9fb1cb7a4e4aebb075cc1495a7e539420f2a12bd3f2c52a2253f8b877264a120c5190a8923c9520e82a9d8ed527e68a5620b2b4460e93b9ce3) (br 141 (k 8 14 0x2eaa4a962667b071ae4f9670b20e599a2db2eaa5b8c65936135664a9c61b75d23e5a5812ea9a14d0a9538d7264c144fe2e1a4b92660e4fa1620e5dccc37d04a4a64c327e2249959c5e0aad4c49d99659a622cea79ae59c5c65a9e6bccc6bb0e161319596641c5c9f31c2147b3b96e638d14ccb759c7db649cd171c342edfe50d6753c348f244c1d794a62e1fea0a2eb31669b3786144d5998eff45c7f956892b53245cad6186f254c353ca48f24493294c5e162edc6d5) (k 8 17 0x2d298d0d3f47495a6e27f6b5862f0b196a1b5c50d0d475b66ac7c26e599a31186a169a85da965985bab60b114d63e16e9aab31fa6917262a6c7d0b6aa52ff0d54ee2ee31664d92a718b35749538d7206f30d0b63a9c2858eaf2c4b727e16317264a7638da45b2c526de15e97c09594a6ba0888f5418babd7f47e96b322e98b8daa52cb1254b48ff29e96c092e255492050b05569a3072568c94341e3e71b9c98a1a45cd132c8ca3e8bb5535056c456645d97057f8aeab70514f8b8aec156952559b0b550d302b99261333d4a5052b49f4750d65dac2cd5b6aa0a86d5c5cd618695a6ac461616268a6b7552d3d15e1264bb0c8b12a9ea9d8e58853b1d964ad4b0a725c2cab59b54265662c5a2ad0d52e58eae90b56d439f8cb21c932e4b730d53958b92c66b058388b976d5435c64651f444a9a9295a64e3345cf27)))
(br 60
(k 8 17 0x1c65db45110aa409c62baa138c812ea9a2649b38cda46b546aa9a5089a952665893223688a330735cff6888b265336a8891555cd74e3264aa9c6d52e82e6ba4c9742eb56da1a2b938c689c6b1354c946a14105464ff4a49b4d49d0a3a8da09b4d4acd4254da719422e91b25083a2e8da66b9264c94293547d1718e10aa183c6c9aae53327cb36ac74719a28888b99e6ba16e32342dc8d32d25879b6444a3858db45d258dae4ac972d14294222f1b494e322e859178da4ab94a9930d11a688639748d42a4e71a7ae7)
(br 54
(br 141 (k 7 15 0x2e4509d4509a2a8a828cd348b9a291142328db5e452a493222edb41c6f42c744a63b3d1a244826d1ab4ae44508d5c892b4a92449c6a13450a10b691a432d24b9569930d095524cc9a2a4a64999a24c9a468c655a3a8bf28c950d7379a23468e499feb12822ee662262e68ab445d5a559326ba3aae976c942891224e32c5112551b050952462e408ff2b53e2649123a9526d8e71966d5) (k 8 17 0x414d50ffa5ab4e70cb568ea7191a38daa73a5c3fd5a71a0a6a9cebb05895a55c1ca1a22ff42ce382a4a42cd747cff38e1a31c5c92b0747cff38daa31cd138dce852224364a6a82e61b25444d5416161332535492a230b8f96750c82acc6aa4b0b8b9256b84a9029296668ab48d1224098e59b560e355c62335d254ad5d5054f5cf271a25886de052b545173449124e193ad524d142c155a4152a468ccaf2ad3266a2e4951324a95a916a8ad2b22e686852342e50a82b2c5cc961a32cc912ab910aad2ecc3739c70f))
(br 42
(k 8 16 0x4aa2e689278ea6a52559224a6b6e1aad414059666167fb1c2257e61a2c9f38d425888ba2d5ad51a2e70475675d4ad49344a4b6c6dc355a4750d4a8ea8282eb1c9f38c816ac6c0a1204bb5d534ad6a92a829ce868d539d7671c3c8588d4454d82a6a8e90b35d1f3fce3868c7344e37391d6a88d354954d52539c6a9c71d1cead095414ad859fe71c364e062db4ad17254a49931d3447191a254ba2c63b050db8ba4a2e549379966b9c6494e3509a30d09ad58d84d7022e6d30512a53aaa6a9752539c5c9626aa4a73a34254913464aa4a6aad0a4a25791a55a414a123449504a0da572225a30d38e1e85)
(br 36 (k 8 18 0x1630d19e5883bc2d1b43c45e36db5c94938c6d90f36e1a9a9c6b92445ca64718892e4b138e1ad13260a8523e9491f3fccb8b94d4dcff496160818b9a2854960e204d105b6d966409a30512b378a14c62ea09a28503248adb4ad173450b25089525b656481022b3e2e99a9a4bb6c5cc94d1429930d8d8999930d4953510a92c2c415a2929670793822d1742d24a4a4f9934449d12236a1a25492e4a0d64d1429930d19e98a0f35129434b90c4c94650a68c961ead2922c91d5b54d4288d15a9140a6a4f9c659b54599a29e9c6e7) (br 30 (k 8 18 0x8d354e72b4475815c96268895869ad4352556895a2f1d38daa73864217054d55a719ce6aa1a8e9052352547483ab48eb54e7c0ccc436167fa0e689c67398e10b36d5a46a9b054d4d54750d18ee722e7f9426a9cee3998c4828b95251f3fe1a8e9aa739c6354e75d8829ab0b41cff39ce393d442e8e32c51aa88b9544a13461a325511430d8ea4a45c4ac94a89026f604c0aa2d14355a255ab1b1615051920b814d55a2e91a1175c913818689531cd17388d6a8568baa6c145caf2a4c34e7356a271c3c509c634912688534e31a61a1a45dd24e346b4495828b3254d10d130c298d8d14c8d193a1e22ea794f4934487a4e99348ab13499a374944c14a4912aca3293cd41748a4295982b4aa086f29cd2bcc355a0ee4c8b317204284692eb1c8ea7aa695a16e3da8494cf51d2ca545092a9ea9ae36a91938dce91) (br 24 (k 8 18 0x14d494b1254a115d2c8d2719498e91ad539c61a4a939ce1b673a5d27998d136e1e45ca712a9a9ab0fdcaf222f2746d0f39e32ad1254450535616355fe4acd1839c6738d538ce7638117053460e7f85ca9b073fcc99aab4e305938e0a8d1751d0b9859b6a4a3e7f9c70d2224689aa6a3ad511a56b9e661925c8b95e55932453917493460a2e66aad05982a345d172639a2e70b9564ba46b5441555284a6da572aca922cc34e3878718ad08ac0ae4e3164c98ba830515a285722c9c6a0c348ea9a469c6d51c6a08c92e51956c9423c9738d7246a4a4884760ab935d2a235aa649bc469920d3050e2c912eb9568e386b463685) (br 18 (k 8 18 0x5c95a58c753508a68c9482db495172aeada5d29271c348eada71b54e7014592236a691512ad23429d02aeae45691ab115a46912d138e0a4a83fe9a8886f45e36ad34434636a1ae446d5a4ad246938e1a1728127c9538daa73da45c9a22b46f3461a71a3a829aa414d5474c92b64e738d1112569a30d4d464c14e7354869ce6ac9ce38785ca930d4d51d38d05354e799d44285664a9a214d49542953445a4a1288e22eab61a9a899932ad8e838e1a28c8538d1ad11764b90a8d9a293a1e8682dcabb4a14af1c45d09b4944ab60a094ab2c7509c631d74810bb1d1c640a34228ba4a902ad6a9ce91) (br 12 (k 8 19 0x10d07b54d4138d7214e4ba16b92c45b8b9286369586a140b91a499564e34c50a64c3cb4aa2489760a04d2c4991c6b93250b05141265518296248976374d4f47199325020f2746d7264a160b1d10a47c48c5d254a5fe8ea56494cb3fd178583460a8513e0e19429284991a24b8d15da9705099a7e0a4162e68a144a9a20b651b6cd142c944497264c363632482a444d50d48bfc245a259a4b0793969284892e4c917621b69565122550d5c992688b9c090733c215274aa249948c142e51942f02434d148c961ead0349275d47d2a599c65c8951749918e9a93e8ba36854ce3a13e63ae29a9c74d5b49a22c954d4a156b5438cd5244ba10aa5cac9f2cd5a10aad1357d93a7ae7) (br 72 (k 8 17 0x46a66b35f962450028c8ca95132d11c6349411c692a852a68887da414495b49251484550a255b0d15b351c6688a4af2690d3690a4994642166f11453344d214b6c85a3f3356c7438d1a0d271c344288fa1f490cb594c8852c9c68d6891d4f50d1752a52c9741c5dbfd0b256998d10a6322ed0d448974cc6c448d24ca2e85c9c33e7eb797693893c35994d45d90b49449072ed274cc3d5b0515d45cbc9a542083af2c750d75172ca6a4082dcbf9482de0ea71ecb2a147d2a71842a84a4a544a90a59265338ea9a1649f142e32051a20a451c4288ba8b0d2289168120aa0a555ad50e3509326889a20a19946b32555ae7) (br 180 (k 8 19 0x41c4ad728c9a21148111783a36951ad3248187a7c50d9d99b6c83a7e4ba3264b44346367f84acacdb87d355a11b22a3264869464c940919325a2adb6aba46d338e8b90535ca54ba102459a2108d2b92c51a475c70502dc93829fea0917344d30f2667f9462261edb16e5d996395684fc5c8b508378db56aea68c6c8d9334dca332d1b87d3487d0d72285c70d102718b1204692e4ba1a4b98e91ad512b4a98e689c6e7) (k 8 18 0x22f0b47cd73fce339ca69c638e1a45ce38ee947fa5653616434898b9c62b60f81045d814a9a3512a3054d55a2e8a8c151a09a469a351738a8a568d6a8a0a0ab9082a26a21c8b3595261a71c3c8695a73886b3c8941ce38790d38d8e1925cab59d39c5d355492930d2931d38ea3270ad344277495655a8e94d1759271d460a254d10b92252a68d464a544506a2b91515c9bcd10390db46d4573792a250d24e38688d475ab1b1ce46a3a568351445f224e756ce341e664343290244a92649ceada8856aa305494859b62c9a271c348eb563799))))))))))))
(br 78
(br 180
(br 135 (k 7 14 0x11b236b099694e155529a3add44c59249d2b435555cc140d3055254186ada21b05a68a495e95aeab45d50a4aaaabd15da0a625447916289ca6aa31c492f456ca69ad546416750e5693d75055d682aaa928cb9ce3) (br 141 (k 8 17 0x5c46ba270d38c5e9945d63a950b6a274138d0b8512a7194920e859c6c88b92cdb689e144a9d5a58e97b5d10d2f6ba8f90d44541bad351920e3888baf541536ea568bd3263b3d2329e92a7188e9c685564a09754d435191969d95f3d5c91d5253d64a2223e8ba0ead38ea30515e2558522549838a49713ccf54d7f8c727c2056e30d2a2557a1fcaf5989556c1c5e92a59c2c4493688a929895a34a9affae9c6d5) (br 159 (k 7 15 0x29a88a0f75554d5414e715586a0a475aa73a5c82aaa6a9cebb0d58e8899b71d5854341eaa7187fa4671b55a59ea1a50d07355118291d38dcf5d083b567a88a82568a4c1d1145ce38e943554e32558586a0a444e373841d2938d73525aaaa95b3d434889628b9c71d41482a7a71b9ebb27) (br 165 (k 7 15 0x555511c652494cf4e3aeb54ad2568b9c71d15d4458e544d5444ad8ba57052268f9fe859c70d17a959a271b9c17350c44cb8695a839c68e841d5a71d460a41d2aaa845d1957a9eb7c1c83c4cff38daa4749ba3b5d38dcf33) (k 8 17 0x41d2b44cff38e7a88b544a5494f5aa8cd542dd2a6a9c71d216aa9c70d0b989a4671a16a7919444c953e0e20eb9445ff0529291a3288a3a71b9cc895558432d3b2f4a1449615fdad616924ecaf0c481254a13c8a11f5c6d59e889569552b49550d1138e1a1ff3d20f611c4850fa4a8cb2151234b543888929daa83d550d20f194460a20ac1c2d1141ce38e889d055544591475052c2a497271cf5cf270e31c74d41eeaaaa0a6a9ce12a71c355541471a1688a3ad539d2e4754d76d55414d539d76286b0b0a312acdd55565a230d2b442d0738e7a88b54446168fa0e71c74444d52b62e63a1b051c668b9e4f51)))))
(br 135
(k 8 18 0x50d45610f234aa2cb0db5c8db68c6c23741a8a538d2c28da54a195165a9b5527695a7e99a921b663ae622aa895ae517a0a4e4c6a30505b972894a70a1b74d30a34a930d82ab483ac288864dbd59a68cb35c3eae44d20e95554cca7eb1ae94932d615361b352aa4a8b91a529464488c34d0c285544a89b7119aaf4415114d5124d5173c8c72bcbb2c483a9d052a33123d3255451504799492a093a9b35444f2b6d64565120e691948af2e688b1c77205173cd75421629f255174155a8cb540d2bd91a0a20e91ab6a1d06569391f4ad27a8856d751f4fd23c6a9288a32e7282ae9510acc16a3310abc16bb4d19729868ad1970d5766a4d5110612460e23ca15b996326da88d75555e94d444a8cd52925428d134489ab0d1145cf21e652a12b5aa8c89fd052748d1973dd4e3)
(br 141
(br 186 (k 7 17 0xc917232892a491351252224991e5299e9c6d52b43456d6153d3c8794c93f9495d204bd429c62a8ca14279624284bd26cd12b6a23cb245755e5097ab9ae4e34a9ab1d08e9c698ab2a6a14653c8eac891738d4264c351930aa0a4e23ac938ea305) (k 8 19 0xad644e31e581264ac912b0a3a325191c5610ba1e5912850a38b6b1daeb4a3258156a54041e82b9309222e5793c94264aa2c09c6951963a56d3444cdba0aba8b941689794771a7191dc092b0d1174ad9610da694d584ba5051942a227927642a9a36d32611619ea228ce04e35c8994647938d6226495488c736d11216938db2de2e83ab4e3a8c1434a2230ab2bc8a1949324a462031254a19ea22a6d65293c85055d266897fa0e41429a48ad4ccf4a0d3428692bc8f31da889495aa4a235d5b494c774a5b44ccf4831f4a4a5283a249526cad1793c862a115942e7a828d24caf288a3a4f69351c68ac8f24ccf5111322344a93e79525a962456a667a88861a86535dc09c6d5))
(br 159
(br 147 (br 186 (k 7 15 0xff42ce738d071aa56a1a8ea0a739c69129273935414e7cc91d2f50539d22252b6b5a3e8ba0e859ce718dcaca92739c6491fe859ce71a0e4351d414e738d225b17a9a9aa829ce6d1aa9a9c6297073552342d1138e3a86a0a738889c71d434e7414d5a8b1c38e3a86aaa829cf8d) (k 8 16 0x252d54d4ad4351d414e339c859ce354e72dce3b090d4750539e864d4e7476224160ea315d475aa44d0b39e22414a383e9486b0a4750d414e738c4c68639e2283a8c829c673873d0c73c45075196ebb9920a868e74163a58507c29079e9b48e9c673a0a8693d1ab352231d4350538ce7ae873a3b1117b0738f4a2235d38ce74147392a7196282c750dccb1c829ce719aa354e73c9112b4d539c9d9ce3710545866d496e9d9ce5b38cc250cd5625614454939ce3638d54d51d4350539ce3488aacf5854c5414d4ad43471c74649af0539ea38d1ce8291d414e738c285aa56a3a86a0a739c75d489352d6d52dc73c4473d0c9aa0b0751905435111aa8c9178ea1a829c673d758f81)) (k 8 17 0x435112b471c75073550539c20ac74de266b89dc4e3e919fe6a9172bdb73fe1671a0e73a5c65a2225d118695a38e3a38d1d6a8b338e0a959ce475355548eb550539c324450d2b471c748eb55054ace71591d23ad5414e71e90d2b51d23e8eb54e74149e2230d2b456c74d54152b39d0b810e36ce2e20b133563e7f9ae73aecaca324a51948cff41d119aa9a7187fa26ccab289135bc9e453a652938daa5689bb5244572446331336d2b42d2338e3a1e455284c9286950b7aba87558684cab2d52c48b92b83ae4e38290738d433fdcf5d))
(br 165 (br 153 (br 186 (k 6 12 0x535372bd2335cdb3fd1716b9aaaaa69aa56a0b0738c8e9c6e72266ba468f9b64449935523415fe48e2e739c618e8b95a2bd1f599c6d539e0f51) (k 8 17 0x7f9c6d52b51d434839fe71c1483d54bcb12a49c6e71113566aaaa3a718e373a1a82a4429f0747cff38daa8ea1a26abcb55434750daa845e0e7fb5483ab4e38290738dcf511519aa3a4a95a86929464e36a9891ff5d38e0a5e52938dcfb11aa73894b556b38c739aa71c1d4d3094d20b0738d2223271c15554f4e74750d3c8d55fd6156d31534e326aa69c6829cf07a8e94838aea9eb7c1d0b3fce347daa5697d38c7f9c75d828e38e8e38692338dcf990ff6a95a8ea1a41cff38e0aaa91d38dce0af53e0e8f9fe71b551d4346da1a639aa7f9c70521aa1d5471b9ea38d1355b54d47daa56a3a86a0a38dceaa8a6a225f5aa71cd53d2b51d43453e0e859c67fc149ea928ca0a86a3aadd54ada3a71b9ebb81)) (k 8 17 0x10539cb0a22a1966232bd2b4b34160e71a44a1a22bbab67fa6271a0ea31ce8895aa19aa989553fd3d35505839c641cff39ce3519054d4d539ce31ce6a9e44a1af232cd0738d235714f89a1620b5f2bc91d3e0e3550d50c95345fe739c6c712a38daa739113550738d221ce71d0d1141d4658543444e31496aa0b0763d443fd1339d963fce76aa22344b3839c621c73c4c95414e33090539cf23fce741ce3128a7c4c6ac2caf95ea7c1c8ca0e4a9a2ff39c6a9ce7938d8e1ff235dc59c1d3138c2521653e0e7f9ce71b1faa354992b543444b320b0738d2244d0b39cff38d070ff474e791aee83a62718ff5dd074c4e30c90738d23d5518d539c6aa26b08e7a1a22839c6c71aa839c6910e7a1ac2718e36aa2283a8ea375)) (br 168 (br 147 (k 7 18 0x32d35585431671102848929d2b07aca9251a2e48c5ec2d4920eff0997f8f3179e9c622e34a0f89526aad510b9ea2e34932ad22e899496595ab08adcd622a19c70d1754ae0e293079ea3e8b9c71d20e45cc764829d32c7217176ac145dd85a0916226cb689c6e7) (k 8 19 0x21b1f3fd2356d3138c6a95b0739c32d438ba6e6b855d43bba624369b138fa4685911265057f84dbfdaa71888a2e71b54ad83949474e373a5c46ab691a9a839c626e6bc4c829ab1f48d0b1aa5bc5ce741ce34b95b48d4d41ce323a91a168b9ce839c6970c8aac34ad414d539c739c71d158739aab3225235350738c7fa166ba2e73a0e71a5c7a534e32230723a3fcd58fa466ba168b9ce7191139e0e9727865c351141cad414d539c71c750b811238b9c6a7a6e32d436b8d5445fe18e579fe3fe2e71b55114ad132b60e38dcf5d1313552338e2ea7827eb659a9a98c4cd58f8d52ddfe6b9cebb)) (br 153 (k 7 17 0xc917271dd5550a0aa67f186af53e0e2a70735cdbad8a795ed8ac242c1cdb919ff35534a0a52a7aa64dca0c1e264f6468883f95e9ec1e2e5253d536161a5117f92345dc6d5142ad0a6a633789a4644d236ba4e1ab318b9c71d0f250992226b0a2eb750d2aaac3471a16a7a4e172649fc599c6af1c74f8388394d88ae5ff050b389a568ea328892b3feb691949415354452b839c6e7) (k 8 18 0x1ab0539c9a9ce48daa3fce7a1a2239d434456617ad52b51d4160e71a44e18e742cff2dc8b97ad5446464748939c73b5575c2857a9ee71ce88c2eb6436627189bcd4e3474ad4160e50c50d1191e35a11435d4c2896153138c9e95a82c1c5857544646c2a0e71a47aa3fc35e8688c8cb0e155b4c4e311e7fc1f3ea32524ca922544aab6d59e95a2b69595b0745ce39a9774f531614e38690d8282cd35bac1cb1415178e8a3123a0c4d3d414e373d5c309962b2a3a933d226adaa7294c51145c5567a88a630b3fdaa1430732c54d1348c99ac95594b551145cff9a8cb4644f5728cc1c44d73410d2d54460a50d114c61a14f50d35bac1c872c50545e3a35511739c6c7))))))))
(br 135 (k 7 18 0x12324a9fc35354145e8ad194955f4d18689390aa10a57d195aa26aad444d5828bd2b4e7414d1c4925434508cad541473a0b89cca24829aa889a45ede45352316535683a510aba8cabb49e1aaa82df0d56d3527829ce88da44d61a888ad829cf4902e87a21b5d93a85696a91a73a0a5d9a27909aa2ead5360a6789a9566d1f4ad6aa64e3) (br 141 (k 7 13 0x9538cbab0a8e8bad251d574ea2d2a0a241ed5d44a567a5664abd264292851129586844ed2daaca698e9325e46992ab4254ad10aa12657e4191765a3e4f5257f84cb1e0e71b544cad2a49c65a54938d2a27ca331cb72bcacc34e35250a2eb4912b59166a6a926922e995690e38dab05) (br 159 (k 7 15 0x39c95354992b4a4ab24c9c75d15539d1db4af2c08b2aca924c9c68511d4957a8293224abd21542569073fdaa739c69720a6aa4a73aec4a9a2b0a4a4955a49485ab60a27b2b50d5312a639330b45cff6a892bfd1f2230b44d7a739c727) (br 147 (br 113 (k 0 0 0x0) (br 76 (k 4 8 0x24a9aa0a8ba26ad2143e95ad5) (k 7 19 0x9545cbd12b9ea0ed5414e70a19aaca4693d595aaaeaaa2b4d586a3a73d2439e922926ab2aba6a8d52561a8e9ceaa8e4a49ce829a2591ce6aa0a888569ab0d39c73c76926914986a0a739078ea829e856c350539d136910da4de4569255ea0a41dab5912a8eaf2738839fe8ba84cb39daa79))) (k 6 12 0x16e46a0e92c14e70e7659354f51d38d6e88a4abd26a4a90a46a4a8ea0e73a8457485639161e549224e74a87fa84cb39d7a71b54468ff38daa9910d45d3789923858d5839cead))))))))))
  · exact (br 113
(k 0 0 0x0)
(br 99
(br 150
(br 115
(k 7 13 0x2b6a6917132ed0b23ca1a6c294b9a09fea6a6a29a894c5624aca34ce0a50499a86972674d89b2c4e92e2949789a0a51adc2e546829226896264c9428313ada9a67a7e9295b60ccf536a627ea6a26cb2ae666195f2f)
(br 94
(br 127 (k 7 15 0xdb44c9b0fa92b1445a72bf29c92cbc6da5e22ca95f94f110a1296568992b17d136287d22d364cc8b2a57e214a953a8c449364188995c9f2fc98ac69e0db3788adcaa5992e5194e64a2c49f4bc91458b12fca32a54e4eb2c2a4fa45a4a97996b7) (k 8 19 0x12514ea32c4494a612651a154ebf10a31485556ba54976142559464b94ac51d4b10ab25d8a49a14bb14265a742954241956914591317649a3c88b141ed222ac9742952cb3785c8da54b2c3d94a98a471b26f2f3e8c52c448ca542abab92ec91a833932485a22979265d962a992851952a10a350a6d86db09b2fe82539196186da5e91a16850de7b30e36172854bd193245fa329125e4baa64a2869aa7f2f17223d4254b6c99916bf889414945c9522b9264eb6c48d2f379733e94e4eac491c4d96d7))
(br 98
(br 103 (k 7 15 0xa6a8cdb4bd2546d1119c3badc4c8de3e92f4454e4bd1b4e682163391363badd1bae85ce25a94e64a46d0b68a144c8b94a50a552166d8aea82c2a6a68ce54628cce26b39428a3a6a5e36c3ac4d6e5748b264d18d9e41072b1049b1624894ad114c36d066f22d4692a226d) (br 109 (k 7 12 0x15d2ec971962e6ba5a499b89239a8f45c9330d12924b3991a62289345c8b95287d1bc8b518ce28ce24e5891651913eb965925889b41331b4bd115d8a51e86dae86d132a59c88f0ee994ba741f4da4b94a46c4ca464b8df3912f11cc8919626d144a516a445dd854ba4648c97a68973a9251f4a23683ea4a6d48c51169130fa929b43ea8292a5eca85) (br 127 (k 7 19 0x2ec518832fc146994a4b9cc9e4472beba398cb2dd7693c8c65899518594d481434f2a512546f32b4a9b3123638a225ba1a9711b4bd115d8a1a37232faa6cc6ba50d5d48e4e4ba74898588b44726a51918b952451988948fb65435351d52e850fa24e25e367d0a54637851ccc451be5e2e51965a224fc58ae4791c64a6d) (k 7 14 0x16b233495c5851335d2bb832ba5593f2ef2329706b12ba58e44208972eeb1a4e77518a349e56c2ae7672e2c2941a4cbca0a924cd2536c145288d9a453c659576751a265fd0449d96558cb8dac64619944d0ebb26c918da42a22ab04726e4689a4ea612365ac505af899157130972ae66cb2231b1625590f2397842c954310b1b20acb444a4cbe16d7))))
(br 78 (k 7 13 0xf25cccca4aba9929c98942a79364454e48d4f62c6b284a0a273165bfc2471b5ca7223d464c88f889361527d115391729922d96db0ee52972a792330e362b71b5194f5048b29d962b69fdad4197b5c97ac2246b14151336c2b7414fe2656e4630cbb156cb28e672f6b8cb246829494dd4597b5e36a189b29ca1afebab2cb9b0b2f7fc3519) (br 97 (k 0 0 0x0) (br 134 (k 7 14 0x284b98da4acf32c5c9a2d736c1323daec8f32c99a82adc8e5e604bb4ce4a2eca0c8d652929ba8b2f8dabe0bb4ccbd2b05fa8e465dc94b724695a8650e4acb7f92510ad1132b929d9e604970fa325164ccbc48d76d2b031b17264c95b6a5) (br 130 (br 62 (k 7 13 0x2e464cd4cc94e649645d8d664936479426899e32c8b284d1589b4659365891e679a2a90f25492e5094a5c8bb24c9b24a97a9c528f691a62cb7f8328f2b10651e56299244a126ab9325ae24a479aebb152b491e5ca471b32c936d84ad7336e2651a844ad428311348e369791651a4a9b29d9e33cb732da285) (k 8 19 0x53c95959c99259199324b38507a3b93653942811933514e9c9922e569b8a6a5d2644b94a688d15c888abaa7a4a68c8c52646cb21691c6c68c4dae1aeb3a62b95245ca62991256ba62b104c9354a98a460e8a52e8a24952ea11426bb25fe2844588192a942e576996d88b23e41c94a0a6ca73459e850b2065174934ca4abf23c7929ca15296268a44496620f69fd9d31285fe1ed236d8a73459e32c2d33c6585a479bc4d91e993454aa90bf5da26418548b2a13249924c2ed3247946a56d8a936d362c58b1ad31132589694e4995254b0b36d9614a64a64285494c88a52ac55d0a9a1739528a558c95ae68850a3e4da159e6d14e50936165352e87a24abf2c4da2a92226cb91bd524c4970b98dac25b9735865e88db453932368d44d55d4c916999345c8a964881704a99cc950a75)) (k 8 14 0x588a349c93aff3217ea92e4a6a6299c4d9c5557e48c85a46a6a72cb50ca7b38cb9f86594f672fe56ff146bda5e19651ae5194e4da2fca32a72f2c58f1277b5489b2eca332d1bc285db03232831b32ee22c5a21762ab3f23272cb9fb5c51b3c47cd7132bf5d83c97e42ae45ce244288b19c08659466d0f40eb5328cb933cda991147fa04b99464088b8508a40b82859c89b28ccb23c26d390d50a2c523478754cafc368ca3eae552db))))))))
(br 84
(br 115 (k 5 9 0x8296251a2e89b2ca2a6261cbc89adc4fd2f4ea9b11) (br 94 (k 7 16 0x1071928509d509934d444ff10a3269a53623510ca508a1194da2ac7555429284c94fd5114264c6caf2c6bb250a14e94316c872767e30cce275625788d8cea8812db142a30c253afc8daa34b2bc5f541284bb8d88518aa225282aaac64a61d3f544afa6ce5691696b8f70d) (br 134 (k 7 13 0x24658a951729a91c6cb2962aec94c315e6184cd1752da5972f14d65a5e9282db4aa6ac6cb24c49abc52596999774552842932c4a9a97b2cb74e9134bd2aff04154268c6d0a254a734546254b93456e4c94acf) (k 8 18 0x44464a234531268a236929230e225252544441cae85a82a15a50a10aa15246dc44ea65911040cad6d245422c9a3250a126e7292a2295368951966d1ed742edf42e4cb41ca72f8a73d99e3fccf1849b2fca74a89512a2149392986a10b250b2cdb4d2363ca7e20e4da856532ea22e51fb49254e492e04284a742d94c4a9a286734932eba24a65a9232e6b5d0a39fe4ba84cb8db3339ce95160498da6dabe9f46444d504c9a28592e54d31265504a6df4da194455067232cd15a44951f27c8126555329255f88db2d554d9254786a4a9734d828b4d357d4d58110b65ce4414da1e555414c942a72bec94faa52222bd1f8384d9b63e987075085c943330cb172647d035a9a8f9426555666575393e8ae9f5330765889b0ccb5383ea2e53b2d112dc997f8286662652691b2e169d))))
(br 156
(br 78 (br 115 (k 4 6 0x32cb728c5ba5e970d15c8f2a525f3f) (k 8 19 0x97b5c4b94952b6c88a5f070a3658cb898694bd1f27d416d88ccbc8fd04a4d4daf351463d936bd8a4c4ca32c556506562849b25495ae58606d25d42492549f92e692228fae5b645ca765858a26a591f6dc1c58b2dae2949735dfebd20e59d8520eb0cd5172b75d095c8cafc1c5c9eeba1889b14b2b226a3d866b9d6588ba6aceb2ca1dc8af30cdb1729542c9b08128d0749b5ca712a4da563294e851063165653891a9b351b4cacb028d1322e56c383a166da36658db5b976194a742a86e636c6d25c8392e1073fccbbc9a47d2663e9166194e29a690b30ebaa12946b996b1196329064794e35d8a99a485098b232e497b2c95b0c61aa625cd25c98adb196ff88c1482942b9b7214a931569992685abc8ca9ebd25e8591955b2dae8fa2228485c64d1445fed5)) (br 60 (k 8 16 0x7728c8f90eb936db45d1079aa8a859995058534465a0e2e9655f64b5d057d760e67cd4da1965d91e998de6d14f5760e919333691f67cd4a729ea0aba25edb33cc3e758f9aa3e5da695d2ca8f97665cd4fac530c3da8a678c5265352834d3698509936db6fa142589347a2bd7332d41446ba0956bd355d4953523e5092bae9a2cf1a250bfcfa1a27d2227fd74bad5142284d74a922254ca4c9626a9074c52333d8a266a08a12c6bac50518e24c8644f25d4262a54a53694e26a6ba946d314628da889ab5d2e822d4236a54659ff351aa5c83b936cf25c566cb071b54225d0765d749a92a32eba256cb7d3ec1435451a94da2686a9b44d30e9a18b5d23cfae7) (br 54 (k 8 17 0x1355955d09412aeb7d28299aba1966b4d2c433d192854a58c947d1190f4a14958a95119bc8e243907504a1928a1a6af4a694a12a7fd36d2288caa099ed514a4d9492bd11628fa314a51f543050a52849b2ed8a6895ee7141ae8b4a32a0d35aa28299a6a5051b2bebac5a294a574952fc3292a264fa264752ca842545950e343e996d509aa582850c164a22d3f2bdce344a1464c55754d05799e5cd058a8ccd44c9a262b5489b9eda2c4592e5355b565314314b992d040e4bb2c4ca3e8d22c945b95744d67e8d95f19534d55a57a85) (br 48 (k 6 12 0x17428865934c5294e73569a8529a92db42158a68972529ce7d1415550a247ad19685d55b906da0e4912e8fae50b415f64aa6842bfc57b5daa315cebd) (k 8 19 0x858a3734297312a84508d188b5441d42b4a32c510a62d24e7065554b9172102b9379350a29c914c841ccb4ca15620ca8c95d2e8264baa11c46920e9186a4b995199aa15056284c852a0c154a294c373867a84b14cc67a65aa172852945d26ad539c7b4d1aaa485454232a3257a14d5a6a4a292ae95d524d52ea14753160a739244289a92b4d5b434a3233e6a2c9a28519626295d36cb5d6a8c5928658cb4c895cd4450b724d749512e995097332d7285196d53157d8281cc15252e4593454a10a40a84c5295ce7d0b12c8a541c728c8408e258c6529102b90e50a2a29f92ebade4148728c94a7121c4b9554fcaf8393f2bca58ca5241c9f95e52c64721a4815ca166a17f25094b11147520e4b883a7ea895f5520f414664a8510a0e2859ab149222caaa327d30c2be3285a6925072289022c922d72464b922ff6a9cebd)))))
(br 162
(br 78 (k 8 19 0x28c4d94e266564bd96ff1418d99697b5c4b929204995254adb1b697a230704ab5aaea22ceb72cc9e54950881528b129d3236d7d5548fa22955757235d9305111585076d9fe6b9995244ce0ea69945cab24d659074acbca52a4b6d8b3514e94a324ca2e15685a2ecb28455a2e49a16af2171f6b841a6282942cb445fe15e2bd5645a56c318649a3eb9c6c416665babe97b2e0ed515e499868f8b946d961338fae68ba931b4bc2669a9888b932792ad4a4bb2db6a1820d32bcab2a48d2cb7fc3499a3e9aa569fa5ee7) (br 134 (k 6 13 0x990996d9fe36c5bbfed2a4a95051fe950a55656b2ae362e4a1173ac8a122e50ae6d2a4a945088d9ed73051695252ec56da8647c51c6cbb236db67845d4a6898acb1a559525fe85) (br 54 (k 7 18 0x159464949a2cc932aca44489111d45d296d2a4972282b49728ceb5855c69ac6afa1974d173075849497325aeb145342e519a6a158a61a548ca9294cd40a489b48cba08a25b632d52f234ad26484c922a1111584659426892299a4a9569324d5b6b1abe8b1324d5aec1431556519725d99661b9c659421c489345aa354a14aa6a4a57d5a5191174d628a1829ce79) (k 8 17 0x41d4288996d52c4e7264949024cab21948362a6a829ce6ad3433d0762a4a285116a9ce1937157425e8b4cd722c5324d09194869b492b8cb145cab2349924a4691451962cd48cc94464c95c64a4156926a6aa517264b9cb4a0a4ca32d50529360a9a9ce265aa3da6a143248130ac55c535a682e2c0a6ab95a4c9a6a160a1295a54230975aa73db421497c1ce74c44cb3d8a14f5c93258a160a4cc996a98641cdb5c4c2ae2c523335179264a55a4c942c14e72b24c9922148399ea16a97332d8a18a8573d74ba79))))
(br 78 (br 180 (k 6 18 0x2e53111f6b852b6d967fa8697c340a75596e4fb2d73143a0d461aaaa924bc855766288a52c5236a1af457662ac8f244547948cb2f483a1729a69414c60ad54644ae825064e8faaaa4a32e7) (br 186 (k 7 15 0xcb5cc3149524461e3e0ea6996bd44465ac24dcd15865e888a0de5a983d4462a941123cd666a88aaa4a4995e5314d54d196a12b241e52bd2f228652aadcd11aeb544d5414457d3c932445924c69233b3552511aec1413f5134596b0a864c63697c3497a32a1ab6e7) (br 198 (k 7 14 0x4bc9918b4d4444cc1cbcb324ca32578a6b8a616c4cb33b995457a88d7447e6ab6aaa88856597352f4345965eca4bc91294dcd11aeb54197795c5119aa822e698850de6227906d976c59a8daaea64c9a8c14a8ac294a92a18a0a0b515263697c34e7) (br 204 (k 7 16 0x4c4b0a22565aa5ecd56d04657b9d83871a1932b0825e6a98a52cb13565a4c22596a10792866a2ab0794dcc12b0794ab2bd6aa22a4d7441d326aa2226465943355249ac46bb05312aeac2a1a5f0d12f5ca9288a32e7) (k 8 18 0x20ec2e75116a4999334d5244bd31ceb62bea9a88af42851927d416595e064e1d3f30b8a4a5193147148b6244d5928f1f0732d7a3251988d7412750a83599aada5e6aa0cbaccd4accc441eaa32d4329083d544892ea194af49881e4d750cd57dac95594dcd11aeb5488a6247c5e58765a673550511a6865ae559050c1ee65e55965cd4ce907488c349159a6a924d73a4a9feaac46bb052ba3da2e0c51d505556bacb585b661505196536e6a4d7636a195d26a93905556bacb2aa9ad0dfe97c34adaeea4a229f93f56ebae70aca2579265aa5351120e4a4995e559659295eae688b56ba628c4a834d29220f7332e6a88d760a0b95269a94b2d612e6a4905a8c6d2f869494bd11465cfa5))))) (k 7 15 0x79285051592257992a22d5314e70a1504b2a4932564695e4996a9ce62d748298a73aba4d5f424b8922569528794454162569628c51a4896a9ce294e72ed342f33514e996a9a24a8995a58aa49f488941acaf2b48d239e92bd1274cd775a54152646494cb8babe6185ed6432caf629a24a97b795a5497f8a0a4695a931b32db70d))))))
(br 84
(br 93
(br 115 (k 5 10 0x2b4b728c274ff2e60a3fcb951b2c5148965ac4bd0b14e59651a225bb5cc9) (br 107 (k 7 14 0x1452152525e92b3c92aab2322408b5152da08fa858d92f4c899a7691cbcb106f42933135b8b4b02a2d348996d2d658cb4356d0ee65946c8a834d253450cb46adb3905c9ac9b91996a1a6214c7d2e4652fdb6262874dd1b86cb64aa501f54a44a16364784d963174bc5f3fd9644c8930cb15ba74928854948907a92a9636494a58885d27e4eac486c4d9621d1325f0d4956ebd) (br 103 (k 8 17 0x236bf44c89b2ca308744d7e3ea64b68899285c942a0a2cd10d4579b725969255069a44c89e2c96e844d94255abd49868772248da26bf3452f1773ba4e48c5b24e2ecb1126da8d1a21a8da152d5344b50a65c94b7328d128c1dc86c5c878d95e8536891b2ca30a195a3e346264d91b435962248b21d72853ec14689134bcbf2bd51574689022fccb2db292f2fc5fcb68a52c65936a34bcdb246439b64cafe4a06de445d37cb52519496afe6a2858d26e9396e21535284624dd272dc1b2d1363ba2f3f08d14e869192661abc1bd0e3b96e1be2e1269b16ecb23861a6c93328b75149cc5cc350c6c92a2ebf82ab48b917146658874cc94655f818e86918a649a26cb2dcee27ca33e91221d17057aba2ecb4d8cb175170e665a86919272544572a5) (br 109 (k 8 18 0xf6bf21cb723c8917e689b4128da2a8ca32b2542898ce6ca2b7054e69a45cb7b485797ea1ae847cdd17132bf21c82ade8a273059aab42b61ecae8f2fd5a2b67e10637ab50e1139ba3cbf47c8798843ab646106439164890aad5b868cdc28d134797e1a237a3c5b2fd0ead2fcb45c82d8ca42a3c92a0ab7569f421d174491f9888711e5f95f3710e8927f1722e9bcc60a15e7b45e462bc4cafcd13694d13251a233f4c48f90a3795ead0853da1d2396a34429352150623c8944c23d6ea108f569128315a45e3691ae60a9d021d0b25185175fa5e21c4745d325196ea52ca23cb72bc2252368d1e42a364a9a84dd1b929168ba3c3da4ab75094abd) (k 7 18 0x82b4486a94ad07729d273442b6631782917528a59297a2928551444c6328caec8d4e5756e939238b9a30514d4c60b3529a9591b56a17251733da262a296c1595495359189d49cbf0d22e3795e48d135ba944be6a8692f9294abd7fb2cc3)))))
(br 115 (k 4 14 0x12f4ae0e53b0c8f2dd232f49b2e4c935d0b) (br 94 (k 6 13 0x35cb721c0935ca3c9b2628f88947afc479364b96ed792896d8c93b28479af2524b112deaa528b74bd114b5399ab6cc3) (br 134 (k 7 18 0xb91634ad432149348e0a3c9324a962414b14bc991ed56cf1aeb7025a6b20e66a52365e234a55894348d6921458d4d32433a1a562352f91c14246858294a790aec8c734694ab167b2c55a2ebf0ad828ad46d0e9d9624ab0c20a58d0c9fd8c8324a9ac8c95a861ad0691a95964a858c734ae0acb67926ff) (br 130 (k 8 17 0x8fab456a3c9b282538ad8baba0cace95b4548cab9588dccd732668d956530ce8b98c23e3655c8db6cb07b15a7315a896dae42b5b636d4a4ab448b95a08fc468abe9562b5119b91f8dccc92a376310b8d957236dafc4c52325ca56591eb722e2b4954dc659125692a9d6db0c47e8a296fa8d897d151ba4aba14532a74a2ab4b99a847e8a5cab4a5575a30712b257310fe36c8c9891e91a248ba56a5658952b5a22fcd11976317e5c9a3336d926ff1376894253891a849b344da142448eecb29d074692a28b432e56314c8ba7f1b0cb31cac65c8cb18e691c2c32ec629a46db1b653a4693196858e691a36c3568d1224932554acf) (k 8 19 0x524c30cb23c9bb191f999864993123ca1c891f1a91f23caa428ea58c9330ecadb1b661a1c36e3e3a90a7fafc2c5965b99e09b2d12e6d1965ba3c896d92a2c699a469c86196b6d7e25b634cd2332cb73249533e56234bf8b8db1b72d6888ba5697a6c3da461392e24d232c691cad1f6791f23d336888d5cb6cb70359ec270d65f25c284e691a25b683906bf23e6d92b4be0ec313f6786d0d6509cc3314d1f237234ccc36d895d152d9786b4c4a147d7ecb56c9411148cb933e5adb3fd0712d6da96cb56cd41ec8f2046f1d4856d9721ec8542da25b8db6190e9d))))))
(br 81
(br 93 (br 115 (k 5 7 0x9d3fd4917232cd730d3b1723232ca14e98655992bd) (br 78 (k 7 16 0x1054f82262e3ea7dfe3454ecb0f26a830941558f65887b3e9de1a3550d409352469ab144d67642b55a2d711268821d863eb150d1863ea5f351863e95b0512d4358a56aaa9aa0b3114d3697aaa90a4ee6a82cfc4b53541657232251e5b85ea3c774184122e3e9dcd10ee9796e49c343bc15aedb) (br 150 (k 8 15 0x29d7a688a77fb2cc321a59c850a50d568ad5293ecf0379a27713e7fcad8a508971dd5a21c7721572256a9a6e24a61b1461a845cab505a689bb1492af5052b6626d10e9d841a56ada1e9e4ac1b1443b1ccef2315a4fcc34c66e5f042b257a2358a829424dd5a9747b6c1324114a9894d1962a0a1e4890da992c4b986886a4aa5244b12841f5b6c520a868b72d94cee538246d25cc142929c8b294c8d1a4c88f4bb15a2d7) (k 8 19 0x3fcc314a629424954968b5ccf18a86a0adb082b449f4359e7f8d16b9b617262c34629aa86a345cab6a221a8119ed136c7a354c51b627d32539a2852486dab50dba90d1aedb1dc9f24a6a95a62b46361b64093e929a286a1437afaa535486a4a529aa8d2b4aa414d53454d434ad19e7f9ae6dcfc86dd46d93e6888524cc332ccf86c6cc235cff42cdb068992858291a52a4a36cd7434c33458a345ab1b09f36d4d43637751053559e7f8316370d236d16b882b668f6dcfc46a0a86954db451a2628c52654a5085cad30d1925d1928d4946d0429330d1b5ae6da946d9a2c51a2d5a29e4428cf3fd5a30ccf4f93f35cee35535494ad28a2166acf688974c52518b35294214b9479af056d82468f92b6cc35e88d3442048314abf679867f892b454d6bb540de21c97619b48d6d99668b14f339)))) (br 78 (k 6 13 0x1ab1725ad10c58b92655996d719668c1c1dc814362e4c94eff12ab72f414acb2dcd18684450b8bb24b72646f8297adb10d2f5b63da0ec3186e7) (br 150 (k 7 19 0x42922c51069ba94a1906b3ab5a21276593653c8d3b24b2b46e1a344ad4fb3c628ea52adc67b0cbf14a14acb869054353e29c9f6296e19695a770d67bfc3b916295a2d71a2678c92c51a10a33b2c770856491a8f2455a3248d047a1592ad1e54adb08f26db65b94e61af4e7) (br 156 (k 7 17 0x214a5314679aed508290a9527d9e838cf2e5fe5097e1bd05285866dab4e715a6288540a92314b22b4c34f9b67392a8d2f48ba7e4dccb12a23a6d9e4accb838c52ada26197e354b933dfe24717345ae6d97a739b433cd76a822d9f2b629ce1aed5095d753f45d9e6b9a2c52946a9423458b6d39cda354a52548136c9f39d1a79) (k 8 18 0x10d49d1121b49165592249939c33c95344db56882a2c9f36d1a868619966dab44f9b68d434c21a2ad4364e7392b27cd736c50a6a4953564972629a25f9b6ad052a0a8b679ae295053553e6da34659fe235b70d39d0a236cf1970b30cbf19eff236d736c2ad9e8599661a1a6b9b74b21a6bc9ce722ea4a7e0d244b2d3720c5091a9b21d9e838a52c4c5354c97f8ff345075f91b6b8d1325056d9ce8536d146d98a9291a32cdb19e6d8f7792e61a738345aa6294a6d1aa8d1ae5b9966dc34e70cb36e1a73864829ce27d1a86c9d2279)))))
(br 78
(br 93 (br 115 (k 4 8 0x872c41dca7659ae61c5c2c59662a7cbd) (br 109 (k 8 19 0x2529fa9b350974466a9908f194af9aae423c5334a1446d2f2dc8f11f13132d74b8aea6a68a2e8f35c5b90c6ba5e4601796a3e688b95154d88a5e4466a8f08f34ab4dac507925d6ea50ee8f9114792e1ec5125ca2a256e1b4970ee8986d4792e6915e5b92e9923e4b8c356d234790695a2689568972651106d479324bab4b76284f9ec8fabc889128f2649aab57225a58489194814291e4cc6c52addaf05272284895b8893462210a8d885629a4c996af4264b9a8a8a17355e9a52a92c28bd526833747ca2ad2a094aa8cad3128252a632d145a69454494a98cec95c5c31465295056bc8e361dc7d1328f2241bc9744932ad22e57545a688f8da856e4d52329452cdc12f3330c8354dae9bd165f0d) (k 8 16 0x13f452c5590a723c9f8bc14528da524452475d077659326d14a50aba8182891c152f9a8770ef3b1b48b0eeaf6a93b54c872663e93240c8c9d95f17126409162c62ecb14a58916b70b799aa64cc4c9728b1b65b2f869392728c90f351ab5d4342534197cb44e56e659294e51996a1a4e5196ac4c9aa1a96ac57a09192e9fd5672d526a990b121d356ad751b11721daa37a6b4511b62cb45d5458dc35a2d71a21199caa2d54b51b5ea0a8696ec30d12f48b8f2869a25ea9c5e962b72be464f85e9a2a717ab78989f2dd2617a93a3d73418d52365b9aabd1970d135515736a97a86b45aeff))) (k 8 19 0x9aa7e62ccca287955529aeb441aa8da5ad143499558bd5b8bd3d9068b9264cd1707b8b9dc86a0596d702946327e0a5898b17345970b12382852c146b52d2f86886c5d620d582c5d0206b418c71714c994f897c348968bfc4d545215925b97211e976888dae4ad11ba2a5e9ab245746191a624d52336836943330e7732aa9ac8d2ecb10a4492eb78685453294b2cc912eb7528294ad28666319174ce464cec6cb1174cd9626745525514b6362b46557622c9828d746c8f236d125b0d5eb6c0de6599250c144bd1e65c34972f5b635549414b183b0c132d1112952f586e7))
(br 72
(br 93 (br 115 (k 3 6 0xb1296589972b45cbd) (br 103 (k 6 10 0x11710247da250c9a90a8dc4c3ecbc3463e3e942db96ab43450a8896e5894a46caf286b38fa8122e3eb6c4fe8aa0945b494396ab2d156c14194892fc3bab62e20aad2ac43a5e3ca0aaf6887d3453ed5) (br 109 (k 8 17 0x25d4d1952306d204dea48a68ca663e9a2594b1234d2851ae25aad23ca14b84091f2d5b91b444971c4a6a3234ab4da91b142a694ce4ab4be469f8994a69a16261d3632888972dc94c8d8b35016a665a2647a388da468459332d56a9496a8a4b569575455b84c8d23cad32d14aa490bb4a9b458d842a84652dc8f0da993144b818a6b4122d1748cc3478c3614694d46d508b725d8aad9c88523c9c912ad23e99316230529a1428cab45592eb79ca222566bce511ae84a519568ad88cd43e8b268a145696e4bb1445a965abd29a8b8a6a25615e479526a22dd322954d2837952410ea6d15123c868d160b6948e3646c991e5694a65a23d2b4dc2c8f24ccb65f0d) (k 7 14 0x1253149f344bd0d5868d54f90d458c5435a244c6348cb7247272471765bfcc3046abb2362892aaa515556aa6a828bb6d528b74a4a4b32969693c91294a9422d2d5291a992d23e912d52c61a514868f68d1365796e2f8dac515657a8ad568857cd52526668a8261a4a25d0e89859495632d0d5278a543d457ad7)))) (k 8 17 0xc508955962bd24c56a469692613ea134450b5556cf049a6e36ff03455b053148b2ad9e5e9ff0b014ad125646d74ad5612691b5e1683afc354853698a468d122d5a52c51696ff86a5a534d5234ad1a32d2466bc365e27cd525b0d588ad0f70d5fb2c1aa83224a13695d1c44d4a94e19443a5e4aa0ad112a8109541943175691a5348d17ead658cf27e5a8697ac30b730c9333c49a466196e6899f05568ea468ad2852a17e6899f0524d4a5884b54acb24652a52318ae44ab4b1344b730c589366ba4e1a4e44d9a256cb446e5b0d5eb6c5e92650c8324e1699a46e7))
(br 150
(br 75
(br 60 (k 6 13 0x1b65db24b12e4196b9264a13261a9a85da14cb689b7051965b99e688a1264b76db146596e678cb35c6296ebb6da6a4fa94e7) (br 93 (br 115 (k 0 0 0x0) (br 48 (k 6 13 0x92856d05253259e619ff0d19e62b4465986bd04c99252a14d62b4ee68834ab4c52049941823034a155a4091a649331330d1e2957e2ac99295aedb) (br 42 (k 6 14 0x14218a50a2285418be3b88b3457e20c230fa4cc4d1edb30c8697ad732c1729ca160a344db5694acf) (br 30 (k 5 10 0x35cbf30ccb3149299624a319a24cab59e7fc346b986bd17e628ba888e24a5192fd5a4c96edb) (k 8 18 0x264bd344391a48917ac92e424aad6d8d7204c532d7a68ce456a1a2f50d27c1a7f1925c8db34465af67243112649720de68932db9c96c449925ca73810ff869926897a6d84955a6b91a5285962986db1ae6298665af462b46721967fc34d12f44cb6c234c56d9a25ece732434bd36ca79a242cd192ce7026d0aeb0aad414c96d9a25e8cb868d130c30db6a49a286c6c628e2478268899636d5a8b36da426441b45331a262c4c459a2bf1235697e62a268f6d8a511e4e4a592a22bd6b9866592534436a6aad30d9e1915a86a0a628995286dab4cb446d232cd733c688d75e8bf46549324696dda50a2f4a78d7a084337a4a31986db19e65b46722508ca52bd414a5435ae7f8a129468ab59e2f455b145d10a7114258a3d112dc34ab5b631))))) (k 7 16 0x33cb12f43448b2f5aeab4ccb73fcbf091c159e4f97ecb13e65c2c33d5a589c133d2914b6986a0a4697a494995054f16f5d1964da9e436b68599f23123689339329e21a6e65e0c5297b7316e688a56497a6b963334288da224cafd26db30ce7)))
(br 60
(k 7 12 0x92996b928a92b2464962991a24e5322e4c916264932d11a2d70af5c93250b6d0b0504fa1705435962dc854e4a124a494995fa0a5caedb61968896ebb1769929d9e0852dc9992aec9384de3665da465ae5295dc35aea50cf869a21970d0ab479265b9320f46d2354adb2466d8dad15db145da26e7)
(br 93
(br 115
(k 2 3 0x9f4d4b1)
(br 48 (k 7 17 0x27c91a345313e469c49962871264c51f54a5e8ab1b424abf42932a55c9a22344788f371bcaf14a579dd5a2656edb30c49ca78693e5ea16cb1253154a32d750da46a65694a4898681b48b11c5b1bd0a4c996a5415355c9a210b2f0a542c4cdb5eb5c5c9564f91a4c86d889869af2508b868d76da651132cb7528238ae6d1dcdb3455acf) (br 42 (k 7 14 0x314bd3447d478392c44795e5f9426911eb9568ad4350523532db0a6ab50e4fb0c858eecb1425894a294d14347d4cb5c264d1569414444cab54a82b3c5e90d31458af5fe18ad12f5ae15a4cc8c415324f9ec2050d9296e2e4c9458812e532a56d84e4c92254249c142050d92a8237932a52b59e85) (br 30 (k 7 16 0x7b06f434d16797e33dfead17acb08735c56a23056d9a232cff8691a9919662a161330d678b91c4892c5ae234a72c4ad315a244c872c57a444ad2dd2946433e365ba5e889a2295199293381029932458b24095aa5434c55ca922f593510451f46f3463697a225bda5b685) (br 24 (k 7 15 0xd74454a35cd15e9ec8698a6b9a25eb2c508a15c84dc951a3e8a11f61a82a3c0d28c9728f6d9425f8db4348b7f996ad0479dc872dc324bf2c4da3da7c5696ea56d8592e4c942d96284931729aa92a52c4349622ca32bd34432d730d6b895a2c9f50414ab916469324932c5b64fc94d117294c3468ab59e85) (br 18 (k 8 14 0x44505314a52b436d5a3e93e9a94a9908cb6c32a0ad1568cb5e8cb2b58a190992c4a5828cb628888ee67b6ccb568284816d9ae4d93e8f2b4cb5e9a339047b6cff32d8a3e94a23ccb5e88c972db32c8933d5b6913f17a56d35232945ca32772ddb63fd96345252659e37268ae489265196b8295238da5e8896edb32c6894a5ea1ad713e64942528d156b3ed2132db06d17db665b14a51b66599e5cab4d12f67285) (br 12 (k 7 18 0x14241972688929168f24d312849956a1a116ad2658a2b4c511ea15e82fcaf9294cad22c99528a55bb6c4c95e4fb0c5ba4e538d12f616cb0c5344b142a1a04592a14992dd49085266365b99692c35355288510aa5284b15eb5c32d112dd164c8132a536902850b942932cc9930d929a2618929b4c33455acf) (br 6 (k 7 12 0x545b62959f3719e5e9ff2714a6297ad713e6897a46c99444ad494b76d832e1a6898a991a4890c52b5b6869a2b91b6c9a8a145698662830d5b37294c535cb76d8c54f9a20a13695e5295a5bb6ccb2c57b39) (k 8 18 0xb96da1a6886aad132349930521a659a2459f42e95a4ca94bd1425295ac50265b665c954a1a2992e48f32e1a5e8d732d496284ca925c9a2cf172db56d4436d326589aa4a52b6ccb3455a46935294ff32d7a13252b6c9f8286da3cad32d8b390d11a3450d55a82847b6cff08b6dab4cb62839224cb1b656996c55e87119ead4454b69052cdc5295a872ddb6658a5314bd465ae414a52b4d1173252659e0c9414bd2946948e36978698896edb17a86b2c1a5496d4895e8b932e1ad7046b44895694a22cd186b3ed23fc5fa2697a0a56b3c344b9868875eb5c52a0a6298520468a6aad1413fd3792c34c55cad24be922f592dba89050b94c840c954a58b6c9f0c2aba8cc948b0821aa6ab96d996ad344589b668996bd13f2eb236da6265b167285)))))))))
(br 48 (k 7 17 0xa527c4f8cb48c459a31b678d14fc8b859ae61c1422cd1559fe8599661afc870b1a674d2c699cfd234c442b2c42b3c9bb0cb756886a6f2f4948f24ad733cb725264ec61ae86a1666cb1cd395288726c82a1a85688ad4346d5c81ed7e689731b23e86a62ad444b75eb6ce7) (br 42 (k 7 16 0x4697adb2d268b023b9aecb30c36c9f30ccf569a25891a8298a5ece44d5b658a0a4697b5d39c434d165926619cf2706b2fc8291a62ac5967392614a29f1b91c149aa9268882ad2466789952c3452af5b685) (br 36 (k 7 14 0x6507b050b90bc7165886b2cdb142cf13ec92e46db460a8521a36c86ae50a649d44149367a166190e5f96924cb933c3d574288be4985ca1b253459e856dab42c59e7f9ae1cd274e60a5fb1446dae5b90e2341b46f4d87b479d4b10de45a4db661af4e7) (k 8 15 0x49465b0c9939c344bd6d98a618ad1ed9e435966b9cf810db21c6dafd5a58a0a4698a36cc32c4ff5e9cf390db2fd5a8691a62a0a73d747390d3459661c9c264b9324324b967b460a0d182b3d6e4d4a5434bd3456243886bfd7e2fcb12f4d16b85cc14679a25cab445a4a379a2bd17294c34654cf52882ab4bd64868c8d7756ccf5769233cc490eaba6eadc35735114a82a1a688935550d4cd05ae92324f6e347276917a56a0a1bc9949ce5b673a1467886b3e3617e58c3596859862c5ae20a6ba150d3144c91661ab5a25e8bd0d15697a494cf3461a2b48d528c9524b9a89231925cd4493db86f346d28503894cd12650a214d130ed3931694d55a5ea0b5d15a828b949987396d9ce3d)))))))
(br 75
(k 8 16 0x1173553531482b6c3eb44e718aaea7e689ce19e5f9ff1739d1aa69b6af09b48cd720e36839fe499235b97e33cd78588595b1715ad119e9997f0d658bd2b54d4145692a33c44932a4cce1a9a8659373310e0b450bd434995fa4db6738b92ac5d1f43b8fa4d94e65af41428c956db33ccb92ab54d1b6a6a1665b14468ba9aa9a5eb54569fe2b5b64fc148b8d12b5352a650c939dc3468b559e10d99a36bf42dfe2a699a4a499970d6b835e664991e41b153529499c3499c15b74539d7685)
(br 66
(br 93
(br 168 (k 7 16 0x595c8c2408f28d1f5351256b996bd046b6cd132ca11964aad5349aa9a98996c52ba9a95d50535a697ad50dbae8faa69aa26aa4b6ccb56c14e7192ac84cb1b17324db3460acea6a5b5aa1b58a314d71714d60adba6835ccb2e6dbac882c6d4332ed2a53444ecd111ad78da8665ae4c58692522e5a4b95261a11ab95e64adb344c5216cb569cf45) (br 174 (k 7 18 0x33d5336d4d504ff19e19f2b8ba7e9b88db6ccb99a2293c1535494235b68b9a2524b986a6aad162d51ae2366d56d252ddb665b14314b12b5164fb9c1b68ba849a1aaaa19d5554249b6cba368b927cfa0ba36b6d3258867c5cb13449f6a86d9ae65a846b9963eae64a4655a162d736d7a24b231b66d4c4cb629cf39) (br 180 (k 6 13 0xbd19e6b97b4d1022b4a5a4c145888db5ca732ca1996b91b6a13461a23e6888ba254986b6ccb22e68b3d5a27e5bb6cd732d31628b8d35ab450da8bae2e7) (br 186 (k 6 15 0x414d53144920a9a9a262ab45d0c56d9ab4d0ad494d1264b924b623098b0d15986a4a529aa791aa62856d23525b7055153533cc53455a0ad5060adba686d99451504cb5ece4e7) (br 192 (k 7 13 0x1854d47d2f4235b92851992ab54d17aa6b549a9963cb141425cb6e9a36d5b0539cb88bcdb45d6760a9a8b89a28d6a98a2e3050dac53569a20a92b6ccb33cd15692f6c4ad4948ba4a539a3590d7ac95a890f22cde467d261a4d4ad45dcf45) (br 198 (k 7 14 0x414c53550d39c86c6c628dba69053155a5261a73984204d1568ba33cd12951a86ec4629b6414d539cc5468a54d4c5354ba2875931579869e41e51a555aa3e86d9a8cf35e9a35a9ab6ccb3455a24adb45c5d29a6d12b5cd6156d136d996ad0cfa69af358286d95e6d4c4cb62865cd57a21c79415cf39) (k 8 15 0xc520a62ab44fd41acc34e71aa9aa4a6288b36cd14d4c5568adce9ce33ce74d456a6a62b6e9a15a68d646daaab95261a610e7b68ba21a36314828a28cab4e7308569ce6dce8e715a5298adb0c3351ce9fa68a49861a190a54694d2e8813455a5e61bb118a315b64f862a046a9ce9f36d1a6885373a5cd53c297350f2359314689b662de61a792566b5b62e8fa555aa1b66a628cf205351352a68feb5b67f99668c94c5568db1b73504ca6681525b69fa6b051fe679aed5a6852b6cd1534c5354cb5e89f1b5352b5cf39)))))))
(br 168 (k 7 13 0xcf2dd0735c3c9175fb2d0b1595e55a58ca6ccc9386a6a4cd3514199c7e0adb39c858cb36d0bb9926a1edc85c9c5348d6a88d57495928a55360a584b92dd05344cb535353155a26ad724652a9adb5e9cf39) (br 174 (k 6 13 0x21a11b2b43556cf12b2f557233fc3559e649a27f95a5ec2c5150585a0ebf1053690546a4a13eb11ad8a414c58695acb11e50a721428d254991b4d13260a4166a24d374cd2586891c954d5eb6ce7) (br 180 (k 6 12 0x8d82d148294a4f92b4aa926dd3411782b2e8a5fa9a47d334e5236dab44689fa6b5450d96346365fa664cdae25e295973319e65b276324db70d39cbd) (br 186 (k 6 13 0x68b149f4d4d5414e704c5238b9a3056597e73ab4829724144e60b454d55adb20a6a9cf4d19e999fe6dc349a89199555535b6bd) (br 192 (k 6 15 0x9f25535829ab4d5b44a99e6898aad1232954d6daf4e7056a9a8341ca6d0d969997e6b92633cd732d5673971524679cf17859052548d26649526ad29b35435b745) (k 8 14 0x39c8590e5f9cead22e8d1cf4d36c506b30d15a2b4a56d9712051736d1a5e5311261bb11052fd966b899af2ad415b6738db46855b3d0b32ce74d45694a416c699a6adba685295b592e549869844fa6a6d89f36d1a19e7f868d8c936dd646dde61a939e46a98a738db2dccb2e46d97e4a9a32520b35314e7568d53154924a62ab4e746895b12a4a7e9ac1465a6a6bb54e7a68d72dc5551b9194aa6b6d7b390e78b93e689b68684a9a29a98a73ab56d2e24093e6da350dd88d739c33cc59599673a6b4d23482a6adb143aca930d308db13e6da356d49cacaf30d3c831656354ff4fd346a98a8293ea4a346597e6898aad15a468ad15a5099e6b9b48d82b6ce72f6738d)))))))
(k 7 13 0xd5314e71aa32cd73458a528cb314679aed5b69ce6d10245d4a6a8c34aa7e4f9ce19f0530cb1265b68d24a3e8cb1965f99e6d8e2a52651a6889f23cc322ecb15d4c91ad114a4c9622c49968a9ad76a86d3454d1424991a4c94a5bb6c1b47d5762ecb6289f54d5d4d5cebb))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, false), (114, false), (108, false), (111, false), (129, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, false), (114, false), (108, false), (111, false), (129, false), (105, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, false), (114, false), (108, false), (111, false), (129, false), (105, false), (135, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2.main
