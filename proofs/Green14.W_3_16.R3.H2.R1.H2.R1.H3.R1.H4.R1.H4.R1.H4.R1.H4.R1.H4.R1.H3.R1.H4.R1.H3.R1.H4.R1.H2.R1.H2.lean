import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2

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
    ClosedState 113 238 (0x90008000000000000000000000000, 0x4120564104000000000000000000000000) ∧
    ClosedState 113 238 (0x840010020000000000000000000000000, 0x41207e4904104000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 133
(br 135
(br 143 (k 5 9 0x9308f98864a54b9889824fe72b50d398a5aa1a73252a69c98341) (br 101 (br 130 (k 5 9 0x12b51d1d4c52746c5ae5733266b9c5c5caba9ca9325) (k 7 15 0x891331f5521e5564e87d5dd64549764e823aa92e5264f9573349499a86892752b6714a4793e559ac5dd63999af9fa2e57517bf88ed04ba983254cd3f45e865044fce69dcccbbc5f064451d46c3fc9ba1c94454e6b1aef33b3a8c18e8699846922a530446a25462ee93ccca4c944aa927d24f174988a9f4a1c5ca1c951e24a8aa667d24d56b1)) (k 7 13 0xd53f46a9fa59c7b50cd6c1a5424d2ab141422239d9d0524cd6b912552d935183b9ed26b183cc951924a9da5417b7592a2ea316aa0a4a8bd2e8614b92a33434e53b24a98a72fdb984c56a9f9171b1261fab516aa2d452da1c96ce4c5258885aa4b113f50595a6c26d0e3049d59c8b4ab06828c15888758caf24a8b8faa31ecac917a5a6e868f)))
(br 126
(br 139
(k 7 13 0x6758b5e596a1dfc45c7c3aa828ad556308f24d6623eb34585786654cf536278a1a3eb326cf258c5c9429322cb35f86b56c52982bf2865cacd46c909f6594358d7e598bf8faec549831ac9b23caa9433750d4650ca1c7ca1cde9650c5f304b34557f1d1514a4a1d5d275ee7b2b)
(br 90
(k 7 13 0xbb15d2a67a24d0e2bcf29b12621c794da3c5d86750c3d8a6608cf4b358cf19cbb43860b24674749ecacf2b3081574a92ee7a0f31d2ee96a11434dd5d52459ac7678e89b4f8c113a54d9d8395a545597647ac427ea654d763d8bb2c4c1a1949255262ed66bf)
(br 146 (br 149 (k 4 9 0x2a7394a543bbab68acf450ea2b8a8367) (k 7 15 0x1394748ea8e3253951ea61e44fa3aa3c7a04a9a525c9925da3a9caf43251db3a7259cc9306b25fe648da2a938bcd4c58d64b9a3a3a95153ac972948b92f4a16457d4b576166a317abf6494b9ca3b851a647566324bb51c59ce6a77b172182bf649599cdc454512ac93d5457114a6097e4090b59648c9284bd9cd744f4bfa38b98e9762cc9b16660afd924f67349)) (br 160 (br 69 (k 4 6 0x1294e52d4752711db39632b) (br 55 (k 4 6 0x4b5292e7271465dcdd2b252cb) (br 41 (k 5 8 0x14a9c99258c9d294748a9424a9826483ccad2d4a5627d) (br 34 (k 4 6 0x49d394ad1d4a460962b892a7d) (k 6 15 0x9eaaa5d9669b993274e52b4a464c744e515476bab8a924a52a7d23a9493793a562568aa3b5d0c4595c549254fa1b1625f8c122a44a94c93eab22923a94a5a5ccb34de4e4f65637))))) (k 7 11 0x1494752b171476d2dcaf2a4cc4549131529aa49928ad648eab33917359d7e4b527598649b5395d51d8f84aa933d2c656272bf23c93a728eacc58caeba2fcb30be4d8e24a9632b47f0e07b498c651afc8f2cc5267a58cac9caea8ec7ef28b)))))
(br 141
(br 143 (k 5 10 0x12d4e4262b1d9d73499a6a1931444c15aea6b53269695b534c1a98952e5a6a1a7325) (br 101 (k 7 12 0x304a4ae2aca632d1825e87596ce44e9529ca5b1d2b31526f051a6a18bb51d1db39394b69213e48dc4a1d1cafce6a7252c62f93b17c874dd7e5dd3b51d6363d7b54ebe2771d51e7f3309da6ea310d430b1ac98cc5a864da4d334f8319277f62d435d8934ccbed0e3b17) (br 95 (br 81 (k 7 14 0x2b6b3a86d1c94a18b64d8f649c5d332ce3da2cb19fe2635b9390c45e861f48aa3cea4d075928938b95c649724c48f1f4ea6104cd378a9832545c8b6491549d3e2e63a2be9bc948b4ce726b13729b164ed3fa1936bb) (br 153 (k 4 8 0xa52845306b1ed5e439fe932ce9baac8b) (br 161 (k 6 10 0x25a48c95172728ea8eb513951c4d9fe9f2456a122ff6cc872be4a4a5318ba4c488de3b8f63547b49886bb0a65d96219926ab) (k 7 15 0x262b522cb3a932524f172be4966eb38918bdcc98a8e929474766e4dee7b313d8a86abfc2345e629f9822ecabd192713992b2aaed7d17b9b2e22ac9a9621577252d6ce10a4395e2e8e2933544953142a6c92aaeb6262aed7d8745d5b1776721d4c23c855a9315cd16b5a2e59ea763)))) (br 71 (k 6 12 0x1255ac698d634cf6d1ae650d744556a3ea6ca312529b463785310e57a4d6b4323aa189f1834351c5c8b) (k 6 15 0x2673f2e41ec3714c5d1f72638a2e6a843a0a31a16a624cafb184f9fe57ad44f8d57f95f250be4f95f17a18ff5192524a9f45d3f2bc2bd6a92a2f4328e6e9b)))))
(br 161 (k 0 0 0x0) (br 138 (br 136 (k 6 12 0x59ca3a4f252cf330bf998c94a64b370b323d2a4db0609d5991ec11a4b54e4c92a67b2b11d306629ea5692aaacb) (br 101 (k 6 13 0x1615644e6ea18539208ae36a3b412b22c6826f1675ed53b79675fa7e26f3f2fd764fe3a9ca57332de9f92bac84996647aa4594a559b0899ae73d4aeaf17176ac84f97f47634bb8ca529ca5725) (k 7 15 0x4cc2c6269b9134d864a5a53226675f8734ad13162ba95e931535fa5657a2c6496a58acc5a95e59b4d1e0ce8bafc892548992669a3ce2324bd3d834d512bd8d4689196a7a1857ac91425ece44796244a7c598ee5faed472511d4e45aaae9ca4a1533d57cad6628c8b17c64a66b3899132a66e12a8ec4c475676745caba732b15337479193252516a92a6654ce57ec1))) (br 147 (br 101 (k 7 14 0x2bb055252910b310a6cb531a49522775d9ca52306f20c198a735db59f495898d752b2448d354bd9c8c14b5125c84fa568eb05454e43e86e98cb6932507fb7b5e5257b5f937afaa6263052733d95ccc4b85f5fd3e27c914ad1d1151e2948eb057e54e7f17) (k 8 15 0x2e452afd571316997e49891126b559a3c4491e7109334d1e7b25aa28b30cfa9a93131433712559a6e4957e5cd6e72a315795ab64963e332ba91264c96264f5054953120b391339e92582cac4e67a4edcc5aa7292c7c9ca5664a3f13598a0cb45065b394149ba3f1d272a39228ed341fd924f51d9ca93255f93924a89cac5fa3f1d316bca3e9f5cb049ca265249544c9c912a4a7a989f6ba4dd534ad13998b30b35ad63adc74a4cacbb8b85291a4897a50ce44e4bf609234992b549fa5644cbf5a84ad6b4d5f51dbc9134aeba4ae664ad5d2a23697264a3ac15164b11)) (k 6 12 0x14a4ba3f250972acb527582b31255991e9ba8c4e952d509d5aca93e8b992b2c2baff51c7f27ccf59e269b8609666adad5795837dbc59eee4fa76b1d7cb3a6e95cfd9733)))))))
(br 137
(br 138
(br 144
(k 7 11 0x5751c7f16b5887d4e919529521228911294af499aa6eacb2662b27d116ae196892ab19459865ab045497a5a91d6083ea747f6597f391662f53e51933589395296a4db7cae8b1504bd30512cc895ced41bc8bd305591626097ab6ced3317b418c8bd9c98b4cd3926d6b25)
(br 149
(br 142 (k 4 6 0x4a4c910a60aa5795c48d996679bf69) (k 7 15 0x152cb2cca110f53d6e53ce22734f495968d93b252b332dbe5705d5365e29e5d536ae38850adc719c8b52f64a11e38cbc9f8d83a916a1224928ba9542859ad4bd295be659b4478a111e97acc9b5b8bfd1d2f8d8b3609be832ae87859d6464eb2a6aaf1933e8e2b3514655797e2d33))
(br 174
(k 7 12 0xbd1b4528dab326c955e4a692d474b5b0da424f25a3aaa9ba5a24b479994728f2f4cd37a0841cbd2d7fc6418699a3b61aa88eaa6a69ff619694246cb75a8ffb4aa497a66b392f4ed414b61e4f52d5053f59)
(br 184
(k 7 14 0x4e49da7325654abaaaa8a9787159d0de4978759da6edf276a3a5ea5d3c5e8dabe9395a4fa498c996d049caf2b49531d272a68a3a1f596256125aa3c643265a5ea7b399293d49d4b4eef24bd2729a9eac29cc969e1829c9f4bd2753d27264cb68246c2c59ea309d2f5428f304879929525e67a3e47acd8613a6097b392249cd65bf53)
(br 189 (k 7 15 0x5e51f15228cdf22d1b5089b4797e2a5964bd5759ce58b186a7a52b4a824954f504c34492667b2430cdfba906c5d542dc8f37d36505270f0a123d4621e9523d2616f41494df2d4a94d84e96a60953390a960c7445a4a9996ac95987fafaacaf49324ab72cc9c92a44a94b12a59767) (br 194 (k 7 12 0x32c234c94a93621d668312d929866fa825712d9c92d929b42257a2f59254dd44668e879938b19287a3a16e51af49d2acdf2d4a94d83e96ac14945499292adca0a4aa323adf5984a55944af44a5595e8fa9d252b12a59767) (br 199 (k 7 13 0x49c6c35dad4b1cc49a2c8db4c5b92aab23655a2428f1b49a3c99a9ea38c1a58811ad4745956b3139225595e9594a9595a4da4cd52cb21e2fcb328cc3a5b3622ed661eb630e4adac9c9834b56c51accd628cc1558b391f39187478d8bd11b9c9b49529f472a59753) (br 204 (k 7 11 0x17a9992d3ace436aea53f1aaaa669f06d15e9abe97a96936c91415365ea7a9625b4199c3c5a9822d55264c7461d6f52eaa2aa8cdbc9697b8726f4b25aa6c6e7224ccf2a52d5f56d2f5924bd2523cdf16e479be9b25e9da561f53) (br 209 (k 7 14 0x14b2ad662855144a0459a3cabab2325029b32ca6ad2536c2a0aa25075a32547aca541f4532c48f519564e529565964951d2b341274b54daf49da963051b99af2b59365aaa44e54220af2b0a3244a5215d8b0a19c96a879926dd698b0a12ba04b22fc3a9124e9b58b21e64dd4415e98b1b4bd0dac924436a7cb4c3d2a136c32d55353) (br 214 (k 7 14 0x2dc8ea1e47ad4c92cccb15965912478bac951d504b54daf4aaa5a8c89fac925474df4da04505925a61e8ea54998d35aaa46353d4b6724e88dce56a2d61e649595bccb2fd7a23687a969ba4a96ce44b6733b2da4ea5a5aca49bc6502282c943d2a14660b0d5353) (br 84 (k 5 8 0xcb5ad4b2ac65a728d89560ccc9b19628d87530b18d96eb5) (k 7 15 0x18264a533b52cab11264a32ac939a9a84309224e9929b1be5aafc8cad29485a93a529b5754cd3e3a84e94160d1d06488a6d64694656987824ccfa9d353d235923063a9507d564b123d46559290eb3956596494acd049d2d53628458a8cab2b216b6f1f51e51a6cb7ab2cb0ea58afea6bd))))))))))))
(br 103
(br 77 (k 6 13 0x1422c6a8a932b5c84693ab927ca32965a48b7c5c895b7d2596946c32ac6f92a9290a519aa4e9232104b5213289da0a56df1c572559470f) (br 80 (k 6 12 0x6aa529e9f51d1565297293a1428c8f3c9b41663f90e41cadbe93a1e49ca330d1155a741adbe9387d55a4424dbe93a1eb5) (br 92 (k 6 12 0x8f25c4b4534792ea52c49d0a55047f35a764b9cc16d3a35a0c9f16b5ecd6a5a564782764f2b5ed3352e229309d255be23e22b3) (k 7 15 0x484d535a4e6f93e932748303ec3d2135a8c5ab0cb113a5aaac4892a4e9629089115b5aa4ca325495a744eac5be8884a91a588aa4ec85274b420c6f1f53b396aacc259214b656486764ac35947270d6d337d2a8f))))
(br 88
(br 89 (k 7 14 0x2a29d26a92a32c12a45b99628ea8d5d4347d822933d149a3aab5d4adaa0ca1f632a091b4747d3d4ae4b2131620a934b242929216a99628665c868e95ccc5564e545294cd2295cb4909214a53323e564652948522df) (k 8 15 0x2ba851c4d51464a8b524ca350a5d5b089548cb2fe5a5ad3446d3e879229583ca364693b210a75129b3d03eda54d4997e3b90f336583cc852d274b53581e64215d49a8a7a99b2ce625a9e9495a6424eb2ca14585321ea6cccabd6d3d23d46a524282893494654490f37c93a1e99a4d6f56e325484126a92d245713e95a9e97855e2e1f330df96a4e90a2e30a4a416676f24a3ea962329aa572799a1e1f4bd276434713593a4a8da5a90cf5961224fb2c49a2c8307d215224faad7ec1))
(br 148
(k 7 15 0xab2d22a4ea4f90627c83c284d6728cb7c6acb46a95721296559072759820c5b53d9ccac916f9a62e5466aaceb69d12745d42658cb1524e5335096a4e70e8cb7c274a96a9bf2159a4ca9842ad5334948da6aa4c9c23a6d5a9aa2dc552cd529aa92df25d274d06fa66a98d8a8ccda622ea92764e11765936a923ab9166c99684750a3aae491254446d29d2acb32f64289)
(br 143
(br 139 (k 4 5 0x58c8ecb452eaab193f21) (br 144 (k 5 8 0x1beb92d45f9724da944e9261869d4b5725597ec1136a591123cdf4489ca22c9b04b73553ab3) (br 169 (k 5 8 0xb335a964d52d4592555c9c5a9636f94b5d64b1b14d9aa5a4b64b0f) (br 184 (k 5 9 0x4ea3669ce45ccb50f0b993952b49be27569878a13256953672166c32a2df5065b35) (k 8 15 0x88a3a96aa487a54bd0c32247f5495b4e85cc6cdf12655c3ca697b276085c97f5b1723e97ac124eb32aa49aa34d9c86f9aab32fc56d4d61ae65b3521e24ec14e66a9689aaca93504ea2824ecff5ad41b4cd49ce4d3a44513ad3264e6d259a5ba32d2498b92fd8225b6717ec117e9a272df4b527599514b4df5052547513990a3cd6d2186c1c992d12a5fb06b64b46086d3067296cd69a09ad6e72a5b7c4ea7b2d49d664d511505752d32d44e3c9aa366fa969394d13abaa94894d97e0d559d9b9caa29da9644b7c4ec9d678512a5085496a952e4bf498368aea52253615b9c8adce69644b7d2d49d677b)))))
(br 153 (br 68 (k 6 12 0x196a9324a50a660ade7f916ab30c54a4260ae41826b6facca1186698a322cab658889aa60ab6b38e26b157434a8a9508834ac67245669d) (br 63 (k 4 7 0xc322cab32ca129437c50ab6bf8d99693) (br 58 (k 6 12 0x6090ab91825f8faa31722e6d2cb07d60a544192aa917e6d2849706b6f9fe5facc548c11a4792a566418c14a8df0d6c11b4b35c84e5634adbe69acd429d) (br 53 (br 78 (k 6 15 0x871a4ff1dc9728c9327d723eb04519566a97acb2849089ca3adf304a3418a124cab488ce24e41b7e56b306145d963e966a5) (k 5 9 0xa31447fb045a9215195652a548318255b2ca10a16f9feb3)) (k 8 15 0xa5182b92fc830da95284b31725085cde45cd9d8237d663914d52972469529096a37ea36509f90a5a7f9be95a373d07d21c5f25d1722d964192a19c4f32ca31bd2f3fc4890695b7d6612b6f95669acd429d0c95f972418338a6398eeb38fac14a8bf3696618245b2cb90de20dbe9386f3fe42b34e934558fa4197e5c845b2c832553a5089d4b83787e2f9be7f97f6959849accb92feb643cdf46d494ae9a570c14a9964197e2fcda4b9662863e92ecb20c60a545292b6fa4e32cff90acd3a61))))) (k 7 12 0x1be65a5c8b9be37c6fa2e4325d72d788f2a47d4ab0437c8b6591e44b5e4e536a50b7a9e7fda64297895cb51d52dbe20d394ae4eb305c95311136a5d0c524a95994ad50ff59973399089ccb51d4d5be22cb530cdf8d882a7ca496b47236834ad3993ddc95a3625eacce52b27e5a5454b9aa3b5b)))))))
(br 141
(br 138
(br 101 (k 6 10 0x5fa7c98aacb72b28ca8c245129ca32a517a9d2724ae32c12b28c9194a64a317595a4694a62e12a936f92b99ac420ca323c938ba66a9) (br 95 (k 6 15 0x45b249f092a6d92489523b91622c914f962bb14258861244812844ab25369315d47526ab24a8b9be8323a106874ecff5dccc0933124d378b93924e4a4e53b62cff9989bc5d3304564c9576a3) (br 77 (k 7 15 0x64d748116ebd262c58ee37cff9eaea57cffa591e24d5b476ce4451757e6e4463e87186319a63885d419179b93747d4715c1256c7515c47d1c2e34c6330c4a20d3719cbc528a93e92b474c998864cc66e37c5a95264a4c64b4ece2d45a94a4697a48b24a98fa54ad96724b1f23ca611d6f93e47ad4a52acaf498af8da8e9264ead4a39ff25699ac23a5dd6d971f95e479fea3) (k 7 14 0x12f4fc1dca6498954fd9f2cea5d7d2f1dda65d850a55862ecd30872ac891f5a63d9165d9acbf2b146498a35d8c9464a328f2f4f6ba4bc558fa988b14bd42c30a16193e9327a30e5ed32ee56831be92a664a9262d5a6075959929561858a229db0c9324ad32ed071f125285a64580b11ecfe3a9928b4a9272b61895b0e3e8f))))
(br 143
(br 127 (k 6 14 0xd354c90a24932c45d545a9aec49a86ab0931269290a5d92e5307b49e1d3617660a4cb150d7eb50714d8be4a97e48539929f44d8a9aecab92a2c5d855a2d076b17e56cbf10aa15d9a733) (br 126 (k 6 12 0x2ecab24c26d525e956508ea1723ab04bacfd3a4c487a5cc15889b28576c31765d4574d97eb5151ad982325219fa629d93f4c65325) (k 8 15 0x90c9519243394b44d90637efe928acb0c6b37d255c89d4a89517ab94b56230cdf4944fd8692ae643350899aa62a986196ab9909211bea6a25194c52aa58952e5633b0d54dad2248b5254d2545354844e8c23e96a9b5491e2a57e25d3f2954221e5da42c327ab549420cbb61a4b615c89f8db45534a530633051060b549a6c8b4ccd325220c9a285a32b8c2c31055c97ebb18289a68a9354b52fca1176fa0a5b4889a6982df1828b046aa539a6982c3b68b3ce45dcfc55b05319e82a53650da445a66698bb61cfd3b11)))
(br 148
(k 7 13 0x16a518a3d0dbe45a6c4a972126b537c8b4dcacbf11292a62cb2623d91e2ed7e4b8959965fd6c4b9466597e58cfc16abf32d768ecc64a20c97a6c8f61bf51913d1975b4488f4b8cb9fc5c4aa324f543a692e1432b9f92b9886196b434c48fbf84a91eb54cee624cc337d33b38df4c5964c57f11)
(br 88
(k 7 14 0x4ac45d25659469f1256596a61d1c658de4f9315faec28447b2ca35288cb2cbf6092f0505da67313057e54c9e8ce7d2a6565493ea632527a3edcc9890d631263ed0c98a0d9632d3328546ff0856188ba4b5124b472ee2fa629dccd9628c5f2862ca0d72508cb2ecc395849b2cc34ad1f0f)
(br 93
(br 95 (k 7 15 0x21cff1526a9725a94228a32a19fb4d1065f4447fa9aa4a329e83a9f4489fe8cd9ca1499175185f4ecff46517446664952d535354453b46686a512522cb54cdfe8ca228bcc450ace27b4328d474ce233f) (br 101 (br 152 (k 4 7 0x13d37d3345d113f48b93d45d116fa66a9) (br 161 (k 2 3 0x10f4cd11) (br 179 (k 5 9 0x294fa45a1e92a4c5286fa9526448c67ed4ca30a5829129f94733) (br 62 (k 5 15 0x27a5e5173f6a6b9ac61188651a66a52349110651a2e99aa4bd) (k 3 4 0xfd244a914a28f166b))))) (br 77 (k 7 15 0x794149ea4d6327a82b0c9ea4282a0c5654b59e1e9ea327ed0c92905a9906618d6a1d1c35a86988a582a8e7ecdc09318cdaaf9067952c49906871adfe8b8969225493a5b9aa6d25c499424296ea5828ff43c6b7e88bc3d475b) (k 5 12 0x274299ac889fa35a0aa5a84a18a1cf4a3415428309f94652a85434c43694a7d224fd3b90737))))
(br 153 (br 68 (k 5 8 0x41ab69d4dc529529d97acb14387ace1a88eb913a9ba84ff) (br 95 (k 3 4 0xaf2223721cff) (k 6 15 0x1569330c2a49d27ca149956518fe831266194341946b91064fcdf3bcdc2b2ba9470f49b160ab878deee2f90e0962fd9c874f52f3aa2e9d9631f4870d63ea760a274fecb))) (k 5 13 0xb515b4d93e419725091e2e4a1958df65c1495a3b171be379165abfc608a1ddd4a4ad4332e7f11)))))))
(br 105
(br 127 (k 6 12 0x25a9ca4e1529ca4f3b58d4b90c7c88a332943c274a52dcab2a596324834e5475989ea433b8f93d12f4d8c12a59753ad82756b1f53ccba5c544452547c51c556733) (br 135 (k 7 15 0x15654aee939671f48b4eb2ca1196535254a8cb2760b2b13a152951ac4aa76b21eece26e42494b926e0b1f15b9791e4acadced3624a958f9674bc3aced214ad97151423552f2548308360ae6562d4a52e4832863e14356d2b5c93e529432524aa32ac7d12b5c946c322d36cf) (k 8 15 0x49450a5e59ccca5a5e50d374ad9e4de528fc9c55a9699a7653525ada6e5a4a94a5965352544656125306963d91e6b2a695cbc92c8492a4288a6c5494d5b8c9224a95d582b08b3a7e99b264a958fc543252b25e90c7e2b1915b4ad3d4e91e2cc4f6568f678d5445251aa928fabeadb214b497cce3f0525e4d96651d2aa6ab695921112959d83e8b54d9665a52b4b50d2b0b9a5a73714d495cbe3a121a5aa695ae4b72ac4f942b522e22fd)))
(br 97
(br 135 (br 153 (br 81 (k 0 0 0x0) (k 6 15 0xab2ec0f61fc4543494df4acac10ea5acedf95a842a4b91c6221ae9a9ca862552b54dbe2ae4a50d253e8df4951223854957352c5534184d50541b7d431f)) (k 8 15 0xb920a2846f96eb14166a9f89523d3990c7c54dfa9b07b1ad722a52f2c443a5ea1418ab1ec398f6b18979d9635591d486971f4a9312b24769690c7d4705d8eaa0d446fa83790ae23dbd475c95651b3d361ad4b47d1f4312a5c8b1222894c49c9fa2fcfc274b12a52ac18f86b20d0516e9b0a8c467eb95d8b52a28fa845093a3d926b9008ea31115d2f4957255aca9b678359429290611f4b4c52b1129b3b04ab7cfd9da4ab14846bc8f26cd667cbe2b2b)) (k 8 14 0x1214b4106df5351d494bb8fccd2b4e44acbb2a68ba3a306565a9771f99a8a4ae7253c8f2cc2748d418b213a9fae5771f90c44494c1649be5d8b19fa42494df8b8a5c4494a2264c9440a22df304ad9764bd394470e2fe5352b110ab4aab72f4e6963051156d399fc7e564ad3725eada4a6f86090a54b252b1f1394952f8fa84a399c545d89ca534b8e9621931f4f45c96a3ab3cb113650aee2e255714d4aaa3a26ca15d993170c98fc567645c20c591d63e5899343978a8a634b296954bc52d26304834e977112c42fab6418a5953694ac541529d59a5e608c92a5298a9762cd1558c5e56fd))
(br 101
(br 135
(br 138 (k 7 13 0x17f5755b0c1dae2f4f1318be4c576629ca4f731773f28e2a539a7adb21464518a9b9ada8c9cc4c48d55517519315754145f262434f45ee69292539d2c5893a969521cc3717d7753ece2a567bd8a94667e65c5f8bccc88a9a13141ac5219da5f2b) (br 93 (k 7 14 0x5cd8313f534b1b89394c4d2a2d0c93ae649e875b29eb992156686098cb5274654aaca8d7322ea4ab343adcecb990652d67a18c1a4d73adcac2ceb12d298c8686a5d1c8b92d276b228eeab392d514bd274ba09d52972a33589d2a6962a4d52e49d82852a6242cb496aa5452756333) (br 78 (k 6 12 0x54a32c10fa45946a51933558b56d3fa18b114658b7cd628c771ec8324c8e62d438b8b12f516304b12a4fb33) (k 7 15 0x3ea949f0fa48aac8d10a9535451a96445354752a22e8ecc5675560aa92ceaaa86b92e6c1ac6243835cd639d8a4a4c839588d534fd4c497acea4cb686232575353c90b2d22ea6a5e82a6aa9514c5b0666b115282a96169b793b49d820cc931263527cb75289f20dfeb087d495aa297174318298a7f3352d6347))))
(br 127 (k 6 14 0x24294a4f1514f8acbd0514f2768e948bd2feaa8ae5da8c369cc488da60acc4957a4aaba4ea0c4e547a7aa62a485254f60b3b1255352fa3a5227a98aed29889474b53d82cad43) (br 126 (k 6 11 0x9dca452c6facd532a3435d860e869f1662a686a9aed4b9e91d94c5c5da7e8ea8e565254c5299da6e9cc5452e2f1122a58a7a4a4599828aab73d11550e9e6fd2e2f2b) (br 130 (k 6 14 0xaaa3b3322e5888c97658aaea0d742fd768ec5e6609d27aaea0ccea62ed1da5c9ca39554745897698c9e67212b6c29632f13d09d4f8ff332ee4f2b) (br 138 (br 149 (k 5 10 0x2253d2c4a94645ad2537c574cd622a67aa5a5f17) (k 7 15 0x50445a8353494aa8bf5d96b8ec5c9ea4a16bb4af4b10a7aed6f56ed6a915259a944fa43594962f3b14b296d2949528ccdd39147a5a3a244834762f2f0a5459474e919475825a6f651cbb636a60be5f8dfcba525aeb755317370935497b1d8ba7333)) (k 5 10 0x4a52b256bbccc90a962a57612122d2f59a87334e8b996698ccd434ae8e2a4b95365327))))))
(br 149 (br 93 (k 7 13 0x4751713337d43359274b1fe928894a5fab10df87927889e5051fe24c3320d0e47e4254d8310cdf50cd64852d475171070f3ca0a9b0adc3d36589265087149c92c86220a641a66adc3d1d465173fdbe22e88cf4b1485fab92428a88bc7cff7e8485fb1f33893c4517465152c4ff6f890a3e93c44fd45c54c15aab3) (br 89 (br 127 (k 5 15 0xb14a45ac7c8faa294ce42987e0ced956d5753d889aa92c84f6a1ccd2d08b2d63e92bf494a22df) (k 7 13 0x4ece45ac846fcccaf9be1aa9d5359e4863f27272888a1304b16f89d24d6a4466637d1193a4b151394bd3324aa6c9e2b19047c452527a9796294b7c4a9524993a58b062b1722a23a41d3d1620c9d475152c5be23a935a84f6969d24ca5c7ca592a54a531523f2f0b9a895294ac62e22e8fcf64efd0a7a3f332c4cf93a2f05)) (k 6 12 0x6f916254d63eccc7324c67899a55265311692a6614a67a4c734cd2a771525e96224cb12744e92658c5449dbe43daacf50a0c6aa4a1e49d6f877458a923efd16f1550a2410639a868eb7d418f9fe9b))) (br 71 (k 0 0 0x0) (k 8 15 0x1354e4559176321cc91aa549265f9212ad4ba1a3f270c164a7292a76475be554a7af74754e4f15027556adb7c8b41aaa8e8a5b7d6b172cf14ba7aaa9ea74b12fd5b23b1f93c14609aa8e91f3262aa1a23172424e9474e6224e62a1ab215ed538f8a9ab71547d92ff17e419125c9214551d464d55982fa6e90b7cb7494419536f96f158f854d218a9731f7e837c7b28e2a37cd58cacc4d972b19671f2a6519aabf7f9152fe5fa3e50a6e8ab7cd50add3d1f59a6e58cb356ca34dbf62e142df3549aa4311172908bf4de228e890c451d8f9058cc9c4e5258f91259947152428a890acc5fc569e37cd5ada3eff166509068a9724466e10e59ac7118f8b344537225ab17998285be9c935889ab3320a8fa6e1e23e4dc5c16ea141a4216e51c85370f2fc49cab90850a0d8359d4b87cce86bb)))))))))
  · exact (br 146
(br 80
(br 81
(br 46 (k 6 11 0x42895498eb290a0c8d3b94a7a99a9c4491b665315492b476522f5923257d1530516f8d95f41a4c2cbc90f948a95459315186439924098ed9057cd512849b2b1) (br 196 (br 94 (k 4 7 0x2447949ca5330c91292a948eb0b06a468eab1) (k 6 15 0x224d9408f4311e4912a453a664492258a350510231cb25518e168ae2c8c343d027507d58881859b46d9526395640b3429c53aaaaf40881618c72a4c34995630c30e5653a05b295)) (br 1 (k 7 14 0x2051d2a50f20c910d94092655a54409128a9626d1524088db0c814a9d49499216672164c918869224da22d5248a34468de43986408549645e21cc31e9563663a21cab2c50687922cd03ca4e522ae6621c7f24cc93fcab31e2a1867934d1b8583a9e52942562bd) (k 7 15 0x6921e82a049118e40a3a8795219d0f4747a419228a9f458a2a6d152409d43a8da288d2548af43d0246c816195695089324912a6163267a21ea91a4893262a2725958a34526161d509588b1162b2922759492a277395e4c94a62abd))))
(br 147
(k 7 13 0xff2c661d05054e4b284a448a717a9737f0e28282b1ec631ccd30e3657c2c58d1b2be1644a12b12169da9682a1f1f296a9a169d93982ccca09fe9d993150db1b4b7a7aa925433d26822374132537858a2afd0f4dd39153418e8adced4f52d3d1b65798f391524f52ab3d060ad9)
(br 158
(br 100 (k 4 8 0x1aaa4db204365050d552409f43e9b6409d4a5) (br 184 (k 5 9 0x25787105b1a7f5f6449cb4c63858a3ec745cdb9c853a668fce55323151bca9341) (br 156 (k 6 13 0xa9a2ea3a1699cdc9be1c29d8e549b2a89164b94757a670516f6f92b59d5d36ec61b37742cb154d8e99c8cafaca55a8e54e474b0b142c8d4aa92d3) (br 163 (k 5 7 0x2a4caa0ab2b64919a69bca42a62e95a6b4111b25cdfa09a61d60b49) (br 198 (k 6 9 0x1492a491a82a5a0b2b1094aa929a9b64b26a6d92b525094a94b41552750ab4aa7e9a94b54a44a5a0a9f) (k 7 15 0x162c736ca90daa4a6a8b9b64a916548949b254cdc85a6ad32a3235054b1ecac638d92bc2254ac7204a9246cd2528d33ab3a543650b32a52a2903c59599c6d8a91a6afca5415454942656751669f8a5d25351b43a99aa910bceace8a9b29595a444fd1b58d339ba9615363a08549b36382905dba7c639a634d8f20d5f1bcff4fe562132b4fcd325cea46cd34fc69cad220859f58e45aa4cd25d3f9b))))))
(br 169
(br 108
(k 7 13 0x4fadcc30c9a495240acc4f95227ca918ababf2bcb113e3d9025b8b713e2d2049cac4913e9b427c22636a9204fa750b32bd024f882acd0e6197e1b562cd13e5b9924155e1394ad8e8d8e6ad9b562a50a945cdb398af9ce522449f4ae3612295acc89afcaf15ea532822c7d9c90695a4c4192e54b6c959744592e57a949f638af30d0295)
(br 88
(br 132 (k 3 5 0x2672352c8ecdd55) (br 148 (k 3 4 0xa54d445af495) (br 68 (k 3 5 0x4d49a9be59124bd) (k 7 15 0x154952f43e89a2e8ea334da5c55504b821b70a31ccd5e899ce66a7918e668ea5e88b34caf2a285b1e725918e668c72bcb8b34da9a97a429241b65ece59a3a8fa4a9a4b8b0a5e86d1d4bd0bd16a8a599c8cd1b4bd248bd254d389))))
(br 133 (k 5 15 0xb3a8849afca52f6c68da2ec7244cd25d3334caf09896d935ed45c3849afec62aaa26995edf) (br 138 (k 5 13 0x282aa9419ba9649ce4890aa93eb1c4d1ba0a6ea5a56514898bde4a5aa2c928329) (br 143 (br 73 (k 2 2 0x2fd05) (k 6 15 0x4fac627e62a8a3a64a1289094a48f222552648e44495264a124d28eb8aaa4fa3a84992572126495258d315451d424c9449ac91ca448cbf4aa961fe0a75)) (k 5 7 0xbf34c22d7e48cd366923324bf6d8bf28264ae69bb6d2729))))))
(br 70 (br 88 (k 5 9 0x17a59254639b65997a1a6ff2bc2bcda45892c72c89594ce45ea5289) (k 7 15 0x8b37caf34c244733351b2bcd2126251b64d249ad2f457d25121d4890895f92a66abc414ea415131b549930b2569fccc18e489d454a24a5a8e99d46924ee2e9fc7c2833b42d174ae72bc91264c540fea918c48af4539268b27d7e2a48594eaf34c554a8aea927f21e91a9c5e93720d52524bfa8a259b29)) (br 69 (k 0 0 0x0) (br 202 (br 15 (k 6 11 0xa714194a8e515b28acacd328e6ca2b1318e5ec2c85ccc8fa664acdb47e528a85ea9e164549a903514c529425124e4579a5094a56213ec72056f4a5b235) (br 4 (k 6 12 0x1479a92a48ca50932463902d933248a6a5e9025499231c816ca6219b5158d3f152638ba6690cd3948b13661235) (br 26 (k 7 15 0x1310dba38c72f4db85a3e99a2b3916566535245312f5123fcc72737d2c9451ccd3790af8590b44a668aaa4409fec91b622f415153f1265292aa2ce53163902d92669ac2421f515d57d4a895c2975425529a90329) (k 6 14 0x4ad092acff15cd91569f2044ad5e4bacc69ab651e673f1be579a69fc5c40af44ae168fa2a48e52282a2cad3f6ca12c71171553f425b258a16db)))) (k 7 14 0x1374a51b15c813fd67958c32de2e951a644cff2adbe42d3357acc3f8ff48a364b88fc5da6bd1be87a3644d0b46d2e156df46d3f43d9adb16b48d176c849cad0f476528fa2a2568da3f494c53747616c7))))))))
(br 62
(br 100
(br 105 (k 3 6 0x236489567f94ab3) (br 111 (k 5 10 0x8924481102cca525252b256a7b1a123ca7ea930c4dcab54a2ebf) (br 108 (k 6 10 0x2466e94a3652acc4b9366197e5390adb23648a52528929f12223639acd82810ce9f89b105338fe9f29636a9) (br 84 (br 83 (k 4 6 0x73bc9795867b3719d5fa7a6dca4ff) (k 6 15 0x60aad293fc8da4e1bc8d982754b9fe25d334f84fc6c7325cd70b08ba6cb71fcb3204850754d966a523499a269f8d8ab1fcbf25299a7c852948ba34ce353352ce121fc772ad82cf)) (k 5 11 0x13d13599b69721ccf2fc9b09724c8121d668ba9c21ecf19e4dc2db6a5)))))
(br 130
(br 88 (br 84 (k 5 9 0xab3fc639217fd8d751b5b1aea312ea7922c06d0e6f2e088244d076b1b) (br 108 (k 5 9 0x18e59a2e9326c20c7f63a7c2726d686c2957044ed474dec385) (k 6 15 0x19d1d43c831fe9b98e2346d169641fcab37ef22c6aaa1ec726ab345ca3cac4fa568bee5a9b08639668b9166fde561c489f4ac49ef298c849ccd76a790d37f9568d9a495a4289))) (br 102 (k 3 5 0x4e5b2a921e5ba2485) (k 7 15 0x309242918e59964539e489061858b1c2c85c6c8b3a809f5fc6d36408ff205167508b19d7e559859e1d48b53826abf62cb367a3f1b204ff2ad1258c47e362dec7474ac538f245ce485a0e7aa91529507b27d6e27d2b598c762c1fd8e39a6e675d43115345ef26051d6b46d94b8961692526eab6a7a2cf0facc6c2cd6d4f44fd663640a2d52102b32a52ad9)))
(br 170
(k 7 13 0x1332b31533c182ab67a668f8891e563858ab31f1a0baab4dd0f8aaa44dcab548a952732a8902d0a5434d660eb596551d54b644ee3e448814de664ee2a12abf48cd3859b2cd1359ca42848d92ac391a53918e1d8e64fd56a9113bcace3036760cc39cab3350c1bcb1371b08a8c2455b5263ce448d0f63876399894c53942556a92137117e349529ca1321da90917e69a13213645ab1)
(br 160
(br 88 (k 7 15 0x2e234e422c8d3790e69b839a271b7f98e4749f08db0a455646d4b91a1ea90c7bc8ab34cc7b0ce46da2e9ad6434cbf4a863afd52d92c260869a55b2111826c9a631cbf34d594e642182148b234de6e22d05234956236bf4fc9faad0f548b329) (br 96 (k 6 12 0x27ea5906258b22a4954d4eb4724451ef22c8eaa4923710d385a526ccaca4b3294aa26cc745194e6391524ca755a6f0f) (br 108 (k 5 13 0xcca92b72cc16e756351d4e48314e67a16618de3da449f31d7e2931b31d674fd378792ea9) (br 105 (k 2 3 0x10b52489) (br 99 (k 4 7 0x12b4e5530b1529eca4879131515295) (k 6 15 0x2ccb7aaeb1a1e2fc489064fa72ab43e2a1ccff53851c678d94693a7252d674d517488a34fa6ebf43c4749f8da1eab6792728c54d2330d8ba3a3b1b03fc6ca35fd8e16a9))))))
(br 70 (br 220 (k 6 13 0x2524ad477f8aca72a92b245484954c66ebf1b64f93b51d1d9baac639029d9574b1564e5fe8eb4d0f) (k 6 15 0x49122791294c5534f5394fc399ff375f8cf23a63cdd56a589ca3ac727adb45c94cacaca7a44f56464a61ea9171ce894a9c624a69244b3443ec298a524fe72909292c921164913c912b1)) (br 60 (k 7 15 0x2a4a528d062a4c7254ce254b14f92224e9a9fe98ac737c392728ee6bf13e0972b20c54a7c914e66eab26a9d9574b135dc85498e83b1851a968db6e8e20c2daac8b28d4b95923231474ad624ad126c99a4ad824892ad325231e470f) (k 6 12 0xcf52d735f88eaac830ea2ea6a8eafe6e4749125cab20e462529bb3c7787aa452d3725d0f54b64d313d548916c8c24090a44982cd)))))))
(br 50
(br 143
(k 7 14 0x14757c9aa8f1b4cc46d3b366bec905ee2d4faf884d56a62a75fb1ab68da66d31a6648a3a3ad33262e4e46fb26774b09ed24a4ccd21b18a9a43334d6aaa3a3a1d48164c14515294f54b28aa3a52bd27a8eb1ea62ab45296a8d1cc94ed292f2b0ce62e475399ac8c8298e9192331d1b9aa7f0f)
(br 89
(k 7 14 0x8d919564f4cf82aa44b9a6d90a72266e42cff475a6139476a66da570b29e4682897255056cb3419f53919a642d1520ad924e561168334ceab886ca6685c148d34cab9c89342c8d2acd34893ea5090a255e499b254860aa4d310eaf24d1ac912334cc99492634e16bd)
(br 170
(br 94 (k 4 7 0x165331373270e23b79686eab19a70b) (k 7 15 0x28e2e8d646a246794e85b7a449346110b5598f8d0bf468ba2ca1f1528a9b98e579d45653948616a8a662a62acd08797f150598a91d529511d115523a8c73352ad914e5497911224a67595251a66b04455522a5b2698a9468eac9))
(br 179 (br 35 (k 5 9 0x52d0f13e4d8fe55c2c2bd4a2bd2a42b6423aab938fe6ca1e6f9234855ecf) (k 7 15 0x52b044fb1cc321e918ea6c99eaf1b267adc85af4439be64941324d343e2a20a64a46a918eab1a663a961643caf37d9e2a4c9304a52ddb22470b5e9ac63986578d3324cf5b8a92ac911b28599ea52166789675082a470b225155492e529568d0895495e4b99a853590b5e88c31d52648b233c63b654a112a93650a1a7153659a42d7a35)) (br 35 (k 5 10 0xd927e8ba6b612f44297a410b72bd4a4299a12264a9433d334555264a345792e66a14d642d7b79) (br 188 (br 26 (k 6 11 0x10aa91d48d11a579a6a5075234a7549b26995ec9304336526393734ccd85af452c5931d5229cd36484baa49f1b2db31d4a2a4da5c50f4e51d2459a11a48912a93350a247330c73398269c2d7a6b) (br 17 (k 6 15 0x3a90a9391a67912a93045299eb72bc94a16bd1524892945463c2cd933d4a19ea927cdb3a84f98627d9ed59128aaa49325ca519e94aad1a1122464e46aa4cd4286dca452c2d7a6b) (br 53 (k 7 15 0x9f91b1057e9991d9ba964e53329e0a87a46a90935494e69b24106912349312697549162bd3e22c97365b622a6cce57163a944ce6ea59a61b72987a0acd0a9a4c8d2bc89548a9488a936d92850d39492334e16bd) (k 6 11 0x8290542aa47523442d15639a634d5ea50a51d4a7235526c9a657b2422cd320c975292244b049998e7f8cd948c934e16bd)))) (k 6 11 0x64a94cd214bd21e919653660a305a6648c3468d35e964294852f59287a3b9117b54db65e93b9fa2e9ad842ae8e489928ea1e89)))))))
(br 44
(br 74 (k 8 14 0x4a51b23e6c962c72044adfe2b8a5639025ea34539b25b0ae4098e0ecc7204bd469bc2f58e2f4c251857912a9294bd469e46c98e94a364a515365311b35512198aab474766e970468f2458d84697a9595ec62d9be4a66e365022c4e623adb2dcb3a3f2363c3c22cc759887d4495a82d96096e6348db65525f46c91361144b0a356305030912b10ea9cc552942dfe45c5297b0b3164da4c7b3fcb763857aa63da948eb04930c2a99291845282ac4e6d3) (k 7 15 0x95a94bd3051d0ae6390251555410b1ce97a34a3431ea63b8c2518bd469e45e9b22359a2f5829708316e82aa8b12f4a23352e0852b98e399dc48d7aae984a349cf22f4af17ab146c3c294cd304bd0df529626097ab39592b488bdaa88ba3a1ed31662367fadd52485352a562204a960c14154875183cacc770f48157829b0ea334caca424fabd4a1b2b3204ea4296e60860c6cdf4a4ff2057ac9))
(br 38
(br 68 (k 7 14 0x2a5352f46d95e8ba6b5926b5117a2b9a664892548a93990263c850923a235b65eaba9a8db574a0cfd3587887a3a2eaa46d254bd3055643da6102a3aab214d60b312960b141a3ac745d35918752456369a1e48535829931f0cd2f506338bd959222363a304b182875364c1234bd69869af5560e7210e657a04bd4d592b3) (br 32 (k 4 8 0x2a4d90a934cbdbe91a34d2143d1dc8a0b1f) (k 8 15 0x393348782290aa4792a294902d92a20a4a23cc246ca5684b9a427162a4d9426262a4d9424549b284c4c55909365a682e2c549b2848ab34d05c5ebcd6152aca52b11fd0b152d933c34ec66f8d943a166bb394b234a5aac6cb4c9fc3d058f8cf5b4d3234ab058b65830559d84848a91a5393652920452235050f260b12549b284d56c21575550479234d30c36c9630559ea4548d26c8811e8692890fa086cc3cf22a4694684187aa92f4cd558791a4d969a0b31)))
(br 32
(br 74 (br 143 (k 5 10 0x48c972acd32468d52d1d163bec3c31e468e91d87e44a3b1ab88ea87a3b05) (br 197 (k 5 10 0x34c67c3d1d2ad9120a4a4d9879293671ab1ae29c8ea4a63b31) (k 7 15 0x54a721c8d282a12b1152cf23637d0b63902d91b65ea426390207a3cdf48d043414168e50505c68691e4d93a9151d6e218f291b663c8c94cd505878548c23a94b7d0a43d36479416722c5295463a0c114ca44a53358a2aa91623a97a691263fa167918e3cb648f31))) (k 7 15 0xbf25c75234235525e9026d85baa4b12bcc724ca3b18a931f1a83085549b23a982669295ec74aea922a67e2523699aa99a9024598f0f17ac924682890c1523a38963a9234163a4d50587860af4a564c7c334c72f46097a3d084aea6ba92367f90255e6d0648490d1f1a2f4963a8bd31cdb48c3ccd451e929ad05058784150a5251aa9304750a9545054291ab12f63b31))
(br 26
(br 68 (br 89 (k 6 12 0x2a4cd2f43a97a672964fcdf2bda6559494860b2b060aaeaa9112e55a7c2c4cd234bd419494852b828ff69d8c829571d0aa2e902228a594d872ad4a3a97ac9) (br 143 (k 6 13 0x204bd20a558bd69a47472aa4092c919a6829d4aaa4499a7c828c791d8c82c749aa7f0f15631902c9) (k 8 15 0x2450f474c9364a0e25812a69aa2f5918e6fd44489932121e8ec242c45d2b290c548d549b226b5954549365092127560992565214254966921565495ed542f68e2f4c73a9052ad3e50479488cd87a3a64842ac491364424a231cf230aa4c9174639fe75152cd1567f98ebdaade458ca5a47b766d062586d97b473a8ab4f947488bd6496337cc98785eafd178e90b33c84ac4d9aad9c99aa2679b236d3f103211829faf68e484812f4962aa6397abf48d053a8a92fcab26e559ff054f89fd052948c40a930534ec617a639b72918f2341494cd61e33494af4b13663b31))) (k 7 14 0x58df50517a8116284aa26cd54555d166481565b2b88a2d6599548bf43d1d1672b94a425547984e440e4512c65229529454c13c8b11e4d246cc70f641aac8d5143aa1f154a552505474e5556ccc469a826c8d9878a91a60b49))
(br 20
(br 74 (br 143 (k 5 10 0x23a6397a8ba6b232364d64699923a5afc638e68d95694b4c9aa968ea470f131549626090305) (k 8 15 0x23a87ca481141948f254a72848c76cd846ca13131b3490ea1d6166785173aa91a562504796c8c12a487a731533cb13642331023aa469425622a4c16784fb1db240d5443e2a0a2a91a56248db256539424d90d22ad0f54a72849b38b2c6439be858ff31e9f67272549b331b0858d64acaa539424d92a6bdb0aaeb839d21f675246ca9331a28d348c63c3cb1a1767948cf409ac204c7418f20bd9b98f0b365154b8b133d5618244c2cb1273154ccd9698a9304b12060ab3)) (br 102 (k 5 10 0xd92c4484b12a51a2345d5e90f364da254544851a5b96255087af5352a4f246a0aa5) (br 94 (k 5 10 0x1d49f43d1d13e8e891295926b22a99a17551224d9624f84554a2a3a8c952c7c1b5223a94ab3) (br 54 (k 4 5 0x11f2cc8fa625990b47f3aa9) (br 58 (k 4 7 0x3995ea93242cd31aea6a47cb354902a5) (k 6 15 0x115154141ccaf2289f12aa4c904509552b113e489678799221e9f922a927cc74d4c98f902156832449f3256643d4727e62a508a114c99096220a6491b49192454d54a551525892b26a833254a5d))))))
(br 68 (br 89 (k 7 13 0xb1364a92f44ab343a97a6705b22d4b4193f2bda62bcff829572b0551d4cdaaa444b9569f081102639629533458a34bd4184a99a588fe60a0c9f4ae0a48d053fda7632166c8952f48d91951829571d2ba1545d2bd02204732bc8a4d428e6b9d0af34dff872ad4a1828d204ea08ac11d4912957ac9) (br 143 (k 6 14 0x236a5a66bf0a991a834ed3d4758e51e2e9ac8ca5a46488c72aeaad310251d528b8ea24d334f87fc86c68ec149aa7f0f17a909fe8b902c9) (br 53 (k 7 15 0x972bc2a51a5897a528a5c69d421d0b37ece1fea92f6f26d8a9364c1334bdaa9172a4db31f1a830c12f6822aeaa911555f91b3fe0a2f495558abc6a7c13edb4853fa0a96506ceaa9a61624fc84db82a47630a92f4c13357e28ccf2c51a11aa930485af556918c12c60b1d1be336babd8d94a533a495f2dcdb9f85b19a4fde5379a9294d58f0f13e40860aac9f2957ac9) (k 7 13 0x43d1d07ac68ea4f9234d4b187a3b7d1521cd2a66e94549626690b34d7b551b69094b43cd3a48c1294b1dc8cd254755e8d28d14a369623057a9ad0427d8d58e429a90b6dc1463a420e6454543989552588511e505668a4aa4b13a8a9a1e2ad9e51aa4d93350a20c9f11a93c3d1d12787a3a251d57a28b471d49f0c7ceb0ea2c3c87aad4a23)))) (br 152 (k 7 15 0x1454110f8aaa251c9f43e52792c4544753c8a246a0a33d020963a98e619e4815e99a41563390d35299b492fa31cea51d0f476521d50f8a8751b4190945d2143958aa42aca0a0ab14542363b295492934cb15e9a4638a3aaaa93049fac469a08c11e8b34fcf2d9) (br 164 (k 4 5 0x33c82b64a89b35520ab320a43c8d415371f) (br 212 (k 6 10 0x42443cf2a086946a0a4e479304a927ed9426ab61674849551e5412ac58b4c3c9068d18258c16c2b3) (k 8 15 0x25248a42a9282d90a30919ac48b1455524ad3f6ca1219b39624a93650908b37da631d35878b11a60b8b3585490534a52b142cc59a6518ee93a26d926a8bb3c82cf46c8d3b19be4e5293650943a166b1526ca1241485aacd3c58df42e9e11b38b133caaae28ed3ca093ec6ae28ea5c8d0f25895284aac3c94e60962848b16cb4c544f2305b2365630559831e2e9ac8c99a36a59354ff8eb6afcaa8f21e67a46b4c9fc3c45db234c163f61)))))))))))))
(br 152
(br 80
(br 97
(br 130 (k 4 10 0x7554c9d2ad529ccac27ef335524db) (k 7 15 0x1cc492acd51ab5510b21481a7f150b65224f294568a5141f0b5358d89251c949b31d4ac6da0d3a274b129d5644d3d6ad044e881aa836d2b3a9068ea751b13a49a04ab4a845a072b4766a2a5134d50a4adab23156a2857a54a32ea6697ea79489713ea7a8945555751ac4e9d6662ce9d2fe3e09d4aca53347d2621495588baca51b6c895d844ce069da57292ad458a889a9c6b24c9d2264591354b65ab0f))
(br 111
(br 135 (k 6 12 0xa086d2f49558aacaf84b49e469d9ec2c58e9309aac589514a524e52a0a8e6cb6c2b9524558e409569f) (br 79 (k 5 10 0x4d4954f5333654742c7f892639569ca0b154ad29) (br 65 (k 5 9 0x99aa2a3a743db6424d47919a729246416a6a3c7c7fa57151b70b) (br 149 (k 6 15 0x42d1314e14ab32f4f63786f519164395f230811626cbfe474b0e6bf26a428b14a94aab15685b4c69a7715) (k 6 11 0x9db6440e47334f4698c736e470b2669ec9d1f105a9c544ded247d3d5a5528a95d2a5b22bb232a699c1482a7f0b2475f4ee72754a42f5038a90336e4747)))))
(br 83
(br 79
(k 6 15 0x10313b42d6310c7949a262da06c707d2355644d03639fc63a0699a1424d1363a2c949aa639fed910a6a8fa4159aa9)
(br 135
(k 6 13 0x12e5189d31ca3138c7258bf2b8c737c8c959a629689b1cb19da4c94a3e1b28fb1cbd91d7d471156399a205a6ab02f12d3a699b2b7)
(br 142 (k 6 12 0x254812745a66a5ea258908136d5db49245934ea3afa9bd244aa2a82ce4276168aa3ea92d236ccd2fd52a8ca440cb26d952d9) (br 58 (k 6 13 0x5054b09d63aae57a0723152a4c1448c9fc2d1f455d95493b3fd35b4969a4d54a085f1f5754fcaf5493f2bef2a4dc48aa164ae469da536313a57d1c20b2b40d5557646a3a7739) (br 149 (br 44 (k 6 13 0x28c2268d12d8e51a0723247554cca8a8e8aa6aaea674b2be48e529aa8e5bb4ca3a6685a534119a5491705) (br 30 (k 5 8 0x25463204b336cbd0573fe462a2a3c8e965f893698d33355667) (br 23 (k 5 10 0x9c99a81cf47fb654727e999a70b10391ca4a5c5482a9727) (br 16 (k 5 15 0x1ec9d6c8d23ca541c5b23c8923e89a2f8c44990e5b93c6c8f2631462249333acc8b40cdb0f2bd) (k 7 14 0x936ca5234a544996e2f93c4e98c5793a51acc69a0a8136cbd049a8ed350505858d527449b1c5791a760a327551a5c8dfe2049d214cd34d56670411a52a9a97a07c49126c715e51bfc9d2acce050694a89e31902599b65e8571ec5faac89a4651bfc2fa4cce13))))) (k 4 7 0x2f48b48d0324e40cdb91a7682a2b39))))))
(br 69 (br 153 (k 3 5 0x94a1f474ed23) (br 174 (k 4 5 0x1272917e57d453d1263fa7715) (br 160 (k 5 7 0x1263fca47f9069da1f150a94f9073d1465495e5e93b47) (br 188 (k 5 9 0x1151fed34146a90a8aa0a4d1a6828d34149bb5252295b28ae744d562599527d2569c93f3d) (k 7 15 0x4548aaaa9eb55052946c87f94a2a2bcbfa3891a0a879449f1a682966672a4bf8f8a47f90e4f89f5f9465295224d667d1529c9398a9264e89540db3b11b294a2a34e3e21c9f25ca92be8e29e89b1c59a1c9727c7d49e8c91a96819294f5152524ed1c94c7ed7951278f93a6c89f4e67a4ee2b87))))) (br 55 (k 7 15 0x91a3a9db64934f49dc5491a769bc2c818db40c58a17552171d51e4648d1fa58bd294b12bcb7878db82d3c428a5d1cff4ee2a2a49728d15499874542cec7899662ad464b95f3f18f6346e1618f691e449214428b294a8d6252ca5a372b0792bd8f5d18e6a9ff3f2ab4936ca39b7036cd045b9261525ea9295d068e82828e0b2b85a761b258c0e4733) (k 8 15 0xa32a46d946930c7356468ea76d92533d2a694a77152568da463da2a9b84994ac7204b320da70b139126c73fc9f5994a22ac736487a74d35b9051b2948d2954d5634f16e2725347caf27d6613e3ec152995885ca55351d3b9f9294ec4e6a7235e857c8e061479b87d69c2d3b14795a93050af81c8c522a4b321e69967294ed2340c6f332564f86aaa57a59a06364919fe42d565293d1d56e58b1d350955b98e55c0c6c8f29a94a82b6c41a568e9feb312942d3f19c79638d94292e9f09f1d62a46e162ccb76c8359d4674eaa4fb41))))))
(br 56
(br 94 (k 7 14 0x1fedf21cd531c6f8cd999394ad1d918a74555d4ce96182892aa7910a1893a609a682ab18631d1f3fc8791a345889e274792354e274fe429164544093aa75199a4a48b085294953c8792888e30d069d205be4ed35282235ab291ab1f63c3c94a2a5384594f2914f0b14f1f6392927eab6f88966afc4a49d4550ba08b32949d6f88343cbf9989b2cc9d20d16d3) (br 82 (k 8 13 0x12a63c3c59a0c9f18e39a8e46cd58a8dc9e45123562591064ac9fb3853e14b8a436dbe882a7cbe668eb79115ac93a1064fa1edc9e4511c893990922c90a34d372668318e6d9630f1458797e9f3c89528829c75148b35d16d587721898295a0ca4415454d4f26693a42af21294aee57930a428918e59982248610c4c114830964492744aa251a4860a0ea90924a3490de5e55d53d3b29f45454274b19193e9de94f20155d4cc954f47d1628a9651a52490a92df27b7953c95cce0b39) (br 96 (k 7 15 0x225493652908a90c54484f244c1440845afcd3416562c89994ebf4153e46c8fb1c818785fca5491663a9508aa483d504bf235054a9d430d2a6d079505794a62a2a8699a8878ba3a91ad9164794a83aca469165027d12e505566991a0d3695660a9d112268b218a92cd) (br 102 (k 6 12 0xa721e9526cc32fc618a23c8d946abc2465fb651aa312aa48feab2148115e5fa242c88b36e72449b2b1) (br 88 (br 154 (k 6 14 0x4287a2aaac63a7abf20c27d0a4589f5793d638ba134da5e45330d3a7910a368ea6a9245912a51a245fa6e9191587d645a44910a6393a7987879919691e57f29) (k 8 15 0x6c95445a06854145d0526c8db879068d14ed520a4686fa724af0b05155153c899b55b2449b41e4695a60a2a89f13e2f916c740d0a2e90536485368ea0f2453651a6adc42a9151351a256309f60a3a8aa8a2d9565aa5901e90542a241511631c4b27d03428ab4e9a6d227c1cc7a2a9644ea0a699c834efa8291a34c8dac96445baa4eca4853083feaabf18e2b8e68d21ed36ca544a88a8a8bf428852490520a7d174d513e95274d207a28a0a951b48d2c88513b055d5153c8b6c1575356f22f285235124e48327eb321)) (k 6 12 0x69a546d10f639664b93661869225564f8b4ca469578879a72b27cb36c869accc318e4faac53abd3ad5))))))
(br 62
(br 96
(br 60 (k 5 10 0x14aa91dc6d36c952964d64669cac9592e59093528aa4aa0c2b893638a716d7955a3640e6f0f) (br 180 (k 5 10 0x2acd39594187a3a418ab351554ba825561e5f91a751064692e5fab22769269861105b295) (br 70 (k 5 12 0x9087faac8b2fc971a48354c544550f555524992e59962750c73fd52409b295106958d92a61ea5) (br 30 (k 4 6 0x53c3c97112d322a52aac2ad524ce923fdb355) (br 20 (k 5 10 0x21ebc906a95742ca552b294a3a933504bc54834d552a49b355) (br 160 (k 6 15 0x6390e831264381552a5c5392a518878de3a90645812008d244ac5522a5494a44952afc21cb25889234912d30692262a4194aab) (k 3 6 0x6240aa5491a4d9)))))))
(br 82
(k 8 14 0x85a52c3db44fd7487c55351123c952188a9224d5a49b221f5d1a66ccf7728d0b6399b2364936392e699234dcd3bc91631ccf27c97a7858912c736497538b38be9dac66717e58a0c42da65fcac4cd7e9f3ce945497e36467ac681a77152c691a072927f338790354d3f52535a38a3a53a566494a66699523fdb35d1a65fcf49eb5535958275625198f0f06324d8e4b8c7518f2bf2cd3f410df34dfe9b8b7409592168ace5492a58e106534e90f20c495248113aa92255705)
(br 88 (br 70 (k 6 10 0x592529c84d549a6155548aa59185b2951522a539164d94a9d43c91243d0b4dcd321db3150b24495305) (br 130 (k 7 13 0x3fc9323a2c90b9c91258c8b27553211564e9aa7fcac9090f4ad9921771484f21e5212545243c722c8df53e722549d54b1c1346393a69b48b4c7d47457320df63da5472cc9fa8a422c91222b995d48b1063aa755335) (k 8 14 0x46d522921e6187fc8d3330eaa5566e830d26a841aa539aa912ab1522a8639b6d94e4a9aaafc554d2ac8b29c912d310e1cd5531d1b3561e129256d29cb1c63b648daa57e214a331ccd236a9559a63d1464d92a187694dd061beaaa66694a48955845b7cc34ccd95f9a65106a9fc736c9714d50a5494635481a570f4dd35418255b2009b49fa14614d44fe2aba8c7aaa6aa95f8852549d27a0f52a8a90aa956454ca4895586d10f6cb129518535564455b259225a741095cf547a091f4f6aa21e35ac9514f455d1c9d0698fa7a67916d22465fda6521289ad54aa09f6f94e61b4aa0cd4b5db4a68ba13f599aa4355428c34ad0f1bebf34c43d4b4dcbf34ed2d2cd62a79))) (br 102 (k 6 14 0x4a453b644a62a829e44dc8baa9298aa6a31cab22e0aa92045f9151e5354155289214234ab5482dd8e3989a3087255aa6aa18fa5354638e66ad54b2288879865b86faacbf31d3ea71fcd93c90295) (br 106 (k 5 10 0x6ca546c84aaad3a829a427c8334cb36ca0a5920489059309b28d) (br 84 (br 130 (k 6 12 0x31cff26e7fe1d9918f631992255633cb729c83398df7f98e792568e8db4acc78788127c524e52b474b743c8e2d86927cb73c8df31c9730c9f205063aa748b) (k 8 15 0x4753951c41a8323135a09070f09f51d3f31cea31e2a33e6a0c73a89d351fc8d9fe63a54520de733fcc70aafc23a1761f4127e2a428678d24e99d2a0aaac5585597e45b3e6a1864aafcabba8f44e8ce0754d4834e91697918de274671bc83878a99cc9aa46c75f91533c891b69d55d542fd3748c67c3ca3d066a13b4d23e20e7b35aa89f1657120eea1566720cb71652a5053726b0f13a831662a2e9e48d9160ea7fafd232aeea116a799c949670a2168fb1cab206aa0e69498e7fafcb310f6d9fe41aae2a8d)) (k 2 3 0x8525475)))))))
(br 44
(br 74 (br 130 (k 5 9 0x2925b98469a249ba8a7f98ec128a4566e7f98ea918e3fcc122d522a512b11829ca04d5) (br 105 (k 6 11 0x1b2d51b294a3ea98f6505678596ec70c124ea294a0437c79a394137e16730df5068e37cd957672ff) (br 135 (k 7 13 0x1514ccb19754d4f22dc9728d16a8ca42a4cd94a929cd1449aa28f99e19ea92bd624ed236cc6c1e682bbabea68932c481a9c8b948c1a8a3e26e6fcee2ac714e3d94633c79548af1ed4a0da1e8c34120d62732529c982a8a0450591948a9588a5a772b4fdb2d5) (k 8 15 0x8b37cc30ae6a98f410a76395e5888ba0a665e9868d266a09866f944408ff4696c365aa4098e3548121694b1d1a6f0813fd06364a94a48195a8e9c9e44e51d9babe4dc73206aaa58a3a3b3722d1b31c73a0a5c6192399a963f9be12b3a96f4122c4ae8291cce364a495a6a22ca56dd04e62ba90c8c9f36d8704f9846f85895aea4f9d51d949538aacf4123aa0b7c6da2d8e4ad2951cb724e5796ea728e8b7f8b12bd2114e4fb65aabf)))) (br 170 (k 5 9 0x31c851cc813fcd519ab10ff8a96254a92bd1335ea0ac1) (br 182 (k 6 15 0x95a8e4fa1ea54545287a368bd25d95429ab4114727cbf43d4a269335e8da3a8a5d14d9334bd428bd366ea8a9e42fd4a5e90a6a8bd35682511524dc492059a429ab05) (k 6 14 0x69a94bd30434cbf5288a2a8da6690a3d0d9528ea669aa4294426b0f34cbf528da2fca9364cd4297a790355290a6ac14529452a8ea6aa0a8d0a243d153c8bd698d546a0a4d))))
(br 38
(br 74
(br 130
(k 5 8 0xda34c8b3093a691be8907fcad2136d1236cc7acb04d5)
(br 105
(k 5 9 0x4ac8313d4568245da47913395883a39673361e8eca41a48d5893a66ce44e9aa858f6439fed9)
(br 85
(k 6 11 0x14129cc331c34912df28c37cc31a53957861ca439565394e8df63ac4448d257b546796e9988343dbe0f47720d86a904f9e54ecd)
(br 70 (k 6 11 0x22a6aceccf36d4747429c8b63a367f902242a949dab2308791d2c8d9aa399ff410eaa8a7633e1f37) (br 60 (k 4 7 0x9d31c30b294d53e3d8c12f6830f) (br 155 (k 4 8 0x2426f4ccdf10357541379be998b70f) (br 160 (k 4 7 0x2bd1b3fcd5236398a94e9aa288b70f) (br 40 (k 6 13 0xc7205353545754f37ed2aca730f1129c8d5274d3b906ac3d529ce94619be2590e2a49d34d7c94b12ac86ac3d5f54e445a5894495234d54878d29ca674b) (br 170 (br 45 (k 2 2 0x4e4a9) (k 5 15 0x8b5753337cc31aabbad6caae2afab219933a6a8e9aa3b0f1523491c9c9523d)) (k 6 10 0x1630642f37cae9866fa0c409aa2a42f0646ad34df878f437d6b5748bb491c548a92046da261e5b1be538a91e8d92a4b74b))))))))))
(k 7 15 0x75154854d44eb545557a4e9aa2f49d3568222abd2147a17a6693b35354a236cb60f45116e3f0f0c7574d93346d3049d0eabd879e42f4ea2aa2a6aa345486f98ebd13e37aa62a9a8aa428c76aaac19c3d958932dd063361ed30cd909b640a6b05))
(br 32
(br 74
(br 135 (br 143 (k 6 10 0x63d3c9aa92206062fd7a95b0c408ea29b7d16c7a2a51a30c3aa34f2a712b4eed23cb7d3326aa5a6695a9305) (br 35 (k 6 15 0x5252667ca4d951ca5a771513a6ca2a5313a39a36409aac361c639aa204d561dac6cd74a3a2cdf073819aa9f9024165733) (k 7 13 0x44d230df1bcc16db06cf0d52a682ae8792354e2a5872908d506069f9aa5e8c395a0b331624e9826ad444e8e636cb763c54a08f2d90df30ccdb4afaae88aaa51a1b4894e47a4554754533828524c2b4a244a49db4a92189a68235430d05b211))) (br 142 (k 6 15 0x1a69d08299dbe128523093ab112324c14a36bf2aed22aca246a82829aa895249ba9e618d5a0ca53915691a8237c8b8291a33d1f4a47aa9) (br 156 (k 5 11 0x5106720c754554a4e99a7923491ab2a9a2aa3a77690f24084eccc8b37cc329c3d54899cad6305) (br 149 (k 7 15 0x85a8e5a67a948f26cd048d28246d2c4094742c81ca6824a4a928861a0cf230d415591b230691e4ce6cb4c2838d14f71548a6aa75230ed2a4c14334bd2151250505a49694a4f22c47f24ca7549b23d1624e9b223541414391a4d9539234158629341414d99992c052bfb48bfa08a23c8891a549454d546a0a75) (k 7 15 0x45a66619be37ed3232474b09d919aa8ad04a0a77371b663a930534c4a523a09034fe666f9862526cd048d2930508879144d4d049193337c6130e4294a0c6a246df30e3e20690a6a5e90a89524791aaa93647a2269196f414cc6ca9cc325d1c3c8d522a91d1d52a4dc427481356464a51f13ab39025e9ab23a3a0a1e589526e275)))))
(br 158 (k 5 10 0x52d415a6564d60b9d20a3c9a64b99c75243470dad9) (k 8 15 0x10f4741d4a23cad282a2c95e544591485d055d2fa82ccc8287a612d23ca0adf17ea08f28286f17a81ccc5eb7d0651d053a8bd574638d50f5524097aa70f2829845eccc82b7e1e3225f9051e4ce259053aa9c6129682ccccaa8a8ab7e5617a6c93b4135451235058e8d45e94704197ea9a08f26ce94a0e554a17f2b51c0488b0f4297d257691d54729aa38d30f17aae83d54d068a8a8516a854a146d1d4cd354b13060b6d)))
(br 26
(br 74
(br 111
(k 6 10 0x55294cd2c44e94a8914a66d245653d664895293a7910a5a5623c9a49e9624e8c73fc9d3aa1ea90a527cb1638e64e9fed9)
(br 97
(k 6 15 0x1e425c8323552609020ea1eaa4c13ca72349626cc3c41a7255840c0cbd36e1e95a3b230ae5597a589aabf182559ab05)
(br 83
(br 79 (k 4 9 0x364851fccd1e48d4146aaac9d) (br 142 (k 4 7 0x89304812c4394e440d392bd626a8ea69) (br 135 (k 5 10 0x14a6097a54d04811a46395640a346c952d5103639a646956b1) (k 6 15 0x811a430ae2aaab2a48f254a5217e699572ba8a76184a96699cb72a2c9a7666ce42529cb1c6095c7318e3f95ed55f8db5fd714e52e4ad4936e0a75))))
(br 153 (br 55 (k 4 7 0x2fc859565bcac4487234a72bd40d21) (k 7 15 0x2f482c850324694a0b952568197b4109f4acd343d36bb90aa5d7421c69a08692a4a22acd92c5392a47a274731a4f28298418469a08a91e91a484f25260a0d0bf34e824ad639489c957031529cc86469d9498286c2f4c12fca94daeea5a3e1a56225cd3274c12c4d92a4c22915e9592b9f8891a5395e8834e52b90a06370692042a148692892b484f24a48146a0a45)) (br 174 (k 6 12 0xbd044a94bd354a99499e4a4cf9e86928d59304a98a85793ec143cd52a5b21aa54ca4cf15257b6460953151aa54cf4a741) (br 181 (k 6 11 0x6ca2ac7354ff0b12f4a5638e6295566a89734c732ea82a8aa521c5497a6914ad9308c71ccab354439aa3994a6122854ab315364cf2ea8a9ab290de94cf46393a39c2ca741) (br 160 (br 41 (k 5 9 0xda429b289144311a4790fe3a8f22f4d21d54a1d4e64390a61) (k 7 15 0x3a863ac549354da6c90a890c45112936562691825796e559e419e69549b24e982162695e84dac4c1274326a86f1e475528c12fce61a50e6110b37927aaa8e24e9ec2cd9276562465ba772933d47277158786aca5491a63a371293c94a2e862428a2349625e9aa2a545274d51cc87294c245)) (k 4 7 0x28e8ec8c499626ca2b0f20685b4d05))))))))
(k 8 15 0x878a94a6aaf45896e578bd528a5304bda08a5304bdae9bc1d67e21e5faa48195840c1523908972ae065543d214a51d57a4153f1032b40c1e94a3aaf521148bd54d3f4ad2140c6e2a5032f4211021c94a9f1aa4b1d48a40d21204bd37ccc17abf4148199ad33386d97a60afc97414ea2a48113abd0d9919262c556c787849b1c73205292ac9d355058e84e9e4bf2ac60c153ea720a3ca4254869cac58c3c9f5293a1566993b151d4baa957adf))
(br 20
(br 74
(br 143
(k 7 13 0x31cff11d51e46698819be1f4f24625cab819a614b958d72358d032fcd3c3a9c4ba062753b46c5e9ab234ae1e43d565f88ea1ea91a4b13060ac31626990f20d56414e62f49d1a50248d0b63b7c2a53b5660a4e55554e4733)
(br 89
(k 6 13 0x21c7f6c99e356668596394a0d1d1b28a9295463ab8a724fa5c2c53a6399a54aac31cf22890b08a2e8db1554902224816a8a96096305106216559b32b33a724a63ad3)
(br 35
(br 69 (k 4 6 0x6c8fe6107f30872b113a39aa479) (br 111 (k 3 6 0xa552469364b119ea9) (br 97 (k 5 7 0x16f0f2343661e85a5cab162bf0cf549625198305) (br 55 (br 174 (k 2 3 0x548d2d9) (br 181 (k 3 6 0x4a5594cd492a469) (k 6 15 0x485030611e4c194ab2a495220db234d04899a699efc6cec431e1e828b769957a31b2365529ce548a9151a4ab859234ee6787))) (k 6 14 0xbe903baca43913e5f96269525590d35892e5194ad913652aa4548b7959232ae064e4a990ccc67a1633d0b4ed2399e1c5d4d59487234a92ac9524a52152455aa6676b0fe679b35d2c21a536a596245)))))
(br 53 (k 6 10 0x409fe6aa0d1d14e6f91d91a5c41a7230ca78e90b2c4d53353eab0a94e6426da6aa4c1441a728eb4c36529a0aba40d23538c73549d459034ed2336d86247031533f999bf0f) (br 68 (k 6 12 0x274c2368610e46d609b23ad0454914548a9364de22ccc1999a5b8ab33cb72a61e354a98e89d4f8eaa71565897adf152338ea1e8a22d97e4b9a68b) (k 6 15 0x2c433cc2b4872184a2608d258ca4608d3495645ece4348722958234c8d58b6428897236bf3aaa4275529499e186610e4a52bc451545d6c9821d4d94a562408d283))))))
(br 158 (k 5 13 0x2ae56a9a06a915260d746d2b294cd52103c915474d54a4e8da58ee466f54589a4d9) (k 6 15 0x6d13a909668b1164ae671f28a82b7c611b209f4e914254d5153645d5496266887334b16a887a46469aaa92c4ea2d2d52b3154d44b9163c9d57b55)))
(br 74
(br 143
(br 202 (k 6 10 0x2c451205552aad28bf34ed2ac91a894a4187694e4a2949aa469a422469468c12247ad909d224c1b4ab305) (k 8 15 0x862ea8f0f2ad0509aa3b034ae1e918d5829293fc41a75176b09f25d052fd8787116b8a3aa39a62366f87a0a2370f415874f09d31cab918a52c61e5f9a626a9098ea92960adf15669a4623497414ab16ed32fca62acd34143ca0ba31a74f37d120892321e5f93591a0b6b1034ae1e5597e91b0c878eadf08d879915c53591a0a69e8c76a7149879214ae0a2f440a730391ccc186a737d335f97f5a52b33caccd4619034ad4ea7ca51d8794f37d3369847712e4aa5b90a941a8e4f98e87a6b590c754da60bb1))
(br 89
(k 7 15 0x511a6b14144193e958ab34ccd2f49d9c9e5492564fa3b2906395e6f1a68b37d0637d052ad3e455298e8539166fc8cab266a4c165689099a165794a75455214ac6fa0d1d82883558a591aa413a638f283919a6d9)
(br 35
(br 108 (k 5 13 0x1526096234d045b1623d15234a347925c4ac438d29f43c8ba0986999bebf1626fcdca0a66d3) (k 7 15 0x216a52dcbd3a8fe18e45a9526186c137d9e4e9e4b117a42d9a37cc358ce54919e58852944311e66633c339067333458a94c233c1868315ae839ac49d24d160e62b9aa4e9d43d20d866faa405c756f869b7c9db4986504c394846d866f9d437c74379be671266fa0d5227437ca44ea52b15e9aa69))
(br 53 (br 130 (k 5 9 0xa9418a9296728e93f2114adb1154f552accd45494b49) (br 105 (k 3 4 0x834e491c3c34a731d) (br 135 (k 6 11 0xd918e6a869418b64b8a555d046c844abc30a95523d1522d8df30d564b944294c1818c1295b637c9d9a98e792823d986538d28d) (k 6 15 0xa393e42d298ed0437cab4f893a2a3c9b29faaac69c8df3a8a737e3a25cdf4191b3708b40cbd36d351bf9b0ffaae349aa077f5c46dd1d061b6839c9535c4db4d4ea42e3b23)))) (br 65 (k 6 12 0x894e4690d230aa4d906f2bca537c8b44a72186b1348c337c8b185521a4a9185b22f05b98666ae869a09be1a4d96184ed1d3333d1617) (br 59 (k 5 8 0x12e5591a894e4504555897a4e9a41e8b66991ad905146956a9) (k 8 15 0x2765b8eb4112b8793e228eb33039afc9734cab1e8551d46946935484db27e0aa715669a8282b7c5f8b66992e8b02a95e39c3c308de4b0aa3099c214de9f19a75448b13367209d559a608a1293b694a682b12f4d2144972ac8d41467a1694c74130c6428da188a5308f4308323682a428d21899d521415fa962dcac30ce4d325ca087a46c3c9f6c8ec0964f8eab12f4d21446110a3d19d526c830d045047a28a0b332fab4a8282a9e66b7c1e8a22d9a64ba2d121d)))))))
(br 158 (k 6 14 0x33452d4195a8ea53542fd47529aa6727c919029a9d4282b4cad526da6b0509f4d5472054a4e8da58ee454b726a8ea66f546096269246698dad9) (k 8 15 0x355055246d5748528e8797e5a5a627cf24560a4a682aea2cbe861a08f282ccc6a97a6697d504794154a6f14a42895af55d4862a0f4cda2a0adf08510a8319c3d1747522a3a8e68d549352a5aa1d4a4aba909028d2159a15305266a0a3475335820732ad5285234cd0a95650a66c856242c29e3e8595999a142fc2faa48ab4822d04c7ac9ff154d47f9027502d1447546b557b550b15550aba8b16a841956a92f54a1d5955542fcab655526c8bf2d355654d35ea15150eacd17e69956878d9a0a947a05fca55922a9443d554550a66aa42968a3350a3a875aaaf46d22b213c8bf34c9d92191ccc22d4a6697b5d091a9555214d554b5a252859b2a5554d5ae93342d7b41289b9205210ab54a141ccff54902751b4cd3544ad5233642b13060b6d)))))))))))
(br 80
(br 158
(br 100
(k 6 12 0x36c7509baa4ca7fd548114154c540813aa9cb1c2c53c1552153056c9a67d035d558506b354540fe55d244232a16c6c155203f9d52e82aa4a32adb69d15e2e2af599b6a5)
(br 79
(br 130 (k 6 9 0xa535457ce4491266f94f492248f8c736e4e455278db641a8f2288a49f57136971634ca2bc7d3a8af9c9aaa9) (br 95 (k 5 10 0x12ed9116a9058cfa379b48b25d2629d1542e2622ea6c7) (k 7 15 0x2a4df0c740cdf539b24d5692a4d94e62a2c73b2c6ff4e64e8d90949e5245ca78596554d4d99cdc4266a0e8624a9353c88952509368c3579164892e2ad296f8d524494a2b5d1348d5240846f5286a469b4338ff31cf24689a36a55b21ac7926a7d1b48d36d5341)))
(br 65
(br 105 (k 5 11 0x8fafeb7abe46d0ba79ff1716e639627d18f0937c8b) (br 130 (k 6 15 0xdf36d1746c8aa2f410c745cdbb8b0aaea6b7954416ed995892a8e246913391a4e8a8919feaf5454f8bce48912a1d53a6aaa499a1647d1742e5658e8e45e7349) (k 8 14 0x24ea3a2e2676351eeaaaaca51d2b30293c6e6a529354adaa4d62a58d65294d50d58dd1e53410da47c95e25522a5ad1aa52d346aaeaaa94b416c86aa8aa9575854d6f2282d942c691b2a9b88d5575ad5353526b41b48a29226aaaad91459595daae25792d269226a260c36c6f30d2a3555240d8d2b4d65211a939fe9512b453067faaa75162a59cc8c156c72dcde31c973f885a666f32aaaa7251ca6cfa9e9dc5d09579fe4ad094a527455bf37)))
(br 72
(br 84 (k 5 10 0x135091a6ea5de51b4507d3299a9cc5455a5423493328e67506cd55295055e0d64994f4161956d5) (k 7 15 0x30cd553a2a28c6aabc3dadd3a3f9b32b14e5b987030af28ca51ec91b0c3792eb74ac5c294bf28291b0cb74a93c6c889366066d09d5b9863657edb0a48da9a99455062a4a6ad514e3fa54db5f94a2fd5557a2c0935b9569da086b1568ad74d93d87d8589d4a51b1ccab6191ab3))
(br 58
(br 163 (k 5 10 0x94a723545794b294e4f29515e1f4a75b92648cbf61a7ea929230d52819b442d53579868117edb) (br 170 (k 7 14 0x9a95d4d589b0da541151aead2a0af29a8f28924661d3fc48d4c8f2a687729a90b2168ba74aeaaf89a0a2a48d9542d352569ad06f22bd754fd89b892345d3b4d6d2a932ac4989a9891a3ea9af95330d022477757d53aeacb3926aa99622055dc492731c3124ea95768269a3f09) (br 177 (k 6 10 0x57d3752c40d53a294b2324f0545491965454d5ae90336caa3550b4cd0248d868d847d53494e60b2b) (br 184 (k 5 7 0xa0a36b4a7ea95245460ab4a9610c551e551919a739) (br 191 (k 6 11 0x9b9a691a9795246a9a534524f051299ba0a69d95152d2a8a524a57ba4846aa44998c6d36d03bc8795252922457a7ea94256634d4b41523b39234163f2b) (br 198 (k 4 7 0x6550545494a6a6a8792bd4a8a9395860b2b) (br 205 (k 6 14 0x456c2a2b02a926aaede4a5a2a69a83690d55155244ad269d24aeaae9fa3669a0729282a59a709094d862ea4b12b48148de3ea046db295f62565caaf2a78d320457ae9864a61339) (k 7 15 0x11357cff54d29216adda48bd2c45cdb40d53a2c8c85b12a9a4657e52a50b3c5d5d54e4648e262a71744e6693c144cd0930d02ae8db654545246aaa455216948ae6ad759f0af2a6162b9aa8146e6e4d6964d457b54a5596821e5812a42bd1b54d2454d5f39828b7a7261d14b7d455d1525053b4b151a294a9ab7d039189cabaa09bf2944c9a8c6408da8914e899be79425a72b))))))))
(br 156
(br 30 (k 6 15 0x12952c18e4099ca591895205a607284a54b19ba979512352d2a55296652469b84a52a54a346d33465216a533d141b66e4dda6b4a97652ba54d5515) (k 7 15 0x12aa2a2b3712aaed545bb4c30d2a52c8c61a670540caa9beaea668483c846a9c6f408daaf8b9860dab1524bf4fd161fea722cdf4245395f174551f179334df95ace8b882a9ca5aec8d2963899aa669c5d4d2acc3126529a70b4a42bd4a4e8b11e5294ac8d6657cc354c8fd1d4d14b29819456b48bc559508d328ab2353b0515649a555267))
(br 149
(br 30 (k 7 14 0xa31fcdf10957a7e7f9bf3757cbca6a848d5a0d54bca926ca52849bea0abed31094a8c6369b6bf145355b2bc8d53493544a5323146619522a2a74a51737d3328b099b9792a4d9152bf426aa112a4a526fc2c931b355698ff51d17a58d91a49aa24a91aa9aca64616657a948d252953568267) (br 23 (k 7 14 0x4e91a49acd0306d1a52946b1c675b2348f284aaa8f8378f63fa3ed91e529e3a545395691a0a810da29c8730e2e31e061b5665485fe751f4a89d17ed515681a9454c151510e1b487154a342f3a95d493b514a5a0a54d2452d049da8a54ca509e28ae8c463cd435535cea3e952a5154171a2ba44da4b0b65792a49ad0509aa89197e69ad2a0b64a08f3792d2690d5a0aa4498d36cd26e267) (br 16 (k 7 14 0x3f91ac708d639b46318e3791a4990eb328e61c0c17e499fdb21fcf234a5424e929aaba2c516278ab30cda318b11263d9366d18cc38b8df1fc87598c331e0616645d3337d295897ed91e4694a855a54c3455053555267) (br 9 (k 7 15 0x30ccd2ce95283650e6d5295151b2a4c1469895a0a4682e346aa6a5a479364c3425024ad5448cd35a5416caf234905a4dc434a129486321c93449fe254a93fd2985915255469f8818c645a949d19481b54a0a46a5a54a945505c68b0da4d95e4a9504b2c26aa2aab4a8251a7ed919a36a6a1cde4695246aaa6e267) (br 51 (br 184 (k 6 12 0x37d039197e69ad21b49528e82d906d40d5d918f2356829a87379141b49a45553535682b4aa434d0553a16414d36c8ab34d2749) (br 170 (k 5 10 0x2ba54513692bac2b657912620589534ca9aa2a6aaa4aea6b412829aacb09) (k 7 15 0x9d0aa51b348f9fe4395e5fb542c4af29a0655a941ecd36c95232a5fb64a926a552750b28f3a2d2d9276ce9515d52e92bc927b0c143c9125fa96829b254c54c289d9a935328a8cd5aa34d4131294c8d4b4a8d554a2a5e56182e346c8a9a4af2a08a584a522df415450946c91ca71bc5))) (k 7 14 0xd31aa4ad052341469a829199a2acbf5052352894e756934d4148d674a94148daa8a8d95e54982ea45746fa26d26caf2a089584d542bf054ec6fc8cd35a44992ac6947416c879504290e535bc969349414169371))))))
(k 5 9 0x152a4af28fa533515e54987174fc2055e549135598703))))))))
(br 164
(br 148 (k 7 11 0x36c9aa8c8f8a3959b6a98a2c5d6357636bf066dce2e28d4e459be5e6fad3146bbaa67fa9e53d33938bf36cc98595d1f5178ecdc938c366ace30d4746d7e23a61dfd276d93b36d470f17e244d97654d4a97536cbf5290a1b2bf1b252a4edb28eca59ca991a93afdab41) (br 133 (k 7 12 0x1556a57f46d474dcc9053946a9abc9da2cad1347c55d3f34e56236a2a7f1727ea79b91b58d3f9d96355d05a096793c7499a3a17b6525585515555f845ecb375a49529a9daa7558995545d1d4ddb609d8bccd6306f29d5e4ecacb1c760b39) (br 143 (k 6 12 0x165a5a0699c5d4d51c879933b2aa1d4952fc5221ca9afcfa2fd67bcc748d9fe6997e87c244cd7e5d4bf4a8d35448966cd4b88b8cceaa87a5654d65bc8bbdfdc1113539a90f58ca5cae3b05) (k 8 15 0x1374ec9ac4d0f1378ea0b2b1466995245d4d51c8795f3511757864c5dbe87c1457c253a0af4fd3b174250f44d2735845d0949d5e2be1e9fa74ea1471354ca2a131b277273f8a321c9313b054482762ea3a9a9dce541147352732b4249dc3d2753ccc89a668d867d3bb2a8a51667398ba8e1d495a1ebe994955d555a0828aaecce72a0c5c9d85799495a2a824cd5d89cad0f2669ba764ad5b2554da0c6e0a2baa3ab70543ca993a6a8c3426372b2969d9a7450a3c155595d04a2cfc45cfa516ba2a4bf45c9f36d53bc909c1a8f372a654d4b9ba8b39065b28eaaaa8a6ac9e3ad9))))
(br 188
(br 170
(br 132 (k 3 4 0xa929699cd55d) (br 168 (k 5 12 0x14b4ad5b43c9ca96b4c8d1d58a668fcd55d1159b85a639fe4e51d61535328ea5751a59) (br 156 (k 6 12 0x6db34851d442d3345626a59b61564ecacc736c9993b178299aa92168f8ff8a99a42d62bd0732ae16ad9236cd7454e6735) (k 7 15 0x2268b9fe5160b1517199a262275393824cb751d532b1528ab1cdb0a999a5717057dbe577182a474119258aca8fa9aa388aaea4ae0aa9152ada2b71a0c7454cd52265f99b61998b0ccd62ad95360d3f8fcd4a293749d5d8ea6b69))))
(br 62
(br 84 (k 5 10 0x13a8fcd4752668f9b375156859fe3fd7e3c94666a1e45e9715) (br 154 (br 100 (k 1 1 0xd3) (k 6 15 0x6721f4727c754749109f36e1e95a8e7921e8eab68fa8f691161293e668da19c8327cf2690df34d238990e31d4627d7e4cd5b47f5a4cd474551fb399a51e0a51d1f1489f40cd3392eb29)) (k 5 11 0xd908bd951557672a6915a0a128e9b45062a3499230b0520a3294a8a9b55d9ca3b71)))
(br 50 (br 154 (k 5 11 0x1234cd5349dad23e8a93b6709ca3b412fd0f34e2a49e67131929cab6a8a8f0514f9498edb) (br 94 (k 5 11 0xeac2a5652afab2ca5452cb1d11359cdb52ccdb2b1ac2a3a3368b39) (br 84 (k 5 12 0x1fe89ace3a8f24e99aa5c546d8f23a93ab399aa5d148e99aa2dd4d5) (br 54 (k 5 15 0x19a4e94a45c4d5949d5f54782ce5755454d2e3450f2b49b244c5444c7509) (k 6 11 0x294753348d30aa2b6443e2a636728488aa0b395154d47529c2894a0aa8a9a8ee175a22b395351d1d4c90e6e259))))) (br 206 (k 6 12 0x4e8aa82a2b39515094746dca4528db3523a4768ab28bd2742a2527f98ebd2529d0f2858a81e57a48d94ea4a5aa0794a50ab127442b6c99963133566a505716155d4d60a4d) (br 194 (k 6 15 0x1626c93a855d5652ceba99b3521ea5c54a591ad5252a504eb1cdb9ca2a9ac146686cafc36ac49ab6ccd42983b2b92a290f8a8a96a894aa2a2a7284a1565454d5cfa9647464a748e8d28d3560a4d) (k 7 14 0x4242f682a5a1e66c54ccae2d50b11fca742a2a3a9aa43d9a6d9474ce273514db894d5f4da456ba47c759ac148999a282bd3349d8a889aa55d1b460d625f99a6d89d2c4c989cd50a31cbd36d133a9355c4bdb28bd21f673352336e8a4d5712a5aa5c4a39928fcd60bb5))))))
(br 194
(br 176 (br 132 (k 5 10 0x2fabaaca52ca5555344dd39536531d514a2aaad9) (br 148 (k 7 11 0x4d57517da3a56a6a6a22f8354d679cc8c4d6d237ececfaeac8afad33469f89ad1d3fca967b5935a7881e0d7559cdbaec3c8bad6a7a768da4e9fd7c9d99f3fd1d4fe2e60cdb6472a27edb6469eb597536ebb37) (br 108 (k 6 14 0x3fc40e2e8788bc155526e9dd764652d2b8a89fa077d4563e1b70567e4f3909dc5ca730d5557646b2a1e95a3f5113b9cd154d) (k 7 15 0xa39474ea2b351274d62a58c758d20aa591f1a70b18e69946b123e9fa762e4553543d1f49e9e2569da7e8bc2d4711a25ad293c7c85a0b156f90f42d2322b0561895d46bb3910f52e2a52cdb4eaa482e242cb4b4163ea689d5963a194a541616c9)))) (br 132 (k 4 6 0x1873551458afa45e725468b1f23ad9) (k 6 15 0x1536cb7c63aa6a2d7646939233fe3e8b9535962a45c91e0e17395c442d532c56543c366ba58c8d1711791d45159cae30508fce6a264952a3cd51d)))
(br 200
(br 176 (br 50 (k 5 9 0x24f415a48aacb291416c99305475351699aa3a8a9b3b117a548b2d073309) (k 7 15 0x4d4d94a487a9715424505b264a6b0522aa89158e88eaf4a9948c91534ee5687ca66b9d23a82a6a43c22b0fb4ae264cd4193355948d3572aa0ca51d4250526ed41648baa5698a9692c66a8ea135526a4d4c353d3345cb4e541e7aad6d065214646ad31526e95a1f2954a0a4ad4145d512d663a2e7fc5443d52d6ca5b24cc6c93aadd051d4a61295)) (k 6 12 0x13524f1504ec5535a0b2443d132273345523a095d8eb64a0a3b8911548c6ac75b264dc56906cd059513f8fab71d4aaba5055230c5598127d2ba9cce6b09))
(br 206
(br 176
(br 154 (k 6 15 0xa9c549d12b45e2a998bda06959a715475234cea621e4ee273356d4741487a0b155196793ce4891b660c955197e48d0fb38a3baaa693ca42fca394a0ac9) (br 148 (k 6 14 0xa28eb42545675a6fa2d34743eea9517d5d52a5512a87994850db59eba3e90251d2743eeaa510fba90ba521e4ee562a63ad5175a09675fa56ae91d4ad5d69a1f1517b65) (br 132 (k 3 4 0xa395ccd1d) (br 142 (k 5 11 0xc6ce5a95a61675216895955114149ed245c69a1f039cc545c4bd9c912b1) (k 7 15 0x4ae468ba3693927a0b64c916f282619416f9a70b545339597126f0b5bd475446f95eb797f338ba1e2fa7fb649d266a8941574db54e175529485ab6a3c145754745e0aa5d164613a6db3f0b5bd5b4ce4f390b4e55055968aa8841557a9a06b3a9652d6741546b4c5e72a092b54d518d9172a4a5d4e662d3532f54b4cd2b5164f15)))))
(br 132 (k 4 7 0x17fb9b6a61cd49acccd9) (br 180 (k 3 6 0x2169da2ab2ce51d) (br 168 (k 5 12 0x95a068bdf565cc8d9ae88ba46b19ace51d454c9) (br 184 (k 2 2 0x364c9) (br 196 (k 5 10 0x2a73345cc6882c2d3ab2962254a9575b3392966c8a0c16174547547) (k 7 15 0x24e8ec54c693b45d535953a20a9d6855d2838d594cd85887a468ba5535589332fb2b17b658ace48aa16baa24babb241523266bea569524693a6ea9a835d282a99c92bcc891abea0afb39a2a2a8eb64576728ea6ac90b1ccb5213ad0b1a2cc2ccd2c442d52e0b667217b398aa3a09dbeadea9ce4893266b81)))))))
(br 212
(br 170
(br 132 (k 4 7 0x4d49da46a6a6b3347cd9) (br 160 (k 5 9 0x45cbd576164d55d99a2b39216276661059dac31d49e2aa922a9a9fec9) (k 7 15 0x48c59537822168fa044ed2385a573222f0b2475b4cd1f5492748d1f5e93b5962a48c415b23ac2cbbd6d33aece4163234ed4d59673695c45dd9917791a768ba675d9cd448fae251d6556d1fb49522c3331625f99b1f9ccd447d0b45447cc39ad46d24555254515648d5275b31d)))
(br 74 (br 132 (k 3 3 0x4cd1d25375) (br 108 (k 4 7 0x355955f5754e4aec148ba7315) (br 84 (k 4 6 0x6194b8b9ff154cc8a9ab0b) (br 180 (k 5 9 0x15b49e6ab150452e2ea0b171542c8ace44d5178aa1679) (k 7 15 0x5fd2728caeb2abf94646d45c91355d5154ea448a97d2f49ae958d6b425e548aa8d271cce4a896ee4922295051b5159c9646691548b026549aafaae9b5b5415159c9a42591551a4e49c9ba1f15694d2a6ad52668bdd4a5949e449e6a85b1a8ae646ab2b89))))) (br 218 (k 6 11 0x1ab1360cdb2ea7d4149a885d050f8aa0a848815c48acd4a93e8a92f48acd40a42cd90b1a0a1f154143b6721e9192366aea439335fa0b1f) (br 62 (k 6 15 0x2ea82a2a9c8db5d2739920aa694a6aa048da3aa3ab68f9678a8921625f946deacb832469dd9d059c9ad5d51243d3748d9528d2794993355c452ccd8aaeaa9) (k 5 11 0x44d83a0a1e4769666c544295145529b39aa60d9a6d9152c55189cd4aeae29ac1509)))))
(br 218
(br 170
(br 132 (k 4 7 0x4d42562e9f9533366b33095a0a3ad91531f) (br 142 (k 3 5 0x282a8e2571282d9) (br 154 (k 5 12 0x4ed175953a5589d2fccd60ea739224c9192a8ad287d1c4e6ce66a0b1f23ea3912b1) (k 7 15 0x10b5953393a2f412a299a2e8f8f242c81d6d654cd1747f8242d1f23e95cc90b56d332671747d520eac1c2ca0d6d514cd17aece4332c6afb4145c24e9de64c7a0a2f7147d52028e679949e82beaa51224f9964ad2a8a7315))))
(br 50 (k 6 14 0x23e54ce49ca0a79224c910f8ada4d91694a51d4e4bae0d2a23b1728b3f2f57e475b647626829339ad044551d36882ce489325299a8c9365024d44762b75549f44a51d546eab2a8b09) (br 38 (k 7 13 0x9aa2a4893e8e993132ca9aa2b8336c64c14ae92322a455339aacaa32cab1c19394755d21f8348d9a4d5b645c815c53582ebc35652829894a5624e5456ca162534127293da50543e2b67123326ce439354a51d5890f48d9acfa0b1f) (br 14 (br 62 (k 6 13 0x82ce49127cc9474505698aa465767222b393266a8e8b194a13c12e2267355192366b3e9391d425356d92942551476ea4e53582ebc94a664e9396c91d859414150f2a62b6721e5d64664a0b1f) (br 130 (k 3 6 0x282d91a47966589) (k 6 15 0x47cb19ab1a2c63aaea8a4dd0f8ace49a9398a9e58917545cdb538ea58927292729493a8aaa443e52a29459cb6509))) (br 74 (k 8 15 0xc19b6cf9954cd3545627391159cdc4559a6912131d21255a269f1b28aa6a365b622a6ce0d7e0d3293656236515669174254546d4d45484c773e22b396248aaa48aafad942626476ebc10d94559a589954d5b6474bea3aa6abb1535494cd509c1899a7e6068e87ca55142545476ebaf2161229d43e2a2a33942d89053295890f4e545455b23653947613671a684935879355157591c7c8b91522a391e4d99cb1305) (k 6 11 0x12966424b65094753922a8e9b482a764556557672c4993712529c93952a0a6aa044f8ea8794756d152833317e93c7e72449052fcdb648c960e5335048a3b13334bf43e2a3a88fca51d456eaa9))))))
(br 224
(br 170 (br 132 (k 4 7 0x152a5a268fa74b1095a0a3ad9) (k 7 15 0x9da085166693d062ab2962c0a6b990aec9caecae82504ff8aa3ac0b644cd1756e82c0a3b891414546ac75b220ad95971371112aea165891d49d4d8a91f9ada454c8d505891b6256262a48182c2d3a2a69d13b0bc690bad853a2e61a0440cccbd4d6ca1d49d8f93b48d4118d329a1408b30524666a0b5d15d59d0391a669547db22a7a1535655062b39)) (br 50 (k 6 12 0x34282d151d5357d2fb295d4c6a1621739b2a664158d5d57d6c99f1b3753336752d058aa53411054eaca44a6623a9ace569225058a9654557d6cec4474da949334a66a365020eb15549f46ca5309) (br 14 (k 6 14 0x2bad0aeac6c550b22a4e8d23ace58920ac9115ae902d94249a903290758aaa432a82a7672c68cab1b39ccb12549398a962283154e5b259ccd273953543ccd6525d61295) (br 74 (br 148 (k 5 11 0x30284891a6fa1146baa6afb952bac6afb1519a8aafba507987937a3a7335) (k 6 15 0x42c0dba2a0a694ece58d13342d1f63673996245910b47e3aa94240f33747d35b48227415cd0f4174b352a51d636731510f84afa5062a6548fa4f454158d45672d9216283156cb12b1)) (k 6 13 0x4e5091b49ce648aa3aa6dc41b214a16a59ca12baa9a294cd94a045d5a534abab42791262a4cc8799a3ca0a28c54691d6726493760e53350151d62a1750aa9)))))
(br 170
(br 132 (k 5 11 0xb99873512327691e654d4a9022269d548a0dbd539accca0a9a8eb644aa9a8e9531f) (br 156 (k 8 15 0x41447d157f9546523e8aa148590b91aa28aa3ea7a6647d152c62e0c395aa691c2c81ccd1547f32952a26c866a0ac1c2d1fcca042832b4fd5385882c2d0fad94140d6742e4629a5baa72b40e662762e52cbf1b2cd8f8c92dd615a62aa931a2fe3eb299a4cd62504c93fe2a13f6fa2e539871314e58a8261e0e16bd0958ba4616161a82b2a7491aacb399a91d4e66ad9678fcd448d33c6899a570ba890b43d134cc5448b2bcd363aa6a296f5fd699bc8db35d) (k 7 15 0x4d50b09d2663264f15594b1a0a8a4cd1f2c66a105a29566399341595352c6e39923e42d0f14e85acb274ed3725733a09274ce9a414ff18f418a83a90ac7514d52a55d8eb64274a9ccd1756e825063b89099a468fcd51547589648f21263e9aaaec75b35123e58a16ae89baeb1d8a8d3c7537a88c31618ed1c8ed955b47e6b69)))
(br 50
(br 132 (k 4 5 0x8faa37511f5ed946cad345) (br 62 (k 6 12 0x45d719ca9a5362abaa3a6d139536ca6aaea94a04266b2b5b132fd059c89d4499294cd4c69223aa3a456ea4291336e6aa9) (br 160 (br 179 (k 4 7 0x415234d51d42c8ea6b1531329) (br 197 (k 5 10 0x2eaa69ab29475452068bae2ccc556541464ad335) (k 6 15 0x42d334a42529aa4f1b58ca39b35348d3321eea17794a4699dd53559706595356da966b5894d60baf))) (k 6 14 0x1a127505a2afb393246a90f5d62b2947433254a6b1511a45d354162a25a9d1f49e7244859e6b1f4e49ab3315b49054759220ab2ce5b3b1))))
(br 74
(br 143 (k 5 9 0x9594f37d09b4b4c4cd1b9aa768ec3c8ea1299a72a2c8c11b45475159cd2c9daa305) (br 179 (k 6 14 0x1391334ad1d5158d9c952ccc544cd17baa6a8aca494a0b0b1475bd335467231cb2c4935755b9725511a4594e652b115d5f44fa1f7594a8a4a62a51672d925309) (br 197 (br 130 (k 3 7 0x8bce51b49d3566589) (k 6 15 0x28ab7ab693a6649f4a4ce6a476a251489cd62b3922aa8da589031cff2764687e5527515159cb6445487cd7066d89f4756948c6dc3eea43f3f291b309)) (br 215 (br 130 (k 5 10 0x831d4a8a9a46d27a2a2ad91b28a8d945772591a4792ba6ce6589) (k 7 15 0x49d694ad51163654ff53d3b0f8baa0c694691553d3ba9a4f295148aaa22c9954549bdd53b94c741626dc5d0f48d2710bc1c7499eb72aa5a8a31b838ace45d62a4555207d5349e52cca7254ca34cf5b352529caa28ea664a533baa8b09)) (k 5 11 0x85ade8aa67392668a9658914b8aaa469493d16728ab65090d366a82589b6476eb29)))))
(br 62 (br 84 (k 5 7 0x1b651ca51d1220c53e3a9371d50f12c540a8eb3514e8993a4dd4b28e2a85) (br 154 (k 7 15 0xcab426693b151d4d6b2aa38811a6665a50f335674162a8f9334551f14ce44146920baf47e7399113335059c92447e5687913a391f31c53a3f514549d9c9e447e568793e8e8ea8924648e564fa8e59d756961e9bca4c9) (k 6 12 0x474476ea6aa0a365298a91536d7443d2b8aa12a8a739922a23a7fc5443d053fe2a8e9b55d9cb1264dc4b2ae252885a3b39829aa81))) (k 6 12 0x9ca12851542734152d0f1282ae82a5af49d3c90f66c5494a8acc902b8b5447d5b45551b486695475355a594a72649b6454b14ccc989cd49c8a0b6515ae945545154e73244b1264a6b05))))))))))))))
(br 158
(br 74
(br 143
(br 130 (k 5 9 0x14931c8b854d66a69ad5463a6aa4a7ca493e9ad1c22d3b6cad21865596e9daa4a5356932b) (br 145 (k 6 11 0x61d815bcaaccca2a66d90b7ad733aaac6a3d6435b175654fa2a97691b258d71b4ab3514a451555656c2334e339) (k 6 15 0x932bea3d8d5326aa6cccb1da51b0c73fe2e55a774b25653d4e8489fa16b1a67595c52154539424d9aa849c5cab2dc7b58ca7c2d1bb495322f4753696d3)))
(br 89
(k 7 14 0xd94ccaca12549b3554e4aa9b294a721522a4793eadb611b258d523cae29c904458c2aab2a6f92237d0b95a250723075565292a5391128391a34338e237c6f95959526e24a50952e722c4cd4faac42ca7274b19ca924e6524d569484579bf2b58d12236b14cca784895c5db2d32668aa4e564d92a471aa969364a91526cd2656356dc9e471524d92c433a56a4aa672304a52c5494e48ab653f05)
(br 170
(br 68 (k 6 11 0x12748c91a6b59544578e648aa48aa4ea8da521424d90ab3549d549b248d27456b2b48d94d5d5a892b12f2784a4235) (k 8 15 0x48c4e6476f5050534c699cc69a745499aab3fc811415c56954b12ac9b2d51596aa8260a7227232922358eacd35541348b133612565096c9c41c4d5306b213ba91ac93a2a91923592468ada44192321549234cd51246b4cad156c85fc9c55a2f2b486139119a2fcab08d3aa5641a9b695484cd2742d7e91956a9c48bf1f41f55266983693c8c1274d522a91aa6b229d9515991a16a92c5059c92340d334fc5a54d30646829a72b1416550534e569c92313455b284927414d345c8bc8caccd4d761))
(br 179
(br 53 (k 6 12 0x1639192ea49a655ae2831235c5494191a4b947699d4616473909ac8d4b3c88aa974758e829120a9f) (br 26 (k 6 14 0x85b1c7346cab35481274a0ca42acd3236523c8d2245b2849c44a506489414fae29ca0bc13524b91a58d7134d2ba0939559394ae0a1d4e24152489) (br 35 (br 164 (k 2 3 0xbf34d05) (br 32 (k 5 10 0x5599c33ce44ead282905a091a4b9562dda6832123492e46a0a75) (k 6 15 0x304b15658913aa93644ece5094a415c751fd1542ccf5f861a6763534872750b4192e4e5564a5094e5a6304d95653982d844e6465596969894a2a69a43635c68282f0495a721e9093a9224f95671))) (k 6 13 0x4ad47a0ad2a5afc2523cad2b0d8d063a94b40e5648a732312b6ca12d30d2274a56c8958ea9d54a9305))))
(br 197 (k 6 9 0x48d1b4a53f4d52120a3888248d4b5a505b0ce414ecd55935828971c57e9f139558b1305a60e66aafcab34c791c4fa91) (br 164 (k 5 9 0x6aafcab52c304d93557e55d04d3343691526a9b305) (br 32 (k 4 8 0x58c8d5a505153712d282ce43f9fe6fcac75) (br 224 (k 4 6 0x2526cd1c912a681a43390d9919a763) (k 6 15 0x105354812832905657e4baa4d94a509a08754d74a15f5055260902288d3955d4d546ad23660b6113a6aa53d9)))))))))
(br 56
(br 62 (br 100 (k 3 4 0x2949f23481) (br 82 (k 4 5 0x4246393e790924f9068d09d248f305) (k 6 15 0x4862a252274d284aacbf9a96115445cc79c9b26d055ec24d3cb0335828eab10f2349b22b2794a4948d3215253ad52048d0ab6aa441d51a40922cd05f8f32b17e832466a8a8eac1))) (k 6 13 0xb12944e9636319a58d1c9113e3a9238b3249a88aaea435514a26a46a43231aaab29305958a5304cd48848906d3b195d11521aa855a9592b30a52ad053250252d05326929aa431f))
(br 50
(br 62 (br 68 (k 6 11 0x408ce414a91ecac2fc97415526a982529d4558ea2ad524e99a6aa442fd055488aaad052953a6a99a9f0da4f902c9) (br 164 (k 7 12 0x15248982bf0a74a5524eb24d309d648a76088fa52913659b6513a6092264e1425cab2ce6e42da64dcd36491754d3ba58ab09f54982c9a0a94a0a6e23ea92957e46d3337d9269cd452b54124d9529926a84f92f1b256a3a749ba6695a26b4d8caca2d39548b4a72a93551b05) (br 176 (br 84 (br 138 (k 3 6 0x4cd3f9b9b2bf186ab) (k 6 15 0x123325b9505711a16497e91ae2c4a825592351d3bb49822452b1d4c92e8558c69b550c94e8c927d9e6ca945fc99d5571acb4e37a7f35)) (k 5 8 0xc9244c16d5051ad529aa669928109f3c9926a88166983711a659902205824a481529ab35)) (k 7 15 0x2526ca94690db4e9a659b2481234cd30482aea8aaa42cc9f64a426a99a4d5211b5820ce4193e7956529424d9144c113ec95283494b2146941424538755353a6c8c758e1755247850c94e88d22c9f40d9e6c8c9c2a9448c753253a25d4e30d4767cd42ab414e5595f9571533aa6b5aaa8b3c9f7a8a97158d5551cc9acad29cc155379)))) (k 7 15 0xbf2ac8ba9e52e826fd1c4f8eb8b2442bd7e69a0b630df4f902c9048a826b42552326429ad5422ea3d2d695557e698ac975b4a52a96b46d4d646147a4aa60a64c7c28b234dcd3416564d4420ab41a94c11e8a5334c127429656d325cce2a4814d4ea4ad22156a924535486aa274a53553e26a90a9592b3))
(br 38
(br 62
(br 68
(k 5 12 0x51d05589aa4e993351926c99a24a2a4e9b4c1204589826488a8ac844543fcd57e22a9f0f556a9)
(br 176
(k 6 14 0x20aaca72b123481304c904f906795899aac892409229485ba74d32cd9335574639025048348c912827527e3ab266a1334ea7ec9128a3ac64fd05551e4a0a6e8d0962aa9)
(br 32 (k 4 7 0xd9354cd3248d30464a2aa9) (br 188 (k 6 13 0x29caa9d4a0aaa9bc5552609622d02d1b53558c145591b5056942551649a68a8aa4d4c982a7448c8db266aa0ca426a90a74f23499a6c91ad5) (br 96 (k 0 0 0x0) (br 84 (k 4 7 0x5597e6484a3acd4a0922128eb15) (br 102 (k 0 0 0x0) (br 100 (k 2 3 0x1051d48d) (br 64 (k 0 0 0x0) (k 5 15 0x9ab1284a52b126a9c9a4491846ac85712349116246922d95746d))))))))))
(k 4 6 0xa91b4751a65fb3440b542fcab54a431f))
(br 32
(br 62 (k 7 15 0x5494a58c14d31528a8b1a091a4d6d22c60b47105454a554dc441481a3ae27514a919a68a869cd515b4875468d31fe82294d5234b12a60b2b0ce3a962b4a2a0f2a5234b8ac44eb265b916a982ce42adb6599821be9d20c2526c7f33c07ba48d389535695e5394ec155246825c774e9b267aa4b3528eac9) (k 6 12 0x13714a4692e829562ae3e83162750a94d64682cac409b6c920a504972ad054183c8a24684282cae6e106a52c452aa46d3347a1aa36c142c45d1b4d595b4c973383ca94ea1b255a9592b3))
(br 26
(br 68
(k 8 14 0x48d1f2fd0515e598a9354b13060a0f469514c147d7e1527d3049d355569f17e34ec6910de6f85fa0a9f162609d4a0a44fa4fd35487162ac909ab23416ce4154b48e3f4711529556205a64846d2a57e2c4d3829415a55f52c8b96e55b4c90a8a9a9ab2318305598d32cc6aa6b23416ce34d4b48d058fcac0a71a5824fcd4753e853cd53a074610f24e8fb351152152b24324752c4d53366a564676b3915d58936455e043a96e6a93a66de56942552304d9354cd5e5095a6ba2a4cd234c94564355)
(br 164 (k 6 10 0x252b2b24d30a5b0aa92cd92a51542ae826992752d1b4ccdf34d933515648a82d511f44d2b51d3958d52649ab05) (br 224 (k 7 13 0x187694d352d69153410a952aea90a6ac9192589ab052e29c935485923260b8b082aa4d92c4cd3066e27481416de7f9ab55054a945494a58c1458d754fd09549d5353045a19284cd455454754e923506521e4d91a5ab79) (br 188 (br 106 (k 4 8 0x4853a669e4529849136469) (br 148 (k 5 7 0x2343c8ea9ac8c48e6b6911b9a88ac92c640f4a95a42d6acb41) (k 6 15 0xc90ea25c83106aaa72849d55233a22b41484d23caa45146846aa52211a48aa5b21854a13967a1253aa4d964875325822d0795496ea8a424ad09072a88f228982c99a8c942551aa8aa8a8ea9d))) (br 143 (k 3 5 0x1232fcd332505) (br 170 (k 5 11 0x6499a46946609633720695a168aaac549b25893a60b1cff1b2d5) (k 7 15 0x13545552849aa34a53412356916348cd352b2446c79549626a9930512334dfe55939639058d8d96a94194d9ca59a69ba46294754d74a4d6d24d52b1526adc68228e95a72a920469354b18293541593d30f2828a59c8ab4f88d1e5221a694cd4a5415938b)))))))
(br 62
(br 164
(br 130 (k 6 11 0x81248b36ca948d14a3aa24692664ad1fc3ac6458b1a7d7151c9998659a3e4ecae36a935413e5baa4732ce3647c892ccd93f88f9671b4b91f6f9a6c9) (k 7 15 0x3049d282a3a6eb4aa48da4e94acac914b24ea5d7d6937d5134c34b0592324a217ea91524891269982c9a0cd4544b39b9a6a583791a7f97f2b20c5f9669fa0867a7ea915b2ac6b54a74d3152c11665122592a515448891a0ad2d5))
(br 68
(k 7 13 0x3042fc6752aaa8a8b1274ab1e48d2a9aa2c4a982cac07aaaaa57e2a60a554812a4d54b82fd05ceaa51a750a93c91a2cd2e146a52c4695f9050a08f2459a91b82aa49d355569f097548f26993a2aa2a2a4ea13a94cd5aa9106d114814d60a3a94ac9)
(br 188
(br 106 (k 5 10 0x13e4b91a488510a4454e99a7902f96e9d244cd3c935528e428b646691a69) (br 148 (k 5 9 0x19c8d919922dcc99b8a932682a50a910b27552c9baaca9a9d455) (br 78 (k 6 14 0x1e4c91394ad173c8526c8d264c1455093ce559828aa8ae14294f260a1236d93350be1150617d550c2b487234c15920349166ac95b91620a1c8c2148d6c93aaa44566a2a94a919a721) (br 176 (k 7 15 0x45e0a2a9e429424d91a4c9304912aa272b10e4698299371091a8eb8956793054b5d09f20cf2ac99a6092213e792447264cd44699240e8231eaa554792d2539834119e53b24259a8752c4d9528639febf13967aae2aa9) (br 22 (br 96 (k 3 4 0x20c7532515) (br 100 (k 4 9 0x1ff0b3a99e53aa48d244d9) (k 6 15 0x18e794248a94a5044d92e45c14ea1d506a9030aea750951529552908a71e448429e0a52e755229228a24552134a344ad395d5552943d54b6455a445c4a9695814e55182882aaaa0ab2a9424eab1))) (k 3 5 0xb1234a5304c9))))))
(br 176 (br 84 (k 7 12 0x2475550491a34b8873aaafcdcb16b8a8259a7e1596d8d69d206aac91410f652d4864ef6aa60e549ba463c95d5a559a092755d333051b4fc0564854f72c912cd44b95633c27db635a75921069d27d0b2c4313c8cf2c51aa51414dd555f89f282912955715) (br 154 (k 6 15 0x1a582a6e9197e69b02b133449204c10db27eab4e9a65994a60b24aa84f9b69d34ca530593592463059329) (k 6 13 0x294c91a445cd94e60ab1304589549104eb24ea6aa0a52a0427db248c27f630556562668d960b123488b91a149b2248d240c1672182a541593710959e48152922192a55a55515515609aa3659b5d))) (br 170 (k 5 8 0x6c9029d234acb12849b2b109d82a4648d0555aa482b24c1) (br 143 (k 3 4 0x48d6932505) (br 197 (k 4 6 0x1054e45f95682a7c306829114a3aa0ac9) (k 8 15 0x2acbf57cd348c1d515548d2849aa94d04528aa6aa428d13a549836916348cd3528eac90a545569275523493548d1751cc9ac8a59cc1428d2334d217f92b4e49f638296b258c163656589365aa5065367123485fe2b3058d959624d96a9419489761d5f34d2309745552849aa94d04528aa6aa344855d2048d6aa2b691474ad39549aa4e902349630516348cd3528ea82b273bd32d220c9f3254ab28aa4dcea9a939364c91a4b182941425394853a20b394250256589365aa48cc950653c1))))))))
(k 8 13 0x34d051274d60a21237afc979b9569f156b1a4437869adcbf8b9166f94123505c5d1c9aa2a2ad4a3a91ac90a3d2d695f86693b6969846ad2a91b53591851e92b4aa53508b34c9d356932b828a51d5931f19a3a9aa84846c8cab2fd0550509548c13543d154753366a11a2e95e48aa4c933509ae855336435508aae95233a4218258c158d2ad3e48848646832448d27c574a9a9a9305b1852a6a6aa0c45c6fd054a4693a294b1275aad30c752962549266aaac6095dbcb1254ad227693059587548481073579b23ff0e55a9592b3))))))))
(br 74
(br 176
(br 170 (br 132 (k 4 6 0x9cc7c8fade9d282a6e355109fcce82a8a9ad9) (br 142 (k 6 9 0x1564eac423a1667b54cd2a28aa8e1bf2b45d358fa245910f5892b4d52717f898f8bf2ac9d679632bc9d858a9a2f3740d1f4ae2aa9) (br 154 (k 6 14 0x48d1740c5899a2fc44b3583416d24feb24ad039cc7c0d09e5aac098254a744e8aa16586b1ac816e5e9e4d32a53b59186b1cc8a9334b19cccc8ba3f470828b2b19c91351) (k 7 15 0x45d2b1178f9b22c517a8a66a991f7f9519d85f4bdae986a9a672336c91d661682ce413a53aa482a66b133cd99cd054d2eec0952b48a99b2acd05454fd4b93a7228ea9ab33f40d1799863afd6b34d0528ac0c5e5634d053fe3f15)))) (k 6 11 0x4a45fb3cd942d051359499e85a0a5911d33b35a08a24a54d4751a829f454556a58d96988db660ab318737d094cda634cabbe861cd53951c8d4a51d878a2c76964d60b1f))
(br 182
(k 7 14 0x17594a428ed04d524305109ba9aaa2a0b671695f66e2ae82424d96992b4760ab31a687ad252cd32528ec3c51be83088b454860b1f1b24e4764d39cab2b12b29ba73155450923e8ab64b20d35899b390f3590ab58c24d9388257333661341474aca6e95c544dd3facb3284ad321448a6cccff47d0b5441661667a3ea8c74d91b309276a6ce44cd1f51d5285aa26cc169355)
(br 194
(br 170 (br 164 (k 4 9 0x1529ca129d33d0b13aa3a178d27284d44d9) (br 56 (k 6 12 0x27c8597d664392149d58a2a66ce48fb1a85a8e8a96226ab1454b3590aec8d1f9ca2ad9162c69b309) (k 7 15 0x11d424d9272549b284a749c9b2c4ae2acdf48109dc55454d6b2ccb1218ea2ac67256539c6aa2353395c5b28496490a6a34a7226e8aa0a9ad6539634b24e5b284f044d515acaa221e698b2c6aa290c7e124554d415b391))) (k 5 9 0x23a8d4146c90946cd3af9394ee9647529878d982c7c4a4d96992933cd99ba0ab3))
(br 200
(br 170 (br 164 (k 4 9 0x9accc4d51d4863e45d2123a6ca896499c24d9) (br 108 (k 4 9 0x505512762566dc8d3349e830953515) (br 132 (k 5 10 0x474d5514a9a7e95a2e90a8b3305f956a7ac4892768aa8a431f) (br 168 (k 3 5 0x66b3b5d5a599) (k 6 15 0x454d54d449e2a8e9152ce248a9e48ae6404e8b2c32c517b7aa7339a8db45c59a289fa2f3327f278ad648a899c5535ac8f37122b690831649154b3321))))) (k 6 11 0x82d8d7143d1d15f5f48247575a586193f35475298790f27d35535214760a43d05a7c7c879058f9ac9992b58d1d69929475712449f5586ccac9f4760ab3))
(br 206
(k 8 14 0xcd8a963395c42c5c1454cd5f673215449ca2a4ad23b8aa2d926a9c9334dd355153958d65091aa60962414ab3543389a308ea9d548d231cd522ade9033928e85d64b24d4b1166126cea449cc4c7495a2f05a0a6a6cad247d1710f99ab68ba3f35ac89d19e8fa1658d6458e65699089aa8a95a433347cd984a248ea6a99859a248eca6823650b4752921694aac9aa3ab49f48e9568d9b87fa6b1f4cc9cc2cd94a5a61678faa335365475043eacf292a294c761e33d0b364544b26cd54486569ca665566a94c7c474d53a8c26c94157d0f47535949f57e236b19163fc7357aa48108b2bd5240e8422c8ff25b554a2444b542569ca1f454d5529d2aa959174ae7245d1ba0b660b49)
(br 212
(br 170 (br 108 (k 4 9 0x5754f638e67f9024ece509) (br 132 (k 4 7 0x1aa4e8a42c4936aade4ea6f33) (k 7 15 0x1215453518d6a98341624408e28a88a94ead9e57a58ce44dd3f90a6a455514cc93274cf2c672ccb12692168a9622c55620c754e8ab1564ec2d8e4d5aaa926a8e8ff152b190a7218f4118f39564ff8aaa2591374ae2a8ea6a2bb15c08c72ac9d0b32697a81d664219e85c86d226b69a8a2440e429a8a9304d5999a163469a0a9d544d58589d3059f49))) (k 5 7 0x5a48ea52d323485a6b41216a89b30517e69a1e46a8233d0b3660b67))
(br 164 (br 89 (k 6 10 0x11d23e8590ba0a52ab23e4e9fe8592b949b2d310b548e22c8a9355122a68599ea9204714e8d5a89552aa9ba2e95d1495ce5b305) (k 8 15 0x1824eb3c7f5450913b2920ad942c4eaa23a8fe449212a4a29573356c69a75515385faa4c1678bd2a61649db3551a6a592947535a0a1e828cf42d0f19e85d4493b66aa592824a539698cf3661e3660a49ca8a9c549ab0b33cd9aa90543e9e6b0eac6ace304d5678d58589ca12a742d6733ca5306a218e3a906a93053a41575425b2949f44263a7f89aa67552168dda48ed2d7e2529ac5cb4d3cdf4253369895a373542547474a7ca61e1534b544619bea7d14aaa1e4fa573316395a8f211524fcd60b1f)) (br 68 (k 7 15 0x11f474156a293b8999a4e17f898ed04304b11a44daa6830528eadcd42ce568aa46a8b641ab179ada48ba9a1458ba7e5ea064e8bd40d57331b69fc9e2a2a68bcccb156c99a2f1f9ad644893a608c1588a8cdd3f4aed237d4f08b60a162356266d67325649154c84a28cd355530e6a29aab1999218f941535b309) (br 56 (k 7 13 0x60c5490a8a5ea744e97a53a1660a2b411155e99e3a93a27d633918e1a65784a2ace5622f4beb35a5635c11ff598a82aac4d5637323c96413ab122acd9cae22c682690ea4e899afd63090b1635c111b5d9ca12d9) (br 168 (k 2 2 0x514c1) (k 6 15 0xdc92713f45d03a28ae54d9a5ecceb315115acc8442d8e7f863aa5373fe2a3831566ce48285fa6e6991b214d6b234b1231cff9cac493a569198d65465553c19c92b48ee2d912b38341535b309)))))))))))
(br 143
(k 6 14 0x27e43c74ff4845150995a7e94a6a8d93fa5a66bf242a5b4c45d339090a3a94a948bf9ab2451d554d51d66a970f0b1a2e4ed53aaa1f3322e99cae8a2c6a7ccd4790899a1e8daa4cd3266b05)
(br 89
(k 6 10 0x4d495ac68d9930522f2128a6a8c982a430b192cf07d274cd2960a649a684b645589ab04a3649a729)
(br 170
(k 6 14 0x26e81c747fc84669929aa128785ae2f373034754cab1550590a4f330ab5491a23a7d5158232483234a943d054e9aacf17a4ea8a2ad21549aa3560b0b0669aabf43cc98ea6643d134ce0ad9)
(br 179
(k 7 12 0x34d0f2428ea6b415a4c941443e52829b28590b33cd919269a1f29359946faba30a12266bf3249ac14d32670f424cbb52421aab2d050f5f6536d11d4d5924d5216992987a0a3523a21e51b3e6a42e423253543e527d)
(br 62 (br 215 (k 5 12 0x13342d292c77517e55a948294ad926a913549d3346f9a634d6e4d4755394a5fb2433d334a66ac1) (br 224 (k 5 9 0x34cd515682a948d2449a94e5297ec93342171b22c9d828908eb05baaa4c1) (br 233 (k 5 9 0x9d8292e69adc4d4915d5095494aab12129eca3aa0a34c3f922a79a94ac908eaacd33266ac1) (br 96 (k 3 5 0x7547433e8264ad335) (k 6 15 0xab1355f92e55ad24688da2e33a3acf42e0a41563baaa446c8d9fe99afe0a4148d52b64156cf4a66a913542455687a0a69a746cb34486ca3aa0a34e6a0fe4892f351d54e5297ec9))))) (br 26 (k 5 8 0x4145e9bd5d192b1a1f331931737d091a65161e64a0a59) (br 44 (k 6 15 0x144669ab05324294bd5f5733057e4751aa0a96699094d54587992294c98299494a0a84a4217a649a64d6be87afcdb52c84b352114a64c14cb9d) (k 5 11 0x64c152121e26ebf2acc934d0f9488d354c937cc1679b25461665)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, true), (114, false), (99, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, true), (92, false), (86, false), (101, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2.main
