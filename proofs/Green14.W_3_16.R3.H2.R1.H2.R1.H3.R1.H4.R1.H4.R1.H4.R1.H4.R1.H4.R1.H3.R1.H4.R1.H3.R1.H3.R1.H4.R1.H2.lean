import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H4.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2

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
    ClosedState 113 238 (0x90004000000000000000000000000, 0x4120704100000000000000000000000000) ∧
    ClosedState 113 238 (0x50004000000000000000000000000, 0x4120784100000000000000000000000000) ∧
    ClosedState 113 238 (0x1000010004000000000000000000000000, 0x41207e4100000000000000000000000000) ∧
    ClosedState 113 238 (0x10004000000000000000000000000, 0x1051207e4100000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 114
(br 97 (k 7 15 0x9d8f9365fb7c4653aad46c2d5538fa4298a2e9784c94e850af59a6e5f94f4b4e447d3adf9997d15a2ea9abe96f4554d37918a5c7c5d9573750cbf8dc4448d3a9b956b089b47cbf8dc5450d3653c3c1ecbf8daa22acbf29cb3888ab46d3729c48e329ca74b5568beaccad2d488c6c8154c4b966b94ddbf13) (k 8 19 0x286b731cbf14e5f99e63c4c8d95f2b08b5b99ea095f232225798e8d9830b0834e6562732b399152230ba987fcae964551d3fd0b9da665f8449827d1729922cb525e361ec8aa32a693b54672c1135a6a728cab46092e1ec47a5d161ecc125d324e6665ac6c1f6664b8974c8974594e5ac4626ab06fad7452628fa86a5a4e9c9822754b6f8ff56cce228e893a72275bf3350e329584e9ff235862a25ca39fe91a9aa1a72c124693a7311156a99354e53a7fab4475114e911a99354b51526b117f972df8991d4e460c65434b45164e91a731127296ab616b31824ddbe13260cde46b08bf1b55731e36274ad31c95c6e2ea48c15851f17e8fc6dfe236bf16b372cd4353ca78885b514a1c44ad12e4f8dac146e16bb))
(br 111
(br 89
(br 137 (br 138 (k 6 9 0x2063a48abac727a639fe94c8412659246722053e22c9f41d4c4bea653d574bd1d63a664e54d94a4f2b) (k 8 16 0xad05f99c651d111a497231e521752b6b62b65e9d998f351157a8a7a8f87b07d8cd549a9fe63cacad26a40c7666c1095a5f3394a0a8ead43c96a46533297494ac1cadaa6a3b3523a99aae5364e8fe648f899d9ca5cd52bd3f0c8289d5356d4774fb56388cb1d4908b4e86d5c58e5caa335b784d55d524daab92f4ee669d06720d3a52b1c63b05aa5353d2d2a0cd493a76a5c16a62749ed4cbd29a9e97b2b4d6533915a1ab3515a41a566d2aab1a3a95ccca5a5620d5d3a1a48122456a566d459394ac20672baa758e1635b4f51f0b9ada7a6d2b69ed5c525025c9ff3313ac7608a98c7ae96931e6b390a7ada7a99cac9ac74f21829f1027fab491c7499953adcad6b2d1725452911a5eaba9ece4639225ad570e3fc8b31c91b8849a56c73fc24ea663cf4224ea3c9235147d824ce3321)) (k 8 19 0xcb4bcbf48490cac5fab297a7a5f4759993d9fa564f56d90c8c9d91195865a52592429f9bcb15844ecb2b09634f12f2c6a75b31a58cae471525e5fa468ac749097e91890cccc32a7232424bd214189dd4d4553cae2b1f11f243234ae2b191769198658e669584959c5f0cb44ab33b27a5dc8c9e9632b8ac5d43162a2a5a2ba5ea5b2b48e422ed2f2c491121489772317648906adcce2a13d2d6572132e22ff13348d7ea587fa8b2b48d33909620f34b25699a9721252b1658994a4795d45167294933211224fac5595391d040b06566587b4ae6691c84b15cc1c8fa5a7fa72938aaac75b5cd430ad369029aa431f18ea99ab273fd0799896a3b334849aaa690c9d073fd9623d3941d8705))
(br 97
(k 8 16 0x22a87a5b530dabd8fe87c6c4e90a8aca487a328aa5b4513223d4546d295897657911264b72fc4cad48da3283a5aaf40c844e8f28aa422bcb921eb516aad4088795ab522883ab4b922c9e1e458c54b52c841d5a5ca04c612d5796b2b43c5aab4bb368b52ecbf284b12b4ef17087912baa762623a9d83889a3287ce5694b913a8a8a5796220c25759464ba249534fe72b0a74bb19689a7e972bcb18a8af2e4bb9095abd)
(br 101 (br 94 (k 7 11 0x545454c494a4e4d63698a3a8c92f5161f392722a9222e48924445976795c52f5296253c8421c794e889a751e1e443a7521245762c29d4b89ca56aeaa7132733d233214f83c90d775854e0929129d6315) (br 99 (k 7 17 0x4fc7b2048f21e972429f11b49e0a7f933596268baa230a222671324d3a21e95a5e7990939445212252212189a37398aa9406b89a867f8c641a1c7b4e88a92d5747d2cce5691247fa2e879e54911eb952b0444a2a4f89f429225c9154e89d4e511245154854abb1164788ac3d261f53e23522b1) (k 8 18 0xa510648a6c9323a48a9c8ea3693a3288a1e2b51b4a62623c91083246364091ea52ec5da9e428b0a52e66a3048b4d491a48b92c64223c8b1885322c762ecad2e48a2949d2b4bb2e49e2b4a5176b92c8b1274ad2e4c6274a52e4ad368910489448d49936ad2e50317088a2b3308c8b98c8350d0e0971c48f4ecd44e9fead12d9aa9c9a9164e91248a95150a52e66a8ad744b66b5313a305514e66a48d245457252a5a48c5e260fec122c8524562274465824ecd60a1331324d330937faecb10ff2c912a50fe4b51d4f46f4d5822a8bb30ae6429f))) (br 137 (br 94 (k 0 0 0x0) (k 8 19 0x568f65894ac1214912749b14e245361ec47c6c4296a9b4f9061369f36c845b94a968a6aa283a2ab5214914f93b2b06b569424f97e27cbf4dc5c509622949f284b18d91b47847a949f2c4b61d51d5f8852249719e4b8c3394849d0594ac7543d213c8124679ca1e79444da8a8674ea9487a2a2f92eb50932e866b713952a3abf4d89d16a9f2844561e4fac42062aa692e1e5394849d5c890c54975aa6cd62244852b3c8fe36a945297f1513e48a2acf2ca1e5369339939484970ba958d6b7304bf41b1c2dc52a9e562dca72fe422249d244248b2448969d444c3cf2a5284bf63a2e29c2994e9f2fc2254a4f9622c5422c4a13591f1ac765fb1c4fc5d268b)) (br 145 (k 5 12 0x29cb724c992948aa3a8ccac9ba3e95c5d3543d433fc2568fd662a90a2ea5a1ebd) (br 73 (k 6 13 0x2fd4326aa9a4e45e3ea797e23705a1a427722c9f08a9de2e1228a912bb2b69ba42a4ad4b72958e1072260a912c4854fa6ca7) (k 7 19 0x90a048a8b94dd5b5a92242a7c2fd063197f51d0f45cbfa1b1c95a86274ad286669d89d26cc62988350c13a87234b7418a639ac6a59639da869b12b2fce614e66a1a944694aa163850d0e4f52150cd72b1438290e9b256a74f9211063590e9094f1514eff5eaec098a6c7723ca62f56b8fd4d078d8bb9591f4ad272fc9597e83c6ce643c4853647890aee3e5fc6d068b)))))))
(br 99
(br 141
(br 139 (k 6 10 0xbf20c4ba22879378aa6c4da3a56ec6879165dc2c4153e8793f5c9825e90f4cd4352962cb22a8e976e3) (br 90 (k 7 12 0x3d91f4949afd3747c4863e958d61269f5faec4cd4324c979dd37958be17e3eab0a4a43113fe862dea620a1a47a42a227f9ed31455269b1823396e4288e29827cd6c12bb150d65ba5d2617c35a4c8f4595d12b42aba47c54974dc4c2fd2f8e93923e0a4749f8a976a1a62e3) (br 153 (br 48 (k 5 14 0x9f43d3f4bc7725e8b21d4a5c962cb13f4e97247c774b9212754abb2bc5e9625794a60a2ae3) (br 62 (k 5 14 0x931ec9f42912ab2ecbd2349111f559c69722a609c69d1123c98271a94b1) (k 8 19 0x11311c5f1dc27d56bf2271f08528556831ed0b0875297a4bd5658b2c7f896bb14ae30ab5fa3e24c7f4bcbf47e261630f1fd3f4bd968595919dc68b1428a91511250a1497559132fcd63da162fd7621c9f2acb1659c647cbf28e879068fa56ab2ec87a5e5e962cb42ce345834428a5456263d8bf5da1625cab2c5967182f97eab2eccb38d0b4586c455563da1620cbf5d93111d9671817c895297a58b2c832fc9fcad1f2bc7b38d162909719c85558f6859764fd2f659c612f8995e5faacbb32ce342d163710f529725889cb0515558a15da167191537))) (br 48 (k 5 11 0x42c5b90a5fc4ce30cb4acb92fea622cbb41a8632c4b8f26097a5897e8b20e2646505455c75d) (br 174 (k 8 19 0x26c7723cbf28e82a168aa7acb22a93ac73722a87a0c454c1418be65d4c7f9274302d8f28f2fd262190624c434d9654f51565c4c20d3e455566097a3473719d626338c43cbf4185fa0e2a4990f16e5097a9b2fc5faac9389893c65494c5c685a2c49886319063d84320d5618d435da16718932fc20cbf559271338d0b4586c8c95b82a1e1837f43e8e85a2a718bfa5e5fc4c239aa65c3c60c550b38c7b458a426d3727cbf498cb26cc643d0625d15306267189318c9797f1342ce3458dc9b88aa2d06245153062630686719146589f2148f2fd2f8988f87889d1d1d8a890c65494c5c68585f9069f25ce32f44297a40a428aaac38cf28aa94c122a33ac4fa53) (k 5 9 0x1152ad0b60d6307b5fa5635a4c23d6e5097a5f88f94c4717c608bebf558bf49c4c89ab6a4a62e3))))))
(br 138 (br 136 (k 5 9 0x5992b4bd2765a2c95c5cb523a59d3d4bcda4e64240ccc32cbf9996b0b) (k 8 19 0x136459071338c9792b598971a4b111234a324ad939c84797aaca6a4e2626695d6531584a6c65398588371b04bb2b22ccb105f44ab294a72879f44f616a592f898dc304c24505f43cfa53a084b52989a7e9ba5e95a4e879f69e24c972ec89a944baccde1633f27ca78fe51edf134bc9cc3d27999194a42249152926304894f8915883d5ec4c529364f9825d91958c3d1614f5da57594bd6105d2151260ac3791a449ca62e294c14bdc6cb21e2a74f0da466e25ed04b5c848cab35d1196586525d1641959465394d98427d966f898a7a8e226bb1354c48acc89aba59a6c89aae764bd594e4659674f166611128cd746f9584dc4c9cac2935a88324d7623aa09064fc4cbb49dc6b7)) (br 135 (k 8 19 0x4cd4a4f94c8319c2996a41adc8f0b560d0c225195fc8cd0c8f5294258b54909136084b8cea4a56c12766618235906aec4c4d4814ad5d89ccd0a20c298ce418972250b134589ca93135a860c4cb54ce5e08b6094c89a3e3bad56e88aac0fa4bd165ac4d6e88a6c39906534c1898a5304bd2e4832dc39926972568292d89a7cde0ee3996e2153e6f2992130489a97474e4a3e349ce0c60de450e4282a5e89a976f20b5b3e87352c2c52624c9b39cac4bd4d529215e96260c4d1624ca8ab7438b8298591e51922516398ee13a60a9b1349a94bd1728297a9f25aa2982b1182428c14b4fa22aae66cb0c195a3e5593622f2d3045c93a60c159688c2c20daa2765468695c844ec15962568f90721197055baece3) (br 150 (k 7 16 0x55d822df69615964a5aa13d9c9128b1f54925eb529e9ed049a96b2993c4c89a565dc7d1922644d9695977170d54be42ff097274a53e9564e56155d1655d6a16739224b9b5a2e44d295ad176592b44d174a5ab0b) (br 153 (k 7 15 0xff45c23a9e99ea1a22ab6091125c8d33d0a2745999eab6a88519ed550d271311f88a0aaba328ba869caece3037acce389a5e95b2c44d3a42afaa6a3a166abc15173fc485354ad5659c4c89c2ce3608b338e5e156599271312655cddaa1374f94da7a5f1320a97c651d25f17514a5a4297c442fc2d9727) (k 8 19 0x1434bcd51fe23b4f45e2271d4422ecb829fe29288a328b45c8c9f6262328ea228b4eccb5594145cb92925cc75314461671b0498a2625689d24b94a6224156e979c6b50ff97aae47d762570547596a188fa2d432d6228b893294b32768b89d16aababb04ae9166254a175755988b45d82cb13a588914654a1e5492751d2933d45d1f6099ed51354f52945a2e5ac4626196b19831741427d971371c8488a1618293c5cb771d144465622f116588eb04cb4461645d0571cfc29f474d54123e5b91e65acc6595653c8f47d665ba965f25ccf38caea968e99e8fa7a71b0447d3d38d82b5898296269fa5697a2cb588a0a2b6958b723d26116c12dd412d5571308b4a4a6d0626cb50cbb4ed1f156a097665a869dc651d20a8e88b6a9970b29aa7a3b1138e4f39))))))
(br 96 (br 135 (k 8 17 0x5599620eab2dd16538c3131332de268296230c6cbb1622ae26419265d8ab46cd50fa56a5a592744e65a1e8fa455114edc465a273525f494585b4cb82a5e2accb89a2cda0cb9ca3622d77052c52f3b8834144452f4148955a2ccb42d032b256a1a3e27d969a82660a9f52d773f11b55976658b53191348ccb46e3a14e3196a9db68ab32d1d2e8b2a2b1d3e92b46c4ba2c45aeca896a639684ea5a8b1f4b5368bb2366591b55a2cee2747d4b48ac743e96b1b48c4e8fa8ea5acb40c84539062944e8dab92b49f2c5964152152c5c95e569b45390e9f5dc5ce3) (br 141 (k 8 19 0x7d95a3a41aac4c8facb11d20c41a0e898ad47cad56414715fcbf9338fcad7614a8f65895c4e929fa168b047d3395aac95aeccb45cd423f1345507559768589ca33356b48cc84b4a929c8d25ca33950594666a224b946643b112e466722fd76299989aaacbb42ccc9024f49d9accc4ae675326a9ca634917665cfc9ec86f22a7335252142ccb12d47666bb2d6a695a8ade48a2accb42c5faec4d626a4a569fa0e8aa168b08932d168597645ae83fe560a7338f97ebb44c831132c53f99b2cc2156331d48b21cb135cb72ec4e89a5d97f214fd321325c8b990aad494fc318e70b5aa7c17e834fc9723caf2b7074589f2751d25c82ab4b9658bf2bc32e0a9097e9f5dc5c8f8bf25cb789a865347d8ca2ee3) (br 147 (k 7 18 0x4cd4514d275134f5664f49d8ba577913344d6695c64535765363a95b8c89a328b9fe8a9134dd4324d397185dacc7727ce32267185d216ba8b17671c5c2e549599c66f2925c9c6b54e917264b5168b32d48b38c4e4e35251638cde5aa747a08b829fe899c65d2685cad465a6e2d626719ff5d368a3a3f1345d11454e33e92b2ed2332d17454e38e8459aa9c935b7a6e71c4d1d4567b21) (br 150 (k 6 12 0x42d1f14daca329cacc102b8d5eb2a89138ca6ea6a732b26e40c5c8f9968ea328ba4609f39917332ae7fa5e2721) (k 8 17 0xcb162448fa8e89d47502c294d4f489a751db8959545614652f4c51daeacc5646923231ae844d16ab195454dcb254ca9a3d1d4dc8a4ccee296aba4689a168b4fc2ea3aaf409132c53f2b0af47a6e0c53a4cd0b48d0317097a587faacb52ce669f89927a26a9435a757657b8c22b234150747d1622b333d8a3a2b2345d1fa5a869d9494cc2e4a783a2aaf3fe564551913e27545458b95152f071226ba3b173fd964149708f33ccfa3e67cccaf95c1c59bfc959fecb5584ec142ae65a746d4760a88c5c82cac22f5514623231aa4fadaab87d88bfd763323da7c9332c2ad1e5f8be8f85fa3f6f356668b09f5590665a2e12b5596e53d2ccb459fc22c9f558ab2751e27d727fa5e2647c6597717464ff272ab8cb99c4dc721))))) (br 93 (k 8 18 0x2cd2127c52b8c5e86f8b9c64a4bd1bce345d37bf86f38d17958b34f4bd8589097e4e3f8e342d3e21c53af52127ce37fb2c4f4bf5993d958a2a528b27e422762f110bd9e9c64f84f9c7574e5111c69924642b71225a87f13caf47e2a47e0a26d370ee7f14a1ed16bf17eaf8b92b2fc5aa0a96c7d3d465234c5173fe424d48f91f99886a18e6870994e89945d2225d6b050998aa0a88a2e4fe92244a12166abf16b5e5459f92e52a328ba622671f26cbf32dff214f841a3e1fc9f6596f15484ff5e92113a5aa43052b28297e2f643190659e6b2a597f1571c6c1aa8dd2c35856a950f2b4586aa7e98ce4b525a5ac5e0a48c6aa2247d2b8d8936594746e468b908b732c88a366592632d5147e87211aa90a0a874f87f9ab212431b1129ca3248adcad1aa90a2a875e9c70f) (k 8 17 0x54c41ea6398f70b24d3b4cc4e5115592611b264f243a5e4d18667a177f23691afe7129cbfa9e97c4d172b24e61a4625c45a649f2dd2789c842bc5f1353761a4641d5785c5c93a262665f56d1325d274c8a726633abc9744e0e56c9919e22b311b8e857c6e562dc851e9392c8af4fb8c46c24e5683a2d8611f2b256a1b0d33559058588db0cd542e2e28683a3656b0c9b42d7a4f84b5323c972c32268d92d2a9aeab1498da4641d1b898508b2348f2649b51511b9c9330733e568b0889ff2b559218d92685a7e9f0d726d868594f175a9c70f))))))
  · exact (br 140
(br 139
(br 99
(k 6 14 0x50d110bf95ce48f91f4b5114d91a23ab75097a4b4a15a82f99e9b10a44a3d462673f4c54edb2568884ccfd234c4a3304cf4d917132623da7e2fd8f2aaa2c451f91aec51a5ead99e28cdb4f5830b)
(br 92
(k 7 11 0x26c89a5691a8c4ba6227d8240e46bb29c48dbe9798251abc306564b4992f536265764c54edb0c148db613e9b29e06b71254bc3fb7ca32dd2e2889fb7c9928d1244d434e52f1922892eb79891347e46c3)
(br 78
(k 7 14 0x28e06cf10367a3e9f20695a164aabc07b25eb64a897b2a3a9b81adc12e852f6b6a785233c9a2d52a50d4f21456abcd941856d6c56a6d4b09b5b95e95296838fb0c4464622241c0d4b23f2325f2badaec52d86579034fd4b5da568583c99298b0caf42cbe2b52ea71764c9354e5595953188911c5939b793f52c9b25c9f0c39192f7d6642ed878b6f8444df418d250ab4b554d9f13)
(br 71
(k 8 18 0xdb23e93aef2321691a8c6fc0c5953924757206b5485764ac91518c1538a367c4c21c5d97b636d93636d4610692aec88a8e462bcbb33e1649c48eb69b15f1f53c9ca9e07451b685a468189caaebb27ca733e2609761db74312520d7644547232b64e6870b136a7a3e91c0e8bb505790693aee4647ca781a1624a9b6d891982bb28ca733e27a71036f96ea19755952d888a1b6c5968b0348d0b4190350d4b48d0b2f851976a1d14a2c8e4a40ca342cdb53891aeca329ccf89e642ec536d8adadcaf33cdb2ec83256061365bb6e4627e60aec9733e278b157106a35d93e5794e6796e6da1e13f47e86db0835d9472317667c2cad99e91c0e8b7d146a18a72225ed8ca32ba5ed0db629caf2eccf858b7096d6d6e4fa6ca309a53906bb2bc8fb7ccf81d8429c4393ea5c4d76679034ad6f53)
(br 81 (k 0 0 0x0) (br 169 (k 5 12 0x15ba1a3e53976a5b0c5f9768fc8d2b2225f98267c4c538c18fa262bc0d0b) (br 137 (k 0 0 0x0) (br 183 (k 5 7 0x56cb1ae6db42c4fcc18fa9e3054f030bb8fa5723) (br 43 (k 5 7 0x30cbb19e20d769b0cf36d374f1866dc7c4d99e57cac61a56bf) (br 64 (br 190 (k 6 10 0x4fe8667b0c4484fd867e60ccd2b1554fc7961c8c13e57d6d36a78ad8f94f03182a7a5653c2c8f97e48d0625d4ebb) (k 8 18 0x15b5d6749ca6b2d474bd0a7248baceaea29e722dd239292b29cbf56887889834527a3054e4da3e9597fd124a24f4b53d3f4d65ace9398e97a36c20db7834cd23246c315b4d8ee4a90653c0ca1a9e95c2e8bc313340e5a2fd2b1763a5e8236b61dd064a945bfae69b29c96c7cbf1772b1ded450eb629c6b819034ce9623ec3918a785a5623e95adc972624ba9db627e4ba6260a47455d87c2974536c9ba18a719ec3998a79588fb0e468591f29e062fca2b046d224974fd235de9c305112b50623a56a0f2216b2ed5a2caad306bb45189a2a22bd2232dad8bf50d23928a1a233125cc153e64aeb025d8f29e86097ab0d553f5ac5b9e4bb4dae6b38bb56d0b40e9e13619916b5adcc348c4db6cbb8f8db2ee5615a91b0d7f8b)) (k 6 10 0x1be37e224c9835b2221b2ad4f68683106ad83f4f16e5784d20d4b6189b6d9771f4ac56a621ecc3264af889315b982a7)))))))))))
(br 151
(br 131 (k 6 13 0x494b94de46b335c2f58f44646ab18b2869eddd63639af0b11d23b730a691ead9d63ca1d954225d532b4ab156530be1ba9ea348cb35e96f31c92a7b3754c5e8db616c8a7264b553d25888b348e3edb) (br 135 (k 6 15 0x35d5b01b4c15b98f6333ca354d572b4cd4319e33cab6bc2c9b946a9a665ad4154eb616e41d8ca354e56db0992b4a36ba864cd4ec3) (br 133 (k 8 18 0x4dc41caca719e63b4e31cabb02bdaee6eaf11533cc16f6e620c8ba1a6691b5c2d4852b4a39b9374e937558a337d724dc8356cb38db0c5d91b4dce629d1b4dcbe20d0e20dae2cb372e51b6199d4b4c2cdd6f2e6ad9671bacecc50ca1b5ede5cd7f4f55b8dea44b54955d5d595699b957445654e6c2596de8d9475853746eb39f1254457a5691bae99a2b48dd76b39508335d6b1d4cd618a15a9494f561929be28699b5d3f23d5b29299a7e88a86b32af3727f2bace2c35cb350d2b1d4cd496c223cd74af1611f434aca1b5ede35d5b8dddc4fe562e5256b84b9836153d8c59899c951557565b093d5c94917abbcf55d45636575654f66f4f) (k 8 16 0x9d4dc4785eacca735d56b78399874b58d399b98e26b634fd27a1853dad872734f186bda9b6c5593a56d3fa993f63ccc9c8abcdcc7a48dfaaaea4de4b2319d636ca634cdbab0a5656153d7f35d379692b1b1ae9ba3e25a5097ad72555b1433717a4aacc4d5871f8d8a9a6ec3a186f20d8350cc72e5534dc54eae5796354d7aab48c55c6c579ad508da3eb1a4693723ca75ea8c5e8c957a3eb39589ba3492eb5350b3518b931d4e28d56bd25a9e9aebbb1698c7db715))))
(br 145
(br 138 (k 7 18 0x264df0c149539b9abc2ad375bcc792a3618f7d4f672494b94dc9c9bf1349f3a2ad132cca113adf46f1ebd0c3a197e6b8994965654d6f2dea997f4aefa8306dbe97ab9286a5a8325aca6e27292ab25ae82ada8f7d46ca0ad3374d4cd1259ca6aa3e748de36c624a608a19cab2a18c1a3df4273255f9666fdbc60d4c6fa433789d5c4ddbe609378d9776753d9cc0c6f986a98a9b0c8f36eef1f) (br 137 (k 8 16 0x2869926e5fb7c17f57aead64e499619376f90737f1e4e4df41ee628cc117f0737e3a9aa145697650d325a8b94ddbea111617e599af5d8388b568ad6184ece4a1146852b5bebd08b5f8de6b96a61b64264c337e72a38df2d67ea594b988beaa6c32d498b7cc7aa93f4c6eb110fa55d3f58cb35fab255d110d95593950eae88afcdf2cccfb78b8a929ec748897a8d2de67c2d8e524d92846d2f45bee31d4f57325) (br 136 (k 8 16 0x1715ada5abaa6a3cdcbe95757d47dab2a952968356c1473754c9d619325a86dcddbf4930ac6cc467867accbb2dc66a849ba8ca4a75be4dc952d75950d322aca358c5196e4d2ec4aa6f3f26e2692a45dad8663475284b72b51d5a95b57d7b54d3f524a4a7ebf127a4aa69fd66674529237cc3244a12659a4dd5b0c36557f490ab28c99469742de8d6f959999b6fa2d6619449ba0f595bd3b7519e08b56ad65196f452face97b53618a2a9263e359d5a84e97b455bdbf552c6adb3231cbed0c7da485fd7e9fa93451f6eabcae2143a497b45aa85beface99a5ed16b325) (br 129 (k 7 14 0x11f13f47d36b1cac5148f2e6b64fcb9296b194babd146ddbe3e2e5494fc5bac77f55e5620dae235579bb7c6b99e6fb046f95b22c5191edb26cbe54c8f5149a5593d0ba4cd152a4cd3d5ca6f071455266ea58aed166223d6f37ccf2f67a35cb341d379ac6c2dd86254b94c8df16e56b0d331d95d2b5795d42f355bba4f7d172ccaa7a14f45c956a9c74adcd4fb39) (br 133 (br 172 (k 6 9 0x245692ea52d2237cc2909834906fd7525a4a14a2a0e90a96af13fbfa920aea0d766e5c89ba935dba8428b3579435d342ad3364b57) (k 8 18 0x2a755272a4a9699b5a9fae35d2faa9a373d0a096b0728cdf2670a14c6ba92df30d852885d9426fd5cd92f4304b5639762ec836fabd77b7949284d916f92a7e6f9877d312c8942b497bada1d14aea7a33cdf4fc37eb69bdbc5befa9f93fbbaa743a2ecc4ad3faa9394cdad52d3f5c6ba5267ba92e299a364e5494cdad4feba54d1b9e8bcb0aaf67457d53beb72d6dcc56e7256a6e92af4d9524186af284bd366fa6275b43a2e7c41cdfaaaea4cd1b92892a869cb5aceabaaf15ead3642bb43afb1e9b8c14de7f490799c95a92af457b368b951be9296baea3699a7e0a2b7a86af27ed92f49ba7f49a2e2c2925eaae8f37caf6b92537e5636e0f6326e599490a1ab97a57a928f1ecb8a96a0a9285929255bc85285322bd821465595ec72ccdb15ecf8392b35dbf1d)) (k 7 17 0xcf2dcd91be2b6aa90a47d748d99f6f1379319ed59af3937eae2bc37b1cd76c867d6d8b19f1bb9a8c5f8c735ee617eaf31c63ddc8715992b5eae1459c90a4bc945bae5375eaac2e68d3248757847957255e9b21bf25364765c92ab311a48a828e94137d7a24aaf9bebdc786f1fdb2db2726f88f31c9d2e5671f))))))
(br 133
(br 93 (k 7 12 0x13f1b1328eaaa96c446f92d8da228914640d324b62256a4a12c7b21cdb17cafc9acc9ba5a958c951c9e99a96a667254d3956861a9f39515554b6222266f29d5f52dbf3f242214a127295ab3032f52d518aeb2a8513ebd302accb4af928c756492a3c9f58d4f8d8b90bd9ca751b6fc5418c83ab8da908a9a34972ad5e1566f5ac95b1a4699a8ea64a78189f9bf1d49622c1) (br 89 (k 7 11 0x2d4cd2be2791ea79dc328e68d91f1116a4b9924fb644b94ebd2d6648c92d622272db3245ac465a05c5f20cee46e0622d5ecf0b9a8eaf4b4694451a2ae77364f255b1c46d062748b5588d9dc2f99e9f9932d40cb38be9288367a7ea7c4532c3) (br 97 (k 7 14 0x27c7753cdf2bc13c6f43d3656e9e6b94e2ae262be6e970a34ba228d89b35d136fda44b5338895a0e64e956a3444ad9c897225136fcfc44d5640ccd1cc91569be57946cf081df4452f5724e8e655851aacaecdc96ae64a8d92d46d034c8b92bc9d46dbf15) (br 109 (k 7 13 0x1323d91295d6c40d2e51b3ca7a6e95cfc92c1c4193e20d2e12ed940d46c11ae8393741d3e45946182839953663ad441e3a8a8da4567a96ae446d374ac42a3d4625d3663af46f890ce4df1467e494df8a9434dc47a8e0e23d3754c8328d2ea7) (br 111 (k 7 14 0x1394b457ccd2b29c25acf35d5a20499a567312e508d246a748f5796a5c8b94549d17c9753a6c29cb546d367b28e53a5611eaf26c4ba7ccf0c64fa9e8605d408e65c91eaf2b4a74189755d1528a53cb48dcf51d14f2b33e0617256a7c9b29e268b256264a392e8720e9f19250af57210644ae492256a3ae4ae15a6f27eb3a063ba5c83478b5d0d470dec3cad1d4fc1f6733d4cd3aa3) (k 8 15 0x10723cc23e93253a3457a84b510f1bcaf60a2206b26d029f088cfe26999bcaf83a36ab16a3c883a573354d567b0acd2d4146d434ce0e28689c950746e2a8b22647a7e11ebd264ab2e89641cc137889c94a7d089fa1473456b229d2588a8c274c125d5a1bd332b473286835cd5e145476671111b99cb44ea8460a22af5592d285110c7378e6af5184cd07434ae06083a78e6ab2bc9b45b3c4cd8288a363048925c43d822bd9e8acdc8a915a1a672520c2049f21d823da2aa74d84c8de3d90e266d2970995ca2692c1c5864a8dc54cf45888b3c8da23692268dc54929252d53389c1d56d7))))))
(br 160
(k 8 16 0x1574c52716e6fc7caf99ea39255086048daeafaa7a6e92d5d0ab99390bb255e8b716e6397753153abb0e3f1b1395866e938bbb353d2f48dc9d318fb6c9899e4c4c133e3699867c6c6099f2550e5618267a6266abb1b2f4456c651987256dc3c13d8f97adba982f5b7534593626e8d8e6db14d53b194f43cb9abec1cfc509835eaae6cae71b12ec3a1e9ba376323a9e97a46db2abd4d464f4bd47c495b22e63f1b1b24a94e8fd2d6651d5f54c7b33c6392a8d9214f5729bb6c6dace865795d4d55328c5399e9bace6707)
(br 136
(br 141
(k 8 16 0x1b552559169303459aa62aceb46699ebbb5a3a939585499ae75a519a26b4553d315675b9530235b5b4de8abd2c2a48b4a0d1356ca3ab7795266a5264e061d2d5b55cdfb4cd6638d0c39ba868fa729893147f1a5ee1450d5b44e6a9395b50d4f57e6e56d37bc95357c9bd16725ad35a4ac2acdf4bba6e8fa724e467b36669894b56d5747d492a69ca8aa48ba37cdb7d19f9d2ee59a62cd9add4234832dcab5992ec191f0c35e75b354c5334e55a28b3750c2b586bc9456fcd53329260e8b39be86189d6fad73550c44dbe42b4b334c71b651764cca79be9997eb617f5b2696b2aeadb3ec5cd55f2cb475666e09a5db0cab1bea7adca7b6d5f4194b50d534c4a9cd4a59bea7ce4a9d66272d)
(br 137 (k 8 18 0x4c4b35ad33177372d64cc8b4954f4fd7e22d665e52553d76ab5dcc72ea98ab2b2aaaa796a34ebfb58a72d56b4fd4c4ce72c6a62a4ae2c2ab2664ad63557246ca53eaa555599292561d4f2b93714645b1cb3116d7318bb4dc55b5cc7378a7a4abb1565db5d0f4709d4d9465989ca8f65475554949caaaa7df56f55969297655d5354766e2aca363b3c9fa668e93f9a8aba67835acc18894e4cf2ce8eb5e2d564c53f27ea7aaca7a7e9da99694c5355d559306d0cb498d966ec3) (br 129 (br 155 (k 6 9 0x3372d5d456d95350adb2965618c355e0ca7a66579336b9875312d2ed3eb2aa655d7c5d9562ed8747) (br 85 (k 4 6 0x4b982a726c4aa9e53906b314f07) (br 71 (k 4 6 0x16641b3d5316a53adc2367edb) (br 78 (k 5 8 0x166b72ed6b54c59d1c3d91683966cf12e59936c3) (k 7 19 0xc7936db58cc937caf2cccf2666fadcc351c1bf452f8db27cc35392a41a046d96e679878b27e106a4ccd571932753d43a2df4a490620d0257133264df29c53b0e8a7329ea5a86a38e76f1ae36d4e5195e5d8834cd6e0e64092ea5a9d8753))))) (br 153 (k 8 16 0x4fc234c92fcc616c9db5a7eb305f9ae53dad865b9ac31d7e46853a346f2d424481214895694e4aafd867b2eeaf8c333c5f99f5b3187b33c9a8304edad8663a2c6796e2045acdc31ad69f90a9d61a6c6f90a9c98ea30adad35728d124fd5b3d89b28d9e0955f92767daca798c66cfd66ab1666098e988a2acb31304cf2694514ec7293372acc6514d7cdc811ae53aaed623b9351450956cd15fa291d9bb7e7edb) (k 8 18 0xcf4c52513a5ac53a2aa7271354eacaa296ba9c7ca59364952d59451d6dbf2c78bb5aa66068f3723e28a4767e9c9652b44fa5d3136697370ca399572747d662722fe6fdce973743caac9d061cd0f27e98ab73761837e8a9fa733743d462725c55959696336d6afcdca5c3d27b196b29620d02558e72729ebfabe4b67e146a72651f3713741e6a96c3c5be9eb5c7ea64c4bc93f4b56a61a4b3726f1f28a595259bc9e86db1379f95ea78b31462f5be478b330e965bd5fa189f23ea7376d96b286478e663b6e3ebb)))))
(br 163 (k 8 15 0x20e95c954911b50d8e599075f99f1320e8797656d3781a6652428e4a56a72bd89a7c41e4aad89b2cc55966bd40e262ccbb56cada6f034cc4e57b134fe6c56e0699a5617a37957034ae6ea4937879074c467ab49919f4315a5ece6276517a81a5aab88395a43c4d162ccbb44d2b50e9e4dd2b293134c8abd7499304ad4f52d5aa67531378da7e4de0699a4a878a3236ad206a4a645e9b34317aa4c9626c3157609339c9be25cb34c4cf304ab9b5666ba1b250aaefa55ef25f67a40889144c12cccf639494e53d5cc962636c67c4d57878459bebd2845b8914a9562dd72adc0cbf1252d57e5999f1383c7559) (br 169 (br 154 (k 8 19 0xaba7260ab72b30d3f2b71b30260a573702f8e65790616bcf96d4eb735c41abecf36e86a5a6650d5b8d8c38f8538e6579af432ad5730e6f030cf8da870f2babcbb2428c31326194eeca8d1b9cb4e4573a2bac3986ad214bba2a990d9aeacb39bf84f63703524d9ba8c32cc61d6c50b3d15b5982264a72d4ad5ac5193256b0c631765f966619ecc133e871310314c736d85eb6d4655a66599032075b8d85faf5031652f556c7206cf2ce2707) (k 5 11 0x11327e55a9e679aea587f31ca333cc1899b699ce44e4734ddb65191f59855afcb3156c733e2707)) (br 172 (k 7 14 0x20e819ec9695e81eb446cbbcae0699a0eb703d956cd1b53d818ad4957a96a92db15d33606aba929695ecf2366d95e50c8dd6d0729c539573f2c255ccc56ebec7b0655cde06106adc6e2a2931b2ac8dad73731ccf89a7c59a665bc4b906cf27cab36cc1cde0614296b3e27650d78d96e8a89e8ad5ec6c126364093adf89a4ac3) (br 175 (k 8 15 0x56d4b41d3f46cab207332371321c598b320d492ae0689ddc8d96646cc73d91b2ac6914ea5ab6aac1d0fb2b6c2ccd781aae96a9240d0f29296c4eca4555e4fd1b44caecf1075ad638da1e5d855506a4d0d5b41d1f4fc2856a36d1b56dbf37818419570358d559993728d07305252ac9697a9ba931b89a7c26337a191f4e55b8da1e43d3fa5a66524ada3737819372658b28cab17a6ca069ba931b49626c305992e67a7e4286b3928c5c99e55b050720ea7b7e0633c5cade9b99edf3044cd3d55c96271d) (br 142 (k 7 15 0x27ec35dccf13f47d39586ee619b60f255acc97b5adc9fa9e95a8c5acab5b9ae6d99ec10a5cfd864f91f6d99e95b7c5f8972ccb5b7ca32fa40a669aad7256182853251ce4c14959f130a4c95b689aaf0f2c647d6653d6543d775185167e93b6c9f29eaba96bbaaccf818cf4fe2707) (k 8 16 0x2fcb32ec53a4ab722659889d2d574ce36818b350c20c9719457a28b352452eae19ae250a9d3a55c0c8f91e83a1e92c6d6f77266579665da062d659c6c419024ea36b5c0cbb5ba7ca2ac6988a2ade55a3650cdf46e6f0315b8190a5ea3f0743d4fcd85697a39a728d9570343d07bb8b31564c54f9bc0d0fb2b6c8984244c89c0f064cd134f93344d653d9496d91353c40e269f103899eed65948322cab36d8f21f2d55c274c7899666dd242ccb725d3a40a3644c8355c0c41cab81a5687abeeecf09d26337a1a9650d394f54b8d89899f1b2d667d0e1e33e6629ea5a673937ccda5b452ad1b06fc1b1f378184bb7c2164a4c946ab06cd2d33bba8687a931b0cf4554fb5b06a1cde26c3))))))))))))
(br 146
(br 135
(br 108 (k 6 12 0x5bcc75fc8c5fa46558ab639af1b12b4189b4ac7d20d17b18c72ad1b25e464ae66db1162ad8e53db70b18e2ad7f1304b8a2ab2449f29d0a2247d4c96ec3) (br 92 (k 7 11 0x41e46ab20d1325e91a8c428e68aa3689923304a385b1c1e53f4da5683850a6e3629a7fa672b48d56b71464187d19d0a48e3e23e7d4754da4883a8c9b5e99b50891a153157581263159682f6b6a5a6d234ae2edb06d2254942853a146746c71264b796941137238f853d3c42a6c891c57ac3) (br 164 (k 8 14 0x7fd748f64c97514a18bf91a6625d4616ebf35ccf399234595f41c6c5765656cd729b2bb1a964d5474452f9992b1dc96a0c8f31d6735c2b4893088533582a887258cb11151d2fb4d24afe46ab1568d855d35357f8c1162ff91923247474d51d63851bfd1d46c278bf7fa56ab67855afc9acac8b6bc4c246ab95896c8d332574320c8b6b9bb247a113d8f0b2c27fa564ae5ab38c14b5ae146c117c894b69e2424a96a96cac24b5ca28f9335cd1f33b6c5f8b525d312d7238d8692646b20c8944c4d54134912bf29d56c3) (k 8 18 0x5849aa842fc85286af414848392ba0af45195a4b507444bd23d562ad5e3fd2345d1115e88a8d7e444bd47db62ac8146d861b588a42a2ac35528b9111336ea248a847918d0f5a588df6f24b46d987512a2bede499a1661c4450a5b61ec8a110b4bd234465ad29b55151a36d423cafb89e491f5e4639fea2a6f5114257a5a8fd8499a868598711dc8af222bf1625eb6cc316faab4ab0afa3cde752262bcc6d131472342cdb30f32890b8a870b5454745d4148e5a25b4134891cb4b50c323ce28d888ad29e3e29cb5234cd2b54229e95cb496a56a7a2a83d045465b7113396d8438913212437347f12199a0aa32d14196ae6692151f2669ac47522a2a11434148450c46f299))))
(br 150
(br 136 (k 8 18 0x11348c586cf0b29f774bc489032145c7f8fe67ab229f4d26689a9f5948f22e494b4ed332d6c25356148cb5388451c5610ea46a2b5105a2291a495088ad87722a359266a8a877145f5299123c88b2389426918604fa6cde1652cdf65e662aca7bfcc7898c5aacc751646894fc59a26a793317ec5acea1c8d0b0bd7fb16b79562ad434fefb134488aa34a2df47534e242bcb726e89afd0244cbf48ce636d132fd1e224995598ed9) (br 139 (k 7 15 0x56cbf0c7ad97ea352c67cac958a32ed7ed9b271b25653b270b23656c4557f1b518cf2265685dccac97214556d76679bf591ff514e4db958df2ed7e272bb8fc8c5d94e679595ac469632363902c5885b1efa2638919e98d65fe2ed7313262b081fd45366fa5ea5c4cad57248c2d4b7204f2c0afe36c3) (br 137 (k 8 13 0x1395b5815c5215ac8a9be5c98e2acc7ad99f592ae33f1e0b71556d93ac9bf7d151313395645ab1a6caaede0bf33e92b8ab2abbe855aecd730c6bac57214628ce2429328d17e59ac58f23262156399022da0cc72e6b2157594c549262cca92c71865eae6474d0d26b867d65815c52113e67ce5561426cd64acdc46cce5215c851a7c5aa3d8f0b14fc4a7aaa94d57ea25457d5c94d29ab9989716241ed564b9812cf89469434fd3f4d08fa36a19ec474c7121aea7deeef5f19d35d1a559424bc2e922929ec8d672f6b8a7aababe1bf732b457b3cec9dcacc9abe5995faeaae6fccc5342d5fd1a58d3eb2ff) (br 138 (k 8 19 0xa1bea9ac6ae21c5a9c4ac2990535132352f1295d4531040b6b2349d2fa88c26458911250df42ac50c6c85a4e91bfef62571b3ff3f99142989228125ea5ae295d84f22dc8529ca11a15b5613caa3571129131c320813caba95c6c6ba9eff31c522447f8e655b32409e47236c91a24c342c51accdf24863956a31236b94e8537cb235259104639868925e95d8446a142dc8a46a85335929aa08c483230ded810c3b16345f6b3572f651a7f41257515587f18431585514b9612f54298ae42aeab95ae259d572db3f2fb71918acae29fc8d37a395b2c3712e3578590b46e8339) (k 8 16 0x15f2574114d4f56d44c85311474cda1598b9a349f1ee9a2fd2b4859e4cd83988d759e47592b2af989918519568d1ee9a2bf89989434cd6b51d3e4c523a0d243a97a27e9ab913656949368d730d560f7491e46910a99468be2926ca829cd0c26cad4f539a1b5c6ccdd2e50d374494950561136579be6d9ae9708f2bcabc1b26a19ec26d8663a26b62c2d4a64695043fe864cdae95d241eca32666e478429bea32ef33959af592862ad4663ce59e264ad06ddcd4ba488f132479dc4daca728d089469e4235fe831b257986972ad6655c7f98e5cddcbeb134517359d661bf3d2b5ae5156f95d64a4ab62e5aea1dc44aeb2296b92cf59b6a8b41177564b335d2b6396d256b89af59ab9b33991c2c50636a1a466d8a4a8297c8cdb5dc7d3f)))))
(br 145
(br 136
(br 108 (k 4 5 0xa2aa25129a3ed5455a2eb5) (k 7 19 0x13715663ded1703ddf4ad60d6d2868a6c409ebb52d6da2ab47daa9455bcc7456a24884f09ea8ab47d11abba5e1a986bd674aad34bedb56745eb2554193055117a8ea87724c4534bd63a2f59d4a248ba6e554d2aaa81284d2df5137916f40afa5555124712d49a4234cd2b6b25669a19a8bd668a993325f866d0c5717757e96669be5d956bfa2817b77474ab2eccd37d7f4547866d0c8e99aa68725eafd8f49))
(br 164 (k 7 13 0x2ec5fab250ca1cfd577f81bcff5fa358e5c8bf565622fc5aa7ab961c4c2d4bf63b32c59731d0468a261244a1c48cd5353da0c6ca5a66216ba28c85609226ca722ba2f55d5c6be5c6af4544cb946c2ccc7536ba6fbfe865152b0d489a575d534a28d9be933a6ab4aecf6b30b) (br 152 (k 7 16 0x9c9be2e543570b9aba149c972acae6af0a6a82cdde5594e6364e58e9b9733b47c31d6e43b64b9ace5168657865d7e6fc6d8b56d6f9da3e6c94357573170d95595717e67ced1f3658e5754d5cc4c0f33b215592e456a863689a3eff) (br 156 (br 133 (k 6 13 0x575331be95af42b32b50d714cee6af20e898cf2bc6f1e4ab639666d857b1cdb2cf3215650df56b17d50d66575715eb9a563ee3cd9) (k 8 19 0xc70ed7f2b1ac639ec5ccec31cbc942bfbb8afc496d2f682ab18e5c8734ecaf02f50676258e6d295ebf21d568b11e5c9574ed569b156b317355d3b366b2db18e5c92e2768fd14b931d7651495b1d4647cc728d7e61c5cb78ab2cd7e574fa1568d2851ecbc74b3ae6ae9b25ccd98bc6cca99f47db155c17f3b5651ac7159ab8df9da3e7dbe8aaac77de695730c58986bdce8a123e34b7d566ae8d18e3d1575c559468611c559aa8b44515e50e546251a4d2ae8f9f6da55d9a47cc72bca19ec542ceae63db1163284b35fab2b7d5c50b655614228c9b2ad7a8fa34508a65fa7b1d28e59ac58e2adcd1565da3aa15557313)) (br 160 (k 7 13 0x14522e8ea0f3b22e8ab6a852848aaf44ed1fb68ba4ed1f9e8b50da8514543a690b46e3a0fa975e9b15456d4f51d50ae48f90ba188f47c774ad6d4f4cd8b93f55d1f3ea64be99a285519e96d4f4cd579155154b46d075e90722e83af535336af5920e8da6a9fa2ed9) (br 184 (k 6 13 0x5ea3aa1143896948ba268d10750aaab926445d154688d42b722156fbe9725a9734bd0b3fd1345d15508b93fd174555e2ee5cd5d133fd155e9171568a93289a2e8d30e7759) (br 188 (k 7 17 0x2868babc56af4cdb129aa3aa120e9ab12b9d5450aaab92648bb641334dd0b5d1356d1b54d3c97d0a4992251a42d6a50895abb0b3fd17454b9579772c4b930d133fc55cb13c91ab9923074557a1e489e6cbeaaa5a94248e2483a8a95a6aaea2e89ac4c39d91346d0742db359) (k 8 19 0x15d2daae91d5095daaae431e268bb64a2a7a9b9156c47956c9185a5e16246a5f0711a589871744d152268aead7a2e4ff256b3aa25455d59e2a8bdcd5e2ee6195e3d2f4558ced74ba268da2144da699a5e9e41dcf2bf33a164895e89a4551759d7d579436a50a8d2266fac641e6e099cca376d574cd1e4912b61697a842e4a1858b957a2e89ad6ae22a61244897046fea45e87e268a49b922a10b2449e45d62a83a2e89ac446cff5197689e6c8ba6e89b0e7615b0b46d1345db3591174f4468f2418bd5fd5c22455a5e589e6ae851578397e9ea84217073fd1545eaeaf2869eaee575774be0e4be2a28616b3a268bdcc50a648da268bb66b39123a45cb9474ff4555e3fcb98f8b54c9176c91733a4ac896a4b9429c1269433b22e7fa168a972af2168da268bb66b389))))))))
(br 155 (k 8 19 0x28c46d3b5185753951d65425a8e6db18e2569da8db6ab1b257a36b34cc18cbbac86cd66aa554de5545233d6b5567246d3928eab1bd43a08646ba95d6561288b95e4d912e6cd65393c85d29a6f2046ca7257a5d0610a186ab57d645e92e38ce51a31c4cd439c8d244932cf18e6dc1d42264b92765794359186d95ac2d1f036d7a9ea8f412837d724a15c9315554d5f430e766da374142ef22e30b9cc549aa42225865988d2d4a16da6658616234a12c8b7a863ea3485a66b7a86b5287322d4a1142893488d2d4a104ba3591556e25f94289164aa96b21ac9592b24c559c894499a166f2fa832175509f4bd1d6d986b50b561afdb31127636f3225e46b6eb25d85093361504d09424b966a6ab7592e6162d53b4ce421733b50d0b8aa3eff) (br 95 (br 160 (k 5 11 0xd2ab2365599eb31871704f6b628cbb26c85a6a63498d8b32ed3b8fbfc46cf315) (br 170 (k 6 13 0x1599dc1d213fc9d93b27ca38baed432cc4ed5945d391e4d963b322ac58d1ccfb789087258d24a8e24ab9a479565ff1318eb0a8a5255d3351f7fccc4ee261b3138888ba0533b0a8ac3) (k 8 16 0x1395455f3fd11236a58ffa4a723491744d153fcf3b911545cff8d94623688846a158e7fc4d569591b445153fd76a10772851f3c8816c8c715d615148f36692b50c736a16d7e268a9138b8d98891b1a5497fe9489a2e8a9797f889a36a5b328929688d65394682ccc3ac9e469364a252d434cc5dc6d2b508793656b9b22e3b8b1509132b298a3e90c6d1245d474473231d4b46ef246d113493326b1b3fe92445176ce447f94699a2645441d8e11a8b68cffafc4d563fd11598ff157135da57871172ed39585498d986999495348dcd51722eff4462613355e268ba2b3920e44e2f592c2acc441b288a66abaacc78993b8dd26977d0ab19f1b31e2627267c6e2a44cbb30e2246cc38b8892c5795dc69226bbd25ff73))) (br 160 (k 7 12 0x9f93260ae48f31c53572478af63c2c8d91b9d95e8fbfc2bd67071318d867a0c98d0ca1a7a8da8d2b262bb8b9352b2db8388bc6e2a35cc719a5ec5457b3d0785a8435d2bb1906519661ecb33044ca72138decf0de6c5ff4d85a3a1ae639470b52c4d8f651b0cdb1af1b2ce2a2bcbd55c3ea72cdab33b52c51a771b19ea39af0b2ce0eab) (k 8 19 0xa7cccc711ed955c6bae653a9e89966b3959a4a730b2aea4a624e6171d14f6391eab9b2526171b1669f8d9224a22b4692054d2547daa9134fd1a4fd5150c44445674e52b2de664fc8f0f695b3e2659c1c5989da5f595e561445674e52babb1a277132cd8f1513b44ca1446b234911a49b217572187355ad59535474ec30ec3171135591e63c44ac945a7a7a88c2cb7c1e962e4b0aa285ab22b48d2851d36469566234bcd949364998ab31e268d94f4f6168ba0f4bc88d9524b90cf89a0e8b95985d2f0e0a12be97595c44753223db3112169aa3e42d435653b11e63cd51fa58a5aac8f88d26fa14288d6469156a298f49364b908f31e228d8a125eacd2463c461636d1b44cc38ba0f4bb9ad459d494e6168ea368895736533898b331e0e1a4d918f492e4559025c94953d3d85ac28893f44e2e83d2d6b5f)))))))
(br 136
(br 131
(br 145 (k 6 9 0x15919e4c8fb6b4c422d3b51a166d9374c4bf59b7cc289bb6439bc992535454cad4a9a16a2a3eb3959988fb33) (br 95 (k 5 8 0x2acc709fa9a8e59854e7264a9c9da6b33559352d59f13) (br 135 (k 2 2 0x264b5) (k 7 19 0x40b6459538b328d32db2bc2275944889bc8d2254899946d9ae8d4c89be95b95f6725ac992673729ed25ad132274baf8a7aaaac8984c51d6d95ea74ccdf9ba8463662536aa13652c9b29946db2ccaf1b64d94699addb24756125f854cad444d0b4cd5607b5390e6792e509465ea745a8fe5e90e67994538a751a3c51aac736d8538c24ca6edb1cd332ad6657828d3a3291e39b6d3344d0b6f96ec9))))
(br 143
(br 135 (k 5 10 0x13b5acbf35cb5aa622b4326f6b2de764c66625c56cc636c328aa9c8c6196e5e942604995a992db) (br 100 (k 6 10 0x41a75454de762d4df8d84ea2e892fe46bb2465a9324c44c6c27b2a715538b52a6834cd3e29c53a3c9959b6c27c9929cca0bf612e637a7f4f10a57a253a5357d1f49d4de36c3) (k 8 16 0x1431f5665795a8d0c3469be8bd545d96e57932568f46fa668baaa274af0ae47ab51a5b046a740946146922ad44a926c9444c8d75696e57994619be6b91e26d765796e6f0af61966265760bb388f62cd32c31611dc9b6197659a9c4db7e6e9714e998224996fa2ebb44e46a122e91899c8cb753cff5993353cdf8d92352c98a4656d4b4eeab451126ca72812936109b4ee9227d1248e726ccdc60e6f1b619232731727d76bf1658eaea9aa8a2858d6754daa93748d6929ab4cc5510db5d4e36114b49db6898b761d54aacd51d6c93146c5530c6197e4da9e569a48d98e478bf298cac2a9e568a42751d6194d8d92e568e6920d99b8bb4d0d99ba751d296af94d52e874915aa6e1450e928ec8d32b5)))
(br 137
(br 150
(br 152
(k 5 13 0x30d3337c09f5592fa328d866fa2f390c3591be8b832b4a248bb645a93942912c9)
(br 194 (k 7 12 0x4fc53e9a2aedaa8a64a7a46468df37b726393668c6f26cc744da42169e13e53a3491214ab5f8b4df512c9146558c25adae599715464e3998ed90ab4095a4289729eab4c855d5cd9308d9ec9922ae639b281327824dd1b31ce339) (br 200 (k 5 8 0xb348ca7da4892d3892a69bad3592d2d908953ed25a453512a7926b24dd3f53db355) (br 206 (k 6 10 0xd9485ad4d464d34488c2285326c861325593642b75238a6436892a1208d95a438a66425a5894e59b6d) (br 212 (k 6 11 0x30ea7a3c730d2649b2ff186a796aab31c6f8d730cab4bb423fcabc98a9aad1bad8df30d66186ab31d9e37e476d) (br 218 (k 6 12 0x26648a9e9c9023496d6c9924c964ac8cf48c97326daa131a37d17469895ea6a2f6a9a6a4d4ad90da4b4b64a1a9e99e2456e769bd66da89) (br 224 (k 4 6 0x14f2b2cf6855b48c365fe9bba355) (br 230 (k 5 7 0x1b29748cc91b29c9935515546d924ca84b6955b4902c499289) (k 8 19 0x4e55909248c29348ad4c9936d15a309b22a91753c925a4d93286fda4d912356dc5267b953db1acb42c0933b49434cd67c49937d1b1ac959dc9b265b6a24665d168589b69514e5326496d685b9264d932512592726491253ed2ada4617e5a8d3696e4d94e5212d2b890465146893126cab54faa9c49cb12ac856d45694c99233d5b48cb2325590bf4fcb331d4e8b9be59aa891afc25cb32845b5519459e5cadaaaad38969364b4989153dead2a8b72d2b6359bedb513d9)))))))))
(br 145 (k 7 16 0x54c525b962446b66a212e6791e60aacb3182a3286737d03d8a244aacb31c4a3619be8baf46196a54e2ead09726cab2ecc733ee656a745a8236f30b54d3204985b5a64ad48bca89f97e67b32b5aac5ad576f1799f967372975361937275bf4d13754d8631e2e4dc9d6f8992de9baa6c337e9b6d05fcde92b1a961866f93a63d267e31cb3cfea217659946389024eb0c4da64df9c8df2d6631d) (br 100 (k 6 11 0x971773f29cab12ec32cccf14e989563d9866794c42cffa7a2e46cab619662f5be67a242aca7619662acb36799445d1b51916598a329d862145d946478ba8910a5d9f442946bd11653a8556bf) (br 155 (k 8 17 0x4744d9b226a994ccc887ec329d57690bd90a63550c34ccdf448a73655a5119e15a7f27c99b3c2b50a9ab5cc755994224adb48ad224a248531aa825dae63aacca6f0892b6d22666fa24ad2886798e6baacb32b4ca5e54f37eaa830ad4c91d2f5126c83fa964fb0cb335c9b0b34c94ec755a3467890a14d9244972728d92ea3618596929c8a2b4d351d998974fd315a455ce4d9539bebf29a8eaa229ab2a6aaaaeaa8d2531348a6a3adeb4a56a43491c834c74ad53531617322d34d6b51d2ca9aaab7d59d51bcab22b44dc75854c9b2b509cc75359faaa2d662a1) (k 7 13 0x1494ed3f266a7cd49ca769fa671d49c9acc4366769994b98a722fb5952539a688da9a8ea734bb2844a726cdf4519a869564893649ab22bca6698d2ed2bf09c9125ecd49994f1d5fa84156a998e7fc848ba9a6fcc4a99532a72136557275fd544f99e7fab26c9024d56549d5156431e668d8ad9a9352653f8ed24d90d22b5bd9a9b2bcaeaaca9b31a58d92b26ccc517486aab5)))))
(br 161 (k 6 12 0x16a44a726ca9b2d43cbcc8c11b5f92ea32f4ad2ed861b29720d0f2854e09b4d2344c9b2ad1326ccb56a49e6737) (k 8 18 0xdf5a95a44ab29c9b32d146134ad2ed456196a6fc8c4fdb30f159bc935372429429adb55a2d2bcdcd122d66f951566f3734d8d92b4899889c9b36d2629b169b6a2776284df186286f2591426096a305369912d4db644c9b2ad186acaf21872d5e5593e84dda5596fa270a05d1f4ad4baf2ac856a5e9a67a7e9913337c7db4ab28923699a1681b66c20a39da6628cb527e36c308536586ab2ed7f3719561b0e6f8d90a32b51224ab22fe7229ca36cb0c5f9b2b0892bcab2b517691b7e6f550831c4a7968bfaa8d98797956487d4cc72a661ac64be76db14636d871b186a9c2ca9aca859870335a37e7f339bd3c30d3387a46aa8992842ac972d4d6c59074f1137314d44a7f610faac88d284b5c29214769eb0a6c5873abe921b69395a69a9aaaaad0ab30e365dafe6f49)))))
(br 138
(br 131 (k 8 15 0x10b26c5c94e2bce614f9daa685b1ccf8996616d571b60628d91077530a9cecbd6dae50b29cb3a0aac36d3b5e9725995e1b73b2f5032ccaf27657b3d56504a737d4337141559662acbd47cb313b40d3a51922a710a8fa06996d9032cd6e206a733c6d8d63da7695a2685a8dbec9039a6eab28e365994e6f84e5599d9929a959aeaad4727ccf89afc4ed21a98556768fd0451a2c996da9ea1898ced732f4bf35d470999db3e270f) (br 137 (k 8 15 0x12d25ac34dd2329e6192eab09f61924b333c7f4849da3e91a5ac7246ac93b4b662909035553729eaca6a85cb5239c9594dd2125aaa88f91a6f39b595d53c6194eb593b5650ba7ce6ae4850317a9da07394b69aa30b99da169a9fe189aca736d2733d4c65a1733b28496a42ffaa8284c99da6b514c5399b84c8971a4a15893d4ad7aa3162c31464e5424eaec8face462773707b2348f5196259d4cc35fb7c43d4e2473b43d326f89a2769943d3137cd28fa06c10aca7ac91a5572851f2fed2af9591329ccf4b6e165a9b8df564c923f353fe631b) (k 8 17 0x186a0a5b1b36d0310f51a0691cac8797e43e634325a60a573d27a9598211a4fb7cc11431b282a89a6f2237795c531485121234ad7290b7c5ca06c12631bcc853a8c6d206959fcc74867218653a8c61c6c48d765193e818bf61b7ed3370c79ca828db22aaa6205b4ded22dd6726cfebd9231b0df2dd5552ed2c68b746c7b26cfe48c0c6f97660a373b4b853a5681976598c32cf0a99176206a76d8af61b7c274b96196695a06b70a6cf591a0a631b6498912eb93242e537ab98f3919220a73710b995eb325dbe2e4b761da44e575328ee4d8df4bcc19eb22aad064619a469be45c6d2b0b76fc8c5ba3629c9b6f9af035091b48c46cc1a09beb326e4e636c35f8b0b0e1f1f)))
(br 150
(k 8 17 0xa1a5f0f42c99a6281a1695c7408f516929891736ec2df089324b9b09452e6932f1733981a1e025d334f5045dad636504b795a66ff45e431f172919921f445a49234d75222e651429b53d3219f4f45f3a1b251aac194bf91b1d37b6a6216b55ea7492a73924664cc4810b5326924ac9b98ae4afa6267a77376f8618f66495b9ad2437d93318d93b1124cdacb5b0d3319240a464dcc79ad0c6b84cc8c919cd6b32535a98ca408bb324b525c832ccc390a5a92e9b7f88f97a9712e4f94ec923eb55c96b4ed1d4d66edf2669e96d566761be6ba6698bfe9a224a6a6eb494da4a62c92056d8ea6b1b90a4f13)
(br 152 (k 8 17 0x5f9929bc7cdf2463253748d4d9da6a30db230ca6cecff8fc4c60a869794d898c355e3f0f157136853664636d4f97c1c8fa1f1718246c8f14653b05ae1b32331616e8b2d63646e7648d4195a7ea3256504b591aac366468dacc91a5616a44d34c14e5b2b28a79be3be14136c27d9d8b53250f8f8289c5614e542db8397648d3726647cd92056a53a6ac1186139429b2c32d5923066b1b1b25a8c74596653c1c4d5239d89a3250a30cb326e3edf898b929389535611447d16e28cb38390789b2429e5ad2e0eab2de4cea637c574f247ad60e1bf1b615af238194143e2f1d) (br 154 (k 7 15 0x2471f23646cb39b97eaf8c926579a084cde561a885064659db4a740d1f53ca0d86730708da76a8a8d2383a928fc3d1709da0779839820cf25cb356c879f532cec6c17eb537e36c1a48b6a932353cb4a674b9cc4c139b496a64a7b3b2f29caf461a369cb662646d332d253d694cd1255569506b224a721048964af4a1aa699a369ed5c26eab91abe0e1b2bf1865ad04c9237371866dc3e3f21) (br 156 (k 8 19 0xc94cc4f6662bdbf23123c2857aacc948eda172d48e36d5557b410df5b54d4f647132aaa4a86a2a7a6486fc8e566b90732543a0c2c1935589c5c4c98226f0b22c5f9569b2cc59d2c6497f3b03790aa325ccf27c732cd922774152d3755942db17f2de5f9323ed6cbe943372776da09572bd734dc57db6ba6fa7b23838b4a96c948e0617f771726f17e6483e97e32d24c9428c141db23257a41ccf0ecbf29d3350cdc9da06508c1ab9b25ad8e99d2c2fcbb0bd6d4f2b4adaa49f6ba6093b5bc5da14d92853233ca3618bd4edbf238982e4bf6193e9d983132c2a4b0a5258530a99d1647038fa2f1d) (br 144 (k 8 14 0x4bd2395a870f24655c2c4dd236f8df56636a19232fd0f4ce9a37d1b2464ee1f4d1be6095b5526e6f95b654286497e9bb7c9bc6ca6b72b2b12acab57a50c9ec6db3130c98d8324bfa0abf1b4ed375d82656f59a668db25b64dd55899553262e2dd57145225871b4acab982db44e1f1f12343cc9308c96f85b68365099db683592caacd345e50b32513b2d550a12f6924685a837913391a83591569b94d5161eb91be998db44d4e4f9565f91b5b966c95e81d66e64a1e2d49991b6c5baccd721ec70b72b4b39193ebf6c84385c8f6df22cb551937234cca096aa7a66ab1565a9930b5785999239a1edb4be3f07) (br 137 (k 7 11 0xa58c754cb99da7ec88d940e7b0711e2d572df2aeb595791891a649baaf9d30481d349197f896f831260df6765d29a33e76c919230cb553cbf9bd1c17e5db599267aa62d263cde8f3d0cf37e6ea5cae3749) (br 131 (br 168 (k 5 8 0x52c5aa1e58e96db2cc504655c8b932499b695b5b4991f6f32309da4f615e55f6496d1464703) (k 8 19 0x14eb6b64c91576255648e1e2cd926e589b6ae453499c28a6e657dec90443cb55c999649c46c992c4a845c9b26e589636dbc1189389b22853260ed4cc8c6d35b12575d21e5a985995c846d4659e1593a916d91a969fa4e8fe4460696b1aae93cf42acb54dc9da3e97c3d7228d0b2cd3221edb1cc5e9431b58d0b2568da8c57acd921934b81d8454cb39b95d5161e61448cb3c2a644ff4ac0966350af4ed57a9b06b995791d349fa8ac6e24aba8b61a0de40a6dba9ac6282db519665f93d305b15b4a2932c6e14bf91a077111f4c855b054d2657223685acc9daae8fb6ce25088fa645d23ec12374dd496f46d579e87325cdf17eb7d36f21b75358c9b15743db6a315eb32a625c73519671b1562cd930b276afa3ea2a569ec0ec369)) (k 6 10 0x2465d8c34cc67c8e3646d46979bf3740ca5a825244ad6e4ad3f6fb24a12da54d45a4c8e063061f1f))))))))))))
  · exact (br 131
(br 101 (k 7 14 0xd70dab1a6b3d2b42f571489ae4f95a13f3b2ccdf190cd27cbd50cdc2f5432313da08bda5a46505236b95a306d5b2ec98d6a34faac8d88dcf6a62968bb3e568d73d15ad9518db3996627a9f27a3f95ab357a4628d232be4ac9) (br 109 (k 8 17 0x1469f35c5b66a88ac2909272233f5ae7a5ad3da29630cd92a2e27e2b3f22e8aa3f4b13d516429da528a93f4ed6392a5c8a99a2989ecad1f39b1c9ea4a9ac9eaab52564f92b6088d274275294a94736a433d06d4851a4ed145b50b355a84ad1754d2ac2cf49d4d543412f4b1ade9fa366f95d554cd4f5252a77f5c49299a9ed8cea19a2551a9ecec9328649a84a299a9eb649ec7d3e575352f44ccf5226bc64285b2638a5a4e9da5cb18b1a329f9db1d1b49892a7a9336449a6ac7c1849b1d4b1ae92c6ee629830a2ac752c94a5e9749e863188cc6c9759afc21632bcada24ea7146bd2fe7a12746c56aa275295b427eaad849d223294a91bc2a433d5a9294651b1424854f3d24294af5be294bd2dab8a429ead64ac9) (k 8 18 0x9aa66951ae95adac71292dcc7a2a66bd33463a565ec942dcaf37cc7a18c613b5fd0666326461925293b4fafc50adc772f4af28235e3291b1ccf5193348c6b95e3b98e67a8cf62c4bf2bcdf17e5b92e579be9f398495469f1194fa54c733cdf49c6c0ba4991eaf2142be6649a8e566493e24b2b5e827b55495455f8909cc6149d35a0cad196391f4ac4f52595b1dae67892a763099a8fb1ccf2f4a352c50a3e5eb5cc92b646ab0a52b5928c96a4e92b46d1948d11518b52ad1b4659a27a12b6f259225e893a4a9bcad3346d5a45592af0c957a5c48d1b57a8c48e6a8b96f58ca346d2795ad421c975691b4fb357e1224f99abf3256e049db57f5fd05252d49d9268fc8c5fa325749d91a442aa8d1b446caccd919d58e1452a32546c8c8dc65beb3)))
(br 143
(br 109 (k 8 18 0x40d5702ecc9c2cb54552ab62762a59a64851324f5051762fc956393a7b5dd4a678bb33566664950c95b70a4aa662a33cb33349ec54e222acd166bb4791533ccd42c6c56cbd4153d45493acd762ab156c99a20b1533d8f1124e3f95b454b32a7275d9058d90511f2d6689933d1163c945294e09f82956a556d1563966554529672b66b2c3a956829215b5555251a28e8da0a8d9284cd5340d3f8d35e2a495193e971484b8a436d24f25524cb968b54145daad3a4b5250a5908b236c159ac1) (br 103 (k 6 10 0x23657915609aa266d541882a36af65c0c818d5444cb46d5e2bd1b4e9254459ab312b4ec9b42daa608ab51e4a88855936a2cae36c7) (br 107 (k 6 13 0x5b95a6a983030c181ccc3053d8dcad2312309292b05370b11163a96162c12de06930ad8192a48cbd63982cb11b48d8e9096a48e56ab15b44aee46cc74b925196c74ae468aa2e4153d4851b81982bb) (br 95 (k 8 15 0x27b2b3242f5494ad264ae8641c2d230e627a2a938ad5548db274732443a8e93cad1557895c6d2715aaf66851e3699a4f2b5a8c12bcb52f5714b8915c420e37472b6b6a0aa2a5a66a7b2b63acc668ce4ad2719d82579113058eab2664994749c48d3343a8e4ad1b4ce4e4bd1b23d2f495986aa5f3346c46d82529cc47a36932364baeea393d93a6eb39092b5c496c854927a8ac6c90c9414b214551ab6a5ad54458ebb266b198e9586aaccb591e4dd671125a88b1d7717) (br 93 (k 7 15 0x17c671bc7f29c8b8a721c7f828f264acc1551b3c8ba43a42bd0b622aadb26964988192705379492f5429f14182a5a6695332c82a8b1b44482a4a66a5f2313a9799b5ba48ab25c334b238c6cb709d82942cb444d51965b93d45636889aa31c292d33482aaa20c8cc6ccb4467a4be5b852283565b5925a8ccbd051749db88a092f8cacd2d20a4be5b6919a38aaa92905659056ad6e424b4979aa65c8d7ac7) (k 8 17 0x15695acc599154f92a4853d59515368f30320a4147959a4a8ac6c44ab62948f2249f81a2e14a9f54d5b9084854b0546c44ab5664f4cd4aabc852068b93e9092a5152114aada2a9f25445d063cacd5e9d27a8d95a9112aada4612fa4c156d4a5454544aa2b3d81a4250d5b4552327b038bb648d92d484ad556062ccaf25a8ac0d564ab04bd24a88a1609593f855267a8aaac52a8eaa92eada2aa1a097d13abe97b453351508327d478d91b5b9973d8c849d474192227b27336564ae66b30b356cc195aac9ea4e5251597a662ab3d5256e6a983030a9a06a52ccc19585b2ad3e2cd1541b2e0a256b715650a0acb166829965589b2ad2ec115581a16312b0982cb50e578515665c565a32cab196a9af6b3a063570aa4d5413b5541dc432e5a4553a4697a32ec69112f2c543a2a5a6692f82cae46c7))))))
(br 140
(br 103
(k 7 13 0x147a4ab6418ee1dc6fa0d5b958a32747737cc165841a8cb56b84acc649b7ccb53c0c5392327a56b2d1b1551e51a56b555e15ad546d3a28e9dc0c56c8c519623cac32b46dbe0af28e5685c951b6690b2b695c6d6ab30b0a8ebfa56a72ccc16f86bb04cd1832743c938ce4199287a5685b7e4a4acb32fe36244c165b6c56d4faaafea38ce2fedf2dcd52de51e4e48e7f252b71b958519072b29e1ec7)
(br 109
(br 146 (k 7 17 0x41d0ca735cbf28e083a3a8c975dc9b4f5be2656a28f3b4bd7685acc27ac7bb976a52fa5965a596ba4ed2d6696532ef2234a4d74cd25ea1cb4cb85b042aa3c92eb36f8df6096a5ed452d5762947b32cc1638a3d152f87d6c5856b5755f958b343ece8d9aeb1aa624c51093c6a35b11f57d5746f98ebd50eb631d6b14ebb334b59ecfc5c57d1b5454f67649d5d29d0b2fcd750e5a32596324ad9aebb31d7b15) (k 8 16 0x515154b44ad49ae99a9689692653d943358324cbd938a796c548b979326062ae4e95d1ca3afe2cd4ea292b3d059a9c8396c2d474324e43a2e6b8cd244d90baba932c730686415454ecb2a2b2d22abdb0b2c53883598a732d3f085aca5891b4353a5cc12ce5a1629b32ca72ce4229c7b277154fcb31679d30487dd66a4fd5b2ccc13353595b7c669969d8855e8d932db513465982a4b347d04bb7d0abd9a8a52cc7b214df23c266865f9aeb3ac2a79154fd0aa722a85b2c2ce16a9a8f49968df23ccb1966fdd4a492a65a6423d063a9926b9767b2f0a4df4bd2355da395d234bdb2a16594bd3650ba289326a9fa4f432ccd719acb8a864d0cbf17ab335c23e862f5ae5fdfc2cec6649aecb0b34fccd4caeb492567b1b))
(br 101 (br 138 (k 7 12 0x91304a19264151b9aae228649cfeba4fea69f1063ca7e6489dae963244bb9aacc554d727771418bb5c55548cd78293535d56c725e85a46b8a769a8a2a7a9f9e46f2a659a0ca14d576244b1284ab63af41222ddaf432ee6a58cd72ee368585753f35244bb35cc926ab0dc50b9b85dcd561555454de4703) (br 158 (k 7 14 0x992b42aec65d589aa9765697a494bd2889f40cbd2f86f95ead369935b1063a93e45cbd568c745cbd27d7648535256aa64a9464aaa27cab32532624752e84f97aa13255a54cc0d0e4b3f0af40c6fa8681d8c93a2ebb2424aa6b5541882ced4342cde40c7513a9a99a5eaec4cb13553c8ad5585eaed92b3) (br 133 (k 7 18 0x174a52b4bd2aea9a8aa4ac2b8a42978c14fc75accb4c1ae2a4ac2a0ab37d12196dd4515215665a97d9428f06aca6e909435d52f4855925f375265b5d146aca76baa4228d5d162badc5655652196d542867e59a062258e90b345eafa6b906baa1eb28adaab5431cbb598c72f6b631cbd9198325) (k 8 16 0x509069f45d5b355f45a66aa0941bea744fd6912f56982bade66a61642a4d749a92156d5456afa82b54bc93abe92156d1490a2f2d13536a8a87887b1cdf1056395e609b64a4149dcd54543c60a1f5d2853a2cc57a7d030b14199255d755a15b055644de0a9dbe8a0d85491768d9431ad1b4c98220ca12ad5b3511b9adf49ba5e27cad2ee6b7529220cab1e66b5d25655e6b552a62947959a4243d2a14a4d2879f63c959a57561274c7354acafa5dc957b5b0b3295aa2ad456090a305452ef25ae92541482a76fa1aab0a4aa505a31ca3489624bcab4eacc95aaa87b065a37d691766facc81a957b65)))) (br 107 (k 7 16 0x5253f49483484bd13d2f66e9093751d174fcbda593745d3f1af164dd15bdad60a3c5506a4cd53f8dc0c25c7b6397aab17a46e06bb2064b52f4ded231d038a8bb60c2c2ed824fc85cdd132b18e5e9258593529d251be63af49fa6eaac0e2b23) (br 111 (k 8 18 0xa752525029254a717a8326f26b4a7f4713f92aaa9ad6c2f56592a6a33f2520d694de5a7922e9d94f09766d5fad906306974315b75182ad8f641a2f7f9a8a3cf54b4b4ad87b5396664cee4251460a96bbd1c514c99dc545d55751e6aacac2a2d6c52efea3cf66e27e59d155d3349fcb53595c0c4ad0624555122cbad63349daa9551ad5a4be575b5996157505554b59071551c8c20e863d8b731d3620e56495491d49f10649eb6ad66c40d49a786394f4ba4db3adacf4726a92cad671b14697afe27ea71ec9f40e9e2f4c740e862ce90af4a740d0625b03182c74d89b28e570b25648c5f1ed4e29d3713591cad7a8b8a34f92125a5ea8d2f14697a424d5213c8a72bc5b4de0b3b12fadadf2324e63c6d66bb) (br 93 (k 7 15 0x4494a51cad212369315b46ca324e578308725d3749e4a2347d2b55b6aa5e5be169193b256af8dacd171499da169588aa7ab2a8d7f14c670ad9469fa2a5b9da16919267b92852acc5997e95a645f99c499255989340cd9959ee360f29922453a4292a928d22b2d25e9d1123caf5aa4ad6ec7) (k 8 16 0x182879674fa8c9b15651cac8dc8495c8c8792a578519576364d2390c2c579462b456b04a326ab515aaf32636524a385892a924a94393abd6324e2ba6e85a8d1b95acc4d9150dc6f14cd5598af2b55648cd951af5171662c6a3a0c51d329b43c2069ad6d653dcac4ca8e26656b38d84fd153dc6c26d330b48c4f52d24d32b392855a0c9127c29e5a90c2c59a7e97cad232175710620d3e8793659859a7f47596571b08aafc9b85a7e5990b0afc9a16b34fe5691c95464bc29e5a2fa8d326ad9275d12eaecb64a51e2b0b1368795d49e571b2572314f0324a9786d2752d2bd03488b2b3608b312f59dbc6112d59c9c59a36a1c0c90a5a9188ad1e3695a0c85a06671369589b81a7c2fe170f6ab1c4acab2f63659a4646d230838da46b3125b2cad8eb7)))))))
(br 146
(br 109
(br 135 (k 7 12 0xa32168f32cbf1be4299a5dd6cb50c723d7e584bb2fdae4da5c28ea4ab77d2d4fa48549133a4df51a51d339692b1bc9732d9ac106b26e566b9963057ecf256176ae97a96904534adae12eb50ab4292ec14d9973f) (br 130 (k 7 15 0x11b26628c9746c7b2656a5dd761773b6f85dced2bd0acc4b4cbbba94a9a56a194f35d6750eca334bb46c9937f064ad6735d6354e8e54d43a88a4aab2b53d4399cfc4b98e29dbe113112849337c8f5d8bb2656b5b02c8cf2b20d9a638a34456acf1565296a2db211be939b495a7e51d3f56e76b0d751a2232b2cccb66846d965ac1) (k 8 17 0x8ae65711324aa352114353d3fab9436d29e95966cd24e8d850a5c89294b34557614a8aa6511638a4a34aad745d93346df425cce5ddcc6d60afc4f9425e90a29cbf4acb35d8bd256bb519714856d4f56ac91965191e6f9765f8a9a7b4326693a86bf14399d3d2e25c6692e93ad429e664392ed0a4ebb14755c9b49d465daee4b89b9eb7d665c44729ebb971a1d944d97e4b96b0b0bf26cd74ae423369250ee333608c71be63cad0b19b331491ae56599965fc9d9e59d634cd4317325ea65aad69dd3c6b9929b2ca4cebe9dcac49cdfcc92bb8a42a4e34958ce649aecf29e65850abb6595937830da90abaa4cf49e89ed955557499d26566b92b58ecf479f8bb20c46993672fccb266d72ba5ed0e2b2d)))
(br 99 (br 145 (k 7 14 0x292b332d2d326519be9995b2ac94946cbb195b556e28313b4b56653a16659052d465cb465af6e20f64da168d32d2daaa4455a16286a7a8cc12dd3638251d74df335970f15552482a5eb3d6cacca4a4aab0bae8ab20acb284559973b2f6de42e5a2a294b2c286a2a342d9a2cdbf2b15651a92508ab454a1659154ce5a5eb5c4da92354939d848a0d056592f42c8d509155bca7cce5a3552f28d7abb) (br 130 (k 7 18 0xa9b26d092d2bd49ae8b1a66b7aa7774fc88e4ce64452d4f64e2d4a52dc7966cac2fe569b09395d6c264a5222b3222cf56c4693296b0656ab0cd25ac10cd59adf3f166509264dd6e573b09326cdf286b69f859afd5b99853936a556c2665a264d588926b395aec5d92b4cca34d90627f492ed3b2bd6656ca33057e6bc6c26495126a9a951bad895294995c5552ed664b582cb) (k 8 17 0x334489764b90bad8684ce5acad1b05aa4d11859369135d822ed714ce2a256a4aaea788393a8699a768d0a3498b32ad6d3b9f4ad9668ab36aabf27e51c3f982d0d6424eeebf2d4294b3bb9336095f51d219faae562ee60a35334fc97a989ecae8608d2ae7e9ecae768a9152fc5997e6ba2b3317e2994e1ec899f846927772d5672b5d8bf2eca12aca1a5c49d7e5a92e539ae25d3655b049597361cbf2d4972aeeeb327a99a86a9c5459b3e16454d727e8aa848365cb42fcbb2ae168d996264d520cbb2aca1b2eb650c9b4b92b54d4324266c6c56e868db2e7e29257a5b0b46ccb6090b46d9f0f))) (br 94 (k 7 14 0x9748d1512d43c97c8d7610656a565dc8d2d59b7c509238792d1432343d76cb1928794232cb34ad0b25c63cbb5d4a525ea22ee2a4ae17230bb4ad2991c3dbea32fc48d468d91b5989b2ac91a36a326e4ae46b34557e5b976af) (br 74 (k 6 14 0xa3095b7d47232763d93648848abe568d9923264628eb1c15236facc87942918ada472b5f8c148d3da493759c2c91a2a5992345546ab15e36922324fa9e8a1a170f25687c8d9a60b2c6093d2356ad7) (br 144 (k 7 14 0x9daed0b46f26bf216df32c26eaaa1ebf5d95637cab2be166b953325975b1973f1335d9ae8daa66fddc5a95625d1b2bc25e6685cb57e6484995eadccd3f54c5fc2eaa12e5195e67a8f3354d3b9b8cf5b857cdcc9112a495f052664f5a19ba5f2d26e96cec4ba4f0b46d761e4c92ad9659c59d3fa3a7ab2cac15abb32e770525dbeb3) (k 8 18 0x10fbba366595e342bf5d96ec106d42d5d46ccb2bd822ba30462bf5de4cd737c659222fd765a95e6b9bf5b17643cc965cfc304999829daed7e6b9052ad0f658bf8dcd44b5455da4e6696a28e9ba87275155158c93ccd462b4cd2255e126bb33448abd1b24e57a36a323745ae899a7a9babd3b15eb1a665196b2d48cda0cdaaaef3350c578afaacad1b2a2b1aaea1cdcabc8e6a2ecaf514a34ed4342cabcccb1a864ceb70568499a5ea193385cb45dc8e922ec5195e60c141f5225195ac9236ab6589ba353d1ac419230511ac92e2369659aad4216a34450628d1ba391e258bf2acb556b359e332aea932b19a978a725b2b1b4abd251b2309fa6aa4aee7616c838d85dd44ad56e470523696a5dbeb3))))))
(br 149
(br 101 (br 130 (k 8 17 0x292aaaf2368fa625114ea5aa509d6352d5a54a7b48cae9414e96d96b044ed7f53d5346ebac6ada19a3a9431b5ad6143e82aaa2213b9d1568dd7445d9aad18f7d5569266d772ed532baa0a96a4c6d2f9ad6c6d849956348f29d1496395e9519ab159949554b0d06b6224a5c455525b21071a0a2296aaa9d255836509ac0d5ecf0ab639b22c288b1c93a8d662ec7f31f421b251a94bb0bb59b1eee575614d45d98e52c6ed22ec938b38da5ec7ad91736d9f3d) (br 106 (k 5 10 0x17d287554d40f68abe8b1486ab0f194146bd87a42a0a6eb0961aa9e428d2187a932d) (br 158 (k 7 14 0x5955f5851130a558892b49a8da3d95aa11569fb496324d53ad99e31d674127ea595e818d988a5e27d17254bd33d433715aa4911508a150d61b4943446ee2875f595115645ea42799f99e59cb413aa51e5be2950b29d463f89f4855e27d215d8af2ecf66795d2b52117a90aed66c9) (br 150 (br 178 (k 6 9 0x31343312dadac5593a449431121455b046790a889826cdb460cdb52ccd30771b98a51b4c16c97b61) (br 108 (k 4 7 0x142cd146b69e54b2232145c2654a3d982db) (k 7 19 0xc12ba145519836728a3cd64a0b34dbb093f4edbe56537bfa2216385334db5168654d455676a2c3414fd434475218db0d045855dd694b434dd45ce93f54d434dd4527ea2df459af6da30aaea8c792c4db08b71185519b71156521aa8db486930b))) (k 8 19 0x10f324a15e432495c2a420db854855a2468d99e56a85419ae747d21e312a11e68a306838d10a56844a36c497448976ad2168abd16736ed62f63646d119adf4caab22b2a12ad7a9a8ad2f75ac6a8223745bed245194b5ed846489552456f12b8a366d2b4ba5242a304ad3a96b6251bbe923224b35e92919f0f48e6b6d2fa3c9b25f569a2942214c12db451f68264d9428cdb16e1e9b90f586820f571236b0acb4155afa174755e49921f613c98512a3895b791b2add859243c9921f695f5419ad744aa42c496b624c1ae89a484b340d5a1b6acc2cd9546c22b456c455d9ad545055555943918ad4451b508f2cd))))) (k 7 14 0x31cdf1b69bd4d0324c4f4d54b62228c82a8b0350e3626f3d948829aaa2c0d2d24cab36cdb3f15abba226a935414e231cdfad92f2749f37d039b93f37d2a8911b28cbb5f85dd152d4690336cbb8291128c9ac0d0b36d6ac125a81a0a6a8a34b5356f9565452942e8626ad92f4d54165f2315b29db629253a8e06cf))
(k 7 17 0x29e2a2c3173652913e589ab1522b6911a4bb046ac8c2c62a9098291ded362ae8aa7b291831718321a584fa865395a4186b5eb7c9d17d88ad459d36c1adc0c4b440d431520d0517b236fa1e2649f255b243d82cb2ac81a1f0b0b724c8d42e22658a325b05485aa27a8a96f33142a2a2b235e97ebb))))))
  · exact (br 130
(br 131
(br 108 (k 8 16 0xbf4cc7350c6395e5b92b5fa42a318e6fa4c45e369381469fa0d2cc949c5b99a64cde421b4955756f296a6a8e15f672de832147d174453d27a8bc6e56cb2424862e2baaad2d4d95c8c9585bcae6631e7e88a2a4ce2f130b1a869fd855116764d3d50e56bf93d5e6c6534c1aa8bf264c148d04c28df5e69aacaab11938a6a7a294a7aa9932747e2a4acb0aa25c96a5fcf4a092264c563616a8dd2d4d2ab3f257272baa893a66cdc2654d4fa562fd0642db) (br 111 (k 8 17 0x89a36ab99650a7ca0a4288a44d72b499a968da42454c133521b8ac628298cceaa6b95b89090a65226b8ea7912146d3eb1a8e3395a6b8cd5744cd1b154cd576cacea23214484fc5459ad465b02aba23212c95133515574306ba8934890d1cd73cde46591559ae246eceae898c4d1b49e7e28d2346ccb2cd8e13eaac9d132631519656c6db646ccb909472c29135cf24845995adb44da44cd139ba46196ad2bca33796555d112bc7a198af238ad2883699a48acc4f922af29cb61665395b3b55c5994f11246af4b86099a46922b311aa719666ab4b24549d50891a268d9b6912434735cf359098c9d13455b64da4a8ba4299a3691891c8596c9) (br 102 (k 7 12 0x16691cd52511736d134f8db48c5492a2a89cfc5989988a2b331474c9334d49ad36b2c4a2a495274cd632b347a8c6c8896e5fa3e6591147ccb1b68896e5fa3e65a65890cb4cde4b232cb7146cf2fd1321) (k 8 18 0x52d2b48c88a3e59a5c1d4b795a3e2bb415866a5753548ea2575515048d2b64a17e9f35cad23f474ae431b16d55db625690a4adb2de373f1215fccc36e4219721ae92156afb2702e64e4ba369fa26b4a7c9da3ec9245b65b888a3edb44dae2457e32cbf011acbaea64b56d96e5fa7c5912e8da26d72445d60c542ac2b64293b2cb70b32ad1b44afc48c5582af15150535ae8aecad3a5756927cab5aa462b2db48d221136bad428d236ba7428dae9127b631825acae362452b27c95aacb1a571b998913046595e8f9ae3a922792f2989ae3a92369126126db58d332cd1b8fa22146d71649f65a6451a369994d29a99d765625daeb9909553046bae2aa9a4b0ab29122644d3346d8d4fa6425cfa408a36bae62ac7))))
(br 137
(br 152 (k 8 14 0xb49326b9929ecfd511696667e3c84c8df5ad33a6d453b03132264c92e56ab4c3c959512249945e061330331e7e2eab495b039989d534ad6fb0452e222d69a2d6860b5b48f236d0364ab3652d240eb23c93236d1764cccb48f24c992ac836ad28932479b8cf440d44326666baa3496f8b2d353f50d5718f515261f2d1920f29fcf44d2349a9029d5f52d4c8691695065aa8e1431cdb9916a63a545d98f71c486fa5f7325a9b2feea274b8862409732d609ab15) (br 136 (k 8 15 0x135675655659117ed2cf44d71a26a9a4689a97da4ccd3a5a848ccd8226b334bdb252492cfd9a26a3369333a5b7cc2ab29e93d4c8b35a51245d9211ac293f9eb1c4d5599fb22b4ada60b6db23652566cb4669b209d226f26ccd6d2332cd366dab2ab247d2f1bf354cd6da886fd94c2ad7514ce5a30a9ad45814b67a2c695b349d5a6931b1a51b4c79eb1a46a9a2376d5f4adcf5551534be7b356c8a4aaa56ccf9eb1a266a9de69b514e8aaab29d234ad17999a5646aa74d608b1d3cb1995992b52b26aa8da4bcad2a4aa2993659a19b795a454ef34d595594f56a5a599324cd0892e6ca664c9a8e14accf65b03) (br 164 (k 8 15 0x31cdf2d6ab9bf3d081a645d9e90f92d445989eb3d512eccb36e068792f1ae95c6c4952f99aa30f2758e0b3cf98eabad230cf46484e2d93b33545bf2d27e18f4724a9ad8d2b8d82b6e216ec695ccc639b71f091abac0d8e4a226e351968c71972b26667cd4812ae6f996db2672d8792f46d5112b99a3ea8cb606cd032ca353c9b126ea4bd32a521f231be97639354a8a72ec52a7f1b32db64bd1b2d29fa5e6acf606d9) (br 160 (k 8 18 0x1855952509dd753a2ccc2ada92b1e5a12edb2cc2cd32c75a85911f254c296a245a9c59d313912e525196aba7779608cc93a9966c6c97a6a5c4952cc55d26c72853599933a5899595595a67e615252d33d33cb8a7b335965adf12d51d550b99eab6aad7496d9d716391b50c99a5adf2366bb2db6565790cb2e4a14cb3b3d9a9559fc544dc5cc95b632d2d9aa560c1c2af369164aea6496ae58e22b79574b94ac3c4c88a9746d5a55b264d51be973225caf2c16384bedaa7b0ac79f863c6c9fcbe561966ab1d3f50e2e2668ba5adf50c6f98e5fc6c95b2db6d9) (br 180 (k 7 12 0x2369191b58d3381a7e95ae33d5342fe6ba575d9e93d36899ced3fccae32d0cb534df3d95d37c894faa73514d97a4629ec3e154d9693f1b54d5c67a4bc969339ec6c13b8dbcb22bedd440d3bbcd366b51) (br 184 (k 6 9 0x13d494979739aa7aaba4b792ea92b249ea6abab64a88aaccd238a88fd35751b2ae9bf431729f9a96b55d755365a4b64b59) (k 8 17 0x103bf9ae87cb4a6cd55518266c94ae99a16a66bb240d1744cb54dc282651796e17222249592840d235d2546d2d67a24abed75993ce248aa1e47d6a164a16455581b2413faea6a991925d9e8c2ada60b1d3536e5ad9206659236c88dd74c0e154da88a9cf54d0a8b1cdb9ec7d3f27a666ab3318f238a854d7764532ce95a454d9b6b0b1b22aaed0c9faa28aada2d55b75266a7abb4d9a84fdfd2b324ad1ae95d742ef1b55ebb3d12b4f6baea9b4ba9326a95b992373596857636b504d234ad8db045358e1af5d6fb332d92d64a6a4625ea5c0cc736c53e065fcdd23a88a193ebbd748da668aaeb8d0fb6d2674d11b66860b365e0b6ea368fa46d2f4e975d684eb04cdc68b9b631bbe865ddcc6913534be9b519a867b0a30c0c5366a91c54d91353651722ac29b3034cd324cd036169b519e8c15d4ab99751236cd43e4b79)))))))
(br 146
(br 102 (br 76 (k 6 14 0x9f051b04a54fe8e4fc87c9eb629e66304a58fb6c4f92b23ca747db6bb2dc6591f52a7e4bb1c4cd1b4ad1731d7628ca530556bf10f4ad8f23) (br 60 (k 5 11 0x8d9b6638ada8f1ba0aaea89be87a67791758daba53ea26f8389135d5c65a4acbb36e6759) (br 172 (k 7 13 0x123baabb1b0c248c84a6a472d08128491b99715569eb08bb37ca132d5a48533133a6a472d1546729aadc6cc195964165661659e918a48da5a908a12ca8239051b2caf46d2b9089f37c90b6e6646d21a8847accdf15acb2ee5a89) (k 8 17 0x6d1665d93b659b7215046dd84599962cc8347ccba792d43ec22cca336ccb3b88d997215d52d5688da5a8d23683244a1958cf45d2317eb30b348d4688b1c4cd0f5faec3b95a50b6c4cd2d59a86df246cb2484902ccacbf469848110230ab4a10df2fd6649976910c848a8e87d3c90aea96ab4ada66aab2ab2cac99a4296afc522465d996c736c5d95ab31c83e8a637accbb166df21e90b2c8da7ea8b6d1245d2333c8d95e51a6646d9eb3166df166a8b2c9fab6db34d2490a66aeaeaa88598af5d9b656d972115b64d7790d0561236a1a9299a43514495749d614cc6d9be99d445363687d24d379)))) (br 96 (k 8 19 0x4ac90a24a8a6613644a06435d5f4a8912aed3498a6690921b6a56b08d2b1b2144b3a6069a0674091321586ba22499d74d28d2caad1222d42ec935593502342b88df25edaa6c858116b1b5686d4a8356bb211791c6439d1a95e471ae95dcec6c95c9caedf4388b290ae21650231cbb48cb465a5a6ad34f209ba8288b52bb5c52b36c844ad358da4e056435d012536bbc86bb9d5f4369ab4d2ca0abaaad16d59642b89336fcb51359199564d59093f4cd51486ba13fa891aa084dacc6c2d49b0f09b21a692196a643a912242bb25d2725432e42b0d751a0cb90ac35d15d2ec97908622ccb47ab9) (br 90 (k 7 13 0xb34ad3f25cd70814cafc5f97636a62a1a669599e91c3c3c9725d44ee3699aa35d11aaec850f161ae8621364240cb53243c2e69b21888995bb1c6d8bb59a42153968f2db1279dab64c666bb0bb35d5b3cc6c96c8eb2484a11234b4cfa9aeeb2a83591c82cd75276046bcb49234896a229db6d232ed92df) (k 8 15 0x2ec4d5bf3311ba48a13c932c718f2718e5dc3c2ccdb5646d9667911748e366ba45762924b97648c974cc6c2ccbb5c53bacc9c9d84ba9a91d663687871262814c9e429ac09771ba491b3c9b58e1b66d1245352358cd73ca34612b4599024fa7e8924699d2452902c96fcb44accb1662cd966b8936dc6d7615d4694aa6a64aed24b914d25d31468566ba5d1264b9f48d5c88dc49311c5322ba3eadb5b5dd31bc9e41324d1e42da68793ea5a5512b26d329d856ccfa49323cd74978d89b2fc46e5b49564795da458e1769994d4b4c3490e5790bb56ccb1771b36cda892924495451976c90bb554126b35daaa89256b257444db6f236c9520592791595d912224f2648aca4cbb2bcc98da45bf21))))
(br 143
(br 141 (br 153 (k 6 12 0x58e6ac736d2b176a9a56242a9aec6dccd90af6a9d8c56d76ac99b2b6399e2b5b76d18e31d7631d662ec2dd764bb1ed26d99f49) (k 8 19 0x21cab2cc81936599534868e486c630656c72dc6692e60966bf083639b681982d712e3094b50db28a890a5a6b8d995b1e062b667d25891e4d92646166921255834f1224eaa28a8891e59a6c84fa0c7324d4318e525215dacc954c84cacda30ad35db77350c6e1b64a9cc1b576831768a9826695eb31826c95f43228c7334d90f28a92e4e99a608ee14a41a2a4f92e5f96260d4d8e49a8631cbb5992a99298836453d18266976304cd274bb20cb92b5b7531b74330d04585ad1b585969871b25ca5b619a85362b59324d99e896d85854f4c3ac335b48c736c7156479364b90c4616b26c964638832e6562b66b991b26d256824d5594f622332acb1c60b6cc8ac335a88609d50c52d6e4814c8f2648c16c9643c8c16c993a90f26c9c45d9ae67ae466b725c9b264e4642b5)) (br 129 (k 8 16 0x16b45c8bad65db04ad354b287b2d69a2b84bccd6145d3e5885da962cc77558794b53695a665e29c27595538795aa668ba6ca6acc9593eab608bb18ca4ccd4f1b3176ab1c5a93307bac992b545d6e4787b52c4b4ac5a95aab60895abcc16ab3c56d2b63af64f5155d5b22b6423665e10655b1c41acc8f17658adcd70a4a872d485239589d176d99e95aa70d9539bc132c74e99a29db27db586d2428a8b19ae79968dac7132539b29d0d73788f1e47553b0495a869ab369e2623055a22ac73667b6b0f2639826cd8466c965c99e98a7b5750e2ecb16a13e4d956b5ad4a1c5c4f99e4895a559764dad6a1ccd8253cb09b266a9c66c5d96db) (k 8 15 0x4458ebb48c4f622a1b6c6599e8b84ae46cb639b6176c715358c53c8d8ecb15348d9717286db6ccb4444c124d8e998d913799a2e53b04a3cac6a9335ba223551195b1cd75d899176c716f6395e5dcac9598ecd33d661269f58cb312b4991753d57a996653ec6c72a659ac6af659571668baeca58e6c717663c4460a3cad126318e655906cb6dc845798e12b2de9a889aac733543598c7305436792b2cc365aa5bb1d761265984eeab4d33666c150cad6d8c74842a649b1c9f2cd762752d6099a9919a6c9f49595a3356649a86a761d97272f693ac654d3545d7631c282c7a982bc834f93d63d4c938bb2caba5a862bcc732459a6a3062e354b763aecab33e662ed5518ea7a67534d455d96a19ab17919732e73362c1b58e5d99b75275512d69db06938b5a996619a98ab35524666c11828f50c29cab63b2db715)))
(br 149 (br 153 (k 0 0 0x0) (br 101 (k 8 17 0x11b43d030aea966da4f414f51145d1229f1b2229aa931757406a4ca4d43a0b069ac3d035294f45cf614f3d43e46d90a5d352746e22576c22ba1d56d309331b14d2751b4996551a870fa0a62c12368b8a745c60a65598891157692112ae932a494d6cc6c52982adc3e82cd0994454a60a4645c6cd04538acb062f615b531b29036794f0d9676831b45d590cf8bd2531a391b222b494b50e46d91328894f039ecb4638b7a970f4ed8231cd90b2449b2cd07146f3a3671246daa59547a6d74fa294b333cc11766a98e6c9bcc2a92aab1b4da08c12b65352d9189d25582d90e260a9a7913a4a95ac9538c148d4d11b40cf216652b1d3a58d1b5d93b43d821129d61c8d46cc166d6c989594b59d4c54924a7666d1d3321) (k 6 9 0x182aea5a6cc3c2ed47a69aa2acbb97c842968ba8db24452d36d82296a3638db31d771b0d9304b6a7b2d8892d918aed34d59084dad56b53c992ee3703))) (br 141 (k 0 0 0x0) (br 158 (k 5 8 0xa89118b91596c0cdb0d92d6068ac8c50d3b36cd58a8a1cb53f888a5976639aaa1cb64731) (br 161 (k 6 13 0x2631722aac95aa6a92888b55f4a896a8aa74ad5348ac46620daccae2a4cc51196c0cab48c1464bad4c18a881cc62edb) (k 8 17 0x1bf2121f172424094b4f92d43e2f3722e9ba235313190890ced5363aec2bb37968ab9964b5bf318a935565112a2ac915b0cb4ad15933d4796a2a37ea3318b8895749d30b2d2b452e5a56aae4e93ba6cc64303065cc5118b898b05118aa42db15181a422074d5f56d1b48d4b537989514fca8c5ca8a7f218ac8c6389aa7f3b31d765592145c37e428bcc64645d59444226daae95b2116a4853a8891a564b548511a695b31818c132c98a1e90c45b75b18529b612b60640d23584bf4a89095b034f917485b609d91a2eb6d446fa2f212824ec56635503e93a569ab2145c6ac54306da4695b11534a8a2aa3cb44865a4695aab92d8892144523a6cc60652d032071148d0f20687c5c8b94d2b6424849f243179692d8acc5965582752d98c5c9bc85b74f10336e429a8b6b3b2188a5e91a5a4845ad57356a2a3cb66349)))))))))
(br 138
(br 131
(br 100 (k 8 14 0x11744cc6a961c525349575bd273b88d1b50a2741fcf531888a99671b8fb6cb70854451f6da4228d338bb5c51a368b9422d41dd6aa326cbd2fdb615344d2e243631329bcfd4627ea314e4edb4cd4e5b9136b82c69da8d1353b6c9f46cb71465bc5d96d90776596aaf11390a3614e9b95f216591b4ce2e2bf0b4dc51aa653a1689b2d1b5e89f226a19434d89b58cfe4392e67ad49f93a42d114ed72a32629b85b9dae616d9688a9c6c97311c9b4dd9645e76a503fd4c694ed0b5192e65af5b6df) (br 107 (k 6 10 0x1174d4a0a26858c725db6bf2364a4591e4b96da164a54b5a4d94dad451a1699a360de5fa24a7a4a4923769282a7a666917f292522cad58eab) (br 72 (k 7 13 0x1464db7c534bd6db64cd4cd0b1be60accaf2dc46cbd26db68b889946675451b6390b2cd5e0afaea35822cd9abf0b74f97e5557163a2e5ea849d91126c9312159a6a6d9e6f22c68db6d211b679b48aad3463a349d33652b5) (br 79 (br 101 (k 5 8 0x31ca9abccd11a24aa346d9a5794b46ca363966ab) (br 111 (k 6 16 0x2428d5344995e6ccf449a749da224c9214cdb35509707c3d0cc4714439d6d432865b16a66994ada866f2428d6da2737216a1) (br 99 (k 6 11 0x7324d434cd1b44c9b14a8987d4f51f3648da0afc4da36a10a12f626ab16a1425ec4d564985f92f0b519513048992694ad4ab28db755) (k 7 19 0x22639936a596350e4e24d134b955275272965317d4651d638dad42656a1b2498ee38892349365cad51ac10a346d6a92b3428cbd8d8a32f51b8593625cc16dafc1fc9d335b6a728428d136daac4a4b92376927649cdd6a25d2746d565f99ab32bcb7)))) (k 5 14 0x668a0a773f58d1b2768fd2d6a4ed4b9b97edb2bc6db3c505b6999428db7c5597acb)))))
(br 137
(br 95
(k 8 18 0x1434bd1b1295a99a60a7c364da2aa60d65314092f46d2a46c8daa260a148d934505478da4c35eb294cb46a8d760b66ba3045fcd796c6cd512d42a3f2f4a70a43c732455535c46d3e6ba8c6aaeef625eaea64a32ead5132498e651956c125e6a96496982d9b893118296d65793648dca66ac725a31c15eaea3a6e2ed1b51d8e5b17663c7c4dd766696a63a4ea631d1f4b66ab3129aba660a742aee5ea18998dabb928aea6abb8d8968bac129c8523653a4d2e4be1e30460a4a971aea3c6c8da4abb43d6a21e96a5e9946c4c532bcb0442a2496ca58e25cc743c5db048f50d1b6cb6cce99aa68894ecc99284499325428555765a99a63c963e3351f5b89ea64796a8d56cc84948d546db2bd)
(br 158
(k 8 16 0x47d315a55d5452111b989315a86cb2cd590d2c28e991648d93a895658e26a991e59a36d216c9315751f23f214d4d95a863cd5710cd3566ab8a7d43410b51e499c49b2ae9894946da04626a66aa4abd10336daeb1d744c9ab3fac86fafe6aa4b59626e22bab8d66d22b35d2c7531be659437118e6dae325a88ae9aeb8b1cc69aeb8b6e832d096b7d1255ef25aa821be5aa9b515c935506d236db26a85ad3e5aaaa6b976df32cd590cdc6f9960a1b8b269aa7e90a458e08ea5b1d212f4815d8bd1466ab1daf2308fad4d91be5da4b716d9662d5519f8df2d465b6642c9)
(br 167 (k 8 18 0x46d37252bd4d464a47212ae8da8e9b992b32b24ea4303242b4a52cd0b340d1a55b04d9090d052948e4a6a941978a9a46b3a7f595a4496bb294849fa4341aa8206ab593646aaab795a521c68ac959536baa9a6b2d12d92a365b982b5bf8b4d044952f5d8a14952323b8896d0496a429ad452524b298786aa870f21e8dd068ec727e4aa6a58cd927e59a426ca075557d6a3650313eaa9463dad641936972866e2b2b4a52a0a7d6317354ca120c5b6397a9aa7ebb96851b269158c5e8832d4a166447639374d4c759aee46574a6a829bc8490d4ca8a533509f54d7665af45466aa6aaaa1a5a99c0e1e2dacea9b21242bd12daca430364b7c14b41b1d3f2cd03aaac6a39032cd92cf) (br 77 (br 103 (k 5 13 0x910c7255216fa86929970f51c63a8cb31b65bb2436cc74861ec1) (k 8 16 0x53c0c9d304bb1429a98281a7c29d76bd24a4c84cc6d2531ab713e48b0427d825b93b555a84c525a0ad241d1c4693e41ad3555585b11a4192e5aaec5356a9f1425a89992a465a2aa5192a9125e53a4a4b9425aaee4629ac10972865ea329acbadca089998d0c4987d19c731b51a50b2c25b51505215caf244a532587b1c878a10c94b6e637a6f3f4f89f32464a06420b7978d24f96246c3ca121eb521e4fcb45b58d4688196a9ac9818265764192220eaab525caa834a5ebb468028b37f6356a2d5064bcb4b9a76ad9354bd25a9931a1a670f638c72dc9759b7c09d4193f551824ca6f475a9332749736433932b54dc83558912d65a0b9364795a8fa4ca66c107f25d828f26eab90e4b88d52962df18e2bb2c65a5a5ec961e2650312d5a97252b7cba90a5eb6592db)) (br 68 (br 194 (k 6 14 0x305ad634d94b4cd135beb1a668ba0db366fa5ea145d306ba3051a6a9f42ad966a9bc2e2aacb523638ab48d9664a646d8bd19cbb20e5a20e4631260ab75126f291b64ad05218792d2f592df) (br 203 (k 7 14 0x96b7d3325b5d1294861e50935505294866e18e59a43412429991903365937928290f0494a43b5246968a1a0ea448d294852d6f92199921a0e4436e1e2ed0f282d7968df9b9891be855046f26593310bb2348332cab51c5dc8c9699b0f63896a1e8db1d7a909b725) (k 8 16 0xdf46d2f2ae8da5e9917abee2455a1ec135431c8335d562654231ac7484bd9194d878bd64de4559219197d5368264ed4193316f9319993548683911766d8991b7416594d4fd0f5452150490c8dbf550c1356ba4bcd546e662ecc12c5bf6d242409765597a0c14ccb52343ccd46d8e1970f325b7250a6aad0f63a5a6686ac0c952ac87a5ac72ecb336e660914b4cd659ab41378a0a6698a430f2425eb242f4b398adb2d18e5e967236f88d274cd4b4ae92a599b6b4a6b6d4c5321966397b0f1716397a9fcb46397a9fc8cc992ea436e6648d2d18e589c485304d56f92d165314d455a553243cc948d2d929791b73327e9bb7c6dd046d8c765c96e7bb))) (br 50 (k 8 16 0xd94b682b4ab298862c736c46cc75a9be6b4d5989b45592631ccfa99314a5b69fa042a2acae34d6357dbca63350cd6fa9a5b5915e5966ac8448d292c8d5368c13551b9a88dad4b4992df26294daeda0b963a74db40d554d49aca521ce830682d09be8dc688d4d45fd71a0a6240a64a89642d2afcd53f36cb31b68298ae4555beb5902599b6a0ca4d99699b851be29ac6de66a40979b88cb356422053548662624d52a2acad2919936d1294ee758d2d26e5695c9b294cb490b370b97) (k 8 16 0x4fa4ca310f326429a84bd9b539bf0f1464f9bec98197acb2ac3253e5e8bd6f92ebb13e32cbb818bb3657ad7133546aaabb1a439ae18db3a7d7f51c8735c29b55635bea75a89f2647b0993394a6ca3d4721cd70596fa9ccb6494721cd732e1e4943990ec132c6bc6d56db10f37ccd6d8cb3551b81b3c6693a51cd718569554cf5592546cdf1268f8e681956c11834b5a95516ab95a4d94a425c6f519966d9065a956270b5556a69f96cbfb1a5a469b8aaa6b8beaed5535d6a419693148497ca61e43e46c7)))))))
(br 143
(br 109 (k 8 17 0x14128347143b5a664ce835518e539b2a0a0c53a6649a06bb24a88b5c60a3629d4145d96156bb304cd928cd364de2ec9b35c913c91b61ca745d2541cb4266ab5d93345e07371726c96b5a4535324e93e9390e59aeca5d1c2e50aa5b5e364b4c3a665de64a9aceafc6e4a2aa9d5451b8882349d4f8f2489af5913e6bae45352d4fb6582b5112b486725a8da14614c92546cf248892a5e8da64595a8992daa6a83594b5824442769f99976c146db2bf09f2ce361664f64a9924a8f2a24ec4492a671b5d91b32e0646db2c9) (k 8 16 0x19b33122af5f82de469163a8e4f992b335c908a6a7a66c866636897a6b335986aa23338b89dccd171b6962d4ab2fc5d57e5596a4e8d52dd1796ccd8e31dae12e354c18bafca58cca64b99292d2749b5b9aac72f646bb2a62f62e1771708ba8353a5b06a1b1cbd5093550d561554186ca0d762451a5594b6bb1c0ab5758d76b34d4bd91859a46bb2bd92cb25aa58a0ad2a5d1d632dc6658e2b6bfc294b4093ebb324cf29664b2ea64cd7a133b0aa32d28e3225cb1ccb5d9af419ac6ca5956609aa8d860a36b535a208915899b2d16e609ab2363992174cd4857625ab5274932ecc10bbaca42d51931b6b92d48cc924626d5664a9c9699291d3c6259f3664664c5d9703))
(br 146
(br 109 (k 8 16 0x35ccd13ec12ec4ba8e419ae112ddb2e974f576106894a5bf371664dabe6b8b326ca74989e936939b8d756453a4d0a14e59dcd3726e9b2373d9d93d26cb94a440ac290d5622b504d906b5337324f5762ecd728e6b8b335d375de64a6afa98d742149eaecc7c4b72812f5722ac28f734f53e5d936b319a60b2c4f6c62ecc199b5eb32d1826397a2520f2b52acbdbc8c15cb2e772225ea24439464b9be4b5829b9b855b34c7304c1a6ea30cd214c1add8d9626daf0f1ae87a5a13294a4c3790a94cec94c44205674c8db2d5d84aa4240a649da2379157429829da23295a8546aaa0a1e4cd4396a64aaa1ea0ca58ebf04191a47a6e44a8c9b0fea73c92d16d112f52e224aa234892549baf49727d0a1e48522442afd3d5d8b329c8895d2065a7710a3ba222341d5765a9b22296cf56ac9) (br 144 (k 6 11 0x64abebf35cc718f410b1d65792f3555f8b32fcbb648b195f3d1734d336822bcbb172c733cd787c2c5154153e1e2f53d6482ee82c99db2c5e55516aaaa657e2ed92192a3b135d5566f33) (br 139 (k 7 14 0x7b2f49b1ae6497b3b26e051b7d07551bed79193f56d4f4b54159ccd16288a8266a9f438782f53da185ea8ca19195edf64b2c28dc3635ab5fd6391992b315b4b5674feae12dacafcc94dd2326f3117e6b98f419d8c94dca798e5ec8d96bb17627e9daec9da9f639185ea532364989196a38fe609636bd64c69926bcc561968bf2ed6327a3e99a9519bc112dac97e66e66831b) (br 94 (k 7 19 0x2772d4fd1b16e53c8d0f0649232343d9699a168d84794f5327d761772d1772359885996599e4659766746ef6177234cd0b12eb3b89432cd0f25b0b46ece26e91b2cbb2cd1b9fb7c659595db5cbf0b8a7f2325cc96fabc5f9331766bc8d552feb22fef248d3f9491b42d2318572c7) (br 99 (k 8 16 0x42d1b48c9da5a88d9ca0a2375095a0aa288b34969964b4cbb0a62a89314ed024a8a8eb48124695054d7e65a465b71449614c4813324b6e289248ccb8361197532825adc48dd45112c9512aa87b2d3baee24a890f4a8b5408a9c3cccaed55183714fd12605514c6ba1029957472236aad44b50895cd61b3aea9ed05112cde496a46a095523699cb46bc8d02112bb1034735cda555234a8a6d5417f0ba99af2d32c489766bc8d33b885cee246efe6bcb44f5ae5457723aed6454e1e6b92343d2a1ad3d25502276599768da476725b5928f322cc50a8cb14bd3d9f8a896b2d48d0faeae4aa95591a1e1aeaaafc32dae5dc8d0fae92357d4743e7f29) (k 7 16 0xa1968cd559924a686cb4cd1b12e5f96a9f8acb7c64afd0233ccb4fcc94a8bb32c5d93e4cafd3f32732197554fc9f3271e48c668815dafcc932ef6091de491d642ae3f5da4e5192d60a657e6799753326e217723324c12ac2bd764c992bf33c8db7ece137326a616d572bd3b5faec5fb044c559968912ecb95652991b7ebab3))))))
(br 158 (k 7 15 0x324649035c481487124916a819748d96e979966fd842e4a52d4a19697e64c445fb544fd35484bcc0cdb5d92f4b9414e8bb25c9d5c85396f03b4992485414bdb219285c452f5a8486762e6b665c0d3315158607232edbf37) (br 161 (k 7 12 0x2cea59291e4b958c0c91c5cbd16a60b6c43d826c9234bdbe891b6652fc9685ec3d374b4c96591b55a661355ad2c518bd58a973743ca5cb60615665b1c58ab2a5c0e1631c96a5e88ad45a97e96b05b731) (br 167 (k 7 15 0x32c9f97a8bc8d330c1a8eee4475a6a97735642a59992d4c158c0d0b0df2ee76558aea5acb51a6645ca34ce364451b11b8bae2a3a6aaca9690ddc4b6eaaca9690a7c90efc6fa3660ac606297034861731) (k 8 18 0x1b6b522e9d9565d921858b5305b642c8dcecc77312d4fdbe8bb06930a737d962d4a745db60775ab6d3531d178da8c5e9569f8c72f576908d54861627649a1e96b045ec45b7331be88888cfcdf4ed578785196e46d36576c2b529ccba5851a1edf2aea5b2d1b445924ec88d1d5152e5b03266b59034ccbb6f9298b844723293245ea5ad9aa9425a44e9b48d4b4bd988adc0ccb2ed0b182db2d48189527cdb4fe529a97acc9032f4db1e6d240d352f5b29bb08df30569364b5129324d9819b685a469bc290342cbb36cb51035193a5a84093f29365825d890963034ecbb6fa6ee6304889b6908de30ccd6b1b260c5c6d977410c1ac5218192f91a665db7d1252c1292e4cb36c0dbe60ac52f0b96097697996db22297b0a268ba4ec84ca36d0b2ed7f37))))))))
(br 146
(br 145
(k 0 0 0x0)
(br 144
(br 100
(k 8 13 0x21477444b733c5596e65abc1ed5e8f90a4f8bf4ad1f5cdb61675f658a6a7adba0913102bf146db87aec2952a2b4af21e9f10a958d9114b481898c3d057357d3715a5297a732168ba368310a53c4d9642c9e91a951dc9daee4b616bd45d460854494746c9152a7d1712242af57617a971cc3d91252aec4695a5c88d21912a31965391e4b8de2e44d4d9e4550752ca9228d125e94d27f2d28d725da1444e5a25a59594b942a761727d2348588ad5b6df)
(br 135
(br 92 (k 6 10 0xadb6d0b4ac95a3685e0c6da168ddcc559966dd8c4d8c735d762ecc12d5b753236b79964b65653d2b85a8c57692ab86fa359619d6669aa4a6351968a31b57b13) (br 164 (k 7 11 0xdb2fcd72ca31cc185dcc42ee69319e9f8a3b7aa32b0bb20db68594d596375b0b2b034d2df414b65656e3609ec730617631632bc96b055b33e162ec96b04cd6d8cf2835b8dd4c5dcc12374d95a8e535659fb222cacd2b4b1982b2d368219e60d4d4d5065b13) (k 8 19 0xaf21689cc53f30485a2651ccf26ea8adf2b54c95c2c54ccfb2a62a8c4e5a2ec9728cc7196af23689b351a2a653636a3a168bcb485a279136d453c94742c89a2ecb2be822a689a1755262334c1aa99da2a34469e428b816b467e7596abacadad06f214d33e56a985d98f4d33ccd8dcb4a6a8a97a576f29a98a9f0b145a6a9e9ba629fe955b2364fd3189a34a8a7ead95f41157595b5a09414456546de79216395a9ea3cb52f4fd312b6a9a16899b74113f4d6aa196ab8b68379d485b6ca9308d66b2caf2f454d1342e5a42f4a33acb2172da0e2732890cd2ed1342eae304ab1828d1e59642c536168dd1c98d465a4ae2255c60a6267b2d11bc8334c144d9642d0460ad52de48aab34ad1975d2a298cb7720cf4c6a2a388925ccf4c6172d14a4499a67b2f1299)))
(br 155
(k 6 11 0x2ec6da5c32e0f5d2b44ad3b45eb32d13b6d97e99a566586da769597665966b21076d96e992eccb2fef244b34226221465dae56a36d5956cb94ed2edf)
(br 95
(br 60 (k 7 15 0x645735e541131a6ada5e88d515125348d4f532355b5bc8bd23eaba644995e5ede6aa0758588ad68fac491b310e2eca634d166208bb35e63592265a0ee27de56d4f5594b682c714d5b46d97659912989032d29b55506b228e356775d5056d2ca3bd56f2c1) (br 36 (k 8 13 0x24cc7334c129a639956092b44d9ab1d246099a9911ba49120bf492250a51cd7988b328c89a57492659a33531578812b4ab115171bc5371abad2428ea325d1263575a499a9960cb429a6d8eec1176c733692236a4b34af29a66b065a4b496b0496b34bb4c8cd2bf33910aea9ac1a4944575276090a49d2224cdb42d2e4ad0b5190b57844d334ae92c15d94966842982338c2c725c89a564b51185a8c42aecacb353355) (br 164 (k 7 17 0x334264851334d4c58e668a6e35595d5832d2a6d1a2631ccd33cc196e94b1e6c33512262c729ac1226cd96e4425699b065a1832d5195e4b59b8711229ac72babaab2c13365b731445da4e5195e5353d4b58e18e5d8ce51984552659a67863c4d2bbbd042c6856052757461638c7398db42d2e42d465794d10244b04851857644d2b66d545052d668a688942a632d1458e39) (k 8 16 0x31ccd3042bd79668cd638cd2b58242d043d0bcd05a56691a51038b34ad0ad4995b9dde682504b52ec638c7a099b1fc4a645699aa08cd15b2ed7766adb4144d641846f1f42aa059a53466954854c58e4cc8113316a8b715b44af43656088526244a9ac705992e529c5d963a441c4414c58eb5089a694a67b34da9454490226b05320b53890a10b1ec1d3a8faa691a8598b1c29a8563a24b8895d34cf4c8a2ae289acb37332d19abc8cd579b65d8bcc4cdb6088d5355d089a1662bbcb453732c16e44af32cd223794cd5431ccf0dec13365a28aaa29a4494a67853d475358e85989832d25ac0aeaacd042579966d55322da9ed04b519b552f6f239))))
(br 90 (k 8 15 0x5053d182b6b3a3c86399b1f2bd11aa8790f355c3d658927a5bc71a698244eaa19b553063e88a644b92baa89746c6f98355a6895d3555c3a7aaeae4265891555c932e4b134d57408cf58e29aaed64b9264b760883a659a2aaa6a6359624a6aaa88ae5bf730af4443cd06b25e5115053212b5e6ab6d4f55d5c899c4d7c6694d638da37cc75986d946755941470bb8d358225c932448d0b4817659e36c36cb12c8822ea752366238b1c38b34c14c86b8bf4d1b463acccf14d2358e66a6565c48c7234c10b98ee46cc58e31d6660a8a23503593c82045f2ce9a4b9875c52f9f94f98b7cd733c428824fd4d4c52f468fac713e5c6566bb05732d) (br 85 (k 7 14 0x871269735ca6ada56842a92aeb6c97968972b56647d2b49d765b92b25aad67b045dabc1688956499214c1176794683ee25a90aa60d269a224991e67a1c45d97a3e8de892625069a46a644b94a5993235e629f9e44448d4fb065ac7199a68951c54a6092b14a9ea7e6795b896e4710c7132cf32cb3591418984fa834d8dd265acd) (br 65 (k 6 10 0x9735c519125d9724291b28d0b36d2edf0976fabc2cd324b99e4485d9b697429132ccdb2a8b336d133cb1c4b99e19e8d44895c4d1ba48cf32d32cd) (br 60 (k 6 11 0x25c4b88d599120ee974c97225d5d2ecd7989139fb1caf14d6e572ac8d74bb7c448246ea09240e86cab6d651a2568ddc932c1) (k 8 16 0x15db9d346d33c579be304cd27e59b9d2423a2460a644295e5d89b214af2ecdab929aa29816251237cbb225815055957463a8b89a48cd305322ec5d9b5735f09b899478da1647d0b149265231327d8e26c892644d94e8fa1459b3576678a32ec9b6b85dacca4c4c608c2d727a56a65b69712e0e2852c89714e5889b4ba145563897578b2a9a2cd3342cdba48529760897669491c86f95e66a5d12510cd4f8cd338c1184ea488912bcbb31cb219ecd1b427c9240b0512292c888233cbb44b05322ec6f87a428415db0426d825788f2bc875d9b57213edf22659936c72ec3bb6c3b936d74b96c6591225c89428aa21497224236b295a6447d3385a568bd25825654930499a26b9214899ae976f8cf32c89267590a0d8d5589d259a6f)))))))))
(k 8 18 0x8d182bf2f4a686de65322f51225c97ad5732d09ba4592aa95149d455544ab256a2aab56082e4d751c2f4a55c924daa8a845669a6667e8d1842055146b04234391b7995c4da262bb2cd02b50872bc9b214da1689f408810b36de651a509a4a6a7e6092e50a2436cbd42b265adf26665a8a11aaccdd499392b51ca533d3f1666099e4acccb6e9a2566dd36e3596246996b346b99e256c745cbd5d8c71513e837f1acea9b492551a3695ac111a2e5293269a56ad4544cf5c992b2cb494a92cd6d851a5ec1515754b4a4a52cd18266b6d9666489624b94a4a2a5a66b6c335b75314d9699a4acac6095a48a9a95d2496af6170f)))
(br 148
(br 144 (br 131 (k 7 14 0x15548c9595e5b9ae5fa4689889ad489afc659b2959af2363a3610b4acafaaa6eb532459c8dbe2b73748d9b3d0644b238ad460aad79a089328d632cc5a9bf2b32eaa2d6ad93655997551bead35c6696a6fcae47452aa8999699a369b97735e4735) (br 149 (k 6 14 0x10f2acbf47cb50b561d6ea089fdacc9658b52fcc9888d719d3f2bdbe1925355d5a57933d3f5ad2d6b19b4137e373d29a8d8a75554b32541282b5b0a64d351b192df658b546e3f45) (br 143 (k 7 14 0x14b14d899b636a65d8d4735e372d3241826c8df8525f6d96aaa364cd1be7aa2d045ad414dcc96596e2fd820cb81cb5459794b2fcc988a9ca0adac8aaa46cb71b67130ac0aeaabea4b92365be448da1681db65a23688e1d4f9a859645116688d9926cab48f103a6adca5a37119ead48196b3259717) (br 162 (k 0 0 0x0) (br 137 (br 154 (k 6 11 0x9195c6b9ec9690687a7c53c6fd554b968c8cb4cd5a99b595571132c43d6a969be99c6c2fd0f29e8daba99cb53e4b4ab236bf48cf74d11b43d232d5beb1) (k 8 18 0xcb449234152d4724630683490d95b90331e221b2ab3259627691dd4c919dbe29a6cad46c9974119681da4c9192df8dcf42ad8e6b96d22f496090f21e81dacc950464a06a745d9612e419924696a6cab45995b9d123bfa144dd41b6ad227685a350f25f0aa4b0453c61e9ea0db5914f6ff8908d2d55a418b54f94f57d5748d3b879936b276aab2ea0a92c2a7b756f8b19934f544324d7b499f3b15a5f97732765306975518e4496667cf46fa0653e7a37ea253e778588863aef4f59cb3e759155d4b29eaba973d30b490c9a7ab2afacea4a7aa5b7ca7ae6b3b22aba969ead454557bf9aeb1a93338d832cc736e1e64ac74f2fed1a82325bf4b1be2f69f1ecdf5dcb5b7765a78b799a47550df91847665633269e334b799d269b2d)) (k 5 8 0x29e40d332ee5adf091c0dbf3d20627e7699c452f)))))) (k 7 12 0x256a3cdcbf43d49089a570349e6e2066ca3713a5898b5e1f350b581a1f5516a4d54953d178fa0f4518145d458d91306bcdd3152d6b750d928626cd516073d2065a9826c9be207992f4609b2a1a77352864d69e53e2f8509156ae644ad636d4b8b88953dbe2f5b35517a0db0353f0a6dcf6272d))
(br 150
(br 144
(br 137
(br 164
(k 7 14 0x22ebb6099b63324aea175543c40ed664a1ecb07f40cd74c90b56982505ad5673a21f6bc4b7c5ad1a5ad7ed522e59d0fa9a46354dfac87559d0fa0dd4a7aa6c1aba33cc737ed69993333eb219b1f36533a0c6ca7aba37caa97c5fadccd999633245b99b335056b8f8c6aaa5f59e174d)
(br 158
(k 7 14 0x40c496744e9c4d504acbb469ae35d2edfc48235beaba36492755a12e2ab7cc788a241e48d2d5be3134154e36282c4a3596234bf6aa229913a37ccf31cbb4ba46559115aae46397a31cdf4b895e25719f97198a46d90d732c816c8972d49f0f26baf5bec9)
(br 152
(k 7 15 0x22963712b4d755666a89b2c110f32503b5b2c648c72e45cb0666566bb4d14bb5969ae8c5d654d99c6c5c840afcb960a1e31c6d6cb54a6a7e2e287b2f574ac9dd4d554fc649734db29651ecd56c9a910aac9925ae24c489baca64c13125c992ac85ea24c9577534da88959667b11b449726496a9f2e6569365aac4d59996b53616df)
(br 182
(k 8 17 0x564d9324639ae365962d733545a918ed91af592677160d5ca8ab2b8aca2b26cb0444a64b8a830b15153d55acb06a9dbd334d565bf85deff33614d92f58d60cbf97b0b17bb5185bfd97124cc4cf8a87b06b2e2499aa2b2d64d9326d6365352d69da6aa0cccaca66a0c2eeadf18237cc71bec133eb2cc8dfb48891c4a8aa685da4669bf994c82ecad35d2f77305b217a4c912df214bb274d964c44a084b893770b5126a29aa66c11aecfac8959af593c858e82a7aaf3347ca0d46d226b1f60ca7aaf332b3514c8c72f5b31b)
(br 200
(k 7 15 0x135088d3d12ae95a444d55f94f224bf3cda5b96a487911d4911a7ae4a5a7e6093f91b649aaaa2775746d4d22e6fd946facabaae2aedbd0b29a9ba9f1fc4955dc95142d1fd4855d5db2aa285ced3f4d6d215da6ad351372b4d94aac2d7232d0f16ba0aca8da22c72aa9fb6db385)
(br 206 (k 6 11 0x175544a0ad638e25691512c882c91712bb4da8a16b9246d92969a8a7a974d5d5578f8c748db21734d45d359994d4ce164d6a355) (br 212 (k 7 18 0x20c85335be306828b9414d5110db31e82aed3572ccd456914da8b24aea2e64e84a0e3453d17a8e0cb49930b22e64c7ca8aeaaea16d9056c2d339f9aa3648ba6ab4d446f96b0b88aae1ab331be66c2e9b55) (br 218 (k 6 13 0xc9304851e455d1fa0b7250551649b222359206c9366aa5926aa68df6645fda587b2a2eae8c908a36e258da0a166c9572674daaa249aa5643e9a1ada0d45835bd35594ccd370ab9) (br 224 (k 7 13 0x1691ab99216b2964606d2cca245ad575d6d2d8b3259497acae44cd0b6f97688b249fa465eb6452d3fb2a168f8a7d94df42d1fa6a8216a6fd95755551f42d416485698289b4888d950b5c89acfcc73057557589505b385) (br 230 (k 6 11 0x43cacb337329a88d3ca6cac6b51b536a2b2a8258a17850c96f965505358d88fa83892e599a69374ed3f5350b8884ca1edf30485d3511aaa2437d17504b91e559366ca5355585a6671) (br 92 (k 6 10 0xb75450f2b263575606d2ccdccaba9a88a24ccb02a8ad34f29b2b14d222a6e648dda6a26c8aba368514f55f3311536ca37d6b305115361785) (br 56 (k 6 8 0x47d3359491ee4b2a3e85da4b7a3e99abab2b32d91898f8df45eca5049942c49b4885b335527f65575b385) (k 7 19 0x13342d1f54463d65b91e481b24d90ccd0587a8a166663edc8df648c76ce14565be26769a68df45e22ab887b7d4d55f322049d2ed92664bd6c9555754f4fd3513256d0425d6f42dbe545715a5a347d0b4c895a76d8b434d2ce85d2d572caa8d3d37aead62fc8d5762e1ad638da59d4495a3fab35a8fe5cd5c2e838929a26636658976fe645d9bec922246cc14458e36b670a89)))))))))))))
(br 143 (br 101 (k 6 12 0x55b1d034dcb714b638b313d638c30355d3c818a5b1e9f87176579bc639035d9492659a6c8b5b1ccd36556a72a6c995741051d7f636d78956606a5c5c2be0658db2c9) (k 8 18 0x6d8d75dccc64ccd6dd2d0b1766d9b2668bb2cd0b40ca499aa8b6d834d053666c75d9661e5916154981adc5985b96660b1cd72ac35d82668c163b6e6658c83858c10972d70a1d5825bb1e072f1ada4b22b6a7a524cf5fd3d5b569c28bb366ea25da552c26722b69532ce92bb322156c7a4adb0313267b342648d1e49a2f8e2c12c6d929a609b2b9a786baeca7b64af3086bc0c4cb34d91870e1826c99adb126c718e5799ab3176579b261a08b96457f2cab1ab2ab8cd56565a7965a8db46a56b2dccda696b53662b4d24a9acb3d9989917f98b3b59164b2a62b9364c92feb69b2d4ad264e146ccf56b1b13335c98b1d761b29ea64618d88bd253d81863dae16d5)) (br 149 (k 8 17 0xb75245f8b94f56a324b599c44d51463ca1e91976df14a98aca43d725953351ce22fd0f2ae931b10bb58b4dad5f5646095b651be53933892921b2cd59ed70b468428f2df1fc9127415b036fa82af2ecd96487d264b729d562a24fdad7157c5acd7a4a7e9dc2c546d7412d698aab658790f6a89f6b4d5594324d9b28b291aa0b644f91aa0b24b9c2941d4c3c37ca78791a55aba5056b37ca7332c4a64b9c2c2c3653264e74b2a1e29cab85d5429cd785992c196f49a6853d69a6ab2a9a96b6d94a6d446169eacd1d3d2b2a9a9ac38c4e168e9ea645cf0acea929ed0451c7731d6746a1edf8d86c97264e14c2e746c8e2b4ab2a729e9929ea6ae2b4937aadac545655346cd551a1b4d93355941a1edf2d69ba976d1be53a7e67cf622cb) (k 7 16 0x14b36c9da96596226585eb7ea252d11999ab0321642e664ce969d92629e4495a4dced4b51a463250f658b55d93348c6f9970b216bbc3e9a1c53046fe267625cbf2d55da9a9b5133c6c9726f8d9324bfa98b98bd946f96b0b17a559b65dcce360973049d6393e992e5aa2cac38d92ee671b51eaf3111b3653256ada5397265aae6a90336e6f3d))))
(br 137 (br 102 (k 5 9 0x50d45716450b14f54535c2da5894f425d3f638b8a5db6d9) (br 108 (k 7 13 0x2161d5764d8b737cda4e8a51146d2051a13a97418a75f89955b1c5d935569ad5c5994d55915b9130a9aae3559f93512f856756d2e391b49556084cdc5996144598b6c45d354b89b369125594a37cd71aec92ae7ebd) (k 8 17 0x14e59932cf2dc36b5c5a54213e89665692e4d74b85ea8cdb648995a44d912972846db325eb253a13ea8adca7204db09d44af50adf0ad4f5b64fd4f29cc9658acad26d214bd06d9fa568b9b6c92d2a16faec192c8d953d819322a242d322498534b7d02625754c55116542d51c2da559192accf4da2a2b95a66ab508d5b4ab2d6a24d66685b04bf172449326849ada48be156da88a6cc6662d4995667a2244ca5c6b8895a5426d0b956569369328d172349324ba7446b042af6542d4d5470aaaa7a4d481665314f532acad5be5fb1c18e6fe156db28df2d56ba8864e14811bebd4ae7a29e98a7b2b4d6671b))) (k 8 17 0x1174d46f8bb8b94ec91646f8fa8bae4991924ca44c10b28bae29ab646c9222658e234ab60b6c6094255d6428dbe304cf4c551a7a2f4b064942df46cd951cf41b41fcda8d285be265828714a9f982aca7a234ab6cb3451996b69552f6b22e56d1eccf305b65f9670d951915592fcb8b6c53cb54cd46206b9325b66d17e6daf66220663a8cbf05ac0cc198b6e8632d6d29ccf092309921b4bd6c86d5acc67a97825ebb42db26faf45d559544baa57334f547030a381969624b95657660b6e6ed7)))
(br 152 (k 8 18 0x16921e2b6d2b51036b8b52fd1b89a3ed923616b0f37c6dc0c879b31b6b865b64df83d1487b5414b25e7ed96fa368190346e8b3d0a6a361e5ad4d2dcdf919855bd9243eaa5d430616a9cbd5722e62646a5c6c37cbf2d532649b21e4b5ccd35ae53d55325372d5178f85a99655d2c56c8d554de0e43c87a46df5352f0d92e56b1b2ba5e95a43e365669b1321e899563cb2c556a2b2a8f0722646d7e9bc7e6a20e5ba36a6b1cb92ecaf29a8db64266068f95eb4aaa26b1b41d75535725555f6cad4819be5d551169224b98197a6cc6ccb535ae2eadf536263660f2311b6c923133075358ebf05d95e6d2d5be2e28daa2995d4a8b92b8d35656cb267a226839ae35d2f2308d2f50a3695e6088da6b1341db2bf17244d356cc3dab21) (br 154 (k 8 18 0x1272270329e40d1b081de6d240d726c99eb589a0f4b1b2284ab142a2b2cd781850b2d1f93cdc57982938366beb54cd1735e36bf0b5182255b266b2e570f1be43d51aba5e2f62243c5eb0abf09b2b5234b8bb35d551f4ad3356a365655461edf0d9336821326cdb49b574cd2b56a1e4994ecbd3657e5b61f1b17217e9937ed266d65558ad3356b1115b4ceaa5670b4d899032fcab48cdb06cdd5412d5be1555cb526cad4ab2fe22172b49b2b537c5c9b3418da9b1311355b2e7a15a918a0b5c671e58eab4dc3c8b69f5572aeb4ab51160afcaf0c74c8b231cd733d475cad488996ac912cd13259972172db44d1b5a8b346ccb91b7e0e19b1b32c66c4c46d07b699a2e4d99e94d2dd2f44507aaad4505b2ac89ed046099a991e6d22ecdb44eaabf2828bcde3f21) (br 158 (br 144 (br 131 (k 7 14 0x11f48ccb0995a8d727d562f6462bd1148cb3796a45e8995a89935d5632e464f89915f2324da46754d444995fa46891ae91ae4518bf2bcb724cc948e364ac9f46d8e17d5114e2fa26c90a364d7c2fd04bf2a3376d82549f51a369395ec965b646da8e1b265166b95156a36d2b46d0b1dcbd2bc39a26cb2566da16a323733648d942cbd32c65ace46df11f156cb4c89bb6caf2dcc72fd2332db2cd) (k 8 17 0x14b56dbe888ba996df9196b0318e6f9aa2934b1b3418d8cd0a72ded6a6c0c2d7234de062656b88a36ab0df8db25972b06cad3552a233a7cad4fcd76f9411ec5999e81a7ebab2d4d19f11132a7893334bb2e4d9a0849b1d03b4c6c65cdd5640c936a46fa37791034c964b92aa18e6fd5463dcd5f52ef2d4b13111be8d9552dd4b46e7ed95a866c6cc73544c913112f44452ed95f85bd3795aaa5693b2cccb2f6ea2f6fedf18e5bd874feeabf8794fdbed527665a925ed36461461f9964a91b5e93f46cda2f4f2df03f255beb51ae37cb52b49d32d1b6d8cb2652a40a46d964c4c141639aeb718ea09b257b2ca785d8f2c72bccd366831b44537558b744457c6ca0a226ab1c0bba0c6cdba6b657e2369911eb90db5554125cbfa6b656a0bb2dcd732e9a4bb65931f)) (k 6 13 0xdb4aca6afd451566dcdc5f9b74b0a59b26689ba96955ac4e666b94b2845ab265616b3f97a8adf23f1b033626a15166e3656a16a4bcdd2b46daf03)) (br 162 (k 8 18 0x8196a609b26fc5c6d9564ce4e2d6371f0df0ad6cad64e99c1c6fa5e88887992a4c6c449236cab264d3423646aaa6e19a41c8e16133418d86b982678db79093468f2cca258555448ed68da5eaad261e29a46d1385113552deaca374964b2e5630b4b53d17182668ab2b4cd6771231cb2ac8bb36c976c8b32fccd2a6d9b6d04a5959a084bdcd6340db2506dab519681cdc14a4b8b28354db281b2454e8250517acb3264d54a7d263e3355b1ae55c890cd6590a56a64579be3a95ad9468d72563a9b28d3cc8c42cb351a362cd0b46d5e1668da4629c9995a34bd6392346d172cd9abf13e5685e682a5a472b27d8e8d95e2659aab2464990a8fa221712ed746d27456ada66a66f22bc7720456d373a94b2faa229d9adb35ca0a7eafc6d236cad60f21) (k 8 15 0x10f26e5a4993661e46e260ad51ac6a1967274ce0e4cd494de3f4d2ba878655a5519182361e9193299e2499a77692d2aaa7e99a4749898b3132ab0db2bcb712abf6cad5238393313359a1689d54b58ab99d2c556b2b49b2b58f82b606d741ca488597a15abb6cc7d3741c6ca6f13099c4eba26713a6b06aabf10335e564dc9fd362616665d560f2313f44c4cd1eaa44e6f0f6ac84b4a9213349554d92acb58f83051b58eb699a3f496a4c2a93895a6260c73657f13197072aa6c95b1f23e974dc5c8bc93f1335eaa9bc3dab41))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, false), (132, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, false), (132, false), (140, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2.main
