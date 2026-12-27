import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2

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
    ClosedState 113 238 (0x840010000100000000000000000000000, 0x41207e4904000000000000000000000000) ∧
    ClosedState 113 238 (0x840010000000000000000000000000000, 0x41207e4924904000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 135
(br 103
(br 129
(br 152 (k 7 11 0x1451326196b2f28735474ac9495144696b8b9796262f368b079ac9065a85b1eca913ec38988b30cb562e5e58cec2c54e5b92f4ed0648d1d49d2c4d454d2cbc8b72f3c8d32a62637d4320c774a8df58aac4aa46a3a3a9aa9637caf58a26cb) (br 164 (k 5 11 0x97a8ea8cd5270bbcbd5949e6aa2de4a1a96bcc748eaeb674a4a3aceaca971f) (br 182 (k 4 7 0x11d087a3a72a2a77292872f) (k 7 15 0x4cd3b52cac90e58b06a5c7c9ca8b6726a9dd0c5a885454baa2a7969421e6ac92728aa52b53e9355151d4a4ca56de45e5353eb164ed3349d2fa19294d63fb5296b393349e8652e3e2b335475392d5292b6f3a911347e6a949455f6b222658cd5451865396b1d13389aeab3a97152cf29b0e741631f9a9618ea539105ae8e9da967db0ab6b3a8785))))
(br 99 (k 6 11 0x2fc7c9326e4622ac1a545d2c52f9d9052c636c323ea1882a5e9b2864e63e49a2e46414b18db4c52d434998626349605368d89b56e7713) (br 79 (k 6 11 0x14352d3b4bc4da1d1309346d3b6183ea3e92a933352c2fd52a5c6d962ac9d5ccc30fa930c34c53a60b2e27351054d586559494ee2753) (br 169 (k 6 11 0x8d9571f2b289a873b2bc3296750d1f5aad282d242d74964d2737e3ea1e44a1b16b3e148f9053ec941274326ca1c6d3b61867143a4c6d5691855d2626a9) (br 69 (k 5 11 0x82a764db0cab17ecb1052fd964d95611fa1a669d926c329699b2c8fa529991f32c8c91b4d2b35) (k 7 15 0x13b44d3346cd332c26ac31ecbf2de364d83ca4d96a91865b9368f996578c323e9b2ad537b24a11ba493d535d10a57a4a30c9aa6cab549b422ac3354a1a3f7b9aa0437e623ea3e44c1ed1589a46ab0facb4bd527715657923266c334d4344c65d2e6b67))))))
(br 99
(br 108 (br 130 (k 5 11 0x14bbcce495a7e9da6e97a37495351f11fa4ada92c7515) (k 7 15 0x1651f08f47d951877559d2a295625fca45f55d2bb75194bba2658a96632308b52cbc2fc9591a52978ca34cb144d2f52ce498a9a9497e97c549497e2c4bf8a85fc5549544ca4c6eb1d17a9495153d4b54d2b91a5f25)) (br 143 (k 7 15 0x7b27d16929becb14b2c646264b5106a5937534a53e5bc0cc78932c47e29caec1893af94f4956ed32362929737d2740d3a3093f4d52326aa2ceeb21615e66a9ca5359c1823c964193e95b388dde493a3a98952a4a744ee624ee92618289dc162a1a691c154e50d0326aa9cec2692a3ecac98c6c2866aa294554e0b7949562c3) (br 138 (k 6 12 0x4da4c6f2dc17a939aa3a5ba5f1312692a5e5b97a69cac459364d49ad4d4d4a52f2f656c3186a9a5229e5f03061a9c51e0c89946aea7e959869398cec458ae9bf319da4acb) (k 8 15 0xc337c95a9681a3a6592b49d3f94a76b1146ba94a30d2a5aa5e09521652c326465b7c5466abaa0b7958e0c4a7068913598af2929792954f14248d03988ba5b5253caf3752622eaf227681aa7233cd644ad8646e9e92ac4bf94a4c4760628a81a5f2b509961624997a81a932b5ac49a6c59e4681b2e536f142b883ccd4fa4694a92861a932b40c5196297cee52a712f9290316e97a84516463796e5aa5f7959e535b))))
(br 105
(br 129 (k 7 14 0x11f29c6194f292a6a7a726aa8a9ac8c564894c54951e6a2763a2d4c3949b2951434aed6afab2a993560d9f5668e28f314d539918a7948552524517a60d421ea146fb56f2b11b2958df2d4c394d9c6196e4d543526bead9b22acc3a3c4c366ba4d9154c96a6195e12943a2d4f2f) (br 94 (br 164 (k 4 7 0x1351924e91a50ca48eb651f) (k 7 15 0x97a6f2522b3502c4c261a4cd92c889275813651e8f845a4c9d50ca4929b37111e50a3f6923e499b28a8b1454933664a2c49d45494b670b3902ca67670f2649be8f47e52a6a8a9c93950e3b6d29aa1a5e5bcdf51d159aa664e67e365154cebb31)) (br 149 (br 64 (k 3 6 0x1318a9b30544d2f) (br 59 (k 3 6 0x82add6b54c6cc8d29) (k 7 15 0x65aae8fcd48fd2430ed6af96e24cab2dea62731f366460876196ebf59e5297a544d6d6416be4156e10e55c16a62731f3664615767948d92565e311355baa659e5220a4ac7cd991a5e3b10e55aa62629cc7cd991a52979142d66cafcdf29d86379494396e9793c9a90559cb7a9861afcb759e522c4a72cf29366462928b979644396e5fa2647cd991a5e6d))) (k 6 15 0x2c48911f50d268a8619be92a857d0a5055888b5d51d6a4834e913610df8fa6694a2b9113a8ae14b7ae68fa8e8aa26a1cc4545264e912143534ce5349))))
(br 111
(br 97 (k 7 14 0x89a764da56a1cd53151d230b5518855d4652d4f3291aaba92a92b642b2a9a06951e53a9592bb397f1f25644c9527cbd4ad3b150196a117afa9295b354a8552141e66b31257255e9352f49516f98e145a66a42de606b1) (k 7 15 0x1e5964bcd51529cd94a427d36519354ad8356d1f65cec44d3e5fd4c6584dc0d62162cb51d1c2628fced9651a8e6f09b28e06871465fa2626aaea068b20c97658cb37c8c81a56c3aa2409524581e54528e53034ad33448ac9930328ccb254bf8a85f32c45afd622fd4eab))
(br 95
(k 5 8 0x15f3523e6c8fea90d94d4a9619355bcac30e5654c8c51962bd)
(br 101 (br 87 (k 5 11 0xb141666a4946b1a369f4ac3649d8292aa90b15b95703) (br 91 (br 108 (k 2 3 0x81ac505) (k 6 15 0x2f282c7c8f8fa8926a81a7f1512729050ddd899983e90a3c93649a54a94ac54c4d050ae2da7d8602f8f8fa95415169d09550916b1)) (br 63 (br 145 (k 0 0 0x0) (br 85 (k 3 4 0xfaa325cc1) (k 6 15 0x24aaea6644f0649533259132c6d613598a3f4f5b57161cbd5252b574a4a6b339da7c4cd2b22e767b))) (k 7 14 0x4fcec7b0a1548a31f4a14fa4c51a463d8a31f4a125527292cea5a0b1f11f4a58631e82b0d6b99a8e40e464993120b7959c192829f66a9dccc4aca44aace4d666a591682c7d3e9d12352d1347606206b3a569552d1d257054fb644ecab5193ab1093548934b93b4d4bd4ae2a9489f51854a7d2b6c8a3589bc49956274d92c4998de3ea4d3e77)))) (k 7 15 0x1494aca14e8c3350b791cc459d0e978ad4a9462351e1ec9b4aca922d6e4f89521ca34ad2729098a7561ba95f54d474ee264c48f5e6b297c544e84dad69dac96b4aecf1f08728f13548796093b26d46a711d8993b5e51f44d2f8a8bdba84ddd5855b5494e51523c9f4a929475aad915611ea12353a5b82847136a74954b8956c94eb1)))))))
(br 100
(br 103
(k 8 14 0x1365bb4c9332c4291e2b5be11e53b4d0b11e53926ab5a9179a8fa8115e8996a23ecb4ea7c1f59649899afa462647b24ca52aca7698a734c852adbe24cab24243a7d6a59cab48d7357c0c9da864d88ba4a9b1ee3652d431327b15f1b10a5293a9b6993b46c909ec89a4e062bc42a0a5293a9b85b1c40c93528da1e51a4f44f4bd130878da7691a26931158dc7c3f9dc24edab0a928dc0d6a1564dc7c4c94e55c0da610e90c9455454792423c93e4990eb54146d57accbf)
(br 78
(br 94 (k 5 7 0x42d151bc4d5158b8a199b4c45546df0df8f942cb) (br 79 (k 5 10 0x1051e58624c8389a0630d46c73fc81986df0a548481c4c4cd4a87243053e88195f1730e3ecb) (br 129 (k 5 13 0x228daa4acea194251a5f2912f9ac7c9a9873330a94ab2cc894a851f9ac548fa8721) (br 101 (k 1 1 0x7d) (k 7 15 0x50936d32dc295671f4a19e81860a2ecf63e42e3a28e52034b0ec2a4c152f1a62b2a4c155f48d8651cf49caa31507b518fa9eca66a25285a14a1a3685abcb694311e7ab3cec5b62b991867d061d860a34a7a97c7c8a12ed320c9b4ad2323e8ab0ca312630e3e57cf445e168fa7b4990851cf42b234a5ec33c8bb1f42c8994715294dac7)))))
(br 73 (k 8 15 0x2d4852465198614b3d5249ea93050851f5024fcafa4ce44291a5256b1d0a59ea92cea87212f6162d33d52c57d4b85a9a9ac843c93f1e4fa3290a52c144961691afe3e28d0556446cf44294b6d277258a8bd214528fa5b97a42a93212425acf485afc5294342a8e52c70b5859362845a96d4f44d4791a3ec8502234a51f4948a59ea42218ee7927e4d63e1f4b79ea2b0528d8e47d29486062868f9846f5eb4c408a15e8a151966cb) (br 83 (k 7 15 0x5ec4c4558e4b87b21d3f5a95f030a15e96aa313e5aaac4147f2e89e3c889c9515468772854a1ec6f0f290a964864689a343ba94975aa06b32dc5a91a1ccfa47ca152c9b8b87d2351f11aa108d858b6af59889aad234bd172de0626c4696a52c2c8587d8b98c6f63b4c55afc11a329e46163a0627c7923ce6204a10793e8bac740d2e5195ac3) (br 133 (br 97 (k 0 0 0x0) (br 48 (k 5 11 0x112bd4b98e47b4cab17ab311f2257a5593e63936df18ebf089518b3295a6cb) (br 43 (k 5 9 0x4d93e51b1c5097ab32ac518895e93e5598edf18ebf1a6cb) (k 7 15 0x4d94a50acc52a7a216528a97ad30aa4f5a6df10a5eb2cbf0aa414fa5694a3c8da0dac7429255ea245e8a126cb328d8e28d1727cc726dbe27cab5f82f49f3fb7c7d45d962517a8b9965983e96a52accbd6997e638bc4b94a4795e6597a4f8b5598af284b327ca3638e40fa4c96ab30854bc5cbd6991722a44a26bd2265196a9f6f89f5f8a126cb328d8e4311742844af62a8289f37d6a4d)))) (br 138 (k 7 13 0x4f57920463a9432c699e9b48198e92a14565794a64abd0b51346510a3694b6d1394857a3bc953d6996e242d34ed0346d0563892af48d6597e7f081c84fe9a8c726a894950a0b259c94ac8b347e4a895e96a61) (k 7 15 0x40cbaa6b4312537c8169a3c929219a94632d4a63acc7d12f2528bc8440d6a7927b056989b4f4c76f9965f84d5054ba9642a06d32fc92b1cdf4484695a652150518e4fad49a20a48e4a99842a6d2b8bb4ccb2fcc315661b7c6f93eb52b8b324a4bd17278853c85ec94ba31e0ad332cbf30c92a6adf1a66fad4c31f)))))))
(br 105
(br 86
(br 94 (k 7 15 0x13512a2564a9a8574a46930c4a88b30d270b22437b645d66290ac47a134d92c5350adf42904c6fa555f9622fd132c50a187314a824a252992a349789544db22bc7f858bf22c42d0ac31494963e98c8526650ca478c32424a9fe3e2151210b1f4c56253d5d2928ec5db369) (br 129 (k 6 14 0x9b52d370cf102b52789eb0a8eda5915f4b54c66a1948d52c8423caf49861c858f58cdf679120f77d644292d53a6ca54b999e98a7a4493a6cc4c4492a3e8451544b93a952894a42afa1e8952151ab1) (br 139 (br 74 (k 6 12 0x1dccb364af1b2578d45a67a4e57d5aa5290a3a82a6a2a34b48e4a58d0b4cd4ba4c7c6793a499626c92b30e665254b1bf2b8f91f24caf3667b43) (br 64 (k 4 6 0x19e242af9ed0c679f42953590a0b1f) (k 7 15 0x77094de6ca1deae9e9b25c69257d0c1fd26659b2414a32c4ee1dc8a28e931dcd932c9e7d0d424a8d58a0a416424ad259aa92097a4a6a90963053b8416424167a92a929aa2c9f1f14e234611c46094b474990a2c59614a8d6c89c90a29edf05126a32c4ee590a31b2429968b2c84ad266f90a65a2cfa1a92b1254f569416e22357d5a50590a6aa4a2e3e632fa19545216d26d))) (br 144 (k 7 15 0xfe589121293aaca871f2922fe3e1cc67c5a866788d4796e55a4c498fe4493aaf0b192aba999becb0ff1ecb75893a16e6fac50b16ea716a32a74892864d32e3e0fa972dca70651cc711bd2e338fe224671c54e5bd1d268b0ca519359288f4e4588fa1e93b818296a07b3150c3992e6fc7c24c630a4c22a8d28f4a9dcb49b446a3a2bd1f5252911b3d5a8b88da9e93ca3b293d9a94a524a5a260a81) (br 149 (k 7 15 0x32cd90dfa99f46ce2d6750c3057e82a6aa4c7c6ca3c37caf55d4936662274d9478ab30cdf4ce3e951165ba5e24ca76193c4a526589b223cdf11ea507a3891e6f944c1459641657e6f94ec5ace1bf5362cfa4f54b4bd058f91e2926ccc58b1b28f47d2a63252928a214851b48ca6d16262e268286ca3d431bf1f4a9dc858954994e81) (k 5 9 0x253492a2b4a5213ac337d4f4ce931f1058f87f4151f2524a3296a47ccf2960b31))))))
(br 142
(br 51
(br 103 (k 5 9 0x2549a8de49a4681a2c479263d9674b09548c9381a4262d7744d66ab12948ea248cbe4164b1b) (br 108 (k 5 10 0x458db1714251a04499022e8ca3688128cfac725e58c0c91acc28d1624a4abd) (br 83 (k 5 9 0x8522e3792640d4955c7c2aca14091747081508de23d26579358fa071518655a0729) (br 88 (k 6 15 0xd52149a9f46adb5250df53cc3989423eada92d1c5e91a2f50a92a0b79103a8dbc82d94a79476f9358ba4b1f11a363614a86f3e893b6c5442892d1c931bd7a322b6c5d254aa4329) (k 6 11 0x12129697945829235fc7c22c7d37d56378f653d6b0df7997a2e10e3cd2cbcadb2127298c14a3498852d47d2f43ede4c315)))))
(br 44
(br 88 (k 6 13 0x3c942bd17458461db47a32b51c89324e4c2928524e542951f48a8a2aeab8d4521065850da314952a8d0a396f172cd3f9ca8a31cb398a426a92b05) (br 108 (k 6 15 0x5251f8291a4a4f250b1c811261e5462054246c5c4565eba91589c0c6d2cc545713c91a5e428ca349829f41f69298b544c5713c91abd) (k 8 15 0x618de639165aafc81dd5214dc4ad7348d7e978b8aea92d445fd96965e60a52d2f414c31f161297394a505485798b96d51e5e5455d4e4c8aeab1a9682a6f6122eb5a8e43b4a6adb41f58e4156145a061bd7b794994745c3296a82af29330c54525454e521b288552d655d525516a212739545212e65ecc62a28aa4a729bafd75486520933e97aa3264a12cc9a1425197a9348cae414792f4992d4b330c2c8a8ca2481249749a46c722e7740c8b42885a2a794148d3e929285aa18e8194630516931bcd50fa815aa9c544613eb3631d0325498e6c7d4c87d5b91712c47d2d0b53881a556657849d2d2312536cf)))
(br 37
(br 143 (br 130 (k 4 6 0x4a903311164098e4a96749) (br 95 (k 4 5 0x525350c350af4d51865899e95) (k 6 15 0x29f354a5315b5251be98a4a09d9ca8695c5d4935545495754ad2ca717a30c7d22c994aa4a2844ada5392a695cc5259aac42a29ccd571bc836a46bada6daa4a4b2f))) (br 89 (k 5 9 0x97ac52912e4e86f13caec1886d92522c481275b2a70c729c819f8de57c2c2548b2ae066c95ecf) (br 152 (k 7 15 0x2fccb52442d7e539024a69257aae65cac51d163b951a48cfab95e6591540c8467a524961665a2ac7125195754548d2758ed91866f86ca2aaea536919591234114596e3664a30d2550af44292a53c9352d738a94b67861ac4df9492f5d5b303) (k 8 15 0x41495a4ada81ce52148d372729bc953507f29e2a4ae16b29629493542d292c4a7ce9c136529a4885e74b129cd992a849c881ce54d51cb4cd6c2297513664a4a451d6217f2b20689ce62a85a536150e2c82b224945f16b5126a8a8ca5aa858e909134d4428fa82cad234844745867cbc3eac52181893274b15ede42fcaf49a6e0be9f8bd5f95e931862a22cbd13261a55622fcaf6c83bc5d2140d9e26a67a428b1298ba6a90a054f43))))
(br 23
(k 8 14 0x161495370b148d2145923638b581de49ca422bb4748ec38b2168a962538b9a4c53d24cb909b263a066448d4957b3121624d792dc578a89ca55712f5795894e6ca845a95e6f865a5695115491166d8b8cb818b748d8e1bd235e8ef1f0b753caf8fa162dd0b8a9495385bce5314bd9e6cacc9598e8197a45957256952ea45c84bd25ec740e6231d031165ea068f18e5ea2e351168b91ef229281a5467b1c5b91a8b3e8c1aeab118e45d2ca316e3f94f2f50885dd5831863995ebf10395cbc2dec6a78e74b22f058f867df52f25f6b19f351424c92a5eadd6683)
(br 16
(br 65 (br 89 (k 3 3 0xcf4d44a97ab7) (k 7 15 0x17b6d18e654945893a9508b2dd254a88a31d03a497a2c66b1f2625ba4a6397a3527297a4a9aa928290331e624709d32ada928b14163e10a5891a4eb1cbd1a8bd2748f790be6397a2486f45d0c9285d1fc791a52aa10be2c49d4a8cf639167d)) (k 6 13 0xd998dc46c9145b54d57662b8a4a9504ad0349c54189059cac52a53abb6113147ca14aca43e91a4ad24bc8cb40d5798a932126e12e28a2cc3185261c8d99196ebd))
(br 9
(br 30
(k 7 14 0x585254c44a9622933789aeaa12e624b72b517ebaa2658a43a51165096f9b15667921499134bed69b96f910bd33c5e95e4a99f734996b379214bd374096f87067dcd2a26e9531d034289333c494dd6b7d16a54531585494965652525209494968b4b256b0aa20ecbd81a432315d95a4a184d9a49492053f50c952ce7231cb3205499896519f4932e4305)
(br 130 (k 4 5 0x4c5391258fc5c4596f2113ab3) (br 155 (k 4 7 0x1315f45ac94538fe5791ea11246794eb7) (br 185 (k 5 9 0x508815aa4a539beaf242979474f28e97d8c33e624794313) (br 190 (k 4 7 0x12b45cb347c8fa869891ea2a574b) (br 195 (k 5 7 0x1792368f16f3129ea147ca999e979159a8dfb596f4b) (br 200 (k 3 4 0x12f4c535262b6ac34b) (br 205 (k 5 6 0x1e4b523e47a8429d295096b4d481458c129d6f69) (k 6 15 0x11ea119424a9ab52622d6bacc4bccd485a9c95a06c14a6a24bd39d48922656b1bc81458952f4855b9135d543690be458795b94232a4ba5)))))))))
(br 2
(br 65 (br 146 (k 4 8 0x9b88ac722d354ac5091a5aaccbd) (br 188 (k 6 14 0x1f94f69234b526a49a8432e4449e1c9aad637b22c3a2c3c942b706ac28cb7d0ba908d5589477317a2f56f3716f05) (br 164 (k 4 11 0x94a8ecf47ca3c2ca39fd6b364b720a9319f35) (br 194 (k 4 5 0x8f50c9ca6aa106f459055b8b133e6b31) (k 7 15 0x5a916a11427d2565c6729ac7c4ad354ad0c36a422d606458cf5d535284b718ebf13a3499e8b4a921e6cc44163e538fa18515275292f4d9989949ca6a3666282ed450c2ea852a40c873eea490aeab89755c66a4c53719eb29633520729b0e7447d652c66a9ba522e29ac7d033666391))))) (k 7 13 0x1146d2f5291965ec842f4de40cbd4995136646534bda3cc4368fba906ccc6e294aeaa8acaa2e7429a951b55d364bd98a5290e441957ab88368bab14a81962eb8a06950debd49929ae94f611058f9472965ea4e164a5470e4932dd9e6cd24184d92d48d4a58e4c51636656365663657b25))
(br 65
(br 91 (k 5 9 0x828f2509f44b92657932651b4284a36391681a148a83d4156267a54bd) (k 7 15 0x12b50c53cbc32c7b8bb06afaa61bd2b48616485877d13150cde1ee5e61dac4a8cf45877908a15ea0747162ada8e51c862c4bf8f8c322d4e23f173f84c95e7b22c9b52d9f3516a3e91a4dd296ca042c482a2aaea9692cad2123f172852a2d4492e2a5d44a5c94a1638c725caf17ca1408cf45c43a575f8197a93))
(br 146
(k 5 10 0x1652575117a61306baa5f292a294a6259b3c95966a7149174451e58e958da5997ad9)
(br 176
(k 6 11 0xa5a8abaa55050a5cad269b8bd9cc545997aa4a5691a629bc2c525ad5fb22baca42068bd441051a82e648ba07394aae22557ab115d40d2940ae24a692a7)
(br 152 (k 6 14 0x19e8fa537d253912844855dbeb546517d285aa32ed5a55d4248be486a240e52b51032f5263659d40ed647d02484bda3c54b890255ccf90a9305) (br 182 (k 6 12 0x4e529575494846d16254497ce5494163e9511533cb14aacc242652174a28b2aba92a254815a890d260a7d2eabd) (br 200 (k 4 7 0x5748fa5e67a6f492932928721) (br 206 (k 4 7 0x17b3954545059c1672909659ba5349) (br 74 (k 1 1 0x105) (br 212 (k 4 5 0xb2a2a82ed49ca42416927d) (br 218 (k 5 11 0xf2509957535494a92bd234a4ae29091f40ad45a91b7d28b230459f4b52369305) (k 6 15 0x133491b4285293669285142bd15d9ca9a368b5a889bc2ccf47cd91148510e5fa42d506145c16927d2425ef646c8c28a96222a7d2c64294f04ca9aa47e92a2f345e9211ab493e8d55179a4d))))))))))))))))))
(br 149
(br 44
(br 83 (k 7 13 0x1434c44394658a2620b1f1f58b285031710e8583d2352610b0b2dc42a1c935287d2d5828b12f234df1fcb5508b61cc4b8f8b745d236c8b557acc5f62ebb89366db3afad615c6f136938288d2d485948d92bc82c7e4642d231be5e0be851f586c7126618654d4ca9f4852d64703) (br 108 (k 7 15 0x1254f5795c5514c4afa345b8b7618a6a1253a5216bca2eaea67910b72be2ea991f978af85e1c8b8c23ea4b370a58ba8f4b0af4a94a6a91730e8a695394a4af92c8c8b986ae8c38a85bc5c5bb0d339c895928bf2de9305) (k 8 14 0x45c6f2dc8fa9651d338285eafc6f5bcaf20b1f8b837cf5354e49ea9751918b522f9118cc722c81abe9bcf4a1a3f2194a4c4bd05438bd47e2e196b2a6ab5c1490d1c9caba9aa4a9e95e52d3da8c5c90ca527151425a95e518c14c90524282a7b1516a5297b8111e579cc2560b6f20a854982f5463288f529329330c2c22d1f24d0331d4a24c9b2857a07a36a845f535a8b022a92330e44291151b6a2c097d6652918a72514a93d454a51214e67a98a5427a9690a7289c951a1544c772794d4fa2349b264a535465a54b31a498a431f1de0ab1)))
(br 51
(br 73 (k 5 7 0xaf0be5395f3118e378fe17d5f1f0873f8958fa8490946a5a0a8f) (br 108 (k 5 8 0x81a9caf24a8f8a747e46a39bc3786f5395f1706f5397e4591e4d946c3) (k 7 15 0x157354146f17a81cbc31caf5cd4259c5c6f98e48d2f45c63b0c0717a6386c6f95ede26aab27a82c8c57c5cfe45c951dc8b12a44e4a9ea845f9f461cc68e4155345cc399ac46f96a99a5e18caf8bc7c8184154a60a2c81a42811dc2c5164c91eb35588b2cc5798e2e246c718cb3378a118d031dd86a717a8f9294f4a713d6fc7e46a9894c8d6b54c3314e5195e4b18e2e37c991f4b14cd0e89)))
(br 30
(br 37 (br 130 (k 6 12 0x13d5c459d748f9674514561d338f86a59a8749166b3c945a92a40966b3945a1ce4c5a8659a3f210c34ce3e57aae6593351e9331) (br 155 (k 5 8 0x455914a5252c490a065ede444e7294a438b09e579beb3) (br 165 (k 5 10 0x162bec8cb723e6fd949ea4658d7c59a3e6fa47531b34d22a98a43472629ca42a4a4b2f) (br 145 (k 5 12 0x23494a429ee5445154652145faf2b0a7257459a567a4e65f4528a9ea42d52d49ea5eb396725) (br 190 (k 4 7 0xc347d474845ce62b3a3e59c2cb3a2717) (k 7 15 0x27b152149535545494b3a2690894c5595496bfb919498a7a99a528f9b21748728cbf4f54e4f56249a842854e3093d48526b52625151a329132635f508a724d6b9b098c85674f61648653a512147ebe47e5e57cdf85a2f9115f44caf858bf1bc7737ca7619565b8a55ad8f2de5e23e7f2249ea4e2f87)))))) (br 155 (k 2 3 0x49a84b3) (k 7 15 0x113515312be8997398a8a8d1943f926a1126b51394853d85a53a522644ebf9b0c3978a12ce168be4444e2e44ebea9a9a97845afca72be1787057dcccb47d67284b38596744e2f7d27aa18b3a2899c7c352cd43a4a4a496429c8870929329cc398c140c6a52ddb35f55f24e2e10e4dc5ea6a6917a3a5f4b)))
(br 23
(br 37 (br 143 (k 5 10 0x11718b58e2e97b1c58e2e2fadc498e63b8de5f956c32bc9eace5fa42a5b7d33) (br 89 (k 4 6 0x16f10e81cbc63cfc99b7caf) (br 80 (k 7 15 0x52d2f645490738b90e31d86318da57a064f4ee5ede430d2f48d62998ae8593b67296b3929c88556350b0db459e93757d4b59e4b8b07731eba5c4da4a9395ea936325e9c8a332cbd9192f59d3d85a3731) (br 179 (k 1 1 0x7d) (k 6 15 0x14d54539ae88a9a94ba4a2d211b42dcfecf8d95fa7e97b1c6ca55030d952516368d94558e81f04254a2be96a2553d46a0a30d3f4bc6ca2cbd40c4631d4955cd91bf033e9032065f124b75446b31))))) (k 6 11 0x15e631bca9ad65392f57d6b898be57adc29d3345c5665a1c3194a438a717c8737c2c45ec6439032f55e930639bcdf21d3a859b22f4774994ec3))
(br 16
(br 37 (br 89 (k 4 6 0x4fd2f16e999371f14e6cabcdf) (br 152 (k 6 14 0x3642f8ae378fe5b9be43a2c8f95e6c9964f1573651f4598c21cdf459dc2d6163658642d294d4c34991f3656ec70ab6faba61a66bd0af91a6a30cc72be5f03) (br 161 (k 4 9 0x22a6a94929a4a2d2140c438de3b95e9515ebd) (br 143 (k 5 8 0x1354a4a5a5f3912a22a529acf5210a3e060aa5abeb1d244cd2a5ea076d) (br 179 (k 3 4 0x40c94a162f53aa1) (k 6 15 0x4294ba4a2c9ea2ac740c9526a4d67a4f535d4a524a7225c529929494a55d455350745f8fe528be8b0629a83a1a8ca4f40c63226c8962772f6f24bca4c94a49f782a1)))))) (k 7 13 0x9512452c7d4325e85acc24a84b3a862cd434c6d2be9134bee62cd4382dac9788730e8e4bc874c66a528af49e7c5290e6187749ad4618de439265086f24e969b16e2b857adcc649c0c31cbd7054242d6737))
(br 9
(br 65 (k 7 15 0x11f4c4b3117618df30ed69792f485634e571a98a159cb385da42dd5e21f3e23cdf618c34bc8724d25285364156789e6c859265971ad4ae2525214c60b911635ad138ba9aa991f97a178710bb3a269093123cb382df422e932dd5e45d0b89857c2c932dd2fb1dcc18e2e4996ea9a5f4b1424796737) (br 156 (k 5 9 0x2fd1f1be8f9a44516323246c30a5b29734de9a4de4694c2c50ace57662a1d4c8f96b2f) (br 212 (k 6 12 0x25e85b033d414b496a82a5f3512ac2a7b2948450d248296aa4967251214a6864a6ce2bcdf599058fdb46f93d4554313) (br 184 (k 5 10 0x6fc7c429bf0b09e309be47d0aa70a191ae6c8afa90931486d22674b6060ab120ad9) (br 198 (br 130 (k 2 3 0xabcc561) (k 6 15 0x1353e9665963e07d8a90b956266369262b3a8659ad4a9a16a109514cc185a6a8be9489a0659cb722659a86d39b25e85a2e47d73a9acb9110397a2e42d69b691789e1caea929092a92df48ba5f4b)) (k 6 11 0x2f5212426526259a3fb526a5ea43911b295189989f44bd0598a6a4c65290e1490a9682d24b3a969b96e82cf4a497a94a4325))))))
(br 2
(k 8 15 0x17a5b926af10b43e7c24ed28f9429b1864a5494962e2dc6f30d6b978935f56b85d8c9ea4a496e224cb75f54b4153740e734516b9789d29cdf61b3e40d0e42d2f2dd5f311055b9865265e2cd3d8b8a51be17130932fd67d996610b1f17a3ba84b34d91f2cd5e4bd0325ea11436720ab0a931f11753a3e999beb325f43b1891ac43fa3e63cbd0b2168ba4697d8f3e0d4b32847d25591094d8ef38516a82cf4828bd5096725ca894a6b6161494aba82a6a90e44414b5c0acea19673d1669fc971652495179c292b3923f3d4956106acf5058f9255096771a283286fa2d2127ec740cfa1ade46f8a15fe2c27543671beb38988fcbcd5234c322a30c2c42dbe99ac457a4c8fa9ca6b6485a9a5a68ebea9682e345892653a16999039e92342db37111f42cd991abea99238296e97ce6624b)
(br 37
(br 212
(br 137 (k 4 8 0x1354e435255c152497a7e6facd67) (br 182 (k 5 11 0x252b8aa28aa4bb95a44a4f29ea43915f490c14b3966b5) (br 197 (k 5 9 0x4a48596e82905c0cf490e4450967852468b935594b541703610fb25) (k 6 15 0x454fa94915c292aa49152567aa1143915f4b3a8659ad48face59c14a896f4a5379e93d4e6c242e9363165b1967252c248d2f42d059ea4b95))))
(br 184 (k 7 13 0x938b986999bf1f142b3a3e98873268a32b8c259c2c9290b24b235cd4b508a1496fac8892c8d0b468c337ed22ce0ab105aa844296f1f3027d10aa53051620a90c7ca14c5024f53112f52d0a52c7d8e37d1f11aaf59a9c5154d546462ce2e85953535132d32f42e7247cb32de0ad9) (br 156 (k 6 12 0x4a5051b28fc8c29c9320a6922633b288a5f55f44d1a61c5cc5942516cea196698d4c59a3e9891f2ce424c4b3828b389c2c2846340ef2988af42d664a4b1b393d5263f2f) (br 130 (k 3 6 0x23e57aae65cc561) (br 165 (k 3 3 0x49498cd46aadf2f) (br 175 (k 4 7 0x4bd3522697a856750c97a166facc8aa6b1f) (br 190 (k 3 5 0x4d549484a4a5525) (k 7 15 0x4bc2f62a525aac2aca2a7319ada444d31b4a348aa164a8a13f8c7cf526b534ec7aa6c4b2a4c5499af34456d25753598a9290ee498a5290e9490b3eb3b2ab9917c58a4da6da2ce279b121a992147e5e85a2f9110397a1642f168b90b5a6da45e2787))))))))
(br 212 (k 6 12 0x8f967055f49aa2ac2a924a94b9ea8485986b51258b93d8592597d8c4a67ab0a4b95125dc947b4b22be90b30d6a4860b6d1b259ace4f54313) (br 184 (k 6 12 0xc6b5986a714f0b0c782a2e2161693117a5b025467281ac430c8557513828b728547a4a9aa8a7285a62d9) (br 156 (k 5 12 0x5296ebeb669aabe49c5cafb0cb1a8a98d4c31aa661cbcbe97a9b8bd528bd499030b) (br 130 (k 3 3 0x2af3126361) (br 165 (k 3 5 0x3e9668fc5d2f) (br 175 (k 4 5 0x1279f182c3292a1d8c5090b59acf13) (br 190 (k 3 4 0x48513262a4a5525) (k 7 15 0x4f62a44daac2aca44e6b692164398649ad497a4a9ea26a1262a89136166a929635467aa4a43b910b4bed242e6289ac7af1214f6169aa2fa50932dd5e4d9216191789e6c85a2e58ea6b6acb9125e85a2eb6a2787))))))))))))))))
(br 65
(br 163
(br 129 (k 5 10 0x1594f5215ad4346ca1cdca58cf23e264f72aa7a8a47d1398cd43199e4996ebea6eb9ca4a59372f) (k 8 15 0xa8cc4b759c894f44dd36514ff415378d8d565a961f51f23d4361465a97314f6429523e898a9a16a19871f23e5b19e618de5b9dc4493acb90a2ca49b26586a5790b4f5131bf4b5082753365a1644d0b4cd179d29240f0440d9cc33e8592842c8fa37d428bbc89ec2c9ea0a8aa4292d2e3e58d3327b7b5acb4abe9bc6e871718685a5e0b12c87ea1a537d22e6fda43a1131f91a94cc51f1bf4323d164dd4b11249a16619637d26aa4aba510af26e3e47e94652364a24d6e12a9d10eb124d42bd))
(br 184
(k 6 12 0x2629ecbd1349497a86ff05ed2e430b45c99a6297a2692925ad9695f4b6a4ab18f8bd2c565859354bd0b44cafc96a242d2f28b694167a45cbd4c4c740c8ba9a85c7db339)
(br 191
(k 6 11 0x11fa5ab72f15330e3e99a270514b90c2c85c5c52e5e2a6a4a6b4b7fa0a65881b2e2e2f28fc5cbd22f531032185ce51b)
(br 198
(k 6 13 0x26292a7b2f2430542d172168b97ba1ca48ba0b3325ea98d982abe23e81a27694d890d7d594154d4d55323f2fa591f484bd40eb623e81c5d3365847d2abcb0b17525212f61739)
(br 205
(k 7 15 0x4f52150c90cbc2a681c7d3d97a173120650ace9290bc3afa40d0b54d17b4ca44851782ccca9ab2a6a6a97a0aaf8c72f503ad8c33fd034591753d5954d4d4bd3518e5ebfd1325ea98a4c7dfe8ba58679868b2d2e68744930a9ea852526aa694394df42ca8698c15362071724d960a545c84bd2fa40c5e1739)
(br 212
(k 6 11 0x1335342f6432f4a50b2525264b1714b97c0c99a06a18c72f503ad92f57d5b3fd164dd7d415362cb172435f4154d4d4b6cbe96165a5a07173fd9613352d6650a3e1f6f3172f4c296a40c861739)
(br 219
(k 7 14 0x2d6a1c84c74a4a5bfc82a972f25f03242a4a4a459364dd2fa5c5c52e428bc2c9991767a3e5391604164eb3172caa4aceff5353522e9aa4b5323f2fa59534beb623e99a0717296ff6582852a459031754cbd23ec3a4a24c861739)
(br 226
(br 156 (br 133 (k 4 8 0xa594230cfa4f63e24ef3172f42f5162fa4b21) (br 101 (k 3 4 0x93a5c5d03) (k 6 15 0x23f3340d430c0a8b652c62eaca0aa6a6a4843b97d2c5b14b319868b20a45d05534b3916ff1432fa5a6c4be424bd7a3fd5f45a075b))) (k 5 6 0x31c89c85492430b2269292f4ce164be971714b97a2f03))
(br 156 (br 133 (k 6 10 0x52c459022bccb599422053d8f893bcc5c89a9aafa5e8f91f4be2f4908147e2e494a1a4af48f8bd458be24a4b21) (br 101 (k 4 6 0xe6a9a6681c5c8fa2eff) (br 173 (k 4 9 0x1535248fa964d8ee40917212a657d8697af503) (br 77 (k 4 7 0x67a3f694dc8ba6aa69357f8a14c6a62865f4b) (br 61 (k 5 11 0x851e4c1a5221a669d47c6122ea9986a6a0a7fb644d54b4e93257b3c930b3a5a07ab) (k 5 15 0x25f3350d5357ca6a6a97aa60691162f65235592c44ce2f5353490c15352932f25d2c5b)))))) (k 7 15 0x14b105c0a2aaea9721167492529ba8689b1c52dfe5b98697af497c0c90a4a496d64da971725e5ea430b2beb9a064153645d4d3fcaca632fa592152503ad99625e99c5ca5c86163d11363a924bd7a454cb64c6794f5d17aa4d2e422972f8183d49492dac9b15197d2e2e26717297218581482a6e45cff2a298a422ecbe9641497d2d3620acf15c9b206b129ef64bcbd40eb66592f297212f61659))))))))))
(br 156
(br 37
(br 51
(br 101 (k 4 9 0x2a6819be99ac51545c8b96681b6493) (br 165 (k 5 7 0x40c5fc7c90a6a81ac45fb3c4b99e33cb52f9369312f8ba6a90966a7) (k 6 15 0x4333c8f863966d937cbd47e46899055ce661fe064cc5733ca7bd96350d575ed7354c97a7a82ccd03cda2c2956240db221d26539032c4a7bda6c255032cd622159e484bd40d262cd4eab)))
(br 101 (k 4 5 0x2147d1364aac48296681b643e8c293) (br 133 (k 6 11 0x14b5ccab9b24f5425c477bca3f171374bf3abca628fd24c5a628fcfc2954e588c26cacc5cd3149a9257a3f210af3f8c258926bd) (br 165 (br 90 (k 3 5 0x2fc6f37ccf166a7) (br 130 (k 4 6 0x951024a91ad91b26912a85) (br 151 (k 1 1 0xa1) (k 6 15 0x624235898ba4281c8ccd9635f11fbed948bd64b71b28bd4ccf08d595538ba0690d1c8aacaff0bdbca9335)))) (k 7 14 0x5e8fa4aac443184cf090d0d1382942e694744f4a54c4294b05bea062cb4354d7baf88fc5d352f68fb1d2140e4662d4320b3326a90c8d03cda2ca49b224cb129ccf17a81b64a9a86abeec5399f7b91867d946cd4c4aac5bb227ab4be6e9b)))))
(br 30
(br 44 (k 8 15 0x33cd92c46396705242818c72ccbd40d2191a0a2e6932dd473fc81a3f231234990b0545e2c67945496465096a364b18294916ea7184b145dec59d219192345a065ed6c4a8cf639668191753d255e92f126a528a82ac4589443169ea4e4281c551629cbf144639164aa428187f214c75ea6c3633c539268b158ff0e29333c23526348b78190a8b4bc774b16614a46b1c9540cbdad8a717a81b66f620690c8cbca8659c15365b0d959a524c67ea487d2d44296a3545450926a58b84d184b124d7a4c515296430b08d6ca2a2f4a58587f308216f23ed4d654846942c8d26305116a14995128a82d847d5957917a348e23edb562cb) (k 7 13 0x4994f230bd49986829032072344d73415161d9212f4b340cb78b14e414cf29d162ddec4994e17ab10c71f33ca70692f88e93458a733c631dd2c8f92f8196624d7aab1172acff48c90c156245e2a31d033fdb247c45a8526cb))
(br 23
(br 44 (k 8 15 0x81b64cf26a908ee5e9235cd8e694b557c7682d6c6caf6b9a268188b99f5353d1f51d7baf91f0b31fcc76ca064d63f8b44e465ed7357c6ca3eabc8d03cd8a4a3f21246b9b1c59e469aae689c0eb68b0cf364b14a96616eac8c4e2d7349c5d531138bd1c47d138b98e21e0690c8ca9cbc6162ea9a929f89390bfc50a4aa4cd5174b06f23e952e629a268b226778b850a3f17a4a7e294a1142d92bd6631cb317465254a4a3e7d296425ec2c5188d6c895234af2f4a35888fa2c8f9bd2622ea7a674b37d42cb) (k 7 15 0xb333c24e2e97a6618e8fa6a24d7a90e2cb391a264d49347d138194747d575ed7320b3340f368b24624d7a4dd2f47e062a643c8d2f4cd6640e26ab090a6a81e2ca9a5f7314d13459661d8b355d2c47ca12cd626c88b1bd26cb))
(br 16
(br 51 (k 7 15 0x14715d1f14ad916652b3ca708d90a4c31d7e1191f51cee299660f2b11d88b2cca52bd9e53dec24d165b0bd255622cd036c87731d2653881b651f29ef69b07fc7c81cf547588ff4d46f8a99e25ccf17333d165f4994e2c49329d374b121458c640d2a2d5665eaac5653523eff12a5998e6f1665f98ea5588a5bfd171862a2668fc5cb340db247d3128526cb) (k 7 15 0x2b294d1485494bcc542490a1f45d166a5254852f4f229c6136453a5049c0c3f9b29b16f37d2994294952f4f232944528ba4292a1b23ca92954951a26e81a4c5711a429fca73289528df4589b2364794a8491551a29c7f428935ea8422c5f936c740caf1dd262bc932959e24d4eb510aa489b658a52553f50cb36c96b05))
(br 9
(br 51 (k 7 14 0xb333c8fa5e898539942910a5ea84b59189382893b98149425ac8cbdc1573cda2c5e966b9a264be065cea6ab1626c96345d2f47d0344ed23fc5d24e6e9b2e68192f8f879415621ecab26c8f498932ad9e26d4f4b07d295626c926cb) (k 7 15 0x15933d532dd474d46794e58a7a59ccb230f685dcc4a8cb3712a4c8fa6794e6c8a44a8ba16962264ca1e57a14e589e54b7d0951747d294f23294422d4a22c4d1fca7428c35ea844c90b26c47d2d260f691d2c57a2e52c2d9e53ad44b8fe2c4c23c8924a8b3162599024cc5caa2e8ca26c59b645b32d4a216c71dd3f2051525535428935256b05))
(br 51
(br 101 (k 5 12 0x8518479a3852a34a12a917b9a624f60ab128e9a94a7fc542be2e59a06d92628f94293) (br 165 (k 6 15 0x2c62eaf956a69fe97c7c17e8b2ad634723ea4a073d1354844158ccc4957a509472ad2f8fa07150be439564d91e9315640d665fb3c33cab18c9345936a7) (k 7 15 0x23e772cccf12608e9329e86a3a3e22ed5966d92f51f9192126a59c157399a26242b3c8d3544e0651cb9ccd1f1664794acf29ef647cdf61c5ea3f232e73323e6794f7b40f368b2c697aa68989a94a4aac42957a4a96681b64a79186ca2ac72ce0a31d1740e6e4bd5344c59c1537d589516681b64a7bda6c3e94a48493242b14a8851f431a949581897a9cb159890ac51524d7aab)))
(br 130 (k 6 15 0x6c94e58a7b2342d314546ccbc459366590b52ccb136a5de567928d9a193d99a5f1703bde49b32d6750e2f4922e85a2a98cfca4cd4234a52546958b1a8a967b290b45596a4c84254a56c996b3) (br 90 (k 6 12 0x9923445c95859164d94622d7e31c9bc19352048f40cc7a5a4c6197e5994a22c5b4995ecf1172ce162ce9645936a7) (br 80 (k 5 10 0x63ac4930bea04a5175b23ca542a95e8d09a3f94e85126bd) (br 190 (k 6 12 0x498cf24d3181a9458af43fa544a4d9c289aa2890a63858a94a22c971e5494a89321691ac52992a3445845d2ccb49a1610f4b17452c4cbf6c89b42c8b2954e650b1529254552a51) (br 40 (k 4 10 0x28a10347d6249a94bd12695d29e465) (k 7 15 0x254a71f4992945e9246c8ba94a14b2a2a1370316ccb24d4a26915114a55e885a27654a50a4a9e430d262b8fe136931fc2cd4a268ba5eac4f21519e539b229129a2895ca8cad853d5e62a48c791564a4950a564a50bcd2d5f4de2f474a44a9254f4925e89b2306a328bd8a92a0d0be4a64ab38648a92a3294a310be45892d92174a8d))))))))))))
(k 8 14 0x1494f48da3e9ea4a9795725e58c948f99658a4b3d908cf366929523e25c9332c929be9e92fa5ac6a1c7e4258d3344e928b143286a628505589aa32c7729ebe47e8a112498ee538fe29d9e2c47f33dbe8bbc9871714546c2eca53526b17485622bea5d849ba97695652126b311862a22e43a6ca52bd121dc9b21caf23d2626d6b46db2bd126618c34851f44d23558a71866c94e9bbd890dcd1345c89df55fb592f45d3526b13a593d2856748d298d88725caf2ad9703))))))
(br 130
(br 99
(br 142
(br 143 (k 4 7 0x514a5a9aaba7f3104ea4cb38593f6199749) (k 7 15 0x579973127f39484292b5bc83ea4c652149cad49096a39b29318a80f29f499f45e53149ad48530c2c1476998ac226290a924b85a740c24f9e48b304af2761691a9c2149d1852a4547d254b290859486f2b7ab6b2ac49ca5ea4a3685a46cf17919cfa9f95e59c22d26b596e7d0253ea043ea845f93433a3657974508fa65a48b388b3eaba1172b4e52fbcd251a09a428253ed253ad9))
(br 79 (br 133 (br 64 (k 4 9 0x24c7311a9b22ca314787264a704344d26b5) (k 7 15 0x32c53892dc492d25213e8ca1ecc15a9252852a4e93b45d21e292116b53c7a4c23cf2a494230d252c52a388ca4edf41bcfa6194e309213c9521f47932932494994a8a74ed641f5263d8e65193661549485165a94ea5)) (k 6 13 0x364cf16724a52de5836c892b6465b293a1f48b4ad178aa3ecb1264a93a8a8aea309d8f9b28a99e4e67624ca71264ec7c5bb6656c30c3b0ab29c94932d654e94e2633d27b655899f13)) (br 149 (br 133 (k 7 14 0x2156f606e3454c52145449716598792bef298ce457d7fab939bdade25e5fce521c39454f58d2fb6512a46ac4d9b19871676b30e7e6096452542286f2b393b989668f88fa5e7910c8b3045fa6f3f2c84c5994632c9b30ed6294c3be86595f3955d219188491837a2f6322d260ee933986f48d66519961bc9cc8d862f22e11b791f465cc567378b31f83fa2d3f2b89ec8d861973159c49acc2da465fc7c963d) (k 8 15 0xb332c22cafa9a2e5b88361a4c9f95c4c526610c1619574ed494c67aa70c3b0a42989612a539237499e8b326cc3538c3234c129d06b2a743eb0ab693b24a61a6b814e67a0b79c93b3db2a42b109ade6c2b4a42b6ace9ed6c7f9165b8b5a4ca74ed233fcb745d662e641a4ca709341a75236191765c7c91aeeb5a76b2861a557114b5d9ea9a2dcff51461c6c61c7e924f62a123529833d25e1676b2967b4956ca4d942969379928ff14e24e4a24d866707fa96f250ace4796641a2c6194e41a74929873f2be72d9)) (br 51 (k 5 11 0xb124a9bb64cf0ff4d5314552f8999e6197b29d6f60c22caf6c93a53cf4cf91a7739) (k 7 15 0x2344f616b51b253a2a49d2f85a766190b4f64665a2c48d16ada9665ef442d1658a2b990bcaca4d1843eac6169e9e497a4e8a9319e93185cfc4ea7657849cf565184a4a2e90a742767ab10c34955d9ead2a7a9aa4a6ea291730e72d91863db3ec683)))))
(br 103 (k 8 14 0x5244f9669d13a8527a4f93a0fe9d56aa4d915d90a6a2da62c109f65a464e49f5998661cc15599c27c9d3649ab0596a195627d1d858b313a4f55245cb36cce458d9655a169f1494853165d1e668b24259859a3f331669a9bc8b45d9616690a471d2b49f85abc98a724fa3a474ad27c5993e30cab569579ccc456a5e9ca6ea5c964213a6095ead4e66b272429aa2e45cb8b1aa3cd48f966a3a869b85c67aa92ccaf3664a51cb59ad2499a6e9ac853e047cf425184895493a57d243f93a5a95f1728721568a492a4f96690cdd2549e3b1b) (br 97 (k 6 12 0x12ea913e3c9524292a9e942a309f47539a4a2e28c9f1dcb795b64a4a2e95c2c4b841a4c99a3f352dd3e9d2724e946b1) (br 101 (br 139 (k 7 15 0x834ed1348c22db223e59a7c834e84ed852160d2c4bae689dec4e95247cd94557b4b99c27695c7c6fa596e5f9cd6f09320d3e27c772a4ce4552f1b08b27547a49595b64204d20c9f45b649d9cccc12685a7c6f20c972fcfab789f2fe6659942a31335be7227d624e93b48d2113a58cce3e4749f23a8927566af) (br 174 (k 5 8 0x284a93041f6c29092130c54454fa89115535459592b2be72ac8af47692d9) (k 8 15 0x485634ad272bc9c8a928ab895aa3c6c2fd87b195b1fa490b51c2c55e58d4654d47609494ecc4596162fcafa9ce65654d4b26f470c2ba963710a9de559bece5652e74d644a9a96a6acaacdb4bc912b295e5953b49908adce5594f489d266b3317e27321304b34ae162674930454e66a4a8f214d63e23a894f42cd2b44c2d5e26a9f2ccad2144fabd62525474749f292a5214285792cec29eada1f6ca5bcbf2be932b6cc948ea72217635fcad27a9ba634715e4ea63390a985acaada8e8fc769215e9cc2d472745195eb12db15266a3c7e422677f5c53951e6b4f))) (k 3 4 0x25c9b09f6ca8cab)))))
(br 145
(br 86
(br 103 (k 5 8 0x1795a93a57c845f936a916a8997f172768d996618c35a95703) (k 7 15 0xa3194d92a57e57849c5ca92f52e4ac44963171f51acb2ac4395657c0cb509d485132c4bf2ad96b717a17a8b486168994611230c7d0b08b4688d3f89655946b16593a2349ea5292c5ca9146bd40db25ab7c0a2df0a2a2dbe3d2148d20d624e94ec3))
(br 142
(k 8 15 0x1355b52a2850aa288d928c337cbf5d5454968e206206aba3b7daa31eb6b1081d4539978b54952a5889ad3d79494b1659aa2ad7e2ce29e5ec725eb396303618b122c58b2c81b54c3156254bd2a4c74494e61afdbf1f089aaf2b17aab98665c85be4c543515394ac98a87674844e545a894e2549a30945589658f0b16f42d3963a066fa8aa8aea6a8855452b2f64ad915e8f9b2272a8c95455742752a97a26b56385954895514d528a8d0724ead6060c7c1a0cb4d5ca7098a0d254aa264399441b0abc9e4a8a62b090322c954eaf2b59a8951944a8f4790b140c95c2aea8d206b530a32aea26f5740d6b6d9097ecf)
(br 149
(br 111
(br 44 (k 6 11 0x1470b18e5e9aaa714a6a91a284651e662284a59c93d948a11e52992b646189ea4a9a95e952f4d55086152545a947d354f24f495166a54951ab1) (br 51 (k 6 12 0x11f5090690a2cb190ebf23eaf1aa4c8459bd62a5a425aacc166b165892acdb3130af3d90f030d532d6253aac51d6251db2c3) (br 30 (k 5 10 0x55d1f29c2a2bf4f68a47d2a9298e890d52be7a2864ad90452f68ab1) (br 23 (k 6 11 0x11f0b11e67ac193d51a96a11863f94eab11f45a2e63afcb50b32343c946a16c86acc51230d3a2a6a3cf58352e3e83) (k 8 15 0x15152e9aaecc452e634513158cd4aea52a6c849091fa8a773d49430d3a5393529531588a5143256cce41623fb167faacd920cf2214954951a12b3d4e458cd5422fcc35aea4295354956231d4e5144194b3d6cdc4419aa9a8d910e5fa9c929aa5ea6ab108398a4a9ce649a9254294a6a92b512bd4214e448fe832aca13285892b392896a12a9a94b392d53a130d51aa58a8e6ccc696ababa18e4aafd4b13b3da284ecf44a94ad92c6724f66a2ce4a26b3d2c4b195ebf94a4221)))))
(br 97 (br 129 (k 4 7 0x28f2f47c8f142589b24b2acb5) (br 99 (br 143 (k 3 4 0x28b3d4bc9ea6ab1) (k 5 15 0x2de85d9d134853d28a8d2d5af07ca297a2f0fd9f05eaaf6f589394e94e85a7a8f181509b32f)) (k 0 0 0x0))) (k 7 14 0x27a29452cf5256c85791b212ae9dac4516773d1399ea962d65e58c7c4996e41b65664f4d91b24997a4a93aa12fd4625e50a9c992d4b781846a64ab8bfa2a9c9e97f25093b995e8faaeb585b1cd505091b5151557162599b244abc6cd2e4a11f63e1d6f55c4b11352d8e6718e5fa8c9caaeaf8b8508be5f8fe44b1d5752c6a90aafaea06cb)))
(br 163
(k 7 14 0x13a47d5e51b2c20d294f59651b7c37d065d6f29ec844e9be1069eb2e4267aa44e8bad4d176fa42bd15e0a79e93a6c9576088b29d5e836795d106cf5b8d933cb513952d214f6a6469aa836f8b561c0c979aa274909bc81c7c7f0de92abd9616da99625ea42cb29cd516253aac58a42c36f9130a7468ca3c8af55c0c98a262becea1a7b2167853986bd162ae9b2cb33d7e67)
(br 51
(br 184 (k 6 10 0x5e5836ca3e99cc5510b563a073d163210bf8fa7a99898ae6b16592624d3d2d58614a14df49ea35692d59e2549ea77451036598e67a95b339) (k 8 15 0x4bc30db267d746f92f4dd3d2ae67ca58e186c754d4c47d29a9893366babd19e6594b22dbf0328aa5a771718e6199f2106f25d3b5995e1444da846ca3e652966f1424d9e49ea068d2d58e5589323e9994546a74496622843d1be57a4a8d5a4aab10af4cca38b88d2c4a3638df81b659618eb129ca33657e27b454942fe5299cd4b56183d12a5294448596898a761a34469e46655257aac61ad4bf67ce44cd614a53da9a068b8cf9085293dc2a8a9ab2c468833c8af5596acf2529eb0c6cafe737f))
(br 184
(br 156 (k 8 15 0xc733c67adb5110bbc99e5a9846398667cf429ccf9e8930f2b4b3d0b4f55130a0c1f4a54184a94a595084b97a952948346ad2b10a14a8ca2850a18e8d2854a27b172f5032a93da89172ccbd57b643645522e81a6b512bd422f4bf30ccf3c8792bc4d3674a4f535b48cf37cbf30d6a1310b296fa0f25fb1c555a8c756d0b18e41a34cf5a5622d49a40ccb9e811659175429519450a1432a7a50a948b97a81954af6c884a88c231cc333e7a19e53cf467985060b2a16946192e579068d5a56230a9ea5485142a517a8195432afb512bdb22f0b5bc90332dab1e453abe7a2694558945214a56c92540ea23d081c7c90c2d8e2c51f42ca761893658832fc85ad5696788529481954af545b24b) (k 5 11 0x10b24ccf2c6a647d8e364b181cc5510ff5b6a6294b581cf49e96321))
(br 191 (k 7 15 0x376bda36a597b531454a59e6fc0d1710b658af67c84614651624eb2a50a95454d5963657e206d9274a7618a5494b52fc45a06275be6c90357a0d9e22ecb16a429b24e93557b3cbf30c5e4946199e5aa2c32d1787664a2a4a79206af1e88bb2c4e94ec322ebf2068bb3c9739) (br 65 (br 205 (k 7 13 0x12f18665a7a588a36ce1c6f9466c9544ccdf4aa8a37d4a5aa6a30f569d0df4a9452a9453290a5a8b19aabc58a6685e6423e9eb2cff33c6597e61aa6a633ece4e54d514b3a6f2928b3d5ec28e529ed758e2b6a5a76cf32c67a7294b7e0623f394ed3351569306b3ca62e4cd3119681cf64363) (br 212 (k 6 10 0x9dca54d07b29cb14be064bd8f3d25e8bc94469425b5614a94a234df1ecbf42cc35a8bd27717928c34be6b39) (br 219 (k 7 13 0x13d2c4c34bc63863d464a53e8a31e5233ccb3fe7b5315156d2925f3d63d74496a64a6babd252a8a8a659be29e7b0313794c5cc2b2abaa9a40e7b2132aaea8a5355d24e89cd497d16f233c81b652942f0a364b11878557545b0894b3cd91843c94246ac64a54d1718e6599f034867b39) (br 156 (k 7 13 0x10b08d4e8a36c92658a16cb2dc365966fafd2f1138b8b15b4a7818df90a6acf24a1973d4a4d92751a24ad94a4cfa98952fa46c9492cd56297b1c49c5b29cd96785b26c67a3e8b23ea8a273b6389d42dbec3) (br 144 (k 4 5 0x1335354b21699cc465a073d) (k 7 15 0x13b52d3d4bc9785ab1e62a6959a288db1e52252aca54816167a52c8fa7a94b1ca2e6443531bf7b1864bc4ea3f5363aa4a595b544a99872916b3d63d7421699cc46fca6a62fa4694329aeaf48faa29495b9d931a2a5e33cdf32e7b03125a2a66a5a7717)))))) (k 7 14 0x2fcbd2145f8aa57935a89944297a7f95e6f996294b1515355f99e791954a5512c6c2bca7a364b127a6ce954a4a481cf68a61d6760c5ea2eb15453d92a34216caa536118685cf4b14a97a31cb11162ab654a58452cf68a2ce58b1cb72a6b38d92362e58b2cc32f64a32cc39aa8447c89a529ea42bdc2d8e42d9e276cf42d86b5)))))))))
(br 155
(br 103 (k 4 7 0x49a77131671b42c54966ab0febf) (br 111 (k 7 12 0x12e6caccc728ca3a764ed471fcde3d8ff07f2bd3eb113ed9256a39069d50b2c51d2916c8ba26a14fa76318f70313a51ad4bf0a36591217a4aa66cb08d6592eb3129a395a9ca569dc0d62538a929d7eab) (br 101 (k 8 15 0x42c89a3ad90ba474ad51d39b4851a8e9f0874ed274fa0d393c89f1fc93469f485a8e42d473ea4a99cc49da2e99863c2e7242d174963ab311d3fdb25246ccf5138b84fa3ad99292b40e524a66611d6ca5c7340ca32b93d8586c952519f4a3a7295cf52942c85c95333f8c71bc2dd1d20c9f63c5d3321440d3d8ba4a99abca358857c5c8bccd3aa116e0a34f92a549e44f9528d5a4fa23657c5d33c587325c27e2e9989592b64999fc57ac5424a53398afc448a949a16588a925cc12be66ab) (k 7 14 0x10b2ac12e5e4996e4f5214bd6a11d6c96317136b71464f96e4dcbc8ecee261369f2d49714b8ba5f3916b2b8189eab7634ac5862b1d8d82e7878b8b29b317a895ebd93a24f652f4d955e7e27e4ec5d3149e933913e4093f22749499132c4e63d8b15984b8953c943172652551c74285663d8b149893518c5a4ca35fcae16c7))))
(br 95
(br 180
(k 7 13 0x6c962c35749faae8fc5c538ada2c973658665a261743ca0c4b85b7c25e2e5ebfc16b1b9ab3c45cdf65849d2651c75431274999651a7e16c70d9899be365156399e3fca32accf8d8639b29f33cdf51c6fa7f3916b6f99f1d858ff1829fd744e5b25899e8f89f50c5c6cb7d974b)
(br 185
(k 6 11 0x2ac6ca16c31176ca8e8991b858df58b2caba4e4bbfc8db3c3fd9624d4312749caccb85b1c63a8e13985b1ccf4995637cc746d46364cf4ccdf115bcb16b38df5099f173fd974b)
(br 190
(k 7 11 0xe614b0b51b7c4ad26a1946c733c216adaa6d96fb0c8f94737c51b0c44c5e16cb0bd4d5176f9fe67c4c1b3137f9176399e2632537c50ace4499f1753467cd44ae2eb5bfd9628e0de8b2ad5a4863adf11f9c86ca4ca38eb1c45b3e174b)
(br 195
(br 165 (k 6 15 0x498d94e5632b5ff131b299a8c12651a7cb2a3f1d63c2cab0c5a26d9485152251f2c62ea68b19a88d947175adfecb26a549b25ab3c56a3a6595695a6adf) (k 6 11 0x30c4fa168b84fc2e7a58a6a8fb2c46e569cbfc8d91b9ab3c23a4fa4d43142a38590622f0b47d96c7))
(br 200 (k 7 15 0xcb33c8da26658cf6319e65ab433d6b8d9be89a171d05adaca54d5be1631b49dfe32d0b63cac5fc8385946999568999e658679bf0b45d2f22f1332ec6338df32d5a26290bfcdf4d52f95865dacb74d63b4b) (br 205 (k 7 14 0x10b30c93263131862ba8bb2cff33e3630c938588b64d67a18d9596267909722d176598622c9f3659e30d136f8cb63a343644faa5964ac676f8cb28d8ea119e6f98eb50933e8cb42d1b24d338fb16988cb46d0bb3885a26c7226df33c4e62e9ab2cf232cdf4c43fe168d9968b196679bf25287674688bb2c8ea72c737d4242d1328cdf33d6b4b) (br 210 (k 7 15 0x13e95a4ca3639fe67c2c6c93149a3e45e16cb1bea999ec30a3a4295a7e9ac959516317575964adfe186a9aa498c859f1b0b14d5967f99f1309f474ad44c60a0e1623a9c906c733d2637d465590b262ff33e363fd1f2acdf9595d494565396ca3e5899f1737d965d6674b) (br 90 (k 5 10 0xa5b04256931274313e8ed2e1689b1cdf33c46d9ec3) (br 80 (k 6 10 0x9f6ca1627d264ccaf58b2c27d2b45db258b0c9aa2e7f94697a3627c9b28c25d271d8584fa4c22d2639b2c16526a3afb1cb58a79a94ba38cedf) (br 220 (k 8 15 0x54b2cff30461b7c85b1c61a5c58cc74188fb2cff31e56152cb33d3e37ccf8e9e4898cb7f95685a5e8e8cb33c6f9fe65a5f631356599e859bf4719c9aa5f2b474f34b14b859566194b2c4cf65b0237c90aa4c7ab8a3b2861b7cff31ca35e8d5254a2aca8a9aa8d6c95e29052b04a36599e30ccb6f90b63885b1ca32acdf33c4862e8eb2e963d0a56f98e26b4722a9aaa298cad1d3c95128f611976326a98ac32b4748aa628ea36965108924cd96599e2acc36f8498a70b6388ec2d334ad1b18e67a4cab12b8ba6a8eb2e9665) (k 5 13 0xcb30ccf226df12639b1c1b2c18f66320e1649a66958bd899564e51d3fd974b)))))))))))
(br 90 (br 111 (k 4 6 0x59b1c16c8e9ee0655a16cf) (br 89 (k 6 12 0x13b22e9dc7d2f092a4ca18ec2c49a06b188fccd0b09f8babe9aa5f039c85bd158da4d0b47d034d63acf1034fa3ad521633a56c1) (br 81 (k 0 0 0x0) (k 7 15 0x10b1512753f9cac68e89358d1d458930fe67a2c44d2645a7c49553499371d85b1d2b22a8fa1618e9317d9f1b23e8a89dd8d7514921d214f92a9d46c4fa3a41a2d9f0304b818b624243a7d4726b1d4591322d8e9591f8d89da3ec78591529d1740d1f46d0b4d8c77fb0451d1d81a16d523647606ab)))) (k 5 14 0xa9059b2d629597a9991d4494e85b7cff304b72064590a40c7f46cad4748b27d824753927d52cf)))))))))
  · exact (br 80
(br 89
(br 109
(br 108 (k 6 10 0x48c4b94e9d4151b0aa84a3637e6e4f9375151b82b343e8ba2a8ca368ea52b248dadc9f85329c4e92a519f4fe0a67f29e5ed3) (br 133 (k 6 11 0x2af3f46c21ca79f83e9c45a9ecfe97939245fed30a34392e53af44b8d353b241bd3f4bd2e4cb0c9f) (k 7 15 0x5192ecd26eb52dc9b90255b4cc31239c9122729729d869d24c5466e918df25ca76989d5b8cd6197ab1149a0a629292b91841b7d5d0ac959cc9125d39475a64f8d329c7f0979bac523668b129d8614aa724d9329)))
(br 97
(br 111 (k 6 10 0x255399ea751512b4967ab389d8992525563412ac354931d44aa767a4ad395892b2c49166835b2ed924cb189c8c4f533456724888b4189d5593f05) (br 99 (br 100 (k 5 10 0x1368f907051ac2ba1635c4c4ba9c93113539268d08125c836c94ecd) (br 145 (k 6 11 0x42c19d03259562ddbcb7e3cb7d3c2ad0316d4e4955585cbc29d038e88b9590658d29425034e5a34945f1f12b5389522e16af) (br 130 (br 141 (k 0 0 0x0) (k 6 15 0x24e58a7a8a9b24d9d46720c8ace4499274967a8aa3f2b057cad2f6c9622bf2b8faa3631269aa575323a22efa2932b27f1db58958d6458ce6f13d1f49c2c25daf20cab3792f53c9f13)) (k 6 13 0x10b27a9d0ea4ec544f50b22e562de768da2647539a797559c37a57139f89b276a75bd0b97841cbd672573d4d55f4108337a5eab)))) (k 6 12 0x13337ade53a9e4e52b9788db653e12e9d29d5f412ac4b96e5789e99aaf53d1f16d2f2ad4f2322ac9)))
(br 111
(br 105 (k 5 8 0x12b52c9c89d489067b16b3a92241bfc1cc962c4ce3faee4d9feab) (br 94 (k 4 8 0x1291234e4b12d6528f89ccde2acd) (k 8 15 0x1533d1e44ea2b134149aa664dd057f95691923949178f9694a5058a92929c1ab2947e5648c8d05449372ac7f9572b1359ba0a9f58b341532c4d54a65641a06489ee469b9234dd2b2462e4ad334153ed90939d9fe4f59b4a51f23f4b4ecab91a06226931bcff11f4a67615c8cea11f0ac6ba5a4cff2ad064a4246576ca528f8d648c6b47d164d8d94a51547c97170e61b93611a40a9cb125906ab0ab5cd62b296a94bfe56c7)))
(br 127
(k 7 13 0x26e4648d415261655ce44f49cd4454a7329a0a3e5583999a54e4485a529ea772544e462749dac51f82cac4a676558a4a4a91cf482afea4c7c2d683299596355d1589a368312b44d4e448a59492529c5328c99859558ab24bd9498589b42d6b2937146cea2c4811d6c61ed7142d1b4190b2752242d1564b4c9f)
(br 79
(k 0 0 0x0)
(br 99
(br 100
(k 7 13 0x91a1644a8c491c436a649315248c92a4e91a2f2f2ab1d6c9512a32f34d1b20b3f1fe161ac5d4163e0ab254d6527d08d24cd61c5491572597a0a4550b1b626a527e8d91b31a76978de1bc7d29e1629d56cd)
(br 142
(k 7 15 0x1d64b350c45925571084a5525919172dcab6996a82c7cbb93a939494e5855e49dcc67e24e9d9bebe5451b2794b334bc953052ad2334e3e0aa668fa4d99c533f84cc14cd57c2ca483aae9550cb854950254882ace89a5f4961458cc5aa495053685b927494c53a24aa4a059ad90a72d489164b4a646999ad998aa29c857aa45928289b0c5466a162dda659d25524a31094aac68329)
(br 149
(br 143
(k 4 6 0x10542c53a172329626e46932d684aacb7)
(br 87 (k 6 10 0x9ba048d48d3f539172f45c8aa4a25f37504a3416162fb0b9d88ae1c399528adbdaf8b84b42daf1fe466f) (br 159 (k 5 10 0x20ab4a82af95f9b87f69c2c9da16ab1a137ad65ad572f276978feb7) (br 63 (k 5 12 0x45a94b13391a6f0df2309b33c2c22c9b33a4c4ec9b33aac530da16d1b3a8b2b7) (br 151 (br 91 (k 4 7 0x5bc3d1648307dbf2762f) (br 133 (k 5 9 0x18722cc391624b374085e1ee84a8dac9ea62b9c8ccf8b78fe26bb956d3) (br 85 (k 4 7 0x58ae7232249d24b151419d93729) (k 6 15 0x1a16cd3507c12ed62ba6a04b5399c2f1d433a24b14a5155291614f13358d0d8d3526e82c4ede6f1b23664a26f6344e7b23)))) (k 6 11 0x19d0b1d491a2e524ab85c4c09e8192e46498b18bd8d2716741676415294f6c64f50b1d6ee2dcab42e4f5f2be8b92619c231cd1322e465591385ebcb198359cb1a3705afa977f))))))
(br 156 (br 65 (k 4 6 0x16f4bc4f27657c8c55c0cd3) (br 58 (k 6 13 0x12344c2b22a94a3f3b06f13d2f899a66b15e9b1051f49d226b534d022d525be91a58838a047d079378ae951fc9b5294b47d2615eb9aaf5d47e470b) (br 37 (k 6 15 0x4091aa7264d90a2b124cb703652397a3e3f13caf858c629c9d22cde10d1f2163ba9d325886f5592667) (k 7 14 0x1fc6f2c43786f13caf85a949911a3f98c2e8e24da4c1cc9b85a464c962216812c49926cc613a3fc2c8b3786f1367f47d560de27c4d4f08c37a3e3726d26672464bd1f1be163190b1f5261cc37558bc22c9b8b92334ca318c2ca648d2c6161fd3f47d261fd1f558f4b7)))) (k 7 15 0x1174bc819ad7b4ec2795e8fc6c8b156c7ade9789e2ae462dc8faae06698a5c4cd348d7b22a4bc7f89a468fcec5ba6c47caf5f502b588acbd31495271acde57553919270b3a8b142c545412bb793aa644c9240de49a54315c4813ab641d5b224d25092586324c3549354a926ca12752dcb218c931bc2589b3188148c4b10291a64b18585248927a2a54c2c5b3784b26d267524689aaccf55)))))
(br 87 (k 7 12 0x3346b0ac5b46c8b946669ec496562751f91a66bd84edad7b3dcbc45c7b46e2a6c81b1293565f2b62d7b48d4e8709d12d025282490c79438234a53267a66c5ca319c8eb554e1747921c4e67a9528d330b) (br 143 (k 6 15 0x8b258e6a716e37012e2e8596e1f538a7bb95c2f2164f22e85956670cd859565b9dc4ac5b46cab5b9fc5b923a788148cc9859168da5c9b) (br 39 (k 6 12 0x4bc9689c2c9b0fe26c2ba667b16f4c5623f8a72b22e5e0bb6b2945ec8c7785a1c4bc8b439494fe16a70e64e9aa14643cbd331fe5612c5b1ee720fad9133154a4d58e87d45592b7) (br 63 (br 75 (k 3 6 0x48cc93190e6b1aa9b) (k 6 15 0x16c6aaac2c8ea4894a648a23e86522a81ca43546c811395251664a12ab3388b29c8d1f492123326733d0d48d2986cc8ca5324f66a845936814a51b51a1c16483324d614cf62d956b7)) (k 6 12 0x10b18cab1225a8e68712264a5c9994eb70c944e16918c620c48e1622d0b6c9623f16f60d335891222c9b6ce3ca4c0d0e256a59171707f0b22617aac559aa4587e51a1d4e21c9753d6f2f)))))))))))
(br 109
(br 158
(br 91 (k 3 4 0x48d0509d8b8fad3) (k 8 15 0x1355c428dfe15c652049d69ad4a9364ab1322c91254a1219a8b1fca32a4751a645a123d9c90904a48e2f392583a99aa31fca9274ab13b918a61dda6276279bd464b9588b25ccd274499624ecd545153251d44b8d24bcba589266fad50541847a2c3e9fca94fb1c5490213aa93ab0ab28cd9a884aa64a1494eaa60a52956c909d2a58e4ba4e4e6061d48316c41a74916981ed3a7519525648c71524aa7529a0851a748f26292d460ac3))
(br 108
(br 91 (k 3 6 0x1024784a3e93ad3) (br 88 (k 2 2 0x16495) (k 7 15 0x69a462993a1bd462946f24c48d279ca1298a3446927552c8a54159210a8d418a1a2ec28faae9528d10a3ea05254c4938e884c9d1d4953ec710a3e8caba92ac2af298a4a13b1d11e4ed06aa53d314945f24b2f919256492318e4ec9c95d243c92aa8c960ac3)))
(br 148
(br 146 (k 5 9 0x12e28d526fd04ab2d4b1aae9f9be4bcdc6488b54a2f2312f4fe2ed3) (br 164 (k 5 9 0x4758e559925b97b372568e97a5b965619934110b51b82d3) (br 188 (k 5 9 0x27d474742ca649d4a55e985215526b575ae92349e6b61) (br 194 (k 5 10 0x294bd48cab2c49c93e48ad4b730c8ea72b2a0698b4cc9) (br 200 (k 4 8 0x4a94b95695755944fcd44fa3b31) (br 152 (k 3 5 0x2831d49c95c8cd3) (k 6 15 0x2f46521463a95654d4ab2c4a097aafad5232dc819355d49191b344aa46afa6ab2b0c4ab4a52acaba8a55d6ba9ab4c9a94ac9)))))))
(br 133 (br 152 (k 4 9 0x3aa5644d3e8eb1cb130ccd1164ea7ebd) (br 146 (k 5 10 0x69ce499524c927c5e98664a4c4bd8e47a8a9bc5ca49927d116a9) (br 164 (k 4 8 0x31cd32f449d8eb52c2c35154125705) (k 7 15 0x2ba52aca57d27117639ff2f48eaa5944dcff97a4e5764755c28d3193611a7373fef3390939cd3491a3aa6d44639395e98669d145449d9c932b4952589a6275862a56a64b220b3392f4a9bcd0413b39264a96399a6496b05)))) (br 163 (br 97 (k 4 6 0x48d5728291c0c48d2524d1e11f6f4965ed3) (k 6 15 0x22d1e848924093a2a49da09fe5596340cdf9baf47f88e8ea9d1bf373fd7ab509d5a91e55b4c3a94aaaa4a26f254d5051d49d54956c909d818559fcb4cfd2f23da617d46b7)) (k 5 9 0x8ba128e9854d495929254749598b1c91a4a495458ba3ab8b34b72c6a6a82c3))))))
(br 97
(br 105
(br 139 (k 5 8 0x55d5e4ce3f3d252cd44cbdae6a1ac72f28e49894cf52f44d030b) (br 129 (k 6 14 0x18ede338fb2f2277748cb786b3386b3e9276b11e49e6c27a89dad2395e2cb78ce3e84f7b1263ed6cad96c1e992488ceab) (br 149 (br 64 (k 5 8 0x4e549355454a44ecc494929af90b28e473d0fa6a8cf13) (k 7 15 0x2263107549574234a31e85d1a5223a89d2bca19aa3e83e1b9cca317c9649a54325234d65e3c94658a2611a1cd264b1d52a4f10b47a5249843328856a92324cc963964479563e9aa630d50d6c72ae7a5189166a2677)) (k 5 11 0x31c4bd3d44d23638c63b9035b0673258eab23e24e7f0b))))
(br 99 (br 135 (k 7 15 0x20a669514fd55c196b4d4c997cad63257432d71325e1b48c2c4cd48d0528298aaaa4cbe562d72b8992c8996c6ca3e8aa520938aa528f96e6247e9222651a045d22b3524cc935cec8f8993262a1aa64ced0348e52ab) (k 8 15 0x1563a9c92f92a169a89d57466ce62a2763f551294af0ed78354192f3d12f9d86b4eeb62592f336164bccd20e575f02edac2da4c9289f9eaa38f1138aa529e93ac99d91d0b697c4d03ad8d94a53d2269ee6c64a6b5f06c839589e8e644d072b2599b25e95e1c97963731935f2beb997c9c9929785d043789627efa9a89d64aac26a9f20c47e931d4e49cac2c99d8964551f5589c99241a4f3b12cabad927494a49bc4ba4d6b326164d4c9192330c915843358c9259bc832ae5705053eba9aa075b4a51f2d889a0a9e9bc8f20aaf155495b25ed5f9ecbc4293b1f95881cf52947d564bc5f23d572bd1f25e17d5757d761723)) (br 85 (k 3 4 0x43c9d32491) (br 100 (k 4 7 0x24f3528d2f26a328ea814a515) (br 145 (k 6 9 0x4f4b0a7a94dad8b27b5b0d6ada9eaaa7b3b11f1ee7a668c2952aad148f97cac8799a9ea9e8fa5e5b) (k 6 15 0x15b1ed3b28b2b0949024e91abf9ad13b5b162534d505452a26ca9b2f95851afe95ca5459dc3c2df755161f4913a94cf49596b28b2b4ee1e0a94ea8b0f0ccd6336c5af69d56cb755))))))
(br 105
(br 99 (br 85 (k 5 11 0x12344c89cbc256a597ebe2571312c2f1ce5e1cd2f8f99c89a5f1d24689a5f0f13ac9) (br 73 (k 5 7 0x8fad68792c8b0a5d3c9e1fc5c8f89e9cc8d28d1f0b) (br 133 (k 7 15 0x51a2717297772732f1179e95fa5962898398b6118c63593c529927f0bc979792c0c6812c412496a53262e1172b475aa2712f05f33d7c4091a4cc5c96648cc2272b18d1d23b8f5f502474b1266d69189d648fc2564f0fe5e0fd579f8794be3e57) (k 5 9 0x10305f1466323e8aa7a4ba58b64593d1e4b128d134be5717)))) (k 7 15 0x3565f2b1ac194d5958d72342c274a53e926479aab72c44a50e4996e4790b4ead4a4851adc934a86b254b2113958e6b7324b13189d2dccd0d92b18ccd256af324b62c45892652ad4c9858b13369717095ad649c5c5449d4553d355298b94b0b5a875147175b9568107d0956e5dd262c449ad4c9358b7334c92d891324cd0eeb155c0c949aa2526aa1cb11630b24c6aa06a55a83c90b3540d568b))
(br 91
(k 0 0 0x0)
(br 87
(k 5 12 0x20a8b046a6a3196cff22c829432266e91c2c2de37cbd372591648e172b51906c711748d8f03)
(br 85 (br 106 (k 5 10 0x14927b2922aa890a99226564f62685b1c94912bd) (br 100 (k 5 10 0x1134143d3e8fec72f41fc674f8831fd8ecd05d63a7491) (br 72 (k 0 0 0x0) (br 94 (k 5 8 0x196d2939e48b12991a2a27e1619c7981a26c72269d) (k 7 15 0xb48ee8faba9ea522150523e506520ce7329dcd4323e92a523351f5dc9d4ee7b230713991610cce5291a939589eca5492244a5490dc5f4f51f33e1c4be529e9e4c5858c3d399daee8e88117d3e41d449d8184bd3f49e560d4894187d254cd14c674fcf42a29c8d4334ce4e864d292af219d3f4c89d44c56262925ee5648cbe48e3a4f5ab6548d5fd4a67081898c67fa7e16c7))))) (br 129 (k 7 13 0x13ecd22a94a92c908aa5258a7b3b4989ea528aced3e1926b0b74b97893919239580d6551e4679da4c1ad5ba78632f91f170c99da472f4ad4627c6316c4f4ce2186723c49a8a4c3252b2aa5e4ea8c56c7) (br 133 (k 8 15 0xcd324829325886f0b24b2f4b1416fa1e4992a447a7e8e89da277b49d3f95cdd020632a9528d3348aa0a9d6488ab25fe17a3cd76462c69fd25294e4324892aa8c8ea5ca92c67f8460e25892475324960ea4b3484a86a751dd4a4499c3393e13f133fcb625ca5359e5261be813fd232c4c90b1cad1d27cc9664aa5050532482992319f9234dd4b37c9bcfc89338951ac97224a51f4f29339891a945f1231244e2f9132b10548e7224a52448be6728282a4649c742da7d16c7) (k 7 14 0xc90c9899b29313150e526ca7a1b29ed76b68b93ba58428e62f9294f5257f92c6482519c968b95c7fa1e93958ff18c93459355c49525e95a767f92b9192b2573b139ada764bbfc9ca572349cf4c7afa235921be464ac67325fe19305494c64ac95c5c8ba572310595bfd26d927e9aa567f8a8a7e9aa569ea4b3b49c544ec8bc8cde7f88bcf4d92571549a0c205fe3197a4ad1d27d0f49a2e26c7))))))))))
(br 77
(br 89
(br 146
(br 105 (k 7 14 0x2c4b528a2b284d56a6bdac625cc733d172ae462a7855ed674fc6d486968dc7c46e3e44a534919295929588ab254ff25e2a1537fa2e91a969746e3e4551ebd0c92452b448fe1d49567abc5791e4bd0e23d1b3788f6d891254b12959ed9) (br 111 (k 3 6 0x19e63987052acb5) (br 109 (k 4 7 0x364fe39cfc15db23f8d6858ee97) (br 97 (k 4 8 0x11f4bd0b33e464b956c7) (br 127 (k 4 8 0xa32bc47d92828b5aaa56c7304bd) (br 103 (k 6 15 0xaf047d373ec6d091cd521b291ae25b4886cc6cfe9988f224d95189192644a347557b242365198e52b25675746f6c89ac6e3e4995f050b63b9523f98eab) (k 6 11 0x48e7aaca4c2552624d1e9789557c2c3248d2ad2657c5485885a5f4b649052dd2f2d92f2de6e25e57b26464bb646492e4ed5652e0a2769aaaec9212a5aaea2a769ac75399184bc16371f)))))))
(br 152
(br 79 (k 1 1 0xb5) (br 149 (k 5 12 0x21689c8d4b5aa0a1fd56c7156ff36ca5b7c48d5e6f956439b6d3) (br 156 (k 6 11 0x364639b66c9a66197a6724626a0a5a9d49191d6987f24d6a829646396e415866d9a65e9b26511f6398667903699b27d) (br 142 (br 68 (k 3 4 0x33cdf414ab) (br 108 (k 0 0 0x0) (k 6 15 0x10b1694ac7c6507f33c9d2c52a42e269b8cb995e42d532592168faa48593a67d2469ca433cf29493271))) (k 4 9 0x19e6dc8c2544d8f8ee4995ea4c14b5)))))
(br 74
(br 158 (k 6 11 0x970d557a06d3153052466996a829b3392ac334df36e7267046c144cad58e6d9be36da637cb755cac37e3e819b257a445a9569f) (br 176 (k 5 11 0x94a82ab19e6cb4cb54141b2c736cdf4b8679ff1f2f503365a624cbd558b14e4d98296b55) (br 182 (k 6 11 0x5f448a3ad35a54125c4ead4549b30506f21c6cb3cdb17aff69858b4cc342cdb33e462f556454d5304b122ad98286dc2d152756b55) (br 194 (k 5 9 0x272acc545ec2c9cc7cd4b22b4d45093644ea16949b349) (br 200 (k 6 13 0x69a0b2b58c8f99e94c749f17a34cab2d505a4ad2456b2564f22d4b14c8578b64b8f275245521a71f4ce1247d23425b355) (br 206 (k 6 11 0x455b2754251d0b1365a62c51a8296a3666e591a627d5682a241fd2642d5e8197a6cea433c9d365296990b4a55633c911349d3650b8290b2756b49) (br 212 (k 5 8 0x3fa4c67a16af40cbd272d90ff36e166999e6ca5349) (k 7 15 0x1e499424d92065e9b28922a5899e859b3c11b28e97a23e5ea066cb4d231b3052d4b226479424d9388364ead348c8d414ab4749f44dfc49a065e9156c8d940ecf1307f9564eb4cc38f91f2bcff36e162bc8d2acd36793934d41424976c8d394d244e5054d5213aa3a5e8d9388bd365694850944867a3eab13a6cb4cb5075549126cc1693b5))))))))
(br 158 (br 56 (k 5 12 0x10ba5a4682921aa905da94b416931f2724893e6f987031929320a94a2ad90ea488a56493e89) (k 8 15 0x2164ead4453551530b05224651352959231cdb37d6a698b534c9a96ac9b483e96ac927d0b4bc4fc5d391872b82d2431cff37cdb4991b6ca06578d318e7f9be6dced491b69340cd91564fa0a2bd0536592892686cd54c927d3926a6c9524d32cdc69903366968291541469a0b49105a4a249a2428d8b7574ec91a528db6469c0c49a066cd244893e64a2434e56678ea365924119e8193e7f9be6d9a6325124d9b85c85820d552b27c67b26762750ba48cf4cc7f36cdf4992325c34d225498252b25b234e06192d918e6d9be9340d1313)) (k 5 8 0xdb31c4faac949b22bd9e6db2446c8b2759e6dc141ecab3fe3e948d5679b2d3)))))
(br 146
(br 143 (k 5 7 0xb1a470b4cc48d0f63b0c45cab639160e6a598f1791a66d3) (br 152 (k 5 10 0x18e7fc4d3313b639fe5ec8cb71234a50b5e9b2db20ac337c8995e99852b1db2d3) (br 62 (k 7 15 0x34e6eb7a535718e879be69a4d811fecc956565419b94194cec416ba1950550656d914143d995bd8e949ff491b669a2455869a46c6ac2b7acad94550b638db34d0b9b8c1215497fd545bc67cdd29ab8d27f861a1691b1c9f36d2627a85b1ca0bfd29a4897a3a91b1c736cde4528c3ab8d3216df499234cc67b0e7607f6492edb0cf63b4db38b) (br 53 (k 8 15 0x13b214af2f45ee04d91264295e5e9b27117aa898ea29ff4912352e765797a6c8214a98aaa26cb1c813feaa5910a3b885296764ef02578c730d7a6c8af2f4d9c88639ff6563475366921263490a52cecaf2f45eb64266ca3a9b3492086dd94bd1873b3643feca31f1a6c963552cf0433cc39d8c35e8d36c8ab3fe929509763a52399fe40895a2f3b1be69a4d812bcbd0db37e56d9276c095e5e9b3913286cb1c812a2ab3fe939d14a31cffa4839a94850d333d4a654995e36d232dcc35e9b379) (k 7 14 0x4dc2f4cb291cc46a1e698d348cc3414d9328b5c08654bb1c91bfc30d05604973658e399fe7110a31d6a609523a9626c8af30cb75e8b52f49a2f512525391e5092a4d94a848db6999a685cdc6fd14698974dd23858c167885254d36cb1c91bfcb35519a3a90a5e96a18e6fc2c6fac691b6c2958ed330cb223)))))
(br 74
(br 152
(br 105 (k 6 11 0x2046c926ab95e8f8b52c47331cb21571f524af40cd91ecac3c8b22bd1f25c749594f51d2f8198f0f0b1558c7499b667) (br 111 (k 4 6 0x15687b1ccd2c43fd8eb5) (br 103 (k 4 7 0x6f242a49b68d27c9aa930f18e9993aab) (br 109 (k 4 7 0x2ac54ad4b1364cd2dcc3) (k 6 15 0x6523460a049d2ac4749f55a1e18643d4f81c7d293650ba683d9572342f9e2d433a3a8793eab3e825b0cab42d2ec72165a85e99d564fbfc85a0687abcb7)))))
(br 164
(k 7 15 0xd32ad050d28d2d42d5a65b9b67f9be37cff2de662a59e2f4b5859b35516a366aa949646399a6096e5a8db2dcff37c6f9fe5bccc639b661c2c54b3cd9aa9ac2bda66d9fe6f92f2bcff30d0537e163050b30cbd40cff9986394a60b4c8d414ab679b294d0c3049331cb52ada637cb7818aaafab4b4cab2350561a171f)
(br 176
(br 170 (br 143 (k 4 10 0x61a0685b1caf3fc5592b61b4cdf2dccf) (k 7 15 0x82a6b1342c6196e6d99f231866793f1745437d12678d284c742f64682a6a85a1e2d50543d0b958b54162e8aa3a59115b48b2ac8599c9524cd51848a0a132344d156c84431cbd45e4687a6a43e6648d0b43e564cd2b8aa3b4310b4ce763060630d595e867c8db26b1522c8d24550a49a064f5394250f455b27d)) (k 6 13 0x1033649ca12548d249a0627db27d1224ff04b1a723393faf16a82905c5964a0a9682a47430d33fcb1b1ec72dccf4d64627e0b1f))
(br 182
(k 7 15 0x4e455d054b277234144ae7662e066c9ac819b27d16a31cb733e4682c7caca7254a12455b21b2c718e6c99e651cc6c97a81213453fcd52c9392a5093643658e409fea29aa59a189cced032f4d93593b2729d90ac09dc9340cd93e92334d033fc69a4687a06c337cb733e3f55)
(br 194
(k 7 15 0x19c9127c594a49c86398723414d316a69a0a35959054893e20a5a99c822d5052ce2ca5a4682d0c2446791a0b1f0ce4893e6a902204fa27c911e57156499256d91b30938899364a942722364698bd6d9be674750f208e8a3a9eb1c5bd8b9ea2aa89b26512e699cc5ea04879626caa28ea134519eff354b355)
(br 200
(k 7 14 0x699565aa0a40cd6414b32b16b6327c52d05958b5b193f1f17ab48bdac9528492b4249f43db227b1743caca57154d51d1b351425212c9092133b2bd032f48ab66861524cad2a8a133b2670321287b64bd358d926b595c4a8da5214263f55)
(br 206
(k 7 15 0x23a3ad544e5293aa1e8ec7c2568d91a829ba0a5a86cae2a8a4284ab2c72048a9626ccdcff21246b56aa591b26a9419488d505052d4b23fd29a18d90d29d354811aa34a066c9f46657d638e6409fe365aa59aa837cce8e902258ea332c73fc811b2d52cd5419d0f1d4ee354d24287543d26819b27d20ea45593e82ac631cff33cdb2dcdfaa8ff33cb737e3e89)
(br 143
(k 6 15 0x2d495a9f2328e95c143aa1e8e869a46c7354ff2c981664691e499365715a521424e237d694850944867b4cab2d50fadd548289c9b2849c6abb5)
(br 170 (br 68 (k 5 12 0x1a64fb1cff2c4ab15e9d9b2cf36cbd2dcdf19a609565897b43) (br 44 (k 5 12 0x1598aaa26ca7ac727aa89b23666e6512e699cc6097a811862f4b16d96e6fd14ff11ad5) (br 32 (k 6 12 0x4247a8197b1d18f0f0bd40d153658e578ab699be671624995e8197a7521e338ea819b3d9093214af848f24c9b271) (br 53 (k 4 11 0x44d0b6399e5b9b661cec349530321e91b64bd) (br 8 (k 5 8 0x2d4d52f5892644292657a66a8c2406b395150938b64a9) (br 56 (k 4 6 0x1a48524d0327284b644ce12425b235) (k 5 15 0x1714ee12c4a72ac932549dc54933811a440c0caf22a84b64bd))))))) (k 6 12 0x2569cb4cb552d2341427d2b9d9261224fe2e0627c82cadb27d2723a8819b23a9f6564115682a242d505a19644ae7613f8b818a1cac9f6c8d940cb26b))))))))))
(br 68
(k 7 15 0xab304bd26ac94142959269a1e829643558e669526096e7d20669c7c4ad0f42c972ad8e5b8c72c4972dcab415b66f855b1c8b36da73110b6399e5b8c9414b72adb631cdb22da6246879a6c72acb118ec12dc8999a6d95e5baf663550328fa3ab24365923a93ea5354524d9648ce9d6399a54869b355e33d6240caf2a49f0ce418ab6a93ec76096f3d)
(br 152
(br 50
(k 6 15 0x13b4917a609a45eca44293a7917a60b649904999c7543d8e319024593e5ec7c0ea8793ea5214d56393a21ec7364db37d5231ca936d9e6683c952c7354d35a8c73fc45b4ccf6096e7d)
(br 44
(k 6 15 0x46b344698675354852049918e67a9466b0442d03639b669ad42d58e61af442d0313c7928d8e31d9a60962246c7364b16d96e31d3536d9e35586205a67d)
(br 38
(k 6 15 0xd533cc3304cd2c579565391632919a6093a79264d91b261af42ddaa0f2c72dd9a468518e73522c451d4d5365620f2c736cb7354d35a8b5548d350455a82d52d5827d)
(br 32
(br 62
(br 58 (k 2 3 0x692c499) (br 37 (k 4 8 0x3488d4ca5234c976cb1d2136c81) (br 51 (k 4 8 0x1fe5296ac737cd314a5ab6c8b) (br 135 (k 4 8 0x2d697826c72dcdf33c21) (br 16 (k 3 5 0x1158e6d8c683) (br 149 (k 3 5 0xff30cb736cdf) (br 156 (k 0 0 0x0) (k 6 15 0x5448b08fcd5494857f63902549b681915474b1b8a0c355064696b631826196f4715669a0a2a56a13))))))))
(k 5 14 0xdf0339242116aff0f6562d499418ea5061ec70d2499b2db18258a2c811b6949b2bd))
(br 26
(k 6 12 0x9d1d45897b294e431cc35e982690830f58e0f4936d93e7908d5548a6a9824e97ad91be5b8d9106791a58e1a4d96d8b5294d92c4d533cb730d3e252c1414a523502414972d5527d)
(br 20 (k 7 12 0x4cd7521204bd0d23ca924cab2265aa6cd5440a425e8589a47926539366abb52aa2d505555068e8bd878b5274ce4fe14819299daae4ac9f40c814d5218f9b33d18231d21067abb6ca927cee2a4b631cdf2dccf36ca918e679865b96e7631d3333cb730cd38f8cd304b7123235552284a4f8eac3818a5524d52a5b27d) (br 8 (k 6 13 0x6a9625e9a5292645eb6436499aa9494a56a82e145a98234d414143358e8d4ca521295ab1cd32dcc333c992c4d2414b554863962459b6d325c8d2a5b27d) (br 62 (br 53 (k 6 12 0xa926491a56619b73b16c8524c69a5691c7c63962609866f86769c0c4f952d9152948c736e762d90a498db37cd3819b217) (br 56 (k 5 10 0xb516a67986609626916b29093639166d93e79264d9) (br 17 (k 5 8 0x1a4c114a8108ab11a68291a991b64f9e4589056198267aa4a49b64f952d9) (br 5 (k 5 14 0x12c6d952671d49f0db42cc334d06b18c333cb7a38839c8c78789636cd3338cf3a93e3b) (k 6 15 0x91b1cb733cdf36cd324c258ea3393e87d5c338ea4fc0cd90639a6b52dcc333cd2608455890243c6f34c69d05052353214ac7484db22c61a7cf2304cf54834915492a5b23b))))) (k 7 15 0x674e8ea589a579565491025eca44f8c336cc748535119e49917ad9087c0d8e579fe6f9236788b69c7c699b62d5212149d3ca0a13a791134e9626952499366ab850c70f48b27cf2948a54c863ad4c1349b33d)))))))))
(br 105 (k 5 12 0x31cc92d44863e36db281d44242c94ac8363a0631d616de4c8b9b63316a589d43bb348b) (br 97 (k 4 9 0x7564a4682b1c2ac9f63cfd3328d03) (br 103 (k 4 7 0x6db2451a666c9268fc8c6da66ab) (br 91 (k 0 0 0x0) (br 109 (k 5 15 0xd2246c758d4b37c6f5a9473b0d25aac651d250324c94a2ad92c4819b2cd) (k 6 11 0x1264ec7724cd98984fc4c3c9829358e162ad0b918a78ff2381946c714947c8fc8d8e31db26a962ff)))))))))))
(br 74
(br 89
(br 105
(br 108 (k 8 15 0x4cd1f41492a3e99c5c92a3e05ed4cdbacaa241693255045be5e4be8315247093ad544a51f9e8539cc8f9291f496aa52541426e29114945ace3a8bd9285286132c2c7b2c6fa24a8ad4d4d4beaa14e650ea418c229b489ec8d3322e6dd2458c960a18ea5ace6d91e9fc96833915f9185ac811fae651c2e5e9fa3e4bcd554d232aa98a4b0b57873216af3f82824b2bd13a8a4a6f24a45c5d4e42d5347885a3db72b) (br 87 (k 7 13 0x274eac9d54914742c8a323cf24c93a5546d274cd2f4ea4a479225062663a294b525d230b16c318d62d246c5ed61584c922a747c9d22496a98355039ea9c9d0de424971f9186aa9d3313247c550e2f49ea43515f5251466ab36172b1158ea571b) (k 8 15 0x9639cacab46c12e9645a562474b22c4ca470b46e9e2726f8deee37c33d6a379be47a6529424e62450b2ad1b7f8fc3fa36122418dc639564b1be849cc859568dbfc7e3110939855ddd165b92b0de5ba2ec622d0b46e9e1bca7b1c4e9aa55adc9642cab46dfe3344595685c7425cac1225631956732dc85a3655bff864cd232730b0966f96f2b2ad1bc79347f912096794cd492253a122895a539425623344f4744391f2b4e65226258ce43cd6447964aaa56894a49c9568d91f258a94f44c9c91294bfc671fe559aa44a1c8f85af48fa2a4a63a33d0647d159c858a454b0b2448b74be532b16a4e963399e88ad646791d2d62b691aa5aa649e97aa8ce6aa27a8db3c9d22ea7c7c95ca69303)))
(br 130
(br 109 (k 5 8 0x3062b3b29d0b5248d84fcf52560b6420d1b24692a36651e5b2cf) (br 111 (k 5 8 0xb129423d86d922620c596193e8eb54b52722a68ea6b1f272d991845b651d4ee26c7) (br 127 (k 4 5 0x4acaab3caaa564fb54c1) (br 97 (k 6 14 0xde8db652724c859168dabc9da362a2164d98aced132ac4ba470baa9151531f52424aa49bc331e483b5b4291b6656365494ec5b2be722bd1f5263ac7) (br 91 (k 2 2 0x47ccf) (br 96 (k 4 6 0x236568ea4c95a366f23e8e9b30b) (k 7 15 0x27aa4aa30b4551f11b2ae3e8591f2bd1b8aaa446d5227c45a3648aa55e4989acf12641a744f4a947d8eb12aa22d0645d1b378f24bccf24a52d3b9cc8c5448b2be4a62eaab88f24bc2d1b1255854a52525506d6497424e525919a124b232396b24da148cb648d0627aa5264f32b63b6422d1b20c9f5789f6c913262908d985a27552168ddc49e9626ca3f2b23f1d63b54476164ea2a264a98f91f2bd9eb5)))))))
(br 145
(br 109 (k 4 9 0x3d8df67a3661982439554e52ed926285a52bd) (br 103 (k 7 15 0x2428fc2c266a24ec7454a446c8af1b257a2c3b12c911b249dc6d630cb115ed54767620699224931626ab669685a0c5a845a0e06132b5578258d68349931245296c9e4819265788b52c6b42e7224caf4191f42c49c963a8d1be63862a989123f1d8188fc7526ab) (br 111 (k 6 9 0x832453a58b0c4d4a9cc5258f90324c95cee7ac71171bcc32ae3e99b344e8b258912b4a12bd16b29e93d2c9ea4b2b22d06d9) (br 127 (k 5 7 0x2c44f6762363e55cac4b9d42dc7b2ae3e47cb12ad1b4995e83) (br 99 (k 7 15 0x2131f42cb125c588af6cade40d0945e3e47d6f928a9a8a8ba4a9aa131f2c4b7a3e47cf6d9aa91f544af2aa84b66e2831254c63e2be7a4ee5216aaf47e1620db3390af94a162773d4c63e4a45bc96459263f95ed927ab5a1230e631f4189d12661c7d0b5a91f4bd572b099164a7a24a932b614253926b258f8af47e171d) (k 3 4 0x5912e752451d))))))
(br 85 (k 7 15 0x30cf24c953154a533224588675389127ca0c759e475be23a9cd05870322a1e4a533896418836791e33dfe5b8cf6a9be6da4c3fd9e6384d42c5b6182dd2724e7690ccd1b31d0337c87a5c7c6f96e7f8894a5b6bd) (br 90 (br 97 (k 6 11 0x11d20d8e20d5e4393e6f9b69320631d53206aa556becf0489c6aa0bd9cd5425a733d3ca9224cdb94a129d) (br 109 (k 4 6 0x27c6746d9e930b2a494194a12bd) (k 7 15 0x12b206549331527415293a0ca424e568dc7c4c94b29257c749ea6e89cad268fc2c93a66459154a53727e36296832449f2531d13b4798e4593b55819334a51b8f90b1173346c8dcdd5ecf1299595e8f8931fd0667bfc0ce94abd9e213557fb34949324691f4bc9d41b04bd13b1ad9e2bd1f6697adf))) (k 5 7 0x13942c9c923295e860a5f554e5b2db1b28196e41a3ac7))))))
(br 105
(br 152
(br 135 (k 5 10 0x2049db5c0cc70b519e069f98ea4a3e99aac41586439265b90544e46524276d691b665f2b) (br 142 (k 6 12 0x6da061caa260ca44a56a4e95e5b8b2589a4790af47d0334872a48f36922aa89624e99b3919a545aa99) (br 51 (k 6 12 0x2bcd95250336c544de49a166d9560bec75895e5256a66cac3658e29e92b1c73415624acdb07a458a4795a99b39) (k 7 15 0x36d4713f639b6a4c2d0515e4a6ae294b722d338f84e97ca69835122db22a25b99a991e5491632916339364b265463dfc6ccf4a30e2bea0a329165294d4a49d195b2a096a4b0987122ca5504a8916d92d4365aa1f58e5910894d24af55c63c0c6394da8916d91782f916c718eb12acaf2523ca726cb0ccd2d47b2b))))
(br 146
(k 7 12 0x3643649963a6e3294955d54a4a7e6d955215573666e3648563a5259182528d242895b350b2d55e6ca3c2acc71c515cc8931e509b088f34884d84ee66561a48ccac258b1c8f6c9f423ac74a62e90a7e9a93591a671f)
(br 158
(br 72 (k 5 11 0x1f462656b8a7e90a6b1f14b8fa83492826196303162af058cad826d95e4ad86d9) (br 149 (br 143 (br 51 (k 3 5 0xc72acaf2d4cd) (k 5 15 0xcd0d542d82669565b9625ae3ca522cd913a5a98e55884639aa558f46696e2758684a664b)) (k 6 9 0x3650329249a063052f2c4c36c9f45792f819b22bcea8f10957a0636c93304a8b0db3550b533557578c36ca0743)) (k 6 10 0x334948c1274a52c6068f86b12d0b5791fa49d45a9624599a40caf364b730c6396a82ac4cd2c8b1274eb39)))
(br 176
(k 6 13 0x13543c87a172b13ae0a171d4a499a1687a53af1358ea1e89a568f14bc3a1299c7c4ae3a47e6a47e2a18e9a956b1274cd9cb121e6b244a121872b4fd0336db355)
(br 182 (k 6 11 0xb525690a528f1055463a9094194d0ca5a3a87ad2829295ac7c8e9159c8f252539b4a1255d1f40d8242cab5159a212166728eb1cabcdcab5888ed245922559505096a9b355) (br 194 (k 6 14 0x274d92528e92b879228f28e166b64eaa26ca534327282a3a878d94a4b2414b548c7c485454551d1e50fb4b12ac9152649d156a2ac67224282d458d27692849b355) (br 200 (k 5 9 0x12b43c8ea1f432124263ab192287c7cc4ae290889b4ab2334c122459a4895c7d33849b355) (br 206 (br 68 (k 4 5 0x84a423662b5526a8aa531f) (k 6 15 0x103364304848d6ae212b4d5d0a4783557a064263e6c9042c6723cab2849b25916a6694a8286a99a991a4593a91d425754d54526446afab4b54a5306a231cab18252ad2d5c693a30caf305b25065349)) (br 212 (k 7 13 0x1292528488d5a5aa529334a66abaa0b43212336720b2b530495b552621357428c710f348b284ad46aa6e399565ab34c1a48638d6b133481066c8535349322cb549d12ba3a4685a3d5e2de9bb3606425b355) (br 170 (k 7 15 0x4e509364e0a422c6722c6b2636124e5b25906dc542658ea2956b1274cd9c939b48c131d3f36d03ac91f4ce124e5096c9c416ed55153726a90a128eaad9a3355e638a898e69165096356a50459425820d2b53053a6cd24609625799a6c90b109adcae3e89) (k 6 12 0x11d43d2923a13ab530cc1a3975516a2475094850fad8c1999b24ad1d94d0ca5a1e43d1d8285ae8ed25bcd5515291494b43f8252d0ba79055a50fda890cad8356d634cd0b52efe52f5f1f)))))))))))
(br 97
(br 85 (k 5 8 0x4c8d2c718ebd12587a3a84ac412d8e972444fc794261ecd) (br 135 (k 7 15 0x44c9789d1ec6523497b588d2267b2db36c5c0c2b24ccfd358a9b24d63e02c2b1ec6b4d65222ac717f236c64eca5452a228e536181cec555624552950e5e5453389a0a44d2f31cf22c638b1d6146cac4ee3e94a2611a4bdac9491b3b81a57491154a657250639ecde468711ecf20f61e8ca46c0d3552676cf) (k 7 12 0x3ccac9591e40a8c4988667a0695abc1472b1d4616392c548ca40c745789cc2d130a9304b13acec4ecde89a471d1313791a364f32b2169f6389e93a6cb1c8f6dc1455e460d23ba3e7511f3ac8c91c758e51d1d2460697)))
(br 109
(br 130 (k 5 14 0xa349c4fa1610a3c93aa9294d989b464ecd9c1898ce49f4aee69183caa49d51b1cb7) (br 75 (k 6 12 0x4a51d51d4689a063652991939a088a99d56bd15628d135ea0648ad426e430f72340ca32c84328c9640ceac7) (br 85 (k 5 11 0x8b244276c7898df9192681ad4a5246459be8193b10d4b48d0363b34b71298e9293391ebd) (br 90 (k 7 15 0x24d4b22c42a3a49a8d031311ad1d1fe17cac3ea7d2624d5729819ec621a4c8b1264f96c9dcde264ee4627e06c72dc07789a349f2147b14d2340d8e32a527fb341e52998a921612771ad0b06b7ab739526aabd) (k 5 10 0x23c818ee2873d4c4aaa63396ca168eb1c51b3c40d8eb1)))))
(br 111
(k 7 13 0x11a5495e589aa21ec767845b1e0a33d034cd232f56a9320a23a19d1d27d6a2d646c749c2c0ce81ac50f27d8e4e88793ec76a92340d9a22a669aa3d2126727d7a12681ce4bd33d890c727d0f2f662929a46397a66d256aab1b282a1e6782f64687a359a5796aa3)
(br 91
(k 4 8 0xb5458f6518b5918df03206ab)
(br 87
(k 5 9 0x4dd26828b59185aa4d1ac725c8582f4d946a1f2363a8c43d2646a564592f03)
(br 85 (br 99 (br 79 (k 4 6 0xd21e50a7317a5310a5ec4c47c723790303) (br 37 (k 5 10 0x1fe9319e98a529e8c3cad0f47555495098fc8c33d3d524d24ca1313) (br 135 (k 5 8 0x14313b1cd4933c0cc59299da4e92c8c19d9eada2b1319eb79038aa522f) (br 142 (k 5 13 0x1092722c4cd4ca533122481e449ca1294e1481867918276d19f612074929222499989033e8bd25) (k 6 15 0xb1574999ca7a274f294929c6cc4398864ae067d2126b039a7684cae4681c7cb9a077f15d4f5419ca4aaca9247d3284dc48f943282a5a4b2327a5899f1340e72a4ab247cd54ca1355))))) (k 3 4 0x3d27e06b5)) (br 129 (k 5 9 0x1164ead4b11261311c8a691a4e1e4752b27d0f5a92ec7) (k 7 15 0x10b2862d86f067474c12eb2a3bad526127572f51f9183d84e828ff47e46934692e2d44593f16c750ce8d544c11e48b8293b42d1d1ff2b0d284a7c8b5a91533e1e9389b1c45d215250b5a9b24ecbd276ad91657ca0dbd2f95a2ed9182a49b30525c91c3d8ea3))))))))))
(br 68
(br 89
(br 152
(k 7 15 0xbd0a32bcd9679fe2f4cd355be354cd1b34b4ec8b6351b63a0c46a066d9bf1d066a0d8e5b9b72b1aa26f3b524d924cbd6d96e0d93a8b32320d8e9717a2f5062584194ac736e564faac679aa7f96e959b660c1494a0a52e5e6d858d4e2da666fc7c52a2b032f45254a5e8ca6aa2ad90a52f4de6690eaf958b1364bd3545e9136aa0c5e99eaad3)
(br 146
(br 105 (k 7 12 0x23ea4a16ff2bc8f4baf4579b23fd552357a8312319505bd8afb58a48dad9334b12f6962c4cdaaa441f51547c5d1d4cd3b837a262ac9643a5c912957a5ad332aa6697b0b0a63fc6d5e294970c24b8e689ac74918e4f4e647ac2a4d74bd6cb24454b1d242658e478bb5d1d46d6c86fa948d23cab5e885a1c4152342d4a5e9bd5f2b) (br 111 (k 4 9 0x9591f2f4cf31d064bc8cab19a5589f5296305) (br 99 (br 85 (k 4 10 0x554ecba4ed0b3c89a32a3e49b2483) (br 75 (k 5 8 0x15246963233341acfa154ba1f4ea398d966b2483) (br 65 (k 2 3 0x8d1b475) (k 6 15 0x13b4747513248d5e3991348c49857c2d1bac89394ac35d2528fcd495b32a8a27492168da2721528732423c9b2a53a87929c9924cfa1dcae902d90816c8eea32bd9ac9)))) (k 7 14 0x13ec14546696e1fd8277081194752948f12f370ff1b6496e26e8ea5d1b60b641f52e528ce54a4c3352e499560c12ad9241a3a972594abd11d549625293e2464fa94992c50646839a5e9111b6c8ee7f1b2365212a89a3a91aa32468da763a9494851aaf64956cf))))
(br 170
(k 7 12 0x1b69b93b89d649b94db0da50912e64a0a40caf47da66dcd46088d5e59a3347d55d92b483aa2ac9a0a12304cd6cd7425d8e6d99e55a0aa91032bda655a4647d93211b6678c73651f4d53333d9215ecf226df8284eb54cd504669326093a5ec8535425a749)
(br 176
(k 7 14 0x2ac95a8a9ab4cb294a36c66b3e6a8eb24679bf0506f9b68334e4682945364d5305352dcdb1416ca0657b4c48aac3651f2bda67fc16562ad3e57549283650d347cfb350d936c8a0e951a48c736cd39aa943ec15933d)
(br 182
(br 142 (k 2 3 0xd532505) (k 7 15 0x11f4a692d30df484db41a0b2301ab491b682b4cf46aa53090a0d254acac8515698d5918529aa66962d3304ff82cac679569f27aa0a424a434cfa99c85410db90a5235b288a164d9075211a657aea34caf244d9a08d32bc9194d254a0d93ecf60a8a97ac9))
(br 188 (br 158 (k 6 11 0x3652341447d0306f52abca4a4636b65a620d56292d33fe0b2b06c99541699564ba4467a5655a7c9a8a4a9535455053fc6ca6a49b6c5a0ffb2aea82d2457cd4ca1d5352ba8da9652c9) (k 6 15 0x14a33e6a4d63ac9046c9d9ba5f1d3259e6fc149490b11f4ceee57b3e84b02b1e7457ac68999484b1aa6a6a7d9584e8db334cb2b5052223f3541592d3)) (br 200 (br 158 (k 7 15 0x15d36d211b6a5b4d0511f6a9b26096e6d91f40c2054a608da4eb641bd4a66abda618e6d94a83558d33fe0b2b06cb4d052ad4a6087925d9a9119e959569f0c13a9b98a8af2a2c4ab294a4279244a33642455e6cb4cdb5296e184a74cc9ad759ac9) (k 7 11 0x1b2d34750520b630aa8e9339aa0ac90a54d4ff36d9236cc74b854b3cdf82857a066ccac5298266a44baa6a82b25a66511d5592b8284cd41bb9414d612c0ac72b699654a51d29535415939d20a13a66cac91699212f4cd4744cd9b35415924d)) (br 206 (k 7 15 0x90c8d0527c6688aa0b5d4853553b24919a65060648dfe6d9bf2b246829054f8419b2c736cab1b257b4d05958af4ec9336593371561d4cd36c452ca8e955033fcb733c9e9b6a517b3564864a3acf37e0a4851747d29114552953541423e73bbb3e2590e42d5f2b22e90d8da749) (br 158 (k 7 15 0x2bab3a426da0c4bed66da9650522d32a2b4a930510347ca0b64af698d54d545918a4b4cff82cac6d99e959569f0871ec6f5791b8f9b245d232270b2ca52a2a9acbc528fa530a71c54a4b9fcb2a6a8ab0452aad8e5b915295057f8c3d94454bc7f1b2334915469290a94c38fe97cd5051a648aad9e29460cec5254ad924db6c9) (br 62 (k 5 8 0x42ccf0754d4a564956c737c47cd9649094d656d3) (k 7 15 0x9ad05696991a82cad1d121528aa8e9335a66a82b24217655351d5d5294d4ff36d9223b374b88e992cf37e0a2066ccac66a4485a528ba9abaa0a2966ac9699946a8d523499829051b28fcac91699292f5414744cd9b35415924d)))))))))))
(br 105
(br 152 (k 5 14 0xdb42c126c7529026a93a559215895e3549d6099b2b26a9fa92909026dd1c558c12c5162ad8f0f) (br 146 (k 5 11 0x1b26f48c9395a9615ec94ae1655b1c63982669628b0c9214a56396e66962db) (br 170 (k 5 8 0x234d542489a0657a3f352135d1825899b2110f47e6a849051d48d3364349) (br 176 (k 5 8 0xc91b257a075d226ac993351438ba1e89a5247a3f49) (br 182 (k 4 6 0x15d22b212fab48d5a08a564a0b49) (k 7 15 0x486ae7d1aaa1964ab88c909346396d0318ea1b64af2066c95e8f20a9aa431f22e87a42425af43d1e31cafa18cd4163f491928f866c7c909218fcf447e7a599584e9566099a57cac63902c947a1f91252648af9aa420ab819166dadc24d16908ab22e06c10d53049d9591f64a1ec72be9379))))))
(br 109 (k 7 13 0x12b6ccc46ca52c711e63a52cd106cf106b12dc1b24ea0d2b6396f3d047a53231378ecc5495e925524919d57f20d8e9704b20d7aab13a24d3f3649d0aa3aa6a154754d6ab490ee6c9263a94a44c933e91f25638d92741b3792c91f255eb2464a6305) (br 111 (k 6 9 0x1925890585a4c90c8d2b12b42d8e57892a924eb1d92a318e588835e92e64c0c31c9f40ca5649aa1e4875e962ab) (br 91 (k 3 5 0x21e3799303206ab) (k 7 15 0x1929b92e8796c8b1924bc2d26c706c892b65064bc8d0f638336169193ac764a8c639824b84ed8e8313f2b083639ec3c93a6099aa308124ca363a3420c9387cdc9798895b1cc125e7a45c0c13aa4aca9ec0c9f355825884d4812f51f98a930f1625ea3e830bd58a7c2967a1267d2f51f92b258eab019a4ec2d9248e56a30f68322d0f6384e94a20d9a5e9927b25ebba461f9272b22e06af))))))
(br 146
(br 71
(br 62
(k 7 15 0x31ca322c1829328d8f0b3fc518f645a16cf2acb7063a7f3b3647924d92559625bb6c24cd92158e6d956c3126429b26d916d311b639fe42c7b2ad1b272ff58da631d866f91514a54c2c6f9a6cf2c4ee049d933d45676cf1a71f18e6d96e67a2a60a3e69a9cb64bc7f0fe1fca563982c920c790fe51982db30cdf1866fa5c1b5323254ad36c814cd9304993c8ba58b1ccf36c58b7d26b3)
(br 44
(br 89 (k 7 15 0x67a3e3f96c31cc934d2f678fe771a6219867f9be3fabc31cff33cc35a91a54a4c31cc934d3920d45529023c92e48982d91a66caf44ecbd5394594a3e514c12f4c336e163f9621dc3f16d2f1fd9e499b271) (k 6 14 0x2d50f48d8e15e3cb1cbd859827fa4cb718e93a16cf18e7f99ea3085364a96397a5896edb0bd2158e67b0c264c12d4af3648563916d3))
(br 89
(br 38 (k 6 14 0xc933c1c56a3c9d4810ee579be61a440ba43b3c935aa64c12a4b13646d12260902548328ee912a59e6c962cd1b6365a6bd) (br 26 (k 6 10 0xa5244488eac9364a93048f8ee579b2cd1528d2f4638b13b8a51fcb634d0b4547f5792634cc95e9b271) (br 20 (k 6 13 0x17a57a3f1523e610ff5122b290a53a8ee5e9fe2b9866d8c30b10b46cdf34cee2533b1a71f2db3c0db648ea489069b8da69a94ca5eb644c9b2b1) (br 14 (k 5 10 0x18e7f9b651b24ab34c678b633cee1bea7578c349ad48aa5246e3e34cee579b258b346d9a6bd) (br 8 (k 6 13 0x33ca70ab6998e618b71f216679dc668863fabc54905649866da4c1b669b254ad92f467a1658864975214143fb34b18f846b3c7f2d861c2c431fd5e498c95e9b271) (br 50 (k 6 15 0x2a59e6fcf5294542ada66199e33cd346cb71f2162a4c9679dc859a6219867f9be34c7b3fcfeaf0a55158e3f9fe5b986579b66f91a54a4c488f24acd30c734cdba4ac2c952b64859b2bd) (k 7 15 0xd330cc70fe589dc192ab5159e294fe5b14e1d8feaf24c6187569af4d92164846d4d63e1bf1f1b6760eecf1fe92188cf1fcb65792634d7a6c814639fe698b13b87f2d87f37d5e2952630cd35e9b20b19e1a6cf2c4ee5e95e499b247)))))))
(br 38 (k 5 12 0x3296a5e982932dc85b3c42d8e7f99ea32ac3250f63b0c2a47f28d9282956db1b666916d3) (br 32 (k 6 15 0x32c2d8e7fa4cb733c24caf2f4d9304cd2158e7f99ea32ac3648548d8e5e9565896edb10f6395667b0c429b631916d3) (br 26 (k 6 13 0x48cca9363c2c24c49c2d8f133fcb714685b3cab0cd214d92f4c163b0c1c5922f64682956db11a429b6d3) (br 14 (k 5 9 0x57926a51d44995669ad454a14bd216899fe558ab679866d9a671) (k 6 15 0x27ca95a95e5e9b27fa4ccf2dcab18e5597a5bb6cc308d2158e31916d30c7858c722e267f9562ad2367887b1d8621493364bd6d8609b24296ac722da671))))))))
(br 62
(br 89
(br 108 (br 105 (k 5 11 0x1b495cbd8e29a6e8da644c8fec90c725e92ae8dac12369130ab1) (k 6 15 0xe63fa36c92dccd09fcac37a7f394753245906294f22365498239a261ccba3ca647f648a94bb1c2648b6392e31e0ac3122588b1265061331b4ccc764b3c5892edf)) (br 73 (k 6 11 0xf25d5a91311a79608c11b5154c8753254a41562c70ff6089761b6c5a94a4cb3c91a66489b658986df) (br 143 (k 6 11 0x4cd270a9828c9416971b156529164b8992948b25e4632636c7153859535bd6167d4fa58ff55a36d310b46d8ec3246619a6df) (br 164 (k 5 7 0x3fd6323697b3c82a965543bb259f3b19e6f9a637e97334a4639fe619b6649a70b) (br 59 (k 7 15 0xa0cf4acc54998fe8a96221cdb67ee444cdb91a82698cf64934608a94256a265a631109538a0a9dab948df679378a88db1ccf85a673b2168aa664ce622c44cd4e94a2a58964589594e5219ba82aaf044766e9cb0e918cfa0a677925331abe7437cd353a6634e1621c669b73b678d3415638f0c75a95669a0b812528a8ea266cd2659e34cab27d6233d0b4ce777326e6490baaa824dd414167765) (k 5 10 0x324990cf64ae25c68295a133d1b66f8db67ca467ccca5a6f15))))))
(br 105 (k 7 15 0x24d2147d4910b49a62a4899294b16ca3e24c90a629aa7f1f16285367162bad952491c7f8655d1f214d918284d276a21264dc55d4d549b084c94ad94551fccb1c45d2312fa4a6b4b1b28acad8f6f18e162936d8db486ae36db337) (br 97 (k 5 10 0x4ec49cad1312646d059256cab4ed0b4ae0a2175d45d2b91a1ec7033952c948cb163a52db) (k 7 15 0x43d4b4990647e4624d21276a5a473d454a0962d98992316a429325894a3c9829320a91a2e162c483152972350f51b1c2ad8e1822153b55946c72a62631e1644e2ecf2dc29291a5284b1d6a4c842b1d520a95ab1c8d126ab5884bb1db251c41aac5a91ab127d9a27ea95844f5472da533b226919dc21d5213ec74cb6463ac24b9029495638932936496edb))))
(br 65
(br 89
(br 44
(k 6 14 0x58a346d154750a74bc7f0d529454c18b87f2bc7633ad469af497ae22bcbd699b66f8d3a2a945493e2ae3395277524639a66fc7caf1925c586935a8d336cdf5287b17499468d32357a65)
(br 38
(br 94 (k 3 4 0x36cb730c588cad3) (br 102 (k 3 6 0x1b251a44b52c4a9) (k 6 15 0xd312124c45388a28d16a699465b9866fa4481055b3c935aa64648f228932409d4c11be5aaa4b13646d)))
(br 26 (k 7 12 0x20454ad4bd234549824085d468a95a97b612428493d594609a729454d92f6c3c10af679b229122608a95a91a5ede44692e55a0a698cf42c932f4d989d24648a53b8c11d4cd2969231e76294b642c4333c7f1d55e49861ca4c95e9b271) (br 20 (k 6 10 0x10b132cf09f6796c67abc619bebd0cf36cdf1b4a95297a60b6436cc73f8d330e162d4a5334af678bd589b271) (br 14 (k 6 10 0x19e2d8a93b9091e55e31cc349ad46d22e1d926549d42bca36796e33dbe2bcb1365a6a50d96f986bd) (br 8 (k 6 15 0x37cd348ad424d6a992a4c11a654a942d9053b95ecd0d33254a60b64bd14a668908dad330cdf31e3e14a77a48679de7619e538feb5304cd2d846b24a5304cd0650957926324b15e9b271) (br 56 (k 6 12 0x1294cd150a725da66198e6fc7c19d6a5899a529dc52a16218c967866a94fe3a8b5244c18a8f2af24c6998664af4d9) (br 152 (k 4 8 0x1024cad4a933469a9494af4d9) (br 176 (k 5 8 0x29475324a93049aa923050254ad424952649828d1a66c992608a2bd) (k 7 15 0x37c5a9527711b8f96c5a95252a4c4895260abcd914a2891abd07517449244995a952608d32a54a4a59a6c97b490611d4cf3b88dc7cb6c7b02266ca242b52a4a5498512a4c1579b25e8c92acd34f4d9505054a693c114552e3e1447e324a91b4a54995e6c97a132488c94a502b52a4c119254a9494b34d92f69391))))))))))
(br 143 (k 4 7 0x31e4699b0cdf1870b18ed3) (br 152 (k 5 9 0x1b294b1c7f98e949b249b6cd31b636cff30d7a63a6a42e42650d9545b648616619a659) (k 8 15 0x16a52a4c851136f9825b98663af4af3642133b2f7226c915594bd0e475544d91a8bd2a535bc85e9532b1a7174d6c231d453fe93550976d9a663857e44bd36464b12aca7284aa26c8d463a8a7fd26ab9d1265797a6c88b26b592765797a6cec4930c35edbc5897a60c5c678ff2adb636523639866988eaa711822d4c1324998ab1a589b21326095315184391838d544d9328d35151330c4296ac71cc6d926ff1273fc876d8c76998617ac789996f24dcff514c7216948e6a294b639ff79d78639027fa8a94b6d0b18ed330f3a59))))
(br 89
(br 44
(br 56 (br 94 (k 2 2 0x34cc3) (br 108 (k 0 0 0x0) (k 7 15 0x29d294cc7f045ce5094f5295a9395659a64b3c244a7184751fd6a589822459a2d5053254a7719e4ba0a192cf3b8fe99a52296174920a6491b6998225ca5639866fc7c29d1a2d5593a851ad50219e3aad532489823699a34cdf33c7552abc6498293))) (k 8 15 0xa742c7f1a6648fecf1be638c785884a52b53259f3b19e19246b3e76a88d3998d3948b5325052961749192608ea27cc95289f5a8cf42c7f1186219291a36c7236cf37cd33bc7c5a8d625c8d10da634c973248d2a4c13a9866f890ad4cd21c8d34d9e19243a34b5244d3304feaf0792a4996396e6d88e9b6b567a0a27c9191ac736d4a19c791fcaf14aa9234b730c3fb6d92930699be9120b39528a564982d91b6619a6bd))
(br 38
(br 102 (k 4 10 0x1dd9e195be6997a6ca44812c4a9) (br 94 (k 3 4 0x32b4c49b6cc3) (br 54 (k 0 0 0x0) (br 108 (k 0 0 0x0) (k 7 15 0x9f05195ec924ce28d22c648f2752049a8ba919fe498a4a6a90ad4d328d926f96e61a44638ca2173b11b678d6af1fe61ccc6798663c7c90c54649866da4d6a9918e6d9a6c102eb3cdf488af37c1759e6fa44ab46aa4b1)))))
(br 26
(br 56 (br 108 (k 0 0 0x0) (k 6 15 0x1e4611fceeb50915399ec91d46998ea50779e8c28ab34192ab48982518679a6915293e3a89f3f92e5b0c79e8912193d678fe3a869b24c18aabc4fac46498258a4c69992bd)) (k 7 13 0x27c8d25c34d4a54982204a95a8a7669b21457b611159db02b28a92942a4ce5bb25266c97b1319e3a87f152cf1d63e9d86222a3aa44972d8755797a6c8a4649825a952324a94689125c8d2d8512a55e31ca9244db2dcc930c8d499b25ede410e3d9b6c9529025e848982c94692e204a90af124df6798660a456a10ea52360a0cd21d4a91304b52f48d25da749))
(br 20
(k 7 14 0x30e3f0b2173b4cd291319dc544f8a92aca527cee48c779db3c5293e310d33f89129448a0a6494a9f14b44cdb4ed6a996796c468d6235a6619be2d5052a4a53359e33cd3304feaf216bd02dd39699be91122c95297ad903ab4cdf36e2a0eaaf1dcbd30cdb85857956518da910b54f91651a041dcaf5aa643ba3e6987557a945294657b359e334bd589b271)
(br 14
(br 56 (k 6 10 0x638af2c5a6a51d4679164b86745d4e2129489264b3cee1866fa05354863e04acf4a5151d463a9d5eb51a6bd) (k 7 15 0x3249f28284a524c952b5334bd0a94d56ab286223e9127c972d89137cc333cc9304a957854b1cdf36cb730c6db25266c8cf2bcd96697b7914a4d481649526086da9ccf192619b69319e9d983135a8df34d7b610b534d059ca3a2653f31))
(br 8
(br 56 (k 7 15 0xb5304b1294cd121698cd2c64682921a5c7c3259e2961652c64c163f4919e18e61ad4c12c4a5334ee1b6c9414633b11a28c972350219e699868aad522099ced5747d6acf29d326083da448d6696c33d1510ca71fd6a27c6993246b24df31d4a6099aaf14a931a664af4d9) (k 7 15 0x334678df3fc7d3119f492166793998cec488c42659e8a96c678feaf0db5aa4c52b64bd1924f92e34cd93fcb737cc3489326095246891234a96697aa72166784ce76cf42e922a4db2dcc30ea40922548f65b9866d91ac9498a56c97b13))
(br 56
(br 108 (k 0 0 0x0) (k 8 15 0x4e5094a56a4688d6488ea349166b3c33ab28ba9c37cd34a54e9983ab1cdb34e162d4a5244fe087abad4a53359e2949f589dc8291b678a087764b3e76998d3948b529617492468291b6494f58cff1fc97699860fec919d8e295bf1f2120ea8d27c9764823592a71acf219e8a9be61ad52206745cea35ad53211a48b4c678d68a8eac931cdf5298211b3d4559aaf1be31c1e58e48b24db52a4c42d152c5a6234936d986bd))
(br 152
(k 5 7 0x3653b4145a94a46a0a7511a4c97a6cc746f99e1c86dad5329f)
(br 176 (k 6 15 0xc72dcdb34cc3244d9324c12a454b3454a34bd0c92359e3248d304a92d56d08c4f8c63e25cd3578c9499b2324d32357a3b21667a2a324c3498a525cc92a4c16c97b13) (br 200 (k 7 13 0x1146d0c92a59e3fa164d54e46cef1f1523c8a2af0a95a8da528af2a4b730cdb23592933645291abd13347c5aa4cbd366964b91a2d4a5304bd3668219a6cc6caf11a66b1cff30cdb648a52bcbd365a60cd64ae29593ea52360b49) (br 224 (k 6 11 0x48c84a734b414aaa4648d058fb02b29dc3f899678a953abc8291a6f9b65b98623592930a952b6428af433e966c94b6494b698cf4a4d9a08a53360a31c30aad454a54f49) (br 164 (br 130 (k 4 9 0x216c734e56649224fa948d) (br 105 (k 3 6 0x2d4cd1dcaf2f4d9) (br 100 (k 5 10 0x23e6c99b1b2bc1ed26408fe4699ac718e5ebfcc3252db) (k 5 15 0xdb31c99a3e36cb74997a6cd2c972341218d90e27a52cf36d6a6392e6091a5e9b341)))) (k 6 14 0x152a733c0fd9e37cfe859355390b46cef1f0d33f899678a953abc4a56a828991d51d2a58e6f9b65b9860c6c72a4c336d923251a9306d2a54ad90d35291abd)))))))))))))
(br 44
(br 50
(br 105 (k 4 9 0x1326096a42b1d3518f2136c8b) (br 97 (k 3 6 0x8d64a1ec74a4cf) (br 109 (k 5 14 0x9e8aac75a93246a0a6c97a49d9243a4c4592f2304cb2523639ff13) (br 91 (k 0 0 0x0) (br 103 (k 1 1 0x10b) (k 5 15 0x31c226b54148543c8d324992a5236395e5e9b293))))))
(br 143 (k 3 5 0xc34cc52e2e9fa42d3) (br 152 (k 4 7 0xc733c2f56a49a0adb30cd3) (k 6 15 0x9318e61a14af2f4d916a61922669325e9821a6b52f4c1264c98ab1a2f499589b35517a30d2317a5a93224d4a60c2c5a9a71514a6696b3d3658e31e8a324b594891294852d4e636dff79))))
(br 143 (k 5 8 0x1636397a60a4d2318e87a4699b0c5c54952e2e9fa6a31e42d3) (br 152 (k 5 11 0x85a46b7a52c733cc319e8aa52db34cd916e8595691891b1d864747527cc36d9a665) (br 56 (k 6 13 0x22c6910263a145298293116af18e61af4d910242939425495bd6a4c98248535588db2bcc730d7a6c8851d48badeb52649aac4c118e61af4d911d546096a5e85291693214af186bd364d779) (br 188 (k 6 12 0x1e58f0b2acc336cd311a4c94a1e491264a9234c3498a92650a578db324c12bcb7192c730d7a2f5b26b) (br 176 (k 5 7 0x33cc322c91a0adb34c4088a634d9549333657a9ad5448cc36d9a7af) (k 7 15 0x165184bd1d4d908d2f592849526ce445297a5793330eca6c9a636cc30cf34d6a33cd352a4c852bc94af46d9a6d91594a6ca5e9b3c110a9095e5e8db45e766cebc9a9525e9b6546f68b959b8a439dc89ac468549330b544d963adea29ff49)))))))))))
(br 71
(br 152
(br 50
(k 7 13 0x5b1a70314a9313a49a1694d24d91b2366aa4fa3a9ccdc49a9240d9e859b31309d8fa2a94a16498812748d334a50835256a66d559e17a9d24c960cf5a94a82a65293a8df24d3e6c9c46d8d330e3e1ec8b36c639825b818d5348d3354cd30d0a2952634db20b53049da49246dca44e97a609e46915e4e8f299364e2a7)
(br 44
(k 7 13 0x468f24bc8c49891c0d1f24d9e7f8cf47c7f24d4b4adbe24d86b519e1c63ea4c14d3105468ea6a9324098225d052354a428794a41e58e6fc3d7a206cf12925d6645b1cd35a8549622a683231bf0f132d319a5894a54a3479152529630512981a16182932143dc0d8e7f9031fdbe5b94969ad4faa7)
(br 83
(br 38
(k 7 13 0x4ea2a429e433415589326a982ab34c6a9b2599fe679b6559a68d0cf5893a60c14679aa5e98e69ad44e8aa3a90a6a8692649d8291a126c727c812a4b722cdf87861ac48d305561299aa9254b3cff354c1152c72dd6a234b543da67d)
(br 32
(br 62 (br 58 (k 3 5 0x14141497234b5) (br 37 (k 4 10 0x1464996ac73fccf22c8136cd9) (br 135 (k 3 6 0x1863db1c8b204a9) (br 23 (k 3 6 0x13b14a5ac0c8524cd9) (br 9 (k 4 8 0x291065b25cab50479414b5) (br 142 (k 2 3 0xb1354d9) (k 6 15 0x2d490952859b681a926cd549af149ae6c42a2a529565ae34a4ac7711b6409534719e61ce434eaaa08f25591a8296b2b))))))) (k 5 9 0x414b51e4828f25adb41a60a3c8831b64b4696b850f2aca7247e935514194a7234cf4d9))
(br 26 (k 6 13 0x12363a8d0b2bcff10f2d43dc8d8f0320685b3c40d9eab2dc63a065e8c727c812f61e55a0ac324655a0adb18e409b6d3) (br 20 (k 6 14 0x16b0318e45abc6916abd1a6818b634d5e348795edb4d92b24ca7250461a49b3551a62d60640e762d8d3578d26ccf46986d9be69a0d1d27c671d43f81863a0c6712cb62c4d21068eb4c972a5b27d) (br 8 (k 5 8 0x4c9b35550434c14b517a8296b6d0c12c6822a4b1468a9828c12a56a7d) (br 62 (br 47 (k 4 7 0x1a65596a6743c55a7c75) (br 56 (k 4 9 0x33485129428d2b1274a53043cad4d9) (br 23 (k 5 9 0x6918234a4c3493e54a141e48d5893a5494a31ca95ac0c548f2d9) (k 7 15 0x28e4616c7b19c9f81a2627e16c73fc918b52ae0685b3cb707b87a0a55b0c91956828d2499b2db132349b287b4c24d2b22ca342d8e7f85a9570342d9e5b90b2ad8648cab4146924cd96d8671a4d943da60b)))) (k 6 12 0xbd2149d08a52a3434c1427cf29cad45e9825a93a274bd0e6722f4d24c90b51d1fa49b3550bd3c899174c12960a1a6495adb434ccd4c96a2acb524849948b5304cd274f2349b33d)))))))
(br 38 (br 105 (k 2 3 0xcf3642f) (k 6 15 0x14535463a529ca9260881af24fb3c7f1d46f97a66ce5494a44938952b50b52c4a96799a5e96e7f982619b6ab1918f9359d95e9ca9305)) (br 32 (k 6 12 0x1d52912634e0642d29a4a0c49a0737216498b18190ba4c4cd90319caf2b4ab21c8b5304f2948991250b4a6922c4755e9b271) (br 20 (k 6 15 0x1e4678fa3a9d23b2913b0b2c416d068eb3c8fa164759e4b09991a6e28a823792e829d49f216589398ad54d9292455514a4b1818cf1fd292d8d308369d263e14ad31d5b27d) (k 7 13 0x5b24c559be69c0cd91824c952949b34911d4e44b27d26818ee6ccdc33e0658a164ed26157152c6ae2a6926cc4c31cc336c5a95646b3cd34c88fee4312484b27c5a8c4f24ac7527d1d9484995f0b5e469aab1f4a6921a6795e9b271)))))))
(br 83 (k 7 13 0xab355050cf598d21a546558b7325b628d873b34c31d667f99e5596e618c722da71f091c2cc328cd363851b1cb730e2e5993e6da4c37cdb828db30d9236d1522d1f69b649191ac5a5216c40c8d8e2d4c15592e2d4ab5b9236f8972adb66192147c61c8c6d95645cbda703) (br 137 (k 5 9 0x27692770c948d8e7f9b66fa4c559a658c0c49c7f4be0a4b92f22da6d9) (br 155 (k 5 8 0x276929d9dc48d8e7f9b66fa4c69b642d497639a703) (br 164 (k 5 10 0x67a56619beb54e4971266cb246cb4c9da5eb1a7242e5705) (k 6 15 0x152b5114d5455050c73fcd337c618fc589645b5863e46cdf4991b25cab37cd3818d36ca0c35505b0882ac31f24d03364819b3c141ed491a0a48d05daaaa2d96d8189d499b271))))))
(br 62
(br 164
(br 89 (br 152 (k 6 15 0x13ba591d3fda634e0b1f0d32d5058fd4449d1b6799a6098669ccc16a52b1cff354c336cd33b89a608ab3fcdb49c2d290c135575295a6d9) (k 7 15 0x42d35a5ad5414148fa5244e0a69d8c5058e668c75a9fe6f986a590347d0b365a62a4ff18ed9354db30e0b2b055ad2afa6eb54159e4c9b25b98666a7c2354a42c935aa964bc61cac69c2e0b3911b678c73fccf3ba5234e161698d9a6cf30e3e1a663c157513ea56c8c12dcc333d26c9)) (br 152 (k 7 14 0x69a1694b1c9914a4eb64559fe69b545a894ad4394e9b26a9321b694ad4a526556cf1b66caa46d9a6cd15633e526a9feb70ab42ca3639fe5b93721651b1d2169b046991aa0a0a3055620ac75049f6a88d35652c3) (br 143 (k 4 6 0x4158ec32deb1a66a5b4d03) (br 215 (k 5 10 0x4e5331aa7fcbc9b89bade7fb6cc764a73271b65b9be619a681c8485a7729) (k 8 15 0x5a4c118e8196e6f85199f376dad42ad8e6c9aa7f96e33a51ad4b7365b7410df25e85a06c75e4d55a8b5364d5a0a34971560d26ca0c6fc4c936db2431d92c3030d82b88ff2b40e2e4266a99a5e1de1690b4c31cb730cd34fe5631cb733d3f34e5e1b661a75512c2d34fe2f0516a4b9aa6c96e618c32ca5aa6b6964917485a6216d337c6999a5b9832b58d39121b294a24d6a55e6ac99b88bd9541282bca16b524f751ff35a586396e619a69fcad351a69fcbc30d3a4bda69fc5e0bc1)))))
(br 83
(br 170
(br 152 (k 8 15 0x4f9514553d51cef69624a94e430cd316562469696090b1256a1b699c4ab29ca4c2ba95c54c4ab33d152b8abb0b63854b1cd56f96e27a2cab254a8f35678a92dc91b34c36dcec30d4b48cd342d8e2424fa65aa34dbe678cf7fc7c2ac9590f20d56c14dd324291a23a3aa653a18e5b98283234974dd521e5372a56a2d4b737cd330e73031827f89bc0c9f1a72b36c8a18e399fe6aac4c1214b21fe99306ba0cb2343d52d9) (br 129 (k 5 9 0x4e56a69b1c9d25e1b29d335a61a6c74696b6f2d230532aca72ab0b5639b26096e699bf37) (br 143 (k 5 12 0x1864596a558a94d521daafec726acf34c91a96bf9a66fdbcda9b2d50b35fd8e8596eff) (br 108 (k 5 12 0x48c9327cff3258e5b87f4bda66fcac49ee2aea2adb25ea39ff3f) (k 7 15 0x13518e5198669cac6199321305172ba8aa6690ad6a6a8ea0a6a8b8b5264b1304d5499171aa9bc85352a4b624cc130ccf34d5c8b9094d51749c8b9feafa9eacc8d0b6396e10963aa4b12ccb7212cd2a28493ac96d923414b12d4cf2acd5324936f863b2505274ab355873b)))))
(br 176
(br 152 (br 108 (k 4 5 0x1ab2343c305472c93ad3) (br 129 (br 90 (k 5 13 0x408b254a52cf2ccb737c27d4b67b6ccdaeecd304b4b4d39) (k 5 15 0x10f55a469bda463d0559247299a879b88b2b12743c8ca459064baa48d)) (k 7 15 0xaea6a792042c4c13ca4c39125692af292bb3918e4696e679866a93a609a4a9157565299aaba2788a2c8ee30d3e54a144a53d42d8e216c7335be5b935679514a5b73b0c737e562c902b895230cb323b2334e6b1f))) (k 7 13 0x4eebe4f9ff2b1a6679fe4fc5c6ccfc30e571f16a4ec0c6ca2e99a4648d054fe3e9da077125230460a12a5355059d86d96e60a9491324cd6c84693ea0ad51581d741864e9826920a9fb4a52ac86fa673b55c69c7d933511f36592ca85991651cec639be9fc0d1f5aa2aa9))
(br 182
(br 152 (k 7 11 0x33cc3252db1295a8cf5298248562930c727d2631cb73364254a142735d5c58e20ac72dcdf958b12ccb7334c36dcec828c334cb2332b541502414b5354ffb895234e431f052a3abac8d0f3c84ed8e9bce4a94a56a304b5b4971a0c0c6995d19485a092eb4952d9) (br 188 (k 5 9 0xd92d52940c82aa46caca47dfe6adc45049748d8e5b99a619a721) (br 197 (k 5 10 0x1574ecd940c819b240c8a3250540ae2909c482992324d32490945523484ca409fe949aa59) (k 6 15 0x13b40c82b649d8aca13c14866e4150240ede48e526a9fe591299d9415a606355296cea449929819b2710d34154bab9b24a67634e0743123b7a0a33dfe6aa522d465186c9414d32c9695c521414e31f))))
(br 188
(k 8 14 0x37ccf28e94b6c5a9aa4c8d534d4a31cb360a4c6393e33eae54a140b3a5b1cb723aa3a9ad337e569f92b9ac7c132cd274c1294b54e55616b0f1d51f334a0c542c4cdb4d458e18f0f29ad6d065231cb734ca3b6e6f031414dd1d8a94a4e9fe5a55d235aad918e7f9aa94917575214a4a9ab8ff35441515639ab7157482aa5b2246c72ccb733cc318e4eade6ab4e3e4a52325cb55a54b097639825b9bf371214eb4e073d)
(br 194
(k 8 14 0xc96d946859873b1b6619a618952d9156618d569c7cb7a6e4ea530316ab8a0a52d23416725a484ad4674165655d1f364cd2dcaba973b649044a5095a8f2af884ad46da5e6e2066ccdcd56994b2ca6ccdcff1be91ca5921ff39564d582964528aa8a923356d2469294253b5a89ac7c6914a933659211739829c46099a549b24ecd96a923304ab1b2d31530f183b93286094aab26a2c94b231564e8b2d308b27cc7165624e95252c3cf243cd3132d5094c3c9f63966a546834cac8f99d6326e669aa9f15d4858e6f9fe5b99a67ce491a1f291b65b99aa95a8c327252ab24ca4ca90a930e571f18e6aa6e7fa566dcee0b31)
(br 206
(br 152 (k 6 12 0xc737ccf36c355624694a6095d485395aa4c9a8c3909528510f4e6ba48d1543d0595a6b3b15dd2a82b48a5264a94696b0315294a5690a6b1f115354ffb8859a94cd3048dae952d9) (br 44 (br 148 (k 2 2 0x32509) (br 106 (k 0 0 0x0) (k 6 15 0xc133c0d322cf289d754a82a2ac70d327cb733cdf9ba0a73081c866e6519282a045d56541515638df1ec8ab1c9232505398ca3250540e2c40e6e82dbc4d4a59da2a6ca3eff))) (k 7 14 0x1a63f9be67d5cacae284a962a68282cec9ca530310254b644156f6395631cabc591f365fe6aa525bc9d9b2ff35529d7869d74db45d034d4a94866e4dc48cb76d9468598694cec94d9454a53030cf55a06618d569a0b1f2ba54b6453a9)))
(br 152 (br 108 (k 5 11 0x1754ad5114a27eea429aa66982b491b5d08eb4d8e919ff712eaa9) (br 143 (k 6 12 0x21e81a46c73fcb71aadf14b81b3c5598b1cd63182c3639aad31359198b355a64ad4782cf481d3c639aa6096e6798630cdf1ec8b24e1e5bd8b355a773) (br 129 (k 6 11 0x9eda5594e4698c12d4d38a95dcc866da6a2c70b1334b5b490f51eb254dbc3c96a9d079234b537cc7878595346d9875da0ca4639476d9825b9a737) (br 157 (k 6 15 0x30cab2cd394ae2ac1923949639e93785b1c4f52942d2b638ab66b7cb721e9c92321ec39ab3caea52ac93233d522ad625996e66986db) (k 6 10 0x8b2ccc331cdf33c63a6e94b6c354d34e5295a887b1cc334d62156c716acf34d4a31d212cd8293157638c7908ee30d0b4f95285))))) (k 8 15 0x10524eb1b4e6aa533b2ca9da4c40952b8b6469c0c698db4cca342cc39d917b292b4e49f8195d2a5b236cdf33cc30df2dd9293186126db30d92a3cec54b650320e2c6a9fe504c348e52304619a75718e9b9aa94cecb88a5456ba54b6494c0f16590a51d58e4093e4591719adb37cc313495a2e45ae25b0cd30db68bebe7634c9ce2e0616305355b2710d99c826cec933659240cd91b3432066cdfc91a0a655655054b5366e40cd989f06563047fa6e6aa533b1164b98293102949aad90df9bc0cb25c46392260a4c9ca5303364e2b31752a4d54d646246c733ebe40cb32dccfa59352756f355a65c5352a52b829232756f3fd59425294d5213890330c909aad3414b31f))))))))
(br 170 (k 8 15 0x7f98f1f55d3b365032b254aba325599ad844d5218f926819b27109199ec73fcdf36d2669867cecee48d5d2a52f455b21b2c734e073726a36481aa5354866e585414246cd7535487824ed1f40cd938ed427264bfd4d15341ab9592b3c1267612b2719d90525cd3324d56c86691a609e460a64a95a53936607131378aa7a9996f4cccf42c9dcdcee12e9962459565394988aa4699ced0b24c85a0ee6455335b537818df34c90ae254db45a8b29c8d54c9c63e13a9b8553cc8c575324eb4db331) (br 176 (k 8 15 0x13326e4ee267723a9593e9dab2948cf9ca4c5b68291a6e69c0c4d6465a9a62da7982c7c4e8d591a724b93ed916aae8c34555219293192608c140939325b5b89239ac7c9593e9cc0c81f34d91b3a3388b89239a9531f07f3fd8e6d99e6fa4c356e240aba54b64a09be69c0c4d6464b8a95a8d9649a682ed437d65498d36c8d381e8d0655c64cec4ac912760a4ba7264b6503898a0a6b572c664cecce8c1408a5334c1ae952d918e69c0e6f3d) (br 182 (k 8 13 0x21294cad8d1d5711b339324a094b64881a0e465651f5460a32481d0481c8ca8c1476253574ecd940e6e32505269648290595ae23a9929c85a9ab23504c9283052c9053249127d391d87fd5d3b364639a7039bea43256952eae48d3734e0634d0520ac96c89cdc5218fde49d9235a4c94163e5a5594e6066c9c48196e4b9be6d894952b5294d5919392c73b40e6e575712a503a09036993342c54c7c4ca4e0a14a4eb4db331) (br 188 (k 7 11 0x4fc7d0312352cd38faae34e06831064bb644d5218faaee6a066c8679be69c7d572366393a6ab6469c0d073d10b4a541ab893988679b6b7544cd4c5b231cd3326073712328264cf6ae25c34cdf9b9513348b63a364e9ab3d6c8b4b4d3725c2c952b53260713) (br 137 (k 6 12 0x425591d5711b281ce46cb24454b1ab8c94ae76505514e5b2819649d89f2d5594e6066c9c42731560cb14f50b4ce762649f165594e52652cacd05378185193ad325db331) (k 8 15 0xa5a0b1f55d3b40cd923eaba76819b3b519e95a2a52d234143fb263e30cc1325264e606415156c884ced571a691a0b1f283033676a711b281f044163e49a066c891a0b1f1826fa4c8d902639aa94b650341864a469355c69a4682c7c324c141b65031d891ad54134cc91b3051266c9c49a59272999295653927e3e48cd34a606499b21bea59a71f16a60a4c6f9a70314a295a6d941cc419295a72c73fc4bb6cdf4984ad534e4b35725633d933b3b864ad3a96c89cb1cd3818b534c819b33927c6cb2497a7e4f9fe6f9a72be0860a4c63982669a703364e240c9f2766cc746cce66337))))))))
(br 65
(br 89 (k 7 15 0x27c8b5a99a4b9260bab52c53a276cf34ccd529e42748129457a3e8189ab59c92412e4fad4bd2c4a541672234a527d0525eb2590639a71f5a8ccc7daa528b612ed530cdb9d8d5295262d4a525cdf34e069924e414d38f8cd304c334e66354932f4c136cc385d242f56a9b92e698cf36e47292464c9a6d9) (k 7 13 0x33428d13908b12ac4a686b581b3c0938fa2a94cad135590f5545ed053725ca1ad455c8e061b32340d46c714319d6a499325293b1d48b5e9b231d052ad9adb13b25cab5049ec158e6db0c33c5b81a162c4c36d99a87916d3))
(br 89 (br 79 (br 97 (k 2 3 0x6dad505) (k 5 15 0x164a4a528112d355a962cf08d67aac973fcbd364c114660a92499b2db)) (br 58 (k 6 14 0x264bd4a41379ca3acf12740d1b679bec3226c736d322748d21ca524a52b52aa6ca72972922429cb1cc336d3305) (br 142 (k 5 9 0x11a4e8bd1947a79524679a69916a6aca469b644696a59) (br 51 (k 5 11 0x8b21c2f6734b0a59c885a56994a56b231bf414dc63a924ed499cc142f4b5458a72c4d94cb4c97) (k 6 15 0xbc8bd8a9039ead505149828995a86f558811fc8b1b25e8fe57c2c6321cab699497f9052d4ab619b62adbe23479264b11fc933647b2b))))) (br 105 (k 6 10 0x24cd958a2c294ce2cc0c40d6a61b6c22c459264b958d911a4917c60a2ccec708b81867c0caf48d29524d947d8f0f) (k 8 15 0x2f51340ca324cd912e414974993b8791f48c94a7a48c938fcac8aa1755085398c689a7d0f5592327247d3eab81903214754149743d46c7051c8d414dcb543d8e31e06af090aae2631d4624c8b1629ca3a4faacb58188b2ad1d27e16cf09d205452ac2c6528fb1c24d8e4093ecf878ab11f468b63d8f28592e55b1ccf9185893a60ade67a7ac782b0c5a92e2d47922c9728d1a276818f2b54e932234a524d6240d49669b20ea338f22cad4ab5e986db)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, true), (92, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, true), (92, false), (86, false), (101, false), (95, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2.main
