import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2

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
    ClosedState 113 238 (0x40010800100000000000000000000000, 0x41040041207e4104000000000000000000000000) ∧
    ClosedState 113 238 (0x40010020000000000000000000000000, 0x249207e4904000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 176
(br 130
(br 103
(k 3 6 0xc32ce3689cd527)
(br 108 (k 6 12 0x15d05fa97175e44ad744eb0e569d8c393d146748aaed2485834a4c5d6ccb71a657c5cb888b795765739) (br 133 (k 4 7 0x28a61a92abcaca7c9c49d3a2971753e2b39) (br 163 (k 4 7 0xb595a729ac548ba9e8fa244d62a9d) (br 78 (br 138 (br 154 (k 5 15 0x28ccb285a94aa2e638cb59b0ca524cb716f7727d39) (k 2 3 0x9fa7295)) (br 142 (k 2 2 0x4ad27) (k 5 15 0x5acb561ed20ca5517256c727d86598b76999230d7727f5335))) (k 5 9 0x16522e30d4f45c8bd744fcd52618269a4caf150493066a34c7d45e3e89))))))
(br 165 (k 6 13 0x12b05fd962e4cccf7faa645e168796589a2a0b5b2c5d5395ce52719ea8840c5cb58aa7633e869385ac56571d) (br 135 (k 7 14 0x16b44d5957c60d3a8faa21968da569d94889cd44eabf752fc9ad662a255b2c32ac40e6acf29224c894cccf324599a8cf44cd99cd4c126bf59e562669d5451f226cf9aa8a09d6199f358a88f9b2c363d3425303baa8a9c84e94a5aca53951830d3f3566695cd6273b027644dd52b352a63e1574347d278aa524558f1d) (br 100 (k 4 5 0x23f5f33c28d139a96b69) (br 90 (k 3 5 0x1fe8f8874eb4ccf) (br 105 (k 7 15 0x2b22e8655d5652957e51abf2952545306b3a2739216898bf5d6529cc7444c1ed4617b1543a85914e85197ea14991335272a6a922545d32abaaca52afca32ea4ff62bcd7e524e63a12b154a51f274899adf444e3a59e729f89cc55950dabf28c6fdd6520f68e9871547e6b69) (k 4 6 0x19ec311749cdf63c2d13)))))))
(br 164
(br 130 (k 7 13 0x34caf143618431741c942b38d99655d2f69a7495a7e8da76659fc8914b58d438ba9e16a57913795ac516c71795a7629e9d97c2c55d1b85d1c9d85fc5d5d30e56978574aed2e5697a767d1744ba1452c852696914b95e94fa9d8e84693a4f9671d43c54d5f5744e90b658ba1e21e42a4cb761cae72d90af9aa5ecf) (k 8 14 0xc333d0b44c5aa3e8599e2d5350ab5a93acfb4b24256528e92912b1d4d54212b2912739469922429d4e5354cd1f5a89097f2924cd947f0e0b590a3b292669c830af2a52d6430b2b31f23e8eb66fa2fd3f4e444cbd2124297c2cd9b4b4c515653fd3b8fa5e1b3174be562cb336162635453e72a1a4eb5c2c859ab5133cd98e8cf34cb299ec2b249793ab5908c94acd554d2f49c5f9928916a5f992cf9ad2c192c39aa5e5f48d32499a9f350a361a7697a742fd6e7f2b24397e9394861dd53b2fd394754b8f85aaa48ea9689c0d9e4a52f475b30f))
(br 194
(br 182 (k 6 14 0x4ec54b51214bd3a859214fd2949832ca495ce5b2d3167564a34bcc92acb515685afe524bccf90d7c7fa5e9da164999e6cd2c30c8729e93366522cea7ca62a8ea5e67c3d05) (k 7 15 0x34d692d50f1173fd2f9c90f9494b43d05aca8a2dc95c5cff3fc549aabeac9fe97d4445e72aea8a49eb2287592fd2194aa29316a5fd1c41672a6a9693ab294a8a4e52149d2949c2c93a3657a0687b3c226a1a9f1d0fa5093a52a4f0552c5fa0b0f9caa2d9))
(br 200
(br 182 (br 172 (k 3 7 0xcaa2ab29ab2953505) (br 148 (br 135 (k 3 5 0x81196a92f449b1d03) (k 5 15 0x57ecacaaea8a92aa8a8a6b4a2be96a2d6d2d34ec4eebea8ad2c9)) (k 5 12 0x11d36497a77ad22ab2e649da5e6ca675d27e8fa2e82a8685a5e6794b99933aec8545))) (br 86 (k 4 7 0x1272954455b3d0b414d9) (br 206 (k 5 11 0xa7a3f354cd4326aa1c74b2aba82c856951447d050cb339ad6448569699924d61f29) (k 7 15 0x28b9916a12667c4d4b4cd1f19ebf4bccb3522a6cd7409d3296ad39aa0aaec84a888797e17f1f6999431caf32b266a43e8a0c132cd60b5902fd594bcca8aaf53526b216993564897af5754d4a79bed52d61f2935a19f134bca32fe6aae85fa5ebd2a45f947359485454a4cc794e96ad39094f4560bb5))))
(br 206
(k 8 15 0x29e8fcd52f50d4547442ebe13ea9cd52f0a98bc7e964be1e2b6a3cd55d82ce452cd943c63c167247d059adc42f50557673690d3d288ab4efa5aad2217395955d82c8423f059a9b2858d35f50590d6412132e94a12b48d2437d15da2a2b696989aaba85d7c9adf569648bd32d1b31d0387ca44bc34cc926661afe2f1f43e72093a5a166797eb39b3394be3a0f2516d2beb4cab2ba81c3cc994864c5d2f59487b2abaaca6aca6b24e52f4cc42cc9b296a8aa3aa1a5f4b90a0b6d)
(br 212
(k 7 15 0x66672ae93994ab290c544299e5acd4d52b3050a34be6a52d0f4167219f35b8ab22fcb5416424d521949f44ea0a9aa525a8acc557a6a8794545aa0a85ce55916b214a4fa1d0a19a8d343e722f535948d32d64282ed4aca3a94a4282ab443d2f5a6a222f334fc67cbe421924bd3bb4a1f518e8beb4d5f2ad0f22b692164ead67234ad3594b2df5152d4bea2ac93546496b0f94a0b6d)
(br 218
(br 130 (k 4 5 0x33d3511b9aacb211136d) (br 135 (k 5 8 0x17e51cd52f2f56d2ce2d5355d567518c35fa5f29) (k 7 15 0x30d0b44c9aad294abab897a0cf9090339575714a45aaeb69b6b24ae8b5b2929a6979a29798e9299aae224d5d2d449cd56d9c97913a85ad64244c8fa2a85913211215d6db29d282d516b390b24d93bc943295c73615d4d4c794a72bf5d5131354574a5ac844874a5a8a34cd936dc395113a5ac842f57e27946ad3064e57990acf6dbe8127214be3f3517a5696b291152d6529c91590db6d2d3)))
(br 224
(br 182 (k 6 14 0x13b157157509fc874a28cb76496a2529790a8ad1575b48a2da559cd95950d695170e4851d516fad30ab2ca8ab25692d56f9cabaa29212d339acd2c2a73f5153b9493b9ca5e16b398ec3d05) (k 7 15 0x1825d47d82cd42fc6559d2f698a3c391522e85b1aa6a2a979944ea8e67cd69615d3eb649d51d0b33e0a4be1f390454cad3d2ad25aafa4d5391f60b210486e62957e97b4cca564bf28d2f87ca469a968790f21d2f94ab25f5692d6425653933e0aad))
(br 182
(br 130 (k 3 5 0x8599f214ed45) (br 135 (k 5 9 0x2066395154e565d68a5d5599dca4999599dce428cbf59e529cc752f) (br 165 (k 6 15 0x25e9deb55d5c423e8a9b24eb4d3b42ccb8b92f9f8b54cd474ee0645d4d4be573911740e72a6d648d885b2a4aa2b7d698cf559792168ae94f233c9fe946545592b491f40d6b21) (k 6 12 0xc342c8aa76a3a3e67a1613b152d6d2c9252a2a3a17f294e51d27e99c874a295955d515215925cc90a756a4e533207294ad67117a1c851d516fa0ff214e4d912a3693b15194855d4b52a29cd16d2d3))))
(br 86
(br 130 (k 3 6 0x10b5951d5148bce4cf) (br 144 (k 3 5 0x4d6fad306569da4b5) (k 5 15 0x8ba528e93e5a94a2ae6aa2aa2bf5d4294b5949354eaa26ca8c85cbc17f1743d0b9cd2d59)))
(br 50 (br 130 (k 5 9 0x186164b95e4ea8e25cb3295b33911f56ccf9aa8f59) (br 135 (k 4 6 0x63cd4a99b3395645fca52f) (br 165 (k 5 10 0x47d0b4bc6ce354d217452d5151395462aa38b567cd48590b5458d4d515698df5596b21) (br 100 (k 4 6 0x97a265fd7c4bcbf9a897cd479cc97b69) (br 105 (k 6 15 0x8eaa2a2ee535093b294aa8aea8a8939a92f94a84b512144e7248652aca8ba523accae24d4b590e6c2f57e8989ce94b590e1cb38bf94935454b590ab2a2df44a66a4d57a2757542d152d64369) (k 3 3 0x42c67b0cab)))))) (k 7 14 0x14b9ca9aaeaa2ac8b590c54126c94299e5acd497ab2a5a6a3693b4510f94a42d50992d49d9cab3050cf47e6a23a5a8b3358a824e6aaeb4cc922a54da43feca5a9528aa6b4b22a97c3c5954d51ccfb8869ac6d951eba9ac16724d49ac16b2115b4b4c49afc4d63ea3a170513a85ad64232481c3e527d))))))))))))
(br 137
(br 176
(br 138
(br 133 (k 3 5 0x2fe666fa732b) (br 127 (k 4 10 0x15d2ba2296a2cd373d9aab293f3546c9a98f1f) (br 130 (k 6 10 0x14d5396a61a732b28ea1a368fa6eacc0c61a9a5aa72cacfca692b8ed7433eee5753e23e4f967430d9bbabf3f4e58735) (br 154 (br 155 (k 4 6 0xca50a9c510418f94281ad4df) (k 6 15 0x5ba3b332d4df061a3b69a395f59dbe51cab9f89fb0d6b51ee6d314349d5f4ac50a4e95d7559169a1a57395453f6185f5916057399abf4d575594e463d46ee2a52b6a8cf57d674ce3b0f)) (k 5 11 0x18f32e5657ccf34e074712b40e8ea8d5d0f47d4314b575579598f3710f34e0739)))))
(br 108
(br 150 (br 154 (k 5 10 0x4ccdf13f49e2e6f9ec4e952690293d8d3ad0d36554cc3) (br 130 (k 5 7 0x52d4315b57e2f3f052dc43d3ed24a487422ea528c9729cfa59) (br 170 (k 2 2 0x2ccbd) (k 6 15 0x2a777304cf56c1f5be53a2e54571d8e1457d3325663bfcca14a3d91267c5c9f9532b31c4192eb31169f96663894353e88ba5663aa67f9947d2a8b32f452aa453650ff2930b6f9499998775)))) (br 136 (k 4 5 0x4dd650a582cd49599e93d5559) (br 130 (k 6 14 0xb1a7f274ac27eafc5d6b29eee34b5a1942e982189034e4aa2ca544a9a4710caa119e856182ae3e958e25093f42b0d5da9cd42955d95a6b49) (k 7 15 0x2f55d655b56149bd949daa685d544e4bcdf5a622eb5aba3db4c2148169b0d53b4829cc3a8aba23ec3a18df576a7690c354d778fa677d879a55a5539b82de54c7c534ae1e5fb0d5d37c5998333aa87b0952fd8649cf6972cc87a6eb2aa6a50c369d6d433526b49))))
(br 68
(k 7 13 0x2acc943c23b33879565f9555947b69869ccd17288a8b03332a2b4a9ccf64cd429d339a864cd4952291aae87b49206958b4a14493066b0517e2feaa4cd5d29d5612479699515547964a0b1123a5297a6a804c15336957529433e2ed1ad6124c199cd422e6b16d1b5288bb2cca42aa49a91d328aa6d3e8a52d62b4a535667351b49a94a6aaf452354859aabd417632d)
(br 78
(br 150 (k 7 15 0x54b5acc8da42d7ac2aea652d653865b0dbe8b90f2ccc14fc4fd366630c935d8a767cd442d173293342d173ea94639528510b47e92c286393e8bc7e6b051175d54a42a3a33d8d2930b2931f82f348e8a6c7e0a8591f42c852957a23adab0aba994dbb120a8eaea9982cd871f27c52ccc59b3e6a33f0ab5) (br 142 (k 6 12 0x13e49935adb26c2935524a9b4a5d4d2d24aa9a6d1a62356a82acc2296a46a0ac12769ba2e9994ecf) (br 130 (k 5 13 0x8a4ac9c85a7f2b0599829f95ac32dd3b27d178f8c345c7727ca767a8f35) (br 133 (k 3 5 0x169284d325555) (br 139 (k 4 8 0x2966ad31031a5379a942b519eaab243266b49) (br 154 (k 6 15 0x6f21c7b33c8f93f2966667b24b59bf3704baeec34ecb7294498ee5498f4d2773f8fa56538c329d9e292a69829fb0ccf99c3c29d6b5ba761768d8a697305861869dc7cf6d3) (k 0 0 0x0)))))))
(br 168 (k 7 15 0x2565ed55955942b48b284a527c6fa9e3e43c8ba9e663052614a60c5c50c0cc70655aacc095d99f350824df5a4a895aac4433cfa5696a27d4a5eb0a6154db2aab2d0b537c194852966a217325ea9256a9e3e40d3f1464b982a799933498b31ec974cc52b7cc18599e25) (br 178 (k 7 15 0x2a49759897699962ac7b294ad538312a5811c83dc5cc31526f95a3da9cae5f454adcbaa373b35c7c5256652a9a9f8c9acc59d6c9acfd4d04aa553ccc8f95251a669308b31ca91289aa2f5b3d8194e52e56d3354d3b24d66a6aec9b8a525cb396aaa82a228ea9a5d6930b16a45d76cf) (k 6 12 0x4ac5f50f24c6b8f8549831f538a53054d51d3356d761525a94f0f59d9f350a751ccf9ac150b03218ab2aaa3b11)))))))
(br 188
(br 95
(k 7 14 0x7f1524bb0cab146b4aa26f8c328d053fc543f84c93e6aa25161fcf64198655c2c99a168a860c2d15638c125ca520a7fc554693050a544aaacbd3d84597aab2a5124b9828ab64509a6222992d48aa84931324b96b2114260c5d160994991a97454a312eb50ca3ea958e54aec46d0f5a9566ca2e5d8bb45cc35493ecf)
(br 149
(k 7 15 0x151097d457699852a850f6ccd46caca4d68e85c1434d375554e34cdf3061634d375d9356c9493660b11087a2d76858ab34cc94154b598a9d6c59c2ed236854d2f8295669b655126e829b2a8c2d335290f52cd35453342e9a9fce42ed5b15c6d97a6634d3785a6a2beb393e9ba3b3542d2f52ea3150bb42d155aa9628e9cc2da721)
(br 68
(br 144 (k 4 7 0x1852ac454ae182650f4d22ed153da16d3) (k 7 15 0x4fc36752b99a9616a3551a610aab915f499a2e5111f0a3bba5f33616a267b244c94e8ba5f691a634c519a9564d5931111719e8fb2464e5e6b490c16666ab491744693050d59ba6a2aa6515685256a288c749aa0a858aecd6a240ed315))
(br 59 (k 8 15 0x43e731d27f1746c5dad282a1f2f22a42d1582a1f271a7212ae7fa2a4550b33d9213a6ca2a5dcd5334e5a62dd1533d2f3fe1e4e5278285db4e43731115563aa8a2e8d8bb33d0b9791543e4e143354cd4d115829a687ce469a1ec9da443d553266aa3a7243e675115349d559aa5ea3a2359b985db4e43bb1179aa2a16b35c290f25e8bc1672ac885b24a6c1622544d390ea447d3a4999e22b3f50d5f22f3369897ce48da7297d2559828b757d0533cff4be1f97) (br 50 (br 203 (k 5 10 0x93a5f395651113f535159c833e1e5599335456a22a7354bd47446b3731a721) (br 212 (k 7 13 0x2aad9596b3355a5512a297a173920a85a5f151059ca2f1d1115aa2e69c84615179a93742e2a2a2a5a8f354fc9a96e52a8e82c0d179c935b886d33ca53054d88830ea2a6aab35446b2176ab117bba3a85b4e4373) (br 221 (k 6 15 0x2beb4ab25baa287aab354749ca1f272232f1a72117d2866aa68b53248bb4d052a70f9c93f40ed227e8da1e19aaa64cd54b51c8bce48796b33a88a9aaa5356ea8cd511ac888a06b527e9cb4e4373) (br 185 (br 144 (k 3 3 0x85ad45da16d3) (k 6 15 0x2d48f9563054e4989724c95284a52ad376c99e5dcd49ba171514d5454b51e6a42ea651d2f9f96b27d5351d0581864a0aa51b62f3914e49a162d59e6cc4421e45d2cc8d45559a8a8cd69a40e2b59)) (k 6 10 0x366b3355a497d4428ed33262e85a5f391519aa0a85a5f1515342d5b51e72a6aab1d1568b9be4456a2ed1542da721))))) (k 6 12 0x22b3944559484679766c9395654d476168a91ba890b90e149f9594862a679824d06322e06908a34f9216390f549f44fd334ba9a4be2a6099f55))))))
(br 194
(br 164 (br 133 (k 6 10 0x12752c5f555968a520cc36496a69b7c639a614d43a5ac6475be93c5c166d331cdf22e722f68b6d4d996ac62be9b9feb7cb6976b) (k 7 15 0x2d4c30a55a856a2cc7625055fc5d5d1a3224b36fb0e4d5398baba90d4469a6e82e0c49f0eaea2e166df30d0368d1757521a8dbcc39054862ebea764d539486a36516a61895ad4c9414ad20a8925cc153d1c4bc82e6586167873db067f94e2d505ae92db5860c0d2717ebb8bb3c54d179584b8da67a345987731d3b058ea4e187059a8611f58d0a53ed465ad9)) (br 138 (k 6 12 0x13751f12abcec95aced0abb2f0b2e2c579da164fe5f3910595abb6956527474325867f96a6fabb21) (k 7 15 0x4e5213051d1395670e8b921aee348915296a3a90a741664bce52d20a42bad4487939a8dbc45d16b3afa9daa3650972264282951889218ed1c8e92d4871a449214ea8e1395670e8bad7670bb909037d4ecb7b292f4b6a2cf11144a9a5bd572a4bb49d4b599212f5534b99f0b1399586fc9e6a17b35969374b55d4d63ad9)))
(br 200
(br 170 (k 7 15 0x99cd4a9484486069798e54a148d242c3a168ab2a9a9034d6d6aea2ebd3549095b3050254831c0c8127ca967867982c0cd57152461c8460b12b8c766645ccf85844af4a96cab44495649822d634b6b660c5c4bb1ca95d9695347b8599e12ebd2a5b28aafc4d511486b6bb966a69824752d6c9694151d54521859355c485c86662d6bd2d697d75212a62b2b) (br 206 (k 4 8 0x4d50513542d21308cfa88bd33cc1269b2bf) (k 8 15 0x4b5a54444294de697b355944696aaec14469b5c6acad526a829666a8224d505354a64d5053559623d35414d526a829aacb0d399905859b25314a2aa6a829aa1a7333650b298bee626a4296b2d57cd326b0543c42cf67f911416ae69dccee2cabb2249354488a424f9273342ccf3657e43c7142d512229accc25b058eb66567d044cd5752950513ab55776a42d513644454a2aa6a65c9f829aa893e899a249d595511aa82c2cd9958d48288dcd55dd09355d71a4e90513a82b3ecaa88adb433548511999655d505859b2ad)))
(br 206
(br 164 (br 95 (k 5 12 0x5292ebb51d3342c295775124c5da16c107b30b3c45d76608c1679344b8a236ad267982d9) (br 41 (k 5 11 0x57d6921ecf304679346c9a12d505679052888bb3cf63694a416d22d582ad) (k 7 15 0xff9a94ad2aea6c9ab2d26b0f2d6618d38babb050d981a425e88d8baba342b29844ad44dea74d94b89d364a25d565416d232569368b522ebb11a5aaa4d96789aafab4a72616d5a1415653654a4b488a6ab52358211ddaad45a8972d4ab969933509d42cd996ad290dd4a5abe69d94b2c172ead))) (k 7 14 0x4852d5a5511115466a90aba819354b52f45d4b4ecf64d51728d6c1b3599aa0ab4a3a888b590b044092a4f85aae288cd552aeaa68bb3d151b2364bb4bb26b48bb365822a4d9679214e62abf242445174848ea43a12428bef440952351866faba9990eb617a9728921c9921366d240cbb2caa91529d3659e0d9acaa335475692a32d48582ad))
(br 212
(br 170 (br 149 (k 6 12 0x4b5054d511484b4a43771264be1664e662f5b2b326644d3444a673f12d44551486b6254bd2cdb2364df859ec99b04c4b02aeb321278b15d339cad24764315) (br 95 (k 5 13 0x575211b2999218597697112aee4c6cda444d353f1b245d767b1b2c113ecf266bdabb15) (br 86 (k 6 14 0xa324cbb2ac8d43d052064f8df5757a90a5c37cc35eaba90e4c5d9b36926a8f935998df6ccfc45c9f4e96a4d52125d76574956ca167b16a5d9b22d552cf24296a0ac1) (br 59 (br 68 (k 4 7 0x9ab4cab43cd51ab2d2bb05) (k 6 15 0x90ababda064bd174ecf62ec4e21d6d9322e40d214bda53f09d4bd3490c543d9fe8ab3c939218f98ec1)) (k 7 14 0x97534cf3051541431d3a551745498e8522e7fa348aaf467982d50d54b58117ac95466a82854a148d25505355698e8bd2a55d605698a8d5256220aa8ba74aea149590a243fe068b9034852e25d2145ed222ebeadf1f1bed94ce7e27565a69514459e60a2a475174152d133365a1acacabecd5812d68b9bf69444999be8bc851265))))) (k 7 13 0x5949d25a6136490d7489085828da264352844ca14459a90b47ccf30442e56b35a97a11a89595aa4d1a56352d5a93915f88ad4c9476ca4b565ba8a8a94cf5a4991123d8da52ad267b24152d66a25ca52260aad1515d6164ea0a4159e2fb05635355d5b295))
(br 170
(br 149
(br 138 (k 5 9 0x12a6256bbee64c4ad697d74bd095704a9208df2ba67395a48ead2a6a7321) (k 7 15 0x12d41535445212d290ddc60d53ad92627d2f8592f37db252d9399acc999495ad895a51144d3444a8e99cfc117a4aba22a6a8b116a8a05032cd21ad882a2296abe8ed6c61aba6fcfcb36c8bb364df859ec5d9b248666c1))
(br 95 (k 6 15 0x9ad652109345a6624d53859769726a4d4bb4b94463a43930895d9b36913344d348fa9655cfc44946498bd6c84bd2dadc5d767b1766cb046ca2e559765493ecf11f2d6425e9be63abb15) (br 185 (br 138 (k 4 5 0x40d3f574476669fa7321) (br 103 (k 5 7 0xff20463156950fe93a069f3064453f3294ea91925a95317) (k 7 15 0x484a9a3ea3a5e4d52d4e521b493b4bd27d0a5c9ca77930c72f5034d52e514cc548d33fcee1bf35484ca819354151d26b11267214493540d1728d6c5251d4853a2433344d342263e30cdf6c949998b545d3328cfc2f49f4e8ad4851727d263b912485178594615669a7ebd40db25d9ec3291a6a855242652b48d255a6266a8cd51d8783ba0669c7ca75a82eeb3354760ac1))) (br 96 (k 4 8 0x9d61946b543cd323505) (br 103 (k 4 7 0x254a912ad92d482b0c27d215aaac40952bb) (k 7 15 0x4b5054848796a559a645d76859b2154954151248517152ae9be8ba244e204bd2a46a34cb543d05219172f48928d6c5255d4d4958195d29cdf5e93e43d5257533909214bd33d090348726364bbb4a5c9aa3e289215266629d3337db2364f73f))))))
(br 86 (k 7 13 0xd2ad48596b394451d117c69b25f56b2d117c984cdf5693244bad67216b372962219eb58ed9430917b4853a5ccf3056a5f5690c2048fadcdc581694c6d665a224a55a4cf64cd4112bd40d4a1334493a6ccb4c9182b59a8b542d2d90dd42d63e45d9e19e52c5cc35da1705) (k 8 15 0x4144ead55d19e6093496a3a82aba4d48d13aae90b053549a8914a8ea222a8c99a824a6ab327e0a6a888a945519335414d5266a3a0a35505858a93fd9e6c94c152cf36466518ba4b505355121d14a2a8c99aa0a6a90b33cd9298bee67d09982a542760a2766a5e85da167b30443cf6cf5a9aa1439a987ba96b2d34c8b8a70543c96a1e99b2c8290b3d9fe35505ab8a369dccfa2d48fa17054a9dc56d3f5350b51e0a609aa414d526a52a0a610df85a8e99ad487d776a23b875751727e288da60d1c5dd44a5a5a87ccc4deca6a96582c2cb291d8290596b64fa42cd94acac9a97a6a96a11455354da679821271f11663952bb2ea6aa0b0b1524fb3cd93e90b33cd923d2abf)))))))))
(br 143
(br 176
(br 130
(br 139
(k 7 12 0x59ced6356c9bc2c4ed7669d0c5dd691a49f30e6a8ec0c255435c68aaca6ea4d2c56e96a98294fa56a7489a48d92c8d99acb49aa929ba8a69966a5a7640d4b61cfc959039b8bb32c9faef03196c327e6b15)
(br 133
(k 4 7 0x28b2b5ec95dc5535241694e9b27da48b32d)
(br 127 (k 3 4 0x4d4a712db2ad515) (br 129 (br 90 (k 4 7 0xa260ad212b433507d2566b15) (br 97 (k 5 11 0x699834f8a9596ccd54b14f9aacaafd15494752d) (br 83 (k 4 4 0x4d49ab3c52e8e9f1a6b7) (br 188 (k 3 6 0x29e5bcd53747545) (br 195 (k 3 3 0x26b4f29f47) (k 6 15 0xa384d57125479a7a74d96788aae24a8623ca74a13653e7d09d2b4af6793e292dc0facf54d4764d0fa7915b114f9aa3aa2a6f95)))))) (k 6 11 0x2365b9969da9e5396b2b4fca1aa69f8a4d353f958b2d0b1a28b2bbc8a2cad3f52e2ac311b6199624e76c7)))))
(br 95 (k 6 15 0x45cff4994a639532b14b15e5094b432de2e5a9be87b4c111449763dab652a7e8acadbe7faac959524ccd38b91515c6b6fb0c33d871b069ab6df60e566389cd3e9250c8324cd38b9870b) (br 165 (br 138 (k 4 9 0x1a65ac5d5927f475351b43cff) (k 7 15 0x11751ccac2d552b6679179fd944feca6aaab512aad9169257953245b992a3d14b55d53a2d355515492ab511cb4265575c68cf534c117a79b290345d131d22e85aa642d4d6b72aa492b65549534ad5aa3a6a95321e9dcfd49ba91740d3f524548c1a49f59d1034fcca3e9e6cb2910b63d7b599172b6e25ea9245d1b3fe5652517678c92dc3e9426496b174a4a4c2eb6a686aaab175367f2d)) (br 74 (br 155 (k 3 5 0x99a06df1f517) (k 7 15 0xab1fe859b24490b94a2a4d49cd550bacb4c2aa33d15ba91b4ef1e56b0c22ccaaaaeac7b2e6a54d334ed1b34e7e858c346ccb42d8e57c6ad649ad4cb5ca50b8184ed6b6195665a373542c9aa2aa2a7285a5303c1a570f)) (k 8 15 0x12945496a2b1722f7b5c49ba5b3f25aaaa235310b40c5596a8b16b7d9696e3fd2d5559245cb52b57d2de6e42c9aa170387a1c25cab2d4cf5365a64a6e217038788ac5d7154cf23321e3c9293651525a5a95640e1e4a59287328b50e9395351145535aa8bd569049b992698ff42cb52367f97c858f28b1ab7d96854cd48594f038793c6a94532a6a356da68579aa9744562ebd93b9fae2a9864a6f0354d0f46c55c2d0e6b)))))
(br 164
(br 95 (br 97 (k 4 7 0x878d74d25d0b24c87a2ecf) (k 7 15 0xa995aec086a3a2d175ac45b7e174312f37d16831cc286c71dd211828b14a60c5d4f85a4c8ba226fa1f330e71b093296569f8952d64222c6f216df5e90f61cb5638a516ec14fe2ed321e3e9322c699cadbe2551b27ca68f652b7e16ab)) (br 149 (br 151 (k 4 5 0xc922ed31fe8dc147fd2cabaf75f) (k 7 15 0xa1a73175955f22f531829fca4ff126a99865596b29d4f29669c5d122d424a24d926a9d52881d142d2bedad8950d3a6ccb51b2d28dd2d660bb9aa5b0f3fe9a9fc141a77932496b7d4f859474a6068d9ff21)) (k 8 14 0xc91a69525a699932114555e068d91796a769fc145eeae8b9be61aa69da3699cbc52d2f4865a484874d52f64921255a652e1e2076b4fc5d8fe57a0669a7f17829351155535494d2c8da6669cbd2106c9f62e45d32b5c17528913f5a69634d4b5d52a186c94b469ad64234e5e5acb545ca533cc322f3f8292925a8ea534b4bc5f5ad5a94b211175ad12b2c175212b590b594a5b4b1a72f17d2f6ab212d68b912bcc14555754b6428282cac9452952d5d529a58c39797d6b4bd296422249d829ac51575296964aa4245cc382b2f9aad1654a4b5536429aab2be94523a90a5256ad696133a2acb4b5d49acbcb2aeb216986f9ff4b1bf2f1ab219693542c9ad654b87885a2f2143c40d4b2064d2b53a6ccb5115144755981a768bcfc85a2f2f09f30e069dcd60b4f)))
(br 182
(br 149
(k 7 12 0x54d1460cb51528f1114a9fa2b3912987abfad216819fe40ebe42cffaaa5b2110324d9242d1b5fe0c2168eda51b2d3176994d4e5454551d45cffaaabf2f0a9c5d4740e3a969fe0c98aad317534ff4fe7290d2c90a5a8ea8b05)
(br 95
(k 6 12 0xb52551b2ac5a9870b37c69a1661af49f2a4858b569b1c2eca533e16618a5976a52671569c5c45ef6a5ad66fa6655a373f)
(br 86
(br 130 (k 4 8 0x2b29ba769fc85115151d) (k 6 15 0x27f5928ea1a664fc64c5e7245eb2a29595465b4b0be852d34b4c92aeca3248722aea446aa324ab4291715669bfd6a2ea94b4cab1feb54ac8442cdf9095234e2f2f))
(br 167 (br 59 (k 5 10 0x21ea6a5288a5a43d64555152d5a642d9296c8496a2f2f13f90a2305) (br 68 (k 5 11 0x1211915a55590a8a96a52d3242a590e42e5ec943c90a2305) (br 14 (k 5 10 0x121474456b247545a591797a42d32d2af90e47545a595397b2497a432d206a5c3c96a8b05) (br 5 (k 6 13 0x34d0f5351122f294b45ed5150d454762e96ae24ed1b9fd2c5d51569ad2aa90ba58d352d555aa5b2117667a1642e2e12ebb33ea72f17990a2305) (k 7 15 0x129ac9334fe4245e5ed322e9fd2c4fe96a113f9090ea5a8a97b2490cb50f25aa2a23052a2baa428e9592528bad2aaa172115557e4263a2f2f699424fc9fc5545564b2c8696454875352921681c848aa3aa2d2c859872f649595d52f4865a52d038792d475454460a65))))) (br 185 (br 59 (k 5 10 0x12d4ce065e98ea9d6442d9269a5b214147fa2f2f) (k 8 15 0x9992d6fc844b5bf534fc69c5d05096a2b0354eb24752d2064562f395a496aa759a5885a531797894a8696c2d1b40c40dff3312d85a2a81b7c4ed4b6994b819655552d85c5e4222e4a90a579825dc860a651434ce3a9693f9c8ba45d4b5ed7154eb221681e1c85b7c52da659a7634d2d85c5c8bcccc390844c8469c5e5e484898282c9ca8a45d535c6b227317979154b481acaba96a2e99642061c5545beb4cab43d691b24ca84b54a94d475115160a1d27e81a66b5a0a34e2e45ca8a722ed2c6fa2f2121634e2f2f13345da64e53f4a56a24e6e40d714fe1e95414ca2f)) (k 7 13 0xb5aa685a775927e9da5b214148bcbc515114a52d69890a1515242a564956879175ae0a10290a955511b90a14d5417528915f43d2d21eb2c892d4fd3b90a0a42d179782ec6d8b94b6fa66d325ec92ad0f22eb5c1494a225d51545e4282ea51265))))))
(br 200
(br 170
(k 7 15 0x222a6a6a96d652f5d55117685c8440e2a96a225652f9a9a9c0af24b515b4aa245d331058bea57990a24455114b50baca5ebaaa290845cd39a93596a2b591bebcc851144994baa5e96a6a266cb1a6bb52d0b9089fa174d2972daca234f3428ea6a888ff82a9625b0b37d0390cac67a2e112992d4a125da65592131ca95d9215349733e16bf)
(br 144 (k 5 7 0x9fa6f656357d0bf37ea69f905a7cd49591742efac6aea194b553e6b51) (br 168 (k 5 12 0x17abec5d4d3fc5658db991243a9e9591b3257e97cd42fd754be6b4510b5fa5f1d) (br 136 (k 3 7 0x5370260cd5654a559) (br 148 (br 154 (k 3 3 0x8dafc8d95359) (br 74 (k 3 4 0x4fcff40d17) (br 62 (k 2 3 0x9ba1ea9) (k 5 15 0x4fecac6aea6aa8aa68c35fa5e40eb243d52651635a581b2b4a5aeb45fed46fa2ed6a079d)))) (k 5 9 0x28a614bee629b0f4fe9e46cb75f9a55154f21e43a0a8965cbf608328a30f4dd5335))))))
(br 206
(br 170 (br 129 (k 6 12 0x53d2d8ba8e2735b9aa172113590e7c4d5374ce43835d4183211e4955a5a1366e644a9f59199605719aa968ea2aa2a6f05) (k 6 15 0x88f0599222a914b50d4749d2d858ff99c84998bf8baf41672185a76c71434ce437b0679ff2f49d3390a0a88a768edc50f0ff42e4287a222a65a8ed4ca18df43e662b682d667735)) (k 7 14 0x159545454551d414618a5af5ad565a628b4b2fd5964a0b1766488dec10f5e953456351d296c9d965288aa3535c42fd37b28ab4294b5f5694dd515a9aac6aea5962a82c84484b569a6e17f776851587921be8bf64903454a9a9e43e87592b3714460b35))
(br 212
(br 170 (k 7 13 0x12d3557114f81a16871764ada699a16bf0d342d7f835d4a8a7e95a9a96a3a27e95ce5022d685a8e9dd44ff5f54db8d2c8a90b2a4818b951566e27fa6b2f23a8ac14658d332e2e1a6a1a7335187050d5a196f17818cf2560d55a9d2fa61186caa2e5ae8422d6667ad379224a3d461629cad2a444a5dbf21) (br 86 (k 4 7 0x8e9929ac5d030d34de6a5a969bac8505) (k 7 15 0x1aa82a246b53d2b20acb10544dfc45d0b1a6afcad7e5a4c94de5e4a696829754d49ac16427d21e9aafab4abe4d49cda65ebaa4282ed434d0b9c91794aa244515acaea57d379784fe53655a58d565755355145571a581ec699a96a8aaea97a16d32668dcdd4b909595c569535654760a65)))
(br 218
(br 130 (br 150 (k 0 0 0x0) (k 5 15 0x1155d4a1a4e286ab986a7c0d5346e6a9fa772127f652434d47545)) (k 8 15 0x1154452921645c93c2ee62077342c5e3fc96c2d3920869aeccb42e9e5dd6933d3f3055a222b3534d34fcc14565622e7fa36859294d69ed3135695755f43d183552d5a6ad1ff2b15185a366faaef3211172ed2b37d1b42da6257212acc342d75af885cac772f4a931d7587861aea9099f434cd6b4ac679feab18e54aeabb0cf90b070baaafc45c90aa30b66da6243151a6509925f99f1727695bfc33e4248672a2a2f0baa850992aac5ebe217214e65b2f))
(br 224
(br 170 (k 7 13 0x29a9dd2c454bb33e2e7f9693fcdf9acbc8ba7e21cbf4be6aa6a8a828d290e5dc5d038a8bd40d3f4d65b5925b711a66592f9d92f4165685c44858df43aae5d9aa13fbedcc5da244fefaad25e7fcacbe4dcd32b37d248cb30e5a8930b37c4de0b03c990b206959be51d4d85e648ba177d085274b55d9651849d43d4c59a0685a5665bfd1619642a5660bfc56a57033556f21) (br 86 (k 6 12 0x4aa8abaab2694b4e35750f4b590b0ebeb4c4a559b28aba28b496abed958d90aeb4b296bac3c53d115666a95acaa2a3b05) (br 74 (k 6 11 0x94b4cb543c90c15432668bcdc9aa3a2eb5990ad294a244d6b2b49734e64297921829dc5658732d7d2434b6994b87a0b4f06fd2da69995618f0f8da16bf) (br 50 (k 6 15 0xd35f50f4dc9bc4487a6f595d445d6969a6f2f12b40d3fb293f9cab2c6a9a4a5595c68a5aaea8ad2caca3ab4c1427f4bb29aa9ba2a82aea596d2c68acc15379a8a5a6f654d67321) (k 5 8 0x1054ac82a424492f52d21417775b23685a06598d665cdc415137f)))))
(br 170
(br 144 (k 7 13 0x15653ccc4cd4f69d2c55caccb14b166bb6994f65c5c2669cd6d4b2eee64cd122d4c34cd175687fa2d515ed4ba7a570325ea9a2e4ae22df29aa1aeea9a4e7f8b530cdfc9993248ad99ea1a9a49e8ea7e64a1d4ca794eff458a6ce5434aefa53ea30b) (br 168 (k 5 10 0x3322562e6397a4b6e27fa6b2f13f4757a8aa5a476e34b20775) (br 136 (k 4 7 0xd332caca0a97cec45d8982a5e7fcad0b) (br 184 (k 4 8 0x12fcc9aab79febccd4276e65697f2d) (br 172 (k 6 15 0x19f174fc277435ac720f9aa4397e97cd49ad354522e7fa16879039acb450e6aa6c1465cbf17ebd2a62e50d454fd474160715) (k 4 7 0x42cb2a9a9dd2c42cbb33e2e7fa6b2f))))))
(br 86
(k 7 14 0x11d5a422cb7b2ca487a6f4526b511699aa53750c99aa23591172f5a6afa6f2f0bd2d4a9b29174fe72c6aea2f571a2ab2a8d2c5f55f2ad3717e55da6ca4292ac682dd51b4afad34de6a20769ba94b5ac84baab250ed288acaa2a3b05)
(br 50 (br 167 (k 6 11 0x57d692e34b64d7d4150f1035a5875f5a64e696afa0a2ee1fbb10facad29090e3fd0fa59924d51d5160acb) (br 149 (k 5 10 0x10f34d5f4bd4b4152121e5d9a6af94d515155469697a0a4550590e8c82a42cb) (br 95 (k 5 10 0x5d96a2ec8b8b9be87b4cab21e8bb0c31e1f1b2724e593546430b) (br 59 (k 5 9 0x4cf76a1dce42376a1dcd7facb4c42d2a43c3cac9354be4305) (br 185 (k 6 15 0x14b2ed214152f236859265d9561703390a5e829c4a894b217214bda652d2f509354fd562eb21b4abe46d032ee6e4bd9242d4b87a0a32645c850f414e3a30d390a0a29697b4d5f3250f417775b) (k 4 6 0x29aa2b4cc943c4d64305)))))) (br 62 (k 6 14 0x4d515445295648716b213252f26ab2a9b05139485696993587a964d60a65d3c5490590a246195645d0f69a3648616bf12f6991587a9690a0a485972b) (k 7 15 0x45cbd2a58326a9bd6469abe9bcbc9496a8a9154a57b4b26b214142b29cb4ee6bead2af93590a5e14db9cd5114852f82894a6ad343c8bcdc90a23054489ca42c3ad2be92948696d3216a5c3d052b2b4a4243e9682b2e9e42d5f28aa8a2b4b485059587fa16309b2d315e99a4d1b03fcad6b52e1e8da2e8599e49b0c8d9fe8599e49aad7e95)))))))))))))
(br 161
(br 149
(br 133 (k 7 14 0x4b5290429aa894588b2bcc63d92d51d1743cc74cd76164631dc9f5c4bd49986bf09330d7eaa96a950b596933524df51d9208b6f98e37d335d9274730d7e3269f210b3aaabe535715a54987cbc97a9e16aa7abeaeb794f8194d5252d4e61f05) (br 127 (k 3 5 0x22e8db653322329) (br 129 (k 5 7 0x41567105afad69f20a22b05afae6485a634ecf47) (br 141 (k 3 6 0xd343d76a3a6717) (br 111 (k 4 8 0x13b22b2f0bf8a9b2449671747521) (br 144 (k 0 0 0x0) (br 135 (k 6 15 0x6054fc1b0cd55ae6a2eca7a6882b0ebe55a76176a5aab515a65f150c354c772056f828c35f935a5a5ed9306b38cdb0e6aafa2f33) (k 6 11 0x42d2c52696a795e10ebb5265ed31514ce9697b246986995e938a9615a460b65272bf0634caf49d4e25f155da8f0528e999b215243c5451952c12957636586bf))))))))
(br 95 (k 5 8 0x1ed1b33cab1270b23685aa69a8b59268bc2cdf63a42bb) (br 86 (k 5 11 0x4162e6fb2cab0a38b9be90aed272ea34e4282c0c679b31b3fc55a0b0b) (br 176 (br 50 (k 6 11 0x27d032f6665aa1c43dd4df0d32ee2e9fa074b0af24ca134e2e275be34d6a9509d214d9304bb8bad705) (br 41 (k 4 6 0x11b2729ad64859ff4b1568da8c4554781a1705) (k 7 15 0x10b538de5aa1c4fcdf8b99e7fa174b174649be22a661a6852754e2756aa30d94089d59c144e99e228de5a9be9520685d541be664553528e67a165d8a23e8de3cc14c934e2e40d0b34d4e47559255be89))) (br 185 (k 8 15 0xa352d2f4849ca425d414baa9646eb29791b90a0b6d24246a2e4c9be950bb24d4697a424860a1a64d59246a0b17574df44e14acace56539518ba42e5e45d1b90a0a5652f485052686f9e4515a5054a959296baab29ca8d2f48490c143cad282a573a2067948455a36a341445cdf3c8a282a5a89c287443d1b51a4242e0a4152b4916ab59beae85998ea31fe85d2c5d2172f237211033fd67051462ea5e908b382936f211b3337d2a4127245cdf4a959252a890b43e7379a5a5e46e424860a65) (k 7 14 0xa714746d21bcad56b176a899e8590b2ed1b3649ca429aab305bc9292e979a3c5c97a425db7c2051b3645d51d058bad66fdb445e528ea6ab4a5a8291b49e424a48dc8722486aa2ea94a54a5594d54d505a482ee0655a1669a9c7fa648d98e8594729cbb6991d879115260b1721e81976dfc2a24a6a22b4ab290a521fed31fe3d9770322f0b46f0bbb))))))
(br 164
(br 149
(br 133 (k 7 15 0xd31a6a798699b252d11655847a95216988b45d4f23d2149a6661afc2d2a2a955b534c169b06618ab324a7a2ed359cbcb1aa631a0611753d6d6996a6136430cb41dd0327d21c296b96a8a9d5289d59452de54fa6845daca72074f2d28ea5aadc5d124bcd309cabcbb34ede96c5d032074f5998705) (br 135 (k 6 9 0x931fcc31fe558b5e49354a75abb2aad917d2d54594a6b4b0a52554594ab6143354a5b32f15d40d4a11681a24a9a5ad9ad95b536f305) (br 129 (k 4 7 0xbb8ea8e88c154b2665da5a8296b21) (br 141 (k 5 9 0x9ba5a2feb64153520b2d6c92f4153aa3c5d3322f29) (k 6 15 0x82c44648c94b45a992b4a8a96d8496f14bb94a6092ba71a696e4c6ca6739a585554bad98252aecc35f869aec8929cd99783e92a69acc27d2f3791a4bda6a5296b78bbb194f5b51e0b17)))))
(br 95 (k 5 14 0x183172d58e4f97a54c2ccf06995ebd27ca985ccca32ac12b0b2dda6679471b0a9859fe999a6bb) (br 86 (k 5 11 0x2ed3b8bb4c8bccc5dc3d272671b252a2a7296a4e888c92d6428da0b0314a6099f0b) (br 68 (k 6 13 0xaa9ab1710f0b28f2f1175290337eeab29ab2922ea99fe9da0693a373525ec2aca64afaaa87d2ad524bc9225e6985a63a3583112171d08db24ab5292a96aab211b25d9173fd5367a1705) (k 8 15 0x4fca34bd2141454c699ff4b35a4251947829f48da96baab245d5d97a4282db499a1642ed246e9a67a7e42d69534cf4fc95d19774fee619f1753449a666f37d96355052a2a69b299a5267a167d111acaea42e5e9090b82db49991742eee28d216099eb4e74a61ed0b5a4c133ccb26a829348b9be99929bb9216099eb48d48599e6c86194a54834f0a5aa717659be54e1e938d933e362ecd981929416162b297a42d3236a31be37b2c5e242b9b4cbb28c364a7698ba829465de8c4a54a60a9a67a0ccb0e854cd58ba072925a93a3ad92074746ccf11753e5e44557516b24bd0e4b60b0b29e14ac969a5946828bb28d05d192d22e87a8a96a4e8da3b4b27e364cf29d0f672964e9748ba4e8ea1e8d9b2a30b5b2c14a6114b55741155d2d6978508a5aa8cb499ec28ba1d41482aba229be5aa548361)))))
(br 167
(br 149
(br 170
(k 6 9 0xa3c156728f2152c6ca764ee2a99c3c90a8e99bfc5853b4bd1125e2060b398aa8f171054852f8a9054bd21a689340cf61a690c15374bd670b)
(br 176
(k 7 15 0x115879fea121e7fad4c91a62ae8787a5a4e5352170f1b287a84b54ad9c28c52b4e2e43d8645e366f9fe30c3f14adf1ee16bf2be57c9aabe9cc5d1d8aab6b2826b159ca5b5f4ed1d81a367f91b3fe8e12ab8d153985c141a6c5a0a4a63aa2d95814b62e87a064b5ff4b)
(br 194
(k 7 15 0x43c40e1e5fabf831174550b2be1eafd9c85b368d9be7fabf2f065c5cdf43d1b94aa243e6b4b081c550b2955b26672aeacaa3a9a8ec1485a0b2111b42d5328d219b9372656a5f8994752146d036994daf921968a8d9d9f60caf57e1ea5a0b6d)
(br 200
(br 144 (k 2 2 0x10320b0b) (br 136 (k 4 8 0x5351d575350a52d567a6a6b0f4152d) (k 5 15 0x46ca5c550f03695eafdb65242ecb69574b3a5e7fa374d10f52e534522e85a071d4d52d41571)))
(br 212 (k 6 12 0x13953497acaa6ad3152bb0510556cb59cae3354745face9794d5960b11081c54b59ad45212168da2e4b6ce4e4bbd7f0642cd33255f97a9642d1590a0b6d) (br 218 (k 6 14 0x30cafa429797ec915f5fdf42febe8d192b52d2455354e6ce909bec3a3681afad310bb39031925aa8cbfc1c3c22ab4a9aad94eb897185ce6f290c152d) (br 224 (k 5 8 0x22ed92069dc553320b0b21ec190fb39379791ba5ca45a97eb3a5e5b60a96c4481a1721) (br 230 (k 6 13 0x206a8c3d372168ba36c1afc6993f4561f672bf2f22a8da074b1159cc1521115879a69688ae04bd28ad94452d5f8a8c3d5fc18d366d5f97a9642d1590a0b6d) (br 188 (k 6 15 0x135879fea12d4c92368790f42cc3c1afc5f9a64e5354561f671a685b368d9be7f96337ebf2f1392662eaf9be93a3697a067faa24be6b4b0b342c8191742d034a8fb159cc1469a0b21) (br 203 (k 4 8 0x42e1e96d9c96c8469abf2f52d05) (k 7 15 0x22b0b46cc9c5c4ce1e69abe96d9c4cc9987abf8326ed1abf2f2734b23617f6985c85051a64e4bd5c4a95f87fafd71518b3c3d5f4ab5a1330f57f0697a9642e4282f6485899aa30f57d2db395fc18ff97a962d30b90a0bd3)))))))))))
(br 133 (k 5 10 0x151a5a5e1a74b43e724be8a829058ea531728a82a4eac9279ca2303) (br 141 (k 5 9 0xd92428e945475b2a38bcd44bbd851d8a99f1743d33) (br 129 (k 6 12 0x146ff4154b51d3b09dc14b0d2e2a26b4b4edb2565771713551d3b8a8ff4d48354d174ecb55dc845dcb47faa6a3ccd27) (br 147 (k 0 0 0x0) (br 153 (k 0 0 0x0) (k 6 15 0x25e90c5c17994d2ca59ecbb2433b8bb4cdf16f33cbb064c54a1519b2679774b03fa5b4e2eb18d3a99becb117126c758d9651a7e69aa70f)))))))
(br 170
(br 149 (br 133 (k 7 11 0x34dbe97c8497a0a2255190d6c364c64bce649899a0b2144d342fd815a511b39632ac5e92ad3082afb0e5e4dd471869522eb5a060a19634d8b49dbf475e53917f3390c545bd5f22f378287fce5514ce421a7570bb31e7290dbe5eb3) (br 127 (k 4 7 0x20687a2f5b1768bd1d3327296a66d9) (br 139 (k 7 15 0x30569296a2a76b58cb2ec4294b5a8fa8116a5faa430cfe52d2665a5465af6725956b17a52eca82ce6d24dd4552ec217eb3ce5514bc97cee23150bba8ae2b4d6c5452d5da224ec93d85812c3695ac82c462aadd1c604519a765645792fd4b8aab733) (k 6 14 0x16b474fd370d988a4e8ed9c2c35d5e5694e4a3a9cc38aa4e8ec145868e9caee9ad2c454c1a3a229cc845bcc19aa5a9ca7e1769fce5454b6b64fea257c30e0ab4aa33b18651ad22f6a32f8aa670f)))) (k 7 15 0x6cb4c8ba1e93b2c25482c862a6cc0ca997a819395662f0b0a5a5eb2c5e2a9a9351058a9766cc0d5342e2222f154d6d217a6acb50551535ac85962a5dc0d534ce428925a67a1e6ca6658d4b21ea6cce2a22e6fd2c5952d33e2f334ee3a938a5a72aca0a96c5c81cce176122e2a57625a54aed274ccd981a16ad216bf))
(br 176
(br 149 (br 130 (br 133 (k 5 10 0xaf8bb1653d14c30b5a04a3a568aafc544a902b8c754d0b32d) (k 7 15 0x28f6522e88a249a92a9d2babc96ab5abe61857996b2d154b8b93593c5409f2fd472b88257d151109fa2a8f3526b2d8bb64515538ba8e45db31b29a9688b8af2d516b626aa2b0cab45e2b0f2deb2a7296a8eff)) (br 165 (k 6 14 0xc2acb819488a96a6adcccb16aa8d963a475713268a61569456724cca2b665b17044d1cdf8e88ed1e370343ca6a0696a36ff) (br 95 (k 6 13 0xa9aacb71356c8d949b0c99a72a9a8e4dc878a596d153954d475d91561c5c22da6272a3a2c6f1f43f23d2629adf999870b0d330e2f1b1768da16ff) (br 74 (k 5 9 0x3fc5cdf1ec6195f0f0890a161acf1587a8c28e1e7fa1649aacb51398b9be8da068aa16d3) (k 8 15 0xda4e9666aa848ba067f90387ad487aac4994ec91562a5292754264853b252d43c4a206bb274a2c2c87c57224746aca4a2c2f5a1ab3709d9b866b543cab22a8db4cc9518d3324ab156ad25a4dcb53252dc285ea9c9d192890e8a515cbb21e9d2acca56a1c820cb8ba067fa17372acd32ae4450351c3c99a166ccb49e22f2927f3342cd92e8b532569222a2c3c99a7f2d21e30da655a8cd6252a721f151a6892745393a6ca8cf367))))) (br 133 (k 7 15 0x52cbd2fc4a881d15394b60a5f94b17a569524fafc96d6496c14a610e531030525429976bf0d8bf5650523a6aa545227305324bf22c5c1646d204a92562e7d0bb12a54a4c4ed4b82992b38b9bc52e062f50e40e0aa7) (k 8 15 0x4d53b4142fd7614649976a132496c15962ec96a72516ca37e3b4b2526c977536992d56d47544cf9dc5c15f338b88e8a399a77174d5961769d97f176989db2d8f0f49c12a5d96a6ac5e52a28acc5e6a45d514ce5a25a9ca8f178292925d332a32d1973f88899a1ec196aa31776709fc5e8b0522e3ea8eae96a99adaa2d2e2a93c0c0a11ad465999652d514ec5441a66519a659b6434d0218d8e59aeccf8b8285774d62a5da5b172d6071b)))
(br 173
(br 149
(br 194
(k 6 12 0x1b2a5a8a96d4571625691a915eb53251d6395f4bf46bbca481a3685c844bd218590b819fe42d333915f59c9522e859febf29b2f2068aa374b9492f25f0b40cff9c981516a246d0b5464379)
(br 200
(br 144 (k 3 4 0x40d2746d0b) (br 136 (k 4 9 0x7fa16b3a0a9dd35294b535) (br 184 (k 0 0 0x0) (br 130 (k 0 0 0x0) (k 5 15 0x13f5453394a976d5f58d2176557485a7693a367fd3422e53a670f34d4b94d1485c74a8cd52d)))))
(br 212 (k 7 15 0x1355f51d5c55d4a569485512ba47581a8a52909f45e9aa146438baa11e48ea16b532505484fa1d2be6993960d2f87a0bb5272be9055c53546e9a8e86aaf53594aa29099494aa2a3a666c9478590f34d4b4850565a545aa2a545694e6ce445394a90345d465451d57d6922a85ad339c190b34c9be6c50c3d5f5a65ea588dad51590a0b6d) (br 218 (k 6 10 0xafd9cd328b0f13f87e0c87cbd211033fd714d67290a3b0528e8b917af89ca8aa3c2d1b698b3ca5394452f8792196a0b6d) (br 224 (k 6 11 0x1890ff87937c19374d6ce2d4d55965e46e97295c4d1a969ada44bd3b87a4e7f92f4b50585ce44b52751e167fa3721) (br 230 (k 7 14 0xaeafa43cff42e9b2914b94d15352071d1453fe1e81a4e85a6b39306b395d97c4442d159ca3b0548494a5a9ca2242d1b3fd175f8ff273674a887d9d461454ee1e9babf2947511c193947511714d597a9690a0b6d) (br 182 (k 6 13 0x43cb52acb8b244dd4785a368b9febf0afb1d7794a5a4dd5f4b6229cd9c94a3a8891b45e2a6491d5ab8a6a95fb2cbd4b20625b3b54d51536168d94b8ac8490a8b05) (br 86 (k 4 10 0x45cbd2a68b294d5112173916b2128b05) (br 62 (k 5 10 0x21e85ce56945488cd51d1524a91daea6b2922a8ed448eb1b21) (k 7 15 0xff2529ad9c30d7f830a92f6529aa734b29a9aa3b2f4149cb1aa8c845348bd16529aa3a43d0b4d6722d62282a429517d2736943ece21661aff06278ba3c9294d539a598d4d51d979394756982a42455474cd0b20a8920ad94a8749a8a9264935f854d1535cf9154d5714e6964765e82a421152d6bb294d481c748aa6b394449ca3b054852a4d))))))))))
(br 95 (k 3 4 0x11b3fcd322f0b) (br 86 (k 5 8 0x46d171be8b96a82a970342c40cdf46e428b95234d7b79) (k 8 15 0x2734b22f214bc4ca2e954141aaa34849a8296926ac923505d48bd6652122f352a4ca1b490a6ab3216c72a4fa45c9937d2a892068591d8b911415215444294a6a91a82ea48b9326fa55124122e9fa969791b90a0a54c5e9528514697a42828b54b2426f25a90a3ac70a737d33818c9414bb8ba3685eed136d22e8e929475155159228a5a8288aa8a8ea6ac95f5a523a512228d416f2103bcad451d57819a685a9c9fa6b6b20659976b5aa6978cf2ee369da171712181b7cca216a737c9945c5aad64c8938b9be651788baba6f9325ac0cd322f0b1218baba5ac6c8385))))
(br 149
(br 194
(br 188 (k 8 15 0xd357c8aabf0f08ab24b5819fe57e2e16b29272a8c561e43da6a321e43d46469565a885ca5153653969a5485a8a8aa3ab49159c9472373f9490f34d5fdd94d55d3fd6861c5d0f3fd0bb3afc535475459b859514d51db4a367f95142e1e545295350b476bf2f1654d5458ba4e81860a0729879b24fc59976a8c5d039c9175dd6557d2f4d55149d1b40e2b4b05f6167fd3440d0b6ca96722af398aa3b052068da1721) (br 144 (k 3 3 0x3fc9cc2d1b) (br 130 (k 0 0 0x0) (k 7 15 0x237372d4ab57c2a6a5354a12d6522948588a2b0f14d4dd7d5a55f94a5a8e94d88929365159cd9c519565a885ca53969a546ca2a34c9330e168e9398ba367fafc4dea22168da2f29216d227729ae887ad329a291ba6a3ab891d888a8a9b0b3fd0f5a6732f14757d038aa3b4b))))
(br 200
(br 136 (k 4 10 0x167879fe85a4282d355d4b44a69b35) (br 144 (k 4 6 0x26696af30b2a2a5c0d1b) (br 184 (k 0 0 0x0) (br 130 (k 0 0 0x0) (k 7 15 0x13f09da5f1552edb5154c4ee2ab2da4656da81d74c09335d9bea584a9526057b2942d3b8a9fe93a374d30e8baf243d7314269a8c5e4c387ae72f25e8daac87a368bafc2fd7ac921e8aa3681d2e534522e81a171d052f030f3fe9a17b2f3fc6061e7fd3533a8cd52d)))))
(br 212
(br 182 (k 6 15 0x5f55fb3ca45454d9b9174ee1f155a485a2f3916750afa64c44a6a3a9d859e1e85d367243d1b4767eb4abea3e0c45d42537362861eafad221715475932f4b48aa3a96d2c536168ac8505) (k 7 13 0x2374d4fd5151c42e729aa3a575359493788a0a636427d15634cc9518ba3c84d6ee93c569682a42cb21eb489ac3d695f89fc3d46d6864ad34d51f06234c95a65e90a0bb522a8ea529a9154d6a253547547064d65e4d54d40d274551b5469682a42651054752f46d178a8a6c551d4853aa395d4d43fe1e8da3b4d948abce5516c94d475294855151e1695))
(br 218
(br 182 (k 6 12 0x45d3f090da6167fa06c916997ace90a3681b4c9485fa5f299f92999a762ce97ca68a59cbf42cb4cbe724e53b4be230f22290cb505) (br 130 (k 3 4 0xa694d8ace521) (k 6 15 0x22e88a168d91746d7ed328cab2d45f946c927e4d5334e53fb38bb22b6751c3c456729feb440d0baf94d4e4a69b28aa733f2174587e0c85a367f929365354e51187abf2f1a721)))
(br 224
(br 182 (k 6 12 0x14b8aa2e4bd2d85ce56921ea9a8e5dcc79b87fa173714a329aa5ab2a8ac3ece2367fd7487aa4bd5f8b53246a96a64da48bcde5f2922a4b61721) (k 7 15 0x1154fc4e9aa5aa8a9aca5114844d4a9948f24d75a17f4d4fd47c194d3fd1b43ca2c551d4d65e2729ac5cff40d2746c81c56968290f4bd0588a426513f9ca2a9aa3a2073726b0f2074b32e523fd0b909f43654a515825167ead))
(br 230
(br 182 (br 130 (k 0 0 0x0) (k 7 15 0x6597b294752d4e5110bd859114b5766c8bd49afc4561e698933657e9521e4a51d4b539446ce454d9d6a8c456a24ed47546ba16787a168d99329a682ee63a8c872fe530f4de8a8e899ac74d5462383031ed25ac3cc966d3757e523fd179ca3a88cbc455039cd2c85a2b21)) (k 7 15 0x44454e1e3febebf2b46988ad9e1e951a6878a556a8ca6eb45454587993832a254e1eafcbc9c90394d2c9cc152127ea390b414df49cff46e9a40e8a8ea6aa89514d62290cdc698ab87851c3cd34a93540d2746cb4abaa6a6ab1a4e8da06a8c569682a42cb))
(br 182
(br 130 (k 0 0 0x0) (br 144 (k 4 7 0x1a657d5364a5b0b2a2a5c0d1b) (k 7 15 0xff5c4196a5354b594aa28a951536230f2ee4298f370ff42cb59b9566994daf855d0f294e51187a5b6707f65a1e13a8ac3d461470f3fd0b5596a22b294e5a6951766c8c38a88f1ecdf57d4785a3629539455778b92d4e5febf1472d3518a81bf518acdd73b28649fe8dca69a5a45dcc7b4ae729a28a6c2c87ae664ad31545cff9ca3a2a2a1326232f206969fe2d317534ff4fc8ba9b1540e734b)))
(br 86
(k 5 8 0x10528cd90a594a72a88a5475b3692a2a2a4282b047fa1ed2a8b3f)
(br 62
(k 6 15 0x45d2740d0b46d4d41515475354449ad45211155461e45551475354a4639c469a1fbb27fad5f90b9791749d15a59354760a40d1542d5190e8c28e1e6491546e9682a42cb)
(br 38 (k 7 13 0x29b35665711154d61e3febe698a99b8d330ecebf28a8aa6ab2b1b2f13594ae29c9035462b4b4149caa321094d2d2141526a3aa24a539475214153a30d2f2a288c5cdf46c8296b038a9114e52f4849cc16161118a8da59a7f39545b295) (br 14 (k 6 13 0x1712f44a6251bd6b4687174979e431ca95d986295266cafca89fe81a4e8d9518ad2c4d6730548443d268284ce06938a882a429385899c3d692d5054e939445b21671710b55d03beccc992d66e95) (br 74 (br 108 (k 4 8 0x45d0b59881d162a3fe9a9fce551) (br 133 (k 4 6 0x4a511223674bd2127305) (k 6 15 0x40d1717e535353fd0349e9690a0a9351d51061aaec796b0f40e528ba8e8eaa290a0a9d0bf4151161a5e2d2b1d2d5d57c8ed45118b917485be8d9052d60715))) (br 144 (k 3 6 0x2a6abd958d4e551) (br 130 (k 2 2 0x26b39) (k 6 15 0x15f26b3726a8ac3c4fd6367e1e3febe6989f2a66e18d0b34cc3b3afc69abe5161e515359bcbc25ec6afad6da4c14d62e7fa0693a361973546d038a935456a34b)))))))))))))))
(br 194
(br 188
(br 133 (k 5 11 0x94a8ad32cccb2a2b4a8a8ea52acc5ca922ebd253032a353) (br 141 (k 3 7 0x82a228ea43172d50f) (br 129 (k 5 14 0x142c4c5e52a2aa26ca0a90a2aabd2cabaa6a3aec364a2c54bb8b9becb) (br 147 (k 0 0 0x0) (br 135 (k 1 1 0xd3) (br 165 (k 5 15 0x2526cab267aa2273775756958cb35462aa2a6a5dc5d2f48505) (k 0 0 0x0)))))))
(br 95 (k 4 5 0xbb46cab0936393e2957b0b) (br 86 (k 4 7 0x45ca5c3c94a2290c0d1b42d05) (k 7 15 0x34d1b52c2962e8dd652f4850510b94a36a6a22a2a428e885ca5214754545592289215165a82a24908cb46cbb24294a8a52e728eb4c85b249ca2294a85058b8a399f174c91746d15485295a93956529b590f40dbe65))))
(br 95 (k 5 10 0xbd2547b8b91790a3b4b2ec5d9571b06d254936393e5484e5292a54a8ac5d7b0b) (br 86 (k 6 11 0x1a65d8de5ac5c34e2e5ec3d1b236879925ac0d0b41469a665da3632d0f45cc121e93da53f46e0633e1779) (br 182 (k 7 15 0x54d750a58bd649ca3b4b4bc455fe97a2e8dc85051a9a8ad2aeab210254a94d52546f94a8a8e86aaf4a9969034bd1746e428288ad455d5656918e37ca54512954cb51d22e8dc8505dda24a6a3a94a42272a9d2c2d5658baa7594bc8ba3721416e665) (br 50 (k 6 14 0x1658bb4d3346d0342ca8a8a9c885ce565535454d55146e965954d4d545ac90b978c9c0d154752f49c8ac5d1b90a0b73) (br 62 (k 6 10 0x69c5d2743d1b54c5d9b30342c4a51d416bacc8514166a4164254a2469845539519274b2ed1b81a162f) (k 7 15 0x1e57d485694144862a6aa6a829348ea7290a5e46cab3ca0a8591b10f42e5242e734b56485aa72f48481a1705146aca5e908ba8287454ab25ea5e908c751a0a2f1529aa428188d3198e369215e9049b7328aa888aa6aa2b4c8d4162e37932485be95)))))))))))))))))
  · exact (br 143
(br 129
(br 158
(br 105
(br 111 (k 5 9 0x9bc8c6f2a659553334a1255574715a58c5cb88da90a922792b0b) (br 83 (k 5 8 0x82aab0b2dd23316a190b15ce648d3651d3715d4357c5c15c6f91aca4fa1787165a2adf4f) (br 139 (k 7 15 0xa79367b15c608be51e9e4da7c4f9bc5a5624ea2a5d966ff0a3a941ac7366a5491274b15551213e3da253942c9d5697b11237508b120572af1b33989720c8b1cf1654c57cf7237f8b12ec9d57adc26e72418c1aa8b13053ec7) (k 4 6 0x14748d6711e4fbfcaca6a4bd5cc7))))
(br 130
(br 164 (k 7 12 0x9f152bb4acad23696aa253d2bc998554742b31062a55a5d8b1dad352dc1fd1ca7c9856aa58154742cf16f46cfa45d4f30d724a8579168930c54b3c972ecdf5699b27d0b52da49594f37cc3b1a369987d29461b6471256d34d) (k 8 15 0x9d1d495354f260b037929a46d9e918954d4d58a982d91029aa2a3e986b904e9454d562609e6f2248952b422cfa5092a56a8b7929ea391256aaba9548af53d3330d7331145a3a6a6b4ad2e4811be61cd6c36915366e2a7f95366d653568e37cb730ec6304b71be5bd1d632588b8de999865397c528fa8b1526a94a5cadc954f8a5274d50952aa4fa8e65bcb8298aa4491c45556354a6a4a9be6a88d60a24ea1158b94e99aa4d5364c1267310a98ba669aae5775926637cc3b18a1c68ea0b325da1535154f8d2c4a86e24d571aa84ce6a891176c89dbc8d2a15d9716255b51))
(br 155
(br 153 (k 3 5 0x15f5656554d4d) (br 111 (k 4 7 0x2ab171564bb268aa9b471ad4d6c6a9b1723) (k 7 15 0x14750bfc50a8f0b4b42c5432328e91a349a8af62e4697272a8a429a935ac848aacad286f3952a6c58b3305594fca8ab294c8d1a147b68e69af1db32daaf2962eea6aae7cb695b9562c5868eb2d1451d3fc1a46a9d652e28ac5d7ca4d1d532739527f294d54317)))
(br 150
(br 106 (k 3 5 0x10b4a494cfccf17323) (br 58 (k 5 13 0x15a811157111a298918d67fa528d44a622355a508ba1f4a558aa45292920ca15a6eb49) (br 170 (k 4 7 0x17371614624ba9c8f2a94842b5211755245) (br 162 (k 5 8 0xa12c453d3344a94714c45254a6547b4ad1ab92523fd29a488d25ca154962ad) (br 82 (k 6 15 0x58c5d4f37c9384fbfc7b2b4918b9232469e2924fb1c8b2bcbb244ad538834acad6fa34a998e5385d9f5952b4a737e528da5c9ca52a4a84489125692b2b5beab24733) (k 5 9 0x1714a5474852eb913355882a92b422cd61150e8d))))))
(br 145 (br 80 (br 148 (k 4 7 0xba753542454e12d86244838ba54a2a0535) (br 156 (k 5 7 0x51c3a95a5d8946390e8d145c594557a6648976a7) (k 7 15 0xcad475ac29525849570585dc8a79ab92d90bbd69522ee6ab928a61555a8e2458cad9ab0a58d2a26a5da9ec3790c36c94e46b225e71234935295724553554dc429ee24ab0a9a9896b535b0da4296e240aaa3a86720c754a8469d55254e6b31))) (br 70 (k 7 13 0x224aaab43e8ca1955560d2b5c95b710a61fe95e04d94483659a26a24449225d104ca5c95aa912229cd6668f28112b3fc30f5b155c9452a41068b71329223a9126d2b238a62a8ad21d6721bea7e0d1529e8e4e57f58d47418a730ca3b7e5622c75545954a55a95) (k 7 15 0x1634ac297128596261da41ad5263a8a2a5aa5c95a1166f8fd9130507550254ad53d2e7bc483f094c1645711bf29546a637ca7859336a8a9354912e586650c18b8d5a78d5999be29545354ad4b9bc6a8aaa54ea2a4a51c4b99c9222aa94a8e9cc5c58a2c9cccc59952df419e45b95e18f516f8b12b491538912b586ab))) (k 4 7 0x1047fad7292ea2bd1cdf30d33))))))
(br 152
(br 153
(k 6 11 0x61d3c2a4d94e55a51555b09614df522c30f2ecb0adf552e545a7c8c67a9e5854f91d3431abfaab0556a9eb0d4c8a953336aa29e952c4cd878b982a5b1d)
(br 111
(br 155 (k 3 6 0x1776254b48c55d4c7b) (br 145 (br 149 (k 4 7 0x15751465555d09068ed2c8e986cd) (k 7 15 0x14755cc7153b094f87871258b2284ea51d0f41961d494f21e4b164ab98e83c2a3a9c90427577b0b16a9a8a9498ed48c754d454a70a5320aa5834d1cc7418ea20eaa30eab8976362ca3d3d77878b1335058ea246192a5899a2a60aad)) (k 7 12 0x4aaab1d04eac4c72ae8e33d068e84ed2459156892a55b0512b53e16bb8bd11252d3656aae8e25d862b59f0f0b1b3aeaaca4251c54ab60a21cb1163058ecb452e3a15e55d1c970aea7858a7c2eee2ad5725c57a98f6d3)))
(br 97
(br 150 (k 4 5 0x2a5590e2792ab39182b9) (br 130 (k 5 10 0x12c591d49f5a5495641d49b1f49f4e956a92b46092eb9) (k 7 15 0xad14f2b4584822995aaf33e8e0ea4fda4cf2354f26b2b26cad5396b53cb3ab52b938b92b4a14756e5ad4f12929d9d4b26d2f0f1574b96e2752911d1d54e5ba6c4d8bc2872a42a6a41b0b5212e4b1670a12f0f2b347474b9a78a72cea3abcb79595b23)))
(br 83
(br 167 (k 6 14 0xa95649db0c8c4ec2c9f0ae4393f8b33c4e9636f246a3a6b4511d19cbb9193e24669904898599e8f08d16ca125caec798927e8ec706f82942aaa9662e46ff) (br 181 (k 6 10 0x31cff0a5a938587ca4ab22a8290557b16455355552d4163b612524b4af476c2532522d93a555052352d5592ead25a82a2a8e90520b2343d5e1570543e932b) (br 202 (k 7 14 0x4e91a3ec3c754e51d2ec51d3e415215daaa8ea24b8a728e976685552bd8b474bb44e146384fd1c752ed1dbc979b0867a4e46d852a531216154a5897a2eaa5304bd2cac243d1d27c754aa6c48d8e459b2699394a4d9d0a3a48d5f2b1b2416f2ad) (br 209 (k 5 11 0x3eaaa3fd6f4a55a26a8a9f4352b5b5208a7a91fe285272b6f22b4823fca78521ec3a468e95f2b) (br 216 (k 6 12 0x7d286c24489fc2a5656da45a5125a70a224a1298af476564152d568d45e70a34cab476564b55a6121e5595a4bc9c304a9b09052995acf) (br 223 (k 6 11 0xace748291a7d554a91239b95627dfe268cfaaa52891fe2af69bc9372acff4a51243d1d4e4bb20873246c74a4ff29e149b8ab7fa52ad1236398752d35296aac8cab7fa532b) (br 230 (k 6 12 0x1050b1476d22c51a9b2167f8a5a6a6a4d6468e90f1fe9f2ed1dc292764569bca2446a4f2b1fe4eaf2ad25629af220a8db09054b64ea1) (k 8 15 0x9a9f4468c3b55544d164524fa8e89a4dcff5bd1daaa243e8b226866aed1d44904559fe43d772169f2ed1d4490f4e51d2ec8385091cdd8b3fd1250891cdcc73ff0a5325a549a15d58b2bc55c75122254219b555b48e934a10588ea556d2088d2469a9ff694d98b5d45da72414749b3ed84a3a161fea936539d08a93663a5bcff57a932b12d5593a2adfead2d2414a16948eda512308b7c154b43c9aa928eda47feac8ea2a61958516529aa3a5dda70a2c51d42cb391dba99aa5a0b69b084fa6a2996f0f15687cae4e61482d845367855c15693fd5b79))))))))
(k 8 15 0x14725c8727ccf19e4fa3d6f0ce34e8e43bfd1b1597f86f25ccd31e0a1628eaa6c725c4bb3e464769631da62e49731d4712f0b879f4235051e4cf9192ea590525e5a69a1e28e43bfd1b379842bdfe4f99e1bcaf33ca5d3e0a4b8ff1fe4fc15422bd5733cb725c6790ebb983a395e4bd3e4612f230b92756e584b96794b4fdae1e3fca3a7c976989f29e12f4f5cb3c34e8e4390552d23b5bfd1bc3824f6b7f99e5b93e8314f4193e7925ca119e4ba9e4fd2c9189fb5c3c4bb4ef28b)))))
(br 92
(br 176
(br 111 (k 6 10 0x8584d5b482449154dd649cacaa9a8e48e3a948f34b08a1f56d8aac4564819c88edd5599a8ac8e62a95) (br 97 (br 88 (k 2 2 0x33cad) (k 6 15 0x1a47d4b8fe4799e951b61e11a654152b4f832a1d0518c9f6495a9d1351746b8792b82b64274794b8fe43d2d284d95b84d9e53ea9)) (br 139 (br 62 (k 4 8 0x654549aa2b591aa8ad2c8ea2b052c482ab495) (k 7 15 0x8b284d31e48ad648aac495325051294d6462c4bb9b99213b354dd4b4551d82e544d64652d55508b1699924760b7924622a94c8d1a508af69a5a648aa95a4ecd5494752d828342f6b234d2a364cfa588d58856cd52d8286c91a2a2b6964a5354752a2529ac8d3726b2dac96264881828a42a723aca96588aa95b354760a1e44ec159245)) (br 153 (k 4 6 0x139545454b44392a58c744b50fac96335) (k 7 15 0x21d4b26b05254b11fe85a1e4fcacad1053259e8788ac14b152d3e21dfe4556513f58eb33526a364fb05b589aa9f231635ae6a8ea92a2c14828f2c92289751d2722a94a6a52e0b6be69054a762159a7cd53f2473951529ca8cf4154719e87c8c96a4effc3882ab3355451d454ff4e4a59351e5924754b82daef28b)))))
(br 164 (k 7 12 0x20a9092b17242df25a90aca43e6b331374b50ebaa6a4d52a4a6422b73330e0aad0ffa59a6879354aa421f51730c2b47d4eb6b2d4ce0b4f26e4a92dac95345cffa59693064245d3330e0a9b096adc872174f4ccc382a972b) (br 170 (k 7 12 0x199516cf1d26f4b17a6aa96c8cb5351358ba666f8c149d633fd5a45c56cccdf32896c5cc34cd361aa7fb3d694569e51cff95c84918d32ad3790a973916717ba98b9333e89d214bd255164b5216f8d54d505455394869e353171f44f9fe96a8e8b1fe9aa0a9ca2a90d3cca21c4ea165dc5d3313ec337d3759) (br 200 (k 6 10 0x8eb7d3322e9991d6fa6c9aa2a37cc394858c76a290de443e7e99a5a9aab2b8a434f2a24aa9682a432b) (br 206 (k 6 12 0x8ba0b59485875ad33121254bb2c5058b921998b1255be9b252ba9624aa4282ab4aca0a90a4699d3c415216ee2e485be9986999282c5c4f992c3192df4d8b2ce5455451d4d52132505569394869f79) (br 212 (k 6 12 0x9cac52927294ae34b079324b19aa535926f212b2b8ad2b2a3b05272ba94f5a432aea6acb6b2588a98a8b18e8a55d4b135652216a5456424760b6d) (br 218 (k 4 8 0x12d48c56adab111d4a545b3a557519296c8505) (br 224 (k 5 10 0xc3a5d15654d4a5ce49ba0b2113330cca2530f27d474aa9f590acd3e5a8aa3a9ca8a94a576d) (k 8 15 0x4146d2f4d50c94762e999be5648ad2d214153665032cd547aca434f29658a4282cac4e8a7d6494d2d05484ca37d1252cb148505958d48b9be09737e1e8e9564fb0d054d9394d55941521a794b4850595a54225699aa428ea529c905959f42c67294a6a9099282ab496a3aa28bd2a4955ae529093947529252952c5214155a0a14172f1714b879928295ac311d4572edf4d84759287a17394b43565b5941521a78a2d9d4b48533416576d)))))))))
(br 86
(br 170
(k 6 11 0x14912aa2882d253aa9c74af992b89692a4c98ed841bca92d2895458d82cd454992698c952cd3a9ade5594f45d4b34d357f93337e6f212eab8ad2a88a9526432d0ab4de467facaa5a4339)
(br 182 (k 7 13 0x2467fa550b2c430ed225d0e588cd2c54329296c92963aaea588655d52b1d1452f652b4ae29ca926547529545a594bba841ca539274ab58cb44a50bc2937b2aea4ac8464a8aa8af24b52bb4952153326a251d5344cb5332a737a48a4cb5434cd3790855cb52b4ce3b05) (br 188 (k 6 12 0x2d2beac487b34b48b2648a98b22ad133550ea2186a9cd4a99573342d37a4c14b08d33993b1d2925091d65466cd6d264ca491a96474bea934b4a9234d569285633920b21) (br 194 (k 7 15 0x5444e54348d2ba5c7421696c1cb5455d48ea5222aeab2ac447442efa9d9caa25ae5295055da52d2856264cd49a8cacd1374d5925a6a2c48c95a63b0508bca51d23a95a598929e93d957d5d48525642224b329444b6aa8854b3cb34ecb44eaa661cd537829214159b49) (br 206 (k 7 14 0x8e8ca64d15a55f5655d426f1737eeab2ca52d25a64cd4cd1355151d64ad305137a2aca25365516964775a2fa7fa972d34d0fbaa6a5d5354a830e848ef25650b3d3a16dea744b7722a66ab291dc495333ec2890ea27d1d54d7551512b2da60a0b34ec16424159b49) (br 212 (k 6 14 0x94d269765654a494994a3b754d45466a28652cd0d3285a55f66ab128ea58b4cd6a2c484e98655a373550d334dc274537d596928ec14d2a0b21) (br 218 (k 6 10 0x2c496a53355d49aa542866ab2aeaa2a3acd0ccae22cd1437cd51d649454b7130512d1f6ce0fa750e5651bd67aa69d8291d4159a5d52d635514a6424852d1374b99e52c14c349) (br 224 (k 6 15 0x8da59a687d95a5655832c4955d4bacd4cd12d636d22c96964c14485a6648953361e5d5214d65a274895960a5d545254cd0a595c14c349) (k 8 15 0xc934d3790d953919b1d4b49514b4dd0e4a99b45095879a68ba6e5154b9692d90dd42859b351665454a29f752569be251246d45595334dc61a672b53cde45d6b29cc34ad3785c14476969692d4dc67aa69fd2eca5174aca88bb2b29ba9695d4d94a562655a56357d5d4b5ca52a5a42aed2d28449548550a5ab19a834ed228943352cb29668baa25514752d63445c59a2a5ab88899ab24a2a5b8911aa992d678894aed34982d846cad28e89cd2ccda2a5a4b74a32b29516ea1a655a1ed294296ac4879a650b366a23a9ab260a26ea592a66d1452e5a90dd430a164b6a225cb34e92d6851d6253344c146688982cd693cd)))))))))
(br 80 (br 164 (k 6 14 0x14f5541f65aafaaa9b92b6715b6196eaf8958b9feb4aa74b26e4dd0f9aa3acd135474fa11295acd4d2945265ef222e6f9872d515434dc61cad332594d5dc52a9a4be08c34cd37a983ecb47fd151b05) (br 176 (k 8 15 0x4e52945411b2349e728e96b35517476520f26c9533547529baa548b916539be4a51d4e64627323af8c8cd53942d1d272514a489878892731737d339b89ccd4755d5453565ab123a7f91d11d4a8eb29b49551aa3a825aa8a426aab951f45398e439746ca544a8fab14692da9d2c2a64648d3734e6a85853917692a4c38e8b5cd49535652cd0c30c39aa6e9592c9bd4c30cf327476f20c325aa693cd437c9646a4f456c84b65455d4d272db454759305) (k 5 7 0x44ad315474a58f2b4b232d04b5ad7f82cd445e9739))) (br 74 (br 176 (k 6 12 0x29e99c3d3722ea79bed341429eb595953d4599c8cff4162a093b0d77879a75909d22ccdacad2a8e442bd83059a85dccf4eb428a9b35967c7fd2e7230460da4b3a96bcaea55aa63b55) (k 8 15 0x45c90a3b3337c99a9a5666a8ea429c8c345d33a4a6caaad2c8a7e82a9630d4742e1e91d3c1b24ec1485c3cd3a4cac8a887a7f599aad25a6428ea721398ba9e6fb4c94a730f1398b9bf370a59a9aa90a6f05a4e145d54542d394761e4a53945e966166e14b354cd37355214760a20a5fd6baccd54d2669bc552b5a51d1594166a8ed2469a6f2116b53e9739aade4257294761e4a66eb4a0a475214e49cd3c90b2ab4caeab6d)) (k 7 15 0x1bc8325cab57d6922ebca673725a55ad2aaa6b750b78ed2c5b442dad6265b8510b969a6b4d354a5a4d34deca4b537ba91742ca9aac848e81744146abc8599eb30bab72ad522ecb326c4dd028da5cab37cd90cf539335595e9d1d455a15920c98b9be54ed6a7cb5331fe8dcac8baf299a9e95d145a4cf4f8f6a9cd54a25b174ad331f5ab052524ad334753582a1ecd)))))))
(br 127
(br 139
(br 105 (k 8 15 0xa4a8f2d185968b7e16bed0aeeaaa2b3d28ebfcdca2a72284b913e4846d1cd5e63a24b8aaa9c9eed25bd87599255562a2929f60cec9c89ca7f6e33889254b34555e2d39363b3e5a4c118eb3abd0c34947a28d52f48b25451495c2a7c45ac210aad4fe4c6f12abf28ec72e54a284c291a4e921449424acf44aae62a2929f1f4952e4c760d2c2979f19ca9d5d16599261ec812549b5782786e0deae5b9428b26caf5f98f23) (br 99 (k 7 12 0xaad0d9361c529398aab660d2c9e93d2af259c89ece71a2eca12c553b88545ab2bedec3cf4b99596f6249cd2eab231155a55b306965993d515254d64627ab4a934595c14c19595554553d9f55e46a9af61299e912aa97323306972d) (br 165 (k 7 13 0x4ad2d4f5c3829425fa4c15a5cb065a95a775320a64d0cb098727437912a93367a295054557220eab2320a5097e5a42e4ad4186649b3d15306a630ad68da54cb1b89533d2b6b88b22848d408da54ab4b92e3552f646bb2a65097e50ca9afc6f1e483234a119e50cb51673) (br 171 (k 5 14 0x1052aabf15aaa86acd46697f395d8bcb0abfada5aeaab0ce5294b4aa95b4353cbbcd51723) (br 161 (k 0 0 0x0) (k 6 15 0x13b56c12ba8aaaa2d7d6714f4f91816c5150ebbafc8d6753d66498a2aaa84a2aa7c8cc9526b620d5f21257c8ea617633a0d871512dca75d8a2d854fc9c8e761455c4c196cace76f))))))
(br 132
(k 8 12 0x1a64f577372368726ea2a36b7193272aa9c9434e64a54e7ac70c79295b7109199325a9ae2284c956af45594249906a1aa62b70534cc16392d17e56da57756d4d3057a2ec6696e6390b31d2ad30a79da7aa1a6f054b5674928a8292d514a2a7688c155a4a8af57d7129693a56aa2d2adaef054b4ad982bfa492d2a74b64c36a93692aa55992b39ecac14aa98a6a7c9bd4e0a34cbf49eca89256924b54f53537aa86995664a955529a959e93b545554dc67cf64b21)
(br 83
(br 145 (k 7 15 0xd0e1d4f1635fa5a2c9c90a54916af050e1d6b494759c88b24c53131c3e84e1916d58589aa3acc4c3cf696b1d7c41486af958cd2fca15c576c71762bec620abb63acc4ad8ebd17e9298e17f773557735) (k 7 14 0x25692afd372ac19b21a59215d95e859155e8892955b4ed8e9a8bb52d5b294572be566317657d0525b9b95857b372b648c917695c14de558bb9b8c785acc15c92a5b499392b57892a5b49638c74966b431052fcc145927398908cfd8d9395a165268692afcc9967052ad8e93))
(br 146 (br 144 (k 6 13 0x26e5bab659aeccd26f150cf20cb34c65a559a619f2d6494982c6d6b18e58cb29634782859d7d922b29ed8d875ecb19929ec9e6f3b19257da631d3118298d1e5b0b) (k 8 15 0x246875dc5795969aab371a6b71374b6c298c9c4549be4d6f69a4e3257648d9abd1374c566a92a6ada8e4f923262c2cb5055ed76564b9163acac2bcd4eaa9483f97658c8e7217b591764fae482aa539b8b1c286c727cbd5f93127cb35f5a61525eafd590cfc2aef3d96833e7b852cda156c59d0d3b34c9db1e0b492bec8afa9baaa1729ee6c57977bf6b46954d7791a7248cd34dcc7a1a76938566a62ccc14f8d258c1463b4e3735)) (br 62 (k 7 14 0x51c41cac31c7320d752a549a5d4ca5e0cb31673b297430bb20d3958d8e54a572312b4ee0a4f59216ea92165a16f2b2576755cb192721a58b3d8d230c95993e8751cb75d95f0bf95a872d326a1d2ca99664d6c705135aaac6b8aa620b2d535354a657236381653e4590254d0b58d1b69d8733c8557272b351caaac6a39439cb1da74f) (br 69 (br 188 (k 6 12 0x4f60b1b50d572ed55326a1d2cc912ba5aa6abc8c91aa6a1a8e54d2363b4c24f5358d43a58b1c1656649534ae476b) (br 195 (k 6 13 0x14b59e5a9ca6a95d8c24e969de0cc1a0cb32569ac8c9dac6ada46d31494aec6ada76325664ae476b) (br 202 (k 6 14 0x106d0cc5055d6968aa7b532cd4324f2b0955fa0a64c840cea398ed3a9a8658e564f5318d8d390eb3cacb1c86974f) (k 8 15 0x31c484ce63b4c96c6c63a92db923b3d2c1075318cb350e3658d2350e9652ca5b4ebb99d5751da64e49cc54cd17ebb638a427b05324bf8d92350e962a65cadd476985fae452a2466a558e4509ec14c92fe36a5aae12a7f2cd2354c6751da60be4fb4d232fd8e6125625a416629eaea59e934ba994b56f0649d6658cb39d92752e86139556cec72a4aaaa75758d2b91dac31d4351ec651cc709f63e4da64b4c98d8c721cb1acb672ceb1c869658d8354d431314f6a6c1a874b15363952b1aef23b5ec4565274c6a6b1a8659d2731e7649e5654d2b919635ecbb46c52d3bb3a4659d438db4e675dca5a8691a6b5751ca5a368715356d436997e91b1e9fa3)))) (k 5 8 0xb350c918c92fd0ea3aec668589763dd9d5790a6ad3)))))))
(br 111
(br 99
(br 145 (br 139 (k 5 8 0x9d36aea41a1c5d4832ed0fb31769ca573b27a96a2266d892c6738b) (br 154 (k 3 5 0x21e82ac55319b1d) (k 7 15 0xbb125a2aaa98a6f631635f8a63292c565094a64a5c841a3a879885dafc979f0bb44ac25f1054453158515a38b98ee2c84a2b4f2c6aacf4a790e509a16dc834766221c5fc2d7221c85d8d3b9ecac58d8b5fac2a7a869e93d10eb1a77a120d1d95dc4565634ee8e24aa5e2d634ee7251e562e63b3f))) (k 7 14 0x16320cb350d5b1054a51d20a949258eaae97530aba99064c4974fd2149a87471362fc979b9930cc8298c8350c5f2ce971725aa5a1e4b68e2fe2f2b23a23aa3a2f4b25cab8291d25c7b2ae6e2aa9309749d2444aada31126360d434ae1f3b052b06aa98c3310caaa4c52d0d7e4b84c4cf2d5585f9575360c5f95763829631cc2ae8f6750d834ae1f0b))
(br 94
(br 86 (k 7 12 0x21699cb555186a3891a631d438bb4ecc38ba1f4b1535250e192878ba1f5905cc8c91ace978ea1221c8b0964393339a4cc38b90f15d552e448aae16bf0fe2ac871552e2e5162250a48a548e96634d3743cb339844c750f25709559172cd312b88b5cac467cc314b8b4253b8ba624c61721) (br 92 (k 7 15 0x2fd2125423d0f549164a92e5985725d5643a240795f912ab4792b4846b4690e4592e4a8bf25487509667f14fa58a7d2d592250e08b41c8ca134d0f4a94b1a69595a74479121127f21e8b2152a43d4243d3ab1) (br 146 (br 50 (k 5 9 0x294b311a477571723a84cfd3528eb8aaa2a4b38e9925dd4ca3a1e85a6b2729f21) (k 7 15 0x2c6c2532469aa2ebf10b4251da994b4cd3bb3891c75099f9471b54920c912ecc94762e4ee428914b4b68e14296d1cea28592b88c928576234c98ea1e4122aa785e4557e24643957531425995240c5d21449345885e8a90f10e3592e8f15c879cc814493f4d529a79642c6a69392344a1e23ca7186ab22e735fa9e95)) (k 8 15 0x1514d52122290a259923b8913f8aa8a90a6b59112ac9625905941ce434d66529094e8ab2cc9d17e66d142fe3a43e1290a544ba2e5d93a53a145968e40a95134908388a6a96a664cc839c87526b551794257ea599a65296858915f99aa509ac44f29ca129512b556d244a7315b099513f9ca5b55b6866aeae6995550d43d94e85976a54d416469a8a124893a95a4a841420e9e469c285fa96da27e90ce559526aa1a46a2da792daa14b4825487551421d43152689a94a8aa84b217e831d52b43c90ce487d654926e9c90faca92590a23c942694a92929695d1d3b09769a1f0b23a95c8d1331))))
(br 89
(br 130 (k 7 14 0x14f1533d4d420469a66732762e5593b1ccaf2366e15c8d112ab4b93593ab411a39ab62e30d2e9b86795ab8d4d3593a0c54d5a33c8da4ace24667cdd0693d8c2767b236929aaa649a464ec379cccf142af23e2e4ee4e292909ed4ebb1564999e618a4cdc84c9ea615b3b4b5254ce2f1d) (br 105 (k 5 14 0x26e3394f2325c6f01cc83174792ba94631ed124e9761cc7b15a4a9bd63170ce4754eab) (br 150 (k 4 8 0x48d4b4ad1a1acb152d42284b94e4ad4bc5d1d) (br 145 (br 149 (k 4 6 0x52c3791e41c5ca599ca7) (k 6 15 0x23a5dd57a9a5c67058a7a67d8c6e568964b95e25e7e9dcdc31a9cb0a7a8ecd4244468ac5c93a66abc9acceaa2976126e99a973d9c8b1234975693d0412b5874b4193d2c57717)) (k 6 9 0x2b6a6a115e6153d2b4934bc5ccf06d2b49ac75219d91d99894a44ad20c489071112688ad6a9a7f1da59274a55760e56ab)))))
(br 84
(br 139
(br 145 (br 88 (k 3 5 0x46a0a892549d) (br 97 (k 4 5 0x811164ba74b092e4aa4ccf) (br 157 (k 4 6 0xa5ab3612b2dfa66bbcf52b) (br 187 (k 4 11 0x23453172569925f9164795c3f11e631ec93) (br 47 (k 4 6 0x19a82891aca347b0f66792753) (k 6 15 0x20c8f1ecbf0bf1e4cd4153d6a59f62d5946aa63dabc5c820cad4ad125d99e8d1ed5e2313d5651aa98f637)))))) (k 6 10 0x93242588f295cb44b92a8325aa12664194a58986bf0ad4b8da6794ac914330d0b15a4aa7b336794a13aad2feb64f6d305))
(br 149 (k 6 11 0x42d3307f534ec2971d91aa6a19114fd8685d1c10953e972351d0b2bd5c19311476a6a1a76a3a161ed3f61c9c53caf47646a1a66a7) (br 144 (k 4 9 0x2a6a3a76b795661c144a9731125a64a0b0b) (br 154 (k 5 9 0x1633b48d3359c9e8b25689d3653d12ec3a492398c145f96266c749ea6711) (k 8 15 0x29c43ccdb1ad6326769ba96631694c4cfb1b26ada9633e8642d4b41a677b2969da2c2ad9e85855d2e762725554f24d2e53c2c4e4c99e8af1eeaa5cc4488ad29cc76460919925f90d2f0ba1a66246969925fa5d873f2164ed86ad94728ec3a590b4182360acf30d3b4fe67671332976769c4b8c7770ae23d5c9dcdc85d1e0a41450cdd2a15ea38ae4bc2cc35f8a52259a42cc325c2fd2f7718649c9c4b4bf4bd5c67cde7f53)))))
(br 74
(br 144 (k 5 9 0x1730b4d517aaafc56aaa9aa968bb4c2fc932c62e9a88bab67737084aad375690923d6305) (br 149 (k 6 14 0x29c54c8ea7aada7e8ad1d114d517aaafc4695660d3f4f54ba390964455b354b51d31ab8479024e962af30d3b8b83753d1d2bd4f2328eab94e5a51548e2ed316b859869a8ab95c6791a770f) (br 159 (k 5 10 0x2731d4445891e5c8af2c4bf2e44e902ad918b92fe96247394766e2e4812fc972bda717) (k 8 15 0x2aa30d730f126accdc4961e8eaaa9ba734356c1ecb94f676d30a755cc610e9eae5169bc8c30c61d9e1e82a473309711b2334d5a15a49b4d2323d9a42d4a2350b508699cc9d23d622c4ad618a10ecb126e699cc5894a8f5f84b9064495b2347433906a123abf08b2bd624493ad35cc5c2aea2ab3479e95992aaa51d72424a89b32556a3a51c91554ad1731d9ad4c82861ced4387a3a10e40986971ec49a94a3d6c2b4d982b3e2f49))))
(br 139 (br 54 (k 6 12 0xbb494cf2244ed1d828d3969cc52a3c589862c55a44a7454c8330d92698d34ae5a115251948510e3ca95156653544646b914a618752248290f61568ad928794857281) (br 49 (k 6 10 0xb926c909a682ac4c32fcaf17109d35918cd414b15287344ab42255a6c99a2b53a2b54a26d2b5798626d7281) (br 44 (k 5 8 0xa52c44a51aa109ac8e5239ab4295626c99eb90af5288911b2311aa533d5a6186b3657281) (br 39 (k 6 11 0x2b44e5429297256dc42e54a67d2469a0a9693d91cd494c844e99a28525528d33245724c331a51d568cf6197281) (br 34 (k 5 7 0x162a52742b93a43986ad17ea586f1eda64e5254d646b906b3344164687568ad25d8621d7281) (k 7 15 0x21d3d2fd2d0dea58a5496870514a668d65c97ed304bab53a1a57d5ca5241549444cf2e68b350d34ed7247a53211429286f21c1a48d4995f23224cf56821d1267ab54a0f64999e1f8a53791f0548452a1d7619aad619215ca040f2276737150a4a13a651f4854943ecd4a55c8b92fe929089197ca55685da84c32466794aad19e6cae5023124a5c8bfa492b48e6a29642294c32e5023b)))))) (k 6 10 0xa12bd0e3394fa38af53c8c274a1438ae93b0c66cec5697294854e0a85ab456d544492e42d4a9f99b250cd82cc45544bcb4d385ae50321)))))))
(br 139
(br 105 (br 95 (k 4 7 0x44da4c128f3f5dcaf27e4fcd54a93f4f) (br 99 (k 5 9 0x139495552e4a114c4f93f2ce733d2aa8927a829825f5672b) (br 79 (k 6 10 0x2bf3d4e52d4dc2c5379eda53f182c9947c3ade9fcec254cd59890d24a1b48a12b67eaf13db496660aae5567f4f) (k 7 15 0x122450e6950dc3251a6a8af294b9285024857a0dc528ea2f1824f4a8bb2f45713c7e284952f4f69724c19aaaa55252e55e2055a60962418529925cabc912b5761925c9026aa5cb10ad4ba5464976a54ad66499bc415214495a508a52c4c10fc934a84aa953f17cc62ab572eec9d7d4f4dd3b4fd66a7)))) (br 99 (k 6 14 0x13d4fc5f26d57043cdc9ea57050dd3bc989de4d769326e1b8a6432a6630a3cdea6732b3830a19b91d2ed3b4ba0ab311d4fe6eafaaf43) (k 8 15 0xa3a5c8f2fc4b97e18d3e5ed4c4b97fa3095d15555652154525193afab661aa69ccb55e2be6e242af64896acc7325a94a775313b53d6641aa6bb30d2f6f079ac8a3a5e7a909425892d28ebfcf52b82983416aa2cd5320ca128633d0649c15555d8aacf4aac8454c1450e0abb64d5c9684b9272d28649cdc8609751e7a58cb4a12fc9ea42c9c9896aaa9bd4da360cafbd99354d6f2869712ac32d80a157cdc86b3324ce12b394744f5214bcb458a84e73f)))
(br 133
(br 146
(br 144 (k 7 13 0x2eca72a659abcc715e5d82f65b478d821ebe9f4e4bb63afc618af31e5aab2a65592d8d8bb49f365c93dc8b0e2a6fac91534f97e5398e32722c39532a73b4e6fad3157a194ea78c154d5ba3a4e342b2adb8564d4929d5b9d8bb49e621a69f2ed8f0514e638bb34c4db1e625999f55) (br 164 (k 7 15 0x51c9710661c9ca728eab94f0519e538c35fa0b3d13d4154a6c8bf4f5525c851ec6afaa669afc5cc16622fc8760b1c638a731e0a43a045ed6787aaa58e0a43cd3415554c4c163a5426c96a0b85529726088da0b3133c41b046099e82cf5529f063a372d9e92a69aaa46e0ab310f46ca1b1cd35f90ebd) (k 7 15 0x12746cbb34d4f2ae93a6eaf33c4c5374f6463985cd84bf4f5a65989ba776116f46d274a853cc952bf11d91e5d3da98636a69f18da9aecb0adab2a5298c7491c3d39c28d32cc54537a39318eaab53bd8d348cb3157549425ca1353b8b1c918bb55496aaa64a7cb1a3a93a3669afea6bd)))
(br 97
(k 7 15 0x21e8dd9c6320a9397e9f0bf3352e15a4e8e66aaa54e2473d3350212e5fcb5114380e6a987a5ca12ad2721c4bc8d2b3f15e8d99282a46b321e5397e17f494c4b94b8e6bd20a64c8409f43abca7b1882cc53f304b3939272fd474fc8611e579832729e1e43ce72b)
(br 132 (br 86 (k 6 10 0x15324d3f3f25424f055552a4fd3f2b1a627f3721d2757891a7e8719a4aa7e9f4b8ab3259eb327aaac8458a42bd) (br 80 (k 6 11 0x155545454ed6d161a2a72bcadb2b256bd2c69199ab38cd2c567aacfc828588aec721c8f25eaa57d4c20ab3254a99592d255375567f3d111365275f895966d328b374b67a1677f12e57d4c4bcf60b49) (br 158 (k 6 12 0x95c1475549051d562609f49caa664a569fa4224e54c151218e55d24c112ea948482a24caa50ca3a94acd06d6392b4fccd3250229491276924b555909c46992eaa953525399ba0a95) (br 164 (k 7 15 0x5290a6aafd2115290967055b49097f550bf34ed2aa863ced3782a545652a908b31b4d52560a3520a5a454c152a412aa4a89582964879564e52b698a95f8bf4392d9083a94ea92ccd325cd93549d15290a56958299482882a952a6c8954e895609c42fd52489b26a93a609554152a7d) (k 5 10 0x23ab7ac6a1a8b534e4a2a7688a732b17e8ecfd21))))) (br 83 (br 164 (k 6 10 0x9faccaba7f8350ca3aef6321eaf8909ce8625cc1498c74849f698afcf52b3250559de4a18973054349967bf16612e9313ed32cef3a31a687a0b4f) (k 8 15 0x5d47f49c6497e4f4a155646a192639aa459cbf15240a254234d6b2c6c19a73f988a94e49f6b44fa05852ee7a2f2d3bd93d4c4a1b8b1c12334e7a9891248992af2aa4fdd51d9facc0abb1967312b67ebd20a07e3dafcb13356d51c8141542246399270f19ad34b4498c64f97a54afc6854f2be8a96a4f05988b1335055684a9022fd536169c9d85791939d89a1e695f4568cafca44e5294ae54b0b4e94dae7b2b0c94b495554d59e86ab4d2d1a6bf2ae6212eab4a55b21)) (k 7 15 0x9fa9259e424870e6712b33eaf7751c3250548d6613ed324d43414cf90a5c59a1c57d555f89ec9d1b828b351cad2c4bf69a466792b25d3f879f434cbb2be5634d5590891d5d4725d27548d348ccf598dc51c8749e5649c11cfc416c6a9d25522ab6360d5318cc934e4212ed3599144fa0a1f5a691a1e0ae4a9f4d52526ac857e533061a691a5d2721e7ea98bf51d2721e562aabf2370534ccf9092359984bd)))))
(br 103 (k 8 15 0x4de0ac8ab34310592af284905b5d2c2ef59595a75ae0aa592aa6ccd3b0e69d986222a3a5291aa4c15f8b93c96229c5c9e45497260afcb1458c31e50229d254cc53923928b19995751d4b2c586a94acfc9f9061870559488cfe6625c9b30e476734e4baee4ce4e9b861ae5554c5259f84aae549494da50c416aaa4ccef614e92d0d23318c313f54572585a75f6aa5464a5dd65a48b92c93f54525524db33b384fc6359d866aa5505408b12c69891d30cb15c8aaccd43414c32c4834ea528da551630d250ad4b85fd364e538bf26cadaaa922ac8192ccc51d8699c6c4aa6658ced3f35) (k 7 13 0x2673b50c91a762ad23262bf916a7ced4e5548b13f5bae66627c8b92cd49d8446769f4954f4ce6b490cd2fd6e48e4a292b74de6684af42732516e8aadf4f14792a9f672733f426468d8b141482d25099db1cbbaae639264d4bf444a794e84c158f5b8af15f4f2870991882a9d772dd0909f53b36772b)))))))
(br 152
(br 146
(br 127
(br 141 (k 6 11 0x48cc6abe2438d96a8269b52bb1762ee5a9f0d348d418599e8adc4327ab60e52b7ab62aea7ca5266797631d4936e170f) (k 8 15 0x63a7ed32fcdb50c5d982579a61a7531a6bf5e943152bf24f4134e924b4ab34c54e8e34ecebf56d3b28e9cd0d8e4b5372fdb70b05ce6ed3a98d39d97356d4f173a3aaaa7b4c2ecdf64cd3a394734cbfa9cb617211a66f98f2304b6cd4669a86a7ab642d5f4a55bae863b4c59d5985aa267d0e929fa6a0c1b9b069328ea7b069ba8db61724a4bb5eaae54d75712a2aaa86a099f3591c3c91a864ecb1a39235d94348d9f05))
(br 141
(k 6 13 0x57d412fa62e833516f4924e54d1da89516793748d3b9983f967c1a6649c3ccf94a2adb26a5e98e9bb4c4a4a1aa2a0b1ca7a82db19931cdb57cafae28eaf4d3b3d261e1b6c5d064e31cdb9ba430b)
(br 145 (k 7 13 0x9c9b6b39768e8b1d4c58c972ee5a69abf67a3b1d4f15353d296d8a3ac753638c7aeb7c4ddb66fb3c31eba2b6a18a092ccdb3b1e161dc63a8dbe50543167b1b0e4595eabd755225aaaa830b2165ca675db899e31d5717942e52479792ae1b8ef635590b63d9c9cab2bcab69999f716d8df364db102cf0a158986bbca66b0f) (br 147 (k 7 15 0xb184568e17f992bd639c976c719abda993743eba2b30f2845655ac2ae72d153514ab5495b63afe9215f5331ad08c244a1ea2a0429ab64496727d7ec713999aa7376d8b92ceab31c9ca8ea7c16430b28f35) (br 135 (br 154 (k 5 8 0x157a3d0c55a5258c812a66e2ac812e686cf082d8d57a3b4c6c99edb) (br 159 (k 6 14 0x16ea92faad91b2909333c63a8e52619292de66bbae2afb6d4334c4cdb6ad9a74705b98e236976328c49e4cc36d9a741) (k 8 15 0x9ba9ecec2c5382e4ab5faf68e2a53e16733552ab10537d5942d52b95168633cbbc2c949a747416662c660aa697491be62cacdcc5fab34316334c9628d4366abeadd9e162d6acafb0b2175fae8bb94334ecf0b9ba9ea596ec71b267852d2a5e95b7d29679146a1948abd6c52eb77b19f7107f30e96abd9c5c6b74f17b55ec6a2cde82828972a29c87314c44ac6a319a9363858d2d54d9e8b472ba4994737858a7c2c53e3a2068eacabb372ac14efad28f250ca49bae2a4c1666db))) (br 155 (k 5 12 0x50e8eaea728eb1c6989f2725dafd5f5551d63967530aad758eaf272aaa3a99b6c6dadecf) (br 103 (k 1 1 0x14f) (k 7 15 0xd32a6a49b614255b7e5a5056d8296723c8eb1da74708f36cb38be47936c7a3a7c156df96a0b4316d36e8e829a73310534e8e4b505a1a66a71a636dbeaf18e2cebaaf52136c416c669825d8d535dc5f2bcd3b992d5068620aafe7d6b476b6c7a3947484db99afca08b94a44969a0b4f))))))))
(br 127
(br 111 (k 6 11 0x4b436f0aa292a36c954f6aa59d570b25b211035887f2ec5749ca74a54649e965cdb70f2969094b4854e15c7752e1f23) (br 83 (br 135 (k 6 12 0x364bb4a44a6cea7a770b17956db22fcb185889576a2254a32fe524a4a90a8b1284ad29457a13062a646b3a9659e862aa4a9830b2ed6f4a54682d7c10d625f94682abc5fa0b49) (br 130 (k 5 7 0x13ea4a43472c523206b795e969a14b496d7c6870e626bf4b91a4f3d) (br 136 (k 4 7 0xaaa96bf1b24f4d952a9e3a9ab2d) (k 6 15 0x18753c3ce84ab27aa8ab6af014654d7f0f832e254cf56736d419695649cc124d435f9672ac579570391c2c2955553606549aa40e46a595648d7f21)))) (br 160 (br 130 (k 0 0 0x0) (k 7 15 0xd905f9b6c72ddb31b16f5de373d1778dacf2927b270a59b76f1b6b396f5b6c8bf36da72065da47672de530f51c25a7d4f54a2d250a9ea5129950dc6a4fc20ece6d97e9ea948a294a659d8751cde12abf59d3d3a89d2ba93a7ea51d453da852d9d0a20caf36e8a36d494f6ab0b)) (k 7 14 0x2a2ad851b1e5259cee5bc3c57c778790f0b029a52adb1cb787a845458ec396eb38b15dd67366069088785c8c46ea32d51d050bb96f2381a4e5ad5b2ceb5ca4275629396ebb87a428d85ba8f6b4f49382a2c3051149cfaa5a424f5298d8a8b1c770ad8594642d525d9f61e21f872165d9b351304af9183f9272915260c2d5656d5549d212522c5770f05baee1e90c8d175d))))
(br 141 (k 5 9 0xb715f5fa8230d4f504aed44b3cce1e4f51593b6d03) (br 129 (k 8 15 0x4da7c8f5bcaf504504cd14f0552d6e4f987253675dca0951a599a828d937add57618d0a824196757ca4619775114ed991963525870a1aa3a14cd4f670b195caf5254ea0b1d7785c3c9194e5790bc38ee4faeeab8d9246829a653a8236496414872bd1c69a829f63d3c55e52b8aeea09675de173f0b3a9690d1caac754f968a3c2d4fa091d504a3a9eaba429f28eb3c2da655c69d6b1dca785b36c7d9cc352e1e31c30e9690d1ca5a435714f0f91b7c66e8e61941524af20cc785a6a4ce2214eb398f0b9683e98f6fc9f53c2c4f94ec32dcd956e1f27) (br 111 (br 145 (k 6 9 0x8143a8b875bc2a4db3373e2555329aa5556429ed1cafb1c6da525bd5b6c9762c76f1773b53d8e10b63ac70e6855f52d4f0f) (k 8 15 0x1354a4b7ab6a8a6a94d7c55e52a6a22a0ae699b6c93b0c27d436394330eae6dcec43a4e254a50ef552a572a298e9484797ea51bc83215b527b5530e3790745a0895295552a4c713da38de52d05562845fa14453229e9d49e97ec2a942d8df4517e830bd2b5452a87329d0a52aae5a11e831ccafd0d7330c20d3e138de5fabe7717a5697e3b9864713a4797e55972a2c9c5fa9c59ec65fae61be86c7878bf53d3f10e2388f2ad2933d9c4388e5f99a54e429ed1c40a422fa9da70b)) (br 145 (k 6 11 0xcd50652575392eea214eb11fcb72bc63e7c2b96e57afdb2504c3342a7abea72bc53e1d770af53a82bbb1e1607d63956d913551562c4ca50b217412525b9b285b0db70f) (br 105 (k 7 15 0x2833f0a4cfd8ea70c753abd3353c94a6a5584f9f48b29d295067629e1614ebbc2d1513e8594f33828a0cecab5ad874144158f0b5df3e15685b1c7f2bd0529d4629d576690514f0b5f899aa2add7c53a8299941b1aeea7c2ecf0f) (br 135 (k 8 15 0xaaa6b412c655cb7a794559cb7a0ca419cb794b0c4ee9eb3aae2dd875104aadd2761c5465555414b3d16824169a4562259da794ccc6d851861ca49d2acce9fb38bed04c34795e09d308535c9569f23caf083284b92ac474f97e444bd2051ec30b92ad3e479aa7d938d52cf29274ab15677204138a32ba92afaf4619269f538afdadb36dd4936c378b1d35294ecae58d3b49ebea495ea70a3b58dec1b66be9b624f4936d5f49a874163c2c8b) (k 7 13 0x4cc9325aa0a8e53a8c5565aa29aa585453560a5582a4feab30c61a8ca72ec61ae429d466ca5a5db557f2728e539732fc96a0a5597ec393abc6967e558935f85fa2aa3829055145095658d835fcfe8207d82d0457d4ea112653afcab938499639faa6a1afebac7)))))))))
(br 155
(br 146
(br 127
(br 105 (k 6 15 0x8baba2c68327cc931339a9c548ac8d3b090ce4c98aa1f5b1822a3535853958d5d163214ee2aadd1c9ca2a84cf44fe2a51e2e87ca45e8da90a6a87a2e22a84d4d3ebb13d53e7228e64aab5d4e57b0b) (br 93 (k 6 11 0x2ab53ada8f0524294943152f7170a3509825f96150420ec75b51e0a56d7b8b97387cac4e55125309598b39a97a8a9774ed5f56e2eabc8c9cb6e15e9f10664acd23958a13257b0b) (br 135 (k 6 9 0x27ea908347b34c12bcacdcc5654122a67ce62e9fa6b431514fcc19494f2b0a3306562a4cf2bcc128db70b) (k 7 15 0x13ea15545466a57aae285433267f291294fe56a9cf4cf0a36497e27f2950686127214892e5924f68f214a4a19d89caaa64cfc59a8cdf192aaa72bd91c5414657caca79ea8e18257aae4f64eadb6d2367c1419b2336e7248d5356d9248d2913f4a51533e473911250972678db94b24147a8a72a14b5632b6fc5c6daaa4e4a2aaa55565a9a72a0cacaaa72bd2824e555a9b6e4f0b))))
(br 111
(br 147 (k 0 0 0x0) (k 8 15 0x36c6d952cf0a328294a8f7b5cdb6aed6cd350c2ee8e8f467a7e6928e8aa5545a18a9d453f51577ad97b61d3f5ccb325267d0db62ec974fccf0dba8955aca53772a2599512459ec39a7b32a25da5225d379f17667e2e962cd772c2b7abb5b192cf454a3993212aa8ed06771711d4a59f330b2aa71515e5dacc5bd2d57d6c5d953ada6d4515bb0a2b3b8ba4284a3a9fcac4298e10ab0a347b2a29fa6b411424a972b12daaaa729fd4d5e1626c927392b4adaec5dab79b556ee166aad85414567723))
(br 133
(br 139 (br 105 (k 6 9 0x4f98e5328eb0a569ca549cd14a7b1639a762a779554a157c545f8e6a7a1ec116146d5eb7a9e63962b3) (k 8 15 0x29496aa6c14544f94e4797e57e4c829425552b474bb5f9af3053e4753954d73bdb1cb9966316aa9678327295a8f9314259dcd5e18267a8c9309ca8d592c4cda2982b35ddbca3860d3cbd86e37942af26c732ed061cd4f142af5194753d2615ebba8c93c9867983452b2adb06b2d454122a67ce6870f28253d5150456d65922b242b276e1434d97357d657753ca2a9f61286a7d061e13b49e4e8e306b9d863b1b)) (br 103 (k 5 9 0xa349c5553999b0e93a3687d749c8649573959854d854f36eab53) (br 135 (k 6 11 0x12954539182b992656d1513767a18732bcc169af6c722a44aee5298284aa21a647d3d5794a832b11e5784ddcd06499460a14b95f7745666db) (br 95 (br 109 (k 4 5 0x50d2314357ccd1b11599a3727) (k 7 15 0x46d27246a1955d98b3d1c9f4e5554753659eee4e51d57a4e34ef6c72aa939a62f65dddd6d49d554758f530daafa3a4b55223ac74ccd32e4574a93e17357b076f2ec57b4d27478a927cbd2e7825dca0c9ece2947b14f15028d5e438fa69a1295b79525e94f235082a4bdb7c8eab2b)) (k 8 15 0xafa9e9ca832b36cbd99350e76bba365ec54ec2a0a531d24ebd9b73932eb0937552472b2ed1e29c225a6b9a3693aa75f23a5dd9c93cacfe2bac2af7472eec2af6bb13739141a3aee48dc35ccde49d2334ebf2bb79470dad79b6b7ce52b14326d3ba3a56c1272ba9b7154fb1c99946c994e9cae6a08508b33927d1d55419b5791b66399055999fb99a72b638c3c8c7350d1b5ecd7a67276d853eb33920a66a72a0cac9cabea7ab2a0b6c8ea564f955c7a8ecfabec7156698dea6af)))))
(br 105 (k 4 7 0x13351c28b15a19829fa3717) (br 109 (br 135 (k 7 12 0x7353c0af6794273ada568ddcc3999e25dab2369e1cc9b53ca1b9a4e9304fd2d3995f83679475062a456568da8ca0aa29f83dd6c66b0439912499473f948a93042ba8caf316aec6d9e5ad4151e2b6315152d4f94929a3ab22ce49d660b33) (k 7 15 0x4db169d8b6cf67c12659a5f065dee74f126bf1232cc9328d4f9c9922caaeca5418ecfc25e7e5babe670d924c6f28d3f29649946cf2cd3b4b9cc33e8655646af25651e8691b1c60d59545b23267a48c91b668e499234749399921504a1a66aed1ca594b90abb631474ccb3b0c759e51cb1d053b8ac6c9eab2a1a2b27)) (k 6 9 0x12950428d3e409525053fa1cd45cd631ad8b50e6b1b2e6c589b12a58946af2b2a0e2e8662cc10dac59769ba5c5d33))))))
(br 92
(k 7 15 0x1174ecab59c1f42ba857e938aa966c720a554c7c1ae6b3dbcd9926b9c3c2857e57b4e2e2ceaa942bf17e58a0ad7aceaac3cb314222abe670b46c8785da969fc452342cb1942aac3e9e106a9aecaf2b70f48cb38bbfc445fe85a4e3656e87894a8eb742d0f99c0cd98b14549f1ec892cd1d57896225362ab512ab3d59d1152676254b149d23485fe1632348457a8e4fc5606146ff4ee1edf)
(br 158
(br 141 (k 4 9 0x304b3536828ba669fb6cd3) (br 129 (k 6 13 0x16349cff050a0a572bd49575fe63a4ea712785a0a2a24eac6ff5bcc729cb1abe47410ab2847bc1a8e615454d55591a428ab7d33) (br 127 (k 7 13 0x95297351099f90957976a58a8d353f2ec1fa525dacdbf1115b9aad6a0abf272963255584c842bf2756d4b84c152314684ad649aba9186695eb328ca6a8393939770b17759d76b48f6ad8a1142b356cc3b2723325bf17) (br 111 (k 6 13 0xb35b6c24a8a158a6a56858dad475968a2ce12af166a28a1246b357e7c54ca350a2a50551919922eda73b2d23d87bada2a9b) (k 7 15 0x1583796c4391ae6399159997eafabc23ca161d5f57a8c14239abd73b797ec752c5255f4793e9f884acc83213335cd5e42449d524a9b67d24e5493e6da848f5f95f60c48d65aecfd5749c4ecda6d95f871239fabf6b2d64fd5527d4227d565fc2456eba93aa291d058e0cfb1eaf2feee8accc36d7e5795fbdaaa59b1e2f0b2129d962af81937750553cfacd5557d5e27c8babc9cd7d3f6388f2844b2bd7ed3)))))
(br 86
(br 170 (k 6 10 0x6dc3cdf48c5b9be87c0c5e9236ca8eff1a6819b6c18a23356736e7e828ff45d664fcab3fd5740e470b) (br 164 (k 7 15 0x1f46491a828a5414fa5e505144891b47b1a92942f5f8520687935414fa36ccd4146a2df5f7728e6cda494aa236e169990bd2a8b3f0bb3e87d608da3dad24cd0b5167e471265d9b2206d951c9d1eed21bf65615459fa846fa060db30495579a717859feb3) (br 188 (br 182 (k 5 12 0x4855d27244a82948699652b9521e8ba3643d1746d77a0a228ea42d0d9491ad2a0a8ea8d1505) (k 6 15 0x11b212c12baa2cfd2328232992469a642511234d346d4a21329445515055d5167e9198282964848554d5125167e918db46d4a82a84b2a228e9474a66a829f4579a68196e6f9feb3)) (br 89 (k 5 9 0x11727d27276df16e6fc0c1b64aa0a66abcd38bc2c4d652505092be16ff) (br 80 (k 7 13 0xad94a9fa47456949fd945199a3fcdf48ecf35414505394feca4454a91a0b6d11150569b2b8ad291da2a0a9ae44a29129aa0a36c9f40cbd5286cd15a5596d251535416479d135448cd52a0a217172170937ece1bf235a44454a9a8aa82a275f85) (k 8 15 0x1927b1b2a530523414858ff609beb49459fa476120a9a92942d47bb9414b451194c9414d3ad83fedb65695459f9354164659177b2a8a828a5304d332523414b22949551505448d425b5b684c12173f1829fd86ca15d94a972a9aa0a7d15348cd342e2e45ed62c3295151d486ba3fe1221290a06a54fdbe16937ece514b443a42c9234552da654d4b0c14fa0a264965050a24aa0aa2a246b8510b8b90b84a666f86da9535414fbaf))))))
(br 164
(br 80 (k 7 15 0x13359454d03829aab29b70b51c6aca46ca8e36e1640e5242cbbd7e1443d1d46d036ca8e8590b368f7692661b6af4b61669a0649dfe6fa374d1fe6fa0693a128e85192669afcdb85a373f0a329c3d5793e28a558fe29c158e6da4e5b9a64a4bb6f929415fe81a36b3) (br 62 (k 5 9 0x1830b2755151cd94a443db645dbe93929365477fa361832149d1b43e061aaaaafcdb4161689) (br 89 (k 4 7 0x1174a4df49d033fc514954cc8493ac7829b70b) (br 170 (k 4 7 0x999473650bb4a253f1477fa06c1) (k 7 15 0x639bd5d45d0937c42d1b3fcdf5f9356d99a90a0a52ccd485051a890d94d551505b6de46fa1236cbf52ccd48505bce140eaa8a830b46cff37d7e4191a87a0a20b0b0d352a7e60b652947a54c29b22fc8d60ad24250546c94a068f28a3aa6a4ab04a5a066d99a90da5139d)))))
(br 80
(br 182
(k 7 14 0x40c6393f0b16282bfd1b2363fcdf5f983589114550966965654755152315b2ae5296a36a9a95b647696325094560bc1236ca8da45d055994a91a2a2fc84b34d2b6d4bb4895415694543e4147f9beb31b482c8c54c554688aa79d282574d99ca5a8284a97b0b8e90b51d0588a2b55)
(br 188
(br 170 (k 5 10 0x8ba3a88b6cdf48d031b2ff0a9c187d425b2ae98722eaf424add060b0b29b47) (br 62 (k 5 9 0x22284aa2a0a3a6d0d9a6aba4a62a8ea548e8ea9cb4ab2a2aa91b6d6a0b35) (k 7 15 0x5e99a6ca37151548535599574589b73541442d1b43d0336cde45ca61b6ae9525ea25151ec6dacca553915295be416138517e6da96594d5455526b54b2a4db188bf3346cb6cda5156540cd55e8db9a8a74260a650ff8b863c2cb743d1b16f033fcde1663dc2d030f6ff43d4e28b0b34d0f8490f42511455be95)))
(br 194
(br 176 (br 132 (k 3 5 0x85a74a2d4529252d9) (br 111 (k 4 7 0x94c5d2748d034448ba1f15) (k 6 15 0x42d1b43c48d2754cd35fa1e8d90f8191151d0548d0b7f9031b8ff42ca74f14f859b67fdac31cff49e16879475754f2be06a70d330669dbd0f85a4648db643dff17))) (k 5 6 0x1355151522e8ace485a2b1116644ade57d35a89b309))
(br 200
(br 170 (k 4 9 0x96aa4c93656910b589b299c2551444aeaa315) (k 7 15 0x575352a42bc9f45e168d96e819be7fa544a502aea6a5488aa6b29365094aebcae929409529a9514548aca4b1252d94ad9c4a66a409526a8d2a2b2942436b652a4d1b24d6824d4812ca8aaa4fa849948e91d4a55d4d74232509288d9368df20a9ad6d125f56544541475354a6ee4251143c9aa537752909544b13652991ad23662b9d))
(br 206
(br 176 (br 138 (k 4 8 0xb399ac1a0b0b2670337d1b) (k 7 15 0x12a32b4ab2a6a6aa0a355354151242cd346d03219654b5054d4a35b109a292a9a9b45dd2d859be7fa0a415654b53587a4e84a228d9294e551355454452db4a9415e4fc5cc7859a65b9be42d297fa068dacc2dcdf8196f37db629cbf85929415ff23)) (k 5 9 0x7fa068591144d6c44ddc8596e6f9fe81accaba066d9be7fa2f23272a8abb15))
(br 212 (k 7 12 0x1154153547494d05092166f8834ce066d91536905294d54091520729325059a8651d5154d5527d1be416828486d594a92046da0b35354fa4d115c1a0aa591526adb3354b41509d797d4e5a54153529a93c551db3a548594e6fa2e415092132d1412f6171d20b114485798e8bc2ccfa0aff598c194d4760b0b13f859be81a2f333d882c2cdf40e2b55) (br 224 (k 7 12 0x1393649aa3a82d05092166fa066d965695952951536905294d5409299a93f2cc75455527d1354168241612455653546aa053522a3aaa4fa4d05ec2d3a42d05b29621453f2cdb242cdf40d1799911a39694462b55) (br 170 (k 7 14 0xbb40cd951c84a2ea8a230b20685a7f33454415035d9b2a3903999992f5058585497b395455d8aebc859b2a3a668a90b5347facd3f28f231bf15d7d848ea128894f574df426d25a6ee42d4791888a269a445239f9a160d6f5955127e84cccf62a4bd5762bbb16567ccd5453345451b6547c1983589b6534879ff394251182a9797) (br 50 (k 5 7 0x6fa6647505a0d9c8b8de6febc369529a9f4a2a3abea0b09) (br 38 (k 6 10 0x22a6d20464b3282cd43aaa4654d55150591a7e40cdf8a8df334f69526a6a8b745d1b36cdf3fd2a36cdf3fc6d9be355057f9f5d9b9935354919be8ba367fa56feb3) (k 7 15 0x295151be819b75d1aa814d48aaa44a68299a2e6fa12253152126fa741f6521c8b2cca72b1084abc8f2ad4ad9e98b15348bc8ca2cfc6fc56e6454a5bf83c92239a946f9ed4e2dc8a8f691c5c5496e7f9f53322adf4275e950ff82a2a3550237eba9a95245d0b3fc4ce066f9ffaf4a8db37cff22e6d9be42dfe7d766e637d0953c859b65b9be7f9f48ba9efeb3)))))))))))
(k 6 12 0x4cc2ad05638a9a247b15f235fa2f0b2ced337c42cb15453344a7e445174ed778a8db60c3c6cabe85a6703089305b285a8eff)))))))
(br 158
(br 149
(br 127
(br 145
(br 130 (k 6 11 0xc72a4a32ecb382eec2b4d9d5faea2c31e722c3875769681a9c5794625b3963867ef2a1d7d67555615a6971717645a5a4e6c725) (k 7 15 0x254b3ac6ae95f53a82c72bc2bd4f3f18edf1562dc77234a1459550951d72a6aaab6763c6aa6b872be82166aab1dbe17937f6e5714256abd4f0319759af21668729c17d66aa8bb5094ec714e5485f29d8ea3046acd4e29c2f50abede23cb72b6bf29c5390247aaabb0a72ff3abca86aab1e9611ec892a94ac487095c49126c93ab4aa2a0a528d1b2792524690e83325bf17))
(br 159
(k 6 11 0x42484a55551116f967444abb591693a42595555161292cb488a4e90a164452742cea1d6aa5568a8da4ac9)
(br 89
(k 8 14 0x15142d031231b172a4a1222ebb29c53e6cb64248e525775a6be284a95253942485ae4de2051b3c8a4a7254a12bb24cc2a0684a42b142d072d22231cdf40d0ba0abeaaaac8b8952e58e225525555b15384a9245c6d112dec1ab7174e88ba748b498af23c929175cb1c5ca1d2722e88d7c93a23735d83f9476f2e6af957271174452754a12bb27d0353c14213270de84a1d761223894245a4ea51f54e2bcbb28e16c9)
(br 166
(k 4 7 0xa1dde3685d049099282a9ca0992df)
(br 173
(br 170 (k 4 7 0x63dccc9b069326aa0d8d532be6d97d03) (k 8 15 0x2b4512c6a98c6bf17e6fa0cab2a641b24b4abe648af2defe24d03538890cd531164aa4d7e5054b324bf28a8428463b99264155fa9a065f24e5b858d43412fcc9ce9b46f8bb37d422852652d11416c637ea6819ec6f98e4995fa9a0617657dcd8324f632375315e635f8c93bf4c2ec51828632957e46d928188b2ecdf54d031161d58e6d902a50bf52f4c3d945420f69354d032f850a07412fcc9414da471be1cc82c9c43b1aa616f7358c4ea950649a068f141b195fa9a0767))
(br 187 (k 7 15 0x13516f52d4649a87174a4aec6c64c2c52ca0c6d1150863e0d6f51cb7a8ed92742bea651aeca7828b92eca96485dc24c3c5d115f8a723492c155661cc3cb4c985a9449a868ba1611142ec67d2848f176b7a175314eb7a174324d4a7b) (br 180 (br 61 (k 4 8 0xc9126afa870b40d0533a6aaab2128717) (br 54 (k 6 12 0x1030c9bca8646d0b4254365143b2ed44b6cab8e1455212529d459d438ba0684a174517e22557351173e91e45e8705) (br 47 (k 6 10 0x12681a862ae12b69059d9f48d92681a16a1ae48da0685902a10bf3262e948bb82a0618edb20d498d851b1d432830385a4289) (br 40 (k 6 10 0xa1c6d6340cdf2ba14c649a62e5761285a439311b40d21a3b0640d763f8bf506162709f1fcbf1dcfa425174788e43) (k 8 15 0x1430815273ab885dc14c929a06559f4c9a86b91032ae6a8592d40a92a10af57549a08a15e56714649a3d55151c9a8b438b93520b5d5248184965554c95061655642890a2afcc9448e23251e5691749d4137d034251b5088e190ab20a649059119290de5493e8e24d549205425252940d052bb1b105aea6aa4903092ab21448d42fcab3e873156a340c90d54518e681a3c46eba40a6b434491737d7245d2940d0b5089c13e4794f0532454afcab3e96750d7222e81a3685d0c2875f5f992559b62079da49f46497e55a3d1243))))) (k 6 13 0x5798e51976a5afcb78a948696c90bf2ad03213c13e903478a8a8b1740d1b425115248150909a1cb453853254ab84ae254e7254d7912653a869305))))))))
(br 129 (k 6 11 0x10bb1b1d67141cf94e5794b22b6f31c9aca5be24685a5adfa2d1c6fd5c94923a2cfcb728231d4934f4185a4327) (br 111 (br 145 (k 6 11 0x28b4757c94aa6b7a8e55494953a2ecc50e7d0e5bd534a4a3aa74528eb7e4d9f5789d4a4d917e3cac5862bca1a1c58b0eda5bd455867717) (k 7 15 0x34cada8eb4cb541163a9a525556dadad2a6d7c969a6af98e94cfca28eaaa92a0a64ae1469a5b451a73b5289697e99a94f6284c3d04c3d9d695cd5f52cb6a8a516cebf0a152b2464d56b60de889b63c9072d57d4b2de94a665db4d6634c64a77558ac5c2cec22d24b6b6a6d86162ae1290a2a5ad474ed394568b27)) (br 105 (k 6 12 0x1492e55f18e514c74a55f4f8abae61aaa765f3ea9abeb30afacc5f2251553a855f170c21aa7d284af5562ebf02593ec753a673f) (br 141 (k 4 5 0x2bcbf0af5fc5ca3a2e96b1d3f) (br 145 (k 5 8 0x218afc99472d847966af51dbcbf17f4b0af36c58d4e88a5ac79f9770b) (k 8 15 0x47af95f198b65170e5582b763053252d5fd5f612e5a720ad520a1435f2be3316e4e55a82c72c2a9a8a254b936c4b4aa943090ddb529d26c73554593afcaf90623d5e18e9f63c4554259abcafa3e0a22aaf57c9faa98f2cb6956e8228a4e972a9a52af15e8f1769f64849b1c5cd8e6aa8a61c9d335f896b1c57d8e8f166a1aaa50a8296850dbc8f31d29af896d14c74a4deaf15e938835158e94afdb71716153a8a1fd4523cb9354b3ca57e2bf4327293cb58f3f)))))))
(br 133
(br 145 (k 5 7 0xdfc3aeeb3a8edb15da3976564bb57ece2ceaeaedfec7) (br 160 (k 6 10 0xc71b6598c69931b4a62e63d6c9483ed1c67638c793a9ec122e8da4e58eb6cf2f258eb25c4752859315) (k 8 15 0x99ae2a3d9c8f19f7924299d0c79129a1af39110290917484b3328ea4a4ff3e9432049f45d212cd5a2cd72c914aad966a11924f96663aac7f9153062e2bea7c5d664e58ed31b6908c7ad95b324b8b044f992b9149a3ac68931a306e361b387fab6c2d9f8218e6d8df8b8a8e1cab5170aa518f5b22e63b07161031727cdb1214697e33c8a2b7673aaa55a2045258e6da948bd6d420de4f94e47c5c49d4554cb9afabc46e4e55b3cc727693bfd6654521a1cb4ad8b09775728c66f06b6aaec6a8e5dc6c60b4e2e45e4e27ca92adbe1279caee2127d2e4a15da955b1612e68ec12cd8f05)))
(br 111
(br 153 (k 0 0 0x0) (br 145 (br 139 (br 173 (k 3 5 0x15b8d5c54728f4b) (k 6 15 0x5052954c162b92ba59953292a6ff31cbe4e58d5c47512c83244c947858ae35f54cef8b0b336cc72f8cf3beecaf971b09454b6b294aa3a30a9aef611b35f505295671797172639ff73)) (k 2 3 0xc74fd35)) (br 147 (k 4 8 0x22f3b1394252d7f972a2d0d4b) (br 159 (k 4 7 0xb94a5a69695331d29a5c5d15) (k 6 15 0x1b220aa0d0cdb2ee4aa8a514bb365299ca8f4b4ed4a4e571598d92452928ebb32571ad94b276a59672d2870567c5cad99e64c24505a66da7645c9f36d9315)))))
(br 127 (br 138 (k 5 7 0x2ecbcab3414e436d2122682c90bb325398b9393267e4e58f23) (br 132 (k 4 8 0x2c6648c9ad99f3b277430bb33e0a64c6d3f) (br 130 (k 6 10 0x48da7172bc5cb1d352a4192a52b693ace3656cb39d8adc5c8baccac952c75ce46bb0c914954ab63650e4e49d23518c59671b5db3c91a86a7) (br 144 (k 4 10 0x9da8ed0aa72d4fccf56cad94e67d055f) (k 7 15 0x4fc9356cbb05dd76b322549614cf8da76a1a7f2d089525298da760ad54a92c92fcab6789aaa71b36d3badd044fea6a1d7c59cbb9aa7e11a5f942bb6381a571b3ab6bb0af28d9e5395b53d7669b245798e5399eb393fa1ce62f23))))) (k 7 15 0x5052da1941a7b3c51a7657864a734ba28c95065214f67a528ab24835c4a7d1e364e46763c5c296c98ba5b3f171a2a8663a724b4b11436797ea7d0450e83158dc9d3315d50c64d3d9e31e7e4fc64a3ca318bb0a9eaf4a45068e2a6e233cd9455931b141a3b1e2f23)))))
(br 146
(br 127
(br 138
(k 8 15 0x2e51753d434e45153f50d29a393fb19762871742cb8abb3baab4c9086d97ab8d653927321aab2422676486168da865c54342c41b6c59d5b53e168bc857e14b215c41b5629511220d614ab34c16984d97ea92244d97f3922f29508db564bf2766d966a9c8475214528ea429822cc8529642892859341272a1a364eca0b258d2af552aeb0ce62e53c64aaaacced452f6e25c4c94e4a918955e72c72f54f5149caab43a993b5c5535556154543ae8b8aaa914e4c99fc8c576b6a78b1163673367e9c93f67d8931e8222f591b445eb2950c98bce44aa8f41173bc992a928e9caf431cc9516b35d4fe861533f50ec650d2751c2e4a9506869cb1e160acaa294d9d55a3d142cf6328e8f414e4a0a8b274fdb70f)
(br 133
(br 145 (k 6 11 0x4e4eebd17a8729c9c8acd0d294e61e5db1c638c7a0d9ca2a824e54166b7614350722afb76c75f865d9a50d5f5fb1f3e0fa59a9f8765d435df060b341d06cf2b) (br 103 (k 5 8 0xdb485391276d91b90b246da0cab11b549b6bf16356d7393a870f) (br 89 (k 6 15 0x95d25392433b50c9c9449099431d424718eaba36a19bc9c9827920c20e4e3b94ec92ac2ce53e4d4260992419574115b3bb4ea7b0e4398ed3) (br 96 (k 6 11 0x1492e54314954545968a3a1afc2b65aab2be39a8629d2722546c929ea392b49884b26acb1ca92932b336870f11aa996750d531b65794f2b156c7c9d045e93e43d8ed3) (k 7 15 0x256a4a8253cf6a1c3c2244b6395ebf0af6d9225497ac917a3d98ed314551d3950e1e2aca1a09a66d094a346587b222930f508a3a530f558a34859219254d1d614e549147526a2bae75432c26d962a8d1490aae5a31da631c2e54250efb0f2a24855e8dd04c918ed3ada9458d83879921476395e5dafc36cb196a84ab152c9236abaa2a7a8e9cc3d4b77)))))
(br 148 (k 8 13 0x16b5dd6536c7b0a3d6ccf8dafd3b1766498e31e8e192892c4bb5ae2ed32864e6561626d946a134cc92fe3741145506c6505766495d0bfa1acf392829caec9ca7ea0b2433567b7cae2f230c497e559ec5fddc3c92a56ac44ff2a51a86466492350cc769c24b190649a9eab8c1a8c939f99e5746fd44ba8c9b399b3f2af3922f45506463049f97b2331d7b0939fdcd6b58da631d5153cb2d253f5042f250c5cc7a2a8323ad883179308c13ba4ca333db60fa478a750b34ceaf26be7f9128aa7a729fe0cdb15b3068a9c923a08c99fd9e570f) (br 103 (k 7 14 0x22c87b0459956af54ca98bf326c68788b9b7791b696a8b9db99052ad6633b2d32447c145da0ab3a78b9d053516c51a0ac943f171b1b651d2725aa0aa2db2cd358da7e2e70511c830c98d946bf8b8b3d94579825188a6f993172cb354fe1f431478b99290a1245d0655cec4e437e86a2a9f512738d2a3830dfa1a8b79282a1a775b8b89da869cc5d524157d5554154e6a45d093256743e7f23) (br 93 (k 8 15 0x31d17a2a6aa0c6ca0d3d0f141485093256643d832b1592e54f9a93595a5a09c691fd094167246e832323616395d2557544526a6b1ce60a18f1b292abc5e824e541879174255d16763aa7392732b53c5df2a46ea73522e87d064669855d1637cc729e1249ec660c1482a132320aa0b24d39dd6c2ccc195aae283394d6b6139ada9f2b4d52da99a617393982b1aaf0534d179dd9495a7690844cb57d57d878da8a87850992afc6d0f34eb646d0fbb90519228c9327d7f1b16382aaa64cec27e2eb1ab69db4c49c3d8347) (k 8 15 0x82ac75b5dc63ab690a76b1b053f089ad9830f05ccd49aa875d27248d4c53e1eaa9679cc5c9caf4bca722bcdf5c95584cae4627248c8cdb46c55d6791ac66dc3eee2829cc8cdb50d1b246969568dcad662125ca372334c63ebb0f9f90f41559255824e4a94850f23655a1e95cfc87ddc414cd43d120fa2cd05615488dafcd32ad0facb068e20aa0a252121e82aa487ae487a2f594e448e56b1a1eaa943829552350525752416724155584ab25cd46b6b1))))))
(br 133
(br 103
(k 8 15 0xc923d7e4ac9c5cd055764eab99291956b320aa091b4149cd548dd069e96c84b19454a6661469721d778d9334b496a0496d151b93b6c828aaa8296d4cab25ab99092a919451cc8f283292c5b6df08498233d9d275de66afab6ab957a1a3602548f67a2cccabca51b6dc3c2ce826d946b9866d7361e365cd0d270db56636a9d060a2cd554ec56aab5b1275ceab972829dd9e5a23cb9186a9a4ea7ae696c6d7e28c9ca82a2d5c4a9625f99756d8755e362fcb1415734349e1f17)
(br 111
(br 145 (k 7 11 0x18c7730e3368eabd4c258adae753a3aae51d4387b1c9988fa298e949475dd4356d732534f55ea628aa99468f0ead0aa2812728ea1eabb1ee2db187a7ade8798e28a63a52b0b6d4f0a21baab39142aaa9ea1b36ae0cda8e7e8f2b) (br 138 (k 5 9 0x11e63a525cafca0aaca097a4a5b6c9242a09418bb4c4e5432e5298ba564a5b62575119d8f0f) (br 187 (k 7 11 0x11753d53149b3882d24eea99674ed438b8329434523d536d91d43d8e9714f4a533878db2f5922f4c72771796a0a8915a5d89cb1c56b6ca2d249cc5e5a558a936d9228e5da056f2a48ba3cab17651b1e0a36c59e8ec745e1ea5) (br 75 (k 5 10 0x64a1ed929d29242a99b66395336c2a72d3a8aac7a384a4c7a8d05052deabcb62e67d4787a9f5b) (br 68 (k 6 15 0x13b18e9de1c2861e9699269d1456992ab14387a0a69a5415c872ac55b1cdb15763518a3c187736ee653d4758d2636d171dd0645cdb21ec7a192d505053254f28296d1ea62f5a75b) (br 54 (k 5 6 0x299565248796b6434d72b12a6499a63647518e5cac54b5b) (br 82 (k 8 15 0x28b791564a8ab828ab87b642990521cc96ca8abb28a69a9c3991e4aa8ab115687ca46385e49d5328cea28cae3088f164ad1f4a1498a12e56250d4e69d6c43cc9415b230e7d50d452857631d4553962949675e5432e46d902ad0f2649a67d12a4097aa1adef443db25253b50d455d94e34d0f58a522aea7d4437e7c81adebc414c96c9765389558a5243c5eb252d414d3ade84425596cacabcaa24ed4558a5217a53b24914ac57517a1c3cd3ada6793) (k 4 6 0x11722f5353ca9a2e9310e8ba0cd3))))))))
(br 135
(br 109 (br 99 (k 6 10 0x1f4a1182892c4938e64da4c4ad47c36ccbb8f6127474ad2760d8c28e8d39ac68ddcc28eb6b1a8ea0acf23) (k 7 15 0x971bc931367f1828aa7c7733435912af182246add54a1578c14fa044b94a8a9cca0aa296a8e53e7222ea925c518e661abc44b068ae18a1224a0a8e7dda9454af4e1465286b1d52a45424c31bf3245cc353c5c68ed3aeeb3c8f161dd4528c89bea3cabaa24ba2e5169e4ae9255e724566729147c2b2651d7361d5759e4615f4755d4f2cebc94257cceef1b)) (br 139 (br 187 (k 5 7 0x1272932b555575448d98695b06b9d3cb9b2ea7a5655e2b39) (k 7 15 0x524c0d0c4e52b49d294a9596d5614e5512b29cac529a298b59ca611f454b549292c099b4360e14aca92a19592c5b5a2a5262d734acbad0d839314993863a246f2c54f49caf14993961a3a8393519062aeaf62d4fc183268b59504aed4686526e75b0a334c64d14b95ce9e938b3ca5715865632759515515068e19b4f2b34755e725745ad672feb34515e60ae463acb515068715)) (k 8 15 0x146a7aa293c2491a66abaa3293073915191a4e4e57556551a39094e446a2abed668634c5ce8ab0d1d411475868294c8c51d65a89455f6b2a091539959b1d0ca0ae727b392356d1528622aa9a0d9ee259ef6c720a19aa1645833068f08394ac2b8d9e8a17791b068ace6aa322c1d16a259d554e69e173150b3ca5714e62b45554a2b0551998b2d4484dc463ce68611f2357c9f31d93304a749e832b1092bd52639755650515e63a57775295959c5cafcd9414a10a1c165a25cbf8d95ea92ea6989751af52bad853a8c41a66a1afc8da8650d7ec72872b0a3235274aaf58349)))
(br 139 (br 105 (k 6 10 0x5bd6b57da354d2b59c63b0e4a55f4aa8a4ed294e52d515678514e13b8d98e592cd3ea797ec12765069e9593b53eab15) (k 8 15 0x2bc9ca8f153066dacf5b0ab97ebea78a32ae93b0edb4855e57c909b697478a31ad3e49d4e2bc6b36ee6c9059a2ac3af6af55cbb64d542bd2a57d8f53ca6282a7c9d1b27695b1d66585670b3b0ced5d565512574109547966a8e84576365cd0d822cc9753cb0ced4923743bb893a5cc7adc14378a9364a355cc733e6f4b94e3055b28456ec23b8a344936b9a5ca7478b8a8a95acd850892e59236d2e50d6c5c95a2c94ac157851accc996647b42c14fcb419351aa72b5ccaab3eafd0d8e1464192661ae6a7a3c5d95eb9256b9b1e4e50ca5121a1b0450e2aaf8972bd8731eb741282a1dcc56e86a4a83052b6b9cb636bf)) (br 167 (k 3 4 0x2fd052831520b85) (br 95 (k 7 10 0x5dca0d8ca0ac3232c6d3136474a757aee61577506c743123b18be57aef730a960aee8a85473ebbac282dbe472b1635dc50962872bc479429b5acea4e63b5b15f59d055054a2beaad1ca4cb496aab3925b45ad882a836725ab3a82999f44b541517461ba3d822b3475149098e6dd062b27) (br 87 (k 6 11 0x2ba95c8cd32ad05284919a682982a704529d5b6d91590a56b98508b64bb6e5a2a6aca433b0c2ae7535656652ce54782973454c34ae8327) (br 99 (br 79 (k 4 9 0x414d34b42a651d1e0a4b95669e1515) (k 6 15 0x82a836f2ac25e0a4e64659da624767095b168d16e463c92e509a68f1425597c58d23b9977959bedf471a64791bad825a76d364d7350d8259d5d4ae46b19392ed2b284aca72a3c15412ae4f5f)) (k 3 6 0x28b5f5050527cab)))))))))
(br 111
(br 145 (k 8 14 0x2acb9109a2a72a1b1c4cd1a3b99e156b14cccfb8b6c5446dca533a7a873529e57d4f6394f2b151585b25d99e2fd2b2b2a2d4454d6c36e72226b264c5443aec58986cf478a3ab62fd4b958a3878a356ac452ec2a8ab2d915152eb695aec15e8d58b3d723174756d3b0bf589429c973152dea3a1e95b6425a76bb638c30b3b0945a8ab2d913b2beb6cba56bb4093f5054b54d595845dea2ababea2ab34314b6494ba398b12e1f5b08712caf30cd22994bad8af544d3a2cae5317) (br 147 (k 6 9 0x33d434ad5b454566b656d3fa389d8b3a1d6d6514b475d8db1b6c943ca9c159e192508c7a0d0d3b4ac95c3e2b17) (br 149 (k 6 13 0x3075b30c6c93bad95ba395b949456055b4ec7b5dc5c5da5269acc2e5795f53936cc9aa8a1c5e1f15485094753f) (br 153 (k 4 4 0x2f4c9c744b97350d9f35) (br 157 (k 5 9 0xad51967a9972d914264947a5aeca3ab652cb964b3c514b964b0b1522ad3) (br 159 (k 4 7 0x34f169499f4b2964a5a743316a1a975b) (k 7 15 0xd928eafa946d8b95ce6acf0d916360e8347415b667858b6e9f5b34c173355159e8ad0c364b1828ad648d94557e56ccf454ca1b3055550216267d550f5c8bf43d8e2c4cf57cd9a29772cd5b506524a4b32a7152a77369894e0ca330cb328282d0d736d8bb5dcbb90ed9177a2ca4a3943589b221c335d8da3d9875b1771875b6c86997cbf49a5c475b2948ad5dacc26d9254e0a28f4596b3e9717)))))))
(br 105 (k 7 11 0x252a72dd473044991e5596ebd1432f251ec7674fc49a5335918ab364938db1c1b457504af918abaf9055bcac4cd479f861252cd2ed828aa7c2de46285553269e2f264a3723b3af6b5ae62826cc8cc14565622a6cb1d4515eb93268717) (br 135 (br 109 (br 103 (k 6 12 0x48c5057d326ce2a45b15256b2497304a33e891d8cd72912a2a45b25c4ba8cfa15eadc8d2735aac19432903552382fc8d6335d1419557bc8d648d6328f171b) (br 138 (k 7 15 0x5854531d5106b59d8f4a99218477328fb291629caa23edc4b3daca5d94a5a6693d6427e652255b6768a1f55663832ab68f1f56732653471795dd575ad67a2a9693a7e59e725c5514e657172a2ac85868aa8c5d3fad8bcc8cc9b3af62e2b3d1cb8acf23b1ad6346bda3c7d28ab0d9e9741) (k 8 14 0x25cc146d35414ab2fc30497bcb3a58ca55086b1f48f246999065b92c609dc5791e304fa50a8d132923648d73bc979b8854d04bdc491748eb229672644a53043052a2c97b411413e9e4a19496314b29b281f553415c4a0e25594e4ac83e91251aa4bda08f228d4329ad88f0a3c8ef22d95db1b1c42a72af306a259d4749cb799ac459c59246a194894a6c2f14f1655a3658c531ccc325255a366391b2ad7f2316f332589f2cf291cc810e641a3cb1a4649b1c47aac247414e52a4a4fb953081cec64192699a948925c9498e8d957231334bb04ee58d3330e4ed9))) (k 8 15 0xa5ca51b50d410b9515165058284905474a3ab2b95168655d872dc24e0a619465fd1e362ceb946ca712a5fca547998b1a3b67123b3d2d551292e4aba594658e2d5b0bf94a3b3338e3b97f1b50e7ea9105186bf2c57259cc99487d558a93057d1a5328b1de6fab38a364ca459d522b5024aaae9614eabb0d1d506462dd571865e48b1dc9f1ad2e28d938b8d87d2a4952b31b16729ec69cdbcb1ab264ae68735030551a5ab62f24645325721834b55d3f12a58ad78b08a64d9d5b94861e2d67a288124d9348cbcdcc6b27e2c646414b161e2e3652551564aca822c45e22c6d7d236c92041788a64d168717)) (br 145 (k 7 13 0x147316a1a9e11a64a0b8b2bb43a3b3c1122c8fa50ac4d94568e8eb1cadabe67a9e454b133d1e23e7e364cf408c328aa7cfc3bb125899eaf9493929e67ca53f2526cd869627ec3a3c9fca4af518bcb4a43cac6720cacdc4acd5462d2b538cb396386c8bf5899f4714167b245659e8adc63717) (br 147 (k 6 11 0x51ca0c546c99eb2a04c9a868ab1c60a7e12a7f24d9727f476c859b248d25c59682acb0a5fd0c25ca33ea8659d3d9e287418ac6d33) (k 7 15 0x24ca325c82a5a5fd0c9d897324bfa3a534f12e43a86a78a1b254fa5a8e51d7e5bcfc5dc8925d3fa3a528ab1ca298e52a8628c772b6a1a9696d151b23ac76c8479269712f454fca32bca8aca52e8e5fa5b1b6788d95abf11aa15888346d714e4c98a91d2b53915a9cabebf23633ca3a598630c77afb26531728e9fccc8a863b64a74a5158b861a8699afe7f2b))))))))
(br 92
(br 127 (k 8 15 0x4d4bf2730f40c8ba1f2d46d2112731ebaa79be8b8919665c4c196a6b1726b0f46d11486a2bb17e64917829425453f27f2158d1c4e5494b61e55a0682a4e1bf390a5a85439ac5c2f33956e2f054b6464b6364b4a308f458a52252d3ea2f05182bf2ae22d91421ec8d27cb15285599385228aa2fd2132855a956d684af5e72a30b0f52ca5e552a14dbcc3cab2babf5266a22ebf326cb2928e155b3a4258cb4c948dbf0b) (br 129 (k 6 13 0x29f5742c7727c58a1652cb150caaaf258c868e52eae2c4ee23b4730d0b1decedf0b159dbeaf26630d3382962b7099a74d95b95f2709fa392343dbe9386f9768727e9ec7) (br 111 (k 7 13 0x121524438ae939272a68e63afc21d7ea115a96aaca387e3b9022bb4cc1ace5fb242cea5b4cbf2932d528a53d92d5554b224c9ad899b4c9559911173b397ed32e65fb262b1715751cc7909475fb062fc2555e61b3eb110e61d2c51d628ad5458986c8a976d08d34d633b8bc8c2ab618aa5abca521ec8bc8cc32ad7e42c7b27c30d63172fc58a6667c1893c2c4d62a52a4eadc5cab30ece30c5162eabc8e970f) (br 141 (k 0 0 0x0) (k 7 15 0x2c722c72ac50adc8f017a4d338b96ebf157672ae43a8e43e4e11ea1aaabf21e43d7e64e0c50d552cca1a2a2a2cc7b2967296896a255b25ab3a4c14a2aa296a3a94d9e2e24e9fafc8b9053bc3c454c18ba1e93abe6622f0f117518fe15d1754afd870b)))))
(br 86
(br 170
(k 7 11 0x5f8adabca72fe2f0b34c58a6630690cfcaba8f2385b7c998d35f53a3650b4cc84df556217235a53f305514ce8b0f24287866a43232cdbf0312345a42819665e89ac3d0332311207236c8559933f48cb3858ad91aa097658c850b4fe8eff)
(br 164
(k 8 15 0xdf42c7fa96c95048d28a8da7e60c3ca9a36d32362b6bb7fc141be85afd41242c934c85a529cc3eca3053f17e6daf2a54b46095464b224fcca96a170a4cc6999abb4a66a2b70f42d4714aff829f487887a0b0b25ad94a70a49d0fc98ff34d0351d27bb887b66d23fd0f49e7f4322e5b9a68da068790b7f8b7369be3353324cbb3654a2bc871feb71b2a5bb84494ad954547276d251d3342e7ea108299b1746d5e6996e81a7e7f9beb3)
(br 188
(k 7 15 0x91c2c2570a52ca42a4bd94d9414a4aca70b5d5449490b4a54fb2d0487a47452baa892a4cd0ba2c24b2c451d22e7fa466f9a6818c14a52387cd48184451264bfcd336e8e514ab85c149c8a0ad23fca295ca91722e87ca51147521b290f48c34e2e85a36246592861f29544142bf59c9587a9709a2a0b6d)
(br 194
(br 176 (k 7 15 0x1452c6a99a6a52128eb0481aa67fc8d052a2a38bb42cb129d4a9190b37d099f91c34db2859625da46475829f88bb045da953f2388c6091d4b50a2fcb136d4a4a5479a947829f425b454451d85aca25adf4fea2a38df94d0c22e3eca5095152d4750ab2887c8c899a88726b2328b3f328db24ccd2ecd91b6b152a0aa10bb52e2e5ba069f9234152d7f846a5269c5d03475beb3) (k 7 15 0x12907b4294bc13825128ac94141a687ca509364ca968d964a0a71252b2a8a4a8a282a2457d2332a5a4a451699291954564a0a5923a90aa29c91d96921648c9b2860d946ca94ca829f40542d4750a446ca17658ca5394454a82a849f9beb3))
(br 200
(k 7 15 0x27f0f45e52b8aa28e94b476222ce43656942cf2a9513f5a5432cca19490346d0f25367a08859b2ff34cdf2870f84d147fc14a0a5223687b645f90aa94a46cb125291294c451db2929575114752a1526c94a42cb74a312a91fe919528db656921e7fc251da285a61f29252c99a8a0c2e0b61)
(br 206
(k 8 14 0x608c12c929153416c52d425424a6863fc81b7d67452720ff43cd916682b49935d94e549490f45ca52249ca86b659983652466094a44945694b259a5505216a38ff43d2760894a9505b490b4154791894e5460d94949933526b053e92d3250534c9aa5a879a682b0482a8b2320b5b2c8a3bfd2743cdf2fa8ea8a9aa0b235a68642cdb11da29114e6ca36ccdd2a6a82d6c6c8d9a29539aa0b2328ad2da54220a8da46af34d032dc94bfc52cdb2562e81b7d6761)
(br 218 (br 89 (k 4 12 0x4e6170557a4669c5d032dd3f25285bfcdf) (k 7 15 0x13f27f65254c148c6ca950514aa2aca82d0cb294a828d4a099296acaa2a0a891418782aaf8b62881b4c1a0a874532a4696967254b1335216996548592829643053f48ece6690fc1a0a21f834fccd2529f9839f13568582b49514e5454b67e4d647674148e4a4879a682b049aa8a82c8c5072ab2a8a96cfd5b2cd8432577b3982304ca2254a8284e6cf3f56cb3cd45f9b6a5416c27d)) (br 89 (k 5 11 0xde41c2d5e2bda71740cb74fc2acc99488749e16ff0d94cc50a4669a96bb8ba3a90a06df) (br 161 (k 6 10 0x12917394d14b4969a2a5460a7f654149caa288a528e896c2d514cd1da28c1252a5cfeca43d239aa0b61) (br 215 (k 6 11 0x42c879a682b04d2a8b3f48c58a162bd03206ff609459f995415359191c2e32d3351da2b4a21e89222a548e6a1ff5b21f3fb2a0aa114154529446caaea3ad29299aa0a7d) (br 62 (k 5 10 0x2529ce544a6ced2f1452ad22364e6c33f11d9fb43c111db0b82c12835bb3d94668dfb3cd505) (br 44 (k 6 12 0x894d5050da579b6a510232a6a82c8cb2b4a58509a2cfc87a4e43cff608db42d5346d0351c81aa6ff37eb649ca2c3d1b28aff9f87fe55354164767) (k 7 15 0x3fd1b43c7b9f94a60d9595254849173d94a60d1458a170523a948ff9aa0a4a5394ed5351eee54529b495127765273a55167e6551d4d50591d84b68f62a454a1455449611564617a8924cbb364b15285ea97aa4445754194a1345e293f1b2a5d2888a735b11252b43c12168da3a87cfd69b29175046da955b2cf239a92382a84b2b2a60a4652a0a2133f27f6527f9548c40a9505509656545e902a54151235)))))))))))))
(br 164
(br 74
(k 7 12 0x11730487a366fa07332368287fc14bf8b8c122450686ff8790f6f9a643d2781b642fdfe356822fe2e819a626a52a3c7d2861f2930a225aaaa8bf28682485a63239d284bede49cd15435561e166af4cc27566d31870f2fc2de53acda64eab687aaec70a563d1e0b0b)
(br 62
(br 68 (k 7 13 0x1171535cc5f9935b25b515d90520b096c8bf3254194bfc8292651a8622eabca4d96dc3c594a5193555f8c96d955326426aa0b0b24287a36d311b4a4d942dfe9f8364671ddff0531ccd87a4f031765f88a4fcaa599214248bcb54a2fd21336aadf) (br 82 (k 4 7 0x6f8c636afcd90ff42db23ac14db) (k 6 15 0x3fd1742cdb176df5a446d0bb28860bedb174a33346a288a724c9dd28aa3aaaa6acfc3649da6a7e6d22e7f9beb3)))
(br 56
(k 7 14 0x324d343d0529643db69099a8290f33521416f2350a2a94bd30505356164e90342d76335b22acd343d41356528f146909b666a0ab310e66a0a2fc17e168da1edb52ccd9f8da28cdb354cd415661d453ca49317e81aed4aa1)
(br 50
(br 80 (k 6 13 0x6f854a9d0937d8330e168d8a5535febf17a45ca737c99c2512a69173fd0b4a4f6274bd5986ca1653abc9152b6c8ea728891da088eb653384b342cd5b43cbf31d5385a36a3a06236d951dff05) (k 7 15 0x21edb484cd414325b69099a82ebc5e99a4ccd5a698221e699be60afc5299260b6ccd484a6c16f219a6497a2fcdb33521416f35b12743c9151ef3773073a59103c290361e9a40e7e608a3b5aa5afc55b6ccd4847fc1446484cd43c7fc146b430db20b0b399052aea642cdba186d9cd831b7531991743d0b219266990f416068f2426d99a2167fc5e0ab3))
(br 44
(k 8 15 0xb314a6acfd4d066acdb2ada8e28ed90bf6cc2f5e2171a366f2366a221472294b394e145e853b6cbf3350552ada20aa5c28da252ff37d6d59e746c8bf52ccd9f8d9a68d959d546d9a69099a8286491a82d6c41682068bd84a84939be4161f9321e82de481d0c7f9beb33073a484d3142bf08d6d99b0f17ec8a9690cb47fa1e85c1464a5a82909035421dc286da946d1d4a6a1521334d516705b6882bfcd336d0319b0f545333645f90e6da0a90c2eaa89)
(br 32
(k 8 15 0x24282d0cb484746a3a9935b0ff82da51e4d5839d25a828bf34cab4146fa349a94ac91768e8ce64ebd1e4b5051bec91ae1482aca6a982514d5416876d21e648c9828c9192c6a3c6488f0a5a50520a538d482a3edb7919269ada82acc428d26a99a5e8ea2a8a2368cd36d0552ad241442b646aa0b0b1b729036a9452544d94a6ba416121dc28a5a8c274699a90a3a94adb33442e2e51dff051a86da9494d1585354a6c16daa1)
(br 26
(k 7 15 0x45d0928adf29669a1e66a4282d0c87a0a534c141db440d0fa590f6d99a9095b51cb73fe0b9d296879a666a4243e0b7914b485926995642cd5334ff82acca59a6878ab6da4266a0b550df9490346c84bfc9f9674b5190f325412aa2e93a5e8eaa2cfd4d0ff3aa6a7b12d5053a46acc84a66858ea4994ea56d90f2534134d9a43c56e17172b6a3bfe0aa1)
(br 182
(k 6 10 0x36ccd4850528e829aabf12164a5a828a89b3693073a8f19a82a4242cd947d5469a7e639beb30511ec6d9fa9a2fcdb5293f594b31b6a53a9aa222a52ce0aa1)
(br 170 (k 6 10 0xdb2fccd3550518385a673f5346d90e6aa9666a0ab3216415b29986aa8cdb1aabf23acd4154240d471b690a0b0b21e8ea16d94790b40cff37d6689) (br 80 (br 194 (br 14 (br 206 (k 2 2 0xcd14b05) (br 54 (k 3 7 0x8297ed92249342c9d) (br 61 (k 2 2 0x42d29) (k 5 15 0x204910a5324aa3345a6a97a4e90a338de890e419c811aa6f449745e9a42454a6a93a51)))) (k 5 12 0x2feb6ff37d031177fa1e4598669a066fb654717e529aa82c2c6d97f29)) (k 5 8 0x752145f9b666a0aa5081529aa66a0a7b1b4529ab69)) (k 7 15 0xd951c8bc2d290515f95669a5a22e85295356491a34daa14aadc5e0a8f10b51cd9b4aee6089099a8285eafcdb4844ec14cd0ed6c87a2e6d90585ddc81a164e8c92ad4e6cda44699ab28eac147e7487a0a3250547de464a0ab3)))))))))))
(br 80
(br 182
(br 170 (k 6 11 0xb1a8a6656d154ce171734c2fb0963cfc9ca9aa0aa62ba4ac2e1242e225762adf246a68bb51a2a4fd4dcaad288c3c87a7e505bf03084a057385962829b24fe8eff) (br 161 (k 5 10 0xabc3cff51c99c5c365fe6fa1e455238ba8ea319585a528490f8aa5aa2da487a2f111ff53) (k 7 15 0x1032ae53b7ca9a2296a0aff22a0da5ec2d1b14a91bfd7e3fd1b1ff83589875dd3f3fc8728b57668d94cd15a592d25a8ea729494d5dd17a0d952365484d14a29d412e467fa1e8daa6a56d9473651582f04a389192ca39ca1288a3a6a9294b539d290f214d5295a15deca4e509a28d951e0a43d4b4162b9d)))
(br 188
(br 170 (k 7 12 0x1150919675158a66db15f20ea26ca668a89cb65454cdb70f21ea5b4c478e6a9923639115072218f3f5dd4f2ef0f28317c18a749cc72ee44ab7175c5095054782c2c49cc75051151e0a4559a51d33a5c0c5c4bd5d9052dd2726a9fc25b22f4d95ce1620aa2a8285a268eff) (br 74 (k 6 13 0x48ca094782a470b1671b34c93a168aa2284b7c6f96e93c0c1b228aa335505114a69a9f853c2d293664624e6394f0b34cdf8ac3ca39626c852a463db660aff) (br 62 (k 6 13 0x574217052cb155767284a22a8a828e9b46d9176f9fe43cff51d2781a0b35139b2a128e89d2ee6a3aa2aa9) (k 8 15 0x156afb5acf99269a8c9aa3ab1252a8a728ad2c87a96cd23652b6c48ca5456728ea6b0521260ccd52e2a5c47faa5aa21e8da15033fcd5334db9a94745ca3b6cff21e8b9fea3cd60a4e54d4a51d595111034297a669b73521e91a9715216a5a067fb549ca9a9ac170a4d11d42aca9a94b6a8cd8a93552935828d54d5050aa6d0ea2bb8359d539a9aa4d60b235a44e99a829aab314b3361e939bf1526e74a0a462830b34d232ca9a8ea6ac3d1b2c6a992691bfc36a6a5eeb57e21ea3a367faff064445d34d1540c87a591b40d4134c7fa230f6690b29a85b0d1b51c52ca459672d91418b9fe87a47356d8592728ee1440db26d10f6ca8e8acd60a65))))
(br 194
(k 8 15 0x11740d0f2966521f350ca4297b454544fe1e819058590b5a62e5f5654162b39143654b28b343d2382ce51d13a44d161624659ab735475456c9355f50b516a3090d5256165f5538a977110b1c88abb399a14693b65474a44e54d4d5096c90930d6745e530f6d92d4e461acb3544529454b2ab6a3a2a56e5248cbf52ca35dc5dbe29c30e4ea3afcaba4e2fc9527d4f0f2beaba8e9389ccfd0555d2784b1c9492d5154aad89f5990f4162b17064954652965a14adb67d839c89553622949238ab7e1613f45d35254b329652db2ed158d857a9c27d5753a9ec71455de1eb74fc9aa5288b7d27818cd22e8da0a84acad926a889675b12d40db2c4a0ab10c3a9e5aa6a9e67cd99ca230b26aa2d1c4aaca9aca5ff61)
(br 200
(br 170 (k 6 15 0x2a8a9154fad8c2d0345d335441333ad05954a95296c2456d77a0ae2b0a46a6c153524e324d38bc7418684cb54d57617110b2a0ad9b0aa315) (br 74 (k 5 9 0x22a9aa82a91644561e8b9357fca505091d362aa0aa24551794b64c6a66a8a228ea5309) (k 7 15 0x355154149a9aa8290337e2b671298aa6a82d0ca288182a6a368d54156642cd346d033fd0fbb92754d115288ed14d54153526b299191d4a6d24a5698ae743260a8aa3a454d5ae8c94452d476e2325294088dca4c99a8754d515549f42a4814a494d05b1b296588a3a6a9416c51da2a2a36e6a365354560a1766ca52a8d951d111b2e65454161265)))
(br 206
(br 170 (k 7 13 0x8121e42dfe445698b9054451243d03218b141511254a2272cd23ab122244c14bf5b139adddc56d09415fe5455b6da0659d0585957206d92ec63aaf0b6f9092ee2e45cc9a3c8c29caf8598e5b9a691a0645d116f8bb49d1142dfeb31674161667dbe37e0715) (br 138 (k 5 10 0x10f21e91c5d834152752d1b1714d61f032d287a46df) (k 8 15 0x515a521e3ad953535505109a29aa82a6a892168190346d0f4490cb2b4a6aa5a82a6a510ca9a9aa82885355054d5122a4fa5f109a2b2ad292a9a9b4b299244a5293aa688896a0b0b44482c5cb2a5296a4e88c3c4d5ff1bada9429d4f27e166396e8d9a68192d415fe1a717445036facca0a226aa5a8e8254d951b5783234cd52d47a28d942d474760a146d92ec6f9fe81ca5539ac8c28f5d94a72a8a3a24e9dd6cd96ad6f19ab3d4547a29456a852ca5395174b69)))
(br 212
(br 170 (k 7 14 0xcd1b299a2edb2b699a2a2c533277158bb7c5e9664a8f2438df45d0f5bcc76d96212334ecec72acd55f99a27ec718e53c3cada8317c185364e8bce57147459a4644c254182c2c53a82cc899d84d55be1ebea7e3354b6f90b2ed473659f3364f031055d9054b5096c8649b284cb539506161131145e8eff) (br 74 (k 6 12 0x4d505282a6afa8ea6a82c8ca6afb3f10f34d0585a36819be2730b37c4f151626cb4a82a2a6d1672592946a22a514b93a2e6f9feb3) (k 7 15 0x8799ac1a97151fe51cff819b7350d9ada16a3a2b051aa828bf52d058a905154a5454da2228ec14d540882cb5115051db89831ff6736c91ca4c94166a4d4cd455527d22a66a0a25aa8a7294a3b65454d51b73526b053e86dcd5054551dd888dd954747535355054a68224e88b33654161265)))
(br 224 (br 170 (k 6 14 0x57bfcd340d1d15b87a0a81a3ad923b6510a1d4bd514856d97e5891d514d56691d504a2c2511b38bf31d1782c2c9fae24753fb4a234705fcfe164d61e8bccc6c97a2f6725359957565476d2b8a2315) (k 7 15 0x29a85155471394a6ce66b06d5253351b285a8ea6c1466b06a5a0b15192949525154d5f58d4a4b99fea3a368bd94d547460d7d6b5b6b3cd505a086dcd5054551dd8899d15058499435505456ba29b0529515368a3a9b053550222b3932464ca66a475414b475455527d)) (br 170 (k 8 14 0x274b313958b7d474cc64c5429f0666a962ed06afa6616191a7f512476f56d454cdb70f21ea5b4c5e9664a8c73c9094392321e8b9ec892cdb631c96a3aa0a13675888aa22a0a13675f884d9d9a14edf10929cdf5067ec70af6394f0f2b68ac5f0618e8bce57114f5991291c254182c2c28ab7a9c9f5dcc755c88ad2b787a7e504a33354b6f8adc159f3364f03212424b34449a902b897b5b5d846c3d052464ac24ada7f276c89530633612815c49caf61626a893668eff) (br 50 (br 161 (k 5 11 0x47529333154148aad26cec429a8edc469b2a2a9aa0a7d2ca82a469aad3412ca4aa8b09) (br 179 (k 5 8 0xccc54d54143690245552455299a9f4a3a668aec46caca94d044fd77b292aa2a0b09) (k 6 15 0x85b6c8be0d4b4146da97c7084d14d54573e10e5ba8ebfc19453551d59515a584fd4f4754d50616425b2a3a5365255356d8d90faa6c2d474560baf))) (br 74 (k 8 13 0x37cff1b6859ffc71fe2c4b78790b34d1b3fd7e425395151547696212d94547fa4d9a575094454d47487a47356d8db3fd894260baf09d8593963535535b23651d62482ce5621ecb32953594894c2d1b16f0337e2a28b3f1fe82acc3fe166c96282a6b232066fc549a5dd4d21ea2cfcbea0a8ea6a13c8d1522e6d90c8596e5fa2e6d9fe4cd156f9ed4f6710b365339ca2240e52a6a3a4cd4d4768a51e6a43d2360d4b8a8ff4260b43) (k 8 15 0x6dcd5151ff051354570660d6266a9618684c2ca3bfe0a28f054fdb7af1394a5aa48e6a82894c2d1b40cdf8ad9c9491da2866c3d4b8a8ff40cdb9a91582d0c8b9057f9156f94b36f8e4551d1278197e8b9b66fd7442e0a2a8b14454a8a9b4829aa81129327066da0b3526a8aaa75e16255a951d4548aa36d2a0a6ad746a91d82a0496a229ca2a8edc43d8ea59a2aa927294cd6ce594d52ba54c547fb5a81cd47fc16867d)))))))))))
(br 127 (br 163 (k 3 4 0x624d92ad3f) (k 5 15 0x8d2fca32ac58946832be4693a22a6a7e2fcab449232bcdb60b648797e4856750483919670b)) (k 8 15 0x11ea5c54b120c99c1439a9693a66bf18299a2a282298fa61b648b93e61c548accdb70f1a65893a365332231587b7c57a8e639be4e49d272b124687aa459d83416c21aa22d90d22c858d85116c89e2a2fd051095058ea39bf2328841ac4bd11e6a98ebf504ab15f21d57638abd8c876fc8c5f98e8bc14f631d5751d1736d21414157795a63a5051d84a225060a0de4f8f269b1c81276423510f34d8e2ba0a399026a965120af82c9c2fab3dbd3382a831759c2c107154ce1e5ba7e2432352d0f34dbe18266c3e4f03)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, true), (146, false), (152, false), (158, false), (92, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, false), (101, true), (137, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2.main
