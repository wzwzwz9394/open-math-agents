import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1.H4` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4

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
    ClosedState 113 238 (0x840010100000000000000000000000000, 0x8001205e4000000000000000000000000000) ∧
    ClosedState 113 238 (0x20040010100000000000000000000000000, 0x8049205e4000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 103
(br 95
(k 8 14 0x5b8d727d269512249a3427e36458a9af68b93f1b0898d986849cc8fa4a1a8510a49d9455a364690a0d44759c7d4aa1a46d0d2ad92cb1376da1e99a4613e4ab6e36899465991336c59c6ca349ad448d436d83e8ca5ae34328da46a8a26de446db6619d487a3699a2646d0b22c8f5198622cc33aa169222c9113e4889f4489f58a144891627c6f4293445a3a649225d105448c28a8488ff152250a651b43f87f8e67d459d428ec628eea2ac9f8d8f25e4754cd168d146878f228d318d87d45a5596a9)
(br 90
(br 129 (k 8 16 0xaaab6b8ced234bc3254797a664ce472119293a760f22c9525a4ea0889b79193652748eac64341155978c911b64e4490a3a44e668dde569a0ac31518e55a36226b6d04a395b2313a63c3ef224747554ad35c492a6d25bca95e533a48bc93b235ccc42c51307dbe93a1e43d461bcb13f8a0a46ab1625062697cec5590229c934eb6d5bcc87f43c878db91e64862c426992249729d2a92f45d7155c36d3b1524e36e475b1473313b45eca6db1abcab69987c43d498ea6297af2918b32ae66432b6999570e2ca8aaac812e4a991d4c515b08525ca748aa5e90e651622a40d85532e49dab6c7b184e956a3254b1157211568bcbd5f39) (br 87 (k 6 9 0x13b1ac8b116918d69dacc1aa6235aac5e60a9096222c8127495518952e52629305485671b0d74a9224f92f4154124282c8d1627c9d5993746cab275470b) (br 73 (k 8 18 0x11548517292b7c9c93d6c4c51749d216fd0ca5a2c2f8a653a8c9ba86988db45c6da42b32a68ba8ede4c62a50d8bada8e2fea4cd52548531ce8c91bd3736cab2cf1e23cdb2ceaf1b1462971d4d509455314948b2868ac9ca3c6db646d673b117116d3b02a4a4b212930521d6651ccc3e8d649e8636cab21d668484e4923aaa3432727d282a3cc43f9566a90eb34269242447697492827fe6d91139a4e1d7d2828ea8e8bb256926293d7ca4c173a51d5b1b765c785199c28e966d90c649729d42702292a3a8256e7299a4e7d26a42672939ac9ca8e52d1b4f8ee639b731b98c7296df28f1b16698cce771315b2ae2644e769095324243aceaf23) (k 8 17 0x51a373311b4dd4b51c2cadc8c999be6393e5390646cdf51c4d2f1463fa366fa4e49d630ecdf45ecadb116b09154959244d7229691cc55d5556153541b49258492142444d5645873585376da37516343e94e4a894a0931c6a124d04361d562ac814ddb6254918d98429db6639d69218eab22c212ab20537a4b6eca6916645d15545b68594914955c6d2329253b6cd3570c963a1e9da5e31cdf8585bd15a1b2655e664dcb1b9a46ab4ee3629233c3d6f13a4ab1c6a93a84c6e264cc8b37d1b48c4cd1b909bf57598952769f21cb713755d3e1ad5b9d94959b7c8b29284a768ac6db6770938fa9ba366b9cd4320d3e5389f36cc743d3348d1b45873212a4c6c8f16fa8a2a810ad1ad0247a6689d954685))))
(br 130
(br 87 (k 7 12 0x2a4a711240a8c9124cc3156619165441accd964749127e1610f238d7438d9ae9508a96295a1af2b39ae599b4255968d9224988d8e295619667503aa2c8521c9f549021d5514a87927d1b2ad62564a945522d514e599224991b618c946c250e546ad) (k 8 19 0x9f21c8d65966ad2548b2c423d9258a14649255046fcc5570ea3692b81498892c50a324ab09f2acc933c9c5664f990fe4991375192790ce3c9cc3cac6df2464cd5b48f0eb1c3c91ab66d90f99a2ca0a42484d64dd853e9671b6583e8da4692a610942ce3661d1b22e66878a7649d422e1e4f8ce89a4aa4598d2ab90a0b33a9134954a4415ac91e4a930cb1428475215955ac94985455b3722c2b4e74508d5892a5696664c6c449523691a6495aab1928165a8c46d51a48c930d0babacac7))
(br 100
(k 8 16 0x29e06658eeab21a90a5e43abc1e5566d890a2635cf2ab2bcb9b29945591b44c93519b606a54d548dc35973512644cdb558cb519520d50d5397247c5446c8151996236a313acb242935791e0d64eb2c8f5497285196a598e32d46112ab32c8724cc73291e1dd525c8a92e50a6d1524789323cdb4e96675090a8286a12652047510f6d95665cd53a13e9d1acb71b68f428a0a3684a14388aa1ed4142cd4308aa42c95461264e932751264e933351354e6f24e89d3aa143ac955206d39902868851b53aa321a519fe6b16681a1d2f57ab423a90954931d6061ae26858754955224458ca7245416589aa4a06a35988502794e3d984559288f2051b4250aa324aa9569728d11e24edb185034bc93a7230a0679555562148f5c90903da75963bcd45990e4e9d485548852a4b923a86a7299a6a91aadbe2ac6940c8515635a4d8e7d)
(br 135
(br 85 (k 8 16 0x146388fe45922549be37d334555b2d91516c9b3b09d37e776555c549236395a5c867544791fc8b0465895a9d244df41886a754e28cc70f2a935c0caba064ec9dc0d2346d8e23b0348d1b206b12b53a770fa409124692a8a89aa247d124989e5092130d4e8db44c5d2544f8dea30893ed9c6b4884692a791353ea1b1b09199cfa86a750954845676ada8d3324e9dc8d036fb2c20c5545489519625451550c8aa664cd1bd2a6f311acd74a86b116b11ae98a55aaaf) (br 109 (k 5 11 0xa30ad234568fa8522b035184ea8dbe07741a74df4fac428c9f58aa4870fa589124a8955495ab7) (k 8 19 0x14563a6b3b16e13a48ced5b578a91f4952e44aac44aa9c832349137c9d45846cbc5bc74f60f6a59168525458a745b2b4358b63d916a59bc5895a8d51c0c5895f1b042a06b146ca927681adcad51c4c978379eed628c6f29c9f0713c8a26b9d8b910e79458af8d91314e579e4b621c5c895539e4ca29c8722c910959da36a32751a0b73b1ac4e8b64fa2c692443d8b19dabd06c309ba36955794e05ea91c516488409238f59d0322d466f89d1bcb74dcd54341647d5550d99cd4a5a071526b1b26e44e6a8dd1c27662aaa1b3b12a4e9ab233c8a344d23474b611b9aa1a8a9e5130f295328589671ad2a45abc4a972c32dcad12a566769f52c910b14e9024892a56a8cdf4184aa26a92748da6e6f93ab1152ad2e51acb)))
(br 85
(br 145 (k 7 18 0x5ca547d2344bd0b15f476a8aa2a4c72bcca4770a4351da2a6a2be4a6712a9a8fb7116257aa2848cb51c49902af33d545784ecf284a749512ab98e92c2a245a54cea28498fa679a9512c4af928951b47d25ce440c9332cc34e84aa767724d034e58e1541c972348f235a544eb555e32cb6c0c1a4794a962af51a0c2a7551ad0315367659454d5255996e15244a5423a869d57a442553a42546ad) (br 155 (k 6 11 0x24417e4e9d12256a8f1b1274cd310fe379f50d6596ea3126ad9259da8699b7c8db1c86a6627cd54761624636af) (br 170 (k 7 15 0x143206b9a872726aba93535cb32c643334bd3b4c50b15b0d216989519da4f1d15b251259c853a55254c8d254895328fb151665898e51d25455210a3b2ab72724a98a428accd96859454c5334e51532e074b) (br 175 (k 6 13 0x56c6c8da966713e49d3a7f1472b53b031263ba068b11a4ea4427693acaa2a4b4b40d96619035ba8c49e96ad91d49d159da8685a06df23a259034193ec7) (br 180 (k 6 13 0x435134568252d1398a7697d1c21b414fdc451d2f8aa4293a0cb6913a5ce44ee3651851c6d5ed70b137d3a4a946ad) (br 185 (k 7 14 0x35c9f2744ea4434a2c1e48d6596ea327699a167f91d93b7cc725e99c0ca291b4c52f49e6aa38d54d53b49e3a868a393a6b92aa92f286a662a49d151618aa5e93d946d5148d1358aa556d9c847a62959289d28d5b41) (k 8 19 0x5949cc0ccb28a32e4ab29aa8d079234ff65a07a50710950d9aa2a224449327126aa688a4cada79152a892244a92694a89ca6aaca54aa23a7936c54932a6a6a2748fa4ab2953288e91e95368bca73151546504faa49d4e551659273522b653e84e92219d526fd1cbfab2a3a7c9aa629396e9dc74d76a8cb12565966db31c4a98e933fd1a2929c92a9d28d5b41266a5ae2524b9425418e877236af6b9092e4a356e446591d4bd0b3fd1a3fd2f40d0bd2863a4ccb40f220bc9aa915491b712c2b6a4b391865b94657b5c32cb76da922be6b1d13a51ab683871151a8aa23b0332c2a6ce4e686524a99891e2bcc36bd052a45455254ba2a4c723ae2a74ca454650ce506864191e9535cda2554518e85a83254686fd0444a965047a33c746f95e8312a89a969f11657b5daa28d5b7d)))))))
(br 60 (k 6 13 0x8528c59154549be63865d5566750b13a8ab1d254254cf85354910b329cb981865ab685a748b24c9110a9aa555e13529d624ca14955184eabca72e5be2074b1721db0644d4b2dcec59a2d8e83) (k 8 18 0x254d54d4458e6819091a4592255e2747d25485518b36f88b5e56f63d54578852b4955198e3d132249122549d3555e265462cdbe22d6f63d0419d0946d520659d5869c9665ca3aa9458b3166a9488b3214cb2a4b108541a3ab94e842ac28493ac3206b12cd465449d22d1b5bd0b63a3431c8723d524e972275665195a0cb56d0b4e926af13a8b15edf12aa32b6c741944518b330c9c89244abd3a28d5a5c89d1f4d52152222cc3206a332c554ea929aab3146548eaad24aa29aab94696c549665c93a6384bd3ab330cb92dc4e92aaf2264ab1d06650b9274349729513ab15788f264b36f842a06b12cc4eabccb5181dcec579468b5bd8e1866d96649d5c639670314baa92aa2a4a13d5737e8f3b1164889151b2d1a6f))))))))
(br 133
(br 156
(br 170 (k 8 19 0xaf2f464b2cb330cd331c8ba6295a4b8f16a69aa68b9feb10df95c8c37d372a6d395a624de4a4de4e1bf8391b6c26ec79b67fcac7fb126da9b312672545c63aba6dc8f06bf26e9186dcad312fa379b71732b2512b624ea58c8f06cd1625f4cd3262a2accdb2891a3c6497eff24664b1c64aac661bcff2a6a7a666d9fed31b6bf2fa1d682b2b24ce92a27557233397d5dd572afb92142c872bba4658af24eabc42af5491625e8c2bc93b950c936cd6b995b652e6daa92b2a624ed356a286adc8d4d5970b210b2c96a6a4b0a9f8b9d964217ec4a6f770e26b97f658ba761b67fa6321a68a9af55791d2c14229b256f638c9c585755ec7918b331cd335dfe23cff6d8d331d4b9bcbc4e8ea1ccab24291a75962fcab2429ba4e55a469d57890a4f8f24e8be071a4fd274dcb6a6f334bca5a6f2525e5fc5eca45e7759) (br 146 (k 8 17 0x153324b51567f98ed348c6999222ea9ac31360c7fb6e825c46dd4c7557460f0ab9d456191864a46c736e9652cdb9b891b3454d17a0a471326edbc594122e9ba9765634a0a9715e0a843252352dbe4854b698930cf9d2bc8b34d8e618a96d8c734c54b6c69d2d421d51552d3748f82564c32b295b4ca09a72136f168f0e6519876f58e19ac74cea217266b1cc345856a854932cbd69921564cd57acc2b289d1d336986ddcca8b2cbd918a9a43735253ba58db5766f3116563642c19b6ac9652af514568218f65454a4d4696d7) (br 138 (k 7 14 0xdf28cff31ca39266d94db48db3ff0e4cd4f4fefa28f31586bed316118f73498b650823f3ab9b4cb316ad736d7a36eae9dd2c2637d3fd4724da624cd33fd47658932c2814c58e6dcdc8ea6e16a932bd3b32ca19ae85b689ddb79a5c4c9a776de089da3cafb5cb32876a25e95da469d2d5fce86da26a5a6697a146b73abdbcb249b836e42b8dcd891ad6a1a6933fcfa5e94b60d3736c6da97174fec341) (br 74 (k 7 18 0x9d1841c8392e53bb52c42fcc1d4d71236c22c43591e58aa4d7152156508e562a8cc458aa3cd0512a663b5be96154569d4898b9adadf5a95c8be8faa12c251504b5262b92964eaa73a4c81ca638d26461546ba5ce9a1965eafcabad448ca25aae499b6e541ae460f2d348d372d4a5a5ea14ed3a2465aa753b4dcc21a77d234b54eca158865aae56c8d2f45ea385) (br 90 (k 8 17 0x15e8b49cb324649c9ba4713226b1246a0c8490a3a98a474b49819e26932bca5926a1598674ecc927caf55b1ca30fa2f5662ac932f4b997a3feca790a21a964c915eb9bc8c1a9690ad379d491353cc92e42e4a22e6d36dce91719a57c870a23d792cca3926a1a494998b4c56c9194f132fd21498bf4183894e8f20464a74b95194b48556df19227ea65fade4ad2750d317f88710ea31cc9f49e6edb09f2ae2697a422b89d3097e242c920547359b6d7) (br 58 (k 5 9 0x5931c7918e993244e8651659d50927648cd3ed8458d1d485a66395f490f22bd216497f6d) (br 202 (k 4 6 0x3248bd856d123469a648cb145d424859385) (k 8 19 0x5c4c96b4bd0588c2a8dc4535ee4664a2e90df55d2966055791a4e90d3431caf64a9636e6e1724d1857e4cc5e6272f35a66cada62fc57e5e6959b8b8bf99985c39532435f616fad31a66493b69066d6e42979615253b2863a8bd2c6995e5f95162481639b61343966cdc1b72b45ec2b6d04ca22c9134c2c2791ac87559865ca829d2b49097eaf12246b3464828b24a14e89f30a142a17a46b4c8b26e52d5936ec2a4ada9d13a5c91ac7179584495091acd1925f99a4bc64cada6851293756d4313a3ba765797b6124299a2f490a1324f246923790c72bd925f8a4cbc5fa5f2b69a146b6512164ad228a9a4dc42d044295e57d4b9d91d616a2c9b28124abc9d974a4504ec8cc945d21be85655fbeb4cc91a664da433596489a63093a6dcdc50a774b5045f9334bd2b69a16ca55))))))))
(br 164
(br 146 (k 8 13 0x1995754b13236c84488da4c94b568e4cc8c7908d31aece96698d04639926dd2f1a4d133698dba597daa895b4c636962360b752ab63b29053fc558855c98ea99fed31a663c6f42610851cf565486a2faaaae285a98c71b6b593882aa51a324a12446dad47f916a92bdd90dba5a8331c686dad4c7b29d433946638da3087358c67548c715ec92e50a3248d3a8ab34caf5e8af7252a892e28e9425595ddc91b172d35a92f4cd922575f4cf224ce0a4ad2f4cc46bfeaa57d6b36d334be9751) (br 142 (k 8 14 0x49c9d4dc98a775117e50e962bb2b52da69bd949b89894293d2d414dd6ba51b6698d2548d34deca7513a409672fd56a9a6e4c54349d3b4de960ea5ac85672fc3ea8d8f550d31d44c873512745fa26aa9524259579aa89d634a12fd2b851be2a2c730ccb35e762248d956a998f79a093f0df226faaad4424ca1d08ea54ea34b9896f58cbcb42309135718e6dcfe56236c736e6f051275f89d8df98d45a12a263a57792260a18e549be4ecc5434ed27a5a6ed5) (k 8 14 0x12b4cd2f112bcc6c5bcdf34ca0ccdae35553b19791d6e228ca9a38aeb4d411466da5f553549fc16562fcaad04409b6b54de4e0d2d2dae6998eb516a9b9a77535637310d7594753541955e5494663d54549474b5f87fd94a59b9aa92aaba086d1be5327ea889d544a61d4724cd6b2d741abd54578ea8de941d6822758d546ab75615920d32b2e444d26b3956c915659b5cbf15ea8b7cdb5a842abd4b13e6b9791d56595992c7156a99aa63b7c579be63b2c8db6e0a236a998ebbb02731921d4957fa3663d745caa67fb7c4bf0aaa8952d51b5ed2da721)))
(br 152
(br 157
(k 6 12 0x50a7cd72b4df0831466f3fd524c91a1af154aed2acd0435ea6475130b98ea26c72ccc39fa57051be3a9061fec722d525c9662cca92e5aeb511d639ff37)
(br 94
(k 7 13 0x18532c86c557509d34cf250a4218485356f2891be6b9b6619460d715184b169a6e28d37c799629669a6eaec55751bed5137cad551234d3f46c9b84aa1b155b6838f22aaeadabaaaa91a6e2eb15a0dccf3691be29b73675a617f7da5a469b94b58d714acd727ed234d1ab9)
(br 101
(br 206 (k 6 11 0x8d415555049193ea0aaa34e9e2bccd274df34e8e1d47d3349d24da427c7557513591332ae82a3a9e31e0aa90d348e8eaf8d3a7aa2b9) (br 199 (k 6 9 0x1472b48aa4b41554a0aac24ca7519be555376388957afc55599549474aed2bc9732313e3797e398a119a891d4a7578816f98f05) (br 220 (k 7 14 0x61515079156614a9423e9aa4eaf28913fbeabaaa955103053c96d5755520a790c846c14356fab9abaaaa24522146d1f4d51d49d2481e57ea0a546d1627d354752848d34da40bf48d2a56df5253547a288f2468bf27d4f49caf31e0ab928e4f8b25c95b59) (br 227 (k 7 14 0x49682aaafcab28f372c65793a8dc8c998690c6eab188957c1482f64a0a469ba0bc912a3a9aa6693a49475355422aa4faaca1112bf115349421895f0554e248e9374153ea395a51cf3792fa91a6e4694d82ae44ce8eb8aab59) (k 8 16 0x36c46e82aaafc8e95aa3cdc8e93eab23627733232eab195f0520bd92ebc90ab4a9264f93a2694241492a846944e24919a69ba8227d2b3c95b792aa8295d215552aaa14492b20a9f048890c8aeaea8955431148a1274922569520c9f083589f4d51d46aa848d3493748d0554da49ba464689fb493753d4d82ae45f9562764654e0a9bbb2e48ab2fca727c4d274a1125508d289c4841552669a68d22a6aa84ad226f24ad63554b7af6b19a747b4869d1d71554852b45896489ac8af37cc7275737319a4e9255086aa0b4d0fe59a374153c8aac74720a9ba9fd915d5d682a3f244ae8282abe9baaaa3a9f99549ab2249ba9ea951cadbc89d20aa9224592b6b248d3741573d5)))))
(br 80 (k 6 15 0x37cc335c6693a3a9aa5054b2247546c24d1b63c549d29bd90d78a9124ef244ee255237ccd49cc6937aea82aaae3994c8caa4ea722ad2b2a5a9ab134def232b15434b8d54a3aa3134ded373) (br 185 (br 66 (k 5 8 0x17e5ab7c5793a5496ad705fa7c82cacd749b1c4c9023d8c74ad1b49b4c5fa46c3) (br 59 (k 4 10 0x34cb322cd749ca930cdf31c61a6e4dda6af) (k 8 19 0x578faa92fe790cd25b2a93a645c526b914e568d727d8e2b5be4e8b95a8335326f86a5c91e951324092ad52b49d2d55fb91722b5a61fcd327cb12b5be4e9525a8ab2ccd730c6a972bf18f0513ad32d55e13a2acd35791a992a45493a57ae42a44ca7494b52e4266da539729296aaf11e744a8ad2d4a935af2538ea2d53a16a4693a79124a917e6198e549a64ea64639515365686ae526310b55e4f22753217ed32d4c75c8d730cdb54855b1ca94485cb7cb31569b96a4fb1c5cb5cc312a4e95a66b4d5e3f1866d8c7698b531d0d6f8d730d3715a4eb4cb5579345f9061bcff1ecab6998631cd337cdb30c2bd2a5593e5c8fabf2f25c952b54996c234ab639b62fcad6f8c737c53b6d6a29c8d2b4b5698bf204339ae4fa54619d44a972b52b55e69))) (k 5 10 0x28d7e82849da4b95a89f55b7cb30b38e9564fb1c2ce0aa09125593a5ab5cc3))))))
(br 144
(br 101 (k 7 13 0x4ab4dfe51d2349caf5592334d3a86925256362ad1d63d04aaa4a8688534d2525505a0a9b2b14724d7e10b556491b0c9c6962ab354b9828bcac5a6554d591ccc569555f955215156486533495455a73f) (br 94 (k 7 16 0x1952e6c0d34aad955d2db412aabe8588eab9a3b553c94b2acd3b28d348cb51948aaae83790b1596aa27f55506d3992826aaca436d3892aab6aca391a6490bbabcb16993a468df274d35595591a2452d69665b95dca7aaa4a2fcd337c8ae368236ca342b24cc8d348e9ab9) (br 87 (k 7 13 0x12312a932ac92ab6c392a12a8f434b9519054586b2c48955b7cb308524ab511e95a08ab27cc9a19554167ec70ab3557e5c9665a856a4cab649412825cd0d2f82b5c64956c308f21cf23a922575574a864972df5689fc553a1568da659ad3) (br 171 (br 66 (k 4 7 0x7fad46db24a735c6ba5691992c7192c3) (k 8 19 0x619a66f91d3256563d054d51c619bf331bf3f0ab34cd72ccc312745eaac7a08d329c9f2ccd730e66958dfa18c334e7e9313f505a66f8d32ad4363855b1cdb2d42c4f29f916df28295a7ed34985437a9a58d62bba8ea1a7e4fd8e14e89ab74150c6993e599866bccd2b1be63cfd26231a6669be324d753543638c730c9136c39a96aeb4c63b7c63992b4972b5498c453905588debb92549d4d1a73f63889aee52e4ec73fcb336c3258ec335c64a66a397295a7ed3498fc6994e598a76d8936b98652d2549d8e4d18650cde55523495275352b50d8ebb9414ce965b12750d8e172d327cff14edb35cc328293a569fb1d2669)) (k 8 18 0x2e49d2b463b24b52b686aaa2ff5544d4f99a462cd554ce4a24b4193839a4e45a6669d054d958d34ae8e23699db4a5a67912e6862f34b5542b6aa59cfc17eaa89a9ea0c9d2527e92d1caeaa2a9a9aa3cac2d5be6b96661cceca0e2418ab53d5513494a0cac2a78b764531b523a0955506964968e18e54a6669d0547958b9a1dcf722ab334ad472ab3f2aa89a46929419393395a8e31e8773d58928dab2a2f4b237532374f1af3348c89a4a91d1c4954fa0c9c54e82aaaa2b7a8f2b1065397343ce89398f41282a8a0aaacfd3329e8d9a692a4e958c399a8f73c794b46c6b9bf3348caaa9aa7ab72716b2524b4705ad8d3328c8b274d3a0a9aa3cac4194e5cd0f0293)))))
(br 172 (k 7 14 0x3242b6a2a5c3432d4ba89635319632eaf67a08b335ca9ae258d554b99854b2caf2157f21b475566e2e4ad324639aeaf97844aca3a95ac92c5414de77250226ab5359d5d93a268b8c79b8df99852e7699a6ea0d9422676556669be84b3a669bd464b0524e97a774d) (br 160 (br 180 (k 5 10 0x1636146d174ed2f2ceaeae29ba5e9dc556d0a5cbd1b8ac3523) (br 100 (k 7 14 0x36ca8ad468cb6a154ba883215163d8d5752d67b283ad4f1a597b22fc852f51325126579374bc726e2a9acea8acb2516592a5e9de746d93797acf554292754ca5aac6dc6d375e865d9c6dd553b1512faaa362b58d9294b18ea5a762b0d) (k 8 17 0x554589acd715ebd1f48aa74b2a3a214bd8aa0a256b11b475234b6ad449d1b5a90a97a6e5ec54ab893ad6e64697b1d25eb2a2b0d3cde4569b54a93a5544a90a56b3b0510a4ec54b2b2a8ac342bcc34291a56c973229aceadb05435251371b6a349eaa92c544ea4a27732c0a275226e8b9b6b3a57054356510b15bca6482b524292a3e8aaa8f052572543562494b5268beef444e055d3a9252c5a95554d4150d1d71a12acb10aa11aeab3230519442a768e9b47513765aae9d9f49dad62a4548d435234e9152b4ccc949d11d5f5254dcbeaae2abad842fe2b0de48956a4b51565ac548a912d4ad6a39b705155255128ab025c752a5c950ddc82fe2a12a548aa4a4d22b8d12ab11425f9be6b8fa751262ccd79d942b52b4559429dc4831d42b52362569363d8e6f9b70517e558d72fd6b15436f2a9))) (br 180 (k 5 13 0xa1a9aa5a3693851d4db6b16a1ac72b4ec5c55e30e772f46ea31524f05) (k 8 18 0x18352d051279ba8699a57792762bb3753d47bcc742372353d271aaaacdd4b4ee3aa914baaa0ac92e4a39551a68998eab9b7374fd6350e569d8a10ffaa8d33fe6eaf0b9639af3b978a3cde362bd7350cc496a1665696b0544d4b649733b15e126df15e50a36bf30cdba1a9ea5c8e3b51332c4b0a0d3c4c54bd6045562b654ed991aa4dd4b6662ab9b083fe6ea5aaa5cefb1523b51bc9615f55548ee2474b2ae6c0a765cd860b4d13350d3f49eaaa595569a4626e559428da7715a89930d15e4cd3b668ea4a8aacdd4b4ed524eca5a776762cb335d720f242922890e43c92228d0b6510a7510a57946bd648af0c74c90536cbf649733715d1cccd4c8bf649733326f4b13245d5e648c9429732fa88698cad2b3466542ab8c7428ea56a64a8ae4a9c08aaccc324b999d44a8a0b4f49c639732f4eee325))))))))
(br 138
(br 156
(br 78
(k 8 16 0x22e4ed174bd8f034cc9da5e4ec9f4bd8f13296a0a6eb30b34de2657bfc326a615ea2aae8e4d5470b9bcada98944d28ec7d978bd2b6af7f8a0d2caf162a5cae2e23aa0d2c41a56b12b64391655a572149b4c7f8ab1564bd1d3b3fe82aa9473fe6e51c7b24cab3fda61ac8b9ff7914689a85556484c53f4787b2c2569a9e46396695974412da98eb459a6a95e7d4640ccb34cb94a8cb34d624c4ff4ad3b89b7c8794210eaab2d6d27cc72e48f649a623a95a669ac3cb4b4c99d062650555306d3588a8aa70f31eadb248bd04c2cd547978c28eac990b0c59961a0aaa206491d5519b98617adf52ca340c6f916819249d892192969b8a449966395a8238ff2adae35a0c6515677103a18d6a71868f648c323c3a91624992bd1dc3257a539628516255a4da60f224af499324c3072a08c33c932b12d465aa61edb)
(br 83
(k 8 16 0x3d1be40db681142b10842bd0258952488b4878b9698db5a8c723cff20542851a6206db2dcc734caf5a914a0881508229e4a910a71244a15a93469849956d32dcff37cbf1fedb5a974479027f972551966d8996997215649b4cb73fcdf0b79ba76245567fb6cbf5a9944c9424895240cb72fcd336d6a7515e244712c5961feb49945d2c49950b3426e459feb52acc96d96e5f9966195ebd15e5b90223d7a184ea186558f6a11ac8f4c8db30d5295)
(br 73
(k 8 15 0x9117eb18cea322c3c9169716240942d3242af04d3c8da615254089475146458a16395e1dca315657986909b679185a637caf16e6f95e3d1b5322d243b4d722ad3754a54648af5f858d2cdb69a1410c50a2d8e6f8248f2a1264a330cab0b2b108ed2cf21e8cab903d5cc85a67d16689845c4d1740d8e44dfe40d6e18f134acdf28d7e2ac26f47206ca98a06b9d2c5892a958eb21698588ea489dc952fc4bacdb6b5)
(br 58 (k 7 14 0x4cd2b5f94b50a1e64b2c3fcc965c4c6586763c0c5997e2a49f5a992db0c7334db32e1e5f992c30ff5a90a9583fcc7589922ca14af32c7d4b8bd0f6b516a590a442a6e7f91e329021a9e4c9508852bccd4c8a12bc992c52ad3) (br 53 (k 6 13 0x44c214b525573508ee56d2b5788f2ad7ad336c6b98e6dc0c27caf28491324bd558d37f8e663b2c6992e5f96a1a66f9865fd1c5d19735132db5591e2dc24953356384c8b2d32fdfeb1) (br 48 (k 6 12 0x812d45d19471244a91b45b93eaa9ae47a547fa6a7d11e4893e4aa14554f240cfa36969554a94a90a2fcc734d6ab1) (br 43 (k 7 12 0x32cdbc79be3890f0f095215b67f96e65cdcbf16e5f98eb50851f542558a1334714b932d313b5995635cc7818b1916a8d1d3b3fd961567fad2b50ab3c8952d5169faa30f2fcc96d895956a112e5884d0d459508ba428e2bd256ad9b7031567fb2da67f) (br 38 (k 6 10 0x31cdf2cc55a8c6b98f0311628e96265564bd1795b4c2e4bd2ac9fa3a767f992cb17e2ca626b966db) (br 33 (k 6 11 0x1b7531865f9b665aac55cdc57996ff23c3e99a5ab1c4a8fa428f2b908b52d66558c78192f3fd472061dd2cab22f2b69863cecff658ff204ab28db67f) (br 28 (k 7 14 0x2f4af32c5b9619a9ff5b1b605e6fa84b5505564c68a9b89236dfe47d1c34e8e9a96e9b9ff3313e559b615e22ad45d10264952651b440af452d2b69a26659b6951353fd96819f6a63356d06ab6ad42acc73fd42284a25a9f72a11727ea6734dc8116e8b93e64b1efe36c6daac579cc6da3d467f) (k 8 15 0x1350974c4af69966ff0db2dd353fc361651d2670f0f44b5b1a65c9fe17eab5eccb0ab699974b0b2a191edb4ec0f471660a92d58eab898bd214af518d731e062063dadcb9cd4ff51c8b22699ab6ab0712557ab990a22cab81d2c4bd92be9732066b2b69827ea7351bc4dd3e2c8ab50a63472833b0ab69bfcc96590313f34d6a54a14cb1b495334429224aaf5b67f2264d656a59966d90344d4b36d3b1422cb2e8e0cd6d9868f25681a856726e90adb430cb6d96e7fd56b644ca3156b1a2e6b98f0317a4295e95a96b28c981b4c32931428da5e92acb0915e99a5ab6cfe2f)))))))))))
(br 144
(br 100 (k 7 17 0x11e931846b1b68909345cd781a66899fe619431451724da640c93214a96d86b68d0d658549569355caf32e6a9d1465c952c285f59d7d2eea5d4465d053a6d0a7256af4e966750a3215036d98e2e63aa4c1455e9d40da6b508fa08ff4bd1d23aa6afa7fea465a074131a42e6497a2f69aa9352829bed4752688b9ff552a7414d73a227419294d5a5550cb4e9a948d0465bfe1abd) (br 105 (k 7 13 0xb540c2cabccb33a86af4275316ba8e958ab2747d336f289131555062073161475a394b44d036b88198f2f9586ba56bd24836a0c40e62aa8eb4725f2b35cd36920a1e8f22243cad2930f5033e8ca3683da4ca75a861c75474acd74e9474ad1d5f4150f57ab910619cb920d2a3a93a1732f535172ab41818cd2755e99) (k 8 19 0x4752f3fcc735c36dae27e93de63b4128254932ccad3550a3cd5176596e7f90312faa8a98e9035bd4b2a68e976d9134ad8f370b110a328da6692aa92e596226df31d262f2b4b7ccd2e57a30d5ebf2562a3691ccb4aac9d6d898966db4cdfe5b84e9e4756b97e6387fad26b9e43236d1340c524bcff4d47236cd72c8db35cc71b663c0d525cad431c859598616a5f986936045a99a61d5db62c61f6ea4595ea91529523a95ae59705)))
(br 176
(br 92
(k 7 14 0x495aeb199144e564d57d2d5912272b8eb4c352bf9066bb4e6a93da42ce562de3a50e8e2fe2e7fcdc5cd5740c69af4cb8e9ff4b17d2d662a2a4e2622ca56cb55e6b0f15eab9962caab95e65cad4743c57b5d0a186a7254ca24c65a8c9731d81595573e9aa2e6c0b4cc735d6555c5729d6b05)
(br 84
(k 7 15 0xbcafcb529cc331c770db2ccb75aa4c2fee612663c4ca3334bf618c77fa846b986af28e2a693ad31359d551414764f4b334a3508914dd2b5551d5589f30ca09fe669332ad5b1fef2474ffccd4c8baaa95a6b692829a9ff2728d7e49d3756d3327e99cd44d48b518ef4726b1d87b2c36cc331cd7988c335e6652d2b8ea2f03)
(br 180 (br 52 (k 7 14 0x28693d055315359d0d37c81a278fa0d1c589866395e6695749cc735cd32bd6b055346ba8f1b15357683371626399a5acacaaa0aa2a831716f17a5096b1b55e8e1b65fece89b4d37959ae5cd5736c95b2e1f35) (br 36 (k 5 10 0xa0afacacc5055344fc5ca0a0aa6c9c82cac37e8e41656879af35) (br 20 (k 6 16 0x163144a12c4d50f29d1d46ac3cd7a0a0b3128ebfaab170d7a09ff270795ae8a82cac659beab95732d05958cb879af35) (br 12 (k 5 15 0x3295682a54a10cb2fcdb30d2a32cc336d626f8a1638f4d53349d2d495a825f59598e3482a9b55) (k 7 19 0x28eaf844ea686acf471d49f226d713b0f18da9ac6821a64ed1f2a28eaad4d7b2d60b3128abf93eaac5c59e8252d3743ea6aaa9a58d557fc9c8d832eee899fec0c6d6f55cdfa3851d2765b031350e1e44daf352aa1a6795ae8a1b73743c58aa6d326e879a6799a858986d331ccd2d60b2b0879af416550598a2e35d5543e4e5544499b0595882cac4e88416737416563d256a18c31e8430f2826ab5e6a09))))) (br 188 (br 52 (k 5 8 0x142cd1f45b89340db66bad48509aaaa1a0e94ebd19a4897a89) (k 8 19 0xbaa13341e9425e8ba36d55ba99a91665051531ec9f474cd355424ed44508ea6a875429415545d6aac2cdd4b11e4490ad35e83a94edb0bd6dbfcb71b651afc538ead335d6a23adb57cc310334e3b5353487a3b352cea5c5d3a79051508a1668931aca75a8a12669ba36989678ea6a8b9e53a19079604313e86a2885195e79268d5328ba1f431498519f4af488245427d3a8da21e6baaaab30cc72bd3a1a69baaaa59e5b16049baaaa5a457a5046dcd4ff5aa0a3915e87885335420a33cafca108f3fcf2c0b4d7a17adb1a66bbfd6a59)) (k 6 17 0x11d45c1965896e579bf47474c735d99125574119a5888bb7d7a57afc2547d2762ea687535e82d343c6a99a2492305)))))
(br 152
(br 92 (k 7 16 0x2566a8ed742763b6d0ccb2d036249ba74d58ea6a2eac4c3d379ddf48190f52d372acb9b4c69e366a51cd77f89ac3c87ac663cde7769034f46cada5799a96d8ee9469a064993ab50d32bccb55d69b68af10fb4b2f2a664a9acf692d71a55c499ff53c486ab2f0a2c7735a53b296a79aacbbe9872bcd39a8cb4d6f21535a68e9ab2d573568a1a67d676eb05) (br 84 (k 7 14 0xabc4c5195695c6c9d8ba37a8e51d2606f57a0c9f55b2c43d052ad962a6cb46c9357adc2dd96bf13b44e0a55a1e2acbf5546a9570565b0c9daae57926d719655a8e598b32fdaeff16a6187fa364ee7431658cb2d49a2ad051462ead4d2276b527526db19635ccb31e1e18f0f4b88eb2c499b665a0d5636cb331d6a31e6f03) (br 76 (k 8 13 0x3fd5515ea9c14619a65f9e482aaa2bcf231276819244e95e5567681ec415f0f5558e6f86924db64dd5351cb1d06064ad635548343ca0c0da7691269d95e555718189da09555b7622568db1cdf126db21ea0c0c87a06d3b4ee44deaa656a25576225687b1d473fc66b6c36e1e95a8e97c0c4e95e81b4d55b4ea46d9666198e6a99a4e8c327d0a4cc6fb1f2b46d5e2ccb746cff30c87b6e7651d3b13a66a8e9dc3d2b2831d81e6430cff24c852bee63feae43d2b54ca0c760779) (br 180 (br 52 (k 7 14 0xc72bc81a7653adcc324c36cd32a84a4150f34d0a2e8dab112a829d431cdf34d627d3549a8ba2c4931746d4a8ea37daaa11864ddbe5793732c95156419fe8dac5a6bd1574ecbd46db6818db7f95e5b98e5cd03699aeb5) (br 36 (k 5 8 0x2c4428ea3eb1c40d0ad320650b34aa98e187355f5551d4f29d1429da06b5) (br 20 (k 6 11 0x14e3a902bd15e538ea950db958966b8eab517a1a90f2a8ea5aac44ae6a4d59da08b53aaaa9d16e6397e2bd7a3a9625093b4159a2bcb331c69d553a275aa89) (k 8 18 0x5d1342e8fa26a745517a6a8fa042b12550a668aa31d3a2547d2f4cdc68ea5155436e1e5f92f4d44d2f47d558f44e99a650ea4e9aa5e885154cd2766a19735d68cb6753bbe8754ac9f35f2a1a7356540240a8434d565b90234d6266c1427db65b9865f45ac6caecde7626f3baf9635552ba997118fbea8abad068e1a74735d557f8a5dac4ed4e4aa277128b41978df2765798689d1ca5a77714ac2dd96619b70f12b20d71b9a1ed39a8851546d1d495334ab95e69ad60a790af44a8a20abe618b9a06d34153b95aaa17aab18e61a84bf4146dad53e08ece90a50a2453af45598e6aac61e254d52f4b56b824a09b62f4d5275565f9a63294221f3bbe8a10f58dcaa0aaa81cd4695204a12c4850814a9423697aaf26e5fa0acd058af6e24ad0f65a06d32e2c693e6bad49da0b55274f219)))) (k 7 13 0x17e69b4a2be0aa090517e451d4f2950f27d3542ad965798e9d0ff635b1666aa33355ba955a2af415f731b67f9af5740d6a36903284fa2850a354cd1e51204d225567f91e4770a869e57a1841d66a7f8b52bd774d4bd8e9e53b79)))))
(br 180 (k 8 15 0x5b44ec86d1d5532465a7e2e87cdc2a689a847d15387aff8b2ce6e5fcd7bc91b869532bd8f55eceadcd4a2a96b686496a9bdb4b2d56762af6d4ed13a3889b269a63d6555d3b2cb0d9acac34e564d4a7e1555b29132cc3594eadb0d633fcdb52e7643c6396658972d332464b0c61992db81cbca38a5b250f296d729661a870d9a889afeb1a8f378d94b26e4ac0c81c4e5e26e87d4c89d9e4e40d1349d1bcea7741) (br 184 (k 7 16 0x1551ab412aa87842d5434cc74193e87c9683990b3aab3345d1b475274bc579a65a9d4a73c87d2f4b546d1d49f324754d14e8995e65cd434cdb81cbea3792669a92a56f32dcb122068524ca71d4b52ae818ea7dbc8a9cec9dc9d33aa999215b91d5892d64aa915e8185fb6cd332d0a2d52640c69a065f9966da14651055aa4cd6276b5308ab3fcc7538a92d4ea0eb41368ab46c48c357ac9) (br 188 (k 8 13 0xbbc5d53534618cb2befe52e1e53d816bcd453ee687c74142324b5a998781514d59a95f52e9a57d558ecac61955698aab4cb330d5e6d8b710a5bb24aab0cdb81cbc6d889a8636e96c9226a5a870f2a2c0952d79a85a89d1d4b59bb256335e362ef531b7170dbb995e56d1b659b56757b358e8b3ddc65ac68da971720aa5dacada6f5329689bfe662d491296c0ace8ba84619aebd1a6af1b6aaac612da661c0e5e29ed1a6e43e26a5d4c6dadeb2a66a5a8aa7cd43fe96a1a6689d9e4f41) (br 192 (k 8 15 0x9dd54122951f49daa91392d056d13b475252caa3a768ecac40cdb4a8ea4293b4123a95a4a40e83b906690b9927756e0891334852a2c72754693ea6aa23a9dd5505b69554970a990cb5b8cb579862aaab2beaab0c51a5eaf4e91d15f2f4d56a2746650a4e96bb524e9ae74cef6459d3a3a96a650852d49ddaea48babab3a4e1b693acea984a85206a990ab396a5fb1f3218e9d2d5330971355048a8c894e8ca368eb0da0b245aafa24c9d2d592b9) (br 168 (k 8 17 0xcd255675944ee6e97a57552779d2570d494616fac49254768282840f132f4752525e9da3b2baa9654d497a3a4de57556549790f9ddb4aab1325dc941285052568ea4a34d253bd57529913a2c86996351e6fa926b0f164a597f1d3c8228d2792c43ca74d5148851f4d51e91717e6aa771d4d6fa274930bf49b4d6ab915e32cbf5b8cb5c8cb37cc72e4bf36cfe2fcb930cae27cc22bcb730cd62bcb9499374bd676549ba56b3ed431f65175ad6265e59c8f2866b850a76e62635cd3978b9a599452d41979a96e66a95e744ed4b97a6f6d0db97a6e95d553a1949bdb49336a328b7a972f4deda9d1915058997a368ee742750597e14da28457a74b33a853b6cb33fcaf2dc9595edf31c8290a2bd0549b4d6ac9) (br 100 (k 7 12 0x9126e851d49d135726faba967aeed447599be8b3a76ea49ebac4e744757d6653a3a8af40c6b6651b5356a67575c49941867715663a8d7f97a3a50e4e3fd8d9992f54d274cf135512211359cf254df45bcf248d956a16bc5cfd5359ca9d550b251a5b2b3a14692d9732cab1ac485dcc74ea972f46e9abeabb0d) (k 8 17 0x12e459a657af47d33aaaa74238d6555ae950255e8aa328da4e9aa1bd2a2f64b993724cd8daa955cea4a9126e54d6710ac6aaedb50e4e97842b1acb35e660b56ba1f3b21ecb1ae4fdcc6bc0c4dc9aaae272212b5d5f58914393a5e99d573a4bd1b22e97a365fe261a664b52164a2bac4b1b910d7ccdd45a90b25e488be64819274cea7554950d137cc87d2548ee66aa86d77722bac6b13b52fa951274bdae6d53f4d085beabb0d6748ea5e9993f93d54aaa1b25d4aa451d0fccb122fac6aca2068327d0a36d654ee6460d7fccb1ab2ee44a8d33ee26aa3337d1d5656264a99)))))))))))
(br 153
(br 88
(br 111 (k 7 13 0x5ca8d2b2fc27cadb5a969da56b30b52543d12c7543cf615e9f92659bfcd695b4c519670311727e6e21e4f9e559234a94e89f5cb2ca3a4a7f925568cb4f9359589a9fe9f2b52b93a1e54c632cd0320665c3c4eab646ab) (k 8 16 0x2dc4ed3e22ccd5ba470f19a13f21549730519a9f8158c29d0fa6aaa4cd4f854a549c9529d3355e53aac53a2e19c75254d5579162bd464253aa110e8d14743d0e3d866a1e874fd568ba4629e5e274b90ea95dbc5c8f4ab0754e973393355e15a9d2e50d46c56aad2e0931b12f84af30d1968795eb95bb4c5ba2e5593e2ad5e0ce95a1eb91265092e3ac3489c6da6bf0ab4155e9f845abcb7878952bd7e25c9789e87ae4ab13545d4d4be12a0c345792e9d69b0c355565ba468b923595865ac0c14b2fc933592124d1655a37471076315915e4ac26aa22d1b2be8e7514b56c89a428b2ad2e55712a395798ce45092609649a36973b916285562f5665bab5a6ff))
(br 83 (k 8 19 0x22c87942ab15e55cbc9348ca5c5c4f93f43c9f5dd05335562ac939d8af43cab91869a4c7b19251abc9f8bb2c284c95492f48d1705765d649369adc2361a16d720dc870bd235272cadeb094248c9335994498f67319284c34d565956bf15664893cd5474ee1e2bcbf43e4643d23354ab8289d434918775b20b2b2ada6c322e43cab484c924297c8d865b96b0321e98a4e828439ed8f15c81a1a90a346492152e7226aa293b393dac77718f15d6681e6c5fa9741356464f9234ae8e156499ab2343c91c9d139db7c5fa465793b2ad2b5996eff) (br 68 (k 7 18 0xb92aca921c21d7e2fa9e5585ca1a8525d5ed30af2e4ab69a2659952ff40c2beaa338d548a8e4f992df14689a0669b5c325565ca0611346d17a0a962aca128cbd2e4af1ee1e43e47351355595591c8455a8e9da4731658ab4dd23599fe1854b25c85698baa266acc5be9d) (br 63 (k 7 13 0x25cbf27d774ec4b93ea924490a3612f1b4368246e0a4ad3910f4b8bb4d031668693b93a2e81a262cd1345cce4eec669b7c11c7720d0d1731746da6ff1174952b56c5b22da651a0689b5c5a9928784f09f4b25c64a15a6126d340c4ae2e499fe9daccab6f9135654d2429894152d3793a37532429894189a3687d1ca0a268dced969d) (br 58 (k 7 14 0x25c8195ac327c4b99214591a6e872464393e9565abcb32d4ff1865793e52d66d70a92bd968996a6b93e59b7c2be72a494b62479248c36493290a1ad314b4ed66ad89f21c4f95259b7cbf6598617eb32ddfe6b93f17c5693aff37cb52fc0bf91d6d1b4aea646d2bbfabda630cb735e0693) (br 53 (k 8 18 0x65174bd1b545414d52d43250a6a96a32e0a214952d4d519305c689a96aa2d049097f2329305da85f993231bf4b417424d20a58dbe579174852569882ab4bd354725ad94236558faa35fa9e4f9fe2cdbe2fcad35461a555e5ad445fa067f95158d3f6f86fab4a32ada637d6a6120628e260b5a772744d0d46d574122e89a36c907b579356fc8c1929737d5656840c9d5e3da470f6581f9beab4bcaf48cb5599fe1dcbd554af2063ca12b5206c943dae16b134bd211ae4b9e44392f5792e25e4286b249969855abd2f43c51a4297c8c81b24d315687b5c87a7d869d) (br 48 (k 6 11 0x4a93e43b2cb735c17e7e1f9562ac5b7f86ba8c955fb4c164c9234695693e59b7c659be7f9aea91514fd6319dbe5b8df2fda6b50b53249dc3dae21477186976991748d9655455a473551531435be9d) (br 78 (k 8 15 0x15649a7eb7a5e87c4c55a2f1b40c0ad55992974de7e12aa5aad138793b28264c8d1710ed52468b9aa812b2909ed5e1243ece54b2a53710d4c5139d913a3c3c29956c94fb2c4fa9e5089e9195e2adaeb315659bfc9793920d2e5789c952cb4f89a8ab978979db5caf27c4aa2644d2ecb87855a7d4f2bd2f40c4be6b0f6482bd969528cac92a971ab214be46c325665865a1c9e4ac9c93d5e15e3b9af39c0939158ad1dc4392a97abd0a35cad3252e3fc5f4acd7a5b4c2834b5641eda659cd62e4d53b3fe4e2b2a5cd64625469a7687cd62649d134ed472966ac8e6224651d05514c61adf) (k 8 16 0x5054b48d0d49469ad4d5193050fa568daa286f986ad828a9aa4b96a88db4d6a1f48d12334e6a851be57c146fb5449d136fad49a2b4bd354b50af828852f4a99a9aa5a9344b7910a61a0a81892cfd7558dbe57851a0b1720b21495a62dcd35a92b495ad1179baab215d55952d1324aa3197050890513545494651b432af4d51a6b51cd940fabf4146753c772549f21d9681947172bf3fcaea573f6984ad0a4aa72d33550335d5e2b4c944c55afcaf15a6a95eb36f8a5a72d32765596689b7d6b51)))))))))
(br 88
(br 173
(br 168 (k 8 19 0x5e4a6c2448e4a8ea9b390b551505356f2478bccd51d26a4ace5854954243d1722f4b2829ca1f23aa90f868c737c9aa3a9cb0a92a850d2686a95b7923c4ad6343d1dbcb0a92a850d14355349394750f43491d54ee2568355491ce4ad1d50f42dcc69a1e4795646cab5f9be46dfe8b9394ad1d23b0f6d8a7c8d052ac5fb4c5397edb61d5ca1a3623ab70d7234bcab6992350d1b236b9b4d4648cab0d6868b2d36188db4dfe2ad176fabc28d574fdb67f8ff55a264adbe2c7232ad0561cec9d9355050d48525aa8caa768490992a84909f50d2e45c96656142419a709564592e55a4153b8794b2e4cd8e85091aaac8d3f4ec5564b2b43d1d9cb2c514d591a5648cd35d6425e63a5067303) (k 8 18 0x4fc5e8bd0324d1ea317c519dc8796a7f15f4be4658d039b96a55a9caba7e53b2c55a1eaf11e86882aa4cd65adcff1b68d9565788b3fcaf65afc55cbf6d8a2c8e06c323a1fe830eca72e43a8d41aca141a1e3a8b52c93466cd6284355f927b5286acab42e56e2e57e4bdfe7dbc82cc854548d0f4770a516da165c59ac4de7244a12a19288e95aab274a0a8a84a869aa6e97bfeaad328a5aa9a90a0a84a6a425615353595823d679c9649caaa34a125cab47592a2e4954324ab2ce53b4de1edf))
(br 178
(br 163 (k 7 15 0xa5aac81cdc4de5e8996344e4b0f26e53ad425926458d6275454dcb94b81ae1e298ce87558ab2e54ed309bc5d252ada695bfc5c9fe4752543d56af19a5a839d14b969adc2e5454dcff6987fb4db655afc92a6eb5ac6a1a7652d434ee1e8ba4234e5681b7c17f358ba0a8694f214d54152b257554364226f39435592e64a879392e63acb06f13caf6991332d258797ec3) (k 7 19 0x43d1d1214dcb3a58ac9ff4b516f7174bd6b22e9ba5f6330c97a428e90d43d214752fa5b6cb18a0c96724e5998ea429b8a197c4c9ba5f3b0b98ed0c9089aa3a55a5e63a86a2b4cb50a15f5552d66a9dc3e12cc95a1bf894c87fc956d2da92ef44d64a568d46d536726457d5cad32b2426aa8a86a3b03))
(br 183
(br 163 (k 8 17 0x11354c37a5f2340c8ea4aaf558a72ae9648c9330c4395aab0ac3b10e2b93a6b26e5ca9e562131d4d5258db4c4ac81c6c8d9ada6b70b995892aab2b9bad64ac564963635afc2ada68da56ff0bdaa72355ad603d57aae50aac5facea5b4e564ae06df2568993113f89a369ccd444c74aac250d1bf9d26e89e3d4234d1b43d132c6a79867fa27732428ea129cee44d67244a13ab27244ab284e0469a1e9ba3689e3d7a11e7314ec33fd13ab92344d1d4843ac3606db21a87a3689a569fa9a12a36e8a82aaa6ac8c829ab13988ab2fca5a828d8af46e5705908af334b0a42a921aaad6482ae64a4851b12143d1b21f9d3c873791646999a51a245fa1ea915e4e9beb99a91743d1348e72cb) (br 129 (k 4 7 0x48d4d3554145d211ab1d) (br 101 (k 7 15 0x14134d371174dd41a284a8fa86c24b99a8af1cd4152d3f46c9d6a8b992cac909374fe12ccad2b1a97550832543d91a268bce412ab729da6508a75591aad2aab495b050a728d6337c9d919b66196e4ad1ba092546e0b0f) (br 87 (k 5 11 0x6b625574c573958f6d30bf31e46908c78e8c741aac3d86393a86b4cbf95956c3117475a71b) (br 171 (k 6 13 0xd32cc53cdf34d0f918ffa1a26db62d6b09cb1cdf91a1e9b93789aac226a191aa68ea2e36d272b12b5f9ff1b) (k 8 19 0x44d2525afe2d546a9ce5890aa8e96aa6932048322cde41745204892536fea9c248914ea9a465591e598a9b4cb328c935b98624cb525d235f889b6cab246936f83fa8b2b52c4d656bfaaaab63863a366f97f2b34cbfd55fe18689d4c8dc5cff1f85395649b7cff30c7fadc4e5a6bf14595a72c743c9b7304b5fd538496337d4d2aa8e95a6fa4ee669089a85b619aa155ad63fe367724a0489234e12448699be7fcad4b282a69fe89a2e49b6d1bb9a146da568d92bcaaa64ac9336cab1b71bb98a15acab46cee1b68da850b8f))))))
(br 188
(br 163 (k 8 14 0xa98af4e8ae4ad722072b9b867142a725c5cabd562da2e73aaf40d578db4c2bd7212e6e2ba36bf08d957375fca744d4252c5fd8d3f34d7a5fca716b13ab82ad148514eb581b6c9fa568d8aaaf55744c49c5d1b6995eff0286f6ab1ae46a5a2e0af55daaaa96a9a942ab15e50a8e5624d5729d6d127376d86ac8d2b43d1d45e06df2562ab414fd2b86a9a145428aa3aa0a6ac8c8293a6ac4e6226282aa4b98e895aaaa0c14853564252d0f21e5ce7f132972b0a09f70256a1a5873b1b9a88ed1443e26a5cd672cb) (k 8 18 0xd544cd5054249aa3aa6ce471db5538a748f2229aa2cad3943e6e4246688a5acd4754158589850a9c87cdc82b0b133497244c6da4d1b3b85f49d9aa0b1316e5f986699be9342dccbfa6e53937256a72e6e78f123564ffbdad630d135592316b136d9813347f8d92345e57571565b97e131428da3a99a5acac7b2ada6214973363624ca761abc2e4550f2208ba2aa74cd13aad9a8553368a514bead222543355544acad5c5559aa429cc5c554df3cab24d5129cd050a2b4428faa12349d3a8a1604af275aa0856f99a890e4591314faaa879e60acb21a48517c2aea142c737dab03))
(br 193
(br 163 (k 8 17 0x43c212b49a676268972d49d509374989730ca75e8b581b6d052fc4ead69b87f1bd0f2bd562ad72475594956d8db4c6da36578971bc7f21ca1a4caf2ad1b69bfc277254250f48d17485b614edb2ac6b6989fa96ab36e564e52128606df24a4aa9a909aa5356d5d5896c5815c491c8561243b92c399548aacd489a473112398aab21b48aac94429ab0dac8b0cd51d5b5251464e95e81cc50d5c859efa46a8250a54551d49dac2a9a6e7f97325276a5cd672cb) (br 129 (k 3 5 0x117614755d4d5) (br 101 (k 6 13 0x4a8932548437ccd2266a82a9a4ae42a0da455d539aa4aa7a9a21f354954d9b90f9f8aada4a354d1d536770913e8795b590d53c87a2751a6fb02b911d235412e64a585412b57d9ab0a49446c8eab39) (br 87 (k 4 5 0x8db1cdf2d655a36d31a6c3) (k 8 19 0x92a1a04c2459265994e48296aa354c34e969c9be417020959aa3aa6c246fa659930aaace569508df274c31a661a6ec7a426fa4c2a52d1b43cc3118639a74b37c92ce41eb346237c92ce4cd26dcc37c53696c09be93b99726927237cc71bea321ed330ee6850890bc7f26e86a9c4f94e4d2126924db6c5ad6334df1069355a375712355a5e95a2628c7f23ca76d8db44c935b9667f90f44d2b475be2c70f415873b)))))
(br 198
(br 163 (k 8 16 0x16d2545a93f43c7f23d569715650a7c55a1aa720a2370f414a14fa4628d4ecb09f8791b2860aaf0cd65adc5aa0a57bfc6d9565793f43caf65afc25690c8d5652c6b4ed17498ab97b530955ea4a50926ab274ff6d8ab2850543c4155723659234ad1748606df16d57e72ac89ada53942559a992b25753cc8b9a07312b355be855ce559b09351e5592653a22731495fe8d8c9a1e8ea4a95cc422cabc9a86471647d5cb4c8797e43cbf65857aac9d2e51b699855d606c3) (k 8 17 0xdb1be669139c8a9cd54d624994e702a119aa698555672cb1fe6d8cd415973b30a6ac0cbf8994aa266164a302d331cdf28c91b0d5e4d51d495314e53f658b336cc3246cb9d975356066b2361ff2b46c84a964ca73815095728d0a2dcdb5dd5954d4d474ff4159616a55b6ca32ccb731ccb9d91b578d581895b02a129a8e9fe82b2caf1973b40f2e7f06f8fe578f49d4a88da4ad325c41afc8d428df6a8a6ce5695a8992b51d82a4c92aaa828852b4921aca12cf6a254b54173231cb336d1e4e55923cad24355646fa5a6c25cd3b2969f99acb2bdfe2161a2cccb6a9725d606a7))
(br 203
(br 163 (k 8 16 0x43d230b92765612653ae5532751643c9d35884c75130df2343d568db4c35aae2e516bf16334d57499635353727542264a9425599d84feb234a12b4a5c7f26e5aa9cbf5e91321f0d4851d81b6c2fd7b58d376da36578932bcab46da6ff29635a865194b55ca150d0f5586b36c2f6a6c7ae6ab926ab918ab55e56578514b598a6f2343d2b4851781b7c2ae4ac2905b692323a91e156d11a5668282c949190592ada1124a90a369aa5691a7623b388e8ab46cb992d9c5cdcd7f4ad371a88d59cb223b615b4fa242a95a4a0a7e9dd66aa0ab3fd3792b0b395a542485592e61acb) (br 129 (k 4 10 0x12b655754bcd545d41484bac74c28eb39) (br 101 (k 6 16 0x4842faa6aeb0d6744997f25615421a72b27d0f3c93f52ca35fd3baac259912b46e6a82a42a0da487d643c91ab4ae49aa56284a091b6792aab39) (k 8 19 0x4bc96bf946a9c2459265991a689a564de4b390d3a592e34e7227dbe414959a67fc2492a6486e649aa62a0da4aace54237d09665694e4a58e66fa729318849a1ed32acb32fcdf23a8bb6c63a1ec33fc7e62492c25694e4a59be34e729326dcc53612d4932cc884ad363534a592e6fa4ee65c9a49c969425392465f9867f9a66fa4ee685163c0a3649e3c48e124cb32b4a7236d4e6045aa5c4fb7d394987337d393349a54c35283691be932e4d24ad1b1a6c32469a9fedb42d5c25f2b6992b50d8625ccd8dabc48d1d45d1b2eaaca7266a0ac344cb363909565b73b))))
(br 208 (k 8 18 0x32d3b24a579969dc2503664cc90a9da0699207690fa6a89b8ffaba848daae51a1454e6aa6a3acb2bd3b84b3255c854ecaf40db96a5322ab3541521b488d5a572ac9fcc0a064d4d5496565a6aa284b54153e2350556999555058ea4c8192e6692a6a91d615255b41d542b891ab6c3612cc921434569aa3b91a51e25b96a53210faacd50512faac86d223569ac92527d1d2b4d55ca9c494cd1266286a42227317250d495814d4aab132112398dc4aab0ab6a1ab8ee5a94c84c585bea4286ac3996a43cee4dca6ac094410b311f5a64ea3469996c0a43055c887aaa82a1b99263716e581262c0e244369ae4b72aac85522eaa6a8a8d263a52969fd56b226f21226879174bd2b43eab35b4819a79234b5478ff4eece51543254361347) (br 213 (br 163 (k 8 16 0x2270f48c2552557d55558ab2751b5a9039b88d8551d49581aae8f2365f9194155c84af61edb152bf50c14254eaebf1bc95a6eaf3990925e5799cad14f0f559614963615f392653a2ac98a068b4ac5946c9aa0b431f572d30a75a9569b97e5792515f2145d1b69bfc82a42bd9212af4ba9a2e58c90d4d3b0a7509095e90b236d83597ebd24ca12bda634e56475212d2b55d475214d581b7c66a62909895c4b1af69fa8abacc4aabb2e4c848ea43b911398b12c0ae248ec399548aacd523087a7f35898d591cc4227355d662aac86d21234ad0aa59be81cc46f95e5926a7d4357230a50a54551d4a5a4725142b3a63454d672cb) (br 53 (k 7 14 0x22433532b493f50d45849539cdcc1bea1848b24c8ff9c9346f92e24adf53487509a49c97f44d25509dc349124cb323fe7285097cada65593961a36af1b6599fe5796e4258e61cec8790f5153f506d22a67fcd5458491748e72cb21a8ea7303) (k 8 17 0x6fad2334df84a72a10db9ce043db0251a1495a1e8da123fd729cb2c8dabc6d98f3b23a5ca73030bf4299a414fa4a9aa892561a4494f95a474ad4c8b24744ba0c9f14246ab61224b4b26f139c86a9e48d5c89f4ad712b48e95a991bf092e492a6b3926881cacdf4749f44a4c4ad1b5090a3559657a764e6062e4970b9425969dd2c8e93edf0cb4ee966da273940d262f12b36d57508a3428ab2ccb731e76578db819965546db02a5a072b0df84c743c91ab930a52e4a9aaab394990c5595795a3636c7b46ca34292b53d1b65a768189f15a850f44c97381172610dbc9a5c848b24ca3a4fb7c899a73940d265712a6a8890d4a3312b494d84a7373508d51aa4aa84d22ac7b36cee1866ddcd0a36d2bc792b36d1350eae2ac6aaccb736c2ad0f63b0e765790f1676907550a1a59c2455ce596254752d3455d606a7))) (br 163 (br 101 (k 8 16 0x151604493345195e2499b31484b0aeac092553712b885fa0b635d662555d97264247521dc88ea8a91a273126389605711455563a86d8732a908daae87d85559a89ac4c6ac8e6226abacc4a7d5643692aaba93129755929314fd41263259089dc3cab2fe1b5927691842a8a6a8f4511e5052366226a6a90a8291b314942210a828f246cc5251a88d2bcb2474d54d4df274fa86ae48b846ad3852852a22921474aa3a86995eab3fd3711ab9928a159d31a289fc4d4b4ee6b39) (k 8 18 0x97a270f0fe37a1e5794b22d2b4e85ea068b262a195e3b4ad7252e6e29c5c99d55e131d12b40d5e6710e3587653c3c1a92e50ab556625595b5252de36d315e24d2b2bc3b5c94b9b8a149636bf27eb19a621b6321ec7a37375349d5085f8ee4788de2d2e730dc478ee53b0c5593a8dc4eae10aa3334ab0508eea3c59a6a785f2558689a5c479fcb1aae9fa9cbf5e8a6ac74b11b47afea7c8c4d636b1cdc89c3e76131a296b2321ea0c4d1746d1d4845668aba8eb0d81b6c52db6b194b9fa568d95e17a975cc92d5c92a4c92a86ab286af46da6ff256a5819d5f235593b45d2616a42cec485754253f5597e27546bd163426464e4bf4264a8ba8492a128ba42936d8438d65197ebd24c7fa2ea1256af698a290a3a96b311459c9731d4ad1748606df)) (br 83 (k 8 17 0x226775fc4296aa312a6a88ba83692345aa8d4214266da4615fcb9349133b8d337ca6a850b7321237cb31356f966a1b9e745cd5623b236d84e6e6a195e3c5992b69a2e1ed8623d0d6dd5c37e467fa2631d46355665b9372d4a36d855a1ec761cec6197e22e97cada67fabc6f9a6878e63582346a2c9432324c9f45d8e48d0518ebf7f8ad25556235051d5668694b6ab2c5a5175668a2732344d1748495c2aeb03) (k 8 14 0x59a263fe36275b64ad1baba844f9b655a9a4e63a7fa0acb1b677166565962cdb73b236af28ac29ab0323a568df40ed23032b8497244e7237cb5a4a95d5d3f46c1ab9d65a0a36e774b40c5e29681cac95ab5711731d30a5aa4a9ace49a2072b12a82c751212a8296a6a9cc418ce4f95a8515a9712bb98acb1c9d28d969dd2c56a3adf24acaafa9aa9a48d7dc2aab3930aba9ab03e9a4c4aa264fd9634ca332d1b578cb36e768191b48d4f0ffa58ad4292e275632ce7250cdb44dbf731beaf21244cdb9cab38123691a573b30abaa8a6ac0d266b))))))))))))
(br 127 (k 4 10 0x12645ac69fa86db2fcaf32d13) (br 109 (k 8 16 0x11d5dd6a6599261d4492d94890d35058654992147233257a5ba3c8ea569298549542426aa48e622dcbd47844b4d0540d1425d4b648959188189a42b0c7769884d55434c4a15a94b18642b4d23d38435dd092173252d2334f164d5134ad312068bc8ec212f5e9872334e8a9d2969f9a613adf4fc8b40c7f4384eb7d3f40c8b1fc6e21c8b1432340cbe37c6fa5e371fcd327290a5f031a69288c8197eee12f4323b034bd2bcf8a1c75234ae7640e26ab11e9792358dbe37e962774b44d2e1dc932c7496992329eb1cbd3b44d1781cdc58d464ac21d63abc8d356f85668aaac8e070d) (k 8 19 0x4ed5b0a8cbe472b08d2553a4892eab105324973349d568a340d2343c8b25ccd5e889a4b0f21f23618d5246c320a87578899fc91c0c919234353a9755b2cb5103659165196ab71164b946354c957afd4312623d375148ba744e94b4bd132049d50a8622499204b92ca624b9584e835224b22bf1624249b0caf478cd4be8620723486632b1d9551268f286b65947510552ede8f25cb2a07451865aa74d650c23a44c3d21a1a46772624750f486aaa191f0328447a4d562d29cab34517e8795e43caf40d4298cdc469124a88d2266250aac55a468b95e9d6589332cbf2249745b4ca594b15cd395921116d1a57236591d4350f15158e9666b06ac8af23818cb9d85dc87919069faf53b27ea134ccb23a8694b958b552e4303559434ec319172326e98a762ad458ec0d264ad3edf))))))))
  · exact (br 138
(br 156
(br 180
(k 8 19 0x3a9066b992df2830307f5499b0f29eab867c3c65b7f5635cdf32d76bdaca43cab25cc950606671765519663ace6da5ea384c95250aec7f2c475172549f49aa561e5a8b52a4aba0761a0865a6aff30d0b35e960c75d8c249a14754f59261cd7126df32c6fb6f9e8b19eb78ff4dccb35d8e36cd7878588f264a853b24cb9a16cb6f887b5c4f9666dbfccb296b794632e1ecf0b3325429d92665b7f5643cc91fe63d5c934ec43cc96f9fea112a3f9566db2f9e9d0ff35ca132d76519315cd6524ccb6f94181d8c95a6a10fada96a7e15319d8b51d53b53d4d4ad412823fca731e9f2f81897e16ca12f4750c2adfe87e2d96d3)
(br 160
(br 146 (k 6 12 0x10f31ab28bf2eca9428a93a92a27f655abfc55d8f595ff6114250d624a9522649566953544d34fd6ac727e878454a96aab21ea3956bd) (br 206 (k 6 12 0x97aaec72ac8799ea7d4c24d8daba064cd2f50d67b2996ff0cb40cdb8797e40c32d034ec3cc7679ae6f881ccd5348dfe31cff27533aba9f61) (br 212 (k 7 12 0xc4e3d815cc4e8e4b9aa481ae7610c7354549329d0498fca11acf24e90ab5bced4559fe50dad6966e639355486b695354c8b3ccd1d2a4b9cd6c2952cec7a7e90a6a1665bb7ccd95249b6cc32ff566642d4f22d4b254de46a59c58d96636aeb2de6fe65) (br 218 (k 6 10 0x695352ccd759c1aea1b991d4dd334be0653d374cd965fdab0bbd5df5536948183aa98db1ae54a9a678dabde53b) (k 8 19 0x5456b3026b155895cc81ae761196b98ff333716357b59e665c5b96663a654ada7f655ce6a24690e558162448f2ac0b131d2c3a52e29fa43650cb6074b351424293f488b254e36f27d173beb324e8aba5eab4dcff17a5aa6ad2a74f26b5a54d532549331965eaae81a3bbd13fdeae2292a5996e499e941ffab65ae6dccd6c21e54d31b35e0a54585be5f9866d899df58d37accb731d4d448d2153efa2863ac0b125454f5975a5974a625ada698f605739a93fc6de4a6ac2d2a6ac6f34ee103dedf5656e5991fe638b56fde46a2cba563599097624c365b1e6958dab93761d3f58ecb79bf8659b78d6b5a531accb72bcc74c6c854d4d6a665)))))
(br 145 (k 7 16 0x2ec13241b1eae5da765e8bb65bfc4d4a6aa72f43d374fd421f45aacd43153419321aa86ae1068eac39d23a9516a64e1436907255e850a1e4bedc4126e87e2d1d325965b54356d4d49676df30c9ba5e9ea86a6a8e59d354ca3a2c47b286a395d1d6590f37cff496762fcb74757ad309bb7cbf43d7ab98b6429969db6c1be793259650d6749676cf) (br 155 (k 6 14 0x15363ec2abad7314f56d59533534192df35d26698df34cc9658c9254b55e9431d27e33e3a6ba6635e570b2167f98e2f2abad4c94c50a1e46dad4c981881acf6d474a3aa76550985254a14c57b2f) (br 135 (br 157 (k 5 9 0x5954b55d5b53d514bc1ab035c4db8e94f52d7b9994f95db456ee2546fb31) (br 154 (k 6 11 0x1e49faa4996e4c9059316b2d0efa5854f52f4a64b2c51cb7b0961594cb7f9436f9aea10bcb2767c2a866b942e6965d48a5acaa9de73abd) (br 151 (k 5 9 0xb3adaada63470cea84c9616065b52bb2d4461dfe5cadf5710a59e065e94353) (br 149 (k 0 0 0x0) (k 6 19 0xa150c81cc533059e8e9f947a8aaea78cfa18ea6adf42e4cba519e6dad42e53ac98184edf4c96597a1876b3249f5dcb751d431d17a0c72def2b8aa2ce97d2dcb5b0c0ca1af45ba863b53))))) (k 7 15 0x16f28e639b73f2fd4f37c20d8f2f09d996c76999e4fe0626292cec56e3a92a4281ae347151b9a86bccd50b6b8d732d0333ece42e9e17ed732eae2ca85db53d5e45eaae9088a6aaa6858b59dcc4b29a353e76c7af681ccc5e932bca7665cd5ff4b))))))
(br 152
(br 92 (k 8 17 0x3fd2516f24d43beb0a1266aa6ab53325a9ab7daea7aba84e96b7d114d536a0875a716eac6cd6d21ae69da57582ceca3a1e2a4b56b93a6198e2fdbf5732654863e1ea59569b93b7d114b59daa610f34f2b692d65e21e55df5a52d54b8e94747420e8e97aa63e96b692d37516b3d82c0c1530520a952b89ada442e8eb5a6b05256ea999052a5a58e895368790af054cc6d4290f2aca36a93acb10f2fdbe12a796982a585751483cd85752893abd) (br 84 (k 8 12 0x36cd726e22c9d4fe1e4d51d26f6d5a56a82cec9d90a5f9665b8c32ac5da4c9f2d2cccedaea110a50843aec9d96eb3214936b8ab25d0f2fd8624d471565a97e82bfd8e2d5051346ba4db7572d28293f30e2867e4593b0f17e8793abb17e55a7dfe19eab3fc27682b4c3c1f45d29c891b682bf26ea99167fc15b63fcbf2ad0585b2c176cf4bc5dbfd5635cc74bd6a5856f13fa0a7697bfc656829d13ac7878a3bfd5331e0a36cc735e6f03) (br 76 (k 8 15 0x5d92edf1695ccaecdc65978879a74b56d5d58caeab6b1aee82a990f52ca3d063a2c75154c699b74747575169caaeb414f60b0318e4b8ff2acc7698bb2fdbe61897aa64de8e8eb1cff30cdf818c737c5dbff1ea117d879855d55d4766e544a354dad675855d60a15b576fb0f52c086fa0875ad321e95a8f052b6a9a9771b495d5c4aec3d1da0947474b4b4d4b2d30f11d4d6a2a3a7aa5c14b4d07725a5715455d4958519e519be951d44dd0fb4a829d35752504bea82d31768ea570526e6ac3f133b0b4c14bf43dbe414bf5c44ed1d0f7f8cd275b757) (br 180 (k 8 17 0x285a64b9beb1204651b47533446c65229023aa549daae4ed036d92b208813ff6ec5abeb50c32ccb59d9421630f4ac9f6594121f71ab8b53aa742ea0a2578b20d5f428da3a99a6a83a9f5956b4699af352777d334d55090324ccb57c3998e8518e4d4a88555ccb2cd3a890a1ab837f0eaedbd43616762d6060ea9d255960b18199695354599969d13a66a8512290416dac2ac5123e8ea285aa2acc718ea1668a1214cb2cc37ccf589663a9e53a55d031058b57d6a490f20684a3098b1a68357d0a214ba2a8829f4da3a887a0ac7162df276ceae665b4d2a6a8791a63ccd45d0ba950fa753554225e95a8e9e9ab3b1a6a125f031ae6d9bedbd5c459a655ec695e2c69a36abd7d6a69) (k 8 18 0x34d0f545055045b97e5898ea0a54909f4d512a26b3424cbfbea4ac297db0aeaa0af45097a2f497a6a8ea8465416a25f49d2f4c25f6423fcd730c3fcd75a92e669124ed5c851465393a275566696646cab415870316e5f98669a8436d4b42e6e28d562eb411a73530b1d4e92f42d5327dfebd13a274ff4161e95b2cf228cd31b4753345f8753554290a2412b65aac65accf29d19d1465ba55853c90bbeaf47214281ad48530c8930ace879615fe6aaf4b214e55c0c850ff35d6a4292f571a655a84cb30c559febd17a50a24d379)))))
(br 144
(k 8 16 0x1e5a513d7f94767a7f412f24c9737d1fe2ecb92f5ae93dcc93a83690bd6b8bd7f99e81d7c7f8bd6b98e818db18e5eb5c4eaecbcb0ab2abab6c75474bcdc819fe504ff42dae67a964ec9340cc726aa3cdc665ae5dac6a383341b487fb16b7a6e55b5cbb33cc7548ff2147724d0331cdf5cad46b96d1ff790b942b5cb3b281e52642bfcdb37c6dc76ae1f53750d4b65979494b95eafc33db65e4992e52b1aa912edbe2c64e956bb7fc8c6ba9aa3a568e895334b5274a1a645aae6762e4cd275961fe5593b79675252e57ad306fceccf3c92212f3b3a9432cd26504756160636b6736ad750c7fe74652769aacb851fe9bdb431d65a0c950a34c4d76ace8553290b4d70a4deda24e7ad727e40d9e93d0c40ccb7f9ad3a3fc6f9ffb5674afa96a0c957ac9)
(br 176
(br 180 (k 7 14 0x3161e8eb354f44adae28ed737d0f14754e6a8dbfd43731a6679fe6d85b8ea42a849d12eb92a5761757f99e6fcd52736d3e28e15d75a1cd551878c72fd4f49d0f24685b7cdb95b2c236aec9d23a0a569ed5d03) (br 92 (k 6 15 0x644b54141f4852549d6ba4c6b9bf5729a92824b32a6aa2549f485277222a2953549dbe81666a92c3cf212b354f5754760acb091b7c5192ad3274f21e5354974a4d523beaf44ce3b03) (br 84 (k 7 13 0x5fa6f416444fdfeb51565aa4693126495fe859b624e92a6e87a474142d5c5f94725d252d651a3773127a0a7a92d5dae21e9fa6e92a37413fd2353732a11374d68e91a3a9290f1772346c50a7a59c95fe4dc55c9cff1413ea86bf48c2ac9d4de8215767a3aaf0f6d8bf48e16cb07f8ee519653554d5d59f4199a7a8ea5703) (br 188 (k 8 19 0x5ccbd35e6a8ea8465afeaba066523a9a99b05165134090f68213503214ca214cd354752f41e97a0950a459909aa4685a9a8e974bd508a38109d2d51d41573498755cc5d50843c856da167f9866bd05514f6ae19a6fa44753548508a3aa5448d51879be9d65813abeaeb0fa0abaa6ccd2b2571d8184e9aadf2fc85c9cff1fed70d56f9ae7fe75855e9e423635a4565a0a0a275420b749ad48921487a6a91a3a9d20665a544ea84f21911d50afa287020c9aa3693a5e881acb4113aa14890328459b7c2254281b4c750cb51b5435d2333d669d0cf4ad2647606b5123a68ff9a8d78eaf4f2390932846bd5d035a986284cd4487f8b56ab0a795e96419aa1a880ca8451c097a2acbd488b736cd328ca72accf15669942cd32cc31567f9aac2af4f269) (k 5 7 0x2c4952f45e9ac589f465a066a97ab30b34897ad7)))))
(br 180
(k 8 16 0x14f0a6d1ca1c3cc981887993035c54254d6b56d4f5c67614fc2c0d535c6cb2f25f3d18954c87ac6a39930327ac2aa6a7cec62cd7c2a9f6597cdc51eae9ba7ab9a772325e9d83eced4d42eca52f3a2fcb735cdf53d0f4beda4dd232072f9e92fbccac54e6eb3a1ea393743d47658bcdcf7235b6f1727d135854f6764dd73616cb3516753573664b9aeaa6ded8f54d421524eaecc9659274dcd74bd1bab8a5ae6adcd6ca28665565b1b1e31e1e64cbcd781864923b994f57d239d9977124e142d78d9a75d28e635ad5d579b994765cd41777197a8e6ba6f039e8a1aa2adcd5571976725f03d4967594b3cbcab9966daf72313b63d579798b356466d91bbd8b1a8e3ccbcd781cf73b41)
(br 184
(k 8 19 0x13b5cd0f2e69faca87c9448c5ce6b0f52cf24acb9a37356642d1e92f4d4cb796244fd35bcdf50517e6b892aec7550850926ab0ce49aec91a56a74e897a6b854957ac915d63732666ce4ed23666b648e9e53d89dc8851b4d537a4cecad2a6a65d48db1fe63a36851d495928cb40e7a274d5214751b43509d7f98e35e366a904274cd2546d174821915645a366aa449e8fa3a9aa354755090a30d3a4a8d55e9e46592632c8ec0c933eaa21aea915269a743d15551065423889d48891669574a8e440c853555221e5f98e6fb55425e966f228495214618ff54c9fb1d525ede454cf4d21a6a159cb32ae50aca18f2f46d1d81de481a7650cf53235c4fd524cb1c8dd4c5d8cf5fbfc0d779284d76755219e655fc359ae50aa248de44d6f39d53cce4993b9ea74a9a365faf59341)
(br 188
(br 168 (br 129 (k 5 14 0x6399e5c8b78792230ccfbf8cfb190f246d62edb653541415932f1926dc754b0b73265f2b) (br 101 (k 5 9 0x53d5750c87aff3f1733d2ea6d8c92ee473726f1b10b2dd0f369b72b1355ca571d) (br 171 (k 5 9 0x1855bece9faa72f2c72325e6bc742dedf91a1f2b) (k 7 19 0xd758d1b4752b1355354160d7748e6eb9953334a0a244fdcc9d6fa16265737f85519475215736b8b6a7a9930c4ca14752d4b237cd72dcc32d4d226adf35d7321e7f9566b9869d6493d30cf23fc5cd3ac91e73aa1064cd449cdd41da94f39b372470f3fcd7b986b8d3732e52a32573c2895a5e539ae9d3fc8e89d97ae73abd)))) (br 84 (k 6 9 0x6dd5c59daea113743db68593546dfecb2ce9f8974fe6e4dda762e4e1ac9730e6a24e6b4fcc3268c74d527ced9458d0f979ae3553799a3b03) (br 60 (k 6 12 0x29cab284d7214c33245fe7e30ea637ecf571379f885326ce9390f3266aced944ccdb4fa1e0f46964b2c2beba99661c3cc9998c997a3b031b59b93a35ccb6a9533573a4dc9d2ad2abd) (k 8 19 0x27a2fcab4a93a892064990a1964990a5d1544d0246590a819943d13a6f99a429aa3a97a0d43d2f412a144a445597e4e9aa1697a4cb1a3888ea65422883f46c6b265221912628832658d330cab4e96a508b3274ab2ec3d264b5488e421461b5522508325e96a59122690fa16b3a1f76abe93a9e92a31132288b2594cd06d10a84bd1035d92a4fafe87a3a9917a5a9a4590c899a3b030c73ed94639913d4496a4c8932fcbe9ff9d01424d6a5f90a6526e8d9fe50c934e8722fd432e9353d48849a448d96a63a14bd04da18824c899105269d4f462035a850a5a93228642a84934e8c732c9))))
(br 168 (k 8 17 0x9792b050a3428ea5899a6157b911ae95cf4a0967251532ce0abe97d4150f3fd42ce91db298b676e61feb9a82a15950f92a06c484eda197a46c4903d492b05c28bb4ae7a990cbb39266b8755084d4ce92a8497a4a8dd0c935d83aa857e619031aeb38ce40c5b4fd53a192635d99c2a7aab12640e8650d85b3aec6394ea193e6bb0d3a59812a873b1464da14639665ba4d6a26bb5316599ae3b1ae932fd431ff9d25e655ad918d70166b851fe8dc957ac914d4e96a24c50d6764b329d07a4e992853282c9e41e7731d0f23d2d5993e8be9e429276ab926b525e918b39a92f48f12c9c2887a373b48c91cbc6597a3ecd49fafa9ae176a247b510f4e9949a89ab265e91e142749a4bd23c2af42ac93c59064ea3ab525752192d4cd51d48d4750cb38c8d0d5b87a472fce87920485154651b4952d64a48cd31b49d2aeb53267ab9) (k 7 15 0x17d6955d5d45749abd2c432c6ba1f3baeb1a276659ab5dc49374beca5d5656346bac6bfe269a27e9ad949fb4b8973413b6ba146d3576b5dd4aa44fd67a689ba36a912655986538c346d529d1d424c7e35a36b53297516a54d9d35da84edd57dce842b4b4d2f59d5d712c91fe2af7d5967e324a9626ce17ac963464aa5b916789a9c949ab1a5eca6dfd8d51caea065a92ad7327133d)))))))))
(br 103
(br 129
(br 135 (k 8 19 0xf22d4953553aa8d04b69fea8d1c6acec13b4ed1d4b56e7227692baac6a882d53b3954575a09393567e1ab41594b2ce55199c74a89795b5494fc9d4cd519c95da0cbc5b8d599a3b05059d4750ecab4d85055d682a4c9c4e91d5ad592352f5a5412fa31d69a0dd52a2574a34b475470a25f85428588ea794fd630f25ca756a2827952d7558d3f15b5182cc4b0aa2b4ab22873b54d3f4e531565492cb414bd6a6155959450cc7b2d04a1cbd0a20498aacb931e0a6d4655b5af6749cd0dab2d) (br 130 (k 7 16 0x9fd256328e176ff35666b0aa74127e99cf4a0a231b16e53ac218f654cc63cf68288c9c588ad2a48d245494f4892c55159965225512c6ce1776150549546864fdaf2d064d457197a7ea08b999c74568a0dd463d8d51a39ae2a48525ca39f9be5d5694fd517f8a4b1d532e65f31) (br 100 (k 7 15 0x1494bc4ec85112224b5594e4c224e8e8c2ba9e5634fcb6cb6ca1834cc8f2d5cd8b15b4152ca08873d9f4d74e939476f2b50a35b93a4442770b2d5c888a829d569521ff651ae88a74895e74a4b527ca8a346c615e56a852ea42b2ab2899a5e8dd2622595955cd4b5f67275) (br 150 (k 7 13 0x1aeb91728d54c46b1c46ab3615b49faac4451d5071a5bcb91e5594e53a4e5624e45cab3672ccd7b284fd17b0a4298ae559526662828de4cb72b33b9ead48ba9a97a22244ad50d615b47d35eca2e533594612c56a850835193a48832a669ed054d4bd3b4692f4fd56d5) (k 8 17 0xa31e49d27a67a3a722826d62d2f8e95a48b0a9528e0faa1acf474bd3fa0b548d9fe9c8a3c6d394fc9d4b9594e549419394fcad4755628f3145c2dec72128f1b15651eeadecce9645cbad1d634fd1b23a46d5225f1b4fe924c53dac89d4fe7341cd91d1639ea3b41c89215854913d99ce53f1fe9da8f3146ca3c748e93f475520a298d1cdb5ae924f53f4c6b22dab0b2aaeaca512ba359cd070e1873554d99ce47fa8f3127ea7a924c6b2333334fe7341be93f4f53146c9ca3a98d06e645c2aa922773d56e369f88dcf4923ca7341b48b193b2113aa9c9d3f46d1d23b114bebeb5)))))
(br 135
(br 101
(br 78 (br 161 (k 5 9 0x28f7107c4ba7f8b48e6a6aaac28a82328c32e4f295) (br 152 (k 4 7 0x14451d57414b451d519a90a3a9e48d) (br 188 (k 5 10 0xb78c9144fa5054b51e4e8dcd4ff48c9aaa2a4c24a4aa31d) (br 197 (k 6 10 0x48d1d61c7f25412ea3cd66651e4e919235b6124e4c98e9f45d447592a09f6922a23f957354772235) (br 179 (br 26 (k 3 4 0x4251d1ff4923b85) (k 6 19 0x272c3ac6a4aa2d0d856f9aaea6accc267616166aa8cfd4b0b0d94d5a0adf2751ca0a92a8c74ff28f23)) (k 4 7 0x28284afe32693354e52d)))))) (k 8 17 0x8d55a362c5ab411924f11264db4a7296a19fe918c99d84b692aea97054951d4d53b99827d72235567f99c469367328d3726a989e45266a8ea4b1ba38449464d91aab354ffb2aa42acd5338624963684a5a254d526a91903274dc5fa6e4729d469126e46cab4f90212a92992ab29cc3b382d91a9292a8904fc6d3f9ade415b35415258d9d4848ea56d95529713626c973b846ae4d513549636a8d1d270ff374f95149d2d426f65449bcb509b3aec6d8e62ecca2b52329d02137354ed235c9fedf))
(br 150 (k 8 17 0x1b514654c1455194c2a6a51a148d2b6a1a62d52869da4654d67292c8ac3439aa62ba8a929cc36a86da62776b4a1ace98d7d6a9d2c6afaa64c53f4ecb4d0eb6b1089276929ba769f84493b49a19234ee63a12beac89394f35a49232a6a18fa98a7e6dd051d2ea6aced49ade3426a42d855fa19434c53f13f50732beaa6c790b6736eb78310516ed5a08649af612ce6bd266a9b86bd85319f9359d85ae6b61a1cccb8abea9afa9d949564c982899a866bcbca1a6323504a1a62c2a92ad928db21469614afdec57e0a8ed256a13329e92bfac29bb5daf2f6559b6b5d9e6b511766d8ab186569925aa749fcdcb6b55ae354639ab672c8a9cd5515053f4ecd62a36156ca9d9c3253931ec3412a2a0ed4b3a6ea9db49cab69daa3852b6c8b0ab4f04fa2136726e9dae2a9db4a0ab7a961525d7864d855123a4ca4b395a68765) (br 157 (br 52 (k 4 6 0x5a9ab3116a8eacb4950509) (k 7 19 0x50cd71ae6aa7284985356629aaec99854ad4753558f10cb1174415d9ec2dd3750d31559cc649ac2c4ad425768326a8ea8235935988bb2ddaedb2629b2664ce6a0c38dcd53fa4a825454728f35354b59883eaa69bcd54984a149892f5051d30a6aa6b314e8d5cc9319f91d4cd478d9498493423a84a6ac70eac290a5a66a974dcfa4d53729f5e193356b9752b69fb545bed2becd6625b)) (br 59 (k 7 17 0x324a720cb713adb2a2a0a1282a4abb18e4f95a275725b8255258daa4674248d1fcad25c234ce8da12b50656492a5aa755613aab41822933178e24d5314bd739bc6c26ea24323a1ec919aa829d04ed65472de5e9ba722369ba667b2466b095d82ac81339518da12b50ce84b7c4c5764d9564c5095aa75b749) (br 164 (k 8 19 0x24b2f27e4bcce8dc14988b931d659f91b5ce5e46d654fe6f1d112b2d042b65f0909f5d8836d93612c631ac8336c8d902915b44d53b4129c5dbff5657c35d314ea129fa372f25e8da4ab6d4d4726692a6305262ffb985d987350b944af2b2c14ffc7a14618c336e7e28ca92ecc78d8c736cc33389bd4d47848a09ff4b1ed5b0c72a489275471b13e4eb6c4ea128daed0a23125829515952f4fca8cc4b2cde3aa09058486d882af987516349aa0b79212611766396a750c99aaca9d428c4619b64bd334c5258d9314dea228cc79f8ad8493709bd466a92a631b4fc6715b091729d428fc4dc36c9f4bcc39aa4b4731e362d4db9f8ce22565206121aec92353a16a63cfc41556619b6670b592a0b1b424d24d20a3aa4a26aa0a12829f49aa12a0a0b791b62a576d71465dcc50a5b) (k 6 15 0x4fcc3aee9fb0261d3f6d6f2b8ad2ceb0b3513f9ad8430ab4cbe6b510c92ecdb51cff4e86ba765e33985586a29fa4f390d52043dd4e6a82c2497a827f98f25))))))
(br 127 (k 8 17 0x2825895b3518e9549413abb4bcdc5d86f6828ba6f354852514798a4b73167814985d9a48524c34872249523ca73411bf379d93f42c49a165dd2e22b50ee65a224851b429112156a4e5412773d2ce599af21b29412149fa373b32d7392b245d94e5c98e4c4d71766f98f4924a9aeac5066a98e7446d1a6ae3d2651cd71be4ba3663d24ee5250a24b3d4dd33c091746c5d9677726698e24d5888a0aa3335344fd5192d25112673d27aa8cdeca4945bc6d9705065d445519d762de362ec934b8b3126bb46d6abf27e2ec5da829ad453f9d8bb4fd9723) (br 111 (br 100 (k 7 14 0x44431ea22691265a768884097254a147510263972b504294d765194e5496a97a748f6716a2dcad4089b24c850aa40aec97ad45daa53a2a4b52dc4996e4de1c691525696e4b9372f9b88342c9b6388510643932bb5c9f4539722d4852e52e2ecaa48c6da96859464d9969d30e978b3372e55a4e52d4089acde0b4324a9a83aa34b72148912685ad58e11a9f26c56b2d726b) (k 8 18 0x32c9328c9b20c912ca99c75390fa15acb36cca92a62429694245ca87251764195a2c8c735a149d8bed546cb49292a6a86aa6a92cb4954450624c5cb2d2f230a74c43b8be7d9d8ad1f4b631cd53583490a3ba229f2b4932449d5d88ea73311f46b0ee2f8d6bb3d81a4fa988f2358b293418a0a22919dc83859370855250653b54348851a4b23caca81275465949b9cc4ed119ba468116924c923ca75b61464893b3b1524de762b649504a9a4a4c595512753d3f8bb2b6b658d1d97cb43ca3a5c94e549461fd2f4fc4566b52ce9fa4e2b284ab48d22495245022d4b12548313da4aca912b254a7e84ab496a137f4766e17651936a9254a714653ad423552b32c5aa176a9474952c58f05)) (br 109 (br 93 (k 7 15 0xb7418e21d9aeb54b93e48d5a4ca044244ba64a9968299f43b8d4476492f91a743289313a4b9edae138399ecd261d2729afe25d6e1af2d4e55d2236397cdc848d249a7626b6f4ce5e61db725ca1dbe6e16e2dcb4934464eab25a6485863ab1d252112fb7aa3359b8ab2672faf8974dcb7a796f9389b9dc934ee8f1b) (k 8 16 0x54c254935a89332d22ab03d9976f6dc379b92d4449312a44b2c9b9028525a2d90a49996919384acdc5a922ab54e7e7324e40925414829f45bad55616a1f4b548afaab999fc9386749d2624f411ed1a4a8b72cc7b28e9ba4c2b64e6b96d5216b4116e599af054b4fe1aea1a7c932dd0a1d43aa14954144de921dcb71fe7637e90985514f65ab548c6c1f49555a661e66e11a3a95a64a6ecb8d8a0c6d339d88dc15351965a49d1b2ae2216256c6d372acb62b4ab49850d7f2de7f3754c338e25baac55aa69bc9c282692fc93266bcaa29ea1277a48852de760e58d5e5094f6224f65b1b5aa5c04fe6a9746e82938aa4ab2d5624eab1d5662364912796ce5095a85596b1b49c5896a979ae979b83ab5c1373f5694e24d525a90a970cb25ece429373ac9c2ad5a5a9ae44c6d9249e469d)) (br 107 (br 93 (k 7 14 0x6f23747204b728226e1fa835363c4e2d5052762e8508dd26a6c7af62ddcc5f94155897829dc8297e1dd56b9a4c4ea3612f5112e8b90a9d46c939b8b5a08931dd573b0a95a8b92260b1111da49519a963a989d31e49a349b9aa5cc14bf8b88d414b2aa299cdece59d53af839087489325bd3758d1b3da83352dd11978b7495410be92dbd0b4f64f2d) (k 8 16 0x1568585b1dd667312d4453b558ee4f9871b17e499fc2552d4455682848906889324d5114aaad6e2055a598d524c49a34a9126950f68da142ad2a54c457e21c2a6362b5028523592a31262548551a5c5994e519265c8c34b896accd55247724c95559272a43b8ca49aad0b0855690653a8d929d25a2da361c52e25d1b3ba22296979d8408f24694b4a90e692744690f2d1aa9ba7616c6140a368533253c454608734869968878890aa325e1d88ecfd569709fa12a31dd53a4a5e15c6cf60b21ecab348692d89babe9796c699d93349e223555142a8d068584ea8c97c6c19c7b398fe275468d8a346c7f2d1dc43c4566b5)) (k 8 14 0x1414153745c5f9564e9fc354ce4e8fe428b34bc569669d48c9c3f87f4bd5693ad493a7e16a829fc572566e0fa88acc34a7642a22b530d020b6b52553a2456717d3b6a89fcdc96a232755a8c64a8291855d9c8797855dbc7f4bc9da12a0a3b8716621481326cf4b5eca8a4684d75539b83b97f4926e5fb2c9ba973b0834dc6f52ece54d4b32d672d8b892a8c64b2d1193aec64905325252d65a4b4b64dd0550497cb5634fcee1365cb24b5428b54dd9345d4305b64cbe7613e8e976ab32622c7)))))))
(br 133
(br 107
(br 89 (k 8 17 0x4f8ceb52fcfe48917330b53392215a5f2707f19c8b998b50ce6f27d2f93a74968ee498b54954219d27828671427b3f83e4145e1f85097a3bdbc9e414be50505979fe24d113fcd55faec24cce8ba4e3b8a1414fe24d1749d7e2acbf4445590e88cde5e7fb1c1de72aca1290a5a888359ecad15b6519c5d94e358ad4ef156a2b45097ab5d28bd444772872a0de5e8ba64cb5111df0a22e77ba89ea3aa144477223950ef753a8ff92a0ad3) (br 152 (br 61 (k 4 7 0x17edf34c7fcbc2d5056daa62acbb69a9737) (br 68 (k 4 8 0xd32f57e55a54751422ad7ed50a15d9bf05) (k 7 19 0xad1aa568fc3f9271fcd331d3e5f8d31fcc77f927b594c5dd0c7fa4e671267fb7d2f0851d49d3557624d7e619390d24ed257a5f07fe349a5e4c23553a9e84eaecc730cbd2f8645d9263a8c737cbe270ea9e8bd30c33aed2f37cbe350cea19be9790c4bd566997e508ab2b60a6d))) (br 61 (k 5 12 0x2acbf3244b43f13c7f2fc82cbcff5d90527c932fdbe27cbf69d346f9a75b) (br 173 (k 4 4 0x2fcd3414638bf6f9a689) (k 7 19 0x2a4b9274bd17e9513a4512f558ab5fb54851570516d25aa0a4248579506d2652d242a929e8d445156ca324ea132ab4a8ab284bf6a853942bb3249137e0a0995b6ca65212b6a5a8515669a545597ed51bf05d792d2f3693545f9a6950a15d9bf05d0905324bd13ebf2a482aec4a94d6aa0aab36f261a664a157526e69a3a9535469c170a5e496b54852545f9bf050ea4292a52daa82da6ee89)))))
(br 111 (br 145 (k 7 16 0x5ea8c4145f5da1c20a509dd768b20cdb146d329e9f8ae7fa4c92a0acb0bb6aafc5d9965f99c4093a5c8bb6ac9c284274ee2390f435d9975705da849d458b5474b12edaf0bcbf49925415964fd2751b1c5aa0a355423fcb9358a8a9aa5d7d2f49e62a184c9b6a14c4bea7) (k 8 16 0x12d3250552cd32fc2fecaba92a6a8b182851b250534cbf9f890aed2b4e53fb48c931cbf34eb66d06aa8579ab9634bd2bb3850cb4c934cbf4167e2428ea72bccff0a4b5214e51d2f2b3cfeee4ad2125e90a573fb4820cee43a8c285929ca56a734cbfad9ec9690a4a9aa828a1af29ed9485254d5416d217e485054f59369c2882b251d1923aa4369bb8214696165a6997e97d95753549516305a68538ea5f97a82b249117e9292a6acaeb6891aa2ecb12b60a22295a149510e53a5e93b544767e95ade97b1d7e614a717e53dd525415a61fe7725aa4a1c6ac9c3b88e5f8c6358e64db1c3b95f438b953a5e7f9ecbba5e3fece6390d6b31)) (br 127 (k 7 13 0x4fd373242b4c9598b321d76225374cd251625ecc49ba4ab34fb4cb29aa55a425d8852549f69b2c26ea3adf3148cb35d85dcc4b3998aea933751da6bf0b3649565a97e4465eb98b392a624c5255cda62723a93e2d57731a595713f65892a66af3916f4fd972b32646c7) (k 8 14 0x4b4c94157348d37354ab15f4dd6626eb34fa7f1712f5989bacc9d4fb4c142d515cb95199a262a6a473745d766157513f48d4259a626507d4c96a588834a94eb969afc48ede2cd575bd8f48e6e414ab93898a8e8ea57371510dedf94f63a3c8c4b6622f91291c9d7e8b9655d48e8bf2ce573723b2d18b4752a42b0b230ce4aaae7e4dd1d24e9bcc4558be96cfd3e26292a245f9b45fc8c4c8a62ca852554625565215973f0429f5594b67e4fadf570ab3267e1631d51d2b5f8894fcdc368a2448b23a99210a894f9669ccbc368cb59c5da6c71274dd2f5386525459e1d334fd275f8e6db))))
(br 93
(br 153
(br 152 (k 7 12 0x2fc54a84548934125a5ca72a49590ea9eaa549ba88ed44752c78ab517e4ea1e27542445035256a40d494b4cba517285149544a8b6cd37f8db32e6e939bf051be57d477fa4f252362dcab6b98658c9d20cbf6f996d5) (br 166 (k 7 16 0xa3c6cb962d7e6acbcc349ccb0ad902b9b6d714ed2f4ea0a6a97257e6edf17a51d7352d370b6d337c88de4fa36cd641575195352d5424155f4dd66ff1ff030655052db294b4b66a6a93b36cab2dd6ad7) (br 173 (k 8 15 0xc324cdb1b68bbfd031fed31b67f8ff69a07a112d2fd0f6ba066f91b2747faada625eab1aeff275b6890a77fa064d485355ae36d033fcd34b8d4428ff9aa0a6a8ff40d1710a5fa0adb2dcc334d2e5117e879b6818db7f89d9265b9fed740cd337cdb4497c2ca963a92d0c50a3fd1d4ee4a3fd1b829aa6d22e5095158c45d726acb495a2e9d6fa862dc972fc45bfda66186fa1e9d142ff6da067b25a829053fd06a58ff5f93b6ba061ec87698ff275b6b3) (br 89 (br 208 (k 5 7 0xd3324819be93c144e9aa8dcb435d038b9fe6dcdc275375ddbe6ba774b) (br 215 (k 5 13 0x29d5724cdb4dcbf49d170feff22f871ff2f13b2b9b6438bf49a12a5b5d03) (br 222 (k 6 19 0x3f8828fe7b15d83bbaae9d9266db7cbf1831edbe499973749ca0a6eff1fe93e1c8d9ff2f25a6989336e6ea5b5d03) (k 6 13 0xff52d3726e354b94dcdb9693adf32d0328296a6ea5b5c0b72d284d34144ed4e93a2e49d2d376fa0636c936b8d55f8a4a0741207054ddff77)))) (k 6 11 0x21ec34dcab24c46c7b8796e8bb6cbf1ae5f8b735d0a2dcbf53e6a82b4c8b96ea7a8ecb11d4161e4b4fea7a5f030b64eaf21f4bd40f162f58b3593d4454224daeff)))))
(br 163
(br 145
(k 4 9 0x43d3749d171b6bf354c332cc7)
(br 152 (k 7 15 0x297114bd492a7571674aea293967b18874851625e7faacb54dd3ad715150537978abd2d417fb1cc30bf2350ea6a4250a824ea6ecb25eabc3c3fe0aa0a6e2761edb2820cea8a1d4d1534bea33758e0a14da8916b1c15414289d58d6b030b92756a2a8ca1a45942a0a334bd17a6550466c145ba15122fc196a290cd443c152e29aff43cb72fc56c14da58e4ad3) (br 75 (br 166 (k 5 10 0x35c9f2fcb730c2ae5e61b1ca7abe619af0332c5fb4c97a42ff) (br 180 (k 6 11 0x4e61e53850c6d7e8bb6cc732c4d4afa9e6dcde2e8da5e4dcb95fb4c4e5354ed1124c853e93550bfc9da6a9ca5e504bf93a0ad7) (k 8 19 0x1372f26bace55d67c5a8655ee72f4d54b1539e8ff9ac6c9ea932121eb997e65a97271fe65c9452d8e8b9415cd6752d5f6ba1e2ae5bc3db643e0669d6c49d4b57dae87a062ddb64bcb7698d33fc6d1a67f93a9ba846597e699ff7911b6d98e699978b59c97b5eefcb25e8da4e43d41ad93d5b72a4857d4756d3290a4752782853a2edb2fc55b5cff5a8db31cff32cd392ebcbc99243a7640e6eb98ffa5a1e57cbf26aff4bd0fade848ea7290a6e4dd35486921af1db09219ea4a3fc8dc0d17ade4c6b9214953d475052091b4853d47505bc98688897c155f52c7f93a8dc3eb785))) (br 166 (k 6 13 0x23a8899b0521482b543fd9b36cd717ab9cbcb19a88a16264cd56542521428d723697bfc5d1948e9b4851fecd8290532d036aa242160a6a9655d53511435e36ccaa28499b05355125f) (br 187 (k 6 10 0xd749cc7236ff40cd352d0f2823567a1af4950d615d66a276bab1e65cd5118d8db31e4e2eb494f64369) (br 194 (k 5 10 0x2b30557d4b43c60cd329cc732cff9a935445216bacf69) (k 8 19 0x1034f56d1268b96e7fa228188b43cb7699f436e6a88a429e8d44851b4ac276991c5591a5493ad72129aa43c1018e85bccdc19324cd2766a576223249d1d67a0fa4ecd509e0a844ec6aa83499aa1290d9c4d5213290565565704fa49ec2b68d59ed0c3fc9d6d94b43d8e81850d04a0abebf2c643c15ae3fd0f69d6c4098e7f8ca4749da4f693360a505114850a4f51d6aa4baf222a8a4232a3a07fcdd4b34cfa3a99b699a90944559545353351d828652350532d0343daa92e8488a428e96932cc73fe6a4d4d54179a56782485350ff36dc19aa4369da9212d335474ca242284d7b4ed465d485a6368bcd51db0965654b49b7350cbb4c14d59ea4b93)))))))
(br 158
(br 106 (k 7 16 0x45c6f2beab17755a6b2f14916d2d82a7624649d8c674ed2d2756a4ec935349dc8c8946b7c91a2e24d1728daebf1664b5124ee46c730ccb2824bcb8cc60a9b898c44b35a86396e5fb2d3b91bfc31e0a31cb75a95703) (br 146 (k 7 14 0x1bf5b50c4b8815a86a2e8ea10e9746b5c4b96a5099a5f1056ba865099a6d0ffad95b4b49da5ab56be141be64a86b63a8d3a1a243fd023fcc934c32dfe2a57240d7d4b5051a264a9204b94e4da1934157d4b1fed0ad4ea46d5a66acc31cb96f9a632d734edfe97a8723) (br 130 (br 86 (k 5 11 0x8babe1cd1b5992e98b5ccb22ed322edb296ab8b38dbfc1b67face6edf) (br 90 (k 5 8 0x7fa2edb40c5b8cea4b1c4b869b48b325e92ac8ab28d72d722ed31fe9b98edf) (br 58 (k 6 10 0x13746c37c8d9789ba5f518bacd2725e8da4f5b1174adfeb0854acd8e40da44eca17f9b669c8c7f90331) (k 8 17 0xb91a6992c450992848c22509f2ac92589423123446c677f9176d8ff6faa40ee490c4fa2c8d2910545086254962212a490249488a9468d44c99646d099dbaa2ccdf45899a886f8cc490df96a3684cec2c5fe8d86fb248d2c46a0ad446f9ae8b1966badcfa3d19642676266a20c4849249123684cec4891a818d2589321890324d44b73e9144245958902205325a572324352485ba64a16c5814244a0670288a992c4a1188b1308992cc8948d2222d0954435184912851a4d0b244881225422851a424491a5625a481a22492848d4c8cb2369bcec4922d72550b2648892cd23488c231cdf54972292dcad3b55848111b9d952b94697417cb70ab46ed22de9264ed481926889924920532224a8b254237caca64891652236a9916489588674b51b54850a2569564591424c52d524a1daa649daa51a6d)))) (br 90 (k 7 15 0x7f97e7d141978818baae7fb5c4ea36a150c27e2e5f93b4448136c876b846ae4936f8df21d8e24d11285fe31e06b315f5065e25e63a066e9a8d73fcc78da4293d3469a4e4ecc734cd749e96236bae25b534aba91a9ada559a092796cc445d1b27cff2fcb76da062e4ab204a5a824914c889fe5099ca36b94153cff35d8e9722e276b96f97e14259a0d8e4dda64edff23) (k 8 17 0x31ccb36cd7084cdd42285a64ee963fc592a559a08d364acc639fe205655999a892ea284d33254b59e8469975a5959a0d6c7fa5e3246ba5d8d2268213749f1f41282afc8772c492f57d1749ee222e95bfc64b1c9caeab193a4bcdeca5052f45d8926e4ed974b694c5231ae56a920d74eb4c69c8c56aacbf334a207db4afc65c8cd31e8a4a12d31528487d1d4cd2b6d2236b33d9775a52e46ccda6cdc0ab848f4910c4692a4fa2e8aa5a415513510c4911a4a93aafc459122c93254c8d421f4ad2742253234d2413aa16baca6f9a665ab22fcd3a49d445a084bafd171173eb4cc732c3e8eaa1b7d9335)))))
(br 178
(br 173 (k 8 18 0x1412c32d35496c145065e3f8c9415be2ad7e2828eb5e1e50449b7d8e275b636e062ad2f69869c8535495fe891536f896a8282b7e2e5fa9e2e5539791d4bcbf879864bda62752f17f536d90f45d4f819392976326a8be1c555d49aa429d2769a97e92b4dfe7b0b954e5ea796e8b84e956db8797e4bc7f24cbf6394f81892a6a90a2d8722e9d7f87fcbda697153978a0a0adf1be7753d2f1727f8b90e5392e5f91753c415bf3b0df2f21d8e54cbf6da0669850a07413255f415feb3) (br 166 (k 5 9 0x5ccb5214748ea4284db419232cbe5a82a1290e1561) (br 180 (k 5 12 0x12b614b32d51726ec5ae7354150950459c8422f2f64e6a82a43492839d) (k 8 19 0xdb2fca1b1ccb286c597ed30db97b5c50bfc52cca928aa96a828285ca12d727c84972df31c82bfc64afc6a1fe651d50511d4b52ec4a0bd928282ed4828ff32ea496d8482db52544897b5cbf31cff368bf2eeac8359a926df36c97abf03e58a5a0a84d259d207611fe97c977a4dcb954cc740ca7b26ffd7895a5b1759d574bc90cdd033ff42b326e4bd056b94f52ece4968616a64a6a90cdd4b1359c97264cb4969ff0559921494295f48d41464cb51385))))
(br 183
(br 173 (br 129 (k 3 4 0x10f0f45cff) (k 8 19 0x9aa3acdb4a4965a4b6d24b6e72f1fd270de518b597c5c93a875f1114b65eabafc28e2f4b24624695a74f62bb23abacea78598a795c8ebe1ae63a472f53ea62d45ad7cab98ec925663c8e762bac721c8493a43d7d57498a8cb5112aea5c95214ad3520a4d5695096a64cec1de76a9a97238bb7cbeaeeaca0aaf923a995331e7631eaccbc9ca3b5331e96ab33b6bc3c37d2735c96d850216a648ae53b7c91cbc8725c53c9c8b89eabb5c48d315a90b0f4e92f2fd0f55b6ca58ab90e8b9ed2324a6d20ab317aa4aae5cd5792a7255276c0ae61f2ae4997a43a889aa43233250f4e9394bec635c978dbfc9d84460a96ae72f57c7f43daea797e27621ca791a74274f6b96f83d956d721c9736dfed3)) (k 8 18 0x2ea5acbc4961e6e39956db53c4c94e5fa4626a82da49da0b3148db70f16627735416d221e4648d864fc5c1bc9f8b97ecb31c82a7626adb2566dcee6e2b29acdcd36449aaae9dda492cb45266a96c165e475354ec42a249aaa69de145ce6a9da0b69878378fe51ace2ed72dab084e93eb3a567b54cdb0cab4a0b2f988c2a4b9d0cb2f66a5a93582de4c3a5f312a74318e4e97e4634c4dd4b50a5a2e5a73508d4b66e4bea663c141ead4a4a125cdd448e6e63afd6624698c9435ce640c149d44b7c17b5398aae8ba9e17b3555e462b335326762f5359793b1059aaeab6abb2fa48b4a93355b6564d52b90897aae5e9425acc54f173354ae4a1332352e72ff14d1867faa697cc48bc760a2fb31574ea1795660b31486eb03))
(br 188
(br 173 (k 7 16 0xb6898c44b782cbd2745c4165e939268bafd4b57c9389345c97a2f4955d8e0a32323541414b56a850c8cc92d53a5cb7c5b88eaa69cadd7d565ae63c3c4d521a4b029c893ab9052d539292c7a733550898a97053262243cc95ebfc61859a1e5fc6e5e2e7352d5057fb4c6f9ae879355d5534e9355584bad535415fedb14f4ad397fa1e93a2f03) (k 8 19 0x1234bd693247fa9e0c448d12b4a625526e8d98e851ae639be7f99459931b99d444a74b9b354203591a85854c73a1955945c98e75855e8df43cafbfd8b475965dc35b535ddcd2cdc597da4326d385326cecc69335060e92b999b699ab0a5a6624be9b751924289cbfcdf4989ace509508c91a5095e91da4ad40d7a9a4c8518d5f6a6b3a84cb25f032a6beabf499885cd0a7f99a5aa8421532669425ad2458b2e6a19291cbe3a112abcbd1d4d68305))
(br 193
(br 168 (k 8 16 0x26ac2aeb372fcb09232cd3b9b8bf2cd7317157af97e2a6b74d65ed713e2dc876bc3c4c4c987a2ec325e87b1c9ba1ecb0c3cdd7e2769ba5c8ecc55b48e1ea79372762edb30aba9699a959167313260a576924d6424d5494acc921f2f929234de72ff087a99725a55926e7f98e9c9644d52d3e93a468ea9926a5fa0a92c24b9598979feb32f9352438526e639ffa95856da6896a8297a6e7fc147f973254488ba9eafa6e97aaeb330a92e7482a4b4391b7c90a6229a59cbd5f43c97cc51d5060a4bd05ca8ea4c521506eb03) (br 78 (k 6 12 0x43cff9cad2ac90324d7264a12b51236f9a66b9ff351be819a66b9fe87a1422e3ec8d0f2d5be7fa06d5) (k 8 19 0x524c71be9b4245c9535699a5ecd46497325354b38b26ba86a6a4631cd55990f9886d9fedf55c2aca787a2e7b156639a67fc8c87cc49a43cbf1fe6ac8c969a6970d56faaeb3129b56a49ae75c5695615b53165496a1f855d466c946694305354738d1fe6a98e43eea506c635e128d91b6986dd0c84a1f3b20a649a749d09d498884b5d0334cdf262ff1fe753360a46cff31d0a504bd34d4f36cc73fe6a2acb934d1b236ff92887b5cc73fd036aa24b1a366652d15563425be2dda6619b643e06b1)))
(br 198
(k 8 19 0x505050db32e1e5f98e26a874ec87a75216b9697fa5c4eaa62e5be8197e22eb3a9edf21d8e17f174ed6736d576b92b4e5feb30ababedf43cbfa98b36393a4d5397f957232769194b48d057f94326a5aa0b3b87cc4b09414e531585fe4c585abd342dca092e82d4c3796f3b878b793893d7cbf8b99b62424cb793acea793b879278bd4c9aa749d854ad4bf4162e44893a2eb350e46d5192224bf3262e43ae5be2762ce2e0be53966571265b90e8391b7d8e619275fcbf35d0f056d4dbe8b9ae2b61e811536fa4e4b9ae87a745faadb657d4f2a65b90e275b70f8185ca370f2fd4f13a5cb7da614955e829dc95111725054d82a92baa4b312765e93bac8d546d53506933529ac29aa9a94192ce5ff5b)
(br 203
(br 168 (k 8 14 0x6dcdc4dc732adb6bf30c34e365c8db4e8db5a5439bc3c17eb348da71724acb31c2575f8bace45d355f8d325aa0c6e5e1319aa761ed724a54d234ad37b993153d255053924aa1ab898c9517a49754153526a82e149345e7622ed335d7a4152565bfca9a6a8ea5e25b53584abae450aae5ea5b312824d4b998da4f62ae7ba68cea845a6ae9697b3124b43918c92a6b3b16a1a4698c95750ea429417fc15121494e54296a825fcd5851392c972b512fa499696c1566df242988ff4be0a3a89da5e8ecc541486eb03) (k 8 18 0xc75a8aa32a6a829534962569564a4a7649a06b925a92b25090aba72ff54c6fa06d51aec7458ff48cdbb184bbfcb724cc730d038da12342ff46da67506b9bf2d505314760a4752dba88ba4f052ad232fd0f31d033fdaa36cff928ff9a8a692da0a77051547520b752825b9565fa4663a1e7fa06d5142baabab08bad25574ee63251fe6dcd76a25e468ea66a3b0525e91a2e63a1e7fa06d51ff2515f6b98e7fcd742891572f63611b2d1ff572f4a12d491a2e5c9ff63425be6189dbfd1b2ada643e066dac41ff395a55922e439fe49ae44bb25095a85096a64b7cff9a8a4cb53948491993354295f2465ab7c9d98e91c3c87bfc87c0daa9d))
(br 208
(k 8 19 0x8da5ab9ad32f07597a2ebf14d93d7d4b1174d52f24697d35496a92da98c94e93b5cb7ca58934ed5759d176fb1cc314997a3a91a770f1614090f2c55625cd743d3adb1be5f9568d93b87a5ed313187c0c9894d616929093b2f5499a93b92bfc9ba8698a3a1ae59cec84932a1172cb2f4b4cb461d815c65e8d8c5e4cd7bed2496a1e91e742495a6693a1a65fa5ab356e925cd84becc66a4b72a293911f459cb70a2fc69c5cb3a8698c3c5a5312ce92ac93b2cd7284b5cc70b3a4ab25c992df3fd6a14646d25695645252d2594646a64968eac9137a4c260a172df31c9aa3ad72869a98e5cc5c48d732f26aa4a5697bfe4a0fa56949566628ec160751)
(br 213
(br 168 (k 8 19 0x2d595495534d51d4bc9b93a25e7fa1c7fb249d4df7a1b67fa1c699fec92ea9d273371a93735c6bbff26316d79f44ea6ed725e9ba0a8bd9d43c285acb535506d217e55dff3725e7fa1c97a76629706da0698cbc9ca82ff4bd349694d2148ba5f2d424b6d051d234cd8289791a66c172a95931505174755d4bcea4c4cd23a989d6ea4bd1731d0f322ada9aa121e97cc497a3ad79a834eb6a150ca5a5b3192a245f54d96a62908bf4bd4d25f3147541828c925e98c172a3a882cc541486ea2868764c96e156348497cc64a6d1354973a55cab61d0f4dd2f9885aa4adfa1c8c0b56393a5cc5d6753dbe2c2a9b7db6135a993edf48cdb9ba0624d5721cdb2fdae24b5727649aaea497adf46c82b2dfeb3) (k 7 14 0x20a8dacc45ac68dcc445a1e6da1269c8c4b5414c51d8292d47531ba8ff34cdb4764a4bd6749d1743cc740cff6a94f9a8a6a83051547529b7513b48dbe879fe81b5490a1298aeab0abb2522e93a9f35daa245097eb185fa2c9a954639aa5ccb5096f891a76ff46cab6998631cc3818ff2ddb6b11395a5592e4c94256a22edf35cd3246ff1674f9a89aa5d31282894285ab7cc316aff40daa9d))
(br 218
(br 168 (br 90 (k 7 15 0x25a97d253b4e541172499927facc84a725f1925ca13772ce414ff59e1496a42a0da49d9856465b4d11d5f6927f9662ca725ccc42e4c96f97e638a74dc9d2adb64e5ff231391a5691fe59b25096d98e212db3fdae97) (br 146 (k 6 11 0x5fa5b5b25a5f25b932925ca726d2729ae144d5428908d2f68282a5ab30cb4b5665cf3a4bd0f4b6cf2314982a5b31) (br 186 (k 4 6 0x14982cc45cc7498a3b2119341) (br 130 (k 6 11 0x54cb6d3585654a311d5f53b98a83894d49da9a2ae991d48d33662a0da4c9b0a1ff5359897d4e624bd3b4c6d246d2410a8929a911b4b0a84b396a3ac9149324d34ee5e91a9b09) (k 8 19 0x48efa4e69b2d2cec906aa49494e65a0d4109f4ad0d2d72cc4c8f6d219696a745d334525cc6910a2cc2499675392c6ad89d4b8d359d25421b663a936732ca1274bd37c91e74b3648beb0b4967662a08699fe509aecea5d310acd42732f2257d48e5a98a1228450996b9da425f5b2cdae639966f97b2d22e6fb25419a95432509a693145d23beae20ff4bececeb16d330c59afcc712f0f13720d412fd6691923ceb7c285615ced2dca129cb5ca4b3a5ecc66a6518b9db024e499ce87f97e64a1f69a4a6275))))) (k 8 19 0x1672fab0a628eadaa69575a48da0c14a6a3a93a6266dd4551565fa468798e7fa06d517d47692a7aba33eb0a148da0c9493abe7f9b669cd42c952599394d5be64a421fe81d053553d49b1aea848d743cc340e360fa5fbfd1b699d4848ff31d096a87d9aa4a3557a668b337cc9485635d487c6c8db4d093a8e445a36849a620ab3218d31a8b3288d32f8da424db34e4658d1b988a0a9a84c14af97a7f9a66dcd45597e8798e7fa06d524284a629a931b0abb25449345251d4c56d5360a6aa9e929695355d9a9354e5313a98496a72909395a4b912ec94256a3a8b396698b7c55b5cd33fe6a192b5ba8b52ad033fc7fc3c2347d674b56f987236aa745cd3b6388d1aa5ca732d1325c9fec5d8c9d425be6187725cb7698ff2ddb645e06b1))
(br 168 (br 146 (k 7 17 0xabb5c6b25e2d9be64a85431fe36ccb34cff43a4264a5c5fa5aa19214b8d46f8977fe4c59eb64e52d6ba878525a7f9265f8c94852e4b726c297c3fd0e3ff264b70a3fec6909b4ad88e1575b6829aa5b5b5095ba1a2445d2fa99728d98e505057facc87882a735343dfe57d0597a5b3112d5cea6cc972b0865aaeb359d317f961698ab45db723) (br 130 (k 7 19 0x2245b6d2568a35a70ad491a992da5b4fa37cc7132489f70ac9296a6d6412d40cffbed4c54eda54efbb92af9528c8d4cb5240d53b48a98ea99234892b6b3311be9b9578ba5e57d2f98abb49276226c298996b988da64b554c6ba6259912a3a48b52b456b0a9922465cc6b237d93352761a72f4de93090a3235324c52fa48536a6b0a92ca9f5931d14647712acadb41) (br 186 (k 6 12 0xc8b3aa4a8664683214bc5255f2fe5f314740d55a3a8a4ddd5b534ca989491a5b924ccb5ced24ecb4aa7494254243cdf64a83350b9d6d692cd4d9a93752642564b952662a0a3ab5) (br 154 (k 8 18 0x565734b5716542b37748d5b53722ae92db4ae22d32dca9f4646fa30e9dad264e475a5a7725a6e6b892353702652b65856691ab4a6ae2ca9910d72ccb55cad3ad3295d56ea4979175ccc737cff32ece31cff4eccb59981166b4a732d6be142cf22c3b162e5532b7024dcc73fd8b35efa62c9782ad7c2d24ac971a4973b085f8d5bd5992d3257d192b3c28df34cff5f4dc9fed4a736191e74137b4cecbd32f0abeb2ace97d6769331) (k 8 19 0xb6a2ebea828ed5c98b232d25b8117d5a662a4a4248c9ca468bdf491dc49cd365a26eb3a5e8bcb54929b3942592214811a429124b925e8b97320b17394249da8698b3a48ee721246be939a6cb5495a834a92b52ce98a872302134a124b4b2165922491731c90bfd6a971926d0a939164a4cb490a7284b240b3595a662848db9c94d96a92b51a94d5249c99291ae22269b2d229232d5693246d9929191748efa4bcdf45d23b8cb5092ae1420691df6624c5a3a6a1248d4d90865a2e91df54d96994c0a3a75))))) (k 8 16 0xe259a428b1aa40972bab7c41535409aa5c90c5b830cb57521dbe551aa5f9570925e5bc6c499096fb1c63c0c55b4cdb24a9aa42615254d6364d5a6ff2765097ab1a362848d18e2d5aa5ccb48ba5e7f97363425be276ff46cab6998631cc3818ab6dac447464dd5095a85c99284ad72a246a4ce5214270a192a59734ee4698b7c4b65e6fb5cd3282ff9a8b0a932d2473948437e5a919a664cd50a13596cbc9196adf27691c3cc316aff40daa9d))))))))))))))
(br 153
(br 88 (k 8 17 0x98a7c87a6eb71725bc5c2857d9a90a4992a5a850d052d4150f6a8d32349ac3d7257d0545e6edf08bae5376992655952bf21e8b93a55b0c5fa2e4ddbecb0d5415be61c0c988ce9f93a49a06598bd21495414c79564baf75b26e92a0ab326ab6a4a90a7b3f24a82cc5a627331142ad96698b4ca95fbfc87a6e4fd4d2da1aa7a97207315a84e9ff654292a13a55b4c8dafaada7f410ad4bc3d2d9a8d346d0f4b64adb) (br 73 (k 8 15 0x8b98966b516aa3a631b2b65aa5c648afadd3b6a8ad2d44fb253a2d6a5ddcbd9935f167179b85b89759d055f2e256ac7052c7377fb7c4ea0a7f9aa3266f030b52b4bd2ce6e09b54ab29cad49aa0a9baccbd7f8df9389bacca78b8ff46cab5fb6c96a6e559351d485494bd4b9925f89faac9f262a3a7e8ba6ebf25cad2e4c95192d2dc4b912c94dcbf6fb5c0979fa2f2d324bf6b99a07f6ba751b6db0c3664a8ff3726e14d924aa75becb) (br 68 (k 7 14 0x1356baac13f356bacd033fc59992db32c59b7c4d566519925c9546b93e5094654a145f46b9bf416957a519525ca545993e879fe65b544da5e43e764f9664dcc92e49d2ada610edf355962ae067f885254493fc81274ab6d8bd1d5351728505b2f54245a1e55b545e9aa46a55aea7) (br 83 (k 8 19 0x2fcdb37cff1b6558ab6197ad70816d98636c837f95613a40b6c43d3a5cb0c4a95a4e97a93a1eab1b66b97e39956ff1a8c336c6da8f372ac50ca16d9be5fbff5e16a87a74732e5372ac6f97effde84ea0adb4dc4450f2f5ae65a4eab1b6324ad43cd71cc836f97effd08cb36cbf1b65fbfc2b5b6dfc9a5c6f9a65fa1e35cd313adb45c2f5b65fbfc6b98669aad2f5b17995a3aa38ab34dae1024cb6cc31ae619a665aad2f4d0ab2756a26c6f9a74b4a90a3fe0a928ab3fcbf37ccb6a8db2acff4b93736cff1b661a5c873116e1fcb727c2765a6aa832f6b98665893a75376da0612ccb2dd2f28282a6edb6f86fd0537414db7facc9796a15f5dd464d966b71058e9929ca1f3b0bf43d732f6f8bf26e82accab22dfe1925f966ff1416fa5e7fa7425d2a4c4d2c3a0659cddb67b) (k 8 17 0xc94dc30cb94b96a25d66d30b92cda6cb0b516a7d11ca14bab6989a70f1969795659987031a65a856b6c8334cc32acbd11a4fae496a765e94281ad52e1d495354da4ec4d65aafcbd1705d4d65ac313e97abe9bb6d66172b5255a52145597a5ab5662d70ee3f92e0534b92a2567e98b2c8328c3f9aeb34f8c643843b2c7b26cb507b15cfe819aeb32764dcfc4bd6e2e16b4ed1196abe87dbd8b3565e0c91e5315a9529b0c94b95acb1529f2829bacdb6df0bd6993e12ed36f84bad4a92f5b62e4a910a5ab245cb7d36325561aa9ad041ecdfbb9366acdd66ff)))))
(br 88
(br 163
(k 8 19 0x10f21e5faac5fa9b1b13187cdc4fa749892e25d3ea78895bd8f48c4846d9892e3f0b28ecfc44a474f1124ba7d8e03f27d42abb1cbd9784492e91a63374bc45876508ee27d96c717a65c6d7e59d3518e5593b232626d11b615259aa621e99a898789aa42971b53f17f238bb4c4c61e43ca14fa6e224ab97a9d9428ba7e970db45d2e8312e8b21c2b46b4b912ab12e9f93b2f57998a7da6539574ec22542ab1565aa0a93638a925c429265ecc57e4f52108b545216393a1170f164ad27d3969cc431d564961e21c9f69cfd96ff0852d6629b85aa6c8b97a3641489594b555a2e878519055596b3114655a5c6aa258e31d4e4dd1b25e87b1d6e214b549d172dca76d8a0a3a1b51d828ea42cc482d3596254755958703)
(br 173
(k 7 15 0x276c72dc276463dabe5596e9dc3d3f125255722cd3a4e4b324d8edf1a62f55752e722f5734ee1e4ecbd2fe56ff21e9f84bc3dfe5590f45d3adb20ac2c0c40dfe6da4e8488dda461ae5594255a37ca334c4b4b56f9a66da0640cc336cd3690a140d2d6f9a66da246da06a92e509958939a67fc8e733d)
(br 178
(k 7 12 0x23b6d43c55972ad4949ba829694192a0ab32cea19678524a4dd41415664750550559b3a873f12e598b39aa8690b3aa0da497a3a82d3422475164929abc51b79b4f96953561626e252c57d4ba0a13691a67fddd3f536562e5595690336c9ba5b2f4fd53296ff536733d)
(br 183 (k 8 16 0x5cc5d3725b2f2fc2e55a9790527ee2b1884cd65654d4d25b2f9cb7cb995f2b5594e49f65a76abbfc6956ac293b9ab6d0313a2564dcdc2b87ab90952ba75be2749b13e53a46d38785c93e8db4cb324cab5f93f45cab2758624cbf2cc5f523118ab2b97ed3638274b99aa4a82b7cc72fc91c3d96166c734c2d64a82ea458da687a0a5716369956598cd658f455d8e59a364b96abf7f96906693b792653950937be898ced73b497e96cd44d4f29691a4ae14477521a5091e8ff5fad5b61267fc1456e160751) (br 188 (k 7 17 0x4756d22446cc54d5a429f6abe93a45cc5abe6da149d09d508790f6d2a09f444a559636d2636a352557a09d24cbd1ac8c91a5c54dfe97cc73a13aa105448da63d537033517e6389d31dbe7f99d6066ab5121be91a2f58155d6b852629a9418ec149181d495b093a2e597352d5053555713f7faae9320b03958df31cdb34c7fb0a15e0a6a9b6cb4f9692d4b4b56733d) (br 193 (k 7 16 0x20ac72fc2d29cd859d10fb4ab3319aada25a46a1495c29231ed6a172ff5851b9294d58cb34b60ad321e8ba6e6693adb30a4fd855a8a1675619a91d828ff584b992b7c4870a82c0c93a2e25cb5172ad25a5acac91a6ea9a9a97ce5be27ecb46d574ecb4a842fd96abce5fe4b44f95aa113ecb19739699052d5392b6073d) (br 198 (k 7 14 0x1852633517284c950518e31cb96f925415fe416066b0aface87d4d612e5be63985415257fa2e7f1395a5597f8bf55972a713e56a3aaf93a20c9f415fe5052d6da06931052d4d33fc831a696b6d3e13b9aa0b69105356d2dcaa498ae509958b956509569175647fa4f23536733d) (br 203 (k 7 13 0x494b54149ba4c9b20aabacc2170a3a9314fd235a8ab46d2f9290982b4c92a0a11d639724ec8cb36fb2cb1892b0a5a907234de72196df4dd632761e2d52595bfc4b5595aa12c2896da5099aa4adb12dc291d82c0c37cd33fc699ff6366c9da5b714f882ae5594255a20a9296b8926b69426561716fc8d4d4bd033fe733d) (br 83 (k 6 11 0x4197284d8c7f9569b9aa5ca132b16a929ab392b45666a4aa0a2d4df40d8e31d03398d32fcdb55846b7c97335052d5fe15a9aa15255cd442cd3e4d525414d5958ab3fd5a2d5094952d87a3ba1) (br 73 (k 5 10 0x17f53e569c93ec709f63a364bafc2567a5689713a6ad7d3e8eb7c6f96661c0c7fa4e8b97edb) (k 8 15 0x59c40d8997a3a96a769aa0b310fa4d6b28bcfc4264a3aa0ab313b475be97a7e81d344ad712b71254865ae29f26aadac94d84a733d21296ab24957258c8b9fead24a9acad719ee841fe5f98a7e30aaca5b312fc8b98e5fa852e5052d25b2541566495052551243ca7ac2cea633525a4592b851425ea5b2513284c14b5358b497284cac6da7c59ab5390b749cdf24f635693e2d2ff9c8d34b53b40e566b9e93f18e9697f311647d20ab318e619b62dd1765a763fd7a416066b1054d566ce93b40d2d988cb257034ecd73d1786d8db314fc274c750a5c87a3a8924a82acc31dbe46e1e97a2e48d057f9ac4f87fa4f71568ff2e4bf426563fe733d2189aa0b314fc6d936b39569728292a0ab31859aa4a4760a4aa2434e6a504ea2f52d9292a2836962509829ac6f9fe819a6135699b67fae29f26b2b2b5393fcf4afab)))))))))))
(br 158 (br 73 (k 6 13 0x31c970bea313948d3b6a93b27d8edf32c414cb2b4b56f8b3638ad4bbfc61c0c40956db0ad9b9929189baccc730c3db25232ae6a2cd2332cc32adaa152c72b4ab4a9722723c992df3fcab31d6a9d) (br 68 (k 6 13 0x1924facd434141e58e750ab27e626ba5428c8b599365c9566397e659fed518ecd0b32e5a66d8456b8cb31cb92a863922a148c2772d6b922ab32daa1063393ec71e4512e52a9d) (br 63 (k 7 14 0x2b4819fe639b6b50ff599365197263997371664a9865c939524b95ab4c5aa4e6aaac6195634cd736d095acb41a6a15e41ed46619b669b5e7e4acd72726b9ee9a414b5164753547f9b6d72b53925a5597e7b98883244ad1b6d74b8b90e67f95622c712ac67639be2aca96dad440892750b936d095a8ea9d18ecd2769796e63956619fe65b5566a7) (br 58 (k 7 12 0x12ed3142d732c9f31c65a06919a64fb0c9a9351e4390f2494e5a640e6e91acc424ee31e2250a06b505e7f99631c8d16a509869d33445a0ad5599410d4a8917052fe6234cdb13f59bfe4617eff0c92cd3a7fb6c699b69916a8130d2e37d170cb6fbfc8b20b0317e730b36f9ae4bcdc6fb54f6a7) (br 53 (k 7 19 0x444a1097a2f2d4edae818db3248727dbe6998eb50ab48d525ca129506b93f2d599865596a91b545a9a64f8d707b18c8727dbe8b8a6819036b9a6b52553a34d03558a3246df2dcc312ed340d7235d2f25c5f4fd4f27cdf63905325237f896a22b337d231eccb3fdaaa7) (k 8 17 0x1472e4c71525697265bfcdb22250b7c3b9092445d2a542d7282550a0a464bb1d5648d8656972952824254225c7b64d946d946599a6638599b6326eb6f6b851956d7166df1ae9731eb631cdf15b6ba4e4f98e8b14196a9351178db34d23a3ad42cc8727cab2a496b0dae639967f8b32d5bed50df36d42116791cdae0d382a6a6acad5916936e56ace35471466d9865bb5c54932ad4e6622dc9d936658bed326e55b6c65ac69f9beff9189397e69a066f9ff434c428cad348b681b5c5aa852e35c9b32cc317e7f916db1b6659aedf1ae8b96e5f93f61a8c35cdb5aa0b033d83b996c7204db37cb93fc9593f0508d24481285ae819fe234a122c67639b62347b6fad4468aa2acc75ab3425aa5a47395a579564b91e5095aa7427dbe5b8df6398631dfe65b5566a7)))))) (k 8 18 0x12f53cbf3fc5b4a15e6ca30aa24e8819a66b5e4a120aa59a6d7d0cfc6b9b64152524b930ff2fe969ba1fa14b90c5f9fe0d33594134daf490a325daec5acf611a7799f8d49ba96938a5de44bd9c829a6d79fe144bdae87a066d8699ff350d7559b72f1ae819ff2149d2f691ae7f9b68797e35c97b4d0f2fca1a5e5fb6c8197e6dbfd2f5b2066da0a5f93736d2f2fcff4d5274852f4d10f619965f850556c72b4bd2d4d72fdfe6d8d3206c72fd0f1b6ff4b8d743cff32cc32fcdb34c4e30c639565e96a4992e5fbfc55b5cdb34c6a32cbf2dcc335cdb34c87311565c96e0c637b1c9badcb912a5baada621e64b1c87afdfe335b609d55916c72dcc92f4db6ba24196c74dc9d25e5fa5c89699ab23))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, false), (126, true), (143, false), (131, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, false), (126, true), (143, false), (131, false), (134, false), (137, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4.main
