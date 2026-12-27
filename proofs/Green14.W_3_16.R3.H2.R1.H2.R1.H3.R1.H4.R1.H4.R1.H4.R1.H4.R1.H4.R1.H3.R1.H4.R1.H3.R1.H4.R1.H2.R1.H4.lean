import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4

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
    ClosedState 113 238 (0x90000000000000000000000000000, 0x412056410c000000000000000000000000) ∧
    ClosedState 113 238 (0x50800000000000000000000000000, 0x41207a4104000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 138
(br 139
(br 111
(k 8 14 0x13b26c8346d1d09d958834ad42878256b32b43c9358b0c284b53b979116a2d6458ca4995f9664faec4ad1d2b2a125687a3a952fd86bd1624cca2cad2959926519375d8598c641caca330d36cf09dacaf248d3328b2b599268d97e13ab34dd76c113116521564f2449321656123c9d5997e0ea6911e8da243e91a4ea6447a8a8d93b595885893e4ee244f93b7913e4ed65822744e89d44da4a293b790bb8d93b595e92127cbd27652cb)
(br 96 (br 141 (k 7 13 0x95a6e8e992c328c9f08f4f85e952752259295a3a27d76cb0c94b51d1f4b511d9891e3e9d54612ac94989f47596589671528ecc4549167d5dafc2547d5193e57976544a2aa2bc9e4bc9452d17a96cc5115484aa8ccb42cbb276b25654b10b512629e8f4654b5120ea5a92a44a8c3ab2c54b0d92d7) (br 155 (k 6 9 0xcb2ec9594b859965de2495a1611ea36585f94f6113b113f576323615c55144465ccaa4959762ee82546e2988bb4c622c9) (k 8 15 0x11d54932aca5b0b30c96a7b230fa5a8c32eca3538c348d2b47d2a2ed235f8a590ac926685a0c9117ebf99ebb4ad9630c53c2c254b5578be8f8b54facc4961656e46bf408a52ec529027d12a4094a5a9345fd5532d212ee7a5d166619765f996fd15240cb4cb5310f27aaaa5e96d2d2765ac629eaed054b47d554b53d9192549d2d4c61649c9343c98a8d2330c4ae4ecba98968a343e630b30ca0a7b23b0a3c2f2795546554849aa52a2ed554cab25a89548464931bcab35d2e95103fb2457184a74ade45d96238d6447aa428e163255959a057a0eaa92643aa0465065146b24c952957ed14484aca2248e43556e42911facb1e37a474112a654b512484b121c952aa2914e859964792a510bb439632d548b32a4aa8a72ed7f32c29a096b21205329d))) (br 126 (br 101 (k 7 12 0x14ab3254a730c3a94ebd21e4fa3694ac41ce8a90a5222d0f47a6e4ad1d8daa490894cfd511e49da6e8f46d46910a75e88f5494a970e694a6e0b2bf8daec4f88797495c8caad657a58890a25712a54a9d) (k 8 15 0x8da569b2b30b24c2a4b551a56a7256999024cd2b948a3a2acc6489dd3c9b56d1f919072aa6496a8ec7e668d858d4499ca656c313653894a6e8726f3d28c9bc6d92bb0a391a5628e168d8a346d7625290c8c8156586bd23a11e39a8c49accbb30c94ccc2f64a9bc6d92bf17a2a5664cd6a5f87317e834ce361925496b1b2753b518958cea92364ea8c4ead5862533330d2b4ed1b5db5c57a4ea58f6324bf2c49727492aaa99a7e9ea6eb58590b9d85a93a57ace462fc94accd75d8bb2d586cf)) (br 93 (br 141 (k 6 10 0x51a6c928a32653e4dca154afc58d3641cac21cb1428f61fc4f2fd46d73169b88b0fa2b6a34ce629baa57e26ea3515331949d4fb2c4dcd720cfe2795ec3) (k 7 15 0x5146d585374a49f152588ab99e55efe9fd4d2b0bf5fccfa9d84e615361325259b9572f4c9496522b2bd2c4792a5454dd2909f54d853acb0a52a53727d965f8734dd9261a64659ae33d2527e6e496521ceae2f53aa31ae62d7f65a562a56d0c354cf49f9b8b548451996a96746d2576d94844952cb30d3b11)) (k 7 14 0xbd4bc4bd1195b0c9283260e4cacc61a1f119993349cbd35c8795e99aae2a294d2d7b43e4a83b0e560d743e4abfac2abb0c6497e4949d6ba8e4608110c7b2954645afc3f95e2a4b1275ae24c9d8eb0c4d92a4986ba0e9561b263629c83946cf2f4bf35c6797b5717f1b85ad4cb)))))
(br 144
(br 137
(br 111 (k 6 10 0x21e8eced232aeaace44fa56aaa72304bd8e9574e55591cdc4ad0f4e676a0d4c1229ea6ebd2c5962f56d60bfc5e96329) (k 7 15 0x4e4c319e7fc94b72fcbd24e5061ea59378ea6627a7d1913c8caaaaa4990bfa0a467fde4beaba2bb41baada5bcffaac644fabaa3a6695adb59ab8a594f87d046268f334ad372829bbfc54c760e5b53d51d1d17eff31a9ed4d379c843eb2a8a73473fcb89b15657a7fd053d92b049b9fe53d2b4cca0cdcff4a60e16665bfc5eca6722b28cd1d3927287bfe4ad3))
(br 145
(br 140 (k 6 11 0xbd0cb2cd2bab8bd575414de5e5b672c1136af234659829c8cb4e57abb0fab691a369453fd374e57adf) (br 155 (k 6 15 0x712ce6ba2569515290d74fd76578646badc9e465555454e58226da65a95535d86a9069bf6d2cc8fd948719caf4b5a569d8d7254596993681) (k 8 15 0xbb26c2cef65397ab59765aca72ed864ddcca389cb050f37ede276a6574bda29412f54b4fd397fa52cb1fea2a52d7282aeab2d1911564cb9f8b323d022aaaccbd694ed3f2d2acd05fe4452f27f6b28e4896ecb13abba98c6aba9917aa9a28df282fd446534f23aacaba948b5d65a92a5395a529aad9c54d89515768e859ef3535bca951622177797e88ede5be54cffd48ff5f4dfb495551c6bbfd459ccf4b5aaa9e9554f6227e95d43cb9d1d675554f195bcaeeb9a1eb3aab3916bb3cf6a629f53cc8fd2a6c35acdf4bf162b25491a5ecbc4c952acd5cdf2da9eaae5ece68a5fd3932cfd37e532b)))
(br 149
(br 135 (k 5 10 0x4bcb5939264a997926576b3452af7d0bd304d397d4ca5a729f94b54efb11) (k 8 15 0x6facd6acf2f49986fabe97d4cab28f4559b042ae9529d5e2bd2933e6612b474452926dbec3133609474dd454745eca5becb1592de962a68a55a6e28aae8ab54d37449538917a4e83cdf451aed649bda68e09d609525ad4d991537d4de225a5994de3a16653ad4a994b4c659fa6989535ca3b2d56d3b321578cd1ca9a2a6e37cfd4953ba989fdf599197534de221837d66465cde3b27159a3a769794b2666997661c44656966fcbd3ba992f2c73237cfd18654c453bbe9594e50754d4f2f2c39826fcbe8b1f))
(br 153
(k 7 14 0x98a7a92a9eab29e9289d53d976f26232eab534a494a2337116a5946272c137d96107472449f35d39559532b29cd1d025bd4f54c565ae9caab41444a7d1d3a26254ad29cd1d119b8d737cd31626fb2e530714b556faa0a5e16ac337ede58d2f5049797755a9a6f1f09db5d474e541139b6b235560892acd1f4dc3eafc7ea2260946d75d907255376f8b31665d95e834dc4de8e4f8c14952f6ba55a6ff)
(br 157
(br 97
(k 4 7 0x306de9faa74f4c46b97687a731f)
(br 101 (br 135 (k 4 6 0x15d7f957315b47fae66f85dbfc9d69adf4f) (br 151 (k 3 4 0x34d2737d1d) (br 127 (br 111 (k 4 10 0x5890a4c98252aec67232910bb2456669d1d39) (k 6 15 0x27422d4a539465993e429222f49f4e9322cc9f51562bb13298a727e8bba7a6ea9272a589c9e5414649d51896166bb28efe3ba4ec124a30446a72a95d8c24e8fed3)) (k 4 5 0x5bd451af372f24cc9519)))) (br 135 (k 3 3 0x69d3c9cad71f) (br 147 (k 4 7 0x4953735d2f1539299e6ba6e37d7ebb) (k 7 15 0x1672553c8ca7a92b5c5dac6a39069c9256b84ed1c25d6641aee9ed32fc7fade17a5bb4c5ea7ac161ca9d2d6f4fe4a14e3fe4aa98ffa7b4dfab585e956bb6fc7c8f99e6f8994664aabcdc29e7247ca76ba3b2f)))))
(br 105 (br 177 (k 5 10 0x16959e8e26347a5c1c52e0f3715383a332f1fe9b9796554fa9c7c51d2f5d59688a3e6bc9d0f) (br 181 (k 5 11 0xcb297372cc2ab7b52d69a3a7e8ec1c3a9069ca3b2f1255e5191975553ea69bc9d0f) (br 185 (k 6 10 0x13f52c50547bda7e4454149539a5c7c3a9066ba728ecbc559964e4a3b5d1da5c1c5da6e65a966bc9d0f) (br 189 (k 5 10 0xa39fe8ea5307222949fe3fe96b39af374bc4468abe9fe9b9113fd2f506a71f23f0f) (k 7 15 0x14b18b66c8332d3fa38a094e4f6ba98aaa92d1d1da5c1c65a7e2a69fc1e9737156658d751d1da5cbcaa93e2dcdf5d9569f8bb13992a9eb3176a71669fb5c2a5696ba56971f05965925a5c9c53b1647d3647d4fcd9770f))))) (k 5 10 0x27a98a4b2720ea9a533f4dc6b8b28ecbc4bd1693bfcb697a8ec3c53d314964e9ba1ebb)))))))
(br 149
(br 74
(br 111
(k 7 13 0xce294f2c291a28a24609131128e98a3a44a4688da44bcb14f6629918265852b3c892c5562acb72f4cb2b95340888a46b4a1f534792f1acb18d93a5e4a11668b5911f4c68e5b91bacace898acd158344d3791a5f19)
(br 105
(br 140 (k 5 9 0x9911e40a6e4eb04cb16747e8f1b26e9dc4cc6a1f2f) (br 148 (br 84 (k 3 4 0x14244d349d) (k 5 15 0x4bd072dc2d0f69a534babe81c4b28f46a3a0fe53d9d2f7ead49d16a5351d5b966c907633ab2bd)) (br 152 (k 5 7 0xa3a3b0727afd1faa5d14a395687cbc1fcab97a671b) (br 180 (k 4 5 0x41ccb3f51b145a6a3759) (k 6 15 0x11d14a893361b70a49b2442982a90535922c974679b48d574bda28a6afa9e853a2eba5ed151e408cf24ca7294892f4a95593a47caeabe2264a99d1e3759)))))
(br 126 (k 5 9 0x935a962515292ad525153d1753ac316661af4157314a552cb29a4f497a8f4598aa2c1) (br 96 (k 6 12 0x9fa6e1627f0dc64ad636445314666620f3129c6b23a8f5789d87b0c3993a26eaf35c8f275270b11b515534bce62647d4751e3293acb15e93864d65314668a17481328af4793ab3) (br 101 (k 0 0 0x0) (br 84 (k 4 7 0x2dc99184b15ab0c6191e4da165994ec9) (br 78 (k 3 4 0x5b9864a622b5) (br 90 (k 6 15 0x2c85351f1b4bd1141c853c8d2126594c86926562c32f46c48da4b5911b85618c327d268994e85966c91519291e2bc7f43e0e13257a6eab4a622cf) (k 3 7 0xb148cb72f49b35d0b)))))))))
(br 89
(br 148 (k 5 8 0x6fa0f5952c6f9525dac52f0cbac9630b0676989d2c5bf13) (br 162 (k 5 10 0x2c45a9822c57a4ed64acda4ab96d6d57f32e5e9da1739272a3a5f3116319) (br 85 (k 6 12 0x22cfd07d27d1f2f5826b99e5ac9ca590e56ca732e7a97a26d309d47c6bac88d2759958a5edf29e67a5e29d274bdbf8b) (k 7 15 0x1635d2a4bd16a7e8b56097a6192f27c9b64a26658539974b44d1926cb14e8df52d2f47c8c93658a74921fad344cc91becb226589369d2b87edc46d16265a26a91529d32d4ca5a7a89a3252d6334c8fccd2737c6fa4f13a9a048c82756ab49fad355c85abc58a26df49ea68f))))
(br 79
(br 137 (k 4 7 0x9ca4a2a3474a636d3196df28e8da3ac1) (br 88 (k 4 9 0x4cdbe4990654976cb1594653165b04d7) (br 158 (k 6 10 0xb519660aa55d2b298a72bd142810bb8da3e85a3a87236499765dc6f659048f855b2cf24f1366f9766b) (br 53 (k 2 2 0x2acbb) (br 172 (k 7 15 0x34c5593a3ea6247b2c0fad35aa6cd71765ea846585dc6e522eccb26e16870df36836b2cd79996a2754523ccb8785c9694a36867ad4b73e8795e89432e36a993a1af1b47e8e9d8df20d5f41e52331ae498d78d97630487659045d95665942305ae4f) (k 4 10 0x10b46c7b2acbb32d771965e8c65da169b47d1d))))))
(br 84
(br 137 (k 3 5 0x448ea53b4cc1) (br 88 (k 4 7 0x2528d9facb196d70a2d65716594e276a2c1) (br 67 (k 5 12 0x1d5925595e5eb4c69912bb2622c9429b89b3e8ee419122654ec310a8391ed726e2754e47956c1) (k 8 15 0x5aa9c8f20caf14556d29539aec346cab1a687b2c65945306b22733f23d5f17a5a9835919842a9c8f11e9eb2ca12787d23d372b2cb145aca2294a9ca1dd9514e49894311236838c3889962f4a560d673e445795156953551196838b529cd723ccb8887d2958359c88acb2c8f15e9b18647a87062227ea9c9b27e9994f43eb2cb286ce1869ba6c8f284a711e99a9e87b2e9635c7f23c2d5a645a9c9b2ac87b2e5e79))))
(br 64
(br 77 (k 3 4 0x34c912bcdf) (br 107 (k 4 7 0xa730c61a16498a529da66095e8b) (br 69 (k 6 15 0x6191eb508fa0ec323c7142d6acf20cdf29427586bd2bcc90b5325a65e89ea3ac137cb72f4cf5595e083326ef3d21d1321616a7) (k 4 8 0x30c8f2dd253f4b53246095e5a9be85992a7))))
(br 59 (k 7 13 0x23cab5151b1452751b2ad0e2ae5e4656289dc42653a479594c68a2eccb304d78d95646cab5148b5d047ad586649fa699be608c12ecd365964619fa6f9765b94a649966d1566087eb5d76176a16189d6584eb2cc930d4e2d4bb34d36bd) (br 54 (br 101 (k 3 6 0xbb14a4e9fa5daf4c9) (k 6 15 0x4ea6d1eb52acaf2dc125535428f1254d9c5a65b8c37e8c344cb76f95ebd17a2f5364187921d12bb06b50b3c45b245167a94a5e3c90e4bc94a372517c5bd6c97cdd7ad7)) (br 94 (k 7 15 0x8f9627ea747e91611e7f225564eb4c9111e3ead46f9fabb2dcc90bb112aca728caad8264a9c48e9629c87ac92529d379e8ab97962d71236b83fad4bb6188f27497ace43bf5a69b1625b956489364e4df4e89d8789b275a62c5fa27576cb) (k 7 13 0xa1324fd1f491b428dcb51d13a8d8b730c9d46ccb2ae5e5149d18265c6cab4391918289588d389dc44d9961be97c64992253a2323e91250d4d1e11e989e5191a6a10f28cb5c89558c92246fa84d78d82693b594c68a23c4d1d47d2d4a11be609971b1ae5aaac7e8eb4522d74132b510a46a85862d44d91241aed92679822d4c9294c16b8c12959659)))))))))
(br 159
(br 89
(br 127
(k 7 13 0x14ea337cb128e3a93a13992a8c9551c9d9d976d30a34bcb2b0853a8c9d1824e922df28e4eb4c1bd46bb146549767eac676cb040abb254f555b38659a64baec910b2c9a7860952bb2f529326e614ebb34cb56bc8caaa8e4884eb05765e96f56c92a234f27707648b52eca0ac2c12c5af3315b6097a305115d89517d5b6984f90ed349cb394e4c69ebb1cd970b)
(br 148 (k 5 10 0x4cd5337cb52bcd31be889fa3245ece4abaa74592a33234bc88a0e2ed970b0cba7a3327) (br 78 (k 6 13 0x12ad330c1b5324495235eb24f4a332d539c8cb28eb8a55398cc8c9e8de588fd4463f331968ccbc9d8cb4c95225ecb25633272728c9765e99e584b165c2c5546f2c6669c8d38fa3b07) (br 162 (br 64 (k 4 7 0x222acc8d3356c8cced0b) (br 43 (k 5 11 0x1365dc8d5b24b3b4c46f947332ab2f49d072b70b) (k 7 15 0xc12c45d962a92a2a0a62c91825d96b59464466e6566fe4663e9799693a0e59d07859cc1924127aaca646d91a629997f9792393a0e8587c4c96154511549334bd2347d9247d0b48d2fac86d2f6322d132609620ea8896b5551cbb5492342d9248d2fac88d8c8ec6497aaca3249))) (br 169 (br 50 (k 5 9 0x20e65ccc5acbc30e3ec588b26cbbb9c8d2720f0b19e30d334bd0757a4e27cb7699be81) (k 7 15 0x34d1f15561e0f3316b2f18b5b555466e62ee3f2349c8ca7a83c2c4644ddcd4f91a76999739793326d4b34e0e9385e9935b2fd0785a04a390742d2724a7ea059242ccb4f90b5d8b4b9a324ce0e2ee3e93a160ea64a732349c69c2d023b064b04a945946699be46469c1c8ca0f0b49d1f3992447d5b4eda699a5e1a66fc7d8b3164ddcd4f91a4e19d5741c738597657)) (k 5 11 0xc134cfda58a3c945f29d163d9372356c8fab7331526097a5f99f0b))))))
(br 79
(k 8 13 0x44b04bd324bf04593260c6d7e44899d653d2fd4ebb049b2636679be9b04ad4dfe218549be53d6727576ff51a4e4c4655161e1772523ac11469937e3628e2c5af1b43e66cb0a95395e589765e97e03ea8c935d85c4fa44a8d52ff1555d92e652759613acb0e635a9c32afc32e7a29c737e97b7960c2c5e95e3fd0f42ece16a775ecdfd689b29cd7cf92942f2235d1f15e9bc183fd2998aaacb236d714e4ed414ac7c87a3e9bac8659ae9bc6d3323b1f49c53c2e7a17acb29c2d636d711b7fa1e40a6d0e17a4eb2c1f4b54963693b5d46d3)
(br 103
(k 0 0 0x0)
(br 74
(k 7 14 0x474659a72905bb4cc332dae30ccb87d6432e1f19196304791cc81698a75ab245f982236a5a76918a35ab5ca3a5291ac24c9d48fa0e60b24585518fa9e98c3d86304a1859311fabe8f246b5d1d2448eb250f659374a51b3fc6122475275a6a9)
(br 69
(k 7 12 0x10728da65797661a6c2ecb769a668d986d713a5da16a715328cd336b237f8bb37e363985119d5910ed74eb2c5aafc1765bd6ca36b88519cb128d3642c5d97d7e1469b224a12feda2ecbd28c439462535b3e936d7176bf2690b474c926cd71826b96e64b4c5baed4e3fc9d19246c7329d7e58946fd43c3e8f25faec51b4d96a9)
(br 64
(k 6 13 0x2763d8c921cc185a9c1d5a67d1a633a244b8fe6496a5796e2847d2254653926d70a343d8657a6cbf06b5397e35cbf61a36858fd4d9371c51f12ed726da6bd)
(br 59
(k 7 12 0xc312e528b77f8c137d3acb1868915969992a117685986a724669a6661b5cbf19632d7e47d1b619ae0fa3794ecb35cc35d8d78789b2fc588bed7324a742d6a0ca4eb2c61b5cbf6089921c3a91253a8da6a9)
(br 54
(k 6 9 0x28da69b32469a46999865db5c4d92e4eb2cbf10717d1f5091230cd71324ed46bb2bcbd4d8bb5f8a326d2f2fd96a9)
(br 49
(k 7 14 0x24d825b9223057621d9261a9d1f266ada761f636d71869b11f5da164d986bf0a75197e0b77fa6e8d9f49dae8ff1949da7986cb0c38387fa4a5ba3ebb37d0b30d4e30dae46d0b30d360fa35a8ca90897f90e39a9c9b1869d658cb37d7ebd)
(br 44
(k 6 10 0x28c97146439629b1464d8b14dd86bf1ae891622527f9f5464d839aecc15fb2c7e8de5aa8430e0e112d342cbb30d362edae2c4a95544da3a730875194a54936ff6590b32d7ebd)
(br 39 (k 6 13 0x4b8c34eb2c890c3839aea11964a586a72fc1925796a5bb4c9dab625b0c5baed4e448bb14ec36b87b0fe53b0d7e2f49d0ff4a65a3c9f4538794b92665266892fd96a9) (br 34 (k 7 12 0x29d0b10e32aecb11293fd4ea31a611b1b3fd296ba2419586698a364a6c5da7a3fc9b22546979314a562cb0876094621cc94d87d55531305961631b4a4b52bd86bf0fa34d1aa110742cbac8e520fa61a6c6fa4aa12fccb8d81f63687a16cb47c65a6c5d9464d99685a9c61996bf3989b0c12dd766f936a735c53891ba88283b2dfebd) (br 29 (k 6 15 0x53aecc130cd7262cb136619f4892843fd4e658bb30d36448d33249b50a8c2ed4e5187d1945f65912509044d9972f15e264a7224c95da1622582870a321cfa53936b11963d9464d96a1d4b12d586bf) (br 24 (k 7 10 0x274b12947d13761a165d96ea10875da1661a9c7ea0e5b9969e8d325c9d2ed0e58a6cbf10b538c12dca15d8bb6b8d32d4af2f44caed36658bb42c8d8e660b2c32dfa3995e53b0d7e26ccb0fb995452910562a9) (br 84 (br 19 (k 6 12 0x8592628d8669a9c34d4e5f266ada768db5c61826942c91f4d730d469b4bc39a367fb2c6590b53936b118246d964d91b51986bf) (br 101 (k 5 8 0x35c891f40ecc4b14bc8d9fe4d912a323639982bf) (k 7 15 0x518e65b8ff3706bc8d3b6192623f3313db9c8d7621ca3698c132616a70d321d2f539625f194859a69796251a245d95e619923d8ce1f532978c930d4658a6c5e90e35c9b51a8448d275d8a38da164d986bf))) (k 6 10 0x9da63e9869b27691a662dd7661b5c5d936304af41cfd61a16a71251473330cdf8d87f2448926dfe26ca7146df30d3acb186659bebf0bb30d0b4d93337c8930c9b65851997234cd0b5397e13))))))))))))))))
(br 94
(br 179
(k 8 15 0x30497a3b7917960a4ac914792883cee6297a66879254cd3d91a275911d566636910b9ba8e9ea5e4be275126e48ed248d45ac90764d048eb2aa6afa4f71252d7dbca8232cdf266d32a6d36124a9991b48d5f4cd8234d5e87859b04a32dd762fdbf19166578b746d76136579670715e59cbd1b1364a966a3166b709f43e4abfa6e8f699074dc8f2cdbe266c943d0b0ae4eaec4faac565194e64a42d4e42eb637e26b31be85a3669898a82acb251951a55821ff4b29e97ccc92c6c3a9924fb4c918225ff255fe36bb2669797d5a5338da26df65899a36a32bcdf2d57f53)
(br 184
(k 8 15 0x6249894234d6aa8aa49ba365168223654b0662c9034cc5faa6da446e4a2ae83ced0f4bc97a1f4f988c19ea27593322469a2492f4de4b19071185a6619826592530561182bb0bb245425aa83392c830d4246a833962492b49414c4978a1baa969ea2739348d322caf2ec9d244c1448c344ca732cc1548bb5745dc4347d8248c94226b2b4a72611774f27ac2ade5fd0412aa32bd0f60976a712a5990b53976b56484eab2d32ee3353)
(br 189
(br 169 (k 7 15 0x42d4e3fa36b52a45baec5da2655a164cd272ed662cd12146b349cb743cab4789f28cb74aa36c113959976df13b4ccab46dbe5496abf24a4954b4cd27609338d9294cd4746dbe49d3d42d76cb09f8f8ab839071523ecdd1e1772525e91dfc8fd6d6625494c1d1b20e35a6e8f2b6a34d92f25ea5bfd0b46d96d325e9d93756e4656e3620ca92d62644c9b3f50787976c3) (k 6 14 0x17d27ac92a57910744d73192a35fe4a51d2fa791b44ca3c8e7b595556921e89992b4ab34110b4757d5571247555bca824753d506d36128e4faaa48ccb3fc6bc6d0b44d828792f698b15657719))
(br 194
(br 169 (k 7 14 0x10b5396643d86b52fc61bf461a365baec91a368990f4a8ab46d7edf0b1a96a32acdf49c6fa4eb38997617687c95374c52785a36c113726c952cd4641c92a46a08d71fac93747c9b28ab321e892765e24ab325537a5b4c60a961f5259387d8d86493e8b0da7d3529cc95a646c4e94e8dc8cff6f97546d5952d76cb) (k 6 15 0x7e98331097b05752fb2598b25b924b89262a2de581312bcd8541131b0a8369276a3a829793b51d2f8da463fd0f48c9da7a275928e9ba3685a465650f49d2f4de4b19))
(br 199
(br 169 (br 101 (k 6 11 0xb12b2a58611f64e99a36c12666194e9d19230dfaa91299189189aa24c636df31ab09592c9374ce96d311b9eb06a5ab2bb) (k 7 15 0x8db7cb543cbb0ab276728cab22ccab30cbb2332342d4e42d2344893c2d1e8d92346d0b28d2ac1091a6685a1ea746cfd285465794b56d132df0b59976c90595093d4bd4b8fa6e41d374794b2ad0b274bb59b4c8d9865a9bebf)) (k 6 14 0x28e97cdd3d27a9793d91927cc93dbcd849ba7b6914b30d1bafaeeb290743e3a97cc4b793db49934113349d82a6a4a8d91e5792349cff46dbe46d3397963554912750f37e265fc649992f8da2759))
(br 204
(br 169 (br 93 (k 5 6 0x7d2a46199c506eab11974b2662de3e2851f8da1f59) (br 135 (k 4 8 0x276a72ad3325e99a46c33250b23ed3) (br 100 (k 5 8 0x85a9c93a668db2cac912b323e928c2d30a622516fd11342d4eb5) (k 7 15 0x304df3f417d82266c151a4e8d91b5791346dbe5649791facd55a653d37182659be69d5513cd99f1b569d48df2aad32c2c1c68af216d337d1bbfa0c2fccb284fe2853a42cc3538bf52d133a85497ea5a267556469996609fcb33913a548b15d4672a48dd65820fea323f596997e9f)))) (k 7 13 0x13741d0f23264ab2a325f7f0c951ab3690fa6fc9c8d93a6129e60d62586ea46e5e464a9898b55fab2770a99885a942a9b0ad2a0887cbcbf44e32505924c513ac94b545594c4aca4f3b15741d1a2cbc955226d26492f2fe324c4bb58d4b48eb2474b589acc32d3723cb3518ff5893b506265f931506b29f))
(br 209
(br 169 (br 101 (k 6 9 0x93a36a327448e961f64e2ac739993123e36c10fa49d16998fd4cd3992b4c27d55ac9475cd2355672949554c6d2df246a3a6685a3693a96bb) (k 7 15 0x59ad4fd1fa8daec8f946116a12245f2acaf838b51f51e12afd23cb713aa35991b43d234dd36d32365db7c2d51e2cdfa5d92f2cd13255be2ed0f51b0c91a162749f2667ea2491094671024ed647d598b1216a746d1e42c9f1138d2454714ec943d2ac12366196a538ab46dbebf)) (br 140 (k 4 5 0x8dccc89cdd3125e55a6f41) (k 6 15 0x1310a5a5e9eb057529697c9662c96048dafb892a3791fb6924a9e8ff988ff9793d8d8bfc953d91a27592fa536d264ab34127a9893d4bf124c53dbca824c53767d912fd3d27a492629eaa6d361)))
(br 214
(br 169 (br 97 (k 5 7 0x23e9baaa832b25ad592cce4c4952b4a329cc3c9b94ebb) (k 7 15 0x166b53f48daecad91f2248f389064aa66176794e64a2cc8fa6cc24966ed312559a3e47a6e4ab7c35a76999569894b5da160b339465311125a939165024ed649299d6632464ac687d6519217314ab0446c97a4e83b4ca93f4bb4596f2972f998c126d3934cbb9284b27cbb5383a976592b294ac5776fb2c46d46579396f96abf)) (k 6 10 0x46464d0491a275911d98897c6569326824ed2344eb28b13b5651d98a3244e829f1924cd2f52cbfa5f4f41d13ac85fbfd4598897c8d0b44e32b3))
(br 219
(br 169 (k 7 13 0x42d4e3f90f61ad42cd869bbf45baec899464792adf064a7287c957f838a0dfc99a1f258f8a10fdaca5f1f2168facc255fa51a6eb626ca99bb4c47e4a2fab628cdf49e261bf131767fa6f2342d4e224b1a1e8fc6453b252ac12366196a46dbebf11661a4a4e8c349491d2d2726f332671b6088b49533699514e429eb36113144964b14a5696f853916ff2377f24e8db7d76cb) (br 89 (k 5 10 0x13b42ede8f20e89aaab4a628cbfc8caacaca748ead244e3361) (br 79 (k 5 8 0xd723699a26ff113659464d9a68f169a3979acaac5657960ac29d) (br 49 (k 6 9 0x8f5145d9bf1b1ae5fafe83a26ff1aeab0d650a74c594e4be0e465595e6262a519325699bafe43d2fad97e77) (br 39 (k 5 9 0x61a66d729cbf17f5b23685c1c8cab3131ae5f94e46eb646d0b8391b42cab2ecd39b8a95662677) (k 7 15 0x2a2c9605895e4bcd85415a458a5f192f2cbaff592fc54ab31311e49d4b4bdaebfae653854a74ab46eb65f96950559839192a55989a2c5067a5a56232e5e5feb22a5598997e4957f21e97ae6bfb2ca72df5b2fcb4a82acc1c8ca82acc4d16271a65d9868da165a5415664643e2646cab20e899a483a265fa0c83a27a124689adc8cab254a75163b))))))
(br 169 (br 101 (k 7 12 0x30d2522d5146c3eade48e961f64e99a36c1116a7a362ce6644d1b6194e9d13927cf2aa9927eaa41fcfa4be6641d2727d1651c9f6a53992b4caa9474e5550f453e343c92a5f99c5a29c9d09253d6529b08519fc556b289a24b25a52913f5958b7c252b12a6ea48d1b9e91bac8ff4ce96bb) (br 95 (k 4 6 0x11b2a4c32d4a72768d9565894edf) (br 96 (br 74 (k 4 7 0x564a0a2444ec646d0b44e8e87c645994ec9) (k 6 15 0xa5a3e58c943ed6c939bf1318b89a0e98a9635ab652d669d858a968face6644d5628d0f6193b43d1f2474b4f57621e8c9f616a7)) (k 7 13 0x44d3121a8d4e85966b53f45196e8daec274a32a5fa43d6a5db0c0ce9d2c4752ed424ab7c97a368fa9e5988f967471d49f25f0f3252a27287c1ca3b5287c7cb0a3f4f928c6ac2a112a97c7c51acc9792a9e90f51a6eb612a8c912479f49b2a66ed3)))) (k 7 15 0x32454cc48ea9a91de5816244f6f24bd0b47713615049eda446e5e8997f191419e8cb35d6211b7f9564eb2d0723d464953341d1bac97e464a9566269f08e97db09e55523b51bc8df2dd0720fb12c3890d54d3f449226d24cd631febfac7314bd4b27b2344eb21625fab3234bcff28f1342cbb8c88f4bd2341cb4a324ceb25fbfd92b3)))))))))))
(br 137
(k 6 8 0x17eb7a3ec12ae5f9393244bc876352d82a31553252f2ae5ad1d83271622733b22d824e49b6789f4e59620d86df)
(br 133
(k 7 11 0x2a4a592d57a4ec116799aae41d5f59e9693ad460aec28d272ed82bf0b5276964e66693893bf55e3f53928d76cf0bb9895b20ea325499a5b3d11e83d9cb25cd6717ca3db55b2193351d27b0907a5b4c51a4e29e4fccd275d81acbbacace59585a6cb)
(br 131 (br 157 (k 4 6 0x13960cccb51965fb7cc3) (br 101 (k 4 7 0x2c5be6793f331a72f19f4b) (br 97 (k 0 0 0x0) (k 5 15 0x2cac2d32725f83c9462586e399fe831d53962da68b19e69aaca3aaa9ca6c4e64a8f8af62e674b)))) (br 147 (k 5 10 0x2d6bd9565d96b2acbb69d3d1f2664bcbb69d6c5da669dc942a5474b6c234c96b7e5e33e96cb) (br 143 (k 6 11 0x23c8164a8e56d0619cb74fb4cc31552449f6099e6492f69ccc5fad25ecab56d0634cc12fcc3a3922df0e6888d36f8756093a34dfebb) (br 151 (k 6 12 0xb1a8e4d919545613a93ad32fcadcccaaa8aac899adf6b5eccb56cb234cdf55d7b32d5bb08df588b54dc8d4b) (k 7 15 0x6fd6c2feb65ec65e1d63bf947b98bf5cd47b784cd112cad7592f2c6cf575252b15869e4e455597632b6b5997331976fb385f93967aab675bccba58b999632cc2aeecf25abc8c32cc12fca75d8cb6f89526c75274bb698df55e673b))))))))))))
(br 126
(br 139
(br 97
(br 93
(k 5 8 0x11f0ee459ec484bd91944419424d9ae6d07747d5a2747753972c110f4d95e53a5ccf)
(br 103
(k 6 10 0x8f0eea72bc52c4091f3b147436ba1eb50d24c8a32be524e8a347ab49190f2ea6a94ac44b9352cc938e95a59c9b29e1eb9)
(br 143
(k 6 9 0x17f2969592b4bcff3313a13a7b23e9641e7e8b23a4191d99a5c4d45ec8d334ed5a2875b26d064a63a48d352fb5144656df)
(br 88
(k 5 11 0x58c4d65291cac48e56aa8ba750fe4e8459724eb7d1b83845ca4995994660ab44ba470f)
(br 83
(k 5 10 0x4ec8335d2b292586b6838c99e89ad253d41e8a11ca11acb34f5075ca573319699a5729)
(br 148 (br 63 (k 3 4 0x2fcd74fc97) (br 58 (k 4 8 0x29651a7a90cd48e9ae9595a9348cc9) (br 53 (k 3 4 0x8b28caf12395a3adf) (k 7 15 0x8e9af5b1ae8ea573309528cbf6a57f568a32fd9250d4f52d338e9ae95a4c6489d6ba564315a6ba3a2a4af2cc8eb7d264d1165495e6f8ad2cf2b11ed7166adb431d4e89b23d2e5708f4e89d4bc8f2fd162568e95a9d6f88f504bd1ed235189323d2e61)))) (br 153 (br 63 (k 2 2 0x35d2b) (br 58 (k 4 6 0x52495cb51d5444ed0521) (k 7 15 0x11d2e48ea43651728dd452b4f42cd5ab1a3a87a5609321d5242cfd6f57d0f6ba746ba5635d3a431023996a32cbf1f63643cb35c883182d7116b32bd3a4d1be8792b5788eb7cd74fd0f2bd3a5717e6fa1e958952ccad25659ae53a61102399721a4992e53a6b))) (k 2 2 0x4acd7))))))))
(br 101
(br 84
(k 7 14 0xbf12a52d234ad4e37c9f28c8d98245afd773d0aad5d6d29d2b9ea5a90ac4bc8c29e92a90895444793a8b92cca7449212553a1bea35d97e25a90d550f4ad63332566488929cbb518d72ee424a97e58ca49fa564b53f4dc6bccd274ae7a4f49d2feaaa293d27495a48c92ecd74ae5225aaaa8d752fe3b0b)
(br 111
(k 6 9 0xbb09d5189d2ed0e4aab4bf27a2765227479678a327cb35dae423cf24e9693488f448b327c955c97f4ac9f94ac44e929588891ed2329576bd)
(br 93
(k 7 15 0x8335c358ee51b3c45d3d5f236c3a4e2b516bf0ef0f1ae67abe50d23a78835fa1e35d4f43cbf4593c56562439275f8c1908ad45964878f66797e2fd0f33d16630999af6f37abe8799e26693a94a35f8bf459b427572488cf25cb9649621277126653528a5275829f2ceaa9ae1be9ebfabe28d3e87af4b69062e529b78519266715a5195c7767abe2e4b13549d4a53eb3)
(br 96
(br 133 (k 5 8 0x17f494ac51a1e93c942049f295926ba573d0c92e5464a97f1d) (br 88 (k 3 5 0x908f36911e890e759) (br 103 (br 69 (k 3 5 0x52a048f27545) (br 59 (k 0 0 0x0) (k 6 15 0xa744ab24889164872a32e5211e45c91295048a05464792e5f9725696451a1e6311e6d14628e76a991e9f))) (k 6 9 0x13712a59ae47304fccd121c93d349335ca7452d232959252dae4fa56514a4af25693e352744fcdeaf97e4fcde66a7))))
(br 75 (k 5 8 0x2e45c92667a8ca529c42ccf29d46ad13a11e53a8e16bd) (br 72 (k 5 8 0x2c4bd17a8f15a4a94a5ea045eb541e52942d7a53889569629d) (br 69 (k 4 7 0x8f46c13f295e9292255a588d29d) (k 7 15 0x11e611f54b0bd2b4b10a47d33c9ca712a58c3c99a1e35c6bcfc99c3d1b1ae9fa1e35e363db7843edf334ff26173331733f46eba2752911eb694e4eaccbf2e4b12f6961625c97e90e65412f64ea314a24d725897a2ccb129487ae53a731ae8785eb250f35d4679112529725384eab44493ab913eb129d4685))))))))
(br 133
(br 148 (k 6 12 0x2ec5c9bd59204519765fab4b1093acc59a9d469e893a8d3d579525d859aa4bb5fb244488b6792724eaf599265db5c2a9624b9725d97ed5) (br 142 (k 6 13 0xb93242eccf2fd4b2f57246cb9664bf64d449fa4e95de4354cf5caf24cdc44ad2da8da420eb34dd555e543518bd35d0e52d2a4b53b4dece495375fd2424ede4ea6f41) (br 146 (k 6 13 0xa352c20e9ba8d925c962af045b269687a9c60aec282a364af449d8259afcab8c92ee9653d41938a787b3c499365996a2cd76d7) (k 7 15 0x6bd65690d75549d2c6b2b4cdd1f4ac8da3e9b85487daeae2c9193552962fc9b2cc9329d524eb5c2cd52aeaeec33d26e99a96b8864af2acd75719ed44304b93550e0af59d6d37518ace3461685515f85496aad91b49f42acb248ddc4d526ebb10799a4ed726693cae7b490b94eb6a3a967566a2589655c495d25512ab599ed142fe924de7b41))))
(br 141
(k 7 13 0x5f962c10af25cb52a652c91526a8a34e97ed70af27d369ba5609f438d614abd51a6c27e7aa5cacb96483ba943bc8d7e2b462c9ba7a5908c35b3851aa48b3e96932686bf4ad822de8795e8910629a6651a945293221d525eb05aebb)
(br 93 (br 149 (k 6 10 0x9a993514a43daae4da866f8df50cc935d2c52ab691891a9cb3609be515374a5926b8c935cd73d0b32e5aab1) (br 145 (br 94 (k 2 3 0x12949521) (br 84 (k 5 13 0x5e57152d275a5599e9339693d90a53890d59eab75d182ad) (k 7 15 0x9d0bf4f506dba6657cd49b9ab5d0a9ace7a94a672125a339822e529599145393c285062e4d528b29599649ea3e21cbf41921ba91f998af0f4df485712fcc915e9997ec15998c4e95a50936505114845cca525599b4398671ecdf2b6524e89b29daa8b))) (k 8 15 0x15767a9e4fa3e6fb46b32ae35d4c6f9922a4b36b99ea32a22ccacd8e3e6255d6bc84ada9e8fa6e6a97a60ac42778d58d0fa4aaa1295fd246a93a5757250cf6b6354a34853d16160993550ad1f58252afd4e14a67d2457e7b5b2d667ab7556b8b92429ab3cb59bf772a29da8b931635b8f95b17a2a8b9ae95ac133e6f33166a8a7a8f91f4dc5f86ed9a4e6bd6ccf2ce29cd7ada6f7799d2c5fa7a274b95689ed6cad3589bb3d9356eba20ccf47d2e2bb3d4851f0ce4e9ac59a3e972b67743))) (br 149 (k 4 12 0x2975127d5f99e7d8719d571339eabd27172df) (br 77 (k 4 8 0xaf2c546cf47cbf2f4d5) (k 8 15 0x56c83a6f330f6a5ca417e75539425c8812a45b22d933d0aadcd6741e6647c4eade22d1d6a8aab5d67a297333b593347ec618b41d6747e668ba9824f55b595a8ecccf65551f4f4a29671ac874bcbfa48c925ed79e89737e3f3312737e6753ad95b2231f193290cf47d926fcf483a4ead95a33d5f2fd1f64851c1d7756dae8ecce96b3058ccc8fa525b4b956c5cc1d7799d2c64a666b12756c39d2e667b59d0c6096a56a3a5c97a6a9276b88fa9ccf64895504b322d214cc4cd933d47e473b))))))))
(br 144
(br 141 (k 8 15 0x34cb530c6098655b2cbf08f4fcaf618c3b589f5a8bd2d48931a9a90acb186579a6b999a745c982518b4aa48b244a35f551257332b2519732565883841a54bda1acf474ad86b10d74c8d72e4d59996a61891ccd9609960afc7d4ac8926cd3266cb4f820d337f95ed704fcf6d2bea4a99b2c92a6291afd162253312399a4acb5eaec2a57e5a92a26692aedae494a3a0d2b1354e8ead71365caed860fabb26daa4cc61973931865ea4b4b604bb69c7c41da64b9769197e35d3d2ed4947426ccb95a3a2d4a36bcfc47483152d74e8ea2bf474ad630748d86448275ae5268f074ac95ddcbb48e6729) (br 142 (k 6 8 0x30d630d337e572929665b3c9d8cf53d375de662ef3395c9c9d8ee4d8c3a3854917475d8bc93b554c465cde6723) (br 131 (br 145 (k 6 13 0xaf1554dccb66d7b4195548a7333053997795a6aa52ccb9ccf49cca44da9625cd337d97470df9e96237e532b) (k 8 15 0x292c133cd52f655935a5b5d392f6b5d8c8f89dbd91f5589ca2cab99933b591f5ac185169cccec616a55b5c9b29cb72ccb902e64a6fd1e3ebda58b5304b927a8fa52b323ebda1b4c8f84e90294a2c5894eab14ea3972b1dae6612e9b5ac6b962aba1b0c5e5991e5592e539131526fa2a549aa89f9bd1c9baaa17cd54fac66ba73412dabeb22a0a6f299982c49734c9d33e8e6728e7fa44d7a5b2c5a9726f8b3608df12aaf29c9f9bf414bd8628f3f4a4cfa7f3328e998fe53b7d9611659a9cb2a7aaac7cc09aa5ea726fca494cbda72b)) (k 7 15 0x2c6304d799aec7f22c35e669749c9326cab52c53e7612ab553e9699b4c99a4e2ed276acaca197750d3799a561065399e5dcf4619774727ac2afabaca49bcce460c15d98655ccc2ed8237cbb61cac2d4a7598b2354c6369333b9535f5294593ed38f865982166bb6bcacd317e25cbb60946559a69fccdff11))))
(br 149
(br 151
(k 6 11 0x12341c8dca4444ff91a3aa743c30c9953ca76991217ad330cfe30d39515be13ac38dc7c41d8660966b1)
(br 88
(k 7 15 0xb35dcc49d2168fa372950427cbd85a3629e53c2c85a6655c3d1b5488b4eb2c918cb56d3387a3edf032e4e5d8992a6669fcc454cb6169290b4d51f4960e2ee1e8d95d17a4aa24bca83995a6a2c11356fa6627e8397b298d85ec1cb33064aa08df55e462a2b2da495264b92a61ec3)
(br 158
(br 141 (k 6 12 0xa5b0c9b2d4d388ad2a8c7c54ae2a5ad2a8a4e9d187316a4d2d8644a4b290874d9426589b284cb4f952bb) (br 131 (k 5 7 0xdf4a469a7e999bf1f0af37d4e99c944fe66156c13555e266a0b0516145aea72b3255a70b) (k 7 15 0x324d527e5d898aacd52a35327f298fa6e08657aa2555aabb35cab176cb7fc45274942bd3349d665481d49d47e8aa9acca72ad824cca926e93a3ec16b85755e93a66c16a8a9658a9a6ea2d74515295991f45ce5a616a5cacc7715d6a982a927c3fabe3ba3ea4975770b)))
(br 74 (k 7 13 0x839874b444ff13187a4a839fe8eacf3306196a9d226369189d2a60f2919da59515a51d98a8a9a8c3354a6d2e2234d1b94c7c9990a28aa0b4cb5ae90f54c2c41cff4769646d23153079488da0f29a89351aa6bc4434e96549ab298f85a9375d2a6179114e4e8a752e524c5450a2d2d865e9ab298f87f43e1783) (br 60 (k 6 15 0x9d29c6195659c7c5a93a429530b16a17229a663e942499aec332ca7549514a49d4089d32ca75e888c7d2741d674b) (br 67 (br 193 (k 5 9 0x99aeccb26c5da174313a53976c348cb317a99a522f63e4a5021366bb0d3329cbb548bb41d674b) (br 200 (k 6 9 0x34c6a9924ca2c41da657976b306fca531c29aabd11b42d2394a5a42d3329e62a923e6493223e670ecd55e92947d024cc8dca55223b1f41d674b) (br 207 (k 6 13 0x34cb94dccb99a75232cca71518d9667fa468eaec5e84da24b9599530b366a9b2644666919671f2a2c6af241d1d99a52304a72f63e4751f4a50248d53186a9a47294cd5247d674b) (br 214 (k 6 9 0x123224bb29c83ccc5dc6f26d12949730b1425594e609335e93e59c7c34d164766653a522f63e4a51f409674b) (k 8 15 0xbb29d0b2153514e8595659c7c47491ca53a5390f4a47fc6d76214bb274b5304a98590f2ed1b54d9314e4f9773348cb38f89449aa241e6653a522b4ab2849b29c8d986bd8f91d4a51f40888c7ca706bb0e3691ca483ccd520ce9fa4f1f41d674b0c13254e618c34d9426592341c4d9871f42d7a28264af4da37c8b3b91f42d022ed1f52d665d21e8d9232eca794a6626c9facc8b2f4a98589d2eca754d934cd232ce3e4451d23b334a4569424d94e30d7b1f23e94a0498a9246e5299aa483ace97c91125d94e2eca7b29079989fca5315061622c8f29c9f42cab2ce3e2cc8eccd654a4459ae5395659c7e97bb))))) (k 5 10 0x41d1b069add9337d7661a368b18630d1b45a042a7118fa0eb3)))))))
(br 94
(br 133 (br 156 (k 5 9 0x12528654b24d335428e66a4a7e938a75796abf2522d4d39f925176934b) (br 148 (k 6 12 0xb795233a865bc67699aaa31929f9ab4b15e9f9525aafcb110228cbf649fe12399a9ea0b2cd52de6ab4e7f6724a91854afd9353) (k 7 15 0x1512fca8a8779225712e44a96f19c87d0d4650e962d57f492ba48d5f49553bc860ac4bcd2d12c4858ad58929ed25a51b47caec96ce2d4a749459b8a7e2d6166671b23654ad4a72ce51a965fc969331065918226dea197f79324b09574992d04ae9695053f2e6462fe8e62561409412fd925ad4b63cbf1375197ec951e931d))) (k 8 15 0x4a4bb0b9274894fe6652d475dc8c658d3928a1a6e9b24a99b2c4a535b7a6e7fb5c30ede7fabf4b12565a8d7616a99cc5254a56213f2bd87435acb54dd3b1b1960cb99ab72353898c6d2356c53a8298ccd6235cada6ca71965094e4da8cb15dc3c4d6468d82ce4b330c32cd8f1677b99c8d4e495414c56248c54b0e45c6c954bc21ca32d6368ea5e9d26a4cd872d63632e4ab127e8ea46a794c1c7fa36107a5b33595c5514c64a5e69aa291b948ab3249f2cca705d96759998c34ce36a1a1cb48b244972949a51e56929cb8a74dfaca549190f618d58dac434cc34755199a866fa372f2fe6a1524a51d4e53a5f96253b0d232cc274752255937d2a474892631ba5b4e7f1f))
(br 89
(br 164
(br 131 (k 6 10 0x69b5d7f32424dae9c89cc2d41a58c137e769fc944ed9e53cbc2734b858a5c2e76a190b30ece5fa5e4be531d) (br 142 (k 6 10 0x56d832fc9d97d5069e65a862e4ab13b612d6d524b29a593f4b4a7a768b55c43aeece354ab5fc2d2f) (br 133 (k 7 15 0x4ed7d4d5067b272aea5d0c64d2752e4b3b4fc2ecc935d4b92a82aaccc93ae699aaaa5ce4a5830afd7552e4f312ae5453d55e9650e665064f2d15a5f9a66a8af34ccb2fca9355ae21cbf28d455d957336bfd6cd719b92a9f4564ca453e4ea192750d4b9c93f49e669e864a973353e5311) (k 4 8 0x17e94a5f3350ccb0c925ed74e56399c9cc3))))
(br 154
(k 7 13 0x1825c9773324a5db4c2c6669d94b26ccb272648cbaacccb14f6464cd3b273239486ba7264aab3350c4e66723246a1936d38fc1d272669397e97a0ea89764bcbf4ed438fc7417f1f23e64cf666a186fccd8665a964ce4f11)
(br 174 (k 6 13 0x4e67ea5c2d330a9cc545505394f6172727aa0a72ab9395067e4e5ff234bcacaa2b09599cc9424c9c845a4acf9ec8c9c9234ed4b92c2ea70713985a671d) (br 179 (k 7 12 0x1a6ada669dc7d2f2c42636f1734b1925697ea9518b9324d54b8c933cbf3551647d2969c2c8fa7297a3a92c1c96a5e91a4aff1332c44cd9e4ea7a94c8c6fc7e0e52d3355c5d9575454bbfb1ab8c9453f1abfca469c7e163fc99c2e2353) (br 184 (k 6 12 0x27249e6250d5756d279692751469a7f314e63e172bb34c5ca732755e4b0b27e30e3e1729ccfd5756e464c5fe2730b50ccb93a5f1110b3fe3e978a5c2d1f91c1c8593a5caa22e59f1d) (br 189 (k 7 14 0x4cccb23f1d4bd271824aab656c959e95baaa8b0b3fc94a3a97a4b0724e0b992a9ea8ab294e348fa9f7f27aa5ce5558588fb16adccd4323eabc8cff287272472f30e224a5390bf52e72bf91258c960f53) (br 194 (k 6 12 0x1113fc69a87071a66a97e6589cca5274b51dad91d6092aa2c2c24ead0a660a8abb25aa2b2493b5ca5ce55585849a7f254bc94c8d1f839273fd1f4be2353) (br 199 (k 7 12 0x11191ab6445a71f23f334bd2717e25d312b4da324b12fcad5486494f9caab3d0f34b2b65c996a3408a0c74ad4ac2c85a6697a4e96a4692bfc85a3a97a4b0724e28cb12fc4f54b9c957bf9b456aa492a6693a9650d5b51a0452daebfa561629e5aa670b182569869d262ccaee2248d2f13999a7e97c9485c7e0f53) (br 204 (k 7 13 0x17f1f4bd273fcb123e8ea870714e2b698ce555324adacaea2831d2b5594a8a95897f0b24e25292e34b7aae9f9537f55494ab24957f39858bac8d2f1be9cc9492c7e0e216919524aafc98d65754be2353) (k 8 15 0x21661a7699a5e939ff5b32c61ae52514b47d2f3fd27889314a51f8394b27eabdfcaca7a4ea973985d4c4fc4e67f233fd27888734e5272af3d23f4b12954592aa9ad53e733f858a5c7d2f2962be1725262949559cc8e0e4e57544531555518ea041729fc952948e0e2b49127cd7888a5a4ed75fc6355b3f85943495114c48fd463a9515b12a5fc7d2f23f2713f2ae66ff8894f197332d45190e4a9625fcfe162171f4bc98a73238389528cbf4be3aa9))))))))))
(br 154
(br 79
(k 6 15 0x14a4eae4a18f90f53ccd432922ac8f92a6e7fa6294a4e8ea22a9a86cb176324bf24c9eb2ca1a3ebb99858972bb2845db24d792855e7aa3a66b127a99aeebb1b21e2ee368ea3e47e7ad3)
(br 69
(k 6 11 0x1aa509e4591a6cca248f8b23cd64448d34913a579a7291629d91f4b5294751152d8643d3d41d1d6588fc1d1d04db0cc929e3f0f9189347c254874e92658976c313d2fe0e8fccc2ee6283d7636a9)
(br 64
(k 5 9 0x2e4f243b0c53a8c60aac539124eb2c9488e95ab94a72221e4ed65293c929be9296654295)
(br 59
(k 6 9 0x2228eb2cab46c6fb0c91a1e276365191b48e7a8eb4c588cb499368f8a3c3d115d933559860ab609973317658b0e36a9)
(br 54 (k 7 12 0x304c932c5d88313ab9619368708326d769ea52a306ba75864d9472f11b37d1d5dafc2a46bd64b9226664951d48d274459e5651117244e44ac9e4a11592fd3d61da63e1865c9aa5fc6d2349c6197ea7c7cff4465295) (br 49 (k 6 15 0x23a7fa3e87b4c834ecb110747d0f69a4c9b172ab21e94a4e88a3acb23a8889d34e3ec30b161aba99c6c2c57649936559962671f23e8ec1d862eca13244f51f4e9465d89b58b0c6bcce36a9) (br 44 (k 6 12 0x52caf5642e4d587a4e88b3d3d28450ca4699865697e60c7cb106ba973351d3d4990f5884d92658b0e3e14347cb14f66661c6d0f44576a9) (br 39 (k 6 11 0x47c4bac45b962275968918665ab2790b3c7e1e30e8e47e3a56ae45a55a47dae34e8f2913b12d4b1063f97e7b618c34990f5d956247074759619265ccc41cd732d3a4f54b498bf588a15db0e36a9) (br 159 (k 5 7 0x619e48db328921e6bd645895b2911f87a3a56ae48fa1e49d963fd1d9184ea3e58b0c65cce36a9) (br 169 (k 5 9 0x46d2948d27266939bf1f2661826fd64b12463f0f44423ebb32e66a79be20f9922287d5d86a9) (br 29 (k 7 15 0xd28fc3c2887aa0ab48fa371d35c4ea3eac86b23ca147d2524cb15ca9234a5229d137b162419264d9568f896ccd3d4a51d4451f6194328cbf2c57627a58a3e5d9263db32c38daa42746947e1e0f54323d415691b8e9ae23c5fa84d747ef630ccb52c83a1f2318699c6d538f) (k 5 7 0x5391ebf28c8794eb12468ea228f8b18da545d90f29d62252650ea79186539bf695052a45))))))))))))
(br 84
(br 169
(k 6 10 0x25256e671b4bc5da96a1a762ee66ff0cb99899c6ed6a796b0b1334a4c351e629ca5f0725f0f099a4c6ba74b16194641d96136bf13799a9ecb2d6173f)
(br 174 (k 6 13 0x51554d5324b532c1fd7e6119646d7f3f29685911596eaaca8e9ea4c2be16891338e9869793d91a9c43d2798a728e885c451b4757e4467abb21646e7ab1) (br 179 (k 7 12 0x7965883a1ec337d369d21eb1222879fe9da9c4ed330ea56a749da9cb161c7c5f9366a82e5469e92a5897f335ac4754687d3d970b06bb0c9b32d3a5383fcaf6b9724d9335f9971b43d7628d4325a94cccb526687a7a8ede48ed3e1749) (br 184 (k 5 7 0xb12369da471f1925f9965ac2c28f1b4ed769e89edaca72d48ed3e1749) (br 189 (k 6 10 0x43c4e946499631b48d1f14e5f8a765c2c99a5e87a768ea0e2f3274a51d859861369d11e932263749) (br 194 (k 6 9 0x20f2951ca716a58e9f0b25291851d26c38d9622965391b2752a5f962c38f8c92fc2fd4ecb2d6173f) (br 159 (br 133 (k 5 8 0x29cc92d4b91365cafc45936d521e938a3254b14f4bf999314a51d48d795554ecb) (k 6 15 0x11d46c192a3c6d33446526ba1e9189b52c2b6528ea553d2fc758f84aa7b1f27b0724619a8e4aa5e9ea6d3a43c47e770753962c31079490799a7a113292227fa46a74f5465f90f49d62cb)) (k 7 13 0x10717694a671b1462ecab28d7f0b23a1ae83cccb553e1653cdf659862d46ba5f338d98c8ea0e17e9e99d2d2761617f332d636619dc999562758617f1b4750f4ed7611ebcb04b52ec5db54c985a2c24c4cd970b2ed469e8bb29d7e9f))))))))
(k 7 15 0x50c94a228eccc24cd7274b151c6d1f26c518a36080ca9760962ae90b335047d0fa9d29d9628d7f0b032e531b43c8ec2c9496f1f23ea2a83594a91f42e7a2849b29caf43846c9d85a7a22652cb13a96a4a8eb5d46d3))))))))
(br 111
(br 139
(br 135
(k 7 12 0x286518a313a8d9735b127a19469f5db2c4b976c33544d89d286a8d14b95bd5b1025cd2d9632e46172c348ca2972cb95b3c5199e4b467ad291d555b0d62cc644be3230e6a8ed0c8dcc5960d6bb30e5733)
(br 137
(br 144
(k 5 8 0xa9a6ea1b3d2925224e668f8b367d542aaa5cb59e9e94b2463f7109aae4d53059f1d)
(br 147 (br 95 (k 0 0 0x0) (br 106 (k 3 7 0x51cb4912a4bd3048b) (k 6 15 0x1294f53309d54d291cca31b47959a5a2749558b3caaac695946b509d2a59641946b92f42cc8724e665899ec1))) (br 165 (k 5 13 0x2535509d24d82bb99f1d0c1598ff2b11f5444f4a494e6d575055a2a2ad55ee2b18cf8ea572d) (br 168 (k 6 11 0xcb2d4b930c59ed2519665ab3cbf4f5292d65aa3b1f1425e8b5a0f35445724f467c7511b08a1aaa97b2d2b94a6f33) (br 171 (k 5 10 0x15506f1fc8725c9f28c41eaa8ea56cb4eccc32c9b56cd52fe5b29) (br 174 (k 5 8 0x13b282aaa32a4d6caacf4466aa4ed418e8c395ac65552b58d620d69d4dd2733) (k 7 15 0x4dcb92fd63354569725e97eb52565689d2c5662aa95a3a9d2c596275374989da7537356eac10b6d66765053b4ae663541469d1e4b5598d63e96f54eaacf2feb656c8b32e52253554ae7a4cd534f5414763f2d)))))))
(br 131 (k 7 15 0x142598aacd5414c465ca55a0a9aab2ca32cd0624288b2cb3488c3cd8aab2d3e1867b2cec621c7b1dca4a6a58a6294acc4a5865799e831629f13ecb95ccc4ed1d619334a5973f15a4ea7a162c30ad4851d61a4cd527c56a5690a3acb949294c4b1b0c61cae671b) (br 130 (br 141 (k 5 8 0x1865097e6095b65aec32d768ecf4152bb5f99733) (k 7 15 0x4ded692b544199e58aa656c60943435d86795b20c5d44576b36a8c12d4cf25e3e9b89b9aabb5f8a9976b3176bf498bf1669bb3d473309d1967e3995b2b51d52cbb9991e56676c314567a7a4f51d23b4b968bb33e420a94ea8abb27c4ea5aad1873747666cb)) (br 149 (k 5 15 0x12903398243a747f619aa30cc157848acd9e4fa362cc6b21d4b5d8a965ccc9997727) (k 5 9 0x9f865ca64f2330c2fd515da531b0cb46531c697e8fa6e23ebb46ec733))))))
(br 135
(br 144
(br 103 (k 6 10 0x3cae4b11726096b6d0b522edb9d17422e7691df4449aa34d2a458b9294b53689b5d14e20596a3a3e45cb41dd6727d72459ab1d) (br 143 (k 5 13 0x54afa3e97a2e56296b0cd516e4591e25556d311a932ec69a26a716941d31619769b) (br 93 (k 4 7 0x1fe328e6a2b2ca8ae4a8aee989869b) (k 5 15 0x1512548d28ea541d236596a5b9725e8c309f6594f471972d609aa546cab1))))
(br 94
(k 6 14 0x1dc832249528498830d965592ac125d339aa3220ec327c8c8c151662cba3ac42ad1332e66a3a9c274b128d9641942266ada9691a1ca353aeca8a720f25697653d64952c5139a8b52a289cd6a71f)
(br 149
(br 143 (k 6 11 0x21c2e498ab488a6d866a9a6a960c1aaa988a834b14e54ac4a6858b0e6a988c38c89ab0cd58d85ab0d36153594c49dc65a695) (k 7 15 0x25a92a6239a86cb26254b0cd50d643962274b53049aa628893a46d452a29ca126c60b0ccb45b3c27d67ad959a8962a5888a6b595e56560d4b2c552bb0792a58258a965a92a6789527da68da2627ca92c4a7658c120541292a2a72a0c1c55abecf2c58613e5095a18252cd54e65d645d1acb119658d2d7733))
(br 79 (k 6 15 0x4d9465caeca721d13304b105694e558a558b2c65ae6666a8a7698cb26d435d84cd574ed435cb2c8b26ca32acd32ed9e32d1b2ec4cd1b50d965dac68f35) (br 84 (br 169 (k 5 12 0x10502e58283b0d2314eb3962bb354d38f907a3820d871f29e6735) (br 174 (k 5 9 0x5c95620e91a75866a96b3310528e92bb1965a96e5d9aab1) (br 179 (k 5 10 0x2261dcad284b99a94f331824ccc33566ab111d6594ebb0a799a271f) (br 184 (k 4 7 0xb10a78294658aec356265d90e829631f) (k 7 15 0xb12ed3347c196519565a9724f29e664b49b5884f29c9b5d8829628994e4f8fe3c415355d858b2cb52e4d328cbb99882962bb26e3e7711b48d1356d62525761873b48cd3237138fa2c14253976a1ce4a1da444c879cc7d4731abea9b519a9134bd498ea237b))))) (k 6 13 0x47cb129ccf14747c6144572aca92576329d159524cf4e8b3511e45ba4419f055b6b232cb729d138c8cb5c8f2c1))))))
(br 127
(br 105 (br 93 (k 5 10 0xb319641c849b12193a969b8cb93e578beb399c452320a90a5291c64106cb5483ea62cb2853f1b) (k 5 15 0x4ed665497a4fcce268da4e96a46a3a329d09aacca92729faf53a4b6922f4fe908b54852729)) (br 96 (k 7 15 0x256b356d6354c9352c1672d89a0e13e48b2e3612b56d66b1a8649c6490a870714365c6e8eb1044c4d314149d8f72149d1107b89a5693a7444eb69359a468d82756654973114151b55ccc9094b09d59cce2224227d62828b141539adacd6324e32918a9ac6adaa2cb2e636bb) (br 90 (k 0 0 0x0) (k 8 15 0x909624eacc9b24c17a9aa43134ad1b9eadc9089d2e53727b2b52e2225a9cacc8324d6356e3291820e564ad529b2e636bb12546d0513b070b358c9350e324fe362965ec860f4728a4e95365152a8d6d6220e89a46a913f2120a5ea7e9aa229d13e4b4eaa79e88dd455752d7549c41d119fa365e90a54d1441cb348d3a9f927392ce9fcb45490a48859ac4895e97321948b128d21106296422757a247212c55254c90a4d3f1b0a9958a92e697111199d8a9515218dc1576cb))))
(br 130
(br 144 (k 6 12 0x8d475a74750cc307d234cba393e57673332c45d8cb6788d58c9c67a3b2f11d9984dd52bf32d771b1766a9862eccf30d1a2e8da166bb556da2ee5b1f) (br 89 (k 7 15 0x4f44b49c9132f67d4cb1222b7ccc9c952a29332732544ea72705dac6d3a9a96898636a6ad244bba76b1a6abb55458ea767476662aa69a96a1a7689d4e4f1f067ce64a98a3ea2a3b0715b26c205456997e6acec54da66ad2d432c6aaa3b3330e3e97892ced4b50e4f3f24a5493a8ea8a16a48b3cb11aabecce2749) (br 159 (k 6 15 0x1195641124ab4c9b2fc4eb0e3e88856c7c8f9630711f514915d95e2ed6a589aa9b1763d91661afe369791f284bf93aa42ed3693a0e9f) (k 7 15 0x28f3355e323cb0447eb228f1b33e33450f32723689abaa6a7a96a2225aa293b1f113b1ccca75545b47b8da5abbaca6214f332ee72052a6c999063dafd3732d764ccb72ed3a479631b0d52fe6658c4e92a91768389e8b199c4cbb2665796e589771b16267c1e6a9f))))
(br 131
(br 144
(br 88 (k 7 12 0x28e750ea5052a5296b2b16a9f256245962cd1f4591b4ad562a4972558651af4959222d448af68e5d0852d459b04d52f523958ea48894b2cb54f9f42ccb52e4bd33d239584dd1d293a8a9d1ccf2f5228d) (br 103 (k 7 14 0xb9254b52babc8b95b475b28c213eb944a526d16a2d57f1725296b5d36934354a5146bb8d0f25aaab7d09527d721729b9b54a174a5264c1155aa2649527d6b3d042ae4a51ab3d2d68e1024fae4913548b94a34558ee9ba5223cb35c8b36a9824accb4f9234a5171d) (br 143 (k 5 13 0x17a55a9747244834e429da64593659cac49d0c9ccccbf1365fc6c2a656aaa72c3) (br 83 (br 148 (k 2 3 0xbd2fccb) (br 153 (k 4 11 0xb344ca320c7b2accb07daeada9127d392832b) (k 6 15 0x4d92241a3ad30c1a595e5a97a42936658173472586f4b1cd672b0c1a5a6a22c75245a65f94665c8c6a9731311d4e48351d6651936559976f1a62cccb26e5689d945c96a6088da997e65a2751))) (k 5 9 0xcb23cb32bcb934c91196bd059d748da393e9c8b53565293)))))
(br 141 (br 143 (k 5 10 0x129069da4512855a488bf9ccd4619a6bd1824a5394c498a25872b) (k 7 15 0x10e9ea26a90bd27caca551313e36a673d9a843a7ac326cab44ccb3542268323d865795665af46aa2c9f94a7425299b0cab2bcc12d5524fa4c5493e5e89117ea928ec113e54d466a4d67a17ac12d64a2b662b1)) (br 159 (k 6 9 0x4a53a53caca49124992b546529cc941ab2b50e7a94c749da66162c33548b29c515869b9593d2544aa9c8924da71f) (br 162 (k 5 10 0x9accd5b51d1f26a10f1f9ccad3d26ab3a5699ca45252b9cc94526724fa6b11) (br 165 (k 6 11 0x12547d3123ea0cac9aa6295a47475548e92316f9ac4d254ae664d68e4989a95695aa6b0acd3767a3f39) (br 168 (k 5 11 0x2cd3527b2b2571f0356e6bea6f2b8891394a6229a9ecac30e56aacd5394c63e4de4b33) (br 156 (k 6 15 0x2de9bc4531474b0ade88a624ee4692ccc9e97f4705c97a65cad3a05eb0cb32e6269d1fccb0bd32e27679a97f290ab59ab62cd479a93e93113227355253d599134de56cf1865f90eb39594f6571f) (k 6 12 0xa3a57354444d6269192ba4a829e8c188a63692d292ad495923889234ae6292d7494a3e888aed1e4b75))))))))
(br 137
(br 144
(k 7 13 0x13726e3aa0a6b691064fa737748c3065648aaa9aa46b11665f9772d5a69b996166d546d2658ccc5892e33b554ae4632c93224b159ca428ca73563a1ac7b20cc326e5613641ae4a32d4b14f842ae4c111aa528cb54086d2952912a52a52a32c423c8ea56955caa694ad494a4566cf17a1ec9b22d4baa85299e8d1f4bd4f6731f)
(br 94
(k 7 15 0x26a92a3a95ccc8f85ca53354ae66a0a7a92a3b512d5750a0ab3355242753760c652599a7b5d151948c125d628fc6c0a14ea93771aa5c94e8dd6d4d99830d2f59a464ba76524cc619165b97e7f29e3f39)
(br 149 (k 7 14 0x1865acb52726e9189bc46728da4f3d0a0a473d96a9c3054e5c9961829d62c4eb54cb598338dec5acd862ccc358ccc2b4b954d963d8d64193616954d3d9caa22febeaa75b5465a4452d4e6669d2a69791eb52456629e9d35537167274ab3c32cb35496a2e4a713ab315b4bd866d1fd4d48c274b54bd66cf9c94d2d52f4e63729) (br 154 (br 74 (k 5 6 0x33d1f23f1b2325a5512a63a2e44e972cb46ec733) (br 89 (k 7 15 0x58c54d549199d744e89d2e52999d44276b093dbea74d52e666c106d15b4eccb306c2b7ccd3a0c14eccdaa266d532d4ea988e87b52ccb2e6669d1535bd3a6d15a50a459e2669d2b54d0442794ce45a53a2d85cad2a99b63e94aa215acf2c5461821f0f6a5a76d52c6949b6672d) (br 69 (k 4 7 0x54ca45b94e5f9a648c7d3d) (br 64 (k 4 6 0x13353b04b92dc4b94a91a52a9) (br 84 (k 5 15 0x17b59e66c35095a4793e5b9964da742b5866a96e60a4c9992ea7122b1) (k 5 10 0x19e4bac4d50a528d3ab934cb701a53b334f5965684eccd514f572419a6c1)))))) (k 7 12 0x28cb555d5a56c9b4f95b41cb5110d532c20d866aa76525393b52c96a6d9f39049ad6522a2cf31a3696b294f65a4a49da8224551466535558e6613b5453a4bd6a5855348b3c8ca22a6cce7248d3b474157a584535732ad27d1d9691156ea3292c55349)))))
(br 141 (k 6 12 0x32ca12fc14247aa44acae7a4587d23d3e9d09b485864796a5c9aa242a96597f2905c9425a93b2b619aa2a5a65fc7c14265da465a6b332d4bf17226d358f97e875488faa64232cb92853ebb) (br 145 (br 149 (k 5 8 0x25e355379ece49fd7569254576a69b8a9d1d379ea5321) (k 7 15 0x93a3eb30cf93d7451d392fa92d2567332668ea544a4c35f9962e6bb53ccf29f334a49ea965fc7d6623eb332d3736859aed3732cee4a50253ccf4a51f4593d51d2b3f196b98cb9e85bcf5474cd29a7a6f21)) (k 7 14 0x97a97492fc49567354853725227e664a64228f332eea6cb26a32c5997ca4e5d7fa593e5ce4247a6ed309fc753926abb27ab1903539988e9227b1acab54d2a166bb5ecab26d25273339083c8d73f4cc9fad299c8495a5c7c2eccf5995233e42242cf304cb4a8a9854a6aa9cf5672b74ba8ccc9fda4beada4fe7b2112a90b072729a30c5ab3e52266b34853d6ace63f2b)))))))))
(br 105
(br 144
(br 103
(k 8 15 0x1729d2973d256a1a6f2311d3549d59a3e9bc9c4456a6197227ca7609374a672282b92457d6649f9282768299879275329294eb309f2554ec16ac4c4e5aab6a5b191168e85992b2b1ec9b22c6196a26d723dae84a91213ad52d5664ad735d27820d5e9b1ec8eaac35566559865aa2ce6254309d48d274912a31d13a489826308f26e562e4c13a9228e9b426656554ea48a044693a8e9226088f29d6a8ba58b926c4956a52acc631dc8b9cc1c6aa4a276222257954423e56aa90648a756d2da6d235392569ca5ea1c760e24ab34ad1f93c14354c14a906449361aaa8d748d4b51d275730f)
(br 93
(k 7 14 0x304b71664d97299c943795e4f8608f6b327c99aa63e57459a6e6bccd4b7f88b1fe47111474ce471d2be8f830552d72e4cb7f865bfd3f1b272abac68fa3691c641af479da962a2b332cd7938555fea1acc7732d6729e664fe5650cc1266928a953972d52de3e2d49b24a99b2cd78dc1450cb95152346d9632d365391b495111eca1a36cb2e4a9a9c9ba893b54c8dd1eca2ac8b2a4a726c53ae63f0f)
(br 148
(br 136 (k 4 6 0x1aab32dc53ae4c314e2e53ab5) (k 7 15 0x13962543a7a3eb31fd2316e65a2426ccb476eace9aa2ead88a738ad445b54e60ba3a9aa3fa3ebd23ab94b8539668ead406a38db5134dcb932d594eaf67230d332d47523e355399593665a9cbaa25530705497a6b92ac3839075ac6c9c97249a66a096aff))
(br 143
(k 8 14 0x266feb6a6e9d24c2d6da9e91a5e87910560aa53a9504e8f6a91fd865ba0c558ab27d7a2dc95548b727c9352a24559524b94a609863a97a4ea3c20e9522ca92756a6a93920e892a51943d135ea6c2d29ac1cff4a91a2573d36a5a305754e83fd11499573309760a728896ec32229f8f696ad5525053330d255eae4266fa1530744519a991324b3b7f8a3a6b072a6c2cbc4cb553925f191395a67699bfcbe8836ac4c5ac453ab306092e52e4d854c65e928c09529ccac54916b4d2d33888b9604515822a4d55b9865c9d5392442a5391fe564da0e0e8c8a94e53b87888a3c88ade26a7)
(br 83
(br 158 (k 6 15 0xb3a8e4d9d51d32d3735c0f2549734b4d49b2d3553a9370f5479c85ca6f4b26f2312e3a22d4f4dd3341c1d3b27c116754793e4de9f13) (br 168 (k 5 14 0x1721d4832453a268d5c687520d35beada46a3b072ba8ea6689c448ec150f) (br 178 (k 5 13 0xb52e4b317c529728925c2dc9522d3a2689d5171a22e660fa269d55520efab68b546a3b072270f) (br 135 (k 3 4 0x4dd4c9cc4d3b) (br 137 (k 4 6 0x14f41c20d1e378c14f93725e9f47) (br 140 (k 0 0 0x0) (k 6 15 0x153474bf9978b515374cc5c86b23c4d0c24a9524d566619f48d3a8892758d235224ac8b26d63418c5a6f2b58caaa6e98d2e3a2cd251d4834ae670727c1234b4e8cb2dcfa4692b4e6666d63b05)))))))
(br 153 (br 68 (k 5 10 0x55b04a530caf256aaae425e60acc9532d064f92218254c1d27465ae9d) (br 63 (k 3 3 0x32cd71ae9d) (br 58 (k 5 8 0xff49ae4af226c32f488a462be0e53d078988b4edfeb309d83a3a8ca22d7) (br 78 (k 6 15 0x354c12a412a9ca76ff57d2f2bd068e922304994facc9f9074666aa5b2c8e86f30c994ed06b905abfd2f2bd3f83a4e8ea32d7) (k 4 5 0x41c83a547fa0c9f93ecb18257956d7))))) (k 7 15 0x51cd74e48309ba39069c93f131826acd49fa72a5a6f1d2973b2ae186a952d5d57d532974183a732b1ae478b530d5ea7a7f2328e9aa47270c3574b554d234d60f1b1aa91a72658d720e0e8dbfc2cccb4c9865a93f11)))))))
(br 94
(br 93 (k 4 7 0x47c2cca19ea970b464658c143942569370f) (br 133 (br 135 (k 2 3 0x27596a3) (k 7 15 0x9e8c2c127483982b52a48ca4b672335313e579532b2ea92a525767a2c25aa3f2589c9c93a3e525332d64a5263a94d2c958a496a95c9e4a304a998a33452528ccfc9ba4e494b52a49d475299e8a321c9d1feea4cd714ad1f89a9739262509aeb3939464fa4e451a7a8fa96c1928af27ca32856b1b)) (br 135 (k 4 5 0x6b997354745bd274aa271f) (br 147 (k 4 9 0x4cd1f4ea5292c4d1b47519) (k 6 15 0x4d53199c7c998d751d294ac8f939516525ac6c5aabb1d4ec1d1911f57413e97acc6d29546389aa658b320c95609354ae0f334ec4c94a32545755762689)))))
(br 89
(br 150
(br 137 (k 7 12 0x4e4c925ea6a0aa09933314d35666a094e5aca4a0a967fa46556670b133a192797a729289d6ab3c25e4ba969d09f6aa9e662b4b0a8c4cd3ad5679614e4a794cd48e899a7473244b56793385a7b5d06f27e1635ab653a66a799f2b) (k 7 15 0x4945352fa9a8699a6a95c7c51d57576b64f55357d3b51cadc9efe2bdae0b9369514f56a32522aec9529b38a35553d2d65a9554c63aa0a535b253679f86b4fe3e0b24e6ee5152723cde63577b3a1c6b06d2758d6aa4aa6a730547e570b172529224cd3b51c6435d672822d5414a6cf3f85a5e828bb42e3eff))
(br 77
(k 0 0 0x0)
(br 156 (br 153 (k 7 15 0x14b4eb1a9ea0488aa444d0533cbb568c6a8b114153a42d5348d274967a466da4ee9b490faa695a67976415194e94f56ea75d11151e265daa682a0f6747c55e1688a329eacea58cf898cf83a3f2b0d589a4615ba793e97c4c55c1c25e2691a4eff4153a2765225e9d8f83d93e3389d4a54643c4d0515a916797735) (k 6 13 0xbf9534fc9d82aea28d572d5454ae7a89c2d354a44960a4963297a222b7494ae26cf47c16b5328b2b4d60abb)) (br 159 (k 6 14 0x92a7b6735cbb10e9e846bba7614760c65114a6ce55d615369e4f4cb95c2d050f71f22295a4a8fc1c5da1691bfc51d1f4a4cfa59462b65ca4abb33e0a4152f3063226294b551132e1642dff27) (br 162 (k 6 13 0x1648fd2c47d4e4eaa47fa3ebb25297a7a92a2282a33491595555351e168fd9c92a0a8cd7491a333523f2b25e4c529c6925b890552d2f2d6aa10e97c44ff466924654b95a6b27) (br 165 (k 6 13 0x2bd2f23c5ab3ca4ad29aca62291867977114a63b27266b3c7c2d6528f92b47e66ae8cf9ac4c4d5114ea568fc1c8f8d5a486b983499996154ebb0b) (br 168 (k 6 12 0x12949454d2454a0e8fcac7f92247ca747553352568e98b586267fd744e9fe85a3e9721682a3a8faec44d754be2292a629ea3a19f13414ff4ee6a28d054bea64953d47e5727) (br 186 (k 6 10 0x131416936f2a4bb5a42a511a4976c1088977495a89d47cbb4753d60c9c274a92d4de4c53dbbac25dea75d) (k 8 15 0x2321529d156a72ee6a2468f97735b391f9590b4669333292a9a6a3fca4c9ca4aec97111268ffb58ce8eaa6676926a29c474a9c0a756f25c859febb1139e9772760d5c2932723e93d4ed2b51538590b4f50522285a0aa9ad489a0a4ea6a916785ac15762acff172a72ec5662691a0aa493d5262229e67a5e95c4d2342e322265ccd63a9d1114748ccd53a9112f57e22aaa9a564bb9aa628eaa429c6b55a165d93a7fad6675d)))))))))
(br 149
(br 74 (k 7 14 0x1494a426307828a0ad3079a9aaa1c7d1d464928ab276ba2bd530b1454c4d58fa4a4161633d1f8cc9c2d59e354cb41e67131478f857ccd252d53d948a2a4aa49133328b1f829338ca271b09dae90a938c153d45535494951928b311aaa1931a6d066617d5760eb4a9b3510aaea4ecf4c6a26044ed14a6ab2a1d044e8c38dd45314663e4946acc4aec66170f) (br 79 (k 7 13 0x10f0b55763610f3333d1f87d649ca4a608bb2845935ccb6450f0b04ec6d1f88cf432cad496168fa8a9fa7233c569970b13688c7e1e1aa55b2c8347ca79993347c9390e4daee370514d49616678c13244494a60b2ca1998a0cdd299c8cf938cf87a3713) (br 64 (k 6 10 0xcf47c5395629d9e6498665ccc85a3e67c9c4295a6a93665a732d23647d27889334e52d59e164d42e50f0b47e1e12657ccca70b5988fb0b47e0a9794f5fc6f23d2f43e26a9) (br 59 (k 7 13 0x1f8a685a0e65a1c23d5a305aa2ac8f2756b0524f3d44c9884ec45078da72a2a529a92746d23475074a50b43907267119e89d3544cd0b87a9ecb23c2ae6647d865aae48fa6c98a3e3ea9e0a53d7f1bc8f43e26a9) (br 54 (k 6 13 0x414874be1ea5a6693d4c8ca1683d14d54a423e9fd6499d2d3d49e224ce0e4d5454c499a16878788f0de5b95647b2c2bd768fa6e0a43e5e42e26a9) (br 49 (k 6 9 0x8290e97a270f23a47d5187a3289cb4aba0f3313349e2223f3383887878b923c99a9ccb8290f89a5ea9) (br 44 (k 5 11 0x2ac8f182d55152913d88a168784191e65936932ec96a260a97a26a9) (k 8 15 0x828d643c2d1944c468a72849b438aea92bb33d3547e0a97a270f21e8599e43a7a89c9c4d4a12b4d75599655d3941ccb4e9aa52d13a4ccd2913347d5952e362bd4b47c2d6b29e8b5246971b236478cd278882be7b334b496d9e16235454c429e66216168787a5e15e5c9973317265aec4c47d23e1e8ea9c49d1e11aa72b4b5988fb0b25a98a231f8291b1bc8f4bd0f89aa419f0521d2f44e1e274b5999054650b44e5a46c47e6693c4499a5ab3c2c42d0f0f23e5c91e2dd3d23d96197332732d53c1447a1f134bd524f))))))))
(br 154
(br 74 (br 141 (k 7 14 0x30d29252931847519607a8cab485175869d24412647ab4b725ca98f8c32a454a742b547c0a3a2b4c34291f54a4e66c11078f854a4c9d99d1441cd799dac7d15b5851932d3d2262b559839ae65a76675d3023063e94abb25) (br 147 (k 4 7 0x19e94c4d1f19f0f474ff) (br 153 (k 6 15 0x151525430a7a930f35cc983c8d29494648d55352550e1f1f47497c642b52f32cd54e99247ca73255223254a74d52e583130b989a3292855ae5638fc1447d825595eff) (k 5 8 0x305454ec458f69d8569ab5d4ea8acf226a9d4460953535634eea259d4f5068b1f)))) (k 8 15 0x5649999ea30a75b992679564cd2532c9699699a9d83130a7608fa4e8a72bcb70b4b052d448d28cc7ccf56c153d08995ac310e4b95eb935c5590660b2e662bcc924651a26c32274f94882a1e13e5ac30f28293e55cce3e0ad5c93d41a3e649426b9973323691a3e82a5a47d4787b0d264440b3ccc8360a22d726d0f0f1964da3f055d865c4d2341c8ea469d93698a3e5dc3c5da8e8f91f82cb54ea9133112a4a728c96ead8290e49ccf51a7a11f53b04b73262620a43a74898ea9ea0a3cc7c5694293032a8a6accca3a0b2d6096e0ea2fc3d92a72ed528b))
(br 84
(br 169
(k 6 13 0x1114a44a547272172d0a396a869cab30f26294cbc9525a98c148d91f2b241d4643a5f33889339491b82a724164e23f114e61e42d1f4a65b3f)
(br 174
(k 7 13 0x889fe83a0a147114b50527692445394b51d3accc44e5a98a2482a0e17d072253187a9c4e932498a344c954fd8250853a5aaa942a352c95568951e592284a75a95f0b14b49e22878cb4753f26ca749e0abb)
(br 179
(k 6 12 0x1114c499ca5451298da3e97a467f8a38a356cce2242c99c6e0b3f11399ce44463e89a4697a722938d1b47d14929e8b7d536630f051a5f3351e1e28cb5858a742e0a8f92942e272d)
(br 184
(k 5 11 0x10f5e53f4c972a796b0b21689a1ea70ff2e50b8da4e87a0abb0a782a5b1f)
(br 189 (k 6 12 0x2866bc45051fe82cb489c3c859369496b1b10b47ca352d2f8890b2ed237f91b4be0a9c92f8790b47e5b3f) (br 194 (k 5 8 0x43ed6bca9f0b25b292ec91a3a978b58da524164e47e5b3f) (br 199 (k 6 10 0x25a88ccc8292a6bc2c87a66a72ec8da5b290b523f338890b47d078ea729392f87888c7d49475394bd27828ff42e5b3f) (br 204 (k 6 14 0x28d4b25505999164fa4c9d224998ee4fa9c938ff96ca4a58cb29d4382aec8da529ca6296a961426ba4c41e6696a9c44972539430b5191d4a84a9121d9731f23e9b29e0a29e5f3f) (br 209 (k 6 14 0x879135395535d3b33296aca264750f4aa0b0b14e998b2bccf448d5b96ca442e0a9eaec4450528d864156a14643a5f114f48fcc51d41666244a39c8cb35e4e47d294bd233fe5a10b53937054be1f3f) (br 159 (br 150 (k 4 6 0x99a8f0f41465aaa99c2d1f) (k 6 15 0x12f8894682b0c415768fa16b506bc6d2f889fe91a1627b1146e624463e26f0b4be3a262b69724ac7d1d29e0b331464890b5ace49891d46ca8a9e8ea631f8294697c3c4463e659af27)) (k 5 7 0x20a89c3c8f3fc9990f538ff53e522d54f859768b0a78997729c9b8289335d469f)))))))))))
(k 6 10 0x1aeb529caf3044d9ae42d4e87236859ff3d0cb29e1649460cc51d30239aba98d661e9514a5699e5a97642d335386aaeca72b4af33d3647cff29daf0506093b0b4f529659aea3)))))))
(br 135
(br 93
(br 94
(k 7 15 0x3fd4a469224b93e4eb2c7fa8a65a9ca11863048935471152ad5d5ae41844b5e961aa7b0c360a162b2b54e4da1c22ebba4b1b1ccff275965089d538919525ac6d533fc9d30d36a313a8d8c1988e227c8d28d412449d659365088d9fec1568c1574b59288f9aec12755d8cac4a1aa6418cb4494e32cc34d8cb46d4326e8e50d253551b26e3f21)
(br 79
(br 80 (k 0 0 0x0) (br 77 (k 4 6 0x17254962294b12e686cb10ec9) (k 7 15 0x14cb1998e6679acc92ce218fa988b93549d24e8ba4e0a3189da9e4f5d49360d67a1933359270fa9313a5cccd622949da6ad50d63e9329aa751b2369abfd4609da88b9232d562e8f4328f1b2a32b90b2c4c935998e62d5271f2a68584ea3ac1183051e66664996a7)))
(br 84
(br 100 (k 3 6 0x21d5929ca332ca1) (br 101 (k 7 15 0x4ac3fe56a2cc4a2a97172628bc44a1a62a3cd46552d5ed6751d3233ebba4e3fcae664aeba53977304a54c4a78b9519ac144fe663e87d20d32538919826f1dca78b9331f4a79aa8c51e5aa8a9a2769213b96acb1b2762e2928bcb48da2a0a2747d9aac4a1a362629fc5c419268b29ea252d1b51ecb21) (br 106 (k 6 12 0x10e51a96589346517d2122e90a0c6b9268f90620d3f47e0aa5946ad1068fae4a588bcc51f82a429188326a8930546a7) (br 107 (br 144 (k 3 5 0x1112369585fa1a2351) (k 7 15 0x7fb042471b3fd5a8885f2953211241c6cff608c12fead9071bcf88d93aad214c14d511c8a1c98a728ee0c8ea6b4b2dc2cea5d2666525231d9065388bc6eb6a3044906c128c41936992de5a304b728e6ab1)) (k 7 11 0x4e9071f28c47d11958a61071f56946b92840b92763e870cd5a4c9469b172328b74ea9c414a3485060f2932b28348447485438fec38f851bfd1d2e4106873d89e8296e9d53882a0c418b982c7c20a7b4e9fea707b14d4f4b1fe49a8d5ac1)))))
(br 144 (k 6 10 0x1453568751595531ae4d8b3d0d971b48c6193b13a5a9ab51276cf6b94e4ec8333d9632d4f4ae468b) (br 139 (br 54 (k 6 12 0x14b07b30dae4d9970521c106ad26cb93250e6a8528f649b5cb9284c907e498decb26d4646d2532cc13560a77) (br 49 (k 5 8 0x26c3db5c53b2c398891eccb12ec18d853b04cf4e8ad29daa77) (k 8 15 0xc14b5511328c99211ca15c888a329d1aa5ccb4b518891a75452d4775d23a28c992b4a72e56a2229da289d96845b5ca732cc94885653a772c4652e583490cb35d2b354a4c6d111af43998c11823cd16ca4ccc3a8cd46a891234ada291b194d596865c6cd52e5824b56a451725393246c650f24cb55222372d5151947511077659ae61d2433cee4ce5aa8cd53a11b3b8ca5cd24454d5825a93ca28fa28c85264c92b4b9354919688d9ab2d2e45cab5821dd6a59))) (k 7 14 0x11b136418a56594e509e446d4b55c7b6b86aa4661ab43f359233b87b0ad4e4da1c26d27ada76ab8569135b284939dd2656d57a98e6618c11ecd513acb29ca199853b5557859118fc1446d57609aa354c146cff275964d942b1))))))
(br 87
(k 7 13 0x83ccccf2b54b0f635a9c8f0a741c4a94253d148394f539988122c9d678c33044893a4a9726bb3d564dcac618d641a9e6b8b3aa64eb3cb12f6b6a3c8c608a34999225456942255312860f336193630c8f26e8f1b192304c929e8b2b6a1a8c98a5a9b8b93e22c53a8c9b5e8bd26e7e0952ad825c9366799359106479621ed178308f194d52ad825c93667c16570b)
(br 96
(br 133
(br 85 (k 3 7 0x854148b49cb12f4a9) (br 81 (k 5 13 0x4cca707d46cb92759632d0659d1ea1c5c479fe4e94ebd54c538cb14cfa23897a18d73f14ecf) (k 6 15 0x272a5a0a53a992b91a660ad95a92a91031723d2622cd614995a2cf622cbd41a9c409fe414872c5169f14e4fb3c8b8b792f675d52a3592b45cbd25aa9588b92e62a68699c5e0acb)))
(br 143 (k 7 14 0x14e45a373526acf1132c636918d62c4a2a36a99f89ac6c6b52ece4cc5696e58c6c35cb71fe6aa926b3b52ea609d2a4b14a9af35458148ba3eadb81222a2a634b35e414b196aa44317f23c835692a8b95834912a913a549b48122c4d0894652a369165d1f4052b91f5524594f2d9084a95b1b2cf6f29692a33535eb0c5393952d279597a30e425c952ab) (br 103 (k 7 15 0x6bc5d21096c5d02102a3414b12553a2049d4f891a76a1a764245c9f5cb2c52d394e9025ccac4e97212a31a0e9d4b46d908a5a6695958409722c8c6cb20c2750231b5c5192e41d0d2b1b62e1f46b41c952d4b145b0c27596519252d33351d514a84e89d4aa4cc39584d53bb7a752d4754790c4c4ce4a539132c5279586d4749d90916ab) (br 153 (br 85 (k 4 7 0x165172b14e4eaf4cb2e4a9) (br 101 (k 7 14 0x4fa562b483548ad2f48bd854e45cbdb7a04b12240fa53a4636aa49f9a854a47551464bd0c351f62e4757a9f9054b5451b6569d0b6922939aa7e8b8a5276565e891aa48558c6c12a9f2766a152939f89d8b8a1a4e56b9) (k 7 15 0x54d4e58aa53f2f488c5c5e97307286958d64188ba75431ac8310e8292b2b1fd5a20e95a751215a9d4956263ca58d76754d3f2f5174ad4e41c958d6a75cb0c4d53f2f60e20cb99587f28c8b25dae4fc6c26b1b2e56722d86152a75197a4fa5713))) (k 7 14 0x4194693a96a18a1c5e36cb106a1cac22d256596a53c4c65952ab0a72b4892757a2f54d2249d4a91b2ac9d13a9529d52c312d9097a22e6a9f87f23d86568cb2a5264b9610c29d5151b4f8548ee4fb2d562756e4d52156c13f352f4bea3b21899264853f91b2c8322648d3f65a7610c5b18cd6c314b8993b61aad4f47)))))
(k 7 14 0x15a51a26a704d94ebd8595651b5c4a95289a2e223514b5390be4a972a9a26a911a4fd07b6a5b212f63e2f44a97b1f4e84ca55170f290a0e51af44aaa562c3022298d449d4aaad0b0f2a993a27556c309529d5685a2e56518a72e49294f1348ca30a8ac63cd751d2752a4589d6bb0e421ae5cb0d0b1de2ecf))))
(br 96
(br 147
(br 144 (br 130 (k 6 13 0xcb16645aeccf5442e4d599899accd745c8b5d859a6f33519562568b26658a65969d0d54dd695de66a899e6d2a217632e669922d172d53b7d0cb2869baee66a899f1d) (br 127 (k 3 6 0x24b2b5f5334651f) (br 140 (k 3 5 0x16217ab14ed1ccf) (br 139 (k 2 3 0x9999f13) (br 142 (k 4 5 0x1772b48c659aea1a6f33) (k 7 15 0x5042cca32aeeea590a9d1572af6f197433568e4f4bd3564ab128e5ec7c9e93a4accb2768ecf0b39e97a55d252e56f3568f5f14792aaa67a3f531965c854e8eb89737992a733527a67c8c918ab3554567865a86929e5695557633d1f4ccaaa64b54e8356bb3347cfa2923e93b3333efb11)))))) (k 6 10 0xcb544a8c4d171329293e4162e7f97abb12b828bb8ba633d0d7ae93d35c4f57f7313d5157f5b27acb8b845b5ccb5e95b4de7f0b26a9fa571f))
(br 150
(k 8 15 0x5d987334ac4cd1fa0a6b1315799c742fa5e5f92f58ab69e861cd63e2668fcaca94e55158432cbf998b930cd78f9632182c6d232663557f27b574962632d2b30cd723e371712199c645457640947548bf54e668f88fa866bcce6a23747256919515ae36bb2ae89a5e6ba37331255da56899671f90bfc2b4d7ae8bf458cb35e6615b4de6224ca358da356ecec5afcb915e8f17e4f89d90ea31cc974784f11e9f98b2c2ef5e999223db5e2f0b)
(br 153
(br 144
(br 127 (k 7 13 0x2547554442956892c4bb0449cca925d6635d468d91f2a451aaeb335d762cd569d0bf22457accd7498511954125698a6e44c15760e654accbb2ad3a6d1565d8b2a263da635d599ae29cb15f92a29369645552aa288cac8a269d2571a146b792e5dacc4b90a7729295a6ea9256fa7d1392bd66519768d8bb6b92abd) (br 130 (k 6 12 0x1229cc1d2b46caaa869bac65554327295a7e4face0e4dd438d8a71c53723661ae4958fa740d6a1b2c8dafcb345eba6d0b308b5f90644a5659aecdaaadb4aaade6aa62505659ba36a7a571d) (br 131 (k 8 14 0x812cc978fe679d495aab512241ae8b45ca76589522d8623f4b32d2b0d59792b1be7e8fa2d6613eb3558d727d6352c3ace5469d1651c9652695d2a6a230cb92ccea5b71a505128f96f52c5cce4288caa94e9b48f94f4bcbfae89129d2b19479c68d71968da573f2fefa7d2822474b14fa9b2cd546dae4f86aa6f2314ec1d4d654d5415a6aa95a733d12e52c3909f458be4bce4a94e8a735c953a8fe29654a75121168d92a972a56230d1b1fe3ebd) (br 139 (k 5 7 0xcbb5d544bd0d5758c4f6868fa6e576c6575af11) (br 140 (k 4 10 0x4e44e557aea4aaa87dbe97b475053b) (br 141 (k 5 9 0xb7b2cb92fd1f1725f9915f48522c9f5d8b94ea3f11) (k 6 15 0x5756d4f4a5d3c5dcdc6589bb2cb3166a74f8cb27f1e14e9fafa9e2ab5f1fcd54dcbe0fe45a4c9eac57e12e9f18c6d1dc9567c4d2f13e3f916a799f2b1aaa0a766456d4f6231f)))))))
(br 94 (k 5 9 0xfe4fb2c5da7a57b5c98a6a9c93a30e3f074bc6bbfc4ea3f13) (br 139 (k 5 9 0x24c9d256b18bf2e4ad5d93b1147417645e0c7b196630b15a2caa29ea3b05) (br 149 (k 6 12 0x1aea4a1ccb27c65aa53d254152b95d916578b9618af4a89f50d97051566b996a3c1c579626b92aff18713) (k 8 15 0x23a58d1db68f67fa4cb1030a32ad2c5863992e489926bc7c26f0b41d96665763fd1315a4ea7b0723b431565dc7cd79a835d1630cd6f61265893a9ea3b3526abbb38af274ab2c4a1aecd70bf22576659af3fae86bcd51fa98ff41d4735c3693a9c97735a4a7c445ae35d92829314163aa393d28e9cc1c2db1f32d43b1a8e9cc14ff1866597f139a87fcd5114e531a986b9bdb928adc964a8a8b3513a9e8cb39191326baa2a9a58cc692a9)))))
(br 141 (br 133 (k 7 14 0x648ca995e45f93e12691afc892551f45cfc57662264c91e63a7d17eb549498a7a45a728c86528ac9465399296abd0565463d17b690cb224bbc1b24b5ae89dd74bd6064a2b45d162bda293a35cbb097658cb6b8d75dcc67a4ed3f24a9fe057129255e7a9da7f691439ea769fd4432d465fa7b318e937474a8c960b17) (k 8 14 0x3e91e9522e8eb2ca327cb72ac4fd0561a2e2d48f1124cac29cc1546d724a98a0e8b89aa25211e4a982830c9f4966a9dc1d2f45c9fa57059eac46193e415966b95615aab2dcaf35c2f6429ea0e82a6a3e87d2f64acb113909ae56a4a8cb0d63470cb9588b17e9915a5cb0c20d864cc15525654b2fa64cf46bd442a57e659ae45c162e06b65c147720b1713288afd3e5e8ad93e92932496a2cb2e445952d706d4fafdfebb1259a9520b644cfead2c5452962d62283cac83951829054c511a2aa420d2b4e4d74eb1a3e9139ec8456a268caf5862a49597aad2fd560835160aad222a2aa521264ff4949f2f5771f)) (br 137 (k 6 13 0x11d45d2c05725275072668e2752eb11625bd8b2c432ca747afe2f97e47539a7a2e973d47ccf2720fe5fc75390f6835389f5889d0998e9069527d9ea3) (k 7 15 0x2229eb2c13b3d29c45b3d970716241d432ad9f2f47c5dbfc978bb4fe228c847d668b2acc305067a8e97ab333d4e58956af8382acafa5d1ca3aec29c7d2f5771f7fcac5da7e13f55d66b1d1c16739495771f7fa3a47d1d8bcec65822d4eb314ea316661abe7a22ca3acd7614f4b2bc53cbf29e5fa8c53b2e9612b20d6661a9d5f3d838972bc65a7645a3aa32ed9e1066a48b5dcf62e8c9ff23))))))
(br 94 (k 5 15 0x8b1ae64848491659f43ea0d2b16ed72b6baff1ae28ca1325ff330b148a3235e43252d46bc5cc3) (br 79 (br 100 (k 4 8 0x3b2e44d942494536597e51bfd1713f5f9470b) (br 80 (k 0 0 0x0) (k 6 15 0x20a9b07347c934dbfc90a7a05324e6651a42a51721aa7d448d7692929ad344ea5e0a98852c5d31858bad4ca32a651a642e6a631947257fb2c45d4a9fa620a590bfd17445aabf))) (br 84 (br 130 (k 6 10 0x20c45a6d1f1422b63e2431f5c88fab4a1418378a14f4bf3f47c894db0c4c91657e668bb2c2654abf) (br 133 (k 6 9 0x26cb14c8bf56b5c4ca66cb0650ec8b5fb2428ca147d925c85fa653365cfc6a99632d12196899f8f61ae65cc54b17) (k 7 15 0x9b2e43e8de45890a0cad4c96d56d6ad72a6b3916bf2568f942c915a14a5b9933d56cfa24652a6296cf55b4cb2cbea9a5f56d95abaa487b2de7a26e962e6424dc525379f96d7fb5d46264ab234512957e266bf28ca16485c95b336a85197f3322c3ca5690a6597111369589ea636f2ba3ca429ecfcaf6b992658a51ed7f17))) (k 7 14 0x2853361cfd1f354cb136293531cd336b992122a2d74a2c9596ff1054f6724e8a135cc95ac4424a45cfd6f6b8de5797e25b496a945275960ad284ee9117e64ad49d888d713a2fd3f5149d659ae7732617171866ba0a11145d06106991f5114651799a94b11fe8ba22d5099495fe8b8a54cc971fe0acb20a8ba225aafd1721))))))))))
  · exact (br 140
(br 86
(br 135
(k 6 12 0x2ac28c9b67c6cdb2675f0c133e3692b0c33d3161d0c2acc38d9134ce0ea1d4c29e6651a864b4bd61cbc8d867c6d8621666116c3a1c4430d9e5289330d830b)
(br 95
(k 7 13 0x4dcbb9834926f8f4ac2ac9f5959e61cd4618c35ad4c9288b494a19ad1c5a8c36f8abca64b23055d24a99569bd7c5789a3e30cbb2ae4622659aac8b998c313e61b3c526bb238dc4427eab54e2654c558df4733e362a651aae4648e23070c38d849b0cb591a5705)
(br 80
(k 7 11 0x1b946a785f1c5134c96945897a37234c5696f90b4464abb0f6469124e92613a559f54f23655c949967acc21c912649d5992e478872048f25d4633c9ba2692a04995dad4a785f1c5134592f6f849936911668b99897a473d1364abd)
(br 130
(br 69 (k 4 8 0x10328e9eb5ae4b52cc59a62c3) (k 8 15 0xb96349ccf44e912bc931b28c337eaa4c53fb6b1a2cca5d4d3f9e96d156890e555134aaa758d2729bcf4921245a51268642b0a62bcdb5650c124d5453e343b931be609726798627b492469319e61c0d112bc6613ab5222bcacb6d14e5ce343a2076d0e5ad2aa5ca758d26f3d24d9c598c3304cf9b8a4b0c7653c9f30d7230cc153df41324baeca32cd6a114b924cc127d2f42d4e2744e9264f932652d48d6191b42dbe5f))
(br 85 (k 7 11 0x14954d470cf4ce532555c61ce42f4d992c8c46d232671329efa2ccb52666da46cfb386cc8cdb24f33928c32cd171108f4bcdf9194a5993e0deb7ab34914b2d1769cc44d967c2c2157a5993a5a8b528d9f07) (br 90 (k 7 15 0x60c2d0727b232066fa0f351bea18df918c32369bace1651d2389a0e206222ecb330ca31ec3b9311b48db6ac89ea4703a384b56f8d8dba1ac26fc0e6a978469324b94edb28cc311ebb88a0e5f1b64f8c185a0e55d3d41d1b9191336e6a2048f28c9b246c388d9c2695e6c8c32e91141d379a9492bb114b51b2526259a0e8b) (br 55 (k 6 10 0x36c9b22c97aec19a6e89a4acf21697a468d976b9092b05b6899264599e24ac12448522d8644cb3a4a45d14bdad2492fa9296d768d) (br 50 (k 6 14 0x3657a609725dc949294e6f97c5d97a8b0598e64990a81a5b0b4bc60c44c2c688994f5514f4517a88a7f25949b28d) (br 45 (k 6 11 0xdf53ca70b339976479732522c478618ec6f9865f0b242c4ca7be837d434bd2d94924d9d488d9842ce3489a22c7b5a13eba9fca64a30d168d) (br 75 (k 5 13 0x93928c26f94e4c9167333cbb0a36d87b6099e8f1215da7414f0b48d265d946b9) (br 93 (k 4 6 0x10b929174521689af6b4924a3) (k 7 15 0x1beaf1ac7b13353d2537d823d94a9b29c8b28c1fc9394893126493088fb0512b32642989360a9e14d5e92932cf04297c8b495022377747d4b214e60c2518fe4594f2913422e528de349223ec128d12c3))))))))))))
(br 82
(br 136 (k 7 13 0x264891c4a7226246bf3d8b338894aecbf2aefec894e46c5d966ab25e8fb69f4214a35d95e5996a0de3eccd4f2d57e60a3453eca3e942bc89a3a9b26d1134cd8e23d9e4cd7f2d038d74fa9987117d37134a11d4d95a84d112a1459332bd4ebd) (br 96 (br 92 (k 5 11 0x25297b3b651032168253b3b151b697d7449a3e52e066ccf45a93451a5e6d9745d9466d) (k 7 15 0x22653a045a9326d0a79e974bd0d95192636d0310abb28e6e0cf2dc0c51b64932150628cbb89840c2d2f539f426ca32ec9309240a0d133e87d364ba5e8d41b28344ca73e83b9f4d99e8da44d7a469043790230851ad4da2e824e7a8313651ad4bf3e824c853ea0cbf0fab5ae849a3e493651a5e9342d89a49a3e1e50a22a949e4198641d17cae9250f22bad2539d468ba3683e94e792d57a71)) (k 8 15 0xfa9e8c29693abb0de9f91eab2bc5090655acc85a829193ab917657b3c91a5225cab4ca9e1b27d58557a0a66458af4f52d5aa8c2bc44a7aa118e8585a1e48cc718e67b6d1e4ac8ac8d3351cbc3db16519b6998bf4284c91250aecb32fcbe25e8faeccf2ccbf2f4e214636e82b59f54f2066f175584f651ad53320642a666e2baa0cbd4f47cbf419411570548cae8a38aa6687cbc4cc99558e26d98e5d9670b14699a7d7254ccf266429334789c6c13e41c2d0336c6d9324ba8c3e8da9e942ab5c850956b95995e44c859166d94655ae56a2e45f26a91c4d331c46f0b336ce2b55e8a310324ce250accab2bd9e28c55acc99c4d7f07)))
(br 92
(br 145 (br 94 (k 4 10 0x112269b249942ab40cb336cc3) (k 7 15 0x1b5365290db31c49a15465a92955915365424c9f45a95650934aaa4a4e62b6d2da5b62a6d1264b8a1264ea28472269074bd1228d076cc742d4c34ca8697a4a8d9be6088da6575126c10cb39496da0ea50d24af5ccd947d03a08af40d1f8acf4214995d9465989937ca3619269d)) (br 151 (k 7 13 0xa5ac220eee971b62e93ab330441986609665654151c41a8f5d8d8c3304b3a5841b0e86166ab958ab6dc548d93f4c8db31d4660c3c5193e55966a193d306161bd870509d2f53d85ac6574a12f6a6518a3a18ab28e6707) (br 133 (k 7 14 0x214832ac8f24c9eaca12e81942998d8a7102832ac2651661956976fda4368fa5e8bd4289f8d92538845a7cbd2ecc32ac816fc5424d13908a7a4d139c91392a6625cc65056b49533398934186124c895589f6dc1cc9a8613f394cc49a660e36c5d17c7f8dacc4c8853c88a4b96a29cb3264fa27c652d49a15e5a92e4cc74ba0ba3ca0a4ba4ca5c0e7a2ccbb264dac1) (br 130 (k 5 8 0x28695a8c8a89f265671b2361696a46d2b36d7d2e9574e63ac109ccf45d23eb5c75b707) (k 8 15 0x10344d4110350d150b581a4a89c75862068ab0d3f6b17a2d4a19e92528d334ae3adb1b64de069985ae965d957131165dc0e3b5f08dc0d86959564f4bd6dd644e9079e895b04db43c6d96b89c1e3b53156499b612e5ad958d554619269d13430cdbaeafaaa974bd4f60636e2a176959b6c115752e7ab0c94df0b3a58b5559b7078ed1c6d8db4ac4ea7b1b519152ce4a12e51b0cdb0fa8e89a36cba9323a36a7d8227c6f1164e946c32adbf29)))))
(br 96
(br 50
(k 7 14 0x99c0c5b1dc539324babc4c902b50ea313644196620c9b5d96a6d0b59e9345994e89974216c326cbb4bd4e5996a7d053224996da0641844a2b6d44c36d5e56623252db9d1377d599032151f2cc9925d768d08d2256623d6a092b54d82e90288c2d2f5391b52d0342c7b26d3ebd)
(br 62
(br 83 (k 4 9 0x9706f2d50224d1e3998f0b1023998ec32172f) (k 7 15 0x830b68d25c2364d9cc8123d2e8789340cc7468d941a8c0b6359769351afc4baf52705b1fd362247931d261e4934c863a4c872650618e9328d7e30c468eedb2648724d2eb31026c840cdf24ca4859b76f58491c6cc74d881a6d134788f25d46b5))
(br 44
(k 6 10 0x79204890a72d4ea4d0814c8e23d1024c829e7a8131d1d5a97426c8325d4e5f976851465a847ad5326d0bb26d1b214912cd2e10297a9cf223d6abd)
(br 38
(k 6 14 0x18e8d4d8fe4192247ad4bf0de5aa062d5b6af08d1b4854daeca30ba5e96aa706dcccdf579862f4bf4f846a7ac35183991e638ba79414832154e89)
(br 32
(k 6 15 0x636aa02b3a92a3a8d1b4bd14e85092368bf1743d18ea5a3e8d2f46d0e91d2f46a10f388be41a268d0943517a3d15485176aa07a2e97a751b67a89)
(br 26 (k 5 11 0x4fa924c8f5132662cdbe4c9b455174852f45a92242ada184b53697a71) (br 20 (br 68 (k 6 15 0x37c8344d49aa95d30a34251151d1465e974550df30d1a4c88d024e23087222db53d01d9989f6f9326d) (br 72 (k 4 7 0x24a168cf5b4928d2d45517a6d) (k 6 15 0x9f9490f0e765634d9456da2526ca2a492536717d0faa8a32bd491de4a8d15446a3a5d16d4951a6d1294551abd1154694e5ea4a81))) (br 68 (k 7 14 0x851b415cea2e87a31d4b47d1a37c99369154d57a1d11e0990e81a490948d899638f45fade45468df264da428792b222a34975edb44b90f17d491866f8c28344d1a2a8a32f4ba42d5414ec0a935d12e991e8ba368491b57b3d) (br 94 (k 5 10 0x4d94e4091eb50939485e5db22358ea6ca345a94e79) (br 54 (k 4 6 0x1852c2a49b2bcc943651a4296b6d) (k 7 15 0x4f90e8f1cc1d64a812d418e9325d66246c5aae6113681b7c535784da37575a5452cc975d83a8c43d1256a51840d1faaa4a8eca424c5428d94122d4a3214f21364bad4a32bdb28d051ca5153651a3a88d2d63a5d)))))))))))
(br 94
(br 111
(k 7 12 0x14315e4b94f0344c25e8e5389720f4b85a6691a269322a899134fd235096a5794ebb0a5d1d2f4f84e9ee4644c94c8c9d49acc1fe522cd3f4553e4b97612e9f5a88d25d150f24b916894eb0c2470b4469241d1120e4d217292f6aba43159288dc554b9b90b4554eab)
(br 131
(k 6 11 0x10a91224a1272889394789d2e9344ce169192627c9b48e062751b599b67115645a662ae3624db646cab59c9485a466d97c575252d533559254cd2627c938196713)
(br 136 (br 66 (k 4 6 0x2ad126c8eb3f1563a95f23) (br 71 (k 4 9 0x14f4dc6f29d136944d3f16a9291323) (br 51 (k 4 6 0x1e51259a9ca1102509127b) (br 46 (k 3 3 0xa7112ab0f297) (br 41 (k 5 13 0x11f5e4592251a3c9425facc15e895da069c9ec81a66899573f0afaea069cc8c97) (br 36 (k 6 15 0x1c49122494a8a55e3411094390e24896a3c9d424cf25596ad9327a14e438922508792fc539867b44da40e697a36b31eeba81ade9cddc27e8681a2699cfc579564894323) (k 7 13 0x4f95e53a252307319686b327e91cbc50a471b0b25a8d93e8594887d129421426515cea48c9a30ca7449ec234e22c94231cbb2bd122be469f92e2b0e2d08ea50912350a159a7e918812447d094a113475224f63f))))))) (k 6 11 0xdb2ad5348c0d2639f4718a9b23a8559436da27154fc9795e8aa272347967251395866e17f232cd0f92891c2e921ee264549797f2313eb3388a08e292a271548d0b1b))))
(br 108
(k 6 11 0x13e49556bf29caf2cc5995657b3c2051b519664f91b44cb3135586064ba8cab67855c44a361ad428cab5f9666390a9104fc1ca35994e4795e4bc45a3cab206a35a87b25e9ca8d869d)
(br 78
(br 90 (k 7 15 0x48c813dc6c819764da8c61b7c1bd9f0710251d232da75204e2284fb891464789b20e6f19f2316f19eda3ecd4c2a04e226a712088195e7b23c1d59e619c4ca33c8750dd4236cf1be51b0e061036798671a4a3e578619c4913280cb35204f63a8decf21d43610815089a23e50914ca388d4146cf30ce25d0c381903328778f8653495e99) (k 6 11 0x41ca30ab8d92b2468ac2d136f8df51aeca70df5dabc8d98e51acc4993924cf646ca35d8a35595ecf))
(br 76
(br 80 (k 7 15 0x2aca2946368929b4368dc39902a33a86dbc9791c8cfb292333c1f46515492518c64591336da58144aec5d8ca11641aed3328c978d91b4dc9244d0b39956b3102328920ca7596a3a2273d36ad4919668393f41ca79e90705d4936d19455468fa36da436804057248ab5d5151bb104a4291b814482b97649acecac7) (k 6 15 0x26e92a26d0cf52d2351d11a96e14639b44792d639027105d484919eaca0e4da1d4e2292ca1751d9e8d446a3a969419e9042bc6d9e903216c32ecd09853d968674b63a65))
(br 72 (k 6 13 0x9691a8516d4f52d235564993ebf29caf18eb3088acc718d9460f637c6c8d248ca5591e57b3c41cbabaa4a2363298e5591e7db683ae344d1651a31c55a5e639ed2523e5ab5) (br 90 (br 80 (k 5 10 0x13d22251b6c4787559537ae8519d48f223659688f8e9259eb3c2ec8b2cd9e4fafcc7) (br 50 (k 5 9 0x7d1c44d11141cea19c7d30a531d0cf3c8b2368d231ce23ecb440a4b3d) (br 56 (k 7 12 0x928be67a346d4b51d11ab6a5a19e3fc0d2d2ed461f52d1b48d4bc6c0f7114d9be8390337d465795c14e871ec975d897236a1a22a367a3c8893e27e0e26d1e5794ec7029ed21a8c45b22269124fa41d258e8aaa4a8eca51a81) (br 38 (k 5 11 0x1f41be51974fa691b4750ab29cba790d41f48d348f257a5b25079aea5a29cc311) (k 7 15 0x16d251b4948c29e9e49e89f29cc24906147622818e4929611751f494f25909f0df54d3724a8c9719e37d76ab15cc73e9a405f4958529e2228d37124a781d751f3e8da24a7d8e82ea8d8929d259ea0423b290d2392533d20a4912e47984fa1467d1473d408d42c8811e41d3a83cc4459586ca1f4c21f4811e67a41))))) (k 8 15 0x10b1233788d8faa9a83233d8b098f1525c4be4a3e9bf238588f214a3495b623ca337d26bb0e68a836935654548929d0a1f493518854744adbe45a26929b426a2a44a348da22b4a7e519234fca76f9f576ab0de53925246df5dabc1eca391a166d92641ca363acc378c723c47d4d2611647c4c51936a096649c8cf6176459f46d1075949a8aa346fa4c4ce2689558479571326cb34fafc51a4649a262823ec6ca2c94928fb1108117cfaa35d85da3d070faa355838a2c3ea8d6628d5ecf)))))))))))
(br 146
(br 80
(br 108
(k 6 14 0x1732328233e471b19e17e5caaebe1318ed2e8e1568dafcb931e765a80f6bf2cd565aab6aa15aab1ee4696c4c2ac9f5fbf49188eab296c8e3648e270f1568d91e409076396a23d730b)
(br 138
(k 7 14 0x2bca72c4b308596a964f682bb1665daf43e8da1f5765996230f5913d1f21f995e9e46908d27d7e599762acbb5eaa4ca97a5550f4b53d1b4bdac9594f4bdc085ea7b59bc9474bec24f43ecb4bda092d57662b91236753d25689e7c91d1c46a7a814c6ae0627d09a3e91a851c491a828f41cb3638afa6e91a34d511ab15054739)
(br 88
(k 8 15 0x149565579193148c8da0c6c4e55923a5e91a770dfa3b12aecac9b2b64631eb615f575147f2d5336786392e991ed670b13b4d4ff5f88daa85eabb2b2fc7f9aaad9196a2faacc8c3c972acd7c59c2c9c97248eb33b96c4c5f96a0792e4ca348ea972d57a2f49a11b56e724bc8d4b2f4da2a2496c48d97e6397b392651a214a356c1c4b4bd234adac8d24b51d234ad4c8c72d4bd2fc691071b58e5f96a5e926922f5730f)
(br 158
(k 8 15 0xcf56e8258d435dd6791c6c2ecc711e6a9beb92f4519184cabc8f276bb6782e48a3aa3a4fa6467176ad59c2d3f27626b4954539a593f574aece55923e63d46461ff514e559171a4a72acc8d3b96c4c2c7815d456f026fd14c09522f6b2b8d753317263d445e99e8fce64618946d7d91923af8db9d85ea364be04a98e8d59ad248ea6a8fd4539a58a31b763296acaa323a0c1c4b4bfc4af29ca822a4bf3a9414de6afd)
(br 58 (k 8 15 0x505354444697b8123bc91aac0e843125b512366a8fa5a9a45197a7e90a36a5ebfe923ff1a6aaa44a951c88d554e245d9fa5e9e45994e5d96a09742b8b72b08b52cccf3fd37356a212ea5a8291aeca71765792eb30da1e9fab535424d66c7cc9114746d3f4f29924628a7e59889a8287a17516c4a09e63a54451aa349505992a4fa3697ab920e6da2644d762346d136a7cb5062fc6dc3caeb0aa7c2d1341ea225a91c4d372470f41f4359) (br 38 (k 8 14 0x13141c8e9475e95a9691d6e6bb4917a349aa4a8bd54e242ce168ea2683ce46397e3da723696698a0f591475e9074450f4de3a569477e93917a7ee5491a1e9bc742ee3a7e9475ed0441d0f3fd7a56d64574f2a4b3311de8918b2a5a8339564ae8bb8e97a7eaa48ea1e3eb3aaca22ae9fa79c287e96b072b6624e452e7288ab2790b55ea3a5936de46a855a268d952bf28a8dacc7fa36a2aecb50b31b492c7a48d69027f92a6aaa712354c0aa26a9a47f9aaa9bc8cce146d4c4f38d) (br 28 (br 198 (k 5 8 0x3f51d2b4a91fa56d2443cf2a89bd615317e888df4fd10f8eaa27ee14fa2655b79) (br 208 (k 6 14 0x1545921441254d525a7ea64690c785a3e839aa8ece45ea3ab915ace8ad677029697b5923e9aaaacca924897d3553542eba88ada222bb568ad3543cc457a272cdcd5fa2938143e3b79) (br 188 (br 152 (k 3 6 0x2e4db2ccbb3f4ad) (k 7 15 0x43d372166a89924485b6ab49abf4a387e5688abd27242d1b3fd1f44d11be8ad56511b6b3a5842a4fb59446ba4ec83ce54956441d3f3ca93115e949445392f63a475417eef4beabea5a1ece911ae91143e3a2b4d55e90b51d1d7e90742c83a8a87c768385)) (k 5 9 0xad354bd2268ea0f3906adca626930a5a86adca6461531caa828eae48ea5b4913196aba5697b59)))) (k 7 14 0x10744d2d47d7511dc8885ae86d20aeb49564226cf4fd235d85dbfd372ad6648cb341d8e6a8655aa642ed56408cf7f9aa9b87f9ab49bc8ff2d4d54c9a45f9665a8fa2ad7a5d8bdc28bd1aaa448c6d9585ec8f0a5fa9e4b96623f1d1b4fd83ae44da96459233f5566d8ff958972ce162ccab28e2641cfd47d112cc8392e59c2d13218bd2cc59b1c95a725cafd26264692a4aed2539678974c54e25))))))))
(br 135
(br 81 (br 136 (k 4 9 0x18b94a8a6a98f2330c2d499ae95242ccd43) (k 7 15 0x4545c98e5f85caa23aaa4559865ca5c732c4d215aa91cc9a2c55d2dd241e5722e56256a142ac6b91a8699b3617f49959b6931515c53191ab24569a246619d4b154515a09612b65f2d0732151591a86998cf2b4c12d5b6af)) (br 109 (k 7 14 0x15a949295a8bda285792f2960a3615eb52acbd2c58e214a92f4af31d732315e358b64b89b25c4616aaf2ac55b3c58b1cc625c872e4ab31c25c793d85683a6c99218a4abd112f4c72e4e644507632829a8c1d04ff4d6561feaba6b2bb18c14549753e16931264d9234c58e2c59e60ccca592e46d521c4935e94f26d62265721b4732a48b2d55ac3) (br 97 (k 8 14 0x888fa7e982a917a3d9aa88aac89a9c3655942ac4ab8a964d5d99a964fe265252d47e3623689b6489cb51f4445f6111b5497a5c9565a897c2d1bb094c304cf25d522a4855e8852a4995594363d0b539622d4ab2c4a917449a642ac7954a152a12eb52ba42af44bac4e29b17b22cb3916a1aee97456164fd4399841b0485a5d318dd3c25c955a97204fc7af71b5892907d2e6468544552bf0a991a262169329c2d5362d5565393ece63f462fcab29c7613546e925ca154b2a6f62a54b50d139f86d1ed16ad) (br 137 (k 6 13 0x9712b16d62c72a43dbfccf27e9992357d4d4a4bbcd51da489f933232ee2cb3735475b24c53f2472bab9494cd3f5365aab0cf31ebf31d56831353fd568b) (br 141 (k 7 14 0x17a6f2fcc7918a5aae63c8d0e1295e97e63c8f1ebb85e97e63c8c734ced648c5318c7320d337f8bf2b59e9b063a497aab949364c7163a0aba98931a6a8b5b59c2e50a4896aae953570bd2798f4b9185cc8d8342d064b4a7b6666ab) (k 8 15 0x13f454cf95aad4b0bd2e495b051525c8ad3e169319e4d98249a0c6793610c8b33ca62d83799e9b318cf398cf17a63a6cf64188ab1c56b0527430cf29641b06173305ecad5e638b9126bd33cc71aa4291e5e8fa24c8f5ce1410a4c9dd72531721f5323d9aa2f51f2b18e1855115cb15c8b15ec1c445526a97a6c8d55c92a3eafc2c52e4c9b26797e11a96af41ce52bf26522444d95aab55631e95a8ac10a6cf31c5a97a3e8bd264b556aad3723))))))
(br 95
(br 136
(br 93 (k 5 7 0x1363cad448d1394ab2ad2a450d134dd55948f271) (br 137 (k 6 15 0x2cd7a5698254d549dab63d9568d16661ad4b5b564a4c79d8ad55e943da762a5579b1579116655e1cac9b25e4753652a56a537d0c72ceaead9569fc8d2d) (k 6 11 0x1c46f9eccf24cc717a56aac459569689b4dd7b31cab9195f4b455c8eb618f23a1acc4a676455371569dca5459188da1923c88a9254adbe8a4ced8324693ded6b1b35b50eaa2a65ac3)))
(br 131
(br 175 (k 4 6 0xab09f22d5651c4c2ae46b3) (br 160 (k 4 6 0x31d4591aac41a56459471b156638bd47e36b3) (br 170 (k 5 9 0xad2a5571328d4526c2c4d9638d9a29ab23272ac95335) (k 6 15 0x4ac67cd44fe264dcec5a98e11b4295f572f6b3ccd45244c75592e37d262ae262b2a8a726531d1b2ad662347b2d54723))))
(br 138 (k 6 13 0x409f4852344917b590fa5eca42f4af94ab26aa44650715867220b1224caf2f652b10b10e6523ca544990aa68853689727c9396a3e578ab5eae45795f20caf2c24aa450a3f87faec7f2cd824b546a9) (br 127 (br 141 (k 5 9 0x1526a9625cd253b47c524a94e59e98a9b2d2faa0a761636742a5a5e85498eab2cca32eeaf23) (br 137 (br 150 (k 4 7 0xb5c8d3350d2b26267ced4d) (k 6 15 0x7913b536aea8a668d2d4354b12e69252702c78932ee3e4e6765ed545ee6c5597695e44aba3e9d97a28cb3afe1cbcb1a25562949724a533afdf45ea565353b50eae28e7323)) (k 2 3 0x31e46bb))) (br 137 (br 150 (k 4 7 0xa92e41c5aabe96663c8d4d) (k 8 15 0x15f47cac9833b5351d25729262afab2a694b0bd366975d4ae52790cf94ab2a6a8e2ae5ea92c2ca6be5255f8eb368d0d52e6bea38de318612c53e67ad45252b94a6b9109749abe59863cc4b35599f8719e4fe76524aba6729af94b19eadceeb2a693b4fd272535fa385cd25398e929485494e494ac290a727d9adf45598d6a897305726384fb04aeb3d3153467a772b9485ea3f292a45e96a56b666b5505d9463ed245aa72b9566fa2ed3b0ab59d2c5dcb1aba8f2b948bb28cab638569729330c48aaca318e51ce49ccfdab23)) (k 5 12 0x141618a4a6a5ad059e18341a397a9ba5b1b4851f))))))
(br 90
(br 131 (k 7 14 0x2361fb4985acd634cd1323e6c86dae4a5b1c47c6c5e96b33d1455a26d5a4949576e24ed1f2bcd9988d531e23232261361eb1c25f0b451564bb56475f14531ca3c6d2b59ac618eab18e8dacc4bb6e462a4df51d043e8b1a486ad24813488f2f4d5549b355) (br 136 (k 7 15 0x15a4a5873b2cc94b6c2f4ad4ba9a5999f0b14956c4c59a6628a93c2d3b4ce9a5369e2774db0861a64a93655a5e5618ecdc6c943948948ea29105795866f7d27629b432ce161b2ad89897b6d3326663c2e6f5f0ca54865acb12264a923cad6c8d93e98938cb4cb8d525c6a98f97389491c75252424af23c9b24ca5a71c289b4a84ca5ca937cca1311c585ae92e5dca559264a4a62a93655b23) (br 127 (k 6 10 0x1234dcaac4cacac22e47da885c8b7595061629b134ce432d1564a57185a42bd2765e867a47594c54d5865a51d43535234ecb7d5e831b0a94cd664ed76177418d9b71f) (br 137 (br 150 (k 5 9 0x59d656b262584df4c4b9acad73b5345ca62a898f23) (k 7 15 0xa34acb36fafe8fd5c58d67a4cfc6f99e9f89eca49aa4627d5a208a69fd252b348cf4fc8f6c87d0fa45a3d612cc714ad7a48c9f4ee3f4b2f64a6a25267e544a8a3e6cab46aa52a8cf45ea3e6cd86975f12918551a48abca5599da3e6c91f2f456b66c20d2c3d24bd4ecd9116414ce5755)) (br 133 (k 8 15 0x26cdb19f4109731d361369b98d8210cf625ca66786d0ee47b3c534589733d7743097a694336c531dd3d67982554dbb1a0c2b6a69a4771732d2f4d94b84c9a4774b4d9678d54ed574dc4d93ed92f582c313d2b52b67aee1b74b60ccc2ed5a4a41d53260ae51b31d37b58ad504d92f4724b4af36439ac8af364bb0e4ad296c1a38a5aab294dd1b2e5b6b30b356a564d94911ea92ec9737c4b9bf9d2aeb6a8a6fe3c145552e6ae55e8b813b8c7292a8ab44aeb2651c447ae65a12eb309ea592e9b578791363c9527d1223c9c57a26db323) (br 170 (k 0 0 0x0) (k 5 15 0xa358d439bcec1bc972ac834ec5b8dd24bd2bc46d634ce765ed2d5f2b2a3cb4a0a6e9ac851f)))))))
(br 85
(br 92 (k 7 13 0x11d2969685894e6cb0d2e49895a3c932641d8eeb39b297919670b1664b459d0636ff25a4b67e4b66252d2baa9663664713095479aa2f43d06a7d25d0a11e8b2a424c6a852492d4ec58d5cda1f46dc692d1f41f65a6d51a4315246524a4c7447c8efa2cc9348ebe5649dce53127698c8cf22c4a3237215168307) (br 74 (k 6 15 0x25c9c95285264a0b642a49f2b63699a42aa8408eecf25d233661636523556268a8d955622c31326a9466cabc88926b30da2c94123532949116a889a65b2c7) (br 86 (k 7 14 0xbb9192699842977234cc9f6787727c8b619670b0975e90a459760bd4890b2328cbb8dbfc6c885a46bd2ccc32893b2f4d9329232651a29749264d9af92317a59b66aa17a591a53926491a76d996c4c48d7a10b23619762eebeaa8d996c4444c4b923235e88b5993307) (br 62 (k 6 15 0x44d1128d9e5992e8ab0c28d9e8aaec27cdf8a9668ea3610b2346dfe89a224e5291a4f648c93479335052383af49995b91aaa4ce6ea0b545d9aa99) (k 7 13 0x44d1b41c2ecee3484194e991a446ce50a49915578c32633996ac4226cf2233f4bd866395e4744c91f2d58b643b93637c6f21696a464ba2a7720d865784991acf37d663f4cf5daa45491324ca2c8d1e2268d9fe83c8c83d04ee2048d53966bd)))))
(br 145
(br 65
(br 131
(k 4 10 0x14649b049b236b12bca9354599b651ae4cf)
(br 77 (k 4 9 0x2ec6a95e5daa4b14745d95f0b46cff) (br 158 (k 4 8 0x1866d91ea92ec6cacc8aa5a6ca8caf) (br 41 (k 4 7 0x25cc10db1dd8660aa45c95260a8caf) (br 32 (k 4 7 0x186b12ec5d9b64792ea928caf) (br 194 (br 50 (br 87 (k 0 0 0x0) (k 5 15 0xd9354599326fae42346f3f9b24c9221a976499624792e59972a9)) (k 3 4 0x264a925a8e8dab9)) (k 4 6 0x30cc724cbb1865daa4a3)))))))
(br 60 (k 5 11 0xb1264a91625c977852824c8a354cf45da6c5cc1c5189b4ad074a5624c9aa5e9522a52a8d) (br 55 (k 6 10 0x2b491254990d2369325ec6d5d9229b155216168fa3a8aa0eaf176a91b65495e5e926618c35c9452f6c69b57697) (br 50 (k 7 12 0xc32f4d51aa4c511544b156964167674ad825d90b47d1157ca42ecaf949a4215626a95a991665791e5daa424c815c8d22ccdb5ec61ae4fe4c8b90c35cdecda1fc6dc68c2ce4b909385a65292524cbfd3f4468a30d2219e97c2d1341db297) (br 45 (k 6 12 0x7d254b91738512b3d41c6a9728fa3683a26ad09ccac9b589226a982525292531347d1b4450756894ab456b04fa4a851a6caf2cc5941c44d0b46e52ad254d28d) (br 40 (k 6 9 0x1725899ea317283a36b336c59a2a88a26c30fa62461568b22b4d22b6b212e5794661ab48acae522b5528d) (k 7 15 0x222a31466d5ec5697345172d917a1b30b28c47c4d1156a0f5509128d134451b5155a3887f2b48aa8d455c9b32d1fe83946a29b34101a5829b5d92e3051141d5e51883a56d48afc492495ca5626a8b1445321363ba0e249325db04bd20ea93e8c1354a930d2a4b5574ec851eca32ec4d9769695e498492a6aa4cc7f3590b0b47c28cc32ee526aa8a4cc44ab97651b1a244a3949ab132366ac1d5a8d)))))))
(br 75 (br 160 (k 5 11 0x50d3b365211b29dc751b47cfd3fc46c932cc8f50e167fa3e28c918acb507) (br 165 (k 5 14 0x9b20c8f6c90a57a7617a5ca36b333cc350e5b0b47d1d454535728dc4d07) (br 170 (k 5 12 0x287373f4ff1152e4ad9b9b67f9fb3b18657571a18b330d439bc2d1f44d07) (br 175 (k 6 15 0x59a8e2e4d5a19fe25a6c8ce9795eb350cc39bc2d6314385a2a9b946b193761cec445214566edb41caca9a4fdff13) (k 7 11 0x51b6cb31159da3ac30bd3658625ed91a5112bd670b1b67e9fe2226ce15715761656d0c8fc6c0ff4cae49bb0c93858c3454a39d85497258a2ac32cc85a9a9dbfe362a29ca930b3fd1f4545dc46864ecff446272d))))) (k 6 12 0x186599fe479765eaa44c672b113958a64146b19c8d2489aa15eb144532710f6549327d0bd2ecc22cd1f44d31a889fa62ff6253926562ad))))))))
(br 152
(br 86
(k 8 15 0x23e9d9b250a6e96c6c4ed358d9b64ed35618a1b2ac397c3c566665396a6fae26b49ba34a59daa6a38a916489565493666b13276a3a5f070b321ec19985da36aaafd0f458aa873468cb0f11b2d112429524593b22e66a4afc2ecd22c90244aad8625d0f3054e5a4c11843089ac6aa42264ad754d3f4d3291465991655b656b1105abfd378d89197ec329c5f96adf16a9bcce2648d2f838614bc851cc9787c848189d8e70f49d4b13a51b6d0328a9b91f54d455d953aac8d8623e81b0d1636cc32066dc7c449831143d4e2468889d35692691aa590b288d645d95661a06b95a91f2cd0749c0ca40aaebb2aea62fc7f2bcc3278ff3b9672340dbf05)
(br 92
(br 126 (k 7 13 0x28e40c75053fd0f49d572b0938ea4282a4ea1aec349aa4fab22d451cccdf9d87fab2b537ea624e3a2d68f131425f92d4dd6abc8b3a793799c6c43e764ee264ed13ac845c3cbf498aaad48fc3d0244d2f49e8ec3) (br 130 (k 6 11 0x13d8aa3a918a79ca8c5a91f4bd2b49d239e8b527691cf4ba2ecc316adb48e3ac1176a198691b5427cab6d96a518b559a4707) (br 138 (k 6 11 0x2fc409034acc349941a39b71d21e4d0df56676a38dba08db8d86aa4d4736e3b2d0a32158623b2d2fdbe6d21e9d) (k 7 15 0x2469bb1a37d3b535439693b13133525fe619b691a6f1b24697c3d07047a5eab31ca3919264fdb614237956a392691b549997e5ab042ed3b4ae464fb7c61956a9c6e2611637d042bd56b514b54db74f09daae468da2659b7e0e1b640ad46fa37234b6071d1569b8db87a0729))))
(br 80
(br 103 (k 5 12 0x25ab553c3568246c8f54d37153614bcd55aa671d0bb4591b40e83150b32be660ca4d4756b11) (br 95 (k 5 9 0x12a9327d4153c4b62246c6f7eccc889fab5093594ab4565a3693d829fadf) (br 106 (k 4 5 0xab2c4505566f29c444a58da26b5) (br 90 (k 4 6 0x11b4448f0fd4096252aecd9) (k 7 15 0x36c8894e7e87fa2d46ab08340e6e4b5168288ac6d0523693a0afd28e820e6b1a8693a26fd45489a8c8e8ab36e5a82c454e25a91abb113f44f646a1c15bebb2464451540d235dabc53a66828df5dac4538a537c57cf649a2d76b3)))))
(br 68
(k 8 15 0x36d631272b0bf41c6d4340c6a946818c72cc87b062215649946bf274b3305fa90887b04a73315d4cd2d55a1e8284faa57e8b1054b4972a5762070543d82a714a588b12760a455054f455cb4fd2528aa0ab123a7eaa57e276ab274bf17eb1123274a75d92b0525daa48c8e8dabf11d81c1582df10546d2944c8ec448290aa4a3e9d6a85592ed54bcdf29ab68d95a4798e822a14d529c5d9691b1140c43daa51c555222681a528ac6d054bc48c9382b7d6212f11485151525194f0f26e6ac1582c3)
(br 50
(k 7 12 0x8391e538c32edbeb10eabc9624e8bc9349d2c4f24449215efd446526cad44a5624090a46b541e4d97ea2ac116a889aa29c9e8c2b5274f22c8d510a57a3e49bf5114555218659a368fbf5150c1a6c465229caf07234ac49d1e43f586a927a46b06720eafd485b295)
(br 44 (k 7 13 0x6114e4791d4152958ad45892d444fd6c9d4474fd4a56a6ca3457b54812143656a6a8ea1ab1d1b4fda4a7242902c1115468ba7e911454fd4b5059c9111351594a94529522fd371630f16661a3b23468a9294b11e4a230d272cd0720e81c742355294c5682292549031d4a48f95efd5a8a51aa58ce4691626ad260a95) (br 38 (k 7 14 0x21e46a5282ac4d50d58ea5229caf28e1e4e60ac111a5788d519624e9054b4fd105bcacaa2c44f25a511c4911248414929aa8efd44521a489abf652186538eb11305b2b529422ca70b128d36c3878db30caba084dc3e6e474c34a52137e46252a48d2289534d674185515a4d2608f254bf5215a8b4ad4d54e42d4a329d8242a724e9e60a95) (br 32 (k 7 15 0x2531d4b4415623c91a4093a11d444fd276923a924d91a56a4a54b9d03ad2492948a52744ea2230ad4f22c5b38516a609624b4c1574fd9c8b1a489d536526cd54828d514481274b1052c19486faac9d2bc6f986b122c7e8e26f94618622b5348c12744ea7a30ad4f22d47749d0744d3b47caf2143490a8196b1d45552107a0aaafd485b295) (br 26 (k 7 14 0x11d949b2a4ad4d51d48514141427c978d91e94ad4853563a475154154d36ac4878d95aa745a4793f652a5206304bfa0941ae8bf998c12a4b1618692c49d295491e4a9305be20ac153847d038ea23290c734b0b490fd949e4d92a56a95) (br 74 (br 108 (k 4 5 0x51460a346d1569b861aa57efd2ab21) (br 84 (k 6 11 0xc12cd3728261afcb5166419825f8bf3c9374688f3f56b1d0c387a3e2fcb58eca4234fd94a3a474ea236cb1123a9e93b15) (k 7 15 0x2aabf48cab14a58c144756a1cb32a88c20c93a3f513445aa48d0f5442ea045faaa39608d558ca4309622c47349266618bf6f890a74b11be615448291b36dfb690c31111b49d1f7e94d88ca56a214a325c9b274cf156af2c428d7e3ba7a4d93ac36a9a4619be3792b4cd4e1fb291fb3d2bab6a7a7e9856a1c53a1be53b04ab33cb31823d9466fafd4a79))) (k 8 15 0x61aba999056fac4d51058ea9a7e91ac120aa511d574613f49d3c8ea6cad44eb1a4291d48562608ea20a8ea75152c4c1624f2304a51fab5948b1274c19c8d5304a51c888ad5b3851114551a4e5054a5154e9290f26c92952c4539ae91596887a0a9d0e479304d94e5fb551051b5626c8b1364ea7e8b118482925391a4d945511469aa48d0f4e869105a4c75211473fcd230bf44e91a22de44e89d3f6f2791039aa8e7fb656a22a369fa4ede47e9be53ce54b6d)))))))))))
(br 158
(br 130
(br 143 (br 160 (k 5 10 0x41cdf264c13548d8de4b893294db60a0e6aae4355726c9942e532839aa7d1be4c9aaa1) (k 7 15 0x29299166819b6a70b340c9f36e926cad4a9a7e9a8fd302a2b5692c312fb598625f6b6cec48da766dd3c48e92df1b646cb340cc35c93554e6e30c60912dbbf94d184d9a4de4bc8c35c9076c91b36d23a4dc4476d65fef26f830e767f93f1b41d2f3f4dfa4da44dd4926ac39d8ad292bb9189bc8cff598c181907525b751)) (br 131 (k 7 15 0x156af95c2d2708f33e5697d8c830a8a730b8ea6a97d4d4328c4ae3a8aacc2ce3a93a6a8ab6caca7216a4b97eb320ca358e9258cb6ab95750cee2fcdf9d8b328db31b2da2d6b92ccc14c823e964b91baed256a276bf305bf23) (k 8 15 0x61d85b952c2852d29e6fc0eb26c90328469366f2564d9b8850d64b9106d9a08db1426cb3cc0aaf4da49af28c7b9cc6c30d5d2663660ae21bd356fa9a9792fa88609729937cc39cc8c605aa284c12bcd99cac2a0c749c912305395cc542cc5fd4ca340e36938cf85a3a15650ae57911d48ed7690af85d645d9722e4df494c8166abdcd3757a5f0b49c60c754e1766ca071b49d2323685a46a5d245e5038da9693d856a524a4ab69bce4ac959b4a724be931b49c9799f0b2c260c56ba132ae885a3b8f53abd6f23653bfcbf2a68ead48591d2ba53c2ec3690ff1665aafe36264b55364653d270e19e284655d98e5f97260c6d2729a60c76832b)))
(br 126
(br 131 (k 5 7 0x93a568fd2d2f13b2bd6a4b943412428fa568d91b49e82bf) (k 7 15 0x15364cb32a6998df4ce5aa09822ccc15acac2fe82968b5276a3ab35d53d79584349666c943414ce6f1b0c9a670b9bc9c96a825fa6f2105ad256954539a589092f3b284d99b92146c4dd5fa49b3355f82d6d70b15b7112185d95591595256a6f987532d6619be99cee5b131764ec97cb5378d85dbfcc34ee271f))
(br 138 (br 80 (k 6 9 0x354a92ba3554e6fd845a6c26ad04576c25868228d6147451d05aab9246206d5a0de496a56aaa46a0a0f5920e4dcbf6f94f39) (k 7 15 0x15f612a436ae4a32d251ce5210f697a36518b918295194796fad6aec8c28c795a4304a34852eb99ba0f4109caf4d52946aae52f2d0226d25854b3c8b2bd294a91524ece4b0a96b92566e24696b5496c6e2683aac1bea53ca7240922608c15494153c55b7cc35c8ca2bebba8e8eb7c6f97251952c353d1223eb9304a92bd2abf)) (br 150 (k 4 7 0x11b2ae4edbe7fa4699c4c6aa370b) (br 148 (k 5 14 0x28daaa1a9a619165393b4adbf1353d4146d0b26e1866a9826fd2e2611e51a56071d) (br 142 (br 129 (k 6 9 0x1071ecaf2cccf2ecb5a665ac6f4d4dba493b42c304fa4a9730747e82b51aaa69826f8df24ea2ad60e5365723) (br 131 (k 6 11 0x44d6b6b37d4f0b3a5a56bf2165f91b42d2b599461571b4ed0b36ea7411495c5695e5216c56a156b5b591f4ecd952d692969dc6c5cc8527a089daac9328dbf23) (k 6 15 0x1324793330daa2d583370936f85a692b0aaf1b534c14e49cdad3337e6e0b3b59871b3545fb04df2569acce962d739272a8b7e4713))) (k 6 11 0x6fa729a9339d9569b94330d39534a697a49a76df91c4caba6aa39fe91c6c54d56999b637d414ccaf24ca096abd266d991899a27692266b070b52f483a56df30d3391863c1e830b)))))))
(br 92
(br 131
(br 138 (k 4 8 0xa8d742730585a0687d3c4be169da3681d04df) (br 126 (k 5 13 0x52539585571d24e97a56b596a4ad3b4fd2f49c49ef321559464ad664863705090aae0aafafd0f) (br 144 (k 7 14 0x5f92b1f682356a31d0d98eafa21e655ed145ed94b2ab42d5b650543475398d897c14b5859412d64699db42fd0f2d6da2d60ba92469797e87a679d28ab4aca6f4a53068236d0b46d234cedb911799c89e6f8abd054f498abd054d5950a53db22daab2cd2357e1491a1e214c13553f08f5893a215b29fd3565a08a6d04b525f4f4fe0b49) (br 156 (k 5 10 0x3786154556b6d04a09326fa93232fc4ecd95263653c8ed061695a5e514d9938bca664705) (br 142 (k 7 15 0x29a93a8b234fc9dc3c9193b4fd6a5fa1f6d1aa21424ea230a64d52374d328d52676a3e8bd36485a373b40c81c8d1fb686cef54d11b91db72240d4743d6d46caba974f4fd2b49f0b4124e95a7697941414bf318bf28b232466da3681ced2fb595d23685a066dcad4549d2f479039f81ce65832f52b4fe274914b2d73b82abe5f851b6d138794b40c559b6b5cee828f8bf1b65f9565ad055f93a5f61) (k 5 9 0x2fe771b1415584ed05b70f4fd2f0b6d05b68dc7cb086d9565d1f55da0c9ca4adb23))))))
(br 137
(br 138 (k 7 14 0x3044e4fb7d17d2f58d3ee943eda437d7e559346fa3660994a12ce45a96508a35597e87d84a5a1e3b97e4e54740d5db0e74a8a3a90943948aeb551b304dfb0e445f90b96a1e29687a467920769bce14ae845a5cb0a84bf6f98355) (br 142 (k 7 15 0x12b04ad2a4246e5a14e5d2892b2fd6a509f42472d5f8894fd472cd23559424d06a950653f4df25ed225eb61272d2d69a1754724cab5990f2fd836121e3057e5a414f6b24e5a5ad355b1d4b3306c39d09a46cface94d25aa3a6e972ccc1b0e444ae969b8fd37e5a4b61e21e91b0ca737c7e9be1124b9676b8dcb6938514d224b34fe6e87850d255130a5fce64779) (k 6 12 0x4ec42c894fd53b0a72ac9535669226689595555269a1be61d85599dcb450cd53f51b96aea4ce9ab28df4ccc351d0b1bf23aa8a6a532d16a6fd570a0c14e6fac693b553f6f321)))
(br 143
(br 126 (k 4 7 0x4bd0f4ec9f4cc59c6c8d902c3) (k 6 15 0x2cd6a4bbfc294174a5968a5224fa4ea66364bd4d5549fa5b49037a25872156949505216a8a6c842949b4160c15394a482833c0daa48e5e6f85ad5760b0e1f1d121585aaaa8c36f94d4758315))
(br 161
(k 7 14 0x12748c1b6a2a68bfa0c5493a673907fd85398acb45fca42fd6d2b52d82a3687c84fd0b385a4e8d8979fea796c2de1c4552f5da366d9be0a0a537c1682a584cc15414a5219186da37214b5293f56a3fd1b5f905454a346e1f2b)
(br 164
(k 7 14 0x6aac22ce9e44c2cff112a9a766d856a64b530e46105669fc145363685a666091b59a7efd40c11259aad2f4e6160b55ae172d52dfa5097e4a48da5f2187a06246a0b7cc12844b4b324d5637a965abf4bf40e3a12624c7322cd92bc5d8e6a3558a24851b5fa242aca14c96b2313255ace0b2b)
(br 167
(br 155 (br 129 (k 2 2 0x4552d) (br 170 (k 4 6 0x25685c55333f46d9865da6721) (br 176 (k 5 9 0x51482c748ec3c82cb5293fca3a3637a96619fe85c54fd) (br 194 (k 4 7 0x475293fd213f48d9ff15216829394862b6d) (k 6 15 0xa0c550f544ff415594a5213f4858a6d660a8adb49cab2949fa9088ed05154e6dbc123a96a529093b42cc3216959bcff8a90b7eea487a168ea2a5f6539d23a8aa42b4aa2aca5391))))) (k 5 10 0x166b1a070520a85a528e8b38aaac2aca149a666f52c8a9fa7fa36bf242a0a5a949fa8aa670f))
(br 170
(k 5 9 0x2d491c1448e0aff2430f40c43e572d10f95ca4519035845fcadbe4ad83150969672b85a1efd)
(br 176 (k 7 13 0x599830b28a97a1e304b32863a96c15294fc2852d8d95e1aac32ce164b6071521687a36fd12d8597ea5897c2e0a28a9f983055061e94855a5a89304b329a9698259c141bd826f9430b40e3a25f5d1b655a9cdf8acac46e8210ab48ee50c150f40e3a476724765a30cdf2fc539bf2b8a8ab46d0b3fcc34e5fb5b) (br 173 (k 7 13 0x99236b6b54c13f48a9fadf15951642454fda8a2437e4699a3646cdf61afc909faad21e4e60a969fa8e85590edf8a9392672123b41e68fd4b499c855923b41e0923504479fe9fa5f0525a8a9fb0f11537d567faff6a4852d10b6faba539b71510b6aa3697c74fdd492d2f299c848ed0559c8887a0b214b4fd14e6dabb154770b2b) (br 149 (br 194 (k 5 12 0x21f2140d0527290c551d1faa0a9aacaa2a2a1e948fd90a3a15c9d4762b79) (br 200 (k 5 10 0x6da171548446d1d94a4282bf42fd5d8aa5a7ea8a37d794ce424b521a094d506b36d) (br 212 (k 5 9 0x1395654112a32ca51d484fd2ca7ea0bb520aaca5a5a62a4be427e9153f6736d) (k 7 15 0x484fd2428a91546cff21d0b36d032ce6e9520aa6a3a8a994aea0a8e9fa7d20aad0df3055d8a9fa96a8a37d794ce421bf15ac91d4b4a6c8682246a597f153f6736d21e4e5154760aa088aa1e7ea5f5125a82d65414e6dbb5)))) (br 194 (k 6 15 0x25aaec548597e7ec7505505592372121605fc749d2f682b2d5d4b5455d8a927505598293936d1b909292d51b485fb79) (k 6 12 0x2d47e9ab9d094a95645762a43e3a829fa7d29a5e8df8ea527e9948e94590a0a8910f909394855d8a959475136d0ab8aa0a2ae364550f6188aa0b2352d1b5dafc90a5a949faad))))))))))))
(br 86
(br 130
(br 131 (k 4 6 0x236df33c6fb04a4ad499) (br 143 (k 7 15 0x544a29026aa6ed4a6a5a642c29698892d44535b0a2426a8988ac25868a22643792c2486f2590a75da9e1aa6916458d3b40e9a1de466f1aa8d6193b3fd1b4acbb5fd242466f2d41aa39d2561bc9be5f22290ac33729d76274d509bcd52db0a22650d5a4af288a358699) (k 7 15 0x242b2a8a2764cc85035150b43ea379061a142926c4926642a5a9a9ad6430d9e25b1b42d394452fa6824ad4515215da644e6f2a8b0e464b5659fd24225792663685a22224492664e97a736115991a5e246899092348672242939279cb0cd3550b32ed1653824a5b49585215a4695a8167494fd5b2d4522d4be53aed332b)))
(br 144
(br 170 (k 6 9 0x2671341c37e268391347d4f88afc6f9073fe6723186a7c3c6fa5ca890f267134ad1f948ab2f2c3a6669a4ab227d0b2adb2b5) (br 188 (k 4 8 0x16d889ff374ad0720e9ac3c41c654de8b23) (br 194 (k 5 9 0xdf25a87956c353ca4933691940ba6a98565275329486149db2b5) (br 200 (k 5 9 0x1893648892d48e27492464ba174343d4f21e91cac9196a87a9f07) (br 135 (k 4 7 0x5a69229b1355b0ca4ad4971874f) (k 6 15 0x4cd0705250b3337ca4ad46fa5e2625e3f2d0539be591a49996afab4897cb5454d5123896519e609bd454b69214588d256a53d2f3711346c558ca5ac1d376f93261a6723))))))
(br 148
(k 7 13 0x10f13385cdd4346d1f21e5fa462065d9526cad45aa5d0f2fc4b5235456a54d0336d86a7d54595fa47e9a9aaaa55535a8d266e1869995d5596a4bcb453abe99cdc5aa465f95613b5fa475d30c61982a7208a8ad4a71354496a38d76be2bd54aaa6e91d262711)
(br 150 (k 8 15 0x17e5d96a104c3644b59be99987499a8bd2ecc39dc4c56cab4ccb333cb530e270b1866da8e97a76a1c9c18713a4a9ea19374ed0bb0c6c5fa1e8dcac3645dd25397f98697c7c4cb1254969244a91bca125c61a673744859624a9a891342db230cb5364449b222cbb29cb530f1629c2a566be2bc4eaa112a89b361a78ff15d5f1b33704ded2bf2650f2858944aca6cd86861b33b545534cd35644a9a26539862150399cdc9bd54129b29cab34f0e259a169bd0edb11) (br 136 (br 131 (k 3 4 0x2aab523e99afd0f) (br 137 (k 6 12 0x1335744fecacaaa25270a9ca9a30d6b6466b371359bdb42fd86ae96b552ba2a4d95a932a68c3576db23) (br 155 (br 170 (k 5 8 0xc3152bcab2b536461cbc9dc7c5f9562a5593656b23) (br 176 (k 5 9 0x1495644cd2f54ad2a4d445d986b284aacde45a5568797e50a24d9) (k 7 15 0x51539028533d0b3d695353fa4d943f535a4d44a48378b28fd2559a2842d269a9aa24d9097d26ca52559449b3911325954561b725374ac895136565b48ca265425154d5ae144cd1fa6ab22d29cd356da4aa223f49545fa5b54f49e6b79))) (k 4 6 0x4cd3f6191b6dc3c409ab23)))) (k 6 11 0x95a5e4ae4e4ce3643e3e1bf696866f4924e8dd6449cc347e92acde495a4e47cdb4dd2b879378dd849ba5e95a0e8f8555615a66b1347d7f39))))))
(br 80
(br 170
(k 7 15 0x2671347c6dc3c8f97f3951487d049ba168189bb7cb59193b24653ce45a94eb0cdc5ecd62617ea796abb26cb30bb6fc8cdb8fc445995f54d0b4ee2693a1e2ed2f8f889595395641be895456520c57b493f59551c488959573aca731388cb451a268f88fa9d5d22e222fe0e25a5a57b395e5592d2aca2489afdbf1522a8889bce55150cd54444eb7e461572b49cdb48cb32c4bf37e0e2349d3f63f05)
(br 182
(k 8 15 0x46d1f5146faa26d3f5354e44d4a9265399bc7425aa2aa399267695666f111be53a1715096da559889fa9c9398ea2a40cdb8fd3c3549585a3e8191b47cd537e0a4150f1669199f378892d2cc99c7d774fdfb4921e8f899af337889fa8ad0c9791d0958ed254550485ce5fa26467a7e91d24a4c75355e4a4af3412366ad660a20b4f574a737e2b2b15396a16a39614e44989737bf49a96933cdf1b8e89da86acacaa8cb5492d267cdd23888a737e2b13)
(br 188
(k 8 15 0x11347c3f459c4e6e838bfc1d3747e8244d3387c741122ca7e6cbf5039b8b4c74a5a08fd5761ececd4a0a6a46cdf3f54393a1e1664c913378e97f838fd8fc149aab2449525063ac68da4e97aaec541fb3543d05454bd575124de3a3cab31106760e8562483a6491a829bb542cd3f9ba1ea0bf444e6e26647398e899355390bf2ccb523abb3e8a3c1d5b26bf66a2732b4ed0f505352bb232571d0df9199f3747e0a4145e9398ecdc5764687a0b0715d5d6469bc4e2349)
(br 194
(k 8 15 0x13b24cdb40c4551d506d24b55d5051d4c91f46d039c9b2accdc9d9b61631d455411fb391039693aae9faa0e64d95666f4f03ea824c94f3743d038e91f37e5a5958d0999ba471d576224b4b34fd1f7ed245955d889119691b47dfa8ad0ca3a769c88da4739564b093adeb5ac6d060a246c09526cd2426f4952cbf7ea07695063a5a5395662b2b2821f56b18f4f13a6ca2c998e8df1d551596222fcb57e9395662b07)
(br 200 (k 8 13 0x36571594ae965275522ccd5411b2ac933052541f552acc545a4996666ac6aca8aab250d354fcacb921f732b4cdcb4a9ec4e858d153654565b112a24a899994267372671347d127d21e9b8fa9913295b4c7489a3e87a364b90f3e93748c43d16a094e4d14e5ae741bcdb7e9238da5e7d17e8fa6eb4a563a46d2f0b526541da84dce842d1254aecb52fcfafd9686859eadc6d0f25ea8c752309a4693a4aa3a7ec7c2d65697a469ac1e0a1f46917aa96344d33a2a4fa8909a2a73a1904dc6e644dcfa4df3a5758d269262349) (br 206 (k 7 13 0x237054551d22a87a54969fa28b696655959622163694e63a53ca74e4df8acdc539354e5054566f43222476d2445336793391843d1d678bb4496691c148ea1e43d33ad966fd95d24969499a8a71aa9cd863a03c9d559968b3294cf9bacb6188a2b1305e8fb23a4a1e0b54eafb49828416924caa3354e5fa27693d25874d467a653921f4f8ea2b07) (br 164 (br 74 (k 5 7 0x8dd751f0c75986f5f96b1d17e5792e5996afd23a46951ae9fb11) (k 7 15 0x13536ede545aa49c75392825aa3aaccb44ddfa8ec448e9fb050fd57622a089ba825abf66a9688fa572d275655760a25a87a0a8b23e9bd0489a6e95a9e3a4d26a97a4687a3e17e6391b49d135dcd55d4e5fa1664bab7356948fa6f059697a41482d958d2264dd0fbab1afd576221bcdb4445393744d1f5d9525999e444fd5f96a6a97a4117e48e6e53a568fc163a7d)) (br 74 (k 5 9 0x1325f8b2548bf9cc743f51d9c933054445f8c72fd759c95315) (br 50 (k 7 12 0x40cdb1b271206a713f7e8892655988889265398e9038acdc36eb63f51d4566f4f22a26aa8c45159bd0c4e8894fdfa8a8d54bca92663b2b0d938c1c549b24d672355074e63a18f2d3f51d2d53788a2b13) (br 62 (k 7 15 0x4e406ad76d33743d1217a4eda5653c93243c991e541c4a731d25e282bf2d4bb7ecb44e53550e3687a3a8f8b583c142577d27485a5ea0cb51d9c92dac9354b559448bd54c54879374550fb4aba47513165d6a26a99692dcc82244996aca2275b1347d05c484dd128acb4f24dd6553d15ac84766eaca0a8faed3311) (k 5 12 0x5d98e2a9aa1696a5ecb4539beaea825abf436c542d4da83c149c9131d)))))))))))
(br 164
(br 62
(k 8 15 0xe2b09524c85396a5917ea9265826ac742fc512363b390996093a6c8c13f56b2114e11b3717f1341d524c8ab23d6a2aca7305ab111113656a4c8c333d1f2fc9f29dab0517e5586aa1e0f5562f57f1d0bd9b9372650755a464dd1f87c4521b4888a6b23242ab2feaa43c43e229a9918eaf4a20ba23ea9888bf43d824cc74549ab551b26abf48f95687a6e8e9fb294692f17e5dbf44be3ab0af4999688eb54b32fe0a89)
(br 56
(k 7 13 0x21e5f92324cbf4689d1e8d5274d928c7443d7a488972fd0f58cb4968a2aaca44b8c15fc842fca743d7b111865fc148f82c912c12649d17eb53563a3f5559c89723a7f9fabf14da3a46b590861ac4992367e93a6391eb5186d582894ad62295)
(br 44
(k 7 12 0xd92a4551749494ebd0fd5e9aa489624ca432d0df41e9ac49327e8bd3f65220ea9544d5266228d08a1151a6a9625115148562489b3051aa17ea912e5fb048f903b79525fad4d58e891a6e28c76720d58390f3fe3e89d3545051bea825ac74fd9084c922a88c26cad46f91e4cac455a3e53962d5828a72a499051beb062295)
(br 38
(k 8 15 0x11f1fa16b4d16a9d3f4aab54d26cc85392ba47d075488397ea9609ab11045b3cc35493a11669504a96a8a92fd831d16a9c8619a5aa272b1574613f5b30514d888c3918c12bb11878df53cc343c6ac457e9a86faacbf4d5fa2fd0f3f64226a94a427ecdd4b1be99c8c22c3ca221f4d083aacbf5ec445e9ab295749d4d49aa42fdaa84ddbe8798653c744a91f549793f5ab114691b4bcdf31297a349117e5dbf4d93565a0bb6f98653ac49d3660a89)
(br 32
(br 74 (k 6 13 0xc130cbf46d1f162459866397e48cbf60851505aa1a433a64c15ac744dcbf8ece46093a37c995a9b3210c3589321a4995a8896ac142fd0f29c9960827984290c23fd5c3929d6b11) (br 170 (k 5 8 0x53cd430d7a60c85290ab2fd7a2a84f87a28af50a6ac4505) (k 6 15 0x47511223692ba8ea347ea432d414309322fc4bcfd5e9b2589332d8ea5244ca73549988a422a4b1274a22c60b8512e5584b956bd2a65a114ab28a0a35)))
(br 26
(br 68 (br 130 (k 3 4 0xda1eac507) (k 6 15 0x474549626797a61aaa28c3d2d1864755d44d353f521b487a252bd5749d3f6aa0d59bc752955696878d52a65a83a5c4dcdf85a262745e9673337dfa838bd2549935622ab)) (k 5 8 0x11f13234834dbd6b1d23b392468791d274fd5ac845560e8985aaaa9b9bc4431cc3588c730dab05))
(br 20 (br 74 (k 7 14 0xd546d1f0df3486f8c25d1bf4d588934c8cf30d5243c972d4bf608ab25c61cdcbf505ab1d1378ece430d56264c1878fd5f8bf48d6b210cf5f986132948de4bc8d0f0debf6084d97f3744c54c1d6a30cc7305232fdab1106f98669225aa308af2cd32444993656a3556305) (br 170 (k 4 7 0x17a48dab114b46aca443d7a2ac8505) (k 7 15 0x2744ad2340e3aa2aea4eaba7e89d90da4a6a3aaea528d2427ecb4275aa5797e2352158c148788a4e84e8eb698ea8a9a8bf485fa1b46917a368f62226a9d114a23f4d517a6d9683049d5344a4c849145631d5152d4685351a6aac4d92460b6d))) (br 74 (br 130 (k 5 9 0x6f986690c334ac42c5aa890c358966990911856f24d8e6197ed91fa50c672fc612ea224c9b2b5) (br 136 (k 5 8 0x558ea67afc46b0c9ba2631c8f83ad4919078797e5a8b54cb042a51a1e8a2d5) (k 7 15 0x42cc349d1b47c33e1e4b8d55588b5f8ab2fc19184d54a722186ab43d23182bf644a2166559868fa565faa45f98e690b13555699a085faa46924655a646091294889a6932b14685f9a42c4392eaa4339be4798433a64c15ac744dcbf8ece4264df30e462c4af2ccd930d562c4c33061e2c4c13657e0a337cba2fd477e9a4c11fa993656b21))) (br 170 (k 6 13 0x5ec4d2743d1f1fa6c9824ec853513b2905f924391be4594e511143d5e8a714ebd468bd4888d6a9232fc4ba1ec329d831113b05) (k 8 15 0xbf2ac3693a8329c609326aa9a2f44cac63aaea528d2432d09baecab29d6933daa5797e0f48d58c142642143c6131260932368ea3087444d03ca8c24e9463a26ebf2ac469332343e22909031524cc6d2f14e4cbf437d6321968d524437cd5368ea46ac60b8521e43d232fc518eabaa29699a9691b6225a428c75217e837e2681ac425085312455eab248952fd1bece9fa4c9b3219685f88a289113049912899145631d23e4c9ab454b51a29c17e46cdd076f9864194eb13660b6d))))))))))
(k 7 13 0x23ed91824289d2a6c22a46941e83152a26cd1491861d3438db4609f49d31e2b3912b60a724ea5f29272a2a2a4dd4f50e5283a3e4a4ba48c91c7c94d0c5ac4d07a683ec8ca98fb2fb69291235f8e33949d07aec442265689a3e2d58d1b252b04d53e89496b4d2e8c33553b212722771f88a825a4c117f3922642fd)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, true), (114, false), (99, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, true), (107, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4.main
