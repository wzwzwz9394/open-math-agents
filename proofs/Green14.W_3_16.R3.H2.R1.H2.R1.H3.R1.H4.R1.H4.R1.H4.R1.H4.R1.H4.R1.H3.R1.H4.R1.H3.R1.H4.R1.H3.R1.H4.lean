import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4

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
    ClosedState 113 238 (0x210000000000000000000000000000, 0x41205a4104000000000000000000000000) ∧
    ClosedState 113 238 (0x10000000000000000000000000000, 0x49607e4924000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 86
(br 146
(br 143 (k 7 11 0x1be5fced4151cd34bc1aab9aaaffa397360cd3a09631cd3334c75282d997c84b596b52e8212a5fa7ca50d56692aab9d8c9305264ec99445b2b314e498498c6599a741a389f32c7b2acbf1b244b36773f1826a8a592ecd10ec1599266f94e29cc13352f52da717) (br 108 (br 139 (k 6 11 0x146c909f4bd92af29c4bd92b708728cfe4aacca124289a5e2de96bb92ad512f52d6e6485759b4c39a2621c9712b3fa8e9f23d665194ecd) (br 151 (br 149 (k 2 3 0x147294d3) (k 6 15 0x1634cc08a44d334f72a5aa9b495b949a39925355d98889a8f3fa0a22a908b5b95e5f8e62fe665185b9725fa2c9b255a721)) (k 7 12 0x15e59a7c57a56598a32fd3d4fd044f92a7b1925a97e88a1c136b39f898a8b5359c8b131a9cfc9fa7c4fc6122cfe1ea8ab3a0adc3f96628ccd2fd3e514a2d050e51459921a2d056e2a49fa56a4d047a0b2c5aab412cec5aaa4f942b7ad89fa1c59554854ad1c5b845adca9b24a526493598cd10abf9fa573b))) (k 7 15 0x9fde47fcac7f9ac7fa3cc492145e72848204b24c97321242a9a7e7fa0aa90b32b0972ca9717bc8a92644f9164a92154511549515de9259426aa1be5a9563fa7c45c84811fea945cfa2a48be354b98d1c61911b58bc8fb110fe9f89f2433f88a4ea65bd3f29c9592b42a96bbc168e4c48293e6fa4c354d3499fe9a354255a660a4dfe12a9f63cdf3fd3f9dccd2f)))
(br 130
(br 133 (k 6 12 0x52566136bbcf5531b292b9cc52f2aa25ec32a2c935692b68d34ec64d2466a84af1866fa66a2a149b988ac8bac330683171654ee7eabc9c6a90e30d0a1ec4894ec32e4d33552630c9b292c93555f21) (br 88 (k 6 14 0x12a8da4e95b4cb3304c30a4c868e3692a4ad1349d66cb4ec5c9122e5499092a254da2fcc1125394fa1417e61ce69244932a1292b69975116695a5e4ae4f3d) (k 7 15 0x31a52cd598a87214fd17445394dcbca828bcac32d11117bcd24b24c972485115484ed968b98659a7c69bfc60b7c2273128555b29553acfd265255732d11102355fe6f84fa167e9344ccc11744d1ba4a4d3f99d444c97208526e631749d1b12668c9b6590b2117d674cd536931199a74a491b4c5662753b9592f8884ecae4e1a661cad3149d4f3d)))
(br 126
(br 158 (k 6 12 0x2d54116585abea3a5f3f11b564ff50692b323698a5f5d13351d3b5063697d4c97a7627555a0cac8fa7303282a9a8e17365858aac28752a4c95a539aa92b21) (br 152 (k 5 8 0x23741243474ed514bc9da5f1f27ea49525e57a556430b) (br 160 (k 6 12 0x12b49c5994e594892669d42cb15c6aa2244493a58a1755bcaea126c9528b29125393a852c464962a55d6db21) (k 7 15 0x1595944e9628fa5e47caf24cbd85d549d9be18579858ea47d2642d17538595e4a1588cb2ab632a697a56d31634beab7999881c7d3344e8f392ca4aaeac2842d959563490a576d093b2994952d5859cabab908fa6f174ed0344d2bb6aab510df24e3e324d330e1653861134752244be3e696164e87c4993a61a5e85a1c2c70b51c6fc7c9db292a134932770a6d90d242b3176995e47e5e95a4f45))))
(br 102
(br 136 (k 6 9 0x2bb1961445ca78fd24526328fa5e0e2d914f49326423665625e95b651981cf48c9194f5b28593b4d) (br 140 (k 6 10 0x5c459ab68fe6459a54a6a5f5d13d9daa6a6a5f490d9859495355d97c849ec0c29e8a8584aacca78f9b2366bb17) (k 6 15 0x117206a48b36cc8417e59b66425396285d3429db2366b2b692fa4826659addb24dc5d0f49d1f5342cdb30b98d144ee1612ad93250b30e433d0acd5549196aaa92d3a285ba8f4598885c867b39)))
(br 90 (k 5 8 0x14b2ad134bd3d16689a5e81a2f1927aa89524f5558cc4489a5f09) (br 106 (br 132 (k 5 7 0x1971f4bc89a2227ecb8fd549d9fe97c648794e8cd355d) (br 136 (k 6 13 0x5ea9d4f45cc308b4cc99a9d962faa5ccca75b98d5e9334652161cf447e7b6d1219ed940b32de7b21545b285a7642cd997a2e99d7485a3e4854e8b98745) (br 140 (k 5 8 0x266538a73662eb714e8f9329da5e81b2c8594e34e66c3) (br 158 (k 6 11 0x46d0b49d1f14147d522a419dc8b228e8f93aa9bc8a38a77fb2caf34cb32ddb251c9d2c6d218659aa45e9261721) (br 152 (k 5 9 0x4cc99af2b2d355114ba2c2d472164ed0ba5d544bd9625f455957b1f) (k 6 15 0x3ab652f42c58a3e8589237c499a67d2949d16eff0cb45a663ecbd0b6cad232c91274b30756cadd5228e3d926978657fb2d3242d8755141525b258854af616556674d)))))) (k 7 13 0x594baabb5511653a55452aa2aad9326ca34cc31a9aa92ac98586c99295515551a65549564c2cc3a3a9a42cb73245b99275556832111f52caaae8a74cd1fa28d92e4c94ac44539622aaba44eea09a31a069fc7e8b09)))))))
(br 92
(br 126
(br 100
(k 6 12 0x2429ea5e4bd3d2e97f1f0934696a4297b1514990a2a9ec2d431358fa1631cd328d4a3691a42a06890859be7d23d1f44ca34fa865ea069d)
(br 79
(k 7 13 0x2665388ba563e85acc5aabcab09329c4aac63e24c6344e1620d2b44e2ac737c1c63e8aaf4bf28e9587d254bd498bd3087d255120ff3b8f8829f46f95e99a55622667d22cdf4eb2c1f60aaca4251897a067928d3a2a4c15397ec3)
(br 149
(br 44 (k 4 5 0x1271547c30e2e7fa9c90a6a9eaf2b1) (br 65 (k 3 4 0x1174ec9db0c609872f) (br 30 (k 4 5 0x3fd3b183171632f126c3) (br 23 (k 4 8 0xff54d3b183174bc7b13ac30f661a5e4b) (br 16 (k 5 8 0x4d5454f49aa429eac51511f6395e931866995e9d0c18b986a7) (br 9 (k 4 7 0x27ab147c49c5449a249d0c18ba9aa3986a7) (k 7 15 0x8ba6b151ff3322e97c7c8a94e58a664be3e4b1fea89434ec57d873d187514bd859a897cd6929292f90ea47f915496768b98697935588aecd44ce6b4949521d4f148f9175393d48563712664be3e9ece4234b17faa69d88fb1cdf3062e274b19789d24d8605)))))))
(br 156 (k 7 15 0x92b4cc30b25e9be5f9971f0b3126ac9fec72c97a6f97e61c2c5994a42cff20ca5639be5e97e4f55161a9c30e2e85a4e898591f6f2485275470a61545296da9eac42bca52ccab2f4df32cbf8fa2616ac72f4df2fcc3858b331ca32f4bf30d4e42d2f44d624b09da5ec72f4df32cbf8f98645d2744c3ede58526690db53d58899c5d472fcc33fd4e67) (br 184 (k 4 6 0x42ca711f9aa7a90a4b47) (br 163 (br 44 (k 5 7 0x15e934f51f1be61c2c61a065497aa722e8197ab1) (br 37 (k 5 8 0xb11965f9be61c84255858aaf447da65b9be61c5d03) (k 7 15 0x2a28acc57926a81cf52507f96ecb30e42455355e8c354a2e8188bb4cbd2fcb737ccb30c278d2428aaa223f61615499aa4ba91a665982618d337cc38b9314557a81865987212a4b6af44d5a6619bf1740d06211a69f996609864851b47d7a34cdf30e2e81861997212babd1866fc5d03418bc32e424557a54a063d))) (k 3 5 0x1972131c92c5d03)))))))
(br 94
(br 138 (br 176 (k 7 12 0x26697d4d5d45c98a3697aba1864f884aeaafa99a8d330e2e1e8b3a2eae99cb3470458beb3cd461c5e8e8312f4fb1ec2af68face27e2e4bc98a831741d8c5f96230d4745d2f3c91730d2f2fc6e4bc9a30c3ca7f864bcc652a272b) (k 7 15 0x22e90abaa2e74a0b3a88934a0a564ad5da69f429a88a3f21575354f860575d49c569715592b3115368e2666fc45411c54d6489da8e979871115b88a7697d36573d1416755925e9ac467b852ba1424f0faa32fc793887d5d712ce8e2aea2c8eb4706a4ab249aa270f0f289cad0b31)) (k 6 12 0x2733114723f41b4b421753998897cc6ca75615452c25752f9ca54274d94ab0a6191f4cd2fa2c444be3e5393a1658f94f3943c5a54da39933d90897c7d654f6624e53d43d6335))
(br 130
(br 78 (k 6 12 0x22e9a88b29cb315ecb30e42830cba39d46582c5168f61cac8893f498b64d5210fa4cacd3165893cf49ea4f11485b22233d4cd0b60a7c2ddb227d8660c3c4c48f1f53ea192ac9) (br 46 (k 5 6 0x27ec725cb70b78b90f1d55259b6432566639530b) (br 158 (k 6 14 0x6397e61a6a4f9d4a90b59c8d98898292a545767288a4a2fcc72acc95a9f413e57a62cb2cc8f29cc334cc195854b0cd33067e44c7fa9c95c550b2c58e8d) (br 70 (k 7 14 0x199242652a5a96d49518e5986ca2b793e92b5d6446c96285a228a95d909214575b852ba589216ca179d216588c78a830ca72bd3f2b6c95290d344fa828da869fa769b9415bc539635b27e7fcce56a393f51e1f6d2ca3a912224753068e34d475393951e1629d6b3ff5a42f3aa6cc42bab2a6229f3b333a91325) (br 62 (k 7 15 0x852d6f23a913332c492ac252521b6b6490adb0b0952d66213f6d5d50f9aa83152929aa2a3664a284cb456624ccb142ca0b6515b6ef4859635b6664d5418ae74b6a17ad2ead2a2a648c72a50a11e4b94e5fb656b4d093254d3166a56c84ad85855e62b5d) (k 4 8 0x9395a146531cc92d4b3))))))
(br 146 (k 7 15 0x34cc7364959966491363a3498b02c4a3288ac2a89f4b0a32a8a433d030aa2498eb1f29c8ba76486dad92a31513b8a89f24c7b4bcd36c94f5d3e8d91769a08f4fa5e6996ed90c31f1d4da4548929d1aa508ab1d13304c328d2627e9f24c95b0caf13e61acc6195f176c94eb5) (br 82 (k 5 12 0x9d1f66aa29374ae42a8897c5c9f4ad3543cbf256c7b092b27cbf13e3ab1c4eabac9bca3315) (br 138 (br 78 (br 100 (k 4 6 0x2f298a3e9f14347ccb8890a95) (k 6 15 0x4fa8e87c841f53322d1f4c53e499325b8ea2de1f3513e979272b09f2ccf21969f51962c30952a4b30eb3541a56d3)) (k 6 13 0xb36ca8cc931d13132bf0f64f89f44a16309626c895a1f3526b51114753e88cadab091249a64215d511ae9172cccb31c6387564a6431c6b752db1146851d965f5b2639931113588dd67a95)) (k 3 6 0x9d13a3aa5f1f2fca7)))))))
(br 101
(br 140
(k 7 15 0x47c27c8343e8b2913f31e8b3b266a28ea8fc452f08d4f8da08d508a74a9629f9e8833a89f1d6aa87b545759a484b36c858b55554e4919ed3440c87c85aaae89fa06aaa42d59ea742c53d272b34c497a1f1f66894adcc32bcc12c50f1953b3513d18ea4906aaa1f296684f912cd21495485b32518e41a1e90a6b15)
(br 146
(br 102
(br 108 (k 5 9 0x12b4453e51afc444955fc84a725212b4aa7e2251d119d8de61accb7) (br 143 (k 4 9 0x469feb32649b166a131c4fd3e4c936c11fea7) (br 63 (k 5 8 0x4faccc72fcb743c0deb331d3e3d8995b86f28dfea7) (k 6 15 0xb32dcc31669f22c618c39a96e28b470de7f96e4fa9c435998e31c9a2548d2b84f96eb331cc254d3f2153531cd7290f29a840a6b9194a733d16e1bc7b2dc544c14fb0d4f33))))
(br 130 (k 5 7 0x30cc12dc548a99e982a714215e9f15257ced2f4a87d5350ad9) (br 126 (k 6 10 0x894a51f28c619f494a8454a769ca528d14e2dd52951524a4a954d2a4a51f46b0446885448ea2a4fac9) (br 96 (k 0 0 0x0) (br 66 (k 0 0 0x0) (k 6 15 0xa92ba63a7aa132452542489294a8b730caf2cc9ea84babe93db68a9269324a4d90d9509369a2ccc312ab7534da1fe25c814f9124cacd2f30cfad50b32bdaa126b34ad928d))))))
(br 152
(br 68 (k 6 12 0x2a4752147d234c7364a112fa2aa6a3a764f51f9ab3427d2a468852548d5493a5099afd09f4ec43bfd66879861429f51d0f5bb5490a6ab2a4e87aa2485358a9274d67b05) (br 80 (k 6 11 0x2f4949295d5ab3d57443dab4d23e87d1463a564ad532572faec548d93d2fe522353d2531546e76fd061accbf6c8a9a7cc35393a97b34455474ce5663a9305) (br 56 (k 7 15 0x591a44aa2624c9d9fe2a0fe49c568e9e89b9988b4ccb334cdf8f8850f28b22aa32a69c9fec753af430d335257ac48a6b553517a59a6b153f6524d4953ca749927a4a53d9a93a43e0ac13348aa0ac90b34a99a2ce2ad9) (br 44 (k 5 8 0x9dccd5112a649fa2559b290c17e99b1f0692a52a25532649ab151154a99ad9) (br 38 (k 4 9 0xbd324c12a441565355fe438f63256e3665e95) (k 8 15 0x1923b14c4993b999be4c86743d4e6c9ac9d99537e8e949fe97c7c51d3b998d96f91c2a49ca9e7a152bd3662a4e84ccd59a106a9335fa2a4cd24e0a132b331cbd6a9f45ea726c9825491541592335322ccc72fcbd13a7e97aa9304c93e8442f47b30c972dcaf4e8991f526334b76c8744557a829fa669b2548a94e99260845a666fa744faa63d96e7fa9c6aa0a932c228ab23c95264933153652a29061aa4c93562a1f4af4e8bd2069f30690a0ac321e82adc4fbfd4e455b235034a9c515248124c795e9b24e8bd0f55260992304512044f57a8289d4cd9a794e4538b32bd3a49a7269106a922ac93652a41))))))
(br 80
(br 132 (k 5 8 0x9d21427c914a853dd5653a84fa731fa2a562535d13e94d4c4be7a94cae2abd) (br 138 (k 6 11 0x13351c3a8b32faaaba26cbad7652bd25e25288d746ce1d33aa929c292f4eef32b034952bd414853f6aa95b1c3c8a9a22bd31ca8af32b548c7224ffb492b574c7ac9b33d) (k 7 15 0x47d334bc47e7acd06faba40d27aa911a2acabd14e6c818a9c795ea567b29040c6b2927f3659b559491a2c48142a8b4d10a88859652bd9ea744f65699a8a93a3e2f2ae897c4e66a7d54ae91aa6d142452b27c83458fa5392761cf652d52369d8a79bf1f49e52fd0b38da5e93853cf55b2c5472a6aaa8f3395893ac58f05)))
(br 158
(br 68
(k 6 12 0xb1192752347d0da548a9469295252a4e894a8289d1d534ed821f47564bf413e61a74a95996e0fb2945562d504eacc7d9587ec6d2f44e92325499ac1426b4f29d79574c39489abf642cd)
(br 56 (k 6 12 0x694e479538d51d5265a62abd364c90d9335666f94e9d30449a724ad393c94f654c11553054e3e9675d3f652166d52fccd455b2849054a51f4559295) (br 50 (k 7 15 0xdf4cc4f993c10649be9e3fd4e999bf1f121b1a569c9939d09f32722b0e2ca48df4cec3671298fd544ee665a4d932464acf49a79be6b13b999be4704fd9cb35ec2484a2294a72111aaaf48d274fd063c85625e902d515263c1515bc8d54d6c20eabd274cd35488c16927d) (br 38 (k 7 13 0x3f5393044255d414d9aae74999be8491c84d9c609aa1b294aba84d573a4ccdf4248e3f4d58f967911529c99284d845b92f1d5474e4c98fb162ccb7b39045e8c99a93a66a2a829aa45505356c21b230cce9bcac63a0c754e4c9208cd454d5416f27d) (br 32 (k 7 14 0x16309272949156c95284992b31094f99221247b3e2c1626c9be9e5ad8753a666f864af6131f22a828c130cce3fd2f30c4392e6fd1d06304bd1ab290e449424ea0954d59ab328cc7234bd212b120aa94f90530672274fd304bd1d5927d) (br 26 (k 7 14 0x1fe5b93ea74ccdf11d09213671be27d4e849098f9679117a669fa82acf4914e21375305626c93a2a4491e539325297e8a91e4fd274d98aa0a2f5aa0eabd2349d0eafd45436562538b1236e2ae97a40b54549aa64c16f23f4bd17ad54146cc546aa2a82de782255353649d12afd162d5416927d) (br 62 (br 164 (k 5 8 0x4257a954d49d0eac28aa4abf45e94d4a53558b542a4bf2c63697a2305) (k 7 15 0x84992549627517a9516335274274794a4c99a8c9aa8aa4abf4549b2889fa4ec549c93b050b1948923c9b2d526aaea2a829153f495548f2415b264a7284d844e575424b1304c92a4ea4693a1d5857e88d324a931e0a1e4a93649d8a828f215891a4e9865e9e48112158b65ab79)) (k 7 14 0x66ca4794e4d94ccdf424a794f61d4e999be849ac999be849354850335e7499ad6a79be84d9c2f6226686b29daa609fa575091094f929426aa649af3a445b15d4c1334fd3563e59e44193113f666ae9156f92b47d4e192608ba34af61361212589b2414d5334fd59894af4fd3563f49))))))))
(br 74 (br 176 (k 4 7 0x12746c5e99b114e46cc150917b15) (br 182 (k 5 11 0x3355d272fd414949fe47d3b88a2aa2a6a5e844ca59a829fb55) (br 194 (k 6 11 0x7eca4d91fb1f0a7425054e89d4a52f136baa2a2a2bb292a6958baca511aec557a47d51455fa4e52f3659b55) (br 200 (k 5 13 0x3355d33b053f46a9fa84c7c223054ea2a2b23cc552152529514d55e8a7a6729669157ed548d) (br 206 (k 6 12 0x2a28abf4cd2ba049aa4bb5d8a935414c14e929485114e5355e8ff669fba913a9aa0a7e99a891554e8da5e8d51b6caaea8a28a95a1f294e51166935485297e8b13f60b49) (br 170 (k 7 15 0x354588b32c5aa7d0a74cd4f94b5a84a22bea0a15ed5324b13066a9d0fa4ec5452449a922cd75ad949219aa224a511a285d511aeb8329564389e4c9175aca22949662abd0ff90a268faa2a2a2a9cbf41122dc9f53b56524a68a9c9b24edfacd) (k 5 8 0x1353355d0b34d4fa2e93b05166fd252909aa2d335485297ea131f))))))) (k 5 8 0x242fd514163454d4fd9494590b347e9aa6699244d6305)))))))
(br 95
(br 94
(br 80 (k 6 11 0x3fa8e4fa630b0c74ad0f3fc5451d11858baa23291e62a751be61a9c5265213f3d84ac48fa628aa52fd09127e161ec7128d4ecd) (br 74 (br 126 (k 3 6 0x7f29cb15b56114f49) (k 7 15 0x9cca52144422298a435d222b54ccdf6c8ea2bc6fa6675858b71d5474ac9f5393937d21585633d1534c45328d4e58cd48890238890d7533aa955564b20e22cd7652554f264a124ac911b2591e509b0853a666f99d30b64793266315)) (br 62 (br 82 (k 0 0 0x0) (k 7 15 0x6c94eb511f888445464fc2c3394661a9c4e459ba8aab13a875174df328a70b18d94e93a732913f6c8ea8f94f114256b3d03ca7e84cf54e58cd42eb71445811e541d4a12b4af2388d9204592a479989534c56731d2b4d6c22faa0b64a95a47fcc6ab15)) (k 4 9 0x5936485a2a9c8d2649156ca147922a81))))
(br 102 (k 8 14 0x4bd3b2ac3d8ba52895304d21863e9169f26ca32950a31c85295422e69987d59a7c4f932a524aa18fa24948a162e228f84fa8e854444cd3f1f9a841a7c7b07320d3eff132c395888a3f3f58cd39093358d1313f354843053e14244a7cf72b45854cceafa7c994f51f25299a3e44d3e41aad8ea714288a768f84f922a14ec9e9931147d8e112a14451f5991f446430b1161ec631ac8b12488a64b79989911ea127a89618829b585205711534cd3e85a542264aaaa8a27d0b4aa0b5d09523d3e4396e28f2544d4582d2566222c33fc4464a44a7c44a7a8135aca9fe3aa5423ca34face5624a9524a98a6642d9) (br 126 (k 6 13 0x14aa72c44a912304a553d244950b651392d4c15256d217614a84aac4c132425562b59e8c12d6623fd474be4b1f14a2946fac4ab4aabc30d6614ec3548a74f8ff294ab2269f4ad8ea1) (br 82 (k 6 15 0x8fa668913ea792890c95192862a28525829f40fa7f4aa322cc95465491f535415122555e5094e285492d519858db5d142484a918e4fa9e4b4d) (br 90 (k 7 15 0x46d2f4ad1149db23a94e85cf44f5456c962538c729ec2a114f310712543a9061f53ea92a69d9474facc37a2230c9fa3cadb263a3f251b2445472629eafa88962c337e5627d2b63c54134b75393d4656335) (k 7 13 0x1310fb252858d2c29ca92142d992a634d1314262a19263a431529eba2c521445615b5310996c98e8c94258c54fa1531b31d2f4c52b49d1118e4ed2f95a43159e8b132464c566a2ca9d89d9f46d4f92b4858d97b64549421b33d64c564a95))))))
(br 80
(br 89
(br 79 (k 7 15 0x7d11253b0cb703c954972d5aabd0fa5b94a4a8dad90956c8d9539125881ac8192b641bc7f6ca551342c1647d154693f832a0a451a522a70a592a2653a2453ac4ce0520bb648942cb144c1f48933a9c831f83e91a0ca349fc731e47d33a9c8942c528520b90653b644f652b124852a9a7fa0aa72250b2c5facd) (br 72 (k 6 15 0x2347d254b5126539124eb0cd907147d0b439fe318d22755609f3f6191a2e946cd08d92a7a4e9fad322abd) (br 149 (k 6 8 0x364b12f4af8b16f93d4155ec318c47d9a5e8339fd3f69986870c720cde2f4792a50e8f8fe93125294b5163056397a4a453c959aff) (br 65 (k 6 11 0x1bc8737c276b56a8389fea721d9a13aaf37d861fb0b69d2421da66f89d6c8d55e987170b1618cd25556525fe3f62e334b59cb1c5e99b03) (br 156 (br 108 (k 4 7 0x21ca52c4a719a8294ec32dcd3) (k 6 15 0x14714f3fc43669a66197a3360b0b1256397a29d9a4d19a7ea4b291fa92c7c6691b2dcc382ac452895162a794e6728d9a9287137cb7829fc254796392e5a8c3294ce5b97a93)) (k 6 10 0x26a9a3e93a10e8bca5314557ad513a5aa2a92962c311f5596285986495374391f4bb342fe8718cfe8f95ed3))))))
(br 94 (k 6 14 0x1111629ec54fd0ce848af9069f2acc30a641bfd0b9e8ff2ac8ac2dbe4a5fac72dc93a7e44c9552e6225531a2a7a23e94cf545256227e9298ab54a2a7a3d9467e92945e624f54558622cd) (br 129 (k 3 4 0x11161a2ecd) (br 91 (k 4 7 0xd5274d934c555aa61a0a7e9b317) (br 90 (k 5 11 0x13f4ac9d2bca9893a52fd45505859fe4549324afd8bb1cd90a54f8de7f906cd) (br 102 (k 6 11 0x1223794344d3320a9155885cfd1747c9ea171310a4cccd3e3fe565255d41b1c9f9855c5535749fa0b4928e88c5d3e20b591bc4f53e41a7295c458ec3) (k 7 15 0x7d3f60a22282b547d275153f67a51aa4810a94460aaca7c89a9624aff30d0b4a51709a46a548ba17136a8f21f495cf5138a891294a8a2a7d0fa6a9533d0b2549328d8292545c8b9571f13f93a2a8fa2f0b4a5fac71054f48d45494bf58eb1)))))))
(br 77
(br 83 (br 105 (k 4 9 0x8f8be932bcb13346f21cab) (br 94 (k 6 13 0x60d553e87ca53958469424d90b24a459205aa9c9526099a6c8b7364cb311b22acb71d52b27d2b3d19a4ba126086b52d1313c953358e7d) (br 108 (k 3 4 0x206b72a4af) (k 7 15 0x42a7c914a8955488292a934444abfd6a24d0b27c7552b1c20ab5264a563a06ab2742d4992a58e4eabcb116a558fa2adfa4eb0427daab70e2818af9069f1ec88a3eafaac88c2d8e609622151140d6ecd)))) (k 7 15 0x10b16a7e94a5ea4c8cac46996ed919a2ddb25e89545da69106fa5449cc5258b922165ff2b02c4dad51944abf482a168d2d5825b8fa6c91323e189b25ba548f9b32512a479f4b56686ca541bdb22559a7d5ea7c6c905988a54548d4490b224a5334d91099ec546c96a3e8bb054a852e2e7fc7cb712a5ac542bea68b96e933664ac9))
(br 74
(br 89
(br 100 (k 6 11 0x27c312f426a3e5ec550317a5aa2a82c2c11eb59e8fa4697a930379a4938aa0a0d32566a24828ba1f47a2694a3683391e9f21d9a5e8bd4962a071495053e96a5191e9f24e7ad9) (br 79 (k 8 15 0x444932948f96a4e94e828a74149d888b129cb58186d415252d48d2744e954538de5abf52627afd4150b57b051521216429e7a7916f09609be8aaf46085b222791824796f031823caf41f4ce5b9a54e1e46aa6a88c64889a53a0ce698583529c5399c29e4ab09466944b3410e714456111f484a38897d4eca394cf43e8f2d55e8b1c653111f4453b12f4733c95552224468ea9a773d022c947d1bc8cc5cf22631744902d52768ba3d9a4ca0ad9) (br 72 (k 5 13 0x3fd1721ca5539122053a85b34859628aaf445d9a85a2a5eb64df14a5b9628195ec7) (br 149 (k 7 13 0x1aa588361fcdf1988f2bc8d258df318b12f4d949c5c06c6f8fe3324c4b8bd7cbb982589be5e9b26a99b3b15eaf9bf530cd34d4e3fa2a5892634cb5afaa6870b11aa5494a5ac7d296397a2351f2c529608a720c892759aff) (br 65 (br 177 (k 5 8 0x1b28a93a295631722e9311ebf95e4bcec6399aff) (br 156 (k 4 11 0x4ec8d49a1658a0ac13f4d316a58b1ccd) (k 8 15 0xba6f946bd10ed317a579bec1334579b25ea8e24e2e17b1f45caf23d0e34cbd28ccd7f87fb1cbd21c8f335562bc43af4b533617551338ba76558bd2d4cd85935454d328cdf264b5304cda3ea45797a2c62e439fe558d32d4cd858439be51af4c110ed33368f9b0b128e2e4389928dfe31cbd21c8f335562d4cd858d5494b5334df1bec128c99a3e3424dfe858af45cff439577f1499ea4a22a58b1cd3364bd12644962c1336ab71))) (k 7 12 0x9e81d1b2588a234a128b6aaf45395e1747d2f50e85b045386cd7caf2f50e55b4c26e4bb6489438929945134cfe5386f42c8755b3447d0b5a962415825b97a69846956438a35b8ab45ca53387aa717a2d9fd9a14acd24cbd6c90b0c153cf5334a51f1845296e5ea4c6697ad92c49739))))))
(br 105 (k 4 8 0x3a9230b2ac6a96249aa685b04cd0d242926b7) (br 108 (k 3 5 0x23f116faf4cd) (br 102 (k 6 13 0xe6a1a673540ca1a663a8772152247e5616c854f8ab42e262ad2b81b1c4cd1f8b9fe859164e49f22688c3d56bd28cc10359122cd2490af503aa89151d0fa193927d0f9891eb7) (br 99 (k 7 15 0x1935f48b3f4a54d498a7b054944cc931cdfe3f4a50795e9fb55859154152524afd2362e0de45ccc9e9fa8f91a3ea4c7e9cd03bf85ed5549496e2444ff45ca522e94bf525b19d45e8d242834bf48d2fa3aaf47d4990b2ae261263490a89bf47d3993d3f6069f049aa6b1d7d3e1bf3d27ad5294b541494a86fd495fe1fb55495318bcac91) (k 6 10 0x4fd253d1132ad3b1124c34a122caf411fb5b0e85ca50949abc73126829fe4fa1624d391269f43d6e2173d3f55ec1))))))
(br 71
(k 8 14 0x8d3349d23e3f6066c8ab30481902c32230b3fe7a7d2c63a9173fe5627d0331ca9aa8619569f1ff2b98a1e8919a1829f618c363c9410e7d6aa7a4689fa6a8fa7d171868bc0c61b1d9a26a8a96a9f45d034ec642d59a4a527485aa8aa0a3049db36961e5392a5fa648a93349dd8c6a9b266a7c365868ba767fcad393266230c2c4cd61cf4ff1866c94629d1366a7c911056691a8ab24668b2898cd4f993314486915f6f226931fc3fe7aa71214d5fe52e2e9dc7c6496b150d58b8139f4a55146d4f96e61b664a090b567a2d4a5a28d992a2b6309d175aa9e8b15bd3d3659a8aa4b550452951f4d57166a2a2756a9127a85ce632b3)
(br 68
(br 89 (br 140 (k 5 11 0x525716aa8aae94a92a2b63089a75aaa2a7a92a2b5514a4ea2a91) (k 8 15 0x1823e9a664bf482a6a8aa749aa0acd1a94d53e52d0544e56a38aea6ac116940a6a9d2c52936495aa67ad50c97e8b12a5aa0c998cd5714850566d54a50948e2b0cd489c159a3354a0fa51b246d37cb731ca93041f53e53aa6cd275fa4ec9eaba82d1d710cd41d54335064b162559525914e6694a3f5524ecac3353a5894a9f6ad241828d1b4a97e9b22bd2928cd3364df2dcc7528368fa9323494a7a9f29c46a64a509a468baaaaa5aa091324a594d24529349496c1a491324a5a4ccd3d146268b73b14e488c9294b2b5a9a91ac13553f1f0914ae2ea9a8e9db659b25)) (k 6 10 0xd51aa4293a82b04b12bc2a4b13049d829176ab0c3e96230499294b17e90b2c5aac71173650343c9f5b8ab85b20e926ca7c51d174fc0d862450b27cc320d8ecd))
(br 140
(br 89 (k 7 15 0x61ad48d264b1274a5335150f24c93a928b166a2a52d541624c93b556aa4a66a2b8d11321cd928d6a5b89d6089d16a469f59a9f05ab36aa27e4f9fe3fb349992a2a4951552a440bad51b4c75a932468b12359a16285b34d94894b7113d4d59a4f64b39) (k 6 12 0xc70b730e064d62e244836386cd553118f1f1b22675547e6a9e9f43ea628f9953ecd117418cd1c49d18e7d5e46ccc4af9571f4fa1ed5179669b2304996a94a366ab2518f15))
(br 146
(br 83 (br 62 (br 97 (k 4 6 0x11a4cb344c902d92a4c1) (k 6 15 0x4241562c946b5264ff3f5668bb04a93642448d599824cb34182b33792655952d31264fa2e7f8ee52e3ec7)) (br 44 (k 5 12 0x4d5acf475214fd16a8d0b331cd322c67488429b291388f25252b1c58246932cd) (br 38 (k 5 15 0x6c9c59a3c9fa619aa5a9824c91ab30cd598c335a628fb1c8113d6a9224296aa9) (k 6 12 0x234cd1529ad8466d24668d530cc13646cb3566710851e47166d541ac796396a60a7a525214d59b1f11a6099b311faa68a52d51a10a63d25211b2639c59a3514a6696a40a7a4695241)))) (k 7 15 0x3393264ad48d30427cfa54932d51aa7107fccd8ea50671c59a6f9a66391a1c47d6095231c3891acd528972a5aa294b5354c149c7c69986649135ac541f45913443b3aa2b0c649956a4889f28d9a1f54ad9))
(br 62
(br 164 (k 6 12 0x1794299a4e982d516a4293a54bf4336533513a6699305121445aa7e96a9aa0a25284af49d484888ca90b342766afd13a2049d90a6a2be9b85b474ac58a7e52275fad50c98da1688c15673d) (br 170 (k 7 15 0x974ad3927cc913a6ca0c64cdc81c4c8186aa2abd324b53049d388d9274b11d8c726a12425151ff219b903366273d06cc4d216a9fa256aeca5176691f5446b59b299aa0a444ff414669fa5893a5a9837926a7fa0a6cda433abd2449d2c6cd90aae33607291115e982488ff4456a7ea0b39182a94267aa7) (br 176 (k 5 9 0x257154d50512b31e2a66a0a575696aa6b3d19a9aa0a25715355054d67aa7) (br 182 (k 6 13 0x5ea6a7ead515355050fd4d5095aa2a09f95ca48ab65696aa0ab30d9265aa3266a8aa0a47d1740c7fa2f2b2ae95a0c40e579b26b8d15660a07471aa8ad8c8aa0b0f4e54f31) (br 188 (k 6 10 0x455050a98a841b65aa2237f82cf46a9fa8294a8ac4c20b3d9d99b371fa43cab8aa0a2f484982b5274fd2571522230d470f47f3fdb2d54167aa7) (br 194 (k 7 13 0x949b2d545505186a3a16837043550541964334fd13f15416ff3120a454d9334e2454fd41663131039e931a899b37272354fd182a91e48aa436920ad94e509d48c1242d94e45a9fb29424b241488ca4591e4d919a909fa82ce5093889ea72bd22b5727a66a428aa2e9ac7c6193a7e99b0316a66b6662a7) (br 206 (k 6 10 0x365372724e43b2cf0455a171322a82891325399bea41aa9fd4969426c63fcc395a7220ad94e529424b2a71aa7ea2a82a6a89a6e3350522a8ba0a9acad634e482c3d4f31) (k 8 15 0x40d714e48286cb5515414e37f1aa31ce24d0d54150621c7126964669aa7e89593f7f8aa6a829153f5055355d4d48aa6b8d26cc4b895740cd92c8d940d3b334e24e6633722a828e240d059890522a63a0b31dac4c6cae288a722f48d2742f55d94a12b53f488cd47ec5494ad2d54175230482a9ad92eaaeca539424b22f49340c2f5aa489864e983291647922a82b6482ce5093889eb54cd16a6a90afd17a4e93254956619a663c544cad29b94b958cd87cd449c1662a7))))))))
(br 65 (k 5 10 0x93274d91fc6a9b2619a63f4b541479215821e53a4c99aa7) (k 7 15 0x264931fcd915e668cd3396e3653e9d0d933428e529c8d25154d28cc3335b285115429e49ca057a2f5494e4cd3656a2f4fd2d505334790596aa6a26a0a85609214f513414a362451ca4cd1a6793653a166d533532a7))))))))))))))
(br 101
(br 140
(br 138 (k 6 10 0x1429d214d513e5d8912ee4254d552ed666391a4d4c713abb1d5aaff44c29a9d90a5e9493b4bd294aaba1b4a70955c94e9d3566b0f) (br 102 (k 7 15 0x95b1c99a53270a79ac7c6382352223576b31dc5db1c8f92b49d1f59aa69f538a72c495a4f2914e5f90e5bb644854eb5c7d162449f2b44dc875992f4ad3ebb0bb9fa37299289ac7d32ff0a74a58e59a4f13133265375ba9e2664cadd3e63a3e1b22c67a8fa9c589b294a3e8b1358fa65fe16e88a4690c9d8703092a6ad94f8932c4da25ed94ecee4a8c34d427c7753a6f2b0ff4f8ee14e93a7d870394a3f0f) (br 106 (k 7 15 0x93cad1f2cd3531c12e58d3d5749d9e30d6e9b98e33d4f8fc0c5d98e3b89aa54772cc9f31d4e21d4f31cd924c95a4e91a9ccf458a2a5a9ac7ccf4ca4aff24e97a6f13145494c39592947e6a5353b4d51f908c381c3c4be6628ab2bfd3b48d2f8f8b72c59f09) (k 6 12 0x4acb344c58a4e8fc0c50d2781a6b0f029e0690cf481a42b2c7dfe49e229785d9b32b44c8fc0d0f8eab42cd766cc94c7))))
(br 137
(br 145
(k 7 15 0x56c954d4f4d509eb7ebabd09eb7d7a5bd4c5e96e97a4e2f4fd6fa122f61f3f1fa6fa1f2122a21d3724a8aa9c8f285316fa8f2b0935396e27aa7a5293a9d1f2dcbb6a8955e9724fcdf49d4f0a150d3137d1d1d17b5124a6aaec6aac453e8e8ec551f7e8b129f3d1bebb1731582a12c7)
(br 151
(k 7 14 0xad2549d21247a4ed513e8490e939be28ebb3661f3f1765fa3e2cb3d35450c56120bf9895b5d5261ebd0a3c15115f85dd5d674de1f2b22a4aa4a6a8cd888b94ac1a69f22c87a388722c8f476d65bac43796e43aee0ac712ea392d4a41bc97c1987a38fe8b2650927a364b92c48e378ad254bd4bccd6e9386acf54d4b51d0a15da3e58b349e97235577056386cc151d4a61f03)
(br 91
(k 7 14 0x99a537f12949512cbae7af0de3be3d4f09e59a0640c611bc9920aa9a9cafaa694c24fe16663c1529a7894b1d2140d1f372fc2aa6acf531455257e94d4947e92a6aa4b333662214f03456522666c94f0382c9c88962999116c824aa793c4503a38a3a7a999b2bf4dd038ecfc2624494281ca5aa13f9897aaea6e90d1d51243298e92992892c862a053d1e63034560b0f)
(br 163 (br 73 (k 6 12 0xa4d7d3f2521337f1bc973fb1e2fe7d29ccfb36333366f25d3e11d4952753a67115067ec7105504fe94cdc4fd4e639322b4979293f8ea52a0c7c49642a491d9f92f0f) (br 55 (k 6 13 0x162fd1625e9665d858d046986631c152904b5546b5397631c441ac433fb6631c0d3ec717e53cdc0a79ea5292a7d3f8889f81c7c6a97a8aa0b0f) (br 49 (k 4 6 0x5eafc2f63e8a90f4e9629f) (br 79 (br 135 (br 130 (k 0 0 0x0) (k 5 15 0x1290b59325dcc58f4a54157606b3931575419095d9fc749f976aea9294c9515)) (k 7 15 0x19aa6a4b114a454e570540c08988872a750932282a784c4360d6b12a53d7f26606608cee6d7853ad6aea4aa096c4f54e999ae962ed1522d2e16254c1529445a6c720a2f51d28288a2d0553a528a976bf0d5475255c5673373f88a822d71d3f6071f)) (k 5 7 0x13f2071f4dc459029097abf25c50482a65625d966c7))))) (k 6 13 0x36529455664457a90b7d3f1beb7a4e9fb1c455114a64e12f3da797e0c72fe233d2c5419f905545114a44ce22a0a1282a52df13d4cd6788a8293cfc53a8293a525dafd0f2228ec7ebe9f)))))
(br 146
(br 126
(br 138 (k 5 13 0x13749e4263a668fa3691a56a94a424f219da5691ae42354749d3347e42958eac9) (k 7 15 0xb3b1cb319b3525628ea733e4e31ca95c4b31929c99b358fc742c669d94b1dae8ea7ab6aaa6b211274ac93ccd235453d5254e11c831bc43a429acdc54d417fa76adaaea3cad434cd235d9274853348d4967c1416eff94a4e484bbcd5291474f9273b8f85255da3aa6b8aa51d324b90fa9aa7c2a49b2dcc12e57e4392b3f13e64c859f1b))
(br 138
(k 6 12 0xa948450bfc51e560da3ecae5e8fa4e484a92844f642c97fa54638fa4ad3d3252b092424bd214ac3c15e959794e939be37e468f827c51952c990a542a5294ab1dfe2429587a3485)
(br 130
(br 103 (k 6 11 0x2ba9e8da95214509825c94d5485d11b549f46d4752a2e4a0a9aa946850aa4956acac36a5a15296a253913461469ab2109e8da3eaa52a1f49f5c98335) (br 108 (k 5 9 0x2a5925c9f56d47459abac6ada4bd279e8da9521e5bb542dd3e2691650966cd) (br 93 (k 6 12 0x142c712f3fd8e4f95e6fa1e4ce428d09f4c92154912d50ff90a56ad090a6b37595475453b7fa66b3) (br 83 (br 153 (k 4 10 0xb730d6b90a569ac9cc737d23) (br 163 (k 5 15 0x2b47d3354d9098e9ac9d49099485575754b6a6aac08d25e4f254a932b2429ac3d23) (k 3 6 0xad9ca96abcad27))) (k 3 3 0xc74dc93a46df)))))
(br 132 (k 5 9 0x8947d532f21ca31f48fa547f8b72cd76998a92ce3ead) (br 127 (k 7 13 0x34ca927e3eb308d8fabcb70a957b3c87a22bb147a49322dc257739fa9e522cc96a85762248d12293304bb13ea72645fa863e2dcbb87859c7cbf2de36cd17e4c89328d6b50e1e2cd7629cb93267a8d89b94e4dd2619caf21ca7c18bf19d3749da72150d231375793e69ace3ead) (k 8 15 0xcf2ec5d99e2bcc72ee5f2b14e578a9599771f49c97827e424a96695b6490a9e4e918bf4fc27d5590a7eb6d1c90cbd238fab4978a9134655347d9a92a26f2f25656908a928c4fb6493049d068e61a5f214ac90a56bb0a5ac7214992a91c7d5b0f24e8fb52ccaf228db225e99a4659cfd5d4ad5a25e4aab4a89769c9b28fcd61f1d18e079bcb12a4a9c489024c92ad993a5e27d214d4bf31ca1a96874be3e1765bb1e4614e449b2c309f48d4e6ca3e5dcd52b13e4a94e5da3f2187b3456a468f99f1b))))))
(br 152
(br 143 (br 135 (k 4 7 0x9311d49d7c9bcec8eb3c5699f0323b23) (br 127 (k 6 14 0x3d93efd4b5152065f8d340d231bcceab9153558f4f0bd968bda294909fa3ab3031cc4f657232cdfa9a9236aa2aa71214d5aa56a646aa2b41) (br 138 (k 3 5 0x99cec87474cf) (br 141 (k 0 0 0x0) (k 6 15 0x13f2469dcad350bb3345e8b2b59665d95a8715c5da3a569ed4e0f6ad0f6a7bf55e334bd16b8ea5aa2ab4fd53c949faa795cc74f8ad2bc63c765e11d609765cbf59f03))))) (k 7 13 0x31cdf0cfa38a753e462ee5e51ccf93c1449d8351d9e6394797861b7d277ec551b12129d8e27f1d4b5294859e93c0c9ea0a4f64267a4e6ca524a4cf8dbfc206c353c2fccf61abaa79be57ab8ad2cf15414cd3b915c384aa42d52b6cd41515538cf4564f0f))
(br 155
(br 143 (k 6 12 0x27ab353a6aa0bfd3326a63c551b0bd4b6929fc2491aca42652a09419aabe0fdcdaf291a9d41a389ec265f0327667a070f) (k 7 15 0x1154e5094b51d22a8ea1243d1d4252a31c4be3a669fa9544d545b53351e0aa2a6aa6a5a43d9a5e9fb4909529d272fcc72ce0a24697b1d27819054a5414852737dfe4553917e7faf6133d17e6f882c85097fa1ead2369984ab3caf31cb3829fe8189540cbd2b61eb9))
(br 158
(br 143
(br 132 (k 6 11 0xabcbd0333d3b2ccc72764a8fa594ad25f450c695a48ad475414be0657d3b51656bd4fc5155a4eaab2d25715) (br 127 (k 7 14 0x95e1d9b0cc6f040de58e489534b48c732be2dacc52d237ea730350ca48aaacafd3345caf4a4ca4d58195525515206a790dac3f97e4d54340c4799e5f93f675dcce50ca5c0d4eab93b0d53eed48116653d1c53162449726128e359028b63d3cb29aaaaa6a8aa5341) (br 129 (k 6 12 0x99b1ca591d2c541918672b8c73da9c9aa9ea0a52296c3a9c2dabce9ed6abac34153e8e9f1474f98e4ce3a9aa532f1354a5fa1f5aacf) (br 160 (k 0 0 0x0) (br 138 (k 5 12 0x1bf69564b9325fa6acd4b326abd12351cfd6fa672b2763568e53e6b21) (k 7 15 0x13308d2f49d2b4cd475160b318d474fa4667d3cfa2ce59ebed39494ad3fbbad643a7ca4acf2f48c6ab3cc7998a5b2690cac61c6f49d8cd350d4f2c638a4252d2b599359994b4cda69f056a8ebd9face63a57231aacf5388ea5ebd3f5bf11))))))
(br 127 (br 132 (k 4 6 0xee5398f054a458a529aa8abd) (br 111 (k 3 7 0x2ed7a46a5f11514ad) (br 160 (k 4 8 0x1478299a7ea6b1b4a521) (k 6 15 0x671dcaf2fe8e4397667c446f4a4c72ceaaa8b210fd4d521b388747a87230bd1493670ebcb547e97b554d62215f4b4e52d13b5d82a522c5533554590a4ea7)))) (k 7 15 0x11146d09091a9d3388a121525cab31547453c45035068ec723a609119f9114865aaba3646d1d5060a8aa12cf2229aa5231c9d1aaaf2a2cf8a8cf8d98631e06284bf2b4bd33c5ea0ac784a832f0a3a74a788a3a91a4246a5a276360b9364c9a3c462a5683268f157eb7c57d474ed4182a3690863c760727)))
(br 161
(br 149 (br 92 (k 5 13 0x952cc67962aba4e55d278a97649cff2fe8e33e67052b47f986fd1febd1fec7) (k 7 15 0x87a068ab3cff0cf53aba999be8721e9dd5d0923a51ccf4be2a455594e52a47509a2a0a139aec4497c150343c6fbfd09aa8a6d451f3654710367a5e7fa1355c288aa0b1d213454e467a5e4a5fea3d56f223a82a9c8ea775761d4727e6fa1e7fd54c7b6a84334a16aa8aa6a5a30dfa4bd8351d338297a5754526705334fd4ad245d91d2472d0cd91a5eaca77453563e6ca66ad)) (k 6 11 0xff33d2f25ead2e4425034a5aa3fd1b4265a5accf61d3b37d337ed2497c84979fe5ad3337d41a48228fa999bea4bf4bd5ccd4878b943e473f))
(br 164
(k 8 15 0x12788aaea69275054d48dfe8db55095144be125e973354b4539b2c182edfea753ccf4bd57ad98e284b35568e55e670506fca466a43474ce2293a0a8dbf488a068788494f454e4a2bfd1b40d41485296a8274b95e99b1117a91c3d039a8ff14f514a7505fead14e56a66d529e53af51b0a0bfd234bd5a224b133dab09968b340c31dfe34d03a3a7640d9f4f0b29ab4733e9f79090a7cff4982dbfd66699358199ea737c444df9dccdfb1f)
(br 92
(br 143 (k 7 13 0x1112425855595a6b1512b8aa470f40d450ff46d1537d7b2d115d8b2a0834aa2eaa17145d548a51d23309151116269f553e9154e52d11558858aa3394a97e8b069a47474fe9e4b9bec24551148ef24ed23999befd1fe13e4b95e5fa2d3337dfaad) (br 126 (k 4 5 0x12146c6fa4f151fe6faed33) (br 86 (k 0 0 0x0) (k 7 15 0x49d3a147a8ada9546c44819522e94d2a4c2d0521242cab0b1528231d47bcd74a0a436d4685e6228d8bb5d55499ce52a2bb4d61459c854128257d853b050cf49d0f6b459d345d5b55582d14b693a5981d4fa952aa59a760b351575860aaacb42ce4eb7c3ba4f0f31e2abd))))
(br 86
(br 149 (k 7 15 0x11d4250f192819fe3f62284a1f55099aab0940e3a164a97ea54445097f8ee3655e44509539215361ed50aaa9e8e99c142231d1befd4b63e4b51d6ca0a99e7444453c168ea891d6ca67910aaab2a7a3aa24752d139a79befd8f92d475b38512f9086ad54cd88a9a24d23324aa9ab1146c57c0e3a8482a54f474ce0b7908e9fa88c8d3b8f8889fb1f365477f87ec751b3fdbe87a0b6d) (k 6 12 0x88a3687d1c54c8c14e4ba1c7b27ca3cbe3a66843d9c4fac4cd11abfcbc66d565a14f233fdfb030ff6aa1e88ada5e9fa5565b21))
(br 170 (br 68 (k 6 8 0x1fa592a5714fc4b5aa8a9fa21d3a66cac8e9aa4e9154cdfa668ff37d66424ff45481a2a90a6afd1fa87b363e95) (br 149 (br 62 (k 6 11 0x669fb5d11496a3abd13a7e98ea90cf3653382884ac51128cb36a91d5e92f17b1143d098a8a97e99a95) (br 56 (k 5 7 0x3349d1aa452520f3113f62a8eaf48e93a455335e99a4e5fa95) (br 50 (k 5 10 0x4eaa44a6228ea1ebd10537d094463a6a97a4e5155a4a97e99a95) (k 8 15 0x44539334fd1feb317a979be2f6ae669fb9123e67a6658a2a6cd844463a4757a669fb792128ea0ab690aa6859c54889fe82b551d4ea5a2a5397e99a4442527988c550f2231d5ea8419f4f538d92a6ba335322f5be3f666848cd3f6f219a951147e93a66d74a905d3fe52248d254af54235212276226f860a235d37e5e9c9fa4bcbd4e48eb34fdbc91d45533426c20b34e9148ea727e99a951fa66d747eaa4444fd8aa3abd509348e861c462a84a0a4e5997e90a66882c7453915475392c4ff6fa66bd2728a952fd3352a59)))) (k 6 10 0x111424999fa84a7294a9e4dc0c67cfc3561e81a8a66853937034463a8494726aff4cd3b2f31d7e9334862a95))) (k 6 13 0x96bfd1d4449ca5a9dc24a596b61d338ea5a84c0d3f14535449cbb63a3efd46e3a88a1e8483c91e5dc44a398691bf50f8a8cf36497c548ed1e0b2b))))))))))))
(br 137
(br 92
(br 130
(br 135 (k 3 6 0x60992bb2c492b6515) (k 7 15 0xd323cd92ec28e5296285c5da6609b29ba9c3062e559b69f1b260cbc34cc94e94e58a2a214596cadc4f89f958bb3650b2168a9b3272174f51c539425b9b3376dafc4f8db48c9327c8f1fa60cf54e23cb73f5494b45bcf56228e99a5a2346222a649ea3d7625a7ea3c712142c92a9925ac18589355d2d2de2ac7))
(br 138 (k 6 14 0xa3b1cd347c324bb638bdae8bd959532f2624bd272dd2554c5e96f375354748db629ac2a4b41908576ae5e9b32f95c3c2ae93b6cc71b3216fa6ea39217e827ecec72fe5f0b) (br 146 (k 7 14 0x63aec6fa4e5bb64a75351f08bc7d4e3256e11edb4aca95f8c11ac7f24cc94fab42faaab655aa6a141a64fa9d5a8d1235d8db48d478f82edb691a562dc9354923a3ab55d6c85b94a55aba3ea56d997c3c0fe6c9268b96ead88a54a3a9a3665e45c1528d6397e64aec6098e31d1aa7126d988ad46396e8f811e9f8fb1cb737cd33244b58e60aee2e99863a2e54aee5efd) (br 135 (k 0 0 0x0) (br 126 (br 96 (k 4 6 0x4f4b517e5ba54a6a9491cc52d) (k 7 15 0x42ca92ed2b2dc4e5374853d4c52350e8e0b2d56729ba5b174bd238f8a3ce54d48d2d4f56224296a9497a4649a2eb555576264bd2c4478e24ca7c529395aaee16c7059d26ca2eeea49d2baaa9a16e932ee7224c9d4ccbb292a596917089859264e97755616422924ead67ac910b1ed2b5f96e1394852f0b2249d242b129252aaaa72de2ed3)) (br 90 (k 0 0 0x0) (br 150 (k 7 15 0x4c559525b627d7a9098f0b4441944c5193aa42ad85a23651753aa746c9621a9652c49e9b2a69c4895682ec2d114854d0db3249385a2251af4fa1b64f845a9c9b27c9328d7b0b2166c9771121688c84ea42d11575212f45e9d53b5506faf52145cc717a9d85a062c2c8d942af0b56d549d8fa1427d2113e538c727dbe518a74ce22bd858ad5051146606a5) (k 5 8 0x13e485be979470b13a5092653a3e4ad4731d2f342328a31faa8bf31d853652b11))))))))
(br 86
(br 145
(k 0 0 0x0)
(br 95
(br 133 (br 144 (k 5 10 0x155254444bd6d9a627a7564bf49eb354d1119fa8f1d045976df5067e5063f2d) (br 109 (k 6 15 0xa9a7f1961531524ea29c5894e9ba4e9712ebb246aa14e58a5cc1528a49d4b142cb4b527a5253f29d27889494e4c92665a58662fd0bd53a829ba8e6fa3f1d10a49e5a2254305) (k 6 12 0xa724e3654323e7e51ebab310559d2482a3aa915d4fc724e5414c53d475be1f4df2c9528493f3f5922927519485255b2bd))) (k 8 13 0x2dcab36c6daca8ea147e99a4c56582aa29ed246d93e90a3b2d1b69eaf44f5514e68646509aa890d0e4ea3c44505614f5fa84a0ab10fda38264c988a8f252c52d6d82c5b73f8e8bd2c4db97c7c43d1d4b4a147c438875391d8fc45b647cdf1424c94a588672649788a1edb97852a0adb55aec24f4151d536d92a2de42958494b14c6badb4863a5e99a23f555b454cab9f927a392b97a3f2511f9296b3d2f495b34554754967e97cb622d9))
(br 111 (k 5 11 0x4151f03bc151d5da3edb27cbd0bb82b545eadcd9) (br 91 (k 4 8 0x2324ca126d99a9d2c44953388a7a8ba6ed9) (br 79 (br 147 (k 2 2 0x2171f) (k 6 15 0x7e33a4cb11925e9830b4944fe2ea0a166d8b525c892c49dab88725ed61fca10fe5b2ac9d2d4db3545a956c925cd33391742d5f2acd347a371f)) (k 3 4 0x24b1f1fc8f))))))
(br 83
(br 95 (br 133 (k 7 15 0xa52552136c8ea6eafa9e484bd31d49938bd2a63e69cd314d439fbf419b4319a7b9fa9e3351d8f8cd93c446da2252939244bb43b1e2b9212ed1d2f6be2548928519bb906293214a519a788358c98bf52d4763e25a9e9d48b19c82a2a45a448393b7c4158e54b0449d474dd7aa3) (k 7 13 0x13d66cfc9fb054f47c9ea4eb5a1f532429597a1824c9761fd5cb8a224c98234d2a674f9474707b66860d25270b14a99a528a73f0952962260d4d8e43cb136642444d95eaac3bb16989422d55354a4227a6fa54a15eadc589494b54a5e8a14c5258e83e90aa13641ec877e9be5bad4a58286fc14bd84a525353d0959fa3f1d4b44296a93bf495a3a41af622db)) (br 111 (k 5 7 0x11d2446097ab59069f23a4f922b713e4c94a5e96edb) (br 99 (k 6 11 0xabb26ab2af5329f6b11751cce6f14745e3e1faab8fc2f1be7e930698feae2929ed5e3e37b263f89e92e4bb5c2c40e8e2ae3e9f8df4311147c8b85837c2d268f) (k 8 15 0x474254a12ab194c5aa0ced523ca32dd113060a23cc1415038e899a169525688a5aa4a85fa1b2d34b4c12ec96c45293f64b1711740cde53cbe3fa7e22e6da174f376a1cfd6f9c8bd3047f23d06304d318269adc49a068f4f87e91e51b352255c8f28e572709ca3a657ea2a44499508fd988db4264a12b614943a194a1d484e5218bbf52d45525a787eb4cd936ccd0814e92a66b0512354993f455b046dd0cee1aa92a2b21424fd242bd286a3cfd0336e7b1f))))
(br 80
(br 145 (k 0 0 0x0) (br 95 (br 108 (k 5 10 0x23aa491d4be0a85ad5154acb3092a935d6356d4f60a8aa54cd) (br 93 (k 6 9 0x4cad5531fb0b2ac4dd2d7e91edb216df089265fa1ed0b6fa9420a1fe2299156fd23d8e28e9f95966cd) (k 7 15 0xdb5ed1d4fc4a99a5e83ebf48f37d22a387e922c7334ce4fd1f8e81f5fadb2148f25a8ea329913d4b5b66393d5e936df132d328ceb0b4acac95284875639664bd1d18c7b27e571525a0aeae3691e6ab1d4b44cc54bc8f33d7e85853284a926fb1e0a1559ca2afd5eac42a54922a54a92369f5fa414fd5290b4a4b34ad9a89))) (k 7 14 0x33bf4a3264828a3a3e9354d1727e2fe673fa3f0b6a90b16155489859760e52b1e48958c5cab7e85da563f089859625d8bf3f1771f53d32c702c53d6696a5dbf4ce163172d5aa4ca3693a7c45daa69a721296a9b669c5cc7494998e9224fadc464829dd375d96e2ddaa6c84ce0a6a897172dd8edf)))
(br 95
(br 140
(k 5 7 0x1b295c746ca225ba1ecd21658a944b55743d4a5a9b315)
(br 146
(br 108 (k 5 11 0x4c849db6a39f55295966b52caa395694a5e95454cd) (br 138 (k 3 6 0x1fa5a9775747d2d) (br 93 (k 5 15 0x54cbc1532f674b37eae6b2a3e9692f88a951d1114b54b050c751e228f8cab507d1953e3d956cd) (k 4 6 0x3351d25288a3a66c7cb5))))
(br 152 (k 6 12 0x11f19a8fa5abb1522a349214d95a99a28cfd5e8753652a44c2c36d218a97a66a9b0f21619a449924c9f5654b57705) (br 158 (br 68 (k 3 4 0x7564bf4cd) (br 56 (k 4 8 0xc1334c93ac2d150b54aa0ad916a64982bb) (k 7 15 0x23ea92c4ea5abf51d16a58c15152228a9be51af45a9b2cd2168a962445b29516a8aa0a45488b652a4d1492c51f3656a0ea6cc45095e8b53659a1fb1f2f485a5282c4482b652a5907f7ea5a669625ea2a828b13652a65))) (k 6 10 0x20a528a942a3efd18282cb4cd272889b27e97a66a52272b10bd58c74892ae5ea3f15334428d29ca16a4a2305366aa95)))))
(br 111 (br 109 (k 4 9 0x52953254c519304d92dc4aa62bd) (br 79 (k 4 8 0xeeb726694962c1088c5c9359c776aaecbd) (br 91 (k 3 6 0x951aa4a9825ec7491) (k 6 15 0x13725c2c60a8e9fa6c97a295ab17296c39078f092e6d878b92f8324a4a9254662f771825e98c465318bdac465315d9b25e9bc608bb2f4df5f)))) (br 91 (k 6 14 0x1413f5114145258f57e66949b29891d8c9053f49f92c5c20a8ea2b554aa629ea4b47232499194c5b258a7b3f27a98a33370a59491958a2ac7) (k 8 15 0x8892694a3f2511f92bf42f9622ca888fefe2c4bbaba86212d526458b04630d5449fa8a962ab12a334fd98c2c5552a3366292c5e3e1aa929fa3f08899d4385a8f3f3781265599daa60dfc12a676a9fab788d255056087f6b3f8890df17a787f1fa6aaecb12624494a26eb3a4c7f4aa330b47b1c2046b46d479e8fd9890b4a57746c4cd1c874a86dc44fd9292e355113047ea3a82946951aaabcc44a5aa8ec64444fd25d763052694c962e3f5114951b1fa92c5e4e9f))))))))
(br 95
(br 143
(br 126
(br 149 (br 151 (k 4 6 0x63887c1a0c7328f4329ed3) (k 5 15 0x14305997711ab91e8d896c1a528ea8e9f1ec50e9e9987b50d4e5d841966c758bfc7f)) (br 159 (k 6 12 0x2623fc74b11a6998a94c63acf0c967a531b29e5a8ad67c6b46e8612a52dac8f2d54329f0629d67b18a769c2c4fac68d9a747) (br 144 (k 7 13 0x26a98cbd1b115a19a6b9d1c2652529ec651d2f57f26399bb4d4cd5ad1b4be6629e99ac4cf69966ff27a9c93d5266669a8659c4450cb334d166b4a53e8b6a5aad2e5314c94e15a5ca929ed0d936fc2ca78c92cacd9e9bf29) (br 154 (br 89 (k 3 4 0x1492f4ab17658a62ff) (k 7 15 0x2e6a3957771123fcbcaa8c6b14741eee63592e8d85391ecd25a8da5d064ccc64cce6334a512ab129da69f23a55897ccd1b34d3e77075978b92acf64e55558a3a2e48318c7334d3e8b08b998e63c9478d883254a5609926faa43fe860c6a1bfec629da6c7172a4a62bd)) (k 6 12 0x50d9314c631cc7fa6285d8c97ccc27a939ff6bb9a1625eacbfd0bb18a7a4aff4450b69853976ff28669c2e92c704fbfd0ba4acc6986f96b0b0ad418e699a9e92bd)))))
(br 133
(k 7 14 0x142df0a0d0d3f34d7a50c41dccd36d9095991b50455686df90ab434db659a422b541424a746c3892250b7d7a1be9ca5e8894334ceabd3e8df29d2b3d1beb51934f5435ad2d4bd1b446424456746cc15997a63b34a193d49e224798250d276f831e7a8cd0c88accd39f911306df58ecf1d)
(br 135
(k 7 12 0x152ad4451d4545ad9a9dcd456af52b26a9f915474bd2b5b6475159d89a9f515474cd6793f33c864d56b26e3b9ed3b23641b3ca7731354846323656a7e8e26b254751b67a77630cd9a97a28258d1d3b33e4223acf9fa5743)
(br 132 (k 6 12 0x27eb6b3ca71b6222db3054e589714ad9f1d1b6b8844962aaa55199590b154b44965aa512f9296a13f470f73b9f8a3a5e9dc74b595ab4568df444a72b67a96a2abd) (br 138 (k 6 12 0xb893d4a96adb27b3527b212f44d52a25690ddc4aeb52f27e7a254a18e825ed9166aa64955b0a544fae4a15e8bd4954b11) (br 140 (k 5 8 0x9e94f3515a5294f2d0a12563a2cedb2cd2b5694a4d51d4ad9b11) (br 141 (k 5 10 0x2c4d996ab5292d4cd4d45055a33d9a5ac9413ebd9e95ab28ad6691311) (br 142 (k 6 13 0x125585354ac4952b389422652ab50959e942bd1615b525b89024ab324e71ec28928d353ab6db13e69d1d3b9f8a75e8a1a9cb54ce56ad) (br 136 (br 94 (k 5 12 0x3dae54927d2f28e6fa7621d3b1fc6b1d4a72acf620cad4ccb31d4d34f8d397cf4cd) (k 7 15 0xaaae3252e2a3899967514a53f9acf4525672ae9394f712ca574ed2f6d8d33653e27d664bd65664af34e4218f3d8aedb27d3b51e7ead29427d654be7a0b360d5734e8f3f30ecca7e69c84c7928c91a4608e33d1474ac966acd)) (k 7 12 0x1294291e609f4909672d0cf214a19284f9999a943254ad3260b3414a6794f2566a7a9506c9769994edb2869ccae5a9084cdb689141448ae4f8d6b303dced474bd132129e4aad09e99acf92ad44ce5a9894ebd))))))))))
(br 102 (k 7 13 0xb24a93f45b3cc70956ca9227c59255496798e94c9c4a4bb9598f2f1671b12b9497627ca711653cad216c8bbaa72b4859eff14e4fd3728cc159859cb53b9084fd67298c659a6697c458f0b0bb3665633ca72ecd99aa430f) (br 86 (br 146 (k 4 6 0x2ec1b727889773312788a36d9) (br 135 (k 2 3 0x6db6543) (k 6 15 0x2ce7e29c579b3376d9be286c5ab697b6c97c84b313f6da5edf0a7214a56da8b3796c2d2b256514b5255b3271668da57090a76d97690aca514a76ca56ff))) (k 7 14 0xa7a68fa9ebfd0919e589766cacb0f18e364a1142952e84d2567a12a5bb64a13693d3a8b5264b121e7fb64a13ec541b2859634d1f56a851fe8485d5353d19e5dbfd1522a364cf2edb61f56d4f929454a74ac3d095ac94266d949e221b33f31ccf15b88b6cdf858285b28599e5db6d3587c752d10f4459e5390f4465299823d4346db659a4227d8eff12197a370b43e2a33d154d43ea7cb322a85db56aa5))))
(k 7 13 0x2cad934cc14f453a869bc2c6098690c0c36a8b1123e13ed931cc133d1f7f84a9fe9d5b62e16360a0c88a3eaba7d2b2ed3928e0609395a6ecf29cbb13b1f30e1eb52ca5291a4aa7a16ab7a42cf4f5fe29cbb4f4ff5685be5e9ab64a7304c30fa4a91acf87c94aa9666393e5d9212552b2768fb6cc38792154cb331e1715)))))
  · exact (br 137
(br 95
(br 138
(br 109
(br 94
(k 4 8 0x8d92e549a664869d561f251b28f)
(br 130 (k 5 11 0x4d4bc86c98f534cd5d5c48f9ea331b2ba9ab0a4ceaa8c893989315b65ac1) (br 90 (k 7 13 0x2ec6142e5eb92551925a55d7b54e3e49890d54a9d0c999a71f4288725ca73dc9421d1fc38ee2ed63ab98ea388fae4a19b31942c6c465252e4ea4886ca768f9264fa54811728cc851a2327558c9f246ba6144557535968879229342e9ac1) (br 70 (k 5 8 0x931dc92a322c8c28529c2653329c4c98241d75b22ab7b8f92695) (br 66 (k 6 10 0x1f443cfa5391f50c8f92b221f4c134eaab924a8912529e5ab2c64494fa2aca929e9a4656d494da95) (br 96 (k 5 9 0x2f27d17943d293ec9449a3e4d65ab94642c47733cfa1f49f498b16ca3e24e9a95) (br 71 (k 3 4 0x4b477364bb) (br 108 (k 2 2 0x23699) (k 6 15 0x4994a4b45d10e599566d4ec935d8c2464f2325164b5574ec774b9229909daec954caa414b1f12f2d4c8eed3)))))))))
(br 144
(br 146 (k 7 15 0x29ab984796741a3a7a98a66932ae6a8f65196e3b8bad0573ceb5e55cabaf7412ecd35cd5fbc91e57e633b33a4cc7d4e6aa43c6d98a146388f2dda6bd26651c59d7d762aebba0847d1cb76994134d8f1f) (br 106 (k 6 12 0x574bd0d9ba95bab9239ccf453575ceb1627a3bd5d65182d92f575bc8bb176932f5671915959553305199ca7aceaae2e57a5d6bb31) (br 166 (k 5 10 0x55d75a7ab6cac656d4f4545196697269adc55d1faaa32c1) (k 7 15 0x13d0bea7a956ca347d2948cb342af798ca9eb68d955e7a3653d266bd55eaa2ed662aaabccd7998a8c4c6da9e86cd8d874f4d3669ec8516334d6a4588d1f4a533532336828f0bd6c93d22519668bd4f5a6baadc555194eefa556da8f88d282b6abb19224aeb3ab94c6ae2357d15d2159d5f4d94ad5eea4659ac1))))
(br 154
(br 152 (k 5 9 0x2eac727cbd2ba3667a5ecbcb70d387a8f43304638aeb1d771b) (br 158 (k 6 10 0xc711f669aa46db269d8c9d8c78da7c46cd56a5816c88db66e223f41576d2536334718e519b2334d98d9aabb) (br 92 (k 6 10 0x23e47ef34d1aaa6b1aae9f45aa0a6a93f2d14263af4a6aba5fe5a5ee4496b1a5ee14a6a5a31d7b19) (br 140 (k 7 15 0x3646ab5e9796e6095b2ed4b4799b52e865bcc759d3c2d56646d7b87063ad46f16e8b9daca6c8d528d7b79058b4c66b051b182b561e761674f96a64a68d95e93e1434f1837961d8e5da9c2ce5a0ae58b4d7a6cd74aeb026c99b41) (k 6 11 0x27d9a2ce5a3352da1859aeca7a6a642cd9a5a8ab4aa8c4cd8ec386cad2ced054da3c6cb718e59b545ba36bd)))))
(br 99 (br 184 (k 7 14 0x1b75dd4743e4aa7a8c10abb4ee4b5714f51cbc9785565a9dc95574bd9a428ab8cf2528c5dcbd4a991314951623f255065abab548c93d4649ecc6824656d4f69e53d471768fa8e3f92c6c3564a98b040ee49a654a6c952294d951a9a2c4852a636255828291b5e8b4cc489495ab5d) (br 189 (k 7 14 0x2aa988b68fd332524b4d1752664b572fe67096aa3254dab6459674336e458a721c9b22d3259cbc4ed319292da08d9cb69e12a8b26e8697a8c24a32a5f396350f9687d2cca14c516286ead509342c812a51a55efa614a996892a4c89664a9a6b04498dfa4d5b4bd839c8992cca364c6c2c493a1af228cd55d9224ed2550eaa2872509398b561f5d) (br 194 (k 6 11 0x2dea5a6557276aba1f431332f0b324d331b25e8d8b34c64a364852352da0a9ea3099459258daead52fab6a5ac1146675794c4b32664a51c5aaee3651c9127d8217687cc523495ab5d) (br 199 (k 6 12 0x14b46c28e96a1ab69da36931579cafeaaacc2d6dec3c2c5e49ed3d1f20636aba5e4c53d6a92f51952bb093ada1655c85cbc2af3b42e52b0a332550eaa4bd253561e10b1b534a3355775d) (br 204 (k 6 12 0x4c8cf6f13bb7cbc3353297e1d4b23ea39b2106b5294cd5d947499671b13b42ede8da96a3187506324e6f2b69474e6624e64ad511fa6b04aa97624cd94c94d28e5da1f25518bb277478d9824c5ab5d) (br 209 (k 6 12 0x9b1927287c956d16b3d14692a5e10b2519d2fc39256089726ca32ce368111622d3685a968da545daa451a36bd282a1943a690fc58b251d8b2ee16bc8c14bd252870baa9675d) (k 8 15 0x53c6a94b790a752c944c982b524acd12542ea2a59814e55752f82c38a38d9c10824ca34a7db48fd35821f54d42a54494954c88da55462cd82a9116ab8415d5aa8d88dc954f51af4a1aaa9889d9b32f2ff57534abd0d324c5432ae5dde46aef32525f0b5345291ab3518935e4a69674713142aee364eca9d2d4724496a7d8217687cc5256ad741323f19d0f92a9a276d5c96ae42d3b55d0fa182a576aba64b39785d9524a9929ca66365bd4f5055752d1b5184d6749cc956d2733d4c5aa10b4aa345d4b4a96090b53579262bb1579d9b29697a4b5824a5514664aa1d546ac3ebbad))))))) (k 7 13 0x24d05354184aba8e67c9636cd08fd1e3667ad4a3a1667a8c9b88725d470f7374992526a764de3e1ed42bb0a343e4a53893184a70a15193157e3687b556a5491b25d0f27aaaa623892a87ad4a5a1ea76c892a365196e6a87d14c6f2b8d5308893561658b4c4bd465b9316ab66babd)))))
(br 130
(br 135 (k 7 15 0xc13641564d94f496788b5d949589496c853513490d33369325ae8cf2c4d9a9aa4334d35466a9f0c199860a36a9679b32b2363054e2ac9358892a5b2f5fd1b2625ca8cd55d8c16cb1c0f72523cad46cc15d8bb448d31a71b3059e305b2db) (br 141 (br 108 (k 3 5 0x12b36ca396ecf304c7) (k 7 15 0x12d1b6c1334428b92b456c7d19608a12b51f66a4c334a959982245332d41f1836f2381b6d24896956cc19988facca55ae1c608dd0e1ab4d3385aabab352496982db4b85c4aba6ad260b6eae47c42a846729a52a8cb33558ebb0b3698853558e4951960ac49588f304b524db65982d4a56d8912d56695aecd3438673b8509525a982db4b935146b34ad6ecf)) (k 8 14 0xa9304cd16e3062e5993b9a860a2d8eb122e45d3bbf8db4ed5d18317aba5ebb1774d58710eb3292b9a228fc5cf62cd365d9116db3c9aaaa9e9b66aa5e60a222ecd312a6d9163389569a5c5d935699b6cf2de45d8e4d5a723286468dac19c93d18e44a474954c48cc19cc5cdbab91130436cc79e89ac8d5b33d4339a8b64a48b3928a6d25259991725cbb678bb62d6b2ae3e2664dd2535135449371f36cab92e598b347d3d4cd3b8ba6abb12e8b90e45cb35bb3da62d4892e45b9aa67a85b32d)))
(br 136
(br 141 (k 6 13 0x52cc72cd1919e1a73d47ccf3656a28e5bad55a99cd4bd2ba998cf2cd199eb5452d5f1771933d9a5ed34334abaa6ad35576305b24acdb3559f2d) (br 144 (k 7 15 0x5d94a51ca58595567c9494a16998aaab64ac12aab2aa692cd4952aa9292528f0b4b5a6b514a679550e4929352d60b5444af4166b51665a6a94d25cd528d7ac7056d54894f4cf968cf12daaa6ac16a89aa5a975eb644d5668fa9a0972cd17874b42cb4c9699e29166715467abc83398e45cf52a095a56a269cf6924b64acd) (k 7 14 0xb35dcf49e9929cca463c2c4b94a60a9c3b95259b3c5e9826a8b315b1751c8baed0b668bb33d7d9284ed4b8b8b56daec554778b9662d5b6cf1b70b9688ba6abb4cd1f09b9669dc5e5a6db3e72d30b28eead0ea32898aed6adb4ad359692a6392d45c9531daa1a73d25d35172356632d2255b5e95b33d9a2d5752f49593196b5433d5b9eb349ecd666d9)))
(br 146
(br 144
(br 102
(br 83 (k 5 9 0xcf0bb4b912ad9827d0d463a929d97b791765b9271f) (br 103 (k 4 9 0x4b97669a3c3547ca916ea3acd17) (k 6 15 0x1554e44b4d38da760deb3458a3c6d3331d3949c7c639a70b2a608528d122b9829f54e8e27d2e23e9f3684499c56a5d1615f8d947494ec2bd5d1f15a5aa5d6655d2d2b77b34e2e47c51acd8ebb)))
(br 94 (k 5 10 0x2c5514b4c9131aaa8d1b464d50478e25bc7d122aa98ab562d31630f) (br 86 (br 135 (k 3 5 0xa3aeca74c4cf) (br 105 (k 6 10 0x162992e44ed9e45ca95da162cd551f51f589a447d3342cd32d054a263e9ea663a94716f9745d9e51e167723e47d55a396647cb355cee1531f5562e4d) (br 96 (k 6 15 0x11f4d459a3fb52aa9a8c94e63fa103392eb1c7ccf42d475bd76999478de34998930c4855da36250bb4ce3e2eca3aa9664d292148d29ca32b1) (k 2 3 0x11f2cd31)))) (br 106 (k 6 12 0x15f5cd194b43e92a8ca72267a14b496e3496c7cea2760fabbabdf55d0e6f25752d58b04aea7a9699e51e1621d1723e96a7c8b5db4c6355d536aaa0a3296b1c67a5b0f) (k 7 15 0x55304a96355d2d42e4712c5826991f2cc8f268b94644d5acb44b5a634cb95a8b363cf447c8f6096a2c45ca9475225a6879b42eca71dc4b8ee932c582518a918458b058e8791f0fda62dca3162c131d6a7d1825496a518cf8782c54a7d19287cc496c7c22475528f425aa5aaa3e4d63a1442a1e478b1609a63049690a349027119e4994eb95aa3460952304cf5a8a569a1e95)))))
(k 6 11 0x15b5d49598ebb33e36cd0cd8dd5c639a62369ed259aabd74568cf66aeaae90faba76c10a143d7666831e36bb33526538b34acdb43d9e524bd9ea173921e6099a614a733d779e93d34e172d))
(br 148 (k 7 14 0x95b34594bd3656b350d33657a6394d46e6a6d8c18bcb414a5eb6cc79694d2f31b9ac3c34d5743eca15a8b19cd3306aa32adaa55651835523e95a1e64933aaab69246d4d31c0ee49ab4d3a68a334cb2ab672534cf8db367a15a0c1aaf04aaea59a5eaf339155123aaaf672b94f54d9a8d92d467ad31b0aaab6ae5ab04266adaad365b21) (br 150 (k 8 15 0xcd43c66a46d915ab5262256c3a1f315c95719ebb43cd95686c96b315e985364cf5259b1b26216b1f3653316244933555b35742d5a1a1aaaa35766b043350f569822b4b5988aaab4cda4d3458ab2b49b226458ab5650a745a2e3b98ed95a6623435512b48ccf6cab692524d90996cad3319e822d76d306d4597a67a46d943cc6a3e85b0572d512145cd55bda616a69a36db87982668575b67552521273171b690a2eb514e9096a8bcd463a2ed533445e62bd6c8d522e5eb345a9175d99ed31212f56a2f5aad91aac79e8c74ac6d98ed9484a5dac4bd2e63a6e9db4e1719) (br 102 (k 8 15 0x95a6b4927b3b55ccf22e9e97a63a36d919e6cc3c177a994991d8c91a2cd39c98556cd92828c966cf8d8b32aa4c8a36ca546ca72c4aae8dd249c9326c8d32ed8955e928dab4ab9572ecd346e7b196a8a713329cbb35692ad10aca94a4aa24504d3309332cb4144d5449a1667976449496248599f392a957338bb2f5a68dcf45d99e85c6452d469a464b4b328cd346c93b08baaa3e8db655a33cbd236d98cce66b21) (br 106 (br 144 (k 8 15 0x1491b2a4aaebaa737d272a0a8eabc642549929cb50f5b258cc45a898b1a91a2db2ad0b59ca6e21e3aaead92d4d398966bd28e2af1f1dcbd6991f5249ca928c92ab323269a97312d723639392ec9c976a588b2f4a3310d3b5963bac8c28c794a8eecf6ccf45f672ab845b655a1a7315e88f8ee5eb4c5292a2371934c5598b1c5d9392ee621dd9ed99ed944dd414e5b250547ab80fa956cdad754e6924cca4c2e6212351d16d9569312cd7a19e5d97ad31655c66252e4628cbb67b649da926c97a4c4b34ab1e7b5d179aea3234e7a6c8d95697a4f46c97b19177318d8bd2b5199ccd48798e6986996ab92b45d94e67c649a176d313926662c721669aaf193096346ccf34e7b4d) (k 5 9 0x4ad575a90abb33cc11578b86397b1b9a9354f4bdaab642b66a9597a33e9b0f)) (k 6 12 0x16533cbd236142ad1b491af45ec6e6ad919e575b2a697b0f0956c8d95aa36a691b6385ca7a9c97b1b2369908fa46d95a8a3ad636ad1b2b711b56b045ad366b21)))))))))
(br 86
(br 89
(br 111
(br 130 (k 6 11 0x13acd3041de92aab4c4994216f394d9372de6626e99b6c9b96a0626650ade36cf19a698a1678a7cce5a60ac44dd1b6796e152a4cb5a73d27e9998211f3f56c3fcce2ebb) (br 146 (k 5 11 0x4b53d67a2eaba665db4c972d4668832b71761c96a7f672dd9e5da5319) (br 148 (k 5 10 0x9a97625db6a4a2f2d2f5570a19aa569e92e5bc6c2cb8d5fd553065a5a875294b56692d5566b21) (br 153 (k 4 7 0xd23b97a5db4c9aa5cb5) (br 93 (k 4 7 0x24211669c867aadc5c4867b37) (br 173 (k 4 5 0x236cd16e4d6ce8bb3c669aab1) (k 6 15 0x27d49355352d48db342366d936770deee2bb0e4b5214fece0d6d32856e13f96a6b219b849c850313a3f99a9096b2dc191761c1de3367b7b3c9691a5089aa622ab199689a5eb4c36a6aa12367ab1)))))))
(br 109
(k 7 12 0x55e42cd2d49a8970b54b8f72133d9a82ccc66aec5899e414cf4e9525a86e632828932346f5aa669733c415062338755cde4ba1d771b12da694a9a93345c96cd555889175a9215e8304b53b99ec3834a5ab12ed2e33e2f21928969b4c12453919eb50ee9da5a5ec863245c13d9e449dc9f25e0ad3)
(br 105
(br 130
(k 7 14 0x1172dc8bcf4293392a4ee4b5114d4bb4b83baa4974e56e4ed2d2929ec44a1936cf2ee2f33141a48972de664ee2f1f1493b888d252e5bace4ed119fc6c4b8fe244b14f49751cfac38cfb59161b4914c91f2656e33cbb47e2e33c9d2ed6b03)
(br 140
(k 7 14 0x4f43b96ecf2ecbd1255359e2caa4ac4b2b3cee4f4bb5ec8466822f3d3ba75372ddaa5e976334d558c0c4d93726f6567855e2e97a773d5888bcf576274bb22ecfb7cb4969175a92d5766a4b57a928b58dca42af25334ee4b97a574b54965b0b)
(br 146
(br 144 (br 150 (k 4 6 0x47cbb2c458adc8fa165dd9d17) (br 160 (k 5 8 0x33d574f50b2ec85a7b3b30ebdaae6099e1dd6725d17c9a9b1f) (k 6 15 0x5649eaa426477304a95668eb3a2e8d181a4a722f511acd548599ec90fe5dad48b92e1dcb745d9e55e17910fe25e165899e8b96f8722e575812ed17a49324ceb26493963575574ab954c12d6ab7d))) (k 2 3 0x85cb555))
(br 148 (k 5 10 0x26ab54e51b26a98a93332aa31a2ad94a6a23552965a5a8b294b2d5e94d46e6b21) (br 150 (k 5 9 0xaa8a99e91f42e92d53048fa929ec6ca4d3445d9e5d8b09d4d5294b54d6662c35759c974de1711) (br 152 (k 4 6 0xaad251f90b544d642bd) (br 154 (k 5 9 0x25ed25aac29eccc2a499164898f95599a8e2a67b21) (k 6 15 0x2d4d514a2dc6a4b19c869a4ab247d1140cb22ec4922d325a59b556a8d55aadb2110329a8d9dd111232ca92b493233cb754b544e4b24c992b590cf41933d90982bd))))))))
(k 7 14 0x16a3791a8712149505999174cd475191751d768db3448682aea9e46c7b244c259ca3a74a93782d53a6a9ec731fd0630eb50d6278e63f91b5d9466f1435a8a913d431fcde33146834387f0ee8350e2e5b87f0fe9d2dd5703))))
(br 111 (k 7 14 0xbb4ccd913f291b6429b254af48593f536cac2aea5a8d336cbb176cf2d4459b65ab64c1aa82ca62a5554aaad67a29aa56d49edd555a48c1183550bdaa9943a89732d94851b68193e90902b519f358ccb417683235b25a90b2dc4db3ca52caaea9ac2a926d90b544297a2aa9b36c6798269c2c67a9c42ac4879a6bb2ab332f44b7165ecf64325) (br 109 (k 7 14 0x1390a75a8b56c98294a172d236aaa732121e69d34584c1103b2cc65a40cd3aa8d3a6c4446db2819a626ab58ccf42ee364861e42ccf51c7745da72514ebd0b4a671b5d86793f035a9372acb5608bb87887a6cab23da705) (br 91 (br 108 (k 4 7 0x8891b4451996b4c24241a2c8f2a5a6d5) (k 6 15 0x5e845c84bdc089e1b60623ebd4b88191721baad225a92b3c1de42b1aea724150a33d29548a945d0312947e0654cb53ad3)) (k 8 15 0x10f5a92e0ee4aad48f4e9ab031195a8a288a4a8291ac116a4692e96b642224b53ba1a0a6aad606254d987a0d0b047acea390653ad6066caac9b19e0ee4b9534d4f51b22e81c465a2a51b5353526b1108baea9e8f5e9211b4b516a9b23ccf6a825e160d29745c3491e4daa59e0da97574cf4e563219289ea2e90a172d1b28599ed52428bc941f5176ca5285af6320975489781a2ecf0b58192a8bc7c4aac60ad3125ab925a39529b9052d60655d938b9034152e444d510e2ba6e305258ba041a7214151e4daa59ebb)))))
(br 83
(br 89
(br 109
(k 6 15 0x1772d01fe2abd2750544576336428f0cd908b9255254856a335422d4832452e2d4910835ec544f56ab4a2a4f92295ca4b912b5a92a48b3c90a2abb8c91527ab09128caec96aaacf82b7c6f92e99)
(br 103 (k 7 14 0x4ad3396ac62773f58e2aa31aa222cd4cd051394953d9da171551a86c72f616d5f48eb64cc61cb7399d83cce4d62329cad496284359e6e256c6b41852ae266a765b20a6b48ac60b54de5b1948656df0b6378a35bcdf4186f9325bad86f20c5b9d89928cd61112de0b9b9595703) (br 111 (br 96 (k 5 10 0x999770513eb18f695ad499895464ea1589335916416e2b192297) (br 106 (k 6 10 0x4144f56a66c645aa0a8ccb427f234667a4f56b212c496a0a90ccc9696a828b591a6e22c7b56d0613a3aa8505b893e25ab51249d2f57715) (br 94 (k 3 4 0x1d445a0d2b0d69f) (br 93 (k 2 3 0x9d2d483) (br 92 (k 2 3 0x95ad4a5) (k 6 15 0x911164b49146891d6c8b41a56464ea256284a941a34f60f295c6448a5ca15887b2843da0d3ecd27466a94918b649489455331d59a4188aa66cdaa84b4b6419ed3f052764fac61d49f3da56b520ab7)))))) (k 7 14 0x20aa3232d50a19053a4a84653197ce445a7683276bb50daa2d4ab32582464890c9417365bd675ac8cdee473b1aa7724641e3c82a336513f4d59a4e9aaebacf2d51c542ae5e64a5aa1a3233622608c39068a92f3b5ad4703182669aa44496b554721))))
(br 109
(br 130 (k 4 7 0xc71764499e33db263c4525) (br 94 (k 5 8 0x23d314ac6fa0663c64a12ad37090a2d33275bec9) (br 146 (k 5 9 0x4844ccc94849fc65beb518e1032d05950d1f4687a3ea156b15) (br 138 (k 6 15 0x10211a97a6e8327c4c53d96a9a5554d6147d1950a9daec96a9a9ece56a27c7b33e324f5924eb7c6393a99) (k 5 7 0x8d5353d1be6498e4b5b226adf25a64c0d9f112aa95a6a88a7321)))))
(br 103 (k 6 11 0x9726ca189d445054db1c26c978798e6faa51742c20c8d8294a2428a83188a409ec6988a86835ac0cab) (br 85 (k 0 0 0x0) (br 91 (k 4 7 0xbd2849d11543d4632b54c117ac9) (k 8 15 0x1071508925e071113685a644e8631a56ac11252250a27d0b60a2c24b43428b550d824ca4c25a64a068c94f4d65f1522b25485115e897274c182a8c4b4854558e31d3a608a120daa0a986b1548592142c943d2e4adb2bd242106bd8aa1ed52d54625ac72a460c951911a42c549d3553622a4eb64c109d2062ac922a4599225d46bd81b7c12f968fa46a0b254284ea9a92c5532518639b2b546419cb51fc8328c6b638c9458b53053f15274419820591f46b90a3516549114fb55bebb))))))
(br 80
(br 89
(br 138
(br 111 (br 93 (k 5 12 0x499321fd022c4934e83b1f4931bd23528815ed3f46b1c4e91a5734cbd102a9a4620ee357) (br 79 (k 4 6 0x2dcd32d4972448d93755cf6cd) (br 72 (k 4 8 0x2d64dcdd5725cb7246c7232bd) (br 65 (k 4 9 0x9b92e5905c6f23645b1cbd19e63d4c8d91735) (br 177 (k 2 3 0x8d91739) (br 156 (k 7 15 0x25d3726c91acec706d124cd2758e26d19c396e2dece54cbd40e6f9b12e69a6e33ea6586ce9adfc25d574de06136cf9fa6a1306d8199b2afb79f9611dd3da997a4666a210cf8189699b9b6de7e18e5b25d234dea65ea6a3d17a4999e3548d2f4ea4b) (k 2 2 0x34cbd))))))) (k 7 15 0x28d1b14703264106cf22c89106b1668ea4648b4a84699e832453a2548d10b498eab54c8b5504a91165aa0a96a0d2325a919d5aac7063a6e7d6686f4e97a5a846d6ac725c7d3248d27d323daec20cc963932b72aa6482c9325ace54716e4c96a9f324bb9f8b75e8264ea2cce456d2f41a364c8eb471325aa7cbb9a85291a9909f5a93245b544cade06d3))
(br 130 (br 111 (k 7 15 0x10648a744a8fa4693a918961ec6b36d064e4a92d52209b9ca76aacf0cf9c899ce53a5aaaad512241a324493acd09d35499a32cd9cac41133366a7c292549350ecf44e9942da6d19638c7b39b65452d4ce6ebb) (k 6 13 0x25a33cb1519175b932c72a43d94663ad4236c74e8c75484e8e6812a56ad532463992bb236236d528d8e5db34db)) (k 8 14 0x25aa0c0c10f358893251b4c5d84d4ee5dddc3bd9c34a331767b7c232cf22eabaedbedb27a1bf2d12b5534e2246532c70a52d5351be5196f1969896a32df6daf42d546236cf2c48da57296f9034e48cc6c3dcb45d12aa3232245194b4834ad9e4d4954eb7e22cd06fa073d9bad24c49d4f433e7a98ce49f42e5a40c5ab7eaa18e8319a81a7e40cb53a8c74fd2d336568db3c968834e99ab119e19e831d53a5ad1d0b8cb54698cf42ccd96aaa0cf2c636cd19a294cd58a17390b5234d53359e1e56285cb63325)))
(br 130 (k 6 13 0x4bc0d17274a926c92916498932d532c727c4ba8c22292a14a363aecab09d2a515639b2b70852658e879b2db) (br 136 (k 6 13 0x1761772d81b3c466369ca661b53d4c4a94d65aaaa06c70cf9a952d30971b5354e93554af45a8d319e69ad48d9697b2516e33dbed5) (br 138 (br 94 (k 5 10 0x24a99b1c63a4ac940c8f2acd526681adc42c79519162dda6df) (br 99 (br 81 (k 4 7 0x933648ca7a359363b8b12dcda9d) (k 6 15 0xa69346d1f4428754fc87a9a4ca94da3ec942ed4d20d473250b1b26a3ecf492a343690a952741314f65aaa9fc8b5da061b536096a1e6d4090a3e906bb26d6a4689b4d53a4ab7c4e9264d94ab7)) (k 6 9 0x5aa7c95324bb09d37e06559365d952cf0ea4ea9a9e8d52349d5484acf49acb48d152d51169d2d606d3))) (k 5 9 0x19e6390b9689d4d69a4d67a92ad4859264f96e2d59ed52169493abd)))))
(br 77
(br 92
(br 94
(br 109 (k 4 13 0x96b1cea49c54891fd2143ca942c94699b28f) (br 91 (k 3 5 0x8ca0c10a893093ac9) (br 89 (k 3 7 0x1849d519aa479d4c9) (br 85 (k 0 0 0x0) (br 99 (k 5 11 0x3aa16c92172d08b3a9268d8ac9492c651724b1103ac546a2c85b464d64b88b6ca16a3) (k 5 15 0x27e27a150e54c948b0878a9853711d17057519aa6f0da289dc9712e325162a64a8f))))))
(br 106 (k 7 13 0x42cd94f42cd76449b285a342229f2cd766ca16b50fe24282a346d4b5b23652d1b5624f48d11b3919c838a8812cc5983622cb345c6645cb32588ccbd2119d17cda1c5991621d5281a3c9ea2a59b7d76d32dc1a64690721408c14a8791fcdf5991737c37a2f474ad52cf) (br 130 (br 103 (k 3 5 0xdb16e61494479bd17) (k 7 15 0x4c8875ac0c2745d4392e40aa48f9631711f88a4a08e9d3651f6091524d32c712d638ba4e91e58a8c455329f2ac4e96aaa9829593e64acc81966548b508d5292e8528d8ebb13310f329931547d174e89f4989d214616cadc4b48d8a84cd5787a569d4b4d947d823651f88a4adb)) (br 146 (k 7 14 0x1e46d3046398249a3425ac72a4b325b2147cb62046d234a9063cb4db6495646c850a304ee49846b1cc136cd38c8cf34c6d2a4c146622a50c73042158e485927525a618a85cd233a8c2c73061623e8d88742a22c722e54b4d7610ac730526b5) (br 150 (k 7 14 0x63a3e9cb4cab1664fa625499432c644fcf4c933253f5aaed549ca329eaaa64a746997664aaa5493a850c1aa8ca23cda1b53a4ca346f9314c9826c8bb699b636c9f2a55d9e9925749daa831e7a64aec54a6aa1ccc9312b6db6498aab0b88859c548f50d1f13588d553d948df2166cc451b0d96f8b323e233d90850d8e699826c9b5211766ccd632b5) (br 138 (k 8 15 0x585791564d1be5d9b66cad410adf28cb78793e95095556768f9264ed1f584da25555428aab1cd32ec87aaa6124d6b4d0934c95212721575352a54a0a346f3ab091f9cad4a93a89928cbb23f3927cda2dc4e5a667992994acf44850323cb36f9163786cb7c45b052a34cc14c86f8ea8db1c5db4cdb304305b6d924d6a8d04b8ea8794adf24cc128cb7638c74846fc0d1f698df678df098c3d6a69b05b62151f12b0313d535bedb485929d) (k 5 7 0x4f51f24c6faec4eb642ccdb3d95d4f6ca4fca44e926609b6275b319)))))))
(br 94 (k 6 13 0x1768f93a22abb324911dc5d9227f16a9f60846aec9f304912d49d4792d08f5d93ec12d49d6a89cc54c92449d51b4cb7) (k 8 15 0x1fc8b28c8d946bb37c21da6639be5dc54699b469992a92226f8c140c938aa546996e638c75d9229d0a92949f698b133d552949f6f8df5d96e13aa92458e6d8956488fa549d60c14232929d62a4e90b37c996388723247236888fa0fa5b6fb1d7647d0b34c9d608df25c9d34db664ad48296a1f495465230fe5893ad32dc4e8c72de2adf12a3eb3e7223f054641dc6f23c873a88725b4c54b3e8e46d170a91fcae67a6e0971140c3f43a2ed306f13b9faaf5b4ce2e49b7c2d5052da46c75d890e1d2337c6fb3e5606d58a5a8a912d308e2327910f1569aec4c9123c92a8c91ac10878a84721d7649ad53ed5)))
(br 74
(br 89
(br 111 (k 7 13 0x4193e44a75aa60c1431e73194952116a499192d6062d6221ecdb46e0acf17a6a91a2755527c913060ab10c74ceaa245199c8b74f9052d49116e9bb4ccd33c8cb1e064655555d67161aaadc6da773748cb55e85733cb724641b1d2715) (br 109 (k 4 6 0x13725e2ac123688b345ea3ed3) (br 105 (br 130 (k 4 7 0x63a665b45c3f9121fc915899f032734922f1f) (br 140 (k 5 9 0x2724d45b8aced5711b27e9badcc18a99a2dcc733cb16ac0c588a345c87354b741a92bd) (k 7 15 0x3553509d4cccf42d1f6a8cd9a96a2c51b3257b3d2246491f40c65aa9556151b44ada272aac0c4496abdb085ba37032f51f9ec5427264c0d6547c44af62aa6a6a6acc416abd16b038aca45ea3e244c94f42da248fa7b415564325))) (k 7 12 0x11b66a8c648a38296a55c0c2656a0d281c54b5495928886a96a6924d1119a589ab031925196e608b781927158c85b946a89829d15248982b11aaa896e51b3d1f1322658251c560a2d42de3e2dc8349c5646c7))))
(br 106 (k 4 7 0x1a6d92dc930b7495056989949b3c9f) (br 130 (k 6 13 0x8b1824c91ed30beb64932758e3f91ea327cab13a58a3e26a81a3ed38a99260adc6396e0ec6b1ec69235262068fadc8f6990f36556cf11b1fc8f6784e91ac12658e55887a064ea3ec131d3edb) (br 138 (br 109 (k 6 12 0x2361e5a93ac12325a93e2d4c94ca363250a60b1c8f046b049946d2647b3c46cc163b4c6c9525a8b522d32ab) (br 103 (k 5 8 0x20c6b16e60d2c9c9931b1928788fb4d6e7b42c5ba4a2d4758da4c8192e549b2ab) (br 111 (k 5 8 0xc723c9f07522499648fe6ca8c1ed1b1ad6e478bd4d546d3) (k 6 15 0x19c419929717a43d192948104b4586fa7a6692b2493518a33263628c934c8d324ca360b1c236a324d069f2ac9188192140eaa834e421a665e8d70f6983ab1c9d40d9223ed327d82b7)))) (k 6 8 0x31cdf29a9ec652907b67c442767a6c8b737c89908c92acdb88af46f9b2a511f24c67926b590a224857b25)))))
(br 71
(br 92 (br 109 (k 6 11 0x15614c9bcf489699921dc69966894f53b15103215a66cc6511157176a98d982306062eca93062a4561e33cbb2adb3050d955966bd) (k 8 15 0xfea916a2dc0c6c8b581aac12e43ad49d81a0c25c8740d6a8b88da4a88ad55224aa925e0a454a94eaec13292a36bb8a830e8745d055d91c7f16c832ae06b316a2962a468b71dc85a8daa4e8ae976b514ad519e8fc1437a6a4d4972de5a2ed218fc55661dc8b5244f60a4f62a35a1739274495159e8824493a82aec5d93b0f1052769e9ea0d5222a4197687a744ca34418b2454ea87a5aa5282978bb1d50f438874b6ceaba6e1d50f3bad413755d1f3db06bb33d322d48b54b560605ba8e85a94a33a92f4d4d5879928b1aa355164bcd542e3220d0f224c91d4fb4f0758a91285953255eb4c12b81a0cb3679766ca1613ad342d352c4d95e8819466ca16b521658c8c85976d343daa1765897b219289925c852344d49f81a7451966949626caf6320fe4fd6785a8c9f08381992cf0ae9b92e4193eb313e2756759aee2adf)) (br 111 (k 7 13 0x8908e27cb637c64830d55dc8c27576d312334e722d4d348d224f92334eae770b541491af8cf69d9c4b5232d529445059e93b4e4db0bd4b53b8aaeccf4ad298c83b9128cc5482de444d452998cdc5aa461aa66a075b19a6aa633d4a6321775b1b73d82c5c5e8bd245124e86693a5ece44b0ae82a456297) (br 109 (k 6 11 0x3ea2a4b4c934e4a8baf4a5274a911b0913ec55175e91582b0448505454fa448908fe34d55abd1c771195d92d4646f588bb44a5e4a2232155e2ecd) (br 105 (br 140 (k 6 15 0x8d8f6751fc5dd15ad8fe40d154ec8ba3a74324d5305412b90eb3a6e1f53217b474dd3a222bd414cd4baec92a2a22cb596ca44dcb74e956355326494acf1aa3493a5297a5ad25968bd4b62b0b) (k 7 15 0x4b5294844de069f84cb54a32dd1b226422765ec566a4865a57443ad49988a5251c972dd772d60b3d0972de2a94a224fe0a178992d4ca27cc93b88aa0abb42c7fb08bb325133107f0371fd2d554cacf27abb09f2ed9a27cbb42d7a899091f828894f53f112bd4b62b25)) (k 6 11 0xa38acfc969194c5258aaec3b8ae2d50e5bc6c8b9065b9562d47520c912744c93a27f47a6a228daeca38c88de1c832ae62485110668b8df052ad1303)))))
(br 92
(br 130
(br 109 (k 7 13 0x5048d52d85191ec28f1b14c5aa7d7610ebb1dda611b392958ea1a6424c9f3d89d2a59e44c444499e33da6639394b61f251259684d1769a1168fa7c931b28ab0aa5264a94691533cd947c2e9656a14399aaa4de3e9f34ccf08d3b8d6aaa4c35aed3ac113260a2ab3) (br 103 (k 6 9 0x14a5b9625589312e3ea0cbb4ec0c88a4a24d6e1ad82c7236638fe34d6e4b8b713d9c91d5646d76a911b3da2a5b881a2a44aa5aab3) (br 93 (k 5 11 0x40cb32ac9d2a411d1659a5c1069748ca52cd3a5a8c22952325d0a14c6b20c4ba1546c7) (br 91 (k 6 15 0x63a070f69a7427d3a9310a81a2ab10206d39c8f2499d49f4ad3b3d47c116408eb3943c83698549f50a15569a463c9d50f4ad3ad90d34e92622e9d4b5b28fb048ab24d5) (k 7 15 0xd90d69d4b4a90ce22c7d20506549929711b4ca222888511b8a94a9913a2b93e3591ac1498429826b458b127460962549ac289dc5291a4593a7f20c4199260a5da625c8a9624b5551f5b2a501e66a6b52a6241a461f48a9aca260a7546c70b1818a6ab0d30c740d331b4e8f60c78da069d5195213a8fb1d6a18e9d18eb514a8196aa31ee2a0c74e9d52b6093e649aab3)))))
(br 106
(k 8 15 0x8b1ac3f9dc438ee35af4a91b299c5c2a5152c4ea22a75234feb31322ae43a2e425a8872248b234b58184f519226228715c6f2656610eb35891154aec90a2e4c96a5895210341a1d3745c6b10358c838a8b56c92b859dd4614645c5488aed3e28ca526e9f11752916519324faec295a6b159b7c34d4a1b24191254b4d1659859b4d6236523464698cf1507d4c46b8ac3d46455334f926b70b581a2e58821e3644aecdf0b6308b536a656627295a349290a88aec89548990de35aa48d8ee81952b3498a524d6ecf)
(br 94
(br 109 (k 5 11 0x126a5234a92751142b1cab2cc8794a58a322751959952df) (br 111 (k 6 10 0x4e94a4fb1c2a58f032dc12341b663220c9f4b84edbd338784193e4bc2c9d64a8c21e2a58a16216833252e224a52a487a756ed313a8aa422668aa7672588b2b3) (br 89 (k 4 7 0x236454593f92e4ea8c45521294754493ab7) (br 91 (k 6 10 0x27491a4c8bc0c0b264a5c3a8fea32a487a74d224288ccc4b9527d494ae55492b245943c51a668fa0e5ed3) (br 85 (k 0 0 0x0) (br 79 (k 3 4 0x23287992a3) (br 81 (k 6 15 0x870b26f1fc7713963a6a838a8871de42d30ee3598f1925d2b13b5cd4b8aa56297154a6330f40c18e438ee7522a52a0da620d2ed9021cdf4f18f254ce2a4b89992ec785a06c9) (k 5 11 0x2164b906a5235a64e9528510a8190f929528da2c8ca2293))))))))
(br 146
(br 138 (k 7 12 0x24d4b214fd5d0f21646398281528811e4a5329532d24222aba31c5aa043d0765a549d459a423ba3e4984bb04df28d6a7d097968ee34841b1eae31cb78f9b418e592054a2d4df14ac7368448eea524c43cb152906c7614fa0a56d9f6422d5528507713e598eab56085490ebb25cd307f1dc9352b1d0a2ec7533cb34c85765a42a95be8d) (br 136 (k 5 9 0x69aee7a4492667cb4699933305acb58e2d59228c33d2d9e8ea44a95a721) (br 144 (br 70 (k 4 5 0x1be853042a4ea33d1f24e7ab5) (k 7 15 0x931ad1f2ca47c7724cb11620d21e6995444a3e3552cb46f96e1a660a965a1514654ab2cb41da69946f8d61beb50765a16b2dae9d46f9a6548df28d6a224a928c933a9748f8ee47d6a6d25a449628f8c13b8bb5a9267d051b251943d8e20cab6d95219ec925dbe608df33c771d56a85)) (k 4 9 0x33cd33046fa1e9ea5a679265758194a16b5))))
(br 138
(br 90 (br 81 (k 3 6 0x8751d6654b4cbb) (br 96 (k 6 10 0x12e43c0c0ee8d0ee9d4f8674dc8767b6c1dc7d27d2643c9f6db1cdf14a1fd56d307f24c873a93eb3) (br 111 (k 5 12 0xa542c4398e4c93abb1323f8c74e87f5dacc13a8342d3b638c63d8c75d9663ba7c97) (k 7 15 0x871dccf34c4c53a8ca5a9e8a3aa69fa6b3d28f5d8d94708196ce6d64b496a7b39b088ca7b39a684f70ea888196b1d1b12d5d8c24eb26ae21649b1cab06d2353d9cb3c6391643b4e86990db07521d8eb32ac59aec43b4d332f29a31c8725cab364c934ccf1dc64cc636156db1de5e85)))) (br 70 (k 6 10 0xf2369b2bc92d366c2df2326fa1424db66999e2983f90edb204a95d93e2edbec10c710adf5351b166c1ae8c70d2bcb7cda548a6b06429d) (br 66 (k 6 10 0x531ddb6639f45593431cfb190c72a4fa96cc418f5d535213e8815765b55206a98c71467718e60a2eba0a54e58f199a85b982c72ee426d9529d) (br 62 (k 6 13 0x2dc9781a3ed31dc9320654b646f96654b3c24d824c9be4fb6c2ed2e0b25192e4cce50f69b1c2cd0b106a346d8e34c795b95212e8db1d7631dbe2ec8316eb32a59e46db62ec9da3e5db4d829d) (k 8 15 0x4855d1762c93e879924d1569ca324f9921339907130503c123294d76aa2a67b2d0db2cf3a1be5b94d22b1ccf1a6c136eba23291a1ec736c2de99a3976d3304a7a33399a8c736cd32dcc1909529d1219e90f3666a548df2c3352a65a4ed7527681e75651a66f96e60a73350b76399e69983212a53a65161464ae9533d96919818ee2de3e0df41b1cdb146418df5db4c5b9328fa7e37db6139125bf9d2fa96a660690b253a6c9b42a53d5565a0e86c95260b4cc92689c9333d074da37c458fe43b4c46d32519be831b6790c7459329f9b690b253a75)))))
(br 140 (k 6 10 0x1651349d0df4453a5946fd071acf21f290d34eb64598dfb28c712ebb24c60b3e5236db2486172d2521be90c2c9aca65b4d166a1a624088db3cd3364c7aea421beb4947031a667c6cd94866b3d) (k 8 15 0x264a34eabb392bb1b53429e95a747d536aa9b92b4c69711222257556a531586ba47e9b2931a879393250f3b9213286cc46561b2df5345959e36db285c46aa067c46ab516356524c9d2aa90c2c88b670a37c6cae632a9f119492924cd933ec32d1534eca5cd532a6a7212d67c0cc93641ee6ad32aa698b34fd434c46733e5ac788841aec31c774c93ab317664a7c976f88da5b1155d4d50d394bc4e93e4bb7e5213a85b4cc92ed473d)))))))
(br 140
(br 111
(br 148 (k 5 8 0x1352ae36eab152766d8db4193f2d19a5b98263c6c8daec9aa4b2b) (br 103 (k 6 11 0x959769d13a51aaa95a441a6468f281a459a6a8654eac44b5156aa64a1a7e958932749120d2b638911648e2348324448a652b3ba6eb5) (br 138 (br 93 (k 4 7 0x9faf52d4ec9f86eaed5c49d9c5a93a59d26c7) (br 99 (k 3 4 0x2d4cd24483) (k 7 15 0x36d573461bf7258ac29a89d334ca55d674dcb3392429a9b68319a60a444f8b1234992c89d41922614db4853532ea44d50648abe9b8992448e2bb0e4e49120d6f9b10648abe40d2e2b939c393927eae082bd5be3427d9a28c8b6989f28c8b6a9024493213ecd354bd4e89f28c9d2650633505275237129e34d5f20ece334bdab96f55))) (k 6 9 0xe23aa6acd2344fb550511b4191b9c93b46d3e488cd329129d29a9e93b55d5b8bace2649128c9d2c505638b54166ebb))))
(br 109 (k 5 12 0x22a971dc873e8c28ba0a2f49334d0b5ab0433e37110bb24d115a94a99) (br 103 (k 7 15 0x147472de36cd12b8dda44459a2071b26b115aa4b5d081a8cb782a4a1624c976519064ec0cd36a85966ce422ea346cb76689910ea35a8d33345da245d995ab2d15553487234a524c9e96231d6a69965aa968b7668d314a41a5a49b364a1326691a49b54b73292544c8463a6e5b91b1eca32de062768db1d372d91b0da3e93a43956d33b8d528cb7b286ac6c7b2dd260fa9928c63b1ab8b54b71965b15) (br 93 (k 7 14 0x25a8896a8aa0a4883f5288da7ca55ea1c2f54a3047b4f93a9b97c439bc889620f69f20c8922daa609fc9709d1f62a9294a818a58d8929c489889119790320c6f48c24d9b3785893293275071b4bdaa294cd274919064b90e7d22546c7) (br 91 (k 5 8 0xd32f5053549c93e648c963c5460a4c669aa82881b4c938aac445da69294a22d7b29) (br 99 (k 6 14 0x14a66ac42d4b12645d55c718a9829316a66c2c2168aa747d2c532609469109d1fd6a668969123ea741f53a9313916d27156a89d236cd51a528323685a5e94cacc9) (k 7 15 0x4cc0c6ac8451c576dd3eabc6c9713b519554e4876a9322ad3b17b1b1aaae93303a389097a3693a96b56ca13e449164394ad51ec99adac40b697a7ca56a9325188d9463da7ceec387f9b9032941591635956bd4392f1522e5aa2a8185ad1e37291826a8d55e8b54965a2f62b0b)))))))
(br 146
(k 8 15 0xa92a7394a45bace25cab48cc96399e28f3f31da617a64d5d476d9dc2a7391c65a64a460e353a0cf4968b65ea3e2dc99304d56389734dbe6da24c2992a789c976a3aaac733cd33267e2aa91992c725a5ab7ea62d46fa34a56d994194a5699415a86564865335493265a57cc94b464e44699a9aa899968995545eb2722650a892ebb3265a3568349a7899624af97ad316eab3242ed522ae4baee9264cb67a18eb519eab32656282b52834f13355162b2a172d0b54c8d296a929ccf52b38896a3ed317667b3251c9f554bb69b343059ac92ad1508fadda66faf5132110b2eccf1c499994895853f698d52f4c13365a19f2d6f92daac446696a544235325a8a96a9471b63982305b631d5d5242449f589772d4fc1c65a9d9773916261d129eccda615527e9296ac4a4a22969b6cf054b1cca44aedbf05)
(br 152
(k 8 15 0xd348cc90713056a19e85ad6232d243351230bd69a4654cf52b90a3627b2196b55290a31c58e5a976648b519e8f9925dcb45dccda66086acf533272cf15117e7abb6fc1425d3726e96966721b66797a75aa8d516a5297b395550634cc136d3e648638751fc9f60ad4639a6a535496af6c221d5731cb72aa3a93e77179695645a92e55a0a69ce49c9ab471056392ebb147699576da7c5a879529aa5497a593267a13a5296a992ecdb33c6792e63b7cb720ac107d595a696b54c932c54698c133cbb6f84fb04bb20c2f53ea38df5db4c5eb6cc73262a34c96c14bd576224564289)
(br 158
(br 56
(k 7 15 0x18f2114a6ada5592654909fb4d238a97b394d41a4792662b2d3252917a6799266a6a5e549075ab110691e53a31d4a5a8b56a993052522d4d5324db82cac242d331cdb3262a948d5888d536ccf3260a89)
(br 50 (k 6 13 0xb737cc912133d6e48dbecd2d4485a65484993f215ab54bd16e6f8d32a5aa5a97b350b72262a6acb45bca46f96a5e9326a8d544c448883bb4dbe5b8b74459e2b2b0a9a6fa728ba645d2dd8e649ab05) (br 44 (k 6 13 0x2d49ca46a4932d511b1ecd59c87bac9524c8db33491b546faf51264c552919a225ab1122a6d9922a5156a8a91ec549b69922a6d9395fd8ea52d44e56ad5324fb05) (br 38 (k 7 15 0x996996ad523e294a947cbd699565a9931523e6a97aa48d348e2b390a3d05a65596a90cd4294cd3262a5a9ab2d4a4236df5a97a6a9131113a448991a667a249152879225aa648a31e491324d50c56b05) (br 32 (br 130 (k 4 8 0x152df44414b7f63992992dc3eb54b5) (br 136 (k 4 9 0x2d44dcf224ab2a490234b546a99289) (k 6 15 0x1d40c43f1dd1f69a4664c5451af4b524634d499096ad51aa8ace434cab2d5234193eaaa57350519bebb27d393262a6acb466a6b29))) (br 26 (k 6 14 0xd5011625aab52f4c922437d9a34daa5a97a64c5469a6e64a4648e2b390a9354bd8acd41e4992262b2d19a5aca46694a5a9aa354c944c4437d52449b62a4896794a649aa37ca33556b05) (k 8 15 0x34d37554a48c737d3f40d5237d6a08da4af2a92929d2d6a22ca81b1cdf20688b4d619cc14b0864d860a4bcdf326932d193290cdbca6a528a35a834de4996a8d5a4c841a77f1858e2ad6eaba8e0c33951c6da7cee1e55916ea9c8c543254a58452a6b4d6688a992b746d7a2069f97ad331d236aa5229535174db13a54b54c988816d4ad31524cb6cc91694e9528ab560a8919a6aa6a94a5a2d48fa225ad442d4d581a23394b60a0d2549ab798a85b8f66ac552916a64c16c214ab08bb154d52d1be8daf469a46d54a4994442ed528ac15121d)))))))
(k 5 11 0x37d03548df46d35668c94d4cda8846d224f992d32ecdf96c15290256dfa6d559b21)))))))))))))
(br 140
(br 89
(br 95
(br 138
(br 109 (k 4 10 0x236209d4bb24d6a4aa648f16ac1) (br 144 (k 5 11 0x46b04af1398f8a3ceeb64ef024eeca3b95e5eb4c698c123cb7498953355e5ec8c5e95f0b) (k 8 15 0x23669ce4c90b5264814994251aec699259c99218225d3751ad4ada6f4114244c973227ad54b49bb34a1a6eadad56d16b25c284c91a50b543ea944dd5b2c85a8f98eb5495022d4932bd3b15ed342d2b5323669a468593d4b4a52d4cd0c792ada2db3b5969e8f8cdadc6c8f91f9ea9ab699a96b4c5aaae8fc8c5089b31d6a6692b0ba9dc469a4a5195e146929d485b556abd0bbab86998ea5304b55791b18ed39681c479494ea5b91258b4d7b5d26e176d52dc5dce5579d88327d39a18aedb4956445aa831f62cd188f4a722b1d0c286ae2863eb297b5b8d891212a0ce44994257aee4735)))
(br 132
(br 88 (k 5 12 0x10516c285055694a96b4c4b55a9736c294da3c9762ed2ed515a6ab0452b1cbd) (br 103 (k 5 11 0x1772541414b2116d763688d26ce6d522ca306921c7724d5a42d4a46942cd1354e5179e872b5) (k 7 15 0x5348d2b5451a6608c76aa24bd14d55512cd4b46da873d0d34ad176aa8a9ea5a6115e15ecd3552d0fa66a5b1f44851d5a4694a66cec9ae0452d24959a66da5f2d25b1f3082951ad52da5191ab54b6ca334c934c47b6e7abb121182519772b6a847e42a4b5489304d35696a2257a2ab214ad5d6686998e896346a99a619685dc854931e7b0b)))
(br 141
(br 93 (br 146 (k 7 14 0x16755d9d60456d4d48ecf49167a48fd3b3272d1221390eab9474492e93abc6696a96a8493863943492beb7af19a334b550a769684dc849109c8755c9749d5fa329263aae55cc79d8a3acf93534cf968a52d47e31d434f0b7d1e5a2a62bd1d5e50963938a14b58f2b) (br 130 (k 4 6 0x11f444a11115a99a831429d97ca099b49) (k 7 15 0x51922cd02b491459d4355059b45117650a1a093335056a4caf2851128d9aa50699699a47c63a8493b682355a4c8f6519a43f1915693247a4d064451fadad42d67a66912614815c52b29b2115b90cf45a93da0cd549498a7a4d495ae5a4b46205949a762b48996a0c5a9c48faaf5b524d2256b588838a654920c9ed055ed5))) (k 7 14 0x29a9ab34c14b492a5a247b94ad352d59a164713058e930cda784589749b344bb56824c83259a6ad0499578835a88324505334891ad8e5047d265a71f1aa9694715a6aa5d9a25d4624acd578b3a4a7525d6a4b4b53558263c2c51ca590a8a9c8ad2f4a5488f24953542d1f25ad54158263ac49c925415223c9214d547122294eb390a1458e6c924a3e8de494e6ad4ad9a16f4f49d474ad4655d274ad6acf))
(br 144 (br 103 (k 5 11 0x12b48d0b61c1cc915696a8299a2de3e968cd4b4892d86aa64eed3) (br 133 (k 5 10 0x9751c61e9e8faced5b3e47f26d31a647d2ebb1aa5a99ac7) (br 88 (k 5 12 0x25a4ed2d47d5a4aa0a529551c4795ea46d30ad6aa4a3060a4694abb14ac7) (k 6 15 0x36cc702b5aa5a99a696998247e5a1aa66b4cc119a6aa3f2d2d905354cd3055e16c9bb34c795925414b5125568fa2db05b619a82abe46bb095ab4d52aecd31d769e93d919252d5b693)))) (br 105 (k 7 15 0x574bb16945d539d9428895345d76cd4a51f2c4c10bd354c14a56249d434dd9e45ca39579ed4c6096a52b6d7636d178f8c724a5acdd1f85cb4a1a1647caab3ca9aed4793d1436ca1525111366da772d67a3e3346094a6a99a8fcb57616a92a93375be1739) (k 6 13 0x256bb48c45d534b48f94696a532b0a395a5b455d94911f45a5b2b678cf4a6864a53d2f4282b7284d5458f2cf919252ecc785845b3cbcb1abb48d3d42e72cd))))))
(br 94 (br 109 (k 4 10 0x454fe36b7c1be439d47f3262a8594ea31beaf) (br 100 (k 3 4 0x4547d45d25) (k 6 15 0x2567923641a471529c08a209d43f8d5584ea55094310f46aa9b8d0ab551bea7a4b391262a11e8896e8b0fe41b7c6fa225bc5d3a0eb1547d0b2c4795a48a962c6d7485c849d2168fdc4dad3))) (br 106 (k 8 14 0x6d3aad44856b15043a56b581a0c858938194f30e8755d278daec2e8bb2251a09daed1b909d48912eb13684bac4a71913c91a8daed3d9689da7aada468daec4c9423cb3d6a2ed8227b034d5211072318d59c90a6cb14d6768daee2adf1438aa3e484756049ea9a2eda485a3e8acb4484eab53068e23e1d642b4d1c79216b5b8858c8423f219eada7516b2d306aa16a8acf41d5b54d4b44b61658976720a5309825acb4909624b5152d47e609b44b887529f576d3) (br 130 (k 6 12 0x8d1036798e2eda6b514d5ac8431cfa46c548894647cb16996e95897a9ac746d1123ca35d93e1771b2dd9e9d0bb4551a6998ec1) (br 138 (k 7 15 0x484df1be950836998e4f9921d4648ec64ac61b6995871b5950d6a6d15e4a8a3b4cc73249f2ecda49d744e4da4f97649d34408f228cd30eac933cc736cb436d6a31d0628d764f9f43f9be5d883554af2ed9e0754c91eb5648df1326fa54c163a3433ca74c91e5196e47ca140d554e4c92eda6264a32dd8ea511b6996e20d63555be46cdf28d76608df46d3914611aa148dbebb6393e9d) (k 7 14 0xcf31c36d764851b6784bc6d038f84fc6d0394851aecc919e6f98426f0b47da6678a3b3cc16f9d4678df3c9469d08f37ca35d8c13a93e64ca65a1770319e36d771b176a6c849f08749db64b90b2eda68198e176cf31dbe28eb2c6d5790cb67a25ad34851b37c075dad1d3d968df264a350a22bb24c33dbe60a9c3064231c978dc2c2ecc9574c18dca64ab5))))))
(br 86
(br 95
(br 109
(br 130 (k 5 6 0x2bd1f28a9091750d3d9cb4c47d76305129e8b53059f1b) (br 94 (k 4 5 0x24ad310f46e6a14e971b65ad9) (br 146 (k 6 10 0x15f3958d822bca11f56a2c4cf96c3c51e1f27057c2cbb4a58250d9f1b0c12d4afbc8b53056334eab21) (br 158 (k 4 5 0x19e4bc6ca28975aa42242b5515b32d) (br 150 (k 7 15 0xcf4a4c1931a9aed2158c8da5caf256b7a3685887b3c6d25d1bc18b53229bcc4cf25d5d53c3692e7d29ea653d4525ec6d916a8ba9e23d1b4994f2d6a6c11275754f46db3430c14c4cf5a8a4a436b4c93750eba51c974de9e4462ed3) (k 5 9 0x25cd32ec9ca9aa3a525da5f0f182a6c8426a525da8e6792f1b))))))
(br 93
(br 139 (k 5 8 0x6ac2456cf64b92b6095398a2c6a8c145ac622e96d31b284a4b23) (br 154 (k 5 10 0x43ca751c25d1622cc155d4d425259d851c97499068b8d8aba2e4721) (br 144 (br 54 (k 5 8 0x179574b54f5054948528a514b59692d6aa0a5e64a8b) (br 49 (k 5 9 0xd51d505494b53048518298b2641926859a63557942d3d416468b) (k 7 15 0x7521484c14b54f4a9c9437a3e6357984b54858c117c8964ca3cad31399060f6288ea2f96a970dc8749d2647cd924da61b249b54b5416468b0ce1b82fa63470dc49a5d164f29a9790922daa2160a34d9a59))) (k 4 9 0x871b287a12a749d4724e8324e3da4d23))))
(br 85 (k 5 9 0x11b2373528a8da172d11633e424852b91a1642d3ecd096cad234950545a1646ca342d3ec1) (br 133 (k 7 15 0x27245a5ad31794f4b1699930912d45a12aeb64668cd2bcc61b2a6a5c894c5062fe8da2c9749812f1b498c68bc993d9187718298a9c9762c6c983675185765a6aa4a9c99a672bc668dc4f97a57246336ce4c68e770996a99a96a4a9769c84a38d90ee53a8ec613e5ea8c6aa2e1f2b) (k 8 15 0x5ea9a4aede52d375be6a66b648ba6a1b267dad7529f4d90cf5291659a97a4852b22c7751d272f5b24844c52b2b67c6c2d6361ec41c6c8b25e334818da5a890f62590245912751ae4225a9ca1496c257a4b62e554a5131306d6486aa52d1c4ee428f9355ed6c484c24852d368bd48cf5621631b43c91a1f171168ba4abd94893116952629aa7c0f698983354f92ab51234d5ab1711b9094b8bcb4848561dab64247d54d179d84bd24831b5168daf5b212647946b516a990961be363d9354156a236aac864a4ca5421e772067624c95a587735c5d9ed3)))))
(br 105 (k 8 14 0x13b69c5564a6a97a13d1c4587b8197b5717a5717a97047a38ee8b86da2e476792e2747535833aae3b92f93988495054a90b2ed03210b56aa5a82c0c1bc7d6ca16bd24a82b6d1f4f21e2d505818cf15e7e3662e26db612e57b657a43c82c0cdb08b6c9be92af51f432522c4d94a50b96a9a16b2d9e85ac0d17255aa2531737d7a36c954d44ed9e58c84bd92cdc818db8d89536d170609b7414d6362ee9a97c852782881255172068b9b44c9368bad5aa2066dd3d179693945d2d25a6ca157b1f) (br 111 (k 7 13 0x55946d91b2db33cbb1b250d03989124b8db2ed036084bc2d29648db45c909626dc0d9f2d246679760dadb40d174854996cf4555b2364752165a27e91b653d4a46ca9c979aaf45a9929199e48d83250971b54640d365a976d5) (k 7 15 0x7b1029acf5212564f11e8da3e95a556a2d45aa74c1828b525c2d51741abdab032066c92aab1b28ba6c81829d9f035a881b3c89206829131f42d82224a51b4af14e57867a7ea6a37432373147d6b352360c2a72a71f4595e116a726c2d66283294ab51cb5b2db08123d0520b2b8188f2172b22f1f29c8f90353ad429d6b3d08d20d1e8d94f25183056daecb7))))
(br 83
(br 95 (br 109 (k 5 9 0x12f15484af424bb0a563953415764692a993640bb5ab665b11) (br 133 (br 94 (k 5 7 0x15e5a9064db548aa62334c74b91543d492fa8d11) (k 7 15 0x67ad491a944954a50daa918a1c3c91498cd4555623f5348d76284358a6a1b3546c709314366a8d8e77242848c133e1e3062a19cbb276418834c65a4c55f216aa2c52a7a23f216aa125962a951152d536459764452641a7c6ad245a92a43c52b1c8798ebb6a88fc852d43d9b2b)) (k 8 15 0x17b392569aa8aa5b54508d6a1b35054252709b4ed7a6acaf6053b908a11f59753d8f150bad2c5e92b6349db235457af5172559a63cf48ba4ecf4a4939279598211591a65113058e2f61eab0b5b1aa624e338f220c7396d4c20d336306b668996aa8d8e07b22506c728c63958b1b544ba62a3445253049ca7660d2e2e235311f53d22a14984c7cd96a94692b1c6398292c5e4654ca9a0b494d58331c6a91a8296b2b1aa8309e9646b4547d2e4892d5aa45c753358323458c112129a5f531822b9332b1aa33582c19cd3ebb))) (br 109 (k 7 15 0x1767b2251ad94544b53125a9ea5e98c9db29089ea5b118193f2854356c1ee5b316f92d4864a07d81955b193d1f686df28d1f8a9030794388150b7d9eb50be08332546df079485beaf31e2a0bedf31caf42820cc98aa7adf31d120436f947152252b22a44a0db2bd0c740d32479b2a5) (k 7 14 0x92a0ac717a4f98210abd0d658c552324c95a8d8f0b1465a852af5058898210651ad4639924d52d3250657af5bf03091a5a95b657aab16a4e93e1214560a9937ca363aec146d95ea4a6aadc638ac91647a6a909399ea2a49982b50a3a5664ad4c78898305818b523556cf)))
(br 95
(br 109
(br 94
(k 5 12 0x4b956579263a96a454971d56251653253644bc448490b224936984492e8b1f50945db28f)
(br 130
(br 136 (k 4 5 0x24ed934c5da7a4b99f1b) (br 146 (k 3 4 0x56cc133d3d) (br 96 (br 70 (k 5 10 0x71a18e6a9b6448a4c4993e892871f33c24d72bb) (k 6 15 0x1771b48454e4223e9f2bc9924ccf4a8cb91e9f51c9926cab2eccf368ba18c26b653147ccf5a91f51cbb33d4b4d1b24a96a528bb368bb5d)) (k 5 10 0xa55dad23a92e2ecd3448b9176b53262a2e4751f4850bb3dad5696c8d323d9f1b))))
(br 90 (k 8 15 0xaa9c49509f22c935d92e9d9f4938eb430eaa116d2e65aaea8a4b69a2534d9282bc952c8233ed9c24ecf8b2c69cd0c4ac7e2a24d432852e24d1f2725d926d92bc21c67b38bb33c939398e4bcb45d99e49b2e3b98e4bcd4b3a9e95a866794257c94f71b0b94dc42e624b99f1b5865a1ec9d9538fc6c46abb7f25aaed862a23f1522b2da685fe2b1b31d09a193b142bb0d35da871f25aa1c2c2562a9aac65e50caf2aab925496a9aa192a6446d39b6b3a4c51f1f66a262aa8fb15ae82e8fa3789f1f50f245268590f67c569a11f50e9a46c568a24e87ac695cdc37875858971bdb27109f4999eb99688d50d4d4ed2d10a9d9f64ac129a3e8932ed2933e5a4b67a49e4b11) (br 150 (k 5 10 0x1f5090d38592e578b163863a43655d99e9e8bb176c743e2b25) (br 70 (k 5 9 0x1721d55e63a1ec11ec990972ecaf286852864a47a7aa5) (k 7 15 0xc72ec5dabd3b284a2a4267a534d2125d212ae93b909f49091f3d13215e504459da642bd32bec255d5284aa656592887a12af1e48b244972ed1e15f5d2ecea2ecfa6c8425251b37b4aaba908952ed347510f5891f529f58223620535848994ad34a69b4a18ba2ecfb2506d2064b9d125a6e341759d5547d92db42947d31cbb46cc1b2b026cd750b15))))))
(br 133
(br 149 (k 7 12 0x42484d1d8721c365093b90f632125b54d215aa4856a5e94d51539669b2354cd2d65ac70c727e122d466a8e8b27c91b1e42bb1aa668b5364cd3b8bd3350e326b19167b16749d0c6aa5a6697aa36384ab34d52f66f0f) (br 94 (br 132 (k 5 10 0x6996a6ca3c18e669f495ae93da4a426ca8ca4a42d5) (br 90 (k 6 15 0x24c51815c67a390e4952fb3a95231b4ea90b4c508ea21a464bb54c714346c978f3215762a368594bb64284976a91eb1) (k 6 14 0x14359db2d528d3d34ccd0772543a9b2669f54688852b4caf47d748d851a1e58c85496a8d59e9113559b4f09311249a525297258b4d0a889aa0a19a66b8a92e91b1d460a135a8cd5214896695f25))) (br 164 (k 5 8 0x1395754d4f4aac844ed39a6afa9e90963b5450e4b2d) (br 79 (k 6 10 0x4e5090aea14a152c5450cdbd9e4a84cb41ed2654c935dad417e9a8aad2266b6cd28a8f9b218b5fd6a52c6d2f968c13352d928a320cd31dc933662b21) (br 74 (k 6 9 0x276b29b2aec5443d3d49ad449b34d50938a94a6a99a354b5494cd578a3514a6b051b29abe99aa2a12d56c8d52d63f21) (k 8 15 0x11b3045ac545ac942d4995ad094969a4965a29e92aee7ad5242ae887a72489766d20457a235d4864a30ea9d756d2e440963b3aaa5095d1135324cb1a1c965a2baa1a648fd04b6c2449a463b099a1a225f1679da5e1f4af284532eea691893a1c9449d6d9a1225c9423052d2ca4c11f3d92e53a992549a46bb5a89b0a1c9526495470f4e409721ea6919c56a848be92aedaac72aa0e249972b512f5ac865a4852da28b51395359b219e85dad425ccf5ac864a2649d92614c9348d76b50a3305255ac862a43c5099cbb29aa287725cc79d8a326eca106aaa7a592ab319689328d2357c85aa8b))))))
(br 93
(br 99 (br 145 (k 5 9 0xa127628d43155bc6a972d91472911ba49259d9b250d6d2b12f849b31f) (br 149 (k 6 10 0x355110cd4c93655a0c46e4a888e211f52c6daa44896b5505988d5334b91065cad4994444ed81526b7253da4c48593a69b298a52a3) (k 8 15 0xa6a2a4b49333569356cf3b62c889428f95da789b1064db1698c851f45e779322a4d7277b17961d71425491275d212a38da9ebde0c3549928e2a4b5454867a8f94f24aa794cdd8894da4c834c414cd90b24da4c838a8d5366637f149298b541c7e375323e2536762d1f23eb3d36360835a9ab1bb4d8c54e4a54c739789320d476a86ca3e55565250894287d224f6494cd3891f365536aa4c21527830fa8f8b250d8c2e4b53343eb5ed54c52624d638f9b24307b2151f5a99a2c48922c972349b6aa0e375b22a8f89358c33a0d496a94653e5e8885749a389739360c47d6729d4c25c9b5a99a8314f669496aa8e374b))) (br 79 (br 149 (k 6 9 0x5ad7f18292d8d2f60c93a2e1b50e338c1a48ae7319a8296a0e2b1c9e363da4c988a52374d22ec154d31a3a52a3) (k 8 15 0x25a87ad4519a74f1aa9cc25250a36aa229298298ab71721e6989daaf152772d43e6b5326a9693b49d2d6aa0b4912f22525a9835d8ce658d262cf6362d462652516a9699a4cb54a688966b0449a95a721137b189bb54a5699371aa52869cdd9b3b9aa9228d113055b8bd2c15c3725d263986c99d5b21c5a94b4725da65182fa929295763c7b54eb6d32cec590c69c7d630ae439cc2b86e62d1f4ba4cab91e98acea39aa4f1b)) (k 7 13 0x4251b21e87126b1a3f2710649d1c3e9253251a9ea5a14a994962a157a78a52661292d344ca1292cb53d6a91b4ad231f451b644c8fad35a86d2347d1266c90ab50d34386e264b121c91d5cce24d3d2d4b193835a352e26cfad50854c926246992248d57895d8d2355b3517210d38888d2126ca962d4af26da68fcb53d6aa4a21e84b54a3444c14954a485098289191a44abcd32859b17)))
(br 105
(br 94
(k 8 15 0x8ba4a892369c9235aa2e3552d4f6131f1aa25471284834f892a0d8b1426d2bcea2761c636b52760ea712863725143092b88b0eb25424d631c8b24a7d1bc3ecd52124a8d96f5d08da4a6d4fa8a4198f0944c5413ed546c4f92249adc3e88b41a92a3a78a3116b7446ba53d5d3795e1354492a2cb551b09f8aa46a32bc214594f922b743e121367d24c952048d90c5f04b4f916499366d48d6a0fabba5d3148e2ed903cc558548d299296b5549714784a5a9ea252304b943253cc55aab1)
(br 99 (k 7 14 0x1290a52e4a13669a284b13667a968a33688793ea53e87d11243d62a542c544f90644a5a27c8313e8790689304a18a8449069cc54799e8a3a4a7d4552d242a2a2a96cf5622c4812241f53e951829726c4aa5aa32bc8ba85b2d50fa58a7a2c46b8a8972bd232aa97ac491304b96cc145284eeb67b1b4a548e7a20c912c52d8fa524ed1b554a54a49287e8da4e2ab5) (br 139 (k 6 11 0x4f5250d94f4cf4a51f52d6b2d2da2f6a5b3cd947e5a23f214b48914b25d239c93ed99eb54679274267a8fc14a3922368ee8792d8fa52cd) (br 79 (br 164 (k 4 8 0x415091aa82ac5291095ad4122c7d285aad9) (br 169 (k 5 7 0x13d2ca9695b61e76276931de431512f55d1b90c7c1b56a20c85458fad9) (br 174 (k 3 5 0x90c5529364cd) (k 7 15 0x11b11b16a52982939d91bc096db290996893508a31426d43d13154a49ea5ab10d52c4a184916a0a0a14b1beda6d5aa7a96b64414cd2263e126449633b8a9153048922a950fb056c85a99a9cc7c9ca0ac0b663721)))) (br 74 (k 8 15 0x90d2c2feabcd636ada76772128788fcec48c8e42dba2c1274d3353d9cac648a1f8f06d486da455251aa8aa5f35a688aa4b219e8cf66dc433cd93e93524529a691547d2966dec0eb1533cd93e86aa4a8ac867a4951536497cd69a47d290f6cf66d9c67a528a90a4a55e415b35d16352d575168e48866c554d574b136672aa9472c4aeb661e276cb95f1551c9db3c6ab64aaa8f1f90d4c8293d6a852942cf4a59b49) (k 6 11 0xcf2c49e8da968fa4b47d16b3d40b552527292a9a264fa36c545b56b050b6c7d2d67912a509da5a8f926b54c946cd))))))
(br 141 (br 81 (k 7 14 0xa6a46cd2d4bd1238294d48d319095352521a2a7a9aa5a07ba6cd56926b3148d6a23c7b18f23668b54257ad912642676b29b228647d1cb7093bcabb674f85aa4b535757a1234712ac927c1ad2951e9ea0b6450d834f8c89c54d48a4d8f1519a88982499b21ad3162da316e8b9094f19a849b32769d210cd354b5338cd2d4c14a90290d1e56cf) (br 77 (br 99 (k 5 8 0x5e83b224bd52a4c13fad13ea549c5460d2691ca430a12d9) (br 87 (k 3 3 0x22d210cf2b) (k 6 15 0x85b59235a833a7c5b22cbd17b0916b795066a246bd4169211223c799899f5348e4217ab719f4795b649709316e734fa1e21e5613e9390a46c1))) (k 5 8 0x22a828854257ac727a8a90546a5a5eb644fa6a6394ac12863da2a1ae462346949849cad9ecd))) (br 145 (br 77 (k 4 8 0x571adb24d512364894f6428499ea3) (k 6 15 0x364c117b2724a609b2c72425a97a9a9214acbd2bcc755d4b51527b793b1392452635c8435926bd0ae9c926c78a89398e21dbc57057af5176c9ac8924e7a2af21525174ad9e26b154ae52a3)) (k 5 10 0x3341b49582a5a66b65254a4b103d91a94b34d945a1e528a54152acf)))))))
(br 143
(br 94 (k 5 8 0x6a96e2dc8545b4d0326a6aa226dc5c45d6e88b1c97a236b) (br 106 (k 6 12 0x2bd070326c137035ab0e9aa8240c4b8ea479f4994a89b8bb4c50517699264dadc4c9364b4da53cb54d50240e564b46d8baec9f) (k 8 15 0x639b26099e69c6c34e3697983210cf36cb1a8f3d8d9830304eb4d2b9796e106c734c31d06b1a8669b643a97669b063613a9aa7b1b50c4ac9f2ed3ab6b06062d6a0a7a4aad4c14864f051a69a85292e98b1cc9364d30eecf8d8bb23694b1cd3428d3478c725e5e34c699d49f60cb4699562d4ab324d92bcc18196e5d93e1929c96741b4c9c9064fcd52309d4c8fa1c4853056b031358da5ebb6384e9825b89d9cb4c2d6725bc0e4228e27f0e3bc6d432a6a1cbc4f936c113d9793d53636534bb1f53560d05b640cc12dc8193ebb2066dc86d715)))
(br 149
(br 106 (k 5 9 0xb3a8e4dc2c81a3649936cf31a468fa21d168ba064faecb7) (br 130 (k 5 8 0x206d90c181936cf10324b212d4d963aec67962b719ead8a09466f2d5171f5b2db) (br 94 (k 4 6 0xdb0df6c84398edf85cb485a5325) (k 6 15 0xcf4e4d943d03052942469265595e51d374db6db2648a523c9b5d881d651752cdb4859e106cf42d8f2d0c785a526499e4a582242cf2430b4a56b25))))
(br 155
(br 103 (k 5 10 0x4851569a054348cab13569a550b1761be835aa0adb) (br 111 (k 6 14 0x136952c4a38aa7a968b691a96a7b15146d96ac0c23da628d06bd06c992958196aab0d92c51e03aa3c838aa62572c5465084793e57947154f4b14a82fb64d32bcab26d6adb10664c8c4f93abb) (br 93 (k 4 8 0x6d4b5aa60a230345c8891edb) (br 91 (k 5 10 0x40e2a6ca52830d941a3c8adfd711032f62a94c3cc9) (k 7 15 0x9b28c7d4ac550b0fad921621e3e9369ab052f215116c906b522228e8d535830516ac909b8ba4a57af4a3a9aada7a858c103aa3c773e96adb13a60c8450673038a89491542d6a58b6d3545e4a4849ea5b03137176a8d55742f75d20d39324aea730f8a8b196a43252226ac5d7ad3)))))
(br 161
(br 71
(br 109 (k 5 12 0x699b2608d9304af28d2a46c5428dbe0af3a927156982b8d63a94641b7d4f1f5b2bd41460a4b17) (br 103 (k 5 12 0x1a61e51633c0c4b04ea5a6781d1c09d6f96f15414d54b421d2d51d275ad56068345cc9) (br 91 (k 3 4 0xd94a48ac3cc9) (br 105 (br 129 (k 4 7 0x4b4bd365154a50f12667) (k 5 15 0x1be1534ed355195f1548ceabd22a8917a9308b5eb6529524454935e9b287a533f)) (k 5 11 0x4fc2acb525c9b28e2a28c9b27c836a9830309aa5ad9305565a9371b22f23)))))
(br 59
(br 65 (br 99 (k 5 11 0x9aaba4aa752d1b4852342dd166faf52519e1ed26b5) (k 6 15 0x42c24c97819165ea2e2b9bed327caf2ac15da649adc35505818df26d0f48e2ecf13e27c896f99edb)) (k 5 10 0x17a8b9b65b99e7519f47085a5ec78aa4a5ec3c6f9b694a1667b249f))
(br 53
(k 6 14 0x13e648ea4288198e6da550636c41b1d1b150c943c8334d0b6393e9d1163ead68b851a168520e4a0fa6ca2ed324c9b2ad235b82db4cc76f9b6bd0874193e8b96e22e8367b54409b65b99f05)
(br 47
(k 7 14 0x1b65198f4724c6d9a65b99e751128599ec9125639566999f0f27c40d5b6993e454d92c56e558819a692d6cb5638adaded9224b16d8c727cb737c44962db48cae2b68db1cab11b215b244962dba392626cab36d23678db33e1683)
(br 41
(br 65 (br 133 (k 3 4 0x28edb2accf) (k 6 15 0x21ab625cae338de275bed32069f2bcab2b62ba46b71b24552d4e96ac71b2116d94f98e44962db09d2f58e5796e559aa93099819039d9260b12652e5bc0d164da2e639b655a46cf)) (k 6 10 0x8793e64b1cab2dc42cb14a90b4e9aadf22a609b25894715caf3a89d225928782b9d50fadb4c829aacf))
(br 35 (br 109 (k 4 6 0x21c852ac6ca7cc72066c83a98eb545dbe9b) (br 99 (k 5 8 0x33c455062c61e25592d348c6786fa562a5ec0d0b) (k 6 15 0x579370342d230834b5b25e962ab1be4b84c9164ba6c5712e558aedf19caf81a7e37d7a4a4d98bb4c34e2a6c9622b92655936b704c96e6aa0b034189b48e2ecf))) (br 29 (k 6 11 0x4f9921b52a46c546998eb5414d522ebd0933658e5596e6d9be8599f4f0bd45d2e338de578d915c94a2e8942dbe16a82c0d4945d9e28cdf33c37db29f6d8d90da5e91b1522b254b467ad58e83) (br 17 (br 65 (br 179 (k 5 13 0x13663a765b916d316e49936cf37cab13e225be37d9edb16e6d9bf1b48c364d54399f0b) (k 5 15 0x46cab10adb48d0b0c76993e5b95e40dbe45d9e498575195651c9333db636cab24e3691a177f)) (k 6 13 0x9cb4d1b40cb736cdf0a096a8745d55699be5b99e752ce8b98e5b9be8da1667c3c5a93a8599ec916e9f)) (k 8 15 0x4f992a55ad2913e879936713e3a992291b667d3c8917a2ae94b4d0e8b92e4f8b5265176396e12a9693b1513b35494d56f99e40cbd45c24e2a6cb1cab2dc6ab06df36d0b33e9e3516a5798e5596e6f9b667a84819165ea2e378818ce8ba6dbe40d0b4f88bb4d7f42ca15790b5581a90c5724d6e0ab6fa225b92d6aa0b0313a4da47176790b224ab24c6c94785912df0df1edb29f1326fb3db64e43e89937d3a4697b150df5ecb52513a67ad58e83)))))))))
(br 77
(br 179
(br 173 (k 6 13 0x36c3058e305b65b841a1f0313ad36fc551708d8a90b2ed6b251b2609925d93e5596e679b68bc1490a068b93ed51219296e63a2ebd) (br 192 (k 5 14 0x2658f1b4ed4b1b251c0d232ac63aecb742c283153560685b7cdb2466da16cf) (k 6 15 0x5e9473658f1b28eb7a2e34e1f5307523da73b2366091e63947032e323192ab22e408a363aecb742c27e87c54d581a16df24685b3c5ea0adb)))
(br 185
(br 167 (br 192 (k 4 7 0x40d2336d0b20a6a97a6b1b68f22e6d97aa1) (k 5 15 0x12a43d2563a2ed32230348cab42c63aec51e0685b7cb718e8bb3c5aa0adb0debd)) (k 6 10 0x2ed0f1bea58db9f9238192587d54929be8b9ac4f8ea9d84eb7d1b8aa2e829aa5ecc46a93e6da4a8b97aa1))
(br 191 (k 7 14 0x81a96d3126b7c6d2322e4958ebb42cab0bb9098e8bb3cb7236354b581a16df17a82b6c8a9b667ad234cb733cdb478db40d4b42eaa2ecb737cdb33d4291e045d8c72dc69b7c6f91edb8a8cf36d178285da95052d4a15564a4850327d176a92531d172dd7b5b) (br 197 (br 167 (br 192 (k 5 10 0x34cab52d0336d2342c8d9b685a06919ac4693a9697aa11a65d99e4f9b68b96e8f) (k 6 15 0xc79da2e87b4c6324c34e76eda8c45da65b99f532ac2f5a651c6c9e93e51976558d56fc0c6c96267b6c67c2d23)) (k 6 12 0xdb12f3058e5b92f6d89fa370334dbf1545c8a9424788f5ac944198e4f9765596e679b70524281a2e4fb549296e63a2ebd)) (br 209 (k 7 14 0xbd20a929aa5ed5445d3a5e86f96f1522f05494d52f6aa4717a2dccf34cdf496aa772d69796e6f8d52f51750ebc6c92340eaa264df45f5e6b10f6995637e0640e46858bd6d91519ed51b7052f5422ab15274d5414bd35d3c37cd336e2a829aa5e84e91b1522a40cb44b6428b93ed51b6bd4169f31) (br 167 (k 7 13 0x13b5ac4ed172f5a75320a5eb6c5d9be6dc0d0b207230bd6996e45d9e6da3c43da65da2e5b9b66f84cb4cab36c6fc0d0b48eaa6b22a36d6a36e0a45cb733daa2dcdb5ea844f481a748d8aa9a96896c851727daa34cab2dcdb5ea0b31) (k 6 15 0x354bd069b7cb78a96b45e0a928d35b54d6a8b75e91c37cb78aa0a9288d6a97a5f24645e067715543cc9699765b99e6fa3ca99a681a466b16a6aa4a40d358a97aa117631cb736cdf8aa0a6a97b31)))))))
(br 109 (k 3 4 0x1be69af46c98305) (k 7 15 0x1070321ea5a7664a46a31b26096aab09d3b8c64097a4d48b272bd21d4609d43a4d061fc6b24d2940cce126675584c9023da0d2e42d2964b4c9eace5592669a368b93b45d2346d0b3a93945cdf2ad0b48d0634cab0cedf46e8e37d1764b3c5a90a468cf819164ea2e4faec4850f32487a5292af5a6b7)))))))))))
(br 138
(br 109
(br 94 (k 4 8 0x912d4d307520c4ace4c992a1442c6c92a2e8f) (br 130 (k 5 8 0xb9223314f49689eaecc988ccc3262247a8f3b14d1f6aa9ed0c649731b) (br 90 (k 7 13 0x494b9254914e48d8aa9ed2f27cb11768d928bb20c6133c935c86711a8327d2a9924a245552ee7a2e8712551a13e53926bb2449092b553ec4484a72388a93e8bb1771b444c6c944b64b39103555c84fc94b94e46d4aa1427c914a87d9288d1d52d1f572c1) (br 70 (k 6 11 0x1a68f304851b234cb32dabeded179c88f418c74f8d931c92a128ba9ac1a383695245906c764a5491) (br 66 (k 4 8 0xc1326aa951f4254fab924a6d2a63e9732d) (br 62 (k 5 9 0xbb368bb33d523caaa9923c24d76c111e4caaa8898295) (br 150 (k 4 6 0x2aea9a8699c948b94eb9) (k 7 15 0x12b2f12b1b133251a65da3c649723995257c4454976752824c65ea184ce7a84a54892e6364e4bb929b45283056723d11aa888d56a69aa54712e42a4c94aa43252684ca233d12b252e86c926952245dc94db4d))))))))
(br 141 (k 7 15 0x2db3d1712ee82649a6cd8d5326fa59cc9b9abf251275d993310b949531cc8b94c525409524c5925a52f68d2d29e5aa1292b4d839c8a9a54a924b99a3854e4a50aed614c70a4b4c951ef62a6419414ab233d095665792a4c132559a9c94528add4d7731b8b1c5289897292a66d3a9af43354d2f6b6c8ada5b5a3273335e5415c85456a99c145a97b6928eb8d067a57d412f66335) (br 105 (br 139 (k 6 11 0x1768d1b492cb4a785995ebba9ac691911354b9306979314b3da47a70a14968a0c72be72994a9834310620c9f4b8a5d573eb7) (br 154 (k 5 11 0x9cd6d912553726ebb0beac27d2f52d9ca8e5dae44ed3e5dcf488a7731) (k 7 15 0x1690f64da7c8358d4712ebb24a49533aa88b52ec653e8ebd2724193ea399369d47556969189289f50d8288d5459a8747a9b1cbdb165d85ecc792a5e88e4e8ecfa4e5ecbb4e42735f5653759e4a5a67b479d94d4f58b1674bcb74de4a5367b3bb18a6a5f552ed472c64f97623e8e98ceeb629b551aa5bcf45b9826acc498a7a6ad3d41a58d54446d5349caaab72aa92cbe6721))) (k 7 15 0x1253045ccd412ac13558e08d5352a98b05091826ab34ada76af2125aaf4446a6609aac71825bab69dc5d3599acc2a68bc95552e6f624284c95394bec64d4494b990e9e4e4bc9b9554c53dab860cdd57c9a5f212a4929aa96a42c712d5ca7b3513d33622ab8b96a983179989eaaa98c85670b99993358daa60c5e962aeb3c94a124aaba9a266e29c9aac708f1ee4a2e53d6a983171aa9ecd646bb))))
(br 132
(br 146 (br 109 (k 6 12 0x112852aa5db04a132449d764fa725dca9155a6c2d2f4c846a5abb0dad32a50a0ced32bd1e2872d1f582a506394f054fa7264a54a3a7229d3e33cb35dad4bd) (br 144 (k 7 14 0x4dd5515e4b9169dab49f324a6a9231ebe64a6e4dc9b98f6b18e6773c9be4ccbcbe66bb1335da6c4cd76ab09f55d2fad976bd96e112ad27ca6dc5472b6a3982b12f6b9abe9baeccf9db4c5d91e4194552447d1c5cf273d12e63cbca4a7a56e8f7d6999213f635ccb331caf28ecf98ed35ee5a18e69d1c96d16ab0b0ad2ec9da0ca6d8d7317733af9922b4c92ed3b5254782a7b1b) (br 94 (k 3 5 0x25a34ccd31e4749) (k 7 15 0x245a655976a530485a8641ab4cd15799a161773342e5a2b4ababc97244bb9193382acc16eb315559b055a66a2c5396224d0559a542ed0b5deaa2ccd342e5a9f1a653676556b64e53b918cd0cdaaafa58ca782a5b4d48c96b06922aab9afa96b5450c14b5cc89ca449f3271e24696aec9f4e4c9c293b48c46a0a9699b49bd8a2a934d5b4a4cb6e2c7)))) (br 106 (k 7 12 0x22e90a34cd53469a5691a1655545415265894e18e5eb4d234ad0b12eb311163966bb448a72ccb1282aaa244ac14fb490a7578ce4b9225a9b225caf162aac844b692bd27717698612244b8c28b96ab30c24dd4959c8576ad) (k 8 15 0x85b4ca2b0429b4b6995659a172129242aa460a73172732b22e6385c69abec6c52c44b7a4aaa52430511a6d542deab8d4a92b30a4ac6d572934d50c95cbcb79e8c92a4cf22ebb236aac8448d764bd245d8bb52555908cf255524ecbb8bb4cab56c14a684aa8edb45e7a4855a2dcc1256ad96ad411756912a522e90ad459a567a2dcc1aa8b712fa4aaa96955a0ab48b966a18284cd2346d1267976b3364d194e58edaa48b5c2cb7aac844cb1e9acd08925cb3095699b254ab67a214a4a6e4294e52ab65abd)))
(br 130
(br 141 (br 146 (k 7 13 0xe655d675dc8433cb35d86d2cdb72d13e5688719d275daa459a6a54825d774d2ce42af0bb2c552ac890aed72b509128e4baecc9908ad27c93aecc96d9596758d5454d9ab0431289264c990ace2ce5bacc9fa48aca92892666a54b34122a5334b52a4b92846712e52a14d55d93d2e52d52562c7) (br 158 (k 5 9 0x1764b95f2d5140ecb95daa42e576b530ab49516046b2a69ac707d31aa8a54d51aa89a699ed9) (k 7 15 0x1b36d256505519ad6c6c9269526a1836909b5919a992a4ac9c6da2d52aad29a33cb3668cf6c89992e6aaec59b34a38a5356e2d344844a2267acca08ce9992ebb141a3945b8b4d5a514a699ed94ad244ad6351d0abc85adb490b64fa1e941444bac694125690a8eacd3511468af2a490a6ac119e4b982b55685da8eb1da4a7a879396941182c09b3351992c90263a6b2db08c729b2d29a67a6a96b6692b9))) (br 144 (br 109 (k 6 12 0x12512593a8e3bd6c56c7761e4a8f15792ccd3b16a5ca92aac4411a894b64a15264c953756889494e20935d9533349c5da4ed35cb0449a76c2ab69898288b1c60a92d9) (br 149 (k 4 8 0x13324ebdac62237731e66bb24c9b16a6098eb3) (br 105 (k 7 14 0x23428f573392e8b9579392f99aec1ec4b8cf2f13757a9decaba238b15749d475ddcc494b9525765b4d55271763147515313554d93af69794d58d8731c554ee63d5cc094aaaadd2f99d6c62d1249d763272524a99d352fb1833a62bdb2725305115368f3b) (k 7 15 0x429f48d4b64a5c9aa88aec15946a9a96c955513329d1224ad234952ad09f2a66621ae576c102cd1218242a26663ec9499916ad5db345cb6402691a6a94b252e583335da6c26649b04d924a88b1d76ab)))) (k 7 15 0x15abb2ad4351c50cac2a771bd9362af175cd764bd8ba388baeec6a18cf51d432edb62a45a8db96ab4b8a44cd32ec3aee56eaea998e8bd8c66d545cdb64b8c18baee665254336c56b1a9ea62aa97733a2b4c4d51799956222a196f3395896aa2c16d93d2568ad91552853d6d9534cd3b25711166c13558e4ad9a2ec9292a49533ad9259dcd453511496a6635555c6669d8b94f525a1b6c9d9b229b1da727)))
(br 144
(br 102
(br 146 (k 8 15 0x15358d734dc3588b2bd2d166638fcafa6e96d5caacbd7617696d5d3b2dd2733063ccd76ab0cf53576ad88ba6e93aec4696b6315fc9d1d399d9574be66d309f2b51251c9f4e5a64191634d2624d562728d644b518eab8c759d04c934d762b2bb58c2dd6655b26e615aac952b32accf31263932acaec67b265b1b14d69aee678d322c506726494f262725d9939368c8354d632ced35cc6153da3cb6364b55f176835cc569826aaced658cd329e5f0b) (br 158 (k 7 12 0x16652de4590aa2ad4a6aa8a2ac53494dca70d342d9e5292e33c9359a54529575dd4da4b52c48d32ed1b42e7234ed26c9c45d9a655ad20d264aed0b599f422c7d4cc998d91e2b499b582b5671bab8d34ad6e89) (k 7 15 0x2ccd342c0d9a0d17821666a5a52b968d33262ced697c2eaa165691a49918436b64e2283351a64be1755d49355344be162ce57553670aad0bb13356ace5e4796e534bbb58bbaba3689644a092f55d37a2885d14d55ad57aade42b54a57d41b29aa1774d52cd52aca6b4eaa22495d3d1729e8a4cd4b4ed454ac4acd9a0a971b2ad2b49)))
(br 94
(k 6 14 0x98b6d0b25c4f5454b42e72693a724b4a53693154c95175689709127d123a927252d51e25cb51b492a2e892eeadb656e0fa0daa2d6e4a8ba5ca3a72aacc4b36ab4c263254b497429aac7)
(br 106
(br 89 (k 6 12 0x4dcada729bcc549063df53dbc83ea5caf176c727f12264b14b54dac8c6a9ac1a497d1b53d9cc943c8da4b95e60a5445d1b5d858976d34b847a36bb5785d89934b4d6aad) (br 93 (k 6 15 0xa52aabca7a4fae42e65a1723a8c25acb5029e84f5b242a7cfb3125a1c44d1f6369e93334d1b4fc943ea4a6324abca922c89f5c89f3e9b4439a6ad2669dc5c536b65453d4b662c7) (br 133 (k 5 9 0x92a3696b1c1229cc954f4a8af2d58ed31a68318e9b) (br 149 (k 0 0 0x0) (k 6 15 0x4e4989554f52a5c95a295311b4c125d262aaad4c5252e4951445c9b45ca94c2359255dcadd552d3053d3a82694aaaab53d4b56217256a0425a364da559ed3)))))
(br 90
(br 146 (br 96 (k 4 7 0x4dd5527d2d2454d172ad) (br 99 (k 5 8 0x57d41262854441c5765892a992cb4d166a6cf4ac8fa549732d) (k 6 15 0xcf43d5c6725d6716652827cc2a8cc4b3222a55d84dcb345d3252aecd4c9c1cd647307b56976a3aa446eface8ad46eda9ece59e172a69eca8cc46d9164ab3ca5498b726562d3))) (k 6 14 0x5b4be9711a660ad339b68975b75250537ce93b5a70aad2534d236a6cc415b69ae6979662e53760ab5316daa636d29a6d548dcf4306da53a6e3051b5c8abb04b70fa9595a5cb531b9885cc6e7b2d))
(br 74
(k 5 13 0x166ad1265f48d2369daa6296b6a6d04264b958927734dd5556b4c24cb169abc88982c7)
(br 154
(k 6 14 0x36d4d46d85099224b94e4194911cc51be95b54e82aaab5a60db56b4d5e11ba0a6eaaab5826385f55b1b31d0b25)
(br 146
(br 99 (k 5 8 0x2a4c9524a4d546093b42d1b429f448a22429828d30a64a833d1522ad0b36d0ac29832d) (br 105 (br 70 (k 6 13 0x23cc10974c852266722cc4518c93448d28b93e458db25cb327c8b6083d99e8d87c448f698a6e93a2ebb17644d5cc9b0aa6cf5521323494ab31148b2a522ad) (br 62 (k 5 8 0x512b6a6d0454cb46312688aec60923550e63ca724b83f54982a5) (br 58 (k 6 10 0xcf1b425d9e54ab425b9325ba156b042f69dd057d5685ed3ba0ac6ad36a5b8501cd664f95260d0454982655555b5b) (br 54 (k 6 10 0x182a9504991e4b92cad2965d695b2ed2dbe87a2882c6fa992e4ca18dad8bba6d043d144989832d228b927d4aad) (br 86 (k 6 15 0xa0aaa96a25594e4b91a496a646d93e451550fd32149726511e3992e4fa9444a725c8d23294ac107b2dca526566228894e49945a4424499678995d84d4b4452bd12a9) (k 4 6 0x2dc1ea822a69a4d2e4549732d)))))) (k 7 12 0x15f19e8edb32426649aecaf49db653676558c98d893859371554b4c959cccab1532cc934ed764de662a755534c95053793b6c468a9ace82b9959969931b0a6c9d1b12ebb4b566b185cd052d49c2d5ac1)))
(k 6 14 0x14759c9705551629aec93999565994995a16525312e5338db04b1aaea5965556665b545a0a2ed323697a9a536aad9))))))))
(br 146 (k 5 9 0xd52f45497a625592ab49a294da8982304b533cad1b6bda5e9aa92bb99b4c54d67524c94de4ecd) (br 102 (k 4 7 0xbb149afa971b36433cb35095a6aa8b27) (br 106 (k 4 10 0x1172f4c799b4d2b2cd0b1a7272971b) (br 154 (k 5 15 0x2aea9d6d37568a95cae65e8ad2e676d331d6b270b56993d2f5b3331729e97b1b) (k 3 4 0x157332cd1b)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, false), (107, false), (131, false), (101, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4.main
