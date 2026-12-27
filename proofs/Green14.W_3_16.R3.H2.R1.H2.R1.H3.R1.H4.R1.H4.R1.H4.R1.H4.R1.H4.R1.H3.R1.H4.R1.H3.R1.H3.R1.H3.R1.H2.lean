import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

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
    ClosedState 113 238 (0x404000010000000000000000000000000000, 0x1207a4100000000000000000000000000) ∧
    ClosedState 113 238 (0x4080010800000000000000000000000000, 0x4001207a4100820000000000000000000000) ∧
    ClosedState 113 238 (0x4080010020000000000000000000000000, 0x4001207a4900820000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (k 0 0 0x0)
  · exact (br 105
(br 88
(br 131 (k 7 12 0x1892b4a918ebd8ee6f1f45063e9fc94638c70fb5345e9616e639aed65f5252fa92b05360fb5368d7b31e16544b955ccc327454d5293664697a2e26d5b2ae6609ab5a548d2a49aaf697091564d9334d4c726b1759d3fa58d932e1715) (br 146 (k 7 14 0x27eada6e98a2699d44948a92ab4912a56ca666c11492a66745152a49724a9592e55a4c4793057b210b1aa2c6c8d3315b0b26685cc53fa4885c8d315055148572216a8c8eb32d352c298932a9e4d879214a32dcbdac84ab2ca52f65228298a14cb28d855cc5425d63614a4a5f5b8f935616a29484dc8daf2ecaba5f5b99a2b09) (k 8 15 0x2baa7a667d424126bd28c8d152a5254fa18e3bccc4d9768ac5ca62ec5325c9f18e3692a54a34255495fcceb58a6351364f92c81a1f950f6299dcde2168fa52a2a5a8791f42d353ed3c4b48555535a4d043e95bb290a52aaa365299accc9bab6a0a6a94a6709abb044cc575e93e59c30ccca4a67411364b98e5dc241bd362f90e639f5824553d50533425464cd412a4954256f2f15996a1e8a9159793d2b6424ed2347c7d21e8aa6b7f2428a94ca2a7e87a2b611072f2a296a428aafe979868243d2f12a5ec8d158485ddaca5a6e9dc550f4262ecb)))
(br 133
(br 86 (k 8 17 0x4cca091656d49a79451d45ca934b6f955596661d5659285d9d46517aa559437eb6a4d143aacb2532c67212660c69722c9f32e432f11a3a94a378df41c675653d2e526494ee3d8fe1826f972934589ba963da5d1e266bd1b4772e5564bd031fd966b1315364a30682ae9be6ca96495411dc9f7e9312954d30445aec9f99c4c42a8a6c8931fc7b1265291a8b23c6ca7d82126fd2a4d940d212ad7241d2537d036489f514df40d9695) (br 84 (k 7 12 0x2ecbd095a784ec5495448cac126696ac23bc951118e6091e6ca8a63cd98ac1c47a0e88a4a31c9f364fa22e5a81a1412b3d1dd071868292b2c5065ea9a965edb713d531dc9f999332568a0b944a9575515251925c9d465a56421272353e06df) (k 8 17 0x891dc8f0fc9524c1f5195e890af46d22c951be47a0e2327d255834b22247cf526a536452b24cb0465827d32c8952b1c4aa4a2144be9e99a8254c8b6fa0e60a752e41d333f5114952624d2565ae44cd7a08b9488b136d2a4a32832bab9a9222ac18c9f4979032062289529b22324088545a06a523c935c84997a44d0aa54baec7ea6692a2241d1125a91a5e99b7c97d3d255e8bd4e94137c9d658df494fd23c9d5d8bb37d4b0da854cc24e6692bf492cb572176aebf51132db217a891b4295127d254d91969d64aac4a8a7a2ccb12da587597aa6df25e1d5be25583334957a365569f)))
(br 93
(br 84 (k 7 13 0x2233d26c305163993649ab46fa744b49d2967a5947d27475295259089d3c935295251d49d2150f53106438754d9221951221c9122488a5adf10e5cb0445936cb5289b0f2891950a53cdf10a5bccd3a1bc510cab4a5a448ea5ba2c9b56cbc244895288193565a94fa3a8895849b15d0a56d043e8df3069e1f46fa3cc13289323cdf4467a3048f448c148c8924d5a8d) (br 94 (k 8 13 0x3892230c8487293131e53d091365099e933424df4964230443294972750e106a5274f213b3d14a92c84790789ea9441adc9eab49d10d4c488ad4b90953d254d93a54d5b1bf234953b44e92112a52449d25c2154a4892544d2ead1115ecde9b9989d2448f26c9741cbc49883244491649e9e51952843d034cd830945d36465174e95c44813cde44cbc60912874f5364889b44d2e499561b32f24435b046c892512253d18244c4d5a8d) (br 78 (k 7 11 0x37d3309c6f1fb171822b57232e5247d3b8c87b44a2c2d972569968f88ca14438ea4696ecb459142d89ea328726cad2dd9632e3e4f11f5fd753f54f5ad170327a24d5a4551737e32ac8ad948b737cad448f281) (k 8 18 0x2c8729b1fa42a047125a8aca4428c288c6416e88a4a6d22c819093d4962a79049984b28c90224a8a2a8815a5297e91942a12ad10249844c834289a49a2c8152a247ea5a3f515948f244913225090928556a3420cb28c9295a519328e244815d02369166b252849125d2430556936910ab1d42152e3da34934587524cdad906c8f243a2d030ba3ca051a49a0a428a2a4a42a2682a2ca290a829128124d5a1f4710fab08594d9134855b4922b1912156ca54a5bb040b2389b48520c1b5119ea3287224242ad465962690a8b2baa7a83035291e10e8b205261268b1b4609194287e49a06a54b83b2344155a46a2c5693c9e8d9569647eae699a46631be56a0556b9))))
(br 138
(br 85 (k 6 12 0xdf1f4cb054ccd7a3b9332672f9da5a2de3e890bd47dfa4791f839be65a4a610b723cfd37c6d41d126b1722e51a11ab931c9d34a4c325fa5188b4246d5b996d9) (k 8 17 0x255094949d32464c1c468de4f92664b2c4690a3e83ed352f41d3a1124991e9d99622ccb4da34325331049f6c8ee1052665a0e950fa969269d5184a91e4daa529464478e23ea74519fd4ac10874e9211ecc925e7ea4a8720d8e2752a47845a748f32d074952624d2f1fa979be839269d4b897b052541ccb548851b449992950cb4387749a7425d0a4965a65926a551ae49d9924bc691f552224df24c7d1d53e53cc5abf4113d97ccd6b32c99c1d1737d3a3641dd3a47926b9172851355f5724fa55fa1f4651c48f2ba1f9027525a8f9ac5ca528c9fc22d0a35a254ab712f41ccb4cd1708b3599649a66df4e8c1494cb29707548891166fa2e9d23c932556e1fc2de666fa4a570b79990683cbd4a32cdf1fc4e91252d3d49cc43f895498ea551824856e255fad925d3ebd))
(br 108
(br 132 (k 6 15 0x4ab048f2b612abd4d8974591e3d857242c1498954f87b26c4da2c8f27d9224c4aa7d96ad31c4d47d255826598e42a8c246ad3f57a63996ab0915693e60946b7) (k 8 19 0x5693e5cb052f13e81bf50724288a264fd0f91a3e152aec853f43e5e27e919d4654165a7d20648d2f20b2d3edac15a51b24c72e4a93a9214bd2a8290a2972125f2d1530f40e9e4a49fa532147d2d43d0344f4641d1f56d0f40d13ca9194a494a3f4fc39214bc8ca635dbc92941d0f44d1913f54e1ea5a8b2f2269db2e3fcb6d68b08d24c755689328d294c5fa88a0e484a5a26fd0ab26d5a25cce3890a91cbd110224b94b8ae8b5693a5494b49c1d7a097b4ab69fa46a6ab5111459fab6a6bf45695251c1d926396f14493296485363b86f18c572351649ab429a7c56ae41848b4aa6a2aa8d8216c29b4b574a2aa43ca1512838da60a2ca594d6f332c28882d74954697074466627eb7254c931cb92f57726a4a8cac12669fa53077ea1f17))
(br 143
(br 78 (k 7 17 0x50414a54d053b4dd7560a5e08b8195297d056e4bd96153414f52983c8445a7681d143255a5c96efd25e5ba46ab8cb52d234be832d04d93f2f14c4dd5d824860e324ad304b97e8fda888b27c45a14b7aa4535bccca5a269d90799a5b17) (br 63 (k 6 10 0x459361ed3e26c8b27d920d64ac2490c9596ad1134b505485826395315c9f5ea9448c7340c85569926094ab71214b43d40d26659065b92eb9) (br 58 (k 5 10 0xb716e42aa44f8a9214655b936ad25acb31c5bb2481a5ab9) (br 53 (k 6 11 0x692355a971ec97aac52956b726c2f7414964215260ade129690991852d163ba2e6399c52d7a60c1c55ade665fe0693) (k 8 19 0x5cc81a8a55294f4549fa5c97a52a529e9e45047b9e975051fa29a5a818fa09345d2d7b56c5b94aada473b15a2790a5496eab16c9b9983e94a42ac2b724282b052f0a590c1e8252cfd4b62e08555936bd15a4d9525bb04c784a244593e9d8a53d8b6214732a556638b9172ab2a52e4d83995281a5452c8505498e42e4c72dd564d83995281a5499a1292c85054990c63885559368293d2949517252c85054993422d091ed6e6393614b21152529e481c15265721226ca52acc7156b97e89726d0560856c850983a2217b210a521572549e45c9969512ac125a81c152661)))))
(br 148 (br 73 (k 7 12 0xdf29aba8c33f1bc26f93585fa849be306eb170a387a9637e425048d2f6125855796c8caa94a3056f2a4b74a8ab5188b45cc7a5ccc2f5be378b784917031215d582505fa50579658b3b057532cc288a4b3b) (k 8 18 0xdf45d090898ba5e4fe061bf4b45e2625a8b506776f21e58d75555356f9033f4df55682297213f4a5a27035550f12a9aaaa4d45a135b0bd2a4b72b4ca13a774ecbd4a8895294b5de6a12e54994ad32a954d4a51c8ab1375b4ec4fd2c860bd4ea94609fa95182a6d553526ccc2f49d328459fa999be8ba0e9d5293337d099a95c2e4710ad5ea254a0e233af4a915252b048bb2cad328c12f52f41ccb4a899d5cdf41d119a9844b53a11320d7a65a069d328bd22ecb2250352869212bd40ccb4a8571075353a691ee6a6b494548bd28d5a2b592639722ae52b2cba95b2f26665c1c9a94a3892a25d0756bf53a751033f52a2f66a328bd52832e068b296a7a46df25a6fccc52dfa83c5d3a7f)) (br 153 (k 8 19 0x429bea5a4695174a5a1c5295a296a3212962e477a8a8c8ba5a254bd296423908d5e97263cf41a4a36094a5597a638b72b4bd31d5231cf217a954dc83648930de49a2d5b16e49cec5b5ca745c97a528c128cb7549be428a5c5d0f4b5131925e9732f09e54c853a4d1162d93b56c5b0672dc16ada2d2615a51a75365713a528a3549561829356883a4a935c907495112758e649841a52a9aa8a5292345d0a4857a13d2b69290cbc4c57264bf65a2745188ba5b044eb1ca59072dea646af4505465bae5266b0852f60e6f9fa1be4693ebd31c92a22b9499d4518bda5ab69d9362d9162f4b745c9f31c518ce5bced5b13e5b26c185465ba2d267f14b4ee2e878bd9e8fd55d3d968b730498bf4df898569825ca14691725b21ebd978955564262c4b57a4b57263cf45862f4b0a94a8caaa8c752c852689) (k 5 10 0x545452962dcadb5aea4eeae4ee5f2d0916faaea6c0c2e65a9aa6297bf4838cb3f507a0abb21)))))))))
(br 85
(br 111 (k 8 15 0x4b48d0c5cfd9753e5aa5cbd410956c95a4559227e63cf5215e8d96249522572274b9294953d85daa49d294ad2969e9154aaf44a90aa5ae51a31ac9b52bd25ab914e9eab6c92b65ce7ed1adc31eb70f4965e274b7324b92b495a0c8c58d2315f51a478356c57d47472ca4693f336c8bd2352f1ec51e2c994cd415d84d95a28d335bb64bd26f2d4e89909f90a973353cac4994e13a6b56c488c663a9c31d1a2546bbba82939195b4a54729e56cb25ea7a565ccb9cb496cace6c1a9627c2951596a976325e92e0d064b56325a5cd774b53d264b51524296d4441cc7516968aab69597d259192f2fa19cbe57d476bd4b2637f41ea292b1c97973a5deca8a4a9f4ae670b) (br 108 (k 8 16 0x146afcac5b98f1342c4ad965b854de5a364d8358e5e14654cbd115364242cbb33cb7325fa3155596a64aa95a45896a661e4ae8a4b5239f94b146bb32dfa44e2b6b08fa2c6325b3f2ed2f12f7eb1d118991318cc524e5644c931cd961332f2dc24d8e338c640b2e46a712b455464192f91a174f0c93392613f48e5aad2149695290a665e2b68a90b98c4d2b33c96aee85a5ebb325fa4b4a966c114a9a6aaf6525a54cbd6e2173713f62a6a67cb6233310f97887cbca35f55191851c8d6e7e9452153525451a472f33e5612b2320c9319ea319c7331d9709) (br 126 (k 8 16 0x504692628a952bd2b4cf32425683d2d3a0fa9d6495a0a747e2649a756e679728b2664299e8a899c4d2b5488aa75230f089af53a4995a2a59e5ca5c24d254259632cdb4cd9e24c9d3256e24d1532d72a3141524994b50f8984b90a795248926526455252654622a61d6385d0484cb50f548a5a5aa7495095e8a70a58fa2a92c4d2b22639c2d92c7266848b92a489265094951a21422a162591abd24cca19484a36e6172549329291684a347bbe8a75ad5d426d226456a96b9426aa2c6a72c29499e98ccc54c950996899a568d5dc99cbc7b87893112850854491e214faa92b682bb) (k 8 17 0x97d152514597a4aa95442f4a95b87d24d462b254d3c6592c548a8bd25ea95b854cbc61519325691592cb497a4a2dca34962b2144448d6e5899e648a365845cbca325e3dadc48d7a54917254acdb5dc2445a76518992469fa9a28e8fa96ff4129d2f658a8b0e991065194924e47412833f22d4f839632570557d553264a888275514fe8253b2c54aaa64c9447e82929b685c1e2a27e116a8d2e1617a5f5464664a2b074951199925454abaea53a4a4662acb14a5e98b11969330a942c947b25e4be5a9906b24cfa31496ca515538a992932cb878a336d2b1ec47e4625f23326666dc1c314bd2a6466db2e12c7))))
(br 100
(br 109 (k 7 15 0x1110cb44503678975381a4775a52e45d9e839d483995454e899a6c8f29c975ebf44a88fccd034d84493a9752c358f64dc0c67a5244c3c44a2d5a6591e08b4eab4891fd3e12a9d14a4e92acf12a448954ec554611647a269d32cad5eb044e8fe5189da0696bf49947d254454e3f5615352f1c52541d111faa75e8a341d1140d72c7) (br 101 (k 8 19 0x2dca96c983231cc306968a9132a68aa274b20db22d6a99074b84a2c948c5264539532d6ca2a22a678dac12526299e9eab4a9848d929c9d0cf3aa8a9294aad2e5faa3029d4abaa4b2919e53a9765609fa1ceb6226c18a98a1155bc8c7314e4cc4db30f146528a95389d5e9723f8a318d4b44d231fe5229ca5ca68e12f27d7590a5a84a8ca5d8c8325a84a7f5356c4867aadc8d13628ad27c48d5aa30ea4aa8aa913ec16c853c8d4756e2a246a720c41a7ca9a6e16df28222a8b2dc9b264a292a8aa9c67c255214b2914e4193ec54550b6f92113a67a542a73145c4c204592554e4f906c513a6295a4cadc4aa2aa96c8cf36456a3295a9c464ad4ad4e8712b539052563e8a9b285a7c538c282a2a8fa16415156ca6d823049d294539b267ab4529328494ec511562ae54703) (br 133 (k 7 16 0xa76389d31cee1e53e95ccc4853d99a966c8975cd5f52dbf530ad2a5b28ac8c1bc991be639826ca2a972968aa9c9f898973184babedf52ea628a9292a34b0454c544fb6460932c799a2c1be8a98eb92b5167b12b6f89555d36b086fc855a47d1514e4dc8567173597e837d574d8f72159e230303b97adf455334589729c4c92a9b4555212a67ae49b1bea712abd0d64c92aa924311818a9315b283) (br 137 (k 7 15 0xa914edf2dc6ca3e8a8df2a70f1be5b1296fd2c835386b14c7b37d2e4fa2c54d414bc9f9d9160c59d2649e92c5b1be4c9ec8b2b32b2c90f3642db5641a1e8b5ed2b21896cad031ed3b11655e070f04ccec2b448f697d185496e7549505254a5b085f0ef3b21e91cac8b638c74a4b2b64c5454365be365328bdbc3151581a5a9d9b33351e96a3) (br 129 (br 65 (k 6 10 0x4aa8ca92b64a51556e6ea394b2552199916df252a0aaa4a5153666e297292b667c86665a65a4a5218fbf49d99e277216466711) (br 81 (k 7 14 0x2550512b2a52a2362a8294a14d09295055698b4d099a8e8933d83570cf132c5ab894a9d15264cf3169a828a5d349b4eadc24509628c54ea46244a9276662744fb14a59484d916ad31cb72a5b21ec9b22e2adf27e67aaaa2894a24cf5289d2362afd12b4ed335ccb66247b59553af93b4b854a6c7b4ee6f11) (k 8 17 0xc13669a2e5fa88adc08d6e67d5c970954154ed18a752c466709f48652a3a56df1616084e912c1ab9323155788838d5d937e89f13e46e0d5312dbe13a7715c4aa2c34a1d6e9b09d5e98e4f88a94a82b043ca0ad922adf4594c2feb5aaf4b0a74dc850560825a6dbe416221374b25296dd45b9be4dc85fa5b12a82a1e29cb66793e3792e14f211e460a226f96e955650512ec54d98c2227ea5aaca9c712e4a63393f4adbe3f5110a73189654b7d366b09599a562a49f14edf18282add367313a4f91a4c92e528a712a82c7d5a5c9be04b8e6a74ab049d23488b14a51b28f98aad4d8469be88a9d8e7b))) (k 6 12 0x1528d2962a6299e94a7b2d18a67a7b4922aa2a0a3b8df17d2a628ea4ac7b2668b9be955696e45552d922a9088d1edb33b))))))
(br 130
(br 111 (k 7 11 0x5453d2b4c71b296aec919310ee2b67b23968a528ca72b56f594d987b2ca88b727abb18a4ed465a22d2d608a72dcbb6c862d455b3661f130a3cb4a898296c8d1915b9ba4696c858a3149d24545354ad32cc79e85bc8ccb31c91b051316e51c85b303) (br 129 (k 8 16 0x2ba4caecb11625748b29ca6d05772105db2ed62b4c5b08b7354b9316232d0c56a97256a8a9718a568bb6a962264655ba442ed962b69a9d282aea8a90899294a329d61968b9889214b5aac70cf0be67a9c95dad962ec4cade9aa785ccad3546622d90d94656b5894a6d91f1b28fdac9da5b5d45825d4a4f96f5125b4722437a4c96a428ca7453ea296a6a90a32b1242d925696ad71f4c88fa62c5b2cdb26e9aa268ca63572a267d34aed86821265d941b490f366a6679474d232d0aea4c94d4c5354b58a23f516055d4a95b6106f25d0a6292a56c454ec1) (k 8 15 0x9929c5cc954108b445255d92e51b6c29c6d22d7651b2c53a9f230a7659164d8b96d8a4917498c165d6c9d99689d946aa4a8988bacf2344d7365d44b9aa65457933cad9198c5462641aa667a2c2ca96ac3415ad1760a4adb5d8a5b024bd4448d1336ea2bb1255db3d470f182a2a5a32d4b44cdb2eea243d2d4bc7329c5d9362324daed073b196a3126b19472b0b9244a56294e5db6c545772390b1c9692d15d538fb215d9234dd2f4ac4e93d47e4667cb5450bb4c9164454f21659351626093a62cb626d9)))
(br 135
(br 109
(br 126 (k 6 11 0x8d12a970974be522ca924c91aa50894e841ca4992254abb12f94819d2e9d998975daf4448ca25c855d84caed1a2ec9b28d9e52569565295e996ad) (br 96 (br 55 (k 5 13 0x26c49557589765c9324e936930ce275264315a4c936531329ba9e5ae67030bb24d5a63) (br 60 (k 6 15 0x89b15554ca4a328da428fab10c28ba4a4c916368faa31766289b162979f4c5949178c932a51879493295162bd1254bd4ab9) (k 8 19 0x5194a1a53656d044ce44588f77d5a49293284cb43da6e58a5f1924a8491340eb62e4bba89515892d4dd2555d9e535254be664662a8d03099d26278fe4590e4554614ca34bd761f0c24ce965da064662a1dd735848924a45ab5194b8a499a129288926e8296a32266a88d3490fa8ba2456ae51914709468cc315465e9724e99e8a9625d892ab49b2644aa8cb14b8f442526638f6278fe4391624d575da5e52d3754d2518d130cf332672f4b91c1a69231c952b57228e128c8490e4591a434da451c25194b9445197a5c92a5296222d795a4391646942458a25194b96c4ca328482c6524493313116a7a66309330318d2e65))) (k 5 7 0x49424d96b12f4428b62e4c59297a4b4bd2355abb19703)))
(br 129
(br 55
(k 7 12 0x1574dece1ed7f283575ae9629b4f29c67d0642c113652d8359d82326931ed8e67899c4d76fd12b48d37539064d91644d76cb15a5497a6587b32d8edf18a4b5354cc975d97a56b5447afe3dad65d93552d4144d2b4dd9624ccbab94152d374cdaab1)
(br 65
(k 7 11 0x53462aae4c962d911653ae64caa5611338a88b96975536426388b26552d50bb33cb92f666535895066259589506524c53333e5afd22a6c94b56d726a89b628a928cd5314b96385d6965b22d7adf1412b69937e462666ecb)
(br 75
(k 6 11 0x3154e4c895147132c66612b61a096122cbbb5b04504bca6583570ad3e95b4c91699b544c5378a94133cbd2ec6797a5dc4e6617a63d2c9994ea3565419482ee264dccd2996bf45698a5c97adf)
(br 50
(k 6 11 0x37c6298e5295258a6c7b07b2c54e6fa82cb19e6a9966f9b2364cb5ea2c65ac22a5aabb19632cc789913ac84daeca733cc7439594a9628d)
(br 45
(k 7 17 0x306c24298ebaa8c5390e29cc551d2c51d64354fd958c7448bb29ec23bc4cb112a628a75ad4f5053322c5392a6393a62a8e9aab824d465b94a53b04d933cb931cbd7e895936a72bf416589332ca314a9b2a5be314b0ccc952a5aa53d3329d6279)
(br 40 (k 7 11 0x29e8b0ba22d464552aa5ab341176a49523069a2f5fa6accc51b7c2f5be25596a72c453cd94583ee7c556248b4c682152a318254d845499e5c97afd2c4358e645b56662e4c12f4a96f8b28f646aa6a0d344d9163db7c8c936bab16a0b2d4e79) (br 35 (k 6 14 0x9b564bb21c53c4c65ac4315572f4b9354a927526438baa66a726516132a929c9d5d8c531c7e91ac12eca94d8b73556279) (br 30 (k 7 13 0x26c609152e8ad3177626f5a45533cfa8c51973752cebaa545390e304a72b4c551d2d590c15198e658f6439165d9612254f132aeb10454d9b0a54266c2c52f58214ec1274a92ecc72f69a29aa72648b2d6af93341658c12e4bd2a5be304b92a4bd7e867a8ca92c5aa79) (br 25 (k 7 19 0x45c4d755649528c5d8952a4df6098b610c529d4665d2d7714ec72c418f4d584df95b165384b29ed6ad867a8cb129d5b1d8e6318a331c8f29c639d8d63d8c12a4d533cd92eeb92f51618b4d55c3091654b557637c62aeac5a9d9679) (br 20 (k 7 16 0x152a35649512b518f65390e5d996c7089609326c976538c156d845dddc13ac12b4a73154665d2c29d9649aaeb111e538a60ec93958df1826797262962a331c9619f615dcc73186398a58a8ccf1fc609faa723cd6398992c4f6454a74a454b3cd91aab92f51612ccf18c7b31c6c8f629adc8b0c5958998ca9d962ead5163575857679) (br 15 (k 7 18 0x2ec629765e94e12c6b22cbb32caf6525a99d4c6298e609725497a69095214a5609325493a67996639765cd045c9766798a32d4a4a93254b54a0a66b093253ac40fa4cb04c52b54628cb9678ee3f94e438e62f51629d9629cad2f5594d83ea8c8b44ca7063429461fa1d7655d628d) (br 10 (k 7 14 0xbb14a32cc12ecc52bd94b0aae6f9fb5316e5d9825cd045c982629a45d99e4654a6291e4a8df54932d528299ac23153253ac45d98eb08e64d92b4dd5348cb0a528ce0c95a4699e7d4615a4ea8eea247675d52a28c8b0ee855dcc718263d86261464db04bd22cb909b91ad6cba58b91aabdac853b2d628d) (k 8 18 0x26c62982638c114e65b1f065bd530df2b926a9e0f76196c72149bd69295bd154cf3e29cadba8ad29ccb31696a35643f4d530576304c751a1c45936304c55188bcf8a3c1aeaaca54296c15186324c731dd8e4391e538f63053329d762eca7658bb45c4c29d96abac41b52a628b75053322c5d98e4694a5493a9918e4e8992358aa3a68314a7518f65db06d650499ab88b1b2992c2b5a9cafd05964c5234a4b5cad2d22a4cd044dccdbe1525294ec1364cf32c4c5374ce2a96aeaaaaa6b931c65af5fa2ed5b17252ccc51b3cc5254999bea9152996a86a9f53328a62a64a7589e4528ea5e97732cbb2b9234b533a98c52a4b9304bd348bb13252b04b9a08f65646fddc54d848a97a6598b4b176c76a829d976b585620b)))))))))))))
(br 101
(br 65
(k 6 12 0xb9c5d4122c518b0a2cc745d37c1917b9d2d632964bd3bb0ae64d8ef5b0bb5492a5897a5296e2c45da94c52dec228cb73b8a60c68baecd931d3723)
(br 55
(k 7 14 0x2ce4d58e4587e977419d93b8ba6e5845069ab0d2d59484b195a4c0b6a723c3fa4d8229c936c897cac218ec33d36218fe4f45c9325e635d8936f8549629325629a9d8f232e6b1963959cc6c94e0ec7925b2b13d7652d3b256a71dd8e14a3dca4d94551713)
(br 50
(k 6 12 0x95a769306d2f576609be29c9b639b3231cc33cd9958992c4d9b0ae7130d9264a724d624aa5e29895318e622a5899ea91a460ca4d9266268d)
(br 45
(k 6 13 0x306c533d9312bb593fbbafe366be9798f5feaf231cc678f63f94e45d8c29c9b28279918e75b12b62d7f91ac62464d95d474b0a318aa722e5628ca63bae713)
(br 40
(k 7 12 0x2c5592552f0332b8df498a639d2c31d6c29d4649cec455466c854e1da1275629792b230a0b052d3f4d9958a6b995a3bc4c528a92c6c2263234bd4156d3b3b8a5a4c63276a315240a626cc8d3645d4b8c858ca4bb33cd91b4505824ea4296a126cb165679)
(br 35
(k 6 10 0x9094122d0945e962c4a6a4a7e9e6569312a978a9256a726cb7256ba936bb3cc8cb9ac6679cc5b94e5892916e498e6c5958932dcdfb98ef13)
(br 30
(k 7 11 0x28cb14bc5189b58a5f231635b1155196158a5f3b1821387f26c7e3dd2c22c41958a6b995a3bc4c4ad621b47eb3d15518c133d151eec6398931ceb60f69312645d8c8aa8e96126518f72b16e771525da6e4618a67cac6fdcc6c9de2679)
(br 25 (k 7 12 0x35d2d2b2c43391622c67a5a8c5318c9792a33d1551c8c3d99e7311e31d4e2b517132de58696c190937ee6b5ab618aa899ea3958a74acc62b662cac531465b9dc5da6e463986c98a67cac54963615ce2679) (br 20 (k 6 12 0x46456a5e538ad465461dd2a58e8455d6356ec295a33871a428e561ce323b9629d1322ec73534df18b2f18a94c94fd9591533cd93b92b13c692dcb1b0895a4d6318e6ccee3279) (br 15 (k 7 14 0x1369bac257e56a35ad7358c49d6c7312639ad61f96f4b162a09aa97c8c17c6d33e56b0ae71305dcadb337d46b9ac6ad8e631c771fca726cbb4be4611653cac535ccad1de2614a3694e37cbe3fa4c7309c4ac7326cae3f8fe968d) (br 10 (k 7 14 0x6289b6cea2b1a2aa314c176aca8cb195a4d5b1cc33e56b095a3bc4c518d60d587275629792b230539183e916a51b5263984e1be932ed5b1fd2c3f96e29ca92dcb1b08c10ce5b94645a945f1b422ed6b0b3e5637cc723c8b2dcee176a5c8c2599e91a96a31cd3658c7352e3279) (br 5 (k 6 13 0x4c5455064697ab631e76771042c4d933ebe29d8a33cd94ccac29d8a2dd2b6114b91a769b09995a7719) (br 140 (k 5 7 0x28c631179ba56931b28ad8c4552963ae6b19b33b) (br 150 (k 5 7 0x5c932a324cb9ac256c4c94929505453c8df486a3231b226e79564b1486a32b) (k 8 19 0x1912a298a8a9d9dc6ca52628cf1ab5f267232b14b918e633d469b0bb314cf3653284a2e52dbf730991b4c5959373715f2645c94667ee65633ec25352f5153b3b93b28d37cd090c8e7eada563569a264a745e7626d2b5869618b2b26e6f7d30e34867aa4e6a7498b04a5aa2a6b64fd13a609fa412a2acd165618329544d914b61298d92ec51b046ca528b5687331c89a2cee296a31465dc8d3614595a5e99256a5c5cdfb9894a8a276b32b26e6e8d0df22c9929e262654648d5b52d3735862a8a6acac958eeb0c4c6aa2aa2c8cf3692c2349b24c8535c8a2a7677132afcac58a6c6a92b61256b93cd542092344ceec28990bb5299e60b14a29fb3195895a8d4b263234d95b41)))))))))))))))
(br 137
(br 81 (k 7 17 0x22d2b2c2314ad469a45dd5d491165d8308c6a5ccc9937ee6355253f6563155a93067cad61116893c95a852764cd2995916770851a5121fb654ed2d95895b08c5568ee3d12b225610fe5aaba921848b29d2537d261e50a3055a2c4ee510c74491622cc7298dfb996519e99adf2d1173b958ee5b0bb4486331c69298bb4a55a4ec7b3ba5cb391663ae631c53b08ee83) (br 69 (k 6 10 0x4bb04d52f454932b731c6c8499bc6a9e49744889cb86f958a525c9924cd9b089307c8d1b299a5d5abb) (k 8 19 0x8f2dcb99123b92c5bcac24e56448a6568be1b4793f94e0962faa4bd1451e132a0a3c5f076569028729c539fcca14c4b0ec4f1fc930534ad269db1ca73788124cbd31d2ebb0b924c8f2c49d5d94e194b12749329d8e12f5d99f2b13c4993a53b1cde27e7e89e63aed2e3b96c16cd9548de234da6392e16c652449d3646f2fec72fe92a5c52cc52758e5bb7d266b2762da566329637a5613c9d4acc729c409e57612f5497a40aecc74692e73097609b26f8569b436914569025913d767b18e318f69d95309e890ec448fe29d9cb3d846fa6773246978a6c75d8ee83)))
(br 149
(br 93 (br 55 (k 4 5 0x4b496c8d3b29a929fa9316333) (br 50 (k 4 8 0x12f3188639d4c6cc8c9329733) (br 45 (k 4 7 0x25f2327649a4696a8c6fdcc5894d5869733) (br 40 (k 4 8 0x1e533b2a1442cec978c53c962d91333caf493) (br 35 (k 3 5 0x4997b4b2c521) (k 7 19 0x372d2afac8ad2aad9490a5f3b11abd36451927192774119eb79b2588d9aca4299cb4315264e97a6c82c998cf5bcfd4ce5a9d88d5e9b224a793f5261517a33c9315ca74687c999fa6c97a498a422e9a929fa96a761e57a6c8cc24eca4be7633d912c5214ce5a6c97a3d)))))) (k 2 2 0x4b53b))
(br 145 (k 8 17 0x13625f162429745e76a593b4b49346b0429d36a592653676c7296df25a6c8b15e98e31cb631cde4b567364216929d9294ce5a2c57a6cd3c49452a4b49a7ea45886b518d9b0e5c5e9b3851064798a31e9f732085ea5ad514ec137c96c9420ca74969eb3ea49091a58e5d2f25a2c5269d9b3610a56a9825b92f6fdccca524b95fc909624b8f35b17253eec8b8f20b1625392e231aab996290e8c6a9465b9094b65e831b26b44856d1597aaec11328f1335e65ea325a4997b252dd3624c85204bd17a40a346c91a651334a57a4ea5d5abb) (k 7 16 0x4852f29a979fa831212bb2fa998c4bea77314d57541909627ea4c25c834298314ca745d732d89945d26a322e292bca4abfea425b7f52d6542a766cd844b8dead1b23653bb0b775b276a08979f8e65b93f538b72c33b45e5c4c9aa25c732dc872e67e0c7a7bddce5e2129da157352497cb4ddae693518d5494519b2119072f25ebd31d6333)))))))
(br 140
(br 65
(k 7 15 0x5bd3d4129c8b36c5e88b65851d3d6b5048b4b5aa26f2d2455d888c52f4d54b88b4ec0c48cdb5dc2445676a2ac6919b696a123551181b1c213035ea4665a168390b88b6426576498bd6594b32ca59972351e0627c93354c532c9926c919aa5ca9c45aee16df)
(br 75
(k 7 15 0x53a832112715053a8e2a849bf23051e764d9174b276b1276a6c858218237a974f5ac8ad05090ea9da6c8b6a83a8f74b5ac8b26dbe26f3d25b5988c0c27c5053190a5e8b4b58214e9322c9b4b58e29690b0460a5ab598ed54460622db214e934bc9b6fc2c455826389bb051181a12db)
(br 55 (k 7 18 0x459b6c70e649aec4b6969da16d907324d7663c55090e695b7c29e164d99e2eccb8a9156ca126fc8c5895723c9912160d354a5e8c124296a94bd2c49f6aa22569112b4fe2eca727d0a458bd2b511488b132d116c895b2cd54458e4e9bf03) (br 50 (k 7 12 0x4ac454d937d969306fa4d9631d8c486575303caed264853fa9cec5d98e29cb7264ad6fc8c5d941639b26f8df1cc9354e5b0b05d98263a9cb16289f5e891444c7528d937d3a14f4b1762089e2ecf5592c51b030ad818fe63976db) (br 45 (k 7 12 0x6c94e45c8485977150a5585112f4d53e9615d4db4454e29cbd36517031625e8c72f5ab09065b15465393e5eb7c858519f4a71468b8a87d22c535755854e45b2c2954e45c44d581891afa3aaec8b36c6097a5894f038489f2f4c12e5be8d) (br 40 (k 7 18 0x53a04b1224b90a7409725893463a2a4f8e29d0892e58a5d0a7489125c9546fa126d1d418ea76296260a148b1f432cdf444c557cdb539222ec934e9074faf431d624fb54538a78185d9b67d22ca78aa948587d22ca78a84a6473f247156f92d1764e9468b1234dd965ae22a70a71769643a7a51b7ca2d06061822f51f6a963030c1274a72f4b18aa3f2336e128d) (br 35 (k 7 15 0x8aa12cba5a4c2232b498c7631095dd4c8497629c992b4b76fc8c48d8f3b1154b58e6c94b485236fc2c2774b35ab22ecc1439620c131d4e498c15db149f2e4b11bed52bebd196b59326fa74f303212818c144576db) (br 30 (k 7 13 0x29cb9639b63bb14751be849b462a46851f45d91248926459b65893ebd146459364c93ed505893e5c9f4a71468b8a895a473f455be0ea6a9f460922a293a9937c519768b1bea781858c0c2c5772336e128d) (br 25 (k 7 16 0x29c9f0439268128cdb31cbd538812253658b147d1be1752f5d46fa834d62aaa5368a3aa74639be459364fb545391622ca74460632cc129d2d22d8ea52161467d29c8b8a8889aa7d22c52d3765a22a7818569832340d2d455be0bb9ba57030b18aa3f2336e128d) (k 8 18 0x8fa770321296ab258a432b03ca4c9b4b4a722d15639b26fc2c81b6c4550937d969d8df54e16424c76d8df354cb182659aa6fa360624d7354c731265f126b5e4cb71b263ceca6cac4851549aa70b18edb157608c72f4c5a695a28cc76a93f4adbe4acb765c0c3e37c5eaaa6a94a4551a24c7bc986fa35163a96ecb2433b22aa98e70b17684b6c659be31daa4fd3147d2b4ed1b0314d2c36d0b8a9b2848d917ac11828d29acb212a0b5453b2a4caf31181828d96304ad4dc0cbb28e94cadbf370df53494a3ec1214915a44f576519bf45818a718aaa90a5e8851d51aa2b7db2162c1354a31767917a63a9c63d0451b7e2a1ab03304c73645397adf9088d4d45e8c1274a72f4b146c545db3c63c7e1232c5696edf126438e6c718e65a2a6c9bf0b25e588a724c9d354b1294bd3caec18258a362a455219e91594a8c5323))))))))))
(br 145
(br 65
(br 129 (k 7 12 0x2945dd5cd92a4950bba9af45856b2a4b5cb53218e651dc9b4f54d586821947726d6184b2c4d97a5c96e2c41847954cf44f6ea4d89babc85761b426e124caa4951dd461574992eb126ca363b542e47b519524985298ca9538d50d643a9c9d2957a1ed8e23ca36595b1ed6edf) (br 132 (k 6 10 0xa952cc526c9936449ac4b718ea317a6c8a92c49d32858946c759d53b98328faa9364bd316c2146d5242df2cf2f44840a5e4bd2d36bb) (k 8 19 0x29e25e6fa089b9294f670c653e3d331416aa4b1729a32eb632ca3aba5228e0e97845d3a4db2cd528e2a09b65947159686aa8d2541e66c712d45517658cb83b64a586ca5221d2f99849922d5295854f48990aa4b92a68badc24c853648d5491240a64448bd44d8ea70936389e8ba757631cb718e429b2bb1dd460eea5264a929c9ea9e3649e27aa7d4c7629da331aee161264f5a35d9b294a172d0b945c774a54a51c5596df)))
(br 60
(k 8 16 0xa307d4cca7225522757a36aec254bb5199683b6457596608a32f4b92eca799b1c4991e538cb9f896902a5274a91b5752657629e2a126bb1ce664a4d94cd1551b7c2973394a82b5871256c216254a6414d319e8c52a429a66564da9d41658a92649b6a8a724ca36fc0c548df495765ec2452c3658263cec7b5185295253b7d15366160ed5b1ac35896df0d66fa96a31467b819090c12c546d90a329d8258c0d361124d97ad51024497ac14957697)
(br 55 (k 7 14 0x454d918edf22e6c9be9598e2b49d3988729cc64988aded0931d2ebb09e6f8df639b290c4c162bb1622c576976082c46b4baecc71cc7b6a8976fc0c132d9424975d8439624692a9db0499356069b16745e2a4558e2b5156f8990fe63a9d4137e06cb) (br 50 (k 7 14 0x17a3698e8a9b20fad549529304549022c57a49c249697a49b7c539264392e5895a60b651abb09717aa72b4c56fa2a6c915485770b0bb2a5aa25d821ad2121c9531dbe5bc0c8a9b20b15e98e4c8da214ad29db28d5d8298c23e93253ac2c1354b781a6c6c86cc558e1b294cfc5d21d4b4bd45255156f85d93a63a9d4137e06cb) (br 45 (k 7 14 0xc736676358f6a30df29d8e31c2c609be1acdf52c7b51c0c6c8ee999462a4b129c8f28e069b0b96a853af48160a4abb026ca763b2ca3196a90a92e4893e94ebb19660b662a04ab658262a8c6ca2ebb998a725429c894cd76a925c5da4c2ed335492a6598aa36f84a9627d1854109b53949a0b2c3eb5449946df818b131ca78e26294e44a56bb0bb51a4c1aabd31d769b0454e2a321cb1255826fc0e128d) (br 40 (k 8 13 0xa332c9b639b229d77150c19492f41db3330bd214935d8e63d9494fd2f4f54b2551565865aa49510aad3149d51b7c4b491364fa0a6c13566618a2ba82cb538c71cc7b28dbf030638da4ab0546539525e840b049d2f445512a92c577091be928639ec29a2635d2c9098e6cced4617a4e98263b7c999bed98583bac2c1121858bd3590e3db7c358a6ccc7d29e7637c7f29d733da8e0610ac1454d91b263a8c18541424a7585826ac0d361125cb54c12b57697) (br 35 (k 6 11 0x24cc118f15266d902c53697608a96a96f0337c3052f1306d6a9829285458292a06871bf3d22b1310a56ac51abb09e9363bc558e1624aa9c9b21e0618ea72edbecb) (br 30 (k 7 17 0x304305465dccc518bb5e4692e58232c588c28bb05b315176538f6274bb498c527546df0585515054f8a98aa32ec3ba4d826a851a65416582f95267b2d4e28dbf03092a1d2f2c57625e58aed37090d615253c8494d2d3d2c6169d863b7c56dbf258990744c26ed555d4d81cec5899e6b518c73d83e94ed94242b4a92c499a8ca7535826ac0d364bc40b0456936d515a89c957697) (br 70 (k 8 18 0x32c85cbc978b91fd964e9460fa53912bb548a7996298ee4d913295e4690eea92e58232c8bb05b3152d23065226c52c872c5826399ea325ebb6cccc4a8d63d88536453af489a4d76525514fcb0cf49fcbc9fd2d452551565852aeccb2b4c527546df14f5a4a596333264a5d056b0953e933616089ba8c956a821d764793651a6430532c5d059631428d5a29a564d87b33ec2cb5386b2544ab2ca36fc0c588555496a502929254a8dac112a40ab4a9182cf2c44db1d461032a5826fa4aa30df5ed2c639520dc855ecbc5ea0663ac57709) (k 7 12 0x1ab3b42c9b24a56aec455466fa1285851cec731ad0b1ee06425034d8c75dd042926cd2d3b518d9456161ab211ac872c4506761dcad5ccf6a38188ab55411b2a0cbd255d8a431d4685871495365d8495155ea52bb8485e98ebb26ca36c84857651936d58185e98263b1e92973abc2c7b28dbf2d))))))))))
(br 150
(br 91
(k 0 0 0x0)
(br 65
(k 8 16 0x25f3344c5e98b0b0549264daecc76a9b23554622d17659334264a29c9b28dbf15146658449323daeccb2e5fa4cd8e3f50b32db232e07310cb28d529491218ad581845aeccb315be2a2b0a62b49b6bb172cb7ea94294a329dfa6cb3ca9b1e6392f4588ba585ed2cbb22e2617afd2a4d9152539164d972df8584d9aabb31c9d1aaa3172549aa5e98e1723ca94a329d9efd1164d973859aa26d8a63b7e064445e99e63bf5b697)
(br 60
(k 8 19 0xd5514b9274bd3142e5be22699a96df638899b6c728dfaa5252baac2889134bd4b6f8894a5fa6cb04ac90999aa6a5a76172d537c5c983111724e93651982fd818b4a23472973d4a5964f5615a4d931559506273f0b0c0d96ab8b92f4c1214a5888bd304b97ea4b3112f4f666a586aa4abb27ca38986aa4abb27c9b85851d2d0b37d9637c51922c1819b715182172d5819b2849facf1411324ecbcb14f666498c7518c1264bd495091b6a6a585cad6b0b546093a6798e5ebf433e76265763d9164dc4445b7e0640c4de664ca829294e339be93172608a722576631ac731ec9b0ee44a7a4da2e161bf4b1b263a073b1be33c2c7b1b25c98e8b24abb898b4932c1495111825ebf5b697)
(br 55
(k 8 17 0x10b1972b36c5d98e4f936459b67314c5d8db639be9306b22aa599e872c52f5d93e0635dcbd16499156dccc3662a7e8be3d9be37c5cbf54a2d252a2a4eaec7b448bb3659f1308726ecb44575565135d97a6297f24c7b32d8e4e9be1974b608cb6d860b2d63032263f52537c31cfd116c1ab8ce6fc2d261b26fa4d133d8671ed0b37c8b8183b2f44312f89b1c63a769306b23c66219268b0da639169d98c90ab24396289c0d7618d7b1dc7314e2c726478f66fc0d3622ac1267091824ec0c5697afd14e3db1db697)
(br 50
(k 8 19 0x2ec9f1599598c4ad255d93e7308b5d897aecb15393f3306d22d766f98e318e61764f9bf37b9a6c58a4c2ecc7439630318e5697a5899e11e53926a940c6c932c72f5763d94b16d5f45c4c27a8ad8511504a0904a8d2c8ad652f174b15489fa83131752fb48fd37d17948cf4c84599ead29c9d2a453ac5b2cb2b284b6c2f4872b4b13152654c678c73324d761773308c4dd3d99a76631cd734d84f21c5e9825dcdc71242a72c606304d931c37d255e98a67a4cb124abb898305fa9918e5897a81a2b591fa88ca44ce4a81c25b697)
(br 45
(br 75 (k 7 19 0x27e27ccc6331c1165d94653ae4912a4c714ac114ebd7e90922daa4cc9b29c8b8888b26dbe3556303141494a719cdf498f6398d64cd254d86b26d170b088c0d259d95708949b7e96858f63b87722449af4c7458a7505255dc4c2949d2f4b131482294b128ceedb) (br 129 (k 5 10 0x2a45c97a60bf454972cb1531126645b546a94f0922a609964993651b7cb1) (br 132 (k 3 4 0x4ad4b31c6099edb) (k 7 19 0x117198da2992631a566caec49b7c44d2b498c6c71cc7b22c1633d14cb496289898df1a460aa49f22e66364c533cc12c656a32969598e9b0a92c49d29d763d93631d170b0bb364df898e64ad4b51b2cdb))))
(br 40 (k 8 19 0x81a673d2c463b6c538f62752b459b71303faec8727cc728c9b11666294fa36e9e8b88f27c7b113658f65dab29326ca36f92b1827eb6e137309b4ad4f47e069da662c61632ca329e2640cad32d113f5b626cdb31c8f5f1522e5291b7093658231555354853d8a9448cb40d2b44d2f9f92f32cd58a96b504acbf4d598d2c0b929d5258ccc29d53134ec6d5d91722adf495964ce161ab3337ca7426066dcdc085318972f25e874f4b1998865192612624d7b331b6a64cd6310ca324e96242d51162e4bd99a82fd2664594f11116df2c6064dc4994e24dbf4b09d998fac3ad653a4b3b1ec6098e8b0b14be66a0aee261f4a7494485731ad1352c9d5e98e60b7c9b8e26f94e92a6c5ca2a819b26099e638d98fa2c304d54be66a094ebb85881d256918b2917a639a45d94e7ea4a81c25b697) (br 35 (k 8 18 0x2eccb37c5d93e499369da568590318c7324d973d27e98a2a4fd1533e7b7513133d159ed649e93e4593c2a4c1819035ccc6398bb22e66870a9244a52747b29cbd5d98e29d2618ecb4f86598e5ecf5611dd5f45c4c14f033659631c99426ae5690992ac4659172f18263976db26631cd949863a4c6306b21d16a59624958f335d93352c734ed734d89337c9b5ac6a9bf3d1bf5913c54860a2c9b1edfa42d3b889bf211be871764dac6062e4a52a4d931cbd2167ea2292a4c92aee260fa4d95ac116253936c710356aedb697) (br 30 (k 8 16 0x5193628c6e17d1322ccd4f1f5171823db7d0927aaca2640d3344d4658915424fd6dd7c2f86d98ec565555355823d91298894a125cb04d532e2b4b1be3d8891b460af5764559630515858fd1bf11819b7370b4a632121d3d2c5260960d99e0fc673310c58a4c5694e631129eae70b5d89b96214d773314e3898c732673b5cd3631d4633c6fd2c63a2b3b14b545be33c2c7b1828a97a63a2c4597a63aee263145d98e54885655755c982fd2163d8b95da1245936d50991f576858f64d87b45c44458f651936df818bd2c45d98281ab5b697) (br 25 (br 75 (k 7 14 0x6c92f5e8da9e9633327e1d916931fac717722e66b9ac69f98e49d2c6c9be3b98e1b47731d2631d7628e8fd8d3345c2ca30c77e982b0a226f90e1beb933cc1458d51fa6ac84875657626e53cec3698ebb1ed4658c0c6098e18288a4b5718e45a977f29645b7d2615a8b3d8889be5ea2e061b244a2cbd494c75dc4c40e92b48bb2c4c531cc145652348fd40e12db) (k 8 16 0x40c63b2c5fe0699a8c84a2adb26c65a26589466dd5481b261b663b1555294d560894d84a7dd56b4be7e212d54bc18b2e2a3f4a0b2cd598d2c659156da261825cbf451b5418b3acb21665cbc609469fb7e97af054a8c872c60637e1640db68988a8da2a54a310d560a2a9f92c2a54952a639d53e979b1966d8db519361fa6faed0328c51a6cdb18e6fa0651b3acba5e1c14aa92f46d2c5766793e15236aed46256df28d03658bb28cdf27d366dcdc27e061766da8c9b998dba78cf304a518265c54fa8b8c71cc7b24c9f28c9b6f86a9bf0336e1373)) (br 75 (br 109 (k 6 13 0xfda4a524cb0415afda4ad2aca52b0a7abb22692a227eb1c4a4c131cbd7ea23034543f666a5a0709) (k 8 19 0x26cba2798c4b97831cbcd6438fd9e9633310c93090ccd6363a8c429b249831927335e8d936d4c0fd631eca6499474b2a66795713f5acd6dfa592524238a6ea39d8f6364df31cbd21d161b249a2cbd31d771318e218ad29cc6304bb31c6aa4b151fad92262275363ebeab98263a8e27e96df49899eec4f4bc8711a3a932528df19d263d93e12d69128ad4389f131be97b766b11237cd956e8c639b31f4584950e9b99f330e253a3e9b98c735cd370b146629495648b13645a97090e3616a851916d5b588b28c4d5724e91352aeccf176d52a41332121ca344d4aaa9aac114ec72f5fa0714dd473b1ec21d1a264a73d9aabb42c53a6c43a268b8883b42c7b22c638f6a326dbf03)) (k 7 15 0x26e7e9dc0c65cad33136439630b147132127e98edb063b148535582314712e4da4fcf61aacab0ab288a56aaaa2b0512172df152c114699b1c4a551b594fbfc0d4a292acbf4a2b666244cb9212d536e3fb2c51ac639cbe2b4b1be3d86d24c9e95b132d63dcac8acec4c8da9d93d9998c24d82bd5d8d94548ab7d9622abb366161965e982fd29e9ec460617afd455b737))))))))))))
(br 109 (k 6 11 0x3e93297a4a4cd258ab044cc28cfb412654f608c12f6230303e91a4aa8c9b6094e2ed5a55d9e4cca74957afd) (k 8 19 0x13d5ed4d7b28c5198c5188ac891aa5a7a8115357c2b3755d89b60952d5157ad9465fe964db7c608f64d95a1b5765ebf6425066a48426e42df98a9a15b52eaec10bb99a82fd093a59463d936df94842576d5136a6b0499bf63e18a60d6c56d9b90a62bb07b9092b7b88c0c369b28a85c97afd4d450642d553453e43110fd53a832981cec9d9323da22629624ec7b2c4c133d461fa629be2b5834b2baa0ced264cc6d4bcbd5dc4c226bb7e8bb26e2a1765ebf4a5b04d5446070b))))))))))
  · exact (br 132
(br 100
(br 74 (k 7 13 0x27ea6a74a3294d3246a1a06518a90ae6db8283882c14e9a729122518a329ca11324f4f6a92dcfe156df0d4b72a453952c14e8a937d25264713ac543064e819a71f0fe21ca321e9f0ae4f9b55a06f95d0719a7645a1ec1539422b67b4fc50c552355b642f429e2ab2a8c7f6f93a09d284bacaaca87a9db2c5) (br 98 (k 7 17 0x33c4f9422649f4e82648f2b99ea32f24ca754a2449d5e894a8d5adf08fa3d2111ea31fc871e443ab43f88fa3c5320ca12e95a9d0e28fa44da14a509b49b2c8388c235a1c8f125126ba40cd6910ba0d23cb8a5daea7443ab4ee1b4a12949d146914fabc6d8da2e9462bca32dc35488ea3c8558f67736c9f4c8a70ee464da6db625d2653a0f67727c4e9426d56b64274a5594575ea8254ca340d3ebb) (br 94 (k 6 11 0x12740cd328a0ae979075b52a469faec9fa0e2ec9d528eabaa4b290bb1d4a72b54a83cf441c5326e9a9ea321e4692c89d2094d4954315) (br 86 (k 6 12 0xcf12d4a53d3589f506424a53d0cad90d50e5188728ceb550771828b27db2486b64852f8f8cf9ed1428d9e8fc945798228d9ea5) (k 8 18 0x2acc10eaa90aea6483c955e26c8b40c1f516870ae57a7d760652855e1f5828b27a770ae83a7c18d0357b6d4e0e2a0a52a32573d1456094e57b6c4a4b28cc859ea50af2eca915950d195797654d3449304998a82ea1e910ba49264c12eca9529034fcd95cd8d04f18c9f5797654894a83656145dd55457e94145545608a94ce44626aad297153559148ea183918af0454d73a69b21b7452956555495cf71248cdb7e9455552960de41dc6d27d5e6c92f6097719328fd0d6c4aa4bb124c115e5d952608aa2764cabcdf304bb32c548aa7a8f93e609764f51f559b221e33451d4820ba2bcb725ebb22d14c4955651d436cea2abf432a8b4d1524589315508a164521176548922f365609942caab284ca452643f54d14af2a51d4fa9d)))))
(br 105
(br 138 (k 6 10 0xa50ee81916b12a41b242a54cd5895660d548ca7aaa8fe3a8a9356ba6ca7c1424daf6d2304fe294afa29b2bb) (k 8 18 0x349213da82cdab4b189552a7c9de3491c3cb184bef2c6a527f252af5687b29649b04a54f8b18f67f3ac7c56ca9c1c3e92a6694a639575549cf426d4abb90f2455d26e4648e0e21f5b21ec108b2dd5b2341e525557f20d8920f631fa94aaa48d032556ead0a0b04a556a7e3e13ead8ee3fab427c8752d8c56ab6ba9fb5525ea5c1e7ab11faa2aee4852fa5af6b9951b5887b191f58f2627c6f2be76282a4cbd938190354d2724e87ad8b0a5e25f1fa9ae654d8bb595347ec6ada06a5b48ad3f49e8a9578de6f9214fa9449d4a87a693745c5790e9bd6c58ac24da83295464649c93a1c93a2f1f0e2568832960aec2c42456251c1c4fb052a116ad8ee83ac47b2ac48916b7085255829f2bd5a1265b93e3dab42b51926e46b10b79bc1daad9))
(br 135
(br 161 (k 6 11 0x50cfc624d552da4a2a4b5b24b23282a2a4a2aeca32b04919836f27e48d5b4fd635153491949adaa21ab2fa6982d9) (br 145 (k 7 12 0x2cea5d052f354cbb0eb3aee8ba4ebb28231d6749d76b1167a08a958946cf27697a42a5a9a2ab35575612ae97d254dbc94d52d2badb643d8cf292a29dc9b15d92cad6249d61bb9675553f52d3b4ad616a8b3dad4d55e835125a9da7e2d6abcecaaa57354fc9fc95621633f5454bbb9611633f54712a68c5a95b51d485555853168329) (k 8 14 0x1292975b36d3b2ce6da774d176a8a773f0db9db3c608ad305b24fd621bea514b55b058a1cd9e0d93798c314c6ab33c8636551182c533ca7630adae677156a6983272426db3e760c19ba83294ec4d95b352ca9dc652115727a59292ed5162457e7e9aa8b2514a6099f6195a4c949b6499766c8c515145c8b5baec13ec52adbedb528bb58c62976a59d9374a4bba6857976b11b2db67a0c94976b18932ed4a4a6d2a686f16cbb6089fa5653ac765678ab2c24db3d692d6abac33f536a224cb13054d33db6176a50dec154696a3)))
(br 85
(k 8 16 0x6da9681c5463c7c4e92ad90a14e94a4292a14aa1283514ee7ab094b4eca614aa14ee32123454fe67c0c5299edb68c2b63d9dd8b47e46c741d8c1ed414e9071ed9a246c712a775894a27485254a514a60d044e8fe7b0c74aac5235512f63a0e6f8aaa82a5ca43d90749d63510f660b653d3f94b252629b2731079358c9398ca5c8eb6304a550c6fc8d035387f246c70b2b292341c9158a8c9fa9741498a2c0d6352caf49e3e2bc2ded683a74a567cac1edb220f2953977505261b27f24ca7c18950a340cee4aca5620ee5eca58a2c5836787f40c913648394a67a8cdf9e89309348cff272526c99edfad8b11fc60c0e3ead1be638338ee7f25ac737c6fcac3d98e83b186b232a0b1c21abc36b7c6fa0e8614e59551368bf3f23ec1286979638fb1ab8c5606305070c793a06a5a0e6b182465038a92b839fd469f)
(br 80
(br 149 (k 7 13 0x1192828ca6e10649aa681cdc56d06b67b13d3667e8f9b4a2a4aaaaa29489ed149e94d0347e5a18e24ee6c495b3da0a32a50bb2a4ad314a5b58c529519b0a4acf18a54e7a6793d6c8df9486f9538915e639be519269495267dccada0c1ca090e47cd9979414bc57a06bfac49622c8758cdf52c57c7d5ba98b16785f1b4cf365834bd4723) (k 8 15 0x40d3b1372954d8cb229ed0c9bda46c9034b2068aad32d0d7410b72be4627cda21c9f22cf6a68af334b15299e14b2d09eab73fa1c64c991651c8f1aad08b5e9626c95263827c87838f667ac41462abd19a42a9506454639faa518ea72a4d948891a2c54a7cdf13e459be6d294cf28d5b6313e27c7b0eaa533d5e22c52b1cdb27d6219eaf246c73656e28307103231b2669627b29440b3d5b550dea5897a9b19555414dcb9d2e2a13fa5d4ca598c8310293103733d8c749c2b6a6b188158ee649d2d4a26b3f49c29e7ea6cbc564a3a6cde060bd32a3256b34a9aeea0d2c4556e4654e6389656d1593cbcb11369495aa3918a32c59ebb))
(br 140 (br 55 (k 6 13 0x1be6ca3f2b12a5ea4458a7c2654a5e98abb14a33d4648d4b27d2b28d4326f03579be5e8996386322d1731d7683) (br 50 (k 7 12 0x2549d0932747533d4a58cac18aaf2c54a4aa44bd06cc8d8e459025eaec9bb5e54f0ea5b3e2f4aa40a7c479364f9234558e244811029f4accf5785898b231ed4d33d5a22c815d8b999e29abc8b154bb5297a83) (br 45 (k 6 11 0x2c4529625eac69115b6caca2963e67cac6f8bd81ac6a98c651a7c2953e2758e4097abb102488c748d1533d62518cd146af5287f3152b33c91364c75b9152c53d5e8529b24ea0452af44eb1d7683) (br 40 (k 6 12 0x8f9b267cac58d545898e9f0e22b88262aeabb25609d3893ecd31cc5255625b8cd2454a274b15347b33c67a957683) (br 35 (k 6 11 0x2c45894a5ea4429523632b68f9b267cac2c4bd81ac6a98c72f4c649a7c4e99e5286a208b26297abb1074558e6790710ccf5792341c7b33d5a20e35abcc724ccf5b8c737d7a2bd4a22c58b1d7683) (k 8 19 0xc515e63a94b12f447e469f94a67a6f2b18e5ed8c4c94a0f92263963550af10575164c52f6469baec579765897a2c4bd2966e26f0354ca3c3a7c09238922d95694663848b65655b97a18e7b17c6d19a1f95a6cc1d622bc51ac6a99b7075367a15b23628b11626c9465e8aa9f634255635509558d8e2a22cb9abca352828d5a95abcd937d9e4dc4e9b26aa0452af493a2e8b22ac75da0c58495535751c52247ccf958bd22cc75d94b2ed5324c4a98ca31374ae0651e1d3e2f4a5042528aa5e9469f13f8d24620eaf22cdf3199e52ab42ddb24e96252a2a67d549194a67cac408a55e9174598ebb418cc2f5223387b17c6d4fccf9587b2965f33d7641c6d17d3e2b4c533cbb0cf5795a5b8815ddcc3156241ccf569778d13e5522a83af5063d)))))) (k 8 16 0xb72a28aac51f36410eacead9322c40d2d5e518516b6afa87ab0d9b7a3f9322ca36394552d2f4d537818cf364bd31ca96fcac19e8b06c9dd2763a969323d620feb11accf5194a2f44591eb147d1554d8c579324e9462bd4a41c9b1275794677296b1a4e951153b93550d4993946c758d5449d52458aa638a9c49026c8a910e6313a54b1ee649c8719d1731f762a499314a5d485498e65b096331c31e8248583a2a6f6b19e51d84df2a667947254be562dd174dcc74daec3f86d56d8d60c43de5b2095aa8ca96b6562294bb2f58a2ecb128d9e5dc40cee5e92ab112a486aa62d06522dd5740caf206b19768733e3ead)))))))
(br 139
(br 135 (br 161 (k 8 15 0x1314fd5b058c66cac1232c1b3437d3a13aaf5189328cb4abd522c4a3609837eb3ca4a6a09fd758d2a527b2ac4b8d6662d90d9bab06828d9aca96574c2a572752d3a16550552a4ab2b1364b633c369aaadae35d6dc5672eb9b0a5398a6ce04367026552e6e365bf51292acaa25a4c1546829d8c992a6a2d2d95466347296ac8c94a9822eab3d45693346493a9fa7693a6aa2d672e2c55952ccdc29575458960464d65b35a426ea2c0ad269306e6544c9615815a4d928b5932854b126c93156eb38f37ec315) (br 105 (k 5 9 0x1675fd155449b8b12324f95e95415b25d8b7dae2b3b) (k 8 17 0x1b2639365b87ea6eaf2dd9f3b157579366396f4b1b32b2e615e54977315fd3756ca5454294e667b27739d8274d937d9e18558ab26dd453515f4598e0e562ecb0c547ba5a0c92a6e939410c12a6e761326adb76d1d5e764fc2c28f3396e5858e6fdcd6717364dfb37a592950438d849bc96569317394a2a9f8ad4649b9b8c9adecf545152a267a2b73149505fac9cde7652c1826fdbcb5e8e8aaaa82cf282aca97290af679372758216c9d37e624c7a63f7875195a8c4ee8aa0882a2ca096ca284d95b4556662a487eac682a599abbad8a299b5b629314b5b21829694666d253129295d2c66a97412e660cfe522b6b39dc9aa7ea5d84aea6d738a894a929dd854b505852d6adabeaca972b12b4ed41ade5ca4ab698a7e95882ab25bed8b124ccf274df51dcca5a92a09574ed9ea323))) (br 126 (br 105 (k 6 9 0x294529824fdc4588af8f9439489f37efead1078fa7a24a91d65692e62b5522a94a3e6cb249b9929493789a7621c6f37caf9189bd4d4b4ee2a136872b582bb) (k 8 19 0x615450ca92b042ee26cf4fc6a959a08a94a65a082d498256936bb1bea5b2aa0a532b468a8ae6aa235692e4a950495ca47a19eb137c6b2aa9521c2b49b5d8c721cbb37e56aaa348e22c584ad1e883ad982bb15b305777f296b794620d766fcac5cab2a0d54a25053d1529b08d6ca52a59bf2b5c5552d8a59ac9517a8715921d135d92995aaa8d32929504b7a966fcacabdfd550a32ec715790e1ed416f8bbab8dfa592b24cbb63a0cde09d419235508363b0e20d16579bf2b3cc8c4aca2aecad6c9725489eaed2b4fe5222aa92969fca549a086cb7d151135d9474b4fe6e4a4355b25c952a0a53234fe5aa125aa084f47991a27776b4a4d4caa9a5413a82fc8c6d1b656b3c46b04a49429d2f68a22691ab6bb1d52947c9d9b689b3ca7528cf2b6bb4a51f9292347d250b7cf54b91a4b412b26dca62ac9)) (br 138 (k 8 15 0x52cbdaaa9ba9743159388835cd3a9b89b4f4d55d5612c2aaa36966dcb42f42551ac7334c1aa828eaac72a4d9418d94a49fa96b39436108d93b26a5a7e6fafeba86cd85433d296aba7e9b5dc8c4d52747e86b5a7624cc392a5a55da29d494a7eaa5a4d9b889ed4d374fcb0ad74b1b33b5db4ca592aad89e9372352e8a48c4eb04aba4abb286a5976d3a089f254a5d06e23133d4b46f97650d4b41b493734cdb1b2609a74356e6256cdb52e52c9) (br 150 (k 8 19 0x12b36d3b48ca8a8a15f6f4dd7349c93678d526e64b3e763d882992a324d825ac9dc9d7b55ea62ecc78986490f6127454976c7192bfc9c89ae6948c76163ea8d5c958a6d59188d4d505324355762355a64a5723a598d325479fb64525414f451b26cf9b33757c262bbc3983570c164cfe26364bb19246a8a8cb3c3149d64a94c19592961482992c11828ccfe965653150446abe9fa96a9a833d12b46b642935f4fd4b9ee0c52e56aad44ce9832991b7cb4a7e2b52b2ec8ca52a52522a529919ed3f50a0acd161a49525c91951443246b4a62572aa649ae7a27691cf526614b92964c592549733d5d9314fcc96c864b05694fc608c929c8e5215e3798f235ec4fc4d37123ab8c9b0d2c52d374fb063ed3) (k 8 18 0x11356c6c89bb65575a67a94ab6c90d93054556d254a5924a565544bb69e349e99f5551c20b2b11cdf556e628d53af83cb04a54fe96296d92eca1b1cb616d5f52d7f554b9abea5aaac12ec4994b5192ba1b1d1a20a54cc457aaacf294bb31d062a652e867916d9a1b2baaa263a0d871b2baaa3735a55f14a67aa35514a9fd2d422842e7515158e66983550bfcf5190a1a8a523663298a776b355572feb8d86b6334c1b3aec6c98266ab646086a5a74914a44eb1491aa66292a82b64919b2bb1b2c1648aa93e9ee5c91aa76f14b4ee7a9309f2bd5a64b649d8872bcc191afebb2aa2aa93a59925dca5a727)))))
(br 146
(br 138
(br 131 (k 5 9 0x1552aa6daac9d898ae2a0ced826f8c16db244a6aab8992d3) (br 176 (k 7 14 0x51cbdaad5b55c55c4d1f36d5318e93959a9a26d3159a3a4e2c6aeacb4754531504a8d5c3349335532133412c7475356554cfe2669c3c2e6aeaeab3de58914d87976a99f967335752ee5259d1f18d4fec6b8dcc59cbb5cec6b7e2682054cbef2acdcd5ba2c8c282abd8d0b54955cc963acaa32d) (br 77 (k 7 14 0x2ecc72ad2d0ce3b98ed32e33743c24483aa8df2bcd36497656cb74dcacd0e1e286acc3c915c4bb18ac9da8fc5d992878a1c3c50dbe5495e69b24bb1fe24b88a2c3d2dac90f556525550f42d1390d7431e1694a262ecdf2837320c89e1d925055607f28cc785a3e9dd6485a3e9ddc55196894b7e6e2aab693fb9c4ca8ab34387d1c50b1ab89375584ab0592698d2993472bb3f282acd0cdb56e1f31) (br 59 (k 8 16 0x2acd30aba5f6756e465053f89a6e505c164467d66870f14387d1c8791a4f8a52a896ae359aea8e75246e0af29124250d1334cde3f5213171a2bd71566eec93129090f29b7151eb234d0f9498d5dd9218e69a0d8d2ac9f51c94ab290c3c57b257219287ee46fa4e87ddca0e34c7bc94734cc927ea19b6adc3e63732aab6ae2acaa2a98c934c9f26f0fcf89164ca8ab34319337da921159a1c3c9fc48d343d1321e96aaac0d0eba2ad0f4de8e2e32325e63959a19b650d2f91c3c9ba464fd274faac6f982c92169b98ed3b9ea44dda648a469694148c56cdfa1a82a2d65298790f4b71a226a1c3c87cdca8a8266cb68eb8853a3475244996359385) (k 8 17 0xaca53234b54143d47549324a5822a4992bca76492921cb150a34235524c98250a14919a6508d24cb541434754b3413ebb3f4c1a3a4e9b9a617b33a8d3f27f4749ccf9d85dd1e2651caca84c9a99534fd0f91855b7caf43db634d0b48c919566d9a641a8d27638aca5290aa46932421e90aa469d483798ea9266b22a495648db2ee52291516e5415488798f2334c69aaeb22acd394899255925913b339779b9595464e1556995664ee58d4398f790bb34c93b1eb294a84ca5642775950cb4d314731e270f48c4ab2451d4d6e6a2a08d3949321a6b121ea3aa6b22b263b4d0fbc837aa4993f4db1d495649292a4c9509948373)))))
(br 135 (br 161 (k 6 12 0x15b53456cc4a4972aca6eb1a8eb10fd5152d25abaaa3055794622d512e5be50464a936526eb160b3c668c13357358d4da495a3ca56183975cd2b5c992c5) (br 145 (k 7 13 0x56499524aca14b9ac2959054688d0c946a9574b92a219b5b4fd2f6394e5baec176ae9bf7925b492e6a266992c52a237cc1538a0b04af37cee14db3d443719eae5b8b1416b6cf0a93050a2a9132c74a697325471a0dfa4a629ab06ea2a6ba4fca356531505fa5253f5059b29) (k 8 19 0x17662d445db3c31642485764882c4cf29d52b793f22ca75dd45821772133c24d76c1ba8b1294c124c24c9b5bd5251b3cbb7eaba2f290cfd854a4baa7e90b059b47060aba4fd9ab131426d3e4589b47aee8f57302ba98a2c4bb3158296cbc56468e829adbd9e4fccf282bb2c42ecd567d66a21819fd7d5d4d53756555544a8d34a6aaaa8b04cf94cac18acda38cf19b2995b6c20d622bd9e3058a1372dc7749ee67306694e63d8e82a295f9fa4c5952f505769498a67a0e575b252d3))) (br 126 (k 8 16 0x58aa4792e4d094798d642ed625699a2c58d4ad52348c2b1a9ad8c5dd5c9daa35d4fe525449fa353111b295c849a0c85cac9129c58d072947cf3232528faf290aa295a16a390b27e4693f3e92ab129ccf252ada0941aa863923635546395e6fa7f2b146ad9186fae458aa65aab2ca177515c853d451f596922828d654a32e4519769faaf3794a84a1a262046095289af22a4c28d1025b952459d4a51f59e14a67a8c91242a9305571466da4327053d951a3a94aaf8589ba82c15dc8994a45b3c25765636435b48d768f9574fe52c91658589da6f0b3089aa88ea19b1f49883a63591a4b95888f8af56907632c69f326522524fac52144d1f2dc26e46874dd76d3) (br 144 (k 7 14 0xa3b3d31292c12561fc4ca5acd2a67e5797128f5758d2d5558e9392b29dbeab27e60a3e4ac60ceca92bca337d5737056cec49d8a5899f2b608568ca2a4b995b05760ef3b0bbadaaaa6a8f2b639496fc1427e48b14cf29e5625f418590b8985da3e85b3254c4a1cd9582c909b5cd3754d515da2653460a9aad26d0744e3e32649d5731cb9ada9a98dccaba4e58ab4a69dc5164e5354197c1e16d3) (k 8 16 0xa90bb4aea28fc8ca896254e14c14fc5095633cc5649590a4c8d2b4dd7660a635127f4730a25f4118f49919231ad493d8b9524c96094750d2398c2c3faae315492a4c951b3e5a3254719a54692ac9932da2b7c1772350d370c9c2b265164631e629bc2c2dcc791b269b8c9c2c7d3f96b4c32f53217a358d734ad43968c933cdb50cbb9ba0a2a55927eaccb42c279bcaa2c4952acc159a3053f4c48313b51d9a4ad1f60a5aa8c158e1595252d2e6e2b18a299b07536ab0b32460a9a83c7c4fd0b53454e14ca298b756aeda727)))))
(br 111
(br 159
(br 105 (k 7 14 0x2b4c913e568772b50721577246169d088c9c8741e1675544608838df0b5693ea8a4c498932755a24d3e1d4a564ca417a934f87e9d5931516128b3d2969b4650e52d2144c89d9cadd5cad2384791e6ebb) (br 100 (br 145 (br 155 (k 3 6 0x14e3d95e5597777) (br 171 (k 3 5 0x1135cc8b33c87) (br 67 (k 3 5 0x12922a949645dc9d4b) (k 7 19 0xf68b2c256a7a2b776d78add1b8e5debedb93d116adc39614f445ab72e8c8af6dd5f65e5660d530ee3195777a1a9c50d5d4ad4e3708b21913256c22c95fe38ad4652bc391c255b712a60c4d4e2bc8f2ae865259b4670eb999c14f8b65e7a8aa5228e165dae727)))) (k 8 16 0x94b1a96ad27ed2cab42c29d3749e964ad274aa5e43d0c4be86addcc18a5dc852d49e96a1d4cc39839b869af89bb995fb0b465588749ca74de864dcabb1aa620ea9a865b0a52b6ce83a8e6f2ae1621c43ace9baeca7a5a8c49ca74dd764e86798ab693a8d1a49394f2fa1aa61bd6350d53859cc2eaaf9d4a5a94c594a2a4a63213a8aa1c8cd654b96887316b395aa715737ae67797857a9c6794e7719e8795851ca5159bc0c6c98214e43e1d571a4c190a2a4866e454b2a168a89d033065a2be62a9c774de5605b5da1c2da9e5f13)) (br 85 (k 7 12 0x15b24c90a0e93c2c91a96a08812f6aa24298a4f0b33ca5a8329cdab424d0b6689329d4242ece19c8729ccf56d8c5568653ab60cf2d46543858a6316a742e061ad0751a7cc5ab6b18bbacaa0a4ca3a58d933c94a5e48d9e074726e63a0e364735068e9488751d2741e16ad9230f24aa650753891cf52128d9f2b) (k 8 15 0x14b4f573b1a7ca98c1aaab4238b6b9ad6a9ac6a5aecb38a3514a781a1747226399693f606485825668b2b14340c66caebec385d97ca1a9c49ee6ada868f11ab1c1e9642c53aaf03297432390357d87206a1d2cca256b5ae6a5a8c5c9825ec0d4310b51aecb6314bd33458e5681a868d37c6494a2a0cda5a87634ae33370bd488bd42d7631555958c724ca32f4a7173248ea458bdaaa44248ea4596f42c3aa7acfaaab4cb94e5de6ebb2162b44ab14992bd4ecb8ee315814b57363a6f2b46c8c2bcd6b99b228ccd3f44d9466d2a4bd22d5a41c29e0649a27634f8af294b92f45ea448394a67ab6aa25f2342d5b26eaaa5f135d863ace93a0f0b102989b2a713781d6c89946bb26e93b3e5617329e072d2b2a0cac40c9396a0f4b146b193d81a9649c668ea1))))
(br 151
(br 138 (k 8 17 0x4dd412851934c509568c9274dda69f09d26ebd31ca521635abcabaa98a831593664656d3736c9f50e324671a91155506ce9b9233b91953937465221a6b9284cd29445af4a73ad8c26cdb9b862d06baac8b1d0573aa97360d63a6ab615663d064627d2765d674dc9b2ac5594291a9e86a2c3c43a4e246b9ddc6f634ee17a772770a614ab5ccca5dd8d15563712a6d646ccc67a26e4394e4ed0c45c8d0b8c8579dc55a9c874db245ac632aee6c1af69b9275ec5b1bc831464d98f0f29d372ae8615663dcd375ec9b957436d881cdca7516c620c4dcdcab60d7314eb623264dcc57a0d872ae1626ec94b561a9d1cb3a6e4dd671a68729cc789ab61a68ca1c419a72731ca7858c74de46bb) (br 150 (k 7 16 0x835198e668f2c50c985a7a1c5892165288a929d30e9ba965595a87a9c5398e85aa6a5aec5a67a53a525d8a1a8385242a4d1e17cb15352d76538cd4a47962ef4539765054985ebc5258a9493d5397652617a128e9ea165d8ab53ddc8c8569929d1fe524a5761768d4147962845a1f4352d136c91934cbb32616c128614ead324c720c63aee7a31e1723) (k 8 18 0x64a6e6998a82a475d5d4a9246cd24698b646098a4c5b36918a8593791a8f570d94a4a731686a98bb0c7adac73d918a6c8e1629b0b4a491aeda7270c19498a1ecc1415b29192356c6cd0d7393d2c8598a6ca9a9194b59d4393d146ca521b25d98aba9e481aa6c12f89bb2541416ce66891a3282b6456e46bb4a51618d5da97274dd2969c844ae46399a614340d82a7a3881a2669b04754c4574c13353aa52ee5228a90a944ea433148c4d8fe5d8529e54ec162829cb92ae069594d5256fa1b04818e77744c899ec284c92ae065be8689cc44c6875b18753aae938a76397655c8db30f)))
(br 163
(br 133 (k 7 14 0xa2aa32b169649571527a95ac6aeaae66c64505314f48328ca0d4d922bc81926c18cc84314adac83cb14855154211e4cb15456495619aa109d4524251b244e99a51a4249aad4a0995d51a5093d0cd937314a6f0af2eee683176d1b2e538c7bfe1c63aeaabaae2a57cab20649aa7210ad46992db15acd60cb4b0855cc5153065a24d63afaab27) (br 149 (k 7 14 0x2ca4fa833118a3aa525d956a510e93b3d0707ecc507305b24b559a08529832d49d8a20c64a62a6a32635acc15d92767dcc3252d17d65506621d4c552846b158225a319568d464692c2acd059f0323228ac9544ab4654b3f4679832d468a5305074fe0c0a36794e62983412deafcc65a4b6a2535fa5fd735ee4f4319e4b573504b9a8a7ea0e9b1fa83d2d616492d9b842a8b2d3f45f2955b26ecf41d4353) (k 8 18 0x1294c4b9ac73721eb1c9c4d8ca8c856c15193365a15dac99a8299e60c64ad2f61d9053498e4546b29d3eab0c15ad3ebddcc2b6b266a0b0f9386dcb428d371522a96c666f4325a25b73a18a1aa2accb531445219bd4c2a6509572750535156a0ca52d52927173939fb7766ca32420bf7393d4d419884faf66dc842ad272724f5360856e5290a94b9b46cd946a0cc449cc729d26c187d2c32519415519885c95e55c54c12e6418b6cf94663abec515a8ca7a7e946cf29e5a2aeb7a7d2d15c69325771b666a7b412835f949292322bca329d369e8ab2f44e33487150c928cab8a915a69b4568ad2f54e4e98ac10ad26d8a26d4e4f49b4ea966e136b0a33312868ccd45945727e62a0c8498a2a67cb4bbb26c1ac636d21334669bcbd1f4a9566b6506cf2987c0c49a6eb9ac6a986ca829e96b62c869707)))
(br 149
(br 147 (k 7 14 0x83b64cf4f50b0af58db23f87b2977e56d8a58d9e23443a43655d945536168309aaeee63254d859cc54463a973d4696b5fd7b52c9ed8d732eeca4f855cf54553616a30cf42e5a0bb6cd2d935313da6aa743) (br 135 (k 7 10 0x129364a1916cf1b25299e48ca350ebe5948d5049f62a9cada86314bbc3b6e571b2ada5244c6350c8b678a093e792354e4d54550f6e772aa9a8ea29c9b27c836294b4b53150db22953156d6b48c7b5db1c608a35d94e3058a6c9735ac4e9829ad359f37) (k 8 15 0x6c98b0714542abea5a9cb7a96afb1cbfad73730e609675f55e29d8745b24919b248d9e53aacafa9aa5a6f1924658d23afafe1fca2a330b27abb17f9194a60a9f0e5ad4319e60a475f66cab18288e1f2e48cee14352d4255cc4c1141b5a96af96b57f12a1c8d8e42cbb29cab106af9922bc8f22cee5386d99c79484a355b3c50d8e5394529c8764957312866ca8aa58cf55992c1b38b1aa288935b2b3cc19bcb4464afa8491e5d872ad7f63864a838726ab789ea836fb5c8cc383d93ed0dff4f4b296ab53833d5653d0450d4567ad2989832d15e5194b2ad4e43b26ce304b4abaa2d357f9bc0c54972648a90ea51a8ac9539656547513a3aa9535948a2c8c4e94eab5545ccb4c98592312991993074c5b214e9bc8c29d46a11239bace53b2576fd)))
(br 147
(br 133 (k 7 13 0x48c25521b9946485156987718da331d5b91cf45845dc8e7b5154cac9b62ad6b454cf48e7b2d0d4d757f584c7afa92adaa6a8cc45cca364864dcca3558aad9d572ab5369a465c4a99a75527e0e326b74527a98a8b4d) (br 145 (k 8 16 0xc9252adab4c70c92854e45b6e638a7305261fca731d562862ff3d54543a5e3c8b11631e8c5db1cae0bb41d17a331c6629cc52ecd92b31518e3b8675b2ac8b770a5ddd570fe4f65d075cf1edb8ee15b5daefa34588314eab6395b5ad6352d37cd9ec94a2a9eb362b6b9d54bb25262a7a8adfd0f17667af28ae6f464553ddb8a2a86a8d2f1e5d5050f282905c7ddc853b8832c6cdaee9143c9e94ebb63a3422cd32eeb68a96326ea4a96b0aeea353) (k 8 16 0x43c9ba6b63129595516094a8390520a96a34988f652b62a127aab498931074e9ac7f07b41ec6d91b663b14bb4193d4a4b1d6d9bd18bb24d8d59459526c54f42ae6a24cbbacb46bdd6ee612653c1c5da953151d2c9b93767937adaa28a8d924dab1b2a72ed8d20f51a5d4c49929ad8bb98c3b11a8b68c90a0a9f5d8b9ac256aeea6d328a609196794b28db2132519b71959e2a586a234e7a156509a6648d32b8c924467651618a8d36094a9f1468d2322866e699a6525453d2d2a88a94f663658293d15b24d0669ae6aa9928794e55c548795b29d3f3115a9ea32cfac89bb3d15546a743)))
(br 145
(br 155
(k 4 5 0x4d44f62a5453d90d4c48aaa29d5a5dd9303)
(br 131
(k 5 11 0x5e5293164341242a9955b1cf5314d4b1d4462d2cb1aaa2e33d4c64345)
(br 99 (k 6 8 0x1464997a62ec68315baa8a781a42b1a44ad977a5961aba32bb08d12ca3b0961299432df5b57d773b8d94555b2eee70f) (br 171 (br 59 (k 5 8 0x2b4a9286adb06952824b706b9a8cad9b3052b637c8485a2b13) (br 35 (k 5 8 0x10ea0a166340c50d1a456828b15142ec2a188340ee62995b53) (br 27 (k 4 9 0x2548718d0305eaeca3a9a07730bc5320719) (br 19 (k 5 10 0x2f99453216a1ab6ad2a681dccada871971c170f62f15322d03b0b46a1ab6b9a328f) (br 11 (k 4 8 0x2e663115b095a988bb14cadb9a875315703) (k 7 19 0x63db754d03bfd8436529456c3a350c81d6cc7961a9a07bb0a0a6a98dfec258627a9161bfab65313550543b7a528590b89ab6ad09adfe2a81b76d1a871905d9462995a5fa98a381dcc464ad45a07c715368d614d50e378498f75322d032829a8de872fe5c2e4ad458ada9a062f18f22c8ad4d03b0832d4d03b9a328f)))))) (k 8 18 0x40c8b13d4d6c77f68c4f6c78b44cc7b374b15ab7c3c22d8f46a175f056d0d5b58d4b45b1e584ada992954d1542cb092256d6da362e064f55113d5cea6a8ab69496fa1a6b1522a82d1450d6f2ff639e8c989a0b2d43caca0b033bddc4895a81b1e4983f6c77f2a76f44c22d53b7903b1d6c969fb43141ad8ad506870f0a8b2abcd858f68d1a85aeea9d7d4f9721e4d5413288b2f4bb63cb19766340e7a116c943c2977f9eab68d2ad5a8ce1ca99454b6c681a9652ebe56cb9d4c585354f6a651521ada96db8a9dbd0bd1dfc5855ba9b1e81d7f0e87)))))
(br 161 (k 8 16 0xabaca830f34d371b2a5aa29e9fa85842ee6c2a7ac9282acc3e2b3111533c63cc53d819312825666223d5e1e304a7296a2cc58333c43cc9a69b6a099b159bc6433d15bbabe4393d54515b398e5c56332433d15649dc59d5367a2a60d5c33d15464ee43e5c358f2b399aab8db2bddca70ab4fb1e161bcb8aaeb194a81982aad7d4b34e262caa0aaecf365512831587931525519bcb436d136099a1a664b04aba6ecf9692d34ea20c5608c95066303a58649a6770cdabaee9bc649b2aa559a7618a937325350cf81a16ada9531455fb29) (br 133 (k 4 7 0xafa932d3254d11596cf531) (br 169 (k 7 11 0x5d93e56cb456abf31282a68bbabf2d9e94190b249688acb67a8d05dd44d95953d96a6b051114d45dac7514f65a4b4c94c62a1154db2481c14d3216433713d4dd65364a8b065a1b29ecde434b1a67ea2b07) (k 8 19 0x10f5ed7320c94a3288d8c18f6320d8328e520a362e52ade4d7398a424f45291929d83830c998982b2aa2ada7a5ddcc3065296d8c52a6253a8c43ee651860ca6c7672b643d21c1946b9dee6f4b12194af6d30a54c65290a8aa0a6a19a60c65214b4136a752a9a29cc56095b98ca426e5290a635129b3d129252b8a22afc858229d5b98b649eaaeada6256c9b55d1994957a087da6c566f030fda59a70715196a6a586625353115c875fc96ddcc7949b231d875de7a4c49b13656b148799296a42cf2f298b642f64dc3ca1a890faea425265a5752db589b2b6972919ea6cf41a7354a6a29e992aaa9b159b8c1295514f4b0a7b4b19e54582306972d26a94c56c613d45a9c2a3b759e5a81cdebe4a52d31c98a2a608772b50a1fc932ed36a5cdeaf13))))))))))
(br 160
(br 126
(br 83
(k 7 14 0x9d12d4c5293b91a4b4ca4d92956a570f2b2668af4a49d1a51a0ca4dc3d2b244f231d4b83c8c2bc912ec9d5290f40d3744c44ecb2148cca4855daa923a289d4f4db41e2ac903a4f48d5b4b75291548cca36e5658d2383a8416333896c7af87f6da0ea4992ab)
(br 48
(k 7 13 0x595453545895a4555234a522c4a5304f32309d1fccf8184294b29525591e4a951854a532b1529f22a8363aaca5a76a1a2691a5a2772948f2e2cb29568bb95c3c41c7921f89124cd1a466ca56260976595552955ad30bb2b6d240c8b2ed0f44d2b48cca3aaaaa28a92ae2ac9)
(br 55
(k 7 14 0x1d4956544b49325a95a9475b28a5ca850e552a36d313355948e8aaac2c2bcab304fe1fd9230526252af324eb1519a45485122608b234a5466a0ea59487d1c491a5a59ac8ab2350f54ac420d4743d6252956568ad648c94585895b0f2acc95486dc3cc960b3c18ea926ec94192912351d0687942a93255e2850f4d52d4a692bb)
(br 41 (k 6 12 0x1a6508ce4996596ca5690f359524579a44e96e56b2455860ca4922b4c12c4d22c856964abac858a16c72746b1fc58a1e8aa52b733cf229475555927d) (br 34 (k 6 13 0x1dc9b41d795899e79162569a496d244184f92241a0f15194952955646ca44e9225d94a3ab24253234b50616479469152eda62bcb72b5928b) (br 27 (k 7 15 0x1a559324d510b9ea8e4f6b6a1a6e0c64128ec727cb7b990b958bb31cca56a0c4f6429aa5a18266d949594d2455877194ad4ae1e50992db18e649a70707f949614f5078a8419dc50cf5072b56244c64cf4a3994ad4ad761b70f41d9e8b) (br 20 (br 69 (k 6 10 0x6994264c55290950cd3ba0f1594ab254ac4325299e8ca56a56bb10f48cee2d90664961328c99ea0ecf) (br 100 (k 2 2 0x1d4a5) (k 6 19 0xa507741e2a328ea529799aaca96942a910f194a554a5a50e24528ca9a883aa62a6ada443c7519537485355952d5499a6a95b591524911a69964589a54922a328c14a94b29))) (br 13 (k 7 13 0x94a46771949b4ac254a931e46834b4948d23c952a12d2aca92194952965231c7226a52a744aac4cf54aac34a92d310f33cbb328eaaab24528e2208ca4da5618eabaceac947234b5062c4bb5089b41cad2eda6176a5555451d5152b5928b) (k 8 18 0x3ca5aa148c4396e27c6690e5bc0cfe3988741d46655552951563aac3396e3295a95c3ca4b4c6da5618e5696f234b50648d2d469291a4792a54241c6521466a5555295561e4495a46969efc9f84396f03106c710e83a8d56595954d65a41e4651c95b1cb7878ad41da636c5cd312b64696a0c5492d418d28d0d2968f2a4952a10ca428cd4aaaa52aacd3dff6c55a6e4694289a4269a5a1776919e5d9954a3a92a13632a0cb29b455b6d078aaaa2c4755a4cf2ed496adac8599e568a5588791c8922c9760794da0e20ac4ad336b22ec41c550b33c67d7d0754a938719e2169ea747f15291b3cb2aecca3aaaac925222a67aa4694a465919233c84d8ee834acad19448d2d4a4ee32936959e61e2bcc72c4bb50898872248d294ac4c12b4bb6986793aa528ec495a655554524694c55928b)))))))))
(br 129
(br 166
(k 7 18 0x5a55d48495143b9a33150c12856f1f62ab2951c2a8a42a0a515794f55aa184caec91284ad33dab7119e8594b515698f94552c7d5a6f25a491c86529e9452855da89ab2b15b246b0c552922a90a9294cf6ce27b6761d5729d162ae9ea33155154248d3d4aea3632b6a888533a32ad2a52baa8a5652247614662b0f11f42cbdaaf294f6429f86b62490dce2b55)
(br 161
(k 8 14 0x12d42ca72a35d33496a52a889d8f91f5454e3248525616c114b53b028f929a8ddc58d4a428ea292c153da49aa7a8795194d6c9e96558abaad96985a53312b2b4af6ab85b1bc57632834dc5894e4ea8420d1f588994e94eaba382790763c69a6227294bd37aa8774dd354c49b12f4d6c698b1f6126f19878a71d4951329d64c543265a2bd2bb1abaa891359d824b485aa4c1b4864cb531464a8cae1eab8c922b6715a870dd9715d5729d46cf)
(br 176
(k 7 15 0xb4a3e4a4b131b9991b344a5054d6d2c131ab2a7a85a532d13d4a59a60d7455ca78585dcaca74d531a3a3e12a56aa59f45122248da1235966491c65291e55347d62664911e52a19f0f51cb1a8e0bc7720e1e8d548d3235822a69ea5e8fe7c464414c9524ae24b1aaa5ddcc97a6a44d5b87a3294d1d9a1a6b15a48d2845791a50a6451d32a9465ab15)
(br 151
(k 8 16 0xc72c4ab1624eb044b53264a9260a9c4ca92539773f0af31cbdac6cdad6bb528a760da4b4983311212a4cd4b49bd164648f5e5e565b48ad4ad65255822aa992bd4962e7e516630b33a54a423299a61582b494962e7e98ca4cab56469495155752ed2d78aba96aae14ad4ad82bb83f2aaad1ae471f176638b4cdc21ece515579b98f730c146d54ca51dab189aaaaf8b5ed632cf792ab134dd3115664dccee25a9936d8b2bb2352c34c92674ea2f9437328ed54dc5491a5ab1aae1575da528f94ea5b49632ab23284ab34e2a576633d)
(br 106
(k 6 9 0x157105abd44b5d1d3d47c91a5a8f97151d5dabc5422cb7548a92b4575195ecf157a896b1fe8e9e92d8f92347c8f90f91d5e2a1165baa4a32bd9f89)
(br 196
(k 8 17 0x10f4fd7b16dc292a4f62aaaa8b4719eada1622aa2ac49d42ccfa39dcaeaa29faf667d3f5be8e8733ebda7e5453f274cd2be4cb068fc710fa3a479722a82aab870bba389f22ccf3bddc2ee568592b58e4689a3ec724632555a9abe87a262ecc7959679fadc2ab2b615194f4ad4c9534ff166da9c41a9247d3f48ed648d1f2b53dd191541555c389f21c4395abb31c4a95a7f0ae3bb3cde15ab114a6695abb33c82a7436255191dd3d2b4249828fa52416323ba7a56984525553d2a23cac669a0cdb1b8a32ecad1fccf4f432a2a4aa0aaaa8a612295347c30a0cdb18e5d99f9b1763b2325c99385564b729856a7b1f4a53143d3f11f41c8d16215453349541444d31b9b0a4d95a9eaa4a3dbc414a533576568ed3357)
(br 201 (k 7 14 0x19a55953154fcafb04cf146458c157cdb478afd9d1336cfe4f99c22e8e4fddc274cd3068e2ac8322d9e22ccfbb9dc20e561b74789855cae468fb1c19e8fa648395b16a98999fabeb723e47d3fb39464c52d47e266d93fc5a9c989b39baa68f93733d0b4fc5d992ae95a98c8ca8c4c4f68e9b95a91c7d322b73751ca9b1a91c7d064fd37af9314d55347db757) (br 206 (k 8 17 0x3fd1ccf24695a1c87a56b72a6919dc94a329a8ad8fa475715f5268e51eee57c5199a60d1d0e638b142ccf3b95b47d0b27a56aeca89fccfab9bc8ca5638865294924652b608a5568cd2543ba56c10fe3a99e54ab4de2918247cde419b629765416924d456a0cdbab8dc19d4b51d0f4af36c28c125667c69134ad465ad4957caf1d94996ab259c60d1d771dcc727a5a4c9d88bb1d4cfcd87634cc13270aacd5cde451466397621c771a6b7458459444599c8cad264e1559ab94c415459692dc288aa62a99dcc754891d1531416b226a98aa559aba649690554ab24153d46692c59b6a7) (br 211 (k 7 14 0x4655f62c6d5244292b43cb3c8d4b47d06c5ec48c9195ce2a2ba9d4b53fc295b4c5195ce8a43e0a990a36793ecb8ee28cbb43b0ebb8bb33d6e5258b53ab46397346532c5845a1c7731c95416be46573a4b044c50636abea491951d5d415314c9054c49199e98a0ca39926d0b1c8d3d48547b9aba82a6299d891f42c3faec51b3d5a4c44398e3b99e9957cae90a9ad258357) (br 216 (k 8 18 0x169325594644662a44f0a58d59aa95959e8a82a64429925689ec55852cf454153241246a9ac69fe2c478a36793e2cebb28cd3438ee4ad0f52d1f5b891a632b58d4752d1f63a0c26313a3ab68fa96db27e67921aea0a988a290a37abb234c50543d4b51d1f419635c547324da2a4915a4cd15345568b15448f95d8219aacc8d3f52d134f4aac8456e429fa6b4724689a429ed74ad4149ecc5324dd1f42c7f33db757) (br 96 (k 7 14 0x9f28e2f9878fa1c8ca3c8f91e9599c439475193e47f1c6790f970ce28d0e4ad1f67082ac68e43d3f67a2ab7b2e771564f977771628aa3e85b1c615194cb16a716f94a8e8fa2a8590f2b59e2329926b492b57757) (br 86 (k 6 11 0x28d9e6727c8599e7719a5da1c5d99e8fadc4cb166da9c47d852532366952a2ad225323908a967d5c96b0233ed256d2390aaa42d23a291f48d454856933eafbb) (br 56 (k 5 8 0x23232a6ab12e4a53346692245852b1d3a555455d8c7519634fc3ea76ae99) (k 8 19 0x82a632b1953d46498d5c488c74e8a55492a2859a31ccf29d465cd134fd4b47c4c53236abe9499b2b1944c68e5baef1942854581b3ab266a93231331944d292429ea535d26a94a7f47414a2cc6ae3342a4cd959314fd233ba7a32a32992aa94971aea8e82a6264d5c6bc52aac2a8a35a6282931ab851d31958ca8ca15050a946532a513294a3254b34162993354991a7a9aa52a38cdaea0a98d5f8a490d22c8b734c5bd5e3254a925c835abab9c8c4aa2b3f4c4a5232a3aba82a6357152578b9274953695752eed325d))))))))))))))
(br 135 (br 163 (k 7 15 0xb0acb1557569484669836b544b0a5298d5c65d852b65a89a325a56f3065e4b662648cd305519bd0c22b2d44d374be864bd29526c28cd8c15b633065e98d6c60889e35596695e51b6c28d1358ec28cacaab95b90a6a15ab5d8e5f4b) (br 103 (k 6 13 0x4ad2350c2d916a715d9761c1bd3fb39dd3713f4ae27772ce909b682d5c95967584b0e9cb72b757919595455b41686af03c947579189dcde26bb) (br 138 (k 8 15 0x1635b5bc7f29c932de498fe5b8fc65e466992d48e866b1975788350d4d69d753114b50d8e576ae4fc9922d6e2cf3f58d5726a98d0cd356c31712aec8cdb3bd846396b69957157c4c8d5b36d4bb094c8987e09d148e65650649a8789c289faae97ab66da8789b094348c1dcb791ab66da96a1d8448d5b36d4bb08e6419263268785359941f48b6386f3ba6e5b9434dd552879710ace98b85586ba59d3744c8324d5b34d4398a6c53726b18ababcabb04cda19436989ad0d63a59b719) (k 8 15 0x8314d5858e5bc8c9bb4c98931256989e6d22ca923055d4c5438c99248c2654991b346f2bc31d8d584a749b044e95e24d829bd8c66d0d3fadb14b1a264c453da46092396e746515acd5292d334ea67569334b4a9a9f98365183310d3ae922c6b0290a5a60e150a1eca52da4293ac110ab0b352a0bb568d72114b5daa8cd2ecaf1765b59ac122651a7491cb58b292b682b2e9697956d37a694b4ed5b4df0a1774d4dcb3a9b89163644b9a6d7656534bb614d36a895d357756d8534efe44d2d4de864a6af51)))) (br 138 (br 105 (k 6 11 0x7d4656e9baec5dd8cc90b79daa6a1a3e8590b9ba0c5fd6bb3aee9b8ee2528caecc95b98f8b2aa1845304d3e275925dabca599307) (k 8 14 0x13e4caf6a5aaca104a98506142994f8834b4eaaf13e50aab3f1428b0db22c5955446a7e322364627d7b0a341d3f3f52c732bc9155855d4b4a94a4ea8c2760f3f11aaf64b042e51a08f474dcb7508872752d29592193670c77b4fc5093d1f0c9b3a0cde162792e4a13e8a5d4c93193131bc55c6729d1a2759250c8c15d31ab96ea3ac6834594729d2f304b0899b9a7b2326c4f573328ea4d94ac909d3289d9e936a15491916e4ca8444ca34c94ac90995346d64b142848ba9abd3ebb13e50e8e5d85467a4fec31328d4330e4edcd425cca336ca3d0d06226bb5cd8d5c54750c839698957483465731225d857aa3573350755634a119a50dc646465594a42525499e26a1d1c28eaa83054c4c8350e8e9f0914c8b28cdc556c7)) (br 105 (k 7 14 0x8fd34c141d2311f42d3d624adb499aa514a5d99b5525e91a9a838bba894d41e3ed50c6ab53b5563e5dc1416929a5e9f23c872dcc7528ad1dd3541582356632d23e29616a890b3255996d1485aa25d9aa42e5b3f) (k 8 17 0x44d2354c9184f27d4b2a5565952964cfc12a3e9cca9468cf828a52653f52c7d2a5564a592a312b4990751947b184994689caca8a5eb5aaf6313f55f26c0abb5523e9fa5697d1c89a7d56419692d689cfd2f20e5a1074bd572b0c5354cec1d2f95a355527a9498a83918b1ab641aa2c551d1f82b1c20f2b399065188d2ac839191f0732a54bb194b518a92b6466f11fa591fa694c8b29d82af1574bd194dd234692b5352f828a5555456493f4bd5715791c648fcb455d2f91a0c9da8e8fa570563aec4dc94aa3573552f9192312f9194ac72bd561535dd6c8c9524cb060a285494a4a92564195aab61423e8363892a4a5254854cacad55c8cc19692951d2b2e691923b5947abc867ecd))))))
(br 83
(br 188
(br 130 (k 7 12 0x5198e5795a4f8c15dc8416c9317721516a651a26cd2964f97633ca698267d4c931772393b649ea56514a2d6531524a3d469a15b4dba92b157274854914b374f531888c15349ecc65e2a295264b1514751f4ad336c303152243035449344d822a30344cf62a4c12c490a92d91ab51918d55859f0f) (br 85 (k 7 14 0x11504fd2d1560c3c608e649c9c3493e3d856dd42d91ec515acbd249960c0c8aa96399231ce4e2648c9196289119cdb32a74fd2c448932ad15919cf239922958187349b64878a493262b04a49ec8cc5433a32a5818a61230343ce62074b43e2649b3481926b18c11269911a2b5261e27c81a570fb496340d0faaabe3056340e321630f24646c7) (br 100 (k 7 14 0xaa92a62a8b530776292b23293630a34ead21024c92348b14195164cab4a6a627d255b22542b4bd91a6f455a5522b4bd29248932952d248a958303119265764a55257854cc519255b26088fa6d3d146aca0719247295a69a3660f151b2aeab25654b8aa8a8c897e5cada4897c0c51e978348d13a68d9306c30f14b42e5293893c0d8343a569e9b64ace61d529455468982755eb4d14a54554d4a646fd) (br 135 (k 8 18 0x454b2a2afd354a8d854d14635a2666da4908f694a9a40ca324d8256d2991a2a67849b052333d150ad54518c11eec681c64b1a269194d4bcfd9587b4bca619ec5334102692c58a6692a5b9dc6694ec20992de5e3d93e95174751f4fd2753633ca6ad70358c938c9e42929560a2a2b5526c8936692f5342e8ea3e93a9b29a97c6462abf2b19b613c9441e43cc8d5b3b83cb6529314cf9587714f0a48d034d8b5a9b038c96c8993f544bea68d94a551918992562a0ce30c0c58c8d8219c7326c93679231fb2b1029b0fa66d845854d81927193c994678a94844acbc549e45d9ac6c952b19185f58d23454cf518b12f463a74a32a4b0aeca4bf6262c479484912a4a306a34bf5268d) (k 7 12 0x12f95976aac844be56bfaaa4bd762b4bb93b64568a2b1c7f28d3f2be5647eaa29576fd12212144c335498e652f49b5dc544e95d2762fc9db25d84c946bb8a82c57581b049d0a53060649a0ecd12a469624e99ad90c14893e2657715132ba92683c84f319)))))
(br 181
(br 131 (k 5 8 0x60b248d464a5a2cc7063335a322e4e1b2914ad8f230918e6d99392766a2a24ed93367f53) (br 109 (k 6 10 0x9ba961fec6a991727119415b303206679038a9faa303c95682c0c8b52855c0c8b8a946cd04ca947b4565a50a0ac7) (br 175 (k 8 18 0x10f64d69534cf30450a326698f0b1834b6cca5a1e4ad8e2cf0f5bd4b31d3f4ad623242b6d95bd9260c9c6c982519530f3345253f5161eaab1f1227f2b2b50f6a927334c785c8c469aa14d4fc8b95c8d8e5354551e1eada9631e17831515152d304cd26f3f52d2743c5353f95a3ec791d8ca587b66cd552ec61472b2568fb555bc1a1673064a6efd3667ea594b6395b51e1f43182246b7d254d50c6ab4645d1e1e22e9713) (br 98 (k 8 16 0x1315a54d0fc2b4954893b231931533c1e4c98ca464d92b48e1e2948d1224e83599251a470e8798e061223fa422ec8d9b415872466a8e70f408874faec2acfe39a1e518a5cc4348914bc872313243cef151924295a5d9ec5194246922458188a8f6772c9030ce5d9ec40d9295a1e2349126c875dc8d022450f24643192258ce7b4a95350c874fb6443d32479222ad051ecee43d2a0f652a848aaad3ecd127a392795976204a52645d94652cbcb127e1e40c81a1e812560a0ee40c3c7349c1dd0a47921408e70355b0426d3e2564faae5a26252cb52b508bb1d491918378965591a77123b099432e144c9b26095156d2991cac3c8ea44d23558964fa6e1e4ac4e946bb1d44ac3e0ac7) (br 164 (k 7 13 0x82aa4ab2469f946cd11928b2381aec2c256946b4b2606a2b042b6a6cf6069fb1c9898227b234bd3181a8a4b67ed918e2c639cfca32ec5155a8cc0d92828c755c849694b94a6e988c7559374b53150bf481ab6a1a4633433d294c6ca82aa497a86adadfad5155a0cf2d8ea54c4d5b25e96d0cada5f234d9294b6c256e330f) (br 197 (k 7 12 0x31d0329a324e2304713e8a9304b2989438521e5547564a0a55ab4919933d246ada16a1aa69b226299365845365d3d2b6061b266c8d5344d0f0be87c0cfe163b09370f4158e1370f33cc13254621f034ed7699) (k 8 18 0x15b5353748ccf25211a5d8eb29364c9389295353f307522f482aa4c12c8c998864994a78512951571305695461e4a5715a5598a887ca5695c511388c2c3d232ee629b046ca4c95c5695645dcc72641552334eaad15664cf49e99ea124697a169d8d943e8633487b04cf9b8bb8fc641024fb664e3049d8a9521427f668c13354620a64902d9454cd11a3c90e668869f5d8b192195c8d4b1ec2965691aac8aa844ae4689c158e19a1ab4358d8e4327e63c8c669aa6398c532467f1b2489524e99a7318e6099ea31463993ebb87905485110639951a14d2a66d84558c94b505336c249d23d492149cab48f2e7712aaa9425589d649435360a50d4d4be1f2b05d9949554a9658942558a582cf4334a5255824e89f0ec592057651c64415524893a6688d5dab60699)))))))
(br 202
(br 195 (k 8 18 0x48ccd246529828ccbc6cc4448e7e41495ae32344c9f6388b32547246c75795344d232a58220eab66c84147a5d4ca99cc95ac6a315a9fc8db248d7648ca32ad9b2708d8ca5a648acac34b42ec6219194b4c92ace617f468d96d542bb5c4ab3264632627151196c895c652390855b49194aeba4de2a119de87dd287dc6b65691b35d2449aa7acd2a44fe4715b094726a9ed86ea0a995a6e96a42c924e9bc1485aac3da862227a299369595b235544d95b2d25656aac9ea5656c165f032626794a4acad2ee469b889a473d534a524745485156482faa4d93251529507508c955bf44b5554852f52537898979fb4744ef658519b1ab65154956e4656e570f) (k 8 17 0x15f0bb557428a903a992b41d3ab6c8d3712a314d91d4cd256a6364c7468d95bc645b8c5b693a242b4ea4714c5491536d1369d46c3c81921584f25861f052da9b9fa4c549242b0a936d879158c88a8d52d071d892dce92f4c9aac9963a69faba8b1b092f356db0fd092b43d2d4f60a6f05baa74d50d618189195f93a42c555445a55054b5b21768d1d4a52762a233435861e235fac909513ecd3c891a0ecd3f9222647912362aaa8292ad94e88c95b031fd821b27ea2a87a5a3514a8adb44c8f26ca74adc158eab))
(br 209
(br 195 (k 8 17 0xfd46a8d13256a3a628a94a2575360c8fc0c9898283a8e334b2c6c18cf818d9a9921454a6aea31e230354e32471632ee264be0633d46183213351514d95a3f038c9bc8a9158189da2681aa6a597c7b19a819faa520689c54cf96a8428abf9fabb1fa81cad1a336c4aa617a16a6a327eaed071fa66a068ccad43230d958d16246aa98ad957862b6546246d928e4e5d86cc8cbb58d0744e2a2ed4b0d65d90ea5a4323296b1977130dea37e9312b33f22a98cbcc19b6b4d3428cfdcdb063d9b74b296a4c8e06c91b252d2328e4e639232ed2731ca38192340c8191aad12362606c990c144be2644f0693ac6ad95b5253f91931526768c96356d6f95c3c4158eb1897c4d2b56e1ec190f918338e6ad65d6131c56cf4c9a8e9b0ce969924ccae06ab) (k 8 14 0x4bcb154d652572357c6f2fe5299e2d3a11a55a958af4da324ad9729b61177193cc3c48e06a2923938592ee4287c14336352576d9691524e8198e5dc6696af8c74fd272ed0345646485038284858a4e94a58a6cb7a532b1311a8af34ab519879a13430f1a5fa8d1274fd2d6c8bb8a9fa8185dc54fd2cea592b03918fd49cbb2cf03239153f47350cb68370315a3e98a4a9a505378d914afdaf88ab6440abca92ecfd87b2413e6d92ad9334c181881cac96a2a912c69f6384ca2a2f96252b1c7f24497a74fd3361eab))
(br 216
(br 174 (k 8 15 0x2b297d2c93929a589d46c64176c55d54522a4e8ea5dada8d8c9fb37048c0d21274a92a6d093ad90a95dc54fd46c8c50f2e95a32b09551c461662b0e85195b48ca751b0f22a968e2b694d1c5312636d5861e4a4aca530f14d87a5b611b96945187a5b31d0a326f12a36483d64e21c4f227ad9b095249d3d8cc14485452ec9112a9d30606131a58de9ba0e91b1555415b2176c51c49541e2a58d2350c5b8de82d3561878b77eb242b6063fa1e6394344c2c92a5b23d11ba8a5364ad27491b34c14c8819e4671fc732da82b1c27d8e9d0964f95ac13358a31c91274cd6da0eab) (k 8 17 0x9b2b50719a83a844d95a83aac43cde40ca32744faed1a40c9d3055633542991565092f41d33891425861e4912d3f4cd1fb3d26d07ac9e427e1e2b51a305565092d304cd19a60c9cfd2c30f3c8c7246fd414acc3c72285152c30f24da46793133cc12c2c9c565a23446936bb2069fa5a90cacad91881ac6b4aaa6d94456d64674b5235584d95a95c0d3b26290aa3132b723878c121f2333d0782b64050cf52f44cca4daec7ea432b24281ab4799186ccac3ca6cad8792b4f5074c4a182aa4a68d95a4fd27f2db092d8884ebf4c14468a4b545366625152f3528fd34fd1524b5b2609fa59256c295b3190898b653f3f60e1fab4a629b41e2ac904fb1e424859a55451b1a91c9c91cfdb231c60d8e5a3248d48e2a8793f2629f9695666e95d346cad26693d96c460719))
(br 223
(br 174 (k 8 16 0xc9d1d635549ba5ebb27c50d8ab2aab2b4448a9d4c3949aa9435852b96a321d4aacac8f2a4f21ecc98eb151aacf1e8a54547b12d7f49ccf23866953611b254d354312f584b16296123eeac59e4a30f1766392b2ec9f909214bd3748e0648e4e48ca533e1f0505da2b234fd274dc91aaa67a2b2d13f056c891c853f455276394b41537256a6c8e062864c52db0a339315ba68d94b6c2a1cac752328f12bd4a62a4ac256aa61e4acc3ab294b4234a0f235a44ad0791d2d551525dcddfa8d21694893b15551169fa55b2254c12ee2a2974d297432971181923233431374d5861e2aa75295157eb24a18a1ac27ec3cc741f2618a6c922315834d4bc87d0cfd36d079584ec0c6c9cc4aa0ac71fe221830343d1eab) (k 8 15 0x17663c4c33db35315a95c0c67a8c1b28b2bccd2eea649d464dca69be07190d920489a324daec96a427eab481ac2969697ecad1b230a59eac29599e9b93d4ae968383f6c2bb41c96a072b918a9a471529b0326632a115e52c62952af1533f6c83994691b664e5d90748d138a937455231771328dfa25aa6a62ad65c9fa629b25a98cac4569b1981b246c98e48ccd31e420e6d92eccd28d2393890ad296cad7527aa8a6b1f49d3748ca3a3e6ca7b2f81c144f49b31d2b818a691a262570314d2333826657033992358cfe257031fc7348e4eab1632631356d23569235355b4d8a3c4d7f56ec28c93f56e570f))
(br 230
(br 195 (br 169 (k 5 8 0x28b2344cb49114893148ccf51c0d2111564a4682b0440e329ba469095151e0acd) (br 137 (k 6 12 0xcd5095664a064fd478794752e2b6148487a923ca5a31d56295156492352531454a550bf49f947879614c62b2f0c7559422ed0364a0b11) (k 8 18 0xacb369691b1925a4662a7ea848a92722dfa45576c90e663aac97a570f1379d97b2ec83b1ccd3f7066d8c946616415073069649d0bd98cfb1a1ea31425599212b4697656b6456aa49fd64ab325fa1b29f92225f2b63a344bd8e56aac7eb264259c7ea2c5dcfe4e11abb2ac9092ac98a8a2a935b29b514bc4fec2ad9371587c8c9eaaaa496556e7ea5a8e23569454b4d94a5a5648ad263ddd0ba691f21f374af4e51d4b604c2a2a62eca5a515bba174dce95b51d3f232b2a16bbd3726525634fd472b2b7d371248d2b52d4728e9ba969ad36fe21f5b4fd4b51c4fd365693f8ca7b4dba96724e51d85972f6a3a969b0a964a0a46956ad14b98a6b2b2469b95682cf65e48d2d2ac54a9252a848ab25fa25aab0a996a84639470529aa4b2495a6eadc662303))) (k 8 19 0x12b2dcbb1d45ba544e9c42eccda9964aa86ad55694b7428c9555a519348b714d8b2ecf30f2aab4a5b2325e918af2767990aa2a292396a4e48ca587c1494b82a4891206ad226bb2067ecaf42484316bfa8659d492b6149b3892326e92988d61e454bb4fd0322a6859e52c3e6e2a44a47591ab48a85f33e1ec520687cdcd22870f2a53aa9827e2a87b14ad54c43d8a6ca763214b032c252c3e0a8d13f10562cb5b229b230d2829bc97a8737818c51c49530491d35078a92350d7f2877553561878b77eb2450c5324c731fd2393a2a2b4731fccd2444bdb29d8788d254ad3349115a4a99a9d819fa22a48d8a82c0c7f6090f48d2d2c69198296e84669156287958982692864660629a26918fa4aa74a3c158eab))
(br 174
(br 85 (k 7 15 0x1150994295a66c3c4295a669cc87a4e7f10a1b8c93395a2f90e398852b4fe48d9b0319a64bf4254db27d0766a4448e4e33d23246cd818a1a5ed987a2a9d0ad15b75524992e2c5a46c5818fec112718a6da0e6718aafa0e91966564552d4652250c5344d634f8516c2cb9dc4bd8a4893a52a6d2b28629c661ec7) (br 100 (k 7 14 0x9d4a42472762aaa2747d2ed458292722d2a9fa5ad91075351a27d32549272a48b4a9825dc544aeeea997f65c52e4298a532b979872566f52e2252c93e2e8618aaa8fa4aa0ad92bc28a44c1b0c0c8a846b15052547d2b5b2488af4e881b14ad5195240c7348d770f12ba2a2a116ad164ea3e8912ed4afd) (br 70 (k 8 14 0x2b64648ccf5550596b6425aad51c9fa5a4e48d8e58d5551cc757c8424ea2c8c7b6c9234dd319094abb13e26d1928d7663854aee47150c7464969b37dcd895c670e2b6d2aaa969b95916256a8b612574d9192333ca52c60b032461769bd3543959292da58a0a77b088aa52adc8ca1e2c52aed36206af274a32eca612ad928c54916bb2bc40db25d94654e1c579a55a2ed438cc3c2ef42253a187aaa4acd0c8e6e29ac4aa290ab2b4c8d49c3891ab4d531cd2fd) (k 8 14 0x12b27c8b1fc9928eb1a565d96ec51d46097663a9431cbb628e24a8ea9d2969fa8a6c8c196b349f95e624b8cbcd5aa9614ac54d0e5a4bd438c8fd2a52f0a65de5ca19fb2b145c7ac6a6d84a1977193c8d4ab49b2a29498b2b0e2b1a9b6146458952791e84de7e9695f692337f33c14cbb9593633cbb8c9e48e1aac7334d92a4bb0a65d961c59e4a227cb1ab689a46770ee3f91f851b29498a67cac518c6918969b29a97a87192dc3c0b2799593e5d9454dd134f5214bc97c8e0651c9f969555849bc0d4348e4e615614ae1f05))))
(br 76 (k 8 18 0xcd24682b6464c8497c3d150938e6c9245b24f97663919584cf819132ac6492b238a9611198acbe1f591b2a8a8a564c736c9f8aa4e304c788a0f9b0648ea5698c59819056388a983032b3534f90385051b64af2ecc1455921b2c9509213060a40ccf8c8ad4652b87dbc81a2a1d51564903365454860a26b614be1ea927ab898256a42c2a324148d2b4dd903d2ac685b1c8136ca92a69fb08d95150fc9959484ad464aaa0aa8a92a2d8712584b0aa487946812a69f31efe4f51930689aa685d86ea31d3120663a948cb04cf88cb495a3210f5daa4a321c95469235353141e0a27d42d5) (br 62 (k 7 14 0x284695a4d932467911968bb91956829933d20a648d91e52313eab246adac6a6c3d05324cb6111362d0356d23878d93f47f2ed0f64921829569b1765490356d2387845d54731fc32b04a91d4a564a0a1a4c955ab4ad92d43e4652855bf52743cc9af9b72b24e5198263a7e48ca37ea2b07) (br 48 (k 7 15 0x1b25f0bb89a06989eccf295150c62354628cbb304cdc1828d1ad92eccda98c2ab34d81c642067eab4c718e7eaec819b28ccad1b231b24bd4d569234bd4d4da568c92b25f193cc3c40ca348e42b4aa2a28c13665a28d239392b878c783c1481a2a5d8a6a3479204652a50529aad6c9823646cc86224f456d6569484569469ed25fa2b4a93f5153060ec909d3060626d2b879131ccfe52483d658eab) (br 6 (k 8 15 0x2276928ccf2b229a889443d94a6799c97aea88cb5598c9e44e8cd3052d378d95d4cd5152143d694b5593cc149f92344ca322db2578d95d98e2449d366064ae1e4c491c65078aa846c95a366c2454514b5823662224ed91cd15838ad27515295fac92c29886766d311452d6c90f2b459ac8d91ccc164aac8a8ceaca5a2047b1fc8f27c7987891c9c63c0c9595b0f1aa3d11c8c9b25114a5b12a4f90e6f8282a52d60c844893a54a5ad92c2a6c3c2a94afd455922b2968ce6a94d852621ee2aada6e6794a2f15e629b652cac8ac1d42304d9145593255629) (br 20 (k 8 17 0x2c3311fa6cb3ca52c315045b64bb336a62548131ce6c188d4454d8185da3546079a6c0cdf1925615293a06d9454c70a5b0a5e2b5fabb152819b28ccad1b230b7c8d5bb093b56d23568c595a3225a54cad193cc3c31e066ca8a19a81cac9f2b6422eccd0b69bc0d23939612b52b87c141ec5f295761a4ea295224f8590e43399e791a42899ed925a82a1e91e5ca62a70a36c6c9ed890be57aa427144a59591583a844e84aaa4732c691c9db25d92b464bad3496d86065854d879194c53d8a828c8d48e4e57b653f4560e2065dd54aa9d545091d667ab88ea8397b1513a48a95fac9192257031cf3640c4fb6446964c9c291340eb2ab) (k 8 19 0x12354d8344d0343c8ad2c6356981891b66c6a598e66a8a14705235233264248cc98a881a46c97e931584654652b87dbc31d8d5a4cd81a2a879fa22a51e1f611b2a29fb1122b0733e6cb0a6288905126d24552143c90c163240d1564e14668c13364223492334b243c60c846093b15334f230abaa2ac0d35075a4a6cc5116c9214546ccf531585922be13b6521a494481aa643d199f87e9ee9a4fd45484fd43e46364fd989232c24dc3c4da7ac918a5859a63c662a48ca32bd3f31cfd4560f591829e95a4c50f18a6695ad93256946549b091910b597168fa56afd874e153b0e853526359ce84093ed940d6943f262b51927ea2a9361c498546481ac642ea761bf9492b5854f51914b89a1659e4659d6981b0642ea761ba903334d94c4c133e220b2c9524d97ecb428caf31d0f18e89c554213ed931cbb3360ad5))))))))))))))
(br 76
(br 188
(br 135 (k 8 15 0x2568ca745796ead25ecd354a2aaa3052a484916a9262b373163575352b4ed444ed359f94524c8ca76621f49360d1c31d271dcaf2de46355554d67e5d535356621aa93aec66aac93ab4be2b6b788d5d926c72763bd5c98c9cf624c7d60b64146c12dede918c117c66ac5266ab14908a94868a256eaaa8ea3e95a515775353a2c66a628a315aa96ab3c1823ba34a8a9b6915e6297679554c9b9827576649b2629823555f733294d56d5752d5116797d1491ac6a5aa3272b33127e93cd6c211a9d9dd3731cb7126c54d863a8c8324d5b58cdb40e3315) (br 138 (k 6 13 0xbb2a4d931c07ed55d98a608b741c644f44798e4393a6526d764f477bf8c1aaa328d0a52748d48877b18acd54acc653eab29654ade0ee47abc652e69e936bb40cc5256b2b4851aec6112a4eb0632c9) (k 8 16 0x911649f18a8f9262aa83107279189f4ad474f44e982c58284a9aa52c8441a74c18c91942d239fb1c24e0a8c84dc8545123535314e9aa83097a4f23218da8d09d354a590c658e485379faec31caf10b5192727558de295371ed0624f1f51cc50bb126c5ad9eca524ec18288ca6e42e4eab1be7ecd324419762bd5a16e54a0cbb2b64e28a88c1d4d177233045d8db83895aee462ec9360c860a19e3d926831529f244ad5589513b053321dac6c564893c8c55cdcc99fb645b8eabeaaa4a9723e9aa2547d274a52b5523344eaeab499a90982790ea3b356324dc2329d35576aaa5656c8c6a95a62d344e95a62cc421cb72bd7662a941d952c18283d99e5299a8318a669643e99a549829f14a912dcad5582f93e3d92a3e87d56b64af05b947592b5b2a5a3e364fa9d0b74a93ab494aa93059303)))
(br 195
(br 181 (k 8 17 0x10716e5588366a463352354923414a145c9d571164ad15918e73f24e45b04304cf9390e27c6f21d9aa308cc9e46529829f84fc9c872dd3f6c843a344796ea13249392354c734396e6aa2c9396e9baa4284c9a98869f8aaec91aaa829132164ad4b5c5636cc8c6d1ec82b04a512b91b365a4b5239f86da7f7342cab64d1308d5dc8e2ac70c727d93b98b7b1d5711e5bc9e46b194656db62de262b6c75bcb74de570f0be2ad0f65d1f4f82e19a548b9255829f238de56c82cf5194ad1f1526789143d475d91d1e21e8fb38d5ab8b127ca328482a94c92b42350532576b90fac1438256a6aed0651c8d5528491aac25e5c9eca35d8eb0543d4b6384325e5893ebb33d6f03) (k 8 16 0x234d93246399b05484a3a5f0f21e55a0f1526e5d54549c5357663c563218a4e92b1548503649155461e82d648298e90a1e8a93d414ad44507ace6c4ea42669826ca7ea2919938bad662b8519241e0a20c81976c943d05acdbc9195946616a388ad6521216a5c665ea89892c6abddd055f57127aa8d4ec22950588cb48599e6c9769f8d92eccd938559933d26d078a92b878953355aa911e838bb18a5c9531531d1a31d612b52b8792318b4d41e0ad5))
(br 202
(br 181 (k 8 18 0x10548c8c90b2c65a9fb34829429195b4fd9abb304989234153ab198252c91d251108d2b68a6acc4c196923149a29ab2d9fb645b8ab48d056389194a82b1d195d8a5a274747d0b60883a0d3f2ad9b211aa16f192aca1668c9608564b7a5b249ba856110e27e4e5b9171924ebbaae9b96e54c8d764b45dc8d8f151765198e60a2a0c79ea56bb2b46518e439bc792de46a58cd454d95088acb5235585193f271dc4fa1cb76495350d4947ca4ad2b0a432351c9e98b3123e62a94c18292722c91304a31475d98251a1c609dc60ddcb78cc0c3149d2c4cfad8a4d6db25155752caccfd19484a1a97274b53728a96c8d4d8a890a4f735851924f9722a93ac28cd0c97a6f5b2b6b7ac6db26eb3d2c276629babaaaa9a90c4e8f0f) (k 8 13 0xbb51d0b26e8594742d5696a0a4b5231be7ecd1062559232555254b755a0a554d52ad0596b6448d1985a8e2ad2d415b242d8266c843058a3a93a588c1679476c85265eb0c8c5299e5baad194167a15a41c8d3746491a3296aac9092ac985943356b7032d25cd3d3565a4dcab4be62b085cb04b70f2753163315097cc4a6d85198a8b4aaaa4a32a1ac72f5c5050d933d15b0a5723ad92748496ab51920ab6d868f0f))
(br 209
(br 174 (br 135 (k 5 11 0x91a9a9f8b749db22f98a52d6c9396ecf18f58d4db0a428cc548c93f4eec347) (k 7 19 0x17d4454b1835f19e832d2ccaaaba88731e5a1366791f6b585575557f2b463cad0746c8c22b2d46a0e6f0de1599eaed0725a9fcacb0d56467925685846c558d56d3da58c1336be2b303456460d227c0ccd378c714a96b350741c641bca520d07a3891c9d03ad92740e7b050a39396e3149516f156c92721c97ade062547d27582c92063995e4850b5153f40c41a7715639155ba0eab)) (k 8 18 0xcd28c2ce7f91b36a587f28e1ebb20a5099222abb304cd9192b18e1e8f11529b3159e1e9f17352cc9415760fe8a896319031cd2320d9e4faee4e1772733e4228e6793ebb878bb1cccf1fc4f99f272077759d821069f1bcab2568f66855d1c6f17666a7eae471464d92d47d214ad564b5060e236a16b1cb4a5508418ea4dd5427a329ec4f1bd063f936bb4ae4617651c0ccd10645a4651c9c4b56395b2eb993721828a3ab7611769b4ae1ec71231bc835d8c960882a46832858e02c83177236c891a0ca166a1c46712454c527ad947e5e20ca158aa64fadc9398e9f88b31e2b07))
(br 216
(br 154 (k 0 0 0x0) (br 181 (br 129 (k 7 15 0x13f1e5765591628cabcba3e7f176549b260a3c41a1e9f07b12c635d93a51d9a608de334c12a466983574f83f91ebb20d9e470795552d3253e274b11ac7f5591620ab1294b92ad1e0f6ab20c8f679dc2754b468831e6322b60a508ad64a1c1768328d4d4c64648d5650a961313e97250aec91a62a3a0c5d9d60a51d5b256bb87b1c6693d47e5e285055893eb7) (k 8 13 0x1475bd5b29691aed1f42c58e9a88a62a898249d5752d3133cc1968c91ab2d9fb648ca0a509561ab5142ca51ecc19692341db2cd0b2649272473f28db232482b65764b45455b4f50655c8ca39770563885c8d0756cc1146ab66c845b8c96095248ca92dcab25aa898245c9ca1668478fe8d0cac916e8b1921bd469f2a5764ed4344c8329689a864b6aaab15b47d06489772363c542ecb1a7c5d88ecf9384dc555b49e6e314ad0c6c12a4a314acd3b8629b36f2875b0d54b58a6c93a58d1c9db26ad89b9187b95aed8e294b127d6f0f)) (k 8 17 0x464486468289ec8632c723290a0acd3249095628f21555514f60a55592d912742d476390b4c4c133db22a282c8cc166cb41ab2d325b33f28e379060d553274a2a0c5b1bc419e646a58a8c8e6e22d2d18a4a9e46f162609064ea363213e4195ac555545254a555875314d9255925453d82c0c5fc52e3347232a8a76bea43554dd1a5849b464c494b5563571918a6a329f2455623252936bb3149d254a912ad9305931514d90a62b4a3248497cc4a6d8497c662a50d45b78b9d35895fd4326d2b586a24849fc65612b4584bb979aaa5232b0b3e8f0f)))
(br 223
(br 174 (k 8 19 0x5558eab95a5dc8d4b4653728ea8c144f92256aacc9156217233065acd20a64863aae5bc8cc133e5ad9156554d5304ab6ccfc414c920c57946ab16e57c8db248c835d84748cab66848aad1920caa9772363c9c4dd762eea3cb46941447c8d4b18337468a5c6523414f22a28cc8d4d4c4a515791a32cf418c528eb136463c2ccf2dd56314cf42d9303161464de2ed19419199b883232bb918bb2a46292ad9232ccae298b05922faa6a7d6314a91182c92a48f55c54b9ac28c8bbdcc8aa9b614ad19ad92f40c90a9a9dc572e4871a55d772c28cc57064ed5552543b78a6a467726c9bcaca6d86a232e50e32b0c553f2968f0f) (k 8 14 0x27a8c842d8e4796f233065a2a2ab9fb34a5a7aa8a6212b638ee5bc8ccf3065a18a6acb67ed924e45885b054649d3748cb75d92d48c5dc158e18a6ca3eab66c842de3228d56508a322db227cc96093749c41a1cb75d91314b89aac5dc8d8f1512f3356e2df1356eae27c775fe4e5bd97246bb56d8e4566e364b9a8651b04bb31ca5a3c3c2acfe8788faad0f4f8ab10c419563fa7c8b33c2c51a3c8de55a3cee18a82b6455a74bb21e82a4255b356e2ac5dc8d0f52d8e414c952d0f03))
(br 230
(br 181 (br 135 (k 7 14 0x2eccd2e69595b2b6ce56d4765cadc652b4789189631aec8e28c472568f59d3e1b65f0bd6711d9f271825199a4553a56ccd629276c95bbb8a922acd2968e2b4a929abbb059e7719a4654d8aab7370d9b796f65e2a2744fac4c5ad8819942f14d972b6a8cac9b5d8b0c554d4fca5a3b1c1b5052856256c8cc565e20689c553eb7) (k 8 15 0xd916350d236c9172719a459925493b152164585bc8d436ccfc3b93e4392717ccf21db2a309f28c8b93a7ea5b0449d3f1e4a16684faddb211e4fc9c98cdc872de2abb28e8f8bb59d2f52c58d07272ad3f2aac69571591942174d50daa11e4c127a8aa3ea38ba52aae5a2564aec6518bb58d3191c9c95a8f2182b1c415766691f11c1bb2e8f9fc82a32558bb55491466468f23264a7e4e13f271bccfbb882a4655993271bccfb388b334c128c8f1929f3b91f12b2b60a509936724f97193474388fa2b2f142b11a49f5b81528d4e98255c8ca123e509823c94a174a555cb42ee4695a8ea69474ae622ed471d54a60c158f03)) (br 55 (k 7 14 0x90abca314666c3c2c55e4f91ed3c0c2872f4ee1e64a0a8c8cf4165a4b53f95d1c8293d4565e3053f4569a43ccd40e873723264a5a8ab2e4168e8715b51d974ad51878f245495ac30f1a51a5344f1a6323152d51d514f60a2c645aec6341b1c6ca7f07) (k 8 14 0x90d5569177194b46292a7907d314f30f24696a0e529073cc149fa8e5dd0ba6a5e8896e8390f28cb149aac2753e28e5e4dd0785b24a58bb4ae4623296a7c912b5564542a923578d24ea361e3052143cab8283da2b5523c4f5154658e54aed0729506122ab19f191064f8eb050da6ac3cf24f5975cd1141c4ad0320e5e88a0f7715a2d18a591b260a1f61648dc4a9061aa79878d529646545474f60a13e41b1c771cd0f33cb72bd5621e6aabc27e1e82aecc1468d92bc9d6152d1f4c16494c49d7731d07468b6286838c857946549a49d22a6794a8387923454a533e5a3653d2ee0a364bb27592254f28b)))
(br 181 (br 135 (k 8 14 0x2066dd6d734ac95ab656d9c51d5bb095b8ca568f0be1795bb3b3c2fa2a28f2eb3a7c6099a27d4b206258c64fc9d235d99e4718a5d99e6cab693cdc1fc9f8a946608c128d3a4559a13e3fb049d14acd628ab274c9304c52a4ad206958fe9f6c8a93049b679dc2c49d366de1376f8a858d852b5cc9b316b62e7235bd5b0bc51a079727e532b6a8a5a9fcac9b5d85193f7325f6126e8ec70cf1b505285621368cc545da965e20689c553eb7) (br 129 (k 8 16 0xdc5d916558abcba3e7f106af8b1584591d49110519919568f156649069f15a5487b12c635d98223cde234832aca13254b55d3e1923daec836791c5492266982518752451e4643faacbeb253e77095a8f05589464f94252992194951f58220cc12857256a1c5d99a4f4a5c7e5e19e83414a1588d22853eb718210ebb28c59e7aa2a928fa9a839194223f235591f48e961455dc8d2b5354728e95cc428d76a53060ac7) (k 8 14 0x20a7328c83a0d432c627b671957685c8c3f98a8faac918da8394aa117662a16306329b945829072954251d1f559513550b216a5246859ecc1968a11bcab9fb3421c77918da31c773d84397d462ec7d6099e193bd4c4a6a2298e64a6a23631632ee4651e0b51176b7a16614d59886d67cb455b064e324274cda28c1629ab2d9fb646c9233064e19282b651619e85b0546414464c54688f8289d36592c15d8549765bd5b2ed072329691aaca39231eca55dc158e107918f652a0d370b791cb44ea5b193053f14747d8e93946ab66c8448d62629565b85896f1920e39946ab2859a146939169f23227662c96092d324466a651ac6cd9072719f230a34f953370969463ea364622c9f64906872dd7630489a86aaaac5646d2965aa1122234a15dc8d8f15))) (br 55 (k 7 17 0xc5544b128e499195da16c712396a8acd12b829566486390eabc8ccf3065a20e67a93633068ad90ab6ccfc18616adaa29e8ea3f87f23d8a48d5b4c4c1589232b4c92adb255d4767c0c5658953569545214dd314692a5287520e3227ca524556254c5649236ac546c8cf2c4d95794666890d6c90d45154658e15e9fd6d8d5beae4bd05535595466e4b5214668f0f) (br 69 (k 7 13 0x1834b20c5b9766794a4789120c95aecad46c8caa8c6528d940cc14696c5d907294cf41c646c8bb566da1b6af28ca9348a94e8d951d1533ca5418b12a452a0cb70f2a22ec836ca7a2c4b7050bb304a94693d3659a6a882528d94a9e42c9724aa0a5293a3655ac9) (br 41 (k 7 11 0x2c4b92b4a5136294ee3892a24d07190c72dccf5d94a2bc97adcf30f093356b63652d9ec142755e5898a5684d92aaf2b4c56c8911f5820fe6d33c369829f5da3451c4fc2d5b216936399e5b94756ccf0ed5eab1825d91596915c2856abca2a9a8298abbac8fac9) (k 8 17 0x9f1d4bb22a818c72ee329b9034665a83146454a5354c53c8835843be5d2b464b70f0c16c98a5889b41ea231d0f40eb6365039ec1419f971228796f3f554a5818b78990631d075191566d0f28cb149aac41a96a1a06274c52ed3e3054343d03978d92bca52ecc185b244f8ea4848885f2dcb51a4669622a8ca366e15e47922958c75da364610348d5e4f926770adabc9f24cef731772b177192b448cbb18d5e5b878751649f0dabb43e0a1765b90e3b8f247c8c1235fd059ea32c723d767b27a554ee2ee33150eea541d066252f164305468987f8198e9f07b41eaa4794a830fa9125e45547b0a3295c3c4893aad558b0b1a16886a5b643060690c2cc6a9683c54255056ccf59237))))))))))))
(br 174
(br 55
(br 69 (k 8 19 0x23495585194f4ad24ca1abc2b53db3b2e7f0bb528cd9f8c9609614662a2c53f304d9233155fd5e23315304ff472329ea86cf06c87b9ea528a9fcbb24ece304a5a389b27cb399241ab52b4675e17afe2c4bb47881aee87cad196799c122af2a4c13f4cd34d6206b56d57919b6af6c85794b2319303304a967926771825c903364953363230e34a3646364cd8282353649aec91698956495a8708d518a35792222ace8feb128d2a255aa6690521582465294f515528711ac835db1c82a326999e9fa2b07) (k 7 15 0x183154850315a4895231d7611e6721d0714683952c7418d52ec913cc8c819032072d46cdc26ca92b5b248a065199a15a1bcdd475d8b48972b14c7763c3c554cd2b495588fe43d2667aac1827f338ee14c776390e83b4c5d99e6cb244b572648a55da7a2a29ec8ca55899f05))
(br 48
(k 8 17 0x9508a95d62679023353e834b46a8b118c8aa7c8133d070f1768789f41d070520e4185da94d928caf2c5362ecb10c491274d5388b128ca52a4c14a8609fc9f56a345d9b2254b92a67a1fabb27c8f31c7f4d883244c12a4ee8386749d071dd5ad30cf5293a56b246089112b26d624e97254a0cad1e6462744125ab12a49b19ead19a4a93a529525d882299367915a8d87867ae4a929490a7aa4ac4549aa4a9628d8288aa1ea32a4215055894ac712a82b348ab055612255a1e5d84b562d92ac694f94c879043661e9e83cac4a94f9227714a6395260a6d0709f6a90a52ab5a62a41034da1d7667a945519e6cc15927d)
(br 41
(k 8 18 0x294cd0d9968d940c81cb6968d0c7336335f0c128caf46a265b0c1244ad46c8c5c9225293a56c3c878c143d1a43d77050ceac92f6a857274589fc455aa2ad6c4eb3e464bd2311c7719f2b19b5b41e3240ccd242aba76d943e0a295150ae2dcff2333e5a8314a48946608a3305b24e92a3655ac927613656d9c2f11c7721e97a77af247a315b1341cfe2978341cd64bd274ef2e454bfa1e5116e2fa0e4398e358af9b22ad5ad8164795354a4eadc9f5db4c52887334b71625b93651b1c2e53e2e4cd3558e3356f0f0b787cdc6694b2d4186ca749f28cbb294a4ac4cd829820f2b1294ad244bb14a2a92ac1468569825c8f24e9fc431ac9de5c4fdb35b095415b23ccf41d6aa8793f1513e6095b0b0b7305b23c972bb6984aac515164b924c60a74cf558bb216d33045da0a4ab65927d)
(br 34
(k 8 16 0x254cd2e45da941e722242a4c8d37aa89db4a0c529b25699a60cb4455624a93e5694a5c96d87a343c8c12b6d266ab2a4915254d22c972ab09f6c9365da163650b56a0e365492e67ad310751cbb33d725599a48563051b25db24524529e45293a56da4a4d54669b263c650615a5299a83968a4d55694b4639771914a7914a4e96e1e2c495334c12760a304ad3644ac915893a4ad72608a515e9b275762b6d94f4b14a55b2309f28c9d6c89f4ac91608d90fe94b055a2a74b40d2320d771917631cbb5645528d0617c6727c7f33f0eb68b94ec3c48d0733d7210acf56c6d5898305468bb27495294b92dc52abc1d4956cab5922c43a8fe83ca45b93e2dd07304fed913e6496e5298283c545c93a276320be871fc8f19d3656aeda68b)
(br 27
(k 8 17 0x11315a364b72b4af40ccd2ee334b1034ae32a596c2451a236561ad77230a92bcee9589d8c95b0f13e33d2b87977050c1a873113aa54561e16e410bd2b1de4658d5348c6cd0c31effa3286c6d6d2b8c85b963232960a4160e832525d9b22e4959e915594d912a49d6c274958a9b3438c8b128cc12a4ee0bb15cf652adc609fc775692983b4c5c8e219ea9294b92dd2a256b93053a56b2498ad22ecd35c4799188d87a5a55a0a6485dae248aaa3cc8c91cdc255525caaad32ac6ca07051fa6cb267a20a55e8429592559b45493a5195652a0c60b6e5627c235626693a529530f4149bac23361e9593eab0ab2a61e0f2b12a53e48b4c55972c93b8649a6752944899ad515685568b733482956c725e9bb4c2b5b2a3d2c64cfc64bf4cf4560e7d)
(br 20
(br 69 (br 100 (k 5 8 0xb91f5051525c96e9517621d9ea51729d0511b5474f4ea2a94aad) (k 8 19 0x334206751754517d626790233daa2a94a5862a454a58ca0c1ab2333d15295072d14a12aa699e52cad06296c28c95b0f1b220e5a20e424ad61878a2274cf2dc146a94a8a915295062a493274bb3044ab64c70823bc564620691cf52b0af91ab507a5903364c7177151b2831822e8e29d1a632206d931cc10fabb82863cac5494a4e9dc5dc645dab61e8d0a92e45d98e4f9067a20c8f1729d18295252cd8c8b7274c12a4ee12a3694ab717c671dc3a9fd5a4560ed3)) (k 7 16 0x162a5454d541415263a947524555918bb27c91555a65589d829933d0c94aaca3f54a48d0f324ea4854d82887a0c8d415aa192a515475414d520cac8299214a46c3d05144ab21e4f922d33277e14654972d3414c123467aac3aa0a52b26d6770c96c982414ab638d969854b6547a5a7e7e99e8ac1c19f0f34cc93a8c9b28916a94aad))
(br 13 (k 8 19 0x31ca314b2714b0327ab1aaa4dc54296562dd5a4d84e94a771049b3c92b28c4e94a519dcb70f206364bb28c4ea5620936529e4cd16e1f3703a90b2333d15295072d0b92a5b25899e2952b5853d5d8b133c9eaecb7050cf2750a5a5552753d41e2a3352a52a0aab0d94b4515894a6095236491524a92e67a1e5490875898263b64692a53627c7f56a0ed309d2b4ea33d4a1b29d8292ac912a668c74acbb2b434973555a44ac9b5ba4e3b98e839e463a2a3d19a63875455b319418a5129366468a99e52a0e5a2ec5556240a5f23535451551522ad533ca5121529aa790ee95a324e96e1e334d917667c84679832d14a4ec3c9e93a6796e0a1533d12a5199a529825c9771910e63a6c25323535311b4a55b8fead15b076981f4832bd763599ea51824a9729d15b51d3d3a8aa52ab5928b) (br 69 (br 100 (k 6 14 0x9f28cc12a441094552e47d4140fa872bd761647d67a946ca546092a13688aecd35ca740f6369d5b21d6522a94aad) (br 105 (k 7 13 0x16126c5c9263c9533d21eaa8aa4a87b4fd073a955ad8b135858a54553f90f49ca4548549dd1926e1e3053e2aaa290ab72555a40cfed92aa274a95c5614649b8789d2a4c14fc542e67a2949d8c889a1d771fc8f19d362dd5abb) (k 8 16 0xd99e9369595b871b28ad2c6cd7c4ea0e1f4714890731e564f49b18f2b0bd7f5d842b06adb653d24cadac52956c8c2ecaf31ccd5292a257032069792936656a192740efe31cbe83d2c5fd7695c8c819b263d7d1a19ec12bc2548546b64338c691b1ccd2dc644a94d58d4a6a863a4f2b162579771918e33a6c2a5725796277469474a46b1fc5b952d933c9d2d98756c3c81a261769db653d40d2da586399c75af889aec96cae4625e93e5d854ad6187887a5ad95453d1829d182cf2dc143558e549b210a4ab65294549d18e4794a1732114b791c5595bac4579464e92b5db3e460b1e594633ec26d87fd49dc255b25d99f2b0cf91ab2819463fa6c2dca22f8da52ab61e2745baec2bcee5196ed931c28cbb1554acd41e322a29ec8ca525a90a4ecf41e0a83))) (br 195 (k 7 19 0x64cc52f51d494b45dae23a9222a4b969aaa234a53365a55a0a3f5933d17d5552d4148d1a46d9e5626396e558791654a60952485929b0d59189d2ee1e828d942d9255cac21e463f96e4f89f2de1e1fda655992ad09f6ca168a99f07) (br 181 (k 7 16 0x103304a52fa2b49d2e549aaad22965a26cc710e63aed1b230aa24441aee467912764d634fe473712d958b75693627d2b584bb26c413c8b9136835b46946c3c2949b5d923295622eca96791b0511e292348f2b12e4c11b2ad3f84aadc87358c73048723e164f433a6cad5db4c3f5526998226c8525505588791a53a2a4c128d9eab0a93a92a33d4a3660ac9) (br 237 (k 7 15 0xdb1465da5663a068a89b2b61e834b466a1e96a430515a5d907958d21527f23cc74186987a5a82a34a488a9a652304b24550b33d525caac98a5a4c51542cee2ed369e8a942c9f56a0ed3095305b226d76c915664a0a968d32ab232ad051b2c99e89491b0f19f052ef2310e5b99eab10ec995867d1c4f99c6095687182c719255add361a67515669a1464a9469b555a414d34560fa3) (k 8 18 0xa4b4d2d48cab414c90a92e5a62ed5591956829933d096b3e0a2de464a4cf49c8d87849b1c6721cb733d5649c572dc8764cac6793e2a4d3304ae1d48f27cce294d53058e193670cc491d50e324ab5ba6c43cc934ceab28ab34d0a3254a34c8d6aab4698d933e0a8ac1c2b606254a593a2a5f5555a46399a5894652952b086d36e562c536798790f9693d544a93350f4b521828a520c41d8e2b8be3f8ee47c8c96cdc4d8eeb68d30f4151a5654912a3cca45913a3fa0a67aa460952b9558a94b427d62aa8ce858ea489dc6c9525ccf42ecf210eb1304a331db2349529b04fb54756c9723647534952ad2aa8ac1da634c82982d913a4daed93bf))))))))))))
(br 103 (k 7 15 0x2c464a560ee3284695c0c132864d9cc6387aa448d0f4fd6264903454855089b11a32a74c93b92b0ef0f5490e8396ed90a93f55749d621b8fd43a8c0df1933a460cb6755c299dc468f32787836d1aa9a9443a8d92c10671fd1a6a8214fd5291e4e99cb74188737a1ebb) (br 93 (k 8 15 0xa926c8f2063796354d1e31d1ca9823d1e06879a69f15248942588f61d4811626a9ed1e32458b4c69e6c69d2c62e070f4fc9c3c8e62945dd2f91a0b3d2472741859c8f47d7f91a564865a83a984a67a1b49f93d9c2f6bc4ea3c9eaa7970daa49077f24ea9e2da60d6488aa3e9369d2f592b720a6493f2c29ec9da63784e936569b41b6cfb715a48a3f752c6a8a8a90a7f499198749d475244c52952646a3a7f67246b18e71fa586f19a7ec8e5687296294a1918e648ec6c7) (br 108 (k 7 17 0x6fb39b6b12a4ad0d36aece7b3045f22b1f1628f19243c8348cd332451b6cfe7721e698d69f28e4f922609924b491a5aa111f57c6f818e6c956a1c107213f6969f93f070a134d052570f5889510e8518572c72329698e8782155a87a74912a49f6989b41e0a244cd3c9235353f4c43a90c6d45592b7) (k 8 17 0x27a56a3283d2c8527a638b74ddbc429379727a35e0c27e4e3bb065b98e4321e5198266848ecf3d46507a598e4d9fc2dd0abb936638cd26cc79ed6c26d0727d2b94a0b511826698e82d1c11ec181923669232aa52b25fa638cd31ceb1f0834e84eb1ccd284a3294b72a4aa28ca52dca909d64e247e136ada32b0c3d7f182c99890f19a8798319182c9a389d1543f1928cd1d31308c12dc3baa434e7a21cb78c8ee9d41cd62e4a921e64ac28cd1c2c30f63cc4eb151423487f27d4620d4916344cee95c3c98c8d05638a110598a468a94aa3818959370f48d055488f31c7f11543e32a489254a3479415822dc8727c2b73a4393f5b26256a0b830ad5556e439acb7a9681a528a9fda6106208e31923296ab40c4798ca844f95ad34159ab1))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, true), (95, false), (89, false), (107, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, true), (95, false), (89, false), (107, false), (101, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2.main
