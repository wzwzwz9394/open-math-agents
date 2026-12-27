import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4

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
    ClosedState 113 238 (0x4000210000000000000000000000000000, 0x120504100000000000000000000000000) ∧
    ClosedState 113 238 (0x4080010000020000000000000000000000, 0x4001207a4100800000000000000000000000) ∧
    ClosedState 113 238 (0x4000010020000000000000000000000000, 0x4001a07a4900000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 113
(br 139 (k 6 16 0x5db144fa62d333c8e8b3a54a344d755ad4e2c4b72a4a36798ec10a32cd7a54962569325b92e478bd6198a608c530cb73059f1b08f27ccf5192b15b3f4b60a14e6993f3f4ae2725) (k 8 18 0x1254745a68ebfc6d194b453abeab92d55cc1a3a76528f72b2328da270b04fc953d4cd1da3b0627cbf306d6a785baaea1a4b4747646282529832d44d31535154649185b1c4b53b63d7b27e8e9fa628e884a4aa0d1c92d3e564ad4f59d3d99a16cf09357eae5f8de42c6095a4c9fa9297a93a38ee3f8928bb84d1c7ea4b2342d334391b3f5252ecbf3649197ecb478bf4b84968e9db2d3e4ad1d5ac62b2d431526097f1b1332656254bf52567941424c1264a508345af25d932fd2765f99f2563c7c2f57e9f8634fd9e8f8d331d223f51b28f253a86798f4741899a3ec150d1b4963a1b2bf2f4244a94957ec3304a30856084994ac15e96e5f9b2a75685fb0d3b34c9347c6094692b3e5727))
(br 98
(br 93
(br 111 (k 8 18 0x43c4c774d533157c4b365e887a0aa608da1a575743c3da7b1f53cee21c8f23e77bb98911a77257bf66d4154c3bddc28d96a48da6ca7a579b87728c8f99640a1cbb91f43d0ebd538a129d8f2314a408ae6394e25687af48131d0e48c5347cb349d1c828d656a32598b351892cde962cc811ed1e24d362a737b390e2a69bd64872834b59e562cd4b5d5678f83da2443ab52b26e27171431ad9b91a1e45c4fe46c7a0a5f1ae26287234cd1353936b726e4dc871de564793782a1e28ca5cae2ec313fb3a9e2b84f533b3a1eae2fe8e2854e263138b91f53cbf3189facf432fcbbd3c9327a5fa431f45cee24c871ecbf09b29a8aa529d8e3657b0b) (k 8 15 0xde53d4e849865dd09bf94da3c8d130892f2792e4bda08cb2bc526468f2a6b70aec4aa646a064a15753235412f54e141519de1214681a3cb761c3d0b0a385a5628c8f4ee1ebf047982a71ee461834124d2332e8e2fe76306171f0cb91a3ea78a7a395614b2340ca15ba16c7282a98f6102a72dc82abd824ecaf1821ecc3448b31487349293a92a63d9864915e2cc39a4e6423c7b2dca344e244796e3d8afbc9e43b96640b646194a51ae64b17))
(br 135
(br 139 (k 6 15 0x24a51a9c92cad3732610f25478a4973255d5371dcbd5189b0ee8f28eaeaf20aad1369592b67c6c4d95b53a6eb711b5851e2b4bd9594ec30c39ba56df) (br 130 (k 7 15 0x29d62a9a834714192a6e32c492264298d944fd3b4dd31baac254d5729e4b5114f1a6829fa629dd6cb6aae283512775b0df9095360e4b65449254ac29ea32334e24a9986504df30d1248d4146d3549d2b34da40de45986930c6479dcaf40d13792824ed2b4c521504b1bc922790c348d5e659be5f96530d6e2dd5323556d90775054f29e8e33cb7ad9b233c9e618c12ca064c52ab9) (br 145 (k 7 16 0xb12577917369225091824795a297492f53ba1ae611aa32c54b658a32c461d9d4ba7843d9c952c54b95957674bd5cd4989d44912629d967a8977c18b7b7b6453cad5386cd0eceb9a7e65cb3ae73f658b9aaea6adccb89d1c505275153bbc892a9b51645895e4a6c8572186cb37c44cd2b7226d2485256cc5452d5e1dd4e334b15687729d82254b16799633dbf1f) (br 157 (k 6 12 0x1314ac5f96e83903bb86624ebf3491b6b12e6792b379174109760c28eea90adcbf458b737d3c23e86b09494655a2fd378d90622cbd18d3f65a56464b12fccd83b0c4de92c1a828ca968fa5709) (k 8 17 0x11364d374d5030a32869394681adeca4996225d0729c45946b72a28a93f8fa1c848de539166fa4e836b08da63495a509b2a2a236b0a4e92d94b0a4b51297159ab0c37d25426ca1996237d864dd154851f4aca1a568b3062e68677a0b3c5952b84a9e6f99ebb8b29b28aa14715d5616196f545151653524289c7d2b24256a56bda0d7c2f54990a5650d2b24d030a7c1eea60aaeb096d585498da4e92d948da4ad920e5264a41e3695d446cc566b532a28a83cc952b4c6f22cb215bc695e5374c4adae692b4854e32b4c54d95466b4d093a4aae8f996348f25ca1214332cb990d253147d160f29ba8c3cc84cd2fc4497284a953f3b9212b57a59cc354cb1163414c45894f47cc65449a2cf2546ed652d24134635053f3494a44973691be8d95e5b996d926e5acabd454992c266b47)))))
(br 149
(br 139 (k 7 14 0x5444d54b416b6d1d84415576798f7f2da1874badab2b3861a8e67a8c872556716713bf8d7d15474d4a9d2d6744eaedf0b94dc912b51e4145cab74b5cc5b26aa5a0b375789ba4d53122b3538a0a8c1dd4645d4c9b4ccb36f8a5a0a931bf33639454ecdf20aaf61c1c20d7316d374155e19b3767887255bf1b1365095a59a0a8998e29682abd8155d3b276290e459bc94b282bcabb0544d72205b325) (k 8 16 0x14b4dd5eafc1c5cc8f2bcbf83a9e9b86f565376f83797f0753c5fc9c4e946df9ab0c5898637ca332d3750d1b4968217e9bcd6a65a541a6b3ca999e589976184254e5193a2759e7917a21c6f47d2d44972a5266b9cfc92946539966798e9305fe3d734b67ec344e83470af2fcc7a3896a7aa694daeac2536f2a0b0493b2d1b1415caf325678d932ca72bcbf172cf61c148fa4e2fd27519962952563884a4a4786f57c1d4715f3749c63c7d2615e414debf95bafa7f0714792a8683afd860a361a8284b2c84b0450a125cc959f3b13f4dd57658830f44b60967254b9414cd92829a3a9ed89af99ea71dc67d3c4393f6590621d4f470de61a9a92cdc4a90e2571229ea6a5a27576f89fa6e84b2c4268ea7d5d431055ca1325142df6397f28284b2c84a9f572b46394ea08a731e9611b594d52a9eb7e3f23))
(br 86
(br 163
(k 8 19 0x14155c30d7e6f95e0b48bd845fac48bc7c96a4a85249616351f0c8df0b4a0c7d8d17e8fa2e5397ab114d248f8711b485b0ae25c533de90596aba2bcdf448e4a0aae898af2fc0120445e3e42924b0a3e19a49755bd5d55d1349d031cee48987740c51204611170b9628f90a49a48a0c7d8d11729cbda4ac452a5ea4ab93747cbfa4a279912556e0e418df9b97f7908fa274148d136916b4fe0e5f8bf5acb99968fcfc5f96e8bc4e9259117baa42ae91f17e6598c8fa0e5fcfc53a2f132cd648ba7e8993f4f53b8f91744d4599a5a92a064fd1391c249fa2614f5344c572362e15c8d9d8df2fcab44e16d9)
(br 177 (k 7 14 0x3664a8dabcc31254ce2ea688982882abc8f9da17070af91a2e85c7c43aeeb5abe27a8d4991321ca3b29134dd4f45ea661a9a24689a2509a088725c9b29d1325a91a8e162b749665795a5591660adf053a273f41e1642e3ebf) (br 198 (k 7 16 0x4953332c658e2ada4e92c1c5fc7c4853b4b6b25656bbc89eae698a665198649b7c53c1e32126df6cc2c8994a47893a9f5342cc36f90b8fc8c48d5f42cc36f91f4254e5f9235b892a250983d046fa0e27a90a869da824860f592cc14579b2aca3284a9e495364c5258394e29e3e26299b7cb729e2717) (br 205 (k 7 15 0x49485b7cbf21682a4a9dc9c8ca4b0721691a771f1136f94e29d8283a4b170af83a3e14f0747c9fabedf859274ecdf4c5334852544e9aa991f44c89a2439113795a54923f09a0847adc972bcdf15e6fb2d1315e92c7e46225695260a226b728ca727e47b0e2f7f) (br 212 (k 7 15 0xa7aaf232af0b21682a4a9dc9c2be464b54185a771f1416fa4b1728265a4b0723e49d1747c93a2e8f92692cc893a2e8f963491488f49483bc905b490b5951fac865a9292dac83a3e658bf45e933f20b8122f132245fab3792c86fc7c55c776fa3e4c60f0b54c8fced178c8df47d1748e1247d1727e89c8c83c2db37f) (br 219 (br 191 (k 7 19 0x246c32ba9322eb72c25faca85a3e2dcbfa4a242948ba3e49a4ee45854b47e9219117a488b2f5628fa962916e5f8bf2dc923927685adeada3f9920e93a0685a2e91de56911f85a469da2e45d865bd648b861d64814ecb7c0907b588ba9ccb47cbf25a91a3e8bd667e45e2611385ade8fd673242d414952345ef25ad13449648f849b7d3741d1f85a768bc6447d1391a2e2ae16d923e8ba4709) (k 5 9 0x10b4ec295be57c8d030a591a169dc9ca0a129da3292c1c91a771f141515be29d8283a4b17)) (br 191 (k 8 18 0x24d1722e91b0c91adc4b9565b97e10adf2fd0747f125456f5755740c24c81478bfb594b49dca2485917a48898f8892f56254d3b41541a58a461885858ab2bcbf448e445cb7459072cc762289e8183924cb7369612151f3be6437e3637e4a4ecdf42e4e2162e91de448d13692765ba468ba3f590c3ac96e187592dd171b91f2fd07b588ba9ccb47cbf2464ed2361a2f599f8bf47d17898b712d85a2eb7aa28fd6513cc890a4a8ba9ccb2428bc1c93a36bfbc8b5c1d4947cbf44d125911e579be8f93f53d574dc9bc1d1f8589fa0ec353d3347e768bc644991a2362ea6846cfd13918bf2ae16d9125839be8f91f8b855c7e4709) (k 8 15 0x216df2fc42dbe5fc9c92c1c858af91a771f0af29d2ea587a46c5c578b3478b15b87753891224612c52e5ac632951322652a5c660dc6344c7a32ca72391747d0732d2550893cec2ec2d1f5f9562f23e44d374cca785844b331f41d795a509a0949828aba6edf0ab8994a4792f2791889a3edf584a730507312ccaf3258b92c8f9965796e41d258ba9a45d3744ca785949829495a509a099c42d2548c92ceccb8f8bf93845c2cc36f8a2a6ea0b7ca74962e83))))))))
(br 163
(br 65
(k 6 11 0x5ac7944c29cbfb58b9254f22e54a2fe26c110367a2ea30c35fa3e8bc6c99a2e8597e5853d224bf10e99a4e8bf0c5f9470b3c8934dd3330d1b0c70b45ed6216af24ca329cb32fd4adf24a40ed6cb)
(br 58
(k 7 15 0x26290c1c83a9d1f32c426862fdbe659b14d5334c4a0c860e5052d525358da14a1a3e44e3629cbf6f87765899d15214c60f8920e8f97e2425fa3f072ba8fb2cb3a2e6390732cbf2e4b731b7c83a3e5f94e21cb8df26290c1d1f2fccb3c8bf29ca332ed647cbf1bea79fa277514a8fa2630c77538776588916e6f94e61ae5893649ac260e186891a4793657f25)
(br 44
(br 51 (k 7 15 0x2070747cbf11753892a42af53d5f37e0e41d1b37cc18f8a35f87741d9679103838ee37d968f884a2f6554c8d2c4acc2cf232c6f9170747cbf1086fc1c77146bf268bf32cc79711f49d7e5e4b9538ab1fca737cbf8390765dac2bcc32ae0e5b9275f9965cd038fcfc9f98e5fa8285a2f13) (k 6 19 0x2fc24a4a4956e234bd3899679038a9a1f8a62490aaf53c7f838578fea7c1d6e639be658b18f98ca492545d1bbca136b1be8f9966392a5e97e32cbf5b925225095254241d633f16e6399713))
(br 37
(k 7 16 0x1668f97e539976b0bf5b8b7838bf518b7389795659679135b0a4aa6a946397f1306facd1f2fc32e3e9b8a1a06af47d5f2cccb37e0e37d7fd93c86facc8dafc8f88e29a9e2f8fe5f9866fc1ca4af26c972a724e67a06cbb58bf2c292c243892a60a4a496127920eb916e6fa254a5050b45e2667)
(br 30
(k 8 18 0x1072ccbf16683ac2a19465b8bf8d979608892364a47c891dd370ab57a3eaf9bf072833d2ffb2790bd1dd5e639be6794e5b881de4d956499cec59c5c84cd48d9bf0b3c90b14eab33c6f95e67a4c81adc160c2d91a5092e43595625487599467910898a6b61214a4b0446c949a1bf0710eb353c772fcc79714f31cdf59846d3cdf4f46553867c7d962ccb92c4a130cab29e0e284a728d7f6b1be8191b48461b7e0e4854eb3893a54a129d7e1be60d8c6fdcd038f9973f18e93a3e85a2e5397f13282bc8bcab30717e618a71b20ea327e31b7c3cb2eea42491a3e3894665d25152468fd046ca9335b08cb40d6b28c6c9346344d0a5948526b095245b986bcb664a91)
(br 23 (br 72 (k 6 13 0xb32fccb29a92a364a8e2428b348c6324d6e819965b282a69659290aa495342db284de4a694d588df85a835f1be3fad641cc69fa06c3) (br 137 (k 3 4 0xbf23f4142d17) (k 8 19 0x7714c55946b32fc0bf92a67573653b83996b3a6e8f95fa1a064d51f4ec692c48fd046fc2c21d6631c5f86790ca1dcb621e6e2cccb3795621c4996e43b1257212c49a5532c50b0d7173c93b0d258a4cab42ca99622e5099a9339da168b9e4161fc87254b12141dca74986f1a52a4290e791089d22c8710ea12c42ea16589829518685a149a47cc74dc7733ccb23ebf31e5c31cdf59a6e30d4f37e0e49cc75f8c141d1b37e3e37ccf40cc747d976b0af30cdf838af31c61b7d6641cc137d7e24a90c1d675393b505962428fc1c4ab051b37ccb10cfc5f9218390781a3e47d374ccb7a08c18b8519827922616a5))) (br 16 (k 8 18 0x2829ad8575535250e242af2506c292c2484a42490a3b0a4a2dccb28c772149349161124a332c7153525216923c9a45bd3b41ec2a68c324d799290ad914258961104a122e928858da4e65a2681de4f22c4bd24a60c2452214910e2a0ac3091c91737c96c26b22769ac2492304190da3b926922c2a32fd3d44c2997e64d3f30cee42d2479348af284bf29c852ac5fa8ccb26e8ba06b744db229e8994c2e92a4683b3d24e63a3e7706f2ad5e659866fc1d7267) (br 72 (k 7 13 0x42569224d95e4a4a5a9092d4d4f232d079f8452748d1a49531a27750b746d0732eea491276fa3624eb32fd6e8387965893a468f99749565154d4936120e8f99628ca129ed62bcc72fcb720ea72867e26a26851be4291b49d236c8416d24d18d3f44c42ae399364d21c579565213cd34a6941b290a1dc61a2449a49074d51f48d1384849d859330cb0de5b325) (br 184 (k 7 14 0x41cbf16e93a5a928a78b8839129eae4d924f79567b27914e2d9422cccb3795619e5bced0554c92c5c6fc2cf25854d4949a243071dd1740d1f32cc79718e6f94e5fa3e4852545e0e41d976b2423054d5c87224ad2aca925861237d12a516e5199713) (br 198 (k 7 16 0x7733d1f2fca9a8221e165056532d35428cb2e893205d99291f42d827920e5b99e63a0693a2e8fa161836554c849a4b142cf21fcdf29e8facc7723ebf32cc62c271214c110b2526e5c186df5994f1fcc337e0e2dd25304a35f8b95390740d1f65dac6254142ce2b08b9524894264a1e4b960a9485a2f13) (k 8 16 0x37ccb50d6744d1f1be53a6e89a3f4f29e8fd8465a866fa36248baa6ac260cf49398e67a3e7720630d72148721fd03ac9354961224b09349036cc1c10a690e6923c8956c91f44e12bf1965d46fa0e5d16244d844692653c94853f86fdd4ba9fc849b2589136111b25214a6175610d525214d22368ba1652e6293a2690dd4838d9424bb6126a9db128b881b28d9228b93491b2520e85a26854a8848d307226a324e8dadd5632d1f41e060a3a4a24491e447e829da7aa4ae4b0adaaeaa2a0a7a149737923f6942583a9)))))))))))
(br 177 (br 58 (k 6 15 0x14b8fa82a7a669888b31e46678a58b986df29e539239ba869da668f97e89c94579be5fa3f1b23ecb20e658a76f8cb37ca0c1d0a37d073888fd25093664a91) (br 51 (k 6 10 0x19e31e7685c7c5799e3048f929466fa37170c14cca728d1b8b987372765053b8392131d3f4b6168990b4d63e282df55ca341ca49b3258ba0691) (br 44 (k 6 12 0x91a3661b7c5ae4689a0737057b7ccb304b1919569da171f0af6094647d1330dbe8dc5c23edf22f0732d5e2bd865f90732c47e16df53885b7d072fd4628d6291) (br 37 (k 6 9 0x91a36df0b191a7637d1b85c7c494a346e4667a773714e44dbe5186cd3d612247792a371712330d0b6f98e1273b8389348d0b8f9252670746e2e91) (br 30 (k 6 11 0xbf23eb597ec117f6150c2ce2e858af91986df1be6797ea30b38ba9e8f97f1b32c6f8df494cb3788dc5e6a23edf1ec8528c8fc951b32d2614edf1bea31472546e4691) (k 8 15 0x28c91a268db7c1ecb16786798edf26b2532cb19189731e76296a2b7d1b4ee171f0cf2cc3dabd824651e33d4647d136fa3717136a7a7a819178c97e2ae6fa4b2344d0317992c5ee33704966ea794f2344d0b6f92342d8e504999273b2430b8389324a58c8c4fdbf0b8f8b32668a9619aa82df2830715b47e926cc962e9111b6f86f98f2344d039b831dbe6099658c8cab46c63cec8da770b8f8b34ec3ba324db7d6b1bea358429cee4dc951b8b87b2c48ba76619bc8ba3e81cd46f98e8fc8c6f8b35398e28d5e930f651832d24922fe128ca95222110332d9e63a765f858c8d6b595594ec6fa770b8f923246cf30e6e19e4398e57b044666e8fa26df29f1b8b829e4661a16df27685c1c85b1c85c7c838d992a371740d222f)))))) (k 7 14 0x53c9cc745d1f11f9a90b9ea42df26aaea7a90c1c61aa69db2c48d174d49aa33274cdbe45d3b50c91b7d6e505358393b37d0747d9761096c5d6e15bbacd55d4f5218393b47d5348d96525096f924426468ba7693a668a8af20e6fa468bc266a424552be82908cb96a1444c82a77275b9272bd9649d354844eccdbe4ed15505352f2b4ccd2183d349ba42938b348e662769ac9d575d4af4b69247d134d61325)))))))
(br 101
(br 103
(br 126 (k 6 12 0xb90af5cac42c68ed1ae62773324e3e8186593a7c47d3e88a06a0d545c95e51861ae53a574c350562830951647d12a3c99477222bf26c9f549d44ea06bb) (br 70 (k 8 16 0x9f2ed2b127154949b957959154957628d672c52187c8c37d949593f5f0774c92b61aba2630f2ae9bcac4caee47591279593f5303bcee1e2c4ce43d63419335952540d764fd34496c2b9a7a4fc79958609626743c9e9d4338b23a92a8aa4a4d18c60962999e48326692aee474706c965524a8a9509824cc8b30d255c895124a6a5a592a4b921e6f58c1490887a3ebb4fe8e496fa47ed6132389726fac8c38feb8c559530490d152591842936b9274c149d04254854949ba6695a068fe3c9be84de176a9124591a482a8a42b6519918c11b2b112a609633f1526c98c54932bba385daa459275191a495305271d) (br 74 (k 8 19 0xb793aae9fa6e1d4b19aa075517737cae3d9625ad5d9dc3c37ca79a90249a7cbb962495359dcac4faba87a5627d0f4ae6b5f15527ed66f96b27c95d76775913595a07532d6576ca4f8b758a6654c5ca7c1724cc7d27b5a66b19ad1c50e4aa28a7494df9392754e6e9990f4cccbd1e368195d236a1a8f332c32595c148fa3681a7e14f552672b938b6d9453a7e8e5bc4441832c3d474ad624aea723162418ca2c761704414c5a9266aea7457b7d37485520eaa927461132c1c4858951084ea9eaa461275111c6f21111e896135323aaa4aea846f9a6d227ac12c6331d) (k 8 16 0x5257e53b65592dcaf1e426c7a258fa22cb76c84a286ca1e4a4a4a40a84353aaa46c8d23c952b10f22c952c11264797e4b88f25cee4dae42e66a3aaea8a8428d232882508faa914e3ea66d90fa37eb2b93c833adc9f2ecc143830c999a88a8a8ea6d0a120d0a1f4ea8b11e1f48b4daa4152a4a3684cd4fa479729f58858994712e44da56851722e56315908b110aa13054630cb72ec6c8da4f8f2b110a108ba88aa4c115243d164f8ee4dae60a9d))))
(br 145
(br 111
(k 8 15 0x2f4c12b456a6e9326a4aa0a26a8753848a9d273d14654cc789a5654d2b9b925615355167e878652a69fab52ba39454d50551e7abb28a9a9732b60a54cc7a5a433315a8c88d15ab0ddd41ac82350e49ab59f65c95d1d5731e96899772f28cc75419ec7c41485244992e51a15282abcb94e8236564192243932af43d2a0ea4c88f8ea8b43d141b50e3a92685046964412450e4c926952a63aa3b2556b6429d215643da827914f79257095e93263921265865788fcad2751d0f2ed722e5b315)
(br 135 (k 6 11 0x1612b4c314e5796e2be8eb111e3f92e5396e5168ebb18624aa3ab4bb30d4e41535494ad3356e2b5252555ed92ce4d93a318da3b96e2c52a5ec5415e8e3d93f4ac4da566f24d4e55ca74792f1f) (br 147 (k 6 12 0x15a544d98ea8e7f2669e87eab4d9456fe52c99aa29ed7e3a57e8ea705b92ead5fc833f913a3dbc4767ab7935a88a4a9cc3a3cfc4f63a41a3c8ea8ec7) (br 91 (k 5 9 0x2662f5765fc4f4d9bf9fcaf56892ccd3d8e95f1be8f37) (br 99 (k 6 12 0x5367a99a2a3f850aed1509337a9c1794eb117e8f6f27aa3abc998793f68f5f01dd2b37a9e8e14f474767a51e6610e66d1443c9535465773f11d0bd26438f633453d1d631f) (br 75 (k 1 1 0xaf) (br 71 (k 3 5 0x21c4892a40916a7) (br 83 (k 7 19 0x23acdac73f1623ca2c58cacbb0d94a891589250f65891a955acfd44c7ec0d5a2b5825d8ad5e902870875690221d7a548fc4aa560a6952f50e4b0c12b50e571825497a335764fc9fa833da395917ab165509506566f1025097a2b4914389151e6e93) (k 3 4 0x574254129725)))))))))
(br 97
(k 8 17 0x49c90c1c83adc465371528c88f3d9233d93893cf46b15234c14a327a5190b2b6f95e4156f37c11c5b4dc86b0a129acf499d1e0e9d43c21ccd48505153a592eafd1c4f4fc8f938a8aea96a7f274dd7e41490a23478392726ea1c761e4152144413b354164ea91278ea6b194267aa70328a27f29c8f938ad2f4852a5375f95e10e6f26b3f26a82a9c5094e54afc4eabe0e4753526e9aa930508590a4e8ed1e1eb109f83a065961e6fa4e0913f94e4b91e4fc9caf0d64394695b7c46d2b8296290c3c4ae0aa3a23074e8df2bc88a0b0743d1a13a4c92e4794e4fc9c4b94653927508a19bafc9593146d254ae76a3a230713a5094e58c3d9ad90a75e9352fe4e2f5be2c49f28d212f61e4d56b5568e41cb72fcdf7e9074682fe662a499564b9a3a77074dc9bc3e8315)
(br 91
(br 135 (k 6 13 0x53c9c5c91693881c9c7712d9360cb5b0625d0c9353d1c5dd354ed474c94e84a4abb14eae8de45a4a4948b829259a8991bd5d9db64a192a89a4b15) (k 8 18 0x484b1a3a7a99899a42ad6c9314f52563c5dcfd8f1304f60aad244bb2825397f4713f99a7aa3c762692cdd3b28e6c8ad15f479bc6c3fa8e49a2a13e9d334ad2062d73f2fd9b57e3a82cf4af8b65fa874701aa74cd1495a474add1d441b2d35ed5351d038e8d988de515538ad2fc16ca1568772b54e5fd1c5ad794747527d3a5f99a28b1d4ed5ad9455324ec54cc73f8b359cc74994f5f2646993cafa2c3bae78f5bc8c8ee2b4774f5195385917a8a8b66b0bc69a9d169f13e358f65353527ed65ae8ea9a762b4cd6ca2abf9982fe8ea713b4755a2659ad94564b2717a509b249d1148525544d927715aa858cccd92c92544521222819d4909668e2c5153645e99ab32664318c88a830314e934f90557499c454120a88a32a71b3254255b07))
(br 157
(br 73 (k 7 17 0x2c2d7922dba36bba5d4723e33eb9abe7f4fc92a5c84a4a274973e8de4595c8ca4bc3125424f27e8c69fc6c6ca4a99d4d3f070b088b83ccc371b27d4953f274dc4595d505094fc3c1de1e93a3cbfabea3a7e505094963e4452552e6612eafa971f23e95a0ab113f1583899122a393f334964ec7) (br 55 (k 6 14 0x43c4195f070af2fc7f0992bcbf4a90a2cd9ad913351e3695a32b1839760ccd310621ac63184cb65670751e3e2e47728e1e9f20e9ba8ec7) (k 8 17 0xb163c7c2c57f27063a0d7e4e8ee4b95f0712b1dd06298e70f1114ac4cd1988ab25ad02d916ba3a6b152c60e2ec599069709720d670751e3e23e99171474d99a902a3ccc242bf2cd076ca2b259389ac556334cb12ed8e2d6aaabb474d48128e1e9f1438f88354d5f34ede41f06999762a28334c638b34ce0e26aa3cce4eb10af41aa6519a658c5447e4ab589fc1eba12f0799b64a388fa368308eb357c7ea8e0e1a71f93a7458946aea8284c3cbb4f92c4b9165d8ee4798e578b0a5c4c9169a933889030733eafa3f472bc8fafc99aae83b1c34e3e63a4b272ec23ca34c95d45a8284c3d3e5703fafe4e22c771fe0e638a334c6393d2363e87a4f5914631eba2ee4a4f52745d1c92a133515d6c93a5dc453e63)))
(br 163
(br 73
(k 8 19 0x2369f86f338af4149437a3e5556b67d3f0de418869fccd251f48b4f89f3b96f24a9986e29d2c9911fa0aba4cd7c4fabe6f2e6833fc1c4d52547e0e9991f65e3689a5c9fb5e4aebe52c59917af11d5f8f9134cd2ea716f67ca763d5f83cdc2d7132bf9354c44ebed7ccc9753c9c20c6f25cfe4ad2506f95afed7a9d3ec7abe14e5db5eb9c4e7e12e7f17f95a7d8f2ab5f4fe664cd2563d5f9b89f29d5f4fe4e24acb8c245932650bc92a82532833d4ae3ec70ad5868292aba13e9fab507538838ca9f3795d46ca73b889d0525574fe58d1b44d734bc3c25d4e4e8d954ca793a2a5d90720e63ace831bc9757e669b850552bcad2acd2d3725d5b26e9ad8c47697838f86cab4c12ee1e284a9304ad4fe36df)
(br 55 (k 7 13 0x829622cd0353a2b072ec29d41495663f5064f6264d45ad7a66d06071f1b31fcbb45626b18c6418a781b1c6c976df0ca29cee28e0f0f25626ab1454d98392e2c4752155e2ec5ea9caf5f881ac515639be87) (br 49 (k 7 12 0x24a45abc5f49c6c8d65754158a2a5dafc4c96657a2a5db1c4e97651b7c5d9b23664a41dbe21e6397f4118e8797e5da652537c961769936487a0f350a5c7d0f4ea2a5dd052537c720b36ccad0749cbf31d1f2ee229f) (br 43 (k 8 16 0x2ed352c49ad044cd03aaa26525fa5d92c63ade5797e6fe6c5f98e6fe0c6fa6e5f95f531552ed1343d1fa09132ee3a206a71fcd947cbb17647d2529cbb258fd33545495150eeb4a14734109992cf27e977aa977350a34ceaa47e265dc742ee22408d929cbb2586f662cca0c0c41d6693ae681d54fd16797283132ef3666d77121496aa899fa5d9155f47341266556833511faa8c7899771dc18df1333f5bf072fea69f) (br 37 (k 7 15 0x16485234c715eb10c71dd32304792c8b127693412923cad26ccd447cdf31eca49cdf236a71117e4b95e6f98e248d92cc740ca3e97256ac51523e57a1e9d2ee8215ab11138fa75152bad92ed322d69fb646b454bb928b992f0749e66364bb6f87ecad0723ed798e21d7e87c4c2dacd4e9f) (br 31 (k 7 13 0x28c81846458d6519669f09f4e99a235891132cd4e8f9b25da7e223f4bb408ba3320e89a6e9392e6f88b5ed7e63899146a936444cb35393a4fe3e5dc451524298a5aaaa8a8aa4b410fd5897e5199b354fdac13e57d2c8adcc972fe0e22abf4fe4e1468750d3f4cc4fc9d1b6fa6f53) (br 25 (k 7 18 0x17cb353c7c9711f58976c718350d1f14d1353a2a09cc70e5625dafc50e3e5f98eaf15e6097663b7c2fcbb5ae6637ea6519661079994637d6681d54fd4fc53a3e8ac4c6fa1e5faec5d91321ebb4fe8217699124593663bcb1665191f44e823663b6b24e6fd4c4e1be9d33466cd42c5216c8922c9531d1c85dc15022b4cdaa631e062548d59a9c57a74bb22641c7e229f) (br 19 (k 7 14 0x2266b2cca32fc9997e5b22c8314e5798e6f97e8718720e3e9fa6e4ba4e2ed8e5f9be20e938bf31e668319a41d624398f0323e81a66c5a4e6facc53a2a59c4ca34fdac2cca3b580b64353a2a3597609c4ca340cb34f86c298469993f2bd8f2fe0e2fd1b6f92e93a6f53) (k 8 15 0x899acb328c8986e5b22c83204838b341d3e578730ed7e638470dc23a8dbe8715a83a6e9392e2ed8e50d1320d7e6f8274bbb48e5791645fb641ca6441e060e50637d6651cd444d0740cb3539b22cc8b1612fe4f138f9771114621e6fa74fd33473414fdac27e2699827e965f92ea73651526a2eac60e1434ad4e89a2a58afc97296454b14cd7e9f9388a976cd92e5b22c83a8695a362fd4b9997625d46876f8bf2bd039bd4c83a569389bc7d2731e06274bb99a862fcc7899665188f98e22240a9d334549db58183112da9d152ef371324e3593a8a977530a71855d505332d91f458d70320e5787f1adbe8facc5da8d3e1b)))))))))
(k 8 15 0x49c569a64babe7f4dc445358397689a373f11d26ebb366268aa664cd1593a36df23a95a662b305267114d43f8b659abd8f12640a6b1b8389ac1e7e5f8889029aadea737c40afc7f24c52d3f5153388a3a9ab64b14564e10595c1caf31cbf40c95a7f1326a82c9c93ac44d4bf2664e8da0620b2b4651b4c60e87b64b3927499052b5b22228ea6b272aa93c4d4e4451d4d5532c57e2232740d8e29cc79fccc1d526acad616649dacb09fa8dccd419a8b0cd5750959ea6aa5a836b283138e96b27a93a9379226992963f68b3388c7ebe9f)))))))
(br 95
(br 102
(br 133 (k 7 15 0xaccdd4f51ca0c7c9ba8ea323e9d8894665ac104adfd4344cbb51e7e10b1d2ed9ea78419464ceff672ff7328b4f2669fa5a90c4e4e27b6b53e3f110bd989795656915ad92f6424f6220bad9446325aca78fc1c9fa865e8aad164e9ea6e2b33d8f88999a62fd24e27b274fccfbf905c8919224d933d2a4fccfb69474766f1b) (br 93 (k 5 8 0x28e9fb3d3723a678ab9d93b33e82264a74fc7c5698251c3c1b251aae8f13) (br 103 (k 7 14 0x6199c9fa6f1d29e1ae8e9f26643af282aa69da424cc5b946abdcd43a385b4dc9bced43416aa1426cc951b50d378ec9c5e53b4b58225461cd505296222963628488de453942d992cacabaeab59355051d9291e4cd574c860a9ca5286864752b8892b8d8a3cd5fb1f0854764a5094a30c52a0d322854620d5314c6328d8229d6f0f) (k 8 18 0x444bd087a39867526a8294993a9e2f47956493d268f8d13e4b56e61a24a0a92526221e57b7905ea2ca3a393334ca343d6e2f5876f11321d7f50e4e1a660c9e664cc7b63a6e24ea1c4535838871829f254bd87d94a3899e94872225ea93799394763a6e51cc3959112860f51222a0cf44b4585814c61f350ad93c7490a5b3b9293b0a78ea77274fe8616f579b84cc9543214ad99828e8f252b6564748ec948ed1e26475474ac898923e85e218d72728f0f27661cde36077269222cd5a29c7d5e9474ac9ca393f61cac4fe8f138889fa7cc34ac35a4a497062b563556663fcec9584ac952b88d1c4f96e539422674948c160ed910753a268ea8216652d051d09f41a8689a9cd91fe8e49492a24759d925444fd23c99c1c9a8bcc76222d6abc4d6341d43a3a9c133354764a8889f8db65571f))))
(br 94
(br 88 (k 6 14 0x1d4954541a83519453a689212ec351cab42cbb0726a8587d254b98da1422d3329db2214722caf2254a727c975cab284a828eab45c952fd) (br 108 (k 7 16 0x27e8b28d7941c83a373320e51b0c2555a548ad559275191f48b7c34d3f50e4e89a3e8d91f44d1b9ea5a214752565625b4599c450f2aa444b728e9ea2893c1cb746d119991b445873b0911e4691943daa9554c4ea194446aabaaca5916e37cc50a214ada2c7493a3e4ce361664bb6c878f6a9aca8eaac4892ec36f91b5196f35) (br 83 (k 7 12 0x7320c204d22b8834394b0b23a339067b10e3d8f2418e6998feab15a8aa8e87adc4d50b838a3568ad285fa21622c311d444ad858799595e15a972be6e22699b7c7f2bc57ab63edb10b7e91142cf62ac7b2270b6fa0ec7) (br 133 (k 8 19 0x63916a7a8228cfa2a483254695a44a942b96f8692e58675175595373a8aa2222e9d5721e4a9bc84a9d5655154da4828cdfba9d6d33d1721fd53151a6a098e24e96a8cab6f89b9d4b9618946d98e4593710a75618488953d4545c906756f8bc7e85c9d51d6f9792e55a390fd638a39d467152ad475be2e56d6190c28e8e30c889d6aab1a3a4d0d331e66a78a314a4892a34ad25c9d5be27d865727a534b2348ad05d5194a4d9d49f5c85c9d4f261102348512caf22fe5f0ec4d102834dd5236cf224e9ba8c972849b27d722e5791e4a95054a6b) (k 5 10 0x1bf414451d1ed5f34d3b23a88b6c5cad2998f254a1243c75a09413591b535072de7715)))))
(br 86
(br 108 (br 133 (k 6 11 0x28e5c93f3f1064aa269b9229926f4f12a83a8ea7a6f5d05da4e83d9545889b62eccc1b7553d9a64887f3290a7d075214722fea4d1cca48956df) (k 8 19 0x27e4964e87a36b70a75baac83a6e11d93a6e83c955d53c9922d0f5bcec928b79d9748788b12255b7d1b4963aafb6c43e2629751929259b883a1e9badcdb9dd4c24b1d6dafa24b1d1b4995b9255d4bb4d13754d32a7abb59165558ea589252648b5b9830e46355d2b4fd3e0534396e4fe1c7f24aab514a6a376923e42e2492a3e46ed37929aa2c85318ed1c90a6659a8e215562dc4b5b655a767b14e4ca7c538fa4cc764e8d8a3a7cdb95829c8b495b67b26692a1d472ac59a7c42a2692c763e27f532a257a7f474ec4cade0f11)) (br 93 (k 7 15 0x87184651448115d4e5894a51d1d3b42c476162862653c4b54b92a8b414ec8cad31d03f66d45a0925a3ab35713baaa4aa295f1112547a66c18f8c12be1edb23a50a568784ca3adb18e3e1dc31c7caf2861647d0f28556df) (br 88 (k 6 11 0x1479bced0b4ad131339dc9d0f143505165058242d3b69a3b1f1163e9861a893d2492ac88b254975c90b5351d8ca128511d6988541516a1) (br 133 (k 8 15 0x5c933511565ccf427e4e83905214a5a09223d8c3295a6891663b85cc64ab4492d284af828894294a328e4264a51c8c3266a29e8c3156df264a54490c61852902896f93257156248a58c84b1ecc35c93251495414a521512611be24e52c452d37d1f2bc85418c320d1f9b94541430912852f8a0d15052146d9324f8eea55c9ac50eeec6ac22b28c973650b224972612250a4fd471be60c9d379692d4755e515134b42bd86899a73f53d4741e2227f4364d631b71334e3ea723e2047b83a367e8204859ba8ec6c6d2723307096fd618d346c57cdca1a3669c7db615e8f8be898e442a3e57946a715e4398652d0465285be75) (k 8 15 0x1164c8af22e3aafb6c13e43b6c5d60d048e9824fa23470a3a7c5d6093227ca5265b73b10e7f0431fc9f22ca5609220fe92d05beab0a9429134ae822acdf36cc3a391349499a43052270f49e929685b36cabd1e3a1164b9866998327187474ac4ad8269c1e2236d5e36d2d52425cc151e4e96a5683c44afa8882a3b134ad2d444af9e8c134d591be69d041ec9f50516699414894134d5e224918eb6ca1b26b191d8993e475136dd1e3ea7)))))
(br 82
(br 133 (k 7 18 0x89982a7558d659892a4912518df18d7b1dcb324edb418df25d1c11f6fa868db6c6b28e8e751be37ca3a3a4425a53a0c910a9298fea29454c92a756f8508eac78392750d194ed2d88d5460a7c8f99e7e85268f2d27f1f6f8a1c7d3b444af60946bb) (br 130 (k 5 9 0x6dd4c63d047b27d511be87aecb113e2a656939512861ecf) (br 136 (k 5 9 0x27c832ac639066fa0f474ac6f9474fa7655c7c8faec46eca29d3ecf) (br 157 (k 6 11 0xdb1ec3f98e69c548fa0e27d8ea8a8e99a2443c9f60a0e5bac450e3e95a1e4ad27478834c8c127cd38d96e51b3c4cd0f4c946bb) (k 8 19 0x892ec8a85dc7d2b49e662eed629d1525eee588495433057648c7c9bcad1b22658a2ab1c3e82db1827ea7c5da1e93a3695893a7efd46ca34f8fd5891f494a33f51b4ae82cf10f4b4a18a90f67adc23e3ad04b14896e678cf9591f214a14fd7c282df3f5b629cbb5596e46cfd2dd9f5913342a929695e5252d2be835313319f795950a5e4bba495e50d34b4a12a4ac2b3a9647cbb2b8a72ef3615f6923749a98854f8b94256210753a2a67a157322683a369ad5d2b27e8d88727d82157732cdbe83c7c679628d9732ce3f2d16253882448de55abe8347)))))
(br 126 (k 8 16 0x27c8ab924499172b1162a952427d724c942489541a5522a63e969432523e50c5444a6aac844a7c914ad520636795263d1c3d11654c2c419652b5c848c2d428517610a9f20d2b2ed526099423e96a62a6ae4a9153499a841ae4a14ad0a1354852b4b50ab1306826d089428a4a2aa28ba174b30b4d5110b285a22352248fa227d54854a2a42c2d42751215789127d478f8c12c2a8ab257ac66a554b928ebf92241aa4a14ae2295) (br 93 (k 0 0 0x0) (br 74 (br 88 (k 7 14 0x28ec4c7c4d5492a509a3a0a852bc9390e4b933475215654f4250a23adb33d1e22ca92bd32214af60c6c42d4799aba8491f2128ca14af60d0c9d90f44d0a50adc609474d4a9a8e9a9565d2dcc1998d931d3253a1307) (br 96 (k 6 11 0x4ec7b1471b4b63ba7c47d111dd3e27d0743d6ea7087a394e2bc57a9e3a29d3f0b08742e224f84f8ba4ca248e9064d1850a26e539325bc750f19c9f20ceecf) (k 8 19 0x48c2d05269114944a3aa7aa74546da3e216168a9fc2e91e429325b88b28e222664acf21e959079d9534ee8e214a723d3e2447527e161b60c689a0f6562467d4c5722a32c2cce19c7d25d1c939165187922d66831531edb667cac286ab29e6a9dc3c4d50592841d0631aa6599e622136798d831a0e793691b51a7d32d9111aa92237c8529cd323c998e88594e99214a3a3a7643c2e86aa321451a648f23a3a89987c9449ca34863aaa92122c6328e5685c459e08585b7c939274893b87b6485a1ecf5585e63aa3a36cf19f0f4556ea91b6a39564f847c5946cdf28e8e51e1eab222479469f6c820d2b43e4a8513e8f264b728e9593f11679251be4fa67358a888d554727e16b9))) (k 7 15 0x2e49128ea9089a3a3a8796e4b5654f90ec116e3068eb106d449792c8fa5e56113e3b91636a245b994bc9f532445590fa994894d5144ee4a95a8b615649ba2651d25422aa87b0d472acb75c935172b758b64549465b8834acb75c89f13e54cad8258895d1d1d27e36236a9284b12dca33061ecf093aa48ea84b12e6362c4b92853b4dd3149e0e14e89a92a94b4a16f82cc7489a7d830b))))))))
(br 89
(br 99 (k 8 16 0x2ec58a8261cac24cb760aee859621831f1fca709960c2ca12c63a1328ca225ba4b1d25849c7d15126a3a867eac4872ad061269dc7449a777720ea19fab1162879585bac5229523e5dc4b23f3b95a161326fa0e8e24a41896c14448f11f44d2653b7e3a10e4991f253f48bb7d76264b148a3445d3b8f91a5890723c998591f2c6c608988a648ba4edf2de8e24c8d42cb1258a3ddc8d28eb14ee564ec38c4447e2e85bf40af134162edf5da94216619c62258847a45634ae0e2edfa2c56ecd) (br 111 (k 8 17 0x12546c5d0503bd063e898af122572362e82a94226a250a7411a8e9dc8f11c6744ab24ca32ad0fd44452a2b793c94d8489d1e54934af4174a3418af3388a9258ba228d03bd063e8b942a527d76b923a5395ab720aaaa4a3ea6a16f574a97a16edb44c9513388a5b054e84ea356b51c6926446a8e6f2f4569fcaaa4a9a8a3c745ec5c8d2b52a9324aab8f84a97a9f2dcab5384eb6d3d44d051b6ad2f44d62e9ea2682a4c8997a9f5db049a823e22baa7d2a25515514b2922aaaa69592b4fcd45cd3415c83a39229587d4fc44246aa9aa8b1d5e84faf57682b644155a7e97a1b64d4bb3d12d1a45f28667054ea2a2442573d36e6aaa95527d1d82a75b2c3) (br 131 (br 105 (k 5 9 0x2bc8715f2b244266a52c4bdaac2c5791ead15aab1626c91e56a2ab7) (br 108 (k 7 16 0x11756906874ec439230b0872768eaa9bc1a9474148f928309224790295276222494656a7c82ac427e662bc6fa784f95b454451515b318b895a631728d4ebd13e5e93a4949956adc4896213e41c153a5157ac30f23e90b0791f46d8891e9f4a9054ad3ab9) (k 8 19 0x23d624fa74a913f27c8f85a124e962ad028f4b24d3d4fc7c4fa9c4989ab12628da224fc2d2a30cab18685a3c51a0a4aa7d3a2c53342d470f44264a3892a9e90549a164ea7d1a165506969ec7c82c2c4253e45a7481ac55ac12943053e5694ab70a72a6564f81149d4fa164c96e9523e858fe4ea347d60ae45c8e25693d28cb10e4955e49ea829ac247960af41436553962142a74f4b109292a9f294b18b89f9dc7c269430b449212228fa16a2a42257359eda429c9d2c53e4cd3d13f1f2c52229c82ac5074934898a2247e4b793c84ad4e4589f2462e79ac8a726ab15bc23ca74f906558b156c7cb8c2e32cd))) (br 143 (k 8 18 0x7e962cd2f4b934c0fad934c6c97669a3e229294145c669b66cc95092f55a55d1b28a3366a8ea7733145aba6ab5a374128e9a94b44e222f557b586f4d6c31728a4aa768dc245ca12569492b59a4ac958252444b0525664395e44ae2f69182389e55908960ab2bb2e4bd04aa242b274b10fe2e92b4dfa0db44cb14eb040ce8da24b685a54a11f4ad365329f11e4ea225e94549436e8e9b90e55c8f8b8d63fa16953f449a229e9b6ad212bd609113f48f699b2af038b34b92f45cb64d388827caac48ca8929284af44f9569a8d640a744663a959194fa55822750b09f4952ac1365322c4ab42c3c912cd09f8b95685b4dfaa7) (br 147 (k 8 17 0x1fc6f17266a4a7e93224d112f477609869f04fb659a60a3c51d1d244831a69f1b28f889464c832a244460a328a39aa747d13e81a54a4af5823352b19a9f245faa70cd2f4c1a79135cebe9f9860691dcdec1454d32e6c3254fd13a2554e589b2cd294539b2bd4f834e6658b353d45427d5566932d90ca2892e7e942c32f5222c4ad933a1a6e50e0a9aa74609b6589a6951736caf63a2c49936c8b932d9162c32f55ab7) (k 8 18 0x11d28e254bd8e89956c6d0310656a3a1768dbf4ad28cfe378ad28c3c90e89a0a4d49358851a3465334bd5da16c1454568c158a168ab4c254cd88a4a495112f55a4cb64929fa334fd21e36c34f8c336cbb0ad6c92e58b3427432b35765692a85b051e2f489a750517a95183251223348f5d93e4b656fd27ea388351c4faee6a36461d1e564ae671153836e22569fabd2367ea22d324a7e97a56b0c529377ea226caec9b8328ba8d21d052f57653b055e4146b57c66cfc6f0a68c95a3b9fc34c6fcb8ee895fc6d983134dca38bd30eb6a7a6e30d228ea9c2b4fd669b6a39726191d60ac45c5224f89f4753a4757a54d1d27cb156b644fc556f17))))))
(br 92
(br 135
(k 8 14 0x12b2acb747cb11374794a45d1f51d5a48d3528547246a3c7dbebb0b746d0a4aa2a44cdb4c4959284f92adf50d1b13e57c966a2dd074960a20e8b1f6768bb6437d2529c53add072aa92d45b23657641e8e4ed81364bd8ab0c28eaea495e2767724d032bd761b4a514a8d1be53a76a24a93b126a3ae69d85db7e4681b6c95046af32555683138fb04959366da424a84fa8661cac22d0a9b47e36495324d53b45c8c9259593645d4154e6edb0a756d47abb028195f05609411ec9f234a1a8e91a549add49ba3e91b6d216f9432a6a19273714a4ea9d6ecf)
(br 93
(br 86 (k 6 13 0x3642468bc9511275b6609531f0358e65591e5b6d9521171651adb3b98615685a35b2df17751c6340c936d9b28b848c6314c8f6da168ba34836fabc97) (br 78 (k 6 13 0x29d170fa8f92ea3a2e4cb3c9a8f25493e1343a8e2a69dcaf26b11285b6df1be4fa8c23c9b58a42fd22e0f6b3b6c9f23459cee3793e4da95be5389a8554194adb678cf29d3b82b048b94ec3) (br 82 (k 6 12 0xcf10b89a425899efd1ec26d8e35a6467b7ca30a75248914e95c7c174714696554d1742d124f9ddbe51b6c2349926dbe106db6794ec1) (k 8 19 0xd658b1ccf3044cc998fa2e2a2b292345d116c91259caf1a84adb4f5216f93d2c5fa13e22dc4214f58244c9b28aa58db89a42891474cd3745c22e551ad4744c7c356d88bb6cf245c44b1cc189d464a45c18ea72aca191a264fa168bb7c4649b6fa645458e61bf62a8d18222e92b059f0519e608df2e2c113b45d111dd1236c7944ea32509b6f9327ec551a6d09227cc333d210db52e46bea8ea0a42df142549ee4a15edf388a12bc6d0d64db7d3244d2b0aa35c7d170ee4da56c73662275))))
(br 86
(k 8 16 0x88a9a42d412ac8d6fa2e51a9caf2dc47d475391e9ba2e41d3729c4bc5d5e234469370b1065191e4d9d51727dbe0ea9d20e6f96c975b8a72dc4db7d56d904fc7c5393f05174df559460612748b8fa7d176d83fa34a757b0442e3e2ae88a171f28c9d6d8db9b952116998a953c2e0e44c9b47c52962a72668f94f078b88f9b31714d2522e83a9d5e162a723d074dc4fe67175bb4c990db27c8f45d4e1268f27e0e1a66da9cb15b9bec3)
(br 149
(br 111 (k 7 15 0x1475069ac4a22a71464aabc5eab213f11afa9ac4911a989fa391a24a9f8b88d145469454d57aa791b64a386da9e468b91751e3ec713a53b0448d41176b23582be46afa9aa3a354154c9f6d94125511909115067acf11a214a1cd53a4f5218a99ec3) (k 8 18 0x58926c322e9188d274bd61a9c92a9aa3a869ba3edb23e929461470745d869f22e23f17839174fc4462e53c1d4346d4d495b224b174ddb660abc88aaea6932a19217e89f30d822a29ac4488d354329a9ac950799911304fd2567a13ec491b113f54341d418f8b3a4289bf5078a8c3199b1a6ea6af290bf562c7054e6adbab898d5e0a9e9052349d54482a6a9dcf69a1dd3551ca0a6b3749c3793330e6e305a7178d9171e46db5a61cd4850bca15173d8d2d692661b124f89f624ea284a927cfb050aea67215653d4d6eed6b124fa544a93ea58888d50511135a8b0620ca11bd2388a54b88d9c0af2a0c145799b4dc83529a627d5334d2a46c864acf))
(br 79
(br 137 (k 5 11 0x9996285883a396ec728c304778593a8ab7cab23e5b947255051f4a563b6cbd) (br 131 (k 6 15 0x24ca5274a709da2e4bc7cb142d154a93326681d8cdf52890a0a43654df4682572a9340c8337efec714e85a2a4a962bd24a42d4745dbe5396ed911a7e93a51a0ac3) (br 143 (br 108 (k 3 4 0x2671123d25) (br 94 (k 0 0 0x0) (br 96 (k 5 8 0x36d3d206498936795e9ea546da9653a9428f35254a56d94e9d) (k 6 19 0xa72bf26ceb4ec4afe7b0fc4d94e55dac18e4da55fb5711653dd4491fa359c453a2255a3c992424d83d91e9567c9499c6c2748d88a36db)))) (k 6 13 0x19e6f9b663a0c63b0ca340c6f8931ccc354e4e42e662172733cee8c8418afccd475ac86a988d1d4bd61c9e9e414b18b8c756c99304b781a9c304bd8ba0633e369b))))
(br 163
(br 58 (k 6 14 0xaf31d4328c57861b7e36889468304850b252653d0a98294b1137d9e264df63986a7083579264f54f1f033aaea1932c728d4f1316e519be6194b07) (br 44 (k 6 10 0x11a898d6234bd5394c4690436cc33651a5e9dc5e8ba3691a82cf450c58d3d3d44d063042f4f46b8fa5437d865b98307) (br 37 (k 6 10 0x2e6a18d71f29c6d8a763c4c61c1c5792e365be1bc771fca745d866d881d946fd0453ac4c36785337d8e83) (br 30 (k 7 13 0x12655c7c2f4772dc6fa788d44a7aa70a763c4c6f95661c1c6fa36518953f46d2268d2751218f4f47d13208a7abc4e97a46a9d13298cf31c51abcee18654926c72bd13b988d275052567a28cab30e0e83) (br 23 (k 6 13 0x5051b3b8d71f14c28cc31dd3331d0345e9e9ba9c61c1c6396e4b957130c137ca3a78a544ab69e96b42d0346ca39b86395e894f45595f4f46e3e838c72ae2683) (br 16 (k 6 13 0x57a0d371aca330cc72dd1315e6394e358b71bd5f4fe265324e8b8af9b89331ca78f8c7898cf2acc328caf31d067726e12acf2f4d936e3e3058e0feab28ca76f96f3d0c1579566196f07) (k 8 18 0xaf103679464b95e40d8e2bc81b1c8baaacf9ba0c48d9e99a2e93a6e57a7e19e8b37cc128cc32f4c7a789d234a520a6d94677418c722c4e91a52a0d122f48d9ea9c418c136ccf0cf41a5cc7a789325cd636cb153853a27761126bcb8cf304c736c49956891266bb99210ce95364c12aea195e53b6d1b3b94545460a567b1f0a71bd3f53c83639565192e5bc4c3055e29ca35596e12e5bac4a361c1c3f95ead8cf31e9e49cc79e8b789863a7a838f8a5274a92f46da344e91b3d5391f2bc97126c70938fb3c67b0c11aa7679566192e2358e57a3651a0cee37cab30cb78381448d334fd3737ca7c5d275389325cab29c57956a09de3e838db89858b1caf19f37146295121e4a33b88d9ea9ca78afb98c13ba7b1f41c559464bc4d0613)))))))
(br 65
(br 184 (k 7 13 0x26edf09a94e1fb574dd3c6fa4b3791a06cf0a0d3d3b4dd9e899b285a67171734f59e2ad4346db25e92550da64d52345cb163c7c92a1623cdf618d928cc39dc1c17aa727743938cf81a269b911265253f47f14e8ca3c4959e978f8953f4bd6391f42d5e505374cd5930d4d444679b293a6661c2d136f8b5b7c4a8fafd187114962f55) (br 191 (k 6 11 0x4cd9f4f59c2c57791a073744cc70cf4ce6ead94e89c5c45ee631e3248d3b42e7b1f27661c1c4dcdf8ba068988b9dd5746541276a0cf63f55) (br 198 (k 6 11 0x13b5063e85b3caf31c889467e98f2713d4ce1688a8289b7c4d5276f9fa92a231714f8392e4ed4353cc12ad5e6391b565074453545dbe45c3f62e6fd3d4340d3b679174d457cecab27a9dc2e3f63) (br 205 (k 7 14 0x186df4dcaf31c0ae9e4b5318bae6ada6637cfd9ba7645e1681b3c639a64995945d9e55a169da371f1a6b59be6098e498df618a330e770720a2769ac7d2740d1345e22518af24ccf2ac6797b0b30dfaa688f29cd94cd131fb1f928d94cccf2aca0a670b30dbf55) (br 212 (k 7 13 0x91a369bb7c5cd572236791a06cf11b4966e2c4d94550ba7a27170b148499445256797a6998263c7c4dd3347e2e85a770721626e539b72740d9e3047f23c978f8bd6390b4955e266a0c2c8fa4a93a93114d5be3f5254462f55) (br 219 (k 6 15 0xc30ab8ce6fc8d6b40c8fa7b3cc70df31e4689a07371199b94e42e9e89c5cacad2909234ee7a31e32a7c7cb59be6098e49a7661c1c42d3b93937818df8994142d3b8f8a4bf5254462f55) (br 226 (k 7 13 0x2468da6edf06394e55d6b4dd3c92cde4681b3c3f51b6166e47a32b991542d19a7a27171594a96289a9e908b18c89da5535454759ec7c5797ab59be6098e31d2623cdf618c728cc39dc1c50d3b9390b216a74cc92cde2e31d37818ab89979564aca26909dc4e8ea52a241f92e6ca6c60c64889fa60cf63f55) (k 8 13 0x41d1f14e55986df2162349d6c982af058d3e2e8594f1acb14853d8fa06cf23e4d4954167a58b1c29dbe8f91724d0b48cdf578b16393d5d48fc454324325679d42aca76fa3e42c6fb64c1579172bcdf47d8e111c08f27ed3c7e9833d0f2254b17edcd9e3d09b94f2340d9e29f2346d376f8679be9b16285d3e2e1dc4a97b3d53e3e31cc11bec318e519873b839644d4a7c450b4ee4e222b3aae7eb3caf266c74de061b6df8986da7b35565892c492a7b411fa88a4b3b13d679b2699fb0b8f93b4cc89a6edf2ca58986fd29f2523e61c462f55))))))))
(k 6 15 0x899138baeab712d465354ed9e93a2629ecf34cc729e3e47d538bc44296169aa828b96e505214cd534dd274d51145d9e2bca32dd175e9356c986df26a44cd9828fa47ca0b3d4b25))))))))
(br 86 (br 97 (k 8 17 0x92c8d1b096a46fd2671128eadc954e2bc57d1d1b27d332c6561470b177254ce6f1717f56d2b4dc3f8aeaaad642dfb4f57c5fccd85a5658a8e3da873f06b56d2b1f92b33a7c8f5389f86b4f8fea723d6f272669583ba128bcdc8ba3c5797a5092d92cad7650e16df242ba99a5184460abaaa51929d099e88520a66a7aa75dc42aee9d4266658c56d193aa8a2d77f58e0a59554265193a8cd328a982e34359564dd0e518acad659224a98299a8515e90a0a66dde1623ca758c1c538aaad69fa9e8e24b2b2065ea9d770f) (br 102 (k 8 19 0x10b5048da2224e4adb11e365163b88fc45594f92550c4663a85a82888893649992c7db648d0b21691c7e9ea7136224592549f53d4e3b92e3f88e92f1f47b4c5050b475116daec50cfd5392629c934392e0954ca926ca9c4f90e8355946286db5dd1c4955647c25532a4a326caad4e5dcfc24b1f53cfd6d8db5dcdc23d76518929fadb53a3614e8956459465a6224595648dc2d194fc5c2c4875591f45d3ea394628e7727d4e29c975dc3c14e992c49d5a54910a4a94a88c65570712734c3fa8e9fccd4f12b2340d4e4f5474ce862245911744da44962ed9266262c53629d4f3f54145d1b49423c7f2da666e22f332671140d3b4f49da8e8bb64b1838398d649a9cbb3661eb7) (br 105 (k 7 11 0x1174fc7e9526ccdd2721688a2f070d98ba12af13d91a362468ea22a713e47a2c6cc964e494d94450983889a6e2c53f83ccc89b662eb7212444889528ec2c294fd446171f53a6e0b144d4e9bccc295114f8ba589b71f0a553c2e2e2165296255a9e0ec1) (br 108 (k 8 14 0x29d0f12b54516969174ad1d4f89310e4a9272327d4e48b7c13731a7f236f8498f72353a2eaf0712229553a1e47ca76faac4452553892a9d3726e4963b1f44c496472b29e5163ea3c2dbe2624ae8ab2b7c9729c1fd0e4c927258b8ab36c36e4b2345d3b87aec53a364f9768ba0eb114e999136f87b474b18b91326d114ec4f9374514e4f9144751153a668b8ce8d89f45a144f9367509f21c8b46d0aa92457ab7) (br 94 (k 6 11 0x594490b23ed443e92b3d2c4254c29e96309113328faaa90aa90611c54e23ea7ac893a9d1f1368fd26f25891f0a71d6ca116a29ed24b12a23a9638924ad2db) (br 91 (k 3 4 0x8f2bcdf2270f) (k 8 18 0x8f2bc4748d44ab22ca320ea99525199687754d0b51c5f5086b21c8f42d17579134cd0b51d26df2066f90e53d69525592646753d44932aca9ea21492ab1a958550c55953d451e29caa8db51cc9234f5474753b45d25ba899525199693a52ca1833bfac2ab94a88a4b230677324d0357c7c52499a895147d1e4952e4e95f0f1023b842a1e461528c944834994a1054d84496d0f20d4e9323244a8e85a14774f89d14e85c145d0aaa0aa744ad287c4d3d10b82a7a2ea263927b090852950f195594621c932947b10e11a931128727d2a283474ed239ec7c44895194a32c832a9d17548a38cc2d5e2321169f45cdf11e81abd131f23244c2c9d6d8919dc9340d1f0db8f8c64695652889955052952611a4eb6c93294eedf109438a5235b69e92582abc8890540a06858f6414df5594a1ed52a75db042250a82844a7d176d976b1))))))) (k 8 16 0x9554d0b0a3a16852960a58aac549622a4c12c5fa4148128ca926481ac51a21ea927d3ac313a58899c14b14f50f60adc8ba165588aa233d182b126288a4e2be5687a8c548fa38c85865baf4879491e53e5e9055888ba6b6527b4928e95c4451d2b9ac0cacaf58645d054455124292d1c2db0ea58e62258681a7d0f5bb344fd7521ea95460a20a43a7c8128d3a27d111650322d9a5892a4ad3345cb743d7a22e87af55ed91060f2bd10e9d2544acf4939792564a87c1582df0cd3649d2c4a961982285111112559a5494258a44d95bb4c45e6669899c2d26818cd618732ac3992c5757c93099999271730d222868f91f4667a99a630b122c3b196b24e98c2c5ad573311f4953345d27632168aa2e1ae66c340d3e11e57b0c9f58c58a0b174184d63e99a2b1720a8ba668ab0e56c7))))))))
  · exact (br 109
(br 105
(br 86 (k 8 16 0x929228b8770ee9f25c9aa5248993114bd259991e33c9499f336fb3499894a223e9114eccd0b2ed2e6f91ec112725d3745d25326662eccf19e69465bf4514f41d273785797a891a48fb264a66e660ea5d93a971629f3e9bf2119e8593749d17304ab9491f42c9aca44e8c294a3f69349178c8c164cb44e99e44485af4a144850a2732494722f511bc845d5e8897a89ac8cfb4883d8c9292b8d948a525ea9a6683a6f0b11757b3d92fd) (br 93 (k 6 13 0x9d4945cc9f4e9ec3d89721c7e97917298a5234b12449d285292ebf492a6e212bd2bd2e43a3c1374965e0b93715c17ab91ebd0fd2e25d3a2745b4fb0499aa62253510e6e56d3393a2edf) (br 100 (k 6 12 0x3f4c12f49549d2111e22efd23d5e25d1728cc123e769689745d073fc543f8d64551e88a0f1f266bfa26a9a9e4ccee8f91f9b91583a4f0b0cd1e481224a151a0e234cd295fa8892acf) (k 8 18 0x172cf1279a8de94a741fc6b2249d5ea5b1512eb11094bd46284849c5be2134342e0e12acd1e513b088aa42791564a2f4b1274a1525097ea2224e7e9f43f9bd171fb0919e949174de2adf418234a52e4eb151fb0b172cf1be8aa427ea669d1fab1304262749da3f15484284694e99b2d25e92cccfd11f5291a7ec2451ac4c1108df41c889336fc9c6fa4a88a0f173045e2748aa1699af47eac451a5a4ea22b93047a454731ac7e8e6cf222af25c94a6667b7cc125d541fe664852d42652bf87f2be3e858971eca35890926694a74b1b1a448f93547d1542c95608df28c9ec441bc6137d122773342e922553547d8d94b053a2bc448fe4e96d1f528fd42d1f5089292d529fa4ba8c1c53a4ab05629f))))
(br 111 (br 140 (k 6 11 0x17749c57e4ea2d1d4f4dd1722a66a8a2134751506425454893e426e256d0c4de2a1772f4d612a289329ca35165b631094852d5d89bcb58a19b2d4850967a532b) (k 8 16 0x346bbb346294f212f494922c15146297a27cde4dc54fd09d4d49b9b93d4a4a8a6f33669332d2a09a499a284c93794aecbd32dfa08395b3cbb4bd2984a8499926aba0e4b89d2449f0e6834ae6eab09995a2651d331dd17b989d4d49b0ad2eeee4da366e51c4993246ab6be3f4bd3345dac224b2b50e128d2d85dd2461e56a7a86b9c252932844d274fa34679264c91aad2ec9b976c3a4f2b378509d49f2569b937a7937b9aecf20e30926469176b909d1fca3678cf538991e57694a850627c27d3246b14ad129526aa49441a395abd13a4a55ac14b8ad20d2b55cb41fc5dccc91a8850912488ea24b4956ccd9a13e57ccd5551cad2ed8245c4cc9e8a27d472b4bb18299564569325dd265a0cbadcdca3c9c5258a2459a5399e5dcce4305)) (br 126 (br 85 (k 4 6 0x7f2743053e6b9924b64e97) (br 100 (k 8 19 0x1092132701248956a347b1fc37a12872049394a9926e9b679335bd2726616256a1a6e5ec9c47b354e4dc5297b8d13e4c97a6f11a9b8aabc14eaf85a7a948cd2f62a9704d2259e4cd3d4a499af54e49d338586f26e2aa313344889a2aaa0d68d2f62ac1266c2a7ab0a9e898a721d1720e5629355be852a56afa089999e94d3c9ecae5a25db95dd094cd3b4aee62bcc125f2d097a355e889425e8fa6f15e8890e6ebb) (k 6 12 0xa325694a4a52aeccb17a274af5d89f0934f95ac114257935a4ad2ac8b1285324ce52bb1575ad825da5e51b5d2f3715e939095d8276668595a94b04b115abd4b83294a1897384a52bb32d432d))) (br 132 (k 7 12 0x55992c104e9232d35cc960a5c4b99214e67b259a32542a30f6968c960c9c25d82454c133d47191424b83a8d71533ca725ccd2f5923057b33e32af12e53a564b4af142974ca4e6b8a335d273d897478a4a5c46c65553258214b195044693ac1a687d29499a8e8fa764ce5693cb64abb) (br 102 (k 8 16 0x27a4a4c951d8c29e5e4f62292aec4aa0a58851d0d2f0554149d51c1c2ad053f946cb5392d63549929438bc9c5044baef4f45d251938596d5c4ba0a55855ca5591e65b51064a8c97b1976ab907146cb4951793d14948f225d5f4dd9255a0a44492a22976250515aab15a60b242acc9888c960ca460a4a7996ccca7a6688a0e9294e1bd2529e8208f2f4a59294e88abd2d0ca92a8ac164864c4492b04cb41e0a1921a4c956ccc64c9d5624f2f41e332114606f44a5248cdd82838af31a37a8c0de892568290b048fa2f07648c123ccb55851a9caf2ee3315) (k 7 15 0xa724e9909796993252321f97aa30829bc991f48c993155d84157721b785dc94992f464a324ac555e0999b83e8c292933378a88acdd49a2a2e9714345cbb2562ac9ab83b9371522a3faac9295a4c48d2562ac90bb25d26b7c1666315555150517264c944e90562a647d2525c9568c99315968928934cc14c946419576969568c9931545e4ec1))))))
(br 107
(br 130
(k 6 11 0xc725c274cb2b582bb48c9184bc7cbb96b4c2e5aa5696e888bb535119092211aa095abb282b129d8248d1f15a60d353b03103534ad4e92325b135da8edf)
(br 105
(br 133 (k 7 14 0x4dd415748fdbd692760d265a54a5a09074bcc1a79415564b2124aa79fa485835112590d14444c1ae8fd306825245689ac92a5852e64b2d1374959632d9383c544b51f7e9824dd9688917032222debd444a57e8a2b025da2abd1a492c45820ea4a952691374bade5daf4589dd5b33) (br 93 (k 7 15 0x1bc3f2048797b04df0891b47d4d8f6b12e46590ea90bd17a819f5829709196952454a9484916587948523113136fa948aa0690a26658bd32dbe9d02d97a895293a4b890a25824cd0394a122e644a94975cbf44b8be8987e924391228946497a4258c257a464312a622464a942596484b144e06ad) (br 88 (k 7 14 0x2a28f9f5412c31711fa49525cc949289d5196e2deb61f46f4962683c544be82838ad92c844bc6d1f49d255821f49528e4a26d5b4ec60a5f292255a4ed6e22abd22a54c7e0e55ccc97a3ea88bd2b64632eb612ac128cb712ead15b5b2ae670910947d9656ac24256f03) (br 138 (k 7 15 0x32cbd20e41d131f0d23ba5a3057b331525c84f96c691dc458e6bd448bc1a47732cbdada3e1a4772f666390895297a431174a97a528fd3a9342e51a204895297a5724a838951f5fa14a3b97afd304df41d12611335e8bd3ba4625ea59692356d961d6066b11a40d2a254975c89726d7a4850728d4a7f1be1128ca94c13e8bdac8df2dc97b04cb9693b8b8b741d529d) (k 8 15 0x96c8d2f156ada071305745a833b0de4d9134ec4d9969dcf4fe48d5340cd64b5454875640d21c189fc4c3fced53b289ecb4df27f1340ede25f21ad97541c94bf54d306a29d17a4452d2f54a2a52a9a8752427709f6095a5b8b7984977ecec2b65e609fa2adbf2d1825b8ab6faf53b3312aaca2622eb61ccf62a5564d87b2de76283033f52d1827e855a2d518396f3345d3a274a91cc56e5eaca7a899976f25d033596344c7b26c88d6d3b32cea5bc9740c3d96f5b212cb12e99cecff1f)))))
(br 100
(k 7 12 0x95484a56595a5b8a52b5464bc0c99916294ad8192e454ad51bf41954522f1522e954488ac84a33f87f25d0328c90a128aa554ec11321dd1f8aa5a84a063e8a928d1540d4a47d034a44b676a0a7aa294b0b455fac7)
(br 85
(k 6 10 0x17a45bf497242424994a861465234cd2d4554a282fd4252309d909fa9954b1c48d7a569526397265896a7656df)
(br 140
(k 7 14 0x14a41b2d073545192e2f5226394d2dcad4e8a52e4bd2b4b7176a0916d528c9790c0c25cd590b04274d54b4bd24ca35d8a7658cb63865aed6f14e6ab1e16116bb14e90b04a311653b2cb781c549b8bd47ccf91996a99614be5709242454bb4a6464a656df)
(br 145
(br 65 (k 7 13 0x15b19697a4a51a12a28ab94697a4b159690928e6690aec47d2984a8a968d528e2a09a4eaed0799b1c1f8f62449d31d612baa0cf477658891dccb5196f030c73ca1213abd2e4d63d89e8fa52a2a4d274274f2932f57613b3d1947741d96df) (br 60 (k 6 11 0xdf41c8f92631e76859764db549d2544bd824e9523d996518d53060624b2d17733266306c2d1c55be2649d2c4cf2f6128d) (br 55 (k 6 11 0x5ecbe12bb1095da5c9d21265b1c4a48912f0958892cccc70ce5ec1085d5d825d98e29a5e83c8460d21608c165c0c2767a4aa261266b22a4edec3b12d2edf) (k 8 15 0x2558251c54c709b6098e2f4a324d77090c1a0a5b0317a4c926df1965184aa27290ee448c2a92e58231c97274a925e5897a49aec4a65aa3848a093acb27a4ab542ec9d51962c1818bd30451a5e8992ac7253a327a94ab68189599ddd096fa348a8bb848c128e066f8c127a58ab3032668ab7c2ee5e4a96309468f45ad0b26d82639766f85eb04cb18e5dc246a9830325e4aa12df4691c998fa538d541c5da5e1227a8d6f90737e4251126588df41cbb5e93a196bb1525c97d84b0465aae254b128e121971596b1c539aa60c0c549228a9823058e84b7d1a5b097ccd824257632c7b30458c2531638cb354c18188ad85a312ac74a5096f897a42c1097af49384aecc712b151830341c3592663b7d2e65))))
(br 160 (k 8 17 0xa9a7685a2697b046fae437e7a584c78996227eabc4ccb40d3b172609be97963331aa3aa4b492d884a078b5246626665a172f565b726433526e61bf3d28c81a2a8fc4cb1af8df2c49da0689a42c12ecb92663ba06d54b8ad3541525c932cb37e7a4549d898df979622772f60a34de3549d1034ef161ab8bb98b931d73238df3792e1723a9ab8b2087ecbca31fb3d2c666454b0a3f132c53daf9328d3c82a2bb22e66a9a768199685a35072d) (br 150 (br 65 (k 6 12 0x9b8639fa6b99dad53097dac6324e661fa90cccdfa9aec7b14753ed63d87b5dc0c5848b28cc725dfa8a8d52de073b32c4cdfa90a070b) (br 60 (k 6 11 0x172d51826faf49d0d551475495524b8a318e51b5453b2cc18193b42d3340e2a27aa893d9bc4d5326c4bd764dccc5393b2b6f8bd40e128d) (br 55 (k 7 17 0x90b04a94541149f99bf4c718e8ac2d1318303136df0a9658308b6264e6368aabb1767f22c45a5e9d17a54a5c89a56c77e88acbccb055e5f29645518aced2b608d51ec8714ccb2c4c181853d4918e5e9eccd03849371373351d2b4bdbe8d) (k 8 17 0x4da1243cf495ac3132c42e4cb21e7a9792f589477311f2c55251903639828a93344dbf5f05dc7c9b4fca37e91f2c60626dbe40d2f84cdc17a49bf4c72d60fabd5d91649c2492a7a51c5666426c60b999bf4608935dc26a66f858dfc58dac2c57635936a337e0649460a2a928773b22c8aa4abb8985e8ee49bf4c7454b5c0e16971724edaa3e92f4e8d514d574447b37ccb1764e98281a2a4ed8e8fc4c2e67b7522a6fd641f489548c2388d2489824e936a3063999969dcbc4497281ac42c53d99a07094696c7e8a9224995d8a91a49963899c4cb1819135d5291749b4bdbe2c49eccd03848494a79791531ca94a5629eccc304bb3f6675318e8ac2c7ea2b130bb1ac8bbfad70337d2e65)))) (k 6 10 0xdf5ac60a6c51aec6f8bd94ca35d95728db337d37031fa6fd4c8a9154a6073b0a35da5eb59bf1325e2f5337ea070b)))))))))
(br 111
(br 149
(br 85 (k 6 12 0x66a0c212cd5396e565095e9724b5231fd8f3d2ba7eaa29fa43291292a59a90ccc50a4a3e92a529828919a254a0b3521418cd2755acf) (br 140 (k 6 14 0x83234425464aab61d5a92dd4d908cb444af58cc14fe5e66b142b793254b76299a97a7460e8ead94d2f52d2be42484c74fe5ebb13f4dd4351d9f6465aa28a38492a4b54d909434b5112859acf18329) (br 80 (k 8 15 0x9999e4ee6c4e977af13a6f13a4259e4259a6acdc6697694e1c7e99b7d0518f3093359e9993726f594bcc75ddcc44ccd32a8a33cbd31cea33ccd529413f5ab692a22a4c79992266a4e7ed7ca290954513679aa669099bd544e8cd4259e4bd0933d3f5d9554d653230ad6797a638449e4fd6a8a3dfca74dc5393acb2e4a094ac72f49b96153b567a2a5092229d1e49eab4bd0f2d5ac84eb3cbd13a52b1c2a59ed58996131d9b2d) (k 8 17 0xd509d44b224c841584c722444a9d5251c6297b3d84a8c2a73da8a825d19e9f8aada5af33d3f9e9e4212c52f4ad2646aaa546051e124dcdd8a6a95293a8cc7278ba2c2c531d954947f16b5858a5399f034fcf359212678ee33e664d860b158e27e84aa73724a9b31d7631d4f210de41abec38ee5396b19e9b9bc4c67a4263884a5eb74de064dd175793d2ed295e91730e3ba2e18ad545d8f3d9691741c8192a97a5b0927e28d5f53d2f81ae667921159b5ac2a1cf65ac7468cb2f5032be81996c7106770356d73d96a131741cde5846299e5ea5b0912f818bb12e5ac72ba40cbd4be1231e427e98745d8318f3d96a0cf323))))
(br 93
(br 137 (k 7 14 0x18eaba5f2d524bd2460fe97cb57f638bfb36b1cb53f4ce2e2aacdcb54e66ca731c56b2c63a4e82133bb83fe2d9b4bcdf2d26e6e8d13f53a2e9b95a26f2d4fd15678529338725e6f06649a0c1b4794fca9c4b3e98c8d8ea10864f4ad27a56cdcae238b1ccd574dd3f8bb4c60942147534fd2f31d379693731c9b2b66705) (k 8 16 0x9b909214d67b374bd052428285f27e5f2745c4154e93aae1773564ea298f1adfb3d55c5264eab98f2f24e84927bb94e63c84232cb93c16b64bd211634251a27e8d415aa416a697c9c5f5a9284abd464f77105cb8be1469d2959610539906238fe8d274a5508908bd26c7b997b66cd52826aee52f2429faa294ddc909ab9ea0ba327a56a333524251a5f099b9214bca70dc470fea2a5ec734c0fe8d264a5639a6a114e23aaebd0c79086e9ea6e93a7c8c6393651cc74f52fb9863dccad2b73d4bca309363d3e46a093d5acaba925ec8ca3242a2a7a9b9b87911a52a82c729f2f2f5421739093f2753c4dcdd1709f93a9f2f6991128460d9b5ac8e24ca1938bfa4ca163dcc1822758a6a9bd1232a7a1bca15693d2a4ad16857942474dcde0b33))
(br 163
(k 8 14 0x16323258d936aca396cdd5155d1725a4b4c755a0b27252ac93d5655d8c855c54c15d55198831ed64d9973d18ecd9692d25b31828d53058366c6697a5c9aa4b26abbb2c60aac60a6e6e20c972ad551964d95662dcd050ab5ced74f0a76593737978cb26cab33c5720b5b9fc0d53066d8a67c148e138471bd49839426392e14e4dc14b993656cb44ba0a508972853737b584b98e9b2b6f6334c72e4bd19a5ea446697aad10560a7d5733)
(br 86
(k 8 17 0x19e5e9824e98b2d4855b25231493ca563adc8c509233173e9b850a76d7330772bd9e9995b4f53ad30934bb0e4a533485719bc0c49cb72f4d5498fe2dd093053a44d03679054648d62dec89882a7c4d5a68c942812653a3f437a0a46c8c50c4d036785748d03415132358acb0cb12e5bc0d3a40d264a434a0ac10cd4a4d24697a9322499998969433332c4e8e72340c8d67aac94a7a1a65095646ccc96d0c699265091b136796e33daa6091325c8d62a6c2f4c132c8d1565e91a60a4e528b)
(br 79
(k 8 17 0x17399cb4bb943374645dc6b58d2966d559ba9e5cd559f8cd24429d1749d2625aa705105b8896d1aab3799d6c044b34c13566705ad86a983375556b8c9ec41515465825ca5262a6c4e84eccd9a5caac5fd735de6eab8a73167e22a2767a4994e62ae319284ab18b05a1aa6cb13d585964d865b349150899a7e37d6ccb82899cdc82d6d2f131564d85b92f5b12c9b32cab8a91532d8b12cae1ec9b2ac56d639b92e8bc54fe40c378ef5b62c94a2acb2ad3ad3)
(br 72 (br 170 (k 6 8 0x4649942493a124eca46596e66982a726ab098e5e9a64dccc65a6e31c975096e425821568cd84c76697b15) (br 191 (k 6 13 0x6696e56c6b32d8a5e8cb2f51305d0946983230cd91a5c91aacb589365a13371824493349d216288953a7b0526ad3) (k 8 16 0x13526d3accaf24cccc658c799a9c559428cc5454eb6978f624d9648d038c9362435b5ac9b8295b26d2ec5135304c74253a44cbd30466a26cb4989d254a514acd3054e182639ed6b14eab999612f48cb05a34262a0979ae46a1a0689d6c89dac1d4cd8c8ca46a26cb62d8c62a5233489a67632f4c534c2a697c8ec669b2ec219a5e9a6ab097c8ec655a6e69b2c2e40d1332d8e1428cb2cd3848a134d37b724e9089bc8d6554d138a8cd274af304d3998cb628a1a4689ca45094a2959a60a9c849195e983152d634d5733141466d665b16c7a915b5ec7b32e4608b32e6ad18cb3061263c8d4344e2a19b234bd0344e52163ad98f23415370c7469427b26eab26e662524da75a79b066d6cb722cbd31c3f9264ea0e94b2c63a86460d72326d2e13b2f1ed2919660d05562d262d8d3d8288aa7b234a494c0e324cc9b4a5a78d))) (br 65 (br 184 (k 7 15 0x18f0fd03212639ec1ae4689a868192e1ae6e82a3269d6c41e2a5399e8b143628c741d2626b3749d078a99ecb14e5c97a6586e63aac7ea4e40d136792644d235386798e5ec8c9bc0d138a9612acae87e2f8ee9ed6e6755) (br 191 (k 7 13 0x4cd2344c678a7d59ad030cd2e4bd354cf919038287b69d6cada868195b69a2c9ba0ea198e2475b24e4ecb11e5386e2d73340d8eab1115158724699c0ed6274c73d89ec8cd3414819a773ad95b4a4cf24d96334c722d5755) (br 198 (k 6 14 0x29e6b06b91a26a1a064ba0a8c9a75b16b91a0ea1a0689a2c48d5350d273b91e83b2c6394eab1a66799a6aa8250d0341c8ac4d1629c9d31cf648d1340c9ecceb6334bd559155447f24d2933d9755) (k 8 16 0x26f3314e3f29f8f40c91a2e93a86818a73f51589a2cb987e2d8cd5ea2225e062aea4a0f2340c948c734e2b1345d5458c6d2a6c233cde84903639ec5eb1699b7629cb92f4a7a5e93b1ec62ab332f6864bd331196ad8f4355cb74de06ab2de22b6f1ae46948fe67926dd97750c8ca7b37252c741ec658d43a99531fda650d3733e06cb0bba4ecd254bbcf52f91a0a2467b2ad0527b37999235050544447b03194a5438190589893a5e899eda6425291033f4a7455215ca5284cf49192189a0699a2416c6b9195682aa6659a681dcc8aa52699294f58781c66ab5b0d38cae69995b2b73334c4dd33adc0cb08de9ac4cf653d7313729d1731ec75b50cd329f13359234bd0750d2928697c0d1618e8bc548adbc6b24c81b3c28e6ec541d96155a7912b0a0f3332d579b)))) (k 7 12 0x196b9294d32f4cd0b9698b946a0a2750950b3c8c86b154cf205428292ea708d1e596505654bcd64d92319a83c64d318f03b9897b4d1940aba3349b4bc544e94a4b97a6399b291aa31cf64a53dad89d3f4c73553733))))))))
(br 105
(br 93
(br 139 (k 7 13 0xbf95f532a6575454b6d69fcdc2d9434f07f27edebf996564794f593aba9e9bc7c9697f9184f95e439ec539b91f48c8760e9f63115b1ad625e9e14c7b8f95727cb165a0b3b09727efe5a6ae5ae6f3307b96929ab83dbf4c1a88438fe7b2768fd5e669f99713) (br 147 (k 7 15 0x8732c4f99e4392e32d161824d16caf37d744bd3f55cb8a5f5b58ca4ceee62ff7358d5bdd97920b592e70a55d45b08416e6b0b0a9694a6aceca62a55b2527a2ab255ad4d4a4adcbd3d908d532d252d88d2b523092c20895ea5caf2129f2a5aa21294a5ccf5689709f5ea1d8333) (br 155 (k 7 14 0x14d4853f1aafd11e4f99e4b90e06226c0c5b32ebab59f44be06354c125c8197a873ed3c2aea8d647d7ea8a9f8a958d3b968b9c7d8553cad2aa9b23e5390c945755553e7667c97c5b563346b1e4b14bc87bd929b583f95c4f91c8f33c9721ec6276bdd5448d8eb64852f67c43dee464554d4be070905790f7f3d9830f6319fc9b09e9f0c64fa5c87b58b147eaf33) (br 67 (k 7 17 0x2faa75723d0342d2317a818f68891eadb5f2f2a61112fccd0b54eaf8b17399a1691dfc426a65fe164648f91b2c92a822f6671304326e264cd0342ee7b7157978d523d7a96d3c99a5e89996c5afe15e3dccd03b9897c0e9fa721637a269189b459034b69e2f43dc44af99a13971fa12f0acfabd40d822a685a07570bf2f25e9fa0696ad615d3c0fd7a57dfdaa97) (k 8 19 0x13f207413f489ae72d11e67a2c89a469fa5b2512f2f83ca7f2e2bc8b27efe1727f89ccc84831415824e9fa5689d1d46f4788d2c4cd49412514e3e711fc849951a66b04849825c91ad511923e48c25621258fc251aad1f882ccd252b4928fd03888889f4ad23c0f22ecbcca2085747a227e95a5f0be1729225e29aaec144444b54ad998a4cbc533f4ad23e123b0c61fa0c47c4c3548f449573e90956a4696c957a0cd92871244a684bf4d51aa24490c251aad24a84a3e8f578458fa84bf4424fd588c63aab54297)))))
(br 100
(br 103 (k 7 12 0x12521d0728d5250b342248322c877ea0e41d11478af51a94127849532551857a6c8f15e96a8dfa15e3ba3e50c2d6b22a9b83a347e8c22bca31b642484a3848a52ac55a3d9a1468d26c8f54ab4458e62a8cd36a8a3c9338fa42495078a845c54cd50a0695) (br 133 (br 63 (k 6 15 0x1571be9e29e9ea83578f9b747a5c4769ca7a67772ee77242aba7e19a7d19b6f99a2b0723f371824ab1c63a9e8b) (br 53 (k 5 8 0x1832f0ac60ac237a3f0726ea32263049599a3ec7097308deaf) (br 48 (k 5 12 0x692b475049642549faad1c4ea9717a669dc4564a99abc37a3e9f14ac7) (br 43 (k 5 9 0x41d1f0ea528ca7d12d4568298a8a9bc943b95e63ccc4b8de3b98e8b) (k 8 19 0x23e9711622a2a775dc6f22a8f0deaf12ac70479f447d5a3891e8b18c4aa06189bd2e294956386f579d44b91e1bd5e070319d52e2f8a308ccb224c1378389d4a3454c73b93e578441bc92a4f1f4b86f83a6e1bd3e5798e1b14931d074de4a0d26f27d37a78c7998479129731d16250ee3ab0e8395e638bc3ea660ea55a5d162f8de2b4a93b93e5798e3920e18e753e92d454c72d72741d379289727cc71dd134de66431152a51e5784ac958e4d))))) (br 138 (k 8 18 0x13663ae2b4a6290ccc92907379168bc7c8493b32d03379162dcc741eb22846d2370a304cb9689b41e2e7f18e83a2e22c6f31c2ac7c9b448bc6694a8b86694b6f45cfe548e445d379d936559961565311e839bd174490c4b5852986d37a2e0df6f4b5173f934224f6259161163294a892a5366595c2ba26c4b4b8aa894690222572328da28c8b25a909fd4a0aa892059a549847e8f63358251855af47728ca15b91f306458864da3f5356cadad696a2f3340cfe6b045936a3388ba28cf6254bd5b97565849174cb838cb41d17ce8794a54144d2120e479968d2f49592857a6c81a5c26d12bd17a81242a5285fa75) (k 7 16 0x52aaa4ad044aa2caec9517212a289da5e420b7a9deccb968cb3f6061572d40c4de42b7a8a55d934dccd9693b50d454b64f255e490a8a26cab96d051744c7c9da46294cd4fd27485551949527693c7d133d0ca4bcea33513529139292a091ade76cd06f2ad3b2349b44a7a2ba5d2714a3364a6115b2ac9b4dd2e669aca92b62d8f69d9363f9d63f33))))
(br 86
(br 133 (k 8 17 0x354c2aea4aa4b29185948e49292d356926918594de5590ea67902a925b1908c9f493d64d590a8a4953396889113597ed545dd0749e92ae9291c89092260a5b4934af2ac8cf2049754a3224a99c8499cb456512fdaaedc6a8a52552594893b0b291c895354d2bcab233c8154a32112c2a52ac93a48c852d112fdaaea492a664b48fc0d334b8a7a5c8e6374e252ac952972bccfc394f4ceee2429994757197773b9575153f31b3383e6c4e982908a0cb5453f69235732282893f6f215d9694289ac8a0c852d8cdc4b7a069389f23caf44857a27321c92130496983493489098289bc849d5e50a2439ac9032661be4aaf23d537f) (br 103 (k 8 17 0x26636b2257aae7761c998fb372dd074248b96e83a4e1aceeab8a349c9d2a5424cc909fb138895748d27818a128c9d23c5628483184a31cc37a749525dac50c372bd1f3d881942579ee4e2c67bc38571dc33ab87f0d6a95b83dd8d719b82bcf7272dd370d84dd273d9850914c561ecb74dc775b16e239098b95b50e4e9b884c5c4715e279dc818ee50adc909fb370b1484a334a065095f273d8af274255133daa4161fa84c5c4719a278e61a6bb3709d28cb1484d28f95e81c9cb70d89a9629d0574190244a8c41a8457a065ba54973b12a23ca52859a113331f53a227b736f3741d633faac4de5aa2a42849297e90923d5741c951f552485093f6aa9b) (br 148 (k 8 16 0x1095052545cc68a12f4af528bd4a89544e6a4264a89137b1a0e8b8bd4b51f40c849faa14b8754d5253b93b62d5b12aab32c3ba4e3d9564d9978d4f9095bac458aee0ba3e44c8332f1a31a757172a22d175070a2a9414652a4ce6a9d20665a762128bacacab0a75254a51637ea1325589491c5854dd1325484c951222e99a076528232a32954eedc89a069d93340c50bf5212bb0958889a949521335495124b4fd0c224849cab0a909d48ca5499cd53ba912e3ba0e8b89f2ad3a45cb5a0644d2525503c6a5d639b2828b93340c60cb4acc244ac8512224ea4cc8bc9d2140d3a5bc8bcb55d49caea5b334856355) (br 143 (k 8 17 0x5ead93e9b4f53b32c20e3b93c6b334953089533481284ea4ee7b091414f6129da8a81a5a8bc64354c23a9a49796e244af1a4a13d8961214bab6bd0ea378f6772851625e3d96f212863dc9c3dccc50a2e7620a424d22557a971cd0318248c9d56890aab0aac9534190a8a32e5a7ea4e2ac93a053726ca999a2e9d0a5b8899cb545486aa4867a556821054522e137252f5134b93e5b92432cb7ad9279d8f6558a69228aa0c25611c891a77555f48dbc8a7c85452aa1b92d0c43d1b4a15e70266c243949eb22b64693e14cb79d8f6559dc60a124893ebd1faa14493b32c50612a2a4296a4e44d5490c4cd225a90a4f5529632b1) (k 8 17 0x4f924ab0e43b95e50a24a909527643081668929d9bca4a833526cd2102cf93689a6e4a9a7521a53726f320d26f10c9bc48ae9f56f45ef24eca4cd423444af2851254ccc8b84bade3fced5b16f4325f0324612a4893c24fd1c9215052745c5565a9aa4e90c2484d64920e63e99a489dc84a84bd449450b7358763d9562ae6e1fc9f4d9a4bd09d24a4e66a84508d29b8a4a2aba208e41a4bd284ea284bd2096fa2c2445c356d6ad9564d9a692292bf9a54f9d97b790779d877a483a9de5a9b846508915ea2666b1)))))
(br 79
(br 191 (k 7 14 0x2126595c81a135b1faa2a422de4e16d03426b63d95665c7c2deb656cada633b588b155ccc56c2b1123ca127b32d627508fa253556496c2484ac6761ec5bad8b147d97152b632d5d56cae2c4a4cec60d6cab998ab32d178fa7499a4e2c4ee2c50e2b2a4ac66f0b) (br 177 (k 7 16 0x6a9ec3dd0d2f4948f09d99a4b11133425259392e8b95725d17a18574d66e1ed4323d2f8f93747d1726eab92eb11374ce5b151d8a1a5f1f23f3725cec4ee2c26f333d8ff6b0a68f83fa346d334226669d60a2247aac9ba4e2335d24b7341562425278f93547d3acb) (br 198 (k 7 12 0x4b527227151133d0774554f44a9284ad3330ab32cfe26cab44c7c65851cce222c5827ea748cc2c4ec9b2accb8f9615d525142fd3062a2522919634d7455a5d05588cb22ec13f5114e8871dd2725e1755) (br 205 (k 7 14 0x81a1290b04a34951105b9d8f64d9571f0cb8b92e5bc54aa9032b639a2b3f5bee64cc6be6629cf95b4a533aea624cd2d40e0a1464b2ad2eb11573f48f28d1132cee1967d5b87ececcb8b8c112d2e9d1464b8ee182b15850f0b) (br 212 (k 6 9 0x5050529f3d4cc40d339b99689c544ccfd9da0a65c7c9994992c2c9e9034865226cab99852d74978a9054ee3e32d1123e1755) (br 219 (k 7 15 0x89a6f331fc465098aade99933949338f8b11ec99c7d3b3b11f46677ab266949292593a4a49d1fcf78b27a8aa3e9b286928569793347ca63da2247aacb79174267a94a3e47cfe23f174eb2c658c15894f37a3f0b) (k 8 17 0x4b503485093f4a0a9e8bcf49d95626349588722549d956a7a74d2cc86aa26f22c4f22aed284ccc81a124ccfd9d936559971f075274f258ab22c6124ed5b26caf2ad125763315112b4a92aca330b13b26d4a5097a4959a26693cec9b2accb8f88d204a5284c115e898a88accc93b0eb789e9fa4256e66157335bf3e2919a32d4a6ad7499a4305156975883da6a99a3f3b56c608fa88aac5bd1f8b8facb4e91124eaba9e9bc953385d5458a2a8592d5151540d214490b25a82a4289cc9034549214688a24d24948ad7517ac92740cfd2269245e3247e122f44d95665c7cae8af44c549dab6559969d1964ceb64549789ac44de4a99c2eabc5)))))))
(br 72
(br 177 (k 7 11 0xb657942a5304cd2f45295b1ed3b3f87f559971f19a39a0649c611fd03638ee5791e9d24a82a0e52832b2ca343a3e194ae234268ca873b88c8ba328facb1ec334ca4692ac13f82068d3292ac141d2eb1) (br 191 (k 6 13 0x2f44bd5455414a516c6b22c7b12e5298eab11a0f665dcd5d4156e55465414c72f4ee0ca774b4bd32d0e1acab4bac49aa3e22d6f57430b1caf999629d1556395e479530b) (br 198 (k 6 9 0x1491fb3d1123cb32bc9496650958ccc5e94a6093b1f2d2aca330b0cd2048baf488996a58f899b05113f53a58494c9499a5a84b04fd589253f61755) (br 205 (k 7 15 0x8f116b71eca52acaa8aed55053d87d5191f11ce64b50317a84953334384aadcbe26690d54fd2f48d3b8612a5036383b8ca8491a4ab04b728d2eb112a15ea5254bd44ca46692a7e89731caf23eab0b20645c51917335b8614795e9d) (br 212 (k 6 8 0x41444cf44ed633313a5e96f40d4b1f24b0b2ba4a53a27666485292773358899a0684dec2764f3b8f8479f5594b61755) (br 219 (k 6 11 0x24e7ea433d10958ccc4853325d03bd9214cd279d9971f2ea53e4b0b121529826697a22e45ddcc726d3a9993d24329107a4ccd622825a6677b4ee3e2327d56492cb61755) (k 8 16 0x26a639373320c81a4e32d071f065304951f692ccab284895294bd44a32b12d2aca330b19a5e8ab4eccb8f9291fb334e92524b27485093f56224f1f2c4c7858cd2f49d24ab09fab12b64ce771f0fb0b41896a667ea069d18e4193b0b0614a8c13292eb109d5432c2ba5299adc414655b9dc256aac70ca975889d8f6b72bcb12accb8f8a3304871dcc72be1649d031848b92799adcaf4e92cba9fa525199e8b15e4896650999949665194263e56519858a0a2e84c7c3353a84ccc90a0684ca4256aec9a5e5cd4f92a0e256ea4cec2425fab12b30baaf4c44a423489d42cb11a489a4b321e490a26b28ca12252849064ed131f23e948cd99a74a1aca9ea3ead8894a50920e66486267eac496a32496b23ec2eabc5)))))))
(br 170
(br 37 (k 7 11 0x33c2c4d66793b6b13a7b16e57a3e998a34453a2759f3b095438ee578a34bc2c5893acb2122347325c955884a9e44b95e611557a1fa849e5424557210e9512a9712eb1669074bc22ce22eadca0b2d113f53a75) (br 30 (k 6 12 0x9512ab92f4872248d2bc5899e44a8c458b185a5c88a0e45c7d65a748488d414971fa955887916e89525195e94245572242308f240a9284912951124bac59a2eb434bc686eb0732c5d4453a75) (br 23 (k 7 16 0x3f99e44963154b458c244494258bf4848ca7e9aa3e9245092a0fd16378facd0ba5191e6111e65a7413393a0e8bc54f24245297315309fa4453a4ec7b32d0b669093f492ac27ec550313a5894acd1f88a9e4fd2227ea745193acd359613f446973252a8a512a58b34552e49dae8cd2760a75) (br 16 (k 8 18 0x4b4fd124cd27442e2ab7a069389d28d9a1322a4453a849fa294b12759a14acd274fdda8fc454f2146952c438a959a1f4771bcaf4e9ac2962a90a127e99a5d4fd4e9548aa5a849fa2c59a2a9114ed744e99b05067a94af23ca12562a14690a94d5849fa1463c916a52f47d2bc8f254a16682066bb59963d9199dc555b0958acf42e5098accd2914b0b1facf2a84a97aa323cc222efd4bd1123ccb197074ea0cc1) (br 9 (k 7 13 0x5292a2552eb1196236161f89732d035b8de7f22a849fa2859a30b3c3e9073792d3f5168ba669d09740d5d11a52c548acb509309594249286a2ec54f22848d2a8792c4a116250c25fa1aa42ce27ea544b8f2b12c2a5668baa5eb70e2248bb0722a81b2d113f53a75) (br 65 (k 7 16 0x266678a33542dcd599aa77313a3f44503358cf31c7723c4ce8681adc632ddac67879999eca08fa84969565294267a3b903b9a335b19e1fd4628c518928b5b89d47a224b53347daa47c479275bc543099acf19e1f8de5bac47633c5bccd1f3dcec28451a962a28ca5255621f5174eb2c12b332754130879565492e5193e8871dc99aaeafa9e8fc1d7749cde41c7749c8f25d170b) (br 191 (k 6 11 0xca4a942790f3991242d8e6445213cb32248aa8919a508aa2f49d2c4a13cd643559a7e8cd44d246694525c955894a50c244e8cb4962ab9) (k 8 15 0x11341c49443a192550e669b91f4b47b35dec91a6667a2a8191533ca1ccef69b20a1fa9d33d033587b2d9031fd3333d16455376b16294a2a5cd37c19654559e8f92999cec969fa5cd5d8a915949178f9174eb2c839466a99692a225a49d285497ec2c1e4498a8d549511454c24565a24ab0a948d284d58484cc9542d12bd4243cac4a17e84ba544bac438a959a25ea3157baadc8bb2ca499707444fd4ee6c65936b598333d154a493c7e764862626f6b5ec6aa5f3b99a06354cb25b25444fd8591128d1332c4589e3795e8b96e4bc7c91a268fad68ba66772828fa4a84a3c4be66d0abf4f27e8a929999964252191c1f37d320e5751525caea0a7b18e4b8ec5798e5b1463d9aef66fd6f60c2b06d3316c96a9281a226bb58d53f511496b60ef5b50c88a5f1f0b63dcde7633483c549d47d9763))))))))
(k 7 17 0x6b10335bf467c44a310335b5425cd62b06aa066b4b93a378ee6399e4b146638ee5b23c1accf438ee3786a92b336391e7b12e93a5e47a8631d1749c8f8f884b3c28ccf58a6a7f07792a2f1f9bcec9b9163de2c12eb11fccf455aa21d377e888a3e9d1fccf47d6c838848fa3c8c251a1c6f1dd6226e63ced033f9078f88b47d3acb)))))))
(br 103
(br 126 (br 85 (k 4 5 0x2c4b933444d4a66b241cd2740d3aad) (br 100 (k 7 16 0xaf1b48a9e46b21c194491d55f3d1fc579368b08722c8957a42a50874c93652aec63a7e3cc4c0c28d22a459b455388754542a9c4f22884d22d0240ca54c8a5113484aac69361e9d46d44a8c0819089e35a35131e4caa903ab0a52aa67a899135d9f42649b9090e10243b2c3f445035184c9d5855152554ab41ed163c89fa248b5291e518fa40832a2ca323d5221ca923d5acd) (k 8 15 0xaf2748ba3e6591731e262671755cc749e4628b2344ed249c6b28ee632cb9356aa55cc721e82bb1763f89557946ad2c62bc2bdaa334a358aa665d8e46b8856c8c32c932be468711c91b168fc9c44d1a44d1f53e5a32afab4c5c0aca391b1d7626444ac43924709524d50af31e46b9336aa2b4569762ecad4c8a3336124552594c8e82830932bccb1299d99685a272d5d8af28d5a12665aed2728caf1769399a424a7579472341cdc146578cb42d312053a63a0e4679))) (br 129 (k 8 19 0x444ab08b8294255adcaf99650a5a55c9c88a5a84861aa91628ccb4e822e56d54459a32d5e830af4199688d8c1ac8b41a7628431e322bd4282a0daa20ca965882a33655dc54a32d588d1c0da991847f24c8b2bc44e56a92e5aa6588a92a791fcaf1b49d424a95092712b554f651c448f18e669523eb546aa8623906b732e0a28e42656a327488abe325557f5c4b71ab2b919d4414a12bd9a2ae93a2284b34b74e9132852328299c155215284a1c3751ab45090e254ad4c8f68896e2d84ad4e9390e6f58509518a33f89523516414a350d11578a5444b763893a8c4a91256adc569424852b1166b248284c91684c9d771324588fa7f6ba0d1c48caf57658c717246c649099b551218cd0431e32831526388e93c8d056a8cd284999170532622bb) (br 132 (k 7 15 0x16ea10cd50ab4929165b946638b722d9ac9152ab09d8a15299b2d2423e99ac992857c65aabb055942cd19aa3274afaa921334b7648cd274af136a356851b5463c95772309da94c564883284c95dd1721d7654b2c45d615d95e0a95c562596b29099a64cb43359251543372ac5b98f239285195566952c926657cdcab2df238388d176b0c65ab2b) (k 8 14 0x2ec5292b51cbb82a46a90a9959065d92b2ee4641e325589925483a3593211aa6293a24b2b47d4342d2393cb4464b9184b127506a38a341cb71168fa559228429936c927ab981e8fe8d9188b8c84ccdd2585a260ca8d14cfacb0fa509168ba74227871fd1a1f48b53d0b8cb55771514328ec6494b73558e5d892cac92d0c839ab2325a94a7b0b9384a65b2350c5065b0bab92708351e5a5da85052aea249c56c2c49d6392a0f2b2ee8a24b2b48d0b1116495a5d941958c9445835264aa3cb67e4ac2a55e2a8f245b24ab0ad839ab232a305137519565464a2a4c915264976ad28e222b56e10656a8479524a96acb6660ad2a43291ea52559215f2b82c949595685a3291c1c2559282c4482b56422b255a468ca0c255255189521c8f8396ec92ee2acd))))
(br 99
(br 100
(br 102 (k 7 17 0x9ea465a819424a9c44553d4cd0b2ece214a7124844e2a892870b2ef12284412a495ba894a7aa742cbbb0840e870b2eeae24e3190e96a24912a4a12564a29cbb88a8c99a5685a3e9087b84a2b0711f0f30310e2baa722cf6af15ea4a06a325d123e844974a350952fd22a4891747c7d25d12b7) (br 74 (k 6 10 0x1450a722606c111153903858b73063eb8c84359568591607f9dc8cb641cd23063e14ec181c541a4a140d4e2dca140cff09) (br 82 (k 7 19 0x2120e26b4685d458614488922c9b0d73d3cbf47e92299a2a29d1584c1c4bd768a94e448612a482184753ca641acb9a472f7e8fd8384595613cbc794ce0c7e9328715214e92a24574f6b90fa5c8821755c548ac2a8d4548fc5c92495a468594dfa9893348e0e246bb454a7225332108a8fc6b7ea2238c4c4c8e292a0f0509122c898a881c8c6f8583d9125b25eabc0c37c4576a3) (br 130 (k 0 0 0x0) (br 70 (k 8 19 0x186168fbf4c10fe539123f5766520e0c32188844aeaa3125fa2168f892fd1845dc24e244d7511f7ea12411e5854c9d45094e44843aec95c2dfa9091f4f521888552250b5198345060e845198365908484a3578ee50c2c4b6b289a431f7e8bb84a5325096aed0348d0b27a26309125388cceca122cba438711775713430a254622444a8e9a174894c5094848728e4a2164dabc89a168b2273f7e84965e89a42891fd821432f4f5334860f15) (k 5 8 0x11f42c286ca652129ea1654932449d450d41286165da5325))))))
(br 93
(br 130 (k 7 13 0x3d9334fd454b48b2852797a649099b252fe53a4a88a26a304bcf63794643a644ca9e069d9734ecb9c8e4e274cd1e4b98df2b48c5346642cb0209e532a48a22f28ca66423e921525191256220c7f24c9b5499ad5) (br 140 (k 6 14 0xa342d2b103a0aba8b8cdb08cd55eea9792145509a6b2c0ca794c8e23e962528991c47d224a52c61236a5a0da99294b18a99ad520711) (br 145 (k 8 19 0x132929ec7e9ab2d0b12d94546a9a4243d6a87ea314f96d5c4cd3da7cbc4bd2596d241eca7469aaa687eab8d555d4697c0c4bd322c4f626e4a6ac7c235fa235aa1fa4c0be97cad1f4194e1791f116839eb2c7e85f47c8d658873d91f53ca7978cd2a84729c7e11acb55c3f4bf3e989947e8d50fca7cbe5a1eca34be061ed260bc2394e8d659bc20cf69794614d4be5632a7a8fa0d96929e4ab87e9790b2c48d14ea56582ec55132c422d3197962fd424794c8a2a4a8aa128d08946a74cd51a840fdfa264a7978668fd6b6a9132854697) (k 8 15 0x115334a2a7e84b2c9905114a7d2a49395a2a8b8a989bf4a28f29fc944691124c990b156481c4f0e8d2392f3559b0d54bee73b47ccb09eb0787469272b17f4be761989649c4cb632ca3226519629909997a226a8e21fb3b40d0b4acf61f495a846b104715181fe2a81a56a93f46d65a34de355571aaa327a89a7695b2c2949d659134c946a10fe97b0e50cfcc3cc4f23f49326410f6b66c7b9791135415a8e668f9965cd3132e76242589eccb11284a8e5628e268d41cb43145b494b92847d274cd19b112269dbf42d8b181a168fb565a97))))
(br 58
(br 130 (k 6 12 0xa90d544525958add45319995591c9c41d73b5947274b5cccb128b1f958a925d3624eb64ad479d9074ae47212ea26d320b94e89554a64712ab7565ac25b858c84a9335aa4ccc52569d8f665a9e2303) (br 145 (k 8 16 0x13b41ccb20ea7a275d67c97a76c58379dd0765dcc51a5c518b14a8954493220e7eac53a1969d495722a83cac49d154b9468529549d13a3f5089d2548d212d513a49b352f550aa4e8448fa50b5495274cd4b8b9cec9d92c554aa7b2c6cb2c79f22c276ab5d27645a5d078d09d25c79589726294a3f5437109b4b90756c7b32c8b5551a914c45458767d69848fdaea62a2a5a41d2f908d53f52f818a9303094fd2d25f2128a6a9fa97c0d1a212732a50310396cc5432b) (k 8 18 0xa3891aac549d1454fe56b8a2aaabf44c9557ec2407f958668d2b29099a51196be24432eaab987b50ccb95a348e1963d937034ec1aa88a9ccb2e67aa3a3e6299b2b257132d8fd2744c8492a546554fd65ac68d13a28c81d0ccb46cacde5849b104892e45b9aa4ea8493952a399b3f11b313c8d527428c71358f645903658cba389d4246ac85ad1355544cfd95a35072d1fa13a469096a99b5521626d0ba1a761e52981d1c9dd8e5a97)))
(br 72
(br 130 (k 5 9 0x49d1f162233218fa7b2b2772d0f24c952509692a4a193ccd130b14c8c1538fb03) (k 8 18 0x2dca3095a348e20623a34f32d0a529292a3453942929e65b5f12b62952254b750a0c1466b132468faaa99b0b26e5a97109485965b8cb2864a295324858266949224c1284a909d5b932a519692a52a4952cd96aac2a8afd0cd6252abbdabab9a8e5153f4252151eb64eec626c4c94ecb242c124e9dadd118194d4455b4bc97ac441b152995883c85454fc94ae3154b61719156275813350650832d1ab128495294cdaa8a1304c511a5d53a4c983552a4aa12a5499aab1428d1f8529623e99a4aaac62a0c8d2a6ba26cab1f4cd2352e20ca114a66d545298a468fc4191a54d744d8fa5599a46a5f5225c234a1b987eae92f451064bde4a9cd8256e6ab181b9aaa66a0ca11423f1075d18a3e99a97c695b41d4f44c20cf65595b1fc9365dccaea7a56d8a8fe7c8395697b18aec2465a9a97c0c60a0e97c865723))
(br 163
(k 7 13 0x1bd6f90a8a9fa66594d593c15092224fe5f1910e889aa92cb414d824b59688a5eab256a2a66848a32073b22c81b2c234b133487b58f32b96845cb52e25acb445564bd25354959169da26a315581b2e0a2ae8ab552f141aaa528bb2e3283)
(br 149
(br 30 (k 7 13 0x3f44e8c55152546cb48fa6647e5a4b58aab08d335095392d8f98a47d57232669f9114965aa28b92a4d529cb12629995d1ce82c59099b051118f92d85c64234cd49912284a9195053354e6a84991acb444a32653a4b505246c98d682c7d6225e7ec7ca729a97a76b623f2d24289c8c66c15196284ea8a66c14a122292cb66683) (br 23 (k 7 14 0x13313a668818fc81b2c54a8d1b2d0c284a5a3994224e0666c8c4c98a81a66aa8cb2de5aab2669ea0618b7393c14889554fe5e94c6484a6632ca32de5a266aaa64b755951574b798ac0d147328acd12f6592657c8428ce666cb465a0e4c9aa51d8c5196e53c0e465152d484cd8285ba2297c7d5b4a63283) (br 16 (k 7 12 0x9347d3f40d091525898aab49c81a7e99a1293a84589264e98a3152555cb44fe5ea6c64669629e90349ccd6294f051095093319ac547e5a1cccd5744e99a97c0c2e73594a3f091aa62c849298a8fcb6462a454c852d3360a4852d4a63283) (br 9 (k 7 14 0xd549545554399529399aa12668f94e6285332cb796aac4e97942462a5ba95551a32d074bd5723127a6a2258d3f97a53190b129d273366640d334b5273358a2767b051094cc6acb54229c9340d1f4cd2d558b129d2947c94a3f092126299b4516f4bd969dc849e98a8fcb49498a53a3f870fd534f647d965b94697c0e462a49d3360a47d5b4a63283) (k 8 17 0x1529513acd31481a8a9fa6633612a119a4e8b11a5572d14e4e8b11a5074bd572322297a1625e5c9e58a94c642671132d0756d2f4e96248d33539034cd2d49ccd6284ed753f5152d9ec14928c549646509259692d13b2182a322c53347d2942c464c227a069329eaa8d1fa89aaa47d034cc5b9fb2d555560aaa292b091ab2d5087ea4284a06b110358d6c41d62558e25b9fc9ea069328a58a1296a06a72d689b149a98ac6aaa90a072928a51529848cd96c7e4613b2113b2d5146d242a93360a1aaa6a2297c7c97d6d298ca0c54a424be06334a9559454fd094cd429389d22292a3434aae5a163031526a963273360a4be324cc46cb49991f96a8484a8a96a425352f818553173eae9033152998c8c968da5499b0525e58ab694c650605)))))
(br 184 (k 6 11 0x6698b2325ca127a9994e8fcb4ad99689a0705206e1c645c919114a126a8ca2ab14ea0a32cca4a83294282ac4892549d66919415ab55) (br 191 (k 5 8 0x55ccc90b2cb18f655a768191f40d972d083ccec640d1765a2705) (br 198 (k 6 15 0x2e6d7b16a794e62a528fc8c7ed6d43132889fa94c0cad916b5a0a55a8296ccd1312a828ca242849fab12853a274a14650566923414a14b5ab55) (br 205 (k 6 14 0x13323f0344c8392f32d072390729c8b53d5bd9c8c90a2647e07054646588ad5d454252121290d8d3340e4622b3b1ec8b32e5a2c44eb35564ed454b52114f038ca0b55) (k 8 19 0x196c5a76ae93b62d5b2529ea0e8fb2c8b10c8c9726609d3ba3ecb91aac3d95648c49d0d1f65a772d19a90a8a48e5a41d6b99a2625e991f54f47e070524632e0694c640cb849737ec7e462464dada8653d5b29c65c7e068996b284ab57d2d506663d2a2819fa8999649cfd20699c544a51560c7f24d96267279ddcc8fa2a9e9179f13a669ab5d12a4e89d66956462dc4a93b3b1ac5ba2d2e2744e8f2b113acd55865a229d162fd16ecd23ed59684b527a1ac6cb084d0d965b9ab5b25b3b1ab038c8b14cd213360b5511591a66274d52468fa06a1d8e762aa9941dab1ecb75582dd172320e3da225baad05b593b129b9b5ed1b168fd8c47ec7432c68fc0d97a9)))))))))))
(br 129 (br 132 (k 7 14 0x1272bd612b52b1dc57946872dc9ba4613acd28cbb418cd2ecc1238a3304bb2892b28cbb304b62c2bb246cd304ca20cdf190a7669164893a519524dca75da844bca928d4a4a95a62b2427cad6699248952ab) (br 83 (k 7 15 0x13e3d96c16e2b9e4b71928e9593e1e6326f30e535438ccdc05e8caed2b2c51a234b748c8c7e83285f2350537465761bc87a38995ae56488914fa84669524b521334c12a5764fc1451865146774652b70cde18b2b4670e2b70b4551f918609463ba326f10d1f9bb24274916698295992ab) (k 8 18 0x8728c77183192dc4e95260c14c92ac3064e1387eab9562eca34f8a9378ee047a3a46ab9fc7b0fe3bc9d16352a8aec7328c1bd76608b151a2d0e13a8b5bdac2de469b95a3b9568299213e790dac11cc911769d28c77192af21cb74c85b48c7d4143eb24a65dd8d11a8cac4c22ecc132455c875d9823051557a64de2ec4ac645d983053246496f15275175d0be55906358e62991620c11719aba3cae27c5d9054795cde1bc9f2ac91a16c5a268fabea395cfe09d2386f4314358c8e8fcbd5e0bb274573fd1cafbb9571ec37119414ae2ec6e8f4fc3a93e9f9bca8ac621a7e4e9fc47e5ea6a86af9b84ea7c4f8ae919567f08d3aa523f93aaf07f58a6b370fe57ddcee1e4a38ae6356185a8c7f2442c5468b1613f4ea3fabc58b04468af4191f4fd4765e5a2c3474de0a64aed0e156cd26464aa56f41))) (br 126 (k 8 18 0x95ac68f95aa9122792e52923e4acbb2b5522bd062a48316c8b4fcde5189ba2ebb49ca3848bb5c89107f51a0c5799a9fcacf32314384a4a8b93122f29163092e64613d3fc245f1f46f27cb745ee61764fa9d17426d245ca7af89ec24b9526aa424a321c4eac5139684eabc8b2eca32c513a0a846082867a8d518a314eaf8583f9bd8d2f62a242af305138f8454752967a5d13c9e9ac9e94aa3256871579ea57135db24282a4a12cd2129d2a4feab) (br 132 (k 8 13 0x9f244a322e5395b47e462651f95aec3f92b35645c8c7f579521153f95f231ad275180de46871fc1ba5f7712f91a572712d5152143aee8bdbd768309f3f8e629c9d57856b35462dd5227e7f12b3fc9c9f1235293a5199aa745d76a114e3fa3e5295a2652524e3ca42a704f4545190f2748b1421d8aad5791560853ced2313d43a4251a949da465e92152a4ac55db2415a15a3dcac2b6ac5b4fb344ac5f60a74913f952ab) (k 8 16 0x27e470a1aba7e6f142832e73b0a34f5433726e53899504a79dc6427a8ca356356ca52f4de464bdc6aa645e3ec9162949426492521d27b992745d3f1623c994a1b09370af4c9172714264a9d174fe7a24e43a648b29e332327a6494214f2d48ec3131158c992828c949495ade43a470529c29e3264c55761768d25429e0a918ad29d93215785db24ab1472ee325589564c567e24a8d2acc924705089aed1a919225599315968ab32411653c14ab58a3f2193b045088357a0a252a141549465762d279564a90a72bc919625da2cf31909f53a2e2a54992a84459424154992a0e4e2ed2345c8b50427d4e92a2ea0a846f9f92713d41eb294952a111627c7553c662a2ec8b1f52515e518de5da47059080f254c9e4aa08de49d2d0f52b539fd56cd))))))))))
  · exact (br 109
(br 135
(br 103 (br 88 (k 6 13 0xad2548d13656956429164a8ab46b64a0a125583e907414249f0bc1f4eeb70fe9b3c91a9d00ecc28d1bd292c8d226cf284a8c4a936af) (br 96 (k 7 16 0x48c9344c94a473328c4a4835291a4ae044252328f1320c9328d2f9312e2b041926519f481568f23692a468f425d5a4a551529134e93c25c9327f1a51a6628cde26ca38b84b92640906a584dbc99a1292c9c46a52649b3152464ce8303) (br 95 (k 1 1 0xad) (k 7 19 0x9d37c1e5099a9f4a316510337eb2c6a52a4a1264d053a37c574b91a518772042362e849c55ea515ea4a541be99aad3a4cd0a3e92ad90d22c88d6c9511b32d1551b4b899cd46924f3b48c4d5934112e41937174e93312799b063192791c5d5e25264d05991938351ab403b92e4d9e4753ea754a275b2b7)))) (br 108 (k 7 16 0x24b314dd2d4cc4953342696b0cd4b2a4a25b775a5319ad24259351aa5a4d52d3bad3515544c6964d66e8dd642c52a8a86f986952166b4d1be928c32c6662c6b630d2522cdf9ad1c8d1479492598a5a4c55b4b666aa92718699d55579a9334d52b1629acc69a15b69236a3232122dc9761a6625ab1324c130cad30899dfd5d2592330d339393346cec15f5b4b92d496462b4af60a2b17) (br 88 (k 7 15 0x141085a09846f22c99aa3172b698aa2429f47113a248bf4ccab496fa246c73349d2bc5b24a57aacbfa09236553b20f2707d1659a4e95f5724a8be2cf213a579864b49ca3508a53065b2929a14a62b0a0e5f88f27d072fe2a3888f28e8ab1c910de5fabccd2c89d24aada2e797357d4b65359155536665354b4ceb62bc52a8ea309) (br 138 (k 6 11 0xa32ac9309d104f22484aa747f34879388b2bd07d3c9260ea794a8af1d449389222bcb2a517a3e91ac494a4eb0446860a4d4a13f2913683d053ac9) (k 8 19 0x972fcbcab6a6a62df12d49d415dd2e52a62a698214a6189b5ea5cb72bca184857c249f3c852986569429712e52a7caf64a7427692a3a765250924eb691a62750971ed5b48d313053a7f1828192a5287b1a54121495ad93e30ca527d41a38326c24d95a9712e7737caf27e6630425e4a52d04b48ee939ec4a9826397e9f20e95b0d261a47b27cc318230e6a30caf27d2a2b4a14287d1c451d049f52a748626a5049f4a90a9d26899986df23cbf25c52b1c52b344ab046086927c99d966a40c734a8712849f10234ab50a30481266636824f9c54a9d2b88505917ead66d892b8f64fa94950a51dc9f23cca27cabba87131cad2950a4aa74c258c5f49cc34ec3066a4a90a45d4152a74d62955b12341d3161b124f8c36249fca94a1e52d28569b2a74ea1a47b30c9f2caa09864f95e60a74ff29)))))
(br 131 (k 8 14 0x9f51cb193e1672945dbe29d0b18eb112256a7682a114e85962638b70a15199aa714241b1c6ca5285a5cde31c48a848325c84a839f28284dbcfe14a53ca53d2b2948f30b1665388d5698ed96f8a3ac4b7106c104f4a5466093aad67c8c58a2a6784ae8ea733d15b48b1454cfaca9251d3b49ca3c8d2b9492933e12ab051aae81a9cde2745093a6ca9c5ea123e9226c9836f3f915274a722ad94f88db04d91fc53a122ac812b49d8da4ea314f036789d1419489d8aa16bd0aa284754e92ead30dbec91b20e645a46cf42c7f2c49596e5693ed98d8c122e4e296d94b8498935692e4d94b0b4549588b569924db6445956254d92b4a5318569172321866324a649a9dbe0ab919272b1264b9368327d8ebf) (br 139 (br 100 (k 7 15 0x146598529d44d579830b216a0ca45dc4bc2d5a28cc125d1ad912725d5e52c85a8227a5d5a5e94a60a7403356a5d5e2bd7e478af2f9662bd4aa714142c8d4b8978da4e24ca52348112640a74831be9b5694626a9d5389d1559e9b24ea344ea0446a2d5e08d60a5c9b29c8b5f966cf04dc8d4b4681e51a368d6af14e49a8c1959ec114e91a097a5e5591053a274bdb494130e5315) (k 8 14 0x7919ea4964d908f5899e6ed4e2493ab48d2122b130457ab57f1be88cadb223c6cb7cb733d0723061c8e8e27b47bf9694444ed6529292b497151db294cb55a56549424cdaa8919bcdf23d5551e96252ad51c564594a68e5692323a09334a4a1a6689d1c56a7b559ba5c579166fa6e4dd410d956ddd2e2bcdf4dd41598df5289595b290af37e56bfa8e94b6495c2646a114a8a99e142af2468ab64c148863ac4b7418a1306aa2949137cd948c57b06563048529294849b05b29711b6ca2c49db285abc48db294a1652b7d5abf)) (br 111 (k 8 17 0x242afaaaab14394a2290b2451d3199a7a948ad67cb461b0ebb98e584ad4f467dce8e5ceaf232669e8a129c4d15c611ac75948bd8a8c92b5b3371924cd155f89bb6459b3d1549e46aba9a1933345456b3e822fcbd88c4c0f294a953115a4eb3c32651b6529a1a664f68e9796959142638a14c55ad94a46f12924542639e4ac9b24895a94947252adaba5c93aae479868391867d5cafa9c6c8d74711b270ca50a744e9461468d2847d20e465293348d4151d2ead0f68a8ad4baf44ba2ac36482bf26d5a66b1e5c579314557b4871658d33a1a57475fca6e1c52b1c50e468aa4a32511526662b66377147509234c55a52dbc5095a52d9c5095e24d4a48d3156c9d7f0b) (k 8 17 0x25d232bd2b46c4c682193419493396864d05694b6369d858e2d4315e4394129ec7039184ba06c948e262bca32eeaaccd7f0d9558f251d334952e0fb414cd2564c6c2aaa3ccd2f139bb3c6092e3652389899abc2c4e66c92e57c6c99ac68dc4e6ebf1628a9b284849ac6298c6bf8586cd1c95969564d9a3c2e462574112b5f95d5e6df2309753a833789841aab411bc3a93ea781b1c192d931d7e9ba5a1933d454cf919552ba4598723a38d930c8b4ce220799194294a929b8972cca3275922bd7ea71929488ab2549aa967919554ae6f330d92bd925086cd265a9bc945fd974ad5e4f97ec385a963242ce50c8c9757d2d5797ec325aa5a6f25247098d85391699b3d5f0b3abccf61d4e458af33d6765d3d998af2dd8723085a7b87539872d14e99cde0727)))))
(br 129
(br 160
(br 131 (k 7 14 0xa9565492b2959455953fa5a6a9e93d5166251e42a71529094b48592a4ccc5b93a28f3d1fc9e9d72a428a34f6ca6aca42b2c92a4c1a38f61929d29d563249d29d6e4f52161c5487869957951d485151a3c556508b5798ed59490f234ab5492334d0facac455545a3ae23554558d71555065684fd1d5520cad5595932aaaa2b2164898aae91d9c94ac4556469ad661ecf) (br 135 (k 8 18 0x30cdf106cf2ac579be4799c679bf772475715e5da5cc719e4c62647adc4b6b266a96354c913a519825d992cf30ece4cd314b62653226588a7518b167929324c1b487499ab6969314b626a18bc51ca755813f1399ab296a5347cb8f644d574dd475b8b3ac4988c999860ccd3165e8f1326b5967864ccc89cd529af8aca54cbac4a3919dc94a6e1dd9a0adaa4c9b0c8ccd4deb24ce96060b3d8923549326c3334de2644e5a65064ccd3ab2aa291899a925daa31396962274a526f6594ab499a962c4a7325294b5561dd6912d6e267132c5154a58b618ddc555514d55cb7ddac35b2cfa365ca5946669638b91a6c3547f9483bade664cd4e44d772b) (k 8 18 0x1233242149b4e9625d9f45d9626f29c2974799a4632656899474acac99b3f5353328b314844868f2355e162965228e9bda5594a4329363bb262a1533315d49216af53b7c999594f413146d9d5b2ecad5793d2b45655f7341a67232e69e93e56aac91946aca42c926656855ccd6346d2164c4e8e51d1b48eae22656aac9f0ad919576324755051ec33346d2d89ab251b267ecf0b996f47418a4d1d3e256aab172327d0b0839194253a9347b782aca1a393eb142ca3a9d5e18347af895a470b4a4a7455bec7)))
(br 133
(k 8 19 0x33d272b24fd4351c8554e1c5e9724855a95b7c484b154a525cb0c6fa8f3313d5c4ea4895a5d8c727a90946df15e2ba9d334684bb7cc728861b7d27176cf31cb62bcc737c4ba526ccccca12e52aaedf33cc7379472452b3cc8c51c77143a3a3e9759d576fa664ce4e8313d28cabc8dbe25aaf938a763a842b5be53a6627a48b7d2731c53caccf2526c94ead2666fa0e46ab16594a2aa1a8a28edf33d4650d3351d2745642c9064c8d2d4c67e958a72bc9f61e3e63b4c2b4852c53d4ad4e28e95aab5d61d8e26d3d4a4ad525958fa6737)
(br 136
(k 7 12 0x14e618c391a5cafaac51a2690b24bbace24733a3923948bbc8cc96c8ab1563dc8d4e1931348d9edf14eb722690ae6af82ba9caf33e4648d5f5554229d35558c396c9c6fb1c0fe53977335b8b729d5e638ab51d2329dbf37)
(br 145 (br 111 (k 7 17 0x5bd852a4c916328a3cd85819e857aeb6151a969483acf487eb6b29098b2bca5d8f7e8d2424dd2d21ca32554b4851b9b31214f894388729f362f8a7579ec51c55c1d5b439874df1610e67aac8fb188f90a9d35ecf57d4c8aa6254c571bcab21eb20d46154d9aa5ddc4549e92a9d3668e21eee14761195214f52e3b8cd4860e1d50f2b59ec3) (br 97 (k 7 13 0x15915cab11a55a9cc914e64a5ca385895b47578c14cd8b30a572bc57cad4e11b6113a9b28d2f0f19a5890f5089143d2e64adc6492e6c864aceaf4fc8f5394759e1f270c924eac92e64a9d5e565673361eaf8949733d3363e25cc943db215e8d28563070a93a8a728f15469562a4b92aca741ca32c61e14e5ca355acf) (k 8 15 0x21cb190e4ba4ecf10e4f64eb70be93a7e51e1e8399e43c9ea4ecf41d162bcc74dd0733c6e43ccf41c2fa4e9f93187a0e4f531679f48a21e63b64b111aa98a36a95a58b3ca621ec741ccf308a59635b55968e8ea2c3c9eb1c63cdc6cc1cdf5d2de27a58c9cd91bebe9f9552ecc98f94b28c9399ab78791f2c43da5a8b21cab12154a526f57851aa56f0caaba2a8d2429ed4c5790e93ac451a4e90a7ad567ccc9390e9f8cd578cf21cab3243255e43e667b21e648c943cf657c48951a4d91b2ad107dda94c92eac584aa42a93255e83e1c93a0fad14b83dac64a5290a624f64f33469552a36711a574af5933483d2eee34cab2a42948f26e1e959223a9e4455b22ea57d753347e522452b54a352d28562a7))) (br 163 (k 8 19 0xbb9458fa4e23e98a2a67b0ca70cabe9425de92a8cce2626653c4d313c913172a2c5546285622c3135259a584b0c546194e83cc70622b3141d55a5c3c5092eca9bf374b44cc4cd1f4e97653d84cf89a96c923e2da98ac30716383b3466e0cbca3eb1306afa8c58d5dbeaf6af983dcad35952c559aa146532158535587670cf0af3562a48a346513eb596ea12ceaca9697618bd5dd6d49e677319e6fd6e1e2dc60b0ca70a7528eabaa6adf2db3396897175b6ac6acd748aa0e8796754e63332daacaee318dedf9b88d2f44396e7513ebbaa667956a54d59329) (br 166 (k 7 14 0x58d4944d4e6fc3c94b24d3554ae929998a590f2944cd96fd7c4a4d96fd4c648649b2ba913a4c3d4b16255a4264a9729998bb326ba2acc943d4eb71695654936429d2a5180f97b7d234a158ca61e093a2b1328d4b4ecd592c326a2d3135d559524d92c45253a52946c923e584775ce7e99ca61e23e64d6513aaa7acf) (br 169 (k 5 10 0xcf41cd30c98fa6289a5a67b7c58992a5b0d3310733d161fc9ba7e9f33dbe3254b6193752e6729) (br 172 (k 6 11 0x83a9cdf2ba5585289fbaca5bf5f19209d8799269dad165ad4eb71438794eaa9569693f5552d6fabacf25a15f83ac24dcfc5552d9fac7352628fd2d278793f5244fc9741d154ecd592c3) (k 8 16 0x64de487992a5ccc12e559f48b326ba324bfaceabd2e672911f99894c3d0749d4e21ea76394b1bd770cdbbcd5be5dc456669598f1349c2c54933527879a6a5993295b8d323e1a48d6faad0e4fd5741d274a483a9d5d20edf0a4c4e1e509a648592b74fdac1475155549879136490fa58a584ed2d6e9a846a74df58ea228e930f24e87cb451a42c994b0c0ad589473f55c256eb492865894617da8ccd434fd8f89b073587893c4d3daa849e9313544b116343d27b598699ca65acf19e292a2aa295a7f0f3254b619be16e44ca34ba4f0f52cc99985261e64a96c321e5895661d7487a4f3326a4f54a3a8fe61b7c4d5575261e64b3e535f)))))))))
(br 111
(br 135
(k 8 17 0x115b293ea096761d2741d876b266282a6ccd4b61ddc24cc3a0931535b35f165505159a88acd5314b686afa9a8faae93ab60c989d2543515511e4a322696d0451a834d99b3ca588ad0d2da0ab6455275066747053aad4a4b840aac4f1de663d94b28d3e52ebe3354b6199ead9a630e5729296619a613aa59985fa95766c9431b24eccd2e3653549d374cd5b4ae2a49ca31522a547331e59f1724e8993328aac92c958dcac97cb0a532728696c4d1a147b1b16939634cc5f49cf6bf11ab1a4ea333513c48a2a66a3afc63a2f5952c31a2e63b3513bb8c78ee63a57630dc2ff3ea5ab26697c8a9777744e8214689a968b22a6c99f174ad8723)
(br 133
(br 150 (k 8 17 0x5093a5697b23242a4ab73f15acf0d093aa9164d9468615e8a0b0f3f56c4eb3eca24220ac2a9164a3b6529c28a92b4bd2c65d95a5ed96ea6517a4e8ca450989f459549594c55a4c57a2b6972ee58eb73f33eca2b4bd12e9f99f65ca9655c49ec44b089a388f2a39932755356c539fd6551aa9d45c859284a92e54605922a8d5a2e50e324c72841ec150d51a4ba62a92e57e152bf0ea22a8d7b451523c8751e592262d9664c95254212b2eb2ab29f5720eac92a4a1525512e51a685655ec9490b42ac95225ccfb28b91e5592a64a28e9fae4236a2592a529c2949564a9a2a14284c925e26324c6325462a33d4c4acd1c8bd045667a4868ea0a7f872993d4a49ea5395614d0c973a27a90b249ea432b146adad8274f32b2e450b24ad559490b2a3256bf21e8aa5) (br 105 (k 6 12 0x52a628acac94a6299a56abc8c90a4a948ad554c9918b4993414f48acc54595c1c25c8755e468a89390a529889d29e573f28aa091599ab267469948abd054992c5c4854d9fa4a94a925567b1f) (br 145 (br 99 (k 6 11 0x21cb9d8c5b08d5499a5090e5e846aa49d21ca52f4a1a39d429ca3b195643a272b17a528de28d42bb) (br 159 (k 6 13 0x48541514a2850d85795b53d2b5576314148552b4ab2142bf6c972364a156957552b2569792e4aad65699ea4347156286bf284b0a8e8ac928f2b) (k 8 19 0x98b2e99d7d8750d7747c89d5d272eab193d4c6ee58f0e4cd21545412b299a8b155b4bd2a24e8ed63a39435ccb1aef07b797761d07af857b352144eae2ab4544d31938326b3455a5614454d4a53d8fd4cc3b3e939514a531bb9294c54db7825a4e43afc2f31643b8e5f23ca72a77f31eb1b3f07a38a9d154d4a63e2dac7b16bb90f4729e8650d4d516ae043c98b65dd1d1f5bd6b0ad5853da394f43d198c325554b8855854e4c533bb8831e4973260e28359484a0c4eae2eec7ab73d4c55753466f2745939dc4f466a7b454860e53a3eab9114c53d4868f2b))) (br 100 (k 8 17 0x1213aea28fe9717aab0bd838ee5167e8aafc124ca508a15289fca559554ea50d499285fc9d25a2d7ca48699f93347d2ba2ebc88a9290a524f55fa2a4a2854a8ae94a1a4e94a929fa8b9b27aa4aea4fd593aa4aa28a2a7acf25ca4c1d1525699a4255cfeab910aca8a52cf64e516568aa4a8889ed5643872920d45d19490a4abd1d4234911964315aadf493a2289a8a8a91392a5690dcc47e7a8a91195a4250d534fe536927a8989ec1d694fd45958bf1953d456529291315a9b6364341) (k 8 19 0x4c5254acad13f292568aa2e4ad134c55292a9231ca928d3d94a844f95a4954294a5c41c7b534972951a4fcaf24a79d2852cac93a7b472b54215290a92acc1c99ac74d292a8a2289a2e99a56909573f2b315aa9635fd7114a92cac52526b58ad50d25aca23552ef22256a3ac6a92e492b6559125aca8e25ed625e2355c3893d1d7f2a3635c52b26695a862b5214cd2b2ae7f55be8c344caf12b83aee4ba9b55b98cab0a52cac9e96b4465690973552eed2262908b25097a99c548aaa2909694a4a795894d8caf5466707252b4c5c8aa2e98889da65694cfe82bf)))))
(br 131
(k 8 16 0x26a9fa8ec95cd552a6a3cdc4ec5c58d474c67a53d0433c4f4bf64c553113b2b2ce5fca4a8c86821bd7725290d1ccf316a2aef179bccc47c1fec729a98ab43a564a52baf8a49925cccd2947d154ae2ed30a8ccd2b49449c7c95a6ed98b947266a3c5d2549ca79ad2c559414859227b6366552267892c75310e55967772b29e95199a6a938f93d13dc6b36bf951a38a92b4691546561485296c69394849cad5497264cf4c4879bcaa25c993330a3196ea9eca53a3241dc8b569226488b7766c6393d4855114b29318774ad0e55a34a3a522ccab99d04999927b538a2a972b28b3749ca88bf3354ba2ccc9ba56428a122e8b4d2ead2b2a51d3392ca4285552a8ca4ac912b5594acf456a57316c843946ad12a52a0c4195ab90a5555065c9e4ab14649e7a90b259f23)
(br 137 (k 8 14 0x2a4c91a664a7459a9c64a2a26b1f2ec60e6ad94552613f15a0d4c5351548a565693f535156489fcd65aa0b0c27d53569862be99aa64f94d710f59225c792669f976c9a085497252b2622cf286c39874b94352d4e638a8d4c34d762b6aab331c3d8df2b9b8c95fd154ac25d3729d5a2b491aaa569514e6995954d92bf92295e1e7e12253cf4cf2b290c564e364baa6ea6c7d151b541ab95330c9aa2296a629eb06d903491aad4adb35110e3daeea711a3c992cfafc8c48d3f294a63492a1372fd26ad24452b263e15a25d7564ddd3f998498d25091aad1869991a5fcac92b25b2285935c55147d3317284993850ad274a51ed41b88a91ec8c0dea1c38d9426e227da6b35d84f9772d177231e4aa9419aa4a5194a4cd765cb259f17) (br 152 (k 0 0 0x0) (br 145 (br 144 (k 0 0 0x0) (br 143 (br 97 (k 6 14 0x12b0bf3353d0dc57a99595b43bd1b1e2acaf9fa57470ad3250f772962b5779eab2668912b52b4693d52d9224d7f172b25fa7a22d872cd064899297) (k 8 17 0x12664afccd4f426f6362caf5fab2a5a7a7b27a4a72ac58c5a22bfa293d545756cd9567c9595b8128f8b172874a98b58e962d6bf10ead2a33d1764a53d56eb6b217e4aa969ed8caf0f25fdf8b7ad6c5ac6bf10e4fd7e4fcb356d6429d0f4bcda349e899e7c4cf3f1769cbaa6757159cfd1d0e9b93327a66e4d5b10e4bdbd5e634cbdc57f33ed58b65656da5b27474df162fd59266cd6fccf2da4a515546c29ed1c2ba8e67cdec75313fa9a2254c9fa355a284b32e49aaa4a52b4331923a97656904529564f1923a922790bb2bd8b4588b544c6879e9471649113d469a655ab52a2a6570a745a665da1c32443ab5b23594e5dabc649225d8dd7e4f4a395ead58c915559b77)) (k 7 13 0x17ac925a4f682a92f3115442ccaf296b25e4d22f5925cc5451c6956d2695ca4ac8a91461955e5655a45542c90f695aa256ae67a0869acf54b998774f4272449aab52b256569a6529d1425dd5310a4aa355a28d1527446ab47d6496154d512a661d649ec9e8e15e8d54c7b30d0995b6456c35abc4b49c879ea9613757a4f4515f715f92751aeca08799e92730d4649d2acf))) (br 147 (k 5 8 0x1332565fd2d374b454cc351e97290bb52a2a679155f8bb3653f2cd2b33e5b17) (k 8 19 0xbf51d3d4849acb55529a58e7ea295330cbb2a661ac74794d2c9aa52abaced311f96a4a9489fcb56727e59c7c14d92cd8d2a3ca49f8f659b64bb966bba58bb282cd92e52976c9ad8679598a8cf4fd159eb248a976bf26ad308aaab3d64856aaa93274bb69925a5c7c3494b51eb729a1c5cbb8ae37a8e6797f69833d5a64aaa2fd764568f4328f5b8b95351ccdaaaa3c5e973725a4de222fc294a9255264fdfd713245f992d910ebb1ec34d3e56b1a5daaab30bb63555968a564a6f5b13755547a2945326ee6ccfc1765e97ea2b26826ca53150c9518f24ab3e2f33157a9a8e51d2d6181e4a3649a628c5068a8756d76a50a35daccd9129699515166e64c562f2b))))))))
(br 131
(br 100
(br 144
(k 6 16 0xc35755352525149166ab33057996cacaaaa9288d1e4916046d2754b5646526ea59662b412aa8ad3446d4ba0a6e237414fd374cd4bb1d1c608d332b2ac2aea504c38aca4197222c93d2754b23)
(br 81 (k 7 14 0x1492ea8493b4fd47656520ff29ac92946cb4c5e92274cf4a682585092de9fabb41526aa7514e67a8e9496f1872752c9f4e8a751d7b35102348aa2824d282612c6acca51a2125077ad08a2ad3a8ba5c8498bb2942d7b2522e5349b4688dacae2b48114dea5ab24da349128682142a90aebd3a9413694b2e4a14ec542fcc294a7a186163a893a0c9b13e872359e19e4995b4ec83412e255d662a5c93aa5) (br 95 (k 6 12 0x8d0f24891a9f03ac6d27127929fe1611a93c95350f2755383fa34a58a839a463fa1e7d0fe8d27d9ea90565334fd29524fb254555236b64123538fea94694aaf) (br 67 (k 7 16 0x2669d3651533c2747d49c979a89d34cea57d23528d358e2b3d09d1f52725e6a52a4a5062bad26669a2e8da479f0ca468ea52a2a2829d3651533ecf910a51a767b78959b4b339aba2cf418ae0c4f6477509d45cd33663625d2791d64455234ea3e5387f27d1f99a4e2752e0ff33699b34b) (br 165 (k 7 11 0x21e4fccc9da2ea4c7c918f2a6b649a84b9a72556e83150a5b087f27d5fa0a933d23e8793b5dcde5b93e3306f4998247d3a6c86b25cfe411233589d34e6627c7b54d2345e3e27b418a9154f54d48db24f2468ba825d) (br 53 (k 6 10 0x1cc91c3c97244d916ed32bc48d653ab0a47d23aa88fccd3f9a96f4fccf4a51f48d5f5289aade67d062b3d) (br 60 (br 179 (k 5 9 0x295151d4a0857a748129482651c4b91b26793e2755759) (k 8 19 0x9d23699a1293a7735179328e3552342e6762fa9515102269d45b99e2355e505254d73a234752f49d3fae25a46c9025e93eb629d575908dac8ca368cf2bd4a3a97a332120ca8aadc75bc8e25c891de47d164712e43297a2c8e25c9fd7113aabaceeca6a8214a6c9f4712e67bad27ea6a8269a36918a0a6e91a94bc8e3551d5159ee7c8a8ea92832aa4c152832c24611a66c92e40a9cb94e97b9114a308e654875556ba8a8a95bd15576b3830e25c91a8a8bd276b375)) (k 4 8 0x24e39a34cf2742853a7519ea50af1fe8315))))))))
(br 160
(br 103 (k 7 14 0x564b1a8aacd1c59152ad04f2155e4e95d5bd4683090cce8e5193e5689f2b636ab045aa50937906454f21375198c548f29527f0613e3b9171b45523ac851ca45771ec0c8d5712351ab2a3a4b5bb3c3c8da463f84cd3ea9458b3ccd574dc45c6e1e858338ff3354cb3a664faa68babe9bc2d875bc549825650927aa956c6c60e669b88b91c3d46bf) (br 133 (br 172 (k 5 10 0x2ac46d524e962aba7f471475794663a7e919a76326e91d5434caf2c952ad) (br 148 (k 6 13 0x9fadac0cacad12b63097529142e6abad3635b52a7513b95ac632e94852569dac7652af250bf34ec715) (k 7 19 0x2346d1944fa949090eb1af442b4ab127e8da2a92846d3f3793f4952b52ad64853da3afc52a4b23b188aa4a6f24ca525e76a29a9c08ad51d45e498151547dc915322b3d145155527f1518f255fd8ef217f79455672745f956b1ccaa44c5218aaca2a567a2da45face9e92a9ba429893baaa4b49))) (br 138 (k 6 13 0x9f5550f58c5168e87aaaad93356c99d1ec658ea651d63a589bd556343e76a91635557e9d93b49535879a75928e4fa1f6910f58cb3aba90d1e6643d6359e7729) (br 88 (br 84 (k 6 12 0x5b8f631cde3cabc05e90b0e8e8b96e4f9352967a94afc4de3659e4648d1b99ab61ab234cd3b676530f1298792b43d254246f578fe6393eab) (k 8 19 0x10f24a9aacaa2d2ca5e94aaa7a46a8e5fa1f6f0ee4f91b1ad3151cfa27cc71a8e285061cacb6c6d21398a2e456d55455e2f67484aae0d0a2428da1473d292b43d51a59915c57d105532a6a11175cda64e95f33b79334ed2b46d21b290f2bcc7ad8731a65fdbcb2d2e7b0910ab791b64d815be1251459a8e64516de5bd3d84909d29953570389186a3a4243c929aab3a428513e61c9995594d549434a170215e6093a952f443e46afa2ec72cedf2921e27d0f2c8851469fd2e8e84a7b59)) (k 8 17 0x3c8e654a124592b4eebe7f212af27c4e94b5453d0a92b4a55793e87a76122a49d5473214aa2a771213ea910f54a74591a6f20e53d52c9d4c4b1a8f2143e9230254a746355e4fcf54b2fcea2469095395c25991aaa2e2454de490a6287d24ff3313e9290e0d2d325c8b9064fb1cc15f869b55955964234e7a27a3ae548527a9dd953b290af2ae5652e8e2132b698b49534b4855914b54ab33d91a7628ca530448e7a8ba42a914b8b93e45c976195687a7691a430913ea3a4298a1f49999252156516535666b5ac6698a8c95ad91afc5693ea3c845798e69aaf3d4ee52a7)))))
(br 135
(br 148 (br 149 (k 5 11 0x2bb510c328e9b33131a8cd55b55ccd1865babf3f4dc4d5615899a61abb3b) (br 145 (k 6 10 0x16f57461d34585595464a58eba12f6768d874729aad925356a3330c34ce9b3506ad7527ba96231d9a576b33b) (k 7 19 0x24c8b14951d51ba8d65899aacb0c0c34aae4d52b6ea5f6b266d74acaa2ae8a33357d696c28fc245bd866a88b27d8f116c793f47117514fc61b66c7eed7e4ef5a5dd3b5472227f474ed51c18aeadabed1c6793b49546ce62445acec333ca8a92c8ced46307612c298d353b5456258535574539434966cccbbb1e5199ab399e0d54add484aa2b1335599dd6c5bb4d69))) (k 8 16 0x13347d151494fd51999a6a5dac99a928aaa29fa36c31092e451d255199a6eabb3c52d576262a4dcd9a8ac254951237358497d4d42a6674b2a2a5a8c8f9b2cda4cec67a965455b9dd7ca5aaa2c6a760ca326a8facaa8b0c9ac244c62b5d9dd64526664ce56a588a8f2b123e93c25614c54924e95a2aa32a284a634b2c651ae62d71f544a361a12aed66774d13146d1f525599dd1c296aaa2c7759e66516562c2a5d3676a3ad223f3b51eb24ad45a895d25c2c612426eaa899aacd154b2a2b8ab3474ae4a276a8c7c6ab3ca6a8aa8967546c3339a94b3064955da58d518785496a29db64a8a76cf0cf929874717552d163b9515754bb3cce6323))
(br 105 (k 8 16 0x425a512a4293f32df49fa3e5f94494da4a11338b88fe2d7791a1657dfc42d42b491ba9246bb95e4de6c8bad252e6690a9a425512b5214f6464cd499289ead250c8e62162ad9a8a5ccd234d53d3a93d484a5ccd315353541dc44fd4b4f62e42e3e145a4ac284c5e6690a9a2b32552d21534624d584aa2a6a433315aaccf6464f55347c24e12a4cce6b551b32bd6e27a5ba7f295dd4d67ebe2537726cb4a52872acafa98bb95ed91539ba6aa6ca4ae9725be533d2131f919652e4bee056915ed91b3955b4a9a6a99ddca59539e8939ac2455e7b298b9214c498a668ba4b290cd539458bda44864ab90af5faced985cac1b21bd8e2ded94a53d5f86ca9d5e8fcac3fa3e22c6d2f57e57a4445896538ee4d95ead91894a3eacad291aaaa8a9aa2a62a4a9c48e8a95a63252aab9cce1763) (br 145 (br 149 (k 7 16 0x5bc5bca757eac57a425b053abedf9310929d7e8f9875e453d752557d8c23ea3afccd59d21c9b56b193b6ad63338b7570bf31d4e4ed8758d455464a16d63849fca38fe5395d3358e8b28a8b94e6187f20c4f26e9eafcc7abec60de8b956afc389d8be6f2fcaf63a8c51d7e8f8d9274b147d8e2fd474b) (br 86 (k 7 17 0x85545351314d6aec194e5e82a2f4b7691355161254a42ac9215657e1fccf2dd545f8ee5b8b68f99e510c357a363f9162bc8b5f99457a963f946458619722fa8caf5f9bc22db222d1b54854afc93a552157845a9cbd51a348fa5247c9dcd88d29c7bc484896ed924c9d2f6a64953329e169711f84ab249e525caac6c952545694f6523645fac612a1) (br 72 (k 7 14 0x94a3494a43a529a94a845e4d99ea4a52e9a3ca6a535b9495358493d51c7990aa24854bacd542343d19479578b35394d52d4551ca6ab264653532a64f27aa6a96a3d9c57e3d7e6a49da6ea6a7b2925351425436319a304bdbc8d216260d1551535596ca1371) (br 163 (k 8 18 0x1ab22ca327b1b1524299aae9436310a4c529485524bcccae94e8bd2c518cd578c63b92e33d165b583ae9454dd334f4abab3298b89746d868308b5f8a722d3328d4b5094b4b8a592e531847d22c94c5cc32db5d4184c3b94b458bf2dccf8d860eae8da6690aa59322e6194f6f57441b355e518842bd3322cd928d0aae91b4cd9a4cd1b4b917a58bc4cd5e4592e58d4648636a59531dc6319e8b2db5d30c94c5d063d356c9ac6518c3576361fccf9992c5497a608722a4cd58959308c4d85715755548559c68cda88bec94c198653cc5b210646942af22c9717aa3949649da8a51555ac8d95f559a8ad25f4796e4a15a4c39896352d1b60e7a5749755cbe91a50cce5275) (k 8 19 0x1a15e67abea76a94d54527b895457115192b646267a9aa6e6cda4baac6a5d644d543090c6c79165189d28d9e3b8a343853266bcaba599bc328f6b6b0c8b57858b1325354a2c255d6394d52d3b31284d1484cd5695448fa175910999c84c1cf6aa47c9dd9cb3332c0b124f65290e3c94a7a8fb1c30d89356124d57da8a4355e29354f5454ed5912163e66ada169ec9d4b1163b8fe22ca367a3e5153b30d5d22d3d5789347d8f63db899d34a8a3f3b18f3752d3d13390a4ab0aa2a5ab29da6a60d599ed575227b6326cc32dc42d8684a2eaf27a4989394a16bf2c71f146cfcd8a8ccc28d9f3b52d3d1095666a365835667b55c68a6ccd3b4dc84cd5694f52156422ca528c935fa3e28d9e1173309e32adac357d8d17bf9594854d49d3152c67ced3d2b2304cd84d56e283))))) (br 95 (k 8 17 0x61cfd3555d2751d1729aa4a5660e7e63c2c27ea331e16a3d8c45e17531256555d4c5474fe164ad358bc6c9989f42cc78baa69aa3654d454d4a9aef2926b09486562528a93e95857db62e90cccc9ab29aa431ba3ac73728eafaa6b189f4ad474de17690c0d2561424a999aa6ac8ac8966c9272727e99926971632b83e55a8ca3917acabc49ae6c785833e12a4a4f3354d599ad545894e8a8b5aa65b8c6452e6999279f26c99e2d772a6498c64cf3ec58c7bb8bdbb16ca3cdc54c3718d169fa363652e49860a7e319cf06878bac74b) (k 8 19 0xa74cd1514e92a92548a8d5571849733b27e578a329cb34cd3e24b2b424a754d333393315f2b418849532b48851df4655a55a545155250b25735aa8c1a433352e8e4ac9dafeaf51c9d58c92b64a9a765454d575574f53b4fe56b1a8f2916394da49da968da4f4914eb1a8f312968d9250b129ea2b48a394cd4a5a6b4595925162a9cd6aa54ec70950894c9495aab3329c29d4bae927b5a66929495a5298ba851a45d2929c2bea6a5a9b3322e99a2a90d544a5314854b9994ba9d1d2f37)))))))
(br 135
(br 103
(br 137 (br 145 (k 5 8 0xb1af9792ba9c4fd1a58c950917f61cafa9e7e938a3b3b0c208c5d1d8336af2a88af41) (br 160 (k 7 15 0x28c9715aa8982951658da762a64a969b462e8e22b8b25ca39fa7696acaa89048da76570a3a9aae9b4532ecb5b0659e8e5ba7761039a394a5bafc4eb12ad54961848651d4b1cd51564cccc6899cd5975553a49597bc85696b5353b5dec25fccc8dcdd35496cb4924a9da5a59551568c97243f90a4fd2e51d958d65d831654c552b4de4b4d1ec35f) (k 8 18 0x15a9fac3332c69bad751167173b3adeb0dde668da3eb18c7aced7ddc53a7cbbb0ed69bd24a492e9bad298b07432aa5267e8aa5aa18bbd252d556c2266aad26ba9889729d872dcbb45537a8cec555435bd5196a6258436479324d2de6c33f5a54323ebcd25311794badf519ad7c6a93e8493f50d862aa64ad72746d435464a2ca8faa309574c39dd646a8c95255199a12274b12e5865eccba7cb2a2aa8b2e849dc25cbb26e66aeadca74de774d14e9faba292a8a628accd3746cee4951513ebcae2b4aa365060a7f550f4b3a7f694c5526c972c30f2b11465db566b47))) (br 95 (br 141 (k 5 8 0x932833725cb766c62d37a0d1c51f3e4db165fd4361c5c2faae1b93661ac723) (k 7 19 0xb15053661a4f475ac4d9873f2eaa0a4f572120c98bd8555a2a6e5567eae8d9594b3aaab2cd69216d794dea24d58359d514de8ea6a625955d58430eceaeb3f4726f5128e9bd365230c9b49ca38bd4d32646316c1ddd173074708a64d9c4dcde833315245982518fe51d6b60e6a5dd674dcc1a082599c3715c770aea755d2791d8c99a4a61959325254cd2da0959494c949d378b94d3264743)) (br 88 (k 7 15 0x5052d25aab152256528d12a254a91d6aa2b295a0a5a20d2d5293a2d8a51d49d3c89f2554729d5614e8b07a5918c60a551b46a6cb984318c459e48ba8253a344da76b18b7b794113f16830fe4d9062daae46033adaff231ccabdce36364791a4b924698aa4acd0686234419bc6ca524a4a9b3aeb61085294f246aeba922a3ddce667709b2ad3a608a55d9461067727d1b2d83fa6ca728c95378c128d1aad) (br 81 (k 7 13 0x5fd5b46d4313b2bcc38b94f8313a64dd48a8a649d9b91864abcc3c18c349ed615e6194f2349ec6326876709f529aa549921d286bab062f0d261892c5d474d523c194359caca2f472773725e8216469424a916cc925d4ead2824698623445d04c30c9a091a61c8c54682b298743b38952744eb26ea9b1475153f4ed3350e2a26f83179154d95b73) (k 8 16 0x30d5ead1b25c8f29d30e8b8c35de66ad935a18b92347991b04b9ac2d50a6a6f4346cb1a9b23548aaced2346db20f65b956a9177aa902d90a2b94e95b0b2c5d5d42677730af9dd8c539aaa0c8c5794129d565cd0cf256c56d0c8db0c8dd8c6ac8cbb2784594e8d1727b172d50a92e51a22e91a36a92e586bb9aa952e84fa947d13ed509f52902c9234b93641ab791c4d9b08af22c97364ee3655a952ecd75924648d43b089fb98d95a4b90a6aa4d5274d9b08d948d5b594ae0c2ad413564645d3f4c4c34952719358c5ca2d8627597152ada0845d8461dcdab234a856b0a5dc8eb62eea8cd55f51c5f6ee4698729187231615494a56a9294d042a6c2d5999230c3504ad1de46ada54d767)))))
(k 8 15 0x364a4a9cc71b28fa66a0d7c22aad95e775a4b9bb8d947ebeac9092bd41a6adc29e6619b2b47ebe4ad6f291135b93e7057f52464a938728d4e17351335312b266ca51bae8c1ca515a08c1534775fca38484fa9c66ade673b0eeab892a667719a5dd5d5e0fc5755c935f8b7ac4d90ca4da56a1a4c84c7c9d638454bb3355e999bc469626ad7c5191a5093a2c91e305025722c3355e22c8f2b8af3798cbaabe99b8e2f936935388ac4d8b0ee6495d4cd7266cec66abd6f232469f98219b3f48cc1182a7276664cd69304cd5d8a1c8d3f6c96d283694ec9dae4d932451523a1a77598a9771833f45415199d05355655fb3c8c426a2abcae5317))
(br 133
(br 139
(br 100 (k 8 19 0x15e69e2c6d55c5cdc4530f22b2b9284ada285d328793a91f4a70aba8cf25d41aa9598a89fa83556149f99e56d14acc546615e47a94651d575454821d51514e4fa949f3d11f46d3315ed39eace6b09babc8227ca71064093acf298ee19e53cecc32bd27569614a6562bd36a30de358d23c8c6294ee2957536515368971b46b0a650a94ea24d5a23699a5c52982bb3e97abf09f8a75919e9fd24ea554cac2a8261c9ea92c16d5855295728cd349e4b13) (k 8 18 0xb7b1eaf91e4cd5e8fd1ca4ab35527a928fa6c94ebea92526d24cd3f94915525694a682a10c7af959525299b85ccf42b4cfada6ea30b936576306e22a6ab134b82cd25693644f8a356ae529238cf10a4f5764f68e56eaa97288a91c459365290a9366269ea5cb6564a4ad2549b3130a3a5d4154a533d328308af5deec5790e6393f8747c99ae65c626973789f2a347252914acf233c9f10e47e7a33d46974188f93e57accaaa5d3f51ca550cb4b5acea39135dc5d92ecf456664acbb28d132277b63969304b0ab31533e3652547292a9a66a2d7c5662ab4a9267d564e504969237f25a8fd1c51927669592555e63d567ebf2aa2b4bb4dd2b0439146f5794e63ddd664a70a4dd2919b2bb489594cbbad2955154a545495d4954953b504b8a5745609692e4d94a5598a8a0ad296dfd452febdacaa9a3e9da6696d567ed3))
(br 143 (k 8 16 0x12b27d591a65913e6915a4b9429b97e88a42a927a3a94a2fe8a88a42c90935f966558a530463a5cb369897604a92ee460eb3d615552cf4564de427c91de5593c9235499294ec438b0a958b234897285235495f49d2d4859248d5fbc95f4a53da4e8c3c8919e6f2b48d24f52d4859294e5493a8e31ab1ae2acd24b2d0cacd1e5a0c65eafca1c841774996a8e9dc4d924eda633cb315b5baa95915a5f8c72cccfb0d15434a646554c92a7474a66f2528e63a4e64a52a1a469b9232fc9fd242fd4d4de4e63d7d4f6b0a733c83284bf25e5a4fcaf2fc5fdbd63aa9211ad132fd924fc9fa5e46c3) (br 103 (k 8 14 0xa92752e57c8c99cb4aa8a35f9564b54125b554bab45f9576325a5f94e9f1234baae0de975dc9ed5e664a533ae8af28c8f15ab490238a5d4e133528ea971fd1b3eb24b8ac624b595ad11aa88993e59a9c486aa89ccca2c9499df573648a730ed22a7334f5454fc2cd3351592a710656b0e46324b327ca2dac9897168559366929dc94cc8add789f53b0e5b271514a64aa0857aae4fa9ca4ccd412b2a0c96aa06555d5a4faab335ac5fd04a7bf893a9ca4a53331554dd04a0c959337) (br 99 (k 8 16 0x14129c48d155a57e4da7a4fa9296d54504a75268a29aaa29d2dbfaec9295fa0a232b256ab95f1bcaf95f69098d7f0e4ed64370922cab24531658ebe530bf5bcbb27f164c6be6126349a084c55146c8d5517eb6a93410c3a369b21caf5fcdc548e65dcb4549b24f9769715e4f8a927eb2a49b295aac44d72a4a864a097305462bcbb91e1d495ec52d8d4f4728e9593e13baf9233ecad635545455991a3747ae82bc2b53cac53a7c53d1ef251ed6524af25a89a47471234b529caacaa2d8d5515f2ba0cfc57d7e919562c6b9afc9ba84ab17723ae84debe55646a7b58bf284ab4de4b27) (br 147 (k 8 17 0xb33041fdb73b9a34cef6958914dd2b146c9598c96152b27d7c16d5251875244ad4b9424b5562bf3d2c2acc4cafa8d2164a6e13ac94dc5657537a4cfc58af2494ca95a3c609764dd55489375562a555379582b15260d7d2324cc5abe9ba8c51d254e5353d51547324a2e1ca6df4a3dcd494dcbab0eb1a9aa4d56664b545263491458ad55379289fd7d734b49fa3696cc40ea7f284a720c955499a51c8caaa369fa47151494ceaa419924fe8e2a6e69761afc5d969292aaa6f2528aa6a6e64aab3325a46d2d988d94ba2ac31865da9d7e9f1925fa6e0c612a5b58d379f83356cef231cca319295acd4e17ea7998971526ca532d17e9093ac918259ab6b9c8d86af) (br 163 (br 159 (br 87 (k 5 12 0x1de4696a4298921958c95062a152569628d284be4392ec326691a56a7) (k 7 19 0x26296e2d5f5240ea89a564aaa4cd21ac61654658ca33392d2d90ec314196a4295dac608c151a9cafb262a2aceac9ea8aa8e3d11504a7918b75d03394ec314cab5488a99c7729d4666ccc283ab63e4688a92505338aa7a969134f64250569989314cd23b3a5c51646b4a831b)) (k 6 13 0x4954112e59d2b27d36668b1ba8464c551526ee27d8f2832b89ccc2ed0f7b17b4aede1bd539994eaf1234389f4d95f1b)) (k 8 14 0x9b51a866758c33abf330de1bcce4f92b326be8db0c3b84892d4ad5e669dd861565792677999a77714169a3657a1c2f8f6608b198c99c8cc35789f254c1455a630546a714ea0987266a5455456482f4951fd86b394ea0c8d3318699cb6aa971624d92b324972ec4da8cd346cfa22695d75454b6d624641a86bdabcbb46d6b3785d93e2ecc9bb8c98995f7f14da0a22a8caca0a9355998c125c4b982a324695946af266bb256aab4d4e1779b2a2a0aef2b2a2acd564b37)))))))
(k 8 14 0x364bb14aa71766cc244fe833312b28253cfe46b58b14ccd9afaae4cd11454bb4fafc958b794f2b9f9154fb1c99b0e92967494a724ab74dcc79d8b72ad3b8895f13b4d6b2b0c9496c26471f0b3af92a6097e26ac14fa7e0db5127b090f2aad64b9588649733d4e8609099eaca9f256a1aaeb2afd760d24a8f29f2dcc713e18349565095689764a9c2352e0da9ba5cf66a94e52d574f96ebb2125cac63e2c427d768f9622ccc125d4e25d7f7717264cfe662ccc10de972dc4b8cd9ecb13556f1f31c3057695afc64cfdb317)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, true), (95, false), (89, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, false), (107, false), (101, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4.main
