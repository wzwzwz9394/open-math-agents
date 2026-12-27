import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4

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
    ClosedState 113 238 (0x4000040010800000000000000000000000000, 0x41207e4104000000000000000000000000) ∧
    ClosedState 113 238 (0x4000000040010800000000000000000000000000, 0x1040041207e4104000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 103
(br 74
(br 130
(k 6 12 0x179a4a3e3bad4a52bc5f885a429e8dbbcd251f5a95e6927a30ae40cb511d4616589a9e9261857257b045995e3084bc4c899871715eb34fd720df174fd82d9)
(br 135 (br 109 (k 5 9 0xb52a446f02a4abc77152a4a145797e932b68d8afa990649d5c5b95e528a9205494a582cb) (k 7 15 0x15a4d8b73fd7e088bf614ad1cde475156b3a5ea5a664d9965192661ca42ae82aab6450cc328e361b249b0e661b2ab28c9315649c7e262aac31ed1d26ea1d05973522aa88a38da6625ed926b1f898652c2568ee8d65cfc2a536c09466c9864989328cc320d9717)) (br 95 (k 7 14 0x46c8dabe8b304970b526d378d9223fd0b1368fc6cb9458db4b84696b1b519a48da266d885a2779455524b94685054c6e82609dc9311742efa42f229b859c6c97a7e8bc4c54e370742e8244d0baab6436c9b4ccb3365378d98757) (br 90 (k 6 13 0x2171f2b2b0cec56a0f492bc4a5794f692c09294f67646d3f3b90b57d0415ea8ab54f506168ea3e47e2649e0f5f22685a0ec09614ed812f3a521d0a2770b41cb3ab81facd214fd178fd2c57a3f37) (br 85 (br 155 (k 3 4 0x3fcd947d0b) (br 87 (k 2 3 0x11b42cd9) (k 6 15 0x85a264682ddb71b4742291690c1c32e369da7f1342c85b0cb3a090b3fd1f41efa52d634febe11707aaaa485a2a8fa36d9))) (k 4 8 0x15e8d8d242a76db3fcb9))))))
(br 92
(br 89 (k 5 8 0x73052645d955414ee27cb6b5045ccb2d4688d21d6aa911a82a0e36abc558dad9) (br 139 (k 6 12 0x1524793249caf43d170b0bb2bc9927ce6a18c71b09f5a9063657e82a1ec324c2be0a87992cb1055da7f13) (br 79 (k 4 6 0x18225a8daad6b130813246d296430b) (br 84 (k 6 13 0x2fa652d555113a585d9966192729184d9878bfaa93d3665b490b52fd2d89a367fcfcbe883d2d6a1b4ad2165a42cadaaa6f21) (k 6 15 0x2bd1341c46d7653cbf4f4870ee96a3caf29c2ea6616838c355626b52168da0e89a9423ca75a98257ab496a6e6d)))))
(br 86
(br 109
(br 87 (k 6 13 0xc95052d4bc99cdc54d3797a829aa530f13316ab385c9c9ba8a94c75212a285a870513346946324a99b9024c8b6214de18d531cc6b4bc6c9bb0e2d8a346e1f17) (br 81 (k 6 12 0x8532d4f277374b49aa522059649a5b0f09fd257925ac98dc14a092d5953d8dc9d2f23687bfc46d4b648fa879564ed6b071374ed2d649373fcc98292d46e1e4ed6b17) (br 93 (br 157 (k 3 4 0x1671b44d17) (k 7 15 0x1a4a92c646d6342aa225ca929486608621f88d264433049a2dd242374157d554cd0fa49dc87a2e93266aa90a2d91b3ba5e939fe49a1f5711b12d4f34a724e6b26ad5728a5588c310fc934c8690e58221c8f24d532d)) (k 7 14 0x11f1b19d0f12727137938cb8d8932de1e23c5b5faa423e3687a141d4d29d84a1f92643d1324d965f91b2363bccd2f49cff43c6319743149348ee65a771324d82971058da1e4b90f20b1b3b8620ee972049f1f8732687725cb627ca723689a9297428a7a1ea3a0a8bc6d6122f3712e5994eff2ae5a25e76b5))))
(br 89 (k 7 15 0x877f926a928caf07319c7f268ee234b65195eb50ce658e61ac873fa4e1fdb210f2d3654657b249389127ce61d4911cc8d1dd761dcfe2ec7e2d87b2649f6c8d927d4649afc26c93236915d94646d5f050992356aab) (br 79 (br 133 (k 3 5 0x4b957212fd17) (k 6 15 0x16caf32c5fc1c978da8d4311b51a864bcec9326d3316a82abe45d7ec32ac20464a0a96c6d3b518bf6191b6584e5099fa6aa31354856a65a5d5713)) (k 8 15 0x51a36b53fc7fa368596a57b24859ff054dc50d769d996499868991346d0b296c34dc49a7a8fa9234a73052762bd9685a2649b2482857a34c951a5f0f409050935d986bf28cdb1716743a268b851bfc930de7fc5c43a268b9027f9270f4fc85cdd1a44d0b4b94b21d211b242a8c45d1d4251b41cff51a42cb087204b6a827fa154623d27130d689c2d9208d51c6c45d77131ff0b146c35f8813fc9da5b1b1678992d4de1e46e2ebb11e8bc2c21c778d8ca40a524ed2d51b0d6aa9))))
(br 56
(br 108 (k 4 8 0x166458b24094ec9214c1) (br 96 (k 5 9 0x1871342c5fa0a89c5c469764ec935284b9dd3b294a35a89b57b6ca494b21) (k 8 15 0xca46aecaf1029da3e4ed1f2bc479034929287a6f9908f3fe0eb0de4a78eebcd64b20a5c6c8f3a8b31dcc3490c33945492205150e44d07226c842ad21268723ad242ae93793487facd3f43c3b95edb45e5213e2bdb659d942c832dede4bc8e4b0a9e839d52984ad426eb345c9f20446d3fa0a1e771372aeca27ef23a9a459abd6a3ea6414e3bb6c3bcd51720e328eeb347d6a1b6b52fd2e21e93a2e8db6d5ec9)))
(br 44
(k 8 15 0xa92bc6d9530f2cc6088b1dc935495ec927a5b9664892e45d414d53f6c8c164c141ddb643e36898992a5766189f2656636d135391eb509127c8f29d6a52d3743c64a1f154b5522a5b282a1459a7e27a3acb50f5493208f6da5e89aa48564a345d90a23e815a9b2489824c992368a52448d264b53b88745c972346188f1cd46b52168988f41d96c95489732c4b5374b906c12769689a428eeb514a4d94e6596f05039c6c8b21c9b0d2975494e0d23ba5c855a926c96d8215b647946b529ccb30d3e244d92a4990fe459266cb25667d)
(br 38
(br 62 (br 96 (k 4 9 0x264b715996a1ea91bc831365b926c929cb5) (br 100 (k 5 10 0x1654b5378d8b3939138789ba5b1b57c65c3f0a1022923693a1f491aaa4658a727c8126566d9) (k 7 15 0x124911a408a429491aa2b415581a6928a9154286b410a43d5f90f4dd150d509468879dd372aa9bcec87aaa9b96f1f2f28aaca855a9590a4369041fe751167a30985c6d265aa90490f55523d7e4b55646a6408da6e7545435a087aaaaa57e41a0ad9))) (br 70 (k 5 12 0xba84842d4d855c5094c5b63fe7e4b50f4a62ea9131425529908da7e94c558554982c9) (br 96 (k 0 0 0x0) (br 108 (k 3 5 0x5066a9fa62a9) (br 100 (k 3 4 0x153790992a566b5) (k 6 15 0xee4daac486f2a0a2a146ca96afc15f7910642a0921634619882ea443b91e990ff458a65b94e4c93e75549590a98fa83791c9594c4922661214ea93489136e52b5))))))
(br 32
(br 144 (k 5 11 0x36cee57a64d48d2810a99693726f7966559b28622bd92a511b44cbb5a902751b44555285) (br 109 (br 62 (k 7 15 0x8da273d26d075596e2152d0a57ea91529921e5f8a527aa996b04549828494934a762ca8aaa4511850a294eeb50a520c8726c9711eab29d960a51167a30aa65a286a92647e04a84a821caf230aa4d2292609a454cb56a3b926c9) (k 5 13 0x23caf29cbf46aa414e8d43c9b2fd52311533514a811b44c88a409d454ad415269266ca8a8c285)) (br 154 (k 5 10 0x17e9788d936619dc89946cb3e8da2fc5fb650a44cc328d6aa9) (br 159 (k 5 10 0x11b4bd2747c4f50f28d97170b587b0c32cab30c456c2c2a62849953d2fd5313) (k 6 15 0x32e1ec92ae53d2c64b8ab290f42d13528c92d48d1ad0442d474bcff9e9b32d15755054cb49b29ca32bc99226c14690618689aa4c12957e0caa5828772647520460a36899f59242d1b44cc328d6b17)))))
(br 26
(br 62 (k 8 15 0x2a46d5c55d19232d2d42552db20a64cd44b4bf1dc96b62cc9025048bcb67a8ad65523242dad6522046d2a55d4fd29505b2252a91533536e13910c35484894a5d9dc5b24cd913f3996ac95982b8da8391a87a3ea92d53b3262e26eaaa82a9324c19a8c9034cf65a089cf4d214cb6ca94a2a42aa5b76109a91b4155aaa1611267a8d43c619692e102db45c2e9029487230acaa90b6b35a84b91a96aa4512054a6c8236365b166671cc1ad2f27b131dd52912141cd4344d529715259b659216adb1b432c9b64aa58349) (k 7 14 0x23e84a52a915ec91926c89e9b3594a55290a9442502948d25282954ad4485090e5526ca1429c9e95eb34a5522bd920af2067a948ea3baa4c93654a14e8a8726caa50a2044f91e42aa56b61090c5552949b331))
(br 20
(br 62 (br 108 (k 5 11 0x4cacc2831b4dc8f1946d4557e1671b4dc8f32c9b6492ea9) (k 7 15 0xa92cd172368794a3f85b91ea945864a1ea9488db30d2e0da8aaa4a55d91330d827708bc7caaa8264a6f3b09e8c31b3fe929fcb5522a4a520cbb26ca3598c91529bcb4776d96c5d8505378da1e33946ab4b444d0b55a5a972355236c4312e4fc4cb312ea5648db22a25e7a89aa4a360b2c13b4550218b6d175a8b56093269)) (k 7 14 0x15218c7caaa7664a1e7709127c8f549332d102692bc3666a3646da6ba9624c4e0436e829b92e5a97f791138b9b69ad646dcc55217e5a89796a1ea9266e22ad0f2650540a942bd9227e2eb2caf15e5fb6d528d))
(br 62
(br 188
(br 108 (k 4 6 0x62a927c9b8c91bd378da0ab3) (br 96 (k 3 7 0x308da348ca22862a9) (k 7 15 0x6d9a4a090a10adb45cca47d655a8cb45d1f8a9570c426f3552d3f8fa92b2ad422a370a36aa447c729ea64153412d472188a24ca0aa5216599b6348db1b653196429ccb310b1307747d491c8cb16c77948c385296afa6e4ca9552c9)))
(br 176 (br 96 (k 5 11 0x9234992db4d43283a44c7322639cf58d30d294549232449408655552d23e3bafc62a9) (br 82 (k 6 11 0x28c2489f5a842926821dd1a0b63b91b18cf56596aa45492ed9025c8f6587e428e421548a96cb2451) (br 100 (k 6 13 0x36d172cc073494b43f1dc699e8691d5416571ac29494ce5207e8f8ee811a421b2aa44f8c2b2c4590eb326d52d9) (k 7 15 0x40a724942485282aaaea9ab2a5045f93f55cb42d8eeb59e92d50595c6a520c4b5b283296b290e52dc28dc862cb215175951f8a8814b4daa906323665a8cc311a96e1465aae8fa2f151b5526908ad05555f92ed9)))) (br 164 (br 96 (k 5 12 0x4091e949fedb051a27410f54b348ee878771a44564aaa4f65aa9) (br 108 (k 5 8 0x2fca92948f113505922a4a5968a987a0b1b1922894b29) (k 7 15 0x5594e4f924850e42adb68b9a4a58852d46f25caba096587aaa236479567f88b3d96821696b543c9ecb70a36aa4b2b0a36a645da524b9460ee42d049e8723aba2cccb5524ca944a5996d84da0421184771a4390814a69687a5b8521402371574851c93210a9552c9))) (k 5 10 0x324c11295062e29566d927a11796992afcf4d9456b21b265d2d3743e52a9))))
(br 152 (k 5 11 0x1dc932bc4523e4995e2965aa92048d1528516a549a44d54a3491b2909aa147525d52d9) (k 8 15 0x993246da265fae290aa44263e9d839124752a5092da5a57ad4594254a5528d1922fd150e552850a54fd52d90bf5486d8baa9648a08a9a5b248d25d372fc6ca421cc154a27e2ea42324bf1caa461152d942854d04c95550f215352424dcc94a66a9fc7c6dabd6b79102b88c99a8a5548a942642244992bc1fc7754932949b2a5bc8da152b520a2bd6b793a8a936d21428bcb0aa92057136d1ba92764fd178f8d212e1c91ea94265a578205564b8db5a91f5faa48bb642cadb2fd13548a9a5b254a0af43e2e236b2cb50f6d8db5faa44b53743cbf4a552a50491968f9155257b251a0bfb290b45e2aa9424266898329a8a2a92d6caa8b2454b650b61))))))))))))
(br 93
(br 138
(k 8 15 0x4a4d92267fa3e67226aea2c65abb5146c9cdc44a5371968f8db4b6985fd945fa7aaf364cb858b8d054b8d850d04d34de77171653662e4e513af93db59454f6e2294b75c56ba893d52d1336571a388ba8ebf146df46d0b9494b55d4543c28eb95095eabaf3515c65e9dcac47c775a8d25f469a6eb5156e2afa4096b555c982116aba3eb554c8444d210e67234846a1d2f506526c869ca52b44d42bd0b243d3b548591a5292a48dced6a235825e89daa4fadb)
(br 152
(br 109 (k 6 12 0x1dc87a363fe5357054c3cb556a0ac290fa7882a52ad294b52a57e24d432a58553cbf0ea94e245497f5550d24d0a0a4cd5743d4fc6a82ad847a870ba390b3fd47566a32d2373b) (br 135 (k 5 10 0x2fc6d15a1ab04a5143859968da2647ee2524d9aeb1c54cd4558ca56a5e2b626bd) (br 133 (k 7 13 0xb52262e60a47cd95f8ff4bca0d3d272e6922fd2f41482a5eb5b8882d252d32cd9b3acc2d5675d105c2b52416c24d8a93657e4ed2db89134bda928659afc9ba4abac70ca568d9899494dd5d97af44c94a6097a0ea369029930469569795490534cb263579388a491bd0af2615457321) (br 141 (k 4 8 0x1a1636a654d21a8a76a0bfd37) (br 127 (k 6 15 0x26a639555f54990afccb4ec898b5556425eb4c44d2159d59a8a9eb592144e66a3a772d4dd412a2284b52e58e9a93b90c1529) (k 5 11 0xab586962f4b36997e97a8296c4ca9a6e5c85a9731363a43051054b54189a6727))))))
(br 96
(br 130 (k 6 11 0x991326ca945962e909b69aa7a4861236d092948dbc8d2ad08ba16a51a6c2909664f4452044cacd1ab9) (br 105 (k 5 10 0x22615a4dafc7fc4e2e9a8a590a2c26c3ea651a1250956acc5296646835cbd134855abd) (br 95 (k 6 11 0x9123d5a549368715556a82968da5ca4c6da645c95e1bd572be563b9261ff1f2bc7721289a4d661bd593fc9304b549327f926b9227558b8992b44b7460dd5ea92267faa3551adb68d0ee2e552a5) (br 135 (br 75 (k 3 4 0x8744c5792956b6cb9) (br 65 (k 3 5 0x51c5d3536c6da26bd) (k 6 15 0x5ca1c6b36c2049347cfa658ad478ee4d94936cd60a91a55b7917a40cdd0b268bd564db1a509389728d1b645cdb1c51a5c96c46a66a1a2665))) (k 6 10 0x42c265096d966524d91a4915e8548e3490cab0a7b592929925685a27092b2a4aa2b946cb415954a9238a125ca365a83)))))
(br 89
(br 194
(br 130 (k 7 15 0x248fa84a8410a128ea7245c732051315f1b3fc3156a644990250a445458d27a595e5422727faa2a14ca34409320ba9950ad428450964912b692526721fe932bc0bb3da4b329ca853256472c685092657a66f2a516a6052f22e7fa17395667a1cae447cdf2c9090fb795244d4c922216a524cdf5095f2bd72d9) (k 8 15 0x6da85214251b44c8ba428496c89a371f15a4895224c995088da854a296fa28539264a9468a116c775aafc4a48fd2cbd2e49946856a347d252a52645150b44d4a5eb6722294910b28d264b9be91f2f4775a8bf13d3b4bcff50b4c48902419525c8d95297a4b89336c575355f9b68da94bd5086cafc8310ed325cbdbe8af24d3b4bcdb37d273fd1d47d1b4686da844ee2e8496c85a3684af56b370652d431508a8bfc85d14c72a6bead66da171ba494990ac21499ec5d1f1b69ec2d3b9c845d0b9ca433d1844c8c249d45720c30b4ed2f635522b4bd8496b2f450a94934edb32d))
(br 173
(k 7 15 0x828a1152a4a5a6cafc96ad497c1656a18aa946b5284a4a8290c167661caf49db7170874bc935c9174bd3b639174ed2f57d4b409b71326e698bf34ccb2a284a848f942b52f4b9aa8b513b4dd099c91337ccba8a844e67a1ca42b982921414d354682ff14120d3752ede52d372869e2852d3657e4855e141829a6a147cbd7fa271b)
(br 208
(k 8 15 0xd32764ef12a98c746e92495e49cd646a54922f1f568fa4148325d2645d5e47c655a89ceb599575715e48dd2542991024c91d54c9336cff5097b091024aca344d1b4c8a15295d5251f44d1b5697ad925e3fd179babe285a72911754d21328df45ca63ba56b90519b6a11fe979b91346d2ba586cc2d1f37d171fe6cc4c859b35514948616959be89aaf4b5f94928436d430915e99132d91b2b9828a120a4b91a5a97127b4942542992f45eb665b77)
(br 215
(br 187 (k 7 15 0x28cdb12f36d4a5e89dcf5334251f42c7f94aad2b2c6aa31b46cb444d434115a539464c97250850a64bdde889a851f2f4775288dd4477585294f46ab52168f90b46d417f8ad89a5c8d9fe12e43d4d4b4dd2f42cdb4ee7a3b90b3fcdb4eec23fcd995c1485a3e999be899b608c3f4cca516d1f24dfebf) (k 7 13 0x15f2bc95cbcbf2debfabe9786b578c75fc5cdb1a6b7a762933d1dcad4857d2fe171f13b4ae2e49b7c9b92136cbf8589e9469b97f2b36d3b8b8bf45e3e4ecdb2832b82bfc2766f5fd2152c3f27a90d3c549b2bf8b91f32c9dc14bd7f8ff6dc6c9e97e959595c94b63a3713))
(br 222
(br 187 (k 7 12 0x50cdc1bea12f56b4b0db50d045ca126d84d4c97a0de2dabf1352ca336d432d09b509221644ee7aa14c94b11c5b1bd5a2656a4f5730526e4a63e8d8932f5fe9725654a42a4a2eaba3e6f897b1cad89850a64a52ae52a4dfebf) (k 7 15 0x199485495f8ff69a0aad05fa0a93568ea91204264da36e9240a8450a0ab90ff4c9b650926a9081484ca239722d89921c9b6990615e99524a95f8d92e59917e6dd248150a9426c8b0dba4a854a47ca14c890c7c8b9b67743882a847740ad4184592449b5a9064b89756942bd))
(br 229
(k 8 14 0xad21c912049908d9697ea9364bd0bf85a66a99466ca84b91895c5494e529509b25c8db4f5295a9293657a351722827716d6a52d1336d421223b8b665cf51f0e48fa5ed9828ff31d295fa9446d1352d2e4e4d9525375091744d4b4b57e264a13660a6d1224093211f46cb4830cabf549b2234b5204915e83bc2d1f365425c85ccf5650ee9b97a2dad456a564db4c97866899b6a1242a4952bf09124c5b32e7a1ca3e26db305528a923663973651421fea1848bf285533d09b529265eb6484a3669ca46a3fcb5942be9fed31fe8ea3e90a37370bf859b66fa3e4ecdb8da264f5ff2d23e4e542294994e5596cc14db93)
(br 236 (br 187 (br 95 (k 5 8 0x44cff1f43515a4d25aab899579b2650a5a48db369529a8ffb7aaaa1) (k 6 15 0x569be2e86aa9184991b4a52f4b90b62e63e504ee5ead44ad5f52d41898ff519895553b6da84329228496a2bd325852b509720ca4ed425ca95b3052166d8bd24dfe97)) (k 7 15 0x8728d0b2fd21414639731f0bf8bb7c4857263c4c2fe2e8fa6e89c6c2fe1690a128293b6fa2617f1744e37591298ba264149b4acbf85df45fa0a8f9be9311b47d09a98a52a4b9908bf44d1b4a62e2d505126bf9597aff20a8ba262674f8d9413fe52db)) (br 54 (br 130 (k 6 10 0x1fc7d5a3e8ff4991b57a6404d3295a4dd45324f6722567fd25991819ea773913492a111742d2f5285f936959f532d9) (br 105 (k 5 15 0xbfa5c5d3750d2b22f2f4ed214744dd4b8bc6d1f37c95a37131325ca52ff) (k 7 13 0x3fc979466da84569225494a24c9ca52a50dd421b2992a4a11d6fa264a946afc5084ca3e48994a929444eeea1142499528d5fd2c36d2f3fd42d4a420e27f92ead2f6b227aa898f77a48a142d1f2173d9c88d285520bab2a94264a99e93da8a3446a5d7244d2f2fc8325db32d))) (br 82 (k 7 15 0x21e2e90a3e8d9be898997fb4c2422790e6569a0c8f8ee1657ab5097dc50b5754952cbd2e8ff8992d6da8422a42ac91ba48af54afc46e92bcab24f67226c656c8654ac395cc1415b1345d0b46d992c9521dcbd5a94110b2ea374b282afa971336d4227b495e457a6444d0b9ece44e51b9eae428e2e8f90e97a1695936d982857a64495647fd25292a57f77) (k 6 15 0x1290590ff9ca133d4a51aa110550a04610ba9aa4448b649e93724d422357ea90b9469b6378f641477408a8a529ea0542b508d2fd526c9d438942bd))))))))))
(br 75
(br 173 (k 6 13 0x24d16ff0810b271424d92aab9264a12fe26c70811568d9fead28626bd2266591321d7b0f2ae96abe978ad09356a64aba5ab52f29ba8450af61e2ac8120b0f4dd219384294a4997a50a2d51425fedb) (br 201 (k 6 10 0x19621493bba2c7708b85a3651a268785522d0943d1b3feeec7292164695255a126ad215322050546cff43d295290f212aea9236ddd42db0ca364692526c8d2ad1fe36cca59bb8db44d42bd) (k 8 15 0x97a3e47a37772aa82a6e810999277745bfc52ede5fa76afa6ea7913978cb8790f53e3646dfe2bf0b3fccb2167f9571318c6592d22c5332e269308d89a8c2fd2f85a3e93a3687d0d4ac72f24e4ff44d0fb2881286a246cff44e7a9490910f63ac255d24126612c89234a92ad087a4c2346d3b2bd5a9922682a1e24c5b7fa36a5179a887fd453d9c90b5e6920ca754f612a1bbb6c425293643a9a424a526c92d34996ee1b2650af87a5a5aa83772c8db44d42bd)))
(br 187
(br 54 (k 7 14 0x1425fa1e46c5c4162f3548450b6cc7142bd13d59572309363885ccb48d52d5622e9797b2d4dc9cb6d4225ac74aca94cc54b6d213fd1347d7e1b73324c97c4ca38782cd242cce439075a98c29918e8bb641c8a9a85b2631b74328e0aa5) (br 47 (k 6 12 0x7fa428b25e7fa96db31cbd089a1e650fa488e32d226909be8d9ff415591b47d6a31c42a76db508c760cdb484631b689d0ca38292b3fca344c4c892db2a57ea5) (k 8 15 0x9328caf14b4dea22aa3657a1e812268d9fe13c7f2bcdf43e2e237179aa2c2fc8bad5164dd4b415032121e898a124d537fb6c4c926519b2c715644c932be1e5a9094a51b50af44f5726d8e23093d595526254730f1b2368f97b372268dd2c8d9ff415a92f5055f4dc56b7caf0b996a6eff46c96c7d5631c99cbc31c8ba09179697b1321645dfe89a36db50829290cb58e3b9530b0a985b7c85bfc4b58e3b953131531f5f88d46ca993952e2651a0414c638ba2c409722e4ee51c845588bb7cbf4bcff2ae2631946c705b28dfe2657e57b6e0a20a9497f2b52d1b36c46d525e92f6dccc6d996931414bd0e31dbe38c4c96a3665a8e1ea5)))
(br 54
(br 82 (br 201 (k 6 12 0x5f9b6a117e6994246df52d292bcab29c9b236f129791b051a65fa1e4f5513665a594d94a6fa31ca936c71468db1b73d1b729365420812467b494e49c8afaca42992724c98450de43918e95b660b85) (br 208 (k 5 8 0x4a5911b64c9b2a11a62fcdb50d6cad9326ccb46ca16c48d997c14248e25c9b68d) (br 215 (k 6 12 0x10f0db2a53d5f9b269cb44b6ca6ca537d252308e28d17e6d9b2a10c24083ea4caf4c939266f24f5422a68da26c74adb30513750afa51d3b9689ed6539365892a6c495d2f2360b5b) (k 8 14 0x5ea4289b4c949b254c3cb08b9a8a7a6ccb4309a6878d3949b296df4bc972b2ac29c92f36cbf2e6526ca84206929c92b4c939264c2286f242c991c8285029bc5c49a26c76ca5f050b94590244ca3639b654a3444cbf36d4252c6ca530f34ca111794a36fa46d474ee5a525792a759365391b789292bc9329cb12574bc8d82d6c42d49139829a7594867a34d0f234a1b29651c844c55d4d8f050c782a85b243c6da857d21e519a68d9494b43cd323446e526c932b8a929ca84365138ba772d1399eaf26ca5e46c16b7cb1b210fb2ce54558549133513665a1a687d9529366fa594d343d6122f293648ba772dad9132fcdb1b30b509495e49ed649ece495b641ed8e909b7891b30b4be0bbd)))) (k 6 12 0x2e445d5a22edf1c5425ca2c2362e811058bcd42e51640c849687fce54294b6cc706555a5a46942bd))
(br 47
(k 6 11 0x46c6dc3d370b9365572d12d328b25ca0c96afcd321e8dad46d8d37fa368fa846d98e142c736ea697c144b4d3898a9146db31e1e8f8ff8d86192690a6a8b31c34e2687af460d1328e1e7fb6cf75b)
(br 173
(br 33
(k 7 12 0x2bc87a368991b43d4245e5a8295c9da0b8922e17f172ae368993d655537f8db19d0490a0a8fa267fcbc559a6450ff43d35458ee2949ead42e4655295e7718c5090a2851f4ed6a818b8499470f44cff6d85597e38a94b90eeb5638d32acad10f6da857a7b)
(br 26 (k 6 12 0xc723cab15e96a52425574dd2d2bdb6a1244d91564892650af463ae48d9a636d422a4b94a6fa3651b51d3b9688da0497b1cdb8293d4a51aa5) (br 19 (k 7 13 0x2bcb1a3657a045691a489323fd172056a58cdf50a6a8b0b9458b540c84899fe50b6c518ea4695629d6ac715636d42bd13715e831b69317ea38b9a617eab25a82ae48134e261b65ed4482a2f2d09343a2cd32be1e22c99954d37f88baa70f3fe36a5) (br 12 (k 6 12 0x5195e2d4552bd0231c5c56942bd09328e1e899fedb146264a75a9b25eb1c2a287ae4d92832914689a062e25ab1a37130a1a8a5a9328d8e15e969c4ad2857a4e5295452d2bdb61951b2bd52a5) (br 82 (k 7 15 0xd32ae54682be97eafa96969a71349c416267fc7caf1133fd8e4a4ff5e8811f4a11c5b654c3c948a12d489a866dc1541a894128351b18498c641c14b543d161526cced2b36c5ac4e5a24d5f170b760d374161e60d4321e5fd4ca38b890c154134dff1b) (br 194 (k 6 13 0x28ca12bc2d56e6192624c5ac4cc38ba2c7f98c2d50543e2e81137414bf8b8ef350b54590540c844693257942db1466cb1c9692d2ad1a5a942bd) (br 236 (k 6 10 0xff8bd24a4e8446caf8bcd446caf8ba044c972415032117e828a35a91a50b6c559466cb1c469222c942bd) (br 94 (k 3 3 0x2ac46ab4a1) (k 6 15 0xff24c37d171722e4c914498578df45d245a8ef5d0744f8b88a31e848d92622e2f35126284ad1168dad48d8ba041a655ab475214b5458b520d0540c845a91a899fe37a7158d3750b6c55926519b2c7)))))))))
(k 8 14 0x44c578a9c8c3c2a4b9365572d0c736ca9968932bd2d4a6fabf1269aafa12f5c88a7fc5e5a09b308e2655e8cb2ae42d30fa3090259461429224c8610733912529264e2049a888130a145b5cad4565490cb291f4812e5164f52d3b89ea52b9638716d9594a46154a343b869abf2922f1f3fd0f9787f2bd2d3fd1b43db626ac736d7ea10308499e9f49127aa10e6921be1f69261bc84dc8136cb261244a1216399c8650baa11f53218d85984c0a722feb33d5c8204ca3bc2c898652aea63db1c57a1f2b4d5b305))))))))))
(br 108
(br 86
(br 139 (k 7 13 0x44d2f28c518a35991b43a5e85a26c90df49cadb571b50d1f599263050724eb3858939be51ae626bf1464f92a0a3a5a87294dd1b2261e8a296ae67e13ebf4bc32a829544ca35988992b4b296bc85ed2ec2a0e9427a276f575821cd292e51b236a2a534183b4c699970f) (br 133 (k 7 14 0xcb32496a9624eab4a51b8fa72254872ac55a4ca517ec944ea619252d4ece326bab30ab4cea6296d343cab4a93743d0e0612e6a648a4c83b2469a0e34e97475f8bf324d32ccab89a5e0d352d4c5fa2697b26ce2ad55326babd055accc15f8b9899555052b2b) (br 135 (k 6 10 0x2aca99312371d55a831317ed317e4d6272b2a695a664d85faf5a72f0afaa77d645555055626a52a825faac9b97a54a9) (br 131 (k 5 6 0x32c2f636c926694a268dafc5ea5e4a92946d66d3) (k 6 15 0x519160e651afea606d2451696a123989723c9169a4ebd12f45a4e0f6388d6916992f5052eb32aa9d99669a5ea0a5556156bd2a4aaafa4ab4c54cb573132828f9925097e69a5b1b)))))
(br 94
(br 92
(k 7 13 0x12b0ab30cf228afc10b5295f17694f22a27928b4c4ba0e27f515e497a1731564f30f0933c9673710b2ad135f90707b2dd4a4995f176990b44e1e42e6f7d2264d51d879534ad4985d548589fb4e2e978974fd5905fd4e169fcc4f2348e21a5532d)
(br 56 (k 6 15 0x1a69f26c47abc85a2687a7e8aaac0e6651e44bcca39b4d5559936578d326e6e5391342d1b558ab29e1e9507755a2a144653692a2f90b4da0e53a1457a6e2be1e81) (br 44 (k 5 9 0x11325697a6cb330c1854ad30579952b26c579670744da62bc9726cc329e1e95) (br 38 (k 5 15 0x2fe0e2f9568b26c20a046982bd04c1554651e48159a6e5793653a1e1ed31283152cd5695) (br 32 (k 6 10 0x12e288daab29c23d56499a625d36a50975fab29788589aa4425594d5a587aaa9b992812166984da5c2b9ed560ca612043d9e4699563cd054a43d174dd4e95) (br 26 (k 5 10 0x30952429026b13c5d05298cbc548eabf0aba090a4a5553087260902584d295) (br 50 (k 7 14 0x236871a64bcbd131a61beb34592e44d1759d06539e44db0456551c8879b092489a62978ba51107478f62e86219c8f14a848967b3c98210b988526714ec130a541ecb0936971b55653a142ae2626283a2c3246f83a6c975f8ab26c42b0e5ea90306976164aaa9b96144d074ba1e81) (br 160 (k 6 15 0x6f4a5a9b2a939742cc7327da64197e4b9566f90a610c42563b936598e6d325cc2c117924f16ab862309e48aa6269) (k 5 9 0x2fc7726c859be4f98485304810ab23da69ba1e79093206169da6b55)))))))))
(br 82
(br 92
(br 130 (k 7 15 0x16645cab43b42cc9ecbaac645ec25fd0f5bf33531669f1179da6e95a9252d4996aea45cb34aedb0b2eb2f2a64f8b7c1e928fa36879495d56d85e243d8b34fa5e5d56d85e04a994941cf65253e979495b6177920e938a354e2e45e1e4f86525c852548185ce4526161030b8b93e5743e9034959a6b59) (k 7 15 0xdf0afd95538b9174ae1622e7b54c89cbc298fb0b509071427b6248bd4ca9a570bc3b4c958a18b9bf3718e548d35662e9aa5f0f029f65a5c5d531535258e525670b698639530b44e1e29f0b9bdf414689e16c2596a2ccab2a493e54836b0ac727ca9272ac953172b3494ae1642ca3a38639531346c50b3254c5d315667642e5f2d))
(br 74 (k 8 15 0x11b34ca34d46f9165195622e97a166544cab69acca9043cae229a6a9c5c95c2c9f65abc264439bc8116c279be795991353843acc9357c1fd674b5088737d4324ca39b849c2d1b28c97a8313559074b89f1ec95c2d1f46c3d9270744da624ccb46c1ed5653b4c97c4e1ec7045682c722a8f04f57461639e431e16656990601a8c283b4c9b85a1e51a26c74d52e11b4dea31726f5d041acaf35322e34d13aeaa76116149e2f4122687cd53f10bb0cae0ac1) (br 80 (k 6 12 0x8ba0e8da2624c8745c4597489b7d8eb30499b48dcd48163aac559a6af03ca4c8321c9122e8b59885a0f055788155b2c2447f5992f578639233526ab357556c90d310e7f5993eb7) (br 44 (k 6 12 0x44c51aa41bc936390642c93c163694acc47a52b721e64a5aa4887a2685b1d1b4de823ba56c12046495e408972c689d8531504a72bd8e10ec71be27a2c912dc48936d332566126c920cb725d5265) (br 32 (k 6 12 0x8da2c6d26a369948b8cb46e6a0f2458eeab1448f304da2baa492e5252725e5a5244564b04fac70c745cca5ba042acaf4bcca107134bc7d6496ea9) (br 26 (k 4 8 0x608c349574a92049a85bd8552156a91499531) (br 50 (k 7 15 0x4dc2d2b1dd3f4a41363baac87b058e6d25a64a5237d072570b4a52f2c29c8a248a7e95c14dab32f22dcd320c65c3cdb1725a0af639662cc9260d85515e5294c4db9919218f131a717bc88ba44c1b0a633521624cab2dc8357d2d25ca0c3e262cac9157414dd2d25e7a08b64acd294c4b797aa442d565861e16626d825bd860a81) (k 6 13 0x44c31d1b3c84c90e4db1d1b6990620e94d754964accb082492d04b1e9252483188eeae896b1c8b36b04b708593f1b116439372923cc76492e5baa481))))))))
(br 66
(br 84 (k 6 13 0x11347d1b4dd0f2fc1931b8baba5055f237614ce7e58657151499f9b4156bf89a369b8c78593f22c85c6e1f3102571b37d3fa0aaac32364fa8c9b5f867115a0ab31b648a0b0c934be1f07) (br 100 (k 4 11 0x28409761a6ac72048b1ed42a313e45adcab) (br 76 (k 5 8 0x61936a117e3ea8c9fa624f8a142c7b6392eab1a6a722e4fa62b7) (k 8 15 0x31c3d90e8da8cab13141d8e2ac5d1bc751ecda10763a8ca71ecb2a111f32d4e61a04b70368be4ba858f3510e32cc706d31e6ac3508a14784dd46b9408a12048f22d6e4987b4554f1714e2dd355fa7c498f6408989be369951b21e9fc1436cad155589aa1ca329c43a162bafcc70bf6194e6f05ca373526b17618b9659ec1392ecd4f68aaac53a7c55a05429517e2dd3e658c30f6a329c2fcf632a2aab32d2a91))))
(br 58
(br 74 (k 7 14 0x27d13398c342cf630d0b49a848b26c236c32657e698a163a8ccb0a322d7e0c30b27da653c85a832b093a0c1c619324f926bf4dcd350acc34c93afd32af20e21c9f24d550876390249e37054dc9b97e97039c2d0e3d93ed35990746c31da717518932fc9757a1ec10bf599366f83f946af916aa9bebf20c971bf0f618c34c863986a120d26a9) (br 96 (k 3 5 0x1322c8c940acca3) (k 7 15 0x4d8deb3398ee63aba0e651accb740a842dc8b204a326c871bc4d90e40a848359826d7e638de41d055552c4d90ec943e0e2932d22c6193f3f4b96121ea15e55522f4121e4baaaaed662aa904892f495994207b25cb363d2473518b35b85192eb32dd022fc9b41d0f25d5299)))
(br 54
(br 74 (k 7 14 0x32c9330c6995e33ae42cd7e4da6e5ca1e57b04879569907b19c499757e24d35175a64d61e9b883a6f7d4e532a10932e8c3284c1266fb9109ca85321cb72182b32a434d375088499be9944a4c10e469266fa791563d93e49847d0b639278d8c79bacca116687a7eab2bd3210e379264253210accaf6092f05) (k 7 15 0xe684e452d18e93a3696a127925d66992049f1864093eb91324ba3a5265aa90bf4996e0a81c47b4757e9ea269309b24c7f5993eb716849acc59b4cc32dd3240a842b2c74dd1b18e3ca6e4b9bc638f293598bf1323dc4d1b32cc35096e284b74092305))
(br 50
(br 74 (br 154 (k 6 14 0x186b31ec1ec723f902974c5425388b1cd3254881264bf60c4c46cd3988c34cc9b32d2e29caf60c3c504832fcd3598f6264b92bd8317) (br 149 (k 6 10 0x265472044bd295f9a69ba1e166558f7bda09744c90258529504bbad16b297a14fd47b0af28483da7fbd266822058305) (k 7 15 0x13b4bd411562aeb3052b297a77a10f6439576b1862b90e558544cdf497a0a81237471424c9744153734cdf0ba40926a15988da26b31ed3210e3d95961afa40accaf60d4c2cc97a9aa42cd4189a6e99a5e93a3e8d9be879533f15150566618871ec6f20459a65414dd8230c931757e878d30e6499a6c732ca3902c31a6a750839a73050ce948baa8a857220493578bf43d5317))) (k 6 11 0x9248879bc94e5ba64b908b509364c9226092e81011687e160aa709359a5d7220522649646189b2646f22e83102a15984c8c741d04a15550f83a2a4ba3aa9))
(br 46
(br 74 (br 130 (k 6 14 0x17eb30815997e57c1c7b16683a449730abe88128c51a84ab2bc97b09495f56d4f49ed77122cc97c0af22ad7730d0b9c8b325c61acae42832b53cbf598bf30e0e99) (k 7 15 0x5990b2e51b619564c90b49893c385cc4d174a450c2efabf0a718cab24d424c852d311525d0750c3c25d4337049afcd343d37509339108da7ec35fa1e6589ea5cb34c5155592622a339063e8ee8712b619bc2fe0e2f966930bf8d8c324ccb479ec59a628aaad424f5d94c53341)) (k 7 12 0x8f1663da9c1e4b2288ee96a5c31c599263da2c97a4a84272a182a1e4ba0440b241cc5750a440e6519234926ea4d756640885a92c74dc8f2052e9912d6145b1bca1598a16150f8393f4b52e2048f25c6a5062aa9))
(br 42
(k 7 14 0xa704f94f05a488a1bd02b9304073cc893495993e40a645984fadca20aa3a4c87328d028aa844fd5359c812658e2fd660e663972d34dc0849950afd0f8b8b30871cc1c59a0e810e69394954502bea645260e9f87b0e421599619eaaabc8811a672b927ea58a7206c229c212668284b060a1bcaaa0ab92644398655d1c067b0a7aa4ae4c182a048a205311a687b0416687d260ab910217f1744d6698a866a95)
(br 38
(k 7 10 0x452051525240a449492dc2a2aa9284408d4614354fd15548b228503951025245996e815083f92349114814cc142ae8a948991327916469be90218279183412296b5f55951c0f6cb2ad42810c21655942502c1828b34c66a95)
(br 34
(br 92 (k 6 15 0x4bb4d0f1a69ba1e9523a87a17551444f8d325c9f0f44a8c4fa20892288c220c85a5cab40895348a327ca7388970ae35ab2aeaaa9eb12bca54f305) (br 56 (k 5 8 0x29d9237a44616b284a9240a64829a643c1bec2409a70560882a7c6f1ecaca12a3a64f295) (br 44 (k 4 13 0x25d794254151d351be0a69a1e952a4c9) (br 74 (k 5 12 0x34d054f8de3d9e4514f2a3a6a99244665327d01ec97b08df0543d4960a0469132618d2a9) (k 6 15 0xb729d9240a441258e6090b43e6e082bca1296e6449c283992eb327e9240a64264870cc810f45b598de419415543583a1e204c74b9134b70a5062aa9)))))
(br 74 (br 154 (k 6 13 0x25caaa0a5f6826124482899a36bf236879dd2b50982710b94c4a7509525798243e9e415375067a306564d964a0a0a69) (br 130 (k 7 12 0x4bd843518e79122591227d071598fa8107dc287a20ab2308791f46140ae42d7615f547388825ad7d51cb2184791ed722116183a7e4b9a42be0e3d829081d08f566991661c47b3c9463087b185721bd0929c614089f1ec87504611086120532c1) (k 7 15 0x1293888228493304993cafc24d42d327e54a2f0f5548b8b3305263068eacd0429c8ba52a0a84724c87b2ac992090b17e571bc5f9a69f2ac8ba1e55a76993092213ed325d375550f07a0e5070aa846162e993889ba85410c369a1f071823d26cb23490f40df42fc9b1e95345c49cfcf20e43d26cb21269b8dea1388714c8d243d03ad))) (br 130 (br 76 (k 4 8 0x1371465396e1cc9128c970931b59d245996e81) (k 6 15 0x14763a37491591887227cd207b45a8cc74fca727e9f14e4f926b325e92b913f25c419664b8de39c2841a8c9f25c792896431d1d598a32cd3f25d725ba04c911ba48b32059291)) (br 138 (k 4 8 0xa08d24b942a921e815742d) (k 7 15 0x13296992508b2824c12e46b491426086a31164226c1244a1648c745e1e811660d52e83aa4c2992509825246a2c9520504bd955243d5540e543095d35aa1189821a859b25022c8b428d02ae8555411892e6097365142816145923b5d128b341d520de879422cc6a4baa4949134be1eaaa072a15)))))))))))))))
(br 83
(br 137
(br 86 (k 5 11 0xd32f43aaa29e83db248d2d46f43d036112145a2e4f9525eae4519be36d2e37a1eff2623d94aab) (br 158 (br 127 (k 5 9 0x28cdf0aa35b0a3d92e2935f4be7f2d27e32dbf050df5992eada2b41) (br 160 (k 4 6 0x1828acbcdf2ee8ad84ab) (k 7 15 0xf24ca958e6196e5a84ca55824fca330573050a3d2ec21f48d29697cec5ad474ee96c3c7ca1638a5234b537ca35cb24528a16493b5aaac5cac247ccb82b4c12e6f9f46529592399615a9a6414d35c84fb4d575f05ace50918371484a925e82d24a1638c71cd0b194a94eec25c53f0fa508d22e8695a91b49484a95c949485572d))) (br 149 (k 6 10 0x4d51d2b6d09be5470abb8f64154160c2c63a96558b52f582276659827d45c9352d1c9da5e87a9715) (br 41 (k 6 9 0x22ac718f272f22953fb2aa28aae48d3fc5c9462e6a225c7b0b91ca96ca294c11ecea42d5d36e2b61) (k 7 15 0x52d272acff296698b92dcc93060b470c30d58e9391a7fc7c4ee96879b71510b5064e2f72a2f5725185de773f16652ccc8b9b6a4c2c2d4a30e264a5e7e506ee52d1eca1920955d2f6aa87a5ab965432a34a3a88bd2d5312947b3046d94742d339391a653a8bd27e1b6972968f6528e7528e96d446f9ff0b1783297b4142d5d36e2b61)))))
(br 135 (k 6 11 0x45424cb7a5a8699a0acb28c8aa52456564ae66c31495e8b529493972c18b84ad0cc358c32986b1d858e4555b416570b09528d05958953053f8b92947c52a2a60c2d8ed3) (br 127 (k 6 8 0x31ca30a33060a8bcac5192e50d6363b6c49a5aa1895d0d836f8a0a94c1456c69bc2ca492d4dd3d598c128e564251528db733) (br 111 (k 6 9 0x1059da66cb24259b4c5257a4f4b9908a95255d1364855d4567b4306352a63636395f45469d6e570b) (br 143 (k 7 15 0x20a60897305369eb1c60aa4b31726ad2726c9692dc5cf58f2115e03cd952fa5a9425521a5b04a5c54a5acc59d8ca395a82ceda61828ab4d8630424c9b18d6363a94af10a608bed3069cf54fa595eb385c5d33) (br 133 (br 105 (k 7 15 0x96a9697a6e51d2f52c56ebb3717c49a5d1558e7a4e425d15a3cf54b14f2e1835d526c2c7272575823052f2f9674dd2f2bf2657d4f25e8bad92f8acacd7ac64bcafc98c9a5ed7b1c3222c4e4bd3b52cbe31c9532d8317067132a5174c95091753d962728aa955eb3) (k 7 15 0x2cc598b34de4e4c4b399ad43c8d6909275a92182b043592a5e9662d5374a48f6d882abe93ae54b5f64297166498b94a537a18db45d2b29295acf2636c59b0649cac96c870e1679326f8320ef6121afb252d256accde66324b55552db1abc32c53132598a63291e3053e57a4d2bc9936212974b44ae5e3facd1512a5eb0455ecd8628296a968bcf45595e9b25aaaa82c9cad2fa182bd2631a9531306c6c7)) (k 7 12 0x22ca3129c9ac6af49c94a8e31caf5296628cb33262adb0a39b9272bca364a5a28c3c992b350e0acb1663d8b31f4ad6489f9833d96a0ac314b2e54a52e5214b4b54547b5894b2d2d608cb2be2a22a65a5b4b598c14fd152cec64152f25ac11825f14b9eaccb295e65c56563053f2c2a297259cf4639729bc5676d3)))))))
(br 133
(br 53
(br 92
(k 8 15 0xaf45c9331c2a4af5e8732263d92777616424f98e9708b698b0a7ac74b9525a88b2d4112a51a2a4b54de5219649b1d2b2a61e126c72d6eea509529499699162f4934b9521323d9dd6a264791c4951b4bd57acc4f457d4d8e25aa92ce925252d4ee562765295eb55f4aca929ecb50590b045998e4ec69d274217d414c3490ee5fa439dbc896aaa5ac8487aaa96d26a22fa87d255394cc432c5ad953b8b9555f53b4f45ed2e422d4c94dd0f4ee5715)
(br 74
(k 7 13 0xe529424638a92d58659852b4d555057a60d2425d33a4abc60a123493743d525e95543d05a4b2c2949930446ab452df5a611a93aa684a7b4b5a85eb4cc72a4bcaa2b5aa949292c745e0a1a7179ba1f1f11310d8e599325697a6189ed2d6a2d6aa2cc8324e6e3060b3b)
(br 86 (k 8 13 0x1524f9b65a8935f95b614df2bd7a11acaaa6bd69a5ca088b49ca99585faa4814f527908cb29e931932d282d0d25b64b4658754ba3657b2449b4d7ac10bfa0abea58c336d6a8295622c9ca52bd69c1c4a5275e8932655e0b29ca52bd265a6a51963fc8b204a9908594a4a95e8af2d4c32f4cb6dcc4339264597e8292e26ecb2f6369386f1263ba5c1fafd520ce4bcec3ba4e40c7c310fd6a236c9414b523694afd5e0cb2f4c22c8a28d15e992942adfe5e94a9122da6b3) (br 62 (k 7 15 0x1668aa6c8aa7c9718e1cc9722c6732d6632e0e8aaa45999669a446d97e559262d4bf0f2505338daa60e2d4bf288a927cbe2aeb627cf634c8f98e699347732c9359b2427c9b6397e26c832d9263f8792a50a458c74b83d9dc3c89254a156a0f2c72cda6a514a25c39acd5261a64196b322c45afc870de43a5d52489261a4934c93b47c8f92eb324d365a89b32c36a424ca4d4ac1) (br 44 (k 7 12 0x23e6591557b24d30a9325964db046399269861d054b4de769692120f178fad44b5524c9a652a345a85ac55075492e8526e2ce964692e4e48d18551969a6bd0af6484dad58e618a51d46d608af26d7a71) (br 38 (k 6 13 0x11669accab1363d8ea5594923d5d2ad1ab505d5a9929111b2ac8f5aa64810c1455074c5525585593248c85852a56a651b44a46d594c15491a408948ba90a44790d28d204e2bd0da3d992988e285) (br 32 (br 56 (k 5 10 0x1d51510a419a6a530c6397a69a4c5aa5c99069265093aa2a94abc294b5639295e932ab) (k 6 15 0x17e98a0e8aaa479204af32423552c126475063a2f3b47cb2a7b2d548a932cc13694b4b642408a93257aa521430d526d97a18902b5)) (br 26 (k 6 11 0x2f57145d21152648a920521528815a9514a5095ee444b5526494a2a4a52057a42d84a8a2a94cc4469022bc4515582488da3a8b52450a525391a7295e85e9845e927291d54a71) (k 8 15 0x2f54a2d4c14092246b25591654a515acae290aa4994242a4949523ca957a09755936bd2a50a26ea0a7b65578c12528498234af70232490a94bd215964dd514a4bd2faaaa0b21153178fde44ec18cb552648638936dace95aa414d5228922609b482a054a304510c1b28ea94aa48d2057a2a4913250b612420f3790c2a94a57a2731f4ed2d638c7214bdb392d6dcc45992e4c9562928ba4240c7d2d1b6409a41e8ea94a2aaf5a8da079638ce4892e69932930daaf5284bad40e88a908da40a9491428a52d469524c90a550592248f2610f23499315149648d27514bbf94ba991b295e9c432d529493234992132352c948c84811318fa5aa95a8611a4751e423441a5cea30acaa92057a152af47c54b2c54a565b20464a724ae52bd5283d88628a624b8af59a2ab53046d08a3aaf434d275e91557a94e229)))))))))
(br 58
(br 138
(k 7 12 0x254a10fa5097eb896a27717a0a42a9196698bf1e49517ec7ae93752db62845f8f26d92abd1b6af32e2e34cd591acacde57291a65f8c72fd520ef3b2bc855ad64244a95a890d1d1b528bf56571504e250542c9)
(br 131
(br 130 (k 6 11 0x164952b4a117e618a163b52991426d4654cde4c1292691326196a60b527912a38951528699be592655b5914b51ea254491a4a42c9) (br 165 (k 6 11 0x2b449acc4990a31e3ebf18e6fa8423ebf32636b790254cb344d8e47ad4509925696a2fa64a8566d3192348f231ef2bd) (k 8 15 0x544af05e9429322cb3639be152af2f5650b38da4f49a0afc2a44863663d2529a0ad423e4e5252f4ed8e6f85f8f31b2263c97b570fb2124351a0b2489a56a7a5ea39495668a236bd5c54912ec09bf21a096f58cbd293454875e484b8aaeb1a8a90d074a515210df90d07364a54f4bcacd145ea4341c892b53d454cf0e1424ad052951533beb4ca895a0e2c48ca7fad440aba4aa8532143bdbc8b5348508a3796a4f25455d4859229257af2c72054554ab355)))
(br 152
(k 7 14 0xc1142bf0bf6096a57abab30bf574ad5493721f5d948a9544af30692bd04d9824194256aa4a9ca57a52c27c3d55416921538d5455996887a5aa930596db152285364a8b8a6cca25465d484da262656649a84286524c9c45497ab39957e2fda92545ea3f79564aeca6c2c70c746c639ff5f5faaa2b2bf2b65a12a60b1e0b21)
(br 187
(br 96 (k 6 14 0x15311a3494a4c95225e923ccb4968f2a7d2c2cca53e8e2236aea6ea5b6c2da971356b2496a969bad44a94a5a86156c1424d5224cc34ba96b7c3c9695e59a3e25d26bf) (br 89 (k 6 11 0xa2cb417aff5165a9bccd4b26ea5a0b1b14a1cc97575925e97eaf2aa236a911c731369796a0a4f52b9b97b22d7e28696c7) (k 7 15 0x3991689ad4ad16a2f58f2fd5a4a8c707cbf508a9254285923ca12a4af41f5925f9872116a54b1ca22a4952a6948c2bd1525edec2a58e30a7b49236a9b2a9ec877a0cb3e92aa92bc6a970bd2fcc732d2e2a4bf6197c15e97509521969730d5a6d13758cc615f433d85fa1e9ba969ba98549be9b298972be66898ad2544aaf51612e2ab1caf2a5262bd96a5)))
(br 96
(br 215 (k 7 14 0xbf0a95694a5ed84a988e8fd243506d22d5a410a9569345799659887a96db21d5a59242409324b51f4eccb549212054a1a56a7d1a65f8ad82a544a97a5a8bd52895579c421d0536cca1f4822552f4151336c34a274924f215686d90e89a42ad15e8f0b6268d2499f4959e93734d0f13bb0a7ab8a8290c16561a659cb51f2bc639fe4ba4d7f93) (br 222 (k 7 15 0x2f44397c4111c4c9669088a549027d134b08826520a9515a5fa56711795697e1b64392e69ab4bfb086947e921a89097aad2d49920820ab49a1a4991144b93243aa4813e882c24995252a4852b2fce393) (br 229 (k 7 14 0x5491f4151aca9133089521ea693ab434d5a531618bae217a54d8597a98bfd85b6909941531f4bcfa478db4855a4acf49ba5a93a6657a1f2b15e8f86924d1fa4afc5f94a5a8a52bcca4aef21f4821f49a1953d4acb22fd054a8b30d2bf4ace230e34a3e82a35951164798454abb531a73d24284ab29ec9d5b5b) (br 236 (k 6 9 0x294a91214ba962fd52ad2dec090f54a96651a65fa0a95196548414ad0f4a8af2557e2ccbf2a4b53e873604a49b690d2c2c92a5e869a4a42971b64392a87a6e5faa55b93) (br 201 (br 95 (k 4 5 0x2932d16669c7c998951c566af095639fe93) (br 86 (k 5 15 0x16dafb362db0e3786f46a965aa1edb0a4a5e5a5aa1e8744c425a646a5464af234a1305) (k 5 10 0x1054a8e32b14c52952579456d88141656650d32341a52e4692247ad4a93e8af2a52b3d))) (k 7 13 0x5faa49925aa52d44b91e4895e529941957e95de44c94a3e9043e93457952659662a4b32d4fa591a647d7e82a54234815797a5a859529c4a8a824f551ac921326f227b2184839a4f53a48db349616565236c872550f2fd52ad))))))
(br 82 (k 6 12 0x508ee65b1c8b24450996d314993abaaf2a426d5311e9344d7e284cb59859a648b57863aa69b20d132cc3e90a8b5a890b25594a5be16ac722c30acc54e52bd485a61265d0ca9932c95215535b) (br 75 (k 7 13 0xa124cb52f49515e54ab43e9265797a569247107d1c4ad2877a36a6436cca5e8af568eecb0af5086fa857a235594f47d25446d0922cfa4a9744937c99548a934ccb254a990e4aaf55d1ff2106523d5edb568a0a84638c921cbf27ac3909025497a5118e32642284831949937d52408a15eef56b5b) (br 54 (k 4 8 0x284ad31c254912bcd35097a2a55ab3) (k 7 15 0x2d41456a711f4bd25457a84ad0d45a97a2bcd3568a94a84ab4d3322d2724e39abcc715a4aaa4a22bc9519633aa457af46a0952655227c6d3319c4997a8b0b58da669124e25483398cb25552af16a5492621c9924c815092ac715a508991e52ad3de8bd2546995ead049aa5162a473578ad255a62558e510ad2849569a6645a4e1cd5e638a1254ad32d53bd1525e8d75eb3)))))))))
(br 48
(br 73 (br 84 (k 5 9 0x97529945d1346d234195b690ab45c9162b61e95) (br 111 (k 5 8 0x31c950ee2c92abd27c9b1292157e4a8bf9088f4a62ead04a9954a5e95aab) (k 7 15 0x117052fd331024597a4c9730f0551e54a2946d2547d6085f992a55e852983054dd5514ac943c428f660a65721324aafd661663e8caa52f556c70b9324851b481234c12f460a64ab2cd8e972441952b4844aafc6d07b5ca2d4a17ec71dd2e4ac3dafd7a212bf52d174ac4a91f211174591f05568ad106bf4f8c7296bd26556d3))) (br 89 (k 6 12 0xad1a634cc91f89b254a5638c7b88648fe428bc7c8d894abaa5424c9175a64b8c960af47712a13ed32055a5498ecb) (br 77 (k 5 9 0x5e882a51f4ad17a658c16497e4ba0f3317a7313283) (br 101 (k 2 3 0xa92e4ad) (k 6 15 0x2fcc704291aa524499254775f852b1d164783d992bd264a54b852a54772b53ed31164792e830bf5a8bd2a58e31d3edb)))))
(br 43
(br 63 (br 138 (k 6 11 0xb334c21d135092a4ad215c890ae772bd26ecb2a2555479ca1ea583ec5d67486829bd945297250e0452d555aa5669a6f3b) (br 96 (k 6 13 0x34d3743c8f94a36cb63497a1b66194cb356d13158334b09f5d0fa4152a7307d2f4a52b59221cdb8797ea906514d4f41cadb2907d08ad53d076849a324b5173054de7b27) (br 152 (k 6 10 0xc71424c94ad32b45a95a26da920b072b6f24d0af2d57a51d1b52d8e296c7b3959ae8af34cb5416426dd4452ea6acace52d4143cd3a498e52db729) (k 8 15 0x18cd344ca58e64b5375494b4585ead64e23633ad66649d1b4cd5e234b52549b2fd8e285a6b30b534f0aad89322cb3bb8d327c19d263d9166db1c639225a917772ccafa89362b45495e939be698df5ce1469aba6dd6c6395e6fdde7a13ca911f53d67a5a1e9be1469a36bf952479bf5b21e9bdde52a50bf8d89b192b327c4f97e65ae4bd166b563a66266b518e56c151622d22324bf276658c92fe833d1538d91699ca55241463afc8b2d5be126bd22ccb2b2458a122cbd49b1c52acda707)))) (br 105 (k 4 8 0x14a5594257b1c63a2e95a2c9f1095fa42bd) (br 111 (k 6 12 0xcaa09fe489533d17e5695d2b5795e9523917f29192828c92f48b4cd565fc1c579ec414bfbcaa294cc463a4315) (k 7 15 0x127142829568b17252cdb54c3c64a0a12a3990b6d664bd1ee3e2aca3a4e6fb791f30d5350d2b879054f90f7f83d17a575071ecb34c4f22dce5152157ec714a338f6598bf2ad328489ed0c7b379052ad0f1ed16af))))
(br 38
(br 73 (k 6 14 0xad1a64f95622c915e85f91aa127cc3252bd638bd5786195f410f2c954c1c5e92a548fa4f543150db44d215ecc42f55e1862e8fa46a84c963acc4a902489322c895598da5497a25505568fac1) (br 96 (k 6 15 0x17e5ea346d1e48123c9126c48ad42fe52aca12a493254a5439a4ebca2a9e952592268297ead12236902569c44a91e489364c96a7d) (k 7 14 0x32cc71966f98e7334d1317a194509ccff5a88d30c8720552186a91c48111aa13258e1bc5d69acc49d474cc63d7d7e2fd5f648a937c8d91eb5a58bf32c8b37e822fd5e2b4992bda611eb50995a992c782c1c11ac730d6a27caf26d7a4a55256cc4214af5a97e658952a57a234851c5924a5393254315)))
(br 33
(br 73
(br 158
(br 74 (k 4 7 0xd322cdf50a945497460916a59a6579bf05) (br 86 (k 3 6 0xbf2e482b04df2a4d3) (k 6 15 0x3ec157220ab94c855508a119d9240b1c9111e409724fa0ac137caf2a431d72509226f864973212a54a650a5639226f95e609526d)))
(br 138 (k 4 8 0x116619be3e92d271527715590a56b9) (br 148 (k 5 10 0x15d2a41923ca82bd31dbebf292a9a1f590bd4dea659a2eaed2c14c7da98eedb) (br 168 (k 7 14 0x2cca5c1d3115b4c57a2fcaf2f495639662b49560d4c1e54a64982508245292260953568824c4ca31c6d34d421f1be2f4c1a98d4529925e8df2449734d4256e545f8bd30c9b2cd8e489a6771396389557982b9) (br 198 (k 4 10 0x59ab4c12a4850a48b2a52e4a92558e6998239) (br 28 (br 208 (k 5 12 0x2f425a7d1954a5092a5e972c72442f4955093e5295adf172c1) (k 7 15 0xf58e489526fa946f9526d1ec2a4ee5cddc63c1cb33042ad4a649725e8c9548b9284a919d092f4ad2152e488ad294a5ddd5b6f864d4c77242b9698a92b4b960de4639be608aaafc4fb4d414b6425052d8986d304852b60a2f4a9305b7b5)) (k 5 11 0x4f956c7284df06269ab4c12a46d0da2046d8396660af485)))))))
(br 138 (k 5 10 0xc92fcd357d0f1932714a428fa50e542fc95564af4ee2e958bf34d4b90ae49ba973d) (br 158 (k 6 12 0x43a0ea92849f2cc3c94254a54265525c857c152ac120a509b4548bf90ab452d058392e1026916caf608675990725cb315ec1d690725c57accbab51b636cb3508a18f8ee1ec8f0ad272a55ea5) (br 148 (br 59 (k 2 2 0x36cbf) (k 6 15 0x3053141c282a5af450d25574ed1f2bd4a6490f1a4af6dab35314a56e544de2e174bf43cc9a4a56b9)) (k 8 15 0x13634d2f5b17c6d15e69936659b7070bf5496a5795a5eb045697ab30ad839665298249c56e54a4ae553ad890ced2d4e5378f8bf2b46490f5ea3e3490b5326e6f8bd63c9c2d462567029095260ae43494a4f9def2142a521487af447ea65cad45fa0aad16a528a53e8822c8e22d4bd5095a4ed054b5495cd976a17a90a2e5993ed312a5eb1c56b04a9a0e5c95ab5d08e442541ab8a52cd3141d852b6928f99614254966609f4451415a9944f95259ab4851a659a96cb8d20e9894a3fc57a2c8326c5f98257b6c33acea62f4b3304a51a8992b49f4c46d41cb3294ee1f4a52b72a65460a0f6510264c74bd2cc59a957215a4b116399066d967531665298e7718e305863d9064599659ae47351)))))
(br 28
(br 73
(br 96 (k 4 6 0x1e4992046d0e669a1e5fa54bd) (br 111 (k 6 13 0x2457e3ca264aa2abd1f4194a16392a2fd0f4b549325295ea940caa5204952158e6484b9957aab27c4292aa90bf44c955e93e2062ead) (br 105 (k 5 12 0x9712a2157245a94cb324c32aca5a849f2b445a1261a42bd) (k 7 15 0x3248a94b0f1428a8f648471285491654a454735c9520fa208e2548b2a536879294a8ae4a94252a0bf3e996478b2a50bf52ae4952a50a57494cc55b4546d41c37424c35eb1c1c4595292d5c9425ea122e4ad54a5c91))))
(br 89 (k 5 9 0xa91b469a54ad0a56999219d8e54a8450992548da56b2c54d7f2e5a660af477) (br 97 (k 4 8 0x10aa9324c12f49f1822f62ab5182ad) (br 101 (k 4 7 0x17a6da84c912aa9304ad) (br 109 (k 4 5 0x8dafc3190589b1c63a7cc1) (br 65 (k 2 2 0x27c97) (k 6 15 0x22c99254a9045438da3b95a4a9224c8991b4c145afc34cc61f9fe8f18215ad398a0e9f242971a64b8d3639ec4b93e73)))))))
(br 23
(br 73 (k 8 15 0x18e4f9b654a5c5c9425597a569be57c1c54acc5e9fec114a9886d2cca52147363842996c74b922172994248b5789741d31295be52d5d60d442bc5f95ec732c45a4eb92baa9528db4852e1fec72bd33598a5a82c717240d85454dd8215e999bf2d1be63b24a9d2d37bb85fd2cc934ca5a4f41182569725594ba9c160f3d087d4d8e2fd7a152a517ec141cb38b93d3244a8d2bfa4a564f4776dca4324bf8b93944d7a44e562fcc9908951f5b715) (br 138 (k 5 9 0x52da689986c717e9ea272b07759987172aaa09925fa9721196db) (br 148 (k 5 8 0xacb4cdb266bf12e6096736e630f1a66191b5998298d04a98db50a762d8d34b12b45da64da6737) (br 158 (k 6 12 0x2d4ad5994a2d4a560cb44cebe61b2460ab645e0e3ff0ed320e41d5b508db2d8d34b0ad56c57c1c59ddec252cd325cb356ea6186b336e37050ad8392e46cc73fd663fd4a60d0537) (k 7 15 0x34c2a8f269a5c3d8e6659b707136658fa568ceb30b96194b49d079994b599a6c109ba42a5ae5594e5092652a5554b4b541898c38286f0de7b324c32cd7e6d8970af30cb5638815e9b731172649966dc1c6992e6395eb30b94b85ba5b044b51)))))
(br 18
(br 73
(br 138 (k 4 10 0x192408ca509728d1b47d08b549829512abd) (br 158 (k 6 12 0x4ba84b32acaf0b36395eb90971ed8e992a44c9b412eb33e8da54b0425d82699be54ab452e0e5998295) (br 148 (k 5 9 0xbaaf4c76fb22bf0972cea655cd3ae8c137cd38bd2c4ad64db) (br 188 (k 6 11 0x15a5e8a22f8da54d6c4e54b5058e2f4ad6f95f0715e569525eacc569525eb044849f36d2e368b9838a1416625998351) (br 198 (k 5 10 0x156712a4810a14086254a345991a54a6265174639be609f425d7298952852625998295) (br 208 (k 6 10 0xaf1425685c9957a9717a6d0a12558e2b5be578795ec1c5c9495ecc4264b92558eb30fa3695a5e92ac1) (k 7 15 0xaf5e98e4f9b69712e5f1b45695e5cc1c5097b3118eb33042f455b1c9f36ca94b85c97ac719234b7caf8385cb1ca9598a91724799254902ad1b45c9f4bd60d949095222eb92844baf43515a5c9445797c6d2a6b6132ad15eb92f4a98384c972c72a56625ca960a63b5)))))))
(br 138 (k 5 11 0x4295eb53045490ab91b48d1825c9f48ba8457996234c32067622a542fd422c9b62e52abd) (br 158 (k 6 13 0x69acd424f92e8d3242e4fa57a6464a6ea0aa42a4b93eb048392e599822ccc10aa0a1f51ab512b828825490e30cb35f88190ab42ccc1699495f9494ee961828da088a95) (br 148 (k 5 9 0x698d265ab2870bb4b1864adfe3790295096618de64afca08c187a96db) (br 188 (k 6 11 0x899862bca22f8db5b15a5cab27f9926dc1c5268eb5ab27f9b7310ce56acca495ec109b25eb651c6f564ff324db8393330cd36093352c7fcdd6765) (br 198 (k 5 9 0x256a09ec5f25c5ca4256cc456acc34b02a5b044b8ff324db838b5234a92b56652ca0aa58365) (k 8 15 0x2a669a2661d6c2a690e55495e9b7310d35a8c95f95e32d730715a6992e6395eb30db16c692f52e52696c10d344c61a2669a5eb60fa33ad4b91b4bd234ad2a566234549724796a4d9327d17ead2f5820d3af953a5aab392aaa8a8f2b0c689ced332274183d945487334d13186899a697ad850ad46d234ad2f4408bab92a5664b53752541545824154112164a723c9325cd960e2d51d19663b511330eb644c631ccd34ce0e1f46716a369c4ad5987d2f4ad60869a5c5095a5257a6dcc45fa26aa933a5a0b0712a254bd658ce56acc254b94bb02a5b06a3a1)))))))
(br 13
(br 138 (k 5 8 0x32469a2661b1c2fd5eb2a77170bf9ba1f2b1a65fa972117a6595edb) (br 148 (k 5 8 0x1666998665a1c4b9339b952a58c14c682950c7699369996661afc8da663061e56e96db) (br 178 (k 5 11 0x41513182bf36c1ec9bebd8259893a2f2d2934157d3752eb64b50552d37bb94b5060f3d) (k 7 15 0x11310459c144ca544596661afc2c92adb1b64d8d7d2d272bd5d2a4cb608f64b8c92e4ab9378da4f855056620c972fd9b61cd32c6abd055f106a9cdd4bad8d2a726f9425f92f2d2ae8d9bf052374b4deee0cb2cd93412fc8f95ed318e5c9278dc14459a66dd2e0f3d))))
(br 8
(br 73
(br 148 (k 4 7 0x55942950972e54a2f4b34acca4aafc6395edb) (br 178 (k 5 7 0x16660afc59c4d0536c4c9526097230455568b92a54b3d) (br 188 (k 5 12 0x26eaaa82c8afca0d2d592831316705484db17e6999225c912a4d33066e3060a306833d) (br 198 (k 5 9 0x284ad292a5304a5ae4234aa154fa2e4b34a8b95292260cf4a9) (br 208 (k 6 15 0x44c7d2b5915d54b5645e904a4c152136c95304aaa9689a42b9109294b93258e489071b497295a66f8952e5833d) (k 7 12 0x6398313183051425697a2f57260afc579be60a5457b6c4c9724a8df1455a368ad4b89932c593244aa42b9528848b25c992c725c91598ad254b96089554cf4575492f57e908b3829b62945d4b5952930520a69dc4a4d067bb5))))))
(br 148 (k 5 13 0x18e3fc5d2f4a52857d69a962f5174ae1ea0a542946f69a664196661afc30e1ea0a96db) (br 138 (k 5 7 0x1a4492845fa6290aa55914a3897e50b242562e89a5632642b9) (br 178 (k 5 8 0x11310459afd050b2db0ca368b24846d2a5722cca12649f3e8bf5694b3d) (k 8 15 0x43d3750496a831312b5952c278824ac842956661c14379063d97a5299259986bf142608b2304fadb19630c54b6cd34b8b512ab92a566414d30d29dd2c6495b4183905655415258216a64972a12bd4b3d0a550626828b35f9b65c59530ab8a925cc14c4cb5370b24cd067bb52961a65a1ec8330cb35f92d9089ba96aa96ab92652a829b61b6c92fc2651a22992528ba28696d30b55095b2d2365cc142e56665cde7ba13321a459256922b67236d928489552c4aafd215c865154a52b4952d48dafc8398252b2237f0e41ee2d30a5508b634b2b4b2725cc142569264d067b8d2622e4dea3ab27f94a648956d8c92fc5994a60c142a5422d8d34b11f59997375067b79)))))
(br 138
(br 73 (k 5 8 0x15264af47d2b22e57e9e93ba5c5c9ea272b0c12f5a65f8bd64c84294ca14b0f4a8fadb) (br 144 (k 4 7 0x5ca9f5552d4110a5eb24bf) (k 6 15 0x192a1254438bd4a4c9575a634ca62fcc634ce6b8a2661b1c1878f5e85cafd594f70252d592feca4e6771712a4cd4730d7e9ea272b15e2bd6a5f8a51c592db)))
(br 170
(k 0 0 0x0)
(br 168
(k 7 11 0x2fcdb30f5b47c37d915fab26da4cb397eaca3e36d27372925255336d2624c60ab717263538fd2c56cc15ed046497e25d812b73937e5a47d4f46e0a2feaed4d174ae6e2a74926f2d2d71fa592128495a0899c1ca4a429726e31d2e999a7391a664a0b5d141639a657ec29bd2c63b7d273d)
(br 178
(br 158 (br 63 (br 86 (k 3 5 0x1428741441166bf) (k 6 15 0xc118235132609544508a40a4230552651326092d5c9b43d92e6087759ad49b9a6a5a8264ac240932a48521a8c12bc82264c9508934dcd32cd72a5)) (k 5 10 0xc12a4b91825515265132609b45670a082ab3fcb990a92548a1aea94609a66f952ad)) (k 5 8 0x14126f5922ea4aba24ea74b16660aee83852d752b52526bf30a6154b24d8252eb683b6d2f))
(br 188 (k 7 11 0x22ea4d2c4a8cb594ac329394aafc3bb6ca4941526ceac8bd55d1f5269612bc7b02bd2bcafd24afa729ba2f1f5f90f52db67f0ad2291f5f9562fd6a2e46fd4c59c6c6f92e5998293828c12cc5760e599835f6989cb1cb345d21236a2a534922e426a690c7e9624c65a3e49acc971576052665a3ec12368fdde6e12bbd14490a9465b02a4b06833d) (br 198 (k 7 12 0x2fca4a1e8bc7c31d17a58655f887d4c776da4c1747936c50d2d92285872bd7e2b6b8ce490a5cdf52da6142651ecad2d4a532ac1969bd294a494a28d6c94b0682272c49936142541828234a1a4afc52e0e4bab660b4c5854934d4ac9166489322a4ca6555a52561529832d15783989ad9834104ace589324c1b8a8284c15273d) (br 208 (k 8 13 0x6529265cb356dabaed2ca5e442cea68bdd48b96632d64578eedb2568da629ca669d9599b917a59375249cc5e3e7f1492857e195922570725d5b305a614a60b1c912bc974ccd39b84ca9290a94c92b4c196860b1cad23c59aaca4ae4c9cde0a23e52e9257afcb0a92209725095ac928aaea726fa6628493a5b4c5293e5696a328c096b495c5432d0c92b481b09615c9495c55d8dc14c989cd4d676393334c94b0656182d352d1b8bcdcff3d) (br 158 (br 63 (br 131 (k 6 12 0x2fc17ea96063646d2e6f92159eae93d04509968fa82d32729089dd86834b14b576a62e4c9306c245cdb2ce3705) (k 8 15 0x524952b4a12e4528fa4a942325965690557c9cb4d4bc28a5db5755c567ec8a1152952b4b5de87724c498a5579ec5fa5690ab75eb30772b493284cb59a5c505594a58546b2a4b51f2bd4a56499325095060a28257a95954177a18eb3a566da359529505d7b045ca36a986da434745d579696355e8254d179b8b0e1d75af9574b6975b152579224c9825295a294652b5924b54225a97304a54a56a5f9535151b4a69655d6352cdf15f1b8291b2baaccce6f77)) (k 7 13 0xbf6395e5c95d54a942958e6da429711a56847a94b93e9054ab043391f01cbf3fd8e2e55eb3182b197e2bd633060a45da648527a095d484b1d4d45a5c1c37e5aa5a6f7715e548c7244672bd662cd2e29455255056092d2fea7d2d37bb8d352e0fab15e6f9a660a0f33)) (k 7 12 0x15d2a44d95a328c72ccba4ad2c63a2ea4d6452d395e9668b92aaea92bf4ac1f6a62eb2a3bb6caba9234996505495f88398298d05b62be9b8f36721eafa6ebf564db2ceaba934bad898a8b4b43cabcdc172bfa59a664a1f492969bc5e3e7f))))))))))))))))))))
(br 73
(br 143
(br 137 (br 111 (k 4 5 0x43d0523a61a76c716e73) (k 6 15 0x10525d0f21e8aae4733fc2964b91a4fa94c1829156494b50d7e2ae8aafeaa54d173fe5a87b1c910ad649179693f54e1ea9)) (k 7 14 0x105a59929991d55490b2463967054b5be25a82b7ca5b04a5a0aa1b1e2e7fa1ecb21e4155f4b50fa1935999059db0c27aa5284ab6393e2fd7a12e9ccec56d2f5390a2a17e61214a585f6594ba1a773f0c718eb9a5ade32ce6c10b9a5a77158b8975bc4f5535162e2f68e8ed2d338381ae965faf50548477212558e6956f953414c730e1ed3))
(br 148 (br 131 (k 6 10 0x5046494631d2edb2ac648a32adb72b055b1c91186a32be56bf22ea39414548ae44b1a72a0cf656d34cc31db65196e559866585495a51982db958bf566670f) (br 127 (k 4 7 0xd31a71750458d8328db6999a70f) (br 149 (k 5 9 0x22cbf2bc1734b4f5828ab4c6595e1825267ec32ae9630d7e4fd1530ca919261a8caf305b70f) (br 153 (k 4 6 0x4fc5967e306a6a4b6d35) (k 7 15 0x34c3059237ca387864d2d371ecc1a984559624b034b2966fe2c52e3ac4daca5d8cafa1e32d829fd4da7172cc32d925f9a652d7f87b0c504c3649064fca52cd421823518e610fa568a6c4a8c7715753e7e27365526b652d835387b6d3b))))) (k 7 14 0x13f0bf6d9a659bfd2137d270d343ea632cb3bb93e618b37fc1cb28d24f8ff2ae6b132266fa0e93d1c64abe90a5a939fe69cec3053f4c61e95a4f1d0594bda5a7652e56d311a3493e61b2417b4b699866dafe2e17e31da7174dcdf28727a08acabe90b242fd8e9e93fb0d062644cd352d4314f52d962fe56578a32a5b6504c34ada7178789ecfcc7227211414eda659c5c6097a5fb6dff15)))
(br 138
(br 53
(k 6 13 0xd347c46d295aa6e4bceccb1528d11f648d21b6bd4ee52710711a5a632d1f87a544ed5232e527d22e7f91736cff27cb916a955e84a972bdc086dc5d0743d415790f65a3e52c948c31c593414de767f)
(br 48
(k 7 14 0x69cec8d22f1f152cb0f2c48c19491f4ed5234a5454a52349f48504d922bd6493b09b1dc8d2549f69906459666daf652711b69ba3634d4b325379d94b2fd37a39334dccb52d0f46e521a4cb214c72f487a27674868214b69a566daf42e5a6959b73b47e2e7f)
(br 43
(br 85 (k 0 0 0x0) (k 7 15 0xbf34ca3294c92e44d9225993e2fd2a5caf45049f2dcff8d85994669c5cb751e5699a26a12827fb2c6da665061eaf47c46d6a25739256b94a5a69bcec4862e97921a0847e2f610c38ba269fd05215488bacf4122e99a766dcdc65a774b18669c3e5252d555048bc3c16a60d7521388fa3cb4eb232c5ea52b893fa0a844d94657942b8a828f9c59275))
(br 38 (k 7 13 0x45d4111359cbda0a42a922e69a0ea0a36a58d336d3387ca45faaaa091787d6423552408a3504e25457150542c917e23663d644798f391a5295a89d863b0c872352a8fad442a5257a3ebf548912043c902952a57a4845493e8d204851c459649293fc8dc5c4f63689d05427f) (br 33 (k 7 12 0xd32cac0ae2acc6c2e545aa9395092164a6f3b23652d559da6f4721e9bca464a6e87bfc69a9631e262fc9d97b1720e6dcfe374117a5a94243d4b4dca09dc3516aa3656521a6486828796529ac8bf146b51292062e89a85522448f0f6a50a397ae2244f634a82712859275) (br 28 (k 7 12 0x4ad3b46d130ee9eb4ca332c5053b5491b43d4b36e5222f4154521648854eeb35b141948cbac941485934721e8d9fe9da5f330cb8ba7f1f1a65e9428f94b554c94de7646cdb192aaced37a390f46d17948d336d775550f4ddfe0c35494a648713254669a1464ceccb27e8ba86827f) (br 23 (k 7 12 0x45d4122e97a7659e8290aa44a88bc3cb2254f3590c3878cb36dfe8d830d1abd594af32d951de2f29152529515c45497b41508a344d4138b248d91336d0f4dd1b7f889a36d352ca14de7643c8795732d3b89cfc89d9d21a089dacca0a56b1a3ea58b99db4c9db0c9db6e2e7f) (br 63 (br 139 (k 6 10 0x2fd3d0a35797adb30c51a7ad33025e8a12bcacaf581a0c6c2e4955e8a334d434b0d32868234ca1a5a6f3b05cd2da6b5ab71f) (k 7 15 0x1ec9b32cdb4dd1b159aa8afbfd134ad1b69a969bcec47d2b46d92a597e9bd1c2fcc98d9feada268785eaa4a12bc6db2c46cbf31e27574ed892de7fa6f39142c99f90f18f13b393790d045fa8269a66266db34cc3878db4cdfe52e3729)) (br 143 (k 3 4 0x1371a69dc5d3f) (k 7 15 0xa8862cca8471244193042be82afaaa87aa4491a434cb294d6456571504e250b241f57e5a942237414dd4b9494b55541092908f2d3ac82f6822f6a2a11c5934709fc3d0746e5220e8dca6c2236dbaca4333))))))))))
(k 8 15 0x297074cc26f3359bfd0f19227cb751e0a1675351c59917057fa6e87c6c16e9dc155f16f4b598a4aa6af996ff96a1e5fc4ca38e67fa769988dbfcdf59a6c9d8b7af88dced2137a8e638639ed8913d416de2f4a52647b4b90b531a454d664597a8d7f91b57c4b8976091b98913c9bfd3ed326629290d2d355549aa36bf12e5a8b35c98f054b62604dad52f3526a94aa61ec320a4184f96e07ea51bcc927cb7598b764d820f6a551cc92de7e31e0f4b166485829fceda64fc5fb1c59b7c5998e7fb4e2717))))))))
  · exact (br 131
(br 130
(br 143 (k 7 15 0x2bf512de6faa3591538dade16b1b25cd932cd3a58992d4c3399bf490b7a9f595852a2ccab2fcb52545a966921ff4950885997495c8a79bf53b8b1c2eeab99ec36cd472ce362df1ba99a6a1cd43994354d476f93b8aade16ed316554da6b350d3b0d32b6925cc2e9717172558a8d4d6369a9251e965ad5351e373f0c734d86bc94b8b8951d56a5bc61a8a9f9cd170d38bd2e932b) (br 147 (k 6 9 0xcb126509726cd744999650a76db09561aba5a91332e823654d9ccaca093b46d86678cb89cd45ad2f6c95f3f) (br 141 (k 7 12 0x31c7f59d4b224a5c5d5d296d9117acacea0c54504c34ba963262adb0a132d3b2bd3a2753b308af2551535865d2c7325ca0c54fe22f6f52ca0c551232caf67cd434cb38bad65bc8d6194ba08558aba08b6699cc4d6834b06932e92614e8cb55c61b662b2b) (k 7 15 0x2e5b2508ea44c4d4333d154ecb1c2c27761ae9326193a2a6d924e72276821a7612bd410e630a74b79a657913358fe57d4349ce444cb33644fb2c5a966c719663ead3a609a74b8b8ae8af9cb1d5716139a822be72aeb4e1645c4e52a51eba186d95e6e3618acac16b8baa7494ee969795e9faae565572bd3b8a99f35))))
(br 160
(br 80
(br 154 (k 6 13 0xbf9fc8f2bc69bfe361870932666292ad9971b9595146d3389a5e2dc8db0cafa9edb4be4e9d15734d5b50d1340d81b4981bc99315) (br 138 (k 3 5 0x46c3266697c5d03) (br 78 (k 6 11 0xf3d50ba3aa9b09365690b75a9754a8c7082b3255ab4916a1b3954aeb41d4a2de8b7a68210c38d91399a5e939d6ea2572744d5345eaa2571b4bcb3c9c99c5daa24e89aa68bd54aaa54caa9) (k 7 15 0x3aad4a4a94a4d955524e22f751956512aa53565254d1799a4c29555194d50e841a9465354b252529d68d554a24a39fe165710749552846d1750d3b94a55134cd2fba893a969525f752a897a5254dd4ca576ca2a553576aad9))))
(br 74
(k 7 15 0x1331123ca75152668aa945695e59b64698d330e162a62a1e463aa5261965b91661aa4af67849aa5322dcdf4e8af24c46d5ecf6a84eb2cc32dccf56aac304a535479498a4c2d5e2c32b4bd2949d55455b2bf0b59b74d14794933952353581847c0e7640d353b95e05d2d74d4d692949a4c1424a69e53a237032bc9d3f834d24af4ee162a62ab5)
(br 86
(k 7 15 0x21d5290966b29d5551666da9432caf8dcd4579b2bf1652fcea182c952aaa8d09d9a94a3657e9724259a0652aaa1929d9ab4c24ccf9a9355c4ca52aac1fcee46d538195e0ea9a88b2ccdb8d8dbb7d253a524b2b2a9d9493b0d255aa74944e16b5)
(br 50
(k 6 13 0x4cd5260b2cc71522ccec932cad90cb4ed52ab25c4a6069dad4bf0af24355455529a9aa5f9351659289)
(br 44
(k 5 10 0x1a64b97ea5155151a675089529b24c9528aa34d5054a53031dc6967a2ab5)
(br 38
(k 6 11 0x1526493b151d56504eb2d493e95e5f8699f5923acd46f95e5fb542acb2a7529236a9a96b2c2cd5a4af2b5)
(br 32
(k 6 12 0x18e5995e28caf678cb2bd6ea5554d512152a6a3a91a0cb3655259a94b7554753eb2452431529b2d3069a4a0644d03524eeb5)
(br 26
(k 6 15 0x649a6cb5953b1a50305aced1536503548d940ee29ad842cc31c59984210e552a564854b3c9355aca2a8cf2756a1a681a747f33e6a6ad241b2b32bcc75298226a2dd5257a9555454d5559356497e89)
(br 20
(k 5 11 0xa52bc1d4c118e69a94fac90452bcc98a91a1969d4550b33c54abd4a2aaacbf17ed5)
(br 68
(br 106 (k 2 3 0x49996ab) (br 70 (k 4 6 0xc93649922aaa97e3aaa4156a55481349) (k 6 15 0x90a364599e5b95e40cc715e49c8535698b32bd356497ea555431cc92fd4b150bf52982550bf52982549d4288a555515155564b8f2455929d)))
(br 164 (k 6 14 0x5d0f49154b24265a62a49d34cc1265925fa94324515291452d94551921c8d22ca639b6693253a226691927785ad411b34b524887284ad4d32a4229b6c94e8c92fd9f35132d5) (br 212 (k 4 6 0x276b2a06b6d8452992699aacb) (br 176 (br 154 (k 1 1 0xc9) (br 184 (k 2 2 0x16ac9) (br 214 (k 2 2 0x2d565) (k 5 15 0xa50248f21f87a3be74313654aaaa2a5f96aa90a5555656497e45)))) (k 4 6 0x19269b2c90acf5715265c0cd9))))))))))))))
(br 165
(br 157 (k 6 11 0x26a51ae48d91b89a669391b8fa174914f8da668f8b2a6a89c6d533fe92c92368aa3e93da449eeaaaaca15767c6d272371f5ad84b592685a268aa3e52551999beab) (br 133 (k 6 10 0x3242fc63b4cc9909333262e8aa4e9322a8da84b5ac26f9951726ade4df53e425ac54d63b5ad4df53e92585c32bf533554553e2f1f) (br 154 (k 6 14 0x4ad2745c3249765aae236c9a491b22d4f37d3349d175088daa74911b54e936555d215a94981949484455955369a748188daa65cb2596cf2af15) (br 147 (k 0 0 0x0) (k 7 15 0x121454a9c7d6b4cc6c9338f8235969d5250308d5697211b6554d4b1f2ef150bf99a362363ed9699134551b36c624aad4d658f85f95a932de568db4d421b250a3ea523f55455920b736e425bcdf99c0d152846558b53e06958b2aa67f275a71f5ac5c8fa674d0699971f46e2e22e95c7cae9924b9566fb2d0390a7347)))))
(br 170
(k 7 15 0xa155c2b6168aabcd9050accc342d2b1f04aab63e584894e4ad85824af29a912a14e9392262a2ccad4bd8223f2f6cb4d3b13b548ff105795689da3e6caa58520432ef2ad15b213283aa12a92a3716155d509120b74e8cb8f99e7d1174bd274ea3ea113a55a3ea9ab66a8ab2481a76859034ee264d4cf40d3bad9692a497ce5094a89d51d2f2ad533fd3b42d1f5e55a109e0b0a24f0947d619aa7542b5)
(br 105
(br 195
(k 6 12 0x37d3a8aa52c35ac1272b40d35b5ace8f88d30e87173fc37e568fa9e90a2f0b23e44cb5d0e2ea2aa6a6895ad7171571f949fe1966fa2b2b44d4f27295c7e175f)
(br 200
(k 6 10 0x102a1264c10ca90a748a9494853ab9142b511aaca9a45e169a92942e5e952368193a6cab48f9292764289a2a2572947d158b9137f94f47d158591547e5f5f)
(br 205 (k 6 11 0x859266cd7490a269722f034544aa6a2ca9acad5b44ede1855b0c30b24cd9ae9134852e18735565218a86cc5e0769) (br 210 (k 6 12 0x47d7f4ad6b58d5b1639599325e3e97c2c5ae2e9ac0c97c4ca3884cd52f958c31ed2fb5ab6b192f365154862661567575494861616b295353581da533) (br 215 (k 6 11 0x2ac8a9bf0b58d6b40ca4a132b24285a5f1328eab98385ad6b18a2aca5aa6ab925e9ad26564bd0b454d955e2681da533) (br 220 (k 6 14 0x2529aa7f5358d4344cab22e9acad6b2d72f25295a5e8fc2c619455d5152d5658b956ac894a34755dd65a39fe16b2b46cc728ea7a37174861658d1342e5e13ac34be6b69) (br 225 (k 6 10 0x4e5134bd2b45440e3e95a268aa8452a6a8ab248fa2a81ad428eb8cad03a2846a1697a570a11f46a42b98a846a748f9fc85a2a755a8c34be6b69) (br 230 (k 6 12 0x42d2f484b8a43751038fa5345455352eab8a429a9948a92fa29e4c9216a4ad45a95d4862a4a4aed65710955093a75a28c34be6b69) (br 180 (k 7 15 0x5ac53f1e49992b5c5cb28aebbadc5aaad5925290acabbd1d4d2ee3d89345587352b689b1246bfc157936adb395a7ec1915bdad6b1ab689cbca2aca8a94530abaa9a954557264981575822bca15256b0b) (k 5 9 0x7545d3512e6fa95151434ae2e8593940e3e89a2aa11034e4df4e91f85a2ab5))))))))))
(br 100 (br 195 (k 7 15 0x4ec44d4328d3a8f99f352524a6ca2751f33c899a9d41dd3a8599e274cf5c8ca2bd1f1fd5ab516a3a9431511f4bac62769d3651524cab2cd0b224b9639134ad0b535294ee4e4accb44dbe33c679d4a52d5475f) (br 200 (k 6 11 0x5693a449d5956145a5422f284a74cf13a67d7d5a5ccd44e8ea50c5445d7256942a513a8595e2becf27572b5) (br 205 (k 6 12 0x28552c728c85a5e9da268fa5c85a5e94a772745453d7957435426cac28b5a128ba749da871f9a885ac651d255b20d13194b95aa2b69) (br 175 (br 92 (k 3 3 0x37c61946c7) (br 68 (k 3 7 0xbaa6b5d53d1545cdf) (k 6 15 0x42d1f33cb2a749f98e599422c946a509737d2728d3a528fe2ca3e67cd442e923fa7667a3eb54546f98e37cc75099451929938a921689a7dbead))) (k 6 13 0x12b4fd714842d67d425174e912156419729d1fccf224ca2246556cd490a926bcbfb28284654192e9d33cad2266a752f23a942aec5442e929da5242e3e3f99e28cab5c91f2e4ca2ad5ab5))))) (k 4 8 0x4992750c2ccf45557216559871f226d9)))))))
(br 137
(br 80
(br 138
(k 7 12 0x26ad4aaab92ba6fa2418e9d9ab249faba3533526b5d5c95d44935548829a69bcd5b3610b5a24c99aa06b8830c9f1d5a66aa6f35b0abb690b9a2459352a93242577abc9a628b666a0afda68e6ccd53b4ce074125e0ae4dcdb2f95a0739)
(br 159
(br 108 (k 6 13 0x4b5378baa6a3a5e84d9496e543fda65fa6e955545f95d5c89340d6e55953324b761c14cab52b2b1a12b611b6e21b451bc92f18761b49534bd4a5a55a63595595792b61335) (br 143 (k 5 10 0x2a6a3c14a9cd40f7615bc61926b7d955351e9652ca5a8f8b54d1618e6fcdcc934d9717) (br 78 (br 154 (k 4 8 0xaab237359448d857154503) (k 6 15 0x24f5f0d554b82d6b06a48bbd860a2dc4de9284a66812a6ca2926acb533b8c5c5c4a996a37535348ba374729263aa284cbc4bd2b6f8c750e2e5aa66ff)) (k 6 14 0x25d4d4d4ff37c549be3aa6a5286fcacdb49d3545c8ba56a6b1e6e1ecdb22c97244df82897d244baa65a13e63acd0336d6a2dcc34bda60e6c724556a7))))
(br 166
(br 154 (k 6 15 0x1266514b4dea224ae452d37416a20c922529aa892a40dfa8996f252b2454533bc99254c4493a674914bbc951b5da4224b526e9d9789d8da6709) (br 149 (k 5 9 0x99a96b0a829d2e62d5333250282d8ca5ac2d31765a986b5a671b25eab96b51) (k 7 15 0xd346d099b92f49e8264abe82acc9ba4e8db6c8d869a3e9bd5d3958d1b49e92c72364e51f1522f2a55dc6d27a4e3c6aa0a555056ddc45064e8d8a4aa3058fc0c414a52044993a955c4a92bf4940e3e9c9494251f2265f53)))
(br 173
(br 75
(k 5 10 0xdbb79714d7165c9494d5fea9cbc54e5e526af2d18eb0935b7c9c40d3b1b)
(br 61 (br 109 (k 3 3 0x7faec9797f27) (k 6 15 0x7fa769796f8dd24812369549ca0abe93dec97a4f715747fa3753059dbcdf979fe93cd44b5be4152db79094d52da590993c5c96a2eaba4f03)) (br 82 (k 6 12 0x18e6496e4896a69a9c3fc812b51b598325b8b631dbebb117a0a4e34cbb978c946b64939226f9a70b) (br 54 (k 5 10 0x2743650b59c141feb38295442c9d2356654b4a6509d3add4415766ccd46ca1695) (br 47 (k 5 10 0x548f29ca129d42c979be37dfea711b97b6449aec9a90336e0a329aa89) (br 40 (k 5 11 0x204a92acd3354549aabf32416e892a4b94e5094e88128d766ca16b3) (br 33 (k 5 9 0xc92b454a74d52ae146c7354d346d53978c32ddbeb3) (k 7 15 0x4ecd30e48daa5891e496a97391be51c244e8a34a95ad93241b2df2fe2e8d9334e51b7faae45d3542e4fbd11a3a9862d55a5b93221d46275aa1911749d0b8299269927af9095265a55e97a125eaf9be7f85191669cbd5f3fcdf5386da74fe499412d576255b234d4b85da42a481554ea1a69d32469992ad2126495a759a83a95a4eaec6da6abf3260a2eaa941535328c72fdaa89))))))))
(br 180
(br 75
(k 6 12 0x1b7416b4a55a895296ea4bc93d1d3918ea5b2d245292aaadc430d2f938bb1fe3649e3e4fcd497a375d2826193f03)
(br 68
(k 7 15 0x11a4ea056517615c9f2a87f22cbb2484a54884cdcd318f4116e42502439553a64855368848aabb2a45be2e849169d47d5b351766f9465485db1c40a8c96a36a93e88daa555469d4a08a08aabb124d32a454a746d1d66a29735d69941e84a248aa155163f8d322d1bae8aeaec7f22d023ca9445a5a4d55d204aa16f352053a8597ed5)
(br 61
(k 6 11 0x22cd32d4458ee50606bb36c1876f60d1f4e95d30d4e4988da64b2ce45aae5095d852cd55526aaa94a956c8d357616b3)
(br 54 (k 5 10 0x5d9b24e8ea979864fcd46ca169508d6c8ea4992f23576292aed9616a5) (br 47 (k 6 12 0x5d96a4916a991765bb647932460d6f47c7f4e926187355052f6c95f1fd1f37c9f1566acbcff36d4e4bd761d465254a535616b3) (br 40 (k 5 9 0x3566aa0a746fa4cbb1ab0b0ca408fad91a64d5765a8ea2ecd94092aa5) (br 33 (k 6 12 0x4ac5cdb30cb2cec459b64e8ea6c88136d772f26e63a374127c4a96a4e972b0c2c6f93e3a8fe4997e85b5432cdb639a66c95d204f23251629c7542d6a1dc551947520576a5) (br 89 (br 133 (k 5 8 0x1327fad57132caeae35518e5266e5c9967fd94d5) (br 93 (k 5 8 0x52c5d353fcdb16a0fa993654b410834c8ee4e9163fd032f0ea574092054a8d) (k 6 15 0x42541135574c32065e1fabe7f93e6fa9c6d8651b641539fc37d3a9315259692b8af69aa071f06fdde6a4d68225445a951f97986d9))) (k 6 11 0x858ea498fec737c204653f8ead31566595a64a2c3f916819b63b91757502bb1653551bae902790db858ea50576b5)))))))))
(br 82
(br 208 (br 187 (k 6 15 0xdb18e3f8f24896a4b9bea71226f95c751028924d1f172172b1a5b0559692bc94b34d2d9c91248aec52e9244af335) (k 4 7 0x40c639bea71d50b2724caec89)) (k 8 15 0x45d031a6638fe5a922a71d440a24aea7293c2c4b65eaf88131e2e4dcb931e167faecb2a8231e5ed936c17240aed3952e928daba14ed32fcb51fea9a6e2cd53ae8ee0f73740aee2e4f8bb0a8cdebab9a82b8a2f2f2e2414d5a4cb51b63845a16c72453346caea969ca16d3149538eab51496c8a9bfd2f9c922bb9587f46c8b2f264a7297244b56d849ae491224c9151bcae2b2aa69793354682d925e9996ba5d266b77))
(br 89
(br 208
(k 7 12 0x57d333fc3565e4f9be7fa9c6a8ff539fc549aa4ea249793e7f9124253a52cff0b2a23569257ef6354ff46ee281c7c97abe4ad11858814462e7f9b6bb1fea594b37e2e297179a9515d4b2c24a8aab39212c1d8d579795d57d4b998a95c4829aa69d265a8d882d24d554d1b4d63f77)
(br 215
(br 187 (k 8 14 0x17b4ac95a0495a368fdc44ad1f82939b2aeb49133a49926ca13352824bd1f8489ad45b22359225f8b36d339c9572e2ab8d5c4a76699048296a61ab6923512a54af6b898e6da5625a8fc15655d6929a8b2a6b095055d176b51a864d69652d4d55492b36d2a2c6b6c1575594d5a491f3666a51081554ea1f45d1d49d9a8551d48d2760a4d4ca445aa8915157d4b5760a595a53284e9d6ea1b3054a899d25114266a6d) (br 174 (k 2 3 0x1332ecd9) (k 6 15 0x5454b16382956baaca5ca36b79ab490d5a4dc4859867fb1ca0a229dc0cb7abe2df055d4b5a8c5c55a36db)))
(br 222 (br 187 (k 6 15 0x254a9117caa5a6aa0ab2eb58f29699a37715ec96ae2bda36c72de4f9337fabeabcac8bb6c57d4b4e5634ed2b47e0a42539b294152eeb49133a4952649b24ce1335) (k 5 10 0x296a0abea8c5c8f94b5462e63dc488deca8a96abcac8db6c8895f82aca446eb49)) (br 229 (k 7 15 0xaaaa5891e5094e4c920a5692ad91094e92b8588136cff5d9b2510fa469aa548d942502a4a242574b57d435760a32aea3652a6d14b82aea6a96a5ed5752eaa6f9350e64e98ea5c5cff37cb5698c9526764f88fa56a9255ad63d7b266a5c5cdb14b82aeab29ab4921335288a49fe40aaa75414652baa5cd4d54484e9d5a56546566eafa54a595d57d4bc4a764fc1484cd4db77) (br 187 (br 54 (k 6 11 0x32a328df5766ab2cdc4ab4cc925eb18bb95a3e57637051395462ea9a0a9da16afaaf4b18969551605955b571828ca45ecb2d) (k 8 15 0x829aa5a924248e48892da4aa46a91b54e247917e6faae2ec9d97a3f0913eaa9a69691754d57a58bb82ce4204934a8ca24cb73e95ad91b24991ac91b2d69652d4d554854a751f24d2a2c6a5c1575273653569218da8d24a925f09324d99a9443a93a4152a4266a6a89d2ed6a37d414245dad4c3288642a4595243ea04639fe40d54ea297492375d8285d509324fa350fabc9545d0a331c91324a9424fa7506a2aa766a2a420b79324fb353289d1bea91e5aa89)) (k 7 15 0xbb274753556513a96a36a9153891e44b54ea5a668f93a5dce45dc24c920a3295a4ab6455565414d5ae84ec1575356922aa75236d554a248baf62a5ad959b625e6fc157513ab5356922750b4a9449689ba76b1d24b1a4f5f2574b50d5d828619bfad595b52a5a53284e98675ba90b2742eb652a6d))))))
(k 5 8 0x3f94e4bd1b54cd49f13799a36db0b5a49495c5550db9bd765e9aa36c7))))))))
(br 92
(br 157
(br 192 (k 6 13 0xdf2a2ac8bb40ca39bae6b4ad44856b4b157a5a6eab16530c452b66a3056a8a915184d92752ad30c7328cf5aa2ac9159b28baba8a9aa9ab2d11f45d2dacad2576c25755b5369305) (br 42 (k 6 12 0x16b37c819515a5895848fd2696b509ad456b55236519b25daac95aba4cd5da4a2222bb952453abab55a642d31515a6e258569544da5c5a95456990cb4586ba8a95db484bd1b59a6f5da4a5b05) (br 237 (br 144 (k 5 8 0x19e59549a5ad4ab2968a9be99a2ec913746eca85986d31b95a6ca5a9ab2d) (k 6 15 0x4acc94d54d095ea4c9d0aca9a99e4b6b6a6d84ae952c2e24555a664a5b712069a935576c3692ba55d1b5770a609334d6b667a9b1126e64867c7d35a5897b0e362553752c9ba3705aea6749)) (br 130 (k 3 4 0x25b615a48dabb49) (br 100 (k 3 5 0xa32d49714e63b7d15) (k 6 15 0x12b2172131d0352890b4aa522aea4aaaa1be7b594c39a9218ab4cd52929bad23064288969aaad4b0952d2aca90aaa2a5215a9ab2d))))))
(br 91
(k 6 15 0x30d619ab0a9c92a9d13ad91466c93a791163e9b28313a6f1b25388fa6e7facd2140cae4a91737cf6264a72b49546d862565ed323e498a96c99ebf1266994626653a95b2ab149485174e95ac9)
(br 69
(br 130
(br 164 (k 5 9 0x18e81dacb530c534b3958cb8fa5e4be73790b3a5a062cf0254d474be729fc5c7fac297a375d) (br 156 (k 5 8 0x4fc9fc9d150bb889b32f0529671730d6b20ee32d) (br 136 (k 5 9 0x25f5d12b6c92e97cfc36657571769fc6d1f2e32d) (br 180 (k 4 5 0x4d48ba7e5acc39aabb61) (k 6 15 0x2c33526ba1205ad5349a903552b26ca5f5d595850c19ae44acb0b8925a534a6a0ec38115db0a6a4d5178fa5f7927eb1aba9392727fb15745ad4b2d536c371)))))
(br 150 (br 106 (k 3 5 0x55aec9329c89) (br 90 (k 3 3 0x2a4a9c8549) (br 170 (k 2 3 0xa965521) (k 7 15 0x62549484b0b22c0ad24e569446e2227aa0e9712c95345d1190846956a554d9488ad29095342d2f11a69c5d4b8521697a2e889174bc36c46e2549b96a6422a6b395081a42a588ad2b0a93750b2909715a52122e22317487624ce154a45d1122e88dc521ca921526ea55)))) (br 105 (k 6 15 0x11a4e5213d98663c5d4d2bf1122f472ad0b4bc8f819a96a52048712c63264ae47cf6c491a85a5eff) (br 100 (k 5 10 0x11253926a5a9432c691dc934e98e6511b5512646c5434a2a3b93ab5) (br 95 (k 6 15 0x3d95a469828a9ab556e43652ab29559aa2ba522ab52aa9aa2a6a96b912163692e42d829fa2b871aa8aa6a5a90b36515aadcca492657db36922aaba3e4d5b34b) (k 5 8 0x47d0b1538f84b966bb42e222ed1f4560647c53c0e96b5))))))
(br 168 (br 150 (k 5 8 0x95a43855248ba06959539092f2e2a9b2b17c29495aa9555) (br 90 (k 6 11 0x5ad3357e6a2ed0bbd94d90aa69fc7c47e6a4de5e85b13490b331da66799229d0b33cbb9b935236ab11) (k 6 15 0x12f42c3fd4d5ad1130d2fba90327ea5ee481e472a48497a56aa2aa7b1558fa9288cbcb48d9aab0e6a8ab4c24ca34a8a528d8e24cc34fafc365664faac28cd3146c72cd4a31ccaaa8a52362ac9))) (br 169 (k 0 0 0x0) (br 36 (br 223 (k 6 11 0x13709d5a92e82992b312e82c2c82992cb22e90b4c69aac8590b5a8b5365565f9924851740da6324bf2acd340ebe2c2a525f75354b59689fc5d5d1bc4ead60ba9) (br 234 (k 6 12 0x1034855d0bbae952b51565fb55151498babb051172295290aba9a9598a84cc5d5d8295a19e991e4a4a750b5a92d415aba9) (k 7 15 0x13337d874153f5744bd672b1968590655a7c97a164fb1c88a9aa3abb210b36997e648d32ed6a2cc9f829ab1725a31cd527e0a45da7032e2aea4256881a5c8ba4245d4781b4cbf2ac63966c9529170ab5495b55485ad1326f903b5e15753283da5ed3554ab3266a37e2a40c40cc74e9324f94a56c5d5d828a96a82eccf468d230d242ec61a49644fa06888d26acd4a95756ba9))) (k 6 13 0x2d4c361d5d37c775992f52d1b49d8f491fe2ae5f2b2be37e9a61a8e31e17211fe6798632cd330e8e33e23030bb31e0a25aa5acccf3056a5f99216a56886a7305a717)))))))
(br 86
(br 141
(br 108 (k 4 7 0x1414cd67352543291a4aaa503) (br 93 (k 6 13 0x909a4892a61dd3b1a4cb40e82619855d49bd954bae93799d24aea6a65d6459c241d57e9a85fd053752d6aa9) (k 7 15 0x5ad954cd09152891969f9820772056ac125cd2206b34fc974c8659834120a994cd1222499ac882a7c25e7696996db1968b6484bb2495548a0b2e129d1091a4c382a5a648ae9cd4b49d6a818fe0b32dc8f2c8d2b516a99225094884ed111ddb6b516a9540ccb4b92d4449da223bacd0311a4aa5acb30d522d4cb40cc360852552909a5114b55126aa99673b40d46cf)))
(br 127
(br 159 (k 4 11 0x28c8b37cea52b25052ac9734c6793ab5) (br 103 (k 5 10 0x2d53a5c5215265b331932dd7651d8c4b62f4b12d154994e54b5a93a4ba0b03) (br 173 (k 4 6 0x41444576b5116b1afc4b9be59b24d3) (k 7 15 0x105176ab11740d76d31a655adcbf116c90ea5599240cdb2060a9a85dc14a33646caac5da3e4fb4c69956b7324bf52da4b51b69a9a68196a2eeb4b6d035da5c26b414b505a4941445325752dac8bf27497548b296b2d41420d54b79c8b525c81b4c49afcb7d7896d65714856120b492925bac33925a4eaa742224a927539567261bcab25cb54d49daae97aecb5c7ed21a70b28d92b3))))
(br 155
(br 159
(k 5 8 0xa59b7172c28f8db32e2f650c98b9b655d655316a84a2e6fc14aca12b0a2335)
(br 103 (k 6 13 0xa3a76505174ef6ec991747f0e16b17b7aec45d2d51d2c45d215d9fc9706db262e88a17331af64e8285a0b27) (br 96 (k 6 11 0x14957541ba95340d5d2072a751a64b94e95292649b2a509f505a649d923651f4257f35081574ea47e6a46ad481a6b05) (br 180 (br 82 (k 3 4 0x2acc925ca3) (k 6 15 0x27427da62d8de5597e0acd45da066d95497a82b09945fa544be6a15465b29b44e9467b13ab5121a0a5e97)) (br 89 (br 194 (k 5 11 0x4ec8ba766daec4b976892ac5d91a4b9526490255a4c3f96a5492e93c2c4b9566996a9d2a6d9) (br 208 (k 5 7 0xbb25e9d2bb0b196888bb49a3e34d4b8595d42e6777) (k 7 15 0x52c8296abad2493a96bfe3ca0dec6ccad5d28303484365a6425412dea5c5d875d94627cb76f9595050b99ddc6059d5d69254a422971716e97a76df504a0cceefd92b24ccdf52f5252c6652d3337cbedf96e9d86fb2d1147d0336727cb0a0c15755969254549d694b55d27c791141565bd8d9297779594ba99b6506062956590ef44b9114d5a62ed6a28c936496faf))) (k 4 8 0x99b6c36d035d9396596e6c992a5))))))
(br 169 (br 85 (k 3 3 0x25ca32b6bb) (br 64 (k 3 5 0x40e96b5234c9) (br 78 (k 4 6 0x2beb51bead94667b249aa5e90a8297) (br 50 (k 5 9 0x212bb3250b36484ab2649b3911394257636d2b85a3e6c8a46460a649042a65a95a6b61) (k 7 15 0x27284992591b39120a84a248291f5a99219e9fe345d99285a566cddd3547d7fb50a996a769ca6a95d845a9924fd354bd2e282595dd355257e30a59646962ae9fcb535b08ecaaa82828b45d4ea52a0a414a55f9925a9246fcb75fa822fd4b8299257))))) (k 8 14 0x13b4d49dd2c45d095d98251c144596a51b245dac66494e85b4c55ca545cdf4fe569c87740cd942e4e3645aaeb492a65a8f14e8596612eb3255b212ea733d6a5192b5d89aaed3f6d8af97e9fcac5aacc9f36ec24ac67a1695ad4a32ecdbd3aac49ebea39276792b979359fa3e186679666f2ca4feaa27f2747e0a4fcdf9ab249fa6a49e0a9726a95a7eab169449926ca72d320abaaaa3a85074acec1455a489754cb44896622f1f40d474ed022cb49564624152a3266ab5b0a742c684aecc128e0aa58a3648bb28ca7699031ecd336c930db8297e5a92e69aec81b651e12f30ccf3792f0514934932ac92f9ca12b512e939266f98627d46c90ae6490316c6fa6664a72cb4f84fc5cf661b4d3a1b25aa5c959b225e9db6566d349ca312d6daed576f)))))
(br 74
(br 90 (k 7 11 0x1034ec4ed6681916132c71ec8161c7c63a6e4ecdfa99fe194c30b0ce459be4796e40d156996131d82a70e646d614d6223b89730e3e2365f2de0640e76cf23e5053741405246921a50347e72ac85bc7c2fa725bc0d3b3c8971dc5bc7e129d) (br 105 (k 7 12 0x2243517cc325ca74542769b9172f50532b332cbf06c9968727d0b5984fb1c4fcdd4e1b253b0c7b27d46166d94e8775bb042263e0c73ca9c7552451916896588931cc129e0614163aac7b25ea0acc3db05b2a5) (br 95 (k 6 12 0x79499b655b1c9125ca321244885d251fda95747ec21671f1dccac12162de3e67b542ae3e1a51fa490b2355588aa42ad12679b5598793283397c1d2d246aaa8b5487b0f649acd82d9) (k 8 15 0x32ccf1826cacc5267685a6a22ac7244970cb7f99e97aa4978c77f99ed925ed5a083c92f27e82c7354cf282d2a76cb28251adee60b79799e4fd06d21524c9aac3146b7af95752ca0b66aa12e48946a52749daa452accd5146cf2de6eab16e6595661814e670fca33c93255a958e4b8796a5695e5491a459a253a04c902ab5293ac7066ccb79525324e83da94872ac8165acc27566cf0914eb0db2364cf116a0a121b31b35586b313720db23a92651a169904bb648959a744ca7c31ec24093f40c8b32865354b630c814ba9c22c9353932a51793cad24493284add8305))))
(br 50
(br 68
(br 106 (k 3 5 0x8d92655aa481) (k 7 15 0x639be6cb241b5566581b5968b5b834c979aacd1740c24f3555966c70979bd666d6ca744b8648d22cdb3352129a906649b53ac11091968fa227d5583eaae5a4197ea91824f9527510388ab2b491f1656995664b2c931a70314159a2e818ab5058ed94466a34cbf1bec92071115669cb6422d699b4c8341502116ab54a94166679593fd75294931d57660cb4ab2fd52408a76c51737d795a440d470a8d))
(br 176
(br 154 (k 5 11 0x13b24c9ba825faa5691565fa0a69236999a66f8df8faca9da2267926c9) (br 84 (k 7 15 0x1416e5115c4559172fcab9fad2a691754d3f40d9e0ba46b24bf609534fd2f5513f54d1740d9e4b4832fcda5993f4bd9442cbb65aae9da3e188ab25cc92fcee888976c8c925cbfda93f36eeaa50b634ad481a7e95a1715) (k 5 11 0x639e4c92054a488c94e9aa60dc416ed2a748164aea8a8415b2bca7264dc481529826d)))
(br 188 (br 84 (k 5 10 0x8b2dc31192a09dc1829d47ccf42d9255b2c45a2a529064692ed908f5aa2f03) (br 144 (k 5 10 0x2fc36a2260897304bf3c86997e791c8b22cad6da5119ca94d523e81a22b5) (br 154 (k 4 10 0x19eb2ad2a0a2249b243ba2249a644c9a509) (k 6 15 0x1395a511544534b24cc14649aa5291a488d926491304c92d4b216a6c91a4898259188a532499244c15a5a536e141e591445414e4c88f2a08c24bb654a3491a4893257d651d50555592609ab71)))) (br 32 (k 6 13 0xa0b126c992a5264d530481ad464a1290b626ca72b8aa4499aa46982305322d4f2e486fa2f21504b2d6592485514b4a69e6d22d6121dc0b755594b5accb496d050315696b2d095486d164812a5b391) (br 44 (k 6 14 0x25a82a83591a4792b23b8d288aa44451b2d8d23b99e49b2449aa30916b3910331d4a64952d911f4b503446b23c82a4c8cf64a1216a46932529ab591e4c94247e32491498c150551425b391) (k 7 15 0x624933544853a4999e88b24228db09052cb55f4deb264ad284a22818972ad96a909d244dab88c9408972fd6954b64889354851126b4164865cd4815c414a5b96a3e88a062ad1565aa6b24850332ed2484f219e77444bb40d320b567982a91b535848c71b45faa5b229))))))
(br 44
(br 62 (br 106 (k 5 10 0x308d23ca72b5224910915ab049909cacd3f4c91305) (br 90 (k 6 14 0x818ee811852e599225485b22c7752aec1d4614b94a4fc2c1d93e27c923991e2765b1a47740d02cf11e519865b93e7f13e27d8e16d031349213f031351e16d1f104e640d02a7) (k 7 15 0xa0992a91a62a59296b0451085b4c8ba169dcb49793f41638c12a4cf2fcb7478d325cc98ea5bafc699b2c97f859b3cd32ec64b66361668d40a9429ccf24d921929340e833515424cd95f9226088d69c541b6c733c31db244902bb12659b2436cc264afc6c87eb752828d8e9ba3644902bb1e4cf2ccbf46836946a54c92305))) (k 6 15 0x20aff1164ca05765b8bb37d7e2fd8e28cdf22c796485f9765b69a946d07933c40a5abb31c5da34c9528dad90a546a2a9a92ea930446d524c861294995f8acb060ad5))
(br 38
(br 62 (k 8 15 0xa9414b519e49b24d520a8a952d91aa1d59246982485355a828d664ed9eb554904609b25487533c33cea36a2aa90a91e5092493ab5304d53672229063cd475648558d4450f479234754b552609aa890c9548679771b23c53976ab31c2e8ea492756a0df5baa23ab245999eb59a9b210661a74c72348b98e6fb249a862b5828a32aca09069d3043493eb56ad244e8ea324795a833d714ec15156c9825483c91a3aaa4c132505169214d44e915ab79) (k 6 12 0x22aa45596ec90c92a53b150cf32c65aacc92ed3a60c144e982550c92ecc182a2a6d1d420a9d124c1a49029a91b05d4fcb345aad52d5))
(br 32
(br 62 (br 84 (k 6 14 0xc90d46489728cc72ec775586d96685b24c12ecab45865aac8325cd913a679b2c99d96ea55548182965a3ca365b526768f8bb33cee19f3b349165bad447d3b5a9b315) (br 90 (k 6 15 0x16108d608cf1d4a71e8753083aa5ccf34d240ee3a98469a4e257956440c7740ac2ae8cf34ce41029733cd2ac8e46789728d664d583090694e8778f9662cd02304b32061645cb367b243564279) (k 8 15 0xb35d98e6196e2dd3b0545409d7fa16d3234ab59853b4c4c91e499bc9723442dfe978de8faad8e678309bf055044688140c8b69a2482ce4699064bb6431db249a65762061fb4c6f20cab5ba94364794c91a1166d8ee498931dcd99d8eac75293a2cc8b23586274c74d44e9268b5583aa2d2124cab2cc995bb240515286a3ab4ed234eaa3c91a13a5b9d44cd0b33db6a564836a42a55565ac10ea5b8b355982d5))) (br 106 (k 3 5 0x528daa454aad05) (br 58 (k 3 7 0x32da6519923ca94c1) (br 70 (k 4 12 0x1666d98e611e48a415021772d54a94c132515) (br 54 (k 2 2 0x41515) (k 7 15 0x5b982c908b2768222c9d2888b364f20a43d2044e94479698798882cda66797663d24a9968ab0c2b31e592a50d35500a15630967491564ecd45d94e4593a81528b3228205763f93a30a953264983050c92054a609531520a1a8d34452d26a0ec154a29290a959260837916a5555155497422d56639411e52d2929a8d952503055290509d6cb4d326092e55))))))
(br 26
(br 68
(br 106 (k 4 8 0x236a913a5197648952ab2fd05) (br 78 (k 5 10 0x2ecc748481698a92055664a945045169941558c12dd9335192549bf15) (br 96 (k 5 8 0x698b76485fa36a9469d4204fa54a43151a664cd505) (br 84 (k 5 7 0x2fc6d12e3c9065f9d5351331f5564b51f4457ea5) (br 70 (k 4 6 0x79228bb28cc72ad02a5) (k 6 15 0x18f3515628c3b98e28aed852443a57469d248a2ecc72acbf9a8a72dcbb2fe4228c7964882ad2d320cab40a942eca324479529d46d))))))
(br 164 (br 106 (k 2 2 0x30469) (br 130 (k 4 10 0x1dd025bc245d8b64918469294d914ac9) (br 154 (k 5 9 0xb793a668d98e6fb24a0aac304a2a092264a12d3) (br 58 (k 5 9 0x54cb46f20c9d13a29b24d3192a50658a65baa4c7649a765) (k 7 15 0x5f4ed5114449192548d2ea941248695ba774d1929c9740e4510c4491933b2df4aa51924e4ba93a9a36571152c952e14a0a2234cc9a68ba18481124968c240dc429364c952dd4308621c83a408a2326765b85399ec90e5091a5395ad942a5924509255))))) (br 20 (k 6 10 0xd361364548cf649b26a95d1b4a94d6c2504d341467b24d9e09dc2a46d67976152cf2ee2234aae8f9b2bf) (br 176 (k 6 15 0x16a649826a94a416e2811145a94a6c9229ca135d12e4197e1a47764b2a0c959676108f25b1dcd952869aa8a72ec494ecb75aa2aa91b424d11648d335) (k 5 10 0xcb16d3a678c149a22c90c92d4ee8485b88a062351565aa4408da54b64d5)))))
(br 20
(br 68 (br 106 (k 4 6 0xa918e4f88b44552ab13a60c14bf) (br 96 (k 3 5 0x13a469546d13b05) (k 7 15 0x2ad6e63a7408a288c29d31c1464545d3a639b4bf9a813b5596e454e8c335aaa2a3a91ac90bf324bb2ae0ab28274926cc14c75d43a13ed316c5da0cab31cc92fe6a124d9544488336517e64cd479228bb23cc718e6daacbfae8d320c8d2acc740a941464bd8e3cd0533077a0a3e888b68b52aaa8a88d1d4cf4b8d95f8bb2fc975565aa9))) (br 188 (k 6 13 0x1925fa6aa559555454649d446c142d4c12945ba48c71329f8fa06659b22ad529d2e21b2a5555152d55241511ae891304a91a66b610c1234d23c932d5) (br 200 (k 7 13 0x54992a6a7e60a2acb1925b16adcc0cd90ab2ec324ab548f33b4b4b616cbb888792a60631c60d746d2a5b22f0a94256a6c8a5554552d65a82909264d9698528db1256a9d1d4d933d92770eeab852aa4b53065a2ee221f9b2bf) (br 224 (k 7 15 0x5a47b144548a2609024c992a515264d94551039bad296a96b514b1a56aa0993350cf5a93252c14a0b542649d82aeab288a2ab6452a9a274d99fa2a608c92ec40a94649061894a2ad033662aa930496ad4d50e86d4ec5dc44888fcb71530315d25d355a992609a4d91794114b0534c67a6ac93b854b3c34aed153657f61) (br 164 (k 7 15 0x2d87e2a4c965a946d5346ab046aa6665cfc244c114ac9424a92d937414c98889930c5aa4488b245a9aac11f864a9455193350c30535596304d21d10532622968492a6063045394ac94245596aa9354b61166f8ba5bad45b9d48d15646b54990a75ab04d22f1a633d92294d315442f6ab59693f33ca5264c9829aa772166a99e1a576bf0c91a664e956519305528aad9) (k 7 12 0x32b05354c129464983711b25194a2aa2a6d13b5a94a9c9b284d749fad26789720c659066db244eaac8f96ebf52aaa27eab4ac772fcd947d038a8774545b5aaa432d1129b1f24ecf64941b485fad4c1324d335))))))
(br 14
(br 68 (br 106 (k 4 9 0x1169a93e5998e5fd052d1494e98305) (k 7 15 0x5596ec91e53a4c8ba9695245092102b34e89d37d92608bb050c74e8ba609541bec93060a364792a9b469a5a24592549d40f42487a90a92d3a0845d046fa82d3288d341863a375d2baab484a93c9695057e28c24956bb274bc83daeb0ad92226ca042047736d7655d24bf828638f4192447927592a5)) (br 188 (k 7 14 0xa8a947a6ca64c1244612d46918e698f2558d9144691860a20a691dc93365921e56a9d14a9a88aaa9413a83c952a51d555365920c7529e4c91860a2d091306e2ae96a2d552302b4b266b610d28296ad5) (br 224 (k 6 11 0x324d3282baad2a5155150d2848a264c14d5152aead464cd4a08a226a75295929684eb2464a960a1569a94a4942452acaa95a9ab49) (br 164 (br 90 (k 5 11 0x3045d0b63b87ac68d51752229d8230924288c2c920696a22648c2390818ee5d5959e4b94aa9) (k 6 15 0x2ac264a9528aa9ad04529565135429cbf2a4ea0615969d1accf36472a94d4c11454ac909d648ae9245ba6440b64510a2c952c143260b2d)) (k 6 10 0x2d4c918264dc45291452992609226d139529aa349225ad74204b28ee91655925a4dca22b2b254a8a8679865b5aaa47256964ab335)))))
(br 68
(br 106 (k 5 11 0x4593e5998f415548d1e49aafc4e92260c14229824cc08475064d68da35532d) (br 82 (br 64 (k 5 11 0x176559442acb369a3416da66799655836eee97aa685c5c8b2643aa9d7705) (br 84 (k 4 10 0x2ec0fb1b27479a0a66444bb45aac830eebf) (br 144 (k 5 8 0x511698fafc794445d9572d13a6fb245d84fbfcc718f3746d9631d374b49d46cb6d3) (br 154 (k 5 11 0x9d5993e45b4c6999e831164e9b63b9a6bb08b599b6ab31c8fa22bf2968aa4e3e8eac9) (k 6 15 0x325bf895e55911b69976469925f91e558bf3252d63846cff599165db4c599b6ab2fcc9156325222cd035d5b2a8f146997e96993851a65f91a64d948b4911a22c6c91a2d8f2d32fc8b5d))))) (br 58 (k 5 6 0x4b48116e29c6960b246094e8d0c14b8f24197ea9) (k 7 15 0x4d5565bb24794b53a1b288b25324d4bf4b5521b663a2e8aa74792a52d369145f8cf1669b9a63cadca30795991634a9c49c7359aad3a2ad22364df1b66fa2e9d649352058305141116ab31c834e89d1e582550a9324c11562ab28b0a1240b060a8d))))
(br 188
(br 106 (k 4 6 0x17e469a4216b52fe42790ea99) (br 176 (k 6 11 0x19234983710a5244f2848d25ad740f218b2d1f3654a506aa8a96aa90cf28a9ab4982324d2ac8cb40d5335) (br 78 (br 59 (k 4 7 0x414c134c828ea5298254b24b5) (k 6 15 0x60b24d32acb505496ec31ec82a2cbb2aca4d5cd2176559a4a91e4b62a60649831154a96c8bc4256a609321b445648f26c95253)) (k 6 13 0x4c87228992a521264ad4c1022a6a54b24a88d964b27372fcb752aaa07754afca5324ea364c18a83ca960a2d))))
(br 164
(br 95 (k 5 10 0xff354eb0b0b32acc35494660b3c549826a95652932bb099304c952a4cd9) (br 59 (k 6 14 0xab2ccc12645152a6a22b24308c73495264ad4648493256a6cb4c25c6f132ab2354ac28aa294c9217b56156b2d04091a4917451184695a9326494b0516ad5) (br 41 (k 6 13 0x1821250224d325491a26465aa592a5192469d45501fadc993254b050a92da061d4bb33cd22750b33c7eb50d24ca0ad50c7529865b952294974fcc3228aad9) (k 7 15 0x698de3059255a9464e145519335039264b75299305354414c942e224ea5a818c134ad43a9664686f91e51efc34869ad911bad446491e51a2c22c9f34add6a4c827492648b722c8d29cd251ad58216e5d86996d822ac624924c88a64184b6c952834b25351165bad44504240a945a9169d95631548ab15669265aa132295930520a649053244b85193751165bd9445155b22f))))
(br 176 (br 154 (k 5 8 0xb530493a9a6b67eb4969dcb24e48c9506d2a9091304a96059359) (br 84 (br 138 (k 0 0 0x0) (br 90 (k 4 7 0xeebb176b34fc970d21a472cf05ea7) (k 6 15 0xa0b25690490e65a1de764fe3e2fc6211ec925cab65a226c8c92ff6aa51574ad1f0c4d95d46c8bcbf5291432d113654b9519e4b88d3254152d942fd6667a7e60ad355))) (k 6 9 0xc12126c9052d592b8a0433cb3649aa468811454a4509d64860dc481528aa8a9b43c8da2967212e69982a56ca135d))) (k 6 11 0x6ad6460e244d571564cfdc921506ca88b245a93222aba36c243248d3a96a52a2a818c94b4ab45596a914a13b053250207a99234c92948aaa8aa8a952d9))))))))))))))))
(br 143
(br 129
(br 130
(br 172
(k 7 12 0x19b54c6135448b649aa64228da79179615613ca92545b295115308a53c9224c9aa514d54a964529aa2bc2cb04993549d2a661966d94a9944e92a5d91aa990b54d4a2044fa16a9a5475235826aa249f8c354e6a455a12d571228b25a53f2dd1540845cfd692dd2a4fe92b9)
(br 168 (k 7 13 0x5ad66952be65aa66795e5b8d933c9aaecb74b512a516d5a5896052ac10b74a90233d3f54e92b8b5430d3a4aaa632c9f42ccf54c46a16bb2dd4a6a9f454f0a527422db796269a3562a9fa8433d3fa4af24cad2ad) (br 180 (k 6 11 0xb5a6eb46d1873508d27d0b514c75292a264b734c4d174951328d5c8690f62eae4955a8a3a346929e9f1ff6530d5b49) (br 184 (k 5 10 0x14260b64b1ade61f0233dbd686969fa5aa2d246f5a167a7e363a1306c2b90cf29692ad) (br 164 (br 159 (k 3 4 0x594d953547) (br 166 (k 5 11 0x16fc09fea7d5c5aa9e6f932348b237d4f6c8591a4d94a8df44b7b63) (br 103 (k 5 7 0x11753d4516a5291256a44a9a2ea3a6b812c6a5a8a8db0ad9) (k 5 15 0x5946ca6ab28a98aa2ea64411446116491254ad528b34487fa952f85)))) (k 4 7 0x1ad4d457dad4aa6ab90c34ab829ab645375b89))))))
(br 105 (br 154 (k 5 7 0x5da568db0c5a9866fa9f5313f46cd65bd9430d1753d2a9f) (br 127 (k 5 10 0xa492a659b26397256d3c5a56e8a9155c98e59977171725692ab5) (k 7 15 0xc3252ac8a55651a28ac09ed2950d3fcd95f5c5594f94b2ed4f61852ab26bb2c5c619be2b38526ed0e4ca5cfe2f5316a6f986594a9a94c14553f8bd1c619be44d345245d96b852bea9e4d4a12acaa9cc3116b545d4f608afa94a2a055953d661bea5595552d44aa869b0b))) (k 8 15 0x42d5351cff147859fea74ccdf1529c90b4a95a64c490ad7faa68b5c848585949ff7f27290a16bcad36d2539129e5ad6557e52a996b6861749252d0a8e7f8a733d6e95147458be7fae696183a92b5bf22ea39ff931768d97cb7176b90835ba16959bad494a92858ea22d4eaa8bb2164e976b526aa7217870b3454bbafa529fa6aa9c5c9ab7d339ba84596d29fb0aaaa8a08946aecaf15146b1cb7528a925d3f4e8cab0a7d23555295826a8529b5492a43fd5951d2967a5c8bb042a521b2b6aa2aab694fd725c4a2b0a2e54b490ca20aa5215685baa494ab2594845ae52baab349326d48cf52892459822a549b4a7eb92427f96ead5a86d1e485a2e94acca3a536928ea9cfd432d)))
(br 133
(br 139
(k 7 14 0x286619392a4bb5998224d53bdb1c5c91212140a9440b04772cca8e1d763265db04b339828b5fc1e4d2f4ad735ed4753e72d305350d162ec6e2ed37c38c32787b2ecb62a6bb3385cad260c15372d4a1398a994c54ca68b19c5d9ecfe2925c84ee4d43b6accb6aeaa8da4c12863dd153b6387d284a510250926529ec6769d2c5cd59415695294354eeedf)
(br 144
(br 74 (k 5 10 0x2952e9c9bea58a5616d2aab4c64696d2ad2aaafc2e8cf228ff51d11a694da8a76b5) (br 86 (k 3 5 0x4b47532459ad555) (br 68 (k 5 9 0x2969697ea514a6fb246d14a84a74529d464952a98eb55) (br 50 (k 6 11 0x9332c5f29a35582290d353932849be34e9e6590452d2d34d4e590be65de43554e4ec60a2d6a2aed3324cba79beb9) (br 44 (k 5 12 0x408922e9be67a94c11b54d18252a9a228aa7d0c7609d4d5) (k 7 15 0x20ccb29e2fd2d84d2469de42e9be968b53252dcab8a5a52dd28d34b6ea22c5f1bf3bb28a8ad49daa92d2fdaab914d5a451304cf5a9aa3a8a4658c1148b4d3d09a48d431d293fcd553987424dfbfaf2169a7b252da4996695c5655755946d2755525ad55c9042ccc133d6a228da6a8b565555354ea4d))))))
(br 149
(k 6 11 0x18e45aa45359363ce4732c77b15564a5a182a69ce0b570b52ae5a2ce0a5257ebb1aac5a8a29aa76557929ac3b0a12a4c9c26460967092d4c3654e65d85aa9672d312d1dda6aaa9adf)
(br 99
(br 184 (k 4 8 0x16b534df16bc2a0a96ad2a69bf49) (k 6 15 0x9912ab5326aa9825569b0929adf20a3a92a2aeb6b176b182a6d4d8329b6334d323258358cd35394b57d5749d594eca6d4c60d8cd35a8566d6b325ac153586535694b50584969535bf49))
(br 164 (br 79 (k 4 8 0x2945a95752e12539865a69e2bed6b3) (br 74 (k 4 8 0x5ad2c84b4c2d566a9b7eb5cdca5c14df) (br 89 (br 132 (k 4 7 0x5656aa2cdd2d52ca59a705) (br 167 (k 3 7 0xc2d2d775356954d05) (k 6 15 0x69d5d534154b57c82a2ca5a9c5a636a9abe16a7fab3375a55f326ae04ba369ccdda7c0aaf9354cabecca999eb4e7e976b1375a52e968a99ff6b2d63693efc105b6ab36b55d3b8da4ec3))) (k 4 5 0xc914a5ada4b598684cb537)))) (k 5 11 0x4deae8da9779236a5aaf6b20aa296ae0905c29524ab1aaac254f))))))
(br 111
(br 153 (k 5 8 0x2fd734dc2ce6eb9ddd554fc9bc5445d21254b72ae6f11) (k 7 15 0x1573752c59aa60a5438ba6b0513562d172ec2cd4da4a2f3b8297eaa8ab62cbb4eea696882cee96c322e31e0a416a664d8358d539ba5a45c9daa62962e63c1696cb0b94a432e7f538b953909530bba9ae7172dd6654cc3b1935079515671715151d598bc55219d89fc5c8b8de5596eb3a5b4c4bd472e71754c61e1da636a61afcd322ab929ccbaa91754d474fd4da58b35a65b2b))
(br 147
(k 0 0 0x0)
(br 141 (k 7 13 0x33d335356920a649a6998d32fc9717e6996aa7cb6a634d2db9ad2b316669859972a6c154b4b6a68ab1c534cfa594f52d095e6d2372c4a93531a65aca65b211632660a96a965a8b33261299cac2e60a5a979b98b5caa6735) (br 139 (br 105 (br 159 (k 5 9 0x1154e4b7d4c948b7d94585215b8c965d4d47b6d2d33) (k 8 15 0x16f4ad430ad6596ebaa874b29695a5f39133b7a737713a908a59ad2141502bb272449761969f234c48a5b2921b89ecc3a589aa8b6f0b75954b4b296908eebb9d8812e497d24954d49ca965da96576917357ede4ad874e4bba18cb5bc9b03d9fc77c9aeea614519a5ebb486765943d9374faa6b71854dd295becccdb12b2e3c4fb24c98451ec9f5bebcb0a6e9480fc57c99fcbba993fa11893d96f4facb69a5a66b32aaa3a5aaf895e4cbb5bea6b99694dc414b9b7aa6610babb48676193a2a4273059a2aa290aee8609be3f2624f427b19c2551a2ec9b2cea663da13d93ecb1864fadc0bcb34874264d0e9617ebb52d6f99b0457e8a4d6c27f8c4986b9a0b5151cbda5eb9d65559d95f9595f243554de66615211964e569624d94a8fb712a33b51e9715)) (br 101 (k 7 14 0xc76cc8a9773354c8aa965dcec14e8d999862ee9fa84ffa99775a4c195cb4958b48f3514b50906e27a2ad90b945902c2ae2a8b0696116a19874bc3953b795e304a52cd2b54d8f050568fac1364a9456969f92b54d434fd5ec9) (br 97 (k 5 10 0xc951cb7a5a2c958fe735bcbb29632686c72973f) (br 149 (k 5 8 0x14357c6498f6f0b757e5a5fccc4a55f54d1663d2c96a0ab48b4cb5052fd722979354d33a494ebb) (k 6 15 0x7b82dbc9bd2f26b32ab5350c5c97e5b9922fea6b9aa2afaaa16f3717f492553654d5f45816cfe45e4ccf456969d8b3304cf15a5ca8697afc6794a8aad48aa857733))))) (k 7 14 0x1765665a4fa429accc17eb319b4d8b35dcdc90a6b5513b5dd7e675331d4b50c376bb4eea629e84d4d8e5949f176c5a9aa5d4c536a62b93e59a2b3307b2dc9f54e9e99cee4254d4f61d3b2ab339ab4c9094eb5855c84c7a586998f0953ea6a1a6acb12d59abe4e4732a4932d62e56a84a9253aeccbb18bf2ed936bc5dda459ddc2ed6aa5b7855977792d509a58bb2ce672b)))))))
(br 149
(br 129
(br 130 (k 6 11 0xbb1693068e9bd04d930cc49aa618ff53a7e29c9930db311302c4af2b8ad29cc55271374f937186a0a929dd86be57ca0cdd5f0b) (k 7 15 0x28f114a5272ba99c2d1b0bb52aaa4de374152c2354e5d8afbfd474de165254193a3690cb4a38c12cca54e8b3569725d8ff205b31676b53547294c185a7e42d3757d2d29abb888bb4b5378d89ccdd4b8aad49d8874f9862ae9ba7c586dab1d7caf37e162775751c9dabf3790947217378a8b793e57d1d458da7ed3))
(br 141
(br 127 (k 6 11 0x143413242d4b32e5423b85369341658b95265a9d4cc4254b5a42cd4da4d0542172b32965a2cca3cb54d88823c154b4b596bb0ab3254a52d41a6953ad94199a7ed9) (br 139 (br 138 (k 5 10 0x2bca197eadb64addcc69ae6cb2ba9aa8f3752c9ba975120a5466f11) (br 93 (k 6 13 0x14b34c5b5955dcdbc9a66c19bc3793c8f20a1ab6b5053336d839b88969abc6084dc9b6b50d6754d66ad87b2d4d536ca50ecb9d7afc9b94954da72f) (br 108 (k 6 15 0x25a5099282a87695dd5b29493a96509925facc25eb32be0a968b35f91a7b15259a2c54cc212ab3304e62ef6f63cbfa5b4c57966998b351c2f56d33b78af23f1ecb182c3) (k 6 14 0xa5982d3143412d2a0b24295a66d92d284d354d665198665889304a5478691dcb7966cb4f9434dc59a86529bcd35795b2bc77166a12a65e9d15bb795f33)))) (k 6 13 0x1732aede378b9dbe6e4dd1e2cd5e4167e4de5e9d4cc93a5e14288cbc8f2fd83166af4ce6ebb19315)))
(br 127
(br 133 (k 5 8 0x196b324c5054a5069aadd8c1ced2a6ab6df0a4cb6eeaf8cea19bf33) (k 8 15 0x26aa1594a0992cb364559be356665d8bb5a8c75f8752d4d964813284ad4bf59a9abb366aa2d4a74cc6fa66b314e6ccfe5b1104b5666da9b635d94e29cb35358e2ccab3667f052de519be18ca110cb52fc4397e9328d335d9336d831d974b5bcdf146d9aeed231c2fdb35cd274b37d33ad86f14ea12d4177878296a5fae61425aaed732fea6a19052d4c92ff26c72d6d3a86172a8cb726adccc4cc6b968f29496adf59c5c5a85d94a96a52b52fc53b262321))
(br 111
(k 7 13 0x6155b5a509355450a126ab52d68d5994a9d166619a7330d35285aa8d3330eb6444b5a229a9aa4d1a65a94251ae42eb2d66bb25a9b97e64b640d950acccb9baaa4e56a4dd8b4ed456988964c54293539697e319a650c52b4c731b4c3b49693d8d330eb634d41a68d318ec98ac2d3f)
(br 159
(k 0 0 0x0)
(br 109
(k 7 13 0x13749d4723c1d452a8551aba8e3076162d3793d7cbf0b52ec57cdeae4de4e5fe3c9bcbc5f9930e631dcc455965a982b30892855f57a8cc3014e1f2661aeede2ec6551562d09b9dbc63ebc32f06d9a8694d7cbfa58c733661dbd4b30661d7cbf938528b560b268adbc96a6f5f2fe6717)
(br 133
(br 151 (k 7 12 0xa144463dcdb360c284b959973504bf5d9562ccc6af2825fb0c9da221cc6357d8c30d928283255eb32acbb9bd5c64eba9c8aeb0284b2b9b596ae292aba229db1c9cddc60c266e2f6b9b3eb3aaeb3142a5454c14ee8ad3) (br 95 (k 7 14 0x60b4d7b4cc63b1eafcdc34d53638c3bdd1ccf976afac6999861fc9c326c72bcbb58d26a984b77e458deb3e4d5f58da661a3c141c9ad73759d5f60d53639735ac8f19f2bed6b3e4d8310c639396bb19ecb5b4e9399d43) (br 199 (k 6 11 0x3244b4de9babeb32bf4354c2bcab57d66c199f6cd26455872718b93d8c5956babacea38b38b9174de2a23c9fc095f45d159cb4c5993b58d092e845c1452a84ab22ed35791e2ccd323c7f27a42bb) (k 8 15 0x49986c72ba54a2a93eac7318363dec939568b58c8accc60b0ab489e39b028ab4c454cb69976bd90551d5b0bb6994d54cd382a5b9f25aaa95350e0a4fab8c72aaa0ccc67d151f8734559633b4c5b8b845f3eb324d5308f4573ed3166b99a6bb196d7ccccfa77579b93393abcbbb06426663054d4542ed15538c2b4d05ae9379996aa515d4e5a696c4462c6f35529b1a136b14aaa96a54a0a5a5059ca2ac9ab8bbdecd34ce2e414ab4b496a82b1b0699a94b52ae96dacb4ab68ab264e34ccb2f6abdcc8ad0e8f5f))))
(br 105 (br 138 (k 5 10 0x57c5cd379db2ab6937a2d445ca6f111965749551d712fd5f468cb274b53053e2758761) (br 96 (k 6 14 0x67504b70810ec9d4a8b2398ca5bca74cd5a9f0b728ede7f11a61e3c2ddb23fa665dafcb79765bdbb52c732ed6150eeec5d7c545456ca232f) (br 89 (k 6 12 0xb9a76bb89c8e6af0735798f2f27f26a5a9d3320a2bd2f27d4a568b7cbd4127d2ad906f2dd339c96b27d352dce632e969d05d378d61bedeaf8a9dacfe276a9dbe5e4397ebb) (br 180 (k 7 15 0x3aa0423455828eb49297352545152db7857a9c40b6493ae96527d2f9c8932fe9625e43a0576a50996855f52422d773b9782b9265da255e5f89c4095a4a85b98e64dbd811845fd2d5d449763512a4bc632549f5290c13aa5408ee9a92a510af186de186ba39a960fe4f25a6152c935297c3f8c2399514e8cba592694845cbc775d9866d) (k 6 11 0x1771125092aaf15e5696a5ba7c5859b50eeeb5d7c9496e5dafca8cbc5f93e5ba5faf0bf2b9772bcbfa98a72753e97e842ba96ddd392ed5e2bcad2d4b76bd3e515519797f93))))) (br 101 (k 7 13 0x5a4c7ddc57d6c7b2945bd3331d5edf85789e51dbd4bc791e5bd33af93f3713e479371bd5e5dc6a94aa1afcb414a6d526dedf96d49cbbaf84259359dbc4d55f59b1cde0f2a311530526a9b1d3e0e2a94afdad35598a151aa76f2877b49d5f05056a7d4627d5f4595f9988d27451ab4b949d5ec9) (k 8 15 0x4cc57b6651a86a9c14a989bcbd0513351a86a74494a8aa8449b66a993729515998b9a1afc28d4a8aad44dc6f24d355c98215b2f172a3648339476f28228d9f9babcbf143bbd7e6616a508c7e4d3337abe4142e4f6a15785acdd5397dbc26afd7667c5febc8aaa296d7cb5905285262d66a64dbd8e36a53b2284ab7052932d32541292bf939431463556ea1afcd396e2a66c9fd476f24e51a7e96b30f26496a0beb750c9f59a5e20a5a9fc8f4bcf657d331b2a8d2c5cb262a4cd7ec3))))))))))
(br 129
(br 80
(br 147 (k 4 5 0x2ecd9169379416394d56ec30b) (br 141 (k 5 9 0x26b1751c3dadcdb2d2adb0656e82a6c2c506d2bc9475cc54526825aa744ee82a791ad9) (k 7 15 0x5e54e6f9795754185ca535415332aa9a9aa51c88d4d5f4ed355a485aa66ae854a3542ecb9dc8bb63a97262233b2e75f4d5414cc28d76c596785851b1f6f9de4d6657d5351d11504a92a29926ab926b6928ebab0296a967fca4d9ad8a7d4d5f4d67f172ba28335b48b23c9521ab355c9414d5b257e725066715)))
(br 90
(br 92 (k 5 10 0x1fe9aac29d4cd2908328cf64393b4f9fea3a9c8a847cec5f54e6a63aec9c97f2ccaf27d8f0b) (br 74 (k 5 8 0x16e4b966609a6a7252938798da2a9d0c79d9a70b) (br 50 (k 4 9 0x13f25cc103ca2b694e642165599a869409527d) (br 44 (k 4 9 0x1212ed334b49fa9b2949c6dc6c56c2d15) (br 38 (k 3 6 0x490e4691e4a9182ad) (br 62 (br 138 (k 1 1 0x139) (k 6 15 0x1215e55922f391e4a94cd2d13a908ff29415271b7110c14fcb3a48f31b0925489734aec12692488729c8f2348c7409530b)) (k 3 4 0x974fc85ad2c10f6b7)))))))
(br 130
(br 147 (k 3 5 0x3798eb0a830b) (br 150 (k 3 3 0x6148ba7f49) (br 141 (k 5 11 0xc715e5293ac1132b72f3151aabb1665d96ed916e8598e5d9f4a5a6a888d0a9317b0ae4ad) (k 6 15 0x59e165db16a08cddbe7618e579765ba94d52e4ad29689c28b93662a364a52b4b9566b61122cac240a6b512b2b0d754b2baa5ae4ad608c12e67f17))))
(br 105 (br 86 (k 4 9 0x1ad669f983174b51b444a093f21) (k 7 15 0x2dc3c87f2dc8b9beaf2ed1215e5b976892c90b1f4a737ccaa513552d4a9115e26d76609228d22e296428da169914a9aa5a859418d93594a2a268a54853532a74282a5515358ba228aa52d90a78ba16505539085bc5e521f6362dd324e91b2cdb29514aa292a8aa7e2caa2c5d2146d15a591753c9929d8e1955525515b086b54e6ab9)) (br 75 (br 141 (k 5 6 0x2ec4569e87176db2822ecb952e9e29e6f2e55f0b) (br 147 (k 4 10 0xdb0b4d055d4cebe4f95ea7c2cc3aff3b) (br 138 (k 4 7 0x2e45c9526cad2a0cd533) (k 6 15 0x29c3ab6554e9e6ab2aaea822b7355053a6fa661727b36cff53c846f8b4d047fa9cdf90ca450652a7a670b)))) (k 5 13 0x639aa608592a5495c8a92e4c15255b17054a24992b4b9c2ab69f98236c45270f64893b1b))))))
(br 141
(br 133
(br 99 (k 5 9 0xb921e5e5fa851132c31863359363dabc4ba961565aa84af32ebad3) (br 109 (k 6 12 0xbd9cfb99bd772e76152ca7a9643050996732ed66530debbac2db98c37a96b0a0c41e0cd0a2aa6aef33) (br 89 (br 174 (k 4 7 0x95424992d4ad16a3f8d34ed76a12c284aeecb) (br 179 (k 4 7 0x5255161484a2e99a853b444cb) (br 189 (k 3 4 0x14f4cca0d8509) (br 194 (k 4 7 0x2854f2d54b5e4acc2439976a5a2b17) (k 6 15 0x6b5c1254811514ef4260575a6ad245d414bc5152d446b2b4ac2dfb4f6b4ed7fc9a974915eb2a76968cfabccf658b5aead4afea8a97935a6938f))))) (k 5 10 0x45c284cb2ee2ebd917b3aba831774562f3313ed3))))
(br 139 (br 103 (k 7 15 0x1b28888d27c892d8732a51557acc7b15e5b9669b05bdcce6cb15fc32ec4b5112ecd920a5a992af598b365e4d8317e6496a1925a97f83568bf4a89dd7581192a952d15b9a8c2ccbb36d7e51515648a315edb2ed6b33) (k 8 15 0xa93246094a5c9a654941204a5649415fa24c18bf2d4b32b85eada8ea10af5184fa8d06c9911698a12bd1156d667f0733074b11a4f16a50a8315518cb36d0622b052d4a11965090c57a2a549fdc356d6616a5096fb58cbadacf261964316a579665711557a5a6b1fc5099635dfc52a2b4769a74b7b26308c9549418accc4fd5b12ac1294528fb1551b262fe6656c8aab65ba8cc1e4d334184f92b6f52c73455a62a5152ca8aeac41515d99b766ee6457276f282b2d6c8accd66d908f12f2bc8f409526da0cb52ff061436f1434f1b32f0892e60a18c7f50abcb5ab2a0afd66284b52fe662fca795e97a05a6bb)) (br 153 (k 4 7 0x2caacb3c486ef41454a4b02aca9ebba7f4d) (br 138 (k 4 7 0x16ea94ecaf0b9d05535d2d4c9) (br 93 (k 6 10 0xa5224a10fa5096a7315e53142832e64191e44942a30bf58d428882b4de2ca6a44a654f57acc67a225091e5f95f83) (k 6 15 0x20d6328c5a932b311e2a23e8be1dad55d264e62984456a91274992bd662225ba762f966b526546cf0398de692659e952825aa8426566132b328d9e2824cb3dabb9851886298c74120f0689))))))
(br 133
(br 139 (br 153 (k 5 11 0xbb32c65abc5fcfe166cb64daf5ad5e5acaf5fddc9699657b0457b3d15) (br 165 (k 4 6 0x67e4d53049a3f1ecfb1c5ad7e5ad514ee9ed3) (br 105 (k 7 15 0x27665b1c6714aaf0c750926969962d6c1b76bdae78f0cb9ca2b5f6bd4757e4c5752d327394558e30613b714a64eee848731966163a2bab0b35ecc113c61ae92d514e65d9418ae7c1678f67d5e22a298f6c0e7c874f9652bd7f87) (k 5 9 0x15336c2a29ddec5f8b9649439349b063055ba98a15952d4eccb2bd66c7)))) (br 169 (k 5 11 0x2d5090bf99eb5426ae969a65fd09a58b553d0936e73291b733) (k 7 15 0x2cd732e6bb28ad33724e6c2a594da797584c9d2d0bb34eae34e9693a9ea0ca451d52599024a9294b52752e9224e84d270a212b3166b5c9d154b6f649d11e197b44459cbd15c18a5a7329455a6213274b51149b1c157598e6a5b1c504c9285092d58e9cb4e525a49db1e4e99d748a9616e64ea5929456e649d1145706684a153515444b3cb666db)))
(br 147
(k 0 0 0x0)
(br 151
(k 5 11 0x6cd4c60cdf54c6c89b5554e5db4c2deaf29f26a98a72eda6b39dab7170c72ee2edb)
(br 153 (br 132 (k 5 10 0x142254b519546ab34555566285965dda71712a5aaab21) (br 138 (k 4 8 0x686c2afc5d2122f111818bd054d) (br 166 (k 0 0 0x0) (br 144 (k 5 8 0xea5bd95532962d576649a65dd656d9971719741) (k 7 15 0x36cb38af5f9025096a564d909d5ab166b12667a6c2bd7e5c96a0aebf19d4128d42bb06fe4d955b6d6a999bbba72a8d2d66142b5255550a12feee5716a50d9429896b3ca5518ce195822a55d5fe7eada345bd05b60af5049f2dd662bea8a83a9556b62da539b3615251162c6ddde7ea11a9ba9723297715e9fa28a9576aac965818d66bf98212aa10cc495445f9cddc65af66fcfda717))))) (br 109 (k 7 13 0x2ae9fc45152de1925aa5a50a8e961425a992a39f839a2b7324d5e14249d2d7652cbb5981fe33ee7895957751d2c5cc8347afea7b1c51976af15eb39d93f5ed832eecd99546d2c454b3c495ea0cef6717) (br 105 (k 8 14 0x26aa49b294c44a5c546ca8a968c2e4d214b4d9309655153513e60966a7ae85ef129ad44aac44b48b2649b3418a85c993156f88aa42b2a05760f64fa54b52942d54545555c4cec60d1d350f66fb76655694572632d93ba8d4da5679caab7728e9cac29f87fa7ecb37f0651d39b9d969613e7fd74df2ed2d4542ccc14fd1511712274d94548aeb53e196933fc9f556ee1bf495cd475549fce561b2d2ed6177395fca58bb6576ebfaaab30bb52b2a5aaaabfddc6c976a5b04c1cfea717) (k 8 13 0x1215dc451520b4b050a0506638c72a52128d26484acad6bf83f946a12e5bf9316f66cb5ee496b3777c999328d8f5fd8f8710564dbe67d2d6636eaab7d7b52ea6122a91b4d99ff49166519be2cd762cc59a8c41946a3b7c59aee96a109e309518a847dbd76455be2ee8ab64b9bd8ad2e4b3166c718e59aecdfa5c146f854966508812cd72a3a5b2428cb098ebbb79be17663a8505166c9a5d6c6faf6908b330464cfccfa5d4d9717)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, true), (146, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, true), (146, false), (152, false), (158, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 0 := hmem (159, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4.main
