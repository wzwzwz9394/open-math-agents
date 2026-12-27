import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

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
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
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
  have hn : ¬ Goal 115 238 f := by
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
    ClosedState 115 238 (0x140080000000000000000000000000, 0x1088680008800000000000000000000000) ∧
    ClosedState 115 238 (0x800140000000000000000000000000000, 0x88680088800000000000000000000000) ∧
    ClosedState 115 238 (0x8000140000000000000000000000000000, 0x888680088800000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 97
(br 130
(br 151
(k 7 14 0x585513442a49538922609a37123aa28e45d94e458cb29d1f46d37399454cc4b91669b64bd47ccb47858ac34932e1a1965e8e68dc9d1f55d372483f9162da6e52d06770dca771a95411c6988bd0248d9c6a511e8d9c63d8ea4bc48e31c7896e47224f4524e53c6c8f1a298b8ee22b4a91ec8d1d68335)
(br 147
(br 82 (k 6 10 0xaf47d57444458f2cb166670dc698d9514914b891458fe8f10b2ee6e4f51968d96a78cba184bb2c8b42cbb8f9cc4785ec4d374ad1f248ea458e71b) (br 88 (k 5 9 0x22aa295c651cc28a5ab7a3c53c6c9b8e620d1e8d92d576531122239) (br 136 (k 5 14 0x13e5994e57a24591c479214b3aa2ad24495344998a8a3e574ce6e39a36a9) (br 154 (k 5 11 0x10aa8984714c453936c12349114e5db445e95e1f63ead19614e972ee6e39a36a9) (br 172 (k 7 15 0x5115c54982bd15e69152609d4549a6419ba5697a2a4ad4dca725c7346d822b5a25d0289948734d5226ca720c516095a2365d5e80ca09a22ed8211d2e994d30f552568c12b4a95e85456982548af2a57a304bd2b42f4ca69aa4ba270a9969b22cd5e224851f4a95e9bc3055e5991d1f5522a57a2549b29d5a39) (k 8 19 0x8f95e53ab4c12a4afa36bd1665795c75176a58929b91e39a361a4396e706858f94e63a42d611256f4dc8f1cd1bb891fa6839ab4a91a6a72cc4194eafb58af15e99d3c579b3911aa94a377b0c5391cf8a14f5f42d4d0d356916549765792e1ad4f6bd981da9cbb2ccafd09bc99abe859615450bcaa3ab8a9a2ba9edc4579a49caa2576e39525a9cee4a8a2a9cb2b0b11f4db586a848b56c2b1a2ab791e556375f27a48a63715dd1d537425d15a608c15e8ae2a442ab4c10c2b0982bd378711856128a8eb04a8a327ca44bb7d))))))
(br 143 (k 7 19 0x46e224ab4d6b20c889764b652216bcd15638d91b71841cfd3d4ad6b6a83296cdd2341f1bcd35cc6f570b5a573f3b8a29de6767236470a1ac70b5ac7b56d2b9f93f51976354a9698a2994a2a2268962e3356ae8a89ad5d77968bb89bab9bb4544e3697133a892b858bb46d3363cde12ea9888a99aa1c17745ab94642c7b2ecb5a8e7e4f488a6b4544e3606f4590ea928e6737266ab85f53cf944e36a7) (br 155 (k 8 17 0xbb28eb33f17616d4364d4b1ccbb28cbd9fc750d4d428a97ab8fe519771910b2a5974674606eab92e7708f1627eb6049c1b76438663a9f277298772f846aa4bd2c4ad718a327d4e10a7f13f64d5b19a965b59c6c28a97a59463f90b2634b9f8b2d7c8d4d5198dc4c55c974d63655d462ae9ac6d3942d45b78acaee89c6d0b0d61da8e7e12f19a5caca58b62ae7723c5b1fc8311d4a106a55e9762951158832eaeaaa564652b344571bade8b256ad8467f11c95a1c8cb8d524ad460dc1f5bca346d4f33) (k 8 15 0x8f23288c6ccb42c4e6369ac4c5991699886398fe579336997343ddc28e9626e6634c73222a38d8af89a9c2564d9bc5b14f4b57e66698d38582dd2e276708896c6f89a1699841a968d8e65d8958e743699dcb9a968d8e6439a6372964190e6995c20cee67bb88f56c4b53571a1a47c4d1b0ea199417c9c72b4b888a6669cac4a52e69a669a97a95c2c95a6b13b3cfc34d4b959c60f9949ab2b256e39f8529ab4f5bce354e6618734d3633d3d5b29ee329e3757)))))
(br 105
(br 124 (k 6 14 0xa93bcad2549c8329c8f0dd3149f4194e4d851cde5647c452114ead91e11f3726d2b88c6c93c742bb0b50d271ad2b26d526e8af2a5ab1914715f4f95a4e4191e53a8715) (br 134 (k 7 14 0x2eeb3a76a2a3b2b50c2c6ad374a1ac45155acd2a6225ce92445299692b28e77370ad267373b91e5dd674d8772bd4f4f0a9334b14a5b32e258e3d0229c97378a2ab4dd334b1888479369715e9990aa752c7c2b4a94089710aa752895a6e56a0ca723eb32f) (k 8 17 0x53d3d2b159296aeb9a926c8a793a773703b14502273734dd4a6ac7cb0a7a9582ee6e7720c8f29eb227f1f4f52b378b152c7423ec2b8a8211a915446194cd42ec3fa66ad20c8f4acee2a5b2578b0a83455449dc6e3f1906ccdeb2526d637a6b250ad418d659cbb3b91f4787753c844a51b95a864653f0a54194f3327e3193f52cee1dc9753c6c4b94a5694654a772b9b829e66276c5b46778d91d4ee5737ab89b91f2b26e95c6e8e11e4fab4bb2c44790e6b2a44f8765cc9ba4b0b52ecea726c94967a28d69b89f53d0c8d91f2b938ad225191454f89fcc9124874e51521c586cd1521bea0425d4750485c668a730bba28a7c5afa8f133486b645921c58aba7f45157b9c9e169dcdc29d27b9a6e8cca455d47a28cd98a4e9dc6e3f1109749e564cca35392728e93caca747e2315)))
(br 110
(br 134 (k 7 17 0x38a5caf29ca31468113465146409d48888219d774dc4791c8311e9738833a2cbb2891911e712c8d22ec975889721502a50249c4892c48152a344b94e1dc3f23e9722c692bd629512e579462154a990a5388c240894ab2a54751228c9f2bd32cd) (br 136 (br 141 (k 6 11 0x93afe89a3ecd94e6f08e3b9665384cacc8b28cb787176589465994f3713f62d1e3b9169596653d2c4d94e97) (br 155 (k 6 19 0x93adf9306b50c7b32d3b939cd6958c3f96c95d5c58aae53a5caba2c23e7ebb17645aaeb4d2ca31279a9f228e572d11e9fa563b9961dd4f3312a668ee56a5721) (k 7 13 0x12728f1312b32ca793aae2bb1332d2b50e7e15a5194e6f52c5ba792744d474fd1e19647a9f2739d84908abd2c6f61c834b53f999334fe1689899d3ccb151536fab9aaa96d0ca1ace9aa8f1329aaacc51993a3f29))) (br 124 (k 6 11 0x56963294942f5465d95e2bc812464f1310b5ec844861699c7c92a6a90890a62bd47e271b26e94a3f1d0af449321fcbb28caf568af2058b19) (k 8 17 0x23c23d626698a3e922409334546c969762ec974b537a5858cb4cb47cd9938c58dca4287354ecb7d1d7a4892a668a1a3f355296154d45a688fa9496af6ad94c8452d1e52e6e94862cde371d0912c6b2379615294956d3d1bd418d8b129a9eaaaa2a04146cd1f5037d15a6c98a6f292aa9b210681c08aaac722d0840b654932ec236439a64412c6a2a52926ca765149fcf5556b54d40aa359949711c5412c220aa230ca66a2ec5068a40a6f2726f3324e9bc6e4a4745e91ab8a6aa0a042b64e97a3e8f08325d4b61d555291f66ca44d9671b90c2ca58cb55c374ed2f9994f8da4210e9ba8c7f25cbb2bd7b2532789c6414f4f4bd27948a732d1e8d9595953546d1d24e32e8e97ca62715))))
(br 140 (br 70 (k 6 10 0x5f499a968dd3c974dd1f4744b8cea786cd1c974bd378d95e51c6cca46aa5ebd93c4c9d95e4ee8294a3b0d) (br 65 (k 6 12 0x55c7f25d33435130a529d2e4bce63f8a7486673709715d162bc8b99c7c5e9224a9326295a2f4912548ea52a5314d12b6228aa5e25c672be2727) (br 55 (k 6 13 0x549368b2eca324429c8123ca35e9a21fcbb49d5b1124f1515a9d9398e91b8fc2c4394eb3a6e93c4c8d8a9354bd7ca2a2434b17a94c9d47898519768db473785a5d0d) (br 50 (k 6 13 0x28f1b4cca347c8f92abb26ea392b270d98d947a5a4f130d9899964aa63152968a93b8dc2c449b24a9225688954c4442d2f49d1552d1b5497642d5e51a5d0d) (k 8 15 0x28c5992789a175f226b394ea38cb4551393a5f4b222a5a662232739911519762734b1cc7f2ec2a53e9d86f1b4ce164e54b2ed2789cdc5492d4752a4c8952a5aa5e92751d2f89a2a2948daf622296519768db473706ad5e8b1f85a5c5494721d334dcfe222a723ce64dd335ed4628e9647d375d8549771145513939274ad3724f1b47d2f454a3ace9ba3f1123f0b4b91c2468e5f4ba32d022cc658e259d2d731934b4e64752da5a4e5dcde228a8a0a23372ae3f8cf4f67c2ee6eb9e2ca7a3e9bddc88cec99c761613ebd9fd4b2ec9ba8e2628c91224992a4bd2968dc4d151b25297b1111b9b9458fc2d2e514342993759a66116a9244a57193628cbb4463e9785492252b8c9b939962e67756c6b26ce332e168a89b27d272ed4b28e2644d5b47ce324ecb26d2e5b))))) (k 8 18 0x17d28e40d0499594b14a42d8ce26b375dcfe9f95e2a3354bd4d2c4378cd40ca42069a97c964f130e38fa5629ce38d871cfd1b29d1f17a9aa5327898b1b544ae8e97aa3594a61a11e53c9d1b44e222e64f97653c9c1228938d3d4ae7e4aca7938a78dc74939468dc9425445a569fb2d5255d1b528556172746d2d4ad625397651c4447d1d46d6232d5253946f9162b794e4fc7bc98b65188923c775d935234a927f6d49e3713095a949f256a928e7e23d76234a7444a942e370d9b92b4851b05b93c4d2f1461c6545b2aba8b274ae22929134ae422531349e3a97853c45278d8a928df238d1316f5894a831468f29e1737a59434fd2b1973728a8ec7c93aae8d92746d2b9bc44f9045a368f589765494653c2e8297)))))
(br 102
(br 146
(k 8 16 0x14659976b99272cd5e8fb2499a969b9aaa1266dd176d314f4d94f51c5195262cad1e24e96dcc2ea472b18b4f9b869a5a64a47736154fa2825566c925caf7193351653111375d9275997b1b12947ce3889ab1504b8ae93a6c7709ea6e8a6aa371f4dc4f946e35e93738d8a26c77316b5a526a94385c7c4bb0ea390e18e4ee3578bfb2e9b2a71f1dd375b92926e5bd6c27c861bf2651c2c938b74dc6e17523224df4b10b43a8e9bc6d670f1426e9116989b1ee1e354995d8990b49d09b20d5e9b946509145d6489b951aca8288a3aa1214952756638c2ea22b35484d8ba9d474b305a8ea54a95bc345d86752d2343ece2e7550e3469ab5f2a66ad2c5ea9a6aa530f1aa97c8e8e1665155e48b252d2970f938bb43d234b4a2a1e48b24a313aa2a36bd2a52f13)
(br 160
(br 135 (k 8 17 0x26c4d984531ac4fa879704398c9713ccbcfc9f50d364728ea197c9faa616f53a1dfc55d4725d434dd9c869aa770b794a368690b46c94a369bcb82dc97ad8bd2f96d1f4e29bd484cabcc915ec527ca31365193ec10c14daa460a86c205f4e9065098a6f136358be50ab63721a7dc286b4ed1b2224c9f294c2c20506b6a224aa92435329b56899b067b1f216284974d894a3a889329b52cb5a7aadaaaa1c2d5e518ad274a32648d4747962992234a128c40ab5824f52d4c51d5e90d4c4972648d54b8c11f69a4e85a7d5a649114a58a38cc55497a38c995193f5bcdc3293e868ee284a92748d325c62dd36569675553d434a5d0d373786f1dd3749cb70d9495556756c4e9ab4343471cdc5210ee310f5b4dc6e26f114b462c75294343fcf48a38d6756c85a362dcdca6b3) (br 124 (k 5 9 0xd33749d95f2914393a664d65696c45211925862296c7c37479514c934e231b) (br 133 (k 7 16 0x1473b9fa8b1f0b38daa29fcdc8da7f2f13b9f95ea8cad3313b8f91b4fe6ea593753e4e9993753d274ce56a1c453d0eaa8ce4a2a9699a4eb1a9e95a87350bc93b115f535508b32edba2eda71d0c14396e4f64e468a19bd2e2ccad6e8ad4ad554f55b69c8415a62a04996e88f8eeb7214bb2bcb36485b9931f4dda729) (k 8 18 0x1674759d3f287334e5371432ecd396cbc15eb72a55f544531867e1d48b325a699cac9fa664cd359b886ac22987f30a6f3f52c9ba1b33958aba67610a7de5515092e64b8ca197b95a9e9d2673726ea7d164f1127e95a6e97a7299ca4515351dd439ba929592b51c69cbe1b2127e99895575570d64ac9ec2718ada76d348c20d3a4ab268a34cdd13a51982579a6afb244da864dca36989b136955b95260db4324dd3b90e34d6e9bcecabaa2a2857b24dd9f8d569d3e1a4ee531f28a5153d91a562dd234de6638c6e89bb0abd2643950e342556e579665097b7912e699329d1a66eb16231d049b4d2726c7925d5a0ee4db4c954f8bb25542519924d5662cc755489d5157a4dd2b28cdd628c12b460aa4508975699251952d386a531b))))
(br 153
(br 135 (k 7 15 0x9b46c7b111535362da371f50c4bd3b8aa8a9689b1eca28c67f20e2286c1c83a868fc9c2637b5b4c534e0e52ece26e87470f671a1613250ab4a5324a91fcd34da1d3705798d3f1dc15cee5e93d3621a8fa6c27d6cb69ba9685adc26ca98f9c638e6ea39375b846a955583a8c5150d4da96514d546e3e2dd6750eb693) (k 8 17 0x236c94b42f66e13a4dadca3284a5136bb2bd921274a6634f2c294a372b13693d0d1f15a51a568fcddba25aa3a3b2b28f4349c8dc7c5d98a08fb2adca356cdda623e9b9c76547647111aa176a126b915c531698c138cbb6489d585ba246b8b2438e46a995abba8e98d94b0b167196f2b6a74d15e5ea4ed511e71aa66acd6424ad671c6a29674acaf6526e71a8a6914264a5aa29c69b9ee223244dec656c852725b1f7cc1c2dcad1aa8ea864648eaa1526aa84b796a5209356c4529474a3294a90ee43a0eaf2dda62ca348f7114a51d22297a528eabca96e87741c2ba6c15d534da6ea1aec1ed36a1b04445292baa634add930d11b20e6e20c8b554bd28caf958a10af215a650d5488b74a1d2d378392746d1120c9510a50a7688b74a1d7d370b))
(br 167
(br 105 (k 5 10 0x16c7f28c45ab64c5765798b1d24e8abe51b25683a3f0b1525795a28ac2a88c2508fb0d) (br 110 (k 8 17 0x91a26b7aecaf1135d93647d3785cfc5157727176569531b11b889118a9f228ab317c9b50d2b47e162eca928cc52be0e8b14645942488e24a6a22bd2746c4094a629228b88a622916f5d95e9f89b9390b236362849f294a3314a92dcaf45a5e3724e578711ea8a1ccd241cfe2bcc3d5d6928c6d5c48aa1a859fc508e2409a545459145d847aee4e2ec738d852953271072dc669baecaf4594c26c6793a362747f2b4a15d8a92bc6d15e7f51459a4516611575153a44a6a5793e4892d4e51520535235425198a28a3fa74af28c8d5b9527d13f49d6e27f0d1cc9d57a3622d3f46ca36291b24d5a99) (k 8 19 0x6f2949944d354450d26a4986ac1e2a17ae32051b4de22204d51765195aa1a661a23b0746c4cc4d1b2d11d50e228385d8fd433061a46c8c4a53f89a6e96a0e988bb57e3e42e4e0b72742e362ca7cc44bfa524aa6f0b17657a370d4589b38c7711ab316e8f24e3f8e69505796e693e6224de162de1a8b1492d5a48d8ef5f16f4b4dc1c6228da1a858be9ba2c6e2448525aafa469b1dc5e93ae310d45a3c9aa7a9689d86a848a2ec7f1cc91a1a8b116af26f1b29849abcbb0cf1b1cc7f4dc2449d88a2a86a2cc221a8390b88aeca521a88942af2f5322f44c5769d28444e5aa5abcfac9)))
(br 174
(br 69 (k 5 9 0x9bca48faa2a2a370d3e425aa5a854534e3a86c1c4b45d27e4e46d693763f11) (br 55 (k 6 10 0x43d1f42d1b44ca893b1123e5fcdd52e169ba2729222949ab0d13544d1b88a5a9e8815c4915451194888942953163a2232d46d294761a99) (br 48 (k 6 12 0x4b48d9c64e8c9a2c444c49d44d3738c9f2b61f291baa2992949ab0d05b1fc9143d458888f2dc9d27c8d32489abcbb948953163a2bca92ee1a99) (br 166 (k 0 0 0x0) (k 8 19 0x48ca4489f32d544714351d1a60724e84aad25485294a32bdba255931121a8ea8498a7a9ca5a28b655449d8888d52cf942d3715e8db2440a2244531569314f5375bc3e5228b1126e87ca4d5869f494a1a59487a5b2927622444e2a88ad2a4c5325224351d5090f42d1b44cbc945b2aa24ec449b9f28da5a898ad2de1f2922243e526ac34fa1b21e1455126a9e9c4c17c894ab4bb2a4b7324bd889293561a435911c4912855110f4b652a8c4532291924688d4d9ba25c94a5add222d35688d6294244cb2aa24ec4464a6e87ca488a526ac34fa37028ab4b72f50644471698af315ba6491a4f51d5091f46d0f44cb293aa8c44649aa60c34264dd324c15797656ca4fa45192508a28ff1169a6e4c53d87a5a51460b24d58689d27cc52bcad3065222729434b292d9493b11222712f75121a8ea853253)))))
(br 76
(br 195
(k 7 16 0x7ca0e859925796f212272d2168fa868d90f4dca5324a3316272927e09734d3eb29f37d32569a28dd3266a50d1396c449393a8f9c64b60e43d2d48cc93162715176649521dd6f0d08dcb62218b115c47115ea12463a47d2755c7f24496c3e2a22761645712ca969c68ac4491949115461a2854b34c972d29ba5a5092e4aab4a329443d364badc224a18792ebd90de52f)
(br 202
(k 7 13 0x485114751b3e48ea430b28a8ea430725a4864eab8698fc5496a430d12a4a55556942518a16498a1dd7b54d6e4b50d5497b0f0b4d153588aaa9697142d5118b112465226a7ca175525b6d142719124aabcb720e8f92e7ca3685aee4243ca8a42691ba29e7471a56899fd718a90f46d0b216bb2dca986dad2f)
(br 209 (k 8 17 0x44e6e9721688a2a5695ea109ac851d4560e8d91f49d1b8893741e16d328a3f9224f94252a36519528998a57b745b9465094a5797ac9126518e3435294d889ced7b2d8a9359554a6b650e168dc3c14657c4c879a70b908a9a16aa9f32146e7a176f946d135665a42cb29f39d1aa719fc692b2955c62a22685ab4c928cb72ee52514ceab6324af3168a4ad945498a69a7c1064fab5a62a8e25798a691baf928b0b8892d20d0f374c92dca986dad2f) (br 216 (br 151 (k 0 0 0x0) (k 8 19 0x9ba5c9ba84515764b93a8d9465094a444a15797ac915e23e4e8db7493a22445f28d921859278ab4c4088218a4248a223492759d264b8811c51157942519296498a63c3b5ed535b91d4457a54c3c15f0747d1b3e4aac3d0b9092146e7a3e51b44d599690f42ca528cc9314b72ee52123be992b4d142866e64ad26ecd4958f928e6f2d8890f49d1b34c699c6af294a32a4c532493adcbb8a84baeca92a685ade1b6b)) (br 151 (k 0 0 0x0) (br 223 (k 8 17 0xe32b66e9715188a2a5695ea10831c6228595b4dc8383b4c3f907569465498a57b742d92251942528892855e5eb2488a424d92e12e814455e499425199262921475115e90d54885c7d4352d3741d6f0f2a226aa2c1d1f4ecf946d0f42e429e913968f957d2342cb8cd62a23f0f26e6494662c4e5225a41e8ab1a276512b2be6c20c9b34d5a5195e5e9769f14556976629a46ebe449d635a66aa2c2e2242cbb324a92de1b6b) (br 230 (k 8 19 0x8944c831c4485154760e8d9694b62285b4c8d1275b92241d5a57b742ed712d8fea29225194a2229b2255e5eb2420511578814453e649466284ac7d074dd6e549214b5115ec3c6aa227191e8d99256976a109aa8b0747cf946d0f42e42142859f32146e7a3e51b44e5a42ca3216c9314b72ee52484a12265311e959c648cc5899fc6e942692c250a562a0d34faee13ed322951514d27ca16ad284568af85a94a315a4aaa4bb324c52f62243d5125d1b42cbb324a92de1b6b) (br 181 (k 7 19 0x15124e9da362be268597d3268a44d1f3e51b42e6b210c942cf990a373d1455b60e9a90f7ca362be272d21e8da16529466498a5b9772921e6992e6e83fd84955c521568af5094a519715491f41d6e648a32b58a5dc5424c972bc3c8e29d284a528ca9324bb316ca05b3761e93a365092e69ab4a32bcbd2ed3e2a296a8aad2ecc5349134d56d455458590f34cdd7cc448792e8da165656e24d92284975d9530d) (k 8 15 0x5a4939fd1b5145295289a44a311b42da72117a50ce34de7e94a270f1072234918a714dda623ce32b52e13683ab4a528c47936b72bdba3151a2bca52a6bb2f592222bd324af2ed423728a3f834d3671abcad3152a23b0f3252d3e5115e91d435521371f4dd132170720c9e136af216d325d1b3b9bc34d3711a5babad21c68a41c64c9cfe20c8d22283a16d390883936b7324c512e9f2844dabcbd2a61e532228ea4296a368aa1a28457b760e8b)))))))))
(k 6 9 0x1baafd8d1b4b52323ea5a367ca173705d27d238891f85c9c2548d968bb436462bdba2dca9315a707)))))))
(br 87
(br 167
(br 105
(k 8 15 0x2dd054555742d272f6a9a960875ef1668c87d3899dedb71d98c1dd4c249ce1647d1d0c697c34f96da9c24b7358d3316d054ed158f9f2377394fc68e66b9a9639a9e167722a85905939193e5254751524b0d42c55c92d9d471d96cef2b094a665dc664e8e9154743bc7c378dd23c9ca1a2a54c531ce4e99a9e0a1033325299a9d2b86a6c13331c2c85a4f8b5ad5b26f46a5885a5f1921b1f476f6217194551d49f1e0e6338eebb24f6b52ece4cc93a3f0b5ac49eaab5a6ea707)
(br 110
(k 8 17 0x20e53e1c332626f23292a2249e2a25692a9711455059f9274bd394150744c58c56c249d3f4cf4e4453345732445330df07c59394953f454a3c4d07a989596689a2a82933839bc83d2ede9d256328e69993f8fa5a8ea4a1dcc38deb9a1c8fc9d478996b2ec379cc37a760f4514193a5e99a3e14e59a7f4b4ec4ce972b47c59e1cb29be228e9114cd3b2972b4be2a2329d315252c51d7c8bdab69d9760fa4b8724e889bc939637328a93d2e27292deaba8a8a9119992d25f451334d96653a0e89a5f5d0b34bd1fab8ce4396e53a0f9f20f05cd90720ec59dcb329c51d0599a269b22c26ca799a0e6fc389fa766d9dd2f44cb326ee62baa3ccebf0d)
(br 100 (br 165 (k 5 11 0x49d154fd3b3e52f42c3ba4f2b24e3b94f132df0711394a0eb3) (br 175 (k 5 12 0x85c9cbb21689a2a42d1599a044cd036115919c7f24ca793a2a58666b192729c3e9d04dc56670d) (br 185 (k 5 7 0x47232828cb4512785a2a536272909b36d4e6590b415072da7483a2647d134d9670d) (br 195 (k 7 13 0x1133155b0ee5b91393a6ca9c1c455334e87d4b68a42ea6cb2cc20a9b1b6a732e662de1629d4789889a929b29cb39390b5ed8b4ee0e6f0a4a6ccb2ce4ea386e314b3838b30bd0e0ec5714d4e1f22626d1341c7729ce61b6a71dc5b20b134e913948b32269b29e1a3321636c4d93b8394e73a98bb14e732068a2355d5365210eb329ca4a2653a6e1a47) (k 8 14 0x20482a32968cbab945665534a64e839f441eba284cb40b129916e4392993a2c4d87693a0f3311342d07b7907ab90728a5dc4d2b20aa0c2e4e1c549494859b6a732e664349fc7c338ee53c2c5bccc53a172724f1309b4096f86a1707cd889a0e8d0ee3394ecba0e93c2c1561686a0f41081a2969505054ebe7ae2a65dc5485a572714e65a4ab4a5b33266455024a52daea639be19bc59a268384654f3349d0b41c48c4c8692741eba98e6cc4a62a3f5c82a8241e62a3f0cde3327e998734a64e59a0e17695a1683dbcb3a8e5ba0f3314539a5240c9d3f28a9493f86f5c408aa4fed2a0a8e98f0cde47))))) (br 130 (br 55 (k 8 19 0x41d0b0a395a168390ba182fb1f2b41f275715795a0e89a3e96dec306a9a6cb30eef6c9896c587326e1626d139596d41cb345c9c554a5525422950d4a5822952998a23332a65392742d57bd893a2adda6e662cd46c9844d3671c2cb647c59c2d7f5271626ce32cd8b5251647c54e4e3badf136d91f44d9787216abaa24ad0744d0b61e2a32d5342d2b9985b8b385a6d8b136d1cad6b93871c2e7fc323ea3a2614744d53bdb16858b69b22e4e28cdb2ce7f731b695a162269d0b6571334da16d51554cd362d8a242a0459a2e4ea4d7c3b96653a4e266e3b687749d3f16d2b8995761c772dca744d974b) (k 7 15 0x50b26cb28cdb22c71a8a6a94445a8a1c633999272dec6204a35f1c62049f6a93a1f47729c71a2d1a28466274d51e8949aa8d28d2c285b61ccb38593f12a2fccca74d94b9591c5699638942226a4ab4d92f4a913f52dc686a84fa36d2b298db42d2b32ca9a8b5f52e662cca14596c32ebe32c5b57d4b2aa9fcccc224e83a8e6d9735bed685a56a5c4c2a49d4d9c6291425f13acb3e8332925b16e83d2d1665)) (k 8 16 0x1254444ae7eafc3409b32e4e3b8774ed4b2cd4f2946889a6cdb2ec8fa7689dcca0ab29496d5f1aa949be1a0d9938ee53c4e2a8e850b54b12265dc7473204b98b637c3545838544a9718e66ac551d4a5457c837b8d0d88cb45da4eb7927a9a52a2a1a0cc88c9cbbaf83b866d5103614a545a584da042169b36e6636e4e4acdba5a348e11665946d508e41d0b2ce962cd0bafa34a20be65ab6898af611cc5d8e75322685ca4bfc35452d93349cbb11a8696cb7aae93dcd5f52d45328d9294568fad50d26aa74bf94f0d25693929556664acdb5452d52c959b6a5c9e26274d58389cd5d4b4ce164b48ea533386a34df19)))))
(br 137
(br 146 (k 8 15 0x2de93d150d2869a89d2a30db99455ce4e24eb1d156f54c90c36bedd0a7979873248357c979fda49fac69784ed164e2cf3f51d276ed543ea1a4450d6e9aaa128a9384ed1dba50a7e71d2c5352f4b8978f94e54d2f444e33564f2d2a254d51a29455c535546429c9aa5c446a5aa2b54f9445594e64e49e5f191453683e6a9425654d3248cca51d65859d1c3721c5725eb64a48ca8b4b129a5e2c27e32b9d6cf628f53514e31dc9f14f5b4a51d23acb4d871aa6bd13a86b24a9d6486aa74d474a8ca5b70f) (br 83 (k 8 17 0x1bd555cd5f25c6da846dc152f2b64dc1c4d8cb3988611fa9dec7319239b2c2b31ace0c9d58ac419cccb279660ae3998d672ccf61424ba0459d6bc9b565738c82a75b654d5f85c9c8ca2294a42988b313e4e9d8778392757e174b1366d897a0f2d20f5524f5f5cd924352d5090742e97632f225ea19dc97a86630ee8c912b3659672ceb6b59454752150d315ae961522b9ec831cc3dacc2754e761bc1cc57ceb6e4c6d26359d3b276b3ac6a1a8e369dd370f) (br 181 (k 6 11 0xa1a96a2c9c5464f6757ca5a4f4725b1f2629da5b0f296b19973e4a1286a5d9e4e4d52b58c85c9d9b5cc49d2e0e8f9274552147d4b5254325243a0f3b4b61e99) (br 174 (br 55 (k 6 11 0x91143938839fc1493a0f7324f5f52c365452447f93a0f1908a4e90e465312873a3fb070f12993a0f2d12787a9650d1d4ad358c8872232741e5a99) (br 48 (k 6 8 0x2ec5ec14a11429fd2cc8aa2989430f10f4b92993a0f2d13a86a52dd0916e871a16ad4b8dd4654299) (k 8 18 0x174db4d52d22258922dd18786a8465942972bea5906878830b84fe5db74b887c9d0e3b8d7907055cd5f52d19b394b25aa5c9d6f43e0e41c9fa0e93c149a9bb5f52c4e64eafa8e97c643f922cf9472d19649d474da7656e0f0fc39f48790d6e92e415275145ee4f192a686cb451d964da770f3ee8c3fa969a9320e7271dd4741dba19c779688d4d60a43c7193b0721e9cd1d421aa13c1c9391cc7a7f8719c87b7f674186c0e30f57d1a2d9074194268d2ea58a1c9d074bd4717693a8f398c931584a1245116e894c9c7741e5a21add17a651228d1967195a50a5d322921e21ecb21e9b4b87d52d1925f0f4e68e43d053760e371456e8814350524e82a0ca128f5f14282d2c88942dd129938ee83cb4fa450a16cb1a546f6a2abe516321a5612a4a1a62712861e969825a47f5151909738ac250c3d3253))) (k 5 10 0x93a5a94c3c549aa52c64a8a223e92243d9659b243b9c697284a2a524ea1add)))))
(br 147
(br 146
(k 7 14 0xb34ace314b5cd474f51fa297d28a9ed071613463555432cea627aa3b2cb347daa22c3b2cd5362c9b17a58b6ccb71c3c6aaa67c9c7150e35accb2ce1ea58b34ad1f648a769c2c4d94e59ace2676f95a3e50caaa7f6747e8a25dc711)
(br 83
(br 133 (k 5 7 0x17325e7acb0892b6f61cd171f20a54da63989d34e8a0e6d3234a16ac1c5053d87a0ee3) (k 8 19 0x4ec9d8f66dd9d972ccb5a777313625a766db8c5eee6b5a969d87b26c736596b556867196bdb8cbd18949aa7192c719ab9d23f83458b5a771f62d735554938cc1d0ea626cce896cb47d433189d9969d11a37b54e359c3c39865d9d8f1aa399968b2cd5387c544f54b18d5387b2e59a3a476e608bb588bbd9661b299ded533da966dd9c459b23d9b79732e32296c5996278cb318d5459b64b0a12453a6aaccb5e0e8621cb5a52bd8c69b252319ec2150239a2ca9881a2a52db8fc1465a8e8f91f32d02526de36c632cccb46452c7d3a23e659ec8fac652285c71105dce66a9c63b24c6aace762aa3b13ab313aa29aa3998cf65acaa86fb58ec5ac420cc83aa93c1ccde8798d361cc9ca34a13751707))
(br 153 (k 8 19 0x3b238a7070b685a0c5560e319769b32c8ca1e31ecea23052a6a0c64f9838632eca58f90b6588f9970542e57452868fa56570838394359cdb239071a641e2d674d9618f8f942d61958b0c1ca09f2b0caede17c9562c8c92ad1b16831bb31aaa5da6c5b4bd83d9c4150b48519c892b2ba992142d968109dd556b294631a3374a541ada451f49914cbb838a9b46bd8275ecc65dc1c2f1764eeab674d8a28fe4995a8aa0c42d15466aa3194a5f2aa31a6e560bf532db618f9194550f42d969d08ca43074a942a1a56162954d8aa9770542d96a4b5498a3215a6ec154932e872935a4654394883528949970faa88ea530f3e51a0cb87a0ea555542e3) (br 160 (k 8 18 0x5cce347d2b28aaa8e35449dad745556329ea92988c8c7ce32d68facecb94a5a47df30f27a8fa871d4d447c8fa545f68cb0a8b6d3753622cacd0c7b52d0611c314e6561424b1947f22d3526a7d658284a936632879bd670506592ac3c7d47b0817ccb4ecaedea28974b4a171c442c2cb1493e9529b06f41936ad8f9112b30f71966aa8cb38e7a2755351490b8e570b1026a9c6374a12289d2ecd538ca64c86c962a8a7ad529626722812169db8c8e5150f0c985a969dd4ca998c879068b39885a7a811bb45274d54f9211a66ed146ca8a7338e7307) (br 76 (k 8 16 0x8d28443d36718c959942710a54a4658794269a54879424b99241da7492e695a3e83b746486aca5552961e85b2c4a49d514e38891f50e1e8586999250b8e71255493760fbf2aa5d8c93892a25cc934e9214b0f42d9623e839cc94995bbb123a90a5a324d33754a34d764450baaa7fa3216285764d5114854a42d494b535486aa47d55464b338d4394e5442d96a18a4a8729274d5598a152c9771949254dd83e1c4ad1f4aada2752947dba5994359d114ad3d42d976b) (br 174 (br 55 (k 5 9 0x95525371f10b59e3e5f1393760a88cac3990232a926ac1c96b8c719aa354ba46672254e68b) (br 48 (k 6 12 0x87a32e34a432996811078789273196d50fe12aa4a6cad3563e15b1f2f89d356561ab6d375498391f5cd434c52b4150b6590f465c67d) (k 8 18 0x22a32a6c471fc5b495525371f0dd82a232b0954093a6ac1c41f46b3a8641a565f096a6d618fae619265a1a629e90544656cb11d4a61e8cb8c4188325d2a43d45354973269218a95c75194551165865a05293553e162a89530f13641924e641d0b9ca2c408e66a9c64b86aa0ea492a0b8626ea6cc59065f1ab2b256cb26ae31fcfa1b04783860f22b68caa4a6cdd8fa5618a8aa047327529419bf68d6720d434acbe1fc654ad1d45464c2d11658a1465c64e441891649426e89c0723e959967196657252b71c665a5d16290834c549375369e95a4465620c71375493560e3756720d434acbe10f4dc7d7350d314ad3d658a1718a2996811cd2935450b8d16450b3949c66a90f398949aa710d5879b351584a8ac2510693253a94c446aa84e3304fa53))) (k 5 7 0x10f253114ac87a22cb2ceb30e65bd026ac1ca98dd32e531f)))))))
(br 142
(br 131 (k 7 15 0x181294bb2b685a1e0dca59d89d9cce34356960c994d70e56d0b4ed2fd895b42c87a2a96ced2fd197d24d114d72aa720a9c92f52e3214288ced31878bd3565b5d09d434e39ca5aa2a1e8f84d2ee7652e5741) (k 8 18 0x3753304dc3656d352cf94b51528220ce399c144ae8269c2c436ae435a66e93d58e0a889253e511375059f858871b6da124e8298c1498b74ae97654927191a66ec44f99983b97325d3d86b4cab9a699c64dd3e672414dd8a89994f054665b1f0b7565119fb02949314a454f0f3b53a9652d4554c719ab431c694aa72d17765d8721ca78f966ada873b29298a1a26d3271cfeba364c530271997a58dc6da86ac96e4d0a725d9fa1a966316e6dca451567435314d96647cb33b9c73fa093f2822cce39fd6d0b54cada17432865992954d4eb396f4b92852a536721c31a52c3a9c32efe184a94563ea1ade670f21a82a6a0e3aec3cdb454c1abb0d4154e2529ec3d194350545824d59aec3d153e5354c871c651550d1f1b66e9a649c3452d4b059993f1b70f464f94d64b2f))
(br 152
(br 146 (k 6 14 0x14538c5754bc28c94bee621c2a4c52c69aa0a346f16297718a6b1589196b734e521ed5b06f2cd524ab2dab0f06596729879c6a9c54f9) (br 160 (k 7 14 0x1539fa1e99c7c30260b14ad996a5adcd387a87292672b14d6963e99a572d266355458790f94a56f90a95754b5161e2baa5c3d5751e664cd434ad4b4be0b190d554d458c85dccd458fa5a95c1c4ccbb52caecfd3a43d3f41c99c7e8a2c4a925dc711) (k 8 16 0x16371a531f54cb316f432af3b4ac5161f0711fb590fbd9a61670f446b643d15b1aa632e9651c8ae1e860b3469a694ac30f9d87c867192963d1452d4148aa72a5a34c911f4db4e0e4ec87b2d4b97a9c5141f58a47ccb5b94e69a8b294b452e52afa5ea1c661e1973b5845b9a68cca62a958a2a2b1f1c7434ed3f4ae22234a725f194b4c921e43d2b4e51a96a2e0f5d1762965da73478ca52908b5d4d4951e2a5154755c82b8d2988905253114867e2ca7ca8e15a49d2d154e5071907b52e2a5da5a95a3e88c14a68ca1ec65a99114b52b47e8a4852b4551f6ab4c4eb260e52d15222a6a8ee3276a693fa3b548c911a584eb1a1c8c258c46bb4517f4feee53a8eb39c6adca61f33)))
(br 172
(k 7 15 0x12542d0d1338ca7221aadafe71a865a4ad926ec1c95d1c95a8285a673f2ba434b356d995f56154e5a32d5b949074a55b99a870f0495f32b4ee325be1a888aab02aed1cafa16a196f4b286a5ccd3d4ec9992ea596e69aa3292b6b992f2d8792b9f85958f99a769e860be53596c650d25a9dc453914982a1aa5cae0e435394b5354a4f912b6492b4b9a70b41e5f45)
(br 177 (k 8 16 0x15797a8e8890d4460f2d14186afa25f0d3e521b0a52a992954c8e2422bb54735f5534a4a226d7f5cd5b2ccb64a5532a669244469f4cb0f167b9ab643e865990d4a5538f95383b244a55387a222cd4329c9b86887b36b9c356154e0edd25e455534363e85b4c97886b263e7c8afc7d3f85894d748fa5e4bf264a6ba972829da5297d2e1e25b1f4bcf914eaec3c4963f0b699494a52d48490a830d3e5ba4a4b7a73335ad4182882a5b1f43d2123e90b760f45) (br 182 (k 8 16 0x4851f071ccd7b55d5d5ccd39792d38e8e4fd15485338fc3469a3e9fc2c8fa16abc44486c2574aed061a106cb2cc9ec7d436a957a9c3c0a5b2a6a6aa2333296b990d37a9c998ca82454f94452d18252c3486a5a6f878aba1e59c348ad4d9221f0d6ec1ca09ba4fe0a96a42929058c95788925445493e5054f45055392c64aea7a88cec4ecb751f025494364c8b4bcb46e9925292e50e9721878bb5753944459f26aea970f21e92cfc29e32929c747999255053b0978797656ef6abc7d332429aa673f858699c70d3e4649a70b0e351e66a0c165e297334f53b2833947c466669e9f286c3d214bc604a9879772d11f43e669aa5a97c141ab1999a6a9c94152e5a978bb4e642d31f296a4286b760f45) (br 187 (k 8 17 0x4bd3f47c2ae9cae69fd055d4965e4fe6624b21233338fa8f0d256598b4cfd154663eaba8ea5c4499a7f0b052ccd064cd2f3e5114b696b9c1c2166d9f48b68cee4655528299cf462d3d94a5f4947d961f48b418cdca52d29265a8f1f4d845b2c8326ee632eb626652c349d354c0aaa52d4e0e505670f0632966690a72445338f841a973361d792676b2228c8a3410a552e568fa5e8b25ea78294b125574c2a586152e660c35d52c733e8772dd168387885a230521719136d186eb594ba091614acb2b5330f4b90b15d26511506ae42d059fa671f1058fa67472167ca0b2f1254b59625e3e59c3d922569ea731f4b52949521464f9106b9a9690c1c92a528ca42606a30f6e90f3e52d435115ac958fe64b07411114a5053470b8fa5e42c9b83a9c4860e88a161dd0787a65a745) (br 192 (k 8 19 0x24b0d4455742c29d5d4961a8aa172f11157551455a6324d39fc7c8894f471435cd5b2cc86a52ad83b22d73526a659e1d4e1978fca55323f0d28286b2d8750d6e4a55b4bd43ab847ce7291a6d5a3c3c434d587a72a592b43eaf070a09bb254ed2d5253d2f292a83212a21cda72987854ad64a6f2a0aba50e4b0f8c89da7b1f283214b4a0cfd25869197c91f28296cfd6b52e0a1294e53dab95b55f0f1f15787adf4352c8fa8690cfe164fcaead757092c65f347959294851f3e4649a70b14ea0c165e4454157450e4297c3c95a5f050712a4b1a0871255494c94b53b4c86b760f45) (br 197 (k 8 19 0x1a73321a8a9f22de671f42ca0a4a42e66a5cbc8aa72b9911a5c1c0cbc7d6e43b0ea3d755727b4b949f24a62254d298a9418c98763d4799933979795ad4152e430f052df3194365621ad32be9aa4357374a0841d5cd32de1719141ab9525dc142eda62ed9282c44c3cce3e0975768ea1a97254f53b0cb38d51398c24ba972925252b32b494761d676dd995a5513987315929309292952e54c7d218790f3e50b4165e48443d2a4ad4b43eff0529d5b10b2ed6f52e669ca6a95a4253b4c8789d8c9f290b760f45) (br 202 (k 8 15 0x115486cf0d42c8a9672de671f55c38e668fd1c35e54a725dc65114552d99aae1bb193e5114b69707252968b9ca4f94452dae953435494a62a4a50a4cd52a5c3c38e324355195a7294a7692a42ada224150b0ac9728eb38d3c3a4abb0d385a2357176aeccc8cce63e253053e50b9786f52c99a824716c88830ccd1f4853b4e632a0a5a8316f5754b4e4bb99a4226a7da09214c94ed310d8c93a97a568fa42dd838b0c650b1415c65297d7494a4a50d0b39d2ca5a3e90a8696a5e9714b2de4a9da0a979b796aa61f45) (br 162 (k 8 15 0x414e3196aaa1a4660a71d1c64ad2a09736ea5a4cc5d9934188899c4632574b9aec53b4d874fd4316e34ecec3cce0b1f2664fc9fd9c99d1d5786a5292a420b5d068f0555e3224a99a97197ccac0b0c66babc911326825060b57141264bbaba4ac3b4d3f8fc2c4152d8fa5694a4a909f255c8fb4e172f16b4ed538c8e3c4a162ce59a866f232dd286d327682a5fb7549254652d4bca093fb591697edc9fa528fa1697e4d2e434a3c653d4ecb3a8e88c94a09f292cbc8591138d62b8a8329ae97338c99d6d672429796eabd0e970f0a8ccd1f4452d4acdea58b625f6f5ac31ad73335ab5da5551218ca574b297412ab2d418444f9aea969c977330e248ae2a8a827d15aa492a990a9c7d3363d2f8592147d36a76993b4bc9dad6ad9a793282a3a3e9da5f5d52e1e2a248c652f47d2b48497a5696a4265435bb07) (k 8 16 0xcbc3d6f57c95cfd2f55c4861a8ca23671ab0749485a2a5d91142d5b4967e455338f89ea32b9ab6b721d8755d43879975acbb8389d495155bc858aec7d7f2154b4561f2911ad6889456fab892d43e524ce230d232a5a1ea0b548cb8f7a4a4cb91f94a9d6b232a5a1e96ccc4e61a949f28890743e5b41497a27d11f8c92938e228588aca49ea75533561e3560e9115d29c65ab671a3f338691f4fd3385845666bd9525da73195cc4f63288a934b3760e22a94a235d11f94dac83a2a88a52a3cce1ea5))))))))))))))
(br 137
(br 83
(br 135 (k 8 16 0x6359cb3236871f49b1922f94a5999358ca34da7615cd5a588d2b4bd31446a6c6f326362944890eb3314c1324961e4a59bd964f13a13e9b21cf22891a370962f96b15b5d5290e0f75359d464318220ec52a4b12cd2213ab33054a6708dd4c2718c3da36795e98f5ed6754c9f6296209f5e9623ba6c6b4183157a9d244b1649cc52d5f59c9b3b967278cb1ad1bd1873137a331877bd8731b76757a42a6d4b46c4d8aa3e9eea697) (k 8 17 0x24448b2c4b1ac7b42c37c6c4888c9829119696d152193d2c488c1a597c609f436491236a5c64f22449326e908cb24d2327274776489b1ad0b27d067309b1586e26db2908db32d223e8cb2182a5975359ce625ebb9cc9b28b532be979dcdb5a49126f218d92f1361ed0b31ace6dc9ef61963d93626db60ac4346c9f27b79472f66ca43275549aabe5492193cdec60d9a99cca9cdca51f56f2176757d7b0c6b389f27a5a5ca98c683a9e20e575996718d7b2cc964de1618cf611d9ca6292a5abd314fa53c37a8eafa3f531454ee9f7b2ce364b55551d5f10764d2ca125c8dcdec6a3))
(br 104
(br 93 (k 7 15 0x444ea4c902a11264093e5192a56c143f8e24e90297324284c993aee284c9a38b115c814ba6c508f654946193275dd4725d365507f50a0a64864c9d7751d365f2323fa16648e21931b4a4d54d9a4a2a7290a4e126651be0a1f50d275920ae4ea6c6b4ba1c83ace9ba8e938b127c9b829053789b2759273) (k 8 18 0x1b29712d48d1a82a1e1ad2e4fd0f41a8ca390f4151952a6c4192a25d4a9f23632869295c686a84419420d68d9cc95a0c7b21d2e2752d28443a355f42d4621e8292743e5a9712d43d2ea3a8c469429d4dac48e8aa3e936528414e62a90e4da5a971468d58aa48692752d1b25a86c3c24d1a52a3297948a894594cb48da4e859531f2860a11a9727c50a1e25aa1a5e0a9b58ab44d9274fd0f528e343542cb2329ba46146ad474a92c61ec504b90a73274771ec8318a93a1c43d2e51a6d62c910a19d07519522353a19c32a364ec3c2e926529fc5490aa348848c3d634fd27258a30ae248ca912a8671230f21e7f10a1fd4a338aea32f8850a3328ae32636913487f0fe91a1f2759c570b6774d842ccb9b99291cfc6717b3d8d64dc3c3fa6e41a4687c9d0eb3))
(br 146
(br 89 (k 6 11 0x28dba8ca466161f4759c570afb75763f99287c9c285192ecc9c389fe1d674bf369189b1dd854661e41a1c28e5b8d89d8790f49cfe21d4691) (br 94 (br 62 (k 5 10 0x8da5c8d28a4992e4c992bb12f0f27ca121e5088f46d2ea3) (k 8 19 0x21e909b2518b454d235ce7e97a323751943cc993897b38c925e8e3b8811929d16d14a38c9938a31374546d2f3111b4bc746c9468790f28eb254cd538e623250f1474da5c26dba8ca1e64c9e8a25e3a371765093a2329720c5da364bb268a25c836c82b8ee4292e9b1368327e1e25c57519044bace48cdda38dd324a143e4e4b091a329b4b91e1929b265763750f5888ca5a6aa372143d424f947519a42ee4ebbace2b8ee5f)) (k 7 19 0x94969485426cb74d51275de9a8893212f4313639aec365114d9132746dba4685be5a4ca5d0612e9b508972eca1a5852d2f3f142bb9184ea6c4b4d94d942285329787ac46e9aacb12226e1e2988a0a3d7c7715c95524994d8a3a6c8758d1427485254994d943215db245089128e4ba6d5f42d62a309121dba28d4b91a1e28c91469354747d2857665aa44d9475182c51d8db7552c5)))
(br 76
(br 167
(k 6 13 0x9327c871dc50993474dc938de9fa969ba468c992730c928566629626711a509962356232c9b9f9fc3748d285662848d589922cd0759d475ea8c408c249e2248d0d4dca55090b5156928d92bb)
(br 181 (k 6 13 0x5e98a589921b6b13252f272869ba8e7f0ddc39424ba96648bd2c4c52ce6e4dc97af94b65d3793a3f1b296b191b485639ba3ea3093937295152d3e50d5899652992484f94b57b0f) (br 195 (k 7 14 0x909b2418fe4993651a1ebd11d1e552c514749c874de362761e25b4b2a546b316928d924b8a550aec2748d9485dc8e3a25ca18890f1a49b86ac42eccb38d2e508f94a545435ba24e94d156928e322f4a12c4cb1224eacc58a8e1f5d) (br 202 (k 6 10 0x192bb25d7b1219b8b157d2f4b1454866e8fc6ca29b290c9c4b51d5e91d58992434d5275670f145939458da3249d07a5942252a8c9d1f28d0796a6e10a4eaccbd31486a5a8eac61f5d) (br 209 (k 7 10 0x1fd63162649cc64a5c4dc979fa8c4b9425ed53514a364aec5d92e5899262c6c355666491d5e90d475630f0979684dcb5420ce59c9c9728ca3a6f1b6e85868abdc9ca326f1b8c84893a51accc523abd28a8eac61f5d) (br 216 (k 7 14 0x11f41e5a8d91d3e52987a4eb132ca512e5192d87af4c910d3549d87a7e338a94563693acc9392e508a364aec4b52e24f2d508a2c9c5ea5ca346dba5eca326f1b8c83294a869aa4eaccc506edfac48caf61f5d) (br 223 (k 6 13 0x9fa36a29b290a1f370d94866f67162598c95dc9c2793e549629721e3f9dc87ade398fe938a13257707059c9c7741dba4b52e4b5425166e514a38c827946b33148ca3abd2c61f5d) (br 230 (k 7 13 0x2ccbb41c969772717747097234a1589961f46926d7a648a346c8726d66324a15d8dc50a4e274a55e9521768729566629bc284c95d9626297a8794c2ee4ecb8ae338ee2ee0ea39420d23e97add1465dc648d1769723a348faa11b91d4445090e4dacccb3148c942bb378dd5553746462c3ca75d) (k 8 15 0x93a1e4b942b132c39a1e4993e51936bd3245c6365190e4dacc5092ebb09e2849d2957a548852a49d295662a4a32cd8a6f1525194b46c83a8dba2f4b18789b2cca3469764650f1f46915a87508879422a8d2bd2ed2e1f288af45195ac514243936b312ebb37d74479265197617aa32ecfa2cc79325221fc7328cbb4d8509964d91ebd314ad136b324e64aecde1b087a5d1b5e8a8a22a9628d95689746c9b58893af7194b497325765327e878438a6b132cc914687af4a50b6b3232bb9b9194fd49435114a446a1b21a388aa430f0e687d2c64aee0e4552d938bb10f8ea5aa891b515518ca1a94cdc8ca962ec534bd7528d1b9bedc96a968ca6ea292987c9c4457a62929445625dd1ca5a4e5dc1ebbdb)))))))))
(br 62
(br 181
(k 5 11 0xc6acaa890a6c946bd14654b148ca5ac10c5304fe04793e6d3748c9327ce624eb79cc77a59474f)
(br 188
(k 6 18 0x82a6d768792e20497518a343c9750af4519428d2545192e1ba4d9c5615450525c8128576a51469d17a4692a4e8d952b2c52a0a1c4a12057a20abb25d0f65aa49114296a9ec115260b144e922c9)
(br 195 (k 7 12 0x2848f12e50a549d3545d92e41c9751942bd11d465364b91e28576a917687ab4a2893c155f52d374b57687b2c4a65aa59459bb04879ba5e93a54b14274ad2951e3b90e1cd26304c532c8f4fcfe3382054a4a9524eb743f926a112a3693a50b257626eb3a0ebd3049faed474f) (br 202 (k 7 14 0x284d50a1b2aa2309b2bd2743664e51a1e8d8a15daa457d4b4dd2d5da1ecb142a5a6e87ab483a3241942a5a6ec123260b1493b2615b5dd16de2ed63cf8bbbd850aedb215336d77272d8bd314c1142bb3f86493abb2849f338bb27e9622ab7c9c7751d378d89bace83af4673044faed474f) (br 209 (k 7 13 0xbdac632ce72724e5b19c294952a488a75ba5ec7f365425157b64aec4164e3bb2ea3a6f1b0bd6e91b8ca0aa3142478a14a93a6a8a527ca338c8f146a15e89b25ca323c50aed522371943d5a49d154fd2d43d9617b0f17a94b7448a358a12e93a0f2d12e51cdd835d) (br 216 (k 7 12 0x1b2a114295274d531a5c6caa88a543db2bd0a1829ba8c86ca8b0543d195eaa457d374b576cb2b454b1486a52968d950a32c107316e4e51d371ce36338bd518c10815292a5493add14a4097aa1325774f) (br 223 (k 7 12 0x50a549d354c6acaa884ba8db2bd14238c87a329b23d7aa917687ab4879375db2c5695251b14509398c9354a65ac10918fe9b21c9f93a960815292a5493add1b2a1325762bea5c9d378d8479425d95a6298243cdd6741d474f) (br 167 (k 6 11 0x1fc9f5490a0e642cdd6741d46bd12719d4b5494acb1464db0460840a94952a488a75ba26b8d5eca336542bb176c9) (br 96 (k 4 6 0x9ba5c832845d9468dc654b) (k 7 19 0x4f9422568392e4d0e55151af428e4ba8d7ad9354519428d254912746c8dd26d0525c6f28576a5142374e323640a84389028f5eaa49390a4155f52d374b576cb0a15dab41c546408612049156881174bd4b51d46552c5))))))))))
(k 7 18 0x65a1c5ec5b5998a324e62cccf2752c83a6e217379fa8c938ee9b836cfe51a1c4e8ae3b90e51a6d6664c6c5289ca36871dd2751e322ced3b746749d47b98dd4e547b48575d4dbaaabea58a9a3add9ba462f65a275921dd474dd42bb))))))
(br 142
(br 82
(br 104 (k 7 13 0x119234970738c92e8691b0f0978f849515b3050ce87a8423e738290546616414a14360e38d1b4361ec110523ce34b90f25d221cd0d42d0f60b2c09b9dd1a731249723d6ea911a4452e3660a0929c9b28b25d42b11278c88ca748d38e1e38e0a43542b3) (br 153 (k 7 17 0xa388cdd23284989430f414699194dd0f34cdd88a621a66ec46c238c9523d2290942b7046a3d6e4daa4244a138d6e6c93a42952cb21a26c86b2c32ce68da9e0a919427189b94e51b8d1b2a50d87b048590d6e8c1829a616e9bc3542bb25e8a8d946d05d890534d0fae8d348d0d416f21a687add7755d3749c471488f38c6e1dc710ee3899c6d214c11cd4eb1) (k 8 19 0x25c5da8459a3683a1add12a5d952d34644590a4e92e4351b4148ac3d82305962346cb7445a846ea5d6219d5743d6e20e4dac5a62228aa3282c9c5092758b4c21ab19bc6ef2a7222508a15d99632c8d548a15e982364588f2489430525d1129693c644d89d599526596e5ec3cd34585097b0f1423ec144da5c599e4d31b893c645ec3cd3228718fb0517693c642856e59c3c5b962d329838942b724447936a932cc12ecb33787325d1b1164e9426a88d26d62658b12856e2857b0f1223894258b4d4e1230f28448a2250c645bb4d335d046d2745a225dcdd074550d50846d16b14445897707236a2a7f0d6e8609babb0a15dce44468b4b13a6aa53278c92746c588c1a59c698a2c399169894c8d86f46ce6a71f60a12250adc4d94246d154150d53ac5a74f)))
(br 72
(br 96 (k 6 11 0x1cd0f266a78829a5a2a325c46cf91461e1cd1b82905418754ba9c9f12e266753e469719151d89242d0f8da84b1) (k 8 15 0x222d327e8db0242b748d88532c934c90743c6f1e4ea24cdb46a9c4d94e47887a4e9b23ccb4e88c9d48d50893a6e25cea49c7f228bb050cb9ba8a26d1f32c9712652142cb50d1f11c7732c3c4854628e1f0768865994469dca70ee539cc25ad325cba4ca3d520954d996538eb0f132830539973754e1e8a8aeae70f85a358ab704e9c70f4648d2a49ba3647b75321f2dd23454a2c61a78a937451d3d4e3751913a71c3d113e64a2847f152a30e32753146e46ac9295bc3c5661e8cc2c46d4fa5aba23e4e54c15a2b311a8289b28c8f9988f1a68291a8ba78b710a6cc3cf91bb1192826e1e8a9f2376233f11b81181456462121e4b91a969f28aca41d5ba4ba3d324a48311c699b651216889b69711136e6ea2a3647b75052354eb1))
(br 77
(br 96 (k 6 13 0xa791a58c8d191274fd334ae524cd3f4e61a49e370512b94a37150b75660a8cc2c29d1b8292e509278cbe493a1aab9770705194e62962e3a08e3999a22c49f29e5212f5b22ca74ce370f) (br 93 (k 7 12 0x59d2346d0b0d12c60a55d422c495345254b95769c7c276228da2a4cd3d47e0a32d1f41617271271dd778da1a285278ca5a2851591850c2d11435ba4351569d3c6a9b22c427a65a68289d43542435bb07) (br 89 (k 6 10 0x152369c6428b74ec3c21cde68a4a7f10b415239396749cb787a2c85a362de1ea308b938992561f07) (k 8 19 0x61444d109d46e1e329414c5a66eaa486a0e41d2969a5a29c9928e1e4b416d1a4b907968776edf4ba09516d254e8ca8dc3c8f2d296a84dd10dc09332667ed38890f21e871476711b68a1e45a4a9720b272824cc1e4621e83a1b4153d334945329db6b132d210e354e1e8d8b629ce613b07519494b8859ba82c9d1b43f2e42c8dc3d5713a6ac1f022172725d074789749cf94d48dc450b9faf42c465a4e8a96c2c61e734e9575bd1f20c869112f4d12c6ba50ede8ac3c6297a5893a4ac9d164b483ce491a3e8384715c6f29d07879cc344a787a0e4f4554621eb12f47d17a8b24e9f8ba7cc94388f23e91a4ab452eb7))))
(br 57
(k 8 15 0x34c3790669a9c29da64b89734e224ed1b22e46b11a26e94e3a91e3c897468a31fd8a234751c55229d3ab714620d4ec116e60b2c47912828ee3588f1dda66e996bb13e1c54e4682651e53aa44bb4410b47984d154a342654653b14539c662a756e11e419163448d4b9266293ab729d9611b6e8a38c9524bc44388c238d1b8891b356630f0a2448c222662b0c144d6823751988c2d7a1a2992a4bd224951524f93a4ac146f12a368fe6cb4cdd5d8bd32c85224bb22c519769524c9729d827d)
(br 52 (k 7 16 0x1b242a64d51ba4a91a5b92ea127ca327422c44a8c7f59b14bb21e969a6629ba1bb0b4351543d6e5054f4cd252168aa0e533474243d0dc7a0a25a9731447b74a134e2225d1b4550d4150f1fcc534e46b10755090a58b0416e974148d27da2449ba2ed424e9aa132b70ca71a849d355962758a28c971845196e4b976a11473110591a7d7a09e8aa8ccb10d50a4cbb25d827d) (br 47 (k 7 14 0xa322d422850a468851fd8a4aacccb10b9ba1e4198a6988334e2234e46b104f45546939a6b716e53962c106f829ba69aec5093a21a8da849d142995d8bb2350f6594e0e2a72258a2ec38a8c992dc4594642a9c612726a9465da857a2850f29d827d) (br 42 (k 8 17 0x4292ea31a24c92ab703089e8b28c8525d7a4492aa71463291e0ee5392e51cdc134b6318454592e8f4356ea91b24c94e4288f43552cb03c974bd2147522495265524992e23d460ea4cc346546d42bb04ca3d0f28d5243d4e5bb14234932556e5d9525390d4bb0422d42284dd42912468a15b92a0ec2da3c36485518d587acc97548b329d9611ea90ae47a9cb7628a12a4a329d821baa911ed325c95305761fc53a56d3374970b3329c647adc5092e69c4471a3688a2a87c8d6287) (br 37 (k 8 15 0xa30d94c9c66889724d0d5092ab72742157aa70ee4594e4787729c45a3d6ea913a4284b8eeb723d5253b2c2dc9524c971aa9d3b85493b0525cdd53d1e25cdd21a4ea8596284d33760ebb1524e94e5bb1429dc64ba5286b044c9427193a4788b116b748c9723d622dd4e34cdd23c53a563591eb75484a962771bb071ba8f5d84eadca7658a912387a2c9a9528ca8cbb20d660f253c3c6b46c47b748334d8a1e48325d8287) (br 32 (k 8 17 0x9723c8d22c4591e5b9424c90a519274baf44ca7425cd12e90743d0d23d1a7c9325188b1ec9746c6523d7aa912e25d324e8a9214479aa975eb2c21a8da84b72a497274ee2852d375056582b8928693aa1224dd8391ebb1525188f5396e4eb145196e5d90d548b71754e4bb044286e94f0b18c711fcd38891e34e4625ca12a52929c53a74e323d6e23c47a3635a9c46ac4b76284e98ab7658a9264a3162509528b23697a4e38d16a70fe4a51646cd94c5474f146d15986e92e69ddd2936d763453329d8287) (br 27 (k 8 16 0x8b234975396e25d4650af49d14e4e825b4f49cb6d31fc8b4786523d7aa9152508994e93316f0f3e51142d7acb152518de4e92e265a66e89d4351b50aec27ca354861265111c54e5bb1443542519522dca125d4ec113a23c4794e9d548a131529274a7152508da4ea3ce35b84badd961424793e519946d21489234c50ae6a91ea95980ee7d3547569aa49d5d9071dce332ca7608971a64bc449398a69c8c7193a47add6287) (br 67 (k 8 15 0x28c8f13a47a9c6c89722c8f6892a2841f4b68f5484794ea94e89d62adcd50509c64ea5d6ecb0a16c90f54829a1a6a8aea914244b646cc94d13f90548d294bc49996918da90c9c32a1a719ab0f4583791e42aa4d9354d110a9931546b30a0b744ab4d5234d324eaec1773728ca72b85d2361a8d8a128ca771b0416cd969865275424b9ba0b650c345d994e31164ca748f5b8bb1463f96ea120c71a5c53b4e221c695a0e87a666121f2510f9f91e5da64599c6628c65da2c54a4e62b4646b1) (k 8 14 0x5d9267713e51a3c375770738c5db2ca71a62a4a15d93a4b946b73144bb048885b52c67142d322d6e65850a22a9116612157a2644360ea1a3e65a846f0cb5092a54b7498942d35d8a329d834f0d322c9d5b883adca329d522dc9f29d966a8d538c71c6d3f5e883a8ca7608771bb0732d773b071539a211e32aa49d314d113a71a856e29c972644c8fe4badc38aa4cbb021951b4b91b54a857a4dcd5274415524ea3c3560e6b0a182a2a88b2d7625ca714253b8d2946d8327))))))))))))
(br 147
(br 82
(br 136 (k 7 14 0x8de246e88b346eeb7236c9176ad312b31614dc8fca459a751b6e937508972eca70ceb3649520e6b7325a6267495553787c2c83a6e41996479525689d46c732b4d3538bd32ca72a51668a7c6e93a176ba26edd257052866604d16dba8b41426f4d24aa2a1a789743d0529a4eb24a168933364955154eb1) (br 130 (br 104 (k 5 10 0x13d1b47d2b45b96256a3c235825895a8123e53952568d95b926659927327a9aa531b) (k 8 19 0xbb24c8f1364a942166dd6453732c952dc524c5375b4c92576217a4988f50e6465d2c48942c916295ae8cb2f4932872a254cbc38b1102a116c499fef223c3057a489428fc2c4790f53234b1b597754d0b4bc46a5e9ab2c9ba535712a9bc7e668b1311c4a12051b5e850d7450ccd7656838a964ac2ca15b9f414242ac4cb1064bb04ad2f50228a5b9228b34c97478bd2445ec2d2f27c42ac4e62dcc94ea9c4e834a2d3353ea65384796669102a1108b72cd1a284d92c2a8c7e166f)) (k 8 16 0x47ca72649b9ab335e464b44409aa4c9a238caea9b3729b1f9489d8de648ddaeca5339e8d108b2b6ba5389d1bc8d325a299ca6630f2b2948d94a6ba27e8a25f5d4ce7a6a92f27c9d13f59176c93560f191628c9922cc649025096253d746f1f464a64949ab6b2b2949926a9633387c553f46c6ea6aa59aa8799229c9ec3c8d0d932c979ba7aa7d549ea9f4b0a72b591408e258a42dd0dd429962db245b94e64976d39489d94eb72ec50996c943e2b0b)))
(br 72
(br 89 (k 7 13 0x344538a788853b25232860e8591142e4a6888da9e0a6725a9d8dd2a49d889052690527526234891ed4265a2c2e99627a4b66f2938d3238d4e4a521415a238c9d3458192c3c88a16878a926c952849d222c52c51623d2921687c94ad30846c15a27f) (br 88 (k 6 12 0x9b21c3fa3c34cdd888699bb117ca3e8d883234dd8a8e387c94235364393e20d2e47a6426cdb8fa7613f0f4151b36db24296736d4f27e22a70d396afa828831445b6e9111a45b6491a8b) (k 8 19 0x12521e83a22990b7c451f478cb4c916499064a88b32d4e445074150b23f0f4d87d1bc994bb24a790f65a46a12e24dd3d94a9a9aa0a43d0548616d11964da0e1a6228586590a8ac2c8cc1d115388d4fb140ae69364934d845906f942c4da168d89345c147c9170f09e31a5d4e24d354f8a725c7cb8c458fa6894e4bc6d42c11ba1168f38ccb20a8d5baa4419c62f8c649936a492a20c4d099345334191e71cdc96a1e68a6749398993446253883a0a87cb493364a1c890fbda9e9187d14241a4d0f21c970e64ba9d8223e5ba6e53ca5075653542c538f685c458aad)))
(br 62
(br 77 (k 8 19 0x182bd28425cbb1e6322dcb9a8694aeca76494227489284993149f29cbd6e8a74ada71128b2305e976c934cb6c66231f0bb88c6c69a4634df31504fd063234cdda2a929c92398a7a9a91196919284dd3247334df23562b070cb20ca75e898a86cb41c8ca0edd5d8833e541344952848d5b95b050c92364a3262294a2a28238942a8a5653c944ea3711455296e86cc7c5b95a53cf52b82c2c4291f25cd9314d1254995b93e509c65495a4a47f60859d07b5873304c74524acbb8d7b0f) (k 6 12 0x8b071a74ce6989d3f885a2acb38c6b4b853a74d145adc22c6b38c8f5baa45094e54b043f92e53ab488a2a23d73828d313e69a3c47838d641596bb))
(br 57
(k 8 18 0xbb2dcad21661c6f8fa3d671114cd214647b46cf920a99c2d1f371765887b4789f22cd13588f3049f29c1c3c88e42d1b3799208d0b698d335a9c5896e6094e830975896e53b8c2649d5b92a629824150b53b2c5e9262d9c6a794338e5a3242db7464a5a659c6831491fe869728253d624fc8c124d948686d388a3e444d947e362fadd34d2d48cf98a85edac5e90b532a625b6b4ed8ba293b3653a328ff4314e4b4a95894565d7b1f08b5895253b8c29d7a54b2c22c9d1169724e3eb7878cb22265d3c6c92da2a1e53d53bda36b18d599c7c68a8a6ca6622d333292334d754ce9e27cff4382887b2d0509743d972521ee3282c3a0b4f1852a61e43ca9a0c7e163043b2a4bb0b69190669984919a74f1769916e609a6549bc8890a8b10a49a9e0e9b)
(br 52
(br 67 (k 7 16 0x274d136435536216977191e3449941ac44589b23d62c914285b2c4e8fe21562c516226ccb2253a22cd14a932bb123515211c62e9ab0f4582aa0a8b369231b5458d8c9284ce284673c8fe1fdb25d906b313e46d4258b041267f1ba82aecde4b8972ed3220c71a5da2ad) (k 8 17 0x274c110a4a4d16086f2b53a7f0b15262285a0b1b0f23690f1fd3a20eb3354ad4296c4151142d668791b04ce317ac95093e41596292bd3760e20e87acc9f6282d90650c451f46c88c550b43c41c1d6228545205292c5821825894fb7a04a284231a74588f28f21f295ba2c17add47c79286328d94f205431934523f1b4a62213a8fa7aacb24a7996b9b76161162d9a223b2c95286578286e8f250a2c993560ebb10515d4f41d766286aa2c9d58b4c8f99616d0faeb0ebc90f46d114150ba0845ac4c12b4a61c49537888a1eb121eb7216bd92838c148d43da297))
(br 47
(k 8 17 0x4787665dbc1de14670fe87cb465b54599426088f265625694e2cc46d66a1304b12b4a7de8a130450932b12b4a7d49543266e23a4637a1e69906608d3214c11667f168bb3048b0c89ccdc6f48d0f34c832adb4116a1374c99b85b4cca7238bb37a462dcbb4ada6418b387d64116dd414c92d8de9190669a1f451764198a5888b32cc53053e5995a5397b36e1f3113a60846906304615093ebd142b110a50acca745a3621e9d13e589668b17a852d82dac48517aa1304ad1c6879162da46b33f89f3555329e8face324dd8591f59cb382a0f5f14347e328d94347e2285a0a6f0d583a2a82c8d761164faeca7314325163094e4aac5a69b)
(br 42
(k 8 17 0x4b54d1b4ad234479662852b37176459263b0de68916152b32ec9723e6e4d15a4b92bb50ba36b6a9e9c46c850992b323c9a1d86d2b48d4a93d1b4e36d22a85a1f250bb25e8292916dd20c82a22cb065cdd0f4594f225a6a710f3257a25cd1369051746d2b445d348d5b52a2dca1418a92dc548f70f1763dc450b6583fccc3fa328b2f691d0454e2c90a2a8cdbc99917451074170e8c8fea296665a3c65ca495c6dba1456e9930b4651143e4a10619a2cd546c409c68d9aa9734d4e9b)
(br 37
(br 77 (k 8 19 0x354f909cab99290a1f71105a0a5a3d9aa7cc6423cd55898a5495a7f30450ca9356e2274c52a4ad3f8a94b47b3e4d58c9821aabb34c9712e951b6279fc8db045a25a54c645e952568e34a8b4c10cdb4508c2688f9354d12c6e2346324a98242c7b354f924664dc420d625498a569fc38e82108f67c9ab193048225cbb1a6951322ecde30a4a7f1c6c116d64286599c6b15254f1ed418886997665c163e90a3615d61623411ecd58c89312e69c452146d057c85e8b68b2ecd38385e8b6b11ec91d0444be61e495294850523f0f17a88ab2c985d146e97a6594120eb13e48f95e8a3e47b15c250f67c8ed851b35924a3da4ca08f658e9c3d9639917a8f996429b212876c29278b4e9454783dddcb1504f99496322c5b719158d9ab31) (k 8 17 0x8b19d2d35487aa4829f22b49d354a9b88972990f97a323f9824946893253a54534647f3045a1b4c12b46a91ce3324928a72652a29a323f9822d028f93552f5c5192364a87a29a322d304336d1165393222d57368b61b44716d2325c83bd8ad9991141db22cce3878bb25c8f116a732c822645b2528d9b456ccc4bb645bc3cc10cb248b636a1e4bdb232cfe609040a264a714d1921f2f304659fc5b591f254a1e34c8325e22242879363e34c8325db21144ba1ef93552620cb6314b3304a765d144cd2938e22979aa117058f9118ca3690a2a47d2146d057c8ad29c838386ab168b1ad6b36e1f31))
(br 32
(br 67 (br 152 (k 5 9 0x12521e83c7c928c54914e389ba92a146493b1109d88b64cb) (br 162 (k 5 11 0xa918b2d2923149b1111262952569766d8dd9496cc113a5698253b646296653982cb) (k 8 18 0x14d2a4d54b4389ba419bc268e2a49968b27a96a2a65a644866e65a92d10335ed0f48516a70e33f9b290a1f2508f1923b9b8e32cc8f268c14190f92850a2c99505256e88b53860c145098b1165d6496871374833794932d164f52d4c93732d4968836af687a428b538f94850f928478c91dcdc509924b93460a0ca721f250c182a16cb26e3293a94b76b3bd076d89aa54a5a418e26588b2643fa33416e88b538d94850f9285991e41cdc45a9c459325393aa0b7487c9482a22cbacea492aaa2429ca33555d51553525b78add894d4970a338ad6a905465526357b2d65b23eb9ad70f968dd0c1ab8fe87a673725288d2487c94998ff2b466b3951c69689722cbb09c87dc5198f84d8898246c8f204d5274ad5090544525484c1428bb224992a4ad274b7305b22cd0b29cc1415976d))) (br 172 (k 6 11 0x9734cc916d5897a6096ea4a0c8ca2a88a16cb14338ccb4ba363251669a9c988fecea32a28c9266525047b29d3add0e3889928aa36858b12de1f25) (br 152 (k 6 14 0x26acb5b63e91c15254842a4d56597a6ca5b190a782a6a92c54f9282a7a9253c1d1b25248d4146686d8a36c2a5b11) (br 182 (k 6 14 0x1fc970969928b1fc972a5036112d8c9835317a6e98a3695b450a7458fe4b90a54b8c83a2256a2ac2a86464b1129529d2329294ec5a3e71c6c83a16d5) (k 8 18 0x12143c4b9a654c644ca4a7f304a49ba9294e43d194151165d1494a2225cd38cb0e496e265c8f41cfe609493745ec9f459765ed2ebd216d920a87a16cba2ddc88a1683a1e25b1143d0b41e8b3b0b59a25bbd9056caae90a1e364cb20cdd496325ed574850fb88d33650fc384eb74713452520ccb3f9825052d4a495c148f996a393e94a8282c651b17d92a0a549ab0b14ea4c1c20c972dcc95ea92f91434ea9a56a924965b11a2f44689575ed213654e6589d6ea923664a1a292b8d29878dd5050f46d1941c2ea5a6ec145ea9296be4a4a5b11a2ef44159646c9d6ea4a1a719364929fcc1bb822d7a6ca9c7122285b2c5e9b296b745354187a22969f3251ba65a4b3ba2ea42ae90e750f298dd1c4d120ccb494fe496e22f4c53748d8c98217a6ca9c7109d4b6227ca172525b4917a969b2dd21e6aa1682b2e8b95)))))
(br 152
(br 27 (k 6 9 0x699bb11454659ba34d4f051298f8e353c3c46adaa494f0716d2691b22e6e3894122dba92849a2cd35399687) (br 22 (k 6 12 0x88a0e6ca1f411773321f2520e87b4469a9c5d9114f5294150743e82274e34a47f34c3f8c237aee669291b12f0f688310f2d325d4e9b) (br 17 (k 6 12 0x2352332c949a65d8ff3353c308b68d9a6450b64b9a66f1aaa9a372521ed12668d9a6a70bb2b6662290f46e4a2dcb33783fc15214650743da234d4e87) (k 8 17 0xbd1239989751dc68d8c98f87b2c653111ba649a715141ab8fe23e8b13c5b34c7f9983fa54dd32c6596cd3a78cb20da253c1446976649a64aa924186ab4cd953c1c3e4623fb3a598dd328b3a87334f54747e8a1ec8d2c5c60ec93566530f2329686e95b412678914e7b11254ac49f889118a91f46c8fa7a96c65217c832e8232e9f5728268d149b9fc419973329e0a23e839c659a6c5993e91a2c539ec59b6e1e87232968b129e228d9118a84594f5751533485f224c6496ccb29e0a1262da2c7b36e1e052662291143d1b9291941d0f688b316ccb458d35383c1625b124d988a2a2ee0e1244f34c9716e0a47c45ac6bd92e69a74a0aee58b8d2987849a9296a22429964911132c93450835895a5b0b12b622d94844e966949c622e6e6ac3d0e19))))
(br 162 (br 22 (k 7 15 0x12f1147c4e95a5d9525b11e59b646aa4ccb29c0531c46259a761e159b26094f11c8f4cc99494fe1931142d074157629c5397b253452e2a4ad29cc9315a69b11e358dd56966539961a7111970512e8fa0b0b0998fc3c6ea930729d3637) (br 27 (k 6 12 0xb729cc511238af4990e268aa4c11ba22ac4ad21e4b8f66987923897718bd14e9d264b164814829371a70753e221164d8f8bb324b72b4b12d8715252529d261a70b1a7076c84bc450565a1d4b) (k 8 17 0x12e69c4434e9e2f495459a234d4f05116158b64b8b33f9a70f1216e92e5bd59649aa82c2c609333f8b64597669c1c628d325cbb888629363e60887be4454bcd5498a92dcbb324b626525344a76c8c129d0b65a1c34cbb25e228f98235526264d129db22ecb66583c99856608419c664af4cb458a78d9b22dcb1354a91e4ad364b6325761c42d9b37d524792b4d14b86cac5211c5a625c5898a3c93a569529989290934305f222a5e569aa931625696c6092ed913a88a16cb4386416e1e159b2608a7c150b43c8f41cfe0e23fb2492b75766983dc450f3e52e12e5dc445dc7c315524b95a5d9925896c29df222a5e6aa4c4e9823f92ed932d0e23))) (br 22 (br 192 (k 7 14 0x4bb657b2235716c719964ca4a7f48491c3c1babb2a44f34c978c92a17a9f9766f265253f98287a6c2ccad8ca5e3f9821075d89e69a1e4bc6437a4a7f1c6c14d8dc1b532574c24151168a4a5383fa84d3a790f1ba41a4a7f1b287e1c589a29514e68b053759) (br 202 (k 7 13 0x83d24dd29ccb0fe87a67371bb191b3250fe8ccac4ce6eaa8dd8c93395a4ba90a1414dd32cfe3397669d3c568994a8d32a49729a5e8c892acccb3f8a7196e346d836d20e878dd32c87c94833f85dc44b13452a25e322ed8242d0543c416aab5976479fc5e95a46c642ecfe42a543f9768db06da9b) (k 8 16 0xb11762285a1e9912da098447a567190665ccc87b4487c9469a9c28505374cb3f8ce5d9a74f0ce549a634d7632d2e3549d38c37a4ab332cfe38d1b29d836d20e8784cb7487c94cb20cfe15a616c4a98c8812c4d14a89746c7f2ed8242d0543c3257627a1e6992f1912e9532e42d05a78d58391e7f0fe5da36c1b6a6c43da2928a94c94e4946f21ed1264a711850a0a6e9967f19cbb34e9e2b4d113253a546995232d2e531f282cbc56a3659c6471925599967f23653b06da43d050833793299a4a7f236719aa9524288a5a68c64c120e82a1e494dd32c833f8812c4d14a8a98c92960d6537bd133344994a8c9284763446126906659ba5390f928e33455553d251764ba54569671927665cbc599c6659fc8d94ec1b6865906929fc68943191a29530482a0e879253f84bded2d4e6321fc854a91b60db537a9))) (k 7 14 0x19237a2cd32ec5d9625696c4192e34541ab88325ca7bd9b4a395b330ce5d9a64bb64598db71c3c508ad309a222c9915a610f4b13470e0daa1344b1b88a1184d18c92a60a6c4b86b27925345335d83794e6d124609764bb64588b6549825d95b3316e59c3d0e2308b2b54241592284d96e9a64b9078786134485a0a83e1c271a258dc5193053637)))))))))))))
(br 152
(br 82
(k 8 13 0x29cd10c132559356666994f5753332577192662375d97a761045998351464236baa592e58adcd39486adacd190c3c9997669992354e34a61f150c12cd3946aa65894b34c534fe9e54cde1965ed4c34ddc60a344563eb199858ccc97c3d4e4cd4b4fc71902b0a6e94c3d1968c1443cb38c9a66e95a64894a375d119b2d3c6599256cccd129e68e24d22f54f29cad2ccd14f89d174dd2b49fd754f1168a92e42a9c64b456311)
(br 67
(k 7 15 0x4cd1f14e8faee4bc6c6e933a392946d339f9238fc446e9a7151294448399a7e12ab9aed3f28c8325e3e38d3991c1425eb655d1f376ce3288fd749760515948b6d7440e068a324b129e362c5c622cd159c3c2d916b19762c5114852b698e391906152aed161f070a32a4de1670f58d3308d87a2b1b34c6b2368ab6ccb538a911aa73749505d2a52387acccb4583d9170f46d153e64a43d192a5056892e91)
(br 62
(k 7 19 0x2344ecb69bac62fa9e53ab495274d93443aa22c5354cb21e8887352c955b92e42b24c10bb58cd38fa86a7a7e99a7295a5248d4f50c15d76aeccd2d25694cfe220bb99a5b118c93f8da2a46d057c82154e51b14c114e60ab44092e8daf42235d456522535d4553a2535d6068ab7878b18cb4514e389069d23c53b8c4ccd38ca569ca2b533560e9b)
(br 57
(k 7 14 0x29c9d24a458dd2dd4eb114e10733344a75bab4376228aa0ec50c55392e29d62c916e4b9f254b2cc12228a837906a3cccbb25cd31333463e8acfe0a4454f91899d6ca3d0c64d9c54b2c4b94750d4ee307715c97286a75492350f0228711536bb450e332f3a188ff298789723e772b73f53e36121c387941a473315271a8b0f16264b4c45aee0e9b)
(br 52 (k 7 15 0x11141d4f5ad665193e5b9828b25c4b8b725d5a6f1664ba368a89d43d6e7cc94878b382b442674538e2212f118d8e38a8a334cbb4fc471a34725e0a5649338c25e529d0b7ae9434bd144bc6e1e2a6a2ac6a343cd32ee0e9b) (br 47 (k 7 12 0x30a1e6890f4851b3e64b4b29652d1b3e4b79293c1625693c61878b788a0f5d1aa889f283a0a850fe3561e92a371514e4150748d4606f33bd923b19333f90548d075d858c1c58a9da64463634450ceeb388e1e48b28d4e83d7494a36854561e9b) (br 42 (k 7 19 0x374ad0b345842c151146d4e2264a688a73452532c477710f34d075388d4588d3751b454f99290f415a363162998949ab0f4454e929a33b0c12ce0a7c87f34e0f4f15750d2e5d9a69f8bb99a5694a72247454a4e3889118c8978da424a4e314f058a89992e69c651b7c8a94549293351d4ee315225c61c0abb4507649ab32914e5652f1b87883116699aaa72560e9b) (br 37 (k 7 17 0x6488e699064ba9c5754fa58c24a51b8a9528b1f23d9bc4a4e3588f697a368a9f32512d82a0ed1162d51634fd338f894ccd2309754926a1a47454b4e388a424e499a5b118c8978d92938d1b47c53c162a47d211a71946df23748aa746509715c6554b0244541aed14bbaaea394ee3127291c6ab94f1b87869a9c652725dd148f0fe2d946e33560e9b) (br 32 (k 7 14 0x1152a516308dc6f0518de2a42a973329642952d1296429528da2a7cc942a54e308de99a4a68cec444a346e96429528ad3c32d4e688de970bb4a52b4fd334e51982a3622ca78a855d295dccd2346d1f88838e4a7ca0aa90852a5c6b08a98da5381253158786ac54852a5392ee0e9b) (br 27 (k 8 18 0x6d996a729641eba99a2c71a368a9f32520a90a3683b4454a2a4bd1b5388b21666309a25c51546cf93564b770b32dca787a3629d251bc8b88a2a828a73560f9f1155ad1625d1b539a23e64a12e69a9c87a3683a6f5d1853308987a368a9f325346c78b2228ca2a1846f4cd257c8d183cec52d168a8a3b188aa2e663fa7e8d90746da74f0d38fa9ea1a5295a669fa7234d431ba69ccd2d4fe22909334e496c463225e3647c9994f058a8c3a5292a43334fd1f46d057c8a7374cb194a392e53b8c5dd4755ca7548b2c4541aeb03452b32914e5652f1b878e354cd50f2699c6a99aa7108d8794669a9e0e9b) (br 77 (k 8 19 0x5dac669c7d4353d291a33f4ac5497694ccd3914f51e669693347d299fc452112d88c645392f1b25271a368f86125c8b29e0b151194a52599a7e90a3e4fe3682be413b11466ba2755269d8b15d2e8a97f3755b328a916d7711668d5cbb91d47162518de56a5ca3a9dc61b792947999a2274e353aa42c56588a9b5d23e9e9c62be068a2ba8a8ec5b94e93566521c6add5c4711651a9cada5e370f0b61fd0646a4664823cdf3348d4f504a75182dccd4148cc929ec6222b123cc9698830de4194ee317a4aa9253b02aed161e514d522d7707) (k 6 11 0x8d9f32541c6d996a720ed115242a96376228ca364162a465057ca0f4f0ad4f652548a988a328a8ad465f229ca353d333460f3b))))))))))))
(br 157
(br 72
(k 8 17 0x992ba8fa8a3467b29252a1cb4a921eaba8e538649a4b15bc442dcc21595b93e5195b0f39953191ba4653f54d2987c545895a59982cb90fc38ae2a70f46c8b28cd353acef913d4553346c5ba4254c7d438794246c99c3ca947e326ec2c48e1e3547999c1c2bb0b5466e698a6a7b0f4ce4295a464863e8da6a5490f053c3d6e60992732a6322929ea670f8a8599530b2c49f88871a8a54c653d4d44093a6ac560ea5)
(br 67 (k 8 17 0x10d4944cc65cfd4551e1b23092a8e1a459a72b0d395c842f74f4fd8b34d7386c6c2ed1ba0a471f17669886d3ce38da5646e3f191766986aa234f8da5634cbb4cd1b9fa3f1529292a4288829d778ca22a4d3d738da7e95a3ef9142aaaae4651f469069f91b4fdbb0b246418feb1977071a24a5211a62f94f0d2bb3d1a654c66b62b4932a4a72dd478f90d5153d454f94645061aa2cb52383c3c236dd20ca1324d34de1a9a8dd42e424cd1b196389ba64aecd38c88d20c8ca84c934c9990669a7f0b8a8429531f0d394a37370d594acc4a51b47eba99cf439c6439c843563f1587842aba9ec3cbb4cd394d41831999ae65d95d4ce1f15838879a70b0ddac8ce54ac622a5) (br 62 (k 8 16 0x2661e9525d90fa5a36204c13468b19182a8d2499a968d88ca473383a1f3d2cab89aa86ce4719aa8dcd48ca360f2468d2b7304c987ca4182b8ccd4b46cbb8c8d54a61e69c54568dd324a145616374d34fc449ea4a94a8227eb721b5751e4628c8b34e56234d327e69b25298f86494eb9c351f8d84469ead9c7334e51b4ad1f8c8b730469c462a4651b47df247c3755b2d992a0d5cafcfe1623291add4713ea708ae1d4e2527344519185155bc7c3991f458fecb2ae91d0e1e116278fe5186e4648d284c93754b332327ca228aa5a91c3c6e94264aee0e9b) (br 57 (k 8 15 0x23f0f04edfc470995193b5b50e1e223334fd0ba783b50c934663eb712334e7e8fd9c119526b6a1a362f63f8765e1eb386f34e9ea7232648c93548d91a22698ad9a26591d431dca74ce1f4704f22a91d547f0dc79999153e464c652d48e1e374c95dc1c69a6e554d328f234de1a16f1f4dc99cbc64977478c820e32919a70d8a88f9a69bc2cb127e2235454f0ebd8ee4fa9c6f0bd539328b0b79496297a368aa235d11a5696264b445e8b761e3e33ab653a8f338786095a64977194bc8cc7c589930f21f111338c97687c560ea5) (br 52 (k 7 17 0x772dd0722246d3f34e1a83d3c95a369ca2234e535d20e659c7330a134daa71a6441cc1a5aba42b44879a65d88d9465d8b6859a74f2b70fab848cd3a7d5d0f0b84e2ed57b388e1c63b8bb1dc4f110a323c3468a670fa388789943e2a27a72a315d4554387a3e8b216bb5b86aa2c9988a4cac6a321a4ea8b0f2ee0e9b) (br 47 (k 7 13 0x8f88e41a1f772de5dd9c46cde46e466994e50cb356e1f570472ee1a4ce2a57e2223511919434ce1e43c6f53d1caba464551948e1e1e66648d770711a3c9061dd76b71a6111a7d5d674dd074594552c56c6d5d4c88cc350b2330752c8aa4288c8cd3998a5a6e8b16264b4d4e4a51544533879190fea132488ade2a329446baa5c3da2a5) (br 42 (k 7 13 0x43c9fd9c4350b34e9e87d5c2c62246cd58aa1a56cd132d3387d1c21a4f87a364351b459a6a7087c5485ce44f51886c3d1f4588fc2d76b728a1e486a2c7f9990d51553878435bb4535577072529ba3e91a369a93942cd352e424dc7719c8698269a9e322dd3f14e264d5919a70d8a854c351b16e5497a58a04142d129d6658b561e17719515394d4869aa71c560e17a812b50d46ce32c622a5) (br 82 (k 8 14 0x2e72952ca134d3717622c9929dba50868d1cb79191b9b9a70d1a253a66266bb2a53986c6453d4b48eae284d35ba8e53c542dc7727cd5458de4a53d43490a7a851aa4ea531552d4e2528552ca96891f46c5996e29d6329456ba5dd5b51e670f24697976a286aa1f4b2ee3295a723566a28cbb2d6999aa4ec3e2b070a92dd166894e41d3753c50b453310a69a9ce3858d3284435074ad1baea6ea7a670b29c50b46ee34c8b3453f11) (k 8 16 0x47d6715b32e9f5723e0ee7eb729c7cd1c2a5028da1b0f41c69a3e9fa1e23685a7b4f43eae55ece0fe51c34f943e8e46cd322d4e0d6378ea4a906a322c85aed6e4b5154cd0f2ee0e0ae50e1f575dd672d71f4fc470de46cd353d1c419165dadc9695387a665dc1c0a445253e435a8eb9abb0d12d5bc93a7a3f1b38cd50cdb41ba65d3eae21b3f22d6e53869a36b1256f91ba3d9ab0da38cb56d438790f4ccbb838a7d5cb746ca71f26aa1b47196a1a370f21e5dc1c33591332ecd38fa36ab91f46e7e257477c93f858d122c238cb53a8f6f28eabaa55d8783cc3cdd605395746eaee0f45)))))))))
(br 136 (k 7 14 0x232aaadcbb324b30d32ba56a1b195b83cabb1925d7643c83598adb484eaeca764d94699921a6b72ecc9252b334ddc59d494d66e9fa429494b539294feba286af9963236557d679bc652999894c651b47d354fd37a7c2caea9e6894e69a7c3266625297325a225d4eb1) (br 134 (k 6 15 0xa94e4bb2463063690d2460b02306ba27a72548c156965265055d8539a305375622ed931f0a74b93a45a72b18e6999599f9925496648576cb121978b33493e93) (k 8 19 0x14f2a2bd1a49ab64cb09ad757953eae8d9a71f2660ef49182d9182bd24e3612f99a7e8d9a6731a2a88f439e046894e970fa68aa4bb8f865c2c9aa671f1a48fa7c1f4a74cd518593f372a7478c84cd1668ac49f91c145897a24ca99aad92f632182bd2669cb6616978aeccc82aed398fa57070d197a66345338f96b918a9a166accc60561346bb378cc3c4b99269a7e324ae977058f8b127e4642e361a4c0982a88cba7c2ca9d1e321a7492ba689831f1a33d87ca4176d33760e64a3e133078ca361a71f41d4e5ae1e325a321)))))))))))
  · exact (br 91
(br 102
(br 98 (k 7 12 0x4c55735564aca641da863496132e5dd956f10f2d8d35b969274fc98c3cdd8f8408e246cb50f3755f1d2aa6ea628790f8f90f81be49aa1e8ec2427f370dc8f968b356c9b8788d07346916812b49d13f23d0f9bab64aa6411695204ad9693a3283b97c3b2551d4251a695589529a8aa7487a669945dbb11) (br 93 (k 8 17 0x20634cab324761a51d129651a4f94765a44461aca6412876aca749f13221caf22d5647df622d5d445094b8fb64a542ac8b424fb3252a529dc4c8da5792e4e815eab96afabba17113252a4f9f418490ae2fb22d2a2424ec45353e98252b74529825950b3e5924b88115c9d23df69b0376224edbd454dcd20d24c8fa4588b11435214c4a5b29378596f2adf2ad034a3a85aae22594755446940d320973488b112050b56982d1) (br 133 (k 6 9 0xfb1fd1d4343f9339f937689273269e3753f112f469a4e21ad3b98d349d73649214d4f97dc7c26d3aaf) (br 78 (k 7 18 0x7f0e240af53b40c8ba4615b4d5655d88911a2aaa9ea7284a1a22f6548d1190ccc9089b8ed6c26e2281a769ed44908a2c45094e50d48667471f6519564db3ac090f324d337622376762670f81c5426c9728e1e0f497194797d898c7511295a62549b28d922dabfab681a6d1a4351522a90c45bb1f) (k 8 18 0x11d5bcf97d92334d168f161374c13463a88d1448e3a889930d22226511b2953194732e50d34838a3cab468479731f22f5b8e91f4f8458b3558ca399036f1577d0a92451e328e6255036127d0d3f8b90deab4347f1c8a90b63bc74692349f08b47a76398ad5593e869fc8612a9a94a40a1a5c9a44a94b5325a88a3ead8ab3fc749f268951168f1cc8f8d29da06b90d22d8ee81aad0d08b40cb355a1a9d9fcae1524c9578915439d1d3123a8127c22d1e23a8f264ad2cd564f9fcc214a22d2b62cfebe93e8f0e63486947d4c3f8ee1fe92ab434d715)))))
(br 100
(k 8 15 0xe68fccc47d473f21aa993b0f0b348e1e9fc0cafb0e91aec48839a9c9520cab23c40c97b291a58a46c24e54b2ac7340cd325ea64cd1f1cd3f1fc972ec4b9767d21dc64ecfb9bcc43ed59455627caa64690b16c832cc9312ee34889d12e5db8d53349532672b27f3b42cbb39848616a9a44bb3e8419cc4ea1e5b40c57e3e4fd1ebb0e35aa5d372713d5254750d4121a8ca2b398f9194566a63d0b1c50d43d115245dc7e6623d0d18aab9682f9066e93f59cc8caede26732c58629f559bea3c564be6ea75539388aa74498fe589770d1365196241d4e7613641d854913b5398abc29d622732747e16139c8cccb2a069dcac9dcd4a4aa32713ac6965aea7b318aa8225691a2f315045398b357c93748c91cec91d661a2757325c9b9c73143642b9)
(br 104
(br 132 (k 7 13 0x5f4fa750977194e4ed8a22ee3364a7a6a345949f5d8ad205b2629c71111ea2a6e4093f49dc61168d27d4ea5151568c6a7f2726f2345e9abe917b697d38eca48d2ba291786ac42bb3723c815b54d14359515656c858aeca34fdc71d) (br 82 (k 7 14 0x2c49d9279b90271956414b55568b11223350e3204ab468b182cc5391c6228e34fa3e53a163691a3650b56935bec6429e8a989572108b8f93947d2b9dc34272a5c2c9ab2882a330b3a94e146a2c7d622728ca1e98a3c4787624cdc8120a8cd15b212e55cfc4bc9dc71d) (br 72 (k 7 15 0x8f92699a5a8ca8a38e63051332143445a1a4ad4b5bc52d2bacadf5b47d5320a96a32b8ab3456c81de3f45434ab4988b364ab53855ad69dcfc4bd2c7da9727719491666989338df682c9d214661628c9d9b296a630f4fd8b1d) (br 142 (br 57 (k 6 14 0x1ab42750395d9268fa16284d343c9726e71aa6350e26d6c83b20cea9923450b0485a3e6092ea915687b1458897468a1234ca264811d48d304da2c58a87) (k 8 18 0x28d0f14f4dd7642da6364519770b3151f9fa1e8714521d1fb19054b67e2a61ea5ceca9ade1b33754e1614e818f91f5bd0b71c9c468ba284993298a15250b044c942351c68fa5c833e88cb190eb7a7ea5a4e11e37a1da687871a1d274b8b41d562628ba3c91a2ed3254942142549346c98a6095271524833e8dc5597626476206b28b9521d420d2e1aa642eaa48d0ba6cb04c53e904a2a1a559c64785d89e4b8da99314c1234fa4b047d6d761b61628c977189920cc12348b2a5b26285d9fc6f216969b262cfc86c7c5da3d0f439540fa793ec4a932ab15640a84b15d8992849347c6091ad92c52e29649887195b250a34628e315db2992c546364b16997c30a4e4b8ab5d84ba4ee342c1e46538db21fcea9901936532c5204519a64ba344351ac117628dc68fa84fa69)) (k 5 16 0x6cd1434d0548e9aaeaaaa49c6a2c4482cd5314e488cb446a5a88a0b1926a5169b21)))))
(br 105
(br 132 (k 7 11 0x121165445263fccc2849340d4f3d0559fc889aca75295247573150691749915d5a5494a8eaec2bca0cdd451255a29e87cdd42222991b68d29450c751e2c2a9a850223aa6a04752b4a55cb647d9761a4d92869e47491a3a8aa670d14f453f8db3ee1e2e55eb1) (br 92 (br 134 (k 5 7 0x4cd3d123a7ac4a52569ca47055644e9265894e5750f4fe3f1d) (br 124 (k 4 5 0x40d33206a724e90a2f0b23ab1) (k 8 19 0x5894a596669cd64545624cc9c43d26069174998fd053a23f394dd4e21e9fc7d655889929c40d3d175067a2847123e81292b18a8498f31722ca71f46d1a4a50f23aa929114ea125653916b12e21171f5269e14d7156d45b4897416cc74c690b3aaca3094e9e8815462b3513d27a655063b31123a4947b98372a49743d3f4553321e99c9c53cc63e42c246169d1f6b15785292371584b10613e8f23a93b416cc145168252a6a205495ccad94ed98ea6321))) (br 142 (k 8 15 0x1152ec4ea2a28576af1f4910509fc9a1c91f444ea47caf9e8889d4559fe2a4e88b5d939245310fe9092287a8486c454ea523e969264553d07f85a2a87a3e7d5095e444a72231f52b74264912952a45cfb264a550887142a553ac4a28ae122db22d3a132538ba7d2048d0710a532af0c24ba44488faa920aa547852a3d06102189f4610fa711942e27d408c238a2299234af10288a94b16e88129c571942054115c999f92b3fa1f3723c53a7542d9) (k 8 16 0x29a589f282a1a87ccd1722a8ca0b1f1572d11e55aa735121414b18f9196c9f28185d952a5ccc9ad76222a46ca9438ad438a42dd1dc9093517d4988902ad0a33fa0c952c55e445032544e9ba4a90658abd0e274d92b47120cb123e99a42a72543f962af48d142344c926b5254aca851e284934e9453284d60a8ca439113a49962b52334f48d22244d217695a3ca11065094e91398a92349d2d49527ea1216a991a7c92a913e91f254a592b5314e5692b452333723e9ea2a29db242cea8f14e8fa069d5280d290c2d1ed92c2bb2c4a8a7a42db258d144156d4f519486824569a456b22d6229d22a12a9d85a9658d4d5f2708fa7aa724c9d48829e22916c84aa456240d494dcd91b288a9c479028311e9b956ad2554a364b11f6a9ab55f31))))
(br 98 (br 132 (k 7 12 0x13723ce30bd3c9032f66e1cc6f5392b1917a8893d8e937574bd4751b0f13a56932474bd9b91d4a94e3c8af5caac49d3343e762acb95784e97255863411457afb09badad924c2bd3b288e28d4d6824889d51438df43492253ab622b508f38d37469f6b1) (br 92 (k 6 14 0x5a63e9e84997aa7a3f41584f243d3f1e4a30c1184faaf6e90f28d274e64628d0f7d9571d23b310dd2ae3a4c96315) (br 142 (br 72 (k 5 9 0x7f304de53c3c1fd272bcb3b590f2bf2e4b67e8d2b22049d4de1ea5946194b12355efb) (k 8 19 0xdd3e5273046089d2ad169f8d95d8ab51a1c3c93a21d465d9561921e9393f518dd5d88c609465d8b42d8ab87a969f9465d8dc1f4f2469f6194816e9564113a7191e558ab194dd304fa5892c264b1329ba305565527e306961953f132ab375762ec939397c3f982254872ad4b4583eaac55b757610471444c151962690f228c8b6e84cc452d5587d2051a609627321e0a787b7495459463ec651024a91edd5da6c1c647cb50f4684991637936812f440ac29d2c48d195f623296a1e8110287a5b414c5112b68590ec155846a3c732adbaaf)) (k 8 19 0x4650343d3f4ad2d1c7152062344e8d2b50875ad16229e9115666a26ce3968aeaaa2a71f4ecd91d4f9a2d05112f5598c84ec3e2a222dd0dea712d4ee6e504b13e61e163114ed3d4e5354b4f991a1ce62ec2f5113e5ba4aa6cfb2713608d53a6d37879573105ac9c93a362243d198a84fe229aa328d1e6629114b3753d93a3e8ba1e17c9537493c3cab8888d2d4dd11aab96888982ab9885daa6fb2ac5e96a5591b5b08d40a227ca542357134982dd8c85692293cd5315646e957112c62aaf)))) (br 108 (br 93 (k 7 15 0x26c58a94af42425caf29c87938b129c992a4a18e8b54661298a3c3c92e15e3caf4a92c4b5102a8a42a56e85496252b74793b840b75051e4b11baa9424992d51e568a5464a5c14b553d148292e5a95a14b491c542414b553b8c4b820542479f450a9e3a988b548c9728612102a11dce31214fa3aa72b54b37) (k 8 17 0x204459268f38c53c8f99ade4c67e87a069388f275314ba6c2b449a288fb088fa988b21e49a6d0209b46cb437c6490ad5c624c9b4eabc42c9f88a929ea7282879465118e9112891d90887a3c7938e62a510f2d4208a290c651e25d029189b29d3b0914e37523294a7a288b09f4594657a7e93b74375023a94aa104595ede219265c59d8f89326eb626c8b53c3c87a4e5190f28d27a7c8e3a476624ac1d503a0a844fa9f2314a5889bdbd3d8ec3e12474b123ab2b762a2bc505473f16f3790b4ecdb3e92e53c9c56d6f2833d8ec3ca0ccc25e7e93a671f0a2d064e4591f56e672b0a74cca6ce8221eab7152669cc8e0ab90a52c46ed14e60fb450e3530f282a9c12f274d9458eb750214259c7491142a59b9410b328682b5923a7a2e53c7498a3b21455c60693e8da5090f3ac748ea953114b150ea52c1572c1)) (k 8 16 0x204ab3e84dcfd6352d2185823cfa40acabb34a7a8fc74858bb29d37270bb29c90aa67540956a50a747c93c2d165192e23f1d3aae42ad76af09b53a3e26ca552d277193f47c25d7a4a90e4e88f9f515548e658c7450a42458a12ad4e4c96aa52fea48b551d154a8b14788753c25764891f23ee35cb6c2e4b345c7f8a886a6d372cd621f48722d764fd0f08a9f5024fd568694b3990f434ab4dc744394554d37270b14151d869152ed56af0ab21e933a91d4154eb96e896a6e5596b3f52c8f89121cfe2189f270b3348b650a5c4aaedc6c1)))))))
(br 109
(br 79
(br 96 (k 6 15 0x2e4d9172899062390f4d8d947eba11c5f20c9bd18c52c4d95951fca89126f0e294b944ef224f1f112bba7a2c22d3631572474df410b96c98a58a26b5137938798e94a3648ab1572fb) (k 8 19 0x40c7123a56a6c8ea628aaa41ba91cf55147d155ca6e36486ad45b2125a9947914a4ea1a970fa5296add388508b6829ba4b88ea522684ad4998c8870b525dc616b3b21e1aa51c6559ccfe07dada2a6cc7471a2b13424509cc82a3a84a2ab929552bb23416b3727481194dd43d1f88a2a2ac87a1ca323c3ecfc559626917c17d56bb1565d962738e822d563794f1d988dd16c6f103539468d09d47e22b54c52219c7322d030cb274d88aa630f1565aaed27899135848f9c69e8a76ea4649ca37d9571d29aa09573121e55c557217254c3cb122281aac58a22b51266cbee12c51274a8e64e952528538a74dc9d0944d6a44d5a58852a12b52351326d664c42ee3ea88bb8ac9d434d4268ba56a06a90f25a9429191681a6d72d5))
(br 75
(k 8 15 0x9a962a0a0b310b355aa643dc69e9622cdb31d22e45a1f1310e38c73294812c5154dc9c2ba5e8e8b1848a71dc3fb8c3faad0d2754a294991673f43aec40e1221c9d0716c9124ea6c3fa5ea74f4b19382fa4f09294529329fa1d76d50bea490626a8ea9c91a6ac598f8eaecfa0fb094f662938d91766c9f6264446a91ed927449cfe37a9d361768114e8f2754abd12717c1aec6238be7f4fd4a43b4c53a2e2c45a93253b8d159383f91e97a9c979ab1750662c9)
(br 83 (br 93 (k 7 13 0x528fe4851e97852b4e3f1d1034554b3b0ab52a83310d5274d352d3752c9c3548f19a6e284b52f83f98b6f55c4c5a8475b23bb545716a6ac348f69921274a544d57090699568b1a655a149d2665e2649e4744f43513a7869a0ad940d1e1925ad7c4591e4ca4ed38fae489a4e9d96f55d0349e6e23a81cdd1347a3e87) (k 8 18 0x9a952b921252af45c91ec512626c62a4457ef654d3bc9e3cde54d435ed4b97935086bdcec8ca83532f7438f92f1724ec7c4696ac516a5eb55172704386637b556a589021926ea6d09294835e8870d97da758a7f0b94dc8f6289b42490ae57a17f9da8ea7a3e9b2e5922e6de24490ae696a309b2e58a26f312e5276489b294b95ec0c21c9d8e92748898a053684893a1aa3a2f4f075458a14993241cbc24e7aa4a2a429b2979bca2a4281a2a8f11d505354c672a8a068aa4254cfb40e4f1f5c84cc2490a2ab955890a1a82ae55a204ab42498a4e8a92721491979274563eb95882e69e172d94f4de97a3f2726a90a4e88c256a111af85f8fa5f3153c4652f9e98a54cfb40e3e8ac9d92d3)) (br 63 (k 7 15 0x528dd4daf426d4d62aacd52ccc910962b4c3e8a1226c3a069faacd384aec4e9425289d1cd0d5a82f8d6c526c89284b540d56146e32ad0d5992764855ad495119485b28aacdaa156c5325a628c99294559464ca24952cd7687) (br 59 (k 7 17 0x13c2ad722ad8a5698259c3c498b3359c66f0c53257b40d465dc7c17aa898a64d8d2b5ed464595629ea322e96314d58184dc7c2f15c95a4c49912ab0d95cab4c9698a396c6715c93599210f6588e68b1a68c9f4871a7095da268f) (br 55 (k 7 16 0x9d6c82f936d349ae4a128cab0d95cab424d724daf45cb25132264dacc24f2671849d3b8fad4ce04fc9c3c6b9f91fbd8e345a0608f5ed6f55e3ec50c18fa06d92746ca1a4e90caba4ce351854d8a549368ac3d3f40d5618a6c90c93a4c6b324b56982770f2199d3f1c77b28d6687) (br 51 (k 7 14 0x49cbb098aaca32e58a6c9aa28d92324a3598354b9599164db656a60c3c26d8a529aa6099226d6a3ec8393a06459265dc7c22c8fa568ad74fb45d721a6fb50517988bb434698fb4122cfb45e3a2068cb146a9465494a449b2d30472a487559a6bb848bb4fd09176a99368b45e268f) (br 47 (k 7 12 0x41a4ce322c43d8264a8c28d724999262b4c8aa7e81aac28e4649e6e69851dbd7b558d39f9238faec1b271962a35e9aa2358a28d136485c992a308e8b5585198a1f46121526b92ac5cab4c9698d329e45932b921c2ac713e90f131195594269c25768f) (k 8 17 0x571a6ab212bb2cc26dd351ce35bd0351a4e698218aeb7a8e7e55d3f38d764fc8349d664f25a93906172498d67d876c520d15212bd8b945b8d56454c930469b146b38c36515b79c68b4d8b5304c9518c5454e328d670f0b90ec56819162ba41a2ec12d471936c53254611d4b51923dcd235dc7c22ca32358a28c8b5588b049952429f63a5ca1252a8c45aad7a6a87da82a36484152149932484eb1f1324ec544e92651b642e4dd4d946c508528c8b62aac24cd95cab45c956c9698b1a97472969338c5c9268996c325f6a35991d5145493a5cd3c12d4f14c735ca2c9913f47d238e932870fa299173115d4c8dd4b53f4e69e45c4c2a51922556508a969c25768f)))))))))
(br 113
(br 87 (br 102 (k 7 12 0x1354e4a7cc52f4cc23d1a85c8427cde5e897a2d562bb4b4bd274188d2f4fa235112228faf66622d2f2d2425498a85a1a8a9594d4bd96d543787ea3a5ead89925f8b25ad623497aa4c55584fc74888fa90af444a65370f12f8e890aab354245d91f1d4c9354749946838a1646c7450cd53107193a63095284771e2eaca24e6f206fab5a6b2123a9ecb57afb) (br 106 (k 7 19 0x1414cd0637a4f1947485a3e8ca6705126418b6adc3cab1555053f90a6697a5a82a1e8f9358991342cf94d51fa792d4cc85a274b9d89ac853b4ce12485354f44da774143cf94b51993ad416c9b4ec8b24c389168f1fd6a4aacc8e95644d095a91f153154ce0a22d7b16d5b2a52787ae452a5a4655125e0a25556bb) (k 8 18 0x50c74b124e7da8249e1e969215849da0531103418c89dc7d13227198286f29690a3527286a5a4f0f262a0c663a51c9f2671929620d5293c3c8ca3f0588af45054d415f65894a8c93e26d194b88ca94b150aeca085b52e224d5114ce2a11a889265e9624251132a2d5b11a8aa12499629b16e1e28299a34adaf6321735d25e96ad2aa93187d3c8e9f297a32989734128a98973332228e9630955821c81378b71d24e4fbe484a3a8d1f28eaac2063a8caf42363a84ac5f64652d5ab141131943c89a32b54757a2f5151271d4690e4754a588379563269346c7455be4b162b050d))) (br 83 (k 8 14 0x4ba4ca112e51885a76912956625d561468ba4d6ac924e9992e55ca98792f2853b1469364ae42e52d55a765a91153ca1111529367f4bc8f64aec4da6664a7626e4e26cbb8e8a9325722ecb543d4abd13d555354b5154864e465159891589b044d94a12f432429b23a52963272a57209b87a971d49c87a9693c4c45936938fea52e57a46418c9f52a84b51323d91e975d91d14b43e3aa51368e94abd2c582d91762c4c121e7389858976878ea1249c7f0e62d516ad8f655c3c3da5d4a1165592eb34ccad2d455b0522d1) (br 79 (k 8 14 0x5ec4d88753ef70f1362f8ac21cfe4352c629725e9a26690e8b1135a972971418ea2a908fb1ac9b2ae1e218911370f3394fa588742d2eb306f46443aad8a5993524c9dc24a55a8c52d5b22430b2a455b15725e8a5a5a8bb0ebda7eab43d9aa30a2c7d2d7d923828874b9565a9191365ca124649b52a8452ad45297243a5db25e8a10738c8733f953134c49aa222f8d30912e55aae87688919fc1167f50cb450aa2650fe792ac9b6682f93f89a125c90eab2d58abb) (br 75 (k 7 18 0x52a8268962c11a2b52e4cd09989a6266b2447a3e3fa8e0b5528f63ab54cd304d124e68982b13247e63d1317369d8f93ac64dcfc6613693c7c4f11f939373f1fcc60b94c92758cfc49e7f6722cae11649cc71f43aec5d837a1f275c8c94899a2e4cd234c1325361f6359370f2ec49a467f43acc46a163fa2e9f8cd1dcbb2c4b91a2c1326264b48524f162d4b93044ab55362ed0eab) (br 63 (k 7 13 0x3eef6828ca6489e45aec16a992f4c95da3c5e94a2643bb25762ed0f43a6c9309b17c8344e7e48ef622641cfe2e44cee314bb2b4a103b99aae91dec99a5f1743aac1f687d24bdd3d0b938afa967e9192758e5e335091926c98a912692a14268a32d524c4bdf64d8f6c914f5dd6f55ef691c3cbb28d0eb3) (k 8 16 0x1166f15345a16b1a772f0a9a2df64d87b22c43bdc3ca597b42c66d2cce2194b3ec49d254f1226721e9b2d8672686699d2a14ad12f4c53344d255168f0c927af6b7a6609e51519ab8cefb20e3e37864bec4b1ec9b22e1e2c4b33148994abd226c90fb43ca95e9925698acd47a8c5ed3324c0ed53bd8ee1dd365b10c5ed8a68a2e1e4bcb92f64dc3ede2f62d88645c3eae1bca9c3d46334a9244b510c21d8a5a97a4894a2a4c566992a317a2a59a44d8a87a2d1eab13b93ac62777b58c334c9bdd5c7dc9c93e3c3351d7da47672ae4f22e3eb78992c4a516c8aa1ac9a79565255b21313254938e26295216ab5d7c4869238bed373f19a629a26a96255a2c7d90e8296a589924f10e668cd3247d9925a9c56d4dacd1e0b6294b17da471f2ac26ca9a48a1324e22a52a334c989a3ceebb))))))
(br 105
(br 87
(br 90 (k 8 18 0x364c547ca742c58d4c6515d50555889f29ca424167a8ca7453b5421653c9ca3c7d0f82a6a43d0396a3220693264b116249cb4ab888bda1ea590b9fb924a9cca5a7e4f14e8fa7b274e6422c5414461b45049c7d4b82a324e64259d0354c8ca5a9a9f2d527a8ca764e86db485ace1da7e81aa652d334e49cc7d2f4868b6324eb684cc9e429c86cc9d1f43e0a86ae499a1e96a8e8b8349566a932611c491284958c8a9a7f274bd2d1f649c7d0f8292d1371f86d3c4f52b09f3349db29c9275889b56cfb5398b09) (br 102 (k 8 18 0x4851d43449e429890f516224461b332234728eb7850d95119989d133612926eaac55ad641b550d3f84ea64d532486354a54d4c926c544450d99adea3888ccc4c95a4a9fe2a611174ce56275f611e993249d4dc7c2752a41911568c95cc2c204204765c92a8f2744aaac631ed3211e994389d26c3895a4d92a9911d4ac247d6a8fb25c90a22991327da849b648a1374ad52aec28d4a23e8121c8d4d5313e6a620492328c9235313e53a1f51ea29215149d1c4dd255328488bb261a8923a84a22c5) (br 100 (k 8 17 0x455334d4f94144e5038fa962d2a8a972f4fd398a89ca3ea4c555199a1e9a899c550d43e0a7c8c7a3eabccd0f40c9aaa697a66aba83398c84db550d23d5b2328a93386aec5b2daada92ab96d3c2a64e9aa5c9b71a5554d47d154f64269c6a9738f525119986a9dc634ad53ab8fb87c9c41840a6d4b2ed4e204e63296d29d1e22ef90624890321455722676d2e556a4840e3e2ae66a3a7499c54c52c41cd36a7a98bb2c4b923c49d15545934d97647a9dab31) (br 98 (k 7 13 0x4793a8b9571110945cab889a429d1e4e9314751155be4238b6329f68b91740d4e1472da164e9f5331726f45d568110b47a2e262f9205115594e8714e0da81b09224e840a231d425568d1410550b11c6521d5340840c75093e5725051d42556222a74268ab1) (br 93 (k 8 17 0x2f63ba9c4dacf3312a54c241993a7d11e299524293a7b1214268e51ece1fcb392e5e2048912c9e12f2f51e7e1fe0629c6709529ce629a3c56a24850d52b476819fc4e1a3398d5284fe4ea9c9711cc617238a3c893da64455215c93a6c84792eb92a49d0fa9512a4e9dc4bc3331af612d473ba9daa870d955e7ea4a06b3853998d52753249d118489d7dac43e8e23d9111c47b4490e4a9620c6bda06a73ec3e95a1646d0fc6718d03538ed0229d214ccaac261a0fa950c6a5aaac7899e3c9ea76a8a72253aa524299a164868e3ee5e09c9784e5f04e2f24e5151fadb168f04e9bb3884a4293d9f6e0fc8742c4dd1d1fd183ec6e5cd5b47cbc32ddc478b7471d95b5cc5f0ecc611c84d146d2136981a4c516661dd6727e07a5e3b3e83b59d322228e9de12465114553f4be06ab) (k 8 17 0x115545214744851d28e16ad9f61bd36a705f3668240e1e4253211e318d25f029b99b2989250f8e90b7c8b5d9cb589947cac8aa6695ad6a598e0a930f61427b21c935ac5b56d2b6c88724e2a8f8934d899a5693858408fa3b8e63790e419270b56c49a6d4ed508bc549752d03263811b8a38572b56c539330b2124c9ecc63ec2394e930a749e3d472688ea627ca1b591f68151e7e06d8aa06a2a132b28a7ca7aa8a128ac9d314ced6b123a908814c521474b18aa16ab))))))
(br 75
(br 100 (k 5 11 0x1054545d9419ea3e8acc4256b5c85724393647c6fab922296a73456327176cd) (br 102 (k 5 10 0x9909d4cab42050d27576a528c8d176ab2a44c90e4e956b9) (br 104 (k 4 7 0x55c750910d4754a93893d7c86a4f2f84ac491) (k 8 19 0x29c7d22cfb4093a574fb2f89d2b4ab9888f91d484bf5f51f16355372764ea50be102d91fd4a23f1623e4f0921c2049d4354a43a6c50890a12811bc696c8a71ed76475314150908b56cfb26db242c4b5090a81a9c509ba8284292c3690a8b53a164d0a71f4fb8fa8e1b293d75093ee5e9faec90a754a05e5da949d439273ec2790ebb2069d4c88b2ed2b56d0b1762ee422165f49cfb29db217d232f05f1cd63a2a7281a1a8a9152463a4849193c7c18c1b22cbe17cee439bd2642d2f4fc8f1032f90ebb55ae47d8fb529321fe1224e91c2517504424e643884a8253b66c693a8a605232f1478b8a89469cc552f5053145cf97d9333f1454fe3a9893149e2a86c7d72b1))))
(br 83
(br 92 (k 8 16 0x9384b26cabc785f43d165bc7dcbcab8ba4c8aa4e1277d8964d9578f0a23896a3ca2d274902fa4ebe45e9e49d2187d5c2ecc6474f92c481458fb19e2e14a58a2c3125e631b4812f8528ae55a2d1e22a99a2e1ea102148b589575724c9c93aa15241e9577f2f94f12c9b2acde22e1e770851b5022e8c6379154e5210bb50c75314154a3ed5b26d2622a99a8a8786d2b65e8b56cfb26d62d921e9b8f926e2e93c0c98a2a82b36528a524cf221e93c7493c1493c55f626eb62731d48505858c918ca5265761618ea6290a0aa520b3531685a4d171f) (br 100 (k 4 8 0x2ac9d23cd554d37244318762eceea9a0727) (br 90 (k 6 10 0x1210a2b88de58c7d113461da4d0316245d264650d818b2a94b150a23091f6858a11aa4aa4d161d96b42c8b52c95a9a0727) (br 98 (k 6 11 0x126889a2ab2224550f43a64b11265590f3647f439cc49a8a5593a9b09924e3a9109b3b876a9a0663c8b40c8f4989158c9c444751bc8724ce62351e1f49b21d5709) (k 6 19 0x86a16a511f4d8514fe3387a891c49d0fc8b13797881232896aa3ad94444c51145a148ea4e9ba8503528a509e96a072f206689fc8f43850a228f98c8f18f545b24f49d034c9094c4215163bc7556bb)))))
(br 63
(k 6 14 0x5f4249b5593a51b142055a334731f51d26c7b4c897c251d4982fa9ecd42556bb324a5156499222ee12b5192668469164990aab28d8a12a3ea949913f819169b2ad7626c7114655c256a87)
(br 59 (k 7 13 0x5caac4d9f6bb0b94989b2753f5d93c4989b24d7642d3f5597c5184467ec5559926f13318a649ad561ad363ed270f04da9649c4f858f69328c8aa16ab5c9a226d37234a790e4daaca32b58a1723e936931267b0a92752687091ae4cda7a7e4fd0eab5d849a74265729b284a317266aad928f) (br 55 (k 7 18 0x12a2f9baab2349928c7101cdf68591c834995624d36b917262b24448e24d9a25c8d9848c5172329f262e16979aa39a4e4eb510352a9e4d92224e12043a5efb16c9b9584becf2761d6f43c7631a4d7205118d2640ae55a6899a17256a4d8a06349ae4b5648b92b4cd1725ab249351843a124d972c505f95a06932248ec2d568f) (br 51 (k 7 16 0x931334daf6119f6ad88640d762ee165f126ad8467d8bc5d9ac359565309b3ec6b22d2640d570f0c5324d62176f2f86b21e535589998a819ad772f1364894609949c543ed271f31449b6572449a211155b1489668ab64855d14c512b49c9c4995662c256a2ac8710e9b3342b85f558ec5a9364f136439262f74f62d570310255a2d768f) (br 47 (k 8 16 0xd94b50326691d5c26eb64cd235da168193cc19494b5673657685a06a9c9c2d55612ab12ac5aa949b5d8b1324b551cfca297614c9b45e3a938cd972819269b56d7b42c66d0b62c9345af681a7ebb16aab28e9f6f099cfc8b40d564d8fb49c3c6496a6292d40d562ad5b3ed772f12a48942102bb569355a84e90951ae4d110926d5a4a93a50a06bb1055c93684ad5264685d92249becc51f495344a112685a8cb56489328d090b5215264eae4d1324ad3354a2ce81a7ebb2244da2226e06c525651a4c52c2d568f) (br 71 (br 93 (k 7 14 0x5492a8115b1ad5a5493a7b1724d9772388b40c6e2e42e4da9b2b850b352742466cdc2ba06b92544e2e4cd22291c9c889ccf6990712e532871424d83b93a62c90e643936242b926c4acc490c749e21a7ca2a49e42b94c5091d90d445154b53147d2f49e069301f303224b6375bd3f22c6ba7868cfcb54243740d0eab) (br 85 (k 5 8 0x116b909b96a0688b148909b5bc8795a06931215ca3b0b) (k 7 19 0x24250a954f0dd93a6c910d925527091324e8c25645b52d6b21a6ea6c8fa430b2162703cc84512049f8f10b39a4e4184cc9cae438872d9372b12b9389d2798c7cc0d26b9089849220513990a264831f56a9327572ad344cd0d1498b95a95b4dd5a46b14274c51f64c8fa86a4d72256935ab240e24f16c6d1ad4a1d49d1f6a5a56935c95a6891a21d8a6685aae4c534592a3))) (k 7 18 0xc52e45a8e22ba669b09526cc25a9a2bb081cfd735d8562d8f6459469585cccc5a9726ea4c9987d2d5773f4d85da6c937d89fa169186e99aec8b1ecfb28d2b178b92989b4193c7d8b5324d6ad906314b917281a4d363ec4b1ec8b26c835188b27e819acb926d570f1060c92d5076f0bd9f0de5616eb67d86340c8b878b549d0f314c9358c910950a5aa4a9e8794c47558951f4c54fc6340d772f))))))))))
(br 87
(br 93 (br 100 (k 7 13 0x1571fc4847f4e55793a7698d040ff19445573ead34f24e53d413691f4bed221c5b2aeae2e73f2ac559370318cfe90a64498c68287e98840973612770d354b62334f5653155852912479de973311e18c77a583e0c66d4852ea71359384d9728158e42274ab9885cc9e0a4cd274c632216b92ae2afb) (k 8 16 0x10d21a97133858a12565aab13216c972f5022147e16d0e15a5992f452754a42c7f55bec5593e142ab18c6921c9f1567dac582538891f4ad2c41c642889628f15252d848c952ab5eb742042954127cb140a86c224dba18c9b1368f4b895102438974c9268f3284c962a11428f3989510247ab232bec588b147b745889b4091e97a28375270547484ac572d9102b093a5c90e5e85063a88db44f8be4e90944d6c889314be3a7ca545063ab927e84c4d56474204611c63afb4b51517a8ea27193288b2ac55be4389f29f44455af5bac512a539362a2991f48b4cc29e4ea8a164da5e0a1314bd27849325950d53a5e3226485a547d242a0ae556d5)) (k 7 15 0x41429e0a24e1e142b5a761d916a712744e4296927848a58cb6444d6990a1a82a330b5ab544ec8b53a1611e890a747a64a5105379064c5f64ba1e9d10543c974c95ad52e5b2bd3046aa2a869211f715498fb42c455279da16d52e43da1690c354e29ca7c346544b247da124ea16cd10f3ecb54e91e2d5722e592c5))
(br 85
(br 93 (br 79 (k 7 19 0x374d50d53767e8713f439a448ca3092519f58a5f0c5374d53e9cc54840a229ac7519486164458a5e9826e9aa314d5398c52a28aaa4bd374c135697132273108ea2a98c44bd40d8a6ac2462a16a49aa50ae444d426e8968ef1d4244de466ea9a9a8a329e2f902992165a9892dbcaa311213156286ec752f48616cd) (k 8 14 0x42cc512344eae7740c4b42fc75156291d485333ee1654cfc4b4be359b70ad0b17d933ba7e81cbc42da27d885ddcdd355213e86a9927d898a9314dd3257222249a06c52f48c952d5848a34cc81851cb56937622c50f944d8a43aee4766a3c2064597d7718a3e88b2fd3d9a27e5f0a4c50be3db36124fc77898472225f2949321252a248887e34a2d031ad0e7f17a9691d1cc872e4438e684972c5354d14596f57c4e5bc68cbc8fc78c542d4b485335fcbda66c3cbc899fcee81a9c8ea324fd033fa161fd0bc5864a173f59c8b8989f9027f42d1922d0e97)) (k 7 14 0x9f29214936418419fca787dec1fd0bbd93e53d5c4393641a2644d5387e4c50ca76284250e41cfd773f90c26d3d4f96c5393f4b17a6090b44d9a68a5c3351e4b90e3f8b92f4c13461e8b0b1688b9629091a24d93ec52759b03))
(br 83
(k 8 18 0x47a4468d153b11f13475094349d11664b54938c6a895243cb522c25a5daa25d0364982324b562ae490a223650d13b87d1d0b6897219c8b1fdaa64a94295024793623ca54c442e2a40df286a42b91318f8fea7ade9d8e65ca1a9b0eebd96713648bd10e3994a86b258208ea948726dba1e5097d8a526c994b8a527d428114a0fe93a966e7d8a13ed023d8b51e50e4c9cc4f90e8f0ba7da0a5a86326d4ab96c8455724d8f2dd1365cb244d97284ad58a1928725da213e52b647dc7cbd0995c9193ed1f2d54a51d1f1fd369709731b1e278973ed3752d213b87396b25aabb)
(br 81
(k 8 13 0x16f42c869bd0f17a6899a52992346168f192318c92950d439fc68a5c21c912e58a5e9823650b6890b66a7c26ccd328b55c96326e7e4dd0319c4b56a6e9f64f1bad78c9376e63442f4b9f73f1214754f4ce7f6f4385f1dc9b11d5c893a2bec152b9275f6152b94348f730b55c90286a5e3e19443a0464c347da46733f8fb2d4cd374c511d6c98a68a4c871a2b119a8c96a68b251e4744e89d89a12d12f4c11262647cc4cb95ab145a85c9f682295f6dd3353ebb)
(br 79
(br 93 (br 102 (k 6 10 0x12f544651e53d13f25e3a86a5f0b3144593723d0d50cb4869271fd2f2308aa1a7ca226d0c639937210ca7f45abadd) (k 8 19 0x95284475092a4715093681061e6f095087dd14a14d9cc5a9428f23a909091e52f4c5219ba46454b17d8a93ed41829054256ab91363e90e5288a9b271584811842553626d0e4c54a475725b0c226c872d91c2554a398fa5c944255363ea125c995f60954d972fb2648b1f49194440ae2a09e60a44c38a265891390a6c86a42b910e52acd6a0ee22a8fc9c8eb9224b34bb542e5f6c112642912509f61363e96b2720a90a22a514182a42b91164dd45a0c75b20fb4544c8ecdca55eb74b0aa24ea3e8594910450a429d88f43d6c4ed9443a430b24e8597c26e7d4bb647da0a6c942738ea621cc3993b5126e4ec2e2612e7d91e2f90f5b2336516351848858d98ecdd3144d091cc811f63c9428f34b44444c120516ae88121c9b2e68226e8726c47d658ea2a6cae5097d84ea271126c49d3588c2489be4152f91c66a9cae56ac5)) (k 7 17 0x3b3ec9b07f7d8ac0af564f0ae3586ab64cd0fb4899a4db15153f96c21ccd3f90c35515274ff7b1159fd8c24e7f358c5454b64dd5c629a266d2c669368a8c5454fe18a5b26c4ea1a6aaf67d9367fcbb062e4bd304d54984996c2b10e6b21c3c6c962a8a2a6098a66c0c609a266af62e4877da5c6897a344bd3fa966299a3352f0b))
(br 75 (br 93 (k 8 19 0x5cd046466e91c2484becb50fa4790299172931361166316a8ec2c9b5ca9412a59c9d314390d4152322a8ebecb55c83a96243bec8b2d5360c6a5a2a1e5459fbec8b2645cad54a2d48ca4e8aa3a4ea1b9126297a7ea5a4e3f1279795fb78fe9fd0d5d84b5417c2063231b652784a2617f7dabaa09165ab554956c1744d3652af432972c10b92d5135894a02bc9d1ea3a6d132957add04dbed7a3a8f64384ebed4a3e8c3cfc8b4b52325ea38ae43bed5d4c89bc849ba467f84b3466a261f4b94c461ae85cc9d31a08b340c5cc4d6ac90276a22763f2743881276261265692a4eb551110eb1848812759ad1) (k 6 13 0x10926c26d62858a3a462eac46f21e936cae42e5b24daf4c117289a62c91098aa1664b3484a268e88f6c9226693ad1)) (br 77 (k 8 15 0x1f6869fd2322d0343c19a710ed133f91616c671fc93878b981a3c3767e2d4be1f4b58f8d53f95719c2f81f3185f3b9171f0be3f16355c8b8f93c6a93ab0a8a47f4f3f0d59f916355667f7d89d324b943464c7c7f918649ba8710e3f16657131648d59a84095c3f2d91f49e1c2c49ab54935a88124cf25098a2925cc9d134c5926685a916bd324936ed7c8e890962b520531415aa6299a335312e50d64c8c8a838a625a962d5334c9a48b533438b26da334d942d3319a64cfc8b2f8d52c459b24d95c85157b272e4873345eb24936ebed1ebb) (br 93 (br 63 (k 7 15 0x12634c247d3244247da46138fb48d0dbda06993254259b3456c89cfc8b9b8b54144932465b9a4604a95ad5bd8ec4f1ab3f0ca8b0cb61117377d89fa0645cdc86c8cfb2f8648ca86cfd03358932c4a53256687) (br 59 (k 6 12 0x266fb4dc3ec5b3269e999198193c6484f7d88e3f1922d89d2c5f65f0b624e6ca2ad5515617da471f1924254b3f0a148d726690e152fb415aa374a1588cd44d928f) (br 71 (k 7 19 0xa91ba26f0513f215496a96249966fb16a7d8f2d93145893ac93764e870f2829933107d8298a6e942648c53247d5a8b5414dd3241f20a6e9925b1933748d0f130b36a8f220a868e254b556a509ba2c4a11c59262ae4354b14456a24df65e94217a9ead47128450c65b22d4bd62c24649aa5ea6a13240a84dd2a98acd) (k 8 13 0x3242f6458fc76fb192919f69bacc81896a46b518ac93769e17266ccd637d93c1389e818b94364616a6e9934f9b8b103cb6502a515749a75f653ede5f08e1ba6491c9398a8597c6e8d7af2d8294beb524ec93766e1b2b5ae7274b5f73f076ad8b9326e6374c903eb99183b22c2a5726892a628d52387c66a3a4f7d864dcc6a86710c629cc4f18c4ecfc8b1dbec5e1f73f22d033583b56c6b0934e96a5890b4654afb48cbf1f)))) (k 7 13 0x12f1bca5af62f6d9455f61d8a521e168f2167722a11a8c8ce4b1ed1f0305729695a4d039396c354b93ed234dc6f938d93146898b0b47a2c629f63d91618a8bb78c53ed2622cd619a3189d7d92667147324937d93c6c98a1b2b9324c54996ca5a062d8bd325267b14a48a2d1f0f085b44bd3254a89868b2522454c56683256252cdc8791a64a266c96233616d54350e7f)))))))))))))
  · exact (br 91
(br 102
(br 98 (k 8 18 0xfb45c0af24d026d48d2d2cd49a0c94b0c25651d43ed178a849a3468922691725d598077615bd4513d369ba04a087a3cae4469365c946ab6081e4734da05bb1d23a205ba28a125c62a9908f47d314dc8613b9b996a29573148ca20a2ad2d291194a9a6e8d368ad344915988124a34a74996ec449eac220b42c8902c098223e6f2c2a2a6e3897230cccb291a7d45e6245c93d3531262a49331d5162249d231833d5562af90d6559171f46f3444888d609a3494f4369bb254d8d14184ca4a8356c8f07d368d160a6e3e15a4ca0c85982ab10b3ba8299a4a8ba4e149326b2b71f23e6e1ba28a468113a5ccc44e9024cc4491a2a916593157448c944692233b456729) (br 133 (br 78 (k 6 13 0xcb09c64bec4dc9b94a3e928e24962290b748fa66a1a6e7dbe426e3e9ba5c9092238936a506f4244bbed258e911455214a482b3) (br 73 (k 5 10 0x13b24e90a3f6122a8ba4e8fdf493a3e92dbc730dd3b96681a427ca2345242ab29e265258f96729) (k 8 18 0xe71d504f9425210c1194b98e992484fe7ca1292cf49b8cb444d692835cdd25418a0a4a68ec430497359f4344cb0ecd76f0be3e4d92559ca449556446a65ca53151374a44b658d139946559f6598b3242689dc2ce8238a4268b2c9bc4460925536529eacb1f358e432cb3948cb3987328d022cc835588aa533b09f25d9781197731576526f111259e89f09cd119c3b1dd3f94acb1f3590c0fb11344c12052a4392e475655553d3e511494929f34545459997291225192eab3f9341d8a61a31f4f555494d6ada9e2353726e9f40d964d9537d95c3e51537596419f6559822ad6627a88be488c544c91a4d952dd2ccc135984505334251565921424a2c451545d33a188bcf6b622b3da793b45d27425217d85ecfd3340d271965ec5d4523aa2a0694c448ea2f099b868ca4a09a31113268c863e75))) (br 78 (k 8 17 0x3ec475967da767f11d505969d9ac5991eaaa4c4d90d6e9373edf291ccc9b9967d8cb3ee7b830e240891599f26ea677904b9f34124465c85619edbc47596b6a6e6e8a53752399d945166292a869b8dd659f6262b0a831d4347d9374c62f21283259ed6c84a4a375233e667470fa928f92969e2647d495962b292b2cee24acb27b4f479214ed31495f6262fb4956715222374f925ca54d93d21b152222366290b749eb3290a5ca5658242dd25d97972229d9acad1a68f49e6e49567290a313ea1d6cd61d86b4f49644469c59213baf6374a59d915374a5132976584abe4318fa97295361dd8f5ec4dd4df71f) (br 73 (k 8 16 0x8ea62b911e3baac9edf427b1d51cf97d933611924fc34a19f6a78a19f6519dca198d03b093b25a88a4a7763d03a2a1b3321a584b94348698ef6c78fb26cee172a2a1b4128c86c953e1829b5ae071f0da278c64f8d655847565250da8f04f8efbb21ef74f22e40c9f566b692e5c266cba4b1740eb60e75bbddfc4c4abcf5478b9324764acbdcd274d83b27d061e4d319c0bd214c93e7f1cc97658972b6658a7410fb4f12e992b7258f895234ad053469724ac956729) (k 8 19 0x27e4f8b61cd2720ed66b1466990656cec25c6db0894cfc630d63ea7e9e23a992f67a13e971b5a2cb3ec7d8c4a451130494cc4819988d54c69a388f2e50d8f8ab1319495686b2cb30af478832b556fb3f888a668fadf1d234690c155a7632e5240a1a7f1784693e9b3eccb2cc949fc7229e6f27aa7a65170d23bbec4a50d65a767d883559fc864cc7d156a59971716154e3a64856aad613fbed252691f2664fb2c1b53665d3d252a6fb2b84c9f76128e2aa6240d3c398da59a6c8ea9a609933d0ad55902262cb2ce527f308d311aa326260ccc7d11f888e290a6517172a9bec20d56868cb949667f35c5509)))))
(br 132
(br 98 (k 5 11 0x5bd433033d4ee3a888bd4464a2e49d93acc516ca5962258cc450e9639a4f23) (br 109 (k 5 10 0x8ea2e93a4a988a599b2c4fc93a5d23495194c59632cb959b64b1) (k 8 18 0x2947d2b47750ca708b2ad1e3b94f3713a4dacc5393ba79314fcb39bae6474b1ce89b1448f29d372cf0e12f434c53753ee21d4a52b556b922e91a4a8c869173412d4a0e0ca0dbc9895c4c96a5e9fe7a27d172cd3f48ef24853b4c523b283faf4a54144c94a82b66a21664ba62d949898a3a5a9b48ea94b3538bba3a6d13a8e94ea522f234fe662d490a4e9ba9452ddcb7b02aeda490cfc4dd278b93e9fa5c21a764ef26bdace16cb21a8eaca475274c5259e8a7ddd694fd3148cb36c9315a47f4fd2399927485694c4b35384dd3d26f3f8ea2e6164e90a94234ad55ace16d10c2475213988f4dd53938fb4dcaea4e1889a88a9c9ba667f0b9a19279bb647dac54a13d51e4e4f63a90d37261963fa954f3ec9324eb1bb81ccfb8ea4b6f0ad399194451d4854b8111d9ba775db48a5172d928ab198a46d3)))
(br 142
(br 104 (br 75 (k 5 11 0x17b21c6328c24ecb27b1f94966a18b3a989f5bc8b2ce6e26d56d912520c954d90eb1) (br 89 (k 5 13 0x1229e94e62aac69235291b49b1524687f2a556a50c5489322dea58c293a45b250952589950d) (k 7 19 0x489cd4b10bb290b9e88b23e7f948459530b3a84191a509563bcdccb26d1f29654d6c2932965e153f6c8833ec8d285620e627a4e9109e939fc8b53a94a58aec658152ca94154b3148c4d94e26c873089b29c7920d372864e2069654a1ac1))) (br 98 (br 96 (k 6 17 0x12752d1524e14d21e5a99a629ed862aa587d26ede49d4b45652810b09852752d034510229d2226cfa2055e5712243cdc4984b58d3b2be965bcc21e64e8aae4234af3088d8aa961e51520572ab) (k 8 19 0xcb0912bc4d27502266221494c652910f4992e4d22e962204b10819491e4c96291122552ac949566908329d22730fba78823ba7a87162b9219614c5112c4320ee9e94683146792ac4f1513a3e832a2d695c9362c49d234e6184411c48126cf23f8fb26d465a51927e98a355ef9131254b15c84d9e5b20f27dae53a2e5463f83cb028b1fca3438589949d13a0e91e5c8ea7920c4c6529f8614ea3522b326217749e9e539f6a1a4659a6c58ae44a8e27d458fe2c5115185c9f48d2555edd)) (br 105 (k 8 14 0x831068724498a2aa70b129e4e28469b7840d84b14862a4555d9f840c566222b1f32e4619729455337cae4284829e8a6b98ee234b92c62a9f91598a46d903ecdd5323d0d2bd424a8a720cfb2bd6223f152c250dbc4c95f275cb742e53a8a9621430b47d1512d4094298b64930bab92bcb16eaa454a4e85a3e2930b4a4b14544593253a671f142588bec2284b14c4488e2455422a6625307350ac22a522989621d262b0942588be9e2750b28a9d8e298ca4a1a6294b66325dcfb45c8ba472764d8129e8bdbc2c5b26593c4c4b1a79ce7aa5) (br 101 (k 7 13 0x2cc57aac4ba628aca427523372841b47d06132a44a16c8972848b2552611550a44ea3ed230d2828ba972853ab914e8a89d24d15365734652e59aa41b28a9f552dd0a9a293a9b8935caf420552245291158ba3e7da5c8b3a8814a4490fa8f5f45792e4caacb96c848aac7d0f5052d28ca0a971524c5218b9f61ac9b2cd16dab0a86a353a11a9103d2350248a2d4ea5) (k 8 17 0x7da6e59a3e9d26e5c840a2c98aa54e29caf3f84bae44b1547323caf26d26dd22a26cb3588b129c931f424d36811a447d028716249abd371334995253879204ea1dcfa36ae50d6eb048fa9e538a0a631f53ca74796626caf4e890a94af558dd2ce6e14a6ecdca72cd432bc8f94349531298837311fb99948ba66928b34c52350d1fa0cf459a62194772cc3ba9e878509322cab5384e9529316291598b329459916dd263734786b22e3f4f11564c91c9cda22d662bdba5286f22d2e9b5c88329c08d204a58aa4f4f505334d8a553ca5372cc41926539664dae4538bd59aad82d9)))))
(br 92
(br 134
(k 5 12 0x29523454c2ae64d915a7ada4f4a74dd29ac8b3a2b244a52164b74db266b6a3e27e2aa2b2cc1)
(br 130 (k 7 13 0xa094e49cf4b142ca0b64a3a76a4a9ab58f936cc134e831f2833323e538d358cc4a79315063e162dd294976c9b62cd313e5961670b2c592374db60ca4306669fac293a5227e631514347d157c86d9494fdb34f4f96323) (br 144 (k 6 12 0x1a70b4a492cf4a7173495965056b8f8a6b0a60d05533e68650df69bc9c94a823ee9a8a860d04a59ecec649f331) (br 138 (k 7 17 0x811c4a1304698d39eb3ac68fbbeaba5693a56cfb6e9b662ac4919966e9b69923e536925f54d92847b2e9fd4434ab6b1247819eb24998cb3063e324c1294d336e4ef9276182dd534ad32e9292ca435a2d1d4a5948d3315624a59331) (br 124 (k 6 11 0x14d28c9d34cc132d7529e6ecf5552aa6587d376929ed142544a936a32758a57d4147d4d5153d648b10ee81a9da6315b63159731) (br 152 (k 7 16 0x2e26cab23269b7727caea9ab123eada6f411966098a15d5344f45d3d334943a93a613eeee18a69324a50d2d91994e0f2aa8ead90eac50f24db2d3e0e240974539b24ed344e9d4c9a08a7a3e49a2d1729c539277db4cc0a7ac93156329) (br 148 (br 162 (k 5 9 0x26c579974f1972513f5769e3b8934dc7c295baaed248f9f6ad0a5c08a5b89833d) (k 8 19 0x27aae9b660accd3b224f89eb6503324e7373ec4fd3385b2c205ba4e9530c1b79853f1ccadade58a82b8d2e7a08b34e936f45c8faf35314985ad68baa64f6f43649347ccbb7e34659cd3f4ce9a55eaa17114efaa6b746c996a5aed3cad9519b9967d8dd5057d2dea5ae33d16f308e74d55437562528ae4faa75da7d8c7dae61535e55758559a4d369e5366e8f88fd04a728258ae34f197179e8cb324c2a9ab3294588d2ddaec9c1834129431381b7aaf4f9e8beb753f296bb3b)) (k 6 15 0x15115ec529c9db88c240942beaf4a894ba7b246496f5746152e9eb11234fc54ace9e4bd041ba4bac4bd6c9b62649d534bd659a6374972cd935917a5888118ab1a6992264b13252e545bb27))))))))
(br 87
(br 101 (k 7 15 0x1454a49886d95c4c521949a454a7c8d6e83b9a48d27d4a5148f9f7274ba74244a514b614e8469929d296521f2a929557151152a43b956a525d3b0b252649562c2a2c4519368648a298ca4ab09d4691f618a80928d27662a8ca56151434b25ba2ac2baa6cc51a40ca4b5515f2c50a525d3a24f614789d9884f91a992d49d276a54fc52c54971224ecc6524c49755b646ea5252ab24ba2b0d) (k 8 16 0x64d85291923758a6d983451ba5e8da60cec51e1632529304c54d9b642d8b1dc8b36c629824ba6e8a2174556ca2a6ec634cbd324c528a3065224e1a8322a6d99260a6e7626c99d6c629826ca0c3791692ca426db74598c7c6452594ac2a28c9868c942c494b164a2c62886ab19255af4a5364459b25e899d2d1749b745cd3a6c93f8590b5ad2655b4c4e97a6c962db47824f25254da7c9bac51ba1a9025ea2ad936c11a9d116b124dba375f2c91561f481434ab8a8bfca48124e4ec14dd3c4c4ab514dd434d34182667322c6f1f5ba4bb24c1182d924e2ae2a6e982c54dd0c2953a2b48f49895588499568f26d924b864ca4931a6519369d54d456e854a74a32c5b6136b0ac4ab20ca124c2547d24e52dd6097a1355b4ec57515a7a66adac6454dd56e772954c7cd149d2ad8afb))
(br 82
(br 147 (k 7 15 0x20cfb2066c942a708b539067314f85ad67da3c538fb47a74276524663ecd84eca445c7d1a22a2a47d3e23e9f3a88f08fd3d0247a7c73539495153d2c250c151523f2185b2c42db229d966daf4a2a2298a32908ced551941458cf47d2aa8d0fe5894ed096698d7456a7a2d9484667a2d6bb2941511248491fc973649140b446c9a2c1) (br 162 (k 7 19 0x4ac7c752c49d1294cd21859034ea3c2327388a06a73ec16aaaa326918547d3b8ca7a94a0a90c2c45a7d3a3a90d48494be494a3e90c2c8187a37a7d4ecb2765894e27d0b1024ca9d96dd094a0acb4e962db1214e8ea6e9b6bd1167d92a27d4e4a5314450d58b44c1) (k 8 17 0x12148c14e27924cbae8fb2cccba5a2a81ca41a2565a75d6054b16640c0e522063290cdc5396226e53ca5112ab1948d216889ba3e8329c9b6c850a9dba6d885b647529d964847f4157a730b168a2a6e9a611aa765c342670b1a49f22cfb23446a16b56587da9ccb69a74589a2608e6165535b232d4e8d1a4f9558a723c82882a2a8d12e9fb0b2cbd4e8a79a25966658a3f114148192ec08d947ebb194866e4dd5b47cfb09d99ab6a3a3e8a919544d6c493e454ea2929f62473539f2cb2ca3e846b655529cb1ae8b19eb44a6b065331)))
(br 147
(br 67
(k 7 14 0x931cc6b0c1254dd9488b4092e4ea6c5a93360a0c34616bd94f4da3c304d185af60e64e9dd0324d163067647d361164dcc4c1b9a9c3e4dd304ee374f9117313054e12f0b36d3b4191f3701dc9345868d26166dd3e524a6a618b0b4ed4f36e6e47acc4d966284b153da611ed35a92e53cc96e9b6244b51ba9d629a2fb)
(br 62
(k 6 13 0x8d25d1548cc109364952569826dbe42b294a0a9d364b56e94391a2a274c5374db2f5f247d2e23481195829b)
(br 57
(k 6 12 0xd936cc932c6d997310d198ddc41a3e6d997151b6973e52318a6d94565894962c53262a456ee1b6629194f50dba314db47df250d2e9b)
(br 52
(k 7 15 0x949628893eb34c52308f59926c936cd92627ca46d3304314d942e5264b44a2b169b88aa7497344b594b2c24cca1628b36497478b33745992e33dbc5992e1e46333e2d3a0dda78dd7d9068fb14db3644a906d10b56e92ecb94915374f9304608d14bc7d7305e35a16b350ea69b)
(br 42 (k 6 12 0x6d9a2658ca8b1e4d92523cb04971824ba045a92e8f0ee2b48d3e4a796a9195e52234f90fe92ac458d4c65cdcca53c311752332d0222b0b54cb13e51e91) (br 37 (k 6 14 0x2ce528b1e4d92d4972aa3768a50d1724e62aca744e9165a8cb1ad2e8f05d1b49dc88c524c9b0ca4793ab3364db0a794b04d134e9e12b4f29c8f1926d9b29dbd8c15a9774554d1664ba359691) (br 32 (k 6 15 0xd4b3065ebdba7caee919668b19c458ce7936447ad419e3e7da86408ca59a5cc10ea232752e96a628f92c4811f36d3682c6ba82a9b292051a5688d2c46dc55232cd3a91) (br 27 (k 6 11 0x4990640d64659ba7ca465992e60d144592e6091fa294f31149494974d89bbf8312d5234192954c172756634c832ccfb478432cd4e2524ba359691) (br 22 (k 7 15 0xcec12d4819662cd0333a744c51548cf90d4b34e96c8f96697048e5a9eca44b4512d65258a4b4d0b3a7a465ac448f6284ba6c3ec993291eb3648f94c5236991513a94a34549429f6590529d0b315a291) (br 72 (br 78 (k 5 10 0x8d54d852c4659377718a4794e4d9b665c552318a8294256962b31264d9666d95af9) (k 8 19 0x32cc5344609664b9f33726f5313747d06127492546ccdc1715a6892f7f598a793f373b936174ad34cd15390b216a6a359629e7d87f18efe9bacc8326c56a9c2cc9746b2c064f52d25aa6a346d2b4223eca70a74fb225acdc7cc7c85b2c3e1828ac2d8915a468677711a2e9329f54cf91d825d3641c7c7729c1c53653d3c7c92f372bca453e9a9e89b368cb344a92e8a726cd14691548cd13e55a81136649b2689a642d968f)) (k 6 11 0x22c8f4a4d1304275ba919f2598f23756a1b4bd6092f4517a589923391f29cb34586ea74ad344f26c9456092f31)))))))))))
(br 152 (br 67 (k 5 10 0x129629a668992691564ea34459f6b13e42ccd9346ba1827dca49d23cab8a8c12ce0647d2e9b) (br 62 (k 6 14 0x13a4bb248112e609b26898a4e95ac4ca50527c699568292e649828d196949b656be46092e0816ea7ac5324454976ea7ac12b652478c53653a25d56314bd1a26d374c125e8a9b) (br 57 (k 6 13 0x569524ea9c8f1063c91ac511e2347562b64ab36c3e54e3291ec9344469f2cb1068a92e315ba6d9b2659a20ca6d37497a28c925cd147c7cb2e5225d569b) (k 8 17 0x2cc58bec6d9f6534ad4f65236c8bc58cbb08950fe2b916a723d562c4c52356d2766e3ec55b2c7707d8c7c9113e6ba2b53da59524a5618ad3c4151f5955d9b93a34a64d753d94cec6092e22ca35751525c6e95a4b9b2589929d1926c9946092eab1966ea3ec216665c0c6e9675d1926d9b2102dd6758265c5465a3e97948c11e48b1675d0d1369670325e8a9b18a6d9966892e6c88d6095924d624546140c974e881a749722d1e28cc125e8a25d560ba570d1949564ea34274651b47f649b6609b269ac4649526d996f94892c2b4ae2b51a1948123d627c95924c8111594aba491948f514ab16255a5d3655182324f9488cb304d10b31bc8b47d8a1ba9d659a29b94864b147ca74b12ba1b4b38192e9ba287cd7468a7656c0d4b25e6e69)))) (k 7 13 0x39a6696af4c50e7232466123e86cfca1c0c4093a275926d9b2435971508d4e932508a1c2ca722aaea74ad94e7da8d926d9b220461465116297add1022524fb7a1a0a7d25baaaa5a8cab7294362a43606c115d6051540e528693ab3)))))))))
(br 109
(br 75
(br 94 (k 6 9 0x2de41a6c7f4dc4c5277d9535be2613a9b2bd669bb644c5368ea4e23a9b49c77579454c52d4762659a6eb1) (k 8 19 0x9b57a7491254265c64e88d26d56a52844eb744b5c613e46b8d5638d133ed3751d3a49931475278aaa4528a5415c6294ab4dd136c9135ecc48ae97a832794ad48495eb324e9b9294dc578fa4d94a51d024a5c69bc9c94a6f1315671a6f1d515f622657a8afb1f6f21c7131294dd6214b29465c7275a88eb8c5653793a62d92c6822529b23254c744da1aaf1c7278bb048486590e44c9d095a95a23ae31c7274f529152929331515ab508d65a74935796221d66d504d94a45aaca32c662598b357865a929293ab5284b12bd370992d49171ace4e2645994258c942ac937193a58ad626c9))
(br 79
(br 105 (k 5 9 0x47c9d13721d5251b149b96aab2b449cb54da1252ac4ab90eaf) (br 96 (k 7 14 0x4d9dc48d034d8d659c9d3723eb390e9b89b0ca5cc9c6ca1d37a7a2c3f8d92cd5e5c8af49845a6c549f2b962963410c262aae4196689ace9b94f47c589944195c90ae53793893c7e06a5ad44bece06cd8d3b5ad372944c408caaf294a5d144998a6cae64e2966efb) (br 101 (k 6 10 0x15e4da12a92e45ca12c525a98a12a0a3e2b71f2534b48ece671565794a5cb0eb39dc2a448b64c50e262a75725bc7f5988a9fc6c9124ec7d5f27152599275c94b37) (br 106 (k 4 7 0x284b32b45a93d47d152c64e45552b9) (br 98 (k 8 19 0x11d4c5091cc9b23e4990b130915c93684894a3a6c92297ae5094ef2e4753b4270e770ab8e9254557284891c251f4b52515654c7481534990eef9446ee3ece344f6e27f1d26498be529d38419465691a5ac7ce3b3a1c38c9b2ce9eb38e326e3e26c4196a872391338c899376747cce47cef5708723e39aa4912ccb18e8aeade54c74a7a769888e5754de0aa329207255c9294c51989cdcb78fe49813506a92c4b52b63e2d71fb38b92a4b52b5f6224dd4c66e1724ea9e931ac7f5989321492a2b1f4b62727) (k 4 6 0x792bc8f2723a56a6ca9))))))
(br 67 (k 7 14 0x3791a568f91d48d5188528d56c535428e3a2acdd2466e42499126999426c93a81d3cfb1b2b993b375cb4c13a9b28d7255b2438d0a132c538cd55492251acc598a796b1328254b8cb36088aa068911259943272349d1428f9fd921f68f8ee59c9ce32a49d5c8a11f649ae4b51dda6af) (br 63 (k 8 18 0x32d134242f4ab2cd3648a122c4b352842af6267728e3e922571332950944e8e671365597a6a89164c5c47ee66993660915365963053347dc6599334652934c15c37649825e8c12f48e9b11e0fa9f731dc6ca2acb15d948af9535b1dd73a28bd30439ad676496631f17a849625a9831322ab3a389b26297d455f34caf93669d742cd36afaa22b162949a6851aa5eaa46a96664c56ae2be22631b8d1a408dd4cb2cb1112509156593659b242c49524ca59488d22c6f4091d295c6c11662cdc66aaf64e49cc15ccd32f43269e84a3a8f1dc4559260bee2eaf) (br 59 (k 8 19 0x2947b64956569665e9969b0a32157a64c642ccf9455721b4b34d8ab26cb38ea12c51668d051d3d727da6e55992d3112718d53046eaf4c938844c9caa0dd939c637b2c32cb393b24c607d71a949937426289b8d7d49d12569babd196a79b28fb54b12cc44dc6c111f4ea6658b251a28eb14a458c544a47b64972609968accc6497260c7ca3a662e63ed90da659828a966e34d859b65154cc5e9ab1f1139894a51c5ed0582599aa65b8e321731f1728f3eda6af) (br 87 (br 139 (k 6 10 0xa3858b0499af6b69b0b94552952d6b49929c18a9adbec4652794898a1a9d9984ecc51d49e2a4648d49db2cb) (br 147 (k 8 18 0x24cb11925e9aa5cc4c24cd95ca8a1bd3afb17a60b8c4e9292751271916cb10a448f6b30461d805dad2918c4a6c681b16a999322ed74f2a6b5aef674d91f298c9364bd30626127292e5452745ab4c5893ac92f5f6112bd16a508a6318de2248d1bd1349b04d5455c64a447cf69d1364a8d240b6446b8d965708b13a6f8fa661bdc626c65a24659134da744b4a944d36b10b638889454e62f4dee32b85c4c87354cfb4688d4d8195724abec530852e5829b137132cd26252c9126c12f4b34483243f39a6c21572fb5885994abd142498a5a4cdec1354529324db2dc647136599534a51211a3d8cacb17a9b2cd3a252b3a6d132cd265884c51259af449b0440b2dc667) (br 163 (k 8 19 0xb92d4c111a5a9426597260b8d3d1c7331264dca5150c1469425ab642654f2d5057185b1cd9260a241cd3654ac41c719544a9a295d2cccb4ce7624ac9304aead6260b1469ba64c9471cce628499c19d3623e3ed3103a79c623cb332cd938e322aca1549a6270b3468649825aa4ccb38e32548c66995638cb12753644ccb2ccf6371c61c7314ed134251a1cc851bb5d40d1526299a068adb5363e4d52c4bd30509548b53544496acb2268ab26322b684a6da657) (k 7 18 0xe322aaea6c42a2b51116498dea934c2155d454a34dabe47d522a515a89a64c5091a728b7763e66b9977adabe89aae25333a98c92d63e9b0fb38d7a6a96626c8938d9660aa449662282c12c4bd8ea128d1c6609665a9aa64c64478d92c4b58fb4ece67)))) (k 8 18 0xb926c42952b314a6a9925ca8c26ca35c992d313354d3632ce33989b2958b426be8984e97856536cfae426df692a673118a69c245993665c4e8e62c51d96699cc26681cc509a3a6c849f713d38b90a09f699a0747988de9b29471997094772e4242ac6f42536b94745999713c38a2a6c910932648b4dae4a544d0934c5c9414966284a2747bb99c559a63746d4da262069b16ca332c84b4e8e5714a5c8b96584c57244a26c5558365564eae4c91cda659cdc3e91a4d91d2949d3657a569622ad920a398a6c916289b2f4b1246c5848ab2a4532b492a1a32c9340e9e7da6d7317)))))))
(br 105
(br 79
(br 101 (k 6 12 0x48a048f4dc9d1311b5224da12a70a92446917e3a475368482fb150b4559aab2949fa9e53c62d0ceebbaae50cce50d2f10a44903972b92f25f5749e1614b278fab614f50c5747f0697d5cfeaf) (k 8 16 0x894fd232b61fc477d85f8f842c2c86a2d4ea507b39912459529b1167d88b3ec7d0faa928c4447d5385f47aac692c63a10a813446ea64264f9398da14e8145ac44c5baa90852f8b136ab42f912ab4d89b3ec6ea4e22c9b24c6f98a9c988919271d2c5ba44aa4a348856e23314752384b1456d368588122f0b56c7f22e937d87d8fa8124db34463eaf081a9d3721c1cd033f8d526c62cea373b2534f5289b244dd13a26d4e4990553e16a525262a16f948e4e24e9b42d1f2b24994afb57897a6e8ba4293d34a92425366e93952a548e12b523e9ba16217372363752185c7c9b8f693a3c629269b5694220c8f5194a42c7b26c8f558498aeada6d0b0894d87720e7685c7d5ecd))
(br 87
(br 143 (k 7 13 0xbbd8d5b5ccfb2aea393753177658cb999f615345336b649d5707bada1747a98ec42c77a329e26e8eabaa619331374a554d4f7b266b989685aa60cb52ab64f616a755c7bbd9466331614f6350d96bd89bad9273d94785c0c7d866d6d3b42ccba3cfc6e9122833b26d0b64850d3a85b24d93d8b0a5286b251a49533216a7264fb5893b42daa77) (br 125 (k 7 13 0x1295144eb34b92d494ab699a2a24e9d858fe274a32458a10e4c91e7326ca353b245a9312629da4f2964a34102c532652a993a0e66553c9b5cac4538cda989d54d298ba7ea50b92754528b29b38a7a629d2e497ca62e93) (br 101 (k 8 16 0x4346f14e3753a3755b4fc893e6522268a5ca642a4631dd2745d3a1254653a998a917526166c8fe7b0fa378f95388bcfd434ca044951d4c53a40898a4a2a3314eb265286a343da7eada6636931266a39533f56db2234234ee9d8a840cf61625f4755cfe0a9326627ca3436a049e9198aab69953b5407681d1ece42c573164569f4728f57115364a2a26665ad3355d432bd9cee1dd8f59d033384e9b244ccc22b4359e6266a9f472670b8baac20c6f1cd292ae2e31a7e10255c5d1226685c5d4723c9899aa78dd3a45450d0b8b9cc39a1a94836670df030e66314757d274bcc6b3a3d4ea5) (k 8 16 0x1275ad3b1b251c17c178baceabe5c6e24293c5d0354eaa54ed65ae7e0535aececb855927670cc6e2c43f24c8f470aebd8ceb3d5eb69b0bd8ec6728d6740e8eaba7e17c9351e2e93d3c2c446902378f955b14d918a57192b99fd367709faa65740c67a3a660ed3f65c224eeab49c24e4f0b24e3ba6e9e8f2f649a06a99531343755686ad8b116257234990e653e065ae2e93172649326f4d9175ed533276b14763f5ec9dcd430abd3ceec7aa631cec9662c8ee8c494c7732ae4ee8e97d6e16a7))))
(br 67 (k 8 19 0x324b55ecb3cfd030814991d425564e9461b2ab146d52643bace9340d722e592425275ad3c2e4cd2627cb14c92255737172fb2621c54a11773514ab40d5b2ce8ba064588b515032ad5b1ae9e2ad032e639a2ef62951586cf45ee7a55c52a853b40e9e411b2a4a760d717184911cc9d2a48b50a065322e6c95249a6c4d903359061754f1cf4640d3b163313e4ddc583d514ab4eefe0a16a92658d3d91176e64c4dd4366e775c8a51c52726ca3116359368192650ae4529365caad920b14dcc442a628a8932164a6cae458926888934448d2c5ba2c493446628ac744d9162e49d7da6e42d6722d533984ea6c8b42e9f274258a04f9da06a5105529f26eae453e9a26d123edf26ec9c445122f8869cd2752c256aa7) (br 63 (k 6 8 0x26e3baac62855b34ee2ba6ead2d432464a6c7d988a2ac4ad20640e76b552858b44adad4c58484c962c532e3aa7) (br 59 (k 7 16 0x3242373106f2ac9d98d158a65931514f964a6c7d06ea458a56891224d158c9c2ac991cc91629a26a9631d0b1474431b6621278714d030beab4362a0da459524ed3c4e9749d9cdf223a993e481ac5bab926244c244c824ec93da74732049b2a43c8c91c46f4e952931964ca3ed55c849a6eb9509461367da4cd5234c54dd5a08b1bae5093343da6d568f) (br 83 (br 92 (k 8 16 0x10345c81e2c37dcd5b0a3a4c6f5ce1651893514968d9563751659c83237734ecc5ae74f1266ca369da075b17cf44ee7a519165c47dacf2f51496374ae3795622d1740f2e50d255255b3ef0a16aa292ee642d3b28c8b0a5b8a8a4b1bcaba790412cab53d4242d2f2846fb9850a9499326920963a8ae64a2e7608b20c96a515c6f23aa7aadb22648b2960653094a42dd215151f526198de558852c493528936a8dd2746d4cab4558c793d1749a3e6c899324a52ae069b) (k 8 16 0x127474258c65a53145a944991a24c27cec9da9e8bc0d4a26c40d1794a2282a32a51624dbe4364a152b764e444435628291a6a9574d12f4dce693a9612b508f24c2718c8b0f424c9b22c9f3b40d4a10597a94dd9395b8490314d2354a68839a953a3e8a5365373112f52a6309169534f94562e27c755654b2c55894881a2a369323a93a2a99262ab4d82c63add49c2b51b26d633148a12c515658831916cb47cb12ba9340c81a2258cc454c8b40d6b3b528a51f531315159390316a4c556cb11a86a4d36c9)) (k 7 15 0xa94da0693196332b629536ab0fb172cb3983e4892947bb3a069319cab4d89b16a46c9e81a4c13aa68199c6f4709e85eb919d9617265b2ec5a134747d367d8be571095a87353d7217c54a06668dc5299d5611d4737033a963eb59f616740d4a2428ca95ba91ad42953a6ca9e4d91681ae45491ac5658c905aa944dae59642d6b32e9f6740d2727)))))))
(br 113
(br 87
(br 98 (br 147 (k 5 9 0x11633a354128292916812524549a47c7441c448e9128c9414451998af460a62b1) (br 163 (k 5 11 0xbdb1eb396633a342155d44d1aa5a16bd21cb10772133f2f92544d4f4248744982ab162b5) (br 67 (k 4 7 0x94a3a0bb6b46a22ab29e89ac6ada5e93182b1) (k 7 19 0x46a2c889f4fb424b51113e96a7da1228b2944d094551947d114c58f4cd2fb385e9bc9795685a4d11d38a0a8697a67674fc632cf2e63d2f23e9fa6697d9f0e16a84a4a93446ee670b11628d27cbd6ded653541234bd3788ac74b5b43314096747d438891d45519444b5a237711db3a236d58c5dd1155b3509cb899a876b5f4a0a86814470e22cfb426ae77)))) (br 101 (k 8 16 0x10645a5d311b44b8c614e6f25e2aad885952979fa644bab69f93a5096a5485ad3b3156c3bcfd1525daa8d1065488d55c833186e18d4e1314a54e63224373795d234b553c9905c8911aa71bd169f89fc248b08e92c635399d3e9168d28e22666a36ce6f3b83ed750929cb527a93a2c539bd2ea515f4bcb1a16afaae42e5e23697773b8449827709b3b8dc270893b8ee8e26c3725ea909ece42c26d0ba3aaebb9dc4464a96aa428e53424ee13085c952d5489c54d9d2e51d576dc4d95213d9c972baac98a52978468ce532a49b20c8bb3a5a20c98d643ba044099ca5ab8294a645a344464a96a3ea9197a5a271942c5491619d0d2e9f) (br 106 (k 7 12 0x2953f27e18d3f4bc2c4b94a8b2ac0ef434593f4561625c45cc51542e4e54ae4509521fc8b5a8b6b312554a863f957938a54c443d6ef649c96b59564a52542616cd02dcc53f11e42ace96b5811aa71dc6fb5ab3312cd164f53f475054661617d56bd) (k 8 17 0x4144fa0485a4eb12ac548c6235661d9712544b90f5bbdad611ab3858632cd362cdf6136b5a167dc555b4fc8aa167da5d3225d2f4f5570b33ba6d4b4f8ab90f1510d4711a2533faba622b90ba397c5c9524691e4da5d56266a7d2d6b2ac84c2c8ea6284bed4acd2d48ea624c4b3296ba55d4716ca1ab23d1869628f310ee89294e622292cc4a554837cc48912c9896cb3294fb2a65994b0b9388f23492cfcb312590ab2892941574749e4b3124a93cb493c749891e5994b1166af44b93d2171d9391d98a5a47513137278c88ec9e4229ea52ae2a2ad311271d21c8ea35291277da3abd2667da959ac1))))
(br 83
(br 101 (k 6 11 0xc9304a92f47d1cc1e46f2ac4bb0662a7a945e93246830652a6ad54a2164094ac12a52327136534a55e95212252d34975a983130de26c7d29556294a12f44d8feab60c748287d4c4a55595309) (br 104 (k 6 12 0xa14750b49c8726c285314591a4dd274ba944888b4446f2aca152acc42ab449cee88942c91276c8a550ad41433d2b450c750d52a82c1) (k 8 19 0x4252d046a9e3990e3ecc44596a39a5a3e90f271571326d26262ab44d2708d4894ab33b8559633149e22163272ac7d50b248507d49905508858e2932a48522aa0a428ea85aab90a95c8fa1f4b32225aa944eae592bd1314854d4552686aca4369249e5a44c86a949a2950d5089b1854b2957ac10a584a26237311ec2a6629b49cb32224c63a82a9426e6252c4d7a2d47954452a2a3d8ce4592e9b12f455f6a5937272a5721271d04dd65698ea6294a32a523a8994abd0ab8eac582d9)))
(br 79 (k 8 17 0x26c48c89429114e911265521f51342516c52c4b92d48997248d9abd0a9629625ab444d8a926d3d2b572589a25a97ad9087548de46a32d526e244a18bebbb34b90cd346ce344c52d6ae9b33862c455948c62a5e91a367f438b9564669a26c97b111bca5219670c55469e354cdb1cdc3ed8a5c9aa6ca1c9e087468fe85b34b94bacc42ca9589095a9725e85997b0b2a48d668671dd170912a499669158e93184c445aa4d8aa326e2383726e2e4649b2e4c50f644aa417d9a5c936bd339132945486d29536b9152c54582b8ee1ee6eab226ab936bd3f82f92289a351942cb1b16bba26b929489aa52ecb) (br 67 (k 6 12 0x21491354cd32426d273eec68d84da177b46cce1366746c6e3352721acc73113609aa669925c90b49d2326ca9246d1049a2e4ec9304849f668b35669716626ca95c982648b3354cd3251ea3) (br 63 (k 7 12 0x2aca325eb308b1f57a5a89b22d0b5dc2d916b1cbd672704695262b351d4252520d560932faac714dc5c304d935556304d94d96a09b9899aab284b549d9224d2732468a44558de9b59826d13559425a9933f5ec50d37559dd9697) (br 59 (k 8 16 0x136bd0e237952a5136668f2458ceab0e689936a31f6868cd364c5a492f49d23434469c6da26c45c9d615550dbf8cd17b4368e9196342e4e9b2464a2949126acc8991242d9208f689b260a6d62524d926ca95c824d1a234a955992cd2127da44458d68d95649e1654ae42ada2379822e99a46927514b9335929b5990642c9b5184552393a862f8de49d2944ce299154bb8cd44d1a8caac66830aac9d5c92246a6c2651d4264e8593623a9b1a28ba350b55a9452852a169b44d56a912768c1ee4f175ad4aa09362957254b059697) (br 55 (k 6 12 0xa32cc33566671965715a5a8c54649b55c5c2744b6693619246b347b2949b2d9172719226d7260849d2646992c5b3449932b922250a6d6644c39a264dae4c16590b0ac2d931334a9c76f69b44d5697) (br 51 (k 7 11 0x9f89ea9916a31969b02d97c439faa6b3aac668ab4d8a952d093368e97acc4d89b145571714254a2a1629117a2db34498c69b59c9c2e4e6345092e4cd59a260eab33353610254ae49b3048d17250982c965909334b919348c56bd8b69b34645c4d5697) (br 75 (k 8 17 0x109414b944c22d3f27f0b5ca64499729d26c49d724d84dad51989a622e53ac908b899228d0995c88b1b52664a848baa245d1d4264e85936233452e50927ab89aa94a33275aa94204a55caa414750e4e118be4dc5c8eb44b5528b5468a164b0485952358cb2329ba5aa919a8d2ce8491f0bb184f52565927172555311e4493c8b19a475968d213192f8812544f22ca9466260d909ecbb185fc9cfcbbb275332647d9c3467ea9ace5b11d2f8b77b0d61305b02b2f91e1bdec7b65c5d36ab0814d9526696a5c9822d4996488fa5a499cc5f6aa8c2664e6096a8e9a21a269848469570909346956fb3459a06b5dcf2930cc64ac4ab265722ac31a6255b24c12e4cd36536b3) (k 7 13 0x46cfb42d4b0891b5361e4633ed67a796c430361389613d26a316acb0a22f88626d53519965716a2949142c4899a528960b8be5b22d561123d8b515cbeab4d854b349b2951d42547170cd1f48ea957a62891424a6a12a525a84c8d6a027b1a5efb42d4b0bd6694a488f60dd369796c2d90c9698a6a97a12c475ec5b0da5e13a2d6727))))))))))
(br 87
(br 101 (br 82 (br 108 (k 7 11 0x2a50b2349e9528ca04ae952492629e919409cc20491468b08f4191ccc654a74206324663a4f51d9091984b544b8e629e59a2f4747d33938a396d632cc9d8c91985ca445cfb2d51a2aa7a1027325d158c93144d1d4bd52ab) (k 8 16 0x90a3a8ca8e7149c6327a4eacaad93d27632486a246882a229d23a45d5d6acf46ad464ea71038c91a9385a9c48d4653b33089a9e712453a207a11cc124e28890248a763245d33342a3a5e5cd594ea0aa727e4f2912e9ea3211939a4e6340c8b53c7c22ca125c6f0b0db6628f8fa8d2b68fd0c4c6da9ec65aa354e694a1a106710a73eee6a790db0a34a92b3194ec541ec976aa8a18c4b1ed1e40c63409173991908dc5a041f0334b9ccee46420a32810ee8cc848aa06914453b0b03ed849f29c4695238e2d3a13e53a749208bc2d1f29d03613988ca1654d851e334a90e2730e6492048fa288f93f272a28d1320891e39903190cd2a9033350282c2e5228e82c2c5523485aa55689)) (br 106 (k 8 15 0x4fd312cc9727a8c889d1d273fc7c40d174fd3b3307123498c653b2911a5584ca4a8d284aba38baac83b8c28d46439285923e92f60c3ba6681967470dea38cf570964bd9299c9cff150819ea9e4f5253b9158c8a19dc99a7e97d1c59a3f273fc2c214508dea93d88292e50c543792e6491eb356c44cde4bbe5320772b83397a2ec907b34e6364e3c488fb7d0989dd4fbd877d187b12f1eb393153e2e226989ec3359d1c94a96998a99892f4b51f4a6266f4683b53d6718c4bcf44f62e2f22c7ca629e9dd02a7084a5c652d4ab234899befa25c9122e3ba7e8d11a691bc93a26a7a642e66289aae8e11a2ec544c93e6d15646a5ed60fe549ec5718c5d1a46f2acada7eb227ab4ab6970db4d12e8591a54cfd02d9) (br 100 (k 8 15 0x8123c237425963e82ca44487d235022351e5151386848a628d2d47d24f1f41652a708d44e1a559731528a2527ca2292a0a7d134414fa2690b6d1b48d44c2c82a2a8c83b9a423d133b8859dc979fa067b25289a05362429da62939ec988da811a48ca874b44cc64343b8da40a4494cc46946a7453a4e4ec5991e238ae3bd1c266524ea8b271453d8dea7dd9454ec8a9333ee53279784a68a259dca7c19fc539192246d3e5021f361024d754d5466216885064b3488fb294691524a9ea327cd14d22248aa7556c5) (br 79 (k 8 15 0x2e9f2b58eec50d962a0559088a750d2e62a65cb99482d8c69d32f292e4ab6c8469f26f2529ea0440c458a57111156818b82acce13a058f5aeae2392e0f929102c52bd6c9f909979434ecadae72fabb0e50d4f4952f081a7ca492a53595ae2e4bd4f93c2c7da4a459325ca1a55d2725efa55c973789d25c4712e23c9ed628b2725e231f29e408c1a274f4ed2f2b913d78815ae3e23884d5c44eaf6b136813ba22415135654544498a0440cbe4e7f) (br 70 (k 6 11 0x1056854744445c51245116c99b2923a94a750d2229093a92a52505434fd254ce9e08188b14d92231518266ca6622437d2d761684beb42814463a89a1aab) (k 8 18 0x14128e94c2c4e98a1dc97b58fe88c744e8fe85c1442e22f916a25ce2a0a42286b21370345c77a38389529d29c94b643ba7e7f2589d51485ca6222147d1c43909d3b9fc3e56a5099a8929c1fd3a1fe52d913826c8b94b6454a7425c894e8aa4a90a3e9f6a71989d0eed90d9224ee7f55a64275ba5a942632524e9721b29b42c7cb143b9fc94a0a391514665282d1c98a52a2c45564561a690ca869722a44a96ad91523e52a42b147f559bc464a94e8fe505712841c5192a53a859292adb23f94f47054d1d3a6c94e150a9484911c53a539b23f9292e7664a4b9d09292e71e224a71fefa4b1b2538fe5c9bc55a52a299b114c9ec4849d4a5b27c8972759a50972314d91369d1122253a224f985889304fe7705f3650b1ec89304ef470b92f9b23d9f26099c4e89b6ca5d5681)))))) (k 8 18 0x24e4ba7451c6f294e2a724cad9f6434339134164e4b8fb4150f29498ae91a938588d12124a614693d4c8a54f542d51150643d5293242d1a8f29ea3a7a94c354e12e429318aa168f2166544b24379924c85492ad526d264eae4a29721729d916a728e49c2daabd21a32b044993e5293613b45585532e41dc9d4f64ad58590b11a88c945cbee2a5050b49652cd01ed9329305265e886b24b52e4bd5393add12e484974c53a30837a64ad13b42e4ea592e45ad5aa414d52f57260b64449220c92d48393ca56123a64ae49d23c370c9245721c4914e91e6729d26045ca4d288992b0a4cb923d0e25a049a391e4729d272911f532751a11f534c456d1484a3ab95e85a8ba42f1e88ca46754c93a74b92227721d3ec5))
(br 101
(br 83
(br 82 (k 8 19 0x10a46a3d0d23a37b54435224f3647904ca16631ecf246a7497abe1392646a2c286c0cbcaeb54f926c6a91f0b2782b13e9624c4b25e6323284a26275ec42e8a89a864dd9c8c9368b45ce622e7307c2b0dd6733aa7a2c12daf97a2e22a164f116b3166b3a2e27e4cdd9384793d7b24f1722d2e4bc97c9d0d81ad4810e20e68525c8b1266e22c97a292f2de9726e854083c96a6326c214f28e9c53abd0551cc2b98a9e84a3a89897a66bd9cc39d156353c3997b58d2e4ec761653c6f51c8ec5c98c0d36262671313ba2e4c5369712e59c4d1aab23a26c859f23e9378ea5c79409134761a1267745d0309e9b42d56c1) (k 8 18 0x49b24812ad1119255a34314ab2a62294a7cf93541d58918d92889024449920526274814dd1a11a7d926c5284a93053e6ac9c988c13e4a9408b32d53a399326aced0d126409564693e4c9aa7c824e9ab513159e8ebd2a2b3aacc539c4c126dd4549913a8d2cc8692e50b04274fe8591aab355231d1565496a62825d318c8c69389721616bd344d912e98aa45e956b5314e70908d62952608dd234934f4a29aabd18aab156c18e88d27cd51831d93915304b0cc48a9834f22a949b277898bd2acc518b31849f4608de4356a3e55b10286b04c56488143497469291e48d4353e315322d48b25c47d2e45a044b96a46a629d5e9815751525c36515a1917a791757e661dd1745503a384f26717282aca8f0327f4e27d1d3e73240c9fa293351e533112f0928e4fc4d569b))
(br 75
(br 133 (k 8 18 0x5acfb27aaa894cf56d5346d2749b92a2a7ca0a253735849293b3d26e8ab924a44ab2a28a1c84f9455292427ca5345c58ab284a52a488af4e618259ca4f945511bb92947c29c94fbb191f29536cd0ab26e7a1373d94a9a1631cdf60864dd5e2ea0cf459c96868f93d9f85e94acf8864b16c8ba7e739bc744d9aaa18b9ab77716c9f9cca1d8e5e88855972b0cf5558b93d516321573d535435254527aa19ab3f8e8bd50e4a1665e94acf8b32192c5b13d5862e3ba7e739bc24414bd25284a3a82a65724d91740d4227a8fa6eb94fa2a6e8b9375921f68b932b95284257b772128bd34dd4555222453056b592f506c64f11fa35ec88a8282c0c9ea8ea0c5d6a5145cd25376088f1326a97a649671dd26b91217db34c5c256727) (k 8 18 0x1091025e94259b34a52e45e9925096a212bd1a505475723454a9b0995c8b91f53e529026a96a71066a253d46440c19a2d3a9b2957a6084ea9446aca7cc4d6a15150d239ea4ca914a9b5cc7c44ca54641fef68ca6d5614a4dc9d135a864a4ccd275660b9ac34944d31296bda2e45ece91ab2576e73d0e67749a3f2704d3364e5526d73290cd324a526244aa48994a64d444762e92a6d195588ea2eab43582335662f2d6a4c5293aa926d73151324988d529368985a8e68cc244fe131d244a522648a3498a3a84a6d562264754aab11d55a6c7d548812d42354a44936ab195821264fa45660ba91a3e499029f22e7da94545153bae6b0aa41dd3e7126d72d9))
(br 63
(k 7 12 0xab2cc5e94219a89cfd035596a599933703eaf59a4d96a2ce27471092648b1f57a48cdd5a8cd3249159c9c4c9a25097a11268acca11a240b041bac611a26ab23ebd6683ed3a9ba1ab32a444cceab488c54a49d4345dcee2b89d42e6e4dc4689aacfa2842269e3baacbd49d369f)
(br 59
(k 7 14 0x7c8a29920466936bd2950d1364988529493275923cae446852922309726c98a5b19e8e40c67858a54245299a4f49acc11249a950944c9b1f55211aa51f49b4299aab0a55997218a939159da266b14a4089b55c2c212793ecdd235170fa4cce3142969e2fa4e4d92797c2c5c94a8ba4e899ac8990b4d95cb69f)
(br 55
(k 8 19 0x2cecb9f6899cc44a16294812ac8d6c98a113b389cb3498d931459a4f4e16645d3c7326d47cb8d931493c399c2d886819165710b2cc3b09c6340c8ba78c539a262b88f3712312685d3cce314c92f4b6458be2f4e6116558b6c542c934dc5c4d9168189b2d86c98a4a52662e3e85d3c2476f10c9198b1f42e9e42f3e53d2352f17672de8f937a717259d361734f5288166a139718a599571312685cecce22685a76672388b23e49a166711d3bc3983172572070b1ac85ced139b90316c334b92bade359262e6174f2162fe2c49a6e2e9f)
(br 51
(br 79 (k 6 10 0x21aa50fb3454a42d9ab32a47d8d9508713c8d954936b91528ca1642d192fa264daac2e5372763e4449329616bd089aad02c7a2223526c5) (br 139 (k 5 8 0x4e86649af4c514a48a12b50e22398a54936b90b56291a54a1629536ab) (br 163 (k 6 15 0x2e64abc8c2aea825aa6668d9cbd957a317255936898673f18a5e98c68c0c2a4d12d54a628934f57248a16b3) (k 7 19 0x8fa174f10ba7e2c559269b44c8b09e81916598364cc4e42cc62cd27272f6b789399a9631449aa484c2ca7b1648d1f24d36899175fb3e9c18a4b1392693e5c22691c9ebf871724cd36458c68195dbf2f645a969986292d5b42c4320c9b04c258ec1b2165498a4189c4d95cab112185369306549ab685acc8bb3ddc2e54a4089d3157a11d92468a122c3656cc65dd0b44d562ccab18c8bdf885d9c6340caf37))))
(br 47 (k 7 17 0x18a7316c818b3278862d91616a4f40da722c1b2cd47166931163f1b8388aa85d9c6340cc5206b92cc62a2c4f272ac3557a31445c9d6a18b3d0e28598b4f26d72244b555c5c2e516570b92f4c13ec37278bd2ccb60ca931ad160b70b24c4e04340c3756d93858d64993c35a2c8596c5c98a5e91e2e2e4bd2acae9f) (br 43 (k 6 13 0x19a3daacb91726685accd4f4d8b52e64e2e513335279b93c6319a5cc0c4e96a40d72431722f5368b10631866af49b304692e4ab2785eb34608da5ea6c41936b92d87d15262936b945a7c73) (br 39 (k 8 15 0xa931499e9d2f05bb396681c2c8fa169f0c51acb8a8a34a1649d9c85aceee26691d9c9340e5e274a93146b0aa6288625ea5859276718c2956a62973032cc4e5dcb348c93106218c52ccd64989d3f2711f48c930833763e4989e4e55d5c454d9184c518c32a324da4e4e44c3151535a3e14ab92ccbd8586520d27274f91c9b89b2393329f0b1cc62c9c6298c4ea6c314a90fc7399873498934ce4e17293ccc7340e16274934d8dc267275a94f5c8c542d562709342d33938e64d91d1f17) (br 35 (k 5 11 0x5a89a309265497a2a58a7318a5b22cabaee1272745862a3e85c9d1326cb622c5b26e2e9f) (k 8 19 0x1ec6310629e2e4b33589d1f939365b0931262793a2c45a161713f40c4989611f24eceb52e4a916ac513b4e31977d1a0727398274a9939ec2a98a730a527e4e6b18c9b4596b27d0b16b85a472769c1ae4f2f2d881862c0e4e0d5504d93164e5b59a7e37a3a3c24c6b45a4e4d8b649c4256a26d720f652a748924d7a730c55e8c542c9b5596c1ad3393a9e18ce616c1b27c634da2c212b52f48583ab0952b939862ccd834589d1f17)))))))))))
(br 83
(br 92 (k 7 15 0x1823b9aa7b62cc907b27c6b4dcce27cec5e9826ea2cfb206498972d5aa5e9826c9c44596a49d2e518bd6481d52650a2ca325c51af5ba23a9360c2c7ca3a264a33786f0513a8e24596a489325316a4587cb04bd429624c8bc459dd262647caf4b128e8e244b564b140eb1d1750d6a9ba6098aa9) (k 8 19 0x116d523c62a322ea7a32636479566e9524e9b2609a21f685b24c1344459f68f2764e9108f4446f2ac9d628c5274b16c88f6e862aad0d609aa5ec744351b23cab649826c8c96a8913449d6297b1308f124ab2758a6c9aa5ec2408d1ad0a368de4f2840f66f2850a6710d2350a479fcab2aa8ca228187a13c8544503469569d20650ad44851d85a4e4150d486a2216522ac8d98a2da223a4e8c62ae8693b45b26e8ab23c5591e8b0ee459fc79206b56488b2323fa4ed93757aa5))
(br 75
(k 7 15 0x5591e138de9197d5bd53216888de8f4d82f4ca3bac30b1c45ea6ca95cb645ca1a136fb2d4b96cb040ad47a6c87588ab23db218c8d1bd3ad111522c59d0b4da969bc9d134790e558b15cb243ec6b26f0b93885af4d18483ee4eb124f290fb93b645ee4a7da125ac2ca95cb543893627b0950cb997a88c94929f290bee1668a524a5111aa55bee2acd)
(br 67 (k 7 18 0x334669aa6ca2a629743f94603e3c5ca94629b26e90b4a51566c44335273f9a3232b622a58d8d567d8c933636464bd8449b258dee8e28f7344f561622fada6c6c912fb19266c6cce2477b19266a6c58d364f192668771b19afb4994d4f4a5474dd3544458a5ac6e1646c6291aab18a93a163199c6d156912deb524ecd218d5336061629b3ed0b51a3c8b) (br 63 (k 7 14 0x2ad1b14a1ad364ed130b889b45413bd5c314d9344a5282cd949291d8774e9ab2718a24a55c2d29222c5668cd4452213a869aad1374cd2f54b3714a4893666a26424cd3ec3ee62316123159a4718b13a3866aef4744c44d269b33842da2345b26ea94bd44cc514a62a44c918acd9b83651140c5b22da25ea9488a5a689b262a443ed118a98a94b344b5116497a49aee44cfb3da6e4e8f) (br 59 (k 7 16 0xa596d193148d3ec44d23558b1275f626d138da96354913244eb34c52d91536448952b1152c51b94f818272ac4b33858a6c5b52cfb518b946c87470d13254a325221924f1254a69e8da5e53e6e93a2ca35c92951c5dd17274fd370b13a5484f66a0633486930c51369396c2b60c88a364328cd629448ab25299c3369e4dcfb9da8e1619a6c9ba629f66099d269f) (br 71 (br 155 (k 6 13 0x56c33486c506490d8b6d1548d2a452c646318a5891c22c47a8a326286d270d132488af54a474a949c8540cc5325223253d14d730b) (br 147 (k 7 14 0xbdb1becb7a4c7d8c9315274b06497a6f179476adf619afb59d1348d26172930bc3ba599c32572529221a2a51a29126cceed867e18375fcfb1a25293667d58fb52f270b17364c5299e163dc0c278b924616244cd7d90c2c68e3651151e9623894b346ca949e8a6b91b25491d2613a44bed1317a6c992933d8a79bc4b0cc64becbda4d365b0bd40ede14a6aaf51140e168b) (br 187 (k 6 14 0x1369310d0b68c5b63685a960c69b12cab64d0b52cce2325499c2624c859368d8461d9561999c6e3348747216ad8b119e8ea325297b568b) (k 8 19 0x224b1b1a6c10a930fd365b52c629b31b09efb2ce7d8fb4d92c7d97c24c5e92f7658c5b6dcd1c6cfb27d3ca59f7130d90bc66952931ecb63742d0310c58a8c324a52c4ab4da261f6818ec5b2f8653ec548c51c57266d3c8c8cb13062d04f91a4b144e8e40d1b44cde4fa469b498b10de458468999ac546455ade485112c526314892749337a6c5e122c546447212898c65c99b4721817e5f09476161734da9625a26a78d94bd297dd1d832ce899567d8494fb67ef74744d234da4c23a8e5590c8494f4fe3b0bd3849916218ab3ee8e85d3c49a165f08496ab99f69319ab99f64b2ae8e0d27cd1d6f37a164fa6f2e6702786f5bb189b7d9631b31b3ec589f6214714987e5ba799346e26819460a52c4ab4d86e89d1c51d9b48d368d82c68e9b559f689a4ccf87)))) (k 8 17 0x17c9b2d42b0b53a9263c9126b10c23ae6295094ee9f0b037b1519a79f6ada36898f62e45ef3689ca52346d3629ecd424a52369b858424a585d3d8b0de44b151321d9c1129b35a162369b42ecf870c5358c5b386321ddc6694aac8888dec518a4e8de52a3486294cd3583148933b3488a446c97aa52e408c3717d9a4894a5c91e17370d5a59369d852ecea7ca432cdc6299ab927616326a5c2c4e1b26abec2b18a32a6c668ca3453b0b338a59368591ca5a066704e6a8acd60bd40d9a8494a1e4375cc2d7b09906c3b3466eb9cec8613a5c97a4a49b4ed9a6aa4c3348e11f564d9acb727)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, false), (127, false), (103, true), (132, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, false), (127, false), (103, false), (131, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, false), (127, false), (103, false), (131, false), (135, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3.main
