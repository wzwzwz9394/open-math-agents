import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
    ClosedState 115 238 (0x8000440000000000000000000000000000, 0x3808380000000000000000000000000000) ∧
    ClosedState 115 238 (0x400440000000000000000000000000000, 0xb808380000000000000000000000000000) ∧
    ClosedState 115 238 (0x100440000000000000000000000000000, 0xbc08380000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 139
(br 113 (k 7 13 0xb914f9697a498c13459a2f49327b2da28a69aab9cf50d93a3b29286428cd2e5261724dcd4d3435423357b0129ea6ac692a8624a9eac4c9314bf6691b37d434563b2108925d9a5292d24d658e93393a4b1926e96a52156539a74724b454ad432464e3453734cbd4653711) (br 105 (k 7 15 0xaf0692c57ad71aacd2564ed7b15afb2ac5f579214a4c94d858a7abd2d5ae51505484c94a59b4d15e6b8d566890ced2710ed724a90a52cda69ed1d0bf8c93d90a52589b22a5193657a668a1a571146cad265a2a505797b3d4d52580992495b225b4f515279484eea25a68b434952b888c54048dcf4df90c8c1a3274757e5e99b15) (br 125 (k 7 14 0x7f51ce6a19ec9b18a6499a930c931515928d1314c9295fa20d82af14a708e64d8f65e93e498c157a8c62992608a19ec9b0cd54cf64d9cc9328d7ea707b39a86499461a2fd324c528641b04a357aacc595328c8324d2e354b9384bf2f4cd52901324e114f214a582354c94a69a8aadc50d725e99a46c8ed0cd5ad91b2b4d5bb8a33f4d550d4a9285b98b012e5293669a345213662ad7) (k 8 19 0xdf35d051ae631be235535b9cc6fa0c93172629196ba8c6c892aa2d788a03431c25c86b28a7b2b6a3d2c8b579116f86b1ed2b0f74b6b8b91aaa527a50d6b28e9ebb8c9b69295cac64a494c44bca529ec868a404fd44676af172df16a6294337d725e91156c7328cdfcb926d7558ab35d37234cd1d17a4299a5a854b14d1334b91ed465391629435a5c399ecc1086add8c83253331aea68d1334bd528c190c6b4b86690ca74cd82a35b9262e51d32e54d4e54d43ad9433d8a35292191b5d564a511324d723aab1365697a62a4dbf1b))))
(br 91
(br 97
(br 138 (k 7 13 0x4957b57ca4acb6b149596d6a3a6c55e0aa6a524fc53d5794cdd4988cac4d959b5975566575310a1aca788a3e99d2c7091a3549d254ad43552ac921564f23050da492d545595257343111b1a52494b9436b22e50d70a3b03149688d7476529092949632fb) (br 96 (k 7 15 0x12108e55e9f290852c48d4d90627d662154e2c4af244b229ca32bcfa54c943298e334c7479665494f0119a5789e819494a50a0791a58e9b28d1a1072916447a354a10653946d515d52d1121277294d9035391f0d0a38f93d21ca396a06207294b4b6146539e47d329032a4a5829f6b9) (br 89 (k 7 14 0x8d41462a0c62c449da96aba4a24ad5435f6038d85aa7eaaf3b3ee524ec8b3ee0288aa492a1a23ca76287d415214650d315220a290a149122d034a87335422daa9543552c923e80a2231c9d23cfb90ac443a96a19f658a0a24592b9) (br 82 (k 7 12 0x1611c5192522c8f28cad301088b54df4a88b28daea91779588b1ee86242d51cc8f46881aaf292a60a50df623cd52424ac45064dd432867310ad55fb447e84ecae22525591e6428ea1ab120a1cc793ee3e1884591e3f144fb1d4d28197eb9) (br 159 (br 40 (k 6 11 0x649732b21aaa9a25ccec24d1fc1ad655439c7cd74367623e8ca433ba5aa62fc8323e6652d3b81890a8b4d5651154e867b) (k 8 19 0x2e4e64299b3b50d03192689732b13547e768195f95d2c24d1fc1ad6465614ad552326b35c2d8e71f436760738fcee9647ea65cc8f20d2b999594d51d44553a188f91f2b819ec324b5274b12e6562da9610d4890aa7254b5274af24e764650d0e71f0e6bdcac465499dd2c86d4c5de56a5a77034cca6a6aaca3a88aa7433d86440ccd66c5cdae562d8d12e6761ac5729e9670c8f8d653cec65e76b5aee9bd2d532773334e8eb36a9d0c2d91a64c0cf62709d589a25c8bde0d6b15e4e8c74acec20e774b54c41ccc8ea22a9d0c37993033d8d41723b0ac6b0b9298d67b9d87b4ee6643)) (k 6 10 0x4e92aac8f2e14a51115e5894e4ea1ac925ab915a28aac9a45911f80a42709e5622547120c20c87708f2ad2fd522a44861a96a4a9564893282a49931f267294b5727b))))))
(br 125
(br 138 (k 5 9 0x232a6b5425ad55cca5213446894f3563290b34267354963290a9a34652d71524ca9290a531d) (br 89 (k 7 15 0x13ea14f419d0e2a8d245b24c73146495329484254b14859262a4422cc92f4c7306b223287a599b1ed4658ae4649825e97e24258b24bf8ea6c6394658a425f97aa52365264a9aa3a35b256491b152649749aa3b9153e3224ac9404c14ee42cd) (br 96 (k 6 11 0x34468a1ac713b68a1a63a9496ab292a9e5889790946af0a32fe4a5665a4a5259092146e1ae114628d03949fa8092da0a1ab902e6767b56549384a39684dd05494054728e4a50ca34ee42cd) (k 8 17 0x21ae1264a12e45c9332915e5c99ac90d7a98d751457d669a2429eaca86a0296d0c81d5cfd2434d9d94da393b46d2b0af47eb6a364ca695e6bd4c8ea5a7099aab8a12b4d5a6c0c83bb870ced471ae7097266d36d27b232588a318642948ab23cb94a442c6da24852d4a4d17097a5f828da25cca5011463c8e28097250c65aa172589845cd2c8563895385214751966a945591f21d5b518b4a9b6341895a76c5202d54989347e064a4fd495194d4354c741ae649a073bc18832ad6f47c930bf7097294d343dd6ea65ad3b1a26ae0c52d835ce9e8f8689435b4ad1f43936a319a9d95e63c234eede3163f531292e58a474cd6aa4c5c98a8e92b47d1d55da270c0eee97))))
(br 129 (br 157 (k 7 13 0x5042e59a5fc04e111a34aa627a86d5d75a0ad64053d2b4c56f9fa24cb32944aabccd6aca452447386531127e3054d4fd4e22f06116c15dede2af796bcb2d5447284c5ad94d25d272b2ea668d93467b1d) (br 142 (k 5 9 0x1431c268a546a8b364ac4689c26fa8cc52eebf1254db346c9a33d) (k 7 19 0x10144439acad12f482aa6a392b47c55a3f6b54f165656b51d0e324df3f48ad1d361014dcfa516aa5998b294150d18a6a9bf2d4551fbb89a9fb2b456da4b5054551fb1ae44a5a2455726097a2c59262abc92972689924951f1832b51e0230460973013445c99268d1652cd1354fe3e4555999a222548728ccd51468a0286d66523365a09d3f56c2b4c5a6893aba23770c182a0294dae56e1))) (br 89 (br 141 (k 8 17 0x9f87e8f8abe3b5c29d5b1ad336bac6a292d2f56566e1cd1af614ed7c3ac75715ba983610e52d2139d6d564f4f61563daa75b178abcb92954c28746a9837ab65c7b358668a36bd4c1b1ee3e10f1d26c48519a7936cd49ddc2e4a7b3488c75632526ca22d7146669cea7a708fa67536b94a4659a126b7ddd118ee6c14b4ceb3295c91f0d6add4dae46454d5752eef29669294463b8f15952ca32c5724a521405196694f435258ed7c4b449c64fd4a5925e91f24d33639be354b10a142b6458a746aa2c354ab9e9624a696a96b8489524c9ab3d1aa3da54a0dd45061b4b2c57204f4e9522ac8d45b5cdf23220e7a56b54c72f54a27ac9264a12a4b936454d619eca5118e8aa98a60ca5210b920937010c0a533d4d53f6491f24d525cc659b3b) (k 7 15 0xa6a4a9b1377b22c8fd2c284bf4d84a59a9b5144dc74b65151d3da97530c6a59634754556d4ba9e3ca9e0c4954d4d91d515163669747066c651d4b52940494a0260a7fa717280e74324a18ca5280e4c80dfdaa2e4b13045897f0123b7f6f94b4f495414b1475fa4b69b3b)) (br 163 (k 0 0 0x0) (br 85 (k 8 14 0xd72bc1c31525e5693070cad276b2aea7abe35c35d11c19ad5f24e56a326ea7abe35ca0ae46095f4fe822bb84359835bce6419277795d8c28e569babecdb1e46f064a53d4744992d2f49395a9f834deee12e438e649cad0547537b1d6c514934767a4f4934a85365a429426b20c2f24d46126534e6a7ae420d7e49b064a946e129a52b5e575315f418c61ad5b51aa628a6b9077718c35a8cc194e6bd4e574b29e4d6a62bea9a9c39ac66b2a63db5ec99836f29a8a9729395d0c4b8ae6a84b98e6b15d5b29c5ba983594ea54fc971ece614a9f9cc8b418d92e4c16bc5c9af4da18a55dd4d3041cd4a639829f8f68314eb7a96c1b46399075317229c639ad4a60d0e3625d273b) (k 8 17 0x4b94b1f29c418cd35c6ba0c8625c5e25ccfa96838f977304a5b771fd58b5a5d1f358c15382849f8716cc725eb7530e16091f65d2e52897276c156cc60bd1f1aca7a9d8c3354a4ec66a3f531ad2e52d374ed1f15ca73d9cc29b3d528a5b48a514a63d4eb65151d3353b3d894b3486b7cc760cccadb2ee1a3e27a134c596d6d1fd98a6a3b5b3d9434f5331c266d34c391fbbcfc8692a5c86f68a94669c2c105eadaae359635be3e97a99335df3647c7b66c47d0d4d9333987b6bd4f1e14da2ab2b694ad70d752d8c47cbd4b55928572254c521d9a1cdc21eca56bddf062ca8512e60a8462af4b1c7ed61c29726c515355352ecd47499cfc70a22c11a2a5afa8c12e575cc4347ca7418e627aa530666172af98e68a947b152c151a2c232b9474e12852e3d86397a669ed3693)))))))
(br 157
(br 97
(br 96 (k 8 15 0xdf4d9ab0112232463d85370d15753490a529ad25012c30d4da2493916338ae1655551d0e29ab087b2be87214d50d3f459a86aac44a7a468691329639474dd2770ab423e579ba8e29445aa64e5789b2bc7eab50e2ac9126caf2958ed10c725adf4d96626cfb548df28e9ba1d270df43c0d5652ae43c992589563787b1726a99cc7192af4486ab344f2a4fe2bc58a24a94094b49c37b3463a4e89418a49a26aa1a894294a2e50d2aa8fb443db1ccd3253669d112225963e90e4c89a6a90a565550ddbdad7f0f6ddad686c9d0ea7) (br 111 (br 145 (k 4 6 0xab2a4c920a96b84589932118b11) (k 8 19 0xb931488a422a4b11ae3faacbf24c3726c4728e671725693ab79564d91f3168e8716256b1c459363f87f24caea388b23d5c2a49d4587d35d43559474dcded24f549445134652118b2d24296d36ee891ae5f9722fcbd24c3e9aeab24289ac54d449ec12a8b26cab2fe022ac819088140562224bf1f495888ab26d72a52ee378be194b908b5c9bc3793c5a97dae5f9375bd3326f572397550d695345f0b9378b63296a5fa9a47a386f2d4329225ad1c2d48b1bc43c19695368eb7cdcce242b1465292e58eb3)) (br 126 (k 6 11 0x19355c4674e2a54bbd95952ce6b29eca49495c9b4548a98ca02465015c8a7648b950d1163962b308c92ad754961205722555980962a55348893d94a0323) (br 106 (k 8 19 0xd1605714451925299a8b011692248180844aacfb2fc83688672bd525c96b5fc8ea2290d5d43121d3aae9bda46bb2e93a6fbf2d6aba878f2ae9b9ae3f222aba8747d78b491240c04579f65f906d10cea92e726a513d5d652a2a6a96927152af35cc752ddc8683394e6baaea98c941464b96497f5ad57688a5b464247ca9246233f2860952b50d8999a9eab361545414454354a42585575055121b210f69f921c9977abc659229d72b32865ad75445ae35eee22343a38d14458f232434d) (k 8 16 0x24e8fa470d26693a474124e91cd491a67010e1a4ab280c8449e4615a89a68c79f94a36856966c749c54956d74dc7e0fd4d14ea52cc9228aaeab45f1b4a2c8cb32e86ba953f48cb30d74fd129194a59ab49390e599af7f2994d1b4a52ceae24652966ad404c5464ce15294b14b4af36d25ab6b4458905549a3494650a1a36d25268d8448da32b14a584715496248da355044b1cd7588ad2f5c2505554fd6948da3490d7528d74ad59a68d751e4659c0449eb2baa97193dc441a321b48d13c9055492141692ac882d24a93888fc44b94d50d405211a25ca02a520abaa7a1c29e96280a264289870c84d19ada4498fe4468e639af232b24495280acd5b43)))))
(br 85
(br 111 (k 7 13 0xb78fe53acd831ccbb98f5315563a4d4305f1bd665e94d64b4c4a94d35cc6ad95b2a74d39901a18a569cac708d332459ae4a5386528885721c9755e568ec0c35c7d474a1a492a28495aa86094b214a4c99e9295253d5b57323) (br 141 (k 8 14 0x4d9dca721c52cdc4293256982126b96a8912e4a52bf571bd4e4751308ecf5134856d3f91349913b7ddd0e27aaca427f65c4392f6f9bacca18d9265660f6b315c35e5ca724d362228527a62a6e86a5d5d8e86b65c9370b1ca590a4b83ba5c8508541ac659b1c9196cd61ac5e10a9716cc7cb9972b85f0dc2e50e4f10a88a5c771163d889af4d15295ede2bab7aaf691b47b2de3daaf4d09d2d4de43acd3f16689a5d4ed7) (br 96 (k 6 12 0x48d2b2ae53a971321cbd8dd0310e8b0a72a54b89a065b03722cf6b5a8650d8356d4725d77918bf4a5217d92d4855789abc21a7b50e4650d5320df6c70a74389731d3648d72b3) (br 126 (k 7 15 0x15242a9656a1c95a96c714a63c9cd72b6a6a7e2e4c75292e91dac6b94789a56918c5698d7598d348ed6530d15c9aa48d925e9236387d285a634d2b44cb96b83fab635a1c6f35cc729d667b05c4d18caa313414d3969138ea6a9391995a535725a89a6a8ea5631e4743) (br 106 (br 161 (k 4 7 0xd1435594d4649a3212431116701) (k 8 19 0x8ca424dd47b0ef4346525863280a249fab70d48c59aee9fa47a724217efbb0913538579af134acd32cd2329e4c918a6d3c4496a6a4f64280d3434d0e9392e639ae53845afcaf31c919a6959f72718ed71f857a4e6b8fc870af34d0e038871386e63a4e6b92ea6ddd5f018c735c4b9ae6394e7b0b92716688b5ca77f14a5796a226b1926b92d5ae48cfb24d636387b6994f15f134acfb58d030f6d30b9133ed2b34ca76b0a55f9226b87769852a9b1325d5f57)) (k 7 13 0x18e62941122b1a1c8428a52d3642a09c25c94391c35014652917e5998e6c8c5819a61b28cd04708cc6995d9b54c6b90e4dac55a2ccc524e9193648ac490c753221d05484b10d1589665f98f2313f48d8f2b40cf711))))))
(br 73
(k 8 19 0xa2c85354150115725c532ea2ba3a99bed235f815eaebf21e2615f135385f95f2719c33a1ca769815e5b22ebe138a6a714eaba5d7721d66242b33edae46551504b134d2b48d6b63b540af575f966338ee6b8d734ebf9398f43058ae49d598b36484baee43acdaa2c50162894d5c8729da604bc6431174895c9ab13314d36b85898ad363bf44a47770992588c9224a55355b539ae2422b49b94a2490d34a5698d399894b4e46638c746529405665dd5781b7c5f95e284ad484475426ca02bf31462aaac70a55fc65a618f2359c445a8c92f4c51729710e388de3db345c96211a9b2950aae8b94b8b92c59ac724258aba668b910a38b352e2f8fe19ac733e5c3798a2e4cd4bd5d6653410acdaf8a53790eb35386694a4d8ce53acdbe29452a9ca1d5cc76986498a12937d5cce1175f1bd4e18b7743ace271b)
(br 145
(k 7 16 0x3454a4388b21d7e0c7889aa7e9ec29a864b21d5e20a58aea90c4494bf536d32663fade18e9b50da66fc6c2366f3f95e4d98e1bcce31f2e46cc7bb837b7c670de3f866b7c6d2e37e8e37d43258d5264df4448887f8db5cad8df50d11a399c4468e4463e99b1cf618f1118efd0fe63a66b7c6d0eb317f19c7b5ad4721d775792e2234725d7f598875f9bf03)
(br 55
(k 7 13 0x4b8f69b0f64ca861631b4447b5e8fd1ec8550d9223699a8e872e5826283b0d69b9ed333054366acc162cd2f4c159b7c52a8e2fa66334c93d9475dc6c932d721d6653b4c3d866c6cdf306662cc8321ca769a560f6bfbf4c150df6c7)
(br 49
(k 8 19 0x16266b54df3f4538ae3ba8e4b9af1318e4b94e31c7e2bc6d2b22c2b57e4d85709d472b466b1d4e0cdd3982a5a9d474dd57599aefb07f6b86756eaea38fd4455e24282a8eb363893b551137d7e2b4bf32516d307ea229b20d5e69c0c999be53831dab6b5fc6724e638bd2c6227b222852654d3f4df46da61bea7958a72fcaf35c97898ae99a35c6c7b00db4cb50ee3694a1a6a99ad7226970d553666888d3c7d338db1c06c7b26d1f1ae373751d662bcb5afc9b14eaa92edf8183d8d714d27bfa9ab5b5459bf5f687)
(br 43
(k 7 13 0x2aec13f4226af18e6aa5cf641841a267b4d87b53943355ae22639aa6a1933609ed7efb07b41a6639a271b07b579364197f030ce429774fd4d4c8af31daa2f4b529cc531e362245f14ca522dbe5345e9aaaf15e6fb348b2423ca0a4397a58b1c26e5a948c09ce428e84651140533b689ea16a95a284a96fafcf6d3)
(br 37
(k 8 16 0x2bd4339bed3337c4cd664b97f1334d1b40c6991659899acc434ad1b15ed36397e3f106c1a262bc7f31c8b2fda62bd5737e0659ddc50cfd37da6538b360d3334d4d5ad5750cfd7d8b326c9934cfd89a07470a5264d537d1b17e4d98e7b0fec1a8f7729e9b911b9a574d17e639fa8dcfda651c69afc9735e262bc9b26ebf37e0618e7eab6a69ec29da6818d629d064ddadf631c8928e6b94e9ba3e2664f47cce9faefa714e6b94c2de7bd38a6fd53429cc73d8a6c14456687)
(br 31
(br 67 (br 125 (k 5 10 0x579666b8d363bf418e9b9ecadabe675fd6615b3d8cebfacda629b475f9aed5) (br 129 (k 4 12 0x2b51169cf69bacc59e4c66a6c88b4cbf5acdf) (br 105 (k 5 7 0x7b166fd166992234d17e638639ed7f59b545dcd74cd6663c6cdf) (br 149 (k 0 0 0x0) (br 141 (br 99 (k 3 6 0x23e3296a99acd83) (k 5 19 0x730ec5f14c7b26c3710c8b19e3e19f56179ab358c9304c53fa6619c7f6baccdf)) (k 5 12 0x51da764daa56afe6ba9a7e8465213d977d3b546aa977f2434d3f4d789a22b3)))))) (k 7 14 0x7da06af1dd1b37c6499a5295e56b4c8b0fead8d6305434468e6f86a99a7f17caf9b8354ad4468ebb86b9b9fc5f2395b434cd2e5aeb326621a863c9163ed3695864af632a86a9a3e99acc7910e36534529226bacc9b2bda6c72568992705c4717858b4d13a3864d4d34e8ed537d27998d6bf))
(br 67 (br 125 (k 6 15 0x404afa7e28e9bda54b4fc35a3f7756cf629cbbacf2629cd7bf8c9accbf5fcd729a9a2fc831acd725cc7b5b5434cc735cf6bf8c72ccce2bc9b2ccd751ca6fd) (br 89 (br 141 (br 83 (k 4 7 0x8890a3d982450d76c90a5edf4d3a3b63) (k 7 19 0x1634748ca1a89a9e4580e614362c4876f22690ac62331358edf7703dddda73feacbdae6b7a7e3157509e39b3513bb8c98862f8fe45b4689ddf4f1f2c63477767d8f6ed9b5ed4b2ef6344cbbb1ebfe9e3ee98d1ddda7d59ac23377b7edc334d35295952c6b47dfa1fd1faacdcd18b9294cd8fb1c80a526698f33)) (k 7 14 0x3dc4cbe8be5398e6b83b22c698b0d1e66819ef4ed508989e54a067b6aab4bb94e63889a3e999ef4efd11390a5b4d4445d45492e3b34daa3555aa6a224d831f7ed337e8ec0c4a5aa80a9a7eccca73de4c4cd136a9827ea237f03da7fa70f61de4c9729cd76a95aa6a227eafe53)) (k 7 18 0xc729c3058f3344c7e863c44f618e589ec5794efd4487b9f93f295324450da68224735094a4eafcb12a4c92d48b31c5ac5645afea76a83694e5b22c52952949ec9b6f94d0bd3314aa731e36d308b34d5e34d4e4d8d399cbb9a76b5f94f23b7725c8ed1dbf03))) (k 8 18 0xbf15e238be4d8c75392e6b97efb46c49d5f0315e35c471cd0d31eb64597ed311f29d8ecb9ae9bacc50c83638cd3f55e5f9a719d3755d661bec71de662fe56326362bc0d7a7539aeb32fc9789893abc4752d53a6eb3818d724eaf15ec72fda6270d54197e6b87720a9099266abc7f1aa88adec722cbf69a5618e9b22e3634cd78988db7c6b2bc16c44a1a4f09d5b699aa5c99a57b5c35d57335133fab6472fc698d6c7598a599aaf37cb381ddc585aa5d5bea684898eb32bc2bca52c5aabf26c598b1579274749b5fc4445bf411cbf599164db7da6538c12b448453c65aa56acc162bf2bc776aa9a7eb4e2626c59a9c5791644566d337e0616149d4d55d7eb59a63b98e25313535575ad4ed550c5998ec13f5f747)))))))))))
(br 145
(br 107
(k 8 16 0x2acb6a8b5b2b6c5a969582f8875b24d578f12b4998f59eb62711f95957a757c386524a5b22b663a5349594af364a1908a2c8490c5686ad06b10d1f4ce92a08c9a96c0d24a9265c211ea91e455a96c0a65798086299a5e95e47aa4994048fb465209355af455b1cd16cc9430cab2bd72a0aa2968b52cc5c9325896ab2942ab30e0225a50aad1330da2284d190b543b92652d5b5ad778f9519688f97a96b0c9317a96aadc20c72ae92b14b4a190b7c2b6928873fa8699a82bd2849e99b2d8092d70859c952d6c85a9672d0c79e96a68b6642302a2cf41ed5355af45c8b949566d994c6c6068252a3aa495b46e8a9594337c10d56358f6a318e3da4d1b2b68d8d643b4cb316695c19295154123aa2a92b10c59fa56ea2aca0a939729ea1a3783292a1d6ece4a5274b543253458296d286d109355a5263d264311)
(br 163
(br 165 (k 6 12 0x29a88a4b4544d271014869a2bcbd47e4a515137e92558d5b5b51f51622a30b3c954d3f527949b24a5c25152788a439325270aa288a42df) (br 77 (k 7 14 0x16d58c4a501c9e6c70880b0cc72bd828f1ecab20223e535b186a311f94aa24f60289bf44a4e1a495baaa8a1868199cb373dbb0fca32ad5ba7a3f11173d38f631c7751b2631c6728b931ec5995e638eea3c58d32cd1373c3f0ee438dea3e596d58cc98f78bdd9562a288c7593386f725) (br 85 (k 8 18 0x16f155c99466b16361c7735e5c444a61adbf4f2cc487266fe8c7ec4c57a3a15e9e5bca9e1d8f2db8393a274322223d1331ca2e4e4a7e8bf0d68997e570dc10a7322d7e698b9719dc1ed7ec7a18852fcd31fa872924cb1d46222b128c94a22bf60d05485bf8b22644c89946c19bf8b929255243dd9c299bea4c8623db24a888e12e51d44c64a9327a190d4f5256f8c751f2d4d0a349e22929fa495be12788d251e5754f54ce1db55fa1851c95a71ec8f14281a5adf2da5b64b113f42935153eda96abeb4d0f56a6eec7e94953e223f51131d46624fd445be242bac756d13d5b70ec1c9ca4c4e875b24a86a9290a7a16d55565a1b2f41534c99bf29287110df5fa7b492b6b7c864e15b4323c928bda1b7dc221d2123b3d49c9eb7ec77b) (k 7 13 0x59a062e5c661c745f8af21d868193f270af9388f1ec88b7c8ed0d8610f1d599a6444898ce2a5472524e89bf48f9fa92b7c908af4149f93986898c344dc343c58a1b0cd312161a26599630eea95bc85518e149dbf8bd584c8ae618c643c744a58669a072714351a06e1cda2c5194d15daa474e149e2244ca0a8dfa535113f5030f6e3dd9414444851169c9ce16f890a931d3852744e875b))))
(br 147
(k 8 18 0x484d914953d86292c35f9b2e10d990a1a4860282d0c137492f52d2bd8681963459414b56f54d5623c94dfeb6a5863cbd69d5eab27cc72fd13156b78d645b36a5b0e8650d01b5b04a18d14b652545b24f56d556821b33d346422f694cf54b4cd4150e02d523a23b4944dc24b68227b655ccadadaa5a87499081a775a4aff5b4cc5d6935353d6b4b652df0b3d554b9a8b9624a99e8c9a09b229aada973d53e52fd071ab687b3a9ea9b22ba95d38e96908a5d545dd7d5d4b1596b6a98e326cc3a5d268a2ceb1aa6a5d24d9a0a5a293414b60228a96b44c5404474e1bc9e4990d158a0a5fb12a909f5face90a97490ab68b668711)
(br 99 (k 8 17 0x26c49ab6ab09355d0c0a79761ed652488a254647c4cd0edfabe9b22d1e6f849cacb316cb59469b2de57aae9e1925ae9f6f11e519bea7a4ce3bb8895454915e49c84a1c4488a92d1292c9b6b0c7e9be25afd37d43282969b31ba7ae49298a5250d111a59be30b0d822aca1a36a5688484f244b0c9158992324326874b64c3d25264d74735787ead6a6a3729505495cd14a49a28aa0a2c5495b4d190892a366aa24792e549808d194b341378f236ad8fca5a2257a1c50eb6999ec999bc53e36bb916438e63d95e93518df4441ee225e9b36f2224311121e0c28e868d9bf5b0a392a3688932255be935585193655c94c137c5ac4586e116547da2494d546db27086c9a296c6cd537e4230266c9455b7e92282a2b451f5b4a2c94a0d26231d) (br 75 (k 8 17 0x44c22c7b71a063851d55b7c9b19a6aa8c46d9a4d9118ea26b304e4987b52c9b40cae1ac8b1ed3ebf0e344503296358f6a30bd5ca4270a3aab6f91d26c4a636cd44c43a8c55a3d6624d032cc9f126a326c3851351916439364fd53719ed7e09b55926669ec385568f57ddc1ed46459268d8b9475561aca5c7c8da4d6653cab26c66a3ab371822cf624dbf775f87b57f1c12643d6c7b4ad460899eeee3193ea322c9b40d7e3851d5594f07b37eeebf26c89aadc637cbb9becd1bf1d44d661ed5fb70bf1ed46459368d8b91731d558ab26dc622c9b236cd44d661ed5fa713d53c93559361b31d236cd44d6615f6b46d1d335137194f1ab1d3857f67) (br 59 (k 6 11 0x44513156af2268db8cdf15b52d6b53d5e3f4e346cdf5c94f5ac8dd7c9ea935b8e9253f4ada5aa7a6aa5b7e2629ebf444df46dc3770ab22c9f28c7b5fa3628dbe44da797) (br 51 (k 7 14 0x1133648e99a89b4ce31017ea22c30f6af186df125a0a6a82a2a90a92444a31934fdc6c1dac3f54371adf4b2025ca231ba78d9525214451b8e8d1365214a6262de99b0cbf46dc367111619c653d666f95e26c30ed64dc744dc4c4cd86899465fb84c5ad74f46ecfa724a8d91152d6b46e9e8e9494b53f8985e92681a22c346dc397) (br 179 (k 6 13 0x44d4f36460d6f40556a493a186e12fcd3324d9869812fcb5d3d1394c947093f89a9e25286b0cbf2ccb7aae4ac114fa0a0294bf453e8270a7e53e531112966a3a889c31b) (br 211 (k 7 15 0x1635154f23e80a9efd0af559c6599334acf72511695c44526c6af8ab28c93a7b7c719a71b094a8afd1c457ab499b589295aab26d6b478f651871dac579668f1eca360838ca3a7a7f6b5ec8b1872b8897f22d13445731574f57c7b6f96f60cdf38e3777) (br 219 (k 7 15 0x2bc9b1beb909ba7b0c6f9018db3457b8438e4a8d9fa6fc747ec4c38ed6405296ed937e880bf4e24c925514e156895ad6b79c7253d92551892ade495c6addac2ce4aa36094517ee14762223ab334ce18d8ab6ed731578b66d1b172668ab28dc289d6c8dd7dbf77) (k 8 19 0x5ed8655b84d915e2bd56335664ad4f71c9423ca35998671b04b5a826ca0294bf461a56a7c444ac9316c8b1ed8630d1d5587f24d1f5193edf1016691d445a6334b9475c634dbf1b0ada2a26a7abeb18a12f6964844f6b6afca6ea53d4552d632aa8fac735b592b1867195e2acaf38d0b6b14b516d7932d671966712645be96959ec579668f09347d8659a8c70a8294b7e4a1729eaac81afc9f1be6697e89a06599462f52d40cd9b7913c1a3e52d2b53dc725608a794a8ed04d92568fa4b2929e52c05fa53ca5296ad936344ad52d1452d866f97ee127f1d888599a66fb3490a5a5c9b288c74e18dddc9598b5352b2ad463f4ab479be5bcf64050d4f63652c8f926a32de719ec55b36bd8f69fa3cc5b36bd8f61ace35be967eb7ca5af630ce395c4435b0671c6eefc7)))))))))))
(br 97
(br 96
(br 163 (k 8 15 0x5b62ca7a6e96a4f7b0df55d5622d7b37d574d93fc5d8d6b10e318d62f55f6f9112bcceb5aaf4b05593dbda975994886a6c8b2ad6b9396b52e3e444df5365b0308195e5ed65459494953e4e2d7492f64a1474d96ccc7e90d53c468f2d533492a7a86b2652456b2a889295b294fd332e5354550d709a252486b24a49e4b52ae43131c20bd93ada7b386f614f58a2651c953d4dd211472d0c9d58afb18afbd917275584cf5e6b16cb1ada89a2c89a4e7bb5d0c2928098ebd2164a8aa6e3f5018f8a59c293c7c8519268aee70a4f0329263af6523353d6de5afb) (br 175 (k 7 14 0x45ccc4db16bda9e5585f95a7e1c74b22cabb3a1d9713f38d1e6fddc8f9f69592b218df23f4b23f2b998871e4b171b1c958b5c7cab52d3f10545a97433ecaf570b64d82dd2cfb50d2b8f8cd2a466ca42827928ca99295ae14057a1c2790e482a24a929f294288aa3e94bed5ea7) (br 187 (k 8 18 0x2d6567da3c2b4b1aae567f27d0337caf035dac1fc6bb59367b23ea323e562d695d3d2759d1f4fe263066b4ad132d6519bf6fa59635cc445be4595eb5d2ca5ad74f47c3d91f2b71a1c44d535ad033ee4e29243a3cbda076b54e569f8dc2e4e3b5893d2d533d8959f7274787f5191c47e269faa610e57b8e9626d7f37e0652df6571163f9f62f65622c5b2bc7f3d82bc0c71d2dbe5cc8b3ecdf47cdc2268b479be2232b44cfe4f95e4fd5314994a0a9ea7f1352d0315efb2bd5c11e3dad76f2190a4452d214d62f49b294af7198365d6f15df6c7) (br 193 (k 8 16 0x5ac9f286fb2668b0ce0b91e19c559f68f50d93378bd8ff4e565453871e19d3e1bea19bd8f27c4793e6713cdc3793e5ad4b22cfb33d5c418b12948b3395e0c958929428fb8f8de274787da96274f85d46f2bd3313a3c8b0b8b1a069994354e567d9bc33e3c9f1bc9c2a4fe20cc92ac9e57946222818fb3fa2442a448f28cde4451f2f4298ce44c0c35abca511252a14a3c79034fa9c5694a5995e53946558519572b54d4b2bce312b479a259947331f8a728c8b2acfbc7851cb4bd11210d5b1137b1c2574d809925a5c252d2b908af40cbdac8a5d65275154f38ca7a3f1320642a3f2b949274dc7b22c8197a96a3f2b27a95ccce352e824dd1f22c449a280cac4ae6f4b26ea5c0e2287) (br 199 (k 7 15 0x1615a515242516034d0d1579155ea07591614ac9b38e4a7ea6a8a97168a1a455734118e869730513747d27a193795a071112d4d451cad4ec392d44d3d4d42154f2bab835a9c5ea6c9f2ad03136df2be4e137332ac4553547d629e947433ed8e1c68fa67273858b5666f53) (br 205 (k 7 13 0x63a6eab4acfb0e340d13559034cd134d89ba59294ddf65715633a6e9389b49cc74dcafbf08197a99d64f253e7a157115889b52cfb669466f1334d937559f69f1565192947d4e29ca929457aac7f266b1a268f1925a8b69b2b293a2cae28699e9dd765d874dc13c9f7e2b293ccc99c4d2b24eb3c0d0e40ca9a8693c4d331f69ba6688e4d3f6b) (br 211 (k 8 18 0x13729cc726e9f892c9e66a18abaff2961d2789dec92a7a89913c3ace6391393a6eab04e378a526cab28d8e49cceab91f226b1a14bd53a6f2b1c28091fa091394bec99a5693a8aa8a027ea2a5a642334384a992a8ab128cfd4850d2e682484fd406ca24b412e4d13f501486b224a56881c95625c94741434fd406a620759206a326681b352116147e92a2c4e5215238d05514a4892e50d405218291f49c58ca3cb94e8fcac5665694a86e340e236b) (k 8 18 0x47d3f4dd8749c28767538a2a9eae5656353e6e38d336387b206ab52d2b939bc47d4b3ec6fab85b13c47d35bc95e47d9f53cb63892543593d7539436391f9b889aac9b2af4b938a5cdca731f7e572668995764ca3a59274dd567da7c3388e1acfb47a3e1473352ce33ed8e2be4e53d2711f99b1d3f1113f91e8fcdc998e33ed1f44eaedbb2e53e6e2529ad2d4f47d435393f47d8e50cfb4cd032239393f5cae4cc2a2a2ca505506668f8506529ab8d03a7a7f6729c9496d516568996344e3e514ab4ae7f8728295a221734164d3581c9c94a3e22cce3d92941666444bd5ce573743855e2681ca52147d2724f334dc93d0d6517a57a07592ae9bd4c939278996765d2799a873514647e8699a07414453f6b))))))))
(br 138
(k 8 15 0x4848695115a34d2489688a32ad525c8b9435c3430815048594866d05296894190969504a0b456215f295042be52a09eca19a295a3dc3251034b45ea3ee15c8baae63290962df21a4a55a4488fd2c47e96875d4791334d52d94a871323f21112bf6888ca832d0a3c4d0d4de530347d72d503c91294ab4bd2965197ea9928ad2f495bc84a552adb08b4a526bab4348f2a51a95855a4a9466baa6aa14bacad254c94ac92a54d556217eaca4ae335cac94a8e86992ac69212a44aa503275c24152d121559c25b52782a9743105a1b4d0315229f6b54e932b0e1959a681ca5a311)
(br 89
(k 8 16 0x1291fa8f95a1aa6fd2c8b26cab3ee52a90e215e5ec951f4b60248a24999f61aa7b1616ae4c356267dd5cad3f4df54c642ae52117296a8fd8c91ea19292adbeb923eb115a24b1352ca5d0d6250d136fa326ac846392633916578e623aa79573f283ad1568f206a7aef2911e55c4d0a4653d2e4b09c55114538883411164a90a5ac85aa3ed4b23ea7a96bba1ca731dfac92a65589bc951f48454922a7ca541a58ab22d4ba18c1b2f3751d294760711)
(br 159
(br 136 (k 7 12 0x2ac5591d604a9576d743306cda8e4a51db5c0d4b11952d8edbb0e6ba6e1c22ba3c7b0f663a8cb09aa949523db5d3735757bb84a4d56b85763a6f77cd88ca92851c2b1d74828f6a91a753b0ebbc0ed72b) (br 126 (k 5 10 0x68aa3491035754b6895258d04a52b2899518ea83192b28eaf652ca93269f29) (br 106 (k 6 12 0x4945790d54ca447d2d94ae45654553e5292a3aa8b44559511a4711e481344b93d8b95288144c648692b68a3321) (br 146 (k 8 19 0x57d5cbf05d4731c68a9c4398ea31f69599c51a96959c4465214a5f6958a7558e681a3c58ab454962818bbb84a9a8f1335c58c750a21d7735d46162cd40d1e7b1f695956818e1324b1484d14292b338a938977518b156894b44b10a94753350d4bb5913bb92da9b8447b24f62725264a3251e422a490ac4c93d8708f2cd6044f1cd03478d42b4a33d9563ed5e4aa966299a2ac252fd2d6894b40cd15889d4acb12ac5790e15c8755a1592430e1a6aa653d4594a3a33521244e12f4b4ac4c9252a3ab48f3d94450e96479531fc589531f51ca37d929207419597c5197e5e92a55949215a2385626d) (k 5 10 0xaca8aa79123ec7f53d411956970ca47d9c6958e6a5c8470a920af6b1275f9099343)))))
(br 166
(br 82 (k 6 11 0xad37c22692aa92b11145948f2256df1c4ad25b113551258c04449be7e8df35ca38096255457a5622a910196a0a869012d63e2f52da0a92b9) (br 54 (k 6 11 0x112bd3143c8d2a09216f90a7e9815654588ac43c90d6f885334952c64a274b588b8496961546526a86bc063e4b50da0a9225286a5adf70ae44e9626a9fac9) (br 47 (k 6 11 0xd353ce358d3344c5195a889134cd433dd2c81a228990344e5a90aaca5a86ab94b20eee65d834cd5f2237910e63c7c909aa88b5d4344cac404b12aca3928b92d5aa325fafb) (br 40 (k 7 15 0x585411e48133447cbd4b57240c042b66695a0212a5797e43ab4cd94933519595264a96b8470c846a9fac90ad708ad25553112420c94294721049a4b85292a501929492e53d4152d17264ca521405be4945a4491e64b01049185697097227449186023cca4a4969708e15654558c855a2b49d2f4a498aa2aa48f97b01889aa89) (br 33 (k 7 13 0x5e93a868aaca5695655ae11c311059a4ab24cce13cac48fa5aa0a9228d2d70ae46f9fac91c280903589692e4b124e90c14792d55a15ae12c50a2b4855192748494a4280cacab17b4b6f8a2ac4e188901325aa89) (br 26 (k 7 14 0x4845895264c94495c290a52851c25c895b86524a5025892d80a42df11f808b19090d484ab4ad0570ab454adaa294b26d2b70c4464952d528217296a534535c959735980929354fd648b1274cd3546ab26422aa32a829aa0249e0a90ab48f10a47c9481a66df70890ab5252549d2f4486b2a2ac6227b) (br 19 (k 7 15 0x5141655956b842749570c4427692ac8b21af01484e13cac44aa02589c288b36a5956a910a6f9fac917a8fa9296a66b924a968b48ca3cc952b4b602496925c8a9156b9081b4972548f2ad9483d1e5054b4b50795699b019088537d9223e90a5b4340c4852da1a5271a06ab2874b2532b889aa89) (k 8 16 0x12115e4864e1e8e6818e151c944950d41569708c9908e194a141726555cbd7090258a02908315c240ca52d4850195b7c435434dd354cd1f4ad051e60220ab1909214356925655c15c2ad08725681ebed6bda961bf3626ea2a4f6bc788707e52d0fafc1a8e54c96cad4bbb95340d4b50f271112b47e0264952d528240912133b4a525ca5b4535c5a461415123c9735980854962df50c850e240b54fd64893a8aacac4cd3546f9aac9908ba903a49065786f99ab42b4afc1ad74315e458e656a3c99a8ca5a568192799b7dc20f244b02b492b486b2a2ac45693a4ab8456943448e24aaa6227b))))))))
(br 187 (k 7 15 0x4351940494a268ca9290a0a9ea5adf14f44e53252a6a5a0696c444dc9d485192a4b99490321556af91f4852da382a4e24eca5412c5fa828b944d03245012c5216f92958d4147d270b7a9680d24a982a532b2d64a53795b4c93c0e22a5) (br 82 (br 201 (k 6 10 0x286b4d4d8f51c8fa42a4a6e37e676b0f688d2c88972809138c90344e5290aac485be18ee340d4b88a6cfb) (br 208 (k 6 10 0x5c90347ed6b0aaf29172909a31d1724890347d2b4b50580a42df0a4c9d455a6528e962a0bf438ea68194995a9711) (br 215 (k 7 16 0xfd445432229b9bf531433d9364466e50d3a405116fa43a7129485be405faa194388efc88a6e6f9433f6d61be88a3eb7d4d43111b5cdd27df9131ac9bcacab26e999faa1dacfbd38fc4466e8f911cb847c3aae53a7c88a3b8f26ea19535ad6750ca74df4e223592e519c793f831296a97a7e90388d1c55933b5937df93750d33d389bca4bd4153ecdb1e50d3352c99e3c9fc1896c445165240d56d53f68f69) (br 222 (k 6 12 0x38a6e57ac2c0ca5210812a6025c96290b7c409224a60258bf490d0c47ea695858a4349a1a0711119405216aa86504b17e94340e2369) (br 229 (k 8 19 0x8097258a42df2d2fd35468851aae889bf6b94853aaf29ca97a3aa0a2f5951d505d9a7c584fd55e52a09295496268a325ed2b5954b889bc1bf6b29eb4bf65259493dac9f888ab18c754a63bbf1857e881a57012e4b1485be4ac4cd4527e536b2d6632adaa2d645d0c93ab32b40e23a71f61faabca5113791150d69df8fd37cae4fe6c889331d63a82e3c7e9be8896b5ec8b3ee3a4451d4171e5855750c53e52fd414a1a0695a97113786b3ed2729d3f831f6959fa406862e501485bf5f) (k 7 15 0x26e90ac3291e4812528ea2519252a92e44b52b80896ca57258a42df2a2409221bf2980962fd159689525cd0c47cbdb8ea64b51d819194b458d26562b54917e8711122a09a280a4225b012c5216f882c868650d194751f4a521888b92c5fb69)))))) (k 7 12 0x10126aa4ab282c852d25a44d33948a2ca5494b6a6384812c5218e9294860adf2428c868a7b59604a9d154f949198ec94324d18192696a322072980b5452d4f5264a8ca3e90a5253e5a4dd455251f69855ca7c1c9547484a3cb68711))))))))
(br 163
(br 85
(br 125 (k 5 13 0x16350c530f7130f68b286732863d8e72709c399dc52a9a4ea8c8714393a3ac71136a98292aaeb3) (br 129 (k 6 10 0xaca3aa28a6b046899269966d589ca41735994a8b3723aa2a22a6a872d11150d575ed6b609a650d7b5ae9a5aeef27) (k 8 19 0x2429aa5349709a26290d165436c92150b0421cb91cc5cd0db262ab48c9a262bf41cd571f4a5909a22d6a18c885294d994b546aa8c465fa24ad11a246ca521608a991a58b0493bf5b21725f92b292aed117e3e9875092a325a24ec849f94b192d5aa3f58aaf18a14b92a9a595aa7b43acc12152e2296b04ad2c64e5996a8e92d5c8a12c44a4a95794a89b04b323a94a02b915eb56a894c9d192e57a4fc4f55352d4393a26c115e96ae5a250cada96a1d351d24a285ab1316a4cae59224ea7abc3ec4d1d2ccb962b8c2963a5783dd34a59389e9471d51458a0b27a99152942f54a48c9c59a2b1da1815744e2c739fc954d28c908da285665695e5896ad53f626d3)))
(br 61
(br 67 (br 125 (k 5 9 0x44d66699a74b57ea6ad6d50bd2fe26a2a4e8ec946998efd) (k 7 19 0x93dad7b29a17e4797a649a63f58f2725ab925a60b351dadad6e31fa266c734ca771a6c56d1d71a8c8e89b5ed4d99acc455374ceb237d118e888d6e8a93c0c4959aa28cd81a4f4b29a7e8bf7195e17ed514b6ab24365812f51f28e964dc94add356649494ab74d3f5a713)) (k 7 13 0x5151d26c5151d05c774d94e9395f030c93455e17abf519168194e1934b26d67132d6a18b32fc9b338c5c4d434ccee0bdb5ab713238889bf5b22c9b17e99e2e4ed309b62d5bac890d6e8a2cd5b8e8a562d5b89b8ca29922266705c471dc6b5f94e44c6a992b947566fb))
(br 55 (k 6 12 0x44cdf27c54d6640d7321d33698df19d8b4cd53718fd89a6c34d377b0e340d1338546ab881acdbe63d2c355253044954d4795a87598b326d4e29a60acd460ad599fa8f28d8ea1aaefb) (br 49 (k 6 11 0xce1ad1e52dbee328ca6a22ad8d6b31464d9bf032b6294df45b4c2ccbf928bf7ebec868e6478bf5194e0a389d2d5b50d66818a52cd5b718a54555b699435aca32b6d32268e94660acdf69f) (br 43 (k 7 14 0x2fcdfb598e2953e6b1a27190e13ec155cfd5f98e9b0df27dc68b0af458b63987ea9a88abc8712d361cdbf03088a6e2a26c534494a14c762591637c6b15b44a7e8a94a218a76b2068992c9b22d0ed30a51aa47a1da64598efb) (br 37 (k 7 15 0x2964da8c8f06fa2eb6358df62d3656d8bb996322ed629a9b5ae66334b949ca2dae96e30e35191e359be4d88f59c0c5191e4d9665fc4c22e26818fd444df4daf6d31666998e92a9a7ead647bec4d94b4cc9b50d665f8a5936b38988697e6b26c5ad3468a94a5936b37197724a6f9669b698d323c60acdf69f) (br 31 (k 7 19 0x26d4b0a36a982929fa33a86fb17e162b2d3577294c156d4b0ac3b13e9b4fdc62953f698df34e0634cc77ddac24e5791eabb8c35b4d4344eb6d58e350d3344c35b4ed619a93b8d03a5869b1c15251b55254383344cceabacdf783206719a634d437d8e334cfb23a4f53) (br 67 (br 181 (k 6 11 0x8a94a9f916adb4c3255e359a703089304a5359a6298a55184499c5328d5b144762e55b2951d45b8c6394e3593624a29b4d7efb) (k 7 19 0x38c2245f305c68191537da60ee518b66f8cee3266ad9fad305b478ce51c4c59c0d379b167ab096a4ec9d6d734cdc669a278b16669dec6b0d30cf361bf9b69e0689a2c44d4620699e6dbf4b019b4c1995ab3478c72c2a6acd46fb1a66f8d34cd13458a364e96125535665398e8f2b4fd1ac8b18e69a8df783)) (k 7 13 0x2fca329c11c67458b6538a996a64b7d370314b89a6654c3340d36b329a2f94a598c929c77294d14d88917ca545b8c26f36d5b16bd83351d2fcce9394e9ba9b061135b454a5b5915474a545b4c519364551d295a64954d1628f28d66fb)))))))))
(br 169
(br 79
(k 8 18 0x931bee3136d346c4a4a6cf52d89a86819a634d138d8adb8d4b50ca58b352dbe71c4c568f6b5a86899262fd1359bec53d13599471b28a46d9ad3b389b5ad1b226b5a86999a62fd137d880a22b328cd38dd9f4e1f637ce14763767c399c5acfb2ad1b89a861a69b46e9e26cfb34ce3af8399ece319cb337d43c7a3e226b324c9b3ecbf38cd3b38fb38c66b4c3daff8e1571347c9350cb338d1b34eae1c6a1d3c1cd671bc3a9c5ad7b1edc615ee35596681841dacab2cdf6101464cd2d6ee8e92989ace362cd035ecfb11359c6f4e52d631ec29b4994a7a96c4d0323a89c6eae9715b3ecceb58e3564ab2b30350cfb5c86fa2ae356c4a97e71d0c6fcccfb8e86fb8d4320294c0cad8ae37d36d36689b3ecab2fdc3370af55911226af4d95b26ca74989b6fa6611137cf62fc775b0bf889be92a6ca6aada727)
(br 61
(k 8 18 0x2bcdf6fc2ceae518e66f19a99a06699c65f9be5711c5995e2f67dab71347d2bc78bf3993644d2b40d1b38cdf2b8dea704aeaebf89ace44d0363d5e97056bed675f936579a62396777053c6d2b34ce34d95e39b1c5ed9b5f9365acbbd6da699a562eebf38cdf89a07271624a99a162bd335a651a5625ca32bcb1354cd89966d7226579031f71d23aaf206a19f6e19b8bbafd132222bb8d0334c38d4b6f9a6379392b1036a9a22d90a88b8c4d9f689abd2e0e6576fcc7a064d839afd1b89e9cb307d2d92e3989c6f5391d2bc56c5b9594f2718329e56e163895a949d2b4a1a7a82af4b12bc9e95e3592a58bed133542c5055eb4c57b44488bd3652e6f94657ae417cd63794e89acdaeab)
(br 55 (k 7 13 0x12729c69b5c338cd44d2e699466f98f1b0c771936699af2b12e538976bbec2d51526e951bf3d2c4a38e8aca9658b8cc734c71c0e4e10528e5a5097ae33651b3ed7225ce38988d926a1a2669da41ad8e5c8ae5e92653ad2a51aa588d62b92689d34444a78da2649acdaeab) (br 49 (k 8 17 0x53c7344ce12bc9bd3b1ea71a6579be571be57a5c57cfb26c359f64d9bf8f53e1c959f64d966d714f3844b19a9ea6e36c72564ad36adc9c3847344d4eab95e44e4e9b8a52cdae3ed272bd8e384af16f56d373ed2e4985e5395ed71a72744f1e1bec3b1e2f869dad4b13ab72755cad9261ad5b2f95ed70b326c5f8da96a19f6c71f8d30bf8995f5715e971c66f9a7271c23ee3b3731c44e9a4451bad94a9fb5cae0e64da9cdf2bc5295e9725659a86899f6d731ebeab) (br 43 (k 8 15 0x264539a6bb9aefb22b2b29abb8862fa2a9b15e699ae8f2ae939c6699ae14d8efd1f699a566b9a671936ad13634cbf3865681c44df05f69c6ca6a7e8a92e324d1314d3384d747847cac82a3a58b4ce38893f535151a26298f114c87f0a542a96c725d570d36b92e8f8d8d744c6b97e63d6c89d346adae63cfc6397ea51c663a36977e824dae719a663a245c97ea5454975694326e4baaf2b49d1b31cd7162d36f84a57293b8cad9c65fc4cfb46d82ab) (br 37 (k 8 14 0x18747d6f27e59a3ea7b5cb58ce6fc9c47cdc2cd8eaba4e2cdae38c4b94efb16c6ba4e5f98e4ba2b2b37d1b138c718e935bc7f38c44ce153913386ae57a6e534974564e1a74d294b36b8d74acd32ccfb6389d57a70831cd4eab8be578fb34dae3ed8e2226f9468d8fb46eaea71f68dd9c472226f966d7156b4ab69fa2a59b1c31d578da5681a5d275f0e61b250c6cd61ad1b37c8fdf9571783990a6ca5cc749ede28d1b37eb64ac8f28d1346cfe1bf277188f37c9746c11c8f8da2a719a659b1c899667db5d2777) (br 31 (k 7 10 0x63c5f8e63f95e6f9a7271ab3594639b0628edec706b5286b2969a5de7e59836a3f7e178bb8d65f13c9b29a9b95dbb8beafa3eb6d71c66f8699c69b266af1cd8eab8d32bc69b1c9591c679387da94892d699913335f73f2cdae93) (br 25 (k 7 12 0x4ac8991395af6ad9ad1b3ec9b13657a6e638af25dae40cd3938a735e26ab15b6b91b6387da564da9c33d9c4725c34c732bd563856326e56c7256334537d93659b5d275f1be38cb344d1b4ad2e9b95b3646b2bdae638af2366fa5c4755c7db5c6fc9d2777) (br 19 (k 8 13 0x1aed338d132ce4b98e6b89731eee93d6cbb8be93915698bf89cac6b8a64b8b32bccefb09711ca7599466982363c6c358d71cd4e12639b5caf4b98e9b85337e4e2bc7317e698d36fc9d3724e2f95ec70e689a9c4ba6e2d54a2c4d5a6966d7d386392ed71fd8749d3707344cb1538af6392b6ba6e2bc9714cdf93e9f7e37c899f6399c66f95e970d935926399062f95ed711f3714624c5b17e366fb1eee16d130dc7320d57226bb9068f2bc5f11e2f906d70b64b95e2fb1ebeab) (k 8 19 0x1f6c72fc371461586e2d8e6970e64b8d6a70699c657a6d631ccab63aae939ae5f86b2acfb538a52ccfb46c8e2fcbe4ba4c638a731cd74d88991eab88e2f92eb326ca334c162b328c5ba78cd4db1e3634cd7958b32bc69d5c19d5f6711c478a6d77d85b44c6fa5c831cc44d4e8f0dc5f2bc418e7870a68995e2fd5c46dc257b1c6f946578932f92b2ccfb29906d755d7c6f91352c5ec6cdf4ac81b8c71a06af4b869b7c8f9b8899068f1cc4b549ad97a5f0bd2f8bc429b26b2bdae05b95a8cfb12e6c90a5ec6cdf6385199207166c6ce35997e2adbe57a5c28c230a527a6e366984771b1c2ae567db5d2777))))))))))
(br 85
(br 187 (k 8 17 0xad2648f3f4d549cac24d6310c6b65e564ae7e3fa8d5b050b5d471b52c47636d314b55e528e8af52c9755e4a958af34e4f0314f5791926ea798b2920282a6f455ca3ae315125c3589771d2d1b9aa4e4d54f485052426ad36571319738e7ea7903968d738e569e8af44cd72ae479be8d95c709ae89a348da7e522e52b1f681b84959a659b5e821a68da27836ad9722669b56572ae819be69a36a2dbc23e264daae9fa9e57a8ae39a88dcfe3b5f) (br 193 (k 8 14 0x12753d132bc8f1dc2bd1335926d71a6c71276ce8695a366b88aa7f350af2e5622bcf74d27e58c4434e4e6b8e357d048ac744fa71033ed435792b9392b4dd4352cd312e63ab71b6b9438991315ed71fe3c20e560863fcad464ad37ada9624e364953561d274acdf52e06698af2528cae51d718a6acab4cd529476268724eabab6699c689a36a588eb8d1b3ee6e28cd338d13a1a7c4fdc695a268d91363d4e44d6353f0e46ece44ce12beae23a89b8cd33b86fc0cfb46d2b52d0e236e12bd8e50c51a872b2cd1311d48686b1ab694b4daf5f) (br 199 (k 7 13 0x6fb5e9a4b88725d823862b2b11395d6c4a5051aebfaaab3cd62658e3681d2c89a4295ab7431435cb1634c836b9c33714d44505a1b26a5894abd1989852a9b4344da681c9c14f3589a0644ce34b53d4843462a71966a6cd68655ca6ab6d72b6e126b13958b944e375f) (br 205 (k 7 15 0x15b93d0d3f4dca7a36a5927a1a7e9bf5c3ec7dcd69e35ce144d4195941938d70fe63ace6b94f855a5afa1a6e9fe9cbfa9eb3ac68dab646cd358d039f8d731e965054b56e4e9ba1c8da4a4d62693a869ba7c8991340d2b2579749857966438ae3b92e4ad8e93df88da0693d591d294fb46d4b1ae70cac50dae5352969c4d4eb7896d0d4b2272bad8b9252a691f13475c75f) (br 211 (k 7 15 0xc15554da7ad3355244d69f410d71ec97a0a6a6085cd262b2b11d44d4e4adaf4312bb19a6536064d6262271530469ade6b98f4da1c9c7da86475c73710346f56538b9474a771cfc44e568d858e3a52c6c69cac2ccb68ec4cfb227575394340f5646c6b9be3990669cacfb218709731b236fb40c25d156b9732b29b134992bb79134ad4355c95a1dc75f) (br 175 (k 8 16 0x14b1471346c89cac2bcaed58864994544dc757113475c6699dc8e9721a6a6c6c8ea9b57899c2a70b916671a53133854f872268d89b1671334cfb53d9c8da264fd414f6b6a583f62695d6dbf6af0e22658d13c3d3d2b71ade1cc95b4ce337d4e87092c76367d93657a96958a350cb1c6dc2c727aada5a9087314b4316ba1ac6d1af6932c65727a51e5d6f1a75b9596650ca356e964fcadad71d4ad4d4a62622aa6cd51d4a52b53df6d7) (k 8 15 0x206899a7272bc8f24e772968db1c89a8649b5c94a2652f2e4b98e2b6a6a3b432574152e4e16290b4cbf38e6e236d7121464df8aad29fcd481a27051115150144dae5c9aa35d13b2d3449d1335dab291c6819f68da271deb95c1a618a9351cad633ed4b16fa5a57136b9295047dcd51b20669cfd5bb3828dae89cac698e14ae073fc3881d14b19828ad054b93835d1d8db4d4b1728e8f6e33ee6e87252909579aace40d4193894a4e9ac4d03a58b3a26a722727a18a6a2ae3304fb9ba369f)))))))
(br 75 (k 4 6 0x1674b22ce309347513599bf1b) (br 83 (k 5 10 0x55e9644cab98c89a4e36b322c868fa9b0b3474a58d93645b4c2cca58d93645b8c52d66fb) (br 179 (k 6 19 0x52c8b11333a229b0198362dacc83c9946b5ab64986ea1bec44d2643c6c46d264d91643b7ca299a47d3389b4c8d93645b8c19d4b4cd666f9c64709344536a190e44ccd699c657) (k 6 12 0x71a36df3ecd32bc38d83a5a86518a38194d1dda634cc18dd5cb31665799c8da067dade34cb31f645abe662ce3e12d4f52966eb6c1d3c60dbe579674b47eee87))))))))))))
  · exact (br 96
(br 134
(br 99
(k 7 13 0x5ca7294939324b99db0ca32ac938de1c3330ca56afb4b97956cb1724c99270a42a8aea49d3394898a52cb30d1f6f899888992e4c997c8c9daae9b93b4e6664ec4ee6655d5e4e6585ce7ea5ced470d25cce4cb94a46fb)
(br 100
(br 90 (k 4 7 0x51561206ab8691b481579973124e97a2f39) (br 46 (k 5 12 0x988d23fa8a890a7449b4711e4970b3594211a512208e1484ca91264a9) (br 75 (k 0 0 0x0) (br 42 (k 6 11 0x14e8916691196990a713e34accab4488ba04c31a536388f24c46193e97d8555514e148522169ceca493ce53265) (br 38 (k 5 9 0x4dcc4448da3cc841b663290cab09c290a442ee42b11025791339262ba931664ca47ec2aeaaaa1) (br 80 (k 6 19 0x14f4ec415146d245651675bd5b6f702dab5ad2b22ceb2ac6b0a11643afc91224aba6d85b6acb3118140e63712aea5a8a90a2e8fd8409bb6cc498dc57d3286d4851747ec2aeaaa45) (k 7 16 0x914e4b10338fe18cc44ee62b0b84589c5023c848d27b6cc5214a5224c9948b836a4f03595574ee622bd5747e422670355d3b2d2188ca919495740e72136578ee9dcc44138490db4691aa2490af2b48d2206a723c9b204cb989646042468959607694ce62586424c5819c8448e331948f4989c207a18a76a294536cc436b3aaea42e11a51227c822c8e23c832cc521588b6a526557555514e14852245)))))))
(br 112 (k 7 17 0x127575554f545485412465956d98881cc6e24c6f2a2aba9e94d575215162247d7951517b0a244692259946e0a62bc8b32b46d2086d2449a20640e273145d2347d5d535454cc88a3f2144888997315e441224f3690b244a7a224595e642b0a646a4695e45918488a14a5a8a8244aa440d41528ba44932b9) (k 8 15 0x594a1222c32ac49d3f889428fc8c52893a672947d237f9870327e978a198aa24ce531326288a42a08584b331262af30ed224e99a9681a6c1c93e43956af30e724853355cab0d252b032712193b0c99a4f319499524288db449cb250a52a54c8a516aa12648ba7a26727c28a55fcc45d2b54124f29132a0ce572cb244273274c5456589cc9cb716f3153c6595e8f96ec32ce66294af262a2b2cc32ce4616991af22fc81224a54f444902bcac252e5444e16529ccc54f47e064bc97a672912f4fa2e9190e61cc626df))))
(br 92
(br 137 (k 7 14 0x2be47d3e51936c32fc1d48154c9b57aaca511f5354bb08528652d5665f9876196855c7f3294b615e62a4ed1f0812d8fe3a94a571575a65a9da3f5f1665194b3398b845f98f1d4912c29930c28f1e4521c713295a52ca4a125e2fc32942af2cd434be6225c91286c268932cd) (br 139 (k 7 13 0x4cca2d353d143a294699832ccd3b4c96b391364092e5190e2e96a578af55cc4999435cd33658cb4d8af5193147c51cb5f650e46e105dcc666a5a465b93232cbb2de02cd0a3a2a6648ccb28d332ee62d1) (br 145 (k 7 15 0xb49959da696597cb53d10357d33659465dd5328d2f638b30f6cb4f8c728ca69fb3357d861223a96aaf15cc355cc4514f6d7b0695a2a52d274fccda193d1144d1545d195317eca440cc70c750e4e51a8a9d994ad2d52b455962659b3915a1952b9e967135031545d4eeaa2d497a94529d662e1) (k 8 18 0x894f966579d49ba56ab2849916e65a5a3797e099abc0ccb4ac491fc9ca824cccccae129e2bd2d1035799675989333ec57a674f0afb0aaa65cc652d1102c7032b860663aca384c7579294c5965507db2c98af294ab303286aa5e487262ca9342dda83a4c73a2bf3153559b6a942a6062456657898c0d3e4cb34565968195ead2669d966186a1d1596b19330fb488f2b72659a27d3b2dc5868ac0aeec3335031f6ff58da232c818e23a98e12ecd4cd6650adc5196e81a9432e5a29ca52d6dec39892b4ed5350c63b0cb317154e8a9aa63334fe024fc264c72d53f5998650607610a9a094b5513f516c33d0b0ad55781a677122b7915252af21f6992b4b5204a5b0da45a90227ca73a94b3170c7c30d5352d33a08c34be621969895f333ee5213ecb29cc715750ccba09c2196524ce62c38fa7327))))
(br 128
(k 8 17 0x4b5570c3b799a65a96abced3f276668774b4cb61cad33145948c39c9332f13328cc77d9564cd6661a5634676ff29628a90a63692a499999334fe7652cc74ce5630c4ca52c77d8b4d1450e8a98ca439ccc9931d971f276a1a564ad5632cc77d8aca729aa529daca77272af252cb619434ed334acfb8fc9c34468a8641cecaba765eccd760e65790e6794b4558454d4549e66a195e8f146ab6594b49d3d28a9baa6cd32df7170d193a3e0b531e972745c94a62a6c7d963444bda2c32acb328a49c4994956cb9d92d4a461a629dce53f95c4420d11579364b844abd565f94653498a4f2f1fe214b51e6633963859bfc59987534dd2966816b112f64e4e58ec318e6190698a8d9e49c99a624864f2954c93a965292e30d46ab13d4452f4e64e98b1d9723)
(br 104
(br 148 (k 7 18 0x2c2bce359d6155581a669598597cc432c9b30e667dc9c50e065da667dbfc32d8695936515467d95726cc595f3149e071f13d968ab81a768f98f1772d11a61c0ec2156af156bf30c71ab9614f53147e5f132c25855a23f61da8ca3fd274af3a998c99773b4bd612c32d24eacb2c93c7f0b212069992125a9d997270cb3b8cb93d2cbba8d3fa1c8c4aeb223489616ba456aa22a93d56621948710f554868b11) (br 84 (k 5 9 0x1132ad810eb452ae51c552d14a30cfb28e3e55d05591861fc499b8c32ed13a288d5591f11) (br 76 (k 6 13 0x44cccaf3154d52d0cda6acaa896d4d59d6d52d596f2256b3d351fccc849aa267f8cd3fe436911596a2e334ff90d8426ecd49c95a66ff90a27592762055929aaea3f9993a2711) (br 68 (k 8 15 0x28695a3e7dd142bd1e7f8ab99681d35562ae7a126ca196abdb565a2cc430ca334b42156479fe55d4b5b53da2e24519a43699a6791a8198de4a29332cb454b69a4ceae5152d48d17a1dc4b889fa8b1f4bd2bc48875e4392062a8b8cb33643612ae97a5a8fa2e9092d45d21686c36914d96a664aca34ccff1564fbec53946c390a060ae55cea3691a41aacaba76ff89d640ca3a91b3126290db48aaba555f5560c3b4cc55d26359536a627caf1564f936c39b86d1274852fb693144c75dae25912d3a95668b11) (k 8 17 0x2048d214938a350e3f411034da762b58689c445b68296887a2a627fc8465a264ce2e918cb48d17c485165a9b888c2a7b1fa096d245319093f4bd2d11725d764888b24546578a291e63d8d4b31262a2a6a968ad244872962f5113d8fd043ed8e7fc84d245d236244dc45414842bca32966227cc329452c4ea2a08c7909a45228caf204ab1b4a0ab441a949217e63a948730cbb1025595a792cda419e43a84a5246a232c65a852d18e3ed4f4aeae4ad31a68917ea866990893a566928c57aec468da52b0c1a51a52c0e221fe69898469e434a848ba94ad44c514694692b56c44722dc8733436a8a968691b64289a2ea510e228da4d99a7910e618d252ab461a268ba44b359)))))
(br 80
(k 8 15 0x54c7d59584ac91247d2f19266bec23c8733d9a4895652cac265765994667bfec3211522255551596295375159f1119626c776f99a092478e62350ecb334df1962f5be210a320c8b40cab67855abc7321d960da32a343966e246599f114484db3c67a242bc7344b2cd23fd6154d3711a52936ab2a6b08e655b2c4560689b7c47ac29bb36b245c3697a3ec8faccbb32d1427f0332e3e9394391a2e176651b4925553f39cdc27d655d89b65a3c538a7215166796e44d032f536485334fd662564dc4d2745d76ff09b329223a89142891368650d44524432a244d0ca852468b917a99d55e26c8741aad9331)
(br 152
(br 50 (k 8 15 0x2cca708f5897a4288facd22c91a4490c331d625e903489467914e5f93630cbd205be2dc8548cbd205932917a2cd6223c8b4f8af5194e5f89b40c8fa7681acc57a9c23d234ed0357aac4d94e4fafd925359923eccd15391cd375652914589a4e0ee3ec944586136af29c2068f5790653aac1b53781a66b315ebf7084fa6c8b48c2bc9b4fa7623ecd1a4af5eacc59936c30bf919234a4a3c5606ab6f8a72fc9726c88a0641a66a32ad9e89) (br 44 (k 6 13 0x5994f3916253b2437c43a5d664886f9028ba6c972fd621ec599be8f51467bfc8153826c66514f2589343a916352c24dab2a1a565fdb42686a150df49eda4112245a0c2c49a9e9b55689) (br 38 (k 7 13 0xcd32c852344d8f3290cb94966490a56597a48936599a42d4b1204852f5364b91e44d6665b2491a2e90a4e7f99b3916226cc35796a51848c89b251eaf20d5626d9e2ac9b6f841c0c1b6063f946c30c920d86af156df5389730ca315e9f2f44d95eb50923aa76478af49c732146f385f6ab658a725caccdc90a276112e9bd1466ca44911a619cca392e41aac5392d4853f4cd2964bfd6689) (br 32 (k 8 16 0x4f432cbf5291a42ca469029cdb554f5223a962c927a46aab390b11a4da13e6d0e82a0da1d5a99a24455a526d124cd2e81d1567fda4b4dc565585794a51a27cea08747abcb127ca75152918667bfc22d4e65936730dfb39450e916514fd3a9134a52745c75c2aac3a8aa5a9246a2d3b512447a2f612f29cd1493a2eab28a91ca67a07fafd2bda92ba28b124de56111e7fa8a55a46908fd516236919e4ccfd484ea2a96a5ed66da89) (br 68 (br 158 (k 6 13 0x23cab2ca9697b4511e558acaaf2d3f6a6a2c4d2f2be99cad2915694c9ca990249e52a28fd4a70a27c17c691851e39b0d3bb796154e5b1f0dfaba7293a6717) (br 182 (k 7 14 0xcf975bd4322a90a8abf106afcac47ac22d4cd2f68a48c8324689abd567fe24a19faa689faacffc4f242fd2ba29fe9b8ff6155e5153741a66b0ee42ac673fe961d4cd2d69aa28751a4553348d214bdbce646696f4cc46e163e91a4288da452d335162695a4e4ad858f9895a642c90ab9fa999d48d1a4bd89a56938ab3fccd8a9372f62359) (k 8 16 0x32ccf4ec47b34b51d445ec3350ea66c54584eb4d312bcab215fb8d5d2f3f5615a66a223595e5611613a89245a762e90a66e7419bb5b49174eec21d4cdb8eb65a32c91a4367137daac28b4ec49b286932cb0cb424acf654468a13b6365b614d49adc45799688a5ab0d145fac24cd03b3945458929dd979a35065974811c42e83097471b085d4b6e2b48757a37ccd11e59b841bd1e7eb2c37d56649624f874da1b469124610756a0f68aabc55946c326c146491e4939b4710a43a5a4d230b841b46147902cd156cf4684a5963d1c469174393a8659b414e6d61d9c490da8b1365392f3b17432ece9daf499a4245511486b25ed5728d21b09d4478b19bb346b85))) (k 6 12 0xa28d53d17e4d89b48cc32cdbe55d8e11ea530c9714a5ea6c61a8cb365ca430acb4b9365f946599a47da06658ff2048f8989b2fccb95a5217f139389b91a2ec9034993655146a48d2745eaa48e7b39))))))
(br 170 (k 7 17 0x1e68b692a4135b9362d0a94a2e54e21c7820f2468492691538a96f2294822ae8aa237910465a5eaba2a713482cce214b7d1133d232922695a535922a8fd8412252ea4a1a268a9c561948b254af35122aa29155865288ab254d0488891a2ac71367fb3cd2444af20ab3390fb11b2349cbc883119c9112c892aca822828d54c4923c9c92740d1fbca0552e1) (k 8 18 0x1454ec3265b132271728a9d8df154cf89848b7d433f64628acb33cd3290b0ca6275915e196b9aca5ed16473908fa86ab9f695a5f4553d275646fc4e522a559a88e128a2bccb4adc3239c927386821219d895c569e8988d1746545513acca4e11be65a8a5151770a2490a528ace6c2ad161564a6a6aa18c32cccb2ad795a51226b695e5453c93b18ecb2beb321276a1912a2897d1503486d254aa22bf2b44eb311097a871fd4af2888d4c7d1123e5364ea2de4f22bd1164561ac8bc8b31f54d055b6d))))))))
(br 91
(br 139
(k 7 18 0x931376897a669be64ccc4f51943666b1d2c5299a9dd0ca18689336523443676a2cbc9f99846ccc9fb7aae262669aeabd0c5289f4dccd3b5d8649069f2355e4bb2c596664ecd726ca53fd772b21aa30d73265625d96ab23224ca1abd4b126a1aec55a8da2345c25e97e28c93306a1926af26252a2abb6b893658af64bec968c99d8a59587b27c8d4be6611a4fa5cbd2fccfb18b93fcbd2fd4632ca55d9bee3)
(br 143
(br 157 (k 7 17 0xc324c9b262e33ed93222119c6ae721b1b1c63a577b2deb1bf463ac75d18629906599f65ad75446de242b35158e5bca9218c738cb6338c326cb338ce619664acce34b94d4c55f4b094c85635754561b7ca5abe19a54d04b79496395ec324298d9457966b1a68dbe7d67166c719e5e4c5fa5cd4b2cdbf330c737c6f8e74b20c6f61a564b8d132464d35c73f) (br 125 (br 151 (k 5 9 0x55cc328ca29862e5a2669920aea4ae66294c0d33) (br 126 (k 4 7 0x6897a6198e94cc42e4a198a5345) (br 101 (k 4 6 0x16155d6b10ec598f470d12b606abddcc3) (k 7 19 0x4c51518e64d3463a065794131c3716ca32beae1475716cc72bf4ec31879b63c262d138666b9ac6519865e8d12e59a64899334c930e9aff20630d03abddca58a2a8d03abd1c6189315e81b0eaed3b36c78999266725ca37f881d5eeea3dfc99a8abbac65160290a3270a537523214649d5e4281dac8aa9681859662a4a0270ae49946498b26af61)))) (br 113 (k 7 19 0xc72bcdf07327cb5a595f52c93bd8af31d963d8cb16b4bb58c752c5b19c734fc67a8e560d15852e5195eb9245292d4b137cbd1224da9ac933e0626ea5dacab9faa69935f99cc4998c915ec333e960fa998ce49a6ef63d84bae4c96584bae4a530e57450a9157a5a56b1a9a97136af6897a55c94c0d3364986ff) (br 129 (k 7 15 0x2845c8b9164995a5966f8f229b454d52d6484ab24595e5692a47967b84cd17258e6e9e8afd2467cbd475368a525fed116228ad1434df33cbd335525b4cda48a1b4457b2cbd33573411a25092233562b48b78fa9d28a96cdc6c5811e69a97bfd9212e9bd5c2b95f6116352d372ba932f3f573311574bda22ae97b44b93268a6689fa8ac93466329) (k 8 18 0xcd28c58a5ec737c8aa620ff385634c51733b587fa62a2cccf666dab5ad9f0dcaf90c5b28cfd37d362625cd6f31dfe97ccc5bcc726e675fad85368a96a4294eddc74dc45a6e3ddbd574fcaf37c455c2a294d98cce96c315e4bc8d398a1418c919a9731d66325110cad12bc73618e126f6313a5c8e663cc497d16664544f4afa2d2d571a2c2a7b33a1b2c45586999434ceae11566d5b63cff45d2ede2d8ce58c52e6252a2ac363863a0d4b1bd779f92e0cb5f152474fcb2d2c6f2d5472b)))))
(br 136
(k 8 15 0x1be5e97e6898e4bcec37d874b28c63a86b3037a189ec38a1344c3a592e2958ecb065d153b528bb31d86e3068b849ba52d715270b0c709366bb3d7635cc351868a6e9493a67aecab9f8a5245010c338e929c922b126452b858e163312452f2b2bc569431872b4552f1699da8b290b123692b4ab22c8a594cc5a2136d15f97a2b45295ad11491e66295a5ea126596162c32f5be129489a3310a997a724be5696b859f03)
(br 134 (br 140 (k 5 12 0x1331764592e59a72ab9576593b718bb25df616652a7f3b33d4f99cbd37) (br 144 (k 6 12 0x2af3b50c30cb39d94255d96186bb61d5728c977d8c3264a171cbc9c8c329ee197ccc136c9999265196617648a84971ddc65f9ae67986ff) (k 6 19 0x1611f53102af2f5dec2b8cc5592bc97cecc381a66910e2c4aea9cae481ab4a526437cb948aa499a7f01))) (br 140 (k 7 15 0x42a74a79894ac32ccb1863c8539a5b2ca3091989722ec61b7e76e325e25d31146619c715ab9215d432d8671ae757a593b4549733c0dac9aa8b2308f28a95559573319c8971a3317e84a65eabaec5cb8c5a98e24d46c39fcac2636b57d47ab9fa9c85cb352917eb98c7598da2d67e32cb552cec65d3c63b865f3312e58e2a9c841966c72ae972be7655c5ccec58d3babaff474a4fd998bb4ce5efb) (br 158 (k 0 0 0x0) (br 144 (br 125 (k 7 12 0x850ee5b5cd574b4a124c4b8fd4e50655d494b4af32d8659cdc50a5aa7aae5acabd7c52e9296ddc8b9bd0c14a35a0cc324d5e15e932cd2e30c9892e832cd8f3b26e4e98e9da5226549534e12fc59b24cd4e5ff33049cc4a55d92e5152951b0e1456b97e68a8c51b0eae53e672f) (k 8 18 0x96aecdf2ce6ba623b8bb58e8625d2650cec9d9434b28cb329658d7324d7634501639b71774b58d87a1b2c295764d9420bb418bb39a152d176a1b195f12eab49824dae649366694abb31ee60b1265ae679925299abba18b1285462de33aed571269731d962b44aac491262c92529da5ad1404cb61cac64ab22c4c937d864db8ca799a708d1264b150d4f3844e58e71cc4a195cccaf1494b50a3b8679aebb5092625ea694abbb9936285461a27d33ca127331998934b4324a5244b11c50198ccd860d10e649a869280a6e31cc998aed339d850ccd66344214936899e5fa5c4c96226d4296986bb1a2af28dc6ff)) (k 8 19 0x31cdf5a4978fb40d43316cb12fab997a11f75f2bc35b09372cd2b584c74bce3266cb35d7938ae4aab22a7863cac63cd4a7ccd0313553666ffa48c49332b4d54140cffbc899a5b492a6e20ff5b54fa4ccd2fb49495e569266c21532f4d6a2163495a52f58465a5e254dca44a5b0ae662d10d74aaaaca8f229e32a747525497895a6e4aa67654bf4204cc497acb8915559662c0d64bcd047d95e81ac5724c953390c350d964c5394d5554bc51cb6369233781a66172c4b3224ab248d841c5733113331d722e6c225ab933663399586899b032edfee105d144859894a3899a35d5a2bccd31d411c431dfea7ad2d10ea528c735ce3315c8f22b4712ae28261a5f3181a5ad14892f3fccd5648d4c82a2a4d0dfe95a5ed133ccd5655329))))))))
(br 86
(br 92
(br 101 (k 7 13 0x5654d4e44bca452d3349dc238527a08a1a67455053549e0212f454ed2794c7c267454f53549e02b094d9cc5c458e6639764b9124cd4a22444cccfdb4c64a18fb5c672a4840b23274ce32525296884595e51a564bce5c2272a196b2780c8c46441a096349ce22528cd3c94c9da315) (br 99 (k 5 13 0x2748f8d25e88f9ec5ec8ca53c93b2f4de48cb65ab0c61a6c91a3e5797afb0eebb10191a3ee3) (br 107 (k 6 10 0x8ba868aaeca323e97976456569d94d295434564ec309957c57499175797afb25e49d158c9c294c4c2c69aa96a32be72689398ca5323) (k 7 19 0x276459bc652ac8c97ca2a4e8ca86196732307f37956892328b8be8a859473385018fa56949338c9eca6922a19fb231494a6860f3495869b15295864ec9340cfd55b4416e2a2fa467e92eaf097c4d230de5592e54ca5a2ac91f4a52ba0a029cb8cbd12770a06bf))))
(br 148
(br 104 (k 7 13 0x1150f68aa7ec328abb13f49d2145586203455658e33c974557711090af29ba66a54fc4a9467b14a48c5455b3d864fc89c5577431552aabc9a452b53414d53d93852c9d8614b2148c91cce76223695442cc844854a6195e6124649a29274aeb2cb) (k 8 14 0x9795ec72f4b0aecb0b2c6395eac8a1b2c65c8d03938692d293aaa8aa955969895a472155d3949d0d555ae8991f40d13051939038a8c733cb2295a140d1538ac3550c793b628aad240d13b0e1493aab191271dca728ce3619136b9272d32338d8f0d48c4467a8a5a4614854a15e28d4acb186df33caca8a7fb4d124ecff0c3295966f9fe679a6893c8919c6c32f52f24ecf31c63b7d2214acb19659d64df53c2ad2f93b1cff4cc0452d334fcbb24659b7d8616c715e4df09144a7e49d6791a2ac3123455867f95ebf2ecb36992b2474524681a67275641ed2ba19faff2a2888bb4353da1c4d9ea9))
(br 104
(br 101 (k 7 19 0x48d1511721d5e2be7628d862053770b724ec872bcc33875248440e931145d15cc9a43495e1a58670e244ecc3384d37904991a228a8e4619652712b49c2909549908bb28caf176258bd64294e150a3e398fd409562bd8f190e12bd2e40cf649e2a2bc8b52a6491867a1e4e1c68b28d8679) (br 88 (k 7 15 0x115294698fe639766452e31c47a8688a14249c4a1a49a44854934de4124870c4d2468e4592867e88aa87495c4a4c4501506da24281a4f6dbc94924280aae695e511c0b2a25ea1d2579a2921242a2c4432790a19faff21c9b348bb22dc299) (k 8 17 0x12f2428ca2e579177f9a5899ec8883c92ab08ca993d8794087b55d344d8ff4c8997094926519499569712655c544ee22baaaeb0919979114ac4295b348b32144d193d91f292bcab22c8e3549ee9a2ce6bda488a9aa1d2480a22a946646222a09e41e4611945a1c9a9654d2c09433ed24719fea9245198a8832ac718af28e92690d3790e4595651952b0c26cab3fa4e8187323cab518525435e6428aa322ac8188cac7fa8b3325693a5e8ca231326693c0d76cf2564fe3e9392e679515164611f45587492ac5da64b48b24ca95455669a33c9da6e95a4ea2a3f4dab915b088c8f28547d3b18671977492665e4bc95a46d753caf27ea5aae97cec8cc9c978b293d1411f3f33e5671d6622c7)))
(br 112 (br 103 (k 7 14 0x24f51404892674925691c855927a95903a2899c4d0348e1a9bcbc8cd8481d5c485279592b4be264ad2781c442672347e92bc8909a489b4ab24ce32cb0448d34b21491dbca9519214351744d762a64e4452781d0ca19192cd49486662968ba4e9997c2eefa3324249121465769395793958ff4ac97919235860739) (br 97 (k 8 16 0x89a3e81d245d95d332fa4e6764e6a244d1f444391651913aa95648ca5eb0a7b392fcfc2a6a2cfcd24891354da44de569da96558695a5395644dd4537906a93dd349aa7a486925491f49c93c35114869a22cdf4cc9bafd03236b64649ad1486957214ced2890655b52b1ae9b8ee691165a96489a488949ef24056d08f43a766b8ee7b20291226d20573d9230d24ec09cc20cf695a755249d2f446321ae9d4dc571ccab6053f23c9bcae73231194853a4788f2ad0e2b9032beee23edf246af4cc8fc0e6e25e89b7d4b22daeb3) (k 8 18 0x1572344c3fa0645d694595e48490a67491164cee63794695ce4274d28ca736913a45a664615747146399568713b375982472740cfeb4aae1a68a51d5428c2134872274ab4ce044e92655dad2e0492acc2509261487349205694649952897146ab06fd1503b4a420c8c28115e3fa56428c23d9691ec61319cc598abb58a131a7512cb2d449d3312f2f10d4665e6f51c9312f1765aec13a8925c59a2a7248e4e196899ed691334d0c2b4a3240932a512651a26975d891b2d5e295622272f3fc91a3ecb5996ad7))) (br 128 (k 8 17 0x23f695654908fa8d9667a2425c892728c9132312e63a9596539765f8bb678cb2fd3f6f8cf28aa19be9169c9c49d96599765e97e919c66f9275158eaf02ae42a512e9b0e34cabd965e83e9f659a6c59a46318bf4997aaf69cec34d335996a5888ba1a99a4ed35d84ee4299a4e91b4d7e49d815657a2f686978a9a643e9f659a1b394bd8eff1766fa4e3c9239c851d2c9ba66730cb2be424ad372be228ca473914a67c9c93b7d1222291da479564889bf194892333ce337d52c3) (br 140 (k 7 14 0x1234ed1f4aeaaa0ab33f0af20c51c0b1a2bc51296a2b291320cafaca8327156166d7294888c290a6e695d96a0fa8111e91585375e9be1519da222bd279c9ec5dcbc7da1cab638af242d71849b1c493c448892f626428aa66a565a6437cbb2d5ae22a91c9c91b5caf127455574ce6e40a1a55a959649d234cc97c4d9ea104fabc9144da64e52f55c9d37d8610d619772744d9ea9) (br 136 (k 8 18 0x9d58d8693a2652b4c698c357d469392e4e4695d97ad70bb0cec334adaa280751a34d2451692bc9e54a4e4bf93b1c6397648ccb2ecbd578fa2427eb1caf52ab2272aa94acb4ad032c4b52ecbd9382ae42a549c8fa4eaf698558e649a5e8baeca4a3ed3242a88a593b2cb31396396b236b8bb2d4e32f6269913bd4a3ec2a1a90889a2e93a1aaf966b23835967585434713c891b1cd34c9612da22d61c4ab345435129107995a7613e69224991ae938a54c894a289793a0625ea55d94679275965a881b2cb323c3caeca32457a49d7e0bb25d3f95a46d744c44ab32767a844346196440a1a7129a8912f89a5791614939876d09f4ae266195757d25a647d2b38c5d95c95c4c61c9d9ea9) (k 7 15 0x24e539564e8ab6f9c6c3055a1a8952452922a2af2794e586d729235d4549c9b37cbcb0cd24354abb2d286ac229e9d9a4ff2466fa9545a485db5cff434914c8a49a5619cb1c61a4e5248952afc4c8d23c92b3fe9225ea0a8a2661a40a9e55a949b8e64093a55899b0b5c8ba2a91abc51d1545eb2bcc9d9649ca4abcff5f855a9659a46d713348e92acbfcbcc9d9ea1))))))))
(br 136
(br 104
(br 88 (br 76 (k 4 6 0x2f2b4d35212db4922a41) (br 84 (k 3 4 0xe314b4523cab) (k 7 19 0x989b48d4845155798a9a8ba2a28ea7a8731536064c63e9fa822965e216769086d11f63a8a479a4921e4a523cb36904b93150d2381a8c7b12e8f21515b488fda462d89696844c4ca36a03453c969296ba0da52a3f4561642a6853662b0c0d2757521bca24614f2448e20e2c311eaf328c34ecd744d3142921145989e51a23ce310a468e2292254b49))) (br 99 (k 7 15 0x1191258511e4d95e4b97e6915e528c22485720c9b2fcaf2ecd29509b528ca2957e539c42ad4aac9d41eccb49d5679038a965249cfd8c8f28117e5395e6d56d52a141e6f2b4ab2948d225690ca54906d619a51952a3434ce35792b48d5626d7699) (br 97 (k 7 19 0x5f996519a461036abc9b27cbb28cd2249278c8c2951464a91671156525594a519529f445964519e494a323c9375a48f38c5934ac6a5aaeca51952a142155e5187f10a39b4cab20c39956bf254a352a242ace352a343887d29559949295b68a468a749d37398439eca3559c6a9) (k 8 15 0xab2464da8c5294655c0c1cc81214a352b4c5294614aa48e14ca5c7f28d56cb1468183d946a569845cd2a52044f945484a352a2519092c4903a4ab28ca848fa529d8349b49f1fd2193a6596af119c2aaa1e5193e91911e659e5213a93b40d130593ead22a8ea972c6d2a429bcfc36d35154c8709e4594643e915b6a650a1b53f4849f8a236936994696138d2913eaf2ee4cac242a76d713e71a6d2a4fd4d2bd2726ccf45552bb))))
(br 84 (br 105 (k 7 17 0x97a56519f59d12f49d3b565294e5124ed2f4e529a4927c88a2aae2dafccf2ac8f2ecb12c8b12cce338c345061b850e328a899794d93a568adb4a48295bebf26ca723cb21486a26c7738d548982257a5395e912d64e49e73190bd2ecbf2d64e49e8a5789b29d8701) (br 111 (k 7 19 0x44d0314ae31275f9361c70d675916155724493db51238c9b8ca0225a8f95c834ab0c1872338d1340c9b5fabc13f61c8d2d4bd1f9bb0e0e361c8d1f4beee89a8e4b94eb3202b10ab61ad4899c661966bb14947c8f44942bd) (k 6 16 0x2ec2527d675556156d25481c35198995758d5d4e5455645dc356d5545dc650121a80a5586225012846197a5a95e4ecf10d6156d554aa90695404a36195e5a89b30d7615e51b0d7ee1))) (br 88 (k 8 17 0x1dd6126d2b0919390d405464357611e55a244dd2f485136155495405be202df226af2edc6c30489c6894e662aa94280af4263390abb4af22d6728912f44d1349121a4a85016fafc274e39ca9210a51cc41969228ebe995919cd142457a29566e3205124e561aa8579ae61a57391324ec9c8fa4f458092125e8fa4298d2490a4ea0de490a5f3986b4c5169214f2b38d4f52d474fd3b4dd2f49cbf9c82cd4f619af392724cc9c97a4f4580891a628fd24994e61a131619ae57ce457a652ac7) (br 94 (k 8 15 0xaaa53274b428cfa98ce498a5a25a7d4c6729fa24711271673f13426e4e7d8c818e9b2ce33552324d1f4b51e4e2157312d4a52bab4945989348c9f45a5bd625b13f52798aba312e364d67a2db512071216324789294913274b6029116da8a72488550f2a5244e24f8ada7e555b559328d338cfa292a55856d4484fb4c27da6659175db5cc780a642251989a4e25c9b2ec4b9767b19c711224da8d9e2d54508333c9327d762d54523d2ea528aa49124ca32526a29b658408cb3b0796c4615dcad231225dc4c4b976b32adaea1) (br 90 (k 7 15 0xa54644fd4b5a45dc9bb2a1b39526624ad3fac94a32e8a8910d3c86b93495434cf44867a24958c9fa282b2aeaae889e16a31938a44332af21b2765859a54c19667163889405a6990a31c549266026744d616321853ccc56130b194ab844090e23ca36793221b31332a0d1495a83271264ca6caf658cb44c2054a67aedaea1) (k 8 19 0x149465b10bb248fea29462b3454552d59849274a355919d8b2c2654965d4446576539e491149465764894e40d152ed66cf149292652490a46762526a2bf05d9c769348b232cf28c8591f5011c4955e569204308e2a58c765c642028cb2ccf559014657679708cb22c4051565a06899c6af051b2dc253accd733cd3448908fe42afc2424693e8aa2596112cb34abc4295e2254f65acd191e42435909797a574946596bb15e1beab2057659b5c599561e50a338e247b3d42095cdd29435aebb2bc25d2128d9659aac2557624671accbb3792e2032b48d56c718e93996388b344b4d324a559264590ab268ea89464559661c5a6c70d32856655b3d2228c55495948b08ef2938e1a8083795e41a5501ac9013c8a32549d2145510b0d4488f28c8511e4a90657c9cfd8ca4586a5))))))
(br 126
(br 144
(k 7 17 0x13ea0cdc8f2ad4acb14a7fafc2958e156a569a641864f92eaf0cf639c6a3348c2388af2ac9229cf2448af29cbb508a70f64baed3248b4414e3ed1f579ec694be7616669d245d9a6d17f919938b32d586c907926489b6b3ab086a5a5612252a3691a12b691a66f9665fa2539988992ecc929542b1)
(br 139
(k 6 14 0x5092267b255915e5394d25d7658a6449d3b4ae464b99e2e4ab54d379ead25c497a66a14debab093753cd7a895158537acc64324d78cac24492a549621816597a5da05612c4b8b5d7339)
(br 137
(k 8 14 0xd2b693fa2a84508623cad238a243fd2d38cab0733ed15524687d4fd6d5154212ebb4cb4425cab2bd4d4fcb3509354bc54d6d4d4fc3c93b3ea5da2b91421569ab245908564a849512d4d5335da65a258d44b98af9ea76244a51a2e327f5327eb9978cf1dc9fd5d47999474cda14fd594f64e34491a7f559586b9a664d26c31906faf4b56b881176a12acaf30c91688d12f4a10919e4851648d255a3690a31ec8d215a25a9be38cab5f97a895885da7e186bb4fca3afa9227d5ed72fc3d8aa1564f9ecfa2ecba22c9551b457331)
(br 143 (br 148 (k 6 13 0x46418f3d5e68a939ae1ae64cf5024eec22ae57a4ecb1493c92ec735e6235d22b92644492aa4972a9) (br 140 (k 6 10 0xc735cb4a463467e9ea673b19661c9c538c596dafd2caf4fd27127659a3335c8abaf2b0aaacb3454331) (k 7 19 0x7fa8419345579522a58625d5b5353f17572d1122312a984b8dee32256126d3e49a7640ca349d86cb29c498b523ca3618919e45e99497c4a5ec713e4d89f6594e63845a8c9b29d86d127657b5d721264fac24db2cd137d4226c4fb44a117b48c490f25927da369042b4caf689666f8815ea2448d8e9995e68ae56331))) (br 140 (k 8 17 0xa514ac3186b30912d4d14c992d30a96197250a62e313b528d79f9554fca5ada9e2833f295862d4bf4fc9cadac5ae4d198cac9db0ea7a8e95ab3331314a5399d861cee96a385065298a733b9f93e34cbb2ccbf30ca913b5cb44c99793b51c689a73199bec2669ba7eaf1a2a8b0e9e2fb39544a8b446891aa19d818ecb2f69657865d5672b90974dd9668a8663230a12fd31344c733c1035523d72448af989a252d755955d4dd42cb91850b2c913455950676284c9344cf998add4d655dc8751d3b958a5ae44092244a7e50b2455972d135c2653134646c77d8a5284d150455a5f3133d7626248ae4d11a29fb258727) (br 148 (k 5 10 0x4094b3d5c9524adc4449a65ca4428f4b2bd9663a4e99cc551) (br 156 (k 5 7 0x579c6b90c732572b1172549624adc55117a4484b57a9db1c95b2d7331) (br 84 (k 0 0 0x0) (k 7 19 0x890af276b144b448124415e58a25a26f97aa10af255a369060d2e2d96a45ac681e2c93ac6a5e84a357c49d67c4ccc4fabd9649d5f4cc9109f1ed5649a6a4d962af17457994a36893b4b52709321d969d962572bd8eb9085276956893250d4430d2225aaf5097e21562c9)))))))))
(br 111
(br 88
(br 128 (k 5 13 0x52d434ed9a5a9765fb8cc34cc2bc91699ae4e53b136d366c5c999872709d23d86274816998f1f) (br 80 (k 7 17 0x42a9a8fa2a334a526c8fa664d94ab32ae425a9ae5d97a47cbb35dc3490166cd2949389215211e662665151c64d8cd1a49b5995721a496a708b326dae5ea2413f7191f216697a990af15ecd26c669266238cbb26e42c9) (br 74 (k 6 11 0x8bb851318e23ec345d1310a9126d9245d232473b1a6caa9a9e993039c8ab205133112345e72585396493355) (k 8 19 0x9d93661a8ae31455bd614dd9a5f9366523cab9092340d159c8d72fd1370d246270a648f227f659c9391e4c9aaa7a2d5152f4a50115c655a171212345dc685ce8851a4451e69a2d46497a4520455b0db4312491c4da5e94b8512755cf51216a6697b3932549149a698d4573a38921b092164830edae34f4ab102228491171636abf61b49273359d4f5159ca246a08ba2b6944d85395348224f39324199428e2b0a72cd2d4bd30c428e2a6a72c97188b26d1e2c29cb34bd4091755a249a2773922aa8aab49324268cd249154846a3369a4f5159ca24b224693a428ace426d854d515a49a4793240c371da471b24bfb6a7a11e559665f927125151545d21b09211e45fa43493269a324e2525034553b9ca24cb31))))
(br 100
(br 68 (k 7 15 0x458d48519689823d9689a07233d87b43926af2269f2267093693a065793ea709f29dc623da681996bd12257871244d22ba5eb513a2268b32d5e5f93ec309c8aec4aa63d93eaf38493b0c919193149c50923534ee2e273234b606ab) (br 145 (k 6 12 0x5a95e619163845930d0d55a3c5793a5a97acb152bf19624496b0d564f97e54a540f63591649b8d035f84f9c49940d7a384bd65890a8acb44d5e2628cabc9138556a1) (br 75 (k 5 9 0x45d2f1314091e94838cc56953529a283d93a5395e9338e7f130a14349589a3f03) (br 166 (k 6 15 0x9a5849b53d2a4cd174e5274851f32cc41431f45d1398e15790952d6636d13345e629cd55494f42872752d333025ad1662ac9334c69249e7230e430d) (k 8 19 0x30d133852ab5244bf2f4af17e5d95ea10714e526a71c286921939534ee2681a3e1c32f54d4730ca247cc32ad474ec639865fcbe6228f194353d10a3884fa1b532af1297a7331de889cbcc32aca4cec4f9569da5f31d793166c63a1c6f0a15f9532f27c5495ec324eabd091f40d1320689a5f31c99334b521c28d354ce347d0312313bb9ec4d9425591f44d3949ca98e334c5d2f9897c5d97e559860af2ad424a96a4916a206bf27ccb509c48f91747e8a96a43610a12aeca9aa7aa4a1481ce6626d12d4cd4598a9212b318fa522562e526423129ccc61b692ae63a4e379765dc508d23f18c939a6639be7644ebea38399c2bb40cd331c66913384f6a7978d34382ed2ab5244bf17ea92bd8649d573f)))))
(br 128 (k 7 13 0x31d372729fb8c2ccc7669ae5d98631d3352c842449990ca430d4a5099a4fe332713334e4e94c342bcac932a538596132a52d4a95d8a5196b56b8b525da6464a528caf34ca966c5c122a52a493cecb0d0d861368cad4c72bcc3658b52cda71f) (br 84 (k 6 10 0x49c91554815450d5049f871ba8a0b0d0a2273fce8b52ecbd3369626ccd4c8bb4fd131872393893a76710c3a89848150673192262829ca5455d13a4a25865a9172acc35d99ae1) (br 112 (k 8 19 0x15389956a110e4f87b24c9f598f222ca10a14f5124aa1aaf2645925c795284694550c8c91a1b035593d21aa4a3293a8576cb246c712344e92389024a8cb434ab2cd134492344c89c648ba27591195849242a2542bf30ca2a428984e8939caccaf2fca78c94546515b086192648accbf29c992beaa29c790b32fd123ca966227cbf17ea528c9326d0344ca7126b350b3417f232ed3344e32272b0a32c335cbf4a942b5) (k 7 17 0x2bcb32d4bb12352b5c29cafa4af2acac2cd0b323c9b28d171c6b091e9329caf21c9f669765589d38d3724e55e249fd857b1921a669511136d6a581564692442bea248b2223f3fb0af45e8faa11424f8a1579465398ecd8c8b0af40fb515e95ecd9ca6424448a057b29))))))
(br 101
(br 80
(br 144 (k 7 18 0x2ac4f89955abc41a86584999ba8a86917398d691ea0a1a856244fa2b61534692655e232bb246af25d7e1cd0d598c4a82af1e556a5126439024f824c9f526c28a924855348a92ea6a65764dc8123d4a294992154d5855e0714694b371cc9d59b345346ab08a5388692946ba4f2f4cad45593b614972cc3493ea1c8d5e21536c9) (k 8 17 0xaf895255f312aaae2792e2611c65f8611e537b10a32bd6f4ce2e9392b27ce38f8bf86d344990e4f956a7a564922a4562f61049535722ad791e54d449315350dac94b0924ad174df32c0c5422c975c95e44c7d0db0899a88a2a67230924b95e52862c0933105671fa4b84263615d54d14d586631f5ca5693ab286d0491a568b92f0e3315450d5064e45d0d0cdb68ca86b52ac9134d1c68a50d2f29aa1c8d2796c04a4ab24ec9945d27455235795922a99525761895851598932aca82a4abc7955b4496a2e868711b4851c25c8e23129a42864d3a5a5868a25485c68de4998931436b22ccbd28b23436924cc579372314568ada9689b53e6327a8b2428c972ee569b851aaf4b979f691891a8e97e3497decb5126a593b24ea7579392f25f1725e434dc4cd1c5790a33e8e4cd5e6719))
(br 100
(k 8 17 0x9d13e3f8f645c908ff2740d3624e89a2a76ab042c9c974f93abd131546eeb2a5e0e3315855118422499b292a86c8536b501ba54bd5159e9d92ebb2cc2166232a322d2a696b23e73312468bb444f90e55a2e9dc85124652710d484f73b4c88baa634a256aaf13e5992e5a9392725adc491a67194082ea9a9ca74b3a769522452c931be72248ba511811e56a3a91948d2b1ecbd9c969464ba8113e3a9365e8972cd6a7198857cc53b4645da968cc5ec24c49745c4bc8d1968ae448c93254999389f26e66398fe48c9526c8fa7e0648c954b84bc5c871779184bc8ea67b1129892e9f57891abc9724703558af5f8972628ca744ba9ab95d84bc0d3308f44abcbb59b8422d2740c7f20c9b23d6a4990a2548910e919122f8ce478c2b0ae53a2757e1122fae53e48cadc9d5613f3340d6611e4f93a892d55ec3)
(br 112
(br 102 (k 6 14 0x6102ec64ca2c9a2691665f9364648f529c4b687152a142c9f4791465794a8107b599615788123cb352a241a4792ccca0c38ca02b33880eabc4bacc65448fa9d15e99) (br 104 (k 7 13 0x186b093f69565191e43cac28caac21cca2392e1ec7f234c755a5e4f94645576990895f8af1cd0325ca355a9498a669584c93661c0d3331caf8f9015664e25e2e132bac563217428e5e991c54d50e46b9) (k 8 16 0x18c4f92e559e47113e55a0449a2a3d9121e4518f2894f95e599d44550d45d4628c811ed2e45d274351f4f9567d0bf5c9564187d3c912555491f4a4a2491c045c836ea1153cae54911689a690d40480c65795a4808fa792250a30240ae451a26c2224d8b02308a33c8e693a0629e09d14c728d2eb92cce2a5092408f23ea02b08b31e4e244a3438ac247d234541eca3918ab959554c5791d62a93a2f392065d23e8bd857242a541f45d13e75379572d7332732715e93a47031cc3d8e630926c722a8baecca559851dc890b6651752e45c91a2f770f649abf891274ad56418f3531722ed672f5291a9901d1f5123884f55c9c93940d335a54591a9a40d1749d19449195989ba576114395ce49aab3198a99498a8a9a94d108ba29ab3a773138828a1c9327c4d8827b9c9e44393e49a5d729d)))
(br 104 (k 8 19 0x73378d340c40a5d7ea518643a8c48d194554549d4ac722a4ba9ab084aa7c8745c3d90ebf11c5129ab0a0c34a5297529190e341a9586af252ac81d662af25ca35b40d6308daaf2e95457a4251a9512408b28c8f2ab13e57a76bb0519c4c322c526da85529565da3430d46639760a28921c8f20c97085948e640afc455235fb1c949c639b0d4acd14a51853515b2aac2bc8c9198c6992e32ac2c4a1c6245b25d0e690be9192e9f276aca067b578518d641b353b26d769929225d4d12ea5a2871a9699a7c93989869d94727cab4bcc3156b0cc62a5152d25e9ba5698c56520ba8e24a92e559e449604a5a093294c564e5154d0baa6cc45192f7f28a98cbd4325a9aa4f010a338ad24cca6465148aa4e99cc62e48d3114a389274c8a5bac5632b9) (br 128 (k 8 18 0x1f45915e59a245356399a3e90a525863228d270de8b5848544a942254a6393e599c4186af2fcb34494a38a74948cf2ac9d28e728c8a5266731fc4f91e4d92655966d311e96a5d12bd27224f5923f4509ea93239ca42524e28fcc45786a49ce2a544ad45354a272b54499a790aa10702ac9362cd5e4ec3da9e4ed4f97c85332ae97c9d4a1372725cb324ea507f91a3e8bb5d7a99098b1e469d95e5da5286a2e2729dc8d194ad1f13ea9a7697c5e6612f99c5c999872b4a50d47eae1469d96b234a44ee47333ed2b2462a7594ee67174351fa589f22c8723c9331c9b11663976992d4ab1334e9334595e2652f6396b2325c4ccbb31156baa964e26254d65a6c5d275d5290ca535371f25e95d868a2c252b6a3ed153118e99a5ea1c8c2bcb591c9e5ab9) (br 144 (k 5 11 0xd3652352f1619dab2b5a4695a4e5254f49e5ec4a9427d5e638e2cd) (br 92 (br 152 (br 87 (k 4 7 0x2ae971124a8fa2489518aac51) (br 164 (k 5 10 0x68499e247127297a9aa1c8d292ae30d6b5556d71a5e09fabaaa714d92da6c7d0d) (k 8 19 0x5854d6249da46931269da2ebd12e9391f49eee8ba469f2469d916c30719371f465274f90e499562722ea86bd5b646619272ee2e9d89db8d4b1cc91c0c4da332713e9d926bb24e91b1cae13e4bd2c7349c919570313e3d94abb2764997ac70ae2c81a3e9395691a2e9d88b4bc97a7cab4ed1716a63c8cafa122e9d986b596538837d4c9f63d1729691a2f6bc4a866254104094717ccd4c86b0c9f50e9a28c7da469321c91e24a1a7cc39cccc63976a6886a46acd3461dad4399945a5ac24f426eae9990e5ec5c8b9872b0a35ec8d0d9c94d58499c8c99c5e5b5f))) (k 7 13 0x50d571af55e4f0d24686ce494a9f49031cc34f58d6d565498aa3f6124e2ce722cd692568f9f715b0c64c098127a4acfbc0c8c28b2b3ee4755436724a54d296c24f44b8f6b48b591ce5338ca04c4ad22eac29ca1a49c9c956529394ac563341)) (k 4 7 0x35caf1574cd15a8a94cd22b61))))))))
(br 151
(br 76
(br 105 (k 6 15 0x18ea99c6668a5336c31908999b19a8d241ae44af4bb2ccc9336324aca42f4b32d6329114e598fa4a922a90a549cc9334e38c92b212c45394a639460aa21dc72131d62d1) (k 8 19 0xd11233eca151ae4b51f6bd1694051923d212073770899c852949d157f8fb206975c8296e7214651749c419273b2c6508e651d2d431a28ca2f2b2a293a3294c4dae5e8d11a27d24220921386928ca8458942b96694b4dc369c25c99b4d0f633a8e4864e2868196c831b52153cfc419272d626a5a5681a5d92bb08faaacd3fc914e501519725295211950b34b923294c4ca55d85193e5dc64b14a57a5a83e99a5caed92e32468985da66ff276a3a668f94281b849fa5281a671364acc5c97a1073b4549fa428acad762666b9ec7f9ae8b52cbb1338ca4296a3f3b598b90fa5cb35c6c7))
(br 66
(k 7 16 0x266b31866b9c66998e6b14e599528b0c32549768a025e99240d62509532b0529fc7340d86549a625cd330d66fb192709a24b89745562539195096654aec449224a80d6679a47963ac24c652c32fcbb68838da23861a344d78087349202791c629d8669a244c5176698670ce5622ccbf1627097e3aa24794654230d522c57aa3)
(br 61
(br 81 (br 156 (k 5 12 0x225627097254a1a8cd24589494cd7254a4d2d40cbd) (br 166 (k 5 11 0x40531162898a170a6268d24528f232a1a385122259a4e92b6912d809c299a9298ae4a9) (br 176 (k 5 9 0x20d7521a2c542899a270d243354270c644c5a25ea332914b5153a31ce3438c759a0646692b9) (br 56 (br 186 (k 4 6 0x226d1404e148449a3f19) (k 7 19 0x15754cb5d54aaa92a9dcc94a3270d744c6925cd94b2af62ce96638a1ab6bda3e63d755752d035452d1a250c86922f4bf17ac740d06464794a4da31d1799e24525314f6ae29294a336ba8aa628aa0d5d53b9933ad8d138519aef1455d4b2af2d1a250c86924b52141a679d)) (k 7 15 0x1123c8da5ea1d210b338cd34386d338e16391f4b5ae274351f699c86ae8b889c65291c2438da52b4521ba90d4f56d4c4969425ea1ca398eb32529d2ea998d1a4a3e96c878a45cd75ec81ddcb2dcd5355d4325247e3290dd7621c289c65291c32129331ce924524b35c97a548876889d908b3274bd486ea5d))))) (k 7 17 0x30c3248d344c32f54e30cee20dae30eb99af1330d3719a689fe61b8eaebb1c68b04b5c2868bb1320d76972428f852cad5b71852ab6c32ce46c70c7c5b3e4394a515867f8b14a627331195d8bb9998e918bb56d867dc9c5d9867199e68c0c465412ccbb549a2d3))
(br 56
(k 8 18 0x35cc725cd320659b3669a2c6998e9392e1dca145927258d335d6cb19fe18f6361aae8991633e064b8a969cac49c7340d864b88b6b8d169bec31e92ab97a8fa067194248ca1226639a634e4645dc69996c31cb6919c64bad8694b5032f4a10c751e4681a667196d1719e438ec48d3338e3e3465a819428b92e9655c486af751fe89dcc53e7290d7c6d27e69a962c4d1384b590a523863289d246b9862d9dca0a52808b190a2b1f0c730d7258a02bd0b52a59e6ba849c9c3039586f3fd3340c66b0c9513e61962d11269694223290a4cb530eaed71a2d319a5c97a5f93eb37d8b11ae63ae4cd454a90c735e92690c35c91a4a96a54cb431d235ca02589529318635d26439dc67c0c549726ba8516a3)
(br 51 (br 81 (k 8 17 0x33cd313a90d5c7720ca4a3e96b5c58972c720290c5c8aa46285032f50e2c566908709a34945551505194a5212490d4a44d2e41a20294e3c81acc9d48443751c280a62908a934496b87122a6639ff6951551282a8d778a1c27f9bd1f4d4c7517621729347d032f6ea5d0d3589a2285c280880a2689344a13869217aa1386323449d2f5199490321cb3525736120298858c04a1385311c6d1a4844ac6d254949405315cd3430c61a0689435628c9335c8b15489540dc339) (k 8 18 0xc338c8a99ebb35cd32ccc70a549aca34e3e33ce350a065e8d738469bfc81c9d13248a12e52b1428fc64d10690317a81cd46f166b147cc710dd424c68aec3b3ed2b22cb22078d21b62344ababefb16c8b4acde9a8d38f9032f51fba98e5d20644d035d890aef364b4a8a5b27ad9356351f7d9214550395d340cf89a56719873f10d9fe1d763991622641aecb34b8e3639a6344b94a607611ae7fa4e43519a48ee2ed7a96a0739)) (br 46 (k 7 14 0x34d2731c97206699c66b16661a2c5e96a549732b186699a26bbec25d72689132e5525eaec5f97640849b5cbb38cbf31c4898ec35c863986b95e96a404892e5520c734a92c31e489244a913eb9688274b52e4d3491229ca7a5496a5ccb45ca2a86c0dc2a3) (br 41 (k 8 14 0x34c54962bb1a6c72cc99a4e2ecc749a3e4a5518197a47ca8c0cbd10dd455cbd4b5762ec7325e7e38d8e698b981d84a4b968193349eb645503958bb25c9f35cb334df74d10d466921aebb2569196671b1d2634cbb45d7a96a073909347d2d6b90e2e58e8b8908d4589a31f232a8a668aa4206a4d032f6ea0e1405865996a894a5190b3afa328ba92b9b0901254d1101619665aa247088968d24a4a62b92a69a18e5e93e6b986b922434d128690d45d72b10b92c521a4a5a81b8458aa672a3) (br 36 (k 8 14 0x31c599ae38d8e69a2c938a9224d1698d75b0b9294b534d8f2b10361916999a651c575dd3759bec499862f5ae16a4fa4ca1525039888c8f2a497a6ba84d1368a940ca12f62a28501344a967966bb08f618b92f4cf718fb56c8b2f566698d333c0fa269f19e2e4bd719a269a1c37a3aae2ec5d97acf34e2e3349f126bb2f4b50ff4997abf1296899a43b0cee67cbb34c969766993c2e549498b950a5b3f2265db36a58c37d9a7576b8b91232957258a4c919dd1f1732d2f58ea3) (br 156 (k 7 18 0x11226b34bd16131d264f9ae61ae435c7730d034490d45d72b117258aa496a06e11c6998b12d4c93847d2a4b943519a4866ac42258666b2444966b92a5262ccd318669cacbb5ea5a81a3c2e4a9498ee2e57a96a062d4a9141584815c96a224b958952931527724694a2b2d40c58952bd518d429ca99592722d337d8a969a06224bd2a490a2e8aac448d263497a96a0643692b9518fd3b) (br 166 (k 8 15 0x20270a62b90d2328eb492a4689623c942405315c8d15493f4b521a4884ab92e4cd8e93a061a270b2490d2489ae468aa438d424ccee81f2d7645c90a2ebbcd896d8d574cd27ad8b934493a06c324ed72ccd37d921574b68cb4540d1595a3c81896b25492a4b95d854972bbcd899b24a92e549ad86899a5c92ebb24ed72ccd37d8d32a55d1925497289cfd0345656384589a27094b1e602891015887968da45d53380a9270a62b92a5463512d64a92549721a266972bb2ccd734df64cd27ad9214550395845642188f2890b17d97647d03a5da44c6be34531a4ae468aa4344b9a4ad254835463f) (k 8 15 0x2ec33d76619664bcfc619c6c7192d340c809c23ba06509152eb1357d175c83364289a48b3486322e4bd94a8c2ee7e2eeae458e3639a68192140575465494a440abea4a2eb9518fc484b358d762267d9c6bbab916226bb2cd2e639a64a60616252952931a71f40c679aea12f6ea48531404a138519232afa92b917b292528ca2a90863a1d63485262a4b52c4b62c4a93b8a92e5422ce065edd546465150d132632a497b353032948430895b4a422e50148490d25194a54761ce850962529e4751c635a246d1128c8d143519218b3285032f75e3248740cee89a3c589192e50350861448b906d194b529512b151d871235)))))))))))
(br 156
(br 71
(k 7 18 0x30cab7099e548b9225012a632949fe202b190cac4adfefb2567da4286d0d471ae6788aae4b16388aaeae19f9522d4891e4a969c8c55d9a6199e63ccc225192e59a2edaf1719f030975d966719ae2d4c9564d76989356491a4ee1638389c3192e59a99)
(br 66 (k 6 15 0x12345d15196624ad2380a7a86ac5190b1808fa8caf458b84951c2a91622247d5e880a1ab1638c770870c653d648384fa44c659a99) (br 61 (k 7 13 0x20491aea57a664ce3286a2eb907724e469584d0d46518689908d38ba1ab125a49aa440662acaf50308ca4e650ca1a8fa4a9bc7193a975c93b5dd270af70b22a8c8c8cc850d6497a0ca37956b92ccbb2f5ae192ff2bd5949c58b5da6071a8a4270c642c6aab08b11a8ea3eae59a99) (br 56 (k 6 18 0x246969f671b1cd71fe939ae2d4d23eb4ccd12b2662dabe9f8b9a3c8e928b85949f919c661ae501234892549909fb5e468bac4a949827c995c953234a517968136c75cc8d191a68a99f175ea06a3) (br 51 (k 6 13 0xb51e4bd2caa9a825f9ae4f90161ae448d175c99ae12964daa4918898ba2a48d175ca1ab140c598b9234b1639525e93e25ca92c5a6102a89c353102909c29f6499a99) (br 46 (k 6 10 0x4351919a63986b91e52105130d7289061c8d175c99ae120228a325c91570aa43846927d725e952465612d52169951625215949f6499a99) (br 41 (k 7 15 0x2f4d7274952d44f9026b891a4d8e61ae438d7279484668d730d728912345d7266b8499889918bd8ba2a15f6ba8f232472b4cc5797a70c5d7286ac461aa5031232cd721234acbb3ecd2b92468a97286ac58e7197a548a92c5a62c2a8d4c70e252116691a7d921c31909d58ae59a99) (br 81 (k 7 19 0x4acc35053312b4cd72b1264a9061956b92565699b845a8405265eb1ccd205722e57144932548524ca6197a66ae48326cb3172895887f95e8aae49570c8c2a545546472906ba4c772f42ad733195861c04d7204a4b853191c644c9c21ae61a246558c850d20258952405551622bd73314659a708af2ed2d6b99f1722a6796303) (k 6 15 0x246b34548910d1f491a6695a5293a1ab96397a484b1698b96696154521624a89c35364dac335123ecd338d034b8d338d2b40e7e31e2b57121649156999b43)))))))))
(k 8 19 0x1c294c4d034ad1f48456d1f689c3230ab5796a599765e9235f9154cd216991f44d9f470478ca5cb0cab1a7473fcee67d5c0f65fc4d1f34d2ba99fe2f4bb679133ed2b485864c53d4cd294b52b4351f48523a38a3c4d354b52b4851f48f0e67094c4d21434a2a271f61a8e4850d47d13678bf30dfea705795f525733122aa2ac559544224d196a2ae10b9989c33d25b3589a020af1d4cd5c9331340652565494a6560fe67cfc67ab74b919411864e99a4c9665cca63e162c328a94c8d1f90b5c80ac24cea2169a2b355121662267315462a38e4317))))))))))
  · exact (br 140
(br 89
(br 172 (k 8 16 0x4ece33ee5f2151c196fb38c6071acfad238eda7ecee5f3f05cced5fab96e63a8e35c19ca36baaea398eadd2c1736d6a8ba1136d384b9b08b755eea284e192a7a63b346b9225a9327097238542df18ebb97ccd37049cbe7a5099d6055724c5eaaec0ab6a19f863aae6bcbd25a5a6e17acd2945752230b84b9a09418897b54c5556dc693755f4a55d5fc0e14c0e84afa6f93136489c25cda4354992b4915a6da5b5fb3f9d8529ab3b27692b36431b) (br 112 (k 8 19 0x96d2d3965cbcc34dc2ee5e32e96334b59c97e61bec31c973367e32d6bb789f98f39446ba5ad2fa5c8c31d299792f919f64bd29d4891a74b94df3e4dd29ca85b6a65c98e94cbcfbc58bea6a9d2e4739dccc4bcbdb1aabb341fd57b9b26a9b3c49b1eee5dd364bc5ecf5ae505254f44f68291a224fe5f77d984a99a978e77727a8726cd7d489fa66abaa76d4f5254b5234473eca9574bd654b42865eaba236dc593d50465ae723446c64b5252a739246aba5f3dc089b9ad674945d4f492a7296a7acd256771b) (br 107 (k 8 19 0x12925e33e7eb19564bd214f4ab9db2d3718ec31515a53f2a6b09aa5c98f6d9784a5169f9bf2f9dcccd327a3559a518c79788f99f394ee96355394bd252733b9993990c8c52e8255d4b64e5e88a462aec9a672f25f532ad23446da2837729631aa72f44523de941445230bd15e5e91a236dd99395055dd482d57ad3cbc97b3d532ad2325eb3c473e4fd534cd37ca8bbcbc97d2ca5c8f164a52d25f3d4e7022972f505532ad23b1963099d9eaa9fa828714b54f5a2d4b92844a198d527e832d4822e93f4392f2f1574dcd6554ba43cf436a960b9286aa6dc6aae48e66cd27a9c92f55ec29fc86771b) (br 157 (k 7 17 0x2bca5285ab21334658cb2ed332dca9668659064bb34cf488b55c9331fc33b7d872f0cd5ca525f95622c7f25c6694b3f6a986355a6fb28e4e4fd4474e52d3f5dd37b594765c8c19d9e5b9765e84996f57659615b53d2aa24b555f682b6a5a9e8b74b9a6912ae99aa466579aab3a6ab02b8afa4ceda42a4296a859a2dc9bcf4abc853625ea5a7ad537c2452e9eb35731b) (k 8 18 0x38d233ec4cd578fa7a9ca4a9085ca8254ce56b919538d8cf23663a1cc39791f4dca99862e5836ac8c4e7724e4d24e712285a7d0cbc9ca7f41b191f4dc6aa4b23141546c661cbd29d4858d7b2f5c45bd7cc325e9f0bd978f66193f5333c4392e63a6f23cf897cfd372db51524b6d4c4bd1f4e6db474a72a2a2a0afabaa5b2f3ed1b0fb54c5eccce397890cbd39494d59194b18f4155e376dc58285c67dcbc9ec6c5d56b46e7e908a99cc8d29c0863a6f2347d472372f16b9193d4bd578da3e51d412e67290db6eecd)))))
(br 82
(br 150 (k 7 17 0x32df693ceca31655a4cf9d87158ea71b093b5c9eb2ccf9dbf44846699ebb24e3633676215892c2beaa2a49c4b4aa2a4e74992a2a7a92350998f3854fd5b3888f6b4794cd546bcf59632cb72ecb92fcd1335f64ecfd6187ec9d3b71cbc27ac1a932747d374cca8cadfa266a9bece397d1c52d9649dc64bd3752e365953b5465711) (br 170 (k 8 13 0x335aab5ccc5d5ab2314fbab0e5dd591c65dcee7e356d219a5dccec72f1634ed4f99d5c25f3b25f6353e664bd6b91d4435acb48ce3979f68f8712a2992b2d599d2c35e469d9768fc4418e5dcbcd89776b0c397977abdd44bd6b38e242165823d965d9f72f55d3248d17039504a75aa6663cbc3fa667ddac7d9c7576a8bf2a6c3151a5aeaac891b1d7ecb2ec4898eabb8e232710e4e94b47d29505334f5ae25eacaa73f2b34110eb1cf64e0f2b55ed574cca92f63f976abe049eec42e5336aac36919e689aabcac3999d828d6e6397671085613559b1b) (br 158 (k 7 15 0x5da67274ecc33844cd3b55daa177334fe5e2bc857e8c78dd9cab99632e3699a3ca9a5e20ca354e3632ca9c6d3f9992761890b546590a5eaa71b4be46d726617e619766b98f274fd337e9274fed6ab830e4eb4ca553978cd5a491a1c70a4e7158e3646d574ee42fb) (br 178 (k 7 13 0xd70bba5acf3b5643ee5e8fa575712a14323614c2255225493754d752778125e4aa46b2222b524497b1d57a899925ea914b4ee5f51a4c9c52caf49cc34dcab1566798665aee761773b9588f31df65ad2f3f6472125e9b9699d99969575104ccaea872555928cccaea912a68219f3b4dd2b48e431b) (br 182 (k 8 15 0x4ed4f45c9d93b51d239383865f6951d2399871cbd5f4ed2358e7e48e434913b4ad1b30b334ff4a1fba50a1d29e792274871a75be4e8d86aac385999779fe94c22aec7a932f446ea12f9dc6d4b45d3f51c6acced246d3b45e43592669593355d7593851a436b3f6461964294238e76aba044872a6926695a46519c6991065f9437d19695b1eaba77599792718665cbc93caca388d44998b93858e0d5615a8d514242a93752b5116f4f216a592663fa84293843f8a34295aa49e79246d1148952223a5d886595e9d9aea16c4519ae61a44a97e9233f493c4488cbea341) (k 7 17 0x5653b30ccf1865c97e5d8af47d8e4ed1f6794148551e2a546599eba89dd0569173594aef4678d56f52a352228f95e509f49093bb0975a0850a7741585214aed4939274a9415a76a3eeb415e9da5682b4a52ac8fba52a24dd33ac9599d897dd5634fd5993e74256b2da95a3ee5430eb2585494a567566765d5631222e49122ce3bad664f85))))))
(br 103
(k 8 15 0x22c46d395aa4263b4ce31215d4a3ca8a947c8f2870224f3d18e5dd2ca33e8872fd214f4a3b685e95b27ac86b1f4a112393d569e9b0719a644ad427ca12b5a64daf42356a4f9366895656b2e4e912561ab4b222b9a925ec8ccb14b4bd2554b8ca597ea9a8e90cae4e1524196a48c9d572568fb4cbb9d86897548c9cfdacb0c4e57a63976284972ecc78d88daa49128559518a330cc76a96ecd0a39592b558ad28d86284ad65855a6f3f31c65c9e46146b731cbb2b4cd156b58db8497aa68ba4e559765e894926bb2ae7632d86157530b72ee5e4e62210682c1aa6a38d855946b5344a93348d926bd30e46d7)
(br 145
(br 112 (k 7 14 0x19621cd745d464592f6317e579865596ac70a327acb9c95a32d814ee4a888c797cfc2e76f2933f19a526ce9ed8e724fe235d24a494ab88a5e146b923ec75bd539cd2c4e6da4293256a76a78a192a5f331756454b4f5965697532e2297c9c5c9429398e5696a31d5627a97af4a3344b92d5af1b) (br 102 (k 7 14 0x1172f42857a6195e5c8b928caf30c852f48d9c93931caf30eeacb146126a35c8a15e98654a7b2f0a94ee724cea2a58af2a48d9fc9448542518cb35ca35c8a15798e61b544992e27c594d8e251925508cb38d722e4d5638e34ed531b) (k 8 17 0x2964ccd64cd427db2cc70cb9f96fa5a663f642af2969993d52d214cd2f156296cb5ca1c908872f4ab519674795f52cbd97b1c97a2290cdec6c30ab2f4ad17b1b4452f6397e31c2e556af6a85ebf56b15a5a9a3114bc55a52449025cb55860fa61b544896a6397f1117a5ac6da630cb911146d6baaaf22c87950d2c2b5795fe442097248dd45096a1a58e5f95a69d722d4ad61cbc7ec842bcc37d85a922b9aacf597271395c8b95fa365e8488975c9274cd5f4b237831568d9ab211f73d6586aad49e95ebd1aa4dafda658caaa932715ebb8fd93d2c99afc2e5fa5699692cf46a9972161cec889338d82ad7a5a9a25cc6c5ab2c5e95325172d59e85cce4c34945c986d53062bb2f1ba58c716b3f52c6aa9e92ccd1b518b516acb18ea330e5e16d5ace52f46e42d7)))
(br 159
(k 8 18 0x46d270d566a423ed7e2fd21318cb2ecaf1fcec938b6d04d59ddac1ae41cedf695a3617f3b6988daa73b7185b6827ea6b3bb595c34d2b46cfb296cb9dddc5c865ced9a709bc8da575f23e197637da66958d54cd2b698d729e368704bae46ba8cc713350946bf24e2e6766bad4ad659532a699b2c65a8ca7153539465496ad77d831e66b1b84d7132b90b9264a928dae935d85f99663976cd0f6b971cbc32d2b24ee39788f9f695a66cb065cbcc77da6695a8c93a6695b4d0f470252d3a38cb5aea74b14b485973b2ec5c8fac1922a9b8cfb93a6e173532ab110bb384b93c90eb392a92a433b57e3625ab92b2e195aac19abb47e6625cbb9583db5c9731ccd1ae66b2e3611f1edaea79726692f1b518b94ad562bdc6b7)
(br 75
(br 180 (k 6 11 0x2fccd1579d97356d538bb2c1ab5752e768f8a99c251d5c90d2e5efb2764fa6e558cd8bb4c90a7a2769eb2cdf2d4c77095f54d3b5c8659772f10669cecab6bc6c8b95ee3) (br 194 (k 7 14 0x15958caf49c6690a4dac28fceca9abe8ba76e117a689465498e5b863c9d225789354d630ab93a568bb8ca35c93d5453749d212beb217b3b2dc9f2969da567dcbd176691f57c49cbdae46c932acfb28dc377) (br 201 (k 6 13 0x65a3e959217dcec2a5a68724e9da6aab57c659a67da4271c5c4ee36959f6519c6b70b77dcbc49d4f2dd574dcbb2f32b47e76af93b484e149e2e28e5f5b) (br 208 (k 6 12 0xaca76b90bb9796eafa768ba42cd22eaf1277da2e9db84297732976354d9645d2b5591f2369354d637d93b24d2b48463bed0616f1b3ed1f45d2b5193b13e63b34af71917152569333b2ada777) (br 215 (k 6 10 0x1592bd632c6abcec445579db0643a2e2ee5f272968d946e114b54d962ac9326e3654d8358df646d2b51917157272bdc64ec872ac9f45da777) (k 8 18 0x12b47d2713993ac66faaf3b2dd5f17358d5365976385472f14b4be4e28dfb1712747d2f45d73658938cd8db2d269591b2dd3646d1f2f68da4d5358df6236cb24d2b18efb4186b9565bc6c97956fb47d174ad4617e37cec8727cab19b176991b4accd2bc2be763790e5593d8bc9dc7770e149e5e386a625f2727b6f55e7647c6985fb4da32b8bf2d4af718df3b2567da1c9ba7c95aac4ae722bcd37ea43172368fa6e959c6b710635d2646cfb4ad472fbbf649388758cdf2dd579db1ec1abe52e2e2ec669c2a39791b52ce33ed354ad1f4dc49da671c5c8d9c75f0bf69a56719f63353d65cec7d9c6b72567dcbeefcb23e938abc9d2b47e762a6fb9794b4ac95bf62e47c8da5624df6718df3b1966fa368726e9f26e9daac9c9277ea43171114ee368f8cd4ee569b9c6b71269da567dcbeefbd))))))
(br 68 (br 187 (k 6 11 0x1634853b38c71cbcfb47c97956a98b99dc6ca98d39d88f61a5e23d968b8ad1a651a86564ed538f92d4852f7d863cbcab54e375b) (br 194 (k 6 14 0x47d2f25ebaa7ab0a9292a5245d29aeccc5253d66c852d0b99dc6c2f4c78db844ed964d946559a68d92f45d1bb388ba378b47896b34e1508a32acd32bcc331df63853b5b63f5b) (br 201 (k 6 14 0x2a71711730d4f4a54765ccc4854b9da3e99bec9d9f72f38c9da5f1b2a609eb2cbf559a6a9c9d379d87b62d3b59d3747e8e97893a42cb2ace38b89dc7c97bed875b) (br 208 (k 6 13 0x4cce3050b2e662b4cb29e764ecb971cbc3f67699a5efb2db1f0bd6b97231dc31b0ad2a461ad4bf284fb97937a996d889399a89eb2cfb38e2e30cbd3ecabb2c61aa6d32c29cb36775b) (br 215 (k 7 13 0x13330c61cbce354c92aca9e9574cdf69b95352e5e8fcec979f76313397a43590cb3ee6688b849dc6c46eb21872f54c9ec5e4e4cd2b2acfb46dc251c61cbec62be8fb2cfb2bcb29aaa9b4c659aa88b0c9caae775b) (k 8 16 0x54d294b5331579dac6a98e15653b58e67170aca2ecb5ad4b1ee664cea6196bf29e772f0d32be7699a3e97bec486b2b39729d890b34b98bb8c2f4b56b98e4ed7231dc31b1c23e99a54c57d972f1c655c5d1bc593b54d2f45d1bb38a5b2d534ac65ceca3276d346e3e11ba7ab2b1a4e9db2ccd13365abcd325ec3186c77dd6c999c64ed4b172b3a76e3978a5ced334bdf62936d4a5654b63e3853b8d87d3349d93797a2e8de2c97a368bd9c659464eda68dc7c4f9465595e619a663beeb7cb2664ed6354c9ecce2e1965aa97334ee5e1a657ced1f4cd2f7d85cc5dc64bcab4ee3625ec328cab34d1b1a68dace6b1a6469f469a3c95a36a113354d3b659464eda68dc7c55e76a9a2e8d8c397beeb7bd)))))) (k 7 14 0x46ca59aabaac2a8a422af2f54d2b45d47b6b34af30c4a565565836193ea9863b8d5330e8e2ecc35cd4b46cfb978ab4ad4b3ee2f2705fe05514e64e3ece354ede15ec360ce3ab8bf22e8fdcc5b95efb998aba229cc9d374cd1f69cec4de66c1926a9a5625ec7cce964d9461e4bf619564cd277d8df31e36e1))))))))
(br 144
(br 145
(br 164 (k 7 18 0x1323ca52a56545a90450e0452c85b38ee638cd6adac32b692d6ca296c9af699a4f6dbeaea24e6b99b7d16260da4b59ece430667a9727be860b62ceb1256e0c7526449e7ebee9ccf57eda312b4db6ea24f8318ecf57c99b2cbc56ce3675955cd5193a62265392a37d2fb89b68d7bad0c14a3c9a269144396e4b1b4993604cd508ff64d334eefb4d18697a872d) (br 148 (k 6 14 0x29581334d73fed22774346efb3d169a19ab0d1fea79fb2d4d49eaf29ace40c15f67a9ac9eb6b4abe7fdd4c089f34cc396ae64b5ff4d) (br 156 (k 7 17 0x4c47fda458d5b57e7acaaf22beb1e3d9d5dd7d656dabaa6a35d5b674c0b3b31a68b1d1d3f2d74b536ca35d2759d3750ee6af15b5cd65a6a7ea1a4c4f59a50dae5b5955954d3166250e4ecb15b4fedacaa9a9aafaa1a573b) (br 76 (k 6 12 0x14b16a4ee3649dfb3d26a979fb5123697cb4c894246a5a2d4a14b5ae143732bd2d7f94f16b3d32b5193e24a18ccdacc13f52f50e4e7f91b9da9bb91433f6a2b2a5b79) (br 188 (k 5 9 0x435654b41827ed2d43b68cb355439a96d616d24d65a79) (br 60 (k 5 7 0xc329aa1ceccb28453d43c9adec0cb43067a86a5a5b72b31) (br 204 (k 5 11 0x32d3358e36afcf5354dd3b12d8da5f4b27ab8aeb47) (k 8 17 0x10d13f4cd474ee9e4ee874d26eadd94182851cccd418c11e94b334de2c4ca46cfd4b8fd5fcf48d15150eda9eacb3125e7ea372d29e9f9faa196d5966219648ad5911967a21a4ea85a5302989969a19a334cb4d5f5354f4a1dc65a0ca40d3d0d1ae6194d7f99b3d29a7ecb430686978a5655fb31b487f92266da59119432a774d3132d4d7b25b457832d3d2b65a629dd341e8a23296b3d0d3a7a7ea18a52846519ad0b069abe8fd9e9435357db8cb535e48cb4ec5095e30d969dd340d240d3d5bb4ae29ecb4162654369a656d3314d7528914d50afa3357d4689eb347d2465a2974d54439a973129bbd25ea69aacdb493b2147f9876f1849eafab6969a6b3527d49242fcb36093a408d53f54225aa534cbf235a225ccd5885ac6c5598658b041969a5365abaa6acb26293bf49aa9ad0f644ee9a2957d96a6a9ef251259))))))))
(br 150
(k 8 19 0x14d2946696a52dc46696a8128e33cc33358109a1a92abea969a294d73fd651834d97a6b8906092ac089552e269a53d4d103695165e346769aea497a8e28f2fc4a6b990c32069a988a3a863edf54a9aa7a12e7d9863e91b46b048124448a543ed9aa1236d129aa5b49a446eee618c32965e55d775c55f7f8c5a6a8e792be1feb0ced47b4a6b7912ba3abe296b0d165e4cd1f4ac999c6a5cbc95d1d5f7fd246698a0fb6189766cbc5e53d66c6e9ec094329623469a7ae29ec6d3330c5996152cbe7613b6b6367da5ec1174c28ca6698b4da291b2dc48b142ce369da667db05ff2905365f1b3edae0f697a94c1122c513d8db3cd37f92b1798da57651a48d3fd2f0a5b08fb1a4ff9eca67699)
(br 125
(br 76 (k 7 12 0x5a9625d96e6097d645a263abc4ed965d98ea50cb34e764f8d38b9292ecd197c9c25d765785da5cb31ed8a15ed1609394954d6997711f2befac8e249aac4b563bfc4bd2e448bb284c732cb73169a5945b9a32f1ed4a25e7fa7652e94a12d67ed7) (br 164 (k 6 10 0x4346199b8324e99a1c9fd7c30cd7658ab275fa4cd6f3b09d31cab436d2334d715e69ceefa2ad434d0a15b92f51a720ea8d266d131cc528582ff3723291a4e88d6898b29) (br 148 (k 6 12 0xcb2764f996bf2dcbb196a6966c311f6199655b1c28a93a047b28a916598ea51855f4a2d2ad24d4ca46b445d424d14fd489a2c511a49cc3658c59d8a6d163ec1) (br 156 (k 7 16 0x161645255657d44a34b70b2ce8cb4bcd731cc3449892053f38ad41fe3da9a8ba4e4fb4c69b0cc744ab4b4a9ac50895698a790d75d9664ec7b5b9865f8550b58a63965159b4db53d5349ddf59ab113bad9694b8cd104b4afb595169a4ed2f9fb445b9566195747dfe32d7350e2e3fe5e26ca72c4ab30e76c1) (br 68 (k 8 16 0x1874d26e4e95661cec92a869ba63171ae61cbc569a25299a608b1304ca494fd4d4659a266df51a3c8cd24b7d24abaed47e9950db4865d84fd2b4c15a8bf30423e4a60b34d750d642969a98ac229aaf25e61b2d3b24a56982a1acf24104a5334c3a6a4a19ab1b0a622d45896a66e74336fa436d26915a60a86b3a9262999259da5e4dd314ad331972f0b16095a929fa86ced35ace6415a60bfcab30e9a9a8cb35cc3978d73362f89) (k 8 13 0x3f48f18a5a99a52a44613449daca65b04248cba6a4a60a84589226085bb0486acab1288cd2c4522c47a334d33451a5954f21a8d91ecb34cd75086199b2f2be43a5e4bd334f69aff26e97a63170d39b8d734dff3bb48565318da1b2f24a97892a7e9eda69a43bfc46e5ea1c5d35c48468cb4ed43594d6f26912f3fd3b30e9a45d2f9892f45c5bcec6892a5a94a930912b5276294a60a84529ae61b2eb24ed2f1424d596499253f67759cc88f98665d14a1ad2a2ceca1cd6f279))))))
(br 105
(br 180 (k 7 12 0x4ea6f3b4a4224d59d9224b99e2c4bb668cd2d4b11edae38d373566317086d2d334ec99a774d56856ccd3747d1e4c5494e53d5d50d1434d6a93345c6acee4aff1668f93b4a5334f5fe1227fced179883d9fa65cedaf1b) (br 155 (k 6 15 0x13f4c41e676b29a2166d5494ad508d523d4345d25344fd57d6419ea3b5542689453f5254c5353c9a49d8d257942891ae9382ce769fa67254f5fe56ccfcca65392768f99b29252142d5265ff49) (br 185 (k 7 13 0x12716b2f33993cec4ec9f93abf333fd2b46c4964e8da3eaf91f8ba5697089568ad4a5025893211257ab46aa642a2c4812644c9b466a24ca18ad730cff3c86695a892644493389c888da565dd64792654950d3423e95ddc4964e8da66871be76af86a8f7274cd1fa39791e5494a5ff3f04b9af3b4cd1b7fa3eb3) (br 190 (k 6 10 0x1856aab6ff1599da871b2b733276a3a9a66cad172b64e4acb928926450e2529a6828d871f2d4a13359e13f1f4cd674b) (br 195 (k 6 10 0xa2c7d577f99b1b4ac9cccc5352945e3e29b1f566ca1ff2747d175788b9a47915a7ea24348fa995091765a934b) (br 200 (k 5 11 0x1a42b4d2d08ad2d712d4a24796644d4f3791337f9ae93a64afa3e499275799729) (br 205 (k 7 14 0x9899b2b4cc494d59dbfc55d75595fe94a9a66c6d170ee579968f8b0ce4695e47fa647fd65295251a4e529117b2a6a92a37724e5290d33b1354932d1f3c8ff2243ce647fa648d9ff795254227b3b51d3545d6b4b) (k 8 19 0xc34c46193b3b9718fa9265d2c52e761ff3b46d2b4b90e47d4e939455268e9a86ad1539525613f50d9495f8b9294d48729d4745f862c2c4ce5290d23ca44496723cac4d11fe99dc9331ff1b4ac4bc5c5168e9494393a669593b8d9fe8bd2f5e8d11b45eb24d51747ef246d32a4a5611b7fa568b9a46ab327919a569facca24719ae8d9fe99526960facca6549e68995278624a6a9a5491aaa49e46bb2a3ea67724946a95a691aa7919a890d5435453febf4924e6ba675ea1276958d78da4e9a94b2965dc6dfe8bad430d3133656185435aab2cedfe3fd4d4a43491294b36368b8a134457996257592b47d50a647f9a44eccbac9e43feb28947c3fd124d5515948d34933891feb09a24c96a4d4f379117579965356d8f94d98ce466ca697a5))))))))
(br 155 (k 7 16 0x163979fe93a0c731fe93dcc2969fb54d12ae9fb3dfe4942feae92cec50b3e4e8bb8c7e9be45dc6ab0cf4edfe8facc7196655d0c315fe63a4e669364a493ced064bec63fd2771cac94a8e8bccc9d95e15f595245251fa2a7a794e56a4ed2b3fd56c3060d6e6b99e5da867196624d6438cb3ac9654f6d2691a266a2435eb2b0a7a999d850acccd38e5f1b) (k 8 16 0xd759e367fa2f3b0df31e4e2867337ca38b92995b2c65a7695ad27fd24b5a86286cb8b9feaf1c65d860d65391868926676244ac92bbc9e43f4adacb32b4a253909db5d279791a996593b45cff5785f68a45eda98ce579272998f927112588d74ccbe92b5173659465d966718a31fe6fb8cb355a5c565693ca92448af3fd8121aa54c94338cb32768bc6d2b3fd56a1058ced76559864c4b326653b0e5e8b8cb4ccc3958a3b2cbb276e3146598a4a7294b35c637ca361cbc9d92956e4e98ccc679564e69a94cac3552933dc65193655986ff0a365a6717a585da533b18697bfc4c667171867fb8ed2bf))))))
(br 134
(br 95 (k 8 17 0x60d153326729070c9676a39573f27699a7e4ed5e272b0aaf3b566530314d3053999a76514aba77334de4aff14b4cd864cdfe4ec9dccc7fce498ab30394cbc98a7e948a5a52acb2c65cec9db0ce197c444de7632cc518b397d93b54c7fd2da671898a76cb262d338e671710e3baee9b8bfd3481dac6aa8cbab0498a76b1aeacb26e63c947fcbe66222979f628596e12e454ad692a52709733b9fc8c67a7e998bc93ab1aa6abb2c32e76a9b8cc31bed314a60c0c64d8333aa86aa22a522297a4b3116365a663fdc6c11c669cfe964bc51d296a91765cc497a8f3f294c17d892aaf3b40d339b8d52ea65b22cf98e5ac441f687a4cbe4727) (br 90 (k 8 15 0x504354c732d4a4e58630daf2f0cf979034cd0e30d624a93b9e8e328ea998697b2e9633d313fda6143472733b12e4f976539af2f7d86199f112873b9bc9ca5a6e272fb4de621aefb38cd352e4e4dcd399c5c97a4e6ba620caa99a6cb40e725644d973392b33d1599bcc6761135966497da46bce49ba969ccc6222766aaf23895a7914aa91af390a34bd3d6a93b9c95ab9a0c6c3fc5caf24ed179cd155da58b14e5a65e4b913b4d945606c339aa8a5ced471af2fa485cd149cdb4a5cecffa0c7c4bdae5c9fe9d9491723cb541634998c44296925ca2298cbe4e4bd1150497cc606264a4aead5052c9e92a0cbe66505111125ccc63723) (br 105 (k 7 15 0xc32cd462352a9395e8912a911e428d8633d663c8cf2cd76a90f22cd529d2841a4a1525392a575438ba3c9291e46b92261aa4a1518ba9dc6fd3d614a84a9463c95a91acb1415a59a55123c84ab0ccb488b333d42d524a9c814d5bcb9dd73586222b254b5c918d95a1529b23655a6299a4692946d73fd6649caf48c8fbfd8e1564dc6cad5d92747d23246ad28d86b1) (br 125 (k 8 16 0x70a4e39972494ad5798646c8da5d6e2468d94ca29c26195ead59b147f95e5cb042ec8f2c65e5c9862c2c530e4a5b9572e636d71035ba4e6b8819269152ca361b545c93a5289d2950e2acf225d5745d462ac7928c7095ea124499274c1354ca1865bcbd751826a98a4e95e5dd2d593b8c30934b96652a1c4c9865c9744e64e14d727915e61a8d5a4a55928c26729709ae9c986a2cbd1746ec215e61ab494a924ca94514a35295e61b067acb0ff9fa8a4a6662674730d29939331972791a36c7) (br 145 (br 80 (k 5 10 0x16671b5452d2f28e92c4ad25cb2c524992e596c52768daa281a4ecf) (br 70 (k 6 12 0x13f5a5334951b11f9fa36a325494b32449294c952a493f50d1bb48c5bd969496674b127a4aaa92a632f18ab1) (k 8 18 0x32d0325c6b9731b18659962548939c29d9ed6d3fc914b851962b3dcd3d53c4196665b8c8f551326295258aaa31ca35b4ff4b9292e7223327fa5ed23d122588b1a495240d7341149569326093a30d4a51962172cb4ed1b19f03207274b9444fd1b40ed2aa8b1304a22a6824ec5ca771b19f030a9aa8a3274b96c629864e870da4191023912589183492655a1874926562650c75696630d03589465493b1729dc6d5152d0349d2e6f0c12e546678a0ae4c514993ab59632cc72749f2c4a9718cb819e49897265a7614a4c93a5895262b5cb923688a4ae13fd3b9f96919541a886b31c5765d4738c65a229dc6e963844f5c298b2ccf81857652a8a62a4b54a190ec114bb5a86cb0a9438f233cc54a9631146e4eab))) (k 7 19 0x41c6c730b74ee36b354c2bd822bcc15dc0c46d2f40ca3ac8acab596a494e57962599525c97615251c6d2547c9b3fd9e628b32ece11762ee36c517659b3e6ea10a12b221ece58c453d27b3b8d89ec9d8627a58b0d1b2dcc12ecc5818709ab294ed434dc6a98a61c9456d965d861b7cbb32dc663a87272be4e622a994516c919dc6c50ca365977173fe9626e9ea7635cc55c9529cc6c65a0725263293fe82ab))))))
(br 136
(br 95
(br 112 (k 6 11 0x419664b94a67aec61957271275095acb1619da6f1725a30e6eafcac638c7a5863a8cb32ad379f8c72d64f23) (br 87 (k 7 14 0x44a62c32ec49986d30896195649a76e304c5452486e3f96a879d8abaf89749d264dd2761c0c9fa962de69ce50352d2d9894f4dd861479ca0731b68fd5ec65b1cb593834ccbb39fcb59dc8c29a9ca534549d3169a4717) (k 8 18 0xb241ced4b12e9893bad8b69598ed348c31e46ab19e98ab648d2b7e92b3f98ee30abb58ce22d3b978ab65c0c2076d55696059aac0d2b3f67e1e4894de5a156e324c9690649cacbb1aa68c0c4ad8e5ab2e4e24ea8a7ea68d1969fc54912b59d832cbb979569892f96a970329657ea6e351c2eccb97a5b3b2073713b31ccf719964b53781c9c9dc5e8aa512340cd6aa94228e34e4eafc8c96acb2b4dd171bf039890345c2ed037e8feab98f27b684c64f2b40eb248d03a79272075724e969fc44a5a54ad67634cbb24e35ced3724a93a6303a2881c8d669b131c1aee4dd314b5259d85444ba591665c0d5356c1fe06ab82f6fcec458e63fb8e5e5654f31496cc6561a63f947674bd3b1dd4f0fd69d1d3791852913752474920c22692bae75790b141a93310812acd167a4698b164ec3)))
(br 150
(br 151 (k 7 12 0xcb37cc13445dd6131ed2cc8c8d554394d146594e6f98e719295dc9c31ccf8d966a18b72ecbd34606112971e4a165a46e1041aed5328cb38da8631e46d7051561948f244a94e11bea93151a224a94e56ac3) (br 81 (k 6 11 0x16729e384d7113312974fb3844cc7072355ca3aa691a9669cfc55a8aa985b9264cd4d23b3931c1c6c6253970a632b) (br 74 (k 6 11 0x63c8d372cce30ab235b95dd6161c0c6bc6c2ee4e9d8b561a634b24e52d86316626be442ee4e3167649d2b61a6383) (br 60 (k 5 14 0x49cc74fd371870346c32ccf29cb52ecc716ac3346f25491229cc331cbb384992a652386734b) (br 165 (k 8 19 0x514b514a994c47091298e24aaae2aeac3290fa4ca637926339262cc8a9aacd394af23867227d531a5320955c6396aa2861d53939869da44939a448af66396ae1112a54c440e5244d175a1714f4ca62c494594af29ce44c087e9f75a2d4c75297b31cb570a62ab83075b292268a2d4a7a6531624a2ca5794e7223314a7091b49d4538652266722515351d5626d9e3f4b5919034ad3961941294c311258652bca7251d33ad439472ac63c8d5330f2253ce114a59ca5391293c5284caac8d34e52349124c4e19c90416a54c9d22618b54e5c2a2a625d) (k 5 9 0x61a8ea7a4f030c381a6f3b0de4295253e52224d14793b34dc62ad8f23246234691ee771b))))))
(br 105
(br 81 (k 5 10 0x2f49b1675453f91a3e8bb5c8bd1491abc4c6969ca564e53135e46c3) (br 88 (k 7 15 0x7912e91a625e96a638a92652234c9c4c5254ae06113318d8b59c88916b39c8aea45d254aeb245c49c7d31a293148e4e9b2624ec9f1134793a3e51539495274c62e6049158d3191abc4c55b27d474ee4e262ab60c875dc4e4f64387b66531b3cee364c49ca631b49e2e1a24daeb394fe46d72624ecbd3f63e958b9a24ad9386ba4e7b19cad3f646c3) (k 8 18 0x49c7d4c4c335c33d3156ce3938d138e468b9454ecadc9e364c52531ab9a8a7198f2724e6ba771b13757e369dc5c4dd5fc698f2bac82d67671c9c4fd319db1e4faee67c6c98c5c57512718a968c8d2bd68a0c9d37112689c72345d1b24e9fa6e49cd78d8c39592b8bd673e117939af1b48d2bc889dc9caf99f1b24f1724e6bc8c93b0f060c767a8e8ba4727246c324692b5eea870e34acd193889344a76192b38e6218e5aa8b2716a48a4eaccec5057a5a98b3124695b0d0e0c72d50f270b593cec6895ac3257311285ac9d3b257311a256b0c662f4912d448b14ad34499208a28fb2716b311452d4c743abcc3278488d2de8faa2c9cacb0c5acc4ba2d4bb1f45aa4424481569765a8ad2d523549a253b0c4daaa95cc4f34b)))
(br 145 (br 151 (k 5 10 0x2db1b52d494e46391a31cb51f49165a072724ae118e51966d70e3938cba96a7d55655a91ac3) (br 165 (k 7 16 0x4fd5b38c2c4b533cf244a520c73c9136d5354a29ecb2ccc581a9257a733105296a35a5caf22d965e8af295a26299f3b0525568731e7292a564e4af98a76a78a3aacb581b0c43a8e4baa65b4b55d431da25a97b559c9539f94d8db845493fa4a825e54955662575753f65327) (br 88 (k 7 12 0x13115f3b26292a44a52cc9fa4e8d966d718e21d3b93a06c327e8d91b6b8b6d264f8314a98aaa22e699ca4bad27652a4e46cb36b89d8d33940c5ec9d864fd1b35d27c1e7c17a5591ac39ca3631c5993650c6dae2bb39263419394b910c335eda5292375) (k 8 19 0x62c9cd730ce12ee4f95661a824e5512532719e65c0c9dcfc94ab69fa6e9cc6f5a53d4151f2253c46e4ee3ba86398a5aaac63b0c56acc63a36e34a863b0d032cc63b8c40ee62a499568c768a9e116c9c9cc771931536368712863b2cc32cce31af1b1c661a5466122515046523624e63b0d4127d568713f40d1b43a349cad48216b274fcc746c38ccf32e4e5bd37b18cf81a7e5ad8e2363687278988d23ec9c6599ee135c8198ec32e88d92a892374f0ab4a50ed10cb4ed1b43b8cd65dc9f18ec30ad6396a953cd9c1a47b235c258cc76183dcfca0c6dae4e6622633940d1bc891b5048dcc446e7ea8b5f06a3)))) (br 90 (k 8 15 0x70d2db1664acbf435f5959eca09b70d9696bace55d0a9225398d8874bd8649e062768dce559207490cba495327a5d14619968ba57512ca7e895a9244d76973110335ca5ceccb9793b8f82966f453f63650d4b594fd9891b45ebb691454c4fd8da06958aeb853b2bc4aebb31a5d7c246365dd4b818c332ca4a73032731b45d1fb98991329ca2e8fb2c4cc6cca2929ca6279264a94d89f97679264a92924d8ac9e663032b254b12bc9331bc288dce5511594e4f331a7ac355048b3c6d16952451aecc4b4a6345159526aaa53ca7233c972cc6ba955341) (br 85 (br 160 (k 6 9 0x4ec5e4f2a4cc46bce5250ac964b6aba7998a772b152a491b52ca2ced5351e7e1e5494e4a92559e524812924a942679e66327) (k 8 19 0x29a566da9cd2ca6a4a1c72746d03a294d59d434c4929454964e8da568bee69616d496623ed2f9a790b124e81a2f4ba289ca4ab2d2f4a13156d61a29fa9faca92d2f9a8d10e4a9624dc5dc9d1b4ad17a5a849c88bd6539a28c4a4abaacaa2a5327287032d6a9c6d17a5e4449d2581a2e33e36958a999ebfad6a1c9d394fd372a71b28ea9cac57c5e97872b6a690e4a91b2456216243c9caf24ea1a56c324e709863f52a51b3c8bd3493a368bd6e9659df48b8a1a074531cfdac92a2456254cd0a7eadc9d2524b032a72b45e97732869b89d96ea9cde4a54d3b59c4c6d69dcde362631b54ce315f4b8bda414f98d2c954ec4dac6367192581898d2d3b95d7ca289da9b4b94a8651a7e29737989534ed4306b6597654d3b33dc6a1d2d0393879264a95e53924e98d2e3624e579774b38e2f55)) (k 8 16 0x12f1455b9665798a872540cac4529626f98a314b16b9a4349246ad2432c9b4c56e519be6b94e35d7635d62791aea92c658d76142bb95aa6a19451433116c4aa969b0c12f49567c9caf718224ad50c6d4312e57b8d66314d5346061be63a4ee3236b3167030d7978822e962bb3789395ee31a25e98b0332839c6d2b54d4314a63a6233e4ee318268977033c92f49c639172dc52cbd771b54d434ac2ddaa6899e63a4e57b8c4c4e15b95e5dc0cb3418c516e57966d5344d74698737)))))))
(br 139
(br 152
(br 147 (k 6 12 0xbf4f59671ccc2b294cf54f4ae8632d26356c6aabec659aa4e46f9ab29aab4c3353d4e596a19394a5aa2f4a132e3723) (k 8 18 0x58d1fb4b4d2b17669ac6fb1c7554dc2b2fb54d434ed2b38ec63ed375d92b4ddbe2149d2345911a4e9aa658cb3556a5ea245e98a69184711e48f91fb3a7a8169ce42ce9eabed39c93956eaa5e5a9153669966a93d565a7397dd5caaa6eb4af26984dd7260e4491a775516d4f502708e260ad673510bd418aec59572e49cab294aaed3aa84e59ac1aceacb4ebe1c76760c34cdad08e341cf49c8f262a525cb364617a5bb34d52ac5a9765eb4c2d57ad730a16ecd28d2fa78c12d67acb7d9592b2a6cec8529a336725caf66f1b172ac8bd0e65555e6fb2ca30af65a76bb196518df28ccb5dda57e2bb69565292b3394f545534b4e6c535968fe445154d65aae8fe1cac87b9cd55a62a6cb27ad53049c97294d34c7a771b918bd47e6f33))
(br 156 (br 145 (k 7 13 0xd367d4b4cd1b0cb5b5a633e3699b5c5f8b52f5ae1f6cd579736304db3cd738cab5e933498934cd5e2bca5b4cfb8fbfc5f99e8d8a346d3365b840b565d56ceb1aa2a9a8e2d4cb3f687272aa9287197e70d554750ece5ed692ab336695547e973b) (br 103 (k 5 8 0x146cb6b9c2b519671afc2d5557fa4e66b4c5ea3f37) (br 96 (k 5 7 0xff196959c6b52aa62afc8fcdc578af6288d6693b47daa33596fb) (br 166 (k 7 13 0x4f52b514555c6556669598abf4dc8d9ae52d5753d7b4ad1b5194f4eee647ec6a9bec28d9a7f95e2b26b9ff554dd1f3d8af1be659aacd0b6a2b5c6a2acd5314bd0f2b10ff3daa48635ca226d3b3fcd72f8ad1fe6b944150f46b9f62f63e650cd5e94e5495a5f93d2b47b7d196569e512d3) (k 8 17 0x2f465aac32dae4ed5e7f885354cb29ca92f59ad315671cdc2bd9a65bec559c634c8e58df6bf0fd28da65aa76276d3aa87eb4d635ce969b8b19a671e2c2f4cb38d9a70dd470a0c47a3f5f2bed24dc34ce3c594f56545386ea3850657da77a237552e74b4dc69aa6ba906af95f69d789da37550fd69d2cab296b54dc2acbd2d5966a8e3668cd2bda769d094b4dc65abe9b8af69a3671da726972662f5378d9c616b3b4ace31c6bf4dc65bed2e6d0cb2b4bd69a6e32df63ed7e52c669fe57a4ed31c7372a68dbec46ce334ed29be4d2e7b))))) (br 146 (k 7 17 0x19a6b9c3434acb4a473b1ae669c33702b4d533e76a9da5a6af8af4edf6332b0967bcab33b9b8d33ee3f4527670854becd333d55a2d5cc6aae28d576359a28dae7082ecfb669af690d5578b13559a6bd349da3e65b3c9b9563ecd52c55ec1a2d2c7da6eaaad3512465a499665592be766bbf4305f632cfb5f8bf3eeaa698d32fc5fd559f27) (br 148 (k 7 16 0x4cc399be4b946515274cd2b5f8d73848d9464b981bdade5dd14a1c9df61c31b13d4bb1a2dc9d33918d769b2c4f55551d4334e4ea594b34ca1a9afba28d348e66af0709fe609aefb2ac66b4e36194a197e97d564e99af4a2c7c95955718cd15e67d148da66ff49da757) (k 8 17 0xb1a46b92973b35ca59a6354ff7d865ade67bf4d591c9c566962feaa69a47331726b8aecec3365efb1699db4cccb725cb1220d751a68763ed3231ae6099e668b4d754f5667642cde3634cbfab8659695ec8d3716a34ed33b55c247699dbf69617b8daea97aae7eae3991552a470ad49197e69c087fad571645138929621e465fae45a96f3fd5b305f669d664e3048948d371c66591260a46bf34e673d2462ae5ae2599246b95667a2aaa5cf53734d23998b8da58956448d726ba76accd5fb51091b5cff334b98d9693f589a5aa234cbf9993b35c69a47339ad3438e6e6994d7d8a1ab650f6b59a58794ed3738cd329a46beef24ecaf161aaabf5929657d7eb925e578d32fe67690fb34c97b8e76b2cde7b45)))))
(br 141
(br 145
(br 80 (k 7 13 0x4ed43296b3de4a1a7699dc497da4589fa6b92d50d37574f2c48d7314cd548d7314d55cd045cad2bc8a92e683552d2bc89735d37a0d346a9fa3f4c113671963793c8b335c651dc6a962e35c85996a2cca5669638944cc42b6ceba8d7a592a5899b25) (br 73 (k 7 16 0x2eb4f27b3f57d2f13da7a7eafa5e1a4b14bd0e4bc66a5c8e2be58a5e873fccf8730e4d9dc698a7b2cd1314d328c51b352f4b866a5e97238d332cae4ecd338cef770cd6593e0e29751956718cd3fda61c2cb334a32ace334d0f6713d4bccd658b9718cb255565898d2b498ad5a7270b52f4d17f94a4d93d294bd4bcb1938b326cab2d5c2669411964c8f651a5d72c7) (br 157 (k 6 12 0xd338c6ba6249d775a537aaa862d3373fe9a5dd3735d43a7cf47e855b2cd32ceee60c5733d976ba4f4b0ab69a06999064599710f6f1ad33599c6234ab35597671ae678a92e522c6a66cd) (br 129 (k 6 12 0xdecd314d527a5dd679884191a8715c637092f9399acb0e12cf3149d96ab18a162912d64e66b4c98855cf52f9399acf) (br 101 (k 7 16 0x994b96aa1cf4949121a4795e4a5ace9eca5225dd3d28d2f1576731d725dc53eef3d31ca34dcc44f457bbaa62ef6f4fe822947928d1a5053d4c65ee109717b5d2167a302aeaaa94a8696df593496961565293e42cf4a332f4bb393327acf6fc3fdde7e504bece54b97b5c5e4b94c4aaca494d06961aaa0ca5894e43047f55ae49cad67a4e65f271664ccc7314b3948f22f4c52ce7225d72cd) (br 94 (k 7 16 0x15b2649b0bc7f136cf27cd71ae4c98ab3177b3a6e5554d494a5cb5297f8d7a7967989292a53993859ca53966b4c31d3659946b518262946132a31fd8e830833358e2c4c13356f4d9334f89951966fb13e679665ab8c9c9c2629525c86b1528527a58a3daeab) (k 7 19 0x304c5989ae54a9a182ff35e73692354117235c8322cfb38cd32ccd631cd73ece33c8cf304d33150e344b93152a304b92cf2252cc75dd6f518c73ece334ca3c18519065ab1c1062d95c4360c7f63aacb334ce3b38b33ece39785492299accc131cb966cb49d)))))))
(br 157
(br 105 (k 8 17 0xff085559323db5c4da6e1fa5adbdab29dae7fa4e26653b5d3749eb249cffcf8ab2d4cbc1a1c68952568d72b49b2a5765a8b5c1a544a83db5d0e498877fa4f6716698a4e55d6749dfe2647b6b8a94cc9935c661e569208ff49cd72792a282b5156d543cf46a9414c5394f5362cc4c94b9c9127b0da6290a4caadae2aeb3da53f4c5fe93ac427e98a9eccac4cb2ecf22cd2d348b344867accd594867a9b454ce721574dc2711c874cd664b9ed52cd) (br 90 (k 7 13 0x35c5297b49d335a6b25cd54356d34b06ad64b9ae85cbf53da58125827e9ab591aab9aacc42a6aaa5d14a7ac27192a5893659533ac85667eb3db545a5ce46a8917e8c52d29fb545d1c4ad3c8aca96569e6f23f4ad37cc554897a7ad52b572564b152e73410bcaa6529c299224b94e6964a8a9264b99e9692e5414e65f2d) (br 85 (k 7 13 0x13f5b94f6ba4f590831b6de7fa4f3d0b3514bb65d2e32cdf438c52ccbb37d4e384bd314d132cbbb38b30995d922836b9254f64f4b296ac9655dcb13567a29f5932ea7d2d6798892ac27ed64a94f68337106304bd18241aa4b90ae3da667a314cf4a8bc96153e538d25345252fd4e6972d) (br 80 (k 6 11 0x5a43156e6b99e598cf44cc467d144bc6bd2ed23355253c2456e59b54adac94b1ae6596699b5573411125e69614d3f6d2b2b334f55541979792e5332259b2d) (br 150 (k 8 19 0x272cd4bc598cc5994e449529cd2c549129889526ed3370bb21ccb2ce5e2ce9bcbce3c192a4d8b9515573f69630489166a92e4999e8549729166a5c4e59a4de5ea58a29faabd2c954bc4ccf4cd4b91c3354a4a94e44a724c859cbc954f49cd2c9cb352e5104c98244a3566718b7254369733d235365b0b729c5ca6d2e650c19790e16649aa5394cd9a4a86bcbcc59c6c192fb3891166999e9ac679ae8725412893ab922cd4b9bc6098a132b729cb93143faeca94b9e4609661672f60c9b1973d2554b3352e83) (k 4 6 0x819c6b70f65baec59b5c2b5c645976cf))))))
(br 127
(br 105 (br 150 (k 5 10 0x10f671765ad2c4c57ab296aa0cf46788f1c4a135c9721d6662976cd) (k 7 19 0x2c4b52ba9399a287254f5334a6e64a4875349a4cc9399b57dc89733d31d59294c539ce8cd4a53349d39c79254a5314e7029316255c975d966690b491b2950531aba142ecc7334859c859ac4b5316636518e5056a5999a1449958c7c57e72aa8aace69a4fd5f5364a28e622d292aaa6927e52bd1434fd4192a4e9988956662a1)) (k 8 18 0x2f428d3d2c4c734527410a3354cd33c6baae62acabb1525c9aeab2ce82a111f9ca8a2af559e8679aa63a4c67a8459c7e82b516a66894b1499678975b8c10fea2946970ca4ce56a12d57628d434cd8e2844f52b1dd46973d8bb334c7418a120d3328d1619a52aeca733cc74984d224b52849ca4a98a5caf92e530c75acf56631c679ae63d2ca9a5267cf536282b2977a6abf4b18eb8acaafd9ca093eb2cf5572d19a55cc1689592e53929a52b34e12ecbd12eab94ad105aa4d6320d2ec52c6a1b056e3049c98a5d8c56097a7099ab7518bb26cd52254e3455610b57272a0a531f0b95290e5dd534c9572d1325ca52bd638a90a942d5c52ad252ccda6a632d1122e66226e4aa10b7418e62c53655af5ae214448a69eb344e65a8f942e12ecbd19ac113120c972d63e96b1c31ca656b1566fb))
(br 151
(br 125 (k 8 18 0x12c8b60c8f20c1b4b54b8fec1a4d3315d5318c5e9325697755d726f2661ec578191f0cda7d4c6b26266e0d33419034c483458974c526b72ee938b9385315dd4f5ba7ca5aeeb3aae60d4f24d2e3346692ee121d4f4c56ea310e62a9c32cbbb852e9fa4e9898216e49946cb529392e59abb09f3d9965d85890a632dc5b98a7b1ac3d90ca72ed46298cb28706c9852d7a659438364d061ecb727ea6294894fe66d70895c88762d77668cd5dcbb315c24f662083614c470cf4beb3) (br 80 (k 7 14 0x6246ad65455946b4b156a9a7e92735d522b698da4cd3c8b9a9e95dd458966d52b6b2256599c63bdd454879dcb52b4d34a6881b2ca737ce3af96699b5573410a95d8cf71839b8cad59cdc9929aa5a8aaa8d729ae1b494d23e70da7122a4b947e832d) (k 8 19 0x20c77177031123195ab324e6b8b0ca460aa4994e696386be2dca9926bb0b770a4f031292a4b962932a31c26bacd2e28ab338e6e054b14994ba8c930b92dd2ecb1ae14c8946acce323929305994e48926428cb3948722cb323146d5c8a39c91249d3297288cd385270b37099a939ae972d8c149ce112653927818b933546973286696e65932b324ec102cebe36ae68a28cb3708a366a4e6ba5cde5a5395042959624d035d89951a5cf228acd081adca3294a92ecb34bb84d749d072d17a8faaaa7a6eb28e11c2791ae6f98a93aa4459c2718ea22ce3aaae6821ae6f98aa9564b918331a2849b2a4cae4658cb2cd7ad70c54de065eb86722e46b973554de7a2e46ba94a0acabbb2ac5a9ee1172608e34549e5ab5)))
(br 148
(k 8 13 0x93cf4951aeaf8cf21c43d7d963b93153d2742945386074b2ae639aea2897a7a4e29e54ece20c999ea5d835b8a9b5c9e90ee15154b60d275586b182629e4872544ba8c70a4ea2aa68d1452b92e28ca92cc7962b359e52cb953c95282ae8974ce9e5557d5368acdafcb450ca29c26bd9d2b4cca1ad74f2631f5b8951c26bcf54ba988726d4f3853152c95afbec5e92a4e9aa54ccf21e4e2f44fa9c4f8f23daecb321c5494e29ca959976cf66855d4daed3)
(br 169 (br 160 (br 85 (k 5 9 0xa3284854f42e5629e946bd15918e5beacf251a7acb24a2c64f0327ab4a732d) (br 103 (k 5 11 0x5a53d15a2b5522c8d2d4b12b48c5aca849eab29cad45653966a62d3) (br 91 (k 5 11 0xb92a5396693135d4f588bdaca7afb2b28d0b9588bdac952a1152b5) (br 61 (k 4 4 0x25cc71a72714eaba4e9f) (k 7 19 0x9749c16acb37cd32cd2e4788e2cd4e63ddc4b98e93e3c31d9a17d635f0737097a5cd1f6baae55cce53a4e9f14e6b93f9398e3f1319392e1734d5c6ee29c95af8a749c974f92c54ad29c849af503ac95c63aae93896a3ed755d274f98c14e32a7b31566ae6ba4e1729729cc749d266f))))) (k 6 11 0x13121503131bca72c4aaabead2fb19a52e62aaa8420ca1256ce2e539669314e545a5cb42a4691e5794e59a2c4b332cbd2a498aadaed3)) (br 103 (k 7 17 0x81a6eab2845e539a58794e59b2d139564792ed9ad30b31e4a12dd9a9e86296ecd28d3dcc86294d4b4f34b12d3c946290cca5a79a58e495a4a4a947750b32dd52cd29651a6266926f21ae6695d5f317122546ba627921d891c220cf4b212554b3496d2d894f4d24c492d2c92dd53db493d21cd738449d376a9377e95a7926ed124a6294a569fa3c9a269ac89ba5aacb85273367341) (k 8 17 0x131554c1cdcd30b3499425ea07411c6819392e4c8a7b317d89cbeeaa4c542263375596717252952cd968bba9e95272548a12d6eaddb5a3854dcfac4a7a625ccf42a5397da5a46b345a6eeb6ac6a28796b89eddf525df324b59ac48a12ac55b14414cd72334d754e0e82b70b95e9268182c972bd40e820aedde62a2a72fb262aaa842f66eab20665865becb5285c232d03558832acb52857a55d5b4fcb2a4a98a06b9aaf77c1d056f590a13ed727094f386962c6ce18ee14a82ccc15c912a12a53925c44952d31f62cd2eb7669314e54b262d3131ab8d12ccbb334d3818b76597b41ac8fb2854b13f2d34c588a92dd9a4e697410cb5cc95c0e8292a6359438a73ec7dadc972d44492e48b4c59cb76690f2d498989727092b4b24a9894b670d1709225cac49b90353672a2a4a32d9d98d65575f))))))))
(br 143
(br 90
(br 152 (k 5 9 0x1aa2e6ae4ae0d3928a1e70a9cb2ea0a574b14b95b0b2f30b67) (br 154 (k 5 8 0x9fbed3348c33e8a48dae7f8c33fecea324660a7eb1145c0a82514ff35e7235e932f) (br 150 (k 5 7 0x9ca82919ff4b247672c67d8a4d84c1a28fb709ff2f) (br 162 (k 5 7 0x6faae97ae469aa43ed2b97895b3e8234cfba3867d2d2f2c67739) (k 7 19 0x91db470cfd0349c9792b4fe9629797384d4d06ce2b6384ffa5a1c5d254a5972a313ba59c2b11fe6b9c32fb28e16a470b5b6dceb2a169b697270d2d912767f9af2fbe852dfea0db4d749c6ba4eb91f6e1ba92f35d277e96d2ce51ae6bb3933252c9da97732969b0cf5de5ea0d8672c2d54a59c29396738676979273868349)))))
(br 105 (k 8 16 0xc33446bc8cff24a132ad314d1284a9c09294b522caa62506ea95022523a5b0d5a6598a50837d33a5b0d52790639ec4e55a68952890ad44952cf48d864b54b0bda5ce491967337f89b4ad6722662314a13fc61966a96ba8c24d5f0f649ced36938a59ab3b27d235789928cdf6b9252a5392f444a46ad0f698912df272fd6189d87e5eab47b28c2ce7292a6459b55feb11122cb32bc941346723ca5215e9b3ed1e48d295049199e7fce4a59367dc95462249dac4538f2c327294abdaa0892853ebd31427d3b44acd960899dac4cb2bc2c51298b0dbecd) (br 125 (br 99 (k 7 16 0x732cc98912608a721c8f0e6a33c96b0a3a3a6b6349d9328e1fd5d5f2d8ad2ccc123d06c30a5b0731618a5b06b3d1e8a7b0f24a96266d4c98a8ab719a3368aa58c14965a9396712b59e9a9490e4cd2c5bb34af932b19cbfc9ca5a58d2d618cd60e62163394b5ff23) (k 8 15 0x9293340daa1fe8926d46cd2f448c9b66b04ad3847f9fa3fca63fd5ac50b32959a6098a4e498ccd4626aa3b18988b9524a9a29fa9cd5d2e384255c2b1b14bd30492982cd4c606b70fd58a96518ad2dd4b254a3628ad495c228d7a608ff4eca314ab73059aaf272514fd4b55e1524c56351cff9ca8cfdab82f4c5538be4f95e3fcee61d9f2bd0ea3a58ada9a529666294d66d1491a6b6329331089568912bd6ee18186aa94c193b0c4f95e6193b27d8757d47266b19339d94b61a4f67246a5e7c93947a5e4481a66a5e0ca3a4661a4f75438c2b5289276a0a8f6113ad16685ee8a98c0cc3a8eabd2c5baaf33978a3d14b5a6a91d8d3155c4c50e9199c4fa5d46cb)) (br 80 (k 6 14 0x9aa5e2b49ba092daf97326eaa19f41a5c0d430a3a996e979ff334ec4bd96af9534bcffa5cac65a5ab31ae5995e28cb39f8b335c7716767998cb315fa4c467b8607231474bcdf54cb781a4667a7737) (br 75 (k 6 14 0x4bd4b7095e98a4f032064dacd2b3fc0ff9cd8d4628d6628ef6272c7b795e4bd250639aeff4c54739136c295ab3a58439ae2bd9acb1aea39f8af4edfa33ce181c8c1a3454c52781a7737) (k 8 18 0x3fcada964db0c50d39a0a6a52e5f032626b9665796e52932628a52dda2cb2972b1fe19aa32b46095acb2cd8e4b4ad5cecebb844a5b976153f1dd736b8cb1319493a7fa1c671469f8ce3f95ed71dd1a35cb91ae2bd1ac332c989c241c0c8e33c4e9fe8719e5719c2bd1268b5c7710eb9a562252b1fe65ab58ebb8ee31cbd2bcc35cc776ba0ca216656a5a7ea7ec711256d9d7718665b5c4e6967ea662ce069fa34b60d566932af31451b0451ab4b10673fc77162d75191628c95334b14d9261dcd761a068332846a1c575dc770fd81a7f4735cde1474b4cc56a5ac74fc61c0cf3231864da6611b3340d3f9193307b44916ad95a4d8df234ed6737))))))
(br 75 (k 6 11 0x97a529bcc4354c59aa7aa08cb24d3d978cb4dd2f98ae4659222fcab32ccf7e843b2d7b33e5f270c534cb31bccf2aefe14f263dcec4e5964de5ee1) (br 155 (k 5 8 0x27cbf30c98a4a9c8b37e99c3f64e708cd989ec92a4e66a6270a3c4f97f2f) (br 147 (k 7 12 0x4a5353353d2a2a493d5265253d49a0b54505296aab4949296ab04a4a76a98cf16ef62c5312a7671733d5a8cb2fd3d99ce4a793f2cf55129505979f5f9414ab06ba8a0b55299e8c558bf416ab954cd5659535f99f2f) (k 8 15 0x4a498a9e9dbf4355499ea6294d3470a7698ce46a8af2f262b1a9e9d87e996979fc47dbd3f2b85c9494f4edfa4f5314a69a385314ee729789c518f6479962627e9ec5319a8f19acb2ba5e3712f9892fa7a764f52517e9e89357cc49ca5ee12d6a5d3c7e8c34e5aab793a5cceece2e451e629dca433d479db576e4c53b33459cf52f2624c55e708c334cbf9d892b549d2e69f67d394f4eca7a7767cb897cc47dacf4f27297b870e671354c45e66270a3ede53ca50cbb7cc53b1969cb85564f52d29f414e4bbacea3a5e9ccc53b25ee12ea60b3572535255dd47272c9a8f3b1969cb86528727297a9e535252e5294be6260d399d9415252f4b52524a9ca5f313073b386ee77)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, false), (135, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, false), (135, false), (130, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, false), (135, false), (130, false), (128, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3.main
