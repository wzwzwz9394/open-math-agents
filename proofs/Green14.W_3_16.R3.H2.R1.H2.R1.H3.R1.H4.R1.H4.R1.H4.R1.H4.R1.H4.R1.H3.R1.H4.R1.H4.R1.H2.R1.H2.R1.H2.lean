import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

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
    ClosedState 115 238 (0x140000800000000000000000000000, 0x1008680008000000000000000000000000) ∧
    ClosedState 115 238 (0x80140000000000000000000000000000, 0x8680008800000000000000000000000) ∧
    ClosedState 115 238 (0x1000140080000000000000000000000000, 0x88680008800000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 142
(br 153
(br 125 (k 7 12 0xc54496736c77529a260a47190eed9c6c589535353db093b4f6624f4afd5d4d9c860db4ab96f5b18a60a9c5bb2e325749e92260963692a73116f4182a4b1f0c5bba5e5b4b697c8c95269acecb494ee2badb27b8f2db5331fb731f67438d3304cb3154e296db68d8f14a21d748a983535bc3c5b597494ee53d2b54d5765d0e36d4e48d533456eff) (br 127 (br 93 (k 4 5 0x18aa75dc36eb75718b37) (k 8 19 0x13565cb722e6dd43b5b1645c870e6b74de56ad8b712b3b90e5396e7325b17558c54d5b63722e5b94e01d175dd37136558d6b70c6a73987326aafcacab36c6f8707321c43959b76f26a4d9575712d282a5a8e2e4370e14613a2ec557d439b8ab26d6e5acabab93c4452d57c96a82cf947172788f947171dc6ecb94f54d2b23f17c388bb15972dd5f50e6e2dc5bb1535438ab26eae5b0e3a5861add37959562ad7729c871535b94f870db4ad536296ea1cdce6670a1494e353b0e4150e256a19244493acd2862e1b649284cdababc609a22acdb6291729d524d860db56e2dc8729d8745f125354f283114b4afcb997156d1ab7371b79b93d17a1c3ca9a729ea9e92a571b)) (br 130 (k 8 14 0xb729d772528dd5d670a51ecc1ae8c1a28b3a8b712a6a2b04b1b48d538cabad7539884eb6c932de831f13b64eae26d5f2af43b3841aa49b276d34390d505314a56f3f0c12449d256a9a8cbb8c9591d4b158d411124ec65975491b5ad2b32cbbaf8609224e9cca35b87f1ad8b2ac7b2cecb36c5caee873714e566dacb8874d95b5dd874dc8aadeaee5d6e4f53169832cafc7acb59506870f2b69e95d8c860c64d39ca532f) (br 136 (k 8 16 0x36c9b5bc5baae7f07f0dd6eb3aae5b19ca32ed1b2821f4d1bb90d584a0d14afa2b5353852c64dd48d4157d6f22bc765d6e56c8cd14dd19e6ed0523b38dd436af1f2eeb3a86558d357d43868a0a46b75dd67a2896adcd34d55757ea657d674354f8dcfc48b26a58a1a74cf3159a314b1335762945f1a491336ee2ed4b14aa9244cb976cda78ab374b12845499e5b941486daa19f45d9ba719a267a941de86cd398629b667aa46ddbc8546c54aded31526d99e52962bb18acd4385194a8ca86855bd4b34c29cb1314922c64a286451e6ce5baa46299e71b35873719a628b731e678af6728a1cece2fa9ea9a7f3715262a1cfa21d9730eb7b1e9faa6b719f37298ae9a666a1cb7688a59dd5d63cc7d9c69d4d4f0f) (br 138 (k 4 6 0x13b1969dcf54f0a653c7c596b343) (br 139 (k 7 12 0x34d4a2e9b65b92657d945766258a82bd0b72a59d399a634cbe585294d95ecb189a6a82a9a332d2322c4d194ac250d2b46d6728eae1b7434ad5e26c7b4ac9bb6e3e182549c64ea7e7316c2754a3d9ba9fb4c60abd970d) (k 8 17 0x48c5ad69586be5a5ba2c4a9304cf37682506471f52c29ebfda48769a8659d57afa472f182908af4ad1f55e8294cfc0cf48ceed35b55f50eae505395089d33cbb65861da5418fcdc645964c5798f97a5754234c62d9c549a6628aba1cdcb798254e96548cfaeadc34cc55489b304a93150a873e8c534c5bd36c590e5be9e4990d62d43c394be3adc196a51b53a629279706762a8767043a945f4e99e71cdca626e5bb2c8fa872d2a643ceda20cfdb9dca5a76659364dc9f8f2876709b69d4d4f0f03454a67982a76445b99e91b2c609aa833763e2475747c43b2cc39b8abcf52919f5d978ab21c86adeaee8c429524dd634a5453ba1a516ba61d7714f3727e3c5394b2ae6e5bd4c43a6e5ba4adb18329d4f346ca56d6b8f96b65d89ced9e1f19)))))))
(br 138
(br 125 (k 7 17 0xd31b66295e1fda7430cda186aa5c6a95e7fab890d0ca95b535252af15273a59635189ea6a96a534b4ac7f0d53fd0da64e637174ec8dacaaba965799624cb69fda74f48c294b1b18afab862d8c62d5d4626ca9315762e441eb6b88a76913a479aa4f73e7f13a6a972a369c7ca7aa6a4a42a5896d855952521a194f50e621a6a1d4cb9356762774f59d5352e530f) (k 8 16 0xa321c82d5c69adc8f95727e0e8da5e4c53b54c88ac298a5b1f3127cab288d0d4987887d9c8713db68bba1a6b570dd8790f1fda6b7a798d55c9daa70f1a682a2250e1e5bd3d21c390546d0f20a5861f4f486f27d2c4abb0e69ac61ab3b52d21277312a6a5ca4989ba316f33d8794353d4b6794f52d31187a1c3d3d978d32ec43f0e55d4c5de3c4bb6c87a7c6d93ea9a1e9dde60e4bd318da9c25b4b4fd2e3755e5192b52da632cc519695a86d37ca3632d4b2c3211535668697943316aeb48c5a5cf438d535667ab2a9aaecfd4f4a52d29e9e959596873187c5c96a768d99e8f889354a92c60a47e22c3))
(br 148
(br 140 (k 7 15 0x3e4d50c1282ace05c92a7b763575429414b8b2b14dd354ab90a9d996c122e68a9ea513a24d8a6aabe9647c53a827d9a33bb79599688d19e598cfe094692b14a7a96bb0f057d2ca5cee1ea1a568296f25d5d2ec32eeacebee3f45) (br 161 (k 6 13 0x27f1f068c7d4f9faae2ed4fa2a730515782cac5da72f92ae9ba824e6961fe431702be96b1c862efb28a9caaeff) (k 8 16 0x17232d3a6099b0f0b91f4d1879f67fa5c9ea1a12629d970fa584ec3e9e958c0aba66c3d2b9d84bc3e3e9686793a8bc3ce34ac959bb0d1a2609724ec167f89162688b12752226f579c92ba5a42127172ba374d5c0adea719ab7b461e494cb4ad374b4b799b0f7c93f1872f27e96c7c53c3e0a2b71b4ed6f53d1f0a5ae8d5c0adf0f7db4c5189b898d3d412835d3e92569d572994b2ba4295f314dd258b8813049153848963494b51f68e9407aafa593f224e625b1729c7d42896c5cd166e5cae8814c4b792881306824f4a0a154f4954b4b55d8b8913054e2dc8168e261e0ee5390e5bc3c43e969cc5df619e6ea83572444bd2615b5ba6fa5a4898c5cd1ab95f0f2928fa6f2d2928da3e958a3452ae968e657e5dfec5)))
(br 143
(br 135 (k 8 16 0x1ba98adc890f6b59b7371dcb6a1c4b53fadac2a9a865867609b791261c9c76514a5c9966aa744db16ba32cd52ca4e9c6629ab5db582bd5c30552b72767713687a79374f4c0aeaa2d04a09aaa4cc64a7d12d4c552b789d1fc4ea94bd354c5ae95350d454f49ed246acc64a1cc5ba8662c944315e21eacd3a094c98931356d633c1aa679cd3e69aa63b34ee3a0e4b9d8c133cd34d8d52949b3d8399a6c1ad6b1e3c3b27d6765a9c54d3748d2db29619895b4954929d362868c9a75b3d83894e9bc58cba326b14e9bb590721ca9cdd4910e4da9e7619a4ba7cb1abb8f4fd6765b445a5619da3238e92525532333ba28adadf3b54d4f55d67a088525d4912ea732e7a162b9354e3989412253d4c64afb) (br 159 (k 7 15 0x146aba8b41187691a73950c5bd5355c9ad168221aa9a8b41b4868c356f516462af53435ba6cd6b5dc870c550eb665b0e6f114b49ba46f919734e9e274b1a08d36186ad25314dda22af49a1c1465936869b71709d2eca9a8ac52c68236e2e58d3b525a307) (k 8 17 0x12b36c41e56b39b74515351996152aec653520eafa298f45cfe28aa34bd8c368fe355460ff4454e4ba6e9f0ec5392f5359c2051153b6c4354ea79f6929a3632c68abb20e8b8d582a6e10543511529ba67ac6a72822998653a4a8c9f688a5ca09a2619a7b78a98c92e889f6b1adc26cafada86af935a995db1c1c65ab66da32b1cde8ad31aa8c8d5839f22bcdb2edfe3fe6e304b116782d84a4dc441da260ac319123d988e57d0491c468b570cb8b8c63b93e0c5346c691bec7d9fe7cdac8cced5b518ff2af671dd1736d5e14e36eaf072c6a1c34f9136ff5d87ccd59728a7dad251e3c51aae9f36ede25d311ecab9b6a19469dc34ab84bbec7bb1946a1c5c514a3c7a2e5dc736dc1da739)))
(br 113
(k 7 14 0x9ca5a90a9608db38fe53bed0d8dcbc2be62c6d2388ac646e0b3714357ac62972b51976ff0c53e50d8dc5c4bd1786a36235432de0a62a6b3f14a67982295252e49ea42a08af3f8c6d53045accb2ae2e2431759df6cd2ce2984b53b3e860fa9795f814b49d15e67af4cb24498a8a45e7aa519667b06324dc274a39b85f3b90e7d14cfb10a14731aec5d8b0f)
(br 158
(br 141 (k 6 13 0xabbfd3f45d0f3ec5a5239baae97a7e55e1e12666c3e2e15753a6292c5df625d3f82b4c618ff53a6e8b96d18244d5d9729d177db1465d6755dfe29e2e9ba7f35) (k 8 19 0x4ed4f2d2a2b4c4bd4f4dd3bb7aeca190750d19a2d8c83a321537dc5d0d414cf3fc69d0c7d8ab36e2f074de73570d328e2e1471783a463ed07a2d2c26ea5a9c69a9295bee0e4acaf7f8a72bc7f28d9306ad5cfe49b4e2f2118a344c34bc58c5e1a82931296b13160f3f06599acbadd1934e2ea08d3334528da4bb2df6928a16886a9a26ec64295aa609a27126c65adc28702b7b4d4e45d253444289b4badea73f83754e92d0c6aa62609ba6dc65121b666996fb5046d9a7172e2a0c946a9a6a74994f0c13ed042f94e38adaa4beca4a8325141a5a7f17292d16283e983411414ba96d1122a09a325678a5c5c52d4f4f14e47d042ad4f2504f69a9218d8afb1a662b45630f))
(br 103
(br 178 (k 8 16 0x294a12f448b1498a22509229d2224897a252c669a964acf94367e55caf98a69cde3626f1b2373f29d3d2121a978ce2770f41ce6a59fe43d2e3fd5b20b37436362375359c635193719cd328c869ff1bd18889270f236ff41d2fca832e6e9dc3cff26ea99fe86c6ef228e9ea7095c45059f8e6a584ed6c39b2c91cec7fd2e1e41d0f43505518a12c49d26cff5db4427ea5ade18ab6cdeaea7c6e228c91b8692b7fa5ec3) (br 188 (k 7 11 0x14f889f282c6c8da1aa1a56ff14e689770713b46d4eae8a9ced1b68a4b0f11b889f33f20a90a2246d2b7f8d329e0e2a49ba5a54c4b9da9c9bd74a1a7650efe3fcf6d111bc0c961e24a6892eb3aaea1a6f0f4ae7f5b) (br 193 (k 6 12 0x95c144de3695a9ea289590c5d9fc3446e57113fd0743c61d4f504c329e0a2929594f1b888cba7f250fa66d04b6a3262a86d129e1e52cbb46d2b7f90f34d4129e0f5b) (br 198 (k 7 16 0x4fd0f27e27d534ad3f3e84729d04829ff4f13625e565254f4ad378db4487a37251378d9b6a721a7fa5ec31234c54b87a369f90f4fd1b21e3917ac52c6ba2dd071ec47d190f46d3fc391921e919fe83b44472994b26e95a32839fe7d21e7fa0e9188e53a0a9e09d284d53e9a30f21e8dbfcf992887d0d4f4bcff25ea79fe82c6d4e1378dc45434652f3fd875b) (br 203 (k 6 14 0x7fa0f5343c9f29e9094edb236a5a1e61acc2261a90cfc4e8a4c3d4b4e4bb4fd1b6882761e7da09053fd69a78973fd1b5384fe6eb79ab0f3e51b21e8dbfe4a46d193fd875b) (br 208 (k 7 15 0x13b0a7cde2295a5e92a1a7fc6c7fa374b13588a1b3f4e49ac8452da2ae919a0a4b0f09fa5a46db49b2dc889fec51ff35465a252d4f4bcff2a71b5389fc452f139abc149cc1cff3e8282c52c637114652f3fd875b) (br 213 (k 7 15 0x13f31426cb762519da93a588ff62b44245a24fcd16293a449f41f4d14e9635d21a889fe87c948d93e6da9cc318a4c53a09ba1a930f46495a36ff163052a63fc1da2414ff2c6ba43d2f3fd1b53865a470f4448d976ff929875b) (k 8 16 0x83a8c7f2ec9bc6c86cfc68a3292c3c4469e27e3edfd4ba091b3fd0f928a1539a2444a12454121f2514c8da9c88b46b69d10f538de4c64a445a26199150525344a71113fd076887d5390f92d6d3a750a329cd183a227f8989235d0f2c0d04adc949ba964d9fe4eb461e9c861a833757d57344a724b0f256ff8d92b46d0f9fb1434c972870f21ea7a9463539452870f6890d3fd86b113a48c8cc3c87aae9ca965dc1c87bfd0568883a369fa1e829f49b3fc87a368ca227fb14b1a0825b3b0f4bcff46d4e17ab9a923559649c3d113fe4a445193fd2f6185e93a43d8b41224b109d2c4a5888b1348bb2249d2c54246d26d119d12e1e43da65193743636a7236979fe237813461f25222979fe86b0edfb5))))))))
(br 98
(br 183
(k 6 14 0x2ae5b94e2dd6721ca7bf94546c8f23a970f4ac88a1f370a76dacea9a57072365792387bfc95a8a3456983cfc46d4d48d45888a783a5e2af1b7f897a76a7574fb3461e256c35acd141e7f65)
(br 188
(k 6 18 0x13548d375d92d69c1d113fd17117344db9ba8228afb5054f61cb7344a755d3716268d967692a470f26a9da4a95a6e8bc6c8daa64961e7c888b460e3e62f3f0af4fcd15960f39)
(br 193
(k 7 12 0xdbaba6e2bd4e68c3c29d4b87a369591b4ae7f113ec4de1e5d9578dbfc4facea9a569fc1c8d83fa4cbd36e1e24d4657c5c55cbb2631b7f9f226e95c6e222ecd3146aba72b4d2e0e054c6d53619a31141e7e574a5a9c9fa86a5c5cd13ee1f65)
(br 198 (k 7 16 0x58d6957497a5b571764ad234be8b4b1f68b9f29ba231b1feb4aae53e36b08a745ccd3466e97a5a91c3c87a0e889773f0c9bfd6198aa697a6e919174dd118d9674dc9b9f70fb49174dc9ba86a6a924c68291a5f0fab91709d3e8d25256124c5b3fce63ed9a57c3e9646d254ad4f43c88cde8a2568bc1d113268b91754c3e5a3454918f21cb73e9a30f4ad2f3e51722e68c1e7f5b) (br 203 (k 7 14 0x4fc46d395da7e41da657d5c5a60e7da2e7f96caba3641d1b45e7e7f1fe83a9657a7e9118f27d67539434fd4b8b8ab26d3b52da27d8c5aac495413e9a253a2e45d9b3713e6d9668bd8459c6caf26e36ce657bfeb70f) (br 208 (k 7 12 0x7dc3d3946c8b9a68da729f8fb87eac8da72879a29321eaba964c5813ee369ca9c3fcfbab93f24d46b4aec83a2e8892f4dd178d84deaf1b2ecaf28d69a5897a9692a6f173024b55241ebaa5a9c5858154e7692bec96a7688b461e41d171a30f9fa735b) (br 213 (k 7 12 0x4dd174e4d31a67f2bc52da27da2f0f22e9bc6c43da28b9873f2227c9f6bb0a70d2a5b461e344a74953f889712af4143c8795f6b0d221e2249b44a9a9e0e6191b4bdf625b0f55e2e55cb4c3d451ccaf2369baedff5b) (br 218 (k 7 13 0x46b04b17d9398b9a2931f246ce643d52a5a72a74fcab88dd5cd32be9641cffa28a0c1cf9495179f8911e44917a5787b5d22227c9b3fd235e95ea91228895f4b22ecd8789fc1d2f46e735b27e9b9074dd2f1b8921a2a0c1d253ecb623c9b24cfe4dcff24d46bb) (br 223 (k 7 17 0x41c8dc5c6f162fb3445193b878916056b8da9c2970f538a7b1a72ab89d23da68d9ac4ed234be1e9c9178d9fc4ee0e9ba5ebb095acf5783ac67f8b09f2839675d6049da6e91d144dd4e7dda47fb1e97a92a1a7691afaa2a6f578793728a4df02479a30fa589babb0f4bc6da570745e5a2ae4394eff43c57e233745e362970746e735b) (br 93 (k 5 11 0xb1aaea590e968a29f5b64bd570715728e3683a4696bfc29e0e7fcdc34537839f33f) (k 8 19 0x12f41c87c5cfb34410ac0a9692828caf28cc4b73e6ba7d14babace5ba4a5325a27cb79db461e61830d4f57e6e4dda31b48c54e4a2a54b68c3e222aeb396f0f7d9390feaba1f411a76b296519a649b44b0857ced4b4b53548e8a55aa6fb8389b95d3e9a27dc3c87a8a43aaf1b7f93f18b98a32b0a824665b0f8bd6c10b8117aa90e651aca54d761e10a54abb0fb190f2bca3ab86770268acb0f34e9628cd3146abe04ad93b4ba29813ec979fea9a2f5b8d91746e7230227c812f5522a4f9aec3c5961e69d2c2a61e519a6a5d1498b024bd174deb71b4e792a7)))))))))))
(k 6 14 0xdb3568235487335a21b685284af53c1c0f6d152d6b83a5ea7c8d1b09f36e0ea789f2ce3641d3753e7f11494f913e4865e91a36a7bec6a99a285a254936ff)))))))))
(br 127
(br 144
(br 91
(k 6 13 0x13b13a539c667d2c7193a67d5c24d9a6798625631a2f87156375bce6218d130ccf2787199e7330cb633ccc4e96a6894e344a74959f0f)
(br 154
(k 8 15 0x11f1a2889469499e71d2c25dc649a969499f57296b788fe1d1741d4720e8b8dc1d9b76f39947278a52f4b526cab20ea32d8cf3315b305318f8d13365247cd136ca34c4c15386893da0a5b1f555314959f1b0fb4ecdb8f9826191f6aa52355074c4c130d4e71abc528a5445b66a99e688a74dc7dd5d331f668c1c9ba4b1131899c1c4bd5d4715d3729c1e1d4cf19a67a9456b543a3547da94344c65a94b111587d08fbed4acd4b496c6d111c86d99a7533c67a94d524b11238b94d956bb)
(br 77 (k 8 18 0x25caf2a6ada469daec5da566da2f3314748edf0f22e4354994a3e25caf43d4e2bd0f498a325d9e2ae9dd4c69504d5304d133d777b23e499076793b5d8bb45c5dccd0fa8e94ab9475d8bb99a1e1473347ccf0d24994aadace599824f9a267aeef79715e2957614abb99891dbe1e4a45bd5e87a9c4bb3c3995e930a58fa6691a0ebbbde244e99e4991f33e3622ea3998b7ccd5e59ca746d1124667c1d775f0b59f6afaed3b48d8755d17062b4a2f3343d925a982266cf6191b4ccbb68853abd0f25db76d) (br 175 (k 5 10 0x96a0e8bb554d1d541444bd1461f76355c972b660c6e3e14ea313a53abe6625d3328d9e8d) (br 168 (br 49 (k 5 10 0x22e8fa1ed51d4a2d052944457a1ebd29625eae22e53a8c679989d29d5e1f6ada5c67d2e1e8d) (br 42 (k 5 8 0x55a3471a7a67d2c67d5c304b5398a3284b92ad9b330d54f5265391171abc325c69e99f0f) (br 35 (k 5 9 0x38ca752ccf12f570869d8b6398cfa58cfb7c3c5296a5594e57cccbb) (br 28 (k 6 13 0x3e96a5094a2d4a24b4d2d51d54114687af5294447da76558cfa593b25eae0ae3b8a31b89e7319e6620c71d6d4929d5e19e94905794461e8d) (k 8 17 0x1316842116a50a94b29143347d529444f52d6a9a46a8a27527a96d04a6a5b2916b1115e51a1ebd276bd95638ccfa5aae38ca7578ab1465295628f4a73156518c351ef6cd186a399a98abe6638d2933e1e19f4b19d572bc66ccca5c3f9e8d13b3ed462d8e62776f579370b6518e7a55be1e0ee6d9cd572be66295115de5c8ba3e45d1f6a8eaa0a522d6222bd7a147a51a34b878a52d4ab06e8394ea355c38e9666abc67a5c33e970f4683c5288a289554b4d23a945a0a522d62228d0f5e8a325d0f296ab8db2ce1e2bc67999172cd47b32c667aae5187319caf64e6687dec87a663ecb351e5d1a1d11f45d0f6a89da08a5948a5888a319caf43d7a2ac67d2ca59cc671564b8cf571c653abc4a482bca230f25636d2b1dce621aae1a49e33ccd1a2b))))) (k 6 12 0x9d9ccaf28c83a4c45d116695a5a98225d9261b8ca7276b18c399aae55db6446371f12587a661ac7b3054650636cf))))))
(br 134
(br 91 (k 7 17 0x1bade278518dc1f06c88a5b8713e5613e7606e27a4ce329d565bd8719e5193d364dc4af6e8b8c63716267e1c47926a4a764f2d8b138cc3344cf33ccc3e96b5725c13a53ca49d937336e9a26693b62d7b26d9f0f14e4f4b147ca7689862751f325112959b03) (k 8 17 0x52d5707b57cccb5a969dc3caba6e53c0c41d1729c4ae0e53a2e73999112046eac4ab1074eb24d55792e47d2923f2d41d232468f94e13e0f335d8bb55c2746d1e485338d534576871769723e9ea5215f4399a76a781867cb499c8c5899e99c945eca7a7acf2987a6c36d2b4ed9355c53a53395782d4f66d956afb186d2d4e60f76355cab5192938e962ac558c1b6a863726c419564de1cb6a876f0a5224736da56194f6304d54d8e355abc34a861e9562ad5e4f1562c49d224e35799c6798216b6d3547a55a8e66133a092db0a936d2c2a49bb4325a92d4529878a51514e5414e9273329c3048965d895455f6daf629c834da571f186104691f6a32981a34184a52d441a4ad130562495174cd1f4e86e982b1538b15d986718998e64ba1f871375daae5192e87d1496b052b6799aa9))
(br 130
(br 141 (k 7 17 0x9713a4994e678b98fa6651d5725ca7af88725d5729f66149bd9f6a759f4a524fbcb9332cf5fc4a6c4b88fa5c4fa9c874d9c425cbba49f76d0a49832d48d394ad9e6e9a2a92665da52142cf0faa4b463eaa93333e567dcd46e8d136cdd9a8b4ae2a4b4a50a83353893b3d) (k 8 18 0x96aecc78eebdccc11ab14a4bb689822dd926ec0c2a68ab187d9369728eae1a2a926d76137575bd8729cb74dcc9ade53877bb96e9b9cc286ee3b90ecbaaeaf1369aaee664d4c325a948a7689aa9b1294d6b66b0a950cd76b14a2d52944821b5e399dd2667c672bd4edb2eeb3cac9a952bb0a768ade071f051e3c3b0ceb7dee6628a6dd5caf136bb07d93f1eb7b6e5d946578764b531bd897ade7328ea7338fa570725a9d95e14e68aa49b5d895d745bdbca91369a8a8ada9aeb4a52576b3472641d47ae8a394f3550cb7b78cf2acdb549cc4ad436e98664abc679a24da6abb99850ca92dcd198a5b331b7292ee071126633d4ea09a216ea738cd533c67b6e5a16e43cccb5919314ed7b234ab2a65e5253124699a9e9b4f467ade530f))
(br 136
(br 141 (k 7 14 0x4a53322ea993b55d495754599a533126367053a2f316299ea391799a535b0a58e65d946c533d2998d54948376cac533d334a6634f17b2a4c5cd55fa38ee2bf474b929146c58bacf2b28a54e6a33cabcc466a5e82514c56485394735315bb1f) (br 129 (k 8 19 0x24b435254130d4b4dd3b45d2b02ae6ea6a2f515bd494d54592a761bb374946edbe5a3756f56e564ad5b55d6645d374ac45c67344c3244a9aba96a2d6e62c50af2a491629264953113a58b24c30ee238ce8baaec534512063628f268cc4be2daa8a869aa9d871573755c336869bc5dba2b661d355d4d4b11bb312ba9acad4b33112588289125ad359d5f4b362859afac5619432dcc5688b2d35b666a5b291375be4aa4a629493129666bb) (br 135 (k 7 13 0xdd51ca39c610d9f4328aab9c61ed9e1a253a9f5ba59695154ba3cc4a09a22b75154e4b374ec5a48d5351226c7b36dba36d9e326aea9627e3c43aba5bdecdb98ccc316a238cc551e4aa08e31524b9c75757662165566baa6a8f31505510b750e9aa0aa33799c5ca38ab36d8b58666ab8dd2ce9e9d93b514ab54d7ba18ab50d3b9bcb4a4853d256e4c58aa893345d47928c53024bd466f29) (br 153 (br 93 (k 5 8 0x1414dcbb8d258e3c96925a3b2ebba0f7b1926694b5308933d522748962a6adb) (br 87 (k 6 11 0x36cc90b129ed629cc647b746e8a76499b070dd57d4bb594b47a2452d5d3351e7b14352531a5ca44d5436e99266952a5) (k 8 17 0x2d4a33348399f2d16e51d2d370ae8b8bd8ecab45c55cacdb3985729c9a98a2390e539ccb70fe1c2930751c8795b1e4ad5f52d2da99b76f13b3593655d5c52ab61e89b8ad6f26f87518c3adf2b5ac8bad61d8b721d37958ee733588d30c9b8a98b8ee7355a766d8dc244b5398ab36c6e10eafcacdbb7aae4320e3b86b4ec7b26cfa334c98ba4a6186f4947d30f7a4dc361f4c3a787d4496a11cb726c3489bad8b7558e45a937349072df0e30d57a5117a58776e96b36cab9bdc48ba8e2de6e3b94ce64f25aa5a6e45c7721d372a7071b91741cb70b78baa66d95b2a70733c6e7310e9a94b3356e1fc389b0b74d8e483e9454e6f711365326ea7a3e83a8c9e45eae5b12952479a5aba54895a0ea3d2c53a0edd256a1a0f2d2debba8f41296c99525badaa1cdce667))) (k 6 12 0x26e4bcb4948a3aee4b9c72b41d574a65aaf24a34f4157d7725d0755e3e9b935555294b54741edebb2b6948cf2826794f0726e95a0e974c4a394e71a52af2ee5b4b)))))
(br 131
(k 0 0 0x0)
(br 150 (k 8 15 0xa2b0e8198f27d362d9434cef63d8a0b14cd558b9d1d534cd4f4ddb64cc4cea2a1b54cd315f70f1766d89ca5ccf4c5aa1766dd458152531a6afa123bdaec919bb03a0c7c545792626ea83474f61e4f51f4ad5e36cab14da8b153d81c5c4cd4730ccf336da51d33af851d17ac96ab1234a0a62c92f58a505895f48d2f5531b15736c53a6ebb1b6af40e3e16ba6aee6ecdd4f3ed3d8b83e92f539f7490ab4ed8aa8cdc7d9373d8786ea46c52466e9c4246c5a4aaa8fa35358da8729) (br 152 (k 8 17 0x29aa2a7ad15040e29d534dd14a609a26498ea231a29ebad138ccf3746ee251a274913049740cc93456e13625956a70af28eba9e9f41f49dae982d162c3d434d440caf8788525db75744f55d67535ad9354f70703ab89ba87032af5d99c5c5753d5154181c7c4e86728c976e829d0a58976519225693b5d2b64395b40e2e3254f3d1665893a51b758a2ba4e9bac5388972ba52dbac56251a276b3d554b48cfb9ac6c94a66354a3129aea9b4918a679c65268e99af4a195156e8e51e66af18a5352399a824dd2f94c0e1e9c96d5749ba82b4abb034e42dab12f6e23ee9a6acce3e2ab515a4949c65e95ea3ad30f4e62e4d559504c3b2e4d6ce61d2f1f18abb33c62a769aca4c3cce3725) (br 154 (k 6 10 0x1234f6063752399c5c5d95e81c7c56e96919ba5867a33e568f95b595f71b1695d8679bb872de663745bc8e0619ea117a94dc491b449ea0654e3ea3d06360db8f95662a530346e2f25) (br 156 (k 6 12 0x576a25ba871f16246a82649aa6e894ab67d8d551d8c359366dc0c4d952bb17a6aa77338fc9440d57a89574cd034f68624703374b4abe4b172661bb2919f6d4d91f2353311aa09c6be505592f5531b) (br 158 (k 8 17 0x2dcc52cea395b54cadd0d3351ca3ead362c54d324d5359493d956324cd355f654c9b315b70f0bbb18db81891ddcb74de671f0ad9b67126cb73161ec9aeaaec5c3161e8f856d6f0f47edeb18356b1a06c5ad9b655c3d1fab90f08933cdd87b1462c8e9618b0f47e8a43c81d5d1f23f454d90f47c2de1e4b95e8fdbc5ba065192e57a3f6321f57cb91f5152558d23a1ca414e24481cbb1329324aca8a48ac56d2f58b1b) (br 160 (k 7 15 0x1469bd94a1a4703514162b7316922dcc59bc3cae853aed5726cb740e8b1f1ba30b5d6957555545628c5cb8b15f712574dd388aeaeac55551b1b0c0a075b19f1f65c771878fa5d2945c36b3e249468f96b478d8539625d9b4a69ba66da4a3a885895267aec2a5233763e94c0d1ba28cf2c4629c694963490b3c0abc94c0e1f25) (br 162 (k 7 13 0x4ac5794653e4626cb77dc7c27cb15b9294b90e9b8cad4475143b88eb7d1a34d171a8962bd16ad51525ed245797681ca63f2513a28e4bd457a409a2564655ba5ed45626a9493eca49f69b1baa6d46530f30e8fa6662acea3891b16531b) (k 8 17 0x4cd552d468cac9d8dd133aea6cae9c46894e7dadc376bac516e1baa52e6a262d5462d36921ba66d25332b4599bb5d0a7a4aaf4d5569e2aac55346298cbaaaaa6b2e8d292819a19dade6f0f50ca89515353b5be52136b753d3799951524bd246acac4e32b6cf53c50e92acd1c31aa62ae063ed4f50cee2c5035b8a499f8743a8f331512ad7a2ae07372924de06578813185899b4940cab1ecfb468af40d234cd364dd6f2987c944dc19aafa5a6f4399aae246c50d655a35972dcada6e52d734dca7a6d0e0638d474a45455d6295d48e530392c5c9b95d524d15c4bd2c4d59993728c576e25e8692e4752f69a6accea2151ad9773794c7ca39479d8a71dd47999474cc60b02b09925891f3eebabaaaa2c64ac524aaaa92710b1585811f75d5d58aaa9474ed5592a36531b)))))))))))))
(br 102
(br 134
(br 84 (k 5 8 0x81304d11256792d45cb352dc6204a54ec44204c12cdc6204dd2cd3a2fa81495491d59f41) (br 91 (k 6 16 0xcb0d24888f9613ab754741c9740992ac8c99e8972ce524cd1752a74648c352c544ea7a1f53334517948ea1f52545d9288a4c4952b26d3a256815694acf) (br 105 (k 7 13 0xd112948a42509a2346b2a514a489727522a3454f1814b4735994a044a4dd49822aca9d2859e1029d33cea61d0425e6e41a9233d2545c894cd1f12e935093330d17528ad25ca3284935c922d51a28b93e4cca1295256791f4998711) (br 77 (k 7 12 0x2eca09a22bd5cbda3e356a2871869714599a36958b98fd1c6094a618ae1b88fa4abb1fd0e4bb3c4e9251f59232515564cf2e8ea33e5252c3c579964994a43d3f50e5250cb915ecb4ae669e8cb8fc5c1116e9065ca86c92ac3da94d599a2f07) (br 168 (k 6 12 0x294755048bb551119e6188f926a11b489245aa3a861a4455a862218651137574de8b9a2a13754a7f0fe0fea1224a52e5aaac8eaa0852a862255) (k 8 19 0x2948a9c699aac5b3169d95e999ec506b2beaca52a2299a9f2b32ca09418ba0e30e7645e9e55c49d1d0745c972ae1de8e4ba0e8b9ff125c4a4d95592c2b8b54b29ab411454ec46da41d4745c61a5ca7a3e2766eaba8e2668aaad8b1ad6b4ae2e45cd1838d130d2e7f008af43d0751d1725c2eccb4ee6e1deaea3a0e4ae2e4b9fc1e654caca55919268d94511754122e619a2a52e290a82d51224ea53110e9331a299d5c49d1d0745c68986971026789124c971ed925047b888976a8d1529867f158b32bc931a261a5c50912204cf2953a43d17498d130d2e7f1c89327c61a5c6aa22a08c3a48bb2f8b32bdba4a489929967f238b09a3595c4b0ab23a9a3652c2288c2b8a42d512e3aa7b4114a3ac44ab43))))))
(br 136
(br 167
(k 8 19 0xaf40d1b153969234ecccabaee4393e4ad335bb148daec81b469fa56a984f90246a76959975e56f55c0ca5a573362899b16362cb335352d4d65271856b1577372de8dd1ca59764ec9b0ae9baee66146bda873f52c3e8b661cce563156d51d2b18b3757ca3a6e36cf1455bd7648cdd32caf2ee7e3752399941376371f05562a3e27ebdaa6b730ebba1d6751d3750e66274e32964d956c51c71516e62ca454d6e21ece9b94e4a1bab70b655b146ea6ca915e99d0c62a5271cdcfa11a4090a5496ec568c3c9baa68d898aad2554d1b8aaa218b3f2bd2d26f0f46e52a3862a870f5451b71a3f17)
(br 157
(k 7 15 0xa4ccd1b48c5151bb391bb9ac2ad91b9892995cfd5750c454a2ac33f4cd1b3b8bb2473346d2b4391ba387f45491ccd6f1f28aa8aae96a961c6c3506363152981cdc5e4aea6ea2c7e828a898adc8751e6668c3c2f662d4e669b9a307)
(br 162
(k 7 15 0xa54eccd2946d232ec52856d871b5445bccd8a48d1b7189d1c4c9295773712998a86918c39bd5c4de66ab95f68d730d33158699abf378db3c919339ba4b4705ba8eb38f7314dd439989d3152992835ac0d9d8598db5894968268c3c24a61d6d8b50d335ec9b98699c6cbb6792915b4125325344c34b941345339183c993655dd5331a3c992a8a52c33454b1f14a0a39147c68da45ecb6661365dc7ebb07)
(br 182
(k 8 15 0x33d4738d8668890e3cb2d241b89eabd4c4c5215decb679982af65b3cce4649499a4a91a36c52ee073725a38d7f59d5b50c96cde664c521525153e9314b6ba5054b50d33103398c538d3e65cdd53928494a259b15a30f12148d5671aa654ca689d316a73321e3f92e51aaee32829ac6e6248ca8a826e94365042aacb7b293e91b1499a42969464ba36e39ba4b170a9b4e829289ba826ea466b5ecaf9ba91b2cbb26e665ecb4a4671b2cbb8a865937331f55d2a7258793751cafa8ea9a6f418dc7c1acbb274b3aacbda07614dc8f98b53998a9ccc55aa71547e2e12d5593ec52eda307)
(br 187 (k 7 12 0x5354199a072b48cc8aea346fa6eca441e2e61c5495a0f5d0cf2ee6e83cb44cd032ee6e8b8a987c94a0a9ab59a2ae98616e62c3c344c587d2d23948c54a55b51d0747cbba98cb2ed0343d4b0cb5d666afd352d9b85197657ccd5752c62c3dc731) (br 192 (k 7 15 0x2833f43c55ca343e82a9c6c8f9c694d759d0cb586cb8528ea095faedd54d08db299e49a8e719772d087a075b6293a5da3e7195d94c945956950e2e92c5430d4145cd195a1e4b5515d54d345419b91543e4a45d233460f59) (br 197 (k 7 16 0x48d2d22e41cac96c1c9999e5da1e8d8c53e65b3704ea2aa9cccc540cd34a4e346e2e2cb335d53552c99c6d2d9b937189b2abb334563e2f6a1b1333117a0d5cd169569266a5a875d4b4c3c561e0e37f4de0f31) (br 202 (k 5 8 0x46c71a3692c5c92a870f0a1b293392a5a504f94391b19e5bcb587372668b9a307) (br 207 (k 7 14 0x45d0f22f2504fcb52562848b165250d5f719255dcdc9bc1c8391b4dce347e2e15f17c38cb56ed6374cb14787a972938d1b54c50d5fb2ae2baa5b379983ed6ccb3755322f1b2d2baa9b37a08499769497c11a4793aab27d8a94a3e5dcdc49976a6a5acb6889f28e99a3f53336a5977375064b31) (br 212 (k 7 15 0x12322eababf2b33d0f1a3071a2a0b1abeaeaa6987372deafa6f25286b09254b682506964b69a13345ecb3f4553549438d37b2b0a92a6b4124a9ad4ccba6b4d439413456b20f532831b4a53623e5dd4d2921ee35788db152938ccf2371f4dd8731) (br 217 (k 8 17 0x1333454195cfd1743c3461f4921eafa2f252ca68a2e46d86be8c557e5a92cdc4de668bc1ca3a3e6585593ec533d1f9b84b94a8d1ee525752d454bb71a361c53732c3899717494a0a4a999845693e7d252d1438a6a751523e49976679c68aa7c96e2421c4515e664dd2968d94b0a6f4122ef91b88da6f411f31723e5da52d1283252596138d1b41cb3aff371a65ba6a872f8dd32c28f0f6451a2b8f691ca468a668bc6d3647ca5ca4ab11762a3f3722f1b2668db8d8731) (k 7 15 0x8dad3654b51549491a3698a5241e5a8aa4b5925a929335055d22f1b4952998ef445e5645e4a838a8cdd075251553487a9b2519e3f8731fcbb6286ea95a632d6e1fd03454919acc50fc710264aba314bba99c6948a928493294bdacabc52d1b50d2b1439bccd2951c8da5b172371f6292d5a47f47e2a4dc9bc6d9e4dd1f718a1a8ea6a5a9292965c489535150e6ec512b65d439ba36cf15e8db8eb2c3))))))))))))
(br 131 (k 8 17 0x25e4e9131f19255aec358f65d8bd308bb1493d228fa535655c5237d8b0a6ecf12f2b6ca2bd1fa6a74bbb685e984d51f6ee1ab535c4a5a5b4d48e63332caaca5e2bea654ec69da622ad2d52c47ea731155a9cecde4b4cf4ec8d2a6c929487a5a2eb548a4b53b23460a42c9354c20ad6a91b1f1029a9562ed4a46a84285aa5b91b2d07f2acbb2754a4ed3546abdf62accf0ab7db549f234fb151aa5c850b249f294b6a42988ead52da6eaac8187eb98a899a3ea3c8551242a8cf490aa250ce5590e25ca6f314e98b1726a5db455d04d97244c7c968a58faecc57d89ea5a9ca631f3162ef9) (br 129 (br 138 (k 7 14 0x48c81564abcd44d50e3b89da62611f56757d5747d6f3329eca957c3af23392f43957267674c63e5b9bc54577a6ab294929564ee3256757d1f5bc949492fab93f1fd57438bb9ba64a1c778f8999d47f47d6ec32524a52f4d533a18f9305516047cd667a197515a63e1728db25294d66317) (br 124 (k 6 11 0x28cd6959964d9614f5314a51744c7c4c56353e3e3785cca51b8ba4c2de3ea894115f1794a743e8ab26f294f62e46d8647d4f48e6ac525a94a46bb) (k 8 19 0xf2d54cc34c9f2a49b32e469f9ba4e8d544c7c48d1b649aabb3144fd238ba1e8d94b46d434fd2f24a8fc5c91cdec647c47d37b1b4c9bab2c56257b50f3e43d2f23e979239bd8f2a46d1f6bcb353523c5917322a8a832530d59c0892a6f1718a69a6f0f2471fbb89bc3d2546d439d8abc8d1b4bc507130fa2ca4b1a9e5458a5da6645d3f47d3b5165335046d123fcd5418f9764d55962816c6b46c51d6d91494cb2e6aa2accb9ba83170cb2ee6e64a831f2824cc8dd6d252e4cb8b9574cd419bc8ca091a4f8236b68fa4d6e448a56992f08247a347562c3e53310893763e6297647d2346c56e6e8fc5e532d))) (br 135 (br 148 (k 8 16 0xcf27447d262b59e32d894ed040da7d49a2a4ed3c24ccfa4a6f3308d50526679724ec945d5334999696c5cd10a54e857c5c874999e172488862455a4ba4c9d33cd15b8599065b4eccb16e4493e528e63392e57a6cc64eccb0ccf915e52a6cfe32cab4ec57a3e448ea679269b46dec4dca489a6ea6f4f1235d147413e857a0469224919289f02f96cafadcc44d09f2be62dd15f254de2e0e69f2745ba8c6093aab68b14499aa4bc694e972469314de660934bd97312e5378b93111a919289d2fa1a47faa91aa52dda2d3) (k 8 16 0x33d4529a9ea8b1f1414ee3efb1f69ba86a2b8ca09c67d143535c6a3c5cd119e4cca4ab2a0d0cb8a92c0a82a919eb75e823e9d2269b69524719636793b4146899a6d49282a4d0ca4a828fadd922674323ed36ac9450dc68f9a26789b34cb70832a5c6998d55063e9d282b89938d0a97199e8fa264b311c67da2e688d0b3cbcb8c4d224a09ab3d92cb419f1f4b4688f349a0ae2c52ca3d92fa196e5c5490a9d364b2129f614c51a4c56124a21e668bb4c92aae7da668bd0daa2dc21c772de6690a62fb2427d8d598c5d4b15282a39415363e90858ccf90aab419e85947d4c63e9ed065a8a93d19e62829ab63fd054d8fa9f31ae84d96e54c7c96a4315315f625e91a5b152629bb162ef9)) (br 138 (k 8 19 0xfb5160561204578fec12441fda6612469694f46cd395a868fc5c29f3f95a7667a364fd1b8fb0c266875786a94b570fe8750891a1d9626a64ccd1b3b91b4b83fd5d512af4d2ae95e0caddf4a6d94abb0eb3d7c39982add4c60b172313f4ae9ab2abe3055ba9e04c3982ada477710e5bcec55c7725d972de6b318f91f05795e7f571768d857a37331b4912c27f9fa1c388bea4996772de9e2367715164a6a52a8461b2c52b0e584a9a7f31ad97b5a44e27ed51739fa57613f8b960c7d43a38d52e4356aea32a74b0a151cfc9f9cc134935192d2857d9f9fc24d56a9972af0a14b4cb6aaa65cb4c49a5a50c6e2efb) (k 6 11 0x165b6c84a7a63291635189b32e7f1f1a6a59314e636c525a17ae38b8505539f9a69cc949ca5a92c6e3e47c8d26cd357c99976af9a6a2cbc2837db6aa68d8b954e3e25cb1aeea346dc7174ee42fb)))))))
(br 97
(br 129
(br 143 (br 162 (k 6 10 0x870fe53a5c892941fc89316b634eb3d6f765b0874d53755eb6d59ac56c496b75f4fe6e4a6ae4655fb3c6cab8b7466eeb391262cac2a4b54b9ba5794e29512cb) (k 8 18 0x1735759ca512f8d996a72562da36771532e4a5adc5c1aea64d9961ad6147a565c90532519506525052d8d8c51a66b6f43b12c3fb2cada679b46e6f310cb5390e3ba2f9f16b53b2eb3aae8b865aaf532e497c6c8cca4a887625996cda373798e545352fabace2a49b4391b3b95b8b96b464a934c4b9023f91e9ba525cb2c50573949729b4ac94c6e638b0cb5394daba2e14e0f89e4b95257e34a7ad67f18aa326e8d9735724b6998e0412ca5adad665a5654ca695b292e53798ddc5c93f23ca5ad957b588755e362a65b32c9b23cb91973746e636d0b54b8a73f94f1ff76d58a72e44a742c5aea2ba926b1363bad85ba6c962e44dd125885714b753fa9262d6c3fb1e6b2d852a246b1524796a4d95e7f2a69ba1a94a9d9655d872dca730e6bb58a7aae4b16dbb54c3b2be9b56e3763)) (br 139 (br 167 (k 5 9 0x11b05b3fcdeb69e937a8b14236579735b92a7ab10b15451192a6a544d34d66315) (br 177 (k 5 8 0xad13794aa213f37adb144c5194de52a71379495146d2992ac44fe6315) (k 8 19 0x314ab064d4535ad9acab933b3a6c53a2acb2ce9bc6c14e55cdd1b629254f562466665355b0cb9ba633f9493d4962b59056cc6529993f3e494a3646e6f316292558a2bbd1314cd2fbd91565a6e8da97b308f32cab46c32eaaa0aff299891b5664a4cca79b8ab52cc58cea446e7a94a668ae7c11998a969bd6d8a4bd5f55cfe0cb46e6329539255892918b19999318ae547c97359cb4d4c88a53334be624ce6e8ce2c94847a6d7b46d4b2ad8a4953d58896cc52557e2b8114d574b92b66252cab6295b4dd624a44b54e62c66662b7318addc4667a46666193314453d4958a26a64cc62b6d))) (k 8 19 0x4a5630d14b4b65299c451b07f67d3328eee57ca9ab9312b6abd8d2e324cb5bc5498a9299a5696a5228b672de4a2bf571de36c5232262acc450d12e599f298c6652054b2d9b8ca1a1ae9655a9d5f99899a530d175495494a6a299c451b5881a3bf53eaea2a7f5b0adcd4b3358bd204b62ce7655a7b19157330bec44d6158762d888d6ca75956f9d933558da9ecb45f577535594ee232b08923e3295be498a2329252599a27c8b8d6ca2d452988c9434ec793f11b28c7d6e6aafa769ec6d8b370c52bcd325cbfae665cc44bcae2a2a4a725e4a11b154f52913b94a2ad32a61b2f)))
(br 125
(br 139 (br 167 (k 4 9 0x32cadafe5c9971546cada2a65cb469be519) (br 152 (k 5 12 0x5f1aa5ca7e29b574b4bd346c6970fe7314e94a8c4a592af1026aa525cb4c9697a9ea531b) (k 8 19 0x4b490a329ca944a519538af2f6b692997591965eae496a8253afe928852bca75fd25488d25fd4a2f5722336123d1b2e4969969cca4e3acef40c59fc7c48ab32d50ec6a59291cc8f2accb578b96992d8decc3151529e5a5795b29e3e5e972494b932eb3a90af28d4b46d4e4b4bd1c694d664a294e2659739f115486aea58c532d5e494bfd84d52e5a64b4bd8de542328aa4297aba965fcb969a378b15b52d3f9695eab9965e92547d9d2734d5749fb0ebfcb4bdb1e0438e7ea0a5a4b53facddc4949690a90993152c4c59f9652f4e6a58c5518d52e5a68d8c557925466b36d))) (k 7 14 0x1292f49d92e8dc552522b212768dc1416e3fd15a619345ab85793e518fe7721c5ca5e7e2bd6f55ca72dc5ba8c5396ed31526a97258a5e2a59c25dc7572aea31aa82a8294b4e324f5392ae53cc44feceab993452af4f8dc7c9d9968d86a972a32773f0ff570f94952954d67b193f4b569a2c6e3e59ccf98ad325c71d5cb6a9f1b32e33470af98b1b52cd325e3290a4a51494a9f1b4660b2f))
(br 124 (k 8 16 0x48a7eae53c6c15a62c663646c9728e2b472229092e0fe55c56b298a8a18a58a8e8ac463682cfca7a3290854a92e31525ea92cf2c4d3146c50b5354c92955d2f5c60fa5eaa491374d50732babead678b52b55d2f58b198da521528ca6aad94e58c6d2982cdc244a52a49b28e7e4b95e4accb53eae4d6362be8dd8c8da7f3b8a8972bd5754521456221465a8ff1b14757094d1d418da5cb1abe331f25a57896d6e3e24ab14f465c545e95ec538eb22bd4355cbd47c71d672a2c6d326eabc6f1625a92ac4c538d151624665aab95e15f5b8fd8f0226c8aa7e71d66ee4945797a9ba868c95b8fd8c92c6eda28c732bd211462ad5e4b9973f34c62a531b988ada86bd95e65cfd5752c5496a39c6c2d65a57b4e9f17) (br 130 (br 143 (k 8 16 0x2dca28a2b2d6b26d2b4b8a2cacff57286b1a76b5a564aeaeaf13b0b94b94e9ba2b4c519a71516e2faa4a52aeaa6a0d14aed8d4fad82dc87359fc9b25cafb58a6a834528b439587f1151b5224f93651add6721e773f14e5b8774accb3f83db8ccf32d525a936196a726d57278a92dc48ab4a526cb61cd5355d372dc774ad462dda64accb55ca757cccababe5390e16a4bc649b326e4abb352aed31a252aa68a14a88d16da55d5365c58d9d37b18871a6518fea74de771b) (k 7 15 0x14eabc6d430d3ab946b3cac28b3358aa24ad9e56c871dcb710e1fca3ab92e5bcae2a19e6e9732b868b3d65815b4abacf4f4ee373f07f50cb7544a35be2294a5612b3f99e4896a51ccd638c92e2bf5b4fc2454554b2e46a6a8cb3d3d11967ccca72c6373713ba4a569e9434ac57a7e69cc62a94853af6af34c5e9069dc6cb1cce3216268a946f3261b2f)) (br 138 (k 8 18 0x5352929241996a512290ef452e7c232912054a549925514aa7ea4549f4a4996b92c2b896290e548da529791f8b8dd524b95469f8b14e3262e5be045ee5e8ba3e2bd4ba7ddc409ba5c94d588b96a8b1cbd1747d936d14658cd346d338f8969fc3d14e7e2452197cec2bccb8b99e9d93f276d3979494fd178dd64ac9594c6569d9554ad7d8d8adcad251a67191bb49534fce396aab3115ea5a374f8b91b29f2b6788db749d91ed35ce3f11) (br 139 (k 8 19 0xe347c52a8ea5a365453338e5a4cca757a3f6315e539c665d6426f8f99afe8d9375550d9f8c9952baa9a54d29aeccc9b9375858a94cfc71a531b9889f93347ce39894aa925c9fd2f524cd3f46f3e2ba4b6633352c98c6f2a0a95d54d5766232d5f3334d1b15e8dd2f1618a8fcfc6294f4b55c9ba1b1bc084b50d54abac9ccc99d2ca5cfeee0a39b92d5355d98ccc9734d4b0e398a1b1bb68ad9364a6f665cfc9fd2c62adb1ba7c4521) (br 140 (k 7 14 0x4f65e594c98fa945955952da447d3364ab2a096add13b99a3f292cc5292e59b8c28ca56992e50552cf0a728d6755e6669851d1ca755e364b8d325ce316551d9e5153b51c9dcd52b628bd324a571c6cb49ba5299e294cfa7a6206ea5d9e8b339b85a98764da63f9464bd1438e375d2bc59ce398937a2d5d512624d67621d5da2cce3f11) (br 141 (k 7 13 0xcf4cd1f38ca7146a7ada244b528e764fef68d26ca0a8aacb4c102cf2c4972ce82ac93952aa41dd6d21d4729c4394e9ba78e34ccb133c7f28a516ce95b1427e8ad2a629db4d9715b2b793a28e398cd66e2629db3c6ea6f334d4234ad2f6629da6aa2b15299f8b3d5d535754138cb4a829bcec5b6822836d9bd14b69926ed3e3f11) (k 8 17 0x26f2d26f2912d99a964b55e52d2e69933296d394cbc25d4b34d3758a6625d33718a925ca34cd9f2b08729d67505579994fa28ab51d0d33ca5ae7294ed31095a87772dd4755e5a6e945a0cce7e2a33f55d4b0abb14b156ccf9fd3d3b17a4ad494fd935be9ab28d32dd519689fe5c54a7eb3a974334e62175a6acb314b6da34ac525b515b69e5246152d675bd3fa2cce6f111c667a56a2a232113f13c9d9dd2b3f89b4fd2b518b5cfd2b4b8634fc7f4ed2b57853a6e5bcec5ccada6145a09ba56d6b9bcfc2de760d65362c7b1133b25c9ba2b4c12f37a2d5c4c54533e8269953435ba32d6b9bccc699960e6d39dc86231f)))))))))
(br 92
(br 162
(br 131 (k 6 13 0x16aa0c7d334e5371632b16323049b4cdb8294a58c353523e91cc4f92ca30aa23a93a34c9b2d457a9cfb5da7b21) (br 135 (k 6 11 0x3564b33064a764a989412d60a50e431f0659ba64add3a275365747da4d0369ca4a196e54982295a6544d36aa9c4893a4b9f2868aa29d6e3568624457a9d3369ac4a8952e3) (k 8 19 0x2c2a785b9847da08c9a6a698ef6728258ade66176dd1ec973044e982a5539413056b1f2869acdc2a5358fcbc16a30a66931d432662b096aa0a763e58cac16ad34d5438fa6697ca441475242a52c45bb263e47e8e4145db2430ac67e34d472a65f0d15223ed32464bcbc8fa933513aa94de0b1b3e44ce4626e5bc8e4a8d9239486e96a9194b054e53514e99cc43756232d7a48d2f649ab2526292951a0a47298fc0c5e5651d49d8f91f9783a93b1f95897c7e5232636fb)))
(br 157
(k 8 18 0xa3a096a16f315053599c7d2f55d374e460941998a590869aec29ac67e2429fb4ca997a6f0d27e60a5e34e1a9b9529ac6c47d2b46f0e299824ccc3af2b4ab660c7e0a24282b4d572a55197c548da56aba460fb4f27a3ec944163ea78abe40da48aaea74ce2a15315928d38d93310ebb0b799ac4b59f858c8d1b9bc0c16ed32bc69cfe2a97bec9095d94843af6818eeaba4c4150e52a74bdaa652a06a714e998a77dac5a624c69a9cb12a869a9d3751e861297d89d5ad1c671f65aa1c27a064fa9d3613e4393649a7458a44a31b652a82c15b94129d530f0ab92257a9ca31bcfb4ce2a2a499c561e43e4624695a6c6dadca9869f307)
(br 167
(k 8 19 0xa934d0eab96ea3a2f1525254c6c34e5e7da4615e71cfe2e4563e4a636f90c93566648cdd08569ac4a8a86c91a6a1b548fa934192941355159888ba3f314dd1b7c8dd0af6ea3e6d9969b1ba6d89d65adc9e91f55d49ae95747ccbb789e95e93c0a2ad394c3c9eaaa29d379a86e8da5eb92589414c5394ec7c5894e48d775122e9b89ab754f3d26b33928b1595350fa268da56b54c10479f4ea4eb2c56562dd0da1f29b4eb262b0314126ab4aa73113a71a6b3f27b158f898a6b1f99a720c18aa069aa831f95899cfe52a3869c55034cd2997a6e55d3728d03918536631f23f330fa5ac8d372663e96f2987897a7e2c4a54fd158fb4ca0db55f4dca98dc144994e4f8a527e8bb74c127e8bb54db4d826d6323374236999768726d633f1aa58c54508a71d50258a95a628c9130487a2a2da668faf695b4cdb5b9530d)
(br 177
(k 8 15 0x9ba7a69aa30f083e4561306669196156d554f4a997c553526a83a6ef924671860cccfb8ac144554797915918915465245d394d9530d04badd43162a09aad338ca9879f67c92938e2e51e1a51d2f4ce2b250d54d53654c6c3545756e698d326c69cf7022de972927b2187a3647c57c5c34e526ac3e2a23ebaadaaaa7b0f46df2069ca61e8dd0457653172a227653250ad8b8faaea4b15818a3a669ec841f6cb158393f50d294e5230b783a6e8790f91a53335060b31)
(br 182
(k 7 13 0x48c9ecbe064ce1eaa95d21f3383a924cd1748d357dc54819f6a3a3638e1e2c62b25236b29235e55d4962b0d1239fa0e87a1a4fd075862b0513536cd383a368791741d2352d2146c8f9419ec3df21926ac3d1b236f92a299c0e4a5a4cb5942b54ab2903553744d8e25b9c6b2b24204a2649bb352d264b562a0d399a7e87c7c1967d37443ab66651d3f7dc5499c8e0b31)
(br 187
(k 8 15 0x15151c7d2d4bb29c6a94357d51206d32a62e3e8a94cd4e7dc5497abaf924687a1a9b9154dd0d95c1499887a669cac49169937a88999f6a8c3d365bca42670f57d365486d9bb0f5bc945353d455924f6aa32ad240cf9485156e849875a8c5c45dba60882ded966117a6d9826abec81a2e6d9baa74d90541ebe22b0522a82c0e8612e3ed33499630f4546d94e65c0d075b88fa8e97a7e9cc150743d1749515548b29ab152667d94f052525897653be4879aa7cc85a731)
(br 192 (k 8 17 0x13f15f5716cb5252929f28290f16e2a162539770d4a4f94151543929494f9414c3c573e2ed29414f9457164943ed632b57b4c4ad254a4fb3e62ea38a8ca61e83a6c539c67ca2a3750594848c3e4ab720a86aa445592929256e955494dd11528e2e43ebaa08bd36df692ded362369baf88ac3cbb2530320663a181e4a7878ad29607292aaf941d2145505699032729094641d154167ea591529e1e731234ad074de06274b19f8b187a1c87a0a9ca2b8b1b66ea6d6e3e487a7291c155331) (br 197 (k 7 13 0x29c53ac5512ec256b13262e87a5f152568ba5f3510d8b84dac57124551304b787a5f291358aa6ef922aa0a1a87a6f0511748e068d8aeadc9b34c5b9a73d8785063e97a470341d1729647cb1aeaab0f7c84d455649b669c1d1b43e422529ac5cfb51c649ab07147589ab0f4be2a23ea3a6ea1a53332670f1f7154e60b31) (br 202 (k 8 19 0x22aa89c699c5d4721b0743c819498a9f2a0a0a4561a2cad32de524de6a2a271a671751c8197b0f41f3e13787add895448aa72d326f35e39cc9b9053e50d1431569925a888bc0c94c3d6e375528720682a1aa3854c54f94360e4a61eaf23681a6624a82a83334a61e434f983a6c40d338ba8e8290383a1e286549a665a3f0f46d15252b2a668aa3f03414a6c1c7da8e829432a4d322b038790334d35183518fa0f9f22a828a934d434561e8fa5e2b4bda3a0fdb1ba52c56c0d6e549039a8f929482a1edd2b5a7c739881b0e33aae4b8db87adcaba0665905455ba4a515aea9a595213e5054548ab778ed322a8da433520642aa50e151879f28aa0e829c55f115409f22146d175626ab4d352a55e455213e440e528ac3c87d1c1958d4e85a3697aa6a4b1f20a8ac1d3731) (br 207 (k 8 14 0x2467dc551b4349493f46e1a7d9f271a6717143869f22de0b47141929253ed3d4154199a362e21d0e4c1544b794c3c4a61e8d8d3154b72a61a7ca0b370b0cd53d4e52b8aa1a7cc1c4fd1b4e5338b91f13e6aa83251334deba698cb5ba97294861e47d2343c87a9c575571d653174cc8fa5299c9606325294d51f12927d3afb28f0f8a881a468794d8fccd6b10f4ce3f411338fa46fb8291f17bb520a8ad846a98240db7994de0f31) (br 212 (k 7 14 0x11b12b698c69a952a1c0c9bb2cbd10d4e52541448a73294cd156984ae1a9aa4a8ab4ea241d0f4fd6e4cce354a1c8da2a46d3f4ce2eab9294ce1e434f983a6c3562a94a0a868a8ca61e4556f57c8ac5e4aaf) (br 217 (k 8 19 0x4950d34b29588b1206e2b0933a089748b4c3e51569d44819823ed2eb71c6a911569a8654a6a26e95b4c6350d352a606455294349ac6eca274e32ed965e9cc29cbb455a6549255b82a692a11dc932f4cb22a58c0ce64b24a5250332da631a8641d6e14e5093a4b922d312eb74397c92933122a8ca44565ea3a2f256988bc55259a8bd54abc86a2a4d5294ce2e22b2346d3309154563298787dc5523504f94360e9b09724535388b1295a6163031c6974556e206db34d5240c81aca5ad5b5757f59569a8969376f68d9c47198238db665adc8da07351768a9c665aa482a2a4151546d218faca4ae0665b4ce614ed3206b7206a90d346e3e3b9264551bb29055e8bb6589d47d152c60673258b2965a8907bd9c48da073520eb720665b4c295a63193f9a96e872f84ce2e48e3f0323e91c147c95d40d1594a370f20a8ac1d3731) (br 87 (k 8 19 0x3e5074542f526409064295a5594e4e9234357c878851224297a37a74932eef64950f4571223c7b216a2416be9b1255d9c7351768fa2a3d8ad20a7d375263e53a3e5074151558b4c559025eaa487887a0682a0f7b4dabe4a4f9a88bb38e6a1c45b484498de6da75a654f6c6e9053e4810ba36a7ab1355a6af8bb38e6a204bd54f1c92899c5c99a530f41d3622a86ac494a05413e50524ad569897a2f154966a2f55359) (k 7 16 0x4a5052953a2e89d369153e9ba4561a41525454dd22ea0a673d98b4c43535494f94546ecc5a7512a26ea6aa69c4b7aae81a1e3c8d34898243d2eb709d53662455ba718a5435a6a912624b9d2459224db66587cc5d33237419e89dae8c932cd524cb15e892a670f6e8ababf032531b4cc92a2a8da62456662c49f54e530f1173e4b55053a3ecbd5890d5dcfc40d658a9f286c1eb29b))))))))))))))
(br 152
(br 87
(br 131 (k 7 17 0x1170834e89e9628aa044d896a59f69d53d4c47cb141848a749ea054f612a62ed150611fcbb8ca3e8adb4486f627aa6a75266621ea2a9d33ae899c66822c48a8f6c9a9e2ed5156c1073588b1a28ca2c4872353a479262c4a72a6c22933350517176a72c5aad305dc451999a828b8e20f6815149d2ed4ec5) (br 139 (k 8 16 0x17cc118a8336c536668aa067ca42dd1358ab2c2f4a517cc93048a93f2f8a2c5ad845503adaaac5304d3418b111a9ac55ba34cdd23290b6cfb1ec73538529ba60c54294c12a50239a9d9761494aeaae29e5a2c4a732cd3315f24ccd355e2a102c92c4d332cab818ab32cd37dd4c32df68886e95a9ea14327027314e69906929ba629975d1368ca5e1e2a262c3e2a18baea2b0f998a0b24c12c4d32b653a4adb2ac99982cb81ca48fa5299887b2c9b36d4e50cd30f6a78a97320cd329d4358a6ad5) (br 135 (k 8 19 0x2324d98b291c7112af3b1b6598ee4ba8e40c6da9249a22a39877e56d0350d3b32f0e4a4ada771f286e332c6e444f94a48a24ce3192c529d04629c61c6710ec8332e836b2fe81acea49961b75751c4a5967721cfb4f0a2c44d54a71e445414a4309deee20c3b438a1c548ce4d4ba3ccd21189629a6a1aa21366994725db6b12a2c9156c594947152db21c9732dc609d244c946d454334dab2515d5af1e51ef6506ce2a28ca86d5374f632412c7b3ba94529825498d961cc9d2f665b54a3a52b08ee7663c5759d362529b32e06a722a5252532cd33b8c934d0e25297b6d2e63d4efb) (k 8 17 0x2aebbacea2ccd294ac5852938e664a4e325df71513345529889f725484374cb27e9ad04a0d14a70b5d9d57a99c6a2cce0a29d495852938cd31454b6eec3aae279b69fb2df6928a99c73358499a9c5453b496a671bee2a55c59d57a99c659d87a2cccb0a533f1334fd57a99c7158884cdb66494a32d0f6724b772c2770e64a5b64a5365da9c2ed4e9781c7c4854f504a7c15154948ac463e494e348667472c61a6fb8ca52a5871bee429f8a758d3f8aa4a1b695c7c48ad23fc56072f))))
(br 82
(br 104 (k 7 17 0x1e93a51d758daa8488fb5d634c146c3d4d07d46c7d1b27a5547d5353d81c5cfb15b8fa6e0cb40d4e67a3f3d1f48d19f6d0a394d761e28b33574cf47e0e4a51f7dc640f4c94653a4cd1f4a51a25319234faa6c4447e0e47cd587c8443d1947e7a3e911b6a9b05) (br 125 (k 7 15 0x2f448dc658a2a5d85db8d4538db49d97b7f10fa38738b90f5b23683d245ea9c43c99ca553388be1d94edb0a9a3694c7c94a153b3891b55d3b2f894a14935392953692d323e468b6a7ac95a41fc7724eda56a362a34d3550e520fa4e939b2db49da3e49ada45eb73d2b6324552953692d504e9831950cb72a4478ea5b96e1e14ea396f1f43d174fda623282a7487a9c934b92950d2352d334853f45576cb) (br 139 (k 8 19 0x2ab5165c4292639b4cb713347ca71d596608b16d9434d5930325226b6969992354d336c2755db29924f5aa94b2c94a4c94c0e1eafc54bd15d71a52159666b6e3355299e8db374c95e9298195d64ca92cabd26e94c0cd599a731927a8ac852b27a9b9628fa36949c66a9032a59612953926cb69be4a98a9a6c8329d2b4e91e559b69b9156ac1c29d2b4ea528da6e11a58ca53347cb6c559246dc643d3f40c4e87b549a7336591b4fc2c6a69ba7ea6ccd4747dbb11) (br 83 (br 153 (k 6 11 0x2ee6f11176829ab1f19f1b4542347f2c47b3b98f59c9e31c3c88a0a949622c4b787839d4d4d8fc0c679a66ac1d21) (k 8 19 0x9d6b54d30436a9a1e93b6d11a892f4351aaad162dd17aa687f1b54d1f29d2f6da1a9115257557dba2919282867c6505326da4695a3248dc697a1e4816e9827d21e88a0ea5a0611b4e90336db47d8a9144a51981869ab24d96ea2ca5198790f57e2a2a6b0c560e1c70f236cf41e235d1154e843d11cea76aa43d214d5113e50520a3d2368d1b503b68d33555a5e965545296e826cb7516528cc3d0721f1513b8799e83c46bbb12369ca5e90a2a8291b47c6ecbe06215932dace95b1540e1e3551f33e0e058b754587ca53946d194549da968da07112ab07aee542235d13e8564c9752e1e28e9dc3e425d84dc3cbb8fa72444d333cbdc3e362371f50d3b41e076b2068a90388a0a5ed6706324c9b65a36304d69f40e1f4f)) (br 153 (k 8 18 0x35acea9a6e95a8d2962a97a690aab135440d39348bd374f6127034e456c551a6aec48fa328da425b4ad8aa222b4dd8188d2758d534bd83e5467a1e9ba0f5d2228aa068383cc449b8ef0519307484d232cc9374f624c89469aa7d13f19e4da9ebbc3ece47eae2966ac3e8e4143ec45039b9672eea9d1cd52c5371387d2386a8fa9b62d771cd3b8386b1fce3206b15b86c468fa2533f47ce354cb15b903ab91509e8e4651f46d03444279b94755cb7238a9a6ecf26ed33560e292068384f10d1b34c6b40c7f24c7d469291771140c9cc1469c1d213493f27f1f46d1540d075889ba43076a8dc3f93b5761e4ee0617a3ea746eac4898881553f468db6d674ae9f53d8a89bd7435554ad2baa5aaaa2b754d94a424517aa4a3e9d86e842c48e21c4d246a74a6a249fca475889118a88fa6e83d4c348f789828cb376066f) (k 8 19 0x16f0f4d51b21f191194ea7a499c6f92330709d8f99e71a531111ac8a331509b9c71b4fd4b88a2a698d34fe0a1276755c774de062f45ba8f7f07161d0ea396f5b17b4920688cdc47c9338e1e81976cb12667976dd3e91f33d0f23e67a1f575dd474dc3e91cb70d91f4bccf292659f57721f470fb3722a87adc521378da969fc451534d0526f0313a2d992b38dd32cee374cb4390f5b9299b9f46e1378da969fc44aeaea71a7b0f40c9ec548a236a5c451534d0526f030b721ce22f6922ee6e24cbb659471d49333cbb6e9f4a74f0bda326aca4acbe61e838e34a6224450543d03a7dad21))))))
(br 67
(k 8 19 0xe669214cb091c1511c98c2446ba3162a174ad23553331522b485184b12a4fe5b22a8299699d8c4294e599a2309535720e2c4a999aae670d115b8139868adc71464c5ae8d52c46d8f655c5d253eca78a8c5428cf374c5345530f18a9a86f18632444dd54a2a7c9f71b1a25b82a93a46e0562374c5346ba428c554b4c56a524e9820e6548fe3ca9d256e8a72c4ab2cd9265853ac4a9698ab2cca9275a3030ad27ca98b8c27d9a29703ee7e29e3e83aec81a3687aacb74e89734d1a43c7f09353b4cbb6286d0fe69a063467291a74299f668a5c41d1f309a2bb29d622c49f11587a072954c3faad4546d820cf969d4177114091e559f4494832ae2258a7468c0c1bcd11d9065b206dd215529b)
(br 62
(k 8 19 0x40c75344fb4852518a3a89d14b22288f3291f6314ad94a3440c8d6d95a699ba4e9a30509f96ada4dc714a54e13e2290215a2b2d574654148d5493716dba2246786242cdc2f9065b5693b110658ea92b3c8938c65aa68fa36a39c6a754a7a94853a9ecf56be412e9320c889963b9cd4e196b74e90a1cd0321556c908d568a76493ad5222102349961a5b68192655b753a429124695d6053940c3ca7224ce6a72ac7f25c8520e42aed92414f91113e4cb67a044b483d4d1b679d46590a7b28a8da7c6e9968aaad520ab87a36818ce38907224b6a9152538427f19e44a7a53a5c2059e1d47b1a58aa35e87dca52d45535484948cb44b248d608cf242cb68865a7491234d12f5aa9b)
(br 57
(br 72 (br 104 (k 4 9 0x9ba7e32ca4c9192469ab0f3ec8cc1c3691b05) (k 8 19 0x9ba8eb12a44d99265adcab0c53762225a4e91a6ec45623760a949aa6108fa42b79fa5e48d2147d1b414f99ba8e314d583907b593f4bd3741eba6f26e97a0e1dc4465a829146ea32829843a8423693a29c084465a46d926e8d382e077e46c82a2381d890315a47dba62e072a3149daea6643c71a9699a9ea3a3f1121e69c14bd93e4b9a70723e8dc0ed627ac941652314ad3ca9c2749728c2e9baab29d9256d3729ce311232a7ac9136a19a6dd5889311aab2dce32325bb6d5a32cdd23d5240d8232dab1726e9f9a68f94d3249d66488993452ac4e99664ca4d587a428d894c3d1b8b92946e2a5444a562d34d4a2a3657652c532c99a2a94b242c5356e98aa98191b40df32508db4ce336d6265982524cb6488d5495afb)) (br 131 (k 5 8 0xdec5354b11926a9c437a2e830d3819aa42926a71623c95642982a295349) (k 8 19 0x4451b1fd231f24145ec0d153ed115392e40c9d28c6725d6f1f0bb25cd34463f4712b47cab5162294897829058a9157da428dcfc15265d04c268893539f60a7472dc9728eb39268193ea70dad13ee8a29cb755853b74c516e3f94e48d2eb1948a74fc978dc3c87a060376ba44b129d2a6668fc44fb3e5210d358996549829ac56c20a364c542a6669f92e519a7113e4fba991534488cce362753d2344eb74d313ad120688a3eb1306522f4f94cdab17)))
(br 52
(k 8 15 0xad314d1129879298ba5a23e7d997294d6327ca0e4a6235d266929118b9a245c6751df63ee0a2ae0e852222c4a31626a9bb25162fb3461e445a6446374b11b4f4ab2366d95660997292c62e31430ddd4f4ee66236c547d334a64a28cab68c0c5b93e589f6298d5308d5928cf68a5c82a224ce1e47c8da433f23f030ab2c5a30f3ec8f9f68791eae23e91a669cc14fb4450fa385897a60984d121efb4b95d28c689f6974e449a3e9fc0d6e2c49728cd322299a7b1b1a26092e25d1f3ed035890334d3e51ca442a724ce064a58b3faac7cb562e2acd51a6a29aa7122e389aa379f77f1aa835260e9b)
(br 47
(k 8 16 0x22a7da435725cb70fe2c5a65192e146c924cb70feab2f49f818c52c5297c8bd7dc5c28d338bd1c409625e8932f53a51c97a2851c5c6729c978d84985781a2a9d55c3c43eaea396ecf17aa98a9b24a9b14d32c53a3068a13aa727cb12f5aa55c1c0c31141cf9ae90f28d1b8aa96495338192e22228f0f33d2fa7a0ea71926e91b38d8a609aa4ec5c4693afb2227c93a6ac97021926aa74c526e6a9828c98a314d54ed7452ccb878c1818c588d3443e2e82a073d13345e32329171977240f2282ab65221e969f2888ee6596981c5c196f94a5118bd743b99642a073318a658468ba969146f649ab250ee4e996fb9f89d1748a92f1722e5594c292964f606148a74f2223dccc6498b25206699bcfb3c88d35443d1994836a9b2964c0cfb41c67c15a291)
(br 42
(k 8 17 0x53c5c65becd10ab2a4b18b8629aa619286a9967195637538d37d8d56889b9ba65c5c559972519655a9c65a46fb34447770c587a2e32c6ac3e2a22a62c9606838c92b4d54d6422667db2632495f2828d54d50568862c3d1740c6aa6b151929a9aa56c842ad931910392be5051aa55b441e454f945c65bec59d1787a0ea734497630f92c465354d13165a324c53545da6a7a1a32506e9f9a265468a92acb328dba40d1536911222b1354f956d3c8d95d4966e1fdc628daa2a5a33b1ba2f462a7aced6c4697b6d152830bd1a8bd20b74cb4082f4a98bb742920cca214a908940a8c671575894e67a5c589a2d32ec25c6734d624499e5d996a63140e98a5d5753d1626d37440962bd24a7d9968a37445cb64f47eb123429e2e932f4cf8d81fe07170ff3f08d2f7162da8b0f2ce3394e87c6d5611ac920a83926b12f5aa9b)
(br 37 (k 8 16 0x32662d749e252a78a8dd5ed530f0b12ae1e8a90f374ad54aae5b0d129c5b87aae6724a539a34b156345531b29645d2529e2a54a8c629a25b962a588146d52d321e88a2e7d8d54a51b15d4e688cbc5a5c24cf92dca928c65aae2e588c553c30ddd3b92929415a30322a90a367d941345571a27da5cab9a68d8d55da9c8192eb78f82ee0a7ca7e90a728aa231fa38a2a5b11485151a30548d1b6794546d2928ea8840d6261949568dc9420ccb4ba8e5bb44a482e92bec19d8f278c6a78788a98254c3c4e98254c0c60952539fc9708d6497aa334cd58b86a98b173ec5e92655a9ca2d260e9b) (br 77 (br 131 (k 6 15 0x33c5eb54609f66ad142ae666a8519563fb24db34cd5378d3644ab3562e83133818625e92651efe17a429526098aa319c9734ea618a9da28852f4936a90f55a9c2f5aa55a8b49) (br 139 (k 8 16 0x6d2344d62a909f288b74bd32c6e9968f11e223156e9944553d4086e2c6689f6b129c654ba66519a7532fe486b60fcbd5383124dba658fb2aa4bc0d3328cd3a99034853334d0fc5a7443d33444972830347d620b6c125d6e2c4d134d3e325472911158855c7eb1818de3d8b14b5334690a244c129d26122c52a4c13453e28d334f57b1b17b87a66444bd8d86f1ac79214449ba7c9fcc181881b74cb2daac2d90a5e8d346df2d5) (br 135 (k 6 12 0x51ca72dc999a232c3124cab539f7610689f74755ca754868add5729e0629cfb4b911536bb450b130515c6b0225e9a13ab1316ba344a73ee7a16325162a76eca4344fbab89f59d4e2cd2f1b) (k 8 19 0x575413444464a355a2971a26dbec34cbbcf92e3f881b24b3af53a59d053ed11a28f96aa528d899a6b534e54d50482a229d1f688d14d546f6e41503c3864b1e4eacf03d3a9c14660c7e064badc4cd29889118fa422d6688c12de671f82857cb79fccd5d8a8b6a931f7dd5c32e3e5d90346ca49971f3eeae22a60a37033e5115396f4f22a7c9157da4227f052729fa92fb4947da4b1522b118fd1c4b9764fd3388a529d9119589791a4a9089734cbb8c8b725ca74962a0ae9dd5ca78d91b495f2cf)))) (br 157 (k 6 14 0x51d3732caba8e8393a274cb5b91b5494641cdf330fe237291e50613c7f53d336d9c63588db4ce34983a8ee3b0ac6b5183fc3cd365a9c4de2281c949f8d5879462a5a6fb20e828b781952d1) (br 167 (k 7 16 0x368a4d12366d956a71033294e62cdc52cd6bda3655c9437a2e5594edd0d353a2e5bb2c8a996fb09329c2d9de1e4dc8b9a253c3c53ccd1b3f89f23ccb2acb324e065dc3354c9f0de8d355462a48552c49c0da60f196454fb99885574a9455330ef4b5ec359b64319c5896b14cd1b29f25b8791545cfb51842a968ac64c58d9193e5052a54b698ab23d4554d1b4de0637) (k 8 19 0x931266da564f95665c5c4cd4b3599655a9c99a7ea599655c9465b444b8ce9994669bec7da66368ba5691f345339b89693b0f45d153e5039284f9aca314c7f2ad4e45d331b655a9dba65856a7b294b5214644a64b034548bbe50741465bec6d95636d1b2ae2e43d15193032ae4a2ada2998777d8f940d962d0d53165aa68da9e83ba9d5a4e9ba65d649294e68a96559336d9f665ddc6e3743561e8aa07252373326e92b446d956a729253beccb22a2ae1eb5a0e43d2d4850541da241e6625297c3d1f4851b454f9928db2ae2e32df63707d8c6590325cd343e2e41521455074bd4e32da228df643d0745494ec48ca5a90a0e82b4487a0f5d0d6499563da371721e83ccc43c7129cee65bec539ba65d66c78b)))))))))))))
(br 157
(br 87
(br 131 (k 7 16 0x46497a5699a7453a3f5311150d4ea088d196670d0b121ac789ea72ee5a7ca6a0ff33302a5a9cbb8c9332870f3e499a8b194d63e958c7aa6a74ce2ad513329e1ac12322c515196a6b09054b519a2896a9cce8cb33504b586b7447e229ea729784eb24bd206322046596858d4e2ac5) (br 135 (k 8 15 0x5eccc7d3ec4e83d94e6613a44b6c931c4831ecfa1265898b812a26e9a662d75035a8a95b4c534da30b3ada6649dfc949c5497d81ecfa1ed6a7dc7dab2da3ee927fd3a1ca096a7db562d6b615d27570933152dae8514e62c5ab8125288a5b5d52d6a53e674703b39946419366598755c949ab474bef62754b2a48fa9e97a8e3b138a3b2e7320ca3129a395797decee32c8328c7b0f665936630419ecc627c781d8f67d9a6874bc572fa529922755ea626e06a7) (br 163 (k 5 9 0x1211295361b3945488a42a7a2a92a72d323e7ca0a8acfd33) (br 143 (k 8 15 0xad84f6f2ec4468a7ca737b0ddcb89d2c54a293055dccc3562a86cfca0871524a28a6dd998f913add524fa455497d8f93ee4a7711988a2a464a9869412cf331ba5d9073f4560a7d886d05733e5154648ac14fbcb88aa1b3f17641515b3dbd97d387d58c82a32b4ccd2523262ad4fbbba1c27519584d5454545938cb361b66593777afa830d3ee6620c52a52cfb263b09c49976db2b62ec4e465ab9793343d9ede3ecafc36c62bebe9ba60c345de8aa8c16f645459e1a6accc13ab62789b2edb76f58c868d599e8c6e982829f37bc3886a2290a2a9c9b76f1a6d1e1c9aa5292a3290a727cdef4ea7) (k 7 14 0x4b52145494a2b0515b439254a6cf030c5b7acead8ee71aef2b55c2cebbca5535bce38abec12d469a68c953334a4a2cf61a0919289153da5574844e529998a9aba430d8a9292671915753a9e99c560a1029e9c694c65f627b0d0db99c56072f)))))
(br 72
(k 8 16 0x4dcdd33ccb27e24eceaba8e5b8d58384eb74d333ccb3793f51c49c3d071a6659bc8b3304f12c8324e1e112999c4b7398db3f91143c484767352da646d2f41d0f81a9c41c29e1a7c94d43622839145927ce611a5bc3c7f279524a53381ad44f48d2761e8393347e1a4f48d5750d94a6a434a724c94a260a25242c351990b441ce3294a6a47d574fe0a83929aea964fd4b2870f28e2a54bec3f9a61f2a78d8bdb1f1b34e8e5b8fb344598af471624f99c4453e40d6264a8ea71034558259ade1e40c58ccd5b2567dd5c34cdd19d622c46f09d926dd1c4551f43d8a58ade7e21e99a7f572228a84e6ad1c29e1eb721eb38aef967842aba8a953331454363e8c94596a470f2665a886cb53553c0c6494e7da8e0e9b)
(br 67
(k 8 18 0x10d47cabb3c649ba17cdd2dc3c8fb2ea3aae83b46c79491c4869f72532e7e1665f5247129e1e4fd0f47d5729e367f22a3fa1e83c0c40d051970d9f85a93ecb29c718f8dd1c4a783aec35465ae70d4ac88c94fb9f8fba385f375a71f75729d4787b4caba7e69a063753713b0f2366997681893454d387d3c4f91b6b3e84096254934549834913a3397c71152830e241ab6d332c87b0e828a920e322ec9d1e4a932d127d0be419a665a4682a2281a0e6f9988510f3c8aa0f8da14d0a39b4c31a368196ec10238dc1f1b76f8f91934d2197a0ebb1a6819b67f538f92349d0bb39a524de1a4eb4cc108228962548e281b74508e258b545db2d6a2deaeccc4e8b3429362dc3cc9abad32a5392528ca23036887f51d071533f20e9f921a48be5b19d5716e54c3c9aa7290a5651e3282b4df6a5)
(br 62
(br 82 (k 8 19 0x9d2ec9338c5163e9ca6e97a535d0774e92667b445d9a6a721e9fbec998889a29d3261e1c6b79f8b6a7e6ea9253c359e40e5e43e6f4f1c6445154bd29ae8d35389d689f64a5390d5508a23ca0b154469e311611927cd149d8ca0a516222762a275054466e1a31926c8d2de523e52944515408509a2b6ac2b2ab240d15a88f3193e5296a9c79d0a72eccfa99074fccfa2a6e40e5240d514a4f9584d1485aa2edc73506999268d95776241f4bc69868494be8a9b9f2144290f4c926f2f2529ba34f939921444d14e8c926e3ba8471345216a8b729d37719fc2eece2ba68c7d0f59d7b0dd8fcfc339badba385f234a9524dd3b8829f319234d321a88a0b1f20b4733c3bc3d03538bb48d3d38c88b3e6f1b) (k 7 13 0x274bb53c8aa7e6788f5724a34cbb659ba4fc5497a9fc3cbb2b8bb33c2e28c4e36cbd33d1c6085727d47878a343d9ea721e9f99e8a9823454681adc5d89a9cc65a9867aa4bb2d4c53068a445054553a22add524a7869032edab07))
(br 57 (br 82 (k 8 15 0x2dc1fe0e177071dc7e17a9d2a4831fd6e3d92f1926ec1c83d1c65adcdf331051fd6346e3e6788de1c7f5765e47d471058ccbe6626b331fe0e4bd3341e0626c3193e81b4c7f2c2a8a2290a761ea723e5da9e978d332c5199e8e4152f51d0343d4e27cbb28c7b2347f9b88d1fd6e2c438b74c11f2d583ad4948d1cf48d5b64248d2b46d1f4fca396e33cb7539973320e1a2934729cb74de222dd4728e3b9133f4de0a4fe0609d99a6b192931f4ae0ed121e658fe4fc94c3e8e338415a71f51c4fc3d4e43e0efb) (k 8 15 0x11b11a3d8debb93f3f53c3697a8687f465452f93fbf8fb92ab633cbb6588aa2286cfccb16a7d9a227a7f0f2b82795c7da1b3f0b82f56a379f6891e434a348533d1c2a65733c9f13e8de9cc7af747878cf43c4f54c5d98c5ea7e3ea729e9fa568fa3227eaccce2a82ac62663c92653a74b58784ecfe06b7067d4c34c3462d14d5998549433326703378d530481b6c58a5a8893ac55a8589930347c8524d4e4cd0f28df707)) (br 52 (k 7 16 0x69c6d3f40c5b8b74150341cdf3311f2ee6ea38492387cb560e5b9c6b504920cd343c7f1a68540e1a8d93740c7741daa40b4487a0a83bec3ee1e5d99e46c88a36869f73f1f2cf2de42a667dc3cb7b26aea726785c2baee8e17747b3911434fb138a32ed033ed4f20a86a9e999f74755c13d6a999f70f3384e9846f2d45a9bb0d354fb8384f16c9c89ea312683c0d6e9b) (br 47 (k 8 15 0x51ca72dcf92667d8fbab90d56d2b3ee8e5bcfc4f87f2bb2e338fbbb8d10c6a715e8f0f222409334552b4e8b54ce1a16a8ac0dab0703fa071b9ba0e434a706786a072f43d3f26a3f9156ac1e6641c97a6e88a0e4a51b87a9d2bae82ed0319e5ea399e87a9ca3a7867a8e9baecd329cde1bb0d0ec9bc6c69a74cb21e83a06d538d6a2154b4a42d8fe4850b0d2369ad7442abb1114e1ec150720f3920f036893f41c94c3df6a5) (br 42 (k 8 16 0x22b0f28a15e363edaa374cb868b1314bb33c2e17a6dcfccf13d1c2c4c59f97646c6f53d333ee8eaba1e671a68d9768790d3551b43d9ea706f29cfb40881a98a12d61a6ac1c2d61a22a3aa8d02b70b51be8eab9a2538ee20f3321e88a2a90a9c29da665becd1408819b87f0d31ecc93f98226d76a72a629d1a978f61d5026f0d31ed4ed123e5d85ab5868409a2a8cf46d2b50d151869f7394d46990238962a88da3c976518b128667151a28ac84f96a9332d421b2f44576a73edc6a5) (br 82 (k 8 17 0x5d9467751cb74dd030339be3e1bd5f9f90324e5e4feaebb882cfd0fa384d9468d5dd532c56e2747f324d583ccc4d88326c359263d936850ce42992c1878c181883b6c7b38cc9304fe20c93092498de8504b4193637a742149bbd9b6819fda647d1b1198fc344cd026494260c151140c6ad1c82a073713a215ab075da9c8d89bb4e1a4e98214e891367b24dba275961430d3e50740daa71ad41470f4854b46cd340e6eb386b24ca332c67cdeae28e8e19e58db54932c8e1dc42b4c3b9fc97c0d4e0ff0d2056e2230f1124993aa32670383b44415a656d49518d39f92197a0e47d49514f94bc5bca5212a61efb) (k 8 15 0x2b68fc94612d4fb53c7dd5c7d99e8790f33d1c7da1e81a9c33a06b713aa99aa86c1caba8e5396e43f168390f415114b521b090f55d3f0a340c1ea62d48d214aba8e8396e418691f33d076a90f54d9740c3394eb1d1c3d8672f5039fd9d578d8b132442892a328d20c33a145a9d28e33c6c8f99e83b54336d14e13ea719cb29f22b94f47878fb55c7dd1e7e146812d4835b895d8495d4d0d354fb83d643ed123d84f56aae9a30f3eeae4450d43cfb1f667a394d56c7b3042b93ea3c3ccf539035b8bd0de53b3cc5206db3560f45))))))))))
(br 162
(br 77
(k 8 16 0x90a229d206bb222b116a8c87b27c53ac46924e0a16f3353c5d9464bb24d1889194150d2c4d9a06065b5497dc7c0d24fc15398fa468da6a24e524163290843632b4d9453ddcb127e22cf24699a364cd1b889f28c8c0a06d31826ec646ea9b51948fb90c3c1b7054e4d58fa6a306327c8a73ee421a73357623071053ed0d14e891135b4fc7b3063e17a6ab0f1f3ec8fcad2e097829f688c7eae47c196d38fc1519445333e68e47d570adad673c09254cd1fae8b15495d2a5335cccf4714715ce6ae95281a9c649626da5e1e17ca7162dd12d4f5334e52b58b4c4092258b560eaf)
(br 72
(k 8 18 0x1070b141cd52b4fea589d2b5078c8c92d4e262984628e24f10e3b94e83c0c6994e719629716255aa439a965491f4de0647d0d4ad0f46d351931106f544d23dc652923254a6a33cc988a524599a4243d1b2bc2de1f4b12641d33326228f95643cd3659cc399c66aa5c2329ab6ccb8fa368891f4be5303538b74d4434ff19154a908293f1f5244fa1b113989eca60654b4ce33042a6222a61a7cb2cd52329aa427cb756a11f82a4281cf54d23f0d23238a75a21494a53548453c663e46596732a5f6a5)
(br 67 (k 8 16 0x2747116a5693a83c6460888a25933509d6a8e229d62d321ec509d204f96d962a9111324b11c57644521c98af43ede1e871346063447d4450d274e34b92343d1b3e48dca465c8499aba94c45a6242453e41a31f48eb695ac56e2c4815644e9bb054e4f919e68c45520d123c818fa5694a370540c8fc1cf948456c466a44439a066892e4448a444d13d8fb46c973453e6ac7c9aa7291a6e34cd599c1c8393ea99aacf2521ecd599a6e90c3e32a5) (br 62 (k 8 19 0x4450353d5720695a5c86a1edd21e86a6ac13e41cd5d25ca952c7b32cab87a6695d1c50e1e8fa0a86cbc1dc88a5686d1d1eab9062ad3a518bd4bcfc444a7629ba29d7a2d455a75ab0709f1ed2fa8a72544a240ac268a563ec414a35123e67b4561306322c268c1503306364dd2f46c99a869bc661e23ed11a2c4ae28107f18d92c18684bea25ba330546c5463e97c0c8c919a8c3e52544c1205f2434a3a473d0fb3460e8da1a344fb5be1f1f23686aed299086927d29224b54142a54b9993f4d6bad338cd10f21524995b1908a79b28cb4fb3c5dcfe318e2a98f6c93e622a5) (br 57 (k 8 17 0x2256a37a4ca31129d23c449464799c184533ed3a47946770a93089d1ecb11c56a7da5c8fa061267b3eccb87a9c5a962608b16e956204b52c5ab0713a0bf474dcb741d51304de9086aa047f0fe578cb46da64bd075d9aa890b11c5a657a4c3b9a6818c6970d38d8f65d9829f53929089699c66e9f2949aab146482a32710893fa6a8da327ca1b2130490a522997609ac2d355d435a7115a883a1b1f20acb29a82a530321a1e8c94ec44545219ea2349688584d13063f0548cf94850f0d14863f19232484d19aa0a7c95ea4c1df6a5) (br 52 (k 7 12 0x1263c9122749325c96484b130486c44be1aa86c84b1306c6a7ad42f90d545113069e6f11f408a24f52990982fb11f8688c9367a2433d1e8932c4dad113a204831f637a24bba94a33b888c7d2f43eae434f9444a5c3e8e0f6b534cfb4b8629846f34cd51124e98ab53ee0eaf) (br 47 (k 6 12 0xd5838b340e1e932ac8325ca30d340912308e21fd629d23694903224931fe9e0711e52e4f926a7ae8b1444c15a837a248328c93999055250724d1125e6ac0da243df6a5) (br 87 (k 8 18 0x2a6a1c141fd770314b1153888c94db3b97721b252d52f1f1290a7a9a7f054491e4992efb06d9f6778f91fc38bb53ccc3ec7da5e3f2b08fb392606fa98ae58a24a324d4f4f1054644b94afb4463f571638f91f86a22999f34712e658a53261a94a6a909f27d85d9967dc7cab4ad2982cbc478a5ae8224c3190ad43a58533eca72955214cb529e063ec4e9c68fc65432a52f0f13a54a825e95658889194ad2744ea04a92c5a6608ab222b1628812c5ab07) (br 167 (k 6 10 0x6996ea727cab28c699a27d96a176671dd4e89112589f23ed353e529979036a9467f0a94e50d8f97a6586f2d62281a3c3763e67a1ea394e93) (k 8 19 0x949c6bcad453dac53d742750d8899643539465114a606d111b8f91f2ecbd83a1efb0e260a2224288a754d4353d21a55ec5a2445072ed0fc393f40c83a92d1bc90341c9eb46d6305110e2d1ae8699115dc7d2f2530353894a9e664bd334ad193e50f4a5217dddc83a1e07586a5282a06b11e5211c4c15a87130447e0ea7bc907b5871206ba484aea9b0541c65c35a2196a4c350f4d468c152999894a0b1f51d3f41df640c8f92640d96a4b455d15d87a0ea710f8fa96a1a3691a7e83bec9763))))))))))
(br 139 (k 7 15 0x5063ed55444d95665c5462c644e4a9455032528fcfd3634e96958d56589356d56f922aa992547e7e81c44948ab54d19b692d36eb615d96fb08ad4e4a8c8d324a85153c09cc929975d27b4b456530f22a5cd8951c69c551f6e91fb686aa6c96b6d4f0d) (br 159 (k 7 15 0x23f250c33310f559965d9f4fb256999f6949154a64a2a53540d33889493ed771f7331f662c7e1e2571f8292b2ee1a2ef6e434fb43f4e1971f3ef2e870c52ece34ccde47d332ece3bb91f4ac99976772b93313a65c7cb1314bb43d9c47e0a9991f4ce22869f6445152ba8aca61f57) (k 8 15 0xcb25b1f4e458d2d26e3ea59531b6c5d34bb0c95d8a755db6a5cbe6695c3455ca797865a572f29e0b150b7c7e2a928456a72f50632a591547e56f90cb9688755d678c9674ac778abec8aa1a8f91f3e505256a5c5519b38cb4ac65976adb061f4b5bb9c361f4e096cb14f2e4accbb3c7d0e136204a55d8e71f044c7db64da970d53c0c2ed152942ee1aa9b766694a831117669ade82a4a25abb5456f86865956add8d6f8aa562865d9530d99a234725a7da1a4b62a88896d1d594454b8c8659567dcb6864150d52d19446821dc7d8e2b3a1ca72ba8ad1e662934d1ab594444d9566dad6b394f535064a5451934c14f2dbd9a65196729ec6aba668507c9bb2d54702731b6658add45195283b635737c9675d2ce31ab6a9967151773baae53d2e530f)))))))))))
  · exact (br 103
(br 145
(br 141 (k 5 10 0x18f5ed2e6313c5755c1feb698aae9ea4eb31dc4fd8a478ce3babf4f) (br 93 (k 7 17 0x26aa8a9693b445eefeada6e37ccc9bc249ba4e06b26cc6459670755c54cdcb3a7eb726f27c8893acc6322f5626aa89530719c9fadd271f89b44d82a111f55d074d847c7d075ba4ec92f64591e93a7e23e6e4fe2697) (br 69 (k 7 17 0x344dd266a592e93a949d083ce56f2166650d374bac650c8da59054a50993ac447897134d92348558aa4255064b91ecd14626b0738d3799a9e26f338e899ad7074dd2b909074dd2b84a4abd26650946b1a9652a4e5eb244dad69b90738d3799a4e1dca92dc97a5946c116b4a6aebdade293094c53d4b4bdc75054a64eb32929ea4e12e5ba6cb3a18870ae9b24d4b15293a5dc70f) (k 8 16 0x47ca1cfd6343d2714f9fa3ca314693acc4399387a4e4b92725c89cfd4f39884acc6363c3250e5b92f3f43d462df0747d4f68ca7cfe660979fa8d930e6c9c9d33dda6d8b22649d1f41ce649d074ccfe4ccb7518bfd0d3f0e27747d134bdec41d4fab8a7add5728c28d0e3bc4e7e2f70716f1f999099392755d4387cec2def617b4d966b3a1c6765c59a86bdade1e13647ded2f5b1079391e10635c1d135192f4b20e4b841adc2f69b1ac8328f2e5ae6e9719e7e1aca311d92a82a7e5c8715f5bf2e43a9fb72d6afcdcff2b))))
(br 135
(br 89 (k 8 15 0x15344d4362c4b5253b893cdd312629ba4a4c54193d0f168b14349cf65cc688ee344f74344cfe26c96219735fd67435132d893d0d177b14e88a628493d4b64e4a52149e6e4dca789a873b0ae953474fd3749e4a4357b5953ba0a12db13b0ecfe495630fe41cdd672384499b6d5450e5b9574dcb7c9af60a91ee6e4759d572dcb62429884e1bd1d57578549ec8353d6c89827b14375b4435eda7bf8be11e8e44cee539171b) (br 137 (k 6 15 0x12d26f1d4a498a0a546535d31ec3886a429ba536b62d1b4ef46bd89bb39374eea6a706ad1529a396725d7751ea61364717a51d5e58a5c8759c779f8a3a6e872509ba5d62548c15395a6498ad1) (br 113 (k 7 16 0x44a5a4a94241ac454b04ad0b3d6d9b2b77b2dad62b4a110c4b14c5b6d893a548920d16af25a52d734f64ea1a4a9308751c6725db635916a5a8c24a96d0cbd8c625c9c6097a3caa42ea1a8d45ab63da9c3b829e4a98a5290dad8b12a53adaaaa1ab3ae77b24a90d6e8e25b3fabaa64b53f4f51d28f25a1857a9c77287470852a4eeb7dde6635f3354ca6a7a98a5a92d0e4e9b) (br 155 (k 6 12 0x5897a830d63bb1625c6b54e969dadc5e9821114ed061787629b456e8b17c5ba8c0eead9ad3b398f64ed4624eb13243badc18d12bd4f516a7) (br 161 (k 7 12 0x1af9391c23d1d5708f9717b4da96cb92dabdfc4dd9c15d363397c4ff2e4b6ae2de4ea39ac51d3651e5a4f63a99947929dc28f1198a769e83bc4666305454465a56cbdacea5ab64b0a91c48d458d6ade0e3a1ba60a8b2d86849d67458d76b1ec5c4955a50d45aa78b56e4aa7) (k 6 19 0x15e51a6c2722d5327b4b2f6c7aa6b39314f525484c7abe1daf71b54c12e2b88e7d2a55961d4755c2fcbacf3f14e84a2298cecbb8be53ccd362cf3f29d3352d075b29677))))))
(br 110
(br 134 (k 7 13 0x2ccc314595a2688a3a94929b191358e5aaf0a32be5a47d3794a3b571434d929bd84b96eb3a8f254a537ad8a92cc6730c41b464caba59986af12aa2a8e5628c739dcfc588b75294220e8fa6eb75194e4295220c7328d9a28ca529d9226c7747d2b14aaaa5b075793729d8733) (br 142 (k 7 15 0x4dd3156d1f46c44d36ad8974dca353a364dd1b45de4a2a4e8d92746f4644d1f4dd5b62d1bbc9132b6c5cdd1fc3b0c4fd574e51bad8b9a0f2752d1b4ad3fb788d1f485254cd302a2b165255e3e9ed0412e9b2bca3252db2be51cae7e2df2b36d1f938a749e372512b9f93f19eaea59162f259a9c87136c3a97578dd3c14d53cc69e92857d165ba4ea726e8662cdb56e3e2dcb0c9e5636d5b4fd2b50e6f33) (br 146 (k 6 14 0x12728c4ee9a9accc324bdaf94729d8a9a9394c64f1b02e9138d5a49119c73136598eeaf186a39f8b751d874de660d23fe34448e6914ce4f1125a2bea3acf5b4aca34ee7eb1a3713) (br 136 (k 8 19 0x95abd572d606b1dd2e51d04b2ace51d74c353e569da6e9a895b0d5d10a3099a338e74f949411f4c398cfc9595e256b7314a0cd65b4b14f988a751e86136b729651d1e5650cd7b36a5cae0e29d57336b78f87f5353f4b52b9bccc26439d74c3abe9bcceee265855f5755b50512245d75335888bc497359cb323d3747d863654e4ccd91b29991c22c7f62d7359d36479677b2f63f9ce832716625d362f4b39a8b32f4b1274a76292b29d3147e4f1b) (k 6 12 0x55cb5a86b1a6eb9c9c9aa4f1b56457a968dc4c35e9bd748511ea9998db4ae4e1675b27b4f12e9a90ea3a4f2b1531f8d8575339ca7a9a8b12b4b7a0c9ca0a668fcae0e26ec389c1436d1b8fa272d)))))
(br 130
(br 141 (k 7 12 0xa394f5b0a751e6a96a531330ecbaeea39414feda525414cebf4f29ea2a8e5495351e6a29c775de6694c7c4d4ea458a0d7d35a395f52c9719d7b51eef2b4f44d5334a63eaaa7a26d4ba7d5c2baabd053d8faaa1168fa55a34f65727) (br 147 (br 155 (k 6 11 0x99a3d072cc418f65d9b69594e8fa5cab9452573355d1255d33517229ca2c59935458f636533959fc3591f2f5163d88f1ad075d9b673) (k 8 19 0x13322c6d9cccbb0ab9acea1aaa5347d9888e478d15357d4760e28511598b0dad675cd1f2cc30db299a3f2b1b38b36d062bca12cc5995a831d88f2cc4ce56459b683268b31bc59a0cbf9104717d975850650d614d91eb992b23eceaaa622f7414a5c1675311b24893199e4499a83b58f96622c7d1b2d131a6cd7583106c3a973383a54286f6b59662671f5553d50db636c6b3397ba586e52c6b2196b66c6b52c833990726648a0d4b4586d917434ba9cb9b36a58b64b94318699c7cb32666894f074750944899c1ca759c3f967431b6b3a6acec7c8e297072c71f2963fd0ce76d)) (br 132 (k 5 10 0x9bc749ba3b334d44fd6e23b3f28c8baf95bbda66a5a6b2b) (k 8 18 0x20ebfa9f3350c97286a79773f1b73714153d425193f30d5e5053999caca5941283314b53d9f92d27eadd7d6d50d4b9b8a08a168a9f3f143a2a7e5195f4b9584d8bb16d4b20d6fa734e871365ed4b3b94e4ad5b41ddc98e1c5496ea1cdca1a9e9bd5e671d04dcfd33bd92bcb8a795f3f2df33266a0a9f4ba189ca9581566a3294d4a1a7e4b66e4b66a106a5d0d4f4dc16da51bd5216f715ee965dcc6662dd352964bd0c9acde522be5ba873f0835b90e83a8e9bccc1a692bfa6eadd2e571115e5d8cba5c5dd9c2ed43a5cdd8652e9e2573f4d44467f31545634a54b688578d74b53c4cad8524a90a83a262f88330ca32f697186bb0c3cdae6a1d144b9075bab8a7cb6c62dd3730ecfaae2d8ce4dd4630e630dca55792b26f6e85157379072dd5b2da6ea9157af95fd7a6f5d1572d8deaf96e9baee671f))))
(br 100
(br 134 (k 7 13 0x4ad255754516f2113a5099a5194a608cd59892d7d7b2dd4357cfc22c972be5a50e5234643570304822a8d32d5bc7d46a876330eb68afd296d5bf122bd6faf8afabe8616c8309f5f4dd6e2bcb766ccc26747238ae47d2e838a7acf3f4cd0747d7325d375b8f6bb) (br 136 (k 8 17 0x9d0fe4d8b362a64238e626d1263176599d456ce6b713a5755e539666296e2bca72ccc518c1f52a629424eadc872b8b350ca72bcc503ea54c52b9424eadc1e29cb3254c519a628a74e942b7294871084eadc9b50cc52ba4e99a2e8eb9b09d5bddca198a5b914676525aaeb42528ba57555296e229e8b3469a2374f5742eebea5a6f33346ca3343aaca2ecb7a25c4929a34d26e96aab65df84bcb5734df5a1f48b15c53d5d228af5f0fb71344a793146e66ae9a365cd86693b655cc57d2d550b496eb45d966a5c49a4494a75786d3356649d767b0454c93642845936b720d3a20ebb508b75194e28c85628a73155e2149950d674119b596bec3ae6b4a96184a712a539765a106fa1e92d2695db69134b4da097a1a6d3ab1) (k 7 12 0x13ba2c9c2c75f4dee29da9b3330ebb94e25ca7af8a297b2b93c6c2d33f4b5395793f51ac626d763163713266a3abe5b4554b6822bd4e6895710b332ec968769b0ced88a21466f278f8a715eb197725346260aeab90e53a6c7f8dc845797628cbb27a96c9d6312e51977378f8c549e3729)))
(br 150
(br 80 (k 8 15 0xa1a6f330adb28d258d3c44c832556d5884b9d4d23da644a906b6d04a72aea194b26ebb22d1ba794336ca352d4f46d4e4aca753c95a9707297432a6a5a56a7a0ea1b8cabc7e822c3434ad3746e671d4f49aa3a47d3d52537999111aa8896e99b58348a288d9489459495b53da08b753c8438c974ae7e5d8af2ed161c695cfcbb3789f977413e89b50cb7235324fd6319c8b162bba788d1d565354b6ac6663054f0d27e635695453386a424fcbb89a3e47d399389b234a949e3725) (br 65 (k 5 10 0x29699c75274a52508f99c7d131630d1434d8f6458a19873f22292a3f27959b64ad2144e9697) (br 60 (k 6 9 0x44c3368298922136a32a4bd60c746097b211526ac348897a4598612a3eab4a9136824c8a92b461af54e97) (br 55 (k 6 10 0x13549c1f57a4898256a6c50d1321d365391ea91c67f282988a960922264bd0e6a32cc51a9e4247d1b44e5244e4a12aa930499132a8ca61a8d) (k 8 16 0x55ca349d1b236899414e4532666d55e3a44d0722642304992c61b5f266ab8db9fa4f370e341ca723e3a908a329e268dd2c359122dca62a4c12f4992c4ee25671adca32a51e22699568b6b0c5322c7d2432514d61c4d3658c89d2c36e3a92a23272431b53a5c2dce6938b33f844ce6318eeb9a6c93b6c89cad4b5788d92195a867189b4117a669523ec945d95ec311e56a648d9b6a74b91c959b635a3647521436be1ccaf2393355d3f49e6e127b188aab88b9bc7499a8321a588ea4b1f38c53a4b130bb28d8653a4b3748456912874b94490893a6ce313426accc5a48458fb49304171a6fe49d4b2f8a32cc7f49c8b9b90d929371dd078986b38c519768f08dc965671a269b4b96c8987f1a4958e94190913928992a4d52c61a1528f1f4770a99292530e269b0b73096361916952b52e65)))))
(br 80 (br 165 (k 5 9 0x1439bc74a0a6b2b112bdc9d1b44c9384acaca741d4353e83110bbadb0e0f46956e6f09) (br 170 (k 6 10 0x13d9394956e570925653a9e9ec6c2b54d23acaa7c449f99156d3395a230d1498da7688c9428a1a88a564464e4450dac9aaa1cdd13) (br 175 (k 7 19 0x99ad2aba7290c7c2c32755d218eadab2a6b494f54324ea8aae51aca9cc1d1b20e5967b0917346e3a3e99a56a9a2b68fc7575536f615a50d9a691d4b1b2c4446c8e9cc942be6656d67146b338e7f0d2374f2421067196651cac419c659d6cdb226bb9f83d9fc8b2ee664251dab899cacdb4ec83966bb1024ba2e4f37) (br 180 (k 5 9 0x287495b52527e29d2eb993341d6c83a76545218fa4a8de1c8e99b7121ac127e9ca4299a8737) (k 8 16 0x4cd2b4fd2546c92a7b270cd3655e5187f5c5525394946ca317d5a5d899c7535435826f09b23e56bf8ee3868ea6b3f49dc622292c9d1b8f94e16322e3a88c9e86970cd99aae266775867e0b699e448b24b3993a0cb09b6b595195946459215d86ac851fab8a72ecb750e66266b3cac5b1ecdb4ec83966bb27290881999228b93cdc8e85794e56c851d8fa9e4760e27eb3a0f212ae90c7e1a47d4f92921161ad97689ad73f0fe5d96f3323a92c9e6f871768d8929fc953055bcd96547d4f41c90a3f0d4970e47cad9832b2552524eb1d0ca74b9574fc45c9d064ad212b4d928c8b05b94642bb0d590a3f571b69d9255d8974e517279bdf42132b4dd3526e9ac44bb28e48c95139faae0a1a571d426f741939654f54f47d114963773))))) (k 7 18 0xb6568e6618f6718a891a6aac4c12f4ad2a4419c6b795871d7d43b58c16dcfc8b1438ea1290d2c5456b88a62366529298d0e66194ed9848bd356428fc9c459c64769668eb66dd5c25292a428ea1b3f22cdb4793f36e26bb))))))))
(br 91
(br 98
(br 132 (k 6 12 0x12728c2c6569bc0c4c525469328e97a792ec88a4a50571346464466217aa32ecaf8390359aac59662919670f0a32ee4628d2b59bec93a6692a564d5654f5175160eb49412c646b5) (br 136 (k 8 16 0x57d4b59c8350c418ef3708d2569ba3e691c4b15a95b2d61e186cf8d74d649b4b294b2bd2713a5eaec5164965206a5a4ec94193b26e1e594579464ea351d55cc49593626e7309f96a3ebb28c9b5a8bb2bca5ccd276484aa8caf2ed570708d4893a5199255acc18430d5e7312b3f8dacd9faae1cd573354610653a8e962ad370c34c91e498da4e92a57946cd156c3abe94dbc47d2e6652d7b4ecc9a6e1e30c99cacb3266a8a6e4edd) (k 8 18 0xab92acd3716260cad3d167350ad6893a3ea7a4ed3392cc492cb4938ab818ad95eb7cfcaeccc9fd2c95b352712d4d9570394c5c4ce466e8fb24660aec6ec9c26d2b9198303948c93766248cc13ec60aed2b96c7c6495e2369a5ea821acab1ba60a6c8329c489325393f92acc9d9566096737093205ba49d8259bee52535714ccb15041cd4ba78dd5366e59ca662283514cc49d5d7dca65b0f41c7d956ab923a58fb18266b75239986ea4655a8e7e22f4b4cd310dd999cc375473f33866becab4ac335ba98a47331414c4d10b346b055616683aad23cd876574b6bd84ab748d9586eb64bdadcfcfe09355d66839ba60bed2b1ba73182679384daac55c1c26cab60bec8312a5e88f26d624cd2746b755e4c4cd2c4af28c5194e4db05230fe2d8d62f6b62753651ace1e13f454cd2d41c40b04345319fa0e60aad771d)))
(br 102
(k 8 19 0x54656479f6dd0953463a86b052310f59a9e0d6a5d3d1e1bb3340d2395ca45997b3d19b20d736ea6e6492b9192e4cd0348c9749c8b49903ada7624e9c935654f424ecaa8a7b2123b2d27b257d899a4edd56d073052340cc255c419921fd257da6e91ccc256dd3ec973fc9cd61065ca8c204c33fccc4f9272740ceb1f54c838a091e93c4539495ba5294118456c84812467a23cb92cea210d43dba529dc8f116b39492708d45cccaf1cc4aa8d038fa74344ad23e3e26e47c7eb648d2d8389927432a5460a12d12b5f60bd59d5b9f97c972228ec1c8ea4afb55a7623e88a9e8f133073ed92bb)
(br 108
(br 144 (k 8 17 0x304ad2f4a597635868aaebb28c9e4fa56459f45d99c56e7e1ae9645c5c13ea48ee992063a9a92b2e4814d45127e4f60e99234c1a0a8429b3f445174cc5d983418395f5065614f111765ec1cc1266a5917179b8834de3eb511d71a6295a668b8889449c9764b99c4ba6260c5e6eab20e1414ce0f49177374ae7ea694d618a728582474ad98cb471a2e2ec6bad95b4d84bd2d7b56ca5af68b26c50aee0e2feafa5ca34fe5723035a5d3f23aa5cc4c1545279b9370f) (br 136 (k 8 15 0x99a4edd4dd2d25d0f25653d0fa991fc495cb6839ccd1f9896a4c6123ea344de4e96a628fa7c25e5a5593f25d276e93156d3787c74a5a564589b47ca69b44194e3e936a541c9d9373f5a8b6a346d1f60a66d8908d1d54a4ba6365263414755614a368f33125e1ed1244959162953f1534d82897264a9968959164d89b32a648d1369fa4ea56e88fa0c8f26d6ac30d15949f9b88f2b4a726d5b47d6a11e53cdd6d5555b47e0a29d56bb) (br 132 (k 7 16 0xbb26aa117aa0a6ab513b9b936a1c1456a9a9a9725d97b2308d919573120a98a6a91cac2ae0a3cad246942a694936893c152e5346891e971b5339ba82176a5cde0e25d272e4bd2ec939776f4ce471d12b2ae6e5aa824ae471723a47936539334c69e2e4d153e470f) (br 130 (k 8 18 0x56d6753c56d9b5cca32ed6b57e7ea5cdc1dc9b2be7f430c15353fa1ab629b434fe9e2e5a34fe6f3305ad2e5b64d7b2bca39f9414fe96968c1296672b2865d91e9b97995c9c9f85b57651cfd4b9b9414e51d63429d765ccf5835be4e9985d97b279693f306b7a672795c1c5da5626cb1af6bb1833b0b9a0cae4e1065197a972fed9a94a0a52c1818c1968bb49ca6ab66ed7c834de671f07d1b54d23493c75a226c61204c138d7a23ea10be9b5d847c9b45a7e93a073353d73232464fd414ed334b4c148e9e182a0c754948d2da195d52460ca5274b66f0f) (br 150 (k 6 15 0x5dc7d0f0b14c5ba11a4b9ba9b2ac55a9c8ba6653a8582549371f4c111fa09029b827e0e47d256d47d374ca6653a84ab5d8b2a6618ab27d14ec12a4992057b1d) (k 8 18 0x12b1dd37137156b9374c34191e37527539c6a794b26f3395c5c9b8a0a9e41d164655caea76bdc9dbb1f14f5c9065394f6093f54445956b9305279bc3c28d5749c8bd2d2b22d7241c9f68828e6f3f08f9baec2b254cdd1f6557b5dd8d5726e95ae64e6bf274cc5da4e9993d4ce834b5085db4443176a5cc453936c111e4da5c6093b415593322ca59379fa664de4ed111f4dd4255aec4daf44ba4eb99188b2bc9f23c9b29c791f48d2949c8da309523ca965792e28e7e93ae43e8c322c999027d4d94e4cca750b045653f4e6e2a48c245ca760854ccd4b4fe62bd6e8dd1b45769e9b1dd7320ca705585dbbcb88e26efe14ad1304d6a78ee53d0c50d1655cde1f1d))))))
(br 110
(br 94 (k 6 13 0x12d49cb508326c8f8e9254451a476ca0c254a4e9cc752516b1153ccc88d449c92312d3756d3b3ee66ab933137999fc88d5c97358ea9385ca2c731fc39a8d4f1f) (k 8 19 0x98a5a26f1192888ac60b3324696a1b6507399a1e5792f5b24a98a5b3d1024ed174b51113a36abd621f6b1b28551f51a45e832912e4e899a2cd64e49751c7c4451f518fe9390d45d114b53d47d16a709b25a1dc9b8ea4e6611a3490243a6c43d36931f67728a99a7f2b4dc34926b31365990f499ac2cd26751fe522ca774ec9994687a4d5b544a153845a8a9da56a312658abc5894f4ae3a82ccc94ae7278fb04ad12d948774b63a86a0a13651cfd4b49d338888323c3f92e51bed5b2672b8f89588fa5a2c49d2b459fd3f28cd6146771a42d4a399c7cea28d4ec3))
(br 104
(br 93 (k 8 18 0xca3c956609631d424c917b4249b9fe3a4e61a9985e6829ea6e99c744f5338ea1a9aa6486b264227e91cf5514ce4e29e4aa110d50d5c3494e83cec5166e474ab95f9fcde4298a4a9da4e41d312ae662ae531115b4ce0e48d2953d4b4850941c2af1ebd917337d8fb4c4c14da4c25e0a5a9314f5f664a6e4766a5ed67af84faf69720a7d9933123b07142c1939314a50da88508f24bc75314950d9c8568fa9741cc14c64223a5d5857b54e671f12e4392648c549114a4a216a971b746aacdd1e48d3f4c4c125c4babec4adf1f4d8c12ad4f03) (br 113 (k 7 12 0x143232d4a93048f9239392724d1f5a8b5234a1548b5609279f9cc5496a368a96083987a9c952a11dc90cee7e3eeae0ba60a725496afb4ec6b939fc3ed2650a22a1a6e45d3927e3e4dc49a3efb1f6c59ac88a6e4e2849314944656bd927a996c919ac50becaba59414dd0732420b5b5ed2b2d96635936a155e7e97) (k 8 16 0x88e3488885592af1d494a59564196a4ad2e20b494cd3b7dca441d2312a38a2e662ce064bd9423ce61829b50c8f2ce062ccfb4bd6c4ca0a1168d2ac97554fb4154112e92ad49994d4425d6a99cf42d5254582942f7d9af298b58391e8b08b56df6b9942649ac7da4cfe1fce64ac731ac93ae692a4d2e20a9322c5aa6e071f083ccd5124d1f4690344483d643b495066490324c314e486aba46d4450ac28188649cf42b53d9389b81c7d2e0658691a5b0ad419264b1ac87bec41a0e64a2cfe14a2fa464ba0d1f41cfb14a1a8be4ba6c52a0e8b12e935a905575395f54149449c35111751d26693a071f54ac40c9458fe5a9b45f10345a94a4b04558ab4352145c1e662ac9314aa696649a2cb53065224ca114249ad67a116b18ff5f0c958d16ad9873740e3ea7)))
(br 96 (k 7 16 0x4d96653cb449c772be3a90a2efb2d42cd625387d284a75d82aab2a2ac47d21abb38c8ba768fa9cb3948bb2c57d2da348fab4d943b9c64d966aca8b299688d1f55d988e324f1f0eaa8aec49e3e2ecb32d95f2990853ca4bb09b96aba86ac426e3ec382b2493) (br 73 (k 0 0 0x0) (br 94 (k 6 13 0x17646a5c47d0f234d3232cc4dd2b4b85d94f6f144a994e7d838c49a62e87c8449cbb25e3e87a2e23ebb92cc42ee432d1c64cd1f38cae46c448fad6aca1e13b2343ecb05) (br 100 (br 89 (k 5 9 0x82a0e8895743d3f8685d436cab11635b14e948cb3d12e51a4ee3) (k 8 16 0xa111a61a9c9d24ee3142bb0d63fa66415277194f38c9b5d882b8c8620a5ab8cbb28cfc1ce4e8189d2c576535555b53d4b458c142ee3e87c84da2ec4a9726d1a8bb24296a0a889b486206a728c952bcb924ab128cc4719762c48d9490f90a0a2ed0552ca34852745c5dc7c5dc0cbe4cd1f142bb38c6a17671a548f9c6b923c8638cbb12a51942b128c8c2e4a1254ad92923e3e35a6d620af1ae529b4f462caf4dc7d3a4852307d22d362be9b1ac6d4a96322d1f1f121b0a7b375d85a9863e89b2ad2b8ba0b2d07393c4418d362d8d68ba571f132a171a5c536669f93352451a9caf2caa6aed1f908b2a845dc7caf9e9492bd1f4f6722969fc466238caf2eca71765391771c465a2229dccc99ac45fd4996a4291b8c3fa9c9696291aec99c7e1a25a91a568fd942556aa79f653ac60b07)) (k 6 15 0x1054365a88a3e971cd3311eaf20a4c8e647aec4b966a911f829052570945df6a515e5d9f6ad2e452a0a256972963e4fe5ab5))))))))))
(br 97
(br 83
(br 129 (k 7 13 0x8f93793a67052a24daac4951145d7b4d84dc7d1726e92c46a2222bb26d1b93b25350dea592e0f2bb2354b9b92946c9b55b64888dea5a6e848c3cc4b355b140c5558763dab73749e228da3e47e0a4be1add) (br 87 (k 7 17 0x2666f25d5b11144d925451359ce38290d6e83659ce315d2c8fa2e9381dc868bc9d5b4bd43d5927398b3a2e96b07274bd0544d09c9b0e51871c9d13bd9134bd5327296a4317a5859e3f2756d5352c629931750ec6fb03b448c5648c64a92ebb) (br 93 (k 7 14 0x214d938c1b28926c8fa6a6e6f24e510ce296de938fe224e32a4c53c823c95265b25498a791fc8e1e5612b4e3314a2fb0b9ac647d214dea7270fb93d2d1b3186326c7f13af69713e3faacb388fc9cc52688909c3b0fe22c9) (k 8 18 0x3ba424165a27db218c9f8f9471ba64d8c8bd0ce6fb077399ac3983f8871f475f76b26c938c63898a548c914942a5a5f59317db2fb20a64a5f4f44c20ceeafc7cff1b1f6086c993efbb9aa63ecdd325051eef61314a5b262bec22c152d10abcb74c98d99c68d635cd7b45cb37d91f486d65ed364a55b44c54cc63bc7e36971b2549824249ec75177d8f61ccd627a98afe299172a6b6a79ce3620c6ca7a94af68bd0c9ea878b2228bdcc64c4c8bd6c415096c9ba49dc6fb068b6485446a23a9ec1b3175ec9146aad1b4bd2c71835d2c7b296ad8f6c92ace68d8ab46c4b5568dc5c3bdec3798cff3309bb0f1f4256763c8fd1df6bd8fb8b8c50ee4f6a6b3cdc6299317a59361f6a5b7505324978d83b9bd4b4de66a3))))
(br 75
(br 113 (br 147 (k 6 13 0x24abb3ed2b1665da6e29a7713d2b2cdf71d23f21157364af60d434adf6112d948557a58abbee8227a95b65575ac2496aaf1716259a5a2ce6f11) (k 8 19 0x3ba5bab094a0afb6c8fb26e5b9304866eaaa0ad9526b6969057d96c7311fc5b3626e8bb596b47d8b66c89a2d362d85b6ac9bad91750d097dd5c9babe4dc8f1ce7f872862828ea0ab583367d56959f6776bc2d4a589a86ad956959f65f16a959567da3e7f7b0fb8fa8ea1a262b69b3ee7f6f2b67da2e5ed435cdaf65c8f1fca94dc6ca9254d6c3b91f6b1ec8ba0afb9fa3f6308ba9854aac2b3ee7e3ec5b8f8b34853f95abc2ae267da56223519b91daf85acdd579a888a133755e86435534b11e55d478fa6eaf91f4d54b51d372391d2251f344953193f4455744d1f3f8abd4c4b4fb2f91f3f47d36bb)) (br 93 (k 7 10 0xb91a27f081903a89fe6e8f0714797268cd44784a9a33f27cff130e2688c65c88f2e4d19abec29afe47ee617268a7da35ed3f23df72720a2beb4b2449ea645a072d173058f92d414a8af645b24d1898c7a8f1f46d274fdf69b) (br 108 (k 8 15 0x8f20d1f26c47a3e4d882a12fb1f71f089425f6559dc47d13415097d8819fd1355a3c8ea8693a3e81a6c3a41df4449434ad1f3ba2624efb2bf2b1ec84aad1e4ad5b55c2badf4b418774ac3b8362bcfd034d9d44dd43a58529a25ccd5437d8fb44d5650d3540e5656cbd8b7434ad1f40d365f24e4d95b11ab6a5b139096355e3e8187747c830f655a3c8fa6e221f6ad9371f2969fc4e0a4dc4da6f274ad1126e95c5e135118b8fad626e0657af611e23c7ec6a5ade23ca5c4c868b) (br 88 (k 7 14 0x9ed443fd0ca1a6e4c63f270b59693d2ea6c3f93f4dc345991e5bd5b4da343d895a6f1140d051163fc34b79731fa883ecfe2ba6f3f52e8660c471fd6f545472dea1c7e4e23a89286b7acc8f4691d54495a87295bc89a2286a074727e8da075b4db7482a222957d94a3e47eba4a5251367a40d1147e1a4463ad1) (k 8 19 0x81264236a22be8693b24cd3448d9f63d87da568f2556a206b54d9825e89b5193e548fb26cb52f49f106a92b649df654abd122565196a54a548326e30511205ba649aa891aa9b10552b44b91c87b2d4bd28ca927c4ac8b5793e51952892182b12c7b16a4f94620d5289268b528ca90c93556a26d4657952892b86e9aab522ca91f654abcb930c7c968ab3ba060f6a514a48a6cc12f44dad44daa49f1f65a936689824f97a26c8354a263e75)))))
(br 87
(k 8 17 0xfb2cc314d97d87da0a895d9ba7184498a2f52ce3418fb38c83ab91e67256a19f650eae414fb55dc60c595ddc8f105bbb8e6672d6340c7b3eccf9f72b8f95715cabb8c226fbaba0695c7f6e38c7f4cc7d8f681c7f4e57c5ae66831c6ab3ec6e91f7d95757cb8fb15c89a8695a5e7db8c3ed05aba071fb39dc23c4715e268fa86192435bb2b44d1f3b95f52c5b2ec3b8b6378ceab718c538d674719282933256b99fd06478486beb990647cac225af3b91e20c8f58a2e3e089b1ad6516ce2793e95c7c55d418fa12b11298f89584b6494a568ea7e84b15f6315664ad2547ca694a294b33063a909634ae3efb22c2cca584ad5c614a8ea3efb4157727099cad5b44c4cc5faf59d0613355cad133b8ab5ec8b10655cad1e23d5b2672b8f862d453d47c65c7723e7e9687f20d6f93ca462c742ac8920c956cc85f717)
(br 79
(k 8 15 0x344cd40c374b526c58d6f5ccfefb9388b51a371f07f55906ada3656d1b49d1e40c8b56c5ac6e3e40c8fc9d3623e549fc734150952c938ee338ff1b0fe46952a37db6445c7708355ab7373ec47df64dc9cfe3ed2739a962ad4b23c47c4c8ba3a84bed1f51859becab2d63656c3fb06a5ab73747e06c51a2898be4d91e364a5a7f3714a4851d60a62196ee4251b9fc9df64fd272956a1fd56bb156359f6458a5ac73712155d5c5a95d76e3)
(br 59 (k 8 16 0x49c8d0fb2354a26d7255b6422ca344c7c19c8e4d95646ac426cb36e87347d92112a319d56c515659b8c28cb34750d6e8b613626cb6ddb98294b344dba8b16d1b26d0613281a2c6b1ba9b304b328d9255d1b1c65b09b99aae4acb38da0cbda5773286b9a5659c9e0a2a459c0c599464848f9c6589533328d176b1061b12c5b152819ba414c9359172b9b81847326dba225a2b114f5ad2b50d7b9f916b1a3681b645cc8326cb350d2b889334fd4745e4a266a2a5b371675726e95a8e3a2ce128db142daf6b18b5abf3316d639b91144eae45b8d5614a56967271365996c8fa2e89a9f931cc3664ea3dec2ce4f63242598c584a3b570dd9ba7e4252b44e8ebd921426aea323e3651fab9294b525a3c6df67f) (br 55 (k 7 13 0x1032cc7d96613641cfd032ceae570dc22681a8f4f6bd362eca6419c66701bdacfb9f9165d88e20d3f4ae664acb381cdc359f68d94338d1f4d84dc7ce345976152c538d672708e28cab294ce0ae8fa8c8b2ee6e1f633916359c6a52b49b136bb2ce4e8f) (br 51 (k 8 17 0xb9a267dcfc6315b5ed13a19c67d9462ad1b44cfb38e9e50d16238c75702fcfd8a46cfb4d906239164b66651c5c1ae5611df671c9c959f60be9594a83558fbab9169388b5d9132ed3351cdca7a0a55a569bc0c0e35e9bab52e53259c18e961fd77373ed46324dd5ccfb4d840cbea6b14470d1989c68d2f65191605f3f5ed768da067f0c540cbea69039a8aa2726c62a6a238fe432e2c5a7a29936dd55903156359164dcdd81a364da4e46df6d91164dac54a8f) (br 47 (k 7 17 0x1761aa713148d1bcdc1f699cfd46398e345c5c4708e4f1667d84765cc94157720c95966fb2b8bb56c3d9134cd76ad8dc9f966fb2672b1f69591e6e0b639d6d7760cad957331567de4c55a677b2676f1f68fd8c99ab67dd5c2da6e55a2c7da3e9bb064dec699a56a32571b2b68fc0e2e7f) (br 43 (k 7 15 0x13c3726c4da2c31895cdd8a4da8c5a9f63daec1128f22d622d51b3ec8322d321b2dd1128b0d940dbab51ba6d1ed361629b60882a6d7a3ec9b22c8356847cfd0322c9b5d89ba0a419f6b116a8199ac538d6626c44966835488bbecab9f68ba6d467f) (br 39 (k 7 13 0x47d2d51e66b18b381976470a340e2e370519f71f8b86f571038b8fbabd3c55a36a5a665d87d936999fd4b0ff1b2968b0daa323f038ba3c36656365f6a19c620c9b8f895acf4b3ec2b4b37da564da667f46c8b1ba59c0d1f27) (br 35 (k 7 15 0xa5a367d8912d64e7324e8b0e24da4ebb1b2ab9168f91b143d5b7639a372b0fb50d2938d677b06b8fa5271a2ca18abcb5f71793896cdd4708f9ba5aaba3f175ec8fa920cd65524ab4ae6eaba2e4de5a4dcb68b9988d9168f2a4ab1ba9b24e9bace064dcab44c47937033ed767f) (k 8 19 0x969aa71176c51466aa34294992f4ad1c6b53989b4593f324fb4c47126d7727011ec5959f6719ccad9f7631f6a39f91620cada56459aa8f38c458f6adc7e665d92b56cbb47c5327a94a564a6b6b38187da0c8f1773711681c7ca184cd062f959c6364b3525f6106b9cad6322d038f8fb2e6834797316a59dacbb286fb9b89e4e06e4592759a073711681c7eaea79fc5d8adc0d333f87d89d1f0bb47df6a5a3e4f4724e49c37399330d6375193549c6326d164cd9f22d272824199255a6d2b44ce33ec44d56af9062c6d97da068f06eab69b2acfb9f91626cfb14e3681d3cad9f60962daae6623ec64592b518ab22e07372564d9f651c7c2066b2b5564580b96d5f3ed4f47d362981c899f64ad5b375133ed0347845c0ca33ee6e4cd038f8dcff17))))))))))))
(br 109
(br 98
(br 132 (k 6 11 0xaea7a4ecc51d41cb32225891146e82b9ad229ebeb5083a3ca755d2c55871aac83ad9311b53621c7749d670f24e49cd94f94efb) (br 136 (br 83 (k 5 10 0x37abe41a6f2752d1b06eb7a4e324ab338ab5cd5b3fc0c2d60642952a320e56956bb) (k 7 19 0x4dd070c9afa662671741d564187f49e1e0f717818e69b13683a8c3facc4388755aec0e3879fd365997657146938ab838ab2ed0e5f2be879065190e41d5621cab5d99c1367f9fa668792628d0f5590f598b52f4ad2ce4e818ab5da966f0fe599dc5494b40ca9519034d91b599071566f5da3c2c73750d4b28d0346d564c4891b4b3878b1244b36e90744d274951f46d6a9f)) (k 8 19 0x22ea68a2c919228cbb1fd0329d135edc5592b28b8c92350a5a952b12b25da0447e369fa2e87d0499a4e5248338c9396ab324e439274fbec3054d4f91e55967378790f92976818479672b29e3618259c3cbb89893b763f29113a8a82227515849ba96c1246533513345e1e4f59229ca36e8731849ba1f0349c6eaa49baee4b312b24c44511b59a628fa36822369a2cd4dbe8a728c85204559764fb044890264d348da6e93976a18bb89acc4de1e81a8693cfe532d1464f94e598a7a2e55e8239cfd1b236a32ae44ccd695590611eab29e9628c3ea8292a6653aec8349e6e13e59a667f49c5994f1b23692a6653a8dba2ac21d56e320c4f91f3744c8ba4ea7a6645d3349c9e39a6c3048971a6ea326ea08a94de4ab3879374ad0f4cd4b49c9ba4ea59469f29df71d)))
(br 93
(br 84 (k 6 10 0x4952d52d411463f9072b542265092d87f2bcca2251329cb337c140fa84c1e3a89a3692aac448a8ab68fc4509839c65994ab5) (br 147 (k 7 16 0x2d4c92630511d2e69a52a6259cdc27a56a9e9a4deee6095f4dd2d9886f16c53cdd2d35c7cb58a7358762993757cb588929cd659a5e7a12e9bcf7164df06bd93d42676a58b1a7e9762d8357d374ed4ba8835966975eede4ee3f071375089bc752547e5a29a98c451f649094dd2547d2d4a56ae3) (k 8 16 0x143371432d12e43ad488a7a83b24b98a19683ecda822860a24b7366c1f649134959b2d9075596f4bd334fd5737894cfd2f4b9130f66aa8255a9c8da27770a78fa266755c8fa7244d1f90a130725a929c689a3697af850cb59b16c6f25cab32444d4e59c154123e899314fd394252183a8e38cb3ab9134bd7ef6504c92669fa63050c92ad4e47d1333aae8391b4bd7eda7f26ea092550a5a4c4c15060a22297222875a8a14446c9aa5a93260cb5412ae41d473d8ae4fa83053f84452f374b49b9c68fad48dc14c6143371432d20e9ba82a587d96ad4e335)))
(br 100
(br 147 (k 7 15 0x2d4c116240d6a5e9fc15c8d4bd7a8da063f9221f67f2956217a8891681d356a2d60ea70b5539825ea5c9595f1bc9b8f892a531f25282a74b17d905484c39371f0f682bed4eaf12d28696c45c694962b3) (br 161 (k 6 11 0x11799a6c1bd370320c8b1034da5d4b27214a1bad48b8192e4a517a5a9cb320a88a2621b655052f9486e8f64ba6cfb44d3a26c8ba9cfb44d6255d6f1bc5b09b818a7a2aae2ddce3eaf) (br 70 (k 7 12 0x9fb8ca74cc81c7c25ca52d49facca7719624b49d45d1349531a388ba6f3355c9ba4a96a63038fdb43ed4e23c9b29e3e4cd25588b14b531272aec968e52d0f4953f71d7c8f93347e422c51f96a629c8a091288a9b6d6a48f9a47d4c64b51) (br 77 (k 7 12 0x1250f6959f7330fe4787f81889a24c157c7c9d90e4c47f878c129666479214167e45c829433f4bb8c8f95d44d3f25d394cd03928af23c9786ac44e4af999464b83c8be52c7e06a713351cf6267652b89d29ce3a08a70caaf1dd1f40d6329) (br 49 (k 4 8 0x22281a9cbd2e4c11c653acc5393aaf) (k 8 19 0xb109758a8c58abc99a06a71254ad1b4c5115894e3ee6645d0729dc623ca78f8a3a3d2b41c9712571962b32bd1f15e9992ea740ea256d3327e99b8c4ba9c53c7d0320e419164792e494b15995e4ce3e53a0751e08e329cb156c959f7330f653c7cbb9334ae2eab9112c60e8f94e81d476627ee32c4a74851b14f3314e83c7c29e4245ca740d1f92a0a88d474a13a53a3f5d5bc59a149740c419164792e5796653a3e81d472e2acaf2cca725d0311f92a7a96a6229e4247d0f82d471224ab14cd1f166538a38fa0f51bd8a7a7697b8d474ccaf206a72c45791e1850353c7eda7f))))))
(br 96 (k 8 16 0x26c8728c7dabc4992e296a22bcab2cc9fa1896a92fb2cd37938348a3895949f2966a27cd649cea21e9325c6e8ea52d4499a7f434d4449bb273fca449d1b40c894f893a667f2253615a22ea1254fefb11349a6c7720a4a5f68957c7c1a4b98fa1e89a36a284d95b551376522e49c9f8fa574d16d6551aa2d0642237059a8a1087a6cab89a6e4ac165a5c5359889526c4dab6522bca31f4b92e64b9561f68287a6e3ad912752d3546816a3ebedb5951f68249d022bd7a284b32245067e99a6d4328299cd45792e59c9e3a23a4094a9b5448ea3f434d6520c0aaaaf21c95a5e828d29429536a1ca51d86b8ca4ae21a545a08879562cd2e4fa6c3992ea19fc2953659d448ba8681a368fa6f279489b49d431b4ad9887192eaf24e46a249b2ce3ab1) (br 94 (br 75 (k 7 14 0x4953724282a4a207271fc9b9e9314f6ca40eb64151325f3da8a9c93a864d85491a4da57254f53912b88cb53121f09a888ba3684a93254e453cc5374b68eb11464184697ca90d641c9ca340caf2954e0691f51a93c855a27496a1e7dc8536d9) (br 83 (k 7 16 0x1c6234ab9999c4295252a9637267871126e94a4ddbc449ba52d8c10a9b1ac8316a8b16a371e8b53768a4265e4146f234dd4b4872714b1b0d998855a2cb5214be2a9724d94b032867189b20aab1be662c6068d9fc4751b445ba3ed4b46e6283966a30b37d8b38294a2247d2cca55a905445baaf) (k 8 18 0x284dd2428893340d278289fa4f074c65a2635b44c5f2961e475ba9b0a54da4c8789e3f916818152e32c5372761e7da0b3113a498fe9f9b49ba0a8fc1ca5162dd51a3c3762e112529bb1747828cfe4dc5d672f8529ba8f33a6e22c38d472c5099f9167f838a926c839fcde1ba839fc9b3baac51a3638d4721e6eac4feb31720a2fb4143ed1e3e95a8d2ae622acb5ad8388fe4291e3e95a5c9b67e2e48656d134f447e4abfa26adbed4b2ac8fa2684a22b510f474e289c151252888c7c8ba3a98a5a23d1347e22b16e8b521e7da0a5ab8d66af))) (k 8 15 0x83c153713e4794e45bed0f12728d1b2bd5b5392724ca31429f29c52abdc638c96a9c71a564fc474dabe6626693aae818a22fd3451a25072963eb51f6878a129c894352d09b4ec256ab1057ad54e12e4f94e1fc9357ad5c658acc93a6695a1e8da728987f234ad49c9b90a6a28521969073ed2b8491b23633916839c4a90ce998ee47a0645a6c4d9523b93ea316a8284196b2733a3651a06a7047cfcf6bbad22d6b698abc54aad72d9))))))
(br 113
(br 98
(br 87 (k 6 12 0x1095552944d2511d446829991147e4b2d10e968da8308d2ccc14d906b5933426962244321cc155c3c3b90e93a3e2ce4a96a6a49c93b0493ace3a8490983bec8fa2684a0eb5) (br 93 (k 6 11 0xd92f4bd88f41e7eb3aac17a96c752526ea5c4488c255627e7da768fcdcde9f23e919669f8b31464e92a4ca1e22948634fd2341cfec9212b5) (br 89 (k 5 12 0x11d61ca32470755d111635ec4359d5328d234388728e8e2c6fb56e6f0f11d4a50f444c92f4ff27) (br 147 (k 0 0 0x0) (k 8 19 0x5f1338b8eeb38260f86ebda1c43aee9b90c608ee6715d4b488a5b338b8c19593750d835cd773b899c5c87bda0e7f21f6f08baf67f1dc8f4490f60d8c87a468990788a13570ee4246c97b170bd8b99c89e1c469124e9533755ca0a13073fcfd4b27e4fc54cc4c18b8ae334ceab9118388ba8a848faab2aefb43cc92650e27f3743c60a1cde13d573250f1cc6497a7f3ba9615664a1ea5cc4891b46496b0747a8ca78693366eab84e3ba0e10a8917e1e43ccea58830a998a9a1dc8744a0eab2d53b22e8fa128ea0efb089cfd11559ed469f)))))
(br 100 (br 85 (k 6 13 0x59c1d294ad2525aa0a53171894bc7b5264696a53054443d94986a235f07fae90a9c8a7b7aae22ebba823d9fe7e27f2d2151110b574ba6c8b91755c8b43c973f96f4e49753d0d4b) (br 81 (k 8 17 0x69334a524a9ea722f4b596a6247e0a94890a0aa1224b527499294fe16a9729c446da418fb266929294e7f079492f45e94f1122289c145ac843a09d3349929512509067f29c5613252a1c4452544942419fc43972a71cd4488a4a14248d343d5752d334bda895482a52254852d65a2d4c1594b12e6538a74bdec5392f5f868a74e8a52ca7f29d7a9b0a724ab32d4b112ec1b68b525c8729c7f306a241c9729ebe8d) (k 8 15 0x445370fe26e7f26d0e55d8b50d6354c2d6f7470b75b4dd2f0f1073f82d6f615a6c5b56d2b4bcfc92a5a949f64b5434ee224452d83c9c4464e49ce6b191149d163ec9b17a889428b87846a4e8b20c73a588b2229b4ba9c4b94a5092104c96a665b25ac3adf9712d2d8fb90e24688fa4596a9730e9992e6f4d94e4450709759d0719c87bda669b47853ccd3b0df3f2529094e4b62292d44fe24a88a5a9085b2d52e9b136a71214cd368f22292853dec8b4ecb34fd367fb684da5c82a3e6f23e83a0a8f20e889078fa4a7faf855662a6c452d12e1fca798c94b33044b98298967214fd2329a97a2296c1e4ebb))) (br 104 (k 8 18 0x43c972846c9269dad43652e4e897548d2a182da5d361fc8f2124a642d95aaac44452a84933fb345290f21ea5a671d09721d1a9484ba1e8da893721142539270d55b041630991aa6a1a1a94a22a38234a52c5f69b85b5ed3b91c25254a412e95d25f6b987dacf495ce469bc7511938359f654936970b14b8ee5b21494d5c9592e3b93ea14ec95a77279f826c6b4bac62ac8658c43279161fd247d8d64ddcc9396c22c9f286a3a6cab2b254bee927724294d5c2349b8ea4690a4ea128e8ea6e90a5293c461eb314220ea12246f3f8550be631c47f4b89b5385099a5acd49a9c488aa49b4f84b96a7f154712a4f626c9f4083fa655126cfb152a8a13054389ba467d8a982c7c854edaa0d2973ec47d2e4f90e9b0974dd7c0fc9b4b9425a90f272a5624752544c6c89baae7f29d4288cd5512a556bb) (br 108 (k 8 18 0x516a293c853521e4854e51c24568a75a8a5508a54b8b53eeda2d4a125f4a425114772e485094451dc484cc7511222a52c6be1053e8e2aea7a99294a12c6a212e9fa4699204874c456936b7a94d59a8336a54bcdd234b452bec9aa5252ad48725ad516ab193852943355455648d1149d52bb24234a52246a0c749d2b56d213892268fd7d514d81c49b4f956bb29ca32be6a23eaf2ae8621cb10b55da9c5aabe4e54ae42864dcc4812c5278793196a462aaa593d879574d21f3f12787a5b311f69694b2151a93c1d2390858aa32d2e258c752b43c4ce0e52c7d238283d28c4b51f5560eada5652c14162a79893e9bc3c52aae22bd26a8ba469392787a3e14f0f48c3f9724daaca113644a363a09b55a3443cab579465d8ab53af642c1) (br 96 (k 5 8 0x4d4519571d1765991257af4b28eaa515687ca45494b0d) (br 102 (k 8 19 0x2a412f094b51d484a193a7e51a1e0fe4b94248d2d8ea232717b7d8d70f49848bed4ab312e51932b90fb2847f43d46bd21e519169f1072ce5a2422dcb52e47483a7e9924e8e8898fa4abd1278ea568fa95f61124b94a5996d6b14afb87abc4392e295415792343c96890a533f28c979aab4b32bcfe2ccb9a8841d0f25d5a5995e7fa18a11dc8f21288a264b94aaf1ec3ec914b916b3468a512e45accbd2e552ab0974c89f9664f94a7f0e23fabe93a5e6e47c8690d4c91e5e93ea191893a865a2949f25cf2091c9e3a9957c485254cd44bd08392ea18ea95f607f50973351425cd4556bb) (k 8 14 0x4cd0f4ec54a8c9d88f2e4a2909421469324282a854eb50935254ead05aa6d46b111f828da49ca98784da5c4693e588a11f4b920c9b4bcfc26d279091f44e0a49d0d84c1ca55aabc8e946578a987851c754282896a5f0d4ad2349d2515e49c2491a1305116ad9f70f5aacc4954b45ac63fa4e11a37cc4a5d355b3ee1e1257dab70f5993f11b312cd4616705131459670f57af449692aba828f95e2b65a48d1323f211238fc35095a9231278f90a5ea5b1d28aa5a5b07425f64c4692bc8fa46a954425d62a092344d1f40a6e0abb)))))))
(br 87
(br 93 (k 8 17 0x1963a992c4264b150cb4539369faaa49d512849b25d1d4460e574a789c144b8a793a2644ca590a5213323c9c7127ead9fd2f84becab0b33ec5094e59c1c889c463a889894aa6c7ca0c851127a99c1e4e61cb13ec0cea61c4d258a2410a3ec7d0744e424947d2da5c449725090ab34db2414a439164fa831f378bd1fca54a489c15f65095641d2940c4da53051371343592c1097968b0a8250cd45063e99c9c5ed45f64446d20e7f49d9255b3427c878e8493352529d025e844c9492c4d0341c4493a53c459244cfb55b1453936598a8c1c9b2cc6f44c978289b495034151343592d5) (k 7 14 0x2ca12daa9e841ef6ada7ac9192b93d9167d8c94f5ba60a9c24d0f669125394a4c88950c6314e90a232726c7dab695a864d9fd932921e818fb4b50f8e88743e2226d5b109a390f93a0e53a4d1a26d2b2a2b0becdd5e90f40d0728253c4592c5))
(br 85
(br 93 (k 8 18 0xa129c899f653d7c1259f91681cdd1e7da0e53899a8b4447af4c114e7d829b3f90d450548d0d83b2441d424fca8c1c839ec974795acd0ad8889f9167f27ca75092623c528f681a62a6a9c5094e479fdb25e91341d82226ad1073ecfea12e41167f838863d90e4b8838f64b9fc8e8f66cd4b3aeea38b3a1d478991d4a416c7b9f89e0f73f3fa06899671b93327e1be5d0e17d3340d094951333a3e6e474c3aeeb3aaf23305f629a9f0ed033054e26eadcfc9f05ecfd4b9ba5b1d23ab3c4d2323a97a4649c260ec5062cfd6722c9f838d17d8c52e51e1f57a609b2a9) (k 7 16 0xa70a92742e93b514f56224c4ba6c81d0d35948a12870346d3553b44b92f44d8855b42552e60a6d435890346d4ec904bca53a54b3444c4252344d631b8aa2fcdc88a464963a84a1c889dd0712517d0e3b94f1b3f87f12349879ad85f3fa1c44d5b544899fd0e1dc7f47d1c1fc8f0a93fa1ec6c9cdc56d371fd0e4329c4dd673b96e1e1fc6b0fe7751c2fa9e06c5))
(br 93
(br 98
(k 7 17 0x4441c6522b43d1749d88a644a507425114c8ea870894c894a5a928a341cb38ea64389d50e24d251bd02fb29c05b1a56f49e3e49d151b8e91d9692748d3f44cde8492d928389a329265074249693a14b128dc456a9f2a238902bd24e89a3619c8fa228da1c7f29e4a47e7a0f68999d591f4a697a3ec46625044c9134d8314cd2a53c465a24f1f16d1140e52c9)
(br 100
(br 147 (k 6 12 0x4f455e7b075bd3351d1b27a225915ee631f0a0cc54d8fc949e97a9989ea5d3130507167af9f74d8fc84a88aecc54d8fa7e83967111669b83dddd31534b18f9f729) (br 77 (br 175 (k 6 12 0x15d7727f072b60d26a98cbb89e4b28e3e16a8b3445789a0e9706ac7ca3c4d2eb39bc1f73fa3af6c3aee0de6715cb3b3889cfd8783a668f2ce8897aa7) (br 182 (k 6 11 0x88a3e7dd1c571669fc1c43525c3925486e6504b1919f6870d51a50e2b9bc41e7ec3a668f22628f8b5263e83a5c2675315d7a88a06a7) (k 8 19 0x14718b524998f8b1948fb998fba38b1b3a1c91b0e7dc1c40d39514519aa5cd263e89a7e83a5c47d2e47e8e83a668f1535ea06a7292ada4a44d25485074450e0d2a09aa8715cde225074cd1e44ca4c7d074b8bd4450353d4448cfb2ce0e112d52c541438de17cb341d1e4fd1341d2e505035391348525446a3c10b325ca7a089729eee1fd0729c8a435250fa4ec85aa4b50d2756230e919f6871bc83a3c8fa26970ae6aa9ea3b314941e3e9490799889c152141d11a8e9413ad52c50e47a0e41d132a71f4b94e48505446a397149265078f92148eb614247c1d7751ca7998972cd3f44c4ca6689a0f2125a53a270525a99c46a389))) (k 7 15 0x2f52d4e53f4cd03034cb51229a0e99a3f114c41f65b2922256d3d59a9e28c8f8f9f64951b2cd4e2cd114fe0e2428b4948f967031038fc1444c4507a8859a06a721d5727e86c1f4a68d3f222b322d0324253a2292d472e47cb355cfb29c9fc1c96a4288a4b51c492548d330a61d91681c7c34692ad8fb929294954f51bd8a8a071f2a257e3f2123e96a63112f6d19669fa0725436da7f)))
(br 102
(k 8 15 0x4c9831f2cc4f94a31e9f9667f52d2e2065994a7f22692a3eaba5ebe2949f13f3fa5c55b68819fc8f1254a67eaba962aa5c44d4b4b9be6a13e97294b33053f2a299c1e4f37083a65421ab072cebe2ccc624c9f132a0a5e6a47d0793cb483966378bd354a54a6a23187f23c84a5e6a4f56f4cd2993c8c4dd275e8f624d024c94a49c7f4f89b9fc83c9d2e7915b4cd3d8ea5a23e9ea5e42929094b52547d474ce4e1325ec852d496da354932668fc9c474781cd4251a64d50b32563a84a94fe282aca64d52f6a22f4810b69924c4711d529326aa12929febefb)
(br 106 (br 130 (k 7 14 0x48c53c75314247d1623c8b448d6a4b8de37132411665391655276459a459d0726efb29e7a41e66283072838515a5c93b4d4c63ea3c9c49d124794e29e5a59a12162599fe46344b186d444c85ca12652b614a26b51165ca5d6210eb1988792d4899bc9729da20df7b25ca717253c9c4bdb5029b12a6896621cde5a8f219c6f27cca1948929caa2cd364c572a9) (k 8 15 0x121435254756d23e81a4b352ae819b28fc9c13a9ed054d8fa2641d4d4953d0bd29e0e92a275523e89cdd4b9094b2f537266a3c9d2f53c53c951b84903136bdc7e1ab50a6a5d318fa2616a9b545359085a9635123ea8aa47986a3b2d0ce9b92183a4e3651b4f8d12d47d09bad909a8acca894b9e83598c9badc1c41ea29aa4f3713526e4a86c7d2f2317a9694d56ca0cc63e4de46899451a4bd135a2aae96907224a55364f1f10e53ccc46d454ce6ab6abf5b8e898cd4a957c3f92f232a2a38bd99c9c2a57aa4c9499c7612fb)) (br 96 (k 6 15 0x14129c1122892ea7505338faaa4760e29c5b1962705227232825064212b052c65a9889f29d5194bec27e0a4d50552a844150d5092e174939524dc750d4f94e24d0ed1) (br 94 (k 6 11 0x29d274d55552c5394a6326c44e424866ea594d113119690726e12b51215ac8c20f272a51e25d3625d4f050c2588711135252e4f94e9b25f279085687253c9c5526e12fb) (br 108 (br 88 (k 6 12 0x23ca12e423cad284a53f9f62067f4bd7c284979692d4c511368a125e3a56a6c27a56a5aa11a24caf64da5cb559e0e295318f90559df727083a472d5a9f6a9) (br 82 (k 7 14 0x284ad2551329cb2a0afb1114760e91a92989079b9055f4a12d63e4e5314a5057dc9c5aa464b97242543510a79e911b0a9e4254f475424f45d4751256cd482a463ed2948d059e929445053e8a14455a28521445318ea6ca9) (k 8 18 0x950939f4734d5424a9722e4954d953051431d13526d6a429125492f11127918a22bb3f0da8b838fb14c6b31977475121f43e8daa12d4952253e48c89cfcde0be89ad428a8482a26aca1288a3b0756c5aa251e11d57d430753818c5b2f9fc40c9f2fc9c369c42b89e17d3e389f52e990de0d45d475231b4fe2847d4b8889345d12a5a9432d16a415427d08fadf272a535508f31d0be3fa6a974f9d40b962e4e3f9529f13e53838d64b84ca84974784ca84b525d4e1fca9899ec4d9271f49b48c3eadafb0fa974c8a125d2a5c8993ec65445528110726d235a8d17d8b64b902429122d4974a8b54755208f26ee6c3a6e91ad4919bc48e4e7927a9a95a9693590a52fb25d328726220a90a22b51e45453e47a860e26a96a6491a37054a5f659c7f5ec8b8990744d2e93))) (k 8 17 0x1c449d66838ad989fc568fe3e8e29711e508a1a887d25c733f8e24d90a1fc9b4488fc9d6d4a9114e87d5444126d529f0973f8e21fca94f9ec26c7d5087f1f49b4f93a56a04939054a44da1b115a902429122d5524e8ad0ca9527425513828ea88ad49749a1c9aa4e4f46f194978289b1e49f24e9791847d072b51e4f94f2714e6323a92a1aaa951829fc3fa6d4228a3fab68fa671d23a56cd49a95b4ce3b2123f297da64869f69e8ba26e8f9f65aa1c6728a5aa3c9f1428291d7d96a7f9389996a8f24c4f4ad509374b91d425f65a9febe24eb5097a8abe8ec8c94bece2112b528412ab244cce974d8fb2d552b1))))))))
(br 98 (k 8 17 0x771ba7d96a5e9921f74730e7da46a3a1ca39dca72a6367f0d6a390908d2d4bd8486b88d44374c92d54388a13471f614f494c63688ca4ff27336227471de36424937d93e46c26cb512cfb49a1c9f4deb6358a1d8d7b0ad438851a48358893ded2664bec438d229c874f9922b1524b529a3a4e374ee9b0695893e9db864d9ac1855d51c5f438ee539531b3f88508558926fb49ccd0ac6b46c13296926871ddf61f660aced3a1d778d93c863341b09ca913e0bc9c2a48f3713b3ee6e8d8dc6f09f274a926cfe773369b937ada3cb70f0325f6379fc4ca13471aca74282b8ee839fc47909aed1c9e25a9d90a8741ca7b790966952a32462b69dcdd279294e14e91d6c9b878d12d4991bc3f9dc9ba7cb5a363da9e222b6b2c8e1303) (br 148 (k 7 14 0x3ec2daa29aa869329c4b9034ec81dbc538ed5924ea22e653cf549093a4a76fb1f73793881a4f054dd4148e8623693a4ca79ab44b90775d56211a369ba96ac6a25652d5be4e40d27a18a34e492c0c459f72721a1fc9788a4f4353b2410f2324692a5cdd43d262953acd) (k 8 19 0xa14852513252b44485313f936bd2e44f871545216a94acd3742f9425292640d1b28c9712e51a373d648a340d7249d032e4a55e93b1ad0349c1fd413250f9ec6c8b23625916976884ba7ac92d4b96e982a711b539160ba4acb57d5b44d0aa48a628d9289746c8b3ee0a09b23cc29728ca786905436b629d254367a2128e93b2714e4bd0c4ba6c5754987a265961249d2344e0a21f234ae1b5110f4694264a6e7d8fb26d2e23465548a54ed1da241452a4f1114e519f74721b6f5955b20b3d6e89d1750d15a2763a92a1b3d12e7d943470da92a1ac96a9511548e9b49b27a8b28cc924a86b7572154711fc9b5955b1f650d1c4b8fe495315952d4751145b757a29c458dd53c155b47582b1)))))))))))
  · exact (br 145
(br 98 (k 6 11 0x44c7338c4ce6e4e54ba29c62f53a834651b0992b475a0922475a2988a0904511857a790b72c5c6519278d87d5be6e2f493344914ea348eada669414d48d56962d3) (br 94 (k 8 18 0x119415252943f92b909074966617ccb20c4191a8ea4a9b2953a12e58a3c5a16e8b49c82aed0f1d95b32c4ea1f134ad252492513a9b3347d32dbc89a9e7314113ab1b7a048790711c772dd0644d194ad2e2dce7450b7466b251ca249d3f4cc2caeede22c8328c51a3c49204fa2ed3328cbe2ed5156d474cd9a529274cd3f2ece73710659921204b13488f2b499204a33e893a5d3619d2725ce6d514728cd94ce6ead92759892d1c9749d371b) (br 93 (k 6 12 0x2829aa3b3b21a8ed94d932c2c53a20e9b464a92de1a49e3651d330d26694b919ba843554589ab6658d91bca19bc148993f49d9623c779ba5c0eead2860e2b4a147a7628a86c1c8751c9749d36d3) (br 101 (k 4 6 0x1fd0f10221f1d5289168adc1f4915b936a9) (br 91 (k 6 12 0x284931074c44bcace21c49ab6a4a9d09ca0cd3838d3a79674514f59a0e496570d1274fca9399333f92ee31162d8d39d96f4fe5737) (k 8 17 0x34a744890a46a1a4eb4499093a3505989054d9a2d51424b87f18c970fe4bc3c4ec144293a36a86a210fab88e8390e8313a45946a127e8daae39a1e6aa5d3626e83136a12269ba5e4e2244dd1b5191e4ba1c9126d1a23a8691a9b69ac45192e28c8b25d1a25d052848d4d94f5349d2364e698245c66a91f1d13441a748d94920d168794626a348cc35663ea944b94625c42a351e13b111dd054d83f86e5190a3b91e8d0d14c4b146a948290d50a6c38d1a47a45663eaa441841a6e1e26d4222687a6d2e284973564e1229b4dc9f25da64695b24f0f26e93a1e2a51549e367f22aa359ab4418691456f0a28524d1a1268d444a5508b6d054d102228bb3525ea53548ab1311569110a324d1a8888d50acd52cd))))))
(br 105
(br 131 (k 7 16 0x3548129c53a9452d0d5ed5b36d4e43d2744536b1099c356232a6ea1042a6ca757942a914626c7b52d2b21e93a5e95b556f25e95d1490c355ead23c42aae8894654cd54355e54916cd167ad941465119991da7933a592145511a388f9388f0eea19baec5291a48926669524dd534355a1768f20499c354222d7b36d4eb728a4788e94e58c466ec5) (br 149 (k 7 13 0xd921511479064da944da5ea91026aa6a35682889374bd2761ab450893a5d5a284835186ad1d274dac410a991d5115489bc448d5693746c9b58b1493a1a49d0603b4d906d52050d15ceeaf022edf4f21c3725c298d28c8ba9cc9d1e223371c4834089dcde1ab7) (br 77 (k 5 8 0x24b5b5cc2bd4e46e8e28f1b55d5b9dd3c51c87adc3c2c5aa176b5b548123cabc6e9f27) (k 8 17 0x51e76859b65316e53861ab4bb2dca121645a36a729cdcdda1ad18999dc5be769994d5368e6e3b24e87a1a15acb9473b22ca14f4589165d96e30cb722d4e2c54221e9f1ec7f22d8a779be2c2ee5da961de763b9b84f9164b96e5098a23690ab48b4f54f3751f177f085a1a29e36779bdcc85a3623a92c2cbb1771b3b9ac459b693a1e2b26a8fa4b946ad14a3990ea716f5694ec315aa5ade1db463b8c645adc5694e51b166e830cd284a928ca529c6c9423b88b88adc294518888da94a32edb2c30a788b166e8f1623990e4b9866286b0ed0b4eca14441da1635b0cdb126c51b6af538889433747d6c4f9165b8812344593e6da142891a7728418c738590b939b686abc57ab44650286adc24caf39b154e15a50aeca726e62e66b73151f4f))))
(br 130
(br 155 (k 8 18 0x7352902a3a236f09ec2d275454aa3944d513e5288f3e85725d4623ca350887a4e8b25ca3216730e65f22250a954ebd08f28c4790f539cca55eaa4236de6a887aae971aaa30e651aa57aad162a885494a58a5c7315258a2c2b6af815ccee0a78da6293a3b5723b3342889d45414c4b15e8ac8a2a8a941cd4ab16c93554622c31398d888a1d13d58b646ec6a58889fe4e09f4b49d39459392a46a9534b58d4611c5e95288a249f87acc4b91d5494e29458d2e45d5d4b5148ca163fcccb9a7b0f5e92743d66cb21635ae6b1a96658732cc278fe1d8c659b2c8b9382f4e64ec761e98a2249ca3197338c85b4cc8b10e48a5ca395adc5eae68899613d5ec6d314751932d11a28a16c913518a14454914a50b2e66bb) (br 149 (k 7 16 0x55c32eae999bd1b2ae9aace5bd2d5f0b121cc31c4af2349b2a52e25d73131c8a935fab8af4cece14d451c7495bcfc9f88124d35ab865a06ee4fecf2f1464b8e31c49b44d495797316d4b5984dd7d4b588a29c5495bd1c9ca8227561205534184f53b6f14a47d8553355962ab474fd114d5314e62727) (k 8 16 0x1272365b64eb302ce5f3d4ce1e88a2a2829d25e3fd864ecb135586160d12c63b3d87b8c9792f87885a66afcf52f8ea235b04eb2cb0a9d1b93d5499a829fa6aa3a5e2173d8da2232d6d46e4f4f0d554e668d84d55e61976cb59d4f2ce5e1c733a385ecdb52ecea70af1e48b46cdb52d4f4f27299a7acb93c644669e2ee5e53e7e8894b38d614be1e1aab353ccb93cc48c93557e36237355de7e2e6bbabe53c6c731869732caf87f4baec42e7eaf20e5e2a74b14759d5ea4a225ecfc9fcbe62181a3a5e546973146e1e4bd3508fb093a6aa367f2724d6de98a2b7b2229123297a6ad943e4f13)))
(br 135
(br 75
(k 7 15 0x4447726d1316f1fe4e24e83224ad285c607385cdcee1cd4e2a62649d314dac459d0b66d8b5ac98a2cdb7190b0f6a9a9eb623290d1d274d87b36c46a6e26af07b42d5b46d4e0e6b1cdcee1ed1b36e2626290d6c90a63134daf44953154a324da16b5a26466969384dcee4194e7326e399026a9f4a526d7acb1164fc9fcdd2765936b7)
(br 60
(k 7 13 0x2271942d273994aa711d4c537548e347541354bd8c89b9129d38cd59386aa951185acc4888cd14d5233375e936cb146445662cca53559aad1375095a28c86ae68b42d4e4d92149d374359643566b71260af494ec735951a6588d348ea2cca72de3a28241282511857ac5)
(br 80 (k 6 12 0xaf0e34355ea5222d12262356652b344363a6693a578934691140aa4a891a274e3859362764eb114aa0962a69374cd1b57622ad053d4d3a29ca327ca59b9138daf49b8a94861ab7) (br 55 (k 7 15 0x275132cc53a2638c9d43566a507b42d4e29444a7566d508d434d552b448393626e262750d2945521c9b59aa48990b26c8d598a0a22b354b3455d5ecb10a549461dc3ba7e59a267b5acaca229b4ed0b578a54459aad11b59898a04d55260e4c4a3c9e2629e6e4dd96bd1494954118561244d18e925889372757ac518a569494d97b1dd4e5993743596b7) (br 50 (k 6 11 0x9b5055a53512af31483a6ebd2c46d82991c7749acc5e9a26294624421d5e2792251a049956843a8caf24eb7a6d6224d1136d6683) (br 45 (k 7 15 0x26c24ea5334ad71a264dabccb24e9baf489a6e56b148987f49cc59b936b120e9b8ee6aa1ab310d8393f22e6e59adc13662d1c98d9d278985050d56936af2f4d13160e11242d5a4dabcc52c5c69b8a536c2a49159c8eaba0e935989b2cd6e8d) (br 40 (k 6 15 0x52accb12bc2eb54bd204b7058a226697a62996739b85e95e73a29262f4d133502294b12f56b205aa294b2aaeb1315c63361a83) (br 35 (k 6 13 0xb1314bd2b491204cd0e64d88138d0d3555e6c99a3f8f440932889ab551269f921aa88519cc74115e4c9222f44f51c64499b636c9b57885abd5a2bc7736562628812369336d7a4dca72cd6e8d) (br 30 (k 6 14 0x2164392721d36b129cad136cd1c61c54e8992729c7d4dabc57b2c86acc889b6c5116338fe6c95eb706dc4d5e15e5d1f40ee7b18d0b38c8b57a04a55385295b6f1f536295664dd6e8d) (k 8 17 0x111594935654d3549fa6e999379889be1c71dc47f938db4fe5f410a54e8a5504d557839a9481265415b8d55698a15e51a04315ec644e8a76a9662cd4a47445926a712252acd52688931f4d52cca52a59a0933d881bea164d93252abc409b341569416284ea36db0c293112815e8a94bc7f5884ea1b0721b375ba34a88af32cb32f616215366296e6690b2dcc55ac6326f3fa0889a4a98ac511262a5356aa1aa52abcb7244ad31440af63229cb719c7f18a5ea7c5897a8ea4ba729a335256a9745698a26d6e730c52f5262e8b11f54a5bd94529a25b95a2bd630d468a4389225296e66899a62b11a4b78ceaca9499356aa13b1136cb7a08b7314ad50499354bd8c857c34891cc5798a58974bd16654b6c2bd523ea949badd1a33))))))))))
(br 140
(br 75 (k 7 14 0x52ca595a61c4cbb12212290b2d2ba59772f0bd2eccb1ccc32b313a5cdccb8d63bace5382f5525194ec32b4b715a879b9364ae8f5709ba4b2b1dca71cd1326d7a136bd61c6caca5e32ca89b35d4f6824f63b27) (br 65 (k 7 15 0x7719ca72dc599365bc1c9ba0e731fc8ea72d1ab615ad52a6a52f6668990732ca59168596695996a51aa39817971212854b8107729eae9998d1397abc2754a5753b4f57a52d3b4e4a5cf63a2f4ad316832715a5e96e2bcbd998d9285574ce6ea3) (br 80 (k 7 12 0x8d24e8a976810e34355e4351d5da945b94647576d123a4d449d6e57d051a274754d502a914a204994866a13a8126682ad1134e87f205764594649d578d92752cbb22c5bd4ca0a0489a4b1b23b373491b204fa23d4abd) (br 55 (k 7 15 0x1312057a6c8ef3724c6c9c41cd7a498eea72964dede3f9474de3693c4c99976cb0672d9354ed4142d332575713645a770724aa0a77274755e152af4cd1b3b8af2b4c549891294891f48f344ad30db25951d494485379a92192a057a8d) (br 50 (k 5 9 0x2651d15ad514120a4240af436d663492629654b54628e3414755e6c8a9575254757a8d) (br 45 (k 7 13 0x2ed1b2b651aae8da965f49c4ee365197699a4e484815e87f49db3370d19d9266c9c44dc67a585ed1d378da4f132ae93b2c53d572766ccdd46398fe354e327685a5f575782f8e3071dc8aa6d2b38d379985e9b2ab86e33d1c872765e9b3378d9554ed252f5414764e8d) (k 8 14 0x11356ccb0298f6a715cb75797a8d15e2f4f23d13148491578ee6c97a3647732cbd3c8cc2b66a2057a5753d2b6822f5aa4bcbb49e3a1a26cdb4ad26aa0d7471c7498a4240af51a32cbd15e9d9b25ea355919838abcd92a42057a659b2791ed2c55cee355b265826a7a8126a6ac85315e8999dca095a9a9aad9102bd46cdc3b8408e23b26cdb42d5e354ad2bdb22a4549057a0e6d915b332a454922999fc5694abb1b2498408cf4b46d7aa33c91c5284994abd408bd4351d449aa2f5326883a91252af552628c5488a32bc8ddcc38a4285d7c2a4d1b6965504d9aea3b4b17a6ccdd1a51)))))))
(br 155
(br 98
(k 0 0 0x0)
(br 70 (k 5 11 0x166418b6b18f68da667f0d2a314a869624fa2c3b912538fa5495a2b4a75e96e97) (br 65 (k 7 17 0x49c27e4e5b4cc85a6a5b8fea319658a2c295b12b58d8596eaba4e22db2488733f89f98639c2d4b4d5130a66597a34ae2506ae4accb6c85b13d3f10c9f32c733f9232724f254beb2222a50692964ebd0da43865258911ccba4354ab11624ac8b49616b728893aaebd0d6d1aa616d4b5be5645adcfa4d4c321daa97) (br 60 (k 6 11 0x12757c598a55d96e2f4a72cd3542c7145dbc4c8d214b35889f4a90c322d1e6594e0febd28a51aec8eadcfa26a93af4719a2b7289276a96355c5696f4528d5297) (br 55 (k 6 12 0x14ea528ccd224a92f45497a53b2cbb17aad24eb70b31771d15d411ecfe25cbb29899aecb729aad0479396ebd3494ea1) (br 50 (k 6 12 0x9f1163facca32a4ad102a3a6abb10eb11860e651af439ac42a99a45aec5645158932c3478bd2c4bb3587322c85a6abb2165493ec33b8c37189d21c732a49115754b0d9697) (br 45 (k 7 13 0xbd55cd9484448a52ecb13b8893e92744d1e689441a34932eb22b55221cc36ad5442cb7ac9ab69073478ee719276590e61d045896e53541077112045296e25cd91b5b471aae6c92299c9c5e977350a5589965dc2c32c634b97651adeb22b41ad2e51adcfa266519f48724552a1) (br 40 (k 7 15 0x52a82889fc45952bd2c4b717a5b962a3111668b74451d3490d52aec1dce329d4a4493e519a26693513e5194289c2c9e8feab9b3275e8ab946bd284cb245520d92451e399aa4b0e67192244974479c668942a551d6234490b2c508fa8f28d7649d2b3443eb8d6e97) (k 8 17 0xb6c4547535351966c946a2d64a49b265b54a917a14f593547d6c8c317acbab8bd2de423d09c8e6bd2149398639c4439b651e3b9c62a5962a6c31f54f4103b9975f504fe4d4c6388bb32ca72f6165b848913351fc44c2dab690a55d9465b8b132c9fa66bb1464b99a569965dc2c66a664891d44d1185db492a23510f65397a65966266b12f516365772708b25cbb5290e48cd44ba6651976b7ac87b32d5758c5ec6d3314a6694e6587f5453542d7a8b1024849d4ccd252aec3d9764592297b7899946bb29c4baae9994640af45d946b73e8a32f4cd24552a1)))))))))
(k 7 14 0x4b9468f2745895ae32670d46c95a0ea78a3cad4f41d3a276c21972b41d0249d574f495a7f4f41dc626665cae1a24ea3acc8f29238cace38d9fcaba9e4868e83d6c51e4e9aa7699853c9d218391b4850786e1c2764e9089ed3d2b8d95f2a61b2f)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, true), (132, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 96 = 0 := hmem (96, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, false), (127, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, false), (127, false), (103, true), (132, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2.main
