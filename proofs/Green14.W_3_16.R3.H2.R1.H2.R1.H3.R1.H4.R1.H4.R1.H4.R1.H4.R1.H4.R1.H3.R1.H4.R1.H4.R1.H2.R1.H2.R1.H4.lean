import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4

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
    ClosedState 115 238 (0x140000080000000000000000000000, 0x8888680088800000000000000000000000) ∧
    ClosedState 115 238 (0x140000000000000000000000000000, 0x8888680088880000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 139
(br 132 (k 8 17 0x10b242b510b659c66d9864757d5c5b25ec644867a9ca6695893a66a785962d30aba588b1fca32bd038c88b1fca327a88963039b8c315f0b51d331025cb64b1698db106a1996d90d641a4c95a870b26eb12aee34b8af1a6ab95f6f23b8121a9ea6b4b1b23f9264e96271a5c29c7f2c66e99c0ccd36da453d6aa5a1a2168f1fc61c0c8b28c5f0e62f9874b9b88191651cdcaf52d564cd532a743286b92ac2acfe4f996a7cdc32caf9ea6649c35a6216cb38c4799671cdd0d4bd348192e1b61a58abd4d63229b339b9474cc6b1fc932c5a73118662962a1a1a43696a0885b44a7af4c333417d56c51b28598a61b8c618e6a7b2e6f3f0cb958b917283156a70b9a795e4fb2c95c35a71516f274b94dd8a15665cdd2b6c92b4362a27ecb998c524e99b2dc723) (br 147 (k 8 18 0xd649a6d4b069a767a375192d58a9992d8acad43116b3936a70b92f43992e9b64986e329e14ed92c4c52a7154cd022564d996813288aa669b2fa9193e772dea3a2a99b2c4f8fea74e88a94b2b4653122a6cd3ca747923196539b73124664a9a1fcafaad0e525bc6dd7d4f29e6714a7f71c441fd3a22c7f539620af32e2b6162961a388adf6a2121465254767a58a8e4ae2a9db78dd32c8a9629d328a3a749319268ac4a7478498d6b794f15315475c87f23caaa7a48d7f3769e47cb44f91ecb25a6293a9089db78c9498c336c9320cfeaf9484394a29f2d619fcbd05f254b9a799dc6fb11d30672a3a6a7ca2a29f4152c5853e47a9e94bece39e8973745667a94a67154feaa2d4d33ed4b192619a671be4b7972a9b7515928dd4953913992a7aabbe46ec56570b062d1d3342ca7658af3e49f4fe8703) (br 142 (k 8 18 0x464a30cb47d4ad34dc25252d3d5358da66e95b5ae6e2d6adcde7aa1cfc34e7e0c39b95f3f4191e53d2c3f92b26ede57a7f331336e8a723e9669c842be9bccc9752d3f485ba29cb138cc34a4c13365a137ae952b7ccc9752e3226e8329ccb69be4a188334c8fa5865b4d2d7cc548f94f2862a9083158f32e9ea9a8739062dbe9e95aa72d4855e1733909cb15564eaa65cabc8f893578fe9715f214b6ae53cc313a49a16af29eb195e8b12685a5e964f53514f4dd53b49434dcfe4dd473927b5752c94a172104dd2a6894eb194cb5a6fb0dd699190a152b4cdd1ba60d0666183193742bdbb33ab96f42c57cce961ba6192e4db2caf0d38f9fcb119a9d38e7f0d) (br 152 (k 8 13 0x25aa327296a52af0c33f8ce5192d4dd1f67ce62bf2b47ccb57cccadaf64b5365589b53cc565cfc95a6e53996d313727d46579a623eafd7434d4a618cb57aa4a9a6e94b3666314d924aaa9a69d18aab11fad9966dcdd299fc44af9336ea7eaa895d4d99584e3969a71528e5fcaf4fe66464578fec948eb634cab59d4e2a71924b41196d31634f653232a647cb63e0cb57c6541a193307fbf93e8fe2c25e3e9f93ecb1975b27edb9bc0c38e3ec78b92ace34dd29518ab54d295788f997152a65ca6f214b5a6fb) (br 167 (br 150 (k 5 11 0xa31f26c94ed34fc3e50d4790d8f8ad9bb2954cab23df6444f965abc24d5e9b0fe358a34998acd) (k 7 19 0x454b0816b6f6e97265bec6e996f994a569a8b1be64a8ca1a256b2bec31b357dd8e2aaf26aaaa52918dd4d5153e47ca6afb46673570dd86ad29aa3292a16434fb33535a69f228cd91966cabcc3196b8b362ad31356ea1a8ca4a4dd6d495f2364c311e659b2af14ea334e2b4b1366598643572162888ee3fc950b4354326ca09bab9c7d5e1694d6171f49543454f932da73f)) (br 172 (k 7 14 0x13d34d0320665cdd2b3ec27e072525692a82f91a69fc3469aae9ca66818e3436be34ca340d3e25d5f26e3fabf3316a8cc0d1e1a74321665cdce39fb0c92a568684dc553f7c9157d847b14479fc88b64479970d61abc26f1140d3d4d52d99a4a54cc39489b1f286986a9caccb8a8971bacb4dc3249757aff2b85915304f93758a2ca61aa71526a9bc2df6cd) (k 8 18 0x4dd6c2e6e64b90b4455369abf1f1734338c1aeb623ca7a5cdc9b972698b923ce34ba960e38fa5ca357d532e6ae54c8f57bec50c65c7f667d851ccd034d847c7f90a6a88a5b7d12d7da236f24a96a6685d4c3fc355e1fc868c30b315861ba34e22818dd85c7d5523f431355797a8fa5afb10362a3e7dcdec650d671dd5549485ae70d2a6b797286c7c85a3f372aebd9a6a5bec42e3e47df69bd8f3e435371038fa8e62dccaba0699a6c7ca2a96ab4d10f94450b8faaa47cd3a191f2f52d7da6f63ca9415c499a2a8fc44d11118faaaa191f9b9f763c591f3ec7da979711e5ca1662dcc9faae81a6c5054b15647bee4291a6e96a0692cf4d1096a6e3e3baaaa18777d8c59b9a3634af02cd)))))))
(br 143
(br 134
(br 142 (k 7 15 0x26e8caec52a9a6e92e1b76f9bb4c589722a54153c4b97725699c62a4c3658dd608dd24ad348d9a29aa2d052968cfc8c9822d2d3304699a260c15379faf75d2829ba569e8cd32c9926ed19fd5c918dd465615d858b755226ea557cc1ae8a53044ae82b2b759b3314230cc18c8b889db0942589a2a52ae51a5da62beabdcc61ae6afd3c30d6265465bb39) (br 157 (k 7 15 0x1cccd0529ba6f4dede91aec1bb455dd445dd7420edeafa3339454bd85499aa548c91dee8a2f2a0d154fa8aba2be8ca957b9c8c92c54d8ab4c37505af8c9415118c8af906c134c8cb76822eca4c54a92e4cd91ccc177736e8dd0bb334c16496a6e97b1ff2faf176579079b192289426edcc9c9ba58976549866689d5cb4e826bc5cb4c61b74c1324d182864b36473f) (br 167 (k 7 14 0x4b51525a8ad5c4e8fe5dcfc4b515b7915ab8dd4652d4166605b2bccd649426ea5abb9fe6c5c8fa2ec49ab65db755e4887d244b936836d0553594c966850e9ab8aa769465055294d8ab4c9f97266857d6cb96089fb4d05528abadf394b4295773f6edcc34d33669574cd3f5cc8c1732b56cdb99af75f) (k 8 17 0x504a0a8e775846492e9b28299342bcaa28adf44851552593652943bac24da4711152589926d8c92c5216e98216a99b4ce30a769b7488a42cb3048ca0ad1528609a2a5488c936c6da953638ca1a6ebb1374ad395288f4b9bad315d828b0cac69a6f5b5ccada0a225cd434de9a2ec9b38d7732ea65cca94b68f3f13f2bd6f5dcd34dd764dce654a72afccc2c67e344a92c5494b94b036193f2825a5a618741244c12c60a91cac9b4f42c5a6ad5c82e93aa8b5a648511b5233ad042e4ada08dd48d3a3a9339519269a46608a0a65bb6506d699922b52534647112466ea959b45))))
(br 129
(br 102 (k 5 10 0x262b692541c8d150a1a5b3f295231273194a2ad313a92a2a4550b1d572c9) (br 162 (k 8 18 0x2fac896a30cb9a0b4c4c54da0b2452973232564d9a2568c3324d12ec9b36e7e2b4bdb484b952c326eb62449b30e9a1a299cfd6956c2c5874d36864b2ac315a3ea7ad14ce622525cb0cb12a265c2d4a2e6470527e4da4e1925a95258b0c9126caf4b94198a472d1964792941535504bd988975783725c9f5bd36282a9a5331939333686d252b28e38126731544d15284fa9647190d1a08bd3269a1363b9a3415367e34d4198a524cd372e64725) (k 8 17 0x25ab98a769ca48cb3669a3d6f1a75357c25cc12957607f3e92a4793e972959645cdc12eb794b5d3054d29b3d9b93f32a64b034d3053da09614dc9d2ee36e7e60ca4157024deda3ed060a136b9ca43149b36cbb94cfc948d34d17b5acdb2ee52c1968c697acb22c9b252c128ea9a96322934d6149baa73f9284ea6ec930c8f315f3271a66493f304f94964e91ae4a0a5a649a625c8334cae29b5b5fcca34ce60df195cc8325d410cbc48a2c934c8cad24ba82699cea6415234e95d4954d322e3926d32b6576a2576a6a38cb9ea6b1913a5067b0514d4f5a292a8323948d35a45398699c1492c8d723148328299a4adb1b64b62cb98a521cb930f1623f7621cc3cda2c314b12a4ad6194abb12299a32295a25cb2e6f31)))
(br 133
(br 159 (k 8 17 0x1965d97b1d0bd8ea5cc1345113e45d8fe5187f19ca0a8d0628aaecacad4f52e24345cdb741ba834e53544493be68228ab6d052e274f9cdad42da9aebc93a729a9f39b111a2ada97a0b24514576563baa66892f1da08d15866a9ea72172a9d04d19082f2ad4acd1586df4123a476838594b4ca2a9e53e826e9634ee4253df2172a9b74b79721be8aa9b4e3b691821cd866488349c9b28c732ec47d784d96ad93044db0c5051d61b8c93b252e3045cb0cc9cd81cede939534f0a8a951e6ed746195e49ca925d734114ab569869a3c24ea5245a72938da305056da6d138d3d8e84e67ab0dad5123b53939414753d4468b37) (br 147 (k 8 15 0x5ac8b5ed474aca4d4c515214d5254a5f61bd2920c65986973ed6a4a46199a5c92f4125292a237d6993d4e535494b7ca66e30cd93460b4d15d30ab7d36525ea6a234792854d8ea222dea6ca5394d5119b9454d54d5460aa51735a9922863a2e48325c3d234a129a9bca5f608b9bb44c9828fb284c990b045ed57282b56292e66942139a0c947199a5ccd4719733d6487db34a13266e29f3d82be4a0941415214f53a4853d4d4a0c1430b57a0c768a59d6316b7d9a74f15da2a3a9d9459adcc1456f6190e66ab433cf65228b7318264d06a6575532d488a0a54ab45aa8b3d9b81cc9730b3264d159d30572dd) (k 8 16 0xc16695e4454a4bd14325193ec52d4d434ecb9cde8a2d4c94652b097b4897bbab63ed05a694ad3d155e4dd5353d3b28a37ae628745335974b9f2afaedbc649ba183199c8af22c7f7d9474e52e1163bbed476309dca53752a32928af474912e4cd092ae4c3b3a8e9ba5c4ace666952465494e529c0935535654e49bc76c2588ad4a53788a948c8b91f6e2288cd47682475252e562dda2b4c66a8294a6e8c89f2322f9a67727ab9dee3a1baa6cd53d4e42c5af30571162b8e45ba56cc18294d56e832911d60ab63054a30ca56ec649bc468b572329ba4a3ec56dba60a9ac2d0427c3b22c776192257937054f4bbab6b49826ec6452a9f111a6a6ac66ec968b5113da9aaea18d3374a9bed19b18fb1f628a94b5304c917669b22b9b74a69822edbb4116552c668a0de2dac6bb0fb52af66eb4e7721)))
(br 130
(br 162 (br 88 (k 6 13 0x25c5aa465293ad90a1e547761b741949d294814a88b2657225d5a53976d313f93976ae88b4bb24a689761a3a2d54a2b536d11bac1) (k 8 18 0x3047d8c268b033126c4c4974fcc15787dabe4e25d3612e911848158531305722e49b1f6af49f7e4ec4b982af182b9d6847b029fabcb926c9fc9f361ba4b982b94ec4babc4ba6c9fc9f12571525d92e32c8b1dc832b55e17647a94be29cd1398408f2a88e268a94fa3eca7346621024e91ea517c2f54a9f9ba989f4689ce4e14a4b952d3364e3345222bd274fd724fcaf4da7c6d99660869b74b532cbd36424d2ac15784e8ead336ce312ed932cc15c8d9304974dd04245a2465612a4911c439a4e54b454a3642446ade94a9fa9ad12f52e29ad132cdb274bd3689faaeb8b44fb53d69466465c4611724ad05ba26ca720cb9364dd60c744ba9a6e9822e54a5493b152fb22ccb3f8c125d3f1bad9308328e6479fcd623ccb182d93a84a8fa5495a651cc5a95a4ca3d7634cbb28d4e25c95d5d31263332569bcfdc6c3)) (br 147 (k 8 19 0x1911b29ddec6d9f6699a29f53c52b2c458b527d764d96165865d86565453f51f6a1172bd39414ad679993d51c9fcc8d924533c594d4fd47bea3c48860dfc9532ec26525612faf34ec27323a27e7c9f51da0853b4cbd364c925498a2acbb09115351dbea74344dd326e62d996324cb6bd064c4f92a2dd7d9434d4dd4fd316988b2829aaa3670de9f4fd2f291f216a39b44db374c932d0e182bb25c8b1bacb0ee4fbed3b16b58d435dcfd861fcc11a265dfc6d997b329a9fcc495528d1364db48cdc36ccb366e234caeccc914a861b64a724d82b9) (k 8 18 0x95ad6bbada98a76d8b0c2cf4956d4d8e93798a76d12da5c868d84e34de62635752d695d363b411299dad44a4b906b605a69d38ce61a6b9b0cb919c61ae6af28ede54d3c71b169b94f4ed1db78539b2b9274af9067da46e32bea4ac7375488ea62e32746194d8ecdd773323a525415c93a3ed4d71a6e5ac4195b4bae69badaa192969c7438d062d96db98b969ceca195b4eda6b9d3e7f5d1414dc9b973335863a5ac9bb4432cbb185c65ccce62574a916f5c9c733a7d5c4a43fa46e39d9379894f0cb54977314de675111e4ad3361a629d89129561475314e89f92e5d9b225552c336c5797699b2cc97184c5a6aba7e99d6c40942b0a62953057315115b08cb71a52609332c3631f29fca4b1b8d371c69bdb58653430d6134cd1b7a3c2c67e7c983291a25897ae3292b0cde3a2ed151cd370d15495a5897a64b8e632d)))
(br 125 (k 8 17 0x13a57ce4612a49714759d61a283b916b3d1553274e3abaa24c65a5154190aec4b4db8ea776f1294766213b4555d2152b4c609314ed364c454976c1579220fe3d2a4bb38c9d52ccca2a9e609311c6c1a08aeada4fa9f417c95d4b545a38a3d8e52306772713d6999a6d88b36e9a918add3d3d534a6d1c5295e20d5b669962bcbb619626da3c47996c234d9f16c670c314acd1b8cebb1a6b7a5c5dd5d305764cd8aaf55ea61619ca7acd0a557916295a699ceca3a669dc9ca6aa691a4e95a769ec748e96264cc53a3049995728cd2ad9834f254b098265266a9aaeb79214c4654a9832b1824992e9b2b572126af2eca323a4ca444ad5e4b976c31f24ad86c117651b2498aae93b6dc715) (br 138 (k 6 8 0x2bf4f2de33c9ca9927475c72d48ca7a4e91c644b95f25d3a719612749592bb4d4d7d698afd4c9d5f5ba23a9d38e4711) (br 136 (br 144 (k 6 11 0xad375692e32714193d345069b3b2c69d9413269acd1f2529b230e9b6d0cd4790226c774e9733466e71c9434d6d3254166d941b55b1449fb4cbd996ada5e825355baf8659b73f4ed5b9b94b45) (br 147 (k 7 17 0x13f25cf91314fef62bf314fd965142edf2a6d7e9e5dd3f53ee6c91f22c216daf5855fa6a6a6d1444ea9a9713af9a0ad4a51964f96a6cd45a0afa2d6e6d30a50955c6a6b1cfd315d9434cc53194e3658f96d85a94b4d9dcdc2968a2577736eba53c59ea6b9d16627cc6439a324a9335eccb47866d054d4c43bc953a464cb9b8b9a335d53652dd) (br 153 (k 7 12 0x3454a2f58de18da7cc64a0ad4989068cabec90bb2a66219a5d97c669b67e334bb4649d52b4c2eccd478cdd4ce614b6f4eb7492873192bb2a4a4a7ecda28bb2a5c7230b799b8b6ed16d5b3618eb62a69fb0c6ea7f1d192cd5d854c75b737) (k 8 18 0x970971be32a0a4626cc36496abb1766494a4196b7b232b1abc66894a4acd244af30d2e244364fa92abcc3988c311ead16ad1528d12d54191b4c4793a2ee8f1dc832b430d25a293aa9ac369125346d37d699422e6d35a89d25ca289d9d9861de3ad30d330e8a51676b523aa1a094f29a52a629d2e666d7328e9e56d4c336e7296e8a0a9a9d2c6a6acaa0a9f4527729919610d73523b430778ea8a9894a344ad1dd86bb0c3295a2cb36e6f3f13aa99239493136e6e25c831024e94e71aec7193f27eb6c59ac9192ebda2c25cc58c99225e469b36e8b5724694ac24a5239da6e324835cd5f4dc4967ed346426e828c96a26d869714153d9b232968b51)))) (k 6 12 0x1634c54f0a9e6ca9ac35f2a73748e622623586f5350d3d8e95f48e9f330c525cbd3763aa8dbc22c9b2ec5db6eba55d3d246fa505294f6ea54cdbb6a5a2aea7d753d4b63b27131b1a66b7a4f21))))))))
(br 159
(br 147 (br 113 (k 6 11 0x296afd35594d5415a9494acbb1dc5da844acfe27b2e6e15957e3b4953c629973791c245256a64a9e9e8b392e64d2696344c3314cb2a71d3e465ca66f0b) (br 133 (k 8 15 0xa5d24a0aaa9eb2c94996282d30d659d2e934f16a649a6828c9375052aaa7e9d3a5550569d72242dd3249cc14849f341b095514fb08d9acc14f920b1da2caca694d335a2baada82a8a40ca12f67a2ecd32ce9e17b0520b0915953e9b11039dbd755dd4faca9a5fd75aeacf1d958c98b3218d62d843419a65db6422afa5754f5355994a12cb28a6c96abdb586124484b647ca12b504c95326a61b28317c3b1b26b1b220d22772ce9737) (k 8 17 0x13753c14f5ee576f6c9624de525dc7426ea29fd83196479376f6c8d9334a292b9b9fc9baa6a2e0c5a88326caf6cdbd8a29e98a3c52e9ea1d45765e45f1a3375cc36e6f6159c36e6f4f574a2d24aecc6531112b2ee229ea428ea52f9095a0b6f5444d9b69dca6221966dcde470305ae6e7f12b9baa7832469b96364c4f19cd76f6c84dd4fb7a3c5aa0b515d854451aaa6ab5628bb31450c74b5a074d2d45d9866dc167b0905dade9b1ac419dc7f2ce86478cdaed6b1772334d4b2ce9e2ec7f425964846b60c4eac27f95c5440c3996abdc454595894afea4a57114559747))) (br 133 (br 148 (k 7 19 0x4cc99d3c699464cebaa5a725d89ce0d932226cd6d4b50cbb28d332fa2461a9eabbd71711de926ca062cf4d43623b315b6bac87199656d673e34c56a56718a361f665e7aeae8d932ed759c08d91b27716a4b94da7c44cb40eeec3222a7b02cfaee2674f659915f4c332606cd1573b8a33753334c972edb2375971d) (k 8 18 0x2e4c327aa8aaa9ca8a344d94e60a5ea83090d35097a15d4ca6684cac84a673d38c598e6d1bb8849a299ddcbe0be5999639b44e3cf84ccd165aca346926cddd0e139cea9632d76d9182a0af4999775718268af2b8d94bfa96ab8d9b5d269e375651465d9ba4b82da5dc6d932d871d3e466933175acaee66c0d86a7814a59b4702a0982b49baa132d498ec341bb654354d618cda7861a9f4dbba1230c87256a4ddd9f14a36966d10fe5d9434f8ea8b11)) (k 8 18 0x17655c5db65566899a21d97234c499c854b2fa5eaba9ea4b2b0c52ed9a849b60ee4189624495274d3345962ee7732d76cd196c328b09998d94ccc518acd42657110bb6c99666a5662a7a998c0952a5b656f2ed5b176658ab32cee316560d6d1adf97a7cce231d12b2acdb32e6625633946cd4c4c362be41a271aecdb8e91d848db2ecb94264657e57051924cd9622296cad5b52d6255ca14b4cb5dc3424a91992bb2c6c566923435721625da8b11435860cb61a4aa08db32e671198891b2cbb4c54b1b29e96262cae1303)))
(br 163
(br 155 (k 8 15 0x15685ae69596665c0d870a957593c78fb5acc681a57332064ba6640d76196426672b0ed030c381a424baccff6f266c38fe30d764b87330e9642c2a6cb36f3e859ccc38190b0c67f0db3993c4c4e65b0fb42d2ec389e266859ccb74b2ec67e62849726690e4b587031726694d84b4f1e465054351148cb148490ac6c31a6b91a64ba06a6a4659c24cdb7a3c425194b52b4ecc3818db3ecc358e6640da75f18f3470b32cfb1724359a84cac9598d5336e66262849863ecc6a9cccdb5bd762570b4b5a74f) (br 87 (k 7 16 0xb9c2c28a5b0ec4b53da634ce66182de1d7357cc322a456166ca96d329497479af18669a3c9729cac23c971be565f22a6e8be2d6be4b8de6d90b21285e1c829728aa135f21684dce9e9b1af5cd7725d3612e9b2fd0ca08a9a56d325d5f52e22818975057385b2c3e51928622848a552e16e3) (br 167 (k 7 15 0x21699bed2354c5ec634ad3661a167d8875994e6f0fb99b264f14542d295ccb6af8659024ec550542d097d8de36e467f2524e91142e8a17cfb45509bd90942f1e17d233ed15424c64251542c85e1c294dd88a1684dcea66daec8586f6bd93c3a46732322a695be6164b4d94ce2a4554d848d94b4dec9a46d3) (k 8 18 0x1ce577f38cfb086bda06b32a6818d7a6c6b40e56599f65f2a681966a70db10e34922cb62d3a1969d1969197ca7b78a748ce620a85b2c85caca7216fba28cb15a3ba32918a582bee527f0fe23234e0682dcd9616188a3230e0685b2efe51482ae4baae75310b455965ca936111952ec240d72a2dfe562c4a29fca4a5a6597725f1ed32edf6247114250b3ecbb71888a165fd2381aa6cb21285b8c17a4fc7a66a2b6e1d9663b976fb145bf973a99c72be7888a2a85a0642efecb30ec1aee32ee62e545ac90ba988cd85455cd5dbfcac88976e31a65d9293f92b5aa8afbd7881a3285dfc84a16e317a96bef3e088a1669a5cfbbb86ca66d33ee2a34df32b5ec34e5671d4c7d8bd32d2e91acd03b7a3c22a84a329d23c24cceb9515f60bf612c28f0be47dbc81ae4b79737b11eb5958a2c4503414c3658bb1965dc44fb425c75f))))
(br 167
(br 147 (br 133 (br 89 (k 6 11 0x6eaa737414b9b4edd957b5b06fb0e31826693a7f7d816c387f37dec4992237d2c7d8c1344c9a4a225e9268b) (k 8 19 0x1b3290a17da971d27a6ca5705444a09297d9a69a8fb34d418e949928d7b2cd33660a3eca134d05364a0d246a2d53714a9ba56d319a8ea6a94bec6ca6f051389bb4c45ace9aa52fb414864a4bd3646c93794a83494152528855e82d34dcc0a6a29652fb414be282b588d34c904db64bda0953516925aea22aea4d84aba93418e8b95167a505615466a475414f49ed65518281dd62a0aa34915360545a0ac2a8b2c9b93765936d99486f61c4e92954e93732e6c5a6695aa73752e22dd099a6c47a564dabc9aae5921c7112bd861bac3a6ea58de21a2c79234fb2ec6491aaf16288ad58a284af55d372932b14249a9da64dd2b26caf2f51166be432c9ad5d817da4aa58e39e8e33ed9b54e931520a1734918a6498682abca12f5f6c385cbece329ee6172fb38e963666ec1)) (br 132 (k 6 11 0x11154c4153799976274b94de7a71d3488a7a71aa33126e9aa0a4de664ddb236c6371c8c4e91d5c91d446c271aa715142379c619a9d23ce33f916b3) (k 8 18 0x48d5325b2917aabccc59a461536e9935f5154b29ab6a8b3748e66535374cd23b787ca473724a9d584c9b0a5296745a889aaaadd1556ea945cd8752ebaaaa8b3125a98e1496aaa9bd346069aa2a5b23948f948ca113665a563f976c971c4494a5a374e316f6ea473388c7452d9250a468c9a63372d1bb551bb5f52c96aaaa5abec928464c8e231515d59e52186589f36148c33ec5969ba2f6c3a48c365ca47c96261ae49d0bb6492d55caf2e586e38a8659613e52938e5a30d5da4aaf158ebec324b11969312696a22a7948c350453c752924d2d2c47c96296c8e7a13b1d4a49348cb14466653488b744acfea5acc9bb04aeae3190734cd3659a6f236c8444d9b7a3c6999265ca46c996b919669a762b05))) (br 105 (k 6 13 0x29296ccd2314b998d94ce5709050a3c4fb2c279961976f47cad295292519b3326694d2dbb0b019e67294f5354652528616918a78ebe41764ea955b3763a7ca5298a5afb) (br 93 (k 5 10 0x263114a52514286c7452a1a61c6466c8c5bd3391c2419a61aa645ccdba60c2c84a5afb) (k 8 19 0x23c2fc98d952672668b94250d0719cd966e9b268aa4612168490b659b2a4ce485a1b5d2468e9f27da1a32e16cd2781a37710d233b94e719f64f19a9c97d462a2b68d1548c24c6ba32cd9526724f0e33ec9ea30bc375395749e3f2a6278e34ac559dd0b3997cce212cb23285a52b2b072b1c6a3117a323a5ca1adbb78cd47509295550c347505425967da2c4150b425967d9dc63111152cb618b2dbe3a445254b51d434fb66a132b19aa4e8cff331967198632ce3424c3958c638f4621a88dbc54ccc98e048ca1a7dd752d21a7dce509216849f6cd5190b3eca7119c59b685a567d99632cdb4acfb42c5e4ac7e42cde259873327d175722286a122731d4d5114945999b094a6162530b7d8958b68f16d4b63a85a524750917a65ae6ee2e6ca4f13127d5c6da576f08ca178f4ac9e2f99c959166da8e674b))))
(br 171
(br 155 (br 79 (k 7 13 0x176c35bd3b2b69da9b1d12e25e9b090c38ea1b394a49dac628ac34ed098c919426630348440cbb9d9c62fc8d2d13d4652382a06908bb4a56f888d9314a6cf6121538ea7a9aa0a88b74c9b0482b1edfb3eb7be4689595ae7ab7d361727) (br 175 (k 7 17 0x58c2ecc148cdd33466c1c9c81b0c60a633b07799a06c58a34cce395a7640d767d97c7d86cc9e5629ce39d8a362d3b3ecbe1f25640d2b2f8bc9da5640c4b5ad2b55923485f63f36c2ccfb364e332e4e40e764ad8b29d3b3ecbb2f93c424fb40d8a998c311c5f32cb36c94e40ccb3ed766f) (k 8 18 0x1566d99661c0c36e064f25a88a065e9966c93a8b05f8e94a66986a31967d93a971f666996bb1f686848e4fcb458c5e6c93a13b34ed239590d0cb93c2d664c527196c358c61cee0612cc30c3cda125657d93927b5a7691cac95987a32528ca3a969f691a4284a1a51accb4ab6a69277ca4703b7881a57276cc42d2b93dfc99a5640edec358f7e38d294f493a130b13b425279590dd1909434a3599274a52381dbf5e14e659f68b1dc22cf94451985a1a51acc84a1a88a66ada52575099883bced5b91c0f3e223274ec88b3486c7488a427196681b0c4ba9b09256859767d9912d4cb9388e974e332cb55958622286a132b3ed834390d32d319ddff1e7f))) (br 79 (k 6 14 0x1a6b99154247cc65314093a5c9676717f8c91925d675554d48d3182a92316124162a34c975ce16cb13d4251540aa6263114f5194851d3e51540e52424a72cd3a4150940d7343) (k 8 16 0x11140c25eff2b1776714c5f2568320650616b30692f58a5dbec4e9025cae6599f6a70952f8cb2065f4e8ae17ccb4085997dc65ce5220d4e23295a7a48f3298b164eec29d2a29ed144264690a5a48df28ca1688b8c5ecbb36e865399671ca6fe1f6cd9068197c32d2b4b906cd9c6322bda425aa168cb8df77fc79fc2cd3a53ade3ee8a425234b47da471523291be5117196f4cd032c2a89a399adea2972fb16f1fc66bea965caa72b0c584a2a969f288976e32f8b0adea2972fb0fe99cacdf5f2761fc42d02a9972832d656465114550942d360ff093151522b0b6588332c8aa6685a74658931fd3b6f514456aab5ae5f629a9898b094b5293e430cdb7d94296997152570b445c6af)))
(br 175
(br 147 (k 8 14 0x88ac440d092c67b6f192425627f20658a4c3e43f9a696c167a0fe8ccf53184a22a70a2a63054459630d0940d119b91914a91c25f64f465cdc84a32fbb7aec8c92388a3a84b14515032e4a2aa692d9d9614c8313a629763fa06cb9b90308f2962284a069d212c5182b7a4e564ec98931c7a7709465f73323a4766eaaa56b09452ccb7aa72b14a48cdd31888b34dd2b1376e96698a47118c8a0c653544525818b923ca4a569ba9465a92266cb9bd353148e12d91532e54e4cd814ed497d8b0decbdae4bda744b533b093a5d54e57151414d47da6f4d4c52384a4a968c314aa6a47098e81fe929d95efb8a92d2845797a2f56ac8c653948c8ca5a5097b1d7c8648c44de9a52a62cb26e98c8e22e3) (k 7 11 0x19a6dd8d77234ac919f27da1ad321230cb94258a2462fc253b2e48ca56b7b0db2424c35890930ca532d77030fe1f75d23a7da12bb176959f686b34559766da57030feb799a81eccbe08c1dd535d9f66d97d6f1fec6212d940d8733))
(br 147
(br 87
(br 183 (k 7 16 0x1728312e0eda68f06cb4e2abb8bb528bb20dba454432ed0b4bae6cb07695ad64587325c835cd9640d37432c613ebd96a8b25c431bc7f32c83bf82eec685a769f5ecdb14b2b2f9194850913e65c56ce22d7b22b2b58d1efb10b5aa5a2ecc336df6e3) (br 191 (k 7 16 0x81a12bb2767f42c0db4d95a65c54499771942e525ed1e1524d927615f53a26cad5c899c668afb04cccb7dc544dc45039491140cfba2905425035cd0c4cd7352d3bb08cb42d72a2cac2f5825287dd36121b6d3beccb8a8fb18a6dc65f23e519286223ed2b1de16e3) (k 8 16 0x4cd0bb5a972b5cc99b065da134310b2065242c911fd334ebec3157b36df650a5ae31331fd0b65936464b57188aa3285b17290fa49a74b91b6e37d94b60d539597c858fe42d534cd4b9592bb983baec7f24d2b4cdf64652d3edc68f2564593662df632c9b4a494d0c46652fb9987da4f0620aa9a06cb252b0b16fb5d9192847332cb571d9c32e52212fb4ae7a4ac31493c69762ee423fbeccb8a8a6a630927af9242659b315445c62c6fb1f6e34ad531f74b85ebc54e66b3ae6d7a1614999b0649a172916736e53af129c7b4645a3c99ae5457d90b306a2a178f15550617539587ca2a84c64a8a5284a16b50c5c7b4e5aa726dbec88cb5c7cf07f42d9650d367196103e99a16e3b17292e4e37d96b54e563ec7dccd8324ce3b38cb26ca5a86e3141b094b526c6454a4a9b29a1beca590ba9cac454d95d9264651171d9f5fbf)))
(br 79
(br 183 (k 8 15 0x109414969039ea4a5cd538cb2ca9897b3acc9190341ace425034d97f40d6659c81acc81a6c5e1965da5c84c8cd32f859a0c5d932c1b4d7353d0c2768ad253d4652d13669a4ccb948c542e8a2f53a1968b25d72344c334d1efb09d84909444fb5d909589193ed1d4258a444f93ed19475219482ccd66597691c251d4646e9965d9b7110e7036c8f9306b584340d66515ba609f36128a48973c696a6514d6c96aa2a6a889ba829f2ad0c117d06c991e658d959b461737) (br 191 (k 7 19 0x4649b972b0c250306ca9cb12ee6e50d3b59d6ba297351151849f282a07831435c55d59c4dd55614c53788a4232d378ca3a4651d485f67c91948e07291414ed1d48e0a90925818acd3585196974c4b350e133d16b2a4f914e3f96add1b2c19b9362eca5304c31fcd3182d17d8fb4dcdd65840e6e7ddcd6b59d4b59c2c2aa56d0cc295b494c519948735c949464b3beec315) (br 223 (k 7 13 0x12685b2c4a4b965ac6770cd97d23a1ac69b2868190358ceeb30d352c832cc69ddc3fb0659e1e86a717b54e86b5ac666d4fa30bb22d0b539364150b6599f59d9c6597aa1943969292744bae71efb14b32cdb0fe6dc45036c9195457623281d4583628b0aceb1c4519474f93ed039496763d039e9835846cb1ec9b074b15b535ae1737) (br 231 (k 6 9 0x63c2194c8326c4994e85b2c59c8353e8c4ba06b322264e164450342d9625d0359dcc5e91955531526524a51e5c89dc2e8afb) (k 8 18 0x11122290a12bb1a629c7f2ed254c6228ea324451d4660a2ec9381b6481a3a849f6c520a81e0c34c59cde12425f67ca3281cf44dd5d1b24999719829f2908458fa39936a71fc4daee2229c8f4ddab60c7f24e07293262faaa929662cd962cf494eccb5548123c9d2e5f616aa2b7add252c12e6c5a9694ad6f99bc2c34c8350d4e4787f59996415191fc91d1852ca49d2e48f7dc548ea128195d52e329284dd4d4ed4b8ea47052c2479729bc249bc0e7a26ea9c24f9123a19f69bc1503c184ee6e276a6b091e25d73093e484c142c47f2ee6e29ecf11a889ba6311484a1c743f94ec1c648ca47033e48ea42fb9485d8d6d1a9c41a469b23cb332c2e5969da5afb8a8d30d3506ce59cf459d2c5e93d505964f676fb16768d9ba69f2c9b16c1859b75933e6e6a9cde179f)))))
(br 71
(br 183 (k 7 16 0x2c6bdae681a4692a32cb216b32cebd966e30bd4b573c7966fb0b37ddac659c61968b7dccc5e9635cd238899696933232dd1f6f95371e42d4d48cf9b38cb42cd9598cb196599f30b2ee073713d5044e6176b22333bb88b5ed03598c538d3d525517ca2b2b17365909598a53e4b3456564adc753) (br 207 (k 7 14 0x14b1339ea628cd9c9b2cc61ecea9e8ca994b85dcc16788ccd8329e9629c7f1bb3365898c4519425035d84f3755322d031425ebe4b385a5b371678ca5ae30a132dc762e969bbeca5a06859c67d97b42d83b9884a1681903aaa4a8cd9d733eed6232cb38cfb99899a476768d732cd2d40e6f7f) (br 215 (k 7 13 0x216498b63facc9b2521ba59d26168ab2c233294550b65e2c85b8c7190ba98e3a5cac98a6a71a162d67a9ca9a95bec948fe5db067da069594b2ccf9376164ad8352e7b371669191542d9652d0b7190b7d8e34f56742e56174b532ee6232cb2cc8aa16fb1f6e3b19032467c9f681ca47ca0691cf495b16a5c2e6f7f) (br 191 (k 8 16 0x1a6c398f2ce96bda468191142503b9a16cb2165262afb04fc7b46bd8c659b8c4c50940d0b65925465f76b0d6498fb718a0c2ed72b14b63da35ed960e74b71a568192bb5ccc45881a8b3d65936598932cca798a4a8c849a678342e564ad1926cf942cbb71d9c6992e8194d5d8d92f52d2c7032e869be4b337531d386b206a7207332ed0b6586597695c4488a571914a4ba630907f529bb0b40ce630d2d18658a94973e4859f6dd5a9334f64737) (k 8 17 0x12c8b20c1dd614f6aac3a962ce99a9661cf60a8cb2c42ecec3a6649a6cb3099aa6cbaab0e598b39673d4ce0ba310b659056ea6242d2e7c89716c7f24d677327a6caeeb9ad640d26324aad4d459983e6e6d3324a2a67058596b3fcac1771d82a4229d831fca6a62bb17960eb2a9ada4aecf330d2469632988822d4e3fa945da5d312ce122ee0622c95aa627916972a46197a62be4399965ab7481ace1737085e8d7352ec232485b2d2d24e525c85d972cb2858b52ed695a6642d835ad2d9bbec8a94d3e56a3e51542632969f6445091dcfb5d8fee3)))))
(br 63 (br 199 (k 7 13 0xe31c6fb66c95a5c619f6659054ccc14197614ccb45a0623265274e359cdc20eee2f9664e9c639a9c9d8b9a0ca72cc525224394afb948204a1275f7634eec2414f94453b4ce8a17b2edf7435dd7342d2b1f7634cdc64f5335652b1f7430a5304b332eef3b125a8abb732127c9f685dae6f7f) (br 207 (k 6 13 0x494fb2a28a884c8cf93edc694d0c928fb32c5db6da313c6590653a2cb340e876f14329cfb13ab3586fe29cef6b1c67dccc32da3458ee2767d90c8b16d664ed2362c9dd0d835ce0737) (br 215 (k 7 15 0x32d735dc9e8aab8e2a94d0cb0a32a486d9662fa0761253491c75d1766da0755a1860a2b3b95dbc5bc9d7d96fb98fba18ee5387dca56616a969f653b6c7ddec2d9ddc76313d38d0b06e9979b1868891777ac9594d593b0abb6f9588199659dbe76918b79767dd8414a68cacb33ecbb48edf59c187d99662e35c32d521364e3b18819f27dca58338e8737) (k 8 17 0x50996fb66c971c69da8723196858718d6970a62f9f6dd23a96a3290b0496a92b5aa2f995977374f922f461b25097b0b4e44a50585b2d23465214256648cbb32e073722232d024e9c639a9c7d8cb17c772cca73ed331f78b2669dd853a1b2539625da66a8c14f9167113ee8a2228ea328a9f281d0ca712e15d4191b2c36e32a48b385bee5248d1d46491a331513b8a8a184bec446863ecb5b1be50b71884cecbb3e4fb42c859f6889968b27a45a1699adeb9ad6a8884ddeba4469a65cac88a16658ba91acc2cd73858b69594d2cd239d97642d97039bdfc48e867da560fb6e9827ccac2e90b65a46b32565dc0e6e4dcfb5387dccc9995d95a46152b322d2d4aed73712b25681aa4a2a92a8a067d4b66e91ddc7d8c33352d40eaa4b503b5a924550944541a88e34debb430e34b8b340e6e32d494b5f691d8effbf)))) (k 7 15 0x4dd094a51d48c84a729da46fb2a248be51546482cb429da26d976a1121959c6536125ed6691a328a8a711534d072b106b382b6484a0abd18a99a2a5d8c51ac9d958832ee6e2951548dc62a65d9cd4f110a726e9a9ba56609f29189d1524eb656703)))))
(br 79 (k 7 15 0x34ce3315514c52523b0510933576425a7231726684ee3b4b23a7cb4c5ac449d94b2eca361c668a1a6a58bf1d44497177252ce130b08f2cccb315860db539754e587193e50d51461a8a65c445763261cc5235293d2ef194453148e12197235c99b03) (br 71 (br 183 (k 7 15 0x1f2adcacdb0cb5290d5c8a52cd238499ab186cc2d6361a2c8499a2e509335634593c4cccb45a5a5096643116d1a567f2562cd4d48e12285722948d6199b031f28c9f6818b930d1d858a513358d4b1940db24451d4f53329d4d84a46d311d4e4c385925465116ca529686c9632b0e661c2e96b1a5c439033ed9a22d0361a12bb) (br 207 (k 6 14 0x4f4989f32918b20cfacd95296903534f9c38ff33253233ec8ec2c21269d2cbb85a5a0a8d2ccd88a0a86a16732ecd3196334c3adb067f999093353128a98a1269c652d4a6078f) (k 8 19 0x31ecb06d2b2566b36e6673082ccc99b0f1e81ac68b0da6ea46bb34c9690e23a32e1266ccce60adccd7f5af66732d82566d9ccabbb83995777d9cccfb07399dff0e11d2e50999a16732164ba58829f733b187371c4b1628758e0629c3e6662191912d4e91a16732678734c39c0d63459113ed0d4251d5d90b21d8fd793c2fac629583028a4377c7b46732563197c32c63c7a56c319a61a575b58e6656c918c348ee77f819fc6c8fb358fe365a65d90b3ecc31b24750930e174b14b84b17ab2ed870c3858fe5dc0f1e97))) (k 8 18 0xd190b274fb4590930e566dccc294cd30e66a325685a5c4387633746619166daec29e767c99a48e1261c0c20cfb458b1cccee5bc366de91c243351db7a1333958668e69d8ecd59762d91685a77435cd2b276b9a0c25d86cb0a74a4cd30d4a919f265dbe060878485f21d9a9892b58c96dbd8621a8b0ec5b9dc0d66095a46a6c252d143a3b7b4cbb1a258d8642d9a48e124a66303d78419f68b26677076c593342e86b990b5cd06659233e4c332edf0315b42e06b3cf8b9a76a1c0c6e9f2618bb22ccb4ad0b4a51dbb90930c52a1ed73308b999f63351d267094ee565988ca950981dbf1e7f)))))))))))
  · exact (br 139
(br 87
(br 109
(k 8 18 0xa706f2f9564ba6c47e327d8dd52c5b3ec445096ca7a588aa4da5d1e3ed3a11e7d8ee4dac49d0eed95591340daabd0a96c9425596a6eae4a784a94f29465257da12115588816c94efb22b0314ea7a57095cb4c56e6293a9e8f93122a4bd4194c9c3755b94d3df64c52788847d294f672a5d3d33868b124e969aa90ca426e7f1f89b242750d9e886a7666151389369d949033ec7da763e475098a91514f4c51d4693654a74ab262939368ca3b29448949ab27565312e5154748cc4c8c957096cb2c0ee9716c24e4e3faa21bab13248147c9524d368cbee528a9131dc7d284cb455568191f32c9cc4d158689320572c1)
(br 105
(br 143 (k 6 13 0x1474fcfb50c4d9f60a54e972fb15390c2d0d446dacd13f4d93f58d5d544a9c5494cb5197d93f4d51949616454cb5ed0b81d3cc59963252919aa54d5f64fd2988cc49f894ce4a9c55f64fe171d) (br 125 (k 7 14 0x11542ca73643254e29cfe49962629618a9b2466de81052cf64295a4a24a9eaa26cc85194564e4669e32cb13163a324cd98a74a1a7e376b25344bd4e6ecf490d55199389b314ad162b08c2a0b745452745616b7b2e9e29448b14cb8e8b1c9c649973f98ca42e9294551d409294d481474f94851549915648b129d32b9) (br 83 (k 7 13 0x13340d7b53d9b102cbdcc426ab432628ea9f290c540a66948814a60688a124b5214cd15425aa86b2c2b91a29898ab28eb2df250e236b1724cd67869098890965d2c60c93aca81e8c92a1b8b23239b2e9e4188caa694d3c4a69e8ec94b930c9320ee70b) (k 8 16 0x1f2848dd4fe06bb9fc94a2ab181386ebbbe6d6931277caf681d1c98a3a848a3a54b94a75e4269e53eee4b86c96262a548ec948a9f2989564bae45ca1add3b8574cc970913652755dab2b8862e50943666771fca72b206a9b362af0b1fc9984294a6e565f08aa4c7f51c4a59b114749ea2a99c345c98b094dd0c17e66cb8b90ac3b49ad62d8fe49d094c43e526b7a122d94185e5c7f1263f92e424c349cc9858562d97c30e663f9de5632eb78ff2b1dee624ecbade4450d426672b16cbdb367bb3894b5eb39974a656b5a4d6f1fd368304cd3f40e63114750d4e9331f3218a85292f094d515485254a51912b66a4e8e9254acb9475192f915a7a761626c911115b51d42d0999aae5aaacab8da48a7d8a60d6f4cc92a330b26284c45b2cb))))
(br 73 (k 0 0 0x0) (br 101 (br 98 (k 7 13 0xda235b248bec40a232d252dd21651eae25b594f5191417ca228acc51d4266644d1d42c89bed096c8b944d095aaac11e95214916e88f4688f15c655a9114765a7d84accd572d44ab64a95594b40d2d20d191f2fb40b0c55885cfd154b503a79155c88f1a4872064e4e4dd4fcf98986d245572228acce62c9) (br 108 (k 7 13 0x4fc95abea0a5a8cc9c54d653124a3053196969305318c84ea9447b0dba25a90a7f6f242aba7f4755c4c5595252c542df294669e988a72e4a6a836f939272a6b2fb04569e89a4f29485257d91d4cd218cc2c1c50b5a8d58c95709) (br 83 (k 7 14 0xb7a06c9284dd2d42de93a34518ca5a6e96a1dc8b64d7c294d5306322d3136490d475ba112a5324332356b4b192a58a521689a62c9408b594a1a44c3e69e3dcb54b4553347531425aa6f296c9af642d7b93a0614c9b22c459366dab8813548f489095aa5c42d514549096b299392744ede13a4b22eaefb) (k 8 17 0x8ec652718c9b13fa1a6a49c89ab29393ab52445454b4d6269ec86de52d1922681c9d594c54fa38399233f5bd032d557486b613644e4e8cdbc6693f4ed1c90d6cc210393ad4a1aae4f64e8ec84af291114c5394f5194851d43450c253b331f64648989b98b25024647126ca9479039487dcfc98c853340d3b1f2664d45526ca947ac24b65253d314750955893b2486b7446a8693952fb4ec5449c55aa7575bdf62346d476325b45d1f53d64894892c4e42c922692a2a66929a7a3afb2de9ca4281a67192b69f8aba6d053a11a8e99afb23b1932429f6957d924a525475f64e52140d338ca829d2682f91e9745449d925bdf6892b95b1f73f5351516a2074f49d1364a24c30b)))) (br 83 (k 6 11 0xa5c6497374c9086a328da592e40d0d6e9935b0ec121ada274b648c9b99060da8690639b25414bc2c324c5408ae6e88fd8d6f14b97adf279488d051a251946b2449cfe46b751efb) (br 125 (k 7 12 0x7f234beade54aad6154c4947d4f512419594d5bb292bea8aa6b08dd466531f11f9f88d4499b0b24e9494a1bb29204ab0fe93a1646a3d92b12ae53d599fb321032548490a96de2948146515376c229559a988ca944ad64dd4d652d9048a04a3103353265210681326a624b3f13e6c92a51c543bcb556c5) (k 8 16 0x2330b1f285a2a1fd0b9f90b81aac6c962458c985d2c5a94b8c81f649ba375250cdbd92aa5a4a8f55858a1693a3cdd4bcac5647f7ca22858c584a6254e4e831334347f21a3150d3563a84c2d074304e696b2c852d9aa868ca4e1dc464a91dd56890f6459568f296ab8ab22edec1a0db225a9c9528ca4ed93f893b7441b256214b3552923e325ab64cd0cd43512c98584586685a3ca5830a259725aa9d3d192f87f4185b29aac6e95b222dd96a4f2962c4c4b839a0c5f4cd632d823cd94b9068bc5847a8262906c924247907198593153e571f)))))))
(br 79
(br 113
(k 7 15 0x619625a972ab13144d565094a5cb2c55cfb6296a5e9aa314b568898a2aab1bc9766a8c295f65a82989e41bed2e3648542c509b26a97a5a9220ac4f1ac434d489a05867f5584da26ab25cce2a4c3658fb47cbd1ace60de40aacb5102b58d72d17268bed473f0c51b2175359697ac37d8c32e4b14b96a50a471b)
(br 101 (br 105 (k 4 9 0x26d092a421db362d4f42616b7aaca5) (br 129 (k 6 12 0xab2f487102989315b66a2a4bd8892e152ab46497acb0c98a526a93aa518a5e8c54c55650b3442ca75597a62c249484753a172710b49d2e314d955942b9) (k 7 19 0x17730d1309d1ac93ab8bbcfdb236eac85a3254e7c2af0b4551f365864390b47e265b0183375051f3ed0e61a273f858b930ce254e4c30f262ad1f464a515785a3e6cb0cb7872b685a3e49dec8490b55e276f19a84b1661a274b0657d91a275136e942056fb85885ae4c32f52e3eca5a524eb7485a5c9e42cc52f4b7271b229c5c97c315725e8dcc344e964f45cca64e8b))) (br 97 (br 136 (k 6 12 0x106899376f0478b6a362d6c28c8b49d8a6b18b9ba3618a52a27294d881a369b44d37adaa27f2b6a8a9c9b95693a36459063ba8634d2746d4ed90dd52e9ea1c549fa2a4db171f) (br 82 (k 6 12 0xab8d344a14bd40c3eda61f2fb26e7e81c7c55d0a8f97a81a9ca1a428c94f49d1b26ab2a4e9ec842e64331465f614f198188f29c53b4cb584b6446d3d6ca3e1f6869171f6992f15) (br 154 (k 7 15 0x49cb94c64296a32d9314375316c94f49e5b290a6d8d7f61c4bdcd6d53e7f1f24e2f4d947e3a47e4a6a4b92459562ccd5652794a330b054b652d1a71f7dc548ca624da5a8aa5253d4e314a74c52d4a66e2b66b16c2f91e4da2d0b8fc0c2266ea19439f8863692e8ac248598a538c59fa4f13) (k 8 14 0x10b0b2f5034b481b149b9f681a12d91a681c7c54c54688d13a86c9746c9845a972913453237497a0a9a21689d5d2d08f85b663a29d1522b0355d2d7c81c8c2c53348eb657a29c544c181c2caba5a53d048aa12d925a6cc746caf42b5925a24245a16d34fe3e5057153529354978193746493a2a8ca4afb40d096c8a744c62cb45190b69c7c47a3e2456d183272e5f684b643e972b699a93a1303be9153143f9126288f53a524a66f0308aa42fb22d0b698d32349781c7c9ba869387d5b4b97da0684b678a42cd93159512da0c757122684a0686d348fa5acaa3af925a36682b8a648a94ed525a3b8a334e3e47d4d3ed096c8c54549b29d1f81df76618b2d0dd9b91e4a525505f684b645391e4dab68c9a64bc0eb281)))) (k 6 11 0x23aa549c53c249b23a4c51b2a5361226ca9cb193a12c5136ab1364c50962ab4a792d284d97da162947b26d2384a3eb50c54d8ad26e3ecd))))
(br 71
(br 109 (k 5 12 0x96b7a2ca314a6a962489927f2126721d1305393a91c251d26d135e95a5899297) (br 101 (k 8 16 0x152b7cdc84a3b4b03cb0c93bd88699a967d8a7a5f4b39c9c52a668b0e6438675bc42d22ab2358693c0cbd8b52f4b9216ab898b52e4e65ed5f42c712e5862277b16a5293a5e96d362a6a726c25313719714bc9585ad4a92e44be16bd9385e95713334b911ac326c5ec30cda733444f25471a2d6a5497242d7b27b780bf0949e7a4f6be97a9c1c4a989ab28e87149e12d911a5e9529d24f15a58d94c4b910b619370928e85c9e0697) (k 8 18 0x334c92d51b49c3652d24d6a648a55ea9cc508555a163d8364fe4297afb42e4ea587d9fc6ca22918d87b3ec93d2d1b47ce6085cddba6b1ec3dd2c8d04650a6713db299922314994ccfeab819193ec8fa168da22c9518b111371a9626c649fd69588b1518e32c56a324d153cb446d4e425628a9c649efe9fc4451844e42dd8596266af42351942c3ed1a4de176f0adade45a17374ae127dcbc85d7e961ec38e6a3891afb1f688a26ab26f0b9f84c906fb1f689d2d2b09915c837da564b2570b93b64545f68889685889cd5512c689c2c4b1ecb1a1689a3a9b9fa5645c7c156adb0645b64b12126ec2e6e2ad1b42d4e58c9b12d8b22d0b8fc0d2ec3)))
(br 67
(br 83 (br 143 (k 4 9 0x235f69bade99906c340ccb) (k 8 19 0xdb2ad1d4dce332d13085cdc4db3e99a06ab24e42a6efb619b61568dad6859f737699fc9b81acff031cc5f5586cae4c532446eaea9a068597c2f88dc2503abe7c2f9225a9b3270be3991b5acd6104773440bc58b9316e61f172589863696a6c8bc8da162197b42cbe3f25a3696a51919425b24f1866496a629fda621ad3324c56d9372adc630c2456f04c4f5596ad31cc8b49d974f11b3fa664de0621b1b2de99aac8b2364583faac8bbd8399b499316174f23645a173723a93beda618a98a3a93b4c8b24e736587f4cdc72f)) (k 7 16 0x66b2d1b28ce349cd34dc12746df695dfd3714c5feae9bc4c54b8d866d8fb699fc21642df65f20c85c4c56d0b7d90737618fb26da61a6c1b6444c549d1b24ed6c8993d5866f0b1ad973f2566699210b93a12b513a34d2695ae596568bd8b669a7e81b2d56216fb4ac830ab85a2a5cb2d872f1720fb42c9b9faa4b1ad4b96189b32c9381840becb90e2899729b518a92c45c992a332dc71f))
(br 63
(br 109 (k 5 9 0x21ac1113589b2bd324d31091baa55e962489a64750944d8a49c7d3ed0d29592a7) (br 113 (k 7 16 0xc1354992d4c90b629616204b7a3ea57d8f61ed11295364d4c93651f5ab0c2268ecb461b667e5b5094c484a635b27313abaac42c286d91dc97cb5f64da2285c9c2148d7d9571dd114bc6c15646a16329ba5a88ccd862aca15e8d94256a2227dc9c12f574ccee88b0d92a7) (k 8 18 0x9923a84ac4ab15666b246495a62881ad4c584a3aa71034fe168d84b2ae56a191b24f2b4184fd8f5bcbf5b05e97d03ad8bd8b5cc8adfc77217434d957129589528acb41473f5fec6b6a6293b65f642d29156868d99ba173f2532789834cddb1a3a41a270b1aa86a6c4d8b0a6f634c5139f8a528da6356aefb18b44d367b4ae3e25d5f2166cb4c93becad9f6898d3217038fa9f290f624f297ddbc53e061394a50940c0d33858817dcdc51d5f0f9b7abe5325f5b282839b849364777d842dbb3732481936d3a7c6c4de165bd277d8f64dcfb53e36732264c52553c56c47378d884a234346d4f42da650d379990b46c9e898a337326ef617e168dd3d3381aac8fa9e939570ef2d23693b6469c7df650cfb4dc4e6c68ec7cbd858d34dcbd84a26d5026cb6364b51d998ee88a3f0d53916c3)))
(br 59
(br 75 (k 8 19 0xc90c9265726097acb09b71aac44d37858b1a868d93dc65fd13a3b0c85b4c42d4725a5cb8d864dcba9328ea5ae351d562acc12f4b9659a620c9b50c85cac59503859124ad136ca2a4dd1353b0c5c8bda0669c2c93558ab304b96c94349cd353b2c89b6c465234b513ab97b32d0b9fa4e8db8ebe55d1b49d0336c81b2cd30e3559a73fbf97c9f9f644d032273f26d963052746dc66d9bc325726097a42d1519286ac46ca2a58a94b96181cd967d8f68db0d4e568908d914365a265b485870b1b2a72f6a5a4d562aca76dcbc2b59a8e8a3a72a1a7f63475130b1a26c1a8d15a3a5e44e7eabbec5e9724490b5392c3996c7b22cb1a2640f169b4ad862e5131f73f09b609625ca8dc71f) (k 8 16 0x6aa1acb26689aace346cc31726189eaba4ed31c6a314662e36afa6e324c307d9f0da6cc9c24cda519b24f6987312d3649eabb4d562064f55cafc9cd3658278870346c5c93648b4d2755ca36d86ca6f0346c186d981ac68d93c6dc9c6dd5c69a6e6d1788da96938c326c9ed311b34c9e93aaedb1a6cb1fd3c314c914fab926559b2b969913519bc65a4e6182ad871b226354b946d4b61c9d3323699956e3338c13651318adb1f6cb458fb32c42d86ab24e99ac6e339cbc818fb2e51d69a261377da16d31cd034cd871f))
(br 55
(k 8 18 0x23a5cab298a121b2b3a3f394b5098990b4d85c8e35597b131c6731c647e169b9f913a590981b2d1b10b1cd1326e7ea349c26ca14c51d6595251992569825eb6c24d435ca3e4d95617c364935ca94a926d963352764b4c899226492728d8a28d7226c9142453eae568b9a873d2b49b499b28fae4d108d35511849728fad45cb25a66090944c9b1224da9e2d4c58494fc9b4c89a9f6f16ab79cc39a9e89d2c8487398ccca79362ac8129f3784c0d96182a9a9f272272f0fb44d2f50d4f939cc3651193a5ca326293ccdc6a7)
(br 83
(br 143 (k 6 14 0x7da233118b1d081b4ca34d8f61a66ed8d5740e16040a8d2f636ad9f4756f1aa2797220547577db0c4da3a4cd6f61a9ecb1034cd1198a3adb186b19b713) (br 151 (br 113 (k 5 9 0x3ecdb1871b0b92d521244cb93a2c8d906b19cd33) (k 8 19 0x1fd5c7da2a89b64bd1b31b0ce318b93d8d685a968dc9d3325a5e89746d336c9cca78919bc0c3ed43938b9a78e640d8652d1b42c488da5a9b22366b68eae23757cfa4f4f5fc498e655917671b281a4f430c39ea3244becbe55c1ada35fd6750cbf03090a94c92ac995c9622c56aa1073558d68d8997db652d0794b22d0b09314e3655cd6a5a1622d6352d5393d3c4b98635a4f43186fb1f8b9a4c4de968d9f6d90da30db25ac0d2d27b4c18644d56498865f1ac5722d4b4b8c31ec5722e4e17b50df6a9a972739898a6ec353d0949e064748b49d5f99855a95a626669a0698a9e24e4ea544c81a66c31784b53d1330c7ecb0bd2c4c5848cb3252221a8aa2ca7a4eabb4c9e8a625ae6675ca26db)) (br 167 (k 8 17 0xa325a6c86d36606d315669916cb38c365034b5a689986719976f0d94b5a651a36196d32ad37b780f9f085284d940d2d6993134c8b659c75712d40ccb2d4d9699b671c9c1b2ab81a36399464dd4b49d1b28db6156a5a6e8496b0326245d5ca5abf2765884972159b7034b4cb206969966d19696ad4a323284b65a64dcab7193c938e68185aa946c8811b49981926b925a9169833c0d2710cd31a6a31b24894673619274dd732adc649d1b40ca36d87c32da622a9ca5ad30c369d8c699b661c6c619b6339374b6df03b4832da633abe6d49ef634ce31c64fab83e94752c24b944d6a30c69956339c6658e339c251144db22f206619b646ca9a3727216a5a375721b6f6986728ebe30c7199e6e2375f1866dd2c6d9973725a658da5a9b251b4c9e3f) (k 6 11 0x11b193271b29726293a26db0bd3652e9984b32546c310b27b4b5ed6f4b90b44c6aaa671dec4352c8b93a66cb26ed1965445574b4a64d8d93e511a185598b094c5276589b255f6d3))))
(br 143 (k 8 18 0x9684e8d24aad4a9304b99fc4c5ccc45ec7458a522d5aa5c8fb1eca1b2c8ec2c474b69b9fb0c187394bc2d57a649323d86626d873f89a3b6f10b1ee7e2c53763096cfe2698a3a22285d8ccd44c2da294b99aa17634c5f73f61b8c2e53665c0c569821a2fb446624dd2d24c7b89a3a12aab972b7a7efb12c7b17289c2d2b1129b61a8c2e4890bdf6298f6459362e4c36697b32c58926fb446621264cae4c33ed2d4563ad3) (br 151 (k 6 12 0x425036c893ad4b99490959d2124a9eae727226adcfd034de163752d8ab2c1b2fb2de85cad724ad926682951d355b2b92ad96d31836c852bed1310d628a8d940c1565c97d67ab90944e7e93b2e16c3) (br 47 (br 183 (k 6 11 0xa39697a6cb0c22757719368daac49e56c5a26ada96cb36c649864d996d31b226b2d2f4d94458638d563ed7f1232adc685c4d5b658fb4ddb6172fb32da73f) (br 191 (k 5 12 0x36493071bec4b5c69b9fa36c30e39fa36ab40d2717adb24e8194760c89a8686b8d5b9fb2cd3) (br 199 (k 6 10 0xabac6a5a06c315771a6eab127859c6cb36cd30fb26d4725ae36193738d56246e33ec4da3b5b65909475b642da73f) (br 207 (k 6 12 0x571134dd0385a8e1f6d926d2d71b0c71aaca1a2648d2d71b2c9bb6cd313655a6e4b62624ebda069f9a70b365966d90b1366592b66c7126d4685d5d7b15650d966da173f49dc75f) (k 8 17 0x10b7da869ba263649b9f72d71b0c89936365c6ab2f660d9371b7624696956e342e2651df642db73369badb2c2f4cbd398364f6ebbb6c85b4c199262e4b127e51a96d92266ca2a51cb4bd40d8642c9b0b944eaebd9353667ee35585cb6495a269fa0693c2c4767e27e4316c8b64e1296a4ee365865c252744db62070b24d4332c9b69d7c262fb26d1325ae36189b2864db8d56216a3c4c85a8efb56d96475136d9a612d7193681b0c4fc9b71aac2e5b211356d3d90a733f4950349e162d5094b52771b2c84a4e9ba26db34ebfbf3062166cac4b92d58651885b0c9b2b77b5592d364ab25acb19651e0dc65edb66984b5c65e9b24dd2132616aba968db0c4daf6a5a36ab49d0317249d038592d49dc6cb24e89b6c4db4ebfaf))))) (k 8 14 0x9e9b0398fd1351b8c365c6bbaac71a1638e26359b2cb286d325a7d85ea6db638d56152e336444d43435c6b7ab64f6588951c2a4ab969b2e309e39b2c32cfb46dc646cfb364ae83619a77f2262ac41b0cd30e635b2efe1f10b659b642e26b191313d58616cb04630d1365b8c71a8cdb196d31fcdc0fc4da266cebcad8b52e4c92f47f7f10b898e737658891f689ac441a16d9141658b52a4ab968fb57d416cb8c26d13ada164b498d05c7c7112588b52c61737618a51cc27a6cab6d885bec58c7f3750da62f))))))))))))
(br 87
(br 143
(br 75
(br 113 (k 6 13 0x58a322229520d5223cfb52b0c858b6b5a567dad4b912d464fb618fb21d4ac11278ca4a5a93114ab4a63458294749c9f96b2c931311374582a2a86a16d522244d1596915475f6cd) (br 105 (k 8 18 0x532164b1cd5b3ec7b1413e8259070b2ec529aacb5396717695c15111970b4c90d4444fa7f0b2175b4ac7b6191151e4a176a524df7450a75060a90a4a496067da1ab92829ea729a90b4fe4a949296e97764ca14d525b9a5a8c89b60c4dd8d0b4ac8593695d5c619b49182861aa3054862a2a5252ec4668261a4a6d2460626b6355df727282b4a5a929254fd2988a2a30e0a7dcc449962288c2b0922244952c4b930cbe294b12e4c31986d3649150a4b1d24a6194a30c838590d449262745724e228a925455f6cd) (br 97 (k 7 15 0xb58de9a94b054546ea331111e40c4c888c93365258c65c9d3f40d4519b293991340d11464fb4082aa2c97bed1e86a24829f623e3210282a5247b2447a52fb465130b2327d9ba0be6ca327da0512264951c45547aec408fb4b51e4188f64896dbc8d50dbab12c65da8eaba4e2cf633ed8755cbb42c4e14cbb42c9e42cc610585b550d1ccee24606a7) (k 8 19 0x46493a8a37c148cbed130c69c4b94c89b21c8d44d6a3e93d465f63ee7e1929b4f64a9d16a81a8244d922953d7d84fd15038cc2c2984e27a064595340c8b8c93113d2740c8b9e84f22cd54da9c5a9428e9b2408f942d5f4a4dd668468da811324391a9d23d921f641a05291ba9d4fa248c9f63565a3ee7204aa54b44c87d24c254e8aa5e94ac930486a267db747da1a88b348ca3a969415460ad50a527592659aa4459a2e58232cc11284e8a25b8b5bccb3748f10d6a9ba223454c59266d046e91e5c8d58e99b6b0cb3765b251ba47becda4c42d297c2d15446bf2514edd4b485c64a2a4f4109327e168aa324d9bafb908cb3ec9b099505256587d224be224b14d8dd7dd4c154f697a3cb62c43b94e388c64da0452ca4588e24da3cb90952c49982b55b2bb))))
(br 105
(br 147 (k 8 16 0x8f54c479762754a6ed7c5d91e4ad8354e7e54d2b989bb4127a56a564753dc294516a53987612ba999875122341a693b2232b36cbb9f92923c47aec88a82cb2e5ba256b3aa33319741176b9a9cc398c14a8ac24890288861c1662187056ec64276be0b9b0a32d94cd5182c545c93a9da3a29ac2a7e8ad85414c4a7b06b1ca60a8cbec4aea2cc95230c61ca5254649498692d1461a4bb13692929d252563db0c92464c34952209b68d4314db67b32d2b294dd5ac0c4f8de88a6a49a8e415733ec81a9d4a24288a0a94d351247494c148edccfbbb84199695d04b1a5690bee7f0b) (br 83 (k 8 15 0x474a2a429c9b6a50c94a4b1448a1245215a57d10a56d7d4a22477465bb0d27698a3a3b8bb1ba8ccec9db0e1b1523a2a6622247d9b65da94dd17654cc68a2cf3b12f4d6d26c86e51d4d434ce2a4553196c145d8bb5291e1525da25310891fd76a5a289d23e2a51643112625c8813244ea94995d89788aa523499659152ed37030bb0a11c6324a483390e7212324f0ada2d4c9ec0d4a2d290ab77b13c14a732c4a9a2d4c41c0d130b) (br 163 (k 6 12 0x141295310cba297298a77052b6989ba52a0b194852529e61a4b150aec65612b68a506428ac443d8cb52a7e29e8f2394d4fcef0b) (br 171 (k 6 11 0x1331b70d44440972fb14a3ed1290c2ca2a524fd454ce0a8c93f374898693f8589d7d9dc82a22858b97d8dd21a893b91c56cdb42cfb9f8cd448fb6e9054466257) (br 59 (k 8 17 0x12b4ed834cc22592619726c98a26d766f20699826c7628b24993567e4cd032b87dcfd3340d6307efc36e1a4ee229f222a6a2ac9a075f21690894a0ac3504fb2642548d245864c92efa27681a167dcfd4d4c5156485da1695b0c994a6224cc993edb77722a82a6a6da22c9af61f688cfcde3ecdb62d9360d2b2babe819295843fa3281df44ca827db24db1419fa2b11bbedc276c1cfd514ce0a2773f5a61a8a8db88a0627e81a2a6edf442cfb9fa628ab241da6641a865d93685c44dbbbe9c2233f5ee765ed3336e9e98a06b19210994a8fe8ca077d22a81a167db24819f6db0dd86a5311bbe5c274c52ee764151940f66c1862ced832b888a0660caf3fdf90d36d114f9113ed0364ebe17240df486a428ca628a912c91ba41c445db6eef87) (k 6 12 0xaea673b53d4528a90c4486c651522afb29e126589cca92ec98e068a5154f536ba267454c6a28ac144a64aa093303))))))
(br 125
(br 83 (k 7 14 0x3793abd03f8cc4d9bd926ca048729429592990c94eaa6a291347a52589b25a972db226859054751542ec224f134751542f0a1fd354549389f0b9e8338fe4a4de3b10c529cc998e6b1a167b051529922713c52a2c93a52db8cb2c59da340ade24eb1d9e52204bb58c73a991ec3) (br 147 (k 8 16 0x2f499294c913faea8a4fc7722e9b290b1cfd57909123d94b3518a9498630cb9304bd71be46598a3d8a160c747c8f7251614a4b96c9825b4b964929584b5274bd1b2b96d864b04dd081306c2a54c59632465ca45ad639fa568f61c1427ea7ac292d15494e5314b69a51505af8b8ae4909ba98a5b459a97b5c55166c30e8aa4d9cb3916bd93e4174f6f29f7329a98dac65d8e53130cb5bd1e9d88eaeccb5c93a30c61a76a5264f94742951d60b6dc71528a1b6f93068232cc3304c53e63a5167653d634ee5319) (k 8 18 0x4650523282dbca2a335148492a7a95c546d9c65d89d52ccc2ed4f828cb2ee273f0810dec92c46ea7d875d90521729495214b51546567618c96d9dcadaee90832d029aad652a7cc91768b04eaddeca29528aa5b77b19295dc6dc14a9c54a2a169dc4e7e4d5531b2629c65dc645d9c65cc1666186829538a90b4ee273f46432cc538cbb8cccf4e484a7aef632ee94a1689cfc9322a314e32ee3333cb9210adcd551525394ec7d6162a828c98c953631538aa333322b3fb3a1c6d852b2cdb408834e97230ccd294db7189ab6c6da8a5c93acb0fe71b0cae1356b4fcdb32cc30db4e97236dc6870b8cb30c65986334a5719b687138cb30c4097236dc6871b86d94a134db4fcaf4515a4dae482921416168cb8c8e204b9274a29721bc833649d52b2c5ca8a26e26db1b6e33388319252d14db1926da74989b636e8a66b8cef57)))
(br 65
(k 7 15 0x42d7a42d33629ab192d52d10f0510ea989dab695b2e85a1e7e414c920a8695243ccece1ed0bb78875155b42c8bab86e9928cc4439a5247c151320a64c2e4e03b93852ad6318ec7799cec4b42d4ec340c6494a27d7b21696a1b3f21a82ccd0326a62d9d0e14582a1686a1eae3744f8814493a3fc1422d4a4fc6482c544953a4f8c9628ff0320a64c2e4ecb)
(br 175
(br 83 (k 7 15 0x98aee9ca2a2954544edeab86ac15134551106382a268aa764e435394555749c8ec9364435926cae42960a8ca26bd11914d3d44cf614cfe295165acb54d831c647f22c409aa4ccf45326c8e11e6a9ec9910b8ca5a82a046661c98a275721a88ad73337b2c4e972264a51023e8fe52932449bc476482a8fac932cc136499295426eaec868471bea62350d3bace435bac3) (k 8 18 0x10d44c44d96718978b2276b26d0b4ac08ecbb186e5d9c653c3328ef66da560af4f30c2e69f8158d4581d1c516065a8cb504b51b733ab99c226bb2646eb0ec6132db8191322d6b4cca2b6ce31926eb0eae3748b38c81e4cb19b6819ef0e771964442668f225b661b2464d0486cb519276619c68d0bb4edb6a113a5d986dd1b681986333b84edb6772d4cb33ddc585454344ecb9515b6277055d99e66a38609dc6728abb32cc333607670812742c47f4db55926c931294dd5e881608f92c51540d7235488ace6d94f26626c91826c993414b464c64669b63b9724e91ea10774e9722f4c947b75761b6415924f91252d342d4c952ddc40972c120a89cc44785714a4f8cd3add6588585da16472188591eee515530b8f68f1dc5db5426592a0a328161861a828ecb5192d5c727))
(br 185
(k 8 19 0x49c8284951386a2465355924a50d6e9dc49e1649d163da3c3da9c354de2d98261843916338fe29912a723c9b14e1fc9b1dc6324e8e0786324f7e2e48f55c7729eee0da8f1dd0e4709d14c992254e274a522cee304f94d9bc3b8f93053621d1e5b6488f2e43b94e47a4e4b626c930440a3aa093e52b354219c4e913416528697230cbd0f9dc498668f20a8aa9dbabb143235195391e4d88994581b24d9354b92f4ee14582a2b5711298a8b0311f3f23840cee43b04bb5bc3e21c819dc5160a8ca2a4c52981a9cde11544cef574fc9fa3cb6db12751d0d9692d5a8b52863235437af4b530e0ae3)
(br 55
(br 205 (k 7 13 0x4450314ecbaceaba62618f940d114c4c3a08c35a6fac910d40e82b50c15a531a290b4c6728a85d986a765d5799a064564f1920643503539034fceedbb2e9390dabcb42ec5793a1a514b9434ee17abb1725a97adb5396749e2643596dd) (br 225 (k 7 15 0xf930481a1a888929f28aa0655d4721f5ebb21acb30ed2c90cb19661c0d0d44682b512751e068e894d5ca749e2653d135161b2d29e2d76d5ec6dcd54342eaedb8871df2e286a6aa669eaedb30e4e71a8e26d93364c13542e4674daae43844c9d13514ee4554edb30ca3b8c5ed0343915ab9575bce340cae4354ecbc3c1417286a26bb4ac8b28c5d91a44b6cee2f86490a6197abb36d4e61d96dd) (br 195 (k 7 16 0x4351140cf930488a1a2867714c9b21acb36cc3b4b24436827ca2281a26b513189a52819414a61b2d09b6497a609aa0712e51393a6d5721c5d9dc6ca526a96a5c97aa76d986514a2dbca2973331731540d9623446a1d4742d4371c142d69da86bb42cdb5392a2553628e89284c5255c64753b5bce343498d159719086972bb21ac33b9452f44394a5eaecc353895c3596dd) (k 8 17 0x14360d6b176518f6b59964d9b6d1dbcb7a27930bb4ce9e98c0c9da0a7ca0689deca9af667cee898ce439054550d42d1321662a1c43a26472268699c86a2644ea643746a76582bb2c5328a6a9dca76189fc14f94451522331152a1c4db75702ee8aa730c57a9edc5ad0ba786db2c5f26e3a9890524298cb6279709d649b2464dd5e86eca58213a3b94f0544d7242d1d4448ac65131932d13baea8255e67051924394a5eb75766ad3b42d2b6191971c9c85a569dad6cbb0651461a573144eae465054b64e54d4f50c3159693e0c5d569a792998dae0747))))
(br 195 (br 25 (k 7 11 0x304478cb239364c4c11ee82c916964a34aea060f71143503a0ad422b354752989a064bd2986cb46d85da9c4d32d92324b6328f94452740d6a13ad52b4d9324b530543190b9649aa22a52de4c914a4fd35b62ed8630cb97189b1950b2ece3658cb14c9b27c71cfc4cd0b658bb4de4c3b9ecb705) (br 15 (k 8 14 0x55c1fd0b364c52ed961de26479c68725a4c4c3ab86193685ad6770ef7bb1d1c55d966d963719471dd361dc9b38e6657186176619dccb38c9b1382e295153e50b44c8f38d0e4c5153e50b44c9b38caf2728a868c313626d96c911a5b1963217719509195a8f94c51d4549796a98c4d0d968285830d46460c0d111445aa5a2e59250be531a08c94c4659864699236c546499661be429d965e986a521a94972c182894a1a5c9dc30d766d9168f186a721a47b2dba47) (br 5 (k 7 12 0x4450d40cf93044bd2989a0686cb419653c450d40e82b518238c60b2d1a32ca231499a4eb52d8ca13acb36cd92ecc150c642750b2245391d961f298b2daa5e8a3b2cb92f5c60f64f9266529d7619711294a761c14869724e8775d8949dd6f435862ecdb4794e20b4543596dd) (br 35 (k 8 16 0xdb276a1b8c47972a290b26e1a3147726c86b2e32c90cb364bb30632a111149d03304f98cad4949c68e8c98aa8a2356b594c92d5294be26324d54a61b2d14296a3a326168ca064652d324a140d8242d11464a22d52d172c9285f298d042e62a44982989434ed635ed92354b9305424cd035a8b5a2695b6cc312b43a16dfb4e40e8e4fb2cb5ac6b38cea3b8f26454894c4c1256bdb244d9c65b0e38a9b64494a60a8452ad426c8f6d98616cd3a2c9b18c9f659c793e5829a564ad9671a1c93ac7bf2d685b4e571576d9c74727f5e32cd52f4c1196619c6b50b98aa6260912651826aa8423d16319464db26ee2ec5c976e39fc145d911475130d993aaf059484faed2b36e1a2eca743482a3c618eec2c4e8a1dca72b5721770d23d96dd) (k 7 19 0x6da329793e95916570ae97b8c530ae4fa6c15e7e4c513abac7470b96d97661b7e30e5e2ecdb30e8e4f9dc1863dcbceedf87b3393f670b0a56329fd354649542c99b64bb314b90cda2a259642cdb192bb4acee1122a98acb2ed1e3150b4645d9870571a1ca29c66ea3296a2a1ed434aca29aa5cb2c5328e5da7e8f26e0a4a494ad6a3c152d899053261727))))) (k 7 13 0x1865acfc82a326e9865ad8c324a13744e4f89b16ae32b8994ccb53390d42c50b8d0f570505baa6a62cb10e4faec65b0e0a8a9192048f233291928cd14e3888db2ecad1965d9ab055ac6eb0cb50c382b252d89a1727)))))))))
(br 159
(br 81 (k 0 0 0x0) (br 147 (br 113 (k 7 17 0x92a729ea6b0926a89a9a5ec84f94a49e85ec86aa556bf0b14953612aea8a9ca9e9aa528e9f298a4b414542729ea6ac32d4b914a4cb34c584a627ca4a1329ac2e426d87ca6ac30d96099aa536e2afb09a9aa7cb0cdb8aa3b2d) (br 148 (k 6 13 0x66cb496d1686a4c452120aaea9ea4c54f940d0b0bb1967f2d6a5ae6a1a9298a76d90ae65d6f3fa44b0aa2a4c862a26c389724a9636595dc7a934f2fa29f7d65cf616fb) (br 133 (k 7 14 0x2934f22216b5f69992a28aaa72909f28edbcb958545a085ab4cc382cac58e4253d922d69630cc982c4c31586699962c43d1fd2f4785f44d492b905484ca32cd3314e6534c93e5054553a3e4c9264b12f5724e5493e5152aaa4a5721b791353d49192b8a0aaccf4f94d68afb) (k 8 19 0x34c495051fe26818afa0b451fe22849133e4fb5050990aec96823d86b537413ab5376de21b2cd32ee228e85bcb915eaaa5ad6120a1d355d496df097d87d8969d8b33d9066d9a62131350d776f2dea7a578382b641a658a3c9d514c920622988a2c465a7c9f6818fb84a3ac50b584a0a8894b30c9b0cba97255e59282aec17647c392bafb6e2636495c4430e26c540d974702c543a6ab29abed4b14d7da97612e461c161281cf42459230c9151d6224481448c551c892d892d4cd51aa195d832ede8f354fe18658a222ecd320cc530d036154c47562b91a6d56c93a2972530cd314988a6a8eb745869a9abee4315)))) (k 8 17 0x2cc57166bb4cca0b8c90a0a71a52fb0cb3fa8659a162b9762ee66505c6365294f509415f615262b36559f6bb17657196829f7331f6e3b3871d0c85cac85a1292bed7311347529435155da663edc767c39dc6596644d734a5f622684a1acb2ccfb3f8ae28b2b44cfb85a662cc57152629a6bb1f682ccece21684b2cb312185a6296a4a82beeee871c6598c64f84720c82cac82b8c90bec2cd064fd9c3edc65d9664f97cce21684b2d132cc90bec99d9d0e44d0b11385b0c71e8d414253312b85a5a89becef5722a589b22c5093ed1322757ad8fb2ccd32b91555d4524a3e986a0a127d9c4d318d763ed2b19ab68c989e5c848f94f505565297dddc598fb4acee23e1e16972966d90b216b336e56b3ab6485254350b65886a4add3245adcd69425058990b44d05719a747)))
(br 163
(br 147
(br 132 (k 6 15 0xc336cbb31411a6c93a56b54b9314bd599554f4bd528aab54b92f69ab528444d762f4bb6dc144554da18a629b433b91e267152953126e56d3) (br 129 (k 6 14 0x27d0d5f53d2b26614e4e98acb26cbb2ff6bb98376e6c3942af9a6bb131199a660b2cdba78b3304dd4c68695c6432cbb2f4d3304c982a230b) (br 133 (k 7 12 0x15948490d34a54f5354444ce2a32cc3ae72bbb913444a7a5689be46a93a5cc54c1afb245994e5859271a7b4b16a64a42335f260d04609b2534b34ad4112ea0cf59614f135dc1429c27c7aa668c89534ee29a7763d534bd9622497087349414a8975368a8f32e56d3) (br 130 (k 7 13 0x48ad7432875d4ad3353c5a8b52f2b5a823056acbb983fa9d411b6bda64b5bf86caaeb9d443797c6a9b6a14ee860b6ebb5eafb2c5ab4c69b6e9e3651595c6432cd3a1a622cc8f95a9f1114e22a98d4c29f0ea7ae72f3559607bc9ac75f16ca99f2976d82ccda6c8fea728a995d96313) (k 8 13 0x17b4ec6a93a315c7731c79718a315c669e2c629b77f0a14cd7669b16b59b74f4ac98a9257f162a681262a6a757f5bca6a5b29a18bb14265e1d5fa7850a3c58d4cb0a7469e2c699ba2f9976f958974c4f91864d9762959662c64a171c444a65a69a96af861caca73762d9199592299d3df315121c2a9a4a55f6092b29b6153c2eec2a7a575f15f6597773648bfdcc63d4e4cd852b24254e5288ad6962aab5cc4f913b850c9a2df4324b5a2db42ecdb53986a7c548a9f3252b2889f2609428ad7632129455322648952b2cb12bedb0b136e4a36e9ebb11e11f4b3d94b63d7695b0dbb13)))))
(br 105 (k 6 13 0x82a068aa4a6ddcda30bdb4681dce166dd3c8aac64254e63d7b22abdd3e175b0d9316122debd8d30953d454861682a072b2b74322a9086354d2b8ca6282a06cb) (br 165 (k 5 9 0x10930d0b4c486909929094a5634c632b321a81b2c3161298a8b2b23298a0ae3) (br 85 (k 6 11 0x10336c55d872b56d4308ca0aa09dd2b8583fa67154a6063349d5161acb14f496c65a8994956f5d9869c8c32d6ae84c4c8ca0a98a26e3) (k 8 19 0x113456c684a6681b6dab1b6618777b1b25398a71b2c65926599c70b089a9c77b18b350d1338cc336d0b0f62586e47886cbb7909818bb32eae5bd6340c326c6b7aaecb6ac40d6640d0d65ded5b18649cac8aa1281b6c8e16f8ca5a50a0a470fdcc5990b37685c4c8aa4343216619963f885d04c33b866a2ab3b2d1338d0f73b18b332c61a2695a127717eae29ecb50ce39996c50d7621a82a2a84aec5ed778755d0316cb7884a2abb64f0eabe2d6616fb9a06b350e16415570a7b9dbca9ccd03658a2b0e848bf6f958cb30eabaee2671864a0abb1216496a82c2d13206abcace3e19bc176c333545868f9335318a861aab15484cd2574585a0a119416c75d494c32169aa0b452ba6196b5716aae98739898bb414cd849154260697)))))
(br 167
(br 147
(br 105 (k 7 12 0x2ae4896a9498f99be4374d98cc149e94a44a630940c94a0a3eca752925448999225a84e8f17c958912d53efb20a2fa9df30b0811c4a14c702cc8a14c4c2415318485393ecb2ec47972fb24a97c2db2302ccaec9325247aa65cb64b64accb2e38f5266715) (br 165 (k 7 16 0x4ac4c652a29c71147494a8afb1b29986aa8aa724d338c93188c140b16e9f28c8de64ca576498c1538d92d6a271c4c4f56698c2440a628286238c659c6611c709306ae29ccb24ce3488fb32cc338e6613c3b1dd2b2cc949aa9f2e5b31511a8ea4a50a0a32464b0cd538ccd7c83656a469932947505608c9414d94ce2b0b) (br 125 (k 8 18 0x252315c65c865ca4e32e4b62e4e332d224e8e3ab89f10271b0cb16c88eaeccb99c54b50cb334a15295d4f44699650c758255c5cabaa499729a6a6a1824fb2cbd2a2c33260a1c65ccd52b275334f62a145a091a5ab14a11724eb24bd172cd7cc2c2baaa95aa2b0489149c2acd932baa1a8add326a4a869ca8b4d9494d9a85991230c93235822c5bb2996830cb1629b7297c9354b54326aa1b65578ac4c262e35453d455332659a365765a97a2c250adea5659312e4e36d98b090b7deca54cd8f4af2630cdb7c96198a2b19) (br 55 (k 7 14 0x324afaab334a4d93044f477bda06222b9ca5154584547fb9a2ed62d8d99592910c5b57d514f5b61aa60c14cd32616b3166859031cd4ec311140c60c2cb344d920f9a894313474296524ec451540dbabb11144e5a4256ae3) (br 45 (k 8 19 0x71a66db26c999c6cb2ec719672b2830b12910c8117c37652d394a8a972a9e5d0b658c95d894902a2a16cb61889cb5092d5c79b10b2ed9623936479c64ad6632e5da16cb4ac5da6c8f38f37d70be5445caa79b2972e99941858c95d8cb14cbb6192b59850cb4b571f0c94a664a53371a7a8e92d555198a88cca51538e2684941454c985ebc8aa16999134545ddf5a76653a42ea6414b55c9334f4a6c2e8a4b4b571d7c5999644d095d915859c773) (k 8 17 0xbd94eb314ecb1922ce830b19250aece310b659861fc8d22d6611e4b1764d8fc5730c935384b30cdb24c2e13a47b7485a2a99b248d284ee44c8aa16b318a85b2c4e2cd3318a44666cb0b330d6b0b1b23e50344666db0b96e94ebb19846cb4b5718d919646c1453977191b248a66a122a44666c9133b0a8a5cb74175f1662cdb64d8dd3257695905326161c6db2a6dda86bdb1f2b1664d9c70b138e340d3354d2bc9853acc5ed4554d66b1c2d2b4cc9e90344666db192a0a5a8c88650aece3af8e35acb5aec5a9930be18e363c9b26671b6c325a34cd0ea9942bb42c5da1657217a7061ccce3bd93d38db61937b4151358d33858e395933457275fd791329c6c91199a529eb6c44d9250b0ebb25a4256ae3cd8b3059be5156496a50c2c9b16a96b8c4c51564aeee647))))))
(br 83 (k 8 14 0x23285d5d6340c8ca5a2360a465154150364854c35036e819acccb36d6b4b1666d92d414dd2d4675f216498e6294872147f458b57190d2e51d2f513425036d91c649ba36d732f70bab8c3b2c4b2ed0b36c85e6e66465092ed0d2af0b216abdecdba5967819bc819724e99221ca1c341fe2a8ebe48ac0d762ec562f65eea6bbad8bb40c2ba596718d5368ca9decbdd2c9607f4ce0b151024cc25036590d4750940db62b66323286a4b7b22ba340e16d3) (br 67 (k 7 16 0x10d425875dc56e267d9c6829194a6168689ac2ea242d1d4368a156cb172b320ae38a8ad8ae45b2e13570adaac6f65b367190b38df73302756d967191e42ee6238a0b8c7732c8f558cb38d33b3d8c6596637ae7030bb5eee685ab64ccbb2ae8ad6d9617785b7eadb2e56238a64650942df6d3) (br 59 (k 7 14 0x3ee970b1fc10260aad5f658db7dccc42e57031f62b8ab66cfb3f855b2d2b156fb22d4b1f6b3858ab3ed763ecdb43667570572ed0ba58cb3ed0d998599774b42d334ad1310b659b65db2689aac4cd3a55beeae81e5c94b0644cab3ed7622cbb1f6b385a6632c6d8c73315c7f167831f6bbbbe1c32cfb60cab36d032bac64550940d76465433ee6767) (br 171 (k 7 19 0x22e1a84acc1bab39db06999bc2249118c86a2d674b14c2ce965f13e6daac2d9566dcac82a1ae332632d5713232fb30e1bd4b16d666985cacd2b7d913434fb7199c1fc6f6594b2f9f62acfb718fb38cce170b3a5a56216cb2d9b6899c638df60de2dacc5f3ece3339a6270ab6594b4acbe216ab52dc636df63ec634ace3338dc1fc5b0eccda16b1ab622e9657599b6698b97d90544d0d3edc647) (k 4 6 0x64c425777b38cc59f671ccd03))))))
(br 171
(br 151 (br 137 (k 7 15 0x29c970bb3ba167190b38f2eb38c5465512a3055249dcb54553933871065646f415862adbb951394352dca8aaa0a6ea333925c9ccb70eb5085ce51549e0a49d156e95b54c94ab73b5365a8cd7485aa23654982a629693949e328ebec6295d8c8cb2c4d924e0b09) (k 8 16 0xbb22cdb10e1b92e9390b4c53330c2760a5590b4bc24ee4653114b092d4c30ab52ceea9a4f332f89ec354e27a98c250db3b2c5d9b62df054851527a8a98b094343b8f953c2d97730b6279b63192e2ec5709d7b18c7f2face1a7093e50b539075b21a10db994eb52e73d466164661223252c26b6b3accae8cbc2c7f61847212ae95c23a5d9630d09598c332cb3b390919cd32d4c32f884c2cef2b02d692adca5214ad19859193e52d8a9453361a1a359e3285a573b4c5454360ae30a9cccc34f55b0f92ce4e8ea629d12721d8662b8cab8c9490b363d45aaa76adc852b24f052b3198594d4c44e972a2934a99565ce044e8d9274b1a9a8a55a9612fb)) (k 8 17 0x16698d05592ba2cd5d4c682a99319a93d2a7494c69b094b413a6aa94b3536131d02369a4ca6ae3196b97dc552912b968e3274b97d8bdaec8313ab35fc2d58662b8ca28acabea0b0dc6fb4ae324663af922a2de69b2ece266cbbf8cb418bb22c275556ea2acbb98cb5cd364651532e625dc6eaaa52e1531424aca7694aa71522a94a67af12e69ae641dbe86454c91925e9769d5148aae5f646461c5657051724c5438a98a1ba98a2aa8d4db2159a2a7319718dd196a5ad436ef2a70975d9af2d95365a96c310663f16a9b0621d7f27d83b9d756b94c4c5a9921a6af8d3bfae6cbcf5962aab571961514e32729ea6a82a2aa2d5442515485c7497d8cb1c6a55556b1f65aa0a4f20a30df6879587ca53452ab3989c2ca489d1769b129539dc999a683a18d7a534359861abab5ca55142e26266b7a75539591919a97285c711))
(br 175
(br 147 (br 113 (k 7 14 0x65a625997a628c57ca2a9c8c32ecc584a27190f9928d936cc58c8b1314c1335338ea6a4c4bb364b936cc58498d13246a6ad91b7338abec32e225994260a328e9f22262b2d0f98ca7a7da7209159a9a7cc94a58594d29612b5) (br 137 (k 6 12 0x17745615535245d962314a724cb12426cb4e65aed1e52d3a4c5214257351135525b3792924d45bc68fe909b3150c91f2a6c1511a2a570b) (br 125 (k 8 16 0x32e7aaac2ca6c2531464aaae6c0c54294f985845d3531848bb364c38c86cd862a1f30b1766c9871919ab7c576a22ab32667722f4e29a98c2519457323e509415194571623b0b29b0946515bea3c2cd31374b09131547994a88b3294f985a664ce2a4244dada56ae6d7ac295c2d15b7a74475053e4c18593184858e449f8aae44f5514ce328e8b8dcc4dbe5776154d1f29098252cf56114b4910559a42c2d561745) (k 8 17 0x131262a6c242a2bb36e32f932232457274c144c551122a2ed1d45531828b515364e4ac91925abe515474bc986a0983050ae91ac9929f28aa3aa0d261620b0b466064151522b1140ece2830b40d112e68ea06a2a23254c6feb3176465314154e62919131b09730940e7a27b05446de4448898281a4b679991d0a53060aa6905bfa125063b3d0b364a82c29a6a6c9616cb0be419962dec5334b7b4c1fc894f54d8598acb177859912262a9e8d34cca7b518a6999a42d979947869a3cdbc584f54d859628f456fa2c4c542ea616f88a1681b4c52adebeb2c84b6d154e8b124c994e4b52ccdb32d72197331270b10585b64b1119c8c55ab2b)))) (k 8 19 0x38d431c65da174b216c18fe95b477b22b031c7332129ca4220c8f1c677999a681d9c2ed97598b33b91e42cbb0d384a16d965909474849f286a2b4b2ded35ed0395a2619659b64b122aa1aec9325689c2f0eb3a5c988adccce3868ac9c70d8a90d5151d829217d85dd6d314542eeb6b4a6321848addecb38592d455638990b62c99d0c4c6328ebec6c9966db8c45509b7ac713c38455b74b064dbdf6bb34c8eccd631f28998c7742c7d9068b10ba5976b1acda32866da26d1898d2d6359e1f8e5bcd323265ae6719f27db6c464e3a5976b1acc1a65dc24f942eb68289d2e5f77bbb93b09c90acc849f6db1f685a12435156dd2c84916a59b6bb10547509a99096dccc425054351da9909434fb6db4f2e484454e24e99290ccc7d9f24c62a82b4ecea7))
(br 179
(br 151 (k 8 17 0x2a3270d39dccd2b23aa8a6214e4795159c664e95a8b0513b8ca5623b5d4ce0b150a794a7a71871ceccd2b66ec76662772938ccd476422673b3362aa2c345482c2acdbd3999cecc3544ac97fb0aa32748632fb0dd3edb2119bdbecc336905435195a86c9f76f56ed2545352a2b29c6a90b9beede53b168a2d4aaa32a7496c6098a0b5da2aa6a4a863ed5d5569a8cca46590555702a4d44e39398d364bb575251b3278ac4c7da0a454a891a5498afb50462a2b19b793d4650d29aa89b22db27150bbbdc85a611e5ccf47da83510bb829a71593853b4d8732d052eea2ab65cbed4199c2486a1262869c9462c2482a12914ce2b03) (br 183 (k 7 15 0x6dc14d31135d97b1923afb1f694a428e88cb65292ed516860a20b8589a06b3282649a68ea068995144d1d7d9514455544e0b4d0bb2cce38ca42414a1324a6bed214662681b045991eaaa566592923e222c4bb3142b976a1b662650d4d47521495f644606dd13b4ad3d4ce322a299a571981a225352b4d549899193edc6f92569ea6a28695a270555471bec58b75196c99138ccb4899146555998dd4664315) (br 199 (k 8 17 0x12efb26c4a5150f915c58b547acc465097d93647b4c414fb44db2628dd44cfb3e50540caec651d4865220b1d494b53ed2140d099e86db64914862aa70db4ae0a6e8b92752962df7832267da7a61aa24648cc15132325cbedb226afb474c3425199093d1f3194850344e8abb05d9a6a594d8b538c340d062ec8334d365149ec1555425036591d22281d14b93568623a8ca932962df73326a7ca5290a3a37a44b22f9455091866d98b1144e32658a69f68cc25293e48cc4d6ae3) (br 223 (k 8 18 0x226d9315154f4b08d52e6a24651d486524652540d214267a172d9245218aa9c44d2140e524ed8d8aaec4f60a95951cd9a6525f6a0e0c52d4134d876598752e564a5457dccc26b157d9f2888c1455778ca2644d6ae322289898a8711474f93ec59a864d9f27dc6453c4d036aca09f78323281aee5237a4a72265912d90fb6c926c196c5daf2929ab21196918a9451aaa522b55243299e9054ad4328afb9988a92e50c6446626b53edc7af) (br 215 (k 8 16 0x64d2b44d21515330bb38ef28aa6669d4da30fb949c68aa7b9b296cdb473b1f688a82829a78326636533585297d86ca664a512c8996fb8aaaa4f5154ce124f49ec6529454cea77338293316665ae32938e2281ddc5e515a9a26d9b0695a669d9834cd2b44df638d2b54c8ae6e9629cfb21281aec99a528ab2c4c6127ca2a88b8eee3f2262ff193eca6a92a9c4e5229a9aaa7293171a22681ca70620684acc8323cfb4ae7a1967db645b244aac862a2569ec1541464fb9991920cfb71a1c2e5296c9294e83e63290a2688a07295386a99a69ca52644c90a9a8ea0a81ca5762228eca58a514d51aa8eb070540d099e8c8912d91766ac84918a8d95250320a7de0c5ca8b3b1064dd4e6611a50c644ee32fb2d5c66f) (br 79 (k 4 7 0xfb2ccd318d5ee128ca26bb22783) (br 187 (k 6 12 0x24ce364d8b60d4340c83106c19265d9c79b0e388976444e38a97d849f34b14e22aa760d332ed364791140d9695b4c505b250702455339d915a4996fb) (k 8 17 0x1b2b32ec9b336c1b8c1588649976719154148aa63091c7111d89b1ecdb0989e224e35997d4a606a72d65da76d5886507065ad3b06e664f533bd94560d334a512719dc2e4d51cd4e1cf565ad3b5d96b9991cd591e22c94a7b3b5ed635396344d3b5da664649dbedc6c1a1c598d9605491f63b90359a266f4ed764648ca2a9dbecb57186f3ed4b2973b99905504ce96aa4bef06273064b88e218d5538fb5d9863664bc64b57185257661bed2b44c8f20c53b2ce3438fc4a482cf51560cb5b07331f289b8ca29b29991f7a3658b4cca4a07b372d9b20a699f783c8894a9d3360c465f67ca2289b8d121b6a74acc3306b338d6a4ed6b66c9db0265a92fb1669599671b069719695b4d0e57))))))))
(br 147
(br 151
(k 8 15 0x98a2b4b54c9e919516aa98c150342c4f4f98ca128198d365218a890a12b3089599a7252c73d8591527a98c14f940c59c2d4f73185267774c632294b32834d4c6121294c71a6ca67054862a81d0c2eeb7d545deab735b4bbae7612c25ccef49129496773d85a3a296a0aaaa8933aeca47ca6259a74a5a668f8c85d94a9d0b3b7a968f15ab94c612fb06d996b9ad4c31ba82a335d2e22936faaabab9bee5214dc5b36a19b36f0b368ede45e0c6597753176cdd8ea24d4913662a112929f256bed053256385c4c4ed66989f224292d2d5524a7cbed3d286168aa26e3)
(br 183
(br 153 (k 6 9 0x1769b23c419a6a708730d0669b2c41aaa5ab8c5ea926ca76374cb38f1e2c4cb38c9e5051950d2928355525b650656fb) (br 161 (k 8 18 0x1765e9aa618dea74ac5db2d133ece31a634d87504e3888b5326428e94161df63653d82a0620e274d306a98539be9a1bdb3239536cd2e138aed3ebc8c8bb545298294d898c54a606b30e38ca8aa6a4225a3e95b2925282d362681b0429b550d36dad74184852ad6beb65514a53b4b60a0c3aaad6d92ecc54a48ca94e388a07772828e89d194c3ca6227d830f0aa6b5f29314d989a06dd1c63628492387322c09a4954671a2538d3f8a993e731b7632228cb4db22528ebed115cc8ea22dd4664315) (k 8 18 0xaaa9aa4c4c96a7aa0a32e321689dcc2c2c2ae690a3a85ca4e3a49192331d4a5059e90b485194767241682fb13e27c5ab6df6d309f6988ca4aa48deb31677f11959e5c832128aa6c41566a7b98acc6484d25257d97b36ca52edc73b082cf539505f62fe92bee764d6276b1615cd7fac8a0d868aa4aa2456ba2f64d10326d45495772e204d538d4a35466cfbacaa26a88f970875990bbb9f28aa3ca0a7a9da8adfdfed72b12d515398c8aaae6928dda2e14f9232aee852d4554d2e73525a64d26261630b3145dd9317a16698b347b6490c56562267cad44468a9da73194b5c753)))
(br 191
(br 161 (k 7 14 0x20a89d351d5042e5198a9152e6a29edf4446a299a7b4514d4c53384a328aa0689b542c78528b495c62290a7a8e890aaaaca92fb8a98f61cc1dad755e4bac8571898545416cb1a5aa67852777b8291981ca47da82306321b6fb8a8b69432d46622e3) (br 153 (k 5 9 0x18713182a9288d2cd308eca5456d894b6f1e69c3f63ca4a9b63bdbec466128a8fbb1a22e32d72b) (k 8 18 0xa71fd31262a2c44539225ac248ca2a8496ae3149545354c62a8c91538ca4a3a9ae3e96fb115415f7830b5a587193749495417d8b59e9970b40c9aa9a4d490cc696a2c4c898242fb5db2f2929e9618f69e97133ed097183066b4b3250529741858425c74b40e7b7b29628b192d5c6c1859ca56138d4562d837d94b4961681ddc4c5259aa3a42d03a489ad75259e90ba09410e35f5713066aaca8a1c6fb94e3c20c7744e169f1967d9153edc64949f44cfb85e9c82a17771664b906479c65387ebbb1e3b8fb4fe0e977321692a8a17684a073d29d311fd0b6591925331515f653485d2d4589dac8aa7a57575a88a2e0d4115ec24c46ad0496afb3d516d6282a2daee72b2122ab0b45509445964151542632929194b4929f2968f98cad5c622a92a32d923282ad521233457d9615cd5130ecbdae573b)))
(br 223 (k 8 17 0x10b4cc8c92f632674b0b0ae299c451d948aaaa7298ca7a4462a84a07431098c91147515969095a8b585b8c4c571a989cd4eba42ce34b68aa4a9a54d9715da7a5929a1c4ca4894a9aa0d8577a5a669d94d1b6bdd0c5ddb74b2269ed26c6fb13d45561556969997761e7660ce34cd0ba9cac4154e52e663fa162a2196a72ee5299c444cd4d82c74a2ac24cca7949aa4a6a7192a64ce0b151aac5a9669a32a9c24232a71fe529ea6703a1829d83a9c5452c6f20d4ec195d5dca50b898a6a169d9354ed0b40d8454549b1ad6a18cb36cb353b0650d765456b52e1655667291268590e53a66b97d9094a4f944c949f29ea2a84a27192272d276a5935aa88b13cb336ec68ca16fb7193b54d4b1333b90ecbdae578f) (br 199 (br 113 (k 7 14 0x9ac25214a4f915d58696b9ac7131665092e9895d5b5254f5f24f62a476124ad6389c641866d98a66a3497286228ea2a286265acb4235334ee9a9a8669669498a8d4d42969a9ab0cf98a85cd2b52f1a9da4299c563a276f9475298c87ccd53b4ae16fb) (br 137 (k 6 12 0x54c286a4bed87b1ad6292bbb98cb14ebba58a69662f9f2a7a9ca41b6d92332153b06142d9534a6c857658d6b5cd2b3fc54a9a8aa4ac62d6964e5f70b) (k 8 15 0x16329d775ed6b4ec4154f4b20c69911a5ccc7f42c40d0926c84cc5495db06498f93250534d2526e1642c8aa134b0a16a93b3b58c54d3182a0634e16cb53dccb08dd5f6529d929a994d2f33d4a5338e9532eca28cb510cb53b56c197729119a2cce221fd331b248a66a9c162a0d353b5729314932ed254f53381898a2a99b545aa745aae4a88918ab075384d0c455263228caaaa195350ef2c1af7590d347882b4f2e3bdae662cd15266a9c142ef55586a622b55b588f1dee6d385cac8498a52e168ca2a22b4d4753a1218aa16a5a3295d851e99853c548aab3512570b4cd724cd5d1776ed73a4a762ed49a194399c549d88d539332ed96547231917d4769234ccb9ec2e52fb))) (br 187 (k 7 14 0x42d3352c85a7a2ce7632e977318788a328ea8299a7a4162a4cd3d8493381d0c60c931fe2a9e909444a0a32aed4d43586661a7534ce172b143525414ec8fb0865c550b5ca8a6dc85dec8ca16a4ace52fb097194a18c90652d2b4cd43287732573b17adb7d89ec25293e52142d6ae3) (k 8 18 0x3ece344dcb2cc89a67834ac699c689a575330e44515414fb40d134af0612bcba8783bd98bcd8fb85888a07433ece3999194f4fb4ad439d8538eecbecd8329238f2f3b4ad43b991550c89a12c1a2ae342d2b4cc42e269988aa73194c5134b5c6a1a5797a99bc4553db99c67d8cb09d2e72efb216e344ec695894b2d0b2528aa17132172b25a4e54545632e3a9895d4ca738cfb1f671d8e66871435d90626d26106473fa662d52d45450c45c652c3bdcd334edf654d43898b1ccc7f42c5d92945526c1a1665dcc94a6743232969068596ae3099c65214250bbd93b58d664cd4950d3b6dbeca490ba287dca50ba5a8713139154a4525f671a876344d0b4cca1cec4a5f62b2b1bed6665963a1a2650d97e5d2c6d9c62172530d0989a87532b88ca128aa177338cfb10b7d99622a85bedc689d8c42d96465c7531c67dccd0fa7)))))))
(br 83
(br 187 (k 7 14 0x52d634f42ecdb29685976c34bae642c7330c8e2134b42da34ec62a7ab3418bb68d0336da74316f4b943698a2a5cdd65d192269652d03b98bdd0d3b4cc86d2f16cb24a9d8d35cd418493b4262a7c92152d7b85d6c90a1296a3a82961275298cbec8ca0a4156a42df63ec8b305a35bd06e3) (br 195 (k 7 14 0x296b19dc890f942e324650b86a937f0f942d298ca62a4dcc8aa66a29694c515849152b3298685c93a99c550d4a60622da385848a431560cd94a50b4b88ac256340c84a8ac1c350b59d0c9293b4c5298c9298ea0a4ed4385bec1bca13ec97a9a862d2c29f230e2b5322adb13b8cacede22a2ee5a8ca5c6da1647b1c4c1f78f54cdba58a2a634b70d66c99765fcaca8ac5d4d4364e6632ca12d6c6e3) (br 227 (k 7 14 0x1094156340c475458690d81a16286134b109a5e6c50ce3a59053e503b99bcb7a0683043b9b46424f942eb654d03a1b4c98a424f53384a0a85bec41ac6cdc4c659166d86c98a8aa1709a59092134b5d99312d4b32cdb68d8f1966369886a2a82c74c32b6419f70999a0797) (br 235 (k 7 16 0x44d2c9742cd31318aa7a466522ce177368c42ee78b27a8ea761969720ca14cd412ecd3849f24253b85d6c6353d4a4accce328293385beca5a1699ac6e308b6ccdb2cedeb1c4c7d8a59a6cb38d5b24a90a0afb9d899c2d05435721f682ccc99d2d2d485158e84b9065085d9265ab6d0b69d6c6d94a61b2c59a16a691990a4afb8488ab4e628188a86f25d25969927ddbe2797) (br 203 (br 137 (k 5 8 0x18b6f119b7ce484d445da4a7d8b3e18fbcfcb46dc5593) (k 7 19 0x1662f733545217c933859334b60a8a8d386ceca5a16699f682b0c306664ce0a233334e5f252cd325e1a90a2b1d0a6ab6d942cc5456964594b504b5398fb22cdbd583ed0d598ee455b74b22f3ec98b317ca5226f6296c9a5d762b74b3ec839985d836159069dd6c39b2cdb1b6859966369c2482a9620b7b52cdb18da73119703)) (k 7 16 0x97262aaa1a8c9134b34c27b19504d38491534e0a818b385dccb9e8c436964a50bb9e2c90921515294754a52d6f58d035998240dba30d3b47469c25338a9034856398d0c9d91256a7a296972854134c5052ebb849f24253b85d6c82a1a41a16e327a8e95a90898b64c51b6e34f5291b69dab236e123bcce321a71d4260a52cd34ce16fb1f684884dcc8366c96beede496c713))))))
(br 75 (br 195 (k 6 11 0x59aec2ac5b22db25d96f2ed6641dfc455265bc936c96244e16471636c93a949621b31934d768f0479967dd2d768190b23c5dc4cb360ec677) (br 211 (k 6 12 0x85d2c5d83672f4b2ba16cb23abbdbd630d384869c25638aa175b08585cbda06b3cb8892c48e2ed0b2eebdac6b32f8a6176d5e5d6340d0b3b90b41d0c8ca3a9ea528294534e16fb1094b515b7b2713) (k 8 17 0x30c85976cb1b25dacc4ac8d34e128ea0a8cbec2936f95af6698d35eeb65d85da174bb9ac68f1b22dea5ac6d9858d98a8fb589264715b24cbba5ac681dfca5ac65d9dc2429d8a919949094142f6268eab36f56db25887310c8b13ab352e160a9458b6b36ad2622aa8a174b3648ca1631c85762ccdb4b4bbc98d94651d2ed2d52c89a0b51486f60db47bec5317c8350c8e8bb84b2da654d3181e5c84a324a515364bb658d92ed6685906454b124d0b238d364d7b60c3ed5b466dea5c2cbb58d1e3b84ec552905756e1282b64b124caca970b166659f6bb0db7da8627d2b65b4c7da579320a85deca1aa703cb89ca2b6f64e27b7))) (k 8 17 0x327063edc65d8b323ce33ee174b0fe5d996a1c0c12d505574375c86a4aa49774b61d964793b36df6415c7330a1aad9b2165ddcd4b658f950505285c659d8c38cb332c719977354edead88996787b1a66818e33ef4e2de69aec9338d3325671ab699ae638ec777479094ec658b0ace26959564790671dbc659c659d8c659067db4c7db2671ccc18e6777bf838ee6d1b1659a276340cb19c67dcccee1664191e7191d556564ae276f5ec81847b2cb35d9c7531c67dccc5588f5fd33699f6b9ddf2e87)))))))))))
(br 83
(br 151
(br 143 (br 109 (k 5 12 0x6990a5da9f0d0a2aee1a96c75312e5153ec2968a98c0d13) (br 105 (k 7 16 0x2b60a85a069c8d12b61a90ddc4495a731378690b54632575514ce0a8a9f73b2328aa07630e6659769ca6a9495f4150b9dd3c8ca2a4560b310bb86a2a15b56ad94f4ed154c63646c961634deb70d359454ed197d8d52a43f55c4fc6d39216164a4b1c3486a530b2a71b81b0c514d14152d5da2a7d8a5455965898b1d346a19634748240ee650c819069e9888dc150342d0d21b214555ab9) (k 8 16 0x3ef0ecfade44cfb1dc2718d534b84b8de419f66327cff1b4cc6294f58e16358f70318a41486b741fc334492a4cb24fb216a98c63bb1e81a5d86284829f6c3398c91ba629926f193133ed0e1aa7d30c7d9ba872c2689437d4d63a544a123625e1a4eb244166aa8a868cb64485925ab554a1ba5081fdcd2e7724a82a8299cf4a0abe3bd3cad5caec27aa6bd9160c14554f3ec4c899cc9ea9e8ca428aa95761bd5f3ecc3998c3864d8d534bb0ca7a9606cb))) (br 137 (k 7 16 0x8a931456bec90a39de529a8bd7ca4a3e52530ee63e465ca51256bec2c6cb2ec6f3ed73a39514a4d9a18f93069e9cc642d592689b2684571f684b5ecdb0e68ae78b2655f6590659864b5587050c312e7d986b336e5223c73a89c63545d9974f29f4d29aa8cd62b2d) (br 132 (k 7 17 0x13d4cd05474b3b16b993d5451d505217da92a1919928c33142754acb3d85e96282cf51d495137729f932325096aa5a828288ccf505c985ccf70ab308f274d52e5f65f4dba084ecf54f828a8d0e974d24a4667a466a33120a508a7a86d932c9dccda715) (k 8 17 0x4c4d3314499494c555428dd515316ca5b290c3192915995955d5f55450ac2c2d754a324cb30c64b0a916095d556622ecb338c5997a5a982a5245f3191579e861a94b330471be6331d4848c8db1f65a69c548ca622e6861fc4793aa52364793a9116ab95985c9ab7d1b268a953532586236934ec7da9ed94b5a634d313ec27632a55147d30c50df668a9ea2a526ca668ac7597052729a9c632e521baa6d847daba99ce54109734d2642996b1aaf294d4599a671be4ae9a699c567a1f28a9bb7314265b4c8ad7e9e544a0aae37541ae8cba28ad376aa5569b291c7392f46ea9a4a4d5a2c869234cbb2cc6ab0c4b976619f669ae4e392c2c34cc95065296868afa8dd9e0a65869c152da7929989451a6b992a8703))))
(br 155
(br 143
(br 105 (k 7 17 0x15d52a373b15ab91a31d04faec97a2a66988a51f5199384ed774555c5dc84a2a638b4cc4b28aaba675b2ce4f952b7c6c6b6194549e3b1111143525a28a5a8aae5c9259c95d55d398e91d222dd5364f0b1294964e0d61dd6d8b28e92a1b1b21a54a530b6190d5cc0c8e95a94a36fb) (br 109 (k 6 12 0x2e5310b922e0a7d8912b487889612b627270d55a98a5e9731b06ea63274d4a982a32869194751388aec314d52c4bd2463a5ca8c1629198972244a52e64f03) (br 101 (k 7 16 0x8b0893f92aa295350e0a5adf63045169a9898361898971ce161871342ca6415214751142d256896b073278c64fc2d639e9058cc9c44d1d4391358d6f4848cc9d4a22688a17614f4fabb2625853d464fb9387f61ccc25c2a632b0a7a68d8d861223eb25352964e0ce54a5b1909761923613466303) (br 97 (k 8 19 0x2a4ff1b0dc7323697262b18debb2365dd5cb19f68d86f5d8e7271f642db78d8bb2365c87e97ab8bb10cafa361f9fc43b6e73939dd33236236b1e8e4e2181bcc7a35da67cb2369989c9390637ade0de775da6603e649dd463b11d5d82b1f64097247aec319cd3393adf8f30eb7aae99877938218961dade6f21662a3d7646c7328cbb55d6317d2e12f1b18a5491e85a42bb4cc4f6715799882a3289aed3b93d4c3986e1ce36b191b21aae14b053ec85a1add5da7c49cb3cc6e625ec699919234a9315a54d446db44d4a9a3d8c3bad8465ba465935b358bbc58abadeadcd460d8babab6b7d0436462d1632b6d1e36077452a61703) (k 6 10 0xa09f6c93549910e4c8976ac7464982354c5304fb13232b0a7a8990e4c9cc989424090d2759260840a7c4544d1d6c8fb6aa94908c5354ee49d0b40d0d9e8993755ab9)))))
(br 79 (k 8 18 0x40cb79a2568da29513771429ca5a92a3a54d4b829f681d341964e9fe228c911466067db7432e0a7db0436e0a849f7834c488a06659a6a59b67d868d35315d9f208c9671148c0d132e4fb4258a58d446d94b829938d8b8a83193271b536067d9771967da974d84cf4989594c465a945f1cc7d196c324622909728e88d2d62644df27d898c660729186629a263da6658d332f262f8cb3d8c510e7d94a48942cb608d33045f1edf21fcbb18a6199d670b) (br 71 (k 7 15 0x9111681a945e8c63d8449ed1d529327321c64962344d5364cb63d031bd4a40d7243accad296858d67d87b3ed0b4ba3663ce62cc59e3cfe086cb0ec6b1ed1b81b0c858c559d968d91b0edf62b4b9314c945843b0e06d30c36e9092e7531d87d2e5162660612a5cb24992f566bb) (br 63 (k 7 14 0xbb40ccb2cc7b21646e0659b0c46c64b8d6645a1c44cfb425662eccb81dbc4388765903618fc1d89e718d52f5134245530d666f1965d9862268e9f684986d5274e3598c32ee060f643b2cbb10542c7364d3331a06c31c64eaceff8f17671996618b32ec21966c338d0e2cc7338cbb3787f4f14a8986aa95135da12488916586aa95660631ed7615ac7a32678f46c71acd875f) (k 8 17 0x3ed4a89a12424fb5caec2e4b5459763db8c4597289922b321688b4c36d16338e65d9c66598623aa9a16bb216d306ab2d168d8e66d96b699c64f43843b2ce336c54d76399a67197c5e0ceb336ce334ccd98b8590344db6a597c659a62f9b62feb8d52cc8711a43b8c88a2681966db216d30c65d9a6719b634cbb4397c44ce352d0b2f9862fc7871a1699a2d1b34c36c5738cb345a36698ce5faf845a0621b2cd31925a886e314b46da67197c7f4f0dd305315d89e42d4b12ab3338e646cbb12e5dacc4f07b46c6b618c35dc0c8192e599f2dbb78425135dd3c216bb2ccdba7c0c4f1767d8f67325f1e29a98aec4f2de7325efe30cdb38d3346c42d116ea9a98aeebe6f)))))
(br 163
(br 143 (br 105 (k 7 17 0x11512e3e9ba8ac9c8a95181a22398fb3120a7d91146616b29aa469a249d96354bba2b2764a9e42c8d3567698905445155886aaed5aa50c58ca4aa693b49d1b888585514c5aaa9bed1b8a888e8c479ab8f09e4bd9e1615cc5236a6c552981b0c12658b74972960a8aa42929258589b495f6b9) (k 8 19 0x1921dd536a93235499438dd3e8e72720a4b86aa5a9b1367d648d55ecc42752943592608fb6c898bed0d6aa941dc9b649053edaa4cae454df61dd67af8c94b94254d6a0ef2782c4c3ec978d8762b8e646d1e9497246e1a1f64b8de86a8c4309b4ba1a7f1cc232973eec6bb28a6a9723ecfe2792e39c9c25dbaaf9153e5257dc6cee44d1b25a6eb176312e39c9c89dcc46eaefba983bb248d3752d0ee8ca5afb54c0f976a2972478c639aa727c78fb1f63ecdd4bc6ece2348c9bd4104f28c6fc3b24434b9c3866dd1ab1ec9b56ea6a2a525cdcc4d5195dab6464a95b5278d936144a985a5e06c318752a9e9da262bf7b63d539392761c6f3997b3f84c51330c6fab8dd4652d93af7534b80af19375415dd6d619194164e5152998a5d8781b2caf95f4551393aae519151730d44e368195744d03b98bdc9df6db)) (br 167 (k 7 16 0x10324e368593c3f2f68f0b308f81a1289a36c5a17af5d9af46d7b5ad0b6190b4b5c66f081acc9385936145649426f1aad90a57c9bab516a5091c5a87c294da5a8863f1fd7671997730b38d9264d913425b6719965ed8f0de3f9dcb336d775f32662d6b2926cc6d0b2784f46c7e42d1b1158de4cde1ad8b2ecdb32c86d3) (br 175 (k 7 15 0xb91721fc6c97a8f618259861f8fe7763c3f98cb35d9b663cdb69bec30cb9598891fcb323d7658cbb46c9d2e5b71307fc5876bd9b6b790b5053a2b90b415aa1fc432cd7b47b2c30e3289a228490b52d1b5ecdb2cd2e2f685a5cfb1b89736cb32191e36c9ee3) (k 8 15 0x71d4c3b5ec3891a5c8862f90e6189e4bacd0312e62976599863784eaccdb1ddf6216fb659193449736e262cc598b3b7b549db984f2f77f2cc6dade598cb2ce0a8da1285bed13166899bf3e205450c321edec596f6d89e3bb549d1cf1e7f040c871fd978f10e848fa61aecd3b985dacc4f1965d8bb59e3df632cf90c6fb46d0b718b984fc7d4c3f986632c23792ea5a32b38991338d1b2365dacc4f1c669861bed1338cc61969719cbb59869bec6b27e3d03d787dacc9713d5334c18c4f7da278f40f3e0bb25cad7dded8f196e313c3ec3332d2e0de7da1d092f576b340efe8f))))
(br 167
(br 147 (br 105 (k 7 11 0x55ca14cc8f9966e93d4cd6ba686dc7ccb989f30512d5063e506323e637031334f69aa8a6309172618cb40d455251f5291247529415ba26b736458757d0520a5f7cc2c4c6e2c3b264aa3247d5f998c52e4b1415b315) (br 55 (k 8 19 0x22a9e8ff1b22621ded6b11f4f636b9ad7031cd4b1ac324e633c2c46d15364bd445ba968a527d6a509531dd921ae06a585ea06c92066ccb485a2a6ca22326065291940d7add07d1fd92609b268a84314a17c9bab5d78dd2aa5ab2484d0481cb44cd1b7ca0689a128ac645ca1684a275f52cbe2228ab74a121aec8d9725d89e8191b42d4515485ca49d30cfeb30bd64a5a4690952cb346cc13e50b5ab8c5e98a6496644cb9425763251b2cc9e2a68debe06db) (k 8 15 0x6e942bb206db38c5d9b636f1e858aeb309e1791e3f8bb63cc7a36db54c7e2bebc1fdb6565538de4c32ce345a0608e619c64f438c35d885acc4f22d03216439864d976718ccfe08707f5e21aee3e0b53750e0faec27b2c6496ae310c7e07f5ae3681af64742c5a9babb30c6e942cb4fdcc4d9094451345931304a56588aa16c9284b57188b2e5666190b4551f8d90b46cb9113c98be59b2c8da16c33391522a88b2464cb4a12168aa22dd14a4fad4432cd764cc6e94a60b2c8d97245acc64942e330c8a9116ea5a509454ccb364aec1626c659668b196859726199c445ba9694227cb35aaec675f12289a12354b91168f15c9f59885b24b5285c642cc9619b62ccc336e362851144d092d57632cbb192c317661a3c5aa7ce74b))) (k 8 18 0x5cc0c99a064766cb990e4ed3147632a0a5a2e4a55a8a52e5422e5babb14681898a82c92d4989458ec645cb752d5d9bc8d94644d111f25cccd76b1d7cb7903abb6e46ca340c51a35414b43150b8da76dd0a1b74de3768296aec112479bd76489671bd463fb242831b42e063b87c4b5415d8cf0e11964a829690d42c336eaef360dd5dd5d632a65cc0ee646cbb58ebec32de59e66226bbab987818136bb2a62282ccd63afb2c5a5419c94d61d3b224dd99a5a32d6f574a915242a92a8a63334b60a37494a95318d8c347482da4dd4c63230cb4aa2b918661d5b5c997058a8a6a048f1cd1b29486ab64d898d4d418db0c9aa82b981894a1a92d151b4e4272a58daa33b2d2ada069ca9ab90abce54a6ec7616d3))
(br 143
(br 105
(br 142 (k 6 11 0x35499099b093949e32205319ea945293a689524ca6c2960a8a9335148f8892737616514a986b0c2854a3eb2c2050d4a586b109d23e2a8ca6285b1449d31455338287785a1ab9) (br 152 (k 7 14 0x13a648bb999533ed7393c152d1274ee0b294e52149490a5292c6ca4aa62e56182c545073e618d09b753bbb0e28353b397759d7393861c1519ab929b1c0c2a656962a5176c3a29452766654e2a694c92763711) (br 147 (k 7 16 0x11924cfb484a9a0b0b44450e5257e7a7d9454f606a4a7220b538ca4213a56d153350d4988a6aa504e95b4521681cf53552a244d5855853d82a8296a4a948529730b7d94130ca5818a5244c357d4188d344ca8a589114654a3e905465222b53d40d72dd27682a66908538897315) (br 157 (k 8 16 0x354374eea9ace551aa86db41fd126ed1421515187193749990a5dc161a30cb52ee36216bb10ac318633ac5021770d454fb6a83d1aabb4ea946e91254e2a46441a253d176ad344869f682ad4c396acb2728aac54a7319220a65aca649868919227d77192ee90a2b3d2b54a7d1ba186a8a4256962659cd4a910afd754a272428c38ca9541869454cd0da68a2a94a2a251b829f6444fb4362a9b24a294dd869f64f4a54ce0a56e2ab9) (k 8 18 0x252adc351945499c44fb2aeafc2cc59614674e4f519bb90d446c63643f258bb48511659a21150b355924150d445621aabb569054445d91babc0c6a95221a7f25c8f10d761dd6c1e54a6e9ac4baaeaf8766a9530b0eefb61888a6b5b29a908d1466529c9779ea947d8fb52b0f63187433989726a99a7a56b0aa5374fa30d6f58d431870312950d354cd4a92d742b10b56cfb6199656a5ca94886aa5c892529aa0a909058685dcce227da9537452067d93d504fb4cd391f6a0c850d5a4b9ac35b5349ea1adda2a2ab9)))))
(br 109 (k 7 16 0x17aa54c51d0c532cbd4e90513a8cc4513a2aa62b844a3252ad4ad2c4bd6a8c910ccb9497327079294b923df61733baf8bd18a5ea7489d146593b531f6574a48aae64e8b16a6297a2b5731b0bd2e676aba3a2e6628da8c456261dcad5c82760a8aa275f22773528b94751306b9da628ea266f0df7343aec13a9b296621933161d72172831765e9be4f03) (br 101 (k 8 15 0x4309c1358cc985730ec75304f7b23a4994a8b20a8884c60a88a1b454e515528829bb454856722b8758ca29aa9cd7e764155f1164fcb4ababefb89905374a14552d09b4bd8e3abb0dda29aa478dd14a61c14489365d89e3fc2c98a5b13af8b18d629885ddc859ab5f15c275302193e0a6ea83670a63d8e647dec52a328a8575de268b4b8c12274529a60a628ad84a4a8aababe4852585a0a8ae14bd9459d945306163062b3d2c69dc65f72721a478d5c790dbd941376ce08f529870509d5291f11436be55cb39454eef78757c3549e7f37854d454ed2722d4a48c65f7330618fc4093a39ddc36586574b8b5ace99cc4aba66c361cdf03) (br 93 (br 125 (k 7 16 0x24e5ca629f5045c94a3e4a52e5135145acb929535abcc4de5ab54bbb1e479720a6b566289a8a40973572ce4fc9cde2e4f2c320a5ea82c122a6096ac50c56191b5e97242d4add1124c5459e84d30e324d89b112d529452a75294ccee5e942c9) (k 8 16 0x345414b4c523644e1a26c7d294996a91e5cb244d8fa899721c4d552ad4a1186528822997256b74629a223d431871964888a16c9146821f2c9968d113236b260a26cf949c82ae4a55a8c323c9d15ab96e8b9508c54b4b5374a10fdcc243134650b0764e91f1164911a0a5a14a5cb260a11e40b0c40a949d2e5ba102a52e4d1508a52e56a186dd274b9354b5284675f1156a9325b5362a8e63e84eb24c1364d55290511b6ea5a23e0a2948f64c9d8649c93c1515435720bd64a5b4d1926aa94c117a52a0686b768a1358cc0c30d925cd052d222dd10e6888f6493b059890b4346c9a3055052d1725297add2863a0fcbd1dc28d92689b3052842793eb529a98cb6266f10312d448ba9ca048aa16d54358630e261928127486b55362049d21a5ab554a0ee9e936c909b64b0cc136456b757297)) (k 8 16 0x7d6f23c3575359c56b1b1659d5358df6ad8b38c757858f69707e227536cd0b3781f89ac9374d1278d114c5f20f4656c89aee93d4cc62835f3b83798c829f69f3fc6ca98de9d882cec7b2cf1b42c5355db5a36fb9395b3f88da82969f727b78938fefbb183bc6d2e732ceafa762335b5ccfb57c6e95f8cedc3b2be7712eb9d9ec62be4bc6ea6b78b94a444c6c26ad55bcb97d8968de8c7da369c87767316594d753aba8c55d873795baf835a0c0ee768d9bce6106379ac7b26c773fccc8db1685ad623685b7505abace5ac6f4cd2758f0e5148587ec94144d8f6859bc8f2e6e62b6c5a4f731cd8742c6626d6b17759eb68da4e7b0a254c2d2f03)))))
(br 79
(br 175 (k 6 12 0xd52e49130c4267a628a6c26a28a9f2888c334e17671365c9661fcbb618d92637112142f278725545698b96dbec8ca3a62a128889d13c7f34e16cb0a18aa1713) (br 183 (k 6 12 0x1733ec7f40c5243796743c3a264151144ee6304c5375f6bb20a1cc7f2ec0b2cdf6c3113172fb629aa5db6c46541414a1376e630df6cb1194451b426ce2138310c99a199650ccb2c62ad3) (br 191 (k 7 11 0xc535450ce681b0ca1943c3aec4c60a88a2a8589d35515a1b4c5d8d569dcc464e64550b6994b5ed0b5cc44a32a5a865f23684ddd762e5b6fb14b3eca15d89e3fa06514d569b2c4397246c9d1bc832c6fb3fa06b3) (br 223 (k 7 14 0xa5b14d530c17c4337866a5aec8a8f94563292a625ad4b36cbb10c8aa6583a1b4ca5b0e419315dcbbd0da78b10662e96b3119414bb4269627529355a6cb1b25e9962cd93b5a5a59d775ae765dc7ba184087d8b0d30fb16d517a9d176618f6732e71efb26a3eccb94873a8a1713) (k 8 15 0x155415194c4689aa5c8be24696b30689bd774344c2326f1cecea1a26c308ba5a26db11627976cb1b68322a675715167a456329889da966dddc5890c6ea6484e0e86087194751b4451564d0342ee6294d1274a1314a926596d327aa8b6685a3a304b3a0a729a935475291b38342e9625ac9b4cdb32cbb2cc7fb58c31aa4eb4c8b1fc64d77619ce76252aca777722a6ea65831ec7fa1bec52c7b42cce7d8fe23298a93670de23d0d130a14091e5c93a6abed760e65dd0d131aa3fbed8618a415738762d4b20d130fe5cbedb65cc3fa34a13746e89e5dd2c4589e1ed433fbed962133d2127ca2b194946a93a47bec84a22929f6bbe2cb3a2a3eeeec9dcc2133d3ed195db2c9ea528a932c1d0da78f)))))
(br 71
(br 175 (k 6 16 0x2749728493649b26a9a2444fb42d9669a9422d926c9965998a455771314d4c4a93159632dc62657709166659a6910fb415136c85dd9d1338cfb5e85dc4e5a1fca98f69765b0c24ca6568535167ab9) (br 191 (br 67 (k 3 3 0x2cebb2ced3) (k 6 19 0x52d96999c6630c6b340c45d9c12942d73c78fecb3187632d1668dc652d661674bb5a6612aa28cd191eece49ddcc79123f87645af629699e3d965dace29663718fc599225c95c2eece719666f)) (br 207 (k 6 12 0x5d91665dcd1b44dcb1967197789d4d6b2ce71cccfb081d9e7a4f596718cb34d3d4cc69d9ce3928b334ccb38e32234831be260b32ec8bb9b8e89895c5d2df78f) (k 8 18 0x17665d9d133ec898bb13ee64196b46da6870bb46ece899c699ad67d9bc99af665cd3a9ddc19c68a2c7f20ab904ba5916910c95da1d660f6b36188b698dd52c9991d52d339ec14a5c65d327a98a33c72166ea2a9ea33bb10323b054ce7a37663a31a6a5a33971114f505a592524da643e2d9623296c44f942dc62f4d9296cb30c3daee35516bb0de41ace2632c6190e4f050c847ac392a8cb4c39b8c7f1863fdecbb1865c9763facc6991d65ade8b1967197631ccdf78f1f61776762d1338d333ecde1ba59a06bb32c8334d0e2cd7b29269d4eee22a32e928ca63734f42ecc3b98de41c4c96a32e317642dc64a505658c32ecb342e274b0e6258f638cbb34d166588b2cd0385d9c71ccc98a6a9c913a6a9299bef1faf))))
(br 63 (k 8 17 0x5bcab9c6dbd78f6fb2068d8fbab89d3ed1bb5865976dbb7a5c4e96f10dc68367c1099da677b71986278fb44c916d8bb1ce06276a508c61a86a29aa71a268490471955666f1061c6db2cd2e30c30ee64bacc4192ee332efe44d9b1035ad2f7fcfddc2cce35bcb78e332e77afb9864b8d6b44d333788dd8d8342cc1dcc59b16718e73b5ad337d89db8cfbcfa1c32cfb6a8d5be8fbb0a8a2ecc332cfb408b34e8fb32f1632ce61f284c64b51196cbec3051d7da232d7189db8ccb0e34b9f641b6c7d9068b1aa3edc64eacd03b7e3c5d94d4c59659a2627af94e5411665098264a5b15474a6a8256942689965ac2445592a0c2c65c4496a33137191322289a167db8e8a222e336d092442156f7db0c84986cb44d022a4ad315131363eb2cb34e8c92feb7a16c3262618be89922b336e375f) (br 175 (br 39 (k 6 12 0x8d88e9cb0cdb2366db8c2ea724496ad304b658bd344cb24c4b4586aa5cb96d9668d8cb172331f6a9a3689b6cce12cfb32da65f) (br 31 (k 7 11 0x2949d22438d12c326c46cee3186d364b5719b697176431125090afb0c31d8c67d9133edb66712e32489a94b95d83bbf8bb15cb946df6354432ec9715c25a75963ec234b5239f68b1f6898663710c848fa5ca5dc65f11b7dae6d3) (br 23 (k 7 14 0x304db1363d8899c67b26cee2936738d5355c76319b6bb0bb5c986b31866d8a544c55424b930d7638e36430c346ce33b9b659a5c365494ed11b3b4c858bb36ece598d515c52a75f68d90b3edc62ec5468a98a962614aa99aacb36d1b38cd3848fb1b71312ee334cfa45469c2cfb38d725f) (k 8 17 0xf6a544d092e43ca6c6a9f6444fb2e5b68984457ac9234b57195127484b8d962945aae5668b07b0ec5726c333ed135d84e8ae8b245135981dd16308f26093a48b24b5718dc2d4fb7198a6ca171b0cb1724895c899966312d164990c24d11365c66d8dbb393d42d9659a5c198f62e51146db636e262e5661f4d527a98a327da26459669d6599ca4a622d5099e83d514957d9453eefe294c92d4c565b4c71926216a5b8d1b12cc66d84d896771b2a48ecdb222e31424bb225a831174893b9b71314aab89b3b89d264a131bed76085274dd52aecc3598db0fb3554a89a1225c995c871a249761aec860d5214b97da36a989ea2aa8a176768d535d8ec3642e6f69db0d1b7d98c4d9727db6c3554a898ae4e972b3338d94c549444b892aa2b46c78c66dbeda66f)))) (k 7 13 0x21288d9d431f68d886e31c7a3109b3aec46df26ea9a8ab4c5d909456864a4d9456e661915898bb30c4319c4b4545da763b71d4c50d3b46ece8994344ea650d3b46d537193c7c9125e97627a364e4896992e3edba062b9224978ab6c1b77b44cfb46d7261885224875d9212944b2ec8730c862792eb30264a58ca12bb30cdb2cd1bb3a8703))))))))))
(br 105
(k 8 18 0x5144bdec7f36485d5c344a12a64eab8ee9b12a44936217275dd57a7a9428d326e840a55351bdaa469222365da167da248326d5223cfb40c4793626c8357d1242c8626c473a89b5dc9c68a5d4ac312e10291a54a1294479424d93252c45150ee93c0c295424e92a3e8953bc2d761fd4654b344b888a2acd938cd348cd284be26efb53d4a49d574db2c948cd88a328aa067d9362227da2b1d206cd22281aae9b548990fe471367daaf27129466ce7722aa961888a2a7d8dec351b142649d9168590b22c99628fe4dc452d1130d40d156694a2165f081889f681a5a6d4549b90b3ecee2148b93a248891242c8b26eae909847f61ab43ecbb0f6449f686b453624e4bb44833ed4ab12768da7228a9ca969eab9459b8ae2173f10546cfb4467e4fcf69b09d88a7294a4244632a512256b764e4dc9a87d88aee3edbb2729586b5)
(br 109
(k 7 17 0xe25493705454fb12728d0353d1620b2728c5cc6d19435035a89b3647f2c68211d5ad152c5133989e458ff2728df6c111b88a2a26eb5375238985aae60622aa0a3a9da332728df6c5113509034d889a2b2746ca35c8b52755a2d562d50b931511938b9818fecb13726f271de26116dd12a62ad50e2d4a13e5214751b4550d0ee54c15725754f12750ad54abb)
(br 101
(k 8 15 0x10b45586a92846aaf482a46b9105a6a628a94a12ec33349b2957a4dc93294814a5822a4c162898c15410ca4bbed732705e94b0542d866893757cfb172970ac22e6e3712e9b90c7d93c629425c96e4e24ec326ca131466a464daf4ff631f61b271aa4c11c69eae4bd4b8c326ca1222bd3fcfc1947d4b8975283792ec3334a52757a439374a50d6098a13b052844ea46975cc0c57dba2e5f691a0a414dd466ae17266d8c7d90568c4d3b9b90557c52a63374b42960a9ba5a7929e52b75191298989d354812854a5154f5cbee4e0ca2da4705172294c511c5f1acb923cb631495274d52e4cafb1f629516194fadd438b944444ca571913435a2449c43eec249c879e9130b0933e8d21ecc1439fc52c652ebb)
(br 113
(k 7 12 0x6aae4bd16a8e922d1222c53343796a4b88ec15116c97a26a54c4c870de5aa6da26293766aec8587c94a988e73721c3f9dc7d9525a972978d89b9e4b7bec6f12a52972972d5764dd6755c4f2ec0d856b5a5a58df65da5e7ec3)
(br 93
(br 75 (k 6 11 0x294876a982205b2222c31f59a9504a932d5618869f32d37523669b28910e88a1a1fe2626495618359fc6348d9ad103fb34d9408cd304caa10d53350bb09034150d42e7a1bcc31f4eeb9) (br 147 (k 8 15 0x4c97d61931305a3050b92560a96b64c50b9314da3d8b9315f252ad4cd2168a8a54552d66982305a2a10a5b9abe9b9862a44e238b92046190e710a68991c5caa51e2246561c5b0fe2715db9aae2d99c44e525c91cd614a239735f16d372f842d3b61ad640e8292cdc314a52e5865b2f681ad613a548562d8f70b41515b389d35929536266f3bb743669e9fa9a90a8a2e51d3753f454b1d36fa3e53f4551b466d62fa9fdeca7a7f7346c85a3aa6e3c139365ca3b6b378f92d74d4c4a8c5489a0a8aa373f29a7ca628aa365f9a9192d485a7a98a2a82a32d917add529451fcb5314c134526fb) (br 67 (k 6 10 0xc1364a51ab0518a2f8f67ca4652ad4448cd2d4c347844cdd232f87d18223b0ceedd0c52d69bc2d159f862cfeee1b31542d3fc391d0dc629a3871b262ddef62d46531636fb) (br 155 (k 6 12 0x5155d55d314b53f1231a45f68982629ab130de1bc5b7d9053c8378c903444bd11c95112c16e96ac30b56c88925586609aaa510b1ae7a374a13bae488a069198a28616cd) (br 171 (k 6 9 0xcd29c4c3720a5096a9b0b6199199197c688d18294218b2f986899bc204652e5865b6e850b464677) (br 179 (br 51 (k 6 19 0x10b4d4d9495f6a096a26e0a86a33451f75d54489a63211bb1510b4368aa8a2b87173829ba7da473f1a262c6ccd) (k 5 10 0x5146f4551b1736e86f82a462c6b09aab9a36c344df73f2c68aa465147b48d15c3a3637)) (k 4 5 0x91986dd152284654d98afb)))))))
(k 8 16 0x17c20f0e7dc6c1067dac67f8d843c6f262167d91f1bc38adc6edf3711e61d6f3ed378dd9c51b5ebb8a52e42fa8c6e2191b39864ebeb1aef1b3f9dc858b6ad86f22289ad685cdcd63b8576227ca2b191ab052d6375714641aee204d50bea3ab8fbb395b1ba5ac2c8998a85bee6e05b65d0e2b9067f26e775dd673989bc14b3a6efb8dcfc376ae0dd9ae1cabdad770cc814386b23c3591e52d6c6291f1b1194968b0b9bc0c116dd466228a86b8188b2d626465054d87ca2b1913f455b26ac14b58d8dd0736cc15159d8f957cc12942c7875ccd6418813f9371bc8339a06dd1416e9a3058595f50437461859aa495054551946d776c98a7328a3e4c1548d546c73528dd304a55a9fdf7272ae89ac68185296a95224832e6160a75740c83c58374ee16d070bb58b915895344b92241bcbeb7a8df6224cd344b98d8b93451697)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, false), (127, false), (103, false), (131, false), (135, false), (91, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 0 := hmem (92, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, false), (127, false), (103, false), (131, false), (135, false), (91, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4.main
