import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4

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
    ClosedState 115 238 (0x20440000000000000000000000000000, 0xbd08380000000000000000000000000000) ∧
    ClosedState 115 238 (0x40440000000000000000000000000000, 0xbd28380000000000000000000000000000) ∧
    ClosedState 115 238 (0x440000000000000000000000000000, 0xbd68380000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 140
(br 146
(k 8 17 0x3344857e48c4d1d31cc322697a3654d835cc356ae93a369323aa344eee9709d196ab31c89b5449dbd339d94b5465215e63ceebe19a5fb3ea5a273b2766f2aea614663a1cbb2ae8e2a694afd3b49c43b8470a4ecb17b3857a65b5c899c293aee5e0e6a924f3932c54a24545525f15a49d124a8be6499ae161cfc1573b90863cee5a9ca8e384c30e1538abd5a524a526b78e1a3cee7e15250b3463a8f1d2bce19995751c4eadea988730c936a9573f3f4619572d4862654d412dc5b90ecd8dacc5bcb7d546aa53490a3b3ac6afd1d539f84ca45413658e2a4d91ae61a273fa891d44dfa2dad74753b386668dc8c4ce8e91a8222666d1d41508cd4c9136c8639574730e4f15)
(br 156
(br 138 (k 4 7 0x12328ea9a82cd18691a8ed7282a3d3d31) (br 145 (k 8 18 0x15ed12d489236e117eb7956639aaa9a36095275a22caacb3224b515e8daa4e1cc85598f7d19968a62d52629fd4d1be293c6b9aa668ab2bc990af61ab5a22ad1b708d531d9213264b457146c81549754bccd2ea66a5e8d88d736d1324295a6aa36355312b4e13667a4f4c34c5463859a2b4b330e5e52642650c728ede2a33b4c4e1998ab5bcb93545597e56972c7938b8a432735ca8a8e90cecaea92e154e7e8d9ec8f9b21b256996b946d0e35cc61b3713ab7228f27474d74855625eb92ad5346dc223eb399b5519b519dd0447d8f2b) (br 152 (k 7 18 0x23c8eada9d46cb5042accbf24c9b2749f2d4ab6a95e6589db1caf5ba36c927a3562e3f67635e5ed914b4852f4a8a32bd9a4bd3b6e5715951d5753ad118e4ed47668c72dacdc88ab9b3614ed1f9789da5f6d4b696b9) (k 8 17 0x1330b71ce6659cc3639a634eaea3ced1b090a1c5769e765593e97a8f2716e2dec71fa63a96b753c38642a5d5c999a7679da8e296b3cec9f30d6b51e3e23a8b55c7f23a70a8cbb34e5e152cd26ca0b8636b32b68e89dac68ea4f5b389674bd4b4f5915e4a5d85021869ea6a66d6d1790a2497a3655858eae69ced4b0d39dc9d1b24e9d9c32f2de97b0e8dd4eb68ba5c5be764eedaa3a3a54c70ac240a433b52d1f2aea59a72f46d2e0ad6599a5f986e12a56629697cec5c9531d19b2144da49aabe21d5f1bc52d21224b361921cd96d43682ad29690bf41c3213373699068b0cb9b3a966b99ad59d9633847b163b3a973b49e8e1579db34bf16f9dd2d474f6a6344d72e4c3384d39c3271a6b0aa6adcee5f3f))))
(br 141
(br 145 (k 6 14 0x19a875dc97087c38ada1c57bb8ee4f4cd93b2c4b8eeb3a4eab262938a0af4572cd9ac713d48529a7acec1a5e99a6aa08574ce7e2cb3360eba4cd2f336a6d7) (k 8 18 0x50435cb3a0abe57e6aab2626b95735d339e8bbd5e962af314855b4ac0dac5aea90a8c93aba5777131aba56a5a671fa08486ae95ab699d06b2a7899ac670ab68a8aeb355998d042ce6a95d2d4faf868cc464b84d794adcab94e2635757d4f6052b5cc70aef1f5b9314cd3e12aafcc556565311c33d35c4b9af1317699898974cb2b699b856ecd9a89eab33153ce127aa596ed744e53531275e850af662688a753d31648bd29d9a2f42455764cc42f626d93545ea94505aa5e8b564ae447d57af8f6324a12157acab34c3aeeab92ee1598a5a1d4f04bada3e387077719a70e5c5716a7729f5717349c9d961bd270dc77172708969729cb394e9395c5398c9f5d8b4a5d771733112e8714e99a7c5e9727b6b8295a3313545cb24519965d97a64b84709962a75b5dd31a7b34bb9532aea398b5d6f2f))
(br 126
(br 89 (k 6 16 0x18e4b9a6254c3a588f94f4b438c790cec59d4b486773f1219d93e4396f330c9354bd30cd325e771304bb0e53d2d574cd725b97a5d97e2ed922af1d44da661cbc9f90eb18b963a6723) (br 159 (k 7 15 0xf63994e6998e52d96318de4851349cec4ed1349d0f470bf939724867689c8c25d26399461aaaec4da612ea5ae4a32d5af2f1465746131d4b1a298c9d72205412441cd4f3fb45272bd522fcb52a4a764b0c93864987212c661d65679daa6898a3a432744c89cee46ab) (br 145 (k 6 11 0x1314ed2122f6315198a829da42c70c753cd52b7299e8aed8d4fa093da3a5e55529505479dc9c5e92751d9627b2759d5f33) (br 152 (k 7 14 0xbd2fc97b4c659565bb544ccbb28caf6b97e6193329657ced276591f4ed2763ae44ccc78eaba9ea244752f5c94a2bd7a618af69a448fab28991352d559da7aae9598e93ba0a5ed111f21cab44d3da393d9494b4f6762ee5ed9) (br 180 (k 5 10 0x96aa33b52d1f0d3284d130e7721296ae902c88a5a5ea217289a5da290cbc6a98f3d2a329) (k 8 17 0xb94a561254912baa14844bcb72bd264bda635cd3899461cc8b16a5f986d3186af31ca3528b915ea1484498d169a2651a5c6a2ad2f2dc2057234caf50a42a52188b2bcd331c438d3979566396e97288a355c8b2bc43986d331c479465ba5e8fa5cbe2e45f9726396e97368af28cc718e65e0c9913b699464bdaeaca4e89a5cf7770c295aa5b0961408a55d5615754290a249d91f57890b065fa5e9393a26296cb34c63b6450ae4a92654a15e9321cbd2dc9eaad411426c952a51a92f49c69c4c6c93b4cd72548d931c96a521869a1c93a969d48417acb34d42489b254932a52889328d1334d530815c9524ca94be47d2152d2744c3eb6a4aa7aa5368d128493a2ea3a5e73242cb18689aa69992c63a4ea5997831a66a98e993d899d84992c29ea04b0abaa127697c85135b))))))
(br 106
(br 150 (k 8 18 0x2ac99262556e33b151b4a631d2e2c8cd428d535f96e69c5c408cd4c9b22d4cd509172acb714699a7eb916ea914ad92685196ea120485234a5a6ab52765b986cd14699364ca4c6ab61131546768ea6a5a62e18e5a97254cec65a1cab27cb714663b0d17b0e740a5abafca72a415eaebb92eb32d6765dd0e559578b8a35b9879322e45ec24c9b3890bedc5519daa69a899cec992ae8e28d138b86585093487365555f98f3b2ac9f142b71a663b0c69c5ec37f155548b929ccd2d4a94cad22e499409b217dadaa78113fc0da53514bca8ea9dd6565266a58adcee7f615085c99a61acd69172939b26b9b6a24fda32f) (br 138 (k 6 14 0x52c9acad3f47c19a2de93613468f3349c1426cd8469daccda3cc5510b0d1e6693aa298d648fa275326293a3f41292c09964c5276cca419b41546eb23) (br 147 (k 7 16 0xcb69e7e284d169eb62d6ef3b152a09432345c49850b2298aa2b5324cd698b534d3348d966b9872f15b31a6998e5acfe762d6ee91a2e0d95f99a64b4ca70fe69a6691b2cd730e5f7f22f89196538cb559ae5ecb56186ba4d2e06d5f9526494ad9262b569dac1877722f93529474bd17ad8d324cc34ce6357) (k 8 19 0x91dec538ae3be4ca390cd715230d9aa30d9158862272f47d2b48d464f186659ae538cb47d4667053a8f3b44cd75496ca39ae9194748d462527f4ee5e730bf29cab59cb39da9e988bf669ae9725e1673b48c505672f27ca3b38d90cd5fced2fa381424cd859ab7d1d961464fae4b56b8d128d315bccc4bccdb3aa626361a38bf07b5993b5fb349dd3c6c993310a79d8994ec6397c4cc39fb4c68a8219a995a6c26cb1c4c6768fa56919475fd3b54cada62b748e66b5d8c35e5e4bd5b227479dae2af9560573f8ce334a969996639af3b14663adc5496f2f99a2f57054c74b915250b35669892f91891ced4f13b9794754cd79992f91db49799aaca533117261c353d9fd442268727450da54a1965bb26aba5eb4ced4f44d66324d947d575553d98ab632d7f5acb5d1d531bcc314e6b986ad929a3cbe7f4b))))
(br 151 (br 144 (k 6 10 0x9da2f51276adaaf650b52ecb76b9b26484cdb52d66987610a5709222947d244d9508cb2dd922ece1325330d) (br 147 (k 6 10 0x364c920491285a164430eee2fcbb30eb65655d4b67e57663290c332ce2ba8ba4285db8491565912855a35d330d26232cc3bb899378d74cd8330e96b9) (br 150 (k 7 12 0x32c428c38f869d24bb555514fcacccec28f0e130d962ece13453230d1e811ae2ecb72fcc3549b22dcbb2fcc3365c22dcbb265a32916644cb32a74b4b8fe52d462cd5b9998f2cc715d9594ec61932e13467eb9) (br 165 (k 5 9 0x4ed5951d57b4a9428d6eaba8eb316f5b196618acd84a3c3529519773f) (br 168 (k 6 15 0xaba8e5bacd231ae61abe9d8264571adab29d2f7712fc35caba30cada66cb5757bb0a7a1aeb5db531565955d53b57d5da9a533f) (k 8 19 0x13a2854159e148ec8c28c672ed6f5b1495cd3b2e69de9555292acab781266addd6c25f5414089760465a7699d54b3a8e999bc4bb7a2d5dc5857dc6a67755c9554c6a6948c0b85771964ccec65b03594c61a3036154e6a605754a57d4367b3f0d154b26398e1669765f53b18659a1432cb6db91e971a250aa4266c2584995caa6cd26249986bb9fda42529eab74957c83519473f85fa8c8f32c2d5464f916d72de662cc35d13498ad61cfd764a547c38d756c284d16b99a89a633f6996964cb356d23bdd7423ea5b486715cb764d663853bad8d715935c8e64a8298af45ed775f38465cec34d3319ca35e9c29d9ecb0972a9b0e7f57)))))) (br 171 (k 8 17 0x12655821a4d4131d632bcc099ad390986a585ca4da318cab58cc393cec34d26adaeeafa8f3f47c47972558bb28caf34e4264c8b2ecd393c5c4c4b312663967a716649e3c499be76afa8f330c72bcc39d91d0bb966b94b95e63cee5a1635c94655cb62e25d219589ea829dcc44eca3989ec17ca590e623dd1c58c7ba3a769ada42e58e51acc335672ff1a5ed6e6631cc34cc5656335e6661d1cb1d04b1c7e2ab7) (k 8 14 0x2a6578feb7a3ea3cf55933e2ba851b25aaf77747e7a27729ac8b966c9c9fadea9d2c93a471514f52d595064ec396e8ba6b212c657e962ca3da3aa0adf3b54e6615928ccd988a35994b4eed258d4f35ccd8acce8e1ae4b8d7a9a82618c3a3aef3b9f92d186cd28c9dc863e26b212b6a9a8eb4d2e2f612eec3a3e2969fe359f1fcb55ee4e24e8baac9d43535909278a866d4154cc35de773f4545b9266bb0e4faa73345ec375))))))))
(br 138
(br 144
(k 8 16 0x56b2cbf34c91b348b965524af5b91224a5bbfd4d2ad23638ad28cb76197e1fe8b8e2a0c9531284b76689f45cad69ac4599274758e668cb335429911a26691bfcc349e1aac9572bd1f56893a66ff9284febe3a9568d6466214991c9d5924eabb0d174c596234aca9a4de83250997fa2ea14c59ac125248cc75f517585292b463a66864dc5094b490e48e9fe991fea69e4a6a667fa93295b85b5334d45d23504a4ca58225d3f28c9ba63172dc93b0ca494fa1a52bfa9b2365844b124ca53692aed492948e86a6a568faf37d253912468ea6aa69e5419cb44988d75ad134c5562de9bcc52716268b5e2e21b4d50cd744d399194108d64541568d14cce4aca6e8ba82695915f5235067226252a35915f48ba86c228541a6b05fed9)
(br 108
(br 152 (k 7 14 0x95d64b144c4f9832555952cbfa090e49d7c6a99735162a5a269a927531aa5197e20645207632cd375586998e65947611625ec953943d1c5e8bb31c7b3627117a858da722bca727cbd2ac5e956c712946956bf2c5820a389a4ebf34daaff0d5286a3a8c8725706306b224eb9196af21d7f17) (br 156 (k 7 15 0x13322e2c6a6a390dac935b695345ec6b90935ca6d231822c4b9639a25585cac49521aa4a8d762c4a92eda61a2abb2ec398e43ccd294b4a4a67235fbfc2aca91f5a25798e0fa4f92aa323d722acb125cd32bcc7156bb11a1d247a9282491728b9768b568bb92996d7) (br 160 (k 7 13 0x32cc1142ad29e9b90f857044de3665ed426cbf3449a26e5eae559c28534eada94ab95091b29acb2152a182488f6b922ca156de446ccb2491b32e9a608ff12758e9a48aaec0d9d5aacd54578569aab97f91b32dae2b54a2a7334b6b3610b9da9960ea5eae559c2aaa19660ae4ca2bea13e8cb68d242ae4f25) (k 8 18 0x16514686a6962c11a10e57e59932608a158b54a3a4e6baa6cb2266bc9417f4d22725a1860aaa555ff27a4a7e51c9329aa4bfd5399835e9aab54c92c5e560c17f99692a9b495565a5b43557553543499ad649aaaa86a5a15f60a6a49d5d4d0b332d4296b5693711aa68996929254b535ac9036911f4b553494c1899ae4cd374d52d7f860996a9a85552aa569134d06aa3665a2e651d46d50b722445f9428946cd4aacac172ff45ccaa4aab2d43525acd84aa8a1b428dd55755345cd6582c0ae2122ad304810d55c9c47f9af0db085cb0571a49132fc4a90e51a26692366097e899967b24e7fa7d5368891204952a491c4e4b29))))
(br 104 (br 156 (k 7 14 0x14b0a95b9024c9622c4c32aa0ad96dacd0b75790a2bd4759557526da25b2b46f02d722ea385bafcb1a991751dae28eb15059a61d3c9998ec0856abc85b28b8aa73345eae322aaacaa9a9b332cf23a493358d2331cd330e3eff28248d7eba8153675899abadf52db0840ece6513a150a49b945b91e575b6a920fa355023a92d4aae4291644aa24cd302a48f29d33ab692ab1c8c74163174759a54d2d5569731) (br 152 (k 7 15 0x2d294a2f8f1437915763274174c1448b2948d55c8b92245db0afc277126090a3057e792c2872865fa36950b95bac2524b96a8b98dac430e82a388918279b894346ebe32d035265243d2cc4a868dac230c812948960b34948a14b5aa60a3713) (br 148 (k 7 14 0xa495ea314d57a544995ebf1aaa0d2cc325aa48ad57b5c1974119465d352d46d2aa48bab2cd54386ad0c6590b4d3057f271174ad4628eea2dd7e4a9418dc745b97e60a36a4bfc51d338195e46e5a6469313) (k 8 19 0x53772654b5851fe91d5435542c8a5a48eab7926b89664509aa96aa44ccff4dc9add49adac4deaa96acec8d356e48d5319a89b234d5d495daca39feb5abea9d5d8225aabd3d274754b65899c4d7552c1fd7e51956549825b996a1135c0aa2548bab1a7d614f39117e89a972d6ad249baae96a6a266d526e51d5399a3eb729ecba4a376925acc8a1556f2c492db49522a58519aa11943351f44e6a99da4b8a6aa9cb693610aa48a3a668ad051a684256a55856d4cc9236124e8fd5491a6a96de4498af558ea43967a6ea57215547d61dc91f5849ac0ae7122fd4b2c4b2172631447515530722bca974d172873486a9d458e675f146ab21d524d52d47c54a9f61616d22dc1e4214989b388ea5898e428b15094a54b545199ac10ea2bd426090a52b2e9341)))) (br 148 (k 7 15 0xb32f4bf1a65bb0c6196e96b549695e56a724cd6e8d94f49d1d5649122ea5947614c5964c57e32cad2dd8632d791a489c0c45ec32d0416c4a9a0aa349197316a8b729523146c31962da1c97254bf63ae42bca5946cb25513355729926642a82818c344d27968acae53130c3f97e99c9d960a72b52d2f5fe5c9862b6b298a8c56ab293974234a54b5fe5cafd8ec1) (br 152 (k 8 16 0x2929cb34d731e4a6a994929aa644bf31ccd9c9c48d9a62bd03aca5450cd73891eb094b2fccd23e7245cbb17ac735e362fd396144ed85962fc7123e7d1d4b16aae4196723c8cd46c4da3cd55ca0466a3658471658a325ccd6a8cd19b1b32ab2ce48bc94b4b4a32b5562891596397a669aa14b44ccda1d84639af1b2c2cb1262de3e65b541e71262682715ca44699125e97e12469225aa66b32356b20328e343b0a8c8f2dc6b82069e39994755192e146b748b546aa36cd0bfb0b2d72a118631cc3afae25e851962c717ac30c3244a13ab54cba38a32c513559411465fb2d3e5648160c30d13711625fd7c29cbda5ab25897ec77f8a19465cb3449d7e58b562ec1) (k 7 18 0x5fbfd4f2b2c349c5cb1c61b2c329422dc8148d72cd09295a86b1dfe31d866589953c55d9f4cebe31a2e4cc959a10d50562d512b51a668d8b324d534ba06b72ac7fa463292eaf2ec40d2d6aafc4c9020ca3a8fab72acbf6ab0460b0c5892b475332672345d26969174fd2355d3357b5c4dd23a894d388c360961a0b2c608c15ba462bc7fa3b1f5891f61b1d7339))))))
(br 134
(br 160
(k 8 18 0x9fa06a2d357f3549fa8a99cbd43152b4ab2989922d264d9c3271b2f9faa2292b4cfd43a5815f3112245acd6e6ab2455e76c18193f5a673250c12ae26d4f81996c998952324bb304c532cc75c8c52b4b11a4b32e45caeca92d254972c10cb40d6e3390e9bb25c255cb90b970a72cb6bc6c8da4a46c59ccca2c8d92494709731b1733398a731d23a9d8a49339dcbc5253b97ac26aa4aa6d9e7ea8863cecff27733a594325ea5ddc2454b978fe9989e97ec1356c292a873b0a526d82619024897e4a9a652c9526cbf649733147606266adced1d9cca429cf2a4ab23091a18669124595655a1e4bf528659e4618d24f94a14965468923cd2497a9b292daa298a65ce58232d02494a51e49797960ca5594893746d2325ea1a4b4924b592b28ece56232cc1292acb15420a1a6adc9f97725236286961e8e638576c14e59321)
(br 156
(br 96 (k 7 14 0x94a621ecab2c6433b4dd1b2772745c27cb75f9462de5eb90a38baa6948ab1ad4b54c90ac4b745e76af04dc85319dabe9ba8ea9a5e5194728e4a53ca394b0c2c5212cd5e3b8b32bca31479b24e94e24b16398645daa2422c64e97ccc93d8d4354db2ff) (k 8 18 0x56c6929aadd644eeb71d276638c76197e28d1b699ab31554978639265da0657cc4256636924294d3481acd6e12f9da9249cc481136b16aa3613b611bd96c90af6397662863a964dc84710ff5b6d29fd85929905ab54ad5f996638b514699a629494ec72ecbf7f85d992ff2fd313e8ff4ed5345d5e29a98b2cb127ea689398aec3fd62c4b1dae147311ec8da24974d851b491b4a4af4bd66d91666052f25c37a9697a255b4fd022374d2fa892fa972cca3a373f588938b9946534d2cc94cfea226c97afd4f98ae45c9512c5664b9124bc53d59b0aa32946e7e22497646d2a9))
(br 144
(br 80 (k 7 13 0x324b52dcb31fe57992bb16e64afc4887349cbb64b04132469564fabd825aa5e1564fa46c150ca34952f5f899cbd76d925e3fd2f2b33b56a3651b4c9da5e48a3a0b747676afb089da9491abd1d2dd7e4ec91c9d5acb) (br 100 (k 6 11 0x1dc992fc559fe9dc94918af18f333987b27cc34be9648d294be4e4bd76c10b597a76579276195616646cb24665c6c1dccba594b16d8e8d95ec093130576b7) (k 8 19 0x2467fb1c6b95ebb16a46b0cbf0914cb12ac8f2a4b14089166fa3cd657956a36d30b730e9a5951b918b1684791a49916a3cd267614b3b4cd4353652187495a49915e61ca596122ff44c94abd8ac10264ab4bced8249813ec132d349dd0d255785994649a5d1b2bd6e0f34d4a51d4bd76112ad1e4a3089144591245b16269a4aae4a6762ad5ec112eb75f8793047d2355924416ec5b9b0a9ea64950f24a51aa52744694d57d514ec8d94ad2acab5960a291912ad274a7294af2c4b725e559267faedae11a4892a58df446ab3b969457a93912dea595e5dda586e105355a4a9337d1e4d3234b550c46acacb0974c8a23c91a2bd5637b06762873b9493e0b13c8b1be96b4d18f4346e4613366eaf3b5956b2ed2948c4faeeb2d35fe17e598b12b576e115a28d7e538bb2c5a6ff1625ab5e5ed9)))
(br 148
(br 129 (k 7 14 0xf2c51865bb542ccbf6a9965b82449b2be9615f4bb4a66b798b246a9866299625ec928d3d9893393b0413e91956c121d6625e9e946c15b8bbad6a996e55b05762d32f2dc6093b4d6187d2349125443946ad27451a95960a959a62a6adc3c93689b0592e10bf3049b2ee4e988c134cbb8985695659ab2cb29ca92ecc970b643555a5f87944936b9) (k 8 18 0x2e69db84911fe9dab36105197f614c5594685ca1d59536fa172d532d9381159648f38d25e5fa7a98a9ba509d9966396ebf59c9528e6bc4ede475534bd76364990f2c14289d95e6cd84b0d2553332466595e304af32d81b38924bccbbea4a22698b6489a9e8edcccb99da458596166d932cbbdcd534ee5e584c14c5aa5669a58489d3432dc22dd3b32d832f99d74baa7623a9dd1cb731d7eb3a265d5592b3690cba59fd4450d4d7fa8e9d898cedaa4ee5ea98d95cd492c26aa4a97ceca1bfd379fd2c2fe469f912528ad314a5264b932464dd59630cbf0713267a98aa2a4a265fd0d824d8bf2e498b24a9304b8a92a8983756a8cb1826ab6460aa2c72a2aaaeaad9ff33a68baab2c8a44e119661b04b5cc65f27))
(br 112 (br 152 (k 7 13 0x11b4bca3234b924abf12f4f5765f95e2ed6ec914a4e96e5cb5cc305664a42a9aa11429529ab92957e296ccb12b4ab2a1274a5b0a7acb1123e96e528853653b32cf21f5691e8892bd3b3654932865b65895251a4bc36afc79154578f25b956369747d23592c1) (br 172 (k 5 10 0x4c95b3f5356929b5714d5693251d972745c97abea9a2f1b145a691259a3725) (br 60 (k 0 0 0x0) (br 176 (k 7 13 0x596933f55d555343fc935d9af331535367e2eab3a273f9d83271b3f55e5e2dea3cfe964fea22be49a76a9cfc6bacf932934d99c95170cd8a2c2d365ea18609ae659b32fa2a2e92c6c2075756e5e929258d8b356e671d) (k 8 19 0x1893122099555284496aabe8a6a4a511ff55c88a6946bf2cc48d7e32b2d42d924a36686be942a9127a6a8ad2942aaae45ccbf4f67eab92f304a1d1d3b9989fa8a35e672f27e99d3543918979335569aabb042ee5e9914d5fa969eb2e4e5b92319260962284c96295526afc919044c9924b864afd82919944ba4677534be94264a2493aa3a914d99a6e4a50d27494add163b4913f55d4b5149b92a3a53555a8a377914220af25c92328d1d2dc93a8b25a4a377113f55c6bcce5e2a34d266a2cbc9b9174391a3a8ba3769))))) (br 108 (k 8 19 0x12515aba91ba694792a8493a377123692ac49985091e3ad1d59060e9aa1a8e9eafdab2332c6a8bf659832f93897b0469a4e99b562630455b549eb2caba5ea6d162e29e9ecbcab54c5cc5c9ea5f238d8e4b72d8b1accb436d6057929652d36579ae97d35695664b3125e4be4a15697b0448a66d5162d0ab21e94564ad32546c8dc5e636114d50e766093e60d4b5668e305fe27ea2dacc0a62a2d342fe4e51a7f4391a262634711391d7d53564136accc52750ad34d929230bf6089927d966a94d92c9d3752e2f5102fd0eafa764c9833f27f6955c5b6c258983335165e3049b9882a9733f5144dc0e462c44c4b15f98ed523c990c15fd0c5357e9eb2d57058b4daa4c996989832f9383e8ab1356545136a6ab33127698ab2a6a5f27246af35e4b49) (br 100 (k 8 19 0x515992a5911135164e9b87fafd13918c3978d8b427d0fba91a54592b044be4e31e468ee041a4b96a841136696096e92a3ab11769296e81a3622ec11974d183251ec99a7ed52dd7e1aa9b614929aa5baff2217ea7c9d1b4fe5e24e9fa665268ac146cd589893976aed5c4f8decb28aaea665b996aba7eaf4ee7a1ff4d1ff5329b2f51d3b526973114d939454ce466a491d164a050d35475ae4e49eae8ba36c127a8da3c5fa7acb2dc93a36d524e8d95740d49a2c96637125e51571919455c64a8e9135153f46c8dcf54b2972f45e63690b32ee8e9da8a9794592a3a226aecfd1b2269ecccb2d148de948bda48da8a46d57c0d7c6aa862458d5a64a8dd2e63611274969a264cb4de7e2069fda4c494bb0e366359) (k 7 16 0x6baecc32fcbcab28db4c5ab22d52929d92746d8e5a4bf1654958596c10b369956578acb557e5b9765a45596f496096165a846385d24e918de99a974d2964ba7ed528cb71aac130cc75f8d54489db5536b9))))))))
(br 142
(br 152
(br 100 (k 7 12 0x8fa5f391255786d5dc5c6a96e43a5333243130f61c489428bb162449668516c69ab85d96f5716e43e3ca1a83815089ccbc87273214f5971b2ae4394ea382d35146e5e5fca446cb597b853b2ad6e1c2c1a532f2fd9703) (br 112 (k 6 10 0x51adeb1ce52105acbd396192f4f59632cb71e59b03494151619a32f81a5a99a4b1312d6b9666599b1b) (br 104 (k 7 14 0x4bc56579ab9971b485514b499996978a09263789236979414b6b24b52f5ca536123640cff46d1a2dd1b32f4a22e81d665b3912222469524819268fa76a49e77217e898dab9274b1156588ea3d2374a1f46d172aca729520489234919694950858d6549a0bf444e5a288fd6068252542d5) (br 144 (k 5 7 0x13b1a4cd5248917e6191a69a545d9a65f9496599aa1) (k 8 19 0x3cd65491ae34a926a9c434cbf31cd5348b5103aca5e8d644d59ca542cb1b40d6e579762c2a7a56fd2dd2f4e51b6b97e618a325a9da3f3346daa46d3b638cd19ac1872a0d3cac99a97e14bf65ae46b91b6397e618fd4e52f46c97b2cbf30cc7196cd14699a36d55ca243c9122dc81c6d2f23ed52acaf29eb099a97b2cc331d729126681a37291aa668bf44ab2a484dacc968fda792d95b5cbf1aacd2368b9fa5fb2d72a1)))))
(br 82
(k 6 11 0x9687938902a0ae4954f49111bbeb4a33b616165a4686a8e24cab7033fe921aaaba8703146669631b152c0d6e8252646d10bb2ccb72fc13489b0b2ccd50a7a4a832d12a489294d85751c45ba65a321)
(br 145
(k 8 16 0x10eb3a8f0331d270fd43981525569dd04afa76d88c54f6a2c0a8226c89206bf2063c91f495cce45b4997e8fd4f59649e86979522868d9ff6711b3da068fa6ecc9ff910a3df479819927fcf43f51ba1a6f6d9c90346c53d374eece2a7061e4c9c8bf68218f3950d454bc516722fe5f0344e92d127a5d6725255151553978b335e3689b8450d4f4b541545a2282a8b44896159250945346367f865c6e7aa4a2721)
(br 89
(k 8 15 0x2dccb28a55a4a226d52dd259dc0cac8a8aaea19797efd125818bf7e95f53d372ad3d8dd041c441144b9264a9b093b25ea3a76992a6a2334c3694c5194c990e319569db2562584bfa08628a4a249927572b15c6d3390a9a369c8e3254f4c5b08a9254a3c96a24f68208943b2446d0397b151328c954f49d48829f1b40e5eac94689d8446d22a0de4a0d257329044a1493629451973d5b59212665a5b1b3f47144ec23fd3b44e9246cb7236cb33543212722534917238943612253d97a9e99a76314b92ed034b4a12be97aa6cb16e97b363628d3346d258997ee1)
(br 75
(br 180 (k 6 10 0x5b4650bf335036116fb0a92515c5410b732ca9b5e36898af32e06e115e5f96e13a9bd85795c89d2a5c32913b4bd8aa492a44d3b29ea8d85495086b91265c6d13525c321) (br 194 (k 6 10 0x17292a7a91204a29aa32c9da6efd24ed5a4b44b10d56256168d045dcba42a4a516c2b88a34f513496924dd3ba0b842929da658a1136125e99276fd6885bc6ccb4bd497096321) (br 201 (k 7 14 0x4f5271964dd274edfa89d251b2c23551b688b754ca481a268db844d5377ea5e8dc849da7a9792f4ec4bd3b68db49dd853d9c89dbf513a49274dd394bd3b2c4954f549112aca92b1a26518e6a1908c7215615253d4845baa65229e43a4e6bac639c6d0344dc35b) (br 208 (k 6 12 0x584144795057244d253d4943fd56c1a7625e9dbf6922e6a227b1b25a32b5652d125e51a26929298db84283615ca929e9c339162b6a92196713f5a321) (br 215 (k 6 13 0x89ae443a7655c97946fd3fd13a491b9493d49d1744ea2d1206899378db844de5e5bc844ed72bc95249d2fa4ab28d92f4ee723fd3747e8231ca298ed11a6a99496328d13908a358d0344dc35b) (br 222 (k 7 15 0x50529674a08b1565215049ace8e1565214a943792424ed39bcb1425b394a541689c2549415c92150d8497a274912f3cb4a3296aa0cf4b0b229e8cb24efda4893a36d1206a9a26b99495d28a9ba7b6150549708a0a7b1b2dc68a924acbe43771c325) (k 8 19 0xdcb12b95e49ed64a924e97d251b2c2a892f4eda254d2f4ecb5588b91c4b5255494f48954ce47fa068fa77411033f6c28f98e2076147d5242ca49ca7aa488da4d6334ca344da24bd493fd3b2dd432125e2dd2f1cc9cd4d638d93b81a26e116e2dcbb2fccb35cc75c8558a243b12ba8e2791a53b276b92a49793749d3b7e9fe89d2496ac24f6372922e7fa0640e5e9387b28e27516892f1125c952a0a531b44c2dd5365c0dc222f1b051b44d7334e15d9625a97f2f09333636b1ade437725a9793d40d3b49d2fa8a3654cff9c93ba089b93a62d85494f440ec28faa65249d1b4e50344dc21cca334d13908bcae4a296f1575749e923fca3a091740d2f49d13a8b4489ade8da4e32e06e11138d858b4e5e5bc86efcb)))))))
(br 173
(br 54 (k 7 16 0x43afc589c2272c2994c72fd73491c24c8ab27266994412fd736104fb793346ce66693346e7234ccb81b4459541615a295055a6491688fb3d0b4a5b61645492553d9c8aba9266a5e9eaeac8ce44b6736127359245a23349d1ae5f98658b453d526421a2b99492f46dc289) (br 47 (k 7 13 0x12f2a4b93fc688c72a5227fca4b11fa65986979fe8dc84d7a068d8c31caae7fce48db841c2b12a512244991564cb248d962a9628b2a7681cf5795b52a2de9399aa4c8541103b0a82a4b854223e9ba8e97a66fd3fd170a35b9a663c6c57c0da255d2f4cd2727661c0cff45c5b95663c6d727b) (br 40 (k 7 13 0x4ed8470994bf24270b142fd734918a711727d14990972a091b70a842fd8a951964a8e23ecf45bd21505594cdfa7fa2e2bccb81a36d10b95253d2a652588968fd3568b49688b4ab2a1254b12b294b453d25e619ff499087ea076132297a434923681cf67246dc289) (br 33 (k 7 15 0x549dc6b14cbf1563c97eb91625189d5c9942fd73491725f9c4b69f446dc21dcbf90a843b8ca951626a992548fb3d16f4cdfa356268b8b72acd331e3615250adcd32bccb81b442e5494f4a99c8fd32ca34bc55a7739688b92a451b46524f5795854915e58946d125e8d94642a864232d0346dc289) (br 26 (k 7 12 0xb12c238902c9564a11919cac2acb448ba5e4f9fe61c8468ca497a36e11c25097e2fef2c2a52286c20abb0af25fce431ec2bcca4e15c8a11f463a4eb918e8920773a48c94a4e19e92f25e99bf46ac4d1718e69c6c5bc0da27b) (br 19 (k 7 14 0x1c240932948a764871184b154b14589c2950d328e4270a842beae51a668198e8d8a119a44d2fa4b3a6513451a6695192a0cf77a3f4a3354cb4bd1bd09034ccc746f0ad12c231cca19479324ab688c75fae464962509524bc66b5abaa5e3ff229ece44b4c99cd8497a73596885793e51b44b115e51a864232451b4453947219492f46dc289) (br 12 (k 8 14 0x409224c8c938562504b154b143267ab6af2950b72fcd332ccd90952589615054970a84578c92849db0897d856d614ca28cc75fae43f5392658a6a93a4e4d51879d329215052a9e8d525e99952fd1ab132ae39c5cabc6c61a7703ec8cb4bc3cdd44be92fd35742153612369923f75282a4b54a4bf70ad10c73f52f688810caab9fed111a5aac4b0a7aa4b267209d47ec2b898eb92a4b0a3e63b46520a330d8e2cb449a8b242a844e58a6889a4ab0a9eac64246dc289) (k 8 17 0xbf2e4a11fa4d53b276f2d12436d1424bda349282524a9708c594a73610caa0cf41d48d675a2a4942564bf1fa4c8e250b3ad112f9c92f9493990d846897f4962921173491c2a11424c9134be9220749ceb44ca4e5215052a32495195419eef4969629391ba0863ae48da66a2b46525253d11bb7b0266b447eac64227a8fc0d2132ca34bc2156f1b70e144e4cb17385675911dcbf6292150af21324897ec51949d242a1b09214be923847d9eda45885c51f3898e40ae432992b12c2a99c863b54cb3f52f12a5899ad6aea97b229ece44bd756453d9cd8497a7359245a2061b0ae263ae4a911bb0a3e63b46525854908b23ca35597e4f8c94b55ed130a216c29ea92b10b29a9625e5492750aa19092f46dc289))))))))
(k 6 14 0x1465f99a9ea4a3f4c50c5b0a92b91ff9158b0254ae339244649325c5732927a5092fa4ab321236e1)))))))
(br 129
(br 146 (k 7 16 0x54b354949d3b04e96cab3f53389a8a9192346e82c92835928a89ab35112361ab293a7739292ac9a65fa7216f54e2691a368532ca293a26e365fadd92525590ab89a468db245fb2d833119698898d2d2f48d1b4ed5909d2aece1569da5ec153c4d9213364c4d3248d3b46d590a7599824bc4d53290871aa1cc875f9832f12f21d676b1669f936519835f54cab2b29aa5210f2fb5abed3136bb899278fa46d9) (br 126 (k 7 15 0xa6a6a97ce4d94a56d1474bda22c5a66ccc42c587271324f6829a9926c89ec9d454ee721b33d4ee522fc5fb44c327acb98c8d59058cbcb548cab2ecc132cb70a9a6d6eb5a4697b46622f2b0ca54f3446596e68cc57232e4f1b161545924ed516c85dcbd534ed47276a3b44bdb0c6cb4e6313) (k 8 17 0x344137c1a8eb9ddd4197b8539282186d19796714661a8aa9cbdc23853b9cc8c0b32ed4f97956a9d8497cf5c216e93d052f68a464bd2748e731b13b30dc2344ab54d35a4c4c6595a6096e4b6ee344bbad259cbcadce45070abc9926cd368a3069e982c3938a6966364b93455a30cc934cf62ccad428b34c91f2f50c2bcc94f8c64f5434b527558ad534d132586c1051d6ca5534c16185a68ea9a76c35596130566255a6d5898609a22e2a0d54c53468ab916ea592a568b72ada228ec29790e9eb845393e599564bda71315532e5eadc9e3628f3d524aaab6a489ab2e7a579335fc9c8dddc4b97ea4a7b451554ae733b91ca49ca4eb0a865a4b9172a6d4d238d89db051b898a6b0420ebaa2cbc3465ea69925553d50c68d358313286297554f545534a2cfe5e5589ea5eb7a9c6c8dc8e5331)))
(br 137
(br 144 (k 8 17 0x94b0cabaad6b2531748c48db29d9592648913ab1055da559b6a869a2fcc3344d9b0899a8ac8a7b4dabab42c5572349faf864d34e16182bd935cebf3f0bb65e7ea6d5d6b4d5594cdfe1934d2876923ea1cc62e1fe4e956b166d7730e772522e2ccbb35cc307b579165db25561873b45d23206fa292c934d1e1868bb24619a349b0bf414abb27ebe2d455cce565294baeca72aca5aaea2a7a1ec9f5969a94b5c62976539923259ab37fc6c94a460f645b2e974cdfe2528d66c62ac55f0f658c8c5288b4951acd962ff5788b92e93abd3e45c9f2464fabd465dd3b27d4e0e64b9295ae4eaf558334b14b94eff2ac9f48d6655c338ab4a52e53bfc12d9b2b9565893f175d864d355924f2924f234ed86c1) (br 126 (k 8 14 0x305613155128f25266a6a4f3512a4495a50a6a28a97a7e9aa8e91d464a2ab515159161572224ad0a92965ab925b51b08acc94ad94b55566b4cd45465e55cb692d903e90a6294dc2af2b0cb6a24bc4ba9b35a486a957495467ad11aa618a492a96aaebf1864baacaf15eb12eda228c9113b32912d730cb4a5aa8a76d15c88d30c619569d966d56085f8b12f5a66b8bd5dcbcab05eafca32c50e559ae5dd1ca5a6655d5e112b96b9a73b16657c8db331) (br 148 (k 8 17 0x2a66bace9dc95430d1a69af2d28697a9a22ec3ae653acf2f54d6f25e4bea74d50e5abb0d554992688689b247cbcd596b4c60ab651862b069a30e8630430d8298c94af9fe8bd0ca3a2e27d1669b568b4b16f6bd3125ed95cc60a62bd03dafdaa69cee8e15d64c5759cbd471673b25ea3aecafb38d54954d4c5af332b6a68af156bb145a6b0d6b608c32e4ad26461b065e3643069296a3ec334cd76ac9c689926c87f93c371fc52e7ab0912a710e4f8d59699c97598aaac2989a32f12e3bbfda63853d345532acbb2665c93254af477365af1b) (br 152 (k 8 16 0x59d5d7f2bca7a99578b9864fd4b30d339da4626789525592f2d4ab2a9a92d1112a4972cda69234ee86c12468b9566189fedc51a4f8b525335c8c130da214e43cecab45d4354d236cb542ccd37fc6ca9a3646da66b9aa4cd270bba2a6649d33448a4d15274d93363ec28f2d22ad22d546d9248cb0912cb97ec95087f8fa2c4d2bf30c5da9639a7e5152f93a668db249725e91a2e48d99d6b358211b3cde44692a58943591567faa74923699b25c22366a92f69accab35caf075254a5a74c92c5aaa990abf24657b0455aedb325) (br 154 (k 5 8 0x97b64d546c49e5e8db849993f6c86c9933f49d4b46dc325) (k 8 19 0x45c2e6c2aabfc68cbc4bd42d51a31b04ccbda22e4a113e5d95661b45835106a932a1544c197ae20bf7fb04d5a99569195348c47d726acbda3490b317239a8c850c3b0a3c265764291eff27f53978b997ec5564a9a8661a462e4c354c8f97d243fd4348d2f54e92894f4a9851a9d5725d175ca7b61608ff17659cbe36e109faee8aa5a4e4bd715345dd1d3b9983ecbcc4d156b57d532acc4d1c599812c6d260d6445cb14bd829f95330517bdd445467f236c9432beb38afaa4992f749364c9b0cfc5bd619fa876302fcd77f8f661957534be923fca3a77619fd5c4bea68ba46a68a9524d954cc99fd44a6a775952ca39769f9666bccc56557272beb5aa66bc6dc325))))))
(br 139
(br 144 (br 88 (k 7 17 0x35cbf2aca7a5e9db0ea5a4e2dc8fb18d98da0c2dcab35d065317693e4d731253f53957a4e4c497295768da4c46cab584ff9e8d73064a53672334d798a5ea32725da961b2d78d93b9bd0cc0ab24899a46d2e52a9a28d3798b4c5797f23) (br 96 (k 7 14 0xa7abd4b46c14ad92852d55d765b95f6309f5de0c264b7349254c5394687f47d3e1ff5728abb9ff4b46cf697a8c125a592e27abc97aed2746f062dec6830aba734557a7613b57d1457ca64e32cd1528aba774527b294ddc25153766d0c60c39dbdab67d875ed5e3fd7e51939b1a3723) (k 8 17 0xb08acdb56156b2cb52ecbf2c2389fa2ed5a5ab4c29512cd15b44a9a918f2c515613a9f2ad5e272af6299a19a57b2d2f3f57e126972bc8dac255a52a35b89d2ac4d99a9708daca73315db445da4a2d5a6668cd62827d969c9faaf2b4c512e52adcb2a5e3fd272bd2ebb68a645156d5696e5a9765f99a08328d7657a5d772fca50af65a5e8da24b1a37236885fa549d294b5988cd928af286b19475b2252362b8414d5694b3d2842b54a9ed85254c4b5236abaad9613eaf688ff25c5acc4569422b53d28ec298a95760f656abce115aff5fb64668adaee46abca72acbf448bf34cc19a6cb0beb7988fd0af2fd3ecb46e46c9))) (br 126 (k 7 12 0x585592c258aa33d4d49d9af250a29464adbcd3578a9ab3610e3790c1bcd15722e4a96b86cae260cf579254ad2f2b993ca4b0a7a25a91abc5da96b912d5169ad7a895148e6ad127a928d3689625e56d1a258993554f489a69454ec7d21c69a6d274b9274ee4739) (br 148 (k 8 16 0x4b551254295b2578972959653452cbe5abb1a264a5ad304f90e31a8c8334d536597a494d12e5b25352f8f9550ff60ab76128b4d96d2c68b02b09c234551a698b5154f26c5fabcff60a47390c92e4c5172d734d7a2f451aa649adc6baecd39686094abb34db20ad9e92a25c5f30523629a292b844d54570cc4489c25e5435568a6ca62b924692a6262d234c5724c9b2d765c6c34d736894d4e6f25168612256ae2d915ae1344c9192c11a34d9e848af6cb2f52d122c6af77334eaa34c930bf64a46aaaf460abe6327) (br 152 (k 7 11 0x32464b352f0b1304d9c88c9224bf668b0dbd51acce46697e97ab2aac9c22561588c94e59aacc6c494b749906684af20d461a7594385ca4b594a8d0a8caf0736099651aed2734d7e246a99a657104a68e19c972af6859a584b09aad94e4e12c2abb067b2d) (k 8 18 0x2b2af46d3b183270973065e6aa462e579565694de9a132b9b08a6a3697b45852b33d15957922b4a766bc945c8652e53d496b3616ccb448cb09a2d996cd4c9296ab851a7b61608a315bb0ab34b146b4d5d27978c1314893449b8a55d8a53056e6bd863626e97a7b590adc8b522c9375167aa38b1b0b02bcb049ba762c579585823ddc4579465394b49d7e8925e9b8ac9532d325823da9693d4523928b0aab2d2ab6948e6ae11a2aaa7ab8ac2708d99292512557dbd1b49e460a8a8f254f6ae2ecfe8d839c953757d4c831fea2ae6a32aa8fac2d091f92d8d432c253d279e851b853b49ccd286ff92e4c23f2557a4e8dc8d82296b91724ad544bd7266ab2d10b9bcb669b39)))))
(br 141
(br 144 (br 145 (k 5 9 0x9cb34ad364c9314314d14f5c29899acb2629c93925d2d7f99ac718a5a98e689435899ad7) (br 127 (k 8 16 0x12631ccc295a328eae675dc2848368a5c2852e3d96255d3312e52dcd6320da24cca36089796246a6539668609433320d92b70d9334c95d926a714eb38c95baac58c39a6651dcd6550850a8c4dcceae285254c4cd96852a62bb6cb5c5597664cb14e4cd2ee664e4d92c54647d2d41b1c17651ad662638bb2d4cd5084faeccd31ca56899257c5654249a1d62d32ca5889ea82a2b24a0a8ac12c63e29e92a62c196869a1c9729cb73044bb3542334bb28526b3) (k 8 16 0xe14c4534933c8934c51f2859224d432cca535d325a579b296d5059f5dd632ae50d3ca5143454c6d62af7724ab6d04cbac8bb936972cd454c4d79a896996e135e52b71c22dd366682956f310b9ddd6eb2962e1192cda681c93132b84912953e1b26492a27d8a68b8464892cda0847da29ab8579586535f2c26882648962983b0a84d916e5d962d16b84c9929cd844c8fa34a736d2544cab29cb459a28cb30d4b14822cb224adb499b45c208744a9eb324c53d666be4c32d0ed3192b4e0e632f))) (br 126 (k 6 11 0xc11837958652b924697c9c97942d734432cbb4be4e6bd0428db2c0942ab8a6b44acb0436a66b94a56e2c45e96eabd654baf86ccf463ac42e57735d6f4ba9859aa6d9344d335e5e1a33d4be4731) (br 146 (k 8 15 0x1fec91ff594e43259a9cd152735c6682f56e91b34535355bd2d922d29cc7cb0913570c7b4af563311ae19254d05314e4bb966988a35169a99d64a699259a629ccd56e4c427d82a6a629fd0498a7335af9314e425eee989ae9fd04b0a834da98c12b4bd166a0b145bb24ab2b24c95298a7264aec98a5a5eb5dfe4c646e117635ea613ee12634d54d45afa46d9296ac9822acbb1828f996b7708bd47dfe365af29) (br 152 (k 7 17 0x14d68d65692e447cb7a5a7a66d4c304a3ac90e4a8e12e6969ebfc304e13467a66c8ca5b0652eaa644c9a6a6a385a19e85bcd1a6d654b4bd352c2ccad33d515b2515351d4cb1dcaea1493d592f4f5350a5a4541ae8836867a9ab2f1e12a3eb64c12e4b7c08c9304971a252d92b732cd331e3e35cc73224bd927518e659ae28d72b75eca4b1) (br 148 (k 8 19 0x12264a82a7b2ca2c7c91cb44b496d2c8550d2b28aa6c7dc24c992548c8b52e12a4baae682409774d47091a48a824c992cb1c254a14a0cb6f22872d0737fa4f1f60b14a798a3ba56568baab2a5902b9286a7a6695b88b932497b6583a08cb23e65ae48fa4e65b1583550a370ab24c92d32d82549ae35d4f5d496d654b50553176659aebbab254d33a7cbd7253c9b294e1196d7448e135c6598e6ba1c70ab2a79726ba8d5b61070a4ecb141a6b651f4b52a2e4e13fd272ecd31b2d79785b98eb953c7326c5b996e116ed751b44115a2324c53049728259e5e4f956a9b2cbb0ad5e8d1969968faddc229448976bd4b4a92645db645d9b2d16b836545658c92f58f230a52eda6659af2f938a2966c52acbb2f4b7176e135cc710ac93445d9925eb65ff3d) (k 7 14 0x5847d156c54f49eaaab0b64534ab48d2fa0b4453c875853d9799a9392791860a82b8ac2b94f5ff390a9b2ccd132b4a72c517a62a2423e5dacd7360d3397aa6b925e52ea655b46c2089346b2316829ccbcab0d9a0d4c44bfd239e84bd535c952669b21726bcbd124bd695058b612c2d14f70ae1))))))
(k 8 15 0xa4aaab09524aa7b39182509a69ecc460a5ed90cd1e582978c53356ee118e61870da549534a129a9926259ad6c9193615b8a6cf561524a6912d1192499a261947319c9334dd395d49bd1457946398a31cd8e598ad61d3462a73410a6b1cb79994d4cd673b60862d5cc90b35691e51b4c51adcc329e5f210cd5bd4149d922cc7b51d4148cba99266b067204ed8f6b59b2452577afa5e9da82b11925358e61b06421479cac42675f649a69aa77214be620b157b04bd15ec502b8a94ba73575bc714cd66cd15357a9c99addc32517251459ce56b5855a478639a7395194d5ed6e29a9caf721139519874b49d82192d3978c734e4b29)))))))))
  · exact (br 92
(br 140
(br 145 (br 152 (k 7 14 0xaf28e9d95f15d33a591b4cea76d306b1b328d8a9d7cafb6da415d3b2bd33b696dcea53511968f95e9de54b68b6d2ed267529a8e142a66d62e968da662c68dddcc759d27d08c1a2697e57a210ed2a044cf429511bca9753ddc91b57d33b88cb2bc99c7f135527232d3ba8c74a9b0655ae29494b5bd6346cdfaf8cb284ae57a6647e3b5d) (br 80 (k 6 11 0x2378114fba913be975c2d449fa669ddc4a78d59ddb49da276913bc0ae2b492f2bd334dd3ba8d9465a266c9935d065cfd634cea31d) (br 104 (k 5 9 0x1395749da724e63a1ee7a7d2961ee7ac1a5f550a3579b36715e8f23b1f) (k 8 19 0x13f4cc325873b0f65ed948fd75294e51d27a9d93d9fa662ab3d4ed2f3174b5bd635a4519571bc091fe09534fd3327781d0897c9d3b9ca3a53d7d94a044e529b8e4423d96639861f46b59d7e18e996493b44cb38fabf324b53888b1dcc194b95ada7d23c2224c9f26c952acb3324b51888244c559ac64986559f48f59d0218f3b27a5fb2cc3510df3c956126b32acdf2bd9253ca5b229e91f2747596126b332cab1e5b291)))) (br 139 (k 6 12 0xbb26465aac2adae5e96e5f9aa23d1f28596a52765854b29626972263892289196518a54ecd789ddc52d964be2769) (br 151 (k 7 14 0xaea846b98e2968fb24b536453eaad0abaa11426b97a6ccc5671b4ac284796a9225e85197f31544b5639a2e31512467e4ec7b988bf52849ad566c31664b8aea7e9709f4fcd94baccbf37ce328cc3bb86fcac4c53dbd9c68b1be71a673b46cdf1314a24cdf36566988d737cd12fc9f324c3a58d918731dc8b34c71a2ccd112661cc58ebb) (k 8 19 0x16b1532de7a9f93d98c6c93ccd370e330e6264c7c57e62bea9f2b2a66a8df52d6f5c67a4fd4b0f6bb166df30e5a1565bd4c2848e988a9bd8e6449ec38ab225da250a62d530aaca7ad094b1233dbbad3658d93d9ba726ac734a6662ab3f4cc99987671aaa9986554b4d26ea5a6cb4b131a5a673d8f93d14aada7e8127e9112aa127e61b464e4a46fa7f1395cec98a9e55d13526565d4a9987139f86f8add44a8ae331ab86fadf514b5499fc4e769c89dc4e669b89f30d3b93861d9c9ca8e3f1d0af5551d98889a049113f899969da96a13441b5c689987319393144c894fe669b8ab2631314298931aaafc18f6198a525fd3fa8d2e56296cb54ca3051cc4d13c942e34ae3f47))))
(br 141 (k 8 16 0xa5ab33b12e5ddac5bd7c8ea7d2f23a9d8c557d532bf3b14689c752e57d3b47533378e335c9f32cf32d04bd2ca34f59632d6663c8c196d5438c732d23498bb304d74fad44b96a22d6e4b52357c9f475964ed1d4dd76314b15e84fb155f608cba575f6851d6a89db14566966ae8537475aeab052f42afcc51d5591d204b8a865a2ad271dcc79192db0b644fa3a27658abed0a3b3155858a7aab4be6e918ab09f98cb6c2d13245869ebc860b146d9e879645975fd73323675e44fb236156d431ab2b15327cd59ecb55618b3d5e463cc4ab9184bf033d5c448cb32dd23792b2a790e8ed859329) (br 137 (br 100 (k 6 12 0x29a91cb43eac232cd42ecfaa18bb3d27e284c5a6ab2978a5a5cb09b569534508fab32266aa28d1584bbad25996a9fd467a2c2508f2972253f2cc50da63b49) (k 8 17 0x1c481294ab556a2bc860d66c2a4cb4790391448196a84556a229e651b5425665a5267a2c63abf07327d165ea065197628c61a1caf2acd5304519aa579824993e431223893a4dacc9d93b51d795a63e81a934b5a8d9182b54b89f1826292652ad54228c9357c2ad7625e736457baab6422dab691b34b15eaaad2a5b8cc3186b4a96df5f8a5a3e9f0bf2ad49a68d538d27530ab24d491e69aa997ec329630cd5af9438eab21669735d67a9bfc30c935a862a4cbd4b8c33555355cee5b312962fc6aacce3314c317e3392e93b7e63231499888715e99132551b49514d304b293e97a88c790f3b1034d98953534c3a4aae5a292b4a62ab3c896d443ed24b4aa254e5b315f896afcb18d993cc646d1)) (br 139 (k 7 11 0x27697296286862fe664b656d912ec9153a59762568fd2d46499373268699ca429c93a6996a1a76998ab2d49da5d7650cb1b4ce4578af52ca3314df1a293a76a8b2e724e5b229e2aca35797e6fcf437d2260de65323) (k 8 17 0x1375f887144c326eb3b06a3aac59cda99af5960f250ac54b6284da9658aada3313241625eafcab989319e855cc53d59b6458a5e3452f2d455ae2bf988d0aad6516371264a2d7e7a5dd3795ce43067a9b93d59e6237cf24c57e64ca4978a54fc68a7e95cb471986658b0b232b96cc57e1494d54396c0c96cad3b49d565b45f962b3a0697cc5422762fe5697cc56a5852925e93a77492be58cad9229f030e3a4a632f1633bb4871bfc71cbd2b9b8b3af295a86d13156d18e37d3340d7e40d3b5895d4b49dc0c97b3a5f3126228f315fa5e3652f9bce6471d12952d6d25e96cc527818ff4bd378e8c1344d9206a5bfd1d4a64648cb328e94a6a97c0cb3a5297c74a5a5e9e966b0d2592584599866b98e8e8cb81cc4c1324a5d256a0af48cbd304df71966658872f60731325431f)))))
(br 140
(br 80
(br 152
(br 174 (k 5 9 0x12324ebf17ea08e32ae474b0d3346465596e8dd9c91c4c345c69b8bd34c6be0cd157e372f) (br 142 (k 5 9 0x27d7e27d765ac4d372672347c718d338cbb636a32f) (br 150 (k 5 9 0x5a571079a592a908bb1aaa9ad4d12f62695cec69a5660e4f47) (br 194 (k 6 12 0x2a2872eca3aa2a324e2eeb59aad6c6d339d855966719bebd91d2c1569b2be4693a22bf2e2af93ec4c84a5b02c6a8e35ed2246a32f) (br 198 (k 6 13 0x2f5795a696a8a9f235c4b71892dcab26657a7edb47177a592a0f6bd346262f4d246a42d6cec5ad61a5d046b9b32f) (br 202 (k 6 15 0x1893545eddd712343cdacaaa7c15f6da3aac932dcaad7c8992752d1391d4c2ecd12f626b3a433b169184916f6969fc4454cd536581a88d744ed2908e39fa4f2f) (k 8 17 0xf3892977131257d712973b2e251128c0e85a9445695c4822e3995a4f3cd1b16668e9798147c89b06a5cec9daae8fcbf42624abaaba152e222cf274bca5c6dd57346aac3b1a08cfe6521b8893e05995443795e51a7e95dcdb49da82a3ad248ea29bb724fd51d8a43c52964fcbf52d67a08c5abe99d2c6a97a5ac4d67a391317b4b918a0d2e7690ef4a0a3ea3a461046a9ac952d279a58919c636a67272bd7e02957f6d2f6e34754c932e33b48e26343815056997a43b527e55d2e46d6955d21c0897b54d73446b93eb732c699965faf6966f89f4bd77ad05bdc495a6eaba38bf256b724c8da26aba9865a1c659e4954ac65cb5699771348676083c1db5895a45b9773b97e9448c4ad69693c9460d59da8e91895ad17a6c9a279898b8b72d6d1d5f0afa3d4c93c457e625a135b815a420edb5197a439d)))))))
(br 142 (k 7 14 0xb32d4b72eca93552534495a6691a2ea31e455b06cf9414dc65cfd339192393a2ebf0ab2d4b3326465d9c7670d5274b5345a66b9925b8d5275664ad239b8b52dcd1719772f17e719336a9ae355a24cc54ea33f52592292d55a8a52cd7713) (br 107 (k 7 14 0x13c7957ca58f317506422ad1b43827aee5e8985395665b4c932beeea50f62d4a332d0e4993e971135596e5796a2dd2128d973f0aacee36a0abe1ecd52dc879792f2771b5064246d5f24cd527cab54d1189946b3) (br 147 (k 6 11 0x324b526c9f9565055d4864699afc4fe265aa7699abd1b0af2957e5e9a2e308bdd57e17c7332a6916a912969690b2c1ee264d94abb) (k 8 19 0x51a42b3c8c598da4b8b3919122d4d92f4d12ecd61ecd5246599045495a6896e469f46596e69438b53c821d6653926d32acad25cb72ec3caf425576d912a3c91b96a922054146cd52ae42cb5292347c5ba2e919772157cec4ed5351d2fad93b4be464ed2f598975a53f1572310eb307bada7e91864ced3359aca97aa66a904559be599765f0d59da92a3a669b2664fabeda2bc97a5ca4aba895a49da5f231a657cfcd21aabf042b4d1b649c6ab246af2b45593a5f923485aab312e27566bb3e859956c90823caf4b5364d14892d25e10ee323cab2cea24ec972ecab27d1748e4245e5ad33654b13)))))
(br 100
(k 8 17 0x48cbb12191a2ebaa7aac941544690b325e3691a565d9ad5919ead966baa7aaca1c48cfa46e3e47d67214da5f3b14b484bf919239d93d52d212fd9632d2f8d977272462ccd12ee5eac8b35fc742acd12aabca9cbf1a25f9b6b62bcbf44893a5e9d11f612975324eab46d9e2ac8ea5ed39f817e7d5555647dbc93d4cd59181ec8d54e3625d562bdab3b48c21636a89ab2f59c4c558a92ac32a74912268fa5f852b289ddcf62749128832cbf4e922af26c48aac5faa438906658b2b59187f22caf31d66c3)
(br 104
(br 152 (k 7 19 0x4da2661aac4daec61936a30794d90e61adc28d8d31c9b91a3e89abca70c35594e5f8889266c996ab2fcaf2eca217e65aac65aecc22bcbb2c8ab2ec61a469d9e459c685da5e5117661c293f4cd39565518ea742969eb2d565386724ca332c4da557644d5e810f2908634ec57944874aa14664d52053658d7948586438bb89824d866bd553a8d316af9068e83c8822792a909471b4ad2f5b8ab5395e33d8691) (k 8 19 0x22f1d23f3b46cbc97f1316e5f9864ad2744d1b399279ca9e6591d2455946c55a365bb5caf187133d8899a6871a73b24e8da26ab0c86195e46d6e5f9745b9cc93a56b4ce493b2d4f13881214a92751d1a8a72bcb721c4ee568daac54b42752191b38c4e95256956c32bccb226bf18657adca33f2262ad132bcb72fe7e6d05b97654ced36488cb2fcbb8e8e3578bb2bdae29e4faee2697051aad5e31d532a4236be43a8c41abc3b8d62a49131d5e28d1388aad862454f28cc32bd1d65889a3a9d2148d2a57f2309d9f4486763d94f952368ba46559065fe05770bf3e8d647db432e4e8bd6465d3d3627d4f28c8fadd22156e353c5d871aa75559e4f3b0e393ccc9dc8d1f6188fccd3b18f238e888a771b24d330a929daa55b0dae0774453a8d956bb09d234d53eafe26cf))
(br 108
(br 84
(k 4 6 0x2cc8d11a55aecd515a5992e55adc57a26bf)
(br 94 (k 7 15 0xa529c9b13b48d176992e55a1ca597469926790892b5561edad4e94745d5f4788a1577757e3612240a5c79a9b12224ad1c6ca2ecd31309d24c9f11ea52b5a634ca73ccbc899225694a57a8c2ae26938892b55ebf) (br 86 (k 5 9 0xf24392257cec33c972ad46222cb27eb73c93343b5c6597e5dc9c4b9264395e2ad762ad7f13) (br 82 (k 7 13 0x16e5d92f4b1665796e5d92f3d0b335c8f699765bcbc246d359977132345b9e44c5275595e899795d86124489aac34cc26f20d669511328c9529d765796e21c9508fa0a22611766f599f415d4f662b0902c7558574ab47662b2a5b1158491222c4a0d6632cb344d5e89) (br 93 (k 0 0 0x0) (br 72 (k 3 6 0x1a6b329cb72bd27) (br 78 (br 64 (k 1 1 0xaf) (k 6 19 0x11d4a41565b95e510542d0e469b69a147529c2895db67208218abedcb428edb585bc83492ba1aacc43485b66292a928928e044adc498b036116e27cb734d4426d662fd46539ae6598e71)) (k 4 10 0x44acccb28ca72ad27157131024babc69))))))))
(br 84 (k 8 15 0x12aa55a4a090248ac33f17993c8cb313617e4db8cab2ee4e2a72706f2d64f3b28293ac33347c4a57993c8cab61896a04c8a44a3d849fa7691a5f118993348d138eb3c5596e1c694cfcab5a47190256a5255c8cb3618ab5e976df1562dcb51e4ab678cf586d22ec7d1767152913274234b65dc6c3e9bcad1c42d90e61ad4ab5992e2ccbd44b5c5651da08294936196e57d052a0a54a9366b94ec32cccf2464b934b588902106c312eb3388b520512d5) (br 76 (k 8 17 0x599ae4451238cb335cb24aad49b29c6badcaf0811027d26ca716ab31c495529c6bb37c499367194e4a9114b47d254855995e2222d95eb306938a944be4288a256ad31ae578af0811a4719090eb512a51aac970fa7952b1c5b95e11189b3c955d9be1aeb32d49b2bc348ee57c4c951e5a61e47d49c871665590ed72bd8ead06b44dae5796d5295a0f665082892b4898bb4ad136b8ad6152d52cbc26ca32bda75327e2207b54e224f994a5b89510d337e26938b36be046b9a416b510e95a3ca94e21132c88920db4388b2550ad1c6a2c2a5aa5408d713cdf49c296a235f22590f2ad48af42256a5593b23e898b642a47214749994a4d9af5159832ad55ed5) (k 7 14 0x16d16d0658679224678de3c96e619058518671196618cf37cd72dc67b0ccb32912b50cb55a265395e5996a1e4b51f5866fa54194c3674cb25662de9125b40ea247152a744b55dc28b51bc831e6aa0cf48d063792e3cdb52d1365b95e4b8f3552c89b1b4592695d08a26a62b0abb6d4b512bd16e6195e57caf6584b9e4832bda6ad)))))))
(br 139
(br 148 (k 6 12 0x69bfcd7179649526091d35ec2c50a7c8cbb34d59578d3484c97f896926659b32350c2b5971b2ee4e6bcf451539919fe8e9af25) (br 136 (k 7 18 0x8da2690a5b69245892a44bd232c6d254b32b8b1226e95b66a2ac959909279c9214aec2bcab4549024c96233ccb35d5a15e6bda4a9265435524632c7f2ec95b4c69abc879d8af50e4e1a5455855948450b3ab0af32d898bb33cd3225aed109cb2ca32ecd35788f1524caae261a6489427b1a68933daec5) (br 156 (k 6 13 0x28f2513b4b8b4bfcd7a593b3d93ba699ed313b35ccf69d0ca1a76a5a424ed4352ccf535b2cb1a7332766bcac588d1364a37fa42486762bb3d5564f23) (br 108 (k 7 18 0xaccb54d191a88821623ed6485688b232cf45c4d1564659ea3b8513d25b515a5a37923a6b9c4c89a24f5828927a2fea258a548ea84409a2a692a44a8a50db4ac9519aab4345815459e33d1244ccb2969da37594dd822c454d4b8999751474d7b49134dd4591c94ac8c99e895294608ca68d665a44d3b35e4b61) (k 8 19 0x197251a72d4f492a7ab6a649e8992565abed64157134b8af2f8913699e7fb244b99f1d0d19eada0b148ada3ea3b894485f96e4291a56b4425da24ec953d1a25296a7920468a2425ca56996e5d97e6fa3a6aac46899e52996c1b48c5354534cf25d765796ed116e5d9be6a98a8e922b112252b0532176c50af4ce6e5f8bba5d4d69b446997e609be5a8932bd8ab1ac8b4a4696e14acb234d11f4dd2e67982122a144d8467a46a693b4cccfb0db48eab296a9ab0b14356262bd1f7f8d59d94b93cf43fed250d1b32d8267a4f2564c84a9)))))
(br 137
(br 144
(br 145 (k 6 14 0x444354c550a221a661946678e65f9aa696894b60da49aa9ab694753496de66256a7a890af34ccf688ab51d276295a991fe6a8ab354ff6894227aab3fd8ac9) (br 150 (k 7 11 0xab1334d564559aad118ac10bf2eda2224c529582cf0d167ac31119f3524a6898215ed13053d4953219f1b0f68eaacd56499b35565accec4c491629aa4944fb14d56083ed24a1585254f592ff0bb60992c3) (br 105 (k 7 17 0xc928e2ad4e6b9cc4edfe318de4389d916ff4aebe5593e67a5c44532266b2346923fd6146d92bb186df2be2853347e6a8ea239112e6fe1caf8a4a4b3b4cd2b5d93b4af025454d525254ad2e495bf7d0e6186d729ca55d8ab9ec5898a57aac9f4b8c36fdcc24b47262ff508ff33e3e1a499344508fa6ab267650d3bac8509a33b566924ed2b50e234b) (br 165 (k 6 10 0x47d49444224999da925362242aac292bb55a8455d124d6f255cf288ab2a4afc1ab7759d579d93bac86915559a68c547ca1a3a6ac9) (br 100 (br 185 (k 4 5 0x2eeb3cec9da7f47156499875f) (k 7 19 0x46d3f1939da6a9fa5c8337c9f9bebf12e95916998b3bfd615d961496366fd7c9dae2b2a3a9a93fa393319755d47b7b3259dfeb0aed1b37ebfc313f57da2629424d54792ee4558a14953a4cdfe345aa8debc47da23e8ab27aacbfd1b6296d675424d54792e942ad2e4d543b393f4ce8e93e6ca8855a69fe8ee44679337fa8f870656459d5b5425bd5746d3f4cd2b6895951e4b7d)) (k 2 3 0xff354ab))))))
(br 136 (br 150 (br 152 (k 6 9 0xe312a469423c98d5dc9b165836915350ed2a2a9a536f28906ab0512315a35919e2ccbb4a922528a2a257ad9) (k 7 19 0xe348cc312b4c942ab14f1655b26e8aa1a96a694d38cd546ef22975947579ceb4463d6321ed2a68a9a28448d2d48a98eda5a1644476d248dc5b953545545996258a46ce3bce14549320954b96a5f956a923655aa69962834883a92457926543551a2448912954361)) (k 8 19 0xb333d123c9b33150d3f46d5117661aa6a6cac98cec98aa22854954531aaad44fd455465e49d5d5154d5453f4aeaa37d454fc509b2c4ab35598947206bdaaf2f4fca2a7f1db48a999e61cc45357154e634724f435453f15661cae96bf0d95655552676a88689b33b8e85aaad3b28e9f33c27cab509a26cda4afa769fa8ea6e942c343aea9b9b644526be5168ebb99e61e1c5267609f356da67de55b5bd61afa8e33cc351e8aa6d2cac9b3559889dad65dd145299e35ab65da76e3262aaa8b1b292d59791d4c54d63d6b5dd3b2a32f30e56d306968aaa47d431a36d0a968a84c8a8e93b1428471a3d568a6141533c9ab6da5a8ea6de459d53b689751e8a5debb692ba2ce8ad998898d75458e8aab0b6962579366a323)) (br 152 (br 108 (k 8 15 0x2f45ea25911562ad7614e43aaeff51e9658d574fca3d2ed2bf1272a6979cca9e457b5fd542c51a2fcbb3442eaf6b1b48bf2ec23ac5424ed334d5474f74a234a11665f9761756369cd92f11a8fad25d15e5ea246797b7bc39715651dc88bd1665d97b3b4d547a587364467deeaad30f66a88d1a577296d59d8971aeff49ea6176a12963b2d116275452ccd533cbf112bd6994757847556a2a1ec6156bf304bd33e4f23) (k 8 15 0x2acf2951564d8bf5194e3155e892343c8bf2ee9691a74a4a765e83490e4d966891c56a2d3496045b5542acbb679a3032bd7e625952968da67595c42d4a567956355fe61d3411389a6d4c3c8cad65133b96844a765ead34b2bc4497b2791b0455912578107595e4bd55d2c2e259ceeb2bccb444c8d82910390845f95e696aae22fd6952d2d5c6923c828cd22c83aeb5123cafc3d9aaab2bc5255f5a57e57a4696b04bb68a8437e9657da647d279184f97e91b44c11862a90ec5123af903439239d9a4175236892a59b4857a3e9d92f35a9aced47b4b4c59eba93c8ca395f46dfea98bd919669aa762ac59ceed34b4488195e344899d97ad3112348ab9d97b4b556b2b1)) (br 108 (k 8 15 0xb32955b4fc4bcfa52a4a9ea6ac129696b44a48a2c8c33d23a2cbe4a28545345499a991162d15b44fccfaf96f91c963a4bd3b54d359ed44a49a2246a1a5ea2b235192a7a325238ee049a92d508e24b5a212591a849ad557d26a8ecb6a37925a9992d5ad654ed3349e92a3a6a2932d48e3b7109dc75351e742c89a14953d4d58225aa7a84adb892d68868cb4a2a5f2551d350a1204b192c76a369149929519a93554d4996d84294c12bcb32f65a2b4af2f492d85512c458a7e44b45a652d551aa7d2cd7e18325545611254d53d608a249522892c59359) (k 8 16 0x4b43ea7aa2adb6927ab4e249aad2a2a7a96de4bea9696d645a4fabcb3ab0923928b4d5e7a57d238e8ab244a12165ac92a238a7a214b56284f94e8d2ac4951d64a74ad6884eb44c52b4bd2d4a53c85a97a5f985995a425aaf33d925f8ab62b451223a3eadb512244953569ad2a586b9369aa9aab2bcd54be5ad14c8a5cd49fc7497cb43e8559aa7d9ab522d2adcd53fa29532a66ad3535349451a64ab68894fcb4ac7918eb24a5508a15844f6be11aab3554d4be5aa5b455226b4b4f461a9a97cb43ea5ea6ab255471156479aa7d154690cb455666a2267a297591a49da5f45277a992b258349)))))
(br 136
(br 164 (k 8 14 0x2766b8a9b5d328e9a2d304ed42d352b8c4eda65a982c3061cbda6575756452fa0a6e4749b53cd72d452a3ad330e42142449531d53cc35f857edaaacc6972b0892b42ed43454a54a30656344c10bf52d2f50a966225ed1305861125f947315781572b4e6beb4afc54ab3418ec0c30c2a5869daa6aba588751d2f2574b1a252b0d7e152ad4c429aab5490a56b44a58bfa9a8e97a86822fd4b2b2a5a9b3b5dc81a1c9f1c65597e5a976cf9bc9c48498a8a93d2d2f9b8ad25e4993ea12768ea65a71f) (br 152 (br 80 (k 8 17 0x1ae2dd4752d0e28e0d9515e6bd7c97a973b0e3514ab52852b4d6a09719edaa52457a5b98217aaead2e36154f4ac9515695a4e4dafca3658609461b5625fa6d1d6892f6b8a3254b125693abebf4bf3238d1b35cabb1ad8db585474699368e9af69c49e4d2abe91849c6b6257ebac2a3a968c1a6ac221cb11e4a32fc5f96a5e9aa22d96a53144393e9da3eaf47416ad397b5ed258d5757cd52c54d6151d584bba7ea6d742956251a9648d7e97da77228a96da5615375225e5f8bfaf92746e5aa5d158d474699539195321d674ae976d5e458d871289) (br 104 (k 7 17 0x2aa510a2493645797e919a46b986790af124d9aaab2b48b23082eaaca329cf29d097ce4794aa046c92a850ab6394e57a24408d730cf2148a33487935db22fd120b2c34753a8d1232fcab4d9418e8ab2fca6a7723618acd554157ac45f8b19cab25a45fab2af2c512c50208f244a35366195e29697da502c1) (k 8 16 0x1f42d4ab274d51652a2d4a338d8b5906ab2b596165ac0adaa2aba4b7522b2afa8e91cb55d5b479bca2446a6f2908d9c9aa0f2bd0b552a4e3495ec70356144d5ab551216a692b28724434d1f5796a48a258a5754d08d2d5868e937391a452a24e2b10bf2cd36578cb488ab2cc912dcaf4e8309223ca544a96447496b54d734ccf558ab4b56649d5957a254a2fc4397e97a25415e834cbb234bfaa8f29b4745da5562d904d94e7928d2e9794b30d2f28cb32be460d2a9a8a6aa52a55f8528ba469e55632c237166156d2093b33d069b11a6d0da7d57c9696a9110e519624fabd12112acabc914a58ac1))) (br 104 (k 8 16 0x96c9cbcc6d4b23a4ed5e61c8c26d4b91a5ebf236918919f48f2849da1e4e33ca2c8d3f8e8a2c8c93c0d5e46d2f54cd36bcdc4be5aa58af30e4648d2f5f88da5f1d19f272461ee065babcd79bd6c8dd8491a766194b16791a069daaf3793a5e6b82c6766bcde37551525d8a0aba548ab32e4e9da9ea2c8d035792d52c595479cb52bc8d254c8d2f61867c6d2f6bd0c1626c95341594b2cb5618e89b21e4e5d4a396f214bdae48c23a31d052d5754dbc9e58927e91ce5872b296a1a360b13d98e5395f3b27d2f35d1d30da62973b27ea2c76471f) (br 98 (k 7 14 0x4ae5a9926e9fa76b089ccde5e2a6568f8974b495afca12ac4a582cb93a1c4c8b6b0b1b34d4340eb233ccb29e4e91137614615399bd15634ed550a335a7665d3e46284b54b5415554f938a12d4d38fabc147431532b559766592f1471f4ada6d70d32acb59cab224e9fa4681a56bf2d4ab549592d522c3) (k 8 18 0x11f40d2b624a92428faca47ca32fd03a286c8d3ac9ae61cbca19872326e90ab26bc6c9ca8291c9c91a068da4f5b58435e6e5f8af224a9266474f1866bcac4e5a6508a52bcc391a431fb689197e93a6f45564ac9b35114694a56a8a425a97f61c2829f236be4e579ae6c8c335e72aeaa2acdb6f2ad0af568b115f910d248a54522546a15b2730cd7bc86919e9936491162409224cab48251559b0861ea4619af795849a5b559514910bf4aabc69982c32c8579ae9515e6bb64c10b24ca446cad240d84ca1a493d14911a6d730ce205238aa491a64d512f4b94635caf30da6558af5fab4fa35cc106947d5e4bd1f6bda435cf3792654355)))))
(br 129
(br 141 (k 7 14 0x952341a73d4951d6cd042c52f5568262b242769b3fc58c7682d10cb55937165795a56e5d891956acb2c91956cf12234b158248cc50933ca5e44b45425642ad36d130448b15622eccb14b41b428eaac8eda455d544ec9f33d2f598a55d9965eb4c5d96e4fa5f37137305666599f236ccc46a98a4c8cb9187fcf561969a615ad3235236c99329) (br 143 (k 7 13 0xd352d3716b4acc397a96c91629798a30c4bd929b9a6ff19269a5f1d49da33930452a3a93b642856e28e9ecb4a99ff234dd82097da57ab8a9ad31129cc8c6998262a7337588bd2cd2317a65b4db33124e18331918972365a6994b49d9329) (br 145 (k 8 17 0x4f49947468a4a24abcb453db484f579b4a3ad158857a3ad10ab23da2b137d53410b3a6ebf2c52f52e4a14530ea32515192c75a2c91279ea3a0cbbbb0eb3c764ad90c3162579565699e61bfc4b67b274ed1d68897cdcb3a972564ce40f21ea83795595e0c5344f2a0de48d588bd3145599657b454230c57986c50bf2ad62519862c53b1a45957b46d219661a666798a7916462e2434902588ab54cffc4a25822acc52bc345a64f946559665f97a619be62ac6722f49ba4e3e85e99c3f27d9328cab4da3abf294cf1569bacc52d3d254bf55b2db33118a29a62cc4ad2772524e618c598cf5824c87d254ad262afc95b24959329) (k 7 16 0x15f4b49792f968d12bea1648d169d2469dc4a4d84292b0cb5a3591594bcd5968d128592a9142b0da45fa923cab225cd4992bcab2a4cfca1a9ea4b3da341064a5acf224972b33f688d197ce4496824e44ad394956d9fd05a2b10e25049dda42cca54fe5f4950949565122fcab17ed368b646292a2c2c934d41929416cca458a523445894ad94a682524bf5665b31))))
(br 141 (br 148 (k 7 13 0x89354c52f45eb04994844f4bd60a4b231568f8b72ec528e262b067a908c1236c32d34c34c4aaae7a296d70a2b5d5741474c148e4ad92f2504599565d98a2ad12ff1965dc9e7a2828eb16c22b2ff4764ac917a6c8cb2f4d9919a731) (br 152 (k 8 16 0x11f3e8b25098ac10d32ecd21422ca6c34942a560da46098a67abe2bea6a3b2d16ecb47c4d9af691968fe24f2d123e1a2344d2ff1765e9826aa6ca5b4ac462893a3a48a46c52d4bd3541a5fe8e94ac758824596ab314b1689534bd3b1965ea772357c26e9a9dcb5376644ed534dda582890468b2b72ecc52265a69865a24659129131556166448492251a52cb414ae354d2f5732cbd0a344ad4af98aab6083bb4c2ee76692aa932f5635916e5d94e2254a4a851926b732cb30b724d46bb2553725b672832f17668ac5422cccf9184f4a34893a58b44438f22ed4658a845190e2bf4b28eb29ea246397658a55562855f2551d12d5054a4bca35093ab329cd114a4ea4acf0af90a9d5596610a891a4592554a30b1c599a2b10a152962bb155144794b4e221d2f44af5a6d9) (k 8 17 0x2849e96297ab32724e9124aff2949296e5da3a28291bfca0a458a6a8209418e922c5584629966bc954224b695855918a8fac292bfca560c84559425d93b28536169968d24298b3d645615544f65b25285fe18ab18e87d1a491141565ff251594d64b612c2a110a8f94269976c514f4d4a7ced2b50ec31d90b244d5fe5e5ae8e93d4b51d0a94f485b9aae35e5a65de454aae65e244eca17f9214ee3ac9a09752c4c9b893d47d550c99ea3e9294349682ff514a6a5e4b4692a682d7b491d35c64a3b41b09675553d19653e5b1d0c9679829fc9c4865ad70ee49bfeb2d10d39e8d792a3a344c14965a4b51a224b1648acc942c9a33d15612243aad965097727166a6a7e2ad9ed71233267a96bfc0599db4cbcaae7aa52b31da08d75b54f514286d08dabaaac836b91a64d645099296bfc0b3419ea96c2d9))) (br 142 (br 104 (k 8 14 0xbb4b8975192144831e422dd7f495467e4b4a4d06632b2633312d50686998bb254a395a3ecb08d96a8255992c31274b8996254249d564e682e31fe8fa5e9c93347cf62424a90e5897e97cacff47d2e5052b47d2f98b4c489622fd2f648b14bd3230c791b22bd1f36722b111fb3a8c5bd47a1ab69bafd2f9c8c917e57a4a58922d9286ada6f39a096d504bcd4451e87399084cd7e6396297b65892243ca5b399896728d834bd5323) (k 8 16 0x13750d2b614448529aa62cacff49e92a10a4af2a195d8495a3e55d4f50d614ac3fe56a1a6ec8ac3212f2a7a3eb0a5f396292f2c321565124ec50a7e97cac2433f4be5659a26922c4bf24693a574113991a6695d45594bcacd264ac917e49579525612259211349586432911f69a569d8f22672f49d2b1622a66495663afc4298eb1a8a669cc8e4a44b644492b4dcffa481a58a2c92b690bfb4a2447e469bce497d6562948a31e41e4b1a66a12248d91a56bf0a191cbd5908951a5eaca945d93b4ad2350ac5b331)) (k 7 16 0x193394c41399da66b1988b1314ad689923469264d6309b27d625296b4b4ce4294b4c485a6b5a8c2ccc16496a26252ac4c94a5a6c34ac9898a618c52f4d52654950898a4a62cb4988f24c98aa12d582548d368a52e30d330da25e452d6369296a115ed113b21d63399885eb4db232579305254c65323)))))))))
  · exact (br 127
(br 150
(br 92
(br 141 (k 7 16 0x35cbb31c31cc1354d7988b3334a72ecc735e5227ac735c63a7acd9c91347c51cc462cf5c297166669b216697639ae6f0d75d9aa6098e504e11af3118b3d4b9e46bc8c2ec59b54d798852aec51addb235cbd16ec570a8429d5711e4ca5c9e936b75984d92e7b2658e2cc3f284959ec995db242ecd9304f631f314a5272969ed058a167874e53e4cabe4e63aab) (k 8 15 0x226999299eaec40d234acc75f9665a95623f232ccbb4ace340e7218ebf2d4970978aa3abb52e5ea306698e9748e5e50956226bb648c92f4c7336729910331ce330ccd8aa560975d96655b84e30a53daa634a8697b64cd30e262cc7938cc32863e142bb26d3b4ad3948cab38e2ec104f1853f2668fa9291d2c519ae5997f1549c91a76979891f49d0348ca6c553ba0895c7c4dc7491c553b45e7217f136cb5425cc54a4c971915819869da562ccc9296499365991695a5e3e38d4b2be2eb7))
(br 108
(br 158 (k 5 11 0x5d8f6519323e8e31b1318da3f391769dcbc6395e5fb54b7) (br 164 (k 6 13 0x246d55357e64a5e2268aa8cab6089ac4d2b4bd274851d535765ba8489a865ba5e9c9f4548ab916a1b04d54be266995689) (br 170 (k 6 16 0x2265f8bf60a2a8d2f4910ab9ec8d54c98b55434be2695a4e9184bcdb5910e5ba626535498a3545182912963648cd33863ea111b49d15ac860c6d39989f426252aecc72d6364c5398aa3e95) (br 74 (k 5 8 0x5d96b1b354a5244324ab2d6369c91b4e4c92bd1e46dab31) (br 62 (k 4 7 0x1778991329c46882a38db054317a4698339) (k 8 19 0x46e74912f438559356c23851d3688d2268d91b5924450d4d304d53a8c13691d46cc4a5cea8434d6a1368d29d8248971545691052b11b354b74d8bb2acb79586ae8482485153857f611aaa6a862769bb088d9826ad8482586565fde5424d16ea68b2a34a76097a4885bc84993045b95e69931475765aa8c47e3691a1cbf50e14488aca8ab8c6cd550c354bf50ee2711a600ce7567aca8a98b04a5922d54be2622699a56c1514b74be4222698a6ebb2ad4334e2a262bb176c12d63634e3f61176919a6183318da878550994708bd3066246cd31aa6d583312688dd64913845798e46cab6097b313285663731ce891294e1272ce8d54e4cb31c891b24543734a5182388aa3054d4e469b549b310acc6e639dbc88dcc52126444cab98b070a89))))))
(br 112
(br 146 (k 7 14 0x131273231422489f334a12f512349594f5214c8c527c4caccab2859219aa1225524f6731b27a262bb9da5691c5c4e5214f636a1a471f0afd5cce26d2e8b8448ca304a34da5d6721d66192bb538bb5591b4cd9e2ecbd315ae192508f2ac952bb13655a56a34cd7f13) (k 8 17 0xa591655c4d154ac8aa4255a3e47d3b4a521a6a86b70b36498550d5708d2acbf89a2a8bd851216655c4d3b0ab89a2a8fd0d553e84bc4d1f0bf4ecb58996655a3f5723f435858ac108b89a969da06324bf615275d85fc4d2748d1faa853cbf5da771347d2162a7b2f192a28afd3444d7652b49293251f4ae822f4cd12e59b256922695d64c299a99099a669eb4a5264a3e95b1431532b4a5265192949c42ccbd324a12ad8a89b08a344c62c84157896294a5e89dabeab60a245098a44d6426cfa5998a2ac9f44942c99882f5564b992890c95a52362a42991742a4ba565327d112949c67b1b2368fa062349ead48bb266245d15aa8bfb0a9339))
(br 84
(k 7 14 0x11547d1b584c523e928951f67a46d8a496068e91f28a31b5951542544a150d2f3ea67134753d31692c90a8b35595a64a3ea9207dac9155f99a2c8e325585833925eab891506365e51f60822f574bd59c8a449cdc5419e834c8364d3350d3d8da6e52cc18fa2ec5b094355d4d2647d4bd3d2de9329)
(br 96
(br 98 (k 7 17 0xd0a3e8d5195e4f96655a24bb1225995955a644ae36929e453d438da26819615d92f718de264a73ca4614f1345d7e2374f5353750d5558557292535114d25f2989a3f4909f2860269ab0e245593f7113e81448afaa6a3e24815948fdc6d24954d22681a3689ac8a32d4bf31c8fadcaf27cb32ecd229aa1c4d2147e93312565982cd64639565d9e455a3eb0ca63741) (br 80 (k 8 16 0x97a863354bab9434be8a55cda99c4d271671f0cd449aab49b515e369239d649320d58994f8dd64356268fa376992b2262569264a525725c2899496f22ae1a44f47e9a91c4e9321115ac8a6c55254ac95c7d21a488db2549456c3411c6075235464595671a24bb5a559af8b0acab8d6481da66650d1f5344552171d5e920674d8ab448ee959c7130cf29e265593b599c691c848ba4a2dcab8da9a87099d5d4389a4e8bafd922aeb0a86e346c8dacc5a4d221c8d44a8dab31) (br 146 (k 8 18 0x564794e56104da34bf1d4d29c97a3cd249907924428d244097a48de5921865ea6c6499ab313671986af17ea3348c91e549249327d1a94c5495e4d23c9329c99228c9f5f8a4a4ab24c85f95751704fa3515e4f976559c6264ab6494e234c95f9043ca72b0a92262a4b253911a790cf469a4fa4d18e22f5170592918f21f5415596410ac948c6525c8d5a62644eb23c8975197b4ed7e564bf236cd9c8619ccbb93e97a5c8db34d2a164226c8b2ad2ba4a24a491226713266bf20749505923367271) (k 8 18 0x31cbf3542ce26a583b1bd7ec92969d85995623b2626155a5c7d159ca862acb314e59956c914e99b3e367d272a48cd48539133678bf2d5ab313296946d431033928697a73493e913454b4ab31b50c8da8e8aa973915750e2693a724e62a90d276a52435455c6d4398a5e9c932949948aa4246d434e56598ed4aba868da5e7dd49154855911ba5ad25fab290cc73a1494cd9e638570d44106b496acc4a4a5f21c892f534324cf89a0693a2e8a864c4d2b49e868dcc45256989a768b9698da5f2125f29c291347d4527648e86134d56769a33cb38dcc4a6a37590a5cc46a3e89a45d7e66ce4a6aaf29486f23251f2651509745a9695b35595144f95e2cc9f4696a5581579717e269093fa5e159d19717db589a964d64913485175fcc6c289))))
(br 148 (k 6 11 0x46d4d18150636a1a5e9ccf44f5b18da9aa0a7379097a26369c96e3891f45c2dd33a7a3ea1c6d8b6123625471b0aa35516f49) (br 76 (k 6 14 0x2ae99a5e6ac4d2747d1d066c9512316c29e92f2dcd5a485299a32a568fc6c64adc6496ad52c25bde41f4416484baed9b2511a9792f20a3a66b1543211715852a3351d448fb39) (br 72 (k 6 15 0x5098aacc6d2f59ad218b614959e9f91b4bcd59192f356068e88f214b74bcd590b246a8314bd8da14a70b329cab8da3d430389429b2ad038da4aa1adc5b94257b559331) (br 100 (k 8 17 0xab8b69995745d3b90a145f94e670a15d99ab7d24216ae24a8a999c6268189b1666398a5e94f7b8f81253342a431347cf72507b9883dc864a1ed6927a2ecf721b092507b90d84a613159a54c52848f248b0a54c5284b5a085da82952f4b513147a267226247a5498a24ba1766794e8f31cce2ecc711f393889b2aca1142c5156c71369e8a64b9213352f4f58eb32f50b1b04e6969799b0312e99b8cb38f84292b18cc44d966b8ac271184a125659841a85369ec84928fb398d8508e33125eceac238b15498e84dc6d2b4e4e32ae2eb7025d3f5993e5ba548112a5fa14af9896a2469fa567aa481c5664f96e951e4812be4a236b30fe4590a4f92ed30ea4690aaf29c57add4227a5fa262638158599388c2b329ca12d512d5) (k 6 12 0x29666b54b74bc52ccd6ade52516ec511d4bd8a5299e6a9e4236d5ac91b2eed22fcaf2ecb71e64a690cd166d589d242d6362164a89))))))))))
(br 144
(br 155
(k 7 15 0xb12644ccbc9aa5ed5142b9915a4a3e17e70ce4cd4555e3986095b5717e5ace5255d88fb24b561847e9286a7ad50d156672ad495a7332e6b2a925052f5254252d338f8a4b552f8e91f8bb8c5da4eab8bb558bb598a5b552524a97c7d1769cec19ad34cd3f49ed6c988ed255b5054545e7297c8d2b)
(br 145
(k 8 16 0x64cf4c0a8b490b1a493245d926893d2b49543486a2a9b44db36b1929e859a86926882cd24792052918a4fa255a21a8bab4856c9c21a266b553222498b6529264e151d344fd41869a2988b6d244d95e51966559870d4ac19ecf1345e9ac128ab294b8b8d10b34c9471da491d56d4b98a573915ba4a56988a58b63bd2459a84933661a1b30d3462b2f165629a21aa515633b1936516a64b667a594a1366b6182535436516a60b643069ea6cee631b)
(br 105
(br 141 (k 8 16 0x891e4694e492a9e9ea626acec4e4a29dc7c1ec735e55a92a62479aa266ada4a8faf2ad4c4d20ada7db531494f22964b8f258ab46728c8f44a8449a3e4bd334d51f276a7a7e99c95429914f4953149892a646729e92ab48f5087b4fc892954d4c6762c63ed109745c6753c9935542344d2132bb8f6b398eb32d63ec9082bc89ea9eadc88ad2c8ca388fa2d4c944852ab6c252d792c34f47d4227ebb688b531cb12ee62d9) (k 8 16 0x2928fb449522e8fcf4b4ab2284f23165240873449776255f4c9b22ad1711fa5a66a0b6458a648aa7ed19cab424f1547d5a89a3c6c9332c5174fce326672a309947eb6a08a6ab44563e99a589765d67435319dcbc2e6a4c54bdc7e665353f27f69192cd8ab28d6261d7e26117cdb7e8fa5f6923e86d7d419dc945f99a5995a13a875895f52c9dac4454cf334b550da4d20bf33cb52cd42591135e5314954269aca72524ad5e52516ab13c8a11e5394092216a2d55aa11f495163254f53225c4953125d4225d36af31c9da3e8ea6689accc32d5924f53f15786a3f3b4cc5099e284b12757e5a8b556d2ca5a264fd4d4be7773505b2d5))
(br 160 (k 7 13 0x4fd2747c9cada2c4aba52a6c54c9a48b330cb58f86ab267b3313386a9e9e864b8e3f4b0a132576558a124a9c9aac933dc638e3f3b4ac64af20bb33db260a844ecf2c5b6862db63e2ad6324c509275b276c94cd1f688b1214b516ad918a6ca3ec99e860ad2b19e4b1d65392e6b1b1eab8b38fb264b1b) (br 165 (k 8 16 0x62a8d1319ee321a62aec43582c30c19995747dc62bc5398671b05768b8534f69f8daaf38c6797643549538fac18985da0d6344e36c91461aa58a8e26434ad314cf5d8c12eccf7190d0d586b8d2b0a738ccf60c4cb1a2667c6d92a115751cc799ac6112588c12dd930d7193651a2e958a3a528b95f51d4545d29ab9179d8e35b6d69a9572bd3ba6b04418abaee53a2e9b458a145cf65fce630546d5898b161afc5367638e4e61a2e262a2a76b6a2e30d3ba68af28cbb25d174eeaec189a560e77327b6328ca156c535432b0d951cc45dcb111aa71bc9f25d765953b67c4e36ab) (br 100 (br 185 (k 6 9 0x4d9c65dccd3b21a4ee4a6ac4c24b575950a3492550a3f1b266958ab2ee764749da3f253144ed7655b46375f) (br 190 (k 5 9 0xa4a3f334ec5664a4fdab131579ea4ab2a3e50c6cb5ab65d8c7a3f253562695a76496375f) (br 195 (k 5 12 0x47d1d45c9fa4a4fdab13099cc5133153db2913ab9454f63e6cc6c61cac55d1f99a7ee3) (k 8 19 0x1334fd3b44d1b13b47dc62cd638d9251428fa771b89a5c899398da76ab182ada76618a4b062616713266e330daa5bafc2aeb35fed6ad976116c362cab2ec4cd365d95658aee61b0446a3a991369fb56269584ae7ea2a9e4ff0a62d952527ea2d5c9cc7c44e62d98d84c70a62c6c8da56d59dd7c99a76356268d86ac4d334ec8fa771bafebc277253562616ebf99850d951f8d8495766accc8d9ab131765951f8d88db553d9daccab11f99a56c3afe945954945d1f30e6647e763562659459d5d1f8d847d665dccc929ab134ac55d1f5991655c6ebf9b0abc351747e668993d47d398d855cbb98b04d511f5ed5b4756559a265dccc8fcac8f9b24c6ae4a68a9cc6ebf91)))) (k 6 11 0x16b56c74eae8eaec2c6af55c92aee8e51d5799c4c494d589c5cc305995f4755c978995655d655dcec4ce272b)))))))
(br 134
(br 156 (k 8 16 0x2d5410b9aa8bf4f66ea088f95eb364ccc324d72d666b1d2d4328cab1294ed2f4c51d49d7e2ad1d2d5762c265d36b713350d274bd2960afd4f2659216ec924a97a3a93926bf6a8bf17e5aab34117ec967c0cc090a498a5b263e324cf81b0c2fcab30d824c9529488ea6292a4f03675812bea5ced4927a30c89a5c7d92e329616a58a8c8f1154fd62ad6c8b1354ad548a9282408d2d4ab2ad2265223a8ba4ed52b2bac9592d3) (br 148 (k 8 17 0x34d3b505371563da769ec8c2ed825c9866c8af5253b365922768eafcc3af8cfafe82186bf9b8a0cbd25325a6306473305ba4abf34e67511466b91731cc95d9c661a6e69a463653b9fd2c618b9364c39b8c3a081a582c530c234816092a5495ad92e57e4964623c24ab4d96985052aa68a0cfd312cc979792f4750e4c4515fadc489329fc9452d5d5391a4d9664c47d5fb0593031863842ad136c9c66198f4b0e1469875f5f85c9c2bfa090330e6e29ac118270c96462a5a71529a708aba86bf21d8234e5f27) (br 112 (k 7 13 0x8aafc5fa7aa1a5f2309fc94c152c4cd3f52e9298cbd4391a8c56946a09514564aa6aac60a5e182bf8aa2e3254192aec9185dae72f48e7e304ad47e9615c7721d1714960a4a98b266713097b066e67a8225e93b04b764a4703) (br 108 (br 172 (k 5 11 0x9892258c9d156a92f56946d322b0308a992d598a2e4c95a9da5f13) (br 168 (k 4 8 0x12320689a46c116a9f99e639462fcd381b54b7) (k 7 19 0x2fccf28ca7146af2e5aa4c95a5d8bf9796ea125e610b96aa5e5bac433e0612f235197648cbb55d1355b044551d81a761ab5750e26354a3698c1354455aad3536be3052f356473123aa694dd08a2c8d1f6091f477024551db88c12dca5a7e91b552f98da4304d33545dcd554d936998869ad3315362a97a2e8faab61))) (k 8 18 0xaf96a91a96a31ae8f151a4b54a5adc81a772f11335cb330c976a96eb927625f274ed034ce461e4b924697da549a58d530ccf9b88fa8cb122aa2a66bf23e91d2c30e9a9dcbe82c10c217ea5a279517e97ea455f1adeabaa59a4aeb4244d2f536eb6d2aeb2a5ed0d15820fed523e5365ec12df023554355d252dc8f57cab589253552f16b93a5e81a66929ab230b7a295d99d7c3569a536aea1a5e5bd2e6248d4d354b7123a2c9448d6744d4b28b5f2d5825b9ab31b8899a8b9152c44e66aeaaea592f9f92fa2b058128a4954550dc460881c4cb714560afe4a978a4ccdab31b494755d4547cb4a972f4951d28a99897a3b03b48c117d4d50e9731556c22dd254c6b24cd4517e549aaa1c8c47e9a3aa772f1ab1d09dafd1f2c5594beae4bcc123e8a28f2f9fc9682c9)))))
(br 138
(br 145 (k 8 15 0x545412ac4942ad8e5f9c666d54b99c94d50d250fe2fd8e99ce6924e6a2c1066da64ac291bbcaaa5c8c150c9fa6725a488d88dac5a65796c559b4a4a3ec717f339c8d325f6925e9131ea2d10c1aa8a52847d23681956b9a0b0a46d2f2868fce5a26454118e6ba6e93d0cb491aaace45197f4da4b649291b34525a0ae2506d2494d19cb84245712655a50cbf5c955c28c14e51b40da2156ceb56af605032f64a1a2b8ab45f92e2b51ac12664493268c969329) (br 105 (k 7 14 0xad2aaacd84aaa3a7120429559aad047d224ac941b0a8449d5a2c238962bf31c896aa734917a6a8bf24aa49665f9aa711646aa2442a55623546ad244bd7e5db6543312065ea922b5494c5b3291621254154942524c74a4a58af66ce5322665e2ecc34bd1e1819c8d252ac52f2836144c58a9a49627494a55a24d032624cac4c733636d1) (br 95 (k 8 17 0xc11c2b4a84a92c419ea699aa13458256a5e284af5264abb022d5252adda25c962c319e5385bb645bb44a7558b635939496f657cb34c6b61b2669a3292eeabcd6961b268ca6aa60c4c4b91f5b2c12b52530c60b34d59b8689aa670d9345826a95b37116bdab6359dc1deae51e5c1aa4f99c47abe1c9b898a2c932ceb6bd93108baba6f43286963452530cd54dadc57d255ba1e6652c6b5ec68aee5f031314a5336097b9295a4cdaa4c52f494adaa8162d9386af31189564b157eaf331469994f434d54d0c398b54ada5c4ca48af9899a618a34cc539565b087295aa46912af1aa85608c1549274bc585aa97cc542e3) (k 8 15 0x51916d71315b95a92b5451a5ec1344cd0c12b54666b3c2e4cd7098256acc2c242b5e38cc5258daec6792f68a62146b72a4ad4bcbb6c8b72ccbb33562335315c885534cf334d170c0c566665866a8e8a6aaaa194ec12b4bb93a5e0f2a190ec15852f988afa9ad55cb8c0af2c5a34353d4781ab60a1d845d3066292d644c6b39f1a2a7a4b758d8d130d2771833e86a7c0cbb38c1470330e873151c688d19caaa3466a20cab97b5f98c6c29b29608afa1a369f8a1b051b98c4d1749e96ab24a1c26099abb26270abe065988b2cccfa194119b492e531718d930c6892a67b8d561064bcb15d95657b44bd176a692a15a4caed4b1ce5e55b645ba5e59b5467850a4ad14a8d566b8d2f37))))
(br 142 (br 100 (br 141 (k 6 14 0x53e62d0ac36927a5899b412724e6d2565612e4874c455ac4cda0a4703059a874181dcc2d28548e636524612b346eac0a546b2c492972cda0a844c4fa44942d9) (k 8 19 0x1274cc99a27570c72455633d2345a57431c65993655d565da568f12723d564d881acd3f2073118f23b5976958fc9895747d9e9192420693dad0a2cca7bd8cf5d9569594c8f8ab2ed5e5849cd4448e068fac331162b0d2491d050a5d0bf29d164d9766723e3b94249ca1a27574cc91429c450ce34ae8247d33b495338d2b9ba467b26629268d467e939330d19e92aba99b235f5375a67299045a631f1cd73285662cc5f4a586559c60ab1ce4a9cab73f4c45899b1f15622cabafd0e064de56b7081ca6d291a6e1776948d37c186ca736948d374c894da56f2f23e7193f81a564c6264dd894bf7224e9fd24d94c70640d3320655e668b20640d8b319231fa6d2baf939344d94ca2ed5)) (k 8 17 0x18e5ac8d411465bafcab0b32fda691a829b9492dcbf30cd53888da5f69525595858a2d5375052a207232ae8fa9281d05375c81aac740e7299a37234dd12246891e4b94891b5453340c999765fa06b950cc48d9c60a9acaceb72c5aa30c89b552f2651b9184ca8b394c51b10e8d89ca548759d3d5bd055648cc32ae6e2ac48e0689b557e26666c8c4e532525395067e98c9491a6f2f2724cc6da6d11456aa725b82fd3181a4f432ea9e8ba9890b1b0cf81b5539a082fe72a317e31d4689b552f46e4618e5f9f497a62a1246aca3631e5e4797ed1698bb4be6ed918a5c9a26c892aa5394bcb736499b457e9b8a8ad23ca82c513d288f246a5497a82928bb2acc729636d1365a729)) (br 152 (k 8 19 0x792349766d8728b6957d332aaa1a9ac948d831349c4cd8293c5c64a4693c7c5ea76818b39193d64682296919ec8d27d41648559765eb2452b45a71b03d90ab331c5997a529b2d38d91b60a6e5197e29ac9214c128cbf89cbc25eaba9aa2b26062343167b410c8abb4b4fd4153545818ab5055f59a8699b26365f91b6262eb711ea9ace4cd455fa5e5181175f649a73328a9cc8c43c0c91d9d3b1a6a30d381a469dcbe3eac91f26f434ec345a72349e2e06a95da960ed29cab2aaac5292aeaf962ac89dac4b7a5299d66d2c9103b3b072309dadaaadbeb294d0636177332668d8bba289fa36a2a6645d594a51ac127e8da66852928fb49aac90d564848a148f28cd5b4a52584bf509a2d31825585449a305422e97a4a91e6ab26c2708c17193340d7f5548e2725) (br 148 (br 137 (k 7 13 0x3054329b451ae6793f1b266a29771668d27e3625cab92eb329ce330e5e0bba2a3661e672552d82c91772d2a8cbca23c91a12ead28b2519a52c6da20cf92ccc8f5154b12eb390e2a49b33c6d926cb4c5a4a6d5d9761c8745e66ae8a3306a228655d8781b06962aa9293e97b04ada2afc28d4d69a9723) (br 139 (k 5 12 0x9c982a69374b1a22b4a39ca4ad32ec5dcac69976e3247330e3a1a7260c9c918bb2f4d9699931b) (k 8 18 0x3843867b3928c3169ac12a2608c144922234c14c8bf688cd2fd4564c94928bab655720c932cd039e90e214d940d461a24a8bb5cb64852f53b08d4f56ea093f03a58b350c4ce8297ceca082ac8d27c834a99ab72ce862dcbb95c0c21ccd52d3e40e5ebd1439eb65922f4c11562e5266c97ac728246b3c6c97ad7918852ec9298a5dc0cbd0953267a2049ea8a9119aa2d058a244715064aa91591a4912952a40ca5978bb294d666b446397654961568bb68b65a71b041adcc538e0659a7616e4959e619830326d2b0cd81acd3b296e349c5b92f3353d2242e65f6957d664dc6d922b4abad26694a2352548a8a51433d8a5e9671b51aa45998a6197a57b2414aad6397a64b65a628a619476f0a363dec51b4c1a7555c4d14f6735d1554f67231e874b18292c0e471f))) (k 8 17 0x25e7f4cd451956a4699f8bd99b3fab96755c5d95330edec1206d5a289faab4799c4d270cd48e664ee8a93c7c1c6b159ccd9195645cc75f8c7a7654d4334eaf171599da071b11bafa8e8bace38d614ed1b66a7b1f64ce41ed0a9796f33d820cf508ee818a14ed03bcd6442a06588a2af703215574ed6f668bbad36fac93b9eb25398d867c0cc334d3b48d450cd4f592bac6c59d93398fd0433f0eb3aee9b897da4790bf4299ec9526829c86999f57277454cd270cd69ce63eac89e99a33cc1acd05238d84f672d309d95aa2b4e732349d1b8b89733c34a66aca8b4912ea2aa2276afd267ed31a6a1afca8c8e26d113916266a7a166a14ed854f6b29c9594f59341273238d9330b34f5931b8f8abd54afb2455a473f46e26e1))))))))
(br 134
(br 140
(br 141
(br 157 (k 8 16 0x52cc1db58d4bc43b1b652e22a6b2e0599b3852c44a168491966b5aaebadc599a58914465f551814c473294e19790ec193f179c2adec6cc696bad8497aa6a59674da4e5ca63390e135cb9c6ada615a148eca33d311c3a51726b99e70e351f27333978c698eb0aaf4bc1d0458d5fb299db68a52b455d962959ea114b656e29f902d913697b26c26c4528d23eada48a84c9a0a73212ea604e1b28571a4b8a62d54be9ea086935541b19815d6a6132bae144cddd31ab89920491506ab3d039e35ab141c6e84c094fc9d953d5bd661529b166a9b84a535d9e2f6afaaeb307359977b334ce354ca0aa7832be69ac2a5aa76f9f848b24e1175113566359) (k 8 15 0x48470a62a7adc14a712b4a1585c2485aecf161485416b8b5294d7306b9654cf98898cf53f52d554e64e142485b2b320c6ca8c9e8c72dcb3c293f4f736cb70cbc15b5ccbe624c490ac24295b4170d7c576629ea6e166709465d927679a6a117358dc2939ae16f5b1fcbb5cb2c654995ca4e5f59127c193267abe17331565c229f3d2629cd2d59a0d4c93a622e542428a5aa73d296a9abe63a6f312969bb5c2d67a98c9d9663565296a9cf5212e3556cc8c31ca9b2cbb18f5d9fa6e9c85d9566599ea52cad50a9a964aad4ab658ab63a44489765ab666249d3112faccdd39505ae31b2f143310c7accddc311))
(br 145 (br 136 (k 7 12 0x13b54d4f4dd3151c5496a639b2bf05ad6e92a9a62a7cbcb397560c9dd9eaa5d6d249d4f4ee5218663d9c70afd75a49672fe82147aaa92cb23b6b5065f3f2ce2d57b5a4c73657e53d475118631cc37085ab2c70b0cbf31e4f4b) (br 151 (k 6 14 0xb6b84d74754f13d54f02a483e94a5cd254f51d42989c32724eafd2c61949365c298c842fcc370b023868290c54604aaadab4a7aa4b85212c74165953282a9dacf61ed41bd949506973f) (k 8 19 0x5b51528d7228d326cd449da3aa4a841f692a8c842d4d31c235ba8b5294c32e4e22acc32fc4bae4ba0a9a894298c9ca8a7b3f454559663e99261c85aa3546a9aed92ccc32a50a26693cf56721d214784b8fecb4c91730e6ba2ecb51951505212844cdc25c9866b869cf4bf4854b93b2d5b6b15212165a96558be45b84a91c2a15689ea4270a3acb242c931d32505514c4a1485aa4f4bf487620cb5ae4ea89519fcf4b5c8456aff4e4dd5f51d4f292989434b5453f45498aa321ce8b1a9eb5c9c50aa33f45450c872660d9127f3d192569c250c87121c3275454f52c93a3f4914993ca447e7aa4aa3370b9325c240949a89433f45470c86eadf))) (br 139 (k 7 13 0x12fb9906a99a65dcec98a5e37e7ae313d9795b6f8ada948e9af691275fa5e9e946cf1836457e9ecc5963252758d3b4c5c61bf3133da7330d2a7aa8ced4a70ab632cd55dd5b93d2c38d694b8cb4ece3266b998898a769b35d9f39) (br 143 (k 7 14 0x1114bc2cd399daa64e63aab9be2cc31d673b13b59b849dd8d1d97ccc8e986b1a8c5856b4e54190b069ea5e38488d8cb0afed0ad69c96b58cc39fced27a592fa996327a4e65f1d49c93a973b99b2c8ea52bba5e6786ad852f32d119db4c5dc52cfe768ea4ee3) (br 153 (k 7 14 0x45414ba3a7b31454cf659336b1474eccf65d5ca3ab49daa6a3a633937cb68813263a264815291515b9da3b61488b94748ed85421325991269922d749cc3908649733b22a67b5e822fcad1426cacc31cd758d76a330c648de419155fb2dc32f) (br 113 (k 6 10 0x6595288b0c889524ca951d13d484bfa399e1762eda75b979114e52fa992f30e97270a99faaea5a7248467d5d2f153390cf56d4a6ac464f3b) (k 8 19 0x14720caba8e5dd4cc3091988b731cac8a11857e6c972565331516f217088aa728b2ddae20c9f58d53938ada8e8b4fc5fb7ca361cbc97a72a0a7a54c30cc74391594cbe961432f2ac4a4d730ccf97d4e7e4bc97d4e6ed31a6ad98e31c54d2e5056d5ad6154d5bb997ebb0b9e055b6ddc354d2e5db2c61a3a6bb4e7e5045dab64c7073fb18c9a42e1b06b1aed5334eae5cd855dd311975d99669b073fa58c32e67216a5494a67b545f98e64a72979ec8519ead17e5788334c569729315d2e20d5334cf6445574bd4a31c972bd9358d5334eb6059b9ad4bf54d9ecb1aa888bba5ca3cfca52a6cf65aac6aa72889965299ec30accfccf56e22aba724fd5b33d9656d5abb938709aebb34cc30cf2b7295262256511b58cfabc9e6f3b)))))))
(br 160
(br 141
(br 92 (k 6 13 0x40c32cdf35e9a6a95a4f4a360a72ab0c14ed2f232768192f566722ad2f28d82b518e2c5364c4d56251f9e8dfa7b243165eac9592c4c94d882304eea1) (br 156 (k 4 8 0xb12a55911140d3b4fd6254c7490996d7) (k 8 16 0x6ba9ab10c558cc49196a52d3d2c662a2b049187d254c524cb155b8429e6bcbc6bc8498d2e224bd4b1232ae969e9851f55f33cd597cc58248cc51224a94a790c53ca8450925c369142c4ac2354348f3118e89b684691429f9e6766b85b976a118a691c6a79e6624ed771aa6b8d23ccc49dc8562584a52b456a844970d6433e766289198a67e0d596ba3a0ab59b3cdf2c4bb70855b84a160aa42f3255cd4f5869624aa6a8459908a6a0d339eab2206659434b136aca5481942b11659dcbc65cf4ac95930522690cba592a9ea6e0fe5e730489e4d5a592a9ea5e7d18159542349251c450b0606499969e9594f5368798892ac38324a9bd649dac33d0cb4edaa2ec863a25c49522b324a4b99e6f9169f126c71664f8f2c52ac4f956c12ec4f9828d11ea904197961496b2b994b4be9e4da85c2c9)))
(br 129 (br 112 (k 6 15 0xad48c0d651937491e5595083f9a4611652956b2cb1142b91592c54255aec4bccf2bcdf19e4bd36461472948d56c1156c329aa185c8eecb9785ca3f2f4756e4bd824a5312e6a7936c153523a5ab2c9) (k 8 18 0x8ea4a33cad3485354b314ec30ad31da489b50ca2a77234dc50d7eb3ab31d1872f54861a3aa95e4e2294157695654b311766f9a71d3c89da5e8eaa4591e579408619a4659e461aa5220a95995ed32dc52a624d95e54afcbb15aacb0d63114e415ea5c967e1799ca86b0d9d8318d4ba9a67c96769b8a5a869dc94df98a6619725534a5a9adf91857d8725978df4bcaf99f1d8fb2448d394dd3d454b14bd4f6188733c534d267986294c31749258d242847d88a2a4d8cb489e4245572364ac9988ab83c962c948c95332d667c8e76c118657b523252252967041549026aafd3d2963a2af4b2fd3d2952f33cc36084d986c1156918a1ac34b09ac0cbd92912c29529663291392b5965d891cc53b6088ea5f3947c9d92e97a6e91ca5aa2d539272ab6189da871d4c52f47c97c8d92b9)) (br 143 (k 7 17 0x1e58369624b12a52129260952949230c9445c691b1cd309163ccd373b296589469084854b4f4f6d348ce306364a5288a72cb50c28596b79dabc2b53d65966b9097b2666698c99197218e52a9b4b4fc2dd9254973334dca2c8c64b4e76c3088b4d3348d625cb5c589721dce39faae99a729ec742e5960c1a59becb6492e2c4ad5cc774f4a5a4a9b919154fc978c199a429fb2586e1) (br 153 (k 6 10 0x90a974722a4293b4a4cf6a945568ae90aa5a2acb608d752dbf6b13bb78b9dbd49c39ae4c4d71966fd153d9bd34292b9c8d6158dc26b9494e45c99269ca67632d6524e8b2f) (br 155 (k 6 10 0x1a7152c6a2aaed2abb3b1beb58792c6229796b58d6f2d2a49a7434be4258e2a24ab59a665e0ca6d9d219fc8d39) (br 157 (k 7 19 0x2ed594a4183214c4e12a511a49216498138eb25856756e525ccfc9097363292324d394d746b9c25cd5c94ab22938d888b6d25594a6425cd2c35e2270ab290aca64973451624a892a22c72d57ec68d35351190911ae8d52b4c14454d1ae63c9696a8a864452152e8b2317339) (k 8 18 0x30cd71c2989866b97294b2c4566232d1161b8c619a63864343092a9ab5b851d53f06156b5e0d624454d66ccb292d8a9b6bb38e15ae5e186a6a86adad6b79374f14f59e9a32d49a1a5ee122265a866fc7470962d79096b2c5674454d4beba29f11384b929f2918270a5321a8894ae34f2e464a9218357e0497ad7499fb84d74c69614f6fa4a9fa5e496eea3a85650e1b48a3afc4bcbd4b5ca424854b51d92cb29a296a9296c992abc5fa5ea59832ad222c4bf4bd4b54c468a304948c15cd3c90b5c2a4b9579422e4a165b862b23)))))))
(br 100
(br 156
(br 92 (k 5 9 0x13d12e268f649d1746f02c8a048ba4e97a369dabea5cc48d91e2bdaab1) (br 97 (k 6 11 0x11d535372b3292764eccb51e4232cc194cbcb594dafa5e94860b1d334fcaf1fcd39da3b1f26e306ab27) (k 8 19 0x26e81c6d472369bc5c2df1b29b1f45e962eb794cc58a971f23703af8c12368bac4a2d8559aacec5893b4bc291495e50ec11c44dac6aa54e6f271669f99e2b631eee872053f13638897ad91e44889c9b229fac497cc521af84dcc440d8521b484db655732d1f9b85b97e599046296631144611c4812a426c7123ebe9bac4d248481a2f5f12f98ac290da5373989ede591224c8912a4a4f211c4caa7a9bcc4fb1d060c5c8999917699662ce3e564b12fe06af)))
(br 144
(br 145 (k 7 16 0x6d1e499284970af2c8a6c9cd32bd8125d754db1a24ec12ca61d34995fe96cb24eb7a9665d0c2cd96609332f0cb1d55630294a268b6a44ca9ea69d55e15e89b054d2269950b7c4ed4b4dd4553c994d9455a5318e8cb314c1275c31b352c08655816e4fb75a4922b4850e5581b28a3d9549989755a6521553b4c493a8f1330e9ad5) (br 155 (k 5 8 0x176619a72f125264d59da3b274cc508d26594559467d64b8acb319da5f1b) (k 8 19 0x93a86929973b24e5dcbcc30d316e65b0e76a393b948a6b0c6a996abcec5aec67198747938b3ceca3a62adc9e66167c7aef3b1562adab471bc5356ba3a1c47c8fb568e9f29ab5b0d431579daee4f956305612c3315168eacc94a38559c6d59da64df8982ee83265362ae2670cee361c65dc9c14eb7306768f8b365b0c8d9765ccbf65b865f4b0c252d3b65a666992e043ace96b7b54a595e3992ec113edf898c312ecb186d39794511db096598a8aaccec2af314cd3670d348e9c32f8dd7c8e9c250d2947452d5ea18e15dd1e261774723b2f998b09969ec754d8d8b733d474be3f69)))
(br 148 (br 147 (k 7 15 0x4c53fa5a6e918e160491ba89226f31a68e2cb0176629fd2d7dce99d91aaa4feea152e126f31a6b7c5655d48f0247c97b8a9a48d3798b54918972252333ee2992e24beba5e69aba9791c4415d55d744e10e291aa89b47d4bc387d226fa5243e9c248d56e621d132fc9f2a646262bf4f66ec1) (k 8 18 0x4bcbf5651d4c425cc133d4daf8912e4e1536aa4c66f5725e8fa6e98889d0d1f4bd4d4deaf69246206afa46bf256624c44a97f618ea9e4ecb0c765e26498b545796627c995d952c137e273322661a926c9c2659239d9239899561491605612e5232860915bd865e585be1a8b0cbcdf2484aadcdf2e4e255d434bd7925e30c81c6d85490f24497f5d6098d14e558826193657da5795264aa6cc45ad7f53557609695254d6aa866fc4cad8924ca4a56ec2a698d5854d98d641524eadcdf306c250d2f25cc1b9889d5d4d4d94d50d2f44b86074b1728e9c25849792a22696acb851d31a60a4a6c8b759cb3aaf2516eb3d84e3b49a731818b0d2cb0aee586bf2f5d5491c35925eacdf49895e65afad35ce764c4d3998c6abb319b8e1161576973b8f9753054d4954f4ee473f)) (br 152 (br 145 (k 7 12 0x3052532c97a269eb7c2adbe2bd49226d96a850aacc3608255aa47d353631abf26d3d65c9c2bd8265a9a364cb939aa9dd2c52d96149b591f5d625696a873929bf330b15096752e7618e9bacdb24f4e365c6c4bcbf608a6afd9651d2f2fdbf03) (k 8 13 0x16653d426c9971b24aa3c0d274fc81a3697a2ea3d1433d5353e369ba664cd138191b514aca9f0333c2ecc340e264dd4f8da8ae1979032066ac4d3716b35627335168e1538db2cd92bd571826a95e6cac3338bda489ab6a1a9ea3a6e5965e2ae60a7665d749d996972c2c1ab64ee26ac9cc97ab265b7e362c22c5c71b15736636619569dc4d3751e7e236735148db7d5d99d7c1c6acb1b479390355d6b354a2ab325534df8984d972b757c89996509b3538d9a153549564b8ac2ac8c7ae8c149426d62a9d8559c6c6d33099dc549535825854dc09ab139d9a1564b0a92b49a18da9a5ce0d5b51ca4ab270c9e5f4b)) (br 164 (k 8 15 0x11d53492cec9d9be9fc7d370c99a6979f86acfd5232f024fcc74f5136fc8c698e16f856eab134749dad6a29975f48e7e514b953cc111d48e7ee1b4cbc14258cfe4628aa3c8e6e4be3f5d27e9b89fc4ccb979c757034ec271cfe3ebb8afc95435d470962b2cfe469b9455f5592e65f4b09fa8b13978674a1356d32f8e89f9631d5364a49492c76761633f11d9fc953b5164648e6f030639be6aafd3d52cb19194f4ecb9979455356316f6396f3b8f8b38eeabcbc5f9c6136d5ad6c1356d347147aaced4b89ccc9191348d3752d2f12365a4a25daabf5093b51c3798663cbca296a4beee63889d353723286b2aa6aba5f4b175a6a86abcdd8222697a86a6c8d7d25e24a8744d57b98c15357f554ddc213657972d54940da46aae97e0482a289b34b056327) (k 7 14 0xb32549fa764968aa6a858112289a7b711aa4d95e4796eb112597a2e57d846591e6f897d36369ea268b8b7c6e4a25f4b23689b63332973d5755929652d3d8d94b8bd145353fa594b4ed17a293b45e372527b1d2669e92f5ed3ba2860a9b3355c9fd2d4592a2f55b0897d349ea7f1f08f97a7e9ea8f4525ea1a66a2a7b1b45ca3a8a89a7b1d2368bd66d2e1))))))
(br 105
(br 108
(br 72 (k 5 7 0xa1126ad0794a88d2c4ab568ab24c8d4eb1c19555285562c4a14393eb3) (br 87 (k 6 11 0x136b1274b312a5a96663b5435d1591a3e8ba8c1212ca349f2053a45c872ac9f5096acb08d3da2e4f8bb49ab48f) (k 8 15 0x2845dc432157e53b548d2a46154f4f63653c9ec6e0646d1191a2e15691ad4bf156979425ab2c5f91e67b1e4e2fd4f4f45a956638ab65c9e7614f4f222bf4f491c9e62871394f63699a068f888a9b21494599123d99e91c6d330b15997e5dc0c67c7e764cd210d523ca35a99e6598e5dc6c2d6469dc0e6256c9318e56963230ea9490e9f18ecf1425699e548ad5a962ab18e589767793a6c4592e539562aca14ed1729d765993b2ad231165887b9d95691acc2254223a8f28d6acf10a22ea129daabf4382d52a4693a4b94647a1cd21ecab166cf48d3623445d422aea148d66d511aad098cbd1d4459e8baecfb1308a92e9f234ab5682b8d64aaac8724d8e5388d24d762ac875991d1568ba468d11e9f5a84fad4b3548ab12b230ab3285599451be8a32b6aab30973da5e49a2ebb2d562d7)))
(br 148 (k 6 11 0x161224790f251ab4d510e51b14abad25195527652a3a8111d296faaa9c6c255c89da4a3889915651d5a555a88296c2c8b0c8d554af126c548aa4b4844904a36355a6a93a528f321) (br 144 (k 8 17 0x5f4b3592d2bca24ac9e488a5e262a2a8723097569973b4dd332ca3164613e55c44d555e3aa699f2747c49d4f4ed3152a3b2fa48a1c8d334dd2f4c51db48cf2e73b2773729a4fa3abb99f2718d65d5b52a2a93a3b2faca853923a3544e44d9e772d2942225494e6fa56d7746c8947d499b9ee7624f3b498a48725a8d23c851d2d1544b12a52b31d056b1cbbbeb4a5ab5c919791b354ad28d56276a6ab44e4892951b112d5860ab93a96534a5569466ad24526226ade646b1) (br 156 (k 6 11 0x15f4dc55479a69732fca72b67e35c9b2bd2e52e625985ac9c93d6c58a5ea5c7d5154893d6d1f24e8ba5e4bd178fac51311) (br 84 (k 8 15 0x4ed234dc2df2347e4a17e67c8d5b47d039b84dcd6b28b76b19e8b9ecbb978932467b155a4b02719dd14515555264a9bd444968a91a8647e6e1c74530e5f4b19e33ca52256a16b5956f9192e67a9a4b2b62d59e4be464766ea5e0e8a2d5232728a3e945529364ddae89a764dd3b8ec6c2ce92a3f450a544d34a1476d22aa5a94256ea6a247ec20ea55abf455451dc492f476b252ca30aaac8fa8924a9ba5e93dcc16cf642946bf0d797a3f612b23cab6933f) (br 164 (k 8 16 0x22aa8b54a893acc8a3354852491d0644e8db690b1214b34388727d5e104851b561528499664593ebf1dcfa495082c4daab8fea115e5298a285552d56249309555f4b52d2248c2ab93ba5aa2146bf5ccad9f8a8d14b555e4ea13489b1ac8728cb09c630891abf1da8ac4e226c2154a519aab7afc49d7ecb29cad2ac2fd4a56936bb15aafa9a10a6aafca7439366bac4f216aba98497a46a2ae7b115ebada45a95a559e44c492294f2b144c453d) (k 8 16 0x8b898b1459274d5438ba44d2526caf19e8bcc49bc754228a928ab988bb8ea84f22d4ad1e45295e89a85615551d53503690cf2ed426293a568ad13bcc9254bed24beba49d4b4ed555171aa13485f99e5396a559aa4955aa13cd645a98a5789b10aa5156afb4925308d52acad3c89fcc5430c652d0f2f45d1f4dc97a4e2bb4b4dd5f98d65254882ae7e93a47310f345c481ad6b311e6f28903dd153d5356598852d351d11157c853c945929464456a6acc6f216a6ade6e210a8aaf331246c25e4d23552528c26cf245d2f52d9b5cd4216479c8afaaa9274bd25569aa51c46b2b1092a3aa12d6224fd1d22f372468ea06d351)))))))
(br 145
(br 148
(br 70 (k 7 17 0x4cc93927c0832e4ec9a974337c56dc2d4c44d9266437d0b5a26c1364a93e83149d2a4f6ccd9dc24cea77512753d8292b22b8c542874b6657593881b04a93662a1ab2753e67551374fd1570a66444d9a7a2769276c0ae2489326c8bf53d136f9aa524b4cfd0388d74446baa1a4b31) (br 95 (k 7 15 0x28c2bd26559164b946ad2a6a5081a6d565995a4b94622a3d9f4aa9354a4f9335a662c12748997754dc2989824095327d3ad9051b85811ead21b2e11a4a5288a33caa4144499e4a35a49dcfcf65a4723862ab9) (br 75 (k 7 13 0xcb2ccc11f5313846595e9d86cb2c6cb04c517255b1e4e518d74ed699f863ab4d519651b64af0f2b4b04c5909ec27ae12e54f4ee7e4f889c449eb564e32c9f356429126e9d852b2c54b564e49d3b81e64a4a6f15) (k 8 16 0x4f946c1364991124cb1462aa4b9177708914569e98a27690a93db328a9722453f4cd0305599456d25b0c1364a9938a399a0609544c53271470355860d0e51a279515ae12e47a1b26a9525cc9c9dc0d332dd54244935692a4c8ad4e8c1528c3354d9314d754946494df081a45155694a28d525a4a9608df53572c324e89a624c6d260aaad554d565114944c24557274ed31608c14c8ad21489244679ae9527424d56c57089d9ae51b2ccf6c99433d5a6a9b24c9824d8ad4e93e518c12cce1528c32cca33155240c314c7889b281d2c5555393a637b262cb22265a873b559bc65946679ae6398a548cb2a4e1364d535ccf1beb9314486ee6ab1d5679))))
(br 136
(br 72 (k 7 14 0x35cc71468992a908bb5f2622c94287142e145c989424c55547521bc863a4f31514b1cc9e45a45ade6a25e6aa4fd9992a642d56998b52314c3a296992a4289196559aa4f846ab5ae57962608ab32d66d91a95a48d2d4891c5866c98aa9) (br 61 (k 8 15 0x11256b1462a6e33a8eb338c57966df36455b5c57b542656615d06459264d9c6378e33c92e1364365c57242589fd56c727e10f6793a8a0e1a49326cc9d3f6056f28adf9086bab4b3978a2ad2ad24e7093797a5b2c548328a2892c43f946a9558e15a4a92437146b0c639475bdbe5dcc3475132cf3b9f86c92e51cfcc715e61a3a89b7ea244c51cc7b49b2a4d1696332c6a8b49155bd945a6a6ea95e46199649162449c2c73664e2caa5d2454692b2de56936642bf) (br 50 (k 8 17 0x46d1450db57d5742487d2d46196582297514845157d7252146b04d23886293a5ac855d175122bcbf304c326cd55888923490ab49d11352ea2a170d24a28fab6a6289a3a30512589ae709e4156a12fa8d6098a5a8e2304c72d4f24e8c7355622849d70e64a8a3a92aba9792f22655936579631d1f490a5ee1067a86436da48a8a7f49d4a6452d514851b608c14c92a224996293a6a85151a49abd2f3551d44cd71424a93a56982449563cb8489a3a99c18b528479142608f2e12673369058ad58916391322c4a3458e168a30aa9e464a306c2d151b4fed2be8c8d1481cc6ba082d2ad3a913a5896471a898925d03156408bf4688d6096a58d14bb9626ad46aad9) (br 182 (k 7 19 0x1826293b451831b4845093ae10cb384d533cc5508144d250a42a53145518460d1fa2a06baa428d214509658228563491c230459b4de4136484faa527ca3609aa4a93a3545289a6a90ac150962790d5d8982908c12c4f2314d546b4abe945147a2d2d1b29b21b49215f48da4369bca249da5e51855ab6df28e8a18662d1696292ccb237b0f38d1be47d164e3151d8daa46598e0c550ad349536424863699) (br 193 (k 8 17 0x2a57ee344cbfad66fa7eb3137030d7568a2d2cdf40d7e265c6cb089a64792a42fccb2cb663a2a4d9c4899b289b35d62364a96aaac54a3a229aa58aaa23a97a64a92c56a304a9196b5288cb52d3b46cde3c8cf314cb508af2ccd73144da36c7468b5c0cdf4fccb22e93d2d7e18550d32509b254c7492a8ea1a638914235c8746d946bac43b9aed55593cb4aaa2a4995dc54c74d52c56a35cc732ca3289692277d5546b93658ad4de4fd4b40c5ac9d7e1c46a9c26798221d17659a43857e4d996579646a98289182992a54247444cb528e3aa9264b1558346b98e2cd1b26d03132cb43a2e166b1384993189b31d9e4c47d1aed52c55639) (k 8 19 0x1c4c51336912a4c93a511328d0e2791c23c8e154932a12968da8a97ad417ea12d68a92aba2845091a690e4491c460a24beaaa50b8455ac6920ab40d8258d24f211a691c4609e4e1121468f25aa26f2235212e631d5a3b9374923a97963b927e8dea53249d6f58caf28d3f52d1b5495116255d541f415aaafc511e4579aeb518e6ba35b229b3b4bc5a8e252d6350962548f26cd144dd2fbe8a93c862aacc346862a9e3b97f492a543270c3a78ee32cc34d8d95fc0c98acaa2a42a6c6f322baba97da893ba28bfc9cdf9093b9f99747e97492b645b364d8e16593f54a378912146889126995a931534f37917e35d6a147223c91ad9052a62a10d47d31439142be91a591c47929ab114a50b86922d5b22774546d524dd2511b3b4ce678a4f))))))
(br 144 (br 108 (k 6 10 0x8984dcc45ac7446a3ae165dac5a9564c94627d65659274c5ab4d0a370893e053f57a274329aa2a96398fa53545235c26bc6c709af2f) (k 8 19 0x145143578f24c596182569a54d50da435546559661a4ad1259626d9e6288995e5288ad35364547b619a434e84899861a54a51026a34d2210c334842288a44688d528a51454249608ab37ca2a76cb31438c9b3484228b04f34915a5a8872bd8a169a1abd3b0c334842d0d2582891be6a869b4912910ccc9d1d6599e6284d92f50d9629712bcc9c4d95e4894a46ef33b143a4ae69dc4d8299023596c1b48519564da348517d4688dd7912234893d8cf35f06ada48cb1665795646a5ec14c857a76891665195646a658a4e844a3499528cb4ecf2e115e50893a968a8794569ac11ae70cbcd5a48e1474914c8a2c6ef2b1)) (br 152 (k 8 17 0x3cde452da5492745a897a4a2cc0d8116a46b2c57d96d227a5197e49dc6cb4ecf210e67abe9daca4ce9a69322b4884b4893712d2e1a4b04b28cb4ecf244a4432e923c8cbb48c0a066b772b2b12b8da4136cbb49e49392fc4aca57533a6869dc879226e34960a8499a4a81aca508609ae519aab517e4d91b9128692525033c949494d5bcac4285662c4b363826e063da8b2550d2f28c93b557e354c7142c167857a6cc18af278953dafd3d65858b0493a36d51956ad90919ea92c297e3546aaac51182289aabfb48cb2ac4d95628cdf5f9ec32d49a69836d244f20ded3a2649a0651afc2fca3659aa32e369b53d42304d5079a698228dab6d2456ab9) (br 112 (k 8 18 0x3224be24a124aaaa3ac4955baafa5f6860a391a6899c9543534b133d42d90df686aabe8bf50aa4534a22acaf6fa86aa942b91333db06cc86faacc332c3dada5b52f3f29a6fc0cb5a4b33be9334fcbea8692d445693a44e05453286199ec1ab49b0ca56936ab13656ada970fa32a9a5894abfaa851afc25c855357e54c43a66a294b2f5693651b2c65b145fa2625d46cf508c7312bad1454e04a5a4a2b47753e5e4fe864f25e92997992fb6d26eb3a06a5a4eada3e4bcdf496667b24e4bd992c497e256da2889c09951b49155b5aea54555a68a4d564a0bebe916df27eccc951a8dde45088253525bc8a15c889a7adf4954d226a594743a4dc4791424c93fb59634f5135169aa18a9b043dab59d0f6ccadb7527ea5a662b575a2a3b2f27f4d27ea5d0e928aa3769) (k 7 16 0x9f91604611966a9951528a5c9452e58230884710fa65972609ae5114dc48e424ec13e8e28ea64a2a3a5cac41274ed639eb2c4f5971d514a2a26c1b593f0c1559972752e8635d13142d2c764a2bc93ae4d72d6c0d8c5ad169b510aadad255346ab32b5a8a377928a9d93ba48a8ae545a6848a2727a1a377107b19742cca2a1c932b885163ac4c948eb5543536a369))))))
(br 155
(br 129 (k 8 18 0x25e4a962af8952c5429f1aa59cec9ea5e2c4955da3e2c49550adc5c9c257897a62a165a1c1155dcbd1f57c62a85c231662938c59d9bc6a8b9284c12b596628cb364c55d89b2ddbe791455b90eaf860b8531978d59da0c589c26c85dcbcb71b33b4ba345654b2c53da9857972c5356762772945525af93b32ea7cc515a3aac304df09b88b2e6297a6693a3eb50d537ca553caf2e6a643888a53312e56e21c92b06b7316762e65ebf11e4a8dfa5a7a5886fc45152e4b15f9112c4b947d6ac3) (br 97 (k 6 11 0x17295156b127294c86872716f33e86bf09497e32df45fd545299e5fa3460972b593cec5aa8f3317f2f) (br 153 (k 5 11 0x5ca3a609c2bf6593150c5c65a52525394a6a68ec9cb314267a2f1b) (br 141 (k 8 15 0x559635f177174ec5d92f2f0ad4f49b1725adcd93658cb508b9a8576445172b288a633b2e75f559cc2d59656c485319dabe735594c8893d2ae422266219e8bd8d43831ae5b98e25f735d89f5cd9645c88a768baedab558d732cc71428ea5e3daec4762290a62abc1a0c214cb9789b5b9214c67632f5f33c852be5b99f1124298ced562dc9f0feafaacbb4189ca632f27cb70a99daad1a12acf354b1364c128b211592c53644cc4b950860a4298ad72f13143cec9dabeab222989525094acf5aaccafa2e31e764859e474772b59633d3b5991d4ed1a2e56b43) (k 7 14 0x12f2fa588ea4b3b9386349c52a629799f3bb1b2c2764fb2e4e9b13135e5e8ba4e092b3c679ed4d65c9d1712157576b1cbe768311f4fd272b25f99f3b65d4c2fcb593a2e4e515139a2d2c58d766faba515312e6968acbc4f8bf6796b2730b1f65d0ca199e8b8172ada1ad654eae1cc832975319eadd0d97279daac365299093b0ada5a7b2f50d96b3)))))
(br 95
(br 175
(k 7 13 0xa598e61cecb338c2ad4630d5e6f8c337c2bc57559866fc86962866fca54718b52e8ea99bf314be2a1873b146ab37e7f1327652972719862d664d6b9dd1c9da975789ccc10258c75132265ccbd4d455b260859e3b3b50c9d95e52cfd391964ee2652cbe2214b1326caf07d89b64b930d591731d94c0c8982be6252982cb9993971a2b17)
(br 180
(k 6 13 0x16ee12e4c365d2c384b9a5a3abb2cce30a2aed6b97a2a948c326347a5c4c18747a59294e52197ccc4a66632e965586cccd31899c717222948b730c61cbe9703)
(br 185 (k 7 17 0x1be5dc9c56511332e14e4c3938cc9872794cec88a52e30a7ca494d853997ccc4ee7ea295799a4eacaa24fd2f4ee2249c97c56531312f889b25c927566530327671a271707354c9fa399d1965ec187325e55aee76a196661ade22294c9dc64ed450e360a2b27998354a313f55dfc629ec8e364ee6197f43d1c49e8f6b28e4bd4d3328e4bcee264ce06197472529ccce2f4b) (br 190 (k 7 15 0x15e9db0561544b11624be72b8ac216327acaa2d914393a268b91330d3997c442f2a52e582c8ac2a88a9566232913b30e4e94a2a37d27999158bb844ecc3534b0a7b4790a2a94889b074754d3b252a9b8c54a92a896288a425ab0e4e9c94755c94a932799939187294ce0638ca530cb9978a9ac73b27251ccc88c4e2f4b) (br 195 (k 7 15 0x4e5290cb93ccc65c5c88a52e327e6aa7a93867aed6197a2e37d574fd2f888c11b4af3653355c6fc5653131b25c8c3566530315eb78619474718651e5d835bd9613f2f5d96630c61cbdc6595534852952494a732f99853a66c358d4f8185798abfad62beae4a5461b37f5ad0f4727e93d4c6ab0e2624e99a72cb2ac99c4e2f4b) (br 200 (k 7 15 0x305965dc9c30d3993a53332724a6671722294b8ca4ac224b47a88d9949454bd2988c4c978c19c91326db25c8b994c0ca998630e860c354e8ecbb06cb9792f5d9662c4c12a5214e529718e1196979c661c9e661872f4ce060d51cca31aaaf5587b5ad0f470b5c9e8f53172c389888a529cb2cab25299c4e2f4b) (br 205 (k 7 13 0x14629b314f52957d1c54cbb65a8651e2671987271867186cd1e265bccc32ea641a86998cb5196671cbc6193b4e622a1a268aa5297a67032769993389c5c70a7217343938b195364d97279d9662c58625327719494e4e31764d98727998cb26c94a94af2e4c38191551c6c96b272529dad72f161a3cce264a5114e62f55) (br 210 (k 7 17 0x45517544998c13664e3055158607291432864e978a99fc4493aa69ea9a8aa5299a2e97ce451d7798986a18b7aae94cec9f2534730e425e67e0d93568f1360d431b25ca53534ece330e4e3544ed8f3dad7572532799a722731150d134cd151579da7f2981854ca4485c259a6681b65399793b4cc99c4e2f4b) (br 170 (k 8 17 0x1c3274551712f4ed4570c942873b51e4e44cb197899a971329699a2661c9dc34912f8a840b664abca2e4550345eb36124a8aa768bd442a33b93a668a92730d6197a2f3927e0d5a3c4d43286cb1825499ee315240962c3939434fc61cee06625798b8819c2939659f96b59696abaeb4909da9513a49c27958581070d171ab2d6493b665e4be73112c244d272269d97993a95823047d6c9115c6b24549da9ec15c57244d434ecc3166a6ccc9998689c55c329) (k 7 14 0x44ccb2273b4ccb72669cc5c9dc0c70cbc304a9718c1659279986cd1c6c89721d826aced5389889b04b136606223454a5154e62e8d09f89936589c2292a9a7297a2e57652c116d60c444d986b129294ab2e1469946588697a865196612f2ad474395327718e34be661c22a2c16cd1c55a935326221d4999cee264ed334552f25f11819594462ea109f93a668193b89a2eb5))))))))))
(br 165 (br 80 (k 6 11 0x818af40e76d50d531676692c4489b25ccbc59972629c65d9b29f23690a5e99a3eb725e99c5c8a8d92ccbb90843b2c65b8e4e2e4c12629db8521446364c51514f2581a2eab) (br 75 (k 6 11 0x11b49d1340e76871318d95e8fadcadcbc89c5c29ce34ee528aa4a277314e5212629cc46362a6b9886adb2c6a996e3939112b4852bc62aece33648db5e2644e2eab) (br 70 (k 7 14 0xb491244557a492f46e72c12646bac4a90af44d8244b651724a364d72ecb33165228e9490661aa6cb0a9a39474c622a9b8cb5d0c718c765cee4e26329595430c536652b2c4c30e529cc545496325818a2cc555485391124c9b254b2e9cacb3b8d9394a62eab) (br 65 (k 7 15 0x6fb0c2edb22b29cdf5559d8ee2ee231b0d6cb1be65b8c7193b5dc4c7194f0345c61a5e1399d9971b4bd279893223689a4f3b5648f9972f9089c912a48d2a2a6252b0435512912ec9988952355532668f9ae57adc9f45db2b5) (br 60 (k 6 10 0x17671cbc4c536529aeb71ae5d9c69f45ca9a8654e361cc65d4e7632d3b7186baecc1314d538e262629dca51544d1b18b25819394a62eab) (br 55 (k 7 12 0x4457651c4c2ecc593b8c2aac338d579396f3b32c94a769c99118a6cda663030a7af890a229cdf5559dc6c89c5c47d1b545725496249c93cbd39888c149c44a73119893b524cb226a6a8b11908b935d2744db2b5) (k 8 16 0x28c732ec54d9671c9d032bea9c6c89c5c364af2ee428a921949115ad434ec28b2c94b8e4e0a36193f29818bcab321445398d9254f5394a62f7d15994a628aa8e4c54950d3d4fd454552515f21899118da2f691115264e8a8619c6a9c9d3b94a721c69da8729818cb44e2e446375508dacc8fa8ccb40daa5296232d03978d710e48acce32ed3e4bcb124e81a5e226631118258c8490a23396188b21c91264a93644d9c662b056e27e9dcc432e4f11277214e4354b19d996a98b127e231b23689c0d56545398bad44488948927445324e444d654958865b552f45cb12ecb76c93d1773b4546ccc4629872928e9dab244a62a4890b065250cbb6cc9c44d591825b9964a93a62b84d9948c1274b1314d998c0cacad22b33b6ca731b27294c5d5665))))))) (k 7 14 0x2c5271624d95e4bcaf30d82276c15cce4609272c5130cb2ee4e899626bcbdb34954444c43a265898665176a755c9193a2e28aa4cfd278f861aa53b564d91035654555ee640f2f4997897b2c9b35caf15ea755e7311)))))))))
(br 136
(br 80
(br 84
(k 7 18 0xc1439232704fb4e4a5a85a68a719aad32d65e8d8b5938d5312b8b42a8ad3556d44aea59d644c53440ca8a48d865b1317e678c2b465a919a62dc9b34d236a96a62c74488fe8992a5fabc5a966579766f97ae1)
(br 76
(k 6 11 0xb528e91a769b0d1398d237d371322693a46af15e93a267d1136999e6595a5a5571fda2a516e5a95aa497616e4395f2d5253748da22474d1472d62b84a88c23cad296a471d)
(br 68
(br 164
(k 7 16 0x2a6a2c8ca2d7ca2a4b4b4dd15091db545988a2cc54d9b88b214b5235133865e26f318a8c5929238eda4a290a3698a579465a897214af28c8aa4a209246d18ab5b48641fc924590a5aa2a989234552557937939362636989ec41fd4a5696a629846a9466f99621ccb6781fda642afd4a5395a2954d4756a16aa5589e452cb589a4ec1)
(br 196
(k 6 10 0x50d2724e91c944be962d2ded2eda51d4ba28a3a4f45496473147451d4f5155998aba564813555dbc95f54d2fb0a4b2d)
(br 188
(k 6 14 0x2a74b2a693c8c24458aae962d251d2d7e2c57727c8751e6e52d4791db58518248ed34d26295a4715136578d389a4f251474f91b20561bb9ab2d1475a47996a471d)
(br 212 (k 5 12 0x4bd1569da51d02f6cee0c4d434aec2c2cb454d4d5dd3b96cc4a99624b4e197cdc96a6323) (br 220 (k 6 15 0x5155d98a2aa6a5e92da492d7c6351b5a55d516628aa7ea1a5697a4b4b0d59daee4f8accc68e97cdc61662baaba8aa3aa6a4b23) (br 228 (br 176 (k 4 9 0x2bc57da4124192165a9bb851d18a6126e91) (k 7 19 0x11367559474b4a961b5acb638d6944faef95685916165a2b32db894315f4b1072d2a723686ba8e98351e8aa6cc4579c248a3abaa9aceb22c52b48ab1a8e9a54b5156349d6c662d0b22b8aeaa6a8a49d1d468af2458b25)) (br 236 (k 5 16 0x11357515536d230982e6b82da91dceb448edb4ad22627d5e93a3b251c28e937488c361) (br 180 (br 146 (k 4 8 0xb7c4c9da6caf0c5344b198a9b8d47515) (k 7 19 0x12f566dadeb6a15e41db75ab8947d2945ca9474bf3a52c9bd4db763da3c692f2c4b528cbfc29532bc83aecc46b571675956358598aea4c547aec8c6897f151530e4e123662ce8a34bf0a44d8a6b591b0cb4b0ada91d3496a471d)) (k 6 10 0x3cb3a60b456d30aa6a2b2514648a2aa6a4aae98d6459516a51dc45ff1abbae249969474be6f3115e6286aa1d1328d2361)))))))))
(br 60
(br 164
(k 6 11 0x12316b3b514658b1304b5438e63ec9c918368fee31cc368fec4aae622d64e24693e0d6fa2a943557e589765a9a22fcab2c4b5698b591c74496beb484dad6aa4ae9713)
(br 188
(k 7 18 0x14f9da6d1d44ce12baa6a5a246a0db585153a5a475d226aed352d2c7162d296b3d6b51d23db8ab8fe5aa95133849122ab4a5bcd29ab5a8e9ba47b72b94b254a3565132c5064b54d368b52c52338491b4e3b3128225b592fe4e1ab2d899c3551aa65c94ad)
(br 196 (k 5 12 0x33d2351d711074547451575b49b75d55fa3b2ed0ab75504bf1641cc6d28edb48e9c2d12b525) (br 204 (k 6 16 0x25b13137b6a8aa6a2a5bd956154d4b54565ca6a8a97e0cb48fe51c571625b8be694d1471551506d0cc4ad22693a465d5a1c1a2b25) (br 220 (br 146 (k 3 5 0x736452332d15) (k 6 19 0x49d2f48d2b455412aaa0a8a8ea9aaeae2d0cc4aea2abeaeaa6a3b9d2d223b6998e159107f04fe2d825e9a665a449b20da19886999f3111d239da26939c28edb4658e6708e144ed2d1226ad)) (br 228 (k 6 13 0x11d25a69a829bb0a6154760ccac54b7b075d6951db4cc4475a598e440bf52da49b0e47198983505a165e765dd676854789a4f552b4a6a8a44d1db4b828a8e325) (br 146 (k 4 8 0x1850b1d2cc54553416e5dced362ee268eda515) (br 86 (k 2 2 0x29513) (k 7 19 0x25ed2da497f04b4b5b755f4bea5aa6ec470e8493a2a91dc5410bb92f2c71636907954745555d4774badb4841a3ad2da762a08d295c7b54c83476e2d0cc45a5a196a2a5c5b157453ce344c9b2feaa96abb6998a3b9d1b55148128e91a6c71988b4cc62693a3a2d4bb2f4df70e44b493710a58da66385296aea2aab844dc60fea2a957e32d3641cc6d28edb44c5368e8d38988544ed25653729cab48dc2d1)))))))))
(br 164 (br 44 (k 6 10 0x14a3f95ebf11d2b4d5a28fe871aa62ac41774555c6d52a3b2f060a1c8e354c5304e6a7a971319ee1) (k 8 16 0x36a3aa2a2ae31cc8f274b52264d886a58c5588e1128b13696b6905b904e14553a28d6744d4b1e8da2bce13144a2fcb72ecc558d445794a93a26c116a6092349c3f90abf15121af621dbea3cbc6a91eb15289bced452969fa9aae923a2cc453c952757829482bf2836705fa1ebe91cbc52ac46c515a0d663a4bc98a4b692aeb3a8f5f16b5527695d2e262d537709243156a3685b26ca32d46d27461146c1c88e114a5797e518d389ddc5fa26432266f14a70d2c4a55c6d2d4a316aaea2ac1ac86096aa5882ba8b5516b28714a989c28ecbc2d54a57afca315f5f8b5515a64ae97132486497a96a292f9b8a5982a528caf26dc62bcb528daa4796219f2f10abf44d1d1aa609f4af28ce114ab1248a43844a21d622d419ac9132ea89ab293abc91c745ab84919668aac49239)) (br 188 (k 6 13 0x25a92cec9d90e67cc498aa6a3c4d1d384518fa3687227cab18a5aa545ac4c5554a4a89a3a96a8728d2226e690e49ba4762496a214a9293a2698a4aa45570c14895e529a46d1f49359) (br 52 (br 196 (k 5 9 0xa3a4648f4e8711d43d7c989d46096aa2a3a2fcb589a4e5b4ad3454acf25ae1) (k 8 18 0x1152e6a0a6e7f13a6d55caba83452d4518da5ab045aabbc118a2d49d98a4a55eda1b4b560ec4b692d63582e095508637cc4b122b25d892429f2d456aab68314a571a564de355d655859891592a4492d444bd2344eda8e96d4758a4bd2d3151dc28af38497c4eaa16a8716e6fcec52ade4091ea2b3c5d96ae19884fabc9b28aa9c4d1d92da44b515aa9a219f8d1465acb4bfd351d4555d6166245585928a7ab2a0b4513286a294f8e8c1c6d53516ba384cf8acc4545479d8a567a9b5511d5bb0e4c66f25b4f2433cd335457a2769386aa588579c289da5a2244e16298d6945ad3bb4d55952d38528269a6f15153b48c31d5154d98ea4386d295a2619ea0b0b2d23641b425791e4ed754530b4d988ada8ea995e41cc54f13798abf5957545546da244e16295a44c9b3068ad664b99)) (k 7 17 0xd3474bf44cbb26c68a94af0ab2bda66a9a26296e5147f5f92a7314a578615a4e660e448e8be21c95488b75791c93a8a8e810620a3ae348cc46d5ccbf344aad154a21cbf1ecb757936cb1966a98217acb304d53152232cd53073eabd3c248da3156d48aa2e1))))))))
(br 90
(k 8 17 0x47495a4e91e146c9224dd2d448d930a5fa263888f589b560a246b310a5a5a8998d8493927aca3a1129cad249cb7aea3a3865a1d08b4ed123598e7444d1ea1966364911224dd8258a26624d2baaca3aa28d92446099e6ca26624c6c2650e16cb12a490248d546c92233cd9708cf224b1364aaa469b9b2e198931b0a549c939c8b523886ae55450ab6796e5d982e1a492b49d1bbc8a2aaaa0cbd2bb0ab44ba4e5384a963275851d16244cc5220e651956a92dc55a46b1618b12042ac9348d3b589a6892455e29a44e5a8ea64bcce48da8a9b9a5c2c5)
(br 95
(br 108 (k 6 12 0x4945598b20e7691a5731065a5e87c58cb26d0727060d55792cd439291224cab21d5a68860d54abd2e631312548d3a58a631d) (k 8 16 0x57a4f911a7491868e9c48e94d474476ce59c95be4b4e2518df28eda09b476cf25b0a24275be5559e950878984ea56cf2058657ab44f9561cc812ad8630e4e8e95ec512e3f9765792333c975187f12355b547114e2f8eea34e8491a4791463fa750a1473150c1ff2228cf29d448714dc7f21c4da751a0af26e8a428fe519a4147552272d948510f5415a6924910a4e8fe51a24a289259529231d45db3c870cf3eacea1a14b728cab5485396e55b0d2744caf62b4437d433551237cb7989316895a6284eb0d2744c691126aabc5a48d4492a68a949211689094b312a6895aa51569bab862a044d9949d10ed51beab3f81958634a251525c4ba2a872dac429d5e5285b93e9bab91326caf5184f956abc4cb6c1))
(br 105
(k 8 16 0x4c4c52bccf15646936539a2c3262568ad3441f6b2a9619965d9e4316624c4d18e8d15289db44629a2568f2a961cbc549960e2a9264d53664a16653b666224eafaad232652f14e428851c552c368a1c5981f64ab330cbd44857b8c96a252b629455a48d1e45b568d50823cab47197b31166578c3ca48920b1522166ad224a52f429c97b4af6ab8d248b15324a525166891765ecc5b20773d8ba338e256b0c55aeda313038cc53626d13244a55994e2624bd5f8994ab36443d2347914ec3167494484c8d623d9c2cde42d2a0d659b5bc933d8cf3115f4368859a6ca52cec3568a711236849428feaf1a4449695649932afa46a458ab1)
(br 85
(br 145 (k 5 9 0x489b2364d11a254b0cbd43d9c689666c8af62a36255beb110e3b92ea31314b96f33ece4c68f4b) (br 150 (k 6 14 0x2a4186879b92a516965194b95a8628d4389b442b28ea55a25ed842d35928d8233d52565a233d33250a3a1d4b44c5b28d8233d221868952969234a568851b452b31061a9d27516264a8972dd46c5) (br 155 (k 7 13 0x41cc549186d11596591e4c52ba3a365babe2dd1b9d925baa1c6297634492384b6264da51d5fbd8d5488bb6c870d5cd9baa545a51b4c54d9d86ba9862cc52ba3d2c3148f37d86439592649c8fea2cc51549d5e12a5eb7cd935522b1) (br 170 (k 5 9 0x26292d656715ea32624954f9da7ea19434fd3b4e636a3898d1e574b) (br 175 (k 4 7 0x92a9f3b4e51b4ac3463a5295f41) (k 8 19 0x316b26ccc5394a5254acd550c92a920b761f1641a8f590ec5124bcd989255149f3ea867916d5754598a7e8a931a3a3498a269c96ba1a564c52b4e68f9122a8d94d9583eaa5793664a2a4d9b08912f460ac4294b1688b12ed2ad998851b04a91a2b1a484120d395255b4124a8aa7293a3695a86b0a925694d50d154e51b4ae977d27295a8e4ad1b4e467c9e83732620e6a7c9676a3a868aa3a8da721572de4b3b44d3945492a269fca489c6cb08af1b53f98a2b4750e9769))))))
(br 145 (k 8 17 0x32ccf25e4a90e3853151d545e99f411295169697cb4629be146c12b5966c9aa6889528d2f2c5868d06ca35754385eb2cb333cc397897518c3588f4598fe4999e2546b4bca31a34b214b14691c5792f4b90aba8af25e9625d2a21c6716697519445e9666f92f2c5866796c5995e26c67518c3588cb37c58abccf4b9946098a6a895a6ee14c51d658e14ed1d495316f92921d86679bc3858628d82589be4b9e433caf1e6ce518a32cc9333e5e0aecb10e56acc70b3cafa586aabd6283) (br 150 (k 8 19 0xbda8a48d2c6898a9792b370af305a21666793f1325447a8d8a18268c4caf26e4a314c198a5c44a4a989a2a2946214fe1326d1667f262a34b8cc2dc976891228c4ba4f13628974de623d161629526aa4a989a229e9ba56c518257b448995f25183314b91c4a559264a96291225254932c5b085796e97688af49cc392a6251095629526a9a245559928c19886793f130a36292a6aa44e121c5ba6d2e5b08d6097a44ca312f8514761628c333cbd988b72bda24a994224c1688b3224c1628c14564a2266216e60b44892269ba4e4dd1328dc2c549462cc52e6f13f304a2a5da2448c392860b44bd989e42bda2448cf27ca2d3d374ad8a2bc9b9293b9886acec4aadd1a83) (k 5 11 0x7086898b3b2a462b852a4ec9958adc1b3313856e8714b2c6a6afa7c2aa47accb72edc23454b2f))))))))
(br 138
(br 145 (k 6 11 0x524c3236b9292cd4746199a0a360d3cbd5ca3b411a2a39825263b391aaa49498eb652918629e95aad6d5c912505422bcb130da2e1) (br 105 (k 6 10 0x4bd1b23a43a8e619412253197b44689333911d2d92fcfb1aa915a8e852cc51d68ca44d5472632f89a3ad9) (br 95 (k 8 15 0x524a32e5332bc4d52f475733915633a8697986518494bdbe38a7219f414bd824bd63311575a4a35c8b91d4cf989319c9254cc97ac22c8658eb613057331a091354539a6896ce5494c49ca6299d063ad10d54bd25688a32149d224a516e37ce2b9988a89134344ca0d25318e8b098551ac9132a359548892f2a4a5aaaae49b2942e49bab94699cc4af266abc4d83291414d66e9585396f434cd374ad2f4a421d829c8a397cc572077a1cd52f8994116e97996d14c63ad9) (br 150 (k 7 14 0x9f0e151a96ac92ab70cb355722e4bb2dda292cbc68a4a4ab3c50572a4a4a28ea6d3c1474346ecf1d44da2186b9294bd98894a447944c61a2698a8d82345554c5c2ab0d189855a2697b463a66a62345c283097c4da25c8a4b0561474b951e620b4894413353254d84b0d642dec2b94c45853244952d170a842a6829ca524c5c28d) (k 8 17 0x4cc7197b431254d6b2cd0d92c65ea4a4b4f2bcd12c216e15c834cd9e5ed65496096232cb326ca56c89760cbd5ccc468ac298c741b2348f238cc51e1b254d84d18d8492f4df1c572e12b45a5515ca9244d4346e6219f132269fb0c68b846c9a2274d1679873194929a9a9a4d531a3943584ad524c48b9366c2254a3085bbd2cb1a19bf3111d52e8650e6329286476f256ce42be626193725162a5ab2a78d1304cf98a4b1ba0895a62aca26b3ca498d1c4c63694d06aaab05cb2d1b70a926ca622ccad3554d43abe344d91663347b5d854aeda2e11b3319796d584b92f4d9296a3a5f315b9310aba873194a9a4c68ea7d2c51e636755807d23d732f65957608b720ca92c41ecb997a52bb2ada2e11c2af2ae0b1b393f53a0a6a2ec9f316b737cb31828397cc52f37)))))
(br 142
(br 145
(k 8 15 0x12f2fccd12f65a4aa11be92a5eb11672c6920872954258d24b9979632c459d7e589675192b642e5535165ec096b6a96354c97a67514f56d5164a59d27bc925b8b449e866d25beba859987490b5d2712b4aeb4554e5ee146c1c2b927aab514bba4ed52148f28ed62e53d6f825d6752556a9a8ac914665b664a29ea9c955b4f637410d3354df5884999f6767d462c5515f95151e5e384588f6b9147be8d33cb467a59cb68f669cf6b61995052e3c992b93549ed163e4cd51266d1162d992ce42e51b24b6f438ce54c6fa5e8da4b4f27b1f4b8b7c952f29eadaa71bb392f5be8f31)
(br 150
(k 8 12 0x5999f6111262942286a2a0d245c92f47ec2a1951a4ce447ef250c5f92e8fae6c217262d8456d735150693290cb16ec91868996a64ae497a86ada3e9599ac5b094344c5996e5c9533d94362d162e5772f18b39a4b8461996669434e57e4b851e76564bf55b7ccb0e2b76494348832cb764c6d4223643d9d13335c331266584cd2fd13a18cf44c4b99f614fdaa2b2a199b414c6365855156451a8a6a99f492938529252565c2a953f978a3645b14bd59262adab297dee72d1)
(br 105
(k 7 14 0x1664bb54cb508e2284fa62d24658b333e4aa4d042a4691e461244489c49927e65928511e46195ec962ca44f4bf524fa388a1a5ed523ccb27e59c9542d913946ccb9f8f6ad94a156adb2e82d104bd0a2adbf6932d924bc7132c8f50925125284c58d895315bf69589a331)
(br 160
(br 90 (k 4 11 0x139b6a3e95a86c8ac2b9193494f4c4ac331) (br 100 (k 7 15 0x50d395cccb46c19ab39ee4aada9e8f91f5c925a4850de51f524db3f16755e4a2cf259fab61bf3b27e9e284b12e56156e3693a568fa5c4fd4f32c66ab31b47d439294347d72494cba4acc37d0ac486fa14a1b0929a18bf565960e15bb069db35598d9292cf3b92cc423eb79292912a3597eab38e869c8cd56466cc4d18d8bb21c55afd96cf) (k 8 17 0xcb2ec6b2c421e7e2ed9e52b4443ae433596a1a36e12b25c9b33129ea3a4e50d2b495314a9254c539366b2384d133c5c94a429b3319e881244d5284d92a4a533d46525312cd62ab12a2ecb3549c26c9620bb54b44e116643962d9509bc2c5a25c9c66683d94ab76a8d56794f495491256890a6f987312944790a519aa9c986cf559e427e67a44a5689c254962262d958492ac26ab44e150a0c6894a6c962344d950a342b2b729caf2ec6aaad39688ab2ccb916e55b55396c9be10eb71aca3131525722e4a52c9c26caad9632ce1152ab2ed9e971895857250d250f252a925cb54cb689252ce72262952a2a5272b91bea994826daa408e65590ea1234b12ea9ca86b94c5b2bf)))
(br 100
(br 185 (k 6 12 0x1c65da3f7712f85066add76bda5655a3625d5765b3c344e1a494944ea29ccfc9ca375b23ea79513232958539928515c258cbe9369) (br 190 (k 7 14 0x46c97c4d2b47c4ae92b3ada89a8692cfca4ac3852565e450b0b499f9b446e7f5b065a869244cbf629295864ab316197866ade8642a723454931596585398d9494e64acf1428f86aac4e158539a4949564914a64b69) (br 195 (k 6 11 0x25e8fb0a972564e69292cfc50d1355ab62ad964e636cf27e19e94cbca7c6d33988a7c6c9fb7cd58989fa66a7a5f3127f294e64a1ab2f1aab7cfe9227edf32e3f69) (br 200 (k 7 13 0x8fab648ada9592f4af0a9712ead91b2ad43bb9515256ea3acc978cba193392a369cb3ca9ad6b1a725455d4e6625163eada9e2734956d3157d4f2ae8e5454f51d4537cd589899262df2dd479989cd3e3769) (br 205 (k 7 15 0x9721cb751c44e925267644ea2a1ddd852b2a4a72495135dea2cf1295be9292cfc99d6ca8a7694a7224b3b4e5474cc6fcbc5c9c655adc97b2cc2ac271c6e62ad89fc949fb7d1b35547898a8ad72f51ca39ab131aab7cfe922629cae4e34a63f69) (br 210 (k 5 10 0x4e4aeca551139545299285bc95390bdade532f13b51dad56556df27e9da72a7c6c5fb2e6369) (br 215 (k 7 16 0x354df494895894555da27095b50d1f55ec3491574cec26068aaeca44be9292a3f39167a4a262cd7792d44a8a722535155d5d2ce92ced391979799ab3b073f3071b4cd4798ab6276add9d5355d47139a28bf5c9ab2fa484cc94b5936df46cd589865cbd5b26ccd44e3f69) (k 8 16 0xcf624871bea72c271936b71264393e2774f19653a24779799e23ee326d6e9715351d894e49ca8f592b2b160e6227f675d55992892ac69255d1b2654735626ab176b3859d6f3154676ad93b56d6754d57a48d532e9e2cb3b2638333d29978c1cc55b53e6655c4db7cd589afc2ee5ea7a3637d1b89a3e958a7cbd1b2771347f2627695d25594a70a30695d256744c59ea268a732550e7e2369ca5eb647c9155d2b256286933f3689cab761272978e292a364cb44e14489cd856d364b6b84b1544a10a1545aa5b997492c2a8c95664bc524a15bd0d392a3252b29cc6c4894270a145093ea9b064e4e11cd2a2d50e5fb2d9f5f))))))))
(k 6 11 0x1332a33f50c2de8aab9464fd5b4ce72284a5a8b44ac95b2cc8558902b88a4a9ea1206d24f4d127f25a88b1345259cb645caa26c939494b7355a329))))))
(br 146
(br 137 (br 150 (k 5 10 0x30cd2a2ac266ab297b453b192509a25bd673467731) (br 105 (k 6 10 0x1594d53b5143565e56676d91923259ea68ab92e91b49b32925e6193b9fb44b5986a694b4fd579da5e389be47aab31) (br 100 (br 152 (k 6 14 0x29b672a69dd5ca6ddd515142ceabd2d5150cb3aae39cec4fc87526ee4ba3f354bd822af3b54d2f0ee4bcd50a30d2f6fda45592997e1c2fd612f6e3609bf55) (k 7 19 0x8552c356d2ac8668faaccbeae4ee66a2d245ad5355976678bb9786ad6676d9276bb8ee4b945559455f8a1a9b5759d3354545af8b0da55134545dc8a8da75e50c584719da9b5754533d29514cf362cccf266a2da72255d2b4bd335270e53549516fa516e60b6891c5c126aa2a44b4a3ea6d84d12cf51a58a6d5cc8af78759eab29)) (k 6 14 0x14312eaba86d918aa1b441c66289761ce6c115760b22b0afc24556d194aa258867aac9118667956d1988b792e539aa5faad53156cf6c8d115667b65434b1515fa621826cafe5355)))) (br 141 (br 102 (k 6 12 0x152a148c9f8b755d822454567a46c91629189daa6aca6a91a442bd5c91d15933116e91932d114531aa2cc4896489f2258268a4729) (k 8 19 0x39a9e344ba91d04a5aaaa09a691ca4b3b2e91a9f39129489b26889dadca7aac609769b1b26898a5516e5d97c5098a5e97669129565835b94b9da46730c932d6e5d93a5e98a509b27d3c8564573cb06c9314d12e852e76949e43c9f523b39232ac0aec933ccb274c52856e59956911665db652a26cd9518c0cec9f54cb748c4f95649a469b58812283649b269cec649a76b2cea7c8c60946cf43cc45659233db268a7233e6327)) (k 8 19 0x5052954cab89bd2d5555d6397941bbae2b58b14bea625e43a7ea5b24d39492f28e6a57cc40a309d64a54b15bcc493a9abe9b0b5936c92c66268865ce326d933134652cd026ccbabad663569a5a6696cc53913127d39224d52ce9665d1563649a6c309b4f99667986b5a73270abb3aee9b82549755aa6a2a6f4f1372769ea2a2477156d10ab5f97a156bf608c159962479469b988871dc974dc28cf65f96747d0ebb8ee4b868a66bf254b19bcc49b83fb24a3a08c9a4851aad534de634f0c92f47b2b50e6896251858b453d9bd155e19268962bf1922c4c12b8d74b19258983754bc5bd564ee521833113b4f33d9c3451fa0a7259cbf4be6294cdd862a64ea926a8d132499cee536728a5153194ddc346824ad3b648d1136c94ee623453b94cdd9b23)))
(br 152 (br 137 (k 7 19 0x2ae9aa9aa1b051b2aa6fafcb49b237c8dcbc488f2468fac1aa8aba66aab04df4be9aa2b245a485649a2d31823051e54d46619be2a71b5fc2c2a9b24b9345c5314c1215a78d91bbfd9c60ab34d2cf430b930ecedf0c1b0cfe772d) (k 8 17 0x182708e364d34a392e1936f2cf535169b2328e6794754e473918667a9a9cd85432ee978a2d2c59eae42a54a5a8b4d33427cc332ebaa2a9a5750b2f25edf25e2df5d4d512554fac1649a61129ed9c57551b3a8e4ce6f4d11fbb92ebfa9adf91ca404cf3ebfb5b5ab3a7acb918364c1a6c8efeab93996a8697c9cc5a6aa29595a4b4ace26eaf5d1b34d514d096b4ed064ec731f54562aae960b4974713069659c739d8cda6a8ac9aa92f344979365c99b5d555451975dd3f49d06aba084f56655d9d2791826d92b32ec26d92bd334a5314d169844d656913b504cdbc8cf20d8b31489ac93b506d2c127739141536b2448cfb4a469cb449d879ac89b4a89daa691a444498a70ad545a582de76a9a46915159ac936e37e46c598ab996c6cb1)) (br 137 (k 8 16 0xa1b044ccbc4f636099688a15cd855923c5da775346e5e04d1be6550d84b0a4f55a6b84649be6a8c324ed5688b934545324e30b9709ec689c28b97d2430da2aa98a4a89da9c8749c18b4d55d8213ec133cb36a8cf8da863054d50d5f4b55957276a68bb2ce5e6fcb52e2b48537c3eaaa568ab62b0427d824bae46a8ab60b6460a5e50d276ab457e345491be6a91b355a2628c1354df4ce932d5d431636276a4a5d4d6f9aa60d546fa9a2cd49555ab456483ccf448ab45e497225023892d48b14950df46d8aa4b241755ad925e5590e61b45a729061ae489b098a2254d355434be9246d4d50c60a4e6cafc354df5c98ac90bf25d725354362a4f2d34e5335) (br 143 (br 148 (k 6 11 0x18a4beef2d12ebbc8c96a3468972334c1aaa6ac919266a96918d196aea9ae2c1c4d54ba9a10ed1524c51aaa6cbccd648912b541344d9698bb97264b7cafae6a3aef3953647452ce66a7b27) (br 156 (k 4 7 0x585372c2a59479eb84555c37749ca3) (k 6 19 0x26b4509baceaaddd459792f52e86a68398a6d150e61b164dec72f5f45554397ddd715942f77762cc397d7d3d54c2dd968d99b35b0b85270c91f4b9a2a4f41))) (k 8 17 0x1471c34d544a7859986a9a8b4970a7b2f29295a5f4124e2a693cf5c295a773925e4bd539e859e5e518ee43e356f25eb2cdd5b50d2b0cf97cf6c229e3354d68ab7790cd25460ae69f6119b431c25ccf6824ec9eb86731b19a2ae96a092752ccd64868b34a56996b2a66aced4528a939274bcb42af3b49d5697d0466a8a68b4e7a12f64a82b929664b84cd34e5624ea29a2d52bec3a8edf0cd93d34b3a8e5ecada8e9117e3eb664e49c6fd1e8a49d1b51cdf9dcf49c9aa5d54da3b0e4bcac1a65f9974d1a25fa7b39939be0feb48dadf9dcde4729))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, false), (135, false), (130, false), (128, false), (125, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, false), (135, false), (130, false), (128, false), (125, false), (126, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, true), (133, false), (131, false), (132, false), (135, false), (130, false), (128, false), (125, false), (126, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4.main
