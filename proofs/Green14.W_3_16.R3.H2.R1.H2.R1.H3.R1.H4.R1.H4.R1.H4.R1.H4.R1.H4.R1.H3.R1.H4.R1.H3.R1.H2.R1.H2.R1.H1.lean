import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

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
    ClosedState 113 238 (0x100030040000000000000000000000000, 0x1060504000000000000000000000000000) ∧
    ClosedState 113 238 (0x100050040000000000000000000000000, 0x1060524000000000000000000000000000) ∧
    ClosedState 113 238 (0x300010040000000000000000000000000, 0x1060564000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (k 0 0 0x0)
  · exact (br 93
(br 99 (k 6 15 0x45ca08fa8ba1542629a210aa1294c52fce2598b32fca52f4f71b09c8f28ca1542449865897a3dc94414ab4e89f24c91a1445d25409c5422cca7528a15ec445f93a8297a58b54b7) (br 162 (k 7 17 0xd113eb306f5091252afc4689ba5a8ca4a8d3889a2e871628714a5021ed3a52c44276228193133cb319e98967a325c5093a4b9564d9ae368f117136c3344a78292e5597e94929445259695330e32ad15a52962b715aa08f2559174451b5fa06d5) (br 171 (k 8 16 0x12511159c8c1ed1b1914f050694662245d5a92a36a110a44a72928892cd1e6a8a533cb356afc2c2813fc8ca7529889611b6ff92891a0d191bca12fd5a4156e2fdaa5b1424488da848d2fd1630c6ac8c9e1aa3da34ad2f4a5309052853a1fe948a62e98927d1f1111f25232329425fab4d520ab72d84c4448cab5425f848d1b495128f1ecd5468953f1a261a4aa08b34692524b2350542284ad2148922242a34bd8c8ad3460a44450c6cd52244f94ec514ead5f924688bf11ea14664a13e8d2f4cc8f238a92a12c4a52ca294c2858d9058892324abf1868dc151956852afdaa6d) (br 180 (k 7 19 0x10348d2b1294de86bf917465294f56541492416ea47d43b5ac245e5ea6ab4274d21a65228481234a53c8722fc81344c522aa12f493111051255a68888a5a819e4ad2f4d153adc45c495694ed516681a469589c9252946489585435355a1a4391a2274e249889aa2ad6e2518a465175685f9a446c64391025e94249889aa5b8dc599a2415655355a48d05466222b5aa6d) (k 8 16 0x1151294f633b152c4a632a4e653f11e889aa7954468a4a34622185995455a6a8b327c47c942ae329497f1112d06599948cf8cab4d52463c94e55a0ab72d891e256f1665f87d2f49d478ba38c448ca5247c9448c6d8cab2665819488f27512ad14ed520ab70985696e6a8ab234c222439cc96c46529c08dad88c42248ca07cf2dabeaca8a9b732191292f355756c44664ab2e65034543493744d448ca2a44d4b17f756c482a335d40c8ccb4c224a88d2c8ccb515c0889465032332d4543e9121ca0781cc8d552579566a25b1b8aaacb99725b112344e977527691d8c4c6226a95a5bd748cc0c354bfac8d28cc5493a7e308f246762597328a9b4937b)))))
(br 89
(br 86 (k 8 16 0x14b94a72515a41ea4a2bca32323ea58694e4a555cb430ccf36e52b8911acaa64f4a59797752d1f918aea4b114b47724c25486168dfa59a5571918161a5668827d86692c5570503ea1c9f2be66678450b64a23f0544cff6f916a102aeeea5a3f3330855ccd1b27d652984a53791a268d91b5ba44952369327c1ad22418fe3693e3baad861264a9429caad1611b4994a5ba5655ca5bebf16e5f8b791a26495b697) (br 91 (k 8 16 0x48aa49524ca50ea5f42d1d49498e479e52a629114e94b1920695a3e0f2953148fa0634a74a58cd049587d316332d07949a921268cab2794894a48d1124d3a54c14bd222978c725e9f9fe4dccc2c98e8b496462f5034568209a3ea4434af4a53165a24e0aab091919b61be68a463623282a5b1b36e8a24a61a53233fa5c136366191f918939588a444713a8a0c6c8db0c3fc8c929bf2b4a8692547962899a371f23699cb48dc455248d3337c91c454a0b2911057abf) (br 111 (k 8 17 0x46d133fc5488f256ff51488ca51b46cb44466e1ece64e9115dd377f8548f252c6c5ddb71fa0a841fea1136934b6368189694c9ba6e2283aac23ea4b6e8206da3491a0a3c9d1454b622ab0e64ea86d62869336c604d14fe8a4fcc596a4b11af8274d12868ab6a4b11226b24cd1b18981a92abd068e46c8da3f3350d2b9789d25cab0fa626ba44eaaa2a2292a3653191412bea3cdd2f47d394b6363f898c452f1569bc6488926a4c6d2d47e6627299c6d2d454515419ba73191069bc7db70512950439a4e58ea71b55849c6e8e4151f28e4b62294c6c8dd2d8695a26bf) (br 131 (k 5 11 0x2ac5582991668c8d053dafc9f21c95923446bac3af292b3c928ab4bd4edb) (br 71 (k 6 11 0x558662da2c8d20d4149458453536829c8959fe8d20cab25e4a4651f4151153b6c56455126d18d9162ce9ba3f23928b7c6e5689afc8297ec7) (k 8 18 0x52926136a5c94673448b9194920b61165febf21c0e445a4d7e43a5ec3055d04fa3fc5d24d1624d8692b3c4195624cc52949517c9b5fb1c7f8ffa18bf3fccf8d9193465e19e254a563c64bb98f851253c953610fa61a6cd117a3fccf458952f48d2a586688c392afcf618e0c93b190e44394a7917e689a41173316c558d67f5f9b66798e7b1583d9dc92c6430cf61ee4abf3446a18f190e4679a4db0c78cb0ab09a24ccc33fc5598f231a33744d7e7b1f8a90711fd1a6297a4e952c30f67d0c78ca5254c9436e3250956a73449225e6797aa10fa929868d0c33463699afc97136a5a462bd865599e638559264fccd25344aea4a68c8c9ba4ec35f9eca64b47912653a34c5294bd2746383bcbd8667845a4a91314bd2a4a55f9ecba48cd14149799e832844593e6887961afc829255092e5f9c4cf11))))))
(br 109
(br 98 (k 6 12 0x48d111424b89994eab24ce42de7248eb25914287956569862ad6e41f12bc87ba49a48792a2152e4e94246cb741d56539e488a2ea098e12e8f215566183aa156e0baa3d155d4b55b19) (k 8 17 0x142ad2c4bd2acc725cc31562b55e6396f2b0a9828a514aaf24cc750c7c4f9be3d90e4b86fa4a45ac67340d2356c1c1238c8d29c9524d06e54e0491a568fa63292955a8308c9431f4ad0714a8325d5a8924640d235794a4993e54956112b12958e224ab24c975e92d13f0548d0f20ab7142af15e970df494da5292e45aad5a8f085579523d8328a30f10652c649711e98aad5a9511e26f113d87b8390a274b1294ab2a4836f824ce42cb37275424192ea921e5592f2904798439244f63893e61c655a9b25a5596e25ca12ae224960e11283a85298f9370c72ae633314a44c7d074ac63c560a16f054a62e18e999572f18f051254be0e3d92f1145c52ca632a7))
(br 129 (k 6 12 0x30caf20cad18657aad2323e246838c919a0a5a41d56b712f4ad2d55a3291a2e6191948d1756a82cf1264d9526286fa6645ab4c55594e22295a2a8ba3edf5797aa1) (br 97 (br 83 (k 5 10 0x276627b17c3d9368995697454988e24892e8a8bf43d2f45d0544a72d50bf44ab48aa32b7) (k 8 19 0x11314f09b43419364b6270f12341c6448d318f9392a53623e9893126e5d8141c144c6263b8774daac408f644845a2a956f81a4796aa4a8d9be8d08e444bd6aa4a8d9be912aa988c26fa55564b88d2f4634d8488d69886a4ac44358fe98877134af4492edf5490f2b7331271b122368fe4090654912459aca699e8dde42269abbab691c7c54a5331569112af3b07e88ccc4ba228aa631b19d3e17c40a4648cfe49a5c9f07e46cd226aa435a3e98ab56ebf0ab26c9d2449f888bf6f8831ac4ba6cbf5b848ed2439564e9a55917f391224ea2e91c655ac52265f8878fea98893e20c5f0f64ba6c255234b93e46d52bf5b9235355ad1)) (br 137 (k 7 15 0x58a84c51333453e94a8e91894a7ad58b822d1798aaa9f28430916d511b5093345e62ad23d26bf1175f83fdaabf2c4ad49a9c6a94e8388387f31ebaa7a2c9f8da52887a7f3b83ccc888794e5198395aa75faac62a325f9063548d31d26030902abae95db5926ad13ec52a4fa48d554662ecf09733e5a62a324a4508a149cec2a5368cc5d7edf) (br 145 (k 7 17 0x19e87ae6b741d3711aa09aa1395b8b916bf17ec718a5690720c8f504a0a6d6e07383a8450a6d8e15e13c6335b545095a4ae24c7d4c3593446aa6c524c2148f4688c953893d9aabbc94465223fa1e638294a93d91b8954d77356664dcc72c69bcced612a499774dcccc7ae9846396353666b9883a37336aaee6f21e8c93b54d7b31e3741266a09412b4d522aa6234d554d41a6a2d7eab) (br 85 (br 153 (k 5 12 0x4652537d072a6b19fe978ad3169abb84eebe96a1ebf53d2b4de6212d98afca1529052f60f1b) (k 7 19 0x41e8a48c6c284c618a57a9293d0487c95735a537455194165763282948a1979fe31c56b7c949febf8da0c19e98d3d475f94f4d9252b4a11f48b29e569308b09345d3c4b17924d172758c94a8296b7d7e8385f94f054a4316368cd04df95d4c639be2c6a9a1ebf26e54d7e83b1c5697edf8dd2c8aa4e83a4a679be0a99b491516e6bf262a2d9c828c641a1f074de373b)) (k 6 13 0x8d46487a0a16c854badcbd03dd7d474ed1799ac62669f298a52dca116f31257154989f24d06bf15a6296e2b4bf398c613ebf2a4b749b3c24c8351d7ec7)))))))))
  · exact (br 101
(br 105
(br 139 (k 7 15 0x6aaa7192a4a29aa55545354af59855d43a28aa6aaceee5153d32f439f8539bcdf27b3f28aaf83ca416e3dd143714e9110e6d9f8a29aa56a229f29c10ed2af59c9c232a0cfe8a2cc6d8e9454fd4b83c7c5a5415f68aaaa7a2acc52311b989aa8fa4715) (k 8 15 0x55d4526247a3a4f410baa3a229194742d238fa9c5068e6894e93abca083ea74ab29d1e56d314f8aa9aa9111153a8e44a823d917459f95e4553125aa6a1ab2aaaa28896aa2b41166245128aa46d18fadc93a8e85a46479152256e2dd2342ca622ab748d1142cfa51d0b48e9e48d0b689472ac54c8ca2c2d4f0f0d11f556459424a562598515559490a8aa22ab11155d4d4e112d129d5e3d8aea7a4fd1f8ea22a711d5565295a4e88b447d5b9314ac7549c576ab3d35647070af53e8e51c6d2c4a743aa63d827b29a394d4c6834511d42e15655551109fca52b4f60e368f6652828ea3315558b15542768e53abc98aaa3daae16df))
(br 135
(br 150 (k 8 16 0xea37d4a8106f6390251e8ab091ad121631e9a4093abd0f6448a7a87612869fc44beac2c4d362a4548d3a886e25612c2c4d36aa4fd4d4c432a268a2248d1a31113332b3aaad354aa918eb08859bf111bf6129e6fe25525918e314a9b08b4952a518f2316eb394f3f978b0c8e9a2469fa9b2fa3844b4a1ca1acaa14a529aa9a0d241a94a62db55156117d5169a29622b0aa46f98e55a8ad128688a9ab0afb5d0f62888552a04506c66fc36d24452f42c85ac288b7c29622456c2a9cc9e45154152511528b736d0bad95559d5b51d1f5869a5254d56d273d94728ea72de7e4cca556d415551151c506c74d91ca44fe52a6a8e294bb9ecc388a2b19) (br 134 (k 7 12 0x4cd3116ea19872b262a0a921aa79524a952865554acb4541282792867f2f25e5b8592a54952ab62a545564d98a89b5ccad98a3e93d1c29d472de7e5943cb16622b4d56054b29266b58b79f853b1485294abad755a48d5a09418aa6323) (br 138 (k 7 17 0x62d6756d43316366ce508d9a18366ead8dbc2a51e4ed8457b1eaa2acd51412dd5361a6847ada62d84ced5543a2cbc4e98e6653f5668b112aa999aa9f95956e8aa7c5ca1c6426d4f1529db79334fd431dd4f29f415594145d1163866622a0aa579a2cc4a398655e631f28a88863c46628ccac99a9e9f857da4790c7b0aa4d9a085ed06b21b37113a63aa454af69b23) (br 162 (br 159 (k 6 11 0x8593e77266ae9a34755c274739884de2d7f94a5f1729f0728e4be2e8f14737a163d90b4bd475589b53d3ea7117344f2aaa8229a4e9ccaf5dc662247a136b1aee7b239413287b41d56b7) (k 8 15 0x4646922483284a9256948a9529124a57998853cbe0e49d2b2534d0b254a9494a2494a933128e97a5653c1f56af1aba49ab29d4745d5794a3e4c56941d43939ab9599c839128ca524bd112f2449533115244aba6aca55e790592a4a0a5e959e54a4a46a8e279448710f3112b66251c1e54e68cbe0e4a51f4ac8895b3141cce28297a56a50e25691331129a3a5f074ee648c86922542204521987a41c8e4a527328d7ccd41345064cd4130cd15592f5e4bc913315651146461a82d6ca4f2112aca04d15c450a5e8bd253a525594451947d4d081cc9a2a4ca4cf750a95252f98a821a32f55d5b10756d7398d1e521a261ca45bd0507959474ae320df83ca63f63)) (k 7 14 0x17aaed04a3a6656ca5a0ca481133b7ac2be9695e4392bad96a9632753f5d4a0a669f93abd0a5c0923490bc9f59d2b5aab289fc1d2362d745694a5a6aaa9948aa91a892ab29252bcec4949e5a52a4d592f48efe46afad918ab2d766226294b1494a9622292aeca5434ae334d)))))
(br 140
(br 139 (k 7 15 0x302b4a846a85eb555550cf55d0ba574c5a3953469b65bc7422cc357a0e639be2bd1a1b4d11e92947d4109f31f56bacce96292a152cca20e5bcfc9f9948e13b752dd14a291a332a128a5298b3f2ba68abd75948d513fa4abb4531e66515338fa466f068ccc53ebf2728e35986a599d446bad6ca68a253455544ea8a94b82a508a94b567a79) (k 8 16 0x22252aac52a7e3d9575330d2330a5297656a92379274591561a6648d1524647527a0e15ad17569569a6a5aa2d24468a55595ad129a52a2abd53c7c689455ee8ec38d1338a2d24d15389f18c7b30cab27b2393abc524bda0a66295a2344f25051148c2cd2353a6668aae4e3448b23c99c7d06b72668f92313e5e9574753848962ab20da214ad1af91f286ae282539a347a792313a4894a61344a793b1c99a969fa8e9eabaa68284b3ae91fa488d68d14515a25ea94ae95637986228b0d768e99b145d68a5ed54a2a7ea4a9a5ea66d517aaecf6520bd3468ea4a7e89ca4a2a7f27166aacf63a0bdaaabb3d49d3391c1c47d792868aaa8a3ca42cd1b1d4453e3d8b12bcad6d86d1626394e56a247b8587b14747e5299c1c7961851ca79f8f659a0f452ab7509fca54b4ce0e96a15564cd4f4f62adf))
(br 145
(br 70 (k 7 13 0x18b1d4c5154b430d473faae8f18b291864594699aba46d294385068e45a672f2b96928c999469d4a54e33abc15694a9d57aa88f6294a14f612967a6ac9c4551b5790b171296291d4a6aa52875544a59e9aa157552950f07) (br 65 (k 7 13 0x11f0b22391e8fa1c672ee5de664cc999bc4d9f48b8f8a523c8bb593368abab70fe978d1478d122d5f2713d25f4147d2724f6b2826dd3ca0d74c247c6c9534f23f8729f6b23f33574fa2ed6f0b22accc9491f473787521444c55a2c7262888aa994a795ed52967a8e9a307) (br 60 (k 6 13 0x434d11414ccd197952b749c99a4eaf06f529aa6290ac727b070448a66f1f4a749d8e9f8a78fa2e22f694ccc718f992248fca4a9579114f60ea1) (k 8 19 0x85282c3aba998fa68add2709b574fa4b666539a2c7186af2aaac952b4c1c958a7578c329c8f9389ea3636a2aaf8b88a9f455a9c4ce2b1763854cc51114b3d14f1d83a842c8d26c886a9d170fa53a2ec7112af509444291f3456e29e4e1f4a73458e83897a3ea745c454d53ea2ec714e45a3d425b11e5290e4285e8c6a71f5333456e1a2a79395e1367d4cc42a9cd16391d8398553d2b0daaf116174a51c5113148553c9d1707f21cfa478bd2954e8bb1c2533d526aa8ec1d426510a2448526ca95b95e46e0e24487638671b4a3478a78889465dd3d3d225af087a7a662f11e5ec71768f097d3db362d7717caf63a9d3f45c8b94e47c7c98a222967a3551b8ec1d426f))))
(br 150 (k 8 16 0xb32922950213e85a95155ea2497a92cca1688964b494729dbe37ca78f8af9384da7aa52cd8f2905d534db1ecca1a9312cc890d68a31e2aa90c59f933204d137d4a50462ca4b34c4920f73f2666f85398b2fa4a944a54ac498ab34c4b28a87b1940fa9d47d8e47a7e5b95f15122a554aac529422177544561cc8df47d270872054a59b1c8fa5693a262dcdf8a97d2961688aaed2448b31be9ea94639369ea8489949e4578ce21cdb63a4e06391e5ba227d8a9023294aa916447ed288a16794a556830c5889495291b4a5491116191653c9d5e5ed3313a94956a70a7344b6cfa8a3fa3c584853faf6a2a66af8f828e7e59924949643d9661dd4aa90fe790aa4cca3528ea89455be8d) (br 160 (br 70 (k 5 10 0x514a5454853545e87b152a52cc6c8f3156f8ee47d2f12d3e29d3d9386130d5eab) (br 65 (k 5 9 0xce3babc455564bd2ba78ab8fb1c455551948510ea555b7d2723e9394ab7) (k 8 16 0x2bc4fb1cdf08742aaa175aa52d7c4294a8a9aa45cdf2b6a651a7b4b0e242aaa9e9aa5662a471423e90a51492aca2a2146d30c42922616c857da4d945555214d22167f1ec2858e4795e5bc54a554aac4eaa246c689531f5ba4e2158e4f9be2155511294a1aa50df296ea38a9b1518ed55096c449553554b9f894b6d7da69753554d8a88952810c9b5ba4e4f95e6f8db3f1ec54a942bcb7548912a5b2acc5556650cea8891214a52a56e29d3e57842d1d875dc52a1c576f88553cdf6384a51b4f90f1723ca727ac288928d3da3931a7b1c89a368ab7c21b45b488b90e9b2b4971f509bc6c823745c2a94d52cd3d30b1522b9922aba14aacd155d4f515368d54a61a0ba654555242d1b13f1f1a2a71b24e90a5c50d52952b723689a9e8fb1c284912762a21c915290adf0c33468a9ec9d5679))) (k 6 14 0x1150c583cc54f4fd1b256df06ca9c1e6d254c1c68986af31e2aa4a365253186883d150d88cbc9fa624fc99da4d24c4b20cadf31db2167455551554c744c68e2bd1146e5e295318f95d37e7f29)))))))
(br 111
(br 98
(br 135 (k 6 19 0x27563aea93294443cb1b3102b4b529502189222caba68ca549466c64a459467324ed148fa561e54a98cb44ed3145cf22c9316c836d3555516331526252a2b0d) (br 90 (k 7 12 0x14936441e36ba91751c5941d5f4516346cb0ae73fa2aea27e99c76bb19232839119fa63372522636361c55262af4fe3b55040ab561166d1948b2c48889ec2cb3c3cace3251d2fa4a632d28ac48f2b0aaa96a3315) (k 8 19 0x51434a53111299894a9fc3515029509a20c8a695b69081b49a28d348409a4851c8d1064509a506344b24351b47692102688fe50907691065bcccc73ccb49da6e949294cc94a5699d2c59a9a9fcdd730daa49a26516c6893f9ba3e999bc95a1667a6683a28a14a51742c79ba805b52eb2b1cad5b44d07a6ca4baab7374cd17ae933aa888a76859ec94a3663a8acf13729d47468f25895ab39689d2bb290d132961479074e8b0d7549346528d19e838e84a8b2276e268d34aae262b19)))
(br 104
(br 135 (k 5 10 0xb7162894346d2aca18b24b541aa8ad86a942c491296d2c48b228cc74492d8cc544a5374ee8b07) (br 105 (k 7 15 0x58d14952148b96e22f45579175a849ab42d526a92c45890eaf10e9baacda5148bad45895a4756a6d2185bd15572523cad424c815695e559b4a33f13635857cdd0647a267b1524a9451b55e29c9326d62890ab2bd1794a6e57e570711a5156245cf62a4b129c891556e2c49d23447936b555556b316a58b124e8b2448b1312b52763315) (k 8 17 0x36d0b1155890a4892a79122409525893a5144591e6d1ec446329bc1ccaaa89128c2b69a504792a63a6d1ed074a90d4dd555052d29a2ea22a91654a2824a8524092252da4488fa40925891643c93a3e9225052b198aaac29c5551c935985994f451546528c858c81654aaaacd564aa3447af2aa97357d3725e3dcb48bb12b0a17552caa9a5e3dcf67e27f291e4a21451754655cfcda4bc9792f50636baa7e57d14a2d9455d75550a79da82a3a5f2d5984b622a90e459528ab252549292a4512cd5a2ac8146d29c4a233f226a1a3e5556108511014352b567778e91d554558ab579468745e0e27ab0da496c442ea82c4c662ab5)))
(br 89
(br 105 (k 8 17 0x60c26e8e4b1115066ec3ace4a43f91e33a6c4b67c94a7f63a3947bbaaca38a70febb91f0755daca390226e228d947258a1d1d3711b4566ec5afec3aee5712aa755cecabad633a8e07fa391c571294db16bba2307559bc15c674de764dc774f9ec569165588b548458f67f4e94722a8dced2a1d55521a8da3e9548adc8fabeab85bb5555154ab88e8394eb5949294ad1b4568e25b194c51546e765f55712ca723695a7747122b78e85aa2aa12a49188b3c1aa4ea3654cf63a9891b1368dc1d1308b46d9ea3d0e5226c4e8d27b2de6e52d156ad314de3f17) (br 140 (br 139 (k 6 12 0x9fccd294ec524b76a98e5d66e94cf55d0469147594a768fa6e114952ba35a34de2d91f4dd6b450276e33d50529574f22751b1d) (k 8 19 0x1372773347c4786e9f8b596e952d66da0d145bb3abea6f495744ee675508d96f3b9bcf4b396e53a6f2d27658d3fa2aeab6933aaaba4ee7b5911b9da7a1136b62aa2ced5f2dd599ba3eaaa5b4d1374ce8aaaa7a0b3c6e7ab4c552d53555514a6a8a4527aa29b48aaaa952ab9952677470a0b554d5855d1ccc74a9222553a2dd060b114469568f24eb555516ea392695558752551a2c2639ab471ab6b122935ac7435575a280b244cf702d515a6848b452d692d68b55341d55a5aa9b45556ba2c48d1d4552d4a4a3aa3b54db2909d13f9ba3a4fc8399a568a26695a572a13d9ba56ea28a952448d3a9334a43acf51d0e23a8fa50abb2d5a89da8ebaa924fd47a2cdca2ccd294ac9993a95db44a8f25ac75ab11)) (br 90 (k 8 17 0x1294fc8da56a3a2e55d1744e524ed4745e6e97cf49edcc9eda445d2f9ed7c57ac68d894c6cafa2d044f62e4f60e2baa4b554594a3f5513b4f49b379064fd5627a98902d96254915b29a58aa9e46d234914a4ad257221366f20cab06b4bbe8a946ee60e21c52a792bed220c3653f2790755af969574a952529366831d14547d614f5416caaac4941079a0e1d55222afb48d545d11ac8b0b5589564b3152c2ae902444a3c7d1d2b552d496914888a3ea96a4922b712474b227ab095aa9574819493f4dd1f51d41476932d) (br 85 (k 7 14 0x47d1d09a47a524fd1f9bd1488a3e94e548fa3a94dd44bd3b4c51f4752b65094cf6222b61a8f8952b63ad5252af83666f3d516224a60e8f929524a986a949893bb48a5285b31523a8ad54a694aa29455563e2a44e8e23695ad50f2a4952958e98559555514d586819cb73ca6c698ad04a4a524a4ad52aaa4362b2d) (br 150 (k 6 12 0x4a5490ba888e23c89ecdd4729d1aa50794a54b755948fa1b550a346aca5526e53a8e888e2751611a481436d315) (br 165 (k 5 8 0x27a88b5585097a3f416ac3486a945290da0d1555) (k 8 19 0x1dd8f45cc730a4d95a95e6c254de4712ba3a0c4f541445aac2b32baaba8693b435175290d14b11a294d5e62b37282baadaaea1a4ad074aa2b8727a959156199e4de765156d575158b9158894594df45063e8da224f56d5762f730d56161a4aa8a5162e8f8d58a91f1ed5b4ac8aa9aaea8b3b9bda489a768d8d55d54594a5644427c694bcc36ac3486a2ea551444893bc9b3159bd7c94a1a89a2a51d174bc94cee6f55)))))))
(br 86
(br 82 (k 6 14 0xa488f40aac83122a113e26f1f42d5687b6450a248b86d5263e949795c495a6613f653086341257472830b52485cc45a5b1666caa4844d9549c0ca61a113414a69a25e4f93185c35374a51b2ae5ac9) (br 131 (k 7 14 0x5a591b29aa5dd5351d992a429ec64ada6bac3d1b57e8b2928a5a8b51a15f68b4970458e665218745aec648da668ca56525372a6533d0b58c8af699931702052b4c53db4ca467aa469698b50d3b49a5794a5562d3311564ecacb4ced29648aeca4a4ae33d4ee331d) (br 103 (k 8 16 0x28d6a6d9a6147475586d9571d2af0b25296c650f41d0c4a9520d68714c869026aa0c8d9dc649a63b96b1d4989523287a1c9361883435194b43bad51d4789330c73205533548f8b849c6d6e4fc2f8e66711e070ce175dc272dd571f064c751b4345f47e8e06757d1d0620cc34388343ceeab8ab5bcac498fe69906618d320cc3b39460ee2fb4c8324d6e8bc4c499b64195d948e634c8347885a52d34b50f868a4aba5aa448f2149f0e664a5556a7) (br 68 (k 7 14 0x21475254d5685935dc6b47d691136196e2dca329d070f129544a95168247d17b49995c4b4aea95576325a662254d59e8db1694fe5295d7c5de5298a375342e1a21a40a169f9d47f1565ad311b594811028dc744bed2c09b30d4a90d1466d2052d3a89d1cc6d42b240de7727c816a90aa1) (br 152 (br 40 (k 5 8 0x21aa2da431544a5a6ea09428796ad91a6559422bb4524886da59329) (k 8 19 0x16522f4506d15495699454f52d5a896ad542a9012665368aa4ab4ca1548e4a2a5a508c6a368ed94752d4a9afe51d152d5492d0451954da28ea5af25892484752fb2b0a3ac35454b6d2206a2c9024d154d474851b592509455aa1ed9087a7e42c353db4aba5057d1856943e8a193454756a2aca1142a911d53552c9baca4a284ab4cb54b4a154850aa4720931d4b54d25e28e1610a7f456493743db226f6943d8d0be64a14750d33296964d14b5948648ea5a5053726eab43d2db2869a8250ca469aa43292b36b24d91926ca168a0dac93a9755942a652649b3454f52d5a89c3086d508750ea5a9b421c8fa2a5b1f54962350b5285525152f54d4d51d1d42d922d48fa1687d16524f51d42db22041855d20545949241dc6b69942a92a63b89a22d753f8eac91564fb64da43)) (br 159 (k 8 19 0x35b64711a52925286a8a5590db9b2455d2c8bcdc515932d095355571914e9794655ad45595ea112b5b9b61b6a59aa5bc7d3d4dd138ba16d323ebba8e0af8fa27171dda69b8b128e9baae3228a6ac5d371dc43946a91c4815a94215e3bc7d13649b48c9192d556509a664a6e0b74ada6559425aa7b690bbaae3a285aa9ec643aa7ab296b4b0aba2a665acb5372f864378b5a59172dda60c645903452d4d5558db54d179b8b53243b91f44e2ed311e4daeea3aac8bcdcda2727a54992508936988f4dd562bcb714e5791ed30d6b52843eaacbe3501baac6f4de8ac69b2999425a8b7634b542da610d95a3f4716a8c8de24c9f54d92871dc4a53d6dcdcda430db2848b1deba22e1a146ab2d4c94a8492d529409372d4a12ba4a9ab191a455b6489b24da51) (k 6 11 0x464d9137504ca8791347d936510a9ee14552829ea329512fb390e5a4a3a3aae9bd1494a926c8612c632d5)))))))
(br 77
(br 83 (k 8 14 0x2149d19242ab29516aa5a6e69888a54db5589d27a95216625f0c94a9621e4a92448d114852fd34554b2358face94f4b4834dc9baad0f989ec2c9523a8638e2c943c8d34d2a42a24559114f8f618cab9d8c92c5b7070958fa7683a1695a260b31f42e5a6665228a5acc52d88a7aa512f1063e276621b3311b27db89122d4af16ac72c83993a639c56126e87c452b1522a5292205198a55150ea8aa24388716255688a944e8fa4aaa592274712251557931143979474714b53879a70d) (k 7 13 0x8aa7cdb41ca50ca225076a89f5288b1b489164a3c662ab1131429aa1fcd9528d94662a83b1c329aa8a9463691a36cab428389eca32050b2acdb4e9754548544abc488da4e91558946c31b24b5194a4d92287b17d07ae9074f5314b45f2969227c5d294b229446526529623fd151536915174a524d8eb513f41e221969a1866397430cc92e87249aa945434890a8224ba65129110da839756aa9))
(br 74
(k 8 17 0x20e47a748b1aa8a9414652b4be3e1e52b4653d418874793132464cee0eab2940ee95a0f4d5546a5352b1094d9ea1a4dca6a8ac943e22a920e8a8a2518da2a46d20ca36793aaf222144459eaaa8aad49faa2698713c89e1e47d1ecb6365331f843cf23ee2ca133839ccc7d1e50f3653a23e8cb64010e23d96d163243c90d45682aaa7a4ad1f8c87b4cc939baad0f26e4755686b4d6e1074e93186b25524784c4b6c906dcdc5b2a59285a4c455196d9ec7343c498e6a103887e791f4399ec3da16ea24c231cc85c383ed3c735dea20f67308ec617d3aab0f63a93aa363855b3c5f1ed074542151155a6f3f1548fa6e95a7685b4ca35a84394aa14cca32d55ea7)
(br 71 (k 8 17 0x54a350f22aab07124692ae88a474b224d52b51b6af13e958f6a99b6c708ad05864352d5f44994b4160d9e29487a32cea5224d1458a15b62272d4f5194ad572aaa2ca6be4a56d575314353d456b2186aecb5574dd3146c83a7b29a98b12a4ab30c8da0eaf4569a26f4f2253d4652b0b5554d5ae9022eb454b73254a1b29a381ad8651926b5294a72a4ab1aac28451662ab11566dabe760d32293d1e51536902b51454f56aa92344b5155ab0c8aaac354d653abe22119295419b8a0cde6294a868fd14a18a59ba768da633d26e8fc562ea1) (br 68 (k 7 13 0x1454545d4353283693a40d362a42abc4ea0ec729452a2a454a59586d8f9158986d83ac42e94d174ca1a95ea2aa442acaa293d18e57d5545214a5a48b13249babc6d8e651b1cb210bbab1238ac222d6ec9284d32be1a16257b4c8d28552a7) (br 65 (k 7 15 0x2328ab54958da8ca15071151f46d1ec6f1b2814f91533d2651ad42290a95a0ec9294a390e8389f42cd619d3741c9a4eabc5aaa43e82cca4859cc3d927372ac635a8930d249a84a304683a2a89a7483a458e45455ad46ca956e42ccf13a6322d5e1437528b4d41d52a7) (br 62 (k 6 13 0xd51494f94633c5f41d156390236ad4c91aa0d3718aac44560eab0ca5aaa42c4595950d428ea32448adeaa126cf2ba511ed3141d6a165114362aa7) (br 59 (br 80 (k 7 19 0x10e3da768586e369b651916af0db58a7c932942951558a9c24a663694645b24438ba5390f13e3dcdd1f29d2624c8751ad451b1c488f649893519074dc8b2355e24ca322c8758b0c2e86a4468a4f56aa9) (k 5 13 0xb68d2d46da573710b49c3c08d3288a428b2aeca4734359e2750d8aa0ed3)) (br 83 (k 8 15 0x117670c96d9a63987145c7cac9933116aa110a388ea398f62ad22c70a14f8b13191642c852758e2848531c6ca2c8a24c9f36c51a2c3b711074c68a41eaa4fd318e93731e2a1cc5a8a52d592ab1b7370855094648b1f0a10a5aaad454dcc7b8964263115868a514b1ba891b28b12bc4b49d1ed56c7428aa2453127d0731d6a2532d5142cc453d52d244b531c29294752d1a9854c507656da9e88cd351dbaaaab2846d55652a8c9164ea2449f41cc75ad748a8c72bd424285595f4f4ad3d5284ad56a54550f34d230d137435925798e1fca31428b34c87a2846a1e69996ca10d3298ecf1ed3141cea1ed0728d6aa9) (k 8 16 0x18e9bd347116263a14b50c767b54c696263c5451d174a59e36a2a2369e2a4b52bd5b06d205565496a57dcc55c8731e822be5f4f2f86d0db158c852a2aab34cc33565630caf34c8b29c7c619111521dcf519499162fc4c4ce8aa3aba98845cee2a36ca55655351e7a45519a6842dd4aeb544668a6a94a5a6ab4d1533d9485a6521ad2998d142b7294ce8b5d5351588858aac3996a9f13e5cd0ec31a642abc4390a48a8ca5a2c2e4653306d524a9a2aba1a8a9aa8a99eca434cafa294aaa9aa8ac5c6194645cec4646d0f15f43e8aaa96a529aa4667b2909eca53f35c45171785a962c31fcc716aa32bc8b298c314642b1cb52bc459b74715e4399247d8663c5cbf07)))))))))))))
(br 109
(br 104 (k 8 19 0x97aaea194aad08f4fc44a2a91c7da6266a0a8e94a228d97c62cbe4d90c5129a8dc8cb2a82b5a36a5558919126f0be52a3d06136b1cdc370a9528792a62a23d1f0dc9b91aae5eb71116991a97a371714d1ec8fc6d111fc4a8feb769a5e26c2556e8dc7d56af2461458a94a89adc5162a8f97a9e4dd23456230f0b2aaad32ae529da5e08fb0d1b6995616ead2161f294dc46c5d2fa29174ed2f48d5d88aa214da2a762ae531916e4655594b4d238e96934d0f4662b07) (br 98 (k 7 14 0x1114344451d8394f575339b88baf937aaaac2ddb2c4a92292a7574c34ce3a30d33948cf31d073654d5b62216f2f33d1f86a2b232ba5254222a69558cf46949664722c852aaca194855add1b3ccb414e99987375ba7e53d9e46d338f88eced37574aac8c538ab1beba3e987298385d60e5bd14ad4462f190b741e9a25b1141e9e97847c4458c1c7f11eb7618b74bd1347e6633e2f0f) (br 80 (br 170 (k 6 13 0x11e41b3c4a50d5154e33d0f419362253f48c7b33d45254a54790b2f09230c7ba68ba3885d5342f48127d8e61cf45e9c4aa23a71362b5b2b4d4a94aa290b07) (br 82 (k 4 6 0x10713d5160ea74cc8da0f17) (k 8 19 0x14128245941a8d34365b503e92489e48626cd245912fa0dc48112f524a7a0e169b75111badb499a8288b0a6163b5d11e5685920622a1a372d1854765e8da230d1594a69a2bc9f43ccf31e2219e8f20d1f8d8c32c4ab83861916699570727c3593a34abc8bb3d5a50c4368297c7c4498e67c5c4da3f3319e8b29c5594f07428cf4fd4d098902af30cf642c44a18c38fc6c6195629d6242c1c0f66b2755e4bd3e22cd32ac9f8391741d9ead32d1423e5e19e8f8d82f51f4d08fa6abb9506b1d5160e0fea71dc8323287a463699e8f88841d4e8791ec321ebd3d91b0bd2ae7b074448ca7b5d20e8f99e57c750d3884cca763a1aab2bd0a95))) (br 77 (k 7 15 0x26291a2ac74fd170c35e55da68c38884662a9eb1ce20eb55233155149213733b248fc8cd329915295452e9191fc3fc8cf642c1c4a91a42906a30798c891a8652a671f17d111bc218bf2f41c3713d56b701d6524a9074b5526c9be1e20e3210a4a95e53d351145c2047b47c1da647d0f45c4fc1d920e65f48c6d085538fb07558ab45d4aad) (br 86 (k 8 15 0x5ba0e85254a512d4346b9b94f419332672f4b6260fa4c52d514df4d8f86f1f60f0f04fa2c7d29e0e8f92d6786f5752d87c642dd1b50c8f53e3e27e5f23e8948d4e18653c7d5e12aa2c7d470ef4f0a92251947a5286a9c2250a7d6784dd45a0913618fb4d4461e515374451b8b91f1868b916b720c8f98658a9c48d3153b3e0ed327a98a3a1b481948d26c867d0483a2d3308f9146b43522a7a29071b49d1a89f0b71de823e8495394129e5243db2cf26f2323307428329845120448845a7a611c8e319123a0883a469116d4e999a467a1ed94a8a74cc539174120499a831914e999169eb654aab26e3b8ce528ab274a9538a724cab30d1b4384be8a4fd31226ca52c7d5e23e518ce6f5751329c42956539f59e0c38fd352f44e1e28aa747d138b853a2e951d4852960ec9) (k 8 16 0x33d450534dd5e53d07232ac9184bd2a54b24ab4658e9fa2e12242b1caf2a59f1122a34a929ea3a8fa6e9493717b2947e321168f11a9d4a453c8533d771d506c72acb111abab0e4611e33b0cab6984ac451909d1e4a9236aa1fd110d52b1d14a3a9741872f47c4acc58e55c5412b1563a3a7164c1c8fa0eae93747c1f51f9b89557652222911fcd947915249e63210f3f23ca0a5a91cbc454a54bd223e90a4ab3c255133290e3b8878cc7c91a6f075593f5cd130a2d0d3f94a6291c1c4493e9fcdc50d072f9578995741d871f25247d3a9bc5da6b714f62d3b21d15918164aac74a5451d50d274bd05519c9d638552747f61a54a96490710791a5a8f2751aa3))))))
(br 105
(br 83
(br 131 (k 8 14 0x30d1126e5ad772dcc394d149ed4c2574594d1c30d36b5a971712a234b15ac8c234c39492746454ec224ca67b5515598a7a2a661b4a46a54464af68abb4516e64d955594885516234d16e88a4630c8b48c5bb5af628eb733cc348e56056c5e8f3d4c4b093b234ae9630d36465494a57d5a54b16246d946493a46d5423c8726cf21c5224695ab50791a4e23395a9185b64a542c8b74aa15571d2a69faa2a2a7a9b8a9cc5435153f4f63a4dc9d2de2f15) (k 8 14 0x11fa9a166197c8910f4aa6f230ab23c1ca452a122951168a27c7742b3c51d1d48e56b588ecacb648d1d5cd1345c45f1689c7d1626e5f225235d91528f2b5cd132268aa473725691c3c4a5235065622687ac6955252334556525235dc7e9ab715345cbe4acab1f49120c9f678cf44887cec9d96c4359e4fa3e8b22abb08b2459e989668aaad6e13f45d6e5f16e8908b5bb3d0a1524fb3c890b3558cf4597633c89535314dd0f45676b747d0c989669d95613e4ac5b5b9568597cb348e4e578b394955a52b516c9f8ea42a44b3a16a1a76a5d149fd5c5a95694a8b476785f534a2b3d2329aa2c561e16667d149e93a5bc562f11))
(br 104 (k 7 14 0x919671b4442ac9159a4610a8f0fc4793c7f0fe5aa46af9b859a4737a391325288aa691cde7eb70959128a957919674d5b8b7a18c309144a2a59add0b8dc7c5b8af8dc5c1224aa251548d6e48d1588c3c12430d1e5b962ad2145b95ea2854a56ea47d6bb2aaa42d365291861a328ba6f458882acc3478955b95f2911e578b15b8afd15872716e61a972b48e3a475114ae2b07) (br 89 (br 139 (k 7 13 0x6d4ab54274956aabc204c9224de3d88da54a12459ead07b4683aa459f1119e56aae7f14750d36a5a361fcf61ed1b52d9f072221164d9fc4d9526f236af83a1c13ba5a374728689dac8ea05aa514674562246d115151d56a7c3d87fc59379da36b7) (k 8 16 0x24ed5555372230716b0deae4885096246956bcb542dc674a9528f22a3ac459e2d6b744493a3acf2329896b44e534712a3a86d1fdaac3c8e0e8b47c21d1e11a8ea3c9388cc9c775b636ab9ec205421dd2723556d50a123ace13aae244eead6784a51d49daacf19e7b28eaba4ead4fa6e13ed546e3e2d68f27a6a854df4c98eb3c4c5194a52b49d9f1110e258de2b88f5b51f55d1c1ec67b567a8ec8e0eb50a2a93476aa164ed230b12248d4f8b5508871fd2ad523a1be36479ed9e11358d9f4711c3bcfc514d567c9d37568d546d4327f571560ccab8da5645c7c4751fab92247d2ba2c9cab8fe48a8b375b88da9aad23c50a4e9b9238fb555f41)) (br 77 (k 6 11 0x368af98ab52313e888988be9f1ed23568ad55cfe43c5ca6a4657a2e22ab530d1788c3c619563d902548c32d4459525a962872ad4203fc5d427b2ad5f07) (br 74 (k 7 16 0x7157c1c6795e838a6a69168f16a649568519e4e97a0f239b0d232747f57b542887a16e4ed34d54f6322dd1254833e32949524f96e8f19e5b93e93c4c52c9f2ad5f51e8285a471f3792320c7f2be0e0ab3b96f1f21e67c4c6b141348918ca3c578f65b91f076191d18491107308e31916e8da0ec921e1856e83aa423c6b50c721dd3741d533d5a85b9870744d1f8b8918f647add16ad) (br 71 (k 8 15 0x28e4751b95a26cf19ec34dc88aaea690aa1c3c2059e225a32478d61c1c156c383a868dc7c6795e878c3838a69dd3c33caf43d6b4116a5e8bd2ae4e429768f93e8b08a0a4a6a7a61368a09861a208c699475107b199b18cb6bca6eb520e4fa2d02214295048b2454208b491b50d12d5a8ea25ab542a0430d232ae9223ab521502912849228aaea1a4354296b0c1b45342a8b4110a3a9aa7d348d5085534da6a9841b4c24916a4590aa10c632916428da918c8a2922d528a8ca7a509b52d09bb548551682969430d2051253d4107767a6e47c4d24c7d5ba1e4754583ad552ad) (br 86 (k 8 19 0x9f91146ebe7720c4acab42cee9b931a39410bf3110a6aa256e91c7c89a564c506225318fa472726e1de5650e3e898899ec434a9a09868948d6f0f22635a3f1704f2dd6a2d4fa6186f2d51730c3b8ce23a2ebb0933baac8bade3e2052b2dca607d1bceec3ace9319c498df2745cc31ec7f2ecd60ee505474464e8ba7c48912bb11f48ade2624c89284a3a4e3ea7c4890244add06cf16a46c6b14cc3142b545e3e1fc3b9123a9aac3126b59589d3548f9bc678f638942b541abc0fa40a44852d556232911fcab20ca92243fa2d6e204b530c61a74892a55f07) (k 7 12 0x5a9568521d1718613eb52c5130935a91683678b52f4c32ac7f8f89f8bb542372b47d435a8d561abc6798612743d2995ad55e8b89ec5e6e45e27110548b245962cf09167aac455570f47d86418439ac3f8da1b923a59ed1b081a2a1e36912c306b4387f40ad55f07))))))))
(br 103
(br 98
(k 8 17 0x5144f8ef1d21f0d25f2d2922bb1d2930d45646aa95d14942962ab15aa12365a43483b0d5d45e1e4355d29b495545594246cb50fc49a45596a0a350cb4455572343cd2391238da1a889648796b791454ad61575555369647c2554e2b5874d5550d8794d5564621aa715a2cac2a4ad4a48adcca1ac35765b2925a918b525f2314e5ac3d175b91552c8ea532343e0e48e364751520f4b20f0fbc9e4a2a5229e61c355d4564648eaa5ad64a798694aea53d1729ab092949e229511759d268a11346d0794a86a7a474dae855ec2a6adc91c1cad28b118e82ec1d75536aa42ca6ae2ad276b7276a7a171b4465a171a6cee2b19)
(br 89
(br 139 (k 7 13 0x9dc1ca33544a51d9e9452bd5b4b15a389aa0e2d54bd42112d523d2f2dcf24bd1b411416a98e5255594adaae856d4393a7e6f52e8a9d8d551cad41c932de3a354b741e3f1918e8a94ba2b2494a820c36aa846a94ea0ad48d9ea2b23) (br 90 (k 8 17 0x4a45195a88a372330b4b063c9c89d1e37411294c6228fa3615b294ad1b47e3241d1fa591ba0d1491a828c91923741a2db4a5945a0d944654b48d3f8d9295960e888a1a568dc6541a2d7447d295748dcf68241d2f4fd27918889b471284ad524b8cf632d523227f1948f2a23ca346cd5192adae8ad46d19bc8d546e831d236475aa8889ea832352e5e8f888b0eb2ac29ea3b4b4660f150719e87b1753d95e351742ae3a718388b61caf4fd46665710a194d742ca5349205ab5508ce864eb691d4ed2351d1f2c32f4783e98e3249a7b8894724f1b4bd462531147d1b4bc4ac918da2297d1c0b8de8fc9d5b2d) (br 97 (k 7 16 0x4ab54ad129839074782ed7d4b0839e52a471445b2526f225aa1273ca547d2462256c644f44595ea16a95b234b48da0e24f1141c8ca3cad4aaaa445078a83c8da45a544a93ea16aaac4788fc64ab48daa1bc5d1aa47c8e0e8d) (br 83 (k 7 11 0x12b14c892341be8e9f8515124ab24a12365ea312b4a6321130d515152559225556b7095a547d284a564a5a4ad5d918a2a4e951f4a51d6331122a89a7a95a3e8e92752d3b8c9294ecab64846a54755555d4764707) (br 160 (k 8 19 0x1aa3896e951196aa9a56a5e48a0d2d12a8a8956aaac52b248d1aa41a5a0fe3db54a32b5422b4a92441ed8e48a555646844adcad649f41ecf26491a142d51aa712dca32b4fa1b1465b95a6a9153e8a42dd2a6495624655b551a254a32b41fd429191a55b55153e8dc3e8a51fc3ea449f5583f9b29527cb1244a54187f48c7b2b5426491a450b74a9622b4952dca3648d5468a32b5425323291956142479571b50d5a3d94d518c920c4aaad6e1b2952c494a4e8fa848ca34832b68fc8c4a94a589423f90647aadaa6f112468b723ca33888fadca3a6827a9628f0eb6a84830b63f9b2ab235aa8b) (k 7 19 0x97a3f0724e41d425591b2313f91a8695a3e93a8e52599949455362285c6417636a6a232d0f6518955bb242341279ea9a7d5090646b544f50d475aa550958ea624467a86e143551d50b4abe8b13cdd4469d44f5aa5bd5646444aa9f59225295a4e9512b1d5543ad16325565b5d052b2516aa864a2d422528fa4eaea2e3379))))))
(br 83 (br 131 (k 7 16 0x24697d2c41ceca291f2b2524f98e4794b2bd51519ec24e7b4ed2b8792b31e46c32322d68cad4b628e8894ab52be9616a5ba3d2991a2c31e95a2a2a52d1d4f464c570e143a68671cc771ed8ea296a9501ab1cf2418fa2e8f6248b6a129691a3a8523eea31d23554c9516a20f28ca52b52c516ab) (br 136 (k 8 15 0xc72b53f0de43916418a52dcad5592b2b6964754d4570e49d17be893a53454551db9b2463a528a8fa47463c544f69f45a5ad4324f22c95d436522d4c92bd532d27a525594a53d5a92dba8ea52885956a5a55855757f5cd4fa2c648a8c72ae3a2528bcd8a7aad4b978c785897aac93bf897a16ab31ee60a3a7aae9fc7486cbe5614656a54a961c8c42d4b23343a294d51d432ad3b96a2a52d4342ee631d154b6570f) (k 8 17 0x2d52d48c91a0c2ea4652aac7b31cc30c3455452d4ba4a863a1aaf4fc8b3896b62d4b0f72f1070b22eea2550a49d474fd0f0b5235932fb0842e87754ad3f54486a2eae43c64cbe9aa3192c3ae6a5a328790d1cc8f27d062d485245560f72907b39892c920c8f106428a4a3a9548aae9a083a1ca48f436ae0c64fa0c7b30c488ba52a4664aae5ead1922d96a1ec5b4992b1ec24f2b2d98d064bc97a8e8347d734ac64d34464c94350743458328fa3b92a529c44916a4a8ee8511e4a8eead1223d90649916428ee4ae24bcb0eaedfc2d52a2149545dd49488b1dc56a565f6b12f4890a23c855692f4ad84524351f45957522648772155a2828ca450f4ad3556b7))) (br 74 (k 7 13 0x10a7d25e51d04838da458f641c911b51e236a8a1f1324687c1d46c32a4a50d51fd16354878db076194641abc1f55645a2e52b241ee365153d5252911e41a44a9889460f688a371d28ce21eca33645942ad46ca3220c7b28e1e47d072dd92324184d2388698c94d4f5b264d055620e3ba32ab61a2e1cc8f2ac54c6c9f91f2dca38dd14af0518e445549b28ccf56aad) (br 71 (k 8 18 0x129069a086996965354fa0da86d0481949b2ab106ae8fb190ca8c9aac345c9486d4b47d8c86f1ec8c98c31489b211f94cb50220436a4d52b523a3d91a589aa46c9f444d50811b4f2664aa96a0c1b5063f9ec56a22bb27e205198da5aa35a82aa5ab516a88a5e91aec7b2ac8a14628c838cad428d114bd6b2d0d649c8ca62b4b11264198ca931c5495aa33542b576548793552651ad6822baa0a335751c9ea1b271dd0725e8f9114a51948e0e1623dc1ece58e8e555311ee4e2945d1ec8f9bceeb52a442aac97a9ab38ae3ba22bb45846d4b4ac6ba78d51aebec714b48e9f570d6516574728aaa9aa558d695c9c4adaa88a5f67063b569f5b16a96aaa8ac4c5d54d97b12569ab1f0aa4a44fcee3291c1d864f529115a19aa97d0423e8b24d6a619775520e88c649ea3e8ac8e2ea1) (br 68 (k 5 8 0x1dd0713e40b2437902830a320c8b429073294a146b12b5aaa1) (br 65 (k 7 13 0x41cd515e5da2d5d0d521562649767d10a0452053e7924c1ecf23f90a40abc5522daa51ad45255d435ab4107755a1a409aa24c6d28c356868996e2bcab3b9bc9fa0886a1475081338aaa8b54fa244286522863220592af25255252889928ccb56aad) (k 8 19 0x7d1dcc3102389522a47748946b50fa52946c90409aa3563a93126bb5a84727c672dc4990a529dd562823e91d5aa2e93295931f146618185264093e77232429f4c35591d2c65bcb56a141b2a4c8523ab5061a0a94a345d93130a32456a5455629593070a35a91624ed522b1161897b0cbb22c5b11b45986ab43cee1aa88aacad1fc7b27cbb1aa42a8c0de85355564f8f6450ad445765310f6aaab5d1aaaab0c0eed52b52651ad46ac5e262ac7d2d429526126488d74561956ad0af61956d58f82b53e3d87b43c3c43c652322aa290a5aa8c1c47b28c9f5a94a54923579622bca63ba2c21477204649f69e4647748d8648d4b214b145aae0ea1))))))))
(br 93
(k 8 17 0x11548e1e93857c546d1428948e5e25f0f47e9a8f22e0ab45d8b1157a9a7b09d87a2e4fa8c8795e222af5096a44ab445d1f5790f1b0d12b4c5878ad26d6a64adcd52465a852aac79146832d58a1154e946d12d51e4485b9024f94ac5325360d591a0c438d54986aa1c934dad488946c9598ab48d17246a9a2e4565e25915224854f91549896a46a0cbe9aa1a3c1b53148d0a5351dbcad6ae96a8b8ce619234551f110c32f65e29e3195623d8699cbd17169464919693b0f8aa8a1b45f2250a62a8d422463db0c9f1224194d17d23428851a49d1c4833d8c347c445e8f64188364a8d4ec7)
(br 91
(br 97 (k 8 14 0x9505724d1e2be8f2795f3f8be07f4acdd0745d3e191a6aaa8aaee9529a598facc4da3ea712a48b442c6a711e0e1d91e8991f48c314f307225360ed13b590726c839377314e68c4cf620e3d936a7246c595c3c276959168c9fd2a1fd1f498954493e0b28fcac254de3f9311f50d879ec2548783a3e5b538204f29528c9d4d84ea3640a5497a370d4b498a36aeaae839d48fa4e8ba1e9bd155ac90492a66291854cf60e1194a68b074c5234b44092a88c558ab5) (k 7 13 0x43d4721e23a6155841aacdf3324683a2ab5246879471724652a2a3c9122d4952c43f92aa923689244448be9b4189b9ec8949887a3283518952a44a90ea3236912944a94a51b147f24d56d108f4d8f6958d18d88fd043fa5e8fc8cd14cd060f28dc64de03f4ad044f095a0cbc7f18a6a9f4a08fa3f9024190e6f28e3f9411f48120c7f21cdf5d345560fe9524cab28c8baa592b3))
(br 89
(br 99 (br 81 (k 5 8 0xc9142871ec5f0812c487509bc64c6457ad64cca797a0c8f) (br 71 (k 6 11 0x46c46cea1aa7f3d87b46d113550e3551b49ad48ba3683a5a97a46470b54996c52d6a0eab541e363d9bc3d817c8e3657e2283a5e83) (k 8 17 0x9b8af235ad0b05ac2cc348e6f5f23b7f55d174bc48e6ea3868cdd47afa2e22f1b55c4debe8b9ecde26e8b9ec3caa3573f8794b43ca9254ad44db24a19784a952c946497a8eab1f897ad5152489bd7c9babeaf0a74cd2a4d93329d6a50cbd17298344b59ba8f5f45c4893a50cbcba29d2f30d1733c451f06b46cde464b56192346c539368f92368986675588d9bd110feafc8c4cd932f09d20cde3faad173dc1c2bd86aea2e1bc4dc5c3793ac324e8210e349623dc5c3f95ec316c9995f61a162be2eb79be3223e955053345c5895e4d8fe49a864625e8f8951dc7f24c9d30d04838f64e8c220e79c38d9a8ccc378ce398953d8ee3f9364389d50b0d561fcaf47d2f1414aa32449850607b3ca3657a6c8120c438fea108e9e5291f4daaea9247d4240a4d6ad5))) (k 8 15 0x12b5fd6719c48eb648efe2bea0d16369791948e229588cb56e7270d59791f472225691e2d6362d65f370d529a5e8d84dc56bf8a61fb549495a2b68e85c6c6acbd3e2346f09eab47c7c6a8adc451b578b54651f1713635a3e3252b48d379783d9432328a2b6668fc6446ad4c95784ea3657c644e95f370fcad14cc92326499d3e0573c87937a3f192bec384a67a8edbd1f91a6eb5232458ce48d62ab47c1c22aab31e57a3f1914255c8cc983864a470710d4a98b2723264c5e22a7))
(br 99 (br 83 (k 8 19 0x7b16c55936514366634d2889526c912f8c9564d98a855a549d24457a4d4a12ac943c8a92f43d2aab27c13aa9cdd925a897cdc9f55a1e9b29e4f8919bc9f87a4c4e98a5e8715aa0d173d89ba1e5aa5a50cc455927230ab284b26ca945f42827d067b4acc347c4497a463da1617c895080772a93695cbd0f19c9d3da5442c9b1ee5e8924d9210f97aa67b41a8c19d514d86496a9b9783db245db593d3784e8fa479ed2b27a9b918c948e2e1bd175188eb244be1ec5a6e6f48c3c99319285864740f23799cb51cc770693c96a2d8e67b4a8fe2ba6750906254b1162674f92f48d1d42dd49e95d454771f483338672e9114750b87123a68c5888c91a8921ecba1a51948ce21e4491a50a9d0c98e923888ba42d455707) (br 104 (k 7 12 0x115294715a9571b1232d4a58da142a51e9b8b52ad4a0f6aba6847aa62b11091a74a518a8f8ae358f6952228a9c5568b8ab23d87072161624e926899dd2b21e6b10248c1d5618a2a52aab222a2a1d06a3) (k 8 16 0x11988a5e83aa2ab14c7910697a264788ca5291abaab839bc5191e83a2a7d45c48e368aa2283ad427c48e2e48ca54556a931cc8aa6291a5e831362258927e3635b0d1e22ac31f5171364791b8984ab0c5795cbc369414bd178a913435185ad234191e899bd5d1149192652a2a42ad45aa4623e2a89b0ca2a2aa1a271788895a0c8f1269b144aca82362ccd06326cc5447a1e27c338de8f16c9d1fc730ce9320d7a28c8358a245a95e55a95aa1373262e9f1f4b52568d93623c673653e11e6b2c48946d5ec30b137a5e233155148da5586a312f16a97a3d3e831aa4dc41c8d2f1f69e48d2f998911e49b2228e9acb161aae0ea1))) (br 83 (k 8 15 0x7b48c27cf248aac1ed3723d6509d8795e47a54c59888b91e95918958f70f0f664c5e2b1124e48c89234c99788a91e97c3e9aa314d9d9119598766d37137358f62dcec9b8c9454543c93b195589dcc4a6ca423cf6559360e62d9eca34a98ab2898d15755952b156bb112d61bd6b56676a3855cc54588c561e0f69d936a92acd109b4e8e6558733d91e518ab8ea54750794a9222c9368eb164623a55d544525e8e94638a547526e4e9571564c1c12a3ab252d988954489b3251d4f60e10d64a5247a54d13164641c8948e322452313a48a5556ad) (br 79 (k 7 13 0x2eb070a299cd983d3447cbc41d1f1113722b0f838114353c8aa45ad5b23669a49912d50a18fa1e2d4ab06a5a92ac92846494662143190afa2c3cc98384352ac944ab422e0e5a95e0d647a349d2d4915188ca3b07024a84b594cc55ac5) (br 87 (k 7 17 0x89358f70723e83b248f072248e28c992b50812a49514e0e479270a32b51f1709e8a8ca5a8da15a64a048722cdec686aa2a91a049d256ef071ab1f35835a3d2b5351f46cae514204a9a6c54ad448452d51558a8462c3b14d1ead9279592745cd60b194a3b2314d948f28ac3c2c92a8ac660e20e8f46c8cab63ec506f8786b1dc4a9628f47d56d1) (br 131 (k 8 19 0xb111f4a8eac92d4298c948e3e22ca3147572f8b12783d936569469d1547987a84558f2d106d22d565193a5889d22c6d4dc62ad491a3287a6ed1936a32ac31ac542116ab28da243c409168cad55a8f0d644855962a147915355362c58a15647c3d5a454652b4756499c55ad62da36ad876298ad22c713586b3e9120d6ad4a8a32b51b19d361573768822c7b46ede898a61ec8b2ba8e4a53b4deb622cd68fa848c9b2348d9508e65e93a51a5445a1e314ce9b16a22c958c9122761ead14587b451e6f055a3c8d0aa8dad66e26e2d6be55a3c5f5fc94a671f8c99277) (k 5 8 0x81254a39479bace91a572f29a96a4616a79564d98ac442251548d42d5))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, true), (113, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, true), (113, false), (114, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, true), (113, false), (114, false), (129, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1.main
