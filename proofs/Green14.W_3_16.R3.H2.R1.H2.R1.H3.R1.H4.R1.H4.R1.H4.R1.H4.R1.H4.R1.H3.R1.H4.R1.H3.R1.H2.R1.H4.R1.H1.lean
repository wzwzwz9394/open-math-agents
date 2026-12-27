import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1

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
    ClosedState 113 238 (0x100018000000000000000000000000000, 0x41060545040040000000000000000000000) := by
  exact (br 150
(br 115
(br 137 (k 8 16 0xb7146cf34c224ad6194a589725b9356997ea92525291e7f87fa5f574cca34e9293fcda1b46597ea92d2ad98a9d33c4f91e5397e67a8ea65c4b953449da66797ea31feb0cce6ab318a5cab6274b92a5665b8a94dd866999f2b0519964da3eb92c4bf31425d729ba0b694a50a14a8eae5374a4c53695225ca514154d294d6b6c3ae24ce5eb313359ad2c2a5e3fb2c52ac4c54eb44428fa1724da14b36897e214bf628b49e5495284d9664b93eb90bf3c972a53688292e40a94296c21aa564ad4b9c9d452a15520a99cac22e9726896158acc5497245a946895242a253ac7) (k 7 12 0x82b2d665fa76b4c75190c382a5e50d2f9a882962cb688a492fa1a6acb30d8f0f0ab30ca9274be94b674d61e9ecac58d4b67d6631d8645854a6ab12869cac74b9589a9a2c4c15a71f13b4ccc514d4bd96c74ac9787a5212f4d686cb34d2b8ca96ff))
(br 78
(br 130
(br 89 (k 8 16 0x196629ae9e95b35cdb692d2a49fcb4a7eb3a933328cc714663cdc5095a30cdb2acd351cd21367d2b477548c52c4a93c8cb2ecc344865d14c72ed331f0c799a962669db0ca32eccb31cc589cbc9a98e5a46598a7f28cc789a772718649a764f96e6d953574492c4a922499625395268224cb74ecdb162549124cb129ca9341118c32ec41b1cdb0f241b14f64e45baa4b169c6c559769b9b6a19a66b996077bb96eb39aed314e51b2cc5136c789a4e4f55d36d733154318e4f45dab4c5b4b0b498d889b1cd331622ff) (br 109 (br 82 (k 6 10 0xab132c50996596e7110f46d968fa267718a54992899769ba0c38a72639528f1925496e9b0f29c85d0c592a7) (k 8 19 0x2b471a4a1a539a6509a423ead17511b4aa2c94e47929aba8ba888cb61d4556b721812a461568ad28c7f629434d64b32348f230e3f9574d9c93227244d1f98ab49b176348f251b16d211a649329cd35114350b0871dd5a4d98b13ad9b41a6ad26cc5368bb31cc526ca78581b57663c4ca77fcfc4f4775d9465790f46d865b9611dcb728d8a0c929886319071f3fcce98a5b8ff13538af659ec314c3a1996ad84daa49f32cd330cc5192215a60f596ad2de26558ad2dcab878c90caa0b2c64a84c58d8c529cab2bcd331dfe97)) (br 99 (k 7 15 0x153097d3c97c3d973323ec349c509361629c9e419aa44994aab284976588b32d3328d4e0995d956931576330daf0b3fc3295355d334fd412c49fc2cc32dcbe186a7a7a32a849b29a50b2cc5368a72dcb14b89c8e242905112de42a64a93254b1314a0f2a525d96294b7628a98ee88d3464d6d431b) (k 8 19 0x16e529631329cab2ecd335c5690f1fca36296e619894fcaf35cd32dcc324862986adb48b730ca535d12262605696267e4cb14d734cd22d2bb196af224b7175b4b14a13c83ba244d2845586344c8f4b897606b6525455a67e28f6942e62ad1964c5422d2894c55a2118a658d8da58156d841fead284c32dd2e44e7e10fb4a16ad21f8916930d0b56d1662490c2ae8529e449b0a6299226286371164c340f6a314a7f192a49ff33898a587889b250f3fcad94b4986cd42d2410fa4c8ba42d24a1192989134b912ad65885a9ac953827cce2b92e93b2d5642cff14965c6d5e588434ee33a4ecb23c9b224a72b5765b90d25c8696e2dd2ead2255d54c649968f26ca7698a4c4d3721b1f32c9ba6c42e6286aa620cd344ab58630c9711f25eee44d1fa6ab6cb29c4bab693ab66a1131b55ac92c4b729e7ea9))))
(br 98
(br 109 (br 89 (k 4 7 0x9b46c35292564d92f130994bc6ca3a3b1f) (k 8 19 0x2e4baa22c91e4649723ca72228104d1478a6338eec962488ca5390a2168494451a1dcc750ae4136c310eb987a1681a8c10e9bc4d0310e9bc6d1f64a72ada69b42e4c9284a32b4db3f11111535348a39ca522dca728cf21dd355750d5c86b23ca124ccb26c3593650b0c8593389937818fea7216a36484bcff42e9b575143b8ce439b4c728c5d98e51d6d06266369423baec8b24c9b0cec327e4bd3f99a8a818fea728d1a7b0b72eca324c8332c9ca6cf246c104da86ae5494681aad2a49fe81a5289a374d6243ca168dd84308aa9964a94132651dd964d9112630d09b65a062349942c4c41896c59434da270b3fd4e4f9420ee38a529f18c9321d390ee99569860923c9029b2656e97)) (br 137 (k 8 15 0x6891127d8ebb13e819a2ad25663ae42674d28c6d81899aae51b253e86933192a7688d127d0db49ec27cd122c8117c5c9b5923fcbb2e51a22d42172a129cb763cfc32e6a5696e27f352361a4444b324b72b4a7818991bca72dc9323d8e68a5c3246520c79286564ad0f6391d81a1b3127220697435724c8b941824d2f42d8e409055f4352b3c886ae54946828cc25cc44351e49964a94498c2818c34bd1d3c89394f1931aa5cac9b468994641ad264fb449b29d2eb3) (k 8 17 0x9da675f4fd3718e99d1cc34ad2728e93a7e68a6663c2cff27634616619fe7910b3fd1a4ec5dc2cc33fcf22e4ad29d0b4ac95c6cff09dccc6d819a279649047fa629f96618f0b30cff3c93c234974fd31222a54d487e0e1a2324ba16cb43c878cabb12ec34f8499368f9fe9720d0f284b72ed8e052c7cff2dd2e41a1e50b1d3530d0dba90b43c9768a1c5b93e63a6a459869d99693a160ca3c8f7034d481b445fa6861c35353445c95a1e54e5bc0d2e21a63b2c8698ebb18f0b40c4da069a87b52cbb639e54a196adc2c658db039f8b9a7e8d2066f20c9759cbc14ec94e6229484da86c9378f2419428e8932dcc38c8c71dc8359ca718ecb8589f30c9f906a3c2d4b9592b29d4b9390d1dd0b2849ac64c712b4ee3299a1ab37f84decf2b1e50331c469473ca9495a1a9dcc61ea3)))
(br 86
(br 154 (k 7 16 0x30c9f9670d11e59c743456225cb3978c92ac9b32c64a529cd3469a6655acdb71f23e86cad27232649a632cb934d2e3284f8b16da765b8d329e9a970db2c4b74b992508be8ccfc34d2e5bace661965b9a6973f94713051c4da665a4e8cbfc54a72bf8b9308b08d5921b653956c92dcb932d2f0f) (br 66 (k 6 16 0x34cd132440d925c9961495c55d286eac934cb11a4b76d8bab25192e5a286a5c5d9525c89f5d5933109f899466599289) (br 50 (k 5 11 0xa94c4c32e4549328ca7e0e25491f4ca32cb19669ae4ff2dd2e34cff5366345) (k 8 17 0x2a4649625b99668a5c8fa1a8cacc3261686a333f192a4cc4659a23266225d1f9f9124a5679519247d2e449671d23e7fa3694a334d23e7fa169393f2ccb72eca6b0cd1979292525bc0c0bba11139564b7294c2d199e8894c450b2cbb2dcd14389fa9a6d10d43d1b4759242da66896e972568ea1a7facdb61a2b49251912e8ca646d9a5624510d3449225c44a528ca854dc0aa21b4659a68927a6db2464a64589a3192289443a625991232cb32e4b72ecd330cba1525d2272a1b6972cc898e91d153294669a1ff7f49c4b9426199268cbc8192985a333d142989965d96e68a1c32529264da28966db228d415e6d649626d96e34d4b11c51464a16590321c64a06a723681abc9f113ab9fe3254edb085b6d1364b4cb12dd2e124655b95456d5f616baa829db24b92c4b7988971136db4ca2add665d451542b334d8675))))
(br 156 (k 0 0 0x0) (br 82 (k 8 19 0x9721c9f99a8a444da51a1e4c9494a4a955b2c1b4f2a493254abc44ca32ad96b307965aa24592f3fccb8791b22ca355aecb7129558ab5791e4d96614442a34428c389265725bb6c1966b94e4fa34511bd11264975c95e2e49959b448da8e53a6221c2e471859fe5ba6c631967b22cdb24d2e3796610a89344511c4992969e9e48728cdb55b1c4a547b4b42988b9a0a7aa485a57341b8b025c4b495654d070a2885cd068a5b4224c23cdc5494c532184a92166151b9e85a461a0ae429135b640e5e32d1f40eaa5dc49414d4351523ca66c25c5952275520693a168dd1489cd622c9) (br 142 (k 8 16 0x102ae9ae18b2442c6e269122498ea90b381a4e85b445ca320b74b9a655974b126552174992c6924fc8925da26506d9959625e89a5dae598b32ed5731d2742da24c5924500d697659ae989948d5488d4c572751021ec8954865aa53123c975894e31cbab6c98aea44aa57285069d4d62a1a5e50cb36d8db6bc8cd369619653cbca4b6cb11625b972555933f0b99794658acc64d36064fd4d5a656938c92c4444db368ea54ae4a4b5e1630ac94a5491af69162b38dd14aa8aaae4b12de264bc4b9a713598a7c4d49d08c68a5a5d8e51c4f0a9584b956b38f8db18f1312e64cbc99b6251a8b039fa4f35) (br 154 (k 7 14 0xc729e2687b2cab226979ff4b36c4ce5e5cdb62ecc328cb735c639b65ba5e2695a4e172db16e63c4ca381d6c25c995c9a24a54950956b30cb29cb32dcb997a966b9a61432f15b99d7d5389a4e2e499505297fa3f3f) (br 66 (k 6 14 0x1e489344448771296998eb718c992badb5c844b6ae2b13412655234c896897412eb9194d12e85434c795c94235c6f1e4c71467e9892e7504fd523caecaf3d8a2cfd722e52e8d) (k 8 18 0x5bd5cc743c52571ba9715253288d6cc4b32b0a933f0b7979b693a3ea9a8e7facc5496ead871265615985849b50e168fe267e1a6a90811dc9b5790434c6f1e67e9896687ae4710a997a522d269204798898630c4238a86ea142a926431e7e445422bc82c9166aaae78a16ec91e4992a45c8f24c952b31a73f4c541da93d53d410c9baad22494663cfc549865796e970d3235724c952b322261a8e85cc72a1725090f25ca194b4375624211249958471c29d43c8b7284d35487918944549639a646a2444cc32dd2e51d119f912a9aa8bb689944f73a3feea388923a93d28c0ca644968b72166176d32f1d43aa1d3d54868a5d952c33f4c4185699e868a5d3f97855a5d316d91427e49185964d94144542756487528297a643add44fcb33aa5e93a37115c8549932f25f712c35f25f530e2cebfe9345)))))))))
(br 98
(br 54
(br 129
(br 149 (k 4 4 0x13751c87a273b2ce579370b) (br 193 (k 7 18 0x97a1ea78cbd4d7d4a51b89a3e4796653d1fe39134bcdbdb94f23d0fd3a5c4fd1f53d2e51a1f8714a4792657946598cb24d1f2ccef671964d92f8f89759d1c30cb32bd3fb4a66324a3c650d518a330e1f3703ca854a28ccb58966c7) (k 8 17 0x519b67725e3c9465995f370de41966c735c5092e143294e51956839272a4964b91044f5295e1a339524284fe4291aa4925190e43eae5621268c996579424dac4388429ca9452ae4f26514665c7720c8f32ca6a369dd3c89cbc58c7d2e25c8f24ca52bc32d424728cb316667b38db4d55f26b5329659cbc59946a2cee6e30c8dcec5c98651c443cc2dae2c4b3639ec44ebe1eee626b39524ada5840a72b49245926b492e52e2c4db28d132d850ce45916250ca4b932820652a492439164693784dac32914b692e4f228450dd5911e50662458d2485ce53b0d1979472944c5cc451a25eb91299c84288a9434ab61e2b4659ae89dd48fa264114a689e5936d)))
(br 127
(k 8 15 0xcb4cc64c4d0b126a12270525ca5ace6b8ad1114dae6260eeb91923c97292a942047f64ab59614a56c4d3342d315dc3427e96409969da66435195dcd51b16751d3715c20c7928519b3a6e775191b262358f29fc369659d37899632b0854d8834f93f2843a996c956962528a53c93755c56a1c42d05529dd4613744d9209632ad136b14b8529073715a67226870ad438832966f2b5db6c4d93e2044d8fe41a7ca35092e284cf25d621064da7e44ca31e52644ccb26c7324c854fa85055d8711424bae459137295254ac7024c6f3fb6cb123286a8c4dc4d1a44c7928cc74191b36d2e4351144c89d260ab3)
(br 133
(k 8 15 0xcb26d130ad3494a2c8ad28428e7e52afe522c25fa948117ea130651aaea0ab592584bb2d294a94a15d5253c84b90e9b0d63c90e775cc349385ca8c79b384599767195622e62623d7e13e5694a4dc4caf2fd022cea344c528f2bf86cac5696226cb15c843a6c61c7d132fd16294f210eaba94a12269f5d839a1c9595c77518568ee6197ec92c45928689ca49f87a97ce5194bb6ca69362ec9b464cf5355a204a356ccf4688d28d621922ca52a352b4412c751a5424d832a4d023d90e06f4593e42a841dd2e9887d1ac775169a2845a82a4c4990a50b2c50a0a4ba8d621360caa0d35269893ea15d838a561c6926890250ce5690815f82950ca443ca125ce210a4a5bd2b0de7279528479364fc3c4094a4791332cd726c8f4f96251a844f8a34bd136153f4354a27d0258a5d72c7)
(br 135
(br 104 (k 4 7 0x13952b6c6dccd2b46cbb) (br 109 (br 152 (k 3 7 0x792e5255353941511) (k 8 19 0x147c3b3a3fa5f392b40a5b8a82569849ba8f8164861607523c8c3a8eabd3d674de521e4618c9534ad5d4d5814ee734d02cb123ca528ca1d5751e9b9315a5c8126c2c955d4116589a68f2348a6abf5322735576728cddc3c95a949726152b9c8c1a82abd4cb3e3c88caca0a0a8cd748ca56b3dc69b691925053b5ca522c2c950464984591e43cb0329464aece69b5b15b4bc811c8a32c4f2c49352c8bf214ad2264d836b1948ad2fc47a95928ca5c4a5394954a51858a5c812528556829a6c9f22d72cf)) (k 6 15 0x197134cc5192ec32ec5f9464957650d49505355ad4718c936598632cc31731b678c351e630d058a4ca32ed4313f33a989f21e5e46e8e28cb167b1c28cb1a999e4d50d4c58644cbf9da232b)))
(br 143 (k 7 15 0x2eccb1364bacc59cd4d131c5d9661a4591e4c94d429626569665dca5275318e26c56aecc7979a2874ac63a36459662e4b365a56cf19649a7e9a9a259a574715a2347d204ad2e56652cb195b0c528695689b428a0ae449165991e5394d42b8bf26d8e504ee9bca54225699cd52f8c8a524c1dd16ad648b12cc9b10f4151d1a3260adb) (br 147 (k 6 15 0x31cbb4c4cf30d2b3445052640a22b328294a6a828a7a5656a7d312229aa833f2cc4f9465fa56599eea643851cfccb2ce5e332a08f695a8ccb2cd9e2cd87131673b) (br 149 (k 5 10 0x51c2cdb71118e9b8429473755c529368731e2259cc7a095716667cde7713) (br 151 (k 7 12 0x29eadace59b1c32cb35b6cedb34464c3420d8e688a559d24326a62e4bb2fcad2961a1730d4de6a186529629719cabcddb628cbb6885719c97598a506f33d422710a4127f112525c9d45cccf4dc6f509065f8b58f13) (br 137 (k 8 17 0x4b946a0ae53725223cabca4a9c6d2e54d1b2e6ee2b4c32c6ce46d2911f054450e2529727f67338b9464b4ca533445059bb6d490db4bb0e0cf4fb388725d022cf8d28d166b8c39af539fa6f350db4b99e528ad1922c9c479a08cf2953f9a85194a5db24591a4798285cd3c9b196230d17e4d95a15d0d51976438a52b4bb6d89b1e48d214a32c59ed108cd5cae23ace338b11bc9b464c327c7d204ad2e52eb31375fa9e329374fd3628989528fa4096616c415890a26eb9962a10a6659469720d3e25c832fc81214b943852ca48c97335415116d8a125c4da22a528cb12cd9ec7) (k 7 14 0x27ea667b1ca999ed10a7a87534b85fd3ccb50d8e083a9d3d8b50cb3bbb6ca08b23c9730d18e949af4914f576ee6346d9a34f21aa4a1f0e6bdbc599296d98636cc38894f2ccd135e776718e4fa9a679a2618569634f59d432fdb64945550567471493253382a7737))))))))))
(br 48
(k 8 17 0x7346c40caf5c48a68a3cff16692c341348f3fe6a2ecb386a648692546a047d0ff9a88a40cb245966164ff469022645186a944d585206721f44da683d9653f2cc972064a86ae429ca36d853b6d023fc819aa0629ca36883eb253e20451b46d28687d14e3790e479364c946578a72bcf68d1032fb2486a5693a3ebf9f8db0db9a8eb0d079264ff5395e4fa3446cff5b9727d09f8c8ea4688f3fd9220ab52e15e8695a9720c578b28d5d4292ad3fc812bd1a379a47f8d14d48e895035696ec914e579467914e4f946991029aa1a8191e5395e4bae59e4343e95a9721656a765bafe6285)
(br 42
(br 60 (k 7 13 0x40c2158e9bc64c910b29206459294158e4c61e29505474b22e50f166e2164a12957122834a6485688f42f8ee2bd02598a12c8cf1394caccaf689344fca54c452d0414a59b3ca3a09fe414bb29617994c8bac2d2f5057d295725d59d584a594c340594e63282ac4c9166992e6ba32499b8899228b325da27d) (br 168 (k 3 7 0x4b97e412e469524c9) (k 7 19 0xc946494a325c97e2fc82524d15892464826459524b98695a191252e1321c903911046a21a99a5c4921849524c928824a0cc93d881164314a4c96785a98840862975251920cc98ee640c4d15250d1f42dbaa9a8e89912f493456381)))
(br 36
(br 66 (br 152 (k 5 7 0x3248193e63d743c97e8129a3ed243ca965fa930d) (br 103 (k 7 13 0xaf588b2408b74c97297136498811d54e4b962579724c9e429cad2e61e0ea97264f28326a332a4cd4c0a2240b13655353262569d8a4aa12ba578a33c962435035c9132c6522c6922c49f4ca4a8d09f9790351a262644fab5b628cdb2e4f2c9) (k 8 16 0xaea3640a1b651028d1d48fa4e89cd4204d14d54926858a84bf16840b6d03468fb4d16e5391b4357e58e845b9725897e142649065f9342c5255097e2d2347da6e4ca4a3a284bf168db2051a31eba868b10b535435a3852169390d2e6268fa36284bf0b47d2369b7717e18e6d91adad36baa48fa14e51afcc968a1b69059344813d8b12ca9a9ed42204db1027b14e4fa6525468a34bd131e4db6490b344c736d2b2172747d7e324a1234a33f13e325b665858d761640d3532e3e27cdb4ce3622c9f4c84a55b2c58e45cd5491647a929a21724fd94c4a929905417f29b2932a4a04511d61a29caf2fcb128c1e4715249953962db27d1a23f354354906dc4d0d47eca9ab4525464c9568418d68f936b7132a72e4fa97))) (k 8 19 0x49ae222acc8b30c46cff59a5c9b2fc40d6645a8c29645164a381abc2bb29666c2584bf1b6a364a4b0d0db08a4650f9ab1d0d3454e61851b3c975b91f46c46c653959a64206868ce971fcb4a0695a0aaf30cbf2d2cca52227579ca4a49496b346a041346d9666b98e1d0f475aeb0a3888d2288793445688753444d03a228b28d9c88ed84329a22291b39cc8452365212e67a623d26a4d1d44503a8d4cac4468ca44d274950f18eff476ba1d51d535392c8649347d9aa1ab909c8e335164988f6451e87b4c44093286b3c9aa1))
(br 30 (br 60 (br 104 (k 5 10 0x4e51911d05505117328ca729921443e6e8da1a8d) (k 8 19 0x94a168d9fe29d9e3d913ada625cb6c6dcfc4fc7b33e529ba36475730317d85a8e94a825863a82b1c4750346c3ab31292e51a8ea0a4e5612569f96725528a55f505e092b4fd5d31cb3d696414b0f1fd059c8e226c8d2629926e94a86ba4520687a62b49612152527e5999f1919d5d50f0b1b29950a38da43fa06c9188a52c4468e242a06c9464b214a993256922dc41293a8825052952c4c46626cf638ee226c728d16958c7939661196e4c99ba528ea8d3325233e328eb1e061b69f99e59c6529415277f903139cca3264b6c31c8b4c99294a7242b3e1f3528ea08b31ab7a9896115c1d6ca0a91aceac2594510bf3aec6ea85286d208b3aa6a46a5c46cfccf2865264898a7f255d5730d)) (k 7 15 0x59324651bc89afc8d14932462cf051b3c62431923797e46831678875b144508b26499e7b0622ca9222687b6ccb1de6a11b44d8f994586497231818992e61a68a5ccccc4988724ba32648326ca5cb6c4a4adb2c0cc7556baa48b952436c8b468f65f9a61a0d28d25d1968da426486a06b911668b259e2883459e69284b9b485fab699324b94ba6351)) (br 24 (k 8 15 0x591a2abb24348b264a4ebf0ad2c4711f4722c8ad6487d5ca5c1b64d8caa125c835ca922c8db2b4b91b64096953a525ca346f3483a84aad04d6da064bae592cf2d25f9925ccc424cbb2c4a3428b7464bb1664bae428ca72159e4992559ac443d139a84bae6e2a5414fa5085cb6c8122cb89711c606a51473f4ac15c8f3fa66252ff51acc6796639a36d146867a14a1294b0942ba941363652350b6914a988be2364a0e902bab2452ae61a2848108550851b1c855898622cc326d72cf1733109b469025cacc9a79) (br 60 (br 134 (k 7 15 0x505296649f99e5057109a25c7365b48a72bcbb46a6a8511a599422112e4988b022c16c369468ca2694225d354c50a711650354742cd10754b99e06ca53542dd52527e6784292892b6c8b0e68d52902bab24879465088d9fa624b94b42d2f92aeab91765194a4689a36d471ec87a3e28e27412823d9aecdbfd0b2373299) (k 8 19 0x4658e9984a519929915e4b93212eaaa62678e41aa62679a44b906bab88c91b69733cb223e9733e6a85114518b72c4b928db616e49932db4d50228e062e505638a368845346d219695a26c7105638b64cd7251b6cd126651c0e7e10a229ec812e4a22650324c6da3649a06a11324dac42c58e2c88f459a2a330c4da16659868191608540a84c947962b92bd9e284c91695094d5c95e8111662146992e5664d29482a3a0b282ac49712e208b285266ba2e4649668c966e212e59a64a52291316719325054752b49c0bec74ce328e993030b38ca4e82bfc33d4d6392e33c94a95170f9a8cf19e47a8cbb2cc9712e85689f4115711643fa9c459623fae4bb05b408b249a94a36d8ff46d332267f8ae479fc7f91ea359858a14539327f085409733317252c3ca3818b32264ee0687cdc8f1665dc6c8797659a05a28d)) (k 8 17 0x4d50d0469667e1689b851a23505920549509922179986999165195248ea2693a3ebf3267e190830c9440b2db27cc73d8c7289a34d29264962324511464f98e594342c8d2d1c0b3c819b6868288ee58c64c956a5c86a93310d25089a208bf32450a524692b5f9922e52fb12262b5b63257f5d4086497e46aba69134a1206922ea9733c25c6f28c8226ae54900959f410d451469a61a05a6943c8323409320ab4a30951a41b3c970fa268e2c968da423732d497e348284b20c85a128ca2068d20ae41bd7269678cf47692234750ea28b3d9243433cd2d1524b9b481f4b21a89a28b24164416da6a63ae468da69a1b6a72dc8e8a3495a4c911a86ae52e40d494366351))))))))
(br 86
(br 84
(br 89
(k 7 16 0xd382a9697c346dca49a8ea928d382a0449a3c868db1b652408fe51aea21b8d4cca39a86199e4095f4992e34c8b5bc348f4de0b1313b828ea95827a829d9a7531a76734469c352b1a749a2894a93452cea989ba4c15259981d5b69ea5f45257650543534636e3e43553bb93705b4c6c44d275150d46da69589b96f1328a3fc6d9e2570d0ff1b44d96ff12f4750da292f9a9024794703)
(br 103 (br 130 (k 7 17 0x11347ca732c939a630c53a6c8fa4ea9946cb2dc51aee2628e170d21693df451d3f8685dc4cc397a176f24ea582bc7db623f4959d534fd0d326174521a5d8d328e169396f28c7f89a3c1b70f89cdc4d99626da65d865b3f1343d456da96ff08f4faa6a491f6d8a0aa6dc9930d5c4db5268a23c8f9b647da4b644c8f344dbcf8a0c35493f8a3e3c9f344db54e1f1b) (k 8 15 0x14555c899b66d1fca311fa28ea9291346d434b237370493fd03a28da3f9464721a3a865946869049342a4a40c8f47d135096c9e85d1768d97840d145b55c499b5b6204db1d4852ca3fa35351b6266510e42d039e8432349340db61fc428851d51b6989865c2d1340d466f25e9d8cb8d90e7fa268588f6d8874d946972367f92f8586354c53296a9c7cff0a6a98b71b6d85d36e0646d0349d262ea42da62644cdb40d0b4752551b244d68a11e4dc7d252ae4bc2cff46db642e7a13e61d9d2725c5d6ca2ecc92dd0b69899133fd46d316726d4612ecb4dc9b47db60ee4bb2c9b29e5e4c4c912e6994150993353426d93225cc92086504d96270f)) (br 68 (k 7 12 0x4fad6524754fdfe1d431c15254093f49b2c698de32d26bb22643e0ab721c1464b24a82a04a2a26999be16438571156ebf20621a81cf45d1a681dd4ea256ab929a2d6caa928a485b927132eed244d0f98c34435714dd538995e0ac3) (br 75 (k 8 18 0x29c8f26d7356d1f0ada7675519164d93e9ac4d1b07524a6e8dc0c1262a8ca9ac4c53e0449a3f3f86819457ba9d48fd1535949138db2c43d132bdfe8d8a74783e90649ca489a531b65b6c81a368987fc1423d338da16db4f43fd0d46e0a2aa6b13226a364b4c8686d24c7f13e4692632da63632c9b36e1e81a3e4391b21d1f57b4422d9223c8d6da6a36d0d43afc1243769a062fdb6b701966acb4f9fe5b90eb9) (br 152 (br 33 (k 6 13 0x13d5d4ea42a4ac92dcbb2e4a2a4ac328a42a4ad32166196ea3a3abf28a9b91e4348f89a4e196649a70d2048f858b732dff05) (k 8 16 0xb92fc649368faea751725f90e64a1443da15f4ffcc86dd06d2a4d1443db69fc9442d4786a6e7f8ff47ea64ed334dd4542d0f3fdb6324d326c51afe7f052167f89ba04ff23ca5c360a1153f928c31fe37986d32dcb9116bf32850d14652a831b0ca329caf2dc418aecb2e4bf3a88117665c15911025f90e414297c3fc368fa6f47c2b8d62e8923f854539160a14e454968a293452a89321c9f2dd0a0a76d96ebb2e482b0cca0b2268789594ebf34c6dc3c9290ac9526162265fa15259da3a435373fd5365c7fa1abb0bb44ea69ba1e7fb6c5d97f3f82864498ca3e9163a8a3abf0b1a6ff43d1b8697523e43e167fc14555169213736aae51c4d2747c41546a2c2e7e30cc98189c3aa8a43d0b828bb2dcc921c8596ebf428d32ecb930f4613f89a4e85c154546e96283451d4852169fc163e35)) (br 159 (k 8 17 0x4153d699774510ea5a1634e068996c1bd5c469973307564913699a25d972a314689afc6988e338ee4c90e2269311ea3648c9688671dd965c85da3ca321d7e6d0da44d574cd3d52c6dd15a632cbb50836b24d12ee0a44d1f5f8642ecee238ae9390e32ca6ac2a1c2d3b4dd274bc9ec0cffa295332d6350ccaaea82c4c64c0cffb48cb44d2f20a6d90f0b3feae0b93aa0b0b1b6699725dbfd035189c10e6d28c2fb47335854b26e99cd62695a52938d38196711a50a0a5fa14469335fd854b8586d90f451263b90e6d1264396f694ce3e350c92ecb96da965f90e5b8db4ec5fcbcb78982fe4ea390f4524e28ece43e343b90f57087a2a0b338590b235057f864da5454ce0643) (k 7 14 0x6f1fca35fa049321cc914240d1b42f2220835b4ca12fc8722d94550ff47d1db48b3b6d0394d149b94646d37192ffa496755c874dea644c8742da3050b0ea61ea4a7295a527fa06828ff33e51d9c8721e51cde2735049d4ca3184b96d9a325)))))))
(br 48
(br 54 (br 75 (k 7 17 0x40cdb10b4183bb6c9f2db0322ca38983994657b6c832ac8b4d51e8fb248286f2168522d1f27d0323f3564b4c10b131ac832368f156899a71f64b441418d956c94e5196da920ca3ae053f44ca581855b2539465a22261cd0f42eaea09a6c927e9986b2c22c9f52a6a3290d40d35344d351885264d62eae43aa4a495a668acc8d9752952585a5e14a8552db69a91f4bd66bf) (br 147 (k 6 14 0x7fcc525294295724c4a533d3229589648618d3054bed294c3486d244bd054a61b3f21b3511320ccb1de1aa48ff52d1395a6a35a7cb28ba324ab52a3a2d2c982b443aa6a9294ab3) (br 163 (k 7 15 0xdb4f52f4146196622d25194d3214d619f2f23cba14a6593e8522caf6d865aacd33267a216c932e0a4353513252b6cb35f84d97f0b4d52b2cd035191c146a49a69fa6a9593ec93451e618d14ac47d9255a62db65839b6d7e34ca33fd6657) (br 155 (k 7 13 0x14d4bd3b52535344214a54d5763f9464ed3569c4c89a6a8ca4a86a3b2b0c92ac9b8ea5e44e6a4bda234d671f0a56d93e59a92414d386a571b0db5d86954c576791364a564f8d31bcab59bfc28cab4ad92599864d5a703) (br 179 (k 6 12 0x11323eea2ea7ac915e619770520a8c99427e6a2248b2649f3460a51a4a42b4c519168321695a3687966bf) (k 8 19 0x12f44d1f56c8299269c355352497a1e7fcd53f07f899fe8da7c979470319252926d12cc4ca1a59afca1823db657176598ae65a96cf4bc2cdb6c38fa562627509f2ba145fa94869a305899491b73f27d2b177648ca419a70d858cb10d6499e771a6b37f87fa3e2948589b25190de8f86f07d1e324a22dc14652567fa1636d4b44e3ed313864906a5c7d2f4ad0f3fc3a90b131b6bf2cc6f5711f649965d9662cd7e26c324836da9697c7d2b192698c982c4c86966ff14386a6a95c3c97a1ebfab88f2ccbf192698bb8297e771be5c8288f47d925f92f4ed2b1b63192661c4ca1b168fa1b0b3fc3b91347d92478ca27abe1c0aedb30e3e4fca5536162cdfe47)))))) (k 8 18 0xb728cc919305234bf10d1f53e3a95649a325d585063711b649b4535106898ee3ea7c55c0d9240c349a64db6d6e11e86b6c775f8d11dd0d5ca5c4b9032929a9a236cd14d60a5189f12a5d9220a975b976510ff0ee4f9a2cb82b0a9a96e2084d9074555ca3102bb2dcd2103054d44093e869a47228a51abcb755cbb1029aa1a39948ab914d14ad35135baa047711e9f40c21e51d25716da6a23d1b68c15921b6898828f25d72cf12e6d95621ab91b640cd52b5f8bb2fe9246a0a40d2b08f47c316da5681d240944f2b9725191ed122655a4e81cd4665b623da227d9944e6b0564a945b9965f97643573311461aca395835914a381a1a89))
(br 42
(br 66 (k 7 15 0x40c9f172db3443253e68ccc7f0b14c57234a920cb1ba1edb40c8f34499a8b3f53632208c4689728c91233ccb34468a6aa6a63491a2b90cb22945a497e89588d133cb92248249087946db4d4d164868a5e325c912172db27c34b4562434b946489c8e042948d10572a499351) (br 156 (k 5 9 0x14a67a630f1764d475494b361996a11965997268a5c2e53755db64dd66bf) (br 36 (k 7 17 0x5891dd8a8c58d5d0f1426997e5f57213e0f92e59a1a994485961aa9a56ada7f9934592594d1536324fcd1948c34bd29474d1a4d1451aae8797d4743ff92c91a48902ed0732a6ae459ca549a2e1449b129ea528ca925c87f589947fa1e34d0f5c8d232e3230ccf1c65232e9244d2b49c9f04fe1b414af930343d933521a4fcd15c8d22cd3f3463325) (br 24 (k 6 11 0x30e8fac42913e7134458ae427cc35c8bf588e45c9a43f90e1fe3b15cb9a590f1066a24e3ec91a29a94b49) (k 8 19 0xe33508b30e1a4f966645b6c48a5a4a62991614cb1298a9207f58a84c90e63219247945490e6524ad8521b45449144a6eac2a6b5d0b352b45250a24491e518d11264793e692c494a323fd92a128a3ea4a893b824d9ea693728e7e529dc4e28c449720f91e329df0e13e692c464a8489bb89f94b0d14a9f2ccd19385c946288d252cb147d1247a38679fc8694268aec8b21a894fcb3294ce324bf43935194d1294b289f94ac912e64ca5192e4524a45fb24b12289f36d032cd3268d14528c91b65f966d322d4da2f0c2fd4a448db34cbb3459ea6c3c4a68a32a9ada8d12c6ca2e4a1324992c66b8d0ff598754767ead8caa6929528a54fd4d9accc448d219edb2cd3f34633250ce045954517e58d85914c9125cb1251438cd5258ca52988db3450d4ac94c7c6d872aea1a6888cd1525536570b2364d632ff0c99ac4f03b1)))))
(br 36
(br 66 (k 8 19 0x1a2c91b6a4afc508da8c9725b82e51936b6d131730d5f9292e519688b71a29a93f051d5933f0cb2de7e1d592512268f8899166b20a8326d6e3457226a71464a12e59603535b6c2dcd335b449f1716d9a29ac159211e50a1adb1dd7e9715e27c6d345628287fa3b45414d11a44355e412dc68a0abf8d1a5ac6922bd0520a5bd27521356d85392edb32cee3693e82ac482aba813473223eb141436c6d1a49f2c60b49c481159566502aea92a2b6cae8da40c0c81a3e40cd428469b288246a6b0d0b7104b14b906d19482bb695150f6d8c46d4d442d2f3b897a268d25cc636a6b0d345722e2db1b75d2044d94647b449f0d8b9ada9b4452d2816d90b46da29ac1592cf1964357e4357213e67cad052270364cc435a0a27d036597228e379265bc0d9e20a97adcb98697e89) (br 146 (k 4 7 0x43495a7e68ce4619a49f9a232c644fceab9) (br 130 (k 7 13 0x32cbf21a7fa26b34fd3113186a7e0d623ac4cb688ff44ca359d242647186949599b7890b32bccf26259b0cbfa49a4599865fa7e30cbf868b149d1343da22368995ed11fe89acd0da4da43fc85b3c87a17311454c6173f868498dea5a5c8b2167fabca36d85a63687a3e972173f2274d6890d49ca6c3e6ac918669a4e7f823da5498d83794269b0ccf86a7e8926a9f9273fd6739) (br 154 (k 6 11 0x692654969acc1fc7521d9eb119e2089722c7f2c4ca9c84196245b4ca33aae4878972cd5ba48975ca7247ca18cb2c81a2628d9ead8ea59b0c87a0620c8f22c7f22941102519ad29226879d482c9) (k 8 18 0xbf146c910364a529c912971a685a324b9698da1f9110b5f9a62ef6964cf46992e5fac4c0adab8ad2a4a528ea9a4bc872fcdb2e84c9b7994a519c8969217494a5199e859a7e6de64d14a4949ff495884be65310cf4c7332b23f3f232b340c5fad25c993710c914581cc9125c865bfc97ae341b4c34eb4532223b991a48923ea0a3b6952459ca4ba5fe9a2fcc9103649129710b5f96964cf4b492e8da1f9117eb110fb490f5c9697253d648b394d14eb8517e64897c88972fd621508321cd63f86b2fcdbc8a7a146bf146c934c36d9244a5d5d17e4b967911323490d615534fd2b64cf4ea352fa5ca3aa685957d477329946425cd63fae722594bf2e67a20849a5c871a27f5884c973914f4410934b90e3fac70a65)))))
(br 30
(k 8 15 0x98ae519172a490564868a5e3399087a26cf2527fa1e97292a56d834b3cb946440929bab2606464c91148d295a2067b6c8134d961a1a4d14360b6921a688295b681a62815744692e52b450d5ca9241593511494144545a1a890ba52a9ac4a62215352958950592516320995241ab24b94a4330d20467a7e414a564a522957233cb14c89998b6c44da51f54a929495c54182b4414a99525190cacf322254912ec9465291a34d23214a9225d72650d4a4aba6885092edb4fc65c3503b2a142ac8325cbf5ca922aca324c7f6492940cb3b2a94408a222a7e4bda222687b450d348c9a489b148691c9494353f44c16d20c32e4b14592e51b6c8cacc9ac0c4996292b46726d)
(br 24
(br 54 (k 8 15 0x4fc14854d405c4312f1f2c60a2fd0a30cbf3ada428c97144b16d93e819a225cbf3489714ce43f90e495a225d1f2842965843b6cd15d97e2eaa29d52559c6427c973286a1a467a9a812c42c4cf6dc750a19e65aacb119e58a5cbf5284f9f50d574288d22e962aee05399aae4b8afaa6a3a434b6dc7729a87541485d087fa4e8da1b71d4975475b529475417121a589a0a320d4752ef35073819b647da34525ea58ff60eee4be3e9ac34284868f90a9aed4b9c087f1d428d57505b6a4a5621c412e61a68b3c55e2695a4e415fe4ce3f3f26a429163a8fea5cc8974fc28d3f40eee7507fbba944fa929f9a3051b668a0627dfe95a4e36d2b346368e8d182a1497a3a2aed182c7ed2c9) (k 7 13 0x14a812c44d1f443c58a0b69678d14349f2e52e5fa622049fc49a4268b1414d22894a390be5ba62a88cf4c4815d97f490ea268752881444d6d93ecf4097223a89a6651a1edb4d45a5138dc0cd1ba80a345a4b3240b6d350a22289a38b460ac91456497e17e5b84a58b6c7722c9f26ad14ba9b19))
(br 54
(br 156
(k 7 18 0xbf4d5252945c9365598618634a1c571dc3bddcaecdc92a6a42e0b575a5764155e2bccb4b8a541495c2d46db039265965790f2ac975c9869f236293052ac974d4bf30cd2496324cacc6596625d7261c0c4ba1e2ad4a42e4ad1)
(br 180 (br 130 (k 7 15 0x1c419084409041acfa5123f3f051a9aca22a5ed108fb6c81c293e282db27ee250d334ed2f49d1343da23fe7e214288ba9310c0d4514995c7f17e649d61a6903fb24455061a44da246cff44d67491862cd765f8a42888a2045f93661c34d2588e4899027fa92146c92ccbf2ecc19a6a0b0e1a1870d4f8ff27e7e89) (br 82 (k 6 10 0xa125cbf3444093e378bb15d564b97eb910f434972c59e5f8e5490fe3a8ae2e89a4a4ff4ec931d4a2126db4f5132fc4d175422822b93e9da4ce2c9) (br 50 (k 4 6 0xd11c4868e46893e344ff4bae54928a4aecb19) (br 66 (k 7 15 0x141534455b493a3f1d09f89b22324d1979a9464b90cf5c943916d847a3e50b6d0d5f834a1abf225294c4821969f40cd158d945973247ee2ae91f9f95d8192ba48c968f14869a2a0a9a3435d4bd0d3445f9a2411b695a1e819a286a539113e819a2b1b2ed42ce9fa3e5ca339917234a3e8cdc5b681903a48692e61a10445688b8b6d038edd46797e659a22fcd194a92162414744d5c91d08a1a8a2688959385) (k 8 17 0xb336d3f276a9a8e4f4417fa3ba317e97a7bb911b86aba9f98381ddc5ca6c97c7c27d03448d2b8972b11716d91f9fa060a4a1a7a9fca4abd1c2e59e59996ff86dd494a069fa5693a1e8ff1481aead886f26c6d9372927f2f86a8223f3f1125cc352b7349faeb41cc894c4c86c6c64c0d0f466bbb5166619965f8a247d4258965408bf30e522fd724ad0344d6147d93851414a51f23f1dc292b36cb3cc8ff49d1db885fd061a0c92060668a931b4ad19332a0c3468c9c97a8294a9b0f16297992464c96dc7c6da5286a32ff22903474c943ca09418fa3abee14649fe25e6de1439596830d2e46154381a7f2946497a3b493444a1b686c6d0f13737c0c81a9286ddc1d6828ea9b6125f1f3446b45))))) (br 192 (br 12 (k 8 19 0x21acf22468d34a52cc5c4ea52a0a328289728c942752946541452524a4a25190bf4494ac91445259244b328ca84b122852e644b9feb327cdb40c9a9b681b248dae532173995251968a4b4521a3469a4494a59821592348d35ca3294b3d8520a94d6c892528cacd4da2f0c7f88b34c8517e7f6487fa6b4594867cd5258cb13b123a948b33a8699d67eada9a3290d3450a2cd0347d0d528b35352b51d033fe6a5250d624ada7ea6b260a92ccc8ca52233651757d5368a5350a6e549625291636552864c4d2b40d1f49e6a4664a2da7fb260b8d049b06329fe97bb92917e97ad91220b0d4ac8fa1adb0654b83e69c0c82b459e36e9b0f) (k 8 17 0x50cd48790ea3a6edb132d11451d6cea3c0c1a439145929489b5cc3486e8450886c2c86bfd03a293721d47998b8d945d2153549505c6cfc94b3208429042a164932595355ce14a4903a290e21e6640d463450327d0f10a3fa1e7751d3713f2711e32a1d9f772524fcea328c91a4b942a4a19e434d250b249982d6cb8a929aa56324b91dd16819a34d0a322c7564864a7a3904465134252fc295c962508d14ca94475351d4299483a9a63208532b30a38693e1cd165990d9289f4350a89)) (k 8 18 0x47a52db4348cb2c64962d113e58ae434c85289421b68f25c9f43572c486192669d1497a2643994869d5894c899a48a2b6d494acd18c9352c652cf256999494a428932c9a18991c4a2ae61a116db21cd12bcbf47942a524a625494a61a891196db1a9da6e998a19a8a2c2d3b4593e86a5e9592b42e4e4950d415fe31ac9224b8a65494653389cfc3fd472e61a95905495b731055934a286a52dc5894c53211305296929494506b3549632b3))))
(br 168 (k 7 17 0x2169aa5e813459e414c4971f44d19420d4a4b8e432aa6a04630e59e2046793f05436d22e712989a46797e9a96f49067aba510e48a06acf40833e92b8a6aa694adb829a2c90458193e0ab82aa6a3add4b28c412e4bb2fe1a89) (k 8 16 0x4bae5490d144c9ac14a240b243452f1913e8909f346325c9925291298ccc4f902689fc17e891a4c90cf3253f5d28b49206562c477232cb204b72e422b2459eba47545a4902d3818bf324b90b72bcd2589421021c91422842696483957572cf00959ec90e50208aa4b270aaea9a5114206b22b2519a4b32b8864d96ba97102a4a95b6294cf15e97882519765fa2436d6e5f9a41c8fa34ae61a47d0d0a22688d3244534b3c34a5c3fa9434d023e8ca4b89734ae4144692e52f1968da422687a248a52851a249734cb733d3e25c5747164a3221ecf25cd2cc8711a70a456d89719258972cf0ff6da952b22e6a1a4892e61a19e512d2649a5192e5a381)))))))))
(br 82
(br 130
(br 84 (k 8 16 0x770b6d0e922c9a225d8e46d2743c4298f133fe1a31e622148d26463a5c2ecb187a2ca30c25198eab3eb2c3252657a263fd763f96e8314965a24a99065190f49d26448cb47d1b0ab1fda30b6495e33ca35898e09e268f09924c856496227747176589dc3aa5c5587d3a976c765a6c8f93655a8e5b893a5e9faec9b1a28319d6249986a4b338591f51d3f4dca9c956318d332670b6da7623d0d4ec8f91186ccc47a0e3642cb74c48f0cb9796f0d899132dcab42d3b23d46bf19613657e24b495f6f4ee363129da831b9387b24cdb2dd6f26f3b8993b44cb74ccbb31d3736dfeb3) (br 60 (k 7 17 0xc69b4a30b38da165d5512a761cc82ce3689a16c58bb53c28a12cd02c71964d94e59b6c61481899b685cfc44d8e6dcd43b8cac2a7a2cc3516e7117438b7ac6a1438e7499c461a0fa6d87186b2c55a1a638e2b336847d4ec720c9b2cd036921667a24102a76395e5996e6148125f0d6590d6ba649d9561ec9f44db68585dc34db2ad96448c72ad354d9aec9) (br 48 (k 6 14 0x227774fd7e8506d46d7e5395e1495f9b4a75da656919e8917ec915e32569525395f8fa214c933d1e2fccf324b74d94edb0a4afdb69ccd49f11153447a14a7648bf2dd12d1) (br 42 (k 5 12 0xa48bfcc966688e26d0c8d10d6a2990594d49a68a4a09986864313694ec91662cd321cce489) (br 68 (k 4 7 0x1998da8a9b91ed119e2ecb746d7e2bda30d) (k 8 19 0xfb81204b10f5510da164390fa68a1451c08e21c5115345c762cc8b29286a269164f9a2851897152535346a21eb242c89fa9b812c23ee64da19285584b101a3e90b81a487a326a38905f9c4db690d12694209a6de65491f5350bfccb130d34468e4d4d15386cc6a22cca1194da3441435b1f419ccb0a36e7ea48db9a9a225e9e865273fd11599b7029904da08b39287d1669fc95623884d9b6bb2bc87a3646e7abf2223eacd322ac9b2fc8f59d3f1135fa7adb4d47339))))))
(br 134
(br 84
(k 8 19 0xbb2acc92bc55adc3c946116bb28c75b0a7a958bb116519764f926c9176578ba8d18e40a5cee2ecaf234ab32b2c518ff42d7610e51aed565789328d965ba0c2ac655d95e2ad8e890958eea352d1331d9657a3c2acff9ea06519760ce6bb2463a5c67aad969b12e44541584208aa368ba99495926395e5bb44a0b0255a1e94941344a0a3432d563c8cf4b91a5d1a235ce88d0cf5587d4b91a5dc4865aac978894b2832f92ae4ca835b08519771288a4a12f8d9748d9e54b55acc54cb98a64d89b2ad965dccc97a3ea3b420d48551d11b48b3d1e628328ea38582aea66587f419470b9389fa8b0b9586d1fcc74cd312ce3646d4732d2b878bb26c1d45f43e5e7b0f6a89bc878996ebf)
(br 54
(br 180 (k 7 17 0xbf142289a22ece288ac2c9129ce91388ac27912f44d29888c9c497f6521549131a08291871225fb22ec611d4792876217e878de4b984e4b7268b52810e417f13d8b32dcb5241313910b2d3d3f56e5e85b72b8985a0f34a0ef4a0b7294db58d28e237134c4a1a0e750ab9222b084bd67ce84b415c57345) (br 164 (k 5 8 0x3882fcc2509650ba50615866ae2a7a99302b88c345) (k 8 19 0x5c8ba510a45d97e5953d2cad2a8a2ea4a88dc5814c57231302144a16486417ec8d9489b1ac2cd581428972acc8d95a5c49810bf25cabb6a83891415971241262bea8bc9929451a2713131164984288cb389a25097e08d1fe8dc96e244d7188905720a1b6a825068a6766ab92e885c8e643029aea5992cadc9046066a5d25e5f9996e68298b03255c8e444471648711250c862b9cc8e4a82c9308b6a7aa0e1599585810c2a0c97125907f388cb175112c8fa5f8a0b0335282c0a63251654c732dca7ab6c457279176c4859c4d0b22681cf622b08b91c46898599217815850a332888f36d605352eca444d0fc88771c4d12e80890fcc985597139132425f126a5933d174c2262a086ea11c47d324f299)))
(br 48 (k 7 17 0x25218c595d936518a3a392633289ae41962439165494a459572a4da5b6bf1442fdb64485940916ab07d17572a49322c95657a5c10545a4a345d9b65799e1c5661757e156712fc5d97f11648b32aad2acae29414a535715a5cea157243c9735c6d94640afc47d0b46e82aaa22c9928771945d1c53279) (br 42 (k 7 19 0x153444ff5d8eaad99f515c904515555c882391645f942895252908d30acea6aa2974d15ca922c8c44d57228a9268a538115140f32d4941c4b0294e4453976105965f8ccd056526a505854bd814d50b9d10ba08db60dfe97c94ccc457225632a84412cc59afc5d32532112854f4c0c459d17659d865279) (br 24 (k 7 13 0x12fd88ba1a997a529a974724085d0ee6388d2ad02bb08f26d1a5593482b91b62e28dcbd355d8c76796d5056160652595240db53b1c6dafcb74b9665568e58485285024bd47445614a4236224285d328e250e145db3a2fe23950d72fd0a2fe2365b49292a33517e6598e67b9294c44252889776229cfa8522297c95724a52f504208a22286a3a9354f5552cc44b8acaaab32a0c945d996559c59279) (br 18 (k 7 14 0xbf25c2ca848da88bf604a125cd10cae45c8222090228873a9525290bf44819d023a9045d09a40a84890e56551572a4da45f92ea3859285025c5815b58517f112225d1967113fc2d86d2595bd5b5614a45dd484ba37611746597f116483b8c69a9745f9564681a410fad2a6a591354f5555477262d6d4cd8194c457279) (br 60 (br 76 (k 6 12 0x77372711f4319063b96625d0f328639b6651dcb31a9552cce20b416994851c47518e2788a458ee395085c58597a83352e2a0e54858d4b89c5552e85dcbcfb99) (k 8 17 0x32caf07f4ba8e5c5416a662a70ba3b9b6bf0772fc9b9ab2a545812368fd046d9469fb06ff2e242e832f9285470ac8b1a496db416b4207a966683c5695555940d683354283bafccb33c8992e50b1c8d971cca62c927bc988ae41691adeb461f5bdca92f25d4742eaa6b58d6648994626d1b852275511b97a265197f958884ba8e85d54b78a31b8a2aac44ba44db942c6d97e4695f650db2fecbad6f56d08a5386a389423ec442fd3325c8197a8e85a2355429434f4176260a25c9772b4128347226b3a5eff444a0a173a2829fe16c36926a2bce231cbf428cbb09338894f2fc2e81b9d1c561116819ff114b8bf0ba38a5c525f4b4e74b6b0aa0ad2854468e05a06a150329)) (br 180 (k 6 12 0x2e8688765d17e75209295956d5147207226ec502113a0a6ea2904a10e73ab91c5490ba209465594244c7718e633457e89) (k 8 19 0x2cac8a84350324d1f45d17e5590418cba2684d5085d99e3a904a10cfa0aa6a3a169a8e481a88268e4505311c97421ecae41416b5550e6165d1f45b68288a6a26b5ac287520b22b9a8964b6a6a445a1c2888a17515cb63c90bf1763aae4cf3448250867905022889aac292ddc5fe4c7298ea42fc3a99eb92089b29d650db18cba26ae43207d1d42da8a645d5085f8324111502288e20a343c8dc2947446aa92d44b3890ab28485a36a3a62bfa8a24aaa829a9452c335a8d25292168d9736251b25d724d69294b2381)))))))))
(br 159 (k 3 4 0x12b18ea2a971f) (br 149 (k 6 12 0x5c912649525594717264b136762c3ca870a28440d9eb617254e269b0b216af8b8902b92a4790f254b269a1965397f8923d8b28543a08bf88c3cc289e97f8564d5ba094f0c91e6ceffa6a8f1b) (br 104 (k 6 11 0x2168de6485a2217f0b16497cca1466552892168d86397f0b46d0a46d13a910b46d0ac9302b88c211ea19ae2cc2d1bcc91f4451bd49b41630ba9a7739) (k 8 19 0x2a5625fc6d1f3521ff535067228339c484b8f3670894e596ab324b92169995b4ce3e8dafcb35484391b6e57ea90bfc4b526d35279217394085195328d3356d7e97c2c28d2f85a8650d970f1ff1bcc842d375350c54aac36952934cc5fa8c8dacf1e07915481134baabea9152cc8f29c9b6a659d470b0bf4f6a6499667fc6f0a43d2747c5897f1bb8b1c26399604da3086d1870a25c8f20c9b2669ba7697a361892e68297d4c20c9ba9dcc634ce3ebf23e7facd5217eccaa4720c26d204479064d966a906d1548d184a985a1f992c95b4c42cd3154ea46a5614c5728117385098ae6169d9fe2e637993c8a3a1f5321eff2ce54cec4c686adc2d1f9c847cf3850b2610c420d7ea9648a1d04c951d372362fccb4ce5f0f1968dbfca1aa6a08a1ae77250d612a72fc4879024a964c7ee2db))))))
(br 142 (k 7 13 0x17e6d9a21474911e9bc4d1b14932b3b69a69372ad1bc494d1094d2496b51d32a92d224832d3552b10348f24cac58e468cf23c9b197311965ba2432912b6afc2fcd350ccf858fb3f54865a168d87b1b56d5faa5b685) (br 130 (br 66 (br 88 (k 7 12 0x1131bd7e658a723c36afcd24fd5d0da2f893494c8f2c711b3fcc7659472dd7ea92daa08aeaa69fdac899538fa4c93a3e85d1c8d98eb7b488925d3f4c91b236cb28cd30cf8dc2c5bc4c2a5126792f0fa4b44534cf25cff1524bc3e9335) (br 100 (k 7 12 0x4fc0ee4daecbf2ad426bb1c558cf1ed5b4fd760773d8da4ba857edb07d9fb4444ca62847d65906216a7916a13b9251f51e16d494baa11f5361130d4f79d5b5255f8cf14367c6d454dc8f36acea2289a4b4d4fda2a905dc6c7317657a3da289) (br 104 (k 7 13 0x332b711b43d1f5b94e57a5c6d8c789a2286a4e526173f534868938d98e9b8a29469badc934484fa25254452f26e63c4d0b07b1b47754e3749a691331d2f13789c9d0b9f89b28d0b36ccb2dc3cabd9ea90b4a934d26e478bf3f33d528d) (k 8 17 0xcf5346597e638a236902190c73ba9e2dc8d5f8c45b9ae6595e36d7e491930659eada635104d18aa22dcd732caf2fc923921a891e42f90b3fd4e2167b0811d4da98a858e4482986dc4d36359461471350c899dc8926d7655a859e579a62ed1f141328fa6a64a53d691dc6a218931dc8d2fd343b93619d2715d5657b3c31ca74d8eea7cc489658830f6539a6772256e050c943517d116da6a196934d0653d8be86da44348f899258fcfc8590b55a765bcc4895faa412e9fb6c772048b28d7e4fc5f95639946249b45f96e976383d4347d26ca714f659a621687c35495fcc45f9a73f1363e9b55299)))) (k 8 16 0x7fa268f8ab2bdb624acf86851ccb4d29adb17c97065a6b1289189446d30d13985a273f5f886afc9faeccf538c336c3b8d34ba6f1b1458dc9c634821fca33e9115351230cdb5fc4c2259667897698a9a1acb33ceeff598a3d348fa1e971ec8991346d49a6a7e44512bb11b4dd2f42d13a6a4acf1321171f44e9a928ad92f0f44e22bf28ab19695263693a26b368aa4b5a8e3fd9653893152ff49d250dea39271f5990b9f830ccfa9accf229aa3926a90e2a68f254da41e53249e65a2b1176579865357e17e61aa499113369473928a7f94689d255d59853576618bb53caf678ff44d66a93322fcb39c9642bcc32fe72c49a4ad96749092996d888aa4ad8e3492661a22685a3e4c9b489a16bf226cf35e7ea1)) (br 66 (k 7 16 0x176db24ca32ac9b32cd73442fcda25eb3da5554cd45495722e53206d85a26bf508a92e52568cfc5c899a8b0b24d7e5f1444a55e5497636287ad2db1bc43db6ff099237416dc2c879e52906b1551b6da8e40cbc26ca929d55b493287c4d72282949524cae5a2cf085a965fd1c6f44d113fd7251a9297) (k 8 16 0x24862c9132b9524509a369024904895797e4c94528a995a572509d4509940974fc822e924315c9a32513343d47c4a2212463e5ea397e5d2ca992ae99c44ca0c92e599c0aa261682b2954979a210591a089f9024bafccab2d845faa2cc9a26480a57f6932c468a19214e855d42cc885210d941bc933fd91a099345024dacc997a8ea0e242d3ad326839d0ffb0aa2c8a7a66589326caaaa64518bfaba66b48a355d69c2b926e5516468b113a8bf2cc21dc9a3a2251a5e64d6ccf4fe4aa90ea2671108dafe226521e448cb2517e419663e9d5522a5a26132a88a525c8af26ca7222b2aa454a64b93a82bceac9228e2236b32244cd735b4fcad9129fb264a79)))))))))
(br 156
(br 84
(br 129
(k 0 0 0x0)
(br 115 (k 7 15 0x34c534ff9a84e95aa6cd4d154e522947face562da9ea9b5561d3797c4c2cca589a7727063cbd3789a629f93f4ed3d93c143fe6a9d93594a7e988659a661c4d3d21e570724e89aa6959725d96e14a4ba754d5458e689a70f04ea9a56c4cbf4be6a688c33454b4bcd395a7f1f) (br 130 (br 82 (k 7 15 0x31c590ab4e8daa686d2667a4f4cb234b2b30bb468d4a18b26508dd253545d965b82aefa44e9a9eb2d8e7d09eaec7d1d432a75965ba0c27b5b6749ed14ab65a3c5346523c88a4a9a99d274bb2c52f8b9f44d5173eb1a5965a6c5796e9da548da1e262599b4599e8ba2bcbb2ccb11fd1abf) (br 86 (br 159 (k 4 7 0x56c89a165a636cf2dc4e8baa4636d3236bf) (k 7 19 0xff4bc8dc9c5fc4c12e83d9c3785b7b8d9534de6246d5392b6ca6a669e8ff42e5e5950b4bc9f19e83ee42dd664b87f83e8c2d20f4b1965da6e374913647832cb72fed26f634011a661d2c9b0cb2feee97987a109b2dda661cc5661a865accc32fcda2d71b236699fe9b2373744c8f67943197971fe6da77ad44c8f838bf4bc5c23e0e97a26186b317c3520e6d25ccf8b86d92a9b35)) (br 78 (k 8 18 0x2cc0ef1b44e928881242d34a4c2cd078da6293a1e5d9b685aac8750b1cb726245c63c9c49c6e0e0db074c43a9ec9741893a2e8d852208fb0705092657c6d2744cf627cf56625e85a364c62ea14db0c9d9338895ea292ad30db6395e5b9a6a70ab234311e4931d4559e80a46d354c50fc285519c211e41ad0249aa94d22697a363b24e97a2e89a37731625542cfa20e5f19c794f48d1d46d1542060e4d8ee7d1483cc1c9b23697a4e9ae14a6a6a7f9f48da4f3d2092f46d8523693c1d5b1533fcdb8da6a97d34cacb) (br 62 (k 6 11 0x29269acc46d2fa4a2ecb1964f4409dd9ebb30c8d8ab619625b94e21636a85571dc9b29c3d639a695) (k 8 18 0x2bcb1189888f22a95eb324aa7149343815a68a068a1c68c32a853b1cb7156c334cbfae97431ca72fcba2d0599a65f976369aa6297d34106932ad8e3d85f494a144c28636cf36d661ac63956b326d861847f2857e6d18550833ccb2fd4220924652a9691e91b6146792e9f92a5f9676516769368d0b2ab4c6d334bd1149e8a29c5d98667a7ea10b48da6e1458d91ea19eaaa4dcff929bc5997e61a54a48cf8ba7e59186495b620f1ba4a7fa31664792a5397eb1ae8899635d0b14f63697d2441cbf8d95d92b6cb98d325cc332e7a5f95d83895b4c5f3a19e92cfc43d0b92a22db17f17c682fdb629edbae9622fccf30c37acc83b2c59ac6929fc6c42d13a4a7f2fa6a34d0ad2042abb1cffae8210cf88cf47a166cf0915097ed68b3beb1cff3684ac6c69bfc654690275))))) (k 7 16 0x46d334acff47c8ba3ea0afc2e4f2a0c3c2fd3743e0e276db54d17bb91f2fd3743f0a42cff23ebf1268fc3f1a4acff47c8bafc8bc3eda8d0cb1e8dabaa6e7d0af32d7e9bcf45f4750a5a65f863545baa7a2e9547d204cbb0294a7e75508d356d3f32820ca16daeab3d0436cd18fa174b23e85afc7fcdf0a47d414d48d9a6cf25e1e1416798665a8443afd0f3685fa96a99953f21ea5a8662ad))))
(br 78
(br 115
(k 7 16 0x1072dcbb4fca520a54cc69369ea972b0a1b3afeb7a4e9788c9b491c2cd62644d29839354fe3eb30b35694a578659071321d3d28d725b9762ecab6a859ab50f69a7c24e206528c8c397c4c49c8b26ccb89a970544489a96a1a56b4c7d662c645a97134cccb2ad2e4d58527b2b2054952a7ec72561274a6d2cda964ad274d70e97acc4bd6663a8ca72962644e0e4bcc73161e2cd1334e3ed1)
(br 130 (br 109 (k 7 15 0x4dc4f6ae9fcc5351669f92e5b89ecc53f5084392e4cddd41166c3569412354b171766598eff0619a66394b13988ad2966b0711798c2c9dab699a6a8b9570f266879fe9a8bb1664ba7e83b3ac58bc442348325d665b8971a53f1765b986b341d4225c59a0425d4d65986629b495568c523d4b1b) (br 99 (k 7 15 0x1569bd4e0f272d6295971715d99a2eadc3c8baec2860e87b0c0bea15d92e25d6e12645976a123c955894a0bebb2958a20ea11dc9307eaec456652d7343c5299497658a527d4f1318a5fd536149515d9eaa7495cd42166ff3b8b320c9526c8f2924ba844ae050f4985d67ea123ca53162216688aacb10f240a2ea4a95971b2ae528ee1aeb12acbb5098a2854e2ecab20eb122ea4a95970b) (br 139 (k 8 18 0x2c44edaa54d4b4ec5cd5a519226babd116987f9424bab4b16586f20c8d24541629594d541619413fc61976629a691126509fc32e269ba8f0ab3069444792fa9e9349509365b0a466924aac566292c292a57b4c831a6a0b2c971b4c356da4a288b0f67f8ca6d15a310f65689909b598a24cab5a681be856d243115a81ce9852071a9e92b3101ba264bb2d5a5783392ea10a350b2d6614b9ab2c6f589ae2369b986af0de1b68248accad628cb24cb130da7070d75da162ccd76990b46cad62cfc3c9764d91e599625b883194409e58aa5) (k 8 16 0x146c52ec89a5e52a2293a1e21e3fe26cb35cc383844e4e8cb0cb735cd34acd41a73b32e324cc25e932f5755312f4ce9288abb371aa629a73f89a4e4c444e6a8895e49c9c4ee4e4cd2789a32cb35c49ea69fb14d3839ad276509a665e149516e2dcc53d9fe4886a9624924533515a6615750ee88df53d0c9455f437d345215a4a98a452967d0a6324cd454cd2424542b096262911a9d746a98a12ec54f4d736cfe36b3)))) (br 106 (br 158 (k 6 11 0x5756681914c3166a6a7e9531c971298dabeaaa1693aac0ad4b91a692c46198ea1a48c730c9f9e52a40c5f56653967579771168c645095e81840d6679266ba264b1246921e50b29d2ad3) (br 154 (k 7 17 0x2cd3f0598f237e3450db6b60f66f1674bbb93b4bcff44e9a369039fc642b6b31864ddde3240e9a831033fe3245d869716e579629f8a5c5d294ad2740d1147c51a6693c4d661434fe2e95a5293a0689a3eb325d5a53b4ca517f16297c655534e3e94a2293aac2acb131c8f2eca73d92e6894b0f) (k 8 17 0x134a123e22e81e84b4c463287a042764ba063248962465a64cd2440d6944632a0a1ed116250917344f29504670a8123295345a15994a45c9598df495a1644d2b46d1f27e95c2d4731e2cc975ba8f2f1765b98eff8c92b44d194a48cbfe6e1a22349b1923eab0798c90655a54a1a081ff492854189a528facd534ac48c0da640c2acb1819b43ca549f31e1f4d079a08618c90b15b0f464da43d0370502079469a526c6497605a20b751e5e58c655fa493f45dc111f69932536334923294a1ed1aadb494abea09fe8590331e1e49c50a2255acc974fd31266ab5d156468ab2344aa2ea134cf62549f45cd14b92f4ad2949cff095a8cb1255a65f55d9bc5c9b9a3112d2287174ecb74ad273fd463456228d694454d4ac656643c58b4c25637348421a49a47a8429554999894b45))) (k 8 15 0x47cc70c436cd29515583c5cca9078ba9aa0a5e4bd0745d1f4bcdc20f2b2575331d1740f0acc8972969236c83a62a360eba688a11041b542694ac3c41d4625d2a5054dba84ae8541179819a295d369719045b0c9383b0aada7e4ed4b20e28c8359ab73332cbb4ac4feea30e97031728bad65b93ea095b2cd871312b187754ac7c89a3eb0cbe32142c354d2f204871949f46444d4347d6e9729c2554236cf222cdb21c9927d721bca15694f07083aa87a4bcf2dc957a0a961f35))))
(br 54
(br 60 (br 115 (k 6 10 0x12b2563ee6495a055d0cb59cfc25d7252891295033522665a7c9f93f5354a6a90f5358a3e8bf1f491314d5aea7ac70ea3e8ab43d325798ad1) (br 158 (k 5 11 0x216bf4dc33c8b91b4cecec74fc32d8e59f054a2ccaf30d2b0540cd1) (br 130 (k 8 17 0x26d3113ed7226b3166579869526a59ac4a99852ed1926ca36da7e4bd1359859b1d2a4666ac5166d514a4aa7e9a91b4c51915732d3163e645958fad14a6a98b1712a62cd6fa7d1565791959850946bb2763bacc1be2e9aabc57a3663a558a4c91b4d485aae65b1d6231444536b0acc8117359ac4996ad741268992e83965ae895244d246cee65acc9ba8c23c818babd8a4c981254c54454a614353156223288acc46d8a4cb6e9a8d) (k 8 18 0x7eb944e325fdb50f2649105dd3f5be2eb6a8682a58b2afab7c4e321725f9430733cb187b14264c58c907879427d0ab43d19ae94295296a0a3240a1eaeafa4fd222fea08ee51afc83a630f20e2bd2951e6e4c61e8cd758a314a13e89fae4acb3ad0a52a0999205a18c94b345a1beaba5766e87b151a43c8d9728d1f4aeafad54ac944bcbe9f61e44e820c5b2ee44093e4a96695b4232cd7c2df44cd2b14b8ba531b47d0b5f98523f35a089f45ca1cd52b87db44d52b2861e9b9f64a57d412568d6b48ba577d21e5fcd5aaa512f25f7525697e1e1e172b14be320a5c0e333b4dc8dcbd354cd2b2072913b40e3240e829bc7c4ae32ff232a5c2c26b3b40e329bc4c638b12ae070f6aa634d)))) (br 115 (k 5 10 0x4ac2b6265d91395a2c1a3132ed177517665a56688de51d8c554fcaf) (br 106 (k 6 11 0x9ba228f91f49d5d4d525a0aac8da5693a2631e3e8b8395f46992a6abf092a9481d34cf45865234aaccaea446370f056cfccf8b8774458f05) (br 130 (k 7 19 0x2fcc3194b245c1ab6cd2a1067accaf35cc32fd42951f42c4af119525665894657afc57a0c3b95e972846394259ae87320440a364bcec5d8ab572bca1c68c736c89a6e83acd354cc9acbe9a57440ac2206baa69a4ae9651ac526433c8dd04612ca221761857e58966599e859afccf3151a126b32ed32a51662cd7645d8a618c34589aa671715630cc5349331b1766798b196d8cf30d2aad) (k 7 16 0x1411953d284618ab25ca14656640832afcc3458cf30d2a0bb1968ab42ca34494aca4a5999f7d2ca3234aca204b124a691141ca955a3e8348b292afccca36baacb0fb68bf4dd0f2cb1923325ae822d1b5d61e9b91b2bd75a09758ce141a5429521e8dab35d11f5f8728cb469a44d1f23e899064bd04578ca40afab093f63c64528255428cd34cf45c3e6ac5)))))
(br 48
(k 8 15 0x216a08d222ab4688aa2285952a347506956a547d1a20953459f7d12a68da541568ad1a4ba186953e8d146b542684794f492567a468bf30c9986b23d02c28af228af9ab6c8394a8b19e5f98634a555a45cc76ac14a28ca828bf1a319504accd52526b055690534445355254d47a2d2a0ab6da26ea6a82524d112845d5ebf346b345494128b2a487b05469053eb14468ba3e8814d50556b9c11359a5499314556aa0a73847d039a8aac539cd12e93526a68acd692329597268d345366ac549418a92c3e6aa5135529ab0539cfa31a95164d714b25344c6a4ac50aae718a6ac14a6a4a6898b7d4686a9a27d14aa69a28d316da08ce5449e3457a22c2dd52a68b550539e7a79)
(br 42
(k 8 19 0x164264a157d4b25d0f9aa0a102b340c5f967351667da68b143d654442ce6aa1346ba1665fa4a68a835d414ba1649909ba0a4550d74d19e8b946b5461a5409582e354d3551a9ea6aa513d5c9a227d42e720a68a0625505344fa6a9ce268db4fcd539c4a9f69a52b149e88391659d7494cd41c8928cb440d37da087a32a32955685292e67c5c8115a6bc0c9f206528a55f92ed16a85d07716566538c32fc1dd4b248b234acd4240a347d1d49913d36ccf268ba1651aa53560a14924ebb053558d14223699b6c33e3697a32b3829ab4d08c967493468a92ab58a3154d2b5ce91)
(br 36
(br 115 (k 5 10 0x95a7f5d5241f465315425697335082acd5aaa91a6a8f281089d756d4f465315425cb1c3ea7ad1) (br 86 (k 7 13 0x1664ba6e1a31b22e1e8cd1422c8caceba9a90268c9481902459a24bb5441d0b43d134cdb646d274954d9f93f41e2e6953341d0b4bd0f46c1eafb17083c5d9ead92e979161471741d2f5cd1b59d169224e83a262062e6de370a63433d078bd166b05) (k 8 18 0x49acc9f9e432cf28b15d635452ad9e578b36b8595f986a1048df459204d12e4fa3a8ba46a7a10f6888a2c94234d227d27a5d0792c9028dc684a03d9a9a248ada7d06240a374a081a8562688d15c8d1489754d04d4d1679e61e142b3829f448a36baa2b540f54b9a891828b4c3c30c41accbb5a523050f281a4b192e44dd0f92a3241d199a89ab0cbb2ce0a5dae935b68790dbc29850f4b213f8da2699a32a4accdb2ae27825c6c8135522277612c46b17ae95d266db1031752445eba3dcec144171a41c9f9b646cdbd0c14a15548bcdd1943ebb25468c69a2791f55d08da5e83a442d1971a228baa4831cdb4888a3e8bb1b41d0b43c58e3631e2685c66bb0507d3c86dc66ba43d5d82cd69a0db5fa1e1288bafca1576b2165628d1947517e8799e8c8ea2d0b2a48f68ac5)))
(br 30
(br 60 (br 115 (k 4 6 0x509735d14252cd4810b9468ca3e98ad1) (br 98 (k 6 15 0x20eaba06a1639aa94881b1d333513150a772541441d199aa4a4bd199b865ad35d2ae9da5535829f492966829349a97268abaa0db4ae9a23455d6a8af1cd373560a8d) (k 8 19 0x13d2046f577204d1be92b14648cfc47d2ac70b335d2b0318e81eb42e48d2ccab2688d18b469a332688d1a69f6ea4fc172cf16631704b1958b381d34bbdf6ca43c7d4a499a5355ae868a355d4fe4a21681f05b9534e0d65516a56122f692223b92657a0775634beb1a88b444aa06888b2c6eb4285a64ceaab491749d2546e6f5d9eb5433ca5acca5344899fe94a3e12e7d87d3458a1e68d745554268a4a5d6acd41174d6fa4a9f48d4f54a0932bd2ab32c5ab05))) (k 7 16 0x508d18c85234ab4284ba3a8faa691a1d4b11467e45d0331cd14b8a12641741d508ee4da543b9375a502174ab4aab4d1678ad17e68cf48d52b5459c409564c9492553567accb12dc598d6bf30d5a638165664aa6abf36ccf222c752834a22c76ac1440cb33482ca926895f45073aeb1b050d2d5469194d431eba56c15693eb141fead294c55988d6898ee7))
(br 60 (br 186 (k 7 16 0x1190cf2ce6a68ad24d569666dad52325fa823e88195e88d55ab5d07dae8b4508fa8f87d2e57d8c91f232d1575ab4d232a592e33cb35a48fa5e859ff4d575aa9521e8f89505db161f353ea9452a22316ba294a698a88cd4d511462d74fb050b942c4b9968fada7d6289adf54b2515d2958d3eb9c1145cd74d10ff8c8390727f8843150956699a2ae9f4574fa2d6a9cf3d) (br 174 (k 8 18 0xb30d7a6849b0cb73ea845d15546a6e87a322853f45d3b2cc1223fc6d374cd1949d1359859976818ba360a0e68d93346ccb63ad3053e86d91a3ec6d0b43d33a691721f572529320b3b0bbe65795f6330316f8ca534d20ea68c75360a40e327d9ab1485a1e44d11aa8b33149982845d2742d11aaab292b4c4b973585670512b67c3cfa43d352064dcfa22c6d29a6859a22d32169ba84ab16665543052fe7a1424d91a3a9a2cf0d167d347b1681dc8b35e2e6395759a84d124c8b91b41566505a33b10b9ec0cbead22fcabaaa1e829a246923112eb5422cd1264ba62863a6e6aa84c5344fae7) (k 8 15 0x254b14147d3152539c9a9a24ba4ab494a1298a54c2cd3562963051024a8959a9a23fd2944d055986898e7b10ccad539c4ad35164d16a8d1739f69b8d0d55a531c6a4a43ca11654a73db49a9aa6888fb1cb954c40a6a5994b05a6974a6afa0940962e9fd54aab44a6ada59c68d0e357d31a68afac52964a0db629562bc44482a53544d408c5355112c861904210b4452bc694ae360a345ce8d0a12bc934a9a252850a5425829cf3d))) (br 115 (k 4 7 0x5d0ae8e542689f43468a8d0812ac8f3fd66ad) (br 98 (k 7 16 0x28232a1e146952b33550d14204954d71b0508a23258cd505329354950538867dd42688a20e0ab334ab434483a2883994972855b6d0e228217e67c6d0b41d0f4d519829434d268eb5d046cb2328623495ebf43c328d2250d522cb20af22c672cafd0216543590a4994b2b1a2859464699282c859409ab5d2b41035d194b26ae360a8d21e2d231d35a6b3a56dd431c8b4986f3bd760a7d) (br 106 (k 7 19 0xa117550a550310333d2a2fcc740c8b50d74d117e1565396ecf1ec97508ca690528e5351144159e4b9a4653b9052fca540834d0f2ad9ec2ab625ed2a6a7e51414652952a459a2ad132294b24093e818752b5a28d0510a45595a61a846395b051c93229cd12c8d32871a7d) (k 8 19 0xaf2dcd72fcb105bd75456794e5d0c3509f41c98521ca2a54d215e5167695096321662ce3295be8ca5084ba0e9e88da0e89a2f7559883a5e8dace8b4917551567350af6797e838a9a7657b4cbf59a0459a0e61a2c8daa683a1687a2699a2e23685a1e89a661157d8bdd461a0ea9a1699a1e8dd16920e4816757d63499cc8a484b1bc28c354d0f44e6adb057b3c57ace8a9582ab40e542348fa7502ccc3ae9646914534ab499049accb2b182a345fa6e194a15684d1649909785a88d268b3d1024a9b62059ead8282fe0b450951aa5))))))))))))
(br 162
(br 84
(br 115
(k 6 13 0x4d53151c8fa76a6ca52f4ac659a70723e19661c5d75536664ce0e97c14ff1174c52f1865da9b1f3fe6669c444fd965da562ecc721cb12fd618f93188c9ca6847ab6625892b8392f0f)
(br 146
(br 134 (k 6 9 0x505116042949588a822b4a598b242c6a8c6d55a09413263a4dd3f34e239926eaa847d73a5c6e8246d0b3fcc9a69375d52f5563b79) (br 142 (k 5 6 0x15f2c34b11abecdc5e5a6a58a42dd7e2342969d04deb0aa688f4a52ec9) (br 74 (k 6 13 0xee88afccf344c923699a5e959fe859934d4f446a1ebe8a0a167f91e468cad323e97a16bf1270fcc85f8ea650422ea7e3d1668dbc88fb3d4d2af3125d92ad) (k 8 14 0x1292c6374143c87a8214b8dd06f34d3245c5614a5933d087244892a89eb4d2f16e4bafc50d9649a3f0f328651486d946d31865bafc4c59649a3f0fa08abc3d3b47c5067e87ee495a1e9fe041942111475a092f9b95345d4187e6443d023686d23cff2a94d6557d32894df4eb7950846d3fc288724d1f23f7acf21f4d0c62191e9fa53310d14a5b93a8d247a5d92ad29a879921a641b6d2f21cbf0eacaaf250440de69aa108a5b90e21d423d0d24097e6510fa6a62c956aaa850b6d063693a5e7f8d135b3f4a52f8fa1633c978788da7f7943cc9a68451d4174551d772b928287ca5124a42f37d4a5618da674b2535f0db2fe3693d04cccdc32d1124f324ae530f11e6b8bb5fb254a8d))))
(br 130
(br 141
(br 100 (k 6 11 0x3449b2fc1b67e11f833fcd34b897a6cdb32cd367ab45699eb5ab62fe7e7512f67a9a3d8bacea3aaea14a693f25d5a65a7420d964a91e5fa764f90aa5) (br 204 (k 7 15 0x17341c8f2fca12da991669fc4425e889b48d4eeda19e8dce8d132cbf8699d8ea14577624c9112eb3a4451abe859a64858ea546597eb591e47cdb645434dda15986896e61aceeead84bd5b68b2cbf4b849b0ccb2fc8f24e8f95e59b460e4355345c6d96661cdd2f678284d359b3cada3e9baec59adc59afe7ead1111745fa149f8691146afaa5) (br 188 (k 7 15 0xcb20c8f0dba6afc1aadab328436d5d4369a5d0cbb99425f9a39d17e3b91e4d9a226cd1838ad916bf26cf6678cf50a14429d4689424293259a542776d2557d36868d3485468991745f9a28527e1aa51660e9424aa749b96b36c8f34cd12fd3749e0e2548d1b46997e811a275598b712f68b2cbf4b9170c3c1a83374bd9ead) (br 220 (k 7 13 0x1ad3b34c9dc1c475659ba5ecf2daca8ad216cabacfd5b1865f94a4d8ea4e92a51cb9a0ea1ced412a633cbf9fc7c8695b8b8bf9fc9c59a7f2f5689fa3aa4a5ead296ea50d414350a21a479668d2149d2562369) (br 228 (k 6 12 0x13b34c9d8ad9ba3ebac1c9b94a8fa5ecf12fb6ae24bd5a88aeb3f56ca6ada4596e434b350c30e9a5f6a71f9985f9676d2b733a0a3a23f5b53d439397353d1f2ce5e4fcd1525439d8a4ae6a1ab67b69) (k 8 18 0x1366b26e5bcecd30afa5e2edb571e28d1166bf56a22bacfc9e96753d535cd5fbeaa24cd1fb6aba23eadb8aeb0702ba1aad295754466e2b4a5715119ea5ecf0a9df5a55ce66afd6c24e774f61a53d3da1a3e3586b4494d44447d1a44a3a86a14429b4651d444906a55f86994ab1906bf4f51e0ca85275362fb1f23d2a1128d13d074ba0ba891ae7446c45751d4baa22a513b47c932ea22955984beda6b54186a145288536d3488a5453c6a2fcb594ab32ee222ecb142a353d6882ed96b9a933350c9997ea4acb3f504578854990d65c9ca49072fece2fd1ea1ceca7cbc5d9b6678bf4389fa776533b415b8632ed8697c7d5b69))))))
(br 135 (k 7 14 0xb6a349d0d3b4a930d574b693326267b4e1a49eba1045d254a14e8d31ae742930d6355d3250a10d6596e64a153a4921a4694f41d3a9916b6756555e2e42e5e8f88fa5f6956d1234d9e4b98123cd149e0ead04d52f32b2d9d284954e88fa5f6d6351aaec4454d0d2a663a1b798f96797ad34d) (br 147 (k 7 14 0xa513133d5a68a7acb1114494359d5b4ed5a68a7ab30d14ed3d6595a8f15b4f676bf1862757569aaebf8cb2dcc3a18bba62c9d4e664fd35445439dc7c4c53d659654bc33d9659c5e8699a7656ca74c53788bfc68a665f9a6618b3296ad986998bf9dab55d9a8194a1659869d5458e9fc1c32ca14ea7aae864b3c8929432cafbc951cccc4bada61a41c97da67e19ecb56e2f0b) (br 127 (k 5 9 0x1933334c324c76d976287334c56769c5c99a870d4bccb) (br 133 (k 5 10 0x29a9f89ec1c83d9d438bccd3b2cea1883d267eb2cc49fcbc83975b4a9aa19931f) (br 131 (k 6 12 0x8fa6a8ea2f531354c5a7434eca4a7e08311c974eb2c65b1cd10ad328cb4eb4c4451a5698ec38b8cb2fcd131c871665f90eab155659a33b15a468c6aab0e3f33) (br 151 (k 5 9 0x2d2cb8f89d5d886b2d4a2b53d2c70d4744a93a9ec456654d35a6a7f33) (k 8 18 0x34d99063b6e9b69a9ac71f1652caa991a58e64595b68baa7691ad56adb498fa7a98d0c2ab995a45d555214d1b8992a4d0e3f1d2b68faba9ea3aa6a23370bb3451117e649a34d8fa6b3b061d4d3b568adbe89b902adce8ad296da4689bb6cc7344a9cd53f14f645b631c6dadc68b4f3b9f94fa9da69a30d35a1834caf36db44ca349d4f44c53f6986232a6e4dccb4e93bb5ab44e8bca62ad1d485275a657e749f95f930ca192659377727d029bd0c12e9fab58d5f45d3286999265aa64fab5026394a2cc6998664996ad4edd62e29ac32354114eb3aeb530bf5dab6658a993ead1129dba8cb30d5f4d68634ccbb5c5e1a13a4aacca513b5b4fcc95a42553a54c872acb7868a9da69a34ca7b2cd14689518cbb61c7c4ea9a2753d8bcc6222cd694fd3b169448ad15b75265669fa86675535e4c9a6c7e3b33))))))))
(br 134 (br 82 (k 6 12 0x17c8ba58caaa82165e4ac6e82ab099906cb55d035265e5448b235464ac3c819464bca3658a368b241771749e6695899abd632bf3f85a1e10699e8cb911ab4a14a0ace36bf) (br 78 (k 7 14 0x1352248fa36974c4b4d3455acc344649a2ad284aa4c4ea42a1caaa3e5a555324a1a5dd450555698ca639064b9562151150861ab4a744488a849fe0d92156650ba3ad54818d253a22c928461baa546588b50556535274c48d9ae95a073f6483589ec1a831b4ad439b8a4992b4cc4895361f2f09f92f81585316488d476921d5815248d476d33d) (br 86 (k 8 19 0xa0ad212e6b2ce9612a650a6ea52591052819ff699e946d311f2de6645e4e1bd4721cc32de3650616bf1a6504659891a4499e4bc3c2eb22686bab2aeac0aa217e65a06374fd8117e9e99421d7e85b495d21692a121e7fa3632cb4a164be829b97e7e0d218aca597b2b4a92636b446ef2b4dac9b8da9acfc1ba7e1909c8f05a9a8d481a3643988a722e859d48d9a65709487a2e350ec69cd4953fc8f4b89521d2f28d9ec9) (k 8 16 0x1795246f505a147425f3f2cd7e9e8cf10d845f9fe20d9287a644de7e44ab7110b32fc4d166f24bd734d06792e99444d64bd11264ba05d64b2cd75a4a19e835913110c3888b4c45029727e4497499222445478fa1e64d357e650bf1725fa348faaf4132495a7a3b97ea123e818a1ca8d32fcc98ea6b752e867b25552844225caf31cd70b74492ebf2cec217f4117e8d21e7fa36c9282b92668f85b9931b43e5e40e3a85da69a17f311eca733cb34c86b93652d8757d4ec92fc2ccbf2e6367f8d781cdc19f2f81d56229518668996598495acc95f84228c4b91259afd3d8885f947914f5320b3a092e5f992508d32fca1326ea5d084598b755d7e64d845f992991034cd1b648a32cd7f114a9d45c99e282aaae5a633cc7508895f82ac6d17d7e51a5f3f1ae579a24ad1b43d7e2ad0b4bd722fcbf4d33d1a85)))) (k 8 18 0x52d96418cb4d9ae59a6a35cd14a87b42a6eab2166194d41c9729cb36daea438d1134cb26cb321562525694a67a534854ab4c5565e9e92a368954bad236c34a5485a6b2441cb31695f54bc793f2b89745b6cbe86dc7ccbb4967832d29ba9646b0659a5452c8fb4dd4a1966d28b3b4cf4a31b6598972cd1a47c8f2ce9651d042346788e3a96769505b6296991f2cc4788f448215026b2f92e15c8159a340eab92063e23475505662351e9a88f2a8a4838da4ba3e479957e40d1b1964d94357e0693a2e859694dcbf8fcfc36e3e97a4e8588f8d8979951b81b3c818234d6cb4dcbf26e361fc6d1292a23a3e46d1f47a5d92ad)))))
(br 78
(br 115
(k 7 19 0x1355b4d169c7c25cc504757cf648a82b3ad8506b6b3cb8414a3254f648a82b325ece2ecb3a193b2acd34fcbb8fccc0ef1799cdd2f22e9faae97cac416661aa6292651987338b86595694cccd388c1cff256286aba8295c5d0526b1f14b47cd68292a97c45664ed4f4dd4332d2b4bd3d9fc9c32e0e4ba5f0f)
(br 130
(br 100 (k 7 15 0x65cce3e988892953f4c64e32cd38784c4a593b2dfe12e44ab51132cd8a86370d09ba3f3156c9723e8da6f3f5689723e6ba6f3f217315796e2857652c5c29a9892ead15a95478ee4191f2acad4d83dccd3d4c5960ad99c7cff53b6c674ad30c958fa5e93a328bcd48590b509aec7) (br 140 (k 6 16 0x6a9a7071feafc6ca1aeead850962cb2dc59996162b383b4c4a93ec399c5c2928faaa88a7a47d62d35994e858b357576509af3f0952055d5263665a16c71a6638b347e6735) (br 52 (k 7 18 0x32c8b8ca4b89723a4cd314d507476928fb4d662049f32db64354d2cd8602ba04ff49da647926b35dab4055ab59d25692d35986991a20acd765384ba3eb363b545c6a25f522ae8ecc6d3f1b702a11b613e48b4d66292b36a859956ad6189765911674ad32cd550a2432c652ecc3568b329daa9911719497149265a6b3166db20e59b0cbb56898a5e8ea3eb329cc76a94379) (k 8 13 0x15ab358456966c310243d1b50b2c27d0b4750248b4cd70c38ba6a122ad5851f59ac46184f47f942ad99c5d2f27a56c6caaa7f1f5993ed506db1d4e478ab578cb598b35d96e32c7123c26a7a38acd620e2b353c69a16774f48f29daa0b38da1f494fcbea92db3022ccdba4eb4698db658b36aa042ce3e1862e4fd3193cd425d965b9870d56a645793e20cd32ad764285393ed35b90d45caf61842a0cab25d96151a4acc5455d6c4aeda567111665b9dc856a865accb73545251b59b0c5dcfca8b6248b32db15156586ccc35420818da16d715632b2d4a89))))
(br 106
(br 140 (br 88 (k 5 12 0x40d1b2ecd3284a349d3d0a450853690b32ecc7b49a499) (br 74 (k 6 11 0x28e0649acca731449a04d113d3888a4289a3aa842dcc530d1b34f0245d2bb48c26923e418ee40d1134c695994e89) (br 158 (k 5 11 0x16f031760a2349149928d661898e42d3b476d34910335946d1) (br 81 (k 5 10 0x9b2074d1a655cfc408da890a150cd34ae2e9d96e939feb3) (br 172 (k 3 6 0x6115a68b3abee0569) (k 7 19 0x81ab4d7314a7344a69124ba0e5051d5b54d4d44cd0b30cd33fe2e15e7b5b4d381a569aeb4d61421851311222b9a936929327ba8d14ad35c89492d281345351294d206b319888976939a6b31365d96641b1cc52088941ca498e81a569aacc9f4b14e29c95a929aace965d)))))) (k 8 15 0x2d2aaaac8d0b330e6ea113d23440962a3598a35694ed3050c6d3340d0b23e818b183d0485d555645cc71b4d14d61e1664dac491285a60d129d564192f4134d690cca46191140c81a765191fac95926ad3412155629cd187859c4503215a631c550c7a5a5e156c74391418f696648722dc45b9864598f4916663b32aca0542890b4acca76397616958946b340cb4912956986f25d3127aca852aea8449d11508c33792e4455769234476d246de66e14246ca569879a4878aaaccad30da6146ab34e824f51a99))
(br 134
(br 100
(br 152 (k 6 10 0x4fca16e4b9444236455755a5d4adca897cdd6753ca732e2217683690ea209355c55aa697157622674228eb11b4bb249) (br 82 (k 6 11 0x7725e95c0c891444cd0f3fcacc6cc22668fb2cffb491b3ff034d2065a53f979469ec4428d84a4a068892f6757127f49444c24f40299) (br 166 (k 6 16 0xcb9769fa8469186af32e5ea38cb24e3a1b73721e231b097a84b74aed3333022848918c9bcff9257eb303092aca662a71f4ded28da8e55d0397c3c99a22ff) (br 159 (k 5 11 0x46c50637374bd27266ff1698ea3693a5ea0c2c97ab269a828da6f03216b09332b4d51f) (k 7 19 0x12b3fd414d4508ff4470246865444c205d6b5955273ab98ee8f8978ef9dd895eba9156111e4d94f110ee878d48f8ee88a56d2890d35062e7fa3e15588cbc97c7e0647e1e4dc8fa6ed36bd2f506362ab2f4d53dc2ab697)))))
(br 76 (k 5 10 0x6b12b47f32ac8de6654932aaa5351b0f0ca445a21955aab) (br 52 (k 6 12 0x7556da46991a2846d9464ab4ed2b321e4b86dda48728da6b71699ba1ea0b1c879a6cb21ec50b730ed26291b791517243112569698d325c8d8786290ba6aea3ada542b9) (br 164 (k 6 16 0x2241a64531c5588845ce8d35690a08a568cac343ccb06d90e9e914554d622568db4284506b4c921a69aab4715d452a114287b142adae5998ea5) (k 8 16 0x1a76930c43d41a885d48829db6bb1a6b708da1edb21c8ac321e43d1fa6aea88b1ed236c175b6b715637b1d0aa10ab63a942cca5b491a4b98e87b44215424694a2b4a515a32aea42a86d3991864bd17444674ba10b320c90b41509414444b8f65054d4484146853512848189a8894251142d280146aaa44e044fe22a690a6753553542aa8c48ea5661a4e858ad8bda5a614da0a2f51112ba95b9907b34c97285965363f69878aa8a237c3cc2b9069914871a6b708ac305d26db645a15426888d36d9d143112b50f06dc7ccb6991f878770ba6288d36d342529a45a7e9892e8550da485a5e46a1e568d343ed3c95c845d6955535505a625d4d87ae45b976535722b5b69a8b942996a1316b249)))))
(br 98 (br 140 (k 7 15 0x45cc74d4d14ac40e9a14f0312643902cb46cc34ba0e46c4ca346f25d6623451194c920881d35072cc9e2b4a712eb32ed2c40cd1a689ba770332d2b49cff30f0b9f88d2860e1118b8f68d3fcb759a8c4b94220ca15c8d225c8ea373f5359295) (k 8 16 0x6485534674a25d54d2b4d36956431cda18b3329222a68db4aed25a52f24ab225f31a488eb6d2f25461ae52f37098ccdb66893f1b69730d318ba5222f338893f45e3a959174aca0abf3f8588b94adb32d2b42dfe4ad35256a5c5cd12564e1031727e97a7c9f8f64b94adb1b6d116e958d9111b651c74a6ab64d53b5291198d2c8ea222954d4c52ba5df48e91da5dcc97a768ba3695cdc8ba16949298da3b5f81b24818ad254b98b98e19234ab5112a230d34a20d264ab4b91c51106164a5231d29446d21a5234d36843ae4b71fea74b847d034454d30b24444da9a8c2b914d9a9a240a654a31c4590e4f94a4b91ab911a349242b49f2e497295b7292660f0f)) (br 100 (k 7 14 0x1a92aaa9af0323d1747d3d27b1b2362068da17754a941525554ddb642cd3555274dd17518aac0cd746d2b979499ecfc47e064dd2f4ad1742d1f9f8bacfc8195a6144e142924557456aea88a54baa051208a8fab456aea88a54d7368db4ad1b3d8db31d1f45d2f691a24aa2259d792bf4335e0661494b463f4d) (k 8 17 0x30cdb18557572688c32b4d132d2e27acb2ec4f62e85986b911759a0ea6b450719085659664a97620f0313e40966cb36d372ecb756929464895352b2cd271b62c4db32c1ca0af31b4d49568aac1dd4d658e21c5494d5664d90335d494a85119459ad2c893542d03ba927a59469ec644f6334908a40ca42c6d2a4a329e8a4a4a3ea191e492655a302b15d51121ca320e59d25791464a963192eb29689194a5791179fa0640d6683e646d9469ed4436d3d9fa0ea692459a0eb986da8e6196e952eb718f8b365da572d3)))))))
(br 54
(br 72
(br 140 (k 7 18 0x9545c22b444a64ab08d12fc4f8d2a120caea570f40e9a15e65c946dc442bc872fcb12b8b32bcb12fc5a32964519b6439a51a21c4197e439a485a045fac45890234966819a34d56b153d10343e9a888692c55b352648393b49d1f4ad0b9f91f42e6632e071d1a2344d34a8ea599325887f926b34d447d355fb6c4dd356daec9ab3c5d99ed1568a690ad12c51b051335f9964c98ae7) (br 68 (k 6 14 0x15645a922a8a434cc30d39d942b31a68b23a2ea6ed6b6d5b05142a0b3325049afcbb21ca0ad2c356c347534427e26ab21cc15491032e9623d569a2950520a9a26ba0ad5) (br 76 (k 7 16 0x68a066552429059afc36d66a6aecc3166d118668d255a0ee45ab563050bce45b9524358baacd04aca930556c34750ab43c5da0842d266d946bf126b32ee0aa505dc1482c75a28d0ad17ed15668246949344ad5660ad5199a0b02a4a22e7) (br 52 (k 7 17 0xc51172550d569a26a9cf0523462a84254b382a7a43d2f49cbec7c9f9270d56962508852851a12a1a85247d0d82ab48d8e9436a90f3fc4191b41285116292b73da4414254db829aa73a1b69568ad1748535562628c539d43b904357e4191a50b14e70950a43556c74d5b4de415abead2a5afc40e9a67c3d8a2fe3a18b69235aa34dcf29) (k 8 18 0x294952c51d354c511b22e0a62a226112a28230c354a9290568962235056a8d114aa10d546a9a86afd8b591411854a4a962629aa8eee4589aa5298a414c218a8d25535355050bf529a262c36b28ee64e718aa48316835934d0f3461a8e9cf790d11654a2c4350a528d1a87b4449ab5aa9ea6a36d2f20e32a82a6907506ba5692542d4d47efa47ed2bf11b4cd7f4b0db15b632c516cc8db4ceea338bb2c6370f2fa2fcca2eb0fb483d19497a594d576821962869ab4b12148d8e91147d27738d52153d4d436d1740d8a4f9ae639766895652a6a6ac3c495353555ad339c7329)))))
(br 48 (br 115 (k 1 1 0x8d) (br 141 (k 6 19 0x294ad144652340976597e5d9a4395645fa25195691a5254a2da86afc774c822c9368a9aad64c14464755691a52c944a93e56b146296d8c8a28291ad51494a55a4c9724dd435252f414d76491b1d) (k 7 15 0x314b925668b2cab40cbb0c56755a8ea1a13e56b15352946dc1485b550d25e65a8685dd61e2ae068b0a50caad4d51d354c5a08a246a6e3163247d2f3148d295923249b354d7344cf31cbb82cfc50d2b3fdb641543858cb36d4642d2636c659264d9466dc5d2b22e959af0b19668c1cff9985dab48d4364e4645caac6290e52b2606af))) (br 180 (k 8 18 0xd28cb46dab15748d2324a519ceac21a497284c914fae9a3291a3194469a5346c656819a329173414451a3248fca531446dac50c94469a3260a950bf948c9a08819a329a68758c8a48cf2fcc9d6c5c32cbb33f5a64b44839fe8ba1e99b6d1926697a1e8cd360aad2945c90f4dd41628b9294c5b691a4a5054669ad51624ad2741d0323683a076714f4ae3693a0e81a3c36d2b9f89fb251981a4f1f5691a206b96ac745098a20421687d35b1208972bc222fcd322d0f188928d36285a2e24a841773a25ebfad79d2083d5699322d6743e9a15a4133a87b4b4d0883224943415c812ecb2fcdb828659b7052fc7a28ab48d254c53485da0a1eab4a1345130d196699a2e7) (br 36 (k 7 14 0x87a83292e5191d464a1e53632989294676221f2921eb94664a4a549465a2c5192ae94d8ca1f35141948e4b3d4d2833f64a928cc745b55d4d63213ead576922fd3215a4ca3b175753513fd8932aeb6d922daa6a648c8cfa4ab5a25751d1a245a6a4f91aaea3b4958c145c8b9688b6c14515898ad51422849b35cbf4485fa853217e87a34ad04ba3733415c84148aad2fc8d264c5a4c342ecaf8b9a2e7) (br 192 (k 8 19 0x2a6a19270f08cb6e0a4ae6e73cfc9988eb6e7e85dd44659685976ba9059f9ce25685dcc85d4d4324ca9a8685dd61e8b1ce36d2f45d2b42cff41ce79990d93abc2651a0e4a212a529648926542314a5648509aa6896439144c91a60a8cc6c1a2ad2c60a9297250889869ce6ab4c2acaf294b10a58692a9a98a73a844692a58a6a6a854655ca923151d354e794a0a8c8b114472354d152519163053496d33d4d3145360a95a6aad2945355a46c7592310a22e549224995089fdb58d2374d4755923b492b4391326982882d758d5b51d8c95d31482a6aad2941451f56c759219) (k 8 15 0x234a139c5758a8ea0a6a9ce354c5a0c6493a3e88a325754d8294a4163ac924a529ce8eca421aa1354d1294b206b33e1a6a98a739628d18a73a847398b195c81660b6d4d46147f33d5b1d2959224c65a3a86a2c95a1b0b23abb21668a1b7534c92919324a4a6297a3305b6905504e7c6905354e7ae88c99282ab4d58e90b4ae1b3f14a838ad294d54951d434e79f9312da8ea1a73cfc62414b9674e73550d27692c75a7330b14456d82844c14b95694a2954192871344895e43917e992e61a6a8ad414d58ec6c3399))))))
(br 48
(br 66 (br 134 (k 7 14 0x17e65c145fa3418c9328d7e890e433d0525d965f8cb2eca4afd9924ab20db49afd12ad0932057e1ca54236bfa0a1e4b8bf53c9b29c8982a645a57e25d4987b1443cbb46a0a3489229512d1056afd032070f21e81aae82b9) (br 142 (k 6 12 0x36c8aab194510cb205568d09bb6ca3a4a6a40b249ac6425c9f8ba7b5a54d1465b8ba9ab3d921696db22b3cfd4d41e32c50ca2898a95045aad725398a2330346d2ed51492055a469224a932639ab05) (br 46 (k 3 7 0xa6adac54d50539cd5) (k 8 19 0x43d352ad2529412579465a26ac14e703591e8feb487d3592107ad5c54d0c495a08d1254ca8c8ce89fd6c5c4ec9fb3a83cdd334669229b37b8b6c5f96e95196519176d8cb34a325db460a8188cb6e6a324655a54109f4ba0f19629cead1414655a049225193262e465335c5b61a4c94648f68ab60a232ad9a8a0ab58a6adb42fd4130a2069b195256d629ce82826c15495281774934416a049f82ab4e7354c5348928811654d8cb14659164fc14e735492176c539d051153212ead2fc236ad92b3c7b2ec2ca95928d)))) (k 8 19 0x114814d42a974a34f6329ba822650f1a29708a898686d916bf176811b6b71b6cf1b6bbab646d2f56d1667b0c61cd46192f0d0d24ba0ed1828813450d92ab4750895651da6905344bf224349a32556818d12c30e481868b29511a86b32bc85f994664a35f91e5395b054cad217f695545fd050f09536d7e679a30544a52156879643915acca1a8992a9444969348d14d65223532d51322b48d9fe29c9f0d2b32edb65790e51a344963a958c88b0a394b1b2c82b986b4a3234c4502b336cd1232b4d34a4db4444b2688f416683a0632a0b0a9aab41a559b4c357e146ad25ca541d6d53446a92b48d30d87b1432d2b2555a6a9a2e7))
(br 42
(br 72 (br 140 (k 6 11 0x11725447a5232c740cb1d4ae65490bb2ce3ad1267350bf20c952c63a4745a1947a3fc3116749664d156b1429aa12051a4c9a3050955691ae7) (k 8 19 0xca4694259ab4598f70d39c8ea1a50966c510d2cce7569aa628d5414e738902990b32653527ebe9671d56a0a739aa6294a2915a21b99554d3414e74c8e4469aa6294a86846cf45854b0d47452a3ad5314e7a49648691a589aa62a3a73886b14d543cd32350539c814cee486a3a73886ab495414e73156634d0539e7e4160e144e73150d3d9a49ea1a8e905475aa32b0d5f51d56a240db5387226926142bf345124ca94958684aa82126bf34cc386a24995685f98e67a9475214869fe699868d1249ea648691ad18288d53489174ad6a90d2b58b590c58691d5f44290d629ab415548d21b0f34d324769229286ab4b1494d5254a4b14a134de411aa6b55350d12854956b161e29268a6aad699cf29)) (br 168 (k 7 13 0x1aa73ae4692654932473ab45d1324486d946a12366e46c57e173f5dd315f840eef59283852827fd6d315e54987844e6559133793460b0d0c535532348d5449ce21b0f4dc6521b4139d722b5054d5934d1496295a6aa0b1d) (k 8 16 0x2b4c535446a3ac939c4fe3aa6a0e3dc6473a3b2905691ab952529414c9166ba324598e8b95261a324e7355051cead1342c52e8399e464653255a829ab1d141508cb36ca35f8ad345a626459254d182c34339920a12a68c953539d5a1424aa92c5354a5414ba3221d25444a32ad2c505162d58e899324511a51a11aa134495314508a232a24691421646946ae61a1ce6aa0a2691b5d29439cad5091a829934d15a6a9631d0a1235730d18e040c571171a6abb2534549568465b681d7481524ba9a919524892644d55a2eb24b18e845475715251a5348cc748d6a8a6a84c92c4d1829ce234c52b419ea6b6d1a62ae45693262d261a49)))
(br 36
(br 66
(br 115 (k 3 5 0x95a2c8134cd1) (br 134 (br 164 (k 5 12 0xb48cf19e4490ebb32cbf22ab4569765fa3456a449917e87ad2c5) (br 180 (br 130 (k 4 6 0x6dab4168ea36d5a8923559) (k 6 19 0x25d970f34cbf07a0d326ca76da5ecf2fc7b25d1ab9144811c4698a25f87a890d344a442fcde4593e1eccf5ca8469b44c5)) (k 5 8 0xc519e62a64d12b45d97e4de0aaa932891a41ec9733c40d0f67a9adb4698ab9))) (br 106 (k 5 11 0x8d4743163ab689a34ca32ed1b174d4629224ca048eadaa691b0327cd1) (br 130 (k 7 16 0x17667a354d116aca321a6cf32c8ea7623b3f2fd079ba66db1b68ba4a6a32cb74fab499055ee3171029992edb1b735568bac9056c5c8a9aac420f3343d1f4bd2723e9fe644dd1f4ba9a67b24a093e83acb1956abad1) (k 8 18 0x2ba9da3f171ad53494a335d22862db2ba9f04564912acdc48ca041b71b4fd4d649728cb44ac8818ca924a4b94c4b2c648b9b62ea05491295f9644a531494ba46cdb5faca1d1b62c8f42fcf62bcb98399e98936ba22ebfb684a5b75d1642ddb68127c8cc0c2d07b0c507206325f9369a4c59908d2fd03292535920e4bb331924acca32315c4989658c85b4956892a928cab5a2c50c941c94a930f568b2ab632464bb3517e8f992316c9358bf22529145193248c8db1dc8b649ac4fa068f50eba167616d23111489b8845091129628d19519a48c9525199a92f41d021b6534db2c89740a6ac929ac385d92edb1acc911f6de45679f95f190589765bc6db695afd8b1d)))))
(br 115 (k 4 10 0x2528123c8359916ad1028d534d1) (br 106 (k 6 12 0x14994a6a4c899526060b45126489459594090568ab42ee2e45cb24093e81a347515a5088b2c9025d) (br 98 (k 7 15 0x2b486d2569081574d1948959b686a3451ac9112b51d69447d1ab34fe9212e85a0f4bb4959664468ca9927f499b8db42eaabf08daca9294a848e89705327ca12ee36188c327cce45a344691641c75b62ec99b6d2b05f468b245d1bae95da687a3aaccd15f84d0e68d1d42ccd19fd8c4695a8b51c643455ab682c4ce8dab59e4a4995a69a235511d43d4ba1b0f) (k 8 18 0x2c8d2cc911a4a84811b68191634c6da3f19688bf292409a31f13d8ca6e69d0c8a4666a30c8da664ce3297a3eb311f23e93b4d668392f67a0434e9261a2c113334fc85cf49fc76924cc33e3685a1e99a051dd6b6c3490fa4a333501a9ac9359869926b35d91967b460aad0a5a1ea091652cc9178c902688d132c941fc8a2c8d292813cbf1756e3190e4549430cb3828d41a7055982fc5d5b8c643915124b8b71664091ac332c6a9ad2430e0a229a55a2b4893293268c3475)))))
(br 30
(br 72 (br 68 (k 6 11 0x4f45d0d11653d82a944aa5218659a5447db64582ab442c46d7657b6c2e8de858d249b4c5db0d5a68c351d) (br 140 (k 7 17 0x1c411ab333c5b97667d24a08348e245acd1ad182ab482a147508597e619a305568b2952c44fd5aa6cd4a147488a4a57906459352ccd122d5a0a411162310d29290a3ab448d95e45911494a20885a5946b1499a56579a6e7) (br 76 (k 6 12 0xa6a7a9aaba166ad294853569252535dc86890259ab4689aa56a373305474468cabc95b0d26eaf82cd075fc750d8d916a0a1ec5) (br 52 (br 148 (k 4 7 0x15a92a7ad547487b14e7) (k 7 19 0x166ad9da3e578ca3a90ad12c450a22d53151d39c4148b1d566508f662c3419f05569aa88a3a8111a2fc99a6a97a3eb3569622b53d6aa3a2b61a73859afccf39d0f62d2436d0d5698a8e9ce589aa10259a1a73ab4d511aa131693b921a8e9aa73a9379)) (k 7 18 0x29a8d29aaaa7aa4a94952c49ea0e5291aa6b55354951d0bf46a1ec512a629a30d39ca494912a4694ad59ea3a4fe1bb911a73afab6a3a25497314d186e64869cf7915d344819a28d535aa56a6a8e90f629cf29))))) (br 168 (k 7 16 0xd53150539c5112a688b8a248118d6d9a464b460a3266a1a58ace9cead04486968ab499828d166579929cf6d0c52c88aa4902829aa7397464902ac92a68864b460a81a6a6a9cf4d0cf25d7210b699ae5fae52a688a0a9a85af2695245592634a2535568506d298c3cbf62834ab60b0d1a66aa0a6498b1d) (k 8 18 0x11d2b50d4c452a6a82a3ac90ad39ca55c8a52c8d37926ae099567579ae9a3192baa694a73ca42e561355354950539eba268c939cb9568b91ed0733e3a262b933c395261a4750d00905234ad19f1d434fe6399d3552539d05224a5a6e8ca0a9aa06629cead15a8198a73db4449a25c9349fa0e6788ccfd0733cc9628b182c7428572284bf629a256a0b0d0ce64172465b12eb144daea9a2548198ea4ae24ab163a324b13448d8294a1a4315c4d11764086597669325a24a91943d336dc155a17ead34447e1eaaa6e0e441234814b8312f845aac7544ae456d241056797e44b6c8110587b455a43d8a69868d1255cf69)))
(br 24
(br 72 (br 148 (k 5 11 0x68a351d2c44bcbf2cc59142092c51a1aabf8eb14494d546a7aa529abea4ee7) (br 140 (k 7 16 0x4fe2e68899d2467cfc99b6c9f96e67a16812cad182ab475105568ba851a234525569428d15aa6cd416685a0e4bafcb7286a692e59b2cc32069395ecf1029a8a4395684141d0b4953489a22872ad2347568c744b8ca418650b55d214d12043917e329a55a2fc9a1448115e651d436d57598a236d9e692c45946b14959a6e7) (k 8 17 0x12b0d234b1474e71074fcba4291ad516673b14869aabea7aa51421a261c15254685f96f0d5f468cf5354954a5897d2948d535ab5923a8694a08d6aa2292d744a94b0dace6414b0d576b273de41055356667a36d24a8d134c5992abf0cf598b32557e61c1425d7e5b8a261905255670d4d525568ad73828a0aad1748d6a8ae96633cbf2dd2a82a6aad494d539c5d5882376959a0ebf39d8a23a40a6a2fcc34d60a32cc38684ac143f91566ad12a6aa0ab12d283a1e67b17724750d39c2055d434b319e61a555a6890743d8a73da6f269))) (br 134 (k 6 12 0xbfaca842691ad13141494159e9892ecb1a6b72fd5a19e2f94f692fd8a6914a17eada5d4d4fca510ecf4688d04db4ab32f1315665f475948da3f4d17f0b4d542b9) (br 142 (k 7 12 0x20e4bb2c3492ebf11acf0e44b91a8cae41149735a9a3f88f47c251fca32e435a3e7167b249b97e32d2f46d1f193034b8bf8386d9465b8ba4a972c967b145f98a08ad8c6572d506909f348e240b255a6a96305) (k 8 19 0x1292e4d1232c50a258a8225ccf21e8cec4d51928cd358a5d0c5a69933508cd74bb250d52ec1464a942549f345a6e70ba29a839742d62a4a829ce52db43157258a4a13792ae54a73a0a33c5797ec539d05348c564a345c5921a2c90e682cc8b4c5c325335c6d2dcb6c519b65b592d11a240ae379664648e60a116408e224ca235b1734499b6d9d23f81348c91cc155da488f8cec5d2782b266a49d4dac8d6adaae9ad5b732c9929ce1a3054956918aaca4b5d19282e74b4d3468aba9a95e5f98a57473078c83499232a33254d572ad))))
(br 18
(br 72 (k 8 17 0x409a2458452c453190e468895346321cc944dc5fd0519228514a9192cc9592a24204ca991a21372fe922289fb1c5729cb2a14d4812e9035652947d412bca12655a1a4993448146b540e242a92d15651a23532589aa0bf30db64522cb30af17566811664ba64579321c90ad156c142b42d164d12056982a6a46a94288e22d2ac9334d29a67c650f1949a292b4932bf0328752f198e894a04d10d349564409a3190ca9946b14167192655ae70bb32cbf5285066f59629a256465bc86b98e5fa94652541bd492550b698ab618429457e285032e8e2ad14ad144888a9a2ea4a8298aa122444b44d30d) (br 168 (k 7 14 0x6aa6439224695a4c920a8d18a284415048d5c89aae6f22e4725d6d20ab5f98ea5254b9448d2316930d135648c552489869aa82c7434c955ba921570d474955257e6586d9a305534329031d31592474469130d5c9cead) (k 8 16 0x6da1f3b11d6d9a22e61b1b27e8ccac63a1b0b39c94a6a3163a529aa43d49869cf4320eba94d4346ddd61e43cc9416364167e73d4c6d9ce658c9466364653739c3561e9b992324ad4360a8cc6c021b69727eb691a869ec86a24a52534d15b073384a9a2ad26b1d436ea4748d434e757ccc879ce45d0b39e7ea30891447111f6d97ec92288d14439325021342b5b64f8db5652f81a0456dc54911a26b458a0c94648956c752a5285c98b1d2da5d235aa23ab691b4957408ab8a255a4694adb0a6b255a34aba46b460a1766dafccf0ab5fab44f8cf2fd4aa1254d102aba98a14a41174814688d56ae45292b4917269869cf69)))
(br 12
(br 72 (k 8 19 0x40ce71a52ad5264949a22fd0f1946155d4d6b2b4a858a174688bb592642ec660a255ce6ad3423edb34425f1b47ca359a7f4982a4a3444a96542d0268c146193f22d8b351a325116e78c9195f42cc8b5f92ec52d2e7356522324525422cb36b59d22834acd2b0505250b55121b6598b3409a2acc1532ad046e9268ab45d828ea029a493268c154a40cad285ab3d0349a2409039ac657d0d2514942fe0e34d9e4b99429c7f22e321c91295292204d152632255124cc155a232829129aab56208a9aa064a902ad2650a3a8992b4d16a82ed0b9fb0ea886545929445498dafc2ca329762c744a8ca2dcbf0cb8d916bb529a214a16a84655050f62959bc8599422858e46c672cca35fa9414a0a32b4438852ad4483594e41512ad1d4853449f96687b1579348328d182a9482ab487b15330d) (br 134 (k 7 16 0x42cdb32d9982a8495344a0a92c505fd0436d11b4b32a499f052854a6885dc155a4aa245a5052fc890bfb4a0a515698a6909b224a78282a2fc65c142d0e475195424a84d332acc15a2072a1628509a262e6762991575f92a0ba4c99f412942a62836c3aa52544a9345292a390424a89b695095ab9) (br 142 (k 7 13 0x25c6d9624ca365b9465dafc40c8b5193e16b245a4d25c91233c51534aba5c392e4810db22a25922fcc941d4d172348e297292890d3b160632ad0b9265295a68228840ae4c52c5818cb545249527c81569326a96305) (k 7 19 0x4d43460b5922473ae52946473a0b6910232519688229162ed19295025a52b1719244a168ba3251a1e47d19999ad4666edb09765976bca321945164b460a0c5ccc646910564d466a5c8288ea1c8d2c9195191028ca864a2e5cead1ce19250a32a6c953539d5b5d1691194ba1e5f99273d756d62825513412e5aa828455a54a5d))))
(br 72
(br 134 (k 8 16 0x25442a3481a36578af135965b85f9ae65c6c8b2bd76a511a52b44284bf9ba96a0b14164b7aaa290bf268bb0509ab2a2265528b346865568bf1950f62a6429abf5292a6284b9945f8a4ad10aab15a8d0bf52d550f4cde4468b0cfd5b5298a14b0555485234c54cd256912a3a84bafccb30c8288a4aacd5a234828eab31eda21ecb4acd0f628b321ec508d1a85ad1bc8654153269087b5c10adb2542b8f63a8bab38d95e33925cc96121692bf21e5fa92c75285d0535b71b2cc9519c8b288ba34afc504ff28457c156e49b4c174512848a929055052ac3568148ca82a95a289) (br 115 (k 5 9 0x1a25d98a509628d5743a91a6a9325d0415027fcfd664592aad) (br 98 (k 8 16 0x6148cb44958da16bf43c9a8694aa844669a536f2948a5329aa494d51328cab34d6885296659467320b2bf43c1674d6dc646940808114afd664bc44d52c6928d08333c658c942ac8591a43fc652c9110a50245da319494a1042a4a598c8d24cd051b8d2d221f29296879a4995051b6d11942d7e87869508d51c45fa6e87af27f902595243fc812cc644675a467226d9a48ca651b5d2d21a22922e1ea089a9446790e1ca04851a24ba929a962658c821e36a8a34af20c40cfca12fc4d5495f8af2fd1ab3349350d14d4d3194cab4554a0afaafaab2908d4ce649fd240ca694092aa4da57e12b5f8b146cfc2567e81d8c5897eaf02ce451a41a2e331d) (br 106 (k 7 15 0x16944af22ca545240e9a4ee40c6922a6a38840ca122a2499458510b44523a82da5995e541564714a9a240ab46391124d03045a86ba22a3ac72d25569282a551240829e0ec745d0330cb70899faf2952c51d142a52c89a9495e52963a061ad794a95aa134974074a23a903349022ec756885db44c32c82f965328d) (br 142 (br 104 (k 4 8 0x8a34c973289fb43496660aad1d495) (k 7 19 0x2324c82ac97a5a6e0d2db0e45d69da440966819164f5a7191565b90e1c912cc9328ca6b412348a4664a232ccb6c8b05133e324c9173520e28a04ca115351dc2f872812250a0d3c16649927e459021331b41d1f59d260aad059af22be32cf232b7166bf30c5b8b347d7e8956a5475)) (k 8 15 0x46f0a17e8d68ca45d0e53d2b29e92a68b32890a0acc3922885409a22163257481214c0a5459de4d22b28ba82cca32452329544ab4aca3229a591a4559460d54d5999e5348533d76d1292a514d59ac51a16632a64a11110b4b2a52928c9322654ad10d12851a7511929622959e88ca9a951d46da346922444a92cca94992e822a5e8facc952665263edb0cf599374cdb6811074dd2f47d2759b446d933a486544559976679a5020455999e6968833d0238acc5999ed114c646d9a6618bb68a641a8ba2cc8a458bf30d2a09e351743fca226872952669b915b68956c1441d3f43c83a1e6949d5928625d0799987195687fc65114be9b35))))))
(br 180 (br 100 (k 6 14 0x28a82988b435074390d24085a4b83593f8f91e95045348723887440c722896723c8b5d19e289124bd248156c744a92e508a2409746288a8d29468a7e675b62263a346da4769aae8bb05) (k 8 19 0x65976d12549f27e99b6c08acf4fc97658a236cd35b89736d7f0d10534c976590725d7e5b9771d39d5a6a85141c328a256afc539462e97641d7e8d39d8a0ad3163a73a5432e0ad117562690812e95a4684a9a420cd2c51c4b18e8ad15ad18291d5b48d6a9cf19082195194a872408a689a2ed044089a5fa842ac972bc822bc423484588475135428d0cf25d1aad8683f90401084152823908bd885d36c723a89a40a854a20c9704d8691aa16291d1a56d3455d10240c81aeada5d235aa345ceb91a21b7491b69556aba2e9050db28a0abf0515d94636c775f8db82ab42ac935fa542ecbf52a84d107505682b986836d563a93e5896e8199e65ab4b98e85c9744ac6b40d2a5cc75aa89)) (br 168 (br 142 (k 5 10 0x9912eb918a0d29756b24649ec2b67e6a872649445c9928919269a0acf08d5c98b071934d) (br 166 (k 6 14 0x23495314e712b053445e45d8291a21b4152959629aa9912a929ce6a8e4692b46aa242168dc36820db86a5e6ad05254688d50892a1a68a34e7acae436d8a81a0a415255655a505112951ac9) (k 8 19 0xc5354e741499a5e8fa62131829a41a60a528e48118d8294592ac89552512234655c9599a84d4a2c9629cead0c939c895689a529aa92a639d15a8889a040c5cdb349121a5a2ad8298a6a9cf6d192205035258a6a9ce829748291a4a9056898a314356145f95621799828bf50aaaa511199a6a8f93540a5ccf4c532414cf20a4b9569baaa46902a514495314adbc882a641654a20a0691a591377a28a84468a2c52b69220a995e45299f59254ad1c85397f5928d5541482d249508a2fc1ca8505acab482b451217f05234c5264893485fa94c525425d4a2e98a150a56d93f5fa3403aa54c4b20893725472a128288d55730d))) (k 7 14 0x195050c542ca21c962254d25c912ad18a6aa0a2891239ca5414c9a697439cd5414b294a92649624c8a234a343258a6a96244833db64a9a4392c44aa255b1d07b534972954244889348529b68d12a26822a10e469225730d))))))))))))))
(br 84
(br 180
(br 115
(k 7 17 0x24aeb174154d4453114b5562e68a22a9a9b29474296272b51c8baaaaeaa282a9298a7b071678eaaa98c7c94bfc98a929488be257551e7a8ec9c2e5a695976639335f911475973f22ea4946a3a4eaaa630f)
(br 142
(br 130 (k 8 16 0xa99662e24a9575369ac71f4f454d9255ac66397f074bc2fcc98693a47d2fa98bf63c4c55ea697a2e839573b18e276852357f0b1965f98e34c9892e44a9ecb15663afc9513a4aacc4e861d357d6754186ab63e23e3490a4999d1fcc34bd970d31e2612ecb2248d254bf85ccc86ace51c36e269733c89a25961f40fa6344d9661ced3f8389eb2d1e23cd5aeead4d92a1970d1ac8f5f8b68fb4d12657a559d0933693aad5d5671b11a2249529d0a6353d4373a25e99a1442d06ea11285674924f55b27) (k 8 15 0x2fc4b913116146d6f45d1d4446bac685f9925d584324ab2fe62ceaa2b0c46ea10324cbaa6a2375576aa46d5752d3f5748b54436abb11b2a545f8bf0ee4194e5c9ec2e67e329b4cf46a146494d5d5336995688a4e654c29744487724cbb55036b4e3e57dd44995e1a71f2bd1bba933aad344396e59c452a32cb72ec7b0f6c927e26cab254f61ecb136c92d34288890a3e92ad3234ea9d05d5b651a144e9724789d23eea2750d23f2a95083b6d0a9e91313c4a606db2ea36cf6ca30c9d1b52a6510728d0a8d1754f44fb28a5a630c3692e6510a8d099a37753a8a57e44d1f40c99a4e4be7e206077508f36820649678fe2542d949713a8686d1fe3630e4e4360699a5592ad))
(br 158 (k 8 18 0x11393a8e7fa5e4be668da06ad103624ca45c6497e69c6c3552c69a972740d5b6524e5366681d5445d5740efaafb42a3acaa68b2b25031652b636abcde5e4bd3353503aa84ae374d5755752e82951925f93aaa9552e84ed346a17fa50d6c2a50ea3e93342cc7435314bd1307d7fafa64a1a63c9d964d97e6886594e9d545632ae274c765a772722e6dcc493aa32f14141d3351d2f6586d5744aa7676a4c6cabcfcba49c93a1a52a2697a36cb59423c9d2562e46d136dcec421a889a0e34cc97fccc2d7173fe670d2667faa32f0cb2be1a479fe83c9c97a765792f22eb3cec3454959e765249b4ee5fbd1e89332d334bd3b524da5dc65d052f30c7f4ec6d5a524cb20e499971b266858d19624dc6e933b14931d0d59e36abaa244e7ec6cbe9b05) (br 86 (br 166 (k 6 16 0x26e9591b55d4b43d3f97abb655d4853fc13e5ba8f3386a0e7f85b8b741e67418d95336e1e20ebb96f1b27e47acea9c7e762cea7ac6a9a86899ff0d55d5152d3f2cea9c3e5f0510fb2b2b29) (k 8 19 0x49d2f11fb6b2a1b575c2aca54d17cec6c93a3cc2a7e9d1fe3fc5fc1e7e143bea74ff1fea993b3f8b93f9384ec5e1f3105f64f314cd0fa9ade2a64edb76d65585596375105bc6eda1b54bc2a7e46cff978b6a5e6149d87a96ff54e622836d9988fc3d4bbed246492e879a65f881a365fa97753a8af4bd2a10ebf1d50a24eabd0d4753cab95e99cfd4b29f0f8283687a1b4ca45d1f4ad4b4ff1a226a5b4c679a636a84bf428207a943db56c57d129b4eb650a12fc8d42e1445e1e8f92f8d96b3fcb799c1682b0965635a55f4beaca2de2705085636ca99a0b41a898d17e2fcda25e6d4a85fa1f2f5ff1b6517e6992a1a695bea8e7fdd49fa622d6a9a8f3346eea4cd1f46efb050bb32cbfb28d32feea85a4c348997e3a85097e649d6ea2fca09d48d2cadae357542ca42caa12fc8d4292b4c55351d2b5d)) (br 134 (br 130 (k 7 18 0x15f0c32de662eeb6cce82a3c7c57e670b2beff06196f1f57e667fa8f112664ce92a3a8633b331ff89a0c5ca4a2f0f0a9c7d3f57d4f59e9aa5a8ea1acaae85d57e65ccd43a48428b7a6cce831b10aba82357e599971b3fd5752d3f17326d965fc3e9a4fe225345b50aa6c6d5752c1958953596a4aaf0f4fe820bf87d3511aacbc2fccb89a5e85852afccb8b8856261f3114f10a52afcb32e65fb2e62aaabb27) (br 82 (k 8 15 0x224811e4610811e4579869a0d08d2247d1e69a1f461a4884224411f4438913310caf46d7e648f311068e168225e85c6c526cf3f2369fd94658f28dc3db5a6a622acc95b585889b41ff41cea6288974b0b3a0f2bf326238d30ada887cbd4b21e64c4db521755a682eb2d1f2bc64a1f12113659a25bc3c0da212086a68b26c24dcb388a742e4aba0828c034141887b5ccf1655561e3eb2cf22acb933cd1468af10f2086f0ae390d5122e8ea7955410c6309a835da357e85) (k 8 14 0x4921ebf17f1129b8931288d55bd15594a827503546d9269ac2a88ab34d0f32425d0f949d6aa9d1553d929504ea1427bc285d69662448555965f9a27b0f75b1a25fb226d1725595ecf1415756117e7e4bd9eaaaa288e151a850ad95681cdeea207374aefa10abf31e96aa851d2f554bb7525e9b9278da06347755756f99c446997e2ea144fd114bf2b61a4830c8d9bc6d03226a5a068fccd2b10f5ba8e40d75555932f17e69c2e9a089b254e599751e542325565d55d5fa9711312beabea9a8e192a5dd65e11b52d7f75576225d0d3b2b122ea1662256206b797d358d192a3e2495d848788dcdd4b4ac5bd932fa695d20685ced968295))) (br 152 (k 5 13 0x33ab3093e76aacb33b85022ea9b2ca73e92a32c45274e94b7d087b2cbf42a7f6d) (k 8 19 0xb1d2553344545a5a6cfc0cb2cd1a6d2548512ba5274a693b9d5f5850c3a4d76766153fa8c6c41e9a5293a42aee5b94954c9d1133286d5252a2fca7b694d634854693b3f8f91b8b8d15751787d043e99db6853a756dbe86194fa9adb1fa68b6d26ba5b58d536a22143516d42885329b58d6748fa8689a5446d53a694dd2b2aceb1a7fa344ad74ba94e4a865d34ca9da0aab330d2a34851666d43edac6acaaa88da1e9fd34952349da0cbc6153a3eafa3134359d85aeaab27)))))))
(br 186
(br 115 (k 5 11 0x1314f499a6e979279ea9a98a3a56d445d9a665cfd29) (br 82 (k 5 8 0x64a833d5546893544531a685557d99a36cb4ec1503) (br 130 (k 8 16 0x4453124a88a9a7d11245cada931342e7f0d18ea9883ea4c99fc7445d1199a829a90745d0b9285fcfe3b5d29aa4a4a4fc8933e1a8e883ccc4352599a3b3f50537aec6c3e999325895e48192a1a88aaa0c79fab62fe62bcc34659a2649f6a2a093f8ec9c5361aaaa82a9949536224d64e4ce3a2cc98a16c7085266621f4ff44c8fa227fe5c411957341e9a142c332d1333a88c92ec50b1c6998eb31b67e33aa0ccd270cb638b399d46369d23a245572878986b16be93a9b9a962448aaea4c356f27451aaf379f9530cb2dd2e599122ccfeadc34a3993379987f50464ccc9152636ad) (k 8 16 0x11f42d3346c46d336493346d435d0a6ae589a8865a4e8592b3f4cd1b545923254132c742528d9d5924c52546d4245d0b46d6b10b57926889e42933156ccf4fe1661a36c924a88aa6a3a9aa14a949446aa194a10ca3caaa508679942d9467929aa1555a69503f912651e4a14a8795f4eaaaafea22e4cf31c69a84448febf09f4bd42ad42c345094d4a8eaaa8ab34ea222236a5485098c452a3290ac94dc68488cc54d998dad38e8750d455554a68d3154758ed467a1a699d442e650a9b3369c366a544c9192a8c755a9d))))
(br 192
(br 174 (k 8 18 0x23ab2a2250a558510b446964dd3f5facec89432524a85a23550a146b22aaa144fd11a693f33c959289999e85a493f179a69994352b25332a6b1311092e65794acd48b86b492e88da1ad8a225d265259e8cf2925797e53a54293463a21aa10b192a92d122644cc336c93b3cd3599796897e95368be895638927f93386c947fcd48893292cf4494994a9a31d3a93b1dca697992a845399268c4446e9a93a7e4d59e3260e853e832c92bcb3247c6c6663693a2e87cdca4a6e9e927d09892154db5a230d0cb99af687a16ab09ea92d136c9533d665788f29d764f596ff46c144770a9e89fa671d4453daaa6a4dc36a2242a9a4dccd274fc889a69524ea729a291273071b44db19ea6a42a9aa182a7442cff92a9213750c9443e4acadf6522567a64a6a24e85aca9ab257d8eab488a3a47585939119fa1ee7) (k 8 18 0x5357d095a6a747f84eb133326ea5c6d3f828bed94d32668b9fe8da4e9bc158588c355520b492aac281a90da6ccd2f1492a834cfab310da6a853b1b0a54ef132782cf4444ca4aafa9e9376153d0856361f79a68d4c445293b611439d10330e564163f4d86cd425cb39a89fd352710a49d3b3525e8dcf60aad1fe888ff4684f4aa8d6342170d5c52f4d53fa690b67a0e858290b4d442b1b05568bf4144d61aceb7a4169a9e9542fc7946b224359d5b6aa1f468a6cbf82a154b251056750ac68d34153a56824b3f42c1482a7e9d2b44e95b0317d63c6f7a4942e7338fa1a92a7a8d992b68a9ccd2fbcc169a274ad44c74beadaa498941d119ea9a8e95a4f56d534ad4767e2b4255261ee7))
(br 198
(br 168 (br 115 (k 5 11 0x18e899993352c4444a4e9892498a148ed344cd2b88ac2a6cfc4453a46a630f13123ea6b0972ad) (br 142 (k 5 10 0x5066ad2a748d132a682fd8e869573f428859393f2cd274e9332751b05) (k 8 15 0xdc9930f4fd5515685a667f8bb2fe1e64a3464a829fd34a0cf443d1e5048d5cab4b284bc3c855066a9289aa4bbd2fab0acaa9a4a7fa2487afaa5cc52a26335695854e82a71799a5645e264c6165564ebf125a092b8bc3d4b0d0cf224a550c9586a7a45d1a50485c355a434435965b9927f4e93d5745092a5396689a229d638a518e52cf56d5744c9b94454b0d21a5295398a0e31cffa6a148b88929531428b329d320ca86a24a58893544d314f50b4469a9d1255048ba173d536a6345fe8d09ea76a62a7312cc8986ab66624aad2948d3244955aaea7a46a3c93a7a85aaca6ada9e94a33d1aff266324af2acb71ba7447cff699654462647e170d29a9e94a284b34eb1e7e19e4bc344ad3444e1aa5192c49354c52fa690d4ca229d0cfa989786ab46da2e7fa361f05))) (k 7 17 0x86a556521694d55354948d044b5289d05355e54d9999988a3a20f711fe85cce4b050c94a93f92ab489a3ae71ce535114760a56a1a41d2b929255550539e7f4b09fc95354f49eaaac2d04c2de40897fa364b11828aaa55058684694264c95494a53d4d541569494753173c9c508952161aaa8954ea6a5349ac960a4c5cf0f))
(br 204
(br 174 (br 115 (k 4 8 0x19d88ac256cd54913256cc51d) (br 130 (br 78 (k 5 9 0x6261b1727f274753524e44a3a9fa14525669915b2acface92aa8a6b11) (br 66 (k 5 10 0xcf18f0711d89aae44d8e85cfc88a3a44a4a938d17fa1645d1144e0f3313318ea19f9128399f1b) (k 7 19 0xcea4a49942ab861c953588911a497427f2746cba51d65147bb8b237dc5916253b17f796164a6753221ea5c962246d11a4a348daca4ca9299c742ee2ca968d6264aa0a6a4c895476924d6226d0ba369320ae7fc949946a3a88a6a7524e187071dcaba768992a3a2852a7d))) (k 7 14 0x41c4a8db3f4cc26561aa85567e9999e8d46d0a525892bca144488d9487d552b0d042d2746d33a0afa64c752a87929476caad4d44fe965f92a19e8d5550a0ba9511ba5a6e5953587a84a5a6e87a349f91bc2b255b25))) (k 8 18 0x21426697c950aa4885989114c4a5d2c157d0856166259442db5856964a2aab4214b95857d1555a52b3b351554a95a12b0f1555054abf284c2acb051d482aca7d111c299edea34c2b7aad2a8551124d64a98a5465105569f499a3488a974a14fb2aaa9aadb3f6f427e819ed619aacab6ddd852cabbadac2a246591b5f96d82a9434e268da06cf2db3142c34695bd37a4499e1573398a160a6f446e4a24fbd4c5330544433e0a64a152a10541f7a9890544a155b1d056a1687cc49918e2b66b27446fa1a64fe0a2961eb0aaf356151186ada27ec934c99a0e9fc163a9d2da9f97d4fe6a4fd078ea62e7))
(br 210
(br 174 (br 115 (k 4 6 0x43d494c499a6a98c451d22e69a22959ff3f) (k 8 19 0x3531b43c95a6e8da1e2f32b23687af3314a6cac292944487a377d92c3492d545955586cf443d2aaaa753511b4e925504c94cc99c6d5b1d09d10b51e92bcaa2a6c34cecf49ea9264a9b1199979535119a8b6cce3a2f285cce4a2669bc961e4dc11a89537123e8ea0d52a34ccb4ecccc49899eb82c8a4a88ae26d26e92a667f2669da22b2ec4a4b928e8a0d25739ba4ac7149596829da2292c3ca0a3a9e8cb4ed3d4eea4c95e63705)) (br 115 (k 4 7 0x27a5f66a56a628eccd0f) (k 8 19 0x99b628523511087db636ad27445cad98df4296828894195a62296fa23687a07375044fcada0cac44e2e85a0b31b294141511c2c34958ff9ba62146ab236bf43d4a1ff2b47d31c289bcfd6716d5f6663fe6f0d2669dc4531829934d267550a0afd4a3129fb2ab6a928bccc625a95f62e9da9b314bc1a95aa6967434fe292ad189654ad0d591536668d2490d154b6d889d1f58f1b82aab3d0adbea226a69a9ea7e16355d6b87b3ab2ac29f852eee7fe4667a920657ae68fb3a6153156ac3795261b3509fa369a4aa7a26a95c3d332671b56823f89675615b69a9accd3f26663c6e1b252ca46c99a36851d60a2f30d40d9f4ccb92662aacb1b56899a7f054d53b1d)))
(br 174 (br 115 (k 5 9 0x4d5494c51147488a3ac2af2a4a632726a2c54998c3c8ea233f) (br 130 (k 8 19 0x24a93a6b1130aa1d4427596b2a3aa693d27f652bc95928cb1274fe4a8ed944ce7a42a9b3ba885f99eab996492daaaa142490a6d18e7529a9527e9ba1e8da3a9d2669bc368226687c9555089d2d5f99a4b3d88e242cee2534856755e50925474a193a86c9d3d4d5961474fee2bec959d2654d4353db2a764f74210a9dc94991651f4cb2364a89a769ad372227f254753d122af674a132c9e90aa6cef1224ecb2db3b0894e927c2e749da1a9511a3513a688da3a92a990da46a3a4ea1a852762550b43d0d99a3b4da0ea42fd0d1b68ba1a8d0cf40a1a859289298e9bc6c9290a42e9b338e91749492c9e6b7930a9fa0e5354729aa3c44b9936839965fc5c4286aa68da46d176552a46d136553b4199827683334fe7a21a30b6b36d3b51e831b28242863ccd3f265665fc5e6e1665fcdcabcfe3b49) (k 8 18 0x26e5dd6143d7e5954d44529a5c959529a4c99d53692b093346d2b49f12133132167fcc5171432b49d89b294952e2215f796a5894464a9526e5851194a4b5511b4ad3fa08baaa851aae99cfc7b1975b22294c955533d1a85252504416448d428c923664a969fa57414a845d1b5f90b41d1746da687df4234296997e87e4433c9741e1e8da669f820de56194b2411f1742ef24371243d3194a864a312a495e95caab450a52624b0a22a4b1295614c4d561b3d1925e543352664fccf9396752e36556265554142851cfd33125594959fa3699a6ac926a99df41733f2f71b4cd2a9ad055b1d226505134a834caba08f264a563a474ea5067a41cbccfd0f4f6aa44e6a9d))) (br 78 (br 115 (k 4 6 0x26a41e7a8eccc88cfd0f) (k 8 19 0x10389a4e8fea66b910a0ccc7f43e6b796256d10a5091abcaaa46d57a0b1385054cff4df12b8c5d136467a45c992b53542c47d1311be8a9a6b1f3fd0b26b13a69895559186822699ac6b8cd63e978bfb2335624db98a234d5548f8a798a237d29ac4aaac2c361e0892954d9998f3d14aad8b356efacaa9b112f2c2c363622ec2df49ea1a59a649aa0e59ab4854464e3245c59569ccc4cd92598dc4467a61589a6b1e7f0515f64898b26aa125a617d988a9de589a6ccd2719263cfe0a27fbd4c66b1d)) (br 66 (k 8 19 0x2834d24aa4a224cc7d13732d3346cbf92a22db1335b64a3eb44b69a96264a88cfe9b05322b291b4947d4c7124c6f2951ae6888f6497e294cf4fc8da0e68a7f4d5251182a344bd79b68a9a1f6d98a6e46d31a68b6ef585535311338d91eb7a6e5cc1c5f9428992ab46a53312f87a4b7982907179a9a6ecaae3052e55acecd49899e4494d322a4b13650cfa094335312b2b23554a8aba673f0f6b2d3489b3d1a322bf2ac22ebb5fa3428d0fd4a6e469a95faf279528b763cff26f794c444712a4d5423f134fd1ba6e4499933bca933527e98863cc5374fd4d43d1bc4b72a4d9452912ad99e44e7ea4a636d82c344688db248d5686497e48aae2fd8f3f07ba6b2a989133349e0b1d23ae7) (k 8 17 0x495350cf92955595354a8ea234fa550879a96467fbda6b5a03fc6d95555911ea4fbd9e94d4c46269a88b72a4a6aaaafabcef61a12263c6d274ce3a2674d25e8f92f51937ab867acccb30c7f3122a9244f51dc4a46364361e4351143e4fbd46c14595798d96d988b2c6d6d2e64a237052e67a217254f59d86843d334fe9b254f4262a6df4a18699335474aaad10b21cb75f8c2ea5895261e2224ac348d11b49e7a4ca2213d4d47a65a1e314469bbd8293343c879552560b0d11b43e1a2ea7a29b0f4fd274f47bbd92a9456a3a9391d31c5698f2743f7ae7))))))))))
(br 78
(br 180
(br 174 (k 8 19 0x21f294c446d0fa0864a8ead19361a4a22950f25c9074dd534ad0b44c255931b15a58a3327c298949f4a255193ac74625274465234d193250b1a68ca231341d278ed544cd4264a5694a1ea4894ab48598836e0ec924f198eb146994264a6e878ff42d2b217294758b4d25288a921431343c87ca69a0ad5063685aac2bd115256653a52d38eb54063c6d0730e82a59172553b42e669fa84578d294a16ab0b33ca9244b4daa2529fb56aa8cb4b3d1666d8ff41e66249124fe7a85864a92c54f61a87a22276a49aab332cc98ba3245c8d912b319659a368bcce3a4fc6aaccc543459a7e44d05194464f05112638c732d053562eaaa9251cff958448f7410b0dae7a49aab17227499392741e3a4dd498ca2231cd14ad550934f5558bc9d4947511a59074f5179f8225079598e4ba2e93d05554661ee7) (br 115 (k 5 7 0x2ea8ea7a88a5495a3a9ba7b49113b6a7e9ea92d1) (k 8 19 0x22ea9ab57549e637d15a42b1288ae38d06d9149556d045251122275ba96126698931a4ab60a2950523687a6e82aaf41c2c342168288db44453386d548791146c7fcdd0fba863ccc44d0486aa69fab4c94ed2f82d3452aaa25465dc41a55b0d5260b3d17d8897da48f2a083495b41032c148d34c461ab691128247d2e8793382c369aaab1499a4ea7a62c6a8209faccc750dc44ed42aba24953448b8be9231769d2469293052930742e7ab69114153d1e6aa10268a7634c6d0fa6b54869024a8922550d0cb47d2786967755c88da0e796a862976ad354349246a9968925e9ea7f49829051949523685b55564acc727e8da4e4458e8b89fa379595a54628aacfd274ad2b9920aaad25931d)))
(br 186
(br 168 (br 100 (k 6 13 0x29293cc425f0324f574452a4fd435554d4c527416ba255a31d26293a2e6b9425355ac293f4c63b352aa68b133d1496453121e93ab58d6766ab6935aeaaa2fb3550511a6a36c5) (k 8 18 0x1b96042851142d279ea9a98a1a57531032b0d430d82911195058e9ce8923a82aaaa0de4264654bd31829056290510a26687916c34c53f82a844c60ac5869059a84cb567a73d245053182a6a2861a505cf5923a9e9aa43481509ce62af24dcc5131be90f88a7e8dc156d5748284c60ac343cb732cd3509314fcb343d8b0d0ab6acf4e7a49a4315319aa0a284d1869ce10f62cd5314455503298b8d9aabb0518b0d474e7bc8c5414e7474bd91d63c6c73c9c869cf0fe48e70c54fe6ab69ce82a3a0b36995687cd4c586de77226b59314a51792966b0524e8798ad514a82cc4e74753dd48d5504e72951221ed13542af7982a1ec54c9e436c9885ba16439e55530e1b3323a8d9fca32b5a60db30e22a39277fc35425353114d49d854c66b0d2b555878950ba9ea3a4fb45ceb9)) (br 72 (k 7 14 0x4346ac453d0f24ca23352aa9a98a55ca403541e6b3342d8a56a7b19216838de4195682c7459b42c29127fa16354c54160e42e7f2705067ac750a1a62a0a8cc6c4d52944519a691283c3c8ca3a9ba7e83a1ee7) (br 60 (k 7 15 0x1311d495554222c946438b452a21464adc8a0855c962d3464eb1d2528ed353d20e8ba4f350a143d6194a6285881a4eabcdc5de2e839fe819871932453e6283c3e6aaab142acd343cc510743e6a188eea194843d42c8cd555476f24a50b46d11acb544fd378ca1a889414669a8e8464faa132499a2693a1ec59ac144651199a4e8ea7ae7) (k 8 17 0x8298b1939ca12048c9a48ca524cd1b8e8a186a0a88b248e98a9e9ce50ae450a32869198e9ce22e83c750d415921ce39d46b341d312b683a626d216739fc8b912939ce7fa16d0929464e7ad8e783a6333196a4a2254d1342eae20aa152511369ce2cf5732d7328549444e799cfc6489f96698ccd11156a38ea1a6a9cf0321aaa9aa88a0a73c3c339913562a1a739358e8c928519414e71938ba06739feb31ce8927a88aa694d6ca4a3294c1c8299288a3b4d9993547529142aaa32829cf3320a649cec79f865977133fce72535b22685e144d63a62a0b074fe4e5f4a1293054663623a9ea0a50c64b11a44d55a50b24b939c6381))))
(br 192
(br 168 (k 8 15 0x27e9d9b6cfaaf3526aaaa92349116a95a1a2349323cb55358eaac4dc8986aaa9e9554d5aaa1149264798b84cc5d1f9aa2214d30d72536b2a4cd5558690d1955a1e63ad32068fa9a8994b5551b27693a370722456cfd4d8e8cb27eb6aaac55355b296229eb244363ea4a6e8ea5e1923cab24c94b1723e979fe8bcd4cc92aaec451d15547f1256af30d9986a94a56ac264ab2324f24ccf5110f2a4c36361aa790c783a7e52b244fca59aa3aaea664f051aa889614fc4ac44ad4f5724f492c491f446b244a92e7) (k 8 19 0x4442163b8530b4d4f4324b18ea7b550d13cafa8c91764cd4226a12bec994a9222e95a85273266a1334d696536bec98e864c7589526aa27f3349c5994b839fe44d032b5619fcd55b8cb1426aab3cafa468abaa93d10349e6f35555422b27915a9922426ab322d432969b540d52662f491e5593250b9983262e3ccce1aa6979564c99aa22077446fa89a1733113999ff378c8a6cce3a2328eccca4a7a88cec4f6663f98e4f54d4751948cde36464284c99ac1d5b26a8898f3f93c144d66688a928ea3256d854fe4ee7))
(br 198
(br 168 (br 115 (k 6 12 0x16665976a1ccc8b9fe9fcac8898695cbc5754988ac256c4c25f335666a44c7c9fc749e8a5c4935474adbca932726b0f) (br 130 (k 8 19 0x3551109a6a94f6295a5750d0839358a56cd51dcca222946542a640ca8388a56e64cc95a814cee420eb0a9ec5194d52b533a91aa568a46a856934d5444854c9244353135cd330cd5ac996891a44f4619a66bc355d1aa9532d1215b0d4ce2499a3632832a0e3ba76aba658958511628956a90d5684351b4ca22c5254d52b6b23144cee4d52b45236c951954221a992ba4a9b6a1354ad34de4c2aba254818e895616628891f44c446269f0815690a9545c6bb1e6ac9) (k 7 13 0xa0b324c7724c44cc1ef2a4c3c44d11a988392f11536fac92f2ac97910f40cd38fd666aa493556622d512a68ab2a4cf4174855c91261535255555589598aaad05854d49aa2f31878674c35c95a888caa4cd4952829ad55a70d079505aa57d7d296a0b1428a633564935355a71d))) (k 8 16 0x6251d4d5312629ab2473912c2a7b194a44666a4651d62a7a2168daad0f6aa1a465354760a2573f43dcfc9282aaa0a738c934d0539e3a2828ec14e78c851444b11c4b95e55926462a3ac96866a94a639914d87a3264887cd54d2832746c9fa6b194460a2844ab267a44c82c1d2720b1b4463a315a54759555511255058684167a9aa9b594451d10f9aa3b790ab59a1e50ca5aa2f2aca33355851d4f5ce790952529aa3a85a22aaaac5094ed36aa1a6289aa235914288c660a4d5ce91))
(br 204
(br 174 (k 8 17 0x12910d5c96293c74ad0c90f28c99293e163a9526693a5210345e669ba4e89cfc68c1e3a98d54a0a1e4a52e598ad9884b91359a0f1909da5307818ad55e7e99b263ac51594a4b950893c5d2b40d922e69bddc852b489cfd618c86495a5097253c1d3187881b4c9fa2259c64ab0b0b14514fe06c922659ccd278ecd48789b344b341e5243c99988ab43c69ca489a1e94d642b5a687a666a34e3ad5050d544d224792650b998525423c93264cce1a564c99a810750d24929a93264cce223124291388ccd378ca3a22379564c94648942c505194753763a6b074fe4e4cd0749d1120e8bcd61f050ad8ff334de2e959fe1724493341526262e49f925594ad1d9a94947482cd6220da4b91295a7f338c91926b5b6848cab7852253f93888d6c9ac1e1ee7) (k 8 18 0xbed046490f88927285414cc83c3cb3ce89fb255a5e52f087c1d3147f3b59117a5a5f496acd415a42d0f6aa04878f231254194ad2ad0f4ccd4264c99ac9c0972cc95bbb2a4ccce920839334999c5e761bdad97359a0e491e4c943e6a93c46fb05282b088295687a64829616295b7921e288f250a22b913250d266a2273347c4cac335526ab0d5b41a218a92d525535a585866a586aab935499525a621a991e5795260a4d489a3ec541418f89aa9579aadb3f49c4ad463f98e55d7b31e7e93c1d931d33ac294adea5e82aaa2e6da41e3ac4859cd4d124ab2a4912e7))
(br 210
(br 168 (k 8 16 0x5353f61487a22a52b6bbadbb9099aa8ab1330f5292b891614466a2acb952de452d2486a2243512acaf23c90a22469a6847e1a879968927f495e444d655a189869352050d3ea6465a254a23693cf452e1e9fa673527b1164c146e66ebca1ea48b8df55d82aaac522214932a08f2bc89f9e40f32783a1f592fb499a941829314d69ad51aa9aaf2352a4cd4d5698a4b14a4994852fb35648c95260b1d2924494a1ab3526a8ea049523aac90ad11a24aae46892469225499993d5e489525599f8b9225494461ee7) (br 72 (k 7 14 0x4ed0b4ace70ceb2305466263550520a9bd6e2e416163160e4453f3fd0773ccc62a56ad9ce449fe858c583a9a223b120ac739e7f4b05b98ea135cd16aa7a8698a73c0c82a2673b42889294d6b6449194f505839734ed1139c89b1e7f27232a69123151939e0f0f) (k 8 16 0xc54351911a8e92a50a7a73ae45563a9aa0ac918a6aa0a739314a48cd2c9a9aa73c0ec61cf193248ca7b8926a9eca67e464754a4d58d91923ad51d48eb15351428793f64a830d4f45064e31e3687a6b0527ee7e49249a94147459b4daa62a7a869ce39d17584aaa3a98de4c927a88a9a98d64565aa86a6b2920a73912ada0f1999894c74d54353d39cb0a624c6b24c6f23550d476524763333a58889ab1739cff2528cd6c3160a8e89ad65ab074c64e554951d5354f4d5414e71378ea7a9a9aa829cf5721a829ce6a882b2529d8924629aa738d5414e7ab9b473a0a39eb2bc9058ca533320a9ba22356e6659cec79f88cc150d354829aa7f1414de0a869aa8eb1e3679)))
(br 216
(br 168 (k 8 17 0x13d475052ba2624ad357d5760a8895d55585254a52b4d19e830d4305294955561a8939c4f44a9970539d126908ba3e879e487b166a4beaa56935615558684ce9b3529b115745366698c34aea1b1b829058e8416fa87b8adacd55d6153f5b51d738ff4fd2b1aa86a0a73a7e87cd4829ab314745239c88a1e6293f575ce82cd51d4c48ea64d3791b52638522688af355869415f5558e8955c5853450f73ae487a7e0f683c3ca6ccd3f19d5858aa53224ce0aad9aa3626abeb2b4d5559d5b55d88a82277072ab31534a9a0a9a91f63935abcfc82a7ea695d98ccc82c6e3ac9) (k 8 18 0x46b550d4d4c526673a0a62c64a12043163269058d563a50a7a73ae443d5a4293352c9ab6e3a60d4b147851d5115561a82b249e862c750d555056491220a629cf172570d43d1b2834d474aac471244caaa671d4f42cc8999a370521ee78c8aa91a8ca1ec510f62c353d11ad5949244758a73a7a1ce82a9a9f8e75550588a1e39d0f95cd50d2368195673a0b1d4c6f24484d6968db52c1af31d11d628eaaac35056487b504c313f5546d99c753d107998abdc5614467f0526687b9e3220643e6ac530aca8eaaac353d2822ceaa8798ad5949e439e829ea3a20ca126a9b95599c753d0d39fa3688c149fa1ee78c873a2287cd473c748e9cf19436f23550d4d487b165291))
(br 168 (br 115 (k 7 19 0x149292890f2a516656c316393e0a1ceb7b3526aacdf5055b51d4092a4f51d68859a5f350ad6196669a5442b45723449204ba0f9d5f6f335204bcd75893486aa548eb45124f535a4cccaca933f2ba88aee83a922966b0f) (br 106 (k 8 18 0x14d4c42855740d112292a68cf488c74254a359c142255613f9bcf5314d542469554753d0a19ea628969859a7e63c6cae84bd664aa267a98cce0b490a5d255609a47a7e9aabb3753542c891a4748d59c89698950c78d898df488d76674982a1e6912f28d566994982a1e9aa6465531475858291a5048d41533790a15067a2ccc782a6b5910fa6ada4bd1f9a95d5b6228e82cd2aaac451d828504ff4ecd38da0a85cf50f47c4dd4d8fa1f35446b2142a09a33d415124d5554151d4f53279) (br 142 (k 7 18 0x1550bccd6668d95731d2746e0e554652151257d7352c62716b7d55359f8ad988af95f146f2b0a5426e448157587154652157352e9ac923ebea922ae48c0d3f1929fcce6a4cd31aab4c4c91227e9531d5d64a9305) (br 98 (k 7 15 0xad0adb1ca4ab2a155e0693cdc4451322ea381a7e20e52a9b7d54e66c90c329cad83b0a41e9a192beb534d352ad988a6ac288b25b952a930f26aa09496149510f56af2b0cd456cb341e67110c92966a639664d53298ab32746efa0d24c98ec4c3d414fcacc451ba6abb050855c95962549266979b84ca9531625498789946d4d57589564aed260b0d) (k 8 19 0x1179ba7a43cd395d043c912a110f2c2a6b4cf2248d20ffc8986d311f33a79c8c3d722677f43d57a099d535110c3a695b5929b8550a9335141447122656162511bc893e256d5e6935527a87a1a26693cf465a935d1870d4482cd0d44b0c2050d99a4e87b2cc70c331d959eea622575916553542a9a11481436b2bc84fd2f9ea1e86d249997663a7e49eba9a82ee6663abb49be899a1f49ca865b2a63cf75311099df62379534d211bbcd342268dd36f3113c89923e85a4f0d4fd0f2fa9f93f9ea1a9ad245f5279890f49e6a86a9b7927ab8a1a9ad655a0822677942d345d58431ef2cac44650c736d56578a75d96e1344159a64215ae4f54d65a254a15a4ca9b334bc63c6cabc9cb090a49d3f56899c7d3fa6cd48d88dd6efaae91f46e9a36d97110878ca53ab44931c994d527be8954d67a18f0fa6cc59305))))) (br 72 (k 7 15 0x754d41076392aab12ab72bd4241d4e68b549a9415f4a16aab45066a20c1e606509619fcd6320ad83cd61ec510f2cd8a3aaab0d112a6b12625274d62234863c6d1118e44a2317a49352dcbb35e32312491a4795847120e996289f22479264a6d65aa58c14bc8f249e3244a1e83a7ee7) (br 60 (k 8 19 0x564a74ad5781cdc898b751cc3819619fc65273242528c9b69a1726d9024ab0ca783a630f083de541655a1428614d32ae0689a4e8dacc890d346606a5a3707b088de148cb169a4654b2acc9656231d4f46397268af229aceac2c92850f628c92850fca8ea56488ab2c95e52aaac34b0a6aa6a3a8889ea1b9d21459a7f3553511ac89990793cd50d476f220f2733a42a23334d53f8cc140a199a06d34dd0f9aa3a0b34fcff89a3685a0b3d20b111a689a1f35536b20d32ad66bcd542ad674143cc509b845a0d5ca35998ea194b549ea3a11799a4f41ce9614fd118c8ad90ab0c9d1d4fd0f21e93c66f24ad0f465114feb2e7) (k 7 13 0x4dc82c1c8cacc8921b3123226b4b465418ea7a23ac5869376ac0cadb9c2e298b228cb166a262c55047586a0a73c3c868a30c951c758a464ab9a9aa36cb3829ce2ad19414c939d8f3f0b18298a142c7415296a9054a61f1b)))))))))))
(br 76 (k 7 16 0x14e558fe5dc149a8689029aa1abb2fc49acc5fa5d0782ab4750a6d060a9a99ea4a1407a2ab45355245d9e95a414194795fa1e5260a55055934a73460a8586a942949730e1a25ccf0bf328ead18e91a344cf40cc35683daecd32b4c33eb5440e1aaaa6a474d514999c348ec9c294b35261a4bd418ec6d7e4ed3522234ccd2f474a0a924347d536228ec6c598f68394b27828a6cd4a6a5693c361ec5) (br 60 (k 8 18 0x10521a9521a2e91a2dcc32ecfa1f50d4ab54354ba468956361aa517e8289a1ea82468fac51ce1f4e7255aa4948da268b95e44eae9dafd0f39d8a26a2ea82c2b544d315421a55f9570d2354b7910d6aaea82a6a62852aea68c34c521b3539c7398b1dbcee45298a829ce494e75655da086ac345d0c32edaa8298a7d0c53ea0a738bb5d9a8d541525234a59eea41ab1d4344ad65a221e65c94d5564e76286a9f50d508636b2d2c354b991033447d17e5dc34956a86ac358d4143d6957552a2444418ea188b544cf1a87a961a469a231b0da083471ad51ab75695552967a12f46e9a8d21ad55d5112960a12b46e1b4d1f58a738c52acd339e3b69) (br 172 (k 7 12 0x42c1419d42d05054961aa51f40856dc354aa127aae85bb4cb32ec46e829e94195b6d0b21ec386ab4575035087fa8495a1e7fa3e92d0505868fa4349556b545f6ba2a93d528a5868a687b05125a09428292b0d4282fcc32acff50c142fd4b0d468fa27b054357d20a2ee1a8d20a7d688bec352513f2961b0521a2d0f54121aa0a4a8d1114fe0a9a9f58a59) (br 68 (k 7 15 0x851a22fd058eb547d1a2e715d40c7d535aa2c9cea1095929059eafa6a9cea5105228e73552aad02e95aa11948dc167a0c72ee7eadb54b317e9ba1e82a944cd3d82ab61a738d539cad8ed2439d5abe8fa39cad8e905476939905fa842fcab2850ac6a949586888a670daa886aea3eb54a50f67a27a10b6517ea5356830d56852a4e4ac353d1f4d529210aa4ccd3d49e1aad829ce12a6aaea73ab63b69) (k 8 18 0x41467cf53523a87a6ac290d6948582ab48293d5550d4d542d539c4ccb4a7f3749e1a73a6a8eb146f63a9eb44254d50f6234ff59b1495a6ed18695a535851d42bda2ad3149518a56c36827382b5a2c28ea6a92b059e88692a73b1432cd52ccc58692aad8e88e8cb30cb3869ce32cb341e6aad23a73a6a42b444693d234ad435356aa8420b0d4753539d66414a139cf667b169210539e931d18582a3b41068d25aa344754690556a3b3d49712690ad82a3aaa8569865d9f4356a9ce0855689b050811964b90559c355a269cf690758695a25692929cea1348d539d55688e4be90d4694214d43d8b0d39c62a8273c76d3792942161a738b9ef4554fc8d2b69394a9fc353520b1d39d8a2ba8d194a5174855d4c54d44ba7e52c354259))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, false), (114, false), (108, false), (111, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1.main
