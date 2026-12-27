import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1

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
    ClosedState 113 238 (0xd0000000000000000000000000000, 0x4120524104000000000000000000000000) ∧
    ClosedState 113 238 (0x10020000000000000000000000000, 0x49607e4904000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 97
(br 137
(br 89 (br 99 (k 0 0 0x0) (k 5 15 0x37d47444ad0b525c9d0fdbe9c8ce2d4bd9288b2755a8c92b293046797eab1beb9)) (br 83 (k 4 6 0x223551024e9567d1ac54ed6274f71f) (br 95 (k 5 9 0x2ac4dcab3d9552fd344ed4b26e529b973231464a99258a4a6fc54569463295658936cf) (br 92 (k 5 8 0x2a44c8bd44d3444a8f5b14437a1e8fc8c4995a5595251b044e51b264c13289e26d7a97) (br 86 (k 6 11 0xa68f6919991ed9e09ecf40ca4305232f55740d4ca594b2b8b53052340cdc4494347e9a28d831b139466461ad1220c9b67a741326b1f59e1fd4b44982ab) (k 6 15 0xa92647716b1f50c9d252b128c649324e9acab1328789498f4d25d232656a5195637c99588afa1ea35ea6c4b99e25c5f45552609925e9f443c95549926095635a0c28c95549324e9826497a89))))))
(br 135 (br 83 (k 4 7 0x1724e9573b0a2cfd539dc7d7f0ab3d94767) (k 6 15 0x13b13a569126b2e48d846ef6ada191b22efeb9972a7a0c91825c5f61476a699f7b2464ba6267c5c5768b3f31e8628a63d0ee60a32147b14d2e1b99e6393343b3a6cab)) (br 138 (k 5 8 0x63c7cb59933751c9b2fc5566e8f8a92f4b15f967230a92f4b15f8bf2c66e26e3f1b) (br 126 (k 7 12 0xad2fc955b4a9a6290a5229d57332872f13a50d3194c8c568ad53d063b891aec4b52c6b5c91f23e6f99f434d8a5a67291cd5b296b95f83dced2953c5c5397247ccf4d94f4c51f99a471d0b12a460ab4b98f95b50c12f4318cde8bdbd3628647eb67b0a3a1a4b230615495a58cc57f1b) (br 140 (k 6 12 0x1064d97f4354ca717e5391733097d749bd5d3909d585532aeba9cccc9485d4eadb230a35fa3e97c6d5a29d9311) (br 141 (k 6 9 0x14b08d569724d9310feff4324aad95bb48c92a662bf4bc2744eab4898f91f41a8650d1f2b5362b4a32ac95061536ca26a52a909551b257f11) (k 8 15 0x9493aad08f91699ca49d56a0ca1d3c7712f8fae48f890a629ab7e8691a6c4a4b96f95a4a5612e64abf13b97a4aa72d64a5215ad2547d174d8ad5d8bf4dc5397f6b12f5994e5faac92a9e8fa2e6628b1f4c5174bc5593a9c8df4e68a9bcceb615645ccea627f1f4c42fccf31d363995f3715b59cbc16acf4bca2a734f47d669b92f53849ad4c92a57f33a59454dc26d521b47d6752a64859d5dc56bd5b290994e55a54a76471114e5f84ecdcb32fe464962f1d)))))))
(br 100
(br 93 (k 6 10 0x2372b14141cdca1a228dc7c770b57ea328d946b90b946e2ea0854c6d16a7a76bf10b4751f7e9825190b4652747e8623afd4651530656b322e28cc1446162168bbf4c12de56a7) (br 89 (k 7 12 0x1492663dab71111f3dab71926293a5a94a46ff11e7fa828fa531515b888adc46464ce3e8ad2c4cd5b88a334313950529305317fab24a62a8ccac23c4790d4b31e724f5234cc99a932d2ee63a832b30ecea8b29475fa4e51d3fd15608a7c9d1548c7eca51d88c2c23a8ca66721323dab74d1f57d26a91db51d888858b63da568f4ccc73fd8313) (k 6 15 0x116262a1c5d5b22e36bf1dd372d48f53ca714e3da564c97214e4cce51156c7b51a3645c4c3f5110f61acff23d8244a8d4e28c7b6399e2566399efd46d170b)))
(br 103
(br 137 (k 7 15 0xa314abf14660ab49d2842fc8fa59293da5651ad4c72c45896b0b18231c5686ec1928a9afcc73e93224aad1f48f3056aab03b5696242c7b2d51e1ec8f123111e55639a724d4a5aaa8ea4690a6a2b653114e4df4e90b16c7b56d4663acc37c99495625f98e9b) (br 133 (k 7 11 0x8f22e53cb547a8c8b0a1419162b49930656bb1024e894aec9d5694a5591e45d2b25729455622949563a6c8898e47946252fd4948f28aa993a9928d6a264a35891148c9929542495332d43b1624ca748f2ad5ab3) (br 89 (br 138 (k 4 6 0x50cf5194952924a4c8f72b) (br 149 (k 0 0 0x0) (k 5 15 0x2522c83d9466924479264a113a55ab4a5999771126615a52a74abad933a1977192c553))) (k 6 11 0x136a795a5fc5d151295f91e4ee6e17687ab4a52c458a52bf4dc8d3322e24b29569832b0479831595a667ea22ab))))
(br 99 (br 137 (k 6 10 0x14d454b315692a665ac6c22d17528b91cd12494b18a966a31665ac444a9124f9622554624d7e4184856a9328cb159956c1) (k 7 15 0x12b2b14260a0cbf05ad0d150a55aa4c838da6c1725eafca126c8f4debac08ff9c9378aa8c5b89320d3747e3622f1b4dea612631ab69bc6e9617e4fafe8fc6d114668623afd46cb71ee56bb1728aa327f8609471199976b3088a4b4316f2bd3fa1947374d9821263d9374322d1e2b652a7efd1ec8f4cc55b065612955dfea5a7e578a547bf45a9ed3316a50c44928fa4ad6a9996255a72c128d670b)) (br 96 (br 89 (k 8 15 0x55a832b2ed230999597691bfc1ccad89f21ed6ff29eb3a4a2d662ab999771115647977194f47fa56b0c54a9ade1325396a8f57c88a7cbf5589f2d66b2428aa469aa727b266ab4adfe4ad3924d4748cff5cc4c438f65e8872bce61eca29fa5aa4c4e6dea2c8d11478449322b44d22551aca732524f11455fe1328720ca9224791a4919fe4c9d4935c849a3d3357c4e65699bfd5623cab1336124a9fa678d4f8449fa4cab256c95630b) (br 93 (k 5 9 0x2acff47c4ad6747e2e7fa16b914539aa651953a58559f616a7090a154a5888bc6d434993ebf) (k 8 15 0x2d6363fe764ec7fa331b4e44faa666bf23657a3ca7099ded8f13d538d8ad3d87327295a3c7f9ed4e4b85ac6ca74f8634947d11f172d49d8f6ad91ea7518bf25ca76fc4c418f62651e5181bece39dad7f1f4a9a728f0d6204ff3e91ea31ec51a0d4f0b0499ad55216ad456568d8ee2b57911c4f94c9915ab51f6262253d134fd0fa5a9bead47915474fd3fc4666a9ca7b132f2b3aaa98cec55e27330d6444ff2949347c2d4e4947d37c5398f54cfb135057eab))) (k 6 11 0xada228ca2a455571b4ccfd1169d839a34a55d8bb23d268dc8c2d4a52ee228ca2aa1acc9d9293d91b4990623c9345831ded8f45c8b4d856a3d2956d6713))))))
  · exact (br 140
(br 130
(br 158
(br 86 (k 6 12 0xabb824ab7c51aaf0354d492822cc818b9174aaa61769d0c43d13a679b66a5a557a4c24606068da12425174093e599091852a28d0946ea6a4d14db) (br 132 (k 6 13 0x7126a40912575392688338a94d913aa114a5d1635289d9c9b4c9192508ba9ca4a751063a93e454b32756231ca35289f6c99295) (br 138 (k 6 12 0x29ea094e2cebac71b26a89f1d4b1ce52a272a6a849d364a536ae2aec0c364c752b6c5293e275761c4ea5343ca652b35) (br 108 (k 6 13 0x5a54d2d31f4dd230978d75d2465bc0d16539b650ca1142a1c8d6915ecf8bce46da06df22e6d969819bf450c92ed398b91729d63819b7272066da829a8c72c4c92edbf1b) (k 7 15 0x2464fa6f03324bb31cdf1768198f2712aae94a2ecdf4682c49b81a4e8d9a6a3206aee342ec7f28e066fa93571663d94ac74e8819662871a5da4e8d98e9d36ce4529aa0c7aec9d3b692ba5255d10245cdf29d2aa4abb0346c272952062eaec9d3b45)))))
(br 138
(br 109 (k 6 13 0xbac10c91769a992e4418c94e47b5049f20e9ab6a949a9d425592529b412a9f4e4ae9d5825c94a8d09cc8453916594698229c931d4af4c8b320d12cd) (br 129 (br 152 (k 4 7 0x9c9214d543ce943d6a7430686b693a8d) (br 156 (k 5 10 0x19cd50b4d1d57a194f8da463569a8d3169ba9eaa97da18a328b82a69aa9d) (br 145 (k 3 6 0x5354f5154b32555) (k 6 15 0x14b51cab8ce4396e5394da3d0cbb15750e6ab2a9a538a2aaf3559553b18d50eee228b6153543a386ad35575d94d64cdcbbaaea9afeb8941a39771b28253ca75066b1f147a0a6f21)))) (k 8 15 0xb35551348c29a9958cc9938ee5055d14e8e9b84eaed4e2bb555c453aba84aec97d1c3699ace94f425473963d4c31c655097229e53a7cc7528638ea5da84b12941c54a255635d368c2912269729f1b434d3e7722c4e686acb0ab327260a553a282539be4c9069531cba5b45896d4c94a4e81ae156d295420b253a6429d43392949d26a7c3694a2a93a4c8ba38b1d9b3524e8f8df29c3349d6396eabce4a79bf4718e4594eb59bebb09cde5874c9734de83630da5293ac99d9415754f29c5063eada9e8b14f459b426582579b29528e9c976c7a58bca6f392735518ebb2aa59b264721)))
(br 108
(br 102
(br 145 (k 5 8 0x40eaa20d42a1a2c6d2565d90653f3ac5b1ca2a2f1f) (br 166 (k 5 11 0x28440d274256d508e2429b45797e5ba240d5765b585157432c8a74252750a949d) (br 82 (br 180 (k 1 1 0x89) (br 187 (k 5 9 0x11eb9d4c8d20d272725896e55964369943295e89) (br 201 (k 3 5 0x1174846d36c21d42c7) (k 6 15 0x1948ddb429c7723c832dcab2c963850b23508b214832c9042acb24d2a61b45dc286a0b236ce54546d1a93a848929e525398ba13a1)))) (k 4 7 0x14e4f9565093a29c9d2dd135b))))
(br 78
(br 111 (k 4 6 0x2ac8327c48d564e49f58c0c5898317142c7) (br 83 (k 5 11 0xc7145575758195e84a4e670ce1e947391758185757c779394657b249f) (br 69 (br 91 (k 2 3 0x6527cc9) (br 88 (k 2 3 0x71254a1) (k 4 15 0x48e068ba564f906909a68d912b928ca1324c7))) (k 5 9 0x50ce5211060dd564a8ca6494309095559625b8952c54228ca18b9148f9422862e53))))
(br 70 (br 182 (k 4 6 0x12b176b1aaa95c849d98d459bf1b) (br 174 (k 6 15 0x4ac9cc5c95d054308b45c6b40e72a1c8c47a86adaf3372aa3591f2f063b04af9ca6f5737d4b2064ad1745095a3d55c98be162591ad172122e6f94f27) (k 7 14 0x51d239ca3e93c0c2831ba3a4e15f3940d4f2b0c148e72ba8c1a2c5c608da449555159e5e4c155647210c1164a52e45f2849caaa8ba0854e7293d06f22f2aace503a785d95e44a9493a854e15ea16fd3451542909825c98510258cad171645cc871b9d))) (br 174 (k 6 12 0x89184be916950f25f48b4a9745b9727505e6c24d44d6b50d62649276145e4b2a191e955b54a6d0649724ad0cba2b61ad34955951e294b12556d36a1555) (k 7 15 0x4d56b236baac74145cdf42460aea3890ab2a93211565acdf117414254212b1ee76be916c14a8a7284ab1be85649415c845a84c11424d95e60a54da14341424c1a8e192aac254f5ad41b786d205212890929d41c2945a19354a14253a54b96ad3452a4264881a9297a42c923e49ef32b51e9a5d)))))
(br 103
(k 8 14 0x4ea2d251256d87795aae52d2b46c53c8e4222d2529651a472193b046a8af1fd5a29b393c921354ad5d847c5c41a3e8b0b18b916a32bc518b6a74e95d15a4a9bc235463b89d4795f170ba4688f4ea2c4a8ea5693a2da9d830311a11348e731746c51d5b9ca47030f61573958cd5695753a24689ce416e7291c0c5693b3515a55b6d8211aa6ce4bb20cc9236ad90b7c8f91222d42176a1598811dcb320660c7d5a274bb47cb15055b5289d28dab09)
(br 143
(br 132 (k 7 13 0xc73542953e509925d8af2edab4d174818b32069089f295065097e89242a75788bb0f3b4bc81c9da626f2145c9bc0cb35dab4568ca5594d295232cd5e27cb3524812b4a15d92f63a7431d4d2c8586569da5f6926f7b55cc7a49495054d3694917fc2d04c6a834d2aea5d5642cd) (br 141 (k 6 11 0x8929b4528ac10d331d4d9090a5358224289304a536cc766a6424341a3947668cebbaae6f18266a4231c59a9acd2a6bbaae9398ec1a0a2c55cc7609215259b4f) (br 147 (k 5 7 0x2ccbb40c608591b59a90de469982908ba9b52166d04a094d6086d2072136c45acd9b6b) (k 7 15 0x15324cb31aaa68b1242a760a8a48490b024794ec14ec0c6095729d454e8cdabe9ba822db414c6d66aa9b034ee4258e96bb13a6092f55ca7a834d90b1c5355745953579666d98e55d631575368321141a69aaa1afe5054d58ed72b48c90cde06cd09da2ad222f35668a0d5d4f19ca7adcc7141aba969dc5e42d3))))
(br 93
(br 178
(k 6 13 0x85206b49a66fa369d0892e51abe9aaa6992215311ec6d2cd5a29d174ec845c9924ed7423eba2428da068924281ae51a103c2a42652bab94e8aaa6259c8469c5d2b40d5ac10a15257d5753b09)
(br 183
(br 163 (br 141 (k 3 5 0x12140d2b31695acca1) (br 111 (k 0 0 0x0) (br 129 (k 3 3 0x5fc6acad13) (k 4 15 0xb5afe97a9aa9c84c75756355d4552d3944cd3)))) (k 6 13 0x2cca2abac745cb18a721d1755d823349d63af72118e97a2e93917142c79da970934c63a2edf26aa4a82958aed152b4264f0316ecfa4e90aaf1b))
(br 188
(br 173 (k 7 15 0x1e4bf20c93528bf45d326053946d09508c1584abc9512cd0992c292a259b5d09b4d08966a9ad50c745d9a609be2c4793044d226428d1aa889753354d31a6692739328df4451750a742ae8b90aa69aa2e22c871bca71fe0627566ad) (k 6 9 0x12755d5d14d669a74b29b450ad81ce495939276ba4ae4aa0c6cdf059608d0b05123054a11ac1274d52babea970a4e55db4a6321))
(br 193 (k 5 11 0x304b331c4d5374e62eb5abb0334c2c4c92b642df1472dd1e6f98e50c6c63a6f09) (br 198 (br 173 (br 152 (k 2 2 0x22f21) (br 80 (k 2 2 0x40d09) (k 6 15 0x9f45d030b5ce55953535505478189aa830324da38b88d13ad54bd021a6995d53e2c49d2e58f552078b11a6688b9953a274d55c9172755ab3))) (k 5 11 0x48495a366fa0690a8a9cacc4ae361632b4e606c124a6aa5f4d27237e4331)) (br 203 (k 7 13 0x37d1b0b32859a4e9138511a9788d2949dc290355726c117359903aada54d1a619a5ca9a56e8481aba84a246393eb1172569126fa76aa13ecd2748d13e4e9b481478ad272849d445cca5c95a9d59863c25435b) (k 8 15 0xad5b493a728db350910a49d1b6688f514b3ae8aa966cd18264a62599b4aaa6259ab48d9089bb35172b612891215156911e5990950d6d9a2aa59b36ba1beb331c56cb25097e8b468aaa6250a2c6facd5ab10c19098e699315360640d279c9be8d835994a68da8f2cd312e4a11124786559942cd14ead2aa26d76b64851b37c3569a224a16695b5bda93949d1b37c5097222eb3284ca56d6f569d103b58d58ba4a8d91b6f895a9249ca781dad1b2732537c93c5c2859a2853a56c26b7a1)))))))
(k 8 14 0x29a5999b2719aa3242af1212754a9894259b1c27521578b3668a52cd8e29ab6aba6695d4119a992bd830329630606a1b7c34d6b2fd13295823c90a167395a5210df598bf9d2aa4ad74c1116a54e863a74af2068d8eac10c1338b2df46ada242a298430a72df27437c85554a590a4e68481dad13295bd5b4da40ebec5b055a484819e4938db6918e6156990a362b606a51734ee4ea293b4ae4224f6150e0666636b313b4ae425f55d938b38d92181b059ab1)))))))
(br 106
(br 139
(br 108 (k 7 15 0x6343c8a12fe8acd2569cb1a4ea34585455c75adeb3aca935c6ab46697e4e6422fd134866b7d185336725d8636f2ada3ead17e3cb366b752b684a7e989574e495c3d099adb4255494855a5b4a1a6250ab66b6511354c67d0d3148e720bb91ce696102a4ce68a272a150d319f8a59772333d5b23d9d2725dcc51f9093150e4f3d27a23ed2226a11b47767867a1ea3a867e22695dc46d2272198a3f2d) (br 103 (k 5 10 0x5995e56a8e5b0309cabe07210ad234af81a7496b264592d4849d81aec47e5a5f95a4e94709) (br 143 (k 5 10 0x26acd2c491cf54b1773909ec0ed6a5aa6ada632128a4eacb0926295a972d) (br 158 (k 7 12 0x69c84af14627da69d09d9093196b1c2753e56b3440d3a15e3da7531968b1669d41e4752b59a11a9f20cad4ea2456d234fc63a4aabacc8f909212f4cd2b4b99c98b2ce4e4ec2bd67931a6a5aab3f9692149e62bb2425fa5a485394e92137942a7) (k 7 15 0x92c8443cd62a95acd424bc8b5a732d5b5624852708f2359b2d5986691aa511b21c290f486b611c8f28ab6a5ab19f869890b4d7663a572d98866acd5b4c4eb47069ac4bf52e5a49492c9d2d66a128919aa5a4284a1e41a6a568951e4a111256aee8e9d0a14e90f1674766a12a7)))))
(br 132
(k 8 15 0x10b33d43216878a52c55e8a99e458af47d1533d3a1621dd1b5997b0b455461dd3721c4f91695abc528cd21d12b76c89bacd21164812f46722c4097ab75d8a6aaa96c7cd91769cc558e830b331c6d3289a8da26cb56206d456e29aac59a2cc9f18e599b53a4846d0d931e5abe8ba669954a5e85da74b314aad91e8a966cd2c46d13abd4490324b214bc6d28c5d0d949515b88d94566acd146bd2c94d2f4cd1665297b0b14ad94a9e428cbb4f81eca39aa46d947d2a2552b1b28acd58e1334d5a46695ea528c6c96285c8ccf9097abf26e9392154c2ee0663a9290d34a6d949098f552ef2d8f89bacd032af2131e162b54d4b5b2132b31769cc0cc72f62ad3)
(br 146
(br 138 (k 7 13 0xa10a9962bb4f41848946b3466a870a27e579468d2e4334b2a1cc8d3106a522444a64a1b8acc2cd324496252b32b88a99644550b1c668586a6588dacd59546878792c57663af427ca72c98e1768d34d663c8b31e54a5e9621b4bd2357321) (k 7 15 0x33c96a1642e1e699e44fcf34515b42c20c795996f1b5d8568f25eaec5d92b3d17aa6c2da64fc52962b321658a558f2125a878485791051a3c93261134c68b38da1e96a2459ab57634c30c6d0f2932d0ad368d24cc85622929aa42b10f24495abb9e92d25b2b0b159c8616cd))
(br 83
(br 80 (k 6 10 0x63c3c27d0f4e49d63c54a6a7a167472750b4f65a31cbd27e2a4d49f2552b87b34579469f8ce58a1e10252ce424c4b96a4f2b11a49c3d8e1cc8b1eccf4a9534ad4324d3ed9) (br 95 (k 6 12 0x14d4f4bd909214f4bd9ca5a93b1c296424495abb1795292d43d1291b349193e448c752d2743c87a2caf4a83892a44a2c9f56962d90af4d489639169097b15) (br 70 (br 138 (k 5 9 0x18ecd264af30ab30bb32a7a9891e8f85927d67210e22b912bd) (k 7 15 0x28aa3a828fa7a1d49ed2444af65acd18e518c72f4ce23e61334b223ec72cd3e104491948508b38b344d153669657656c84091b346b28d8e409641ed8e9fa92959c8c7057a8696b345d28cb28b116959582ca4226a9489205761fc61d9790a2c77568bb4fb642058e4f92a10a66a4c66a8c9d9097b0f)) (k 4 9 0x254771769f31d5b13f53e430b50c56cacbd))))
(br 76
(br 181 (k 7 15 0x23e9f17658a168fc84952969f8b11629eaec36b34a32768ebbaae3b8471725896d23194a193c0c2767a4488b27c43acc5fc8f93a47035d92d48616d3127819164a93e317474de7e95c3c50ca34853e5c8a9a7d760751e4da9e93b7113b2159890d1c43d5c775de0715) (br 188 (k 7 12 0x4acf46d2343ca729d11a4ec3ca6a0695a6a254f2b4a722070b87b3434c615699d615352b53a1ed694fd9aba8c718f3b1465f3367a18e5188327d173d2b49d14acdaac844dc8781881a6a90cdd762ed8e5194220d4a2349d31d6626ac74857f15) (br 195 (k 6 8 0x10f2431f242b6aab4733c27e433d2e2368b29aa43151a64ea1e2fd9a206875d88aaeccd2b93128450acc8126d8f4f) (br 202 (k 5 8 0x4856d534a6c54177753349f90a2b3d10e9ba1e669491fc59cdc59a56a495d762ecb32c58f4f) (k 8 14 0x6348923e4495a9d23eb12429c99ab6921aad1c4eb3c1a9351728fc849a32c54c6a4e31abb51c9f2b456a74cd90935176a393f218acf4166569dc36a1da64e87721d474dca3294bf6689f525032cd2b2062636f1fe8e8713e1ba6221d67375d8b12948fa62bb13a50acc96a7a8aee44493a8126d8f4f059c54876993a4dca3294bf66915206a3a1c2051e98967375d93128ca1294bf2cc8126d8e2b48fb35755b54d4f45c60663a7e9a8b35ce4298c5683bf0ad4e91213a66a471f588cd5b555a389d67865234ad242cd0e244a767a0d53d1962a2548f93a66820d35a3a1c59cdd7646d1f2858f0317663a6c5d8eecfa7ec4515354863e484cd5b490d568e4859e49c2944d5d99a4e95b219e8c740d3f485358a89d21c43aeccd19b772424a92381889275024db1e9fa3)))))
(br 69
(br 181
(k 7 15 0x17f2755c8720693a428795e66aaa27d764493b4712766a424e9a6579035dcf48196690826adad31e48d194da2dd0640c529632157c54242af81a2a4e881a1ea523c9d5db3ca196e33843b0e5bcc491d545b8ee8f16e6b9085d96f3948e0617eb719d8751e56d9)
(br 188 (k 6 12 0x1769d0615daaa4ec848d9414d642cd24219b2140e9f3d19a0da50ab49d9a8835d68a4ad03a69219e9354fd0f2632117703a7b6427ab12fdb25797687b3c2ec611e54a389124e9424c57b15) (br 195 (k 7 10 0x262556de4c55521eb6d92429ca8b4733c81a4e2ce433d14259b3a40d714867a98c5443d03a391b34d2140e7a1ac95a6a9fcc49598ea10ae5ba3db224c5ba3c591725ea84a9a3731206b38a9032ed9f4f) (br 202 (k 6 11 0x5554756ccf5956d0c76ca4e67d3490cf49fa0690c5424298d1db2366caad92140e7a2cd2140e2a16647a634718e47e5caa91e98add762ed9f4f) (br 209 (k 7 13 0x27b1b43d031235954756cb2358d32353f9888731d42d90d621cb751e6259aec5e98e9fa4259a07150a526c9d2dd76cf0a2b1d572aaa1e5cabe3436a63656c9215156d26290d9555a39216790349d219e8b324393263451d62b41) (br 216 (k 7 12 0xc6b3abeaeab692ba6b644eb3c66a72b6a8b4714790a4f3d19a4ea9acea629ec5448d356ca8a96898c85714fd359e9318a898d1c32adb1527f3d3389ea2b312848f4d8ad46c69906a9d1ca38ee59dde063649d2ed9f4f) (br 223 (k 7 15 0x1355b49dcb54d12d3356698adaa6aab472af8321e819316cd94909393369b5b25a90a073d11ea3a362c98e4f66217a455096715176cf2ae48539a396dad9214e6ca678cbab6d933e9a49d219e89ab348d5353d4862b41) (br 230 (k 6 11 0x43d0311e5f99e770a162d554c68e672be5f9a68727a295b22cd764d53f4862ac729631d0687915698cd5fadc4e98e65d6231eca29b6f6355bbba4e51535a389d6793549d219e9354f62b41) (k 8 15 0x2368798354e07475948d99a81cf443a72279764859a8196f1aca14c5472635b22b642693150e7a3285c93a4d26a90cf4655b48a1956d06c544e8b75db3c1dd7b4790eb891b48e62a19669f88dc85034ae8ebb866cacb35b8a5274952c53d4558e6118e5359d29b8d5d498db490ab75551440e9a98d95b22ab214e56d594a992745a38a6c849d67891c0d270ad59c867a30a32b1d034d42766b3d0b259c862b41)))))))))
(br 55
(br 181 (k 6 12 0x5ed714fd4920640d1333a9240e57471a6879dc8797695e5c4acee4ae8f771b295cdc4854b44d4315f1f48e062470359a7e4854b4fe9243e5741) (br 188 (k 6 11 0x2c4bd2848793e6394d2b65615abb81b648da1e1628db650b47e06cd0be2a8f23685f46836ab5354f6fa2b61e5e9414f53566c8440cc74854a5097b15) (br 195 (k 7 12 0x6d8aa170319aa31fd0f2364b60640d3f8a94787aec52d3e2b60643b642cd0343b4c284a3295b24c4b35d8a12ce2ac713731a929f8bb254ad28eaf81a5658d5b5253f40d2b0ad81cdd3e2369fa72cd515211a715598b12ec66a9b1522a90cf58f41) (br 202 (k 7 15 0x9e9318ad3c96b3246d2f42d1390ae2a492146e56595552b56d4f6834712f50d719ea2a4ae8e9fedcb7b1a9eab68a9494ad3f24c9591547d6da092e8fa718e46d2342e4231e57971665ea929593d4550b63ddc8aa42879494859a4f55f37) (br 209 (k 7 13 0x1c5212cc9f898d1d3e5f99e4d5494852b19e5d95f03a099c5da1e6c89f2fd9a40cb3485494ae825710a4550b518b3579dc8190a9099a6989cc0e826ca1c4ae8234cd9438ef9719a878bf6c9a60e3355252b40cb3a0ddc2c68e1625192b219e931285b24862a2ed65535154f682c7) (br 216 (k 7 12 0xad21e3fa06d92069590e33a6ebb2068aa1e96a3690b3443a8e33b4c8aa7a28555818a14c4cec70ad31db24291a2b68fcd59a554cd2364248495c7ccfa28cf47e9a2362a61447cb166b1abac8490c567b41) (br 223 (k 7 11 0x3c8fe42c0c8aa170f13e8186d5697ed9206a3903439034acae23cb34c66ebb0eea393f43b4c6ca8e35a625991550b1c40cc76c90a46a4213f2ccbb9ad1c90c7d9a18e9bb64cf47e9a4867a40cb331d354862b41) (k 8 15 0x206d910ed3262438792b89f3386743e8ebb22ac708da46b142c7f6690b878ad2e4bf6c87721da61acb30ea6691e67166a5a1c59cdd7627ab12548916252b64bb639144a9134fa6e0dab1254ad8183c8ff0326ebb10ebbb4d6619b21639372ec6721cc79f8bb162c795984428a4a7f4d515356c8b967459957aaab48fb1b4d908aa91ed926a6caab472431f6688daeaa5cd4a5aeb855241e56647aaa8fc867a26a90b3490a34b8a433d8ad04a1a06958d35988517e56b644f9665e95a5fb3459abcee05dc3e074722a294b34c515a3d04ae10ba7c0d2b4fcce09f50d2ba3d072e2cc774ac0cc4b34d664992b41438d92833d1395066ac2a7e90c54a3a82238d698966bb42d8e20627d0f4fd768f176b34c4a2a728aa1e9fd066fcd))))))))
(br 158 (k 5 10 0xc2b8248f1b035c52705caec9f2b566554b3a68b323d55ad8c791c8422a4315) (k 7 15 0x4a9129d242ad18d5684ad290ad9147366424aa3ecd1034fcc76c8d944881a72d9bc93a40c9d13b211a681ce63e3659f4d29a66b1a4e5218f8b367dd56d1032ccc7a693a0c78f99e6cd357d90d942c86cabccf4a8d92ed5a13b0331ca3b34d91669199ea6c850646c4aa34b62eccf87895484f214a58b1d7f451625c9851353b15)))))))))
(br 102
(br 143
(br 138
(k 7 14 0xb32aaa394e615a924495555476391b5ac5dc242ba9d7a20d376dd4c246aa14e284894c92abae15c114e84af67a5066e27abd28f8596c0c4f52f4e45bced370ce9b9bcabb5863ced4b40e9e29b0329b5334e824bd3924c49afcab53c849b8bb51d4e2ed392c29ed1e8228f534f69f35)
(br 154 (k 5 11 0x12328227a9f5dd4153eae2877953ec7032772122f2d0bfa9a7a0d44b4f4de2954d305331b) (br 150 (k 7 15 0x15514742af4755144bf2abaa8ad6afa5ea42585575f5394bc818a120cab6d97b6b147366d697e1c9cc5f0a1b7852f72640cdb45c81a36bdbba9445884a9f55638ca5e89d3649097b6b1bc990ad556425ec24aa97b4f52aeaa2d345245945e5616606909b645d0929d7ac106f2ac2ecc26395ea51d54e4ad55848615569e29b49616ea2074fa2a2eb3) (br 158 (br 145 (k 1 1 0x103) (br 166 (k 5 9 0x95484a3b1a6da73852774954ca9dd4ba94a5e94190aa755) (br 180 (k 3 6 0x6d225592f5492ab21) (br 187 (k 0 0 0x0) (k 7 15 0x4aa7256c8444539328e24a97a26539908db45c8da73212f726236849c57544539599552f495236912d6b7a92b6abeb1a948645d3906d9c49f2454a4aa73212889c97aa5554afc84be2129ca9475514db8505ea947525490d55bd684e24c95a89))))) (k 8 14 0x2ee85aa76b5045da730914fb1adea5aae506365054f90897d8d8d2b612366729512b654994bd4f506422c69f2ecad8489d9ca942ed638189559a726daa7751b693a420f255c0cd94e5212564aea681a4299bc891cac95a4f53176a3a57032b657d6660aae34e726369b21a0895aa6a4c6c9caaea6c8503a792340cc1485118bd1422ea0ca5614ae062a6cc97b795054993a421412671a58ca56cc9d6955cb59334b2829dc253927297a9e8492b54e82282896cc869b55)))))
(br 80
(br 138
(br 129 (k 7 14 0x5c4953654729684d35452826fa1214e9f43cdaaecaa5057754cd62c4bb6ca8f3529a9bcf4a3c6ca5a7ea193f4394d9b8a7424dfcf848a9c4715c6721ca5b1cd65348b50e8e8dcb455d7629d23230bcb7d7a4a895b5a8329) (br 154 (k 6 14 0xc7da8d56d2cc9528d3d09a9ed044aa7a268954f68218f415def28b16627d0f6390e5ceae50e8edf13917561534aeba90f2ed5ea713e55e73090791b53e4592a28e41a7e6e99) (k 8 15 0x199424872bc57a9c29d76488b107f246e375091bae1499109264b2af4f849cdca1c9d4728eb336cfc578bb2448359a2c27c9120d665fa546f91684a9643c821be8491dcd52cda0bb22e64b1254a5a2cb1a725dc242ecaea7a9af443c8ea5aa62c2adce54743c2bd1a93d54aa89a92a828494f530fe43947a99173254c9f2448327292a7f4743d2a424a70da20cfd7a122b360d235cd4305d266825d4af2654e176122eb3992d4f0a2aa4a9bcab43c53a9e4cd2c5d89549438a9c995f947b9a9753bd9832af131337356d4f112254af92859505aba788b2447f224af538bb27c834cd4ee2c7)))
(br 133
(k 7 13 0x1b244e146ca52a5256639856d862598a52cd2a37cda112df5ed14255be87a0684ae25ed544a8da5eaa6b8cf444a528488a31cdb379326f94537c89295095e8991ecb3b8cb452966425471132d9589ec2545166a6cb6a725)
(br 108
(br 150
(k 5 11 0x9f07920c8a45d0929f474a4b29aa944254b4d05952a6a511b68b93e9e9ec2358e8b8354fa7a89)
(br 162 (k 6 12 0x450c5494d4251945fa5422c76578de4d53d4dd2b81a3693a943d8a54fe2e6f8d42953d4594163c8c9c91b2eb3f2568bc8cb230a45d68624a523a49034e51b9a97c1bf27caaf20ea8246e6a89) (br 158 (k 5 10 0x6d1e48961445d0936913490ad1c54d81a362ee13350db9c95a655545597e528f695) (br 170 (k 6 13 0x29e37917995e4cca72a524f096b44fd392ca12a0d24a4dc431103538bcce516a09be55e133513914ea091684d354a95) (br 154 (br 148 (k 2 2 0x37d4f) (br 163 (k 4 7 0xdea9cfc44a9d4f45cdf) (br 173 (k 4 8 0x26f6355d4b54c56976a9cfc53ce51b) (k 7 15 0x37d8e28d53bb94faba2f6f09a0eada2952aa7083528f64993ebb0a9de67e2135322f69529534be9a45e47bf2f24e75a4e553899574de5fb512aa193f63aae8b838b1d3745ef3ab1be8484d5b495538a743aae55e2fa11be40d0943d4e4bd0eaba2e2a73f5a489536f397157258895192b8d03512d3e5e41aa9484c8d626e5379789ca9ea783)))) (k 5 8 0x5d97ea38a7505a54254b85179c295a4a579b6dd45589ca9c8b4254a5f8f695))))))
(br 148 (k 6 15 0x459123f9be53d1452d3496d5487a37252c42268a1254a9ea82a6941aa858c6e4b4908aa0aaa2a91b92eb4a6a4644888c5d4aaa91b92af427c7b6f9754462e4b69e17658c6d0f92cd43d94a95) (k 8 15 0x22f2743d3935d1445cd755035ced174ae4e87c948ba129ccd44e50f92887c96aa52d399a9545fab4495356390993c6c5e9254e4994f8a54193556841891a4a946d0b31f8e77124abd23696d1445d7b55237355d884cd5452553a0b3224fe1acbf45a7c96a269aaec45d0336c8aa48b3295034aa6a9153cf42ce4aa69261a8a7288935294145c59a2c4d6d224a6453499968994292d43e4a11aa519485a29450bb2d21f255e9034b5259aa9d122f4bb0bb9a97a8926a42a4a6d11296a949a1fc8b244672a6819534fe8a2f6aaa4a6abb9e87344c96846ce479928451943527385a28791766ab326a3290a4e64a510b322a7a2a8ca4293f929b44b7322f53d51535b4a241b68a495355153d0e672008b8cb5995150f1b4f24b555515351b6d2a55894526a4aacc235674d2253b47)))))
(br 89
(br 138
(br 85 (k 5 8 0x8d29495135ba8da4a9b6911091649581a6a90a0c5e8da0d51a4e92a9f) (br 105 (k 5 8 0x11643d1c4968e571dc37d2596a873728ab4a432713eb7) (k 8 15 0x2bc6d27c9115e7908953a12bb1224389196a862ed2624b61176b146cdc9c92223577230912c8154a59097a639b6819651a27c752452a4711b2eea6819379a85905c432c58d36d2131d1a5b08f1b4a524c892449db895340d2a18e58891184df22cb237c8b36e145d8db4893f2113e63a551a650a74a82be7e591b49ca5436a72bd176c717629d3f2114e3ba6edb469bc9b8aac246122ea625503638a3a7b5940d370c2b591681cb493b890937db6273095048b12adf9a89d22cdf24e4283)))
(br 133
(k 7 11 0xa2a7b4114d29b3da0c853907751e8263c6d2d1761bd3d5798e31cdb8d9536991b9c91b2bc7737258d5cc790c9496a7e28c7f2beae3b9395c495177254ae6ebb98f0925a4893a519215798e244371ccaf31cf22bd7581956a7)
(br 148
(k 7 10 0x24b2b2b4755d5352aa45d434ae8a14e952f67a29caac5cdf9ac0c2555a504df5769a56d43a2a6f2714aa2a6a44cdb50d3baa9171bcab56917524cb2d145a0a4a6f85d9272512a56cf52d4d77228b4137e071b)
(br 158
(br 83 (k 5 10 0x2923ca441949548ce444b1a234912258e84a6abb0f244a7c225764f9bc0f26540c81a5522ab) (br 93 (br 86 (k 1 1 0xaf) (k 6 15 0x4790cc704946a9a348a23a97a6f2c4369e4294de2945f63a6a7114a3a8d23c97a4ec242439b6255334e2e928792f49d848d41c4792f4b1a2846916c727cb152904439258b98e89)) (k 7 15 0x2954555547122b105899523391629f1164182e16a129a819195623c9d4244ca7f11a52a724f9044e922438b13f925348ca3789d29556ad0c2388913c90655a544f95a107252b562890c722c6631c8b25489c2a6e93)))
(br 88 (br 163 (k 7 15 0x1392b49c91b29539b691b4e5211a9124e430c846d2f4ca2ad5b4513b55d4396d540df46cc2488ca1b4aa5946896a36419a6590e4ae8a54a34ac6dc443ae2368aaacd74f21948d294791a8a5568791bc8d20d13251be37ca7cc85923a2f35) (k 5 11 0x14145c46d22529268b91256c9492d7449517939a684d5535)) (br 93 (br 183 (k 5 12 0x891849d12753d2b4e521a2a5a2264a8d11b4b4754695a6f1125798e4ea0c93a8ed3) (br 188 (k 5 10 0x1034251b0ad2964a45a128bb4c6f20c929258d84498e5286a2cc96428d) (br 193 (k 4 6 0x2358d2749da572d25a9ac0d09) (k 7 15 0x15b24a8d1e4c12b44b545237b546917699374191731ca7d594f23c46a9f4225f2d2c26382a1ad1535cba2424a8946894448e493a728da124be5a7514e51c8920d8e9aa129d060ac2a6a7265a2a6a2428d92832d148224a8d2f4752c95b8d)))) (k 5 9 0x24e5b5cd5f4dc43a6e57c0c4eaac6f0752c8de8d)))))))
(br 161
(br 133 (k 7 13 0x29d1b2120b3391b296a44b4a7e9f43eba24b5db8b1c2fca7639075312d4954563aeea3cac9ba82aaa2a8d8df29d096b55d5c65a9ea53032be57d6224ee629cde60a6e56906db0c72fe122e687a7c8316249aac4a9063ba8dbe43c87aa75f36d4ebd) (br 138 (k 7 14 0xbd14e8d126ab18155eb26669a53497d65232f6aa5355987a733f212539554e492d1d8e20d376da7f5328ea28a391653a5453af6522f58551e5a9ec0c4c93a37c9d53d414246a21385448b9a366ca7c912826c94f0f1ab12ec2a5ac6adaaf3927253d4d474a89f2450f51cb18a787d8453a8ea7adea9ad256d6955f5ac1a962cce49a20775534a6a7c3036f4cad2a6d1e7b35) (br 108 (k 7 15 0xaa86a9ea949d2bc1aac47112657a5416f034ac9536cc7848b148d166fa0c418af2b69a96c3c96a1e6527a45ca75793d58a342569a1b4ad9ec56a96122944f89da4abe7b53812bc2a54915d4ad4d69a6d6f8c74ae46ab02569b4163a6a246954ae125162ebf) (k 8 13 0x52cb434d3440d2721d394fa824eaa6c115a2b4af3d8bd31e46528ad1223a93e56a9413ec74a8e2569ec5ec8d4e2f4954d4992dcad0ea4895aa7448bd24e969bea749cf4aeaae6fa369c860d74cfa273992aaa49492a9441a265a1b4bd2aa52a6aa38ea7112d4264a4ca248b906819b6558832ae6aad9eac4958a2a7aa3dac44b7d17506062c6a3a5658c94a2d3c9294abaa7b418d94137c63927755a4a4a2e6f95b454f64e37caaaf53553e5b29))))
(br 71
(br 138 (br 129 (k 5 8 0x43c9baae117af5568e6717622e8e5388dc28ecaaa8f590df426e2d6b0a5553d5ea6b2d) (k 7 15 0x175254991b55514a269266f9168488236858a2d0929ea6bd1472dca71bf1a257721069f1dc8b2c8a72f45f9b28ba594d51ca5b1b418988322cbd9184594f4ba988b58c840cf39244a5a770f51d2a2944c9be539565ba545d96e4d132894f86997e571b4835e84c95637a55092f717350af2949f2c4bd29d1a126b129caf3c91328c33a4d562c4ab21d06db)) (br 108 (k 5 11 0x752748d214459944890a5953495084ab6ab4a95e6d11a5b9564aa9489) (k 8 15 0x790de49932afb04872bca5234ab0f2378ca4f9161e4ab1948d6088d52881a26499e48d44ac46d09f40d82305162f892b04992bc2bc7160cd4da45d0317c6d22e7e1124c93a9f2352fa684996e53af46d26a495356997e49a7eb6bb0a54257a578a511648c8d620ca8b2f49f5d84fa3479538551d41b5763aa3427c9d2bd76d32fd122946d4acf43d94a14a1d10ab0a9a590a760ac29e89d29d0a52af436e37250d32fd1692a2e53cd51225a9f40cdb45ca7a8ad8a2ebc94a92af4a2a7aa6a4a5291452964ca21e9394e5793ac11ec1847349a952b29)))
(br 170
(br 44
(br 138 (k 6 12 0x5e54f494834245c585ba95e234d34c9164acfcbd14b49ee228d279f90920ea6db14f365475365e48e8a5367e48d7d33b4d9cc8451d4f96a8a94a4303) (br 96 (k 4 7 0x2069f5dd532a689ac434ca344d3e8197abb) (br 163 (br 82 (k 5 15 0x2162d66c9632d90a7695e155b4fd354bd6127eadc9485a5253db2366434d) (k 4 7 0x495352c244cbb92cfc2ecbf2b4bd265134d)) (k 7 13 0x2548d214b7a695a8908d5be9a7b1795389c90a8d20d1684a94baa7ea6a129ac8c2fd4a34cbf4f95e5696b424df6c9231cd0943d0304a2895348d7ed9538bd4d4d958d6c53656189c2d365ea7a8a29b2b2f5579d86fa132d34d459f9032f52591c2c95a1645cdf49535ad9494ad0349e9a10b37e8a9ac0e4729))))
(br 35
(br 86 (k 5 11 0x8bcf4bb4a50b217775a4559a73f1164f9b6a52065db0481a2e2fcd94a51723) (br 50 (k 6 12 0x244246af304b1469566988b57d232107b5593e528511e4a55796e60a5494a8e6cd24609259192f42d4abd) (br 38 (k 5 8 0x22a4294b212f49ea8f350ab2dcf61ee7e265394962a5298295) (k 8 15 0x554d460a9a52d1c3a8bd52cf4529b63a97b0b0ead90b1154a59097b1504385a526c8a68a3212f4db40e2a0ea5ec2d154a42469a9cb654a09f63a9c3887248a949d13238aacb73d91527582950a5a3a7a2f6166c8bd8a84429e528a8c245526214c14e8614e4851a5b21d05f3a8a2a69825282ac84a58a89342d2936429cb79097a6da07151b2a53052a2910b36515638b7819b65e86da07151038ad1ca50c78a8f65297e5ec2c93a2b2914a5f87b6fb652a35))))
(br 17
(br 53 (br 95 (k 2 2 0x2f44d) (k 7 15 0x11721525352f44e8252948514a2a90b4d496424966a891a65d95631d0613d1736e1e4f8742a8ea5289d155352f512290df639b65e8db253494d45293abd448d46397a5393451e924956b9097a8986fc854922ebdbf860c84bda79946d91669ab436d038a91594947859276c83a9e48d2ad4e95)) (k 7 15 0x3189d5e92a8d1b62dd2a7906f4f8b74a97ad32ac22e952a87e2529542eba6c94c254bd698f2559343093237a2e4f8a65eafc5351240e2a1bd4a918dfbf8952de9e2f57e36c52a54bd26a0c5f109264df638c7624d927a2e2adb62acb74a8df2dd8945d7a7105893b4790a92162df14d174957a524bd427126c994264c14aa2e0ce6f45c994f9b6ad))
(br 8 (k 7 14 0x5589f0345cc736c52af4214a51bf4d21725908bb4a4d9a497a9aa2490a6a288b6699562911a2648d37d8e8b9b61be4ca346cd25350754f8c181b4cbf448df2fc9497f175e8d448d15295065f9a64d08d34c5590b48d06699ae421ac53d1c96ca4d9a49251ad7a651354854d4fca53053e1944fa0e06459b6ad) (br 26 (br 86 (k 6 12 0x5da162ec9f0321694aee2fa9a2ae7e1854a60a7c2ae4397f2140d2b858ab2fdb260a52950de4ca2edb) (k 8 15 0x294c12ecb737ca090b2c5154c8d945612455bec71771718252b6c4fcc16f94a8baf492858a7c418995fb1c4555e609770336e420db4197f21b893d4a4d95352f4966a28ebb4a4d9a48529bc58c5c9d13e4eb7d7a891625d98227da64f477454d95f84f6ae99424df495399a89d304620de5fa257a4d0f618ea7cfd212f45797a41956db40e2a5352f4ed2b4fd232ac1d55ea52fcbd8590349d15949234248aaac9ca9437a12bf6ca544890a4e8af27c6ca94c118e3f95e4faecb7909293669237d174957a65)) (br 74 (k 6 13 0x1215147f1eca524c890ad3d95e1e54a2b48d44b6491c2c878ea939124ed1c49e9a4d64729083558831d55e5e96f150f2469a69493ac1) (br 86 (k 4 6 0x10627c0c4197e8b17e55a7cdb) (br 50 (k 5 10 0x85245231829e93f51d2da699749d1748cc19c91342e4b21117949b3491124a50b1454a4a582bd) (k 7 15 0x36cc70df63917215246ca7b350b13a90a52af44f93a176991c4c1094a5214528aa42d3485c96422124cd35259aa244e9629e9b28a9151464f93a5b18e6d97b5f14a92a2a6fac34544874224aa4d444af54a112bd0c4ea24aa6a2453a4abd8a8a44e6425ea6a4d)))))))))
(br 53
(br 206
(k 6 11 0x85a94225776856948d4b3d1b29ea534d17758a7a91a5325242639b643e071505ed1585528c2c8529608a9d1595a68909b694b054d928db29685aa72140e2b79)
(br 215 (k 8 13 0x85d1c85b65292177513e568c785ab65da8e53cdf94d3434cadac68e4995385a53251562fdb249653352daad92231d035d94b8786dce50324481c3cbb2d8bb43c822dcbf3ac54c2a524a6ea29c46e425eaec9bc2c9ca42d917b29a28aca5345ae8485099d98e8da26bb2269da6f0b22e5eca64a43c558913c97ed928eb121e929be8dca66a2e29f1b69aa43632a65f9a646f566cb029dce49a98e6dc3c4dd8721cb74f97a63aecc2c0e2b79) (br 224 (k 8 15 0x1251224e8fe5687b4a9133d24c2267ab114a9aa4b2915a4a912505174266a295694d52996b644966ebb92563c2c87a722446d98f391b70f2ecb64e4823ac545ea2e4dcc745e6aba93561517aea9a9291b1834526a52d35259497526f4526f2585971255772b569534899e93927e44cd49add44fd692266b5d27256912b4cf5b21746d1d4bd1e48d294c6a8aa6c94496c6c6ae23a961605253661e304bd4ecd96067248a542fd326097a488ea3c8991b2c0a773917b253052a4e934c29046d98e81a42652c2a6a262b79) (br 188 (br 138 (k 7 11 0x10336c5597a6397e911d4559065f91b2fd61496c65851353525c68c1234bfbfa7c9da426393b52e6a31e066dc3c63a6a5e89f22cc790a06bb2a65e98e6da4218f1b9a8a56c8b1d04b1cd7022c7872de7739) (k 7 15 0x42c89274bb3652926e6c97629653752e65390323660a7f212f576485394de164e5b2574bd94d148b8a694aab12a269e46fa0cbf6c860a9a52a9cb9ac68e44453a9f4d37d1b94cd49d91b44d764994e44d3b4de161b71b94c942f51138939444ca295454d436a54614759ca8a92aea6510b69ab67e0d39fc94712b57f4485758e6da2eb897aa54d45f24e7b226eeb495361452dd5354969b3d)) (br 138 (k 5 10 0x5b55b2fc4f3918e9b97a81aeca5c3c90a6a20d8e6da065d96c2349d63a066d97a4117a819b675) (br 146 (k 5 9 0x4fd6f5dcc156d2328ebb95b54d8e9bc2c9d9478993da6982adaec45e1f29) (br 154 (k 5 8 0x28284a2ed91b2b115aa6a233d29e8bd1c45a2f29) (k 6 15 0x5595a9526f0b137adaed474a452571484bd17a711328893451d71a6932892b54a2acad26ebb98f0b275294acf4165616b5a15c5492f521305695346ca17855294d42d294f6eb2d))))))))
(k 8 15 0x13930ad94a49ca52a521640db294dd44fca55892b40d172b69f9832122e4fea6caa9b99106bd5d8a6cac95a9b394de16225774fcc2ade5fd35b25d54d254bd94d146c8c14fd7745c6cd349fa9b5929b29a2aeb5d2eea9903295735884f8d56d134ad5d8a5224a9a5f4d0f25190955cfdb229489534b146cdf94cd444ab6528ca569065388d34cad20d76224bd304a5536164fca5112859771b94c9463a4281897a4f59495374a4a9a074d1b65e9763ace48794e5da73352a8b1a6e89a9cbb40c5f84d2f6b294ac236cbd2ee725505ece54e878c240d7629c485297a9f26b6315e5e94f0f15e4faeee62bcc72fcbb2ae362ac9f29c952246da428d295b315))))))))
(br 138
(br 94
(br 83
(br 109 (k 4 7 0x324a3a6e9c95664b7cc7) (k 7 15 0x19c8b4248193d9aa42df2124eb1c2cc59a6ac29288b50aec9d92131e964866e2ecb6878dec1079325be589826384f9767910a8d2fcc9388c9614df09f43d82235be63a553d4948237cc730471268b1234954943248d818bfa998e572c90911a20aec9d05781a7edf13a3fb1d4250caaa7b4d5846497e468df31cc99e9052513492a842a615095e4df2426fd553d27a414944d1766388292a8457a1))
(br 111
(br 109 (k 5 13 0x24c790c721d3723d123f93749aacb901e48b424eb434ecae21a1642d2649d973fa8c3ba6eb3) (br 65 (br 144 (k 1 1 0x10b) (br 129 (k 4 8 0x9ed1d7719cc721c43a8d37) (br 184 (k 2 3 0x97c8d0b) (k 6 15 0x4d4ad89d19c87a380f2754f9574719c8628d0f2b93719c87358b32ad1249d0c9ac8c50e5e9ec2c5553524e86ada46c7)))) (k 8 15 0xd3192aaa1f4358ca3c2d1b2ae4f66f0311ab8942c7060a553d3c9a60ea2f9549d1e54335166518ce69c8444d5927f2fa689f4c4b1429614e487035aecbd135670a30b134bf3a4fd5d13a50c4d9f143a68919aa7f2f2c21aa9b59268d897648992710e2b8a062ee24649734d27ec2ae3399e84dec650e8e23e1e224932c4822690f5cd75719289311242cc5792ce426d06d43aee51cce9b8c951c9eab2a39b67e2ad0f639374fc8531c59256e21638329b135653d9a8b1256425651b44d3d3069ea268d90fa78a3ac53d9bc0c3067669a0685c84afa10bb21d3a4992a48d4624566558274da875dcab9dc51af7274dc670ee339067e28c49a849caad0f6395719d774dcc781869a8cb9254ab2ce438b)))
(br 132 (k 6 12 0x8524442922c112293aecc718e1d4b16986db258295042d753e27d8e4e982166835da2454cc927d396993a4884fcdcb75d8a9ce58e4e66a24a9caee7ea1) (br 146 (k 7 13 0x14346d06c587749d3d2e4db5d0a39b6f6a2d4d21286bc94a4e50f508891ac5942b1c4850636a442e4f21e562429424aa4e63a8c23cb12ccda23c824184120c911bc5331c36cfcb21164893f532dc9fb1d42bb14a27d0a48953484db09f3a962414a83a9928795c4f9624136d12c1) (k 8 15 0xa14f84f8eb3d0ea4d368b71fca5c850341b4c36b6ec590651d2750aecc1182db0a188e35a624d0af550834bce33d10695698418832468e87d0ca1d54b0cc58e15cdb6095508338cf5775d1224e84e8eed314ac7305123048334cc74a9437912d46e8eaba6e0de85104490714e54d9e9b58e1168da5a9fb1d220714e4b127d0646b1d3a234a110a21cc7368854184690a7131c51e06a12b9bd762c4a6a2c5b8de8310637e2c4bd21a68de24ac225e8b0de64d367a1a9b537698950d44d31c5912140cde5718e2428198e6f2be2d834f)))))
(br 78
(br 144 (k 6 12 0x81abcc734d4f2cc2cc912c6b22a9462ed920f4bb27c93698bb41a2c6396e578aaa6b6d5f4aed36b249a646397628caf255921a14c499a59368fb2582a7) (br 129 (br 74 (k 5 10 0x22d0920c8f14e84916a132419c8731dbe5f56d9cb1242916b9192c1) (k 8 15 0x162ac9924491321d5928d3d2c70a3049a22d095089ccf46fdb57212db8a84b9cc9144e67ae69395973a426da96889b24a1a5b3925b0f2ef5a2654dea8aca269e962df42444a678222d2d564c9224a1b89b44c916848a737c8b508878ea69882df0f255c248b1be84a856260887a8e2490a60a72df265733504ca5a719eaaab688222d09264090f2849b562268892ac9934d826488b2c6aaa0c46c3c87976d30856f9e451b25735d)) (k 8 15 0x172df29cc10d33297234cbb37d09368df3050929d2a0f24191b4c4835cb7d0929e6a12ab1294a7b8871254b90b96f956609a735ae8994245d8fea7a9a7c698d32866a8b05d8a16fac51f4270a1b7322bcc14a86f8624aac4a1b884aac509ae820d479b8ee53b7c9b94ebb16ec3b4cc19aacc2a6abab6a1cfe72a3941879474e50f554555395f68253a1353c28509a73f4a93f14ea1296e22e45c9628490e5ba84a71be53a12ab29ea0b4e6a0ce46a9441134c12aa4cae4952124c8bb43c22afb5548d72830954f94356d0b87b4ebac7)))
(br 70
(br 74 (k 8 15 0xab19c6d853ac499132b928606af1034855e2ccfe2bc3699c309d50f5889926d9240c9f50b7ca9aba36e7e22e0628d3f14643b6c51c0cea0bf4c9725324281d5c874f8679124f8fe3591ea30feb3295922aeb6a9b211bf03131a3a6e93b6e1ec114137c3ba8e8b29e4243c5595e51b7c6f2ba3b90e8b192a76d82466750e724e4713aa1e41a2c589364f946c1182b92aca781b6429cc256d615b453d95620d73f40d4222cdf29caf6c8a1304af116929be6d1394ed29a194f98942a2a3f473383091f60a7e305251867229d5e67aa8c12e587183795744537ca726424d73252853e2c4992850628d035e489906819478b27eaea066d2861ec7) (k 7 13 0x28292b1c5195e1bd9913943f5b25639b4116871bc9f369262449ce658e57acc4f6829294edb282504db030cab4966554655b53da7859abc91166bca4697b1cbb53855d8e608c1a6995cd17649acca69673da09555e4b317ebb43c8f28caf11ebcb064b21175134db2bd4e1644d4584fa1ec709359aecb93064a22d259e82ca2d4f49459a0729b69412ccdb495075d))
(br 66
(br 150 (k 5 10 0x5745d1058e819b65920657525639b77118e6da066d29e4c8c753a1335) (k 8 15 0x2aab689a20c0cdb0b248b1c50c6b23d315899260a5436cc7333032c85ccd91aeaa47a3e4d90891a4b43ae84c94e849356d9a81754e579a6c1156608fe5bb2464ae428a852a0db4951f5d0bb44c84b6cd4b9172951681649b4347c26d54a12e4508a72bc6b609925ca547b4d0d36485b9fd4237c8b284b96c92627c83589354844cdb5255285ad3f5897264d0c5923c5cb6264cc4639761356d494b238a96ba6d))
(br 58 (k 7 13 0x1c4592cc6092220ca3304bf325b29505ca2c61266da2ccdb9289a508ae94292a12af142285275996264b7c575321a84cac4a1324ba576ea92b4c10858d735d1aa72d94a9b42e4da6d8bb34e6a0f248c0c9a9355c96264b7c2ce7e81a6ad34acf4598ba6da0626834cb250acd0336cda1674f264a74266b2d) (br 54 (k 8 15 0x5b966931fccf0b721c993f9250d4994490f67ae44e44e4d2a0aba350e572d90579b290df53e5f6722fd224950620cba5d66a26a54cb789b5ab5a7f43106b32c331ae9254e48f9669f20edab1089699226f881942911fc8b6cb24579a66384590ec72444fa1ed3125184b238a8d6209127d0f5fb1c42d8eab2cd261665589957c0c156db57c259e2bcb70b74f86f63a06908c34f5e45cd74284ba4f59da6abb4113e64c25b227cc724231cb7a7af28b092a68e35d29a2cc71aed0440cb79698e4997e990a16392d574c724d6690c9576a5) (br 150 (k 6 12 0x44b1cdb40c122bb28caf1756649509638c76d8a742607711555b53d8188926491638bb2bcd331c411c4b9599b75d0ca5845dd3d4ee694f4c89f4e5cd848b0a2471266ba576db35) (br 46 (k 8 15 0xc72cc6c98281966590364af81967639e9715a54da3a1f3514e4c88226a4a38a9b2103da44d9b88715364251d715350f9adf41a48342562509636c8df2fcd9285220db4952284aacb72ccd3648d921229d22a1264c90a728cb36492287b069a950a536487b046c8c2c9a6db41e46124606849a60de916398236cc75b53d6c864a2452224821649a2cc48b1ce20c741ac45917162d5758c3c419b62d8de5f9466fa44b18a1ac54d87943a3b640f483425622ca64c90a72cd9248b052b5d) (br 50 (k 6 10 0x18e6d89ceb606b89b2951b2228c73654b2114a6ccd4534d95b66a0c7b7d34935e4699831f23e42324a12653518e31c57a454a5c9921e4d3132c960d352a4d) (br 38 (br 174 (k 5 10 0x4c9c495494208a5304bb43cc9bcb3a4fcdb40d1e43cc940e874d) (k 8 15 0x36454d8e21ebf304836da0659272928b8b32b4d548f1171fa6c8429d0917184b669b3517140cb21b34d9ae7442489187321c5412664213e6cd366b7d0a9df5719c8c9c486a9a8a13264a2448313757992c584ca3caf284833f1466c98ea18c950e7e8f883a98a5326e2db16e44edea1ab3030b8a644c90793aa8c93654b4796b8fc8437d09509325ccd69a950b2225b2608a5364c9090a06792fcd33248960881b04b920cc25bca722c61424bf6cd352b6d)) (k 5 11 0x2426c9e44c95d50d2192a249aa844197e288f252883588c7425424e5b24899295)))))))))))
(br 146
(br 94 (k 8 15 0x44cd628d1e4b6aaa1b049daa689893b4d0f37c8e3052b3f24e8d89ba446d6facc2c48dd4d82978c1c29212c5134be7e4852f52a9a21e84d64aa94a2956656c852fad9594bca55351313b46d822ce9b214e490a2ecfa5eacd6ecabb27296a4287844caea4abf4760a12a70ea588c1878bf18edb8d8c15348f554b39084beae9bb4c87a56508e69cb1cbb848c743cbb53896a8abcd345594e88b0452672a2a37236fc2c575be1e4a3294bb31e5a162d328c9fa9adf31e4228b1b49c63c8463cb5222eda9324a9acaafa7f390c45d93f9c9e44495a6d84cf42cd438d8599831ba28c15761f29) (br 74 (k 7 13 0x18e60a945764243cd39c965224aad361207baac84db2cd5b0b1214e4da63a126091ab681fcbf69d1d0f4242ce8edf56ac4639214256231d4e2c4a756cf4226df244a35690f0a321c9b6491a5fab582cf15b29) (br 70 (k 7 13 0x484bf1770f0b345d76a3142488910b242c8442eba90ab679588bb17691a9c2ce4287c2cc22f259c85122452d12259c867a94b1c58972c1051535be9686791259b7e4237d0a11642c8446e42b35d9234a424e8b27d55909b66b17685a52b350d82ad) (br 66 (k 5 8 0x304ad1432855ab10da554592855a47aec23e4228cdf6d8bac3d1b4858f0b0aad155d568bb29) (br 58 (k 5 11 0x1672d25b0f27a51c2484a5ad30b236b045d9a610ba1c3cdf194c92ccd360867a16b327e12ad) (k 8 15 0x4246f6ab2115d48833f16bc8f48f9081e9940f5768984cf434cc2268c753926091639a70b448b315590a1248a244d2aa50967655d8bb3059e2446115e7930490d94cf58844c24d3316e08825c91f211367b2d121878c79690b4f6122430b4a5a65d1a637d6633c44af259b7c85b4c358b259aee421275dacc8b27e1219e49a165da52811a636e8627cd68908190a2e912cd82ad16690841927bc964a3d0cb32e4a1588a334ca1498d32730924e7a34d5b0832cde421da65798e5cacc9e962a15d9093059e304df242598b369c2c5e6428495f3d1216fa1250d1760b3c35a5634cc159859a2f2d50aed5a6d))))))
(br 150
(br 82
(k 8 14 0x2ec5d9a6891773d1125ca74a7ca4224bb45d748f869ce4bbc467a40e5317036cf30363a424be1e1e4c94e897c845960a9c4493a4e45d2267b0913a609652249d4f6130b2ba33a4e3b8609b28d2850e1951f61d6e2ed0f19ec10b7459b6d916ea38de9bb4e9e0a15d98288c0c2fd6249a5240e3ed313767a5295c3c4ec7736d134ae6250a3ed98b858c7c4f8eed91626cc2c6995e5d9b33d84857c0c57c3d090a5a1e8b49c90abd1a37956d92ed4e4250f154bb1b48b24437a8e5f92685b4d32ad)
(br 78
(br 86 (br 80 (k 4 8 0x1bf032cc6f90e8b17d536923a90242a6b09) (br 100 (k 4 7 0x22d1727c8b9d48515590d142164365) (k 7 15 0x81e4d111326fa934516e8b9326fcd485047599827513e45881525214c57d5368a1be45576ca2cccf47e6a14635a5e389624cacc1b8c65dcc4ea42a0c3aa6a429164d4856994445cdf699942c6065144ccad114f966ab))) (k 7 15 0x5bc0cb2a52d30ca8fb044c50a3aade2cc754fe529e93f4ad49a2acadf4d44467a40cdfaa9555bd29428dfb2a6b4f0df59a624a4b9429553a9851161aa633db2a6b5d2b25ad395890390a960cb5522275263459ea525ae3f170f24d5122ccc132931224b352542a71129ea6b09))
(br 70 (k 7 13 0x912bcdf16590898a3f215268ad9292c1058b04d9908c13652ba49944594f098d948a18aab5d609d445d82286c16fa142cc48a4242aaa87d3d7623e94d3d5d6094f638122b35d982638c744c0d2143e2e182a1d1475554551e458a9a94a15be2154ebd) (br 66 (k 7 13 0x791aca329eae9398b9876f9432097245d3f32ac4554db3c8ca5597ea70ab60a4e8da12698a745d8f1f143113554c5be0d56d556ba84c2c81a9e9aa2eae9439f8df29d171955d60ca44097a43a5e0ab60d5543284b2976aacc53f5894e3053f50ca19490946cbb34e3e1314fd45a38eeab94edf42616ad) (br 58 (k 7 14 0x13d124b1053a1684acd4645850ce5115d9e4911425c9b444561488f2849be890f28d8796fcc44891253889245922c489074413c8cac10cf9e88985a3e24885c0cba9169ac244fe1658916df1035088b4197ebb23e4997685a7ed3368bf3258226ca10935191660b6c9f912c8a7db2ad) (br 54 (k 7 14 0x485710a5c5d3f36f3208b475f50b2ec8bc7c6face4247d0b5f69208abee8490cf48bd946a14d59c8485a7b4932d1450a7a27d654c53da2931614a1a633d22e849956227b4513f2ed5a38b62c2ac232ac4aa40cd331d175ac515a64898f091563e37c6f9955d85af458a3e2ecd947d5b35) (k 8 15 0x34caf2448fa7b0914f37db622642d912259a1250d552cd6933cc127f7da48df30502264912aaac91459d36434508fa1689608b14885d92289304f22aa794a54d11f4f6ab312a86abd098cf68a1a8d91a6579b248c84bd1312ce425ed155b652122a8d32bc50e1e558df69b041a99e50912d94242ad4e4c9be849555b3509222caf34cc210650aec2bd66d3489b22acd3608106895d8afb1641aee9fa258e79058966d329cab4482f8829f22cf25691f4a50b40b057a65)))))))
(br 158 (br 132 (k 6 10 0x42ca72ed42a528b3f29a51672b30d24092234cdaa694aad0df34e721a95a648a752a5427cbb0846d6369a2ecdf2fe9a9b55a89) (k 8 15 0xeab329c5f2950b31c9113f0f33929e06bb1039cb4c4fcdb40d5daab0a2ceca224b3a2b7c1769140ca3459454d5bf1b2228d8756f88b98f0329f1b2ba48a8adf9c9b42ab395a49ca96a6d94576729fd15356f95d247395344e54b536ca5253fa2a6adf698a1234a32224c4b34fd239cc5cb2a8a9ab7c1c4ea2496e24683235175d2baa78190315d4fd49a2a6adf8da74162d347d1b458aaa6a52a2c4595b795757622d8e23e9f91f9cad6d31392b5a6bb272c78b89cb1cc92b4bb539554d5450b142e8a9a9b5bf21)) (br 143 (k 4 6 0x4846da5f392066f0bb81a9d1b) (br 148 (k 5 7 0xdf29d3a162792ad8303222a694a594b160c3c5f9bf1b) (k 7 15 0x20687d3c81c5c304f226a62aa95b9fb7c9c93a908b36f857575454fd212ca58a5f0f2ad5f52582a70f269ab650856cf287942df0a16f94cadc5c8b42562236b0a7225ac521e894f29c1aa235b9790929ea6052df2b71753c97ac3792b75d426cabb))))))))))
(br 137
(br 130
(br 138
(br 109 (k 5 8 0x639126c9be64cf463992505826fcc427d0fa092dae8c727532b9) (br 154 (k 6 11 0xaccb54d3644e6f68798e6cb3427672b4a824b426d7495176639f6c2b96146cab36d2d26c8df4f961535773d2c2a1a825658d4f5712edbf31) (k 8 15 0xa7bdaed6f07f4c53d28e6e3bacedf46c37c9ca8e87e2da129a9ea652a4c56d255ad09f4acf4da254a159cb95484acc496ae45493a3292a5ccf70a12b615b4c6cc42a66232972bb43d55bd92d5654d2a731554c5cf6e2c705ccbd234b58f5d25e9692d9c8da468a34a897a6e96ce4225524a9429f14eaeaee7a5752d12a54cf57214116572509513252b2f2bab8aa3374e6aa176c75a50f2e6b0a7b6b2fac6a7ab6de455e7a96d0443d625998264b7e6303)))
(br 135
(br 108 (k 5 7 0x24648e92954d52d19e2f266d2646a12baa7a821429d9aa5ab9) (k 7 15 0x2a2123a899ab4d253154ac498982143515a53130562c7141988c14c5620a7a3cc6de4c65b031259aaba27c810ec8b5768e25b31494b9638a0d1c8b29d5d5bd2d81aec54662169a3a773163d952b36c5697660a5652d414ad5d4b4df8191b4adb6cf))
(br 129 (k 8 15 0x47c67966a695d5451114d5d99e64b3e51a572d44d2466a729693a4e5628f9615559e33db2a112b1f5695768219e9d1f66a11a5998347594cf9ca5ab925a8da56b28cd274aab053955e8e07fa4cb466d84c18fab43e9726a8a7568bb534a733e7212aa9a88cfae86ada46d2b4b494ea50a91c4ad2e5678533e5a0fe63946b30ab518fecf5353a33c2654b696ccf42353d29a4caea9d0ab4e91ac1a88b9296ad14e5d99ec1546d213aa6d1c34e2e6f8df3f91753cf456aa255e7abb0fecf9c84e5625854d5dd4463a9695a873d1179bc7e5b31) (br 141 (k 7 13 0x54e4abb5245d8bb599a6448892b4b166856c94bb60d1c225515dad36517656a742ed524e9b65a4b3639492b59a36d3524ac760c7c95a9a9a9875981f53a4b63e50a942d8de55acd8e16f59a9b494d5a631dbf3d1125592abb8891c6d227aa55c982d910e60976364c1a396ecf) (br 111 (br 108 (k 5 8 0x91a858ebb18e33d2f27b235089199c75324cf4a98339) (br 158 (br 165 (k 4 5 0x2aeb4c5c91a9a98b1d35) (br 168 (k 4 6 0x14932452546c6aae2a49518452a758f39) (k 6 15 0x137159c68c6d4d439cadec0c5c1524ece6a6c736c9cade63d24a4b1a639b76312da4a2f691398b9b6a4d5d35075255251c6735d))) (k 6 12 0x1a162e72afc942849d2544ec8e73494c498d544b66208563cb64a52512bb2de28e5a139a4ac32d59531b4982ae939a8a96cf))) (k 7 15 0x52463844acd772524a5da624eb4c4954f14b4f97f172cc7f4d5a663c7c296535c62e63cf4cf2929e89e9425cc5c5c942a9142c75d9924ad2f0f4c917763946698c75dae41f53d6394669a5458d8e3a9925da845f6921a6639f58b555439e8a72576b45d420fb5d2569d4b53d5cc8c52e5613b794f455a5e9587a5da947b5cda427a5cc5d415db3c256b94e8da96b0672d9))))))
(br 136
(k 8 15 0xd33246998e60c842eda6559930346c948d3858c2e2d4355452a246f8cab39e852a750b5c90b989299a8aab64bb4851b22ed3304651a61a68b6ca9467cd55b2d13d81a7214e94c0cd929f1b558ad285a65f8ad0ad5994252cf65acd2360772057ed931ccd968bf9ba0619b2d40d4236490a5a6caed1f42c4c5b2365312268e4b5768b69b5417321cb75f5555da16d3908bb34cad6489da6297a870b0c96f99b3d33e5b25)
(br 146
(br 144 (br 135 (br 103 (k 2 2 0x2ecdf) (br 138 (k 5 14 0x528bade9aa36b3a4c5554e57a5559aa6abb4758ca099a6fd5d4f) (br 93 (k 5 11 0xb731c294c12e4894fb4627c891d8bd26ca79f9834598f47) (k 6 15 0x4fc2355552aba5e8c2ae656cfd9a698da294bd2b662a6866ac58230531534fe334c119ab144853b3458b1d2747)))) (k 8 14 0x3045d9225caf4a4b12cd3546f8b160ab466a2a51c270dc5695ca3a5b9721c40952a70aaded83175d88fa9aa555515304a9977314b58ebf1468aa36139a0a9426682cd2f466cb58eab182988c14c4599399fa634758866ac6a21669fac67a27cad0cd2a53e48c7c5363f3d449172dc5faaa4fee64fe83471715292d5cdab2957b51166a6a7f3d5d93d2b4a0ae696e149c95ac12ae63d34a3cc6162eb41147b9a7c338ae4396ebb4e5558ab4c2630b15acf6f8df2a62a8d9a62e24890a9f2cca93045c4691e4c121512bd0c152c5576c9)) (br 109 (k 6 11 0xc16697b3913963aaaab1715768e1625599a679f8a3912cd54947639bf0f1552f52d6395287afcc9) (k 8 15 0x19b272dbb1ab8cb5735544ed575dadeaaa7323246aaaad471a15068e256aa53d479cb4ca6ae653686a7a8f0f1325ca62949794c42ed13592472928e6fae57a34c79234bf4584f5125caf53e31d312e5aa18f0f48c4cd552a6e487e44a6ac72d13144b54955492d48cab59d7451d51179b0d35658797118e5ec3c5eaee465d4236a266a66aa313715f42796ed0d35659689526592555572af23595479c8a3acb0f4ec87d54c94b6622e5a919abea5b390fa6a91a968952a59a992725c96151d5153455e1ecd548995f54d4a8a3d858559e2c254a96151a55e5a114b308295194a166dd6833f30e519525d99a0a55c4cd2458e4e57158c915ee1e5a25b873c85d97aa151ee609caf51a66cb6aa272c72ec5daaa50accaaa72bd176549e6461525eaec59a8c5eb7d921324f4cdba848dc498ce65a2e489266aa91b1d7f53)))
(br 138
(br 92
(br 94 (k 6 10 0xa32a61e18f0f51ca94593f5d40c555232ab0f638411b5a74f13a69821d464594c4150837a8c874dd924b4c94f8770ff4f554894c61edf) (br 106 (k 5 9 0x13d11696a1e51c0c34c8d4f606bb176b310f2fd7650a7c34cde23516a9) (br 78 (k 6 12 0x9ab7c18e988fe8b87a5a5486d6fa3453c99235315561e5db4c368c64a8df599522ed5543c3d45a841b599819b637cd34aa42c9) (br 70 (k 6 13 0x37c8b5346ccf5794c431d034857624298e1e1e4f8bf51ea75d06f5767a6d09f3e916a908b6c8f229e6f9b58e69952246649a6df9e8c736c4237c6a2a69a37c7527c4160843cdac73053295) (br 66 (k 5 12 0x952421e4a133ac62c9769c863d74db486aa142672fa9ac3d2a7d176aad3431cdbb0aab2d) (k 7 15 0x950e29c9be4f9761769cb4d231b6bf3a9933d0c12a46998e549829518e699769a952652690f294c72a4d32ec87a8e5d8e36136d34132a793f35574a9b08a99eaab2d0459668727287966c72dca32249923da624ca927cdb5f86d36542559391d59715785156770da4cd3c4cafc60e3487a734d4f40fe63c3dbe55a7d2a7d))))))
(br 152
(br 111 (k 6 12 0x4b4b9912bd27431cb340e5a4b50f5e93a2f46d275124d85ecb67aa121e4e66e3390ed308da253d5e976c9) (k 8 15 0x14295294c92fa8d1a6559933d2742725dd2d7e5589cd2d735a5924bd395861e43c87956648c99e8a9b1cc143cbb5fce4295032f65a4d57e558becfd3559d374b61f610bd87a7a5fa6f2fc3a9c8784e9129eab296a66065e94b21e99132c99084caab2d326a614787b1db6183033655306aa361e50956c736d4f6b26a43cc96765aaa8d321e4daacc9284894e8a55545faec753267a13aa96151a304296d91e4c1b0a868ddf59d274364d3a393e64cf52a17e509677d2352d4f5ab410bd5f8bba6e52d37bfb4c4a58e54982bf2ac4289260e35554f85288d6a97ac7274a908b1e52a2a5aad91554ed3fc1aded3878b09130f27e33aee5ba6ed318e45a4254afd775d))
(br 158
(br 80 (k 7 12 0x4eb1c3658e9508b2ee0629c6f63aa4237392257924759326a65671ebd12d5052352d8e5554146d474dcc9598b725aa71ccace46077124655559969712553248cd34dcc96fa9f3f2ea3689d334bd5d86fc6d3e1b252ed34153e8f35) (br 62 (br 85 (k 4 5 0x6697a9f14f390794e59a91) (k 6 15 0xbd29444866ac4b74c9522dd3748576264a95668e17663de47a6c86faee722dccd254a931d3533866a64612a5393ab4c235763a9232312a549234b6ba29495908a52a4955666a574d35e9b6bf)) (k 7 15 0x14e4caac4c9523c9b2bf132d31a6411216c9bec92aa4c8584da6a9329f1326a9d4485326faeda69195523cbd484db5f8a7265562ccbd36d9289272109b62e932324822fcd337ec215cdb2646d1d44aa344c9929d334d54499496a4219c75698db5f956565391be9f1d4914a99271)))
(br 80 (br 182 (k 5 12 0x5c44c97e952069a8518966787ea3cd53f54e9e13e87b3485234956fad761) (br 188 (k 6 12 0x9525e9ba3ea8a52504d34de6acd19ad516fb88953561e194a52a5774d1664fd528d26ecfa96b992abd12a54d7ab8a7f55) (br 200 (k 5 8 0x19a9faa4a6ab37119b352942bb16bab3abd2e25ea7f55) (br 170 (k 5 13 0x4b4cd6396466cfc3ea069fa2c9f2ccb89148d274335325fa544e529a78896fad62249b2fc56bd) (br 94 (k 4 10 0x1594a491daa36a3d3c9c912df5ac95) (k 7 15 0x34caa6c934652a45d1f42ce6a16735448b2b895254c4c93f3f13e8b14f03298c75c4a95f89c83b712cca92ff3a14e45aa4cacd18e819b254a14669a64d42fd4b48e729ad4c892652926b69638a9ad339225294fa943a93e4897f54ca31c499668df27c91a6a5417ede933c19ca526c8a722c224fab58bf53916cd255528d)))))) (k 6 11 0x1126c9625751a328f30f2823053a6f9b2c915d2258e5eafc40d372832187866a728fb1cb33a8b14f8df365929917a559925fa3edb)))))
(br 102 (k 7 12 0x14d2fc5fd9451e9b5517e8515f51c991956d565556528fd269a5366a951aa4a939264a9255a64d49c9329555a5a14e859265d91f232957e1a62a92b892645da8f4d48c5569a91afd133d0fe5b9035392913b1f2aa4cc2ca6929b59fc45e3e94adc85b7da627a6fa16d329e462aa9aca54787899246609f4859b25914a60c7d7ead) (br 106 (br 135 (k 4 6 0x51ccf1b2a3cc4b9172b2ad267a6379) (k 7 15 0x1dd5a5ca7ed940cc7139264a92e67a4f49e8fe478da54ae4ad5d8ad524b9535318f8bb2b45dcc42a57656cfdb253e16d312a2a454ab4b92ed2d6c8d92ecab98f0b69c8c6c85992b3d698d35ca5a791169889eaed1f42da61164acc4cf6c93d0a25297a4acc58ebf)) (br 154 (k 4 9 0x8fb4d372fcab5948dac55315b2d) (k 7 15 0x53523328b12752a52b4d1b246c72630314d2955569992bb0abca5593653f4f55a389125ca9a2e46511f42da634dbe5d9822ca8b6c94d95ab4534c94ad5a9daa8aaaea38cc4652e4b2aaa1ac7d594a4a9b55948bb8f8df85ab50a0e3312e422c6d43dbe48a3e5c57647c81aed0b698aaca4b160860ae2304ca379a68b36cab6cab54b2d))))))))
(br 149
(br 130
(br 108
(br 92 (k 7 12 0x5353d4b4a093a5865a3567a10649d7f63664909e49d4b6ba7d17663a96878f2968a348e9e5e51b43d1fa09bca6a92236da534fa234d5969494b53a9e8a7d356d4f6f247c57c850f40ed627281a352d106a49f4484fa9e93b5550c87a3eba8b13a8881bef339aea6aa48a150d1f9e8714deda275373065b17) (br 158 (k 8 15 0x11727d0926a042e902791232ea72a68f29d2baa490247c7a969521931f5548f116a14ea2445d0907b5da65426d2062663629c995052746ca299e91ab71750845d42815749a8d12d22e4cce49f50b546d9522a53a369234e436a72a2a5a168ba64a95422a49d26453a2ea093248c96a1468a16a9942ad3a29c674249f509926a9c49caba968791e9064fa6ea69925884fadcc728cb14e818f23c3a2f3952d2714a61e46678a63fcb44cc6d1a2755d6a9f44e51133937c987a4f992556b64491b6794b46d39a69631170352e4695) (br 80 (k 7 15 0x2e3454d42359e6b58d91acb2d2834d21248e5b49091d85659688fd0539a69f451535a68fa48d1fa4a5452b1a9aa5a49d47a693926b6f91e742952396949a6e4484a6a50563a698927ccd5bca6a128bd965a5053942433e3e91a8f2d2734da4e144e59e44a4651549a69355154d6695942545127a5a8b4dc6de4a992d51509679454d6b6a6db4a5a9e30f394d61e4d64e52d458f87d5861355) (k 7 12 0x26a9ce34850aa14cd548f1a8d29a88db5091aa91d742bd4e45a7491a9a6794a7d19e9195656ccf139bcb02b589bce56baaa8723aeada43caac851f46e9a296a3c7d17312b0a869ac3c67a472115b87a3e5ed6351d5547e434d23ea3cb451e821651fc3a9e8492d8bc6d1349))))
(br 158
(k 8 14 0x15a5caa6d20bb59d758ec6c6c15abb8dd1414954f0ea597ebb56d4d33e373924a5a4a31fd452eeb4a3ec78dcb45898d6056f58d2718f1fb5851e5a93a736bb496ba29875a52d49d1153863a4e889e5451113e91653a76ba2ec8d8569aaa1aa4c796c7c969e498a755da0c0c5895a28a9d2eca3c982271a9d2ec56a8f0a274bb28c5dd16ee28cfa2bd4528d2a0b32b57667895c6a8c2ec9d28ca9bb8a967d154a1764e9fd45ad8526c22eb124d55a58aecc915a9d097a0479529765399e2ad3a64962afb482853a2547d495525dacd691255889349d032cc9f5393a0b3218bab0a5a4e9f4a15da958f09)
(br 103
(k 8 15 0x51d272dc5fc5c45a62539635be4a2b54323d1f8db045048baf917495b650cda29343113551524e4a996a8428e7254cc55e054dad4b5192691c5d4122d7616e93a2d1b0a749a46c1adc3ca4a62524b58e3310c12be5a43d3ab91529ca85160c145a745d5b46d2b6f216b4868347121a0d9c0bb28d52ad5368379378879164e9472d3e8ad0ad87abc9095a57a749695e15a822ba8cc1538afd1ca329cc1a789d2ecc1182b9aec0c2050a5b52d354444d55da369ca7450abca3a4828d8d625114eadaa1306aa14eaf15557a74c1166b6aa481a2e599531f1535b56887aa4c12bca35964b09)
(br 143
(br 132 (k 7 13 0x3544197eb75dca745c5a68288a5a0ab448df6914eadc86922ec9d2b6a93068aad052ab7212db7b31e925b68b790cd2ee82888bb2968a33565a48fa63d84a19aa8885855e5dd15494452156d543349d599455294991a842956d615554452156a922b552638fa6353a95) (br 141 (k 5 10 0x1030cda38ce2ed6e63d243c98ebc99b610c7a0ae449d72c1161638a12b59a2e5834f) (br 147 (k 5 8 0x262aa8a2cc69aa1829f0f2d306c30314d484fa4a9424b572c7142a189928a96a86c2cd) (br 144 (k 6 10 0xce4f96e538b129d830316b29b41116a781abc6bd5f29e06bb0c392b6b53662264451847d5cb1cceafea685b90ea3a0cbf2ad5acd) (br 129 (k 6 15 0xcd14ba0a923369e5a4b953d5f169a0d64bd997b48a763d2467cc7a4d1ed66a96b52efe5269a586872d14f5665b632c2a7969534d5554b4d868345) (k 3 5 0x58d4b44d24ad))))))
(br 93 (br 178 (k 6 13 0x1316098ea5c84a9c9cc9946d1aa71b14eaea828dc0c92a9a88ad298a8a262c9a96c7908aea8253abf21608a2ad292a428922eb33063660d495ce1e2936b292a7576062849d306135b) (br 183 (k 7 14 0x1772dd170b745e92b0b5eb392745d03aa83698246a1d66ad14990a7244559584b1ce53593a1e43e372519aa28c72b5452761287a068da846393b93a2eb924e9ca43310c73053190a96a28b5d4e4e59ca12a6aface364bd1149d6146e0747) (br 188 (br 163 (k 5 9 0x4855d64cc761c90a9b4b5142a55a9097292a931b13190a3703) (k 6 15 0x45c3ea1e5755258d1b909821f4cd848a94850944c94335168da126093a36a2e2dd521bca78186f45d66ad1395150343d1b6693a54844b349d2b612a113a1e49d46e422655f45d82b91039ca4331)) (br 193 (k 5 12 0x5161e88a96a7574aec852510f5398f092971746c59ca18da0747) (br 198 (k 6 11 0x1892a5094e54724ab0860a2e81a8e59aa8871448d1bcaf59ab4a09392a64a2c49d2b6125668ea118240d1e3049d59942b90a7b5a8ea0a2f31) (k 8 15 0x2b4b315a591728f28a96a853124a51eda15b5baa88951e924b57248663b50495125cb23672429ca8b554c76a6123681843d213ea1244c9484a853110ab90b745966adadac45398e2394259a2e46ca1a393951d21989312e4ad2845720d5f51eaa9d22e45d5a4256d55542292d1c85175c8b348e4a45d21988b9c9cd1c6c90aba8dc0e8fa128e2cc53a2e8923747a4853672a2d6d4228eb328490a73555c8aa942ad2e547b691b11b49d39498b1b1aa75b48e4b97)))))) (k 7 13 0x49c1f54d908b9b4949274b9aeb1c8bd2c31d4d90d1449d8f2d05198e58c95552764ea5a8a0b19398f2552642cd2c2a495eb49831b0a5a49820af45dad7f53e62584c18d92d2925692f2c48b98c85272854f03))))))
(br 132
(br 106 (br 135 (k 5 11 0x2bcd92c456d7618ec394eb3c8d8515f5b8599f251b28599ead) (k 6 15 0x1111b25185d5fa54651bc5f92b35095aad1407a5291267afeaab491fa085dafcde1775b3666a0cf5fd54caad1555d99e28cc719ebf9185d95ebf9bc945be4692cb42ec6395e5da7f234b64a79)) (br 102 (k 8 13 0x4a4d91b349050ca5519cd542ed4294893a86162b660c2d5114660ca5375f84b156612a285d4c6d15650b0e9fa8e4648c9ba5e9c8a19fca49ca5e306870b87c94aaa6a29595554a1a6e9cc9616103555b4d8b6525b28364b15095aa5272b0d55658fcb42cc36a4aaaa6a52ad26ca866e2942b70ab29529aaaa4aa8682494a51693654a31ca392aaaa1968c728d212aa9aa5eb0da4509064796360eceaad6d7f3d) (br 146 (k 8 15 0x31aa9dcd8946c6d0aadccaae243a91281858815cc90c2ecb2d2b6149a2a84ab96a6e64cf421e919e4fa1f48f1b4b3be90f0fabf2aeaa2c5654f65a64890d544f57f2d2aa96c3cc9269214bcb35d1212ce161524fc2d4e588a967864a2ca92ce5213f3757ca32fcab14690b267aad10f484a346cfa3694259481968cf0a35493f295554356a144494e3c992588da2fca13267a0cb0f2fcab324b14f55a9525251a16609765dc6f9625dd6c6d4fcc1878c12cd922953728d7e16251aec59d8e6fc2c58ca646304b31669fcf65abd) (k 7 15 0x43d77490a326a52a866e284b32b4956497f3d2920bb5097e55a06a5225459e943514a1a9458a224dd11859bec4a72a1d5429555175592fe17612428bb64649765597e58a431f0d95097e559675851f50e8a287453a89ca23857555d486ab3d4d55b2d))))
(br 146 (k 8 14 0x1594f4bb96b34c910b2eccf9699adf0a95297a5686d2b4bd6090b33cdb9696f5750b2ed9b0f15a28e8d4f4cf17659dbe6158f0b17667c6ca6a7e6a9e4c2885aee9a67a0e5a9b90b216cd14d56cc185b1c59c8f5d99f1b5f8579670b2f51b21659a36bb6489bdcd6760c294a7499065192a534a76aac7510227125cab367342c6acb5523e9a2bcc7ad8a329cc760c2c518a31769320c519be5dd555a24ca352b3e1f21) (br 148 (k 6 11 0x11b2ab21282a798243d235569217f55568aa8925295aab2fe7a5245597f3d88b349192faaa929ed1427c95304db879565f9494f59b35) (br 150 (br 136 (k 6 12 0x15f1be8d95281b0b3d14baaa429eaa2bb0c7aa89e9b690d55be226bb0b4d46c8aab65034f4ea364c1328c124255b654a365479aab41e46787abf6ca428798e5088b81b542ce7acd) (k 7 15 0x7db5a16ca38a8b313133d2e4304d9988fa5989ed1d4142d0fa290b263471f50a2ecd98f82d65dd1e07314f4b347ecaad2625ca8e9e8cf51c59d4aa2cf53156c6c3655a165529f5452168faca6268aad98d34a4a7a5c881dac81a654f5755a53487ab456a95bf550a55169237d0f2b6aa9eb348fa9256549aa90b43d1b9890f40d72d5)) (br 102 (k 7 13 0x47c23ebfaaa554b48c85aca0df506aad9a4c3c87b542469fa6559859b28fa72a4d142c649c7d1b5fa6e1556ca934d5161e42d490b2d947d56ad155a09392a69cc7d1b5f96f57cdf42cab5fd392fe469bcf49e8594a59ed2d355592146cc15fa1f11) (k 7 15 0x40d1b14e45a466fa36819772104e922254796cc3c6cafeaa31c830b396f6b5367a4de92569555cc0c33c6d4c5236c93d48c4aa473163afc2c49d6cab22ba6cea6722357d29e4e6ba2cd545969a71988cfbc931a2819ebca545d579464893b555685895d2bcad535b28597651d55730f90b540796caa2d58795735)))))))
(br 152
(br 146
(br 130
(k 7 13 0x2b45d9532cc7f31e3e48dbf2d1b633e87270a4d4552609439693e63a6a6dc3c4b52fa3aa20bfbdd1d5159cc755d2753e3e47db62b52d0bf2f6d3a3aaeb79536f98ebb29c28e5bb4ef6c3ade63c7e7721)
(br 145
(k 0 0 0x0)
(br 136
(k 6 14 0x10f14a609bf4510b6857a5d99f2d28a9fa6e1a6a34bcbf4de76ad90f51e8617ebd21eaab1e166dc542866dc3c6fcdcc98a887b057a9505db4d0f8a85ed64bf96b543061e34e5aad)
(br 138
(br 106 (k 6 11 0x2faceadb475c434cbb44cb454a845da72bf1792e5396997e5794337176b8d042fef29b95e486170f) (br 94 (k 7 15 0xf2508a11069ba8b7d2a690e768e24e79234a15d90b9cb4c4853fa39b641a72ab29e225a65d8955d4db60952c91474e5a6bf2b23c9525d8bf9c9921e4892775932542152c7325732d28a85a7634d0b519766384e6a662eb65ecc79db4c69b7cc22555b5d5826dd5417f474bd4f9094fae86998e6fc5c36b16abd753fa19b70f) (k 7 12 0xd31b6a1c3c5d8832ec4ad55a627f47554c12ee8227e90b4ca93046994285aee6e484db27f43879f464962879a654976176a543ca9b5294a17553e885c3cbb36d74699562ba22952c75f99222ea331cb12fcb8956a9448b12e4c950cb494877548bb2a4db31cc15c8d331cbb18e5dc8496aa5125094122e9f8b2e35395556d908c9aeb4c306aa9c955a0b1c31e1651d2f49cc7698beadb175753fa1c3d2a8d)))
(br 106 (k 5 9 0x2364b5620da952f6162a952d331c678af31e170f) (br 86 (k 6 14 0x47cdf044b25bf0b46c8fa362725499c471dc64aab2785b4c5fa6eaa852984df22cbd17a6d2a5a6bb0a3dcd7b0c49957c34e8e9ce2c4cd6d831a72f0ce3b94f4f85a370f) (br 74 (k 5 9 0x8597b472735f1a6c9217551a7370c118257952c58daa58599f0f) (br 92 (k 5 9 0xbf20d3737c96ae2aaa72d32ac4bd4f85a3667c3cc923ebd) (br 44 (k 5 9 0x11b112c92ac2993621655cb4a91e512d323f3714749d4f8590b33e370f) (k 8 15 0x8929d1f13e9ba7242d1b8799225087a24a94e4c912a6c64a6e28e1e850514482a4da8946aaa9b88996889648d4aa89342da651afc184c985829d4d275e424952615d8df3054e555494b4a9588699be9bd1c34e5a9baec53e16adc3c60e164c9b7550af42b25121764f8ab428aabca242249fa3a1e12576a9112c9088930f22a91a54a2444ac43a0e44294954a257921e69984214fa2eac46aa50c72bcbd3057e55852d1d3914a9689b12aeda634e6e0bda3b16ada5ea7c2c85c6ccf87847d7a2aa25924102244a79c88891e6fa46aaa47d0f9b956648a926453b24429324dcab2170f54af264a254a4d))))))))))
(br 148 (k 0 0 0x0) (br 136 (k 5 9 0x13b6385eb475353e962a71769c5469a17270d38a9ab1b) (br 130 (br 157 (k 3 3 0x14b31ca6ac2d3) (br 145 (k 5 8 0x193170c954aa2635454e951608a6d4d4f96c0cc7) (k 8 15 0x2349d4f62a969a92b64353243835245998e584bf31e2e45e4245d758a9534858793927506b6d324e598a9c552d49d8e132a094e59d4d5edb14e9e93da7a826354f182ad5b4a8cf6ae5e4c295161e7b57bf95714153eaed3ab6ea614c728b794f490a5aa2aa74f25aa2aab41a694d15260a5ab4e140dabcc855e4288b5d4a5cb55220ca12ad3a2ad82ad31c5a65a256a33d28e6098f4fb5844aaa2251ac1112c90c742a84b9172649f4a899260a5464a5a5a46d60ab6c303))) (k 7 14 0xd314b69c0cbb11ba7aae2065d9b2adb5a2f2d4d424d7e9b91769b54b8a6a4f52a6a8d54e863d4cdb2cd17296418a9cf4a5d3ed6b0c0ca0c6e5a22f2d9b9170bd44943a912a5ee14830bd2752d81aa74f2cc5dcf59215532682224fa4c94f0324cb3558bb12a539aa5ea9e8bd4ca7e0d7e5a539324a9a06a3a6a4e52d51d5563d3c46e0627d5563a6b4113b4de72b0969a9c5da715)))))
(br 155
(br 146
(br 144
(br 109 (k 5 7 0x19ec149d3f56c56a5a829479db7cb195eb999f0f) (br 157 (k 7 15 0xdf34c58909d0cf56515a165a3992a0ab2d34270b1f15eab864c25575d867ec71f2babb32427d678fd1da6325476fd6c45d4720a69993655d909588c919ad319b272be3ec10bf66963699be48811b6544932cc972d3312cd2bcdfa385754ad3334bd5d8aea353d2f593151be848bb8a9aacf) (k 6 10 0x26c28eb160a7e4fe7a4fd3717424325395553622499554a3a82aa976b94e5631509e8de2a3273d598bd97e3749d51ada2f1f)))
(br 130 (k 5 8 0x51c8d5736c6dc9c47db69da2f2d0cf51af6abc242a317a19770f) (br 132 (k 7 15 0x13e48a7279272514b4305278594ec925a64aec226170f1beab8911514f6ba2aa7c66a3e58ab69eab44893e54aecbe93d96aaf392b68fa2aa7d55a613d53c58ab69eab567390b39eaa24ee2abb99e91d8d555087d1bebd94647eaebd13d8594e67ab593531632ab5794aa2679639ea1f352525d99ea8ab6a9a7b3f) (br 138 (br 109 (k 5 8 0x192df19255a8ca9192af0a755912cd1612fd7349906304a92fcafb19470f) (br 159 (k 6 10 0x66a7b3932466a7abb1522a59a3b9aa4a9458b8b9325294e57b232735b2ce5899aaaac6948b159ccd2eac1b3fa926e7343) (br 139 (k 6 14 0xee4aaaaa3a721ad477b0c5d1ef66d04f97f474e4c9bda8a5b55d3361e272a2aa2aec3d5e13739505296fd0d5b19f515bec3c8c69a833b) (br 169 (k 6 15 0xa0a24a0dcd4f09cdeda655e47610b92a5396993922542b12f6abc7c325a6161cfb4cc12eccfb7d46938df488316894b49ba8aaab085726e72d3272a13245553969a4ebfbdaaebd) (k 5 10 0x19350d7358d5b48c608d3244df2ed579da47295c561))))) (k 4 7 0x25ad35153f0cfa19a6859770f19adf)))))
(br 132 (k 8 13 0x9097e55b3481d3434cab2fe9a5e8d32ae5aa296352c91a9abb82d245360654a2e0cd36495b0c0ca945e0a30a9f1b4b097e952a5178a9452c65da73155ea8429a67a1436692a59685999f2db692a22e90cb6aa29b0342d43a28aab4d454b46f17abf6a8a094d58e92b0aaaa9c0c29b03a2a5aa593b90aed2782ab4bbad267a962d2a6c0d5345d216694525489112a2da5775357a2a68ba83038a8ab95ab0a9b034ecb345e0b3d) (k 8 15 0x9eb6451448db2a2cf6f26057554547516822c2add154b4f62f03081ab60a505575d66a5e9aa4154533cc15a6922f57245cc91ab855a4cf9ec8448606b1a16486d6182d9334db40e2e69cb49aca45390354d21a0ad68b82f6c29ca9ca697b952069ad056b286b58d32bcbd4b6c31750817717b0ad6a1b69350db6ca8aa71b76914781ce521171486f264a73955ac91d04155a5b4cbb1a75348ec228ed362d7748e7254ed7179e8276f299182226827d2f46f5ac6c9825a55e3652169c5d731524e484db61db25248ad4d76698173155d99a4f5b34b22a17315306966c93da9a869cb4e2f11)))
(br 158
(br 146
(br 130 (k 6 10 0x63aae64ae22ecc9a8c6c46d7693891c6d1729d27639a73922ea49b645cb3699770df5da73233558f2d17756d6267a72142c716d7664949146abcd55b09) (br 132 (k 6 12 0x56c32942ad4545e966bb15a9c9762ed39535a75f13f36c950a74fd4aa6af6bec9149c2aee67a7e34e2a2848ab4d769c8a5455922f4a95252133d3f569774553f2ecad4e59b2d) (br 136 (k 6 13 0x28ea998f0b4fd1747da7212429fa2e63c544556f69afc14a5699b85684c698f159d99e9f9b618e59d1d2f85a872d) (br 138 (k 8 14 0x5c5632e55945cb99715654324e90d068e5cd3fb195922f415db4c4f8a3c8682ab15e14ac7a3890d1da6484dbb1834ca98ba43415dafd390a9a0972508a92452a5eb2445d3f2ad524fcdb4eee2ae864956509fca3192bb2a4324a145d46d322ec75e8bd5c5174fd5d6a91714244dc42295244e1444af59b2d0ee5b9399f8d320c9c9aa66aec4ab262e2f2acaecb928ac933ea2ce57a564991125f942bb2e42a4a15de345fa36ad9a95e4b9c4ce58f23) (br 100 (k 5 10 0x14a85b4ca314aa92bc216bb23ccf29d4aceb7c951a6ad) (br 150 (k 5 12 0x8fa2ed3c4956891e4992e442d4a5690b5bc5c54b1bc493246e92295738533d3f) (k 6 15 0xc72f2a4b34ad276b5ac685a3628e5cc2d1bb98bb2beaba76a7c2c2eb5f9db071f58cabae71bc285cb0b0b30b1f54d1bd09476253b46d73a68ad153a3a77415ccbbad95b9fb4cbea828da9aad99ebf)))))))
(br 136
(k 6 13 0x31d4b2cccd554d93542a649a874b0c9b1d2657e1d7e5dac6153a5aed9217151e9628b4ba9a8717425a7151a6b1a8618e6dc54cfa588b98e6dc557733e8b0510953e0a33d7e649a71b)
(br 132
(br 138 (k 6 11 0x4e489142a93344493a82e1440d1754c75aa922b1a7245d929511754d396997e52d53969924492abd) (br 103 (k 3 4 0x103176548a92ed5b05) (br 94 (k 5 10 0x1652eab0a724492a56a946da868daa7770a5225a64e57e6492b4d0b749d17255a655992b3) (br 102 (k 6 15 0x3898e4c8f2408da177036997e55a42548bf2ad774aa94a692145cd3aaaee286d3586d296942891555a5a634ca9525219694134d56b3) (k 6 13 0x51555324ab1032ecd9c2a42a55dc81da44cb123895a2c6296aa55d5a5dc0c63d4c2beaa64b6d49a695346eee2a4bb2074531d6611736d1236a94b13240b15baae93b4cbb818bb8bab6d305)))))
(br 130 (k 8 15 0xabaeca69669f5542e8ea1546d3e97255d6356da4548fe4e9176990345c81da576ab96948d8f2d16981d1458d5551cb1aee9a58d61c98bb6786aac6bb9184ca94b11c438ae6d252c9f0bb91b1d4318edb96961354712568ad92d625a4eaa26cdac4cd8e0640cc76da6b270952b552a29b22a6a4a6abb286a9dc45265a6cd1c6d9691fd52ada09032ccd3166c7a7c6cb08a6d649ad868e5a5592968da7ee25ad4fb18b0aa2955c6aa1322954f032c3170aaacae2c8ac2c72828bcd46c892449324693aa126ab95d99315) (br 148 (k 4 7 0x2ae0685dad1b166a6af469a5a5357ecd) (br 150 (k 7 14 0x29681e142ab03b5da4cf0a0b0ea556a8b1b11bb4af4d52a6283036b4db29f5345d52504a99b76b2c317356e23370a2a445d42b0ce4c95e83c9926c9ab7161445c9d3c992bd388639ab716146d2f4b0aaf17448db54d173548baf57315) (br 138 (br 100 (k 4 6 0x1171a7212a4db2bc8b869a5642d9) (k 8 15 0x29d3b53cb5aa651dc32ed035c6369d91b4ecde40c9359d3b45f0e175a9c5d4340e9629e5ae8e2747db8b17032e31b4ec4aa8f4355d0454d3b51e96a794b50d3b61e2e58d4346ed212aaa91b356e35350e82bf121aaa4e2ab532ecaa9770328735176aaa8f21a09552436952e9e1472f696a9d84a5d0c51e96acaaabba87398bb4c2558ea5a063e93a5e8516a6a7c0cd322e54ee25ed2d7618e59dc4cd172ac9b269a54bdaa8da9b2a7206bbdad4fb194b16e6394f032f431d891a6d9a5c5e7323)) (k 6 12 0xb1955a9b3452da4cf0a5d3d1730b416a941265121aaaad069a555354e6d2d30a563a3654aa6224b4aab4d69af469966294b366aacc9))))))))
(br 161
(br 146
(br 130 (k 6 11 0x2b6bba46b114958946b30b35949caba56b055b58c5c525633536c334c18da1293c7c60a4e2ce5a15da4a72a94b4c14d61ecf) (br 136 (k 6 12 0x18f5515ec93343245ed562ad305fd55633262a8fc9c182bd4fcaab1cdb354cd8a8aaac6c785cb44b5822dcb3a9ac730666cfcac99a64c5e2a22aa6982b8b1d4985c3c564bf4d61ecf) (br 138 (br 174 (k 6 12 0x3126256535772c8c3c87b24549325c992879ab2d14d87c8c43cbf5c9925ad8b48f135518b55c4ac5c46b22c7879aa43cd591d6509) (k 8 15 0x48cc9212aadcc649dca39938553c59cd533466e354da0967615814e65a2a76f37d572cf1b918a8adaa937cb90cda0de4b6afaa2b0266d64bcce61e3345152b594e509aab1c5468e94a129c8a2a9a9cc8d474b456cc1baa8a9cd56a6bd2522fccd27266b4cade36822f6d31a72755cabafeaa46cdf55d559195753d4719abeadb592fb4117b511626697adf878609beb6a544494ebd64c5ca699aaa9235ad6554c9b53e725561294cfc5785fa354d33682504bd6485eae4653365adb)) (k 6 14 0x19143d5525a509aa0c9ab90e53d757a284bf325554f9495987061e96aab5d060e461e96ac64fd9c66a858e28555326a66dc2c938d3a999219a96b1eaa31e466dc7c69a4664aab29))))
(br 138 (k 7 13 0x31b4141469ada5ead296a6a234cf5a4bd8bce44d60aa5d8c2c8458b8c7123639b75329663af669a77172822756d1f673034a88936d7b5508b89581a349d2f52d25b6d9c92d5068eb19922068ba5463af6aab9) (br 136 (k 3 3 0x35493c1535) (br 148 (k 2 2 0x4b517) (br 130 (k 6 15 0x34e46a0c5cdb1415156e53a8e53d635166b030cd52d035acb1c2692206425534951561304a2b354b55ca4b4d5a2c3035ccb4a383368f4919a54982ada0a764b69e84c6caa90336d5556961a297327) (k 5 11 0x58cad2c69c836ac2aa923032a55b2d0a12b65abd10356d142bd23569239697ed5))))))
(br 164
(br 146
(br 148 (k 1 1 0x10f) (br 136 (k 6 13 0x3350928ea8890ced45545095557d8f8b9d7551515095f55585b4c5ea7e42d1f6995ac9066c7e770505368f2753c6998251cbe170f) (br 130 (k 7 14 0x13b14a63c6d0f19a54a36b34b57715b2cd4d8da5e2135b9d863c264622ea9a5f215753943d09b2aec4267691a9c46d174859a978b3a9ec5c8c2ee46b318b91dde5a53a8f510b1aa6cd2a79d5f4b2d3642a8a1218f1b36c6dd3577968cd546471f059aee3684a1e4d646cf) (br 132 (k 7 13 0x15a66a9b2311f91df4beaac510cd2b646a11574d53f91d5458c9f29a91dc5395561648d558f8aaa1cb749d76d315d0a15eaba56cbd554e61642ca72ed5da88db67c3c2f6ab98e93b4ea66d8b5a5ea52cc55e5f4d1624095a59c8c8511258b42bd3561649d1f3559e17b4d5dcb3294d511f69d4ccf4fedf2d) (br 135 (k 6 10 0x1b3a3ae71b58d5129c58cab4bf1614e93acead608ad2ba56b4d63ad8b1d9d5516730912ada68b1d6d4d5ec2c62d5559ec6cf) (br 100 (k 5 12 0x6e48a942ed4a5399edf28ca92bc5eb042f5763fa16d32546798253a3e2a5a6ad) (k 7 15 0xcd0a6d06a647d4d506c619b4123d67b9afc33cbb8599a8bd54282bb5cc5dd463651c28e5b98f1badaa6a6d053915aa6d8d558f852a34575ad224d54688d56e154d0d5c2e44a3b1aa2a737d15b56a9b4129b5585b4c08d8fa82a8e14a3b1b4d23e55b3e36342b196356aaadab1b4d1664bcb3568d329cc78fe14d533e172d)))))))
(br 130
(br 132 (k 7 14 0x34d032cc4be068d91729691adcaf69ab41668ba4289668baa68a14e9232465b34cbf18ea13e91725eadc0d232cd5abb14b968afaaea5cb55a28aabab6464adc4b3b2ec38bf6385b90f0354cd355cc752e5b6327691a8b55) (br 141 (k 5 12 0xb353434d0331cb35a4cf96a22a2a774f0a3ae303b4926a98b759971ad90354cd967a9b41) (br 144 (k 6 13 0x2d6aab12b6aeaa6c0ca6d4d4b2f6a596bb1ced4510331ed2698c79daa62ecc734d535993bada9b2f09d2d65ad7fb499e5069a890b1449664eae6062b5b633e972d) (br 157 (k 0 0 0x0) (br 162 (k 4 8 0x14f5e52f1035bd6754d4b8ba9f2d) (k 7 15 0xc7032646c2ad229d5e2ed336ca882a4bb336d6bfaeaa6da453dec91ad2a6b1e5a17b31ed631e9f2d55e5f0325a206accb6a66d85a59f5c4c7819b32db5ab741064ac6d93349f36d03246c733e5ab4a234b))))))
(br 154 (k 0 0 0x0) (br 136 (k 2 2 0x354c9) (br 148 (k 4 8 0x53430445f0aa5555455699b2d) (br 150 (br 132 (k 6 10 0x34ca1569d481a965daab450b156890952ad555128509f5551259d5758481d7c2c5a6509b27556a9455a8a52a745893a2b48551512bd29aa58ad1be466797ed5) (br 106 (k 1 1 0x14d) (k 6 15 0x40d2f2834d264a59a755214648be90289634d92c54adaaea54aaaad153a7a2f4529e53a2ebd15ab9))) (k 5 10 0x90aaad4aff4148d390d3a0939aa97e1665069ad390b544269abd212448ab6694345)))))))
(br 146
(br 130
(br 103 (k 6 10 0x12747d0f4249c9414e642425664e527ae9734b54f8b8abac4b68fb419ac6c37e4e848bb2bcdf426375310943e6b23) (br 143 (k 7 14 0x182ade4e83215352f02c59a3371b519a8a3aae5bc849099a60b1c6359b35a0c6c534b30cda6966325831b9098563a2f2d29aa8a370919aa8a5a46e42ab95eb5a1230555638c7426b6db16150559668a6b4c336b2322d3a6d8c5995b534b369aec176d3a6966af14e938cd635355368e29b27b1b045db1cc990860aa7215d6362aac70b5e3563a6aea2ecc9536cb2136e133b22e9da6b23) (br 93 (br 145 (k 4 8 0xb99395352f4eeb6c711256acd17) (k 7 15 0x56c90aaf2745cbb97761ece5469a4851744aca51c59e8f17535414d58251d630b99ca9a9aa4e4495b675995349ca9cd6e60b363aaf350b390a2ea9d046396739adc6c1a6c12954d90a6a63846acca5536ce1664494aa6c8535b981a660d758193b26b785fc9cb7b1c84c717990ac3570c190961598bf63ce417f2714f9757cb1d9e42534cd284b363c26b73b)) (k 6 11 0x6f98f3b54d0f2b627d0f22f394b5358da5e19a31eba8bce466cd64646c56d9759e377915b2ce3739166b915d2b535bc95b0ca56a9eb3286725c91bb0cee8eb1))))
(br 136
(br 135 (k 6 12 0x64d9d5ba28c736d773065e5e49b15559d79d1b722a71a1dd37212f22254d306ce556bac7a38aa9b650d169f0b) (br 150 (k 7 13 0x4fd2f59c2ed4ac495a669aa1425591aa32aa31d7aa7cbcbf3546fa9ab1b362b3b36ccf199566ce14a66b1c66af55d11ea69676096721a3859d4d2136e8a112bd19ac718e33ecf219d8b3b1c19b47575514ef0b2136e5f0b) (br 105 (br 133 (k 6 11 0x90aab3b47d2f0bd15aa697b732e78747e42486ab472aa57d559da3e22b55a3d4c4854aaaa128a9aac7) (br 148 (k 1 1 0x115) (br 143 (k 4 6 0x121334448eb455450924315) (k 6 15 0x4d6e6aaa8b272dc58d454fee66fabf472e7510a2a7e97af56d28eb2d345ea34d5176cd17a84d8ee64ed174fd63c58a2c9c2f64f2f4fd55ad93b535174fefb15)))) (k 5 10 0xc13345dc550918248a122e8df4fca32a4bb4257a4bcaaced4a4255ac9))))
(br 138
(br 145
(k 8 14 0x6649ce14951dca72e68fd5cb7167cc897a8aa5548cdc286fb0f890acd4ece9dc6e7253e1e2cec4a56aac712a6094e3b96eab96d2cf4d4b58e2dd572829c8a15bd554e4bfa9b1d9b7125e2c34d51463d57b38d6c5ce6a6bd0b0d357a63a522c4d52aac79d841b42bd31d5ba2d74b38951f447286ae5b94e6a853aae5bc3d396689ce1c53d9d571dcb7599550a89555d53c3c50aec4dac28dce58e334b14bc272c743f16b38ac649049c9b57b3f0bb37d8746ccd566b6a7855d5bc6a34d56745db3682324b92a4cd3565a12a5edd5833367e564acd54c99d9534ec34ea687aaf6747e7317)
(br 135
(k 7 15 0x4a4aa8beb2264e74acd558b2c767a394755cb9c9d5ba2a9e2aec6b5a8d53454b368229f479cc84adad6c5ae631767575465cd8b28e5ec707345d3fb9831c8badd1d274fd73499572bace90bb38af42f174728f274fec65143eac7474bd46db)
(br 150
(br 133 (k 5 10 0x2e58f992a585354668a12acd36390b71147a9a7684a72bd276a3d7431caf5f992db) (br 157 (k 6 10 0x1553245d95266ccfd1c8bd54b3d8d7a58dab592aeae889aa8db142bd356b371136d48e0942cdc297e4fe9f390d6b98c9a79634e54f66b0b41) (br 109 (k 4 9 0xa52bd7e64d4d6b58c652a6cd) (br 177 (k 3 6 0xa788e49da65fd4d3f) (br 181 (k 2 2 0x45d3f) (br 159 (k 0 0 0x0) (k 6 15 0x14d159674a8859a0cc934cbf9ca9b675cea71b0cd2f6a71f29f2f127a3a5f5d17bb3a3eacae615369dc4c9a096747d4f55e7317)))))))
(br 160
(br 102 (k 6 14 0x58dcc5d91258c6c37a3e639178dafc18f5350c2c448ee51d6754d4f56d2f47d3b90a7e8bb4c46e7e2e77964642ab236db) (br 106 (k 4 7 0x5cb4ca12c62e47d69a3650a354d) (k 7 15 0xc70a9486ea4c86d4a90ad31a652a0cdb2ac244a92fd2aa10db548a136864956652cd4f908d317e8b28c22e6d69abc6122e9c992a91530c4ce0caa12fcea4187a294c24faaac71a636ca95d4990c592c14a86995650cec3255b8b89dab73963a5464b6c909b70b2725dac71bd6a34325895ce4231d211a71fa98b3a433b9f8c96da374d)))
(br 100 (k 5 10 0x13baad344a90b625794e53b4a460a56aa8d1be5d8a342c7f48495284a2a25a6bd) (br 105 (br 141 (k 2 2 0x13f27ebb) (br 133 (k 5 13 0x54ca92b2ae963a2ab6a8973516a6a6a9e2ed479d94755493aee5e9cc844868e33a72c7) (br 173 (k 5 8 0x163219da8b272a74731ca2a5ea6a7e84a722bac74fe7755) (br 177 (k 5 13 0x59a8cbf59d8f61d2f49e422ed279fdcd1f2769ca7f53) (k 7 15 0xaaab2b0abb475454d176a3820d7b59426ab45121a397149d475d875aacfc17365605755155990947694a1b8890c9c49cb990d1d76516aa849552ed3f94cec2e74793a3ea7a9a14d56642b8d1ca3aec5ed55094a676155b9c85299fdf539))))) (k 4 6 0x97b1ca9a2eaececbd0bd63a12b195edb)))))))
(br 144
(br 103
(k 6 11 0xb923e84966ad2362b5768d20cab2364595251a12bf15b56aaa2b72785acf0f192325beaaa1e9521ed5)
(br 133
(br 89 (k 6 14 0x13e5d972334bd448d53b8a9294bb5c4298eed54e70a15caf1dc57c9d5a61d5f5569ed30593291ad4972448ee0eed3568adc28f234d0655cb45e95ac9) (br 96 (k 6 14 0x208b24d544b9283792c45497212de0b23652e4d63ea3e2ad0fbc85dd9c7d0b284de46dc7d1227c8d36d62ad0bfa0956504652361e4265acd1454bd39698a3559454e61e3265abd) (br 166 (br 160 (k 3 5 0x66a64ad15a66aa4b9) (k 7 15 0x34f16ce8ab544c4972acd1c6998e5ca13632138db38a547c56e2599424d4a12b8b370b2d167a28a3e2d5347ca3d9e5b5f19197a8a1632259fc4a125cab28dabeabd9d9d96c3c34d2d5c89697289aca1355)) (k 7 13 0x34c46aaa2cb34d5139d0b6a325094e6ca4248fa13a9a89622ed7219b41bc8324b24d0b26115ea72baaaea5512c45f8ad69de4b9ada94aea8a47d099692d42992216823255d23484ab6b64b54143c162d34694553d2787d6d9a34d631934553d2f4ed7a89))))
(br 143 (k 7 13 0x9aabe2b682c10bb96abeb6a9eaad355b0c70ae3396e63d053969854e835b5346998ec15f9920a8d8ecf4d19a60e4c64e9e56acd6d099529826495b8596c6c17b1b6095e6399adb11a34d6f54eb62e553608b731cbb599562b75330a60a9aadb4caba09412f5933b) (br 83 (k 0 0 0x0) (br 168 (k 6 12 0x1170d343d2d5d94731c5cd9c96912b32c5795292a11aa09892665abb668bb4fc69acdab1b17a9699adb) (br 93 (k 6 15 0x4fd5b5352f08f2ce8e0c7b391ea7a4c2268ed328e1eb9a825e4afae76723d7e29457e9e69acc635a15299b8596844aca59a95931b0836865a5f95f64ae6ada133b) (k 5 9 0x13964c96cfc96cecdb2fd5b19759d4f6997e2e65b1b126b1906304a52cec5cfe370f)))))))
(br 109 (k 4 7 0x1552524bd398599f0f0a6cbe168fcb442e1ecd) (br 159 (k 5 10 0x54d5b4ec5192614257ac4b39ee46ada7664ca4cf) (br 154 (k 6 10 0x2a72334d7b195918abc8ca75cea7511772c451ab458a94bd9183bc8eb6555239dca4919aaaaa1ecf) (br 169 (k 6 13 0x10b29a17aa690abb35450ab68a18f1f42e5a9cc8c859454e64755061d5759ced4f515398592fa889da8ab765d5749e3e2730b2ab1f63b4c566162f4a35d99ec9) (k 7 15 0xc9276a2c8ca2c3ca6a732d0aaafb5d51646a6a9e938b3c2d4553e5a167a6aaec5c2d1f56c59e9b5153e5e4e4d53354d8d8bd2aa9cc2c91c7c96aee76554a2a728fcb50f46ef625a9daaaa2a730b54491c7ee2c7)))))))))
(br 92
(br 136 (k 5 10 0x49afcc9274d329aaaac25864e97c1482cd4ad2f4d5) (br 148 (k 0 0 0x0) (br 144 (k 7 14 0x5d9834faa912414d5569f4554ce43a8e6f1925f95a9aa5a5ea2c5060a4e94a9aa5a569aa990aa967414bd2d4ee0a29e55d549b8a97a6adaca0a769cc5c10354e830549eaa9aa5a4557a365ab9117d4693bb693a20659a36abd053b2832f829059a8ad6a97b79) (br 150 (k 5 8 0xa7a2ea94d44c96352d84bd2c2a7a2e2373526a56d84a9a0c1555) (br 138 (br 170 (k 4 9 0x54d0345d1ab6a54a99b74d2744e62ebd) (k 6 15 0x272bf2246da2eb4acaac97d12a82afb0336d5327317b0961a8961c8a344e547639b62d3799ad34b19929c9369d12363af42fcc948e72a6a6b6d)) (k 4 6 0x182b09b3411693668327155a0ac303))))))
(br 86
(br 176 (k 6 13 0x2ee5b0325ad3169326068db04a2a6a8da5acd17e5fc29e5ea5c0e5a4ec5394f52e5a5a4cfa094193c0e0a635554b59a5e8a599aa7cb4a0a9f052d248af26cd352f4eea70910396ca48da1311) (br 188 (k 6 11 0x1352fd9a34cb333dab211aa5ec2423669d6d6933cc190941818a59b7210899093a60c0eaa4ed1749e1305) (br 194 (br 136 (k 2 3 0x84a4f05) (k 6 15 0x2aab4c8451555819528b897d2d4555cb1abea2d54db42d1b90cb4bd28a5f885a96d390b55351554851b96ca4b4b125a466a64a932642ac9215654d84832606a5c8431abac86069dc26ab05)) (k 7 15 0x282b48d3aa95555c8454a8a45c66ae303aa8b5b42ab94ec12cabaa8acf5a4a58d3c9abea2d56432d17654a12bd08bb4eaa5f8a6b4cbf90b5445da655cd44b48bda445d6b448cf30aa469a64c9909696663646eb240d17485592b6a5aa68bd0444d36124849aa8303121a0a7709aac1446d2f82a6b11))))
(br 80
(br 136
(k 4 6 0x42505355150bd45e2a9a9ab55)
(br 132
(k 6 10 0x1172a44569a3ea54829029d2948293b2d2066d92d506aa0a5819642074d52e5a8145d769cb342a6a55165a2972d49d454e62abd)
(br 148
(k 0 0 0x0)
(br 150
(k 6 9 0xa7c0d1754c639a614b172f6966d4dab35413559f818bd295418d9172d68b9b2bb2b26cdc5633260b61)
(br 138 (br 182 (k 3 5 0x4e4237059aa4761) (br 176 (br 139 (k 1 1 0x135) (br 154 (k 3 5 0xa753c40d234e59b41) (br 169 (k 4 6 0xb8aaa91d04bd14faaa9b2f) (br 147 (k 0 0 0x0) (k 5 15 0x4ac0d2302cb3475214d51f46d2a41b38d46a56072f02af4148d2b039c903a3df440e5f4d5c4bd))))) (k 4 9 0x1036694a59255712f4536835327317))) (k 4 5 0xb0cd541161a0961a2c9ca2966534cda0a9f1b))))))
(k 7 15 0x6c8d3589924ed8251c6cceedb1513e1a62bdb315528d313f05609934d0833269a5d02c57ed93062a7d22a9d0bcce5615f56d8aa4294a224ed144e8fb352129ca6a2fe4288b5448cd38aa6a94a22bd156698c745d7e2acbf8491749cdb9ca529a8a5a16bf2ae42cd)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, true), (114, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, false), (107, false), (131, false), (101, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1.main
