import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H3.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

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
    ClosedState 113 238 (0x40100010000000000000000000000000000, 0x1060504040040000000000000000000000) := by
  exact (br 114
(br 115
(k 6 14 0x272c533c9bb0c5b93a5e8ff28c8f2fcbd33d665d93761c8cc70c755a462dd2531d772b584518ff2cdbe9398f13)
(br 137
(k 8 19 0x4bb0d7709d639626297e31cd72c4d12feca5ea0707142819868fa5a5fa32acb7c40eb2d51865e8c32ae5a464c36397ea5ce441ed248a6a26268a570737d1b4e57e51aaa4c8bf25cab46e6e27aa5a9f1b5ac30e37572725daae9950cc4aae5a58d8da6e5cb7e5a2645cb561f3b05597f1b47e6eaa95d53d6b5565a878992a5a55652d4e66b4d23695aaa879072a54d355399ad1c2732d4c54668898afc4ca625cc3daa2634b2642e4b1316ba4c8c5a7cb63609b2cd8a3159f2d6fbfc2858eab8c325ad12769697b5d5d44dcd1678de7f8c7a1dac30e73571862ed2d2f6874d5191e9395d30c5c8da4e8f2469769913d5fa3e87b45ab23)
(br 97
(br 106 (k 6 11 0x25d0f27cab1235592e87af420c9b9d92681a3e5eae42752e0da992460a87b442e60a264b987956a71268f8895057a468bd23522bf) (br 111 (k 6 11 0x12d16657aad591624e93e5195e1028d96ab22751b40e32c5045cf2cbc6d628cafc36a824ea3226f3b54c832cd035591f5fa2eb9) (k 8 16 0x2328291b5715941956c71526892a25d0f414ab5c90f628ab31d672f07922559588832fd665d93756d560f2b32fd523154308996a0649accb2ae2a0a9a9da731f4cc6c5e9268fa768b84b45d1f6468323f0f1b4488ba36a5c9d95eab23533252a6aca7221f3750c73236bf2cd524a93a2a49d6882cce4696290f2cc9cb44ab24655a1ec54cc444d867a6e0a50e1e2e443d729b4b91a20a4e91b3b43cc745d5312e8bb6c4ba33035382a636409729743c489624ec148d93a40a35ae132c5224952bc67a1e91b5d564952343d17585531529891a6297b1b5fa8c5c92a23eb9418a9274d629e5ca0c6b628992c49d31cb94d91923e49a23050db3f92297598931730536c4b55d24e871940d4e2a4b12e57eb7)))
(br 109
(k 8 14 0x2324e956bd2c4b7244c7132548a591a324e9625592e5b87d26eaca372529cff16e4e922ab5eacc20e4623ca75591b82847e46834654716e275064ad2337c158e41c9289ba09165994eab5eae44d8ca95a721e6d2276772d32b26c4da3e9b9bc4d97258994599725b9e64610a459fc6d117690992dd699697ac708f9b89dd060ea355969146c68fe48a644dd231fe069690a794b99916f792f492a5e83ae483a5e88da61e50d371b49148d3923422d564694e4b90248af45ec7cb897797cb632c5126a1a06152a353507446ba5889696147d374650a388f71b13b55a1e82c1c5798e0f2b9314a93ea8e824e49508d9cac46912a599e45daa451a7a83ae425c9b50cb35e9469692719929192ad054454ed7)
(br 129 (k 7 15 0x53c95a3f2325e91cdc47d2b5b95691a8ea7c645bacd4b0bd3168e2e67691b5c27c4ba0c4fa84b7465176292655b7c11abb2dcc5478979beab5851b958af2c4c54660e46d61316b1aad6616262c6d616bb3c47e4611f4e682b733d42a58ae97ab99b867c8daed52725497259c2446557d6c97a9b2b54d1f9184baeca72bcb337e6e237234b632d1) (br 141 (br 93 (k 8 19 0x233811124eab25ca3369091a0b5918b193c952222d7162cf344d51a2c52826aa2ebdb4891a327918a5e9728cda71a4925c8ca4aaca62285274452d3c868a3c6b9a27b18a6897e8cb7c8897ad5b48314652d282828d5344d21ad9ca7abaa84d11c4521c931448d55ca3369d89311728c9e5750bf465bea7a2e68da73e56489265192e42e8e2889ab69105aca3241519b492445d41b4af22c9728c933b1ab9b41fe4fb14d533cfa378932a4b13149d688b327d3248e2ea325e5752513629a7a3bd046bc8d37508a13292b344d737a322c4a51328ba6ea11be0a2949f45d7e35d534ac932fd56c7) (br 89 (k 7 16 0x2dc26e95a35192ae5aab82a4fa36dd5391ff251569950a22cf2e431516928b751dbebf1164b511679be5cb5c50436a652550a3228541828adbfcd75597ec71ae8c83e8db2d4451f828934b51f4457e2752ed11ae5197ebd) (k 8 15 0x2c4bd37cb931c2192eb72fc5897a5c88545c2713d7e3555f33cbf5b86ba6ea12fd8f23107589173144fb457e45d5b4ad071a2bf5b847a0ea11fe4fafd8e3447d6ba8c50d3e3baba2dccf8ba561a262afccf35d46730bf2de46638b735cc704dced1168a2ebf519ec839365c94227c9b23c4f962c55f9232fdaa1423fc9f5ca8cbf2c58e31c7fa8d234bdae6fa0c5b86fa84972dd05466864acc1a0c6bdcc9139867adcc72fe461fea120c4fafc2a5195f96263b3c82a465fadc5c9525fb5d468b0911a2a35f97a2fc2dd426890648d7e9b6381426d41d46bf31ca9678bf33dbe9310726d8e529525892b23d7a136c76a9071432b6794f1cc9b0f247d048c953252957e26cbf5c826d42588734ad4a41afcb933dbe1b5692a4910da629625f92263a0cb49227328231cff33e4b2312d19f73458cf3ea8daeab))) (br 145 (br 85 (k 6 12 0x5bb1420e563b91ecf19e9508325656c712b5ba6cb90a1445324796e5c98a5eacc2c4d592847942d52de82bf04b9537b24497c3cc7232a39284e676d523c3ea8e82d7) (br 89 (k 6 11 0x8b344519a32f19e6b89b68cb147e6e63973250932bca16798a24c58a5ea12b30563a644b51f41a0a4b97e5097ab726e4e98f11) (k 8 15 0x16e4691f2b1dc958a13466ec71a2378d195afc1f676adb5c3ba3e4ac7762912354c75c8519530523e3ba6e51a5da22332512e82b45ae18e51c95173457ebb0471acc51bd7e6b88f54cff22e4ca8428e6e7fb5cd531cbf5d9ec6a847b44c55f897cad372fc5f9ed8e15f2b2fd9e06f5b6b8b715e4b9532511e5c98a7d1115fc5c6293a54b4468a5e9b9129591e8f8a35c87d294c52348950a65768308321cff638835b8af4ecff5f9574ad1f2fc7f90ec75da2c3b91e5083ec95116b97e07b5058e679aabf35d46932ae5c9322f44697f576aa22c686bb56d25b867a0ca12fd8e1fe6aab6b72bc4ac7f6a9fe4fe6ecf0b9a19415090f23d05ada6ec724a63a2e2bda245afc31da23eb5d469b))) (k 8 19 0x35d1f2fc47cbf49aa641dec4de22a6a729792f6a96f6912d4bd3764d0617eff49aa7570c733cdf558a12fc62a0a969765f99e6faacc631c43d2f2eea65fa4a6faace61563fd4c37d567345ee620b2f4ed172dc9aa9ab9aa637e5e33e76ab419192fc4b53ba9aac2fcdf55a2f73458b71766399eab49833cdf55cec498d5b1cd54745d372b20e9292d629aa5e9194b505255075b9be5c9055f8b70bd8ca0b2f45c5f9569aa5e9592b828b397e4fbfe5a2fc5f1bd8f53d2f0c52fd8f31bfccf27e6f3b0b7538bf20b2d46657535da8c82a5a26a33d43370b168972509af0526e5ccb677432325597e9b939a585ec64ab52e5e33cd12fe0ab3))))))))
(br 111
(br 115
(k 8 15 0x11f4dcab2750f3fc5887fcbd3d2c5a254d7e47d8e2fd762ccaf55ccc24b534bd275992741da2879458b8a52c458d749689916712348f21e6f213a4897e559e469b4a72d199b2c1433b32c9dac62e45d338fa1e63b0c5989d2cca52c58e2cd6e28a57acc52b1c31d66b1678b1275394bd8a2cc59d14ab31d96284b13151d5d84ecbc870f24e8ea954f44e8f2b1315872b166459968e98930cc72729da051f4dd272549fa988caf2aca3ac7ae82ccc54e8da96d051d099a08ca28e242ccbf3c98f7926e4e9534dcf27fda44ece5a2265592729ed4d4d4dcc7476571312747d668989521d3d44e5609d23d66a329caf214b7255a2d3)
(br 78
(br 100
(br 136
(k 8 19 0x11f21e8fa9c8f2ea9ea6c97a0a25db6c51b6ada6628d8395a5e4be4e34cbb32caf2aca78f9166388f26ccb8b8cb116baa5e6db15318188b125422867b3528aa8a0a9e92d4147914f3db89145154d2188916b324f4659aa3e2ce47e047947d31624a6a3ab6a63796c4b69799af04a2a5b995c895a074d21f6d5a495cb53123ea7d158a25b995e569509b44153d5555e55895996a79ac8f2db315553d5c847a254e665795a5435d20623ca6a3b1f12d53b15556d95540d2718a9aa8b0f45d4614f81a4e7fd551f4dcaaa6e8dc752d4ad359796723c47c5d559eb44b48a220887a0e8fb6c6dccc6da5e9ecac36ea2aaa8cb3a3aaea8a98aab0326f1b5c9035b95640c4da3eaa8f2ab28cc5688a32ab035389ea5f2b4cd1b40caead2516654295)
(br 76
(k 8 19 0xcb0d325ca3578db434975597608b439769ecd55d2329ba564663e6d25665a7b0d5c9ac2e6064598e3297c22e938cee66992e434368c242a1aa30da86abc468ca51a7c975c88b6396e770c71768990e9ecd55d43572619568315935b81368a0a8aac9b73255531b880132ebaa89594c61a890db658d33b9265295e8f204ae8490ee61176851e66a4ac5b9945ba3e7786902c512e4792d4f8cb17c8324c8f5d98e17542ae54623d8a314c7529450323c9133328d5e12e63a6e8fa0e8920d56d118e36cb731cab818a2a663f8ff63b6c732767f9b6a334cee4d46d93eab1fe86aed961b6659a71f49d073fd5ea7)
(br 66
(k 8 17 0x15ec515645a841ac924488934b22ac89f3c88b27c62286aa8d647ae44d91e5197628b14896d8a182d74a290327c4f916bb206af628772ac8b6b98e1b79d0c3ad3234d564ab90f75032a1d573088440cdb34cc231024a6c8f195b6690ee278c6795c855b1c8b50cd42ec8b6585db2c6a23a5570adb3166b33b1321e819e41ac8f555b75d5c8c722d1341542450ab2bd420f646a848b4d90327cdb2bd8a812068d90344d1b6b86982d08546819a425e1e519e572508d726d56950cb4b91e4d847906db1b69d9ff132868fcbd7640c936393e36d170de3dae54643c3d9264f924792058a2daaa9843152819a763accc36c871bd148ba4e83a8d5ed1)
(br 186
(br 46 (k 6 12 0xbb0c753897a82ab688539865bcbd8b0310d1dd1268cb489a36ae814c4c5d95669bfd1b51e1a236c79f9575ce2e6055181a842eed14355661976345361b45acb) (k 8 19 0x43d1b0624be1a9ab2c2dd8a4a86134c0c99aae51abc3f829518b799e0428e1a4aa841b50f28c75978b75463a4bd537f90d45ca125ac08ea5b94333142998dd7b1775710655a8c7fa1a68a2f0fbb9331764498a5c9b46ba0495168892548f35cb9284de2eca10f66197655996699b636e0e93a2ea30a132cdb89a4e28e2e3716e509815c54196ccc819b665a5e93a2e5dd5c29cc536cab81a5a499962ad1732cbb50c3e6a0315c94e5b95668c0d2d24c28d76a1638d42e462912c32dd1b2ae06498a31b55e3465a255424d53314e5295668c0c9aa368e9a29315719aa2af10d57535c0aa2436d2a14b69a21))
(br 196
(k 8 18 0x47d574ed032d240c932bf5adb5645a5b6414f46060634926a30698f9267fa06c0a55052ce8791695a06639ae2b29e9848da569eda5813fe1a2e52a0c4953150dae847ed24d27a4a8c44a8cb51688842ad968390330c8fa5a818ee659ac4369b592373d17613d4e5b9065e29aaeae4c32dca7068c7d0332e5e7fe4432ccbad10726ca72ad973d0ea2ad650e06986aba68a6c8f34c0969db163e95a0e4b4cb7fa9c20d0347441ddd7237a7c819fe47d72c72ba86b0c8f88f9d92624da253aec369023489aab6d855b2ca70da2aae4d10da869a2c522e36902755185d96f17156db31e0a4914e6b852b149794ad10fe63a9c31c954354e6b9a63e47c6bb0eae1fea72768baecd33b8db21c51a5eb730c1858a43a9497a76a08652554eab81840c82a71365a29c879ff0d40ca345c47da2868daab1a2bb30d965d)
(br 216
(br 36 (k 7 14 0x9b14e4125f2b2da86aaa294640a8f64d256c5344d6aba8696db883298a9697441d4b424bd5f557220bad6dc5914d55d346a2143716b55da0895eb495dc4979fed1574979feab96734d478f9270d11d8fa761de5a49b6ed218e81dc4d12e33526b5d2bb418c8c736e0b4d) (k 8 15 0x135a968a1a4aa243109a18ae20c8da344db4343db4a041a2519af694091a2a8ca4b5129a904869a218ed1467229a93516855b44c540984518c56d94189919554a8a8aaad0498e865e31e0a47c44d1b4ad4244d4ec714e96996db23e25e898c4810a542185967fc34061b9cbef2a8a829d93b95c0cb48c21ec5744b44189a319a697428441186f2d2adac8a82b48ab206eaa8c41224284d2d6ae45a543c14a967414db6d4c5ae8735b5b4a1eaaada1425cda441c8cbc21f2f30de4aab234186969255910629db224ec9b792e441688951a41964434d44611066a21))
(br 36
(br 166 (br 140 (k 3 5 0x13550571574d1) (k 7 19 0x12f4750532b3525e7fc355d0a1da8dbc3d7db6a7aaedc455d331559d9b971968d1beb2ab6a1eae8c736e0ba90db4355de49a25c55d3450dc090d204d14d8caaba68e058fa10a1e48c228b351feaac355dc0981315a3912e2ae86da7b715779230d046d89e9b7951e4619a90236d67416ba68d44205b6b8826c7c839dc933fda20b78f8d28da1e50cbd473fe1aaea0b6902921a61205719795f43e6a7fa0b59)) (k 5 11 0xa70ee3692f40d13228aa82a8420bc950a322917647d56d10813442a4d12f28ea28ca8ac5))
(br 26 (k 8 16 0xbbc3d451b4a30b7818ee658b4509bc36c7c559fe4bcff505426b9a2c70ca419124792a6b972508810a381aa67f9b7711798e9fe97b4468a54979270dd192b40c49b443ba54688c356f3a96a045a0db032e2db1b6811b69515751581bcaa241cffb4a32d115797a068790f99c36ee282db1532552b0ab97c36d26d25681d5c4edb6acccd0f8f830d64bdb0e9fa8b79724a2a6eafa5b8112d5195387a8b519a8a0a84d72e4d123e3b9262552b5c543691725e59550a7b81172499858f4d) (br 16 (k 8 13 0x1815a4c735c81a840b70253d2b15679bc855de6a25e48ea772b36ed25a682952d22e4a74a981645415655162aee545b563d7453ef2d4b4ac8b0229caf43ccb286d253cd6da5a56555557591a0969a38af2846f31dff0d1ad654aeb2ac09e6f2303795b429657526a4a1c897929cc22066399430934a12553da88611e6b3351694ec9a08b97da45d4f49518a5a25e2e8824ada52dd4969c892d0c6821352d0c6a2d1) (br 166 (br 46 (k 7 12 0x18a3cb6c508c2c7142269ae2a98ad6a046d98e6d57499a7a1af1f40c3bb2cb4a865ea38cb7fc3428c77bcaba4ad0d36ed247c5746234a8489c0a5447cff12b034b55629ca36291f4b4cb46cff5da32d1) (br 99 (k 4 6 0x5446dc7d5724c32c0c61) (br 180 (k 5 8 0x2542bccb979ff0d0cb95a7c1b50d575964995edb136579264be3ed1) (k 7 19 0x1424f4e4b6d0532944952344a8ca28a24062959babe829a43682d51882f045f2dc5ba6687eb57d2362572f4153b574d1abe7595bc8aecdd0f417521a240a6f424fc9746d5d2be136f3816a72218b79346e223e8dc3416a3ed15768223e8da0edb40d2b43535ac9e45b881518cb23ed1368b91b626a06c58798418a9f22cdb9a902224651a42d4a89aded0fae9a351)))) (k 7 11 0xcb285030ee6da068b9a3771024592a18b7781a56688b4ab89541cdb4161e43495345463fa6c81a2e30d2f45e566d9a26f1865b92f414fe4168a4161e36c7c6da5681847a0f1b44c97a5b2b40d4240dae1dda2c7)))))))))))
(br 140
(br 129 (k 8 15 0xad9a6c5a36558c5b5adcae83cac455a8d134f66a2aea2a7b35b5b0c9ba7244c9518f3d2ae6b5f2665b53d9ad6457e6e9e855ad64badc35d6e5598f5f2fe308ab51a7ac39ad3446946b3abaaca7a1bd0f2ac1e4ab5195ebf8852657225cabddb3eb1254b6cf66b4704aa72a161850adc8d25caf2ac51accb16a9a6538b3284a728c4e546b390ac4a5559629351b4955c834d26b128c58abc51922ab29cc52e5a33b) (br 149 (k 6 15 0x276559978357d5959c61acea3956256771f18665840a7c6f2dcaba6ec39dc4d1b1aa18f7116650a045597263a54d1a6ac2686724e70a43d132ae6a0346ce53da57b55f1e5ba6b4d50d474e73b2f) (br 99 (k 6 9 0x8f96683ccc99a3e9393587b0c25f815092f65a3e96c6c4bd77bc88320b264b56e4785095b96cd58713) (k 8 19 0x30c89ae4a7226c50c5369024a8cb34d3318649997131970717669bfe6a2c52743d1bb88bb2acd3b382b72d9aa0aab9971349d071a6ff46eba9f139516da96a7a6293d4b70acc93355ca3b88d33152d4092a1573332cd30955c8c23bc7d2f0af4b5a66299697bfc4fd3356d599d9264ce5a65c4e6a27f1349cff46ebab321e3fd0743c8325d964ed0f49d070b3a7e9aac6771f6990f27697c7e6629e2bea795ebfac6ce9fcec9ed041fed32ad6262a545a47f4cee29fcbe363fc1bcd31ed57599164d946539725d9414289b3b13f4d65e4d4811746f9dcb425d66629465d9069332e26d1))))
(br 92
(br 105 (k 8 17 0xa12b2a0a3b4543c237111a48ea8f1f4ecaf6d88da0edb51cb3a7eff5991f0ca990d49ec45618b9118192d32d032835925b615d41868232a5a99c29b42b2850d5110c44518c6d8b9111fe8dcb48ba36af6d94d58441db69e947110daa8a656643d451b6075d1865b88b267418b895a667fa2f11214328da5dc7caf23f4116787a6651cb5b61dc264db7b0da2ddb70f09cdf5416dab3458192d20650a8296ac499a8ab726567351358b9fe28c9b2bc8f29c8ba56839bc5794e756d8a3a0e53b6c3aa6ab6a3abe8cb173fd3240d2744c65a223fa066bc5cff43b444ae9a0fe878fc4cc3ec59a46d8f93b3b90a4384396f331b4a3578ce86ab721cff08b9add48550961625b14e48516f0f27242d146d81a5442a9aa9842adc8fd36825358625a9ba63414d55962442dd54d7f86da6a46a162f0d) (br 135 (br 109 (k 8 18 0x368c28199642d052b0f66190e1b4613a94a4ccb441d3e23c96caccb11f0712a41c7d862dca56288727ca36887721d767911f4b5b90c4f64394a4c82a77d5066a68ce43a9242da7b45e6a1d5a2aed854d3c8a44f8ae3a986529320a6c326cb72ecf2330ea869064a9a2528f49b90389a0e659414463e44c8326c8941d1f11e4fb2c4396e52b144fb449da228faecf24710747d8610e9b27da228ca527d9645d1f21d761864f8eb1118b03186cb419446892a5f4bc9e5a55066a13966499becd495de85562242a0f5a28ea0cd4d15565a16d9cac2bccd495a69949c93258d8344c5dcecee998a323cb74ccc74283a9dc8323c9b29b2b9693b60d6325683b0d338888360d332dc4ce6ac7a1ac38f9bc5b6b2a0a5a534a0cb75a2c32d177334aeba1b445c2847d76850d54d2661a8d) (k 8 13 0x2549f13b519fed122e7f93e1bcff47d1120da2bb04d97647c4e5a95a3e88b1c5da865ba2e9db5c4f87b13e836393b45da26bc0c9aa5686a8e31c8b27d2b96a2eab834caca126a9545e764cd0d4ad3b8f826eea4f96e4a9e49ca848d8185f54d4a92b8fd644de07754be22c311a588b112b938969da8c2965f134f86b2c53b0d19793f133d8c721a68d0d6356d3b7f83c94241cd44be069de1481d752b45d0d22d86cb)) (k 8 17 0x11b44d3b1ec6898e9b09a92a9b81a369d93588b0c31c926145e66a4ab0b7d9c90da685153359a2e51a1a1bcb70df114ab0cd706f4458626d6ec79b89c90a9bcd430d3b89a5683a368b9bca691aff11b11b99852555d186bac35174aed22ecc729ac3446be206955750daaa848887f96e58b1c8b2ce6a4e54d444ff36a1a0c79a94a5bc4c68a1b1b0979633543666688a5368871acb163c0c8dbfd2e332c28dedb08d925b75d4ac46d1f6da567f2264ed432c313aea4e95a3f5706da5713aeccc576670324e81a827f83cb5b414286a4cc351b2d)))
(br 68
(k 8 16 0x1138693e8ba06d732c21c59c348155b1c8188d2acb49e5412ba1de765663f05598c753b54951666394e49ca32825791f65abe88aaa46ca396da5562d2b329caf08892437b4a8a36aeda611f32d11b4aec65a0689b1e1e18e95a068895e2cd1f65aac36c6b28d6621d76d318f0fc4b4427b1744d535644d8df5d5995925e278ff8990e456158e30cab4584c58e81aac8989e69234da22f0f5550516625b2f3fd8e43e2f69408ab33ac334d592b269dd463a161a4f59d1b445ed28110b0ddc845ed21bebab311321ed2aeb1d031568b16645a0663e14558d2469b45594d619a6ac95934eea2a90b0dd484365aa0a0b7518ed518e459aa82a1732a1)
(br 52
(br 156 (k 8 16 0x25b3d5d56d228eaa1104d5105508652858a6a9059eada256a1104d50de96a1e508a1ce8a1b6b14da1142929c414af36b147118e1426ada5396d61505508fa22f0f414a162a0428282a1ec72068ba56c35090f28da6414a162a54819664a8d32ad6d658254b3e75adbcb0ab6c3d7d16297d7c44d8f05113beaeac2d0440d2b63cb5420bb2dca73ca5a32953515430f25b4116687a5e1946f89a2f05628628f30f57dab35) (k 8 17 0x535055d44d73aa68b7879748d17653a14b68d3504b3a68269773a32e224aa842cc775095687a0ad503e915962ec311145d534698f2cbae87d3692a57487a7b176b84aae2c294d446bac70d34a8e2658cb34e2297cac34ccb5473a6765e1c67aba8d388c5c61a824a90f3fe9a659a61d4d3254e232cd3bac354236c812549f31d0d0deb72e286994a725e9b9462eca76d96686a346392a14e5d1c57586a841e4656d98f05628a12ac5860ab31a687943171268292e55a1ec76ada43e8e230aaeb4c8f1f4711949522ed758a1a236db4aca314e36cc7434b737c3c65254638cb0562e244148d5992d0f259cd4456296299))
(br 76
(k 8 18 0x156878b382b2c8323c5d986208124553290f1a905474fa6d06d69a1e5587923441acdc420d740ca798787d195a655ab335658cb47ac4699564f60a46b5422705639aaa7059a666394a5bb6d130c73291b3bcb52e4d444e6b990f24d733711419ad746d996899143caf28112b86aba40e241e4bb19497cb5419ace61e474adb0e9790e566ae5dcd421d572ee6b5d1265da060ac50af6d9260aadb46d66638651e40b1174d63894e354f73a28d3d2ec9a41d5f4122257d7c5786b20c711968355558a2946b316636946af11f49eaaaeac22159d2cc71a08518ea795043d372659c83fe6693a3f550291c6aa9ed0465c4ac459d3b998db2c53da2aeda61968f98942aecc72944bcdb1ed965da3eab047d041a87b3962497d573a23c7ddc90ab18783f8da639470334d2b49c4bc4c47c855d94a6598e55865555630f46e5ad1)
(br 172
(k 7 15 0xc55544acb740d5345cd35098a8116d50afa589b462aaac2a7a22a9b0502286a6ac3edaafa0b355042570f30d556591e55936598e2256b72bc36ac4114754a90259b0c2cda6bb11b4e4712162e46e06d721e59a1acb508659af050ab659ae58c3cb75281fc57ccd6928da65760ab32065db5daa2ba2e2db4d4a1a6c158a79)
(br 156
(br 20 (k 7 12 0x9da2e829e42d23cafa82a054252eb443c5d414f22da79229411e57d415426a896a0a57b14a140e141b640c3cf282a8205db6c3cd3505052063b9e54220a40966c55287957da55f5416acd49ba5a32ca531cc5878bb28cb32bda6d1) (br 12 (k 7 11 0x18a1954335058b1ccb30d426a98a6d0a3355055098a81038ac5a62ec9332cb336ca32c556d1122879b632cd730cd5314da2fa82a8296b14415663ba866a1865d8daa10d46da1e50b150210222b0cd73152a32aa994741176d34b440a8e11e354b4050756262c3da279) (br 4 (k 7 14 0x1054088ae0a6ac513532935388d74d966b10cb558ab34d6627ad32ad7662869a8296a1e772ac16a6a7158b4422e81b14da1aa5d9870f4146dcb4d329cb39a882a5ac5295024dd2d2269ea661b6b129cab3f946d3173205766b52d5898b0f68810b152a79) (br 36 (k 8 14 0x7fb42a0a0aa131443c8bc159632c89a0ac3282a6adac727bc12fac0adb99509aa20ab37058a6d0d75052d534cab6863cb43325d1e6da58c3d0533ac2d05422850562843c7d50db5416acd4969352ee0a06a3e8aaa32069ba5b2f1fe9ac4cc2c154214f0f34d056aa040d73a40d1f444c7314a723eab9b8b14ac51c0d1f44e5a196bb0796597d8195596ac4c58785559651d4d8fa0696ac4a714689a7a96acc8f93d88aeda6d1) (k 8 14 0xcb35cc335440cda9fa562826d5993e08ac56de1496ada1b695df49fa572d5b4db99082ac596599425b8b336c9f6188bc14294bb2ddb70f28430d2f8794303629aa285a7350d303551b0cbb5094a29b0f1b7052569aa072d62a041bc8791481619ae1263ddf481674879158a9515e628b4aa651d05562cf1b4ac7f44d5728e5a1626bccc1d52b4f5625994f7b28cbb69843ae640aeca3a767fafa5d66a25f5a4d65ab13161ed1)))))
(br 204 (k 7 15 0x284d341428682aaa6e444853560b331414ed434c551cea1ab6dec5594269a0a14341416f66d0ff5591a12aa1355a62049f254db82a8c81a7625542445a26ac3c1a6d13146d9a3412e8db4b55159efa828c5344688dd0a25b41545556851d416c226e8fd05052a6a7df5615b5311716d91368cb50d476ea34cdb3451d888b32055127d2b345ab69) (br 212 (k 7 15 0x65255a2619aaab0d5598ee1d52aa11422cdaad30b729d8a2ecc5689430f2ba14ab39a93e4a89db15b705171615615752b5986adc49eaeab09aa6d1aa174d550d762e32c1be0a4192e87b14196e25b98a22a95b62568baeec335c753152a214a121e96b161a136b123e65aac4dd1f4ae9a388af42aeab0aba32ca32bea2d316262c3c87cb5a369) (br 220 (k 7 15 0x54454eea43c9541cd134ea39d1272677d9ad849ac344d61f6d474b6a1b5507fa4f355c462b4495ceb7a04d344ba42e775a86d045098b310ba10a22b09aa2a72d4dcd3555416153d5eda20ee59dc4b0a626d2049513d69a1ed18b8c533ab6a3a96dd42125a85585116d8a3a9ea8a7acadd4212ea855861b69) (br 228 (k 7 16 0x314a523ea1156508db828d132cc3699fc529052acd3187373f8dc4c5415091a28450b55a645cdb82a8c575315054246a0b571a25294246a446d92a4eccb5d96e5390345d422849f6a8bb504c568c3c26cb15851f4c469cad664a84f66e87a0b5d27b7118c6d27c812562e32c4b9765b9464c4ff87a0ac52e240a95b635ca1282c58684bf3b415850d5b55d17197aa6a3a7688cb469a5a55cf5a369) (br 180 (k 8 16 0x34d3641d628fac22ad1f4b656b32566993e6ba5465846dc56632c9e0ba42a22a113d47566d513eba2ccc6284d505d58511356ba3568646accda35d3e4bd0f415024ac5c5988a5b9025845296e9720ca316e1c5612054b0f12da68e2baac305629a621e55b2d62db1115998a538db5793d0958fd0556aa8af33a5d67aaa92ba6ac44f63693a3e95a66bb6991b0fe8faac53c4e5a111aa95da0aeccea5aae9adaaac4c587b4462887cbd4714257996ffa6896b5aa0a7aa5388752948799d705ada09ff4d428a7aaa9ecbd5351d4d45eea33abcb0b41656c30d) (k 7 13 0xd52bcc32dc6a9865365e1b68206510b0cd71d52a256aaa12349792a6d8db255223f8ff518c3afaaaab117369024f92a32e6a2ea4cd96b0b15b7050db28d6657976254a31fd4225689a0ab36ab4c10227c0c95619ae5d99627650996bb2dca76293e35c9f6a8aaa82bb315a30f))))))))))))))
(br 106
(br 105 (br 80 (k 8 15 0x2cd174349f0645ca32311351348da6a7b3904192e51acd0322c812e9351969a13255862b3117bd95d666d287c0c879468b0b73fa1e9f3e87d1ff5928369869e43c828cf2b345c8b204fa2e8519e5399e91a21e999e469868f4273135666a5651345c8a4085a5192e8fb712b28ccd67a26a7f9027d1369a282b730cbf5a4b9868b9469244685cc4ca3564a72acaf2fc5c9565f964898685bd65132c4af2ae062acbf4593e85) (k 7 17 0x8b11a369594f5052fc9ea6b274ad1b44e764eeca2fd138fa06b329c87a7a8985587a3e8af9e9e5132765ba2295a8d662da8ea8c8f91a8eafd3d8b9274ad1b45caf22f1f868234f21e935264fa86d64434fec690eb4a8b3d44e06b924c57a3e25e062243ba64ab07f368fa9f25c4f93303079aeadaa687b6512e44c7d6628e95a2e8989f45e061d4490f54db294d4763eb34d8af5f92627d4eb1)) (br 130 (k 8 14 0x31536b729caf33ca32acbb0978da3e898a75d89316586227715347d2355d508a0a9a5375ab693b2beba8d62853676b2a3e6d2d35d58acc4c96211f4c94258ace66314bf2dcb1162bb8d89c91aa1265871709f3fc5998a8fc6d32429395889b28cab0fab330a4d509863144c9428ba04a0a375d143712ba8ee646cb32aca333f99b1c5a519a6a8a1f4559ea3a049c0aa2546f28cd355d145cc87aa889246d1347caac4c74ab97962449a6aa27d4f5325351d29a996287d1565fa241a63657da522d1) (br 135 (k 8 17 0x3451717e63962172539a2ccaa32f0f3592fc5fac5764ec4ed11a8aed472b24c434869a24f9e5773317e28c992862e08b50a3f2b4ce1a4ad0d4bca34f98ec30da2e4bf30e4c516bb26aa0b0e1a4ed314d5991878758e56284bf19d8e2af414e53b47da313095a1a9788b23626b94f9ae0faaea1ab933d464998e2849711e9ba56a361851a8450912a52bab9344d75b93747c5c8d663c1c1e57251a3c97b45564d5592563ed7450912479ae55d356303) (br 140 (k 8 16 0x89a562e606791d451a068121451d2f9ca8a42b449d9fe890a3225665c92f68a642c450c4e764ee8e978a710351a5e4ee26b908b2ccf242a844cb14665655d4f241d564af1a5d672b19a828d13becd6c23fc9adb6b2929f44ae767f881966791866a2c4b2184d9408b92ac8126446cf2b1185a2277131675eda2b893e63c6c8fa7689cac4eda22c58b033682e6367fcbd132fc893144ed2f3697eb11683e8ca792fc3e8ca5397e30a6440a843e9a2b91e89922481a6a31f5aa12569aae44f946558579e532d126d34133b8a86061744d09226a666a284593e850c0d120f33531d6208196679206490c4566069d9fe89984fb355c875206990819f4751465d3cac5a33d0934f54536636142b389a865053d999595351b51d1f958c52e6068d) (br 155 (k 8 18 0x9d926bb4bd2741c444b4962b38bcac418f6a3a765b899599271b0b35ba5e345354ae771307922566c32d25ca7218663a62d9214315e445ed2bcd745997263cd4813e82be5e7f8d944e6b4d6149acf49a2d35d4e42cd036c9223658e9ccf4ba1fca3124850b328d033c90342da499262605319aa2e7fb661aa115e5196617d8daa69995d9ec5c5f53d8ba272b4fca3a5ea9a5689c357e8d206163034d92640cff518932dcf659ca34be764bc9e9625fa6c3796e4f8c69dacc938d85c5359e9e49aa1a8dafc9dac6a361a5c6385894aaf445a24f52f8685987f4dcbc9e9745998e6b25e9aac49f942a38193b4464e5353b474bf2c63e2fc63cf60eab) (k 8 16 0x1853143a932aea6a2cd3545c8b22ec76a5692ecf430b595f66a4d534819668d0a32bcb315f0330eb213e3b9e5b1544492648d23699a157226679236854c6d30d06b626562cf332226cd4d760f247cad8645c6f51cb70f6a996eb311d8baec9330e3630e764ec95b0e0e14246acc9aa5eb2ac2a6a7ad125e619270d8986c87b54cb7598d1434b749c6ca322e46e3e97aec45d5d4363647b0ca9986978c3869654bda24bd8f1324e5b88f96e5cc753d68abab394d574a5564b79f8a58bcee82136498d959c6c86b0d3b1665d9869dcac61c1c24f414bda22af418698f13b4afc216562ccc7222d14363621b334ec575669e91d638d72ccbf4f61a47da31b0c73463631d87070b92dcc74189e962b931e0e4789ea0e58ae4b731d3626c8f47d0768886a9b2f4f4b159c0e82ab))))))
(br 98
(br 150
(br 129 (k 8 14 0x4697252e2458b1a9994699214d0ce43128dc2a1a6894a313695475a5853b5453fb8cbca98a7da499625199ba362e2b09a369151408e68db253997d344dc81c19728d8a34cece4dd1b6d88d434a5345715365f47302a8ae2585515c94254d6107d5cac2519e4619c977132429429f30c5cb6c3c87a214dab18c85c933815c55164cd49b8b914a5cb24a12354627c8d26b2f35846ae4a72ddb71111a3c85395e51a34b12e6d20f2b946d931d) (br 127 (k 8 18 0x2a2a0aed8b5ae1b13119366273505090682a32bb62c575376b89b1c82a26b30b5a6d8b89d0c25f4386897a86a141489d4c8363966cb099465663666b3b0a589a86589664ed0f4cc27c852c6e234a5f373b8d926ab93282228d53535428fe63ae45ca8c4ca4aa52ccb14d832cdc58b2cb313b3bd8c3293713c285a4d9a9b02b5953b1cdd8b59ccb366ccd0ec20b19ad0cb8afaa6a6b3b8cb6c09340b0aa14649763aba2c2a52cdb71b) (br 135 (k 8 19 0x9c8c242c4c4c942c32c242b2c54547555996155d59c466e2ccb0aaed6e6e2950299840a6c5323e7723c4dea458e14324995296e58afea62da4726f99b0953664a9a05852a69da27352764ca6b5d5cb6c978a6a4d352dc5d9372f33e261368ca5f13a18a52c49aa15b62e2c2cbd96c726eadaae0c2990c236e2453ca11a4e3692e485a08db50cc3a38c93666b0d1394db16ad9169d8b72c44ca95b60f4692d28ca146d5db4458539a9b5a2fcdb619715889bc4c79344b12fc9bb6e76153d4a869be056153d631b73ba684c59f2dd3e4db6d672fe232b) (br 141 (k 7 14 0x5328e4b9b4bb113414bfcc8bf408a12170ac715350d4154519d68a1d7d3751d19cc8b9c2b6c1b6419b47f32569528c74c94d42b0ad11b60d242da499465a21892aa82992e51963d745f8db88cacb08a7c4cbf4be830d) (k 8 16 0x435534d4b3345772f0c797a0a99b2c4be1ac304cafc49536834dea6618bb5991dc19774c44393661d4ee62eeb6a3a8d186c9466d654cb9434c74de665051d4fd3541519a1b6c46546999535bd379f8650a540afc5b8e69b17e8f464b49768c88d295b299cdc325369a8ca8cae5b60e647afc9ac65660e69926a852945d994535354294a8168935474552144ba7c2852687272b4a325cb6cb5b3c828aab71193675a1b2974646f0b4bf20cbd8e313695c44c88d42d04649b33586c4c6d9625fa8e1326ca3468b242fc6fabb0e5c95fb38ce5b834da5992e4c9464a13666f3b2a2a6a733589a232b13517e599a34189a7727)))))
(br 134
(k 8 17 0x2678a92d643c973692068f95ecc9135c95747d3245cff44db2227992568da26d912b53e9a98a827fda543371434acd751e064d54d899fe2af716457927e57a3e8da8e7fd352522ec0987b8d14a2cc55d9b86cae32f06ca6e36365b1184d18f9ff4d030cbe9b59574c4cc6d218d47ed27115eb4d348da2635972790af3c8a52bca1189543ba3e30d5e61a0b245090a6c95f29a2854d9a90b132373797a8e169a6b249956561495358f861d7cdb4ce2e46c2ee365998699c7c5a5598fc4c64a841432f4c62699a2f57186afa0afc51a3e26c93364bf47db64bd3147c3bac24bd37436582fdb265a3edb30cbb9993554d5f53455c61d8e9a9aa6219e8b2f9593310a8f9960c91957d286eab5d4db2a1cd4a9ae22c6cb2869a98cbc979269baa24ce3e65d062604ca96e74d58545153898ba358f2294b99785ca95b651cd6070f)
(br 142
(k 8 15 0x99a26c32231b059c1d176cb6c8d9a240d3f45caae15353465e27d03346261653534546079539465ca3426e592ec3123d35205724ba15b61e51b2dcb901eb6d364b96e2e5464fa152ac92768fa221dd1121495a6689a3679bc879d48c746f122648164444d1bc8a14a6a349a98e59933411634bd3344d4e5b96663d55b21074088aaea36db2549bcac6d924c7b485b947171dc53a5440b4453b6d92bf0c24cca30db89a4e8bd5caf3c81fd9d9d8ee30e3e3099699cc92228c49a4461c4846db68ba34996c8db364c7b488db448da559305)
(br 62
(br 130 (br 174 (k 5 10 0x1532349f2c4c326b571693c9a42a299ccb12acad33b0f236b2c31e6693a2ed9) (br 70 (k 2 3 0x4cee34d) (k 7 19 0x792048cb4497963712b28ca733508120c9c932aca94bb12a9a98ea728c4c886a619d5122d1b3d84ace5694649922ed94f8d213e5ba549946d862549f194c7345637d12a409064cd316d98e8bb8226519688994666a4fc9cab3353469bcd0b1cca9a5453931d6745d4d4a9192c6e22fa63ce5599a94d555114d5a3bd2323469ab8ac28b91731d4d9c89c9e4919ae74ac892c4ad2588d21b6599a2794c9b36d))) (k 8 17 0x171345352266d95330cf28ddf49ca9a8d24a9ca9a5f66b9d132c49b25cad35d1630a6aa135a98d2619637d2fa22d547a0aab9364a244cdb4d4b126b8d0999ad34ca1b2431965c94e671729c9541ea2d2e1724ca7335345710479733551cff45ea6348a32dcb9619353fd637d0b0b22cca4b7d5cae2bc9b25e4b9366aab4d74b8aba12ab9265399a9ff4d3c93929a9ca2e979fe791849146c3c22cbaa7255c8fb0858d8572799aa4aaaab246cd97f89b98f032571f55c8fcbcd91729ba373b2ae6cbfe9a29ab8b32aacecccbfd1a08f2e4f30321f572aeff366bb19))
(br 70
(br 182 (k 7 14 0x81d355d2b24469a45e735f22e47d03cc945b8aba4cd2f1b71744d7f5525eb394689861536b9264bb28db6545992cf874faba30f2f47d338186da04a31b6b923e2e7fc3c13f9deb571a6aaa5366645e5f05) (br 166 (k 7 15 0x9bc4d071771b2e2aab2c8c97e4b9365894620e89a9cb925c5fa6c6c97ea54083c9dd1f24c4d444613652a46525ae91f4652f2a35b58d3324a8fc1d13b8b6c8da3e57a7e8885e5813ca7e4ceb4e0932955c55d8290744d115f89feb4955c55d8cacc60ca744d5787a32179aed44af9b971204957049b9971326f1b47e5ea3845acf0f88cac8d90f9792a46d2b43d535553314f9baaa87cbf5aaea2303) (br 190 (k 7 18 0x126a3a22bf1398f81e52e519173b47d4343e4a9995954541574a0d4e364dd3347d1ba391b88850cf230c95510bb8cc6d337fb6c36ca36493b4cd1b5f93950ebe13b36636a9a66bf1b25cb6ca39ba1f17132aea8a389199ca4a43d378ba8e4955988cac265399da2303) (k 8 19 0x43ca99337fd55451534167369159554458b87fccc87a2e9da232547caaad2456d91959a56818ff4455927288c1503990db8284cbfd614e6321114e6a67fced1340eaa1935543d19a28b3236db45e8385047973391179cad2d8ac238d0545494da128acc654143c47db705309391c4994956713292cfc40c5d2b3ca54a0ab243e8b710a1a4acb4cd1b8ba2626c9f30d134091744d1644d2a21f3346c8dcecaca33256d8af13305132bf46566819375a49db430f466575d232c4a8ac0ac2ac84ee3264a73594170a184252c2794aae24ed0562559aeef410f3fd024a973896c481c46aab895543d19a297192853a0e92b6c489b3172ce8250499cec8bc9d2b22e9dc96bbad))))
(br 166 (br 46 (k 8 17 0xb2c9144466e29a9922c9a2990aa69194325a23fd372fd199a836ce645a7e95a077109b6da7eff1947f97e9bcd54a7914e5d8932aa226ca0434a728c84cc14690d24bc645130869164c91892b2fca330cb346db21b2a530c690d2b336a5443c9b9fe63c4d1b233035b84bc644a9a34112b0f22651afd4e3257685087a2e5611d7f2558e4dd5514e6196e5190ac916ea39871981a84508a13490a248aa2d3532d2ba9329fa733746cf2b1) (br 22 (k 6 11 0x43c5296657afc5fb250512224485d6a5420cbf8c895829515659335057946a0b251942b445d95e2bca3204a5194b18284aae4bb28cb1879391251921442b657e08b308b288a94b914695205926d) (br 14 (k 8 15 0xbf2e463a06a120682abca52cc5c9922448532464ae48cd175a950f26c8b930914489b230892429648c8d94654227f199b9195f86ccdd922960b3521e43cbf3266a325fe2ce8282d74232815050a08abf4894ad10509e449164b9624d94e66e2c4a32e4951024a8b928d0a6ca5c4b93e4295e5d9468325681a86322cc194f2639a2a50f2812c463a860a14adb28cbb30d2b2b24990e6d9871b272aca33135f86da0689a76a2a2c459e46595b464ff44db681dd42c5b6585714666a81d8e1e0ca7fabc690b220a94b9206689e4812845293e519727fa55926d) (br 54 (k 8 15 0x15350c649429a8db2ee3247d1982cec59db636cbb9dcdc6da0f331a26dcbc8ca0f2b0a52e4b3accb16d8db50cb32567e12f4ff5b052fcc9a9864cbe564dd3b4952bae848accbb294c968c6c99a6a4d467b1d2b50861a8493ab8c98f8c9415961671b172a9cfe771308da0c97aee798c911254811b2a5828c725542254d164bfc4bd693ca72c49b22bcc328d922c4b38cc0c4ad72b098e31c58b6d031570e1b6a1e1d2b40cf232cbb16d6054a51962db196458aac714a58c0eea162db2c32b40ec70f) (k 8 18 0x6497edb31cb340c818a1325058d8f240cb3b18bf414c99f95e81172206bb986a9a04f2b48b328caf294c9308920906d9e632a089564a1e2060a3118e9f9722fd193250f3fd110f30540964465690c5025c92b3c9148c8c95c841c648fa3283a26bf1033cc3c6db2459bfd112a64cdb69fc15020f26cb126263264a0a81188416d24cb12aca32812e48a1725295e59a04b3ad1133fd0f99a328193740d0f9da4a43e575d1132b2a12c27f9e489afe3230ea164450946792c2bea73512a363879192e49fb666e5e5594e431272491865798458e1ed98296f40c3c89230a326ccdcb18cab63796a6a35364cd4578796a539505694657e1894c8f2b4a445a522491860a16e9924c9f2bca316e9529592d1))))) (br 174 (k 8 18 0x464c924aa2c5c5846ac48e3414ec4a92250962408a13250a3278a327622c4422487932541564e221ec89e54120e7fc64bfb0cd4aca323884224b12b0a4a450b1ba892c4ac3050a13445066ad94c8623891731d033688d8931726e8dc0c2cd03206d1398a73451e345fe8da65253c88ce74d917746e2e63a06a140846702264c9a895431146599b52a4ec9ba1eaaad3532d28ce24aa9923fd898c9ec89879265b665a36a2d04504f2649a50a14279143416243cda55913746cf255dfeb4c65625d0d25197258942464d9564c99a88a1c44982899254b12841b33789a5693879214a183935819cc3c8da50962491b13666aa0a2f452828ca0b1b1b6689664a962ff092b492514292cfdb2c72e8f443cff4664a2e6c2081cea15b117f619a8b9228a11260a28c952a63da828516e9288b5191740d427901a60a794caccba4d) (k 6 13 0x28b1751d3b4d50744c27ca1c3b3217288a4a34a72a15a6ea2e469b19614c5694e4f30f22242911a29754466aacb2498a22b4ab25e4695a762c4ac28d9594896305))))))))
(br 82
(br 134
(br 100 (k 8 18 0xcb28d7e55984ff2ec9e90f99850972bb1fc81a264ba362ea1e619791b43e8e4ddfe9ad344485d9645127aa2a828b984bb9d061558cb24cab5653d14edb28d5e362a15d9c445db699a568dc940a325ceeb923c890455ca6c89a36bf12ea730a64ac8ba49428974509734d1882bdb665946bf2e4c215f43c5d97d352d14d5c65e96e753545cc4ab271c095443d032be5e604aa5ed338d92e5a5915c68e9a9fe23e96b6d334ad1b928b914347d176da568dc973a5054d494652e93d2249b254d7494e21dc9b2fc412553279) (br 92 (k 8 16 0x151ce89b41282cb25ea0a845589b22cc72ecab32d4216e9ac4d274ac95c5c674286d2bcd36823c91b1b5f8b4b02a0a34a6b8a79283bd2835129aacd8e1e04b9b65f90479ceda58d11f4fd1ba0aa6a39812076997d953596a14a086b41052e5fda65f2d1815661e1b58196aa28d11b5f92e558416b45fd44891665a5551b4142e24a3a62a290f45a36968659e4878c4610a443eb2bca827f955472831ba682fcdbb2a9a85d8865984505555f95646a17122108fc3d1723e97afdb699897c3d2d95865943414b6372509a9428524f551894f57da0a6b2da88da23655aaa65946beafc970829ecb4c299) (k 8 14 0xbf25ca117e5595150a1425f1346d7e7906eb790a6d12f5f98446d1f514991135fd84284791663725a090345d2549eaa196539ae6daec6b9b6b72a2c714d89afe1f5928221412d32e268dd05555f98446e8223e96d050b514c8d2951a0afc8d07724caf28d7e68984237414b57e8544e243c91705d494853cd057e226bfaa8262b2c6d135fd044cd2745d7f554c846e82beaaabf10a8314e9711b45d2f4d57e679e66f7923eaba06508e2344339658d95e96afca1428898db42a2ebf3092f5045111340d0f97a8e7fd342057e448cb2fd423ea146b99632cbb96a7a711415451f87aaa2fb4196d84f217e57a374d45eb369)))
(br 150
(br 104 (k 7 13 0x598935f9633909333e72208a218ea488a8258ae45965ea0ac36927ac910344d1bccaa243d0525ebaa9a88b2429b490f2ae7204a9ece421273754d5255c98421d7e4c9121b4994ba0a649541aeaaafd0325c835c8b233ab92bd6d495556485947d551f53285) (br 154 (k 7 14 0x3640a4419c9424e4b24e4f24284ce04314e47918572143392645d445716c91f44d936d13238902428c22c86d902bf2857220b81505926c895b234355c4bc9f2c68761256264b9b0d4edb9d0bf15481284999c8b2308f2132889b46117e309357244c8fa1e5cb6d2b6c99440c315457212eb93c8c244d3b4ad0317679186727d) (br 184 (k 7 14 0xbf0f45f984812a22a83254416a147d4089ee04da4f48b40cb32dccf30a64819e42831346d8e46d3b4fcb0c4d6611f184ba4ca9c9b2cdb695b6432cdb2fc6540d2b4f4f22fc42b1c8144da41dc8323c9b29c29105b61d4388b2851558e2bd3e81889b1c9f40c8a4f4dac9) (k 8 19 0x4f42da6d899ff99092a7b53172b350e36998656753d8982c50523cbfa98d959a871b237332a70f1b23695382a8313ccb1c6c825d964d9af1b0da2ac4d8e9f139262bf32b3a4e64a1feafab77d5a67a50d1f23cb3c79414bc8da0b3751c23d551f6a70f0cb29cb3b08cb23ca72cc7f3b8b12cd362cf1effccb6c364ca92a7a364c74cc4dd36b0b6cb0a6282a761968313cc8a0c4d3b93a3f3f172649622ad3723c9b35cb333d469998e222b926479324db0317e9e8ab9b52740e76a6a8f2b19e2ad7e17e31c6cb328d4315322cb35092e5fa0b136385191e53b1d3e47c4948546956b923cb31725b9669b16682d8497a268f9395a48d82afdb636c31eaa32adab0955d6a631349d1f9f8366273b51d1f9592f44ca30aac736e0681))))
(br 158
(br 104 (k 6 9 0x2e5691fe2d291a0aacb49418da26bf05d4895149d134cad30516935ca8ad2618d8cb28d3393a568ba26c9) (k 8 19 0x2a62ccc98b9379f9b71b1b73b27f130a16399f0311a2e86baac88afd0518e5f9748d309222cd3f4ad033c829b89c0b229894d57d8945d7d9c917b4c14a6b22c4917b4cdc62559a9ace565698bd045ca6f0336841439105b2649b44962e4952a9fa56819e44a97e910e8ac9e42ce7288a829b8af4ab646254d444dac91254466eaa992b918836a8481967a0a4e839feab1123cafc36b248a2ec1393693381545893660aa0c6d434ec9d9b257b6c6ca77130d99bcacb3ad0c72fd665195646cc754c2a9b3175d841497324bf8dc5cc74fd96192acad3179da263246d2bccb061648c45505d41d4e59ac24cb65b62ac2cf133722f699598918f3781dc45866ea0971585310abbaac3416c961536b2675751c51145d9335))
(br 62 (k 8 14 0x32c329428b1a29ad8d511355c9765bae2791395c932224c22e4cb35cf26cdf42ecb1177355c4953c90bbd2e29a9a20c339224991ae79366fb9d06116489364854583d194a13392b45cdb254f38d1b231ee2e086121479265599ad342ed71254f230a34207328fae21e49998aa21e46131c999a85896e9525f712b2639329ccd69a6894d585310f3354e73a4e56926489364156cba99e4b1be8cb1851b050c23c9396c86798e6ca546b98f713445c8c23ccd69a1b461224793679a225051ae792145c69ad9de895aa28db3cd731c613645452ab8a6b4dce91b37) (br 70 (k 8 16 0x6da068bd54654942bca329a79224b95f8b91e59e2e5b264a5443d076d8bf5995521e818b93981a57991b222479364c94a8c92255992883a26db2cd03aadc4aa89cac35519732188366f281ab355b883cafccf324d917e2ad66449ae6c9852bbd04b9b3413250f273056d86d5c4958b879224b959889326064e5459582257e6c99e364895d840a14d95c86d65b6c494953c9125cacc9b93b4de1e64a232b40e9bad1135f9765c99615f1f23ea1a6f0744c5057e65c6db64e5995c53b4ce0649656095648b332d73250653690225c5f9e4b93652b390d9b8d862e04dcc92adb45dff7d0db5d8819b4819b6815c95f11e8fae6db5a41e4916dd542c912b35f8db4ad031034469aac9b5716494d1c561564893660b6d) (br 46 (k 7 14 0x3cafd691044cb126cad2aca8b0528aacb24d10ca588aa6c8c2208a8b2499565811e4b6b64b25a5593648a364c921e82db4412b220c94da2fcd72c4cf28499132590915f9ae2aa24c9166d94a8650f4614145fa144890a990c242b24b4aaa30ce5a2142288ca3cab30f644baa722ccf26cab3050f26ccde6b4d) (br 166 (br 30 (k 7 13 0x2fd0f414325b224782504c2950a143d021663dafcc93092242850a04b3ad21eac9b29b9933519216505324c241522d105c9a3411a36917268d7cd7558c72c45892a81d05421a24c92a88ae44aa85924dd3557d7e2ce6dafc9512ab335cd1828c723edb40e1e6d) (br 22 (k 7 13 0x2fab4afd0517264b82950618286144551565933520a6490542b444a8953460a2e4994449564882c7c8f2ccb4967a0d94855f88326c8f254bf35d61878b93644ac3c6cb24bf26485da8c92fc5052b0fce8329a3051725f9af0fb6a4a6d) (k 8 15 0x89afcb4c150f192309220c53918491e0a541b705408bf414c9308594890542eb41961e184ad8c33956465a1ed98286110ab9244d99b8952e461214d964cd43099257c64882855c9329c90548b4416681ae3131e4b125431cd7899624aa0737508af1e4bb36ca31965d8db5c9a341558d728427db6659463fae4479ae50abc5c90625627c4c7750aed9222683a7f3757c0f2b4dc567495b629f1b44d8e4e49168d0444e6f355f8b6b6a4aacc49a26a0a6e1b288c6e729a91f5c5356591b4fe66c711b57c572ce7b5057e59b6c4ec8fa87334bd92d1828b92c441936bb0b145b2cd726a4aae2552fc4a9b6819e4959b681d8c6592a23db681dd61e6d))) (k 6 15 0x3ca365c90b1741d131139aab2a2888d1559b4b2443a26c38db44eea5d97e2e4d7324bf3c881ae4bfb1c3c988184e24ca2335648c93c9116cb12b4ac22c33546eb21c5612a6abde569a296305))))))))
(br 74
(br 104
(br 142 (k 6 13 0x147990ca646901955b24b90c9192a09a5564d9623110534c51aad6e2ad0744d1b6a57e448b746c8f146ab64961534aac45727901969aa2818bf3c91234cdb2fd92550695b98e0d572612f291) (br 62 (k 6 11 0x10317d2a822aacff3c8854c91926487a327934adc4b8a35587f1d5a6132348f64fdf4bec44451d61eb91a62e4994e4da2650ab1) (k 8 16 0x206b72fcb4ac4ab24428d6e53844da4311a499588891a4c22acbf488a327caf192b90c9a8a829946455c7f5b94627ca35c93333ca355d5e35d7e791465591934d0534912638d35c91f5f984225568298e5fa449b4d222b294359c8fa0a3295a4a12e63972ab172829ae9b28c24d5651afc8f8cf2fe36959a681abc4bc42a24692e6d24ed05c0a72b1a68c4aeb414452b49444572116ab648ab5f9462cf1b4ccd34ad03578448d3694e581415634dd691f29abf2d23cb4d0f095aaca3a6b273a11f414ad251391e491a099215e63c7e0a7fd371a504a2c652b1728ca232512b2e5564d8ab639462aca35f97140d2b57834da5396050558d36fa6d0c9184917f857bfda693a5635c9597e4e5ae47abc8ca0a648ba691dc47a4d118d89baacd328319818d71ac9340e273d)))
(br 88
(br 66 (k 6 13 0x17e8198eae86d448d2535736917231112349738123291172349327d20a15ea0a06651a4972acaa8c572449331d) (br 72 (k 5 8 0xaca326d0bf504db394942d8653488face328797e5d10316d567d0ba828d31d) (k 8 16 0x7d4748d6241c8a3590ca5082104451468fab91a44650f4dc9ac14c4d042fac2a85572be0b3d3689a9fc8b13d8c9b4fa1653d5345f942619ae6d187191656d965379fe06942b946ce40ae8d195054495d8c9422cc510a2a13484694235082a3ce5736908c9aecece4a0da48ca0a26542466d22d2a1132a6b122cc17035d36831cb9b4830d42ab95f059c9b67a5a4512e63a190349359c8a1147034d2335d368990dad6a9b395a51a8e8940e5998caba349395a42858e5fc6434d66690db51e9a9aae59d0692e762a0a4b7d14d50a32b48d2145735d368b4aaad32ad050699b572a13e8ff1b55d5344e676605694f62e7fae45c9871946a3a310af2fca1368b98e9895854d2e55918882a823e9b4504da5d119264da8d119414db3d9c889a24a14649cae6d23d)))
(br 100
(k 8 16 0x10d47434d462fca12e85e65e7fd345097471868a78e91b8112e459725f89334c8d538c42e66a2baa72e91a46e3b5115608b819a655c3440d330f5571d5391a61895a26a34351b36c89a9cab5f89acec55c7c8e91a9ec4481a237521b255c9e4698f2434935588b34c63916ab508508a106d358914d4c6f22eb0f626bad8b3230cab18c4440d1f1c91f23b996e58940d310c93d2ca657208b1e586a32ad7e6d2c6458f228cd755936116c30f21e6364589b8faac89956a35f8ab07a939fe55cf425eab819466da267fc348d53b649aa2e63867aad421269aaaca344c2eb6d7e28c979a6a3a232b4fc51b1cb7a5ea9cd5720591a702b48391a4a118ae42e5568994251afcda0de4cd1f1b4d24c8a331c518f4298b46d358db2b9451566d6786d28cfeb926a8b8fe6dafe3a85)
(br 92
(br 142 (k 6 9 0xc31aeab2342066db0b1247c6da68b719555102188f4679e50a1031e8ca6126a329b48d4cb4c57a7610a9a88932555411e50abf) (br 134 (k 7 15 0x17f353fc8faaa364778780d5b71f0f2b7a090fa387944ca19a8d97fd349a87fa1f2f4d4bcb62b4d069a210b7a09ff890a1878d343e2e36cc31431b43e827fc944d54d879a602d9ba4a9ad4408512679e440d566121e8243d5933ab2b1236d6b2de9b4145ed215669a0679aa840d5687cbcff0d35b95643d047a16e55902d328c5bc0d42850bf42942468a136846d65a0afc1eb4b0f554c299) (br 70 (k 7 15 0x144590d42064114632879ae5fce4448a36905b1dd259d8b32fb615363e1d4cf5786ddf53d8190f36cbf889e49cad224adb3fc810d440a8e7fa7b39444f2251ae2b97e24a8ba5e7f9b59e3103110672b483ba06889b488ccd0f1fcf24c8f445d86818af4ddb66b8b330ca125caf698a15f9541038d9c8db44d03beaba5052745d2b1a9555750f8892b1b75303caacaf6dd9d5d08b6dcfe9ad9) (br 62 (k 7 13 0xc218cd4853fcd91866c9e43f9164287551aaaa10f645a36971466d90a6baac288992163226a8bb0cdb35cc7366fa4d5113648a3a89a98ec336caba6c3c36836cd5474f54d3fcd61a4c34f4c23f8ead3) (br 158 (k 7 12 0x508f22ad3469ce41863250a65111fe1c8a13a8ab464a14ca72286221a6db54d3f4ae9a26479365119a9b45f8a336556698b4a6a22119506face985614c88a3a8a8c95034e41dcaf30a0650a6511d6aba3d) (k 8 18 0x3fe32c8b64a10c8acf355f632a2d847fa1e50a33250878c87a50a143c87a50c445081946702990d331d42aaa828cad215e95a6abf33cc726a9daaf0f25659a6ad3309191846213f19194a12a8d30d62baac69204cf30c5927cd73c9191b74141cff1b70f6c92f51cff4d5112d227e32328e430a6a889442fc9f1641c9a665464c2032a1c0a64da0f263b3c31154a094259b648f966611474d632b4a8250a2213f1935c72289b43a0ee2d95e33d35349b41e61e5faab1111934cda311a65f95495a6a852325fa1e695199ab645a286aa84da9b6c5052f6d88b671b692d742ba5e22cfc26b1c4dcb76188aa99134dd0f97a8e88cac7b4d))))))
(br 142 (k 0 0 0x0) (br 80 (br 99 (k 7 16 0x2ad132ccce02b2eb0d16910346c93225059974596c8c446db23d2322641d464d90f69a5515645a2651a144ca329591b4ad0355882a2d1b618ab5f9b44cad29c8a76c8d27d0cea8a7e2a6b32fe361a5195a4310e43d26421e367fb65562825fc6c5f90f13458a8a7f3795cf46c97ea0ad243d55565410652fcab514c8d30d) (k 8 16 0x1b4552361163f9231b0de8ba6aff2570d0f2815989123e83906af55b3c0af1b204ab43566d935c9e89dc6ca0cdd334c51f4bd11819590aa5d0993666e47956329b446556409f48cab33d9a89ea3697a273709bd754d51c3c3ab4e560d9194b2bba6b3d2345666b5d8b92555559534d3505691a4328da6ca661ac329a1873b4cc9bc4cab9a9110ab6c94f4d95844e9b354aefa1a61ceba55cd53f1572b369534ac8cab3359e9334ad1b34c4c97430e36699b62e26519156a3a2ed94689921eaab648ba836986afc2fcc3194af4c8d235cbf1567fcf49ba3655a7b5d1f44ca4a5fc34f233cbf30d221750d35cbf4650ab7)) (k 6 16 0x9dc4d076d90e4995e4191f55946bf1138281c67b05555411e42536d5d1163c9b41e9750d5facc41c9b3c95612b46cee4990eaf16686a2c9b1fca32ad7e87b0ccf)))))))
(br 130 (k 8 18 0x36afca70ba34869164da3e89728ca72fcaf4488fa36104c4b023c9343dbc99d5b579d48915e4798cd348fcb42455e6d13e96996639467d4cb44465314d6da45cd131d354c4fa464a9abb69a687d0b0995b51467d5b5a3696265a0f3698eac4195360afa69345d1b5a245c5fb6c2e88f968dad144b2499a2644e6a3ea5a0da3eababb20c8b05d937139faa245a8cab32c6b571a6aba3ec6c27cb7899fe8d8bb53cbf2acb8c6d932d6384daeccb2dcb69b47d8ba84574a76da2e18667849956bf33e7e47d22b330ab8911216bab6c5d4219eff51c930ff4ca73171664597e67cfd628d) (br 100 (k 7 16 0x2e4d72fc5d972a728c29cc26c8f2990f3c52821b4d94cec45c8d42fd46508db33d4e5d12d46f626d932368f2364439466ce24979b66cec55e7128699a5693a372523e1b71f9781865f634fcd38996725cd78d899946af81d348d94d1e6d223f890d45d23e3c9c41b60687ec525a0d1c184794c86a2e8491e4579864a284a326d2535ce317089aec9b50946538495974334cbb4cd5eff) (k 8 19 0x12f96b2c44db6a3ab2bf45c22e5a2ec894d9664b8bf2a9b251cff0ff51ee69f8d34aeb29b0ff4da5c50666af31296a827faac2072d2fd0f5165e8b84d92e4108449a0ec50a2827faac9729c6a0db8db03370a732d7f132af0f10f6dafab5d049b9a6ffa68db50d1b0bf4d95e4fc5ca9a6695a4e8bcbc99bfe4a10a414f559724215594f6827fd4532b917e9124c2e6a23ff0248892687625555d6c861e1e3fd819bcbc3690a5cd069a3642be5bb11a4e22a3993335922e7fb653234c1bc814cd7e43ae424aa2891a64aa1)))))))))
(br 105
(br 115
(k 8 16 0x1071469b47dfe558b74e89daeacc9f847acccb2acc3518b330d0e4aaa513176579665b8a2d2d3d44d521530710b254a93932d3b2b272445524e92ac71524a84951aff5148f20483d7492a556652d3d4cc814dd45959251b51163b242556e4cc1848f2acd27d092892a49ca66b0a7596282b3a7f3347d1d2a69ccae0e142895e4694644492a6192af43e8da1f5524084b4faa94490a2cc9ca8cc70ff5598e54b2c5995e61c1d3a2a454a15920da8920e89a72bca757a26495a6f071925ec952ad10a9265969389592942e3)
(br 106
(br 113
(k 7 17 0x7d27cd92dca72accb22ebf2bc8b84346d175b9965f95e5503f8b6519f5175b95e45a140b3269433d0b4aa32ada42aba22e9399e6f3fd234689399eaf2acda2ccfa990651d4a19eadaae8a320682984fa4694d45c8d428a344cbf36ae416e50ccc8b465257fa4e578a32857e28ca126e2ebd0b77f94e4ed4546e4e2f4a34162e9d)
(br 129
(br 101 (k 6 15 0xaf1bca194247a7d23023cbd2e48b89d1e6a9594731e470f12b878de45adca3a273f26aa3aa65ba3695c1c265622dd7989c7c9ca46b3a3f17) (k 8 17 0xa5a7a58cd45791a4c8a73705baac993b95f2b0cf5595e5f26e6b1631f1324596f1305b98e7730c63a648b9589eab2a5cd49acfd1b27aa5cdc63932459872b8394b09f3ea2eb18f8cf31cbd26a4f682b727c4e91ac3162619025ca648b89a844591a4c8b7204b92f45e96e2f53583a3f172648b50a0c44d2b41d1f30d175b9625e90f2dd728906106d3c8b7439f43c89e8b5588d4c95e0f24eb0c9950a3c5e9625788b1629ec5caf5ca6c4e9721b28fadc5bc1c5890246942cf31cfa079509f4bd276f233c95c1ed62829d234bd3786ca8a57d1d6731d3712b678f644d57072271f4c85068ea1264476568c9479ac1d162d65d9ac2dc7d5095e4d93e469324e9e49ca6eb3a1c0f25ccf5392f51d126d2d8b1a4e68a638da4eac62eb3))
(br 127
(br 92 (k 7 13 0x1428b1427d2646111699a4a3089eda57d2343d496ba2baa3284afb3af499946248c2464da234a15ecfca0aba465794cca15ecd40f2988cab49b6da5047dae8bf469854d67a1441526d7d0f48d2857b1726a9ba7a9893599aba59cb71468996f3315b52e6737266c8cd51fa685192e4dc5ca5ccc4d62ed1a66692675b53e8626e93a66a32ccb126e9bb5891a66bf2c56727651a1e93a62a1d664b0d) (br 95 (k 7 13 0x42b653911a89464135162e9664697a29a98ccd41868b8b0a469b29ccf50d2f62e92a848baba1e9359e9135e95986ac46382853f35a685a0ee579b566415458b87aae91727c592cd5d4d4328b67a0c29e941514db175751a99) (br 80 (k 7 15 0x1139a917615359e9351f6daa691a868752048b9fd3ab31662c8ce8693e47b2c5a67aa69192253a8690a6cb1c4d4fa4087d4f9418689acf62e4364ab70d92748d4362e2364a1548523532af27244af24e6664e4898b93d464293ea4abd) (k 8 19 0x15d4f445a6a8ba7458a4d0d0b29aa2e86a8c86aec4eabc8d13e5196e45d3abd26a588164eeaf8b8b11f58e4589f5da6418582a824d3684e4aa3c85aaf1dccb9e8cb47cfa3030523e9aab283a7a7913b4c925690f2b49a5390811c532378fa45ad7194e8638de8f87988a75120c245cdaaea650d4689d264972326907d4c86d124794653d4f87d4ea1acb2bab6a1a4bd9445d3a86c7d621468d0f5195eacc5e8bda3eb32bd328f1624e94657a1a6389d5e87747c2247988a3e57a748d2728caf48f88d57a65669b))))
(br 131 (k 8 17 0x12661a8461a6c4154b4f5135c90eab19e55a9c9d17eb72c45bb2c4fcfe4788ea5650962871728ccd68e2851f366be234b14fcbf23c3fa3e47aac63a98f61027d1347523ea11428fa74b15b89aa848126a992341fc7d50ac59eb30d911aaf47d664f59e11aaf5f986538b32347d0fb0559c57a226ccf44f5365b95e792ce8fafd722fd2552c95969a5c744d57e4d1f442a3452d41605b25dd4b26ed33d5085a47f3c9124caccb730d3a2743ea7a4e9bc39174b74d5631711247840ab25b926a6a82d94648ca767a2ba9fa6a30cab8ea86264660a2ac59c15322154d4744ca7465abe8b99e6d5884cc5ca15fb1c44cb11ad1f448b28c85591e8715697274b745caf5984d91e27e9b2dc932bd176c87d428930f4c28708d23d0e6196f135c892d1d1730c4badd7e2e4691871913d2c6d2ac9418ca7542bd) (br 139 (k 6 10 0x58a84a34ac33c632ec9db3962a70af2e44fa8ab1c1933ba89f29ececb15e409864e9625cc1443542235325897abf) (br 141 (k 5 8 0x4ec5193eb723ebd2828294733e7ec759c6597b2b26633cb731e830d) (br 143 (k 7 12 0xb929c468b1868a15e98ebf1ac4d52b5f9623e91a4e942284b1869e429d32589965cc143e8da8e91a5893a31a6cd04a74cd6627cbf4ccc35e94727cb714258b3cc36385ca9ab0af33526b594ecb0d061b13) (br 135 (k 8 18 0x18e8310d22c88b1eb2b3cac13aab6393e18e7d4349d5889f5bc4c6393ebd0b1a3a7e26aa3a2282aac519432363a1a273231629f13f135e85eab7474ecfe5d9130f235a4aa11424fa1ab14156e2643890635a74a12350d57b2c5e822d464e8f2c3495424ca0a8f0854f96e518c714799aea8b495425882869a9f0b491b1c3d5748d4cafc0d26cd743d534bf638c74e9052fd3253562414b12768890e9d4f91a22427f132fc299aa76d95a4b186a9c2dc8733cfa21d1a369434cc4dd77a6aa33b0f21f543351379d997418688f0854797ea32bca12c57ab9) (k 8 16 0x143355053b2c4b327c50af49193e9d9864fd3baf90da785393e99cfe8ebf2565e9354c61a29d3e4357f27048d966c97a4e9bc8fa38599364c91e2dc9d37d1cc3bf82249d2f68e5bb2ca14f850a47475f84d5715ad42a1ace9597f47a789ca8430d2350b64bd2ccbf9b847683470ab51c6f2dd965e8a12f5b3239fb1c2babeb65663658e14ec710a3caac9f2ba28d4eb32fc1e5665fa640eac75193e3cb0d4246831c853e93e2ea3a86a845f96653a1b3b5889929c4d9422154e93c3572cf)))))))))
(br 94
(br 131
(br 127 (k 8 17 0x2ac7d254a11962cca12a51699a4a28ca9152a126cb332cfa28c59a54a9309a24f495142bf1444a9d4db2328722851c953312b173441e0daa1274a91465987d22d25509523310d4c999a24c5331f45994650953250ff17346a62046d1c44eaee891f4a9c489faaa9ac5c50c94d1b295c999a24c6e2b5925af94b8b8a344c68b6c92dd46ca56ca237254ccd145f5a51c9ca4a93d957157c9ccd736196d6916a324b672668bd2cdb346a61427d5acdb26b331966b95f17346ee6913f8b84f6a66da87175754f988a5a87179ba3e939532d6672166628c9fcce4a8d11f458fa4fd558b9314ded62ab175c53f4d66613b3950d3749d334d46d689594653992952b1) (br 139 (k 8 16 0x7f284d1136a59b695afc99a7a95a6a8e8a1256bf2d29aa3ad19b850d548facc3d96e4d4fd6b1668eb46a68123a9fad66894335cb30daa117ea9248972c4a327ea12a4ae6044d2728ea4ad11dc6c8ea7ec0ab2b293d47535b0858895309b2548439712a1e943811973f0c2d19c8db0faa3888509966d28ca93664a12a47d314967f411364a9b6c92350ab91625193f605555f8b72c4a3658a922dae1c4a330cb74e4a950b1c34a3a6d8b9254439b65a52a8912a692a4f62e4d1428891a4e247d961bc772dc7f2bd469d) (br 142 (k 7 15 0x1472dcdb0c31f48b086d242844d4741535690fa4aa14c2b909f9a99ad04a0ad34f30d724906142ac2248a246942590429bc6b98682dc9864593d44535d2aaa1b4a34691150aa4458e229a42d04510f48d5c9ae59b6417c6de4cb72568250b240da4aa747120592d1) (br 136 (k 6 12 0x21c8528cb724a68b6c10b25308ab0f5555a4a1458a13e96349da353266b5a8e6d8aaa8caf68ddc4ce8e1f48b28d566da3436d1ebf8a331cdb35e1e8f95e284b923d7ec3) (br 163 (k 7 17 0x5353128442892d88b130ec2a6c6499a9e61943392a468a66a9b249289ae7cc7f0d4632e1e4953147d3746db25553599846d334df1e8fae7532e68f91fb3b6d7123e3666303272b0cd6fa63d4b5cd1f23e98c0c8fa673f21e99cd79a4e5694cc99d2cbaa36a5a67132a699cc4a9d8f3a17331464b1b62ada36b7a96cfc95359e82ff3a6cb1f3346d594f53f2262eaeab0cd6bb41) (br 166 (k 6 10 0x50d4b4fd3d47c52ea6aeccd252671315399a4b632f24e579224a9be9795c4894e5592dd426c4c34e63216f333445757cdb54d9335) (br 169 (k 7 14 0x4c57913a1ece4892a4aeac2b3a969eab319179ba952d88c39ca8468b24509165f91e23c9d6891b29f5b5accb5b88f3445197e9eadcf62b6259166586122cd149ae449c6c449064a936509a29d23d0e11e7d22c95146aca969e92a6126c2c54b9fa3ecb11eb3345562ee98931b1ae4c5ac6b3345b636c4b1b53d162aca7aa111e6db4454afd8741) (k 8 18 0x40d5d17254a3256d4f9ccd4b0a7ab29622d299d2cb4952b14f430a5456e1ea7c4e822275d40c8ccd5876b09dbba1e9b8aeb289fccd031635857234992b4a72b3a5426f5d58d5b878fea7a7f1305d1c561366ba9a93181cf468a8cbfa0adc689166191f2fcadaaaa1c4ca1aab3126e4ea96a1d8e82db0a24e5426491356c5fc6ca794b46d3d98a4e43e26ab14398a26b1b6caeb0e835f232baac29c89aa7aaed7c4feea93a328da7a99a6a4ccd9b0dac8c95d9aa7a1c662db1395853d9aabac3a0a4b59))))))))
(br 101
(br 113 (k 3 4 0x4f97f1724a9ca5aff) (br 135 (k 7 14 0x98d066636dac5bcec68a9eff48d471164f91a479524d90428323638a1a3249a7d237f87d3451e27cff3fa8c5d54da09233d941519744293a8ba1a127472baa3c8c81c5d8e44c92a7dfe3fcfe48cff4944dc5daeb10b75c98e7fa1abf) (k 8 17 0x2628da67412ad1da391d91b1c4cd4f5ad1d48d8eb718e9994122d339fb5c5ba466389ab1cd1a3c7c31d33a3899d056e91c9c5198e4ed2336aea41844952baac25ca233d1524d2322688544d542e4c2188892e469428aa4b48d549f6ba1129f152b127e8d08514482284da419f4a6a724507d368824193a5311a9faa6612c2aea8e98a724f555ba9068ba78b127e91a4ee1a8c50e5aaaa322c646c70ce638a95897f7b9284ed3d4e493690ae419fc929b5a2ff276162a3224c91e94b5ad3b48ca628c51a1c4f93651b1cb73482cc9db48b69989363ac448ed248d8e4fc6f99a1c4cd3a45844d2d33499adae95c5c13e7da791e27cde50d1306fa7c8c8b6b96e44cb73463e0df4f1629f47e2e35cb745e7f03)))
(br 136
(k 8 13 0x159236bf4f46385bb463e2fc28aaa1e9ec5fa3451b0e2edb1ae344d7b38d126d4621447986af2dc9c972a31129f25a1491a47aa4a15f861cad7347c4e956d126e43a2e63a6c5796e54afdb70f0a3998bf8b8db2fda217e59a2c599f4599366108f4f4714e9665bb46a636c326b6274a13f87b532289d136a597e85156a313b50d5392a3d1a2848f19c8511254942bf28d3eff2a631a6ca1cc79e91730eb231cd6a588f26db703)
(br 141
(br 113 (k 5 8 0x11d9badd232fc34646afc9d3b126549422dd3e5198e28d7f17) (br 127 (k 6 14 0xa12ccbf45d253442c54b6ba3e1f6264a936465614e5696897e85091c5d254cd4346566509434da9e4ce262349f44d7ea327e35c9b2a2b33e8db2547f2a491a8e4a17e4ad4c6927da28f) (br 137 (k 6 12 0x27ea7ad6b72d6c336c575335fa9e8fcec2a4c93656e5fa7e93d7c8f98e6ba4f59266b097e8f98e30daf4d27e8f82fd8e99d74639b29ec0d3fa0d1c5097e2fd8e4fdaf1d) (br 109 (k 6 10 0x23d3f2cca0a3a2de8ebf0af1fcee12aaf599064b8b32dca95fc5c23e6e9f90695a2e23d7ec717e1a2af478f62a49d5b98f1f) (k 7 19 0x27d6b1bcd12ec0fe6b2c4874e87f4a9424f9ec5797e5493e50adc13d4ed2e618e34f13b30e9f3751c30cf76f1766c92f3f6b842b5cb34f8856355e0f661b5d2b26ca163a3e0de688956193e9db5caf47d1e5056b1bc59c5cd15bc0ca3)))))
(br 146
(k 8 17 0xbf3445b8db56d7e5088568d4c286a66b9a286d0c5f9524a8d7344bf2a4af2c50a1868f14763a6cd12fd463656f230aa91abf3441b4d9a5a869db5d0a18edb51c5c5091a254b93097e5484bcdd1f12ad7034acb554b519235725da6c6dace4f95546562d11524eca9338a651afd0a184255ae2257e51a14e20ab36b6c9527a4a9fc6d92b0f10a5993e4697e50a8c5fa7a51aa51e15c519a49f142a95bbfc2162e99a5693854a8cb71464aa15fee3)
(br 156
(br 71 (k 5 12 0xb738d4f1f4639ae87a769ba468fa0671d0471946d121ec3) (br 66 (k 5 12 0x36c954652b2fc4fb44e308b36cff45d72388fa2e52a22c7d4d84ec3d13689c6a3) (br 61 (k 5 8 0x2a5315f9430f38d130a32fe1e45db62833f53d37898d1819c6b7) (br 56 (k 4 8 0x5997eff43d1338c718b3254a138d3a309b2b7) (k 7 19 0x4dabcc713626d8e4f8a95fc3c4fc9f48d8e5fc4c9b93f898b12853626b335984fa55195fbfc7fb8c12e2fa7475205722e506226a32a49f23e973e81847534aa64e87aaa98553c9758682b90e5194a895205665f92b45c549f54213e611728ca542ba05a23444e95296e24d971adc71a7aac97e6d8309a4e34652a17e4d9530f1365fbfc95b8d4667)))))
(br 91 (br 176 (k 6 11 0x40cff11f899fe81ae4899fe8f1034e9692aa5427e4fcce264ab5c37b8c44b44c4af2aca3215c9f2ccbf14cd17f9b68192b3fdc74d) (br 181 (k 6 12 0x44cd12ccd70b335f2e3fe7a35e9e68dd48992a3fd666887d45d425d1ae5098e7129e8ca5668899a55136ba14e30bbccd2d31dfe95a468188cd052b54cd72861f4d) (k 8 18 0x1feb3284d138c44a32719b271564464d1898d16d8db3fd4607ab94652aac868c4d59255ae71a145f84acbf87df50d26b3731e262a2b1a67138f85fc3d1f2cdb6284b313da993e59a2ca9ccdfe8182166696976ff7193d36d1338ca368d348f91711243a3295a157213f1345d3d255ae16ca343da27182fdfe9ea8e95ccd1d38c4ce1e96a3e81d048fb469b8922e6b9c66889d23c9325495acca1344e32e95938c71a747199261364e24654f4acd10d189b5ce34292b65cff464e32267f9c7331fe43e668b11d899426b9fe71d3c44d3d99a3296a468f9c74122671946d1a6dfc43d233fd1712ad72ba8ba872e45cff9e8bba78c910ab9225a231dc651c99a7e9baca96bfd230accccc789c7c54b6c35f2e5ecbba79425fc3d0325a81b8e9b75))) (k 6 18 0x26d8e23c8328e9b43acf0f4fd37227273449727c4d986af2ccdb047a2d72caaf24d4952ae664ccb1a793350bfc26d5e4b89b2cc957f93e87c5ce3))))))))
(br 74
(br 131
(br 142 (k 7 16 0x791b441432b12f6638a8ae2b0d14429b457a0ac7cc946a9049f169e9e46d2a6c25450aa685090b514c8c726a9ba3e8511f40f32d8953612654d18db993f81ea682184857257598ae4a88995347d1326d06a9d5c97b206c728d538911722c9d1b542274612829ba4e855c96119e50a1471274f247c2ea3e95c0ca12bc8fd3457a068554da4538996054228479216ca14ba799f314fd2b8194b36e3ec9) (br 158 (k 7 12 0xb4aab17535350a146986236a1c5d354ad622c702af05ca34c38b905236b22056b325592568ca6705a9a9aa38b3b1c98a4adb17317a08a1324b92bdfed9169132388bb41989179ba9a8ca562c4b92a66b03) (br 78 (k 8 16 0x1ae7b0ff638be3fe2c6d17264956871c44e5199a9fe30c619667b21471b9a842acb7a08b723c8a1c56228c8f61abc2dec24d52b9c935344612e8d130d1e1e48938899aa73526668cae9a2c2a6a721f1ae29cd75be2c6d14c649a25d1a2539668f172539a25899229a173b1f03e916b92c4d16d98652d3f46d2bb5935626beac8a72dc710c99aa3698d76a616e55d0495b0cb114b9aa368fd4f3a4e45499259cd69a038df61e3f8da4d51baed068e18e3fce45d214715762f03) (br 70 (k 7 13 0x11f4fc5c83fc9abf30ca78f89b28ca76cb6c1fd0f3654d9caba36e6e2e663034ac64925265722a4578f2b5b64c924a4cae6fa14e399425ca645d172539925899c50a8f7a545690ba4c946a90f45f57e619925cb645497279d68d91736528503aec5c54899d34995c9622a4d9596bb05) (br 166 (k 7 13 0x11b226a18db8196b9faa737206a5a7f1f494a9ccc60542285035488fb027d3024d9c9038c83ca32c32e4b1ac8c3232693028cd4d93351529c99258d1c5397e6b868b0eaccad3f504a9cce3e07db4ac2c4cad414e6ca12661cad414e5336c94130cd9186679b55f050b32866e54e4a4fd53999338f8a12be6aff) (br 54 (k 7 14 0x933643c9526ca65890b124ca11add46da2e95c9471093509a23649312655a846cabd810b934683031984d6323c8a2b935ca9344a1324d22e4a12cca92acf614264a64819756151c5cab264cd505495875d) (k 8 18 0xcf2fc0c66aa0aa2b4952a1142a391e40933829fed926295a6b03051916931fd722acc5942678feb93c89ca8d1f0cf03494c21415a505b2a0650ae4a742842a8c49a06ab6881e4a14163e31ca181df5522e49b264a7142a922eb30549729cdf44517683531425397d6e4a15498747414ff6c810e8530b12be8eab9344a9085414999266c99e795c90555479548852a44293279688b92a5426906ca8d726894e266a15595223640b647f28d6633105548b36c9eca99b668a0663da54dc879a899cd68e8ba0ac3de87740c4ca84a95883fae4284cf1fd724c9e49ca4a61079114a172569415728515651b448783ca0b1f40efaa90b9286822a4a12e68e829fed9152b1ce84cebb4108f9b281d06fa5f45a22acb530a9bec5c4c9a22e95236b39becd71a7d)))))))
(br 141
(br 113 (k 5 11 0x4750db2a06b72cd3b27d1721a54afc3e91d2346d5c952cf) (br 129 (k 7 13 0x63cdcd726f4f4fccf15f51d454fd6e2dcb35794f57c98c7d8e51d4347cb36789fa8ab748cc36bd0453caf51dae9f8b367cec284b350e8e4ed13515431733d4c5ae9fc7441936598c32e5ae3891d4293713e9fa86d727a44acd6f17) (k 8 17 0xbf26c9f32461a8c589a2548579fca34ce76b2942b72de3f8d67b2568685998e67a7f4151e3e2e73f30c564fa5f9870d509b22674d2755d06d28e82a798699c348f97ed19d93f186a7a8698a7f655ccd14ee3b1314224a9ca8299d344995f3d275815ad132275d6386ca764fc4c9b14257acc6c8c2d79f8c0ae49b35ca3ace5794750acc59d619eababf8b8bf28a3fa673b1364797eaf167184b916e8cd4e9a215391c48f4ec7da2ff19e31ccf3fd1e4dd0616f172cab9c76564ecd989895d349d4363e16e7fc7c45d9e8fb644c8e247abd6611aaf2cc5353d235325bae423db22363e5790a8eaa45b95242ac57e4dd2b23d133fcbf0b12acaf0fa9f3fe9a4ec7da2db)))
(br 146 (k 8 15 0x5ca64c743486adc850c75189dc356ed70fe2fd5e2c5265363e45d3f1e5421f5390ca64942a9282b28f4559e4615b8790d23b92650a64f61aca11424f956579666d5147f4793b2e434952c92bc5498e3ca8546152509734d142589b45357258936509f429aac8c2c6d04999e5722e4795345d508a154c350aff1a2434d1a190d346a616268e0426f3e61a8f1f0fa5ca1ad991850d74b9194509926cc3451a362e34468abc86a9aa17fc3c468af54a46689b2e3) (br 91 (br 156 (k 7 17 0x226d14acb335cdb43d0338ca3aa4a3a82a12464d4c74fe3e959ae8b97d2fa5133e1e2ac8131e061fec70f70f23e9dccf7a71889a9ad1153614ace3ce88fbfc67c3c6bace9fc0d1738f1a7d162308a14ec65415525d21e7fa2e53d854ad198f88ba3eb929cee45f024290f499170ad423fcd75785ca9a5494253c3cc78184157254d852bce8a971a7438e073d) (br 176 (k 6 11 0x81c755d1753d1ff4d0f28ea7a47caf4769a4cae48e91f2be9a5345d68a1a8514d45e3e71a069d2b2cca0a8c862b4903565194eac443d173fe3e21e619e606476ca29cd114e5f9a25d264caa9) (br 181 (k 6 13 0x10f3fc214712661f3b38c879c6931326da3b652bc4347d4d5193452b87c0c9daca5645094e6ba673b2bd658789dc3caf918a0ced657f9c643e074d) (br 186 (k 6 12 0x11f0fa8693a918af595237f96521e63c7e2631d0f819c6ab1fe879c681d6ca68ff21a68c3d178fa068b1138fa1e8195edb) (k 8 18 0x12681942a91a48938c4e9c63c8c271282d48588a74ececa12beba71aca27681b3b5d38cfa594509771a2e4a138e1a4ace38ea14308851e4a92cce33e90338e7a8ea644ec9d9fd339ba7e63937436ca2b3335a4c78f95b2d2465414192b1f4a94fd3256e673b13f9dab6416571f1aeaf233658791f0d2c7d7254aca57c3db60b1aeb0e61cacd74f491a3ad181859d0d54eb655c7c59ea62151fa0cecaf595fe5952b40dc74d1c67f95e344b36391338d469989bcec63c7c31e3e57acaff23edb18f0338e9b8920644992718c9464e31e4613885d38f1212bce9c69d2ba719f58d14f4ad72509c70d1c71d428719f4819c73d475320cf22532a0a673b1339dc4c31e3b6536caf21e57c8c8ca271f0a730d8795a329e94531da30323e57af6b291f4d676ff38e9b7f))))) (k 8 18 0x878857f87a2aae4d92a4d138c21562549a21e5665c9c67d0b333cbf16254c3cff38e9a5d05793eff5f966588329554219d721730f3fd03a6a346c9fe89917819c73d17210a4cae457acdfe958b93452b48db615e82acac68fa86a1450a765d1c4992361e27a8ca848691ad934468cee26718b312b49986b923289b44e321e7f9c67d21e71e344faa67fa5691a2671cf44ad1750a36722725c9c67fabd652a46d9fe469c686b66c22870f0d72cdfea39866da733321f1913b9ccac9d8af7f9b7234748e8959a3399d93bb9acb1338e9aa3)))))
(br 78
(br 131
(br 104 (k 7 16 0x7b172931353d82a22a3aab14e599746594e4755e32d568730c7f986b5abe4cd3f4de8eb68c3a6a4e95941465399a955505358ba3ab1111498f62c4b350ca78b95344556256af44586a3053ae4ab2ccc38885c9668f29e3e81b6c4747b3fd9713) (br 84 (k 7 13 0x2dcc730caf0b723e2218edb21d13818dbb98db23ad2c163eb91729b16e7f8b747855c14b136e3eb9a0657acc2ce96445039ea26a12265896e47b5c4b8ff2be7a15f4b208ff52c9e15f4b43cf22dcaf15e9782832c5c9922c5b9567f9f5625ad473fc978994ecb) (br 64 (k 4 8 0xb78b8872dcab538fa4591328d86a1) (br 174 (k 7 13 0x13d5a487206599e461917b49a463967192e620b331e47f2224ca8c6d8b91116e6181236a8d1363888a648894650add6626b594dd4b4f431d1d5ba8f138185057d9aa368ea630308d98a3a9ea6a4d5595153d82c45b6b90b929cb3ab29ea858e819032adb6c9) (k 8 14 0xcb0656589959936b116695a1e43e0643d5eb9192aca8e7fa3aa10490fe692258e3b9162dca34756630c51a5699a971714552d3d45c0ca5aa630c8f51a26c70a35ba2eb309945cc38893f2da98c3e060ff4793653e2c3ef6495e963edb5c92b21f033021f7329c939348cb8c832ae4831f532c727a3e9424da2c65a3e81acc81a3e59936db58830cab2dd1751a96262b935e0a89b1c898fea598f0310f6194655b6d93350f2248d24c851a224cc5c5991647d1163bfc88a3ec3099888c32663edb5c88b8ba38a9ab1116ab24c63a2e3da06c35088fa06b92bcab206a132d926d)))))
(br 136
(k 8 15 0x1465b8e2a70b75c9dc8307b28d7261a6c3dacc2bcf661b445095622cab5393748d5b14e55d9c65e0d460faa918e57552b98287918eb927eb216e51cacd120c4c9a23458645a3c9993768c7c63a6db70f15d5c91768c6c2e5352a4c722d962a4cb8fa6e2e51e0a6548de45ae5361375d4d46daa49f5994b16e46cf48728c531f49e91a8b5095327c4b9334d66e8bb6ca9b128713999a6b3d68bfc1868736d8e15f3750cb332c9f8ba7e5643454d9bb6e1f03)
(br 101
(br 129 (k 6 15 0xc722c973f94e4f88735d5e27d562bd6e31e474715e4f8f65ba471f4fc3694ba289f2c58f170b15b93e1f48b34559a3868916b191a2e3594745ece13e5bd1e270f) (br 135 (k 7 14 0x27c5cab2baac29c8791ae5baa4b94e49b3e88cb1c38adc9f26d1631d394d48b0fa32aa53251d3b45cff2869f1fda2b10639f44fa2d0d5890d648634ed236890d0fe3eb455621a933457253a8c5390d4ac47b1c8b5b93e26a64a7c9aa7eb7a392b434d19d8b729cd714f0d4ac55962c734646116c72870d345ff1314d4e59d615522dd2356c9cccd8e2dc9f958a1d74a0a6a98a579d5d539256bed862f05) (k 8 16 0x2de53c8c9f0962e96e505739fadea78b7474874788f4fd1c5b8b128e99adc9f63c7c48d8e479470f73b48e7e4ce3ed7064a7c8f47e8e18f412d7355b93f91c9c588b116b45933850fa0fa8513122a654d5cd75712858e09f20cab26cfac75142267720d8e9922d52132548f6508a955b1c31c7127d322a55d5ccfab147d6617254a2c9929f392cebb93f4d9a826c83b5a9abca2ca1923a6d061a4d48fa6b470b144d4d91a368f93f9cb1c272c791a8a870ab5ad1b638c721c6e4f4b60b11c4755d6d33d544da4f4b1a2c9da2ff27a9fa76a5a462a74516cc728e7218ea29473d29e9d9769fcc6362ba54a1a9a9a4a7b2e8fd168628789262a78314d4a9a1a147113f99a4626aff31e877532e5da7e324b721eea262ff53cba428e31b0f21b5722c53d54d849a84dac553396ba5717)))
(br 141 (k 8 15 0x4f8e2204f65babc3255f73272388bb4296f3b08fb5c9b6390250896a668fd4d3f285664f8a1ace5095eb32761c485b9b5e2e15f696c54531caea8ab114b2c67657cf5a2ff0a147cc36388fcfd664f82d90aff4dc42c7d2d6885b992acc7d2d1ae8fcee1a95c4c8f8972dd5215f374fc132b35798f173fc86c7d721dd6751ca392eff0b3579ff1768b6c5662e10a389325bc5ccfc7cfe28ab723c9f2d917174712651f3686191ed72be8fadc6b93e5bc5ef64dcd753c4fa9eaf8db8fd04a3abf1d136389664c96f1763c0c2dd2352e6e93a764ee2ee3) (br 91 (br 156 (k 6 12 0x30ab31c49d86dc3cd73fd17159b08ee8ca57039aae48191763966a123e6da2681a1ea90a745cc354d3d50a0496a06e3) (br 176 (k 6 13 0x2068b9058f95ec08f3350c735e6a3115f4d6148794d4751f29d03898b4c4dae59aa4e31173b93e5991f40d4d61572b1) (br 181 (k 6 14 0x44cff0a1879ae9f9b693a2e7fcec9326e938a135e1e6d85991e509af437fcb47f91e6babc57b8c44cb136e1e2cce363a2f03) (k 8 19 0x29e775c8ca8ca561ac5f35d1236cd7478a9538549f4a7509c68509eaa5195991238b355c9c6992764de5a63a3e152a11428f226aca9c2bd8f86b5e1e226b92cd3d6d8b92cca17f9191632b4f6064b52b40dc74d166589421726b943974652b428b32248cae532388cba6a95a330f27b031ae50bfe9a71e7458942d0abe6d9c61529aa1a4673ab911d3e94ea12068cb5ce3428a1388b3224195814b5193266ab938d322a461a84a72ccd736c8ca569ec0c50bfce3a6e4c7fa068f9036b91f3fd1e40d4e3fcdb40d6671e242872e9ea568c8439dc5f206d723295a9e6ba3ca72850a45c6bc3d03c48e2256b325c891199aae5327195929d0511996a7665e3f1323e9e96653b6c6396650bfc6da7b0338e9b7f1c621b1336c55976ff38e5a38d268b95e1425ce5c2e6268bd3d854663e47c7f1668b9c6c743e0775)))) (br 81 (br 166 (k 5 11 0x30d475cd3b12d639021479ab1ee69da1a4fc3cdb1394d50d5c96655bfce3) (k 7 19 0x2bd3b26b391ae2469aa0b432b68ca735318747256ab27e5a498a0a6a9ccb54250c95c5d5327d47416e627317434d127e770f053936598d2a2abe866392687b6c59936869426484ccd40d4afba9326d33ac4c357229f359cbfc8e96686a727f8c34149fa732321a9fa6a9cbfd1d96863a86e64e4ff9dc4c6395e89b8c5c8db0db5c9870f579c68993749c15f356886d345730f36e5b61)) (k 6 12 0x3fc714f46b18e558b1579dc879867f976831fe89a5a8186dc7d0357af663acca28fe63a2687a3c31e2e31d598fa2687a9c47caf43d173fe6a4652d25a651345510a7521e7d68ae4e3)))))))
(br 130 (br 62 (k 7 16 0x6394e71aa45b94611247add527198ed1083cc55268ac28c97720f539a89da22a9cd465a369aa774122355ae8a9a83352c3554c539ce8db31c95a7e63aa412532d10c7bb8d244561465393fea735a68c714653b6c6d9fea91324992ed1968db2a63a71ae44f94632d1b41cd21c8d13c8a91e5328ca72449ae31cab53818b1c51932d15cac411e67acca738cc354859a3c6da2e7b32c9938d72575712a5628d) (br 70 (k 7 15 0x36d1729ce323641d1146cca2089941d1128d6620e51afd120d49953d1e2367fc5d9632c8123d13539c6a916622ea91ec98a3edb2ce0e45cb38d9070a78391689cac88ac2a1c5d3946d0a10f83a9d4130d1e0ff1dc97549671765859a7a36d0722d0a595753271ae40f2992e5398b88bb2ca7548cb19696a8c8fc1d66b1) (k 8 17 0x2f28c9c74d15e519b52d2aa889794e42aea6348f6651a35538e9a4458914ec4989689134db68c754cab36d1f46cff38e5a3443793268db44c9a26538cda41d1b32c598eaa4a69c65b45938c6554832b2cbf2a4da2daaa8caa98eb64578891756e5595216d195a2459b45d1351e146559752d4da3a6bb244e45ab68389a36d25a6520e98afcd7369692a63ab1152204d14d4a932b9a1023d3473a21f1132d1f46eda7186d9ec88a72575044feba576560c3539a89b265a2a0d34e32691722ed744c41d02db01de6aab5d20e8993132aaaa938e3ab9))) (k 7 14 0x196c92c40b6b1aa4b165a142bc9e97ea92e4b165e2443d2b47d0338cff65d341233cb2c85ac843d039193ea99fe8b9c6cb54d845c9922245157ea92845f8fe99ae451b25fe2e4b16d85395665ae4151acae50a5f94664a84049c0a62855057232ca33c912b11465897ea9879c7251526497210eb593e61b5ccf818d71336b97e67cee26324d92e5b62a5c71b)))))))
(br 108
(br 115
(k 0 0 0x0)
(br 113
(br 74 (k 5 12 0x5e5328bc365e5e92fa69175189bd36362f55592afca69aec3) (br 94 (k 6 9 0xb743a2646c8c21d6e6a9fe81a2651aac2e8b7268af448e2368ea236b728d5222e45b554d46d1abf) (br 70 (k 5 10 0x7fa2e6baec1c4d591a568da6e939aeaf2c2a6a365354246c7fa4699535aabf) (k 7 19 0x19d26555574639974d03c9357e828cab6aba3a865368b89e465869595041e9941d14e65966619742fcbb5d534b4ae2a5a6aa6c35420794dadcfa1f50d21a3ea851216ea14282eadaa6a1a10ab722ca33ea8522d52a52d1424b9253554b2cccb558d528e6e4e49982925354a30e905168a132cc72cd4b27eb1c15372e89eb54cb2ccfa19647cf4da26a8dc1555b68cb31d2b49d1b4965aa5))))
(br 109
(br 98
(br 150 (k 6 14 0x1c5432d73911a9932c122b1ade9a389419c9411c64a4bd4d495392353224a8f2dc9aa66222ac63a944fae5970f28c5b89f24c995f8bf63c6c32d4353a3646ca399899a0846686a32febaff) (br 141 (k 6 11 0xbd1948ea730513e51a0a979fe8ba346390e4790d5b9feab0c383a5e8b9fec948c4a93322d2530d3e5b88b4955626f0d23532bf) (br 159 (k 7 16 0xc9254711e4810d29907f9170a06216a3cff2e52a516e240907aea348b925ae9b42ea0a469f4a9ac69d86d5757183a3e91933576064bd434cdfe3266b4d040923195052e26d614ac51c65415595546448d057e17e8bc444dd4f0728d1a45d37124812ac99a2eff64af48797e54cab3fd456485fde47d4955daa90782db4978c750537414c983a066262f1d) (br 177 (k 6 10 0xb796e47a5f1716ebf44c9792f25e8d9b897cdd0364a0a29c8b2dd7f0707d4c84ac944ba648b55907264cb52852a3cb75cc3c28e86658bd838a76550f5ad4197a66ff) (br 186 (k 7 12 0x1354e5252669ba46a093348ee29ad357d08b144793243b97e99204952ed74a095992a62465234c525ae91948d2f2bb25ceb1a4cd2f48e9ab69f497a6e5fa460f6be9e4513266a192bea649598a4b0d17e87883c3c87b24bf33916bd) (k 8 18 0x10f3fc7fd0c81a1f072672511345d0343d323890a3fc9765a8645c52c3d6e4bc7f47d2b43e0e41d1f43d33929172a68995d95c3c54d2b44e1ebd9fc44e1f5711132c1aade1e8b9ff3320e971febb21e559928cc0cce41cb74942072f50c8bce51e929173fd9643d175b89740e0e671890343d2550ccb29a8eadd0711387a862829daa70f45cff999174b9764660667218529334d614bd28b0d474ab871732771f59d1332e1e43d1f818bf8b8c740c63c3d058391f27689c3c5b92f0327297a3a92c1c52c5f0e07731e3e4797eb399689c3d030c787a0b0720f171138790f29d1f8191f4752583a2f87e7899a8e9ca6acab169da2698abb0f09f25e1f0345c4c61e8ca0b07de85fc5d0f44c92c1f328b))))))
(br 94 (k 8 15 0x1230c30455b9bd364992a45d4a57c3c1a4851fc4490242a2d6e5188f28d5e7faac83a3426eab5b98e13f2be6e9724a88b262e23e9b9064b95642c4425e9cc651a234a9445922aa8c99c434b52ea37f88ccb48b15425e8b55ade2625f0324b3f11642a0651a6e58c9dcfc9ca2d2e25cde41c643d8952044692a8f519523fa0619cc989292cfd8ec983a9c4cd5d23c999870f11e5c90a4fd4f17888299868f2a69ba1a4b9528510a53c5e4a30c47aa4710e29124c47a5498a8247aae3611b22d532545cc324493254970675be7e2aa6e459727f8934ad1363a9e0e11654c3d0745c23c8b87aac99a9c8ba5c4792299a4a8bc6d6ebf08f1ed7e5196e25ca096ebf25e92a3688b262e25cbb46e2626e1fe36c924424636bf07d4794654d3b0ec49204ce21a5e0eb3) (br 82 (k 7 17 0x968fac72bc1f5254caec5d956b704d5484d9a8c720cb6aacda44c3bccc27e65676c2b9d052529e5a15641aa44122444dc47fcd67a2bca714eab468facb04cb2c8f49556648cb5ba6c23c99638fa4695e9511a9aa5a11a36d047d4d53329e9a10646a2d330bb46c5ca79c83ca347d428b6a9a96c3d192ae4ab91078c89945e0a1074ca671b44c9ec5d922dc7f29d56b3) (br 74 (k 8 16 0x4ba1ac72acc34644598e31cbe4d9334acc324c86a2f2347c61a4649c6c97a228d926ff57886b1c8d1e4af538794148d31d3e23c1d0b53d574538f63fd312ad322655d1bd1747a3446d5423d55a6afaae88f5567a46cdb05099be88f4c5559e90a6554afc23cba0e85a2625d1667a36aba2651a0ce7929a8525d3e2a536136992148f558a30fe51ac69f91641e9aae974519168d14647a4b0d53b242fc7d1ccc38d8bf33d5e51882afcc35493f4bc9f43430e1b171469f91730e37070a98dc7d1364acc4f9662ac7908b1d6326d1527d22e3e9868d4351e11e8d31c7d27c9b2ccf62aca91b50d1f50a414575258395e7fd348bcf5232461ea0d0d2ad46b9) (k 7 15 0xc9534ab30ccf0999870f45d5e29d56cb29a28a9ecbcbce25594c45e51797d8489044cccc347e5e91d3532bf061a469927cab5fc6ca6a3642ae4548a341ccf4694d5751d0daae88f3124ca728899447a25528d5f845e3a36aa436aba17e579566523657ac6a6a25528d1f596196a6a0e8dc74445525393646d0a47887d055d4ccc345d9627c8f45cc326ca783a34658f64994e57432aa50a7d5c89b64c14b3)))))
(br 127
(br 101 (k 8 16 0x13d515394c451c6c2c8dab6ae23ea7aae92d3254324c55a8e7e9f14630a591b56d5c47d105b8b0b3d5762e8b1059e8c51bc995355d4f52d4fcd45c8aea14968aa8da647d62882a649aa9a3e8b2a16a9710739ea5a2cb3222c911d485368faa1105919bc5094f1925aa6c3c4c94eab52b1c1564f5933f25aa0cd464a1f17529172730546aa44c8f2509721365fa644caa4bca26379dcaead65ca2c8fa6317468285328ba34da14254a64712e4ea575173150a27a98a9aa92e4773e85fa6491314a126a98c3dab0d) (br 141 (k 6 17 0x4f52d1f45fa642e4c52336d638d767cfc22645977875cd5f52d2d48c50c646aa0cc90a16a98a4aafd8f53266a99535faf44a9aa2fcaf3151a3e97a35c9eafd762ed2717) (k 8 15 0x12f28c8b95253ca7a2e45b561abf33c6a8d58fab621a6394688a2ec51b486aba8d4e48b8579174b4de1a63b557e142b76bccc29c649ee8650cee2853626d7bb9ace13b29a32d52544597b4da972f18e8ba6f395f84dab72f20cd528c628979170d31daabf2dd760a16a91a5494a4a90d2a4955fa8d9e12d638b786a2ea36b831c54b24c52ed3f4c9af2f26a5ece4528c75eadd57230a74cd5d5e95226ca321f2f8682f533575370714ad50bf458ce3267ea30c551a5f2d63851cbd5d18a51b1d5611653956bd2a44b536ad95645b1d6e1ab0d4e442a1a6297a5b93f22cbd295aac75d85758e9aa1aa326a5ece42ac935ea1ab741dae31d0d2dcd541d9f13)))
(br 129 (br 99 (k 7 16 0x17a4394a4ac8c2ed433717b0f0fb1917ac917a4aa1e8c8cb28c45d319eadaa6a950d3149550853a9497ab28c946c522251a54bd55836a1a9514ebd648a1294952f4264b329d5637a57370ab4466e8312a97c8c55c6489c3cb6a3a868a75eb27561928c956bd5b4a0a5e9ba468c9f4979966ac351dcc99c28cb729a95434a6adaa5315425049ba829930d56504c38c8954351d2f5931b) (br 103 (k 7 17 0x7d132a094e3ed34a0cf40b3196831b5148f5092e46e328788cacd564f55d21572132ae974ae9ae6d64a5446c655d91e5594e23c855c8c3294ab2e52a8d0b99192a0b397a369564c341dd3228240a2ea15b8a12ad865d89a8daaed04bea6aaea1b0f26b1929697a3e20c8d7228cb924c95a3e1f682a12aca097261c6566d5) (k 8 18 0xa0c6c8cb5450a3e28566919931705cb32aed048f2548d554c5508bd28e3264c1c4a9075e897a26b9244bd265aa25e88a3c9941c9f62c3c09747c3d1f41c11b2f6292a99b190d4f4bd44ca33387d1076658a4ca34a3444f2a7051cdd4223ea191a328788e8fa86cbd5928d8ab727e9c88b986c9187190c31be9e9fc8e361728dc8cb3c3c8db262218b193250f838a543489a1e64af56ed71929192f44e1e8c9994d4c94645cc3d2314e9e96eab528b0abaa6c3cd70f2c921e5656e6b947232460c3a6a632f879ae8d868aec1c9793eb72ac5065eb38aba5a270f4645ba2e51c8daacb))) (br 131 (br 101 (k 7 15 0x2a699b55452828ec6c284c5b8aba29cb2368285165cc157e535251dd995856f879932b2ba36862dc4595746d828aeccd3f4bad22bc2caba36ae696116a1234912646d08b5cc157e64c5c174751167d50845a8512284894b8da415326293f2a6a2973056654a27aa5244b93155d8c992b313d5355d5090a4482ddaa36a850f3e9225c919628166e3054650f25d9952b1c31c31cfa36a9495aa68da360aa9) (k 8 16 0x11709dd067a4dcbf8ba0ab68ea3ea3a414bf6a853a2e52c1482b54bf32656b3095c9c3ea571b59c4c25e7e5f93657a4e3164da2c47542af4fc832fcc99585fc5cb733c45d5eb313d28d42419928e97e9b8d85eaba9e8bd3263a15d4f63da782d4c64a1f6b1bc959372f2564d8994ae36cf89b1c28499256364153743e562fe2e20aaca5e89a849109928d162e5178d89928d5e956385195e9ba1f2b4697a62b0c5e864a0b1728e5b8bd59cfc9b8da261058da671731d86d7)) (k 8 15 0x2fd0507d4f50d5191a9ca225bc8c9997a5bacc50886a8c8f4a91a5eb0c18a3caeb4b4ee0a23646648c986b2c2ecc74356b0ab99a82a318ec39782f537a0b0f3f9c8a9214c50b09933f458fe2ad76bd05fcbd7b0d5b84fd4ac72cd0d65c4c23b419f9864ed5951e1a4756d15e28cc3469432308ea8d8a5e97659afc51a7a86895314b761a3a5997ac90959e90a628a52851ab6a3b058bc6c4d97e264a711b5d25f2595a762950d2e4bf2345fb55762fcb70a52ed8ed589846a6422d425c94e63b55864bcbd21a88854aad6f2325e8885dcbcbf5bccc4d54b45cc7435254796ec31861394fd569baf50d5bc4dae4fd1725e89a0ac710a5c9735847726d1b0d2569fa2e22c9fa6a9f6a8a10c93c8d64ad175fa268d86b3d970f)))))))
(br 99
(br 115
(k 7 15 0x31451acc4cd122caf29f9528c9595a5791a4998caa98b9fe4bc5194d58a5f3387b2cc316e2ace24bd0a162c34791743d674bd972b0b161acea7a8215b33d86a79a299858a2cabb3cbd46ae8ff18668ace4f6572f584958c92a65a87d344097a6895295ce56e4cd3d4ad391a299cbc8ca6697a7296d045065e9eaba2a65aff0d15498b1d65c4c53e5e8ea6e61952999259388eb2d374962ee3)
(br 113
(k 8 16 0x11b32c142549a31b9b9969c93f99899add3597d3428a91e0542b292f65c7448d4246d895c9532d1428ca0a226cb1965b932a12bd039e9054646f284853e88ddb446cbf97d3cd74dd2740e5aa524649d1345d7e1c4b715491a149950c3491a724c94615e5ca1cc324c45e5e16c5312c9326d0e3593748e26b70de439268ba8d420a1af95e4f92d9792fa7a7f1b1ae28d42b9c4c5cd394f542abc5e0a09b5092696a06b716e619b68f206994ba741ac3f5ce5e8b897a7f4f50e369388da2e9cade6e11b2dd432f0cb50a1d13918979871b475270a0dd4854e52597a969ec8e5a2669294f2f4dcd7155cea9aa18c84f9168ba9a9ca4a54a3c8da2ecb28d7ebd)
(br 129
(br 100
(br 94 (k 7 11 0x2141ac1c83ccd5d2374f10a999251110a88c5c4bd468396e2dd07446661377544483936718ba8445d3383a22d7095c494f26eeaaba9a578a12548988895184958c224c44e20dbba954286eaa91362fa269d2be0ea7) (br 74 (k 8 19 0x992ccb70fea92224b9521d0c46065e99a82a283faa581a6895a9a555f6a22a63606897d454d46c3223b07153111c4b7189741569a4c8ba4d3323d1562e4d78ea14a694d2149929ab3a6311ba8619334d8d89921511099294a368d357da89b4888b32dca7444baa689a111a8accab344b93682eb3aa6955876643246ed2237816c48dda47a2e4ab42d741524dcbd465b923266370d05394254d360e29ca12e8c0b44b90f6a9286222ad0a14e5597268d445c8d250e054617288b0d1726d6e9d) (k 8 18 0x9a9522ccd7284db4d26268a9e999521532f446aab6cb44bd23688248832f44c4d9aedb25e899b74d12f6d9760e26cdb0f6549748725ed1286224bc7516d6166a409a227eae06b351b4d1978688d6377508720da24d9ae508a135cda5d14244889618c3295363094e10f2f11235295a34d0da53545555a31151888a63351155d0ee41b442be868fa622055d2a4b9346aa1529aa3b2fc28caa74c93557461a2ea105d204771d517115429b5ba741b4a94c8346ea567122e4492a4d14ccbd3a13b2fab8344a1519ae9da68d12644ca742ce5f4d13b4748e365bc342869a5a54d5559d5b65a06b9aa36611143126a22c5c9902e9ec6f9790e89b448d95283b5c26a40a8cbb378bb29a853a85)))
(br 85
(br 78
(br 140 (k 5 13 0x3fa3ea13e9964c94e68d4c146a12ce6ac30b39ad7c4c94eae9864e683472bea7a3f23) (br 84 (k 5 11 0x9913d44cb1689324d4a536cb13eb2c6590e9b2549785d0ce265892ab30871f56e65986a1) (k 8 19 0x555a112f6894e61c4428aaa42c8c52d4291a5b3538251d0465889b44ee2f8b136cfa3457717d13419131753d36d4e1b6329a3751758a17d664b5075f541e4a642e8da3298a3eee4bea6e344c3969ada092d4cea4288ca228de9694e61a8217d7730caf4ce242faee6195e4bd351425ed053d2829aa667229155898ba505466dde42861e91afaaaa8227a86d55414cd642838544495204a99473514ebd9c9a441da26a86d57499111aa8caa0b452d0be61a9cb3c49421415e9323eb2c95354428fa6194ea12ceb289)))
(br 150 (k 6 17 0xa69f5529ca32cb26cc329c204bd1f499504a79cb521cb32b49128c8b326c44932cb54a942c4a94349965936465428507d1a445a7a66539a22cb32c489b4ca32c5) (br 87 (k 6 12 0x9926ca104c9b4a0cf51d68899245622650d26d529512a4d8c2851192a48526596435124a942a50d29ca3268b149ca32bd) (br 141 (k 6 16 0x4e683471425aee665966a5cbd6714d2f67295c1c6894d4bd0d2f531a0c7c97a835f25e528a0a876959d5f5e499574c35096662a2337137a799f2314aae97a9e94f33e4719) (br 33 (k 7 15 0x489a43d1b45918a490b224d644a9b6589aa62a644a96e6597aa91a24454a629596a9322644a164295a46918899354da264c52489536cbd54d442c89244a324c8bd54e645067250ad241ccb354d2449322546922499309238c939464991124cd444a505555a4a10a469464621a4991e836af492065688b750a550d2f55375) (br 186 (k 6 16 0x214a528429164492a55907f24d4a409624a94214ad217a6a9b4d2254d5185322826d48e322f492165192326923299428cb0caaa87d24d42954341f4c350af55267) (br 204 (k 5 8 0x4e4495a418532b48855b4999c8928c99c86ada8e97aa9) (br 51 (k 8 19 0xa12448514a589425e98a3487a314953090b3918a292aaa087a504c242964409423e98a49186a08910f485185512c8c514853af4b1314935912a4d966308924890a6a98a991963449b19435a852a2849b5eaa42ef87354c51f56d2f53d9c87a17b394286a852910f4850c248a66b2254852f4c354ef4184915290a589aa629420ca9532c8528450af55217a6a9b49121428d110d688a852a4297aa90a439126d2142589aa5998a9918a49acead19) (k 4 10 0x2158a6a97a690a462924592a559)))))))))
(br 75
(br 150 (k 7 18 0xb946437932ceada6d1744e45d26552128621e94e2e50a7d08f097a46d11f51f4393ecb2dd72303a90b997a865ba2399625322642ea4643db6cb172b75491132cb714e68e06728ca7442932388c4aa4b94ec34225728c936509aeae8a34451999899a9a43b2cde25e7b24cdb5385ca328f44453a8d86bd166538853e84ee65b96253248ad229c99346724e632c5) (br 141 (k 7 13 0x51d1709254933312b33d0bd4f6b25296ea3cbc8b8576ea9ec5e9e1629e9b717bf90d2cea1344c5176b397861cbd478fcdc5354760d1116e52a232f59cdb9ba3b5f15333e7298a5e29f2f25f179bd2c8eb162c4aca97411525ccf69e53cc32ce5e2ef374e6be67c8ca799e8fa7a53d5f33e4719) (br 168 (k 8 18 0x4753d27aa6cbc619ae4bd5330cd721d13227cb5d86ba26bbd592f44f3627b2f5f535c59130a75ecbca34d8a359eb617a52a9cc56dcdc22f4f4bd8b47d3144e6e12fa7a27374ed2c8eb1655d1135cd5af93d44495a796730d371774f978c316e872563e67c8c14a6adf4fa5069aae9411554f2257a8694d5b55d25e2aaf50d218d744d595b531172852266d911a596c509a2a0952311619aa3e91a8697a62551b6acd153b0f) (br 195 (k 6 11 0xa94d97665a7422e8f2dd76358b74d853cbc9b27cd76dcdc45e6e274c30d8b3359366d9974b25e6a96e6585d9b6b3cbc2850e6d91ecb2dd3b2308f41ccb2dc5bc8d3b19) (br 204 (k 6 11 0x1ab5d0cb5c952bd4351d1ab192da5eb020f7072dccb10b115c8cb48cd50eea144848d965bd045ba2265285522468ed54ce90a308d154a73410a9bea3a654c8492254748e329d) (br 213 (k 7 11 0x2a4978b73dab62e5766dcdc5d9b647d972321a5ec3c91c64285195c8991a465a46b91aa5b99691c64c2e489ba664cef6aee24e4af699abb59464920b75c93337467024dd232844bd11878b7919433305bcdd23badecbcd15529d) (br 78 (k 8 19 0xbcab3232f33716e91c64918a1555170cb5cd05239cab256ccb36d234c912246b9564622faaa942a0a47392aaa0d6428673a92497757d238c898e25a95e5190c7622b73732d2354e7c1a4b930a321886dcdd2354954beabe48eaa2e72250a338108ba268f27d1f2cf2f9b853c7cb3cbe4647d5d0d74fa3f4148e320fa5e8bd34a32534814cce488865286722aaa55d87ef465b7a27a89a6c6b62c9caed5b36e6e625592be29e3f3957646132428b9264c2368b95646236d1324b622a868ce559264891577b752722a953455761e1869f5dcb757d471624ac8e33cf) (k 6 11 0x17d644a9262acda46dd7c5a5799bd54b4862248bd255534b06956489b4b0254a84354a5508f65d9b7410b93086224889b4c3c9aa8319))))))))
(br 80
(br 78 (k 7 14 0x57c5c95228d1d499f4a395c2a4fa63196354fb230b9224a91973343cbc5492a1370f1feba05340aba98a6c97aeccb99adc1f50e0ba9b2ccbb5b91446546598892a53944646272a32ce5e2ed6e6f1232db0f163434f672cc97d5b4a9bc9115c891a7b39ac95944c5c4441b54723505125355746c4da37078c8755c9521ab4f4bcaf0bb4649b2d72b51a222f5aa5ba0f0f9cb0c8b8de28d1141d86a7) (br 84 (k 6 10 0x8f24cb744c45d1e659ac47986870be1b51e0d6a241f321b43596a36a306746d465b8a747a5411e95a6c3485) (br 72 (k 7 13 0x9521e96af49c8714e52a3a9395e93946caf6a9a42e8ca889aa2a248e3696af485316724912d3557a2f52a591aa5e94d1f4bd9c96d2cde4506721b55e8d88daf4651f485314935916e10e3599d7a4294a2a96926ed544485296369695e891965b98630e3657a5b19) (br 66 (k 5 8 0x119146b12bc33d3253a2ec50da5ca1a1746b13eb15d8e6265174da94368fa86a3a95) (br 36 (k 6 15 0x4790e3faf51156599464b926489194146bd4b666a082e96251af62e22586869326d1f49ba1ea0ab2227322c5325d632d5) (br 30 (k 5 13 0x12d1376a5994b532349125ca33810c4314d25c913691962652a5e98a6d) (br 24 (k 4 6 0x164478e265a326d0dab9) (k 7 19 0x6b174b1065947695e4594669a38a2220491a331b10e721467d10c595e5592e440a2581ba8b94665a30db51a4b9226a2bd2bd0d2d20fb1b9c91b6c569ba8a52e6a21464b46c6b57a5420429575795651937a2ec50cca644caaa44d649ac64b9c081752acca1a3a8813e98a6aa64690c54c95d4b622b92b289a88438fe40af50d1b4651d42e92f3894ec544445e4687b54434456a8da89565192e6d255))))))))
(br 140
(k 6 12 0x29ccb36c96d1c29caf5e9aa2729ed1d3a2e4bb29c5c936629aa5e99c6794eaf1965bcb456d2b32d3e32e8e9d9a84e97acb14658b54b713da795eafc6e4683)
(br 135
(br 50 (k 5 9 0x29ca5354d10995290acb1766d869b4b145b9725895e10ab922468952994ea1a4a9aa83) (br 45 (k 7 16 0x1555a44186f368925a50a254a55499c247552a86254887bd1324495230e643489912f5cab2490c45ece4a91be8225f391556f06f6c6822add5bd149411a4a9c8888ae4bd224a91ae6faa87d0933e9a28894eb9172891a4a29d12f44523aa93547ca6cbc4eabaa6a1a6a8a682204a52549d354c52e4a35114e6192f264d129c6f4e8cb29cd75286f2c51336d8b2d) (br 40 (k 6 18 0xdaae97a9c8e23a8fa4a9a26a9694b5624e9a46a8bd9c924529a26a90a590cb5e9a2529aa4e8af27455cca2429c492257a4e94b590872c4934e89d86883b1261155111b57a4458ab9) (br 35 (br 150 (k 4 9 0x97a264f9266d8de9d25f0d14f9cb32b4972c5) (k 7 19 0xaf54458b545b996988bd97a9a4c6224bc9591d541ad311bcbd1746d0d661a627dce86f2f75a122388d29d1d45d1b44e9f6fac690732ebaa684ecbe1a2dd2f4e54d4a8555345d1d46d4344e9f45232cd76ad044c89929c9b338891724c98732172c5578bd265591a4892e53a3d)) (br 30 (k 6 11 0x6042e45194ebd314d54199c448b929499308939914a2e57aaf18a24ab2448d224d72c88995e559132b91a6fa9d17a4bd356294b2d) (br 150 (k 5 9 0x992e454a263e8c54c9a253a743e94ebd051a75a25e94d659ae29f3966497da58a6f) (k 8 19 0x58972c51f4d52945ca7252dd5511379c96e65a62314a51a23e98a52aa22914332d3aa697a339792f4c62215bbbaa661ce5474be475517648da26b9b629ca3544af659511ae55061215614e4b110a4982a495c95221d1229cd14ca745c8e24497aaea9a36abc274af9789d6596f0d1395c9a2950d144a724c9aed541844d31cea0c956b4a19966ac3465a0e6ad754d20ebd19824c6f308e234a745517a755745d5346d13b0d13a7d1a2d52945341)))))))
(k 7 18 0x8902486acb28d1b4e5114388f1fd3249ae43e8b34ca72b1162a92364ae72888a917244a75962e53623d116b84e9b6a353af414562498a3136db0eab15ea144c89933d46274ba45db61b562c52722c9323448fa08a9275512beaa31488ae4b12dca2344ca9515e59834a72a3628acabd624e932d5)))))))
(br 127
(br 109
(br 98 (k 6 16 0x86afd0f4144b50d5fa0e428c24ee648693bb90c248ea44caaaa089982d6441533795a4b4a0a2ae5a879a492a5e5ea3e96c6492913878315a4491860ab9) (br 94 (k 6 9 0x9fd4c64ccc8cd0c97a86a9c44464bf42c6c496324b8a7215256497224b2f45d1b44d7f07083b251953a8c29d2545d7e2fd13878a749556cb) (br 78 (k 6 10 0x15e50d1f889115191f44e0ec92944293244d1f6490744cde0c48523f05418c996a1eb90772251f4294683b5c20e0a11320cfa4caa4a529d56cb) (k 7 19 0x1f4968fab93244950745c558ee4295e49a657e449362fd0f3257224a8bafcab6594e1255f936659b4ba2ac9755cc92be7a2e4153534ce4abf116cb10a65922a796853aac973ea94544914c94665c349290f1358f8a5b3aaabf35e9a538a913251a94b12e86495357193112be7a2a4fa3261a95))))
(br 137
(br 78 (k 8 16 0x4b94a9b284c53445e8c9464ab969734b4a7a66bd978bd5cc575732db5953504bda5b2fa6aae4b5314ce3614e99a850f26a83142ab9ca8c499465598a414ab1a31f598ab25ec9aeca353a644c84da5a9710ac928d725984d95c9accd42b72e29a8ba8d24c98b411329f10f2da3651cbcb15593926ca922458ad68b29d42cb14eb4aaa1428c9569fa3699a4ee64cd19ab852e6a8da6297aac5491653a859615d4e54f195e9930710f41a0a4649ca66b49a45ea2542d5) (br 106 (k 7 13 0x9ea64695a49ec642c4bfa58a16586d4d8bf5d95dcc99c8cad2348a19c8c45297a3390c5893d435325293d43491509195ea2c23f05a983497b33aeace508d150d414f6331b18a689195e539245422860b3f) (br 94 (k 7 17 0x284ab41cd732c116a12549b2fcc5518629bd964651b5552f3260e32d6f4f2faaa99261083a84b932e9e7d1968392f5453f4e69f7913d8c95151efaaaa628d8cb2de5b5d08345a965d8c265a725496b156cb42a0ea725a5ba7283a3733) (k 8 19 0x3459d554a89342654254962689b45488cb469a7d1365f9ae4e54225ccf5c9932d1555c922589535d0a9b68caaa8bcb2a991698dd3d6b4cc9a0d122d96388a14c995b526606532cfdb48da6a4cedb9d0cab6e34da4d436db6fa1bc8fa5c1088aab0daa16745c9538d13e58df4fa0cab6aaa3ed3c2ab2fa7a644c96e1426d3e8a9ced041553248a9c9aa373396830eb4a934450a5b714d67aa50992865e2aca96596f0d1359ea1a2845ba3693152648fa68a6c50946b3ab92f29aaec1ee62334d5750db28b3aa69ad3482add0d8fa548da4624eae12236d350d5091929a86cbd1b4c59632d1b8f891312dcae48de6465da43e93253c665ac5))))
(br 101
(br 161 (k 7 14 0xaeae68dac42bd3a5ea1c2b9aea333eb9a972f0d14e9aa5e8bd9ac646ba332d08c9bd4614537a8eceac9792ce9aa0e5e1a29d1bd6220d592c4cb0f26a2ca1a5499729e550ae5392773152b3a7f1b9194f26e1e5a4a94e49ab5e5a1326d14ebd132a0cd632a127a96af69a84f4b154a72d116251a64a74e935152448d25890e51a74fa2750a2a439164695a5598694f2332529d7a565192658aab) (br 141 (k 7 14 0xc4592a4a08bd9ea7249539272de9525ccf542274a5314ca2f4a537c8ca0af6b88deaecb42c4bdaeae2688acc946f265431913da09162a69e4e62e53ece4f5a24b523aec1464d23a7931aea4aa09419f87d2c50568aac8baba2ceb6aba98a7a992c4a16a8995041fa4725246d145d4a2332522d5d45d7abf) (br 169 (k 7 10 0x13a33a5b7325a5525b8d56497ad6bc9314653da086d4ca2e4b53d2a492a2e4ce7c8ba9f05125cc88e8bdce46a109d829aa628c561d5d9697a47cbd8c94f47c588bb82947771aa5e9649aa7ac594122eb6a7d7646830a3b7a4e5353d5752d14e8baf696bf) (br 173 (k 6 13 0x1394f49aa4e9fa4c5751793a622bd3f97dccac962aeae65f85ea0ca12fd052deb3e7d4b9e85097a6adad619390d41493d9e5e2c4bf29a58c155d9a9354167323) (k 8 16 0x53d5d45d074b51f22e83a3e45e4e9f91f49f4696a4c4652d419425f9354fd3d4c52dc192f55905104872fc4b4af97a0e2f64e8ba0cc624f35515414fc93cf4aba0e9fcc52d49dcc869354353fa0919414bf5393fa79074feba0bfa7a7b354e62ea30c4a0b6729b0d4d4d720acfb071f2b2aa8bbb3dce5e25eaea5b4d2e68f82ca0ece5cd7eaed0539ab91722f052ce8be24a6aaf5d2828bb5cc48aa82a5b1fa59354b53d535254bc9a94d97a969e954d12e77145ca6a7a96c149a9aaa6a4a9ed769e17359e5e589412c52f51aac3552f21cb12a8872c6e6a19fc8c068a8e4caad0650c9d0f4fd174bd2db98a14f53920d1749d2d414b7aad462c59718a2ec7fb993d534aa146c1d9d8baea0c21ca32c48531712b994baeaac65caab9a8459d4f3567a97a9a9cc16476b)))))
(br 141 (br 85 (k 6 13 0x2234d4f47d2742e6b348cd728ed60fe8fdcd9324c6bd0d23a79193252d48e4a4451f68d9c57aca88a5a3e90a4b58a35cbf5ed74b28c54d911688bd445ae445673f) (br 89 (k 7 14 0x254af14193a6620d5eb2a228fc148298a52cb42747d23e57b549541c648fa229189d96a5c5067a91a324e882a5e992dc9152818dc5ad66445d3ac8e14596aa84509194e48c9533d5284d284415194e4a92eea6a5a6aba294a12828cacf3d5752a6282a64a2a666a596afc2867a9693d5752ac9) (br 93 (k 6 11 0x25d050fa929164ca2ea12e4d1306919425192d99b5c969250508fe4b6745d4a265694658a5753d595116aafc284c53444cd414969a96afc4b47d2f4a6218c62524a68eaea62fcd124ecf1f) (k 8 18 0x83ae4bd2fc648d14b829d4d5d3457f33192344535f90c2f52da7843ad9af232b2a5943431424b8976b8574ce0e1ae4d1af812626bacea514a893157e67a8c6b868a5c2762e2f4fa4ca845297ac94d98c68847e0aa0a5b53998960c29fcccd11f706b58b72188897a96a5c429ab7352cc63252d286860b150c1cd730625afd466b1674c46b5f9ae6786ba5c4455b2bd1f689aec90af4b6663463e4b48691946bf4d9ec2e498afd0735f2e18b4341cd7c0ad6184991f4aedac928954ce04929338517f710bf26c5c82b0ab8a2e2ea5e6316e5c97e57b45368320e6b86b5f8a511f50d2320d0a33a0e4c946b935c57b446a9a2bf4da2c5084d314317023718ab3a957ea1868a0c4ca84309a245c6d52afd3693)))) (br 93 (k 8 15 0xd1906355665397b6714ed197e25d2d575374f09ae6dab68eaebdabe61da364e9f1f12d316d7ab90d62c82a5f7f5ee3e43491a1f355749acb69e1aad72ce7f3321e508b12f64a17b255185197e932f51f6a89fa842a5432d47cbd13d9aa7eaec445ec944ea7ed599dccb3aaed18a7534d5b9936a7966354b14163e1aad747e676b08b4fc9d97842917232f64a2469347d652468caf5aa26d6f5b11112552cb4c522cd55f92d325052ea96afe3e47d3f2f6b6050cbd32a53149d2f53923e5eb54a7a8cb791d4c26ca75298a4e94617e5ea3f236a935574bf47e234b) (k 8 16 0x4149d4fcb3a1a45a5a579432f17e4b8c51024ba165e588953dc9421d058fadc097538bf4355cb612da7a9d1615ea717cf629c8b53cee5589695e571424bdbccf1425eb034f30667ade5bccfa7ad6bddcc57a9d3622cab26c3553655dcd7e09b53cb43dd5daea30bf32536324142929332f356e63555f8fa6e462fd0747c9b12dbd96e8fc8d164bcb720e5bccd562bc8b20d5547ca14b44be2296aac59c8b4193650957232464452ac9b58af2849784ec8eaeb2adc275878faae57a669fce42be47252828289d22caf91b56b62fd2d1925f9071f1076b56c4d97e45850daece284bdc7eb723a98ab14b2d12e6a9464d8de3d95b22d57418b11ed57232464ab2686b3))))))
(br 131
(br 109
(k 8 19 0x5fd353d47487ae4538e66b9865197223eb92acbf36899495174750ac91268f91d88aa445d7e879925cc4d8c3a1f37bb9275328cc3157434acce4650f14e4da8c6324c53d0ca1b5c8c9ab16d93a0abb139f853aac2dd2f63e26c0c65161af4130d178daf48ea7a368fa5053965888cf47d474a90656756d3e88b8ea1572215930525e1b60a4f4bda08970c4fa458b932cab132c9b58912153d10a45af47d538a317ac6a9a9ed064a2fe2ea51ad11f8cdc4b58db35a6888aad3525d170db052feda26a8ba0acb55eba0d246e32ab23297232bf5ea3ac518a49827a659a8834aaba37ae4b725c65aa44ba960a14165c4c9b11fa0aba82b5d5622c4c5394be96a9a3f4123e991aec38797714e23d1b2a63e0ea87cd49549b0d1318647ca353a6c5eaae8fa2e61b5d929d)
(br 141 (br 139 (k 7 14 0xc527546576b22e4a55645e9524c9729ccde7a274a54dd62af937a5a842e68aac8a15667aa0a7e595739b8af9989d6353d59673050a52f4af51824a669b4999659afc2feaeb98a35e8a357857a8d0622495284bf10c9b4996628d052bd86c9) (k 8 16 0x27f3349d4b16b2db5399a7e575575ad5f2bf8f5ed714fe6f4d05d294d5a688cab34d294d536933b69535e5592e4992a53b4516b2dd5f9fa6f510a6d4ccf57e9e9998630d3b3905c99259e72a6e05422ceb8a852630d5e65cf44969a32cd531428cab25cbfc7992bd14b44d051f95f53eeea1a7433e9e99aae8f99292d34bba2665a9f3da98c32dc479a2b5a7c61abc2bd877f2c22e713414b720b6b9b99298a7acf20b5f2feba18f274c95ea9a49d4556513aed4ca9adc49936a69675f9fd042a4b92657957d4b5096532d41558a998667d5d81594cb8286199f57594af282852f5920933268268d4d7f1d)) (br 137 (br 171 (k 4 7 0x2ba68ad7051ab65936a5ad741116a9a56c3) (br 101 (k 7 12 0x49d2b29e52d3e2854f26a82a7d278c89f4b845a4e9fb1ea6a4d7e27cbf5448ecfd562ad6f5313e29f0f5b852d2b87a9e4fa74a7ab26755dac0c68b3791943d419faa24e837b364bc151943d6e4fc2d93f9996251a75572f) (k 8 18 0x953166aac9ab5d4f44ad8630cb7a9ad69d1379a92b22e669fd344fe9a2a695a7e953567ac6cbc64ad31d0990a787a9e4fd4f3f8ab5fa4c2fd26832bab693a127354ae9a8b126a315d5367ea797f4107d1b49d505264fd569fa9829a5519e96934ac18750cd5414c52b33aad9e10f53d42a09329d142d56195515695a7f4d6365f7312a52a8228519504d141450a0ad5ae905b68a8a7f2f5069a2846124464a163b652960a7559275311e95b0c37adc43d5355936b3a572f4753a2ac5727caa95ba09372f2dcaaa82c347429ca1449736b4584da969b97e464a95596e64cd4559926ad5bc79374106297f33558b653af64cd4145a564dcbe7ebd))) (br 97 (k 8 18 0x13525f0f4148e8bbaab41446662de41666599342cd3a829aa639a95d1f505355a2ab13da0ab2a6a3a43cab4dcc9193339a941515575b4aad760a6a899a6f355edac4bc9528c8b9a92f99899a1e8fabe9dcd84acd48b4ced69b61425f194dcc99a85ecd66668dec5ea0a6adc49ba0a64c5c3266a45ef6ae8509ae68af6aea758722c8b9aa5eabe675b13d2aa665050f458c0a845bd3397aeaaca7b1155caca5f1f4e8a12ac4eb24ac96297c3cda28447d3ac943cea2664d916a113b1943c4eacaab3e8aba760a2329bcbd056a8a116297c3c998ab3727a97c648cae57b5315125e58a75426a97a156a32c4564a75ecbe1e3440cb115c8a124e724c9529d13950952671a2af3560a4bd592233d17250c1468abd932b) (br 101 (k 8 18 0xa794d52d4f2ae67351591be673f21e82a8367055dce6a13abaa7eab26e675b16612f446ce4f54d52cacc166aaea7eab99855a7f332cc830b14fc4e97b2f99ae70f3d882aaeb76b2669eab609d2fc9adc8abb59369fccc6308b4fe66a397a7c9fab69310f979625c55d82a32276eeb71734fc8e127053795d16649c1696414d52f50620a9fd2d2e2f5053557f1710613a339168382882d3d1f4bca0cfd564b8c793e674fd7e4bc4ea7e9b17c8fa7e2ae5e8b8ab2fd7f2fe2c55a7e4fd3e5fa5f272ff77a5d4c26c4fa5e9d22c8b93e9796eaf82868b553f294bd5f96b4be1f2b) (k 8 15 0xe6ab2d68b45c2326e6497f115cd5724c8889e5f92627eab25cc92fe3eaba6c55aae49a228bb5c8f97e97c9c324a18b87b45936326d649abc49b6633d5e4bc4996e67c14d52944994a9fd2d422bd274188b45d2f5f8a54fcaf648345465897f0f5cc576ca68d2c54cdcc92862fc4ed653da995fc196e5199e4ded7110730dc9b5dd4eb58c9928af47da32f0bfaf9465766e3455da5c7497aee29d9f26d774bd3a25f8b49d165ad2f578ac9536b9fc15572b))))))
(br 109 (br 137 (k 8 17 0x4e49b9935763d651724d97e62cb51f23e25e5a8c86164a9c5eaae3254e8fde4529524b54e9ba1f6b30c294c5a6a5a9e8b925640b153a4b43b90aa726c16d994b61ab923e86a7a95052a1ab9968ab8fa748fb165e12d97aae9d31686990a0aad0a9688f30d928ca0a14b0510ac95c8465564ba158a0c92e4a54295227d17412826f2aea3ccd7e2f49d29505314e241447c85a0a32968a582afc96a5ec54cc6c1f5522a4c54c85867e97d04a0aa71f5f4a0da555558bd264a52a44bcb6576dec9aae462ad2f8c85052f998893e932ab8785eaac6295645c8d1917b0f55cde17255d1c99a6296a4695c3d1f828a70c237916464a953af452c35055fb2c4e519969195ea3e27ea3a3eab48d19256a3a7e4bc3c879bd05658cb25a65a3e28c1519089428ee5ea0d72b7) (br 135 (k 8 16 0x16eb92562b649a466f325727712b62a0a4453a448935952a8325a8885b324af09d2049561a2eb3aea45c45728f24a16e83222c95cc7c2dd06528995592e4449925a4e89daaa0c4e88f4c51f88b25729b12d24caf518a348cc34ce4a4ce22d725a54c2f726264952f4f62ed5b47c8c91c5e4a12a86abd2d314bd24aa0a2e8f978b91d52d12f999168baf4c588afca5a2e9a93545d3f51d262cf2f45ca5dad836cd93519354b4adcfc2aa98d6c6b8bad72fb9888a5e992a3174965623e7b1a48bac492cbc56cadd1d5dbbd06462a4c527e968a9224994e897a94b157aac244bd416ee6b95e6f10d5289322d7abf09dbb9ae2a4c54da5e66cb) (br 143 (k 6 12 0x30cb15b5810cb495115ea1a8eafc2f62292b2452d3348cbf6589d596230514d5152d999531930d5f49d17a5793a86d6464d26a1e2c5fcc68218b4d274bd8886bccd53979192f5871b) (k 8 18 0x55a33370a1a66bd55d2d4b8af64899cbd562ad2d3263a88a0ad71572b1852550d146bd2959215f3733d3f35e0ab913f5592f8c94782b2ca3a5e9291d51c52a0a22d2aaf0a621b5e662bd1d51d261055cd0f3f4ad674bea6bf18a32c1953a8e8fa6590a41ae42762265b14a58291b2645ec944297b1124a88b5c5192692932274bd88a9d921969ca5e4ca23732e6831314e59688e0d2b0af49c6c35e362959688ccd7f170bd445064fd8b50443666c5a832f4dd7e17662a3cab28e83a19052bcbf1435597f3f55d2f6589f97e57c946f28e5da6e9f9f49f8de5fccc99cbdae35d862ee44abeb7a7ebd17a4ac69629af1104bd6d4729d1ecfa7ecb2bc5e92b56d962f4c588afc6595e32cb9314d261c14445572f51b3492555e8261b262f23)))) (br 107 (br 137 (k 8 16 0x21e4fa3ecb4e422d053461ea346c4fc8b1ac9c87e51d6d6b326b5a3eab6aa864785ea3eab2ce364f49faaab594e998deb7a3eab26b192bb0565d1c32c46d764b51b659bc9f1aa315968daae82156d52cc5cd5696aaea311919ae626a1e4b5568eb2e6621ecb2cc65a7aab159559930db5862cb51f1468568cbc47452d935594219cdf416583728e5329d4650567434565572fe833f6a82a2ab464a165cfd0f23f0e32ca3b58878fe2867ecb354bfae8d524d1f68c8c8690d97a7213b355750d5189ca33351135d435aac3) (k 8 18 0x9aa5aa34bcaca5f11095509aa88993170a0a4a9fcbca3a192615e97d0d5b286b989d5888314c73359470f273058bb2c51a226a826d1955cbc2ae5e4b15d9649abe2749a97aa0a22d5618bb30c9786f87b2e2f33111564533451ea795e28c9527292ac4c335542142cb30d11254ca254de272cb3560a28cbb5f99225a50d6c92ae629d462f5aa2f622bb52c51a6c1532d518bd6aa22ab146889aac3125c2936b984e8a44ed745558844a9eab20c9751a0acb87a33232468899632d052fcc98b8d561c7c30f1eb9aca2ecb328e6e2ccc3a59375053d1428f2bcaccfc579666f918a322cbb2cd7e196b290a50a22b95644ece60a214bd444b330d931b)) (k 6 10 0x14b10f2b25a9b23e25f514fc86abd2d95aac264b9529a26aaec3392a1a33951862cb65e5055d2e4d15b855a9d1f284d16ac4c519168f95e888f6232a1345aac3))))))))
(br 93
(br 115
(k 7 17 0x1fe4ea8acb2fc5bb248884ed5b9fa4eff4cd96b0aba24e88a968d47e8a32d3ab319e27e62bfc6543d3365a7c24e92bfc9193e879fe9d6596ebd09d4dd3d8896e515972b13a47c9d888cbb089d58511a2a6e32cc3163455853792c5c5b8bcaaaa5264a965986e3)
(br 113
(k 8 14 0x3456e3450e1b6af53c8c9f1063550e5b9431b05bd049f29d5650c0c4e92e15643abcb76a987270a14165e0bd42c942f5a2538de61b549f8c3abade462dd430972f4ab23646d528d2593a06d724a519255b84396e53a948c942bd65897465b62f4cb68892a468324e22ca791a348c99741246976abfc6185ea725096e65cf487918d52a4a5344c32844fb2d6582c5c4c91e2468d8a77f9238ba9505659ae29c5292e5194ecb08a298de539dc9d91a2664648a36af19657ae5aabf)
(br 127
(br 109
(k 8 17 0x9d27aa50a7a98e609d68a5c9fa9d662757922cbd8995710a9695f3709d2d919428d24ce5a57a9c106859d9379695e34a5d332f1920c94653e53a1442ae42152d2357e4b6c268a329962836d45814e4a99e4a911f434549924d1c57e8c8fa44853465ae14d3353a154a2ac53a14a95ec94ab92e8b8c52ae99ae45eb4626125246ce8ba94c55f8c5345332a699afd710bd616aeb3a1e3e125b18e64e95d89a66852268f6bc6c4dd3326725263395384ea9cc547a364b567232bd5991b4e49ec951729daea309d2166e5863e1530525cc9598a72cda26b8a735cb35e86b94c4cb458a23448b157f11)
(br 103 (k 7 14 0x2371717227acb47cd71964d9725faa446a062ea50a554cd4898cb196994449f9ae8bc6d1352acc5f9ae2e491265020998ca34831730505b47d3246962bf59b5428e829fa6e28cbf9d892cb50f13d35c7f46c8c49d3f296475311a50a1e7d276856596e2fc6b97f2343c2fe46b4a1ecb6a859b56270d06d4f47d0da3ea7a992143ea7a2eac44c95e916a9132c61ad1) (br 95 (k 8 17 0xa6aba9eb54c50498b69928d2f4458a2648996ca6c7d116a8d5458b1244a1414c59aacc9a9ae46aa42cc8b2c8d5294c518a92eb4da32502548314f264a04456b5850b3abd1f6a99682992629b46baa6da09f5c922505322eb546a95ec5ae887294d715e88996d59ec5c51846a652528d9212259a64bcb12ac88127d9325629572bd1f12f22c9f2ce82c8afab9a1e0914cde4892e66f3b1323794e45c4c5cad2166af47e5e2cc936bc8daa24e97a8d731579dd8c9695d45e975348c266ae4594f131624f95245ca752a14b9ad287a2691b55970d1ae29ca92e9273689aa4b0d0b936db4428a997299244db4d2233d06d214554c9364f83cb329986a7a4d1625d6a8464792bc5d42d3424c854cc346d1193687a86a458ad1) (br 101 (br 145 (k 7 12 0x354579b53f20b5720b0f2446491618b59b08c90daa53567a22664d75370d2c2b98c99e97326c894f44f5398bda53a47d358288ba6a9fb5caf52aa4a0a5aa8a7e9ca0a14ea5414529f4d52767a3549d4498527571575358cacc224692a53941a3223c7f22e459b4c5469172dd426490f5d4a13154ebd09b24c912dca76a8b991257a0c1b50ec943ca74e97ad1) (k 8 18 0x15d1e5b9af5722f4b25ac194f59e1e8c90e60cd182a4c2c3675fe9635d0622f4bc993f4371635d4bc18bd4351760c8b94e8c9bc5bbda8c649a28ca0a233574fcde2335741acc87a5e146a75e9418692743d2f6885655d92afe88c9c4d546a735e777317a6894b5cd0614e9390ebd27c93c3492c5d46306c9e1c8304717caf1fcb120e4e6bdcd676b29628c9facf4b6494252cd15763282d8c24f0543d1949905b189fb991959d6c58a0a55c6745cb74192f12d41466aca7aa759ee61a2b0a332747c3450e53a4f2f1426490e326ef3f45e9753262a0a9eae95223250a7e6a36916173ab9aaa6ac3411937916196d761a324a343c3276ab9d3d5d5e88735ca71579f9bc29e5e30ea79faae5b5989ec14c968c4c629172cc4f54b8ba4abd3459208e418deb3574bd16ed18c82cf3b4e67aadc5c9eb460a5052514d92af65b1b)) (br 141 (k 5 8 0x23253d254ce7ebd27ea913a55a3e889234657ad112352e76234a15eaca88a0b17) (br 137 (k 4 7 0x1525e9a2b72cc8791a3463282b5459952a3) (br 153 (k 5 9 0x8b4fe5eac962b70a929e1a59a2ea34444fd1791a9648c8da09164ed112f61ed5) (k 8 19 0x2cca32bf3f16e97946cf8234fb0d4d4bd2cd411bc97a0ad1abc8c918abb55678714655cbd17b2d4ee470f0d5598a945d461aa5bac4ab9672f4148ba8e477b05ec34a93445e9a33f45e46276d559853c34a913f9dc5d476b11f27687cd491a1f0d2f5aa88dcc4bd5f449a25a67a59d3f4d632b9842c94d52dca31991eece8ba0cab946b30a7344bd6adce47632c6b996617a9ab553917b251a2b721f1791d6c24ca786b2c52f5eaae8fc8daa45d474b))))))))
(br 129
(br 103 (k 7 14 0x28cb335c4f64697b2c5b853e471b4359622291c6c81435ae59845a9ecb4457225e5bc7d194f52b44c8da1a54b2c464da42ae4b34c88d4f62ea51694e5a2529322948f24caf26572598b94695d12e43a64c345cd725ea29629cb461e32c9eb5d1f2cc8d2c2c29ae68c3e821ae7d13481294b917224db49fcf44ca363224443ece4bae556d5) (br 107 (br 140 (k 6 11 0x30d5f29e61a7e2c51330daa2c56e24cc32dd473b146db0ab94741344c38d96e1a29992eb1186a36a99723106508c36a8835199735) (k 8 19 0x36d5f14f8dabf3b4d446ca34462eb59261529d2f5375b88f47d86aaabea11aa5298a28c3fd3d1f2bc6a9725293a9717a47a08b7446aa22465ae47a13a52ce45956441a246293ab92888f53d1f14665a5cb632c8f214c52dcd53289c9533753cb49529c9965bac48736cde2c461ae46596e51a74852a425cfa3794ea51868e9b6c53c8b4aae518fa61c6c228fa538decb0b952c449e98651b551a17a4693a5ccf4b128d432311e57a6a4f48da9a9ea232330e9eaf8cb2de7e8fcb42469db453a528549429d31489942bd5b8315471757d3ba18b94ec91a7668a2eb121c8b94f3451730e469aa8c505334fe476744daa2952d564bd36e2227e998bd8bac458adca344d970f)) (br 109 (k 7 17 0x13261a67374fc89c3d1f26e8fc5c27eab25e8ca0d6eab8559922991299464b78f85e94a973262ea7044a328f9b94608f9ba5e2e2c4ab87937578d68fa2625c89324ab538af44d1f43d3a47cb743e1a25d192ad1f193172268fc3d8ad108f3447797a368b851ab68f47d118795eb9) (k 8 16 0x9721a4ec8c43962234a7099ecc9b91a5c8d93ac92865eaf54c9792d4b896a5c8757a329f27a4bd579189d6490d46c9d96923246c94b67e8cadc4bc2c313979ed2e10d354df2f2c55e28a579ed2353ad625ea7318770be3ba5ca74f886ac26acbc4eac44beaea1c4d6f0f17a23e972dcb4a66af918979469d12e57ae51b5a52364857936c697b2f17ab1123a7936a387c5c4ad1e8d9326a8c1d5d370a79b90e4f91e95cbc519ec25c871ac8f29d3a62a644ea564de5e46ab212ea362c444be6e95a26d58781629727e6e314d54be1e4f4b1566468f10f4795e6b18a649dc28d7aa726e649ab5b8b829cb923d3a1e48ba3d8a5e8ba29c7725d173dcbc97a26d513f1b8f88fb25191134f4a34089e54a844ad379790f47c8da5e9acde2643546c53556ec3))))
(br 109
(br 137 (k 7 12 0x4ba3e9d2ccbf3145598a8f966bd2ae488898fa9c6ba3ec315668864956a74ce5e4dc25d4a46cbd7e344689732f8799e29d3933e8699061cdd1e4665e4dd059f8c52e4b335c8f8f8c91538f9af0515659b1421c974ca957e344992959f1b14e2a4a720c975e93258a0a4cc48a9d4a25a5ecac9697b1962841aa48f90ac521e558aa53af5a2b7) (br 135 (k 8 16 0xa55b88cadcee4b8bec5224518a99862aca595b14895b99e831465b95e5589ba8b114ea0a0ee8ca76a324c68a824ca4b5330c6889d88a5e9296e234c94653e55932444a32b62a3c4453a8288f1dd25232b762c7c28cee418c324cab28c990316b71128d2f95a750d11713b3788c151e26e62c444451f571dd258fae461862b451730d395354628c68a2f2330c97a73335b8a330d4d4bc6897b234ce4a2e4c52f4a988b5c3264a4c846c446d828479329f62897a468bc954abf) (br 143 (k 7 13 0x11a628fa122a75b53a3257b110bd6490d5fc942bd324790a6791d5fcbc3160ab715e4e94a0f64793292abd66324ab6281dd0b056893b152649a30513e4c956c513b92932a55f90517e59a959e435854fc99a873b415116b8c53456f1b) (k 8 18 0x52accb90aed0c2b22247abe6e12f37266ab46468a6767979194167ed727c979ae08f9ba14d78293727688cfcd7628d74dc97a649b9af2552afc25ec59ba7e415aeb70c99ba5e344c9828b3132bf52b3c16947acd7a444446d2bca72bd6894a6284ea9c27622b0a72328fa2a4a74e50a4c946b93444feaec52960a3445eacc214d1478ee59abc5eaea388ee9295e4c851a74c52f622a711a529a2cf648b9264c908d4350a2bc934ca942a4b38d94b0510ac511a62c457f17020eae8f1a2af3262faa24cecf2f24a2f5a33f6b9053144ca957e4dcd75b85fa959e1465b9dc629a492a869c8a72fd1baba142cd438d9572964a5babc1b58a29cb72bd3f4ec44448d129c2c51eb34b95223c7f67d0664af62f23))))
(br 107 (br 137 (k 7 13 0x11b16e8d99637916a526e28499a1eab5b8ab575aa3559623e36504cb4dc4cd56d546c55ade7ebd05fcfd356aa364cd46b329a1523b966830cb549678b316824593b1525c9129ecbd4e14a55a6b2f21eb7998b761c342ac834e98a186b92ac55a44bd156a72cc4ed26b121e9cad24fd358c9129d6a8ab30ccf5f6362ac892f4b12a56ed1) (br 141 (k 7 16 0x9bcbcb128c3c96251d2c368ae3e94a998f25894639a519b4c52bd3346827a4f6923c47e34a31fdbf6bd3317a65e7c4e87b2dd62a587b3cabd07230a1266851c4a34454a1625cabd116a881295394448762afc2c4a5346d21e6f22949d5c93bac93727488cf67305) (br 143 (k 5 8 0x296bd2469a9965fa969dc34589aa354cba5937508b732e0a4bd7f17) (br 145 (k 7 16 0x1334bd2530c1be82a7a662e559929dc4498cb9a76810a5a0b3b444af2c5aa1e53962896a7655a8cd54eb442dd3a1470d528a79f9a2a916243af427f254e6762e452d052fea29aa8292a733b6a8a1a721e4594e4b957b5493c792550858b54b72857a53c4eb3a5997b611052c61e9994654ae44fcee5eb54acb12b49525cc35962c2a5355372f62317) (k 8 17 0x5149da6737093a0d7f6bd931ab874dc20c6f4de5f7b4fe7627b3ba595b28667ab77b11f4b65c14888a34dcaf444d526f254e67618ac49aa9ccee96bf17a2762e13a5494324d17172f50d658495318b97b43ad89d4446aa235d0a33468650cd556e5e9ca9e2e4d598a6f171729cab22fd4b415a3350d151cfc4dc9d8baba9f9a2a916e65917344a751b46b994d2fd2661c3445d0d4fe5ebd9d897adca359d5d081a28e65ca6eae8816a8b722ca11ab3b4ec5c4ecadcb56e25f3b6aa4a1bd3b24cb765c3488a5a4eb44868d5444b7438cb58af6670f))))) (k 7 13 0x1112dccb049e4649a8689b2c65a82564508e38191c94419365fa8e1a8d1328896e45d2b28615ea8c5d2595a4689c359624a8bb2d112657221b175fa943ba261f52b4949965895b2c77458cb1dd378b90d1969bc5d062269f205174945c922559628b5f8915448b5744e5224cdb43e9345d0851b4794cad258c35a2d5)))))))
(br 87
(br 129
(br 115
(k 0 0 0x0)
(br 113
(k 4 9 0x2f4db2dccb559432f33cd7)
(br 109
(k 8 19 0x1625c96e4ab44c309d255a25ba371f0b92249546e3e889ac058af49d9ba5c5eaada28f05ba5c5b93aab68911265929b19223444972c925e3611b6492e47a3abd88888c3d6ed7246236222f4cf35d462941332f35d3aa697aa3445928ca9c26d925c89994648c8c2a666ae854a34b78b932619626887a30cd110c8e2e4c3344a245cc33450d32c3c48d4b1fe6635d46a291f4361ec90a2cbcb735e66186a9132d187a5c3b92e59e1e5ba3eab4e835e1a975141472f35d1f86a3610b7325e8ac94645368a478d15361b0f1128ca7a68823cef2f2dd3f43d1f4caad4acb)
(br 107
(br 74 (k 4 7 0xb728c5ba2251c3c8d25c518de3996653916a1) (br 81 (k 6 10 0xcf14d36a5a868814ec3c1e54a5352d62849b44a74e8cf87c6445d8a5896667a348d972215413454d29d3a2754a29b1b32d7586b248b9165393aa1) (br 88 (k 6 11 0x2dccb26c931365b997330bd236469b92687c5c0f2931be766796e20d3323cb7918934cc8f41d2e87b44a7) (k 7 19 0x529ab230a79dc64a6b24ae94b4143451c9f45d3ab097220c9703dc8d1d45d8a4f9724759e796a8d545cbd4792345c29516cf8d9170de3d99f236589732432d8a529e44a1171b1224e97a25d665c91a50b5449a3c918a567b2c6645ccb22ec6a8b1b13a14f99c8d0f464f2d5208910943c9b53327d2c35646968d58c85c942d51b436922a2a746596e2ca94f33d))))
(br 103 (k 8 19 0x24630e5e64b2c59c6c58a8c47d2b20d2325e9a9ea3a08e9e48543d3215d16ab30c0e23585eab83a8c40a2e8350a1a1564991a995c94e2e4a959a541acb12571a41c919b511b48c3344b91965ba22c94668a2348bb2d112de1e18668aac969925bc354646c8148b1413288994da46a7a32459a85230cb3691a48926978d88d4f51b408264c5a6820d92aad35a32f5945192a50d057d1472d4f48d5589ed057934487a647f28cb728296a7691c6e1aa528e2b8b183886a3ebca848d0ee50a65390dab912252b4451ace82122ab20d2e12e45b2c8d344b92842c47948a0c7f106a31468bacc235231f9191f32ca5564b913261a8262d3495a475d25e9aa7630cd1958878fc348d8781e5a240932629664d5434d2342cd46a2cf632d5) (br 91 (k 6 11 0x5349a8ea1ac51d441d424a91247a744eb54d10d52765e27519208a2a949d9e8a52750e2852d275195889d13ab10794ea1b5987b2cbd) (br 101 (br 139 (k 7 11 0xda54a74a5051cf48d6a98a1a2d99373310668a8d3b2314a26a68a8c6d5153ac92669a8b0a765eac84ed15610f237942d551b1a4d420d3a37992a3566fa588519629d356ba18b334e53128d2f2c51b0f) (br 131 (k 6 11 0x4694a318de4bd044cd3a8d8dec914658c3ca0a3a2c4a329532314de13b41474a568aac6893d53682b4aaa23428cb15593e9d5361e2acb964cbc1630f554c94653a8d89791b0f465aac3) (br 135 (k 8 16 0xb995d436b27913a5598691ac43550d4f9732358655a8cb9b761a373e3861dcf2e47cbc37943287592c52b558f60de55ab3470deb14f9335ac8b3457f6dd434ae5e4bcb116297aac7bcb9dc28cb11bcd12eaaca96c3a399c1bc1bd62aba38aca23474f9862e6ddb4647b2f4797e1c1de4614fa09122469d295a2aba3846aae222c4f60ee6f096d05333468e98aac7b0de4797d9cb091e28f0d3790d3d854a74c561a9c1bcd15584d9e4f64f8c5618aaa86d3acf3318747186a7286239ae5e97) (k 8 15 0x86c8d4d29ca0a8b474d4c394e5a545a3d2c1e452a1e468e90d47523a3d9c67d695168e6194eb114a4e9aa47d4f354a0b0e999512853a6a864b0d336291e8e274d531450a1eee1bc68aac4354546cab528d118d3a6aa1ece23e5ce9e6ed4b2ae6668d1c51e66c6e1cb4a82a2a66325872ad0f672b8434cc7f10e48d628d037d06ceaa9679187f516a2ab1334ea1a2349d5068ac93b82461a47a8a8d8eaa5046d055691b542866645986c51421d567286669d4b86494230d2f0d1cc8f18b6109d64d154f2f)))) (k 8 16 0x235192ad1f6117a44a6abcab22ad2b21e8f11e5383d341b458a349d2f51f3911f1431741d1f1b26e9e89d234bd3151f11087c1ec20a72cd3a4691962c1e9a11a9ec1cbd9c8c52f6361075091e9d13aa72cc8d316227b050a760e2f8ea4697a1568d9024653a5ec1d174a9124ad2f21d0745d1e41d1920e6f325a228475324ee25f374449cae7172770753a8c107444daa12a4b311f55a1ed14a86491232a324692ea72c468a3cb34ea644dd4747d173589d2d2acb160e284993b88d25cab46448a851e1568f1ad071dda225d1928566d5))))))))
(br 113 (k 0 0 0x0) (br 109 (br 101 (k 8 13 0xc23cc94350f23a9c492a828ba66b95844b8ee5ca64912c411e559fea946c1443567919465852b26c4351ab92fa86b24b19987123c4d48564962772dc974c9614ac4db6635dcc632e695c8ca38b88b8ee7b0f23da6433a2e3bac49f2ac0d7331988639a5da223c5ba2e6b61a7446946264612c34145d8b3453a1ac89274a0acb7d2349693a46e2d5624b632dac6afa9291aa6ccc46a8e8a26b6328dfe505315457f584a0d644ce241e5325052ba68311e64ac922e68da61aa5) (k 8 12 0x274a525492851a67375e99e55459435a2770b728d23688bd5948d4949ba472f649868f24a5b84e92a5ece52517b1168c7c47916379562f505275922dd9e08e86ae695a3ebd25488a3e9d68a6c56e46cb895294cf234c95354656c5ec8c934cc58972a39283ca1aa50a386a544e49b999468ba744be6691af56e1569baf50588b5c68a4661846a54a512a1fe55ccd4b2f4c87b132b92c4549128692b2732324d1e1572325f3324d32a51625288fa6aba868e242a542e4b143646499865cd333fda748c505730d42af64a0f645a6691986bd25622bf)) (br 97 (k 5 10 0x62a569f2a4d110d50922344b12050d628a94351a1334d2350d4ab3cbd14595a0ee7) (br 101 (k 8 18 0x4c97258b5439956a53144f9534d0b128e2e4f9528d13e549a252cb45fd439792fb98a9589433449b5185cdb361d9bb3955c5afe346872f13254ac468a8ec61433c8d7591072f1a2a39d88ba76c1a8c29d472f152b195c345155ba18bf4692725e9aa82bf9dd3b2775b0b122f733bac24dd0c8bd2e1a234a5172489425890a52c35164353545c5fa350514e4ca755214186a7e32f458bd0d5b52d3e2945cad22c54b0d1354ed2586df45c9335d4145593e4ed4b979629d68bfc3247b20d3a4696126c9d962519dc638688328d434cc999470d4584be1a47962a516e58a7552d716e4cd5d1623ca752b18ca314631cfd3e27499cac4cca74ecd55229459d554f84fe66c19ad568fa75a307) (k 7 14 0xee25f6b839ce28c9b24ce74c92d435a239cb192b3cbf12b20d3b26e1a399aa47c9b077b3cad561dc6294a4e992d1254275a228c68b54b786952234b15eaac55a4c2233f1dd569b6b868d6cb3a668fab6ab24c9b5f851a4abf56cb77f9cf23))))))
(br 115
(k 0 0 0x0)
(br 78
(br 113 (k 3 4 0x36cd145c97) (br 107 (k 8 13 0x44c794f4b16183c8d658b0e4625c4bc3db6325172c53ecb09f659a28f0cb2151b6493b87c1c2c4f246ccb50992b71025b9864f8d1a0853adcc31965b92a409fc45966369865f10e58a3d4218a8b2466d254810b92c4da36d1748da230d4d1d52a3450279878309164fae4d523a58b44a7314b3418206728cb0ca52c4b3468d123a91dd45c94a61d2c2493f9d1968394b3526c41d865289b5bd3441d865296e5d0d1255722048b5ba1592a3) (br 109 (k 7 15 0x48d2d2dc0fac387a2e1870f2ad3e12e44c3d232ad6e53b2c0823fc1d4ec9044c3d2365a3c45c8f4b883a22c953a6c8390a4796e9505861ecb41d2e47865a2283b254ed10b71961e41d1ab913187832cd12c4f2468df0f4784791ac332d3e0de3f92f1fe0ec94b54e20ec52f4ab29d6ea3) (br 91 (k 6 12 0x41c9b0b6a70be539bc9789b29c9d937078790f4aa8427a5b12542658cb9183cb2c3fa865a29c3c89789942cb2c61e4bd135597a32d92a9) (br 89 (k 3 4 0x1171870723ca3) (k 8 19 0x10f08743d424a9924d9724dcc912e63c9b5065f0f53c1d1b27c1924ba571f41c97a270f53a645e82f61e7b53825c9b879e41fc6b22e1f2f61899a6b0f21e64cbc778b89712ec3838794791f29e1fc8b12e5f0f21f2d4fa7a13ec94b44fac25c8971fca761c3e2606722d3e8b9870f41d62cb050ae4b14660e13c6f4bc284b9959370f1424682d74fa3a6e43a0ea11364992a359e486a361e8f26e4688f83c5c7f6192321c4bd928c9350c59a912c92346f02f0d66a37a850d142951428119265b448c972bd878a13246897acb41e2ec35381e61eb9192106294613cae464af4b12222259246a0ec387b2c1e46290a5eb248d65c5d3ea3026cc3978662e98b89c3d964a8284ce4dc1d0e0772f8fecb5183b8c383913227074f4b15483b92f0f978b18fb2c954f94eab))))))
(br 75
(br 81 (k 8 17 0x22ebd17ac92a45eac44fe6e478bd3260ea707f4da5e4f91e11e97cdcc9538338f29b2764d9b68f25f138789b993515d43ca551b23427e6e8791927e36bd83b0c2f60e4783caa28dc1d86ab13641c9b1d4d561adcb32461cd92294b92ac53d0d5866a98a5f5113e6d9573f29a648e2791922ace2a6cb61e538ab1d455b14b92f48cc6e0ecb1a25389d89635ab73f0b19d9fd0f498953145c9f4a70a568ac4f63550f43933172659f53e1a286ac5b612a868b9285ab7524687d446a91e6707f27b4727e9e2551ebfc6c53d0f62cb586d708d46d0d23c42aad8a314ab1ae53b0cb74a89520c8f1195598acb35d4a35c5598650b2daacf22ee3) (k 7 15 0x19e61992cb2248f2e4b335c1a30f2dd962647d1b6d143cb76796221acb20d924d91722688b3cb721d722c5ae71a9441c67c450d0fa86add866b9c69509fcdc7f8389f13f46d565cc1c6d94ea7c3d17658cb6b883a367b2266db2d860829e90f4b5b68bb2d6ebd))
(br 72 (k 8 15 0xa72ccd716e6d98627a89add56468b735d4271af4d133c5897a599b6678cb559c646a9438cb130d56418c350a541be1e4690d5088335ca123632719561865ec3c41cdc5e9668d16e6b99ea1196ab38ea219e314bd879c7512345e9aa2f4b39ba1a71a8471c64aa1030f285192ace3156370c5255864694a294a15b966559c7513c8a519e65ada8697b0f17a8d19ea138c6796e71aae7e33c67c8c4ed8a36c834a97a71c645baae362dcb126e8d91ec54346596e71af65aa3) (br 84 (k 8 17 0xcb13e99aaca115729d9e9baccb90cb28d4e4194259b2443d1f6594633d378db0c65b5c146cf0a35091a86a9d8610755b3d6621e46b3d7243c43d42c35b845a2ecf19eb326c86a9c5392b86add9233c1759e5596e33c9a156398fe4391351b3cdac920d0f688ab43c8d2c4c33249b29db616e59986a12345ba1b0f08d8da6e86b25ae71a5441d5641d1128c85649622cc4455645a3d7228eaba1ecf03baaca323d9f2f19f1f45c4c96645c1d9621eb94dcc94f844d56cb25455ae4146cf55b44835b887a2e3c91a8393ecb0b728c9f6591ecf2546592ac926c46ae5b61665ca6e8d16e445730f23632a1ac96b9c6a50359629b8da225390f3247b54c879931714f2365883a1e9f5585588241b2cc928d6e14e2256f231964d8df0f1966ba36c90618399618443c8ba0a256e99aadb643d230f643d2d22d1b51a84ab619c6bd) (br 113 (k 3 4 0x17aa123433d6eab) (br 107 (k 7 14 0x14f33c4a99e6598a58836a1ab9294594fa52a1aa6a54a6a2ec53cc3c2950d87cb49e82dad13ea9a369e5621b45516e795294d0a5a6ced3562c6461a2e539168e85c9133516e811651d0b3268fa790fa45a15aa4f4b7283071dd2aa10564da8c8b286b0d8a408a12252a52862c6c7323d0d588a52849559a344745d172599b52a3448b172c54291a2548d32e1a46d0d2e54ac9) (br 103 (k 8 15 0x2cc4c8d2a15a4c928a1646d6491a2566599c570f236aea428a11f517072dd563252d465238d9191b4d147923625795a4c94b61ac521a192670dc5729e8c99307558ab43455a1a8da7f132370729d6e25683aee2baaf4d29cd10bd8623640a1ac92856695067345964792a4bd570dd4711a8ca1f0745d8a4348f345625b896a471b23d0d59a9423e3262810ea69e48b41ac61e4688b45d421964091e89a858611e659426715d565b88b91a62d43231413c94246c6566d5) (br 101 (k 6 13 0x232470ae8fa386dd1c14c89a3a7cce29e9f3b8d52aeee5352b48d2f5e6ce1868f8bc3c8717a91a2ea706155a1e10a8daad7a6294f07) (k 7 19 0x10f2357a5c89ba32a123420eba9554251d16968a1248c23149521cf21e48746c3c87c5d868f0c52e4c9838315428c9542a8eac92352d0ba3e8ea9691a7961a9c254bd11ac561a2e9f1a2588855e83460ebd234c943843895234bd83a3d8620ec34faac2f63226cbd1539ba0c6897b0787841cdc62c1d5612b0f324a1434d561adcb3)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1.main
