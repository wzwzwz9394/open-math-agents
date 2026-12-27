import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1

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
    ClosedState 113 238 (0x90100000000000000000000000000, 0x120504000000000000000000000000000) ∧
    ClosedState 113 238 (0x30100000000000000000000000000, 0x1205c4000000000000000000000000000) ∧
    ClosedState 113 238 (0x10100000000000000000000000000, 0x1605e4040000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 114
(br 133 (k 6 13 0x313292a45998a9691ea7a5699a4e4f653390da4688d2c4b5518ce388b53d8a72525091ab12e50a1726d235332514d94a729fa6eada2a2ce462d64a93c444da6ea99171b) (br 89 (k 7 14 0x8b24b6b0f64cd2c7faa64e9475b99847d3b452daabd4c92ca6471125e948aac851149529919864fc544e5feb0a521624994e4f92eff2729ea2a9d2e43593a4bca5bea3834ae2ff274b94c891a2a90a74bf31cb94a54713) (br 97 (k 7 19 0x4cc949d4bcab8fe19e9b1fd1753cbf4bd465b8bf57aa6a594e2fca30f644a62a799c445fade978a92fca388c6c9296ea39374951f9191f8dc5446c7b17254a6caf1ae862de3e53c3c59c43cf6b6aaf435184ca1ea92fc87a8cb98d8992fcb929e4a28cbf29e2313) (k 8 18 0x13e8aaf61d9314f62e45afd2b43cbdb1e4f9168fa562b2b5285fe4e62a2d622b716a5c912528a52262ac7115296368885ed8f09d175fa6c8720c8b6f9324b831536df26511538b54ac9b678b92c51163c4d551155f87b9b935535114e53789889274b5ab71743c25d36358bf274f713a1850e5a25e42aba2a4569a9c9292864b1312589c5d0f4be760da3d99f139982962236a262946b27c938aafc9721e97ade36a3))))
(br 111
(br 141
(br 105 (k 6 12 0x222baa5a8ea26979113fd139ea74b71074e8b52dd2729172548bd275055584893aab5a90f1dd6e49c7c0db135b93641c9b27d565792f44c951a5694a56a12aab2959715) (br 101 (k 6 10 0xab2fc5597a14b1144e7a9d13e409565e9265fca44e8bd244955594a5fc5435a864c44ec1c94c553e454b2979254a5313a91545d0722a45937139593156d234ce1eb1) (k 8 18 0xbf23c8398cfe4cd4335c7c5f92a35c544565623d3e87ac435a748f97e1fd6f11595a766b47ee62c4a3cac58d6c87c7ea60952e63e95d8c8fd4cc62b69bb1487ac495c7d29a1a6c13a94a3e9b399072fe667b0a5629123fa524e9152569ba868395e9d55a0c14c29a6ea62fd0756ec626d073189b23cbf41d068b20e5f90748a3a41d0623aa3a72889fec50f2358a3a3b395f92b152872912245491496731f1154fac536930fa3892a5091252952358b52958a4548925c6b5b91510a4892eb74d854a7c914745a9626b18a4be528f8b72962a9b638934757e2d4a90916292a4491d49adcb923a3bafcbd3d849adc99aa4bf2e4bd41849adc9d14a4f93ac7284b12a458afcbd45c4d23)))
(br 105 (k 8 17 0x10ea92152d1424c96e4593b4792e4d82561eb921e89af5122a47f3ac7c89a5693a1e4ad0f88a3a48e5a27295c4d3f48cff2269fc1d0d4765243e8e2569cc4cff48c91c451d9e889a0eb32ac89a1ebd2d63e9d12147e568e9062447520c94c760e4b61a2451d20e0a4f93947c8fc841a55b4bd665a99733898a523ea3ae4b732e1ea720a419fe23b0749d0527cff5a899a524ea3b073fd96930993a93e3094e0ea9927d3a2746d528994a46d18485294955b9562cd5e1d49d09f4eaaca72949521596142a08f2358c3391a424a73694a41749f494713c8791e8929490f36a249cad20ee525bd12d88792270a28a757a12ca724c499429f1266708151e7235926390f2190a449091ce526429646922690ca44fda56b15) (br 101 (br 138 (k 7 18 0x2f4bf09d5e98e4cd534ad56215625d485282b8a6290e2732894b41bd665597a4287d58838af42e8eab12229d214953c84e92a791494113a5894a48e24369077f163071c5b121561444920f23a92ab11628534da41e4ea48946529614e89eccd2154d2b255565f8751f49f165629908f5293a43cff558ab6397e2569d5ece42ad235194e3a97e4289f4ac752564fa7562247554fca39fe91ad23d5057b29) (k 8 17 0x89a2ec72fcab2269ca3a4b5354fd1d8b9fe88897a229ac3d3f48d1d0bd87c5c3f92a97c4c55c1e6648d0723b3da3a7448851c1d0d414ff44d665f899a6b215e886c4d053fe7aa722e428ff939529f8ff4468a17311476721fc939089f44d1d45e5b2921e8b835aab0f4344ea728bc4d2e12a9d4f91e22e83a269d0a34bd5b4e9167948490a3a8ba45662450553887a751d4350541c8ea4e9155b3c55483cac67c3e424151343d524ac6b07d194f2548b9428a952c3d1728f059695151547575294f433d2387a2e9fcb53ab1)) (br 85 (k 7 12 0x4551f54492a3f0508327eeaa893aaac1ca893ab1bfd2d13949d218f8b12d24cc7d394a62aa1890a5a8ac7e1a1062996a5cb3cb125ac4a7288a6b334561e21c95564c3821b3d5f212424ac54a3a6ab18384e922a72c5ff2b) (br 137 (br 73 (k 8 14 0xb326c7b22c48a5a45a964d8b329ca92fcb74b49b49d07631378a85493a9f52e5b7125a25aaed9d1f4dd360b53c93a5196f5b3587fd6cf60d6aea445f98e7527d1622aa6a468b26c2a53b711fc4c93dc3b32baac6a884faccb528ca94ed6ef64f54d1166b5cc9711a3ea04488ea9d4b69627aa8a2b711339aa2a91a235bb5ce4a893a275154b539b589d484a6a472d29a25cce962252133d154d94f47d8b23ea6a4683d2d171d) (br 89 (k 8 18 0x257512a4b519e4a63a274b54f8c516acf29292ab2abcf6572d1414ed224a53e4a63a95c541a5022ea229a92d27656564549a42762c4f8ce3dcaec64b45853547cf64bd8d3bad95b4ee5f3319e4da96958b7b3d3d4cd1f2a695c5467a7a5051d8aa3fb31e825a8127db725d3abaca4a5a829dccd1f2ce95c544d652264a726c9fa98796ab149d8c74a553b3ade93a3ecfad863aae51a74b098e7fc54409fe912a6e24d55d09b8aa7695e1d9b0de9aa3f230cfb5ab69dcb65f3904459e8a9a63a5452d95a724a5152528fa2a67ce70f21) (k 8 15 0x50ca129633ca65397e4b04eac4b72d4b98791533e3a489ac22b0f5896c33e3a33d3d95862a94cf9c91f2c42569d5c98a58922cf87897272a512b0e5724894e51962cf908a528448adc5b946c716e52ad4b12fe2a9b0a63b97e53883a471d4e48aa470f244d62d88fc3d39272a99fe94a83151229cd342454e51962cf4d9cc0eac55395221a8fa1ea75c8c5224a75b84eae4912859e2457e26cbf1729d224cf29d467b0b72fcf6678c517f1527425a90c357250946cf097629525b97ea74da0c1ad2947ca72456e509525884a922b72858e5f8890d65090f5ea9c9d2c5468b))) (k 8 17 0x1055551d1a52f3fc7f921838b68fdac45505aaa735b272969154e52545d1122292bfe7a47c53a3f073fd1590853bfd1797853c54a93fd632b28e24a90d1d5583862a668ec7d172c4495493586ecf962b1c1e574b10749c835fd4945cff496574313e3fd5b49e7248527a3a3a454ff95cec41c8b4e8b248a3a09d41922a78a9122d59e5890750ccf878b528f212b65fce49ccac9e9295f94553e5e0b34f909622c52d95c54a2a662572f2c4bf8ac7c8ac74a5a7648a571750ca28a70decf9085fd85214a52b8a8b1a8e834ae5b0d1465f9479089d51d631a667070914e62a83bfd662aa9ca8e8ecf441d16bf2f7210ce88a3a5260e8bd2cb112258a8d2723))))))
(br 105
(br 138
(br 78 (br 76 (k 5 11 0x2a54e0e62da9d135995e389d41bc85d85668da0c9f14b5990acb) (br 84 (k 4 6 0x44465aacaf41cb3222c3) (k 8 19 0x2570710a7546d112222854620c714799614647ad497a269095651b0ccb2cc28af49210f070fa38a8c5e966cb2141232c5d1ad3d44c1d8c2c292624c8550a8c3211d8d9ecb31066b926a3166cb149850cbc2944b3a7f6f24c659667d3cce427a512049190e3e9e4518a6738908ea8e0e1e636888836456d29c954787965907446d242de483a36b0a2232ca35bc514b4932486b8d72f44c1db0a49a8c950c859b2ca314ca44188f9796f1447d83895a5b518d88343e2289))) (br 83 (k 6 16 0x5aa3c73222812ac548a56490b6b9064f8b52947b4d049a64cb254a13c8923094a1c47927d6a548a31ecf42a4cb2bd0a4bd255acb44a9422544d549323ac746494b0d) (br 73 (k 7 15 0x184a90a311e4c8f2af32cab368791e8a6ca5691a47930864a529eac28ed349954a5428d923c90e548a328e6d1752a851f4439524a98e65956a511e56cd61ec8f0da3ea145d29aaec952a23d0e12a8f494b79e9259084aa3d46b5) (br 58 (k 7 15 0x2bcba8ea64a12f4a0ad29091b94a22284a51464a505214c9b4368f41b532529240da8eacd32659864f9424a87b32c9f5e9e44e54a3c92a61064d7499978f2438529326d5b8af61a1a85132308d27d23a3ea7a2648512a42214f24392aa9) (k 8 19 0xa11f48525264a5444e72b4a94991361465b98e579c43c9468f27c9b5a81a4aabd4f50d17a579e4948922c8f2649b46550851ad44f996619e4491a427d1130cf29c89369284fa1364793e50ad44b5922e90eaf30d0a534bd474144872056a4d93e509466197ac91f42f6523e8e45191e409e52a16a639567d13440942bd0c43d0da4298e10e4f9c4444e29b5ab2442992639564952842adcaf2ac619f4a54c9fc31c8f519360552eadd0d1ed4228c7b1bd5e4f91328caf4c8a31e55231cb344c4f62289a42a913e42a64fa4b53d1350d31c5196930adc638615ba423d24ab32d2c4924ab21a9894643a4288aa54a0c23cd34308f264cf44c936518d7559b4a94a8c9144509b433a42324c2288f4504da490ba21f515052192892389e57a89)))))
(br 133 (k 8 14 0x8790f339264a51d41d3b5110593a7e2269e9473352d3f889294160e47495414a38d91187aa44950a598f6939469f923444a38789d47c2555e4f93ad78d92915e3f9fe95ccd3f83ad49192548ebaa49314f65623f3d1af4b15e9da8e3625292cf5134ee4e23e98a4b5987ce413eb34dd13518ab1569d08f2ad468994e911728514e4ea26a965951184890b913499529b4535235ca149c8b34c54da8b6ad084a1c89ab54f64a35c9ccdccb27d051565aab657a8e372d) (br 83 (br 135 (k 6 19 0x1234ec50c4c13a6b5553183a5e519169d99655ccc469334ea3b7911391ad24485d2751d83a636f13a8ed94a29564e9735b2d29fa629d90732e67514344760e5ba229ca271f) (k 7 15 0xd74851f2672b08b4e91a8ea52b2925a8a3e244834acc999c1c2ab07476669ec1491a3f0d23a5aaa2489528f86f1fc9f47e431312f91a4a95907575474f6428fa3a9d91f0be9793e8fcce273905bacc59cf51f89a1b2d)) (br 143 (k 8 18 0x24c5cab264a723c88ec1cff4352751242485139ca5a2e49554cf48984692a9390a4e96ca4a5a5a48891398b52f5132967220eb529495498e44cc9941e72245133989e4b9134150a16e5cc849e9e4a8c1526430b741e724c89e3989f42882a7ab5244a949d394b521499349c89b3992e4285cc147948526570b93254a4a9365a8bd4f85cc144f1747915295499666111b44d6a4892544d079ca1e9091343d0d968852d4910b982cb5266b1722a9323c8934890a25552599d49a9fe948ab172a513e8ea1e7b17622978bd294a92d4b92ce0e24652966752449f4784aaa493a5a87ae50a2e5329d1054fd6e5997a86823c4a5cc152f1e44ce9a955491b4bd114e932105baadc4de368f16f114bc5c92b0717ac6a7b25266422a4b90b726cb32349f2949164c4c8d9530f16e8dc365a89) (br 148 (k 7 19 0x2d545a68ba9ca3a43a430727a90c450d16691851c6d134bc5b43944d3732cb99c92e54c860e44dfe127214b61a1668327e229d16a908954860e7fa1a13925e4242c1c6bbfc90a5b0d444b94e9ac83a1a46d0744483ce5450b947c853a751078da228ea1a4e62605cce53a4bc1e42969fc4be3689a1a44451c6d5246eea3fd11939134bd0d0bd248e22ec1c3a93b11908215931346e5a89) (k 7 15 0x4d56948d2b23b1b4bc48d96519331312f86bfc2249593e65cfca58da471129e9b91b959ae9187f0daaf83883ad4c735dfe27259a5e28d2badc4d2317752d3590a364bc9158e2695c1c30cbd2e60e41ed29fa470f15e3fcaf1fd2f418579d68e2cd3f958b34f897c1ccb4ae1f112468795b2ce271d12f89cb53a46d51414ff214914b4428959230744e421669f43e22132429530f96a751333))))))
(br 99
(br 141
(br 138 (k 8 18 0x5f5911445452da3a5629b614ae3a14da8ada8ea8a652d71225b51626e26a4bf4f4a38885fc752b9887d535114ad1dccaa44ad1d2d6a2476c288de451485d4511a3a562757528f612e295cc5114f94728f2b4c4a6c45136926e27ad2969522bcff5cd534cc835f8658ff2857e9318e964ce5e618c3152b732e26275473910a47895498c641a2609b24d7f534ce162545d44caf6188924d1351b24a38a92c4ab162cb28ece133b3a54b14bc9796f13958a123c4ad395a9b64a3266329) (br 133 (k 8 19 0xd51dc8f47cab1229cb2c354a908e2b9523394d360a91e4954d9ec854f8534788f6595f43122508913244b57e9ece54a3fca232c5154e7e1aa65664ff9885fa6c5fd0c470ec3fd36528bf4f952532ce6b1dca1a3ca1a72cf9ff1f2965fa86bba3e7fecc4e9229cdcc245395f95eaf9fe3b91e4e63f633d89144a4c8e8b1448b19886b1e50522cf6630989fe934fc8b5f8ab4fc9f24d97330a54fd3122596225312951e4d8f62444e53d52a632d2a57ea3) (k 8 16 0x25c89946a521a7fd6c619468b9ff3f17ebb95e619fe2fcff25e261963b97254a9489a5d3f4e9132228ec3cff44ccc2e6930a7434d97e6592b32d4d25d31242898892b8b84ba4c7fa5e8989ca466452912ff1530d415263fe863182450a6a96ea512d5b9528925e2609d88a52869fe930a94994c633d916244a525d311ec2dd5248a42892b69d5584b96ea9284479429d2ad871f14a4b93108f24d528915224a5a4590aa514a9d6587744d0f23d862a52125cb5275564344fc4c89c3d46b114a4e4d523430a9642a727b0854e52617f5b524a6a98bf3f4c48920a3ca5c4ea95361124ba62d52d49c92e7b2dd56c5)))
(br 135 (k 7 13 0x454ada3ed5494b712f5893aa3a2a23f1167a76c3222a1a729291f61ccca1a66a308aa744e8a6274535594acf121a0a4a8aac54630c44c549cb14b15b80ee44a7556cf6ac4ca196318d1e22b2511f394d8af2a48d23d470b111b49462ad2f52ab69f9524c428d335c8b254a943e91a23552895885488f58cb49125a8ea7539858892c459294b71125b8b3792c288aa45bce62acb) (br 144 (k 7 14 0x1aa2dd664545cace3e1aa9ca5e9296eb3215ff2b28c275565f96a528b52ac8aa4c7f8de8facd6e33c49c95152dd0a23b43445254e4bf5184a96247d3aab1392a48faad3ab313924ab22c952a56ac4c58a5e8ea525a497a3aa94a62a456221124bda455e8e95a3a92a73150be588deb3898b1828a5c35134f52912954e8e9ca96aac55fe8bb2c2a4b38896e51895c45258fa2ec3) (br 150 (k 7 14 0xcb139326529e84fadd2f2158a2a2a317d9f1349413e48952b7356271f197174750517e47a6e89851a451d6a8a3214d59285fa8e58a0a95d4d632cd1365c2c09d59c858995261ce54619254987134ad6e584b0cc4b0da529257396592b47c4ccc3429022ab249ca44892c64b15) (br 153 (k 6 12 0x14521649566d5067ce4c989a2e8ea0a85a8c51a149aa6292a3a8ba8a4ae2282b2c139859868b9ec718893930d135192930e9fd1d1d4ac95ce59715) (br 156 (k 6 12 0x14d4757ec1a7b0b50d2b4bc679635d6d2a0a6f131669e93a97bfc28ccb4961697a5661a3e11dc3aea1bd25a8adc9d13aa3282b4b2e2715) (k 8 19 0x4449596e2de266588eb2c8f4bcd54ed448525258a3e9d889ac51f44656092cb14c3f0a565a3c8528c95c46164151d444ab87e4790a51a230baeaa447a5e4296eb505064e54e52b0929193414de5f132aec395f2b5b897c4d1751a1609f93a5e8ea56b4a628913144de459093a5697d451d534ca148958a6d22888598aa427eea2b90645d278ea5729658b332ca330c94a570b88854592b0a825d1933d1b436ca64b151156598745111658cb8a94627acb1c51528c94b5543859873f)))))))
(br 90 (br 141 (k 8 16 0xc551c9d47d3323e7b0f642c4c1edae35d1e8f93e55c2c85a8c1633348d7e27cb148d53246bf17e58add360d65892a9b41c41e72b4a5247afc9c92264add2654c6287f2fd1f3fd26b7276262fc20517295ae204b22dd37254a98e88f254b7649072053e899fc4f8ce8ea2664a4c35e72b489294a269d2c54644435a5e5192b89ce45752b444f36912b246d2692ce589673162692a62bd8b14bd1195ca48992a58aa55715) (k 8 14 0x39892c1e2699aad230ab6793a58850a62a735c4eb3cb19191ea319e88956a18ab9c8cf29d470b0f651851e670743d2720e47a4eb39589392e8f1669b8814dc8f4a54e23d26589395a5294ea8e462aa98cdc4cd0fb3937a591d5f8c95e5399ec444e93345e9628cb35f8a32a56227e9556c5199271b3c1c504bab6a5a3fd115c67a5c52b9c89caa2bd536532585843c975592659c1c25b29585029b867398932ce6b5583cc749f43d3a25f7950569aea8c51845d2c4fa8ece95abab789c5420f1355946918949529c96692caca313951c8c4e4718390a4e56e92c4e2b21)) (k 7 14 0x5bd45471ec4cdaea7a56495114e5370b25a9c93a35d4f20d079990d8a89d3554f172a9a2e45d0647d0e1642e36a313a41d5b628c51394447a93b3d1595848a5a54a2b2b99888b5c88cac9b23c47a8e16ab08ae5e564ac8e2985bcaee6bf8beb3899cae9e4d5515053915d64d3a9cb3c8697ab12fec5256a3a3aa0c560e3149d25d0748d474551e52c4ea8a5ea5a86cad4ec3))))))
  · exact (br 105
(br 139
(k 8 19 0x36c5491494852369785886b93eb152a14172d74c54a6d92827cd75b97259a962b2d22a9692d2c58d429f45d93358855ccb28656495224f9aeb712d49d1b4286ba16a23089f84ac4b352c351d12786a7a929058e865a4421a82ac64a859688541d2d84a3423a95a7b1512305494855b972950b95185d94e89c350a46442927154ca0e9d13a9ca7a92897a1451a765a1461cdacb9a364aa94938a85547d254a59ea4b39544611b48523659883529265d93e1b543151b948a2ac68912249327d0b2d5b8cb275fe45497ad635976b76ba0ebd04aa0a428ce9f8d897a0a89c749292f8aaf47d09f58a5e9bcb56e234b124c4ed064a9663b8bebba269f2c69b8b695a3689a4eb7518426d68dc752542cff29e0eb5)
(br 127
(k 8 19 0x46c964e84ad49d40c6582d60f3392af44945dc9e8a4e9964a53d49d25236130d2b24c4b358a5e09ca853b5266b3317665d043a9973d2ea5acc52589a864c565818238d659ac53d8483990a4dd3daea12b193d9cc96164c5350515891a48a8325868b32d4bd24a9ea4497a969e8bd55ccb838978996752e129dce45e93a8996a84aee46fd142529564a95e598fe5a86b8f69bcbd134f64a0d640e96831425990a52b5c9f1424295e4f92ebb5b89f274bb4c8c0a850313626f2f4953e5baf435d7a4faacaf09ccbd4b9ba4a89ad42de5e9eaccb92669d89ca82516146789a4a9eaedfa2dcab0949557a7e956578fdae94a9f1565297b3910e579724caed9715)
(br 131 (k 8 18 0x4e5550a5cbd6aa88b55466216245a96b51f48d0351756a95939039c844d6eb548e371d2945aa8a2dd4748e728daf42f6668e88ec9d6a2d51d8d88da52bd47673251231ae8ec9e8a0ab42e4ed720d1d4ea370d26a8e891a37452d6670526e28f4b6edad9c8ab5ac6b91f47156a3cde4a4d5054966251e662bc50a065e95f1d979374be162c61a26f5f29f6b51cad9572f26292c2e2623c85ab655abc4796ec7af4488dea789e2ce8e9429557b2c48a72a3d5e4624b470952f56e3da471d8dbf49289b926a3c94aaaa2a2a72a3c8d1b7e8baa9628562b51d47d2363a52824483aaac6a52361b09) (br 107 (k 7 17 0x31c23d3d96a2a84c953914a4bd814b62a8ea3210a92cb60a84adc990ab0a72850a4aadc508febb31c559725d96e4892a50af5fa1765c98efd4e85b98efd1fa92a7abd296723f4a30feafa5e5967eb78a8bd938a184c4c14ab1244b95950d2f65a8aa120963d9269f22a49a9cab2bc5eacc96a4ac77e915425393f47eaf51e226fd4cc2c475155ba768583d90e5bc751516e9dc4dfb03) (br 99 (br 147 (k 4 9 0x24452c951d10b4251392a6a8e9135bad515) (k 8 19 0x9da7d1d2dd39126a693e59a8624ab54b49d8cd1c4f63a48a722629ebf53950d1b42519a3c8c918b751d239fccc8eace9ea328a8a3ae28ea72b116ea38dcdc8aa724cd1509d414b54fc656156d4f5247e923374c51d233474e6372f04ed2f58bf48d274a329492ad53e1be4628e97ac50e0d665bf4a50ee35ad56f1304296a7e8af8aa372f4f92f46d0948a724945ad557122a9694a5aa4b392466e4b539424b527491a5a1ac8f92a36fda3c2c5791350e5e4551bafaae23689cbc8724e9e4566f03)) (br 147 (k 6 11 0xaf4bc92ce616a31159192685c6c51a1c819565d885cbc5ac95031271b57a3c52a648d9469723ab2a7a22b1b2be96c0d135a91b4e50322a92c4d7a425234f53549515528bb4761ab7) (br 91 (br 159 (k 6 9 0x23b1b05f29c7b23e3a2b2af21b778dcbc526ee4b55e9bc8c476be57f1ec1a464e455ab6659f65e436b313) (k 8 19 0x464142af57e569ca3b1b0cb5950329aa0ab2a159d83bf84fae28edaf1e4ad1d4c6bf1318157a93231335e9515154b4e53357996a4a5a5e5514f42c74d5454b2d54595840cae6e2d687151434dd5d8aa7b298190317d6b4c50d465370a6c553528a98bf4bd436561c4952853e2f5314363a5da72af26e98a3a5db379f8d8a8a369c96799af45ee3d732669cd244ce2a9cb2c428a14a97a529595ac0e272f2128d886aee5d95195c6d639785aaba99a732f8992f46d294251981d5c8d92d177150254b5a68fa6597b154151d95a6286895a54a55cc6e5e454bd474156419fc4f3e91d2d52333ab2a11faa8a669c8952d4bd32e2b2f89d3c0a550c6d5e91a2622651c6d3e26f1b0acad637191577ea7299c4c2d63a8dc0e5f47)) (k 7 15 0x17a9ba4b15176aaa3b0d46427cb39688fa5a7e9c93921c9f8ac2c534aaa9f2358e2a13791877154d51da88a751d3755e8aa5a7e17b23295359cab32b20a21c5aa9d6b295378aa5a948ab8ec0c12b7ecdc5dd5c50967474f90d4c616232ada9ea4d9c6b2cd31434df1b))))))))
(br 126
(br 90
(br 99 (k 8 15 0x48d2747d1b40c4d93a4f87f124b7214428f4531a5033589ba6ca12ed2c3789bce6163d8af678a15b88ac2d1d41d1b4fcbc4dd2f8ea5a92a4e48d278493150ca3cdd258d86724a7527e1681857cdd258fac446d4911f250cf1fa389dc1d2f33a92c7c92a5b1b40e3a4dc456969dc7c8fa4b0723e8ac2d3e1431f5dc145094e4d976246931bd2f2730b33cbb26ea5a7cce2ed4b4dd23428a5a829ba84a59769f48c9710a8fa6d6f13) (br 147 (k 8 18 0xb2a872512b3caf33111392ce489a871529292a6256922162ab36d0b9c86796e57b6c79254b159d1f8e8bca9cb73fe57372629c8bb8a885ce51d9bdcc56a569c935a0a2a84da492a628a884a4a98d8c6dce45ba76859565994e7fcad1d9bd7c29293215574ed478d94126f1547525143315b8a9a76932acb32ec4a9fe3e85892add1f42d1e51d1322a98c7d2e495414c458adda10b7c6a3b35839157fd2c33d2f162b78da121b658a5eaf29295a3c98a6ecf858b18fcb49ca8244cbb4e66a8aa8e4e5438ea5b23) (br 143 (k 8 17 0x56a56ff2961dd2e45a7c52c47aacfe1564d8f69544ca59acb14b896a44592b6060734fd8d474acad8dadc479164f89ac6c8b4b95627292a5ca3c6d3312e8ba59032629ca4b4bb993545539b49354bd314cd0315645d2ebe2968b1629727298c0eaa59cb725e5a2969da5cb1c6e6ecf14b4dd9e3f88a8e635c6d3e7f89f3fd2eb326e9297927515135230ae1ecdcb94965e15d372cebcab3550b6558abb3ab23d22d754a8ad15a48a064d0e45690a3c923515e4929d45e69a9aa6e5cc560a4dc42c944fa5562af14782a5e52e26589054bc5d296a9a4713494b15b9132c5febb) (br 127 (k 7 19 0x13352c979b72514b98a5e2ed3f91931a08a124d3b9aa4b1327e98a970b15952e46a680b6b1a17650e5b6ba8bac68470d5624ad548f2cd3792c24263415a54b57e2703081a97372ee5e13999a6b376d9435052f929392969f2ee2715) (br 131 (k 8 19 0x13b52d03a3cc5394d49bcbc556762766119c4f1ce7e4593b2852e9c89da8c979b898b024fe92930934d54751ceca12f6964dd3957851d9e4b96f4b81c742774b4dcaf8ec2452ccf98c2c14b8ed35519b94b55c7b9a8118ca5eaaf4b98a662bb3b4d60a4ed354c6831b1b64dca3a92c0ae2610e44dd0898b12c0a734b4142ce0aaaa96899d4afa96599371a146b314b4fdb75523eca52d0b12b3758c9499a3626b054bd5f23) (k 8 13 0x95c2d032071d4b481c6c282ab9572358c95a3b1b40e6f151414de2b25262969871647d11d4b56255d635062aa123a56cc66e928a129341059b395724cfa4544bd94b15094198cde264953144d1b0a11653157a7e99a37374b6464c5394b458e6e8d9765353995a7f15262a4a2696c7606b715e51a7e28f432f33f4bc28cad25b1d59a8e28d5725e873704fcdd572dec652d2d8ecc636236a79659bb0293296505479894b35d2453e969bcee2616eafa5e5554b50d4fa3c750b45498a72a5c4e06cf))))))
(br 130
(br 93 (k 7 13 0xc34b94255c7c439b747354264910ee5890e851d419d57a38ee4b90e8d8fa7ca72360f4911323292e52542858f8bac7eae24a8510b1fa391f6aadc2772f89a064963611ab92863ec70bcd4c8d354c34ed472de3e495139784891a50c7e5647e06d7) (br 99 (k 7 16 0x4f87950adcb3115539461bd5e1d4aaae31550a148e8ae9e42b1cd3e50873418c20de3d94e9f16ca125c48eaa83428089f4aa2648b2848520c97369315147d3aac5591322a89225a9f4752e4284563696a467d418ba2cc99214cab9246508c251c5094e4bc8c3d9bc23c7d1ce3a41a4d62264a135d6611f4b523b4cf5728d) (br 87 (br 106 (k 5 10 0xa09e5810c446d9e5b8aa36a4448a142a248cf63e91a544f9ae61a644292ab9) (k 8 19 0x2c4145b09562a47cb9266f2588d38111f48e7a13b6b93e4bc7e2a58da435c9a5888a474d716c6f20d592ad45090e6d288ec7e2a27cd74b91d819e4339462831525d6e61a4425c6f2868e25ca1b889560d25b191f48eaa27ca1ab94e1bd2311c8fa8537958b123c9531ea1419256b84d488419732f2c235e6aa89231f03228499188f2a8923378aa142571f1ac7a6b90640d22508a1244b922a50a5525429744889126a4a23f1d284978c0ad34d4f63f2b23c478e6830a4a4a9ec7c769123e83a1692b5d2a6d08fcc5255893249ab225ca14891f1acd70d7b491e9716c0d20ca11af0919647932792452a750519163d40932388ea3692229c914291d46e0627a712144c9d52e0da970f4850c4a247c7323e83a36972d9552073123d062ca8524542ad)) (k 7 13 0x60542a4a5a59cdd2512f4fd42b29271322a2627d8ec0c236ad254a72ad96979664bd2d46d1581a16cf0ad98a6a2767d1b4952b53f8ea1626ab12e4b72ce362b49523cb392c1c4fc42ae4cf8991533e0656966d7))))
(br 145
(br 99 (k 6 10 0x11d4e4972728ed1421d424bc542ec8358a264388914286a3689a0cf22ed2e851425993a589727d083475624d91d4e8a750972475662af2f49d1f46d0944d768d) (k 8 19 0x8f4cc972ccab12e3991699a7ea74bd1f14e5c96695bfc1ad2a5890e6d86594e5ec730952a4ac914e95b6f085ac4b74a93a5699d2d25ed55086ad1d39474592b49bada36d960da752731d4aa84a221cb136c1d42519d852452a255aa56a84b62548736c6aa5a4bd3d36ede36ef6475472b64e8da84de27433a5a4f52f6aa84bd3c89d21caca5455c9346e0e7f89593ac49996793a372f2173d4192f56492912b10b14544d4f4aa2a29cc7d2549d078e96f24e56418676155948a54474934a9b44ba6a8a9329d1099caaad555abc17c8f21e1a8ea128981acb121e5e831aa84aad5e2bd134b8b126c9935456932ab25c5ea8ea15b8ab2bca12363e24a97234a110ebbaae9396e5395e24abd4ecaf5592e2c5430d1564b90e92a7b1512e5396f130b758a7243a3e92c25febb))
(br 150 (k 7 13 0x2dd7657aac49efe9728450956cb49446a7a588f255943090f231cafaaa6b1d146214ad3555e4793e2158e33c3eb1d1f4b8c7418cf28a92b1d1b1b12f6399e14b43a7a3c9629728457aae3e0c2b2d55458ec0c50956ba86bacc8723ca72f5aa08d58966cf27d4627a97b54aa97aab4955e215552358f0b) (br 85 (k 8 14 0x83b0c12a5ec4d075b95a65a8c9721a40e2a92abc26b2f27cff89a0686aec839b633c9727d6227c45b5d7a22c7f33c976186793f1342c92a6b07172d7519275bc9f1ae3f90e4792e5bc7c4397a5691aff5dd2c11b1f356968185352542d0da5c1cd7518953555f5516247d078185ea62b727c5ca76d725e99a4e92c1d0b1075b95b0351855204ad16e569966793e6ba8d2240c9d4b8b12244e51d2463e5e4b1509ae950d74a9b447515595352663e989429d09385a1283b555f37) (br 155 (br 70 (k 3 6 0x2ccad2f4972449d) (br 65 (k 6 14 0x2dca732cad2c44f88aa7a21adcb14a895204da3a95a6aabc3f99e46d5e97172588b150a74579722853ac7) (br 60 (k 6 14 0xb28d5578af4badc4f51b36d4251b2ca7042e4e83a3e8da855e32922b31855792e36ac48d87b24d42679629d1622850a3a8da10aa14eb1c5193ebd) (k 8 19 0x2ccd723e7fa0755237410476372f1fd6e4b94e4bcad6b8db102cb2c425146979b627d628516e589026d10a4d966751b651ab44bcaa5192a42b555e29cad2bc972c53a1b45b9465894e852758ea111b5ba0e6b828c775b96295354ad578b111d8da8d2e0faa12e58e3d2d2a0a3aaa92f1fc2c4db428a36aabc579629d10a4eb1d424712b19d6e568b34bcad6b842912369154f52a56adc4ad1b42ac4b3578d712a5890eaf4b8b133cb92f53a0a32c50aa1274b9639446b8a31ae3a96248a546d2b55e236af4b9394754115e58a853a474d76396c19d1d1656e538339ae1d47736a54d50c55e16243d9d2f36ca3428af2b4bd4890329d2733c6da7a5890eaf4b893a37690a37d504518af28cb35897aa14e84ea852511b508f685639bc21cb34b850adcb96392265)))) (k 5 10 0x3aa6a4a9ab134ac4a8ca97aaa98c2d0d0bb7fa7e2de5e2ed399a8ff2ed4393c545b93e8398f1b)))))))
(br 129
(br 90
(br 142 (k 7 14 0xad46c5b98f4347d2b27e4c65e12ab7a1a364fd175195b050b731e5e96d7c14356a5d9e5194747d6e2de5e63d2c4c65e12ab7a185bcbcdb3d8954bd175694345d475503eced4951d43ae836e76a3a875d47f029fa125868a4e54550d3f126b5ced2f2acdb1619ca5e98ade964ed55afc1c254678b12564e8fd356e4c4535559fa965364eaedd450d5dbae04a6892a5d160f19) (br 130 (k 7 14 0x226cf55c7725ca72564195a96a6229aa1c54a1abaa4d14ad4b53197adc29a96cad472ca912b56e4b94f37045509a6a5a912b4bb5b92e25c9547862ab47557c7c3ea5a4c55b1728e5d91e245472ed6ec7) (br 98 (k 4 8 0x8c92a83d3483a349d137465064de565dc54ad) (br 106 (k 6 11 0xa2a12ae89d96a2a792521394ad5e5bcde2a23e8bcde5b2f08ca57375b8b79391e4ba2e28e9fa4f2b524ad50d9ea312f5ba4e8fa2e839ff13) (br 131 (k 0 0 0x0) (br 162 (k 4 5 0x2571b257434bc8c91b1ae5715) (k 7 19 0x2bcaaa322731b624975752247d2f95976b725e8f16e4e8b2419768ba8c9598e8b99e4b94b2c52f29d1e2329ba128fad64de369ca44bb20c215065dac4419634b2727926ea1cbd6e2aa25cdd1950c93a6f2b2ed460af4dcb78fb6c8ba8d2f56cb407eaeade2a2bd460912ec838aadc8f45e36bd)))))))
(br 99 (k 6 11 0x35e6e2965a41a331527a35e2a45632c50a7488a6aa31525e8bd153126ea4a632d42a122369135d4a26461295094c58b05) (br 93 (k 7 13 0x5593a3ac5497235452b4d511a4286da5eb2a142a90b555686baf4ab214978a89ec5caf2dd2f16eab6acb4c507fa75aa8e88dd158a23e9fa76ff8ac648d9172b4d5212c55b84695b175395e25a4255a6a98ab725a8a9965cabe3e22a4c95d42adc84aaead355af05) (br 78 (k 6 11 0x1665698acf29d0717aab0c550a3a1aa8db3cb125e5a25641b551d265075588f9fea6a36c0aea8ab542ae8a1573b575318ec1e32af) (br 75 (k 6 11 0x830df171fc32e2f3f23c5bc9ca71265c96643b5c4b56e5699653962cf41c9eabaa690a5288c9b58a47d1b82836b54a596a3a23e8dcb50925a62a155aaf) (br 72 (k 7 13 0x8ca3a28b054652d42896a848322693aadaa52adca714ead14a8aacc2851924d6e47af4429aa3565a09b2d56a3a0aaa68dad509a9522a7fa4e4b46b8faf5074755629a4cc7c37ab4256b78acbd0b0715b91e568eb1d13723d1f5bc6cb382882c555d4b51d2f433e2a82c6ccb41e32af) (br 69 (k 5 9 0x35d070cf1dc8329cd7828d55351b41e3241d56af) (br 66 (k 6 12 0x294d522a4b5aa29aaf234ad62a844ad6e53a2eaa9ae659725689bc6c4ae9a6ba5b1522a3cc7d3157c140838ad348aaf55e4565b19) (k 8 19 0xb12260a55942af0a1235aa7904a9726294b2b474d7828d5465061d4c52948e94a6b91b629b5421ab3726e534bd97cad5512a5ec755632d1902be6eccaac9ec165f2b55c4bd6f3f23ca713d4fd2d95b3d1705bcbc8729e0a5ea5a4b62f1d1725352a52b5d471513757895288ca2bd4241c31475ae8a16a96d8acdcf215715aa879a085ec54611e65b390b72bd8a4694a5693723aaf558cf1432b48d95a3ad72362b69a6aabe0a2b4d52365b09)))))))))
(br 132
(br 99 (k 6 11 0x50b149aa4aa523416ec5274a55893514b25aca272311a4ea3b2d21629636217255196e65c14918b15ba360fb554de0e2ae91add1742c9ba2b1b828b723626b5) (br 93 (k 7 12 0x11f3fc2de3e5093e9d95e7f8b73fd6b4b11f2d4ff9288fa774b44daa8d997231aa938a1214b52349d10ed532e3e27b39234d58bcb447a36658d53151d2b53d5b8a12c4c55788fd0ccb46e2e50d3d47d1323e9589fa46472519f635698fd35af05) (br 81 (k 7 16 0xab0ad829071b49cd71570703e966cf14967a7d474ee6e59d5f4ec9c96f3789892a373785892a2a2de3b3719d2ce4a9bcb64e4e51b1494b573565339c93b8dcdc4f91e82d0d138b84ef071d495451394dca14ed498ea9a93a6689a8a15ac52c64b4b26a2bd4b8e856a4e4a8bd560eb5) (br 78 (k 6 11 0xd541d1d2b4839aa56c8c56a848ea6e48daaab09bc754d12357e733514e5d838b15651e2967914f136a9354755ab507921dab2d) (br 75 (k 6 11 0xa521a8e95b2316232e7a8e95b3704890aad4763e47e470514a6a95b2d20aa696d22b4d414fa254db4147b1628f8e862c1c8f2151a415aa41d4333d1f23e8bc14a6a4b130d220a555a36e5ab5) (k 8 17 0x56a3b551445298a9e95a8e8c52b61aa116e6589591a1a429aa790ad508f26acb48d83ca4b1b679254b51524b236b925256cb22a95c6c791968da863f051424154d24a9cc748eb2d074a86d4b50d41d4a255aaab169136258b66d9dd6e598ff5399e0ab4de3e899feb72b48f226d526f073f82d31f5b91e67a167f92544d33839fe9633d0719f4b4582de3b4b48c48d6e6a95b2d938125a5891a9d352d8f9feb711f49cff4e69a851254aa5a4954d82ab44b4f247d2382b541669bc754da582ce3b4b3c879b394d58c1d5e2b29511d5b9364f99eb144c8ea8e55d4715a59cdd9e116cf2ccdb2de0e475155364e4563f4b32aab8ee1cc854559e2b58d535158fa2f0512755d6e5992757c8e36b5))))))
(br 99 (br 138 (k 7 10 0x579672346486a3a4350a9c891aecd736a848d9ae9188f5092e9d2364e88f264855088da865a28450d54d79188fa7ca1554d78ca9446e9a534d7368aaadcb935cfa968cb46d4a2945d9b46162c1447c8f9791f53d3750e36141968daa6cbe4a10a8ecdc4f97719828abadd2527626b5) (k 8 19 0x41523525274a53d47486a3a82851d8b1b45cac90e97c8d35247254dca519632db513f4be1aaedfec25cab64be9e51d3f8ca929bc150b45119978d7838bb27d310a513ba3ac65dd16322ed4791c363610786a6a9ec8ea212f8dc8d198ea7441cb75364a9a85ba6f0748d178e87929aaeb1abaa82a884d6756da2c15314a45353e23c9da385d27577350915b51abe85bd1d5b5d5292c55944eba5668b250915458d516924de771d8d8504a6d160a5366a2275d5164a8ec6e66b529a2471b9aa7a49d3d9288dc1d138ece4929252dd3952852cbd3a42d6a8e8a125c2156259a34a549427cbb58a524e89f19c7b859374be2eb54744951f52569588722b6a7a9a9ba9285a8c16372d)) (br 138 (br 87 (k 8 17 0x13a428489e4874bb5446cb96aa0c2751f264b96aaaca108fb551b4e90a56d3d23d42c515749c8ca4aff46d0612243b5447d22b755af45c955429ae62c149c93e6165aae97a11d55cbd4b66f1b1374fe371933c2bec197a9536e572712a97bfc2731d1b4bd4a82469a95269394b46d2f51d9bc7d6e36c36e9a5ea54aaa572f9291f3fc33a9e2acb73feaa8fa728ea572f4151e47c50a3e792729597427d3953d2b97a467fa3f672ce8fa4e6b23f056a9252969fcdc254c525ab79b859cdd9e13a9f4ad3f33e3292c6c29acea5a5ec6e568ec9d46b5) (br 81 (k 7 13 0x8c92e55a0a96adc9db5c82c5c4dc418cf1349d1d26e95a731b6788db3d1e46d5749c8329d2e21446e6e4ba4d3e1425eaae55e373729a9f97a8d913aba5b2f1768ec9d6e12d4f92d9c9616452d4ee3b37286abd54476aa8da5a82cac96c962eb5) (br 78 (k 6 11 0x1b64faec7f1ae4793e35cff4191f21ca75592e1e46b14f135ab541e6329c92e50a1413f376792e9391e8b9175dc6c44cb98f90a99) (br 90 (k 8 19 0xa714d2f52d45d3e938398f68b8ce9f22c3e8da8ea5cb367c6c9c89bc4e9a26e95a26b6a72ceb1a7d052e272b53e369799e46d51939ff4d176aad76ae14249539358fb1347517b289f4e4bb2449c9765d15525d3927d2a58d39899399b9f4256566d29a97a731d8f81febb1feba8dcbc6b07e0dc4316e36950919393747e3661577135e88dcbc8fa46db23e8bb0ab6c165ab708fa9e8ea568bc6c8ca9ea1a3b279788fadc9727cffa592b4651f82a3c22d1b1ae5e2dd1733c7fa2e9f26f673c84fcfe278e6b72ed273fccf22ca78987d5044cc8f25d2f2dcfa36d3485a475d4b60ad5) (k 7 11 0x5d29a6d25d2d29cd745c4ba0a414975393e48d1f559051b4ab4c8851b572d50b755a0a0baa6a3b1f4c8c08f28fadc5b92e4fa642ea3d4226ca127d0ac50914fd2729d1f44cff5589ca0c7b29c7f94e8bb2c5ba2f1b2363dc4d4220d0abd))))) (k 7 12 0x1aa9acbe325ead44bd6a5ea1a82cb53912d5a851cb52e12f0d5252b4960a4164717105355192f65a4956a9cc7c5a832d25868892c60b2d20b514e63e14658a5f2d28486966bcc162e9f2324b942a88972865a8284b9432d8fa72af)))))))
  · exact (br 105
(br 130
(br 138 (br 158 (k 7 14 0x444c284a244199271264849123c899d34c2952a42ccaf32512409323c9525d974649766d2060da4a8f3614245cc463e14a996763275111424a91b54a63a665d9f41731f1c5138d85dc7d0324caf5b857c6513325be0e25cc7e22b5) (k 8 18 0x19d0f4c9526494a5852a41d615acc4326634353c41e62b2c6498931b2a32b0c4c5989da973148d3565a228d93155686485ae51d5535e0e177315c57964561276c2b72bccd62623e54e77358c9350da548df428a94a96b3135cb2ac29ac4c9da06b2c66da5e4a928e2c61e52d7731424b6acb191074292b5548541ce9f42ab1fb78ce16665a7c833e91f6b8d7838992e62647c54974d70f254a546d1ae7d2f2a0ac313448a3a0d1f35c47d435a9529f498b0a145850b1f35d5508f2dd6a5c993195dd348da5e1359622257cbd3f36c64c9d3546d338389346d334d497a7e9aa4719a18a3a96a0a8691b2d3b14197aa28cc0e275d)) (br 93 (br 90 (k 6 11 0x8711198afc888b681acc92b5d3d17e59c64428b626333889112ce362161e4be071309f35c36a3cbf2e49ba685bccd0348662919671f) (br 86 (k 7 16 0x69164b2a7a86a448fa264f54947e8aa911f434ea47d8d5883ac7c58a6ccb234c235d314370626cb335d552e5490db1f436f2232a4ab26d236ca26292925c6a9a6da384dc7c832ce66184755488f9844d48c840ea5897c4d32e3e47e7a2dd3325d232ce4b09) (k 8 16 0x514b92d28c889545522a519589730d42423cbf4ccb327aa4d144fc7d52495494344ca4b3111f549864227a99214df48847c96128d08954844aa50a24642849742122a49190c94d74c4a4ad3134687a212852e858a161a6509b4c9be4950d0c998a3e86d150a3c892a3e33a3cbf21c47d0da896224d128554819552559364c9632510e5f92258c34a4a1b1f909b427f0d47d524354947e8a849112e4cb13f548b347c974fe4284c9448cf50d09f54c4d1a7510d4290d5344fd4511135526a2bea1a4363e851512c50b755489aaa5555253d466ba4648d84a427d))) (br 88 (k 8 18 0x8ca4a84d1c84b5c5aaa226642849f416747928b39989aa4aa989d7451d0f6582cea298a82a92d4b952442a930992892a4347554d7838a989816972b0c96ba8fa34928a39ae46c96122629f35cdf51d6b3d163065a16a297a4b0f5488d90c340cb20e636936a929286d0f632ce90d2c6bea1a6d8f91f2926d999252928c8611eb4a92c7d3d23290a4a6d84947038a5c8b4f46d8fc268a2368fa1f49464525195f5258fa67092e50aad) (br 68 (k 6 14 0x84afcb905ba0e911e8aa4f491a2a4227d522a61a424a93e94d2a50d21b450a92dccb35e9b0942891122a948442997094a8a3966a92acb935d1b1f) (k 8 17 0x43426e4a86d0c98a1abf054ad55a52e8e06b56d6ec6aac1c5690a5496a848ba9f50d09384952b2ab47212651c868d1925d212499f4498e43e8bb7d436a216a65d45454cc25d2a929970916a5a49784a4e7a514a8ccca694a59c2432ce681c842dd221dcb7568952b4a54c53e2e5ae93268849cc4c91a65c0c97212a8a142bcb74894546d0909b2156921294974f9ae932b892a7aa8a62b540c5d5a52d55a2b4b53692a54555a6b1a4ce1a46c8432d5a488fa4292a46c2417e65a9452ad4a94f8349965bc848523681ac66b642b54255a2dcad489096ba4cc216656a44494cb569224a90a469270914a3ea1a4683f98445cfe4d4249156c84a9358b540c2d55a46a1b2113b495774bd5a5a67a46c2440d6ec398e6b90d2b54a4b84956aad4348d8390391a4ceb1f)))))
(br 134
(br 86
(br 132 (k 6 11 0x12f4f456d335e529978a2cbcdf5367a496422eaec908752967a930491b65221450a3246d1529049a2a43558f9712aab8af3451b6661b67ab1) (br 162 (k 5 8 0x2a48cad254aec1d49d4f64293c7d3313a3490a99892b1) (k 8 19 0x94a32ba9d48503ad95920eb692357685926a914d8fa165654d5d836d8cc966d0f63652324492a5194e859124695895d4f58d4445d96245936499b44d9624993e0d0c28c9726489434992c68c49784aba9242eaa440e5e2e6229d0c93693bc6aea4ee14ea42c7520e889969d2a98d31a751925ca744e9243d20e8587d5653a550d291aa836c643a8fec90b13684a490c2c7cfe552454a42c934cc3a92224952bb17236b129989234ac64b21)))
(br 78
(br 136 (k 6 11 0x15d129ae9768fc9c0f2bb21cdb4be4e9ed14978a5ae8892a4c9a2ccc2ecc9a2c0c58c8d52a8a0f27520eaa1522a4b947d94b29d4574ea65dd5555159226e898e27532d7721) (br 131 (k 6 14 0x7146494974491e485169554c78a9bea290b4a6424bd2152e664871a4cefe832526fa669123e5e91e23f4b8a885999bed70cb31e2a32cc723e1649e3e1d666c9) (br 111 (k 7 13 0x491b494a633343c17b1348e6645c4faaa49095332464e81891aed335d61f510af4cc935288cdd45d972713a85955522666bb2bd0b5d06f26cd71265094a5e96649b487d24d173f893143294c6662ecab87c545d4719ea5e214c9565b745) (br 153 (k 0 0 0x0) (br 161 (k 6 11 0x83244c910618ecb4f8cb1ec5b514c764c5416698a2b7513e64e254d659154a4e3270836593e8515158a5e8993e4bd1f0f) (k 8 17 0x21cb127aa0a9eaa93da2cbc2ee2a0c7289526bc54659788aaa2cb3aaaa9a97422ecb35e2a9a9032844fc7c41abe125555165ecbc49ec2f4caae88cad3b13a94aa2a2a2f475288fa172a51d48ba5f1551596711535562a43abaa5a7ea288381a1e6ba4e28b3f206b313b94c553113e5798e2ab1552d4540d0f9b8324a3154854543cbc145172a4938a9295c559544ea9a9744a62aa29c5977517aa2a4e5549f1692be2a81a8abb1275d5695165e89c3d968513d90a8aaaaa249c9fa4298b2d0f086ea4845564210dd465c3cf621e90aa2a5555352e85e9967519465a9465d14e232cd711365c3c1dd972742d5c8fa2aa2a7e81a4e192b8a95554d4b8d14649761f53f1565865d1465c54e22bca10774848731e2acb0bb65c0cf6196bb5549f35d0b4d))))))
(br 94 (k 8 17 0x1552844529525234949120dfbaa45113a8baaa3592e4b19294b210888bab29d458c964279111aa8ea5295492890a4a81c7d22494cb37ea22467a176912a9079984958d141b6a896244aec93c7c22469b4cce8a852d25c8a28fe87a94bb2bc9b27cb18c8aaca4a8a62b94647a2888f2dca192eaf2c44792eab15658a4c2152e216629f2c2a6a3292a84f21296f90a4bd6eb0a0e285967f1294289f38aea90ac2750e24296e28596bb2a84f95649b7caaa1e4f8f264b2c9499298c1cc3152c64f9ae0923094a3cb24d712e5fa7e2a37c4f9ae971226b9ac8144865a669ea529135c8d27d261b657ada9b9064550f48e4a20d25a6a3c4963eb692f4966e419aeb7246df16691b2d761764fa1e91b2c6bc1d6309) (br 66 (k 7 14 0x81a668f89fc951f3a881aec9f94926589336056987aa41e57620ea958d1441d63092525045b9bf692d230ca4590fe248b3190d75550fa0941b4820c590ad565298a32b98a91537d030cb8aa665455358c3c4492649d62511628d54846aa444da45f9b658c668a09f5897e8c91b5524458d8c58a337143e12a5) (k 8 19 0x2a4ba864b6ac29af2988a8244642389d43ad44486227921e16554aec9f11fb2b2442d93a12c50f90890a4e99aec9f35d0fa8c94928ca2ad54222a6a4abb17693549634507f24c75515961430b0ea5fa4e0e9108925d76599921aeb13260e2ecc96fc2427bb13890737ccbc48b94a64ab09194a50f0eac9368389beb0a427522a6f9fc38ac28924ed2121715255862a751158195e7f15e81a24b124eba24a8924cb1a2aa219671484649af0719649b7d5115594a425c91f5c5932508964d34c2584516aab88bf2aa0c2aa7d0f094a6f0737cfec9848df23c6595e49a7c5b91e6fb5c37d129992558c3cc9548509072de3e8932c659be930dfa894d90c2d222249f1fc75112a915293242499b41546d90a4f1f51622a5)))))
(br 138
(br 94
(br 131
(br 100 (k 5 8 0x14357a3cab112495853fa5c950953f91236a846591ea1a2e9d) (br 107 (k 5 7 0x571a4a58d65593b2f126599568dac45593359d4b499670b) (br 156 (k 8 17 0x2e8de7f15d0b216932c45f56957d37a385742dbd408a5d4d0b2c636236571152f2c52e7516212aaaa051b3a8908eb0b2c433be84d15c932c71aa6814485132ba5e22cb328616588a5abe9bd1c2ba16dea0485a3e58c6c58a5cea132328497210a974dc4d2d4ea211966da3626f4746cea2f09a9b80a4a86a485671d6aa928f4114573a85092a755889d2cca18592c998d63f88a254a125d6232cae25d332bcab9794d296bad4cdb24b218599c3f8b14be8a2852522f55998a123d6a59) (br 163 (br 58 (k 4 7 0x7924b19224b9424674cb5dd6288a5f29) (k 7 19 0x372d48b2ab25284448972858d5885cb1ab14989bc64898599c2ae162189a2b92625c95285624e814156a1589268594522caac9492a22a14184c5aa4a45942232b4942190a439184494a469224b933884499965f95e4cc9896647c948b285062f0aed4c770d6322c612949723d022d264b94267635622acd28592d3f0fe5aa66a2b1a496ba59)) (k 7 17 0x4bd4b4dd3350cb4912949258c824cf250da442a24a1ca4a1c6506143692d275464a1ca42625229064b08e449225191086f274b1214ae9d45e465291e9690e5791a5294648c9d496465292c8a5284b52bcab33d54a281d44988da41d4f37925e9fc66ab71)))))
(br 137
(k 7 12 0x9b27cbb25c2c5b64590f4dd3e25c9d2949f5988b21c9d5db7d4b1ae4ba8eafa9638c6c25c9f45a9625ca127c968d9563586935c9f43cfe25c41a849f5dadc26e3ba7cdf2de1e276420f28c93a5095cfe43cbb324dacb)
(br 143 (k 8 16 0x25d5b35aa6cdc950be4acf4a3a722c992b928a9096a368a896b095546d92ac92e45cd853113f394285893f39484e3250b54cd2a4e4c935d722689f2c64a515614f52509f478ee6bce4e31b23651c6db24bba984793a3f97f372ea578da9717292a7b4735cd693a859792f4f4bf484d0aea8f4fc448c890a5c8b116ab08295285922adae15d2f9c92646c8b4f9214f44592e57cbc9f5dadc4e49f325212b8bf2369f486ea487162168a4dc672dc232a2d1d37588c997a422e89e573f919162670f44b164bf11e5baec5bb24dacb) (br 140 (k 8 15 0x2d672388b5428da750da6d95e41a7a93aec9b966a79fc1ae869d0e25083a9c4a15a92a424f20d63fcbc95286db0711e497574b93a8d6bf17e9b9aeb142c942e67292883494b9192954286dc94b9134922874725cd729841a3d27324d72e88f50cd72fcce50c47a6cbf1dd272cc5f962d738c6c4f84fcf4db4bcb1a185b36c4fa3c839b89b972c8ac53d16a4fc852f20dae2849f13eb125e58a7566df0862146d2beb63f87f25c4b46c8b2b86d4847f35857a7d2624243a3c6b35d76b728a216d290a1e28b3d2d2878ff2f12639afc4ec84ae2fd3d4854b0af162cc4fa6e938ee43a75090959c8e25525ea58fe85418830f44b274591d44e96ebb14a3890ac943cdacb) (br 146 (br 66 (br 100 (k 4 9 0x48c43eea4195e99a472f1129526e35a86db) (br 90 (k 3 5 0x109164691e48da6339) (br 40 (k 4 7 0x28e4f9af09445311b739) (k 6 19 0x7fa8e2512188e230b52ccd5419099d550f5c9242e6aa4396469111aaca41ece509644998b1a293357a1e79)))) (k 7 11 0x94a246d2d4b91e420e6e358972529327cbb6b83ca5c9f294a12d566df0d72fd4324cf21e4a1368751e49527a4a97f0927b394a56a8f020d129f2ac95284f21fd4548e1236b2c5da36918792e5394a4b5b08a1a673748e12b7)) (k 8 15 0x1751b48328b3d21697c44285764993eb736691956b58969d976df0d797a965f84dd124e974648a23c96a851665f9062aa796666e5cc444f97b5165e1e4595ad845c90a4e8d649d0c516a635e164f94f2ec6b2765f39478d710a830a45099c4d2be95192b98d93d484136b613f3d4852f418c92252a5cb5c24d06b9a1f430696d8bb36d6290a5f370799c92f54e222aca52e91eb36f888ac24a9e461214a5956478956b935599fc3f9ac225294fa4c6baed6e4bc2de5e4d67a5fda44f6d38d1424e90a19c772dd374191b4bc870a197cdcae7f28eada76a184ece4855883c942834a90b5fc3c1e6d6978c92e6ea2aa5c9f67321272342798888345043d1229146d25e5113c9724f44d0d485649b59731))))))
(br 78
(br 131 (k 8 15 0x1295e519264579424292e589965988c932b131c3cad4b3aaa0c5096622eb2a9b696257946489aadfc485335c9425a9661b77342c6f2cb6d588216a2b92655533b194a4a92236d16b5d3ad1cc2a6e5aa3619649e168e4086f26690c2d062bc93444cbb690ba6ce444c9536d562cf2f578b3a42af31c4a942ab2d4a2142ab20c8714243a42af2d7360a2af284b92d70a2acb523c1acab97a96afa18af09b1115f1f32d528bb242148f508ab21645ae5262972145e3ed7) (br 136 (k 7 11 0x1974b12721cc765cbcdb2cc3daa64f955908c7979b6484dba6c7c97887a8f2f52cdb98d0c4797659a8631d962727107a97ae4cb8fcf423db65dd539ea5e42c50d353c882d68bb4b1765596a5990626972db0faa2952a1cbe6337) (br 111 (k 7 14 0x4d48540c9326a2e49f284af2d52a2655d1724ce724cdd5621aeded0c209f4516b44caeb5d979371ac64a6c832cdb62257915e50b24b90d5b119224d06995d53940e7b310148be5cb5c5da1e9b2cc49b22cb588ab2bcb14a824a6aae971574db690fa9aad5459e9ab49ccb214af97c644b93e27d96648a140ccb5989b27d6a2857713) (br 101 (k 8 17 0x9398eb14bd4b10e9398e4f8b95dd27479449309b31c639529990927a588f27cc72a72721dad18f5d9794753d3f25f3b25e8ba7f0318f4bba895324bb8d88b90e5518f0b2cb3f9ccc41dc8f8793e21d929ca96322b129a9fcbd4b8cd0c0f68e27ee25a6aa4bd1b5d8a945d4314495225920ee43b247f2e8a1baa7221c7750d9728b7749c41b1e333d0c927ca52e51e4994da196621c4faa45145c54cbca3d0c4854b2aa169fce4a1d7663370fe51d0e132b1132ab0faa1acd3e26c9f12f589567f8799229a36a42875dc4c50cbb24c75478be2ea4916c8bded214f89f324fe2869f4e58f1f) (k 8 15 0x8750e62af17657a14a140c50b5c2bd925d93f1f0599ec478fa2644cd64193b45ca624d1e13d8991e9bc0c852bc549b71f9789db02b9c4c8f4dcafb587d2a493a689dce5131454cd3d31e731fa1a641ec8f4d8c923c47a7d47a184f97719598aeced030b958a5f191195892b431c48f3129ca322e48f81cf5ae16297a7a5f10a951ae42ae431e72a39766b9c45d93e8f172998f8599564fb5c50a063fa5c4f936649725da143b90a710ee2acbb81a66271b)))))
(br 90
(br 166 (k 7 14 0x649b447d3944cd7288d2419748f9072cd926b9060b78f9353f6f156419114f9f4978b7898f22265991e7d4f87d21cc94d89f5585bc7c6da7a26c95135484950a3d91e9f204875faec2cc9a3685f27c833e9854317ea18db485be2fd6e58d47142bb0a126a7e4a2ed470ce9296e47a7e3e51c41d5441ce60e93) (br 158 (k 8 16 0x3250950c3f90245c7c639663baee8b9ae4e63e8986b9764f91640a371f4c622424b96255d2766ba3f1b929ec2c5ae2547f2a506254864f8792688b2b8a9309922048722cea106a12ac8727d7617f1f49adc40d114d95e5593e5a5195092a46526df0ce1b481255064f884c94928818c974ea08cc94712e93e75309252628f8792846d928e241975760a25d19c204ba4aa4cfe27254cc481c6488a724fc7cfa8f) (br 174 (k 8 18 0xb14c49323298a272f5841763289a62b0b7c89c6c498ba4a4c92e55e58d47192a997591625815c527486772503aa3cab2555e14a36a0d6551d27070b335e4a496aaa19252e66311111549364f847abd3b40d1122c92a269b2a49f3a8579745b40c928db112a49f3092558511106a39765d499192a5621d0b124e861d65e4c5436c5138d8938391341f12147b8aca949925cabc184b994b0290ae33b928af40ec224d434c4bb888b40c3196755e2df022871981a76888ab2949f255925c8f422d4a55843a8e6bb7d1b262a1c45364f92a309762ed3127d264d1be38919c488540e5eb0a3683a227d) (k 8 16 0xb198b7c36cb3172bf98c444aa731b1263ad0c9aaaa9ca6256c951c6364c56f1f0dfb4a725cc4c20c754994235e3e88c1c27224cc51326b196f82894b312056e5449ccc6360ea938382e4c998a1241d1ba8a5285252c0ae284a421777351d1ba89292e663251523c92b6124a58a162b8c25d9c4da152752eca3976930a540d61588c23a91b50d2624e0e7d168df2dca8a6325584711be5b9f5071e83a8c24997725584710df9cac23390a389315ba0e7d268589265d893d8cc52524b51093b9b0281d845ad4346d2f9d9735093142519485552ab71819f4bb6d))))
(br 66 (k 8 17 0xa2c64515a42ca5288a8454b24264a9a3ae22a4a28ca1e6b94264a5464b228c8b6c645cc1d13ce97d35c879af1927cc9928bf1fcc7324b72c6aa5f5651442e499a3a1f1935cc918e4d97e5b881b03192249b2661e549ae649752a35cc90a264974579724fa549b5d05b43d621629f4ca123c843c6d58a64611e57e21f190f4795c9525a4b91525ccc4309735520e8dc65910a1988a989a0e8cdb54a08699424792fc308f2b92a427d8e99a1ea5de827d3234a1254ac44d1ae4fa4c7f16e4495258955645195ca4ea5ce899232691e4a910b21cdf989ae83a3ea5c684c8b28ca12a52c48c8f2b91123caa6ba5d9f492a266b863893471921a9af5d1ae649746b93e7d1b51228eaaa0c8fce45496ed718e579529f4989f28420d6e6b98e4f992a509f4a926af3f9774d) (br 62 (k 7 16 0x5897e732e48b25c4e4c71ca324c89925d727f05b957391c8a68e6aa102398c89cac4975c8d2612124c9b42e5263f9e43a9314f562308f2a927aa6a3283887cc5556353d15f81a3e1cd965f56923f55c68cb9ece48f92665dd48c9125d2327153462492b4b22848b3113090f35cda262cb0fc31135652626bc0c58a7b1f20e479321544552a5) (br 58 (k 8 16 0x51264a116e5c9e5193248386189894a864a8ca948c8e23257d4648ca226d928649b464aa6da42537466aa2a43c907a0892d1e326b9926d4a9111e492895b0a226d26d74659924e579579720b1a3c65715e4d7324da8489cadccb265522c4a92e46d30842542a0a3205299225092e8b90e88c9745a55094312728ca421892546612648f4658c94e4312ea22612d26485d32ca2a9169484b4c650937e8e88ae2445ae12511649b54b3d) (br 54 (k 7 17 0x10714abf2cd4f50d374f45887f24d4b1944c6a6fa4244c9525cdf67a30281c66ba4956d1c6caa682bcce7f184931966fac54a264b92ad4d132a51ed1c5b9960b94656243956cb46c712faa6a668e4b0b1134934196442c8f548d25c87a328b72fcf2509694f51116488ae4a952b5c22d4a08f37c9998a322bca183a3e8ba94fe1fcc213da6aac71264b944b248c86495ea53f84c87a8ca55622652544c3cbb) (k 8 15 0x15e45a247f2c435d120cb44c95434dd928c9843fa64308ab2fcc7a3894a247f24a61879ae64a544ac24879ae648bea830f35cc94aaa47915e5585ba425595e5ca4c5ba244f984309727f2685d14727c9a2863593592615285b8d72ea242ea4d525dd3458909448af16e5cdf5353f84d6422d87ba2a4c5f68a89172479fcf221658df4bedd47113f4d4d4c25480f4d74481ea2481264713f9395895444464c9512408e231264a12b4a24712c45a612a54a224c92a444d926b984711218caf244a12184a19c9ae54992951e4bb3d))))))))
(br 146
(br 90
(k 8 17 0x9cc244f672a8c8494aa2575392954d37e7a2b4bd0a990a125115a1691a5ee146d0a9ad93d2f70aa524288c1d233a88cc8551424528da59a0e919d49a2b49f23caf0bd5754a36827a3cad598ad31e0e919d4ae23e638ea5ec8490a1e93c44c30b15d99a4e2aa569ec6da950717f238489caab072fd331076853156951a697b1f29a9fcf6424dd298ca4c898b34c55d99894cce8a93a1e23ea69ec36cfc27d1e6f8f623d5256accb289aa8cc6425349ea523dcfc5095ab38ca4607f4d2346bab42f4834795ab310f2384aec20e6fa353d2f6722a7124c48d2f6b22e6b2d749f94a91cf4bd8c88d20ebd4f612b1)
(br 94
(br 136 (k 6 10 0x1290898f9268597617f37be94d41ebe87c24d094d555c98fa6685844aed1f42f6a184469b45c9e67b21) (br 140 (k 6 9 0x6846d4fd2329a8490a9cd9484a72d0c2c5d90b48d3faea72a2cf427f2136aba1e68a9c90b42ac529) (br 132 (k 8 17 0x1070ad59912a6a0e8d24eabaf699a8a9a89ad8cbb15a83d1ee6a117685b2454d5bb9b0a47d374b8cb4ccad2dd6626eb147d2983e94c295349eb64ce0f9b0a12351254d374b8df26ead23cb75994a83e1c252df1228f2b4b75991b4a51f83e4455eb6c293da694a2b4c9838abd6ca542d3327b4d41e6f7d15a2174756d122ed296146fac52e42d4a1631b58d5383d7c5657634a165f8899788532cbb14246ab5632312947942a18bb9185fc2d4b0f) (k 7 18 0xd6a729ea9aa8e259927a4fea3915b483cdd0f0750d4ad5d96285d741624b995722e4522891a2cd31262aad659962458a7b393c8d264dd46263e9ea7258d1416e56a5c44c9d398f976546163d2da2e4c91a47132c79ba885a6ba15447aa292415a9749d398f9592cc97534934fd175d8c985a444490b112ac97265be83a94b7d564a21bc4bac5b92e4f212e4d95689136692e51a2b25cc7d079b90b2961e6d))))
(br 74 (k 6 14 0xa691a610499848920d0f325094690935cc9a6aa45c8723a9ae87932849b4a697e448fe911091d63e949098583291b090a2849b48558ab43690a46d0f4e4a185a5319) (br 70 (k 7 12 0x1962daa4932e4c91fc8f926891412e672aaa1e41ac43f9124990726c8343d63090b220907508d25290932484a4c64b2c6930952176498bb21488499164bac50aad109858bf49887aa47f51509448548ab21514854255b11) (br 66 (k 5 10 0x3696299d754d22210748d5b5b5428c8bb25d2332ac612ad) (br 86 (br 72 (k 4 5 0x1195052f0bb24cd72124313) (br 84 (k 4 5 0x24284aec1d64294a7a93) (k 8 19 0x19519176325663252e464c99f893838b93244a750b264a32a51622c46267a3a962cca64b95668205425c4247916a49724c996fa1622c52647d2469288bb24d0b8c9b423e85a94691c4c29e8f4266161493686d5ca3234a5ca527c99589548fa165d8a11b67a9788394a8c89724ca53294375094509165527a09349465895b52956542329b5630914d8c8a2648c9848713487a4c85136d7414a65284459545652952542aea326d5888f9b4213473697d505558fac416319369933d11f58a7a5590d144996242cbb2bc933a9074fca5614e20ca8c84950ac61339))) (k 7 11 0x1121ecf41e9091c457592892e984859099498548e3e91192504c99e8c919622a913d90db40c94667a3d848911223d9084994744c85095488cc2d29aea8b4d27a6ba1e5c8b24ca3243e1224cb1504654455242519575226d)))))))
(br 94 (br 132 (k 6 10 0xb10ae21490d1d621ae9cac4589a56594c1c6f95a5995b5dc6490a2e16f372d2a6d249528aa694a4aab4224c952966a6b2e3e32c32d4a4ac2c8592e750cb5292e9316656a9abb0755696a2eac6333d) (k 8 16 0x2d5634746d0f2731f0952961649969575555d8bb24e8a588da2379d624658956f847a9637391be294e232e73454e8514da59b7c17e8f44d665a5453694b1b2dd6b3d0df2ec93a0f1f4ccba5d555464922ed3347e7217261568a51549512a9114a5aaea9a849a94952453556c6c4e8894a84fa754a9ab2c46d398f8b55dadc113316b8bb659669b85aac50b89b7e7a5d415a6596e6d8ca95552ec9d23264ad48f9125d9194f8d29793b35a69392b49c88ca931b4e4e25b9be0526d3255b3da2c845aa1e0e23695b4516ec6a9aa2ad67a27265a3697c7c2d66aa6c4c3496307516432926e90a262f2aac842e643534be3e1731f50d4944e662fc9090e9f9494540d33131a294b39296a289cc651f44e3642e064e666b50b54d62616ab3224a552d4d8fc867b11)) (k 7 13 0x26ea3acabb1764e95b1f0df2ecb18d85895f1ba5b022365dab6bb3d43caa8ad5353d8f89329a59c7d764e5070935c92228ab53a4e55d2753d58c848d89d2c60e44d1f9c913a685d9aea3913bb9631b5150f8cca4998ad12149aa74d4f63e44d1f23f3324299cf53a44d372273f26e275698da8a93a1f3113e43acd7711266a98fa56a325d96309))))))
(br 99
(br 134
(br 132 (k 6 13 0x10f464a51f420d2b35c8faee46af8b1296328792f2aaa6c6606d5103919034f6565db7c244ab12f55b5cc9918c0a3f23326570723255a1e115156468329a4faaca143d3a2fd0f465aacb) (br 138 (br 106 (k 6 9 0x2a465a070f2a24595e8792e50c8c664879b4914c836a64610f451bc8932bc89b4afc4c8e23e9625294319) (k 7 19 0x87c4c5593645cbc81926df21e4fadc24c8b858649af0b55c1c544af5f8995089343d56cb0b381a3e5782ce5e9ea270305d5d5563a90ea124dbe555712e70f1543b8be2ac6405d8c8e22aa0d712450f148721f53243d52ab0872ea32a6952a165865d54d73260e9d05548ca1658a129dbe838265964da84975289361d1326d7e850ce4ea7e43d6e48d0f6f8bf43c879229992a0ec5)) (br 144 (br 78 (k 6 11 0x8329c8cacc529314fc95acca54be32554a8a7b4529646253234c57f2957587b2c48d564b92320e3264c1ca294a4ad1341d9311) (br 106 (k 7 12 0x264a924454922294c4551665494e52a34579626789b35d1f29d7647d4765862a3e9915d4cac45da5641aa45559c14294b72cc9b819235da5c4f95e226991856613e4b9e4855894abf20657852ac44f952bb65c3c328d22e8b1428933e91a2a9695054d554854c90f25d4b19) (k 8 17 0x13f4c5334ac58c0d232a258a4683a3ecb21e514912282517441d62790f23d18491828c92c49912264905326ea12aa4ca03581b7d074442654e3fb2caa2e42c85a348822aaa4548942e4a9b293491ca4611234bd9692a0eb142a34959319d8df81a4623e47e4a9909b2ce0649b7c449665f90a82c4491c1d1a75162196839bf0515475469f488932544af064a0a7b1c62265986ba464a9a28df32cb712945188bf0955d248ab37d2344d032ccb732c992a8cb4bc659325ba8b4d4952241449a264dafc9742a94818ee9f90a10b2b27d0f5b9234150f6f84ad330543e4a0af95a464faac47e56b383a22c5))) (br 162 (k 7 18 0x275234bcbb495110b18c97e3a8bb5c64648e0a52b2cb7196a1a468514e053a34f24396323162ab4644ca9a42c14a56582c4cf82a14a55b92788c0c91cfc83a4a889765b9234289d10b1181ccc51e5e9285da149129c91a86a5a5e9d29481a774765c3c2eccb438bb33c8c9929d214c5358bb32d0320665a160adf) (k 8 15 0x1294945d966558d591a0b2724a48c4cc15bf3307921e46558df82c0c929129498b0f0cb1772325e4e315566485354391c9c9728493c1d41a8848d4255b7cc94466610a5298b1913197c8cb294ac91563154d91d46062ca558ab81b7c2ad3f94a8e5ad7550ea2cb87a746a9564ae464cccf10a50a22bb52ccb48e0a1dca16485994b6596995c1442afc56cab5dc8cc993850aec11b235894e2b69fa4689d4576cb0a15d95629597811655d95657898a7e91a26bb29d4365da61e20b511512c60a8515e2a84a42a9448d4750ca6cad27a8a22246559eb5452a223e941445ab8d0d743daa5354a88e04b2a7454563829924edd606a9)))))
(br 130
(br 158
(k 8 19 0x2651a89c6c46cb949d1acb2dcdf37ac6a62d50bb59cb18d8b31f5679f8acae31b92a4f5d23e97a6212b1f18a3399f1324a6aaa6361498fa271b99a7e495319391b48ccb14a54c4d316fd448f8bb256369396e6a8958c9be24f1f23697cad5345226a397f44d6399889a4aabb4a934ecaf28467acf1147c9d8eeab94257a228fe3455d1f324af92a2751257458d85db544c566df939195a5451ae2e65623295da4b9c6a3ea2c6c5babe06b5176aa86dbc9515c51fb48d52bc6ad451154972649ae15e9faa2bca64592e4a9326624bc2e8b89ee9a3896e658954c8b5185ab1b276aba3e65a2c27d96af2ae57cfe33151498da0647d0308d31567119592b979ae536320b38d9767b929031dc832cd4f5b8495666bc6d036f89593ea52ed9709)
(br 70
(br 182 (k 6 12 0x5251941c41d1149636223318189faeccf87aa48c9572333b8da1e81ad48d996264854ccc533e56a4892b2e624ad1b2cc9f32e0e264cf8cc8492a226fa3309) (br 166 (k 7 16 0x5250904896a3ca338d4c68a19e99ad6ba10748e3485172b5908c6c9549466124d04d4256a36953790a9294bf19691a06a733cbb31aba90b65908acc8581635695a846d523ca326b232591f6ba41c8fa5531a28a9bca1261242a091f28f1b32d23929ae35e0e4cd038994740cd798d44909034c8d2484f236892b7c7141cb4ab290c456ac5) (k 8 19 0x46ccb4463e83a56594b2c6499555519292598c8483a2695a628895192aa46aa225864a98b024c6a2b52c2839076d5894c8cf8ca626d6f24c561444ca1328ca1479246aa4ad1412aaad15aa2e8d58c895d95559289dc962248d03515bf091036aa36214a965a224fc59ccc24d2f599328890b2b21f232ae9dc6ca8b2e4a545ae594c533e32222b52a6262ab3344c95a26a7314cb83d74a0aaa84a269593f50632a29194c90a88a6218a65c1d1144d19aeef45554154531909255496a464952a68a494a2c44df8492f32d112a299c945398a65c1d13466bbad19e84891cad3333d1341cea2a509bc84c92b211194949a912624aa4ab512a92aa4908ba889be8ca4b090673aa3611c692124a89d7492925aeaa4b5425621aa79125466bb0924a88a1290ad58b9d)))
(br 62 (br 174 (k 6 12 0xbcd453315b595513165e99d0465cd549081c6e4254a129a846d7721425972b12b5b9155950a4c9036f88597c645562a6798b07) (br 182 (k 6 11 0x2fccb41c8ad554f524d716a9a8995a565535355862b132d244d2340c9ac6e2a90c6490cac9599709) (k 8 16 0x8d9972123665cd4919895d59645523b08cb2cd232d5ab3135c59a4665c1c41cd598922ac88fda4b99aa931310746e425aac29acac5d85ba0f35595318ac64354cb51e3e95c242069fc654120731179315658cac2a0da56a49c93d05074c6a22cb1f1aa32ecabb09398a6683d44244a5ba9195a56ac5909032e2a3aaab9c7c8c972d7161b8a8ebfc4caac1e2a1aa65c7cd784d3441e424ee2a9aa7e8988aad284cd6322cccb3550798a561658ca8298ad45d8b562c8490a0e98d442b7195e551b8afeaac548aa32a4c269bbd1528c881d3533505515a865c7c95a32bb23eb2aa34d14a5ab164247d2f35d354ae13ad0b590890ad69a4847548890ac50a53552484b5316ea14bbacc53b4d48b5345363254a831b8a8a6c7cd74ae139d))) (br 54 (br 174 (k 6 10 0x54443d0995a4e92b3c15192ad49159af3332daa4b0a2d64a8caec24e81c656aa488dc955146612c50c5a0a3299a0f15) (k 8 19 0x1472452b11b5aa6693a131f092a07514254548afe64a8e95b3ca8a8a1424d615255aaec5d992a39aea7897a829fa47195462683907b0c545456ab48a3c65618aa92c52625890324b1b24b0f5a82ed0f549332541d494c503a88bb2c4cf19f1941e8a1968dd45331524c9933153c9daca9790398c65078a84465665c951984db4b4a1247ef2a8925678b55d88ca62c0aa292ad58a2b2b56045ada4c55444c5255457667aa48cc26dbbd1255a9074955284889a76a9cc5518a91f192cf1255aaec5d9af1522aa4b152ba6eb492867a1479a2ad2a892b4950f54899c95595151984857a7f3110798ccd238a88da131f23292a12cf16a92aec8c92ab0c545456ab49195862ac5a6e3432d0343d2398a228da9ea493156511526269591533e32848b1928bcd155111f54d119da67154269b7d)) (br 166 (br 30 (k 6 14 0x30221642249aa5288ca16d230852e349548895ae834e356a2d6124d5e44c9724892a16f1f5a9ae8389ac65754fd41899ab15) (k 8 19 0x16b79125488c244d6b512aa6b91341d6d5ac54489948aaa2153154888330a544a91944d078a92528492c7d07a8a14243190e3695656a30a2ac5127928c69924a97279083e358a4aa443092a5c94b5d206658995da164246d3340c5e4f252893b16329ada492e0440eca1e4951c58b210c992a6289d456a19e28c64791c4a120437d078ca4465264d513298a0e51e32852968a23e81997195fd795b48caa35b12361206d72369fd3ca3a3e91a6a99a7ea8c4c65c1e2a16eb5194cb254d58493467a2a548b909a994544c94267d14a9428a8a14a9529aa1e58a1d2068485aa6290a8a849366604fa4d6a4d8f89127cc935d5541d138a84592a50ad451d6a5d19481a14a5504d5678b72845092264972852a2bca2a5d194d55d84552290c65595258a2d)) (k 6 10 0x282a4a2692ccc8c8b5294d5bcb3c6aa82aa90aa4a4abb1492bccb92a0f511252551941d6a5293284b14658b332e32819195462715))))))
(br 138
(br 78
(br 131 (k 6 12 0x284b51624bcb12649127cc989aad5514214313558912aab52aaa149c2c47ca16b8ea48abebfaaab310b55556cb) (br 143 (k 6 9 0x1565a943649ec50ca7558ab64a64a5a122cd5b29e329189350b5459c444e49f559392ee4627e32cb) (k 8 16 0x4c4df35435533486624aa9c2ecdf4bc97c6cd512f6fa7f194dd3c558552241ae977350455c0ca1878ab0d524cd611af298942838cb2c2ed554e52124632b31414654b2c52f81a66918df3552346d362552353850c3d41147558b141c659646567431415596a6486f9aa9b1554e50648acca78c8ab09955afea3a721e8b64f976207432366724cd54e5071965cf48c85fe325cac44ee332f255be0bb418bb50d0b40efe21eda53c65aa0938cb7d2f04d976832736d29e3254912d59eb5c8c84faa5922868dced732142ce7297c0c934c8930b18ca5244a849713320e726b976b511606f5099d76c9126b9a77230a15d8ee81c3dbe27c4990abb29c106b329e325492244a846ba73232070f14d5969687a82536320db19bc9394ced2b56a8b121ca393e87aad9713)))
(br 158
(br 106 (k 6 9 0x4e569152b505d0f6f244ed25a9534113232d1f40e72b4c8c4f8811f5762268b2d29cc6cc0cfc9c93eaf5a84fa04a5314c319) (k 8 19 0x5fa4a648df2c902388812c2694aa4491848b2cb78c92e6485ca123d19609a832ad6e38c652a612a4265232e5091e88313632a09422ac8a9a947554d727d4a5503d01ed0539c4a132516f192266f48891425194e459265422651137d926b884d1d554e489a0cd714254b252a5d09cc64bf48d0622cbf32c7f20d42a08cf225226b9922723797e670bf1bc972852667a44d73254a6d04c8da9ca95095092e2544e5238f95598b2d2517254c457e2832548d1f44c83132888e2b32ed927529691aaaa08998c86b9b4612a54a7d2e29c9ae5d8649af1947cba4a9624ccab50d0b40d4b556228989b40c92c7cbfa7264c4d6e1458c9729ca4664a231b12650a233f545beb50bb27c894256e38a4a16250c65232d5be8882eaed4727c7d24532c5))
(br 62
(br 143 (k 7 13 0x9cdf53232cb3529096292abf17681c646a92aa109f244d74a8d752aaca69aa4254d5ba0eb51132ccbb3144ca12d55fa32254915594d57d19212a6adcd541d6b9d0bf48d192acb533916172951966ac4e36256138d) (br 131 (k 5 10 0x17116b3935c9149c4d550914997e508a155c2c28672aaaccaa94a559aacb) (br 152 (k 7 16 0x5f96b4b216819970f15351e264197e59c646593355085264df898c55d8d5858df50ee6818bb40c8cce6362fc83284ab355977d1aa6fa1e504836593e43ccb5db5232eaa1ab6532d039cf344c92e87a82508851852a5497d6291b3556bbd21e4295257c51555414a91b2dd6a26458a25ab9d11340cb35b8a52d5be4e6362fc83284ab505978d232a089f5291b628df2c31b5a9412d5ab5d) (k 8 19 0x2ed1b42d0317648acc5d956132931dca15989cc6cd5918b34be16b2afc8792250979085be94459c5cde6fa3d1bf192852a37cd543d472c3395a90f27cc5acf3921e9cc64aede54a2146a9be9340d8a16a62aec6a94265c3c97a368cd1cb0a3339e686a94265c3d715fcb0a3339de8be8f451284878ea4f952a51395756e6fad46fa36c51328cb573a37ccb232d5247612ce918b9bca3339c691948c6aaeca8dfc2d4d5bcafeada9e1ab415f569da9194873b3951e9a4d5614cd211be4c9966ac3c6f96e52965535aa4cc6432e7323b6c4c316324e46929a536db196a8d5256c248eb66faaa20d7f5b4b9a7b5c6b8ab2fd6d5a672a393387a462829cc6d3f276b2a074d2ca81d763343))))
(br 166 (br 46 (k 7 14 0xd633d56648a3b2d132acb35f84db241a50b67912ab2fd2a91296b48d72ee829199250aa420689a248722d92135222449197e834a98441cc9b6a4a2848ca3e5fce54735cc94a9b424cd722d7e6497641a144454e8190744e1647d136785fa429144c89a3f3951d262432544d76b50994468e215ae16e6f9331349576c5) (k 8 16 0x46d3941c6588dad4bf8984c972654e5795a4a1272b58fa874b050a9462afd22272bfa8e4fa94b93091b4fc8b42885185aa42cab44d0346d6a4e49f2dea197e914ac6450a328fa2646dae22690ad4d55d8d744d1f9cc8c2cd4a428ab4ab241c4df8990e5f86796485db489a4a9135cc95290a14a4cc65aa1af1b2bd8a2250916d8997eada9e4660e8fce48cabf4735c55912458fec94a9393142fc9135c975298a4ac64489ae2fc9135d2a5d98aa10a94aa722c94a62977413244a254c90bf9c9926b977191194aea44aed4352148cb148cb54839aa62db6ea6d23241992324bf2552225612193134bcbf10747e72a39ae64a54da3249517e419924d42830a544f126bf2264a97e6d5a88120ca1264358915044aba9b5aa3d)) (br 54 (br 190 (k 6 13 0x4461e6b993310a8c3cc998a47432472524a48d2a37d8b1941c91923b3a32839672d5235891941f062a70f27294c6494c8e26223310cb98a228ba8b3b4cd4f48d07a5db51f) (br 198 (k 6 10 0x12946c2d6968792a62cc507246b9a1e89aeb252ca2e92a6ac64314953254198923504d589a324664b5d) (br 206 (k 6 13 0x4e53346d2921eb499237d6a6acc5071425a92991c94285039ca8a98881a173935cc943d4a162a5429ab19282a896a14aa8c3cab2548792a5cad4d7326628385d19643edaa531632286a2c664b5d) (k 8 19 0x13112a1758a98a8741325071294c52a5a98b192be4a5658cc9491a3699aba948a592ab517e55da4316d25ac3cc9988990596e5959c9ae87992a50b16e5959cad4286729508b42d032bd099cd955d2cb451bf298c862a8487ad55f11359d759ca52aea8b199294b5a4599064a9af193260f6d0c9988c58c971445199294b4cd1b575292722861e32ae6afc9450ad33141c2856a19d0342cd743d4a4ac645ab26dbad)))) (k 7 14 0x144c920cab25f2343c419928521ec512f94952b50af5596637d258588343cb32159681c642130b32e22a890b2144890687b2d038cd0cd50d55f906315564ed035ac4c2ac8332eaa2aca92cc832d5196b91b2d4952159307))))))
(br 106
(br 132 (k 8 18 0x95a0e92a9b212c41226ba4c8b859965d9662ab5b2ce5683afc2da5ad55459592f69161a28bfa4a7297a6a2cccf42c49a9258a5ebb32e4a29b0ba185fe357d12a5fd34a6c963e20d2b35c8fb2e0f2309f6292a286629349528f9d2b290d553912e41a7385273654bd3a2729d5d4484874e8835894a36d16fa48d2fb68b32eccb9a84871ab6a364a19e539356516a578d653a5e43a749c93ea52569b192228592550d0b465970f) (br 136 (k 6 16 0xf33d0f234a075527215e9d2548d2946d2d5692163646e8a30b3d4ae061764ad15394964f192422ea4ebf232929314961665a070f) (br 146 (k 5 10 0x29ccf2c49ece44697eaa88d07746ad6320953cd34a923254ad49a2eaba32e1f21) (br 144 (br 135 (k 4 8 0x95c0ccb1734be5755575350bb51d9685cc513) (br 95 (k 7 13 0x4cd1f1625aaeaa88eb55574529221f4a55a48f95f395a8973c82a98a4a94a48aaa9a8f45b3d09332d3e5994a24d515a8528a55acf47b4d20e8c8690f2c55469a0d23caa34db28755e551596fa42d0744eba2eca7166c5a283ca4d49126539a47732e7a8d0c5166792d551a689ca934d5f6ca0f4b53e91f41e6a48d4d17cb32967a4d) (k 8 17 0x2cf390aaa0d394bd4d81cacd7107072b69ea6b1310b958a6c0e7a6ba267935230a52cf545bcad2aca722627b33c4d952a541e964ad0744e4629a98d64aece469aaad49723e2ec9f13e41c95314b3a286598b45ce9e46299e6368e832d5654e81faee4194e4b96a9daa89d1e4b52e8991e5755945393e3155559e34082309323caec9f2aaa75953a5289b7d4685287a8d12a469e4419ae1ac9b21c4da5ca399e83235764f94e5289f57a745949a1e8fa0724f21c3eaaa794ead69a2749f0612548d1f4712653a8303d90e61174715dc9f2bca74e9242cd3a6793e5391a5508faec9f388b3308aa970ba62865a3ebb27c32d76c6883a3aaa9caee6baccaf4e83598a9dace45aec9f4692a7922658d554e56644dae1c63e53ad67b19))) (k 8 17 0x29c8f97649d0362d356d0bf4a962284b1254fa2e91a42cbb2c50b392165f8c24c94a16285a29b442cbb9c8af32d4947cbbd348fcd49e8cb284b33c8b35892b458d8254b152e564ae469cd15552462c4af50e721425895f39c6cf45d98a5095e52e0433d0b9ca3f758184b94ebb27e4e515358785dce49ea6a4f68b1b1764fc9ca2c3ed29d2aaa6a7a5353d9ca8a1773d4e437c853c84a9c97f4d27a5f963458d88f9af3d1af4b21c35e7a5d2c495c4e0616653aed0393a1eb5)))))
(br 146 (br 98 (k 7 13 0x2e693214afaec6c2454d4a5478d90b4549d0f0bf282aaacb1943d5d4688db682163255a3410a4a97632b50bb8c95620f195a9369a0ee57c65419ec851105da4687b7d1113e59c1d1a2cd0b2ec972ad5520ebf43eba1765bc667b09) (k 8 16 0x2fd2f11926c84a95448cd149091948c9a1ead491a32216b2a531948d6a17e97c2521464b111194a4258aa2b52ed742cd9250832e42a2a4527426322cc2e9626f96e88c64bf5a8449192ec848daa2b5a08a2ad6473d0aea731b49d0f5a9221631948d0f2d612889b4648bb44d1b43d6a5fa46324a12d4cb505239e9214250f48c9a369d426cbb5a9555052321694c669a16b1936a148da4e122bf32442c64658e70f9090f4662241c9b2ce124ec90c1c2327b8da4e11359c65be932369ca1e938bb4c485a575590a14aaa7b1f24293a3287a27112222ce0f095a9328d03087a548db5d53464cf61221e612a6421ec8cb2d221270b23e57a22538b749aac48d263fa6d6a95)) (br 154 (k 8 17 0x10a57c6c9185fd34ce9748f95e7129a8514d4990a2cc8557a8f5d8dad4254a516a529629d8dd14a3a37390b55d9970f089d75075353d224f209b4d1bf3d488389f498db4a887962a534d29a5bcf56a18aa6c4c89a328f8babb4288fc6d332ca8fc4d2a23e5790b1b41c2ae0e89ad53a10f55c6d1324cb32448995659ad54a65c8490a7a33d292365d96689a7489931465554faa74d0ae8f2b8b1b198dabe99aaa90cf56b112325ba226f8b52fd198399709) (k 8 14 0x4ac95d34df2dd0702fd6c43b7e9a23f1b4291b154851be9d4c82565640cdfbfa434d5ba0f191be2bb1b40d2724eb75a84e96e99a285aa471b0bb190792d56f4d11913b412fd238d82d2769a990798ca565ab7e433d0b75a94d2149927ab741e8a46cb737d6d5745b9323c9134d0b78d9bea6cf643312068ba7e93aba5b8b737e421bf4d2365d93a8527ab741c8f9be9e96e83c868b2923699955908b347d0720e8cad481a1521a2c4437c9d46e5648e0e8c8b74bd1b37c978ba5bc667b09)))))))
(br 111
(br 154
(br 85 (k 7 14 0x2c5269da22b54144fa5f4d1652bc5892a934443d5acf424d6a7d0b55399e49a942c52f27e125aab42cd2f8892632c87b6c35e3298c6c8cc8d338a95a9d0a1a4687b2cbb282a124d114e843d965d9429d24cfa8295b0d1238aa66a3857c8d335d88aa669d29cbb4f8308f29096aa7246bb34899c1d0f4f52b4c52509d2d68e2d67a94c644e63287a4699c5562bd) (br 101 (k 7 14 0x454869234e64a8892f4f51348d398aa85552464aa2a790a8c8d4586a2290d2c272a18a95a92a434111551521424915e8bd134a142a4a113b9a6e91c54834e9155161a56c6433ca58697a25e9ca76a0c4c5e9734320d238ac3c534a52a4b120eaca9250a12529527d1275dc350a2c52a19ea9485094f55b05) (br 109 (k 8 16 0x1625794a5e8d3694a62a928ad51d55909433714733cc583a7a8da264dc3ca43554e62244e5292894976a3ae2b1cdd398aad457488cf539115bba5f4d5aa4a22b3d2ee97d349e8bab2d758a45441d0a9ca4b6518a5dcbc59ac57a2e657b3a9dacab52446793b2bd6a41c846796339569152b61b19232a08bb58d4754c5da68b32ecc523254ab2b59e844ed2678b28cab2b52a45a90a89aecfa868b4af2aca32b523699d1462a672156c14a9ac62854926f3b2f626a7a570f) (br 93 (k 8 14 0x44c8aa42af0796a842978d2bd55d4924243a26426568d8589727d4f43eb1457a5e538af4f922bd4348da728aaae9d3cc64485294ce463d85ec4d234ce2a67c3c8ca2217b134f489cdd318a94d5d51122699af61a92889a04b14284be3294c5491c2545629394949199f0956a844ed3f4e4bd898cf878bd8d88346d2b27a94c8c94a7a7b2568dacccf8c84ea7a7b13f4d13789a8b312cc479524f542cf8891b21e62a66a0c4c8ccf489cdc316268dcc62ab5262a4a3292aba9e95a21a4194f3716ab32a28aa7ad79188caccd78d8a8cfd0f10a50c56265657f5249f99e59a2b134366705) (k 8 18 0x12ea38cfa1c650f15a87cc4d7079244ad275392863252ca5d8cad232a0ce56a454a8a973b9b8cf2766bc560a5c450a930f2ba90ab45ace536465214550f0b76285ea4e2a4e9af1b4191943d0545c4c14286a934116ab195a8ac150f89ccc8dcac9c89d6b99f2308cd94b8cec8caf62a45505506a2466420bd8ac64b5545299c939515212726b96c48921419ae9c9ecaa91341d259c95a8b0ad588d76acee4622683a1b052f74110586c8e6628a455292c57a929154f4cf6a95a51c7962c6444c62cbd218cad457a4a90a93410b58a99e58892a276322347629ae33cc52c55b058d9192d656b3)))))
(br 130
(br 90 (br 140 (k 7 15 0x103ae8aecfd2146d775b055ada9cb10ab569762bd9240d13b2b3c6d9365995640d43679624ed768dd1c55e7e2ce4e4fe8ac0849a225d92545aecf498a4225f6d31495122368934292a5957950934a19aa0d12a21495268b43da68339274d4c4ba14324c952698b4d24697a425dae858cf28d8ce49ccf9fd35313e91b284af40d574ee7b15) (k 8 16 0xa0a7a88c4c93a4688c1c4f62abacc498c842669355ca10bb50cf6a288a42176589f54d1219fab53d989515e4a895abccf487cc511898b336cab29cb183aa42f34199a5e91a2251c625b1584353c94b3d17689ada7d0d789a42938ce9195ead9891b2371322289a2e8da42db0c533d66559b64983897d051148c4fd5b3141d53692a29e891d353d3c816566486b6a7ccd4305d9e4af90a673b48c9e93d9d95f1b928bb236c56b9414955d5a4a0d44aeaa33d89824753355415952650a232527aa8c4c72635695453d2a29ec9498a4a1f6a29ec4d535909d92e88b147f33ca72bdb68da4622b3122b13818a733d560fa9b23c88a9d76c9)) (br 132 (k 7 16 0x4851145462a2b2313d9b8c5454cf8d93b5d862d6d1591859c9d216d867ab48565c641216356644d6d3f46937a695a9e857a933d4ecd78d9962f6c543ccba1853b14bb6d867d6cc6a1e65aaea6d464725) (br 138 (k 8 18 0x1032acbb324429aa1925ba549793ebb85ac53569a536ca354c5a0aaa2466d9965598a59d34ba12a6d14e559665d0912569a2eb16ba1574d554fb191969093b8da67072f26256d5e6ba17653967196057926f71a68a8cbd5db4937b0a6617662d3487a666d2f28ce368313065906999264dabc89aed0a2ccb16294a6a889a6681956b1314b72cc133134cd0a5098abb162528796a532bca33cd10f5d5554caf28cef42dd0a2ae74fb3104a8ea3e94a6acc4b8976bcc4d122ab3151d3231531296d2648992c41fd57a68e24c9629518a7d1d450b56333d) (br 144 (k 8 18 0x1075748d49481a762b5965991b54cb30ad98c0d634715ea883368b59aa66bd6d492e659aa73115f3726246d46762633711ab36d90d4dca6aba8691b519195b35d518daec9b8ad2edb624d110794fd49465315d93e56ced662b51914a59c3456cc52f8195b35d5141e362ecaf91b144996615b3743d3fa995360ed654e9615b314dd3f9193f8d8ad5553143606cf147555495995b234ad53856acd554c69e2feb329caa95a64a7f4f8685d9f4ad28eaa9930d1112bd7655967259b8a4a2257ace0f33) (br 162 (k 6 13 0x45d2f48c5d9b53d53448d595694a0a75a666bb36c54932cb2475942c34d726707163190cf2ca3a90abb8ca662ed3386856ace0e91) (k 8 18 0xb6d055927e56cc5650ad98df4594af9986d2cab6a166228eb2cc6b30d28ebc858e671349ecb4d17f898ad356633d266a5a3687a4659465a228d1d46acf4b19292513389a7b4186a0f5d092c9e224fd27a093f41caf49c32e1a5893f22d5a52cc498cf54db4e34a090d9ea22a4a0e24a86cf5695349ea3693d0549ae9638106d1f45694a6198a92a082be6681a4f313a9251f50d68579ae9637521a8182244392a1abb1335da8eb32c51a2c54a4f4b12352a2c4fa08d324953167b1329b070d52e9491367a2a51b2526691a4e92c352214acf2ecb11134967a86b1492574aee1579525315f452c347d4f49e93d2364a2650386a44aa5246345589a4a6acf5311530d30854c4d071530d2b22555264c95313c8495491f53126691c3552bb21e8db2c4889aaf07d57552c92c50b51))))))
(br 134
(br 135 (k 7 14 0xa708aaf4ad2e54e8b2561af1545adc95916cf0a75c99e2956e7b142ab862ade069b0b7818adb2aae4a5234ad335eaac2958a5588199e9d215725eb6c6da262e72b54d4b2a2a9a9ea5c4d33b28a0a9697a6e2dc4cdbab9134c51526297a67235eaec13aa54c52394881a472136d1367897c8d135d8a1a46898f29d13ebd29cab2ee2acb) (br 140 (k 7 15 0xc52ec6da14599aa52d235d8db40e7a2570348d8a22c2f54e6593f8714e65a0eaf5d491cfcab8588d3144bab59f2118a429550992367ac5216064ae4e48d4b2473da2a744bdb6a1a0627ebb166c533e5628abb33e4709032ca741a872f14397ca4b9b069fc861614d5565ebd214c527ad51ab219186aa6e98cf45e9ab21818b28d297a0685af5b715) (br 100 (k 8 14 0x99a06a09d585206ad19ea514a252a0d5440d5a88d9493a669e9b6a5206c54ed74628bd5d8a9a8691a5e88c9d032229bccd3a19f032ac3590ebb54d145497615257b3c911167f22448a9d4a635255d5450f449154915e82f54e751fccf1966d56857c0c88932bb0ce488da5d8bd3cb6d8b211b68194313b0313adb48e5214a358ea3fb2cdb9e8db2350348d9e484495423497a81b6d236292332cbd5dc24819964c52124509242611b55e899721969bcbcdb44c44922c685a37c85712065da470924a2a86b315e86d90e89dd4490debb9374d1692e86d4cc7f3c899da7122bc6f40d322ec92afcc4c486fa6ade8b94d4dd044a65e49db69ec253a2ea57a5e89c0c5095ebb206349765eb6d8b15) (br 145 (k 8 17 0x24b5142462d14aa8c535555a88a554a12a2d2c2cccb13aab14255aed5535e2a4561635e672f0b0a86a6ab291a885dabad5549695644ca969d08d274993a94aa9a296918f68d5db4d84a1ac2a2d4432d55419af892e62b3d097a9d4f4dcd7819262bcbd5d88b42566295962f4cb2cc5eaed1a32c914ac95aecd7378d514e57966c5234f2122569aea527b45455562cc598f6d72ad2f212a22f4b4a52a125e2aa58bd1775732e4313) (k 8 16 0x136ad8e62d8f619c0c3d8b62dc7b89a4c89acc126b9d1c9d27cad62856a9d7a13648c5566db0b35566681894ccd571fe6e2573745d294955940d2748859a1644d7697a4b335d54b40d27549334bd2509d245036d95337a2899a6f6957d5526e89ca62a40e12a12423c90997897a749329c7909d97a431581a8615b21998911e515275b65152512233d52a5266a286f26e2a9d2424eab682485092ca90952849942aaba369528493aa514e5b97699d1696ab)))))
(br 138
(br 137
(br 145 (k 6 9 0x16e418a72ddae67a4c9d97a4993f14f5322d42bb07b22d6b2eeae1ac8b2ed7a35cbb24676b317664a1ecb) (br 135 (k 6 11 0xbb16e4d8d5458b927db65d9975d0b52c53626d162c4b96d8a15d9967d0894d9164f84ce069da6c9f215b635576324a12eca765a742a6a72dd166557f54d7650d372eca7659b6bd) (br 100 (k 6 11 0x2ec5b96a5d84d36cbb628cb2ecdb4d276509973d1031b5335c94e508a6a7a9c9246d4cc4299d765aa74b2ae29ea9a29cb72eebeb9a6ebd) (k 8 17 0xb732cb32ec9ca74356e2a9cf45ea7a4fe66274bd989311565235c7b1665eb6c9ca6d2e26cbb41cdca68a12f50394a762753da089cd453f19d41c484e8cf294ed41bc95119d4134871262aed04f226f3b215035c8d7b994d40cd74e56311b5d9aea8a72b193a40d639ed06d213a9baec9135ebeb51575dac66b89d58c554fca0a765dc85a69e66e14eaba6ebb26e94d8c9fa869bb5ebe3149d25485176629624293681a7ea12384bd76b19af732feb1a726bcdc274a15dd7ca213e4888b50af45d9ae4fb14952d94d0f36d25450962429229d328bd13a9f0a122d7a4eace1b8ce43aec0feb34e90a4590e2cd264fb5c5ea44de3145da74952ae48a42bd418a15754d1f42ca492dd664589f2c5266daf44893e9506f2c5664da752e27e4ea36bb29ab2a82a1a9e4feaf3911b59a165db5caea7e6d8db81d8d6b19))))
(br 131
(k 7 13 0x12a99aac8b1414dd194ab2cb30b332e3232d439b96ab1119232a0aac8b859972117a126bd5885e93aa725caaacc4fd1b1e4b93e93a9f5a84ead68229a6594a4ed0556276b5214cb083539562c566bd316322869da9ccb0d2a0aac32c854ea7d92db)
(br 146 (k 8 18 0xc943c64a547519255a948895794838a6c8f244f22bd2955e32b53546d996574a1ad4c525ed58c83a90687a72db4ecbb32e6e4be46a09b42ec8532e5e19636cbd4a42d3348d1b4a846551a1a5259ad4892e4a5232c51766d6d8b7b24b91b659c6642485ab4d0a1a6ca732c41b6e329b8d72e646122ab2e5924e4b942491b2464d054a4442853b55c9211b42cba1edc4db4855ddaa8b192e4c0aaf395a82ccbb489624a943191b6c92329bc258a05d5aa169197662963192e4abce5ab3d1266aa2e648adcdc5aacdb636c6da9ec943ea615664ced0f54d9610655d146d55c53906b521ecb1b6b3a18bb26eb3998a9a66b7a862eebec9276978b536e87192a699a870f85828a5ad1d3b9e9626dc663643cbb64454d959c912649733d2e284b025ca32b0cbe46bd) (br 140 (br 78 (k 7 13 0x314af137c1aba4a55d21e56e7375819452d67e514795a571574674f341c8ac48596335daa58a82c786f26d77216819fc5ded26d244539ae9b966b5b88c4ad5575167e674995d49be245ad06bb3d0874f4d50d74d9165599eb1819092c5662c4875d8a1cc458ca6176704d94f0b419969d86a8fb1b32d664fd7b4ecb3a18b322d7b4fe472f) (br 106 (k 6 13 0xa7306b1c2c11cd73cacd430adae6b3accd726d854fe7a142b31665d9368397c6c14ebb42cd790c8c9ca8215ba3a16a6ce523277379e93735d0f9090f03) (br 98 (k 6 12 0x2468d9036d9665d216919768196640db60da954845a36cb32ed344caea5f54529a493685a254a1264bb3d0959daae2ccb1819f45d8b16d966bd) (k 8 18 0x2cb396c5895d4710afa477d9cb12388794c8dcaf2c0ae339624991688b3d048efb399e86a4d0a7324b72c47f9e97462464a64da268c92dcb12ed745794e116cf25d925b9734d1425886da430b12a554f2b127d2f2164f98558a4291a5f95167a1a6e97d96725553d1744d25e8112e479b4691022ea54499769112a58884488da4bd0249c48bb8de911d4810f248a542ecaf558479543d114f236ac4e21769127ab2a5ea125e812569abd162126ab25459a84559266b97636ac45da16559069f25d7a7d1623e88309f2beaa3e92a2f9e4c91626da5d7a850a3ce5315e881a6931ae9032ecb304353966dbb190b12342d261f736b79e70e12a58a7b03276bb17653c2c53966db9f84d9574348cce15b50d4e4db6cab09126c9f6dacd2342d5e1c4b92ee536825d1372f2546bac459b6e36b5)))) (br 152 (br 135 (k 7 17 0x196db59ca3a770b117bba7685acaa0855a75bd6b58d5745592e539aebd589174ef3e438a7ced1751e424ec2bcddb629d73156cb97c0c1375b2f5b6559032ad965d8a3b2cd712a90d3d2785a0c59d9f81853c0e5e4bd0640d67558ab0f2b12bb2f65d0c5597626db733) (k 8 15 0x35f12e2974855956144481a166da673929e591112553a3eae52925e2f5b69d853996bda9a66b69032ed0b14e65b6d754cd3a4ce7a19627536db28681cbc5eabb2128699cf6d24cd4346ca1a6639b6ebec91669793b51c5a9569cac4aec84a3a772f819032cea632481aad9614765ac4b34be8651cb12ec3e97aaec8666133649069d2ec16733126494ea5c37658df53ab513f2756a4b9f49ca8e41976649114e56abd1325a86db0d75b73716a4a9aa1b6bae753a33a9d59c9a3255d3689d0ba5886a4cabab0b6cb4dd6fac6850a74c50c92853a629e4b4b122c87964972b513a3a91b584b93256a493567b41)) (k 6 13 0xae9269b2cd624aa7a4844854dadca4f6193214a4939dc0c2ceb649ad62ce77230bd2864688a76ab12f9193d48666bb))))))
(br 106 (br 132 (k 6 12 0x2eccf20d0342cb695a4690b33e9a2368b19176858b191c950709faaaa6c0d2329ccf8ca0e97097aecb133e464ba07370cf48d770f) (br 136 (k 6 13 0x14509ca3689cc52b257379ea4a2ec93242b31af03aaad49712f5a881b02b50b59ce348db1a1665ace4fe9d9e8bb2d487a2a4b191454957681a370f) (k 8 17 0x10328e43a5f4d29abad65656054104e96acfa6889aeeca538b55885796b4d85a8f3931aab92714e8597739185284359ca4f815a97520693ad45a986d224e284759cb02b506159c755a92446d0b9ca4e7f14945d679c85dad4379fa4f694ecf427562247032ecb19e90349d0e4a9032ed0b4516285a368393d13f9eabb238982d62681cf5459b8cf184468af3cb14634f24195e1766ba7279ba8aa4e5475acf4598af2d49c9e69b6516681d54578922a90a2c56b458c867c0c5aa6d3319f1b41d2e87c842af399e8da4e527a690aa293d18a9ec8d4516b554dc5944cb169aa28b59ec64314a759a5d0f90cc45890b3ca7aa28578835ce362ecb1314cf9593f33d3d898cf41e17192274125d3743e4325))) (br 146 (br 132 (k 7 15 0x17685c64a1cdc4bc3c2c57685a532310b90867a17195552343c9758885a871957c973267aad0b125d5a851661671943d7691a16a685da17194dd0f16243a1697c8d7a8d0891ee16952a6b1906a1aaa16e831b7530878596343879662ce6e2c646a5095acc5997a4867adb2ed0b8c90b6f4bb3256d2b6aa87a6e2cc97aee46c5) (br 136 (k 6 12 0x10f63555675592f53d292baadab2a9a1733d9b92b32d0baaa1f2111942c8ca53554853343d6a43d4b5d0b54f4cf4a5b6999974509da56b55366e2d61ea9) (k 8 18 0xbd21c950cb2bcbb15b296d8db5e92a58a144698f5cebab2b02ab8c0a76db4ad231b658c6e8a16683906b1b6d4328eada0f1b4ae4e87ad485a7a4390b23d2a2c5652ca3baae8d574ad216c091a44ecaabcf56a4fc8796ab129d0b2457b391660d25cab56d5355111a6bac42bd733d5a98a2ec6d9965dd4c4ad4f51e168ba368318a6bc4c89a566bccc8599e5d8bb628c535e27416482f616c90af24cbd85ad517aa9651136794e85ab4b909756ac4791659eaba2b2b2b42b5569d4459764b8d24893d2c565555575aa3485a144986a47aaa9511b42d261ec9741d3f428569af1b42cee57b14166db629764ee7a85af632232b332d575cd534ac658b325ccf8cced339b84be177346d2b0bdad92e67d4ca0a7298c4e1f21))) (br 90 (k 8 13 0x10a248db48487a6833a36db21d5a4ec646754d206aea7491a5e93a364909fb6c8756893458c913272391a4c92722369d236bb598714e6464b84ea17394869b195e8596d2a6aea90a8b195842eac4df4f264a8a4843cce54d8cac2bd98cf436cb18c93f2b5450ba1a4a1b49237520693a7f4d0e2a6a8abd06789c867b292628393705f3cd2c4c576c904927672c0a8b1914546d9224ab2948c97454590b167b11) (k 8 17 0x4ad13048ace729095a1fd6924521aa92a2c49327491a2c644856957551272952ab655d4f252a8a2d3233085a6caaaa8b395353b3128a44e432917564a6e8cb0aaa94a4dd2fa2a43110c99582c4932ed5a9cd154d256330908d81a369389b1072155a509625e8bd2c4dadb246bb11a4bacc5d926819664392a9da28235ad5955aceaba2cd7b1924687cac5ecc50711b2bd3f237758c9194ad1a3c97f46e461dcaf64cf412846c6489368f264aea948ada8eb2c648c91264cc507a2d36423255511943d4e36cbb4f52f9b9666ba0e4de43458892148c6d919819762ee4659cac6d97615b214bd275d45d8ccf44ad19819762ee473741e12c5))))))))
(br 93
(br 138
(br 101
(br 130 (k 6 10 0x1134655d192508ba9b9521374cd856d368b98cd343c8794c912548bb3d05a66b615050a29a90aaa858f82a4b99b90e8598a7a7d) (br 106 (br 95 (k 7 19 0x598688ab6a9a9e89a32a6454d32af27c4c9f42bc834c93e554243330d47d31465328510a43a9c8906310d2344c3d20c1ea3232955321e471264450f54d4f44d224854d93e22c3749ae45794e264930ad3e91) (k 7 18 0x16e67c341e485368535329a9e61a0aa269e67a505311326d282baa623d1553d5897a33c8711e5793e23d0e7929d3b1904fa7e45d1d3733cb716ca727626858c644d17466062649129d1353d259184f90a489628cc344f9f4ca4c57342d034652548d070f)) (k 8 19 0x20c8b2a89322cc920c8f3686717cf2a106b479068b9664990e43d3e910da91a1e41a2426c6529d0e479224c8338ae36a3ccf13687498a5a128726c8f2244250e3c93647912671132654b4249b4393f9b0b94250e4d9234792244933850795391647936a924681c5d9240d1348d1787891a1d172a49317c4399c58a42cf2bc43cc42a51e67c3c678ce579474392648c6506244894244997a791ac9c9092eac454cbd1313d64a5e58abc3c8ea48a9d429d10627d9219c9307340e628ca26c90a93ca2f0f15e8ca0c4794ea14ea1416f37508a121c9f4e8a127c8993e9d879f4bf)))
(br 109 (k 7 13 0x10f2fc8358c3ea82649525f93ab326e8fc0c5a93a47d7a232b3c4c8f35c82d844ea4f1f42c6c1672f23e9d2151f3904fad4971526d434539125895e49af50a19255a1ebd47c9425c795a9521746d0a95a9567d3149d2f63e13a3891f1f9e89ead4bd9293d08f9ba3e59a7505112c5156bd98c448f85d9ea9a5353d92a2244c8f45c88cdc53aac29c6b23d1764c7c89c3d3a40ca095664a1f252761a4460a99) (br 95 (br 134 (k 7 18 0x9daae2865e9915349d0b92a3c544aa3c87d24699205198f88f22c634cc6f21c970022c82a8c8ca1e937494f29917281578535c5192e52648d9933d2712fa08f2b91574cda491a171942a12214d72649344843d234ce244bd25a090ba8a62b921719425622768f926991b50912689628af24c57da48942522d5) (br 106 (k 8 16 0x13144ccc9725ac945c885418935cd3b899132d9570f284cec939b8c52e49da165b596324ecabc4d1b8f97d224c5889214e5194451fc69f44949f3c88daa6679b5264c54f44ca9c650a163253155e88db4136992d4914990a31491172cc90248a3262c955e1724cacb192271f2265b3ed3413b4c916499b48923e9ba266ba143c8dac512653ad69a27c8931444d195a90244a6c4658d8fa64fa4d1221e5510aa5a8f33b2d891314409223cad526244c55783eae539224c5888991324190e5391657a22552244994eb526cf48895e6289b244a744913445514c6d21f48895f3d29c919ca125d) (k 7 14 0x2d4718c82ead4a19895e8fc6c8dce45a86d2849106d50ad47547c9444885cf426f3d5370f334243173320cf66727a8f46d6b110939e85a268509e51b0b69a3ea5e88a645396a8da220bb254e48f24aaac441752727e4a4789f8da22c50f69a4942e4a99291f45e36b5264da46d1111947d174c6364de22b53ea143e8add34509f4a6c7d3d10b138d83ea269baaa8fa62854c93146e2305))) (br 107 (br 136 (k 4 8 0x4ce7a9da1697cdd0f27a8fa3705) (br 106 (k 8 17 0x2f25ca7321534bb94f3352d2f1662e6073b21aa79374e642b3a962f65e14d9bc0d3b2f67a9294b8fa272303ca4d626297224cb959827a7f210e357243451cc37106399b459a7e8196c4990a09e59c85695145b1b4f26f4e94e1665c963916ad2f13d9da5e3f242979632352c58a9697c6ca74bc641767a3e9194e53a269332168dc6429e333d49531163135e9334653144d0a0d4cf4f4b98f8b126f2109d9bcf51f1394e9531381ad444e7625eae29c9a1f4d22247923c912c4975e91944e070f0874d91e4f56223c4d5c98a4894f05) (k 7 15 0x1231134c51750a068f9234291f2160a2ac856297a47ce21425ec651f1b0a6ad4b94291e9ea1a24d174ed1b12f2c6323ca12caa157b25119509624cc1a99e9ed5d8f2ba4969a535254667b3b0fb6526eaaa7a8da3246e630329b1f5aa1a23e81a6c932ac5a509465259e89aa6a858a1224d9426913650d948da6689cbd7ab7))) (k 7 14 0x46c899134c60a11eb32dc369329b2bd0523e43a06578aa4591eb18c84dc650523e47cdd2e2451387b544c66e2e47124681a3c3894e3e17c7120d2513f4b8bf1b3562604749c876aa4d1b1c48f244a159ad45993726c8cacc9192f1f6a88ca4687b56261731f2cd138d887486229d)))))
(br 129
(br 134 (br 109 (k 5 9 0x465214a49d1314e91f90cbc15f372acc99093b1154509) (k 8 19 0x91c84854153d44c9192e8788fa570544d0f54a12d523e41a26b728a64a331102c5325d4b18ca168a29a88c14829414ad6351f1a8509ba3f51829937516211e4112c9146d14a2aeaad26e87aead5549755548507921cb18ca1eccb1229a79bc8925653221d2f64d1467a7a58aa455646a6d453a514d50ca6ac6497a33414dc21545356468d16e53aaeba9aa97c3c2f4cac90855490e4d94e21532649723e8a926ca74689956c164248c6ac64c984b2c9ea268282e6a2cc819d2f3726f0543eeaa6c8487aa490a7e95a33096a8bd1ab192430f28b055b89da6f212a622d7)) (br 106 (k 8 19 0x47c646b48caac3e4258923848831628f82a232b2573d12782a82918b92bcb12643c89e58a7632b3232a8a7215a8d0deafa36b525c4bc164248d0584c7c274998ca2282a1f13226588b516a9d9e85acf6d20f235d648f97a56ac447cb14e96b3da28b944ca6c641273d33d695349b8caaa830a6c6ca6cee3299a5c514aaddd2e12e530ac7b59a333717f524b99e9519ba572326ea2c3e4212242d157557551276aea46958598bb752b66f21828599129b25c44d6aad2a622246aea9b3716d5366eb54aca6acaaac644654d4466e4de570584b5c5ba6e214438cf21d0610a8746a763227f194bd1387a22226a929aa3a3ea4a329bc860a41612cb) (k 8 17 0x16698b2cdba2c64a109d8ca43552ac90c8c5ba226dad417c8344e9a13d50d35ae2f2a495235e134d29b615693224e5bcac9e84761e56d7149a0a7a939731f16a54c4e360f6bbcad192bb131194ed3d46e8ab4a56aea124ed3790b5e229796d085466db455f42a68b4d28a88cf425e85b6a9a8994d9ed4442a9abaa22bea7a7d5748da22b6afa4c5555251f4669aae91f3ec84a4899234cf548a71246d264a990ab42cd3d33d5b09659454842d6622155d8c93d89c448fa7e89c6db70508527521426229791f8d88ca0b4d16a9093d51613112fe8992b829214150991c6daec5)))
(br 132
(br 134 (k 7 13 0x2472523287b544961e28a2c52199aa294af499c7e4649656d7025d1a85928b4a5691a4490a3292ac5aabf0858c97e87923489524654b43d235e848d074d284c943c93a2e3390e4fb176b4e89ba854b48c67c3d5acb11259a4adb) (br 146 (k 8 15 0x5796254b54c511e8895d4288f174671c4479e4910f6856284b99e8523e49a3c4bc45a12238d5b56a3146129288e8462aba35225aa8d04d509524a5114ec2dd5f466cac69356a2148f252b54688d16626ad5ab4d0598e3112dc9da168da3d6a19c5aa3c5d2dd8a65cf44b956468975090a4993341482c8d1b8f8b34cd0b8885360ba10af4451f82e348292342cea8727e85a669090e244b54ce0a42e333d4a450a9230a3e43d0ab1678a148c90af691c150f65ab40bf5b6a43d91856d3f9b9173348d2e48d662cc8943c87c8d9610b1943db6bd) (br 143 (k 7 13 0x9d46d8d5852f2dcad18a4692e9b9556356a5554b4deea1225aa357ed50b5465aa6d996bd12f8896e554bf6ad949ba46658b52257f4d166658c544a9a67cf465a228c891284a92f2b2ad69a534bac68a4b3c99a773729c4d942cb568a4a6f4d15a8de351a2dd2f2931b32e7b05) (br 140 (k 6 11 0x8f2148d32c1af1b4bd3b32e0aad274524af679ae10687a75960934ea9acf13acbb284997f3b4ae8e16b4d59616d521656d969e897a3db6bd246214d55f91b215b6c5) (br 149 (br 130 (k 7 19 0xa9a5ea12a4b16b59d185654298b492b6b2a8e8898b5d23688b1a8d17d21692b0ab456996c4ac3550a3c6d3b32d5aaea5f450cf4455a65a5f35023d9e59ad62224caf19f11568b2962cf2256e979973d) (k 6 12 0x4f6225ba7297966918b35e95b351669196e56aaa9a93d4fcb388b145ba166789d2a441a46cb35e1e469114bd215156a314915754512688a357ed5)) (k 4 7 0x12f4e55b4a46aa7b3352d0b))))))
(br 144 (br 141 (br 130 (k 6 11 0x276cb0cb4468e5bcacd726629b470de55b5e56a8d2415e65acccf4fd4da398a32eb719292658429aba1544c5a688ca14c5c68972ccb9966d736ccb5686715a5ca5d1b1f) (k 8 19 0xcb5d498ab6aba329ea224f63e32d7a444bd4e84453147db6b556cd444d2e8b9ae15e88cf47d5f93db693d2beba2fcd72f5112bcc8adb45a691f23ed71113e89abf9ab14679aea797aa4aa25466235ccb2fe3e0bf3168eb3c654b35d412dc9713ab521699aa323a6865c64a2afd0fba913ae9192b73147e6a2625aa82bf04ba4d4947caf5f96e524bd6b997191af239eb542355d4f4a0b157e504536831f5cd6a5e8c52f5924fc7b25c6bacd8556ca6b0b0b11a4896acf8c854c835cd5b492bccb2f61f25)) (k 7 15 0x4150d111b9b6c4d55d5154f4646dc3488dcd073b19e275514c53fb9cac5e8d5435354e89899f3bba894b2cdb9fe4c33d070b0abb552f868a797f2546497c35b63325793b5b5449db3e5685d4c2a22bcbda2cc54f29f5d6a88b4fcaf5460a9a8b3a4e53b2cad9aed54be1b230cf2f5aa65a6a314ad524bd147988f64496e67b2e4b13)) (br 147 (k 7 11 0x4acdb42c8ca569da17731572dd9f531114352f5f94f33059ea2cb2fe1a94a932315b5e68a5a8a695b458f969514b51971f9e85f93ac51965357e9eb545d55d5a90a65c16320b348d44aead4a2a731992a524d495c16231b) (br 153 (k 6 9 0x18abf4f42d4a992a6b0f12b4de2289a4a978a8a1489ad44b96f1f22e5bcac5ba3f458dc14a284c96e56aa5452f64a1aea92f5ab0d) (br 156 (k 6 15 0x1191135e49d0febaacea993a5acf495acf458cabad512eaeaa691a270f0b52f50f8c9198fcd5291226d97a6a93b5a8a9cfe1f25) (br 141 (k 8 16 0x5a98abf3250f10a4d5524d5115a889a442cf13b4ab656eb26493d5cad433d2f3396ea98f85bace8ba6a536236943c11fa0aa55a47c64d1d0b450b98f94288abab595c142de9664a1f3126a4f58b2913d2350f29a3267aaea46a22ae64d455d5ac9411e27d0abf36d8a58a6a828db24d05214b1568b16a831529a697a56cd4569ab3d0ad9a82b4d26dced1f9ec146b8d75891147d354ad7e47db7450b39aed52dc6d9e86da68a6cd43492650cf4c5414fa47c6ba3f674688fb6d5b75097214cfab83eb3a9e95b358897b5d5a8d50b1a2abad732d3b19) (k 7 15 0x5b552bed44b591cc45496a91a6b1328a5acac4ac276b62759d13b89586a323091d5d3554aea4ec4d962274756e5e2629d95ea3a6a1af23a8aa5ab0d0a4ae22fccb36ea305354ad54aea48d5336e8a5ac9432ea244d2f4eca42d6cb1075749553a2c6423292a17754fd6ab49354e8adb6d3ba292551d0b4aea711)))))))))
(br 90
(br 95
(br 135 (k 5 9 0x3142864a8895e8d8cf48c928d58cc55170b1628dc4c15e5091a5ec950a33e22db) (k 8 17 0x83a5e8895284b6c8396eaec4c09f49a2c45c1c9ca2294a5f0b48e2a26a98a3e8b11684a571112e88cbdb74b0d58a85e907a5a9a9eaba22c45a870754ec715859b6af083a2e2a33c7b4244b9168599e84b556658ca38ceb1d76264a46ba564fc25051ae4acd784c452f6dccc28e93458ce4cdb620e88c552585966042a2e0e5ba4c83a22db48c47acd2e2329ea630b48d0936d5f21098a2e2a0cf8aa2d064256610992a7297a568509f25c672f62b076dc9c1ed6622e9b2ccd54989b48d62678c54f61641d8725cb74e54711950d1f44ce2228918c2bd5b77627ef2a698a55d672bd1751d269b13b0f69333d114589da23474c4d74dc2c9cad23ca1227d1735cf60a52bd267b83a220ea4fa4d1e388577731948cc2858549ec7123c736789f62acc55d3b50cbd494b68935ec64af47d0a2449f35d3947caf3d8d788b6e2b1b))
(br 109 (br 86 (k 6 10 0x10689b3c8c945889199ab149d041a5caf67c142873f1565546e324664247c8ba4e4655e45a424f52188a9c8db160b03) (br 131 (k 7 15 0x5f20ca733ea6b1c549491358c8b0bd53d0c1f4fe43a4cd72acb31ce2b3f125aaa320f6339f488a126490938a74bd8a824cfa4e97b15a5a5cb1911214bd9f9111c4852f52f2124a23e7d1b49d2f43985d1b49d49a3e5e99c4b94e5ea162b2717aa69929294109d4fa8e9ca4c4f99e850d227ccf42cec54e9a3253b1f2f62b1b) (k 8 17 0x46a9a5e8972f62b3f23e8287f29d2b1ce7eb1abc4e4144a55351b09aaa6e82ccc4dd05998c59f95f2117a8f8a1d3613270a1629626795e4fc3c849092cd2b499421ae3ba7c455aeb38ee39ace3e8786ba0a9720e065788aa1e46a7c2c5ae67a5caf42c6c0af9ea430595854cf46d235552f64a0fa974fc791929c87d2757346d3e6bc7c9e8c920d3a3ecc4aac962a35cc91c44cca757593052f4274d74f47d98c56064954f4645ecdd2b8792b4e54b13735e664de7e27d5f1529aaea3295c9c52e2b1b1393da266bc0c959af0f2993d4e54d555354940f71f4dcb364ac627b319c9066bc54848c935e0a5e8539066bcc62b030f66795f0f2e867c7d2b082cccaf49d1b8f90629c834dcd798a4b1526f0f338bd43d0305d1b4bd9289cd34bd8fc550b11))) (br 91 (k 8 18 0x92a3f1522ab143c5294e12d3b1ee6e14e3d9e45ec6e620da794251b086c50f2734cc2558a43ca48dc7c828629fa124150946486b127e0b4f2a718a4ccc59faea8493d370313323f038a888c547b4154e8b2522858a9994e29d171322a3990e8791e48d0f53aac8d91b48d13125a191f8992544c932bd1f91c5491c25561134ad2641c649ec45090f2b192b57a125e4754f436d9454d04b1459131231f23f7721e56d05562562da42b19ed2705131a19316ba2614e89a44c935e3f1522611957a132b418d745b5606cf) (br 89 (k 8 18 0x2370309b21c9713c8b226416367f2329ba0a4327aa6a0a9ba464d1163f95c616a8899fc82c6e0e05d3fc6d230fe88c0cf7152128d8d5456070b03a9e4291379ea2719226b4a5e9091f26cf31524297c25aa22697aab15839094a55a9d0fe4b8f681a9c535aa42e4a9a88fa330b0ad57cad2322d0e152d5314f22b48f1e67a11f2b48e0a2cf07494d54ec8f48d138a8938e7054845b5252e632a0a468291f89c563620a8ac4488a3c1ed432ac8fa271b82ab429a5cc664284a2243a2a24f2b35e0a41515a19111063897221c65619e882d6cb98f919575154450589b5606cf) (br 87 (k 5 13 0x83c54415152765cb54485096aa8ebba4f2b418ad4e54e8fc0c286691ee568f8476aa369320eab) (k 8 18 0x1aa83c5427e2b3304257aab9429b92915889235698a6ac3c4fd4d48ca5a66a0883214a12f63248d4192a228fc5492a0b0f4dc6c53c4c9989da3e5e91e88c549d97a56a763629d162b48f2f4316168dc461eab1478d8fe1fdaa998571bc7f25c2766e42d1547c47e8a4e67ab18c87946e4247d0b23f155361247e0ad52144de2a85a8624282cde7a95a368f1aa4aa0aad22a62c45364551f27497459152f53d20aad53c0c8a88c88f83c541af118aaae163552510b88aae1e22a479158fa22958d787aae3622b1b2b511899075948f4544bc4d261199ec448f9626ba264f623152146ba568995623298a7b656257788c141cc7f2e89e89823d573f12b44d271b4248382ab491ab6a1a5646c8f9dd5721d27498a1a0d2e23c93cac9345b5606cf))))))
(br 129
(br 107 (k 6 14 0x14264adc8f4449d02cc6d90973374ba1246a2213b1550a1ed52b41375895a6796697235aa879925ba230d) (br 101 (br 94 (k 0 0 0x0) (br 130 (k 7 15 0x47d4d434d52b450d0d67aa229499434a1544c91d4ad8f9628512a6490a790898f99e58c2426f192e5694852fa390664a1e4f663150615469a2b6625992346ca3a832722e8dd0c3a99256c7d130ad5268a0e64284cad9e0ea56a12a8b3e7a0da3e91a9ecac7543c834488d06f484f69199ead4f54e21a9ed1cb6a7a86b1ac08d590a132b0a2a14993561abe8fb0f588174c998db54d4f62aa9) (br 106 (k 7 12 0x45433d3d47cb145632af05c93315294cf8684862a67c354554c3c9c93d21a7f43e2a2b51154a848d21a8791a21a3ec54ad50a4413920e8a137bea0e43195788ca2aaf22e1e04943d158cabd115091a9d) (k 8 17 0x12aa0993314dd1f156418954dd9291d3455a72918ea41cf4256622731936a861b5199ba3e254baa431950d37a68a11b43cce45ba0ca0cc4488f2759eabc29e1e0f2b122ca70995399ec92849b8eeab9884db24ab8f819e6e419fcab09b64a5ea592a588b14194255c3c9b957210c9514673f92252e1e43d3790c6413644b253d2849baad222acfe4dd1990c7d5e9d13242a1290885a6a221d4b711e42b3cb1548284eaaf2dc64a464863287a9d220ca1286a3a90a7f23c26592a712345592559428784ca450f514a7a18516ceab12f28e67dcd3f566cec9464a2a2a42a8450d469a48622af4e858d14baa227514e8516643d1ea546c346789d19f0964a1e2750b509214f51317552ad)))) (k 8 19 0x82a1eb92b4c921aab04e87b1b6228dc54856496229cb956b6c1aaa0a863390e93cae0a4b90d46d7f47d163d8ee5584153d90a131113a48aa343455392328282450f5a465b399c286ce14c8ecba1e56d541883213052331122d392654e21e6486492a998fa3223cbd88a37152b44e91e429725e95a486230d0a9245215691f8dc15b6af099285aa6295a2844791356c14ab325522a51615a47c14c54881e63250abcab4eacc27a4853d4260a86cac86d6d068f8959662dc152322c7925cc943c4794a86aad52b7)))
(br 132 (br 78 (k 7 17 0x6495a6ab2d0b2ac55897b24ab26aa593e58b2250e5f1934e449571f26a8a945457120ea9793e8343cab3890f194a1429550878a93b2a54ac927e9b0d0cf50a328794564ab44563233e1ed565abc4653d2329ea2acb2849757acc41c978a81cd9259b2e1a8798adb166d7) (br 75 (k 4 8 0x26d5f1b35cbf24656a366497e5bacc4355edb) (br 87 (k 8 17 0x1172568bafc35536494a52f54d4f448ad299c557f0b0a12468dc155a28505529051e5aa107224da26b150508f52c34bd06d529c4d55facc1168314c632172324d1e31445616a538864b14f667aac48d56b70554513251992a6aa522a6d4146794e2fe168aa0ed5ae8128da4ac54123151e6aa429925d4d44fc14d5a6852aba9ac644654b251452a46d52c167a19f0f2fc8113ea90a2a4248b24bf43d4e285622059ea511952a161a1425490a4394a489aacf4a40f68b21d92a712192a9a9ec2d5acb29aae867b2c55a9a9ec954a24a27ac98ca0a55a962a1925fa1e55b2d252161a295154a864a235f52c8dc64ab43d7adb) (k 7 15 0x82a1e4188695acf15aa764886a0b0f58b2c32cd52c64a8ac2c43d0d1f4cf27c7f6596246aac07f82b3d5a15b0520daa49c5694b333566eb30f22848aa1ac92530f65956b70999168dab4d559956d708d878cb2cc9290ab129e0a2471b49c8b4162a3248d2161abf21e2fcb152cab8a91f494cb2ce0adb)))) (k 8 17 0x132bf444b712541536315052ad7f1b121314bd2b64a24a54e869b88b98afe2b0b17358d432872548e2a4566a0a542e6212a85cc6862ce8ba7f4358e6e097d1e86b9d7633153688aa235d6a92b19e50e8e989b5158286acbc7914358f2ebf0733d88636832aa54ab116245687470f67f0912a4a11438ca962aa3a9d2914a90b3c295622a5214ad9f05868a5a7f430b3d2d068589f2c52f27f4ba1cc52315b91a961325ca32b152e86287154a65f0d08ba0c85aab638c9119591550b553a16348e428684aa46a94860acf275292430b56b2c36a0a8693a5e95a8d92f20a56a1a8cb2c4962a58a16bf19e85caec60bd2b64b371155ea16bf4150d4aea62631543666db))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, true), (115, false), (114, false), (113, false), (126, false), (102, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1.main
