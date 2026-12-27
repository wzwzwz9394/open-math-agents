import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H4.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1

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
    ClosedState 113 238 (0x210004000000000000000000000000, 0x4120504100000000000000000000000000) ∧
    ClosedState 113 238 (0x30004000000000000000000000000, 0x41207c4100000000000000000000000000) ∧
    ClosedState 113 238 (0x100000010004000000000000000000000000, 0x51207e4100000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 113
(br 86
(k 5 12 0x8fa8290afcc340d332dc2fccb8fa665bc242fe272516e4b8a15fc140d56e92a3e60a5717)
(br 149 (k 5 12 0xa33051940d1b196609255049522d46cf058abe51d5c7721d9e8f49d1f26e4ec5c529465e986bf) (br 93 (k 5 13 0xd932e265ea0646525274bd4562eb747c2128ba84b525ca52f56e3d89b65b1c81a3261abcbf) (br 58 (k 6 14 0x31ca119e32cc14d6aa52535495319ca8e28cc19e974608b44d105495319ca7aa39b46397e9e9f44153da3a34bd) (br 65 (k 7 11 0x10331ccf47d1724e678bd8f892d756d2f62f390c74965e8fa2e47d179ce3467a2e8f897a473d27b05535459cdfc609961473d2bb259cdc460996978a5286ba3067a4969a5ed542bcc72fd828d91725cbf5199747) (br 51 (br 170 (k 4 6 0xa398e7d1822847d9ccf54d22e8fa2abd) (br 177 (k 4 6 0x15d18e7d24a8fcf54d2f48da2685a2e4d63f47) (k 8 19 0x84a173d53484cd45f93d5b997052174524a8d9966090a3d29a3e91a9e97a591254d505368fa44e9a5a56d5dd9d074cead3753062dc81bb83aba8fb955f4b39ad216167a5ece4ae91a8c90942ca5a4244ed3394667a9a93d32d3982a2ba921689a2e4d63e5747d53492a3e4bf4635a433d2f6739b24e8ba3e44d1fa3e3446ccb82a8a24e8fa433d5345ac9485516737f1218fa268ba124264a2433932e0a8ca2b71))) (k 5 9 0x7d1b471137b0b0aaaa845958251cf48527aa0d34bd)))))))
(br 131
(br 99
(br 149 (k 7 19 0x17366c7d16d4b57c82dfcaf0e657a060fc575dd9b16c5ad7d3749cec9f9be5f9bc4d6b2a59338299a24cbd89c5c819033d89b2ba2f2f1292529eb028fa9c53af4b90d26aa84b52429aac5262d447e7a66a9d533984854b49dcd1f2429ea96bd998bd4cd1f4d8bd4ed7e2422da9637a4d5ea184a9625aa4c812768fa348926ca52be5fa4566ff) (br 156 (br 44 (k 6 11 0x1194ec5b5559098247e128cd145755985a5e20729465215bcf4126acd4d3f4f64e9793b55e2e90c1494866a84af47e2e3354b9da8325) (k 8 17 0x5bcf48b95e90c144f5264f56f2512697a2f3512546513a99254a55126b1f9d93b54d294cc3d92725267054d62e4cd1f97853b6ab6a6f452ae8fab33d25e90c16166719a9e8813e97a534929f4a98eecd29a9326284a6aa6af45661682a5f3d3384c3e91aa697a2de7a10b90a5298d1490c1449c9482a5f3d22e97cd4ce212eec78c62b92524e763793d51505858938ba5e4dcbf27b7923d222f23290921829171bcaea4e4a4bd1f9a9535f5054be7a2dc2bf26afcd53d15f05488f45996e47905496c62be471bcbf458bd23d5e4f6120aeafd4ca8a3f3b26624d1f92a0a9ac5d2f12f55d37a2a0a9ec2cce4b15d3364226f174bd274860a8487d334bd576620d2bd33505426aa2dc84a4e8fcbd0542e7a47d172e66a1747d5048d4f64a75)) (br 177 (k 6 12 0xae95dbeca47d3353d0bd4f65266912b4ab321425054940de4baf652a086aca5619e8b0cf6128c849cecbc93d8ca132f45caeadaaaa7b29253419292523d5fa6a0a91) (br 72 (br 191 (k 5 8 0x44aea57c542bef245e332541509242584d54167a3e8b72c59a1ab291162c95e34c557b55) (k 8 19 0x6952129a3e91a668ff9ec6490a6a4d53d8cd642163250da4668fa890bfae91a5ec248aa0a355059eadaae8d53e99922d754fd9a0b23495f154d4bcc857b5514d1f48d3353d8c93dac866c64a1b4912848a53355d4f4d51f4bdaa99c5994b2fc6b575051f4819e89a4f4d5214da4f51a253354848ca53254159a554166aa34c55354257bd30cd4f63227a79acad21b47d44a12414cd5756d2154d24eb4adaae9347d2f6abc51191a48933935495053c882a34bd57915415256bd271bcbf45925848bd4152517a6729a268fa5e9e48a8a1aea4e3797e8b27a5eabd09aaedc8c99a5867a464894264a828ba9ab3d5b44d3349ea2a9aad2bdaaea429b199a95910c8b2bd798aa0a1213cde43797f1992925849351aa82cf55d5b46a9f458b349aa2abdaae6c535255d4858c9125a519348895785c5414853d92de5193ca138d)) (k 6 14 0x19d134a194ad2bc8b234a135d1039485aacaf2848fb3d21452b342bb454cd274f6521e49b90a6abd)))))
(br 129
(br 154 (k 7 18 0x21271214c10e2b48cd2754d21632534cd2165284b1a912ba47eda84a32b0ce415dbaae49190a724865253d178f97552c48cf52f84d1c0a71aea6a39269dcde525ca4eb08cd52d212e6624ed658c858aaccb8f93997c3cac8d651a5ea5897276425d54b4be12424bd5355ec90c351e528fa4f2b) (k 8 17 0x5656928729545094649c9215761e9592147d0f2bb294252b97d1494b34849562ae3e95a4e2b23fd7c424b55aca75b926619d454d2f9c99cae95316eaccbe72ce9aa914ae533d066d553928b0f4acc994a628cd34266aeca5aa8f8576aab6ca52b4cd1fa286e4b190a3f299e9299c853cb54a51f4ae8a9ecbe620afad35d2722e96ebd9eaab293561347232a5919a2a9a9ea56989294f5334bd2b84cec94a1256a32465291463f94e234bd5799c47e73553342dd7a3699a46884a52bd2355e7514b9b99a8fa5e6ca729093798ab68b17))
(br 94
(br 138 (br 135 (k 6 15 0x98c849793c5756957e42576638f25e771293647790d5497a6e4be638525e9dded7159c2dcc9bca5230e6ea3a76979374bf0b5325f2b18db4a523566335) (k 8 16 0x505594f53b4dd2747d354845766ea2a6a534246d2cc8f335b0921534d9167349b3695649ac267a2e559364dcb52c4ab2794a6624d51f0799ad848f89190a273d0f294cc4964d46ca53311e9615353d2cd1c4dea6b8ace8ba4225e99acf3d5352947ca0c5d2148848a84a3ced67282a2c5cb36315d94853a54a5215b25d56153490de445d89676eea69624d90b2915d45a6661a82b8ace8b8f26929a42b65222f2b89b29159c48d74b35504265287a38bf2bd8629cb3b7cc38b8c3186bf9d8af21d1730ccb97cac4a5699aab221682ae94138b1212a3c974590ab2ca1415e451544d489564992a429c6aa4cc999671715edf988a0a159d575891415194a559c6f20614e8da3c9025d124714ce7a2ab334a5214d55d1bd2b1725fb7e9ac9)) (br 132 (k 7 12 0x2ea9cca494b236d1334bd2b4e62e4e6537909994b398ba57611539d86a682ad5d539898ceacabece448a8e9cdd6528fcf45c5592cb22bcac2d5252b8887a5243e5664db494ae264a1f9d244b24ad5b15bbaca7521849145cc943d71c88496345d4be7b35) (br 144 (k 8 19 0xd967425e94ef6f237b79e0972ae894de73a2e6da4be633918dbc989989799cabb470854e6f2ceada98cac1e429bc99d5b5319c9730f0b311a53b72d6ab2716c90258ab4589926c8a0b24754acba1925a5237524b622538147d690eab9364e23255a51cc9342a396e64ca6733d15a25664ca5413fcb759e7b4d0b1554a998658a370f94ab227aa6a1f475c931262852663da5f4d648a0db4adadba92e6733531a9ea8a555715955d504aeacb315353d6c892c4897d5541675a95955d535354c6b2b4824d54750e30f4ac3cde42bcdf30ccb388aa8a72226ef2912c652d5) (k 8 14 0x2ab1749d2b24ead43c2ab1758cea9faba1be61a9f534bd5d87a572925ea5979656ea674af564aaa2ea0afb755b6533913b959923aaea9c8d93255a30f756748dce545236a2d7447e72a39933f4ae533d12b94864aaaa3a57299ed3495a1e2892b43d99624d2536b2555470df32e2658c3c87cfd17186539bf2b94b542e53d4ad47b4b323cab223edf1f5176490f46d272daaaa62bf2c498aab5928e9ca1ed490fcea63751b1878ea489924ceab910c98da4eaacf65335))))
(br 89
(br 100
(k 8 19 0x912d4bab1a90929d6b3a8d1394aae2a0df440ab442d2a283254a50bd6af6c292b42eceb890b9f89128caf366433d11a268da5692590d94858af908cb4eca3aa3171465fa7b2992d7454c69624c3ae8ab568b5244ad9ed5416a592055d92a7298a434d26685a2620424ea6b2a564a2729da965967f254cd0bae8c3959512b456ce62e2be6242e430518646a163fca3a768592661abc61afea695838a24812d4950fe5a9220e2af51a34ce9b62f1516a368b526830a44812d4a5a6861aa697244fb35)
(br 86
(k 7 12 0x5153d28acca9a9e9644868a9eb642172132e8a9ea773927665a271928a9ec24a0a768b846a76595067245cc32ac92276a0a271245e3228293294b7535474edb284c9465a764eccb2c840ae295de5692cb216751305)
(br 72
(k 8 16 0x4842129fe15ad574a6cae524e632071baa9a9ca96cb2bc9cc7e433d13f5b93d498b8aba46de509465fe5353d254a3d765266571a089330e5627341536423355d1f451a362f2529a94a8227a89a832549ee2aaa8e32caf47e421468d5549d8ba571524a9c8b7294816c89f902d945eca364495396f90e5b8e27f9b481498952055e5a4892be430533a92919a683e99aa6c6569426e2c69616754d496560c392a9b294268e2c23892b6d4649d9968fb347d5367335)
(br 149
(k 8 17 0x23e2bccb47dfe8d276d514e57a94b105d45c3ca355e870d92d51e4594e52d3723c45b555e9314e5fb0c2bcd98babea98c128caf47dfe11aff1dcaf2fcd52c67604946abcb54984996a44abcbf37d865911721daa15e53a4c87a0893589861311f3fd1a5898623caf4997130495438ff15e933544a982872c4c32c884588af4384e96a8f22ca72bd26618af29ca32c8bc3fd1a6a8af438af499863fcc311a52986af16261b7cbf258f423f4154d4a6a95e588b51092d517349aaaf29d2647caf45d0e24c479be9d2c4a72fd8667)
(br 170 (k 5 10 0x32c6919a952d498a1294a26274cd8b93d9f95d33525536424266a33430e6a529f54d4f67267) (br 177 (k 6 12 0x5bc959d276cd27f055353d141908c7afe9fabe93a98b8d1d0561a7651caea0a12d532e4a31de8e6d2ba829f46ca768fa0acd2762e67) (br 51 (br 184 (k 5 9 0x40d74829f485b354d4f44d64a84a161f4cd8ba26186cb2be42495212429fcf63f47) (br 191 (k 6 13 0x12942d3b2aea69524aa6a2b996b4a9e144eea685d9ca38deaf986859575d0b1a38de8595721216618b9275263baae9d9152763f17) (br 198 (k 6 13 0x49492a0b1714a618fa58c84a8a3f351255053342531455458bb0aae931282a8c25694e66a255452ae4347) (br 205 (k 7 15 0x10514a408fa5e47a268bb5d20a9d10960d3b52e6a8994fa98bf2be433d1266195628b295a5099a8955162f6d26a82a42cd1295a66b4d061c96ba2eacea528facb25465859aa8a233355159a45c9da66a5cd545b692144e9a42e7b39) (k 8 15 0x61466c5c94a4a66a7a952535d19b210b194a133517260ac22e47728cda54c611dca33e8ac9747d4ee7a4152166a9a592a6c7ace8b933496ba909099a8f4a285d2aca5206ba23e65cd461a6a85d7430db265c14fa54d3b23eab42cc32c59a22699a63054a519515214d69a704a999b85575674867b3920a4a5099a860d749d20b7d3362e2755d334952ae42574b6afaaec95210fa588b166cd54d4f673c50b221753274cd63d674a8cd537324a6bac295d274cd8b89d534cd90830e4b5d3356d5154d4f673b7058a8261cd50bb6aba66a0a4867a4944a66a82a2b6d27424d0b4a95660d745a54b9ab0a495134a55faeace30d0b9f91f366433d23e65b368fa9))))) (k 6 14 0x125594af424cd5153d534a0a0b3f24a89a128fa33671734ee4a8cd74a0a4a1e53f82c8446a8ab2aba668cd82c5c3e929ae8b166a9b35))))))))
(br 139
(k 8 15 0x12f23c334a12b51e2d9dc9791e3a8a32e4930ea49a84ee97047b34874b9264e95a8126a4989d40a9c1b29dce6ba286aa494d545535126bfeb58d4886d64836672aa9935dbe848cec48b659a4553520a6cb253a2332524ca11273b3655ab7045a8eba9083ba8e6a0ad3b942a322845a8c9e5745192ead2c83ba8cc62125693a57c6f45a8cda13a46b24752452a40936df1864ad394a8c326e37a8c35ae6234b75188d42c8f4992295ae81272b26d394aa36da08da388d9ca56954d56dbe846a57736bd871bc974588d12f46b0c484955150546a4d0220a634d4a3146339269519248a053a11643a5d3730c43a4c294eea3212d51370552c928468f625a8b2121d26619aa82a055aaf)
(br 144
(br 74 (k 7 18 0x2726fcd4ff42d45415251f4b296b37e8a6aa2a4152f92b3a8d0a72dd962fdb208d6c8b28c8a2409723108d9294e61094551349157d743266a82929464d96aa74325b28c94f13aa71f6522d347554c99a8bf2be173d14a21ecb5b956cd) (br 59 (k 6 11 0x16ea725c85b7cc32b4a52ad1f15a3788a6f94e2353d2245d2b586af14616c6f5b8af47d562ad861bc872bc4bb0cab47e8e43c972ad1f9791f186a994652abe168b) (br 54 (k 6 10 0x51cad192811566f89707f2faacb745a4c4d92e4e95a1bd465c891324ad40b2c21e3a95a8b5b9be2b57e61b641268b4cd566f9971f) (br 49 (k 6 13 0x56d371c5863086130d81929beaf24c52b651f06f37c9d30d5ecb1722344897d2511a712e55e27ed1a56af37d261e481294b92dcdf30ca32fdb228e339bc26f365b1bf0f6585fd0d634ce3e8b) (br 44 (k 7 15 0x2ba9e8faa72b4ab0ad618a7494df49abc4687f29cb737d2610e37912b126cad2e49729c568bab7658b71be5fa16ad16ea76c8589734d14d675915b519a2a2a92a353d10b49946ad5794742d2f58c934ce3e8b) (br 39 (k 5 9 0x2b4a518649abc568c36c8df25cb7498972fd5e0f35f1bc9743c6765a3e8b) (br 34 (k 5 8 0x9ab0c56a2c5689119cad459fecb10f19c752b516d909faae86b1a671f) (k 8 17 0xd932caf1254669a274af9e99a6ca3f3f1966c89fb0d5e8fdec578cb5cd1f9fd9c6197e25ec324d5e52cac5683cb0e87a9c9721eab1be4bb0c9f8feb7498a72fc4eb0db22c4a514e95a3425a7285db446a455d1d53d08f878ea5d1128cab55e1624d9465794e912b4498f6379866765887aef432b54742d2f58c85a4d338fa2c44d966c913b2935b9a3e24cd932c61abea62447543cad262c9d194d33487a8f53c7889b2caf47ef6294afb38a59590f1d4ad14e559865ba4c61b6430d6d8788d48aba3aa7a2e95aaf21e2d8decb1474be8649a671f4589c466a6338ea5699219c752b498b267e274bf2b4a595881294855542945da692f30cab0f51a296ba2e53b0f12661cac66a7a75232ad458c45690230c816c92f2dd0f1bc813fd9615a9aa5285b0c3310f25a7a4895a8b578458e66fd0d634ce3e3b))))))))
(br 159 (k 6 14 0x61d1c51d8649cec89a872f1597fa0aafa762fcaf978d52c49ea8e4a5475461e64a735319ab695347e1e48993a321e32ce6155a99aab2d749d49dcc94a3f4328e4bd93339aa1695) (br 149 (k 8 15 0x12f51c51ee251eba2c4b52fc9eabe6ac3171a3a5e32d9d5ceba9aa3e8715d4d55e6594e9317e32dfe9d88f90a6cafe5e21c6f11aa9a8d5e0d25889a4246f22cb54693aaf0af4689a3ea9d26950afa38de3da7620b5917f474d58608e358de87abccb29d2611acb08d49a8651abc5796264afccd4a9643d91ea997e6fa8e2fd0f438479bcbf43d8649824e122364aaf26c11a9357a8ccb4cc7fb7d2a631fe2550e4d86f23cd921d8649887659b418ca322d5e538ff22dbe1bc3366c23dcd86770a70875092253a2d7e4d92629cad658935789124c9d2b58681) (k 7 16 0xcecf525574cd19a274af426aa911539292297a2a4f553354b194834c55094c52f4a51fb49725a458ca51f334eb47023cd2488b325425552eaacca5194beba1ed652c6da2a6a5c95194bd9b390b752d4652d2616e4d956934ec8a8a74eabea65b4108d29d336ca52d676a96297c3c1b67a1b6ba268fa2153ac9)))))))))
(br 137
(br 129
(k 7 14 0x49d1f43d5f11eab937afa7e87adc639963553d263055bd1c5d96a528832ed561fd470b9a4ab22ecad9ea7294ccc98a52b51bd2c7a31467a6aa5b095ba3e87cbc27e94cb56e2b45953396a62b7978b751d8e2ccbb29cad609296697331d4fab85ccadaa8ad4e4a1aea8eb7415ab17)
(br 135 (k 6 13 0x29cbf21c932ec125576828aa9aab24a94a2ab71252755d4568347459025749536531526472105ba474f1952b94a622dccb1535b8d555d3d7316ea3a5ebf1272b8aa12bd) (br 130 (k 8 18 0x2fc9329c5b9972709ba4e53d4d2637906df0916a9be21643cbc37b7cab15658b544d8b19e8bab750826dbe609ab0b21687137232acb71aa5596e5caec55a0c5ba465a24b3f13cbf9fc49d839ead69ba46df2dc9e96e8f15348dbe4796e6511e278fe4dcb720dbe9b4989badd2f48c97d1c6712f46972bb65b1c458d924c49a556e284934088b2554e16ca71a42732d605496f94e5b98292a4c92b656611adf29c29cb74d8b7354c1448a756a04224ad4092e5b9b5764b4931be4e4cab1a8e4890773046a4dbe979aa6096e9b25e6a96e60d3d8f1722e9f860d1d5345c65a2f2f6397f2b) (br 133 (k 8 17 0x1465db7c6f97e119569065db7e5a8fa9c25b2750c51cbd3f2157e8f92712f4b90f2d12e5094a51a4ebf24e93272a69064255aa713d43aedbe17e53976df4be2a14e5db7d1f26cab6aaf4485be5f8df4be2a951274fc8f3057e8facc504bb96a2a2ba84cfc9fa4e8f26684cbc84c7daa109484ea33919485225dcf490a634d14e4d9724c452ab242d54ea3389b29d772d2ae93c55be27a96ce42965a7560b1c106bd0a4aa6df40aecb30a512c672edbe429aa60b1c6aa725195aa79699b17) (br 139 (k 5 9 0x2edbe3058e538bb4e555b283fce460a5f8564555948a731d7f2363e4be672d) (br 89 (k 2 3 0xb754d47) (br 94 (br 138 (k 3 6 0x575514b5414f547) (k 6 19 0xa48ad32cbf1392b56e5fdec8b31d3f324ac98f2b9ecbc9318eab063cf65f532da37e7a2733daea572918e9fa574718e5bc8cd5)) (k 5 10 0x2fca724c26f294fd6e5589c8abc2a4aa4cb4558bb5ba573d97849ade8e2355d4b646c7))))))))
(br 146
(br 135
(br 139 (k 7 13 0x16e5d98c3320d6b24d535cc13641ab46f579fe1a54123d6e2b48161d3c2044855e951dd1a464d9568b72ecc366a9c51a0a2b65e668794152f335022bca32ecdf30cc6182bb33cc336973365494152f4589323ca73642735d46d1a97a0aaf4acac368a12151a3e95a668931b48d1f46cab4cd3b88ce057354c933646d15e539be50a347d3352b37) (k 8 19 0x91986a31e5052fc2bd4943cbc9796d5367e26ea63fcc34be562b55d0c32dccfa0d34526835315aa6abb471965fa572f4d5160ba56abc42d24a699a3e97256b6461946cb47c7615acb5cd65524cd3651f2294928697986d932ca0c7c9e41455cbd350cf2de825368e4ae5e9aa2d1f2c837b02af52493364cb15ea49b2499962b56e8b47cc62e4a0aa62fcad97a8e61b649316e4697656946cb47cda3fc2bdff5351c57aca6ca932f4d450d9ea994da394d9a8bf4ac51b2e5e8b3bc845f56d3359ec19537f94b2a28a9b36733646828c1aa75d3365e5dcd554c4a55e499b265893364cb368659b25d1e8499b2659b49b5d196526a6228d26aa5e7d03bb3d232b8a32dccb29cd246494d24d9a98d997b366a54d1b25e9aaa65d3547d28e97a3497b349adb64295))
(br 132 (k 8 18 0x27b4737d4f1863dafca3cbc0daff4bd230a521c93578c91ed7e53caebaa486d9f853b2cab2fcfa324499932b9e826dfe5754797abca746a551f276354dfa389ad1d3bb397e4ad4f32d43644a3a869d907675d4bf7f8bf2872b97828e8db3a54a7a56a3c1465a9296cbe462fd2f4f5294fe3ec717e6f89d93b5268e99aa2b2a6b0511b7511a791656f8c95b96a5688f2b51b3d11a9e90648992950a3cdc97a9a924b5495153d5452995a8c4ad33bb92db2afdfe1825a94624d2eff12eaf15ab74dc55b12618fa56afe364a63eb3) (br 138 (k 6 13 0x97abd1f29a53547469aa2ab190cb2fe6e99aed4712151996c9a9acc5b48d11a98adb8990a55291925d52a4a44dd676716783518a2a355d90c5ca392225a912ee322ecb75ca52c7) (br 139 (br 130 (br 149 (k 5 11 0x46d57304af12d354c1679665d9fe63d6c5ca9264d1cd9) (k 8 19 0xa8acaaf2dcc331c56992b28c9244ad2ecb731eb69b0ee4d9475569e524b9364bbad95aa7091326e632437cff4994a5394647dccee2dc8f11f73448b0aeea5d25894e4c956896d6d36544d90ff5d9066495b5bd185bd1c4493656d6f162355d122890a72c906bb8c91698f7327264ab4ada6efe1fe64dcca3ab6771fe5791e89292c4a7264ab4ada6ece5955128eb2cb4692caaf16ed9a7accb9b029d9b2366b6a39794e45b92ed936836ae6bca735d26f7a3675a0ee44a9ed94ecfa2e4bb17347244b2ce5ad46921505395e5652373a29f392e4d93242cdb720592b1d6d47969395e4d9668814b5393255b37)) (k 7 14 0xc914e7d6356d23451ee6d7b36418c95e5454666e91864a9351515274ad9c2527795a9e4b66e1a4af2a2a3a6f674a56653cb34df222b4a8a527711a95baa8c4b56d4fd4157555232ad0b353d5b49b288dd745d9936d13b59ab6b629eb34dd5d2b68e3254935464ab63f210465295b8e251acd1f488a731e5612e52946b331d764655acd)) (br 140 (k 7 15 0x14e52a446fab454d359ba5e9faec90849a537759456d6e51d4c8d489355c52149f1a4a6aa54ca9a936556890a6a94cdd3f5dacc29a9dc84cd4beb694cac2b73f2cb2d58c5bdfd224a6aa0abd4d4d9ea533f4bd235d89797f5b4b52995b1c95aaa256cd5f48dad9455fd5594aca484348de3d99e40a44755fe7a95) (k 8 19 0x6694135566334c94ad2428aa3a8289c48f22cc95649732113d5f69294cd4a389fa544b68e9fa2d9e4eca497347638df1719c97264cfc6c9964e677352764e4b93259f2b13b594892e4cf192adc699aa69b321256c6a424ad1a950cd5f4a3aa32d4f6722dd72c79382be4267aaea598f2b97852913491e4c915ea883ba7b3f54692484f248563575332bd512a349bc8cb294a32acb75c96554c6964acc9595d236425266a9512a528909e6f2c4849d265095e3d936cb2dd72c77f93928e9b94e7fcac958cea7b374ae72c4a9e4ae9223cb75cb1e470514737d3f16d4acde4258d472fd272bc4d68e5b986df5984aa8245b3e5651d514a45b95644b123c992325474ad2b210a3ca4b94ad2b35167a49492e642a989a97e83a397366c5b20cbf958bf25c8f32cb7648972ac49a5a57a3e65a244912ec956acdff1b))))))
(br 143 (br 135 (k 6 11 0x1034244a69237d7358d43909234ee5681d14cd14f37cae3496212a90962a70a7559634f6aa833517a959ab15) (br 133 (k 8 13 0x5f56d2b49ca52bd1496095a6a856c25315e8df50cc13558e42531272b8a8e5db04ad356064e54129ea3a831b24ea38fa465494a54ec3b54b999249b7e433d3349e890abcbf50d572068b94190cbd5a29c4695b0917abea8f176a9494fcba987a19262b34351c9357a7f210ad2ed0649c5dbe45c9cb1d8345141a1a0690a2e336ae18e90a3d4118f179794916667c5c5399a97a2e84c0c5c5499cace3ab1d8231ca4c846798ec9ae62c6062c5671711743a962f56297c25aa2fc28f5552e8649c842fd7b3f28ea48a15d98352672c70794848741ae649c5dbe4856737e372d) (br 129 (k 7 15 0x1168ba125ab3c9b13aaf2ec41aac33cde12eaf458b10bb556d6a1bfc570bb2c6467b135b5b0ecf53858cb5554f61219f234be66cb1395854328e40cbc418b23a85295a8eb1968a733d9a24cab33c84abca79eb0491acaa388496aaf97858ce52f8bab497a428c8468b13dabc9b12e4798e7f95ab31554d642bb11e6092d58b3e2e19f173e8ff33e6625a5e8fa56ac54b4bc9555612d5) (k 8 18 0xb35c52b4844865a4867a9a9f46095a25487485aaa1a9c9096616656c854e50d2f3058f6b0c7304b396a569a91b90ccc334c7968355672d46d2f95aaaa2898ace6a2cd234ad55516521ab6b46d2f90d044d6366096663ad42c65a4e99a4b535484419235da57192465db65aa242a5962d556c5c4e95a52c42962a49615b5496f89765af44fee61aa24af56d215394bcc1a392e8ca34284c92c57a9f8b18b8b12fd66ada2859a2f995c4bd1ab490df8ba8e4adfe32e4767292a1dd45fc6fb3c8d63a2e1844b2356612c4e692c89848d5eac4919fea485e8da8d8b99f4b0c722cb3b8b0a3547b215916157a3fccf659e4bf0b8af5ad566924ce2f2f9698514795a54c2accbd0ad2ad1b9d99e1453ba38ad7fa5f494fe7b090d532d8e2372b4a89dcad7a598952c4a0a9658b552f8b852cb18ba42d524690a6acb46dff15)))) (br 140 (br 129 (k 8 15 0x53a1e95b3cb32acbb09e99ab5424a755dfe30e1e8bab44dd279096226e6cc5d2351a7a9ace49c94d4e54e4f46188153d344ce47399b884bfd332aa999772911e84cee864f4539174d4e4ad59adc9c95a5da565359aaa92a2872956d3313b659a8cf9eb04639fe42496a7a9a90f3feb649cc7a492b4f478bb66c5dd8d3943c4b5358ba6663a0e6e16f172acc722eff4d8b72bcc749c568bb8bbfd6648cc3365294ce56d5094b0e1e9398e4e52b4a50f49d9e25299cdc9cb3c9c95aa2c9e461dcc704090b4da2a6a96a7a56a9c9ba5691c25fecb) (br 135 (k 7 11 0x2fd674bc32d2b29e9a25e8b0b71de9b3b8a89ca7f0b1873ba2865c542e69a4eb65659ac84cd0cd24cd94a45d485c6abab0d966a1752e8da3eb1b352162a27515574cd90a544ec40ab456df49cd768a6684ed966b17) (k 8 18 0x33d5322b2f4cca2acaae897a755d9a8a72965895a60a5f5b25f3396c5c9ca5659c6c9985db1e2b2314d53896a46ad6f866cdd214ec32cdfbaac21f4b5a6b1a9124e9fd546fa125a8b5b2ab454d49484b2dc66e4f5299faed664b424f4d46eb696ace5602e93a3e99a42ac26ad8e6a90a0cbeafe66ac242a44a29ab2b4a8df32c53589585156f90a2d56e911be91a5e6a96ebb0df4beb637d2f94a5b2b63856e6e95b7d572aad5334ab9aab0cd42c2bfa6ed537d57b2cb62eff08f2fccf3fcee2fccf3fd2e17f4920cff438b3a9e3bb7ccf3fd4e2729fcf4cd4a833d0cbf4dd2f1aabb1be916382466ead28cc10ad6aa3660bfcc7598ad091ad98e4e4c79b93959cb4cd1214fd29a79be556b69bd162f0b))) (k 7 13 0x12329d3714e99b1c26f216794e48d8f050c782c9c4b60a90a8294a4eff37c22d9e9385e9f54f37dff1b26a82853af48b27ac733cff0ff30e7a6acbe5210eb3bfd574dcdf33e3696c246f8af23c8b31e5e678a3a5ec729d2708dd1d274bd16cf82c545690937c4551a58a9d2a1dd2724694abe9a902a7458c353c94a6a67986a781891b7c9aa8691a2a4991561a9d7b0f)))))))
  · exact (br 129
(br 130
(br 90 (k 7 14 0x8f2b428cbb9c91e56a3697c5c4e490dc53ea397751e564195a4e521475135253113f8ad0e5e1f51d2b44ea3a56dac98a5f334263e226ad9ecbb26d1b8badca39178d889c5c975182cc752b0f4835b88dc5d5709d20c8f285022cadc9756b3c28479204835b8b725d5a47abc4bd394de364bd314e5375b9394bcb79274d2351d25e7b27284c5532c7) (br 108 (k 6 13 0x29427d6652c5c4c92b37a8e9f85da66d627aa4cbe668492b20cb1a42bb14351e7a8aa428ec249ea93338f98b58d138badc84a2e20c9f475324e8baa7c7552897c7d7612f1f59b1c2650945d6ed7) (k 8 17 0x419aa6595a8d91f172422752184899ab6a49069b58d138badc1e49d243335b9168bcbc4ca128bb5c0b79bb66bbce62e2128a96f179fade16f173f84e676bba27174f91e1174e93345e2a26e42b723e5e48451e270922d2f2ee89c5d9e4849922a8ea43092422ed3b9cc5daea315197a364dd1729e89a6f2f2a2cb46e2a09b8fd778b93daea66a7a748da2a6d9c899a6a4de5e98a168ea37393c8ba93a3ccc446d394e91a46edb372ba8da9b1990899a6a8ece451d399ba3e8ec6c27cbb5867a8ea3690a729a8a5106b19bb2e12c72424bd3731d9656890a8e9bb54a32b4a3a6ecb4e52f9986bc85154593946ccb23699a433727e99a2a8ec7c1b4c742e3e9ba72a3cf612af)))
(br 140
(k 8 16 0x41956c127460a371514360cf44fd2750c7b60c7490a2a256cf35d82484bd4ac8ea5636b0515579768b182a2a2aa68c121581484fa4ea3a24e9fb04839ec4e97660d5c2dc6f274bb2ad82ff456ba534a2a2b5d4772a275153551dc392b474839ff2128e4adfe275aea313b4fd2b7f9aebbb5a64ae89097b556a8418f62bd76c19e9214f451e6b5d4e85b4dcbaa0ea1a768a2aed731c6dabebbaa71f2a7378a943514cb8eccc9e9675d4475469d1463c996bba285db2d070bb9e97a4f6caaab564228e6baaa55d4349ebac68d7556eb3d16289a7b1d60c5c1fe57ac73546c2dc999aa7c1ed278da0cbbae89f2ed2b4e9453fcaead2baa8a4d531c6a7ca2d8c41ed2608bb555c4a298290caca2aee9a13a5d90695add1b3062a14d93b053f14d60c7d175ac15baaced292f2b0cd527b493551d4baea8b0728a2e549aed0e3ab5)
(br 155
(br 90 (k 7 15 0x41d2b2aab6c8531155ae92b4ece4978852653e2c89f3a8a1a369727c8dadd1f2bc90a139b5691b4c5294854f47d09a392144d1faa91b44e57351132bd1b47e6b4d16e5796111a852654d4f89f484c1b88c14bd4d27eaa2756d5367208397ade5715) (br 85 (k 6 15 0x4bd4d0fe0f283214ad50e124e5090ff99a132b51adc5ba745bc7c56a5c1472f146cb7fa7c9ca42a2a4f0710920d2b5b9fec112197a0e455274850799a12af) (br 70 (k 4 9 0x6f27531424990aba0f099ea9a98a8a35e2a97) (k 8 19 0x639e46d162b687f3fd4656c24850aeadab72e89a2dcdaa687f2155ad90d731e129d0a2ce51b41e1299abc6d87d13e99425175b9ae5984fa726bc5565515350d74e62a9a9b43ea136d2424ed0b32e133d5349ea9a42a6aad5189f35d3a27315594aecd4aea136d29e8f9398b87583cf54d2749ea9aad609274849d0db3d93a50966ab93e5189f5b93965ac227e0f3d5344193e6bc544254f4f94f47e8eaa87d3a9af35638a2a43094cd5e97))))
(br 90
(br 175 (k 6 12 0x46d1315b53d439ca52a4c755d12f585438ed548eaaa94a929cd348fab623a9cd0eaaa789fab6b795a27152aaa4a4f45) (br 180 (k 7 12 0x2dab7a7e7fc4c9cd0d2b5244858d5691341d21a691350ebb552b6a7a2695a9223f4d31c44e7651e428f9899f96147d4d94c1c6396d2e54944d2bb7979584b93ecbeab1d23a47539aad14a798e2651b8f9ff15) (br 185 (k 6 12 0x46d290b94c591584fa526de41e871d0b6ab64244d434a557ae9314a45ca92a5d0d6b2432f3465cd863b55262a193941d29486aa5563b4d24285a368ea4f4523e639391fe63d0eaa4fd2f3fe2715) (br 195 (k 6 13 0x9792e60a371f44d2b1439caba4aec25356157662a491f52c6c89520d2b90cbc4851597a3f6b173613028a92b90d3442521b69218992152eb64ac1eaa938aecc549556fb1d) (br 190 (k 6 11 0x11f257155145160ea1c7447ace273134c68eab897a7913425157f898a8b476391d8f898c754d5160f4b) (br 200 (k 6 15 0x1472c2a4c749092184a528f8ad264c15bd17674ae94753cab90a97436245bd635760e8fdac90cbc83abb618ed5458e426cb1aba92f4a51b2bb1da5d348f88fc76aaa797641a2715) (br 205 (k 7 17 0x89a576d1318da178d26b5d47c486ba94a56256c14e489a5e8fab494d766b551074bc8f98e89a0f559ad34655134ed214d56f83a56a1a3e978d957662a48a3ac6a6a9698a8a9dc1d43287172c64595f2f2131faac748f91faaab6898b795c5527) (k 8 16 0x47d134251545d1d5149890789a3e2da4ac1d4d50e3a2434347e2aa2a5c2dc9759e9aae91a56a8a32eb3cbe3a5b489ab48992b1d5160eab24295898a2695db49ca8e95a75bd9a898a5289cd6ba4ad0bc694341caaa62a1a5735a6a3e16ba7a8e979098fdb48fa265cac22e663992c2a7ab6aa8b956e62a4e0d2b8e8a196eabb3cff4bc9c8b28ec7c5bcae2b4b1132560e94a562b63e84858e27071734327f2f8e9432731f4ae2a4768a41d0942c83ade9fa9e7fc4d294ad1f11fd491f5097241eaa4ad5bb093920f5d98c7455e3e63c5697af20eaa8a3cc52f5249093f89adaad91320d1797a9b558e8a5a7e99c7c8fcae2ba5))))))))
(k 6 11 0x25d5711399a12b74fd2f090db63b073fcb3a565b9674acb77f92b979314bd452da4c97b1d83a8ca791d8388fc1d2b84916af04ae1299c7d6e2ddfed9)))))
(br 108
(br 130
(br 156 (k 8 16 0xb334a2a92344e2a9911b4947a30a944ff524dd0748ec2b51414cb522c8e240892a5e91d84713e891d85495a91350d74236a52fcb51a6c23882d5a10d502308e325ae847a94a1a49b492b0aaae342acaf3892b5091b4d52f48d2bb0841c4d4325f2b26e91d76929d05dc4e5e13f179991795a2a579174fd632be4a4bcb32bc2652f258393f4ccaf2ec83d66473d13fd48b19173d5955d38865595815c55d5085595e710a39ea853ace96a2744d8f699196921ed5d5241f4f69992c744de368ea4283a2aaaa7b4d) (br 141 (k 7 16 0x1414844f8af2d52a5297f1dd15525891c5424dc4c9ab410e3214551a254a51768aa92a128e95a34bb6d28290e741b4b5b08b5a0895c96b2a892b90a2a7d1692368e41a2a25ebcc548fd2e5613f1f2bcb731d2f5dd34a4aa251c8fa7ebba69253edf44dd179593e41883526969d107a6a9690ad2132cea9a92e0569a4aa31d) (k 8 17 0xb71475064aa1a0e85a56a309d8f92f83a46af23a4693ac7286282a69b48d8fa46bb0b8aab4d2753d4763e9585dadc9789a2e534a6c953d83ccc9e93d8fa0e89a465366a50d4d8e899c1d37175b6aab1f90d444763e95a268392555446e349d13e6ba3b074ac97a76a1c2d2390d2ca6a86519aa83a4a474978b583db42d533a6a5e2d4fa8ba572590cfc2ed7e639ae5789ba6aa0a569985aabd7597a871f48c9faeb135b89ea57170b797c4d460c34755e14aaf5bc7c8fa6ec744d0b45d964aca0a2e9f6ac542ee2e2831f4dd2b4d52148d1713d99a5691d0d75247615b82ee7a8ec7cd74dc8eccd2b2ba525792d63b231470b9289f2dabeaba4eabc4fc5c4eaddaa0bb9ea3a3ec7d1342c284a58fa2685b1c5da568ec5d9709)))
(br 145
(k 8 17 0x9bc845dd05294c490cfd334e483a928da4e9885dd0c6bc1d294c4a0ce6ba4e6fa2ad7a35d2b4ed14295066b8d72ec5aaab394ceba2ecaf16b094fd3346caab5a28a839527e99d4d5a5ec945ad2524e35cbf9f927d2c5e725ad434e6429995e0972fca18bce63e7f899ab4a149d474e60f3d1399384fe6ead275278489ba57097fa3e8dcd4929fe2b665d0c4d5845ac95715548fa36a1a344c93640942196af4692536cf4bd5d85d8b33d2f67255cbd4dd172de56142b701dcfa49e7a46a5cbb31d4a5f88d5796ec16bc54979825e686614b59c85b98e2574960997432966dc9612515395454949636988af31d3946d278389fa966397b39456271d)
(br 95
(br 170
(k 7 14 0x12128d5a5ec952f27e5db553511a2269bcbd2529a9e91ac12de3f1551489a8690c7492925354b78fa570915e2bca3a58bd63a7e496122428da289917aa38ac2c4f5358fa168988d2f68a304bb2be2aff)
(br 155
(k 7 11 0x57aacdb26a46949485258ea8a4d54d4ad1d4e62b1b11d355159c9158d92b4553946cd5aba5f13056a4f1b4e64a234bda29394acd78ac2c4e53f5192e4bd393058e28b39474a2a72a0c5637172ae35e2a57a4eff)
(br 165
(k 6 12 0x1253551d1826a96f1523aa292753c5ba831f4ed2f8ac6c30cb725e7e2b4a3304b76b851a4d8e24a43d1d5f2acc30bd92d4d1b93c4c25cc735d4f15a6bc9d2f9294749e8a8ac2c8fa2647d4344e2aff)
(br 180 (k 5 11 0x11513955d3b50e2aa2c6c8da2a8ec4d0b22aff23e89a7abc8ad4f53f5369341) (br 185 (k 6 11 0x2bcc722f57545451832f51592aae97c9c93a9b3f1158fa7e93a2f1b17b5ad1b8b92585ce449d1b42d399291350c9cc962a24f1346d09575159a9134bd1713f15287099ea8b41) (br 190 (k 7 15 0x1358ac7d3f49c24f535d963bda862c6abce6d6ad863c95318dc5c1ae63ce64aaea4e94a129fa8a8ac2c4a6aea8a7e8aa3a8dc4cff23644d1f46d3f92a7aaea9a7f92785a8a2ed7127a8fa7c92a3ed78a93d8492544e7341) (br 195 (k 7 15 0x24a97a9a8ec9d5155c84d153f23a6aa8aa6c6c1bf1e236bb27cd7ac92b27db625d6e7fc542daceabb254754d4556a50ce447d1b4e50b27e90db59d272bd5364a84aba534bd5762a44d1713f154267a1395ec95315768b41) (br 200 (k 6 12 0x4f64b274a5315454d4753f0515697a8e9aaa6c6c9ea52a68b2b893d4f9068ec541cd0b29b2792a12ae91324f17287099e850aec9f4962b41) (br 205 (k 6 13 0x25e3fd8d6f2bcc714d8aa767fd5d5151492a9b2726289a4b1b11d4d54d4556a45d0b50ce489a1255d274e64aae8bcc867a2273d2f55d4e62a235315768a42e9b41) (br 210 (k 6 12 0x35489a3725514a2c244967a8ea52a6a8b1524a8ea7a8a91532ce449d574853992a12b2aba9e94d4f62a2f5254c68b41) (k 8 18 0xc6a3b15424a6c6c2dcd58a91742e722656b30d178d94328b1b84a8484a4e45d2747d138eaba2351d8aa6a4768a23e9cc551da69feb511b42d392429cdb59d2f54d92a12ae9094c525a289ca4f134255d9a92145ca1c267a27a8fa7d7123e92aec5ba4ad74e62b4118d4762a849458d85bc55454fd3922f1b23709509254c45b63c8a915792cd0b11f4e62a8ed34ff5af0c9aa3a4a51d4962aa8a8a5852f4964e515258d88e9429ec5d0b9c893c4d1742d4528b390b750e7a9297a9cc55090bd92a6a8ac6e83b9262a8a8a8491d8d88bc550929b1b468ca9c884ea58516446a8aa6d8489de5315a90b3fc7fd6db568c8da877f15353edaada564d27a95237135089ca3685939b6b3a5ea9b254255d11aa6abb15262aed1424ead89a12aea2b350bb27e2aa89799094384cf683af)))))))))))
(br 85 (k 7 13 0x55d6ea19973d15b2528213e87a5a4e2be6e2352e2833d1354d2f56e6bc549c8db84c7447c8327d5e15a8b2bdaf0b24eb5aae22e5e9b99325e92c9c5064f6324eb5d2d33036a94a1266825aaec9fa6e93a5ca35bc4c4de3e898cb4fd274bd134867aa6a8a32c5195e4ba7c89982bb35e2aff) (br 90 (br 170 (k 6 13 0x475134bcaf42c9ca42998510842d13e7515e692655aaea9aa28a2d2c9b9c52b4c1536433f242af8ec1c8a976a68fa56a6aff) (br 155 (k 7 16 0x28c8ec56364852f28e2e25f1d4d626b723a568ad4754d255454b8b726cb33fc1c46d33425214a451a531d83a56978a38aa1659d5913a954be2e36e3e9f04fd2c95485454be0e8aa3e85abc85a4e9aa9a27e2aff) (br 175 (k 5 8 0x24e9c939516daa6c953545444d3f5b93e978aec951d839ff4b) (k 8 19 0x24ea6c95354544fa2e7fa0c5364a9aa2a9723e44d455b93e979fe4e52715a28d3e9cc9498c760f4b2ba98a6aa691b49d4d92a2a2dc9f4bc93939929318ec1cffa5e6c89893a96ad1f59d20f4d5764a24a93c1d134563b91117236dadeb5aceaba2dcaf4bd0722697851a4f4152559d6b9ade8a3b6ab55d92852e4a4971ab8a73073fe9a5355d5b62a41d1544e3b8709c9f4990d24cab64aa6abaa29153fe6a2dc9f04cab49f92a3b073fe977d1274e49cdf59d2436d9291aaea9a41d25a29138a89749d132dc938af2dc9f92827cbf6d495138ec1cffa5dcc3fe268aacaae915a6a0e41d49a290749e3b69)))) (br 155 (br 70 (k 5 8 0x4255e569bc4545c990754749d6091d534d527a3d2155a42c9b354ad32d5e97) (k 8 18 0x5ac94a2e89a3ecb1fedb22aa2c2c85a3e8990744e3a8ada4529324e917494993055a4ce8e6b9455754d9cd0427b214551f44d0b3e889294c1264752155a29657a7ea2c1d33455138ed545291d1d4a5229592b45223a1fc9ab72b5322568dadca58b883abd86a107d475124289f3051d4e9ae41d1f44d0b45d5a30cad5094415d1ea82599c8b728caf8e87d1b51d3a86d9330744d0b45d5a3fcc36b852c249915e6bb0d425b0995b9864e44fc9d19d6f1d1179ea3a9aab47535d2e5e9944f6269aa3a8f9fe85a2e2bca38a91d41e1216b30d4790890dad4d51e9699a770713b83c9c9dc5483bfd1724e8ac2c0f45299555505159c8ad51d1d83c4d2e6f04ecac3f8de8fa5f1d35d6e1b55e52815f2149e0e92c748e8da7535d2e5e9e412699115171bd6e52909579862dcc327d3b42c5bbfd1711528e727fc4d2e83)) (k 6 11 0x20e5367284d142ab3989a3684cd498aba83a5647d0744c5563f334d52b84a2e44d0793cf44bd279e8978f2bb35e3e89a7315)))))))
(br 132
(br 90
(br 142 (k 8 14 0x525154cd815bcdc236b79babc05e2dac7259f84fd7951e931b9bafc8289adcca3d253b9bb3c33c9fa93378dcac29292d2e56a193f1e66e525611e54391c9c5245f9b7614a5825682cd54aadc4c0db4ccb02b6a7f2913ba5ade93a67612c693a97499296736d4b9cc7c8f96147c51a7f4927329293454866e5252126f3982831cbb5f96343486ab170a5d6eaa52d1fb684a49f5504f47e976d1ed2a58d6f5144ed66d29454eec74b9294baf8af52c57ceca147e4628450ac49503d49d5b579429dd2c57c866f07) (br 86 (k 7 14 0x8dcdd4f3fd4341d2127713352508a157db458e6ea7a56a1de414260cde3691a87490fa368631b4821c849d1a4fafc9ba8c91c4cd22fa55d2ca4a6abaa266948d8d2c9214cc9483a42898755f4ab2142090a8d10b51a265f9a45fa429992d545b851976bf2bc8da268fb3c17f499c9771734867c6d430ea2c96f59034d2561beaeac6ce491cd54305) (k 8 17 0x16e83a54208a21eceab109e6a5359c8838a9e49c851cde8a4e66a5d5154d60aa110628cb13ab0429691d5e4a17325e4b57aa844d0baa92741d0ba5c96ca27e3e182b9904391245191e58a564f944790b9a834b49a726913f1fb691f27c45d139c93e95a3f7d8a8c7272b11a60a7d0919ff2b27cbb9292b5652905252ef2b9a925dd16da2c2a292b91c95075a541c6842d59c0a8acc84164579b68595273b2558492a934313e5cd1f27edb071476242c4ea4c8b24fa5c95afac4e056f2ee4a0752645927d2f255bd4183e36aa1a4995b543256c18a85d9e46931a92a6457a2ea324b4382a348da8663a0e7fa4628e2e9088da7291d2483a85799a84ccd6ca2c26928499304676c214ce62a2656150c9ba86898639a499a4ce49ce360a9d)))
(br 96
(br 95 (br 87 (k 6 14 0x35d4b92aaa9b9158fa3448d1b46c7446cf419cd7469b435d554551a8ea7a9511a9ea941c51d468ba4394a2c92536ab44a5415153d4751b2b51a69) (k 7 19 0x1f53d1b4952b51d26ea58ad574a5254990824c9f53d35545476d212cd713748e4a8eab4834686d25c41a3459a54a212e63a0cd727a46ab6822b44bc5c8bcac20d1a25c8cffaaa4c9b84b23a592ee3620cd72ed2b919fe770a31dc932ad1a368e23e88da4c41a8d554948d4755a691475552b35d392ee7a235255555a4958d31d434e63b1f)) (k 8 18 0x93abcc70bb7fa4e8b8b1474ad8384992aaf6b8af24a8349d15474d763a349ba2e63a4e2d64760eaf31d1a6f13a6aa6a569944ce6e32d8e254851f49d2885893a579aad74551d2b48e8ce6b8634748556cdd1a2db35595454f4ca1af372928fc74d5595452173db485d9aa8aa34ad47428e3a9c9ae568b337af86b2bc57a6c8b99e57b2c6395eabcec35ca52ed1a3ea3a4951d56c8eaa24d1f22aa2a6690abc8532c9d95e4763e65c8e9645432e7a9a9398acdd45a0a5c8991d8f89bc4d0b678a55793d274498d2429968f842d543490a8d92ab45794b2bedb1d8392b15b25515152edfeab))
(br 99 (k 8 16 0x2c49d27d0728cb31262d936b707527d4a51b2cd71074ce6e9490732c65a0f379e9392ecd78a96d49d074f483a766a2c63a2528f91f9bcf5351542d5b44d2351daaa842c63a3a89d5d9ae2649b2ecaf275064746d2754215e529332541d1b231334d5154750b48e722734755d3f28e8e9499ccdcb19768ac7e3602aa3d26b126c9f2bcbb0af8da26a32dc3a93e46976a51758fa16abb322ec61b6a664a4f4589465789f4f54b370a52c67a3ea3b1f65c14474f23093b11d589765794b234dd0b49c91c4e4a20cbb1b4529f45d925455451e5323da344dd254c91f1d8d8a1a37171269f2724fc2d46bf) (br 62 (k 0 0 0x0) (br 81 (k 6 10 0x45514379bc6c8da3b0720e4ea3aab1fe8dafc26e92b3e365f9af050772857e5584fc5cb735e0abb) (br 78 (k 7 12 0x8f9feab1ae8ba767fa268fc8c4f96e6bc1441ae29ca3a6b95a0b79b99e8fc6d07508d54693741d1f918d54e46b93e4852321c958ec1d5623ea4b548f1aaad2928ac2c85ce42de6e52551485158fc6e0aaf) (br 75 (k 7 13 0x2dad290c7c7715aa122e4fb2c9191a56a144f9ae9c96250937525271399bc6cff2b290c1eba0ea791ae4fcdc92a6e6126e8fa146ba3c5dc6c3a9ae4fc1d1a515332db218e89baaa47a830720eb712a50a16cb9e87141446e0a149b44494a2e88727c46e0a89368711bc5d468f4494da5917ea12155aaf) (k 8 17 0x2dd1d1aa8d0aaad09b27c8f50d1b46a3a2ac8f3fcb71aa929555b1f11a7723b6511d4f431ab57e7fcec294ad82b2c4767256a3665a845595a8513749eba8e88f26e5552a90b5442aba6b96d8ec1d1b4695a2728391f3d4745b9968396f919b4ad23a3691a56a1542112c8d2d21284b157483aaaa0cf483c7421e469b91f6a89535d1d83a355646d5d2b53d12b27cbb4756e13d48549959b51d65a360bb3ca34369859d5f5aa2246d09e45906369c4a156c7c5b8ad6aa2a8da16cf15a2357d574ad6aa72354ad85b5e0a106234b142d276b9768ec953913f3fd1b49c90c7d3728aaa8ff7d468248fe8d1b549ae927139368e21b4f36d4ab541cc6f468fe419166194a478ba20a9322c1cd26439a4da2c893c951d1b51250ab57eaf))))))))
(br 138
(br 99 (br 142 (k 6 12 0x4ed3230a665acdc4fd965ea772326f2716a2f57eafa0b171965095e5ea4f3d2369c91b17f2f4e676285056597b1325eb0a869c93744d2e508975a97e5456132e0b1f) (br 107 (k 6 12 0x2868c95e12645a94bd2ecaf92a3c4792624c772151f4b8de418934d95e0ee8f95ea55fb042fc852862ea3) (k 8 17 0x9d8a5afc6ccf2ba5eadaa78834dcbf89cbc494de1328d194a12d66e5fc2c5096a5fa0b1716d5a942606324bc7c4ba0a142b7294bf4962685a2f7127e8f88ca0a5fc4e5e274bd8d92f32d1b496164162fa909dcdc2f66e8ccbe362dccb4963e32d57858bf4162e2dca322ecb496e39b0976596e92882cfc8b8991f53d258d889cbd1b496168be3497a6e1023ead49da7a972863e15f374bca1919874ce2e0fa2691a990b789a174d4945e97e492144c96eb54fd5444cd4e0483498ee8f9056588313250a7eda2849917ec19e8b55053d4148327d3a0b250d553da68a15ece42fe46284b5414bf0856597b239792550d3913b8ca9f2f8d8bd4ec8dc8e4e22c4e90a5fa652509d4c90a4794d2756eb58f8275399ea43232d48fafc8fc162ebb))) (br 96 (k 8 18 0x1473723b1749c4b19c8335cff12667a2e45e7217f1b42d2345cb79591922d2b14a5b94645a4dae2fcb735d77571173fd6a690b52ad45679ae7f84ba468daba4eadcbb45cff35eae8509746c7328c91a369a8de772164de2e5b5f93745d2b49d0b46d9e1231dd0b4ba4e99976a524685a6ca36b8a528c51afd3324a27632bb7fcec2ac8cccd27132288f2388babbce95550519188d217e8c9febb4ac52972d7468b72ccd71fe9baaca0a42bf4669a1339ec8ca0c653a12f4b5ac5fd7c2ee4a45a9f2323737b68a6d548d274a6ce49c9fe594ad6a17e7f45c91cccb093fb6ad63b1f2325f9565c8932056a3489cad4ab428e210e93a0c8f9fe6711f46d1629aec9799e5161651b5d1a35d5505b46d1a2eaeeba234b913b1031f42d1a1e8c440e74699e93b16a99c7d1b8eabc8fa3685841cdd414659e246978b9fecb) (br 87 (k 7 15 0x48cbf1967f8bf92a4e95a36530b78f91f5363295a4e9291f465254294f4fd9632dfe6f11e6a9968d93e8b16d4e5258fa36c323697aba4853e9ca3a1029d24c8327d394744f93a8ec7c8da3b2713eff48d6e4dc9ba4aabadc8d24c9b8ef0b49c5b91a4fbfd4625e5b91b49cb725cad394751eb5) (br 81 (k 7 12 0x1574949927c4ca661965ec664aff2fcd746c95a4a5fc5c2373725d9e46d5b555258b9fe938ff13e9320a69ab91749cff11b25d6e7fa2e46abb57429374bd2b42c95a6f1749c49afc4a4bb4fc7992a86ff9d846d138e906cf1264cafc9593955e262ee36b73fd42b5) (br 78 (k 6 13 0x61973204851dcde45b542f438a26b6a9f1f378b6c7d8647d32b71198fa7c91a0b171328bbfc97a6e93a2e0998da7d2745d2e27d1e7f8bb2728ea84aba4c5d93e8cc7d6eb5) (k 8 19 0x1dd9e8b03fcdd5767c6c95a3b2745c33d1baba7e33cee8ba4e8f11f8d841c6d2646d3e13eaea3b1b50845a4f4d4748fa3532bf3fc9384fcfd2713e466571b8f93f0fa508a1a693231ad4d353eaec6ca6abb27abadc5aaae3b90e0a11769a1b5519ea3b1f05da6aba47e7b5724a4cb2c37a4abd11b9196b4f5b87714b226ab8f91f91a36b79f88c8eea1264a548c50af64e2844d933052d48290a5aa7e2e2cca527c5baac4c91e658dea145c47a4e45e4a5bad5fe26c55a3cb7157439126aa9444c3d1e4855ba85ae2aca527c6d2d42ccb5475325296c4f9663554a5a9dc2d65e45e36a15faec27e365367246a3a46d394748d4c91d4789f4749313ea15b8993553906d9ea9a46a3b1f2324954346d1a5569a2ea3a850bf49d176a91e45e36770715b91d8da8448c4fc162e5bb2d7697))))))
(br 141
(br 96 (k 8 15 0x2dd1d26aa8a429ca8a5b8cf2dcaf4ee3b0713992c2d2b22e474adbe91d2b6d21d44b95ead22e8393b1c95f1d5a8ad3285ac74754acf20fe97c5d0b2bd0615b2520d2b5348395e43c751b3715a2b53914989cd55d535455ad0436cb75ad4749925ab94755d2f4dcc79d8a0cd5258f8ae95a41a6f2509dc968f45858a0c94d510e9dc748ed7e2ebf057a7665c753924a5aab60e5749cd162f230ae8fa4ed1d2f47e6a18f4749e4a28eaf2dd27a28cf10a938ca41d348d27656187a3907451331074a51b251f43ecd68f5d3a91f2757719) (br 90 (k 8 15 0x90c15255ba968cc7c9749c3b8db8f8772851f4fafca0a4611a4e9dd492852b8293b2163b1715d2350a20c7b0a14fa5d272329ba16c65344fc14b2494610ac9ba14ce10a3e91a9f3a9171264ba2e8f1327516418499a587a4ba7c26461a587a6710625d3eb726a09f8cafaafa4757928ca85a38c296598a76a4d149ba9e9da26a4c1418479264afb6a922927b5b6bb259c827cdb3d91e5bc7c1b69a1e87b4684cc14795153b190695b90a92c4d175d9375a408c654c8f73b0f65b9a4771654966e91a1432a62d7adaa11374960aa19058bd242dd2383abe3ac7) (br 87 (k 5 12 0x929851aa697b4727d1d10650ce4496328508330a724fa3a9d23e5f85fc852551632bb) (br 99 (k 7 19 0x9fa2c64a8cc427d065dc1491aa282c7448d2e2929d82882a47172648b9b5421f513475355fce423a2691a3cb2d3b24cbdae9234668a31a616055d534bdba88d2fcb124c9727c4a0954517b751883c9f48d474bd1e88fb0ac8c144697a9aa3b3748c5ea9b192489f474bd2a84fa3ab92dcbb47cbd4ec844ea6a45d0b2e68a3f91d4d6464dd4257423d16309334528a908fb4d13e5dc963285) (k 5 10 0xa105bc8479829429cc7d271218292591c5c2b642bf)))))
(br 144 (br 93 (k 6 9 0x16a5fc4d2347417b3d8c97e91c5c6593a2647932cb72763e91c142fd4b13b197fa4647ccb89a3a11a9e93b1948e2ec1) (br 90 (k 8 14 0x83928ef554e42bd47226834e4bb5d1571ec4790689db64a828af47d0583a348988ca14429f44ca353e9c90544d074d27241a744dd0552c7783a4e8ba729d89ba5e91c1d2757c74aaa569c9195cd4b55539ae849a3e57acb5522f370b34156833caf47d5aa3a730710a9dc4c5549daec666a4647f8b6ae7134aeaa5552b8cc969a1574968e2af07466aa9cd748397241a576d5368a2db0745c83a6693a57654ee3ac1) (br 87 (k 6 11 0x8cc2c27ccb41d1f48d1a41d1f42d3b050c206192a3546bf24655899a4e91cf4aba835d536328e91929b411145057e51cd74ae332585846a9b474acad4cdfec1) (br 81 (k 7 14 0x10713e6b8cf41c646593a3b92685c14308ee07da39270b1557abf1475f95647a0e7fa2e227371ff4b2ae7635c41a573b8c89311749cdc8ba3abf13b19b291712513a9922e262ae0e859198ba4eae22ebf474ab41cee1feab11a3690695c6596c1) (k 8 17 0x1354955a157a5ab6ab0720f1d19f0b12556bfc1565bcfd274cc8d15667d5c2e5474ba66cb83a3e4fd3349e268bcdc25c9b274b72ce8e2ccea13a972c4b76b9274ce57191452b56d4d6ae1ce764751723cff65c8c9391347d1d4651711a409325896e9722e4b93c6d22691aca8ea2e7f1fe5b9cd2636c458e60711655a4c96f414663f271f88b5747311742d5a8ea5cb616697127279d917474ff3bafc65a76aba6a13ecb8ba3e9391d1d49f8391f1272751e67a5e8fa0c46a7c4b9364e93e3c97ad78c87535c834d51d9188ea643ea3a46a7c9b23eb716e7916e9d828c14e4498ee8f8aa990608f48d4956297132612f45ea7d7ec7))))) (k 7 12 0x15d11d5d49d60a87454f4274b51ae9db0632a093991c5c60c7c4e4aba3ec19e9192d5414e4bd92c4c161a5ad4a116a6093b1948e3a2d4c14e523504ea0db4bd824ec643d9b7236bc1c92a7a16b259c891b045fc95af0b)))))))
  · exact (br 150
(br 139
(br 129 (k 7 17 0x8fb6ccf2425881bd4b1ee2447dd4b126485519312cd3f5d8b3669494fd4b2cb0f608a5ca51f26ea9a9765b0b2c6093f65836966a325cc16798e14663b3d77bf96547ec2d519e60b16b3ac26b9459f9139d93d9b93b1af6ba3b7c52eee6a94f44d595552754c60d2eca52cdb44e5235cbb2b45798e5999e9115e6f9846598e67a74c2b82b8902b59e8b8b824097a27cf5675649bd2e8e4f5594d59b11) (k 8 16 0x1bf3110251b053f1651b33111ac14fccf2ee60a6e5e99f4b51841d5d11494991619f98267d2d262773f5dd3133ca5b04306963c8eecda9b2c6f98e106cb2fd674dd76b316560aee37e624c68e67828e8e516ca35ace0b27958b7cbf335668fcac31ec2525476f94792a2253c929456fd94d94f45ad676fd1e7651d29b186c99b1118ecb1479bace95b7e96db01fcc7368ad3553a3ccf5be1759eb7d6a13e6aa62df5d98218e5daaebf989aacf59a27aa7a96b1a926fabaabb1caeaf488ad6db6c82ecad20c97abac6afa569aa6ea5b7c98b66ca52d4f55e5313))
(br 111
(br 89
(k 8 15 0x7565ad650db69393531d3f9d93b81d542869f6d8f68186da7e7613a9f65d8c4949926e4ba7c93d0db629aa1acf3b32d6b81d1c4b9479ba92898a3cde0665ab49787729c9728eb8cdc51f87276dad626edb89819ad6cb1ee068312e93a7a65d8d595155bcae9d6c62dc9749d3e242347216d98e81a934f27b4303d26c8f67a3c6c9a8c729d37908834dd67106a70b641b1e262768d20d96b585aacea749d3744db657d2f2cf4749e36bb16eb38a344c3793663c84b11549398ec110689a74585255194e4dd363553a7909f2b49b6d96749d4689a42b5b294932c6394e5b196a49942c64aa499632d493291c9acdc4dcf2ac9625ae42b39bc9094637a6a6393a3c99a8318e5385792a6e93ad68f2b)
(br 109
(br 75 (k 7 11 0x92d0c5f24a9b61c52e864da0c979061d4ad32485a5e83a1a9c1274b40ccfd0e8e4f91551d921dc9327a94b0a8aa7ea70d66c9069fa7ec619e7726c8387cdca7ab2a492f2074faaae2b186d2d592214c726ca127cad2f50658cb8a1eb1ab4c12f46b13) (br 96 (k 5 12 0x11361c7f4f932574399368113c851855a1b56244cad24d768d10f4d9325d9e44ad3751d36b5) (br 103 (k 6 10 0x2c4a1669923092b51cf2a71365893253ae42848d51ab414d3d15a87102a15394743c8d1ed2629c43d3d374ad46b5) (br 138 (k 5 9 0x2f4819039da9ca6a6a9fabe8da771327aa3a77371354f55da3aaa574bd1b4812159343) (br 152 (k 6 12 0x2ed5a27c4fa69855c62221c4e2b475284791a8589465dd374d9b48644d034dd273dd942d4c7a1a3631ca79fa970b0b55697664aab3d085dcd03a6a8747) (br 61 (k 5 11 0x4f5034aca5c2d2913651889a055d4854e2ce2bcad1b4bd4b859b2b79134de534d) (k 7 19 0x13d2970b4a425f7365d1c16a5197620d7250d952951d3e26e93d956f51cae13650d95474691320e5e44d678593d2cf0b4a495acf479f841a8c9b19c89d9c7749f26534a6cac4a547a6cdc53572cb14d4fc4cb1c29472e290ac2a39b244ede85937c3d36ee2ecad44d37226c69654d6e256d36d26d)))))))
(br 129 (br 101 (k 7 17 0x42cc729c9ecdc2bcc39066372d8366c4b4693f454c14f9434fe164fcf7a90a1264752153e3b8fe3d9311ed1533d062b4c12c5365788527cc92354e3d01b539724e8fe578d7519154f8a727e1e29c9f2d89f328a32bcde4c51533c7b26542484af29d9227ccd4195c35d9733e8689a369fb0ea594352d4e594a6c553d9b841d0d6357d1b52d8f75) (br 77 (k 7 13 0xb94dc3fa0ca70c23693fa59829e86b9b4c71fd0f3c8972dca78986d588a3a1697216c10eb31908f495a9ea1889b05314553f46d111eea42c46b9af563f8a1a772953b1ac19314fede1931328cb18a9659e863d0cd785dd44f49ec84b1538be5953d898a79e5078f) (br 73 (k 7 13 0x69226b13542f9ae47a6ea3847c4c3bcde764b26e35d0f8990635c9f23c83c596c63ace6ba6e9fa8e14657cdc5f29ca1266764a53bc59ac6b93e4dd067b1151ecc161c975390629d4920daf0b11e2b6271b) (br 61 (k 5 10 0x4ec36c4c9f4dd2b42c5be96cda368585396eb3b3d315350b95a6e83) (k 8 19 0x7f5bccf29d2b262bb8af8d96595a167913e5799e4f10b67a2acd19e25f4619f3b60d8b2d8d714c8f20c9628e5b1aea392ed651c891134d4fccf95829e86834ae16a3097274ad3353e6793757897538a76384de8e9fa8633caaab3474569e33ebeb786333c6fb3cec0b96bacfab44d3768e76e5a864b14f8308aead6f9db078b2769fa86b3a8e3b94f6b29a98a7e67cac41a570b519ac8da569b89bceca1a7ec1a770b27e44cad4673))))) (br 94 (k 7 13 0x14d4c53f226526969fc2c4853f496273b0b789c6c2432b42d06498794862644ca72f9139f8a74dc6ca7a88c4e621431342d1b8aaeca6a628aa7e27ed64dd2526f135d85396741d0c9fc4e16217315a489a6f3f95a8c95a421e4486ca1e68e6d17c97acba949e9a28e94a17a9216948f48949e7e42d474f53f0b13cc86621634344d1b26f3f615714d62acb) (k 8 18 0xa1a76cb1469ec4ca5b0e4bc2c2ecd98991351e368589320d960a365ced0b46c53d5752e9a9892e52d3f858b3ced4b53c834fede9ec4d3f212164ba2646d1390d248d965142cb20ca316a50aec3d9831b11b89a5d3f35083b98d98980c244996a321eb1c4d4b4869a534f650e6260d94b394e6bc2c13a62608a342e7f474fcac484834fa3685835e168da7e56770e6c184ba9d263d94629cd728c29dae51cec7343c87a6e2629a98d2d8b4191350c29e16a31ec839586ba8e9b42e361069f22641a849926c4fa8c95a1e4fac48a8f6a70f253b059635f6742d474a4d924228db204b1e40a4e26d21206d2891b23658f49d13851425186942cd54497c41926519ec9da1642e5642d3d89cfc399064990b4f56589cc43672f8989fa1f134f4a34d6768dc5576c7)))))
(br 146
(br 94 (k 6 14 0x51d3f1134ed960f2a36dc552116126c85a68db8ac6c36c72527b29b69ab78bb46c9785889adf4d42d129e94d28c48add4a60449286afa462a276a1923154ad479fb1caf) (br 99 (k 8 19 0x48495ae6a19aa9795d21ebb49ecb4d171666bae4c4c242bb694b3c9e9b8d032d771b12bb2afb273369ab301772159ecb4d9da561aa65c851189dbcb792ec096f17195aae97a8f5d2ec972864bd53b1a8b0f2871b17e242a53396acda6890a3695d35670b29aa2aae8da5ea19715255d2bb992377fa3b1a226a1c2ede46d1353d43b2ddc8da562272b4eede43d1b8591ba3b3c25ccd8da4e5999f3d153a39139ecfcac98124502534a9aeb591434fd4757d2389584ace06ba57561cc859afcd732cdb2ae97a7e9ec4ee315) (k 8 16 0x8ab2d4706596e6b99f1b12e679af0b44d822fd5e46d6332d1328f4d2a6b19969f4fd765353f4f577668cd42cef2117728f6f2bcb58d8c150e1e182bb27e16535774fd9a67cacc995e658cb25d1312b13658d1d7f1b2570b49d820b129d1a558f237b2cbb19695c2c9fcf59a26d612c45c59a60b2e2a4fc95a168db359eb30b2b32a4e35b15150ba688f0da852644dcf2a30acd75995c50a23532264aea4e36a3546b58aa420ae5194b4f6a52742d474fd150a349e9a9ba16a394767a7e1ae89a14a38aad61e042986baa6c6d2135aae91b2ed5d566436514987c2c566bb1560887cad2f46d3750ca6abab8859cc85a588c142d1c90ae33d2e222c559adb)))
(br 167
(br 90 (k 7 14 0x1068f9724454e3ba8f032cc59a2644cb3609214d53240d0f3362297b1cb72628a8f6889114d5324465e4ad135baec4ae363b88da22bb638c750d134ad3759afc4dc88a0e069598e5591158d2b40d76d710350d5a28c7b25d774c4b38d8814d5b588a5e31ebac6c88c0d0f3657231a87b0e97a5d7759c9ea5ec7898d912e20576ad4bd11539113047b4be6edb) (br 76 (k 7 16 0xc12cccd256c70cb2e5a52d2d2a9b9159e3659e8697969554c6b22aea8b1b0bf4f9aabbd352f9092131d0f1b70340867c6d7f5a57712bc4aef4d18ed54be924452f9ad1c5d9666da964b949236959b72163a6a18f2152cdb2c60636ccb4d59b1f2ba1475dc6d579088dd75491478daaf214fd8e574abc859b3d27e8188d976aaa8e87b1d3f2b303ae8b1dd52f3035915981d866b15) (br 55 (k 8 16 0x177214fc9f94f4b659ae9f2f427ecb9db1cb321e26f4b2eccd31d0f5194d49966db27e8ad8c31e2a4b95a1aac736e1e8889a9b72933d15668db6cc4c2cd8e4b8db668cb35e1f430bb31c615754b44db21766b9b6b3a276587cac43d474ad8e599b653451a74b32ecd7568a75253750d820cd8a9211e4cd56577a3a3e28c91122c7256aeb06cb4d0bbb2d84a6abe2c53d33477a39af6b658c72cccf16b50e8e3b9ae2858ecb6a86daeab3ab2a5a2765335474f62303) (br 48 (k 6 11 0x11329d1527c5195628d9e5983b966a34f54f03088982db26ecb3560612edb35e36222db35c4fa9e1ebb0a7a3888a9e7a8a99e29d7ecd14e236ad226c144488a9db6d9) (br 41 (k 7 13 0x4fd1f17a4bd8e67c4c8ab06b2d4c67d0c5ececb299a67a8f2b2cc63b6c0f74d5cd4b43d9619e59a8e868889743d830306399adb18f034accf23646d4d2b51181a5667dfd0629a67ad2bac6d4b1829ec0d2ba48db2acbb2ccb71463da5e6096ec733d722369796e60b1cdb33e267d) (br 34 (k 7 12 0x59b0444d8266b6c28db6d913e304a36daecb722a4dc77609b241b5c28e068a9665fd9acf1069796e1262644d4735d2b60b1c2226aaecab638ee44d4320d3e31d7a31ccf599112b4bb31db609165d35612b466a7a5ec444b8bb55b0606a7) (br 27 (k 7 13 0x294a1244751b281102598c72edb6306062929aaaaea8aac21dcdb2cd039a9035e94d354d95fd754f52f90ec49593d31e86b094b97d7466a1e5f9824e851982db6c825d478d8d98887b608c197b6d765b91543c9d206c1365ae3349d206c167833c4d1ee374d2364917667236852dc2b8f64690ec14bd8e7d) (k 8 14 0x43e6a75214609b256a04979ab21176639b2bd2528a91f455479a8d95e8d53657f5d52f4f643b11b240d1543cd931e864f48719a8795664d35965b92b50d82b094352e5f5d1665e89b97289b04a3a3e9eb35b627e87b6c66a2b1b6c89f2cc15c9729e221028725e364dca797b6d765b91b4fd1515a88c0cc1365ae09d2cd470345481b059e09f1a5474d10326ccf519240d2a3a68a32499c5357725d3117a48c56368535a2090b2f0852ed638991395adc17e928997253b058e7d10f28d03335b63351540d662cc9f222db5d96e0dac1365ae3359e28c4919d2f2dca4a265cb058e4bc43d3466976ad18e5997e4fb043666a5ec4460b554e29))))))))
(br 181
(br 90 (k 7 14 0x51c0c8dacc4b9732e5664d88333cb326e3e20c9b2ce564fc8599ea3c3d279b91b40e2611a492e4851b2ad1463fcbc5c60666c454edb0b128e06b725e2ce224ac9f2cc978daec40897c857646cc158d4344ca76d92b3051359afc44ca2a7f0f182a1947156da56444278a76d9654f5465ddd458a22279b65de3e06d7) (br 76 (k 7 14 0x8dc2d1f49c469560c153b2ccf2dcd75193d35d1347cb32dd2f030cf60c5410385d258240e8e8ac3c30596409666ba7412edb27c4b972b38da4e1e52123edb81885adedb32d1b4ed2b27d0387843e5ea6a36db8aaec55850cfd21658a7484cb196a1d1ca1a42a4a3665cf495dbc32ee31547d136d847d1553a8e93b2cbb2dc4796e51b3e06cd) (br 83 (br 109 (k 6 11 0x7f2149fa4e971065092e17c7b25db247972a312f2119642c544295a888326869fa77752863d29ac3997275192f0315a2ccd740e22bb) (br 107 (k 1 1 0x9f) (br 95 (k 2 3 0x5da7cbd) (k 7 19 0xcb2dcd91461dcad0ad3194693a448f21466a7596166226082347f23c7b31b2c8357855906cd28d6e32cc12dd0303091528f63fa2a2ad826ca7c24e51b349d19a8aabd969796e196cd889aa60acc40d2b408874f911354c132566bb0a381a2a5994abd)))) (k 6 13 0x6d91359b351543d030a5a4f432fdb650e56898db60b6446d2f6daecb71438185bc0d826cb5c113369b6a381a2a8799a55d1b45566cf))))
(br 90
(br 209 (k 8 16 0x40d2b22a6c99adb2ccaf1b631966cf2fc29adb819669094d4d475668a68d2db4fd216cab56155cb2a6a42cdb54e9a958eab0aaec10bb2fcb331d06958a3b5cb324f2b26d7250d4b4ae271b14d23715305b69095e49caf599216ba7e63cbc95a6e18e7b69e22444cebf84db6cd744d2b4849f2fc81acd4640ca336cb344d824fd2bb0aae17625db628d7e59a56831ae959365999eb92ae95a97138d88fb6d1b44c34accaf31e5f87) (br 216 (k 7 13 0x97a2260b6cb30a72dd37a68db88c0c9ba8e8fafeb0cacc2a6ac4a4231d214acbf33efe485731b30acca429ac4c598c16d94d58606326361b695d0d7f2cf2f55d1ba38db44db240d1b948db44cbf29a3aab5574bc53b051b8589495a8d1d67b5d) (br 223 (k 7 12 0x226c72368896e89a568327c3058e67acc59a7e67a8c5b92659976638bb4acb744cb333e37030d74acbf44cb38893f304a32ce5e4ad138db6c44d2b46e065989bacd7e5d88da5685977036b8b30c18997e59a571b4bc89add8e226a5cbca5a0693d0c878b35cb6a89c6db75d) (br 230 (k 7 14 0x4ad0b2bcb326e53b6cbf0b32ec51e86db81a426c99aad20655a426397695adc13b6717d532de9ac122a94d8436cc7a18d989cbc6bafe50d4b5bd294f62620c95d4c9d5cc6c819661b4811ae9f2ccc78890328cb326edb44d8244d6e60d632cd534aec259cb347d7f4ac6bae495a7b138d88fb6c6dc4c8fa2659b1e5f87) (k 8 18 0x1ae579665d9b703256cd36433cab81a6a9595e5997e28f0349d1524ed96dd0cc70d9b2b5a9a91329d3709f6717cc98bf53a68eac118e5597653656b72de94a57612275713729d1321ead305b72f0538aa622fefe9596633d294f49ab2ec1a529e99e5389889966db21ecf0be87b1d72106479665fe452b1316b97e95dfca5a7aabc4c6f1b113598b323e5ca5659a271b22659c4489966c112b89add8e2270331c8dacd9e1132e49f8d894a8ea352c9f4869a4f6230313660b1dae1ecb32b49914e3390a4c973931114ac9b9b9664454e5ca8c9b97e59a3f2f1669ba2297b04889831323e25d0651d665fa564f52b89c6db787)))))
(br 76 (k 8 15 0x4bc44d8e6dc5444d2b51d8e4fc3c28e16659764f966c113747db6898c785a569087320d3ecd1351474d6596e1e497608336e30b2e3474f49eeb4814d62303206878db6694d55d8e2feb3a871b43c50db6cd286b1aa63356750e566da96c73122972b59e362c4cd5c68703a394346cb4aae9fd1d772375311f2f0cd306868d95597eb432e063063646d766a52b59d8e31cbb879836b44ee256138a90da59a3355b4d1498d98e4ad9a695b55d51b81d6433686b08cba695a2ce5e3adc61632cb71b687a066596ebb274598cb4f8cb5d96ec10552489a468cb4bc4121c814e94351f026a57d43cb716f5f4894760b1e2a352b396e2dd2facb1d212870323697ab2cd0c7a1dc67b5d) (br 83 (br 209 (k 7 14 0xb91064e931b8b7e1ca7a491ae6d90e851036792740cbb6dab4859b28aa53611b72f2860f679a695a57d4b326a6cb18e4f9664b93ac121643c43b34d9a686da074d56898a2acb428819b667966cb518a318f0344cbb27cb31023cb2d822e2c719a519b70349c659b6d91970f8885da26c7226bd27cb36a843ca36393e5ea3ecb18f132ccbf18e8ab6e5f87) (br 216 (k 7 13 0x30442e7ec7485352f4b31964295a88b6c859b2a3cac889374d65f1326e95895c2d474f6224ad1547c3da7b116596e60935486eabf8cb2dcc1b0c0c31e8665a5e6085ba14493062a52d43c18c16c8cb44c89cbe5215a42d0cc1286cb5fc429832fa38a9b5a979267b5d) (k 8 17 0x176c72cc9f0669470319a9092643a7c60accbd65840a3f032cd9e19a518341f5353c9664b946c13558e31cbd5f8669b2638345d99aad6dd344893a578a34d5695159a6093b4ac42c4cdb0f6cd63863a8ccb12edb6c8cd59c872fe1f11087a7c286a651b1cb347d968589eac6b2ab2a4b1e265f8a349c6caed1531db72f15a54f32c2ae23657a9a863a2a910b8c2d298896e56b345196e7920663966c112b6db648a1b3112dcc14bcfb611722753d6fd711666dd359d0b96d96775248c735cbf4286c976db35c27481818cd485b6cf568bb5b855b1cb32dcd72ec63afd8254c87214c12dcbe96f668be4ae1e1e43ca353a64848a74c90d97d17ccd326a63256f4d6582b531a6aef0b5c4d94d5835bc6096e6d99729b0863c2ca320cb354c63967430cb3058f130a366a4244db263b6e5f5d))) (k 8 14 0x11329ab0b5cb30b9a1a36db17e428db2fd5ab0aae49d2143e5e5baec598ee28e9ed0d2f16695a271b6d92b4857ecd0a5a4f432fdb6286db95a2627dae5d96ed91492c743518b3ba86bc6d13ab85ca2606985d24b921f13a1a8e9a45543b090b1123d92e94a16988918ac6d0a226b099ab3a8c851065e2ccbb115a690b1314d52d43b2ac32b5bb1c26cb72acbb818bf59d13274b12acb7226859565f2e58e598aad0d2b61ca1cdc97b0f132e451e6e5cd4db6c1)))))))))
(br 135
(br 138
(br 109 (k 6 12 0x5dd04992820a643d356a97b04a32c65bc934cb2c9d8a365947093589724b97651cdd1e1735b5d4c14d93b21d3789b7c898639835b44d965e97f25) (k 8 16 0x16e67a55534fc37d434be7660542304ab6cb1c639365596e50aae5fa7c639bebd0d79da7e37d535e86a96f3f1aa5b9be9d63aeca1863c4d5b4ec97d0e7e3354d27466aba4ea7d4b13f3b1b437ca7a19dc57686a5a76c79a9352c49aa7c2829fa6cec53e76c72c75b1575754d4f8da63d2e4229c4eb1d25286ada7690b7d7acb125a1a7618e57976659af7320ca3147830a7659026bd8e424ed37a9851ca74fb2cc79f8a71f44a531aea42df5ec2c1a4b16b98e31c8f35d37a19294c56135ccf2ed820cf4d485314d56f50c6c5214d56fa6ad6a1a9ca3a429a935a794ca6a42989844d6dea1a659619663d3d6b6a93757c89ca465cd48999a90931515624dcec5348d5746aaf4f24dd354ea8dbf03))
(br 146
(k 8 18 0x25ca3cfd4d1966f976a695a911e4a692e6789312e9fa14cb6385169aab94a65c6d754fd762eca333d472375314a4b99f0b57c8455eba578b2b1e57aaf5d0daab95f2117e9a51e7e42cdb44d9eb50d6b926d1b6b2aab9928ea0ac23d5251321456d0b6da8689dd45d895a4ca350d1327e351a44c85ac651a26a9b6c6d95e659be9f256b1946a9a8717199525b695a6a58ca354d438bdf55a4ad3f36c5cccb2bf1ac8866546c896f41b2c869ac1044e8f3f50d5b65889ab6cb90824d9689d6e565d9be6781272b4feb6a3a86cb2fccf3b92b17e959829f54e162b6cb27eadc4d530cbadd0c56d4ab7caccf29aad92e67c2d8e060aeb5ba1b2ccf8b92b44c52511959069b92745d9689d6ccf149286261271356d1765a6f471970b6db346385da5d0a32cbb488a54fd4625d216f95ebd)
(br 106
(k 7 17 0x1b48d1bebd0af6792e282c737d032bc5514a791b69a2261e57681d34fa9a931176579b57a14130abc5556c844f8da4097a2f4f2438a737d2a12665b3a5eb1ca6c0c53abe4226535514af37ed29d23685a0627f4129d176590329acb9ab649aaae6c8df4d60628d658da8a40e1627d1740d76c1)
(br 154
(br 148 (k 7 13 0x22e6fac6cb4ac2f54f6fc4d1b11737d965f9b632ca7818cb37d1195a362baa4a777546e269f1bea79755a5452eecdad66232d634ecdb46e7e449a433d315a55a5e6fa3e975ae97b65182b08cb2ad634eeae8d96ab1) (br 178 (k 8 18 0x46c6587ac136432ca737d4161d838d19e60a62b50cb608c15a50a8890327d5a9d19eb494a4d067982df2269bad54116a6ca4317569b460a2242ef48d8510da596bc81ddc65214911969d60b0a45d41448a727545528b52759f9d10360903489175e54159d134e89d6c84eb7d79b4df4274bb608ad9089d5f579b49f46791b2bcabddd5a1b3435054f2426cab5c598881a2695b8b31428adb4d7446caf56b3abd) (br 163 (k 6 13 0x2ee4ca2f735058b196a797e58cec97d0d532ee584bb9b962a997754cb1a78b154e870325e4ee9adb2d2ae9695765e4be9b13145575321b2aed0e825a9bf1b) (k 8 19 0x2ae8dac4a1a36abd4c65d044fa82a98df5752f54d410dba6a266092eb545ede505535d8cb2ed2f50553538d736d1b15e5bb2d13226bb29c4bd966d9768da276fdf84f976df45ca74bd4154f6a334952825aa2edb44cbe9774be9a5dd9b756f4a0af32133a5eafb8109f4bdbf69d58b7b2cc74ad1b2fcbb36d9b2ceaa91bb7eb4b090346d6344edf771779fa62449a45acbd53d091b2869f504a1cbf2e222aba36a1a7c9f9126915552626a1cbd41c68df45cb50aede69ab0aaea1a369f2629f912692268d96a5dcbc6dd4f06d9))))
(br 162 (br 94 (k 5 7 0xbb31d43111639bcaf0bb2959688a9c24d438d897b1898a8d3adf) (br 78 (k 7 11 0xc740d1712b20d8e8ba1c205171b696790778193e49d8e197030df65a7c65b1cda5bd2b2bb29a4a8c37c353269a5f4a09934d2e8df32d0a1be8bdf62260a5437e0632d3e63929a48cb3052acd15a5b833ade27d76a726493207176588bb2cd7aba3721) (br 102 (k 6 12 0x18e5d9566da7e22ecb54cdb40e42534df958cb50d3f8dd6c9f9219da4e5fa37470cb2fe42a18cb305432d4df959039bc2c9599631cdf5397f29) (k 8 17 0x444df25c851e52109ea1b0481a7ea9846a9cdf2a695a06b5cc84fd229516a7912b4fd2ac1d68df2a7410609352ab505995aa69fa0631c28a7264df1be8d408df29ccb14f28d835cd6354d82266366f936421b681665030959b6315a867ad4c236d82951962ea93616b653e8eb7c84ba50c56e36085828896e40d3fc6992b51963056a5bcc2b1aa74124281b7cdb4d0659bec14688d3c88d4287a0ccb1a8d60a55ad1e4ba26485a4859d5330d051737cdb7d0c72bc90aed9618f032eccb5b8b28cf57aaeb5266362871b58dbf5d10b49ae6b1aa637c972d4b72bcbf4f8c11634855360d055d2ea8d897b184ba4d82df264baac69f95b4dd828d93f88ad5b6146c144428d431958257b2c6daa6bb8b8a30aa852ecb51465acfc6d96b632be06ad)))) (k 7 14 0x3650b2ecdf33cada166c8a76595e5b9766f99f21147485965b9773f256538ab89a1616b1b29d11264b75d8ad8df4129cdf26596c729e8894e156468d25ba9c996586d17cc16f93f49d434ad9f0320625e6f91f751e4c14fe6e1835b4a50b959478986f15adf26596db))))))
(br 129
(br 90
(br 107 (k 7 17 0xf34b42c2c52e2c53e3cc6c26636b7237111324689d2528aadea3c4c479060ddfca3cdc572e4da2628a92e2a9824b4ec2b0ae5b4ac7b4f8833ba8c3d8e6518fe0f2a3455066798e19e9fa86a38ff13146834dd2e1e4ad4454edb08f2b49d28c8d12e91a66362751b5b89fcf54588aec1f4f24e83faba5dcfcaeb049d9b8c12754e9b) (br 111 (k 8 17 0x1e4552bcaea7426e9e9ed6b46d0b4189be4d673344b4ed6629db7631659aa46908a2c5d4f48d0b50d0648d3b53c5750d6542c9648d214d4b35504b46d666d8b14d91e1664099e6919f652350b41d1c2be6a8da5230e4ba969bd342cd43b1a3657cf451a76762548114e9bd353d1f49d5b9371373da0c8ac4c154953da9c2da36b36685d51136cf4cd50a7c635ad9a89ad8c58d1d0bae82e4da2cd9a9f13eb0e36eab28cd596aa242cd2c66da298d5551a1628599a991625d28b119e9d440844ca34d9b682903891b7653494b46c9b36c97304a74f93d4692128ccd85ab4538db9b9454da262375d6748dd349d8ab24858a699a9f8862aac68d93b591463b50e8a19a51a7d652c66b2b) (k 8 16 0x8d91b3063e20e6e25d3789a7c41a8c608f29b13e3d936519fc0864bcfd635684f92264cfc324f656d8e22a711f44ca756922958484cd53a26ad15a8db25561dc9729db61924aa9d2b23d46274a35855723c9961cb499b111e506cf0a74455a559828d946af21695abe2bd3f44d5a5d49d888778dacc29d5a48a5627e8dab44b3255651851d552b0c9a1a5658abd06b7056a9e7e518f244e36bb14f41a3e5d93e4d8cd95841d1c4699abb2264da7c5099b2b4c89d3346692a7b8892944d2b51d112e8a695da2a6a1067b44d2366c6d0a46c12f634193f431068dac6772c71313e5da368bc7ca6a4667afe13141a3e3ba4667d36b689cad6e4d44d94e9f164a694d27d3b9acad82c7)))
(br 111
(br 162 (br 100 (k 5 9 0x32c950c2aa98326f679f891a2e9dcc94b59d5e184d9baa8c65aea8dc845697ab1a36db) (br 75 (k 6 12 0x15e8dab436a9a5e90a8a91a6ce844f94fa38b3b18a36b8d49e92a6da4251a0cb70bd9e882ac92a9d) (br 80 (k 6 10 0x1b481254b48ad489b3790db28d222bd7546d9a4d4954288f554ad4eec4364cd244679f8aa28e56b35152455e58cd7bae5499) (k 8 19 0x95a7a90a774b5cc57ac69f93b3708657a364ec8cbeb3209d3da9cb32dec618eb326cad2de362dd170ee5396e1646966d6c8b94e5b88d5e19a4e9b24c902ad0da59d8ca1d54d7baa0c6c8ad4acd235c9e2453a1a5150d2850e4d92745793a4914e599648115e5396e2b9b291418cc5795d1b4bd3492352c9e2f53a16b59c6c670956690a48abca48629a92a5ea74334d375418f45797a5894e4e89e3d86913c9d599b61b248cf43a96e9515f2111a4fa16cd36d064712a36c95348cd2545f2793a2553d334358f64dd6795a16989364ad47048b722459118b745f1e5f4b7deabc4dd9a4aa7a6dd8c12a9d334d9308d934903751663b8ae3398e5b9af1b419442cc9b2c4b78d8a79f96c9b996268be538d24e863a96248ea6b2eb2129290b34db41994218ce2cc9bb2d5e4e84eab4bd1666bd8c672cea3a2e9babd066f)))) (br 138 (k 8 14 0x9f9e45519cc4a74af12146899214c158aee858aed0d4f0db53cdc1e9b29b3369bb2ccf4709bacc8f5e55f48d8c91a4298d549a8579a48d3556b46d0ba389ad0d5751d3d53d2327b37b1842e87291ed234c6aa8309d539964dd1a16657c14de10a57b2c9b5082da36b31eca336c774b857a7a98d0cb1cdd1b51c8f16d069f0b129e7629e164184ba9c834d850a7c9b6584c4da7927546d709da8d1394a469094d4a66e2f662c9) (br 102 (k 7 15 0x4a58d5a448f1a5c599526d34d2569ec84b88ea20d5b7528e4ad7742d474dd43419895d4ad9e975304b621658cf523484de51d3d4acf35d2525a65690d5415e7b4fcb33053e2d89f16f5a1669199e8316eee2ccde0c562122aaa8f776b42ce8e95aeab13ccd49088dcd5434fca6ab290cdeb64dd214ed3fa39b305) (br 96 (k 5 8 0x2b49f15a5bac43692b3ea9a7906da68ba1bd3a4689f2c48d56c1416e6ccacd7a693ad5) (k 8 19 0x20aa6c6c594d5535054b9466d22e9b9054d4c78ddd41b4ad9eaaa828ad6754d9a84aea93b2df7ad28a6ab4c9556eaaf04fdd51b2be7aaa9928295416e39cf535416364f5052a93133a7e27a6aa0b631b73f4b84d71a12935ba8ab3f51b642f2b8cf5054d49ad552b9088dc085e8f44ae426db495527a82846cf6aa9ac86ea79049c493256aea1e66aa6a0a5d4ad2ea5693f3d535056cd744ad379086d1464faf4ad2363cc866a8515a9e96527ca7828790ad23636312a6925d13c8ad57cf50590a440f34b27f1328e6a13f75695819ea0a26e91e24355d4992b41ed654193e20cd72b49f4bcd43cd34c915b4f66e8d89f9ac16ba9d)))))
(br 139
(k 8 19 0x4d5052dcc96599e56d5c9aa0b4315e638639773d08d3094e34932568de64942a313e64a553a15ebd1348d2d65baae35d63a1a74f3451969a96e568a1b2cb7214a1ac6992b465d849fac7571674dd469e92a6dc468a82a446d98e274ad0a52eeea2e95b3d6593d28d6eb08cbab9294ed274c57158565888a5ac69faee4fd0c4ea7f1155e6a27acb4460a13a56b2daad928e4f88d27d052645d2157f15d41577756589fa4659b2ccfab95a176589e56e1966da353541622cd0a9dd492568c95b93dc999a8293d4ec196bb2b4cf35e7a596769ba924f4799aa0a4f505526ab756a85e96ec713d4d752667265b99acb58eaf2118e5885dd74f24f89aa4e909b4971969d121c6921aea34ad8283ca2335669aac1)
(br 83
(br 136 (k 5 9 0x27ed919b8127a9a99b7513566d8c29ad95d59b2713566da48299ac1196579665d99e6ba9f45) (br 161 (k 7 17 0x12b13acf22a66aeadb1b24eb5c28c494f4a1468d92bd022969b8df4d58522cb1b21744931d3a5799a4acc735d467b09127c75659ae13aa367a3c15d4f8ea4e9ed31454a36595e6b98e851224e86ba7546990db274d76c8ab32d9a3355ead0d93c90a3352208127db2cb4e94667adc28dae558792ad9663bb2c1) (br 96 (k 6 10 0x28c56aac2047d3c9464fb5cbb048c14972ac9fa6b1c328cd3c94d48d56cb0cb2ce0a8a96e5d9af6b) (br 91 (k 5 11 0x484659e4a68430544c1347d2f4f282a26bb0755d4bb3c956cd0ab669776128c3daa651996cf) (k 8 18 0x48b6c6d92290a2682aec42922a33349d2bc2bd9a4eb3c2349f274cd56a0a8a93f2744ea8d3217c98a52cec550a4dd3f17ca1334a2942668c935cc73d8ad2448a4acd7324ae3344ea851b7719a2fb7a3270e334bb9f9bf2acc9b185dcfd4249d3f334a1d6a7c35e4689a7e939859bd4cac9421d9373389fb35454870a55c2c4867aa2d969a257450a1c394f9f99757cf5051294de2a0ce8a4c5294fcbe4a537669434dc489d24e95e1c66a0a8a95a42abc9ea2b632de5bda3de9275bf0e1935d61f0a17666c84915a6b25bdbd2a6b7e1ca2b0f593c945484cd578a124f6f566c74dbf89e8ba56b6485575210992b67acd27e94c550509d2f94242932168a12667a242c92e8429329f668855f4cd56d36eacb042d293d8752ecad9188d27c9559b346695a9109f2ec91668ba46aba5ec549fa6291a2a1386721b659761)))))
(br 87
(k 0 0 0x0)
(br 76
(br 181 (k 5 10 0xcf304255275594613f271dd965bb349396ebb11e4892e5191f5db6cd7) (br 174 (k 7 14 0x9128c5b98f151354c52b8d95a2dd97211ae5996e6792b15659c6d4d13ecb2dd8e9d08f4e93d274854d4c4d149ac5636a6ac227d6e56aec4f97629523638892945b2ad6e2b59ecd07b25cab9a836d9b4f95919eeea99634782a1626f4758c63b529f2ed672de2ac1) (br 195 (k 5 9 0x18ed532c53e7a8295b1b5346399e5bb349a93a8299a4151ac10bb27d55638bb32e9f15) (br 202 (k 6 13 0x8aa42304bb4d2342ec8d123a7c6d4d90cf42ea5b535379a9354f48ad692ab8a4231d37a7b346692ead) (k 8 19 0x17663c54ad274a68b751d379a8610c4912c8a116e794aae2cd09d6ab1a5699666889966b39973d2b4cd41637210ab4e99ac1033cf54d2b4295555348d6a9475352b8d9e4912cf639090a0d75d9666795a29b3d515058d846b5597214e8cf2ec970bbbaa36c78a8db2ec4ae3688b1c95a7e9ba86cb6686351a4eafb054543553aa6cd467b35834f0bb244a39090a197214e8cb2ea33b1d1b50e2a32d436689bc84950974ea9a66cd549608bb2b4a2a74a68b74de6a18431244b24aae2cd2365699b2129a66b06f3bf067b34c14566a2c6cd304b2334c14aae255d1b304ad3364258d3f305152ceab9635d69a5355941637210c19a9648aa7f711968a90a6698295a7ec4518c158d8e31d66246a2a56d544576305b633d4713d6aa86c76594747d0b6b863c54ad2749aa2695a6ecd13a66b0432cb79e95a66c86f3a3)))))
(br 62 (br 181 (k 5 12 0x51b3c9f15a42a424b93a88982ab2ccb72ecae982d7) (br 188 (k 6 12 0x12105ec85156a982c733c908c19bb5c35cb7a685d8d921108bb2a63daca3ccd46f334ab608ab2ccb72ecd756d74c9) (k 8 19 0x8dc848895ad91158d90a6ab1c4db04ab182b31219eaaa9a8d546e2a09d6acf5352371563aeccd1639e99a46d351e64260b6c66ad235e2acf0a3484cd8d891a429aa2a66c6e9a53446e9acd108d9b08cd364ba1aea32acb32eccf478b38bec7364cd2ec8db5d0a1e44f59a8ac6c5590a9d192d733d6e16e5db355a07b54d2f355554d2dc9d1bcab1768d335835d1151dc9f519b26088ac6c8523e91a56a1a2ad53058e3059e484c16d91b135454cd8dd345359a2119a6cd845d22a9aa144f58e325aeb719e6bab45d96e16e972ae6a6693ac1aee8c35db2909826695622a9ab5d7659898a5642c6c9ea868ab54c163915678b70d751d63216bb8a8b32dc8f33d9b1b2b45da6a5b99ac1aee546398218cc7305466691531d7659911305b633515678cf0854e93d36e4227ac733d9b1b2b4988b2a5cb11be6a66b06bb87))) (k 7 12 0x2b44accea3a8c9730495a224ad236a89dcad82c72ec4de7e3c91f60a86db182305113666e41b5c536428a99a0ce56b642fc8433b370e1dd3735cbb31c9bb3479ba8675bcd550ec64d4ad235155345f335822573726e279de7ecb))))))))
(br 138
(br 109
(br 94 (k 6 11 0x4951b14e55a4a16664c95468daec50d463249183a36d909720d4e64859a9c915d8c95c8694bc8d10cc94ed0b1933f51962df) (br 143 (k 5 8 0x127334d923660b1c60a36bb0a9d353d132cd8d89f35d82b517563976a7) (br 101 (k 7 14 0x29cb31ccb11e42368d2ae8eb8aaa29d256b906c70df5396652a448d93f1e5bea30c95594a1fd4b28cc7538c737848a9dbed91be21d3e13353be9226b89f1649135e9a2eb04928a3539be11b5994a4c94e8d0fe3794e6093258aad3e182a6c846d1664a94a79488995ac6f2372537d06cd) (br 108 (k 7 12 0x14e47d8c64dd53fa1a8c2fcb90fea74f8a0cfe8e14648a9cbf648a352c28d3e64cfc795ac1c20c91122c9538914d88329d3e29d0b518a327d7244d76df1072fd135a8fa27cbb6fc6c23459308ba26c913e9be2fc46a7d6ac1) (br 66 (k 7 13 0x54d252cec9a4a0e8559345b4d1b46b9465d26a92e345d9bf7d24a4966e8d1829b9be494c137c41b7741106d09bec3cbc4fd1b5a56a5198e60d4e9a9a8a6aa6535451bf552c94d5156936e65210c1a0e15bd5f51b3b08d176bb81) (k 8 18 0x14315b50dbe51cdc83d2c9e90737c633f1771b24a5c53566afa9e866521a093e97d3437e9a6d0da22a42cd11b48ad290cf73a49492e6466dd46fa869795466aa69ac6c6355346a6a4853566b07722653d33483a8697a36c72ec2449f2ed26df0935da3c2557d4699ac1188489065db348dac73d08349d3448977534bc7f3b19a1aec163976304bb28dbe2ee36106499215c68231cc1a9a5f4d1746f9b482906204954869abea344fa8297b36764d2c285aa6a1a0e8d98d2429aaa63049949b34c4a4abaa373d9de0444d0b6f8bb28e4a83a362057119a479be5d1766fdd41153566935268ba3e8592ed1a992aab8afa9ec9676690df9ba3658d750a3b1a64b1946a39af1b23c8da4ec131c25cb1cdd3eb8aaa64b7e7677))))))
(br 99
(br 93 (k 8 18 0x3ed343d132cd57459d219dabe2433b5ceae659871254c627572dccba9a8ea594b858aec4cc3aaf5352d0b97a3e6709da83252dc559366b92f2f356260a39d95713538a699b3b5991329c7b18c93276b3ad897c4cb3a9a961aa97c4cb917a9da9c5ba6cb3918b38589921461dbe9295b1aaa64ca35973f03788e41c4c5ea772342dbe25e6fc4d2347d6e14241b7c468d299658408a244a0c69234976aa7459dbe5a8a3d349d408b51f59d5f4cd0b3ced1fa6a07325e891906df10ab519b41c285aa9b991325ae148151cbda9842ad4419425ab7e6a44c5997e931bebd1be29a0a4cb2ebb1b) (br 107 (k 6 10 0x83494418c14fe464fe86284831be96cb06f49596ab14e5a8a728cb59d90627e4e9828d658b5495571322649596495471b0c127526575964955632e370b) (br 79 (k 7 15 0xb6239429b2fca5a162848d24ea61bd4b16c43a189d2bd06cb17e0de8d15e8365a8c42cbf519a360d06a1aac509962ac622fcabd497b52f36c68cd1f6e232c8619651dcd4b25c42946ab0a3b9a964b957a912f486ab9b146349aa8296f8d24aaba5f479f8a320ccb17a42aad474e8a324ccb60c4cbd85f2fd4faea7eb3a8a18ca54a51316a6f8fa93132831eca197f0b24a4ca8c669be4cb2eff1b) (k 8 17 0xb529d2557b324ec8ca9d0d3b14bba93b130a73049b2fc4d92a7b28e1642d660ec6c9425ea6c5198c6b0ce219827320cba93a60a4c2f53610cc139907932ce26164579824eb0f5d246a5a9a8fc84bd13a57a0c92aa69aa859664cbaa5e5193a579830b2e250b2efe8da443991b499662ce261bd961270b28c732cebe47c2a69ba19432ad7f0b2768da96518d63995646d5749c4c37885d3543538538a65b1bcab9294346c5b6fb2cce094b2caf2f6ba3651fb3981a9c6d4b4ec4ec4d0747))))
(br 94 (br 108 (k 4 8 0x1ae7d29cbb0a735c835da1689a36df) (br 95 (k 0 0 0x0) (br 107 (k 5 8 0x485354fc5389329e7e9aa42cb0dfb3af631963276429a88d0d67ebb) (k 8 19 0xa11e48527e439bc3c93a5290aa71768d9252dd3e42d2346cee1771b0de9d599234ed0b09a40d554719ca2946988f2bb17644d0b4ed814dd46c99f93b2c513cc89f2dcb32ec598a75d8a72ed933fc78379241245d97cb7aeb6285675613570a2751b2aaa38ce44d764bca364cfef644c9ba7a9fc8d3bb8889cfd431671b1470bb384f90a41b2c41922b328c979424faee6a0a75d90b2ed933f61c6790b7c2ce3651a16af)))) (br 89 (k 7 12 0x4d44ed76938bb8da4c770bb8da4690c7caf13a9f93f93a3626a6f14ca70f2168aaa6a649d5d8bb5788d13abb24582cb122aa8af64b3c9f8cb5ecbb0bb1bd973f91865d1cbb8d841e6acb8985adc567555471472b94e9aaee7615eaa9772327665c4e42df) (k 8 18 0x28d1f24d1332cdf1be9da27470c165a4458c5085b25d579d92651cfe26aea861069b2ee3625d87858cd1874693a55992951555659a3369a591be929b4578836f8913053253cd46f95e2845195e89aae7f71113be8662fa4a5b9569ad7596304d924c9b2ac60b2d0b6b8609b25dc6d135f9131321849929d1a29c991b4ca2ecaf6484c95ea19a906cba9a7c8988337ccf2fc41c4e8e106cb2dec632d2237cb52759228cbf176578df49906264929326fced46cb0a7265251765195ec920d975317657841dcca36f9ae5fc2c55cc16f8c158d7e1be8d2ad97134f8cd2bcdf27e6f97357c2d5348cee13d9d9aebb37ccf1be4ed7e678bb33d5f0b0bf5d94d575be6cc4d0321)))))
(br 141
(br 111
(br 89 (k 8 18 0x6fc49ed5a163494a4e91e5c5767b7932f6526ab3a936f16e6397aa4863a0ecf5b05acd527cba263cad63d28a5a9825917761cb759e6a5e9d492935485068988da486258e762749dad4d225d5b20d5e6597aad0b7418bd4b89312f5b5bec69f2cabcac79b1b69a9aa2ba4e638af5253b2f5114b8a4d0d072d890a8b6529341624d5af85ca4a792d4a196cb3a8659d8e83cd8830bd90abaa4d3c31d26d1d6f0f470b55152163b3653c566bf5b59c9096a83a3aec908c7669aa5ce8a33521418ca32cbd3c96b2b) (k 8 14 0x20e47ad4c12f425d3e67ab423d3e444836397b630b124d2a24c834f8b10794867a92ae58e05d4453a42963454857acb0b3dfd3e9f9ec638c727d963d9070b113648ee6b85ba8e959592b1ae339cc932fe64a571361c958f644a0d3e07b49a16a39ae95ad4a3ae4b763a6c4c8fa2d50b5691a26c9921c832626358c20cda44a4c7b14323638a2a74af2857a53c9b32c9316f130b530626474faec16a3da62831cd134f8a158c832962d9069f4992e27c5a97a8351ca3cad8e15a5aa4d9e1311ec9941cac63c4d76db))
(br 108
(k 7 16 0x29a52a0e5fc853f4d4d72fa66a7a4fd2b29363a6b1c2b7269d94d4fd9adb0cd4f8ea488cda38cd95a544a82495a88aed4b2424ab342e95b419e9415a511b28952f453e9ac76a84ae9a66a7b41829f42d65c9069fa7c419fdb68592b0952e60e4ad06db519365595e36d765b89f2edaeb5)
(br 102 (br 109 (k 7 15 0x11f58d7951d0b4f4a3aea8fa16a697933e7a82a64484a34ca0aa2dac6593d4a69222d74a28cf135334f129959765305af1b4f2669a5364282a6a20b49ae9f45ad3e5d84fc6731f02cb6747d29b491633ba392b6792b2b4832ec509063c98e451f65285c9459a0e2ce7688a3eb5) (k 8 18 0x14da38931de4227e52a342c305074faac49d5629a50a234751cac3592341a22838f68596324d8342c5fd1d2b51b1c958a351d0b24c83ad58eaf26aa48af24d5b47ec60c3251f4b5a394749caf24cb54445ac7e5612695a167b41d8eb314617e7d1272559863cacb35583ba768f8fa8892eb319cab56adc898a344e6a47e4256c4b8bf131ac94a8eada4683049d6e9250a8e88cac5ac7d8e3187d23eb515f2531d66bb2564ad81638c6e7d6658eea9092b2b7455d42875b41947468f285c95052429fcf4a6b0abeaea9e95919e8a32a0a3ce1c9f945959456153d41643793089f19c4d125468b348d06828c72ccf261ae89fa0e6724a4da795b47d3d4145995a5d8acd6e572510b47cce26d3ca612341b1c509069f4cb2c44e563ba160ce5798e3b8b32b55823e4b2b598b52ad5acf)) (br 96 (br 62 (k 6 12 0xbb0ad2756aa0cd44aaae42d742ee9abcab22155a2af354a4a3cacadaaf434fd8f0ad2ed27732ca58a1618e934695749216bb25) (k 8 19 0x1b4ad2741d52a32eba5693b45354c2a6a2beba56c154d11a2544aa3549a284ba93454e8a493b45be89092a1ea349d5f60a256b1d6d4714765ae649c16ba12e559229d9aa644acd7a692156d4d44d5a4d54dc689151d8f2b54d55cb2a148296e67abeba36cc718e5b99f5b08d2753e2c92295a2ad460692c3aca90a0a2ecbf1146b976792566bad4a383a9ae566a79356d23a1947a294353e0a9fa528d2d6114855f8c25a9430af57e8f2b4a5494fd1a3d0c727e86948596f34753d6395a424a68aa4a7e4dae949214a4b0f8d1b66390ac6e643a93e9517e3c8db184a2a7e2bc535346846b1d494fcdb26d744aa66fa5bcbb2d49756427d6542e8e526565d92325daf5d2b6948cba3d149092e2d1434fd53aea8a27f1a1848549e565d9ae8da68db2052148c4295ebf4145d8c2ab1b69717e679b6235964519e6dad55b25)) (br 90 (k 8 15 0x992ba9f2232b07b23c9949a228facc5366a5fcb944e7a9285350e3f92e834968a51d1f908bf2cebadb11115aa147db695a46d712b35cf64f49d24c4867a4e8f5322748d1ed2e5b88126a9ea4a7b0a141ab692d1424d3f3d99c26c844da3e95add7613b45494516cf3d41cb727b69939255a41213da0e4d28e5d1b68abaad34d1f4ada52a3a4b354285999f2b163416ea95a9a5dccf5364a33a0ea38b4a6283cd4a6b134542d942ed4735e4a2f8ee5bd5c26ccf2ce56a3abebac7) (br 87 (k 5 7 0x16e90a76c7026e4295acd7e1852728e85a14574c242c858f25) (br 162 (k 7 14 0x10a634914eb5a4ad63a6abac71762cc9f2342c51ac7325224b8bb11a9125cf22b64ad34971750a1261e4871750659922c74e84ed1ccf18e2e8f24e92b3d51a645345d638b3292db17da6a7a5f4914eace50b1d32530795d883284972643595a4793231ca15faed222ec791a4973089fc84db2f42f4a6c711a994284b985272ec4b97648a6463a164ca154725) (k 8 15 0x28e4f984912344d9f42467a82d2ca3a974d1961748d1f5275d05bd364a6a91a8515d2164abd2ba92a826d98e3c8db102794c85691a990c72cd0664c959629aadd04535334f8f95d1575be9a9fc949ab550a12e529669fc956b5eaec5997a2ba7925cbb29a604ee65984b291a85a142164abd63a8c2cd322cf3d5650529a4c8996a4a741049cf54d415335d15d4cd3d8e2ca82a6abc851a4d49034a4a6433a16bac73ea7455dad9ea0a2b2990992b53a15a8530cd54d18e4999705aead60995da9b3d0b5aee7b7527b651594cd7424ccbaec169f69))))))))
(br 147
(br 109 (br 158 (k 6 14 0x1be50a3eb50b4dc5174867650a928f96360cb3d5b3464d5f56905a6b642936366a8a2c6df47d6a5d95b6ce1c4eccb47d9a3368641cdf4bd436c99c4994659a873f) (k 8 16 0x54e7ea71bd171e4569432ce7e50c7f1cc8333b7c9fb56ba8f2b51be3caec4ae7ebab1c6f8dfbe94354eba28c6fafb2b2ed47a6b04b8af2a09be526d2908ada3f2b5fcb0a9b47a28c1966ada8f3f1e4b5a8363c694747c6c976ada8f3f12eb4b0563c28b1a574154c9f8f260a93451be53da6fa2e2b1d6ccf47eea2533b5c52163cada8294a8f490f25267eb1b64c39831faa9296e4a6d258f27e3caaad9aeb342eb65605476f94d2b582306ba29ac132cdf9093b56ccf63c60c7c5a6b68fc459a15d58d474314e8bac6cb37d3f29b110dfa6aaabeb05b30513f30656bdad6b1a765fafe5768608d1e5bec12ec9729aaead4b1a866096ac718d515219d963a48c151622cdad95b678c71756fad46faec5754d9095d63b06cb25)) (br 145 (k 6 16 0x182cb2fc6599e6f95681122649569505da9d176599e29a9156c832b5632ed835e49f977454a5be4a582b30b14bcd56faf44f56f1975baa945948b328ab1b2d2203da9eb6cb1aa97acd672fd76c7) (br 101 (k 8 14 0x13256cf4b75f54d54d2b14b4f6aaa389d4fe5645c58a7b4352ca5cadbf451534ae8abb22e4953d2f54d9d85ea9b259588285dc14f264ced2b6fc8414ea1956b3a495b252a3d154d50e7e2ac83908a328eadd0d5f8b91f58d47a993f1b4a09bec72b717a58b34954d4fc41985598a749a2f5b1669f94557555416b76f47e56cd0f214b8b94f21242df31e0a29a668ccc091d3750e4a2342651a63d2d5f4dca591e8a2a639a87051e4ca2cc9293ec755b0429c53c154b0c14aa065627ca992651a9e421cc931425594ca19575d20d8e4fd214adbe485054f62ed9) (k 7 15 0x2cccf15e67946cd27e24aab5b8a1cfc9d4c8b1c954327c534f65ba868f95eb360969889696a925264cf14d57a22b351b1cd91822c541668b159547a2860c8479275aadf09d94649aea9f90a2e22e4451f28e56cd598b32c6bf47c58d3f92cad8e3049fa2e4164260a8ab34dc2cca3a28b36acadbebb))))
(br 108
(k 8 18 0x14b49b2ca326a94a6e9d893b193758d46db25e4dd2966d892352f6dd0c669ab2b12ba29ab0b0bd9aaba36c952f67a4de0b13276958a33da164ad175d91729d2b142c765c8c9e95a6697a3545bd352f37d8e4ec8b9be8322e539be931066383051a429bc834f8eea32766688d3254eaea9f630793254e29ed6aea9e4ee2f53658a0ced2f5e56b574a72d5561ae5ea8c6bb1c3691a3ea7a58d7519b3f6397abb11a182c7a096aab918bf2eca6b2c1f4b5a6b34a0a9eae96a61f43452aa2ed4fa6b545da7f6b19666b7e56274ad2ea37cba1025eaedaa56cf4659766f95b5d335358994137cb51be5d97e11acb41cdf63818459659bf4d4ab342b5bed58593f07d6094631d4729d974d25665937499065d5464f626df13d5359264d5a4f828e7eb1cf531d48ea2273f4dd9b07146a993f66cbdb721)
(br 144
(br 111 (k 8 16 0x2ca65d342c66a9ba62bd27a6597a45d2faa94b42e8e2046d2f5ae29b2595e1c15a6bced2342d260b3d0a0b3b48cee2b59d5750a6587d19642aec9ed544f54d1f58e36902d73cdd45e9374bca5b0697c2c499966dcec98cac9ec4f0e126afc4c83276cb2ecdb45d374beea671960cf49b6cbd334cb52c92b0aa2cac9299a5ea6b13ad8a6ced4b1672ba38a497b135aca4d2c5ec8e7a12689a473d3349da934d30691d16173f1b629d9636d2b2dcee27ca71e4234975693e4dd6a9db6c4f9b6bb08da2a7f0b498770cba394d5dcec65cad6626295aae5367625c799ad6ccb1ab0b8985dd6d0b91b0420d964ad0b5188342c9f5d92620abb08e47ace9b94f2b5984ed6665d6c599773d42e46af) (br 102 (k 8 15 0x2ac834f94f0b4f424a9f2ccc24ed233794e8babc29d5e8bd2c4f9660ce57a7c914ad1b3f10512b2468223505539334d658598a54fd974d4d65e106cb2acb30b1aad3fadcac55946ab996579670b92846b2cab2cd1348e0ec70871ac8f29ca6982b313792a2e6d468a745cca4185054fa68ce9fb2c27596428ce9fcbc21a1633c958ebb083b1c672eec621689966bb28d821470b24cab2ed5ebf226494c195b3c24a60a5eb7a8b4942d0a3b854c7346cfc0c44346a0a41b1d961769fc9492b04cb49a3edb) (br 93 (k 7 15 0x47c2ba929f46f265261b48d4295e8fafc1b5025693a2051acb24b17089934929b69aae88d6593a9f0935253b4fe4a8fa5edb23e5e8a7a833d2350520a3791b5d2f4b196e5d5634fe9e4153da0d35961f41f67a9d0f29fe348f846906cb47e7a611654d47dc6a14bd2eab1a7e0fa792753fa089d53d35aa32c854d55d2f65e58c8917cb1a5ca52de9e9122f94a670b1a3596b30cbaddd4a68cb9ecfe4ac7) (br 90 (k 6 15 0x36c4993b55ceea31aeabcfc5f96eaf0c112657a3e5310b44d826724a7ba691348eae10a49a3f4d4c892a165e35e0e5b93a16691a27072de7ac7) (br 87 (k 6 12 0x59895c953b52d96919bca695a59a9d172dccf1054f6765b8a6af33b5d50759d4e09f1761629e576f6045be575d2169fcf4bd92a2ec7) (k 8 19 0x27aca8592342eaed295724677ae8774ba8c899491324f92acb51d2c525b65b9ae495961974742e9b3f14da5b16122935245b2f483ad94713e5b2c69f91c469bc898d727e0e504995769a9796f4b658b713e6b907135594d16f3d29a163506af3d4152f494a5d34c224a4fe8b4d2f50a2448339b2e760e68319713599413055d27eada26b193f0715b4f62635e2e9d93d56e7f2515b92cbdb623e98a7f0714e46af2aeb052f3549eade2449f19cc1a394758c9f35e7628cb397c961658ca6b1283cf4cf42ca6a7a82dc483aae97b5e4632d05594bd57442a7e50696516bb4d0d53989edb90ac0945524cf306ba197630c4d2571b2a8f5d4fe9a2953f5ec9656c7))))))
(br 102 (k 7 16 0x4f57b4ec4fd6cc709f4ed6a29ec644cb2339114ecea146a15253b5693daaa8edb2764ed492b694c45b6b313b445b61e4af445672b2529ec8c4f9225693d56c755552b297474689eaaa9151d2b3cb2c94a46959b70b) (br 96 (k 6 12 0x15a4ed116d8a4b6d3bb199613f1332d4b36d765754595d6d4d12352ebaa6a6b2920a6d996a6abaa594d576574728b0b) (br 90 (k 6 11 0x2462bd574ed5aa6cd4236b694c94a1a463b95eab91352d0b88cf45d488b6d0b9e92bc6e0495a4642e9a4e84d676db5691142d239ed142b77349a46858ee9595f5d) (br 162 (br 78 (k 4 8 0x918de9ba8d3d25495a16205764db2497) (k 8 19 0xc925e52ad92ba395dc09473386446942a6da41946d964588ea349b75d2051a9e92a26e5756d7a214752bc6da34652692b42cce910b310b4dcaea3c1b76b3aea9e8c456a6a4a97aae8bdb495d188b124b5d2bc2cabb8d24abd15e3b966ad2924acf5223d17a4f9665346728e85862856d95bb3a7a4917a2b50a48cb34b8ad649544092a568baa6a7a6125650d0baf8b3238cb564954f6469b9472d93d32850a44de28d3d36c95649233254735d2e6d)) (k 5 9 0x7927cc9123c4aea8d26ebd0bb51cf33553489c152b)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, false), (132, false), (140, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1.main
