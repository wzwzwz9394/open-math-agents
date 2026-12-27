import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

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
    ClosedState 113 238 (0x40010800000000000000000000000000, 0x41040041207e4104104000000000000000000000) ∧
    ClosedState 113 238 (0x840010000800000000000000000000000, 0x41207e4924104000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 164
(br 74
(br 131
(br 108 (k 6 10 0xd352d5512ba2b0aaaa4f3943cbad04234a1699850f61e21e5f95250dd6832925e9f85f9870b56d1f95a3645d1ba088b9872b43e7305) (br 148 (br 160 (k 6 15 0x1634ec908cf97db4458fb4d5f4448871a526678938a53a34cbf609a542c47d5c872fd52274af13aa90e69150dd46db1eb585b946339a43f4ec4d69477304af679754753ab51125097ed5) (k 6 13 0xdb42cbe93a608bd46814a755d1fc9350839a750b5ab4c186a9304a225649aa4bd46825ea254a755d24d4206b61aa65ad77baace8ea5e9d2fca927655a365fa5e6db3d6b0f)) (br 133 (k 6 10 0x14b054d557e2756b2124299a5ed35145d5551561ca74b590d042d6aa69a9614ad330955296a21bf5516b4b2a53b3908ece6a2d0890a3aa0ad4d54e91305) (br 103 (k 6 13 0xa8951a58ab4851b268ab9a53ab513351d16339465794a2fb352429d5a91b4123646cd2529aa23d6a46e3e60926bf0c35ac97ccc4ed066a576730f0db46c595a9ab05) (k 7 15 0xd343c3fcc341050c242f4a99a9a6824192e1526ad06429c9134bd2b49d1b4850921290873415a895d4c4d627774eca9ce461cbe1e0975096b3522e95a4287ce5a69d1a625f0f34d3a19669a7642891565a9aa34c97126bf23b0f2d505308b5304994e5091aa60a4ea234d0f414ea52c4ee1f754152129687ce509296a94e89391ab4abe8dafc5291a84b4c2ab332654f9aa130f415131f)))))
(br 137
(br 149 (k 7 11 0x294c117e879226f8bf609a65a8c1354b54eccc17ab31eeaa34c8dc285093ab33056a6a8c72d60b0b1556b56d5c67217e69acc69a24879a65ea94c19ab0a25e9bb5651acc5fa8f3f22429d8e59a960ad9) (br 95 (k 7 14 0x2cd12309165598622cc33a8df116c149c7c2cc93639371d493479fe6a9570b033aad0b10a8ba8cb330d525e475225aa4b89360859c6c39cdc8f5ab3c24c8d98e7f91e9916667aacbd2a42ced24ba866ac285992e67cd5859c8b30a359a7e4ba860ad9) (k 7 15 0x1a4bd2d4cf3044151d616726094154a129d23b8d13a1e982750294dc455066a84b0a2860ad90549aa6796f69558a20bd55ea573aa9a9585351b28599eaba09414751a13253a12998a335235414761e0f45150509235a633cb782a248599e36452c2ccf19eb093ab5a0844c7d0b142d9699354e45ab3c97b6454e6a8ea131f87852c7ccf3660a77)))
(br 143
(br 95 (k 7 12 0xc72bcd537cff26e8b9be24eb30f66fa4d8e12eb36a9ff0b1b2252d9879fe2ce164999eab0ff59a9687ccc43cdf39a1642ccf559aac31535599e4fc9733d862972949d37859ff1b085a5f1743d8e24cd97f9be37cc12d4e6d3) (br 149 (k 6 14 0x20655d2ca5c84063dbd4353d53b4c5d5f46e5e11252c5d1b40e96d315e379566196e6996b05089294b5829830f) (br 167 (k 6 11 0x17518564d3fa59394257546d21b4b4c615a56756d90a8a81a7e40d3b9ac149a86999661cd50b426ea58d3340e962de0b0f) (k 8 15 0x252d3266a5c3c55a368188d555a64248d87e146796e6ac145a5a64ed3340c99d2e1e354b72960a2367f07b34a129d5a8aaaac424a26fb4caaafab4929426970f0d355a1e8d09d224916a94b05252545293f94e0f6694ead70a9b121565a64bebe2dcd330c4cad60a46d0b4161e77069a171737d33424be96b592fab49a6899babe425454d4c3a1694a13758797d515090a16e591c2afa3a96aa2aa31d4a489a58752a25926a3bb648929a9fc260b61))))
(br 149 (br 133 (br 130 (k 5 14 0xc714a4e912af18e69afc5bcea398fe449226c93a458ab1cc9d69a06b330cb5) (br 144 (k 3 4 0x15550452aaad3166b5) (k 6 15 0x87afab49539b9a785515412d49995e6fb546f9534ce22a08b8a824f84a539128a2870a5a8c137dabad1be39986599095052969cbc9b893acd3330d7f830c387a8231d275f8c12cd6adb))) (k 7 14 0x45c8b89ca969387a0688a428d8db52d394853b330c16996a2ccc35f8c327f4b4be1e15e6093a44c3db688a3a9090f445217fa0643d411a635682898dca416652a8541234284d35997e61c162e4d459c14ff8da4e6f94b29755644285515066aaacbc2feb70587a06d9)) (br 95 (k 6 14 0x26cab49c67b6cd9266d307552e3a52e521266dc3cd58b88f938b59ab2949e66252c73fda70b0579566a97ab3449a630aa23a8a32cd9e33e664d5b31b) (br 77 (k 6 14 0x2d4a787a228ea5e36cd32d62e34dff2924234cb58bccd1b0b314ebd166c74b830af5063051a2f4a52cd56828c72cc4c8b284b056b0b0ab2cd525288323582cf23699a52d9) (br 68 (k 7 12 0x4756926b41266c2d54512126f9353fcd5a08cf36533616aa4a4cf364a91e8a297057accdb85a067f8af29ca5364bd87a3431c9f2cc57af4cf858bd6161e6f9feab2363666a908a0a6b174cca794b4c6c9326a96f05) (k 8 15 0x1a6971eca51a6c11b3692673f33c23b695361667a664e5354cd2f49db2534d54d65220a46ebaa6c24bea8b3919e8da1f354452710585a8f1d11145eea5d6baa69aa8ea6b29b090b33d33544d91aa9aca4a3a66a893530541949b361d4904426a26c9171451d948879054eaa30b216cf1175090f42d1a5aca48da0ad9a7e144d62e88a4e51e3a5d53594860aeea6c2d334fc8ba172925e8da0ad933c5b97a5a92e3d98242eee5449d366d29f99e2f2822891a1456987a0a5a8d343d052d45e0b252998a1415b2678769f73))))))))
(br 62
(br 80
(br 131
(k 7 14 0xd307749e2640c772a50e51a745290f535ad4ece44d5094e57e4d53f8293397c7c9795529445e5687c16722370511b82d94674975760a752a7558ea12d92568fa4e99a5e214a52d44bd8e4b9bf059cc2c95ab655a4e859b61469797ec087231354a509234ad4a9a099217f352945b98e8fad61f29)
(br 137
(br 95 (k 6 12 0x3d916558ea6188b9fec749c7c499fe8b8da3b9160ea932948d638c736d5654aec2ccbb22c6fa4cd3639564cd417f9ab0b0c725d3f828312a4ea2a50ad9) (br 149 (k 7 14 0x8299289294528a69bfa159484a74428ea28d663694b9d13ac696a9a91db2d8471adaec215352d4a526b5b5dd44bb9aa3fd6643c85368b524d4a9fccc205661ed0a1ecea5a94a4bc4fb1e0a6ac2c4752d3ab4a42846cfe0a595054b54ad9) (br 185 (k 6 9 0x2ed0b364a91b2858db1b4a95d992214a53553563a2443c7f37d762a6162a5b277216a39b2998d95290ba6a7e53) (br 68 (k 7 11 0x2668fa8f350bb9a95451d3356e6a7523e3add49aa226ca94275766496e55c14d52128e96b504a0a1f335366a4b4adcd6ea5a52d17693cd49ab1a96924d9528a6aecdb2ac9f0ea9aa3ab332cc9829ab61) (br 41 (k 4 7 0x2d4a9176498ea6ca941529db0d34499b33f) (br 176 (k 6 15 0xb721225c84acea2bb42c8294ac69aa930391a6a2a70a6c7d472085d9925b9de0a1a4551056a429aa9d0d228d52529d4ba9531de0ad91b6858a9144b52edbd685934b897b4a9a4ce7e3694a295b21d) (k 5 12 0xaf9a6b325d4d2949f8ae3a94a295262ecff1f51c69a833316a52c2c8290a52b64d5)))))))
(br 143
(br 95 (k 6 13 0x1172a499a36b30d529505448ab5d8b73f85dc15b2291521bf052d4d5598bb4ccc31388628a7e2cd1718c9f3d9350dfa9c1529369344b87f1d4d9598c6368852d47f4593e71) (br 147 (k 0 0 0x0) (br 130 (br 136 (k 4 11 0x45e7695a36bb55d3f43c9737c9f) (br 70 (k 2 2 0x36491) (k 6 15 0x55d3f54481a872d4d5090b337d0345d766a895acd8e64986559475a94b531664f9511d5a19aa3a46d3f848489feb34fc97295361beb340c9f44dfc5b98655976294ab1d8932edd754d0f2acbe77))) (k 5 11 0xb5206b356c9cda53f0bb30da65a9923feaa54d69a590b4ed1b9b8a716e64a24d92e861c2d0f2f))))
(br 149 (br 130 (br 133 (k 4 5 0x5348929484a5a45a06b3) (br 163 (k 1 1 0x117) (k 6 15 0x51976c1a72b32962e81a1ed90bf22eb36ca24475b26ade4879fe6ca748ea22a7236599b62ecb1d6e2f65))) (k 7 13 0x12903dc5d274751b9b956a095b4fcb3a5a8c52966ada3628dfe2e8a535652a39556c8d34245d85cbc2ad763f90f498448fe851d469a94b5356161c5552cc756cafc94926539fe8593521451952489d5124a4ff46c89a69372671b237293fc93c2d6629e7e2ec852d54adb)) (k 8 15 0xd9274a712e54a244cc7b4fe2e27f174b60693a1e8d8ff0be368f717b3a8c45cff4edb294a6685d2c23a85216754485a952412249b4b9352d56625d4a14b2949d114751b9fb6c36e2e87a363561642d474a4a7c291b28cdbb990ba7cbc2ec9329c75224d95290b3669a12f1fc9b5dc5d033fc96a5e64d412448d8dc2d669fc140c45993c631b51727cdb2a61642d1137cff45e8e5dd4d4fe663fd0b948aa9d485415b2bf)))))
(br 131
(k 6 13 0x5b91ac116694b24a923e8599e4e9b2849535528231d92065b3d564bd04bf54cd42acb76495543d528508b5598e5f9a664a3e948d32fcc99091aa513a489be6092e46b54678bf6c9ab05)
(br 137
(br 106 (k 4 6 0x2fc5297f41122512342ad3a4692305) (br 96 (k 6 8 0x99a832d1a687c25110b36492e1feb331ca95fd55850cf968a92dc555f9418792d1ed2f505a618ea736cbf2cd9335) (br 84 (k 6 10 0x2ecc736c8891116c8eacad93a90a52afc32c8a505855549ab0a85cb50a4b54aab1563a98e5fa5c0b66cb0b2d52aaa8d) (br 100 (k 5 11 0x1d4414854e9324f926b729425c8b2153e265b663aac6c85d63acc296166c9bebf) (br 72 (k 0 0 0x0) (br 78 (k 4 6 0xc726a364ab96935878378860aa5) (br 82 (k 6 15 0x156510a42ad766f947051763fa3467a174113563585a8cb433e0aa0e646f9766388d4098411a5facd0336c93215763f9162ecbf6f98e491695fa829683d4b5a72125ad9) (k 1 1 0xb3))))))))
(br 143
(br 95 (k 5 10 0xa91a68dacc34d4a829aa2ac7e349b2290428eb2d0a48d54992609aa4d) (k 7 15 0x325551d4d525a699920eb1d426aa4288baeb2d529ab4b0bb4b9564cd3564935425a72f11116e756495242869a6e511a72d3254b21042d1b274debb33cb7166ab5291a2cc97234ab4c92224cab294559b2b3648bb32c8d2acb7245ab05))
(br 155 (br 84 (k 5 9 0xa0a5c8d2fd2d1565fa955519e5597e94cd437cff42d5685) (br 96 (k 5 9 0x1411115996ec92352d13333e2e93a1e81d5412e5faeb515d99e94cd44b91ad5) (br 106 (k 3 4 0x2ac8d29491) (k 6 15 0x55585594851665bc140ce69a5a5b184935d8bb4a4cf5186396cfe2ad0a6ca94414ab52a749110b559b227d6e5f881b64d33fd66c9)))) (br 130 (k 4 8 0x55aec5994ad942c9106f6ca7485b54c9) (br 106 (k 2 3 0x28afc8d) (k 6 15 0x1526cafc991448d34c48b244697e6485fc2d03908c988a5aa519248490953653654a45154144c9b2a14528856491a3665a2ae145f90b4cd9242855a15526cd5487a5a6997e64a5335))))))))
(br 56
(br 80
(br 131 (k 6 10 0x9d0939ca828e8d3415414e8eb0b0aac4c5a966a34eccc498ea4e90b0db4be1e9dc2ca42fd1a4250ad9) (br 137 (k 7 12 0x1dcbf2b6829aa7b1b4a511f24c42aeca7b28a55a53f3a965214d55d53a6cdb41ee7e0e8b52152e192753657e0eabb3653f1766c94eb395d541dc3ae76ca212774e8776c84253a6ca3e77aa8d424cbb4fcd95f8da1b27bb98a64d) (br 143 (k 6 14 0xdf3644ea5226aaa3a9b22372d57d4ba784ea529b1345729f0a11b5d9b32d2ad5f324ee5565643cbc3670ab683653695acc6d2689fcaeab051a631c9734d09499761225edb5553a9b2bf) (br 149 (k 6 15 0x4cc9911b40d6aa28ea2d54535505858c2adab5514753565217e64c14756c9ec5e56a368ea469aa4990b4e94e2fc8728d4b998a2cbcdb52e526cacc3fdb294a673f0b6896ca244353a94b36e52a5) (k 6 11 0x11b09adb28c52a7f050bb4b8f64154a9f869c2d29365332986d252a54fc3b4f1b682b3a2f5961466da0b6d614a76109d85a52499762cdb29b12617b0b3f8755d90b949b2bf)))))
(br 131 (k 6 11 0x84b4d0f23ac94149aa0a6a934529aa294bd424d928ad2514991e857a946d4759233cc9264d93560b6d02750b214d57a244bf23505305ab55) (br 137 (k 6 10 0x105085932a5968a56491a3260b85085cb5113254a3250a5052d6aa0b6d0b30b355a0ad54e982648575564f94e85114d51d57b55) (br 143 (br 170 (k 5 9 0x3546ab04c91339788bc769615649b7d174ccd35fa42bd) (k 7 15 0x5a52d10e52b252114b0512d52932608da5e92d429aa0ab46d7e85648bf324d5828d546e1445cff22e53ca51d17509a59370a524a8ad33253b1d65e25e42828d4648d5154855f8ba43a422fcc982934a283098e2ed232d144c95293a4b4c942855cb5aa0c2a5364993560b6d)) (k 8 15 0x4a414b52ca4d96989fb4cc92fe669d9056dc5d270bf32d7a4cdb663c3c67a1e10b176c945356671b046992a5305353565211aa52149d264d55da666cc0c84869b1c9f2ccbd17b7353c5e9665d978a5438b32f57e6d89d82c2c36e166c8bf32496a42856148ea529790b4517f355e8d3609324d442c922a94494a22b4b2485cb54a0bd87a16ab4b4d34e84d554752951a14a4fafc85aadaa2bc85a94a3274d53660b2b)))))
(br 44
(br 68
(br 131 (k 6 10 0x99304519b6a12826a8a2bf26ac91970f4146aa0a5f135428bda285e9a74546a0a6a934429213254a4a509baa8a17ea5829ab6d) (br 137 (k 7 12 0x4d455215653550514a9aa0a6ad046090a2a94a6ad7452a0a610a942864a148a2a88b9332d52842952a52891a1354b57651922a51b60a6ae145093264905144a9285aa2a4c946935354455e934888d3324c2cb51152850993654b428cb726593854288f99e96a82a5166993260a27f2d144a1415ab6d) (br 143 (br 182 (k 6 14 0xbf324c2bca945291431e5b7514365297450bb2454b051b452982750c9528c93a8bf42af446e5a50a0ad5) (k 7 15 0xc9354514b505092408a14285a294c92e8851448a2a8812460a368d343c41afcc92857a4151a6ae14879921924518509a58ba14ed357c8b9bf3797a42294a1828d434e6e14254992851d48d0a250b557e4b50f3248d2e8c943a423260a4d)) (br 155 (k 8 15 0x484853551d4d5051aa90a0b092528e91d97a435d0c9528aa3690a6117a4a52d41494a0b0b4454a2228da0aa51d46d2f482b5566234d5678d560e742fc993254a132a55086f37d09288da10a5fcb46c944a15e81aa951a1766c92285a946d828a1415aa21442a844449950a9451355050ee14509526493f33d0a368cf2ccea60822d14254d57a25a6097abf285056a93490a22294513270a294c922888a84c9ba8a5364a13244d116caa2840aec912160a2a4da09254a94ea60894a22848a54fe2e8ddd585594855157a42c512228da16a1415ab6d) (k 7 14 0x35521414a730482a422f4a5538db22e81a16a7bb98234d2d4176a3520a648c94fd0a514455e8968a24697abf285056a93425aa5a84d92f4d33250a1b2c91452d5292d295654686ca16a51b60a6ae144fc28e152d528a1324451346d2f6ca594ea2152da285da950b8292d415ab6d)))))
(br 131 (k 6 7 0x9cc2c49ca497c7c858db28e524163e7f0bf2a50a5285b967051b49ad91054be3e52d0585884a1505295b385) (br 137 (k 7 14 0x1514b576499dc549d45291ad914e5d8ea295b37314a368d94ba9a53222518ee959aa2d4d5598a32cf5e29e7e2ed0b24ca7a6db43ab1abc8a52fdb20d551365660b5604a93ab1b615445291ad92a26cea43daa26c8da59cacbfade743646dce8b31b449d353f36436e757e0e83d9b29fafee64d) (br 143 (k 6 11 0x15b4fc5dc59cdd2b534bf8ef3fb68d9234d5c292b26c145d8ae6c95f52e9e5dd4dcb8bb57cee34e561a72b2693741446a9c4d15f0b2f129364889b36d1d85224cd90e8b52f49f17a5aacd3f1b49abf) (br 149 (br 206 (k 5 10 0x17abb29c931d52906a3ab6446b1a3a875a8a66949b2b31b45f9263aa0a415b2a5) (br 182 (k 5 9 0x14a29d6a6aa0a6cacc4454b770d5949b34d0ef3f) (k 6 15 0x4a4be65aec5da0b0b2a2949fc42d5151d291aa9c8297ed9010b5bbcaeca724c75594645775114e49ca4d93d882c2d65545294ccd9599333667e4d))) (k 7 14 0x3fd0322e81a0a54e1eda91a889654a4a8af294a9cd9c2a94949b2365294bc88c0c94bfeee4152f36ee62ec9336536294d52d4519b7731b29b0d585a6694a366c9febfb692906aa73670a42cbb06d85a52bf614d926accb2a6642d3329c9a43d1d42e526cd341b6a7949b33f))))))
(br 38
(br 68
(br 106
(br 130 (k 5 11 0xbb06f20c8d5dacca31374ad76469464f88b27d4e558ab5ba74a1) (br 95 (br 94 (k 0 0 0x0) (br 80 (k 2 3 0x94b1ca3) (br 70 (k 0 0 0x0) (k 5 15 0x2ec671cc7f28cdf59885a268fa658e44d164fcb4010935550451)))) (k 5 9 0x89a56a95049914e1525eaee826f8bb4c946ab13a51855a1c85a8f1328d8e4dc6fd057aa1)))
(br 94
(k 6 12 0x15917e64c854147483c256d19229e22a0a3b5521e21da64a5115f86d97e8d11d5f9448a12d142672f20f4bc8ab2208ba19269d6d8541d4d898c943d076d88b5057e52d5944cdb1744b35)
(br 70
(k 6 11 0xa31cc39aa43991e409566115669a7499206d923a20a52096122045fb24c15052904954399922fd55549d4212812fd4305)
(br 58 (k 5 8 0x16f0528cbb31c4f9b65d8db42c6d27d8ea106f36cb75f90650aa46396ec9) (br 54 (k 5 9 0x5e50950cd4649142feb4adccf6c8ab64977050bb82b0a2fc4caecb7508a36492d1155285) (br 46 (k 6 11 0x102a109325aaeaad524c86daac6da64b70cec750a14429142dd42424913653b051565b8db829661ab24c1) (br 42 (k 6 12 0x9d204910db57a0a204db1cc77558ab5b83d8b6398ee6daacaf2dd0ac9116599021cc671050aa12aac1) (br 96 (k 0 0 0x0) (br 130 (k 5 10 0xa329cab13e819b6c916610e429bcab19d6e37cab29c4fadd929d2ec459665b89f22d0aa1) (br 34 (k 6 8 0x1566d89f40c5797edb42966c908b205564786f20c9f0de298b625ab72ecc6ab42aa413e55a5a855493345) (k 7 15 0x670cea7282649b26f192611430914627cb75f9330bf13cde2d8c62eca741574df55827e16bf1162dc5f19c6354aec19c634caba4fb1d4244ca32fc142b78999e284912a57e5dcd4548c250e145dc25b20f6378e63b9b6ab21667a3eaf206b764a143090b4cd3f33d0747c54a4485a0e8fa649d26a84b650b45)))))))))))
(br 131 (k 7 13 0x878b3a59a73517a81966b5147412825ac2497a0a5fc7c4d487ad5413553b290b517672a0a0a94c2c4a505859d493946408d22e8da468ea6aa0a9321ea5a1221491236aa3aa521095fa149da284f96e40a146d1d44f98640a360ad9) (br 137 (k 6 9 0x998f66ca3f3f05eaed0b3dd6c2ecd93dafc2a8ea82a7e6d07f8d666a88d5416166c8468dabb3657eb3) (br 143 (k 6 12 0x16ab34fc4f888cad662fe9d1d4da2a688caeb64ae7e54c8d4469f0509d1d48736469a0b2b14f855986cacc41566a99a72bad882acd4da788536cbc5a97a4f83aa34b5355669f89fa14dabf) (br 149 (k 7 15 0x6ca14bd17a0ff6d8da4597a81aeeb62d50b356a214eb5514d51d6521164fa146d2068d1d5b20b5355168197b5b42ed27b15b1b65fcce2e88a3a1be49c5e524a636818d54bcdb859173fd030c740d1aa9c2e0a6cacc415b2446673f) (k 6 12 0x214bd20a6d8ff40c82d35935a69e4a4d9c286dc2d334a4d94d81d51abb4a4933657eb30bd1aab38594e356527b2528d9b33f))))))
(br 32
(br 170
(br 68 (br 106 (k 5 8 0x96a0b5111a3a9245ea144e90b0912d5592d5092ea917ec1) (br 94 (k 6 13 0x5651d44422685d055644d7e87a226984b5a65a851a6968d44b91329d164291d4b5826c9d430a82184db5050a36429504eb35) (k 7 15 0xd930509444408c23046db248a12cd43d1829a97484a3a205926082858e909b6ab2bcb31566da1e69942b72ec46b053a551022dccf36c559b6c92ed3b051d48197e63855aec288559dcba378eac72dd4217eb72262ec771ad06ab24d5285))) (k 7 14 0x42d474cc99afc0eb2f4d83112509828bb24c3d9d57f1f1525d88529a669f8f62ec93192755fc4c99a1e8f81b681249529d1aa5e8e4990a94e974649d56610a3a97abb17f1f3dcac2d545505094e8fe3a92f5d5052fe3e27541414931d6170710331ca9428852ccaa214ead9))
(br 194
(br 80 (br 131 (k 3 5 0x8ec2c4163e9d4a4d9) (k 7 15 0x10f3fd0332c6aa0a65c2d474a45fb641d20a4a4f624d053654a9f8ec43c879a7173fe5e96a966da0aa716a2f3171aa99424b58585fc2cfe42cd54990b4e8979b682c2d4e47436d4b17a38a56c82fe46ea4c93654b5d94cdc5a8352d4bc9321ab642cd3b09828d34ad1b3fc4ec2c3515c4ca128286a2fa2469986a79791b059d44393fa526c8ed7f1f)) (br 26 (k 5 14 0x11d034cab3091aa515485427528ecb42f4d584a3a51414528da5e91ac9) (k 7 15 0x10f34c9d0bd42a6a2a94b2d2345e84a52aca9ab246ac143245290b2d426962964282b2c829aaa701d2a481528c9228a2368a5595355e929094554686393252cb50a6a86d234d582cdc41616235a9a89b2948a51b4bd1328d214d513a469ab052f83250f4b644db48505658c9414d553cac3248bcb54a368a55e91a3246d2360a6a85594e5493252cb50b13)))
(br 26 (br 68 (br 230 (k 6 14 0x4b50f34cc91a6969932f485051755057d5754a2aa3a4291136d2f4768a9a8c16aa0b3728a35546ba8a2c2d1b979b690a0a4d57525ad541627b5) (k 8 15 0x51325094bd214146115d52951475aa4768a829353550520a6dd86ee12ea9274c9678d54d582516d3370d332569a5a5e90a0a41442933a2a6a6aa0b772a294a66939be87a0b9328b699bd3c64ccf42569a5a5e90a0b9714535535a594535535978d66da42294c9828d54140a28a6aa6b4b26adb4152165cac504759a90a4d461528d3a29aa82c1c9090a9aa3a6aa0a28d752eb2f4850584897ca4db47521ae8a5215053085e952a71b285a66531bcdf0ea2a90ab292d6aa0b0910a46982548aa529ab5d2a2b484eb254a42a0a618982a47aab06f37d56512346aa432d28ad314a3aa8ac9416560de6fd04679b30907ab49849aa8ad30eac94160fb5)) (br 230 (k 5 10 0xea4e9b23672f134a46c93a1d535354b54146d1b2a55a6579d) (k 6 15 0x34d9511475291d4428ba51b64d352c1d5b3050ba348ea948529d455152856cd04348da4e8351f10a368eace9b2152851d46ccd53a4d57b092161a509545760d35153d1f4ad4e0dbdace5091753ab5))) (k 7 14 0x5a4a56a47b1b49b2fc3a90a52ad2288da20abb3d885976753657f1305a9d46ca154a368a5b4cac4ea523a8a540ca96cc1c64ad2978d35a52d3257e90881a94d5828a354c614444294b69152cf1aac19b8a928d110a134d0a52a8a969aa2760b5b17a3a94a28aa0afaa53249d82da46ab06561ab411aa51285693246dc160e89))))
(br 26
(br 68
(br 137
(br 194 (k 6 10 0x16b14ac90348d414b490aaa8a52159246a0b1706ccb511528a93250a6aa0adf574549824b57a6aa0b09) (br 170 (br 131 (k 3 6 0x1091523a99f3535505) (k 6 15 0x28a826a4c29d29a04915cd19254942851414e9825d1414cd7a849d44259316c8f4e9540c18493a64a04aa2a48a8d1930510955a0ad514d9a8123487a228c12a97a2f4ea1151a6a93342cba90a0b2b)) (br 230 (k 5 12 0x4b4699923264296a9488914552151d2c2a6afab4cd4a094b5055646b542ecab52992469ab05) (br 218 (br 130 (k 3 5 0x6fa82a5324d5) (br 106 (k 3 5 0x63d044251aa0cb4a1) (k 7 15 0x1214451d15464612144813253a0a29da08c92a5032f4c2348a7424612a933504ba25a87ccd09368ea302b4d045e9850b352caa6893c5c9793f339aabaa08c920d5d90a9490a22184c9575215050f528ab75))) (k 5 10 0x851149d0c990a5aa51895065a90a225a6a24b53b752d250a82b2b54649ab05)))))
(br 131 (k 7 14 0x11746d1d33d0b0a13263a9ad2c47e6a94d644a48769a172f266a7a2e849b28e94194a8c84b6c4294b2114a649bf052126f8af424c737d564cd1737d922ad2b4bcdb878bd25290a9485698df8285cac935a593542546425b629642294c93560acb) (br 143 (k 7 12 0x6fa5cb72ad0f324284d33662e858df29e3a2f4a922eb3848649431737ca7176534b0ab37c8b9bf0b46e5a4cd1b6488bc2d1b9b896a971729d3337d0969cbc648615658b94e999bea569c8407f24a0461529ab05) (br 155 (br 130 (k 5 11 0x2cd3f2146c8409fea3c5cdf5d99e50616a5324d5) (br 144 (k 4 8 0x2896d64b0a615a596a955521497) (br 109 (k 4 7 0x4cccf28f1d504a52a2a3cd4528eb29) (br 151 (k 6 9 0x9ab65652566aca4cf2a234e5267c3cff25245d09968d310b0953e230b10b59941425a651884a830b51d071b) (k 7 15 0x4a5334251110343eee51726b4c5d1d22e99c6c4b6a28e917474dfb294e6792d17b0985909596661a7174acff37d0349c6ac2d1d948a725b0b33d332168eca49e42d294cd552ed2c96a6a94935444356172911a6496660a7eb2a8a9ac5d556150f591333655151d2b8b8679ab179aa82064b2e2e49a06a522f35356529385d99f171598bcb6363fc8bd1d518491743e3aa3))))) (k 7 14 0x2acaaa16a09fe8d8855553587cbc4d5556c94e1a71740d0f9991d46d8594d2c559922ad4edb14a42c845d96e6a82964c1443d55504c9978999b39d556962acc96da428281499a525394354cb332453b4e5ec18ab34d462adb6294859085da960a17236849561924ccd969c5d1b40d0fa58a1234c92adb617630a94c93560a2948541642cb)))))
(br 131
(k 6 13 0x2e94652d5584a75510ff43d2f52cd3849d428d3a7f087cd565514852d53a3fce434992a886d8bab55053a3ac2c614b55053a49ca410e9d97a0b1f08551a0ad9)
(br 137
(br 149 (k 5 8 0xd91b2a8a95691b44eaa26cacc5a9aa82db41766cd6cf6a686c9dd051756755) (br 185 (k 5 10 0x6dccca65da176514aada7f5105a9dd2e36a7e9d18e81952d928e6ca66298d91ee7e1ee9b55) (k 7 15 0xa50b5999b33f1aab2d34859b2324d38b8dfb592d998d5619054d612ae899a8ed942e8221535294d52779a5450b2756a17a649a7175acc34cc9ac255d504545768593ab5d49dc27475166d91b2a53be7555)))
(br 143 (k 6 13 0x1855546985e10a9d0bc4315cd917536424b52ad5f324ee5565643cbc468d23a8da6a8a5354528496b05) (br 149 (k 6 9 0x13a5d9556c8b31754e43cbc9f8f62ecd959a8c4d4bd2d566a6a7e2d54adb1474feca4fcb328253a95b305) (br 77 (k 5 8 0x1bc85a529d1467f24c2e94682aec51b64379be8496a2f) (br 41 (br 185 (k 4 6 0x42d4712ea316652a7ec2b6c85a8f05) (k 6 15 0x4752f236858999b3174a51dbbacc979b6a51b3691b697a0b4d1b33f06fa067fddd665dd4a42d65366d24a4d9a68d94167fa90b35190b46e5e829b6414db528d9b4e755516a9493a6ca1385)) (k 3 4 0x20b7362ccb))))))))
(br 20
(br 170 (br 68 (k 7 14 0x12b4dd7341d09444879a614145e4296a7592192a396f1d425b25095444e6667a3e25c832aca12e8bbac841da6c128460956c92a44b3513a2ecb7508ba515354859305152751051569691a82c244ae0b694e9320a35ba84970772e88a46aad5248982d523a8884b9176918ea9244d93a9333666a1565daa569305aabd) (br 108 (k 1 1 0x75) (k 7 15 0x84a5693c1c83a0b0b2160ff3566682a751d8390b2990f4fc82c2e57132264ae16829fc85a8f3712f4e84ea5b2f2eaea16684a760a3fa271f0752cc59c16562cee64d9734dc9b4baec2673f53443102248ba8288eb39592ea7))) (br 182 (k 8 14 0x16752d135a5b21d6caa512e9d0ea9494e6c93b750a53a8922e89ba96bb1fca33691f4ed1429ac22747f2ed365f8bf8f8a9175969dc8ed84bf898774fca55a54d0d36595ad41448106d6c96a5d1254b050b325d3a2cd4d25d4e52b54685294ae5a8392d4452941c59a7eb4a0f75153653a8ba8bac90c2184ba95d0448a84a0a5267a7e47d134fd69baa565f5894a52ba2cb41e8ea2e8bf34ed264c454a20651cb569505070da609225e94abf111b4a82ab0d22231f51d0b5a5292e94a3aa85aa0a20f43a0cfa8c445118502a50815292275484451b60a89) (k 7 13 0x3a902a514a6d1465f8752fe269721636cbf949b3070c933cbb828c19a9414b4a12fc40d3a50c15aa4b496aca90b243253b052287a17e55b54da414ea26e95da4c919250cd4acca4679072bb2b6c8a2cad2f506d30552831924810e43d1526c922751145fb557a89)))
(br 14
(br 68
(br 194
(br 137 (k 6 11 0x354a51590966a2dc4f9b688a42ab4297a4d52152b24216bd2a50a2acb4529922e8da5f84593e65a75ab05) (br 149 (k 5 12 0x10b20ad94a4214bd275216485d2f6aa6a94b4865a275093560a5f20a6db2c979466d99296a0aa7) (br 155 (k 6 15 0xdb4290234872c904942a84511525d1926095214685509b42145d649529691442af437caa288872fcdb50a945f8a350b5440cdb4e8ba369ab05) (k 5 9 0xbf64942851922e9145650a9aaf440d9250a941dc9f4e8ba36c14d5))))
(br 170 (br 94 (k 5 10 0x1a15a65aa083d282c94b642444d9aca153511f2ed0b8b9165388aa09d4a0ab2d5) (k 7 15 0x1933513508a638c2256492d549428504e9146164c8575057a148121c4e9a4228e4516485150c1431c829215796e9d648408ee9d508c960954638c70bc7742542489525d0c750a4248992549d41be229455631cb7508b72860a284915f982d5)) (br 218 (k 7 13 0x34cc94b5052daa2a5a9a9aa324d52760a5f135295b6909a682b2ca0aa6b29755154a3693a5950a145aa294d58291d42c6ada4a533cc1cecdc4296d52a8a9a9aa828a336d2141597070851b6ca4e975528a16a8a53560b13) (br 206 (k 7 14 0xaa3a90b2d325691932f2d296992bf484275922acbf2ed323a9aa52c148f8c2a99464454a10a5ed14752caa3b54a522284a8375486d22364ea94d5678d560cdc2297a3a94a6b66a4b5aa35a852f475294d5b48b494ec9284750492f99653a94d5828d560905306432b0852947a354a2b48bd50875295922fcdb828d35a4a1325214159707) (br 130 (k 5 12 0x55b2422cdb2e84a408811e85d99e65a828b1328127c9228a9442a84d5) (br 106 (k 5 8 0x4f9225e95640d2f2d08b5597e512265b9965197ea1) (k 6 15 0x1070a9364991e9921694230a14509b454a5e5a53f508a22ce97b1295a165a88a53451522892d41e8a45212a2a749085a22b72408a24868250a22a2a945a5073a941252a0a854b75)))))))
(br 131 (k 5 10 0x47d0b36421cdb5550528d3a36d05499b28313a3aa12858bf2a575295b313) (br 149 (k 6 10 0x2e8754a73a4791f4a4ee2d485c2d6c6a97a94d3488a5282905b6882a9c933670aa520a859263a882947854ea2644cbf28f3a6d) (br 137 (k 6 13 0x2943bcfcb294e4ed346f593684eeb48d9264391254a3649d288da07529576773de749fa9b731265d9b2bf13ab48a6a6a7e6c97f55) (br 143 (k 5 10 0x2942d4a5c28a5bfa22aac1434ca6274d94dcbc16b852953f5560a439dc5d9b2bf) (k 6 15 0x146828db4bd6952b52368f6531ab4d2533f554275293652e3685dd45654a4933654a9fe1436ca32984bb6ca3479077312e3654a3da6c5d9b2bf))))))
(br 182
(br 68
(br 130 (k 6 14 0x8f9b2c9156478a247e42256bb36499184390b4510bb36439ae9d502a50ba349023aa8423c9727ca32fcab64976509b4599422e922d5) (br 106 (k 5 7 0x2ac4a557411be25f1f4bcb44ac8fa3713968a2bf16e446261d50e5197ea1) (br 82 (br 136 (k 5 10 0xbf43cd30519845a1165d4291f44c851e8a23a8ff23c8ac9043a0492288baa1) (br 150 (k 6 15 0x129564251d42eaa2c5cdf4ce6e2ad0f6594e6121e81a16b9a8e8d929dc90b4871228f776853fac914992fb4315342d2f6e589c2917bac4c5453389a9690cac4ce26a3a5341) (k 7 15 0x8bd2c59642d343cacb4ab2881cdc9bc3eea13a450343093aba8b4a5a6eba8f43930aba976423ab2464d1426f21998c9a7869c848343cc98ba8a510a2c2aeb6911bc1a6e324a9baaca10b2ee364595fa520e9bdd485b4c83226bf0ea44f4ab2b264341092a1))) (k 8 15 0x32497946d0a5295cb4685294ae5a889b50717a5493225690aa4d9a0899a6ea0c851d649411b54225e5d0a12a4bb1d50467ad2d084b2d05d54c2496a235925a5f8cf47d923253a114391753254c86aa2fabd2a4452564bcbf8fab242e42c92164fd695e9532d17e6da3ea1c290b5552f28495cb467a3f11a2a1464845afc83549422bb21504accb51d13720ca759982b4a7e4fe264a60f7521488a526da5683d1422a5250a3a28612a0941114eea9d957a75))))
(br 137 (k 6 15 0x13f53442aaa828d9528b5274911245d1b5695991f3667e5949da69dc51a220bab31b5692953f13b4d3bea44294a365339f89da6dcc365339fa9a4cd513646997d672b06d1d6161d53328d265d9b2bf) (br 143 (k 6 9 0x2cd694fc57d4b2983b4d8b3958c93bcbc9f83aa6579529aa5ac142ccfe999265d9b222e84c2d3346c051565d8be6ebf) (k 7 15 0x25e0a34f1b5664bcdb528d9b4929a69299f859a9a9fdfc36a8d6944752594d94a70a16aa314adb29a9fc16e6532a2544752966da7616998d5296526c996414a541a6c2cc973a8b336ca95d887a2296a94d5499b2bf1be7fa2e598d914a29622a7978a56d933a58932ecd95f852b660b2b))))
(br 206
(br 68 (k 7 15 0x96a4e9d8d397eb4d6e0d75129a5d6464a1c85a36bf48452c1442aca9a9ad4d48a115aa1326b6254a4d6eaaca422960b3725a25f0b47d29624a5a166db2f5a234a582a432b103a390f679b285a6617b0b36d335f843d659121669a672f4846ac1442cd341afe3e284a92f4754d49d23e85354509926ac15219586495250a15051d482a34bd354baa0a90b2e0f55) (k 5 8 0x1050dab31b294c1c52967370d95f8d98989d29d3336459c16563650b1b3055d60f55))
(br 170
(br 68
(br 94 (k 7 14 0xa714eae9d45f861648d325d5d29cc93ac848993633a0e9bd042ee42309213ac74ad8feb48eb2d25b451331445d05b59bca82174c3350bf9b9213332d7f91e2ecdb1929b97f2114f112262797e1ac972d4291d5d5594468a4525aa097ed5) (br 106 (k 5 8 0x975049ba8242c999691aab1665ba842498246afc29cab2dd3a2cd3305) (br 70 (k 6 13 0x13f4b5524c99260c7559425111826c95d37c60c25114085fb248fb041255182648849ccc7549d505) (br 58 (k 4 6 0x15e5bb24a70d9b4ab683a84a9) (br 46 (k 6 10 0x12db4922852668fa0b35204146c72bcb72a8db4860a36d0331d0ac90bf31c358eeab24d0aa9192c1) (br 42 (k 6 14 0xbf8fa166cb246990613e6f98e3b8a3459b6ab1466dabc22c8119872558a2b7649769d3220d2ab2dc8720a814eaeaa10a72dd92c1) (br 130 (k 5 10 0x8a812145b9441a48a2acc22884a45d5d37d0ac910a1c8856c8d2990bb0e66a408d202a843d) (k 7 15 0x2ac8325c54cb489a3e83a2ec91354449b91e1dc6b36d565b8db5f9145598e5f984639465f96e696481cc7755a1e514b40a27316c6f1ad5645548a936c28afca304a3904a0950a141b6358b63baacc75489f1ec9902542348f4968450a2308943d8ea22126fb45))))))))
(k 8 14 0x475170bac2acc85a8e999b2bf20a2cc8326b050ea6ccbd3642d3310b59a67375fc7c0945d4bad25947ba6a7e0fe3ac2c46aec4b9671f3657e1b23da3f3f25ca71308f3fc5e97d762ed4e8f9b236d9620a3ab651f4ce7e10b4ea3eb29ec3db669a24cbb274d91b682a9d3726c51a0a6c94c519b6cb266119b2adc4c85aa299a3e6c9dd672b09391797a766a2125aa747f9c975414bf8f85aa742e95eaba4ea5a771d13a6fc16161543d1d454a15b307))
(br 68 (br 137 (k 5 11 0x5da6a2f59254a14450df96a942a50a2285fc5cdf5294496a340b4391444952c14d5) (br 149 (br 101 (k 4 7 0x94a3e6cd2c45a1305484db) (br 47 (br 106 (k 0 0 0x0) (k 5 15 0x22e849442d124391a45299296974bd1466d274550a2451328d16e5f91b05)) (k 4 5 0x4b482c2d4720ad914a2a9ab29))) (br 155 (k 6 15 0x42d030a1414829bef24b503444a5595353550522c5c0dea51b48d274c18b9848e94282a435d0856494a6a885355423551a9910565a0621455515a6df25a50a0b09) (k 6 13 0x2148d11a9a9141ec8abc89d8b9be4ca95053548290e5310e42d7e699dc4850585a3641606415096997c114a521696909aa2429d295353560acb)))) (k 7 14 0x544932b685a8e9d1aa5aca42360a21546d913626a772072b1b29b8283ba7457978599265dd44394a4d95fc7c5f85c1aa52c14db95b2c8290e3ba0c5449d4a4d94d8bb3651e418be4a4d99595151c9347d293657f3711d859094e8d52d65221505295b307))))))))))))))
(br 80
(br 182
(br 137
(br 176 (br 138 (k 4 7 0x5a48ea6e95ce53f5455d) (br 156 (k 5 9 0xb54ac531948535495a2e9fd949fab751141caacad9) (br 142 (k 4 8 0x47d655991fada9aa95a4c9) (k 6 15 0x4dc891922ca4296a6accd1f5487d6243e94a27e7d56e0b712ca2eaa5b2b4cb4b2aea82842d94b516abaaf499a56830926e99d755113384d345a6a2aea9b11)))) (k 7 15 0xa9aba9725b692733f13999d344e67e2152e53454266979b3415a52d4451554b3240911355415ea249c854aa25eaec84ccc4ab6566a68952f4adc2cf654481664bd448bea67398acac445394ccd9456ba24cd94552a455524e57abf))
(br 143
(k 7 14 0x87ca511455452569f895a7f3953515ca94757d4d4ed3fb4afe11742d669fcb54da989fa5739535451ff154ad2ca3a6e9994b66c59c2cbb13645977331a6c38baf64e6e20e2591b4bd17a292a43f9b249a56561a699c5d0f46e7ebf1b14257f4468a8aa3a1b2528b25ae157196c142573954571a5a222a5714fd535f84562f394457154e5e4460b55)
(br 161
(br 155 (br 176 (br 141 (k 3 5 0x88c5d035753f) (k 5 15 0x11528d3f5a67284a0aa0969a2aa688c5c2ee2e6daa636d1181a17294b456d8f57d538ba1f1d)) (k 4 8 0x2a4812f447515aeb325497a9b153859febf)) (k 5 11 0x49976215b22f512364521a69322ad94aafc7fa36db22b4b12d6c96a64c14b4a9a297398aa7f55))
(br 170
(br 149 (k 6 15 0x575993fd035c4bd20649c2cd911151481414d5aebaacc9115497a8923a88d342fd2f36d058594d99882c2cdf6cacc87cfc2a4c95e6225349da177d5967315) (k 5 8 0x84aa4812f4456ba4273236d035497a9b13f8ba2b4f22e8a92a5e952bf))
(br 167 (k 6 12 0x4ed4b2a6a3b6c6dcccdf2a6ff1b71b22ea9c2c96a970321e7f844ca47fa4d47085294e21daeca742db642c9322a59b6452aec895f88aad3173fd41a590b4560b2b) (br 149 (br 130 (k 4 6 0x212bb15ba0a9a96b64a6b2b15) (k 7 15 0x22b0f51cab3fcb557c59d04c91458ba1e9c8b351c649d61622cc745d0b3fd2622a84a36879fe95215b22aca95d885a4cbb272d9d68bb1465d9fe93367061b4292a4bd44afc6155b5a62e84a8e81a365462a8ed2c26649976b3224a58b89d2948914d3d91252aee1e534b3296164a636db)) (br 141 (k 4 9 0x14a2eed214cbf51a23172f50326654b6d3f) (br 142 (k 4 7 0x59485ca5668ac5cdb1b62175b8ba2b0f) (br 138 (k 4 5 0x4ac0c8ba9b4b22e81c2d05) (k 6 15 0x13fa09414fe12a88bb14ad94165a5dd694fe7317266a3a16a6c44267176d95628d76659a645dbe9d9fe354958190388a12615653561729))))))))))
(br 188
(br 170
(br 131 (k 6 11 0xd920a8ed8497ad23647d214b59ca12a9153852669cd745062a8fad225e6da751f42c4ea3e8aa4e72bd1aa1866ac4d4b2a32f4ea3f35) (br 137 (k 8 15 0x4d5115dc9a9536953454e728eaa284a2297454476ee4d5094451db48999b33527341425119f899cd5095051da6a2b6111f4ccd91b2519f89f2a45aaf52e2f55d8a94c1452edeb26d0ac2b489da68ab1ee7e47cbb42cd95993f5762a770974cca3498a09d6160c5712a5764e51d0974acd5b28aafc999092a484cccaea0b0b26aae92ad9598a6ae25eaed3f0ff32d2ad93d85497b2f475518acacb4a22849aa2dc42a9abb18e429231f4ccd91765b85559a74d59a8a6cd41b33f5de6a85d049ada515425525453514e5da6a48c4499a3e85a22d54557a89) (k 8 15 0x22f4b36c8bccd272666ca2aff12ac1a968291736d1197c2c56d334fd158ba4f0317a4bd05859b212fa39b2adcd4a92f51236488a269a40c6da5e82c2c8ba97330954be166fb65669f92f545112c2979059ca231749c97b7c9b91197a0b0b20aa5c0e2b2b139425418ba229aa5e45d2f42e3a9384be966da0aa70889e4a94e4d98a8d959a7e9520aa59b6cb95d0c2a72224cc32ad0b4aa6e2555b4df3e42511ba9174cd0b54e5e29a97ce509a5884a555144488cd60b1f)))
(br 131
(k 8 15 0x10b3648a93aa3a166cc4c4162aa3a166ca535b1b24a6ba2bb394251d4a4da2d45b9666397e891054cd3a41527393254747c36e1e5fca66a0c7a0a1e5fc542fe2a8fcd48aa14b5549f43693a948ea52d7a36d039a9b2216a594d0540cdb216a5a0a819b6232f842d8e8b97a54afc9ac14dbad94b24e9ac14db659354242a459225399aa3a829337fc55471654167244aa2a6a2a8ec2c59505636728a952baaa2d989994a393a21ebf94905859456c90b36506297154a50b28aa6b659785)
(br 137
(br 74 (k 7 13 0x26aa6a3b1f1372d66aa0c550b1418a9378e94d416227920aa0a3aa6a2a5914716652ccd2b53a1642e2a22ac722ca34991f4cc4fe6a8ec553b391271dd3a53825e1e5a8ee5fcd5398f88db0cab3fe2a85aa4aea7309195416728aa1221e9fa8ec31664bd04599963a9ec42d4ca59a83a94b35426a2d9) (br 62 (br 154 (br 100 (k 4 6 0x112538c72a48282c7d33) (k 6 15 0x454252746d0b327cc71e8da2a93a028a33aa3a534b35a515c09756b522892d2456824fe1e82ce42246d4286eb793ea9)) (k 5 9 0x1394554d474293640c67284a228ad744feca8aa1288a3a6d23a2d55d9ca12a9)) (k 7 15 0x1395d440e8285a5715575514451d1156c8d264cd44ac7fcfe2a5ea12888a6aa5712f63a2eeada7f65214b5355056351d2569fc56722ea9caf6a21b69d3549ba82829171eda689164b4915a08db87a0a4fd152cce45a515a0a6e0dac346c9787aa430cdf8fa66c91122dc426487b224974550a3a96f52b666a65)))
(br 143 (k 7 13 0x94da44451da9a8e8dcdc94d7cb543c654b527f7594a124e6ca594d5a6aa25954da2a2b4b29aa28539670350c61aee4faa68db6469236899a8adcd51d52c364594252b4595c145e90f414760b8fa1488595c8d1d47f18e934a95356dab52d332acbb22f0b46e6ebf) (br 161 (k 7 14 0x414a54544154b8a8f652a553f146504d34a915594bb42d478294157d033fe9642db6cb1294752753a126f96a2ad1b42c81a8c51dd47fa174b14a5ab6d0518e5a8b5518f2ba8a52d5b682ed43a1fe8da16bf23685b6c8aa3693d2c6da6b053288aafca34150336d990ea42a2a5aaa55d0bf4162aa399294cd4fa1b6ab22a4baa4859b2539a6af0515bc9f659a6b3216bd2d4858df6cafd2b37) (br 167 (k 7 11 0xcfb063eafc7fa834b4145fa0a292966da0a414cacb10b82a1e52da64147fd2cdbada54b390b82933a590b6da9c9990b46d7e45d1d2a30b46c81aa7c960db636d3346eea46cdb0b340d5357c2e0a2bb295969737) (br 155 (br 74 (k 7 15 0x2068dacc7b51ca54151542c5ea4cd90d942d66549aa354db2ad5e40d5146c4bc2c85b6515638a722e849be9d545472971546d6e25c9d5e9155a904548df578a722e95c54a55b8db5e96a2f0af2acb72f4de1be662a4d5206af206c72dcbd539055d612455276f96a6521637d2642ca3c6db2bf) (k 8 15 0x6da3a93a1e85a06a71b66f20adf4244ead4999568da16454a9ce696214d52d54624f0346d0b828bd295414ccb56d87440d1b42c3a46c81a3785518b52e8a33c98546eea294b516b856d88ee15358297fb517a5aa6a4ad2743d1b0de84c2d7e21e85ca4a2ce515a584ecccb529c972ed4746c8dc2db62366da07991be84e146fcd60a6520abaa96518626d888a3b0513ebf28c52b6cda252ae9d4852d67fc54b554882aed152a4c94a66a7d)) (k 8 15 0x7b274d92ae82a97152953f0ffa590b829b62728ed74829b5352a4fa2f43b22a93d2c85b6c6c93a5dc14ca22b4b1770536c0a41436a6a549f45252cd3141c1a0a456966d9f4879fe49e964390b6d93582994be34c9d414a5c5469b0682c2c5594a5995e45d0342d8669b652b5b115a58892960a6d88ad2d0b2be84a3b0536eb622b4b216db59d0521634d668a94a95eca9c87a966da0a1b46da0b352a4fa22aa0d2cdb4173a2968714536941474b254e6b0510f4153a63b6cca43d1d26a8ed0452e2a84a16a3c148594687b4d2acb))))))))
(br 194
(br 131
(k 7 14 0x51495a4e2fccb8fa2a49d1547db3391b29ac248286d8955fa4e52206a5ce4a91a687ca62a4e54545529858a5a0b1f14b9c9531505ab6d671bf7587993294e8859fea3a2a8ba3f395449ca77454254d1922550f5fca5b361)
(br 143
(br 176 (br 95 (k 5 9 0x42d1b2ecd91290e5265da2a6c9c48b96a8491785a37371171c91a2b8d33f91537d2695) (br 130 (k 6 14 0x7d234da2c8d8a76aab0d9b54c9f2966a8ab64117ccb729d9aa3a8894ac92d44fd2b2245996aaaa892a4ae3b09) (br 74 (k 5 12 0x1379aaaaa2b6529424217952d652baaaa6569a84a8a45e3a3fe2b4b) (k 7 15 0x40d7111dc89972b26f534fc84dd4a2a5a4dccb5fe722161224f294e4a75a9173662a7923a94a8a529aa8a8249689cda48d8ba7e4251da985c4a56a8490aaaa8a9ca2a2518e6f96a454d5294b53c8cca2a5a45e72216128a96a15661b1cdf364a92d50e4121681a2e5a90b40cc32cc95ad50e4f25a84a72d0b1a949b245cd93fe2a5d)))) (k 6 11 0x17e97cd5452d3150bb37cff42e5eba92a82c444ee962ed0b2b6d1a2a5dcad3597ce48298d4a95309))
(br 161
(br 155 (br 176 (br 90 (k 1 1 0xbb) (k 6 15 0x2ed472051d94b322ec57c2d479c9926c8bbaa6a3ce5454d464c77631712960d5b51e2e85a4e7fdac8ed74364bb8b9fe94a5a87a4edf2a26ca5309)) (k 5 8 0x20664c55a11118ba5b5136442e2e6ca4f392a309)) (k 6 11 0x1768a9b3612129c9671518ba067fd2d0536ec2a71398aa8e34d0b9494b414a5645b22cca553a5443c95b39152ee96087d862a52ce57144509829b6cb))
(br 170 (k 8 14 0x446176522e9ca0aada7427f179c91788a6a96d445a62e97a3b4708ec5d5db4a0664881c5e7315364859b2a8c2420b394dce68192645cff2f5035d9b2544476d34725b0b23a82b657744885aca6cce4895c53547511a684150985a745a52d426178d0bf4bd05859be7fd94426175109585b65669f90552c97a0b0b216df49c28b3b9cb32449655c6d2af9b30f1370952f66e5732c5aabe722f51d4491164c5e2b2b) (br 167 (k 7 15 0x454d919f8795fd6b063fe963fc8942db682d6c57d1d37d033fe968290b6da9ca399922e85ce62a20a9ac554d17e8194e7b29469acdb2952ce51ca39128ec560a476966db2c16569c5d5da5a7629682c5e56475b66f8bb36e1e938d945606365158d94b40ca9b6c5fc161737) (br 155 (br 90 (k 5 8 0x14e93a2284ca51b2065e9664b94abb1295a53981a3715) (k 7 15 0x10b36d0346c44b126494b2f4bb2fcdb94935575b234d0b364c9294c71b2bf0fe6d97ebb3ec5c81a3642c94b322f4bf9c9b3155dc58ea29daa6a5acc6ca52a54fe2e5323a2bc852445ea746d8a582aec46b662e6f1fe0733916479224d93243652a7d8b84acd340d464a9b66260b17ca90b4750fc38859ab294154521682c551daea9c5192a5fa0a93a228ab7c85aa26c8ff42e5309)) (br 101 (k 5 10 0x879a696a8cb3a5494a8a96976a3a2a8ed2c85a8e8aa1305252db) (br 83 (k 5 15 0x5958b8babea6a8e6fa067fa3b4b42c85a8e8ac1457e2e6fa1e7fa1767216db) (k 7 12 0x9d2ecd945446cff22f0f60d7e474ffa58d92ec894560a2969da8b1751cff2250b6dd6c6ca2a22e7fb06bf206879ff4b22b0536eb65f252cca72548879fe81ca4d32a5262128bca5474153a8593f26b151567b294af29669acdb295)))))))))
(br 200
(br 170
(br 132 (k 5 8 0x27551634d923e859124ba0ea912b5d1074fe6735) (br 136 (k 6 10 0xa942c8fa2447d2e9fdbc44992c494f5b064cd63f8d11f54ae244d2f9ad9411335574bdb4952bb0b4cad0b40d522f55d44a3edc99315) (k 7 15 0x186a9a748992b1f2ed1522e85cb54509d5966a85a3ac926a9682f62a4c8fb9923b5d20e2fe3f35648f3510a9574ff8a91da8a5ad912ae097a54a9a216a93655196e2423ab5c544bd3f8ea6f513257ae0aba5488fd44bb22e9daa65a26e8fd466b6911f9aa2e85a0ea2a2a4b5b22cb35365937105fa5e89aa481b646ca562a256499fed98293f2ee6b41)))
(br 74
(br 143 (k 5 10 0x45d3f4eeeb29175b492b84c75111b3151522ccd4294ffa2afa84a6b05) (br 131 (k 6 11 0x4cc8b699338796a755ada0ca429b412fcb594881d04b55a50f52e2a85aa5092368baa24ae2a8497543ca0a1ea96b652d9) (br 161 (k 5 11 0x16954469a8329365091b3050ff17a932750b94b322d5524a6122a64fa16b36c8933657f37) (br 167 (k 5 10 0xb4c5533545094a49498ed92166c8bc8da166dafc237155353594885c55526ca132b) (k 6 15 0x15103c8aa4ea6aa71bc7d22f6920ca48aa16a92a294c2442d1b59b6485a124991b6cafc17a6ad357d22e87c548acd6522fa8dca58d2750b2971554915545296c91d4a6132b)))))
(br 62
(br 143 (k 5 10 0x1926ca23052948125b991937112db2aea8aa52a90b2aa64faa44e912b2b25b989a0b35) (br 137 (k 6 13 0x2e24294b2d475150add965a8890acaabaa696a24f4142d2b8aaa48129a30c9f8a915546d21864fc55bddc95b5359335) (br 161 (k 5 10 0x15d5c5352a4b2aba52a2a6aa0a9aa9c22ea0d95952147fc54b554a6b37) (br 167 (k 5 9 0x6b4d6a04a8d75710db2fcca8a90a5aaeaa925335) (br 154 (k 4 5 0x4548aaa5331179bca45fa0ac9) (br 64 (k 4 5 0x47436eca1d4b54555329) (k 6 15 0x6caea4294b2d4a51d45456d774fd09446ca26f65a0b2a36cbfa690a5a8a327ebf5062aa91535d1656551554992a0a3b71)))))))
(br 206 (br 131 (k 5 7 0x14b2fcdb4148ea6b13212a8a3a2f4a994a6a4d62635) (br 137 (k 4 9 0x10b3650542511455514748a99335) (br 161 (k 6 15 0xa5b4242d4e14885a9cbe38acd1525b69129415358ba5a88a2a16b1181a4e8d95d446165ad3bb193587a3b37) (k 7 14 0x1292a69721294884ccd534a557bb9b2b312d859b294da4949b2516d31511d3fe56b8aba664a925299af6bd25a8ea83535c55d5f92d2755114b0b4a5b64b5534ed1d4a5465c4a0d760a9ad6c8290542d664154a296eeb4a2a4546d2947628cdb4148a94a3b148d91b5692946cc54e236d056595d26aa317a63aa6aea6abf26694aeedb4166f4f)))) (br 50 (br 132 (k 6 15 0xbd14b5e9b65f9174455189a0f6517a8fa0e888dba2a53a510744d7a6ddd483a14b5083d957a2f507a296a429645f9b689929366ea429b505141b2aea2fcdba294182a2399) (k 7 14 0x12d4a4595c496aa44d62a3ca3a04ec14bf8fcd51d6484e9aa9b9925f9b735548becb5b3b10b75290a6486dd94855d52941c89c54d55490712e8aaa48a9aba9624c9b89295e91350d072ec35627159ad0436c492fc5917f359491336ca72ed52b5)) (br 143 (k 5 11 0x13346d0b2168da6b3714d2d511455524d5926ca128ec4c6c96a6661305) (k 7 15 0x84c2c4767699a062d636a311b519e445cbb2ae6687a4e8d90985afc85b6c64a1240a6b0509a96aa94749aa3ac9426663561642d698a92d57515544a56cc4c99a3646d0b4d57e42d296da0b4f21640d1b2acff2d5463c85d9b31749d0f3fd0b5f90b6da0a1b32d6557d5754d545114553547627430d95a62a8ea762f46a96aa994854c55299aa0b07)))))))
(br 206
(br 131
(br 176 (br 137 (k 6 13 0x9dcd51751d3b3913b411d5894248ec2c43e6a95a3aaa8a38ff354ae72b4c544ad5549e7284a2ad9) (br 101 (k 6 15 0x95d04c957d551b22168ad055fb384568367aa9536ac8dc195687a5493b06879e4879b294a2a21f15baa8c8a9fe9da3b4b12b555b264a8e9ca3a8aa6b051352554129652db) (br 74 (br 108 (k 4 6 0x29499a4e41656bf2bc6f946b3) (k 6 15 0xa931ea349ca424d46858ee94b3254ad242caf15060e6a5ea9682c552742e72c49522b7414553534e5284a742eb411870f10b61b4e5275)) (k 5 9 0x224d942d4b1b23fa8cdb4146da0a0c7cfafc87dd493d2d0536cbf5b)))) (k 6 12 0x649b2a8c5485acaa3a2b055a4255051fe97ccd3a4cd26b2aa2595058a89540ca9575b3390a9a5e9d1fe724c913351b309))
(br 137
(k 8 15 0x272a8a8e1edb29992d4d547365335fd6c8ea5b692164d4a95d899a55b2b34546c89cb649ccceb6266265766cacd4e153adce52d1839ccd57144742364425670b51eee4e6d220a99ce62b2b1354e52d6ca1632496a75511d4d94b8d91929ccd4da2ba971b6d24e50b17abb3256910b549927526685abe9d1059ca12a89559695b9ab65665dd694b4753241a75d59672a8a5a5044b49d539ab654a40d2b4742fc9f26effa0ab6dca86afa1f35147295651ed370aa488ea3294b419aa165f475aab648181068eb3d050543e6a95ce4aeda62b61)
(br 161
(br 155 (br 176 (br 138 (k 5 11 0x1118ba548ba239922ebd22f7b5753510bb394703129365698baba81d2d05) (k 6 15 0x544d9297291291ee2e9ca1285a1e969358ea4e42e375b27294a942732954e2e85a22969178e8d98dddc93a5369)) (k 4 7 0x88a735b5dd6922eaec548baa66da6abf)) (k 6 11 0x266b320b1510552c81a16a710b5397d66516d252c9cc14bf8a885a0ab35a4d9454e21b28a8f6a72526ca952b6105fa96d917ea5ce511605514a62a52ed3a3))
(br 155 (br 176 (k 8 15 0x217294751b2165550b355121b70b4eacaa887fa4f75694d559535948a9c5d0b46d276cacc82a228d91736d0542d1146eeea5252cca126c90f4750946c36529c18f71751a1634d1b42d7e253174752713a5d96b0f3fd0b6d88ea5b173fd1b42d7b40d5da58812555d4d60b5b0db59d4b2fca3dbd764e8bf6854b36c9527616a884a94b52afb9569484a1f75949556cda443cff2085d99669c5cff40d1b519173fd1b5746ac0cbd3c88195685a363285f674a869c5cff42d1b5f85195b4ac0c8bc6eea17a4a9b2356d3170d95a62f2b40d5da58a34e60b15) (k 6 9 0x10923a93a5d331fe819095d50544d6cad92eb2aa27b13ab7acaa8a6642db2b310b4ce2e4e57d665813325ea1f519594181abb15)) (br 101 (k 6 9 0x1b682a96b312a9394643cff6d8d982d6c4392a518a56dda4a59394760b1520ab48b34a94b4162b55) (br 173 (k 6 15 0x43c8790b46cffcf8f2148fa388933652a67f5abf1154b62e81a1e7fd2c4d7428a935afa3b050710ed7687a8e9487b859fedb17a82a166c91740c82c2d333656642511415124462b55) (k 6 8 0xd9272b49b21266cafd4b10b9cc16c3150d95991152d058a882a96b3252529b685da4a593982c56c2a7)))))))
(br 212
(br 170
(br 131 (k 6 15 0xa5c2d3a4ceca4992b4be2a8f9b3392735106caa35d9ca3f052ba419aa6592ab0c7509112b8aba2f55d4750585893a5ea94e62b41093a5f39424c94e8d53f8ea44a3f35) (br 143 (k 6 14 0x45561089454d58b8cb9591381aa45bcd5a8a22849134be72812d2ada9a2e97e89a5e8a92f5d6222fd2f20d5f9caf40d8a747554a726cd84bf22289089b089d9c97626979514460b35) (br 137 (br 138 (k 5 11 0x12b575758e98d5968223b61b8aa4d95a5512569997b39) (k 7 15 0x1394256922e30d8ebe9564e5ff5b2224d51d9fab6a692f17abb4bd1c3fcaf93e7fa5ea0cac77176bf5992b5c69a5cd47204bd5751225b675c55d4bc2c5f89ac267e212b3ad859a74a0a1365a685996b3f1094e53b4d56cbf4b8274d554992c0cd49ac25512055d44ccc16682b0d655dec220b352a4910ee5f89a9512a65154852367284a3a2a65ad9)) (k 8 15 0x549b31506ca176964d77415124cc7b9f882a5f0b365662172f4162aa70ff4450b365662acff42cd93d9356052d5a49ac2511449338ad6c8890b3fcbb3656642d47bb94b476d247511a68df2ecd93da7e52d058ab2c212574bf3dd6e2e4ed2b37e2a2971556c5fa38956c917998db9385eaed33365157f9474cca0a6715366065046cad3390b56d97e97aa425eb325d8e20a3dcac2f36d9632e9e5a97e951124bc9749e7282a12a8a228114b4bd4e2a56abd85cdc4e4d98a8f62246cacd3f4554e4154b36d965a54d4fcd920b151aa52d2f36d524097a9aa244bd523652a5ea6a651b681a1e43d52408db5ea6a9b22e7fa4e85afe6f43))))
(br 74
(br 131 (k 6 12 0xa92af412d4d34e8eb3542487a826991d13fbac3d414eca45050f2d66a93859e6a8ea4f4143d5250482a56a5df47f282c7e958d9c8bf59d7543e531527294c2c45672a8a12186d343e52d9) (br 137 (k 6 11 0x6196a3cc550b093296668583f89f498b3354ae2b39624273334ea162dc9330cab11aff42e2aa9424ae8bf32cb325ca51ee6a8aa12d9) (br 161 (k 6 14 0x10542c9d1a65798ed91669f94a9aa2a82a9ca09a6a59b626ad94260acb1b655863c553f25cd5548a7364d35791736cdf49d1b42cff354d35997a5a91b36d0b3657f37) (br 167 (k 5 10 0x12942c82c549ab6434d0f5a6b69f94a8aa9c82a968e9a6a0b2c99aa252d058a91742e524d5b337) (br 149 (k 6 11 0xca9aa9a9a645d0f1eca553ca49aa8e9d0d52fcd35993952c2ccaa129ab650522e46d7e8798dc1917a59394760b15) (k 7 15 0x7f9a69d917194b5446072906dc5c6542653510af2d6523a93b3319b5ec7b52e07152131b0db639525595e6997b0b0879ff2951c84a1f514554e0eb95195054544315e16455754d53a0d33c8cb291a4a94987420b6440d1794a6640d3334cab8aa362acbd859b22f117859b6bf))))))
(br 50
(br 143
(br 95 (k 4 7 0x45c2d5274466b132127126b37) (br 130 (k 3 5 0x1354749ab64d6e2509) (br 137 (k 6 15 0xafa6f6b4ccdf9a86193ebaaca5e9ab35cc8adcd6f6b89359f91d08ea766b698bec493ad254ad509) (k 3 4 0x2537559515))))
(br 137 (br 132 (k 4 11 0x2969fa8ea8999a0a23655f54d41575) (br 90 (k 4 9 0x1511d4b4952ccc548a8f61c9665e83a188f29d) (br 160 (k 5 11 0x2cb3549c8d2f42cb3540e2a5992ea91aa46a25893248aa1769) (k 6 15 0x454b49432ed8351d5b5a66a042b6482baacb35234bda8a9a3660a4157d9c9698e86ccd4a95c62bb1)))) (k 7 13 0x4553560c5aa6adb28284c14295356da0a710d54553568d8343859205358290b6da9c59535355154388ac9c8d4460a42d296db2c8b97a848812f5354392b4cd1b42d7e2829cccd474a50b6d8814d60b371b6828db415675388736d056593342c99a5285b6cbaa2b4b4166f4f11543a0a6d88aa1d0536d9617e82a34db4d48ada51149e6f43)))
(br 62 (br 143 (k 4 5 0x795c4b89029ac149aa6ebf) (br 131 (k 6 10 0x4a51542cd9216819b642ca3414db227165f17eba93342e968289aca5b75b0c7a5946829b68314b43946829b6cb) (br 161 (k 5 8 0x51d9c7952d0536c45546cfa96829b6cb1b68191d40939ae9155d4b5548c94a66b37) (k 7 15 0x879ff4b4d4bf21705216db17e20535829b6290c328c79b39033fe96574814d60a0f71742db6a72ba40a6a1b75d66482a057125335ad9c4456965f90b8290b6d89ac148594adb538bf36c52a2aa738e8ca0a5a45546a59474553582929295b6cb2162ee062d6a0a771749d1b42d665d58e4a5b636529454da14b294e5024fc5fa969ca3b1522a7522b752d55222a455524ee52a3236db252bf4166b37)))) (br 143 (k 6 15 0x46a5ad9424276a737e6a37f1ebdae251e7e4e52d8b91730c525aa1222aa3a9b355c53f45ca7133325e9521b3131c5379aae2bf) (br 131 (k 5 7 0x9d36485a0a6d97cba9b682d6c2d546ba9b682a0c9aa728aa3a859b313) (br 161 (k 6 11 0x4d45598e46d0b43d9c8edd47915b8ba1e55a4e8da16bf2367fa16db27e9ac14999394757629505859812f62a4b5b313) (k 7 15 0x42c8da8c8191b9f9e4475477521e8d8bd42616bf26a4294a2756adb0d94573240a6b0514a2d46497f354451d6248bc253999969164a94251d4e5765c55d296162a5398a861cd5754248591b2d455b3130b5295356d91dbaa0b4f))))))))
(br 218
(br 131
(br 170 (br 154 (k 4 12 0x1394268264c4c506269559cbf43d274bd1f) (br 132 (k 3 7 0x8ba1e93ccd1d47d5d) (k 6 15 0xa0b42c0ae3993652f5a55104e8fe5fc5d0f49d0b999b28a90b5765f3947c93a2a8bae28fc14505b31d))) (br 74 (k 6 12 0xdb27285851a4e524a5694e49ca762a24c63accc7ad6c32bc93ad6bf6cd0442d0914729a0aaca0a3eb509342e528f929425399988ace51f1fc754a66ad323e1529394a2a6cc3c4e5b305) (k 7 15 0x11f45475274d917e2ad46b9a0a6d97c5a97e47545ba9b682d6c2dcb551a0a6da0c9aa728aa166cc4cafa1e27284a744ead29cc550b212d9898a91b4f2365292d50f5190b26b131535b26a715f85aca5b64e535829f424e2a6c8d942c6ca8ccbb393f4d60a6d89aa7285cccb4a73152a2d98987442c85d6d7e829b6414db6593934c9cc548ac2ca8b662665)))
(br 137
(br 176 (br 138 (k 6 13 0x26b0f4dc27595356e65e91b81d055542c476065050547c61e870f9aa7e85ce427cfa32b1aaaa24a0a7230c2ad2a57ccb412966a85b643549d2249512aa926ed91864fa83399aa1769) (br 108 (br 150 (k 4 8 0x1bea085335554a927e638ba9d555549f48d) (br 132 (k 0 0 0x0) (br 156 (k 4 6 0x4fd5b13f45d8685c7d33) (k 6 15 0xccdbd1f17ea0ccd65266a0df465e567e52832a54a559b7265449cf6a9a54b2aa6a5d086f89dec4f6d6b2b5157543554aab0c5acff8fabb53506d220a6497e32b0d775955327eafd06b735)))) (k 8 15 0x1924244fecb391295121c7c1fc9134ca98f95ca695da8c2ca8aec4fe7264a124e589424c9a8897294a6a725a8ee3456c8fcfe72c68a742d92b48e4b4a821b48faa425d5284d6d694fe5a0b353976a916499b266a8e9d487a8247d0b9685d96a3d9675b4fe724b45d95335b485497b2d12b418487b0ea82a5d924e4a0a176917b0912ec93b9095a5392673f29a74b4a124d51b4768e03fe82879765f93ea99ae6496a238929a42aab09998aaa0b2d312aec761689))) (k 6 11 0x1172f484a3ea8a8e99cfc998f74d0d33296a575765e8a92f4a6972a2b4a731513328d261d6165c4a95d825d2b352a44d5094aacdb28aafc6c9025e95264b02c4ad24d52d848aeda4c96262289))
(br 161
(br 143 (k 6 13 0x12904acd537555756c8d32acc342d2655576bf054e6a96b66c2348f21959a8f36149d1db8a224c96184c152f) (br 176 (k 6 15 0x31e49a8e64c5d2746d0f3fc56cb38b9fe93a378307b8b9fe5590f46d0b3650e3c8b52f53532d9c4552942c75366ce4a51dbaa547fa4e8d95d54e16bf2228ea4e8db6c408dad68b54aa6b05) (k 3 4 0x36d051b693a16bf)))
(br 155
(br 176 (br 109 (k 5 9 0x12e59a9aa92b65994aa6b2485a8f692a33926a4a96a4494a59951a6ca440d0f49e528d93b3f) (k 8 15 0x2ecd332e2f3322f3b49c45d3f99a76ff26a9ca5a8aa4e88c0c4e96ac1c6c81aba9ad542224bb2d7b1ee068d853a12bd31e1617665af703157334ed1b518ab31c7fa1e873cd9c8aa668d91d1a655a772936509ba8b5424ca276a72371518e5ec2c5798ed92162fb3a5445d273fd0f999561338ba4e7facd3531d7645e3612a54c5d5d2f42a4fb5385afc42ea60da4092b0b8b91725636205ad1b49581a7e3666b05)) (k 6 9 0x28c794bd0536c7b27699a1651d334fdb616e954d60a97d3c6cb12b49514d62284a242a4932f616999b6bf))
(br 95 (k 3 3 0x46d0b21755) (br 151 (k 0 0 0x0) (br 130 (br 132 (k 0 0 0x0) (br 76 (k 0 0 0x0) (br 136 (k 0 0 0x0) (k 6 15 0x5845858d6ccd44d5c94752d6cec44d5b3a12c215b54d1bb0b1b354b4b0d15b39926a96e04691e5891921b3611a51b6e66b71)))) (k 1 1 0x129))))))))
(br 170
(br 131
(br 137 (br 108 (k 4 6 0x4556954459aba65553394251d) (k 6 15 0x161ccae2a9425891173fd2f4e8ff3904be568baa69d28299a2e7f17b655455d9c8ea44a3b0b192b492b4be7315)) (k 7 13 0xab54ca9b4d0b40cdb1414d73214b123fd994d545b490b43d1f153153667284d6c85a3e8a8ea4e49ce65414d53a84909665716c9c449d35a59462748942e5e829b683272849092137f8f88fa2ea8ce475476162b7398a95b2a4af40cb36ca54424d943d2a2e90f3c927454d9519094e535a5909ba8d93248ace535829b6cb))
(br 137 (br 95 (k 6 11 0xea44c2c4b8ea44c7c3a96a595511d4b59a862266e254aec2a51227e953d8a91269559b6431d525eae2546bb15) (br 149 (k 7 15 0x2a4810bbb4992585b299cd484a5aa0ddcbd23a1524ace4894251d4b5b228a673f1134d09ca6ab8abb5b534bd5daa29f88b255b27b2ba5e8afbfeb6264c94e5099995f27cff4be164e50947497cd430c939a8f25526a40994409529a9d49aa1682a12a0a55b2b3161b49b2648b5cbd051be574ce7315) (br 68 (k 6 13 0x111424b4a135d66431cb32dcbbb4992849b2117b0da5094e9ab3503667f614552dccb02507124d52d456d226f414d61288aa49695119541c4992bd) (br 59 (k 6 12 0xa0aa6beade7f8d93dd6c31d533fd2f690fe2ddb299cfc4e5695c5414ed34a8c54b48ab3647b9f8bb1ee9a2a4c94243af04d959a2b61) (k 7 15 0xbd1394263e6ca673f0f74d06723d52699965a9764e57a9727e81c544d464a133325ad93426592ebaa671f9f88fcfca22131f3650b3d8d917685aa26ca5c7bb48549928489d20e721d7831f23f0b2133326a96a82d9599691658fa66c962509a68d95a5398ad844bca993942575b0c7c8494484ccc63b667e06554a75513652e5c4a94fd5d2f62a53))))) (br 143 (k 7 13 0x11122a17b1da8a8a4fd519690b4ec4acf2bd9c8a9848a89331d1b2a8c252b4b4d48ea22254c926f394462eb89fe9aaa72f0d9b093f53515cc8a6a2ad94a8b0b648ae66e2c4a22255815459984c144e57a54a6a1d4d925d154a8bd3893f4d66ebf) (br 161 (k 6 8 0x52e726cc553f29a9f9058aa9c4560aa59b6cb25e829b623b7523b4b23adb1924aa6b05b08ff36d2742d7f37) (k 8 15 0x2ba5a5525ec545ea6a7b2a2b2a8e9993351e9a9f9b2207691058bce4d98ad848ea12a8a224556954509ae9694b5114255226653a1cdb4bd7a3666a89151b490b3d882a2297a4f0b36566c99475969a9fa6620b174fd5d8ad3c999565d8d9254a92f61651d336dafc4ca725c5fe8197a40d0524e166c88ba074736497c2c8eb2c9aad24d6126255142cc9426235b448d9212859b244d6eee102969b2b8d6c96c2c8947511a691d49d0317e6d8955c55d56e0a55d6f97c2c8bccc414bf4be166fb65661fe939bed94ce7e081e85b96c63a4de23692e2cc9135114b303658ba9a9d8d0a225dc5e5e27cc36fa062225dcbe16665c182ce4216a9214bd9caa2c910bb0b662b2b)))))
(br 74
(br 131
(br 108 (k 6 10 0x59ca0dd51352c47d670518e69a950f0c32eac7a0a96a913eaf15b61a160cb2b31da659927bfa26bf) (br 58 (k 5 12 0x135474bf5050b1e41aad29e491a0a1e30da7290baca68287a96a96248fc2505) (k 7 15 0xbaa0b1f040ca9bad05831565ba6aa3146bf08baeabf32ce6c1a7281b4d27292530b0a5cad414d469b48c35051d634a5d150b9c849afd0b5d56794c54302a6b43358a90f52d4542c9aa8285a3aa2c551f9c8a2a168fa2ac6ce73228b393cb124d51569499dd4caace6a87945d03baa2b410911e6ea456ced39484a5865995e658935bd048aa3f0f5491d516129d)))
(br 137 (k 7 15 0x4551114e4553a2dcbf3acd40eb99574ff42cb4d351d8ab1a2829bcd5154eaa487a6a8289723eb34fd3a4d44cd739ad050b4749fa578d8ace58942421f5dca893d760a84aea3fd0b4ae2a12e51d3f37e2a4156959b0c8a956659664b94b4112b505865f9967b54e6a18e61aa735426a2d9) (br 143 (k 7 15 0x12942481c3c29da6b511581a669da373708ee54b53557594a9a84a72257394268a4ad17534ff8ad2c5372a424d9a292b45e2a364592a48bca54553eeb831376ca1642c8b3f8c749afc30c5994a5595e6397f3542481a6aa2c55b305) (br 161 (k 7 11 0x9336d0542c9d22a9f9a65798e52b6487a2a69b4640e966da0aa7115b389ad9e8269915a59b632ad94260a4547b4ff46cb0a728ca52ad8e0de6f90b53b2cd3578415e88da750b24cd9216939fea7599294556a42c6fb657f37) (br 167 (k 6 8 0x7fd2c85b6cc4a130514b2166cc162a52e8cb3a9615ed9625098294b69b2c858a5da4bea828ece62a36d273fd0b948a5aeab310e4fb1c51afdb337) (br 149 (k 7 14 0x4251b59a7e52ccc54566a694b0b11755d033fd6630cbf3da7e42c45a4d4a5a90f42d17475aa43d1b9aca459a7e5294582b1aa6885a9b959485fab71740d0f9ab6443d5f1bf375f885cdd0f11737e6e55a1ecbb391da59174e60b15) (k 7 15 0x13aa8ccc32cd38b8a76da4e2eec0c5d11819ff291514a6ce6d87582c2c237675d54bb49a514b20dd5b9606525f50b476731511749d0f3fe52a39394150943ea25a5294e62a4a51534cbd15e1622f2951d274151542d1b4253a4e469625292a5261d10b5991749d0f27d0b578a0a164163b643fd1794a8ea893a197032ad4b8aa362bcbd858af6c8bc55a361bc7b2ac93859b6bf)))))))
(br 26
(br 230
(br 149 (k 6 10 0x1154d58336d0510e4d5b682a9ca59b68289ad9c8ad2d0536d4e1b35d6546da0a811b535389f42f57ea59b682852d2d0536d4fa31b2a893a2a4d94e62b13) (k 7 15 0x4a55112715274153155157e51a0ad91b24e8a4891b68294b414db3ed6c5190e829b69aa0ca6aa29ca3a8a9153666a445514ed3932ab8c745296b2d1398acd4fb131b6828db41535419154d49ca3a96a6a7d89d0c6ca524cd294d506416b74f2b61e54e5c4fa1121f55264a733526acab65158983eb65894260a1b3b1424b5115549f57f1f))
(br 62
(br 131 (k 6 9 0x45475274d9236859566d97c31e9651a0a6da0ca597e829b615661b1cdb40cb538d6c24f694e62a22aaece589324a98595d5d509545b313) (br 143 (k 6 12 0xb522aa95c49ca5ab895245d6b37cc31864fb72a913a44aa2dcb2496a1f399ac4c548da791b28aa3a40896b2ad94451db8a6b050a9193358985aa2aa94d66ebf) (br 149 (k 7 15 0x2046d2a49495264cd41526ca8d4b1e5058a8f65290536eb63b1b63690536d0254a6a33ebf22a7fd2c8aa6b0536eb62fc40d2d0536f465f23a36eba36a6a0db4b26abf1fe85b6d05ad8a321cbf414dbd19c42bb1737d033fe961fe9aa8c79b395d205358283dc5d0b6da9c456ba17685a668ace5115351d4091d415153683aa829cd9515548a8c548aaa5b922b393266b13) (br 161 (k 6 13 0x115146829b68121288a829ca9aca90a8a96aa92735d13a5499294cd4426664e4892a5095d8d5859694e62a4b5b313) (br 167 (k 4 6 0x8166494a735d27e5aa2abaaa535) (br 137 (k 6 11 0x81c553b54d051154499a2b3927264ae31d0c76c86cc14853683a91ad942c852d5532d13a40d818a8bb1418db7255977155493f27f159c99335) (k 6 15 0x2d46fb1c8da16b327c8dafc82b6c5a91d5191d829b68120a42a2a6d10349d1b42d0944541574ea22e87ca50bca90a40e2a5aaa48a9924ee5335)))))))
(br 90 (k 4 7 0xd347d292264dd4489c548a97ebb17a9d) (br 132 (k 5 10 0x36c29ca6a8ea0c4d7a2831347cbf548f3652266ddd505) (k 7 15 0x2a9768a922354bd17a9d1cce412a2a456a25913a3a9e489a249ca2aa9089c7e6a8ea0ac922634ab297e87a6e52c4e6a828a9c4cbfba86394a46c4cbf4165a8ab644154e388d96246c992592cabaa2aa919954eb653ad28acd4bd8986ca2b1356e86a78c92a535216bd9b8db22a6cc4c6dd6c7183d045d5156c95222a6aaa6820d)))))
(br 14
(br 230
(k 7 12 0x1b30536c3660a519b6cb115829b7a322a4e9b22913a5d8a36c9c485a52415669f94a4162aa712d6560a5a9398aaea6a844c544572ad6ce4c99a975294b51b335354365395366a54c54cb13296ada0a6d9754d626273152749c9530b4a4bab64fb071965c46d2a5153e864a726ccd5753544e4d99aa7f158987d1d481165714d60b1f)
(br 62
(br 143 (k 5 9 0x2d5712a48aa729696b37cb535a20acac935ab4ce66b130da549e4969028aa3a4551db8a6b05) (br 131 (k 6 13 0x1413266a5486566adece4792a62a9d0db4e8f32942c2de72c499294a4c82aea94b648ea524a66aad95289) (br 137 (br 154 (k 4 9 0x2662865bc3cff6f62b391758aa24c9) (k 6 15 0x274d9454342d8b02cc90699b5b65636728ea04b4a129c9b35d22aae8d96b58d4755d4b672c4993710ce2984fa2487428ea5050f4dd2b475398a895a3b151d72a4b51d23b15ba96aa9)) (k 7 13 0x152c1a1ca3414db115a58a56da0acb1058a94a3d8a5538ec4e9b25d87facc7b2954e71115a5a0a6de8ca5a6a4b51d4d60a295054d5b75b1754565247672454d528c8ac157536eba2735dcc85dc14db28cda25d5d6546d99485147152d55236ca3664c94166b3710e51a0a6d88752c6cc14db6590536f46575351529ca126ca8c791fe85abb4b16a64a6b0536e6f43))))
(br 90
(k 5 7 0x87599a66da9c948f284a744b94a2e9299aa2abb)
(br 132
(k 4 10 0x14189a3e83af48529a88a83991b7455d505)
(br 6
(k 2 3 0x36a74d5)
(br 160
(k 6 13 0x35535414b2a8e6ca168a89ca747536589324ee4564ea991542ed31313559626625b64e58982cdc899b65c60a9a905ad8e307)
(br 109 (k 2 2 0x4e569) (br 130 (k 3 4 0x1354748ace49aa5ad9) (br 60 (k 0 0 0x0) (br 165 (k 1 1 0x12d) (br 137 (br 142 (k 0 0 0x0) (br 138 (k 2 3 0x135534a9) (k 5 15 0x4dd395a66a9d174bd2949cad35126a9bdf58d5346ccb49add4d5))) (k 0 0 0x0))))))))))))
(br 230
(br 143 (br 95 (k 4 6 0x2d505424294d52d66b13115369523266a7d) (k 6 15 0x5d545454b89f4ba88921ea6b72a9325393666a21f354fe2b130ccb62c0b42d2aeae0cb515514da409454451db8a6b05)) (k 8 15 0x1b28aafc6aa2b4b2168ac148593adb10540ae2369529a8a48aa96c19b68289ac147fd2cdb3e8ec439464560a6db2c45696439153647d5f915828a56de8c3fd0f52d83439158291551852c5d0b6da9c6c93940a5a2051d534c9b8905295153688ec548ea14b5549391125050f5490f505bd9cc566a2258d2749a93abad453306d96aea5490230d411d66ad942cd5087a0b39224d99a94d5d5531532c4c5f8ffa58ff42db6828811b5712a535148db14a9fa2ba3538a336c8ac15974f102b89529a90536cca52ca336c8ac1596545394ed1d4b440e2b352ea9a9278a996274322a859036c90336d122166cafcdb416b62754b414db659754d62642539252baa0599051d050f2fe2a5aaa482a3b7120a9c9b44e62a94cd4fb07))
(br 62
(br 143 (k 7 12 0x16a8116aa922a9ca5a18ae2273655d515549152ca8aaa454ee48ba66890a94eacadcb2496a1eb4ce66b13272a6b1210b65454b5548a5369e4424d92465a8ea2a408621b2c48eab2cb511476e29ac149a86d2a454a7264cd6264fc5aa2aa94d66ebf) (br 131 (k 7 12 0xd923a8aa5281664665ad576728ea526d19224ed94550b1b27f1b38d576728edc418f412fd0f8a9153291d4e50a5aaa428243a76720a98987f2a54769224bf41441526257054ece62a1b6b390f0f2fe5335) (br 137 (br 154 (br 100 (k 0 0 0x0) (k 6 15 0x9d177511d163d73ca825dcb8232b0363d1dd8b42c08caec599705a1a6941d289f226eb152665d8619579927c9bf662a0bb155a772a917699882d1d6737d3f1764f9aa65bfca0ef4a0d962b39)) (k 7 14 0xd91762ed124e882b4aba8aa52cb5b28a9b41ff3f2950514a6d96a2aae95b4fd156351d10a52cb55d9c92dc499371095a4e8a90699d958d09bb660a2a96ab49ab5d9ca9a88889624c98ea045b94d36497298ce1b25397685cb5115751d3ab2a072894fcd9428a0abb3349d0b4ad394762a4556aa9)) (br 161 (k 6 10 0x18651d9c791ff4b26b0536c4d4d545546a59b64560acb252192b4e5575408c736cbaa07324e6ba23a75575952145fc54b55488ada4c94a66b37) (br 155 (k 7 15 0x1ab1749d0f46d0336c3660a428d952a2a414a336f326d16a2d4d51d51d5191d829293251d415b6811b622f754251147541574a0abba53a8baca51dca9394287f956a321c7fafe2a5aaa456cbf595515d8a959cbf8a854e069da8cdb2fe5264a0b35) (k 7 12 0x8aa6b0536c4d4ff5fa9620535828b76d97ca58814d60a6d8a428ece3c9033fe96205358283dc5d0b6da9c9a95d1b482a0535ad9c421e969a97e22a6d57481475358290b6d94b26a8ec14db5390536c9aafc6da9ce3a311551915a588a9b55d20535828a91b4854d505295b6cb))))))
(br 132 (br 130 (k 3 6 0x8db2b1b991d49d) (br 186 (k 4 5 0x20f4b17abf222a8c4cdb) (k 6 15 0x1b729183ad9534fd475454d28e9993f54b624ff1b41446264fe9e44d81a19132fe3e44e0e25a9ca1ea0c4c85a8e88a9aa0a0edb04a6caff336517ea58cb41db745))) (br 90 (k 6 15 0x17ea5c54549398ac4c5994b699b6a7139624a98997ebb0d6b4ac6aca8ac4e72a59b63cb12948db6253544d9918ae29d) (br 6 (k 6 8 0x14a4ece4890a5b288d1665a8ab656923a3a9aabaaa44adb23c889d94898f3153555244c6acdcb341) (br 160 (br 155 (k 5 8 0x13922628b1d4a5b66aaa4bd05fda62aadaca649b335) (k 7 15 0x52c6db2c65a6b050ec711b682a9c5d505455b2c4852a2a1b90ad9624c92c91d3549fa3a81c55523335b273152fead92c6657d6962b2754c6955b5f62b699a899a74bb42d7b1310565935389055a54f4f166a6ad22fb77535155a627431b652cdb22a9ac159636d05ad93542cb4c548a952d9898e307)) (k 7 12 0x26eba97f3514b8f97f49c8d538a55d94747496cd5054e89a952bf4162b3926a8911336cbf2a66a47e5a21f359c844a1eccc4ca92fd4b26b758ada4a282748989c7e6a1998fcd4814e60a8eb2444c87b29276360a14a12d6969a1e15e6f132fcbac166a20b3522682a366d23e3da9482a365a41442cd62ad9))))))))))))))))))
(br 131
(br 108 (k 5 8 0x25f393fc9c9fed35044bd526097e57c3c87a2a8f94d4553995c1509) (br 132 (k 4 6 0x69a4cb555ccb272a6a3b1f) (k 8 15 0x3a93a5ac2ccf23f512a3615153514b95a8a4865e9dc542fe2a505564e9aa47d0b8291f4ccd5a884d5a65fa1ebd356d28902fe66ad99f354851214597b4cbf43c49e2b41267355e9356ad6430c8ea42c18f99e2be165aa64b0842f52dcc851d2c315a089fa07154bd2b4d493a56b4d6c2754154e6a97ccc30ccb9aa96a2a3b1f8791f2bd7e5aaa44d61e33d1542e824b9334551747d0b52ec25f834a7499aa25062a4ecaf85ea456d1f42c794e8679a4798a9c4a8a3e8ad856a42c7f20412f87ccd3a0e49d8592f504818a826d6a559a69d349c44ed1599a168f885a3e9d34d857b39)))
(br 137
(br 95
(k 6 14 0x2aec137cbd099355664f96a54986499571f17a49c2c31cab5eab2b4a725a95315097224a93062249b3c59a1213f3d98e22d1267aac63956b34c83d91eab25d7a4d51145552d9)
(br 149
(k 6 10 0x89144b31ed1552c4ca124d539455b245d7ad31b28ac3c445396ca2a859ab052661531d4ee2a1ee16b5)
(br 68
(k 6 14 0x3046faf422ca36a8a928d9e18e4ba9c6f22d3362488b657a5baac1ab339aaa2183612663a4555b5453533cd9a0a130f242a09324ccbd9aa12425b2d3088a131f33d15609562adb305)
(br 59 (k 7 13 0x33c609529d1d51536433d6a6ca0a698d323b0f16f051094e91e8aa1667ad6e77907543edea99fe40afa6a91f454d942ccf356f22918227d7a2123ca74cf1856a7122a2a6162a59e6c9aba918243d5223ad35e89d454a933d6b61) (br 176 (br 23 (k 6 13 0x26eab34cb51776c8f66923e99ce46ca73051534d424a3a9a85aef414447fa1693a6e9ca3f152d2608ab2d5531d) (br 14 (k 5 9 0x999b3395454d1529ba728fc55110c354d416c8d3351531d) (br 5 (k 5 9 0x1416ca8e85c9c1a4d59aa73330bd4dcf2b49b242d3754a73152d26090b455531d) (k 6 15 0x2666cc3c99aacd32d432cbd6c8f6691354ed0b8fa2e99ce41571f6ca730510f2d5534d42453666679b285d0482c442f4f2b49b242d5229aa3aa5699ba728fc549ba82b4982275151d5531d)))) (br 212 (k 5 8 0x97dbc8119eab1b260a2ac73fcd512185899678b58a9b385) (br 194 (k 6 15 0x9d63488a12d94544e5211846b4763e306a24753a499395451d48616354a92659e8a939455b37916a455b26a97a22a858a93f99f1f2a30324c5a9ab112f48ab66f241) (k 6 14 0x2723493284ad4c110f3066a8ab64bd19e156308d653c7d334550b33d6a425153fd1d87a0a235a779))))))))
(br 143 (k 8 15 0xb54ed330549326caacd55f96b2b32caca7290a6a8293284b4c6a867aa4d56184eaa7334ad6a9b92b829391a4994244c91284b041c8d244a72bd698bd354a965c5c2f49ca74d92d5a6558ab4154b95996ff13b9fa662d699d64bf9a90552e562b299cd4c74ad9617f354ada70f26e1532f50c38af339909214bd05958b3224cf8bc2c475351a539264d969939584be9170b45cbcb1a4ecd47fc551d5a822c9b32e6b59515515d5154761e26ea6b05514d444a7e8a9ab5962569044c855147582991a44d5668ab660b03) (br 161 (k 7 15 0x4550b33cd90d32a62e97a4e5593340e1e1096097b174bdfe858db34c3db04cfdda244553333e2e8788bc55333660640d538586caf4d3304cf2d7769b1054262e88a6a8ea4f611a6559b644616bf22e5353f9989cafcb541482a5f0f40e2a0c161aa6a0c3d036c8b1a666fafc3d97eb52130f416172b) (k 8 14 0x4cd534d5094ed110cf6d89dc55a6a98d332e67174bd2715b4ed5154db627e5e9aaa7b2e666c9a70f12724d8e2cc932af336d91d4e5114cea6272bd1a6cb4ee2f0b1614e54f112b4a72549395a56b178a8d582882c56229a85ac2d5b4ce4e25ca0c553390c0c2d6068b90f48503475179984ea76b54144bda660952223392a56a82c5d270f28b912df088c5eeeb8abea6a76828a94e65f0f8a9050609565fcd586a0aa69d8c322ad397c3c65bfdb22fcbd0bf34d05b587e4dcffc98bd2a596ab8d397acc5588b365665e97e2fd6a7b0f21e56a4e92f2fc5fc85059c9794490f484b52fd526cc56172b)))))))
  · exact (br 146
(br 80
(br 109 (k 8 14 0xff12622c6f92e93a983e258d348d4f2926ea0a463248b27d4f3d1a613529224a98e87949c8525c94b7c5ead4a93a8c725ca94f91b2f4972a5930b18e5a971614bd255352fecaaa72987889425298e9394a494cd4bd254ea31c8522c974fac422c4fa144f8c692236c927d520f51d0f64c90b49d3e8536821a369391b54a92853a84b9315dea60f9314a46ae088725efe25339704a9caa4e7532a655634a6a693c3c4ba7d2ad9) (br 127 (k 6 11 0x4d5172548b19c9ca362c4b9c2ca71627508b85a523d2165899e5644d1b4153ec712b8594ecd0a92f61653912c9) (br 105 (br 99 (k 5 9 0x8b23b171674ac579192bb592b52c2c258ea87a720719592d0f1d48f3993693) (br 74 (k 5 12 0x474859093646c9cc1f959665ed141cc962d8f685cdc95896458f69893185ca46c9271b1b28f) (k 7 15 0x11d5c55d16f494d448c37ec661a3a98d4c8d28e52424898d86fa4d0b224ca1461ab2a469d46199c9147af4126528d8ca5748daf535599350cabd1244e11d94a3632af4da1d49e31c5c2357a3690a12d7f4f5353294565531a986d4d4b33991e8b))) (br 97 (k 5 7 0x4549315242d1659ca442c935e92a8f2569988b4a545599ccab) (k 8 15 0x11695af4952a5572345c9326c95a6a5162e2467b16ea645936a595649acc296b391ccc22d7a2aca34ce5628d298bc2c22d1f1304b959164d893dcd5328c3253194a3e9ec8d562ac8b129455272b59849d4d6b1bd2313664c5c9f8d859ac44d9625746d0ea9549b6413f53a0c562624cbd13224b324ae92476521f4952c5b2254b1234bdaa85295f91cae724b2462f4b12ae5628cab3786f1acb3b594a670bd4d9235f4bd518d922425aee9385a52936791551b499d42147f2cc9318aba28cab5497ac90c94da260f24b9c52655a7e16c7)))))
(br 62
(br 108
(br 99 (k 6 14 0x28c7b20c53b4c918a985a6c0f63799c755d53f46d5260b6c1b5324294e4aa4c2c298d05554a905c282941552b11524a94e4ca1695926518938da7c115665391313e33b6d1b1664fcfd52c9) (br 105 (k 4 7 0x4cacc631666d22c950a0a0b614ab0ab1) (br 111 (k 3 4 0x2a5370f329152c9) (br 109 (br 148 (k 4 8 0x4ff1a8e8eadc87aa911b52552c9) (br 141 (k 5 11 0x11da087a23a8f6488582aa49308f548f23fa6495304b1) (k 6 15 0x4b85251f414161e192b2d05059fd84153414c52f87a7fb549c27d5260842d4c4b33d1f990b4549824c94e4911e4b95c5494e60932650a987a7e42e4f37))) (k 6 11 0x8994647a6e94acc9f1364593e12a9127d66c287a288b33284790e44932b327c9364c6c42c4b17cc38da2652d4717)))))
(br 143 (k 6 13 0x4d9fec70c737e969ca2e9aacc27a9ca6d2763a5261d7348dfe67c2c192b37f9bf3310552d662d66a42d8e325875cdff1b236c3041bfc5b59a2e23d2a52d0b63a36d3) (br 73 (k 7 13 0x891068793e7923444c148e8d2a08a214a494a4891a4954688343d1d244f2c10d3244312492a2cc95124914c6522cd828489f254d231c41b6c9f2549a92b6110436c9fbcac3653cad431d3136a424a8c337d660dadb25494a46c78792727a8aa52c71b64a8d2b534d0634d22112c72453eb10a4c2d296390b428c727d2e48986679bec9) (br 164 (br 83 (k 3 4 0x1b6ff584c7) (k 7 15 0x1be69a0aaa88db6cd35a89f64894916a9224d342c2c11243cc9348c328c9e98c6c54ef2448633489f135488b2aca330d0b4f9a613651c6cc344cd38b88507354a2c39ad4d36d828c738da6618c6913d1789986a934c4c94a6996adb2d966cf)) (br 185 (k 5 9 0x87992c718c51a7c6d22c1beb129db64599e618a74cda757) (k 7 15 0xc718c6d19e539629f22c6d8ab34c4fb6c99a535318562938aaac4898a8c74a53118527538c32d4d3091e8c9b56d5269b6d9f5712943c915889cac62a538549a6db6788bb2eac67aca334b5414c92529999e8ad5ef24a782192c727c8b1b4a944a639d1b65194e8aa162a5291b6619bf7f1fe6f9a6b2d4c84985622a469a6edb67e3c34a1224499bc92954869424e21951381))))))
(br 74
(br 143 (k 7 12 0x9ca3ac713943d1d63aaca9a2edf33c919392471d27d8e48dfe67c2c2ad4b599bf3313552d9e87a8e7fc6c245478da1e42dbec326aa995e4a4c728ea9a1f7b18e39d8d3628a87a3b53ad92123ac78585ed1485a728eb1c8fa5848ac69cbfe6626a63c3e36d3) (br 89 (k 7 12 0xc71e47f18e8b13eb537c45a36998734dc8f31eaa45d29246cad550550672264a0a0ab130c2593661a4e5612354962cf37d2224d3ed9065454ff23da625cb56d9866faf48aa1630db2216c730cdf498feaf) (br 71 (k 6 15 0xb54c652930991e5263495e1e4695ec2c3fcdf498ff579095eac442926cf061926d331d7a6782f5c159d31a085429415626693231d3e34cc757833cce438879fa36db28d52d9) (k 8 14 0x1492168aaf433c9921db66187331d625193ed92364594661956af0932bcbd589572a4af8a8cd2f5498599e1cc9f2be979b62be164fb1db224c55a16af0d263af44158e39b646b5509f1d52624c69a49152c485ca57a42d5e4a4c74e50f46c9f6c8b51624a5825aa4c85abc4e4d20c652bd097a82c71ceaa3cb646a2145a96293216af11294af4aa8cad926a639b6224692c57a31db3d310a304994e4b11a494ad52646d5e224694a57a555416cdcc264694e526a48891a57a6cc4c2331))))
(br 50
(br 94 (br 108 (k 5 10 0x89966619be9731c9b1a6af0d63c9868fa9c1852717db61846f4d8df0d51b49d86a9) (k 7 15 0x3fc308e2648db0c246b4d1234cdb3fca45e4a5d94afa36579a7491415e6fe93e04a0a5237c85bce74d627cb506a30912a9aa8c91d49f12d27478525522a4b59c8e23c9d49c985a128eaa8ea4fa3a894a66259c2c2470b46d8e2470b2cd336f986113531366108957a35a71f01ac2d6f98a6694863aacd68f986a7)) (k 8 14 0x6d9be6186a29d15366fe0f4559866726a6da7c61a459ea90d930d522a5b62a4914fb242cca7679be33d3e10b3ca4c1d48585a644c86315638348924d532485354a4f29308e35a15b619e53a2a8519e639bf1f54ad442849214c3579226f8a70d69994e42e528aa14b316661c7caf548cf34c1cc974f8db549a4448feaf60a3444894a0b1b10567ccd233fcd331e3e224b55789f31d0a30c8733cc76cb34599be6395691a1631da612e5a8eb3123cc923e98a5687b1c6facc9f4987f24c48e16c71b4df2a55ea5))
(br 38
(br 68 (k 7 15 0x11f114b1156519b6a90913896e2a51e364af31ca91a9551268f2cd1f8a8499a68f1a71f2cc4abd0489e46cb246c95235282648957a5d16305162550af90845a49522bcc72a57a7516647a826d091288522f4b3648f22a89f82b34548a918e6db24cd15282ac48e2a4d924499334c9bc8912c4cd4792334e3e85) (k 6 14 0x790d44999e538351157a484bd58a3455049324b1469d41e457956df3fd7a33d82910a26d26431c9f8f8c730cdf5785894e791246916253ca5495ead42d4a74898e4cb344f8c736d6a489b26499a85))
(br 32
(br 68 (br 109 (k 6 10 0xab6392e14a8319d5269af429cab5e96c691524c9622c499aa91e850451746d54926609924c94ed9) (br 84 (k 4 4 0x19e9b1fe67aac3650aa3) (br 69 (k 3 6 0x1a6bd33ccd2c4c1) (br 103 (k 0 0 0x0) (k 6 15 0x3d91eaa91a49842abc614d96e4b962d30b169a26df2ac2f4c16990f5296236546294c955b1c5e98c21e6fabcb72ad7a6c99a519826d))))) (k 7 13 0x7fad4c1364b1129578b623e98a9499498b5429626cb1c468ea589135298c5894a6d129326161e4c949835cad1330d4e1a5626caf40fe36a3c3acc54a5896a1e4b1554424d623ad50a26c8b2acb134cb55e9b2db))
(br 26
(k 8 14 0x1d4b8a6ac92c485334b508a9a95e2c526b310a6d16228c8d1b4751a5825aa7c428da3a91a6498226259a94b6349215ab6c31d6a14956288b10e65234c67162af1668fca5995649229cb134857c2c93146a764af45e8da3c96260b64848da11edb34eae46d2342c9f96646aacd38f88d956859a71f2d8d24d434e42c711a559626d37ca9578b31744854a75234912c4c109f52d74469b526325b223685a26c70a55492e84a366c833a129b49d8edb08f31d29a0afa31d291e91a31eaad30c7aabfd7a89)
(br 20
(k 7 15 0x59d253f4d43ac84631b4c727c2d4ea5293e3f8c485a66919a68913e588ea5a9b66914a489921d4912947932616092648f2a51564da44fe58855b7cc93fc4d94ac73344b94a1e8a9a948b25c8f184f246b4d12bd0bd1155ecad172cc3ab1e1617ac913185a7a8aa3e87b1c459363994659b7c4ad0f5e8da4c98ed344844af469b1ca92d4a55888f1cc6315644b1cfeaf1521be6392747a257ad9)
(br 14
(br 68 (br 102 (k 4 7 0x2f46d294851e46fc145e966c9) (br 94 (k 6 13 0x6fd4c4b18451ca3dfc4b49cea95a1e4fdf42396637d7d13e8ecc521a9931595214275630a4e790dbac88f6cb12c08db4d6f22b27590a92485271e50b550b32adbe6992363d0448d8e6d9bec9) (br 54 (k 0 0 0x0) (k 6 15 0x1229318e6f952af03ca8282914391245d549b2489322a50527c915881caae91b1cdb64a1451922548b32a55e27c51aa4d9244992c463b250a75)))) (br 89 (k 3 6 0x4999e58a94cd15eb5) (br 143 (k 5 8 0x61a3669af4858c7171b443da685a36c7156999869f) (br 152 (k 4 7 0x932f43aabd4933c57929524695e9acd9) (k 6 15 0x639168524caf0913c99234af4d903ca0a67a1562649226090519ec94254a4c99a42cb133d6a8f0bd588bd1a4b18599e6cd9c1e8aa2e8ea64922669824c849525092656b55)))))
(br 8
(br 56 (br 143 (k 5 10 0x29631cff499570b2966facc5154b59a17231bf331332cdbec30a5638b12957ad3) (k 7 15 0xa5116852bc64af46d8da4f98e4cd295ed24d913e1b6ff2ad7a2bc4cc2d8e6cd542f46918e45abe169e89f2f5262f5621b469af45b55caf8a893679b216b0b15e4cc54cf366aa8f0db22c9f42aae1fc892c57a4555e335b22f4692bcd947d9c52962428b64c8d2578894e4b51a57a6ccc40feaf859622f526679b2b3)) (br 94 (k 6 11 0x7527d0f4742950634cb323e568793f7d1561a5b669d543a84a04bd2a470b454d9184a341156599b6c90f68d) (br 70 (k 4 8 0x6f5995636952af16236a4c69) (k 6 15 0x2bc931325392e23ec96393e6c916588db28d528509f2cd1f2bd4a6c885115055898255045529629a974548b13250a751621e922549b4aa992cd))))
(br 56
(br 143 (k 6 13 0xa51d4a4b34b51be61885acc7352da68dc853f4d47fc5c859666190b23da699a36272d3325febd1395593932616247392968369a3687b1c318c7498e65596646dfe999869f) (br 89 (k 6 12 0xbd3043a9123f97a6dc2c448fe34cc936cdf5ec54b10bd8a96c63962619b66f83ab1cdf5297a9333c36d7a60932d9) (br 71 (k 6 13 0x692f42d5291d4895e83faf4c757c2c26caf2658e4f97a9315e27c99325273d0c91e47f2257aab8c930499498d346c8b57c54578d2498428eadf31cb55eac4cf051324791746d5e99ad9) (br 152 (k 5 10 0x851a45248985a2a27e52bd2bcd90a54990a57858a2a794a549224695e9b26b) (br 170 (k 5 7 0xdb10a9f06d9adfe30cdb55af489a565c52385b1cd9) (br 53 (k 7 15 0xb52c5b690a2e45a1434c9b8aa1658af4d918eaf1620ea64b1d4ac08c76048b428d330cdb2acff1a632616c76057a23685b1d5e36c7f0af649825ac2ca2cf5330e663a9ccf18e5ea6e926cde422c6d428c7578504c9bca97655e8bd17ac9064994252959e926cf044d43160526578ff31d7a25f0b52d33a49b22f4d9b688522a58af4d92becfaf) (k 4 8 0x69946851565a93e51962bd132d918eaf)))))))
(br 94 (k 6 10 0x23647aa436c932cd1e36e6e3249190b1d4dd56df2361572324e1658d272948f6da26c715e4591b4c5356399aff282aa83c9148b2c62f95edfa992946cff25898a3ea526cb33091ad3) (br 70 (k 5 9 0x4cd230c722a42369be54abc90992588da931b669) (br 102 (k 4 5 0x26c57a8c579b26faccd3) (br 54 (k 3 6 0x23e98afaa0aa4b1) (br 58 (k 4 11 0xa32a4af0c755d1f2bd526c9224c96231d9285) (k 7 15 0xd30b463952af0a33c892930526168aa3ec92658e2653e6c91608ac736d271b684c84cf588ab19e9b11edb1b23ca8d52850db64922588c727cb347caf529546381e8ce48a3e852bd524c9b22a445588c72cd925d)))))))))))))))))
(br 80
(br 152
(br 109 (k 7 14 0xda5e59d9a951165394a97ab1075388932a52a9ba922951253ca43f9164b952a5a366f929224549d69222d4b49c6391f6334d1bce89737d1bc7869cad1d236755ec2c94cf41be25cad752730f27d2a187555d4ea0df2652a53a932b27c6f9d68ad9) (br 127 (k 5 11 0xaf1294f51f9589b24d3e9cb1c458da113a0ad653cad39639524fb64d3) (br 105 (k 6 14 0x43d1d0d9525aab0aa639a5247852526730c322ce72946c6c926d51b28f4a823db258a54db2b2523562a58912bd1230ba368ca8ab663a5b8b79cacc1b28fc8c57256a58591d29c25c2d3943d26c7) (br 91 (k 0 0 0x0) (br 97 (k 4 7 0x2febd2cca921e498ea9521e49d2513) (k 7 15 0x8994629c95559372b1564994642d3389af4a927289a6e49956b317f2554929d564d946524a7498ab1b244a8c9b17c55a9d379184ae46a0b6495c546f4bc8aa7aab898a0a3aab43c6f48e3646c9344d3e2ccc7a8cab09b1ac964752b59daca491547e7217b1326e3a5fd4929c2326ca0c4c5a8f47595889936714fa4c5767229d1f8e8a717b139591db3c8c4ad1b4993655ac64fa9616c7))))))
(br 164
(br 109 (k 8 13 0x2acff1fe30e4e26e7fc4cc3978ff8bcf44d50a5e8ea5289737cb1a3a64a6e87c9d3d4994f292365eca1cfc3f90b632528b46d8e31c9722d1b5493945c30c8f9ccad4146c8d98e47c75296992750517415296fc2c1336512254a34ca2eaea19425a289fcac2a54531e569bc6e0a43d41424beca443e56a89168dc152a4e5274752918e949f4993a92711b618de539163ec754111a93c24a2ca446d1aa9c150ad9) (br 111 (k 5 11 0x1a71f4e513364c91a69351cab136898b32a5b2c309322ca363956a2864d2e7aa0a0a326530b) (br 105 (k 6 12 0x29c1ccd549873539b2216160e69323d172b1b24991b399fe4d4933fd171723e3fe1623a9eb54956cacc8589cc2c6343d4a9a9172c70b499fec70758fa52127395052985912bd) (br 97 (k 0 0 0x0) (br 99 (k 7 15 0x94d8cc645ae61168d54e865585e9577d20ac93fd46256a1a2ea5a3e94d8ccca7f2727e9b3fd270b1098f9b21169b22e5a916af49cff85acc378a322cb324dfe4f95624ea0c75054f49f858559fe4fa16992d5098fc6c559165188b117174bcff6c92b4fd4b50d414f5374bc9f916a0c9e1713) (k 4 8 0x6a9d455a9c9308b46d462831b5493e4da16d9))))))
(br 158
(br 143
(k 6 14 0x1354a5092468d875a1905c592b27c10ba29ff174ff1739247294274625284cac9f5c7220b795b4ca9a36c32af8e9510b31d3522da655986a7)
(br 108 (br 106 (k 4 6 0x699fe24cff63cac4aa449f) (br 102 (k 3 3 0x4a4c7152ff) (br 74 (br 79 (k 0 0 0x0) (br 72 (k 4 6 0x28a9491e7f9ec54db66996687) (k 7 15 0x1150ff91a6697a2a93d14654a494a9a2c2c715c8f1b6ff4a72a2c66fc8d4b4de8a8a8a32ccdb30d4182cacb4863c8d4bcaa2a3d1fea686391e7fd846595d549f9094a5416554d25353416574712351cd32c6569f96667))) (k 6 11 0x41453995291666393e0ce64b1c6492245b6c9f46dc41d0ca1f46582aa413ec782d745c626388db45d2346d415460a2269ba349f6d595614aaba8c334e2a6d)))) (br 178 (k 7 13 0x22e95a370b272b14a442d4528b2f14f1749d339c92b54d39324bca836349d1b948a584d748b90b9789f58a4e57d6f58d3f49e52b4a3684e145e489a973914b9cb1264d86165053958869b1cdb45d4f710c91ff095396936b091d5624fd1b326c24acc94de5335) (k 8 15 0xa908f26cb585a36c74a41170b639a654986a7224558df4598eb11aa2ac94acca942dbe2a58612923ca395a5428d2b170b744e5648a724aacda614a5a4894a5094989524c8955cac5295649ce4538932cd4a66b248591324d3655a7d8e0faaea6a8da4c8916aa2ca44d56ab126a2c952751b469a4e2aa128da9431cab27d4e1d49f58a55b7810894de52272a0a12b4a52e0a549391784a533522f85588db30cab4cc61c9c8bc4d4e3fcdf30e2b57))))
(br 188
(br 170
(br 154 (k 4 4 0x17323b471a7330c338b231f) (br 132 (k 2 3 0x11d2a55d) (br 168 (k 5 7 0x8d5f5154141663a8adc48aa0ab8a8b851478ea735d) (br 160 (k 5 8 0x1152d4d51276963a31e2b710b19c91231e2abd0db6ca8e9994e63a2aa9) (br 142 (k 3 3 0x31d47256d3) (k 6 15 0x3fc31d3f36d6a3290a66889afe9bc2ca7334639fe55a66b11fe97c551f5e8db3fcc4b3e6ccdc365b75bc28b32ac55a2edf30c6cb6d5211356ee63ac2d8955cbe99ad9aece42bac73fcdb9cae305))))))
(br 62 (k 7 13 0x31eca14ce58d45479474b2a3a2aaea8292934d4a8a9b436d7427d1ba3a6627cc74e62a5de522e7154a77254d276573a2731551d29c794759539325330d344c548dca70256e3f350c353a668fa166ca2aa9) (br 50 (br 137 (br 108 (k 4 11 0x4fcd3b2b1b3935575425152a551) (br 138 (k 3 4 0x18f355c4a9) (k 4 15 0x26e349922c8db65635059caa2a6a3a549ab0b))) (k 6 11 0xbd18f9f335c9216e49b2db52d051128a8b5499b25f23e85a2a3a9456c9c41d46b1fe522a62a1b4a96c869c5d3385cdc24f29365b6335566186da52594d5a6a7)) (k 8 15 0x10515d2368fcd73e6da9636e0b5b105c08ff334d56cdfc454b5414d5b9b026cc4c8a9b2604932c51536449a36559b6232f95d4fd3545c84af4a9ad8ae99a6d212bd2a5359b90b4cd152baa8b66262f4a9539714d45ad74698d585a379f1a6cd7245ab6c6a96a4e62a6ca131322a858d938d9d0526ed45eb3254929456ba9a8c72a463abb9f724aeb345ab6d4b414a9b32ae8b19a99a365b65469682cdc9a156c737c9ca1ed322e6f96adb1fe2f5a642cff2acd36390b365b75b1a634d23639296da6bc72ba9a91d3254743eb7b508b27ce628d8e2c4895595d4d5aba32f84f9b75d22a8edc46daf4a914693cd54e2ca5aa0ac6abb39455094755126658cd6279d1926d9152c57a5499f36d4b4149a42cb13648ab7c58ad5099b8639aa7fc2c91aac55b6cc318e6db4d4f85))))
(br 194
(br 176 (br 108 (k 6 15 0xa58df9bce49f324939534fd3794d757526e87a536528ed55549baca6ad34639fe6dc14619beaeaab151fe9ca9b450852565309) (k 7 14 0x4b8a535469a5702ce937b28bae04bd21f65538711465590fb2a9c53e74d62378129caf594ff292361be63a2f5b498934a85bb4cc353c7ca8b024dd4bb2aaa82a9a4a63aa2c2c6993e14ed31bf0b30e7228e9fd7c85cdd0f949531526e9aa2a1b695b7cb515647b0c9baa648efe4fc5e7226ea3a7f2b2473924f1d1a6c6a7f0f27e524a712b1)) (k 6 15 0xc95a452e1636e5ea9a46619236faba1930b4551f8bce5710df30cff36e72b8c1447ea3354745163e6ca6b09))
(br 200
(k 8 15 0x9a97ac92a436e828e8a98ab649992a5497b890d5255b2549922a62b7118f47e6b691954aa3a9aaba54c248aa128e9153565224f299a8c31535b8f84fa3a64af4849939957464dc4a90d336e1e64ae28ecd76a15da2b64c9424b4c55512e31d11d5e9532912b43e5335ce8d95a4c94251d4a494a8a8fa16bd193712a4b49695aa8335329094cd1f5454d4551d1937122a99af4a9061da48934e3e9995335aa88aaeb6343d272a31d3aa5fc9f9ae049122a4ad0f47653691866faba46d17a08ff8aa52d92eabea2a9aaa4949455d551555296cc252b61)
(br 206
(br 176 (br 137 (br 154 (k 3 4 0x26658ce4c9) (k 5 15 0xd09627fd8cd385adead9175968e99ce4aa999b2d44a8a670945458a2b1d)) (br 83 (k 5 10 0xa324e16c737c6f91542d7163aac4aae263b4cc3186698f649d296f96edb1125499251a4f35) (br 155 (k 6 11 0x12b12b170a64556a84af4456ba3651533f298ba125ab1c2ae569189369b7c69a164e541416a6ff25282a3a5ab6d35) (k 8 15 0x12751485ce533153352169982c4a5626cd0c6c962b32468ea2a42e5293a662a66a052663f9392a52985a124cd0b62529425260c72c8d3396252958851e73455f575355051febec55b3a328aa3a669a9294550b27299b1294ac494a669589f59b6747c718e9aa2e548c74d73e5759a365b657696828d35ed7154cff2a4519a655b1c84a3a93a52db10995a5299c5c9496254cd52a2a6c72a494a4edb45c9ca8e8e993350b866c55452d4d5272589933541485a1245d2946cff354c76c9629514d6c37c99a8f0bb99152c4df2530ba190b4246aa4c9cb1294ac46f9fe639aad9d1885c8d1b28f2949c8bccc54cd44390b6fcaf8e454cfb06a5a0b2b1159ca6a751b6916349adc4a5a37471b6638b685c750f326b65f)))) (br 132 (k 4 6 0x2bb512256532a9aac4aea3ad9) (k 7 15 0x1b32b45c999335d224a90aec2caea9f1ab289522e99af56259d2b10a3a92b5d1b6a96cce42c45753391a4e54b6673451925e89518ebd9c9531547499cd4549937115d2a5b258aca8ada4665ab656568bace8a8d9456baa2ae25c63a4e4893266b51)))
(br 212
(br 170 (k 7 15 0x2c50b454d905954649c2c49a6ad310b9ca3a84aa29ab6d8e398df216c736d56504d96aa9c6d84be7284b651f15d9c9928ec2d1563afa4550b4ccc336d5636d172f5fe6ad6c4e51d85a2a475b20a8dcd81596728ec2c9ca12d94558e22a9ab1d564d5157f9ab1312abda7e6d9094e48eb6557ae952455475e8c7d1e6b37) (br 74 (br 108 (k 4 7 0x28e9fca5514150922b39) (br 132 (k 2 3 0x1a55d533) (k 7 15 0x50cbf94646b2b5124453a1614b294ccb142cc6c547339195a8b92488d2ca53342c9ac567259069ad434e7293948ea58a16489a48aa161a69342ca79491542ca7c79e4c6a2b9932b892164550b9c95142cd369216a9))) (k 7 12 0x1527f99b15414d51134162aa8962949295ecd4416b71f27e9a933366263885e9531722b5d4fd712d335a192328f0b4cece186a78fed46d9664f91547c7fb2a93ca5994e4c99a91536463a2e6dd6c589b33736ae2365527d)))
(br 218
(br 176 (k 7 15 0x10b15313246b308e9939f2c78312a349930559e1642d66424c927d0f8d88ec2cd94d51589b1c5e9525992a89b0c4a46ac5d2a4d5664e46743d8e15d8eca5694257ad311b56d138b939a98a79abfc26a5a8d34aa4c69a46a79492927d1d5891d4161628b2745d2314591a4f394244e5435f5754a8ca5f50ab2ca5b2db) (k 7 15 0x22b9922e6d91f455529a98d68557aece49c89ca2a95dcb420c723f2abece515ae9274bd5d48f3236d5dc0b64365654cd1f9ca8a8e97b891b25e952c49929adc454ebab2a6b691b2b8b324e533456ba48cc94cd1f9ad448ea6aae95309))
(br 224
(br 170 (k 6 14 0x5d58da0a2a8eb02d923b89089b65652c4952a68224f418ab03994d4a691f8ea6b691613fe16b295b2563e2f48ba54a98a86daa459d8e6da7e956cce44cd1f589b309) (k 8 15 0x2728ea526d1651d672baa2aa6a3ac49937122a9ca5264cd4a9133d088ba7ecfacf953548793e9ccd65226a85a3ac6ce47facf292a62a2831542449e8ac6a2b392bab4a2b296c894da5993656295115369394a4c99a9522a46072a6aa6b29079949529cc549ca1236e528aaead92c52a352162a62a4a5452a5b21b4a9216bd193359b875364e245445672c4993711b735186bd186a953854c549aca50927294b652a65))
(br 230
(br 143
(k 5 10 0xab3169ab4cc36ec6199f52d05268522a4fa30cab4a93527e9ace509aad6da3)
(br 170 (br 108 (k 5 9 0x4573245626adcad671454551d6391e6ad7449e828edc46391ea9) (k 7 15 0x1994bd1d5c535163471a67fccc2b72b45d532ad812a255d74a99ca8a8ec2c9c91264ad2ae95315312b48606178d266b145672bd085e3499a6ab1456722738d2c4895354747712b8ad22c48963515b0a138f)) (br 173 (k 5 9 0x3fd8e4a5b68ba56d922a4a68632af499a7295e0573) (br 137 (k 4 8 0x13342c549ff15b9e2c8ae048aaa2d91b343) (br 83 (k 7 14 0x36d2b216c5dccaf186c5af46da7e62d7bab18e6daf68be0451e569fe3c31d1736d716b4b236cc35497a9a98b216c5dccaf2f49feac85e3c99a2f814a8952a5356ad8f604fbd90db6c9565e91757703431b626a63b4cdbb9861cadaf36d3fd58d330d5e52d3348c859957a18ed330cdb6c882b072b48f1fc7) (br 74 (br 227 (k 6 8 0x10b0d394a168aa4c5cc699ca52b122a859638f1234a62e48d8e6d9394254d4a51595849cac9127d66d9) (k 7 15 0x1390c728cd360652934ccb99262b8755ec2c8a9fc11e55dcdb92bdab2f4a3e3c9a9a672c48b51b46994ac46957594a8a133d0a4f45605a56558d5f5299c97522f45848c73fe2a147a2b1b3927295c54baca7b2d9)) (k 5 9 0x364c09b2b997c54915665714d45fb9b027d2ba36952b897a9a983c78a9945cfa96829c6e64d)))))))
(br 170
(br 155 (k 6 14 0x4e51533499a2ab542436ea69f8c0aae6cad3994256195a2e9511d5a5096c8d99caa2998d9585698aaaf5d1b28aa12a9266ae95d27264d062a8eaf463e8f35) (br 137 (br 154 (k 2 2 0x51d33) (k 6 15 0x93a66d9224a91174a834ee6c0e345e9fe558c72acff4aac55117b6585891a5f5d2a4ff6ca673917b255334fca99cae2b4ac2a3d3493a667fc546c992b0ad297c7458a4e9ca6709)) (br 173 (br 132 (k 2 3 0x135574a9) (br 168 (k 3 6 0x8fce51522b7157535) (k 5 15 0x246d8d75b2b296287a662f4a94fe3f394749cc55355c4b2a5eaea6b69))) (k 7 15 0xc72a4bd4553502f54649b1cd53fe1631cdf558ab545b6618b8a6ac736da6a713e6397a54a6a1151b7394258e7f9aa591b735135639575d1b6a0af4a95393428abfabb39cc9394757a4e51d666d29aae22ba9ace51532682849c461a166d8a95a4639ff391b3091fe55eec6da9682d86565450b246d9456fe95))))
(br 50
(k 7 12 0x37d3309a9667254c551f1659cb6444cb36f89544d864a4c6afabaa52d96d86cc151d225354558f410a5369394a52a54834364da54a6a4551d22a6c9b4a94d6262a54e4d66e7d1371649594849a55694a4a98a94e8fad45d5454cd1f5e9b22836553539cc95309)
(br 38
(br 74 (br 130 (k 4 7 0x6d91527d8e7fb644fe2469) (br 137 (k 5 11 0x18bcaa6a8a915a1ce49a9aa69624a922a6ab6509) (k 7 15 0x1a356e526ca12d31a659a86ada375f43c849b242e87372baa6a8284a3a5762a5a9392a5299a9ab8318e7fa8ad296a6a87fc5707c90c334d4e6cb34545095351dcaa8a9ab6c47c95d16724263a3fe2a6ad2c6c8fe8aa164a5331fd1542f4767))) (k 5 8 0x16b5d27264dc48fa2a31d5b9c91260cdb59e5264cd447e6a6ca2aa9))
(br 26 (br 74 (k 7 15 0x42d1fa89633920a31d625913557673992568fa6a8ea8b1523ecc8d32acff6662a7962423d5b31cdb3fee62ea93454b1d58a742c2737369946932c71e2457a16253b4cffc0a3f2922aa912746d1fa2941a6aa22b6bfe55a51b775948c73fe2a18f956946dd15159cb645d54d1fda594a8a99a3e0c3a2aa294cad0f245b309) (k 5 10 0x9f25264a3e4dd135993e6dcd44e5b2c4993710b1389158991547eb62ce6e6d10a8a96aa9)) (br 74 (br 143 (k 3 4 0xab30c619a645f8f5b) (br 108 (k 6 12 0x2bab3b5a68569baafad29ab2924f4524e9484fb1c8ba3eba26f5d82905d28a5c8d27a2ce427d8e7fc54a6a8b09) (br 132 (k 3 6 0x14e3fca5a551533) (br 84 (k 1 1 0x115) (k 6 15 0x9cac49ce644e562571fc7506958a4ca39655b1a7330b1546730b2561a7a59ab7a8eb1aa2c5485a2acc9e5891264ad4e85a36478b32e74359d8e29c8f619fe2d4639fe59f03955d53549db729))))) (k 7 13 0x29436a2b5d66449d5d9ca9a64a3b7125299a2a44993352a46d9529a8c736d352a7168fd6cae8ab34cc336e6a54a9ca8a9a8aa3a14b394554d474c9b89522c58f5966a23b712a535a1c4caeb32549299a894eb55d22aa94d4ae9529adce8737)))))))))))))))))
(br 152
(br 62
(br 143
(k 7 14 0x2725aa1ec727c4fc84699864c8d348dbe33cff12667aacc352c63986679ff0b46ed6998d312667aac58a16678df498b66cacf8e951662576a318da4ad164f95234cdf9091b34d8e9aa0c5a9be16363a4e992d4cf37e1661a3637da699d2431cff49906304df55a662aca99198625e91a1ec722da6a7)
(br 108 (br 109 (k 7 15 0x8a3684194e9bd0453987a55a5555488990653a6f4137d622c48d60c542a6aa2826194e9baaaa926d1a6099455552132a926d1a6096275054c3ca6aab2ba093f22eba3fed66f92e37d366089b4c967545551d5664f94e95) (br 99 (k 6 10 0x10b0a3859bc44d46549621ed4e9bc8c449465388ea2c8343d629325641962539522f2992a672ff07fa8c8b24e169f) (k 6 15 0x15515244932699866facc2c50b30c8d6a9364a91e8d9462dd6622d1b49d0b28c9f2a5fe2a5bf2b12a879be5493f3f))) (br 164 (k 7 13 0x16a4a932609126a8b52a50b0b4cc46c85548b56d966cf0c75a92a6aa6a42ca4294a92247585a66948a94d4b36796c31cdf34d4a5048d555821d45110b20b512c984638ea6090b33d47414c24911b3089260ca56a93) (br 73 (br 199 (k 5 10 0x162879164bb6c9188b43e2685b1cc3166cf1b659887ac4ab45b7c95956a3) (br 206 (k 6 11 0x23631da6a51b622d0f6386aa2cb331cdb4d50f6fac45752ba087a256d245495294f22251ac1042d3d90aba4a9a6d2248c72ce72b5) (k 8 15 0x163590c75a94b390f2990c737ca35298231ca712b2916f69124c15a8c427c8b31d6a4692a44932116278b2b5224991b4956a8c71b4db609a419e8a893694a56a4489543c8327d624c8c752a144c83aa1ec72149728c63b4d4a14a4a9e43d0f369554349128d6086db4c4e51d45a1ec703d12c851e63a87b7d6235445983294e489ada5391d4d52a79272495aee45447543db6458db9fa565995112475455296388b25d3e43c4ad3785a8e67a2a1c8936918e6d9669918252a253921e2f9069bca6e7ab))) (k 4 7 0x55a2ac73fccf14ec318e67a66d3)))))
(br 56
(br 108 (k 7 15 0x2c458932d330c4ab7c7f9b412b22dfe8dccd464cd626194e28ca76faf44c92a48d296f99eb3093af51b7f9869f11a6684ccac8343c9fb583351520c754ca8c9f2ceba44cd327d4e146959370b4a5bec706fac52a608c35e4a72cd7adb) (br 143 (k 7 15 0xb4a64588ea694cc99ce5290ff34ccf61d6a334cfb5849c2cd32cc5998f236f8cf61a676d0450c56636a4237cff4857a4f8df63a0c2e6c73fd2641956182ab91a662432b31da661a9c95b6a4fa1e8e86a9e84fd4d0f4fd35ac9534fc924d45ea6a90a7b79448df30ccd304b5126d21bf2b27d0f4765243c9f26ad6de4b6c85a9162bce65694ce442d4cf37e16618b543cc38d8b530cdf69a6749) (br 164 (k 6 11 0x12499308b55ac6398379182db30cea2f46d264d5305130b0c134dfe6190b414b36fccc4f9b659b3c1256a2154a214b530869608b50ca5a9857b29) (br 171 (k 6 12 0x157231572b17ad33fc58b6c28ed33fcc74a879144b5b68a52d4c132ca49592948da64f9ff3311b7f9be2f5b71514e12a46ac469a94c1498d5304b534cf46d966cf) (br 94 (br 213 (k 5 11 0x614546f8df1bd620d54e89164692167fce4448d29cd1d33186aea2a939bf29) (br 220 (k 5 9 0xd33fc355554485ada4d22c8c3ac6730b2733310f639b66990f6fa4f29) (k 6 15 0x61a56df3fcd30722c4f20e4d2cc9734480f45558af29bb6a1c9a4589e46f94e89b4c2c6f94137c876d55544872bc8b255673152733311d43dbe6d9fe1a6611a67fa151549ee729))) (k 7 14 0x13943d15639be9525c31da62aa94295a6d51295e772c10df28d4a5a48d608c46e495a36d33fd2a4acd39fa6a4a5155992b4e487ca53d4558e2d29cc558d5e52918e53e3c62af0c72555e690d357a7e9a83a8cf0b21f296393e85))))))
(br 50
(k 8 15 0x94a3ebd354cd30431c838592667956698bd295b6a70d353e1c2cc9f6a95e6c94a991aa5297a21694a6abd264c1295b667d042cda667ccc28aab2cd7a6a99a2f54a36c52a1eab54b7c85a3e679261531f24ccf15259b653242c9315ea49b2d336cab47db153863a4cff36c599b6cf15e5eec56a16e53b4c69b3d860c2449b30b4f5150b329db25a8b5365263657adb30c4a6564fa8eff182cfa085797a18527506930b2969183e2247f1d5b1a9a4f1f1055a5398f926abcf466c544e52b36e46a38a985b65be364ab24659a26df30c5ea429f929958ff33a1ed30935993e90b3e6695)
(br 44
(br 74 (k 8 15 0x1572ab49216a4c7c2a4b19597ad935487a664f4d92c5aa24690a9cb539893365397f8933651ed31aa399b253962c3126428831a4bd28c933788fac49b28d164f5152931f4c82c5270b2163652191a8cd353894a4caf2f49ca471f5256ac718649893524d9478ae22549216d96aa6e2cc9363b7c237212cd358f8d527cb3498d22cc9f6cb3c2656a528b5608379864d9674127c43e824da2ca71166194f6b1621487a3cb7c1848b2ce82c16c85b984a718ea391edf30cb55e88b29c992d4c337e92db) (br 158 (k 4 6 0xaaabd131a4538d2b6c7cd9) (k 6 15 0x5ed057d14a3699a5e8f41e88a45945050a282d244ccdc608a514aa299a85364bd3cafa14e519be4ca946d1144ca147a2a4db828a36d2345e8c2999be36ca334d4e2f6263510a6a97a2f48b265b755)))
(br 32
(br 74 (k 8 15 0x2ac3db4cc33fc69b3c638df588df6a95d33a3ca9d330c5821e4418c2695a899862c128c3988334ad71e930a76998642d8e2c4a71d5be256d337ca92cd3f25287b1f5634cc337c85b1f3a21690a2adf31f1eaf0b530c1d58e7f9ab6b5061620d0f1d6661a4856788d1454194d242259985a66aca9229c3911a899488934847a52999a43907a8958af4264794e4a95256a139cab4c7561849c2cab46c95a8eff33cc3b58499070b30cb334c5e98e2a5599ac8dbe4ad391d50f48e671f28e8784cd7447b0ca737ed20c2834e4a6cad0f2149797a7f95e750fe39851a6461304ea1d5122a90a3daa98d554a4a7f47199526aac6cac2112caa8ff95a8e519d4679b70f0a94792bc68ea108db4ad6629a08106b34cb1d3f36cbd2bc94a832b51d0f29cf2d9) (k 7 14 0x6dc743c95d4d6825d6d2828995f5414178e2bcb4af4d9daa0cb4a0b4921e8ecdc2ccdb5284aed237ea630afea3a1f4514b755e9ab6d0694690a1a6851d57a2f5ab5523e6c8c26fa4229cab5e861369b629d5235))
(br 26
(br 74 (br 143 (k 4 11 0x498c65a90667c2cd32acc318630e4669b7d33) (k 7 15 0xcd252449626a8999e48960830a7a8a9633912734ca56a9310b29c7f3c962354d237d1254abc16a61148df44858913694cd293493345672bd1be27d0f0c3b8a8e8793f6717c75a08692a4750a8610c430856aa18258953551e834af4cd304a92c51a15e53b04f2d9)) (k 5 9 0x2a451956679a66da9c2ad8e4f9b66f4cc549b6df))
(br 20
(br 74 (br 143 (k 5 9 0x9cb0eb530c7f96a53956679876b1a62f57131d3591b7d33) (k 7 15 0x34cdf448df34cc7588fe53abcaca929c8a23493337d125388958af431d0648d4b5a44b0f445acf41958a99c8a9878c34f92b43c9f448a0b2ac398699ac40f53661aa4a31b661a7c8e21e4fd048b19ea334d8730c51b7d1e5052918e6f9866dcac9f4e566d9)) (k 6 12 0x752c46aaf4cd2940bad947daa31c51ed2bfaa745654610c2d55e86395eca952bd52db44d4a98f9b33d))
(br 74 (br 143 (k 6 15 0x5a5394a431d29356168d956378c75a99f6b15669a9c23da6c309320e16619661561dcaca92f5715acc7152accd64669b7c618d330ca737e5643e37870d346cab7fa4733) (br 89 (k 6 11 0x1fc5258e5a9be57a4c4cd2949a925b252288df44962bd0dba087a94861224639866f9b675156aa0ea186aa1518e7918685a5e3d9583d9c93ed9) (br 71 (k 6 11 0xb54ca523c8d2930ea3fabc8599f4903ac55474a4f234af436c7f99ea334e820ea87d072a33c5895e151e516c39860cf411e5bed9) (k 8 15 0x354a5214692f4d921655abc27d0a1a66fb54732ad2634cc757830a24395e8c711a1eaaaa3a724b07b639aa3999c61a7db25f0ab31d2618254ca50b126cfa48ff31d5e2257a15c73354c718f690c2348ab55216618bd5195e58d05b215663a4c7fabcbd0e67f9aa63b642e24c61abcbd2aab4a82d92d43a830a337c850c23a8b52ea644c8a23905144ca53913d265295a9aa694986fc2d411a733072548d32933e9231ca31fed346cc357830a42890e57a27c8b30ca71b6539876b19f3337caa854a98d258834ac4020ad05b23b07f92d0f18251a7c7549869986b11130b21e931fc858e6619d55e0ff3cca4b12826fa24695e84c93e288d2448eb0b11254ca69224c85678a327c5735419e5624c9728d3e878eb412168d94669e1c1d50fa091a3c90fc3a2cc327f331aa87b7db247)))) (br 158 (k 4 6 0x14eaf1a42a54e34adb1f19a6a8aad9) (k 7 15 0x85154a51edf44cda433516379be790db5ea6b414144cd7a6caae4cc991337d1e54141507c70d3428d2579b25057bb507a28a0b491be4ccdc22a425895227ca92650a2159a6a869a14479ff154d4753557b550bd15285454d541541458cf99885454d5334a514aaa90a8a9e5056f8cd354a55053231ca948cd336c69c7d4f6d))))))))))
(br 158
(br 62
(br 143
(k 7 14 0xd352c4d6b30518e7fc8c85a9691a0a590c92d6e2246b529575415522134b48d055a70a3256990db4afa4682ac3b518e8b96d598c74f8a527c8b229051551536971daa429a9c42c6c73fc9f4992127d5691a6661885b1da6a720a18f3936509da959545aa948d3139366aa94a46afa0bb52beb4a0b6db0a545bc63e06369faa246cd3b4933c3861cad0baf84c94e6996a6fc2c69a127fc5e9749)
(br 108
(br 106 (k 5 11 0x2c646619be7f96f2b1235055195a4f5516f4712a911669f) (br 148 (k 2 3 0xc2b2a95) (br 74 (k 7 15 0x5a54111b39a6e7f92b5553927d8e4796722c61a35750f56955552174458e23ca358211aff66d845553908b468baa90e43fd526927ca0a0a911e448d623cb04cdb087fcac9f245093885493f055d693b5) (br 138 (k 5 8 0x3fcc7264cd1b65196661aa4aab04b0a5660d7585) (br 170 (k 4 8 0xa908b54a4f05027ec2b133499b888a55) (k 6 15 0x2cc4fa362ce5bd8c17c8327f4628cb24d98f1b4fc8da2d520c38da7ea92259227cc7614a958c1575))))))
(br 164 (k 7 13 0x30463ad4953548da5e939b6cf2249bca42acff33cdf89913859b636ec69994661a9c1b659a452933a479250905d639aa695a93231c9f13f792cd4a10b4a58e69cac6d99f47245820a73ab1c9137d9293) (br 192 (k 5 7 0x1625ab6c9f1a985a5258b1c5a922449828b1159a9415562e3255982a5357) (br 199 (k 5 9 0x12b0df5993e752428ba37931b65f2dc574975856a60a2c3fe4299a2e58e3637e2694a5757) (br 206 (k 6 9 0x4e4b2c24c9355292e29a95d4d6af61272aca52b0971425614a6cba905fd4b265b853ad4c14595d1b494c86af7926e368c9908be27d4e89) (br 213 (k 5 9 0x69aa699d05173fd2912942539ae939b88b331c9f17cb716a8b9082fa94b722c55414db65) (br 220 (k 5 11 0x1096392e519a6a52549116520c6b639226fac494ad24a6f284ad463922c9) (k 7 15 0x4e4c91791c48990aba2d66a3692a4d0b184ab294a724f8c437d6a4c9aa64982690df529565896a37d66318b12ccda5b93e34d1312b49d1746c4dc995d5c7530b4a4b1638c74e4df414298925bac251ad4c145d941564f96a8b547164ccc334eaa27ef255521064c853546d29639d4631b49f0df34c8bd55296d97cb716a60a2ecbc7)))))))))
(br 56
(br 74 (br 143 (k 6 11 0x5542c4c12d51666861ac47f166cf2b14a558c12ad163659a911a65995634d9a670af1a59a52962609d49f) (br 164 (k 4 4 0x33d1319a6cacc6c95f67) (k 6 15 0x458be529826dcac7527c33458a668a8ff679585f3389cad2cd304ea488d324c8b2ccab30eaeaf19a32ad6d854d29b9120a32e042face66a73715a5094a6561fe6dcad47339222676717d3ed9))) (k 5 9 0xb35291a304da9333422a6a3693e45c7c31d4a668da45abc3699ad9))
(br 50
(br 74 (br 108 (k 4 10 0x6093233aaa9c92266acc6793246aa4619b6a7) (k 7 15 0x34cab30d4e8a891a36c737cd3448fe34d1b49d9e15661a9c7f33c2a0c3538fe67d84b4a0b4918891ca5090aae255231eb294a7284d846a99a8929682d249a33c8934c7c61859526161be67264c1448fe30d4eaf0f23f95e6a961525ad4e49f1756a93)) (k 5 8 0x8f95ec1364a918e539a6498b32a55ea511f3656689869859a6cd18e24d555993ed5))
(br 44
(br 74 (br 143 (k 6 10 0x6ab4cc749d4b2529c9a346b225ac8c45c9f29d676c89f4ad47a489f51eb258ea3051fe2d685d64d9545214272355) (br 164 (k 4 6 0x94a4caf3644999e6cacc6c95f67) (br 87 (k 5 12 0x47a35812d423cd9699aa619be63d0436557959239161c7f91e42d8e6ad546996685a36639bf37) (br 108 (k 6 15 0x141127a0a6ed2a4637e0a656ea49d23aa861a35912ce46e942e91b750f5555489593fad1758248d9b6128ea886daa323456aa3c8b13367284d14a08f3290a76993661833335664fa52d5) (k 3 6 0x2b284d854535529))))) (k 5 11 0x15ea9264c90c93fcdf34d5e34a926cb3428d2619291acca957a94a4a6ad5))
(br 38 (br 74 (k 7 15 0x23b22aa91eb14547f29c6395659a245793e58872549220c4a927c1cb040aa0a1eaaa911e6c23526aac35111e8b33427c912391f671489f1224facca944b645894e11d551b68f6c912691123f94e615b22d8d35705a91e692c6c22ccd544a4c364a94a509959224fae2426aa105488f2d94e5294257118ea92b335b086ca0b2b2449f24682d1c559ab5544c7c2a5b224ccf365662ccafb390557c7fd2e3f49) (k 4 6 0x22b2118264d24a91358fa926cb34d5)) (br 26 (br 68 (k 6 11 0xa5354699be9512a5498e8494eaf0af528d26ad9413ed54a8da19e4f9aa59a559a54992d919e2ccd38b9be57c9151d5584841656952a52127d47326da18e9a956954849f2a54f1f) (k 7 15 0x59cd9355290f2588d21866fc2c931fca74255e166aaa449f1524688a354a928cd22a8f2bfd9c4e686aa97caad447fb35b22acb7139366aa2d5959197749ebe82ed49196ac3abeb4a0b6d8fd842a6b2b4a1248e5205f2e87a2aaaa912a479184668a5b2424d9578511e49f1d52791)) (br 20 (k 7 13 0x19a6ab648d91669c7c859124789f046ac49f6d9a68f6c847b66ae1a6b12247f09199d43959064f912d91a657d5ece0bad91a457d9e921b32361c55a4f5f16b4b41455a9c34d0b37e0aafa97490c7b18a745482ac47f2bcd99593f911a655a263e95) (br 68 (br 143 (k 6 15 0x8a94b214d4a92d282a8e64d246adb431d211a68d9b282cad063348b33882cacea57d054893e37d095268e1a6859ab59545215a509366aa48c6cb4cab23a5469956a7) (k 5 10 0x6152582588b3529aa4aa4c294cd638da6f952458c72cd2aaf0a9469aa27c959224facd2ad9)) (k 7 13 0x584849321d44991ec242c9359abc579a45050559aaa0f2672449f1529f9b75508a2e922548533cacec2174146690a91a129052e8aa3cd851ed915954a5255612555b25550557d952d5092beb48d95660b6d10b8ba7e9a90b25284a4c7f36657c72b2b4a52849b39118655a9ec31f0934a4692a616678af2a5b22bece24ccf20ad95984893e64cb795a8f052175f52e3f49)))))))))
(br 74
(br 176
(br 170 (k 7 15 0x545152248ada5092168a863ad2c135512ac86998e34ac67284a4ca39394266630cab2a62a2c4a935616af1694e5598a969297398593999af40c3506df2343d27257339caa24ad4754533a2a9a42cff52d334e52b8a92344cff5453349d4d84b649fa6a42cc3959154e4d9424619a699e7d754176a123686b2a8cd47fc551d427231f) (k 6 12 0x20ad92bf2920ac6aa26c9756153594964a8a52858fe3a9264e5056c9f43f99e27ca94e5056ca3c859056c99eb32826ca662971749d1d67a176716bafa664761ea5a0b1f))
(br 182
(br 164 (k 7 15 0x49ad491294c1a88c2354ea2cd130b2428ea72474d530526cf36a6a91ba295584a72d9105476a2c69b231cab354faa707d2c6a3a1f753568261541be867927432cd675aca484ad6618aaa57214e5094a4c24851d4a6a634d1b31ed22429ca973334d0b4a51b43d9f1f) (br 68 (k 5 6 0x6c97b412131d2b31515e18ec1498c72ad0b8f97b21) (br 56 (k 5 11 0xcca645f51753562c6a2b395048ad6447d3358c24a2a12d9) (k 6 15 0x4548eac49c9d4bd272d9067ac672a2a3ab88b12a642ac830e3f598aaa2848a6ce509455b25909bad4c1604d5498ca9330b454a35a55e51d7a16551415096cea48a909625598fb02ab97a455b391))))
(br 194
(br 164 (k 6 13 0x6346faa66996661863a8b2b52cfe8dc7c6088bcd539c6b3c9c834d639ce8505514c30b0d32ccc31fd1b8f9395161623f3523f3967a135108bc7d43af9439ba1f2929a43d5d5f652b4aaa84a0ad9) (br 56 (k 5 10 0x11f33e724cab2b1634ac932aec5456491df46547e728ab64589b309) (br 200 (k 4 7 0x5a5892a48ad65092f4d9) (k 6 15 0x4e45497b15635092c4d913945479cc952c0b12b888fc56b25671aa88a6ce5156ca125919e8a8cf23b0b45526c08b142c7f1fea75797a4e5b3a9))))
(br 200
(k 8 12 0x13333d152668a9692a55985933456aeaf13f4d7328ab120c3cc9ab35456b2605692a5b99094b49d334fd2184c7cb4915acaf4a09414dd1f4cd2b8a915b4aa248c36e469ba7e99a4f4184b642d4a98594e679b223b0b29c516c68eca42a50acf24e94b66865053336469b3d0bb392916a5797b0b23684a4e94b64cf598305265ea5254c2c94b6442a166cb3d1e2a4d5256619336996b8dcd49393353575b1c8433ea23a9131d33e4b9868dc2484b648bca63f49)
(br 206
(br 164 (k 7 15 0x37c698df49c61999568d9864cd1b30cea2a6d34cd1b3fc7c272aeed4ea3091dd091d516a2475130b31aa8846ad3511d4613e8d34ccff2acc38fa9cc4a0a55a8e34d8685a362d4cd2a50a2a4b5354d2132b5112c149b3c8fa3610b2f742bed54a2afb059ca82ba8a0dd4acd155584b644751a9bafa5d4d54768329) (k 7 14 0x26b1f24cb127275273152f4acad2264a99ca12d922ac687f98eb19c939515b9a88f2455c147d39c49522f5391358f97a9ca8ab1aca122fb393051522b71545096c964ccafa609aa26b474cc9bb3d15ab8b142d151fea75788ace5475657a6cea4304d5498b12a4c15797a425156c84ccdf425a685d6e3e89))
(br 212
(k 8 13 0x5d569253414d494a1653a6e63ad46cc141d47f8586a952851a59e6ca3c185511d4a8b3cbac2d29a1b826c9f485aa29499e6cacc416161a59e6cd9ca3a4e9999e8a8a8a16c71fed318ec116660a5663b544558e7fa6ec0ad52634cc34cc55987151a6639fea70b124d8e9b9567f9ab0b57869946619b62ca9c548a9414d52d4d249b3c6a91d4dd6b0ba4816599526730b272acc557a25e32b5d919febece509355b355)
(br 218
(br 164 (br 143 (k 5 10 0x109109699be7fcac69a1f330d599a4e365a66fb0c24e566199eab2d67fa6684c6c6fad70b) (br 89 (k 4 6 0x1265ec2ca0a12d92568eca4cf) (k 6 15 0x355123f8ea9cc2c2a4b542926cf3645357da0abf290d53fd3356d4e4cea23a8fe1a59e54616415b24d6527d07f858db34d9e4a5b3672162bca96c8693659e8f))) (k 7 15 0x1415a43ace458a3e99c24bd0992a672b4a12d922a1a479b481555e4990a34ac4cd9c91f4ce12059c8d0f47ccdcaa0abe962a6ce5716c9c4848b4a12c0b048eb552634cb49530b579665e88aa47415a4a6c25b289))
(br 164 (br 143 (k 6 12 0x1554251d2373518234b54618ff425a6859751868dcd47fce509c6984699059995b34d868da16b59d44ae3a33e6a90a7284d4451d0f52da668e5655a36476168925684a72d922f29) (k 8 15 0x5ac2ca8926cf19e63a165150b31ea25922687a4e84b6422475858891d55124d9e4e5b25065231b332ea46cff3571acf42c82d44aaa8a9ca0ad92be9ba83292cd0c17a7f8591b4a5b236d3328cab30c34b4cd967d9ca8a165447f42ccf1d5aa5447f33f32425396ca52366ce7d0d22a294a4c5e9d616116b5354a915269a0a6a9a43d9566da4d9e24f395050928b296ca3c6348985aa224e5222693ce541425296c99eb3)) (br 68 (k 6 11 0x4cd152cd8160873215629321655abc8aa3a90ad2bd282a6ad2a894d849374cd694ae2ad906fa12d342eb71f) (br 56 (k 6 14 0xb10cd2e6bd8a836ee6aeaf4af8599e56e3f391637113234939515153cda44555e2bd624282ac55471e57a454c6a2b5b8fd641a4af58a3f0922a24f5d5f49994e659ca12d9) (br 44 (k 7 15 0x2166db1c731b6ff2b2849b2d5242705459c89c932b8a42e0ac73223f594846d9ff398a939a895184832ce551425b35b121545395652642d5e5e92748d51425b37f0c71d5512b2b13552642d474557a24fd94e515545096cc4c425b337) (k 5 8 0x932c4754548aabc3aa1258a2b1f2f449d23a0ad2848db19672d9))))))))))))
(k 8 14 0x12928cab082ccd098f9412953551652b32666cc4d0b22e849098d8a3116ab2ce52538b36c945354a2aaa6ac74baaaa52c8616354aac85094d626c70d515252c85414152985a664ccd924d6689b7c364a34f9560e655a151f5489359855aa5172ce2623ea92ce16cf14e26aaf26cb686132a957a216bd216af365662172b5550f63b4c2a5752954541616282bd282a9324c194854d4344d52852648d1a4c93059e4748d2a484a14551d42f48d3063b455d454a8a2a65664c15b2db))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, true), (146, false), (152, false), (158, false), (92, false), (86, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, false), (131, true), (92, false), (86, false), (101, false), (95, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 0 := hmem (96, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1.main
