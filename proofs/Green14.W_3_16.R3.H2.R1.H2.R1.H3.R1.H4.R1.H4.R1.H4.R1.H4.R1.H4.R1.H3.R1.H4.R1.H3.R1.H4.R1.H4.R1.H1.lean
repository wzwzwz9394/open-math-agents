import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1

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
    ClosedState 113 238 (0x50000000000000000000000000000, 0x41207a4904000000000000000000000000) ∧
    ClosedState 113 238 (0x100000040010800000000000000000000000000, 0x40041207e4104000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 95
(br 137
(br 157 (k 8 15 0xab22eba286f25758d5a9bea6cc5372ba64aaa56a97350c7586973327abc89cde4a3508cd4e54b989492546092a46cc40e29b9f49598a924dec2a1ae95752c8b62c49936a116150d76d6098d2cb6a6a4c972a44ba8d6a11b356629ea4dbf1d0859892a4e4a35088ecc5724c6aa256accf5395b7460d5508bab491b316156d2be9bcf555ae8d54dd552e5bf1529288a725256156d425251127ebda3761156639494e636b0d2ef227f4b676e65dd7b69d6151d3f09f8db4e9faf6b0d7cafe1ca3af69fabe51dce6209e41a72d0b1a6c963612f2a5ac298a922969333db2acb542c449b0a62a4ab29c9b2c7aa9471aabeab35702f638e26fce64725) (br 145 (br 111 (k 4 5 0x4ac7b56c9bacc2ce9652d1693) (k 7 15 0x485354751944498a9218e8b8ca6a5544d956acae645cc54d4d53d7e9492a3311353eada4526e531166f8ed745254d4f63a88a322b2b8cc5555344ae929ba631d4d53d18e4ddb25298319446bb7912158d4d4994659849b54f667ad4183795358f2cc8b558b508aab2f42ce7298a349ca6a98ac58e24cbd2c4ab5c9494d53d4c51143dab25)) (br 136 (k 7 13 0x112d528d372cc0f6a7262b537c5a9be8b5ad2651ab753099cfc225aa9ba7d3659946354cd45ab74711999a42939339b8a6ccd5d4968e52d5d61d6b14298c943b2cc8baf9794c54b68c98a7293d74a3262a8a7290a4e8b5aea6ab272166ab4dcd5998b39296acf) (br 163 (k 6 12 0x465154c422e32988d592a2aa11aa64af499a4a98a3349296988b92565993e2ccbd55c94fa25725b583564aab0d992b3c8a233255acde354cd27d160b3a592e9333d6b1d) (br 103 (k 5 8 0x16a95a72931bd253244ad4b24e4a2856a46e662d6cb35) (br 169 (k 6 15 0x9e88b8ca6229cdf8a91b908df29e9226a4fd352cd6a6fabb4b66caea729ec6c1bf4b9edad2b8e91da6a4c2f56523298c76ba464ad4c521524b9abac589350a631d5354eab) (k 6 12 0x4f4aecdca8933a495a5264a8ca433516b3253e1564db1e51a8490af455d266a52d3f19255cd5275f064aad7aa4acb5915aa4a3b4d)))))))
(br 89
(br 141
(br 147 (k 5 8 0x326b9d7c2d6be9f24a504c245adcb29b23f54d4d692cf262a4d4c23d354c69323) (br 57 (k 5 9 0x4953322cdf0f63353e5ba4a458ab234a56fa843d992504a0a472520d6e4fb64b5aa71f) (br 197 (k 3 3 0x16e4c6469b) (k 7 15 0xafb1f230a74733c41a4a998c2b71352dd4d4151db595607b4f96f6350cabaf86731eaf8ae6796f639189348e8e126cf2dc58d33498df4cd574712612e33c9537414fd5087b19e3323e3a6c5b91d4645bb1ea3d0468e4b2328e9199e5328e67a46612d48b37d37b32be918b38768ed4d6b04d9624798f8f0fd5f33d272328248e4a99adec6371be8a99e5ac82d7c4550549d1c9c95266c8d379f))))
(br 149 (k 7 15 0x1faef4512a4948ba2adc23e8a9311da2b3c26e8a57d1c47a8e67d845a9be16a9328245adccf47d4c67a2aa3a461514e68b239292467a8a49a8e24a5a9bf459184ba995c6f8faa99252856e284458fa6fa4b233d9cc5896a2859f371258ea0a45493c9495508a112eae24ac122d2649c9b5eaac24c7e08b4994323bb8ae28556c7) (br 138 (k 0 0 0x0) (br 161 (k 4 8 0x4dc4d96b2d4dfa2873a9a6f230b522e46c7) (br 165 (k 7 14 0x55ddc9b2bc88c9d1f4949aa4a57d1cfd504929fa9a9258e931555191f541474fd16267c956f39845b3319444fd28e8fc9492df457e2c18d5e8f97b6f479251538cd244da4b112f55755811c673dddd5f0f63f0af47d631f98baf92c2d4914d911364f6570a54d8966314288aad8f23) (k 8 15 0x254838ca429296b93aac49511559cc939578b232aaa83612822f6b5a6d8b33cafa3cdcc71334db161ec9b51d27478ae2d6af8d64da8f45398bd94639a667b26625a4c8b6386395e3991e1f9ec6b15c44536cf9b8b598f3322dbb2ae5edecb7ad69bc9c4b17a99a6c57d3751c99a6f6ba4b765ae227326f8b55c8c31c8f4dc1cc8fa2a6e3f5054858f6b1bf8b26e3358f7b26e399ae47630e69b8ae6386f96a31e5b9cd274dcc7998c7bd9ee4649d8b12caf16e679ccc745820c4793a2c4b62c889cc5097a8cb1693ccd5753))))))
(br 141
(br 85 (k 7 14 0xa4a146b59d3116c37ea6b386f4f86fa2516a1050a632bd98d693126506a654c93419495ed6791c9c638c727c6b514a120a87a8ec1d9d3199906142c791a6c2d749ae93d2c68254dbe2ceabc8cb3942bd98e4fb275f12363cdc63d064a37c2c58e4fb5b252966214b5d2929cccca492a9bb7d418289bd04df26ea0c962b3b) (br 147 (k 0 0 0x0) (br 73 (br 77 (br 111 (k 3 5 0xb5294a16dc3b) (br 90 (k 4 8 0x9d98eb3a574b17282a32615bd21) (br 99 (k 3 6 0x505235ad254cd3b) (k 6 15 0x16d82399223f9bc370c1214914f99e610e27d5749cabb3328eb59475aca3ccf1fb711e3b14b60d634ee4a4ee676704156e7db58de287414cd2552e8f2b)))) (k 5 10 0x27d2b2ce4f9b263a427d13e1d98e95c941baba39a77332768aa2cb5)) (k 8 14 0x67a769f2d69dccc23266430b5a8e3399a76b70a1495574ecde13c43c781d9bccfbd98f2318e364c95b8c18972b4ed536783c94b3b4fa8c2853b91b1e2dcae6794624b3b41498a77412773350c3ea8d3e125b5a6e561f6a67326626b33678c7ace739dabe4ee860a621e3c11a76270ec1ddecc79187d4cc67c94b5519ec14a9b4f892a676768d8f13cc71153cb0252a7e761b2a490a9b1674dade461f4b5a9a0c49505456760bd284cd37c8c5b8673b1235bdac5b92c58833508e6a1946cf26641a7d368b))))
(br 85
(br 79 (k 0 0 0x0) (br 153 (br 145 (k 7 15 0x98a3290892a426bb5d255724a7ea42b3a63731abb9b462ef7b52d065deb635abc4195b20c6b57eccc7a8e485195f545bbe7c3d8de35e2c888af444a1334cf459734458e2928895f5b68d4b319cc08e21e3caf28b6b6dd4b5ecc663d8b486ce5dd8e9b2e6485354c69254cd588c9c59d279e859cd24196f49928589bf259ca6a354c762e62514bc9bed588a833b) (k 5 10 0x41454e0b271fa4164f3551c5dce64da7257a4ea08524e7052bcdfa3c8525)) (br 157 (k 7 12 0x22c6fa829bc744e5414f60b2708324d4e4ddbf15139b9946587064e545a09419bc9459d2b3e8a617379535166f8bca9ac7142aaab2a0d5d5d292a0d14589bf39928bca9a8b262df159aba8b25888b94f4a31aa66a2cab88b55f46c78c69bb7e0b23) (br 165 (k 6 13 0x22a8e916935cca0b3c8ad1c37e3a87a2b531be324d1b7e32988bd0c74d8963995f792ae578bd4d12b578b925b7e4a137577e9274e62323) (br 169 (k 7 12 0x48cb997a87a8f7749c49d5d82a1e4f4c7d752753493c842155d6a99e93de6468b04aa625c942af26a4d5fa8e8579fb7b98ddc39aee11d5f8b2aa4769298c9e46df23a988b990a32585554f5494c65741073bbb16259bf2de4ea7) (br 173 (k 6 11 0x4754728c67aae57a0ca497a88888e3d2153579458a3abc39a6c39873458fa4d53d6ec8a4e74b779287326e8207e139425888e478fe8b12157cadbf23) (k 8 15 0x505250dfb9941495274712651b3cbb98b4dd3693867de58f535160afc5af625a2d2755d3715e9398c243474dd1d5794939cadbe4ac14e8e358a92e4abd25399597b31e6eaf306bd92c228c757d79696f69ba9a9b2a2a2a72a49cc31d5e9b8e7ab9285097a26367b99559ba932b49e832314147642c7992484bca6eb6a931d496e649424f1d494e773c193550422c23d5ec5b7e429a9494f63a22e0a2af792838f2ee2f5364b2b57c57b173749e476b)))))))
(k 7 11 0xaf12c299cc9996a225be4b92b54ce74506f1cc4b2be564d9168f2763d88d47490d06564af6e1d89591e1da36f6a9cdc4943b2d4df9586f56c9612c932dd1636536b90fa3d8ae498a62574106d331ecde1b26f12c931ed16c7)))))
(br 92
(br 111
(k 8 15 0x2cd231465386340d23478b2b3966ab24692966a112b4cd562d4b32ad5f565b611b8ea66ab2cc2ae3adb456a623659a0699aac81ad497a39192d4db858db4567611d4c519496925791d81a76ab2ce46c11214753385a769590e4ad0b4ed7791891a767d0ae3fa2a594c4a1216a5a36524bd286468f142a75590b21c9f10a57942ab41855d4d47053c752b46d573b14655c8e0628c4e842a3d675193f1d091a6ea323cab29e3b311464f94e5a90b1910a8fc85b6c91562829b90699aae568992544d1b4761608f62e3a2bd3b988bd908af92942ab44e460ab91c7606d5)
(br 109
(br 100
(k 7 14 0x97a4e91d753d0a129c5d638794fd6a38873518a0aaca128d0b1d0ae9bca78ece431c710a737a8cb58ecc41f532254995a89f29d3a5191d1f50b05030a64a0ce4736385d2656a518ab28d0b2114e498a7638e229d4642851cf54d574852753315)
(br 94
(k 7 12 0xa71468196e8f47c53a4c51acc5994645a942a4a722d1e2ce59d04fe28cde9794152e76ab1254652155c8c4ad3b518a355aa650525486470f1469193d4dcab5394148d0f45941524fa2473d1d4b192851d945b9473d1d632a1)
(br 108
(br 130 (k 6 12 0x518a147e82b5aba6f0934293a5293ea713a388ba60946b52728ca46ae9239e93948e3a8b0cec7692c0af2b4ac210b1d5b682ac949504a49c559584499e949506427d) (br 144 (k 4 5 0x918f31943c2b4c24dd2393946b5) (br 140 (br 145 (k 2 2 0x6525f41) (br 133 (k 3 4 0x2731d1f4ad) (br 151 (k 3 6 0x11d23aa11950f2d46f) (k 6 15 0x28a56d43aea7a56d1bc7d04ae93f4de3b83206a1df42ba5ad2d5b8edc49ba8a9ea876b27a9ca3b6527b5f27aa289f2d453a82a128e3b530f2878ca5ad1cad)))) (k 7 12 0x13d5742dc8f21682b4842d06971d07f47e82978b3c7c6f57d2f0847992c8ca0a463044f94660d053748e3a1464fa7f1d29662b528256a5e11e9fd2442952b7a9aaede5715a49fd463a073b1ae649c74ae98e52c8e630f))))
(br 99 (k 7 15 0x495212928f8834c6770f093418f3190a527cfa29e930cc8b10c5318c49a767348cde2dc9b27c49a9cca23c79275070511f48e7abe93a29c7d2dc858e95d4f64a2833d8ca8426c6726526a1a461e506b5) (k 7 13 0x146329f4994946f1252fb155743e90b1da0aac2163a97969516328ad2c1f4bed052f545254ed57370ad929418ea43230fa2e96b4963a56c3c378851d63a1bcbaae95a2165d4cc1441519ae86113ede4944f9371d13149c669627cab938ab27e06b5)))))
(br 99 (br 89 (k 6 12 0x11b4cd1327f1d14b49a9257a3e3fc8c5757c2d51e324a157c2c284e6578c72f192829538ca6626e46b7) (k 8 15 0xa08a1929332b06f2fa2c5794187cec9b2468786f4991e54d235fc8f9c93e24c8f27e2a2d499a7c9d92c4ed276b18c829428cadc879162f90f57c7f498c7234dc6c43d2609326e3a8ac3c8ea7ab54dd259d849dbc9b24292c3c7f91c4c92a3a505254cc509cc92a66a314247a6e3214b9e8992163a4953d7ea86461026ca36a126e6e12bb194e9d95e9313323272a5ccc999672852b1dc53a3d26731792868299a8c479429b8288c88f4fe96931434ad3f49dbc8b5a97923a8aa774129cb54cc99a8c47515bc8a7b5a82999cd930b)) (br 106 (k 5 9 0x12328282a1e4849ea6341496461372399a36ab1569192345a6703) (k 7 15 0x2466115ea311d4c68282a1e2434991a769983ea4e36ab12e41523499058facc5391d2ae324ba2b03246299414ac95ced4f4cd1b5594e504498611e5065194f1d14f158188da064aa5d66c92663794e5189759af4a0aa69991627c45a66929424963291a6e360fa459069988b4ce37051364181868279284838dc649711626e3e22ca14ae5f23598a114ba0a364d91653ad699a8e91c6606d9)))))
(br 86
(br 103
(br 130 (k 7 12 0x9346c909aa215112855626ca18d9265196733236554a599899d25371c6d67d26e919236da1642cb12ccaf908db42e4e2aca109f59a4c858db7c558ab8c8c1546f24cd0b48490c6dbe46d0b308b327a4e236df13ed25253144552b5) (br 126 (k 6 11 0x5f4655a434d544d6aa4c899bead2328ab24caf42cdf230b3a77594e531486468d14b4de924c952b5262a2a4b0f) (br 144 (k 5 10 0x12f25f192344695e26666214932bdbf231551269ab7b19308919b3554dd194d64e4d5beb516b0f) (br 136 (k 7 15 0x267452fa13f0344cdb4bd0b8c933266d2ab0b3495575524a44d3355cdc1ab5d3e8deb596b296664cc8c4dd199286f998449031924b234dcd53e932a12625152335537a48a342cdb24eab26685a465b94292d15378c84ee8abe8a29d1473723cd56c94b48c9bc653235552b50ab24d236d946a1a670f) (br 152 (k 5 9 0x2b2a48d958b126ac8c91cd52f155207135a96515cde6fa9e54cdf91a5f19) (br 140 (br 151 (k 4 5 0x28c3baac2ae96c5c2d33) (k 7 15 0xb32275336c9f13e275436563c54d37a5a72a2a8699a37490b32aca324e375715652d5750d333d857d6aa320c89aaea62d4a12ad3f0309fb2b7e2b8f677206af1b2204235222bb06abaac559464da771261d6b5748dccd57a9c8c5a8ee36cb32d5422ccb56c89d16ab328d5f0b)) (k 7 13 0xc4c8d7757d4d51c6cb0b2f2af3516651a6620cb1624d54be462ce9dc8d1a27689c8d5552c995592f87d6448d89449325496b7128a4ed592ae99cd52fa58abaad4546ebe2b2c2927453551b9194546e1f490abaac46d151b91846aab595c55f51e6f39)))))))
(br 106 (k 4 7 0xab44c5ac2d212f50320a292509646955a06b7) (br 91 (k 5 11 0x10f29c8c84bc650548d256d834d253b24699c455644488aad0559848d571981b34d9) (br 102 (k 7 10 0x9c8d2ab4dc0d32355a368f93685c1451d3e20699cd5562acaf918a11dca72be171912748d564f9665388931a9ed24a9a5e91c7c4d94ea3c0e3216640d3c4ea6441a06a788853dcc87a328d94f631118cacc2c52f559374dc8e4adb) (br 108 (k 5 7 0x10f27c8dc949ba4687af491932b328427c8d9ba36b5) (br 90 (k 5 11 0x12508db6d3e37d565194e36d6657c645913e559465995e69) (k 7 15 0x2ad2105ed4d2b4955689a062ad67230a72f4af85a4719236919670509355a0624a45a1e57518972ad4e4440ae6f519055588b4f0aba79849f091a76abbb8a3978a38591924ca31153f2520a92a32495054ed564ed0b4db7d8210f519272510f27337928c26fb056228c9ba46c111b48d2e3986e51953250ab48d196098448d828c9fa82b7c995993adb)))))))
(br 89
(br 111
(br 96 (k 6 14 0x445b6a3c648d91eb51b68dc14469625ec8c0dd27918ee4b8db54d0523625c8d1e36c8ca4682c6cae93081abf1d55523195155067a82890a2a7d988bd224934464a5ad5f46cdb103bb8e693c8e32ab) (br 94 (k 5 8 0x28f19125469424b92755c8c0d27d1c64a24f23448652468f2ad1b8c9113f542db) (br 109 (k 6 10 0x2945b152934649aa4e98a4628e3292a8511082a4a69a4919247255088d2c63e4dc4c5579bafaa2d2c2ac5d1d49f98d4e22cd2d6275263b89d50891d2e22b5) (k 7 15 0x8da34b12328292508333c151529d42476062972388aac9582c64ac7a62aba0aa140c9bc44285254dd1aaf9190544515a99ec2863252d7757d5344e228ea0a9f09344503559254687d4452123a98a227ea548dc956a48c256931b828832468da06ab224952349b93340cf62d8d655a36b58c844e36a290655a6f3551c89c8c8da6691a2725092c6e83151195263649caf91c14275379989ba762691c4542cf))))
(br 109
(br 102 (k 6 9 0x48d1941447d1e2853a4452b1dca155a9c50e3285a364c4a1466228e91930d3c5ea325084492e50d151b918bd0f6a124650d5e6f25) (br 94 (k 6 11 0x48d3714ebc8e3214545a956468ca3892f0ea8f9b8ab53c64a4a6e156972754e8916a8c9faa10b552d1f8d92f9193f4be6e28c3e94e974788f1fd2f0fe97ad55725) (br 100 (k 7 15 0x13d29251c64a1254509234d5311125492a50c7511464fa1f4a75d19e3b93212e549f51e475214c49947e36265574f27a6c9425256d4de32a89321498da468e9f5fa13252cf55190a2b411fa60aba52a42475114849944824afa5298341574998c984124fa889118c92a1fa7d464958d91925556b5098c44488ce3f9531f24d1e24c7728556a7) (k 7 14 0x548a3509f450a64509562ad37364a154c9423446c6488a5c1534b88926ab9288d11b1911a919d44ba4c48e223b88f49aacfa4653d09355a332525532c10439324f1dd2f12a9f9b89727d1f8d88c9fc9f5589911d5089528c996ca223bcdc265b2255264951d508ef1b0759892a2227b28d424ca744464ebba9eab67ad426542888c292888a0c97414ab60adca7))))
(br 103 (br 146 (k 7 12 0xb13342c8650b2956caf246d373491b2d74523d374c891c6d114dd52b513d49d5d4756a66c642a55e49a34254933491a488954c9232dc770d64a912932665ac45522a48d1dd9a1dd62ab10b49e3a4699a14b9e9358e91b412d428cb74db162454743c8e3626a889ec444aec0aaaa32666e2c48d2269922aa306e48936b76391125685abe89aaaa0a46672dc45a6556a1) (br 140 (br 137 (k 6 11 0x14b4552746c5098e6c91166d7491dacb595d88911aca8e1ec9f9accc22aa129511639224ea64352b39427b27ca4d4e6a486165762252e3ab5) (k 8 15 0x274d92d4529922d4c9aea3a4699a12625a8e3718c6499a8f16f5167b6b556927101baab495a8912348964899d259a528ec2359a649325a89919505364819b257ad491a6681b24e36d15618e39d2d7329250926ab998a108e933654742e365056b27b5f51ca5c7606264d995f4b05c8d91e55964c5942d995ec726e4695068ebb0b29e93d04fa1430b4c96a16b0ba5aa6504b549e86504a3142992d6461f45150c3ca227b264a399cdc2a639a6e91d2cb63592721caf554f609393ccc735581dc974f21c732be164cd2366d4352e0683)) (br 80 (k 7 11 0x13742c4e4e24a8b5a4c6c3ea6228d165ac8c2a6c250672274e21c51644d0ba79611c56a2469520d3744c1f70255a27494cc74a2a3a133132476ba487d22cb5988b5576ab1126e14b1b40e821c4834593d4747d2353315) (k 7 15 0x24d23364265923269e174715ac7452953054541a4d95a9922d539324a92469bc44fd455053e8a5364c919282aa4389fa82a42b52c4b209f38ad505334c923489aa4b132cc44c91140c93559214551a0fb11265214559252565364af4446ca227d8295158444d6723e925260657c74544af8ecc5550c74de92b0a63113f493c856a9520a88a424695612705475113e8c220c47aad16324ab2353289)))) (br 99 (br 85 (k 5 9 0x2d6a71357c2475f4d9339fa267f1058da274f2162865622273c58458834c94e3f96ea1bba9f2f) (k 8 15 0x9b22e46af1fc24699abd263f26626c8b91e3c5786490631abd6f91857a268da4cfea7ddc26c4da36938faeea7a7e57256a1a36525112c639c7c4de3244a4aaf16a8f9fe467b0496c74b5ec8b07b27a6c24d36399167f91d7cbb937c79193348ca95052324aad424afa66912c92855e2b97f4dcfe07f379f84d9fc4bafc2c5289620c8f9b2bba9220d255792522d8b39c8c57ac7433d8d908b44abd25958a12bc4655e7b177a595c88b16234b53255e4b85a9f2f2964181fc6b27d3c82a3cafaa69ac7c8f91e9b8d8bbc1499b2656146529427323e3726e46b7)) (k 7 14 0x46c8d827e36836093a52c648892681a5c81899d2d5357d5548e2249aac4ca224659b050a7135560faab929254baf420c9d296324ba0ad9284958206a929d427f558485313e8994acad1e23a8ca629e84fd24a94c4764149a389f44c519484fa99a548c98636c9)))))
(br 91
(k 6 11 0x1aa99c949528423ac15a89d25592508c98a8478f68322c9b2eeab26b6b8cc0c8aa32a320a2852510247c64ab5e9b2db)
(br 109
(br 102 (k 6 13 0x1030a9d3c92cec4b26d06466c6318a4a231947d2b45686c711ea926e50d038c83ac66228aa4abd24ab1) (br 94 (k 7 13 0x2ac558c94e4718acf416d4b1bcc925d1e1468f9b9274e5372969bc2cd49171d0a651cbd022eeb19e4a19bcb8a34b56397d22d2f55c64a49414f43dcd4a59469ccbe3218e97c6537859194ee3e4464e95847d8d7354c4311f0314c4e9c44798e4ea8e3a475faa11568cb064dcb5b188ca3d4531d4725) (k 7 15 0x4c41ed022751e51a844ea5422290a2a8917146c641c519468ea3ecc451926956483e92ac94e88e89f5d106299334b0a31fd1a7ea3a4ece446902418a6855096323250a4d4ac708318c8aa330311e9364aac5091f44493286325bcb2184f2126819f48594688a3a9518e55c6592b511d5096ab1)))
(br 87 (k 4 6 0x609426699241449b2425526b506f51a858f0b) (br 129 (k 4 7 0x2ad9260cc464a6f1519a4c592a0c7519) (br 133 (br 99 (br 77 (k 3 6 0x5a95682a7c7f2325f) (k 7 15 0xa1d7d9f5fc3793bafa973f336a5ae6bba3c276cfb172f57c144fa9f276afa7f53399774ee664986e56c466ae6f1423e8d69f67c7f89aac46a0a5a813f7364ce72f55a2c0e7193789b9bd1d48525af850a0a8c9be5e66c97cdd1ea3)) (k 6 12 0x12688a324ad42ab28c514814983ea3b191273d55b048c942b52c423250aad9251916bd11955936cd1256097a2a56ad5)) (br 81 (k 2 2 0x31c87) (k 7 15 0xc923c54b55190a5a9f3b6493b475214961e8cb1c69d8f22c739d9530fd2f0dd771273b1499aab22ca8ecfd6f43d4f1fea6a68a58e73f5bc7f61d4f5ae222965aa673f63c8aa630f06f8eaaa99d3c62da753e96c7c96771363aac6392e13e87b1d56336be9b)))))))))))
(br 137
(br 95
(br 140
(br 136
(br 85 (k 7 14 0x2f4a5284669b24949f475825e94a4974a2f1b29f92ab4a625099a2b4d93359e1f5256094a5b1319994e2446728d86c914e48d3161cdc458c31f493a2cf61f479254c9284a53388b4789499a7d49582b3) (br 97 (k 6 8 0x96b24cd0a33d936ad95c33d4759a6227ca32b84dacc9f28c931b14627d6a4492a11692eed8f4dd5a81) (br 103 (k 6 10 0x17444b1ead0b53d87d2cc8328d228f05aaccf6519361ed77290c1d752d5aa9f1b12d5aa9f37091478e71d) (k 7 15 0x1cc3b4fc574dc8113f2d54f29ebed3aee29d3e27cae3186cd74a71b2b53dd4c2eca3cdad6a99254cd6b26c59a2cc2c6d2646d5b2ec7e11638966932592553ca5cccae0a65aa4ca322d5b3193f37d1c2932931eba102d94dcc74756a4a5376f85de92a1ca4c74fe4b232965e9b26493e19b431834f51e52334c1326a611e9b20c8b14abb176a33058f17))))
(br 111 (k 6 11 0x56c6c4b8c29253515d668a95798ca459c74ab97a16a93d24a318930e9298a8757948c32ee6e5cc8c204c12f4f661a3a2b4ae4fce615a669925a947572f52d9492d324a12f57317) (br 141 (k 6 13 0x149afcd4a4827cb3a1a935f43e6ac7ad6c30c3596929ea862c24fad533494c39ab3c304cfae8c72ec43e6acf5a93d0abafcd586a7d4c9eaf2b0abab495d5a62a16b6566d5330e6b47) (br 96 (k 7 13 0x17b94d7d5916b532660ab5988b1d9293e23a935ad1c25627d75390be3aa4b4b12594972bb0ad94b3527170b931d538b96a11a3da4e4a8ec8ca3836ddd1a4f712a98cf494b529e3a4e4bbc9647490f6a993e918468f65da4b172ad4754d230fb1daba14a991a8e9664d895a4e8e29d5623b25918a3126ad2362ed9) (br 146 (k 7 15 0x1776c987354746795791935afab248e8e042a84b35596ad933c818edbca48d930e2e8ed8428d7950c8f918bbd5c772f533156d930ca359b0a3362a28d0f29651a1ed967ca491a2e8e894a5b5550cad61ae45e92616a934b4bd2846f28c85469154f846c8d15224b3558519773f48e2ec7) (k 7 15 0x7b22a8b26cbb0c3a999e072529876d2f515a3949172c39192b8bce4b29396ca937525aaea66294b91872345e7287dac61b1a5e8c3aea8e8b8a52cb1751c5cc76736115d2ed159192345e73570d9459863666a3654b2e62e54c94972c3296adb3cbb2b65dd1c5dc8c5c97717a18b29b3351b33926329b09172965dca6aead))))))
(br 138
(br 146 (br 148 (k 5 9 0x4c4bda57572878111a8511a5f4515548d4c6ba66cec5ed394acdfaa91e59a86bd) (k 6 15 0x2f2304a137d7950d55ac8aaa5a6fd6572236bcd64b93fd525554b9ca433b2774d2769cd1c7f9721fca1ded991072b616b2566e21866aa8c6a9725c507570e259b1e7323)) (br 111 (k 6 11 0x2844e662a326d55262305614a5124a9424eeaa9309b5c9aa6697a58966136b92ce529ab0c529664ed2a4dcd550a5211625a56a32ed7323) (br 96 (k 5 13 0x27a4f6625cced354746326247572ab19a9aa7cff6541f6ae2e50a4c5554f6775d11d5ca7b4f) (br 141 (k 5 9 0x2e66294b5450a7acf1729ed3c2a4c9354b19889ccc56151d292152a4b4c925a9ba8c42b5572c3) (k 7 15 0x11b39585571fea75745c89ea5ab92367264955173435eb0caaa7a44d34284b9b08b99883c9f5314b65209aa94b198a2455a767fab2a11fe2433b536b24927b394a4499fe51ae54e2b2a122529156b9a793919428c853ea868fae45ccc586d51aaa6850b569e8f)))))
(br 136
(br 146
(br 150 (k 5 9 0x156479fe639aa5658f2ccdf50a244c5aa5991e5598ed9156478cf20dfea9) (br 145 (k 7 15 0x474d55f4a4aaeccab2a6b0b29604a194d5658194b32286a6ca6fa535022b2a6ca51e5358f7b252bedd498a9ab8a86a3b0b6f0c3665c5aba8e2af556745e4a9aba86762af29664ab31d6f98957a1d745598e2ba5ea3b796a8ab6c95231e925269b3f0d9639561666fd254d50e5351) (br 175 (k 6 11 0x2846cdf46cd84585312bb4944850a2521bc89fa243eb04f2ac8ad28c571bccf45cab6cb54a4a2e4c517bd9b2998b3556ba27cd5ab8b347d55a8ca46099ead93348736c49aaff) (br 185 (k 5 8 0x27e8f12ea16749d99ea3cc51f17d174bdba8a9224c6abaa69a587a490755) (br 190 (k 5 9 0x2bba120c448c34962559276d94a40fac15367635586167333659e4a5596957937e2f4b) (br 195 (k 4 7 0x1354c5434ec63956ada8e67a2f4b) (k 8 15 0x584a92528e91e305aa63ad44ed4745e526aade8d1566a98ea12baa69b29486ccfd7b2de7fd746cadb572f6add44acc84ae56d433fd314ed06296c12a46a9ff5d54521a4894a345d252bd5b6eb552f64a535b594d4fe76292d52deab2b2a49b28bb1c469316697aa6ca45352a55d8697a526aada862ded08d379364a95d67e90a4e17baead6acca46cdbc6cab7611b299aac59b1e979b13150eaeae96f31d613667e93855dbc29957295869791)))))))
(br 152
(br 80
(k 6 12 0x1befd474aea2e29ca5ccd17b48fd2b7623c9175486f24cfd6fa24b51399695a3358d5555d4b51d2b473650a31ec932ce66538a95a92d57cc98b93b15c6f45d233f5be75)
(br 86
(k 6 10 0x19ca316661d2c519871b56cbb342c6aca6ce4c30ad23567254852ce299a4cb32adb28b31a3553724c99aadb216a46d755594cec9c952cd)
(br 68
(k 7 15 0x1f50ac31023ab7c8d02db26229675d3e91d538936fa2ec11374cca745d52d91526ca542da329fac1b4b22aa82a2883ea6ec146a5ad503ed752d6a98e4b62e2147f31d4e5746acb54d3f5bea51338ea6a1f48d4ceda5a5551b36196a9ac9)
(br 56 (k 6 10 0x355b21d4615e6922763a97f46d754d94ad429e3a45d1a42b241848d59b3459672bc8f22ca669e4c211b5d53652a5) (br 50 (k 4 9 0x4a4d9214d5234c9304cd29a66a3a95) (br 44 (k 6 11 0x186679669b9bea935455b243aa94c111a9ba3a30d4d2969b9faa6a374a594a25745d534fdaa8d91d59295) (br 32 (k 5 9 0x3c9b2b521481334c9252c98f264a941c894b34c13c8d21d5925a9b295) (br 26 (k 5 11 0x2d25a99296a3a6ccec6ce4c609d4cd13b37d93aeacaa69fa8e9291859a324ea95) (br 20 (k 5 10 0x1290eaa93648d102d5334c919294a942d4b36c99a57652c11b294aca324ea3259a95) (br 14 (k 6 11 0x679669b9bea9324d506cd75174690ac1252479aab50548a35d94b263aa945e4d94a6d21675d3f53745d4d37eaa6496a95) (k 8 15 0x46d754d1b2234eafd2ca3ac741d4f228879524c254992cd0a93656a8ba5a648bb1beb330c9bdf95628cb3192bb26d1b2af26182649d46116ad90609864516cdfaeca6761bea9254d5166b54585115242d95354b59a7d0932cdb2c68a9354a5b289dd76526695d3f54d475654a4324a9b287930b352a050df549b24690a6a99a6094a6488d5951d534b53252a0fa6cad41514e8d32430cb73a2f28d254ae9faa6ad4c91b264cb70a0d99685b37eba7e9f6aa11)))))))))))
(br 86
(br 164 (k 6 14 0xbba36b7a4ecf3055b4fc5396a49cd550eba9fd7c5091ea6dccafda46156925d3fb288fa69fb370ab355863548f5a92935539aed54b58c3ca8d55aabb23) (br 176 (k 6 11 0x4cd1f30abb8cf336a25df0329122388aab5422c7a48b0d1f44da599112b298594d64555a563d37619665daa44fd2659956d9) (br 194 (k 5 12 0x54cb54d4e44852d5455d4ee52b4ab22cad0965c11c67224cb311659aadb22cd5355) (br 200 (k 5 9 0x1650b396b642d54b56cbb2f929be8d52a4d94594355) (br 206 (k 5 9 0x685332fba91b2415a5c10d20cad2ac9b215cb5a2eaee2cacd7cb3552526c9c4a1) (k 8 15 0x16d08bb59868be2c61a2e574cc45cc3b4b72acb126a8ae9f4c7c5ca722c2ae5240b0cd5366aa89112625390aee258d9dca6aa71272acaa235512a11aabe8d52056f5f4bea7729286abc11291868be2c61a2e574cc686abc12c847a872d25b212d254cd449e524a4d9908c3364c7b4a9bb565a46d551222e6aa2543b5242a6a6e38939365518f8b222cc35991e45d421aa4fa2c1aa3e388c1354b2a745c93b12b4ab29c86145c57684b254b0c54ad6aba9))))))
(br 80
(br 170 (k 6 10 0x16a6fc8c91cec546473749d1722e574bd1c98b5249ab2ce4354ab7eadaae9515ecd411b655767263551594b3c586f62d5d37cae2a441566bf2d) (br 182 (k 5 9 0x192c4ad32d574bbd651d11264acb35089b48df5991d67a4749) (br 188 (k 6 11 0x448f2b4cd5654755d564488b2192de9227d23a9523a651c9355752326969576a209a5ecd51d5751349) (br 200 (k 5 7 0x31a62512b2cb559474474ead09352a512267694dd9d686cb49) (br 206 (k 4 7 0x4b48ed45654d55912e67afab48cf9ba4749) (br 212 (k 5 11 0x5496b2d2f4fd4753526e59a3e8eed46523a32d24be9fa95) (br 164 (k 5 12 0x4cc33e362aaba4b8b322c931d52a32d2c93dcc9aa4e9fd7c9fcdd23) (k 6 15 0x891d4fb2d5d43e8f36536aa8d751d1514df32546d3350bbe25511e4a91923ce656996951ae9995a66a5a63a4d23a96994dab1ab2d6495))))))))
(br 164 (k 8 15 0x3245e952609ab551aa428ea9aa3a7edb46099a3348d475925aa544697a3a88d35475b68b547c668eab316a8f4a8a42252a608ea428896a99a25d7a5a904549aa6088f2cd9223495192bd1bec1355125a93454922185926a9822a4c1145553252a590fda89555349a308ea2674d94842b0c8f37c6f90ac9244951865e9fa4799e42aa4d5305125a9944a461649aa2d4753f4d50c2cd4a9c4609555499a5b4cd475925a5551568d19430d564b94e4fb245591a32b5423cd5558febd26e599bea94496a7d) (k 6 13 0x186598fac927244b545e64294ad45d0abcec8b5f5512ce5214a94de4719c8a793d749ba7290db456cbe2d5169dd34a6a725a9526c93945aa2fd))))))
(br 126
(br 139 (k 7 12 0x18291a732b1216a9ec2d3619ea4a5c8ff5acf648c918f73995a4c3d8c71732349a2c549394752d5c8c13fccf56a4a2947126a8eb24df24652a3b3950aec92939475729e942286d2565214d53d9187d2855525e5a9b04ba4649a6d72c3) (br 127 (k 7 15 0x57c1046d20d17232375912b9ed4455e7b4d23e8dd2448d4d458298d34f3e94d53959536665acb499a7a5252a305722d4c122d5b211b214ed930591568d99e96550c9f4cd4fa4cd46a98231e388b6bca2db237ae6a495f1478753a8e2e45c8ef596555d2a56a4dcbd9675f1aa60d3495d1e67311624693e2ae5ca4c54a871f26aafd25825259f25) (br 145 (br 146 (k 6 10 0x12b304cf186b905994339564a5cc6deab1565e9315888946ab2ccb1c0b363a84d9194bd2b46fae6737d) (k 7 15 0xc59aaafaeb552a66acf4aa83db65590e2229668b98a9a0fa37cc63a9a9739ed749ca429aa7a1593ecc535273554f6bb79069b4ab25497267ad44aab60f625a3c23e733d95c63a99313285a8cb31131a9a87320f69584e25d4c57c58adbe939485592edaa28cbb9b972df15a51c55994368a35727296a3abd5c8bd1369eae5aac3)) (br 163 (k 6 9 0x7d26f4923d250f246a92b49495acc4499334c556a129e5255a9e86ca935557d4b9295b4fca55094930cb54ae6335) (br 166 (k 4 6 0x2256518655ae425527310a7d255d4c51335) (br 169 (k 6 11 0x1bf4b6866295a729fa4c96a569bdac37d1222d42c9056a7b775a5314fd26678bba1eaead298a2d563558735) (k 7 15 0x7d2b5568dcd44d4555699ad6ca595d4965699a4e9ba3ab3304a555dacbe99235461b65a71566addc56cb66a4b6d62b51db2b3c9ba669fa4a2968fa66a8a7e93988a49694c6964b67e5852199aac30692b4a4298956adaba24ab5d26971b157379ad7c524ad4c43d93e58c95562b53d4c525678969f4ad3558759)))))))
(br 142
(br 146
(br 135 (k 4 7 0x46d26305574730c31e629fc8c6c942cf) (br 145 (k 6 11 0xd595d5c6ad8cb1d2d5d6643a89a58a7a2847d1c4b36cce455d5d56e73710bcac6a6b1cade3cb3ab94957697311b2ab96a22539182d9639726473351) (br 185 (k 5 9 0x27e41de59d28f3147ca6abaa8a9250ac251d3f98a3f4b) (k 8 15 0x161131356bab6ae2b0d7c5266259a3e2f2baaa33147cb3afad446d6a2af7263a3446e72aea92a8ac25993b52d751728dabb4958551afa849faba9989acc63646d3394aa24c5754f5355b5814e4ceb028fd44afa769aad749a5e94b0aa28ba7e23f294e56123e9fcc6979b09ad269652ea2b08a6ac34b257514ce53910de45ebea3851d51af98e8bcc4974993b58d6b26260b475f5594b67e1c2848f47cafaccdfa48aed26f2b8859d2d1f94a737d))))
(br 80
(k 6 12 0x1b48d4b53748cb083d912932ad35988abad8a5b65392e5499f851d85494e59e1393ed74b591b542a69cd3d3d4ccb56792e33eb61ed661029ad7464ab69ecce631b)
(br 92 (k 7 14 0x12d4dc61c8c9729c22e5a90b4720662498a49f51f2d228a5b314493d52d4957451936c32d646d511ea684fb0d532ac93326624bc6c16a9994e8bcc48f47d0f498a745d1f23d3e918999f4a755b045f56b3258619331534893789da56a32ee46df) (br 152 (br 74 (k 5 11 0xc111b2bb4b14660c3d2622469408c123e8e37cc1576476923430e3653a2e479826fb2420636b5) (br 62 (k 5 9 0x11f2ba5aa2e91d5c639b24cd8264c6c45d83391524291224d2345d8264b7c4a451b656a4490ad5) (br 50 (k 5 13 0x2a4b523c276a8a4d3548d624099266952df16264ce4429124099ad5) (k 6 15 0x22e3ca5ab1334c9234b51625491729d83851abb50d55890a469925496b6d16a54cf437d825a5915896a3511a4096a6699237ca3304d5449045a9aa66982409924291ac2a7a364cd2c4c13551259)))) (br 74 (k 7 12 0x1465a9c4771826a96b4916a5191622d568f0df49acc599be6ac7cd88d523cb347e93850b323c858d93723c8146dbe4e5295a5ab790b5609be525398d9496adb4146c14990a24c8547af2126c123cd58f86fa4d6761) (br 158 (k 7 15 0x8f2cc6ca924cec2324c36f8d90ba60aea37ec34b2c3378d85ad257958481224bd6a83caa4bd9c9f40ab538a23c9f51f2cd825497a0fa54966c123cdf28d924d1aa608df05ad2529a5c6ca4b62baa4294b55393e9649b91e2f4c96fa72225aa6508f9b2b5244bd324fa71) (k 5 9 0x23c7d1876192664a46df28cbca3e3eb545991a64a3e6f8ab27d4ec1)))))))
(br 148
(br 146
(br 135
(k 6 14 0xa330c5eaae6c8d4293553659e6081c6eeb1987494d54791871c29f4574cda497aaba9b791564f8f67f92e5254791a3c5dd73a5a8e08bbd8ef233fd47ab8ad6ccc46193f1f)
(br 145
(br 156
(k 5 7 0x2dea1ced1f1626ab1ca1aa2ae8bdaab64beb1e5fd7334b795f6bb57)
(br 168
(k 5 13 0x5745ad4351d6f47d57569555258251acc47f1a47d9a5e973aed8c9aa865db36a5a56df2874d)
(br 174
(k 6 13 0x16698b64c72fad1afe18faa96abeddcd530e925ec5feeeafd2e622d57da694b4ae8e38ed1b5e7d4ac4716246e74aacc67757)
(br 177 (k 4 5 0x31aded254723e5e91f6c98f4b) (br 183 (k 4 6 0x2b2d947d3b17b57eaaa6aeb57) (br 186 (k 5 10 0x2aa6fddd9747d475fd5f1b35931e9da8e8ba62ac9554c58f4ef5b57) (br 171 (br 172 (k 2 2 0x53599) (br 166 (k 3 5 0xd5ad7496652b) (br 152 (k 1 1 0x15f) (k 6 15 0x17717b1beafd0d3b51f1a6972a51d3bc1b335517730e92a3a76a1df57f2929ddad730a4e351a5257b79)))) (k 4 8 0xd9604bbb6e1bea1e36bf49535551b359))))))))
(br 170 (k 7 15 0x1b34b4e4bb177be9aa5dcab27cb15689a4d4d56693b5242d47d37d2642a777747d1a2ef3b4aca4a766caac8ba0cabaef5ec104ae8e61d5c6faf4d947eeeb314b4ce929d97d6cb3c4d547a5a66e6b7ace83feaf3b544c7aff4b4d6ba2aea5e3d474d59b312925dcbb57d6b5ed2baba974d) (br 185 (k 4 7 0x6ab048ba8e9d947a5cc48b92e67a628f2971f) (br 190 (k 5 12 0x99acd7950d1f0524fac1614bdbc99e27cc3614cf5991733e86a6a3f4b) (br 195 (k 5 9 0x11a5a91e8fa86c10aed5e765757b3fd17afcc43045d23d563d9feb3046acd17a5a76cf) (br 200 (k 5 9 0x14d07f6193e559feb31563fe14afa3e6ccc436696cf) (br 90 (k 7 15 0x19e4b91fa6a626915a5191e9507d2e4ad4996651b047f30299aa3d717a47a768fa63cd11f56a62a688fd2e7a5ef0c6794b5770a57663b908fa62a6d2c4799f8129b6f25cdf4991637c953047f598695debc524773653baea7a47e9a5ee949ea3e4c51f50d339d97b9b) (k 7 12 0x305310955993d60a9a5366214b8fd347d4f4bd328cd47d4d29abdcd8c1534cf2bb311e8b34c51f28e9459a6247a768f9495444c6ae47c852f58f4bdc8bd17ab32773118ebda3c9da731fd293b47f368d)))))))))
(br 188 (k 5 9 0x37cd5afa473d183350c1bed544f6465296644af48d) (br 158 (k 6 11 0x46d570ad246d545dac2ad8251a9c7f99f4f1aaa6b4a93a724b9468db0c6a9831729a9d8bd5253b91a2e2e586df) (k 7 15 0x304918acdacdf4ce9abaaca49d392464b8b355cd5c38a63fa2d2b2ae9caacbbaa887d346fcb45da563f9566091250db355c2ab4304d52737d1f45249ba1e36aa183552aaad4ce9a9512343e9a6084492e8b5450faaacab9))))
(br 150
(br 154 (k 1 1 0xd9) (k 8 15 0x29298a7b1b3544c5aa2b465204d52e5bf232865c8abc6ca750c9ba36a1a9adf29a6fcce633b09b5ad72be9ab171395654255d5f56da1624228b6909bf59989a1566aaa18351f51f4c414248d25596a98e451aa30c635cb7c366de333496a9c42dead5598eb391863d24792a4b9343590b9b798f510c68c258b436f5de62a1cee9a12344d24a94f5514e4334b52a559c492b50d5fbb8b358a72cf29a59b1c2258da699e5255991a72d57f8c30c79c9b23fcc7ace84479423663e989b447a3e1ab3b4e662831aa7fd7e2f25))
(br 152
(br 146
(br 135
(k 4 6 0x11f365aa63c8cada8ea1aaeff)
(br 165 (k 5 11 0x81569bfa12df23654aed7caed645ed5d9dd346ca769fd1c574c76ca9335) (br 145 (k 5 10 0x4e6da56a9a66d5d6309caaaa1a9b6f3fcd0ae2a699b99abd742acbb639feb7b3751) (br 185 (k 4 7 0x2eef6c7a8f5f27e46cffafcec45a7717) (br 195 (k 5 11 0xe5d5d33484775eebf3b51cafc5c9da3ea499b35) (br 200 (k 3 4 0x4d51f45cd9) (br 205 (k 4 9 0x2675d5bd7b4fd21afceca3a2ed9) (br 139 (k 3 4 0x2af5f4ecd9) (k 6 15 0x2c539c4a6b3b143365498dac25c9aac49025266b5f0b7b3aaeaf75f9dd64a4a774d15f9dd1c9d8d533ebeff)))))))))
(k 6 9 0x1654e46c9692d6caad1aa45d239cb1b550d550cdfaf95351d35aaa473d15ac6a2e356aa8d09dc8d356f9394ee674d))
(br 154
(br 146 (br 165 (k 5 9 0x2f53b2a45eadaaeb64364c3558ccc8cc16a99356d2743e3663d242b5b299ce4a498f51) (br 145 (k 4 6 0x5198e6cce43357d9cabf491fe559626398751) (k 7 15 0xd91815e9b29dd6521544b794d5dec6c096aa8d24a8a42277a120d339c93bac8305aaccc9d39a486096361266ab5489cb54ad5756131db355266a8a42277a120d339c93bac8834ed33549332b5b2237615445ea77592c28db66bf9b2a254ab249cc6c6d33a4e443fcc7bb8ff46cd22c3555895545cc133dab87242555b20c3366375fa495d2b47d9cdf447e9a2acd947d820ad50b654367a7f0f))) (k 4 5 0x1392aad9225910f2649123655b3d))
(br 156 (k 7 13 0x29aa9d54a9cdc6184f56d45dad5a2933d6f96b37e9b2308b2eeaab6c5d3b060e84b6a877d566762fac1242cf1773f8b8ceddc5ea6c852cc60946124b328d065f4a1368c3356935702f37daa7f1626ab1cbe98e5e563285aad99185f5b3235ad5951c555b33b16f5b646b5ab2a3a77574ce9725) (br 158 (k 6 12 0x14ba4ced475c5595454d3fc56e96b1aba7f8ff31ea2acc8c355532acffaf93b54d4723cb39baaa2d2d554cff112b4d54c98b94923d792a6a4dad7f624a4a76df3046c97b435364721) (br 146 (br 145 (k 7 13 0x1572eebe977a58c7354b118f8dabd2455e934d0d2d26af470c7a58c7566aeb7d0caf81f4a1bc9bea6d5eb33b143abadeb1dc4598a6d7d5729b63694366fb5d6a97263cfcac8ad5357255860ac48d6658e50dff51) (br 139 (k 5 8 0x13faaa3f615c4b09ff514845855d5467ea19ff5f) (k 7 15 0x8dd7d511218fa93332bf732b65ea9a52557a1c3ca4aa2a693357551a3cacbd860d1e92af8bcd856d574a68b12a4d9b097228f496a98f559f8a4b3e365557d2855bab93350d5d55eb250d1f908ab304cf0df9f95567983495341f582a6d66973b))) (k 6 10 0x87ae6afa462927fc3d2356d3448e9ab95e51717d6a97a30572256df5686acfd4f49d338b917a3a9a4cdff55)))))))))))))
(br 86
(br 89
(br 97
(br 70 (k 5 11 0x7f92a421fc8b8ca6e968cf21d6a1dca4444fe3b99e4faac4652d49a231b) (br 85 (k 6 13 0x43cfc40d2236906438911b4b1459121a4b140d3a7f0aaa6e7b1324d9f47f226220f6339063fc46ca0fe27a44cd9687b2247f818eecf0fa4190e448fe669829f) (k 6 15 0x42d269aa232925241aa64a55342ebe1fa9d1249f03e92238c6652a6aa6df21e96b51269a92527481aaf195aa231b04ec45215acdc23290ca4495acb4aba3e55d6a33d1f88a4233e324ea6f23)))
(br 111
(k 6 13 0x2d449a3f231354fc64a5a6e9a8123295aa4c8d8c8a5a35532c4939189f2360627542cf2322528d594b5464a167aecbd047c8e32cd)
(br 96
(k 3 5 0x4644a4ff9290723)
(br 94 (k 0 0 0x0) (br 102 (k 5 9 0x25c13588a72ab8c9195552d92a464d5231531149542cf) (br 103 (br 80 (k 5 9 0x11b0abaec44446367fad49b9562ae6a96a167fccc991237f95725) (br 70 (k 5 9 0x1252d52924a8c9a45b1325a9dd651192ad2d948b591a4d03) (br 85 (k 6 12 0xc31146e664ccfaa788d87e33d2c339cc4452d3d93e4a9103e9a48f364934b64a2549f264d942c244931f696698884949636265fab50fd5a84fa1711534fd0e8b553c66484929d) (br 145 (k 2 2 0x216b5) (k 7 15 0x94ac29bccd3922299253250a9cd56b5644d55954cbec9c6e327e85aeee3dca49f23d2d92a9a4968e27c0f65dca4be25215d2ece556fa9d13b371373d93e8f177a5833c9a6ebec6e2236494a6f11858419332d4ddfeb5))))) (k 0 0 0x0)))))))
(br 108 (k 0 0 0x0) (k 7 15 0x1214dd1922e0ce438feb52530f20642aad822d5374b51942c864dd0f3689dc3c3e86a35aad12495294643fa3f571063fa7e8f9de46c308b55a32bd1565aa1ed50da10694a42c391923608c148e324b97adf)))
(br 83
(k 8 15 0x52bf440d568cb044796ad51fa4c9464854d4a50bac84ba14993f4c1558979b84a51d278fe4fb04a1a6437a8e321022aeae496d651c74609aa51ca61e28c3ebf592c31464291e92912288fd5291742c9f43c2970b49906b560b1c5296a12e9f912529770b17641a069f21d9260b7c8895624c55cfe162872d28dfe27c9498e4e93133957111ed2510b9b98e5c92e1724f1124192e489fc9f55b04fd618888ee7f888bfcf6438c13f4b54fb24859fecd31d760a1668d65da7c4959a5dbfdbeb3)
(br 80
(br 89
(br 111 (k 6 15 0x444392963632b3c1ed4b26c6988a2a9d54c2971b67aa69313a67a6f230692249996a62ac95588a4a919faff2364ea46a99fe92ad48ca5a8d89bc6e22929117faecb9246bd) (br 103 (br 76 (k 5 11 0x46418f199ac6c46cab9cc742de9facf232171963a5a2d5fe55c944965aae8ab8e8fb11) (br 90 (k 4 11 0x236328da96a6f193dc451d4947fa4aa3) (br 81 (k 4 6 0x4751b1069bc44ff48c4f6468ca3725) (k 5 15 0xa7c6cc948d373fc2ac27298c653a8da6f3388aa6859fe8ea2a7b07fa3b1b3d98f25)))) (k 6 12 0xfd4f9163bb245a94f494859feb57e8ab139495111faaea1cfc21c9b91c7c495119696a45646ff4c8137254553191bfd46c7)))
(br 111 (k 5 7 0x4ed234de2aa326c1be2a48e324392e454fd25d0320d3ec9) (br 106 (k 0 0 0x0) (br 85 (k 1 1 0xfd) (br 108 (k 3 5 0x5191e511b4a5) (br 94 (k 4 5 0xfd46c4662a6743145e46a3) (k 6 15 0x1ff4f2724b51d7ec5c51936494fd9884ae3a8591e42d1d3696228c954323a92aaa98a7afd4664625a26f798ea655d46c42d234ee5aae8fb258a89e93d1f65a98bf51b4654ac7)))))))
(br 89
(br 111
(br 103 (k 6 12 0x444fa48d114b64a40d2ab524a8d1115253a4492a15f8dcd48f4dc2cd643893a9ea5b292531d48d6a4a55948d1b19) (br 102 (k 6 10 0x186a99fe96a5d25044a72ff4a64a4b67a95c8c4f91e4b84b92532ca48f498ba12d94b0e222748324e6a4a56f4de4719) (br 93 (k 3 4 0x1272327cff) (br 94 (k 5 13 0x9baa69f08f49c8c2964f92f2912f614dc9aa231b8c9194b5232d67a25b1b9282ea5c9f5cb0cff) (k 7 15 0x1194c9622329eca55349c8c5aa329f26ea99529192311546aba9ea3b194b6524444b6321ac9b1eccb292328ea2224c6d6a033ab3111f52324669236938c92ab54e92548d62c3246ff025ed71d0ee96a2aabc8d864f9feb9)))))
(br 103 (br 146 (k 6 11 0xd91a6969192388ad446d6b2d11b31d114b56a66c64484b53651e969263362248d192548da32891f5321325892ad91632d24dfaab2468ca961626696aff11e51c8e5a2a4fd1c5268d) (br 140 (k 7 15 0x28e662aeba32532083388fa9d2ac89254996189d1b51d15d4b65251a6e479567d2aa8ea5a4123a650ab31d93aea556b1114631ca32753261ce496a72a48b5ae8bb93eb54ccc39a84fa22b5326b2366a618735a391a1935a986999ec64d6a8f28e531b) (k 6 13 0x18711454fd11123cfd1f5554b55691828d32894cd92236519fb4f5852b5ad2464abeaaa6e96a46618fd4a5215acf446c8f55a46648fd0ee3292b115a84a96a469ec96bf58731))) (br 93 (k 7 14 0x1628f8be2d67e2bc8d4742c91bfc8ca06889113f56a4648cad70e23d47222ff42e9ec92f425c794c91a05b3e91a3b92e30d749f8c99251d0b4dcffa790b444b792e8fabe9f97212fa94adff2392b04888936092ea7811b234651e63a4c9f25e4acd) (br 97 (k 8 15 0x5a99a64a46950fe4a53f1913e8fcc4888bd1731d4844ac4457d3f19b589340c27d1311338559fc5f27d1f2161729f31e96558fc4f90643a164d95667ab88fca4491dd532e4a3b1e86c102fa7e8fd2c55d7c4b8fe4f93f27d565c98f1927e8fc8d832523e455924766e1fc9f13f358c94b4c52d29e2ec662233c6ca5a5a2fea1a5c3bb1c872862f9f88746ebe2551b232c7274be24b1d292968c725e4b234463e2329292ac12d4b92753e9916a8ea6a88855c2d114d65a2e5971567723f3d91891ae592fd0ae32a6e55a7e24ab5232ab3f855cfcee7b) (k 7 14 0x13716a7ea224c9162d42d51f4ba3a4c4b44b511a590e11a931a5378f22d1e0ee4da7b252d63e09b3351b2529695ad67f2319246aba9996a18252a344cb2445911a5ad45acdd1e27eb53fc2c265925552d5a84696b25304a391bfc234912d47f9f5824454754c3b8e73f3fd32ab)))))
(br 111
(br 96 (k 4 7 0x4b93e54b0c7310b8ca6cbb) (br 106 (k 4 6 0x479364c9b4a50a34198723) (k 8 15 0x45485ad6ff2b68ccae5a1348508185a4677ab92b21cff48e9242d1d1bc35a5c1345b35a7e76a30de4490e3a8774e96a0da3ecb46b0b73b22e774f88f4c94abb09f8ea330313a1e53156d3f121a1a7e94a071548e321128b2ec830fa40d169f254459069d2464b5038a87710e4e91eaea36489d28c94a4a6d107235a88b20c969928ca6e4c51d247194973239137466fab5853919944de7627e77555319688b81a3e1dc8e419364ec552ec308cc555b4fd232941e53d35a5d468188f8a6ac90b22e46a5a329ba5d86bd)))
(br 99
(k 8 15 0x9b274495fe378fe993043793243a2ea323c1bd4f23c9f4ad2520d464c89b2949f20c6560a371911d4cd264d9832f4a36192522c9da5291b0ca3418fd46c99304ca3f4255628e93f250a549c6c51b0cdf0f0da5281dd864cc5487c6498c754622ea347899986a32648f8d8d9b0eada253f133232f2a57eb2430e46988a2184bb0c31c66251295fa2963604dd2d5d8e8d24fa4c6b11949a770b0aea4c778e8d24fa0cb7aba19557a5b0d82b5)
(br 97 (br 59 (k 7 12 0x46c2f5fa47d3251cb4a79030fe2a27e4237a7e1f46b5548ecc65aab1464488626c58936ab3f8a31467f4bade2f54355e7e8fc8c48c9909f5da066d306ae11f98ac31d49521cc899c192d27ad44554361d395193209a7f4fc9f60a371909f93f39519fac9) (br 53 (k 6 14 0x20cc90fd3053e6509f29a865186faf11c5709340d3e67041a1e8cb053e3393c5590664c54bd13e449bc1b489304ca19f5e8a97a87) (br 77 (k 6 12 0x4fc13c8b4fe1ecba6f31182454c1aa891aacb5554b22acb548e627f47c6f0fe8f9af5bd6110b9960c29af5fa2163623f1d3f582454164febd43d46971fa4ca3e9f) (br 35 (k 5 10 0x834c8e260a5c6717f4b96a48c93419fc52ea6b39170f1154b8ff1f1166f) (br 29 (k 5 9 0x609f543164bda7645c3c8789e33cfc3051b4bc7c176972adfa25e366a9066f0d5304a69f) (br 23 (k 6 13 0xfe4393e8fdfc326768ec6c9f8fe378bd4f86a94725304fd46f5e304fd3545ea8eaa3f48796a649f6f219c831fece1777f46c43e2aa39883fa5c6f21cb253) (k 8 15 0x46cc10fe4fa1e4553d226f24653dcedfc1fc9f43eff550533f8de494fd354c1aa88e9fa7dbcd3c20cfe8787d278833789fab6a694cc14fd9c4b49e878835fd374f93753c8337d0ca6a72329aa8d93f25a81a7efe5cd572af6113c7e99519b3cc412e8aa7ec92785321c8b878833786746c8794cfe5917645a76325231be864a6371f08b3f8859fca60bb29a5cab22c9e156458a6832b8ce0c69720cde1467e9326094d3e1722e0b69743cc92ad3e4fc9f3790b3f8278de4faad0b46d0e08bbf8ce8d9267f0fe278af1f23e870fd3f9bc49a7d0623))))))) (k 7 14 0x92b3aab4f4ed2d13e8b2652523a4a525369214a54ab524a8b83ed5d2b5aa3e9f91ead86f06d2d64a8f55c8ca191d8b93953428e73794c96a6cd872ac2797753f067f8ff9ea5c55d6c3fd1da7af34d2f2a523f237e8691151d16a9f8db249288f20d1f265179188aa3a9953e6e1564bc750b27e32c1)))))))))
(br 140
(br 89
(br 95 (br 138 (k 6 12 0xb28c1558f6324c1294952856e4953e505256785ed06a71b163498b737d421432537d5e675394957a8fc8c489129292a6496ec3) (br 136 (br 141 (k 6 10 0x3d93693c8ca1a4ea7aa7472ca9b92a41aac255166fadc4b71222cb54b6cacf16a99a7c3f97963529669926c8ad5a844872714dd494a57ac3) (br 145 (k 6 15 0x459866fa87771872751d3f47c61a66aed4c9296a6fa3ea9a3c5aaf255d3f9295d644c0aaacaab325b3a3f291865da3e4dcdcb694bada4a0b8d916b464971a4da6eab0a3998ab9295d4756ac7) (k 7 14 0x9b95c4f83eb6a45a0d494dc44c9450cb7a5b6ed299a6f95e520d64d91694add472965293645b3c2248b5687b37d2a4fb0ce649c3db2e339bec312a9b0894a9078b186c593693cdc30dbe56895474bd5baaf4f2955663cccbb))) (k 6 14 0xb286e4997652a3e6cc6c8da468f28c64926509b2b70adb2a7a619b33916ac109351d232ee3646ec29b91e48ccd30556df))) (br 130 (k 7 13 0x22c5d28c294a1979465bac224d1f8db1c8d946bb097ccc4fa3b0348c3ec6d6ed92369e96e9ca3adb13a45aba9e893a46b79c86cade5e2828acf44ee355d5b636c31b244aaa1d49929c53ad42d9e92fb683c932752d63ac1) (k 8 15 0x25ec7304bd37c49a3e9697ac32ec8f95e9697aa3992558c12be52db0bd2765f2b2ae4d8a12bcc963941655632f63f2309996ac730c649065ab6d32132c730cbd928c723cbd8d8b095edb5dcbd26cd90f2c75189f0fa1e63a2e8fe5a92e932bcab60c2c1ba7e2b64f17d1f27d821576b5955f51d232731d0c23e94e4c92e55b043c956bd09945946c913fa592e4d9168d992c35b92312ec15d88ea647527c5a9568e91f94b0c52d8655c8c4baf5bf03)))
(br 95
(br 93
(k 7 14 0x26ca728d821148d3355a1edbe3052d92c5c45d826fa4b4708f62d5349d298bb3cab2a71508d475be608c7abc54d292e55e56ca325937571826fc7e2e14a56946639cc46a3a5aa6c4951aa9a3a56abc6f96b278884dd5c92abd1f8ac8c4f8f64d55628d9ea9a461693ed7460d0449d9eb537d1f828c593693d754f19eb537e231b)
(br 97
(br 141
(k 7 13 0x33c94cc42549bc7ad62d2ad364c9448cd4b99e2d4cd1e45a55b2998894d7647112beb598d3653d5e46c9f54391ad22e58528c56936519728fdad69448cd4b94367c1447d2d5c85193f4362d1f5e99b15)
(br 161 (br 92 (k 4 8 0x13645a5aa314b22cfa9ea5ab737c94a46ad) (br 57 (k 6 10 0x13f13ca999a9ba8a2b45b9ec975b11533c89ad9ac4a8892d294c8d315692e4f96e8b122999b287923494b7a2a6f4b) (k 7 15 0x19b112dca3296ad49cb2b7d1513f47d5a12938893ca6f22bea69bab6226c885244a303edf49449537919124bc457a648a5916ad364c92f61e28d25254b78aa04ae8c24ba2a092c5c9527d5a9ea5a8aca5614de9645d1122b37ad8a32d4952dd3657))) (br 165 (k 5 12 0x37d250ad4a662ad8ad678812628fd149b16a6499a5b9255155a8fca456aae47110cf88c3d15) (br 169 (k 6 12 0x45c23e7b28eb6564a39895b4c51f9f8ad2f666992932549728cb51929baae4711094c4646abad6b7) (br 173 (k 5 9 0x1234953712a5aa046f9b233c6499b2388aad612e428cb758557a2a4a5cc5c9296f15) (br 177 (k 4 6 0xdf4e52522a4d96e92a2f23) (k 7 15 0x94cc4cf2232309891311494df9490237c8949572678b7204b991a6c12b119899e1733133d378327e28f119899e222dddfd6745646ab13f888ab22ca2a6f11918a2a2a9bc8e4b7b1565c96e0fa9baf28fcfc5696a4db3c9ba8b23888c5a3f3f136cf2de1f6b)))))))
(br 141 (k 8 14 0x1dc429418ae7c48eba9996a1dd2b39e2c2d54182a2b631169896a5bad63799f4f26e95911bc95b37d2b4dd252e5429894137c95c5492c3ec61cd2b1bc27d2b39ccc4ace76b22cdf12f3e19e6b3272b0fa458a75328c4c6a6afa8f33141a9a0e9e594bd3652d524a9c464eab24a82a522533388839d0d834cc6094a37e2a93a3899d1d5659c3b1a54127c8b30651a662595649d1d6e04fabf5b5a556a396f3309f6094a9328ed662d4f14a9894333116afd0ca3678c48d35d143c4c1515506469b) (br 85 (k 7 15 0x51c494dfbbb1256d37a0c8cab9419c8a4aaeada6edf91c146095a5bd4c91d2c235166255b4ddbe4fd37928df5e4d98eaa71114e4593533e4aa0c3c5b862d5bbbd253755dbe1ed5b4dd534746fc9c938dc6697a8eabc98aaebcb4a8ea6e9b888c11b33995a5a8793f33) (k 6 10 0x22cc14ccb537c4595e95ab650c8b4ac95ce5b20f6850f6df4e6ae2f53717137b5ab6458af4dc4426eae494df578c75e87b54f3b15)))))
(br 97
(br 143 (k 7 13 0x5b22c9b23aaaa7a4bb04ad12e3593696b7c514d94b99230683391371b09d27e9b25dbe9793f48c975b8db2ec5d9b71d1f58248cb556c5ca5a462b6865acb720691d5d436093397890b0637050a0a753d4b56e5b4b0a752d4c9be0ea3ecf5831523b0f) (br 83 (k 7 13 0x45460cdc830c99fab628894cb4bd8a8a32652e1767d4f4ad60d0c216559767d609034bd9c1be868789743e5e4564a5696e50d0360d54106258b64da4d036092e2f5038a91c42d03609038a9ac24d2943d2d5696e2de066da5f31) (k 7 15 0x18291ae6a32acad1569927c8290a37cc13798f8b17f27d3f85d9c27f16b39ad3112a4c95a5d8bd4fd0c2152d364fab3a6221e9313a56a14569dcd90972b48997aa694cb6868310b6092e9fa2a21699d56b621ec12251535903157adc5d0f988c14c6361fe4625c6f43cdf2726f9ac8dab296cc66e0de519be9d12644aca6c92f3d2b4454b525cad85a632d2f6869b)))
(br 111 (br 96 (k 5 11 0x57b6d2322e9185b93e796d895c753715c9f5052355c0c4d94ea189f8189ed0d5f0b0fb15) (k 6 15 0x96a3e57c55172568da465055f4749bc8d478184862a91a7e4b93e4b53f5dd0c2872d8a8a32ae7e91cac4ba2aa78590324685cac5dc7e2ec912b85a368189ba8cb722aa72b4a16d8a755af49b)) (br 99 (k 7 12 0x8aa828bcad3726c505258aa1e415234dc6c6092d8d8834ce5e256a7ce44194699cbc91c945eac664a43438b891a0cc98a91d5b53d1f51b82b6c95a5247e46495238b8a336d1b82aec508fa4cd1726ca75188ba8c51e54b547851a9c5aa3e5e1425ac8c4b47d5097b1592847d0c99cde3610a79414652d5830b) (br 93 (k 7 12 0x5388f27e86a32ca85ab48aa2f2f22a50e471b4943a8aa5a52132893524c685f51c0c226428547cfa2940cd567d268832ad054955a146831e429e0649a3e7d0b6858e883264ab36b048aa46a2a4242c7348e5e216a18e691cbd0a13a96a7b4329c4acdec6ac32f5188aa3d1f4ae36c9) (br 109 (k 8 14 0x12550d2f16e8d89b5185d4295aa51439f9b442e4a8da248ba7297a3687cc48da5ea1a568fc8c1069f2de86578a1a7c53c99495568f28caf9b8a32dc8e91eaf9586b674366c3315543ca3caa91f6b11eaac944196a3cd0d3610e40c74ad23d3d50c94a5e476824ca7cb728647a7297abe3ec10b746c8f24c2151e53a8cf22824d91653c55035598d48ca550af448d335796a42842a0743585461069ea2a53a8e7228d1f27e36c9) (k 6 15 0x1174551b10595a2a91aac20e3e4d88ba956117d4e25d314fe868d8a194e8da568305d1b4f29b28c9ea3b0527a3e994972ad83030ab81a1ebd1568f94e11b8fa568329e06c9))))))))
(br 93
(br 141 (k 6 11 0x24e3993e3dd4c88aa6a0a0b6b22290a6294a4a8acec22c459be9e48682354b35a84993ee1afab368ca0dcd634b64aff) (br 149 (k 5 10 0x48d3b12d4d5397ea6248e5224e3b170de45c8b49a47150a713d91dac677e8d53060aff) (br 161 (k 6 11 0x2a3254d5411575ad5f92ca4514c79296b1117756a929e97305183150a0b04ada6e53b7e0a9ca4a948a149622495113062b3b) (k 7 15 0x2b51715a60863a98e60de8362d265a456993212d4a7930e618d672b553418f66711749ac76b07ba9ae63552552526df24a4e5354f4172df3368abe9396a98f250afa0dbb0ec6b26e4b298b81f69266a846fa2f311825a94254c945a9faad88815b45356922b506ad86f9bb7c54ad441ab7172e60a15b174a5312d45a827a2e59d5d39514fd608a12b59a63c95057f9713062b23))))
(br 97
(br 141 (br 138 (k 3 4 0xc6cc4b92829ca9b25) (br 136 (k 4 6 0x252649aa89112ad966ad14bc1aa731) (k 6 15 0x14d2b53529a5992ecea8abe9492a55a5ac16749b59b264c851252409749b5da5419e8975cc15314a4b5a532505bd253d494c959953989319a895262b94d69a2b4b94860afd))) (br 157 (k 7 13 0x37cd52825167298c95212daa688927e925153727f299289c952949ec398ae6aa255a4cd3998c446f88899b494f4b729244ab68a4c4ad9b889365aa2dd730515a9aa629094948c89112ad4c6224c4ad242b96a9115053548523a1c3c9ea4a6a854adc851dc4db7d7315) (br 153 (k 7 12 0xb94949ba8a6aac24de9248cc91bf379893752e4b115044466e6a8df1ac6fa4f454dcd5ad866b55454d817dad454592350c895cc141bf31222549faad2e6b6354b94da971705696f534dcd5282b9b5a870f) (br 165 (k 5 11 0x14924aadc5d4143d150a4adaa2c94c7cc4a4c761e2a32524aaaac7298b9534a62227e6aae62b23) (k 8 15 0x17240a534306b5b89be6c4f63f26458b357c59e4cc5a2e86d5a6cc5e0c45511a18b744445c8d377322e10a6ad5d9327e59adc8be2e46d5d8c4e5254b5725353f3f4496526ac8e1e246d52e60a4dcc5d0e236b13582a82283258b864eaad54de220e67b354814dcb92c69b22e9aa924157240a2a8b91d6c8890543cb744515a1aae3f52d454889fa5ca2e8ad0eb62ef054a5111372e4d5829fa9493f88c8ed753)))))
(br 139 (k 0 0 0x0) (br 145 (k 6 13 0x131039ddc9b3d8b5a967b1f89615e399ec46a6cc92b8458d6af2669b4988f4a54b26d6f1107b0f75b22dbf0504696249936c1126cd92a0aff0c7929bf15) (k 8 15 0x88d4c930dfa2ad7054dc9c9525b827ce67b16c9b6090522d9aff31c8287b23cad30461504b57fa2b2b105499314a515496be524a12e51543d119d8c18f68324a5ab069327aa4a4b4310a54a73337f84d9169366c262b9c44a4c169e14c3b22cb7118e62de4f5324e4d9ec9396ea0a5292a236b092a6d63afaa69f1414d55f92a5256a228284696e58c95331392a54992a2b412d56941582454cd63820e9ea09f444a2c6164bfd671b))))))))
  · exact (br 86
(br 130
(br 133 (br 144 (k 5 9 0x17929e619bf6f1724e96a619bf7d16a196d325cb52fc656fa9f53) (k 7 15 0x69a654f504b5151a5a7349145c9b1ac3b6eb1ade3094f4bccb9c8bf172c12d64e49cbead63690e95294818782c8da58e920ab9e8b2776714eb3a04cb5dcac5c9795467253e564ae5a584a1c74a1cb4b09733b5061e2a6a2d25790563d996b98f90f53d419b8af1b49993c0c30ca75d9666797e459962ed2e2648b29d5e53d791a4c36089d2043d94ea0cdd6adb)) (br 103 (k 6 14 0x36c3fd076da6a90976598811648f5260636cb324972b511181a3e83d3c4b5474f62641e3a87d044fd2781a0e87966c3) (br 143 (k 7 13 0x4accb30d3b0a7b0f212ccb569a7614ebb95bfc9fa960c369d4d6f1873b4de42df14953d3b516569fa970f1be61ae249d0f9a85a95661ace7e4fc4c5c8a254d26378f654d3e515572d5475ac5a983537f8a72d4df5b8b9585455dc9ad4d8703) (k 6 15 0x14e176b9585538ed1d27177112822d5415ae8f1337c504b337cbcc857688bfc47541818b5505b70f0b337d7690a5e40d354be1f5141c504df132266725ca749fa066da9e263fe233d))))
(br 90
(br 78 (k 7 15 0x9f08ea6b49439494bb6c4d4454769295051e93754851d4d45a22a045597612e57976619ec876d86d85e13dfe7b59818c0d160c3031dcaf40a6434b4a1a72a095204d395484198ece44d49f40840e3a9ad5c874aa7b2927222c2791e3bb4d3e1329ca1d3d08ba4a73138183493250a1c8b11da4ab689a6e53a05b622635a2d664908f34ca34a93230c7b4f8490c4510a27125516b9) (br 103 (br 148 (k 5 10 0x2068714cbb0b48d4f42348143e079510f8189ea54a920481a1db65993743e937521f35) (br 168 (k 4 6 0x25b1347d0b41c2bdb70f) (br 158 (k 5 8 0x1a481276d4a7eb3a35210ff1246554902909d4aaa36a59132be8335) (k 8 15 0x5c555575896e48da5a8ea6b4911f9f97db1a5b3926b59176b92925cb3243d2d5548d9ff75468ff43c54d0454d5496dd6fa5f44c8d2549591a4925c9372a1325cc6d0f4454747e6a0958d902479fe994e4a4a72592e49faeaa912e344089f40d212eaa9ccb72c491f43eb24d69213429eeac8aa4616e58956549249216e589524413484688151ad24c97534c6c548d24cbfc81a3f1a23d3725aa9292c4952591a7927510a40cffb388fd2c46cafbed0466283032f8db5b82ae928895edb1b6a940e1e28236e1f1b58537222ff23ceb79)))) (k 8 15 0x5b9fe4fb4c3d982c325c9b1fe54acc41d72608b9d08532ccdb0d296a1ca1a892f36c9507f81a2287286522367a2fd2140cdb0d68997e6d94c8f90a88a7621511bce944ad2aaca5e9097e6d94b5041dbcdc53d30c2c4d9494a4690af598f645afc9b2829491e89b0e16750d24c85117c4cc851621c308ea9ec4c9ec84a381825cd2872043da34a122c204f65b90e558ab4ba65b647d0b09c85a9647d2942e1e9bc6c4de376308d2884d3a8759ea528b057194ff634ea30a7b2d2068f90bc690bbc8c2949135b4b99e90c3554846bfc90c2c5192edb1ec635794f529205528711f4449a3fc811f94281a6566bb1766989f22d56519b636cbb2064fae4f64b8d325582a7)))
(br 135
(br 109 (k 7 14 0x15519541514a514abaaaaa2975516f2514a5449413fd454eccc4d51d4bd77511414bcc32ae8a51541cab0a0cab0caf304de55a74894a94a17ec39aca44e91a9689d1429691a75a284e983452a9453288bc2951276aa3049d4a899a06bb32cc152c2c52a8a9a8a55144697e539995551567524aaa8b414d4a0d74de2a497236af27532cf) (br 129 (k 7 14 0x1691414deae438db292529ac7d27252a0a221b48d6945c97661a1c439ae1667895ca5ff67085a76c32893b1e8cfa096921ccf25cca30c9e4688d5089b0a937b0ccf32cd74b0cf34f3314b6f9d8b730b3bb5a6e33d1f9a8c4ced777f937a0c4c4a51a2ed42a3) (br 94 (k 6 10 0xbb29cc313324d2b85a362ecb92a4c161a1c8da5e958ab25c72236d947eae43a54539be61a8229cdf506b63fd3b9991d4fc50cd63f13031a2c7b8590b44cff4993337d5624d86bf) (br 84 (k 7 15 0x256937d474452852d194b7afa9b90b4be575530a96907aae549590b33e5f45216a5a664be8a3fe576712f6456928541a28cf4a545c28afaad745f929c29614deaa47e8b3f0c3475413797e6c8bf4ae3e2865335) (br 149 (br 64 (k 4 6 0x28c256529ad2c859772f26713) (br 59 (k 4 7 0x9a96e7fafca31772f2a2b7a6713) (k 7 15 0x145294aab2a528ea1d0ea586aaa28c48fcd4aa94aa2a6a4bd13df91a4bd0b47d33d292947eae43a54978c35fa9647eae2990e4ce265191428d2a282ab34d436c976446668f93c11a28a572a9691f4a495c29414be8a4a51f9a9643fcb730d7e43a76304bb979468998c28d4a3a92fa292947e6a2177d266859449a9b24c9952a6d))) (k 4 5 0x89b6467d4430e268dc7c8d8a329))))))
(br 105
(k 8 15 0x4cc9a97b1b2664ce92255329ac7c8f8b74bcc395861a7aa713b3347d3e0774c916d94ccbb47d662aa8e93f3347c99d04c35ec4ca5a5e5f88fa669eadcc327e26949fedf14f37cc34ce3e4d52b2f48f946ab30e363653589c1ca292a14cb310a3294abf59ca0aab2f0a5a4c4cb8a557a12a89af53e2fc6f92abd132459be9fa98d94ec4aaaaa2a533d0a3a236f58eaaa0cbc2551e2949caf57294afcb094183a5ea3c4e570b14754e3e95a3a83a364744c9871b4ac94a6a7fc7d2a0ff8fa549e42d07b3a2247d0723e95a530b4467a29cbb28253b651f89c0cbe87ab497dd2832df444aa2bd4bca8c76aa1a5be8a296c2c4caea9e9a55a451166f244bfc4f4ca96e152f528a79be539944cab23d1466b21)
(br 95
(br 133 (k 7 15 0x26649b04851fca9266222616da5690952bb2bc2ecc12bd662cd524f8a2a82aaaecaf6da426f11ad2b0a2968d2977da288d428552147a5d4ca508add15a55d549a08752153396895a4299ae48f3fcabaaa2c6da4223632acc32b6d215d88dacd752549f6c8755149554a6422cab2965610f4724cab5e952df12946d52c3) (k 7 14 0xcaccc5d97a59a5a2ec88a5acf6dc6d274849ac7455a371f133599566dc1c47c7f24d165453d33eba31a96b3c9aaaabab646caae96cf68227caa8ff6ca7b4151c6cc751199c4c6791649b0c8392f30e26df))
(br 85
(br 150 (k 5 10 0x61c4ca345cacaaaea52c84364a522485899be90af4a294a6faccdb) (k 7 15 0x4ccdf30c36cbd5d975695b23653a65186364ca3d1b651a844597651a3425535899b66fa0e2f5218586daeca337e6f7d0ff5d9b26f8a2cccdf30ca227435aecdb328a3469437316b57537899fe6fa0f690b5986aea674b899138f890a56bb859be83d7c859466f8519769ac4d2f49c90a5eff36d0717a59c2e97551354e97a5d8bb264d913b332a73d898cb2dcbb7f9138e9be187292f4cf838b32f61741))
(br 80
(k 7 13 0x1752aa526eb13075b89533d099525395d9524eb6ca310b899466d89a8ee819531314adb28d761be5dc4d2f36d6e28a8dcccbb42d29619295ed044a5b64396e2aa5b94adb21ca39991342e824cd415e899c4d2f28cbd1b9131515db6c874c8a8a3e99c4dbf37)
(br 150
(br 55
(k 5 9 0x3fd1327c46e961b4a99ea2703206bd29689cac15546aa549264ea5068adb10baa94b21)
(br 50 (k 6 11 0x2a5895a559364234db548625d55921cdb5ea435517a90e1481a7e5e93e6d91aa52a24ea149e9b745) (br 45 (k 5 9 0x349b29d11aa523652e55852149b93a5cd548fa2345) (br 40 (k 5 10 0x3a984852954517a5c8bd32cb94ba2c485ff4f0592f54a42a8b411132cdfe479965cb7cc3) (br 35 (k 5 8 0xbd2ea9e91146db64cd4f37e4275216888ff8fd1446a94a59462964285) (br 30 (k 4 8 0xa59466da7b4527b750ab5512e85) (br 25 (k 6 14 0xbd23427f3b5649ed062644e1636e3a5253f8f8df53d1d90dd4b8a069f947a4a423648d52e94538e2449326fe1422a42548755e88f3fcb946d5488a3f45) (br 75 (k 6 15 0x36cbd3426c9493645e9968b53c9fd047f93aa71215da64df3add446cff99a9ea09be304b94f4d952e94115326fe145393244d1d1ff1f2e666a79bf5524e506368fd14818875e9556164285) (k 5 10 0x12744d1d47c2568fbfd1b3a91fa290a3654b4b061d09b2a8a9e2e53337)))))))))
(k 6 15 0x1030acc2d474a51d14eea2fa95214a51fe528a642a372aa290b476ab3312785a068e9fe13b3351e2694d0436cbb89a4e8f88d1ed418184eb6d0385a9c23688b6d212cd765ca64979fedf)))))))))
(br 92
(br 130
(br 97
(br 135 (br 99 (k 4 6 0x4ad071354ec54a72eca4a570b) (k 6 15 0x2771547c155af89f1f41c994e9765382d52a228b253d7c9985cad6708b95d244e94e67cfc3297667a1642c8eb431533d2b03)) (k 7 12 0x27e9a94f475575d6071524e2ce2697b3c2a75f264831433589cf44fd665ad2f638a9c9cbb34d3f9aa922844d53a4a91a651dd2b4f6071f2569092b48503939494ad2132e3e5ae5f0b04aa4c4ecd5218a93b8f849b1cd38599f07))
(br 167 (k 7 14 0xaccecbbbfe0695a5f151038aa5a97cf5272969594781c7c0aea4a3a8b116bdabca5ad606cf23e8aa8e67a869dc1c4ae2a5bc3c698479324f56a9528e456b4a29129eb5a8108b4e96b718193b63c69c0ccb9594547481cacb3a496f356430b) (br 83 (br 90 (k 5 9 0x85a3e4d4556d0d440cff8a99e524d54dca4cae16531031572b4d62b6122681a6b3d) (br 181 (k 6 11 0x4e9aa4aee28b2065923a81a0414b2b4591240d242760655cfcbba5f3505bdc5494d53a529aab32c22930b4bd4a4553d469494d53ac7) (k 8 15 0x81ddd8942c4ac658a9719e9128d08b81a929aa4263a7432ac244a6a4ca4263a1485a9290b5481926599569f13e63a168f9fe2e2c2cad494d61e27d0b28e8ea745b5168581de46393e85a4e8f9fe22a40cad3f4d61e2770b27c8ea8e9da166393e9d27a44a3434e5644a1607bf15e889aa1128d256853550242cacc0e43b118581a16e68ff43d0bcb84291a52a2cc711b0327455a7e56194c2a6b1526a9db09351167fc84632044ea7d1218e9a93f132765dc0d0f42ccf29e8c13a6a91a4d2166adb55595881a177933d15c2852af315276c24d67a13f352052142d1395))) (br 90 (k 7 11 0x51d3b27c839a6559038a8d59e8d32acc30b26a4aa3a4acd341e3e24f85207355c67a5c5215250714d9088aa4cac954f6169d2e240979276929a895a7b0b4ecff818a4a34815989d1dcbf90aec5250f8584e89a4a9dc42cef8558441a6a57cf606cf) (br 181 (br 55 (k 5 10 0x9332cb3579a64e885a3e8b3fd772b16732e168a8ff5d947a4b1d35) (k 8 15 0xc71fc63c2c63aec9aa7431d3f4ad3a1a49d3567a1fc49c548fa248fa070b1265ba74cf4a88797e931aa7f1aa42aeccf2c829656838c7c2c54678c1469ab3d225025a53920e9d2f24e89289a485599e7b54d2f9aa2c85851a1cb727a994e84e96f032ccab42d9e45171459152c90354d02a48999f8994f66a3fd6642d1513b3d6394c176519fe8b95a7e11647d734ae929a92a9d2a6a5818bb454a308a9aa744ca558e61)) (k 6 8 0x69a1e4d6264ae0655c7c4d4b389a1e21606bb0c74ab0ab3846b1c9f2ce92254d5214af59e425651d216070b))))))
(br 155
(br 95 (k 3 5 0x1132acbb46c24d8f0b) (br 167 (k 5 13 0x13352c286069dc452d4a52f20697c85274751b18e379fe5bc3c2ce9681ab297aa70b) (br 176 (k 7 12 0xbb51c4ead431e26599a64ecbb81a16a72a6aeccc8a9354b50fa8a1755296c1ab36d2069f90356d3b9a90f4ed1b40d6a4d53f54ed642cde28e5ac0d539991334cab2edbe652a6818c74fc899a73528d4e4d4de34cab43dbe89) (k 8 15 0x11521ed55153520685890946055a8b5b59514a6ba4c95151dbf8516a6fa661d2068592131d6a3793f2d6d6454cf36481a3b29ae9476f8bd486663520654cd69792d2d6422ccc749d1b43d03519533ce7446e964751b51a5e90db42ae26699474ec832be0640e1646d0f42c2750627cae57c0d6a2268dcd5213790f11589a3e8dcd5534fed617667a17792d49d27f6b4c88fb4d2743d1330b036f9034866621681ad4699b255976df4cf76650909957d4743d236f24fd1d486660d57fa3b33ae840cca3cc4ca35391349d0f40dbe40d0b156212171d654559a646a3b7921e8eb7c3fd0353d74469a696a670a1a689a3e5db7c90ccf7689))))
(br 135
(br 129
(br 133 (k 7 12 0x93a9f852a4baaaa815c46d29eb1ab62cf4f226868f8a1d9f0a4a656872d6948391b487584a18f64c99489acb061b4a7ac287baa541ed430fca733c9331cb59bec3329774ed292ef1d13c5d21ca622d134b) (k 8 15 0x2ef29444a5a671d095409265b8cb28d132574b9a8b0cd50753eb253cb59952b888615614a4cb4b59d3f4cc14d0ed9b7e444cbd3d3d078eb0cbb96e52e52ac89720e6a1869529622cf19e619294ccb725299b0d465f56f58529a58abc544e9bf5156cbb33cb0ccc4c96a999be5589837f36c4d8cc3accec89aeaa5a52889114a45392b5a9339b3d86f96b292cf11566ee44d4b16a4cb5a96d65772cf1112a5aca51aff))
(br 99
(br 133 (k 5 10 0x163459cccb0bb21ca765ccab0b0cd31325f96a539be61d2430e5e32cd32bd2a4997f2b) (k 7 15 0x15952d1b2ec53933130f6a30274a932aaa50cd5b28f94352d2b8a829e5683c4c8aa547928c95a0e51f6d639da221472b46d3b94b0c69a3610ebb899465cd291b253cad0761cbc53932c491334eee2771328d4334e5eff))
(br 94
(k 7 15 0x2a4972748992694a3e9992e24d5e6f92b25d4eab46c4695223f354ad2f4e8a591695a74a9498792fc9525cfe5cd4f1532b53b0c9792f25e955b8c34797e5092b266895595e4ccc3174872fd2b49b4c37d2ab38dfa589e2571f2e93347e26cb2962957e30e5e15ebf4be570b)
(br 84
(k 8 15 0xaaa5485294b517e61d7929d12838778f20ea7e8c52aaa5adec5a9dc7fa7630d7e092a6b0ca39795f3fc6ccbe96536272b129a691328cc3979434cd4f859fe25e88d14b526755a4d9c94ac6214898d95e22c7925f632bd1b95d7446d29565112b33b4bd861ff1349849a5ec329d2946d46234c322651c75113fd973f1265399618665a75550d297a54a56c9135745093ac329cb58a89fc4d1b4ae3e1965927661e365335)
(br 149
(br 64 (k 5 7 0x17642e8661cbca31358aa67130d32bd2685a3e95) (br 59 (k 4 7 0xff26a7fd9ca34ec1165ac5677131772f) (br 54 (k 5 8 0x5293a871ac5091abf28c790a33f88d294af6c83d4487b21d3a95) (br 44 (k 5 8 0x10717c97946a53545394ab50f2268be8d030932a32bcd34986f24c5d234a52bdb295) (br 39 (k 6 9 0x1965723e6ca6683dc42b93299d7450e5e89a9749292839328fcd44e96a518d942d1fa491f8391f9993295) (br 34 (k 5 7 0x274a74cd1f3650b0af28d122dc874e899aac9d2bdb295) (br 29 (k 5 8 0xd5b88c4a296b492526ca3f350af34d264550b47d334e90b3f8932ac9d2bdb295) (k 7 15 0xb50125a94b490578858d8a8bf949b28fcd42d6523d8d947ca5ad65facf296191a2de227fa766aa5e0fe3dafd2f85a5489a9621cd99789d2bc993548d2d4d65f9465c4f21a69308b5594a57b645b90e30d0b49a752a31))))))))
(k 6 11 0x222c332c53e762baaccee261133b698c32859715050994bf61a5e30e36d913b53cbf61956bd9a66596f8dc7c4ed8630d964eda729))))))
(br 150
(br 133 (br 147 (k 4 6 0x293132934b2fcd928e81ab33d) (br 143 (k 5 8 0x2a244d2d3d17e44a7b210a5355be4c95f37ca95ad4c2d57f491861b4a99ea432b) (br 127 (k 5 8 0x16d4f49ee54539216fe149edd490a935527a6fb549e92b2fee255495a753d9093d18552b5) (k 7 15 0x3657e9ecac95d255913d1acbf95a76aca96c727b2130aba97ea484eaa373186770b5296a2bf0a9264934cd0a5eaea52a26429e8d94f4bf2f6221436faac932be224d95fd9c6fa066395253aaa6993a529aa5ac846acf65747)))) (k 7 14 0x13d68d6b36533ab9599fc4d1b04cd3a6caa3552d4d58988faa3552d6068dc74485752d63a9ea8a8fa4f470cf27ea9cf437d4ad98993d81c449d9a69595516a529ab3306d2a521afaa6accf4cf14ad9898b8a42b6a9ecee544ad7a21642a4d557512bb889d4f64254ad4d58f8a9a9aa517667b5454d599eaa267995485b56141d4ead63614e6aaaa5acf4cf15352b6622ff))
(br 105
(br 170
(k 7 15 0x5fc751111f4d5835bad6aca9a0bdb797f1da3a221ec3b19d599d8b32f495a76c769e5f1309512a8917c8b958bda4949598a4cbd1f638af32d492f4b590c2c8ead6161c2ade49c768eacaa6889475acdf4f55753e761be578af24d2e44d1d1f85c0c3662616b21859034fd21575338a8bf53d494ce3e574df2d622ff)
(br 175
(br 127 (k 6 9 0x222bd47d0b23f53524889325263ec70935297a42c695f52aa996b2123e2228fa439b5c4f61be65132a1d6aa735) (br 137 (k 6 15 0x9d224d952c52f0a9eb625f93b55cd94a89540cac95a236712b5d257491b2456564094f3f1564396e3651147e5e85acc4d4a1619be9997d234a1aeaf48f8894a93a5297b21) (k 6 10 0xb1b3aa5c5521111a4aa62fd394f49cadf2f958accec93294bd32d4990c2c95956a7996a5921514a2d252b85a671f)))
(br 185
(br 133 (br 95 (k 4 5 0x932944ac845095ebd16ac7) (k 6 15 0x9ec0c97cad5313d52caf44e8eb39494869e4865e7f94929e8dc0d2b28e1447e0690e6ca9a9295a5e89dbc185a3c552947d1b81aa60c5b9676424869359242a4a5693)) (k 7 13 0xbf445154845f8d92752a30d5d37d3326b1f5e93b4764223ec363c4c8a91f9791d6c91f94a670746c9aa9283a428f8bb4c8bb5a89da87152edbe99bfc538a9dbc4a94467565294458617694a22c33d83592a9937dff03))
(br 190
(k 7 13 0x8fa3a90c0d2b256a1aa7070c31b253c768eb5ab29dc4c44d59a3ac6b3ab65252b8f8a2c7d6ba9a7659cbf5669f0b21694a3e90bfc51cdf47e26a7a1642d1f485fe27e7fa3ea29949d9fe8fd3e06485152428ac2d1d4d60e41d1f54e574b)
(br 195
(k 7 13 0x276a3aceab9bea7a3f032de8dac31341c63a0694a0e8da3e90aa6ff0c381a8aa98bd90c2c4551d4fd1f81a3616f8ed1d5927e8fcee2630cb754e0e332b0a8aa9d1d6f59d072b31f859294548513ab52ef3554dff69)
(br 200 (k 7 14 0xae94e8ea3694c553511b97a9a47d4d46d2fa9a6a4d65379132539be5aa3c485fe8da52a9e4c0669e9e8a65fb0c94a6b454ac5ea564be6aa4a422944e92a528b542cd55d25285a36bd485491088f8c34be7b3542c5ea6b29c693d3650bb88c2a54ada42aec54b54d63b69) (br 205 (br 180 (k 7 15 0x4ad5d0df4a96b35525212ba6f986bd20640d1f83859bfd038d9474bd3b89903858654d642a4e3481a56a986face9da54b322d3d9a91baea4222adf5754f30d7aa48849ea17711264eb0a40d218a9154296a2fd076166b1d) (k 6 11 0x18521495a43155143da164a50b4a89da547a2888b2cd3a42e9424c9d818c34ccdf2652a29cbb2756637cc324d7aa10952cca15ea5681a3459a06b5)) (br 210 (k 6 12 0x9da3b0323b535748ed2481a929dcfc8da0ea9a3b3527685acca9cac5ac849f895a42a4c2e8ea99895c55d9d95d1b6522af7724cab69c83a27474ecff54e6a4d4b54863b69) (br 215 (k 7 14 0x32d034acbd12b8a94a5650b4a52f4748a9472a42d2fa2ee53511342c936188b2992b999be5d8bb4c94ea127681ad447e0e8ea3623e958996b85a9246e7e7f88fc4c5abfc65a930b63985276ced64bf908a5c1c485866fc2c8fbfd1b5e89da8ea996b859537f91d28e1429e96c1a269edbc7f99c9ea4e0769) (br 220 (k 7 13 0xd950b0a2891d46a54652da9da52aea949eaba8ead45e6065e8ffaea5690c5485d1450cd4ae9859e98d5ec9dd75218a92f32a47e5f8d54e6aa28a2a2a9514a8da2aaeaf52133335524424f5454d6e225490abb152d4c2cd63b69) (br 225 (k 6 14 0x4d5296552b256b3e2440e2aba9155d6b222abad675a5d4bdc4b2a47d3b9aa938d1215772a576522bb9968c95e566a5d53dc4884a9a762f7133913d89a377112a5762aba8495a8bf6166b1d) (k 8 15 0x8ee1429d8e81dd43289a9ec5545061a4c9d3652a44d1b5291b476ea46e8a30d674ad5d4cca78a979525299aa844ae3e14e7642ca73fe06b511342d076251f9790bacaa611f95aa690ae2aca930ba392147d751bec4c5481ad5fe53d6b574b5abb719d95d35a5e915aee34ae8865238b792ba5ae6571634b0acf951474f6f2aeb2a5723e83cbc4ee2647e0683b0c90d4e6a17e9524315242b8a7f750654293a4acd4318929aad63b69))))))))))))
(br 95
(br 170 (k 6 11 0xc32ec61946499478a99e37d771312189ccc22c3fb0d3324cbb958932f64237c992d4c34ce9244c9363c2c519564d45ac8576ff) (br 180 (k 5 9 0x193499870b217073fc859ff43095235b3131565d9be2d4df8986ca3e67c4d86484bd31e174b) (br 185 (k 6 13 0x115186b58de99b64cf1332d516bb24eb19769998f0b0bd6c9125d861cad5331e16df47c47ccf61a2685c1caba66ff2668d8c74cc8b37d7619f13618bd27c49b1e174b) (br 190 (k 5 9 0x95235b25ea231341c364cf89976ff09330d7a2bd33526422731130d4947e5637d8f0b) (br 195 (k 6 12 0x1434fe6aac89ab64cf55ea62ee8e2f623132270717663bfc1bf112f4c33651f9598e90c2c54d470a25acd62644dbe28e0e486174b) (br 200 (k 5 10 0x47e56a4a4263c2cff18685c1c54a424f97b132365198617aff4d62685885a5461e76934b) (k 7 15 0x85a969513e3697b15514a50ab2ed5d45845c2cbb37895c2d1ba793261a342a4c70ff46e6a2ea546d235b224d1b28cfe295352a576a10cf458d631d35293212a57651ad44d41ac76264acc77fa0e484c78591342d33a5e9485828caf9595290a546d2945594a4b95ebd3c91346861a169528c8b27c8d1fc935090b28d6a485779b)))))))
(br 90 (br 175 (k 6 15 0x1594f62699ac297a9f3b4ad275242673b2154955e262930b909138e89fced574850b8aa22525574464f5512f52e42a494b5262695a671f11552e76ab92131d354ae3e88bfc42cab8f99f07) (br 180 (k 6 14 0x4f63eaba93132273b2a290a930b2430316189a1681c7447c5be8eb5a77038e9feacc548fa067f9bed8af242cbcc0e9eb091342c8ac0ca64d57142d2947e7a3fd039592ba48ff33d0b2760f4b) (br 185 (k 7 11 0x23e8a94e1ed765599f1312f95ae254642a4aa70b176ff27e475354e91128f1a4451d8a90b4d67b0320e44cff41e76ab93f31d075252b55d0a2754231d2b4fe3e54d352528fd1ca733ca7a3f0b3fe074b) (k 8 15 0x55d3b5d5339e89d456c295c4c264835862699a56ff11d2bd339598e90897cae930b2de95ac29e9212433d2a4614552e5853d454b0e6c8ae14b0a2a9edbca941c0c44cff1670b41e763fd0742d4241c4ee7a83c853f4ae3e13a9ac1d2ba491f4753514f4ad1651bfc8fa9f0b1154a4cab09354a67a83cec8aa16619354ea86074b276a6ac22169ac0caf47d3bacaa211d4ee0689a167fa7485d448ec5732255992a571c49136169241c859fea7a0f3b0a68387120ecf458d6b39424851d53a170314f41e069fa571f526978713b819158590b7f9155470ab09033fd0ba786f2ae5640ca12648fa527fa4e22b0385d3c7fa4e8fd844d606a4cac33e761670b4acab8f93b81c1e977d)))) (br 131 (k 3 4 0x2eb3337ca3) (br 111 (k 3 4 0x133a4c2cff) (br 133 (k 0 0 0x0) (k 5 15 0x4fd5f1bd1639b653328cbb55c28cbb8999695a5290bfd2f49c7fa571f1331b)))))))))))
(br 80
(br 108
(br 74 (br 95 (k 6 15 0x930ff89a3683a1e615455ac7b126b385a643d8fe4692652c8549d334126b5d53c371173322621a1627d663fd0b499bc8d91b0aeab898bfa4f3524e1e85b0c89a16df) (k 7 13 0x9929c22ca3a09be69887a655d10b412366f37d565489791b1343d1f40c9f53b1c63abc5589f2aca92bdbe9991644d0343d1f0bd4ecb11513aa998e55c4c4eac70b0de42ed69ac6e822871341d0b69840cf643a74c74a4930854ea528daa41333549c8d9584ccd57f49c8d32aae1ec3)) (k 8 15 0x29d8e4f93d958bb28e07150b2368c754a06651864c9d430c8d5f9566994e44d76658870c39ad8c61cfc618bf2357665a2c379866596f1b5482a626438f25f9bc1e61689d1c2c8da54bfc28d1d558c62acde3a90e28d8735638d332cb72fc2c9e53e15589adc5b90ea931c5b98e79186a30ba51aee068516e328598c4773a90a15661a068b13734e2681946b39a8b705d3a90b134f4429565ba1d5225e751958536a7422cdf11a4fa5ea76388b29c7f12f89a06858932adbec711342cf236916cb5995e41c89a7b0327d6e11b89acc4f455a5a3313e26c721e85c0d76a5))
(br 83
(br 137 (br 68 (k 6 13 0xd514a3a9aa4ea0440d741d4d5415022cd245d93d6c595505794e8ea428c72cca32ddab35085b55154d46536c9d6390a1d4851949d36d6e21576a904e90645b54adcd5151d552a88a5454f2bd) (br 158 (k 7 14 0x1aa4ca54815753522aa92666d932291aa5598e2a5fe4d0d44ca72115bc9e496ce569b8899d696faea6a2d52d5493f4e55d5e535265aa4112a249713c9322c8b54086dd04b5549692666a6508aa822d65a4baa539b09714d5fe53) (k 8 15 0x10f5492696b1cab33a276aad52f24cbfc9aadb3711555672c489d6351f42d1510c9754af210b445693c8b2c4a544ea2b3910b8a92a1caa425d155a552c4a735520d844eae2408409d49d2cc9aa069fa4e46c55522046aaa47210a6a96aa9282a8cd4922c8a962454ae3690d5113c9034fcdb9c8c737cb72ed32651a654a5a19d2da88a4c9d2f3fe162975512a32e94852d4bcb5443296662d46a893aa53b41414d3a3969164a921699ce62b2b))) (br 135 (k 7 14 0x2f8b72ad125287c548d527186698df34d567f93f2d4a1a6681a174f194619ff2ba594f196ea9517a6996e274a961a1c223a718f5f63d8611ac34990e31cbb7f8a95ba8c5d9462571525729618459772b31da630cbd0f24ab1e172f08ece589818296168a95f3995a7e4ca929a91305) (br 127 (k 6 12 0x14121e7a4ab06979b72b13f9b93d36cbd96c449e977050bd31cb5416065597685a67152664b5294dc872544cc1606a4a6b1f) (br 129 (k 7 15 0x8291a4f98747272a2cf533256889694e68e619375a5399dc544ad2ab390e5186dcde232925299c9c8aa224466e4a52bb39be27b154469e25adb4f49c93244c164f0b296ba9b682aeeb38e6234a34e88aced2b2ed0b59d8e51d5b45533b78bb54533ab8b7d1d339f8b491a51d04d394c749b8bf91a4ac2e964b67a264895260b1f) (k 6 13 0x12f52d0525e59c9eae32f2ce2d4d39e8ca954158e27ad327b414b48760c69a832f15e5dc165610f2f2e74b1a695a5505a494558ca52d5371274b16b2d41493a6fbd30a4dcb55492623e5b5527db70b)))))
(br 93
(br 84
(k 7 15 0x16d56ccb2344de167f87fa2d1b2be1f2f1866f97a17579574df13a8d8ee4091ac33a881d050f4de2a2aa6fa7b41574c322e6a27475225154d50a3fc9ea2ab730d6b130b3234891a4812dcca3a96a11b4117c6d22c3547b6c2dcdb30d6a46a8c429be3a96abf)
(br 156 (k 7 13 0x85b4637cb54ce2665cac37cc3554b589a3b535741c8852d53b4920a8ea2a8fa264551f6f90b37d1f3fd6a1fe8124d3ab3256264b530e0a264b55192d5567b03111a284eb0e0a4f55110344d1d40a756a52b6c4eaa28a8658989d545b6bd) (br 148 (k 6 13 0x52487a832b54cc70a508324aa2b587a82db2a622d1b3fca2a930b4743116b516d8c2862db2ed2c504df599166d96abf1be2cd6a46a8c40d356997e18a833d) (br 76 (br 66 (k 5 9 0x44d51112528ca828635f946c72040960a2e94703) (br 70 (k 4 6 0x9ed143fd6604d5436c141c4da65) (k 7 15 0x30a8b19c65248fe0684a2aa2405a5d1891f42c8124cf42047a2a87b204cb51041acc348ca7b2682050bb885daea6b695e67ab511356c495a67a6d15ea896918e4093631b6969624819e84f32818e648d8ce96da41ed664090f6dd456a75))) (br 68 (k 6 12 0x2946522a32a6a6d28282a74852066d97a36c933307a124ba3281a128aa2053a3690a36d135ea2c638499fe2aa956613b695457adf) (br 44 (k 5 7 0x16d0d4416f24d09b8d16d0d4ea4149b5108d268c33a84da88c449) (k 6 15 0x1350aa2e8da46c1413c6d6196a7526a40a2a27adb40cc75a8da3a91a42d4322a5d0eadb5eda46d8c740d5d5a8da4682d5454d5474cdb64ad358990a6660a9d13aae94a392262d60a295b7512fe9249)))))))
(br 68
(br 76 (k 5 10 0x59a6a4f9b6bf0ab37e265792b5f90e194752343d1b489a16169eb1cb7) (br 111 (k 6 13 0x2dc5f85fca569ae8cb17c83c28bf2cd69a490540a94639529d18e4552947d0541d665fb54456a22fed223ebadb49495663e144d2ea8599432d542694a3aaab153c93a45545194da35552bd) (br 69 (k 5 8 0x14ab3354cb2a436d133291336d4a6aaf4af0ca44d0a149aabf) (k 7 15 0xaf3547925c8531cbd2dcbf14a0cb54cd62a165299e8a916617410bd548da3c90a4b95f5d0a3428ea4694a578651d4a559859aa49d2049f6a9a611554c4d4b1fcdb5443294a790a4899b6972264b8dcd35e97f33))))
(br 73
(br 76 (k 5 9 0x3fd8e9528c1b58eab08f9fe956392e99accb727a0754f50785b1cd35f885b1d66a5) (br 111 (k 6 12 0x273130cb4de265fa0e93a1f330d39aa8ea59395267682c7c2fca9283495758e44c3aafd7a81c2c2f488cfcf29cc54a59462cd7f29) (br 55 (k 6 12 0x4a8ce6aa5ac32ac8990e6daf42944a97a6a94b29a087132d16a79291a443aa62ac717a52a5c859b622687974674b586113a09b682b0d665586daa5291e57a9d) (k 7 15 0xb72a53d36cab2cccb25ca32fc0ce9514ca36392e31daa4e94a658948f2c75990f4b4bf0ba5fb4c639e57a2f4b354a2c8181e61f295e9661e4b3639162f52e5f887a16bf699154cc8a9aa5952422cc787a4e6d8b0c3e07291338787e5f9e54617d4f27c4192a3cac69f8d529733519b6116d531d1f89c3c8fcb552c3))))
(br 78
(br 84
(k 7 14 0x8f25c9b2bcb32dc6d8db40d6e579662dcdb65ccc4755b51d1522b0b44c9fc0e8215d2f0af292766d96f331b70b47e1e42d4135485d14652165ac30bd32e168fa6e21c954be1e30cb72cccb89b7c8990e4d9b6135454732e9aa428cf410db8585e99a528fc3d2d6182e9bc674b48d20c81599968b)
(br 148
(k 7 15 0x25e6dc3d5f4dd41061cacdb4fe1e2551537da69b8c31bcbda0975454952056a30cdf2d66b690619166fa670f34f2a9b8db28c810e64ba2a955ad442d4d34dd2a36a921869536cd59a915354baa2abd11f6196a9e9bf35b49ad524d54d4d6b1a9ada462290b331e5e1dcc7439494d545505b6490752d44d4557a16d4dd7ab50d4655170a45465368b720443cc747ede34f0aa1b0c819bd2a79)
(br 164 (k 6 11 0x6aa0a295e4a5a5e82a261515a6d6b537d4f8595541682690b70a4b582a5e8985b5020ead4df53e16a0924a89aa555a550d453567236c9333) (br 156 (k 8 15 0x23e9ea16c31038aa8e8f8af85b7c819b7330952053336d566595512a2ec557a8b082a562a8f84ac551fc28db40ee20e8aa8f30b4751f355854557ab5085415150a2169a57961905454829a5796f955356660a34a9a4bea8696dc42d4151d074d52f56a190d5414d21666ddbd433552db88622545509b05514da42d1d47d2f0d4550f355354aac55455e8a4459865bd434b6e2c288fa16c34cc95a7e63a0643ee2df156659668b4a8a1a54656154535425afeb48ee9bc557a3922a1666ddbd43355023575a22cc323e95ad70a18e8196f150a4da49) (br 36 (k 3 4 0x6d1666d8da79) (br 196 (k 4 7 0x8ea8e7fccd3d09ecad5316a45b6e1622e3f69) (br 204 (k 5 7 0x10f47c95c549a97a3ca562f55316adb85859c4e3f69) (br 180 (br 28 (k 5 9 0x42d1f879a696b0c5b97a59b7c8aa6b410c736d566592f36d7a8b) (k 7 15 0x52c6fcbd132825a95e5e96622ea6186458a64daf4c72ccaf32db70b1414b4d33d0de34d4b43e565983b9165e88445874159ac5443d2d6190ba098522b355a9534fc3b903352f4b36f86416e6f2d52a408df36916a9a7e455666d822cdfaa9aaa2c2d155e86196a8fa54db554a0cf66a29)) (k 5 12 0x95614a0a3aa9a8e7f90f031dcc736c45547619156fa666d23e3fe2abd)))))))))
(br 133 (br 43 (k 6 14 0x954f622254791edfe4094a6dad4354856598e6f15e63a2c5fb7c5fa646184f91e419e4591a45994a3da64a8ad3495a90a2fcc71026db0c41ad55231cb52655e20dbe75) (br 38 (k 5 9 0xbd08f619aab52145a8de4cb1c5eb7caf0991ecd55a95e34d66658b531c63b7d7a7f) (br 33 (k 6 14 0x102529b6b51966f15e63a2c699164d97e63996df16a991325e9862d2a98ef6d55440ae2654f56a0d22c832b5154794b90a1aa40b0c899b641ad552578c31eccb20dbe75) (br 28 (k 5 9 0x5f93e579528b17a5fb7c429bc991865f98e31ca62ccc321532282cb31c99579be75) (br 23 (k 6 11 0x11f46c82d2569264194a5355166545ea92291dd6a379bf2917ea5a0b1517e56c5359895356da2f9973d1325e9522a586428c32652e36cb692d546ab491554dcdc4c8c63d986715a9be2d4cb37d5e75) (k 7 15 0x491a4828d534893495a49917e549662956a6a9973d05f8f36d4f56a328da4685e9e449528b522ca94a9ab290b522cdf638c72a5299594b4f50581c542ccdb4c97a6186723c7b14a40a64591a4b6a7b29169b6aab495a8b52fd0a0d2524654f4b294ad52e0d52ea8e6d902c31866397e6f2269ba9241ad552132c70e241ad55e25ac31ec8332dbe75)))))) (k 7 15 0x166414bf4d9132fd3d69ad46598e5f95e54a2c7fa3a9dccc5f96e99081a56b320d6ea390edf1372f56a2dcbf30cb516abd3c8c32c87fccc4d966b50a2c0e8244e965fa1ec35489aa0651e748ddb4650a331d8695948252d328d6a2ccb5379beb712b3c9529c89528e533b0b72d48b819a66fa662a4df95a4e8f8a94e6274718e519962d4df5b9035e86aad5414ce7e2a5299abfcff15))))))))
(br 56
(br 108
(br 76 (k 6 15 0x3fd032aa751946d21618e5993f0b41d133fd1b18e3f9464fd2d7e2167fafe6e31d2b40cbeacda630cd309b2258e9aaaccf2fcaf87a542ad0f9a8da9d) (br 96 (k 6 13 0x2549d29c4f92e2669527d66518bd28d3a53b4c11ec33fd2a97a3a20693af53a4697657c3c43ceaa2cb416657a548945a66bf) (br 74 (k 7 11 0x2ac44eaad30d36195657c3c44cff42d5624ccf1d4af878b3699946992e9b8af879e461a264ccff44eaab48859be8daae962bd1a37ca72366e2168da6661aac9b2aa328f29d2be1e25e6f1564d9668b126559364fb0da6bd) (br 70 (k 5 12 0x5544d0d4754dd2d4f8850c24989a8b30d561e53a5790f4b54ebd) (br 78 (k 5 12 0x979450a25f555e5b532903baa8a3aaf4148ea42d246d11337d564be1f35) (br 58 (k 0 0 0x0) (k 6 15 0x2ad4f2bc8f26c95a06a7aa994352aa1446b1517e8acd430c25e392eca28a8471bd594bc86438da8b2169326d5621c8da1683afd3e43d4e85)))))))
(br 96
(br 148
(k 7 13 0x16d194950a75270a4d4ca1ff5742c874ad2c5045329c4dad6168e89545485ad5fe8fcdc5e95eab945454bb52e5625e7e22a5aa55c1089baa2abd1b45a98785818b6b6ab5046dd452952941a56a4ae1545a48c32d45addcd59ac3c11ab328ca74a8952046d2348a254aa32824a74a75a9414ccb529d4aa2b4c43cee42d0f5252616b0b43d0757a3ebf)
(br 164
(br 44 (k 5 8 0x16d2544b535356825b53314b1f29d6a750755a8521ede42d4ea4d) (k 7 15 0x5a818a6ab5204a5249d418e9a9b6a5c698433c81a9e34c2d335a9134bc16b6d351a68230a745a91b7904cd6a96d5535514aab54a50d42d4d36d4eaf24a8a43a93a0f52e419aa5f9a6968d5514a29851a89))
(br 180 (k 6 11 0x1215753516a0ea6a9d13ad52f4ae89a8d13a8112a9097a354bb33d16ae85ec2e8225c6ac152d34d4e8919ea3a1622ca78fd644aaba3697a25b0b12acf3089a11a952f51279) (br 68 (br 204 (k 5 8 0x2f4af32c3c7921e8d09d2ecde2751653b4c4a91abf) (k 7 15 0x12a228ca87a6ebd21f9d4b44ba0a46a5a9d11687afac68ea6a8d24e91a268d35ede4828ea409aa2693a468d24d4d35ea5bc91aa82a6a0ea1ec2d4729f1f4cef3b911aae8da3a99d4aa2a43d2d5e9aa234908db05506f3a9)) (br 52 (k 0 0 0x0) (br 78 (k 0 0 0x0) (br 188 (k 6 15 0xb55b515135850f45fa54528ca4552a368b543d7a4684a1748d2f46d269e42f48d8a84a2912a0a72942a12a542d0f43d94a451945d1b44d3c97a39) (k 5 10 0x17d194391240f2955548d0e57a18c542346d2f4f24d2365ea2a1a89a2dab54544d4092a75))))))))
(br 106
(br 148 (k 5 12 0x2696d194eab5224164922ab624d4c2368eeb493ea52829d0af29d16368bf3092e21e291453a95) (br 68 (k 6 11 0x5ecb48797a254b313abd8590b1765fa0b1341e8e274a58a99f690bc8e6ab2357a51d1f6392b44cbf2cdbe2355d2943291a96af576611024f86b4153a49) (br 138 (k 4 4 0x2d48d26e87af44694b59) (br 44 (k 4 6 0x149254234b5414c24164379) (k 7 15 0x2d6429d0c417a9d1361622690a75762559f690b53a93a4692b790315246b2049521fa1cc882e84d0e664246d0fb4826ed4aa10f1363e49a5ba13090f16a9ba0b2110f5d99e52617690bb8f93743d1f5050549986f209f690b589e649a8da611045993e6b0774ec692bd6a0ee57d54524ad4f96a6f2121661a8f054ea6425aa0b3282a7521a48525216561667a76d2528c249)))))
(br 94
(br 148
(br 60 (k 6 10 0x224a7194b6b5232887b7ca7c2a8aa50ca5511a5293b1517e4553a2eb5769a54a0a6e5f89d234a627515ab90eb5) (k 7 15 0x12ab516a652eaa2d0439061aac834e8c33685daacaf2547a2941ea26829b91a254556997e174bf2542fdb53289d4aada295ada42fcd332865a091a294528a5b683a1aad432ada9d2346996a43d3734cb54ea5452234b20ca9b9a69d0f4726112f8792a1766f895bec3cca195a6194312957e09534d123da091a2544a964bf12a5fda56b99))
(br 44
(k 6 8 0x63a36076f229cbbda9841e56a40a6a4d12ac282d3087f24ca73c8d25f485a3ab59cc54188aa234c275)
(br 52 (k 7 13 0x16a46a744d0e44cd5daa89d5e6eb210b52ed364f94e4a86d9ff0b1ff1f2167fd1d074e8720aa9d234752684eac6b550481a3b5529f3713b0f2422752ad38ada430ab52348512a34e43554e82ea748d2684a89ab51443d235558ace44d5151d6d217f694292d34e425a52d34d212353a89) (br 156 (k 7 14 0x145294851b43d1a6a2994254852668aa75a7554dc0ca9d4a95e5394abec3c8a94abf14b2d0ab2cd334a94e52a8a2556d23f850fe4994e4ee6755514c229caaa6e55a5485994aaad4a50b537e16b3e15454e853ad4aab2a9d5149a1fcdf2664ddbe9d0511753ab091d3fad495a9e2a7928a276aa25435115454b41e4db2553b551c82752aaa9e62a29) (br 164 (k 6 14 0x6fa9e12a22aaa3add6830b216a725b4729e295456f88d53c7c4a90aa2ccc34cbf234850f52a9a8ea1904a90aa2a6a3d0c93a36e644e90a3a94b21) (br 172 (k 7 14 0x8fa66ae9bca737c851b421c532eeaa1e8bb4ccca014a74cb552551a9698412b418a94ea38df8fda4be97e96c848889d9fe87a75a15e48940e3e5d5552d430d41aab2a9d998b526971585572745f89f5dd2fb88ff4bca643d5453d6a4d25f858a9e496ad20683d4b4324dd2d43d3a368932aa57a1497a74a72948fe1427da65fa1e97c54f239) (br 68 (br 204 (k 6 9 0x5f4a7504bea8269a1e79235212066d8bf34d16ae8872ed0b14e8234d1d5052d43c21e1652966bf6f8ab43d4f69) (br 212 (k 6 13 0x1ec550b47c5a54119686c2926ab2341b485b4b4c6f8c25a50a36afc5fcb42555521e162bc9d8a84d195558f9e42fc32b4ed321) (k 7 15 0x156650f42761e79234454f2446fa46a82d311f454f246a82bf30a8aa6a1e50a3a8644690f3cec46551569c846f883a0629d0434d2a3aa2c5fb7e2a5048ab7ede4552740e8e2ed1d11da09063aa5a2549d878af5fb7ca2aeaaaa2a4a8ea8b85887a2c968d35fa1edf8f84a9769790f0f4b54f69085194752543cb7c2990f4125aa710a1a8ea4a8645290a4aa3a61556165d85fda63e51667b9))) (k 8 14 0x30acaaaa5c4531b53adac2c8d8aaced1d43d3b1f0c337ca74e8e45aa8a2a9343f9262bd4e36d214ec5413e7f3083322d0f498a5234c28ceb52bd4e1a6950762a14eb52691d1fe8ec5487c7c2fd1d3b79090a1e9d136162763e2d47f2dac2a8a87a4c87a9c29d6a499348fa76f3b904294a4aa75798585a90a650e5558f8bca8eb5269411a6d093a9516a4e9347fa3b558aea40d63fa5445caa8a5294e28b3347c8fda53a16a4693b8514e4e872955562a0fe53ad455195555149b99))))))))
(br 78
(br 90 (k 8 15 0x2eac29be31342bea3a954d4a7c84c287726e429a95540867a2b57237a55c469c2d2b6923a3aa422933523e95b4de4ccad209a61414a520a8e877308c447d1d18e669234cc31870b4cc93a969bb3c4191ebb9091f29e95d6c89a3f4712b818d2bb9a8aaab3032bc6982a128ba770ef8515f6d40a644dcbed548f95f95475059085d1550220a7726c559864f9a53da542a8251552a096da8134ce49a902b48951a54a9029ae656934ca44088dcbc67a168fc4cada8edb09b054ce92308474a54d62749292525029aa2adbcc8db414234ef13ac81d20535948535156551d89a5e676b282a067249030eb2bcc0d5359a5630d3e6d90b6385295641d9e61acca58de6183e9f36c4ee16c79084c8f62894b210e8c318655944abae22d9ed2a79) (k 6 12 0x216d31ecdb20a8aa521bf1f4b50b40da6b30a7264df63aac858a763abc51a066d8d3598654b642bb2064f90559b3c1029ab6a90a9c611a92d2e2a4902df29d41b687937f0acb))
(br 76
(k 7 14 0x7f29ccf2ec22281c2d1f6396667976610ca96a0a2a9d45d99e30c636fa329035a76acf166639b6bb0cb0b3090b06581a22268d2bb0ee8188fd2d3743c9acfbc820640c7dfe619b6a3aec0b290902ff30d77331217fa6e47b3cb689a828ca36c8dcbdb12069da928ea5b214176a20ac70cb1b10229ec461c6c2ceab52d23a8c289)
(br 74
(k 7 13 0x10b454f22ccbf30d0430ccc578fe3a8af0945544b7c1a687a52859e58e4b8fe1fd665799ea7062475055f4ab9448d3c869a9c57206aea7e90b3cd207c8703e29eae0316da06cf1a633a9cd3991036794e85da440d9e8a94e0f881b3d15234a7ab9e652234450cf29eaed290e2fa469e623295244688b39107818b642964c2b5)
(br 70
(k 7 13 0x2ca9c2527928c8a891943525214f292c8d2125294143b99e83964c6ad22ca521b6cf3c8c433f3219e79948ea452685d8a2679373a408b48c349564222698ace4b88c279aa8b888aaace4348f36917667ca46ab5)
(br 68
(k 5 11 0x36ca7579a62fcfe195764925b21214968ca82984639154a434d0f2fe53850a72ff0b7922a4279)
(br 66 (k 6 15 0x185155e5694e42166147d8e792dac2903485858a89a082db555248627513e2958e61486924d467a96f2136d227e2eccf294b31508a10985799c88126cab27ccf20d792aabc9d4d233ca731cf2b5) (br 64 (br 38 (k 0 0 0x0) (k 6 15 0x33b39665110c4a55a45d1761052b14d4e3b9a45505d924c28d418a6e21d3724ad36d5aca42eccf0691dd11439b6ccca56a650e46d0aa226aa9256a8287236a94ad5050d4b275)) (br 58 (k 7 12 0xd505292b492412e61a08a3291945526a0c6daaa8af584b6aba9ae348dc5447d8e46c922b96d9b8cf2bd1f4924266449ac934b22365f515415ff2157432aab350bb29d8e8dd24d2137cc8c2b493718453926936d19652b5) (br 54 (k 4 6 0x22a5db7d29114949334a4ca61) (br 82 (br 138 (k 5 8 0x2823cd74b54d490892cc8b59cad2576536d0f2126429aa5265) (k 8 15 0xb5a4a6a5048a490d4b6862229942914e67a8a30b595148aae8655b642da95db49e447cbb638678f36d8d9643c9450f2bec855d16b4916b390b229b6882db4720933cdc431caf4ccbf33cb53cc85353283b7908a2d4094311268198682b496b5db68b516a591a8a709252f1a077521b68325c8f2cad4b6a8a53cb588b739102b7d1033c873691470a5d4550b21543524ad443e645a9441256a31a485a873856766a4d4cb29)) (k 6 8 0x11ecf29c666f2ac9142ca42510d628cab23d9e5fc542e88a612daa086255c9a07c5194c87c28c311ecf1ac33a9ebb29)))))))))))))))
(br 50
(br 74
(br 90
(br 76 (k 5 12 0x8195e5fc6d1f43d1dc6903214dab0a9b936f22074b50490915359eaa2cf) (br 84 (k 5 12 0x8594b5550f25e06116b76d879598854a586cf1842365d37d8622c5f36cc35b9fc5b966a7) (k 7 15 0x17d4743396ebd23c29eae29d0e9ea0423d1d30944aa8210429d4a69a40ad218c7b114813728aca63a07d7127494a06fa14e4edc49493b575e9e41169a8aafa8e8614f4424753a5ece430a7a4f50b9487f1862a455514a53d5382ed6529679642e88aa168fa7a7b03dc0cc3b7876cd87b21ca2b704317c76a1969949753a274ae4287b1748526689adcd3538beb6d2123b69103b4a425d2159e69)))
(br 105
(k 7 13 0x216b330cbf2bca710b2649f538a742c4fc0ca987e2e8f6d9598b337c9f578895b8af5fa949d2664c89a188a70f44f55c732d89930ca78186123459a64bf4ccc327481a9db23bb04a7a5285844a2ef247c87d8836517912355522837c7cd942cc23642524b54cd2608a230a749f6188ed54a55d6661e4591a4892aaa2ccdbebd)
(br 130
(k 6 11 0x2bc9707b3c90b15ea74cb1cb733c458de42ccf6195f2bd4e29ed223e6f22c57a9d120e66195ea713d57c2d32c10612fc9f132ab1a58e4b98212185956991a55ed514e9d)
(br 95 (br 97 (k 5 13 0x364691dd110fe850fcb71b285a64df25c932f4d5) (br 111 (k 5 11 0x6caac972957a549434ce5663c2c8facc49a1713) (br 76 (k 5 12 0x3044dabc89045c4cff46d3355a1646d5e2570b59b64429b2cf1b22bd4a93) (k 6 15 0x1b25e92657d046c97a6d88792e6ac451f24cbd3648530ccc42d0f556224b8ee3490a6395e498215563a91aa96c8b710aaf5e9aa8b)))) (br 135 (br 109 (k 6 10 0x4cd412949910344c835493ab716e4c89952897adc9957b0445932a7b1c2e9324456ec30bab0a9aa74af9489d2be16bd) (k 8 15 0x304b712f9daa44ee7f4b252bd22ac759c26ad94558649a3f2b16e95ccc579565b98e274d961933152c367c6c0a96c93f49d5f8fcd58613a30a36accd48d504ab5e8265b25eaad1f63861b6533958b72f46c9fe8fa9ac749c4c618e61872f95c2c29cc726d7a4e95226c8f274c729c7b20d823055e504694747b24c835b8a930494a8a4eabd9e3051d4cc990df3053aa2a52a903955c874e936bd1826fadd8703)) (br 155 (k 6 14 0x42c6d86c9aab330d040f294b04d9294a93090a6a99f3329cdf04cb1cd54cccf2de267f8bd29d33859beab) (k 7 15 0x4c94e6fb1c85b0c6fadc16e6154d27356fa565293672246af424d0b548935999e619aa42d5e4a50b5e8bac4cdf42d156cd046a89929cdf639666796e61885a2ac72ccb730cbd1bed5a0dcc859b683ad61270b2ddbe19e5bc4c6397b0737d0ba0da42f4b78998e6da16839be17a6ac4cdf42cffa0d7c548c337d7a42d156c867a67134551d37d0b3fe8355)))))))
(br 94 (br 83 (k 5 7 0x3c9b697079899b67fa16ab0ff81a1643a5e236270f) (br 111 (k 5 14 0x11320c2fc4d85a9693a0e7fa5e35627534fc978adaacd3a597e89caca5a27032ab21) (br 167 (k 6 14 0x10b69a825fa1e6da2c69a1e5f9b66f4cc3651637a67b51a66da8287e8c54d21998ff43cdf3728a6aa6b5b1b64395b4dda64d) (br 153 (k 5 15 0x5f841d85034dc9fbfd53c48c1177726cab3550c285176298cea510f2adb65fd14d5) (k 6 15 0x89aec5351c6aca4a290aaac2c216833c8d66d97e2066da0f2247cd92a59956529b68dbad87934c9a51d0b89881ca4aac2e82282879a7131ac41a26bf4870e2fcd328a9a97e6ad06f28b))))) (br 96 (k 6 15 0x14f29d41556062d8d26ccd469a5a15382c0ef299c8443cd94ca666d2a4a086d4ca34750a74ce3e88a5a4b50f268d2d5) (k 8 14 0xb31b436c358c26f916ab5b93e1b6bb2cc53b1cbf468ea15681adcc72ed2d13e5b9bebf42aa421d8e42881a14da3a91a9915e5f99944c57afd052c89f20657a9f535066a0fcaf4089aabd1f26a54a4c8788182c0f3a41429d4fc4e15595a42edbea7a67210be4189361626a9968791843c8c2594d481116a988859a07850c789a069b906a0a1f3515646906a96ca942ad8e539021bf1f4b44d5993e2ed4a2569aaecc708b37d5641add52d5))))
(br 44
(br 74
(br 130
(k 6 12 0xdb5249953b1ca333cbf2dc5646121789a7959a08a32dd8653d5f4f52b26d1d538a714eff1cc814483797f1f16669a9d32c10cf42d3d8193d9d8afd64698f93254692b51665b90b60946d5)
(br 90 (br 83 (k 5 8 0x2166dd3c63ac27fa532b0ff47ec2409a694cf46d9a69b) (br 103 (k 6 15 0x252a5d3c22a93d85b52052981a3e57cf41cc8f8190a579032151f52551a5c1d5f11b83c3d3710abf) (k 6 11 0x1842feb23fe7254c548fa6751296a0cf4abb4a2fe3e9eca40bc9b41db5456e25f48130a52a894b277411867b0b))) (br 105 (k 6 12 0xa715e40a24931268fa16206665f479505be61af42cca76391e7f86f4ccc35eb64991864c94e28e8aa7ac722aff1cc8fa0853d042a21ea2b649914849b1c36bfc5e9cc8f204f2c1) (br 135 (br 60 (k 5 11 0xcf4bcc336c23552aca72638a72bd7a529b37115e23c8d47d5252d5c37d526c94a6d) (br 70 (k 5 12 0x505525191607d4ec733cbf30c9918e5f95ed515ebd) (k 7 15 0x6cc9c5387c471842bdb3951fe399aacf28c2a582539865e88922d3b1ad07578af418f48e9aa106a53050720ecfa0854204734da0e418a4529aa31cff1ccd524e30b2a0128e8235460a0f410a89b4ad071496c0a363a9682505735850714a5c2f4d9a0afc33c972fcc737c41a3663b0d526a97a51))) (k 7 14 0x209124dd043990233dff332167fa9cdf11699a962bd7a5494a22d332f4a9296e6d2845a96c12f4a51525e94a4c91f6a8f424cf29499e6c8542f4f229be88b2651a2666f986a92f4d5288a4c2cff1b68da1733264df9b91336ccf4a51547441db31b1266cbfc578d2429b22a4c1296925ec2e82bf)))))
(br 96 (k 4 7 0x8a9e4d34d434c6a228f52d12d5fa0ad5) (br 76 (k 4 7 0x2da5453d43e5aa088528e0aa5) (br 94 (k 7 14 0x3d07a22944309e4366822141e90a9ad052e5f4854d5a65f8852a4d9288a7674d546a5a35282538451452d21f41574df29e8a4b4a70af2a54a5dd04350df29e5a28a8275ba9ab6d0bf54852b7cf2176859691a43c8d14b2d53e14288f21e48a1a845468ea9a9aa4d) (br 106 (k 3 5 0x834b463a1e8d2fd05) (br 70 (k 5 8 0x54a9c578f26f1521b65a82cf429d4a2a46a2aa2a82e144d) (br 54 (k 0 0 0x0) (k 7 15 0x6fafc2ecaf698bb2bc526da1aa7ad3a0836e1f41418835448524242b4ca236ca933cff0a643b1c2222dace528d9fe578cb4dcaf2ae9ea9d8e90b4cf2176d321e831e65a2273353c8311edf5f8bf1b640aee0aa5))))))))
(br 38
(br 74
(br 130
(k 7 14 0x5594e579a45995e51a648913a5399e8198e6a4518ce69222bca34f2288793096f1468d0a3679a48599c42d9f4319e8a882bea862914467a16619c83ba757dac8cf47e924cad463a6e7fa8a30c8acad3d41d413a94522829c3eff1cc41a74d5448a740819c454e8e6892056950cd5148acd3d6912b37a97410892bd1d3c89e9e6b269a9cc31c8af2d45995e5ac7c9e93626cde69a9d32c1)
(br 105
(k 7 14 0x1a4790895594e5790b59a6426481132ff5990b47d0f13e3198713538795bb04a192628844c551f4a539364930d9a19261e489288e77e37cc3226d94cd29ab8999be8924c39012a74671ce82469a41ea050e3fd690e4338ba1c98230b65494e6e2bd04ecf44ed5ca73c85b8ba41cf651a74a734932b5)
(br 90
(br 76 (k 5 10 0x11b3fc8fc6af22971b23e9e6d67a9bb3cdaaa26d67b0b) (br 96 (k 4 9 0x22a8599e26d4e5e9e43110549) (k 7 15 0x23ea5dc44d8eeb8aaf592aadacf44451a5c50b5eda487a6e2dd5726fa54f4f21e43d28ca5491b6b4abe9b8a9a5e9dab8c74dd4bd2a16b88aaa767b39085ce42f67294a934b2735f29369252185714d692b4d049cb12b4d55374e8c72be7b17d4e4f45b9470327c7fa6f21679a45ba3e469868592923d551575591e7fa3694c1c774f5376793d4acc726d4ea9)))
(br 155 (br 167 (k 3 4 0x2dd1b42cdb) (k 7 15 0xcb1ec9316e9b16905752267a937c15aa85baa4d92f682ab1366a4d5227550545e9b341559041526a87a2bd7aab4496c5106d4d89b5597a790c1878ab999326fa0c4d9568d2d2288f244cdb3fcdf558d546dcc2ad4e2adbf85)) (br 135 (br 106 (k 5 9 0x141236524be168fcac8323ea8a533523e33d573f) (br 96 (k 6 14 0x23a7fa5f552926c93244d04a2b2abca1622a85b6cc7b893f40f7e4a52f5343e3feae614da791b69fa2aaa8f4aaa822dcc31ec813c87a5b17a6388f264c781a0ca7a82999864c97a4d9468d) (k 7 15 0x61aac2ad3f40cf244a74cf32caf0de6f885a64a76395e02f97485379069d1b2ab31c85c6c51ca586085458399994e4cabc81a7e3c91ac36786f4a54546c898ec8f3fc4ae821dcd28ea5eab23e835baa4073290a269196478f6790df55a253a0e4875c58e0c244aadb20d228a753602a9d22c4e916792341cb1cdf538819269d5b8b719c8f29d5ebd))) (br 170 (k 5 10 0x13349d1f36cdf42cff0796faf493a2aa29be85b6485a2a8e935899ff41) (k 7 15 0x196639be61944bd3644a5156557d4755237d7a791526c97a8d07fa26b742cb328a4d8de9ab2cdf2166fb0d522dd3241d0b2bcdf5e9294751b28caf37dab412166f8df5760e4a51d4548ac6c8a93aa32bcd92f4df42e836924e8f9b67f9be95a0e44d294551d4cca32bcd937d0b3fe835f)))))))
(br 130 (k 4 8 0x5d96f4927d3f10290881484de419aa3a91ac1) (br 105 (k 5 9 0x4d41bd1ac126a991b450451136578962a5046a24d21aaa6abd18e4c97685) (br 85 (br 76 (k 3 4 0x2346d2149691ad5) (br 94 (k 5 8 0x14137c46a82455145495e5654522d5453cd48da1620f412350e184456829991aa9898dad5) (k 6 15 0x4d432cc78aa6a4b51614565cccb72ec4756e5da2cc74289597663c55352146a0f231a15bea91b45510b6f89faa49f2cd499994e10a7322ca326abb37c54c3e82d50659664531d52539aa8d))) (br 135 (br 60 (k 5 9 0x2a4a2b0a1288f216a78a92657af42f62a9d0b75498e85) (k 6 15 0x10b44d2f36c251526c8a2455ec545786a229333507a969b45507ab4a82289d431e2697865cd52d41b542a4a731e265193285022a74a0a9ec18a8aa2a4bd104ea2ecc74fcbd6a9328d)) (k 5 11 0xa74cc7354d45505524c9d45510b6553353d4154b32d5))))))
(br 32
(br 74
(br 90
(br 76 (k 5 7 0x296cf0a32acbeb6d9e61141678c33d0cf9e8c30b) (br 84 (k 5 9 0x174511e48d1a50b23e3b9031dd9e859846791e3998ea71031dd9e8fa163094f3d) (br 164 (k 4 7 0x16e33c7c6da064eaa2cf0df4ec2ca7) (br 156 (k 6 10 0x584ff11f1527a255444550231d619ea9c166cf8aa7a570db2cd03679845b9866393d4091a7f1860a2b70e66728cd29d) (br 172 (k 4 7 0x8890a5ec545398f3d1843391e5b97a9d) (k 8 15 0x10b2a69f93d81b3c50cba3396e51a745e4a70b36795c46ad27f8aa7a2343488acf42c7f308bc99c352dca323d3a79169174c18a81a59e9eda50b30842cd3693053a5e4ffa90a78a83cc543ca9cc1bc8b4c54fe11f42cd3693053b9913a455514f4174d26fa76d2858b4c550b274fe2067fdbc6753e2440d9e0913d5384a3f8c24e864218a240d9e4553d11a7f1846551db4a74f233c9eaae81af25e9e7521741519e3093ad88ce5f9e71229))))))
(br 130
(br 96 (k 5 9 0x63ad34f1146125e85a3aa730c5e47fe363e9eaa20c616991fe29ce66a93a89) (k 6 15 0x15e69042c2cab57a6489037e3ea3a16c733cb73c8a20f65b9a67937d02a4830902184eac72fcb74c8af20512a51129d))
(br 105
(br 94 (k 6 11 0x2664593a8eca4949131f1121847243c5430c2c235124752955cf29311622879a0a660ceab2ccc2184c161b641e53a14872aca9371) (k 7 15 0x29c89a0685acc0a6523c8a214e790e5024c8994983f8f63cb1c3daac814482a679224871ec6d63a6aab2bc55acdb2a5156999965395e599129d0449336914afa1e849b1c529665bbfc8f1ccf22251ac1))
(br 95 (k 7 12 0x1bc8b18254c544cd1b44d131f30c4592e598d5578af2958221d530b0b63b90a3555e7f15e518a32bdaa22c996097a930aa90b491dc5bc7d526a90b60b3c1bec74583d0a5411e5563f90b2cd1b5791346d0707d464bc6192bc6d05552faaa8f5522247b0f2b325c9b2bd7a2ccd2a8d82d9) (br 135 (br 96 (k 6 13 0x23c4727407c872b98e7f9aa3d06391e6fb496c1e8ea1508fb4a5c6c92f5528a18e47c0c54cfd2bdf979456e2ab8c3369e433d15549124c9362655e5e94a8d) (br 94 (k 6 12 0x276e2ab9e43c91a610c2390794e94ea8a3f6907fa6a9d2bcc78aa3f592af49055a751fb4885a66a8a7692691aa0c230ed2292ae794e8d557ca43a85d214c213aaa8a4d230d5711e428e4f2d9) (br 91 (k 5 10 0xa31ecdf12946d712b8797f91e266cf55aa455a74d5) (br 97 (k 5 7 0x3c9069d05d4e98e4ccd98d9150d4a34d652a9041a7552d5) (k 6 15 0x21695a4d1b36d1340d4ac728c9d21620e8e986666f88a9b34137c9929d8ea912942d8ed505eb38ab6593a6aabc59c9357a6a1524c93aaf6da06cf))))) (br 155 (k 6 11 0x40c5e95e67d045798267ccc69555504720faae6aa9cdf1fe2f6162830b36cffb9b76c28db4d4a7b09beab156679aa5e933609328d) (k 8 15 0x93126a52649d36430cd92f4f37d10b474f3911be512349998e5e93a36499cfc8f166cf89859b3d2923695a529999ed97f9be4a489a744ecf5470e6429165195ecf8384694ac72ccc333cbd8590742e3b4121649c67c4d292171b4768213b1b29db642d116f885a7b412826f574df30c9983da4899b66f93d85a0e16e6197aa99ab134a45997a6199f0b476835f1324490b548891e5695657a6c89ea6667c4cdf3fd0b4768355)))))))
(br 158
(k 6 13 0x46c6923636b64548da90cb43654a9a9aa3565b4101e48b5d4d5212054a25aa54c982368a546b4c2052d529ab05)
(br 170
(br 106 (k 5 7 0x5255d4d4810bf44d5930982bd09d0ef3f4b55642d2ea9) (k 7 15 0x4152d2342aa6ad926aa90bb156b731c44d565bafd524ca147513aa89b2446922425fc2cd3243030ab34c9643cbf34f07132b2a4a26538a2391a681d5c274a9898d62ae42bb4290f15228ab245234d32fe2a1be2acde6da0d5b524379bf1310aa71a8a7c7e6a14e579370f50459cb48d2fceabd))
(br 194 (br 26 (k 5 8 0x2f51d11a514a996a0aa70bd474c12a51b5d06ccb57a6a9523ca0adf) (br 70 (k 2 2 0x29c99) (br 130 (k 3 6 0x2929a902a51b4d5) (br 40 (k 5 10 0x12f42dbea51156f85a0e8ba22af4d510a228aa34d2d2170f52a2c9d) (br 106 (k 0 0 0x0) (k 6 15 0x3794e850b437c875287429d0aa94840e9154517b151546d3049d11353ca75e93a4c885a3e6cb7d4f29d4a2a8bd304992968b2d)))))) (k 7 14 0x4ca94851b41d4455e94a549322a47b41282511534ad5da09e434cbf07a408f26f2ba40a654a29499304ea36836d1515484a29e50b6915290cb41b7494d479528ea429ab0526a22a426d9024ccdf156a707a30d046fa82514b57a2f51a31ca08a296af5b26a8a7184df4753a15e5b9bca7608a5214d514a3d0a5a08f21e9aa6111a451aadf0f246a9d5235)))))
(br 26
(br 74
(br 90
(br 78 (k 5 7 0xbd23a811145514440d0223e33ca5592288195f574f4a279) (br 83 (k 5 9 0x3048a8c2d0a529e8bc1ecc72dcd3348f260a6ca9) (k 6 15 0xb89e4b8a7a289a4a90db40e2aaca7aa890394929546924553d4a552cf05ec549733cc24685d2fd82228aa2889ed6410a3b293ca9231e720f246c544396f3d4a5527f)))
(br 83
(k 6 13 0x12e8909744b0430e1ed91123911294a0469044b061e4e9e48d09d21512408d236cb73caac225493658211ec711eaf304b752b4c2dcab3c936449aa2228915f5960c144b91aa9)
(br 111 (k 6 12 0x7f30ad2bd414a50855596e5785552941114514e9aa891e45e9a4559338797ea9156579865e97ed9) (br 97 (k 6 15 0x46d0709a8d92e9266dc1c5590a608ab2ea6c55cad520308a6526ca757a3554620d6f0f252288f26c8d2d31526aafd05) (br 153 (k 7 11 0x36a24514e45f96e5593a791a481b645293e519521e56e4a4a9364a35f8a93649d3544fd526db3c51adc225294eaf5560d26c872bd2dcc12fda6610810a8521465790a891a4a9288a52a439902c13c91a45) (br 174 (k 6 12 0x2fd0f2dc3c8a52dd822157a349aa2166caacd333cbf1a6b70a5454892dda63657ec10d26cae2bd354c341) (br 181 (k 6 13 0x2949f2bd37414bf2dc94959524896093a18255985b227c308ea8942cbaca4515e8d221ccf2dc65aacbf549296a86114479364692a4a3a53571533d0d254dc4d51b8c114469252613548b41) (br 160 (br 34 (k 4 5 0x791446928a294bd949aa61) (k 7 15 0xaf2dcab294d527485256819b64e9e4511a41e53d34d055289720d5246d1542cd934c9d33d1d558c127441aa56e364855f840d0e39aae34ae2acc542af6ad90872feeaabca57a4a5aa61085ae2bd3094a069a94a36095642d7a616c8621bc37a949d3c8a2348ab33cc12dcbf548612a5aa37)) (k 4 9 0x31cd960abcd527469a1e6daf46dafcb7)))))))))
(br 111 (k 6 12 0x9f1762ad8e5f842a52926c9545d1d46d3542a5564b9a69d10344c43b2d2e45585554856988726e69a832f5597ebd) (br 83 (k 6 12 0x44c794858e414af1d5026d85bb4c834153ea5354c12269792f36d2ea08979686c8a43d4b4855591abd1463c8339d47f18c452045d1e51a25abd11a9d3552ea9) (br 55 (k 6 11 0x85155485598a90abd17aa53546a9826d881a26acc55474a45fb657b410bf1b294af6823c91a6a9835d16e57840abcbb31d4a6c9aa1d4b73558205d69a1e6da0c6dcdd3b4f) (br 167 (k 4 7 0x2f53552485a369687920e1e2f5a62957f33) (k 7 15 0x1598a8a56ca526aaf45662aaa80aa29aa52855a947aa90c12a4a52bc96af51a3c9212f4a94b836d965d96ea927c42af5562f5216982fd5269902a52aa549b2ac8bf52af46d17a36a1454902d5309490ab234bf54a9240cac5252b8997ebd48487c0c6e152ab294d534cb71a646af43a9aac1152529823c9848b331aa1e54a608bd485a618f15282a50bf52aa4c13546d214c35d))))))
(br 20
(br 74
(br 90
(br 76 (k 4 6 0x33c5551b52d9f3d0cf9eaf30b) (br 84 (k 4 5 0x22a5d0fe5f4ba4698479) (br 60 (k 6 13 0x3f1cd0225854bd17a8d0144d8745399e1cc6b19d3a19d59408abb4a9eee5112f6524519e3589b3381508c1d26cc2311074e94e6786b034f66919e8594e55) (k 7 15 0x2ea221091a0ce8710c4e94f572dd7a6104333cc23d8c433ca3308f55126e0c9145e954468ce3b8a4c750251019e3e9ea167b07b9cad3151463389c33a5c08e2d8d6b71ec67439453a41c21a3e772fd9e4ac6b539a42daa89861ea191f2f53da589b5866e5f81d9748d0946750cbf188a71e93752c8a1dcaac1))))
(br 130 (k 6 11 0x7f98e790c281145491567f9028926444b54349129d10bbc96f29ea29e9218a8a7a18ce2226f22c69a9d1213a3997e6aa27122070b29d32c1) (br 105 (k 7 15 0x20432cfec152417936a4a9c31d033c8811cd82894e46914e4498299102aaa744596f50d594a4813059129260ab3410c2791453a274c117481144fe174b7094670f4c1253570ba608e485a66229be8744af4186bd29c5594e51a949d3c8da14e9d2e82e8cebd3483fcc723d436095659a94bd3085d20735294ff23e8dd1532d9) (br 95 (k 7 13 0x10f2226097a57c5446d13449871f0c337c9923d525e8896a9820ba47aa4c130c2c30cb728c99296223b95e5e9fc888ee34b3c51682b488d30c9aa8a9911ebd3046e4cd0b37cff2168dd045497a60c3ede2a529304bd2bca31465ebfe0e2f53ed9) (br 155 (br 167 (k 5 9 0xa9c2d033fca737c6d8bd85c3c7fa1e539328d10328e1e2f) (k 7 15 0x16e5e8c73ca6c4d932db28c28caf15e6cccc9929cdfd4aac42ccfd488a999326fa0c5e8a755a34224692a75210fa985a8e6790b949b2183a92bcb32f66626d573554e2f5be9713237c99b48a255c39356822ac55a24f237c994193329c99468bd2644da9cdf87dcc7fa26879355586093a5eb6d039986c952971e48d1b2ab539bf61)) (br 135 (br 97 (k 6 10 0xa9364991a4274c72ad526c8515ea6c60a52a8a662069d8f99e6cc1c539aa4c96e47cd9549462891a1969d23cd929d572b) (k 7 15 0xc7274a313a229be42d1f37ca7264a363aa454a3e85b54539326aabc25285d0444a2c94a723cccd3a5294e2adbe57844aad0326db2bd0a7275fe438bd31d2b8590b28d1397822d335e9529d265b6c114e28ca76084cb6d0357b3c659b60f22db04a52bcdf2a606354df304db899462bca3264df29d564a51f33c691ed2f35506b7)) (k 7 14 0x2f42dd4a4e9522257a7908b54a52448d25e944639966197a8d15e41d1328a44ca4a742d7a4c86fa26616a85f73a5bb2c188b73b2bc67d255225f1342c4c99e99bfdb34112b476268f936859be838bd19e8ac4c8a99f0737ca3ab25297b0ba0da4859be97a4e7fa3e47cdb37f2e47ec295a0e2b30b0d92f6c26ac4c8abfe835f11f32d52224df5e90b6c91337d154742e97b0b3fe8355)))))))
(br 158
(k 6 14 0x6c9a6a597ea51d4d53045586395741223052fd4a608ea6acd40a23087ad3444a793288c154a6aa046d10b47cd9528ba3691a6aa220c253a365a5faa521)
(br 170 (k 6 12 0x46955594d515574234aa5248a82a5ac122a9aaa48782a569a4a6a9d26556828990eea946b54549aa829d454961ac8a225b8936451a28973fc8f204ea9a9136a5b91569691b4913b595a446b05aabd) (br 70 (k 0 0 0x0) (br 182 (br 130 (k 3 6 0x92308f2a530521) (br 106 (k 4 6 0xa52f48797f1d292ae861304bf5e88425d5275) (br 138 (k 3 5 0x2290254a94c1) (br 58 (k 4 8 0x3c9b254c3cbf654518f25fa9499) (k 6 15 0xbd2d24190f2a4f228889a1e514c228af4451fe83a1ea921e948a9d290749a083c8f42107b619b8a99686fad22d212a5b753086128af43caa2450f22f4c222d7481698df2657ea517a6d))))) (k 6 14 0xbaafa828790e455ae88a4166a41502a53041e4bf52a5aa920a751b443ed232e8296a0ad50a24088b504793a9aa228c2bd))))))
(br 14
(br 74
(br 90 (k 6 13 0xc4730fc770659e5d19e30944850288be188aa1288530d5d710aa18cf59e7918d6543daf48a1286226c82cf4a29d02aceecf3081ff5552cba3c87a22a6acf1867a99) (br 130 (k 6 12 0xa09be790de40a242fcd3858d64496e990638a240996af2ce164499ed51129d0b724cf2228da2e86211285d04393098634cbf17e57c2d32c1) (br 105 (k 6 13 0x614a41ca75573c879144d2145550f52955c3913a87448790c439224690fc5d23db2bd0da839465796661a640a8a3147411e893364893cb0424d3218e7944879225b2a5) (br 95 (k 8 15 0x619156faf44594b4cb0424ccf4c9bea51124289960952304a92f4d5308aa26e878cf457b2391548599e6c8d2364ab7123e349b26d3c8c12a41e984691742b7d10b33c43a2552529aa5113d67a2a2acc71cd120ff3aa64155357d4d5b218e43a246911ed95e85133c896a93336d83550319e4a92f4d93551615e4294a1e582309530b11d859568933cd94c85594a5491e6ac2ca32cd136f88b126df28da4609326a9523490a2a4a54d4d5a4895a36a29e434a9a2282aa913ec16c84fb657b41) (br 135 (k 8 15 0x12ea92f4c136428ca544a726c93236461214891ab55548f422c7a6f88318eab2dd33691aa5285d0c552608251a455448d533cc130cbd1e8428baa9264690ad046f9166a9462ad4a678499bea9274a35b9331155e23e57d5cd54e4395e8678de55906276aaa92f586512164e99e6c89993261cfc5b97a6195f031528198e6cd746da272bdf8619326fa4c43184892826f9869d364cf47eae30d2b256bd0724e8c22ab6ee22249d36445b2c998aac130cda79) (k 7 13 0x15442d4a4ea3a5e86c9b6fa790c3be944ae9bf690cf22467a1444d25524c8514e88da752942cdf5e86793307133136a89aa7a95c4c95c2c8aa1667bfdb34112f37d0b5497a6c867c4cdf4551d42cffa0d541e561be8a2aa8448393cea444eae1c9ab7321681d868240c90bfe9e3fcab6f93337))))))
(br 76 (k 5 11 0x3545da152110615e5f924c69554a368ea4292b2cdab050bf2ad3d34d411022ac154a369823d) (br 111 (br 94 (br 106 (k 2 2 0x2cd13) (br 93 (k 1 1 0x75) (k 6 15 0x5041142d12c61176aac2a14255145fa949ba1e752d2aaa8296d5c0732bcf22ea14511d6aa52a8a390a92754a87))) (k 5 10 0xab2fc5fa1e43cd3b48bbbe90f34cbf5268282a946d085966ab25d5282b542cd563c92e69a0a9d)) (br 55 (k 7 12 0xb731cbf2ec698f287879a7a6621cbf1e4a4db43c9525fcf682504854847982a946d10f25d5282b5431e262f8a933cbb2ce821768535666a7a74aaa5a3c8db40d1322b55a0869475414b48e9fe4fd54d59988332e9ebd) (k 8 15 0x1aa12af4354bb5ea14289560f485305a65f8bf2acd3aa865af4c114aa94f46d3c86c9aa5daf46ab049d96840a92a5828c11d45daf4d526a35505a48db28d0565e745e9ab6d1533da08a913a529443d10a529e4529ab05bca2c5594121e31da6795f54a6a8c260d7443cbf4b50513a6ad553d45896a0a8bda8698a51d46d214d582a2d9625a82a2c96a0a45ad896a2d05a48d59bd3c0609868abd1748a2a8da3a8aaa8a5daf4a94284597aab20d0f2fdaa34c6ac3d4b33)))))
(br 74
(br 90
(br 76 (k 5 8 0x1841ae7a30c2c3bb6aa797e21d57a885f986f2283b52067acf) (br 84 (k 5 8 0x214339847942c215298386947c855f8c33b8519a44a48a799eb3c5b936a7) (br 148 (k 7 15 0x6723c45144550b340d9e5b62a0ce45185154e94f5729a4690347d112973b2291130e948f91f469031569a88cf41165124e5271a8e842288aa7b07634e865d0e66728ca5a3f3d4e85fa22afa6ea5b6ca5c0d9e4f40aa6d4e69) (br 164 (k 5 9 0xf60fd6e2e8ce0c3419997185a743ba0e5fb3ca7) (br 156 (br 52 (k 6 15 0x28d331d8a3a18ce0ed4319cba0ed430c8671ac1a19c2a25caa27a7b2dc6728c4a19ca31ec8728a74445b661a4230d0781b3c95a7a1ed36a7) (k 6 10 0xbe91a5e8941527441d3a3f94e4550b5453d3d9661dd9e4522a214af67a1611e15084252f53a512165867a55)) (k 7 12 0x2fc479fca71ac8a6955728c545399e5c4cf696fa610cf2284a3089b28a74505054ecf4a89518594e157288962a144054ea7a0690b4f4aa5453d14444e2a20ed346d138f87b19e169d11152db69fa06cf2168f936a734da44e82748b153baa20f69d4d8519e97e085712044da74c359))))))
(br 130
(k 7 14 0xb77f8671eca3639e453a054904da9d8e15e69c2d7e5ba646995e1e4615587518502890610ab85986519b4d20c75798659c2ca74c912d50d244a74b49111b4610f512274b71c830c2d3d4542e8c289a083a8e46d18e3d1142ea223c812368c22287a894589e9e4959135f26caf4754e23d864ed0324e819871f05e4d91269a9d32c1)
(br 105
(br 108 (br 76 (k 5 10 0x11f46c4991ec127ca329caf30c4f946bf0e663956b3) (br 52 (k 4 8 0xa3855a14671ecf2bd0548d) (br 68 (k 3 7 0x1ccc3414cc8b29c9d) (br 96 (br 24 (k 3 5 0x1dc7b4123555) (k 6 15 0xe64191e150643c93a450c202505445639fe6123d4a51a3431cff308e622a666194e3d0a330a6653954459866d174529463c94e39)) (k 5 7 0x2ad0718e55accaf0ce478ab1748530872bd0da9d))))) (br 94 (k 6 12 0x42d3b616fa4e9840f4c355216b886f30d71498c724cb8c2cc20be7741d3a276ae7915530d2455cf32903ba74f242ca2469a427c7a5044eda4a246929ab86f9e44fa16511c8409be3d2350e89) (k 6 15 0x1567914e8111f1464d94a931670b0c251a7a8f936a73cb05491511ea82b48a33085794ec73c8b34cca322cb729c53a04736090a890b72fcc73c9033910b4cc3cc7c776091a9927469)))
(br 95
(br 108 (k 7 14 0x23c175860865d2246121557415f5691be618f45191e8d11b27e6aa39fe0fe6121469114558ea639fe3daa8ab46c85b1ed22ce8202a22afaab4fcaf27c8fa0e8daccf2226a32bc9f46a642cc8a1887a1565d2149f308723487b1748744af485863c2d662648b4cc49ace26c1) (k 7 15 0x31c8f2148da527f98e755483a8c242a64514a4696a8991e44cc454947d825ec2c4451f2bc855483ca82a96097b1517a57a2aa3a7a858772223bb048525caf28e6636c77a78ab1cc7515ebd304d5458879671f44c559ab0b6f932890992258e579460c2a0a65291a4896a8379e48b2168fa658237caf5ea4c0e6479a43f03f1d88f1f214619dd52529aa4b89344546cf))
(br 155
(br 77 (k 6 13 0x2f4b70c7274d544952408bd34a5c379be5118263966878da791414ce1e6f93283166518de539328d2167f84cc3db632dbeab) (br 68 (k 6 15 0x25c4996e5794642ca927caf2ccd528d2f4109f28cb32bd2f330b328ccb4bb7c4b8f2a72642bcbd25cb337a663554e4ca346c8f2354c202ecb2dcb32f5619994e4c9beab) (k 4 5 0x10b2dcdb28c81aa63d94697)))
(br 135
(br 70
(k 6 13 0x50552518a953916c72bc9935481b3c419164c936278792054a51b041ccd51b23fcad525594e4db0c57982bd)
(br 60
(br 54 (k 4 5 0x992dc41c9954b0c4c8aac1) (br 171 (k 4 5 0x11330c5b9870325f2b13a0ed9edb) (k 7 15 0xbd31cb7216a88a56ca3e8acac8ea5ea08d94c9be7741c6089d2a4af31ccf1b63fc8181adcc11786c9dd2b41d1e4fc67a164eb6c5794e61c0d2b358db31d034190331d3f4bd2b08c830b8db1973f23efc61840b065615f2b1dd075e84d8ef0b56d1f638cf274a0c550b155b771)))
(br 40 (k 6 15 0x5053337c8b354a333c2747f22c0fe5d3553a174d54590a6f19e35aac8354b0c4cc819bd4f37c3fb0d522a49b41adc53d3354abc5798e408ab2dcaf20d12a513a55d3342c4e8e4d54491542cd2bd) (br 30 (k 7 13 0xa336446d3f6191b2158e578c711642aad5520c62a90cf42d1f308da4189720c7220c3229db2c111b19c8b5495e1561f0e4875e99e3fc9760a2444a72529aa8114e5195e6798606d155b253a3ec730d5699) (br 160 (br 76 (k 1 1 0xd9) (br 68 (k 4 8 0x16e6a97a5d1a46109455) (br 52 (k 4 8 0xcf2bc30c772bcbe5b99ea90aa9bd356ca92bd) (k 6 15 0x4ad4e55906d90722166c99e529842a054b60c83123c4a20c8a1dc9b064454b956182528be311141936461054972e85f33d0aa9)))) (k 5 9 0x1844cd0b308ba0e41c8ba9731ceaa90cf1d55269264264d23a8c2d9))))))
(br 170 (k 5 10 0x37d0b3fc44936bd216d90cf1ab334f6266f8a9364df8aa3a2ccc333cbd859ff41) (br 175 (k 6 10 0x10b37d2f49d1f30aff5852b0bdae9be65c1c4ae1642e2a42d338e86197b61132d589865c4d29455ff41) (br 180 (k 5 9 0x10b36c85b7d0717a365154ad3d8984287aa9264bd839be31cb330ccf2f61741) (br 160 (br 108 (k 5 8 0x112b0a7a95c4ca3a4f0b19695a5285a2a9999eff) (br 106 (k 3 4 0x1130744c99) (br 94 (k 3 6 0x12920e6fa268590e89) (k 5 15 0x57a2444c9342c6f658cb5998e5b8b3459be61aa49e9129929c1e48a2ccc32e91d0e4a29d)))) (k 5 11 0x186a9264810a5274a9639962a56e6197a792663fd0b6f9865108b5386c952c74c9868d)))))))))))
(br 158
(br 106 (k 4 8 0x9594b9faa55d2fd3520505) (br 78 (k 5 9 0x2d2a508555102369528d0d352952909e42268aaae6b4114554a4236cb4061dca966a3688b05) (k 7 15 0x1e5a65f91a5454f514d99685122641d04bf4166a1a66cd04bf25234cd94a682a597e45ae88d145112c2b4c1502216a3aa78990a943c97e751b418ea546889a957e2823c914bf365112832d2346d55aa440952c1)))
(br 170
(br 94 (br 106 (k 4 6 0x44d2d0a34105a2890e3aa34bf) (br 58 (k 5 14 0xa737c176c74dcff1e8d21c88a28c3c87d0431c8f4bcb42282229842348a28d116439bebf) (br 154 (k 2 2 0x504a7) (k 7 15 0x42d2f505116e488d2488b64152798983c914299443c8a661ac84e9a654c4d4b2e91334e5e1572d4de4214cd647d4f4ccdf5f94f292aea9f0b23b3329c720d93cc4c5d4bd21266bfab8a087a5d5da1455cae864533c8421c941288d213a0c9e45597e625592e94453308a09e451715110f2289a65fe24b0a8a639fe88b64438723fca6b0d648b15)))) (k 7 14 0x1fe5b954794e9155d4d5150454d52182a5a5255d2668146b046ca222762a9aaa40e6639bd5253932750bb4bd0b33c2ee662dcbb6f916ab22685976bf549328509d304c75748a2650228246aac97256aea7f0f54a6ad5))
(br 182
(br 130
(k 4 8 0x28885b7ca7908a718502a0a94c1)
(br 106
(k 5 7 0x2a4bf2f4565695e91d506922ad0f54cb496a665fa8251)
(br 138 (k 4 9 0x17e4548453aa4513646d274c1) (br 58 (k 5 12 0x4dc94d76d22890fa09759688b37d7ebd65487a5acab04991414bd52408f22657ea5) (br 66 (k 6 13 0x14908b37d565faa45fa6e96c841e4a0cbc2faaebf5e9b24c93a54d1444d7a909522a57e0423088abd69e540453cb7d7a0f212892df5244552952364a928e54cb6d62a6ba4c91f42ca385) (br 54 (k 1 1 0xbd) (br 78 (k 5 10 0x3fd0b20d0f30a9095279175044251157a54d0408666878bd2a6825112d1457aa4d151d) (br 82 (br 95 (k 3 4 0x14122685b7c99) (k 7 15 0x874bc29d1f6399e5b9b25195e549e422c7a28e5a07b1eaf5213c8bd108724092d504792493342c54a93412886c97657af4db2cc30a5e458df2baa4ba0f2c72bca328296aa48aab0455486caf4a936e1e830c22489097aa28f45dbead24cca22d2bda08b731d4361429aae308a22284a6385abd484f2d3)) (k 3 4 0x539e52d23741)))))))))
(br 76 (k 3 6 0x414d54d485294d9) (br 70 (k 4 10 0xd50a52f48a549aa128d22aa0aa7) (br 130 (k 4 6 0x2d2a4a6aa51b42cc9f37c8ad5) (k 7 15 0x34cbf22a94c1095210210942d528a722af46d15455c3914d7a2fd528551454a9230812461859766cb7d4f29d4aa28ab2d354529212a4d91b2859145d51515155be6a8658bea78a68505a2ea8a8a9aadf1157a51)))))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, true), (107, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, false), (115, false), (117, false), (114, false), (126, true), (107, true), (146, false), (152, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 0 := hmem (153, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1.main
