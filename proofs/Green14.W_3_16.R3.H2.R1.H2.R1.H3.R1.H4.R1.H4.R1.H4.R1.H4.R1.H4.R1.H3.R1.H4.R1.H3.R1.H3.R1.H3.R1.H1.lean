import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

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
    ClosedState 113 238 (0x4000090000000000000000000000000000, 0x120704100000000000000000000000000) ∧
    ClosedState 113 238 (0x4000010800000000000000000000000000, 0x4001a07a4100000000000000000000000000) ∧
    ClosedState 113 238 (0x4000010000000000000000000000000000, 0x4001a07a4920000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 126
(br 97
(br 141 (k 7 16 0x2433f1ecfeadaa48b41c9719250b1c7526a96a42978952e4a19ea74a307f24c755a53108d5a67a9da5f474ad5250993151525798e22a8d2852da38ea4c61e9595ab103fa8e9b35ede26a8aa1cb14863e8795ebb) (br 145 (k 8 15 0x11f45449508cf47d5b6966456963791645893a5ed64106a79e8a6a7a90a6296d1d5b58858a5b0f5a5118f88327ea7a5f0f1064be1f795a52b107218aaa44463e47d354e99e588d39e95b51d3db4a4251ae419e7e4b9be5793f2bcd337c4e96253d2d5a1533f454c59a74b29690b7e564849741ca434caf4fe52a3a3e564831d5418ab245894647d0f33d3652cb128d5a27a58c7c9b4ad2948459146a95c8908caa92f54ebb) (k 7 17 0x57ab4c994977434b46493d9acec2a47325d06a395a6493d485765654b4fc254b19f9772914b4fd7294d45219d82ecc95ccf46ba552169c7d5d4c49d89d534cf34caca433b8fcbc52e52539625da2a1a6a8a8b4d2fe4594b639a66fcfc2a58e39a7e6facd158fa632b13b52e3e8ba6234d3145e2a50e5e95c3c8fa2a6792921f1f2525cb3c55ac6866582c93264abcd343cdf95864a8c9725e51c3e7707)))
(br 141
(k 7 13 0x35ca12fcc912651b1c648d531d160892b6d2649427d5da5e1e4a13262a07d6597e79284b958d745d84191656aecaf28d7e2f2bb47d1515ebc977496496217eaeaeca116250ae5aa990870fe4fa8c4aed2adcf47b25d231239eafd7619751585624fd6f14964b366ba8b3713756cd7529124bcb5278593b31d2f5b5515862b17)
(br 105
(br 83
(k 7 18 0x57255755355f2424a96f3b06493a4a95b5924cd54de528893b4de5a5fc958fc2c9092a0de8fcf49585cac04f59a564ad7e96486772f25e9092b324912b6964a515505374c52b85c1c6597695c3c6495a21e31ae4cb2dcbb1225da56b32b8a31933d2632f487422ccadc592a19248accb721eb9838b92ccbb2555f23)
(br 111 (k 6 14 0x87a6d7243c915595a2b56e2432b1d4912b5671f24c4bd5a47c7f9593f295741aa52cf63e23eabcf56795a42439fe87aec2b63e978b98788b23e46cf12a4ea529594315) (br 69 (br 174 (k 4 8 0x67accb72ec9125ec9284ad) (br 181 (k 4 7 0x509931524c87aec95c2ccf) (k 8 19 0x5991eabc8d0b41d2b27d3f4bd0f33c42d2343d2b41eb62eccfbf8bb5d507b68bb43e934f0cb36b168390656d7f5b58b17695a0d07a7efc146979235b14690dfd6d448b228c87648ab3cec441d2991a568591f4fd0743c5697723246569770b4ae9fa324685a5e95a1ec592933e0e41859b24c72f485ab443aee9f9525e90b12b48f23499294a922753d19256c7c64c2ccf10ebb5269f8724687a568582352e4eacc42d7a9523e5dab69f79))) (br 62 (k 5 11 0x2ccb72ec892349111240a74448f2a10875d96ec925e51ab44ae1621d7690a2b5d) (br 80 (k 0 0 0x0) (br 174 (k 4 5 0x10f121a0b3c37a5688c2c0f2649bd4b15) (k 8 19 0x67a95293548aaa285af4a5a7a90aec2552b85976ad0835d54933e7635949a592343d7648d1f8594b9584f98e4aa24911647917697ab44895ac9354bda0856a2569245291e4c90bb2b52b5c96f43d061e4c9ba95e52d5b83d3f622934b2ec8fc2d2b1768a99e4ae1741d194b42d2b0f2569aa5e91564d072a1064fc7cb49931533c91a3e95c2c43a56a5aed4922a5d99e48d2b85d070e17665c8d0b4ac526965d91f8588342e574fbc864927152eccf25a95c2ed66f)))))))
(br 133
(br 99 (k 6 8 0x1b57552458c8b93a225a4589928b95d74326523265aaa93d59e574117f4fae2b1835acca32fd9247d375d93d24d4358e5717) (br 78 (k 5 8 0x162cf0ad8b93253ae4bd04faee2e504fa53b2ca1) (br 87 (k 6 12 0x14f634193e56b3c58aecbd24e94a5a8bafc96a4e4a52d26f275f9274af22ba9294b6b2224311168d124409325c9e4652a43a941509166d2b6a59eb241ad925495a6a9765e8bd4a88bc9d474dd7ed7) (br 93 (k 7 16 0x1666b996a535464a6453932b92c6a111f4dcce1554757531278fe48d2945d1f4df3e47d434c537c99432cf0e15a64a0ca9d24b94dccb938995052d546debf1ae25ac935d7f4b14a458b91fcab6a8b318c8368c9360dae65a1ca8a5a12f2d6489bd051729d962649f67a8c5c93213e992e59e5e894d0596b1) (br 75 (k 5 8 0x2acd52f4b9254872c44a52364aaa938538e2c92ae96a3) (k 7 19 0x39aa6cb24c558b145d972709f94ebf649626aa2c53d451226495b3f91a76455815465217f632f4d59889de95416065a1176591ead14e8bac4b32acb92f48bafc56b3cd5c98a960491a768bd770e3268acfef61665f97a64d049bd7465a9e5997e6a9f49945ede192b32c5372ac5fd3764956bf2e4bd354cb9385c9162253b41d174dd2d538a759b2696a3))))))
(br 145 (br 101 (k 7 12 0x9eaeccf56c24d526497d153552456267845aa4c92e5775d19e9e89fd662a88a531722a58a7a949295653a4a5774121e5d8a32ec972b8bb25d0f4ff4215f1628d5725d0f83a9c2e57610ead2ccbb2f451a74b9948bb2e67a678a72962adf) (k 8 19 0x11515e398fe4592e328fa52852d4ea394851a9d525654114657ace2a8fb2441a564ac9194a3ed50879ad460df554b10f24ca8d06b32bcbf3250f45820ea3b1aae9f99256accb99db3c295925882fb2495599725b8a35e8c95f841a8c914adaa9b51c94945549725285a425458a5188ee2e4da29cc2284890f431184b9208a7279533d35255d4e4d972872e21ecfe1d68abf166548da52a8d9228d7a13d5ca0d1f0da9b0dabf0995894a949924f572b304cac529324df5989924d7e8b67858947872ce4dae69ba3e7f14b358b72e5622cc9b51d6daabb)) (k 8 16 0x22c9137c275be43e824593d2f31f455692a48b9ff290b18baba6fae566c718ebd166d7324455296b98e64854cf4ad9af512a2a4cdc9ecd62e5154b54d631aab14863e57517938d729d1f2c61e1425c9aa4c9524b5926bcf4b1d9c52d66d190649b06b3a1c539669894b49d576b98f210b96aac65645d4f14f9ea431f2b28fc3c5c9aa5e9932b2fe86bb22e9b95d37e4e45cdf83a1e41d0fc192729b154a54645d075994129d5d27a9ba2b172530726296c3c8ba53279d88aa6a94cec90a526fc1c96a6b0f2ba6fc9ec61bf4b27eaf9be17663ae76f49d3f9dc5c939279dbfc2e4c958e5b0f41eb624e9b8bba5c5ca0bfca5c1cdfa9845abaa0cfd1715d54a2f2743c2e562a3a528ab1c25ab92aca99e94e8ab7ca5a424a4b958aee5613d9a851ab4bb3265295c5c51dbe193294f62f273fe86cb))))))
(br 111
(br 138
(br 82 (k 7 16 0x18444d95b090aa68a3a1f6127e51d0f97d36b27905ee3687d1ca3a7b2324689d041092a4d9614c5665797a0fa3b9664ac8d135f98ac6da4f240e245344893f61214f240de45797e48576122b32fcbb6595698843acebb2dcacb14ac8fb21958c50dabb246369918a23679214a35d9221c449274915e91346d8e89) (k 8 17 0x4f92e599565db2c91a9cbf08d3697a2ecb32f4bf3c8d22dca72acaf2ccbb2f489b1d1248d2f44ca68e2cecae5228f23071214799790eb3cae32a11135f996911196a7020e732a8922b48d22fcf22245393f591c4391642fe9a389e4911557a951668d96e5d9194a58644cbb46d8e2c2d32cc69a54a7159b0b2c89b1d7a9d0a312586539665b9762ed135fa64a3ac69493d484a75984ecac910fe284a72cc995f90e534a6d65619ea42bb43e4621c33cbd0f257212fd8629c5e89d245672365895cf4bf17e5667b4748c9592265cbe3628294a7c914ac2f68293a5697c3e26c5))
(br 144
(br 98 (k 7 15 0x21f4314a5e94e29c8b31c9159cac122b31b47b3124ca223fa94a1cfc265fe8ecc656bb0a54a5764752b0a5308f2bb4a49159c8c4754b57d594152fb993141ea61325292e83d1d1da1a4627d0f132bb2952625cbd25ea565c6c4d9112454a2959e9192329cbf2952618e48dc56713176578b723c9325c95abd0a1725f97659a6caf25cdac3) (k 8 19 0x57a7e938b332cb99197f5ae9643e864fd238d93f2e4a52f4c746cc33a923264a52ccbd29d124c423552b316648b548d8feb8956a52f6a20d532d89265117fcad0f2eb2346ef24fc65c8d0f3fede1514fdfeaba1f2b52c98c6ecabb44c5b97a5f9964443fae22de8b2322291cac91bfc2fe46a1a57275dcf45e976505114bd4b698b33545eb0c52b4c6ad4c52d3f69987114be564ac4ac4f2f5865fd1d054be362ab4189c7c30cd34493e5d94e6c42a91a36c447d5d4bc97d474fa85549221772b44c916a8a72ed7b2911306f9590246c8d665598e5d8bb2cc8fa0ec324e59a0ecb12f95a22b5b4c69d4ca0a3a88c4c4b94f235c80e23f9e4b926449a3a5e889113090b2b12b599772316663c4d4acf))
(br 150
(br 84 (k 7 11 0x5f8994ecf430d46828a2c8cff4167a45d373fd1bb7927257173fd35a8863d6551414c32fe8ebb25e9a87f5150f31eb230cbf34ed22573554d4722717186a31f19628cc321cbf918a34bd1f69885354831664b912ad27e2729) (br 60 (k 7 13 0x6d62576cb224b0976b32bc2357638aea42a522265d0d491dd48567ae465859cad1b5cb1c2eca752afc599765797e991135997e27a8fcad1346d722fd32d51571fd47166462be3618f1b48d76132bb48c53b2c4ca96b395a2632d13464b92ee1ec5) (br 54 (k 7 16 0x2cea5a1ca313244c1427f8d31d45ac93512505b48d29889aab282ab575a4a32c50cb89a2e918ad164692249914989ae6b641535b491721f134ae828cb3c828bb46d7e67d1c6256d5c9322969f906a3a578d1672dd72d08b22698b4531c91c3eb244cbf1132fd722fd3359b4a331f0bb2bcb72fd3223e5d12bb48c2991c42649238ace5bd65495c97562cf42fe462b4bb27da631a52efead27e2729) (br 48 (k 6 12 0x3148935444a94692648f85294f132fca3a898a40ae495c64458ad51d024f9ab2918a295164f56633cc52eeae3168a2ecc313e97a8eb9878cf2ecb9295469d) (br 42 (k 6 12 0x6910263ae48d10255b549797ec52644c8772ea6a226490dca327e67b1c7727c2e90a249328d283355c98a9d) (br 36 (k 6 12 0x31d72cf08933cbf568826a9724cc7c5fb1414667a055a6aca42d294c8cb361840ca551265964ac992259e19e43a7ad332ca3146c70a3c4932b35c851acc5ba2cc75286b4158a9d) (k 8 17 0x112b91465ca744c94a44cc72fca35c8acc7d290c78fa531351c6259d5d4995c98b3d11234c1433d4aa34eda4294b931ed20d10f51d72948d24082ea255a146b94a469204adc4ac2186639aa62a24591a42e89a448d22c8c61d44d0d463167626c4a340ae50a146b906d448297e2fd8a469aa204c75c94a4c889464b96655155c187131ad053fda49ea5e82d142e62697c3c1c589215728c9132151234b1d3a1918a528892e40c912c7514a34e842ae439164690b26ad644eca549a8861966629aa89464208a24f966b91a6d22518a5297219eb91a6a29485995a5d96e2cd8662a65194a447e1ea3906146c75d8c64c95a59ae53a311122057246867986891a40a3b4a7e8925c5db3d8e4f85197566b94e84d1a561415352269797e85629aa3d)))))))
(br 162 (br 84 (k 6 15 0x51c9f4ac4d8cb2ce0a48d7e51aec19650c149b2cd2328d76a3a4c2563fd6427e9d95d9d4b4f58626d765e9a621ec32acb70f6bb2ccd382a5e5fc7ca7) (br 72 (k 5 12 0x47cc51765e9965f94ea38bf2cccb62c648cde45912f62a6462aa349) (br 54 (k 6 13 0x46ae4a117293a2250b3c1364bae50e9797ec517108756944a12347511b46c4487d05722b58944549348cf5bc8290e63c7d473163215ac332d329d) (k 8 18 0x755e49d29c5caf2cf31565172508872fd8a14682d05112eaaaae256d654914682c6443a0a51a653a0e22554742ae54913a629a44b690c55c91f314429b1504a338802b92053aa48b3810c52fd054f4bb8da8695ab2a48b3510ea538bf4bccb628ad2f45151c813141c506144718795ab95242b4ea6915a3aa653a3113d4153a2caa6a2351505722e73250429c48b9206f227443d1b4eda48889a42a8351aca922463163656657691674153a62acb998c8c524cb23d0eaa898a47ccf2ec8ca8421d9e61ae497b14d8a82bd4e9243a9192e4cb628565415c91b43e33b15245d8b96798ab2e64959198da4e40a93814e89e97e51ae549a89545c9322ec95b3c4a97625ca32cd8e6592f67ae53a1976711663d2cb34bd3d2fd8a0e2b91a57a61)))) (br 84 (k 8 16 0x2ee3e98d0ccb197173fc9ea52a3977232b29e92b2b2865d99632e2e7f887256575117645d2f41d963fd2f699294f54791dd42f4ab34d3a34d2632d2ba3851d2ca590e5fc8c8290ed34ad7634cd52a2aaa7b2b2fe3f27132ba84d90e5fb1c490c734d366584a3f89b43a0a5fda443a45765656129a4cac33d33ebda7a9a8912a93a4d5074450b5107f16cc7a8e949aa5f992c29e8c75eea3815d63f1b0a5cc5552369a94e95d45475d8a9a26a7a8691cd5271519aa972b8fa5f0f23634e4e34cff13d93aceaccacadc8c21cbf638da51d2b3f9231b2570f5d90f44d4f5d) (k 8 16 0x1ff2b54c9ec8c919a6a9a572744ca3a7b4b0266d29fa232b34e7a8ca3b1b28e292cf51e5e93a570f22e8e9fe8f8ff69a561729d4a4cf2ae0cba5aa643ca522d307b22d064f95a4d54d5e4599132947d231322622f893fd359ecae4e1a444a7e4b94ac71079ea8e8f9fc2fcc52eed2a4a4636067ab5b15853b3550d41052975794d4b96253b2b8791d27e3f9232b09d93a568392b8bb2c48a5713196629765e5231b18949d1d585754ec3cf229469a573f10733ca595a8e226a598eb99ac3c5dc6c31cc544a529142a6351))))))
(br 105
(br 141 (k 6 12 0xbb2b463c2c5b98e5dc54e310513a49d14b493b44e1ea2aa5213244ba5f2d8f854c1487485763252b24cbb48e2ac3) (br 147 (k 8 18 0x9ea9690aec91a7697c546ac2ccf1054853d5d9113548b8588b67889cbc1f552348b28cb2cc98a9c61aa56aec45a8a9693b0b33c65c54e314864c2c87aec97c54cf38c6e24521454e32285dc2d3d33c65c54e32985493b0b544cf4f51538caf3090b2eccf454e3379735d071d0d6ea6894977435355a4552938ccf9792f176a9245211f5aa2eab5ac28aadd4d4bc4a686a6a5ead1223eb5452286a6add2f29a97ab454a5a488fad51b85d9c72d48515228a699f1f4550b2ece3298a5a565dd0c94a323eb552f38cc222b4d38c679c656cbc89b55174f) (br 138 (k 8 16 0xa764a54bd294a910fba8c938c8335cb7a68d7b08a10f2c9192b72e854a2c6130cce2dcab2bca73886b1fccf38c64a1eb73dcbc4a9c6948d2548509521aaa6b733e5e8525253c505922949d6bc8c418bd19ccf2aec630d4164c4c6b93b899c70f97a16a31068799255859b5c98a6ec9a58a0cbd454f537ada52187595c5214a65652d374ae170704594eb0aecab3c8c222c4fa9d522a53a1d44c4714692a52a9d5d5059220d071064ed057acb) (k 8 18 0x10b2ea2ecf4e30cf47e5e659136aa2c5ae469b8e34a65e9596b58557656168fa9c176ad5252938e862b4d7979964884a55b432527198f2f32d3a32ca32dd2f29d7225285ab47d294cb252916492929485245ab4108ca831f19e7fca491cf4e39784155aa2a3251a5e6f1f4e3a191f2ec8fa9c916ad3c226ad6797611356a7acf4a65e2b65599f2f8fa56c307d30cae986574e82ba76a22925ca529d358fe41d23498b325ca5054abb3d95a9e9b941a5c1d2f0ea6b8d794c8d4e2dd11143659aa88c8d2b5d838b12bac1c5494ac2cbc2ed4ed5187118f91128c184a5a094e45b54bb67c8415350eb72d4760a438d5908ae8ad9792b83a741774544e5698d44d514130d2f56aa229dab2d4859e2a23ca26a90a94b513618fa9092d48683431055668a2570554a430725ad58f9c70f))))
(br 99
(br 141 (br 97 (k 6 14 0x26c8323c2a68e88a0a546b64acc99f84496ea9a6c7c4e95250ac4518c92f5362a4a350aec97a9a10a834dd131647519c9b23e8e0fe49a5475649771517651d5250a3a5ea2ae3) (k 8 18 0x26d763a9128a9c6a948491254b090abaa74659124a9c6b11c65490a3c9224ea84c93545f9154d976858bf499464b51571851b2c8f146bf1272b27a8ac4c97a5a98b8eba226ada24c9524e319695915899c75de691328c932fc8ab8c5fa568993171d777e2c4c928aa8a44acad264a3271c54519c68ca7521d885fa3e83162a6a2a8fc4c85a8c96a62e3d18859c7151e45f9c72d27b21ca95b47c58a3eada2b1338ca3c3a2c4555248a424e9626a99251515244952744ea42b1324d545973791316590f32d2b1ac87a0c98afd762a29d5158a4dd2711d32553318592b0c9b0a226aaeaa91935d5167a1965fa8c5d98a9ea4c5fa176396854992931937317664a8e2a22b3b4fd2d4c52f475c717)) (k 8 18 0x524256cba8a7451a5e2c5974508ba6acb4acb7355768faa4e329695976718529512153f5d5525d48cd753a50e8acb2a254a8b114bc32cbb54b562e1aa658b2a4a535138c7921465a56859c7454585752965a9e978e35baa4fb271515bd633154750d968f87d47e2661a56718cb38c326d6979c68b2265d9c74f1aa52d2b44d971793cb45b86aacc45c4445aae5633c3e916b718a94a3e67b54a5917118984f4c59d96b87a5e95a268b4a45a54a44d664ae7f41658b744ca32271161c842ac9b1174d1be2644d860c3a8a334d4a656718589365796e2a626c32565854189accab38e5e10f5bccf97c4cbb38d46858b11a529283192c214b3b4ae2ea6aa48ba5ea5b8d9715))
(br 135
(br 113 (k 0 0 0x0) (br 137 (k 0 0 0x0) (br 93 (k 8 18 0x91b5d2b3244156e8b8a9152ad2f5864c89d215052c59e64861a6c7751d0c28e8a3c8c954d3454a42485ae8f94f121a0a6a935cc9695290d4d5753656a58a0a763ec84a92b686162539472d48646d528e4846d67a9a54546484a3b982a5334759461d2da3acb415441533149ea262c5e864b51d0c996952a8a8aa30b8a7ea396d65730a95d62e96a3a93d0eb613fb5dcca324343a5893083c1dac732a37355d439593b49c2e4794e8a3548b10ee6ba4ea396d6cc52bac3a8253d1e46cb0abd1d966a9ae9588354c9348d160a92449d91a7e96a568ed6d4747d324fd5b28aa9a56a5a7e28d53a8b5cada57792b76f2a3652f420d2b50d53a8b54c929682b162e1ae5c90695d442e60a9da9b1f51d871b1236b99261a56565412b2b4a822a5632346451ae73149c91c849da4e5ae434b2e69194eb39518ba9690cad9715) (k 5 11 0xcf2641925bcbe2aa8947a1b0c9b28c8a91550d87231172ad8a4c90761a8f1b))))
(br 141 (br 97 (k 6 15 0x27aa93ba2a153690a99ad152d4563e7185490b694b6de2151538cfe872d2968d747ce3a2854ae4c53fc141525ccfd1fa2b1ab10bd9ba869f89bcfe3f2109b3789e26cfe6ba8c56942589c6af) (br 139 (k 7 13 0x42c5a462a26a291136958bf2953f17ea348dae13e8297e6d13e14d7ea548d96246bf64aa46b9639b8d755d37b78c50fed74aefe4f851a7c9748d962a6abcc5694f5235fcb435d5e3793e4fc9748d969d0bf51852952bf27d9619759224996289fb2cbf4dd9315095a7cbf4fd96e3) (br 76 (br 181 (k 4 8 0x36a42bf47d150a36b992a927ce3) (br 195 (k 5 10 0x2b68abaaa49d0e641a4671c549fb1e5fade116bf4ad8f17e56cfd6f548a2923431cca34f9c75d) (br 202 (k 6 11 0x9f9235f67a98c84e324671c544893d90a7e1b62a4e89d4f8bf0da52ab6cb0f296b5c9d354ad549c75d) (k 8 19 0x1c626c832b68a20ce351aa438e8a911229d27e9ea56106a4cf5ae27d8a2fcb98fc84358fa4498a4fd3695a3e41adaad9c7150af55d7ebfade2fea69fa562fcaf15e5fdbd3f458bf4ac8b279212c84edbd3f2bcc619645afc5fade831169b2b55250d632fc7328d3e71d7447e4232d5b8a86d1528acfc32c833fa577f2bc27afcb3a569fa2c48686399469fae9c7bf152c693a4c53d47e42136a92449d3162a2aebf2bd6f17eb793c634fd2b22a9093a8b106415364e9aa106796b95aa9286399469fae9c7b126227f474ad314f51f909c627d5b4ad1f2fcc538e2a1b49128d150bfa3a7b212744d9061fd7e5590b2172d6b95aa91965f9469f38ebba3)))) (k 8 19 0x65dbd3f07f5493a48a7c54922569624fafca108754b2452a9248b542fedabfa92adb06b18909931f2fd060eec5324bf49a4671856e7e4f8adbfb2c6589e2f95e834ac578831cede9fb5c2b596b6a9241afce3ae97f20d6317e9348ce30bf4995b9192b419c75dd88d72fd630c98f9365fa0d2338cb793ebf94d5f9239f9c75dd192d4552138c354ad54a2ac693a90d772a42d5358c5fa0c65c8ce347f0e35cd53249589f5fd965fd3f6b8ad2a57e649c75dbca2cb9)))) (k 8 19 0x28253c8d1f4ace32aec532451b0c629876124228aff5343fe8296d5d47282bf2829ea8aa3b3c90a825f96367d771fd87bf97fd19ae5b6cf3f919234b5c61412a3311555daba8eff33c38d534ccfca094eb5dfc146ff33ed6aedd4b5abaa0d3676246a6a64a7247419b8b4af254a527d27e8ca769ba62991fe5190e4f97ea78589f99e4fa648b13ea712138e7e4fdae565e5714c569242a597e8b10bb0a325ae429993871d5c919c6ada8a6bcfc35cf258a5229592cf13159ca348d4bab9c6bf4de2ecb)))))))
  · exact (br 135
(br 139
(k 8 16 0x1526047d33d06a308ab776737cb743860a2a6f35283978772354633c934d45ca95155fccc648c133d1599b0c49933454a55f8de324bf61cac998c91bc831269998641a5437cc1999b279a586accc6352cc3b39275153b19e7922a67b2467a0d4624ca32777313fa5b0eb2cb1415245db053f949b24bc5db04a0aab152ba5062b3f999692ce5db05156452f9592f22aa39db4cba96917ec15dcbbccc99a9632d475b5d864a8ccb2ecc30854b546619824dd76bf678c334ccb6cc6cc194661832e96c1182569935b126a5948bb28cc929418527498614e88d2fd76c19989b2dcbb2b294a94625355056144a52c10bfa0a52c98a849906a511560a8c41adc99aec49c5b1955e6097651ab4bf089518a0a8d5a5fb259edb)
(br 151
(br 108 (k 7 13 0x29298b0c53aa62dd6f29d3142555619772b26a5b84b537495cc84afc65618bf30d564549522a92aee5333156b19498489b4ad8699c6c60a36849094b5254c5832575b4544fcbfa4ccd562575b60c96a9d332fc99a76bb458bf4ad871317a17a9b5d9725b95e2554e11a64a2c84a66bd2fc95568854cd3ad3) (br 138 (k 6 15 0x89a969594199af44c6b6a58a52a4c9646baa2a9aaaae22c6aea2ca72d664aaab997ac3ac9971dd07a08aaa0f415c6673b0bb89a964da566dd5c9d8aad0666af) (br 103 (k 7 14 0x4f5b6925255d53652a0ccc6dd3f51aa628ede5258b56d7399c6c4b546418add25294955d426a6b18a354e36147419d89b2fdbb56d734a50999b6c99933969494a54156676c31a965cbfa4ae62dc85282bb1524eaacee4fcaaaa69fd6cc30bba4aaa3b9b69bdbcaaa7f339694129cc35bc55752ddae6b8cce7713) (k 8 18 0x4c44ae26c195e419a74112589819c4d5aa99a6555752951b34ee64dd254b1574ae82aecec24aaaaeab2d6d793054d136920ab3b8c94d935568b7b0e0f490ad41e93790771929ba4dc53a25ca541d71099294bfa4952bb3a8a32929695ac344c60b6ca5aa6ada9abb848899a66dd246de244d5452bc252f4a925485a4de4a6ab656d4d0aac1a4846d26f2bb18254d4d56d770944ccc9da56a58a0a24ada7e30d3629d249fa12ad99a9c518d6cb85ba74af2b49513aa526684b2a75495b625699af52d2bc99ceda62769697aca9d4956195b4ad37182459a69697a57a9495955b565496e14b294bb4a6275098ab491274bf3a9825cdd4d5292a0c957630cd34ad4f29))))
(br 157
(br 109 (k 7 15 0x2c2c92268dd2493a253114f57533b295da98b731ca325d3161844926daa9495a0ca44ad1ba0a624c53256c9318727a495bac95330d4194aec46aee34849d93612da89a4f494c4b2aa729999290ad6b6525b65b656d4552149525a9bd1555a09274a4c9aeb3c9889bd04c394ab25059315) (br 137 (k 7 16 0x26295c551f11261662cb93156829ad6b2c7e92b095158656524d5d1a9c5ad1b67a3e5da64a4ab2a89a359551a69519695198a56065acaa3314ae2ac31b2ad935aaa963249da68beb526491b65255750c9bb9873527ed3d5692586e25d4d5456622ca9d536a333046eed8f4de62585592a69aa4b4ac893131cf2aad7427555112d5594c9998cbac3334c6b695aa24c5554de2b41) (br 165 (k 6 15 0x2cabb9aa93574a750431d53586522e5295bd51366624fda353e3e939152eb0c4985bca53161a4ea3057458de2795616e278ba8b28d86a9ccc30e62a8a825fcb0d258b4de53032a663946bb23f1b) (k 8 19 0x136a726493d754153cab2629ba3ed346ca99aa186b79ab7d63d6b1b235a4d1a2885af4abeca499329614c4f2aa8a6a8aa99aa8d15d61aa66adf48ad56b235430ac281a4e98a2a94a34510c394932651e430d4f468d5bed675aa089993269ddc6c932c32bb53354153155157d1455561b36a9abb59507222bb295c54f4c561554355452357d61aa6aea9eaad6541c1a54a099229e572dca0e3e52538c3324ab236b7998ab2dc835d864c6d2767860ca5492649d2aa96ae44b66aad23694a2ac9ba8c32a571504c92bac3a82a7987290c345652a716edf8aeaf9968d95361ccc2b6524c99249f06cfdd8a930a6aa6b29264b912a8a8ea6a91a3ca5b75d686aca549264c913283b0ab9ac2569066999383c88cf4d5514c4b5986aea9f2926293a6b1519ea7c6eb2a3))))
(br 148 (br 109 (k 8 14 0x418daa32fcbb2bc5daf48a92a51898a6e99b22651e5414b57a9d0929ed6530efa52d4f328c3b48c3969656d45d99f2522682ad0a33d83d8fc579bccf198a7a747d24aad63cae4247d1d525a98274afb299525a0986c90cf648f296838a6e2f92b3357525a98cf266a7aba929173629292d4f122ec63d7cb72becf13a4497617e4dccd9e45a08c195ba9ccd5d4949ba9e95937c7925a9d04ae14b30d048b494f6a5) (k 8 17 0xbf28d592dc22cdf2ecb7a9a56d3177a5ab252c833254657533504df296325465046534d2ab7a9c0c1bea0ade062eab752e6634e575f296acb2c439465f9632c6426a74b0d9a996ebf2d657a8e5624c834cc57e96b5cac24e568aa8d960b7a9a55592a6a34ada6ab0a72ee6635606958a497a8b29b5315a4d94e4bc0c53cac2de7e81916cb2566593e9614b43c0cd3ac860ec2569374b47d2753d532a655b4ca4aa6584ad26d4f54e96b3ccccaad65c91a559a72b4a895a4c4692f031a757d1a5592ecb4b546365154acd35fb0c5197e07ebf2dca35d8ad8f6952a63dab6a313fb5ae6abaa693ab7592ee0615a46cfca347cb391a6aa82af96b51ccc51d6596cf)) (br 166 (k 7 16 0x46c2c69d68489898b1c4e92ba840d69b5ae6b1b42c33551bacc7c5e4a336d3a13abedde92555126a89d3251b84cccbe9728491f33ed35125634ea612aaca64c12f47a2892baa992d919154ad26c91336d4b53eb22e559646a3150bf524a4965526c25fb2f13998a2de489624c92ab818a844cc32fd4b36eca52e0733958cf4ce6341) (br 169 (k 7 13 0x84c6d374ad251328489534cbf6085d957134ba7ed935e18684a4a7b89899425256d85dc94db46cafc1925426ae30e06cf25a6fa3652551609493254a24e0e60c849959e9fcccc8afe646a25a469afe925e5251930327ed3ac8992ec60ec2b995a5fb0c58ec2acaa325176df89c7c9292d46d254deb62b71b44d030dbadadf2d4dd9e15bb39b72d13a96cae6741) (br 172 (k 7 18 0xa5ace9fc4d7311f356275f064c4d4949555a5a4e5da3ea7b0c8a9876334c9fa4ebb9aa53d6349d4b6188fa969fb0d51366bf031b22a54b58d871b15f4fe266a91b58d8657d3f55e06cf19e8ab6c8da4a36eb661913236c9a273757d3f55d03679675555b3254f4962b41) (br 175 (k 7 13 0x2a2aaa7f1334c4acad032271510952d776094a9fa2b33149556271f13f2c2a4c9e2651451d4666cf22a67b6c69a06a7a620a5b091344ddc586275b29c2deb660cac89a0659e5b3f4c430ec31599896c4c1523bb2c4aaacdb89a2b3355d9f41) (br 160 (k 8 18 0x2dca594b5d8bbc4cbf5bb0616f1352d834b527332d284851cad374c525ad8a5b0484aec8904ec4cbb46eee9725696d6c96a933199b6c25651a7ec125d3141c98aee66c309f92ec399a9c2c31352cbf5b899a6a92aae9bde489a6e92b25696d85fa9692a9ea932587151495ee260b5b2d5b2eef64a8c6d196b81c4c5197e4a8cb56cbb89d9c44ed6b7913456ce4b6b644d15cdb6c2ee268de0e661824571f1360c96afe7eab82bdb64d97f1b0a932ecaa4c4e6ecf) (k 8 15 0x13355d4f4ac89a068aa674b1a6bf2924fc4fd5698b64a72c31547cd2156d94551f3d93347dab6b27e83a628a899d2c98d9d13379452d283a2b5120f091b331c196946ca34acbf44f7e172b4a5b512a29fa9f3152766296a4da4a8a7eb0a8aa7994c94b73627eb0aa2a4b651547f1e275952e44b9a598b6489c7ca5a26bb2d264c56eec32269fa4eab96125b5118755186bbd2666293334fd5781b3c44a120974eddcbbaec892eea5998a4aab3367a2adb))))))))))
(br 105
(br 129
(k 8 16 0x37d5f53c8a94e5dd045ba5696a268ddac4fd2b53d0715f89a7b1f9a8c9a6b0c12ac31ad4f8fa5aa0d4c9b92a8f85055b9fa0e8fa2cdf172a75b8b752d07b591f2bab74dd41a985c95a9e8b74acfca9c1c2dd2b1f61ca42dca730e529aa5a95a4289a369bc445bd5fa085c99315364bba789525296d2d139f915504324b34f9415ba9e6f3b27a90a56a981826f30e369dcc4a0a7a98aab214ae9e53d3d29f3b515114ad1bab861cf52b4b63e12a9e95a9590ea753cacd066f0b)
(br 133
(br 78 (k 8 17 0x89365914a45123424a76a88ea4a8f223479408bb8f0bd15ad94b69632cc329cad2ed0a29cb3638b32ecad378cb6156f17b1714197cb44e17253a1c7b27cbd1e472224794a45eb64b92e9291a489364855548d1e5036b1be2e5072b6969e8c34cda190a4c459865590a126a5c54448ee850a23ca5572a09554b54156d6490ac2a0a0e484ca4f4791968a0774ba0ead31cc35a4bd29cea15f2f52d214a5418ab24648f210a8b14ec72cc6d5c8a0a5a46ca43cda436ae5493881c6ca635a9c2a2b2956490b24ca2ecbb92d4865237cbb12af45d9beaf0a23ca1512a5) (br 86 (k 8 18 0xbeab2c91952d504969d459d543ac943264a12eb33a9492e4c92254a0c3429922d9b28b2f48114ab3208a499244a9555172ac9926cc945d9126ca142e164b9324d925c8923c1669244972649b24112c4c4dd2d32465a28eaaa8972bd4a23e83a2d5345cb3a59294c43acf6ea0d26cd2ece574df16661d2eb245c9ea6f1f898df27a95c7c64aaaa0d3e4241d31137b98a74955fbb15e4090ba112e579566194f1f1a65e6b1574f5a51b39161cb8a7b4b14f37468368f45e91b256d492a43a52949be5492b6ad2b2a51be9295653d29545694ca225871a68230cb9aaa542b28d2547530c9f258b327cc3378a5a3e95c1c83a6e95cc44ab05262a68fd244997a48ca4c113e4aa243692a46ae54a22cc347e22bf) (br 100 (k 7 16 0x2e4654940cab32251553986609724993e4f52f57a346198227cc130cb9469b447902489266195e75047916c72ac6d27cb64b9155bcdf25d5e65a9622b2152c19e4283a5c33242550da459ad26a511e499564f88f25c92a82ab27e5e4cd3b5252d50525908ab27e26bd) (br 96 (k 6 13 0x6ca549312648af51120427d152d89523d7a658cb2f5764a4b922a9520e3d91ebf22b2149a940ca2eb652a4082eb64da23e44a551a2057a488d92f53e88acc16ccb24d4a4ed1f165492252aa7) (k 8 17 0xaf2cc2fcab4515f1511b2528a929744947f579b4449262254e57a142242151212f5f62cf2a4a9d8e1e48532d5e11342a243286121d12811b5760fa24cda795a5295249f01f42857cdc5f44d8e895f81763c9bca74493eaf13ecb598bb1765b1121b48b4ac89968254551a8525647a0ecb116935ca9427c895f9669119614ecb578af5f8cb52d662aca52cd729512a5595ed912b6fa3e4cd02c7a5e889265f445cb541164545214c461444f218e559e683790309e52dd598d615a55052da9a23292ee12b220e24ae3653690b259682b4a5b4907f3c85928885968c744926b9528891d42e4ba95234912ac2826144915459291e5225da9497a9e8fa2e814456622495364bf12aa48b2094914a45944a94999871124223d7e934f8266a7a3e934457e47e4297b7c889155ebd)))))
(br 131 (k 8 17 0x4fe43534c5835ad25498df2bd5661ccc4f46fd2cb79be42ae6a5a766692c5c504af486672f14152d3f4ad6eaf98626b4b4f56327b2b0bdbc9925ccce2e1735ed2c324b95ecccaf97c54ac97e4f533266cdaa6a29535967a92d2c9ea972b8b93d2fd59a685262e95a6684a24a5a2e61a6695a765f1f236516565152b92892a2a8fd2cb1a2c32481a5a6c92a2ac1dad5b27a98aab2b296aacce5ea6b64b79bed5b26abb0e2ad2faf925a093f4852f1973d506561275353d1f45d2fb18aea4b3f37d9361d5f5049ea6b2bad84aaca52d7495dbd1525c4a92f8ad066729) (br 111 (k 8 18 0x166bdcbca8a9a5fa92a2a669e93d3266a26b2d4de522ad5b26c751735293a559865b97ebb97d4c9494f4d5452435597cac30cb7a99290d242a24750bd52a9a59aeca797d2ca5a6a97815a9352d2d6b0d7632cc7f29689948a54bd7733665a973f196b30499373fa5af7638f89790e5fa943597eb35d852aec4bd4b1f23e2fd76b39585d972a522465cfe6628a9ea5f2b8ac5d31176a0a2260cada2c8a9ec529725994e56aed2b97ad617ab9c56be4cd114bd154f91f444bb6185b986599971f4cc599514f53352aee2f13) (br 141 (k 7 15 0x5051125a4b666aea6ea0ceca5a5aa0acec35aca4ab298a125ad5db49339695d4566e2ee832f0cb2bede19657dbc5632ce6a587330652c613f856cd525256dec15dc27ce615f6f158c2b313d4d69630cfc28e7e856c8855766611ab95a49da96b4a5e92d656117a6094f5759299d062a0de870fc379ad7f22b2f14a569fc8a94952abc3bafd7717) (br 143 (k 8 17 0x5ba4a4f8f735266afa96c3336495334def6adcbc32d6f19c5dadd2f999336194b5564b3b0f244a5a2c34b58ca5d452b9494b648852eeee2f684cbd294dc4be92acac2a8a529ed2d6325ea5c4c65caed232d2b4ec5393e494a8a139327b6930d2c326963d226196bd2e696730969d833d2d634ed133d8c65faed664ec95a269d9519998419d6e64926255253086159432324a5279655547b4b0932de964bd7b5fec64d656899cc294ba8997ebb6089d96f6f64c659cc4a5b14956e524b2b16a996f29c98b0d65974b9f8b4d2ca5a775112fb983ecbd3b32d3fa5d662b17) (br 139 (br 138 (k 6 11 0x13d4bc97ca45c85c9f44949992494b91779b177675e9295c5616c84af3e9f63d3f65d2c1e54a282895e9b2649725054b94ccc304892f49d6492f5cd35ac935566a33b) (br 153 (k 7 13 0x16f27d5f2bcbf4bc5fa5e4d5753436512fa5ebd553085ba7d771bd2f1fede516ba0ceb7a4ca5b6456a9caaacb5d1e8979bd130fc7f2fd76c113a6cb4a274a72eed932e96ae8d91e85797e97ddd76b32aa25475364c9304a5ae9495055155535308a725e9d3650b3f) (k 8 14 0x25a615a5454fc959cc658cb14aaf95896a94b39da9c2575f27d3f65d2c60a7e52a764fc734ea4c43a26579134ad7e3049d2e45449b468ca96a82b4a96a59eaec4f6565ad514ae264be965d84a93e735753b1844a8f4bb59945194954953525a9e94b9ada4f64ed2b13a652925508924c912ed5a409515853b3525652d510f53b5f66a950915697a4a87925535a8c95825756b125a8965496924953db0d2ca4a22a8cee7ed92d64dade27439a4d962fd764ff3612a57cbf53e6a92b049a8bdb2935596e636692968bb65acc292b9ddd9624b3692a9f3f1121597627c8129cbb6595313765ddcbb49a969662d6b2ec4d525608499f96163d735954926b2d598892ec5da4d4b4bb18a88cba5acc9292a9ab04a88586becba5a965729))) (k 7 13 0x9dade9fccd354dc998cb2dd3d9f93b27b41aba9cae8a525e5a25d3f30d5d8885365d3d5050944442ade9d99cbc4967e9b899d25092132d0b72fe9284a57254c65e4b497adea5cfd379a8a716f335745eb0e22d9151566769b8bf2b264cfe8217a5fae7594dd6917a5fd065f15032a2d2b2772d25a9aa92acd549ab2a84a9b6917b41978ab4ee6ebb))))))))
(br 100
(br 129
(br 154 (k 7 13 0x61aa667cb51553d1b4dc969374ee522675b53e82a4d2c4fcdf9994d4dd3f54d47236ada9ab0d263e24c7b4ed5330db28a9335059f1316e30e76459495c8ea27729364cf5692933d4aa30a3a9d5330e5289a36305779984bab4a329caf67a2adb) (br 138 (k 6 13 0x2e64ccdf9b8c3b6ca4a69296268f5d42d715554514752e52a2da485a76aaa8a8da3f592e6aaaee28d4599a2627e96a7a7e41ca7c8676137215cd4f9b94b2d3475e4addcc51ae73794a3741) (br 162 (k 4 7 0x8599f2d2966da93331b651c9c85cad1f) (br 170 (k 5 10 0x51d374cd2b16196a573b53490a16679b31124265032d5b9fc4e669da6e8593342e5741) (br 186 (k 6 9 0xa590e6dca51346d211614ed278592d49e668887928e83a6e8713aa320edb9492d5f573525694de4275) (br 58 (k 6 13 0x4859e3da174128e6dca511051adcc32973b36e52a394b36e168891347d4b4dd69a494b4b51b44c9bd668225c7d23ec728cad23e8599ece9044cd37a7ae683d245299e839664365) (br 194 (k 5 12 0xb5d955d5a6966d9472958414ea594a268dd644a67647e6f2127694a22b4ae32d) (k 8 19 0x237414446ad3f1e5634ee962bdb729564a08a0a74df1b47d4494153cdf208b32109090e9342ca733cdb28e5216994af279095125051f42d294e8df16d4dd2b94a229309dcccdf9487da0a749da9e95a22a7133a0a23472524b4b215d2144cde21b3d1f28288a92505915b5499091b49d2d6dc2ecaa514e27cdb4e89d99a3e4b5372534b565418592d4851328d9e5956d0af94a4edb44d59444506caacc84ca450cf42d3bb790b3390b4854d2886fca51113b4149a5a18d4fd691e6966dca4a08df209122cb3b21329544a69a33cad23682888a5ab329444506533b13794b6c44e8288a52cf47c90977a59376dc2d4a276a0ca4db242a0c2d1f24289946cf0cf2356da09948bc5089276a0ae6b4a6f65908cf5193349d1b6d94189ed42af4753921678a9a824fd1ccf36e524a494a574123e95a9f21858cf42e2395))))))))
(br 133
(br 82
(br 165 (k 7 13 0x22cdb4cd631171306149d156391622cc74b92222c9f6f9522e53a9313e898f65588b4b49108b27d4f608da972744eb7ca9499671f0ca4888b244a915a4fb7d1b126c725ca654c4ba4c6fccca4957130f85fa4d1320c418f238aacdb1c9534cc6da4d13ab966bd) (br 155 (k 5 8 0x974cd1b1fc49d339e9174957e6d8b397abc15e96afc5fcf4db49a26c7) (br 180 (k 6 12 0x1411be93dcc5ce4fb3253a319593a2a1323ea0d4932d52197476fd8c506425f9b753282a4a8ac883358e7a3592720c976d8b95fa4c225155787d54acc265175e67aa4a8225dbf13) (br 160 (k 6 14 0x1174bd132366595ecf2cc638bd8d89799ea925d5f5b1826395e1f5b55492e92c1c8992183b7c46f1a3793624caf37cb22bcbd088590e8522f4972bc824bd1338912638891053b15) (k 8 17 0xa937c6fa0c51cad6fa4aab1be2fd2641a2699a5c6f92e2fcdba996355cdf4984ed5d6f58c9eb7e265852949545456662a5664f53b25ab363d7c92a7a55e665868a4868e49529a48db44cb09544ce2697267471beadafebcbcb32c0a2ab693b949575756359d3ba493d4a6c2a28a2a776148437d33d0d244bd2e9dca65ba50c737ec6d1b0658666898a91856620cb099f3344cb396e6c47d15485175767a95a4a2ce5e4f66624d5358d1158533a295344c89cce7791226a9a9ea396199911a2854eb245ec33d4cc99d154796e1c90a5aaca524b6925753359d2d5854944e76a7df45e67a4ed47656b2b09115851fa2889c9d2155d45a495754d47524a3ccd1728ac2b7e5b73)))))
(br 138 (k 7 16 0x772bc539063b95e658a4579824115e89252448f2b929eab845abd5732e7a9d8cb55d7d928d9a5a3625eaf2fcb32a4579525918b57e8cc752e824f42be5f414aed22829bcbd4b2fe528d13b52e52b89699e8c3909b436d5e61966548af1053a752d246caf37c4d9be63a9689296899c45795259a094b296d2b3a92b1b415d49bda652bd) (br 146 (k 8 17 0x60aa45594e54982912e4990b341cc1549724c8545ca5a9ba824c8b40bf59b64a7489825c9141f44d60959c284893561d08b329ca9504c25054b949595c5615245fca46a8d099639b260941185614a51a5518e5495e6c97454861609326c8614a51a651294894e6f88dacd5b2370733c8b548652b2a4a5235469d41ecdf29b4a15eb341ccf0d2c15f81a6933330e5e18475908aca5ccf2a4c137e261d43d4a494926c16dab463844cea46ab4b94bb0a0e4794bd1336d21608af9b749292bcd2d614a4a5d060e22c912bc972e566bd) (br 58 (br 162 (k 5 9 0xbd56ccf0e26cacc2caa4598f644ab6679b65fab433d5a9d) (br 186 (k 7 14 0x9325e99c4cc3296aba3606a7d2b5522b4715798eb31667b0bba5d5a6d2260f290abc9125ab0a22d959a249e94951d3b96abe4f6969bd6c2bd7a2254e328fa4e8659574b9f46d54da497a36aca4294c1c2355e4595320d134b9b21b620ab53acf) (k 8 18 0x373bd5756915eb0e05892b4526eeada0e678a931ca22f6d38d22441eb28899958e92a0ad379191c4afa4b6b2b0a22d92b2a4a422b4bdb8a829d05fab4411f4714b8ad2a4a23685797a971b6d22f4bf1f46cab5121f4ad17aaf17ad90d94c8c2548891b4351c51ac75988d2a49722c7d36444d5a549169d678c32fcc72cc5fa5e90abe0f650fe9ba362647faa8b2cb47922d1b15a5eabcd903ca64491c51ac75988b2bcad36456a759e242a4d560fd5149505212829d372bccf77a449491646c95a8912d4dd5a4e9b6cbc502cafcdb5798622eaf5e8890e2972cccf53859485523645e6d2deaa42a892549bea73e86d1245faa4d937d5a282ad4eed46388d3656625a7d165522fcdb579215e93d2fd1336d5a41c7b33c412b53b95))) (k 8 17 0x1665c565274bdb48adad8db83d256114f4e95a134ad5ec844ae0ead99f4113732683ccc999bf4b94ae22973d46ec214fb4cf6b21524895e4e95b2737d5752d11aa9472ab4f19e83aab3317a56b7e422cccf2369995e31d69b795b5a552a59bf65a099436cbf44922364539066dace2fa24592e51a224448f2bd164b92e8a0a24810af598616099e6c9128d328aca223091265368c1106b1aa6998a0ccc4a892e53a2c29e91511505592ce4592e22d3adb061d2465567428f93b2f07b2f6925cafd5a2744493a651121d13a4959c99a2ea0cec17c1d125674ec8a5fab46a13b59d126ca346d0b95f941979b6ad25e6da74ab45)))))
(br 131 (k 7 14 0x47d150be9d0e2928d9b5ae6bd8a336696558979c5252e656b3097a8294ccd66accec9aa2ea085954690d0490dce664d52749499a4b17454d947e9622eaca833d5cd5f24a8ba66a0d2c9294b99a2ea39db2c6f98e9383ea4ca0a74d9998a34f5419db0c4554b9a93d52676186a931cbd1124e97b1530e37ae65f9562bd66cfa0c6c3a94a237412832530d694862a14ac71969da8c9dc9e522768da8d9edb) (br 111 (k 6 12 0x4558699cad17049d4d4730d2b94a669a836d2c99a3e3aa952b4562ecb12e4b49a94b334bc9e94b174e9125389326ac314a44c5d2f8f861cd52f24b176c9414be2b13) (br 137 (br 138 (k 6 11 0x14f2f23693a6ac34945e86f31d35494ee24d122ae9bcec9332e7a5fd0497a8e4be836918692a6e274cb2f68321) (br 108 (k 7 15 0x133a49872f51d3b22f614449da12a3a2f59654adae2a485195661d265e88d553d27e29c8b448ea25c7b594459572f15984d4d5a25c553047b20cb322c755ecd488981425334453bb2857ec244a129d2f66a65175594a92655a15b3b4d6c24ed2f3e9555f732165b0afb3b4bf2225a3eab4bf27761c4af2276b325ccfaca1325) (k 8 15 0x28c51a254d24e6398651b04a515a44a5c9d8658d53b4e84d54165a769d329113043e9729d528970fa26946b31eca50a94b94a9d3a888994a51d5121d4a508bc9d3a63995273d1665193e528a34984f44d49a7cbf4bd8213549b051226a328c152a7c9f93c529bcaa8752968284cbd3b3318e4b95a31c972452614b3d2b4424c226893a95559ea4d8245c32b05125854d565855545aca730cc156e4e5a5378d8a79f95f99cd48491b5553361cbca4a6b174ec7c979521566da74e632cab1963dc9e7e15659aa6362ac891d4a529cb90a0c94a565956a94b8928f69720c65906adc9cdb24b1b6085055a5f89b254d45d08d13552409d41ed5ab69b4368ea9d2daa0a9546cf))) (br 143 (k 5 10 0x13f09aa5ea9365155995f3325e9995f2b0a5a5a7e8a8a9d2eb227f3d4555ecb) (k 8 17 0x1d4a50ad1f4bf2ac9d398c62b546294a359b3c51d9e448e2a7a4a9bccc4dd25a0c548a8bf5ac5b96b54e5f5b22a9b27a5fa2b2b99849ccd152663eb646caf6962825052d4465f3352d599d83a94aa309babd3b5cc369523fcb4929534151916cf0cf4693a3a8ad9aa4ad904d93b41578d24cd7a6cc5424a9e9f4bd6c8a0abcbd3662ab38d91b0a54555e45516365158da7e93cf4295159993c45636456666b2beb7a7e4f89e27e8b46cd74b075499364594b1649b468ad2e53a17c8f33c752754aa30a3a589f1166f99a36876593b46c6c9462ea5e222469b2659eb04949b23aa8a6d14e63896c95b2b319613a51d06766cc558614aa72cc275825296653ccc4cd4b49683290ad295468d91646d3a13c99ac68d9cd5e4be4ecf29606ac38deaf1a47724c57b2c8d98ebd082bc8af44a7682506d294c55b717)))))))
(br 95
(br 133
(br 160
(k 7 15 0x454cf53459a8a98a4b2d24b490eaaf2626782a6ca591b663a250a1648966498a4b2da488937cc7498449bc55aa4df4955ea522aa69152cc6552a449695e428851be9324aaf52a641fd5e429269511722d5e24cab5ac49a95be0b34763d6b12ca554af449545988df2a60e2ed9ead13e4592a63b0220c93224a5126952b55e126a5496922bd694a551595454965a1f4ad194d2c1)
(br 150
(br 97 (k 5 9 0x11b54b3c4ad52b30a3995992f4b954a5c9112edf) (k 8 19 0x2b475194d52146a88952883305722eca956a644188b59a261b17a2b68a6a94a2929695a4ebfadeaface9ba5e3708b59ac689906452a236551988ada49724bd1f183474594ca5916b1a4e2ce366108b49ae6418bb19d5122d66899bc54d3d52cb9aca92a88a931cb9305167d2562ceafa4e9b94ea628eafa6f3133d0615ea53049bcc526292a2c7d2f4ac2a6b2c0a6337599274ad5f4c52f89c94364a9b494bbb95320d1324d82292a9c9c6c95248ada5ed2d664dd1b67c5c4bd765792f4b85af27375bd5f4bd66365292529114b6d4ad8246c1fa373757c9ecbd9e296364a74717645dfcaf0fc6746e63331264d8af29292a4c4992e7b20c56aac9b528b94f549292a524d13126afa269793697b482f6a6b1d1c2f6ce3bb6f3344d2b15649c9e62df))
(br 170 (k 7 14 0x46d25514446c9458fa426669212349ba89ed652117549b1890c7cf25d4798888d2655ea918e1e549116891a55e4f9215251154966bd18e4b97612a99579222bcb35eb5454521b48a49872748533a683ec84a2a7a92d662a67ae45bd4b15f9315244e15662a32512f49d1f35ae749838a925d9ead) (br 155 (k 7 14 0x1691e4d921549131a8913ae96764e4e54696ca91fc3a64304794cdac5da4e24d5ea9d3cacaa298951567262ed4b49f0652caf49ea7250b336ca912689b1e962eef657c5c559766d86f26c56b651f29f112f5671b1321822aaecafa5ca62ccab36cce17b3129729526d64f4a6d2551454a6cc63733) (br 180 (k 6 11 0x2a488a2aa497a8b12f4ad565494adf3042a4c193a5c4a51f4ad2622d1759abc9ea5298a5647d2b68d66c708ab64bd5266249d1fa28b358c4b9bec397852c7c934567a17b314f6534b) (br 185 (k 7 15 0x2c6ba983271aa99a2a549b28b12f5be669722eb7a66af11525d8645d3349b7c8bad66fb1c98a529e8a4a4c832cd132926ca3f832444990b15126a39b6bd469294cd7f2b3135b4ca4c5454cc935248baf51fc8949293932d6a39b68b29367d28a7cc4a8a2f332932947efb4b) (br 190 (k 6 12 0x14f2a6a6aa2c9ad73314d545b2c7aca8fd1c57662a8a53491295454953e668f892a3f27a38a917fa395d4ccdf83a26b3a9ed963cc197ab6d26634b) (br 200 (k 7 14 0xb5a2f3320e8bd455947c98a67451332cd8b47d3130d635668b2f2228fcf4304af93a3ea9d242533d5163e5ad5929493a492925e948bb6b0f28daa35926294a4e936c88ba3e93294db5ed2c9ea8a99898a66d947e9787) (br 210 (k 7 13 0x1be93a2d6314a6d892b7c7b23d265bd66af06593ac6c114959b1c4bd334969294a6224ab2b652932d2c4598eb1894c9d154856f58d8252529a594451d3358d6b36d164c72631cbe54ece5164a365294c696791b26fadeb195e63a66252d947e9787) (k 8 17 0x2bd6f126df31c2e4bd6ca3f4b17a6c87b22515295be4b86fa4cb3578bd36666638c32cc4990a6c9ec911b6bd4569615f272feb5a5f3337cc1b1c52a6661966364f648a2a24cdb5ed2f7222c99a5c45b7c49a6659abcc706f51ca58f90a1bc5d6c87b49a2a24cdb5ed2f5e8d0a96f98e2f4d9a58549b28b1fc5694adf25cc71b2499223da2a5ed2d1a5115eb79be638d9a592916341a977f134bfa2a952b26cc4cac933254699499b0659a2627b653651fa586ca2c97256df166af31c8f90a6c84d44d2548b068a8932ccdb5ed2d1a20c954951329a4a50652efe2549a8992924cbd92a34cb9b24e468fe4cd2eb7ac644cc36f95e638bd11346b649ea531fa58c737c6cd2cbf89a4a8bd9293d89a34cb87))))))))))
(br 141 (k 8 16 0x2672f0d92ed5d4265e3652d4266b3752cc18fe618a9a147b27cc32cc7725cc14b59e55d374b577411862a516598ee24aa915292a2cb996842a2296a82a31ecb39b8a3609112bc2a4b96094753d3767b0b2d27a28cc72ce6f690ee33d0a57d054b5d93328cc317ab33049f9972ed674b27e598b35dcddb226ea9354b92f40cc4b1ee82af3662b1715e608578ee42ab4968eea55d8ad265114b43ba269ba5a88b059edb17aab95e0b9de4894550aa93059e6ca3f07) (br 131 (k 6 12 0x5798e9316b52e2ea9a9a364bd2be5e948932bccfa0894a542926b4b1274149656b324e49a8236666c3182db) (br 143 (k 7 12 0x12f444456965796b0fd4b5548ab7d2f5d91533d871706cb7cc14fd6618e99cbd171be934588b6192f51ca9a8f17133979538bcb5764ccbb31d2f558df31ca9364bb30e97130364896fa55662246b4b5565d9332ac9330d732b) (br 109 (k 6 11 0xa522c4b54abb31c99abc8a83ba5aa55d9153058f131255d91612642a2296852a6b414ccb24caee2657ab4bd) (k 8 18 0x25a3f9269baaa67dac54db237c8b49a2b4b22a67a6c5256651d492e58230454b3c51ad6b39b977a08b33069614697b3eaa2e4d98aaec4d4956c8a91dcd98a8b7498995c5295064a2a224cd9598a521d5263cdc29515a8a22b925a6cc95772b13f998a8cae2a67b0c45d3f51917305164fd564b9be27eb1a4c25926b330c99a6a8b9479792fb49354be5a8b28e9596c9a9865bc579793f8b9ec4bd374453199926a3aac4967e93a6eb7a6630c59982934ce2e26735a3d2db249c18e45a4e8288d1ca0a22ab12596a824de8e2ae672f05047b4994654d114cab48d599aa5c952494d5609114b54b175d82dcabaf8bba39874126e2ee832f8a8992e451b04971b221511549334b4da51ceebb1aa5c9824bdac11aa9399114bc27a2b3349d465daad9f13))))))
(br 85
(br 131 (k 7 14 0x13b3b4bc5257a5cc2c9793342d2f13d2b6cb2132a4aca53a17a3492f2bd529d8a8bd354ad2cc57add1237caf23d260cea91cc8b28c8db0e85abc4850b57d5d9f41037e57294550ba091b4bd9f691beab9159f85cc2d3b36ccba599f5f12f49d3a4494b85a3e8a99f55) (br 111 (k 7 17 0x95a674b2669aa5f3727a112c1ae6835e95a2e6835d98e2aec747d8f5eda35cd532b4bb4989d2ee664c497618c72a632e6661a5c7b0891edaaa4a8a4bd4942da420c5ed4d33a38892a92e56a94a584f6c6a5ae747b3aa64f6664865693cc65a0a8cb6d24beee8915752e5a92a5e99a5d4d456aa28e95b2caf152bb30c52926bd2b6830b) (br 109 (k 6 10 0x56cccbd58c8b49c505125297a96a12bb25a4fb1c518995d8a090a4795ea5a2433d96639e54a4cca5c557b1b) (br 141 (k 8 15 0x5ad211f5094954b26e85a22790cf85e1c495379d947204a54de1614a67c2f0e88a342c31f5dd672b5579d95d425339b91f2f53744617911376c97667a224c53785df42eccf42d324deba84a677312f445095766e4de176923ea39354dd4747e6647ed642e4b2d0a531cbd979359f9338a84d5533f25ca312f3716e52597476789ab961dcbdc7a5663cbca497b474dccf5d9590b3aca673718e6197ac7cbc8ad1e1741) (br 143 (k 6 12 0x5ad330b5a4b592e4d9526973b14eb197663ad7354bc4cd3f9acb453845afaa8de696969471664d95a5c9774b4de4a09b2b6972f32d870b) (k 8 18 0x5dd5d3f4cc24d7a13a44926b72f4b35492217a569669d30d160935495acb22a4994ebd15253b0c5e92653d5d2e24c9d32cc35193d24d15638998ce4ca122f6c72f33d77410a313b3329c9ab653d9f82f50999a74cf27ed928e5eb184be669d366ae6392f25ecf5dcb4c785192f47af8bb25e6e36492c553d5067e4cc63922a74fd2c4f85d97b4157899d059e2826cd5d632bca3b1ebe28f3312d639474b576294cf30cad2f6c62f55e2ccc32f667419784f94c6393e6a973572ec25a92dfd768f266599720ba43a2d8f13d7663cbe9613d67aff3319d4b25ebb126275254b65e4fb1c99abe6f0b13d454365154cebea9d2e6a5ad2533cbb4f65a535714c68e5253d9788531c63973224ad978bd4f8bb3651f4b12f92cb61727))))))
(br 150
(br 65
(k 8 17 0x2e4cf2ecb345945594b3a0a4a5392768d736189bb3d3199c2c67a3e33d4e51d1f9986d90ebb29c30676cf2a73347c4f9aaa9d1c6da9735a789dd3e830323e9996661a5e4852f206b92bccb30e16df10a528a521298e14ca2ecd947ccf3b85dd5ccf49d1fb08bd1146d1547521512194451d467976a59ec4c3288a6a88916491528c12c2a3d6d316154f0a0c0d3347c6cc6d0b37ccb3d19e6fa1649a24d62ed0331d1f11f85c6c6196663a671737d0e24e5cd7657a670b1764d9861ae173b1769998585c6c85b7e5e40cdf4cccb176999b31b5185d93a5e9728927ab0b0ab3283311b251b3c88b04225765cc7b29c895c982a5898c1295b68d)
(br 60
(k 8 15 0x998a736696cb1672b125938b363917505254bd5e4f52f99c2c29d2585a6695c7c25f0b52d665654b6593651c6c85b7c5c97a538f6678c1658a937c913049d33d6651c4c274d52658e598a71f5725e8891158218289d04b929c4f67c0c5ea124c982db252538cb67941494b5a4b472af4b2af3326692cde1629d251673397892c2e4e147b5a4b0b4bd338f899932a0a4b0b28e36252c146db613f034bc52c895e90322c736394b4cd730b6f84794e6c96624cb344af437ca75290a92ae4cf14a92b062697)
(br 55
(br 75 (k 7 14 0xcf08b49541598b3d99572cd3133c6da7b3799899cf499cbd2136d41b98a92e5870b12559844acd4e39b662e586b9c7c679b619e65d7ca4d5d334de164cd1b49cc38885c97b5f5fd3730e762f484aecdb30e5e4bd7f57ccfa0c4c4cc9b52e5ea38b9354c730e16df166639964dccb19e61a9c539ec911ab41282411964f9e9294ed0b57cdf4dd1f9091f53d374393b898c12f5b703) (k 8 19 0x11740d0b252c4a956f4ecb90c9da581dabaaca873154912f916d5213550cb3f98e4597649ccfc888b51d332ee3e51d338d8a4abe4cacc931133333e2e22e61a3eb342c896f9ac5991260a6230d3349d1f46cdf40c419edd48594761a4e6fa361ad638bd9c8198698881cec9dc9d1b2171f37c8dc5e7b591378196661a6695a4e4f6360d70b51e3e6f93d8b93c2ff4785a9e9b90b52e5642e3614e92c2e3e40cc36f85d94e65ccc548e64598eb38ba1c26e16398458fa8b94ea0a4b0b5990b14d1b9d8bb2de57a22b31830b998c1619bf2f14e31c105aaa9274bd2e5662f45e9d4d544854ab6a4b42bb14ecb31d4a57cc34454198832c5c7b29c5da3681ced4167c4c5d9226098e4e97adb))
(br 50
(br 75 (k 7 16 0xa0861a5ea92648999aa2276c34bdb224e88a82cb30d9e28252cbd77134a461d339ac7c38a6e898bb3e99644c7324d4e364bd2a4439b787618cf2969eaab3751c94cbe662a45697ad9928ada8eb4d948525f45496830b18e619662a4ad4bccb2ccc389b7c4f52136e522ecdf2f4b25049eda42cd5a6ae653231cd530cbdac853af4d54484999e61a965d0c64f99e6b19e8fc4d5303) (k 8 16 0x12922499365090c32f90b37d03539299b8a9124d9658a95a529424833d2d6a3a62848939ea23750d965ab653a6e296976728aaa94b2970b1966aa971b18e5d97b0335d645285f167379e93c31cbb85a6e9fa6652e5616661c2d2b4ce3e59d4b8d8694a511818ad295be8707328292accc34ce162ecc39d94b4de372f1b2848894fd31ac92fd08bbc7afa109495526cc5c3ec2c92d052627aa0aa4c12aa9d364ba2b4bd4ccc1366220c7b293aa95a48952c4c34a12db))
(br 45 (k 8 18 0x268fa5ce4c5ccec8b0c39e90345d0b49955215252e89333d175291b8889329511c88498bb4bba90345d0b46eb26b1bea58e651d5f33e0661888b0eb287216999861cc7b30e36599bf2f1964ed5f53d3781a5e40e4e959be14a2e8f6cf36636a31260912f49d3a90a92a4e2e2e96545d4a112a71ec9155d372aa2e94a92c5eb22a4b93667645c85d5c99cfe8217451916a59788b9be61aed3336623130b234a12db06da79b626a6da8f4f99abe28d4b4f67e9b93f27f115049d9b68897757898cf0ea92b653d978db26a88c4e4e5791330d2f6f89ac0d334bc2965f138f8898e649a9c818c63993649b7c89a074108f8d26dc4d5a36ec22b7464dc9457a5e6747f36eee6793798ccc5497a5cb0e1614167a6f0347c819870b06928caf67ab22cb6e3697) (br 40 (k 8 18 0x4445d0df9ea946fa06a32fa52a231336c30cbea49965c93346cbb37e5e13a7511485354a0a5648a962645d0344d46425b7730df40c5d9e8c3b38d92670b5053b446269792b44d46425b75f2629f925ac931a384e95aca84a526aa209d5454948528d262e9292e5574ac915285dd25096dd2c8b9174c72a14c894f52b148db2288da566dc5d03a78a5215312254f134c23e9171ed0327d2951d2f6fa4a44d2984cdc679762229aa5e44ccc5c986cf186bb24ad989a3e0b39789e8f93e4799e8b15a21512610934cd4a429f42a55ac28b34dac3252ca42a8a92d04c38584f98697c4c23f1352d2f5e9aa6397261c2dbe0bb2f4b3b5a2c45133449842e6667d2969da234f13da3a9f4130c3db7e0697) (br 35 (k 8 19 0x514452166fa9499996859768f87b4ad4b8d94b2160642d47445be5ac9329511c89ac49a8e08a5d245579edd45290347d1b42cdf35d64114ba52a964f16661a16ac987819be37ebe1745992ca5a5a1c29d962160693a5645cc36f8cf274d98da8c2cd634ce16519868f9734de366fcbc85892c5d26214d5496b2494ba224a9528cf57d374fe7637c5dd5d3fa09372965e4cc6faecd921623130d24c93a849821656952b6c32d9e282b312752d3792916a0d4d730d5609962bd7667cccc38597321c92d4e3e0f68590f4b0ea229aaa0cf42a9aa42a8c2f5553a90a6ac8432cbd56982db8190330d2f10ea5a5e999870b6f8549f499ae4711762c8e2494855c9dc3b8d62f96653ea4a893b3be143e8e36126a3a90a890cb2ec53ae54a3acf62697) (br 30 (k 8 18 0x514451d4a344cdb02cb54759e93bac90322cdf244c13662697913519b75f05ca4c5d598b9449293667e988d5115826dd2c40cdf358b340d0e1831749d035191b24b0b37e5e1d49ea56d5216266dcdc53d219daeea58cf2bece4cd29af95952d3d9f8a79b865d7c3f63c4f27caf24243d5c9994e92cde1629d2528f3330e5e42e4e2d664e4a61c2cb5a8e61cbd354ce3e2bc65a4ecf47c3a90a6aa4b0b8d8ad26492b05b647d2f172618d54bed22b6630b6f8c12a4bd0945515a9da5ea0ac32511285152754f62697) (br 25 (br 75 (k 8 16 0x33c1b7255aea65385e9732f2bc7f4c49bb3e6636c87598db1b67f2bd261f4b933d870b11664d2f928b31cd4e61c7c226b247d4fa58a75067a2783da833d2e8bb29ccf2cd462f42b33ba7a82a5554d590867aeccb31cc314a9bb04bd6dc0c8f96661a5e2f4c730e16df1b2369525c89f054991a55a5e8bd129351665d9bead2f4aa109216a965976ad0695688f44af4ea2666fae4a0a169eb8b492a54a5242ecb356d2d3313e9fcec56b0b2f5064b13) (k 8 18 0x25e43c2cdb37c998e66f889366c22ca13132c22c93a63c0c8ba2697c7c6f9b6818d9b098e8fa1355326c2a629f93f4c6b2be931a39252e86f9ac4fd313aa76a092b929ab1328d264a52f13151d270b528991a5096dd2c47d098990e979b651925207471253562651a4ca3a1697a9481b6e97af0af37e1621cdb81a3e89898dac81d654722651a4c94a5e85a9484b6e979b0c39e93bac8c3899466d9314fc98d65a11742ea4b7d10325d1ca536e97871b688a92849634cc9337d0336e8a152bb364c727449af4cf36cea112a7264df4246fd3c9b4adaa2bd3353cdf529594c50992cdc4f6166fa3e8d86b61488d562e4f6ea37d1b45ece37d17ac90b45e5e09d49a22751524cb546798ea58986ac5d03518c1295b773)) (br 75 (k 8 16 0x4ccbb196cf13f1772f4de6617261cfd272673767aa21872f4444997a61cd5256c8a512f52d067b1314a4cd9561cc39ac7c9b4a43556651d2f57c9f33d162ccfa19f131cc899b6935393715e2ccdb97ddc2bd4a6ab04b9b46898db9bb3c5bcafa3cc6662665d9131fc87499b659ab4c49526ce142a4b38991f439b7611b259a6e4a29485515252e699d1e820eaa9304552147127a43ae5870b0c327d2f8987b21c6b174d52bc8990e90a4c39b1c99a8e8fb2c9b17aa0b0e16df0df498f619e61a9c911864f105419e94f4fd1b4dc4da6f591969be7d912b37527e9ba3ea7d2c48a833d438ad13b3d94137d3ea50b9565895a6ca2e5895a70a8521755172d5908c327ecf17688d4d3b5062624c30e9e2f91ebb0f6a733d4629c2b53294aec4eb2cc730c4caaac12f5b703) (k 8 17 0x63c2d2b25e2cdb72737c85a666c99f1327a97a271f14fa0a57030b8b4297a834936425ca509b58895dd3f4c6b24fd31a39175053b22e85a066f9ac92974a3498495645927a56a56b92a449a254a164991a5096dd2c95a3e818cf89a5e519b629437d26aca8e529ad2f17217d665d23681a8c84b6e977326652e761ac87858a34254b95892c2e5e93853a4b0b4ce3e0cf5196699c5e365aca598e9fc5c98a23332669ec26262571722e4fc4d2f6f93353cdf8186798e5e96469265b737)))))))))))
(k 8 18 0x5197641dcc2f576b309952682a6a8f3305ed3c9f14eaf17b2f554a594bb5a5e8de8ca592a505365692f9ee4d6617a6cd2d3d418930f2b4a9e7d51c9895794d0493a66e615ab326c4d9776715a2f5124da9edb24e8acf4a7d2e664a54b55547a9c2c2bd661e526ca8b3c389eacd4e64c9b54e4b1f1725e9465d8b92f4bb36c5c9526097ba9448bd33cc12a45e977733289d99e6da5ea76545c94b53dad5d4270a33d0b36c29d0960b2c36c93609b2b30a732c655a499529b2bb2ba4c92a99ae67a27e97a9cb321697d748da7f412622caaaaa499a0a23334255b13182469664a74a90a36c8ad2aaa1646d3549d154869e28e9daec8da4f0b3651f26289a435d4c894d1d5b24c94c2cbb15a599767d08f4c5135da1699a08931969f15e5e996db2be57a9f0b9987b23f0b09b5e98ea7b6d4f0309f8195389a5edf)))))))
  · exact (br 95
(br 111
(br 133
(br 93
(k 8 18 0x16328f5118914985684aa0ca771b52b56951485595268e51d17c9cb4d3504548eaa286a229722a493429aa5cc54d1d5d528c9294d32888525a57aa269a94d52f83a926851f4d50b9a3852ae9a63aa94da152853544b54b34c52aea94f7691294cd2fa58a11148d15265356aaa0d34978a8c94bba9f7f085494c95094a6adb495ae68e53d334bcee4452d51d1f539734ad132271f638a7e8d5325a831737344e4f231b2a48a5beb224bd2752d4253d2752ed269949a094b54d455243aa8a4286d36d4a295ab4796cc42bd12508a14c9230be3b8daaf5c9aa12546abca164961325294c5b315)
(br 86
(br 152 (k 6 11 0x5d4165b24c952184692a6fa1153d2974a652faca97a565253a90a644b95268a0b2b9124991b4db52cb4526fa2f722510d99285ec9545a4a26a114a4292d92979a2ad741) (k 8 17 0x14732452cc621953458d6db22e94a4aa794fa3a3e9334c4b4af2552658d7f6987f2446d2555624c36aaca334f0aa5504aaa9630cab34f0ea08d2a989334ca32ad121dd910ed132e46ca54a91a94910a4aae513219132e4952885f21549514b9254da28ca2a4cd34b8ab52cfc618d631891499b64a5a622cc32acdb438db60cab34cae30cab34cce44c952e4499b6489a7774b89faf497e04bba5f2d1164bc7c45a5b975394b4f44ad72bcb12bed449294ebfd04b9a9f2114ea0d668e1b2accb54517a9fc852993c8c55483254b95664292955a288d195555f4db286a2297334f52533f2727eaaafaa1c7e9250d3d1d4a55d52548e525548529d492949549492e7c4aa4b9562c91d6492d168307))
(br 100
(k 8 16 0xd92ca346917a89244364b9469225091241eca55142585594a64652ca5d060f2515e2f572449224c825509592a9592ec5424ca7449423646131c911fca9469948a9b42451224467509521263d9462253645a9c2254e8a93491865baa2b1315245a0c8a92e44c951a751326193609b44abd11519565e86d22465489556156551525548a0c9429e831515542cd093539425593f2530748cca22c25c83459268f849cfd07b2a9ca13a92341e4a7d2921fcbd969425792d15e9fa5b4512d3e8f27f498a731ca9558b922546126c72a536a5)
(br 149
(k 8 17 0xa8a625453f99a874731ec0dac57942a515e4c9426cb6c9fc446dad6a6a7e36e421873f88d545456159f1e486caa6b02889215c551446ab7d24e61a26aadcc4853fa1883b1aa62556529c3794a88a0c4b5183aa5586898b6d1d6b36d11aada467d27a3a8a514ab52947185a3b4a85156a549ca3d16622266194a55d7d5551459e6290d1e7f2d27e88a5a8f8b4e7d6129c5c94eb0cc44b5514473e97a7f6d0a3a89b645d3e8e1b75158d454860e1b244a84a7226a31ecdb2ad8f2306d5292a284a30d6af838a1254ee30ca528ece10ea1334b92954e5a4a54a62ed32d233450a8e32a96ca31254ad2a1b98bfa4ab28d74714ac0a9c4a94b0745d5e31c9fa62b9aca2ad137928a92acaa91b52a68ab2aff694a57a4fd232caa2da65b41)
(br 72
(k 8 18 0xa6a0f4b14f94a92a8d7c92d049394f2311a58521d2921be951566965097926559a0a934708d5f5412a6f24c9116c8a0de551264d91069294f29b1f4c48e52ac8a15dc7b2254d29573a4949a097d6948d504a15268fc514257ec6d2b22c3afab99a64d8448ca4a8b250a9285149b19bc9ba0edc2a3a35b52591a9645682225875f5735052524b23143071123292a50a94ac9326cc56c7a92a229507a5b0e69afa49ee64968229d279192724a90c8c8ad054ba3e6c50a9256696a097350492c8c949b24cab315142a5b1e344cd47a6a2a4ce0e9f927b99474fd4da093f565412f2ac9b3479192369dfc28d7a5399a4fd2744d1f51525545116c88d3545d254bda4ab21063d92a4d99c312bc5590e928f64497a3aa2d5236ca925c651653355107455aa28d9a365492ad7a44c49e0ea6d254371)
(br 65
(br 170
(k 6 12 0x29689cbd1727b1f4b52724296a4e7b25eb1a4e99d345ed4b22cdba386caf4b93364f2319a6d8891e4d95e86ca3f2328b471bd53070bd5c99a4c9b315)
(br 184 (k 4 6 0x12acd0af6c8f22caf4918bd29e8eb9) (br 191 (k 5 9 0x6bd6f49d6745ca0abeb4a4ea5c1c93c8c5052d2f84f4b58f54c8b36e465055f52e0f47) (br 198 (k 6 8 0xaf29cb917253af42892e83aa44994ea5085529b2db1418392729e468a8a92e4a21dca72bc668925790a2ca4d4b63) (br 205 (k 6 10 0x6948a94a8d6457d5cc90a3e97a536917362d1f50e8e63d1f50e0e93c8c558b29e54a4c9495955248d9b4120ed3) (br 212 (k 6 16 0x13d672469698d170c34b94e8b36c938d52569a92b0a1ec3510e621b74749e46235912537d5a541839238a88928c7736d591f4955252916449264b92a54b63) (br 219 (k 5 9 0x57d0a37a3f2745d0748c9690a4da3e29d2568d431bd1f9191f5060f47) (br 226 (k 6 13 0x11b5f262a4e9498a4f7d24f7361ca8ab34b08b36e6291cb48a99b41252a89516bd1553465be8acd2cf25251a69846a154b47e4624f3148e5a10aa53368363) (k 8 16 0x83a14839bca694a83a634b34c4c95266d052d20e93c8c49d1741ebe4be9623f0749e46a0a5a591153f92d6c9b625ab9c9e46498a9538b9164a95281453a2e8394da59a69688fc1d27918f454907529734b527988bd264d98a8b9a3f0749e46750c621c571ac931f8672830721d1a22d17a18bd2a4a5538a5365b62468d1e58726290a937d2a2acd2d4114ac2cb4b250c3f234db29ca8a829ea2a59028d1b168facfa534b7361c4a9aa669537d14e8aa349391f585a391da4baaa2c7b0f4b0d59894391cb47a5b4a71b28fae6a1c8c4394f31296a0c1c5e9b3153ad1cc3a5e8f91fb39158ba4e153418390749e4625d0749c51b46459b72323eb9b0f4b2a29096729e632d0b4952855854b5eaca96d068fd3)))))))))
(br 58 (k 8 18 0x2546aabd2529c2555e53b344aa4a5385951af4227121e489b4915605696ca84969070ed252544d14459225164d883c9586a92623657a32a2aa08cd146bd1b65e8da36d2aa113651a96da24c9b25a50b6c8b538d930ca3089459464daa444936518c254a94a8a8254a864b47145506da48d4b4874649d1f538a9294a19282255e4d94254a543b153132828aa9c54c96ab9b0bd504be5b5414a8d5595152954e9287936453a64851b2a112a50af45a6264aa4aa9aae345794f2bd43518a9358a7458992a4a1618a5264d9285b62a444a0eb997a45569545b288a5490a2e92a5b8720e8a9feab7f09544daa5384aabc8566857a545914689b657a51c6d8b23b92a36a64d950dc4be92529eb2a893f48e825b5a34b45492d5054a50c9448ca344a2a52a9e8f63) (k 5 9 0x5318ca724e2f92318cfe3594eab06ba1a66538c69b0bd2bd4a6cb6c5097a49552308fec3))))))))
(br 137
(br 138 (k 7 13 0x1935330c87ac664a6d2b2ec24d4a2b2b29e4d95e992db0914aa1e64b3ab89434d447eaa64cfd165ccd955e561fc9ea56a9aaf715d8d96dc8cc1a664494e24ca71fd1630cb64d849d8c48a6ebd43c44b25b60ff2336d774110a324b75088b3257a294c91325c992d91a6aac7c6daf6b2284d92f6632f) (br 108 (k 8 13 0xdb0db52d5b2d47d330d55b9b64ad86b326e93cc4325873f0d5a492d1e50922d2e2ed49425661937b2b58b22d2b9f9374f6632f12b244bb599553252e4ae7e4b4bb98c44968db4dd4b4ac4ca5e6aaed660a2b33d92e52c7b9fc5c4192264a1e49d4f4452f4c7364f53fc587b22ec312256acc3d9666a8ee960d3511fc49cf58329c61c7d161fc5393731edea330e561fc4b55a539436f60d7926b3d6d9251268512697ab43fa5e3a90a8d13248b557723) (k 8 15 0x2b4b72828ba946d98688d34b34c53f116af8f629a9887b9992f5f51933498488c94ba6aa51169aab4a0a6a888c9a6ccd316d86dcb4931b71191923a8a9c2e4aa568569432325ea0da5313a94924d114b585529119a9aa49535132752148ba46a511298a46ad24663ae6a24d49348ca161d530bb8f67f5c6469aaa751b78a554cb4cbc2a3174454a97ddc4952d8ba6a8887f49aa65265eb3536ca1414bd4adb26eb328288a4d31096a96ef1799aec1ed66324694bd6343d3645d4d4444b9eca596c2554211b234fc895689559a2c9b4982b50f45dac9b2d2a6a4687d2cfe48d4e1526a94ab4c5d3553452cfe4d6e32312596a9a99a92848539ec872a887568774dcc7b9cbd771f)))
(br 131 (k 8 16 0x4da96366571757c0d549513294d515143afa66a795aac0c96c94e7bbd83daa6d915ea7958d92f533a5845af4a12bc49512a595f1f4f5331ac63a3e99a4c508c78f91f4cd7aa755844ada92c7d291253d92b6ab65672322ea6a6a24e525552b43e2a15a9592717535298f94e22ca5c7c9329e46d30bd286469aa4295acaa48a121535294539d4a3a92538a7919fcb1a4e52524568a752ca6a229c935267a10a4a88d54c7b509925e95149531569672317a56ca5b228ea526cb350d2b264c93662adb1925ac9b36d2616f9989ed1c93458b9b598b3589edbca19731f51e5624aa12f5b723256649b699c5db2c3) (br 143 (br 105 (k 6 11 0x14e9b8af230ee6f12241ae222d5a2cd239592b8a87b5dc5c2b9163b88b4b94e22c296c6b8aab4b26cbb8ba4c43d169998b53e56a5adca593695a2ac3) (br 97 (k 6 10 0x3252512987a96255252e56b2ae4627e8adb491a54b995b648a85b92e59d2d6b28e41aae4648d152ce567f04bc5d27534929064ac8e969993693) (br 145 (k 8 19 0x77354990a72844b3b9ec1fd4a5694e4ca1c1b54a5783fa34612254e4c98c53cf69794a354995d44b1cd4e50b1c4950faca22848871ecfe2e67bbbaa6093594465ea912a3fb2e63a6e5b94e32ea895165d2a574dc4bd06c719c1cd8e4aa9ec651d2f65d3714e5ba6e73c582252a5719d3731cb7cf864a1e5712a369ceee2a69fc941da0ca7266bd1476c94e9531d0e24a41d1c5717a870c63997b3729c43b1c9620d2b1acbb57aac4c8ad2a4a71450e50d2f0ec96234de2e52529cf631c7319d575dc56adc928fe5da1c41aee3da9caf5592e8b0ad13483468f66a820d2aa595cb705dd8cc911b1c2baa64b2bc2b4d28755a4c5d99f53c8b8ce3358f632bd0622f6367d7753c372bd2a2ae5b98e7b1263398e337454d62ebb52c35757bb8ce63aae4a0cda368a978febb5acbb8ce56aae6eb3) (k 6 11 0x1112da4a92944888a270a58d434cd4e43d2d52a2a9f855a4e5bb6a954b5672b14a5c92f51e9a8a94e5990f2cd4d45666bb)))) (br 145 (k 8 15 0x36c1fe56d32cc6d8f43555358cc395a9628ecb8fec34592b3d8a12f49920c46a5a45ab4b76d92b2b566d918b458bd294c96d83faaea3d452995c544a4d362d6b4593720cf6a5a4cb1a965853552eae504d554e8e08749e5a84916832e496c96fecb8d55c4a9d1686444556eeb5e04889fe6ebb050c9ac2cb455d2da7a5631ee7515d855a566daf4559b7578a9739994f2f58f55ca79b72d25b8b22ec7aaf2b948952f496aa52b266a9a8695aac5c94eb8a5e55952bb1062b4ab928a14ab6db30f) (k 8 17 0x12d54454ca5089b49b36353531948a5535315d94d4c6665cc5ed8e2adb2668ab0c262a6a2ad924d87430bb24e524be2a535154c666a1b4ca59364b4b92a433737bbacd155d89b52c1a5263fa1f29052a87294ccda458a11ecd559aec43d36458a15dc55a61664dd0d3309ba18f699c558650d3d51c28f434b94b59b6452967292aa5d9326c993150d90f24c992a52cc52aeeee324d94a62b336dc5c9488a8f7291a48d6d86dca4d94556e1b6519565d9b329a9915618ab8c3a6a62a5ca5099782f5132925ebb4b5934c682284912b4b925a519851fdab2ed66d91773d1435d947471aa2ed67294cc42569a88b48eb5d2b4569fe522ee8e99a9450d6d2af45606a226ea3e1ca39fd2f94c562e9fcac95a96a3a864be66266db30e5217624ad959a2b2b4ccc34fe2f27))))))
(br 109
(br 131
(br 96 (k 6 15 0x12924a8a8aa25d660d53e568c9164ad5291549d2a294952b73a34c9731d0fc785545484a9495c0843f3e5f08d8b58c67a5273b992714a4ac2d29a4a4c5b96227cb14a894c948b45d5a27d1ad9) (k 8 15 0xe6a6a6a932842a284a4d439590f326472903749c9b4994329850b24c691c2c2648f50a933d19219c8b46d7b15149252ad24495428854f6ae2442565267ab49b097568baa749929095448853ca1294a4c4a95a94884a527342d5c4a479429a56242cb110a56ca50f50830a2e45a249bd256910a27ade4bca4aaa5687c557ad314958e4e1928a9fd6f29e962972734e8627b099592b50d372ba4acc49bc958d60c58e8aaa887d4ccf92d44a2aba4acf646151a5c8d6345498a929bc3d2b46e8e1425e99256c9421551338fe27d8e4ba64a5a3691a8697a2cc38586992e63cdd2518f2f2a25464b2b8b85755ad31494ad37a994791c3c5e992c70f284c9e52d9))
(br 135
(br 103 (k 7 12 0x591948909344ab44989a42a648daae4a65ab11324693e3db24568612ec9755cee252a51a4b12b48d1365a5fd1325526c108988599a7c9356849ab52a4d96e15a449573ca14935295726d2d58b4c195510ca7d4c8850a5122c49f45d1a07a9891ab14a5174a91545c7d4d44f8ca9560992176535749aa52371599aa6291a52253494dd319998494a467d1064bc5c3d90e4ba655ad9) (br 138 (k 7 14 0x1263ba94972ec91254991175712a4cd2552abc5e529ab8ca55d4a1335746b0211a93b28954a4a557b044ad2945d35b0882989172c8a6cbd354c5324c48d60b64529b2c91625b845a255e489334b8a6a6b594c5b245d8ebd) (br 108 (k 8 18 0x2de26a5aa7650a184cd497a6e49551a59494b5615753753d5154e66c2a5c59e6a4bd37544a5aa72549d2d4bb0b470ad25692928b4a7cb10c245aa2b4ab66ac126e929792d3519a8b7c4e8e99cc4a3a6642aca95a6e3029520d3712b492f66b4d0c34cd2b9885ea1450a569a13e4d95e58a5583292a224ead23495608c32ef334bc5c4cd294c6fec8899a973151d510ca3c94335266a3a5ea8d552a4ad3126a98ca4b1aaaa9ccc98aaaaea9f471ab4aceea9d464a4d5474c62723) (k 8 19 0x282c14c4d304aab49b295831724a2bca130612458fa2bcd312ac1498a52b42552634a5ac115691b1cc21f450a1523359233a8af32497304ff290a2c8d4d448d28498254d2eaea962f52d26eaf3068e18ebd55cc12ba2a77346d4f4de8eafbc94151c9125cc1b78c1536ca34caf25cc14c45095e96c8e5248d31127bf93192a6eaf15e96b0666b1089aa74948d7355cb0913a0a633344850a2485268a54cd234c4ea265095656252426ad6a5a665b63c2f21c44942268eac9c69732e6abd1f061824c95b4955c56abc85bc96b57541424bb92fa6ac2a0a6291ccede29b135cd5312b5cc531ed2fbb89730517c9941a6cceca2468be245793226583792828bda492a622be4648d3196d6450c24b4a6349a896925c3eb054d4c44250b4b03ba6a633348e52bb))))
(br 133
(br 147 (k 7 15 0x12a5897a5690a671627f137c3a5a971b288949b194b4dd238d8b1ba9492271145892d4d2344d374ae5abb069364ad329374b4d9929252c4fa8a87f5294925c9322d2ac10936ecc3554b3bf97f29c95b48539677f256462c6a9d572e29d17c5a5a958599277f69d1b9babc296aadfd269bb0622b554b53789a46c7) (br 139 (k 7 14 0x2c6a1a9696ca5455855917652d490fea7d45614bddc4dd554acea418a15d99246c97126af34d4b6912e14296d2d1b5d8ad1eda646cbb57acc568b1264698a28d929255268a4b5492bd4a4ab0413247a94c12555e4286090a2d8ee57a96ca5a5293257a6cc5425abb5288da5d5a649822cdb2cf) (br 103 (k 6 10 0x14ad330429c9f59c60d3ca569a5d1b18b12d8987692ddd2e4389753ecebb0c12272d5d8c5aec978d84f1623cd55a737) (br 155 (k 7 14 0xa2951514a6979494458229d259692d25b6fc38aea4a53ddc60e7d4fa5aeca3aaa3d9435fd6b5dccc47afe978de5385b18cb328eaad0cbf8fc959ee661234aebac3af29953cbfccedeaf1232eebab5a82bd843aec96c4f0e17743a5b1c609134f9224cd4b5255a4b533496aa505115456f22b3395b4c63891aff4f62c8714a92abd7612caf18257dfd5a62caf53d9248c934ce8f1b) (k 8 16 0x25ab7a63435cc4b686b9d8c4ae4a4a94f2327ab1adf130294ef77292968af475d8bb22d8210689e2c6c977334b8c38d94714a8516da3a4b152ec958dc99a4a5d93330e8e6724aa086e570b3a49861d92a9289546f169757977187676982be8689acf330c357d8c5294258b4d4e58cbb163a190c5312b4aa8253a4b2325b130a79593ed3638a1b2e919a61d9664d98697125b1a4669b1ca718f7fa5cbcb19478d94d4a5499988db0eaaa6697698d1a9253906c3a5e974f)))))
(br 137
(br 99 (k 7 16 0x11714225ca16488514d7a1091a6468bd5c42d053729a98af4a158927470ce4b5633d11a2ca8d5096224c9919d2d528a122cb1428b2a9296a94b1a6ea6a86a2bb0ab25446a86d226a92cbc532149b99e46496622ac9b60b64294c114ac9214bda0a6a2ae98ac4c1324acb64bd97a4f15) (br 105 (k 7 15 0x5054d48c2b4bb5548a179662f555a685692a529436f15c52e1da74554e29d334556f2f0d99ea9a99d5c97a9a9aa2233d15a087d2989528563454bb4ad4e2934199cdc60c7f1625094abb29ea22c4a7366ca212bb364a79e84bab4bb10aa56785697695ddc5db3e6717) (br 108 (k 7 19 0x26e1e455247093052d9392745c9e432f264967930c114e6793dec0a733c9ef649c9ec9dbc5bd3d9692f54d47444ce5b28e8b9269b9094dd2d93ade73191356c9e1d7d1836948d2d939fc92a2e4ac833f8979fcb61d49aa8e96c94cf632f26490e49a2c196aa5564a9aa2a2c4a116f22e5e29ab4ea223551d515468a3c8d374550abb22e51c8b45d2faf92f51d15aaa6f3325a9ea6e4b53797a8e4de231b) (k 7 15 0x295250e6278ce3f86924d2d4452e4b64ecf125296ae96ac44bcc9abc545296960848a9cc127cab295920a289424264b2849122891aa52b50a075aaa82ad3242f8eaa8a4aa52d21448d5293285a48dc89b2f30ea9c9c45a13232668da63370ab9bd45422833749c306aaa0a6f1749969325092b2a9a46a0cf467a5f6f10997a2e9bccc2662e9bd465a284c12923aab53521622bb))))
(br 145 (k 8 14 0x364bb2668a8956ccbc4cd7618222499b1aeea22be8e1f533495b22bd795a4c92f4d98acdc53c7d30d096ca8e8ac9c5d9b242a5a88b3c24483469973b92b5fcad3265208d49d5e60ac68e2bd734b5119e856ac66631c9125c63d453d4cc94a7a99b4d4e14a9592964abcd315ec18a8d34cc2155a95992a71625995a4ba8e22d4e830b14888d56a562cd0695252a8c945bcddb22c54115ad3678569924c90a509b2364c996c94235b2268ad428a54ae5a88a0c235435042e1f841ab4a5284f63fa9c579b28888d4a4ad3651160cdd7717) (br 147 (k 6 10 0xa3d2c6ca2a67d7d2d2bea5a5b2f2f292cdc2647d30db31114ea49154ac95ccebe22b4330d634ceaa4a53d51c6ca54a749426d26964a54714e92cae5b17) (br 149 (k 7 12 0x4ce22a38a3da6828acdca3a2b2f25258d4b46c94b4ca8a7ad910653aeed2266a5bb93316d5fd06929339baec5da665bb4c5dabd66265091263fb652951c9bccc529119bafe2692992aed823045ede499364309326cda499a6ea3a97293262b17) (br 139 (k 8 16 0x8ab2425337bdaec4a6a2a2aba8ab4c495a79322aa3955524d9a8a7a326535725a4d6a250e7a2d2bb326528a85dae2aab4cc3b38a4ab3553266ea3d2c69929ab8c955547a5dccaeaa266cc95c49bcf5510875d9932951e976b14f4df4e455474b72653ed629e5e24a29351365474566e94a5ebb2524a6a22ee2ad332a9ba6a9788594abc4bed2bb982c7a1d8c969379e841da4c1a39374bc5692a4c96ec12965dacdb212d4d6a29ea8f935889350c1fc735d8f2b309bd3d5ad3678a5a7a9bd1c911624c9826caec5eb262b1b15a4a8b8b034359d370d3569837f2bb6325a283435fe6ebb14e26a6ec9bb8ad32439aed9e1b2b3294c1325675fc458e66195ead51c5794ebbc9864d05712aa5dd862b33) (k 7 14 0xa38b1bca4a51c5da8e5e8bd64c54b122b311934da0cdc62d63a0a9a18ba0aed2d4dc973668ecf0b19ba6226ebb22c851269734d9f4f14f4ce6f1122a455672dd472f89f2b4cf51d2a364c351d3316ea3b16cfa494730d1541867acc8334e6f2f)))))))))
(br 105
(br 131
(br 135 (k 7 15 0x9aa5f5331cae9352952f2de664cec77b2a6a0d0c13cbd31d372327e2dd23bd98e6b097d0c5ea3eaba86aec8ef68b2a6a0a8610e9b1acaea2e478b03593645ccd574fe520b9a4a4b334de6a988aeade66cce5e2ae8b1ae46a1dac4d586a089aa9b2929c84c7cd9918a9a8291e456e4a51597cac618c38f84f24aa2d4d9e33c4c686d99197a246a9ccccfa098f1b) (br 149 (k 8 14 0x13d4551f27abbca54d253532d28a9720a39128449a34afaef7d12653da652c31511a6f258d6d51572545b24f4454cda2adb51b494b574b2ad73d0a75fe673584866d0d5d4d4336a2aecdd3d94c5c578a5ac2a8d14bcb1aa8cc54d6c8abaa7374d490d0d4d9486a962a99865bb64af9e9514a4c30a72154ba2c263f2314b4f68aafaba92a6a4f5435353f94a422465bb56d95ce632f2f234ae2545b24557219b51b48a8aba53a9b374bc8fcfd3d948af334bd47e421865ca84af2f53329e630b16f52d3342c589aa5298f65499292973342c4294f8f5cd4230d0b594855744994e735792952d7b41) (br 86 (k 8 13 0x12eb1364cf18617cbd2cca73586b284632ccbd25dac62cf65ae865b16299a3e53894b64bd2851fca873335221b3330b991c7ca7bda2c48d3f4dcb1a6f2f6c8d99e97762e6662d634be3f4b17f32a82508832c7252e736364b9b88af10b493651f18642ae48f4a86f48c5092c7b30c9345861a4c94c8ca55e9670b26a85a822e4b219f9f62cc32befe19fb89cd8b2bcc3db9415a4a1d488fb0cafcd8ace3c5b4850bc68c35e9671b) (br 170 (k 7 16 0x12354d2f50450da44496266de45ed6466942bdd244dd4391a5ed914999a6e9294997a9a5651f9a96ba08bd85a0cb5af6a58bd858b128549125a2a6e9fa5ed93a92c545153652a254d958941564d923ebdd257a609425925ea0a6a29725485494f5434cc99d4ccf30caca9250cbc50a93414d4ea670aa3652a3048a1626ca54b22c566525593657a91) (k 8 16 0x33451a7acc9b2849e5a51665ea3484d0453a5e50577a48f2cca84505374d8d645933bda96294cd28c5199a9514abd22e16194795048d28450af451aba508e666a2c43acd2252d2f2175914f6b15e3915e53a4c4689350a447a5054b29690a7a94a3f0b4bc32a82469422c4a3458cd5e8b159a4496134a89429519abd22c4cd1f4be164dad6a58c659ccd5e98e45a0cb22164d9bc7b21ccf30c42c9b52ece1f4c3a98a329d1659a44ce12a53ac4cd112a512a32a82468bd50a44eb63)))))
(br 133 (br 155 (k 7 13 0x292a512c932671118991afab286cac4cd2e6b2b4849af4a159559a0a9288d545dcc258ade62d7744caf42913a599a22e91a9e92d654950511aaab4444a64470e9793e294a12bca71829f2cefebb29ea9a9a99ade9f86ab4663a8c52a466723ea24fca7d46d2535234fd292baa8a8b69a08a6cce232b) (br 139 (k 7 15 0x20c58ab4bb244a5a7ab4a5297a9e9f91b31cdf6b1155053f4954f4a51f37df428cb12bca725d065d892df5414a522554bb5a529b59743e92a33d3f2aa57a5c6792d5a2b4bb5c99b59115496fea78af8fa4c16692949722a68fe4d3329ea319f2f5aec64944bd0a27cb6fe2525cafe6d2cd76a516ba2a9e99a52a0a5f2b) (k 8 19 0x52523266bbb644f91695b2e89a9e29f2525483524b18dc4b17cc314207c8f4fa1c4395ece15eb318d2b13358ccf6715eee166c3d3c4fb0caf1225dddcbb976d3aaac3c4ca7aee61d9d2e33c87296c3a7caf2554f2f17a44d3e5051195b1c17f6cace88c8c63b2eb3cbd334b6aa18e53dfcb3d8d3e214cd2fe34b0ea7a9c214cd3bd9c8995e97568a731c22277b392d63a8c556226cb1f2f2ce63a3e573f0acafa9199ece23d1b6192f2b2919268b13ec34b8a2a5da71dd879287919c4fcbd4e4ad8f1f))) (br 139 (k 8 16 0x15358d431794fe6a54e9296b6426c8b2ee9284a821ed2fbb8bb504a0b358216f494b535504cd9f90991ccc256b136646bb8b12e4a5678a72c58248cc133ca518c9f22d7648d3f50533526bb51336604cd19ab3b3d5db593759e6654c4dea6a0cbd5753d765053553e4629ea8aae9ada5773052395ca424c5096e95294a7bd93324d234d9434cd235d85bac3692e4d94a52f95c5425d6258db2678b18b6c5c7c56922d91fc60a7e59ccd1629d33177999636c9eed61599f96212e89a1a6f1f4f447ec6b8b649ea3e6ca9caacce96122b120ccf16267a7cb9abb634d8a528426c9744a12509b2b313c52982590b12150e37a2c50982b4912aca7c25cf6d9b367726eb1afe3faaf235d89eacaa7364bb4ce5713) (br 141 (k 7 13 0x19e4f91f0bd215b97fab92f9bab44f98e67dc48898697cacc1aec4cc49a8696aaf4115750e8226ebd8ef3584d654d67941a993324d4147ccf619574b453612d94ce5e15c438aed930c9310e3baec43a5e5471f3333cb731e470f) (br 143 (k 7 13 0x25cc70ad9783dc94a791a237b6ac4950991a228b1178b0a7979751b4cf91aec58cbb91d2c2f2b1d4569426465ef06b2ab211695adc479876755d37a98bb6ad2ba68a762d0930c91a9ab1a2cbb4ae530f) (k 8 15 0x1114548888b244ad4adb22cc5922d2b27d7629abb5ae6622cbb4ae2b2f25e505154be56b596b3da961b2a8a2a998772b1ee6eb722a6ca22c313e9f9119bb1626e9f4d9114bd76cf22a18298ccd154ad6e5059b286aba7e9bcb5152f64d97713678a1aaecf26eb7ac9372ecd94cc2de6a9ba4b152832ba989ac55314ae9a2876f1b3652ec3656fac92522d77534ac56541bd976a9a57151095dd0e539135bcce5e24ab39ed8b30c59d372dd4f3dccc61a5e4953330ea69b16799a5ea7a2cb5957a9a5ebb12661884e44a75b94d5053f97cae530f07b9ba5e22d4e25b3f53d379ea2a4bd766798b0ed4344c5e98e9b167364a7b59366b09329ccfc094f948b72d76799894a9ad924d57ae8a72dca124cbd8aa2cb785b9b36f1ac93576a25389faaf9167d6729e528acac294af4387d22eae53aee1f23))))))
(br 72 (k 0 0 0x0) (br 131 (br 97 (k 6 11 0x4cd2746d0b11684a371f091a5f5527d164bd238790b4264e8db6499a1e52636cd0a916c993369251c9f6c926a3) (br 103 (k 6 13 0x939b31f4dc9350443d5f2cc51a1451a4e6a14622aa34fa4cab22c852cc2ad0a59aa6831b0a32cd26116b328db28fc8c2148b1aac1a4891a8d1b147276ca3f0b) (k 8 15 0x66d2f9599b6250664b649599287ca494898ca69abba8220e5e5192921ea5c7d3d91aac116836c845a0e3e9499224c4aa4a9bb64b126f3d12658c5c1bd432f126ab109c8917b6c7e56b315658cb326cb18b93d91c6c50537498a5518c0d74cd9189328ca89172324e4d8af599462f4a149d54aadfc1169b62d272beab71145356465064a1372350c6f28c50a4eab633a92328c8b24c5053749853a4c4d9ed7b22e4651cacb22972328cb322c6f0ab91923594a5518af47d672b33829d753aa2a52d0d2306cd651a6694aa314e3e97a4fcaf3054a93126ab26e1d57529692525294ad4192acd920976314a9b061216c64948b29e4e21536932ac17223b1b1693a8d3f0b))) (br 137 (k 8 17 0x61aa485334c1149366660b4d523d15938c949e6e2554ea30a35bd33aa89b258b34cca3338a3bfae2b19067f2aa1933f49c8f51936972ee4bc9f4b92d9b8a9cb62e8f8aac5c9f2ce4ebb058eef4999853acb499b96ba8a7e65c974de8613ebd8ee9fd25319788acbc9b27e4d9fc8313f1fe5e93a86c324c9728c97a86bbac935494d7adb6b12e93b0d5da98a9d252fa686c98254946ab0c3cc8d9d7b071b2a6bb13f54e928dae65d8a9d256b46d733b8398feab26cbb6ccbe8e0c9c6ec699cd499d54304cdb19772524a30c7b0a55496e9b25c52b350a5d8bb3b8a325cbb49d9450cbbb2aa6a8cb6825ed6b24eab2ee470f) (br 133 (k 8 14 0x32461b64833045390ebba2e2a55d454cd2b288a7cc99fa2c6492a4f833b0c7b5498211f56aa5661594fa2291992a93051727088a7d33aa8f6419362e59256a5c88a6e52891c9d3725d922945cb26c63049756c6c0deacab49f294c9a48979871757d3f5bca9abe919494f4a7938a79fd9c9fd0d3796837a475527cc922e9ba46ad6c89fa9c2794f274de22a314545e3e6ca2224f493644f6c693c7d11aa92f54d3345c47e8a2ab5358d2f45d1fa4c9e5a47d2791877088d3c8749e36515872aea21b4a94c51160e6d2d051d3e362a9829687f21eef7f13396aa3559b9375248bcb682bb) (k 8 17 0xc14248b26a64b6426ea93649f8483e2a97359516852feb9a4c51da321d43d99734dd369889b5cda3bbcb4c9a871f0a3a6aa93369245c32cd5b2156a928e5a2aefe499518f8a9046aaca75490e258f6672ce5768e8ba4e8b25c2a92e33b3496926a3a18459564dd9c9347c5050ea6d0ea6c324e4cc398be4dd9d1f50d276c893d8d4d32552324a96688b23eb5a86871b249a3e9b2868fae79f287275d8a924c9526c8b13697152cd61849d63b59772d25547233164f932cf9234392e4cd7350d5312cb9b17234d89b3d89723e9b4584fa6d2650cb1a9a97cdc6751c5f67c9b2dd564bd4113f27e6e25efeb9a148b96ea3a869b93e45cb493518b1a871719c8719ac1ab34747d871b))))))))
(br 92
(br 111
(br 135
(br 148 (k 6 11 0x40c6998647ca3958a3a62a4a1cc381d9c6998681a477504dd1c4dab737819865d94f41ca391d644d4d58197661d2c1ab032ee6e5353152e572f) (br 139 (k 3 4 0xa352d591336998749) (k 8 19 0x20ed0c7cd91a65591f55cbd64b2315089c7d154af226a58d6159936542be98528e5aaad44968bb2857d4b555a8e0447c852f722d2afaaa8bd64de45469a52a0e49d4367dc489937818c344e86a5a576912d6c93a9994e528d9a6a0e13e61aa7130a29567d2430db230d3a5397640d9f312ea89a9644db23555355caacd5275149acb6b226aa2a5b594cf3252c5566a96d672218430c6ba1a4e9aa5b5952c9aa9693a5696c4ca3c0913c48aa9933551533bc8a8aeca7226cf4cc96b66e22ecc323eab9b31328c83cd54b49d2b146a5d1451cb6d217655b64cf4ce6323186c18a381a9614e83aacc32eca352e47471b252f1aa185ed0e2aada8e29cc319cd340c8994ea1a9ad919e5294ea1a9b3326f4713a2a9165195629da75ba4a5656c819b2abc55471b28aa8e7915b55e2aa3a86632f)))
(br 100
(br 82 (k 8 19 0x12b2d2b8a93134d5234a44ad764784ac9b1fa163d9e4870b690c4d1663c7c29e26278f21751321d215d87f275372ed36519dc5769628e83ca53709b41e531fac95991895a3e9bb8b296d65e48d374be2a0cf3c90f599a887a292951896cbd0b4a45d28e928984fa255b4cd1f25ea733d4729269c2c94a2b2390c0c24689a9d0b3c85d1e53a22c45aacd344af453a3e959713033509b97a9651d154d5253a48cab25b0b45c3cc4e7a0c41948481a3e859e6524845754dbc9e513110ba368bb66492a1) (k 8 17 0x13a5eacb595c54d15b2273f535233e84d2251a5ec84ad9219fa9b490b2cbd3d8f9464bd4b4f62e48c52cb3a34d659cb72ec7c8fc0cbdac93f52d5b0ee5e95a51d64aa11fa78ee4da74892173d2f6234507927d3a2d240cc2349594a4f29d2284d13e774a4690ee95a0e1852b89b321dd59249f4792a89d51d1f33d594a4ac882491e4146819ec8b52d074ad3a5d91453d2b41ca34e8ab27c8128d763536867a0f4915529568a70c23ca757b350c25e88d1f4ad94ae2156568ba610c430af48da48892167d17485af4686168d90c9448d1a29c23da68910347eaaafa2e40c972f4af91a36b25555f45d2342f12113591244f92e4d95e8d2870223499bc849d1269d650b2849ea4226cf28db48ab29d0b1592286a890f240d368d28652264a1368a329b2f22634c97c4e3e57d5548e062ec9b27d5e44c89a0ea35ed653b15))
(br 105
(br 93 (k 7 14 0x52c51535355152967b170c38b9572b0a5c7d372232b2ce2e53cbc469aa4ae2ea79179b94eaba5f234848710e2cc7b21c3d90ea548e2e2cc8f1dc3ba74ad678bba5e8ba84ad275871324255cae174775394f439134ae2f0b) (br 86 (k 7 12 0x894aa6a2551326e5e94a4248c6d11a8935c7c899462252a28caf1569745cd70b12354d2f4a6b612b1f0a54b91f1341e1623d07558954a5214bc97c4d074db3c6796e48c812acb7359034d4b744d0727946a70515b99e9d) (k 8 16 0x12f54ca9c7d070cfbdad6a5c5c45d46478811dd4f0b20ec325e8897b8f899a2b6b22a88ad2c2ded4b8b91347ca785d5433ca74562699a962dcc362e3e8395f2de0629d1f41e17a925e9aa5233cb78191f5ce161dc9b6162e4ce0f9b25e94aa68f986858b38ba0e4cd5340d1114367b0b1729e53c2d15aae3447e1642e2f7f13d678cf1c8862b8c23592f2671740d3a33cb741d4e2ab1327b1f29d0785dc44f4951ad2f4863e44d214a5318a843a8c8d23c95224a52bcab8592325e94a468fadcab23e2c903529070b5390b66488a4789247795c49aa47694bc4df52c6ca4b8cc44b662b4a52210a52f4af8b9865b8bd3b2b)))
(br 145 (br 86 (k 5 8 0x28ca72ecb723e9ba5653aac2ae7a8992a94a345586b44d76cf1764e8a8c2d291857ac3) (br 93 (br 85 (k 1 1 0x11f) (br 80 (k 4 10 0xee9eb0c22a55494854a51a519154cb1ca5) (br 55 (k 5 10 0x25b13364af42d1f0ef9724251dcc6aa246a88a4ea8a9a94a3662b3d) (k 7 19 0xaf2423594643cb57d1aa3ed544f5452e90e9089929ca535452aea8ac4d4b4846b0ee87a886bbe8a714e87458af30e4a8d2268583a366560aa6aa2a579b28d4b4a59e8cc4c9665794e518f44394a44d211ac579046c95e8913a639dd1a4714a4e94651125968b3294a3a8846a64a928eea25e90a355e5b)))) (k 8 19 0x2acc310b3b929a794b8388d4b67a42d334f49ed6496afa50c449eca4421571f20e8552cc71e8c744ca330cb215944ee6892e649d5145a167710bacd3c45d1fc4a6a49d634b6b33d2de9ba9ea8da49b8859ec6aa9e7b11486aa47d735b53753d8913350b2296e057920e9ba9f6920e9bca496c4445daa9798685d57520f647ca745a167722e89a1651a2489a174f29707cd8b32ac89b3cc313749d1742eb24f6f242ed290d56fe07b42ee6772a252d0baad3c31d0b3d87d4d54e52cf46798707b8844a7a83aaca5a8c41d56cf31c9ea0ec3a3a0c3d8bd21c9d858a76a87b42c6a9bd312dc9e93189a0685a0db22a245a746c8674ea84839bd21618509b2297514a53ac32068990ea72bc6397a61acd1a29ca2a6285b652130d572b))) (k 8 17 0x29d1f4ccbb30d2713653c2d071762953e95889294b3468894c47a2cc6397aa54c4cf198a5296a294a92a34a240ca32cebe0b346a7c52d7346aecad2392b27cc32ecd910b5d93e95a8e88a528d2d8d549433a14a525633e2617657b55254d8cf618bb30d2b59a34de42d352d31727d4719cf230a97a5298954852942cdaaa2a4a4296922681b3d4a8d41833caa3ea4a30d0a174856a91f45d3330e8e831669f2b52e0ae4394e568a75d93f0b49cb30d985cac2b59e5e9870355cb43662e8f84fa862644c7b4bd475184f8f6a18191327d7644d4351d296785b93f032cd2e09f555124acad6cc0d2741ccf2ed5737)))))
(br 105
(br 135
(br 148 (k 8 18 0x575155be0f3340d2323d3b47d37137679425791e2672354ccf30d1729d0e4ccb6c94c345c5da2f4f208c354c4b6668fa06cf45c9e4cca745cba31c53a56873593354ccf45ca73cd9c9aa7e96917a9a069dd649b8c383a563554ea305d4a95a42830a54a51868be44a2149515d453a2f910ee529163697b7d3c9334ed315e54d30a8aa4b5926e92dd51a136875748396ec345ca7508d55d65ab1137a9ab627ea4c1ca7998ada9d734ccc39d8aead33f54d4d4ee572f) (br 164 (k 6 9 0x14f2555914f61c4ca3155898c353e3eac9473b2a68d8c3494a7b79762eeb62dca729b5d2ee672f2b317) (br 152 (k 7 14 0x30ebcaba92aea6ad44a8b06ad9774f171589474528b330b74588d2eab1354a3539862ed15a7a673b0d9545339dd34679762869e14285294ad3554e9285da857d61cd430c8b21453942d54d5256c94516ed0a6ea2d745ce87594ee2a2d28ad74a7496b72f) (br 180 (k 5 10 0x5469aa2abb434b53f083d64a36194f3545ca28a741d138aab72f) (br 184 (k 6 14 0x12b4b5451075099e5deaabea5b351759aa8a81abb5f26aa2a5b5954cb7abaacd3453626c195b47d2daccecb3ab3172b72f) (k 8 19 0x1451874970a284bbbacd49adf5532bb4d135534d9ba9464b537536273b45c9da8aae8aa986b5abb3b5162a2aa64d0d2d928aeced4523f3f46d37a69551452d32551193159a907286b3ae683c555b97853c562f591734d5078aab68f9875ad5d4ccb5a664eebb4d1862eed699cd49ba8695c5ea39127e9592b4fe5a998ae98699a9e96ac4a8a9aa7a6696c4c4ad378aa9e99a8e762b33753d2b8b94520f156355b97e2483b1a4ed254d62a495356c92d53d3746d2f25e9bc96b64952d4dca7cee3e30667cd5895f5770a15f52d9adac5ad331852511499e3d639aa8b5f26b594dca1b0e9ba66aed4c2857d9ad34aea6663d37bab065f52dac8a74cd4629d575353789cec9aa8aa7ae6a19ad5166e95c5ea38111f9fa5699892a66539e456df5a511392ab35522ac99a9374cca74ae2e3651556e5f79))))))
(br 131 (k 8 18 0x16b22d5b29699c2c49567468f222d67b492950cbc99a6ea5a931717352ea6afacabea9a4f6160faa2a4acca84795f66a4cd350b2e457db6a6a6469ab127ea34bcb1b033d9494b2357db89455b54b25e9eca6d229c8f2dd732f4af2a294a6b03247574ce622bd1f18699ca50b48e432b1464a9621629733c8f5f52f28da52885222e619169513c28a1a94a490f4854b87f67ac51a25e4f1865162e5d652955946194e51cd485b4ab49989d2b65216c932f5032854a4d4b6a6aacca5710c3494864a2e72f14aa3117a5afab9d645eda440cda5297a85c862ac9) (br 129 (k 7 14 0x2232b2b4c925e98a46cf192c7095cbd6e639232f30b24cb78f92f6785bb2489962ad9f84be569f95a64adcc733ebaa7063a56a797dac648bb554ad3259e4bd3b31c8727685b3d4f4f11f5b8c919d8e47c53ab59ec312691859b572b2b48f20c56a9d1f5b88f90ebb4fc35a4243b259e8b) (br 139 (k 8 14 0x455695248f8ee4391f4dd5e1747721d4ebb58c24c6d274a5aca9251b243b946578b128d4ead27a519626395e97cac5bd335759ec2ad22deaea6c38a6e4e95929616970951dd3ab710b3b89d45a9d5a2cd0b1364bc6345a16a721c4db1ec64d4c2a468549450a942355a4d8609dd3a528a51dc9b40966cf21c30e3e5a489304b3978b4d269ea75d93326667cd4a5495922c50b2d2a753c0feb129ea29ea66b74be5713) (k 8 19 0x1119595aa7325331354c6564199299a2b2f0bdd654996abab4a2a57d1599a42a6859aecc99184f68c3b2545698cb3978c916664a9d339b89da22919dc9dac66d16e9522a92b267ecf25eab8a79b92f4de5624acf45592c724a9989d214ad5392329e56a9c25ca797c4cb322a29d5b3f095568aac957664cdd9e112298eea730d2512f5393f61a4b2b24a4552564cdd8f0b25e888c7b1890cec9b4953330d3709d9874355cee25e58aad16a7137429254cc834b8e6b756855a4661a9cb714a92b3c22ca51b49d2f6b3156492330cb3b1e4cd253b9669bb3d764ed370c92ed574bd2f4f30c205122269e958ab24c812c55a10a92d5ceea72ae23a5e55d974de4a2349d214ad53abc9598692b1e171f23e9b9924dcb7324c78990b4189ba5e445374be26cf5da571b)))))
(br 103 (br 135 (br 137 (k 7 17 0x12d5f6ee9fac69bd4543064cceee61d2429cc72669d4dea229535a4ceca8a92545499da0661d7c26cab53b2abc986aea4b5904db0e6aaea4a30d3ba4d4c9d93b98a934d2d23caaa6484ea9a9bd46764d4a7a4ab347186a6aba928276aa969939911a649ec61956a7a48aa91a64d26f209d53a6d85b895d14e52abb49b486ca3429145911e6632f09b30c60aad4e2ef0624ad95451f4ee2b23) (k 8 18 0x1ec5895b5b0892b54e4c6ba99d0c1525292a79458a214e8b468871cd5b2d88d3d99307083dad1653a671f23e30507538c115b1f15e60c1c3b90256982a7919039d92f2b666ab04ea560643a4c4c94e9b11748d1a4cd173c90ec196226d234ce5f1b09d215154d95a2b4b15389559cb12b5738f81e8a2952468d26b832069aa476718e4eac44ed2346b232f2ae0ec309e56931224ad588d64cd4314a8aac536137434388bcec874ce6e2b52915791a7694ac63ebb)) (br 131 (k 5 11 0xaf26c40d1629d864da176341899a4aaf2a55630cab56c8c126a53ca425793ac9) (br 129 (k 7 14 0x30659a2c7d26459b0d4f1267b10a52a9c22abb8f95a304c711694c7d3341897962438d6832b54e31c5da3567230999162754e83919e423d76568ad5383eada3dd3c1ee9f131238f9114fd2f89cccc328e56a9e5a971865994e4cca72ce46ab1298aa8a04f21d1699a26bb5284853299c7c41c4c8591691a9d3a2ec5d1e49d0ee872b2b4a931322222a93553e95ac9) (k 8 17 0x44d1abeaaabb2b49f0c35ad7d204a526e30e3e47a26971139ba3e5b1139ba3e938f644d2e6f5d8974f89d2147f6648b24b574ccaf1eca710a3693a3e93e5694a97418f32d11349d3326692cdd760da3baecc129d5a2b4954453eab0afaba4e4de6644d1fb183e9aa23d543d4b45123e8996c21d0690a7a899bc10a94ac52f486ae21cd944e2a8d1629ea4289aad760994d85d92e579dc812550655d5ca756c8c4b8f23d9160eea55d8a5454da494fa175134851514a63a6c27a2d3a155154946d5795ac9)))) (br 131 (k 8 18 0x4acad1515253a548952c51b0f058a5e47a2c4e94e9b25f3b8793e972ac5252118d3ac911724b515a65642cabca4d49855151a2cd4452c8428c9340d1b58895497124c52b4f52161a5e2557549535d492b4873683242ca92a52a4a4f442b650612595d4543719193e40d2e5952f2f54928d214a448d0b59a3649a0642d46a54d461894a74a551a7a30e4315648b14bc4ca9e2c56b27d2f53c0c289426c92623f3b4a494cd56224a9aac4ba32b292771551894a9e5ec346e1ec7) (br 97 (k 7 14 0x2854b11f4be460a7918b689d1cce12b26ca746c8d76c727cb711a8fb0a5384794f2329335a78a8cd52f2a29aca656569132dca747cb70f01548596b1c44d4f275d96e4f89dc4d2947c48d368f91e53a8e525319dd3e1e97091aed4b3054e4ac51ab61eab12b4e91a568ada28872469d1b4ad9a826eb294a762ac9) (k 8 16 0x9743c9aa9288ad23eb249d8acc547d25ebb9192b60d692661e21e7d3087d64d74648934ac2fa4f1f0fe49c4cb34c864a64c36b19216655468934294a4a93b2cab8a6b474bc4b5714d56297aef23324fa48d1110f2f4ec979ec9f1492327c8a942359626ccbd111b89d2c47d1e49727c9193e9dc3c4f8fac922887a5a64d1d231932f444a62643eb24c34f12f6485752d8f4be1e1e4234aa3da6a3c94b3d484648fa4297aa3085454a53dac64624688d3c4b94a64de5775ac53e1e1f91e57ad73b4985291b0f14a8ab242fa853e25e3f95e8aa8ac90a3c3aec9f5e616a7))))))
(br 89
(br 111
(br 105
(br 148 (k 6 12 0x11741d030bd234ab358a52ac8dae9029115b11b2544903678754d53aad1562869ba12b6a249d8b8ab2de062dd175f5238fcac1fd434bec6819174cca795a9e9f09bb6e2ebb) (br 132 (k 5 9 0x44ca2a5a58d2b97a9a4ae2e2dd4f1f0db8b8a52b67aad852c5ca78faec23f13569aa2bd4acf) (br 164 (k 6 11 0x4fdde67174bd0341c58d5589a0ea70772bd5a81a0ecf12233cab45d5b1f25e679514cd3d8b889c5e3ebb) (br 36 (k 7 19 0x17a3ac54a71071f33c294cd4191f0af5291a6a99aa72765619f0345d3e284bd47c52c5d762ed1f54d2f45d5a1772333c9f36d5f595535344f54bb0c5d2fec899a3f2b13aad1698baef9240d0747d532d21e6c3172832f13a52c477248c9f33cdb5ad5f5954d2632f2d2b0a4b171695293a5ec475219f035350747c9799b1748f32892442948f95ead35441e3e8aaf51359) (k 8 14 0x48caf40d1f23f2f0a52b55e3097a8faa31714d4c57a52c448f922469034451f529314e88bc5441a571f5e9e42ed7a5295a2ec9f2b53a354da454cf47d9a45c6a97a454cf258cf551178a94e8fcac67a2e9f3cda44e94e67a3e2f50347d12226246790c6071547cbbb4e64aa91f9593e25a57c8c67c0c5da571f20690a3f2f22a58d7744ea222751b48dbb0c5c5e8795293b11449510a53a8ce47d064f9e42ed7a5299a56986f3890d5274bdaa8e23e9224f819ccd186aa4eaf42f4a545e3e9127c1dcaf45e3e4eab48baed1359)))))
(br 85
(k 7 14 0x14b12e56aeec34dc9692b949578895752d334fd2ba0897b34b735460d9729e56c75de6f030912b66e334d530e5633e8319c9791aad2446a8ce2252b2454e1892b89e3fa0c6763d8c1b2848d649ab52f669ab7707f4192e56b0e3f2349c4ae82a591f33cad4ae4619aad4ae5307)
(br 75
(k 7 18 0xc34ccdb40d111b7170aa848adaf71f0f49329d164f533a588d359b72313a53a2b41266ada964d9b73720630ccd2f6462f4894f4a70bd89b665a454a7a092c5e92344d412859a455866711250897a83556686dc8d8691226619b69f08b36c91a2465254916c891a829327d9aad)
(br 80
(br 150 (k 6 17 0x30cdb1133329c48ca58b92645c56e2f096daec07b3aa4abb27e2e5b98e27daa45d3a56889b0cd527cbb2b66a525233565ed90adadaff2917a25e83618c3568c75d8b2aa653cf53595c7c6194f03) (br 160 (k 6 11 0xc336c6a98681a0e9193b331234cd9a5ea0e63a9c6a98e4993a838d52b4c381ca44faaa48a531508d2962e498a52656914a92d248b94f094a5b6bb) (br 165 (k 6 10 0x1172dd290bb3662e83cad034bc2de2edb0bbb48d52a7512a24ee05715a45dcc5b22ee121871f40e5323) (br 170 (k 5 10 0xc4c5c8babf495a5535352f445091891e46ab667a2ecdb99a2a3544f5b2c3236a2334bb84a2323) (k 8 19 0x446ee9eccd765b99adb1159aa9a888fe4ac4d2f0b2d45535162f2b49c5155350d9a6d98f0747d030f66d85bb1ccd2f4c3958c71b236e528fcaf3625e4aa0f5230cc716e639872bc6841b6533133151e861caefe334c331c8b17a6692f61cacce2f44bcc395b1cea2563ab6499b88c32dcbd16f714892f13ac32f4d9569094a4498f697b651f11a51a5ec75dc8cb18cd9598e4d4c70cd6c94e4ea2b2b1b24ca6771129124a96197a9117a6cab6475f)))))
(br 145 (br 60 (k 7 18 0x33c6d9b26a8db6798e454db36497a82bd1aa5ba649d2a6aa296d55052fe296b56d0968cc747cdbdb92f12a97b167b19e5ba2c47d334a5aa97d2cdbd4845a555b20e5ceb7550ae6796f0322a99cbf361b69556c6aa83551b6359fc8fcbf1a0b735b548b52cdb506fe17aa52649db888fb34d93544c96ec795a0c6c91a91) (br 55 (k 7 17 0x6193a5e9d4294ee889265797a8faec359b65e91661ab447d4366d160ee44a7ab0a2c47d163b0d64bad857a4c89274f650c93c1e96186a0dadbb66c5bd6d4bbf8996dae2364db5686caf4c730e5636c7349c49a225e9b3132bc97c7d7683) (br 50 (k 7 13 0x33d524e97a75242639326a97a6daec6797a6dab452a442dd2a31d379e8c366a5e2250913a5daa433ea6c498e6a92761b64bd89893cf4155325491233d37358bb1313254a129536e2e1ec8b4ac95cf52117a93d2cdb8383db1cbd0d6cf2de0683) (br 45 (k 6 13 0x2f45297abb5c4505576797a6dab52b2446197a6c8ad33430e3e2bdb299aa46caf6aa335221472d19caf19e8b52cdb19a91bf8d9b8897a82cd2f45bb1e56153132bc35c7d7683) (br 40 (k 6 12 0x1d454aecad2444e9761766719a550a5679766397a8b2751219b1f33e1255d1f41d039484ed4d89152c3355b283) (k 8 18 0x6aaa422c39126b290a1254905611c43db124cc7f619aa4452197888b653354509a583d9aa8913a56ca461b646c93a991b28faa6d22c6bada4af2746cc2529d28a44c952bfae25d8bd5682dd863d9aad909d61976639aaa902a6aa6b09aae445292ab8976568ad13254a544adc47f1ab03aadf4498cf8195e225095ed0456d2b518d66d8554adadb06d95453d33c5edc52f898ad8ff134f52f8fa072d1865e8d66d89633efeb88bd9582bd32d536cbd5d8cf36d5a30d228d03888a618ead92257a364394252a3e88130d5a6a851916d52b5322ec41224ad18e95355522645da666199ea924467ab4bd468f430cd50ff556c89d88913425295e8bd25e8913a4d2b65a1dcbda08bd33e0e5787b33e06354c333c52b1d1a47)))))) (k 6 15 0x1b6bb31c45d4f89a6e9f91397b3d4330c354bd8b986a9a5e88ccc355332f62e6d98653cac67889d667a88c9d291765697a6398695a531f18703))))))
(br 109
(br 131 (k 8 13 0x524bd64a6e919428db3464a46c10ea8a93b42d4f92895918c98d8c9a58a4a52c916e6e50b644952164a6e2f45b91864b64a12168aaf493a594bbd8abc8caacdc9aa2ac9b789ea6a94a2ac90fe37c8c4faff37938ad326369706794e3bced0b14e56af43a9124c95ad964867992d91dc85af6462f4b750a8c858a721c8f15a4eb3eae2c4c919e5b91ead275b224329274b14550b5e8649067f1635dc7f53cbd42d3) (br 139 (br 103 (k 6 12 0xef4104a93673574cd56aaa15a58a7576d31e452857b4ca356a340eea54491e418fa295264088f24d5a2ecaf28d3206ac3abc61d5e96a8d1ac9) (br 91 (k 5 9 0xd316253a2b55284aaa0c2c52f5053369a4e34d2730d432b1294cda6ad) (br 87 (k 8 16 0x123264449333715b48d7646e6e9712e7912e61c97256a1a37232de8dcdd762ec6cab59aa110b5e942849151cc2f0f656364a53388725cbd2349d2da928cf2b2ee9acdd7629253a569baec9748885a2533275293655ad31129e9b25662a2927519585293452b6a51b294c94c69234953694c544495a268d94552992955a4807764f53314a56cbc1b2b6a1c2cc3d08bb42c7f364afe5d7356da35248aa532522a6c92e5da3c5f2c699cdf0e292a0a242268a92922bd2528aa96dac9) (k 8 16 0x5cd432ab3356cbb2aaa0dfcadafe8dcdc648d3448a64b489aeed39ea6e28e56a7099a4ec92e72d4ba6e7704e946a15d833aeca36488d2549d698a124c95669131dd5b2ec3bae76f2373725e2594633ae222592a71a69b9275d89395b2f64dfd2e6f06f6994656c649dd7f192a74dc5686c94e8acbd0b235926f4bd7c6492e8d9a613a3eaec3e8f2c9334d312746ca35d91b28d5a4a59297378a31765699252d9f64cd346e5e971fd3c518ce9384cd546720c2f4936ca524cab442db29ea523594e49a368ab252e5f1766199a2ecd919ca36486ca668acec5f44da62249113ba7a4e53c6e89aec368ea5e91ac94b9fc379762b4469bd2e12e6fa78a35b43517689a5cfe870c927576468b794e5b29e9ba26859379d8c9a1aec4bd435de1c4ed4f5ce5b9328c324ad5e9734dd432d9376cd2c5dc6d2e8f)))) (k 8 17 0x25a91b65874557b1a73725a9bccc338508be3665b2f5d8fe304a7c8d375b93f2709994f3769a9e3f9774bd375d8c948e4ecf1154b915aba569b8578ef5724664d3c919a62755615eb7b0f771b2889bd3564cdd9e2ed09365150c99ba4655b3e4e2b489b651549d2b24a999333733d6f1b29ecb94f21b4e4d93361d735a5554b6ee4cc6f238ae33892a9e6f699254ad4f2e73317660a66ae50d2b2566f538516b695abc95a272d52ca795e4ba27239389f2ee9394e25ea1304cd1428891a56a82c9378734dabe6e49c668af28d5a52b2421ca7a7a6ed31461bc992549d294a757a359f0b)))
(br 105
(br 129
(k 8 13 0x64b1c97a6291b3c67c1c678ee4392e27e9757a6e4ad8e48c8aa7a8f99f2f83d3c55d9e4b93e5b92b3258e2dec199329454cf838c733d07177695646388967aaa859774919e5db24fa21c95992c713a4a55958a2a67c1cc34109d1124ab35a73792b257375b8ab6384fd3c649624e93f3f67855a9695cbccf106a495f0b2ea57c8c85a6a67a474f8f82532b52e5e870ec5b2dccf2ae0ea73065397353c64cfd9e4b84396e7f29c6b13541b3e0e17c7358d1353e3e8b)
(br 131
(br 100 (k 7 14 0xcf15aa4c2d150a4ade9fc2c2696e8ba474b46e9ebb87f224cf4dc7c3790b53925124974688d23c3999a89528679bd2345d0956922af12545d098fa662b252c94559c62a85af45664aa6a7a26c9125d7a3692526d2923ca34f55ad925236692a090692844a94752354e334874bd413e8a736612a1) (br 149 (k 6 10 0xa0a633d23f2113f5095e5ea3f6910b5e9214ce3e224cd2455f7913f4bd42335214bd5e286cd5ea3f2914225f295797a998bd4bd622dcab4852948e3f090af91abeb5aa62be2e85897b16735dd6ed9) (br 86 (k 6 10 0x33c4f33447cee5e942236979bd1742d5e8917a5a497a872345e3e2bd1f67c24479231bd9e5557d2168ba5d624bd235bb64a4abebea82b49425ed6b22ec729) (br 177 (k 4 6 0x12527b235052f12f4391e57a44b59164be9683) (br 65 (k 5 14 0xb1424d909ea42acd3e16a6a829aa5e23e6cd2d7b1b30bd983beccd93994bcf95f55) (k 8 19 0x2c50912a5eb64a88a8c7cbd2bef2546d22f6b2544cf42e9247ccf8484de46acc9515534accbdb245d6b4bcab25e55a9a9ad2c378baac9230b2ae26ede47e9723e99232676b5ecac9b2a49230b25e365574f64621ca785a3f4b2aefe26caf142364772850e11837c2d5e1eccf4d9d4262dc872bcaca92849b275108d921655ad69191fa5ecc42d4b2ad0e230dca59579f19f8b0d9b6afe9294f4f2bc5e17a57de5595248f99f091454f646a6a5e6ab647a47caf09b8f95e3b94242c9d33e9233e1248d2f6c9d4960f2b122a979aad92926caf46ca12a1292849b257a44cf55))))))
(br 139 (br 137 (k 8 19 0x9595d4f2f53c1f8566af0b4bc7c2b89b1930b4b97c47cad0bcd52c4a52b99c8f8be4b98c5193a4a91112a51af52e6f04b9bee2c3982770d6379764b8bb26cae7f1ec3796f978fe9f8bb3252e870de88a824f49ea3f7742c5da17932c73fa4b322eccd21c951c91123541bc90b29685c7c95b4ab2204973c82867ab12ed6d4cca5a5b1f848bb29d929f12f4fd4e285620f47325db22aa64d2e3e4fe66b72aa1fd2f53e5647c52c2cd964b1ca8a869fac60a34d8f685cb4569933b366de1b2b13270227c9b2757629479444d9ae8a88f2a49933b47d116692acf) (k 7 12 0x6cdc46467aa4b249ea5a99d545065e292c9948509b294c558592d3c97a6619fc9adf619daee6392fa7dfca2a7e96ad2366a294a931f30a92a2a5dcb131efe54420559449923bd26ab370c9505299e9416694f5bd155065f2b)) (br 141 (k 6 14 0x1334253726684a4b1f0ee5b86cc24a0b24bb9bb3c64b1c3b90e02fab697978ee43aee9f9bd5e10caf9b8971dd254de3e4958f0b) (br 143 (k 8 14 0x9f13355adc5b9335389792b0e848b729d87a58ab63a6f3b19731d774dd4f9dd34ab95757d3da494996a6eb494d18e5bcb5874de132f1254256e24497b24bb5398f23176a5b62d1b2a12e66d7cbb52e67111132bd9944ab22b33d29545648d5948a298252b242bf124ba26f256529327624a4a4a537914c89d1890b243b92b590a14ba2529ca9572923b912a717facaaa94cdc64b1e4a2bc6697669c6b61e96a70de4795723d4e4fa5e9f0b) (k 8 14 0x365154cc489064793e64a9c29c9d25d428895d32e976ca668acbc4e82d956a74dcb79d8b7277372ee5a16ead20c47912bb3249d6c95d88b3c2c54f274a125e8319e67aa84e9b288a2b2f4fe5611a52b3d1536592c70a799c254c95269e92ab69721cde9b8448b45541db269e959bd4e2bc8729c1deae2390e53d3c55ca56495b3f08636563376793d4dc4bd122bcb11def22d688cbe526ccac95cfc25d1a608929f54214e47abca152b258f0b))))))
(br 103
(br 131 (k 7 14 0x6ca3e93a0657a2c4c9271dd0358986a095740efeb8cec2755e8fc2c2a49d2c6aab8a34449525183bcec8fc2d06ad16150676bd86f505369b88f95e51a6ca099b3b9183c88151a425689f6693748c994bd4aaf3651f858269b2a321ca0b0e0feaf61cd99ba473d2472126e91b36363349aa827b28291ced1b81b24152791ad3d484cd6493e2755aab) (br 139 (k 6 10 0x15ea2a926ca3e4954596b24548ba25a8fd654964d540de41abc5d9dd934113e14f59525416486ca3ec93c90737) (br 137 (k 6 13 0x31e5a8d07d4954163976c926e538cd9398eab18e54941152ab9693f2bea1a9e9f93f350fb59534a7a6653cbcafcec20e9eaf856aa4a39fd059303) (br 141 (k 6 10 0x282bb25b3727c8f8a52e8c719cd62b5464f51f505116695f48cc7908a19358fd2451a435b5fe06c903e97cc89c4a0cdd927919a5693eab) (k 8 15 0x2bf3b90b2492c2c42d925bccc2e8c757ca717361d8e5391c830c74195a2db5731cb7b9853cd4538fac7a7c0d932f1294b52f15b37933a795bafc2d933f2768593d19b7314f034cc9798d586174f2e696d0d93270995d93eaa851a5eaf1e48acfc494a7106b2c0ad294a932d64cdc5dd3f99916538a53358e27cad252aca2a90b252d81864c0e4e31e6eab25a08b63925b08994dabd1124f2d36592334c94192711a64abca35689bb24939bc57a4e96a357649c772dd572c6955b53f2aa2da6ca0d765690b5b5934f0a7a796f7f2aa569575d8f264d6e07230ad31cbb27e16a9a529984bd7656d5cc74fc20cc75d95b03083819e6462c693c0cad27d5615e45aa463b3455cfc6399a6cc9c63a4e9099abb12f29d4a4694fa492343ac29495a455494a59a4cd4d4a643036492529e6f1f)))))
(br 93 (k 6 13 0xdf2329c29e464ba3d7f192aaa4648d2d1135ccded7a8682276259bc7b21c8f5fd321414b6766f1ed4f2f0debb8c94392325a3da473d5e496d94d997d3c46eba25e6cc8e9f27123a79268594f1f) (br 133 (k 8 15 0x1924babc27cc98fa9c64a47271079592711f958aba4b2b50c1c20ed950dc64620e88a841270750a232b111958f424c3d95a077f9b8c35065a4dc6cc8c8fc0d2e558a0a5b2b47c24b2b91a6ea595707338608a4abd1b2f13baca96a0a523a9e4b2b0aaaa2b3d24b2108957a8cc3a7e4992f57942a50a7449464b94a50b34a4afe5394595895a9c992868d946acd066e26ea4ada53a572fab8cd4852f938c38fc0d92c7) (br 99 (br 137 (k 4 9 0x29d15aa915959b32f49cc91871f) (br 139 (k 5 8 0xa5cf6572309ac7d3d91d54126a195afeaacdc972526ca2a61a36c9) (br 141 (k 5 9 0x12f3651f23f0728296cac4bca5a43074463eada7a41e2ac9) (br 129 (k 8 19 0x549aa97222a15046acb41f49929c6f9182bd262b94e29c5f2be3f233d90e1ec879796e0cd4a54f2f47d562bd2f2d653c7f361aa58a5f232ab412aa6acb71a830932de6e55dfc1b28391a8296dc48f849a5e2654b8f94e7b1ad0647d566716e4dca725e8fa9e53a0c94a364625f3d12f50ca68226e3f90653cbd275fd1f55a5b2b25e11b593364629cc32a4a16544be828f95d285232ac931ad4ea54d6522841473b4ac9b579828d15ea58a8891f5b2c9) (k 7 15 0x358ba9099ac91264ed5150c4beab454d63e4ec41abcc8b471f9e89da9645a0db222e521865785b9da9645a0cab338aac7caacf455506d9b88a348429e7657cf49347cd964c8c2bb29979264f5211fd9f23caf1b32f0cd58b069ea5f1f27a8fa364623f23a584ee7a25f5d4fca994a86821261f87a25d7ca5aaf3f2532f2971f558112a79ececa1186af27aa5a4c9ac7cd9455932b))))) (k 6 11 0xaf64a5a9191e4b92952d23246c991fb769d4f1f1b247c9f4b8a92444d63e7d2b592b725247cd929d92558c92bcad956a791c9c12256a86464f95527d2e524a955866a9ca6b64a0c559307))))))))
(br 86
(br 111
(br 93
(k 8 19 0x1ad4145d1312b878add0626db14255b650b083234852bcab28512948a14c91329c5667a1a8a2cd8ea47e8a42a346d88d89d4d2f25689c2db215284a52a1032aa4da1d4854a4a283234ab618a890b44a7b5948490de442da52925e90c25a72318697a82969a636c94b0cd98789594f23504ab34e17310539372f2791748d0b89843d0b948292848d44932830a14488922e1e469dc69956a76da941dc3b93e2650c97c7cc1c4e4644c9ba09239b943186a99534de829792791c4c28e6689a6d1f8786b10b1318c7711e57926db69956cf)
(br 97
(k 8 16 0x44d2b227234c4b2a930740c819569591721e9383a6291cccc0a0696a9241d2d2f5033a887a4d0a10357d26a092b87c1eca92ca434e2e2ae6a15b8b90e5b9133bb368b22e4396f4b5ac4192b8b8abbba8e5ba76464f52110e4aa760f1f10a3a94b2f8c3a965f6495645da62549d2264bc878fddcacd1d27918ab34e622bd1f2f44ca92a12aca493a34a52d30ea92b260f0b15614715d1734c772dcbe1a8d336c7c21d3d2552f8fa172b14b8fa1713919fcada16235af42e464d8ada164dc1c89a177715c6720e62d7b4dc5da644d1f22669a0e8ba6e1e5245b4b51f40d56cf)
(br 102
(br 133 (k 7 12 0x2fb5528695a274114494994579466f26291a8459652ac932aa89956682ab23e224a5928b2a4aa755eb20eab2aa58116557d4eabd667a595590ea16889be86a32d55259094b49492c8e5228ab1d6c95cfd23a0b24bea62a0a5649492c85795059221493125648a2bec7eb214a32a9db5215255d652d3) (k 8 17 0x5194e5050f48ca12468335c4c47e2699d2c89a0e8fa2d2b09336592879429b099b26821b2c98b89ab260e2eea9a5ed92be4624d422524d9b226ca367d8c58d9e6ce1c49a66508c46c92644d9e6787b6ca0a5e48d4948448d9f410a541ccf4fd77b2965e2b6aba95327e6b296489b2b66d9464ddd453a3e36d9f6387894a46933651f50c0c26267ca52181a4e91a564bc9e8451fc8f29eee2448fa993d4265f234cd2b8f923246a733e0eab0a141d0abaa4a48d2f1a4b72ac9f5392943d2345d2629695937532ac54e964da57170abbb8611d48941ea72314e9192b16d132f8f891a8297d6c40d3548e2687a2e28e0edb14e47a0eab25212b1744d3e978388ea4944cc9a0a6d9ed3))
(br 103 (k 8 15 0x1ac1dd3a1b281c4d2e53b6cab1134b9569b089a4c731fcd6102919b35b50d332269fa0e4ec0d461fca30ef5b69877204a727d0325a6ca06a385849475548772053a282699dd2f1328c4e9470b4d83f92f2128d561dc5b40c9315729c55969134dc8645d4940c93698699071323c89a9cce9714ed910f499b281a8ca29679a8ca054a0994209548bd14924d5458789322e93a8e91a6b613aa75b6c9123699238182252ad314ea3858cdb164ac5d0b4d8a1c2caba872349cb1cdc25cd38ba6db6af) (br 100 (br 82 (k 7 13 0x9721caf22c3b91ea34f513126188aa97a261d48d1c5462f44da4cc30b08b51a16439fc42e4243a271f1562168b25e264b443154190e225184d32469393d89a2caf6d90ea709f0c8a5d958547e4222c7f28cc289) (br 131 (k 6 11 0x121069d96424384a527b2a75b6650db5dd0b94aaa2b30b207299090b40c89a08db42d47506ca751522830b2acd35189e2830b9090e4a4d319c976dc94918db9493d53a8e99a3f35) (br 145 (k 7 16 0x8fd6442f72c491facd1447e8a23f45acb0abacf4a29946c952366b3252a699a3e9e93daccd46da6a9e9254f535acde45d65ac291fa2a6a92895a868fd1535495b1b0dc4a2a3e5667a3293d9ada485a4a9ea6a99d048fc2492a829aca420c2c912a5a9d2b8593d898cad2b0b21) (br 68 (k 6 10 0x5256148517504ada2eacac24fe8345040d6d853090b2171f909b29fc9460428d25adca43247c8fa266d90a7e6c9d4a08eb69) (br 54 (k 4 6 0x10b50489a3f3523f4522644d373a9139aa8b3f) (k 8 19 0x8fa9f0349d1345ca78af3a8ca5068b0b0d21b2db1a66b21ca33a8751844a44d1f2a853b6cab21ca3d79594846d9a73d505d52cbb52839529e16461add5442e5a9ba0687a5e8fd14548fa126978d67727ca94ecd46a24227e275713abfb4c484ea50af4a24843aa6e999594865ea0d548fd14258ff25de8949d56512d4ce1697d14259a63fc97424a4a348450d5b28d4e55d370b43d1747c97a2ea084b53d4145e4a47ca79ac4f26227352134522669c970a47ca72ad0306b44ca33aa8b0b9f894c0cd344ed297)))))) (k 7 14 0x1132912e44a5283a26a724650c2c126db1fd2f484a394a261ad1722c9092aab2bc938f92f48425ca389a0e8fd2425513792572985844a9c97ab2b2aa68b9499ac7c8ba4733044b6d7787ca56ed3051d4d2f42c6f91828e8b2346889a3e85a5d3f4c489968db879231534be4695c7c919270b55b6499))))))
(br 109
(br 131
(br 83 (k 6 14 0x40d866c894a156e66b4c30da69d1a6a349c8b08b42d7a8d1164e97aab11648d9aa09566993a9713552d9940d466c86ca5da61d525b19350d29da06750d9149253ac9) (k 8 17 0x24d0f2064951751b2494ac48588b45db2bd0a1588a385b342f55533452e166cb24bebf88bd3c7db788585ec8d29add3c9b378bd3649d2c5214f529978a13049b0fa9327494916d9216bd3351ed312550d82589264eaac428954e891b4c8b46e1658b0c618c3252c94e99a22c5e992a36c8c385a1c51881995354e90b36485c948b6088322cab58850992d91d4b142d9a42ca161a7c34ca15889714f4891694a2ed3285b226e4ab4d3ab7081c3cd321e4a4c981a748192658a8c851352153b8da6291a527da088d18240d3a42906519265b8fad3a79494ec93364851b2428854d9495596e5748549b4c698ab8da1ea31354dd9287c9e4a325571265bb4e2e103649629d36532cf))
(br 135
(br 137 (k 8 15 0xad93ab2aa3495a4a8897a3a6e93a245455b4ba644b8a8a5e4a4cb0eb5abad91415d97a64986870a0a628963c87ad8bb3358f4de8e2ecc334ea22ed3ab711234892a5db24c8d95bac416f4956d415452e264c9529829890f331314e9629f0834e99a2b2b1a3696ac3652ca81d1d51a09492cb41ae84c68f3548ca3d05519285ad932deef495444c93564d0432683470993b92ec396f3b04f96f493bb5e4dafe2fcbe66cf) (br 149 (k 6 11 0x5053126498de4bfb229884cd05174beb7691825e95e5b8af5d9372bc8745d31498852553b2916e949324fac41f5172bd8291a62d91414a6b6bba6333) (br 155 (k 8 16 0x12933d331b25da5e26676a9a0699dcca0953929638b8634ca078b20615e8919e39924593650a4beee25cb758d6c32420a77296784bb04c92dd3a589254cdb24ca6ca39262bd7627694ab6d324c4ca83531bd9e99842b3c93275365319e27c5db3ee634ca354d03c5ab615e51b3c972c4d94d97c4ed9e5b8934cd5340c9116e57b4cee6b176177292254627693aecd32c4d95b89743852b34c14f89de0c4b5299db4c9ddcc26677632835367a0c92a2e324c245cd63a894c9517262995d84caecb734cc94e929265625752545db28f) (k 8 15 0x34c930894a50ed2929bcaec949064aa74ad8be9292ab109f41ac62bd2669a06d913a4992a4a517a48d924e4a12e43b649d19a4c9a6b12dc3d9a63049d1cc4cabcd33b9172675e28c8734cbecfad849c94609466493a668a334d9e2755e3649d4796f5bcb892932d90cd4b93eb122e4cb3f165645bb649d24c55ca334d9e19ad933c9d4b8d92c49d4796f5bb98d912e47ac44b90e2aeaf28cd36791e3253a19ad923c9958d6ece9b))))
(br 139 (br 103 (k 8 14 0x49a8a51aecbbccc4ccee35c6c9b8974d899946975384caec3651e1d8ee99a5d2789cb42ec852e69728e5a830515592967697a093b4b4d9588692249925ad946c8c29c9350c4dccd2e137635186692ea709e4e88d4ba6d5e25a91a9c4b8e649c4e4e50e36c92ba5fcc958c58a6aa1ac6839b95725aa8ced0b0a733216b1a673715e648c92c6ba5052f2c59b435393b2529bae733192aed0d364dd2542ca4acaaaa822ed6fa7a469da6f2d137632224f5b35d0b7a49b264cce26d3) (k 8 18 0x1a68326e37aec58a16998979ac3b9bd771303ab24b14ea6c304c9318e651963698c948c8d254d3958c934c8d2992b24cbe4dabc24abb2764624a892952364885a8c51a8641aec13a85cb5234dd77134ba3c5e99a34c8b6484e84948d693a9995a6aa4bd419a8d94a64ac90a2cf53342d2964b4cb115ebd145215b220d234c97abb4b85da5c51a341076948d254699a58b4c4594b2a92f5066aaa8d9929693ab251248c979a61f90a2355ebb2c411a490c494da55ec92f54a2ec8f09916576972c4cd30c44962419868d3da9c5d9626c8bb4494a44d3326d2e11e97aed060976ca522254f6905f30d4e89c8da6b7)) (br 103 (br 141 (k 7 16 0xc9928d351d2da492b4f12b2f2465584984747b4c8890a0e77348d3362d433b8699dd9535a5c9daeeabbf93348caba38c3aae27a4eab48d8b1aec61cc9d28c9764cdc5b903a3899e1d272fea3a5e6e3665a2ecd94689d11e976492f133bfcdda713) (k 8 15 0x9728cbb14ea1a833314f2d0a7cbd3353b4c419234b52525aa0a9333aa95715e53ccca30b2bbb4d9234c83326ff3725a9bc9c24c9b64a5a9b8de468324b748c8333a74c13364e25ec94b496d3d3726ea3a824bd474dd4164a6c3253a5b89199d9a60876364c135c9d2e04ca5e9e99cb425c6f2665b4129e4ba4aa0c8c99a6e93aad7626777267671926693aa706eb724a998c92754e4cd6f2f2823256353a673769c4ca7956ae94f55d21a09a61a6af58d8b48c2be5a91c9c93d5c4b475a1d1ca3a5291aaf7f24e49e5a49c8db4a8224ea32de46ab9a75b246a084eb24b1969234b5a74f538a756c96d3d1e13a99292b1ac2b4a4219b335a521a0b245059253d41a49276090a5dcb49a95d58d6f97b4e2703)) (k 8 16 0x106972253a19d234459a27516c92c4c32f41b32f919562fa6ebb19248d655ad3551e9e4b4a54c4a7c8e5f0327c6197a64a5a4b4c930cde2f93f0b13d53891942995d8a794a6617a60a6d4f12eada5aa714ed3192509a72b2deaba5b378590b10b6489b977034ba9c9bd0c6b4ae4e49cd34ad4323e36af1322ecb14a682998d32ad4753947ad84527463eae34c8baed6c52ccc5d8d929d2b69a0699cdc91d1e2614791a6f139389ea66a3c4d2b12f41956365332f525a3a573749e36b7)))))
(br 105
(br 131 (br 91 (k 7 12 0x67b354b21295212b8a62acac43653d0a31fa48cf426429893daccbc424c98f9428197a4c5514f4beac5b32312f9990353895678bcc0ca14256341116998cd326361629ed3d8b10673a5884e2e571715348d0356cab22e1e48d032f68b2af1a4f45458657e04b3e2d774c65729) (br 103 (k 7 16 0x11f364af085518a322a7a2be42224851a4af669635315e499b23b14626ca7669631710a52912519261368d8f6af1a451a14934093c4491e485260ca5291aaf24c69215025911e519b25792624c692150263066c2d1b26d5e246698f9294299510cab49853abcb16ca542bcc31a52a1d525256420a791a6a4a9cc4e984855889b1371729d0b2248f669dc24ed629cc355923ad9414d63703) (k 8 15 0x157291235649361c2c0e4491a5869d2241dd3a85a3ec92f4d93348ba164994a55885d244aab242a5e90c7c9ec0d860d9aab05622ad0322c752c4a5668519dc51a0592a719242d7a6686f57c3bc5d0b2ad4e7f0ee518a54a890c7cd94a453d75a4a62b8aab0b23e6ca5285e2c6ca6d7a1173b915350d5032948ba1695131426664c49345db285a52bd58842942b12959a2846936426d461ed9a7706b45c6f4be9e1bf0284885a8f164daf50364a5c85a2e40e5e25e4f42d46484950e64aa0642a7490ab62da9c3990b0b6189330c9714685a15035e83788b0b30c4799252a9d9aaf))) (br 133 (k 8 17 0x29d3725296a46206c392f6797aae55c27ebeaaa46a708153a0e9e48ca7a666194f3f095b393e9f94f2f89842a22892bd9915f7911e579246952491a22d92ed292eec99bb3c5d93e2364bf0e526ae9bb3e4a458aba6f255797d12f23eb25da93552344ba060ae41a2c7727d9ac91632d53867a4660a9d871f0ee4969e183255fd498f86b47d4f418528df490c1a48c1b8b24d90a5968cf52e4b59506262a2a0d54bb1415253e4997653dfe6e252a0b05772be5717) (br 129 (k 7 9 0x14394a46a74dc89891a9d419badc59d2f4de524a5624bd136cc3c53d1e4fc5bcbc90a6a97d3e26618812b65b29e979ac97aad4ecf14920caf6565e918cf29c52e932f54d23a7897a46a724697add871f) (br 139 (k 8 19 0xb5af68daa227db25d8525734fb34bb28e6659583544bb3667626cbb4ed5e5bcdc5d8bb918a89766ccdd339da9cb49b2a890999d0c5192966a5f2b0a564962224775d8a52c5822eccd10a50a94bd0f631cdc9d14e4e9256c935554a599b252e30523618a7246bb296ab98f4dcc99fc7c162972ed3b51193335b89d860a24752747b20e964dc7c4f5516086696c952154aa714e4ea7f332c53e2baa8a6f4926a5290b09564d927ec919a4f8c3b782c5196e6194e1b1466194e2b1865193e574cd5beaa1c49db8ac62dc7758f36c59ec64d3315c7719d3e5194e5b2a225cb728cf627c7729cb76b09729cb7546d66b069a486d4fd3d2c88547e122c6b219a9f64a6c38a6e4693a5293626c9d40aed9f13) (br 135 (k 8 16 0x23c4d53f1f30d232bc366268f95ecf252306a647d296794923f131095654189a52425298fb3eee9188992b77478cd28d5e7723e5799e47cbb33d9a9791f23ecf5889f89d5c23689d059e4254f506a616251d4c51a82334b128e66cf9482c4a367c254f263419d82053689b3e5e0cd564a349ca49d364bb1772f4784a51f669464ac24534cd5f37162648ab669462c42be4647ed29899ec3126c14a82c2cd5663e96cec9dcac67ac43267695936aca83132264dd439da572f4f867a62c3324349464a926c14089f2c473215161dccd5da9c8f93327694c7ca748d9a25494a7737116a7588a525299a3ecd2565612b2b20ccf29d339788fa24b136497a838f27697cdc36559429769d32626b7) (k 8 16 0x6c9635b109575b33d2b652ccc5894e6c897b2a6737266505339bcfc3053f558ab18e4611f234bc3b92ac16193f2956926f234bd115b9234453b15631cbc4593f99a1292add2e2949ab053f564c35a48da772f4453f1f10996aaa9f91b54490aa32d1b264a5b3f0d99fd567656c324ee4facf3b099b2676b1cfebe05b3265a8da434fac93d0eebdd6d690c95667696892d26cac1a66a8cfe8259c631b33f9193330e2246d212424ed453f5cc53a4aa489733592b4cd45dd644696261a13234463e3249f92a3188d94c3b4fa5c16cab5ac42a6d3e4aa9c92a124a90264ade5e565691c5492a28fac697a470957491a229da9c4feca9ed04a0cce6ecf))))))
(br 131
(k 8 15 0x1292a4a12ac43d55a4a82908bec91295461e5a5235554148592304852449d55a9d3d1931f1524a5216494287a4c9491a50ac42bd862833b818a7365462469d8c12bd06c309f2dcaf4192651c0c2c5414d92651c6e1e30c9328c9b46c57a164d8fe429b230d5240c859b258a9d4723103918fe4294613bd19468490b2342d5341469414ec28c9387c6d0b9b89336428d5e34a3e6c83786ea321d2149c6c9d93b46d462372149c0c358a52bcd951c2d922471b49d0319c87a3623c9b6688258b048da06499fc851624aa7427c95a08c93da8d56cf)
(br 133 (k 7 13 0x47abc8fa4ea7085549363b8a94a502528c1a0d27106a71256457757918578832eeae9fc8e821555d947231477f9b853a5aa0aaa9b25aa30ee4b54136aec51a92888852bc775dcdd2e2666555d2729c1b4812094e3596251cb42775728efe53aab371122ed3234d055604cabd1b0ea928e252a5d36cd12e25c7b579066b0974da4f1319b030694b4af40e823d8204eaa953a8d92cf) (br 103 (br 135 (br 137 (br 160 (k 7 11 0xbb5755b1352c6c2adcb456f6acb9554d71a4ed241dc9fc6962aaceca4a4abfa864fe6e4fd815752db38a1ab71b494afcb72e26a96a4aa90c6c36509b0fc5ba49761824493b4920cbb3b96b62583498a1a6698aad9b2ed5b81d1cb2a0751) (br 145 (k 5 7 0x54451ea298ebcb5ab69d8631dcb655a9c5597783) (br 151 (k 6 11 0x13514e4d4aaae765998a32ee4aae88d61d244d949538b2d2586caabb691352b6a3d648da49352edb29dc249d959a3ab731) (k 7 19 0x16150c09db2b5f7799a6e8dd255913a9bd44366eac2cc447d6f92a122c749425519984ed6346e92afa7ea1b02a8ccc5dc940c94eccd6346e92c0ad2acaa36bb2855b3499a12c94f909588a720cab5dd672d6559772761cd42a32530d09187839ad4c2de669b8c36be3669662192aa93ea8ad365156c3307532c66b47)))) (k 8 19 0x6c932bb28cb49b303132c3146163415d52d4fd2f4c466963438d85bd6c87254296b6b122e4ba8ea39984bd0d565045f19aaca5f570ab28eb7af35e2fe8c3ba7e8be5d8b9193348ca3b988528d9715d1761891aae51923a1aecab30ece9b1563d88193ecd21d594993618d3f2762d8f703518ab156ad9463dc0ece2bd0306f9d93655d0d86a72a22d2cd60d5159cb19a85d9872346eb2335832c56717661c8e8e4fc53c0e5219aac962c32ee771f09e2ca3e1acee5481cec62c6869b2ec66b065d90e9315ea347e3626d1f2528b96251aee6737)) (k 7 12 0x44b12274972ed33130be25e268f89753969283494a499418c11fc8525c8fa26bb28d572d25e909461ec6b0a951a5e5b0d666aad4e266a7d556125ea7da49aaa61062226735296932d2ab2125a90a6615651d94a960e5e46e8f41898832ac55a372f4a63ec90c319a5892aab0b6abd6c30e774f5395b156ad977514a63f23)) (k 7 14 0x255130cd30592468c923497a528f9ed851465dda499933231493788fcd592c18784cc8c87a4664b064ea7093c4c9b182a8a56a74a61e3052f8fa7c176c5a7695a9c8f47e1e2b6a71dd1f6491f50abc44cb15082fc7c9b0f6a744d92b7)))))))
(br 105
(br 100 (k 7 14 0x654d46092e810ee6da6a92a4492a8450890b1cdb328abcf52f28d4b36e6a1130347ca18aa74508b73e9d41c52e4e9461261aca1338e2519d4819948fc9481a3f1563832a04496ba8ab1d0357a34304893b9b6cd10327a90a4caf27aa1639b6a5) (br 135 (k 6 11 0x26261ca461c24d91254c529918b19add458e0c819b240d3f948d92be624a53356e932f28c33c93588c79795626d5e5b987591294bcd54a8eecd) (br 149 (k 8 16 0x284d52acaf2c4c10c720d4a469224e9174bd9a60855575314485296e48982669e4b22c4c13549d234d3793825189ed7d774c542704ca30d3146995236fa36d5d4f52191861d94af63cc140e832909323eb72ad425789ea858612ac31e4b76684a8f233c7c9340d836907f50aae578a1a84932bd579485b99a61a85572be7a52d3d4bd214a63e30e67091424e8a12758624c49646aab0d62284b12755e3549d5b86ac8d2f4a582d9) (k 8 18 0x4263e57aaeb12123c88936d6e5796261a843c96e588b11551242b349d0a56093a508b16692f24d17284c12758e5790b36d3361857942a4cbd350c1a5c5c61a924ec2eaa45d0b162db1b6c32df6e0ee63a6c3196e8b40c669865bb6c5bd2c5798660c2f5245c97a4b4157d4b2b2a6a825265e9ad5736214a11f4cd3049d2971a2629bc2c45ccd4b40efe2146c9f46ca8458a34cd1023c99ac1296e2831265294b12cdb5ba165599a10aab9b35550562468ac9b284d5436521426aa46943235058640d5e296259b6b72accd2c4af1590f509366aa50a82c3c6857481366aab7246a0a2e85b04af1b256cdb84b0efe10e8b92685b0428646afa8250582c32bec691))))
(br 109
(br 100 (k 8 14 0x48c8340c3fa06d92c232a76449429d11250b348a833a064a3aa121a4811c4f24ea6a50a8c224ce224f2366124e942970fa5e942224929f4449267524291a4a8d1b294af44a606a53386ca7a9499c430ea5ea8ec648424d4a3a97b2917b0b364f22952933cd9848651f493a964a62b3b0d63e9d43a8faa14eb1c252c73c9224b97a24509294bd2859a50d0348ca14eaac364a14553a6693b50d234889d9b28aa3481244a12754619d092752e04bcbeaaadc5606c3) (k 8 17 0xa194a498ea4f8458ea55275064ad2394a849725625641b7d030b284a8e8e94881d1c9ba8295ca54219d26d4f4ee8e94c8ca3cdd2ebd008697b1cdf95a3426525c4a0c9191942d909731d7a2747f49e564f922ab14b508a19b89f5592e4889292b23285b2b104c97a83246460939e555285072358858c8cc72452e52d0348d56cd0c4a5ea0a6451a06b1274a541a8e2c4a52754755b3c19b0355942b717a147231d49f2449d5082852233c8c9f81a4e14f23d2f63c8d0648c8351d2ec3))
(br 111 (k 7 12 0x11f2f4c718e6699e579475057a23ec723ebd55c8c6699e57ccc9b09a94b2327d9248d4b4855651d23668c95781ccf695957235dc9f63863aac8b2bd9f031234acab27d8e57825d166395723668a32ad9e2669752c50aac2947d2f4f21f4af35a4ca497a54a8d930b) (br 103 (k 8 18 0x4d44395e4e8d6a38b19dab65195928d260f2b11628d45c3c22e5e8fa429ad54518f645ab690d0446895334b19d8d6234c90c7469525b0c7419924b1ad46304a520663a34670d95893a6083aa6ab12949d306068345c8c46b02429b29b0cd8193e64881b24c12553a32493a3ea1c3c589034be1e339932363aac2bd1f1dd0620c734cc8a9152055ea493a66952a3649570b11f2bc9d3a84e962c74182c49d46cec4ed1f4cd03379ec4b26c5b12a4389526d1a6520e1e254c127556c3) (br 91 (k 5 10 0x1f5411469d0c949ca39db16959370f1932315b2d8f6a1) (br 99 (br 133 (k 6 11 0xac94295c8d4b4dc61a7c9b8e6918551b5469ac595492851b5d518790ee6b28d260be13a468d274cd61b249192330c936493eab11f9193f146793049d64ae297) (br 129 (k 7 15 0x10f5554b5042bb0f32541948aec3d4b5066295894d75554f64f3b19255ddc958850d7154f50622a8fa7a8325cf61f8ae43ca13193e0833db24974d8c92249d304a0a8650ca53d47d572f09da9e959bc93a3e97a56a18781ec9b9da9f0f4b88792f2f484cd648a8a3f0f32556c318f15d2f1bd065591f2bd2f958ab276a6a6aa0ca4baaaad92971f4be1e3659323) (k 8 16 0x93ceca0a53430de87a3e9312e1370f4acc994853e77554acc99e95f2bd2f12b3795e83325b21418799329376a5cf52f12f1f55c8c14666d6c669ec9b25e3595f25d463e88aa64a166915c3afaa0ced9213ac95593d20c4553a2e9469099ac92ae564554147d511315062ac18bf91a585464dcfd5d49e52564b18faa33b064ca51f54677631925056266a5f2b878bd0b63367613d7b4da0c970b6a12ac4695e97a3e4bd4255cac36529ba91f4a6b24a59a51a5f0f3029d9b28fb2646c3))) (k 7 15 0x12b2563a8a92bc9d48833cac5b1d49150c8c919229713a54893d55419d86b14cf69596928d3636457aa49d468bdd55695049b2347b2d8a3cbc54d64358f64db34ca28d2713b6b16251cac5899a519ed422a4bdcbca32c4299ec9b4bc3c162c187a82ab1b2578a0a52c125ca94d45495e4ba347529294a462344fa0a765e4549d5189d1f642284990ea9148d9ac9)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, false), (107, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, true), (117, false), (115, false), (113, false), (142, false), (127, false), (107, false), (101, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1.main
